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

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2306_10187.SSQSteadyState

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2306_10187.EssentialLemmas

/-!
# Discrete-Time Single-Server Queue: Exponential Tail and Large-Deviation Bounds

This module formalizes the non-asymptotic heavy-traffic exponential tail bound and logarithmic
large-deviation upper bound for the discrete-time single-server queue (SSQ) from
`arXiv:2306.10187v1`, together with an intended-domain geometric SSQ witness and a concrete
counterexample demonstrating the uninverted threshold discrepancy in `SSQ.tex`.

## Main declarations

- `ssqTheta`, `ssqE3`, `ssqKappa1`: heavy-traffic decay rate `θ_ε = 2 * μ_ε / σ_ε^2`, rectified
  third net-increment moment `E_3 = max 0 𝔼[(a - s)^3]`, and pre-limit correction constant `κ_1`.
- `variance_id_le_sq_div_four`, `variance_add_le_sq_div_two`, `exp_le_quartic`,
  `ssq_mul_theta_bound_lt_quarter`, `ssq_arrival_sub_service_mgf_bound`,
  `ssq_arrival_sub_service_mgf_lt_one`: Popoviciu variance bound on `[0, A]`, fourth-order
  exponential Taylor upper bound, parameter enclosure `ε * θ * A < 1 / 4`, and net-increment MGF
  drift lower bound.
- `ssq_mgf_scaled_le`, `ssq_tail_bound`, `ssq_large_deviation_ereal`,
  `ssq_large_deviation_limsup_le`, `ssq_large_deviation_of_tendsto`: steady-state MGF upper bound
  for `ε * q`, pre-limit exponential tail bounds above `(1 + κ_1 * ε) / θ_ε`, and logarithmic
  large-deviation upper bounds as `x → ∞`.
- `exists_ssq_tail_bound_witness`, `exists_ssq_counterexample_uninverted_threshold`: explicit
  scaled Bernoulli SSQ stationary distribution inhabiting all hypotheses with `0 < 1 - κ_1 * ε`
  and strictly positive logarithmic tail limit, and concrete counterexample at `x = 1` refuting
  the uninverted threshold `x > θ_ε / (1 + κ_1 * ε)`.

## Source correspondence

- `SSQ.tex`: `\label{thm: ssq_tail_bound}`, and
  `\label{claim: ssq_aminussterm_bound}`.
- `SSQ_appendix.tex`: `\label{app: ssq}`, and `\label{eq: ssq_thmproof_mgf_lesthan1}`.

## Formalization Notes

In `arXiv:2306.10187v1` (`SSQ.tex`, line 29), the tail bound is
stated for `x > θ_ε / (1 + κ_1 * ε)`. Applying `\label{lem: mgf_to_prob_bound}` (`x > 1 / λ`) with
rate `λ = θ_ε / (1 + κ_1 * ε)` requires the reciprocal threshold `x > (1 + κ_1 * ε) / θ_ε`
(`ssq_tail_bound`). Under the uninverted threshold `x > θ_ε / (1 + κ_1 * ε)`, the bound fails on
a scaled Bernoulli SSQ satisfying all standing and local assumptions of the theorem
(`exists_ssq_counterexample_uninverted_threshold`).
-/

public section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology ProbabilityTheory

/-! ### 1. Heavy-Traffic SSQ Parameters -/

/-- Heavy-traffic exponential decay rate `θ_ε = 2 * μ_ε / σ_sq` of the scaled steady-state queue
length `ε * q`. -/
noncomputable def ssqTheta (μ_ε σ_sq : ℝ) : ℝ := 2 * μ_ε / σ_sq

/-- Definitional expansion of `ssqTheta`. -/
theorem ssqTheta_def (μ_ε σ_sq : ℝ) : ssqTheta μ_ε σ_sq = 2 * μ_ε / σ_sq := by
  unfold ssqTheta; rfl

/-- Positivity of `ssqTheta` when `0 < μ_ε` and `0 < σ_sq`. -/
theorem ssqTheta_pos {μ_ε σ_sq : ℝ} (hμ : 0 < μ_ε) (hσ : 0 < σ_sq) :
    0 < ssqTheta μ_ε σ_sq := by
  rw [ssqTheta_def]; positivity

/-- Rectified third moment `E_3 = max 0 (𝔼[(a - s) ^ 3])` of the net increment `a - s` under
`μa.prod μs`. -/
noncomputable def ssqE3 (μa μs : Measure ℝ) : ℝ :=
  max 0 (∫ p, (p.1 - p.2) ^ 3 ∂(μa.prod μs))

/-- Definitional expansion of `ssqE3`. -/
theorem ssqE3_def (μa μs : Measure ℝ) :
    ssqE3 μa μs = max 0 (∫ p, (p.1 - p.2) ^ 3 ∂(μa.prod μs)) := by
  unfold ssqE3; rfl

@[simp]
theorem ssqE3_nonneg (μa μs : Measure ℝ) : 0 ≤ ssqE3 μa μs := by
  rw [ssqE3_def]; exact le_max_left _ _

/-- Pre-limit heavy-traffic error coefficient
`κ_1 = 2 * μ_ε * E_3 / (3 * σ_sq ^ 2) + ε * (9 * μ_ε ^ 2 * A ^ 4 / σ_sq ^ 3)`. -/
noncomputable def ssqKappa1 (μ_ε σ_sq E3 ε A : ℝ) : ℝ :=
  2 * μ_ε * E3 / (3 * σ_sq ^ 2) + ε * (9 * μ_ε ^ 2 * A ^ 4 / σ_sq ^ 3)

/-- Definitional expansion of `ssqKappa1`. -/
theorem ssqKappa1_def (μ_ε σ_sq E3 ε A : ℝ) :
    ssqKappa1 μ_ε σ_sq E3 ε A =
      2 * μ_ε * E3 / (3 * σ_sq ^ 2) + ε * (9 * μ_ε ^ 2 * A ^ 4 / σ_sq ^ 3) := by
  unfold ssqKappa1; rfl

/-- Strict positivity of `ssqKappa1` when `0 < μ_ε`, `0 < σ_sq`, `0 ≤ E3`, `0 < ε`, and `0 < A`. -/
theorem ssqKappa1_pos {μ_ε σ_sq E3 ε A : ℝ} (hμ : 0 < μ_ε) (hσ : 0 < σ_sq)
    (hE3 : 0 ≤ E3) (hε : 0 < ε) (hA : 0 < A) :
    0 < ssqKappa1 μ_ε σ_sq E3 ε A := by
  rw [ssqKappa1_def]
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

/-! ### 2. Popoviciu Variance Bound and Net-Increment MGF Bound -/

/-- **Popoviciu variance bound on `[0, A]`.** Any probability measure `ν` on `ℝ` supported almost
everywhere on `Set.Icc 0 A` satisfies `variance id ν ≤ A ^ 2 / 4`. -/
theorem variance_id_le_sq_div_four {ν : Measure ℝ} [IsProbabilityMeasure ν] {A : ℝ}
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 A) :
    variance id ν ≤ A ^ 2 / 4 := by
  calc variance id ν ≤ ((A - 0) / 2) ^ 2 := variance_le_sq_of_bounded hν aemeasurable_id
    _ = A ^ 2 / 4 := by ring

/-- Sum of variances of two probability measures supported on `[0, A]` is at most `A ^ 2 / 2`. -/
theorem variance_add_le_sq_div_two {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) :
    variance id μa + variance id μs ≤ A ^ 2 / 2 := by
  linarith [variance_id_le_sq_div_four ha, variance_id_le_sq_div_four hs]

private lemma bound_pos_of_variance_pos {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A σ_sq : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq) :
    0 < A := by
  obtain ⟨x₀, hx₀⟩ := ha.exists
  have hA0 : 0 ≤ A := hx₀.1.trans hx₀.2
  have hσA : σ_sq ≤ A ^ 2 / 2 := hσ_eq ▸ variance_add_le_sq_div_two ha hs
  by_contra hle; push Not at hle
  rw [le_antisymm hle hA0] at hσA; linarith

/-- **Fourth-order exponential Taylor upper bound.** For every `z : ℝ` with `|z| ≤ 1`,
`Real.exp z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4`. -/
theorem exp_le_quartic {z : ℝ} (hz : |z| ≤ 1) :
    Real.exp z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 := by
  have hb := Real.exp_bound hz (n := 4) (by decide)
  have hsum : (∑ m ∈ Finset.range 4, z ^ m / (m.factorial : ℝ)) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hpow4 : |z| ^ 4 = z ^ 4 := by
    calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
      _ = (z ^ 2) ^ 2 := by rw [sq_abs]
      _ = z ^ 4 := by ring
  rw [hsum, hpow4] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  have hfac : ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) = 5 / 96 := by
    norm_num [Nat.factorial]
  rw [hfac] at hle
  have hz4_nn : 0 ≤ z ^ 4 := by
    have : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith

/-- **Parameter enclosure `ε * θ * A < 1 / 4`.** Whenever `0 < μ_ε`, `0 < σ_sq`, `0 ≤ E3`, `0 < ε`,
`0 ≤ A`, `σ_sq ≤ A ^ 2 / 2`, and `θ ∈ Set.Ioo 0 (ssqTheta μ_ε σ_sq / (1 + κ₁ * ε))`, one has
`ε * θ * A < 1 / 4`. -/
theorem ssq_mul_theta_bound_lt_quarter {μ_ε σ_sq E3 ε A θ : ℝ}
    (hμ : 0 < μ_ε) (hσ : 0 < σ_sq) (hE3 : 0 ≤ E3) (hε : 0 < ε) (hA0 : 0 ≤ A)
    (hσA : σ_sq ≤ A ^ 2 / 2)
    (hθ : θ ∈ Set.Ioo 0 (ssqTheta μ_ε σ_sq / (1 + ssqKappa1 μ_ε σ_sq E3 ε A * ε))) :
    ε * θ * A < 1 / 4 := by
  have hA_pos : 0 < A := by
    by_contra hle
    push Not at hle
    have hA_eq : A = 0 := le_antisymm hle hA0
    rw [hA_eq] at hσA
    linarith
  have hκ_pos := ssqKappa1_pos hμ hσ hE3 hε hA_pos
  have hden_pos : 0 < 1 + ssqKappa1 μ_ε σ_sq E3 ε A * ε := by positivity
  have hpoly : 8 * σ_sq ^ 2 * ε * μ_ε * A ≤ σ_sq ^ 3 + 9 * ε ^ 2 * μ_ε ^ 2 * A ^ 4 := by
    have hsq1 : (8 * σ_sq ^ 2 * ε * μ_ε * A) ^ 2 ≤
        (σ_sq ^ 3 + 9 * ε ^ 2 * μ_ε ^ 2 * A ^ 4) ^ 2 := by
      have hA4 : 2 * σ_sq * A ^ 2 ≤ A ^ 4 := by nlinarith
      have hdiff : (σ_sq ^ 3 + 9 * ε ^ 2 * μ_ε ^ 2 * A ^ 4) ^ 2 -
          (σ_sq ^ 3 - 9 * ε ^ 2 * μ_ε ^ 2 * A ^ 4) ^ 2 =
          36 * σ_sq ^ 3 * ε ^ 2 * μ_ε ^ 2 * A ^ 4 := by ring
      have h72 : 72 * σ_sq ^ 4 * ε ^ 2 * μ_ε ^ 2 * A ^ 2 ≤
          36 * σ_sq ^ 3 * ε ^ 2 * μ_ε ^ 2 * A ^ 4 := by
        have hfac : 0 ≤ 36 * σ_sq ^ 3 * ε ^ 2 * μ_ε ^ 2 := by positivity
        nlinarith
      nlinarith [sq_nonneg (σ_sq ^ 3 - 9 * ε ^ 2 * μ_ε ^ 2 * A ^ 4),
        show 0 ≤ σ_sq ^ 4 * ε ^ 2 * μ_ε ^ 2 * A ^ 2 by positivity]
    nlinarith [show 0 < σ_sq ^ 3 + 9 * ε ^ 2 * μ_ε ^ 2 * A ^ 4 by positivity,
      show 0 < 8 * σ_sq ^ 2 * ε * μ_ε * A by positivity]
  have hdiv_le : 4 * ε * A * ssqTheta μ_ε σ_sq ≤ 1 + ssqKappa1 μ_ε σ_sq E3 ε A * ε := by
    rw [ssqTheta_def, ssqKappa1_def]
    have hE3_term : 0 ≤ (2 * μ_ε * E3 / (3 * σ_sq ^ 2)) * ε := by positivity
    have hmain : 4 * ε * A * (2 * μ_ε / σ_sq) ≤
        1 + ε * (9 * μ_ε ^ 2 * A ^ 4 / σ_sq ^ 3) * ε := by
      rw [show 4 * ε * A * (2 * μ_ε / σ_sq) = (8 * σ_sq ^ 2 * ε * μ_ε * A) / σ_sq ^ 3 by
        field_simp; ring]
      rw [show 1 + ε * (9 * μ_ε ^ 2 * A ^ 4 / σ_sq ^ 3) * ε =
          (σ_sq ^ 3 + 9 * ε ^ 2 * μ_ε ^ 2 * A ^ 4) / σ_sq ^ 3 by field_simp]
      exact div_le_div_of_nonneg_right hpoly (by positivity)
    linarith
  have hθ_lt := (lt_div_iff₀ hden_pos).mp hθ.2
  have h1 : θ * (4 * ε * A * ssqTheta μ_ε σ_sq) ≤
      θ * (1 + ssqKappa1 μ_ε σ_sq E3 ε A * ε) :=
    mul_le_mul_of_nonneg_left hdiv_le hθ.1.le
  have h2 : 4 * (ε * θ * A) * ssqTheta μ_ε σ_sq < ssqTheta μ_ε σ_sq := by
    linarith [show θ * (4 * ε * A * ssqTheta μ_ε σ_sq) =
      4 * (ε * θ * A) * ssqTheta μ_ε σ_sq by ring]
  have hθ_pos : 0 < ssqTheta μ_ε σ_sq := ssqTheta_pos hμ hσ
  nlinarith

private lemma memLp_id_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 A) (p : ℝ≥0∞) : MemLp id p μ := by
  obtain ⟨x₀, hx₀⟩ := h.exists
  have hA : 0 ≤ A := hx₀.1.trans hx₀.2
  refine MemLp.of_bound aestronglyMeasurable_id A ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, id_eq, abs_of_nonneg hx.1]
  exact hx.2

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := by
  have heq : f + g = fun x ↦ f x + g x := by ext x; exact Pi.add_apply f g x
  exact heq ▸ hf.add hg

private lemma integrable_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := by
  have heq : f - g = fun x ↦ f x - g x := by ext x; exact Pi.sub_apply f g x
  exact heq ▸ hf.sub hg

private lemma integral_sub_pow_moments {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    (hσ_eq : σ_sq = variance id μa + variance id μs) :
    (Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (μa.prod μs) ∧
      ∫ p, (p.1 - p.2) ∂(μa.prod μs) = -ε * μ_ε) ∧
    (Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μa.prod μs) ∧
      ∫ p, (p.1 - p.2) ^ 2 ∂(μa.prod μs) = σ_sq + ε ^ 2 * μ_ε ^ 2) ∧
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 3) (μa.prod μs) := by
  obtain ⟨x₀, hx₀⟩ := ha.exists
  have hA : 0 ≤ A := hx₀.1.trans hx₀.2
  have ha_lp2 := memLp_id_of_ae_mem_Icc ha 2
  have hs_lp2 := memLp_id_of_ae_mem_Icc hs 2
  have ha_int : Integrable id μa := memLp_one_iff_integrable.mp (memLp_id_of_ae_mem_Icc ha 1)
  have hs_int : Integrable id μs := memLp_one_iff_integrable.mp (memLp_id_of_ae_mem_Icc hs 1)
  have h1_int : Integrable (fun p : ℝ × ℝ ↦ p.1) (μa.prod μs) := ha_int.comp_fst μs
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ p.2) (μa.prod μs) := hs_int.comp_snd μa
  have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (μa.prod μs) :=
    integrable_fun_sub h1_int h2_int
  have hmean_diff : ∫ p, (p.1 - p.2) ∂(μa.prod μs) = -ε * μ_ε := by
    rw [integral_sub h1_int h2_int]
    have hp1 : ∫ p : ℝ × ℝ, p.1 ∂(μa.prod μs) = ∫ a, a ∂μa := by
      simpa using integral_prod_mul (μ := μa) (ν := μs) (f := id) (g := fun _ ↦ (1 : ℝ))
    have hp2 : ∫ p : ℝ × ℝ, p.2 ∂(μa.prod μs) = ∫ s, s ∂μs := by
      simpa using integral_prod_mul (μ := μa) (ν := μs) (f := fun _ ↦ (1 : ℝ)) (g := id)
    rw [hp1, hp2, hmean_a, hmean_s]; ring
  have hdiff_lp2 : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 (μa.prod μs) := by
    refine MemLp.of_bound (by fun_prop) A ?_
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := μa) (ν := μs)).ae ha).and
      ((Measure.quasiMeasurePreserving_snd (μ := μa) (ν := μs)).ae hs)] with p ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
  have hvar_diff : variance (fun p : ℝ × ℝ ↦ p.1 - p.2) (μa.prod μs) = σ_sq := by
    have hadd := variance_add_prod (X := id) (Y := fun y : ℝ ↦ -y) ha_lp2 hs_lp2.neg
    simp only [id_eq, ← sub_eq_add_neg] at hadd
    have hneg : variance (fun y : ℝ ↦ -y) μs = variance id μs := variance_fun_neg
    rw [hadd, hneg, hσ_eq]
  have hsq_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μa.prod μs) :=
    by simpa only [Pi.pow_apply] using hdiff_lp2.integrable_sq
  have hsq_eval : ∫ p, (p.1 - p.2) ^ 2 ∂(μa.prod μs) = σ_sq + ε ^ 2 * μ_ε ^ 2 := by
    have hv_eq := variance_eq_sub hdiff_lp2
    have hv_sq : ∫ p, ((fun p : ℝ × ℝ ↦ p.1 - p.2) ^ 2) p ∂(μa.prod μs) =
        ∫ p, (p.1 - p.2) ^ 2 ∂(μa.prod μs) := by simp only [Pi.pow_apply]
    rw [hv_sq, hvar_diff, hmean_diff] at hv_eq
    linarith [show (-ε * μ_ε) ^ 2 = ε ^ 2 * μ_ε ^ 2 by ring]
  have hcube_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 3) (μa.prod μs) := by
    refine Integrable.of_bound (by fun_prop) (A ^ 3) ?_
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := μa) (ν := μs)).ae ha).and
      ((Measure.quasiMeasurePreserving_snd (μ := μa) (ν := μs)).ae hs)] with p ⟨hp1, hp2⟩
    have habs : |p.1 - p.2| ≤ A :=
      abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 3
  exact ⟨⟨hdiff_int, hmean_diff⟩, ⟨hsq_int, hsq_eval⟩, hcube_int⟩

/-- **Net-increment MGF drift lower bound.** Under the heavy-traffic SSQ parameterization
`𝔼[a] = μ_ε * (1 - ε)`, `𝔼[s] = μ_ε`, `σ_sq = Var(a) + Var(s) > 0`, and `a, s ∈ [0, A]` a.s., for
every `θ ∈ Set.Ioo 0 (ssqTheta μ_ε σ_sq / (1 + κ₁ * ε))` (where
`κ₁ = ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A`),
`θ * ε ^ 2 * μ_ε * (1 - (θ / ssqTheta μ_ε σ_sq) * (1 + κ₁ * ε)) ≤
  1 - 𝔼[exp (ε * θ * (a - s))]`. -/
theorem ssq_arrival_sub_service_mgf_bound {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε θ : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : 0 < ε)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    (hθ : θ ∈ Set.Ioo 0
      (ssqTheta μ_ε σ_sq / (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε))) :
    θ * ε ^ 2 * μ_ε *
        (1 - (θ / ssqTheta μ_ε σ_sq) * (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε)) ≤
      1 - ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs) := by
  obtain ⟨x₀, hx₀⟩ := ha.exists
  have hA0 : 0 ≤ A := hx₀.1.trans hx₀.2
  have hσA : σ_sq ≤ A ^ 2 / 2 := hσ_eq ▸ variance_add_le_sq_div_two ha hs
  have hA_pos : 0 < A := by
    by_contra hle; push Not at hle
    have h0 : A = 0 := le_antisymm hle hA0
    rw [h0] at hσA; linarith
  let E3 := ssqE3 μa μs
  let κ₁ := ssqKappa1 μ_ε σ_sq E3 ε A
  have hE3_nn : 0 ≤ E3 := ssqE3_nonneg μa μs
  have hκ_pos : 0 < κ₁ := ssqKappa1_pos hμ hσ hE3_nn hε hA_pos
  have hθ0 : 0 < θ := hθ.1
  have hquarter : ε * θ * A < 1 / 4 :=
    ssq_mul_theta_bound_lt_quarter hμ hσ hE3_nn hε hA0 hσA hθ
  obtain ⟨⟨hdiff_int, hmean_diff⟩, ⟨hsq_int, hsq_eval⟩, hcube_int⟩ :=
    integral_sub_pow_moments ha hs hmean_a hmean_s hσ_eq
  have hexp_int : Integrable (fun p : ℝ × ℝ ↦ Real.exp (ε * θ * (p.1 - p.2))) (μa.prod μs) := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (ε * θ * A)) ?_
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := μa) (ν := μs)).ae ha).and
      ((Measure.quasiMeasurePreserving_snd (μ := μa) (ν := μs)).ae hs)] with p ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith [hp1.2, hp2.1]) (by positivity)
  let P4 : ℝ × ℝ → ℝ := fun p ↦
    1 + (ε * θ) * (p.1 - p.2) + ((ε * θ) ^ 2 / 2) * (p.1 - p.2) ^ 2 +
      ((ε * θ) ^ 3 / 6) * (p.1 - p.2) ^ 3 + (ε * θ * A) ^ 4
  have hP4_ae : ∀ᵐ p ∂(μa.prod μs), Real.exp (ε * θ * (p.1 - p.2)) ≤ P4 p := by
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := μa) (ν := μs)).ae ha).and
      ((Measure.quasiMeasurePreserving_snd (μ := μa) (ν := μs)).ae hs)] with p ⟨hp1, hp2⟩
    have habs_diff : |p.1 - p.2| ≤ A :=
      abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
    have habs_z : |ε * θ * (p.1 - p.2)| ≤ ε * θ * A := by
      rw [abs_mul, abs_of_pos (mul_pos hε hθ0)]
      exact mul_le_mul_of_nonneg_left habs_diff (mul_pos hε hθ0).le
    have hz1 : |ε * θ * (p.1 - p.2)| ≤ 1 := habs_z.trans (by linarith)
    have hq4 := exp_le_quartic hz1
    have hz4_le : (ε * θ * (p.1 - p.2)) ^ 4 ≤ (ε * θ * A) ^ 4 := by
      calc (ε * θ * (p.1 - p.2)) ^ 4 = |ε * θ * (p.1 - p.2)| ^ 4 := by
            have : |ε * θ * (p.1 - p.2)| ^ 4 = (|ε * θ * (p.1 - p.2)| ^ 2) ^ 2 := by ring
            rw [this, sq_abs]; ring
        _ ≤ (ε * θ * A) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs_z 4
    dsimp [P4]
    linarith [show (ε * θ * (p.1 - p.2)) ^ 2 / 2 = ((ε * θ) ^ 2 / 2) * (p.1 - p.2) ^ 2 by ring,
      show (ε * θ * (p.1 - p.2)) ^ 3 / 6 = ((ε * θ) ^ 3 / 6) * (p.1 - p.2) ^ 3 by ring]
  have h12_int : Integrable (fun p : ℝ × ℝ ↦ 1 + (ε * θ) * (p.1 - p.2)) (μa.prod μs) :=
    integrable_fun_add (integrable_const (1 : ℝ)) (hdiff_int.const_mul (ε * θ))
  have h123_int : Integrable (fun p : ℝ × ℝ ↦
      1 + (ε * θ) * (p.1 - p.2) + ((ε * θ) ^ 2 / 2) * (p.1 - p.2) ^ 2) (μa.prod μs) :=
    integrable_fun_add h12_int (hsq_int.const_mul ((ε * θ) ^ 2 / 2))
  have h1234_int : Integrable (fun p : ℝ × ℝ ↦
      1 + (ε * θ) * (p.1 - p.2) + ((ε * θ) ^ 2 / 2) * (p.1 - p.2) ^ 2 +
        ((ε * θ) ^ 3 / 6) * (p.1 - p.2) ^ 3) (μa.prod μs) :=
    integrable_fun_add h123_int (hcube_int.const_mul ((ε * θ) ^ 3 / 6))
  have hP4_int : Integrable P4 (μa.prod μs) :=
    integrable_fun_add h1234_int (integrable_const ((ε * θ * A) ^ 4))
  have hint_le : ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs) ≤
      1 - θ * ε ^ 2 * μ_ε + (1 / 2) * ε ^ 2 * θ ^ 2 * (σ_sq + ε ^ 2 * μ_ε ^ 2) +
        (1 / 6) * ε ^ 3 * θ ^ 3 * E3 + (ε * θ * A) ^ 4 := by
    calc ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs)
        ≤ ∫ p, P4 p ∂(μa.prod μs) := integral_mono_ae hexp_int hP4_int hP4_ae
      _ = 1 + (ε * θ) * (-ε * μ_ε) + ((ε * θ) ^ 2 / 2) * (σ_sq + ε ^ 2 * μ_ε ^ 2) +
            ((ε * θ) ^ 3 / 6) * (∫ p, (p.1 - p.2) ^ 3 ∂(μa.prod μs)) + (ε * θ * A) ^ 4 := by
          dsimp [P4]
          rw [integral_add h1234_int (integrable_const _),
            integral_add h123_int (hcube_int.const_mul _),
            integral_add h12_int (hsq_int.const_mul _),
            integral_add (integrable_const _) (hdiff_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul,
            hmean_diff, hsq_eval]
          simp
      _ ≤ 1 - θ * ε ^ 2 * μ_ε + (1 / 2) * ε ^ 2 * θ ^ 2 * (σ_sq + ε ^ 2 * μ_ε ^ 2) +
            (1 / 6) * ε ^ 3 * θ ^ 3 * E3 + (ε * θ * A) ^ 4 := by
          have hE3_le : ∫ p, (p.1 - p.2) ^ 3 ∂(μa.prod μs) ≤ E3 := le_max_right _ _
          have hc_pos : 0 ≤ (ε * θ) ^ 3 / 6 := by positivity
          linarith [mul_le_mul_of_nonneg_left hE3_le hc_pos,
            show 1 + (ε * θ) * (-ε * μ_ε) + ((ε * θ) ^ 2 / 2) * (σ_sq + ε ^ 2 * μ_ε ^ 2) =
              1 - θ * ε ^ 2 * μ_ε + (1 / 2) * ε ^ 2 * θ ^ 2 * (σ_sq + ε ^ 2 * μ_ε ^ 2) by ring,
            show ((ε * θ) ^ 3 / 6) * E3 = (1 / 6) * ε ^ 3 * θ ^ 3 * E3 by ring]
  have hθ_lt_theta : θ < ssqTheta μ_ε σ_sq := by
    refine hθ.2.trans ?_
    exact div_lt_self (ssqTheta_pos hμ hσ) (by linarith [mul_pos hκ_pos hε])
  have hθ_le : θ ≤ 2 * μ_ε / σ_sq := by rw [← ssqTheta_def]; exact hθ_lt_theta.le
  have hθ2_le : θ ^ 2 ≤ (2 * μ_ε / σ_sq) ^ 2 :=
    pow_le_pow_left₀ hθ0.le hθ_le 2
  have hσ2_le_A4 : σ_sq ^ 2 ≤ A ^ 4 := by nlinarith [hσ, hA0, hσA]
  have hrem_le : (1 / 2) * ε ^ 2 * θ ^ 2 * (σ_sq + ε ^ 2 * μ_ε ^ 2) +
      (1 / 6) * ε ^ 3 * θ ^ 3 * E3 + (ε * θ * A) ^ 4 ≤
      θ * ε ^ 2 * μ_ε * ((θ / ssqTheta μ_ε σ_sq) * (1 + κ₁ * ε)) := by
    have ht1 : (1 / 2) * ε ^ 2 * θ ^ 2 * ε ^ 2 * μ_ε ^ 2 ≤
        (1 / 2) * ε ^ 4 * θ ^ 2 * μ_ε ^ 2 * (A ^ 4 / σ_sq ^ 2) := by
      have h1_le : 1 ≤ A ^ 4 / σ_sq ^ 2 := (one_le_div (by positivity)).mpr hσ2_le_A4
      have hfac : 0 ≤ (1 / 2) * ε ^ 4 * θ ^ 2 * μ_ε ^ 2 := by positivity
      nlinarith
    have ht3 : (1 / 6) * ε ^ 3 * θ ^ 3 * E3 ≤
        (1 / 6) * ε ^ 3 * θ ^ 2 * (2 * μ_ε / σ_sq) * E3 := by
      have hfac : 0 ≤ (1 / 6) * ε ^ 3 * θ ^ 2 * E3 := by positivity
      nlinarith
    have ht4 : (ε * θ * A) ^ 4 ≤ ε ^ 4 * θ ^ 2 * ((2 * μ_ε / σ_sq) ^ 2) * A ^ 4 := by
      have hfac : 0 ≤ ε ^ 4 * θ ^ 2 * A ^ 4 := by positivity
      calc (ε * θ * A) ^ 4 = (ε ^ 4 * θ ^ 2 * A ^ 4) * θ ^ 2 := by ring
        _ ≤ (ε ^ 4 * θ ^ 2 * A ^ 4) * ((2 * μ_ε / σ_sq) ^ 2) :=
            mul_le_mul_of_nonneg_left hθ2_le hfac
        _ = ε ^ 4 * θ ^ 2 * ((2 * μ_ε / σ_sq) ^ 2) * A ^ 4 := by ring
    have hid : (1 / 2) * ε ^ 2 * θ ^ 2 * σ_sq +
        (1 / 2) * ε ^ 4 * θ ^ 2 * μ_ε ^ 2 * (A ^ 4 / σ_sq ^ 2) +
        (1 / 6) * ε ^ 3 * θ ^ 2 * (2 * μ_ε / σ_sq) * E3 +
        ε ^ 4 * θ ^ 2 * ((2 * μ_ε / σ_sq) ^ 2) * A ^ 4 =
        θ * ε ^ 2 * μ_ε * ((θ / ssqTheta μ_ε σ_sq) * (1 + κ₁ * ε)) := by
      dsimp [κ₁]
      rw [ssqTheta_def, ssqKappa1_def]
      have hne_σ : σ_sq ≠ 0 := hσ.ne'
      have hne_μ : μ_ε ≠ 0 := hμ.ne'
      field_simp
      ring
    linarith [show (1 / 2) * ε ^ 2 * θ ^ 2 * (σ_sq + ε ^ 2 * μ_ε ^ 2) =
      (1 / 2) * ε ^ 2 * θ ^ 2 * σ_sq + (1 / 2) * ε ^ 2 * θ ^ 2 * ε ^ 2 * μ_ε ^ 2 by ring]
  linarith

/-- Strict contraction `𝔼[exp (ε * θ * (a - s))] < 1` for every
`θ ∈ Set.Ioo 0 (ssqTheta μ_ε σ_sq / (1 + κ₁ * ε))`. -/
theorem ssq_arrival_sub_service_mgf_lt_one {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε θ : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : 0 < ε)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    (hθ : θ ∈ Set.Ioo 0
      (ssqTheta μ_ε σ_sq / (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε))) :
    ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs) < 1 := by
  have hbound := ssq_arrival_sub_service_mgf_bound ha hs hμ hσ_eq hσ hε hmean_a hmean_s hθ
  have hθ0 : 0 < θ := hθ.1
  have hθ_pos : 0 < ssqTheta μ_ε σ_sq := ssqTheta_pos hμ hσ
  have hA_pos : 0 < A := bound_pos_of_variance_pos ha hs hσ_eq hσ
  have hκ_pos := ssqKappa1_pos hμ hσ (ssqE3_nonneg μa μs) hε hA_pos
  have hden_pos : 0 < 1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε := by positivity
  have hlt1 : (θ / ssqTheta μ_ε σ_sq) * (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε) < 1 := by
    have h := (lt_div_iff₀ hden_pos).mp hθ.2
    rw [div_mul_eq_mul_div, div_lt_one hθ_pos]
    exact h
  have hlhs_pos : 0 < θ * ε ^ 2 * μ_ε *
      (1 - (θ / ssqTheta μ_ε σ_sq) * (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε)) :=
    mul_pos (by positivity) (sub_pos.mpr hlt1)
  linarith

/-! ### 3. Steady-State Scaled MGF Bound, Tail Bound, and Large Deviations -/

/-- **Pre-limit steady-state MGF upper bound for `ε * q`.** Under any invariant probability
measure `π` of `ssqLindleyKernel μa μs`, for every
`θ ∈ Set.Ioo 0 (ssqTheta μ_ε σ_sq / (1 + κ₁ * ε))`, `q ↦ exp (θ * (ε * q))` is `π`-integrable and
`mgf (fun q ↦ ε * q) π θ ≤ (1 - (θ / ssqTheta μ_ε σ_sq) * (1 + κ₁ * ε))⁻¹`. -/
theorem ssq_mgf_scaled_le {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : 0 < ε)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0
      (ssqTheta μ_ε σ_sq / (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε))) :
    Integrable (fun q ↦ Real.exp (θ * (ε * q))) π ∧
      mgf (fun q ↦ ε * q) π θ ≤
        (1 - (θ / ssqTheta μ_ε σ_sq) * (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε))⁻¹ := by
  let θ_ε := ssqTheta μ_ε σ_sq
  let κ₁ := ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A
  have hlt_mean : ∫ a, a ∂μa < ∫ s, s ∂μs := by rw [hmean_a, hmean_s]; nlinarith
  have hmgf_lt1 := ssq_arrival_sub_service_mgf_lt_one ha hs hμ hσ_eq hσ hε hmean_a hmean_s hθ
  have hmgf_lt1' : ∫ p, Real.exp (θ * ε * (p.1 - p.2)) ∂(μa.prod μs) < 1 := by
    have heq : (fun p : ℝ × ℝ ↦ Real.exp (θ * ε * (p.1 - p.2))) =
        fun p ↦ Real.exp (ε * θ * (p.1 - p.2)) := by ext p; ring_nf
    rwa [heq]
  have hint : Integrable (fun q ↦ Real.exp (θ * (ε * q))) π := by
    have h := integrable_exp_of_invariant_ssqLindleyKernel ha hs hπ hε hθ.1
      (by rw [ssqGamma_def]; linarith)
    simpa only [mul_assoc] using h
  refine ⟨hint, ?_⟩
  have hpk := ssq_mgf_steady_state ha hs hlt_mean hπ hε (Or.inl ⟨hθ.1, hmgf_lt1'⟩)
  have hu_le := ssq_unused_mgf_term_le ha hs hε hμ hmean_a hmean_s hπ θ
  have hden_ge := ssq_arrival_sub_service_mgf_bound ha hs hμ hσ_eq hσ hε hmean_a hmean_s hθ
  have hθ0 : 0 < θ := hθ.1
  have hθ_ε_pos : 0 < θ_ε := ssqTheta_pos hμ hσ
  have hA_pos : 0 < A := bound_pos_of_variance_pos ha hs hσ_eq hσ
  have hκ_pos : 0 < κ₁ := ssqKappa1_pos hμ hσ (ssqE3_nonneg μa μs) hε hA_pos
  have h1k_pos : 0 < 1 + κ₁ * ε := by positivity
  have hsub_pos : 0 < 1 - (θ / θ_ε) * (1 + κ₁ * ε) := by
    have h := (lt_div_iff₀ h1k_pos).mp hθ.2
    have h2 : (θ / θ_ε) * (1 + κ₁ * ε) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hθ_ε_pos]; exact h
    exact sub_pos.mpr h2
  have hden_lb_pos : 0 < θ * ε ^ 2 * μ_ε * (1 - (θ / θ_ε) * (1 + κ₁ * ε)) :=
    mul_pos (by positivity) hsub_pos
  have hden_pos : 0 < 1 - ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs) :=
    hden_lb_pos.trans_le hden_ge
  have hmgf_def : mgf (fun q ↦ ε * q) π θ = ∫ q, Real.exp (θ * ε * q) ∂π := by
    simp only [mgf, mul_assoc]
  rw [hmgf_def, hpk]
  calc (1 - ∫ q, (∫ p, Real.exp (-θ * ε * ssqUnused q p.1 p.2) ∂(μa.prod μs)) ∂π) /
        (1 - ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs))
      ≤ (ε ^ 2 * θ * μ_ε) / (1 - ∫ p, Real.exp (ε * θ * (p.1 - p.2)) ∂(μa.prod μs)) :=
        div_le_div_of_nonneg_right hu_le hden_pos.le
    _ ≤ (ε ^ 2 * θ * μ_ε) / (θ * ε ^ 2 * μ_ε * (1 - (θ / θ_ε) * (1 + κ₁ * ε))) :=
        div_le_div_of_nonneg_left (by positivity) hden_lb_pos hden_ge
    _ = (1 - (θ / θ_ε) * (1 + κ₁ * ε))⁻¹ := by
        have hne1 : θ ≠ 0 := hθ0.ne'
        have hne2 : ε ≠ 0 := hε.ne'
        have hne3 : μ_ε ≠ 0 := hμ.ne'
        have hne4 : 1 - (θ / θ_ε) * (1 + κ₁ * ε) ≠ 0 := hsub_pos.ne'
        field_simp

/-- **Pre-limit Heavy-Traffic Exponential Tail Bound for SSQ.** For every `ε ∈ Set.Ioo 0 1` and
every `x > (1 + κ₁ * ε) / ssqTheta μ_ε σ_sq` (reciprocal threshold of
`ssqTheta μ_ε σ_sq / (1 + κ₁ * ε)`), the stationary scaled queue length `ε * q` satisfies both the
sharpened Chernoff bound and the linearized exponential tail bound:
1. `π.real {q | x < ε * q} ≤ (e * θ_ε * x / (1 + κ₁ * ε)) * exp (-θ_ε * x / (1 + κ₁ * ε))`, and
2. `π.real {q | x < ε * q} ≤ e * θ_ε * x * exp (-θ_ε * (1 - κ₁ * ε) * x)`. -/
theorem ssq_tail_bound {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε x : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : ε ∈ Set.Ioo 0 1)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    (hx : (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε) / ssqTheta μ_ε σ_sq < x) :
    let θ_ε := ssqTheta μ_ε σ_sq
    let κ₁ := ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A
    π.real {q : ℝ | x < ε * q} ≤
        (Real.exp 1 * θ_ε * x / (1 + κ₁ * ε)) * Real.exp (-θ_ε * x / (1 + κ₁ * ε)) ∧
      π.real {q : ℝ | x < ε * q} ≤
        Real.exp 1 * θ_ε * x * Real.exp (-θ_ε * (1 - κ₁ * ε) * x) := by
  dsimp only
  set θ_ε := ssqTheta μ_ε σ_sq
  set κ₁ := ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A
  have hε0 : 0 < ε := hε.1
  have hθ_pos : 0 < θ_ε := ssqTheta_pos hμ hσ
  have hA_pos : 0 < A := bound_pos_of_variance_pos ha hs hσ_eq hσ
  have hκ_pos : 0 < κ₁ := ssqKappa1_pos hμ hσ (ssqE3_nonneg μa μs) hε0 hA_pos
  have h1k_pos : 0 < 1 + κ₁ * ε := by linarith [mul_pos hκ_pos hε0]
  let lam : ℝ := θ_ε / (1 + κ₁ * ε)
  have hlam_pos : 0 < lam := div_pos hθ_pos h1k_pos
  have hx_pos : 0 < x := (div_pos h1k_pos hθ_pos).trans hx
  have hx_lam : 1 / lam < x := by
    have hinv : 1 / lam = (1 + κ₁ * ε) / θ_ε := by
      dsimp [lam]; field_simp
    rwa [hinv]
  have hX_nn : 0 ≤ᵐ[π] fun q : ℝ ↦ ε * q := by
    filter_upwards [ae_nonneg_of_invariant_ssqLindleyKernel hπ] with q hq
    exact mul_nonneg hε0.le hq
  have hmgf_lam (θ : ℝ) (hθ_mem : θ ∈ Set.Ioo 0 lam) :
      Integrable (fun q ↦ Real.exp (θ * (ε * q))) π ∧
        mgf (fun q ↦ ε * q) π θ ≤ 1 / (1 - θ / lam) := by
    obtain ⟨hint, hle⟩ := ssq_mgf_scaled_le ha hs hμ hσ_eq hσ hε0 hmean_a hmean_s hπ hθ_mem
    refine ⟨hint, hle.trans_eq ?_⟩
    have hdiv_eq : θ / lam = (θ / θ_ε) * (1 + κ₁ * ε) := by
      dsimp [lam]
      have hne1 : θ_ε ≠ 0 := hθ_pos.ne'
      have hne2 : 1 + κ₁ * ε ≠ 0 := h1k_pos.ne'
      field_simp
    rw [hdiv_eq, one_div]
  have htight := measureReal_gt_le_exp_one_mul_of_mgf_le π hlam_pos hX_nn hmgf_lam hx_lam
  have htight' : π.real {q : ℝ | x < ε * q} ≤
      (Real.exp 1 * θ_ε * x / (1 + κ₁ * ε)) * Real.exp (-θ_ε * x / (1 + κ₁ * ε)) := by
    refine htight.trans_eq ?_
    dsimp [lam]
    have h1 : Real.exp 1 * (θ_ε / (1 + κ₁ * ε)) * x = Real.exp 1 * θ_ε * x / (1 + κ₁ * ε) := by
      ring
    have h2 : -(θ_ε / (1 + κ₁ * ε)) * x = -θ_ε * x / (1 + κ₁ * ε) := by ring
    rw [h1, h2]
  refine ⟨htight', htight'.trans ?_⟩
  have h1_lt : 1 ≤ 1 + κ₁ * ε := by linarith [mul_pos hκ_pos hε0]
  have hpref : Real.exp 1 * θ_ε * x / (1 + κ₁ * ε) ≤ Real.exp 1 * θ_ε * x :=
    div_le_self (by positivity) h1_lt
  have hexp_le : Real.exp (-θ_ε * x / (1 + κ₁ * ε)) ≤
      Real.exp (-θ_ε * (1 - κ₁ * ε) * x) := by
    rw [Real.exp_le_exp]
    have h1m_le : 1 - κ₁ * ε ≤ 1 / (1 + κ₁ * ε) := by
      rw [le_div_iff₀ h1k_pos]
      nlinarith [sq_nonneg (κ₁ * ε)]
    have hmul := mul_le_mul_of_nonpos_left h1m_le
      (show -θ_ε * x ≤ 0 by nlinarith)
    linarith [show (-θ_ε * x) * (1 / (1 + κ₁ * ε)) = -θ_ε * x / (1 + κ₁ * ε) by ring,
      show (-θ_ε * x) * (1 - κ₁ * ε) = -θ_ε * (1 - κ₁ * ε) * x by ring]
  exact mul_le_mul hpref hexp_le (Real.exp_pos _).le (by positivity)

private lemma tendsto_log_upper_bound_rate (C R : ℝ) (hC : 0 < C) :
    Tendsto (fun x : ℝ ↦ (1 / x) * Real.log (C * x * Real.exp (R * x))) atTop (𝓝 R) := by
  have hev : ∀ᶠ x : ℝ in atTop, 1 < x := Filter.eventually_gt_atTop 1
  have heq : (fun x : ℝ ↦ (1 / x) * Real.log (C * x * Real.exp (R * x))) =ᶠ[atTop]
      fun x : ℝ ↦ Real.log C / x + Real.log x / x + R := by
    filter_upwards [hev] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    rw [Real.log_mul (mul_pos hC hx_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hC.ne' hx_pos.ne', Real.log_exp]
    have hne : x ≠ 0 := hx_pos.ne'
    field_simp
  refine Tendsto.congr' heq.symm ?_
  have h1 : Tendsto (fun x : ℝ ↦ Real.log C / x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using (h1.add h2).add (tendsto_const_nhds (x := R))

private lemma eventually_ssq_log_tail_le_add {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : ε ∈ Set.Ioo 0 1)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      0 < π.real {q : ℝ | x < ε * q} →
        (1 / x) * Real.log (π.real {q : ℝ | x < ε * q}) ≤
          -ssqTheta μ_ε σ_sq * (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε) + δ := by
  set θ_ε := ssqTheta μ_ε σ_sq
  set κ₁ := ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A
  set R : ℝ := -θ_ε * (1 - κ₁ * ε)
  let C : ℝ := Real.exp 1 * θ_ε
  have hC : 0 < C := mul_pos (Real.exp_pos 1) (ssqTheta_pos hμ hσ)
  have hlim := tendsto_log_upper_bound_rate C R hC
  have hev_lim : ∀ᶠ x : ℝ in atTop,
      (1 / x) * Real.log (C * x * Real.exp (R * x)) < R + δ :=
    (tendsto_order.mp hlim).2 (R + δ) (by linarith)
  have hev_x : ∀ᶠ x : ℝ in atTop, max ((1 + κ₁ * ε) / θ_ε) 1 < x :=
    Filter.eventually_gt_atTop _
  filter_upwards [hev_lim, hev_x] with x hx_lim hx_gt hp_pos
  have hx_th : (1 + κ₁ * ε) / θ_ε < x := (le_max_left _ _).trans_lt hx_gt
  have hx_pos : 0 < x := zero_lt_one.trans ((le_max_right _ _).trans_lt hx_gt)
  have htail := (ssq_tail_bound ha hs hμ hσ_eq hσ hε hmean_a hmean_s hπ hx_th).2
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos htail) (by positivity)).trans hx_lim.le

/-- **Unconditional `EReal` Large-Deviation Upper Bound for SSQ.**
Mapping zero-probability tails to `⊥ : EReal` (`log 0 = -∞`),
`limsup_{x → ∞} (1 / x) * log ℙ(ε * q > x) ≤ -θ_ε * (1 - κ₁ * ε)`. -/
theorem ssq_large_deviation_ereal {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : ε ∈ Set.Ioo 0 1)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π) :
    let θ_ε := ssqTheta μ_ε σ_sq
    let κ₁ := ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A
    Filter.limsup (fun x : ℝ ↦
      if π.real {q : ℝ | x < ε * q} = 0 then (⊥ : EReal)
      else (((1 / x) * Real.log (π.real {q : ℝ | x < ε * q}) : ℝ) : EReal)) atTop ≤
      ((-θ_ε * (1 - κ₁ * ε) : ℝ) : EReal) := by
  dsimp only
  let R : ℝ := -ssqTheta μ_ε σ_sq * (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε)
  let u : ℝ → EReal := fun x ↦
    if π.real {q : ℝ | x < ε * q} = 0 then (⊥ : EReal)
    else (((1 / x) * Real.log (π.real {q : ℝ | x < ε * q}) : ℝ) : EReal)
  have hle_add (δ : ℝ) (hδ : 0 < δ) : Filter.limsup u atTop ≤ ((R + δ : ℝ) : EReal) := by
    refine Filter.limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ssq_log_tail_le_add ha hs hμ hσ_eq hσ hε hmean_a hmean_s hπ hδ]
      with x hx
    dsimp [u]
    split_ifs with hp0
    · exact bot_le
    · exact EReal.coe_le_coe_iff.mpr (hx (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)))
  change Filter.limsup u atTop ≤ (R : EReal)
  rcases eq_or_ne (Filter.limsup u atTop) ⊤ with htop | hne_top
  · exfalso
    have h1 := hle_add 1 zero_lt_one
    rw [htop] at h1
    exact EReal.coe_ne_top (R + 1) (top_le_iff.mp h1)
  · rcases eq_or_ne (Filter.limsup u atTop) ⊥ with hbot | hne_bot
    · rw [hbot]; exact bot_le
    · lift Filter.limsup u atTop to ℝ using ⟨hne_top, hne_bot⟩ with L hL
      rw [EReal.coe_le_coe_iff]
      by_contra hgt
      push Not at hgt
      have hhalf := hle_add ((L - R) / 2) (by linarith)
      rw [EReal.coe_le_coe_iff] at hhalf
      linarith

/-- **Real-valued `limsup` Large-Deviation Upper Bound for SSQ.**
Whenever the real log-tail ratio is cobounded under `(· ≤ ·)` along `atTop` (for instance when
bounded below) and `0 < π.real {q | x < ε * q}` eventually,
`Filter.limsup (fun x ↦ (1 / x) * log ℙ(ε * q > x)) atTop ≤ -θ_ε * (1 - κ₁ * ε)`. -/
theorem ssq_large_deviation_limsup_le {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : ε ∈ Set.Ioo 0 1)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < π.real {q : ℝ | x < ε * q})
    (hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun x : ℝ ↦ (1 / x) * Real.log (π.real {q : ℝ | x < ε * q}))) :
    Filter.limsup (fun x : ℝ ↦ (1 / x) * Real.log (π.real {q : ℝ | x < ε * q})) atTop ≤
      -ssqTheta μ_ε σ_sq * (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε) := by
  let R : ℝ := -ssqTheta μ_ε σ_sq * (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε)
  let L := Filter.limsup (fun x : ℝ ↦ (1 / x) * Real.log (π.real {q : ℝ | x < ε * q})) atTop
  change L ≤ R
  by_contra hgt
  push Not at hgt
  have hev := (eventually_ssq_log_tail_le_add ha hs hμ hσ_eq hσ hε hmean_a hmean_s hπ
    (δ := (L - R) / 2) (by linarith)).mp (hpos.mono fun _ hp h ↦ h hp)
  have hle := Filter.limsup_le_of_le hcobdd hev
  linarith

/-- **Convergent-Limit Large-Deviation Upper Bound for SSQ.** If
`0 < π.real {q | x < ε * q}` eventually and `(1 / x) * log ℙ(ε * q > x) → L` as `x → ∞`, then
`L ≤ -θ_ε * (1 - κ₁ * ε)`. -/
theorem ssq_large_deviation_of_tendsto {μa μs : Measure ℝ}
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μs] {A μ_ε σ_sq ε L : ℝ}
    (ha : ∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) (hs : ∀ᵐ s ∂μs, s ∈ Set.Icc 0 A)
    (hμ : 0 < μ_ε) (hσ_eq : σ_sq = variance id μa + variance id μs) (hσ : 0 < σ_sq)
    (hε : ε ∈ Set.Ioo 0 1)
    (hmean_a : ∫ a, a ∂μa = μ_ε * (1 - ε)) (hmean_s : ∫ s, s ∂μs = μ_ε)
    {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : (ssqLindleyKernel μa μs).Invariant π)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < π.real {q : ℝ | x < ε * q})
    (htend : Tendsto (fun x : ℝ ↦ (1 / x) * Real.log (π.real {q : ℝ | x < ε * q})) atTop (𝓝 L)) :
    L ≤ -ssqTheta μ_ε σ_sq * (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε) := by
  let R : ℝ := -ssqTheta μ_ε σ_sq * (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε)
  change L ≤ R
  by_contra hgt
  push Not at hgt
  have hev := (eventually_ssq_log_tail_le_add ha hs hμ hσ_eq hσ hε hmean_a hmean_s hπ
    (δ := (L - R) / 2) (by linarith)).mp (hpos.mono fun _ hp h ↦ h hp)
  have hle := le_of_tendsto htend hev
  linarith

/-! ### 4. Scaled Bernoulli SSQ Stationary Measure, Witness, and Counterexample -/

private noncomputable def bernoulliMeasure (M p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac M + ENNReal.ofReal (1 - p) • Measure.dirac 0

private lemma isProbabilityMeasure_bernoulliMeasure {M p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (bernoulliMeasure M p) := by
  refine ⟨?_⟩
  rw [bernoulliMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hp.1.le (sub_pos.mpr hp.2).le, add_sub_cancel, ENNReal.ofReal_one]

private lemma ae_mem_Icc_bernoulliMeasure {M p : ℝ} (hM : 0 < M) :
    ∀ᵐ x ∂(bernoulliMeasure M p), x ∈ Set.Icc 0 M := by
  rw [ae_iff, bernoulliMeasure, add_apply, smul_apply, smul_apply]
  have hmeas : MeasurableSet {a : ℝ | a ∉ Set.Icc 0 M} := measurableSet_Icc.compl
  rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  have hM_not : M ∉ {a : ℝ | a ∉ Set.Icc 0 M} := by simp [hM.le]
  have h0_not : (0 : ℝ) ∉ {a : ℝ | a ∉ Set.Icc 0 M} := by simp [hM.le]
  rw [Set.indicator_of_notMem hM_not, Set.indicator_of_notMem h0_not]
  simp

private lemma integral_bernoulliMeasure {M p : ℝ} (hp : p ∈ Set.Ioo 0 1) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂(bernoulliMeasure M p) = p * f M + (1 - p) * f 0 := by
  have hd1 : Integrable f (ENNReal.ofReal p • Measure.dirac M) :=
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hd2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac 0) :=
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliMeasure, integral_add_measure hd1 hd2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal (sub_pos.mpr hp.2).le]

private lemma lintegral_bernoulliMeasure (M p : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(bernoulliMeasure M p) =
      ENNReal.ofReal p * g M + ENNReal.ofReal (1 - p) * g 0 := by
  rw [bernoulliMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hg, lintegral_dirac' _ hg, smul_eq_mul, smul_eq_mul]

private lemma mean_and_variance_bernoulliMeasure {M p : ℝ} (hM : 0 < M) (hp : p ∈ Set.Ioo 0 1) :
    ∫ x, x ∂(bernoulliMeasure M p) = p * M ∧
      variance id (bernoulliMeasure M p) = p * (1 - p) * M ^ 2 := by
  have : IsProbabilityMeasure (bernoulliMeasure M p) := isProbabilityMeasure_bernoulliMeasure hp
  have hm : ∫ x, x ∂(bernoulliMeasure M p) = p * M := by
    rw [integral_bernoulliMeasure hp (by fun_prop : Measurable fun x : ℝ ↦ x)]; ring
  refine ⟨hm, ?_⟩
  have hlp : MemLp id 2 (bernoulliMeasure M p) :=
    memLp_id_of_ae_mem_Icc (ae_mem_Icc_bernoulliMeasure hM) 2
  rw [variance_eq_sub hlp]
  have hsq : ∫ x, ((id : ℝ → ℝ) ^ 2) x ∂(bernoulliMeasure M p) =
      ∫ x, x ^ 2 ∂(bernoulliMeasure M p) := by simp only [Pi.pow_apply, id_eq]
  have hid : ∫ x, id x ∂(bernoulliMeasure M p) = ∫ x, x ∂(bernoulliMeasure M p) := rfl
  rw [hsq, hid, integral_bernoulliMeasure hp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2), hm]
  ring

private lemma ssqE3_bernoulliMeasure {M pa ps : ℝ} (hM : 0 < M)
    (hpa : pa ∈ Set.Ioo 0 1) (hps : ps ∈ Set.Ioo 0 1) (hle : pa ≤ ps) :
    ssqE3 (bernoulliMeasure M pa) (bernoulliMeasure M ps) = 0 := by
  have : IsProbabilityMeasure (bernoulliMeasure M pa) := isProbabilityMeasure_bernoulliMeasure hpa
  have : IsProbabilityMeasure (bernoulliMeasure M ps) := isProbabilityMeasure_bernoulliMeasure hps
  obtain ⟨-, -, hcube_int⟩ := integral_sub_pow_moments
    (ae_mem_Icc_bernoulliMeasure (p := pa) hM) (ae_mem_Icc_bernoulliMeasure (p := ps) hM)
    (μ_ε := ps * M) (ε := 1 - pa / ps)
    (by
      rw [(mean_and_variance_bernoulliMeasure hM hpa).1]
      have hps_ne : ps ≠ 0 := hps.1.ne'
      field_simp; ring)
    (mean_and_variance_bernoulliMeasure hM hps).1 rfl
  have heval : ∫ x, (x.1 - x.2) ^ 3 ∂((bernoulliMeasure M pa).prod (bernoulliMeasure M ps)) =
      (pa - ps) * M ^ 3 := by
    rw [integral_prod _ hcube_int]
    have hinner (a : ℝ) : ∫ y, (a - y) ^ 3 ∂(bernoulliMeasure M ps) =
        ps * (a - M) ^ 3 + (1 - ps) * a ^ 3 := by
      rw [integral_bernoulliMeasure hps (by fun_prop : Measurable fun y : ℝ ↦ (a - y) ^ 3)]
      ring
    simp_rw [hinner]
    rw [integral_bernoulliMeasure hpa
      (by fun_prop : Measurable fun a : ℝ ↦ ps * (a - M) ^ 3 + (1 - ps) * a ^ 3)]
    ring
  rw [ssqE3_def, heval, max_eq_left]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private noncomputable def bernoulliGeomMeasure (M ρ : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 - ρ) * ρ ^ k) • Measure.dirac (M * (k : ℝ))

private lemma tsum_bernoulliGeom_weights {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    ∑' k : ℕ, ENNReal.ofReal ((1 - ρ) * ρ ^ k) = 1 := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hrew (k : ℕ) : ENNReal.ofReal ((1 - ρ) * ρ ^ k) =
      ENNReal.ofReal (1 - ρ) * (ENNReal.ofReal ρ) ^ k := by
    rw [ENNReal.ofReal_mul h1m.le, ENNReal.ofReal_pow hρ.1.le]
  simp_rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal ρ = ENNReal.ofReal (1 - ρ) := by
    rw [ENNReal.ofReal_sub 1 hρ.1.le, ENNReal.ofReal_one]
  rw [hsub]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1m).ne' ENNReal.ofReal_ne_top

private lemma isProbabilityMeasure_bernoulliGeomMeasure {M ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (bernoulliGeomMeasure M ρ) := by
  refine ⟨?_⟩
  rw [bernoulliGeomMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact tsum_bernoulliGeom_weights hρ

@[fun_prop]
private lemma measurable_ssqNext_comp {α : Type*} [MeasurableSpace α] {q a s : α → ℝ}
    (hq : Measurable q) (ha : Measurable a) (hs : Measurable s) :
    Measurable fun x ↦ ssqNext (q x) (a x) (s x) := by
  have heq : (fun x ↦ ssqNext (q x) (a x) (s x)) = fun x ↦ max (q x + a x - s x) 0 := by
    ext x; exact ssqNext_def _ _ _
  rw [heq]; fun_prop

private lemma ssqLindleyKernel_bernoulli_grid {M pa ps : ℝ} (hM : 0 < M)
    (hpa : pa ∈ Set.Ioo 0 1) (hps : ps ∈ Set.Ioo 0 1) (k : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    ssqLindleyKernel (bernoulliMeasure M pa) (bernoulliMeasure M ps) (M * (k : ℝ)) E =
      ENNReal.ofReal (pa * ps + (1 - pa) * (1 - ps)) * Measure.dirac (M * (k : ℝ)) E +
        ENNReal.ofReal (pa * (1 - ps)) * Measure.dirac (M * ((k + 1 : ℕ) : ℝ)) E +
        ENNReal.ofReal ((1 - pa) * ps) * Measure.dirac (M * ((k - 1 : ℕ) : ℝ)) E := by
  let μa := bernoulliMeasure M pa
  let μs := bernoulliMeasure M ps
  have : IsProbabilityMeasure μa := isProbabilityMeasure_bernoulliMeasure hpa
  have : IsProbabilityMeasure μs := isProbabilityMeasure_bernoulliMeasure hps
  let indE : ℝ → ℝ≥0∞ := E.indicator 1
  have hindE : Measurable indE := measurable_one.indicator hE
  have hlhs : ssqLindleyKernel μa μs (M * (k : ℝ)) E =
      ∫⁻ p, indE (ssqNext (M * (k : ℝ)) p.1 p.2) ∂(μa.prod μs) := by
    rw [← lintegral_indicator_one hE]
    exact lintegral_ssqLindleyKernel μa μs (M * (k : ℝ)) hindE
  rw [hlhs, MeasureTheory.lintegral_prod _ (by fun_prop)]
  have hinner (a : ℝ) : ∫⁻ s, indE (ssqNext (M * (k : ℝ)) a s) ∂μs =
      ENNReal.ofReal ps * indE (ssqNext (M * (k : ℝ)) a M) +
        ENNReal.ofReal (1 - ps) * indE (ssqNext (M * (k : ℝ)) a 0) :=
    lintegral_bernoulliMeasure M ps (by fun_prop)
  simp_rw [hinner]
  rw [lintegral_bernoulliMeasure M pa (by fun_prop)]
  have hk_nn : 0 ≤ M * (k : ℝ) := by positivity
  have hMM : ssqNext (M * (k : ℝ)) M M = M * (k : ℝ) := by
    rw [ssqNext_def, show M * (k : ℝ) + M - M = M * (k : ℝ) by ring, max_eq_left hk_nn]
  have h00 : ssqNext (M * (k : ℝ)) 0 0 = M * (k : ℝ) := by
    rw [ssqNext_def, show M * (k : ℝ) + 0 - 0 = M * (k : ℝ) by ring, max_eq_left hk_nn]
  have hM0 : ssqNext (M * (k : ℝ)) M 0 = M * ((k + 1 : ℕ) : ℝ) := by
    rw [ssqNext_def, Nat.cast_add, Nat.cast_one]
    have h1 : M * (k : ℝ) + M - 0 = M * ((k : ℝ) + 1) := by ring
    rw [h1, max_eq_left (by positivity)]
  have h0M : ssqNext (M * (k : ℝ)) 0 M = M * ((k - 1 : ℕ) : ℝ) := by
    cases k with
    | zero =>
      rw [ssqNext_def]
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub, Nat.zero_sub, max_eq_right
        (neg_nonpos.mpr hM.le)]
    | succ m =>
      rw [ssqNext_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have h1 : M * ((m : ℝ) + 1) + 0 - M = M * (m : ℝ) := by ring
      rw [h1, max_eq_left (by positivity)]
  rw [hMM, h00, hM0, h0M]
  have hdir (q : ℝ) : indE q = Measure.dirac q E := by
    rw [Measure.dirac_apply' q hE]
  simp_rw [hdir]
  have hpa0 := hpa.1.le
  have hpa1 := (sub_pos.mpr hpa.2).le
  have hps0 := hps.1.le
  have hps1 := (sub_pos.mpr hps.2).le
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hpa0, ← ENNReal.ofReal_mul hpa0,
    ← ENNReal.ofReal_mul hpa1, ← ENNReal.ofReal_mul hpa1,
    ENNReal.ofReal_add (mul_nonneg hpa0 hps0) (mul_nonneg hpa1 hps1), add_mul]
  ring

private lemma invariant_bernoulliGeomMeasure {M pa ps : ℝ} (hM : 0 < M)
    (hpa : pa ∈ Set.Ioo 0 1) (hps : ps ∈ Set.Ioo 0 1) (hlt : pa < ps) :
    let ρ := (pa * (1 - ps)) / ((1 - pa) * ps)
    ρ ∈ Set.Ioo 0 1 ∧
      (ssqLindleyKernel (bernoulliMeasure M pa) (bernoulliMeasure M ps)).Invariant
        (bernoulliGeomMeasure M ρ) := by
  dsimp only
  let u : ℝ := pa * (1 - ps)
  let d : ℝ := (1 - pa) * ps
  let r0 : ℝ := pa * ps + (1 - pa) * (1 - ps)
  let ρ : ℝ := u / d
  have hu_pos : 0 < u := mul_pos hpa.1 (sub_pos.mpr hps.2)
  have hd_pos : 0 < d := mul_pos (sub_pos.mpr hpa.2) hps.1
  have hr0_pos : 0 < r0 := add_pos (mul_pos hpa.1 hps.1)
    (mul_pos (sub_pos.mpr hpa.2) (sub_pos.mpr hps.2))
  have hud : u < d := by dsimp [u, d]; linarith
  have hρ : ρ ∈ Set.Ioo 0 1 := ⟨div_pos hu_pos hd_pos, (div_lt_one hd_pos).mpr hud⟩
  refine ⟨hρ, ?_⟩
  let μa := bernoulliMeasure M pa
  let μs := bernoulliMeasure M ps
  have : IsProbabilityMeasure μa := isProbabilityMeasure_bernoulliMeasure hpa
  have : IsProbabilityMeasure μs := isProbabilityMeasure_bernoulliMeasure hps
  rw [Kernel.Invariant]
  ext E hE
  rw [Measure.bind_apply hE (ssqLindleyKernel μa μs).aemeasurable, bernoulliGeomMeasure,
    lintegral_sum_measure, Measure.sum_apply _ hE]
  let w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 - ρ) * ρ ^ k)
  let I : ℕ → ℝ≥0∞ := fun k ↦ Measure.dirac (M * (k : ℝ)) E
  have hterm (k : ℕ) :
      ∫⁻ q, ssqLindleyKernel μa μs q E ∂(w k • Measure.dirac (M * (k : ℝ))) =
        w k * (ENNReal.ofReal r0 * I k + ENNReal.ofReal u * I (k + 1) +
          ENNReal.ofReal d * I (k - 1)) := by
    rw [lintegral_smul_measure,
      lintegral_dirac' _ ((ssqLindleyKernel μa μs).measurable_coe hE), smul_eq_mul,
      ssqLindleyKernel_bernoulli_grid hM hpa hps k hE]
  have hsum_dir (k : ℕ) : (w k • Measure.dirac (M * (k : ℝ))) E = w k * I k := by
    rw [smul_apply, smul_eq_mul]
  rw [tsum_congr hterm, tsum_congr hsum_dir]
  have hdb (k : ℕ) : w k * ENNReal.ofReal u = w (k + 1) * ENNReal.ofReal d := by
    dsimp [w]
    have h1m : 0 ≤ 1 - ρ := (sub_pos.mpr hρ.2).le
    rw [← ENNReal.ofReal_mul (mul_nonneg h1m (pow_nonneg hρ.1.le k)),
      ← ENNReal.ofReal_mul (mul_nonneg h1m (pow_nonneg hρ.1.le (k + 1)))]
    congr 1
    dsimp [ρ]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    rw [pow_succ]
    field_simp
  have hsplit (k : ℕ) :
      w k * (ENNReal.ofReal r0 * I k + ENNReal.ofReal u * I (k + 1) +
          ENNReal.ofReal d * I (k - 1)) =
        (w k * ENNReal.ofReal r0 * I k) + (w (k + 1) * ENNReal.ofReal d * I (k + 1)) +
          (w k * ENNReal.ofReal d * I (k - 1)) := by
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hdb k]
  simp_rw [hsplit, tsum_add]
  rw [tsum_eq_zero_add' (f := fun k ↦ w k * ENNReal.ofReal r0 * I k) CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun k ↦ w k * ENNReal.ofReal d * I (k - 1)) CompleteLattice.summable]
  simp only [Nat.zero_sub, Nat.add_sub_cancel]
  have hshift3 : (∑' k : ℕ, w (k + 1) * ENNReal.ofReal d * I k) =
      w 0 * ENNReal.ofReal u * I 0 + ∑' k : ℕ, w (k + 1) * ENNReal.ofReal u * I (k + 1) := by
    have heq : (fun k : ℕ ↦ w (k + 1) * ENNReal.ofReal d * I k) =
        fun k : ℕ ↦ w k * ENNReal.ofReal u * I k := by
      ext k; rw [← hdb k]
    rw [heq, tsum_eq_zero_add' CompleteLattice.summable]
  rw [hshift3]
  have hprob_sum : ENNReal.ofReal r0 + ENNReal.ofReal d + ENNReal.ofReal u = 1 := by
    rw [← ENNReal.ofReal_add hr0_pos.le hd_pos.le,
      ← ENNReal.ofReal_add (add_pos hr0_pos hd_pos).le hu_pos.le]
    have h1 : r0 + d + u = 1 := by dsimp [r0, d, u]; ring
    rw [h1, ENNReal.ofReal_one]
  have hcombine0 : (w 0 * ENNReal.ofReal r0 * I 0) + (w 0 * ENNReal.ofReal d * I 0) +
      (w 0 * ENNReal.ofReal u * I 0) = w 0 * I 0 := by
    calc (w 0 * ENNReal.ofReal r0 * I 0) + (w 0 * ENNReal.ofReal d * I 0) +
            (w 0 * ENNReal.ofReal u * I 0)
        = w 0 * (ENNReal.ofReal r0 + ENNReal.ofReal d + ENNReal.ofReal u) * I 0 := by ring
      _ = w 0 * I 0 := by rw [hprob_sum, mul_one]
  have hcombine_succ (k : ℕ) :
      (w (k + 1) * ENNReal.ofReal r0 * I (k + 1)) +
        (w (k + 1) * ENNReal.ofReal d * I (k + 1)) +
        (w (k + 1) * ENNReal.ofReal u * I (k + 1)) = w (k + 1) * I (k + 1) := by
    calc (w (k + 1) * ENNReal.ofReal r0 * I (k + 1)) +
            (w (k + 1) * ENNReal.ofReal d * I (k + 1)) +
            (w (k + 1) * ENNReal.ofReal u * I (k + 1))
        = w (k + 1) * (ENNReal.ofReal r0 + ENNReal.ofReal d + ENNReal.ofReal u) * I (k + 1) := by
          ring
      _ = w (k + 1) * I (k + 1) := by rw [hprob_sum, mul_one]
  have hrearr :
      (w 0 * ENNReal.ofReal r0 * I 0 + ∑' k : ℕ, w (k + 1) * ENNReal.ofReal r0 * I (k + 1)) +
        (∑' k : ℕ, w (k + 1) * ENNReal.ofReal d * I (k + 1)) +
        (w 0 * ENNReal.ofReal d * I 0 +
          (w 0 * ENNReal.ofReal u * I 0 + ∑' k : ℕ, w (k + 1) * ENNReal.ofReal u * I (k + 1))) =
      w 0 * I 0 + ∑' k : ℕ, w (k + 1) * I (k + 1) := by
    calc _ = ((w 0 * ENNReal.ofReal r0 * I 0) + (w 0 * ENNReal.ofReal d * I 0) +
              (w 0 * ENNReal.ofReal u * I 0)) +
            ((∑' k : ℕ, w (k + 1) * ENNReal.ofReal r0 * I (k + 1)) +
              (∑' k : ℕ, w (k + 1) * ENNReal.ofReal d * I (k + 1)) +
              (∑' k : ℕ, w (k + 1) * ENNReal.ofReal u * I (k + 1))) := by ac_rfl
      _ = w 0 * I 0 + ∑' k : ℕ, w (k + 1) * I (k + 1) := by
          rw [hcombine0, ← tsum_add, ← tsum_add]
          congr 1
          exact tsum_congr hcombine_succ
  rw [hrearr, ← tsum_eq_zero_add' (f := fun k ↦ w k * I k) CompleteLattice.summable]

private lemma bernoulliGeomMeasure_tail_eq {M ρ ε x : ℝ} (hM : 0 < M) (hρ : ρ ∈ Set.Ioo 0 1)
    (hε : 0 < ε) (hx : 0 ≤ x) :
    (bernoulliGeomMeasure M ρ).real {q : ℝ | x < ε * q} =
      ρ ^ (Nat.floor (x / (ε * M)) + 1) := by
  let n : ℕ := Nat.floor (x / (ε * M))
  have hεM : 0 < ε * M := mul_pos hε hM
  have hmeas_set : MeasurableSet {q : ℝ | x < ε * q} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have hval : bernoulliGeomMeasure M ρ {q : ℝ | x < ε * q} =
      ENNReal.ofReal (ρ ^ (n + 1)) := by
    rw [bernoulliGeomMeasure, Measure.sum_apply _ hmeas_set]
    have hterm (k : ℕ) :
        (ENNReal.ofReal ((1 - ρ) * ρ ^ k) • Measure.dirac (M * (k : ℝ))) {q : ℝ | x < ε * q} =
          if n + 1 ≤ k then ENNReal.ofReal ((1 - ρ) * ρ ^ k) else 0 := by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas_set]
      have hiff : x < ε * (M * (k : ℝ)) ↔ n + 1 ≤ k := by
        rw [show ε * (M * (k : ℝ)) = (ε * M) * (k : ℝ) by ring,
          ← div_lt_iff₀' hεM, ← Nat.floor_lt (div_nonneg hx hεM.le), Nat.lt_iff_add_one_le]
      split_ifs with hk
      · have hm : M * (k : ℝ) ∈ {q : ℝ | x < ε * q} := hiff.mpr hk
        rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
      · have hm : M * (k : ℝ) ∉ {q : ℝ | x < ε * q} := fun h ↦ hk (hiff.mp h)
        rw [Set.indicator_of_notMem hm, mul_zero]
    simp_rw [hterm]
    have htail_sum : ∀ m : ℕ,
        (∑' k : ℕ, if m ≤ k then ENNReal.ofReal ((1 - ρ) * ρ ^ k) else 0) =
          ENNReal.ofReal (ρ ^ m) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.zero_le, ite_true, pow_zero, ENNReal.ofReal_one]
        exact tsum_bernoulliGeom_weights hρ
      | succ m ih =>
        have hshift := tsum_eq_zero_add'
          (f := fun k : ℕ ↦ if m + 1 ≤ k then ENNReal.ofReal ((1 - ρ) * ρ ^ k) else 0)
          CompleteLattice.summable
        have h0 : (if m + 1 ≤ 0 then ENNReal.ofReal ((1 - ρ) * ρ ^ 0) else 0) = 0 := by simp
        simp only [Nat.add_le_add_iff_right] at hshift
        rw [hshift, h0, zero_add]
        have hfac (k : ℕ) :
            (if m ≤ k then ENNReal.ofReal ((1 - ρ) * ρ ^ (k + 1)) else 0) =
              ENNReal.ofReal ρ * (if m ≤ k then ENNReal.ofReal ((1 - ρ) * ρ ^ k) else 0) := by
          split_ifs with hmk
          · rw [← ENNReal.ofReal_mul hρ.1.le]
            congr 1; rw [pow_succ]; ring
          · rw [mul_zero]
        simp_rw [hfac, ENNReal.tsum_mul_left, ih, ← ENNReal.ofReal_mul hρ.1.le, pow_succ']
    exact htail_sum (n + 1)
  rw [Measure.real_def, hval, ENNReal.toReal_ofReal (pow_nonneg hρ.1.le _)]

/-- **Intended-domain non-vacuity witness for the SSQ tail and large-deviation bounds.**
Exhibits an explicit scaled Bernoulli SSQ (`A = 1`, `p_s = 1 / 2`, `ε = 1 / 100`) and its exact
geometric stationary probability measure `π` jointly satisfying all hypotheses of `ssq_tail_bound`,
`ssq_large_deviation_of_tendsto`, and `ssq_large_deviation_limsup_le` with positive pre-limit
decay rate `0 < 1 - κ₁ * ε`, strictly positive tail probabilities `0 < π.real {q | x < ε * q}` for
all `x ≥ 0`, and convergent logarithmic tail limit `L < 0`. -/
theorem exists_ssq_tail_bound_witness :
    ∃ (μa μs π : Measure ℝ) (A μ_ε σ_sq ε L : ℝ),
      IsProbabilityMeasure μa ∧
      IsProbabilityMeasure μs ∧
      IsProbabilityMeasure π ∧
      (∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) ∧
      (∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) ∧
      0 < μ_ε ∧
      σ_sq = variance id μa + variance id μs ∧
      0 < σ_sq ∧
      ε ∈ Set.Ioo 0 1 ∧
      ∫ a, a ∂μa = μ_ε * (1 - ε) ∧
      ∫ s, s ∂μs = μ_ε ∧
      (ssqLindleyKernel μa μs).Invariant π ∧
      0 < 1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε ∧
      (∀ x ≥ 0, 0 < π.real {q : ℝ | x < ε * q}) ∧
      L < 0 ∧
      Tendsto (fun x : ℝ ↦ (1 / x) * Real.log (π.real {q : ℝ | x < ε * q})) atTop (𝓝 L) := by
  let M : ℝ := 1
  let ps : ℝ := 1 / 2
  let ε : ℝ := 1 / 100
  let pa : ℝ := ps * (1 - ε)
  have hM : 0 < M := by norm_num [M]
  have hps : ps ∈ Set.Ioo 0 1 := by constructor <;> norm_num [ps]
  have hε : ε ∈ Set.Ioo 0 1 := by constructor <;> norm_num [ε]
  have hpa : pa ∈ Set.Ioo 0 1 := by constructor <;> norm_num [pa, ps, ε]
  have hlt : pa < ps := by norm_num [pa, ps, ε]
  let μa := bernoulliMeasure M pa
  let μs := bernoulliMeasure M ps
  have hprob_a : IsProbabilityMeasure μa := isProbabilityMeasure_bernoulliMeasure hpa
  have hprob_s : IsProbabilityMeasure μs := isProbabilityMeasure_bernoulliMeasure hps
  obtain ⟨hρ, hinv⟩ := invariant_bernoulliGeomMeasure hM hpa hps hlt
  let ρ : ℝ := (pa * (1 - ps)) / ((1 - pa) * ps)
  let π := bernoulliGeomMeasure M ρ
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_bernoulliGeomMeasure hρ
  let μ_ε : ℝ := ps * M
  let σ_sq : ℝ := variance id μa + variance id μs
  obtain ⟨hma, hva⟩ := mean_and_variance_bernoulliMeasure hM hpa
  obtain ⟨hms, hvs⟩ := mean_and_variance_bernoulliMeasure hM hps
  have hσ_val : σ_sq = 19999 / 40000 := by
    dsimp [σ_sq, μa, μs]; rw [hva, hvs]; norm_num [pa, ps, ε, M]
  have hE3 : ssqE3 μa μs = 0 := ssqE3_bernoulliMeasure hM hpa hps hlt.le
  have hκ_lt : 0 < 1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε := by
    rw [hE3, ssqKappa1_def, hσ_val]
    norm_num [μ_ε, ps, ε, M]
  let θ_true : ℝ := -Real.log ρ / (ε * M)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
  have hsand : Tendsto (fun x : ℝ ↦ -(1 / x) * Real.log (π.real {q : ℝ | x < ε * q}))
      atTop (𝓝 θ_true) := by
    refine tendsto_neg_inv_mul_log_of_const_exp_sandwich (x₀ := 0) (c₁ := ρ) (c₂ := 1)
      hρ.1 zero_lt_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [bernoulliGeomMeasure_tail_eq hM hρ hε.1 hx.le]
      have hfl : (Nat.floor (x / (ε * M)) : ℝ) ≤ x / (ε * M) :=
        Nat.floor_le (div_nonneg hx.le (mul_pos hε.1 hM).le)
      calc ρ * Real.exp (-θ_true * x)
          = ρ * ρ ^ (x / (ε * M)) := by
            rw [Real.rpow_def_of_pos hρ.1]
            congr 2; dsimp only [θ_true]; ring
        _ = ρ ^ (x / (ε * M) + 1) := by
            rw [Real.rpow_add hρ.1, Real.rpow_one, mul_comm]
        _ ≤ ρ ^ ((Nat.floor (x / (ε * M)) : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le (by linarith)
        _ = ρ ^ (Nat.floor (x / (ε * M)) + 1) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
    · rw [bernoulliGeomMeasure_tail_eq hM hρ hε.1 hx.le, one_mul]
      have hlt_fl : x / (ε * M) < (Nat.floor (x / (ε * M)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      calc ρ ^ (Nat.floor (x / (ε * M)) + 1)
          = ρ ^ ((Nat.floor (x / (ε * M)) : ℝ) + 1) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ ρ ^ (x / (ε * M)) :=
            Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hlt_fl.le
        _ = Real.exp (-θ_true * x) := by
            rw [Real.rpow_def_of_pos hρ.1]
            congr 1; dsimp only [θ_true]; ring
  have htend : Tendsto (fun x : ℝ ↦ (1 / x) * Real.log (π.real {q : ℝ | x < ε * q}))
      atTop (𝓝 (-θ_true)) := by
    simpa [neg_mul] using hsand.neg
  refine ⟨μa, μs, π, M, μ_ε, σ_sq, ε, -θ_true, hprob_a, hprob_s, hprob_π,
    ae_mem_Icc_bernoulliMeasure hM, ae_mem_Icc_bernoulliMeasure hM,
    by norm_num [μ_ε, ps, M], rfl, by rw [hσ_val]; norm_num, hε,
    by rw [hma]; norm_num [pa, μ_ε, ps, ε, M], hms, hinv, hκ_lt,
    fun x hx ↦ by
      rw [bernoulliGeomMeasure_tail_eq hM hρ hε.1 hx]
      exact pow_pos hρ.1 _,
    by dsimp [θ_true]; exact neg_lt_zero.mpr (div_pos (neg_pos.mpr hlogρ_neg) (mul_pos hε.1 hM)),
    htend⟩

/-- **Concrete counterexample to the uninverted threshold `x > θ_ε / (1 + κ₁ * ε)`.**
On the scaled Bernoulli SSQ with `A = 100`, `p_s = 1 / 2`, `ε = 1 / 100`, initial law
`ν₀ = Measure.dirac 0`, geometric stationary law `π`, and `x = 1`, every standing SSQ hypothesis
holds together with `x > θ_ε / (1 + κ₁ * ε)` (`≈ 0.02 < 1`) and `0 < 1 - κ₁ * ε`, yet
`ℙ(ε * q > x) = (99 / 101) ^ 2 > 0.96`, whereas
`e * θ_ε * x * exp (-θ_ε * (1 - κ₁ * ε) * x) < 0.061`. -/
theorem exists_ssq_counterexample_uninverted_threshold :
    ∃ (μa μs π ν₀ : Measure ℝ) (A μ_ε σ_sq ε x : ℝ),
      IsProbabilityMeasure μa ∧
      IsProbabilityMeasure μs ∧
      IsProbabilityMeasure π ∧
      IsProbabilityMeasure ν₀ ∧
      (∀ᵐ a ∂μa, a ∈ Set.Icc 0 A) ∧
      (∀ᵐ s ∂μs, s ∈ Set.Icc 0 A) ∧
      0 < μ_ε ∧
      σ_sq = variance id μa + variance id μs ∧
      0 < σ_sq ∧
      ε ∈ Set.Ioo 0 1 ∧
      ∫ a, a ∂μa = μ_ε * (1 - ε) ∧
      ∫ s, s ∂μs = μ_ε ∧
      (ssqLindleyKernel μa μs).Invariant π ∧
      (∀ θ ≤ ssqTheta μ_ε σ_sq, Integrable (fun q ↦ Real.exp (ε * θ * q)) ν₀) ∧
      0 < 1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε ∧
      ssqTheta μ_ε σ_sq / (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε) < x ∧
      Real.exp 1 * ssqTheta μ_ε σ_sq * x *
        Real.exp (-ssqTheta μ_ε σ_sq *
          (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε A * ε) * x) <
        π.real {q : ℝ | x < ε * q} := by
  let M : ℝ := 100
  let ps : ℝ := 1 / 2
  let ε : ℝ := 1 / 100
  let pa : ℝ := ps * (1 - ε)
  let x : ℝ := 1
  have hM : 0 < M := by norm_num [M]
  have hps : ps ∈ Set.Ioo 0 1 := by constructor <;> norm_num [ps]
  have hε : ε ∈ Set.Ioo 0 1 := by constructor <;> norm_num [ε]
  have hpa : pa ∈ Set.Ioo 0 1 := by constructor <;> norm_num [pa, ps, ε]
  have hlt : pa < ps := by norm_num [pa, ps, ε]
  let μa := bernoulliMeasure M pa
  let μs := bernoulliMeasure M ps
  have hprob_a : IsProbabilityMeasure μa := isProbabilityMeasure_bernoulliMeasure hpa
  have hprob_s : IsProbabilityMeasure μs := isProbabilityMeasure_bernoulliMeasure hps
  obtain ⟨hρ, hinv⟩ := invariant_bernoulliGeomMeasure hM hpa hps hlt
  let ρ : ℝ := (pa * (1 - ps)) / ((1 - pa) * ps)
  let π := bernoulliGeomMeasure M ρ
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_bernoulliGeomMeasure hρ
  let ν₀ : Measure ℝ := Measure.dirac 0
  let μ_ε : ℝ := ps * M
  let σ_sq : ℝ := variance id μa + variance id μs
  obtain ⟨hma, hva⟩ := mean_and_variance_bernoulliMeasure hM hpa
  obtain ⟨hms, hvs⟩ := mean_and_variance_bernoulliMeasure hM hps
  have hσ_val : σ_sq = 19999 / 4 := by
    dsimp [σ_sq, μa, μs]; rw [hva, hvs]; norm_num [pa, ps, ε, M]
  have hθ_val : ssqTheta μ_ε σ_sq = 400 / 19999 := by
    rw [ssqTheta_def, hσ_val]; norm_num [μ_ε, ps, M]
  have hE3 : ssqE3 μa μs = 0 := ssqE3_bernoulliMeasure hM hpa hps hlt.le
  have hκ_pos : 0 < ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M :=
    ssqKappa1_pos (by norm_num [μ_ε, ps, M]) (by rw [hσ_val]; norm_num) (by rw [hE3]) hε.1 hM
  have h1mκ_pos : 0 < 1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε := by
    rw [hE3, ssqKappa1_def, hσ_val]
    norm_num [μ_ε, ps, ε, M]
  have hthresh_uninv :
      ssqTheta μ_ε σ_sq / (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε) < x := by
    have hle : ssqTheta μ_ε σ_sq / (1 + ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε) ≤
        ssqTheta μ_ε σ_sq :=
      div_le_self (by rw [hθ_val]; norm_num) (by linarith [mul_pos hκ_pos hε.1])
    refine hle.trans_lt ?_
    rw [hθ_val]; norm_num [x]
  have htail_val : π.real {q : ℝ | x < ε * q} = 9801 / 10201 := by
    rw [bernoulliGeomMeasure_tail_eq hM hρ hε.1 (by norm_num [x])]
    have hdiv1 : x / (ε * M) = 1 := by norm_num [x, ε, M]
    rw [hdiv1, Nat.floor_one]
    norm_num [pa, ps, ε]
  have hrhs_lt : Real.exp 1 * ssqTheta μ_ε σ_sq * x *
      Real.exp (-ssqTheta μ_ε σ_sq *
        (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε) * x) < 9801 / 10201 := by
    have hexp_le1 : Real.exp (-ssqTheta μ_ε σ_sq *
        (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε) * x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 < ssqTheta μ_ε σ_sq *
          (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε) * x :=
        mul_pos (mul_pos (by rw [hθ_val]; norm_num) h1mκ_pos) (by norm_num [x])
      linarith
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    calc Real.exp 1 * ssqTheta μ_ε σ_sq * x *
          Real.exp (-ssqTheta μ_ε σ_sq *
            (1 - ssqKappa1 μ_ε σ_sq (ssqE3 μa μs) ε M * ε) * x)
        ≤ Real.exp 1 * ssqTheta μ_ε σ_sq * x * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1
            (mul_nonneg (mul_nonneg (Real.exp_pos 1).le (by rw [hθ_val]; norm_num))
              (by norm_num [x]))
      _ < 3 * (400 / 19999) * 1 * 1 := by
          rw [hθ_val]; dsimp [x]; nlinarith
      _ < 9801 / 10201 := by norm_num
  have hν₀_mgf : ∀ θ ≤ ssqTheta μ_ε σ_sq, Integrable (fun q ↦ Real.exp (ε * θ * q)) ν₀ := by
    intro θ _
    exact integrable_dirac'
      (by fun_prop : Measurable fun q : ℝ ↦ Real.exp (ε * θ * q)).stronglyMeasurable (by simp)
  refine ⟨μa, μs, π, ν₀, M, μ_ε, σ_sq, ε, x, hprob_a, hprob_s, hprob_π, inferInstance,
    ae_mem_Icc_bernoulliMeasure hM, ae_mem_Icc_bernoulliMeasure hM,
    by norm_num [μ_ε, ps, M], rfl, by rw [hσ_val]; norm_num, hε,
    by rw [hma]; norm_num [pa, μ_ε, ps, ε, M], hms, hinv,
    hν₀_mgf, h1mκ_pos, hthresh_uninv, ?_⟩
  rwa [htail_val]

end Papers.arxiv_2306_10187
