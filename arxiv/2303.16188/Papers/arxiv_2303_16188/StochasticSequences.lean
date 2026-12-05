module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Stochastic Nonnegative Sequence Convergence Lemmas

This module formalizes the stochastic nonnegative sequence lemmas from Appendix B (Lemma B.1) and
Appendix D (Lemma D.2) of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*,
`arXiv:2303.16188v7`.

## Main declarations

- **Expected ratio decay for coupled stochastic sequences (Lemma B.1)**:
  - `Papers.arxiv_2303_16188.integral_div_le_of_superlinear_rec`: expected ratio bound
    $\mathbb{E}[\lambda_{t+1} / \lambda_t] \le 2 (1 - 1 / \alpha)^t s$ under integrated drift
    inequality and geometric decay $\lambda_t \le (1 - 1 / \beta)^t \lambda_0$ with $\beta > 1$,
    together with integrability of $\lambda_{t+1} / \lambda_t$.
  - `Papers.arxiv_2303_16188.integral_div_le_of_superlinear_condExp`: filtration
    conditional-expectation form reducing to `integral_div_le_of_superlinear_rec` via the tower
    property.
- **High-probability uniform geometric bound from expectation decay (Lemma D.2)**:
  - `Papers.arxiv_2303_16188.prob_forall_le_of_integral_geometric`: Markov-union bound converting
    $\mathbb{E}[X_t] \le a (1 - 1 / \alpha)^t$ into a simultaneous high-probability bound
    $X_t \le (a \alpha^2 / \delta) (1 - 1 / (1 + \alpha))^t$ for all $t \in \mathbb{N}$ with
    probability at least $1 - \delta$ (in `ENNReal` measure).
  - `Papers.arxiv_2303_16188.measureReal_forall_le_of_integral_geometric`: real-valued
    probability version via `Measure.real`.

## Source correspondence

- Appendix B (`symmetric-rank-k-preprint.tex`, lines 1489–1560):
  - Lemma B.1:
    `Papers.arxiv_2303_16188.integral_div_le_of_superlinear_rec`,
    `Papers.arxiv_2303_16188.integral_div_le_of_superlinear_condExp`.
- Appendix D (`symmetric-rank-k-preprint.tex`, lines 1728–1737):
  - Lemma D.2:
    `Papers.arxiv_2303_16188.prob_forall_le_of_integral_geometric`,
    `Papers.arxiv_2303_16188.measureReal_forall_le_of_integral_geometric`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2303_16188

private lemma sum_one_sub_inv_pow_le {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 - 1 / β) ^ i ≤ β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hq_nonneg : 0 ≤ 1 - 1 / β := by
    have hdiv : 1 / β ≤ 1 := div_le_one_of_le₀ hβ.le hβ0.le
    linarith
  have hq_lt_one : 1 - 1 / β < 1 := by
    have hpos : 0 < 1 / β := one_div_pos.mpr hβ0
    linarith
  have hsum := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq_nonneg hq_lt_one
  rw [Nat.Ico_zero_eq_range, pow_zero] at hsum
  have hrhs : (1 : ℝ) / (1 - (1 - 1 / β)) = β := by
    field_simp [hβ0.ne']
    ring
  linarith

private lemma sq_one_add_mul_le_exp {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (1 + a * x) ^ 2 ≤ Real.exp (2 * a * x) := by
  have hbase : 1 + a * x ≤ Real.exp (a * x) := by
    linarith [Real.add_one_le_exp (a * x)]
  calc
    (1 + a * x) ^ 2 ≤ (Real.exp (a * x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    _ = Real.exp (2 * a * x) := by
      rw [← Real.exp_nat_mul]
      ring_nf

/-! ### Expected ratio decay for coupled stochastic sequences -/

section Superlinear

private lemma integrable_sq_mul_linear_comb {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {lam δ : Ω → ℝ} {c₁ c_lin B : ℝ}
    (hc₁ : 0 ≤ c₁) (hc_lin : 0 ≤ c_lin)
    (hlam_int : Integrable lam μ) (hδ_int : Integrable δ μ)
    (hlam_nonneg : 0 ≤ᵐ[μ] lam) (hδ_nonneg : 0 ≤ᵐ[μ] δ)
    (hlam_le : ∀ᵐ ω ∂μ, lam ω ≤ B) :
    Integrable (fun ω ↦ (1 + c₁ * lam ω) ^ 2 * (δ ω + c_lin * lam ω)) μ := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (1 + c₁ * lam ω) ^ 2 * (δ ω + c_lin * lam ω)) μ :=
    (((aestronglyMeasurable_const.add
      (hlam_int.aestronglyMeasurable.const_mul c₁)).pow 2).mul
        (hδ_int.aestronglyMeasurable.add (hlam_int.aestronglyMeasurable.const_mul c_lin)))
  have hdom_int : Integrable (fun ω ↦ (1 + c₁ * B) ^ 2 * (δ ω + c_lin * lam ω)) μ :=
    (hδ_int.add (hlam_int.const_mul c_lin)).const_mul ((1 + c₁ * B) ^ 2)
  refine hdom_int.mono' hmeas ?_
  filter_upwards [hlam_nonneg, hδ_nonneg, hlam_le] with ω hlam₀ hδ₀ hlamB
  have hlam₀' : 0 ≤ lam ω := hlam₀
  have hδ₀' : 0 ≤ δ ω := hδ₀
  have hc₁_lam : 0 ≤ c₁ * lam ω := mul_nonneg hc₁ hlam₀'
  have hlin_nonneg : 0 ≤ δ ω + c_lin * lam ω := add_nonneg hδ₀' (mul_nonneg hc_lin hlam₀')
  have hnonneg : 0 ≤ (1 + c₁ * lam ω) ^ 2 * (δ ω + c_lin * lam ω) :=
    mul_nonneg (sq_nonneg _) hlin_nonneg
  rw [Real.norm_of_nonneg hnonneg]
  have hsq_le : (1 + c₁ * lam ω) ^ 2 ≤ (1 + c₁ * B) ^ 2 := by
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    have hmul : c₁ * lam ω ≤ c₁ * B := mul_le_mul_of_nonneg_left hlamB hc₁
    linarith
  exact mul_le_mul_of_nonneg_right hsq_le hlin_nonneg

/-- Expected ratio decay `∫ ω, lam (t + 1) ω / lam t ω ∂μ ≤ 2 * (1 - 1 / α) ^ t * s` (together
with integrability of `ω ↦ lam (t + 1) ω / lam t ω`) for coupled nonnegative random sequences
`lam` and `δ` on a probability space satisfying almost-sure step growth
`lam (t + 1) ≤ (1 + c₁ * lam t) ^ 2 * (δ t + c₃ * lam t) * lam t`, integrated drift decay
`∫ δ (t + 1) ≤ (1 - 1 / α) * ∫ (1 + c₁ * lam t) ^ 2 * (δ t + c₂ * lam t)`, initial bound
`δ 0 + max c₂ c₃ * lam 0 ≤ s`, and geometric decay `lam t ≤ (1 - 1 / β) ^ t * lam₀` for
`1 < α`, `1 < β`, and sufficiently small `lam₀`. -/
theorem integral_div_le_of_superlinear_rec {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {lam δ : ℕ → Ω → ℝ} {c₁ c₂ c₃ s α β lam₀ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hα : 1 < α) (hβ : 1 < β) (hlam₀_nonneg : 0 ≤ lam₀)
    (hlam₀_le : lam₀ ≤ Real.log 2 / (β * (2 * c₁ + max c₂ c₃ * (α / (α - 1)))))
    (hlam_int : ∀ t, Integrable (lam t) μ)
    (hδ_int : ∀ t, Integrable (δ t) μ)
    (hlam_nonneg : ∀ t, 0 ≤ᵐ[μ] lam t)
    (hδ_nonneg : ∀ t, 0 ≤ᵐ[μ] δ t)
    (hlam_step : ∀ t, ∀ᵐ ω ∂μ,
      lam (t + 1) ω ≤ (1 + c₁ * lam t ω) ^ 2 * (δ t ω + c₃ * lam t ω) * lam t ω)
    (hδ_step : ∀ t, ∫ ω, δ (t + 1) ω ∂μ ≤
      (1 - 1 / α) * ∫ ω, (1 + c₁ * lam t ω) ^ 2 * (δ t ω + c₂ * lam t ω) ∂μ)
    (hinit : ∀ᵐ ω ∂μ, δ 0 ω + max c₂ c₃ * lam 0 ω ≤ s)
    (hlam_geom : ∀ t, ∀ᵐ ω ∂μ, lam t ω ≤ (1 - 1 / β) ^ t * lam₀) :
    (∀ t, Integrable (fun ω ↦ lam (t + 1) ω / lam t ω) μ) ∧
      ∀ t, ∫ ω, lam (t + 1) ω / lam t ω ∂μ ≤ 2 * (1 - 1 / α) ^ t * s := by
  let c := max c₂ c₃
  have hc : 0 ≤ c := le_trans hc₃ (le_max_right c₂ c₃)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα_sub_pos : 0 < α - 1 := sub_pos.mpr hα
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have h1α_nonneg : 0 ≤ 1 - 1 / α := by
    have hdiv : 1 / α ≤ 1 := div_le_one_of_le₀ hα.le hα_pos.le
    linarith
  have h1β_nonneg : 0 ≤ 1 - 1 / β := by
    have hdiv : 1 / β ≤ 1 := div_le_one_of_le₀ hβ.le hβ_pos.le
    linarith
  have h1β_le_one : 1 - 1 / β ≤ 1 := by
    have hdiv : 0 ≤ 1 / β := by positivity
    linarith
  let c_tilde := 2 * c₁ + c * (α / (α - 1))
  have hc_tilde_nonneg : 0 ≤ c_tilde := by
    dsimp [c_tilde]
    positivity
  let θ : ℕ → Ω → ℝ := fun t ω ↦ δ t ω + c * lam t ω
  have hθ_int : ∀ t, Integrable (θ t) μ := fun t ↦
    (hδ_int t).add ((hlam_int t).const_mul c)
  have hθ_nonneg : ∀ t, 0 ≤ᵐ[μ] θ t := fun t ↦ by
    filter_upwards [hδ_nonneg t, hlam_nonneg t] with ω hδ₀ hlam₀
    have hδ₀' : 0 ≤ δ t ω := hδ₀
    have hlam₀' : 0 ≤ lam t ω := hlam₀
    dsimp [θ]
    positivity
  have hlam_bdd : ∀ t, ∀ᵐ ω ∂μ, lam t ω ≤ lam₀ := fun t ↦ by
    filter_upwards [hlam_geom t] with ω hω
    have hpow : (1 - 1 / β) ^ t ≤ 1 := pow_le_one₀ h1β_nonneg h1β_le_one
    exact hω.trans (by nlinarith)
  have hdiv_le_ae : ∀ t, ∀ᵐ ω ∂μ,
      lam (t + 1) ω / lam t ω ≤ (1 + c₁ * lam t ω) ^ 2 * θ t ω := fun t ↦ by
    filter_upwards [hlam_nonneg t, hδ_nonneg t, hlam_step t] with ω hlam₀ hδ₀ hstep
    have hlam₀' : 0 ≤ lam t ω := hlam₀
    have hδ₀' : 0 ≤ δ t ω := hδ₀
    rcases hlam₀'.eq_or_lt with hzero | hpos
    · rw [← hzero, div_zero]
      have hθ₀ : 0 ≤ θ t ω := add_nonneg hδ₀' (mul_nonneg hc hlam₀')
      exact mul_nonneg (sq_nonneg _) hθ₀
    · rw [div_le_iff₀ hpos]
      refine hstep.trans ?_
      have hc₃_le : δ t ω + c₃ * lam t ω ≤ θ t ω := by
        dsimp [θ]
        have hm : c₃ * lam t ω ≤ c * lam t ω :=
          mul_le_mul_of_nonneg_right (le_max_right c₂ c₃) hpos.le
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc₃_le (sq_nonneg _)) hpos.le
  have hdiv_int : ∀ t, Integrable (fun ω ↦ lam (t + 1) ω / lam t ω) μ := fun t ↦ by
    have hdom := integrable_sq_mul_linear_comb hc₁ hc
      (hlam_int t) (hδ_int t) (hlam_nonneg t) (hδ_nonneg t) (hlam_bdd t)
    have hmeas : AEStronglyMeasurable (fun ω ↦ lam (t + 1) ω / lam t ω) μ :=
      (hlam_int (t + 1)).aestronglyMeasurable.div₀ (hlam_int t).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [hlam_nonneg (t + 1), hlam_nonneg t, hdiv_le_ae t] with ω h1 h0 hle
    have hdiv_nonneg : 0 ≤ lam (t + 1) ω / lam t ω := div_nonneg h1 h0
    rw [Real.norm_of_nonneg hdiv_nonneg]
    exact hle
  have hθ_step_int : ∀ t, ∫ ω, θ (t + 1) ω ∂μ ≤
      (1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) * ∫ ω, θ t ω ∂μ := by
    intro t
    have hprod_c₂_int := integrable_sq_mul_linear_comb hc₁ hc₂
      (hlam_int t) (hδ_int t) (hlam_nonneg t) (hδ_nonneg t) (hlam_bdd t)
    have hprod_c_int := integrable_sq_mul_linear_comb hc₁ hc
      (hlam_int t) (hδ_int t) (hlam_nonneg t) (hδ_nonneg t) (hlam_bdd t)
    have hδ_le_θ : ∫ ω, (1 + c₁ * lam t ω) ^ 2 * (δ t ω + c₂ * lam t ω) ∂μ ≤
        ∫ ω, (1 + c₁ * lam t ω) ^ 2 * θ t ω ∂μ := by
      refine integral_mono_ae hprod_c₂_int hprod_c_int ?_
      filter_upwards [hlam_nonneg t] with ω hlam₀
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      dsimp [θ]
      have hm : c₂ * lam t ω ≤ c * lam t ω :=
        mul_le_mul_of_nonneg_right (le_max_left c₂ c₃) hlam₀
      linarith
    have hlam_le_prod : ∫ ω, lam (t + 1) ω ∂μ ≤
        ∫ ω, (1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω ∂μ := by
      have hdom_int : Integrable (fun ω ↦ (1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω) μ := by
        have hdom_lam₀ : Integrable (fun ω ↦ ((1 + c₁ * lam t ω) ^ 2 * θ t ω) * lam₀) μ :=
          hprod_c_int.mul_const lam₀
        have hmeas : AEStronglyMeasurable
            (fun ω ↦ (1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω) μ :=
          hprod_c_int.aestronglyMeasurable.mul (hlam_int t).aestronglyMeasurable
        refine hdom_lam₀.mono' hmeas ?_
        filter_upwards [hlam_nonneg t, hθ_nonneg t, hlam_bdd t] with ω hlam₀ hθ₀ hlamB
        have hnonneg : 0 ≤ (1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hθ₀) hlam₀
        rw [Real.norm_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_left hlamB (mul_nonneg (sq_nonneg _) hθ₀)
      refine integral_mono_ae (hlam_int (t + 1)) hdom_int ?_
      filter_upwards [hlam_nonneg t, hlam_step t] with ω hlam₀ hstep
      refine hstep.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hlam₀
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      dsimp [θ]
      have hm : c₃ * lam t ω ≤ c * lam t ω :=
        mul_le_mul_of_nonneg_right (le_max_right c₂ c₃) hlam₀
      linarith
    have hcomb_ae : ∀ᵐ ω ∂μ,
        (1 - 1 / α) * ((1 + c₁ * lam t ω) ^ 2 * θ t ω) +
          c * ((1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω) ≤
          ((1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀)) * θ t ω := by
      filter_upwards [hlam_nonneg t, hθ_nonneg t, hlam_geom t] with ω hlam₀ hθ₀ hgeom
      have h1α_eq : 1 - 1 / α = (α - 1) / α := by
        field_simp [hα_pos.ne']
      have halg : (1 - 1 / α) * ((1 + c₁ * lam t ω) ^ 2 * θ t ω) +
          c * ((1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω) =
          (1 - 1 / α) * (1 + c * (α / (α - 1)) * lam t ω) * (1 + c₁ * lam t ω) ^ 2 * θ t ω := by
        rw [h1α_eq]
        field_simp [hα_pos.ne', hα_sub_pos.ne']
      rw [halg]
      have hexp1 : 1 + c * (α / (α - 1)) * lam t ω ≤
          Real.exp (c * (α / (α - 1)) * lam t ω) := by
        linarith [Real.add_one_le_exp (c * (α / (α - 1)) * lam t ω)]
      have hexp2 : (1 + c₁ * lam t ω) ^ 2 ≤ Real.exp (2 * c₁ * lam t ω) :=
        sq_one_add_mul_le_exp hc₁ hlam₀
      have hprod_exp : (1 + c * (α / (α - 1)) * lam t ω) * (1 + c₁ * lam t ω) ^ 2 ≤
          Real.exp (c_tilde * lam t ω) := by
        calc
          (1 + c * (α / (α - 1)) * lam t ω) * (1 + c₁ * lam t ω) ^ 2
            ≤ Real.exp (c * (α / (α - 1)) * lam t ω) * Real.exp (2 * c₁ * lam t ω) :=
              mul_le_mul hexp1 hexp2 (sq_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (c_tilde * lam t ω) := by
              rw [← Real.exp_add]
              dsimp [c_tilde]
              ring_nf
      have hexp_geom : Real.exp (c_tilde * lam t ω) ≤
          Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) := by
        refine Real.exp_le_exp.mpr ?_
        calc
          c_tilde * lam t ω ≤ c_tilde * ((1 - 1 / β) ^ t * lam₀) :=
            mul_le_mul_of_nonneg_left hgeom hc_tilde_nonneg
          _ = c_tilde * (1 - 1 / β) ^ t * lam₀ := by ring
      have hfactor_le : (1 - 1 / α) * (1 + c * (α / (α - 1)) * lam t ω) *
          (1 + c₁ * lam t ω) ^ 2 ≤
          (1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) := by
        calc
          (1 - 1 / α) * (1 + c * (α / (α - 1)) * lam t ω) * (1 + c₁ * lam t ω) ^ 2
            = (1 - 1 / α) * ((1 + c * (α / (α - 1)) * lam t ω) * (1 + c₁ * lam t ω) ^ 2) := by
              ring
          _ ≤ (1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) :=
              mul_le_mul_of_nonneg_left (hprod_exp.trans hexp_geom) h1α_nonneg
      exact mul_le_mul_of_nonneg_right hfactor_le hθ₀
    have hdom_lam : Integrable (fun ω ↦ (1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω) μ := by
      have hdom_lam₀ : Integrable (fun ω ↦ ((1 + c₁ * lam t ω) ^ 2 * θ t ω) * lam₀) μ :=
        hprod_c_int.mul_const lam₀
      refine hdom_lam₀.mono'
        (hprod_c_int.aestronglyMeasurable.mul (hlam_int t).aestronglyMeasurable) ?_
      filter_upwards [hlam_nonneg t, hθ_nonneg t, hlam_bdd t] with ω hlam₀ hθ₀ hlamB
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hθ₀) hlam₀)]
      exact mul_le_mul_of_nonneg_left hlamB (mul_nonneg (sq_nonneg _) hθ₀)
    calc
      ∫ ω, θ (t + 1) ω ∂μ
        = ∫ ω, δ (t + 1) ω ∂μ + c * ∫ ω, lam (t + 1) ω ∂μ := by
          dsimp [θ]
          rw [integral_add (hδ_int (t + 1)) ((hlam_int (t + 1)).const_mul c),
            integral_const_mul]
      _ ≤ (1 - 1 / α) * ∫ ω, (1 + c₁ * lam t ω) ^ 2 * θ t ω ∂μ +
          c * ∫ ω, (1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω ∂μ := by
          have h1 : ∫ ω, δ (t + 1) ω ∂μ ≤
              (1 - 1 / α) * ∫ ω, (1 + c₁ * lam t ω) ^ 2 * θ t ω ∂μ :=
            (hδ_step t).trans (mul_le_mul_of_nonneg_left hδ_le_θ h1α_nonneg)
          have h2 : c * ∫ ω, lam (t + 1) ω ∂μ ≤
              c * ∫ ω, (1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω ∂μ :=
            mul_le_mul_of_nonneg_left hlam_le_prod hc
          linarith
      _ = ∫ ω, ((1 - 1 / α) * ((1 + c₁ * lam t ω) ^ 2 * θ t ω) +
            c * ((1 + c₁ * lam t ω) ^ 2 * θ t ω * lam t ω)) ∂μ := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hprod_c_int.const_mul _) (hdom_lam.const_mul _)]
      _ ≤ ∫ ω, ((1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀)) * θ t ω ∂μ :=
          integral_mono_ae
            ((hprod_c_int.const_mul _).add (hdom_lam.const_mul _))
            ((hθ_int t).const_mul _) hcomb_ae
      _ = (1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) * ∫ ω, θ t ω ∂μ :=
          integral_const_mul _ _
  have hθ_ind : ∀ t, ∫ ω, θ t ω ∂μ ≤
      (1 - 1 / α) ^ t *
        Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀) *
          ∫ ω, θ 0 ω ∂μ := by
    intro t
    induction t with
    | zero =>
      simp
    | succ t ih =>
      calc
        ∫ ω, θ (t + 1) ω ∂μ
          ≤ (1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) * ∫ ω, θ t ω ∂μ :=
            hθ_step_int t
        _ ≤ (1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
            ((1 - 1 / α) ^ t *
              Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀) *
                ∫ ω, θ 0 ω ∂μ) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg h1α_nonneg (Real.exp_nonneg _))
        _ = (1 - 1 / α) ^ (t + 1) *
            Real.exp (c_tilde * (∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p) * lam₀) *
              ∫ ω, θ 0 ω ∂μ := by
            rw [Finset.sum_range_succ]
            have hexp_eq : Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
                Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀) =
                Real.exp (c_tilde * ((∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) +
                  (1 - 1 / β) ^ t) * lam₀) := by
              rw [← Real.exp_add]
              ring_nf
            calc
              (1 - 1 / α) * Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
                  ((1 - 1 / α) ^ t *
                    Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀) *
                      ∫ ω, θ 0 ω ∂μ)
                = ((1 - 1 / α) * (1 - 1 / α) ^ t) *
                    (Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
                      Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀)) *
                        ∫ ω, θ 0 ω ∂μ := by ring
              _ = (1 - 1 / α) ^ (t + 1) *
                    Real.exp (c_tilde * ((∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) +
                      (1 - 1 / β) ^ t) * lam₀) * ∫ ω, θ 0 ω ∂μ := by
                  rw [← pow_succ', hexp_eq]
  refine ⟨hdiv_int, fun t ↦ ?_⟩
  have hprod_c_int := integrable_sq_mul_linear_comb hc₁ hc
    (hlam_int t) (hδ_int t) (hlam_nonneg t) (hδ_nonneg t) (hlam_bdd t)
  have hdiv_le_exp : ∫ ω, lam (t + 1) ω / lam t ω ∂μ ≤
      Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) * ∫ ω, θ t ω ∂μ := by
    calc
      ∫ ω, lam (t + 1) ω / lam t ω ∂μ
        ≤ ∫ ω, (1 + c₁ * lam t ω) ^ 2 * θ t ω ∂μ :=
          integral_mono_ae (hdiv_int t) hprod_c_int (hdiv_le_ae t)
      _ ≤ ∫ ω, Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) * θ t ω ∂μ := by
          refine integral_mono_ae hprod_c_int ((hθ_int t).const_mul _) ?_
          filter_upwards [hlam_nonneg t, hθ_nonneg t, hlam_geom t] with ω hlam₀ hθ₀ hgeom
          have hsq : (1 + c₁ * lam t ω) ^ 2 ≤ Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) := by
            calc
              (1 + c₁ * lam t ω) ^ 2 ≤ Real.exp (2 * c₁ * lam t ω) :=
                sq_one_add_mul_le_exp hc₁ hlam₀
              _ ≤ Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) := by
                refine Real.exp_le_exp.mpr ?_
                have h2c₁_le : 2 * c₁ ≤ c_tilde := by
                  dsimp [c_tilde]
                  have hterm : 0 ≤ c * (α / (α - 1)) := by positivity
                  linarith
                calc
                  2 * c₁ * lam t ω ≤ c_tilde * lam t ω :=
                    mul_le_mul_of_nonneg_right h2c₁_le hlam₀
                  _ ≤ c_tilde * ((1 - 1 / β) ^ t * lam₀) :=
                    mul_le_mul_of_nonneg_left hgeom hc_tilde_nonneg
                  _ = c_tilde * (1 - 1 / β) ^ t * lam₀ := by ring
          exact mul_le_mul_of_nonneg_right hsq hθ₀
      _ = Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) * ∫ ω, θ t ω ∂μ :=
          integral_const_mul _ _
  have hθ0_le_s : ∫ ω, θ 0 ω ∂μ ≤ s := by
    calc
      ∫ ω, θ 0 ω ∂μ ≤ ∫ _, s ∂μ := integral_mono_ae (hθ_int 0) (integrable_const s) hinit
      _ = s := by simp
  have hexp_le_two : Real.exp (c_tilde * (∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p) * lam₀) ≤
      2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : ∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p ≤ β :=
      sum_one_sub_inv_pow_le hβ (t + 1)
    have h1 : c_tilde * (∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p) * lam₀ ≤
        (β * c_tilde) * lam₀ := by
      calc
        c_tilde * (∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p) * lam₀
          = c_tilde * lam₀ * ∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p := by ring
        _ ≤ c_tilde * lam₀ * β :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hc_tilde_nonneg hlam₀_nonneg)
        _ = (β * c_tilde) * lam₀ := by ring
    rcases hc_tilde_nonneg.eq_or_lt with hc_zero | hc_pos
    · have hzero : (β * c_tilde) * lam₀ = 0 := by rw [← hc_zero, mul_zero, zero_mul]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    · have hβc_pos : 0 < β * c_tilde := mul_pos hβ_pos hc_pos
      have h2 : (β * c_tilde) * lam₀ ≤ Real.log 2 :=
        (le_div_iff₀' hβc_pos).mp hlam₀_le
      linarith
  have hθ0_nonneg : 0 ≤ ∫ ω, θ 0 ω ∂μ := integral_nonneg_of_ae (hθ_nonneg 0)
  have hpow_α_nonneg : 0 ≤ (1 - 1 / α) ^ t := pow_nonneg h1α_nonneg t
  calc
    ∫ ω, lam (t + 1) ω / lam t ω ∂μ
      ≤ Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) * ∫ ω, θ t ω ∂μ := hdiv_le_exp
    _ ≤ Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
        ((1 - 1 / α) ^ t *
          Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀) *
            ∫ ω, θ 0 ω ∂μ) :=
        mul_le_mul_of_nonneg_left (hθ_ind t) (Real.exp_nonneg _)
    _ = (1 - 1 / α) ^ t *
        Real.exp (c_tilde * (∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p) * lam₀) *
          ∫ ω, θ 0 ω ∂μ := by
        rw [Finset.sum_range_succ]
        have hexp_eq : Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
            Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀) =
            Real.exp (c_tilde * ((∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) +
              (1 - 1 / β) ^ t) * lam₀) := by
          rw [← Real.exp_add]
          ring_nf
        calc
          Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
              ((1 - 1 / α) ^ t *
                Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀) *
                  ∫ ω, θ 0 ω ∂μ)
            = (1 - 1 / α) ^ t *
                (Real.exp (c_tilde * (1 - 1 / β) ^ t * lam₀) *
                  Real.exp (c_tilde * (∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) * lam₀)) *
                    ∫ ω, θ 0 ω ∂μ := by ring
          _ = (1 - 1 / α) ^ t *
                Real.exp (c_tilde * ((∑ p ∈ Finset.range t, (1 - 1 / β) ^ p) +
                  (1 - 1 / β) ^ t) * lam₀) * ∫ ω, θ 0 ω ∂μ := by rw [hexp_eq]
    _ ≤ (1 - 1 / α) ^ t * 2 * s := by
        calc
          (1 - 1 / α) ^ t *
              Real.exp (c_tilde * (∑ p ∈ Finset.range (t + 1), (1 - 1 / β) ^ p) * lam₀) *
                ∫ ω, θ 0 ω ∂μ
            ≤ (1 - 1 / α) ^ t * 2 * ∫ ω, θ 0 ω ∂μ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le_two hpow_α_nonneg) hθ0_nonneg
          _ ≤ (1 - 1 / α) ^ t * 2 * s :=
              mul_le_mul_of_nonneg_left hθ0_le_s (mul_nonneg hpow_α_nonneg zero_le_two)
    _ = 2 * (1 - 1 / α) ^ t * s := by ring

/-- Filtration conditional-expectation version of `integral_div_le_of_superlinear_rec`: if the
almost-sure conditional expectation bound
`μ[δ (t + 1) | ℱ t] ≤ᵐ[μ] (1 - 1 / α) * (1 + c₁ * lam t) ^ 2 * (δ t + c₂ * lam t)` holds with
respect to a filtration `ℱ`, then `lam (t + 1) / lam t` is integrable and
`∫ ω, lam (t + 1) ω / lam t ω ∂μ ≤ 2 * (1 - 1 / α) ^ t * s`. -/
theorem integral_div_le_of_superlinear_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {lam δ : ℕ → Ω → ℝ} {c₁ c₂ c₃ s α β lam₀ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hα : 1 < α) (hβ : 1 < β) (hlam₀_nonneg : 0 ≤ lam₀)
    (hlam₀_le : lam₀ ≤ Real.log 2 / (β * (2 * c₁ + max c₂ c₃ * (α / (α - 1)))))
    (hlam_int : ∀ t, Integrable (lam t) μ)
    (hδ_int : ∀ t, Integrable (δ t) μ)
    (hlam_nonneg : ∀ t, 0 ≤ᵐ[μ] lam t)
    (hδ_nonneg : ∀ t, 0 ≤ᵐ[μ] δ t)
    (hlam_step : ∀ t, ∀ᵐ ω ∂μ,
      lam (t + 1) ω ≤ (1 + c₁ * lam t ω) ^ 2 * (δ t ω + c₃ * lam t ω) * lam t ω)
    (hδ_condExp : ∀ t, ∀ᵐ ω ∂μ,
      (μ[δ (t + 1) | ℱ t]) ω ≤
        (1 - 1 / α) * (1 + c₁ * lam t ω) ^ 2 * (δ t ω + c₂ * lam t ω))
    (hinit : ∀ᵐ ω ∂μ, δ 0 ω + max c₂ c₃ * lam 0 ω ≤ s)
    (hlam_geom : ∀ t, ∀ᵐ ω ∂μ, lam t ω ≤ (1 - 1 / β) ^ t * lam₀) :
    (∀ t, Integrable (fun ω ↦ lam (t + 1) ω / lam t ω) μ) ∧
      ∀ t, ∫ ω, lam (t + 1) ω / lam t ω ∂μ ≤ 2 * (1 - 1 / α) ^ t * s := by
  refine integral_div_le_of_superlinear_rec hc₁ hc₂ hc₃ hα hβ hlam₀_nonneg hlam₀_le
    hlam_int hδ_int hlam_nonneg hδ_nonneg hlam_step (fun t ↦ ?_) hinit hlam_geom
  have h1β_nonneg : 0 ≤ 1 - 1 / β := by
    have hβ_pos : 0 < β := zero_lt_one.trans hβ
    have hdiv : 1 / β ≤ 1 := div_le_one_of_le₀ hβ.le hβ_pos.le
    linarith
  have h1β_le_one : 1 - 1 / β ≤ 1 := by
    have hβ_pos : 0 < β := zero_lt_one.trans hβ
    have hdiv : 0 ≤ 1 / β := by positivity
    linarith
  have hlam_bdd : ∀ᵐ ω ∂μ, lam t ω ≤ lam₀ := by
    filter_upwards [hlam_geom t] with ω hω
    have hpow : (1 - 1 / β) ^ t ≤ 1 := pow_le_one₀ h1β_nonneg h1β_le_one
    exact hω.trans (by nlinarith)
  have hrhs_int := integrable_sq_mul_linear_comb hc₁ hc₂
    (hlam_int t) (hδ_int t) (hlam_nonneg t) (hδ_nonneg t) hlam_bdd
  calc
    ∫ ω, δ (t + 1) ω ∂μ
      = ∫ ω, (μ[δ (t + 1) | ℱ t]) ω ∂μ := (integral_condExp (ℱ.le t)).symm
    _ ≤ ∫ ω, (1 - 1 / α) * ((1 + c₁ * lam t ω) ^ 2 * (δ t ω + c₂ * lam t ω)) ∂μ := by
        refine integral_mono_ae integrable_condExp (hrhs_int.const_mul _) ?_
        filter_upwards [hδ_condExp t] with ω hω
        linarith
    _ = (1 - 1 / α) * ∫ ω, (1 + c₁ * lam t ω) ^ 2 * (δ t ω + c₂ * lam t ω) ∂μ :=
        integral_const_mul _ _

end Superlinear

/-! ### High-probability uniform geometric bound from expectation decay -/

section RandomSequenceLinear

/-- If a sequence `X : ℕ → Ω → ℝ` of almost-everywhere nonnegative integrable random variables on a
probability space satisfies `∫ ω, X t ω ∂μ ≤ a * (1 - 1 / α) ^ t` for all `t : ℕ` with `0 ≤ a` and
`1 < α`, then for any `δ ∈ Set.Ioo (0 : ℝ) 1`, simultaneously for all `t : ℕ`,
`X t ω ≤ a * α ^ 2 / δ * (1 - 1 / (1 + α)) ^ t` holds with probability at least
`ENNReal.ofReal (1 - δ)`. -/
theorem prob_forall_le_of_integral_geometric {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {a α δ : ℝ}
    (hX_int : ∀ t, Integrable (X t) μ)
    (hX_nonneg : ∀ t, 0 ≤ᵐ[μ] X t)
    (ha : 0 ≤ a) (hα : 1 < α) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hX_exp : ∀ t, ∫ ω, X t ω ∂μ ≤ a * (1 - 1 / α) ^ t) :
    ENNReal.ofReal (1 - δ) ≤
      μ {ω | ∀ t : ℕ, X t ω ≤ a * α ^ 2 / δ * (1 - 1 / (1 + α)) ^ t} := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have h1α_pos : 0 < 1 + α := by linarith
  let B : ℕ → ℝ := fun t ↦ a * α ^ 2 / δ * (1 - 1 / (1 + α)) ^ t
  let G : Set Ω := {ω | ∀ t : ℕ, X t ω ≤ B t}
  have hG_eq : G = ⋂ t : ℕ, {ω | X t ω ≤ B t} := by
    ext ω
    simp [G]
  have hG_null : NullMeasurableSet G μ := by
    rw [hG_eq]
    exact NullMeasurableSet.iInter fun t ↦
      nullMeasurableSet_le (hX_int t).aemeasurable aemeasurable_const
  change ENNReal.ofReal (1 - δ) ≤ μ G
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hzero_ae : ∀ t, X t =ᵐ[μ] 0 := by
      intro t
      have hint_le : ∫ ω, X t ω ∂μ ≤ 0 := by simpa using hX_exp t
      have hint_ge : 0 ≤ ∫ ω, X t ω ∂μ := integral_nonneg_of_ae (hX_nonneg t)
      exact (integral_eq_zero_iff_of_nonneg_ae (hX_nonneg t) (hX_int t)).mp
        (le_antisymm hint_le hint_ge)
    have hall_zero : ∀ᵐ ω ∂μ, ω ∈ G := by
      filter_upwards [ae_all_iff.mpr hzero_ae] with ω hω t
      simp [B, hω t]
    have hμG : μ G = 1 := (mem_ae_iff_prob_eq_one₀ hG_null).mp hall_zero
    rw [hμG]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  · have hcompl_eq : Gᶜ = ⋃ t : ℕ, {ω | B t < X t ω} := by
      ext ω
      simp [G]
    have hB_pos : ∀ t, 0 < B t := by
      intro t
      dsimp [B]
      have hbase_pos : 0 < 1 - 1 / (1 + α) := by
        have hdiv : 1 / (1 + α) < 1 := (div_lt_one h1α_pos).mpr (by linarith)
        linarith
      positivity
    have hratio : (1 - 1 / α) / (1 - 1 / (1 + α)) = 1 - 1 / α ^ 2 := by
      have hne1 : 1 - 1 / (1 + α) ≠ 0 := by
        have hdiv : 1 / (1 + α) < 1 := (div_lt_one h1α_pos).mpr (by linarith)
        linarith
      field_simp [hα_pos.ne', h1α_pos.ne', hne1]
      ring
    have hmarkov : ∀ t, μ {ω | B t < X t ω} ≤
        ENNReal.ofReal (δ / α ^ 2) * ENNReal.ofReal (1 - 1 / α ^ 2) ^ t := by
      intro t
      have hB_enn_pos : 0 < ENNReal.ofReal (B t) := ENNReal.ofReal_pos.mpr (hB_pos t)
      have hB_enn_ne_zero : ENNReal.ofReal (B t) ≠ 0 := hB_enn_pos.ne'
      have hB_enn_ne_top : ENNReal.ofReal (B t) ≠ ∞ := ENNReal.ofReal_ne_top
      have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (X t ω)) μ :=
        (hX_int t).aemeasurable.ennreal_ofReal
      have hm := mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal (B t))
      have hlint_eq : ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ = ENNReal.ofReal (∫ ω, X t ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hX_int t) (hX_nonneg t)).symm
      have hsub : {ω | B t < X t ω} ⊆ {ω | ENNReal.ofReal (B t) ≤ ENNReal.ofReal (X t ω)} := by
        intro ω hω
        exact ENNReal.ofReal_le_ofReal hω.le
      have hm' : ENNReal.ofReal (B t) * μ {ω | B t < X t ω} ≤
          ENNReal.ofReal (a * (1 - 1 / α) ^ t) := by
        calc
          ENNReal.ofReal (B t) * μ {ω | B t < X t ω}
            ≤ ENNReal.ofReal (B t) *
                μ {ω | ENNReal.ofReal (B t) ≤ ENNReal.ofReal (X t ω)} := by
              gcongr
          _ ≤ ∫⁻ ω, ENNReal.ofReal (X t ω) ∂μ := hm
          _ = ENNReal.ofReal (∫ ω, X t ω ∂μ) := hlint_eq
          _ ≤ ENNReal.ofReal (a * (1 - 1 / α) ^ t) := ENNReal.ofReal_le_ofReal (hX_exp t)
      have hquot : ENNReal.ofReal (a * (1 - 1 / α) ^ t) / ENNReal.ofReal (B t) =
          ENNReal.ofReal (δ / α ^ 2) * ENNReal.ofReal (1 - 1 / α ^ 2) ^ t := by
        rw [← ENNReal.ofReal_div_of_pos (hB_pos t)]
        have hdiv_real : a * (1 - 1 / α) ^ t / B t =
            (δ / α ^ 2) * (1 - 1 / α ^ 2) ^ t := by
          dsimp [B]
          calc
            a * (1 - 1 / α) ^ t / (a * α ^ 2 / δ * (1 - 1 / (1 + α)) ^ t)
              = (a / (a * α ^ 2 / δ)) * ((1 - 1 / α) ^ t / (1 - 1 / (1 + α)) ^ t) := by ring
            _ = (δ / α ^ 2) * ((1 - 1 / α) / (1 - 1 / (1 + α))) ^ t := by
              rw [← div_pow]
              congr 1
              field_simp [ha_pos.ne', hα_pos.ne', hδ0.ne']
            _ = (δ / α ^ 2) * (1 - 1 / α ^ 2) ^ t := by rw [hratio]
        rw [hdiv_real]
        have hr_nn : 0 ≤ 1 - 1 / α ^ 2 := by
          have hd : 1 / α ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
          linarith
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr_nn]
      rw [← hquot, ENNReal.le_div_iff_mul_le (Or.inl hB_enn_ne_zero) (Or.inl hB_enn_ne_top),
        mul_comm]
      exact hm'
    have hcompl_le : μ Gᶜ ≤ ENNReal.ofReal δ := by
      rw [hcompl_eq]
      calc
        μ (⋃ t : ℕ, {ω | B t < X t ω})
          ≤ ∑' t : ℕ, μ {ω | B t < X t ω} := measure_iUnion_le _
        _ ≤ ∑' t : ℕ, ENNReal.ofReal (δ / α ^ 2) * ENNReal.ofReal (1 - 1 / α ^ 2) ^ t :=
            tsum_le_tsum hmarkov
        _ = ENNReal.ofReal (δ / α ^ 2) * (1 - ENNReal.ofReal (1 - 1 / α ^ 2))⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        _ = ENNReal.ofReal δ := by
            have hr_nn : 0 ≤ 1 - 1 / α ^ 2 := by
              have hd : 1 / α ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
              linarith
            have hsub_enn : 1 - ENNReal.ofReal (1 - 1 / α ^ 2) =
                ENNReal.ofReal (1 / α ^ 2) := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_nn]
              ring_nf
            rw [hsub_enn, ← ENNReal.ofReal_inv_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp [hα_pos.ne']
    have hprob_compl : μ Gᶜ = 1 - μ G := prob_compl_eq_one_sub₀ hG_null
    have h1_sub : 1 - ENNReal.ofReal δ ≤ μ G := by
      have hle : 1 - μ G ≤ ENNReal.ofReal δ := hprob_compl ▸ hcompl_le
      have hadd : 1 ≤ μ G + ENNReal.ofReal δ := tsub_le_iff_left.mp hle
      rw [add_comm] at hadd
      exact tsub_le_iff_left.mpr hadd
    have hofReal_sub : ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
    exact hofReal_sub.trans_le h1_sub

/-- Real-valued (`Measure.real`) probability version of
`prob_forall_le_of_integral_geometric`. -/
theorem measureReal_forall_le_of_integral_geometric {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {a α δ : ℝ}
    (hX_int : ∀ t, Integrable (X t) μ)
    (hX_nonneg : ∀ t, 0 ≤ᵐ[μ] X t)
    (ha : 0 ≤ a) (hα : 1 < α) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hX_exp : ∀ t, ∫ ω, X t ω ∂μ ≤ a * (1 - 1 / α) ^ t) :
    1 - δ ≤ μ.real {ω | ∀ t : ℕ, X t ω ≤ a * α ^ 2 / δ * (1 - 1 / (1 + α)) ^ t} := by
  have hprob := prob_forall_le_of_integral_geometric hX_int hX_nonneg ha hα hδ hX_exp
  have h1δ_nonneg : 0 ≤ 1 - δ := by linarith [hδ.2]
  rw [Measure.real, ← ENNReal.toReal_ofReal h1δ_nonneg]
  exact ENNReal.toReal_mono (measure_ne_top μ _) hprob

end RandomSequenceLinear

end Papers.arxiv_2303_16188
