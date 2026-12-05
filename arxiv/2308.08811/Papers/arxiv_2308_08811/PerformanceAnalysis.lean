module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini, "Secrecy Outage Probability
Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users", arXiv:2308.08811 (v1),
https://arxiv.org/abs/2308.08811v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08811/README.md. -/

public import Papers.arxiv_2308_08811.AsymptoticOutage

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Performance Trends, Decoding-Order Optimality, and Optimal Power Allocation

Formalization of Section V of Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini,
*Secrecy Outage Probability Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users*,
`arXiv:2308.08811v1`:

- **Canonical Rayleigh fading pair construction**:
  `Papers.arxiv_2308_08811.exists_rayleigh_fading_pair`.
- **Section V.A — Monotonicity in threshold secrecy rates and antitonicity in SNR**:
  `Papers.arxiv_2308_08811.monotoneOn_exactSop₁_rth`,
  `Papers.arxiv_2308_08811.monotoneOn_exactSop₂_rth`,
  `Papers.arxiv_2308_08811.strictMonoOn_exactSop₁_rth`,
  `Papers.arxiv_2308_08811.strictMonoOn_exactSop₂_rth`,
  `Papers.arxiv_2308_08811.strictAntiOn_exactSop₁_rho`,
  `Papers.arxiv_2308_08811.strictAntiOn_exactSop₂_rho`,
  `Papers.arxiv_2308_08811.strictAnti_exactSop₁_receivedSnr`, and
  `Papers.arxiv_2308_08811.strictAnti_exactSop₂_receivedSnr`.
- **Section V.B — Optimality of decoding order $\mathbf{D}_2$ vs order $\mathbf{D}_1$**:
  `Papers.arxiv_2308_08811.exactSop₁_le_exactSop₁C` and
  `Papers.arxiv_2308_08811.exactSop₂_le_exactSop₂C`.
- **Section V.C — Contradictory distance effect, continuity in $\alpha$, and interior optimal PA**:
  `Papers.arxiv_2308_08811.contradictory_distance_effect_on_sop`,
  `Papers.arxiv_2308_08811.continuousOn_exactSop₁_Icc`,
  `Papers.arxiv_2308_08811.continuousOn_exactSop₂_Icc`,
  `Papers.arxiv_2308_08811.exists_interior_isMinOn_exactSop₁`, and
  `Papers.arxiv_2308_08811.exists_interior_isMinOn_exactSop₂`.
- **Joint intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2308_08811.exists_intended_noma_pa_witness` and
  `Papers.arxiv_2308_08811.exists_intended_noma_rayleigh_witness`.

## Source correspondence

- `R1.tex`: Section V.A, Section V.B, and
  Section V.C.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ComplexOrder

namespace Papers.arxiv_2308_08811

/-! ### Private Analytic and Symmetry Helpers -/

private lemma setIntegral_lt_setIntegral_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0))
    (hlt : ∀ y ∈ Set.Ioi (0 : ℝ), f y < g y) :
    (∫ y in Set.Ioi (0 : ℝ), f y) < ∫ y in Set.Ioi (0 : ℝ), g y := by
  rw [← sub_pos, ← integral_sub hg hf]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun y ↦ g y - f y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
    exact sub_nonneg.2 (hlt y hy).le
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg (hg.sub hf),
    Measure.restrict_apply' measurableSet_Ioi]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun y ↦ g y - f y) ∩ Set.Ioi (0 : ℝ) := by
    intro y hy
    exact ⟨sub_ne_zero.2 (hlt y hy).ne', hy⟩
  exact lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ))) (measure_mono hsub)

private lemma pathLossMean_one_neg_one (lam : ℝ) :
    pathLossMean 1 lam (-1) = lam := by
  rw [pathLossMean_def, one_mul, neg_neg, Real.rpow_one]

private lemma exactSop₁_eq_of_ge_alpha1b {α β ρt lam₁ lam₂ rth₁ : ℝ}
    (hge : alpha1b β rth₁ ≤ α) :
    exactSop₁ α β ρt lam₁ lam₂ rth₁ =
      1 - (1 / lam₂) * ∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
          y₁ / lam₂) := by
  have hnot1 : ¬ (alpha1a β rth₁ < α ∧ α < alpha1b β rth₁) := fun h ↦ not_lt.2 hge h.2
  rw [exactSop₁_def, ite_eq_right hnot1, ite_eq_left hge]

private lemma sop₁Numerator_pos {α ρt rth₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρt) (hrth : 0 ≤ rth₁) (hy : 0 < y) :
    0 < sop₁Numerator α ρt rth₁ y := by
  rw [sop₁Numerator_def]
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα₁
  have h1 : 0 ≤ ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * y * ρt + 1) := by positivity
  have h2 : 0 < α * y * ρt * (2 : ℝ) ^ rth₁ := by positivity
  linarith

private lemma sop₁Denominator_decomp (α β ρt rth₁ y : ℝ) :
    sop₁Denominator α β ρt rth₁ y =
      ρt * (1 - α) * (1 + y * ρt) * (α * (1 - β) - β * ((2 : ℝ) ^ rth₁ - 1)) +
        α * ρt * (α + β * (1 - α)) := by
  rw [sop₁Denominator_def]
  ring

private lemma sop₁Denominator_ge_sq_mul {α β ρt rth₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hρ : 0 < ρt)
    (hge : alpha1b β rth₁ ≤ α) (hy : 0 ≤ y) :
    α ^ 2 * ρt ≤ sop₁Denominator α β ρt rth₁ y := by
  rw [sop₁Denominator_decomp]
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα₁
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hdiff : 0 ≤ α * (1 - β) - β * ((2 : ℝ) ^ rth₁ - 1) := by
    rw [alpha1b_def, div_le_iff₀ h1β] at hge
    linarith
  have hterm1 : 0 ≤ ρt * (1 - α) * (1 + y * ρt) *
      (α * (1 - β) - β * ((2 : ℝ) ^ rth₁ - 1)) := by
    positivity
  have hterm2 : α ^ 2 * ρt ≤ α * ρt * (α + β * (1 - α)) := by
    have hβ1α : 0 ≤ α * ρt * (β * (1 - α)) := by positivity
    linarith
  linarith

private lemma sop₁Denominator_pos_of_ge_alpha1b {α β ρt rth₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hρ : 0 < ρt)
    (hge : alpha1b β rth₁ ≤ α) (hy : 0 ≤ y) :
    0 < sop₁Denominator α β ρt rth₁ y :=
  lt_of_lt_of_le (by positivity : 0 < α ^ 2 * ρt)
    (sop₁Denominator_ge_sq_mul hα₀ hα₁ hβ₀ hβ₁ hρ hge hy)

private lemma integrableOn_exp_neg_div_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(y / lam))) (Set.Ioi 0) := by
  have h := integrableOn_exp_sub_mul_Ioi (0 : ℝ) (inv_pos.2 hlam)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  ring_nf

private lemma integral_exp_neg_div_Ioi {lam : ℝ} (hlam : 0 < lam) :
    (1 / lam) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y / lam)) = 1 := by
  have h := integral_exp_sub_mul_Ioi (0 : ℝ) (inv_pos.2 hlam)
  simp only [zero_sub, Real.exp_zero, ← one_div] at h
  convert h using 3
  ext y
  ring_nf

private lemma integrableOn_sop₁_exp {α β ρt lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₁)
    (hge : alpha1b β rth₁ ≤ α) :
    IntegrableOn (fun y₁ : ℝ ↦
      Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
        y₁ / lam₂)) (Set.Ioi 0) := by
  have hmeas : Measurable (fun y₁ : ℝ ↦
      Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
        y₁ / lam₂)) := by
    simp_rw [sop₁Numerator_def, sop₁Denominator_def]
    fun_prop
  refine (integrableOn_exp_neg_div_Ioi hlam₂).mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
  have hy0 : 0 < y := hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hN : 0 < sop₁Numerator α ρt rth₁ y := sop₁Numerator_pos hα₀ hα₁ hρ hrth hy0
  have hD : 0 < sop₁Denominator α β ρt rth₁ y :=
    sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁ hβ₀ hβ₁ hρ hge hy0.le
  have hdiv : 0 ≤ sop₁Numerator α ρt rth₁ y / (sop₁Denominator α β ρt rth₁ y * lam₁) :=
    div_nonneg hN.le (mul_pos hD hlam₁).le
  rw [neg_div]
  linarith

/-! ### Canonical Rayleigh Fading Pair Existence -/

/-- For any positive path-loss constant `Lp` and distances `d₁, d₂ > 0`, there exists a canonical
probability space `(Ω, P)` supporting independent complex channel gains `h₁, h₂ : Ω → ℂ` that
undergo Rayleigh fading with path-loss parameters `(Lp, d₁, e)` and `(Lp, d₂, e)`. -/
theorem exists_rayleigh_fading_pair {Lp d₁ d₂ : ℝ} (hLp : 0 < Lp) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (e : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h₁ h₂ : Ω → ℂ),
      IndepFun h₁ h₂ P ∧ IsRayleighFading P h₁ Lp d₁ e ∧ IsRayleighFading P h₂ Lp d₂ e := by
  have hlam₁ : 0 < pathLossMean Lp d₁ e := pathLossMean_pos hLp hd₁ e
  have hlam₂ : 0 < pathLossMean Lp d₂ e := pathLossMean_pos hLp hd₂ e
  let d : Fin 2 → ℂ := ![(pathLossMean Lp d₁ e : ℂ), (pathLossMean Lp d₂ e : ℂ)]
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  let P : Measure (Fin 2 → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp [d, hlam₁.le, hlam₂.le]
  have hZ : HasLaw (id : (Fin 2 → ℂ) → (Fin 2 → ℂ)) P P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hind : IndepFun (fun ω : Fin 2 → ℂ ↦ ω 0) (fun ω : Fin 2 → ℂ ↦ ω 1) P :=
    indepFun_eval_properComplexGaussian_of_diagonal hZ hC (by simp [C])
  have hh₁ : IsRayleighFading P (fun ω : Fin 2 → ℂ ↦ ω 0) Lp d₁ e :=
    isRayleighFading_of_properComplexGaussian hZ hC 0 (by simp [C, d]) hlam₁
  have hh₂ : IsRayleighFading P (fun ω : Fin 2 → ℂ ↦ ω 1) Lp d₂ e :=
    isRayleighFading_of_properComplexGaussian hZ hC 1 (by simp [C, d]) hlam₂
  exact ⟨Fin 2 → ℂ, inferInstance, P, inferInstance, fun ω ↦ ω 0, fun ω ↦ ω 1, hind, hh₁, hh₂⟩

/-! ### Section V.A: Monotonicity in Threshold Rates and Antitonicity in SNR -/

/-- Exact near-user SOP $s_1$ under decoding order $\mathbf{D}_2$ is monotonically nondecreasing in
the target secrecy rate $R_{s1}^{th} \ge 0$. -/
theorem monotoneOn_exactSop₁_rth {α β ρt lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    MonotoneOn (fun rth₁ ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  obtain ⟨Ω, _, P, _, h₁, h₂, hind, hh₁, hh₂⟩ :=
    exists_rayleigh_fading_pair zero_lt_one hlam₁ hlam₂ (-1)
  have h1 := secrecyOutageProb₁_D₂_eq hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀ hβ₁ hρ hr₁
  have h2 := secrecyOutageProb₁_D₂_eq hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀ hβ₁ hρ hr₂
  rw [pathLossMean_one_neg_one, pathLossMean_one_neg_one] at h1 h2
  dsimp only
  rw [← h1, ← h2, secrecyOutageProb₁_def, secrecyOutageProb₁_def]
  refine measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hω hle) (measure_ne_top P _)

/-- Exact far-user SOP $s_2$ under decoding order $\mathbf{D}_2$ is monotonically nondecreasing in
the target secrecy rate $R_{s2}^{th} \ge 0$. -/
theorem monotoneOn_exactSop₂_rth {α β ρt lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    MonotoneOn (fun rth₂ ↦ exactSop₂ α β ρt lam₁ lam₂ rth₂) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  obtain ⟨Ω, _, P, _, h₁, h₂, hind, hh₁, hh₂⟩ :=
    exists_rayleigh_fading_pair zero_lt_one hlam₁ hlam₂ (-1)
  have h1 := secrecyOutageProb₂_D₂_eq hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀ hβ₁ hρ hr₁
  have h2 := secrecyOutageProb₂_D₂_eq hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀ hβ₁ hρ hr₂
  rw [pathLossMean_one_neg_one, pathLossMean_one_neg_one] at h1 h2
  dsimp only
  rw [← h1, ← h2, secrecyOutageProb₂_def, secrecyOutageProb₂_def]
  refine measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hω hle) (measure_ne_top P _)

/-- In the active power allocation regime $\alpha_{1b}(\beta, R_{s1}^{th}) \le \alpha$, the
near-user SOP $s_1$ is strictly increasing in the target secrecy rate $R_{s1}^{th} \ge 0$. -/
theorem strictMonoOn_exactSop₁_rth {α β ρt lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    StrictMonoOn (fun rth₁ ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁)
      {rth₁ : ℝ | 0 ≤ rth₁ ∧ alpha1b β rth₁ ≤ α} := by
  rintro r₁ ⟨hr₁, hge₁⟩ r₂ ⟨hr₂, hge₂⟩ hlt
  dsimp only
  rw [exactSop₁_eq_of_ge_alpha1b hge₁, exactSop₁_eq_of_ge_alpha1b hge₂]
  have hint :
      (∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt r₂ y₁) / (sop₁Denominator α β ρt r₂ y₁ * lam₁) -
          y₁ / lam₂)) <
      ∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt r₁ y₁) / (sop₁Denominator α β ρt r₁ y₁ * lam₁) -
          y₁ / lam₂) := by
    refine setIntegral_lt_setIntegral_Ioi
      (integrableOn_sop₁_exp hα₀ hα₁.le hβ₀ hβ₁ hρ hlam₁ hlam₂ hr₂ hge₂)
      (integrableOn_sop₁_exp hα₀ hα₁.le hβ₀ hβ₁ hρ hlam₁ hlam₂ hr₁ hge₁)
      fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [Real.exp_lt_exp, sub_lt_sub_iff_right, neg_div, neg_div, neg_lt_neg_iff]
    have hD₁ : 0 < sop₁Denominator α β ρt r₁ y :=
      sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁.le hβ₀ hβ₁ hρ hge₁ hy0.le
    have hD₂ : 0 < sop₁Denominator α β ρt r₂ y :=
      sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁.le hβ₀ hβ₁ hρ hge₂ hy0.le
    have hN₁ : 0 < sop₁Numerator α ρt r₁ y := sop₁Numerator_pos hα₀ hα₁.le hρ hr₁ hy0
    rw [div_lt_div_iff₀ (mul_pos hD₁ hlam₁) (mul_pos hD₂ hlam₁)]
    have hpi : (2 : ℝ) ^ r₁ < (2 : ℝ) ^ r₂ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    have h1α : 0 < 1 - α := sub_pos.2 hα₁
    have hN_diff : 0 < sop₁Numerator α ρt r₂ y - sop₁Numerator α ρt r₁ y := by
      have h_id : sop₁Numerator α ρt r₂ y - sop₁Numerator α ρt r₁ y =
          ((2 : ℝ) ^ r₂ - (2 : ℝ) ^ r₁) * (y * ρt + 1) := by
        rw [sop₁Numerator_def, sop₁Numerator_def]
        ring
      rw [h_id]
      exact mul_pos (sub_pos.2 hpi) (by positivity)
    have hD_diff : 0 ≤ sop₁Denominator α β ρt r₁ y - sop₁Denominator α β ρt r₂ y := by
      have h_id : sop₁Denominator α β ρt r₁ y - sop₁Denominator α β ρt r₂ y =
          ((2 : ℝ) ^ r₂ - (2 : ℝ) ^ r₁) * β * (1 - α) * ρt * (y * ρt + 1) := by
        rw [sop₁Denominator_def, sop₁Denominator_def]
        ring
      rw [h_id]
      have hsub : 0 < (2 : ℝ) ^ r₂ - (2 : ℝ) ^ r₁ := sub_pos.2 hpi
      positivity
    have hcross : 0 < (sop₁Numerator α ρt r₂ y - sop₁Numerator α ρt r₁ y) *
          sop₁Denominator α β ρt r₁ y +
        sop₁Numerator α ρt r₁ y *
          (sop₁Denominator α β ρt r₁ y - sop₁Denominator α β ρt r₂ y) :=
      add_pos_of_pos_of_nonneg (mul_pos hN_diff hD₁) (mul_nonneg hN₁.le hD_diff)
    have hmul : 0 < (sop₁Numerator α ρt r₂ y * sop₁Denominator α β ρt r₁ y -
        sop₁Numerator α ρt r₁ y * sop₁Denominator α β ρt r₂ y) * lam₁ :=
      mul_pos (by linarith) hlam₁
    linarith
  have hmul := mul_lt_mul_of_pos_left hint (one_div_pos.2 hlam₂)
  linarith

/-- In the active power allocation regime $\alpha \le \alpha_{2a}(\beta, R_{s2}^{th})$, the far-user
SOP $s_2$ is strictly increasing in the target secrecy rate $R_{s2}^{th} \ge 0$. -/
theorem strictMonoOn_exactSop₂_rth {α β ρt lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    StrictMonoOn (fun rth₂ ↦ exactSop₂ α β ρt lam₁ lam₂ rth₂)
      {rth₂ : ℝ | 0 ≤ rth₂ ∧ α ≤ alpha2a β rth₂} := by
  rintro r₁ ⟨hr₁, hle₁⟩ r₂ ⟨hr₂, hle₂⟩ hlt
  dsimp only
  rw [exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hr₁, exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hr₂]
  refine strictMonoOn_exactSop₁_rth (sub_pos.2 hα₁) (sub_lt_self 1 hα₀) hβ₀ hβ₁ hρ hlam₂ hlam₁
    ⟨hr₁, ?_⟩ ⟨hr₂, ?_⟩ hlt
  · rw [← one_sub_alpha2a_eq hβ₁]
    linarith
  · rw [← one_sub_alpha2a_eq hβ₁]
    linarith

/-- In the active regime $\alpha_{1b} < \alpha < 1$, the near-user SOP $s_1$ is strictly decreasing
in transmit SNR $\rho_t > 0$. -/
theorem strictAntiOn_exactSop₁_rho {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₁) (hgt : alpha1b β rth₁ < α) :
    StrictAntiOn (fun ρt ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁) (Set.Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hρ₁_pos : 0 < ρ₁ := hρ₁
  have hρ₂_pos : 0 < ρ₂ := hρ₂
  dsimp only
  rw [exactSop₁_eq_of_ge_alpha1b hgt.le, exactSop₁_eq_of_ge_alpha1b hgt.le]
  have hint :
      (∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρ₁ rth₁ y₁) / (sop₁Denominator α β ρ₁ rth₁ y₁ * lam₁) -
          y₁ / lam₂)) <
      ∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρ₂ rth₁ y₁) / (sop₁Denominator α β ρ₂ rth₁ y₁ * lam₁) -
          y₁ / lam₂) := by
    refine setIntegral_lt_setIntegral_Ioi
      (integrableOn_sop₁_exp hα₀ hα₁.le hβ₀ hβ₁ hρ₁_pos hlam₁ hlam₂ hrth hgt.le)
      (integrableOn_sop₁_exp hα₀ hα₁.le hβ₀ hβ₁ hρ₂_pos hlam₁ hlam₂ hrth hgt.le)
      fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [Real.exp_lt_exp, sub_lt_sub_iff_right, neg_div, neg_div, neg_lt_neg_iff]
    have hD₁ : 0 < sop₁Denominator α β ρ₁ rth₁ y :=
      sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁.le hβ₀ hβ₁ hρ₁_pos hgt.le hy0.le
    have hD₂ : 0 < sop₁Denominator α β ρ₂ rth₁ y :=
      sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁.le hβ₀ hβ₁ hρ₂_pos hgt.le hy0.le
    rw [div_lt_div_iff₀ (mul_pos hD₂ hlam₁) (mul_pos hD₁ hlam₁)]
    have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
    have h1α : 0 < 1 - α := sub_pos.2 hα₁
    have h1β : 0 < 1 - β := sub_pos.2 hβ₁
    let p₀ : ℝ := ((2 : ℝ) ^ rth₁ - 1) * (1 - α) + α * (2 : ℝ) ^ rth₁
    let n₀ : ℝ := (2 : ℝ) ^ rth₁ - 1
    let c₀ : ℝ := (1 - α) * (α * (1 - β) - β * ((2 : ℝ) ^ rth₁ - 1))
    let a₀ : ℝ := c₀ + α * (α + β * (1 - α))
    have hp₀ : 0 < p₀ := by positivity
    have hn₀ : 0 ≤ n₀ := sub_nonneg.2 hpi
    have hc₀ : 0 < c₀ := by
      have hdiff : 0 < α * (1 - β) - β * ((2 : ℝ) ^ rth₁ - 1) := by
        rw [alpha1b_def, div_lt_iff₀ h1β] at hgt
        linarith
      exact mul_pos h1α hdiff
    have ha₀ : 0 < a₀ := by positivity
    have h_id : sop₁Numerator α ρ₁ rth₁ y * sop₁Denominator α β ρ₂ rth₁ y -
        sop₁Numerator α ρ₂ rth₁ y * sop₁Denominator α β ρ₁ rth₁ y =
        (ρ₂ - ρ₁) * (p₀ * c₀ * y ^ 2 * ρ₁ * ρ₂ + n₀ * c₀ * y * (ρ₁ + ρ₂) + n₀ * a₀) := by
      dsimp only [p₀, n₀, a₀, c₀]
      rw [sop₁Numerator_def, sop₁Numerator_def, sop₁Denominator_def, sop₁Denominator_def]
      ring
    have hpos_diff : 0 < sop₁Numerator α ρ₁ rth₁ y * sop₁Denominator α β ρ₂ rth₁ y -
        sop₁Numerator α ρ₂ rth₁ y * sop₁Denominator α β ρ₁ rth₁ y := by
      rw [h_id]
      have hsub : 0 < ρ₂ - ρ₁ := sub_pos.2 hlt
      have hterm1 : 0 < p₀ * c₀ * y ^ 2 * ρ₁ * ρ₂ := by positivity
      have hterm2 : 0 ≤ n₀ * c₀ * y * (ρ₁ + ρ₂) + n₀ * a₀ := by positivity
      exact mul_pos hsub (by linarith)
    have hmul : 0 < (sop₁Numerator α ρ₁ rth₁ y * sop₁Denominator α β ρ₂ rth₁ y -
        sop₁Numerator α ρ₂ rth₁ y * sop₁Denominator α β ρ₁ rth₁ y) * lam₁ :=
      mul_pos hpos_diff hlam₁
    linarith
  have hmul := mul_lt_mul_of_pos_left hint (one_div_pos.2 hlam₂)
  linarith

/-- In the active regime $0 < \alpha < \alpha_{2a}$, the far-user SOP $s_2$ is strictly decreasing
in transmit SNR $\rho_t > 0$. -/
theorem strictAntiOn_exactSop₂_rho {α β lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₂) (hlt : α < alpha2a β rth₂) :
    StrictAntiOn (fun ρt ↦ exactSop₂ α β ρt lam₁ lam₂ rth₂) (Set.Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hρ_lt
  dsimp only
  rw [exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hrth, exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hrth]
  refine strictAntiOn_exactSop₁_rho (sub_pos.2 hα₁) (sub_lt_self 1 hα₀) hβ₀ hβ₁
    hlam₂ hlam₁ hrth ?_ hρ₁ hρ₂ hρ_lt
  rw [← one_sub_alpha2a_eq hβ₁]
  linarith

/-- Expressing transmit SNR in terms of average received SNR at $U_2$ via
$\rho_t = \rho_r / \lambda_2$, the near-user SOP $s_1$ is strictly decreasing in $\rho_r > 0$ when
$\alpha_{1b} < \alpha < 1$. -/
theorem strictAnti_exactSop₁_receivedSnr {α β lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₁) (hgt : alpha1b β rth₁ < α) :
    StrictAntiOn (fun ρr ↦ exactSop₁ α β (ρr / lam₂) lam₁ lam₂ rth₁) (Set.Ioi 0) := by
  intro ρr₁ hρr₁ ρr₂ hρr₂ hlt
  exact strictAntiOn_exactSop₁_rho hα₀ hα₁ hβ₀ hβ₁ hlam₁ hlam₂ hrth hgt
    (div_pos hρr₁ hlam₂) (div_pos hρr₂ hlam₂) (div_lt_div_of_pos_right hlt hlam₂)

/-- Expressing transmit SNR in terms of average received SNR at $U_2$ via
$\rho_t = \rho_r / \lambda_2$, the far-user SOP $s_2$ is strictly decreasing in $\rho_r > 0$ when
$0 < \alpha < \alpha_{2a}$. -/
theorem strictAnti_exactSop₂_receivedSnr {α β lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₂) (hlt : α < alpha2a β rth₂) :
    StrictAntiOn (fun ρr ↦ exactSop₂ α β (ρr / lam₂) lam₁ lam₂ rth₂) (Set.Ioi 0) := by
  intro ρr₁ hρr₁ ρr₂ hρr₂ hρ_lt
  exact strictAntiOn_exactSop₂_rho hα₀ hα₁ hβ₀ hβ₁ hlam₁ hlam₂ hrth hlt
    (div_pos hρr₁ hlam₂) (div_pos hρr₂ hlam₂) (div_lt_div_of_pos_right hρ_lt hlam₂)

/-! ### Section V.B: Optimality of Decoding Order $\mathbf{D}_2$ vs Order $\mathbf{D}_1$ -/

/-- The near-user closed-form SOP $s_1$ under decoding order $\mathbf{D}_2$ never exceeds the
conventional decoding order $\mathbf{D}_1$ near-user SOP $s_{1[C]}$. -/
theorem exactSop₁_le_exactSop₁C {α β ρt lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 < rth₁) :
    exactSop₁ α β ρt lam₁ lam₂ rth₁ ≤ exactSop₁C α β ρt lam₁ lam₂ rth₁ := by
  obtain ⟨Ω, _, P, _, h₁, h₂, hind, hh₁, hh₂⟩ :=
    exists_rayleigh_fading_pair zero_lt_one hlam₁ hlam₂ (-1)
  have h1 := secrecyOutageProb₁_D₂_eq hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀.le hβ₁ hρ hrth.le
  have h2 := secrecyOutageProb₁_D₁_eq hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀ hρ hrth
  rw [pathLossMean_one_neg_one, pathLossMean_one_neg_one] at h1 h2
  rw [← h1, ← h2]
  exact secrecyOutageProb₁_D₂_le P DecodingOrder.D₁.toMatrix hα₀.le hα₁.le hβ₀.le hβ₁.le hρ
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)

/-- The far-user closed-form SOP $s_2$ under decoding order $\mathbf{D}_2$ never exceeds the
conventional decoding order $\mathbf{D}_1$ far-user SOP $s_{2[C]}$. -/
theorem exactSop₂_le_exactSop₂C {α β ρt lam₁ lam₂ rth₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 < rth₂) :
    exactSop₂ α β ρt lam₁ lam₂ rth₂ ≤ exactSop₂C α ρt lam₁ lam₂ rth₂ := by
  obtain ⟨Ω, _, P, _, h₁, h₂, hind, hh₁, hh₂⟩ :=
    exists_rayleigh_fading_pair zero_lt_one hlam₁ hlam₂ (-1)
  have h1 := secrecyOutageProb₂_D₂_eq hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀ hβ₁ hρ hrth.le
  have h2 := secrecyOutageProb₂_D₁_eq (β := β) hind hh₁ hh₂ zero_lt_one hlam₁ hlam₂
    hα₀ hα₁ hβ₀ hρ hrth
  rw [pathLossMean_one_neg_one, pathLossMean_one_neg_one] at h1 h2
  rw [← h1, ← h2]
  exact secrecyOutageProb₂_D₂_le P DecodingOrder.D₁.toMatrix hα₀.le hα₁.le hβ₀ hβ₁.le hρ
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)

/-! ### Section V.C: Distance Effects, Continuity, and Optimal Power Allocation -/

private lemma strictAntiOn_pathLossMean {Lp e : ℝ} (hLp : 0 < Lp) (he : 0 < e) :
    StrictAntiOn (fun d : ℝ ↦ pathLossMean Lp d e) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have hd₁_pos : 0 < d₁ := hd₁
  have hd₂_pos : 0 < d₂ := hd₂
  dsimp only
  rw [pathLossMean_def, pathLossMean_def, Real.rpow_neg hd₁_pos.le, Real.rpow_neg hd₂_pos.le]
  refine mul_lt_mul_of_pos_left (inv_strictAnti₀ (Real.rpow_pos_of_pos hd₁_pos e) ?_) hLp
  exact Real.rpow_lt_rpow hd₁_pos.le hlt he

private lemma exactSop₁_eq_unit_exp_integral {α β ρt lam₁ lam₂ rth₁ : ℝ}
    (hlam₂ : 0 < lam₂) (hge : alpha1b β rth₁ ≤ α) :
    exactSop₁ α β ρt lam₁ lam₂ rth₁ =
      1 - ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ (lam₂ * u)) /
          (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁) - u) := by
  rw [exactSop₁_eq_of_ge_alpha1b hge]
  let g : ℝ → ℝ := fun y ↦
    Real.exp (-(sop₁Numerator α ρt rth₁ y) / (sop₁Denominator α β ρt rth₁ y * lam₁))
  have hmeas_g : Measurable g := by
    dsimp only [g]
    simp_rw [sop₁Numerator_def, sop₁Denominator_def]
    fun_prop
  have hmap : ∫ y, g y ∂expMeasure (1 / lam₂) = ∫ u, g (lam₂ * u) ∂expMeasure 1 := by
    rw [← TauCeti.Probability.expMeasure_map_const_mul (r := 1) hlam₂,
      integral_map (by fun_prop) hmeas_g.aestronglyMeasurable]
  have h1 := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (one_div_pos.2 hlam₂) g
  have h2 := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one
    (fun u ↦ g (lam₂ * u))
  have h1' : ∫ y, g y ∂expMeasure (1 / lam₂) =
      (1 / lam₂) * ∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
          y₁ / lam₂) := by
    rw [h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [g, smul_eq_mul]
    have hexp : -(sop₁Numerator α ρt rth₁ y) / (sop₁Denominator α β ρt rth₁ y * lam₁) - y / lam₂ =
        -(((1 / lam₂) * y)) +
          (-(sop₁Numerator α ρt rth₁ y) / (sop₁Denominator α β ρt rth₁ y * lam₁)) := by
      ring
    rw [hexp, Real.exp_add]
    ring
  have h2' : ∫ u, g (lam₂ * u) ∂expMeasure 1 =
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ (lam₂ * u)) /
          (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁) - u) := by
    rw [h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [g, smul_eq_mul]
    have hexp : -(sop₁Numerator α ρt rth₁ (lam₂ * u)) /
          (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁) - u =
        -(1 * u) + (-(sop₁Numerator α ρt rth₁ (lam₂ * u)) /
          (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁)) := by
      ring
    rw [hexp, Real.exp_add, one_mul]
  rw [← h1', hmap, h2']

private lemma integrableOn_sop₁_unit_exp {α β ρt lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₁)
    (hge : alpha1b β rth₁ ≤ α) :
    IntegrableOn (fun u : ℝ ↦
      Real.exp (-(sop₁Numerator α ρt rth₁ (lam₂ * u)) /
        (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁) - u)) (Set.Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦
      Real.exp (-(sop₁Numerator α ρt rth₁ (lam₂ * u)) /
        (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁) - u)) := by
    simp_rw [sop₁Numerator_def, sop₁Denominator_def]
    fun_prop
  have hbound : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_neg_div_Ioi zero_lt_one
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu ↦ ?_)
  have hu0 : 0 < u := hu
  have hy0 : 0 < lam₂ * u := mul_pos hlam₂ hu0
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hN : 0 < sop₁Numerator α ρt rth₁ (lam₂ * u) := sop₁Numerator_pos hα₀ hα₁ hρ hrth hy0
  have hD : 0 < sop₁Denominator α β ρt rth₁ (lam₂ * u) :=
    sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁ hβ₀ hβ₁ hρ hge hy0.le
  have hdiv : 0 ≤ sop₁Numerator α ρt rth₁ (lam₂ * u) /
      (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁) :=
    div_nonneg hN.le (mul_pos hD hlam₁).le
  rw [neg_div]
  linarith

/-- Increasing far-user distance from `d₂` to `d₂'` (`0 < d₂ < d₂'`) has a contradictory effect on
the two users' secrecy outage probabilities in the active power allocation regime
$\alpha_{1b} \le \alpha \le \alpha_{2a}$: it strictly decreases near-user SOP $s_1$ while strictly
increasing far-user SOP $s_2$. -/
theorem contradictory_distance_effect_on_sop {Lp e d₁ d₂ d₂' α β ρt rth₁ rth₂ : ℝ}
    (hLp : 0 < Lp) (he : 0 < e) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdd : d₂ < d₂')
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hrth₁ : 0 ≤ rth₁) (hrth₂ : 0 ≤ rth₂)
    (hge₁ : alpha1b β rth₁ ≤ α) (hle₂ : α ≤ alpha2a β rth₂) :
    exactSop₁ α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂' e) rth₁ <
        exactSop₁ α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₁ ∧
      exactSop₂ α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂ e) rth₂ <
        exactSop₂ α β ρt (pathLossMean Lp d₁ e) (pathLossMean Lp d₂' e) rth₂ := by
  have hd₂' : 0 < d₂' := lt_trans hd₂ hdd
  set lam₁ := pathLossMean Lp d₁ e
  set lam₂ := pathLossMean Lp d₂ e
  set lam₂' := pathLossMean Lp d₂' e
  have hlam₁ : 0 < lam₁ := pathLossMean_pos hLp hd₁ e
  have hlam₂ : 0 < lam₂ := pathLossMean_pos hLp hd₂ e
  have hlam₂' : 0 < lam₂' := pathLossMean_pos hLp hd₂' e
  have hlam_lt : lam₂' < lam₂ := strictAntiOn_pathLossMean hLp he hd₂ hd₂' hdd
  refine ⟨?_, ?_⟩
  · rw [exactSop₁_eq_unit_exp_integral hlam₂' hge₁, exactSop₁_eq_unit_exp_integral hlam₂ hge₁]
    have hint :
        (∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(sop₁Numerator α ρt rth₁ (lam₂ * u)) /
            (sop₁Denominator α β ρt rth₁ (lam₂ * u) * lam₁) - u)) <
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(sop₁Numerator α ρt rth₁ (lam₂' * u)) /
            (sop₁Denominator α β ρt rth₁ (lam₂' * u) * lam₁) - u) := by
      refine setIntegral_lt_setIntegral_Ioi
        (integrableOn_sop₁_unit_exp hα₀ hα₁.le hβ₀ hβ₁ hρ hlam₁ hlam₂ hrth₁ hge₁)
        (integrableOn_sop₁_unit_exp hα₀ hα₁.le hβ₀ hβ₁ hρ hlam₁ hlam₂' hrth₁ hge₁)
        fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      set y := lam₂' * u
      set y' := lam₂ * u
      have hy : 0 < y := mul_pos hlam₂' hu0
      have hy' : 0 < y' := mul_pos hlam₂ hu0
      have hy_lt : y < y' := mul_lt_mul_of_pos_right hlam_lt hu0
      rw [Real.exp_lt_exp, sub_lt_sub_iff_right, neg_div, neg_div, neg_lt_neg_iff]
      have hD : 0 < sop₁Denominator α β ρt rth₁ y :=
        sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁.le hβ₀ hβ₁ hρ hge₁ hy.le
      have hD' : 0 < sop₁Denominator α β ρt rth₁ y' :=
        sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁.le hβ₀ hβ₁ hρ hge₁ hy'.le
      rw [div_lt_div_iff₀ (mul_pos hD hlam₁) (mul_pos hD' hlam₁)]
      have h_id : sop₁Numerator α ρt rth₁ y' * sop₁Denominator α β ρt rth₁ y -
          sop₁Numerator α ρt rth₁ y * sop₁Denominator α β ρt rth₁ y' =
          α ^ 2 * (2 : ℝ) ^ rth₁ * ρt ^ 2 * (y' - y) := by
        rw [sop₁Numerator_def, sop₁Numerator_def, sop₁Denominator_def, sop₁Denominator_def]
        ring
      have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₁ := by positivity
      have hsub : 0 < y' - y := sub_pos.2 hy_lt
      have hpos : 0 < sop₁Numerator α ρt rth₁ y' * sop₁Denominator α β ρt rth₁ y -
          sop₁Numerator α ρt rth₁ y * sop₁Denominator α β ρt rth₁ y' := by
        rw [h_id]
        positivity
      have hmul := mul_pos hpos hlam₁
      linarith
    linarith
  · rw [exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hrth₂, exactSop₂_eq_exactSop₁ hβ₀ hβ₁ hrth₂]
    have hge₂ : alpha1b β rth₂ ≤ 1 - α := by
      rw [← one_sub_alpha2a_eq hβ₁]
      linarith
    have h1α₀ : 0 < 1 - α := sub_pos.2 hα₁
    have h1α₁ : 1 - α < 1 := sub_lt_self 1 hα₀
    rw [exactSop₁_eq_of_ge_alpha1b hge₂, exactSop₁_eq_of_ge_alpha1b hge₂]
    have hint :
        (∫ y₁ in Set.Ioi (0 : ℝ),
          Real.exp (-(sop₁Numerator (1 - α) ρt rth₂ y₁) /
            (sop₁Denominator (1 - α) β ρt rth₂ y₁ * lam₂') - y₁ / lam₁)) <
        ∫ y₁ in Set.Ioi (0 : ℝ),
          Real.exp (-(sop₁Numerator (1 - α) ρt rth₂ y₁) /
            (sop₁Denominator (1 - α) β ρt rth₂ y₁ * lam₂) - y₁ / lam₁) := by
      refine setIntegral_lt_setIntegral_Ioi
        (integrableOn_sop₁_exp h1α₀ h1α₁.le hβ₀ hβ₁ hρ hlam₂' hlam₁ hrth₂ hge₂)
        (integrableOn_sop₁_exp h1α₀ h1α₁.le hβ₀ hβ₁ hρ hlam₂ hlam₁ hrth₂ hge₂)
        fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      rw [Real.exp_lt_exp, sub_lt_sub_iff_right, neg_div, neg_div, neg_lt_neg_iff]
      have hN : 0 < sop₁Numerator (1 - α) ρt rth₂ y :=
        sop₁Numerator_pos h1α₀ h1α₁.le hρ hrth₂ hy0
      have hD : 0 < sop₁Denominator (1 - α) β ρt rth₂ y :=
        sop₁Denominator_pos_of_ge_alpha1b h1α₀ h1α₁.le hβ₀ hβ₁ hρ hge₂ hy0.le
      exact div_lt_div_of_pos_left hN (mul_pos hD hlam₂')
        (mul_lt_mul_of_pos_left hlam_lt hD)
    have hmul := mul_lt_mul_of_pos_left hint (one_div_pos.2 hlam₁)
    linarith

/-- Near-user SOP $s_1$ is continuous in the power allocation coefficient $\alpha$ on the compact
interval $[\alpha_{1b}, 1]$. -/
theorem continuousOn_exactSop₁_Icc {β ρt lam₁ lam₂ rth₁ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hρ : 0 < ρt) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hrth : 0 < rth₁) :
    ContinuousOn (fun α ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁)
      (Set.Icc (alpha1b β rth₁) 1) := by
  have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₁ := Real.one_lt_rpow (by norm_num) hrth
  have hpi1 : 0 < (2 : ℝ) ^ rth₁ - 1 := sub_pos.2 hpi
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hα₀_pos : 0 < alpha1b β rth₁ := by
    rw [alpha1b_def]
    positivity
  let F : ℝ → ℝ → ℝ := fun α y₁ ↦
    Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
      y₁ / lam₂)
  have h_int_cont : ContinuousOn (fun α ↦ ∫ y₁ in Set.Ioi (0 : ℝ), F α y₁)
      (Set.Icc (alpha1b β rth₁) 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun y₁ : ℝ ↦ Real.exp (-(y₁ / lam₂))) ?_ ?_
      (integrableOn_exp_neg_div_Ioi hlam₂) ?_
    · intro α _
      have hmeas : Measurable (F α) := by
        dsimp only [F]
        simp_rw [sop₁Numerator_def, sop₁Denominator_def]
        fun_prop
      exact hmeas.aestronglyMeasurable
    · rintro α ⟨hge, hle⟩
      have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hge
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
      have hy0 : 0 < y := hy
      dsimp only [F]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hN : 0 < sop₁Numerator α ρt rth₁ y := sop₁Numerator_pos hα_pos hle hρ hrth.le hy0
      have hD : 0 < sop₁Denominator α β ρt rth₁ y :=
        sop₁Denominator_pos_of_ge_alpha1b hα_pos hle hβ₀.le hβ₁ hρ hge hy0.le
      have hdiv : 0 ≤ sop₁Numerator α ρt rth₁ y / (sop₁Denominator α β ρt rth₁ y * lam₁) :=
        div_nonneg hN.le (mul_pos hD hlam₁).le
      rw [neg_div]
      linarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy ↦ ?_)
      have hy0 : 0 < y := hy
      dsimp only [F]
      have hcont_num : ContinuousOn (fun α : ℝ ↦ -(sop₁Numerator α ρt rth₁ y))
          (Set.Icc (alpha1b β rth₁) 1) := by
        simp_rw [sop₁Numerator_def]
        fun_prop
      have hcont_den : ContinuousOn (fun α : ℝ ↦ sop₁Denominator α β ρt rth₁ y * lam₁)
          (Set.Icc (alpha1b β rth₁) 1) := by
        simp_rw [sop₁Denominator_def]
        fun_prop
      have hden_ne : ∀ α ∈ Set.Icc (alpha1b β rth₁) 1,
          sop₁Denominator α β ρt rth₁ y * lam₁ ≠ 0 := by
        rintro α ⟨hge, hle⟩
        have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hge
        exact (mul_pos (sop₁Denominator_pos_of_ge_alpha1b hα_pos hle hβ₀.le hβ₁ hρ hge hy0.le)
          hlam₁).ne'
      exact Real.continuous_exp.comp_continuousOn
        ((hcont_num.div hcont_den hden_ne).sub continuousOn_const)
  have hcont : ContinuousOn (fun α ↦ 1 - (1 / lam₂) * ∫ y₁ in Set.Ioi (0 : ℝ), F α y₁)
      (Set.Icc (alpha1b β rth₁) 1) :=
    continuousOn_const.sub (continuousOn_const.mul h_int_cont)
  refine hcont.congr fun α hα ↦ ?_
  exact exactSop₁_eq_of_ge_alpha1b hα.1

/-- Far-user SOP $s_2$ is continuous in the power allocation coefficient $\alpha$ on the compact
interval $[0, \alpha_{2a}]$. -/
theorem continuousOn_exactSop₂_Icc {β ρt lam₁ lam₂ rth₂ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hρ : 0 < ρt) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hrth : 0 < rth₂) :
    ContinuousOn (fun α ↦ exactSop₂ α β ρt lam₁ lam₂ rth₂)
      (Set.Icc 0 (alpha2a β rth₂)) := by
  have hcont₁ := continuousOn_exactSop₁_Icc hβ₀ hβ₁ hρ hlam₂ hlam₁ hrth
  have hmaps : Set.MapsTo (fun α : ℝ ↦ 1 - α)
      (Set.Icc 0 (alpha2a β rth₂)) (Set.Icc (alpha1b β rth₂) 1) := by
    rintro α ⟨h0, hle⟩
    rw [← one_sub_alpha2a_eq hβ₁]
    exact ⟨by linarith, by linarith⟩
  have hcomp := hcont₁.comp (continuous_const.sub continuous_id).continuousOn hmaps
  refine hcomp.congr fun α _ ↦ ?_
  exact exactSop₂_eq_exactSop₁ hβ₀.le hβ₁ hrth.le

private lemma exactSop₁_at_one_ge {β ρt lam₁ lam₂ rth₁ : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hρ : 0 < ρt) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₁) (hα₁ : alpha1b β rth₁ ≤ 1) :
    1 - (1 / lam₂) / ((2 : ℝ) ^ rth₁ / lam₁ + 1 / lam₂) ≤
      exactSop₁ 1 β ρt lam₁ lam₂ rth₁ := by
  rw [exactSop₁_eq_of_ge_alpha1b hα₁]
  let r : ℝ := (2 : ℝ) ^ rth₁ / lam₁ + 1 / lam₂
  have hpi : (1 : ℝ) ≤ (2 : ℝ) ^ rth₁ := Real.one_le_rpow (by norm_num) hrth
  have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₁ := by positivity
  have hr : 0 < r := by positivity
  have h_lim_int : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y)) = r⁻¹ := by
    have h1 : r * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y)) = 1 := by
      simpa using integral_exp_sub_mul_Ioi (0 : ℝ) hr
    calc
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y))
        = r⁻¹ * (r * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r * y))) := by field_simp [hr.ne']
      _ = r⁻¹ := by rw [h1, mul_one]
  have hint_r : IntegrableOn (fun y : ℝ ↦ Real.exp (-(r * y))) (Set.Ioi 0) := by
    simpa using integrableOn_exp_sub_mul_Ioi (0 : ℝ) hr
  have hint_le :
      (∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator 1 ρt rth₁ y₁) / (sop₁Denominator 1 β ρt rth₁ y₁ * lam₁) -
          y₁ / lam₂)) ≤ r⁻¹ := by
    rw [← h_lim_int]
    refine setIntegral_mono_on
      (integrableOn_sop₁_exp zero_lt_one le_rfl hβ₀ hβ₁ hρ hlam₁ hlam₂ hrth hα₁)
      hint_r measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [Real.exp_le_exp]
    have hnum : sop₁Numerator 1 ρt rth₁ y = ((2 : ℝ) ^ rth₁ - 1) + y * ρt * (2 : ℝ) ^ rth₁ := by
      rw [sop₁Numerator_def]
      ring
    have hden : sop₁Denominator 1 β ρt rth₁ y = ρt := by
      rw [sop₁Denominator_def]
      ring
    rw [hnum, hden]
    have h_split : -(((2 : ℝ) ^ rth₁ - 1) + y * ρt * (2 : ℝ) ^ rth₁) / (ρt * lam₁) - y / lam₂ =
        -(((2 : ℝ) ^ rth₁ - 1) / (ρt * lam₁)) - (r * y) := by
      dsimp only [r]
      field_simp [hρ.ne', hlam₁.ne', hlam₂.ne']
      ring
    rw [h_split]
    have hnonneg : 0 ≤ ((2 : ℝ) ^ rth₁ - 1) / (ρt * lam₁) :=
      div_nonneg (sub_nonneg.2 hpi) (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hint_le (one_div_pos.2 hlam₂).le
  rw [← div_eq_mul_inv (1 / lam₂) r] at hmul
  linarith

/-- For sufficiently large transmit SNR $\rho_t$, the near-user SOP $s_1$ attains its global minimum
over $[\alpha_{1b}, 1]$ at a strictly interior power allocation coefficient
$\alpha^* \in (\alpha_{1b}, 1)$. -/
theorem exists_interior_isMinOn_exactSop₁ {β lam₁ lam₂ rth₁ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 < rth₁) (hα₁ : alpha1b β rth₁ < 1) :
    ∃ ρ₀ > 0, ∀ ρt ≥ ρ₀,
      ∃ αstar ∈ Set.Ioo (alpha1b β rth₁) 1,
        IsMinOn (fun α ↦ exactSop₁ α β ρt lam₁ lam₂ rth₁)
          (Set.Icc (alpha1b β rth₁) 1) αstar := by
  set α₀ := alpha1b β rth₁
  let αm : ℝ := (α₀ + 1) / 2
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hpi : (1 : ℝ) < (2 : ℝ) ^ rth₁ := Real.one_lt_rpow (by norm_num) hrth
  have hpi0 : (0 : ℝ) < (2 : ℝ) ^ rth₁ := by positivity
  have hpi1 : 0 < (2 : ℝ) ^ rth₁ - 1 := sub_pos.2 hpi
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]
    rw [alpha1b_def]
    positivity
  have hαm_gt : α₀ < αm := by dsimp only [αm]; linarith
  have hαm_lt : αm < 1 := by dsimp only [αm]; linarith
  have hαm_mem : αm ∈ Set.Icc α₀ 1 := ⟨hαm_gt.le, hαm_lt.le⟩
  let L₀ : ℝ := 1 - (1 / lam₂) / ((((2 : ℝ) ^ rth₁ - 1) * (1 - α₀) + α₀ * (2 : ℝ) ^ rth₁) /
    ((α₀ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α₀)) * lam₁) + 1 / lam₂)
  have hL₀_pos : 0 < L₀ := by
    dsimp only [L₀]
    have h1α₀ : 0 < 1 - α₀ := sub_pos.2 hα₁
    have h_eq : ((2 : ℝ) ^ rth₁ - 1) * β = α₀ * (1 - β) := by
      dsimp only [α₀]
      rw [alpha1b_def]
      field_simp [h1β.ne']
    have ha₀ : 0 < α₀ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α₀) := by
      have ha_id : α₀ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α₀) =
          α₀ * (α₀ + β * (1 - α₀)) := by
        calc
          α₀ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α₀)
            = α₀ - (((2 : ℝ) ^ rth₁ - 1) * β) * (1 - α₀) := by ring
          _ = α₀ - (α₀ * (1 - β)) * (1 - α₀) := by rw [h_eq]
          _ = α₀ * (α₀ + β * (1 - α₀)) := by ring
      rw [ha_id]
      positivity
    have hq : 0 < (((2 : ℝ) ^ rth₁ - 1) * (1 - α₀) + α₀ * (2 : ℝ) ^ rth₁) /
        ((α₀ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α₀)) * lam₁) := by
      positivity
    have hden : 1 / lam₂ < (((2 : ℝ) ^ rth₁ - 1) * (1 - α₀) + α₀ * (2 : ℝ) ^ rth₁) /
        ((α₀ - ((2 : ℝ) ^ rth₁ - 1) * β * (1 - α₀)) * lam₁) + 1 / lam₂ := by
      linarith
    rw [sub_pos, div_lt_one (by positivity)]
    exact hden
  let L₁ : ℝ := 1 - (1 / lam₂) / ((2 : ℝ) ^ rth₁ / lam₁ + 1 / lam₂)
  have hL₁_pos : 0 < L₁ := by
    dsimp only [L₁]
    have hq : 0 < (2 : ℝ) ^ rth₁ / lam₁ := by positivity
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hlim_α₀ := tendsto_exactSop₁_at_alpha1b_atTop hβ₀ hβ₁ hlam₁ hlam₂ hrth hα₁
  have hlim_αm : Tendsto (fun ρt : ℝ ↦ exactSop₁ αm β ρt lam₁ lam₂ rth₁) atTop (𝓝 0) := by
    have hmul := tendsto_mul_exactSop₁_atTop hαm_lt hβ₀.le hβ₁ hlam₁ hlam₂ hrth.le hαm_gt
    have hprod := (tendsto_inv_atTop_zero : Tendsto (fun ρt : ℝ ↦ ρt⁻¹) atTop (𝓝 0)).mul hmul
    rw [ zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρt hρ
    field_simp [hρ.ne']
  have hev₀ : ∀ᶠ ρt : ℝ in atTop, L₀ / 2 < exactSop₁ α₀ β ρt lam₁ lam₂ rth₁ :=
    hlim_α₀.eventually (lt_mem_nhds (half_lt_self hL₀_pos))
  have hev_m0 : ∀ᶠ ρt : ℝ in atTop, exactSop₁ αm β ρt lam₁ lam₂ rth₁ < L₀ / 2 :=
    hlim_αm.eventually (gt_mem_nhds (half_pos hL₀_pos))
  have hev_m1 : ∀ᶠ ρt : ℝ in atTop, exactSop₁ αm β ρt lam₁ lam₂ rth₁ < L₁ :=
    hlim_αm.eventually (gt_mem_nhds hL₁_pos)
  have hev : ∀ᶠ ρt : ℝ in atTop,
      0 < ρt ∧ exactSop₁ αm β ρt lam₁ lam₂ rth₁ < exactSop₁ α₀ β ρt lam₁ lam₂ rth₁ ∧
        exactSop₁ αm β ρt lam₁ lam₂ rth₁ < exactSop₁ 1 β ρt lam₁ lam₂ rth₁ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev₀, hev_m0, hev_m1] with ρt hρ h0 hm0 hm1
    exact ⟨hρ, lt_trans hm0 h0, lt_of_lt_of_le hm1
      (exactSop₁_at_one_ge hβ₀.le hβ₁ hρ hlam₁ hlam₂ hrth.le hα₁.le)⟩
  rw [ eventually_atTop] at hev
  rcases hev with ⟨R, hR⟩
  let ρ₀ : ℝ := max R 1
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨ρ₀, hρ₀_pos, fun ρt hρt ↦ ?_⟩
  obtain ⟨hρ_pos, hlt₀, hlt₁⟩ := hR ρt (le_trans (le_max_left R 1) hρt)
  have hcont := continuousOn_exactSop₁_Icc hβ₀ hβ₁ hρ_pos hlam₁ hlam₂ hrth
  obtain ⟨αstar, hαstar_mem, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨αm, hαm_mem⟩ hcont
  have hle_m : exactSop₁ αstar β ρt lam₁ lam₂ rth₁ ≤ exactSop₁ αm β ρt lam₁ lam₂ rth₁ :=
    hmin hαm_mem
  have hne₀ : αstar ≠ α₀ := by
    intro heq
    subst heq
    exact not_lt.2 hle_m hlt₀
  have hne₁ : αstar ≠ 1 := by
    intro heq
    subst heq
    exact not_lt.2 hle_m hlt₁
  exact ⟨αstar, ⟨lt_of_le_of_ne hαstar_mem.1 (Ne.symm hne₀),
    lt_of_le_of_ne hαstar_mem.2 hne₁⟩, hmin⟩

/-- For sufficiently large transmit SNR $\rho_t$, the far-user SOP $s_2$ attains its global minimum
over $[0, \alpha_{2a}]$ at a strictly interior power allocation coefficient
$\alpha^* \in (0, \alpha_{2a})$. -/
theorem exists_interior_isMinOn_exactSop₂ {β lam₁ lam₂ rth₂ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hrth : 0 < rth₂) (hα₂ : 0 < alpha2a β rth₂) :
    ∃ ρ₀ > 0, ∀ ρt ≥ ρ₀,
      ∃ αstar ∈ Set.Ioo 0 (alpha2a β rth₂),
        IsMinOn (fun α ↦ exactSop₂ α β ρt lam₁ lam₂ rth₂)
          (Set.Icc 0 (alpha2a β rth₂)) αstar := by
  have hα₁ : alpha1b β rth₂ < 1 := by
    rw [← one_sub_alpha2a_eq hβ₁]
    linarith
  obtain ⟨ρ₀, hρ₀, H⟩ := exists_interior_isMinOn_exactSop₁ hβ₀ hβ₁ hlam₂ hlam₁ hrth hα₁
  refine ⟨ρ₀, hρ₀, fun ρt hρt ↦ ?_⟩
  obtain ⟨α₁, ⟨hα₁_gt, hα₁_lt⟩, hmin₁⟩ := H ρt hρt
  rw [← one_sub_alpha2a_eq hβ₁] at hα₁_gt hmin₁
  refine ⟨1 - α₁, ⟨by linarith, by linarith⟩, ?_⟩
  intro α hα
  change exactSop₂ (1 - α₁) β ρt lam₁ lam₂ rth₂ ≤ exactSop₂ α β ρt lam₁ lam₂ rth₂
  rw [exactSop₂_eq_exactSop₁ hβ₀.le hβ₁ hrth.le, exactSop₂_eq_exactSop₁ hβ₀.le hβ₁ hrth.le,
    sub_sub_cancel]
  exact hmin₁ ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma exactSop₁_pos_and_lt_one {α β ρt lam₁ lam₂ rth₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hrth : 0 ≤ rth₁)
    (hge : alpha1b β rth₁ ≤ α) :
    0 < exactSop₁ α β ρt lam₁ lam₂ rth₁ ∧ exactSop₁ α β ρt lam₁ lam₂ rth₁ < 1 := by
  rw [exactSop₁_eq_of_ge_alpha1b hge]
  have hint_pos :
      0 < ∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
          y₁ / lam₂) := by
    have h0 : ∫ _y₁ in Set.Ioi (0 : ℝ), (0 : ℝ) = 0 := integral_zero _ _
    exact h0.symm.trans_lt (setIntegral_lt_setIntegral_Ioi
      (integrableOn_zero)
      (integrableOn_sop₁_exp hα₀ hα₁.le hβ₀ hβ₁ hρ hlam₁ hlam₂ hrth hge)
      fun y _ ↦ Real.exp_pos _)
  have hint_lt :
      (∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
          y₁ / lam₂)) <
      ∫ y₁ in Set.Ioi (0 : ℝ), Real.exp (-(y₁ / lam₂)) := by
    refine setIntegral_lt_setIntegral_Ioi
      (integrableOn_sop₁_exp hα₀ hα₁.le hβ₀ hβ₁ hρ hlam₁ hlam₂ hrth hge)
      (integrableOn_exp_neg_div_Ioi hlam₂)
      fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [Real.exp_lt_exp]
    have hN : 0 < sop₁Numerator α ρt rth₁ y := sop₁Numerator_pos hα₀ hα₁.le hρ hrth hy0
    have hD : 0 < sop₁Denominator α β ρt rth₁ y :=
      sop₁Denominator_pos_of_ge_alpha1b hα₀ hα₁.le hβ₀ hβ₁ hρ hge hy0.le
    have hdiv : 0 < sop₁Numerator α ρt rth₁ y / (sop₁Denominator α β ρt rth₁ y * lam₁) :=
      div_pos hN (mul_pos hD hlam₁)
    rw [neg_div]
    linarith
  have hmul_pos :
      0 < (1 / lam₂) * ∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
          y₁ / lam₂) :=
    mul_pos (one_div_pos.2 hlam₂) hint_pos
  have hmul_lt :
      (1 / lam₂) * (∫ y₁ in Set.Ioi (0 : ℝ),
        Real.exp (-(sop₁Numerator α ρt rth₁ y₁) / (sop₁Denominator α β ρt rth₁ y₁ * lam₁) -
          y₁ / lam₂)) < 1 :=
    (mul_lt_mul_of_pos_left hint_lt (one_div_pos.2 hlam₂)).trans_eq
      (integral_exp_neg_div_Ioi hlam₂)
  exact ⟨by linarith, by linarith⟩

/-- Concrete Section V downlink NOMA system parameters ($L_p = 1$, $d_1 = 50$, $d_2 = 100$,
$e = 3$, $\alpha = 1/2$, $\beta = 1/10$, $\rho_t = 10^7$, $R_{s1}^{th} = R_{s2}^{th} = 1$,
$g_1 = 2 \cdot 50^{-3}$, $g_2 = 100^{-3}$) jointly inhabit the active power-allocation regime,
achieve strictly positive secrecy rates at both users under $\mathbf{D}_2$, and have strictly
positive high-SNR diversity coefficients. -/
theorem exists_intended_noma_pa_witness :
    ∃ (Lp d₁ d₂ e α β ρt rth₁ rth₂ g₁ g₂ : ℝ),
      0 < d₁ ∧ d₁ < d₂ ∧ pathLossMean Lp d₂ e < pathLossMean Lp d₁ e ∧
        0 < alpha1a β rth₁ ∧ alpha1a β rth₁ < alpha1b β rth₁ ∧ alpha1b β rth₁ < α ∧
        α < alpha2a β rth₂ ∧ alpha2a β rth₂ < alpha2b β rth₂ ∧ alpha2b β rth₂ < 1 ∧
        paLowerBound β ρt g₁ g₂ < α ∧ α < paUpperBound β ρt g₁ g₂ ∧
        0 < secrecyRate₁ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ ∧
        0 < secrecyRate₂ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ ∧
        0 < asympCoeff₁ α β (pathLossMean Lp d₁ e) rth₁ ∧
        0 < asympCoeff₂ α β (pathLossMean Lp d₂ e) rth₂ := by
  have h50 : (50 : ℝ) ^ (-3 : ℝ) = 1 / 125000 := by
    rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h100 : (100 : ℝ) ^ (-3 : ℝ) = 1 / 1000000 := by
    rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2_1 : (2 : ℝ) ^ (1 : ℝ) = 2 := Real.rpow_one 2
  refine ⟨1, 50, 100, 3, 1 / 2, 1 / 10, 10 ^ 7, 1, 1,
    2 * (50 : ℝ) ^ (-3 : ℝ), (100 : ℝ) ^ (-3 : ℝ),
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pathLossMean_def, pathLossMean_def, h50, h100]; norm_num
  · rw [alpha1a_def, h2_1]; norm_num
  · rw [alpha1a_def, alpha1b_def, h2_1]; norm_num
  · rw [alpha1b_def, h2_1]; norm_num
  · rw [alpha2a_def, h2_1]; norm_num
  · rw [alpha2a_def, alpha2b_def, h2_1]; norm_num
  · rw [alpha2b_def, h2_1]; norm_num
  · rw [paLowerBound_def, h50, h100]; norm_num
  · rw [paUpperBound_def, h50, h100]; norm_num
  · rw [secrecyRate₁_pos_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by positivity) (by positivity), paUpperBound_def, h50, h100]
    norm_num
  · rw [secrecyRate₂_pos_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by positivity) (by positivity), paLowerBound_def, h50, h100]
    norm_num
  · refine asympCoeff₁_pos (by norm_num) (by norm_num) (by norm_num)
      (pathLossMean_pos (by norm_num) (by norm_num) 3) (by norm_num) ?_
    rw [alpha1b_def, h2_1]; norm_num
  · refine asympCoeff₂_pos (by norm_num) (by norm_num) (by norm_num)
      (pathLossMean_pos (by norm_num) (by norm_num) 3) (by norm_num) ?_
    rw [alpha2a_def, h2_1]; norm_num

/-- Concrete Section V Rayleigh-fading probability space witness ($L_p = 1$, $d_1 = 50$,
$d_2 = 100$, $e = 3$, $\alpha = 1/2$, $\beta = 1/10$, $\rho_t = 10^7$,
$R_{s1}^{th} = R_{s2}^{th} = 1$) where both users' measure-theoretic secrecy outage probabilities
equal their closed-form analytical expressions and lie strictly inside $(0, 1)$. -/
theorem exists_intended_noma_rayleigh_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h₁ h₂ : Ω → ℂ),
      IndepFun h₁ h₂ P ∧ IsRayleighFading P h₁ 1 50 3 ∧ IsRayleighFading P h₂ 1 100 3 ∧
        secrecyOutageProb₁ P DecodingOrder.D₂.toMatrix (1 / 2) (1 / 10) (10 ^ 7) 1
          (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
          exactSop₁ (1 / 2) (1 / 10) (10 ^ 7) (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 ∧
        secrecyOutageProb₂ P DecodingOrder.D₂.toMatrix (1 / 2) (1 / 10) (10 ^ 7) 1
          (fun ω ↦ ‖h₁ ω‖ ^ 2) (fun ω ↦ ‖h₂ ω‖ ^ 2) =
          exactSop₂ (1 / 2) (1 / 10) (10 ^ 7) (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 ∧
        0 < exactSop₁ (1 / 2) (1 / 10) (10 ^ 7) (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 ∧
        exactSop₁ (1 / 2) (1 / 10) (10 ^ 7) (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 < 1 ∧
        0 < exactSop₂ (1 / 2) (1 / 10) (10 ^ 7) (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 ∧
        exactSop₂ (1 / 2) (1 / 10) (10 ^ 7) (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 < 1 := by
  obtain ⟨Ω, mΩ, P, hP, h₁, h₂, hind, hh₁, hh₂⟩ :=
    exists_rayleigh_fading_pair (Lp := 1) (d₁ := 50) (d₂ := 100)
      (by norm_num) (by norm_num) (by norm_num) 3
  have hlam₁ : 0 < pathLossMean 1 50 3 := pathLossMean_pos (by norm_num) (by norm_num) 3
  have hlam₂ : 0 < pathLossMean 1 100 3 := pathLossMean_pos (by norm_num) (by norm_num) 3
  have hs₁ := secrecyOutageProb₁_D₂_eq hind hh₁ hh₂ (by norm_num) (by norm_num) (by norm_num)
    (α := 1 / 2) (β := 1 / 10) (ρt := 10 ^ 7) (rth₁ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs₂ := secrecyOutageProb₂_D₂_eq hind hh₁ hh₂ (by norm_num) (by norm_num) (by norm_num)
    (α := 1 / 2) (β := 1 / 10) (ρt := 10 ^ 7) (rth₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hge₁ : alpha1b (1 / 10) 1 ≤ 1 / 2 := by
    rw [alpha1b_def, Real.rpow_one 2]; norm_num
  have hge₂ : alpha1b (1 / 10) 1 ≤ 1 - (1 / 2 : ℝ) := by
    rw [alpha1b_def, Real.rpow_one 2]; norm_num
  have hb₁ : 0 < exactSop₁ (1 / 2) (1 / 10) (10 ^ 7)
        (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 ∧
      exactSop₁ (1 / 2) (1 / 10) (10 ^ 7)
        (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 < 1 :=
    exactSop₁_pos_and_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hlam₁ hlam₂ (by norm_num) hge₁
  have hb₂ : 0 < exactSop₂ (1 / 2) (1 / 10) (10 ^ 7)
        (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 ∧
      exactSop₂ (1 / 2) (1 / 10) (10 ^ 7)
        (pathLossMean 1 50 3) (pathLossMean 1 100 3) 1 < 1 := by
    rw [exactSop₂_eq_exactSop₁ (by norm_num) (by norm_num) (by norm_num)]
    exact exactSop₁_pos_and_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hlam₂ hlam₁ (by norm_num) hge₂
  exact ⟨Ω, mΩ, P, hP, h₁, h₂, hind, hh₁, hh₂, hs₁, hs₂, hb₁.1, hb₁.2, hb₂.1, hb₂.2⟩

end Papers.arxiv_2308_08811
