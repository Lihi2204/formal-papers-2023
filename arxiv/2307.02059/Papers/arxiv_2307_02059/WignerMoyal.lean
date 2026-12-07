module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v4),
   https://arxiv.org/abs/2307.02059v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.Wigner

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2307_02059.WignerGaussians

/-!
# Moyal Trace Identity on Trace-Class Operators and General Wigner Normalization

Extension of the Wigner representation from `Wigner.lean` to the full `L²(ℝ²)` Moyal trace
identity and general phase-space normalization (`main.tex:115, 123–125`) for `arXiv:2307.02059v4`:

* Rank-one Moyal inner product via Gabor STFT Plancherel orthogonality (`moyal_rankOne`).
* `L²(ℝ²)` membership `wignerOp_memLp_two` for every trace-class operator `ρ` and closed-graph
  bounded linear embedding `wignerOpLpCLM : TraceClassEnd CVHilbert →L[ℂ] L²(ℝ × ℝ; ℂ)`.
* Full trace-class Moyal / Born trace identity `moyal_trace_wignerOp` and `moyal_trace`
  (Sec. 2.3, Eq. `(9)`, `main.tex:123–124`): `∫ W^G(x, p) W_ρ(x, p) dx dp = Tr(G ρ)`.
* General Wigner normalization `integral_wignerOp_eq_trace` and
  `integral_wignerOp_eq_one_of_isDensityState` (`main.tex:115`): for any trace-class `ρ` with
  integrable Wigner function, `∫ W_ρ(x, p) dx dp = Tr(ρ)`.

## Main declarations

* `Papers.arxiv_2307_02059.integrable_wignerOp_rankOne_mul_star`
* `Papers.arxiv_2307_02059.moyal_rankOne`
* `Papers.arxiv_2307_02059.wignerOp_memLp_two`
* `Papers.arxiv_2307_02059.wignerOpLpCLM`
* `Papers.arxiv_2307_02059.moyal_trace_wignerOp`
* `Papers.arxiv_2307_02059.moyal_trace`
* `Papers.arxiv_2307_02059.integral_wignerOp_eq_trace`
* `Papers.arxiv_2307_02059.integral_wignerOp_eq_one_of_isDensityState`

## Source correspondence

* `sec:frame` (`\label{eq:Bonn-W}`, Eq. `(9)`, `main.tex:123–124`): `moyal_rankOne`,
  `wignerOpLpCLM`, `moyal_trace_wignerOp`, `moyal_trace`.
* `sec:frame` (`main.tex:115`): `integral_wignerOp_eq_trace`,
  `integral_wignerOp_eq_one_of_isDensityState`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap TauCeti
open Compat
open scoped ENNReal InnerProductSpace Real

/-! ### Change-of-variables and rank-one Moyal orthogonality -/

private lemma integrable_comp_prod_mul {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : Integrable f (volume : Measure (ℝ × ℝ)))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Integrable (fun q : ℝ × ℝ ↦ f (c₁ * q.1, c₂ * q.2)) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hf ⊢
  have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f (c₁ * q.1, c₂ * q.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hq : QuasiMeasurePreserving (Prod.map (c₁ * ·) (c₂ * ·))
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc₁).prodMap
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc₂)
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  rw [integrable_prod_iff hmeas]
  rw [integrable_prod_iff hf.aestronglyMeasurable] at hf
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ),
      Integrable (fun y : ℝ ↦ f (c₁ * x, c₂ * y)) (volume : Measure ℝ) := by
    have hq1 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc₁
    filter_upwards [hq1.ae hf.1] with x hx
    exact hx.comp_mul_left' hc₂
  have h2 : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖f (c₁ * x, c₂ * y)‖) (volume : Measure ℝ) := by
    have heq : (fun x : ℝ ↦ ∫ y : ℝ, ‖f (c₁ * x, c₂ * y)‖) =
        fun x : ℝ ↦ |c₂|⁻¹ * ∫ y : ℝ, ‖f (c₁ * x, y)‖ := by
      funext x
      simpa [smul_eq_mul, abs_inv] using
        Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖f (c₁ * x, y)‖) c₂
    rw [heq]
    exact (hf.2.comp_mul_left' hc₁).const_mul |c₂|⁻¹
  exact ⟨h1, h2⟩

private lemma integral_comp_prod_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Integrable f (volume : Measure (ℝ × ℝ)))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (∫ q : ℝ × ℝ, f (c₁ * q.1, c₂ * q.2)) =
      (|c₁|⁻¹ * |c₂|⁻¹) • ∫ u : ℝ × ℝ, f u := by
  have hf_scaled := integrable_comp_prod_mul hf hc₁ hc₂
  rw [Measure.volume_eq_prod ℝ ℝ] at hf hf_scaled ⊢
  rw [integral_prod _ hf_scaled, integral_prod _ hf]
  have heq : (fun x : ℝ ↦ ∫ y : ℝ, f (c₁ * x, c₂ * y)) =
      fun x : ℝ ↦ |c₂|⁻¹ • ∫ y : ℝ, f (c₁ * x, y) := by
    funext x
    rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ f (c₁ * x, y)) c₂, abs_inv]
  rw [heq, integral_smul, Measure.integral_comp_mul_left (fun x : ℝ ↦ ∫ y : ℝ, f (x, y)) c₁,
    abs_inv, smul_smul, mul_comm |c₁|⁻¹ |c₂|⁻¹]

private lemma wignerOp_rankOne_mul_star (ψ₁ φ₁ ψ₂ φ₂ : CVHilbert) (x p : ℝ) :
    wignerOp (traceClassRankOne ψ₁ φ₁) x p *
        star (wignerOp (traceClassRankOne ψ₂ φ₂) x p) =
      ((Real.pi : ℂ)⁻¹ ^ 2) *
        (Gabor.stft φ₁ (parityOp ψ₁) (-2 * x) ((-Real.pi⁻¹) * p) *
          star (Gabor.stft φ₂ (parityOp ψ₂) (-2 * x) ((-Real.pi⁻¹) * p))) := by
  rw [wignerOp_traceClassRankOne_eq_stft, wignerOp_traceClassRankOne_eq_stft]
  have hpi_star : star ((Real.pi : ℂ)⁻¹) = (Real.pi : ℂ)⁻¹ := by simp
  have hexp_star :
      Complex.exp (Complex.I * ((2 * x * p : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((2 * x * p : ℝ) : ℂ))) = 1 := by
    simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    simp
  have hdiv : -p / Real.pi = (-Real.pi⁻¹) * p := by ring
  simp only [star_mul', hpi_star, hdiv]
  calc
    (Real.pi : ℂ)⁻¹ * Complex.exp (Complex.I * ((2 * x * p : ℝ) : ℂ)) *
        Gabor.stft φ₁ (parityOp ψ₁) (-2 * x) ((-Real.pi⁻¹) * p) *
      ((Real.pi : ℂ)⁻¹ * star (Complex.exp (Complex.I * ((2 * x * p : ℝ) : ℂ))) *
        star (Gabor.stft φ₂ (parityOp ψ₂) (-2 * x) ((-Real.pi⁻¹) * p)))
      = ((Real.pi : ℂ)⁻¹ ^ 2) *
          (Complex.exp (Complex.I * ((2 * x * p : ℝ) : ℂ)) *
            star (Complex.exp (Complex.I * ((2 * x * p : ℝ) : ℂ)))) *
          (Gabor.stft φ₁ (parityOp ψ₁) (-2 * x) ((-Real.pi⁻¹) * p) *
            star (Gabor.stft φ₂ (parityOp ψ₂) (-2 * x) ((-Real.pi⁻¹) * p))) := by
        ring
    _ = ((Real.pi : ℂ)⁻¹ ^ 2) *
          (Gabor.stft φ₁ (parityOp ψ₁) (-2 * x) ((-Real.pi⁻¹) * p) *
            star (Gabor.stft φ₂ (parityOp ψ₂) (-2 * x) ((-Real.pi⁻¹) * p))) := by
        rw [hexp_star, mul_one]

/-- Integrability of the rank-one Wigner product `W_{|ψ₁⟩⟨φ₁|} · star W_{|ψ₂⟩⟨φ₂|}` on
`ℝ × ℝ`. -/
theorem integrable_wignerOp_rankOne_mul_star (ψ₁ φ₁ ψ₂ φ₂ : CVHilbert) :
    Integrable (fun q : ℝ × ℝ ↦
        wignerOp (traceClassRankOne ψ₁ φ₁) q.1 q.2 *
          star (wignerOp (traceClassRankOne ψ₂ φ₂) q.1 q.2))
      (volume : Measure (ℝ × ℝ)) := by
  have heq :
      (fun q : ℝ × ℝ ↦
        wignerOp (traceClassRankOne ψ₁ φ₁) q.1 q.2 *
          star (wignerOp (traceClassRankOne ψ₂ φ₂) q.1 q.2)) =
      fun q : ℝ × ℝ ↦
        ((Real.pi : ℂ)⁻¹ ^ 2) *
          (Gabor.stft φ₁ (parityOp ψ₁) (-2 * q.1) ((-Real.pi⁻¹) * q.2) *
            star (Gabor.stft φ₂ (parityOp ψ₂) (-2 * q.1) ((-Real.pi⁻¹) * q.2))) := by
    funext q
    exact wignerOp_rankOne_mul_star ψ₁ φ₁ ψ₂ φ₂ q.1 q.2
  rw [heq]
  refine (integrable_comp_prod_mul
    (Gabor.integrable_stft_mul_star φ₁ (parityOp ψ₁) φ₂ (parityOp ψ₂))
    (by norm_num) (neg_ne_zero.mpr (inv_ne_zero Real.pi_ne_zero))).const_mul _

/-- Rank-one Moyal inner product identity:
`(2π) ∫ W_{|ψ₁⟩⟨φ₁|}(x, p) star(W_{|ψ₂⟩⟨φ₂|}(x, p)) = ⟪ψ₂, ψ₁⟫_ℂ ⟪φ₁, φ₂⟫_ℂ`. -/
theorem moyal_rankOne (ψ₁ φ₁ ψ₂ φ₂ : CVHilbert) :
    (2 * Real.pi : ℂ) * ∫ q : ℝ × ℝ,
        wignerOp (traceClassRankOne ψ₁ φ₁) q.1 q.2 *
          star (wignerOp (traceClassRankOne ψ₂ φ₂) q.1 q.2) =
      ⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  have hfn :
      (fun q : ℝ × ℝ ↦
        wignerOp (traceClassRankOne ψ₁ φ₁) q.1 q.2 *
          star (wignerOp (traceClassRankOne ψ₂ φ₂) q.1 q.2)) =
      fun q : ℝ × ℝ ↦
        ((Real.pi : ℂ)⁻¹ ^ 2) *
          (Gabor.stft φ₁ (parityOp ψ₁) (-2 * q.1) ((-Real.pi⁻¹) * q.2) *
            star (Gabor.stft φ₂ (parityOp ψ₂) (-2 * q.1) ((-Real.pi⁻¹) * q.2))) := by
    funext q
    exact wignerOp_rankOne_mul_star ψ₁ φ₁ ψ₂ φ₂ q.1 q.2
  rw [hfn, integral_const_mul,
    integral_comp_prod_mul (Gabor.integrable_stft_mul_star φ₁ (parityOp ψ₁) φ₂ (parityOp ψ₂))
      (by norm_num) (neg_ne_zero.mpr (inv_ne_zero Real.pi_ne_zero)),
    Gabor.integral_stft_mul_star, parityOp.inner_map_map]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc1 : |(-2 : ℝ)|⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  have hc2 : |(-Real.pi⁻¹ : ℝ)|⁻¹ = Real.pi := by
    rw [abs_neg, abs_inv, inv_inv, abs_of_pos Real.pi_pos]
  rw [hc1, hc2, Complex.real_smul]
  push_cast
  field_simp [hpi]

/-! ### `L²(ℝ²)` embedding and full Moyal trace identity (Sec. 2.3, `main.tex:123`, Eq. `(9)`) -/

private lemma wignerOp_rankOne_memLp_two (ψ φ : CVHilbert) :
    MemLp (fun q : ℝ × ℝ ↦ wignerOp (traceClassRankOne ψ φ) q.1 q.2) 2
      (volume : Measure (ℝ × ℝ)) := by
  rw [memLp_two_iff_integrable_sq_norm
    (continuous_wignerOp (traceClassRankOne ψ φ)).aestronglyMeasurable]
  have heq : (fun q : ℝ × ℝ ↦ ‖wignerOp (traceClassRankOne ψ φ) q.1 q.2‖ ^ 2) =
      fun q : ℝ × ℝ ↦
        (wignerOp (traceClassRankOne ψ φ) q.1 q.2 *
          star (wignerOp (traceClassRankOne ψ φ) q.1 q.2)).re := by
    funext q
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [heq]
  exact Complex.reCLM.integrable_comp (integrable_wignerOp_rankOne_mul_star ψ φ ψ φ)

private lemma lp2_norm_sq_eq_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : Y, ‖(f : Y → ℂ) x‖ ^ 2 ∂μ := by
  have hsq : ‖f‖ ^ 2 = Complex.reCLM ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [hsq, L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma norm_toLp_wignerOp_rankOne (ψ φ : CVHilbert) :
    ‖(wignerOp_rankOne_memLp_two ψ φ).toLp _‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (‖ψ‖ * ‖φ‖) := by
  have hsq : ‖(wignerOp_rankOne_memLp_two ψ φ).toLp _‖ ^ 2 =
      ((2 * Real.pi)⁻¹) * (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [lp2_norm_sq_eq_integral]
    have hint : (∫ q : ℝ × ℝ,
          ‖((wignerOp_rankOne_memLp_two ψ φ).toLp _ : ℝ × ℝ → ℂ) q‖ ^ 2) =
        (∫ q : ℝ × ℝ,
          wignerOp (traceClassRankOne ψ φ) q.1 q.2 *
            star (wignerOp (traceClassRankOne ψ φ) q.1 q.2)).re := by
      have hcomm := Complex.reCLM.integral_comp_comm
        (integrable_wignerOp_rankOne_mul_star ψ φ ψ φ)
      rw [← Complex.reCLM_apply, ← hcomm]
      refine integral_congr_ae ?_
      filter_upwards [(wignerOp_rankOne_memLp_two ψ φ).coeFn_toLp] with q hq
      rw [hq, ← starRingEnd_apply, Complex.mul_conj, Complex.reCLM_apply, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hint]
    have hm := congrArg Complex.re (moyal_rankOne ψ φ ψ φ)
    have hmul : (2 * Real.pi) *
        (∫ q : ℝ × ℝ, wignerOp (traceClassRankOne ψ φ) q.1 q.2 *
          star (wignerOp (traceClassRankOne ψ φ) q.1 q.2)).re =
        (‖ψ‖ * ‖φ‖) ^ 2 := by
      have hre : ((2 * Real.pi : ℂ) * ∫ q : ℝ × ℝ,
            wignerOp (traceClassRankOne ψ φ) q.1 q.2 *
              star (wignerOp (traceClassRankOne ψ φ) q.1 q.2)).re =
          (2 * Real.pi) * (∫ q : ℝ × ℝ, wignerOp (traceClassRankOne ψ φ) q.1 q.2 *
            star (wignerOp (traceClassRankOne ψ φ) q.1 q.2)).re := by
        simp [Complex.mul_re]
      rw [← hre, hm, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow, mul_pow]
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hrhs_sq : ((Real.sqrt (2 * Real.pi))⁻¹ * (‖ψ‖ * ‖φ‖)) ^ 2 =
      ((2 * Real.pi)⁻¹) * (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  have hnonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (‖ψ‖ * ‖φ‖) := by positivity
  nlinarith [norm_nonneg ((wignerOp_rankOne_memLp_two ψ φ).toLp _)]

private lemma memLp_wignerOp_sum {N : ℕ} (y u : ℕ → CVHilbert) :
    MemLp (fun q : ℝ × ℝ ↦
        wignerOp (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) q.1 q.2) 2
      (volume : Measure (ℝ × ℝ)) := by
  have heq : (fun q : ℝ × ℝ ↦
        wignerOp (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) q.1 q.2) =
      fun q : ℝ × ℝ ↦ ∑ n ∈ Finset.range N, wignerOp (traceClassRankOne (y n) (u n)) q.1 q.2 := by
    funext q
    induction Finset.range N using Finset.induction with
    | empty => simp
    | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
  rw [heq]
  induction Finset.range N using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (wignerOp_rankOne_memLp_two (y k) (u k)).add ih

private lemma wignerOp_partialSum_toLp (y u : ℕ → CVHilbert) (N : ℕ) :
    (memLp_wignerOp_sum (N := N) y u).toLp _ =
      ∑ n ∈ Finset.range N, (wignerOp_rankOne_memLp_two (y n) (u n)).toLp _ := by
  apply Lp.ext
  have hcoe_sum :
      (⇑(∑ n ∈ Finset.range N,
          (wignerOp_rankOne_memLp_two (y n) (u n)).toLp _) : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun q ↦ ∑ n ∈ Finset.range N, wignerOp (traceClassRankOne (y n) (u n)) q.1 q.2 := by
    induction Finset.range N using Finset.induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with q hq
      simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add ((wignerOp_rankOne_memLp_two (y k) (u k)).toLp _)
          (∑ n ∈ s, (wignerOp_rankOne_memLp_two (y n) (u n)).toLp _),
        (wignerOp_rankOne_memLp_two (y k) (u k)).coeFn_toLp, ih] with q hadd hk' ih'
      rw [hadd, Pi.add_apply, hk', ih']
  filter_upwards [(memLp_wignerOp_sum (N := N) y u).coeFn_toLp, hcoe_sum] with q h1 h2
  rw [h1, h2]
  induction Finset.range N using Finset.induction with
  | empty => simp
  | @insert k s hk ih => simp [Finset.sum_insert hk, ih]

/-- For every trace-class operator `ρ`, the Wigner function `(x, p) ↦ W_ρ(x, p)` belongs to
`L²(ℝ × ℝ; ℂ)`. -/
theorem wignerOp_memLp_two (ρ : TraceClassEnd CVHilbert) :
    MemLp (fun q : ℝ × ℝ ↦ wignerOp ρ q.1 q.2) 2 (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨y, u, hsumm, hhas⟩ := exists_hasSum_traceClassRankOne ρ
  let W : ℕ → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun N ↦
    ∑ n ∈ Finset.range N, (wignerOp_rankOne_memLp_two (y n) (u n)).toLp _
  have hsumm_lp : Summable (fun n ↦ (wignerOp_rankOne_memLp_two (y n) (u n)).toLp _) := by
    refine Summable.of_norm_bounded
      (g := fun n ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (‖y n‖ * ‖u n‖))
      (hsumm.mul_left _) (fun n ↦ norm_toLp_wignerOp_rankOne (y n) (u n))
  let F : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    ∑' n, (wignerOp_rankOne_memLp_two (y n) (u n)).toLp _
  have hlim : Tendsto W atTop (𝓝 F) := hsumm_lp.hasSum.tendsto_sum_nat
  have hmeas_lim : TendstoInMeasure (volume : Measure (ℝ × ℝ)) (fun N ↦ (W N : ℝ × ℝ → ℂ))
      atTop (F : ℝ × ℝ → ℂ) := tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas_lim.exists_seq_tendsto_ae
  have hW_ae : ∀ N, (⇑(W N) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun q ↦ wignerOp (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) q.1 q.2 :=
    fun N ↦ by
      have hWeq : W N = (memLp_wignerOp_sum (N := N) y u).toLp _ :=
        (wignerOp_partialSum_toLp y u N).symm
      rw [hWeq]
      exact (memLp_wignerOp_sum (N := N) y u).coeFn_toLp
  have hW_ae_all : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      ∀ k : ℕ, (⇑(W (φ k)) : ℝ × ℝ → ℂ) q =
        wignerOp (∑ n ∈ Finset.range (φ k), traceClassRankOne (y n) (u n)) q.1 q.2 :=
    ae_all_iff.mpr fun k ↦ hW_ae (φ k)
  have hpt_ae : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), (F : ℝ × ℝ → ℂ) q = wignerOp ρ q.1 q.2 := by
    filter_upwards [hφ_ae, hW_ae_all] with q hq1 hq2
    have hq_unif : Tendsto (fun k : ℕ ↦
        wignerOp (∑ n ∈ Finset.range (φ k), traceClassRankOne (y n) (u n)) q.1 q.2)
        atTop (𝓝 (wignerOp ρ q.1 q.2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htend_σ := hhas.tendsto_sum_nat.comp hφ_mono.tendsto_atTop
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_σ) (Real.pi * ε) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, ← wignerOp_sub]
      have hd := hK k hk
      rw [Function.comp_apply, dist_eq_norm] at hd
      calc
        ‖wignerOp ((∑ n ∈ Finset.range (φ k), traceClassRankOne (y n) (u n)) - ρ) q.1 q.2‖
            ≤ Real.pi⁻¹ * ‖(∑ n ∈ Finset.range (φ k), traceClassRankOne (y n) (u n)) - ρ‖ :=
              norm_wignerOp_le _ q.1 q.2
        _ < Real.pi⁻¹ * (Real.pi * ε) := by gcongr
        _ = ε := by field_simp [Real.pi_ne_zero]
    have hq_ae2 : Tendsto (fun k : ℕ ↦ (⇑(W (φ k)) : ℝ × ℝ → ℂ) q) atTop
        (𝓝 ((F : ℝ × ℝ → ℂ) q)) := hq1
    have hq_eq : (fun k : ℕ ↦ (⇑(W (φ k)) : ℝ × ℝ → ℂ) q) =
        fun k : ℕ ↦ wignerOp (∑ n ∈ Finset.range (φ k), traceClassRankOne (y n) (u n)) q.1 q.2 :=
      funext hq2
    rw [hq_eq] at hq_ae2
    exact tendsto_nhds_unique hq_ae2 hq_unif
  exact (Lp.memLp F).ae_eq hpt_ae

private def wignerOpLpLinear :
    TraceClassEnd CVHilbert →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun ρ := (wignerOp_memLp_two ρ).toLp (fun q : ℝ × ℝ ↦ wignerOp ρ q.1 q.2)
  map_add' ρ σ := by
    apply Lp.ext
    filter_upwards [(wignerOp_memLp_two (ρ + σ)).coeFn_toLp,
      Lp.coeFn_add ((wignerOp_memLp_two ρ).toLp _) ((wignerOp_memLp_two σ).toLp _),
      (wignerOp_memLp_two ρ).coeFn_toLp, (wignerOp_memLp_two σ).coeFn_toLp] with q h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, wignerOp_add]
  map_smul' c ρ := by
    apply Lp.ext
    filter_upwards [(wignerOp_memLp_two (c • ρ)).coeFn_toLp,
      Lp.coeFn_smul c ((wignerOp_memLp_two ρ).toLp _),
      (wignerOp_memLp_two ρ).coeFn_toLp] with q h1 h2 h3
    simp only [RingHom.id_apply] at h2 ⊢
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, wignerOp_smul]

private lemma wignerOpLpLinear_closedGraph (u : ℕ → TraceClassEnd CVHilbert)
    (ρ : TraceClassEnd CVHilbert) (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hu : Tendsto u atTop (𝓝 ρ)) (hF : Tendsto (wignerOpLpLinear ∘ u) atTop (𝓝 F)) :
    F = wignerOpLpLinear ρ := by
  have _instCS : CompleteSpace (TraceClassEnd CVHilbert) :=
    (NuclearOperator.traceClassEquiv ℂ CVHilbert CVHilbert).symm.toIsometryEquiv.completeSpace
  have hmeas : TendstoInMeasure (volume : Measure (ℝ × ℝ))
      (fun n ↦ (wignerOpLpLinear (u n) : ℝ × ℝ → ℂ)) atTop (F : ℝ × ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hF
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      ∀ k : ℕ, (⇑(wignerOpLpLinear (u (φ k))) : ℝ × ℝ → ℂ) q = wignerOp (u (φ k)) q.1 q.2 :=
    ae_all_iff.mpr fun k ↦ (wignerOp_memLp_two (u (φ k))).coeFn_toLp
  have hcoe_ρ : (⇑(wignerOpLpLinear ρ) : ℝ × ℝ → ℂ) =ᵐ[volume] fun q ↦ wignerOp ρ q.1 q.2 :=
    (wignerOp_memLp_two ρ).coeFn_toLp
  apply Lp.ext
  filter_upwards [hφ_ae, hcoe_all, hcoe_ρ] with q hq1 hq2 hq3
  have hq_unif : Tendsto (fun k : ℕ ↦ wignerOp (u (φ k)) q.1 q.2) atTop
      (𝓝 (wignerOp ρ q.1 q.2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hu.comp hφ_mono.tendsto_atTop))
      (Real.pi * ε) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, ← wignerOp_sub]
    have hd := hK k hk
    rw [Function.comp_apply, dist_eq_norm] at hd
    calc
      ‖wignerOp (u (φ k) - ρ) q.1 q.2‖ ≤ Real.pi⁻¹ * ‖u (φ k) - ρ‖ :=
        norm_wignerOp_le _ q.1 q.2
      _ < Real.pi⁻¹ * (Real.pi * ε) := by gcongr
      _ = ε := by field_simp [Real.pi_ne_zero]
  have hq_eq : (fun k : ℕ ↦ (⇑(wignerOpLpLinear (u (φ k))) : ℝ × ℝ → ℂ) q) =
      fun k : ℕ ↦ wignerOp (u (φ k)) q.1 q.2 := funext hq2
  rw [hq_eq] at hq1
  rw [hq3]
  exact tendsto_nhds_unique hq1 hq_unif

/-- Bounded linear map embedding `TraceClassEnd CVHilbert` into `L²(ℝ × ℝ; ℂ)` via the Wigner
function `ρ ↦ W_ρ`. -/
def wignerOpLpCLM : TraceClassEnd CVHilbert →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  let _instCS : CompleteSpace (TraceClassEnd CVHilbert) :=
    (NuclearOperator.traceClassEquiv ℂ CVHilbert CVHilbert).symm.toIsometryEquiv.completeSpace
  ContinuousLinearMap.ofSeqClosedGraph wignerOpLpLinear_closedGraph

theorem coeFn_wignerOpLpCLM (ρ : TraceClassEnd CVHilbert) :
    (⇑(wignerOpLpCLM ρ) : ℝ × ℝ → ℂ) =ᵐ[volume] fun q ↦ wignerOp ρ q.1 q.2 := by
  have happly : wignerOpLpCLM ρ = wignerOpLpLinear ρ := by
    change ContinuousLinearMap.ofSeqClosedGraph wignerOpLpLinear_closedGraph ρ = wignerOpLpLinear ρ
    rw [ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  rw [happly]
  exact (wignerOp_memLp_two ρ).coeFn_toLp

private lemma inner_wignerOpLpCLM_eq_integral (G ρ : TraceClassEnd CVHilbert) :
    ⟪wignerOpLpCLM G, wignerOpLpCLM ρ⟫_ℂ =
      ∫ q : ℝ × ℝ, wignerOp ρ q.1 q.2 * star (wignerOp G q.1 q.2) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_wignerOpLpCLM G, coeFn_wignerOpLpCLM ρ] with q hG hρ
  rw [hG, hρ, RCLike.inner_apply, starRingEnd_apply]

private lemma integrable_wignerOp_mul_star (G ρ : TraceClassEnd CVHilbert) :
    Integrable (fun q : ℝ × ℝ ↦ wignerOp ρ q.1 q.2 * star (wignerOp G q.1 q.2))
      (volume : Measure (ℝ × ℝ)) := by
  have h1 := wignerOp_memLp_two ρ
  have h2 : MemLp (fun q : ℝ × ℝ ↦ star (wignerOp G q.1 q.2)) 2 (volume : Measure (ℝ × ℝ)) :=
    (wignerOp_memLp_two G).norm.mono'
      (continuous_star.comp (continuous_wignerOp G)).aestronglyMeasurable
      (ae_of_all volume fun q ↦ by rw [norm_star])
  exact h1.integrable_mul h2

private lemma moyal_inner_rankOne (ψ₁ φ₁ ψ₂ φ₂ : CVHilbert) :
    (2 * Real.pi : ℂ) *
        ⟪wignerOpLpCLM (traceClassRankOne ψ₂ φ₂), wignerOpLpCLM (traceClassRankOne ψ₁ φ₁)⟫_ℂ =
      traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM
          (TauCeti.traceClassAdjointLIE (traceClassRankOne ψ₂ φ₂)).toContinuousLinearMap
          (traceClassRankOne ψ₁ φ₁)) := by
  rw [inner_wignerOpLpCLM_eq_integral, moyal_rankOne]
  have hadj : (TauCeti.traceClassAdjointLIE (traceClassRankOne ψ₂ φ₂)).toContinuousLinearMap =
      InnerProductSpace.rankOne ℂ φ₂ ψ₂ := by
    rw [TauCeti.toContinuousLinearMap_traceClassAdjointLIE,
      TauCeti.toContinuousLinearMap_traceClassRankOne, InnerProductSpace.adjoint_rankOne]
  have hmul : TauCeti.mulLeftCLM
      (TauCeti.traceClassAdjointLIE (traceClassRankOne ψ₂ φ₂)).toContinuousLinearMap
      (traceClassRankOne ψ₁ φ₁) =
      traceClassRankOne (⟪ψ₂, ψ₁⟫_ℂ • φ₂) φ₁ := by
    apply OperatorGauge.Carrier.ext
    rw [TauCeti.toContinuousLinearMap_mulLeftCLM, hadj,
      TauCeti.toContinuousLinearMap_traceClassRankOne,
      TauCeti.toContinuousLinearMap_traceClassRankOne]
    ext x
    simp [InnerProductSpace.rankOne_apply, smul_smul, mul_comm]
  rw [hmul, TauCeti.traceClassTraceCLM_traceClassRankOne, inner_smul_right]

private def traceMulLeftCLM (ρ : TraceClassEnd CVHilbert) :
    (CVHilbert →L[ℂ] CVHilbert) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ traceClassTraceCLM ℂ CVHilbert (TauCeti.mulLeftCLM A ρ)
      map_add' := fun A B ↦ by
        rw [← map_add]
        congr 1
        apply OperatorGauge.Carrier.ext
        simp only [TauCeti.toContinuousLinearMap_mulLeftCLM,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
        ext x
        simp
      map_smul' := fun c A ↦ by
        rw [← map_smul]
        congr 1
        apply OperatorGauge.Carrier.ext
        simp only [TauCeti.toContinuousLinearMap_mulLeftCLM,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]
        ext x
        simp }
    ‖ρ‖ fun A ↦ by
      calc
        ‖traceClassTraceCLM ℂ CVHilbert (TauCeti.mulLeftCLM A ρ)‖
            ≤ ‖traceClassTraceCLM ℂ CVHilbert‖ * ‖TauCeti.mulLeftCLM A ρ‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖TauCeti.mulLeftCLM A ρ‖ := by gcongr; exact TauCeti.norm_traceClassTraceCLM_le
        _ ≤ ‖TauCeti.mulLeftCLM A‖ * ‖ρ‖ := by rw [one_mul]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖A‖ * ‖ρ‖ := by gcongr; exact TauCeti.norm_mulLeftCLM_le A
        _ = ‖ρ‖ * ‖A‖ := mul_comm _ _

private lemma moyal_inner_all (G ρ : TraceClassEnd CVHilbert) :
    (2 * Real.pi : ℂ) * ⟪wignerOpLpCLM G, wignerOpLpCLM ρ⟫_ℂ =
      traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (TauCeti.traceClassAdjointLIE G).toContinuousLinearMap ρ) := by
  have hrank_G : ∀ (ψ₂ φ₂ : CVHilbert) (σ : TraceClassEnd CVHilbert),
      (2 * Real.pi : ℂ) * ⟪wignerOpLpCLM (traceClassRankOne ψ₂ φ₂), wignerOpLpCLM σ⟫_ℂ =
        traceClassTraceCLM ℂ CVHilbert
          (TauCeti.mulLeftCLM
            (TauCeti.traceClassAdjointLIE (traceClassRankOne ψ₂ φ₂)).toContinuousLinearMap σ) := by
    intro ψ₂ φ₂ σ
    let L : TraceClassEnd CVHilbert →L[ℂ] ℂ :=
      ((2 * Real.pi : ℂ) • (innerSL ℂ (wignerOpLpCLM (traceClassRankOne ψ₂ φ₂)))).comp
        wignerOpLpCLM
    let R : TraceClassEnd CVHilbert →L[ℂ] ℂ :=
      (traceClassTraceCLM ℂ CVHilbert).comp
        (TauCeti.mulLeftCLM
          (TauCeti.traceClassAdjointLIE (traceClassRankOne ψ₂ φ₂)).toContinuousLinearMap)
    change L σ = R σ
    obtain ⟨y, u, _, hhas⟩ := exists_hasSum_traceClassRankOne σ
    have hsum_eq : ∀ N : ℕ, L (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) =
        R (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) := fun N ↦ by
      simp only [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ moyal_inner_rankOne (y n) (u n) ψ₂ φ₂
    have hL : Tendsto (fun N ↦ L (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)))
        atTop (𝓝 (L σ)) := L.continuous.continuousAt.tendsto.comp hhas.tendsto_sum_nat
    have hR : Tendsto (fun N ↦ R (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)))
        atTop (𝓝 (R σ)) := R.continuous.continuousAt.tendsto.comp hhas.tendsto_sum_nat
    exact tendsto_nhds_unique hL (hR.congr fun N ↦ (hsum_eq N).symm)
  let ΦL : TraceClassEnd CVHilbert → ℂ := fun H ↦
    (2 * Real.pi : ℂ) * ⟪wignerOpLpCLM H, wignerOpLpCLM ρ⟫_ℂ
  let ΦR : TraceClassEnd CVHilbert → ℂ := fun H ↦
    traceClassTraceCLM ℂ CVHilbert
      (TauCeti.mulLeftCLM (TauCeti.traceClassAdjointLIE H).toContinuousLinearMap ρ)
  have hΦL_add : ∀ A B, ΦL (A + B) = ΦL A + ΦL B := fun A B ↦ by
    simp only [ΦL, map_add, inner_add_left, mul_add]
  have hΦR_add : ∀ A B, ΦR (A + B) = ΦR A + ΦR B := fun A B ↦ by
    simp only [ΦR, map_add, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
    rw [← map_add]
    congr 1
    apply OperatorGauge.Carrier.ext
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.toContinuousLinearMap_mulLeftCLM]
    ext x
    simp
  have hΦ_sum : ∀ (y u : ℕ → CVHilbert) (N : ℕ),
      ΦL (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) =
        ΦR (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) := fun y u N ↦ by
    induction Finset.range N using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      change (2 * Real.pi : ℂ) * ⟪wignerOpLpCLM 0, wignerOpLpCLM ρ⟫_ℂ =
        traceClassTraceCLM ℂ CVHilbert
          (TauCeti.mulLeftCLM (TauCeti.traceClassAdjointLIE 0).toContinuousLinearMap ρ)
      have hmul0 : TauCeti.mulLeftCLM
          (TauCeti.traceClassAdjointLIE (0 : TraceClassEnd CVHilbert)).toContinuousLinearMap ρ =
          0 := by
        apply OperatorGauge.Carrier.ext
        rw [TauCeti.toContinuousLinearMap_mulLeftCLM,
          TauCeti.toContinuousLinearMap_traceClassAdjointLIE]
        ext x
        simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero]
      rw [hmul0, map_zero, map_zero, inner_zero_left, mul_zero]
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, hΦL_add, hΦR_add, ih]
      congr 1
      exact hrank_G (y k) (u k) ρ
  obtain ⟨y, u, _, hhasG⟩ := exists_hasSum_traceClassRankOne G
  have hcontL : Continuous ΦL :=
    continuous_const.mul (wignerOpLpCLM.continuous.inner continuous_const)
  have hΦR_eq : ΦR = fun H ↦
      traceMulLeftCLM ρ ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
        (TauCeti.traceClassAdjointLIE H)) := by
    funext H
    dsimp only [ΦR, traceMulLeftCLM]
    rw [LinearMap.mkContinuous_apply, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
    rfl
  have hcontR : Continuous ΦR := by
    rw [hΦR_eq]
    exact (traceMulLeftCLM ρ).continuous.comp
      ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.comp
        TauCeti.traceClassAdjointLIE.continuous)
  have hL := hcontL.continuousAt.tendsto.comp hhasG.tendsto_sum_nat
  have hR := hcontR.continuousAt.tendsto.comp hhasG.tendsto_sum_nat
  exact tendsto_nhds_unique hL (hR.congr fun N ↦ (hΦ_sum y u N).symm)

/-- Moyal trace identity (adjoint form):
`(2π) ∫ W_ρ(x, p) star(W_G(x, p)) = Tr(G† ρ)` for all `G, ρ : TraceClassEnd CVHilbert`. -/
theorem moyal_trace_wignerOp (G ρ : TraceClassEnd CVHilbert) :
    Integrable (fun q : ℝ × ℝ ↦ wignerOp ρ q.1 q.2 * star (wignerOp G q.1 q.2))
        (volume : Measure (ℝ × ℝ)) ∧
      (2 * Real.pi : ℂ) * ∫ q : ℝ × ℝ, wignerOp ρ q.1 q.2 * star (wignerOp G q.1 q.2) =
        traceClassTraceCLM ℂ CVHilbert
          (TauCeti.mulLeftCLM (TauCeti.traceClassAdjointLIE G).toContinuousLinearMap ρ) := by
  refine ⟨integrable_wignerOp_mul_star G ρ, ?_⟩
  rw [← inner_wignerOpLpCLM_eq_integral G ρ]
  exact moyal_inner_all G ρ

/-- Full Moyal / Born trace identity (Sec. 2.3, Eq. `(9)`, `main.tex:123–124`):
`∫ W^G(x, p) W_ρ(x, p) dx dp = Tr(G ρ)` for all `G, ρ : TraceClassEnd CVHilbert`. -/
theorem moyal_trace (G ρ : TraceClassEnd CVHilbert) :
    Integrable (fun q : ℝ × ℝ ↦ wignerDual G q.1 q.2 * wignerOp ρ q.1 q.2)
        (volume : Measure (ℝ × ℝ)) ∧
      ∫ q : ℝ × ℝ, wignerDual G q.1 q.2 * wignerOp ρ q.1 q.2 =
        traceClassTraceCLM ℂ CVHilbert (TauCeti.mulLeftCLM G.toContinuousLinearMap ρ) := by
  have hm := moyal_trace_wignerOp (TauCeti.traceClassAdjointLIE G) ρ
  have heq : (fun q : ℝ × ℝ ↦ wignerDual G q.1 q.2 * wignerOp ρ q.1 q.2) =
      fun q : ℝ × ℝ ↦
        (2 * Real.pi : ℂ) *
          (wignerOp ρ q.1 q.2 * star (wignerOp (TauCeti.traceClassAdjointLIE G) q.1 q.2)) := by
    funext q
    rw [wignerDual_def, wignerOp_traceClassAdjointLIE, star_star]
    ring
  rw [heq]
  refine ⟨hm.1.const_mul _, ?_⟩
  rw [integral_const_mul, hm.2, TauCeti.traceClassAdjointLIE_apply_apply]

/-! ### General Wigner normalization (`main.tex:115`) -/

private def approxIdDensity (R : ℝ) (q : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * R ^ 2)⁻¹ * Real.exp (-((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2)))

private lemma approxIdDensity_nonneg (R : ℝ) (q : ℝ × ℝ) : 0 ≤ approxIdDensity R q := by
  dsimp only [approxIdDensity]
  positivity

private lemma integrable_approxIdDensity {R : ℝ} (hR : 0 < R) :
    Integrable (approxIdDensity R) (volume : Measure (ℝ × ℝ)) := by
  let fx : ℝ → ℝ := fun u ↦ (2 * Real.pi * R ^ 2)⁻¹ * Real.exp (-(1 / (2 * R ^ 2)) * u ^ 2)
  let gy : ℝ → ℝ := fun v ↦ Real.exp (-(1 / (2 * R ^ 2)) * v ^ 2)
  have hsplit : approxIdDensity R = fun q : ℝ × ℝ ↦ fx q.1 * gy q.2 := by
    funext q
    dsimp only [approxIdDensity, fx, gy]
    have hexp : -((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2)) =
        -(1 / (2 * R ^ 2)) * q.1 ^ 2 + -(1 / (2 * R ^ 2)) * q.2 ^ 2 := by ring
    rw [hexp, Real.exp_add]
    ring
  rw [hsplit, Measure.volume_eq_prod ℝ ℝ]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * R ^ 2))).const_mul _).mul_prod
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * R ^ 2)))

private lemma integral_approxIdDensity {R : ℝ} (hR : 0 < R) :
    ∫ q : ℝ × ℝ, approxIdDensity R q = 1 := by
  let fx : ℝ → ℝ := fun u ↦ (2 * Real.pi * R ^ 2)⁻¹ * Real.exp (-(1 / (2 * R ^ 2)) * u ^ 2)
  let gy : ℝ → ℝ := fun v ↦ Real.exp (-(1 / (2 * R ^ 2)) * v ^ 2)
  have hsplit : approxIdDensity R = fun q : ℝ × ℝ ↦ fx q.1 * gy q.2 := by
    funext q
    dsimp only [approxIdDensity, fx, gy]
    have hexp : -((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2)) =
        -(1 / (2 * R ^ 2)) * q.1 ^ 2 + -(1 / (2 * R ^ 2)) * q.2 ^ 2 := by ring
    rw [hexp, Real.exp_add]
    ring
  rw [hsplit, Measure.volume_eq_prod ℝ ℝ,
    integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) fx gy]
  dsimp only [fx, gy]
  rw [integral_const_mul, integral_gaussian, mul_assoc,
    ← Real.sqrt_mul (div_pos Real.pi_pos (by positivity)).le]
  have hsq : Real.pi / (1 / (2 * R ^ 2)) * (Real.pi / (1 / (2 * R ^ 2))) =
      (2 * Real.pi * R ^ 2) ^ 2 := by
    field_simp [hR.ne']
  rw [hsq, Real.sqrt_sq (by positivity), inv_mul_cancel₀ (by positivity)]

private def approxIdMeasure (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity (fun q ↦ ENNReal.ofReal (approxIdDensity R q))

private lemma isProbabilityMeasure_approxIdMeasure {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (approxIdMeasure R) := by
  refine ⟨?_⟩
  rw [approxIdMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_approxIdDensity hR)
      (ae_of_all volume (approxIdDensity_nonneg R)),
    integral_approxIdDensity hR, ENNReal.ofReal_one]

private def approxIdOp (R : ℝ) : TraceClassEnd CVHilbert :=
  ((R ^ 2 + 2⁻¹ : ℝ) : ℂ) •
    randomUnitaryChannel (approxIdMeasure R) (fun q ↦ displaceOp (phaseCoord q.1 q.2))
      (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0))

private lemma integrable_approxIdDisplace {R : ℝ} (hR : 0 < R) :
    Integrable
      (fun q : ℝ × ℝ ↦
        unitaryConjOfEquiv (displaceOp (phaseCoord q.1 q.2))
          (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0)
            (TauCeti.hermiteFunctionLp ℂ 0)))
      (approxIdMeasure R) := by
  have _ : IsProbabilityMeasure (approxIdMeasure R) := isProbabilityMeasure_approxIdMeasure hR
  refine integrable_unitaryConjOfEquiv (approxIdMeasure R)
    (fun q ↦ displaceOp (phaseCoord q.1 q.2)) _ ?_
  have hp : Continuous (fun q : ℝ × ℝ ↦ phaseCoord q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ phaseCoord q.1 q.2) =
        fun q : ℝ × ℝ ↦
          (((q.1 / Real.sqrt 2 : ℝ) : ℂ) + ((q.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) := by
      funext q
      rw [← Complex.re_add_im (phaseCoord q.1 q.2), phaseCoord_re, phaseCoord_im]
    rw [heq]
    fun_prop
  exact aestronglyMeasurable_unitaryConjOfEquiv_of_continuous (approxIdMeasure R) displaceOp
    continuous_displaceOp hp.aemeasurable _

private lemma gaussian_conv_1d {R : ℝ} (hR : 0 < R) (x : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / (2 * R ^ 2) + (x - u) ^ 2)))
        (volume : Measure ℝ) ∧
      (∫ u : ℝ, Real.exp (-(u ^ 2 / (2 * R ^ 2) + (x - u) ^ 2))) =
        Real.exp (-(x ^ 2 / (2 * R ^ 2 + 1))) *
          Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2))) := by
  let c : ℝ := (2 * R ^ 2 + 1) / (2 * R ^ 2)
  let m : ℝ := 2 * R ^ 2 * x / (2 * R ^ 2 + 1)
  have hc : 0 < c := by positivity
  have hcomp : (fun u : ℝ ↦ Real.exp (-(u ^ 2 / (2 * R ^ 2) + (x - u) ^ 2))) =
      fun u : ℝ ↦ Real.exp (-(x ^ 2 / (2 * R ^ 2 + 1))) * Real.exp (-c * (u - m) ^ 2) := by
    funext u
    rw [← Real.exp_add]
    congr 1
    dsimp only [c, m]
    field_simp [hR.ne', (by positivity : 2 * R ^ 2 + 1 ≠ 0)]
    ring
  rw [hcomp]
  refine ⟨((integrable_exp_neg_mul_sq hc).comp_sub_right m).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) m,
    integral_gaussian]

private lemma wignerDual_approxIdOp {R : ℝ} (hR : 0 < R) (x p : ℝ) :
    wignerDual (approxIdOp R) x p =
      Complex.exp (-(((x ^ 2 + p ^ 2) / (2 * R ^ 2 + 1) : ℝ) : ℂ)) := by
  let L : TraceClassEnd CVHilbert →L[ℝ] ℂ :=
    ((traceClassTraceCLM ℂ CVHilbert).comp
      (TauCeti.mulLeftCLM (equivToCLM (parityDisplaced x p)))).restrictScalars ℝ
  have hL : ∀ τ : TraceClassEnd CVHilbert,
      wignerOp τ x p = (Real.pi : ℂ)⁻¹ * L τ := fun τ ↦ by
    rw [wignerOp_def]
    rfl
  have hint := integrable_approxIdDisplace hR
  rw [wignerDual_def, approxIdOp, wignerOp_smul, hL, randomUnitaryChannel_def,
    ← L.integral_comp_comm hint]
  have hw : (fun q : ℝ × ℝ ↦ L (unitaryConjOfEquiv (displaceOp (phaseCoord q.1 q.2))
        (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0)))) =
      fun q : ℝ × ℝ ↦
        Complex.exp (-(((x - q.1) ^ 2 + (p - q.2) ^ 2 : ℝ) : ℂ)) := by
    funext q
    have h1 : (Real.pi : ℂ)⁻¹ * L (unitaryConjOfEquiv (displaceOp (phaseCoord q.1 q.2))
        (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0))) =
        wignerOp (displaceChannel (phaseCoord q.1 q.2)
          (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0)))
          x p := by
      rw [← hL, displaceChannel_def]
    rw [wignerOp_displaceChannel, wignerOp_hermiteZeroState] at h1
    exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) h1
  have hwd : (∫ q : ℝ × ℝ, L (unitaryConjOfEquiv (displaceOp (phaseCoord q.1 q.2))
        (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0)))
        ∂(approxIdMeasure R)) =
      ∫ q : ℝ × ℝ,
        approxIdDensity R q • Complex.exp (-(((x - q.1) ^ 2 + (p - q.2) ^ 2 : ℝ) : ℂ)) := by
    have hm_dens : Measurable (fun q ↦ ENNReal.ofReal (approxIdDensity R q)) := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      unfold approxIdDensity
      fun_prop
    have htop : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        ENNReal.ofReal (approxIdDensity R q) < ⊤ :=
      ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top
    rw [approxIdMeasure, integral_withDensity_eq_integral_toReal_smul hm_dens htop]
    refine integral_congr_ae (ae_of_all volume fun q ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (approxIdDensity_nonneg R q), congrFun hw q]
  let fx : ℝ → ℂ := fun u ↦
    (((2 * Real.pi * R ^ 2)⁻¹ * Real.exp (-(u ^ 2 / (2 * R ^ 2) + (x - u) ^ 2)) : ℝ) : ℂ)
  let gy : ℝ → ℂ := fun v ↦
    ((Real.exp (-(v ^ 2 / (2 * R ^ 2) + (p - v) ^ 2)) : ℝ) : ℂ)
  have hprod : (fun q : ℝ × ℝ ↦
        approxIdDensity R q • Complex.exp (-(((x - q.1) ^ 2 + (p - q.2) ^ 2 : ℝ) : ℂ))) =
      fun q : ℝ × ℝ ↦ fx q.1 * gy q.2 := by
    funext q
    dsimp only [fx, gy]
    rw [Complex.real_smul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    dsimp only [approxIdDensity]
    have hexp :
        -((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2)) + -((x - q.1) ^ 2 + (p - q.2) ^ 2) =
          -(q.1 ^ 2 / (2 * R ^ 2) + (x - q.1) ^ 2) +
            -(q.2 ^ 2 / (2 * R ^ 2) + (p - q.2) ^ 2) := by ring
    rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]
    ring
  rw [hwd, hprod, Measure.volume_eq_prod ℝ ℝ,
    integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) fx gy]
  have hx1 := (gaussian_conv_1d hR x).2
  have hp1 := (gaussian_conv_1d hR p).2
  have hix : ∫ u : ℝ, fx u =
      (((2 * Real.pi * R ^ 2)⁻¹ * (Real.exp (-(x ^ 2 / (2 * R ^ 2 + 1))) *
        Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2)))) : ℝ) : ℂ) := by
    dsimp only [fx]
    have hof : (∫ u : ℝ, (((2 * Real.pi * R ^ 2)⁻¹ *
        Real.exp (-(u ^ 2 / (2 * R ^ 2) + (x - u) ^ 2)) : ℝ) : ℂ)) =
        ((∫ u : ℝ, (2 * Real.pi * R ^ 2)⁻¹ *
          Real.exp (-(u ^ 2 / (2 * R ^ 2) + (x - u) ^ 2)) : ℝ) : ℂ) := integral_ofReal
    rw [hof, integral_const_mul, hx1]
  have hip : ∫ v : ℝ, gy v =
      ((Real.exp (-(p ^ 2 / (2 * R ^ 2 + 1))) *
        Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2))) : ℝ) : ℂ) := by
    dsimp only [gy]
    have hof : (∫ v : ℝ, ((Real.exp (-(v ^ 2 / (2 * R ^ 2) + (p - v) ^ 2)) : ℝ) : ℂ)) =
        ((∫ v : ℝ, Real.exp (-(v ^ 2 / (2 * R ^ 2) + (p - v) ^ 2)) : ℝ) : ℂ) := integral_ofReal
    rw [hof, hp1]
  rw [hix, hip]
  norm_cast
  have hsqrt_sq :
      Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2))) *
          Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2))) =
        2 * Real.pi * R ^ 2 / (2 * R ^ 2 + 1) := by
    rw [Real.mul_self_sqrt (div_pos Real.pi_pos (by positivity)).le]
    field_simp [(by positivity : 2 * R ^ 2 + 1 ≠ 0)]
  rw [show 2 * Real.pi * ((R ^ 2 + 2⁻¹) * ((Real.pi)⁻¹ *
      ((2 * Real.pi * R ^ 2)⁻¹ * (Real.exp (-(x ^ 2 / (2 * R ^ 2 + 1))) *
        Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2)))) *
        (Real.exp (-(p ^ 2 / (2 * R ^ 2 + 1))) *
          Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2))))))) =
      (2 * Real.pi * (R ^ 2 + 2⁻¹) * (Real.pi)⁻¹ * (2 * Real.pi * R ^ 2)⁻¹ *
        (Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2))) *
          Real.sqrt (Real.pi / ((2 * R ^ 2 + 1) / (2 * R ^ 2))))) *
        (Real.exp (-(x ^ 2 / (2 * R ^ 2 + 1))) * Real.exp (-(p ^ 2 / (2 * R ^ 2 + 1)))) by ring,
    hsqrt_sq, ← Real.exp_add]
  have hpre : 2 * Real.pi * (R ^ 2 + 2⁻¹) * (Real.pi)⁻¹ * (2 * Real.pi * R ^ 2)⁻¹ *
      (2 * Real.pi * R ^ 2 / (2 * R ^ 2 + 1)) = 1 := by
    field_simp [Real.pi_ne_zero, hR.ne', (by positivity : 2 * R ^ 2 + 1 ≠ 0)]
  rw [hpre, one_mul]
  congr 1
  ring

private lemma coherent_resolution_integrable (ψ φ : CVHilbert) :
    Integrable (fun q : ℝ × ℝ ↦
        ⟪φ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
          ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), ψ⟫_ℂ)
      (volume : Measure (ℝ × ℝ)) ∧
      (∫ q : ℝ × ℝ,
        ⟪φ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
          ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), ψ⟫_ℂ) =
        (2 * Real.pi : ℂ) * ⟪φ, ψ⟫_ℂ := by
  let v0 : CVHilbert := TauCeti.hermiteFunctionLp ℂ 0
  have hv0_par : parityOp v0 = v0 := by
    dsimp only [v0]
    rw [parityOp_hermiteFunctionLp]
    simp
  have hpt : ∀ (χ : CVHilbert) (q : ℝ × ℝ),
      ⟪χ, displaceOp (phaseCoord q.1 q.2) v0⟫_ℂ =
        (Real.pi : ℂ) * wignerOp (traceClassRankOne v0 χ) (2⁻¹ * q.1) (2⁻¹ * q.2) := by
    intro χ q
    rw [wignerOp_traceClassRankOne_eq_inner, parityDisplaced_eq_displaceOp_two_mul_parityOp,
      hv0_par]
    have h2 : (2 * (2⁻¹ * q.1) = q.1) ∧ (2 * (2⁻¹ * q.2) = q.2) := ⟨by ring, by ring⟩
    rw [h2.1, h2.2, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      one_mul]
  have hprod : (fun q : ℝ × ℝ ↦
        ⟪φ, displaceOp (phaseCoord q.1 q.2) v0⟫_ℂ *
          ⟪displaceOp (phaseCoord q.1 q.2) v0, ψ⟫_ℂ) =
      fun q : ℝ × ℝ ↦
        ((Real.pi : ℂ) ^ 2) *
          (wignerOp (traceClassRankOne v0 φ) (2⁻¹ * q.1) (2⁻¹ * q.2) *
            star (wignerOp (traceClassRankOne v0 ψ) (2⁻¹ * q.1) (2⁻¹ * q.2))) := by
    funext q
    have hc : ⟪displaceOp (phaseCoord q.1 q.2) v0, ψ⟫_ℂ =
        star ⟪ψ, displaceOp (phaseCoord q.1 q.2) v0⟫_ℂ :=
      (inner_conj_symm _ _).symm
    rw [hc, hpt φ q, hpt ψ q, star_mul']
    have hps : star (Real.pi : ℂ) = (Real.pi : ℂ) := by simp
    rw [hps]
    ring
  have hint_base := integrable_wignerOp_rankOne_mul_star v0 φ v0 ψ
  have hint_scaled := integrable_comp_prod_mul hint_base (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    (by norm_num : (2⁻¹ : ℝ) ≠ 0)
  rw [hprod]
  refine ⟨hint_scaled.const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_comp_prod_mul hint_base (by norm_num : (2⁻¹ : ℝ) ≠ 0) (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
  have hm := moyal_rankOne v0 φ v0 ψ
  have hv0_norm : ⟪v0, v0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, TauCeti.norm_hermiteFunctionLp_zero]
    simp
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hm_int : ∫ u : ℝ × ℝ, wignerOp (traceClassRankOne v0 φ) u.1 u.2 *
      star (wignerOp (traceClassRankOne v0 ψ) u.1 u.2) =
      (2 * Real.pi : ℂ)⁻¹ * ⟪φ, ψ⟫_ℂ := by
    rw [hv0_norm, one_mul] at hm
    exact (eq_inv_mul_iff_mul_eq₀ h2pi_ne).mpr hm
  rw [hm_int, show |(2⁻¹ : ℝ)|⁻¹ * |(2⁻¹ : ℝ)|⁻¹ = (4 : ℝ) by norm_num, Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

private lemma mulLeftCLM_rankOne_moyal (A : CVHilbert →L[ℂ] CVHilbert) (ψ φ : CVHilbert) :
    TauCeti.mulLeftCLM A (traceClassRankOne ψ φ) = traceClassRankOne (A ψ) φ := by
  apply OperatorGauge.Carrier.ext
  rw [TauCeti.toContinuousLinearMap_mulLeftCLM, TauCeti.toContinuousLinearMap_traceClassRankOne,
    TauCeti.toContinuousLinearMap_traceClassRankOne]
  ext x
  simp [InnerProductSpace.rankOne_apply]

private lemma trace_approxIdOp_rankOne {R : ℝ} (hR : 0 < R) (ψ φ : CVHilbert) :
    traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (traceClassRankOne ψ φ)) =
      ((R ^ 2 + 2⁻¹) / R ^ 2 : ℝ) • ((2 * Real.pi : ℂ)⁻¹ *
        ∫ q : ℝ × ℝ, Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)) *
          (⟪φ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
            ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), ψ⟫_ℂ)) := by
  let Lc : TraceClassEnd CVHilbert →L[ℂ] ℂ :=
    (traceClassTraceCLM ℂ CVHilbert).comp
      (TauCeti.mulLeftCLM (traceClassRankOne ψ φ).toContinuousLinearMap)
  let L : TraceClassEnd CVHilbert →L[ℝ] ℂ := Lc.restrictScalars ℝ
  have hcomm : ∀ τ : TraceClassEnd CVHilbert,
      traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM τ.toContinuousLinearMap (traceClassRankOne ψ φ)) =
        Lc τ := fun τ ↦ by
    change traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM τ.toContinuousLinearMap (traceClassRankOne ψ φ)) =
      traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (traceClassRankOne ψ φ).toContinuousLinearMap τ)
    rw [mulLeftCLM_rankOne_moyal, TauCeti.traceClassTraceCLM_traceClassRankOne]
    obtain ⟨y, u, _, hhas⟩ := exists_hasSum_traceClassRankOne τ
    have hL_sum : HasSum (fun n ↦ Lc (traceClassRankOne (y n) (u n))) (Lc τ) := Lc.hasSum hhas
    let toCLM : TraceClassEnd CVHilbert →L[ℂ] (CVHilbert →L[ℂ] CVHilbert) :=
      LinearMap.mkContinuous
        { toFun := fun σ ↦ σ.toContinuousLinearMap
          map_add' := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add
          map_smul' := fun c σ ↦
            TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul c σ }
        1 (fun σ ↦ by
          change ‖σ.toContinuousLinearMap‖ ≤ 1 * ‖σ‖
          rw [one_mul]
          exact TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le σ)
    let ev : TraceClassEnd CVHilbert →L[ℂ] ℂ :=
      ((innerSL ℂ φ).comp (ContinuousLinearMap.apply ℂ CVHilbert ψ)).comp toCLM
    have hev_apply : ∀ σ : TraceClassEnd CVHilbert, ev σ = ⟪φ, σ.toContinuousLinearMap ψ⟫_ℂ :=
      fun _ ↦ rfl
    have hR_sum : HasSum (fun n ↦ ev (traceClassRankOne (y n) (u n))) (ev τ) := ev.hasSum hhas
    have hterm : ∀ n, Lc (traceClassRankOne (y n) (u n)) =
        ev (traceClassRankOne (y n) (u n)) := fun n ↦ by
      change traceClassTraceCLM ℂ CVHilbert
          (TauCeti.mulLeftCLM (traceClassRankOne ψ φ).toContinuousLinearMap
            (traceClassRankOne (y n) (u n))) = _
      rw [mulLeftCLM_rankOne_moyal, TauCeti.traceClassTraceCLM_traceClassRankOne, hev_apply,
        TauCeti.toContinuousLinearMap_traceClassRankOne,
        TauCeti.toContinuousLinearMap_traceClassRankOne,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
        inner_smul_right, mul_comm]
    simp_rw [hterm] at hL_sum
    exact hR_sum.unique hL_sum
  have hLc_smul : Lc (approxIdOp R) =
      ((R ^ 2 + 2⁻¹ : ℝ) : ℂ) * Lc (randomUnitaryChannel (approxIdMeasure R)
        (fun q ↦ displaceOp (phaseCoord q.1 q.2))
        (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0))) := by
    rw [approxIdOp, map_smul, smul_eq_mul]
  rw [hcomm, hLc_smul]
  change ((R ^ 2 + 2⁻¹ : ℝ) : ℂ) *
      L (randomUnitaryChannel (approxIdMeasure R) (fun q ↦ displaceOp (phaseCoord q.1 q.2))
        (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0))) = _
  rw [randomUnitaryChannel_def, ← L.integral_comp_comm (integrable_approxIdDisplace hR)]
  have hL_pt : ∀ q : ℝ × ℝ,
      L (unitaryConjOfEquiv (displaceOp (phaseCoord q.1 q.2))
        (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 0))) =
        ⟪φ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
          ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), ψ⟫_ℂ := fun q ↦ by
    change Lc _ = _
    rw [← hcomm, unitaryConjOfEquiv_traceClassRankOne, mulLeftCLM_rankOne_moyal,
      TauCeti.traceClassTraceCLM_traceClassRankOne,
      TauCeti.toContinuousLinearMap_traceClassRankOne,
      InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]
  have hm_dens : Measurable (fun q ↦ ENNReal.ofReal (approxIdDensity R q)) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    unfold approxIdDensity
    fun_prop
  have htop : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal (approxIdDensity R q) < ⊤ :=
    ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top
  rw [approxIdMeasure, integral_withDensity_eq_integral_toReal_smul hm_dens htop]
  have hint_eq : (∫ q : ℝ × ℝ, (ENNReal.ofReal (approxIdDensity R q)).toReal •
        L (unitaryConjOfEquiv (displaceOp (phaseCoord q.1 q.2))
          (traceClassRankOne (TauCeti.hermiteFunctionLp ℂ 0)
            (TauCeti.hermiteFunctionLp ℂ 0)))) =
      ((2 * Real.pi * R ^ 2)⁻¹ : ℂ) *
        ∫ q : ℝ × ℝ, Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)) *
          (⟪φ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
            ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), ψ⟫_ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun q ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (approxIdDensity_nonneg R q), hL_pt, Complex.real_smul]
    dsimp only [approxIdDensity]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_mul, mul_assoc]
    push_cast
    ring
  rw [hint_eq, Complex.real_smul]
  push_cast
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hR_ne, hpi_ne]

private lemma norm_approxIdOp_toContinuousLinearMap_le {R : ℝ} (hR : 2 ≤ R) :
    ‖(approxIdOp R).toContinuousLinearMap‖ ≤ 2 := by
  have hR_pos : 0 < R := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun ψ ↦ ?_
  let Tψ : CVHilbert := (approxIdOp R).toContinuousLinearMap ψ
  have htr : traceClassTraceCLM ℂ CVHilbert
      (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (traceClassRankOne ψ Tψ)) =
      (‖Tψ‖ ^ 2 : ℂ) := by
    rw [mulLeftCLM_rankOne_moyal, TauCeti.traceClassTraceCLM_traceClassRankOne]
    change ⟪Tψ, Tψ⟫_ℂ = (‖Tψ‖ ^ 2 : ℂ)
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have hval := trace_approxIdOp_rankOne hR_pos ψ Tψ
  rw [htr] at hval
  have hnorm_sq : ‖Tψ‖ ^ 2 ≤ ((R ^ 2 + 2⁻¹) / R ^ 2) * (2 * Real.pi)⁻¹ *
      ∫ q : ℝ × ℝ, 2⁻¹ *
        (‖⟪Tψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2 +
         ‖⟪ψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2) := by
    have hnorm_eq : ‖Tψ‖ ^ 2 =
        ((R ^ 2 + 2⁻¹) / R ^ 2) * (2 * Real.pi)⁻¹ *
          ‖∫ q : ℝ × ℝ, Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)) *
            (⟪Tψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
              ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), ψ⟫_ℂ)‖ := by
      have h0 := congrArg norm hval
      simpa only [Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Tψ),
        Complex.real_smul, norm_mul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 2 + 2⁻¹) / R ^ 2),
        norm_inv, Complex.norm_mul, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le,
        mul_assoc] using h0
    rw [hnorm_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
    · exact ae_of_all volume fun _ ↦ norm_nonneg _
    · have h1 := (coherent_resolution_integrable Tψ Tψ).1.norm
      have h2 := (coherent_resolution_integrable ψ ψ).1.norm
      refine ((h1.add h2).const_mul 2⁻¹).congr (ae_of_all volume fun q ↦ ?_)
      have hself : ∀ χ : CVHilbert,
          ‖⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
              ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), χ⟫_ℂ‖ =
            ‖⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2 := by
        intro χ
        rw [norm_mul, ← inner_conj_symm χ, Complex.norm_conj, ← sq]
      simp only [hself, Pi.add_apply]
    · filter_upwards with q
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)).re ≤ 0 := by
        simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
        positivity
      have hexp1 : Real.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)).re ≤ 1 :=
        Real.exp_le_one_iff.mpr hre
      rw [norm_mul,
        ← inner_conj_symm (displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)) ψ,
        Complex.norm_conj]
      have hab : ‖⟪Tψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ *
          ‖⟪ψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ≤
          2⁻¹ * (‖⟪Tψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2 +
            ‖⟪ψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2) := by
        nlinarith [sq_nonneg
          (‖⟪Tψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ -
           ‖⟪ψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖)]
      calc
        Real.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)).re *
            (‖⟪Tψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ *
              ‖⟪ψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖)
            ≤ 1 * (2⁻¹ * (‖⟪Tψ, displaceOp (phaseCoord q.1 q.2)
                (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2 +
              ‖⟪ψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2)) :=
            mul_le_mul hexp1 hab (by positivity) zero_le_one
        _ = 2⁻¹ * _ := one_mul _
  have hint_self : ∀ χ : CVHilbert,
      (∫ q : ℝ × ℝ, ‖⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2) =
        2 * Real.pi * ‖χ‖ ^ 2 := fun χ ↦ by
    have hcr := (coherent_resolution_integrable χ χ).2
    have hre := congrArg Complex.re hcr
    have hpt : (fun q : ℝ × ℝ ↦
        ⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
          ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), χ⟫_ℂ) =
        fun q : ℝ × ℝ ↦
          ((‖⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2 : ℝ) :
            ℂ) := by
      funext q
      have hconj : ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), χ⟫_ℂ =
          star ⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ :=
        (inner_conj_symm _ _).symm
      rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hof : (∫ q : ℝ × ℝ,
        ((‖⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ q : ℝ × ℝ,
          ‖⟪χ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hpt, hof] at hre
    have hre_rhs : (2 * (Real.pi : ℂ) * ⟪χ, χ⟫_ℂ).re = 2 * Real.pi * ‖χ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq, Complex.mul_re]
    rw [Complex.ofReal_re, hre_rhs] at hre
    exact hre
  have h1 : Integrable (fun q : ℝ × ℝ ↦
      ‖⟪Tψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
    refine (coherent_resolution_integrable Tψ Tψ).1.norm.congr (ae_of_all volume fun q ↦ ?_)
    dsimp only
    rw [norm_mul, ← inner_conj_symm Tψ, Complex.norm_conj, ← sq]
  have h2 : Integrable (fun q : ℝ × ℝ ↦
      ‖⟪ψ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
    refine (coherent_resolution_integrable ψ ψ).1.norm.congr (ae_of_all volume fun q ↦ ?_)
    dsimp only
    rw [norm_mul, ← inner_conj_symm ψ, Complex.norm_conj, ← sq]
  rw [integral_const_mul, integral_add h1 h2, hint_self Tψ, hint_self ψ] at hnorm_sq
  have hsimp : ((R ^ 2 + 2⁻¹) / R ^ 2) * (2 * Real.pi)⁻¹ *
      (2⁻¹ * (2 * Real.pi * ‖Tψ‖ ^ 2 + 2 * Real.pi * ‖ψ‖ ^ 2)) =
      (2⁻¹ * ((R ^ 2 + 2⁻¹) / R ^ 2)) * (‖Tψ‖ ^ 2 + ‖ψ‖ ^ 2) := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp] at hnorm_sq
  have hcoeff : (R ^ 2 + 2⁻¹) / R ^ 2 ≤ 9 / 8 := by
    have hR4 : 4 ≤ R ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsq_bound : ‖Tψ‖ ^ 2 ≤ 4 * ‖ψ‖ ^ 2 := by
    have h9 : ‖Tψ‖ ^ 2 ≤ (9 / 16 : ℝ) * (‖Tψ‖ ^ 2 + ‖ψ‖ ^ 2) :=
      hnorm_sq.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    linarith [sq_nonneg ‖Tψ‖, sq_nonneg ‖ψ‖]
  have hle : ‖Tψ‖ ^ 2 ≤ (2 * ‖ψ‖) ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg Tψ) (by positivity)).mp hle

private lemma tendsto_trace_approxIdOp_rankOne (ψ φ : CVHilbert) :
    Tendsto (fun R : ℝ ↦ traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (traceClassRankOne ψ φ)))
      atTop (𝓝 (traceClassTraceCLM ℂ CVHilbert (traceClassRankOne ψ φ))) := by
  rw [TauCeti.traceClassTraceCLM_traceClassRankOne]
  let g : ℝ × ℝ → ℂ := fun q ↦
    ⟪φ, displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ *
      ⟪displaceOp (phaseCoord q.1 q.2) (TauCeti.hermiteFunctionLp ℂ 0), ψ⟫_ℂ
  obtain ⟨hg_int, hg_eq⟩ := coherent_resolution_integrable ψ φ
  have hmeas : ∀ R : ℝ, AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)) * g q) volume := fun R ↦ by
    refine Continuous.aestronglyMeasurable ?_ |>.mul hg_int.aestronglyMeasurable
    fun_prop
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ q : ℝ × ℝ ∂volume,
      ‖Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)) * g q‖ ≤ ‖g q‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
    filter_upwards with q
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)).re ≤ 0 := by
      simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
      positivity
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
  have hlim : ∀ᵐ q : ℝ × ℝ ∂volume, Tendsto (fun R : ℝ ↦
      Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ)) * g q) atTop (𝓝 (g q)) := by
    filter_upwards with q
    have hpow : Tendsto (fun R : ℝ ↦ -((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2))) atTop (𝓝 0) := by
      have h2R : Tendsto (fun R : ℝ ↦ 2 * R ^ 2) atTop atTop :=
        tendsto_const_nhds.pos_mul_atTop zero_lt_two
          (tendsto_pow_atTop (by decide : 2 ≠ 0))
      simpa using ((tendsto_const_nhds (x := q.1 ^ 2 + q.2 ^ 2)).div_atTop h2R).neg
    have hexp : Tendsto (fun R : ℝ ↦
        Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2) : ℝ) : ℂ))) atTop (𝓝 1) := by
      convert (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp
        hpow using 1
      · ext R
        simp
      · simp
    simpa only [one_mul] using hexp.mul_const (g q)
  have hint_t := tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖g q‖)
    (Eventually.of_forall hmeas) hbound hg_int.norm hlim
  have hratio : Tendsto (fun R : ℝ ↦ ((R ^ 2 + 2⁻¹) / R ^ 2 : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ R : ℝ in atTop, ((R ^ 2 + 2⁻¹) / R ^ 2 : ℝ) = 1 + 2⁻¹ * (R ^ 2)⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR0 : R ≠ 0 := by linarith
      field_simp [hR0]
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have h2R : Tendsto (fun R : ℝ ↦ 2⁻¹ * (R ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul
        (2⁻¹ : ℝ)
    simpa using tendsto_const_nhds.add h2R
  have hcomb := hratio.smul ((hint_t.const_mul (2 * Real.pi : ℂ)⁻¹))
  have hlim_val : (1 : ℝ) • ((2 * Real.pi : ℂ)⁻¹ * ∫ q : ℝ × ℝ, g q) = ⟪φ, ψ⟫_ℂ := by
    rw [one_smul, hg_eq, ← mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
      one_mul]
  rw [hlim_val] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (trace_approxIdOp_rankOne (by linarith) ψ φ).symm

private lemma tendsto_trace_approxIdOp (ρ : TraceClassEnd CVHilbert) :
    Tendsto (fun R : ℝ ↦ traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap ρ))
      atTop (𝓝 (traceClassTraceCLM ℂ CVHilbert ρ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, u, _, hhas⟩ := exists_hasSum_traceClassRankOne ρ
  have hρ_lim := hhas.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hρ_lim
  obtain ⟨N, hN⟩ := hρ_lim (ε / 6) (by linarith)
  let σ : TraceClassEnd CVHilbert := ∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)
  have hσ_dist : ‖σ - ρ‖ < ε / 6 := by
    simpa [dist_eq_norm, σ] using hN N le_rfl
  have hσ_tend : Tendsto (fun R : ℝ ↦ traceClassTraceCLM ℂ CVHilbert
      (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap σ))
      atTop (𝓝 (traceClassTraceCLM ℂ CVHilbert σ)) := by
    have hsum : ∀ s : Finset ℕ, Tendsto (fun R : ℝ ↦ traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap
          (∑ n ∈ s, traceClassRankOne (y n) (u n))))
        atTop (𝓝 (traceClassTraceCLM ℂ CVHilbert
          (∑ n ∈ s, traceClassRankOne (y n) (u n)))) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk, map_add]
        exact (tendsto_trace_approxIdOp_rankOne (y k) (u k)).add ih
    exact hsum (Finset.range N)
  rw [Metric.tendsto_atTop] at hσ_tend
  obtain ⟨R₀, hR₀⟩ := hσ_tend (ε / 2) (by linarith)
  refine ⟨max R₀ 2, fun R hR ↦ ?_⟩
  have hR_ge2 : 2 ≤ R := (le_max_right R₀ 2).trans hR
  have hR_geR0 : R₀ ≤ R := (le_max_left R₀ 2).trans hR
  have h1 : ‖traceClassTraceCLM ℂ CVHilbert
      (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (ρ - σ))‖ ≤ 2 * ‖σ - ρ‖ := by
    calc
      ‖traceClassTraceCLM ℂ CVHilbert
          (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (ρ - σ))‖
          ≤ ‖traceClassTraceCLM ℂ CVHilbert‖ *
              ‖TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (ρ - σ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap‖ * ‖ρ - σ‖) := by
            gcongr
            · exact TauCeti.norm_traceClassTraceCLM_le
            · exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(approxIdOp R).toContinuousLinearMap‖ * ‖ρ - σ‖ := by
            rw [one_mul]
            gcongr
            exact TauCeti.norm_mulLeftCLM_le _
      _ ≤ 2 * ‖σ - ρ‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right (norm_approxIdOp_toContinuousLinearMap_le hR_ge2)
              (norm_nonneg _)
  have h2 : ‖traceClassTraceCLM ℂ CVHilbert (σ - ρ)‖ ≤ ‖σ - ρ‖ := by
    simpa using (ContinuousLinearMap.le_opNorm (traceClassTraceCLM ℂ CVHilbert) (σ - ρ)).trans
      (mul_le_of_le_one_left (norm_nonneg _) TauCeti.norm_traceClassTraceCLM_le)
  have h3 : ‖traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap σ) -
      traceClassTraceCLM ℂ CVHilbert σ‖ < ε / 2 := by
    simpa [dist_eq_norm] using hR₀ R hR_geR0
  have hsplit : traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap ρ) -
      traceClassTraceCLM ℂ CVHilbert ρ =
      traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (ρ - σ)) +
      (traceClassTraceCLM ℂ CVHilbert
        (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap σ) -
        traceClassTraceCLM ℂ CVHilbert σ) +
      traceClassTraceCLM ℂ CVHilbert (σ - ρ) := by
    simp only [map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  let t1 : ℂ := traceClassTraceCLM ℂ CVHilbert
    (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap (ρ - σ))
  let t2 : ℂ := traceClassTraceCLM ℂ CVHilbert
    (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap σ) -
    traceClassTraceCLM ℂ CVHilbert σ
  let t3 : ℂ := traceClassTraceCLM ℂ CVHilbert (σ - ρ)
  have htri : ‖t1 + t2 + t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ :=
    (norm_add_le (t1 + t2) t3).trans (add_le_add_left (norm_add_le t1 t2) ‖t3‖)
  calc
    ‖t1 + t2 + t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := htri
    _ < 2 * (ε / 6) + ε / 2 + ε / 6 := by linarith
    _ = ε := by ring

/-- General phase-space Wigner normalization (`main.tex:115`): for any trace-class operator
`ρ : TraceClassEnd CVHilbert` whose Wigner function is Lebesgue integrable over `ℝ × ℝ`,
`∫_{ℝ²} W_ρ(x, p) dx dp = Tr(ρ)`. -/
theorem integral_wignerOp_eq_trace (ρ : TraceClassEnd CVHilbert)
    (hρ : Integrable (fun q : ℝ × ℝ ↦ wignerOp ρ q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    ∫ q : ℝ × ℝ, wignerOp ρ q.1 q.2 = traceClassTraceCLM ℂ CVHilbert ρ := by
  have hmeas : ∀ R : ℝ, AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2 + 1) : ℝ) : ℂ)) * wignerOp ρ q.1 q.2)
      (volume : Measure (ℝ × ℝ)) := fun R ↦ by
    refine Continuous.aestronglyMeasurable ?_ |>.mul hρ.aestronglyMeasurable
    fun_prop
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)),
      ‖Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2 + 1) : ℝ) : ℂ)) * wignerOp ρ q.1 q.2‖ ≤
        ‖wignerOp ρ q.1 q.2‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
    filter_upwards with q
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2 + 1) : ℝ) : ℂ)).re ≤ 0 := by
      simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
      positivity
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
  have hlim : ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), Tendsto (fun R : ℝ ↦
      Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2 + 1) : ℝ) : ℂ)) * wignerOp ρ q.1 q.2)
      atTop (𝓝 (wignerOp ρ q.1 q.2)) := by
    filter_upwards with q
    have hpow : Tendsto (fun R : ℝ ↦ -((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2 + 1))) atTop (𝓝 0) := by
      have h2R : Tendsto (fun R : ℝ ↦ 2 * R ^ 2 + 1) atTop atTop :=
        (tendsto_const_nhds.pos_mul_atTop zero_lt_two
          (tendsto_pow_atTop (by decide : 2 ≠ 0))).atTop_add tendsto_const_nhds
      simpa using ((tendsto_const_nhds (x := q.1 ^ 2 + q.2 ^ 2)).div_atTop h2R).neg
    have hexp : Tendsto (fun R : ℝ ↦
        Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2 + 1) : ℝ) : ℂ))) atTop (𝓝 1) := by
      convert (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp
        hpow using 1
      · ext R
        simp
      · simp
    simpa only [one_mul] using hexp.mul_const (wignerOp ρ q.1 q.2)
  have hint_t := tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ × ℝ ↦ ‖wignerOp ρ q.1 q.2‖)
    (Eventually.of_forall hmeas) hbound hρ.norm hlim
  have heq : ∀ᶠ R : ℝ in atTop,
      (∫ q : ℝ × ℝ,
          Complex.exp (-(((q.1 ^ 2 + q.2 ^ 2) / (2 * R ^ 2 + 1) : ℝ) : ℂ)) *
            wignerOp ρ q.1 q.2) =
        traceClassTraceCLM ℂ CVHilbert
          (TauCeti.mulLeftCLM (approxIdOp R).toContinuousLinearMap ρ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hm := (moyal_trace (approxIdOp R) ρ).2
    rw [← hm]
    refine integral_congr_ae (ae_of_all volume fun q ↦ ?_)
    dsimp only
    rw [wignerDual_approxIdOp (by linarith) q.1 q.2]
  exact tendsto_nhds_unique (hint_t.congr' heq) (tendsto_trace_approxIdOp ρ)

/-- Wigner normalization for integrable density states (`main.tex:115`):
`∫_{ℝ²} W_ρ(x, p) dx dp = 1`. -/
theorem integral_wignerOp_eq_one_of_isDensityState {ρ : TraceClassEnd CVHilbert}
    (hρ : IsDensityState ρ)
    (hint : Integrable (fun q : ℝ × ℝ ↦ wignerOp ρ q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    ∫ q : ℝ × ℝ, wignerOp ρ q.1 q.2 = 1 :=
  (integral_wignerOp_eq_trace ρ hint).trans (TauCeti.isDensityState_iff.mp hρ).2

end Papers.arxiv_2307_02059
