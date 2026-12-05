module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12909.Basic

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Chernoff Estimate `estimate_1` and Repaired `lemma_1` Kernels

Formalizes Lemma `\ref{estimate_1}` and the repaired hyperbolic-ratio $L^1(0, t)$ kernel bounds
`\ref{lemma_1}` (i)--(v) across all $0 < \alpha < 1$ from Sana and Mandal (`arXiv:2301.12909v1`),
proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2301_12909

/-! ### 1. Fractional Constants and `estimate_1` (`Proof_DNWR.tex:247-254`) -/

/-- Fractional Chernoff rate constant `Λ(α) = (1 - α) * α ^ (α / (1 - α))`
(`Proof_DNWR.tex:253`). -/
@[expose] noncomputable def fracLambda (α : ℝ) : ℝ :=
  (1 - α) * α ^ (α / (1 - α))

theorem fracLambda_def (α : ℝ) :
    fracLambda α = (1 - α) * α ^ (α / (1 - α)) := rfl

theorem fracLambda_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < fracLambda α :=
  mul_pos (sub_pos.mpr hα₁) (Real.rpow_pos_of_pos hα₀ _)

/-- Auxiliary fractional tail factor `L(t) = t ^ α * Γ(2 - α) / Λ(α) ^ (1 - α)`
(`Proof_DNWR.tex:297`). -/
@[expose] noncomputable def fracLT (α t : ℝ) : ℝ :=
  t ^ α * Real.Gamma (2 - α) / (fracLambda α) ^ (1 - α)

theorem fracLT_def (α t : ℝ) :
    fracLT α t = t ^ α * Real.Gamma (2 - α) / (fracLambda α) ^ (1 - α) := rfl

theorem fracLT_nonneg {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 ≤ t) :
    0 ≤ fracLT α t := by
  rw [fracLT_def]
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos (by linarith)).le)
    (Real.rpow_nonneg (fracLambda_pos hα₀ hα₁).le _)

/-- Signed geometric stretched-exponential kernel estimate generalizing Lemma `estimate_1` to
arbitrary `|σ| ≤ 1` (including `σ = -1`, inverting `exp (-l₁ s^α) / (1 + exp (-l₂ s^α))`). -/
theorem estimate_1_signed {α l₁ l₂ σ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (ht : 0 < t) :
    (∀ s : ℝ, 0 < s →
      realLaplace (stretchedExpGeomKernel α l₁ l₂ σ) s =
        Real.exp (-l₁ * s ^ α) / (1 - σ * Real.exp (-l₂ * s ^ α))) ∧
    (∀ s : ℂ, 0 < s.re →
      complexLaplace (fun τ ↦ (stretchedExpGeomKernel α l₁ l₂ σ τ : ℂ)) s =
        Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
          (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ)))) ∧
    (∀ a : ℝ, 0 < a → ∀ τ : ℝ,
      verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (τ : ℂ)) *
        (Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
          (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))))) =
        (stretchedExpGeomKernel α l₁ l₂ σ τ : ℂ)) ∧
    ∫ τ in Ioc 0 t, |stretchedExpGeomKernel α l₁ l₂ σ τ| ≤
      (1 + fracLT α t / l₂) *
        Real.exp (-fracLambda α * (l₁ / t ^ α) ^ (1 / (1 - α))) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun a ha τ ↦
    verticalLineIntegral_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ ha, ?_⟩
  · simpa only [realLaplace_def, neg_mul] using
      laplace_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ hs
  · change PaleyWiener.oneSidedLaplace _ _ = _
    simpa only [PaleyWiener.oneSidedLaplace_def, neg_mul] using
      cexp_laplace_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ hs
  · have hbd := integral_abs_stretchedExpGeomKernel_le hα₀ hα₁ hl₁ hl₂ hσ ht
    have hrew : t ^ α * Real.Gamma (2 - α) /
        (l₂ * ((1 - α) * α ^ (α / (1 - α))) ^ (1 - α)) = fracLT α t / l₂ := by
      rw [fracLT_def, fracLambda_def, div_div, mul_comm l₂]
    rwa [hrew, ← fracLambda_def] at hbd

/-- **Lemma `estimate_1`** (`Proof_DNWR.tex:247-254`): Laplace transform, Bromwich inversion, and
$L^1(0, t)$ bound for the inverse Laplace kernel of `exp (-l₁ s^α) / (1 - exp (-l₂ s^α))`. -/
theorem estimate_1 {α l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (ht : 0 < t) :
    (∀ s : ℝ, 0 < s →
      realLaplace (stretchedExpGeomKernel α l₁ l₂ 1) s =
        Real.exp (-l₁ * s ^ α) / (1 - Real.exp (-l₂ * s ^ α))) ∧
    (∀ s : ℂ, 0 < s.re →
      complexLaplace (fun τ ↦ (stretchedExpGeomKernel α l₁ l₂ 1 τ : ℂ)) s =
        Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
          (1 - Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ)))) ∧
    (∀ a : ℝ, 0 < a → ∀ τ : ℝ,
      verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (τ : ℂ)) *
        (Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
          (1 - Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))))) =
        (stretchedExpGeomKernel α l₁ l₂ 1 τ : ℂ)) ∧
    ∫ τ in Ioc 0 t, |stretchedExpGeomKernel α l₁ l₂ 1 τ| ≤
      (1 + fracLT α t / l₂) *
        Real.exp (-fracLambda α * (l₁ / t ^ α) ^ (1 / (1 - α))) := by
  have hs := estimate_1_signed hα₀ hα₁ hl₁ hl₂ (σ := 1) (by norm_num) ht
  refine ⟨fun s h ↦ by simpa only [one_mul] using hs.1 s h,
    fun s h ↦ by simpa only [Complex.ofReal_one, one_mul] using hs.2.1 s h,
    fun a ha τ ↦ by simpa only [Complex.ofReal_one, one_mul] using hs.2.2.1 a ha τ, hs.2.2.2⟩

/-! ### 2. Multi-Fold Causal Convolution Helper and Repaired `lemma_1` (i)--(v) -/

/-- Predicate packaging a continuous causal function `K` (`K τ = 0` for `τ ≤ 0`) whose real
Laplace transform `realLaplace K s` exists as a Lebesgue integral on `(0, ∞)` and equals `F s`
for all `s > 0`. -/
structure IsCausalLaplaceKernel (K F : ℝ → ℝ) : Prop where
  /-- Continuity of `K` on `ℝ`. -/
  cont : Continuous K
  /-- Causality: `K τ = 0` for `τ ≤ 0`. -/
  zero_of_nonpos : ∀ τ ≤ 0, K τ = 0
  /-- Exponential-weight integrability of `K` on `(0, ∞)` for every `s > 0`. -/
  laplace_int : ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K τ) (Ioi 0) volume
  /-- Exact real Laplace transform value `realLaplace K s = F s` for `s > 0`. -/
  laplace_eq : ∀ s > 0, realLaplace K s = F s

lemma IsCausalLaplaceKernel.integrableOn_Ioc {K F : ℝ → ℝ}
    (h : IsCausalLaplaceKernel K F) (T : ℝ) : IntegrableOn K (Ioc 0 T) volume :=
  h.cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma isCausalLaplaceKernel_zero : IsCausalLaplaceKernel (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨continuous_const, fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp [realLaplace_def]⟩

lemma IsCausalLaplaceKernel.const_mul {K F : ℝ → ℝ} (c : ℝ)
    (h : IsCausalLaplaceKernel K F) :
    IsCausalLaplaceKernel (fun τ ↦ c * K τ) (fun s ↦ c * F s) :=
  ⟨continuous_const.mul h.cont, fun τ hτ ↦ by rw [h.zero_of_nonpos τ hτ, mul_zero],
    fun s hs ↦ IntegrableOn.congr_fun ((h.laplace_int s hs).const_mul c)
      (fun _ _ ↦ by ring) measurableSet_Ioi,
    fun s hs ↦ by
      rw [realLaplace_def, show (fun τ ↦ Real.exp (-s * τ) * (c * K τ)) =
        fun τ ↦ c * (Real.exp (-s * τ) * K τ) from funext fun _ ↦ by ring,
        integral_const_mul, ← realLaplace_def, h.laplace_eq s hs]⟩

lemma IsCausalLaplaceKernel.add {K₁ F₁ K₂ F₂ : ℝ → ℝ}
    (h₁ : IsCausalLaplaceKernel K₁ F₁) (h₂ : IsCausalLaplaceKernel K₂ F₂) :
    IsCausalLaplaceKernel (fun τ ↦ K₁ τ + K₂ τ) (fun s ↦ F₁ s + F₂ s) :=
  ⟨h₁.cont.add h₂.cont,
    fun τ hτ ↦ by rw [h₁.zero_of_nonpos τ hτ, h₂.zero_of_nonpos τ hτ, add_zero],
    fun s hs ↦ IntegrableOn.congr_fun ((h₁.laplace_int s hs).add (h₂.laplace_int s hs))
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi,
    fun s hs ↦ by
      have hi₁ : IntegrableOn (fun τ ↦ Real.exp (-s * τ) * K₁ τ) (Ioi 0) volume :=
        (h₁.laplace_int s hs).congr_fun (fun τ _ ↦ by rw [neg_mul]) measurableSet_Ioi
      have hi₂ : IntegrableOn (fun τ ↦ Real.exp (-s * τ) * K₂ τ) (Ioi 0) volume :=
        (h₂.laplace_int s hs).congr_fun (fun τ _ ↦ by rw [neg_mul]) measurableSet_Ioi
      rw [realLaplace_def, show (fun τ ↦ Real.exp (-s * τ) * (K₁ τ + K₂ τ)) =
        fun τ ↦ Real.exp (-s * τ) * K₁ τ + Real.exp (-s * τ) * K₂ τ from funext fun _ ↦
        mul_add _ _ _, integral_add hi₁ hi₂, ← realLaplace_def, ← realLaplace_def,
        h₁.laplace_eq s hs, h₂.laplace_eq s hs]⟩

lemma IsCausalLaplaceKernel.sub {K₁ F₁ K₂ F₂ : ℝ → ℝ}
    (h₁ : IsCausalLaplaceKernel K₁ F₁) (h₂ : IsCausalLaplaceKernel K₂ F₂) :
    IsCausalLaplaceKernel (fun τ ↦ K₁ τ - K₂ τ) (fun s ↦ F₁ s - F₂ s) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h₁.add (h₂.const_mul (-1))

lemma causalConv_of_nonpos {K w : ℝ → ℝ} (hw : ∀ τ ≤ 0, w τ = 0)
    {t : ℝ} (ht : t ≤ 0) : TauCeti.causalConv K w t = 0 := by
  rw [TauCeti.causalConv_def]
  have hz : ∫ u in (0 : ℝ)..t, K (t - u) • w u = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_ge ht] at hu; rw [hw u hu.2, smul_zero]
  rw [hz, intervalIntegral.integral_zero]

lemma realLaplace_causalConv_of_causal {K w : ℝ → ℝ} {s : ℝ}
    (hK_zero : ∀ τ ≤ 0, K τ = 0)
    (hK_int : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K τ) (Ioi 0) volume)
    (hw_zero : ∀ τ ≤ 0, w τ = 0)
    (hw_int : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * w τ) (Ioi 0) volume) :
    IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * TauCeti.causalConv K w τ) (Ioi 0) volume ∧
      realLaplace (TauCeti.causalConv K w) s = realLaplace K s * realLaplace w s := by
  let f : ℝ → ℝ := fun τ ↦ Real.exp (-(s * τ)) * K τ
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-(s * τ)) * w τ
  have hf_ind : (Ioi (0 : ℝ)).indicator f = f := funext fun τ ↦ by
    by_cases hτ : 0 < τ
    · exact indicator_of_mem hτ f
    · rw [indicator_of_notMem hτ]; dsimp [f]; rw [hK_zero τ (not_lt.mp hτ), mul_zero]
  have hg_ind : (Ioi (0 : ℝ)).indicator g = g := funext fun τ ↦ by
    by_cases hτ : 0 < τ
    · exact indicator_of_mem hτ g
    · rw [indicator_of_notMem hτ]; dsimp [g]; rw [hw_zero τ (not_lt.mp hτ), mul_zero]
  have hf : Integrable f volume := hf_ind ▸ (integrable_indicator_iff measurableSet_Ioi).mpr hK_int
  have hg : Integrable g volume := hg_ind ▸ (integrable_indicator_iff measurableSet_Ioi).mpr hw_int
  have hpos_eq : ∀ τ ∈ Ioi (0 : ℝ),
      posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume τ =
        Real.exp (-(s * τ)) * TauCeti.causalConv K w τ := fun τ hτ ↦ by
    rw [posConvolution, indicator_of_mem hτ, TauCeti.causalConv_comm_real, TauCeti.causalConv_def,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      simp only [ContinuousLinearMap.mul_apply', smul_eq_mul, f, g]
      rw [show Real.exp (-(s * u)) * K u * (Real.exp (-(s * (τ - u))) * w (τ - u)) =
        (Real.exp (-(s * u)) * Real.exp (-(s * (τ - u)))) * (w (τ - u) * K u) by ring,
        ← Real.exp_add, show -(s * u) + -(s * (τ - u)) = -(s * τ) by ring]
  refine ⟨(integrable_posConvolution hK_int hw_int
      (ContinuousLinearMap.mul ℝ ℝ)).integrableOn.congr_fun hpos_eq measurableSet_Ioi, ?_⟩
  have hmul := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg
  have hpe : posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume =
      convolution ((Ioi 0).indicator f) ((Ioi 0).indicator g) (ContinuousLinearMap.mul ℝ ℝ)
        volume :=
    posConvolution_eq_convolution_indicator f g (ContinuousLinearMap.mul ℝ ℝ) volume
  rw [← hf_ind, ← hg_ind, ← hpe] at hmul
  have hpos_ind : posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume =
      (Ioi 0).indicator (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    funext fun τ ↦ by
      by_cases hτ : τ ∈ Ioi (0 : ℝ)
      · exact (indicator_of_mem hτ _).symm
      · rw [indicator_of_notMem hτ, posConvolution, indicator_of_notMem hτ]
  rw [hpos_ind, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi] at hmul
  simp only [ContinuousLinearMap.mul_apply', realLaplace_def] at hmul ⊢
  have hcongr : (∫ τ in Ioi (0 : ℝ),
        posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume τ) =
      ∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * TauCeti.causalConv K w τ :=
    setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
      rw [hpos_eq τ hτ, neg_mul]
  rw [← hcongr, hmul]
  congr 1 <;> exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [f, g, neg_mul]

lemma IsCausalLaplaceKernel.causalConv {K₁ F₁ K₂ F₂ : ℝ → ℝ}
    (h₁ : IsCausalLaplaceKernel K₁ F₁) (h₂ : IsCausalLaplaceKernel K₂ F₂) :
    IsCausalLaplaceKernel (TauCeti.causalConv K₁ K₂) (fun s ↦ F₁ s * F₂ s) :=
  ⟨by
      have hc₁ := h₁.cont; have hc₂ := h₂.cont
      have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (f := fun x u ↦ K₁ (x - u) * K₂ u) (a₀ := 0) (by fun_prop) continuous_id
      rw [show TauCeti.causalConv K₁ K₂ = fun x ↦ ∫ u in (0 : ℝ)..x, K₁ (x - u) * K₂ u from
        funext fun x ↦ by simp only [TauCeti.causalConv_def, smul_eq_mul]]
      exact hcont,
    fun _ hτ ↦ causalConv_of_nonpos h₂.zero_of_nonpos hτ,
    fun s hs ↦ (realLaplace_causalConv_of_causal h₁.zero_of_nonpos (h₁.laplace_int s hs)
      h₂.zero_of_nonpos (h₂.laplace_int s hs)).1,
    fun s hs ↦ by
      rw [(realLaplace_causalConv_of_causal h₁.zero_of_nonpos (h₁.laplace_int s hs)
        h₂.zero_of_nonpos (h₂.laplace_int s hs)).2, h₁.laplace_eq s hs, h₂.laplace_eq s hs]⟩

private lemma isCausalLaplaceKernel_stretchedExpGeom {α a b σ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ha : 0 < a) (hb : 0 < b) (hσ : |σ| ≤ 1) :
    IsCausalLaplaceKernel (stretchedExpGeomKernel α a (2 * b) σ)
      (fun s ↦ Real.exp (-a * s ^ α) / (1 - σ * Real.exp (-2 * b * s ^ α))) :=
  ⟨continuous_stretchedExpGeomKernel hα₀ hα₁ ha (by positivity) hσ,
    fun _ hτ ↦ stretchedExpGeomKernel_of_nonpos hα₀ hα₁ hτ,
    fun _ hs ↦ integrableOn_exp_neg_mul_stretchedExpGeomKernel hα₀ hα₁ ha (by positivity) hσ hs,
    fun s hs ↦ by
      simpa only [realLaplace_def, neg_mul, mul_assoc] using
        laplace_stretchedExpGeomKernel hα₀ hα₁ ha (l₂ := 2 * b) (by positivity) hσ hs⟩

/-- Multi-fold causal convolution of `stretchedExpGeomKernel` factors. -/
@[expose] noncomputable def multiGeomKernel (α : ℝ) :
    ∀ m : ℕ, (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | 1, a, b, σ, τ => stretchedExpGeomKernel α (a 0) (2 * b 0) (σ 0) τ
  | k + 2, a, b, σ, τ =>
      TauCeti.causalConv (stretchedExpGeomKernel α (a 0) (2 * b 0) (σ 0))
        (multiGeomKernel α (k + 1) (Fin.tail a) (Fin.tail b) (Fin.tail σ)) τ

private lemma multiGeomKernel_const_spec {α S : ℝ} {m : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hm : 1 ≤ m) (hS : 0 < S) (b σ : Fin m → ℝ)
    (hb : ∀ k, 0 < b k) (hσ : ∀ k, |σ k| ≤ 1) :
    IsCausalLaplaceKernel (multiGeomKernel α m (fun _ ↦ S / (m : ℝ)) b σ)
      (fun s ↦ Real.exp (-S * s ^ α) /
        ∏ k : Fin m, (1 - σ k * Real.exp (-2 * b k * s ^ α))) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |multiGeomKernel α m (fun _ ↦ S / (m : ℝ)) b σ τ| ≤
        (∏ k : Fin m, (1 + fracLT α t / (2 * b k))) *
          Real.exp (-(m : ℝ) * fracLambda α * (S / ((m : ℝ) * t ^ α)) ^ (1 / (1 - α))) := by
  have hgen : ∀ (k : ℕ) (a b' σ' : Fin (k + 1) → ℝ),
      (∀ i, 0 < a i) → (∀ i, 0 < b' i) → (∀ i, |σ' i| ≤ 1) →
      IsCausalLaplaceKernel (multiGeomKernel α (k + 1) a b' σ')
        (fun s ↦ ∏ i : Fin (k + 1),
          (Real.exp (-a i * s ^ α) / (1 - σ' i * Real.exp (-2 * b' i * s ^ α)))) ∧
      ∀ {t : ℝ}, 0 < t → ∫ τ in Ioc 0 t, |multiGeomKernel α (k + 1) a b' σ' τ| ≤
        ∏ i : Fin (k + 1), ((1 + fracLT α t / (2 * b' i)) *
          Real.exp (-fracLambda α * (a i / t ^ α) ^ (1 / (1 - α)))) := by
    intro k; induction k with
    | zero =>
      intro a b' σ' ha hb' hσ'
      have h0 := isCausalLaplaceKernel_stretchedExpGeom hα₀ hα₁ (ha 0) (hb' 0) (hσ' 0)
      have hb2 : (0 : ℝ) < 2 * b' 0 := by linarith [hb' 0]
      have heq : multiGeomKernel α (0 + 1) a b' σ' =
          stretchedExpGeomKernel α (a 0) (2 * b' 0) (σ' 0) :=
        funext fun _ ↦ rfl
      refine ⟨⟨heq ▸ h0.cont, heq ▸ h0.zero_of_nonpos, heq ▸ h0.laplace_int, fun s hs ↦ ?_⟩,
        fun ht ↦ ?_⟩
      · rw [heq, Fin.prod_univ_one]; exact h0.laplace_eq s hs
      · rw [heq, Fin.prod_univ_one]
        exact (estimate_1_signed hα₀ hα₁ (ha 0) hb2 (hσ' 0) ht).2.2.2
    | succ k ih =>
      intro a b' σ' ha hb' hσ'
      have h0 := isCausalLaplaceKernel_stretchedExpGeom hα₀ hα₁ (ha 0) (hb' 0) (hσ' 0)
      have htl := ih (Fin.tail a) (Fin.tail b') (Fin.tail σ')
        (fun j ↦ ha j.succ) (fun j ↦ hb' j.succ) (fun j ↦ hσ' j.succ)
      have hconv := h0.causalConv htl.1
      refine ⟨⟨hconv.cont, hconv.zero_of_nonpos, hconv.laplace_int, fun s hs ↦ by
        simpa only [multiGeomKernel, Fin.prod_univ_succ, Fin.tail] using hconv.laplace_eq s hs⟩,
        fun {t} ht ↦ ?_⟩
      have hy := simpleLaplaceLemma_i ht.le (h0.integrableOn_Ioc t) (htl.1.integrableOn_Ioc t)
      have hb0 := (estimate_1_signed hα₀ hα₁ (ha 0) (by linarith [hb' 0] : 0 < 2 * b' 0)
        (hσ' 0) ht).2.2.2
      have hnn0 : 0 ≤ (1 + fracLT α t / (2 * b' 0)) *
          Real.exp (-fracLambda α * (a 0 / t ^ α) ^ (1 / (1 - α))) :=
        mul_nonneg (add_nonneg zero_le_one (div_nonneg (fracLT_nonneg hα₀ hα₁ ht.le)
          (by linarith [hb' 0]))) (Real.exp_pos _).le
      simpa only [multiGeomKernel, Fin.prod_univ_succ, Fin.tail] using
        hy.trans (mul_le_mul hb0 (htl.2 ht)
          (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _) hnn0)
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hspec := hgen k (fun _ ↦ S / ((k + 1 : ℕ) : ℝ)) b σ (fun _ ↦ div_pos hS hm_pos) hb hσ
  refine ⟨⟨hspec.1.cont, hspec.1.zero_of_nonpos, hspec.1.laplace_int, fun s hs ↦ ?_⟩,
    fun {t} ht ↦ ?_⟩
  · rw [hspec.1.laplace_eq s hs, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2; field_simp [hm_pos.ne']
  · refine (hspec.2 ht).trans_eq ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_div]
    congr 2; ring

private lemma rcosh_mul_form (a w : ℝ) :
    Real.cosh (a * w) = Real.exp (a * w) * (1 + Real.exp (-2 * a * w)) / 2 := by
  rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]; congr 2; congr 1; ring

private lemma rsinh_mul_form (a w : ℝ) :
    Real.sinh (a * w) = Real.exp (a * w) * (1 - Real.exp (-2 * a * w)) / 2 := by
  rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]; congr 2; congr 1; ring

private lemma prod_rcosh_mul_form {m : ℕ} (b : Fin m → ℝ) (w : ℝ) :
    (∏ k : Fin m, Real.cosh (b k * w)) =
      Real.exp ((∑ k : Fin m, b k) * w) *
        (∏ k : Fin m, (1 + Real.exp (-2 * b k * w))) / (2 : ℝ) ^ m := by
  simp_rw [rcosh_mul_form, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_mul]

private lemma integral_abs_add_le {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Ioc 0 t) volume) (hg : IntegrableOn g (Ioc 0 t) volume) :
    ∫ τ in Ioc 0 t, |f τ + g τ| ≤ (∫ τ in Ioc 0 t, |f τ|) + ∫ τ in Ioc 0 t, |g τ| := by
  rw [← integral_add hf.abs hg.abs]
  exact setIntegral_mono_on (hf.add hg).abs (hf.abs.add hg.abs) measurableSet_Ioc
    fun τ _ ↦ abs_add_le (f τ) (g τ)

private lemma integral_abs_sub_le {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Ioc 0 t) volume) (hg : IntegrableOn g (Ioc 0 t) volume) :
    ∫ τ in Ioc 0 t, |f τ - g τ| ≤ (∫ τ in Ioc 0 t, |f τ|) + ∫ τ in Ioc 0 t, |g τ| := by
  have h1 := integral_abs_add_le hf hg.neg
  have hl : (∫ τ in Ioc 0 t, |f τ + (-g) τ|) = ∫ τ in Ioc 0 t, |f τ - g τ| :=
    setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by
      simp only [Pi.neg_apply, ← sub_eq_add_neg]
  have hr : (∫ τ in Ioc 0 t, |(-g) τ|) = ∫ τ in Ioc 0 t, |g τ| :=
    setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ abs_neg (g τ)
  rw [hl, hr] at h1
  exact h1

private lemma exp_neg_rpow_le_of_le {α c a₁ a₂ t : ℝ} (hα₁ : α < 1) (hc : 0 ≤ c)
    (ht : 0 < t) (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    Real.exp (-c * (a₂ / t ^ α) ^ (1 / (1 - α))) ≤
      Real.exp (-c * (a₁ / t ^ α) ^ (1 / (1 - α))) := by
  have ht_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hrpow := Real.rpow_le_rpow (div_nonneg ha₁ ht_pos.le)
    ((div_le_div_iff_of_pos_right ht_pos).mpr ha) (div_nonneg zero_le_one (sub_pos.mpr hα₁).le)
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma twoFactor_core {α l l₁ l₂ sgn c₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁ : l < l₁) (hl₂ : l < l₂)
    (hsgn : |sgn| ≤ 1) (hc₂ : |c₂| = 2) :
    IsCausalLaplaceKernel
      (fun τ ↦ 2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, sgn] τ +
        c₂ * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, sgn] τ)
      (fun s ↦ 2 * (Real.exp (-(2 * (l₁ - l)) * s ^ α) /
          ((1 + Real.exp (-2 * l₁ * s ^ α)) * (1 - sgn * Real.exp (-2 * l₂ * s ^ α)))) +
        c₂ * (Real.exp (-(2 * (l₂ - l)) * s ^ α) /
          ((1 + Real.exp (-2 * l₁ * s ^ α)) * (1 - sgn * Real.exp (-2 * l₂ * s ^ α))))) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t,
        |2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, sgn] τ +
          c₂ * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, sgn] τ| ≤
        2 * (1 + fracLT α t / (2 * l₁)) * (1 + fracLT α t / (2 * l₂)) *
          (Real.exp (-2 * fracLambda α * ((l₁ - l) / t ^ α) ^ (1 / (1 - α))) +
            Real.exp (-2 * fracLambda α * ((l₂ - l) / t ^ α) ^ (1 / (1 - α)))) := by
  have hb : ∀ k : Fin 2, 0 < (![l₁, l₂] k) := fun k ↦ by fin_cases k <;> assumption
  have hσ : ∀ k : Fin 2, |(![-1, sgn] k : ℝ)| ≤ 1 := fun k ↦ by
    fin_cases k <;> simp [hsgn]
  have hA := multiGeomKernel_const_spec (S := 2 * (l₁ - l)) (m := 2) hα₀ hα₁ (by decide)
    (by linarith) ![l₁, l₂] ![-1, sgn] hb hσ
  have hB := multiGeomKernel_const_spec (S := 2 * (l₂ - l)) (m := 2) hα₀ hα₁ (by decide)
    (by linarith) ![l₁, l₂] ![-1, sgn] hb hσ
  rw [Nat.cast_ofNat, show (fun _ : Fin 2 ↦ 2 * (l₁ - l) / (2 : ℝ)) = fun _ ↦ l₁ - l by
    ext; ring] at hA
  rw [Nat.cast_ofNat, show (fun _ : Fin 2 ↦ 2 * (l₂ - l) / (2 : ℝ)) = fun _ ↦ l₂ - l by
    ext; ring] at hB
  have hcomb := (hA.1.const_mul 2).add (hB.1.const_mul c₂)
  refine ⟨⟨hcomb.cont, hcomb.zero_of_nonpos, hcomb.laplace_int, fun s hs ↦ ?_⟩, fun {t} ht ↦ ?_⟩
  · simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_mul,
      sub_neg_eq_add] using hcomb.laplace_eq s hs
  · have htri := integral_abs_add_le ((hA.1.const_mul 2).integrableOn_Ioc t)
      ((hB.1.const_mul c₂).integrableOn_Ioc t)
    have h1 : ∫ τ in Ioc 0 t,
        |2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, sgn] τ| ≤
        2 * ((1 + fracLT α t / (2 * l₁)) * (1 + fracLT α t / (2 * l₂)) *
          Real.exp (-2 * fracLambda α * ((l₁ - l) / t ^ α) ^ (1 / (1 - α)))) := by
      simp_rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((hA.2 ht).trans_eq ?_) zero_le_two
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2; congr 1; congr 1; field_simp
    have h2 : ∫ τ in Ioc 0 t,
        |c₂ * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, sgn] τ| ≤
        2 * ((1 + fracLT α t / (2 * l₁)) * (1 + fracLT α t / (2 * l₂)) *
          Real.exp (-2 * fracLambda α * ((l₂ - l) / t ^ α) ^ (1 / (1 - α)))) := by
      simp_rw [abs_mul, hc₂, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((hB.2 ht).trans_eq ?_) zero_le_two
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2; congr 1; congr 1; field_simp
    linarith [htri, h1, h2]

/-- Inverse Laplace kernel for `exp (2 l s^α) cosh ((l₁ - l₂) s^α) / (cosh (l₁ s^α) cosh (l₂ s^α))`
(`Proof_DNWR.tex:261-263`). -/
@[expose] noncomputable def lemma_1_iKernel (α l l₁ l₂ τ : ℝ) : ℝ :=
  2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, -1] τ +
    2 * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, -1] τ

theorem lemma_1_iKernel_def (α l l₁ l₂ τ : ℝ) :
    lemma_1_iKernel α l l₁ l₂ τ =
      2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, -1] τ +
        2 * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, -1] τ := rfl

lemma lemma_1_i_core {α l l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁ : l < l₁) (hl₂ : l < l₂) :
    IsCausalLaplaceKernel (lemma_1_iKernel α l l₁ l₂)
      (fun s ↦ Real.exp (2 * l * s ^ α) * Real.cosh ((l₁ - l₂) * s ^ α) /
        (Real.cosh (l₁ * s ^ α) * Real.cosh (l₂ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |lemma_1_iKernel α l l₁ l₂ τ| ≤
        2 * (1 + fracLT α t / (2 * l₁)) * (1 + fracLT α t / (2 * l₂)) *
          (Real.exp (-2 * fracLambda α * ((l₁ - l) / t ^ α) ^ (1 / (1 - α))) +
            Real.exp (-2 * fracLambda α * ((l₂ - l) / t ^ α) ^ (1 / (1 - α)))) := by
  have hc := twoFactor_core hα₀ hα₁ hl₁_pos hl₂_pos hl₁ hl₂ (sgn := -1) (c₂ := 2)
    (by norm_num) (by norm_num)
  refine ⟨⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.laplace_int, fun s hs ↦ ?_⟩, fun ht ↦ hc.2 ht⟩
  rw [show lemma_1_iKernel α l l₁ l₂ = _ from funext (lemma_1_iKernel_def α l l₁ l₂),
    hc.1.laplace_eq s hs]
  set w := s ^ α
  simp only [neg_one_mul, sub_neg_eq_add]
  have hd₁ : 1 + Real.exp (-2 * l₁ * w) ≠ 0 := by positivity
  have hd₂ : 1 + Real.exp (-2 * l₂ * w) ≠ 0 := by positivity
  have he₁ := Real.exp_ne_zero (l₁ * w); have he₂ := Real.exp_ne_zero (l₂ * w)
  have hx₁ : Real.exp (-(2 * (l₁ - l)) * w) * Real.exp (l₁ * w) * Real.exp (l₂ * w) =
      Real.exp (2 * l * w) * Real.exp (-((l₁ - l₂) * w)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hx₂ : Real.exp (-(2 * (l₂ - l)) * w) * Real.exp (l₁ * w) * Real.exp (l₂ * w) =
      Real.exp (2 * l * w) * Real.exp ((l₁ - l₂) * w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h_alg : ∀ (a1 a2 d1 d2 e1 e2 ep ed1 ed2 : ℝ),
      d1 ≠ 0 → d2 ≠ 0 → e1 ≠ 0 → e2 ≠ 0 →
      a1 * e1 * e2 = ep * ed2 → a2 * e1 * e2 = ep * ed1 →
      2 * (a1 / (d1 * d2)) + 2 * (a2 / (d1 * d2)) =
        ep * ((ed1 + ed2) / 2) / ((e1 * d1 / 2) * (e2 * d2 / 2)) := by
    intro a1 a2 d1 d2 e1 e2 ep ed1 ed2 hd1' hd2' he1' he2' h1 h2
    field_simp
    linear_combination h1 + h2
  rw [rcosh_mul_form l₁ w, rcosh_mul_form l₂ w, Real.cosh_eq ((l₁ - l₂) * w)]
  exact h_alg _ _ _ _ _ _ _ _ _ hd₁ hd₂ he₁ he₂ hx₁ hx₂

/-- **Lemma `lemma_1` (i)** (`Proof_DNWR.tex:260-264`), valid for all `0 < α < 1`. -/
theorem lemma_1_i {α l l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hl : 0 < l) (hl₁ : l < l₁) (hl₂ : l < l₂) :
    Continuous (lemma_1_iKernel α l l₁ l₂) ∧
    (∀ τ ≤ 0, lemma_1_iKernel α l l₁ l₂ τ = 0) ∧
    (∀ T, IntegrableOn (lemma_1_iKernel α l l₁ l₂) (Ioc 0 T) volume) ∧
    (∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * lemma_1_iKernel α l l₁ l₂ τ)
      (Ioi 0) volume) ∧
    (∀ s > 0, realLaplace (lemma_1_iKernel α l l₁ l₂) s =
      Real.exp (2 * l * s ^ α) * Real.cosh ((l₁ - l₂) * s ^ α) /
        (Real.cosh (l₁ * s ^ α) * Real.cosh (l₂ * s ^ α))) ∧
    ∫ τ in Ioc 0 t, |lemma_1_iKernel α l l₁ l₂ τ| ≤
      2 * (1 + fracLT α t / (2 * l₁)) * (1 + fracLT α t / (2 * l₂)) *
        (Real.exp (-2 * fracLambda α * ((l₁ - l) / t ^ α) ^ (1 / (1 - α))) +
          Real.exp (-2 * fracLambda α * ((l₂ - l) / t ^ α) ^ (1 / (1 - α)))) := by
  have hc := lemma_1_i_core hα₀ hα₁ (hl.trans hl₁) (hl.trans hl₂) hl₁ hl₂
  exact ⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.integrableOn_Ioc, hc.1.laplace_int,
    hc.1.laplace_eq, hc.2 ht⟩

/-- Inverse Laplace kernel for `exp (2 l s^α) sinh ((l₂ - l₁) s^α) / (cosh (l₁ s^α) sinh (l₂ s^α))`
(hyperbolic-sine companion to `lemma_1_iKernel`). -/
@[expose] noncomputable def lemma_1_i_sinhKernel (α l l₁ l₂ τ : ℝ) : ℝ :=
  2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, 1] τ -
    2 * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, 1] τ

theorem lemma_1_i_sinhKernel_def (α l l₁ l₂ τ : ℝ) :
    lemma_1_i_sinhKernel α l l₁ l₂ τ =
      2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, 1] τ -
        2 * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, 1] τ := rfl

lemma lemma_1_i_sinh_core {α l l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁ : l < l₁) (hl₂ : l < l₂) :
    IsCausalLaplaceKernel (lemma_1_i_sinhKernel α l l₁ l₂)
      (fun s ↦ Real.exp (2 * l * s ^ α) * Real.sinh ((l₂ - l₁) * s ^ α) /
        (Real.cosh (l₁ * s ^ α) * Real.sinh (l₂ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |lemma_1_i_sinhKernel α l l₁ l₂ τ| ≤
        2 * (1 + fracLT α t / (2 * l₁)) * (1 + fracLT α t / (2 * l₂)) *
          (Real.exp (-2 * fracLambda α * ((l₁ - l) / t ^ α) ^ (1 / (1 - α))) +
            Real.exp (-2 * fracLambda α * ((l₂ - l) / t ^ α) ^ (1 / (1 - α)))) := by
  have hc := twoFactor_core hα₀ hα₁ hl₁_pos hl₂_pos hl₁ hl₂ (sgn := 1) (c₂ := -2)
    (by norm_num) (by norm_num)
  have hfun : lemma_1_i_sinhKernel α l l₁ l₂ = fun τ ↦
      2 * multiGeomKernel α 2 (fun _ ↦ l₁ - l) ![l₁, l₂] ![-1, 1] τ +
        (-2) * multiGeomKernel α 2 (fun _ ↦ l₂ - l) ![l₁, l₂] ![-1, 1] τ := by
    ext τ; rw [lemma_1_i_sinhKernel_def]; ring
  rw [hfun]
  refine ⟨⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.laplace_int, fun s hs ↦ ?_⟩, fun ht ↦ hc.2 ht⟩
  rw [hc.1.laplace_eq s hs]; set w := s ^ α
  have hw : 0 < w := Real.rpow_pos_of_pos hs α
  simp only [one_mul]
  have hd₁ : 1 + Real.exp (-2 * l₁ * w) ≠ 0 := by positivity
  have hd₂ : 1 - Real.exp (-2 * l₂ * w) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  have he₁ := Real.exp_ne_zero (l₁ * w); have he₂ := Real.exp_ne_zero (l₂ * w)
  have hx₁ : Real.exp (-(2 * (l₁ - l)) * w) * Real.exp (l₁ * w) * Real.exp (l₂ * w) =
      Real.exp (2 * l * w) * Real.exp ((l₂ - l₁) * w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hx₂ : Real.exp (-(2 * (l₂ - l)) * w) * Real.exp (l₁ * w) * Real.exp (l₂ * w) =
      Real.exp (2 * l * w) * Real.exp (-((l₂ - l₁) * w)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h_alg : ∀ (a1 a2 d1 d2 e1 e2 ep ed1 ed2 : ℝ),
      d1 ≠ 0 → d2 ≠ 0 → e1 ≠ 0 → e2 ≠ 0 →
      a1 * e1 * e2 = ep * ed1 → a2 * e1 * e2 = ep * ed2 →
      2 * (a1 / (d1 * d2)) + (-2) * (a2 / (d1 * d2)) =
        ep * ((ed1 - ed2) / 2) / ((e1 * d1 / 2) * (e2 * d2 / 2)) := by
    intro a1 a2 d1 d2 e1 e2 ep ed1 ed2 hd1' hd2' he1' he2' h1 h2
    field_simp
    linear_combination h1 - h2
  rw [rcosh_mul_form l₁ w, rsinh_mul_form l₂ w, Real.sinh_eq ((l₂ - l₁) * w)]
  exact h_alg _ _ _ _ _ _ _ _ _ hd₁ hd₂ he₁ he₂ hx₁ hx₂

/-- **Hyperbolic-sine companion to `lemma_1` (i)**: inverse Laplace transform and $L^1(0, t)$ bound
for `exp (2 l s^α) sinh ((l₂ - l₁) s^α) / (cosh (l₁ s^α) sinh (l₂ s^α))`. -/
theorem lemma_1_i_sinh {α l l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hl : 0 < l) (hl₁ : l < l₁) (hl₂ : l < l₂) :
    Continuous (lemma_1_i_sinhKernel α l l₁ l₂) ∧
    (∀ τ ≤ 0, lemma_1_i_sinhKernel α l l₁ l₂ τ = 0) ∧
    (∀ T, IntegrableOn (lemma_1_i_sinhKernel α l l₁ l₂) (Ioc 0 T) volume) ∧
    (∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * lemma_1_i_sinhKernel α l l₁ l₂ τ)
      (Ioi 0) volume) ∧
    (∀ s > 0, realLaplace (lemma_1_i_sinhKernel α l l₁ l₂) s =
      Real.exp (2 * l * s ^ α) * Real.sinh ((l₂ - l₁) * s ^ α) /
        (Real.cosh (l₁ * s ^ α) * Real.sinh (l₂ * s ^ α))) ∧
    ∫ τ in Ioc 0 t, |lemma_1_i_sinhKernel α l l₁ l₂ τ| ≤
      2 * (1 + fracLT α t / (2 * l₁)) * (1 + fracLT α t / (2 * l₂)) *
        (Real.exp (-2 * fracLambda α * ((l₁ - l) / t ^ α) ^ (1 / (1 - α))) +
          Real.exp (-2 * fracLambda α * ((l₂ - l) / t ^ α) ^ (1 / (1 - α)))) := by
  have hc := lemma_1_i_sinh_core hα₀ hα₁ (hl.trans hl₁) (hl.trans hl₂) hl₁ hl₂
  exact ⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.integrableOn_Ioc, hc.1.laplace_int,
    hc.1.laplace_eq, hc.2 ht⟩

/-- Inverse Laplace kernel for `exp (2 l s^α) / cosh (l₁ s^α)` (`Proof_DNWR.tex:268`). -/
@[expose] noncomputable def lemma_1_iiKernel (α l l₁ τ : ℝ) : ℝ :=
  2 * stretchedExpGeomKernel α (l₁ - 2 * l) (2 * l₁) (-1) τ

theorem lemma_1_iiKernel_def (α l l₁ τ : ℝ) :
    lemma_1_iiKernel α l l₁ τ =
      2 * stretchedExpGeomKernel α (l₁ - 2 * l) (2 * l₁) (-1) τ := rfl

lemma lemma_1_ii_core {α l l₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁_pos : 0 < l₁) (hl₁ : 2 * l < l₁) :
    IsCausalLaplaceKernel (lemma_1_iiKernel α l l₁)
      (fun s ↦ Real.exp (2 * l * s ^ α) / Real.cosh (l₁ * s ^ α)) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |lemma_1_iiKernel α l l₁ τ| ≤
        2 * (1 + fracLT α t / (2 * l₁)) *
          Real.exp (-fracLambda α * ((l₁ - 2 * l) / t ^ α) ^ (1 / (1 - α))) := by
  have hbase := (isCausalLaplaceKernel_stretchedExpGeom hα₀ hα₁ (a := l₁ - 2 * l) (b := l₁)
    (σ := -1) (by linarith) hl₁_pos (by norm_num)).const_mul 2
  refine ⟨⟨hbase.cont, hbase.zero_of_nonpos, hbase.laplace_int, fun s hs ↦ ?_⟩, fun {t} ht ↦ ?_⟩
  · rw [show lemma_1_iiKernel α l l₁ = _ from funext (lemma_1_iiKernel_def α l l₁),
      hbase.laplace_eq s hs]
    set w := s ^ α
    have hd : 1 + Real.exp (-2 * l₁ * w) ≠ 0 := by positivity
    have he := Real.exp_ne_zero (l₁ * w)
    have hexp : Real.exp (-(l₁ - 2 * l) * w) * Real.exp (l₁ * w) = Real.exp (2 * l * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_alg : ∀ (a e1 e ep : ℝ), 1 + e1 ≠ 0 → e ≠ 0 → a * e = ep →
        2 * (a / (1 - -1 * e1)) = ep / (e * (1 + e1) / 2) := by
      intro a e1 e ep hd' he' h1
      rw [show 1 - (-1 : ℝ) * e1 = 1 + e1 by ring]
      field_simp; linear_combination h1
    rw [rcosh_mul_form l₁ w]
    exact h_alg _ (Real.exp (-2 * l₁ * w)) _ _ hd he hexp
  · simp_rw [lemma_1_iiKernel_def, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), integral_const_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (estimate_1_signed hα₀ hα₁ (by linarith) (by positivity) (by norm_num) ht).2.2.2 zero_le_two

/-- **Repaired Lemma `lemma_1` (ii)** (`Proof_DNWR.tex:266-269`): for `2 * l < l₁`, the inverse
Laplace kernel of `exp (2 l s^α) / cosh (l₁ s^α)` has rate `-fracLambda α`. -/
theorem lemma_1_ii {α l l₁ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hl : 0 < l) (hl₁ : 2 * l < l₁) :
    Continuous (lemma_1_iiKernel α l l₁) ∧
    (∀ τ ≤ 0, lemma_1_iiKernel α l l₁ τ = 0) ∧
    (∀ T, IntegrableOn (lemma_1_iiKernel α l l₁) (Ioc 0 T) volume) ∧
    (∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * lemma_1_iiKernel α l l₁ τ)
      (Ioi 0) volume) ∧
    (∀ s > 0, realLaplace (lemma_1_iiKernel α l l₁) s =
      Real.exp (2 * l * s ^ α) / Real.cosh (l₁ * s ^ α)) ∧
    ∫ τ in Ioc 0 t, |lemma_1_iiKernel α l l₁ τ| ≤
      2 * (1 + fracLT α t / (2 * l₁)) *
        Real.exp (-fracLambda α * ((l₁ - 2 * l) / t ^ α) ^ (1 / (1 - α))) := by
  have hc := lemma_1_ii_core hα₀ hα₁ (by linarith) hl₁
  exact ⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.integrableOn_Ioc, hc.1.laplace_int,
    hc.1.laplace_eq, hc.2 ht⟩

/-- Auxiliary inverse Laplace kernel for `exp (2 l s^α) / ∏_{k < m} cosh (b_k s^α)`. -/
@[expose] noncomputable def midCoshProdKernel (α : ℝ) (m : ℕ) (b : Fin m → ℝ) (l τ : ℝ) : ℝ :=
  (2 : ℝ) ^ m * multiGeomKernel α m (fun _ ↦ ((∑ k : Fin m, b k) - 2 * l) / (m : ℝ))
    b (fun _ ↦ -1) τ

private lemma midSubConv_core {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl₀ : 0 ≤ l)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k)
    {R FR : ℝ → ℝ} (hR : IsCausalLaplaceKernel R FR)
    (hR_bd0 : ∀ {t : ℝ}, 0 < t → ∫ τ in Ioc 0 t, |R τ| ≤
      2 * (1 + fracLT α t / (2 * lVec ⟨0, by omega⟩)) *
        (1 + fracLT α t / (2 * lVec ⟨n - 1, by omega⟩)) *
        (Real.exp (-2 * fracLambda α * ((lVec ⟨0, by omega⟩ - 0) / t ^ α) ^ (1 / (1 - α))) +
          Real.exp (-2 * fracLambda α *
            ((lVec ⟨n - 1, by omega⟩ - 0) / t ^ α) ^ (1 / (1 - α))))) :
    let M := midCoshProdKernel α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
    IsCausalLaplaceKernel (fun τ ↦ M τ - TauCeti.causalConv M R τ)
      (fun s ↦ (Real.exp (2 * l * s ^ α) /
          ∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * s ^ α)) *
        (1 - FR s)) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |M τ - TauCeti.causalConv M R τ| ≤
        (2 : ℝ) ^ (n - 2) *
          (∏ k : Fin (n - 2), (1 + fracLT α t / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
          Real.exp (-((n : ℝ) - 2) * fracLambda α *
            (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
              (((n : ℝ) - 2) * t ^ α)) ^ (1 / (1 - α))) *
          (1 + 2 * (1 + fracLT α t / (2 * lVec ⟨0, by omega⟩)) *
            (1 + fracLT α t / (2 * lVec ⟨n - 1, by omega⟩)) *
            (Real.exp (-2 * fracLambda α *
                ((lVec ⟨0, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))) +
              Real.exp (-2 * fracLambda α *
                ((lVec ⟨n - 1, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))))) := by
  let b : Fin (n - 2) → ℝ := fun k ↦ lVec ⟨k.1 + 1, by omega⟩
  let S : ℝ := (∑ k : Fin (n - 2), b k) - 2 * l
  have hS : 0 < S := by
    let k0 : Fin (n - 2) := ⟨0, by omega⟩
    have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase k0, b k := Finset.sum_nonneg fun k _ ↦ (hl_pos _).le
    have hsum := Finset.add_sum_erase Finset.univ b (Finset.mem_univ k0)
    dsimp [S, b] at hsum ⊢; linarith [hlVec ⟨1, by omega⟩, hl₀]
  have hm1 : 1 ≤ n - 2 := by omega
  have hbase := multiGeomKernel_const_spec (S := S) hα₀ hα₁ hm1 hS b (fun _ ↦ -1)
    (fun _ ↦ hl_pos _) (fun _ ↦ by norm_num)
  have hM_ker : IsCausalLaplaceKernel (midCoshProdKernel α (n - 2) b l)
      (fun s ↦ Real.exp (2 * l * s ^ α) / ∏ k : Fin (n - 2), Real.cosh (b k * s ^ α)) := by
    have hsc := hbase.1.const_mul ((2 : ℝ) ^ (n - 2))
    refine ⟨hsc.cont, hsc.zero_of_nonpos, hsc.laplace_int, fun s hs ↦ ?_⟩
    rw [show midCoshProdKernel α (n - 2) b l = fun τ ↦
        (2 : ℝ) ^ (n - 2) * multiGeomKernel α (n - 2) (fun _ ↦ S / ↑(n - 2)) b (fun _ ↦ -1) τ from
        rfl,
      hsc.laplace_eq s hs, prod_rcosh_mul_form b (s ^ α),
      show (∏ k : Fin (n - 2), (1 - (-1 : ℝ) * Real.exp (-2 * b k * s ^ α))) =
        ∏ k : Fin (n - 2), (1 + Real.exp (-2 * b k * s ^ α)) from
        Finset.prod_congr rfl fun _ _ ↦ by ring]
    have hd : (∏ k : Fin (n - 2), (1 + Real.exp (-2 * b k * s ^ α))) ≠ 0 :=
      (Finset.prod_pos fun _ _ ↦ by positivity).ne'
    have he := Real.exp_ne_zero ((∑ k : Fin (n - 2), b k) * s ^ α)
    have h2 : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
    have hx : Real.exp (-S * s ^ α) * Real.exp ((∑ k : Fin (n - 2), b k) * s ^ α) =
        Real.exp (2 * l * s ^ α) := by
      rw [← Real.exp_add]; congr 1; dsimp [S]; ring
    have h_alg : ∀ (a d e ep c2 : ℝ), d ≠ 0 → e ≠ 0 → c2 ≠ 0 → a * e = ep →
        c2 * (a / d) = ep / (e * d / c2) := by
      intro a d e ep c2 hd' he' hc2' h1
      field_simp; rw [h1]
    exact h_alg _ _ _ _ _ hd he h2 hx
  have hcomb := hM_ker.sub (hM_ker.causalConv hR)
  refine ⟨⟨hcomb.cont, hcomb.zero_of_nonpos, hcomb.laplace_int, fun s hs ↦ by
    rw [hcomb.laplace_eq s hs]; ring⟩, fun {t} ht ↦ ?_⟩
  have hM_bd : ∫ τ in Ioc 0 t, |midCoshProdKernel α (n - 2) b l τ| ≤
      (2 : ℝ) ^ (n - 2) * (∏ k : Fin (n - 2), (1 + fracLT α t / (2 * b k))) *
        Real.exp (-((n : ℝ) - 2) * fracLambda α *
          (S / (((n : ℝ) - 2) * t ^ α)) ^ (1 / (1 - α))) := by
    have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    have hbd := mul_le_mul_of_nonneg_left (hbase.2 ht) (by positivity : (0 : ℝ) ≤ 2 ^ (n - 2))
    have hbd' : (2 : ℝ) ^ (n - 2) * ∫ τ in Ioc 0 t,
        |multiGeomKernel α (n - 2) (fun _ ↦ S / ↑(n - 2)) b (fun _ ↦ -1) τ| ≤
        (2 : ℝ) ^ (n - 2) * (∏ k : Fin (n - 2), (1 + fracLT α t / (2 * b k))) *
          Real.exp (-((n : ℝ) - 2) * fracLambda α *
            (S / (((n : ℝ) - 2) * t ^ α)) ^ (1 / (1 - α))) := by
      refine hbd.trans_eq ?_
      conv_lhs => rhs; rw [hsub]
      ring
    simpa only [midCoshProdKernel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n - 2)),
      integral_const_mul] using hbd'
  have hR_bd : ∫ τ in Ioc 0 t, |R τ| ≤
      2 * (1 + fracLT α t / (2 * lVec ⟨0, by omega⟩)) *
        (1 + fracLT α t / (2 * lVec ⟨n - 1, by omega⟩)) *
        (Real.exp (-2 * fracLambda α * ((lVec ⟨0, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))) +
          Real.exp (-2 * fracLambda α *
            ((lVec ⟨n - 1, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α)))) := by
    refine (hR_bd0 ht).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ?_)
    · simpa only [sub_zero, neg_mul] using exp_neg_rpow_le_of_le hα₁
        (mul_nonneg zero_le_two (fracLambda_pos hα₀ hα₁).le) ht
        (by linarith [hlVec ⟨0, by omega⟩]) (sub_le_self _ hl₀)
    · simpa only [sub_zero, neg_mul] using exp_neg_rpow_le_of_le hα₁
        (mul_nonneg zero_le_two (fracLambda_pos hα₀ hα₁).le) ht
        (by linarith [hlVec ⟨n - 1, by omega⟩]) (sub_le_self _ hl₀)
    · exact mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one
        (div_nonneg (fracLT_nonneg hα₀ hα₁ ht.le) (by linarith [hl_pos ⟨0, by omega⟩]))))
        (add_nonneg zero_le_one (div_nonneg (fracLT_nonneg hα₀ hα₁ ht.le)
          (by linarith [hl_pos ⟨n - 1, by omega⟩])))
  have htri := integral_abs_sub_le (hM_ker.integrableOn_Ioc t)
    ((hM_ker.causalConv hR).integrableOn_Ioc t)
  have hy := simpleLaplaceLemma_i ht.le (hM_ker.integrableOn_Ioc t) (hR.integrableOn_Ioc t)
  have h1 : ∫ τ in Ioc 0 t, |midCoshProdKernel α (n - 2) b l τ -
        TauCeti.causalConv (midCoshProdKernel α (n - 2) b l) R τ| ≤
      (∫ τ in Ioc 0 t, |midCoshProdKernel α (n - 2) b l τ|) *
        (1 + ∫ τ in Ioc 0 t, |R τ|) := by
    linarith [htri, hy]
  have hM_nn : 0 ≤ ∫ τ in Ioc 0 t, |midCoshProdKernel α (n - 2) b l τ| :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  have hR_nn : 0 ≤ 1 + ∫ τ in Ioc 0 t, |R τ| :=
    add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
  exact h1.trans (mul_le_mul hM_bd (add_le_add le_rfl hR_bd) hR_nn (hM_nn.trans hM_bd))

private lemma prod_fin_init {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    (∏ k : Fin (n - 1), f ⟨k.1, by omega⟩) =
      f ⟨0, by omega⟩ * ∏ k : Fin (n - 2), f ⟨k.1 + 1, by omega⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hm
  exact Fin.prod_univ_succ fun k : Fin (m + 1) ↦ f ⟨k.1, by omega⟩

/-- Inverse Laplace kernel for
`exp (2 l s^α) sinh (l_0 s^α) sinh (l_{n-1} s^α) / ∏ k, cosh (l_k s^α)`
(`Proof_DNWR.tex:273`). -/
@[expose] noncomputable def lemma_1_iiiKernel (α : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l τ : ℝ) : ℝ :=
  if hn : 3 ≤ n then
    let M := midCoshProdKernel α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
    M τ - TauCeti.causalConv M
      (lemma_1_iKernel α 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩)) τ
  else 0

theorem lemma_1_iiiKernel_of_three_le (α : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (lVec : Fin n → ℝ) (l τ : ℝ) :
    lemma_1_iiiKernel α n lVec l τ =
      midCoshProdKernel α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l τ -
        TauCeti.causalConv (midCoshProdKernel α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l)
          (lemma_1_iKernel α 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩)) τ := by
  rw [lemma_1_iiiKernel, dite_eq_left hn]

lemma lemma_1_iii_core {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl₀ : 0 ≤ l)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k) :
    IsCausalLaplaceKernel (lemma_1_iiiKernel α n lVec l)
      (fun s ↦ Real.exp (2 * l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) *
        Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α) /
        (∏ k : Fin n, Real.cosh (lVec k * s ^ α))) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |lemma_1_iiiKernel α n lVec l τ| ≤
        (2 : ℝ) ^ (n - 2) *
          (∏ k : Fin (n - 2), (1 + fracLT α t / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
          Real.exp (-((n : ℝ) - 2) * fracLambda α *
            (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
              (((n : ℝ) - 2) * t ^ α)) ^ (1 / (1 - α))) *
          (1 + 2 * (1 + fracLT α t / (2 * lVec ⟨0, by omega⟩)) *
            (1 + fracLT α t / (2 * lVec ⟨n - 1, by omega⟩)) *
            (Real.exp (-2 * fracLambda α *
                ((lVec ⟨0, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))) +
              Real.exp (-2 * fracLambda α *
                ((lVec ⟨n - 1, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))))) := by
  have hR := lemma_1_i_core hα₀ hα₁ (hl_pos ⟨0, by omega⟩) (hl_pos ⟨n - 1, by omega⟩)
    (hl_pos ⟨0, by omega⟩) (hl_pos ⟨n - 1, by omega⟩)
  have hm := midSubConv_core hα₀ hα₁ hn lVec hl₀ hl_pos hlVec hR.1 hR.2
  rw [funext (lemma_1_iiiKernel_of_three_le α hn lVec l)]
  refine ⟨⟨hm.1.cont, hm.1.zero_of_nonpos, hm.1.laplace_int, fun s hs ↦ ?_⟩, fun ht ↦ hm.2 ht⟩
  rw [hm.1.laplace_eq s hs]
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
  have hp : (∏ k : Fin n, Real.cosh (lVec k * s ^ α)) =
      (Real.cosh (lVec ⟨0, by omega⟩ * s ^ α) *
        ∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * s ^ α)) *
        Real.cosh (lVec ⟨n - 1, by omega⟩ * s ^ α) := by
    rw [← prod_fin_init hn (fun k ↦ Real.cosh (lVec k * s ^ α))]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Fin.prod_univ_castSucc _
  rw [hp]; set w := s ^ α
  have hc₀ := (Real.cosh_pos (lVec ⟨0, by omega⟩ * w)).ne'
  have hc₁ := (Real.cosh_pos (lVec ⟨n - 1, by omega⟩ * w)).ne'
  have hpm : (∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * w)) ≠ 0 :=
    (Finset.prod_pos fun (k : Fin (n - 2)) _ ↦
      Real.cosh_pos (lVec ⟨k.1 + 1, by omega⟩ * w)).ne'
  have hid : Real.cosh (lVec ⟨0, by omega⟩ * w) * Real.cosh (lVec ⟨n - 1, by omega⟩ * w) -
      Real.cosh ((lVec ⟨0, by omega⟩ - lVec ⟨n - 1, by omega⟩) * w) =
      Real.sinh (lVec ⟨0, by omega⟩ * w) * Real.sinh (lVec ⟨n - 1, by omega⟩ * w) := by
    rw [sub_mul, Real.cosh_sub]; ring
  have hid' : 1 - Real.cosh ((lVec ⟨0, by omega⟩ - lVec ⟨n - 1, by omega⟩) * w) /
      (Real.cosh (lVec ⟨0, by omega⟩ * w) * Real.cosh (lVec ⟨n - 1, by omega⟩ * w)) =
      Real.sinh (lVec ⟨0, by omega⟩ * w) * Real.sinh (lVec ⟨n - 1, by omega⟩ * w) /
        (Real.cosh (lVec ⟨0, by omega⟩ * w) * Real.cosh (lVec ⟨n - 1, by omega⟩ * w)) := by
    rw [← hid]; field_simp [hc₀, hc₁]
  rw [hid']; field_simp [hc₀, hc₁, hpm]

/-- **Repaired Lemma `lemma_1` (iii)** (`Proof_DNWR.tex:271-279`), valid for all `0 < α < 1`,
`3 ≤ n`, and `∀ k, 2 * l < lVec k`. -/
theorem lemma_1_iii {α l t : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl : 0 < l)
    (hlVec : ∀ k, 2 * l < lVec k) :
    Continuous (lemma_1_iiiKernel α n lVec l) ∧
    (∀ τ ≤ 0, lemma_1_iiiKernel α n lVec l τ = 0) ∧
    (∀ T, IntegrableOn (lemma_1_iiiKernel α n lVec l) (Ioc 0 T) volume) ∧
    (∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * lemma_1_iiiKernel α n lVec l τ)
      (Ioi 0) volume) ∧
    (∀ s > 0, realLaplace (lemma_1_iiiKernel α n lVec l) s =
      Real.exp (2 * l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) *
        Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α) /
        (∏ k : Fin n, Real.cosh (lVec k * s ^ α))) ∧
    ∫ τ in Ioc 0 t, |lemma_1_iiiKernel α n lVec l τ| ≤
      (2 : ℝ) ^ (n - 2) *
        (∏ k : Fin (n - 2), (1 + fracLT α t / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
        Real.exp (-((n : ℝ) - 2) * fracLambda α *
          (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
            (((n : ℝ) - 2) * t ^ α)) ^ (1 / (1 - α))) *
        (1 + 2 * (1 + fracLT α t / (2 * lVec ⟨0, by omega⟩)) *
          (1 + fracLT α t / (2 * lVec ⟨n - 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda α *
              ((lVec ⟨0, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))) +
            Real.exp (-2 * fracLambda α *
              ((lVec ⟨n - 1, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))))) := by
  have hc := lemma_1_iii_core hα₀ hα₁ hn lVec hl.le (fun k ↦ by linarith [hlVec k]) hlVec
  exact ⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.integrableOn_Ioc, hc.1.laplace_int,
    hc.1.laplace_eq, hc.2 ht⟩

/-- Inverse Laplace kernel for `exp (2 l s^α) sinh (l_0 s^α) cosh (l_{n-1} s^α)` divided by
`(∏_{k < n-1} cosh (l_k s^α)) sinh (l_{n-1} s^α)` (`Proof_DNWR.tex:283`). -/
@[expose] noncomputable def lemma_1_ivKernel (α : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l τ : ℝ) : ℝ :=
  if hn : 3 ≤ n then
    let M := midCoshProdKernel α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l
    M τ - TauCeti.causalConv M
      (lemma_1_i_sinhKernel α 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩)) τ
  else 0

theorem lemma_1_ivKernel_of_three_le (α : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (lVec : Fin n → ℝ) (l τ : ℝ) :
    lemma_1_ivKernel α n lVec l τ =
      midCoshProdKernel α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l τ -
        TauCeti.causalConv (midCoshProdKernel α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩) l)
          (lemma_1_i_sinhKernel α 0 (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩)) τ := by
  rw [lemma_1_ivKernel, dite_eq_left hn]

lemma lemma_1_iv_core {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl₀ : 0 ≤ l)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k) :
    IsCausalLaplaceKernel (lemma_1_ivKernel α n lVec l)
      (fun s ↦ Real.exp (2 * l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) *
        Real.cosh (lVec ⟨n - 1, by omega⟩ * s ^ α) /
        ((∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |lemma_1_ivKernel α n lVec l τ| ≤
        (2 : ℝ) ^ (n - 2) *
          (∏ k : Fin (n - 2), (1 + fracLT α t / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
          Real.exp (-((n : ℝ) - 2) * fracLambda α *
            (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
              (((n : ℝ) - 2) * t ^ α)) ^ (1 / (1 - α))) *
          (1 + 2 * (1 + fracLT α t / (2 * lVec ⟨0, by omega⟩)) *
            (1 + fracLT α t / (2 * lVec ⟨n - 1, by omega⟩)) *
            (Real.exp (-2 * fracLambda α *
                ((lVec ⟨0, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))) +
              Real.exp (-2 * fracLambda α *
                ((lVec ⟨n - 1, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))))) := by
  have hR := lemma_1_i_sinh_core hα₀ hα₁ (hl_pos ⟨0, by omega⟩) (hl_pos ⟨n - 1, by omega⟩)
    (hl_pos ⟨0, by omega⟩) (hl_pos ⟨n - 1, by omega⟩)
  have hm := midSubConv_core hα₀ hα₁ hn lVec hl₀ hl_pos hlVec hR.1 hR.2
  rw [funext (lemma_1_ivKernel_of_three_le α hn lVec l)]
  refine ⟨⟨hm.1.cont, hm.1.zero_of_nonpos, hm.1.laplace_int, fun s hs ↦ ?_⟩, fun ht ↦ hm.2 ht⟩
  rw [hm.1.laplace_eq s hs]
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul,
    prod_fin_init hn (fun k ↦ Real.cosh (lVec k * s ^ α))]
  set w := s ^ α; have hw : 0 < w := Real.rpow_pos_of_pos hs α
  have hc₀ := (Real.cosh_pos (lVec ⟨0, by omega⟩ * w)).ne'
  have hs₁ := (Real.sinh_pos_iff.mpr (mul_pos (hl_pos ⟨n - 1, by omega⟩) hw)).ne'
  have hpm : (∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * w)) ≠ 0 :=
    (Finset.prod_pos fun (k : Fin (n - 2)) _ ↦
      Real.cosh_pos (lVec ⟨k.1 + 1, by omega⟩ * w)).ne'
  have hid : Real.cosh (lVec ⟨0, by omega⟩ * w) * Real.sinh (lVec ⟨n - 1, by omega⟩ * w) -
      Real.sinh ((lVec ⟨n - 1, by omega⟩ - lVec ⟨0, by omega⟩) * w) =
      Real.sinh (lVec ⟨0, by omega⟩ * w) * Real.cosh (lVec ⟨n - 1, by omega⟩ * w) := by
    rw [sub_mul, Real.sinh_sub]; ring
  have hid' : 1 - Real.sinh ((lVec ⟨n - 1, by omega⟩ - lVec ⟨0, by omega⟩) * w) /
      (Real.cosh (lVec ⟨0, by omega⟩ * w) * Real.sinh (lVec ⟨n - 1, by omega⟩ * w)) =
      Real.sinh (lVec ⟨0, by omega⟩ * w) * Real.cosh (lVec ⟨n - 1, by omega⟩ * w) /
        (Real.cosh (lVec ⟨0, by omega⟩ * w) * Real.sinh (lVec ⟨n - 1, by omega⟩ * w)) := by
    rw [← hid]; field_simp [hc₀, hs₁]
  rw [hid']; field_simp [hc₀, hs₁, hpm]

/-- **Repaired Lemma `lemma_1` (iv)** (`Proof_DNWR.tex:281-287`), valid for all `0 < α < 1`,
`3 ≤ n`, and `∀ k, 2 * l < lVec k`. -/
theorem lemma_1_iv {α l t : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl : 0 < l)
    (hlVec : ∀ k, 2 * l < lVec k) :
    Continuous (lemma_1_ivKernel α n lVec l) ∧
    (∀ τ ≤ 0, lemma_1_ivKernel α n lVec l τ = 0) ∧
    (∀ T, IntegrableOn (lemma_1_ivKernel α n lVec l) (Ioc 0 T) volume) ∧
    (∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * lemma_1_ivKernel α n lVec l τ)
      (Ioi 0) volume) ∧
    (∀ s > 0, realLaplace (lemma_1_ivKernel α n lVec l) s =
      Real.exp (2 * l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) *
        Real.cosh (lVec ⟨n - 1, by omega⟩ * s ^ α) /
        ((∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α))) ∧
    ∫ τ in Ioc 0 t, |lemma_1_ivKernel α n lVec l τ| ≤
      (2 : ℝ) ^ (n - 2) *
        (∏ k : Fin (n - 2), (1 + fracLT α t / (2 * lVec ⟨k.1 + 1, by omega⟩))) *
        Real.exp (-((n : ℝ) - 2) * fracLambda α *
          (((∑ k : Fin (n - 2), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
            (((n : ℝ) - 2) * t ^ α)) ^ (1 / (1 - α))) *
        (1 + 2 * (1 + fracLT α t / (2 * lVec ⟨0, by omega⟩)) *
          (1 + fracLT α t / (2 * lVec ⟨n - 1, by omega⟩)) *
          (Real.exp (-2 * fracLambda α *
              ((lVec ⟨0, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))) +
            Real.exp (-2 * fracLambda α *
              ((lVec ⟨n - 1, by omega⟩ - l) / t ^ α) ^ (1 / (1 - α))))) := by
  have hc := lemma_1_iv_core hα₀ hα₁ hn lVec hl.le (fun k ↦ by linarith [hlVec k]) hlVec
  exact ⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.integrableOn_Ioc, hc.1.laplace_int,
    hc.1.laplace_eq, hc.2 ht⟩

/-- Inverse Laplace kernel for `exp (2 l s^α) sinh (l_0 s^α)` divided by
`(∏_{k < n-1} cosh (l_k s^α)) sinh (l_{n-1} s^α)` (`Proof_DNWR.tex:291`). -/
@[expose] noncomputable def lemma_1_vKernel (α : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l τ : ℝ) : ℝ :=
  if hn : 2 ≤ n then
    let S : ℝ := (∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l
    let σ : Fin n → ℝ := fun k ↦ if k.1 < n - 1 then -1 else 1
    (2 : ℝ) ^ (n - 1) * multiGeomKernel α n (fun _ ↦ S / (n : ℝ)) lVec σ τ -
      (2 : ℝ) ^ (n - 1) *
        multiGeomKernel α n (fun _ ↦ (S + 2 * lVec ⟨0, by omega⟩) / (n : ℝ)) lVec σ τ
  else 0

theorem lemma_1_vKernel_of_two_le (α : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (lVec : Fin n → ℝ) (l τ : ℝ) :
    lemma_1_vKernel α n lVec l τ =
      let S : ℝ := (∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l
      let σ : Fin n → ℝ := fun k ↦ if k.1 < n - 1 then -1 else 1
      (2 : ℝ) ^ (n - 1) * multiGeomKernel α n (fun _ ↦ S / (n : ℝ)) lVec σ τ -
        (2 : ℝ) ^ (n - 1) *
          multiGeomKernel α n (fun _ ↦ (S + 2 * lVec ⟨0, by omega⟩) / (n : ℝ)) lVec σ τ := by
  rw [lemma_1_vKernel, dite_eq_left hn]

lemma lemma_1_v_core {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hn : 2 ≤ n) (lVec : Fin n → ℝ)
    (hl_pos : ∀ k, 0 < lVec k) (hlVec : ∀ k, 2 * l < lVec k) :
    IsCausalLaplaceKernel (lemma_1_vKernel α n lVec l)
      (fun s ↦ Real.exp (2 * l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) /
        ((∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 < t →
      ∫ τ in Ioc 0 t, |lemma_1_vKernel α n lVec l τ| ≤
        (2 : ℝ) ^ n * (∏ k : Fin n, (1 + fracLT α t / (2 * lVec k))) *
          Real.exp (-(n : ℝ) * fracLambda α *
            (((∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
              ((n : ℝ) * t ^ α)) ^ (1 / (1 - α))) := by
  let S : ℝ := (∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l
  let σ : Fin n → ℝ := fun k ↦ if k.1 < n - 1 then -1 else 1
  have hS : 0 < S := by
    let k0 : Fin (n - 1) := ⟨0, by omega⟩
    have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase k0, lVec ⟨k.1 + 1, by omega⟩ :=
      Finset.sum_nonneg fun k _ ↦ (hl_pos _).le
    have hsum := Finset.add_sum_erase Finset.univ
      (fun k : Fin (n - 1) ↦ lVec ⟨k.1 + 1, by omega⟩) (Finset.mem_univ k0)
    dsimp [S]; linarith [hlVec ⟨1, by omega⟩]
  have hS' : 0 < S + 2 * lVec ⟨0, by omega⟩ := by linarith [hl_pos ⟨0, by omega⟩]
  have hσ : ∀ k : Fin n, |σ k| ≤ 1 := fun k ↦ by dsimp [σ]; split_ifs <;> norm_num
  have hI₃ := multiGeomKernel_const_spec (S := S) hα₀ hα₁ (by omega : 1 ≤ n) hS lVec σ hl_pos hσ
  have hI₄ := multiGeomKernel_const_spec (S := S + 2 * lVec ⟨0, by omega⟩) hα₀ hα₁
    (by omega : 1 ≤ n) hS' lVec σ hl_pos hσ
  have hcomb := (hI₃.1.const_mul ((2 : ℝ) ^ (n - 1))).sub (hI₄.1.const_mul ((2 : ℝ) ^ (n - 1)))
  rw [funext (lemma_1_vKernel_of_two_le α hn lVec l)]
  refine ⟨⟨hcomb.cont, hcomb.zero_of_nonpos, hcomb.laplace_int, fun s hs ↦ ?_⟩, fun {t} ht ↦ ?_⟩
  · rw [hcomb.laplace_eq s hs]; set w := s ^ α
    have hw : 0 < w := Real.rpow_pos_of_pos hs α
    have hsplits :
        ((∏ k : Fin n, (1 - σ k * Real.exp (-2 * lVec k * w))) =
          (∏ k : Fin (n - 1), (1 + Real.exp (-2 * lVec ⟨k.1, by omega⟩ * w))) *
            (1 - Real.exp (-2 * lVec ⟨n - 1, by omega⟩ * w))) ∧
        (lVec ⟨0, by omega⟩ + ∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩ =
          (∑ k : Fin (n - 1), lVec ⟨k.1, by omega⟩) + lVec ⟨n - 1, by omega⟩) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨?_, ?_⟩
      · rw [Fin.prod_univ_castSucc]; congr 1
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp [σ]
          rw [ite_eq_left k.isLt, show lVec k.castSucc = lVec ⟨k.1, by omega⟩ from rfl]
          ring
        · dsimp [σ]
          rw [ite_eq_right (lt_irrefl m), one_mul,
            show lVec (Fin.last m) = lVec ⟨m + 1 - 1, by omega⟩ from rfl]
          rfl
      · exact (Fin.sum_univ_succ lVec).symm.trans (Fin.sum_univ_castSucc lVec)
    rw [hsplits.1, prod_rcosh_mul_form (fun k : Fin (n - 1) ↦ lVec ⟨k.1, by omega⟩) w,
      rsinh_mul_form (lVec ⟨n - 1, by omega⟩) w, Real.sinh_eq (lVec ⟨0, by omega⟩ * w)]
    have hd₁ : (∏ k : Fin (n - 1), (1 + Real.exp (-2 * lVec ⟨k.1, by omega⟩ * w))) ≠ 0 :=
      (Finset.prod_pos fun _ _ ↦ by positivity).ne'
    have hd₂ : 1 - Real.exp (-2 * lVec ⟨n - 1, by omega⟩ * w) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by nlinarith [mul_pos (hl_pos ⟨n - 1, by omega⟩) hw]))).ne'
    have he₁ := Real.exp_ne_zero ((∑ k : Fin (n - 1), lVec ⟨k.1, by omega⟩) * w)
    have he₂ := Real.exp_ne_zero (lVec ⟨n - 1, by omega⟩ * w)
    have h2m : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hx₁ : Real.exp (-S * w) *
        Real.exp ((∑ k : Fin (n - 1), lVec ⟨k.1, by omega⟩) * w) *
        Real.exp (lVec ⟨n - 1, by omega⟩ * w) =
        Real.exp (2 * l * w) * Real.exp (lVec ⟨0, by omega⟩ * w) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [S]
      linear_combination -w * hsplits.2
    have hx₂ : Real.exp (-(S + 2 * lVec ⟨0, by omega⟩) * w) *
        Real.exp ((∑ k : Fin (n - 1), lVec ⟨k.1, by omega⟩) * w) *
        Real.exp (lVec ⟨n - 1, by omega⟩ * w) =
        Real.exp (2 * l * w) * Real.exp (-(lVec ⟨0, by omega⟩ * w)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [S]
      linear_combination -w * hsplits.2
    set p1 := ∏ k : Fin (n - 1), (1 + Real.exp (-2 * lVec ⟨k.1, by omega⟩ * w))
    set p2 := 1 - Real.exp (-2 * lVec ⟨n - 1, by omega⟩ * w)
    set e1 := Real.exp ((∑ k : Fin (n - 1), lVec ⟨k.1, by omega⟩) * w)
    set e2 := Real.exp (lVec ⟨n - 1, by omega⟩ * w)
    set a1 := Real.exp (-S * w)
    set a2 := Real.exp (-(S + 2 * lVec ⟨0, by omega⟩) * w)
    have hid_alg : (2 : ℝ) ^ (n - 1) * (a1 / (p1 * p2)) - (2 : ℝ) ^ (n - 1) * (a2 / (p1 * p2)) =
        (Real.exp (2 * l * w) * ((Real.exp (lVec ⟨0, by omega⟩ * w) -
          Real.exp (-(lVec ⟨0, by omega⟩ * w))) / 2)) /
        ((e1 * p1 / (2 : ℝ) ^ (n - 1)) * (e2 * p2 / 2)) := by
      have hx' : (a1 - a2) * e1 * e2 =
          Real.exp (2 * l * w) * (Real.exp (lVec ⟨0, by omega⟩ * w) -
            Real.exp (-(lVec ⟨0, by omega⟩ * w))) := by
        linear_combination hx₁ - hx₂
      field_simp [hd₁, hd₂, he₁, he₂, h2m]
      simp only [mul_comm w]
      linear_combination hx'
    exact hid_alg
  · have htri := integral_abs_sub_le
      ((hI₃.1.const_mul ((2 : ℝ) ^ (n - 1))).integrableOn_Ioc t)
      ((hI₄.1.const_mul ((2 : ℝ) ^ (n - 1))).integrableOn_Ioc t)
    have hc_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have h1 : ∫ τ in Ioc 0 t,
        |(2 : ℝ) ^ (n - 1) * multiGeomKernel α n (fun _ ↦ S / (n : ℝ)) lVec σ τ| ≤
        (2 : ℝ) ^ (n - 1) * ((∏ k : Fin n, (1 + fracLT α t / (2 * lVec k))) *
          Real.exp (-(n : ℝ) * fracLambda α * (S / ((n : ℝ) * t ^ α)) ^ (1 / (1 - α)))) := by
      simp_rw [abs_mul, abs_of_pos hc_pos, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hI₃.2 ht) hc_pos.le
    have h2 : ∫ τ in Ioc 0 t,
        |(2 : ℝ) ^ (n - 1) * multiGeomKernel α n
          (fun _ ↦ (S + 2 * lVec ⟨0, by omega⟩) / (n : ℝ)) lVec σ τ| ≤
        (2 : ℝ) ^ (n - 1) * ((∏ k : Fin n, (1 + fracLT α t / (2 * lVec k))) *
          Real.exp (-(n : ℝ) * fracLambda α * (S / ((n : ℝ) * t ^ α)) ^ (1 / (1 - α)))) := by
      simp_rw [abs_mul, abs_of_pos hc_pos, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((hI₄.2 ht).trans (mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun k _ ↦ add_nonneg zero_le_one
          (div_nonneg (fracLT_nonneg hα₀ hα₁ ht.le) (by linarith [hl_pos k]))))) hc_pos.le
      have hn_pos : (0 : ℝ) < n := by positivity
      simpa only [div_div, mul_comm (t ^ α) (n : ℝ), neg_mul] using
        exp_neg_rpow_le_of_le hα₁ (mul_nonneg hn_pos.le (fracLambda_pos hα₀ hα₁).le) ht
          (div_nonneg hS.le hn_pos.le)
          ((div_le_div_iff_of_pos_right hn_pos).mpr (by linarith [hl_pos ⟨0, by omega⟩]))
    have hpow2 : (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    linarith [htri, h1, h2, congrArg (· * (∏ k : Fin n, (1 + fracLT α t / (2 * lVec k))) *
      Real.exp (-(n : ℝ) * fracLambda α * (S / ((n : ℝ) * t ^ α)) ^ (1 / (1 - α)))) hpow2]

/-- **Repaired Lemma `lemma_1` (v)** (`Proof_DNWR.tex:289-295`), valid for all `0 < α < 1`,
`2 ≤ n`, and `∀ k, 2 * l < lVec k`. -/
theorem lemma_1_v {α l t : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hn : 2 ≤ n) (lVec : Fin n → ℝ) (hl : 0 < l)
    (hlVec : ∀ k, 2 * l < lVec k) :
    Continuous (lemma_1_vKernel α n lVec l) ∧
    (∀ τ ≤ 0, lemma_1_vKernel α n lVec l τ = 0) ∧
    (∀ T, IntegrableOn (lemma_1_vKernel α n lVec l) (Ioc 0 T) volume) ∧
    (∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * lemma_1_vKernel α n lVec l τ)
      (Ioi 0) volume) ∧
    (∀ s > 0, realLaplace (lemma_1_vKernel α n lVec l) s =
      Real.exp (2 * l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) /
        ((∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α))) ∧
    ∫ τ in Ioc 0 t, |lemma_1_vKernel α n lVec l τ| ≤
      (2 : ℝ) ^ n * (∏ k : Fin n, (1 + fracLT α t / (2 * lVec k))) *
        Real.exp (-(n : ℝ) * fracLambda α *
          (((∑ k : Fin (n - 1), lVec ⟨k.1 + 1, by omega⟩) - 2 * l) /
            ((n : ℝ) * t ^ α)) ^ (1 / (1 - α))) := by
  have hc := lemma_1_v_core hα₀ hα₁ hn lVec (fun k ↦ by linarith [hlVec k]) hlVec
  exact ⟨hc.1.cont, hc.1.zero_of_nonpos, hc.1.integrableOn_Ioc, hc.1.laplace_int,
    hc.1.laplace_eq, hc.2 ht⟩

end Papers.arxiv_2301_12909
