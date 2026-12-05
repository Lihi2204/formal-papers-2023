module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2307_05287.Preliminaries
public import Papers.arxiv_2307_05287.Estimators

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lyapunov Descent and Subgradient Norm Bound

Formalization of Section 4 of Chenzheng Guo, Jing Zhao, and Qiao-Li Dong,
*"A stochastic two-step inertial Bregman proximal alternating linearized minimization algorithm
for nonconvex and nonsmooth problems"*, `arXiv:2307.05287v1`: Lyapunov constants and functional
`(3.1)`, expected descent and `ℓ²`-summability (Lemma 4.1), and limiting-subdifferential
membership and conditional `L¹` subgradient bounds (Lemma 4.2), under standard Lean axioms.
-/

public section

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 0. Internal Analytic, Measurability, and Conditional-Expectation Helpers -/

section Helpers

private abbrev hDiff {Ω E : Type*} [Sub E] (z : ℕ → Ω → E) (j : ℤ) (ω : Ω) : E :=
  histAt (fun m ↦ z m ω) j - histAt (fun m ↦ z m ω) (j - 1)
private lemma norm_add5_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
    norm_add_le (a + b) c, norm_add_le a b]
private lemma norm_smul_le_of_Icc {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ∈ Set.Icc 0 b) (v : E) : ‖a • v‖ ≤ b * ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg hab.1]; exact mul_le_mul_of_nonneg_right hab.2 (norm_nonneg v)
private lemma continuous_of_lip' {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {g : E → F} {η : ℝ} (hη : 0 ≤ η) (hlip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ η * ‖x₁ - x₂‖) :
    Continuous g := Metric.continuous_iff.mpr fun x ε hε ↦
  ⟨ε / (η + 1), div_pos hε (by linarith), fun x' hx' ↦ by
    rw [dist_eq_norm] at hx' ⊢
    have hlt := mul_lt_mul_of_pos_left hx' (show 0 < η + 1 by linarith)
    rw [mul_div_cancel₀ ε (by linarith)] at hlt; nlinarith [hlip x' x, norm_nonneg (x' - x)]⟩
private lemma histAt_fst {α β : Type*} (z : ℕ → BlockSpace α β) (j : ℤ) :
    histAt (fun m ↦ (z m).fst) j = (histAt z j).fst := by
  rw [histAt_def, histAt_def]; split_ifs <;> rfl
private lemma histAt_snd {α β : Type*} (z : ℕ → BlockSpace α β) (j : ℤ) :
    histAt (fun m ↦ (z m).snd) j = (histAt z j).snd := by
  rw [histAt_def, histAt_def]; split_ifs <;> rfl
private lemma sm_lsc_comp {Ω E : Type*} [NormedAddCommGroup E] {m : MeasurableSpace Ω}
    {φ : E → EReal} (hφ : LowerSemicontinuous φ) {X : Ω → E} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ (φ (X ω)).toReal) := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  exact (measurable_ereal_toReal.comp (hφ.measurable.comp hX.measurable)).stronglyMeasurable
private lemma sm_histAt_diff {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → E} (hz : StronglyAdapted ℱ z) (k a b : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦
      ‖histAt (fun m ↦ z m ω) ((k : ℤ) - a) - histAt (fun m ↦ z m ω) ((k : ℤ) - b)‖) :=
  ((StronglyMeasurable.histAt hz k a).sub (StronglyMeasurable.histAt hz k b)).norm
private lemma sm_histAt_diff_sq {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → E} (hz : StronglyAdapted ℱ z) (k a b : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦
      ‖histAt (fun m ↦ z m ω) ((k : ℤ) - a) - histAt (fun m ↦ z m ω) ((k : ℤ) - b)‖ ^ 2) :=
  (continuous_pow 2).comp_stronglyMeasurable (sm_histAt_diff hz k a b)
private lemma int_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
private lemma int_hDiff_comp {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {z : ℕ → Ω → E} (φ : ℝ → ℝ) (hφ0 : φ 0 = 0)
    (hint : ∀ m, Integrable (fun ω ↦ φ ‖z (m + 1) ω - z m ω‖) μ) (j : ℤ) :
    Integrable (fun ω ↦ φ ‖hDiff z j ω‖) μ := by
  by_cases hj : j ≤ 0
  · convert integrable_zero Ω ℝ μ using 1; ext ω; simp only [hDiff, Pi.zero_apply]
    rw [histAt_of_nonpos _ hj, histAt_of_nonpos _ (by omega), sub_self, norm_zero, hφ0]
  · set m := (j - 1).toNat; convert hint m using 1; ext ω; simp only [hDiff]
    rw [show j - 1 = (m : ℤ) by omega, show j = ((m + 1 : ℕ) : ℤ) by omega,
      histAt_natCast, histAt_natCast]
private lemma int_histAt_sq_sub {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {z : ℕ → Ω → E} (h : ∀ m, Integrable (fun ω ↦ ‖z (m + 1) ω - z m ω‖ ^ 2) μ)
    (k : ℕ) (a b : ℤ) (hab : b = a + 1) : Integrable (fun ω ↦
      ‖histAt (fun m ↦ z m ω) ((k : ℤ) - a) - histAt (fun m ↦ z m ω) ((k : ℤ) - b)‖ ^ 2) μ := by
  subst hab
  simpa only [hDiff, sub_sub] using int_hDiff_comp (· ^ 2) (by norm_num) h ((k : ℤ) - a)
private lemma condExp_add_cmul {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (c : ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω + c * g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + c * μ[g | m] ω := by
  have h1 : μ[fun ω ↦ f ω + c * g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + μ[fun x ↦ c * g x | m] ω :=
    condExp_add hf (hg.const_mul c) m
  have h2 : μ[fun x ↦ c * g x | m] =ᵐ[μ] fun ω ↦ c * μ[g | m] ω := condExp_smul c g m
  filter_upwards [h1, h2] with ω a b; linarith
private lemma condExp_lin4 {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {f₀ f₁ f₂ f₃ : Ω → ℝ} (c₁ c₂ c₃ : ℝ) (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    μ[fun ω ↦ f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω | m] =ᵐ[μ]
      fun ω ↦ μ[f₀ | m] ω + c₁ * μ[f₁ | m] ω + c₂ * μ[f₂ | m] ω + c₃ * μ[f₃ | m] ω := by
  have i1 := int_add h₀ (h₁.const_mul c₁); have i2 := int_add i1 (h₂.const_mul c₂)
  filter_upwards [condExp_add_cmul (m := m) c₃ i2 h₃, condExp_add_cmul (m := m) c₂ i1 h₂,
    condExp_add_cmul (m := m) c₁ h₀ h₁] with ω a1 a2 a3; linarith
private lemma integral_add_4 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ∂μ =
      (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (∫ ω, f₃ ω ∂μ) + ∫ ω, f₄ ω ∂μ := by
  rw [integral_add (int_add (int_add h₁ h₂) h₃) h₄, integral_add (int_add h₁ h₂) h₃,
    integral_add h₁ h₂]
private lemma sum_range_histAt_sq_le {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {z : ℕ → Ω → E}
    (hsum : Summable (fun m ↦ ∫ ω, ‖z (m + 1) ω - z m ω‖ ^ 2 ∂μ)) (j T : ℕ) :
    ∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z ((k : ℤ) - (j : ℤ)) ω‖ ^ 2 ∂μ ≤
      ∑' m, ∫ ω, ‖z (m + 1) ω - z m ω‖ ^ 2 ∂μ := by
  have hterm : ∀ k : ℕ, ∫ ω, ‖hDiff z ((k : ℤ) - (j : ℤ)) ω‖ ^ 2 ∂μ =
      if k ≤ j then 0 else ∫ ω, ‖z ((k - j - 1) + 1) ω - z (k - j - 1) ω‖ ^ 2 ∂μ := fun k ↦ by
    split_ifs with hkj
    · rw [show (fun ω ↦ ‖hDiff z ((k : ℤ) - (j : ℤ)) ω‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun ω ↦
        by simp only [hDiff]; rw [histAt_of_nonpos _ (by omega), histAt_of_nonpos _ (by omega),
          sub_self, norm_zero]; norm_num, integral_zero]
    · congr 1; ext ω; simp only [hDiff]
      rw [show (k : ℤ) - (j : ℤ) - 1 = ((k - j - 1 : ℕ) : ℤ) by omega,
        show (k : ℤ) - (j : ℤ) = (((k - j - 1) + 1 : ℕ) : ℤ) by omega,
        histAt_natCast, histAt_natCast]
  simp_rw [hterm]
  set F := (Finset.range T).filter (fun k ↦ ¬ k ≤ j)
  have h1 : ∑ k ∈ Finset.range T, (if k ≤ j then (0 : ℝ) else
      ∫ ω, ‖z ((k - j - 1) + 1) ω - z (k - j - 1) ω‖ ^ 2 ∂μ) =
      ∑ m ∈ F.image (fun k ↦ k - j - 1), ∫ ω, ‖z (m + 1) ω - z m ω‖ ^ 2 ∂μ := by
    rw [Finset.sum_image (fun _ h₁ _ h₂ _ ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; omega), Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [h1]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega)
    fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
    (hsum.sum_le_tsum (Finset.range T) fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
private lemma sum_range_tail_le {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {z : ℕ → Ω → E}
    (hsum : Summable (fun m ↦ ∫ ω, ‖z (m + 1) ω - z m ω‖ ^ 2 ∂μ)) (T : ℕ) :
    (∑ k ∈ Finset.range T, ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) +
      (∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z k ω‖ ^ 2 ∂μ) +
      (∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 ∂μ) +
      (∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2 ∂μ) ≤
      4 * ∑' m, ∫ ω, ‖z (m + 1) ω - z m ω‖ ^ 2 ∂μ := by
  have hs0 := hsum.sum_le_tsum (Finset.range T) fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hs1 := sum_range_histAt_sq_le hsum 0 T; have hs2 := sum_range_histAt_sq_le hsum 1 T
  have hs3 := sum_range_histAt_sq_le hsum 2 T
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat] at hs1 hs2 hs3; linarith
private lemma integral_tail_eq {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → E}
    (hint : ∀ m, Integrable (fun ω ↦ ‖z (m + 1) ω - z m ω‖ ^ 2) μ) (k : ℕ) :
    ∫ ω, (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
        ‖hDiff z k ω‖ ^ 2 + ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 + ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2) ∂μ =
      (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) + (∫ ω, ‖hDiff z k ω‖ ^ 2 ∂μ) +
        (∫ ω, ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 ∂μ) + ∫ ω, ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2 ∂μ := by
  have hd := int_hDiff_comp (· ^ 2) (by norm_num) hint
  rw [integral_add_4 integrable_condExp (hd k) (hd ((k : ℤ) - 1)) (hd ((k : ℤ) - 2)),
    integral_condExp (ℱ.le k)]

/-- Downstream helper: `∑_k 𝔼 ‖z_{k+1} - z_k‖² < ∞` implies `𝔼 ‖z_k - z_{k-1}‖² → 0`. -/
theorem tendsto_integral_diff_sq_zero {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {z : ℕ → Ω → E}
    (hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) :
    Tendsto (fun k : ℕ ↦
      ∫ ω, ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  convert hsum.tendsto_atTop_zero using 2 with k; congr 1; ext ω
  rw [histAt_natCast, show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, histAt_natCast]

end Helpers

/-! ### 1. Lyapunov Constants and Functional `(3.1)` -/

section LyapunovConstants

/-- Optimal scaling parameter `λ = √((10(V₁ + V_Υ / ρ) + 4 L² (γ₁² + γ₂²)) / L²)` in `(3.1)`. -/
noncomputable def lyapLambda (L V₁ V_Υ ρ γ₁ γ₂ : ℝ) : ℝ :=
  Real.sqrt ((10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) / L ^ 2)
theorem lyapLambda_def (L V₁ V_Υ ρ γ₁ γ₂ : ℝ) : lyapLambda L V₁ V_Υ ρ γ₁ γ₂ =
    Real.sqrt ((10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) / L ^ 2) := by rfl
/-- Auxiliary weight `Z = (V₁ + V_Υ / ρ) / √(10(V₁ + V_Υ / ρ) + 4 L² (γ₁² + γ₂²)) + ε`. -/
noncomputable def lyapZ (L V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : ℝ :=
  (V₁ + V_Υ / ρ) / Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) + ε
theorem lyapZ_def (L V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε =
    (V₁ + V_Υ / ρ) / Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) + ε := by rfl
/-- Descent constant `κ` in Lemma 4.1 (`(3.1)`). -/
noncomputable def lyapKappa (θ L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : ℝ :=
  (θ - L) / 2 - α₁ - α₂ - Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) - 3 * ε
theorem lyapKappa_def (θ L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) :
    lyapKappa θ L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε = (θ - L) / 2 - α₁ - α₂ -
      Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) - 3 * ε := by rfl
/-- First squared-step weight `C₁` in `(3.1)`. -/
noncomputable def lyapC1 (L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : ℝ :=
  (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) + (α₁ + α₂) / 2 +
    2 * L * (γ₁ ^ 2 + γ₂ ^ 2) / lyapLambda L V₁ V_Υ ρ γ₁ γ₂ + 3 * lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε
theorem lyapC1_def (L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : lyapC1 L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε =
    (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) + (α₁ + α₂) / 2 +
      2 * L * (γ₁ ^ 2 + γ₂ ^ 2) / lyapLambda L V₁ V_Υ ρ γ₁ γ₂ +
      3 * lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε := by rfl
/-- Second squared-step weight `C₂` in `(3.1)`. -/
noncomputable def lyapC2 (L α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : ℝ :=
  (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) + α₂ / 2 +
    2 * L * γ₂ ^ 2 / lyapLambda L V₁ V_Υ ρ γ₁ γ₂ + 2 * lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε
theorem lyapC2_def (L α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : lyapC2 L α₂ V₁ V_Υ ρ γ₁ γ₂ ε =
    (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) + α₂ / 2 +
      2 * L * γ₂ ^ 2 / lyapLambda L V₁ V_Υ ρ γ₁ γ₂ + 2 * lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε := by rfl
/-- Third squared-step weight `C₃` in `(3.1)`. -/
noncomputable def lyapC3 (L V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : ℝ :=
  (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) + lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε
theorem lyapC3_def (L V₁ V_Υ ρ γ₁ γ₂ ε : ℝ) : lyapC3 L V₁ V_Υ ρ γ₁ γ₂ ε =
    (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) + lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε := by rfl
theorem lyapLambda_pos_of_pos {L V₁ V_Υ ρ γ₁ γ₂ : ℝ} (hL : 0 < L)
    (hR : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) :
    0 < lyapLambda L V₁ V_Υ ρ γ₁ γ₂ := by
  rw [lyapLambda_def]; exact Real.sqrt_pos.mpr (div_pos hR (sq_pos_of_pos hL))
theorem mul_lyapLambda_eq_sqrt {L V₁ V_Υ ρ γ₁ γ₂ : ℝ} (hL : 0 < L) :
    L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂ =
      Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) := by
  rw [lyapLambda_def, Real.sqrt_div' _ (sq_nonneg L), Real.sqrt_sq hL.le, mul_div_cancel₀ _ hL.ne']
theorem lyapZ_sub_eq {L V₁ V_Υ ρ γ₁ γ₂ ε : ℝ} (hL : 0 < L) :
    lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε - (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) = ε := by
  rw [lyapZ_def, mul_lyapLambda_eq_sqrt hL]; ring
theorem lyapZ_pos {L V₁ V_Υ ρ γ₁ γ₂ ε : ℝ} (hV₁ : 0 ≤ V₁) (hVΥ : 0 ≤ V_Υ) (hρ : 0 < ρ)
    (hε : 0 < ε) : 0 < lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε := by
  rw [lyapZ_def]; positivity
theorem lyapC_nonneg {L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ} (hL : 0 < L) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hV₁ : 0 ≤ V₁) (hVΥ : 0 ≤ V_Υ) (hρ : 0 < ρ) (hε : 0 ≤ ε) :
    0 ≤ lyapC1 L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε ∧ 0 ≤ lyapC2 L α₂ V₁ V_Υ ρ γ₁ γ₂ ε ∧
      0 ≤ lyapC3 L V₁ V_Υ ρ γ₁ γ₂ ε := by
  have hlam : 0 ≤ lyapLambda L V₁ V_Υ ρ γ₁ γ₂ := by rw [lyapLambda_def]; exact Real.sqrt_nonneg _
  have hZ : 0 ≤ lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε := by rw [lyapZ_def]; positivity
  rw [lyapC1_def, lyapC2_def, lyapC3_def]; exact ⟨by positivity, by positivity, by positivity⟩
/-- Key algebraic simplification in the Lyapunov descent proof. -/
theorem lyapKappa_eq_coeff {θ L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ} (hL : 0 < L)
    (hR : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) :
    -(L * (lyapLambda L V₁ V_Υ ρ γ₁ γ₂ + 1) - θ) / 2 -
        2 * (V₁ + V_Υ / ρ) / (L * lyapLambda L V₁ V_Υ ρ γ₁ γ₂) - α₁ - α₂ -
        2 * L * (γ₁ ^ 2 + γ₂ ^ 2) / lyapLambda L V₁ V_Υ ρ γ₁ γ₂ -
        3 * lyapZ L V₁ V_Υ ρ γ₁ γ₂ ε = lyapKappa θ L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε := by
  have hLlam := mul_lyapLambda_eq_sqrt (V₁ := V₁) (V_Υ := V_Υ) (ρ := ρ) (γ₁ := γ₁) (γ₂ := γ₂) hL
  rw [lyapZ_def, lyapKappa_def, hLlam]
  set S := Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2))
  have hS0 : S ≠ 0 := (Real.sqrt_pos.mpr hR).ne'; have hL0 := hL.ne'
  rw [show lyapLambda L V₁ V_Υ ρ γ₁ γ₂ = S / L by rw [eq_div_iff hL0, mul_comm, hLlam],
    ← sub_eq_zero, show -(L * (S / L + 1) - θ) / 2 - 2 * (V₁ + V_Υ / ρ) / S - α₁ - α₂ -
      2 * L * (γ₁ ^ 2 + γ₂ ^ 2) / (S / L) - 3 * ((V₁ + V_Υ / ρ) / S + ε) -
      ((θ - L) / 2 - α₁ - α₂ - S - 3 * ε) =
      (S ^ 2 - (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2))) / (2 * S) by
      field_simp [hL0, hS0]; ring, Real.sq_sqrt hR.le, sub_self, zero_div]
theorem lyapKappa_pos {θ L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε : ℝ}
    (hθ : L + 2 * α₁ + 2 * α₂ +
      2 * Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2)) + 6 * ε < θ) :
    0 < lyapKappa θ L α₁ α₂ V₁ V_Υ ρ γ₁ γ₂ ε := by rw [lyapKappa_def]; linarith

end LyapunovConstants

section BlockTheory

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey] {Ω : Type*}

/-- The Lyapunov sequence `Ψ_k(ω)` defined in `(3.1)`. -/
noncomputable def lyapunovSeq (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (L : ℝ) (z : ℕ → Ω → BlockSpace Ex Ey) (s : ℕ) (v : ℕ → Fin s → Ω → ℝ)
    (V₁ V_Υ ρ ε : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (P.fullObj (z k ω)).toReal +
    (1 / (L * lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ * ρ)) * vUpsilon s v k ω +
    lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε *
      ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
    lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε *
      ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
    lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε *
      ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2
theorem lyapunovSeq_def (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (L : ℝ) (z : ℕ → Ω → BlockSpace Ex Ey) (s : ℕ) (v : ℕ → Fin s → Ω → ℝ)
    (V₁ V_Υ ρ ε : ℝ) (k : ℕ) (ω : Ω) :
    lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω = (P.fullObj (z k ω)).toReal +
      (1 / (L * lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ * ρ)) * vUpsilon s v k ω +
      lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε *
        ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
      lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε *
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
      lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε *
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2 := by rfl

variable {mΩ : MeasurableSpace Ω} {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule}
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {L : ℝ} {z : ℕ → Ω → BlockSpace Ex Ey}
  {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey} {s : ℕ} {v : ℕ → Fin s → Ω → ℝ} {V₁ V₂ V_Υ ρ ε : ℝ}

private lemma fullObj_ne_top_of_run (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    P.fullObj (z k ω) ≠ ⊤ := by
  rw [StandingAssumptions.fullObj_def, compositeObj_def]
  exact EReal.add_ne_top (EReal.add_ne_top (hrun.f_ne_top k ω) (EReal.coe_ne_top _))
    (hrun.g_ne_top k ω)
private lemma fullObj_toReal_eq (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    (P.fullObj (z k ω)).toReal =
      (P.f (z k ω).fst).toReal + P.fullH (z k ω).fst (z k ω).snd + (P.g (z k ω).snd).toReal := by
  rw [StandingAssumptions.fullObj_def]
  exact compositeObj_toReal (P.f_ne_bot _) (hrun.f_ne_top k ω) (P.g_ne_bot _) (hrun.g_ne_top k ω)

/-- Global lower bound `P.phiLow ≤ lyapunovSeq ... k ω` along any STiBPALM run. -/
theorem phiLow_le_lyapunovSeq (hL : 0 < L) (hV₁ : 0 ≤ V₁) (hVΥ : 0 ≤ V_Υ) (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    P.phiLow ≤ lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω := by
  have hobj : P.phiLow ≤ (P.fullObj (z k ω)).toReal := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal (P.fullObj_bddBelow (z k ω))
      (EReal.coe_ne_bot _) (fullObj_ne_top_of_run hrun k ω)
  have hlam : 0 ≤ lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ := by
    rw [lyapLambda_def]; exact Real.sqrt_nonneg _
  have ⟨hC1, hC2, hC3⟩ := lyapC_nonneg (γ₁ := sched.γ₁) (γ₂ := sched.γ₂)
    hL sched.α₁_nonneg sched.α₂_nonneg hV₁ hVΥ hρ hε
  have hv := vUpsilon_nonneg s v k ω; rw [lyapunovSeq_def]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg hobj (by positivity)) (by positivity)) (by positivity)) (by positivity)
/-- Strong adaptedness of `k ↦ (P.fullObj (z k ω)).toReal` to `ℱ` along any STiBPALM run. -/
theorem adapted_fullObj_toReal (hrun : IsSTiBPALMRun P sched ℱ z estX estY) :
    StronglyAdapted ℱ (fun k ω ↦ (P.fullObj (z k ω)).toReal) := fun k ↦ by
  change StronglyMeasurable[ℱ k] (fun ω ↦ (P.fullObj (z k ω)).toReal)
  rw [show (fun ω ↦ (P.fullObj (z k ω)).toReal) = _ from funext fun ω ↦ fullObj_toReal_eq hrun k ω]
  exact ((sm_lsc_comp P.f_lsc (hrun.adapted_fst k)).add
    (P.contDiff_fullH.continuous.comp_stronglyMeasurable (hrun.adapted_z k))).add
    (sm_lsc_comp P.g_lsc (hrun.adapted_snd k))
/-- Strong adaptedness of `lyapunovSeq` to `ℱ`. -/
theorem adapted_lyapunovSeq (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) :
    StronglyAdapted ℱ (lyapunovSeq P sched L z s v V₁ V_Υ ρ ε) := fun k ↦ by
  have hsm := sm_histAt_diff_sq hrun.adapted_z k
  have h1 := hsm 0 1; have h2 := hsm 1 2; have h3 := hsm 2 3
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  change StronglyMeasurable[ℱ k] (lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k)
  rw [show lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k = _ from funext fun _ ↦ lyapunovSeq_def ..]
  exact ((((adapted_fullObj_toReal hrun k).add ((hvr.adapted_vUpsilon k).const_mul _)).add
    (h1.const_mul _)).add (h2.const_mul _)).add (h3.const_mul _)
/-- `μ`-integrability of `lyapunovSeq ... k`. -/
theorem integrable_lyapunovSeq
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (k : ℕ) :
    Integrable (lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k) μ := by
  rw [show lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k = _ from funext fun _ ↦ lyapunovSeq_def ..]
  exact ((((hobj_int k).add ((hvr.integrable_vUpsilon k).const_mul _)).add
    ((int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq k).const_mul _)).add
    ((int_histAt_sq_sub hvr.integrable_diff_sq k 1 2 (by norm_num)).const_mul _)).add
    ((int_histAt_sq_sub hvr.integrable_diff_sq k 2 3 (by norm_num)).const_mul _)

/-! ### 2. Lemma 4.1 (`ℓ²`-Summability and Lyapunov Descent) -/

private lemma isMinOn_inertial_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → EReal} {ϕ : E → ℝ} {fObj : E → EReal} {x d u w xOpt : E} {a₁ a₂ : ℝ}
    (hmin : IsMinOn fObj Set.univ xOpt)
    (hs : ∀ v, inertialBregmanSubObj G ϕ x d u w a₁ a₂ v = fObj v + ((-⟪d, x⟫ : ℝ) : EReal)) :
    IsMinOn (inertialBregmanSubObj G ϕ x d u w a₁ a₂) Set.univ xOpt := fun v _ ↦ by
  change inertialBregmanSubObj _ _ _ _ _ _ _ _ xOpt ≤ inertialBregmanSubObj _ _ _ _ _ _ _ _ v
  rw [hs xOpt, hs v]; exact add_le_add (hmin (Set.mem_univ v)) le_rfl
private lemma isMinOn_inertial_x {xSeq : ℕ → Ex} {dX xOpt : Ex} {k : ℕ}
    (hmin : IsMinOn (stibpalmXObj P sched xSeq dX k) Set.univ xOpt) :
    IsMinOn (inertialBregmanSubObj P.f P.ϕ₁ (xSeq k) dX (histAt xSeq ((k : ℤ) - 1) - xSeq k)
      (histAt xSeq ((k : ℤ) - 2) - histAt xSeq ((k : ℤ) - 1))
      (sched.α₁seq k) (sched.α₂seq k)) Set.univ xOpt := isMinOn_inertial_shift hmin fun w ↦ by
  rw [inertialBregmanSubObj_apply, stibpalmXObj_def, add_assoc (P.f w), ← EReal.coe_add]
  congr 2; rw [inner_sub_right, real_inner_comm dX w]; ring
private lemma isMinOn_inertial_y {ySeq : ℕ → Ey} {dY yOpt : Ey} {k : ℕ}
    (hmin : IsMinOn (stibpalmYObj P sched ySeq dY k) Set.univ yOpt) :
    IsMinOn (inertialBregmanSubObj P.g P.ϕ₂ (ySeq k) dY (histAt ySeq ((k : ℤ) - 1) - ySeq k)
      (histAt ySeq ((k : ℤ) - 2) - histAt ySeq ((k : ℤ) - 1))
      (sched.β₁seq k) (sched.β₂seq k)) Set.univ yOpt := isMinOn_inertial_shift hmin fun w ↦ by
  rw [inertialBregmanSubObj_apply, stibpalmYObj_def, add_assoc (P.g w), ← EReal.coe_add]
  congr 2; rw [inner_sub_right, real_inner_comm dY w]; ring
private lemma block_descent_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {gradF : E → E} {G : E → EReal} {ϕ : E → ℝ}
    {L θ lam a1 a2 a1max a2max g1 g2 : ℝ} {seq : ℕ → E} {d ext : E} {k : ℕ}
    (hgrad : ∀ p, HasGradientAt F (gradF p) p) (hlip : ∀ p q, ‖gradF p - gradF q‖ ≤ L * ‖p - q‖)
    (hL : 0 < L) (hlam : 0 < lam) (hϕ : StrongConvexOn Set.univ θ ϕ)
    (hdiff : DifferentiableAt ℝ ϕ (seq k)) (hkp1 : seq (k + 1) ∈ effDom G) (hk : seq k ∈ effDom G)
    (hmin : IsMinOn (inertialBregmanSubObj G ϕ (seq k) d (histAt seq ((k : ℤ) - 1) - seq k)
      (histAt seq ((k : ℤ) - 2) - histAt seq ((k : ℤ) - 1)) a1 a2) Set.univ (seq (k + 1)))
    (ha1 : a1 ∈ Set.Icc 0 a1max) (ha2 : a2 ∈ Set.Icc 0 a2max)
    (hext : ‖ext - seq k‖ ^ 2 ≤ 2 * g1 ^ 2 * ‖seq k - histAt seq ((k : ℤ) - 1)‖ ^ 2 +
      2 * g2 ^ 2 * ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖ ^ 2) :
    F (seq (k + 1)) + (G (seq (k + 1))).toReal ≤
      F (seq k) + (G (seq k)).toReal + (1 / (L * lam)) * ‖d - gradF ext‖ ^ 2 +
        (2 * L * g1 ^ 2 / lam + a1max / 2) * ‖seq k - histAt seq ((k : ℤ) - 1)‖ ^ 2 +
        (2 * L * g2 ^ 2 / lam + a2max / 2) *
          ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖ ^ 2 +
        ((L * (lam + 1) - θ) / 2 + (a1max + a2max) / 2) * ‖seq (k + 1) - seq k‖ ^ 2 := by
  have hdec := bregman_sufficient_decrease hgrad hlip hL hlam hϕ hdiff hkp1 hk hmin
  have herr : 1 / (2 * L * lam) * ‖d - gradF (seq k)‖ ^ 2 ≤
      1 / (L * lam) * ‖d - gradF ext‖ ^ 2 +
        2 * L * g1 ^ 2 / lam * ‖seq k - histAt seq ((k : ℤ) - 1)‖ ^ 2 +
        2 * L * g2 ^ 2 / lam * ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖ ^ 2 := by
    have h1 := norm_add_le (d - gradF ext) (gradF ext - gradF (seq k))
    rw [sub_add_sub_cancel] at h1
    have hl2 := pow_le_pow_left₀ (norm_nonneg _) (hlip ext (seq k)) 2; rw [mul_pow] at hl2
    have hcomb : ‖d - gradF (seq k)‖ ^ 2 ≤ 2 * ‖d - gradF ext‖ ^ 2 +
        4 * L ^ 2 * g1 ^ 2 * ‖seq k - histAt seq ((k : ℤ) - 1)‖ ^ 2 +
        4 * L ^ 2 * g2 ^ 2 * ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
        sq_nonneg (‖d - gradF ext‖ - ‖gradF ext - gradF (seq k)‖), sq_nonneg L]
    have heq : 1 / (2 * L * lam) * (2 * ‖d - gradF ext‖ ^ 2 +
        4 * L ^ 2 * g1 ^ 2 * ‖seq k - histAt seq ((k : ℤ) - 1)‖ ^ 2 +
        4 * L ^ 2 * g2 ^ 2 * ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖ ^ 2) =
        1 / (L * lam) * ‖d - gradF ext‖ ^ 2 +
          2 * L * g1 ^ 2 / lam * ‖seq k - histAt seq ((k : ℤ) - 1)‖ ^ 2 +
          2 * L * g2 ^ 2 / lam * ‖histAt seq ((k : ℤ) - 1) - histAt seq ((k : ℤ) - 2)‖ ^ 2 := by
      field_simp [hL.ne', hlam.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (2 * L * lam))]
  have hip : ∀ {c cmax : ℝ} (hc : c ∈ Set.Icc 0 cmax) (u v : E),
      c * ⟪u, v⟫ ≤ cmax / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun hc u v ↦ by
    nlinarith [mul_le_mul_of_nonneg_left (show ⟪u, v⟫ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) by
      nlinarith [real_inner_le_norm u v, sq_nonneg (‖u‖ - ‖v‖)]) hc.1, hc.2, sq_nonneg ‖u‖,
      sq_nonneg ‖v‖]
  have h1 := hip ha1 (seq k - seq (k + 1)) (histAt seq ((k : ℤ) - 1) - seq k)
  have h2 := hip ha2 (seq k - seq (k + 1)) (histAt seq ((k : ℤ) - 2) - histAt seq ((k : ℤ) - 1))
  rw [norm_sub_rev (seq k) (seq (k + 1))] at hdec h1 h2
  rw [norm_sub_rev (histAt seq ((k : ℤ) - 1)) (seq k)] at h1
  rw [norm_sub_rev (histAt seq ((k : ℤ) - 2)) (histAt seq ((k : ℤ) - 1))] at h2; linarith

/-- One-step `x`-block sufficient decrease inequality `(3.3)`. -/
theorem block_x_descent {lam : ℝ} (hass41 : Assumption41 P z L) (hlam : 0 < lam)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    let xSeq : ℕ → Ex := fun m ↦ (z m ω).fst
    let yk : Ey := (z k ω).snd
    let uk : Ex := extrapX sched xSeq k
    P.fullH (xSeq (k + 1)) yk + (P.f (xSeq (k + 1))).toReal ≤
      P.fullH (xSeq k) yk + (P.f (xSeq k)).toReal +
        (1 / (L * lam)) * ‖estX k ω - P.fullGradHX uk yk‖ ^ 2 +
        (2 * L * (sched.γ₁seq k) ^ 2 / lam + sched.α₁ / 2) *
          ‖xSeq k - histAt xSeq ((k : ℤ) - 1)‖ ^ 2 +
        (2 * L * (sched.γ₂seq k) ^ 2 / lam + sched.α₂ / 2) *
          ‖histAt xSeq ((k : ℤ) - 1) - histAt xSeq ((k : ℤ) - 2)‖ ^ 2 +
        ((L * (lam + 1) - P.θ₁) / 2 + (sched.α₁ + sched.α₂) / 2) *
          ‖xSeq (k + 1) - xSeq k‖ ^ 2 :=
  block_descent_aux (fun p ↦ P.hasGradientAt_fullH_fst p (z k ω).snd)
    (fun p q ↦ (P.lip_fullGradHX (z k ω).snd p q).trans
      (mul_le_mul_of_nonneg_right (hass41.lip_le k ω).1 (norm_nonneg _)))
    hass41.L_pos hlam P.strongConvex_ϕ₁ (P.hasGradientAt_ϕ₁ (z k ω).fst).differentiableAt
    (mem_effDom_iff.mpr ⟨P.f_ne_bot _, hrun.f_ne_top (k + 1) ω⟩)
    (mem_effDom_iff.mpr ⟨P.f_ne_bot _, hrun.f_ne_top k ω⟩)
    (isMinOn_inertial_x (hrun.x_opt k ω)) (sched.α₁seq_mem k) (sched.α₂seq_mem k)
    (norm_extrapX_sub_sq_le_seq sched (fun m ↦ (z m ω).fst) k)
/-- One-step `y`-block sufficient decrease inequality `(3.4)`. -/
theorem block_y_descent {lam : ℝ} (hass41 : Assumption41 P z L) (hlam : 0 < lam)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    let ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
    let xkp1 : Ex := (z (k + 1) ω).fst
    let vk : Ey := extrapY sched ySeq k
    P.fullH xkp1 (ySeq (k + 1)) + (P.g (ySeq (k + 1))).toReal ≤
      P.fullH xkp1 (ySeq k) + (P.g (ySeq k)).toReal +
        (1 / (L * lam)) * ‖estY k ω - P.fullGradHY xkp1 vk‖ ^ 2 +
        (2 * L * (sched.μ₁seq k) ^ 2 / lam + sched.α₁ / 2) *
          ‖ySeq k - histAt ySeq ((k : ℤ) - 1)‖ ^ 2 +
        (2 * L * (sched.μ₂seq k) ^ 2 / lam + sched.α₂ / 2) *
          ‖histAt ySeq ((k : ℤ) - 1) - histAt ySeq ((k : ℤ) - 2)‖ ^ 2 +
        ((L * (lam + 1) - P.θ₂) / 2 + (sched.α₁ + sched.α₂) / 2) *
          ‖ySeq (k + 1) - ySeq k‖ ^ 2 :=
  block_descent_aux (fun p ↦ P.hasGradientAt_fullH_snd (z (k + 1) ω).fst p)
    (fun p q ↦ (P.lip_fullGradHY (z (k + 1) ω).fst p q).trans
      (mul_le_mul_of_nonneg_right (hass41.lip_le k ω).2.2 (norm_nonneg _)))
    hass41.L_pos hlam P.strongConvex_ϕ₂ (P.hasGradientAt_ϕ₂ (z k ω).snd).differentiableAt
    (mem_effDom_iff.mpr ⟨P.g_ne_bot _, hrun.g_ne_top (k + 1) ω⟩)
    (mem_effDom_iff.mpr ⟨P.g_ne_bot _, hrun.g_ne_top k ω⟩)
    (isMinOn_inertial_y (hrun.y_opt k ω)) (sched.β₁seq_mem k) (sched.β₂seq_mem k)
    (norm_extrapY_sub_sq_le_seq sched (fun m ↦ (z m ω).snd) k)
/-- Pointwise one-step objective descent obtained by summing `(3.3)` and `(3.4)`. -/
theorem one_step_obj_descent {lam : ℝ} (hass41 : Assumption41 P z L) (hlam : 0 < lam)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    let θ : ℝ := min P.θ₁ P.θ₂
    (P.fullObj (z (k + 1) ω)).toReal ≤
      (P.fullObj (z k ω)).toReal +
        (1 / (L * lam)) *
          (‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
            ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
              (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2) +
        ((L * (lam + 1) - θ) / 2 + (sched.α₁ + sched.α₂) / 2) * ‖z (k + 1) ω - z k ω‖ ^ 2 +
        (2 * L * sched.γ₁ ^ 2 / lam + sched.α₁ / 2) *
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
        (2 * L * sched.γ₂ ^ 2 / lam + sched.α₂ / 2) *
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 := by
  dsimp only; have hx := block_x_descent hass41 hlam hrun k ω
  have hy := block_y_descent hass41 hlam hrun k ω; dsimp only at hx hy
  have hobj_kp1 := fullObj_toReal_eq hrun (k + 1) ω; have hobj_k := fullObj_toReal_eq hrun k ω
  have hsq : ∀ {s b : ℝ} (c r : ℝ), s ∈ Set.Icc 0 b →
      (2 * L * s ^ 2 / lam + c) * r ^ 2 ≤ (2 * L * b ^ 2 / lam + c) * r ^ 2 := fun c r hs ↦
    mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.1 hs.2 2) (by linarith [hass41.L_pos])) hlam.le) le_rfl) (sq_nonneg r)
  have hth : ∀ {t : ℝ} (r : ℝ), min P.θ₁ P.θ₂ ≤ t → ((L * (lam + 1) - t) / 2 +
      (sched.α₁ + sched.α₂) / 2) * r ^ 2 ≤ ((L * (lam + 1) - min P.θ₁ P.θ₂) / 2 +
      (sched.α₁ + sched.α₂) / 2) * r ^ 2 :=
    fun r ht ↦ mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
  rw [norm_block_sub_sq (z (k + 1) ω) (z k ω), norm_block_sub_sq, norm_block_sub_sq, histAt_natCast]
  simp only [← histAt_fst, ← histAt_snd, mul_add]
  let xSeq : ℕ → Ex := fun m ↦ (z m ω).fst; let ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
  linarith [hth ‖xSeq (k + 1) - xSeq k‖ (min_le_left P.θ₁ P.θ₂),
    hth ‖ySeq (k + 1) - ySeq k‖ (min_le_right P.θ₁ P.θ₂),
    hsq (sched.α₁ / 2) ‖xSeq k - histAt xSeq ((k : ℤ) - 1)‖ (sched.γ₁seq_mem k),
    hsq (sched.α₁ / 2) ‖ySeq k - histAt ySeq ((k : ℤ) - 1)‖ (sched.μ₁seq_mem k),
    hsq (sched.α₂ / 2) ‖histAt xSeq ((k : ℤ) - 1) - histAt xSeq ((k : ℤ) - 2)‖ (sched.γ₂seq_mem k),
    hsq (sched.α₂ / 2) ‖histAt ySeq ((k : ℤ) - 1) - histAt ySeq ((k : ℤ) - 2)‖ (sched.μ₂seq_mem k)]

/-- **Lemma 4.1(i) (`(3.2)`)**: one-step conditional expectation descent of `Ψ_k`. -/
theorem lyapunov_condExp_descent [IsFiniteMeasure μ] (hass41 : Assumption41 P z L)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ)
    (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) (k : ℕ) :
    let Ψ := lyapunovSeq P sched L z s v V₁ V_Υ ρ ε
    let κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
    let Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
    μ[fun ω ↦ Ψ (k + 1) ω + κ * ‖z (k + 1) ω - z k ω‖ ^ 2 +
        ε * ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
        ε * ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
        Z * ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2 |
      ℱ k] ≤ᵐ[μ] Ψ k := by
  dsimp only
  set lam := lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂; set Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₁ := lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₂ := lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₃ := lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε; set θ := min P.θ₁ P.θ₂
  have hL : 0 < L := hass41.L_pos; have hlam : 0 < lam := lyapLambda_pos_of_pos hL hR_pos
  have hρ : 0 < ρ := hvr.ρ_mem.1; have hm := ℱ.le k
  set fObj : ℕ → Ω → ℝ := fun m ω ↦ (P.fullObj (z m ω)).toReal
  set fErr : Ω → ℝ := fun ω ↦
    ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2
  set d0 : Ω → ℝ := fun ω ↦ ‖z (k + 1) ω - z k ω‖ ^ 2; set d1 : Ω → ℝ := fun ω ↦ ‖hDiff z k ω‖ ^ 2
  set d2 : Ω → ℝ := fun ω ↦ ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) -
    histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2
  set d3 : Ω → ℝ := fun ω ↦ ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) -
    histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2
  have hfErr := hvr.integrable_err_sq k; have hd0 := hvr.integrable_diff_sq k
  have hd1 : Integrable d1 μ := int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq k
  have hd2 : Integrable d2 μ := int_histAt_sq_sub hvr.integrable_diff_sq k 1 2 (by norm_num)
  have hd3 : Integrable d3 μ := int_histAt_sq_sub hvr.integrable_diff_sq k 2 3 (by norm_num)
  set lhsFun : Ω → ℝ := fun ω ↦
    lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k + 1) ω + κ * d0 ω + ε * d1 ω + ε * d2 ω + Z * d3 ω
  have hlhs_eq : lhsFun = fun ω ↦ fObj (k + 1) ω + (1 / (L * lam * ρ)) * vUpsilon s v (k + 1) ω +
      (C₁ + κ) * d0 ω + (C₂ + ε) * d1 ω + (C₃ + ε) * d2 ω + Z * d3 ω := by
    ext ω; dsimp only [lhsFun]
    rw [lyapunovSeq_def, histAt_natCast, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega,
      show ((k + 1 : ℕ) : ℤ) - 3 = (k : ℤ) - 2 by omega]
    simp only [fObj, d0, d1, d2, hDiff, lam, C₁, C₂, C₃, histAt_natCast]; ring
  have hsm := sm_histAt_diff_sq hrun.adapted_z k
  have hce_fObjk : μ[fObj k | ℱ k] = fObj k :=
    condExp_of_stronglyMeasurable hm (adapted_fullObj_toReal hrun k) (hobj_int k)
  have hce_d1 : μ[d1 | ℱ k] = d1 := condExp_of_stronglyMeasurable hm
    (by simpa only [d1, hDiff, Nat.cast_zero, sub_zero, Nat.cast_one] using hsm 0 1) hd1
  have hce_d2 : μ[d2 | ℱ k] = d2 := condExp_of_stronglyMeasurable hm
    (by simpa only [d2, Nat.cast_one, Nat.cast_ofNat] using hsm 1 2) hd2
  have hce_d3 : μ[d3 | ℱ k] = d3 := condExp_of_stronglyMeasurable hm
    (by simpa only [d3, Nat.cast_ofNat] using hsm 2 3) hd3
  have hce_lhs : μ[lhsFun | ℱ k] =ᵐ[μ] fun ω ↦
      μ[fObj (k + 1) | ℱ k] ω + (1 / (L * lam * ρ)) * μ[vUpsilon s v (k + 1) | ℱ k] ω +
        (C₁ + κ) * μ[d0 | ℱ k] ω + (C₂ + ε) * d1 ω + (C₃ + ε) * d2 ω + Z * d3 ω := by
    rw [hlhs_eq]; have hu := hvr.integrable_vUpsilon (k + 1)
    have i3 := int_add (int_add (int_add (hobj_int (k + 1)) (hu.const_mul (1 / (L * lam * ρ))))
      (hd0.const_mul (C₁ + κ))) (hd1.const_mul (C₂ + ε))
    filter_upwards [condExp_add_cmul (m := ℱ k) Z (int_add i3 (hd2.const_mul (C₃ + ε))) hd3,
      condExp_add_cmul (m := ℱ k) (C₃ + ε) i3 hd2, condExp_lin4 (m := ℱ k) (1 / (L * lam * ρ))
        (C₁ + κ) (C₂ + ε) (hobj_int (k + 1)) hu hd0 hd1] with ω h6 h5 h4
    rw [hce_d1] at h4; rw [hce_d2] at h5; rw [hce_d3] at h6; linarith
  set a0 := (L * (lam + 1) - θ) / 2 + (sched.α₁ + sched.α₂) / 2
  set a1 := 2 * L * sched.γ₁ ^ 2 / lam + sched.α₁ / 2
  set a2 := 2 * L * sched.γ₂ ^ 2 / lam + sched.α₂ / 2
  have hce_obj : μ[fObj (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ fObj k ω +
      (1 / (L * lam)) * μ[fErr | ℱ k] ω + a0 * μ[d0 | ℱ k] ω + a1 * d1 ω + a2 * d2 ω := by
    have i3 := int_add (int_add (int_add (hobj_int k) (hfErr.const_mul (1 / (L * lam))))
      (hd0.const_mul a0)) (hd1.const_mul a1)
    filter_upwards [condExp_mono (m := ℱ k) (hobj_int (k + 1)) (int_add i3 (hd2.const_mul a2))
      (ae_of_all _ fun ω ↦ one_step_obj_descent hass41 hlam hrun k ω),
      condExp_add_cmul (m := ℱ k) a2 i3 hd2,
      condExp_lin4 (m := ℱ k) (1 / (L * lam)) a0 a1 (hobj_int k) hfErr hd0 hd1] with ω hle h5 h4
    rw [hce_fObjk, hce_d1] at h4; rw [hce_d2] at h5; linarith
  set W := (V₁ + V_Υ / ρ) / (L * lam)
  have hκ_id : -(L * (lam + 1) - θ) / 2 - 2 * W - sched.α₁ - sched.α₂ -
      2 * L * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / lam - 3 * Z = κ := by
    dsimp only [W]; rw [← mul_div_assoc]; exact lyapKappa_eq_coeff hL hR_pos
  have hZ_id : Z - W = ε := lyapZ_sub_eq hL; have hC3_eq : C₃ = W + Z := lyapC3_def ..
  have hC1_eq : C₁ = W + (sched.α₁ + sched.α₂) / 2 +
      2 * L * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / lam + 3 * Z := lyapC1_def ..
  have hC2_eq : C₂ = W + sched.α₂ / 2 + 2 * L * sched.γ₂ ^ 2 / lam + 2 * Z := lyapC2_def ..
  have hcv : 1 / (L * lam) + (1 / (L * lam * ρ)) * (1 - ρ) = 1 / (L * lam * ρ) := by
    field_simp [hL.ne', hlam.ne', hρ.ne']; ring
  have hcV : 1 / (L * lam) * V₁ + 1 / (L * lam * ρ) * V_Υ = W := by
    dsimp only [W]; field_simp [hL.ne', hlam.ne', hρ.ne']
  have h0_zero : a0 + C₁ + κ + W = 0 := by dsimp only [a0]; rw [hC1_eq, ← hκ_id]; ring
  have h1_eq : a1 + C₂ + ε + W = C₁ := by dsimp only [a1]; rw [hC1_eq, hC2_eq, ← hZ_id]; ring
  have h2_eq : a2 + C₃ + ε + W = C₂ := by dsimp only [a2]; rw [hC2_eq, hC3_eq, ← hZ_id]; ring
  filter_upwards [hce_lhs, hce_obj, hvr.mse_bound k, hvr.geom_decay k] with ω hlhs hobj hmse hgeom
  rw [lyapunovSeq_def]
  have hstep : μ[lhsFun | ℱ k] ω ≤
      fObj k ω + (1 / (L * lam) + (1 / (L * lam * ρ)) * (1 - ρ)) * vUpsilon s v k ω +
        (a0 + C₁ + κ + (1 / (L * lam) * V₁ + 1 / (L * lam * ρ) * V_Υ)) * μ[d0 | ℱ k] ω +
        (a1 + C₂ + ε + (1 / (L * lam) * V₁ + 1 / (L * lam * ρ) * V_Υ)) * d1 ω +
        (a2 + C₃ + ε + (1 / (L * lam) * V₁ + 1 / (L * lam * ρ) * V_Υ)) * d2 ω +
        (Z + (1 / (L * lam) * V₁ + 1 / (L * lam * ρ) * V_Υ)) * d3 ω := by
    linarith [mul_le_mul_of_nonneg_left hmse (by positivity : 0 ≤ 1 / (L * lam)),
      mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 1 / (L * lam * ρ))]
  rwa [hcv, hcV, h0_zero, zero_mul, add_zero, h1_eq, h2_eq, add_comm Z W, ← hC3_eq] at hstep
/-- Telescoped finite-horizon expectation bound `(3.8)` of Lemma 4.1(ii). -/
theorem lyapunov_telescope_bound [IsProbabilityMeasure μ] (hass41 : Assumption41 P z L)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (hε : 0 < ε)
    (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) (T : ℕ) :
    let Ψ := lyapunovSeq P sched L z s v V₁ V_Υ ρ ε
    let κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
    let Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
    κ * ∑ k ∈ Finset.range T, ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ +
      ε * ∑ k ∈ Finset.range T,
        ∫ ω, ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 ∂μ +
      ε * ∑ k ∈ Finset.range T,
        ∫ ω, ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) -
          histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 ∂μ +
      Z * ∑ k ∈ Finset.range T,
        ∫ ω, ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) -
          histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2 ∂μ ≤
      (∫ ω, Ψ 0 ω ∂μ) - P.phiLow := by
  dsimp only
  set Ψ := lyapunovSeq P sched L z s v V₁ V_Υ ρ ε; set Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  have hΨ_int := integrable_lyapunovSeq (L := L) (ε := ε) hvr hobj_int
  have hsum : (∫ ω, Ψ T ω ∂μ) + κ * ∑ k ∈ Finset.range T, ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ +
      ε * ∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z k ω‖ ^ 2 ∂μ +
      ε * ∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 ∂μ +
      Z * ∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2 ∂μ ≤ ∫ ω, Ψ 0 ω ∂μ := by
    induction T with
    | zero => simp
    | succ N ih =>
      have hle := integral_mono_ae integrable_condExp (hΨ_int N)
        (lyapunov_condExp_descent (ε := ε) hass41 hrun hvr hobj_int hR_pos N)
      have i1 := (hvr.integrable_diff_sq N).const_mul κ
      have i2 := (int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq N).const_mul ε
      have i3 := (int_histAt_sq_sub hvr.integrable_diff_sq N 1 2 (by norm_num)).const_mul ε
      have i4 := (int_histAt_sq_sub hvr.integrable_diff_sq N 2 3 (by norm_num)).const_mul Z
      rw [integral_condExp (ℱ.le N),
        integral_add (int_add (int_add (int_add (hΨ_int (N + 1)) i1) i2) i3) i4,
        integral_add_4 (hΨ_int (N + 1)) i1 i2 i3, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul] at hle
      simp only [Finset.sum_range_succ, mul_add, hDiff, sub_sub, one_add_one_eq_two,
        show (2 : ℤ) + 1 = 3 by norm_num] at ih ⊢; linarith
  have hlow : P.phiLow ≤ ∫ ω, Ψ T ω ∂μ := by
    simpa using integral_mono (integrable_const P.phiLow) (hΨ_int T) fun ω ↦
      phiLow_le_lyapunovSeq hass41.L_pos hvr.V₁_nonneg hvr.V_Υ_nonneg hvr.ρ_mem.1 hε.le hrun T ω
  simp only [hDiff, sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num] at hsum; linarith
/-- **Lemma 4.1(ii)**: summability of `k ↦ 𝔼 ‖z_{k+1} - z_k‖²` and its block decomposition. -/
theorem lyapunov_summable_diff_sq [IsProbabilityMeasure μ] (hass41 : Assumption41 P z L)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (hε : 0 < ε)
    (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
    (hθ : L + 2 * sched.α₁ + 2 * sched.α₂ +
      2 * Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) + 6 * ε <
      min P.θ₁ P.θ₂) :
    Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) ∧
      Summable (fun k ↦ ∫ ω, (‖(z (k + 1) ω).fst - (z k ω).fst‖ ^ 2 +
          ‖(z (k + 1) ω).snd - (z k ω).snd‖ ^ 2) ∂μ) ∧
      (∑' k, ∫ ω, (‖(z (k + 1) ω).fst - (z k ω).fst‖ ^ 2 +
          ‖(z (k + 1) ω).snd - (z k ω).snd‖ ^ 2) ∂μ) =
        ∑' k, ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ := by
  have hκ := lyapKappa_pos hθ
  have hZ := lyapZ_pos (L := L) (γ₁ := sched.γ₁) (γ₂ := sched.γ₂)
    hvr.V₁_nonneg hvr.V_Υ_nonneg hvr.ρ_mem.1 hε
  have hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) := by
    refine summable_of_sum_range_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (c := ((∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε 0 ω ∂μ) - P.phiLow) /
        lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε) fun T ↦ ?_
    rw [le_div_iff₀' hκ]
    have ht := lyapunov_telescope_bound hass41 hrun hvr hobj_int hε hR_pos T
    have hnn : ∀ (c : ℝ) (a b : ℤ), 0 ≤ c → 0 ≤ c * ∑ k ∈ Finset.range T,
        ∫ ω, ‖histAt (fun m ↦ z m ω) ((k : ℤ) - a) - histAt (fun m ↦ z m ω) ((k : ℤ) - b)‖ ^ 2 ∂μ :=
      fun _ _ _ hc ↦ mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have h1 := hnn ε 0 1 hε.le; simp only [sub_zero] at h1
    linarith [h1, hnn ε 1 2 hε.le, hnn _ 2 3 hZ.le]
  have heq : (fun k ↦ ∫ ω, (‖(z (k + 1) ω).fst - (z k ω).fst‖ ^ 2 +
      ‖(z (k + 1) ω).snd - (z k ω).snd‖ ^ 2) ∂μ) = fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ :=
    funext fun k ↦ by congr 1; ext ω; exact (norm_block_sub_sq _ _).symm
  exact ⟨hsum, heq ▸ hsum, by rw [heq]⟩
private lemma integral_le_of_condExp_tail [IsFiniteMeasure μ]
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    {f : Ω → ℝ} {c₁ c₂ : ℝ} {k : ℕ}
    (hb : μ[f | ℱ k] ≤ᵐ[μ] fun ω ↦ c₁ * vUpsilon s v k ω +
      c₂ * (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
        ‖hDiff z k ω‖ ^ 2 + ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 + ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2)) :
    ∫ ω, f ω ∂μ ≤ c₁ * (∫ ω, vUpsilon s v k ω ∂μ) + c₂ * ((∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) +
      (∫ ω, ‖hDiff z k ω‖ ^ 2 ∂μ) + (∫ ω, ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 ∂μ) +
      ∫ ω, ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2 ∂μ) := by
  have hd := int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq
  have hti : Integrable (fun ω ↦ μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
      ‖hDiff z k ω‖ ^ 2 + ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 + ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2) μ :=
    int_add (int_add (int_add integrable_condExp (hd k)) (hd ((k : ℤ) - 1))) (hd ((k : ℤ) - 2))
  have hle := integral_mono_ae integrable_condExp
    (int_add ((hvr.integrable_vUpsilon k).const_mul c₁) (hti.const_mul c₂)) hb
  rwa [integral_condExp (ℱ.le k), integral_add ((hvr.integrable_vUpsilon k).const_mul _)
    (hti.const_mul _), integral_const_mul, integral_const_mul,
    integral_tail_eq hvr.integrable_diff_sq k] at hle
/-- Downstream helper: geometric decay `(2.3)` and summability of `𝔼 ‖z_{k+1} - z_k‖²` imply
summability of `k ↦ 𝔼 Υ_k`. -/
theorem summable_integral_vUpsilon [IsFiniteMeasure μ]
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) :
    Summable (fun k ↦ ∫ ω, vUpsilon s v k ω ∂μ) := by
  refine summable_of_sum_range_le (fun k ↦ integral_nonneg fun ω ↦ vUpsilon_nonneg s v k ω)
    (c := ((∫ ω, vUpsilon s v 0 ω ∂μ) +
      4 * V_Υ * ∑' m, ∫ ω, ‖z (m + 1) ω - z m ω‖ ^ 2 ∂μ) / ρ) fun T ↦ ?_
  rw [le_div_iff₀' hvr.ρ_mem.1]
  have htel : (∫ ω, vUpsilon s v T ω ∂μ) + ρ * ∑ k ∈ Finset.range T, ∫ ω, vUpsilon s v k ω ∂μ ≤
      (∫ ω, vUpsilon s v 0 ω ∂μ) + V_Υ * ((∑ k ∈ Finset.range T,
        ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) + (∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z k ω‖ ^ 2 ∂μ) +
        (∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z ((k : ℤ) - 1) ω‖ ^ 2 ∂μ) +
        ∑ k ∈ Finset.range T, ∫ ω, ‖hDiff z ((k : ℤ) - 2) ω‖ ^ 2 ∂μ) := by
    induction T with
    | zero => simp
    | succ N ih =>
      have hle := integral_le_of_condExp_tail hvr (c₁ := 1 - ρ) (c₂ := V_Υ) (k := N) (by
        simpa only [hDiff, sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num] using
          hvr.geom_decay N)
      simp only [Finset.sum_range_succ, mul_add]; linarith
  nlinarith [sum_range_tail_le hsum T, hvr.V_Υ_nonneg,
    (show 0 ≤ ∫ ω, vUpsilon s v T ω ∂μ from integral_nonneg fun ω ↦ vUpsilon_nonneg s v T ω)]
/-- Downstream helper: MSE bound `(2.1)` and summability of `𝔼 ‖z_{k+1} - z_k‖²` imply
summability of the expected squared gradient-estimation error. -/
theorem summable_integral_err_sq [IsFiniteMeasure μ]
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) :
    Summable (fun k ↦
      ∫ ω, (‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
        ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
          (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2) ∂μ) := by
  have hΥ := summable_integral_vUpsilon hvr hsum
  refine summable_of_sum_range_le
    (fun _ ↦ integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (c := (∑' m, ∫ ω, vUpsilon s v m ω ∂μ) +
      4 * V₁ * ∑' m, ∫ ω, ‖z (m + 1) ω - z m ω‖ ^ 2 ∂μ) fun T ↦ ?_
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦ by
    simpa only [one_mul] using integral_le_of_condExp_tail hvr (c₁ := 1) (c₂ := V₁) (k := k) (by
      simpa only [one_mul, hDiff, sub_sub, one_add_one_eq_two,
        show (2 : ℤ) + 1 = 3 by norm_num] using hvr.mse_bound k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hU := hΥ.sum_le_tsum (Finset.range T) fun _ _ ↦ integral_nonneg fun _ ↦ vUpsilon_nonneg ..
  nlinarith [sum_range_tail_le hsum T, hvr.V₁_nonneg]

/-! ### 3. Lemma 4.2 (Subgradient Membership and Conditional Norm Bound) -/

/-- First-block limiting subgradient vector `A_x^{k+1}(ω)` at `z_{k+1}(ω)` (Lemma 4.2). -/
noncomputable def subgradX (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (k : ℕ) (ω : Ω) : Ex :=
  P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd - estX k ω +
    P.gradPhi₁ (z k ω).fst - P.gradPhi₁ (z (k + 1) ω).fst +
    sched.α₁seq k • ((z k ω).fst - histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 1)) +
    sched.α₂seq k •
      (histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 1) - histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 2))
theorem subgradX_def (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (k : ℕ) (ω : Ω) :
    subgradX P sched z estX k ω = P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd - estX k ω +
      P.gradPhi₁ (z k ω).fst - P.gradPhi₁ (z (k + 1) ω).fst +
      sched.α₁seq k • ((z k ω).fst - histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 1)) +
      sched.α₂seq k • (histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 1) -
        histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 2)) := by rfl
/-- Second-block limiting subgradient vector `A_y^{k+1}(ω)` at `z_{k+1}(ω)` (Lemma 4.2). -/
noncomputable def subgradY (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estY : ℕ → Ω → Ey) (k : ℕ) (ω : Ω) : Ey :=
  P.fullGradHY (z (k + 1) ω).fst (z (k + 1) ω).snd - estY k ω +
    P.gradPhi₂ (z k ω).snd - P.gradPhi₂ (z (k + 1) ω).snd +
    sched.β₁seq k • ((z k ω).snd - histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1)) +
    sched.β₂seq k •
      (histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1) - histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 2))
theorem subgradY_def (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estY : ℕ → Ω → Ey) (k : ℕ) (ω : Ω) :
    subgradY P sched z estY k ω = P.fullGradHY (z (k + 1) ω).fst (z (k + 1) ω).snd - estY k ω +
      P.gradPhi₂ (z k ω).snd - P.gradPhi₂ (z (k + 1) ω).snd +
      sched.β₁seq k • ((z k ω).snd - histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1)) +
      sched.β₂seq k • (histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1) -
        histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 2)) := by rfl
/-- Joint limiting subgradient vector `(A_x^{k+1}(ω), A_y^{k+1}(ω))` in `BlockSpace Ex Ey`. -/
noncomputable def subgradBlock (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey)
    (k : ℕ) (ω : Ω) : BlockSpace Ex Ey :=
  mkBlock (subgradX P sched z estX k ω) (subgradY P sched z estY k ω)
theorem subgradBlock_def (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey)
    (k : ℕ) (ω : Ω) : subgradBlock P sched z estX estY k ω =
      mkBlock (subgradX P sched z estX k ω) (subgradY P sched z estY k ω) := by rfl
/-- Constant `p = 2 * (2 * N + η + N * γ₁ + N * γ₂ + α₁ + α₂) + V₂` in Lemma 4.2 (`(3.9)`). -/
def subgradBoundConst (M L η₁ η₂ γ₁ γ₂ α₁ α₂ V₂ : ℝ) : ℝ :=
  let N := max M L; let η := max η₁ η₂
  2 * (2 * N + η + N * γ₁ + N * γ₂ + α₁ + α₂) + V₂
theorem subgradBoundConst_def (M L η₁ η₂ γ₁ γ₂ α₁ α₂ V₂ : ℝ) :
    subgradBoundConst M L η₁ η₂ γ₁ γ₂ α₁ α₂ V₂ =
      2 * (2 * max M L + max η₁ η₂ + max M L * γ₁ + max M L * γ₂ + α₁ + α₂) + V₂ := by rfl

/-- **Lemma 4.2 (first claim)**: the Riesz dual of `subgradBlock ... k ω` belongs to
`VariationalAnalysis.limitingSubdiff P.fullObj (z (k + 1) ω)`. -/
theorem toDual_subgradBlock_mem_limitingSubdiff
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    InnerProductSpace.toDual ℝ (BlockSpace Ex Ey) (subgradBlock P sched z estX estY k ω) ∈
      VariationalAnalysis.limitingSubdiff P.fullObj (z (k + 1) ω) := by
  set xSeq : ℕ → Ex := fun m ↦ (z m ω).fst; set ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
  have hx := toDual_mem_limitingSubdiff_of_isMinOn_inertialBregmanSubObj
    (mem_effDom_iff.mpr ⟨P.f_ne_bot _, hrun.f_ne_top (k + 1) ω⟩)
    (isMinOn_inertial_x (hrun.x_opt k ω)) P.hasGradientAt_ϕ₁
    (continuous_of_lip' P.η₁_nonneg P.lip_gradPhi₁)
  have hy := toDual_mem_limitingSubdiff_of_isMinOn_inertialBregmanSubObj
    (mem_effDom_iff.mpr ⟨P.g_ne_bot _, hrun.g_ne_top (k + 1) ω⟩)
    (isMinOn_inertial_y (hrun.y_opt k ω)) P.hasGradientAt_ϕ₂
    (continuous_of_lip' P.η₂_nonneg P.lip_gradPhi₂)
  set ξX : Ex := -estX k ω + P.gradPhi₁ (xSeq k) - P.gradPhi₁ (xSeq (k + 1)) -
    sched.α₁seq k • (histAt xSeq ((k : ℤ) - 1) - xSeq k) -
    sched.α₂seq k • (histAt xSeq ((k : ℤ) - 2) - histAt xSeq ((k : ℤ) - 1))
  set ξY : Ey := -estY k ω + P.gradPhi₂ (ySeq k) - P.gradPhi₂ (ySeq (k + 1)) -
    sched.β₁seq k • (histAt ySeq ((k : ℤ) - 1) - ySeq k) -
    sched.β₂seq k • (histAt ySeq ((k : ℤ) - 2) - histAt ySeq ((k : ℤ) - 1))
  let e : BlockSpace Ex Ey ≃L[ℝ] Ex × Ey := WithLp.prodContinuousLinearEquiv 2 ℝ Ex Ey
  set D := InnerProductSpace.toDual ℝ (BlockSpace Ex Ey)
  have hsep := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).mpr
    (VariationalAnalysis.mem_limitingSubdiff_add_prod hx hy)
  have hclm : ((InnerProductSpace.toDual ℝ Ex ξX).comp (.fst ℝ Ex Ey) +
      (InnerProductSpace.toDual ℝ Ey ξY).comp (.snd ℝ Ex Ey)).comp
        (e : BlockSpace Ex Ey →L[ℝ] Ex × Ey) = D (mkBlock ξX ξY) := by
    ext v; simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', toDual_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, mkBlock_fst, mkBlock_snd, e, D]; rfl
  rw [hclm, show ((fun p : Ex × Ey ↦ P.f p.1 + P.g p.2) ∘ e) =
    fun w : BlockSpace Ex Ey ↦ P.f w.fst + P.g w.snd from rfl] at hsep
  rw [show P.fullObj = fun w : BlockSpace Ex Ey ↦ (P.f w.fst + P.g w.snd) +
      (P.fullH w.fst w.snd : EReal) from funext fun w ↦ by
        rw [StandingAssumptions.fullObj_def, compositeObj_def, add_right_comm],
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (P.contDiff_fullH.contDiffAt), (P.hasFDerivAt_fullH (z (k + 1) ω)).fderiv]
  rwa [show D (subgradBlock P sched z estX estY k ω) -
      D (mkBlock (P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd)
        (P.fullGradHY (z (k + 1) ω).fst (z (k + 1) ω).snd)) = D (mkBlock ξX ξY) by
    rw [← map_sub]; congr 1; apply WithLp.ofLp_injective 2; ext
    · simp only [WithLp.ofLp_fst, WithLp.sub_fst, subgradBlock_def, mkBlock_fst, subgradX_def,
        ξX, xSeq, smul_sub]; abel
    · simp only [WithLp.ofLp_snd, WithLp.sub_snd, subgradBlock_def, mkBlock_snd, subgradY_def,
        ξY, ySeq, smul_sub]; abel]
/-- Upper bound `subgradDist P.fullObj (z (k + 1) ω) ≤ ‖subgradBlock ... k ω‖`. -/
theorem subgradDist_le_norm_subgradBlock
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) (ω : Ω) :
    subgradDist P.fullObj (z (k + 1) ω) ≤ ‖subgradBlock P sched z estX estY k ω‖ :=
  subgradDist_le_norm_of_toDual_mem (toDual_subgradBlock_mem_limitingSubdiff hrun k ω)
private lemma norm_subgrad_tri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g1 g2 d gp1 gp2 dx u1 u2 : E} {η a1 a2 a1m a2m : ℝ}
    (hphi : ‖gp1 - gp2‖ ≤ η * ‖dx‖) (ha1 : a1 ∈ Set.Icc 0 a1m) (ha2 : a2 ∈ Set.Icc 0 a2m) :
    ‖g1 - d + gp1 - gp2 + a1 • u1 + a2 • u2‖ ≤
      ‖g1 - g2‖ + ‖d - g2‖ + η * ‖dx‖ + a1m * ‖u1‖ + a2m * ‖u2‖ := by
  rw [show g1 - d + gp1 - gp2 + a1 • u1 + a2 • u2 =
    (g1 - g2) + (g2 - d) + (gp1 - gp2) + a1 • u1 + a2 • u2 by abel]
  have h5 := norm_add5_le (g1 - g2) (g2 - d) (gp1 - gp2) (a1 • u1) (a2 • u2)
  rw [norm_sub_rev g2 d] at h5; linarith [norm_smul_le_of_Icc ha1 u1, norm_smul_le_of_Icc ha2 u2]
/-- Pointwise norm bound `(3.12)` for `subgradX`. -/
theorem norm_subgradX_le {M : ℝ} (hM_nn : 0 ≤ M) {k : ℕ} {ω : Ω}
    (hM : ‖P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd -
        P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ≤
      M * ‖z (k + 1) ω - mkBlock (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖) :
    let xSeq : ℕ → Ex := fun m ↦ (z m ω).fst
    let ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
    let uk : Ex := extrapX sched xSeq k
    ‖subgradX P sched z estX k ω‖ ≤ ‖estX k ω - P.fullGradHX uk (ySeq k)‖ +
        (M + P.η₁) * ‖xSeq (k + 1) - xSeq k‖ + M * ‖ySeq (k + 1) - ySeq k‖ +
        (M * sched.γ₁ + sched.α₁) * ‖xSeq k - histAt xSeq ((k : ℤ) - 1)‖ +
        (M * sched.γ₂ + sched.α₂) *
          ‖histAt xSeq ((k : ℤ) - 1) - histAt xSeq ((k : ℤ) - 2)‖ := by
  dsimp only; set xSeq : ℕ → Ex := fun m ↦ (z m ω).fst; set ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
  set uk : Ex := extrapX sched xSeq k; rw [subgradX_def]
  refine (norm_subgrad_tri (g2 := P.fullGradHX uk (ySeq k))
    (by rw [norm_sub_rev (xSeq (k + 1)) (xSeq k)]; exact P.lip_gradPhi₁ _ _)
    (sched.α₁seq_mem k) (sched.α₂seq_mem k)).trans ?_
  have hblk := norm_block_le_add (z (k + 1) ω - mkBlock uk (ySeq k))
  simp only [WithLp.sub_fst, WithLp.sub_snd, mkBlock_fst, mkBlock_snd] at hblk
  have hxuk := norm_add_le (xSeq (k + 1) - xSeq k) (xSeq k - uk)
  rw [sub_add_sub_cancel, norm_sub_rev (xSeq k) uk] at hxuk
  linarith [hM.trans (mul_le_mul_of_nonneg_left (show ‖z (k + 1) ω - mkBlock uk (ySeq k)‖ ≤
    ‖xSeq (k + 1) - xSeq k‖ + sched.γ₁ * ‖xSeq k - histAt xSeq ((k : ℤ) - 1)‖ +
      sched.γ₂ * ‖histAt xSeq ((k : ℤ) - 1) - histAt xSeq ((k : ℤ) - 2)‖ +
      ‖ySeq (k + 1) - ySeq k‖ by linarith [norm_extrapX_sub_le sched xSeq k]) hM_nn)]
/-- Pointwise norm bound `(3.13)` for `subgradY` under `Assumption41`. -/
theorem norm_subgradY_le (hass41 : Assumption41 P z L) (k : ℕ) (ω : Ω) :
    let ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
    let vk : Ey := extrapY sched ySeq k
    ‖subgradY P sched z estY k ω‖ ≤ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst vk‖ +
        (L + P.η₂) * ‖ySeq (k + 1) - ySeq k‖ +
        (L * sched.γ₁ + sched.α₁) * ‖ySeq k - histAt ySeq ((k : ℤ) - 1)‖ +
        (L * sched.γ₂ + sched.α₂) *
          ‖histAt ySeq ((k : ℤ) - 1) - histAt ySeq ((k : ℤ) - 2)‖ := by
  dsimp only; set xkp1 : Ex := (z (k + 1) ω).fst; set ySeq : ℕ → Ey := fun m ↦ (z m ω).snd
  set vk : Ey := extrapY sched ySeq k; rw [subgradY_def]
  refine (norm_subgrad_tri (g2 := P.fullGradHY xkp1 vk)
    (by rw [norm_sub_rev (ySeq (k + 1)) (ySeq k)]; exact P.lip_gradPhi₂ _ _)
    (sched.β₁seq_mem k) (sched.β₂seq_mem k)).trans ?_
  have hLg := (P.lip_fullGradHY xkp1 (ySeq (k + 1)) vk).trans
    (mul_le_mul_of_nonneg_right (hass41.lip_le k ω).2.2 (norm_nonneg _))
  have hyvk := norm_add_le (ySeq (k + 1) - ySeq k) (ySeq k - vk)
  rw [sub_add_sub_cancel, norm_sub_rev (ySeq k) vk] at hyvk
  linarith [hLg.trans (mul_le_mul_of_nonneg_left (show ‖ySeq (k + 1) - vk‖ ≤
    ‖ySeq (k + 1) - ySeq k‖ + sched.γ₁ * ‖ySeq k - histAt ySeq ((k : ℤ) - 1)‖ +
      sched.γ₂ * ‖histAt ySeq ((k : ℤ) - 1) - histAt ySeq ((k : ℤ) - 2)‖ by
      linarith [norm_extrapY_sub_le sched ySeq k]) hass41.L_pos.le)]
/-- Combined pointwise bound on `‖A_x^{k+1}‖ + ‖A_y^{k+1}‖`. -/
theorem norm_subgradX_add_norm_subgradY_le {M : ℝ} (hass41 : Assumption41 P z L) (hM_nn : 0 ≤ M)
    {k : ℕ} {ω : Ω}
    (hM : ‖P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd -
        P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ≤
      M * ‖z (k + 1) ω - mkBlock (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖) :
    let N : ℝ := max M L
    let η : ℝ := max P.η₁ P.η₂
    ‖subgradX P sched z estX k ω‖ + ‖subgradY P sched z estY k ω‖ ≤
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
        ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ +
        2 * (2 * N + η) * ‖z (k + 1) ω - z k ω‖ +
        2 * (N * sched.γ₁ + sched.α₁) *
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
        2 * (N * sched.γ₂ + sched.α₂) *
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ := by
  dsimp only; set N := max M L; set η := max P.η₁ P.η₂
  have hx := norm_subgradX_le (estX := estX) hM_nn hM
  have hy := norm_subgradY_le (sched := sched) (estY := estY) hass41 k ω; dsimp only at hx hy
  have hMN := le_max_left M L; have hLN := le_max_right M L
  have hη1 := le_max_left P.η₁ P.η₂; have hη2 := le_max_right P.η₁ P.η₂
  have hN : 0 ≤ N := hM_nn.trans hMN; have hη : 0 ≤ η := P.η₁_nonneg.trans hη1
  have hcomb : ∀ (a b c : ℝ) (u : BlockSpace Ex Ey), a ≤ c → b ≤ c → 0 ≤ c →
      a * ‖u.fst‖ + b * ‖u.snd‖ ≤ 2 * c * ‖u‖ := fun a b c u ha hb hc ↦ by
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg u.fst),
      mul_le_mul_of_nonneg_right hb (norm_nonneg u.snd),
      mul_le_mul_of_nonneg_left (add_norm_le_two_mul_norm_block u) hc]
  have h0 := hcomb (M + P.η₁) (M + (L + P.η₂)) (2 * N + η) (z (k + 1) ω - z k ω)
    (by linarith) (by linarith) (by linarith)
  have h1 := hcomb (M * sched.γ₁ + sched.α₁) (L * sched.γ₁ + sched.α₁) (N * sched.γ₁ + sched.α₁)
    (hDiff z k ω) (by nlinarith [sched.γ₁_nonneg]) (by nlinarith [sched.γ₁_nonneg])
    (by nlinarith [sched.γ₁_nonneg, sched.α₁_nonneg])
  have h2 := hcomb (M * sched.γ₂ + sched.α₂) (L * sched.γ₂ + sched.α₂) (N * sched.γ₂ + sched.α₂)
    (hDiff z ((k : ℤ) - 1) ω) (by nlinarith [sched.γ₂_nonneg]) (by nlinarith [sched.γ₂_nonneg])
    (by nlinarith [sched.γ₂_nonneg, sched.α₂_nonneg])
  rw [histAt_natCast]
  simp only [hDiff, sub_sub, one_add_one_eq_two, WithLp.sub_fst, WithLp.sub_snd, histAt_natCast,
    ← histAt_fst, ← histAt_snd] at h0 h1 h2; linarith
private lemma sm_subgrad_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {seq : ℕ → Ω → E} {gradH est : Ω → E} {gradPhi : E → E} {a₁ a₂ : ℝ} {k : ℕ}
    (hseq : StronglyAdapted ℱ seq) (hg : StronglyMeasurable[ℱ (k + 1)] gradH)
    (he : StronglyMeasurable[ℱ (k + 1)] est) (hφ : Continuous gradPhi) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gradH ω - est ω + gradPhi (seq k ω) -
      gradPhi (seq (k + 1) ω) + a₁ • (seq k ω - histAt (fun m ↦ seq m ω) ((k : ℤ) - 1)) +
      a₂ • (histAt (fun m ↦ seq m ω) ((k : ℤ) - 1) - histAt (fun m ↦ seq m ω) ((k : ℤ) - 2))) := by
  have hm := ℱ.mono (Nat.le_succ k); have hk := (hseq k).mono hm
  have h1 := (StronglyMeasurable.histAt hseq k 1).mono hm
  have h2 := (StronglyMeasurable.histAt hseq k 2).mono hm
  exact (((((hg.sub he).add (hφ.comp_stronglyMeasurable hk)).sub
    (hφ.comp_stronglyMeasurable (hseq (k + 1)))).add ((hk.sub h1).const_smul a₁)).add
    ((h1.sub h2).const_smul a₂))
private lemma stronglyMeasurable_subgradBlock
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (subgradBlock P sched z estX estY k) := by
  have hAX : StronglyMeasurable[ℱ (k + 1)] (subgradX P sched z estX k) := by
    rw [show subgradX P sched z estX k = _ from funext fun _ ↦ subgradX_def ..]
    exact sm_subgrad_comp hrun.adapted_fst (by
      convert ((WithLp.continuous_fst 2 Ex Ey).comp P.continuous_fullGradH).comp_stronglyMeasurable
        (hrun.adapted_z (k + 1)) using 2 with ω; rw [Function.comp_apply, mkBlock_fst])
      (hrun.stronglyMeasurable_estX k) (continuous_of_lip' P.η₁_nonneg P.lip_gradPhi₁)
  have hAY : StronglyMeasurable[ℱ (k + 1)] (subgradY P sched z estY k) := by
    rw [show subgradY P sched z estY k = _ from funext fun _ ↦ subgradY_def ..]
    exact sm_subgrad_comp hrun.adapted_snd (by
      convert ((WithLp.continuous_snd 2 Ex Ey).comp P.continuous_fullGradH).comp_stronglyMeasurable
        (hrun.adapted_z (k + 1)) using 2 with ω; rw [Function.comp_apply, mkBlock_snd])
      (hrun.stronglyMeasurable_estY k) (continuous_of_lip' P.η₂_nonneg P.lip_gradPhi₂)
  have hmk : Continuous (fun p : Ex × Ey ↦ mkBlock p.1 p.2) := by
    convert (WithLp.prodContinuousLinearEquiv 2 ℝ Ex Ey).symm.continuous using 1
    ext p; simp [mkBlock_def]
  rw [show subgradBlock P sched z estX estY k = _ from funext fun _ ↦ subgradBlock_def ..]
  exact hmk.comp_stronglyMeasurable (hAX.prodMk hAY)

/-- **Lemma 4.2 (second claim, `(3.9)`)**: conditional `L¹` subgradient bound with explicit
local Lipschitz constant `M ≥ 0`. -/
theorem condExp_subgradBlock_le [IsFiniteMeasure μ] {M : ℝ} (hass41 : Assumption41 P z L)
    (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hM_nn : 0 ≤ M) (k : ℕ)
    (hM : ∀ ω, ‖P.fullGradHX (z (k + 1) ω).fst (z (k + 1) ω).snd -
        P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ≤
      M * ‖z (k + 1) ω - mkBlock (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖) :
    let p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
    μ[fun ω ↦ ‖subgradBlock P sched z estX estY k ω‖ | ℱ k] ≤ᵐ[μ] fun ω ↦
      p * (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k] ω +
        ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖) +
      vGamma s v k ω := by
  dsimp only; set N := max M L; set η := max P.η₁ P.η₂
  set p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
  set fErr1 : Ω → ℝ := fun ω ↦
    ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖
  set d0 : Ω → ℝ := fun ω ↦ ‖z (k + 1) ω - z k ω‖; set d1 : Ω → ℝ := fun ω ↦ ‖hDiff z k ω‖
  set d2 : Ω → ℝ := fun ω ↦ ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) -
    histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖
  set d3 : Ω → ℝ := fun ω ↦ ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) -
    histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖
  have hd0 := hvr.integrable_diff k
  have hd1 : Integrable d1 μ := int_hDiff_comp (fun x ↦ x) rfl hvr.integrable_diff k
  have hd2 : Integrable d2 μ := by
    simpa only [d2, hDiff, sub_sub, one_add_one_eq_two] using
      int_hDiff_comp (fun x ↦ x) rfl hvr.integrable_diff ((k : ℤ) - 1)
  have hsm := sm_histAt_diff hrun.adapted_z k
  have hce_d1 : μ[d1 | ℱ k] = d1 := condExp_of_stronglyMeasurable (ℱ.le k)
    (by simpa only [d1, hDiff, Nat.cast_zero, sub_zero, Nat.cast_one] using hsm 0 1) hd1
  have hce_d2 : μ[d2 | ℱ k] = d2 := condExp_of_stronglyMeasurable (ℱ.le k)
    (by simpa only [d2, Nat.cast_one, Nat.cast_ofNat] using hsm 1 2) hd2
  set b0 := 2 * (2 * N + η); set b1 := 2 * (N * sched.γ₁ + sched.α₁)
  set b2 := 2 * (N * sched.γ₂ + sched.α₂)
  have hpt : ∀ ω, ‖subgradBlock P sched z estX estY k ω‖ ≤
      fErr1 ω + b0 * d0 ω + b1 * d1 ω + b2 * d2 ω := fun ω ↦ by
    have hnb := norm_block_le_add (subgradBlock P sched z estX estY k ω)
    rw [subgradBlock_def, mkBlock_fst, mkBlock_snd] at hnb
    exact hnb.trans (norm_subgradX_add_norm_subgradY_le hass41 hM_nn (hM ω))
  have hrhs : Integrable (fun ω ↦ fErr1 ω + b0 * d0 ω + b1 * d1 ω + b2 * d2 ω) μ :=
    (((hvr.integrable_err k).add (hd0.const_mul b0)).add (hd1.const_mul b1)).add (hd2.const_mul b2)
  have hsub : Integrable (fun ω ↦ ‖subgradBlock P sched z estX estY k ω‖) μ := hrhs.mono'
    ((stronglyMeasurable_subgradBlock hrun k).norm.mono (ℱ.le (k + 1))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
  have hN : 0 ≤ N := hM_nn.trans (le_max_left M L)
  have hη : 0 ≤ η := P.η₁_nonneg.trans (le_max_left P.η₁ P.η₂)
  have hp := subgradBoundConst_def M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
  have hnn : 0 ≤ N * sched.γ₁ ∧ 0 ≤ N * sched.γ₂ ∧ 0 ≤ sched.α₁ ∧ 0 ≤ sched.α₂ :=
    ⟨mul_nonneg hN sched.γ₁_nonneg, mul_nonneg hN sched.γ₂_nonneg, sched.α₁_nonneg, sched.α₂_nonneg⟩
  have hc : b0 + V₂ ≤ p ∧ b1 + V₂ ≤ p ∧ b2 + V₂ ≤ p ∧ V₂ ≤ p := by
    dsimp only [p, b0, b1, b2]; rw [hp]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  filter_upwards [condExp_mono (m := ℱ k) hsub hrhs (ae_of_all _ hpt),
    condExp_lin4 (m := ℱ k) b0 b1 b2 (hvr.integrable_err k) hd0 hd1 hd2, hvr.l1_bound k,
    condExp_nonneg (m := ℱ k) (ae_of_all _ fun ω ↦ (norm_nonneg _ : 0 ≤ d0 ω))] with
    ω hle hlin hl1 hd0_nn
  rw [hce_d1, hce_d2] at hlin
  linarith [mul_le_mul_of_nonneg_right hc.1 (hd0_nn : 0 ≤ μ[d0 | ℱ k] ω),
    mul_le_mul_of_nonneg_right hc.2.1 (norm_nonneg _ : 0 ≤ d1 ω),
    mul_le_mul_of_nonneg_right hc.2.2.1 (norm_nonneg _ : 0 ≤ d2 ω),
    mul_le_mul_of_nonneg_right hc.2.2.2 (norm_nonneg _ : 0 ≤ d3 ω)]
/-- **Lemma 4.2 (bounded-sequence form)**: when `{z_k(ω)}` is uniformly bounded, there exists
`M > 0` such that `(3.9)` holds for every `k : ℕ`. -/
theorem exists_condExp_subgradBlock_le_of_isBounded [IsFiniteMeasure μ]
    (hass41 : Assumption41 P z L) (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hbdd : Bornology.IsBounded (Set.range (fun p : ℕ × Ω ↦ z p.1 p.2))) :
    ∃ M > 0, ∀ k : ℕ,
      let p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
      μ[fun ω ↦ ‖subgradBlock P sched z estX estY k ω‖ | ℱ k] ≤ᵐ[μ] fun ω ↦
        p * (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖) +
        vGamma s v k ω := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : BlockSpace Ex Ey)
  set R₀ := max R 0; have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hz_le : ∀ m ω, ‖z m ω‖ ≤ R₀ := fun m ω ↦ by
    have h := hR ⟨(m, ω), rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left R 0)
  have hhf : ∀ ω (j : ℤ), ‖histAt (fun m ↦ (z m ω).fst) j‖ ≤ R₀ := fun ω j ↦ by
    rw [histAt_def]; split_ifs <;> exact (norm_fst_le_block _).trans (hz_le _ ω)
  set R₁ := (1 + 2 * sched.γ₁ + 2 * sched.γ₂) * R₀
  have hR01 : R₀ ≤ R₁ := by dsimp only [R₁]; nlinarith [sched.γ₁_nonneg, sched.γ₂_nonneg]
  have huk_le : ∀ k ω, ‖extrapX sched (fun m ↦ (z m ω).fst) k‖ ≤ R₁ := fun k ω ↦ by
    set xSeq : ℕ → Ex := fun m ↦ (z m ω).fst
    have h1 := norm_add_le (xSeq k) (extrapX sched xSeq k - xSeq k); rw [add_sub_cancel] at h1
    have hxk := (norm_fst_le_block (z k ω)).trans (hz_le k ω)
    have h3 := (norm_sub_le (xSeq k) (histAt xSeq ((k : ℤ) - 1))).trans
      (add_le_add hxk (hhf ω ((k : ℤ) - 1)))
    have h4 := (norm_sub_le (histAt xSeq ((k : ℤ) - 1)) (histAt xSeq ((k : ℤ) - 2))).trans
      (add_le_add (hhf ω ((k : ℤ) - 1)) (hhf ω ((k : ℤ) - 2)))
    dsimp only [R₁]; nlinarith [norm_extrapX_sub_le sched xSeq k, sched.γ₁_nonneg, sched.γ₂_nonneg]
  obtain ⟨M, hM_pos, hM_lip⟩ := P.lipOn_fullGradH
    (B₁ := Metric.closedBall (0 : Ex) R₁) (B₂ := Metric.closedBall (0 : Ey) R₀)
    Metric.isBounded_closedBall Metric.isBounded_closedBall
  refine ⟨M, hM_pos, fun k ↦ condExp_subgradBlock_le hass41 hrun hvr hM_pos.le k fun ω ↦ ?_⟩
  have hmem : ∀ w : BlockSpace Ex Ey, ‖w.fst‖ ≤ R₁ → ‖w.snd‖ ≤ R₀ → w ∈ {w : BlockSpace Ex Ey |
      w.fst ∈ Metric.closedBall (0 : Ex) R₁ ∧ w.snd ∈ Metric.closedBall (0 : Ey) R₀} := fun _ a b ↦
    by simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]; exact ⟨a, b⟩
  simpa only [mkBlock_fst, mkBlock_snd] using (hM_lip (z (k + 1) ω)
    (hmem _ (((norm_fst_le_block _).trans (hz_le (k + 1) ω)).trans hR01)
      ((norm_snd_le_block _).trans (hz_le (k + 1) ω)))
    (mkBlock (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd)
    (hmem _ (by rw [mkBlock_fst]; exact huk_le k ω)
      (by rw [mkBlock_snd]; exact (norm_snd_le_block _).trans (hz_le k ω)))).2.2.1

end BlockTheory

end Papers.arxiv_2307_05287
