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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicRatioKernels
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSubordination
public import Papers.arxiv_2301_12909.KernelEstimates1D

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Diffusion `PositivityLemma`, `CausalKernelMeasure` Algebra, and `lemma_2` (`0 < ν ≤ 1 / 2`)

Formalizes `PositivityLemma` (i)--(ii) (`Lemmas.tex:36-53`), the `IsCausalLaplaceMeasure`
algebra on `MeasureTheory.CausalKernelMeasure`, `lemma_2` (i)--(iv) (`Proof_DNWR.tex:89-149`), and
the repaired diagonal kernel `coshSinhDiffMeasure` (`Proof_DNWR.tex:192` repair) for 1D
sub-diffusion DNWR (`0 < ν ≤ 1 / 2`) in Sana and Mandal (`arXiv:2301.12909v1`), under standard
Lean axioms.

## Main declarations & source correspondence

* `positivityLemma_i`, `positivityLemma_ii` (`Lemmas.tex:36-53`).
* `IsCausalLaplaceMeasure`, `causalKernelMeasure_pow`, `CausalKernelMeasure.mul_assoc_of_causal`,
  `linftyNorm_causalKernelMeasure_conv_le`, `coshRatioMeasure`, `sinhRatioMeasure`.
* `lemma_2_i`, `lemma_2_ii`, `lemma_2_iii`, `lemma_2_iv` (`Proof_DNWR.tex:89-149`).
* `coshSinhDiffMeasure`, `coshSinhDiffMeasure_spec` (`Proof_DNWR.tex:192` repair).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2301_12909

/-! ### 1. `PositivityLemma` (i)--(ii) (`Lemmas.tex:36-53`) -/

section PositivityLemma

/-- **Lemma `PositivityLemma` (i)** (`Lemmas.tex:39-46`): for `0 < α < 1` and `0 ≤ l₁ < l₂`,
`Real.sinhRatioKernel α l₁ l₂` and `Real.coshRatioKernel α l₁ l₂` are continuous on `ℝ`, vanish
on `(-∞, 0]`, belong to `L¹(0, ∞)` and `L¹(0, t]`, and invert `sinh(l₁ s^α) / sinh(l₂ s^α)`
(`s > 0`) and `cosh(l₁ s^α) / cosh(l₂ s^α)` (`s ≥ 0`). -/
theorem positivityLemma_i {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    Continuous (Real.sinhRatioKernel α l₁ l₂) ∧
    Continuous (Real.coshRatioKernel α l₁ l₂) ∧
    (∀ t ≤ 0, Real.sinhRatioKernel α l₁ l₂ t = 0) ∧
    (∀ t ≤ 0, Real.coshRatioKernel α l₁ l₂ t = 0) ∧
    IntegrableOn (Real.sinhRatioKernel α l₁ l₂) (Ioi 0) volume ∧
    IntegrableOn (Real.coshRatioKernel α l₁ l₂) (Ioi 0) volume ∧
    (∀ t : ℝ, IntegrableOn (Real.sinhRatioKernel α l₁ l₂) (Ioc 0 t) volume) ∧
    (∀ t : ℝ, IntegrableOn (Real.coshRatioKernel α l₁ l₂) (Ioc 0 t) volume) ∧
    (∀ s > 0, realLaplace (Real.sinhRatioKernel α l₁ l₂) s =
      Real.sinh (l₁ * s ^ α) / Real.sinh (l₂ * s ^ α)) ∧
    (∀ s ≥ 0, realLaplace (Real.coshRatioKernel α l₁ l₂) s =
      Real.cosh (l₁ * s ^ α) / Real.cosh (l₂ * s ^ α)) := by
  have hs_int := Real.integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂
  have hc_int := Real.integrableOn_coshRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂
  refine ⟨Real.continuous_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂,
    Real.continuous_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂,
    fun _ ht ↦ Real.sinhRatioKernel_of_nonpos hα₀ hα₁ ht,
    fun _ ht ↦ Real.coshRatioKernel_of_nonpos hα₀ hα₁ ht,
    hs_int, hc_int,
    fun _ ↦ hs_int.mono_set Ioc_subset_Ioi_self,
    fun _ ↦ hc_int.mono_set Ioc_subset_Ioi_self,
    fun s hs ↦ by simpa only [realLaplace_def, neg_mul] using
      Real.laplace_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂ hs,
    fun s hs ↦ by simpa only [realLaplace_def, neg_mul] using
      Real.laplace_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂ hs⟩

/-- **Lemma `PositivityLemma` (ii)** (`Lemmas.tex:48-51`): for `0 < α ≤ 1 / 2` and `0 ≤ l₁ < l₂`,
both `Real.sinhRatioKernel α l₁ l₂` and `Real.coshRatioKernel α l₁ l₂` are globally nonnegative. -/
theorem positivityLemma_ii {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    ∀ t : ℝ, 0 ≤ Real.sinhRatioKernel α l₁ l₂ t ∧ 0 ≤ Real.coshRatioKernel α l₁ l₂ t :=
  fun t ↦ ⟨Real.sinhRatioKernel_nonneg hα₀ hα hl₁ hl₁₂ t,
    Real.coshRatioKernel_nonneg hα₀ hα hl₁ hl₁₂ t⟩

end PositivityLemma

/-! ### 2. `CausalKernelMeasure` Algebra and `IsCausalLaplaceMeasure` -/

section CausalMeasureAlgebra

/-- Predicate packaging a causal atomic-plus-density kernel `K : CausalKernelMeasure` whose
regular density `K.density` is continuous, vanishes on `(-∞, 0]`, has exponential-weight
integrability on `(0, ∞)` for every `s > 0`, and satisfies `K.laplace s = F s` for `s > 0`. -/
structure IsCausalLaplaceMeasure (K : MeasureTheory.CausalKernelMeasure) (F : ℝ → ℝ) : Prop where
  /-- Continuity of the regular density `K.density`. -/
  cont : Continuous K.density
  /-- Causality of the regular density: `K.density τ = 0` for `τ ≤ 0`. -/
  zero_of_nonpos : ∀ τ ≤ 0, K.density τ = 0
  /-- Exponential-weight integrability of `K.density` on `(0, ∞)` for every `s > 0`. -/
  laplace_int :
    ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K.density τ) (Ioi 0) volume
  /-- Exact unilateral Laplace transform value `K.laplace s = F s` for `s > 0`. -/
  laplace_eq : ∀ s > 0, K.laplace s = F s

lemma IsCausalLaplaceMeasure.integrableOn_Icc {K : MeasureTheory.CausalKernelMeasure} {F : ℝ → ℝ}
    (h : IsCausalLaplaceMeasure K F) (t : ℝ) : IntegrableOn K.density (Icc 0 t) volume :=
  h.cont.continuousOn.integrableOn_Icc

lemma IsCausalLaplaceMeasure.integrableOn_Ioc {K : MeasureTheory.CausalKernelMeasure} {F : ℝ → ℝ}
    (h : IsCausalLaplaceMeasure K F) (t : ℝ) : IntegrableOn K.density (Ioc 0 t) volume :=
  (h.integrableOn_Icc t).mono_set Ioc_subset_Icc_self

lemma IsCausalLaplaceMeasure.congr_val {K : MeasureTheory.CausalKernelMeasure} {F₁ F₂ : ℝ → ℝ}
    (h : IsCausalLaplaceMeasure K F₁) (hF : ∀ s > 0, F₁ s = F₂ s) :
    IsCausalLaplaceMeasure K F₂ :=
  ⟨h.cont, h.zero_of_nonpos, h.laplace_int, fun s hs ↦ (h.laplace_eq s hs).trans (hF s hs)⟩

lemma isCausalLaplaceMeasure_zero :
    IsCausalLaplaceMeasure MeasureTheory.CausalKernelMeasure.zero (fun _ ↦ 0) :=
  ⟨continuous_const, fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

lemma isCausalLaplaceMeasure_dirac (c : ℝ) :
    IsCausalLaplaceMeasure (MeasureTheory.CausalKernelMeasure.dirac c) (fun _ ↦ c) :=
  ⟨continuous_const, fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

lemma isCausalLaplaceMeasure_ofDensity {K F : ℝ → ℝ} (h : IsCausalLaplaceKernel K F) :
    IsCausalLaplaceMeasure (MeasureTheory.CausalKernelMeasure.ofDensity K) F :=
  ⟨h.cont, h.zero_of_nonpos, h.laplace_int, fun s hs ↦ by
    simpa only [MeasureTheory.CausalKernelMeasure.laplace_ofDensity, realLaplace_def, neg_mul]
      using h.laplace_eq s hs⟩

lemma IsCausalLaplaceMeasure.neg {K : MeasureTheory.CausalKernelMeasure} {F : ℝ → ℝ}
    (h : IsCausalLaplaceMeasure K F) : IsCausalLaplaceMeasure K.neg (fun s ↦ -F s) :=
  ⟨h.cont.neg, fun τ hτ ↦ by simp [h.zero_of_nonpos τ hτ],
    fun s hs ↦ (h.laplace_int s hs).neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi,
    fun s hs ↦ by simp [h.laplace_eq s hs]⟩

lemma IsCausalLaplaceMeasure.add {K₁ K₂ : MeasureTheory.CausalKernelMeasure} {F₁ F₂ : ℝ → ℝ}
    (h₁ : IsCausalLaplaceMeasure K₁ F₁) (h₂ : IsCausalLaplaceMeasure K₂ F₂) :
    IsCausalLaplaceMeasure (K₁.add K₂) (fun s ↦ F₁ s + F₂ s) :=
  ⟨h₁.cont.add h₂.cont, fun τ hτ ↦ by simp [h₁.zero_of_nonpos τ hτ, h₂.zero_of_nonpos τ hτ],
    fun s hs ↦ ((h₁.laplace_int s hs).add (h₂.laplace_int s hs)).congr_fun
      (fun _ _ ↦ by simp [mul_add]) measurableSet_Ioi,
    fun s hs ↦ by rw [K₁.laplace_add K₂ (h₁.laplace_int s hs) (h₂.laplace_int s hs),
      h₁.laplace_eq s hs, h₂.laplace_eq s hs]⟩

lemma IsCausalLaplaceMeasure.sub {K₁ K₂ : MeasureTheory.CausalKernelMeasure} {F₁ F₂ : ℝ → ℝ}
    (h₁ : IsCausalLaplaceMeasure K₁ F₁) (h₂ : IsCausalLaplaceMeasure K₂ F₂) :
    IsCausalLaplaceMeasure (K₁.sub K₂) (fun s ↦ F₁ s - F₂ s) :=
  ⟨h₁.cont.sub h₂.cont, fun τ hτ ↦ by simp [h₁.zero_of_nonpos τ hτ, h₂.zero_of_nonpos τ hτ],
    fun s hs ↦ ((h₁.laplace_int s hs).sub (h₂.laplace_int s hs)).congr_fun
      (fun _ _ ↦ by simp [mul_sub]) measurableSet_Ioi,
    fun s hs ↦ by rw [K₁.laplace_sub K₂ (h₁.laplace_int s hs) (h₂.laplace_int s hs),
      h₁.laplace_eq s hs, h₂.laplace_eq s hs]⟩

lemma IsCausalLaplaceMeasure.smul (c : ℝ) {K : MeasureTheory.CausalKernelMeasure} {F : ℝ → ℝ}
    (h : IsCausalLaplaceMeasure K F) : IsCausalLaplaceMeasure (K.smul c) (fun s ↦ c * F s) :=
  ⟨continuous_const.mul h.cont, fun τ hτ ↦ by simp [h.zero_of_nonpos τ hτ],
    fun s hs ↦ ((h.laplace_int s hs).const_mul c).congr (ae_of_all _ fun _ ↦ by
      simp only [MeasureTheory.CausalKernelMeasure.density_smul]; ring),
    fun s hs ↦ by simp [h.laplace_eq s hs]⟩

lemma IsCausalLaplaceMeasure.mul {K₁ K₂ : MeasureTheory.CausalKernelMeasure} {F₁ F₂ : ℝ → ℝ}
    (h₁ : IsCausalLaplaceMeasure K₁ F₁) (h₂ : IsCausalLaplaceMeasure K₂ F₂) :
    IsCausalLaplaceMeasure (K₁.mul K₂) (fun s ↦ F₁ s * F₂ s) := by
  have hc₁ := h₁.cont; have hc₂ := h₂.cont
  have hconv_cont : Continuous (TauCeti.causalConv K₁.density K₂.density) := by
    rw [show TauCeti.causalConv K₁.density K₂.density =
        fun x ↦ ∫ u in (0 : ℝ)..x, K₁.density (x - u) * K₂.density u from
        funext fun x ↦ by simp only [TauCeti.causalConv_def, smul_eq_mul]]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) (by fun_prop) continuous_id
  refine ⟨((continuous_const.mul hc₂).add (continuous_const.mul hc₁)).add hconv_cont,
    fun τ hτ ↦ by simp [h₁.zero_of_nonpos τ hτ, h₂.zero_of_nonpos τ hτ,
      causalConv_of_nonpos h₂.zero_of_nonpos hτ], fun s hs ↦ ?_, fun s hs ↦ by
    rw [K₁.laplace_mul K₂ (h₁.laplace_int s hs) (h₂.laplace_int s hs),
      h₁.laplace_eq s hs, h₂.laplace_eq s hs]⟩
  have hcc := realLaplace_causalConv_of_causal h₁.zero_of_nonpos (h₁.laplace_int s hs)
    h₂.zero_of_nonpos (h₂.laplace_int s hs)
  exact (((h₂.laplace_int s hs).const_mul K₁.atom).add
    ((h₁.laplace_int s hs).const_mul K₂.atom) |>.add hcc.1).congr (ae_of_all _ fun _ ↦ by
    simp only [Pi.add_apply, MeasureTheory.CausalKernelMeasure.density_mul]; ring)

/-- Convolution powers `K^n` of a `MeasureTheory.CausalKernelMeasure` with `K^0 = δ₀`. -/
def causalKernelMeasure_pow (K : MeasureTheory.CausalKernelMeasure) :
    ℕ → MeasureTheory.CausalKernelMeasure
  | 0 => MeasureTheory.CausalKernelMeasure.dirac 1
  | n + 1 => (causalKernelMeasure_pow K n).mul K

@[simp] theorem causalKernelMeasure_pow_zero (K : MeasureTheory.CausalKernelMeasure) :
    causalKernelMeasure_pow K 0 = MeasureTheory.CausalKernelMeasure.dirac 1 := by rfl

@[simp] theorem causalKernelMeasure_pow_succ (K : MeasureTheory.CausalKernelMeasure) (n : ℕ) :
    causalKernelMeasure_pow K (n + 1) = (causalKernelMeasure_pow K n).mul K := by rfl

lemma IsCausalLaplaceMeasure.pow {K : MeasureTheory.CausalKernelMeasure} {F : ℝ → ℝ}
    (h : IsCausalLaplaceMeasure K F) (n : ℕ) :
    IsCausalLaplaceMeasure (causalKernelMeasure_pow K n) (fun s ↦ (F s) ^ n) := by
  induction n with
  | zero => simpa only [causalKernelMeasure_pow_zero, pow_zero] using isCausalLaplaceMeasure_dirac 1
  | succ n ih => simpa only [causalKernelMeasure_pow_succ, pow_succ] using ih.mul h

/-- Associativity of causal kernel multiplication for `IsCausalLaplaceMeasure` kernels via
Lerch's Laplace uniqueness theorem `eq_of_laplace_eq_of_continuousOn`. -/
theorem CausalKernelMeasure.mul_assoc_of_causal
    {K₁ K₂ K₃ : MeasureTheory.CausalKernelMeasure} {F₁ F₂ F₃ : ℝ → ℝ}
    (h₁ : IsCausalLaplaceMeasure K₁ F₁) (h₂ : IsCausalLaplaceMeasure K₂ F₂)
    (h₃ : IsCausalLaplaceMeasure K₃ F₃) : (K₁.mul K₂).mul K₃ = K₁.mul (K₂.mul K₃) := by
  have hL := (h₁.mul h₂).mul h₃; have hR := h₁.mul (h₂.mul h₃)
  have hatom : ((K₁.mul K₂).mul K₃).atom = (K₁.mul (K₂.mul K₃)).atom := by simp [mul_assoc]
  ext t
  · exact hatom
  · rcases le_or_gt t 0 with ht | ht
    · rw [hL.zero_of_nonpos t ht, hR.zero_of_nonpos t ht]
    · refine eq_of_laplace_eq_of_continuousOn hL.cont.continuousOn hR.cont.continuousOn
        (hL.laplace_int 1 one_pos) (hR.laplace_int 1 one_pos) (fun s hs ↦ ?_) ht
      have hlapL := hL.laplace_eq s (lt_of_lt_of_le one_pos hs)
      have hlapR := hR.laplace_eq s (lt_of_lt_of_le one_pos hs)
      rw [MeasureTheory.CausalKernelMeasure.laplace_def] at hlapL hlapR
      linarith [hatom, hlapL, hlapR, mul_assoc (F₁ s) (F₂ s) (F₃ s)]

lemma causalKernelMeasure_tvNorm_sub_le (K₁ K₂ : MeasureTheory.CausalKernelMeasure) {t : ℝ}
    (ht : 0 ≤ t) (h₁ : IntegrableOn K₁.density (Icc 0 t) volume)
    (h₂ : IntegrableOn K₂.density (Icc 0 t) volume) :
    (K₁.sub K₂).tvNorm t ≤ K₁.tvNorm t + K₂.tvNorm t := by
  have hsub : K₁.sub K₂ = K₁.add K₂.neg := by ext τ <;> simp [sub_eq_add_neg]
  rw [hsub, ← K₂.tvNorm_neg t]; exact K₁.tvNorm_add_le K₂.neg ht h₁ h₂.neg

private lemma tvNorm_mul_le_of_le {K₁ K₂ : MeasureTheory.CausalKernelMeasure} {F₁ F₂ : ℝ → ℝ}
    {t c₁ c₂ : ℝ} (ht : 0 ≤ t) (h₁ : IsCausalLaplaceMeasure K₁ F₁)
    (h₂ : IsCausalLaplaceMeasure K₂ F₂) (hb₁ : K₁.tvNorm t ≤ c₁) (hb₂ : K₂.tvNorm t ≤ c₂)
    (hc₁ : 0 ≤ c₁) : (K₁.mul K₂).tvNorm t ≤ c₁ * c₂ :=
  (K₁.tvNorm_mul_le K₂ ht (h₁.integrableOn_Icc t) (h₂.integrableOn_Icc t)).trans
    (mul_le_mul hb₁ hb₂ (K₂.tvNorm_nonneg ht) hc₁)

private lemma memLp_causalConv_top_of_continuous {K w : ℝ → ℝ} {T : ℝ}
    (hK : Continuous K) (hw : MemLp w ⊤ (volume.restrict (Ioc 0 T))) :
    MemLp (TauCeti.causalConv K w) ⊤ (volume.restrict (Ioc 0 T)) := by
  have hw_ae := ae_abs_le_linftyNorm hw
  have hw_Ioc : IntegrableOn w (Ioc 0 T) volume :=
    (integrableOn_const (C := linftyNorm T w) (hs := measure_Ioc_lt_top.ne)).mono'
      hw.aestronglyMeasurable (hw_ae.mono fun _ ht ↦ by simpa [Real.norm_eq_abs] using ht)
  have hK_cc : IntegrableOn K (Icc 0 T) volume := hK.continuousOn.integrableOn_Icc
  refine memLp_top_of_bound (((MeasureTheory.integrableOn_causalConv hK_cc
      (hw_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm)).mono_set
      Ioc_subset_Icc_self).aestronglyMeasurable) ((∫ s in Ioc 0 T, |K s|) * linftyNorm T w) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hw' : MemLp w ⊤ (volume.restrict (Icc 0 T)) := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hwae' : ∀ᵐ s ∂volume.restrict (Icc 0 T), |w s| ≤ linftyNorm T w := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hsub := Measure.restrict_mono (s := Icc 0 τ) (s' := Icc 0 T)
    (Icc_subset_Icc_right hτ.2) (le_refl volume)
  have hconv := TauCeti.norm_causalConv_le_integral_abs_mul (E := ℝ) hτ.1.le
    (hK_cc.mono_set (Icc_subset_Icc_right hτ.2)) (hw'.aestronglyMeasurable.mono_measure hsub)
    (by filter_upwards [ae_mono hsub hwae'] with s hs; simpa [Real.norm_eq_abs] using hs)
  have hmono : (∫ s in (0 : ℝ)..τ, |K s|) ≤ ∫ s in Ioc 0 T, |K s| := by
    rw [intervalIntegral.integral_of_le hτ.1.le]
    exact setIntegral_mono_set (hK_cc.mono_set Ioc_subset_Icc_self).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _) (Ioc_subset_Ioc_right hτ.2).eventuallySubset
  exact hconv.trans (mul_le_mul_of_nonneg_right hmono (linftyNorm_nonneg T w))

/-- $L^\infty(0, T)$ invariance and convolution bound `‖K * v‖_{L^∞(0,T)} ≤ K.tvNorm T * ‖v‖`
for any `MeasureTheory.CausalKernelMeasure` with continuous density. -/
theorem linftyNorm_causalKernelMeasure_conv_le (K : MeasureTheory.CausalKernelMeasure)
    (hK : Continuous K.density) {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : MemLp v ⊤ (volume.restrict (Ioc 0 T))) :
    MemLp (K.conv v) ⊤ (volume.restrict (Ioc 0 T)) ∧
      linftyNorm T (K.conv v) ≤ K.tvNorm T * linftyNorm T v := by
  have hatom := hv.const_smul K.atom; have hconv := memLp_causalConv_top_of_continuous hK hv
  have hsum : K.conv v = (fun t ↦ K.atom * v t) + TauCeti.causalConv K.density v :=
    funext (K.conv_def v)
  refine ⟨hsum ▸ hatom.add hconv, ?_⟩
  have hadd := linftyNorm_add_le
    (show MemLp (fun t ↦ K.atom * v t) ⊤ (volume.restrict (Ioc 0 T)) from hatom) hconv
  have hsimp := simpleLaplaceLemma_ii hv
    (hK.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [show TauCeti.causalConv v K.density = TauCeti.causalConv K.density v from
    funext (TauCeti.causalConv_comm_real v K.density),
    ← intervalIntegral.integral_of_le hT] at hsimp
  rw [hsum]; rw [linftyNorm_const_mul] at hadd; rw [K.tvNorm_def]; linarith

private lemma exp_neg_mul_integrableOn {f : ℝ → ℝ} (hcont : Continuous f)
    (hint : IntegrableOn f (Ioi 0) volume) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * f τ) (Ioi 0) volume :=
  hint.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hcont.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (mem_Ioi.mp hτ).le))))

/-- Causal measure realizing `cosh(l₁ s^α) / cosh(l₂ s^α)` (`dirac 1` when `l₁ = l₂`). -/
def coshRatioMeasure (α l₁ l₂ : ℝ) : MeasureTheory.CausalKernelMeasure :=
  if l₁ < l₂ then MeasureTheory.CausalKernelMeasure.ofDensity (Real.coshRatioKernel α l₁ l₂)
  else MeasureTheory.CausalKernelMeasure.dirac 1

theorem coshRatioMeasure_def (α l₁ l₂ : ℝ) : coshRatioMeasure α l₁ l₂ =
    if l₁ < l₂ then MeasureTheory.CausalKernelMeasure.ofDensity (Real.coshRatioKernel α l₁ l₂)
    else MeasureTheory.CausalKernelMeasure.dirac 1 := by rfl

/-- Causal measure realizing `sinh(l₁ s^α) / sinh(l₂ s^α)` (`dirac 1` when `l₁ = l₂`). -/
def sinhRatioMeasure (α l₁ l₂ : ℝ) : MeasureTheory.CausalKernelMeasure :=
  if l₁ < l₂ then MeasureTheory.CausalKernelMeasure.ofDensity (Real.sinhRatioKernel α l₁ l₂)
  else MeasureTheory.CausalKernelMeasure.dirac 1

theorem sinhRatioMeasure_def (α l₁ l₂ : ℝ) : sinhRatioMeasure α l₁ l₂ =
    if l₁ < l₂ then MeasureTheory.CausalKernelMeasure.ofDensity (Real.sinhRatioKernel α l₁ l₂)
    else MeasureTheory.CausalKernelMeasure.dirac 1 := by rfl

lemma isCausalLaplaceMeasure_coshRatioMeasure {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ ≤ l₂) : IsCausalLaplaceMeasure (coshRatioMeasure α l₁ l₂)
      (fun s ↦ Real.cosh (l₁ * s ^ α) / Real.cosh (l₂ * s ^ α)) := by
  rw [coshRatioMeasure_def]; rcases hl₁₂.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (lt_irrefl l₁)]
    exact (isCausalLaplaceMeasure_dirac 1).congr_val fun s _ ↦ (div_self (Real.cosh_pos _).ne').symm
  · rw [ite_eq_left hlt]; have hpos := positivityLemma_i hα₀ hα₁ hl₁ hlt
    exact isCausalLaplaceMeasure_ofDensity ⟨hpos.2.1, hpos.2.2.2.1,
      fun _ hs ↦ exp_neg_mul_integrableOn hpos.2.1 hpos.2.2.2.2.2.1 hs,
      fun s hs ↦ hpos.2.2.2.2.2.2.2.2.2 s hs.le⟩

lemma isCausalLaplaceMeasure_sinhRatioMeasure {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : 0 < l₂) :
    IsCausalLaplaceMeasure (sinhRatioMeasure α l₁ l₂)
      (fun s ↦ Real.sinh (l₁ * s ^ α) / Real.sinh (l₂ * s ^ α)) := by
  rw [sinhRatioMeasure_def]; rcases hl₁₂.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (lt_irrefl l₁)]
    exact (isCausalLaplaceMeasure_dirac 1).congr_val fun s hs ↦
      (div_self (Real.sinh_pos_iff.mpr (mul_pos hl₂ (Real.rpow_pos_of_pos hs α))).ne').symm
  · rw [ite_eq_left hlt]; have hpos := positivityLemma_i hα₀ hα₁ hl₁ hlt
    exact isCausalLaplaceMeasure_ofDensity ⟨hpos.1, hpos.2.2.1,
      fun _ hs ↦ exp_neg_mul_integrableOn hpos.1 hpos.2.2.2.2.1 hs, hpos.2.2.2.2.2.2.2.2.1⟩

lemma coshRatioMeasure_nonneg {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2) (hl₁ : 0 ≤ l₁) :
    0 ≤ (coshRatioMeasure α l₁ l₂).atom ∧ ∀ τ, 0 ≤ (coshRatioMeasure α l₁ l₂).density τ := by
  rw [coshRatioMeasure_def]; split_ifs with hlt
  exacts [⟨le_rfl, Real.coshRatioKernel_nonneg hα₀ hα hl₁ hlt⟩, ⟨zero_le_one, fun _ ↦ le_rfl⟩]

lemma sinhRatioMeasure_nonneg {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2) (hl₁ : 0 ≤ l₁) :
    0 ≤ (sinhRatioMeasure α l₁ l₂).atom ∧ ∀ τ, 0 ≤ (sinhRatioMeasure α l₁ l₂).density τ := by
  rw [sinhRatioMeasure_def]; split_ifs with hlt
  exacts [⟨le_rfl, Real.sinhRatioKernel_nonneg hα₀ hα hl₁ hlt⟩, ⟨zero_le_one, fun _ ↦ le_rfl⟩]

private lemma ofDensity_tvNorm_le_of_nonneg {f : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (hf : ∀ τ, 0 ≤ f τ) (hint : IntegrableOn f (Ioi 0) volume)
    (hI : ∫ τ in Ioi 0, f τ ≤ C) :
    (MeasureTheory.CausalKernelMeasure.ofDensity f).tvNorm t ≤ C := by
  rw [MeasureTheory.CausalKernelMeasure.tvNorm_ofDensity, intervalIntegral.integral_of_le ht,
    setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ abs_of_nonneg (hf τ)]
  exact (setIntegral_mono_set hint (ae_of_all _ hf) Ioc_subset_Ioi_self.eventuallySubset).trans hI

lemma coshRatioMeasure_tvNorm_le_one {α l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ ≤ l₂) (ht : 0 ≤ t) : (coshRatioMeasure α l₁ l₂).tvNorm t ≤ 1 := by
  rw [coshRatioMeasure_def]; rcases hl₁₂.eq_or_lt with rfl | hlt
  · simp
  · rw [ite_eq_left hlt]
    exact ofDensity_tvNorm_le_of_nonneg ht (Real.coshRatioKernel_nonneg hα₀ hα hl₁ hlt)
      (Real.integrableOn_coshRatioKernel_Ioi hα₀ (by linarith) hl₁ hlt)
      (Real.integral_coshRatioKernel_Ioi hα₀ (by linarith) hl₁ hlt).le

lemma sinhRatioMeasure_tvNorm_le_div {α l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : 0 < l₂) (ht : 0 ≤ t)
    (hpos : 0 < l₁ ∨ l₁ < l₂) : (sinhRatioMeasure α l₁ l₂).tvNorm t ≤ l₁ / l₂ := by
  rw [sinhRatioMeasure_def]; rcases hl₁₂.eq_or_lt with rfl | hlt
  · rcases hpos with hl_pos | hlt
    · rw [ite_eq_right (lt_irrefl l₁), MeasureTheory.CausalKernelMeasure.tvNorm_dirac, abs_one,
        div_self hl_pos.ne']
    · exact absurd hlt (lt_irrefl l₁)
  · rw [ite_eq_left hlt]
    exact ofDensity_tvNorm_le_of_nonneg ht (Real.sinhRatioKernel_nonneg hα₀ hα hl₁ hlt)
      (Real.integrableOn_sinhRatioKernel_Ioi hα₀ (by linarith) hl₁ hlt)
      (Real.integral_sinhRatioKernel_Ioi hα₀ (by linarith) hl₁ hlt).le

end CausalMeasureAlgebra

/-! ### 3. `lemma_2` (i)--(iv) (`Proof_DNWR.tex:89-149`) -/

section Lemma2

private noncomputable def zeroCoshProdMeasure (α : ℝ) :
    ∀ m : ℕ, (Fin m → ℝ) → MeasureTheory.CausalKernelMeasure
  | 0, _ => MeasureTheory.CausalKernelMeasure.dirac 1
  | m + 1, b => (coshRatioMeasure α 0 (b 0)).mul (zeroCoshProdMeasure α m (Fin.tail b))

private lemma zeroCoshProdMeasure_spec {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2) :
    ∀ (m : ℕ) (b : Fin m → ℝ), (∀ k, 0 < b k) →
      IsCausalLaplaceMeasure (zeroCoshProdMeasure α m b)
        (fun s ↦ 1 / ∏ k : Fin m, Real.cosh (b k * s ^ α)) ∧
      ∀ {t : ℝ}, 0 ≤ t → (zeroCoshProdMeasure α m b).tvNorm t ≤ 1
  | 0, _, _ => ⟨(isCausalLaplaceMeasure_dirac 1).congr_val fun _ _ ↦ by simp,
      fun _ ↦ by simp [zeroCoshProdMeasure]⟩
  | m + 1, b, hb => by
    have h0 := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith) le_rfl (hb 0).le
    have htl := zeroCoshProdMeasure_spec hα₀ hα m (Fin.tail b) (fun k ↦ hb k.succ)
    refine ⟨(h0.mul htl.1).congr_val fun s _ ↦ by
      simp only [zero_mul, Real.cosh_zero, Fin.prod_univ_succ, Fin.tail]; field_simp,
      fun {t} ht ↦ (tvNorm_mul_le_of_le ht h0 htl.1
        (coshRatioMeasure_tvNorm_le_one hα₀ hα le_rfl (hb 0).le ht) (htl.2 ht) zero_le_one).trans_eq
        (one_mul 1)⟩

private noncomputable def midCoshRatioProdMeasure (α l : ℝ) (n : ℕ)
    (lVec : Fin n → ℝ) : MeasureTheory.CausalKernelMeasure :=
  if _ : 3 ≤ n then (coshRatioMeasure α l (lVec ⟨1, by omega⟩)).mul
      (zeroCoshProdMeasure α (n - 3) (fun k ↦ lVec ⟨k.1 + 2, by omega⟩))
  else MeasureTheory.CausalKernelMeasure.dirac 1

private lemma midCoshRatioProdMeasure_spec {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl₀ : 0 ≤ l) (hlVec : ∀ k, l ≤ lVec k)
    (hl_pos : ∀ k, 0 < lVec k) :
    IsCausalLaplaceMeasure (midCoshRatioProdMeasure α l n lVec)
      (fun s ↦ Real.cosh (l * s ^ α) /
        ∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * s ^ α)) ∧
    ∀ {t : ℝ}, 0 ≤ t → (midCoshRatioProdMeasure α l n lVec).tvNorm t ≤ 1 := by
  have h0 := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith) hl₀ (hlVec ⟨1, by omega⟩)
  have htl := zeroCoshProdMeasure_spec hα₀ hα (n - 3) (fun k ↦ lVec ⟨k.1 + 2, by omega⟩)
    (fun _ ↦ hl_pos _)
  rw [midCoshRatioProdMeasure, dite_eq_left hn]
  refine ⟨(h0.mul htl.1).congr_val fun s _ ↦ ?_, fun {t} ht ↦ (tvNorm_mul_le_of_le ht h0 htl.1
    (coshRatioMeasure_tvNorm_le_one hα₀ hα hl₀ (hlVec ⟨1, by omega⟩) ht) (htl.2 ht)
    zero_le_one).trans_eq (one_mul 1)⟩
  have hprod : (∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * s ^ α)) =
      ∏ k : Fin ((n - 3) + 1), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * s ^ α) :=
    Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [hprod, Fin.prod_univ_succ, div_mul_div_comm, mul_one]; rfl

/-- Causal measure realization for `lemma_2` (i) (`Proof_DNWR.tex:93`). -/
def lemma_2_iMeasure (α l l₁ l₂ : ℝ) : MeasureTheory.CausalKernelMeasure :=
  if l₁ ≤ l₂ then (coshRatioMeasure α l l₁).mul (coshRatioMeasure α (l₂ - l₁) l₂)
  else (coshRatioMeasure α l l₂).mul (coshRatioMeasure α (l₁ - l₂) l₁)

theorem lemma_2_iMeasure_def (α l l₁ l₂ : ℝ) : lemma_2_iMeasure α l l₁ l₂ =
    if l₁ ≤ l₂ then (coshRatioMeasure α l l₁).mul (coshRatioMeasure α (l₂ - l₁) l₂)
    else (coshRatioMeasure α l l₂).mul (coshRatioMeasure α (l₁ - l₂) l₁) := by rfl

private lemma lemma_2_i_aux {α l a b : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (ha_pos : 0 < a) (hl₀ : 0 ≤ l) (hla : l ≤ a) (hab : a ≤ b) :
    IsCausalLaplaceMeasure ((coshRatioMeasure α l a).mul (coshRatioMeasure α (b - a) b))
      (fun s ↦ Real.cosh (l * s ^ α) * Real.cosh ((b - a) * s ^ α) /
        (Real.cosh (a * s ^ α) * Real.cosh (b * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t →
      ((coshRatioMeasure α l a).mul (coshRatioMeasure α (b - a) b)).tvNorm t ≤ 1 := by
  have ha := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith) hl₀ hla
  have hb := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith)
    (sub_nonneg.mpr hab) (sub_le_self b ha_pos.le)
  exact ⟨(ha.mul hb).congr_val fun _ _ ↦ by rw [div_mul_div_comm], fun {t} ht ↦
    (tvNorm_mul_le_of_le ht ha hb (coshRatioMeasure_tvNorm_le_one hα₀ hα hl₀ hla ht)
      (coshRatioMeasure_tvNorm_le_one hα₀ hα (sub_nonneg.mpr hab) (sub_le_self b ha_pos.le) ht)
      zero_le_one).trans_eq (one_mul 1)⟩

/-- **Lemma `lemma_2` (i)** (`Proof_DNWR.tex:93,105-118`): for `0 < α ≤ 1 / 2`, `0 < l₁, l₂`,
and `0 ≤ l ≤ l₁, l₂`, `lemma_2_iMeasure α l l₁ l₂` inverts
`cosh(l s^α) * cosh((l₁ - l₂) s^α) / (cosh(l₁ s^α) * cosh(l₂ s^α))` with `tvNorm t ≤ 1`. -/
theorem lemma_2_i {α l l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₀ : 0 ≤ l) (hl₁ : l ≤ l₁) (hl₂ : l ≤ l₂) :
    IsCausalLaplaceMeasure (lemma_2_iMeasure α l l₁ l₂)
      (fun s ↦ Real.cosh (l * s ^ α) * Real.cosh ((l₁ - l₂) * s ^ α) /
        (Real.cosh (l₁ * s ^ α) * Real.cosh (l₂ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t → (lemma_2_iMeasure α l l₁ l₂).tvNorm t ≤ 1 := by
  rw [lemma_2_iMeasure_def]; by_cases h12 : l₁ ≤ l₂
  · rw [ite_eq_left h12]; have h := lemma_2_i_aux hα₀ hα hl₁_pos hl₀ hl₁ h12
    exact ⟨h.1.congr_val fun s _ ↦ by
      rw [show (l₂ - l₁) * s ^ α = -((l₁ - l₂) * s ^ α) by ring, Real.cosh_neg], h.2⟩
  · rw [ite_eq_right h12]; have h := lemma_2_i_aux hα₀ hα hl₂_pos hl₀ hl₂ (not_le.mp h12).le
    exact ⟨h.1.congr_val fun s _ ↦ by rw [mul_comm (Real.cosh (l₂ * s ^ α))], h.2⟩

/-- Causal measure realization for `lemma_2` (ii) (`Proof_DNWR.tex:95`). -/
def lemma_2_iiMeasure (α : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l : ℝ) :
    MeasureTheory.CausalKernelMeasure :=
  if _ : 3 ≤ n then (midCoshRatioProdMeasure α l n lVec).sub
    ((zeroCoshProdMeasure α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩)).mul
      (lemma_2_iMeasure α l (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩)))
  else MeasureTheory.CausalKernelMeasure.zero

private lemma prod_cosh_init {n : ℕ} (hn : 2 ≤ n) (lVec : Fin n → ℝ) (w : ℝ) :
    (∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * w)) =
      Real.cosh (lVec ⟨0, by omega⟩ * w) *
        ∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * w) := by
  have h : (∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * w)) =
      ∏ k : Fin ((n - 2) + 1), Real.cosh (lVec ⟨k.1, by omega⟩ * w) :=
    Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [h, Fin.prod_univ_succ]; rfl

private lemma prod_cosh_ends {n : ℕ} (hn : 3 ≤ n) (lVec : Fin n → ℝ) (w : ℝ) :
    (∏ k : Fin n, Real.cosh (lVec k * w)) = Real.cosh (lVec ⟨0, by omega⟩ * w) *
      (∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * w)) *
      Real.cosh (lVec ⟨n - 1, by omega⟩ * w) := by
  have h1 : (∏ k : Fin n, Real.cosh (lVec k * w)) =
      (∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * w)) *
        Real.cosh (lVec ⟨n - 1, by omega⟩ * w) := by
    have h2 : (∏ k : Fin n, Real.cosh (lVec k * w)) =
        ∏ k : Fin ((n - 1) + 1), Real.cosh (lVec ⟨k.1, by omega⟩ * w) :=
      Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
    rw [h2, Fin.prod_univ_castSucc]; rfl
  rw [h1, prod_cosh_init (by omega : 2 ≤ n) lVec w]

/-- **Lemma `lemma_2` (ii)** (`Proof_DNWR.tex:95,119-135`): for `0 < α ≤ 1 / 2`, `3 ≤ n`,
`0 < lVec k`, and `0 ≤ l ≤ lVec k`, `lemma_2_iiMeasure α n lVec l` inverts
`cosh(l s^α) * sinh(l₀ s^α) * sinh(l_{n-1} s^α) / ∏ k, cosh(l_k s^α)` with `tvNorm t ≤ 2`. -/
theorem lemma_2_ii {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl_pos : ∀ k, 0 < lVec k) (hl₀ : 0 ≤ l)
    (hlVec : ∀ k, l ≤ lVec k) :
    IsCausalLaplaceMeasure (lemma_2_iiMeasure α n lVec l)
      (fun s ↦ Real.cosh (l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) *
        Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α) /
        ∏ k : Fin n, Real.cosh (lVec k * s ^ α)) ∧
    ∀ {t : ℝ}, 0 ≤ t → (lemma_2_iiMeasure α n lVec l).tvNorm t ≤ 2 := by
  have hp1 := midCoshRatioProdMeasure_spec hα₀ hα hn lVec hl₀ hlVec hl_pos
  have hz := zeroCoshProdMeasure_spec hα₀ hα (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩)
    (fun _ ↦ hl_pos _)
  have hi := lemma_2_i hα₀ hα (hl_pos ⟨0, by omega⟩) (hl_pos ⟨n - 1, by omega⟩) hl₀
    (hlVec ⟨0, by omega⟩) (hlVec ⟨n - 1, by omega⟩)
  rw [lemma_2_iiMeasure, dite_eq_left hn]
  refine ⟨(hp1.1.sub (hz.1.mul hi.1)).congr_val fun s _ ↦ ?_, fun {t} ht ↦ ?_⟩
  · rw [prod_cosh_ends hn lVec (s ^ α)]
    field_simp [(Real.cosh_pos _).ne', (Finset.prod_pos fun _ _ ↦ Real.cosh_pos _).ne']
    rw [mul_sub, Real.cosh_sub]; ring
  · have htv2 := (tvNorm_mul_le_of_le ht hz.1 hi.1 (hz.2 ht) (hi.2 ht) zero_le_one).trans_eq
      (one_mul 1)
    linarith [hp1.2 ht, causalKernelMeasure_tvNorm_sub_le (midCoshRatioProdMeasure α l n lVec) _ ht
      (hp1.1.integrableOn_Icc t) ((hz.1.mul hi.1).integrableOn_Icc t)]

/-- Causal measure realization for `lemma_2` (iii) (`Proof_DNWR.tex:97`). -/
def lemma_2_iiiMeasure (α : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l : ℝ) :
    MeasureTheory.CausalKernelMeasure :=
  if _ : 3 ≤ n then (midCoshRatioProdMeasure α l n lVec).mul
    ((MeasureTheory.CausalKernelMeasure.dirac 1).add
      (MeasureTheory.CausalKernelMeasure.ofDensity
        (Real.sinhDiffCoshSinhKernel α (lVec ⟨0, by omega⟩) (lVec ⟨n - 1, by omega⟩))))
  else MeasureTheory.CausalKernelMeasure.zero

private lemma dirac_add_sinhDiff_spec {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    IsCausalLaplaceMeasure ((MeasureTheory.CausalKernelMeasure.dirac 1).add
      (MeasureTheory.CausalKernelMeasure.ofDensity (Real.sinhDiffCoshSinhKernel α l₁ l₂)))
      (fun s ↦ 1 + Real.sinh ((l₁ - l₂) * s ^ α) /
        (Real.cosh (l₁ * s ^ α) * Real.sinh (l₂ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t → ((MeasureTheory.CausalKernelMeasure.dirac 1).add
      (MeasureTheory.CausalKernelMeasure.ofDensity
        (Real.sinhDiffCoshSinhKernel α l₁ l₂))).tvNorm t ≤ 1 + |l₁ - l₂| / l₂ := by
  have hα₁ : α < 1 := by linarith
  have hcont := Real.continuous_sinhDiffCoshSinhKernel hα₀ hα₁ hl₁ hl₂
  refine ⟨(isCausalLaplaceMeasure_dirac 1).add (isCausalLaplaceMeasure_ofDensity
    ⟨hcont, fun _ ht ↦ Real.sinhDiffCoshSinhKernel_of_nonpos hα₀ hα₁ ht,
      fun _ hs ↦ exp_neg_mul_integrableOn hcont
        (Real.integrableOn_sinhDiffCoshSinhKernel_Ioi hα₀ hα₁ hl₁ hl₂) hs, fun s hs ↦ by
        simpa only [realLaplace_def, neg_mul] using
          Real.laplace_sinhDiffCoshSinhKernel hα₀ hα₁ hl₁ hl₂ hs⟩), fun {t} ht ↦ ?_⟩
  simp only [MeasureTheory.CausalKernelMeasure.tvNorm_def,
    MeasureTheory.CausalKernelMeasure.atom_add, MeasureTheory.CausalKernelMeasure.atom_dirac,
    MeasureTheory.CausalKernelMeasure.atom_ofDensity, add_zero, abs_one,
    MeasureTheory.CausalKernelMeasure.density_add,
    MeasureTheory.CausalKernelMeasure.density_dirac,
    MeasureTheory.CausalKernelMeasure.density_ofDensity, zero_add,
    intervalIntegral.integral_of_le ht]
  exact add_le_add le_rfl (Real.integral_abs_sinhDiffCoshSinhKernel_Ioc_le hα₀ hα hl₁ hl₂ ht)

/-- **Lemma `lemma_2` (iii)** (`Proof_DNWR.tex:97,136-138`): for `0 < α ≤ 1 / 2`, `3 ≤ n`,
`0 < lVec k`, and `0 ≤ l ≤ lVec k`, `lemma_2_iiiMeasure α n lVec l` inverts
`cosh(l s^α) * sinh(l₀ s^α) * cosh(l_{n-1} s^α) / ((∏_{k<n-1} cosh(l_k s^α)) sinh(l_{n-1} s^α))`
with `tvNorm t ≤ 1 + |lVec 0 - lVec ⟨n - 1, _⟩| / lVec ⟨n - 1, _⟩`. -/
theorem lemma_2_iii {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hn : 3 ≤ n) (lVec : Fin n → ℝ) (hl_pos : ∀ k, 0 < lVec k) (hl₀ : 0 ≤ l)
    (hlVec : ∀ k, l ≤ lVec k) : IsCausalLaplaceMeasure (lemma_2_iiiMeasure α n lVec l)
      (fun s ↦ Real.cosh (l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) *
        Real.cosh (lVec ⟨n - 1, by omega⟩ * s ^ α) /
        ((∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t → (lemma_2_iiiMeasure α n lVec l).tvNorm t ≤
        1 + |lVec ⟨0, by omega⟩ - lVec ⟨n - 1, by omega⟩| / lVec ⟨n - 1, by omega⟩ := by
  have hp31 := midCoshRatioProdMeasure_spec hα₀ hα hn lVec hl₀ hlVec hl_pos
  have hd1 := dirac_add_sinhDiff_spec hα₀ hα (hl_pos ⟨0, by omega⟩) (hl_pos ⟨n - 1, by omega⟩)
  rw [lemma_2_iiiMeasure, dite_eq_left hn]
  refine ⟨(hp31.1.mul hd1.1).congr_val fun s hs ↦ ?_, fun {t} ht ↦ (tvNorm_mul_le_of_le ht
    hp31.1 hd1.1 (hp31.2 ht) (hd1.2 ht) zero_le_one).trans_eq (one_mul _)⟩
  rw [prod_cosh_init (by omega : 2 ≤ n) lVec (s ^ α), sub_mul, Real.sinh_sub]
  set P := ∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * s ^ α)
  set c₀ := Real.cosh (lVec ⟨0, by omega⟩ * s ^ α)
  set sₙ := Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α)
  have hP : P ≠ 0 := (Finset.prod_pos fun _ _ ↦ Real.cosh_pos _).ne'
  have hc₀ : c₀ ≠ 0 := (Real.cosh_pos _).ne'
  have hsₙ : sₙ ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (hl_pos ⟨n - 1, by omega⟩) (Real.rpow_pos_of_pos hs α))).ne'
  field_simp [hP, hc₀, hsₙ]; ring

/-- Causal measure realization for `lemma_2` (iv) (`Proof_DNWR.tex:99`). -/
def lemma_2_ivMeasure (α : ℝ) (n : ℕ) (lVec : Fin n → ℝ) (l : ℝ) :
    MeasureTheory.CausalKernelMeasure :=
  if _ : 2 ≤ n then (zeroCoshProdMeasure α (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩)).mul
    ((sinhRatioMeasure α l (lVec ⟨n - 1, by omega⟩)).mul
      ((MeasureTheory.CausalKernelMeasure.dirac 1).add (MeasureTheory.CausalKernelMeasure.ofDensity
        (Real.sinhDiffCoshSinhKernel α (lVec ⟨0, by omega⟩) l))))
  else MeasureTheory.CausalKernelMeasure.zero

/-- **Lemma `lemma_2` (iv)** (`Proof_DNWR.tex:99,140-147`): for `0 < α ≤ 1 / 2`, `2 ≤ n`, and
`0 < l ≤ lVec k`, `lemma_2_ivMeasure α n lVec l` inverts
`cosh(l s^α) * sinh(l₀ s^α) / ((∏_{k<n-1} cosh(l_k s^α)) sinh(l_{n-1} s^α))` with
`tvNorm t ≤ lVec 0 / lVec ⟨n - 1, _⟩`. -/
theorem lemma_2_iv {α l : ℝ} {n : ℕ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hn : 2 ≤ n) (lVec : Fin n → ℝ) (hl : 0 < l) (hlVec : ∀ k, l ≤ lVec k) :
    IsCausalLaplaceMeasure (lemma_2_ivMeasure α n lVec l)
      (fun s ↦ Real.cosh (l * s ^ α) * Real.sinh (lVec ⟨0, by omega⟩ * s ^ α) /
        ((∏ k : Fin (n - 1), Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t →
      (lemma_2_ivMeasure α n lVec l).tvNorm t ≤ lVec ⟨0, by omega⟩ / lVec ⟨n - 1, by omega⟩ := by
  have hl_pos : ∀ k, 0 < lVec k := fun k ↦ hl.trans_le (hlVec k)
  have hmid := zeroCoshProdMeasure_spec hα₀ hα (n - 2) (fun k ↦ lVec ⟨k.1 + 1, by omega⟩)
    (fun _ ↦ hl_pos _)
  have hs := isCausalLaplaceMeasure_sinhRatioMeasure hα₀ (by linarith) hl.le
    (hlVec ⟨n - 1, by omega⟩) (hl_pos ⟨n - 1, by omega⟩)
  have hd2 := dirac_add_sinhDiff_spec hα₀ hα (hl_pos ⟨0, by omega⟩) hl
  rw [lemma_2_ivMeasure, dite_eq_left hn]
  refine ⟨(hmid.1.mul (hs.mul hd2.1)).congr_val fun s hs0 ↦ ?_, fun {t} ht ↦ ?_⟩
  · have hw : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
    rw [prod_cosh_init hn lVec (s ^ α), sub_mul, Real.sinh_sub]
    set P := ∏ k : Fin (n - 2), Real.cosh (lVec ⟨k.1 + 1, by omega⟩ * s ^ α)
    set c₀ := Real.cosh (lVec ⟨0, by omega⟩ * s ^ α)
    set sl := Real.sinh (l * s ^ α); set sₙ := Real.sinh (lVec ⟨n - 1, by omega⟩ * s ^ α)
    have hP : P ≠ 0 := (Finset.prod_pos fun _ _ ↦ Real.cosh_pos _).ne'
    have hc₀ : c₀ ≠ 0 := (Real.cosh_pos _).ne'
    have hsl : sl ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hl hw)).ne'
    have hsₙ : sₙ ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos (hl_pos ⟨n - 1, by omega⟩) hw)).ne'
    field_simp [hP, hc₀, hsl, hsₙ]; ring
  · have htv_s := sinhRatioMeasure_tvNorm_le_div hα₀ hα hl.le (hlVec ⟨n - 1, by omega⟩)
      (hl_pos ⟨n - 1, by omega⟩) ht (Or.inl hl)
    have htv_d : ((MeasureTheory.CausalKernelMeasure.dirac 1).add
        (MeasureTheory.CausalKernelMeasure.ofDensity
          (Real.sinhDiffCoshSinhKernel α (lVec ⟨0, by omega⟩) l))).tvNorm t ≤
        lVec ⟨0, by omega⟩ / l := by
      have hbd := hd2.2 ht; rw [abs_of_nonneg (sub_nonneg.mpr (hlVec ⟨0, by omega⟩))] at hbd
      calc _ ≤ 1 + (lVec ⟨0, by omega⟩ - l) / l := hbd
        _ = lVec ⟨0, by omega⟩ / l := by field_simp [hl.ne']; ring
    have htv_sd : ((sinhRatioMeasure α l (lVec ⟨n - 1, by omega⟩)).mul
        ((MeasureTheory.CausalKernelMeasure.dirac 1).add
          (MeasureTheory.CausalKernelMeasure.ofDensity
            (Real.sinhDiffCoshSinhKernel α (lVec ⟨0, by omega⟩) l)))).tvNorm t ≤
        lVec ⟨0, by omega⟩ / lVec ⟨n - 1, by omega⟩ :=
      (tvNorm_mul_le_of_le ht hs hd2.1 htv_s htv_d
        (div_nonneg hl.le (hl_pos ⟨n - 1, by omega⟩).le)).trans_eq (by field_simp [hl.ne'])
    exact (tvNorm_mul_le_of_le ht hmid.1 (hs.mul hd2.1) (hmid.2 ht) htv_sd
      zero_le_one).trans_eq (one_mul _)

end Lemma2

/-! ### 4. Repaired Diagonal Measure and Row-Sum Constants (`Proof_DNWR.tex:192-220`) -/

section SubdiffusionMatrixBounds

private noncomputable def coshSinhDiffStep (α h b : ℝ) :
    ℕ → ℝ → MeasureTheory.CausalKernelMeasure
  | 0, a =>
      if a ≤ b then
        if a = b then MeasureTheory.CausalKernelMeasure.zero
        else ((coshRatioMeasure α h a).mul (sinhRatioMeasure α (b - a) b)).neg
      else (coshRatioMeasure α h a).mul (sinhRatioMeasure α (a - b) b)
  | N + 1, a =>
      if a ≤ b then
        if a = b then MeasureTheory.CausalKernelMeasure.zero
        else ((coshRatioMeasure α h a).mul (sinhRatioMeasure α (b - a) b)).neg
      else if a ≤ 2 * b then
        (coshRatioMeasure α h a).mul (sinhRatioMeasure α (a - b) b)
      else if a ≤ 3 * b then
        ((coshRatioMeasure α (a - 2 * b + h) a).add
          (coshRatioMeasure α |a - 2 * b - h| a)).sub
          ((coshRatioMeasure α h a).mul (sinhRatioMeasure α (3 * b - a) b))
      else
        ((coshRatioMeasure α (a - 2 * b + h) a).add
          (coshRatioMeasure α |a - 2 * b - h| a)).add
          ((coshRatioMeasure α (a - 2 * b) a).mul (coshSinhDiffStep α h b N (a - 2 * b)))

/-- Causal measure realization inverting
`cosh(h s^α) * sinh((a - b) s^α) / (cosh(a s^α) * sinh(b s^α))` for `0 < α ≤ 1 / 2`, `0 < a`,
`0 < b`, and `0 ≤ h ≤ min a b` (`Proof_DNWR.tex:192` repair). -/
def coshSinhDiffMeasure (α h a b : ℝ) : MeasureTheory.CausalKernelMeasure :=
  coshSinhDiffStep α h b ⌊a / (2 * b)⌋₊ a

private lemma coshSinhDiffMeasure_def (α h a b : ℝ) :
    coshSinhDiffMeasure α h a b = coshSinhDiffStep α h b ⌊a / (2 * b)⌋₊ a := by rfl

private lemma coshSinhDiff_le_spec {α h a b : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hb : 0 < b) (hh₀ : 0 ≤ h) (hha : h ≤ a) (hab : a ≤ b) :
    IsCausalLaplaceMeasure
      (if a = b then MeasureTheory.CausalKernelMeasure.zero
       else ((coshRatioMeasure α h a).mul (sinhRatioMeasure α (b - a) b)).neg)
      (fun s ↦ Real.cosh (h * s ^ α) * Real.sinh ((a - b) * s ^ α) /
        (Real.cosh (a * s ^ α) * Real.sinh (b * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t →
      (if a = b then MeasureTheory.CausalKernelMeasure.zero
       else ((coshRatioMeasure α h a).mul (sinhRatioMeasure α (b - a) b)).neg).tvNorm t ≤
        (b - a) / b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨by simpa using isCausalLaplaceMeasure_zero.congr_val fun _ _ ↦ by simp,
      fun _ ↦ by simp⟩
  · have hc := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith) hh₀ hha
    have hs := isCausalLaplaceMeasure_sinhRatioMeasure hα₀ (by linarith)
      (sub_nonneg.mpr hab) (sub_le_self b (by linarith : 0 ≤ a)) hb
    rw [ite_eq_right hlt.ne]
    refine ⟨(hc.mul hs).neg.congr_val fun s _ ↦ ?_, fun {t} ht ↦ ?_⟩
    · rw [← show -Real.sinh ((b - a) * s ^ α) = Real.sinh ((a - b) * s ^ α) by
        rw [← Real.sinh_neg, show -((b - a) * s ^ α) = (a - b) * s ^ α by ring]]; ring
    · rw [MeasureTheory.CausalKernelMeasure.tvNorm_neg]
      exact (tvNorm_mul_le_of_le ht hc hs (coshRatioMeasure_tvNorm_le_one hα₀ hα hh₀ hha ht)
        (sinhRatioMeasure_tvNorm_le_div hα₀ hα (sub_nonneg.mpr hab) (sub_le_self b (by linarith))
          hb ht (Or.inl (sub_pos.mpr hlt))) zero_le_one).trans_eq (one_mul _)

private lemma coshSinhDiff_le_two_spec {α h a b : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hb : 0 < b) (hh₀ : 0 ≤ h) (hha : h ≤ a) (hba : b < a) (_ha2 : a ≤ 2 * b) :
    IsCausalLaplaceMeasure ((coshRatioMeasure α h a).mul (sinhRatioMeasure α (a - b) b))
      (fun s ↦ Real.cosh (h * s ^ α) * Real.sinh ((a - b) * s ^ α) /
        (Real.cosh (a * s ^ α) * Real.sinh (b * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t →
      ((coshRatioMeasure α h a).mul (sinhRatioMeasure α (a - b) b)).tvNorm t ≤ 1 + a / b := by
  have hc := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith) hh₀ hha
  have hs := isCausalLaplaceMeasure_sinhRatioMeasure hα₀ (by linarith)
    (sub_nonneg.mpr hba.le) (by linarith : a - b ≤ b) hb
  refine ⟨(hc.mul hs).congr_val fun _ _ ↦ by ring, fun {t} ht ↦ ?_⟩
  have hle : (a - b) / b ≤ 1 + a / b := by
    have : (a - b) / b = a / b - 1 := by field_simp [hb.ne']
    linarith
  exact (tvNorm_mul_le_of_le ht hc hs (coshRatioMeasure_tvNorm_le_one hα₀ hα hh₀ hha ht)
    (sinhRatioMeasure_tvNorm_le_div hα₀ hα (sub_nonneg.mpr hba.le) (by linarith : a - b ≤ b)
      hb ht (Or.inl (sub_pos.mpr hba))) zero_le_one).trans ((one_mul _).le.trans hle)

private lemma cosh_pair_measure_spec {α h a b : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hb : 0 < b) (hh₀ : 0 ≤ h) (hhb : h ≤ b) (ha2 : 2 * b < a) :
    IsCausalLaplaceMeasure
      ((coshRatioMeasure α (a - 2 * b + h) a).add (coshRatioMeasure α |a - 2 * b - h| a))
      (fun s ↦ 2 * Real.cosh ((a - 2 * b) * s ^ α) * Real.cosh (h * s ^ α) /
        Real.cosh (a * s ^ α)) ∧
    ∀ {t : ℝ}, 0 ≤ t →
      ((coshRatioMeasure α (a - 2 * b + h) a).add
        (coshRatioMeasure α |a - 2 * b - h| a)).tvNorm t ≤ 2 := by
  have hp1_nn : 0 ≤ a - 2 * b + h := by linarith
  have hp1_le : a - 2 * b + h ≤ a := by linarith
  have hp2_le : |a - 2 * b - h| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc1 := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith) hp1_nn hp1_le
  have hc2 := isCausalLaplaceMeasure_coshRatioMeasure hα₀ (by linarith) (abs_nonneg _) hp2_le
  refine ⟨(hc1.add hc2).congr_val fun s _ ↦ ?_, fun {t} ht ↦ ?_⟩
  · have hca : Real.cosh (|a - 2 * b - h| * s ^ α) = Real.cosh ((a - 2 * b - h) * s ^ α) := by
      rcases abs_choice (a - 2 * b - h) with h1 | h1 <;> [rw [h1]; rw [h1, neg_mul, Real.cosh_neg]]
    rw [← add_div, hca, show (a - 2 * b + h) * s ^ α = (a - 2 * b) * s ^ α + h * s ^ α by ring,
      show (a - 2 * b - h) * s ^ α = (a - 2 * b) * s ^ α - h * s ^ α by ring,
      Real.cosh_add, Real.cosh_sub]; ring
  · have hadd := (coshRatioMeasure α _ _).tvNorm_add_le _ ht
      (hc1.integrableOn_Icc t) (hc2.integrableOn_Icc t)
    linarith [coshRatioMeasure_tvNorm_le_one hα₀ hα hp1_nn hp1_le ht,
      coshRatioMeasure_tvNorm_le_one hα₀ hα (abs_nonneg _) hp2_le ht]

private lemma coshSinhDiff_alg_step {h a b w : ℝ} (hca : Real.cosh (a * w) ≠ 0)
    (hsb : Real.sinh (b * w) ≠ 0) :
    2 * Real.cosh ((a - 2 * b) * w) * Real.cosh (h * w) / Real.cosh (a * w) -
      Real.cosh (h * w) / Real.cosh (a * w) *
        (Real.sinh ((3 * b - a) * w) / Real.sinh (b * w)) =
      Real.cosh (h * w) * Real.sinh ((a - b) * w) /
        (Real.cosh (a * w) * Real.sinh (b * w)) := by
  rw [show (3 * b - a) * w = b * w - (a - 2 * b) * w by ring,
    show (a - b) * w = (a - 2 * b) * w + b * w by ring, Real.sinh_sub, Real.sinh_add]
  set ca := Real.cosh (a * w); set ch := Real.cosh (h * w)
  set cd := Real.cosh ((a - 2 * b) * w); set sd := Real.sinh ((a - 2 * b) * w)
  set cb := Real.cosh (b * w); set sb := Real.sinh (b * w)
  field_simp [hca, hsb]; ring

private lemma coshSinhDiff_alg_rec {h a b w : ℝ} (hca : Real.cosh (a * w) ≠ 0)
    (hcd : Real.cosh ((a - 2 * b) * w) ≠ 0) (hsb : Real.sinh (b * w) ≠ 0) :
    2 * Real.cosh ((a - 2 * b) * w) * Real.cosh (h * w) / Real.cosh (a * w) +
      Real.cosh ((a - 2 * b) * w) / Real.cosh (a * w) *
        (Real.cosh (h * w) * Real.sinh ((a - 2 * b - b) * w) /
          (Real.cosh ((a - 2 * b) * w) * Real.sinh (b * w))) =
      Real.cosh (h * w) * Real.sinh ((a - b) * w) /
        (Real.cosh (a * w) * Real.sinh (b * w)) := by
  rw [show (a - 2 * b - b) * w = (a - 2 * b) * w - b * w by ring,
    show (a - b) * w = (a - 2 * b) * w + b * w by ring, Real.sinh_sub, Real.sinh_add]
  set ca := Real.cosh (a * w); set ch := Real.cosh (h * w)
  set cd := Real.cosh ((a - 2 * b) * w); set sd := Real.sinh ((a - 2 * b) * w)
  set cb := Real.cosh (b * w); set sb := Real.sinh (b * w)
  field_simp [hca, hcd, hsb]; ring

private lemma coshSinhDiffStep_spec {α h b : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (hb : 0 < b) (hh₀ : 0 ≤ h) (hhb : h ≤ b) :
    ∀ (N : ℕ) (a : ℝ), 0 < a → h ≤ a → a ≤ ((N : ℝ) + 1) * (2 * b) →
      IsCausalLaplaceMeasure (coshSinhDiffStep α h b N a)
        (fun s ↦ Real.cosh (h * s ^ α) * Real.sinh ((a - b) * s ^ α) /
          (Real.cosh (a * s ^ α) * Real.sinh (b * s ^ α))) ∧
      ∀ {t : ℝ}, 0 ≤ t → (coshSinhDiffStep α h b N a).tvNorm t ≤
        if a ≤ b then (b - a) / b else 1 + a / b
  | 0, a, _, hha, haN => by
    rw [coshSinhDiffStep]; by_cases hab : a ≤ b
    · simpa [ite_eq_left hab] using coshSinhDiff_le_spec hα₀ hα hb hh₀ hha hab
    · simp only [ite_eq_right hab]
      exact coshSinhDiff_le_two_spec hα₀ hα hb hh₀ hha (not_le.mp hab) (by simpa using haN)
  | N + 1, a, _, hha, haN => by
    have hα₁ : α < 1 := by linarith
    rw [coshSinhDiffStep]; by_cases hab : a ≤ b
    · simpa [ite_eq_left hab] using coshSinhDiff_le_spec hα₀ hα hb hh₀ hha hab
    · simp only [ite_eq_right hab]; by_cases ha2 : a ≤ 2 * b
      · rw [ite_eq_left ha2]; exact coshSinhDiff_le_two_spec hα₀ hα hb hh₀ hha (not_le.mp hab) ha2
      · rw [ite_eq_right ha2]
        have hadd := cosh_pair_measure_spec hα₀ hα hb hh₀ hhb (not_le.mp ha2)
        by_cases ha3 : a ≤ 3 * b
        · rw [ite_eq_left ha3]
          have hc3 := isCausalLaplaceMeasure_coshRatioMeasure hα₀ hα₁ hh₀ hha
          have hs3 := isCausalLaplaceMeasure_sinhRatioMeasure hα₀ hα₁
            (sub_nonneg.mpr ha3) (by linarith) hb
          refine ⟨(hadd.1.sub (hc3.mul hs3)).congr_val fun s hs0 ↦ coshSinhDiff_alg_step
            (Real.cosh_pos _).ne'
            (Real.sinh_pos_iff.mpr (mul_pos hb (Real.rpow_pos_of_pos hs0 α))).ne',
            fun {t} ht ↦ ?_⟩
          have htmul := (tvNorm_mul_le_of_le ht hc3 hs3
            (coshRatioMeasure_tvNorm_le_one hα₀ hα hh₀ hha ht)
            (sinhRatioMeasure_tvNorm_le_div hα₀ hα (sub_nonneg.mpr ha3) (by linarith)
              hb ht (Or.inr (by linarith))) zero_le_one).trans_eq (one_mul _)
          have hsub := causalKernelMeasure_tvNorm_sub_le _ _ ht
            (hadd.1.integrableOn_Icc t) ((hc3.mul hs3).integrableOn_Icc t)
          have h2ab : 2 ≤ a / b := (le_div_iff₀ hb).mpr (by linarith)
          have halg : 2 + (3 * b - a) / b = 5 - a / b := by field_simp [hb.ne']; ring
          linarith [hadd.2 ht]
        · rw [ite_eq_right ha3]
          have hrec := coshSinhDiffStep_spec hα₀ hα hb hh₀ hhb N (a - 2 * b)
            (by linarith) (by linarith) (by push_cast at haN; linarith)
          have hcm := isCausalLaplaceMeasure_coshRatioMeasure hα₀ hα₁
            (by linarith : 0 ≤ a - 2 * b) (by linarith : a - 2 * b ≤ a)
          refine ⟨(hadd.1.add (hcm.mul hrec.1)).congr_val fun s hs0 ↦ coshSinhDiff_alg_rec
            (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'
            (Real.sinh_pos_iff.mpr (mul_pos hb (Real.rpow_pos_of_pos hs0 α))).ne',
            fun {t} ht ↦ ?_⟩
          have htrec := hrec.2 ht
          rw [ite_eq_right (by linarith : ¬(a - 2 * b ≤ b))] at htrec
          have htmul := (tvNorm_mul_le_of_le ht hcm hrec.1
            (coshRatioMeasure_tvNorm_le_one hα₀ hα (by linarith) (by linarith) ht)
            htrec zero_le_one).trans_eq (one_mul _)
          have hadd_le := ((coshRatioMeasure α (a - 2 * b + h) a).add
            (coshRatioMeasure α |a - 2 * b - h| a)).tvNorm_add_le _ ht
            (hadd.1.integrableOn_Icc t) ((hcm.mul hrec.1).integrableOn_Icc t)
          have halg : 2 + (1 + (a - 2 * b) / b) = 1 + a / b := by field_simp [hb.ne']; ring
          linarith [hadd.2 ht]

/-- Laplace-transform specification and total-variation bound for `coshSinhDiffMeasure`. -/
theorem coshSinhDiffMeasure_spec {α h a b : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1 / 2)
    (ha : 0 < a) (hb : 0 < b) (hh₀ : 0 ≤ h) (hha : h ≤ a) (hhb : h ≤ b) :
    IsCausalLaplaceMeasure (coshSinhDiffMeasure α h a b)
      (fun s ↦ Real.cosh (h * s ^ α) * Real.sinh ((a - b) * s ^ α) /
        (Real.cosh (a * s ^ α) * Real.sinh (b * s ^ α))) ∧
    ∀ {t : ℝ}, 0 ≤ t → (coshSinhDiffMeasure α h a b).tvNorm t ≤
      if a ≤ b then (b - a) / b else 1 + a / b := by
  rw [coshSinhDiffMeasure_def]
  have hlt : a / (2 * b) < ((⌊a / (2 * b)⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one (a / (2 * b))
  exact coshSinhDiffStep_spec hα₀ hα hb hh₀ hhb ⌊a / (2 * b)⌋₊ a ha hha
    ((div_lt_iff₀ (mul_pos two_pos hb)).mp hlt).le


end SubdiffusionMatrixBounds

end Papers.arxiv_2301_12909

end
