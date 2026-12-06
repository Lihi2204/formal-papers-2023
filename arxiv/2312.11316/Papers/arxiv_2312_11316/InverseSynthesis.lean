module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Vito Difonzo, Luciano Lopez, Sabrina
   Francesca Pellegrino, "Physics Informed Neural Networks for an Inverse Problem in Peridynamic
   Models", arXiv:2312.11316, https://arxiv.org/abs/2312.11316. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2312_11316.BenchmarkKernels
public import Papers.arxiv_2312_11316.LossAndScheduler
public import Papers.arxiv_2312_11316.PeridynamicModel
public import Papers.arxiv_2312_11316.RbfNetwork

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# End-to-End Synthesis of the Peridynamic Inverse Problem and RBF-iPINN Method

This module unites the analytical peridynamic wave theory, serialized RBF-iPINN architecture,
composite physics-informed loss functionals, quadratic learning rate scheduler, and benchmark
micromodulus kernels from Difonzo, Lopez, and Pellegrino (`arXiv:2312.11316`).

## Main declarations

- **Inverse-problem identifiability and necessity of kernel symmetry**:
  `eq_at_continuousAt_of_dispersiveIntegral_eq`,
  `eq_of_isAdmissibleMicromodulus_of_continuous_of_dispersionFreq_eq`,
  `eq_of_isAdmissibleMicromodulus_of_continuous_of_standingWave`,
  `exists_distinct_nonneg_finiteHorizon_same_dispersiveIntegral`.
- **Architectural solution symmetry and Cybenko universal approximation**:
  `RbfIpinnNet.evalSol_even_of_evalKernel_even`, `solSymLoss_eq_zero_of_evalKernel_even`,
  `exists_sigmoid_solChain_approx_compact`, `exists_rbfIpinn_evalSol_approx_rect`,
  `zeroBiasRbfKernelBranch`, `exists_paperArch_kernelBranch_rbfIpinn_approx_ex3StandingWave`.
- **Unified architecture, benchmark suite, and exact-solution minimality**:
  `rbfIpinn_paperArch_synthesis`, `paperDefaultRbfIpinn_endToEnd`,
  `benchmarkKernels_admissible_summary`, `ex3GaussianKernel_inverse_synthesis`.

## Source correspondence

Synthesizes `peridynamicPinn.tex` (`arXiv:2312.11316v1`):
- Section 1 (Eqs. (1.1), (1.2), (1.3), (1.4), (1.5), and informal uniqueness discussion at lines
  229–230): supporting Fourier-analytic uniqueness theorems for even micromodulus kernels from
  dispersive wave spectra and non-uniqueness without evenness.
- Section 2.1 & Section 3 (Eqs. (3.2a), (3.2b), Figure 2, Eqs. (3.4), (3.5), and Cybenko citation
  at line 248): serialized RBF-iPINN branch admissibility, spatial reflection invariance of
  `θ(x, t)` induced by even `C(x)`, supporting single-hidden-layer (`solChain.hiddenLength = 1`)
  compact-set universal approximation theorems via `Real.sigmoid`, and end-to-end properties of
  `paperDefaultRbfIpinn`.
- Section 4 (Example 4.1, Example 4.2, Example 4.3): unified benchmark admissibility summary and
  exact zero-loss global optimality plus unique identifiability for the Gaussian micromodulus
  kernel in Eq. (4.4).

## Formalization notes

1. All PDE residuals, standing waves, and inverse uniqueness statements use the sign-repaired wave
   equation `IsPeridynamicWaveSolution` (`∂_{tt} θ = -peridynamicOp C θ`) established in
   `Papers.arxiv_2312_11316.PeridynamicModel`.
2. `arXiv:2312.11316v1` is an applied numerical/PDE preprint containing no formal theorem
   environments. The Fourier inverse-uniqueness theorems (`InverseIdentifiability`) and the
   single-hidden-layer Cybenko universal approximation theorems (`SolutionApproximation`) are
   supporting mathematical results proved in Lean 4 to substantiate the preprint's informal
   well-posedness/uniqueness remarks (`peridynamicPinn.tex`, lines 229–230) and citation of
   Cybenko (1989) (`peridynamicPinn.tex`, line 248).
-/

public section

namespace Papers.arxiv_2312_11316

open MeasureTheory Filter Topology Real
open scoped FourierTransform RealInnerProductSpace

/-! ### Inverse-Problem Identifiability and Necessity of Kernel Evenness -/

section InverseIdentifiability

private lemma integrable_cos_mul_real {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g) (k : ℝ) :
    MeasureTheory.Integrable (fun ξ : ℝ ↦ Real.cos (k * ξ) * g ξ) := by
  refine hg.bdd_mul (c := 1)
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma integrable_sin_mul_real {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g) (k : ℝ) :
    MeasureTheory.Integrable (fun ξ : ℝ ↦ Real.sin (k * ξ) * g ξ) := by
  refine hg.bdd_mul (c := 1)
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma integral_sin_mul_even_real {g : ℝ → ℝ} (hg_even : IsEvenKernel g) (k : ℝ) :
    ∫ ξ : ℝ, Real.sin (k * ξ) * g ξ = 0 := by
  have hneg : (∫ ξ : ℝ, Real.sin (k * (-ξ)) * g (-ξ)) = ∫ ξ : ℝ, Real.sin (k * ξ) * g ξ :=
    MeasureTheory.integral_neg_eq_self (fun ξ : ℝ ↦ Real.sin (k * ξ) * g ξ) MeasureTheory.volume
  have hodd : (∫ ξ : ℝ, Real.sin (k * (-ξ)) * g (-ξ)) = -∫ ξ : ℝ, Real.sin (k * ξ) * g ξ := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [mul_neg, Real.sin_neg, hg_even ξ]
    ring
  linarith

private lemma fourier_ofReal_even_eq {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g)
    (hg_even : IsEvenKernel g) (w : ℝ) :
    (𝓕 (fun ξ : ℝ ↦ (g ξ : ℂ)) w) =
      ((∫ ξ : ℝ, Real.cos (2 * Real.pi * w * ξ) * g ξ : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hsplit :
      (fun ξ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪ξ, w⟫) * Complex.I) • (g ξ : ℂ)) =
        fun ξ : ℝ ↦
          ((Real.cos (2 * Real.pi * w * ξ) * g ξ : ℝ) : ℂ) -
            ((Real.sin (2 * Real.pi * w * ξ) * g ξ : ℝ) : ℂ) * Complex.I := by
    ext ξ
    have hinner : ⟪ξ, w⟫ = ξ * w := mul_comm w ξ
    have harg : (↑(-2 * Real.pi * ⟪ξ, w⟫) : ℂ) = ↑(-2 * Real.pi * w * ξ) := by
      rw [hinner]
      push_cast
      ring
    have hcos : Real.cos (-2 * Real.pi * w * ξ) = Real.cos (2 * Real.pi * w * ξ) := by
      rw [← Real.cos_neg]
      ring_nf
    have hsin : Real.sin (-2 * Real.pi * w * ξ) = -Real.sin (2 * Real.pi * w * ξ) := by
      rw [← Real.sin_neg]
      ring_nf
    rw [smul_eq_mul, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos, hsin]
    push_cast
    ring
  rw [hsplit, MeasureTheory.integral_sub
    (f := fun ξ : ℝ ↦ ((Real.cos (2 * Real.pi * w * ξ) * g ξ : ℝ) : ℂ))
    (g := fun ξ : ℝ ↦ ((Real.sin (2 * Real.pi * w * ξ) * g ξ : ℝ) : ℂ) * Complex.I)
    (integrable_cos_mul_real hg (2 * Real.pi * w)).ofReal
    ((integrable_sin_mul_real hg (2 * Real.pi * w)).ofReal.mul_const Complex.I),
    MeasureTheory.integral_mul_const]
  have hre1 : (∫ a : ℝ, ((Real.cos (2 * Real.pi * w * a) * g a : ℝ) : ℂ)) =
      ((∫ ξ : ℝ, Real.cos (2 * Real.pi * w * ξ) * g ξ : ℝ) : ℂ) :=
    integral_ofReal
  have him1 : (∫ a : ℝ, ((Real.sin (2 * Real.pi * w * a) * g a : ℝ) : ℂ)) =
      ((∫ ξ : ℝ, Real.sin (2 * Real.pi * w * ξ) * g ξ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hre1, him1, integral_sin_mul_even_real hg_even (2 * Real.pi * w)]
  simp

/-- **Fourier-Analytic Local Uniqueness for the Peridynamic Inverse Problem**:
if two integrable even micromodulus kernels `C₁` and `C₂` have identical dispersive integrals
`∫ ξ, (1 - Real.cos (k * ξ)) * C₁ ξ = ∫ ξ, (1 - Real.cos (k * ξ)) * C₂ ξ` for every nonzero
wavenumber `k ≠ 0`, then `C₁ x = C₂ x` at every point `x : ℝ` where `C₁` and `C₂` are continuous.
-/
theorem eq_at_continuousAt_of_dispersiveIntegral_eq {C₁ C₂ : ℝ → ℝ}
    (hC₁ : MeasureTheory.Integrable C₁) (hC₂ : MeasureTheory.Integrable C₂)
    (hEven₁ : IsEvenKernel C₁) (hEven₂ : IsEvenKernel C₂)
    (hDisp : ∀ k : ℝ, k ≠ 0 →
      ∫ ξ, (1 - Real.cos (k * ξ)) * C₁ ξ = ∫ ξ, (1 - Real.cos (k * ξ)) * C₂ ξ)
    {x : ℝ} (hx₁ : ContinuousAt C₁ x) (hx₂ : ContinuousAt C₂ x) :
    C₁ x = C₂ x := by
  let g : ℝ → ℝ := fun ξ ↦ C₁ ξ - C₂ ξ
  have hg_int : MeasureTheory.Integrable g := hC₁.sub hC₂
  have hg_even : IsEvenKernel g := fun ξ ↦ by simp [g, hEven₁ ξ, hEven₂ ξ]
  have hcos_eq_total : ∀ k : ℝ, k ≠ 0 →
      ∫ ξ : ℝ, Real.cos (k * ξ) * g ξ = ∫ ξ : ℝ, g ξ := by
    intro k hk
    have hsub1 : (∫ ξ, (1 - Real.cos (k * ξ)) * C₁ ξ) =
        (∫ ξ, C₁ ξ) - ∫ ξ, Real.cos (k * ξ) * C₁ ξ := by
      rw [← MeasureTheory.integral_sub hC₁ (integrable_cos_mul_real hC₁ k)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      ring
    have hsub2 : (∫ ξ, (1 - Real.cos (k * ξ)) * C₂ ξ) =
        (∫ ξ, C₂ ξ) - ∫ ξ, Real.cos (k * ξ) * C₂ ξ := by
      rw [← MeasureTheory.integral_sub hC₂ (integrable_cos_mul_real hC₂ k)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      ring
    have hd := hDisp k hk
    rw [hsub1, hsub2] at hd
    have hdiff_cos : (∫ ξ : ℝ, Real.cos (k * ξ) * g ξ) =
        (∫ ξ, Real.cos (k * ξ) * C₁ ξ) - ∫ ξ, Real.cos (k * ξ) * C₂ ξ := by
      rw [← MeasureTheory.integral_sub (integrable_cos_mul_real hC₁ k)
        (integrable_cos_mul_real hC₂ k)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp [g]
      ring
    have hdiff_tot : (∫ ξ : ℝ, g ξ) = (∫ ξ, C₁ ξ) - ∫ ξ, C₂ ξ :=
      MeasureTheory.integral_sub hC₁ hC₂
    linarith
  let G : ℝ → ℂ := fun ξ ↦ (g ξ : ℂ)
  have hG_int : MeasureTheory.Integrable G := hg_int.ofReal
  have hG_cont : ContinuousAt G x := Complex.continuous_ofReal.continuousAt.comp (hx₁.sub hx₂)
  have hRL : Filter.Tendsto (fun w : ℝ ↦ 𝓕 G w) Filter.atTop (nhds 0) :=
    (Real.zero_at_infty_fourier G).mono_left atTop_le_cocompact
  have hconst_tendsto : Filter.Tendsto (fun _ : ℝ ↦ ((∫ ξ : ℝ, g ξ : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    refine hRL.congr' ?_
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with w hw
    have hk : 2 * Real.pi * w ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt hw)
    rw [fourier_ofReal_even_eq hg_int hg_even w, hcos_eq_total (2 * Real.pi * w) hk]
  have htot_zero_c : ((∫ ξ : ℝ, g ξ : ℝ) : ℂ) = 0 := tendsto_const_nhds_iff.mp hconst_tendsto
  have htot_zero : ∫ ξ : ℝ, g ξ = 0 := Complex.ofReal_eq_zero.mp htot_zero_c
  have hF_zero : 𝓕 G = 0 := by
    ext w
    rw [fourier_ofReal_even_eq hg_int hg_even w]
    by_cases hw : w = 0
    · subst hw
      simp [htot_zero]
    · have hk : 2 * Real.pi * w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hw
      rw [hcos_eq_total (2 * Real.pi * w) hk, htot_zero]
      simp
  have hF_int : MeasureTheory.Integrable (𝓕 G) := by
    rw [hF_zero]
    exact MeasureTheory.integrable_zero _ _ _
  have hinv := hG_int.fourierInv_fourier_eq hF_int hG_cont
  have hinv0 : 𝓕⁻ (𝓕 G) x = 0 := by
    rw [hF_zero, Real.fourierInv_eq']
    simp
  have hGx : G x = 0 := hinv.symm.trans hinv0
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hGx)

/-- **Global Uniqueness of Continuous Admissible Micromodulus Kernels from Dispersion**:
two continuous admissible micromodulus kernels `C₁` and `C₂` that share the same dispersion
frequency `dispersionFreq C₁ k = dispersionFreq C₂ k` for all nonzero wavenumbers `k ≠ 0` are
identically equal everywhere on `ℝ`. -/
theorem eq_of_isAdmissibleMicromodulus_of_continuous_of_dispersionFreq_eq {C₁ C₂ : ℝ → ℝ}
    (hAdm₁ : IsAdmissibleMicromodulus C₁) (hAdm₂ : IsAdmissibleMicromodulus C₂)
    (hCont₁ : Continuous C₁) (hCont₂ : Continuous C₂)
    (hFreq : ∀ k : ℝ, k ≠ 0 → dispersionFreq C₁ k = dispersionFreq C₂ k) :
    C₁ = C₂ := by
  ext x
  refine eq_at_continuousAt_of_dispersiveIntegral_eq hAdm₁.1 hAdm₂.1 hAdm₁.2.2.1 hAdm₂.2.2.1
    (fun k hk ↦ ?_) hCont₁.continuousAt hCont₂.continuousAt
  rw [← dispersionFreq_sq hAdm₁.2.1 k, ← dispersionFreq_sq hAdm₂.2.1 k, hFreq k hk]

/-- **Global Uniqueness of Continuous Admissible Kernels from Standing-Wave Observations**:
if two continuous admissible micromodulus kernels `C₁` and `C₂` admit a common standing-wave
solution `x t ↦ Real.cos (k * x) * Real.cos (ω k * t)` for every nonzero wavenumber `k ≠ 0`,
then `C₁ = C₂` everywhere on `ℝ`. -/
theorem eq_of_isAdmissibleMicromodulus_of_continuous_of_standingWave {C₁ C₂ : ℝ → ℝ}
    (hAdm₁ : IsAdmissibleMicromodulus C₁) (hAdm₂ : IsAdmissibleMicromodulus C₂)
    (hCont₁ : Continuous C₁) (hCont₂ : Continuous C₂)
    (ω : ℝ → ℝ)
    (hWave₁ : ∀ k : ℝ, k ≠ 0 →
      IsPeridynamicWaveSolution C₁ (fun x t ↦ Real.cos (k * x) * Real.cos (ω k * t)))
    (hWave₂ : ∀ k : ℝ, k ≠ 0 →
      IsPeridynamicWaveSolution C₂ (fun x t ↦ Real.cos (k * x) * Real.cos (ω k * t))) :
    C₁ = C₂ := by
  ext x
  refine eq_at_continuousAt_of_dispersiveIntegral_eq hAdm₁.1 hAdm₂.1 hAdm₁.2.2.1 hAdm₂.2.2.1
    (fun k hk ↦ ?_) hCont₁.continuousAt hCont₂.continuousAt
  have h1 := (hWave₁ k hk).2 0 0
  have h2 := (hWave₂ k hk).2 0 0
  rw [iteratedDeriv_two_standingWave] at h1 h2
  have hop1 : peridynamicOp C₁ (fun y ↦ Real.cos (k * y) * Real.cos (ω k * 0)) 0 =
      ∫ ξ, (1 - Real.cos (k * ξ)) * C₁ ξ := by
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [peridynamicOp_cos hAdm₁.1 hAdm₁.2.2.1 k 0, mul_zero, Real.cos_zero, mul_one]
  have hop2 : peridynamicOp C₂ (fun y ↦ Real.cos (k * y) * Real.cos (ω k * 0)) 0 =
      ∫ ξ, (1 - Real.cos (k * ξ)) * C₂ ξ := by
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [peridynamicOp_cos hAdm₂.1 hAdm₂.2.2.1 k 0, mul_zero, Real.cos_zero, mul_one]
  rw [hop1] at h1
  rw [hop2] at h2
  linarith

/-- **Necessity of Kernel Evenness for Inverse Identifiability**:
without the evenness constraint `IsEvenKernel C`, distinct continuous, integrable, nonnegative,
dispersive, asymptotically decaying, finite-horizon kernels (satisfying all hypotheses of
`eq_of_isAdmissibleMicromodulus_of_continuous_of_dispersionFreq_eq` except `IsEvenKernel`) can
produce identical dispersive integrals and identical dispersion frequencies for every wavenumber
`k : ℝ`. -/
theorem exists_distinct_nonneg_finiteHorizon_same_dispersiveIntegral :
    ∃ C₁ C₂ : ℝ → ℝ,
      Continuous C₁ ∧ Continuous C₂ ∧
      MeasureTheory.Integrable C₁ ∧ MeasureTheory.Integrable C₂ ∧
      (∀ ξ : ℝ, 0 ≤ C₁ ξ) ∧ (∀ ξ : ℝ, 0 ≤ C₂ ξ) ∧
      IsDispersiveKernel C₁ ∧ IsDispersiveKernel C₂ ∧
      HasAsymptoticDecay C₁ ∧ HasAsymptoticDecay C₂ ∧
      HasFiniteHorizon C₁ 1 ∧ HasFiniteHorizon C₂ 1 ∧
      ¬ IsEvenKernel C₁ ∧ ¬ IsEvenKernel C₂ ∧
      C₁ ≠ C₂ ∧
      (∀ k : ℝ, ∫ ξ, (1 - Real.cos (k * ξ)) * C₁ ξ =
        ∫ ξ, (1 - Real.cos (k * ξ)) * C₂ ξ) ∧
      (∀ k : ℝ, dispersionFreq C₁ k = dispersionFreq C₂ k) := by
  let C₁ : ℝ → ℝ := fun ξ ↦ max 0 (1 - |2 * ξ - 1|)
  let C₂ : ℝ → ℝ := fun ξ ↦ C₁ (-ξ)
  have hCont₁ : Continuous C₁ := by fun_prop
  have hCont₂ : Continuous C₂ := hCont₁.comp continuous_neg
  have hNN₁ : ∀ ξ : ℝ, 0 ≤ C₁ ξ := fun ξ ↦ le_max_left 0 _
  have hNN₂ : ∀ ξ : ℝ, 0 ≤ C₂ ξ := fun ξ ↦ hNN₁ (-ξ)
  have hFH₁ : HasFiniteHorizon C₁ 1 := by
    refine ⟨zero_lt_one, fun ξ hξ ↦ ?_⟩
    dsimp [C₁]
    rw [max_eq_left_iff, sub_nonpos]
    rcases lt_abs.mp hξ with h | h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have hFH₂ : HasFiniteHorizon C₂ 1 :=
    ⟨zero_lt_one, fun ξ hξ ↦ hFH₁.2 (-ξ) (by rwa [abs_neg])⟩
  have hInt₁ : MeasureTheory.Integrable C₁ := by
    have heq : C₁ = Set.indicator (Set.Icc (-1 : ℝ) 1) C₁ := by
      ext ξ
      by_cases h : ξ ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        refine hFH₁.2 ξ ?_
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h)
    rw [heq]
    exact hCont₁.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hInt₂ : MeasureTheory.Integrable C₂ := hInt₁.comp_neg
  have hDisp₁ : IsDispersiveKernel C₁ :=
    isDispersiveKernel_of_nonneg_of_continuousAt_pos hInt₁ hNN₁ (ξ₀ := 1 / 2)
      hCont₁.continuousAt (by norm_num [C₁])
  have hDisp₂ : IsDispersiveKernel C₂ :=
    isDispersiveKernel_of_nonneg_of_continuousAt_pos hInt₂ hNN₂ (ξ₀ := -(1 / 2))
      hCont₂.continuousAt (by norm_num [C₂, C₁])
  have hDecay₁ : HasAsymptoticDecay C₁ := hasAsymptoticDecay_of_hasFiniteHorizon hFH₁
  have hDecay₂ : HasAsymptoticDecay C₂ := hasAsymptoticDecay_of_hasFiniteHorizon hFH₂
  have hNotEven₁ : ¬ IsEvenKernel C₁ := by
    intro h
    have hval := h (1 / 2)
    norm_num [C₁] at hval
  have hNotEven₂ : ¬ IsEvenKernel C₂ := by
    intro h
    have hval := h (1 / 2)
    norm_num [C₂, C₁] at hval
  have hNe : C₁ ≠ C₂ := by
    intro h
    have hval := congrFun h (1 / 2)
    norm_num [C₁, C₂] at hval
  have hDispEq : ∀ k : ℝ, ∫ ξ, (1 - Real.cos (k * ξ)) * C₁ ξ =
      ∫ ξ, (1 - Real.cos (k * ξ)) * C₂ ξ := by
    intro k
    rw [← MeasureTheory.integral_neg_eq_self
      (fun ξ : ℝ ↦ (1 - Real.cos (k * ξ)) * C₂ ξ) MeasureTheory.volume]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [C₂]
    rw [mul_neg, Real.cos_neg, neg_neg]
  exact ⟨C₁, C₂, hCont₁, hCont₂, hInt₁, hInt₂, hNN₁, hNN₂, hDisp₁, hDisp₂,
    hDecay₁, hDecay₂, hFH₁, hFH₂, hNotEven₁, hNotEven₂, hNe, hDispEq,
    fun k ↦ by rw [dispersionFreq_apply, dispersionFreq_apply, hDispEq k]⟩

end InverseIdentifiability

/-! ### Architectural Solution Symmetry and Compact-Set Universal Approximation -/

section SolutionApproximation

/-- Whenever the spatial kernel branch `net.evalKernel σRbf` is an even function of space, the
serialized solution branch `net.evalSol σRbf` is automatically even in space:
`net.evalSol σRbf (-x) t = net.evalSol σRbf x t` for all `x, t : ℝ`. -/
theorem RbfIpinnNet.evalSol_even_of_evalKernel_even (net : RbfIpinnNet) (σRbf : ℝ → ℝ)
    (hEven : IsEvenKernel (net.evalKernel σRbf)) (x t : ℝ) :
    net.evalSol σRbf (-x) t = net.evalSol σRbf x t := by
  rw [RbfIpinnNet.evalSol_def, RbfIpinnNet.evalSol_def,
    show net.evalKernel σRbf (-x) = net.evalKernel σRbf x from hEven x]

/-- Whenever `net.evalKernel σRbf` is an even function of space, `solSymLoss (net.evalSol σRbf) pts`
vanishes identically on every finite spacetime grid `pts`. -/
theorem solSymLoss_eq_zero_of_evalKernel_even {q : ℕ} (net : RbfIpinnNet) (σRbf : ℝ → ℝ)
    (hEven : IsEvenKernel (net.evalKernel σRbf)) (pts : Fin q → ℝ × ℝ) :
    solSymLoss (net.evalSol σRbf) pts = 0 :=
  (solSymLoss_eq_zero_iff (net.evalSol σRbf) pts).mpr fun i ↦
    (net.evalSol_even_of_evalKernel_even σRbf hEven (pts i).1 (pts i).2).symm

/-- **Cybenko Universal Approximation for the Two-Input Sigmoid Solution Chain**:
on any compact subset `K ⊆ ℝ × ℝ`, every continuous target function `θStar : ℝ → ℝ → ℝ` can be
uniformly approximated within any `ε > 0` by a `Real.sigmoid`-activated single-hidden-layer
`NeuralNetwork.ANNChain 2 1`. -/
theorem exists_sigmoid_solChain_approx_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {θStar : ℝ → ℝ → ℝ} (hθ : Continuous (Function.uncurry θStar)) {ε : ℝ} (hε : 0 < ε) :
    ∃ solChain : NeuralNetwork.ANNChain 2 1,
      solChain.hiddenLength = 1 ∧
      ∀ p ∈ K, |solChain.realize Real.sigmoid ![p.1, p.2] 0 - θStar p.1 p.2| < ε := by
  let toEuclid : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have htoEuclid_cont : Continuous toEuclid :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := toEuclid '' K
  have hK' : IsCompact K' := hK.image htoEuclid_cont
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ θStar (z.ofLp 0) (z.ofLp 1)
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hF_cont : Continuous F := hθ.comp (h0.prodMk h1)
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK' hF_cont.continuousOn hε
  let solChain : NeuralNetwork.ANNChain 2 1 :=
    (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).chain
  refine ⟨solChain, NeuralNetwork.ANN.hiddenLength_singleHiddenLayer W₁ b₁ w₂ b₂, fun p hp ↦ ?_⟩
  have hmem : toEuclid p ∈ K' := ⟨p, hp, rfl⟩
  have hpt := happrox (toEuclid p) hmem
  have hreal : solChain.realize Real.sigmoid ![p.1, p.2] 0 =
      (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
        Real.sigmoid rfl rfl (toEuclid p) := by
    rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
    rfl
  rw [hreal]
  exact hpt

private theorem exists_solChain_comp_approx_rect_of_strictAntiOn (C : ℝ → ℝ)
    {M a b : ℝ} (hM : 0 ≤ M)
    (hCont : Continuous C) (hEven : IsEvenKernel C)
    (hAnti : StrictAntiOn C (Set.Icc 0 M))
    {θStar : ℝ → ℝ → ℝ} (hθ_cont : Continuous (Function.uncurry θStar))
    (hθ_even : ∀ x t : ℝ, θStar (-x) t = θStar x t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ solChain : NeuralNetwork.ANNChain 2 1,
      solChain.hiddenLength = 1 ∧
      ∀ x ∈ Set.Icc (-M) M, ∀ t ∈ Set.Icc a b,
        |solChain.realize Real.sigmoid ![C x, t] 0 - θStar x t| < ε := by
  have hCM0 : C M ≤ C 0 := hAnti.antitoneOn ⟨le_rfl, hM⟩ ⟨hM, le_rfl⟩ hM
  let fSub : Set.Icc (0 : ℝ) M → Set.Icc (C M) (C 0) := fun u ↦
    ⟨C u.1,
      hAnti.antitoneOn ⟨u.2.1, u.2.2⟩ ⟨hM, le_rfl⟩ u.2.2,
      hAnti.antitoneOn ⟨le_rfl, hM⟩ ⟨u.2.1, u.2.2⟩ u.2.1⟩
  have hfSub_cont : Continuous fSub :=
    Continuous.subtype_mk (hCont.comp continuous_subtype_val) _
  have hfSub_inj : Function.Injective fSub := by
    intro u v huv
    ext
    exact hAnti.injOn u.2 v.2 (Subtype.ext_iff.mp huv)
  have hfSub_surj : Function.Surjective fSub := by
    rintro ⟨y, hy1, hy2⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' hM hCont.continuousOn ⟨hy1, hy2⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  let e : Set.Icc (0 : ℝ) M ≃ Set.Icc (C M) (C 0) :=
    Equiv.ofBijective fSub ⟨hfSub_inj, hfSub_surj⟩
  let hHomeo : Set.Icc (0 : ℝ) M ≃ₜ Set.Icc (C M) (C 0) :=
    @Continuous.homeoOfEquivCompactToT2 _ _ _ _ (isCompact_iff_compactSpace.mp isCompact_Icc)
      _ e hfSub_cont
  let clamp : ℝ → Set.Icc (C M) (C 0) := fun c ↦
    ⟨max (C M) (min c (C 0)), le_max_left _ _, max_le hCM0 (min_le_right _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  let ψ : ℝ → ℝ := fun c ↦ (hHomeo.symm (clamp c)).1
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp (hHomeo.symm.continuous.comp hclamp_cont)
  have hψ_abs : ∀ x ∈ Set.Icc (-M) M, ψ (C x) = |x| := by
    intro x hx
    have habs_mem : |x| ∈ Set.Icc (0 : ℝ) M := ⟨abs_nonneg x, abs_le.mpr hx⟩
    have hCx : C x = C |x| := (hEven.apply_abs x).symm
    have hCmem : C |x| ∈ Set.Icc (C M) (C 0) :=
      ⟨hAnti.antitoneOn habs_mem ⟨hM, le_rfl⟩ habs_mem.2,
        hAnti.antitoneOn ⟨le_rfl, hM⟩ habs_mem habs_mem.1⟩
    have hclamp_eq : clamp (C x) = hHomeo ⟨|x|, habs_mem⟩ := by
      ext
      change max (C M) (min (C x) (C 0)) = C |x|
      rw [hCx, min_eq_left hCmem.2, max_eq_right hCmem.1]
    simp [ψ, hclamp_eq]
  let G : ℝ → ℝ → ℝ := fun c t ↦ θStar (ψ c) t
  have hG_cont : Continuous (Function.uncurry G) :=
    hθ_cont.comp ((hψ_cont.comp continuous_fst).prodMk continuous_snd)
  let K : Set (ℝ × ℝ) := Set.Icc (C M) (C 0) ×ˢ Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨solChain, hlen, happrox⟩ := exists_sigmoid_solChain_approx_compact hK hG_cont hε
  refine ⟨solChain, hlen, fun x hx t ht ↦ ?_⟩
  have habs_mem : |x| ∈ Set.Icc (0 : ℝ) M := ⟨abs_nonneg x, abs_le.mpr hx⟩
  have hmem : (C x, t) ∈ K := by
    refine ⟨?_, ht⟩
    rw [← hEven.apply_abs x]
    exact ⟨hAnti.antitoneOn habs_mem ⟨hM, le_rfl⟩ habs_mem.2,
      hAnti.antitoneOn ⟨le_rfl, hM⟩ habs_mem habs_mem.1⟩
  have hpt := happrox (C x, t) hmem
  dsimp only at hpt
  have hGx : G (C x) t = θStar x t := by
    dsimp [G]
    rw [hψ_abs x hx]
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_nonpos hx0, hθ_even x t]
  rwa [hGx] at hpt

private def flipFirstInputChain :
    {n : ℕ} → NeuralNetwork.ANNChain 2 n → NeuralNetwork.ANNChain 2 n
  | _, .single L =>
    NeuralNetwork.ANNChain.single
      ⟨Matrix.of fun i j ↦ if j = 0 then -L.weight i 0 else L.weight i 1, L.bias⟩
  | _, .cons head tail =>
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun i j ↦ if j = 0 then -head.weight i 0 else head.weight i 1, head.bias⟩
      tail

private lemma hiddenLength_flipFirstInputChain {n : ℕ} (c : NeuralNetwork.ANNChain 2 n) :
    (flipFirstInputChain c).hiddenLength = c.hiddenLength := by
  cases c <;> rfl

private lemma realize_flipFirstInputChain {n : ℕ} (c : NeuralNetwork.ANNChain 2 n)
    (a : ℝ → ℝ) (u v : ℝ) :
    (flipFirstInputChain c).realize a ![u, v] = c.realize a ![-u, v] := by
  have hlayer : ∀ (m : ℕ) (L : NeuralNetwork.AffineLayer 2 m),
      (⟨Matrix.of fun i j ↦ if j = 0 then -L.weight i 0 else L.weight i 1,
        L.bias⟩ : NeuralNetwork.AffineLayer 2 m).eval ![u, v] = L.eval ![-u, v] := by
    intro m L
    ext i
    simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  cases c with
  | single L => exact hlayer n L
  | cons head tail =>
    simp only [flipFirstInputChain, NeuralNetwork.ANNChain.realize_cons]
    rw [hlayer _ head]

/-- **Serialized RBF-iPINN Compact-Set Universal Approximation Theorem**:
given any spatial kernel branch `kernelBranch : RbfKernelBranch` and activation `σRbf` whose
learned kernel `C := kernelBranch.eval σRbf` is continuous, even (`IsEvenKernel C`), and
strictly monotone (either strictly antitone or strictly monotone) on `[0, M]` (`0 ≤ M`), any
continuous spatially even displacement field `θStar : ℝ → ℝ → ℝ` can be uniformly approximated
within any `ε > 0` on `[-M, M] × [a, b]` by the serialized RBF-iPINN solution branch
`net.evalSol σRbf` using a `Real.sigmoid`-activated `solChain : NeuralNetwork.ANNChain 2 1`. -/
theorem exists_rbfIpinn_evalSol_approx_rect (kernelBranch : RbfKernelBranch) (σRbf : ℝ → ℝ)
    {M a b : ℝ} (hM : 0 ≤ M)
    (hCont : Continuous (kernelBranch.eval σRbf))
    (hEven : IsEvenKernel (kernelBranch.eval σRbf))
    (hMono : StrictAntiOn (kernelBranch.eval σRbf) (Set.Icc 0 M) ∨
      StrictMonoOn (kernelBranch.eval σRbf) (Set.Icc 0 M))
    {θStar : ℝ → ℝ → ℝ} (hθ_cont : Continuous (Function.uncurry θStar))
    (hθ_even : ∀ x t : ℝ, θStar (-x) t = θStar x t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ solChain : NeuralNetwork.ANNChain 2 1,
      solChain.hiddenLength = 1 ∧
      ∀ x ∈ Set.Icc (-M) M, ∀ t ∈ Set.Icc a b,
        |({ kernelBranch := kernelBranch, solChain := solChain } : RbfIpinnNet).evalSol
          σRbf x t - θStar x t| < ε := by
  rcases hMono with hAnti | hMono
  · exact exists_solChain_comp_approx_rect_of_strictAntiOn
      (kernelBranch.eval σRbf) hM hCont hEven hAnti hθ_cont hθ_even hε
  · obtain ⟨solChain, hlen, happrox⟩ :=
      exists_solChain_comp_approx_rect_of_strictAntiOn
        (fun x ↦ -kernelBranch.eval σRbf x) hM hCont.neg
        (fun x ↦ by simp [hEven x])
        (fun x hx y hy hxy ↦ neg_lt_neg (hMono hx hy hxy))
        hθ_cont hθ_even hε
    refine ⟨flipFirstInputChain solChain, (hiddenLength_flipFirstInputChain solChain).trans hlen,
      fun x hx t ht ↦ ?_⟩
    have heval :
        ({ kernelBranch := kernelBranch,
           solChain := flipFirstInputChain solChain } : RbfIpinnNet).evalSol σRbf x t =
          solChain.realize Real.sigmoid ![-kernelBranch.eval σRbf x, t] 0 := by
      rw [RbfIpinnNet.evalSol_def, realize_flipFirstInputChain]
      rfl
    rw [heval]
    exact happrox x hx t ht

/-- Symmetric zero-bias `RbfKernelBranch` of paper width `20` and `8` ReLU hidden layers of width
`20`, yielding a scaled radial basis profile `x ↦ 20 ^ 9 * σRbf x` for nonnegative `σRbf`. -/
@[expose] noncomputable def zeroBiasRbfKernelBranch : RbfKernelBranch where
  width := 20
  rbfLayer := ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  reluChain := uniformHiddenChain 20 1 (constLayer 20 20 1 0) (constLayer 20 1 1 0) 8

private lemma realize_relu_const_uniformHiddenChain (d : ℕ) (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (uniformHiddenChain d 1 (constLayer d d 1 0) (constLayer d 1 1 0) k).realize
      NeuralNetwork.relu (fun _ : Fin d ↦ c) 0 = (d : ℝ) ^ (k + 1) * c := by
  induction k generalizing c with
  | zero =>
    simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  | succ k ih =>
    rw [uniformHiddenChain_succ, NeuralNetwork.ANNChain.realize_cons]
    have hstep : NeuralNetwork.multidimAct NeuralNetwork.relu
        ((constLayer d d 1 0).eval fun _ : Fin d ↦ c) = fun _ : Fin d ↦ (d : ℝ) * c := by
      ext i
      simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        NeuralNetwork.relu_def, max_eq_left (mul_nonneg (Nat.cast_nonneg d) hc)]
    rw [hstep, ih ((d : ℝ) * c) (mul_nonneg (Nat.cast_nonneg d) hc)]
    ring

/-- Explicit closed-form evaluation of `zeroBiasRbfKernelBranch.eval σRbf x` for any globally
nonnegative activation `σRbf`: `zeroBiasRbfKernelBranch.eval σRbf x = 20 ^ 9 * σRbf x`. -/
theorem zeroBiasRbfKernelBranch_eval_eq {σRbf : ℝ → ℝ} (hσ : ∀ z : ℝ, 0 ≤ σRbf z) (x : ℝ) :
    zeroBiasRbfKernelBranch.eval σRbf x = (20 : ℝ) ^ 9 * σRbf x := by
  rw [RbfKernelBranch.eval_def]
  have hrbf : NeuralNetwork.multidimAct σRbf
      (zeroBiasRbfKernelBranch.rbfLayer.eval fun _ ↦ x) = fun _ : Fin 20 ↦ σRbf x := by
    ext i
    change σRbf ((∑ _ : Fin 1, (1 : ℝ) * x) + 0) = σRbf x
    simp
  rw [hrbf]
  exact realize_relu_const_uniformHiddenChain 20 8 (σRbf x) (hσ x)

/-- **Concrete Intended-Domain RBF-iPINN Approximation of the Gaussian Standing Wave**:
for any wavenumber `k : ℝ` and tolerance `ε > 0`, pairing `zeroBiasRbfKernelBranch` with
`fig1InvQuadRbf` admits a `Real.sigmoid`-activated solution chain `solChain` such that the
resulting serialized network `net : RbfIpinnNet` satisfies `net.kernelBranch.IsPaperArch`,
uniformly approximates `ex3StandingWave k` within `ε` across `[-10, 10] × [0, 20]`, incurs
identically zero `kernelSymLoss` and `solSymLoss` on every grid, is smooth in time
(`ContDiff ℝ 2`), and has strictly positive `sec3KernelReg net`. -/
theorem exists_paperArch_kernelBranch_rbfIpinn_approx_ex3StandingWave
    {k : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ solChain : NeuralNetwork.ANNChain 2 1,
      let net : RbfIpinnNet := ⟨zeroBiasRbfKernelBranch, solChain⟩
      net.kernelBranch.IsPaperArch ∧
      solChain.hiddenLength = 1 ∧
      (∀ x ∈ Set.Icc (-10 : ℝ) 10, ∀ t ∈ Set.Icc (0 : ℝ) 20,
        |net.evalSol fig1InvQuadRbf x t - ex3StandingWave k x t| < ε) ∧
      (∀ (p : ℕ) (symPts : Fin p → ℝ), kernelSymLoss (net.evalKernel fig1InvQuadRbf) symPts = 0) ∧
      (∀ (q : ℕ) (solPts : Fin q → ℝ × ℝ), solSymLoss (net.evalSol fig1InvQuadRbf) solPts = 0) ∧
      (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ net.evalSol fig1InvQuadRbf x t) ∧
      0 < sec3KernelReg net := by
  have hContC : Continuous (zeroBiasRbfKernelBranch.eval fig1InvQuadRbf) := by
    have heq : zeroBiasRbfKernelBranch.eval fig1InvQuadRbf =
        fun x : ℝ ↦ (20 : ℝ) ^ 9 * fig1InvQuadRbf x :=
      funext (zeroBiasRbfKernelBranch_eval_eq fun z ↦ (fig1InvQuadRbf_pos z).le)
    rw [heq]
    exact continuous_const.mul (contDiff_fig1InvQuadRbf 0).continuous
  have hEvenC : IsEvenKernel (zeroBiasRbfKernelBranch.eval fig1InvQuadRbf) := by
    rw [isEvenKernel_iff]
    exact zeroBiasRbfKernelBranch.eval_even_of_zero_bias even_fig1InvQuadRbf rfl
  have hAntiC : StrictAntiOn (zeroBiasRbfKernelBranch.eval fig1InvQuadRbf) (Set.Icc 0 10) := by
    intro x hx y hy hxy
    rw [zeroBiasRbfKernelBranch_eval_eq (fun z ↦ (fig1InvQuadRbf_pos z).le),
      zeroBiasRbfKernelBranch_eval_eq (fun z ↦ (fig1InvQuadRbf_pos z).le),
      fig1InvQuadRbf_apply, fig1InvQuadRbf_apply]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [hx.1])
  have hθ_cont : Continuous (Function.uncurry (ex3StandingWave k)) := by
    change Continuous fun p : ℝ × ℝ ↦
      Real.cos (k * p.1) * Real.cos (2 * Real.sqrt (1 - Real.exp (-k ^ 2 / 4)) * p.2)
    fun_prop
  have hθ_even : ∀ x t : ℝ, ex3StandingWave k (-x) t = ex3StandingWave k x t := by
    intro x t
    simp [ex3StandingWave_apply]
  obtain ⟨solChain, hlen, happrox⟩ :=
    exists_rbfIpinn_evalSol_approx_rect zeroBiasRbfKernelBranch fig1InvQuadRbf
      (M := 10) (a := 0) (b := 20) (by norm_num)
      hContC hEvenC (Or.inl hAntiC) hθ_cont hθ_even hε
  refine ⟨solChain, ?_, hlen, happrox, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, hiddenLength_uniformHiddenChain 20 1 _ _ 8,
      mem_hiddenDim_uniformHiddenChain 20 1 _ _ 8⟩
  · intro p symPts
    exact kernelSymLoss_eq_zero_of_even hEvenC symPts
  · intro q solPts
    exact solSymLoss_eq_zero_of_evalKernel_even ⟨zeroBiasRbfKernelBranch, solChain⟩
      fig1InvQuadRbf hEvenC solPts
  · intro x
    exact RbfIpinnNet.contDiff_evalSol_in_time ⟨zeroBiasRbfKernelBranch, solChain⟩
      fig1InvQuadRbf x 2
  · exact kernelL1L2Reg_pos_of_rbfWeight_ne_zero
      (i := (⟨0, Nat.zero_lt_succ 19⟩ : Fin 20)) (j := (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1))
      (by norm_num) (by norm_num) (by simp [zeroBiasRbfKernelBranch])

/-- **Arbitrarily Small Data-Fitting Loss on Observation Grids for the Gaussian Standing Wave**:
on any nonempty finite observation grid `dataPts : Fin m → ℝ × ℝ` in `[-10, 10] × [0, 20]`,
pairing `zeroBiasRbfKernelBranch` with `fig1InvQuadRbf` admits a `Real.sigmoid`-activated solution
chain `solChain` achieving `dataLossSup < ε` and `dataLossL2 ≤ √m * ε` with zero kernel and
solution symmetry loss. -/
theorem exists_paperArch_kernelBranch_rbfIpinn_small_dataLoss_ex3StandingWave
    {m : ℕ} [NeZero m] (dataPts : Fin m → ℝ × ℝ)
    (hPts : ∀ i : Fin m, (dataPts i).1 ∈ Set.Icc (-10 : ℝ) 10 ∧
      (dataPts i).2 ∈ Set.Icc (0 : ℝ) 20)
    (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ solChain : NeuralNetwork.ANNChain 2 1,
      let net : RbfIpinnNet := ⟨zeroBiasRbfKernelBranch, solChain⟩
      dataLossSup (net.evalSol fig1InvQuadRbf) (ex3StandingWave k) dataPts < ε ∧
      dataLossL2 (net.evalSol fig1InvQuadRbf) (ex3StandingWave k) dataPts ≤ Real.sqrt m * ε ∧
      kernelSymLoss (net.evalKernel fig1InvQuadRbf) (fun i ↦ (dataPts i).1) = 0 ∧
      solSymLoss (net.evalSol fig1InvQuadRbf) dataPts = 0 := by
  obtain ⟨solChain, _, _, happrox, hkerSym, hsolSym, _, _⟩ :=
    exists_paperArch_kernelBranch_rbfIpinn_approx_ex3StandingWave (k := k) hε
  let net : RbfIpinnNet := ⟨zeroBiasRbfKernelBranch, solChain⟩
  have hsup : dataLossSup (net.evalSol fig1InvQuadRbf) (ex3StandingWave k) dataPts < ε := by
    rw [dataLossSup_def]
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
    exact happrox (dataPts i).1 (hPts i).1 (dataPts i).2 (hPts i).2
  have hl2 : dataLossL2 (net.evalSol fig1InvQuadRbf) (ex3StandingWave k) dataPts ≤
      Real.sqrt m * ε :=
    (dataLossL2_le_sqrt_card_mul_dataLossSup (net.evalSol fig1InvQuadRbf)
      (ex3StandingWave k) dataPts).trans
      (mul_le_mul_of_nonneg_left hsup.le (Real.sqrt_nonneg m))
  exact ⟨solChain, hsup, hl2, hkerSym m (fun i ↦ (dataPts i).1), hsolSym m dataPts⟩

end SolutionApproximation

/-! ### Unified Architecture, Benchmark Suite, and Exact-Solution Minimality -/

section EndToEndSynthesis

/-- **End-to-End Architectural Admissibility and Regularity Synthesis for RBF-iPINN**:
for any serialized `net : RbfIpinnNet` with nonnegative ReLU hidden chain
`IsNonnegANNChain net.kernelBranch.reluChain`, even-width (`2 * k`) paired-symmetric RBF layer,
and continuous nonnegative RBF activation `σRbf`, the learned kernel `net.evalKernel σRbf` is
globally continuous, nonnegative, even, and incurs zero `kernelSymLoss` on every grid, while the
serialized solution `net.evalSol σRbf` incurs zero `solSymLoss` on every grid, is `ContDiff ℝ 2`
in time, and is jointly `ContDiff ℝ 0` on `ℝ × ℝ`. -/
theorem rbfIpinn_paperArch_synthesis (net : RbfIpinnNet) {σRbf : ℝ → ℝ}
    (hσ_nn : ∀ z : ℝ, 0 ≤ σRbf z) (hσ_cont : Continuous σRbf)
    (hChain : IsNonnegANNChain net.kernelBranch.reluChain)
    {k : ℕ} (hw : net.kernelBranch.width = 2 * k)
    (hw_opp : ∀ j : Fin k,
      net.kernelBranch.rbfLayer.weight ⟨2 * j.val + 1, by omega⟩ 0 =
        -net.kernelBranch.rbfLayer.weight ⟨2 * j.val, by omega⟩ 0)
    (hb_eq : ∀ j : Fin k,
      net.kernelBranch.rbfLayer.bias ⟨2 * j.val, by omega⟩ =
        net.kernelBranch.rbfLayer.bias ⟨2 * j.val + 1, by omega⟩)
    (hrelu_pair : ∀ (i : Fin (net.kernelBranch.reluChain.dimAt 1)) (j : Fin k),
      (net.kernelBranch.reluChain.layerAt 0).weight i
          ((⟨2 * j.val, by omega⟩ : Fin net.kernelBranch.width).cast rfl) =
        (net.kernelBranch.reluChain.layerAt 0).weight i
          ((⟨2 * j.val + 1, by omega⟩ : Fin net.kernelBranch.width).cast rfl)) :
    (∀ x : ℝ, 0 ≤ net.evalKernel σRbf x) ∧
    IsEvenKernel (net.evalKernel σRbf) ∧
    Continuous (net.evalKernel σRbf) ∧
    (∀ (p : ℕ) (symPts : Fin p → ℝ), kernelSymLoss (net.evalKernel σRbf) symPts = 0) ∧
    (∀ (q : ℕ) (solPts : Fin q → ℝ × ℝ), solSymLoss (net.evalSol σRbf) solPts = 0) ∧
    (∀ x : ℝ, ContDiff ℝ 2 fun t ↦ net.evalSol σRbf x t) ∧
    ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ net.evalSol σRbf p.1 p.2) := by
  have hEven : IsEvenKernel (net.evalKernel σRbf) := by
    rw [isEvenKernel_iff]
    intro x
    rw [RbfIpinnNet.evalKernel_eq]
    exact net.kernelBranch.eval_even_of_paired_centers σRbf hw hw_opp hb_eq hrelu_pair x
  have hSol0 : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ net.evalSol σRbf p.1 p.2) :=
    net.contDiff_evalSol (contDiff_zero.mpr hσ_cont)
  have hKerCont : Continuous (net.evalKernel σRbf) := by
    have hrbf : Continuous fun x : ℝ ↦
        NeuralNetwork.multidimAct σRbf (net.kernelBranch.rbfLayer.eval fun _ ↦ x) := by
      refine continuous_pi fun i ↦ hσ_cont.comp ?_
      change Continuous fun x : ℝ ↦
        (∑ j : Fin 1, net.kernelBranch.rbfLayer.weight i j * x) +
          net.kernelBranch.rbfLayer.bias i
      fun_prop
    have hrelu : Continuous (net.kernelBranch.reluChain.realize NeuralNetwork.relu) :=
      (NeuralNetwork.ANNChain.contDiff_realize net.kernelBranch.reluChain
        (contDiff_zero.mpr NeuralNetwork.continuous_relu)).continuous
    exact (continuous_apply 0).comp (hrelu.comp hrbf)
  refine ⟨fun x ↦ net.kernelBranch.eval_nonneg hσ_nn hChain x, hEven, hKerCont,
    fun p symPts ↦ kernelSymLoss_eq_zero_of_even hEven symPts,
    fun q solPts ↦ solSymLoss_eq_zero_of_evalKernel_even net σRbf hEven solPts,
    fun x ↦ net.contDiff_evalSol_in_time σRbf x 2, hSol0⟩

/-- **Canonical `6442`-Parameter Witness Synthesis (`paperDefaultRbfIpinn`)**:
for both inverse-quadratic (`invQuadRbf ρ γ μ`) and multiquadric (`multiquadricRbf ρ γ μ`)
activations with `ρ > 0` and `γ ≥ 0`, `paperDefaultRbfIpinn` satisfies `IsPaperArch` with `6442`
parameters, produces strictly positive even continuous kernels with zero `kernelSymLoss` and
zero `solSymLoss`, satisfies `0 < sec3KernelReg paperDefaultRbfIpinn`, and pairs with the
strictly decreasing `defaultQuadLearningRate 1000` scheduler bounded in `[0.7 * 10⁻⁴, 10⁻⁴]`. -/
theorem paperDefaultRbfIpinn_endToEnd {ρ γ μ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) :
    paperDefaultRbfIpinn.IsPaperArch ∧
    paperDefaultRbfIpinn.paramCount = 6442 ∧
    (∀ x : ℝ, 0 < paperDefaultRbfIpinn.evalKernel (invQuadRbf ρ γ μ) x) ∧
    (∀ x : ℝ, 0 < paperDefaultRbfIpinn.evalKernel (multiquadricRbf ρ γ μ) x) ∧
    IsEvenKernel (paperDefaultRbfIpinn.evalKernel (invQuadRbf ρ γ μ)) ∧
    IsEvenKernel (paperDefaultRbfIpinn.evalKernel (multiquadricRbf ρ γ μ)) ∧
    (∀ (p : ℕ) (symPts : Fin p → ℝ),
      kernelSymLoss (paperDefaultRbfIpinn.evalKernel (invQuadRbf ρ γ μ)) symPts = 0) ∧
    (∀ (q : ℕ) (solPts : Fin q → ℝ × ℝ),
      solSymLoss (paperDefaultRbfIpinn.evalSol (multiquadricRbf ρ γ μ)) solPts = 0) ∧
    0 < sec3KernelReg paperDefaultRbfIpinn ∧
    (∀ i ≤ 1000, defaultQuadLearningRate 1000 i ∈ Set.Icc (0.7 * 1e-4 : ℝ) 1e-4) ∧
    StrictAntiOn (defaultQuadLearningRate 1000) (Set.Iic 1000) := by
  have hEvenIQ : IsEvenKernel (paperDefaultRbfIpinn.evalKernel (invQuadRbf ρ γ μ)) :=
    (isEvenKernel_iff _).mpr (paperDefaultRbfIpinn_evalKernel_even _)
  have hEvenMQ : IsEvenKernel (paperDefaultRbfIpinn.evalKernel (multiquadricRbf ρ γ μ)) :=
    (isEvenKernel_iff _).mpr (paperDefaultRbfIpinn_evalKernel_even _)
  have hRegPos : 0 < sec3KernelReg paperDefaultRbfIpinn := by
    refine kernelL1L2Reg_pos_of_rbfWeight_ne_zero
      (i := (0 : Fin 20)) (j := (0 : Fin 1))
      (by norm_num) (by norm_num) ?_
    rw [paperDefaultRbfIpinn_kernelBranch_rbfLayer, paperRbfLayer_weight_zero]
    norm_num
  refine ⟨paperDefaultRbfIpinn_isPaperArch, paperDefaultRbfIpinn_paramCount,
    paperDefaultRbfIpinn_evalKernel_pos (invQuadRbf_pos hρ hγ),
    paperDefaultRbfIpinn_evalKernel_pos (multiquadricRbf_pos hρ hγ),
    hEvenIQ, hEvenMQ,
    fun p symPts ↦ kernelSymLoss_paperDefaultRbfIpinn _ symPts,
    fun q solPts ↦ solSymLoss_eq_zero_of_evalKernel_even paperDefaultRbfIpinn _ hEvenMQ solPts,
    hRegPos,
    fun i hi ↦ defaultQuadLearningRate_bounds hi,
    defaultQuadLearningRate_strictAnti 1000⟩

/-- **Unified Admissibility and Horizon Contrast across all Benchmark Kernels**:
all three benchmark kernel families (`ex1TruncatedKernel δ` for `0 < δ`, `ex2DomainKernel δ` for
`0 < δ ≤ 10`, and `gaussianParamKernel γStar σStar` / `ex3GaussianKernel` for `0 < γStar, σStar`)
satisfy `IsAdmissibleMicromodulus`, while the two V-shaped kernels have finite horizon and
`ex3GaussianKernel` does not. -/
theorem benchmarkKernels_admissible_summary :
    (∀ δ : ℝ, 0 < δ →
      IsAdmissibleMicromodulus (ex1TruncatedKernel δ) ∧ HasFiniteHorizon (ex1TruncatedKernel δ) δ) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 10 →
      IsAdmissibleMicromodulus (ex2DomainKernel δ) ∧ HasFiniteHorizon (ex2DomainKernel δ) 10) ∧
    (∀ γStar σStar : ℝ, 0 < γStar → 0 < σStar →
      IsAdmissibleMicromodulus (gaussianParamKernel γStar σStar)) ∧
    (IsAdmissibleMicromodulus ex3GaussianKernel ∧
      ∀ δ : ℝ, ¬ HasFiniteHorizon ex3GaussianKernel δ) :=
  ⟨fun _ hδ ↦ ⟨isAdmissibleMicromodulus_ex1TruncatedKernel hδ,
      ex1TruncatedKernel_hasFiniteHorizon hδ⟩,
    fun δ hδ hδ10 ↦ ⟨isAdmissibleMicromodulus_ex2DomainKernel hδ hδ10,
      ex2DomainKernel_hasFiniteHorizon δ⟩,
    fun _ _ hγ hσ ↦ isAdmissibleMicromodulus_gaussianParamKernel hγ hσ,
    ⟨isAdmissibleMicromodulus_ex3GaussianKernel, ex3GaussianKernel_not_hasFiniteHorizon⟩⟩

/-- **End-to-End Inverse-Problem Exactness, Global Optimality, and Uniqueness for the Gaussian
Benchmark Kernel**:
for `ex3GaussianKernel` (`x ↦ (4 / √π) * exp (-x ^ 2)`):
1. `ex3GaussianKernel` is an admissible micromodulus kernel without finite horizon;
2. For every nonzero wavenumber `k ≠ 0`, `ex3StandingWave k` solves the sign-repaired wave
   equation `IsPeridynamicWaveSolution` (and refutes the literal preprint sign);
3. For every `k ≠ 0`, nonnegative weights `w.IsNonneg`, and arbitrary collocation/data/symmetry
   grids, `(ex3GaussianKernel, ex3StandingWave k)` achieves `totalIpinnLoss = 0` and globally
   minimizes `totalIpinnLoss` over `(ℝ → ℝ) × (ℝ → ℝ → ℝ)`;
4. `ex3GaussianKernel` is the *unique* continuous admissible micromodulus kernel admitting the
   standing waves `{ex3StandingWave k | k ≠ 0}` as solutions. -/
theorem ex3GaussianKernel_inverse_synthesis :
    IsAdmissibleMicromodulus ex3GaussianKernel ∧
    (∀ δ : ℝ, ¬ HasFiniteHorizon ex3GaussianKernel δ) ∧
    (∀ k : ℝ, k ≠ 0 →
      IsPeridynamicWaveSolution ex3GaussianKernel (ex3StandingWave k) ∧
      ¬ IsPeridynamicSolution ex3GaussianKernel (ex3StandingWave k)) ∧
    (∀ {n m p : ℕ} {w : RbfIpinnLossWeights} (_ : w.IsNonneg) (k : ℝ) (_ : k ≠ 0)
      (pdePts : Fin n → ℝ × ℝ) (dataPts : Fin m → ℝ × ℝ) (symPts : Fin p → ℝ),
      totalIpinnLoss w ex3GaussianKernel (ex3StandingWave k) (ex3StandingWave k)
        pdePts dataPts symPts = 0 ∧
      IsMinOn
        (fun pair : (ℝ → ℝ) × (ℝ → ℝ → ℝ) ↦
          totalIpinnLoss w pair.1 pair.2 (ex3StandingWave k) pdePts dataPts symPts)
        Set.univ (ex3GaussianKernel, ex3StandingWave k)) ∧
    (∀ C : ℝ → ℝ, IsAdmissibleMicromodulus C → Continuous C →
      (∀ k : ℝ, k ≠ 0 → IsPeridynamicWaveSolution C (ex3StandingWave k)) →
      C = ex3GaussianKernel) := by
  refine ⟨isAdmissibleMicromodulus_ex3GaussianKernel, ex3GaussianKernel_not_hasFiniteHorizon,
    fun k hk ↦ ⟨isPeridynamicWaveSolution_ex3StandingWave hk, ?_⟩,
    fun hw _ hk pdePts dataPts symPts ↦ ⟨?_, ?_⟩,
    fun C hAdm hCont hWaves ↦ ?_⟩
  · have hAdm := isAdmissibleMicromodulus_ex3GaussianKernel
    have hNot := not_isPeridynamicSolution_standingWave hAdm.1 hAdm.2.2.1 hAdm.2.2.2.1 hk
    have hfreq : dispersionFreq ex3GaussianKernel k =
        2 * Real.sqrt (1 - Real.exp (-k ^ 2 / 4)) := by
      rw [dispersionFreq_apply, integral_one_sub_cos_mul_ex3GaussianKernel k,
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have heq : ex3StandingWave k =
        fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq ex3GaussianKernel k * t) := by
      ext x t
      rw [ex3StandingWave_apply, hfreq]
    rwa [heq]
  · exact totalIpinnLoss_eq_zero_of_exact _ (isPeridynamicWaveSolution_ex3StandingWave hk)
      (gaussianParamKernel_even _ _) pdePts dataPts symPts (fun _ ↦ rfl)
  · exact isMinOn_totalIpinnLoss_of_exact hw (isPeridynamicWaveSolution_ex3StandingWave hk)
      (gaussianParamKernel_even _ _) pdePts dataPts symPts (fun _ ↦ rfl)
  · have hContEx3 : Continuous ex3GaussianKernel := by
      change Continuous (gaussianParamKernel (4 / Real.sqrt Real.pi) 1)
      exact (gaussianParamKernel_contDiff _ _ 0).continuous
    exact eq_of_isAdmissibleMicromodulus_of_continuous_of_standingWave
      hAdm isAdmissibleMicromodulus_ex3GaussianKernel hCont hContEx3
      (fun k ↦ 2 * Real.sqrt (1 - Real.exp (-k ^ 2 / 4)))
      hWaves (fun k hk ↦ isPeridynamicWaveSolution_ex3StandingWave hk)

end EndToEndSynthesis

end Papers.arxiv_2312_11316
