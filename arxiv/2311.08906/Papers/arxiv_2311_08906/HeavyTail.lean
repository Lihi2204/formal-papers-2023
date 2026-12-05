module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax
public import Papers.arxiv_2311_08906.Defs
public import Papers.arxiv_2311_08906.EssentialSpectrum

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Heavy-Tail Potential Discrete Spectrum Theorem

Formalization of `Theorem \ref{thm_heavy_tail}` (`main.tex:744-828`) of `arXiv:2311.08906`, together
with the spectral sign-flip accumulation bridge used for both `theorem_thm_heavy_tail` and
`theorem_T3`.

## Main declarations

* `Papers.«arxiv-2311.08906».ballVAvg`: smoothed spherical-annular average
  `(2 / R) * ∫ r in Ioc (R / 2) R, annulusAvg V r`.
* `Papers.«arxiv-2311.08906».theorem_thm_heavy_tail`: existence and accumulation at `μ₁ = a_max`
  of infinitely many discrete eigenvalues in `(μ₁, a_max + V_max]` for heavy-tailed potentials,
  proved unconditionally without any extra `V ≥ 0` assumption via layer-cake integration of
  Gaussian trial functions and monotonicity of `s ↦ s^d * heavyTailChar a s`.

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 4 (`\label{char_a_ht}`, `\label{thm_heavy_tail}`, `main.tex:744-828`).

-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2311_08906

section SpectralSignFlip

/-- Real discrete spectrum of `-T` is the negation of the real discrete spectrum of `T`. -/
theorem mem_realDiscreteSpectrum_neg_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (μ : ℝ) :
    μ ∈ realDiscreteSpectrum (-T) ↔ -μ ∈ realDiscreteSpectrum T := by
  rw [mem_realDiscreteSpectrum_iff, mem_realDiscreteSpectrum_iff,
    mem_discreteSpectrum_iff, mem_discreteSpectrum_iff]
  have hspec : (μ : ℂ) ∈ spectrum ℂ (-T) ↔ ((-μ : ℝ) : ℂ) ∈ spectrum ℂ T := by
    rw [spectrum.mem_iff, spectrum.mem_iff, Complex.ofReal_neg]
    refine not_congr ?_
    have heq : algebraMap ℂ (H →L[ℂ] H) (μ : ℂ) - (-T) =
        -(algebraMap ℂ (H →L[ℂ] H) (-(μ : ℂ)) - T) := by
      rw [map_neg]; abel
    rw [heq, IsUnit.neg_iff]
  have hess : (μ : ℂ) ∈ essentialSpectrum ℂ (-T) ↔ ((-μ : ℝ) : ℂ) ∈ essentialSpectrum ℂ T := by
    rw [essentialSpectrum_neg, Set.mem_image, Complex.ofReal_neg]
    exact ⟨fun ⟨z, hz, hzm⟩ ↦ by rwa [← hzm, neg_neg],
      fun hz ↦ ⟨-(μ : ℂ), hz, neg_neg _⟩⟩
  rw [hspec, hess]

/-- Bridge from infinitely many discrete eigenvalues of `-nonlocalOp a V` below
`essentialInf (-nonlocalOp a V) = -muOne a V` to infinitely many eigenvalues of `nonlocalOp a V` in
`(muOne a V, aMax a + vMax V]` accumulating at `muOne a V`. -/
theorem infinite_inter_Ioc_and_accPt_of_neg_discreteEigenvaluesBelow {d : ℕ} (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hinf : (discreteEigenvaluesBelow (-nonlocalOp a V)).Infinite) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let T := -nonlocalOp a V
  have hH : ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure E)) := not_finiteDimensional_L2 hd
  have hT : IsSelfAdjoint T := (isSelfAdjoint_nonlocalOp hsym V).neg
  have hess : essentialInf T = -muOne a V := essentialInf_neg_nonlocalOp hd ha hsym hV hV0
  have hT1 := (theorem_T1 hd ha hsym hV hV0).2.2.2.1
  let S := realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V)
  have hsub : Neg.neg '' discreteEigenvaluesBelow T ⊆ S := by
    rintro _ ⟨μ, hμ, rfl⟩
    rw [mem_discreteEigenvaluesBelow_iff, hess] at hμ
    have hdisc : -μ ∈ realDiscreteSpectrum (nonlocalOp a V) :=
      (mem_realDiscreteSpectrum_neg_iff (nonlocalOp a V) μ).mp hμ.1
    exact ⟨hdisc, by linarith [hμ.2], (hT1 hdisc).1.2⟩
  have hS_inf : S.Infinite := (hinf.image neg_injective.injOn).mono hsub
  have hmin_lt : ∀ n : ℕ, courantMinimax T n < essentialInf T :=
    ((tfae_infinite_discreteEigenvaluesBelow hH hT).out 1 3).mp hinf
  have hseq_mem (n : ℕ) : -courantMinimax T n ∈ S :=
    hsub ⟨courantMinimax T n, courantMinimax_mem_discreteEigenvaluesBelow hH hT (hmin_lt n), rfl⟩
  have htend : Tendsto (fun n : ℕ ↦ -courantMinimax T n) atTop (𝓝 (muOne a V)) := by
    simpa [hess] using (tendsto_courantMinimax_essentialInf hH hT).neg
  have hacc : AccPt (muOne a V) (𝓟 S) := by
    rw [accPt_iff_frequently, Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn⟩ := (htend.eventually hU).exists
    exact ⟨-courantMinimax T n, hn, fun heq ↦ (hseq_mem n).2.1.ne' heq, hseq_mem n⟩
  exact ⟨hS_inf, hacc⟩

end SpectralSignFlip

section HeavyTail

variable {d : ℕ}

/-- Smoothed spherical-annulus average
`ballVAvg V R := (2 / R) * ∫ r in Ioc (R / 2) R, annulusAvg V r`. -/
def ballVAvg (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) : ℝ :=
  (2 / R) * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r

/-- Definitional unfolding of `ballVAvg`. -/
theorem ballVAvg_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) :
    ballVAvg V R = (2 / R) * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r := by rfl

private theorem integrable_rexp_neg_mul_sq_norm (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hcb : 0 < (b : ℂ).re := by rw [Complex.ofReal_re]; exact hb
  have hcexp := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) hcb 0 0
  refine hcexp.norm.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.norm_exp, Complex.ofReal_re]

private theorem integrable_lp_norm_sq {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (u : Lp ℂ 2 μ) :
    Integrable (fun x : E ↦ ‖(u : E → ℂ) x‖ ^ 2) μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)

private theorem integrable_kernelFourierRe_mul_fourier_sq {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      kernelFourierRe a ((2 * Real.pi) • η) *
        ‖((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2) volume := by
  refine (integrable_lp_norm_sq (𝓕 u)).bdd_mul (c := ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖)
    ((continuous_kernelFourierRe ha).comp (continuous_const_smul _)).aestronglyMeasurable
    (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_eq_abs, kernelFourierRe_def]
  exact (Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a _)

private theorem lp_coeFn_sum {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : E → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, ((f i : Lp ℂ 2 μ) : E → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert has]

private def heavyTailGaussFn (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Real.sqrt ((R ^ d)⁻¹) : ℝ) : ℂ) *
    Complex.exp (-((1 / (2 * R ^ 2) : ℝ) : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2)

private theorem integrable_heavyTailGaussFn (d : ℕ) {R : ℝ} (hR : 0 < R) :
    Integrable (heavyTailGaussFn d R) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hb : 0 < ((1 / (2 * R ^ 2) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hcexp := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) hb 0 0
  refine (hcexp.const_mul ((Real.sqrt ((R ^ d)⁻¹) : ℝ) : ℂ)).congr (.of_forall fun x ↦ ?_)
  dsimp only [heavyTailGaussFn]; simp

private theorem memLp_heavyTailGaussFn (d : ℕ) {R : ℝ} (hR : 0 < R) :
    MemLp (heavyTailGaussFn d R) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmeas : AEStronglyMeasurable (heavyTailGaussFn d R)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    unfold heavyTailGaussFn; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have h1 := integrable_rexp_neg_mul_sq_norm d (by positivity : (0 : ℝ) < 1 / R ^ 2)
  refine (h1.const_mul (R ^ d)⁻¹).congr (.of_forall fun x ↦ ?_)
  dsimp only [heavyTailGaussFn]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp,
    Complex.ofReal_re, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

private def heavyTailGauss (d : ℕ) (R : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  if hR : 0 < R then (memLp_heavyTailGaussFn d hR).toLp (heavyTailGaussFn d R) else 0

private theorem heavyTailGauss_ae {R : ℝ} (hR : 0 < R) :
    (heavyTailGauss d R : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] heavyTailGaussFn d R := by
  simp only [heavyTailGauss, hR, ↓reduceDIte]
  exact (memLp_heavyTailGaussFn d hR).coeFn_toLp

private theorem re_inner_aMax_sub_convolutionOp_heavyTailGauss
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x)) {R : ℝ} (hR : 0 < R) :
    aMax a * ‖heavyTailGauss d R‖ ^ 2 - (⟪convolutionOp a (heavyTailGauss d R),
        heavyTailGauss d R⟫_ℂ).re = heavyTailChar a R⁻¹ := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [← Lp.norm_fourier_eq (heavyTailGauss d R),
    ← Lp.integral_norm_sq_eq_norm_sq (𝓕 (heavyTailGauss d R)),
    re_inner_convolutionOp_self ha hsym, ← integral_const_mul]
  have hint1 : Integrable (fun η : E ↦
      aMax a * ‖((𝓕 (heavyTailGauss d R) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume :=
    (integrable_lp_norm_sq (𝓕 (heavyTailGauss d R))).const_mul (aMax a)
  have hint2 := integrable_kernelFourierRe_mul_fourier_sq ha (heavyTailGauss d R)
  rw [← integral_sub hint1 hint2]
  have hFour : ((𝓕 (heavyTailGauss d R) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      𝓕 (heavyTailGaussFn d R) := by
    have heq : heavyTailGauss d R = (memLp_heavyTailGaussFn d hR).toLp (heavyTailGaussFn d R) := by
      simp [heavyTailGauss, hR]
    rw [heq]
    exact (integrable_heavyTailGaussFn d hR).coeFn_fourier_toLp (memLp_heavyTailGaussFn d hR)
  have hFour_val (η : E) : ‖𝓕 (heavyTailGaussFn d R) η‖ ^ 2 =
      (2 * Real.pi * R) ^ d * Real.exp (-‖(2 * Real.pi * R) • η‖ ^ 2) := by
    let f : E → ℂ := fun v ↦ Complex.exp (-((1 / (2 * R ^ 2) : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2)
    have hf_eq : heavyTailGaussFn d R = fun v ↦ f v • ((Real.sqrt ((R ^ d)⁻¹) : ℝ) : ℂ) := by
      funext v; simp [heavyTailGaussFn, f, smul_eq_mul, mul_comm]
    have hsm : 𝓕 (heavyTailGaussFn d R) η =
        ((Real.sqrt ((R ^ d)⁻¹) : ℝ) : ℂ) * 𝓕 f η := by
      rw [hf_eq, TauCeti.fourier_smul_const, smul_eq_mul, mul_comm]
    have hb : 0 < ((1 / (2 * R ^ 2) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    have hgauss := fourier_gaussian_innerProductSpace (V := E) hb η
    rw [finrank_euclideanSpace_fin] at hgauss
    have hf' : f = fun v : E ↦ Complex.exp (-((1 / (2 * R ^ 2) : ℝ) : ℂ) * ‖v‖ ^ 2) := rfl
    rw [hsm, hf', hgauss, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hdiv : (Real.pi : ℂ) / ((1 / (2 * R ^ 2) : ℝ) : ℂ) = ((2 * Real.pi * R ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    have hpow_norm : ‖((Real.pi : ℂ) / ((1 / (2 * R ^ 2) : ℝ) : ℂ)) ^
        ((d : ℂ) / 2)‖ = (2 * Real.pi * R ^ 2) ^ ((d : ℝ) / 2) := by
      rw [hdiv, show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hpow_norm, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hpow1 : ((2 * Real.pi * R ^ 2) ^ ((d : ℝ) / 2)) ^ 2 = (2 * Real.pi * R ^ 2) ^ d := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hpow2 : (R ^ d)⁻¹ * (2 * Real.pi * R ^ 2) ^ d = (2 * Real.pi * R) ^ d := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 d, pow_mul]
      field_simp [hR.ne']; ring
    have hexp_sq : ‖Complex.exp (-Real.pi ^ 2 * (‖η‖ : ℂ) ^ 2 /
        ((1 / (2 * R ^ 2) : ℝ) : ℂ))‖ ^ 2 = Real.exp (-‖(2 * Real.pi * R) • η‖ ^ 2) := by
      have hexp_eq : -Real.pi ^ 2 * (‖η‖ : ℂ) ^ 2 / ((1 / (2 * R ^ 2) : ℝ) : ℂ) =
          ((-2 * Real.pi ^ 2 * R ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [hexp_eq, Complex.norm_exp, Complex.ofReal_re, ← Real.exp_nat_mul, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]
      congr 1; push_cast; ring
    rw [hpow1, ← mul_assoc, hpow2, hexp_sq]
  have hsub_eq : ∫ η : E, (aMax a * ‖((𝓕 (heavyTailGauss d R) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 -
        kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((𝓕 (heavyTailGauss d R) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) =
      (2 * Real.pi * R) ^ d * ∫ η : E, (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
        Real.exp (-‖(2 * Real.pi * R) • η‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hFour] with η hη
    rw [hη, hFour_val η]; ring
  rw [hsub_eq]
  let c : ℝ := 2 * Real.pi * R
  have hc : 0 < c := by positivity
  let g : E → ℝ := fun ξ ↦ (aMax a - kernelFourierRe a (R⁻¹ • ξ)) * Real.exp (-‖ξ‖ ^ 2)
  have hg_eq (η : E) : g (c • η) = (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
      Real.exp (-‖(2 * Real.pi * R) • η‖ ^ 2) := by
    dsimp [g, c]; rw [smul_smul, show R⁻¹ * (2 * Real.pi * R) = 2 * Real.pi by field_simp]
  simp_rw [← hg_eq]
  rw [Measure.integral_comp_smul_of_nonneg volume g c (hR := hc.le), finrank_euclideanSpace_fin,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc.ne'), one_mul, heavyTailChar_def]

private theorem heavyTailChar_mul_pow_mono {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    s₁ ^ d * heavyTailChar a s₁ ≤ s₂ ^ d * heavyTailChar a s₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  have hformula (s : ℝ) (hs : 0 < s) : s ^ d * heavyTailChar a s =
      ∫ η : E, (aMax a - kernelFourierRe a η) * Real.exp (-‖η‖ ^ 2 / s ^ 2) := by
    let g : E → ℝ := fun η ↦ (aMax a - kernelFourierRe a η) * Real.exp (-‖η‖ ^ 2 / s ^ 2)
    have hcomp (ξ : E) : g (s • ξ) =
        (aMax a - kernelFourierRe a (s • ξ)) * Real.exp (-‖ξ‖ ^ 2) := by
      dsimp [g]
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
      congr 2; field_simp [hs.ne']
    rw [heavyTailChar_def]
    simp_rw [← hcomp]
    rw [Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le), finrank_euclideanSpace_fin,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hs.ne'), one_mul]
  have hint (s : ℝ) (hs : 0 < s) : Integrable (fun η : E ↦
      (aMax a - kernelFourierRe a η) * Real.exp (-‖η‖ ^ 2 / s ^ 2)) volume := by
    let g : E → ℝ := fun η ↦ (aMax a - kernelFourierRe a η) * Real.exp (-‖η‖ ^ 2 / s ^ 2)
    have hcomp : (fun ξ : E ↦ g (s • ξ)) = fun ξ ↦
        (aMax a - kernelFourierRe a (s • ξ)) * Real.exp (-‖ξ‖ ^ 2) := by
      funext ξ; dsimp [g]
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
      congr 2; field_simp [hs.ne']
    exact (integrable_comp_smul_iff volume g hs.ne').mp (hcomp ▸ integrable_heavyTailChar ha s)
  rw [hformula s₁ hs₁, hformula s₂ hs₂]
  refine integral_mono (hint s₁ hs₁) (hint s₂ hs₂) fun η ↦ ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (sub_nonneg.mpr (kernelFourierRe_le_aMax a η))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hs₁ 2) (pow_le_pow_left₀ hs₁.le hle 2)

private theorem heavyTailChar_inv_le_of_mem_Ioc {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R r : ℝ} (hR : 0 < R) (hr : r ∈ Set.Ioc (R / 2) R) :
    heavyTailChar a R⁻¹ ≤ (2 : ℝ) ^ d * heavyTailChar a r⁻¹ := by
  have hr_pos : 0 < r := lt_trans (half_pos hR) hr.1
  have hle : R⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hr.2
  have hmono := heavyTailChar_mul_pow_mono ha (inv_pos.mpr hR) hle
  have h1 : R ^ d * ((R⁻¹) ^ d * heavyTailChar a R⁻¹) = heavyTailChar a R⁻¹ := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul]
  have h2 : R ^ d * ((r⁻¹) ^ d * heavyTailChar a r⁻¹) =
      (R / r) ^ d * heavyTailChar a r⁻¹ := by
    rw [← mul_assoc, ← mul_pow, div_eq_mul_inv]
  have hRr : R / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith [hr.1]
  have hpow : (R / r) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hRr d
  calc heavyTailChar a R⁻¹
      = R ^ d * ((R⁻¹) ^ d * heavyTailChar a R⁻¹) := h1.symm
    _ ≤ R ^ d * ((r⁻¹) ^ d * heavyTailChar a r⁻¹) :=
        mul_le_mul_of_nonneg_left hmono (pow_nonneg hR.le d)
    _ = (R / r) ^ d * heavyTailChar a r⁻¹ := h2
    _ ≤ (2 : ℝ) ^ d * heavyTailChar a r⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (heavyTailChar_nonneg a r⁻¹)

private theorem memLp_top_abs_bound {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x| ≤ M := by
  obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
  refine ⟨max |vMin V| |vMax V|, le_trans (abs_nonneg _) (le_max_left _ _), ?_⟩
  filter_upwards [hlo, hhi] with x hxlo hxhi
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le (vMin V), le_max_left |vMin V| |vMax V|]
  · linarith [le_abs_self (vMax V), le_max_right |vMin V| |vMax V|]

private theorem integrableOn_of_ae_abs_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) {M : ℝ}
    (hM : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x| ≤ M)
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : (volume : Measure (EuclideanSpace ℝ (Fin d))) s < ∞) :
    IntegrableOn V s volume :=
  IntegrableOn.of_bound hs hV.aestronglyMeasurable.restrict M
    (by filter_upwards [ae_restrict_of_ae hM] with x hx; simpa [Real.norm_eq_abs] using hx)

private theorem abs_setIntegral_le_of_ae_abs_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hM : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x| ≤ M)
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : (volume : Measure (EuclideanSpace ℝ (Fin d))) s < ∞) :
    |∫ x in s, V x| ≤ M * (volume : Measure (EuclideanSpace ℝ (Fin d))).real s := by
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae hs ?_
  filter_upwards [ae_restrict_of_ae hM] with x hx; simpa [Real.norm_eq_abs] using hx

private theorem volume_ball_eq_closedBall (hd : 0 < d) {r : ℝ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 r) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall 0 r) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall]

private theorem continuousOn_setIntegral_ball (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ContinuousOn (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, V x)
      (Set.Ioi 0) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨M, hM0, hM⟩ := memLp_top_abs_bound hV
  let C : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hC : 0 ≤ C := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)
    dsimp [C]; positivity
  have hdiff {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
      |(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂, V x) -
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁, V x)| ≤
        M * C * (r₂ ^ d - r₁ ^ d) := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁ ⊆ Metric.ball 0 r₂ :=
      Metric.ball_subset_ball hle
    have hdiff_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂ \ Metric.ball 0 r₁) < ∞ :=
      (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
    have hsplit : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂, V x) =
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁, V x) +
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂ \ Metric.ball 0 r₁, V x) := by
      rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (integrableOn_of_ae_abs_le hV hM measure_ball_lt_top)
        (integrableOn_of_ae_abs_le hV hM hdiff_lt), Set.union_sdiff_cancel hsub]
    rw [hsplit, add_sub_cancel_left]
    have hnorm := abs_setIntegral_le_of_ae_abs_le hM hdiff_lt
    have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂ \ Metric.ball 0 r₁) =
        C * (r₂ ^ d - r₁ ^ d) := by
      rw [Measure.real, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hsub)
        measure_ball_lt_top.ne, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball,
        Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (hr₁.trans hle), ENNReal.toReal_ofReal hr₁,
        ENNReal.toReal_ofReal hC]
      ring
    rwa [hvol, ← mul_assoc] at hnorm
  have hcont : ContinuousOn (fun r : ℝ ↦ M * C * r ^ d) (Set.Ioi 0) :=
    (continuous_const.mul (continuous_pow d)).continuousOn
  intro r₀ hr₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hcont r₀ hr₀) ε hε
  refine ⟨min δ (r₀ / 2), lt_min hδ (half_pos hr₀), fun r hr hdist ↦ ?_⟩
  have hmem := hδ_ball hr (lt_of_lt_of_le hdist (min_le_left _ _))
  rw [Real.dist_eq] at hmem ⊢
  rcases le_total r r₀ with hle | hle
  · have h2 : M * C * (r₀ ^ d - r ^ d) = |M * C * r ^ d - M * C * r₀ ^ d| := by
      rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg (mul_nonneg hM0 hC)
        (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hle d)))]
    rw [abs_sub_comm]; exact ((hdiff hr.le hle).trans_eq h2).trans_lt hmem
  · have h2 : M * C * (r ^ d - r₀ ^ d) = |M * C * r ^ d - M * C * r₀ ^ d| := by
      rw [← mul_sub, abs_of_nonneg (mul_nonneg (mul_nonneg hM0 hC)
        (sub_nonneg.mpr (pow_le_pow_left₀ hr₀.le hle d)))]
    exact ((hdiff hr₀.le hle).trans_eq h2).trans_lt hmem

private theorem setIntegral_annulus_eq_ball_sub (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 < r) :
    ∫ x in annulus d r, V x =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), V x) -
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, V x := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨M, _, hM⟩ := memLp_top_abs_bound hV
  have hcb_eq : (∫ x in Metric.closedBall (0 : E) (2 * r), V x) =
      ∫ x in Metric.ball (0 : E) (2 * r), V x := by
    refine setIntegral_congr_set ?_
    have hnull : volume (Metric.closedBall (0 : E) (2 * r) \ Metric.ball (0 : E) (2 * r)) = 0 := by
      rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, volume_ball_eq_closedBall hd, tsub_self]
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hnull, by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]⟩
  have hsub : Metric.ball (0 : E) r ⊆ Metric.closedBall (0 : E) (2 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hann_lt : (volume : Measure E) (Metric.closedBall (0 : E) (2 * r) \ Metric.ball 0 r) < ∞ :=
    (measure_mono Set.sdiff_subset).trans_lt
      (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := 2 * r))
  have hsplit : (∫ x in Metric.closedBall (0 : E) (2 * r), V x) =
      (∫ x in Metric.ball (0 : E) r, V x) + ∫ x in annulus d r, V x := by
    rw [annulus_eq_closedBall_sdiff_ball,
      ← setIntegral_union disjoint_sdiff_self_right
        (measurableSet_closedBall.diff measurableSet_ball)
        (integrableOn_of_ae_abs_le hV hM measure_ball_lt_top)
        (integrableOn_of_ae_abs_le hV hM hann_lt),
      Set.union_sdiff_cancel hsub]
  have hsplit' := hcb_eq.symm.trans hsplit; dsimp only [E] at hsplit'; linarith

private theorem continuousOn_annulusAvg (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ContinuousOn (annulusAvg V) (Set.Ioi 0) := by
  have hc1 := (continuousOn_setIntegral_ball hd hV).comp
    (continuous_const_mul 2).continuousOn fun r hr ↦ by
      rw [Set.mem_Ioi] at hr ⊢; exact mul_pos zero_lt_two hr
  have hc2 := continuousOn_setIntegral_ball hd hV
  have hsub : ContinuousOn (fun r : ℝ ↦ ∫ x in annulus d r, V x) (Set.Ioi 0) :=
    (hc1.sub hc2).congr fun r hr ↦ setIntegral_annulus_eq_ball_sub hd hV hr
  have hvol : ContinuousOn (fun r : ℝ ↦
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).real (annulus d r))⁻¹) (Set.Ioi 0) := by
    have hpos : ContinuousOn (fun r : ℝ ↦
        (r ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (annulus d 1))⁻¹)
        (Set.Ioi 0) := by
      refine ContinuousOn.inv₀ ((continuous_pow d).continuousOn.mul continuousOn_const) ?_
      intro r hr
      exact mul_ne_zero (pow_ne_zero d hr.ne') (volume_real_annulus_pos hd one_pos).ne'
    refine hpos.congr fun r hr ↦ ?_
    rw [volume_real_annulus_eq hd hr.le]
  exact (hvol.mul hsub).congr fun r _ ↦ annulusAvg_def V r

private theorem integrableOn_annulusAvg_Ioc (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (annulusAvg V) (Set.Ioc (R / 2) R) volume := by
  have hsub : Set.Icc (R / 2) R ⊆ Set.Ioi 0 := fun r hr ↦ lt_of_lt_of_le (half_pos hR) hr.1
  exact ((continuousOn_annulusAvg hd hV).mono hsub).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

private theorem ballVAvg_ge (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hV_lb : ∀ R : ℝ, R₀ ≤ R → R ^ (-(d : ℝ) / 4) ≤ annulusAvg V R)
    {R : ℝ} (hR : 2 * R₀ ≤ R) : R ^ (-(d : ℝ) / 4) ≤ ballVAvg V R := by
  have hR_pos : 0 < R := by linarith
  rw [ballVAvg_def]
  have hnonpos : -(d : ℝ) / 4 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
  have hmono : ∫ _ in Set.Ioc (R / 2) R, R ^ (-(d : ℝ) / 4) ≤
      ∫ r in Set.Ioc (R / 2) R, annulusAvg V r :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_annulusAvg_Ioc hd hV hR_pos) measurableSet_Ioc fun r hr ↦
      (Real.rpow_le_rpow_of_nonpos (by linarith [hr.1]) hr.2 hnonpos).trans
        (hV_lb r (by linarith [hr.1]))
  have hvol : volume.real (Set.Ioc (R / 2) R) = R / 2 := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [setIntegral_const, smul_eq_mul, hvol] at hmono
  calc R ^ (-(d : ℝ) / 4) = (2 / R) * (R / 2 * R ^ (-(d : ℝ) / 4)) := by field_simp
    _ ≤ (2 / R) * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

private theorem tendsto_heavyTailChar_div_ballVAvg (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hV_lb : ∀ R : ℝ, R₀ ≤ R → R ^ (-(d : ℝ) / 4) ≤ annulusAvg V R)
    (hRatio : Tendsto (fun R : ℝ ↦ heavyTailChar a R⁻¹ / annulusAvg V R) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ heavyTailChar a R⁻¹ / ballVAvg V R) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hRatio ((ε / 2) / (2 : ℝ) ^ d) (by positivity)
  refine ⟨max (2 * R₀) (2 * R₁), fun R hR ↦ ?_⟩
  have hR_ge_R0 : 2 * R₀ ≤ R := (le_max_left _ _).trans hR
  have hR_ge_R1 : 2 * R₁ ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hball_pos : 0 < ballVAvg V R :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hR_pos _) (ballVAvg_ge hd hV hR₀ hV_lb hR_ge_R0)
  have hpt : ∀ r ∈ Set.Ioc (R / 2) R, heavyTailChar a R⁻¹ ≤ (ε / 2) * annulusAvg V r := by
    intro r hr
    have hann_pos : 0 < annulusAvg V r :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hr.1]) _) (hV_lb r (by linarith [hr.1]))
    have hrat := hR₁ r (by linarith [hr.1, hR_ge_R1])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (heavyTailChar_nonneg a r⁻¹) hann_pos.le)] at hrat
    have hle1 : heavyTailChar a r⁻¹ ≤ ((ε / 2) / (2 : ℝ) ^ d) * annulusAvg V r :=
      (div_le_iff₀ hann_pos).mp hrat.le
    calc heavyTailChar a R⁻¹ ≤ (2 : ℝ) ^ d * heavyTailChar a r⁻¹ :=
          heavyTailChar_inv_le_of_mem_Ioc ha hR_pos hr
      _ ≤ (2 : ℝ) ^ d * (((ε / 2) / (2 : ℝ) ^ d) * annulusAvg V r) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (ε / 2) * annulusAvg V r := by field_simp
  have hint_le : (R / 2) * heavyTailChar a R⁻¹ ≤
      (ε / 2) * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r := by
    have hvol : volume.real (Set.Ioc (R / 2) R) = R / 2 := by
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    calc (R / 2) * heavyTailChar a R⁻¹ = ∫ _ in Set.Ioc (R / 2) R, heavyTailChar a R⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, hvol]
      _ ≤ ∫ r in Set.Ioc (R / 2) R, (ε / 2) * annulusAvg V r := setIntegral_mono_on
          (integrableOn_const (by simp))
          ((integrableOn_annulusAvg_Ioc hd hV hR_pos).const_mul (ε / 2)) measurableSet_Ioc hpt
      _ = (ε / 2) * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r := integral_const_mul _ _
  have hle_ball : heavyTailChar a R⁻¹ ≤ (ε / 2) * ballVAvg V R := by
    rw [ballVAvg_def]
    calc heavyTailChar a R⁻¹ = (2 / R) * ((R / 2) * heavyTailChar a R⁻¹) := by field_simp
      _ ≤ (2 / R) * ((ε / 2) * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (ε / 2) * ((2 / R) * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r) := by ring
  have hdiv : heavyTailChar a R⁻¹ / ballVAvg V R ≤ ε / 2 := (div_le_iff₀ hball_pos).mpr hle_ball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (heavyTailChar_nonneg a R⁻¹) hball_pos.le)]
  linarith

private theorem setIntegral_ball_telescoping (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t, V x) =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (t / 2 ^ k), V x) +
        ∑ j ∈ Finset.range k, ∫ x in annulus d (t / 2 ^ (j + 1)), V x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : 0 < t / 2 ^ (k + 1) := by positivity
    have htwo : t / 2 ^ k = 2 * (t / 2 ^ (k + 1)) := by rw [pow_succ]; ring
    have hstep := setIntegral_annulus_eq_ball_sub hd hV hr
    rw [← htwo] at hstep
    rw [ih, Finset.sum_range_succ]
    linarith

private theorem exists_pow_two_div_mem_Ico {R₀ t : ℝ} (hR₀ : 0 < R₀) (ht : 2 * R₀ ≤ t) :
    ∃ k : ℕ, 1 ≤ k ∧ R₀ ≤ t / 2 ^ k ∧ t / 2 ^ k < 2 * R₀ := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ t < 2 ^ (k + 1) * R₀ := by
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_atTop (t / R₀))).exists
    refine ⟨max n 1, le_max_right _ _, ?_⟩
    have h1 : t / R₀ < (2 : ℝ) ^ n := hn
    have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (max n 1 + 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact (div_lt_iff₀ hR₀).mp (h1.trans h2)
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ t < (2 : ℝ) ^ (k + 1) * R₀ := Nat.find_spec hex
  refine ⟨k, hk_spec.1, ?_, ?_⟩
  · rcases eq_or_lt_of_le hk_spec.1 with hk1 | hk1
    · rw [← hk1, pow_one, le_div_iff₀ (by norm_num)]; linarith
    · have hm_lt : k - 1 < k := Nat.sub_lt hk_spec.1 one_pos
      have hm_not : ¬ (1 ≤ k - 1 ∧ t < (2 : ℝ) ^ ((k - 1) + 1) * R₀) := Nat.find_min hex hm_lt
      have hm1 : 1 ≤ k - 1 := by omega
      have hle : (2 : ℝ) ^ k * R₀ ≤ t := by
        by_contra hlt
        push Not at hlt
        exact hm_not ⟨hm1, by rwa [Nat.sub_add_cancel hk_spec.1]⟩
      rwa [le_div_iff₀ (by positivity), mul_comm]
  · rw [div_lt_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (k + 1) * R₀ = 2 * R₀ * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    linarith [hk_spec.2]

private theorem integrable_gaussRadiusKernel {R : ℝ} (hR : 0 < R) :
    Integrable (fun t : ℝ ↦ (2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2)) volume := by
  have hmul : Integrable (fun t : ℝ ↦ t * Real.exp (-(1 / R ^ 2) * t ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / R ^ 2)
  exact (hmul.const_mul (2 / R ^ 2)).congr (.of_forall fun t ↦ by ring_nf)

private theorem layer_cake_exp (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-‖x‖ ^ 2 / R ^ 2) = ∫ t in Set.Ioi (0 : ℝ),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t).indicator (fun _ ↦ (1 : ℝ)) x *
        ((2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ -Real.exp (-t ^ 2 / R ^ 2)
  let f' : ℝ → ℝ := fun t ↦ (2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2)
  have hind : (fun t : ℝ ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t).indicator (fun _ ↦ (1 : ℝ)) x * f' t) =
      (Set.Ioi ‖x‖).indicator f' := by
    funext t
    by_cases ht : ‖x‖ < t <;> simp [Metric.mem_ball, dist_zero_right, ht]
  rw [hind, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi (norm_nonneg x))]
  have hderiv : ∀ t ∈ Set.Ici ‖x‖, HasDerivAt f (f' t) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / R ^ 2) (-(2 * t) / R ^ 2) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 t).neg).div_const (R ^ 2)
    refine hd1.exp.neg.congr_deriv ?_
    dsimp [f']; ring
  have hint : IntegrableOn f' (Set.Ioi ‖x‖) volume := (integrable_gaussRadiusKernel hR).integrableOn
  have htend : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 / R ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (sq_pos_of_pos hR)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / R ^ 2)) atTop (𝓝 0) := by
      simp_rw [neg_div]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    simpa [f] using h2.neg
  simpa [f] using (integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend).symm

private theorem setIntegral_Ioi_gaussKernel {R : ℝ} (hR : 0 < R) :
    ∫ t in Set.Ioi (0 : ℝ), (2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2) = 1 := by
  have h := layer_cake_exp (d := 1) R hR 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Real.exp_zero] at h
  have hind : (fun t : ℝ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) t).indicator
      (fun _ ↦ (1 : ℝ)) 0 * ((2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2))) =ᵐ[volume.restrict
      (Set.Ioi 0)] fun t : ℝ ↦ (2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) ↦ ?_)
    simp [Set.indicator_of_mem (Metric.mem_ball_self ht)]
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hind)] at h
  exact h.symm

private theorem re_inner_potentialOp_heavyTailGauss_eq
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R : ℝ} (hR : 0 < R) :
    (⟪potentialOp V (heavyTailGauss d R), heavyTailGauss d R⟫_ℂ).re =
      R ^ (-(d : ℝ)) * ∫ t in Set.Ioi (0 : ℝ),
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t, V x) *
          ((2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [re_inner_potentialOp_self hV (heavyTailGauss d R)]
  obtain ⟨M, hM0, hM⟩ := memLp_top_abs_bound hV
  let V' : E → ℝ := fun x ↦ max (-M) (min M (hV.aestronglyMeasurable.mk V x))
  have hV'_meas : Measurable V' :=
    measurable_const.max
      (measurable_const.min hV.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have hV'_bd (x : E) : |V' x| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hVV' : V =ᵐ[volume] V' := by
    filter_upwards [hV.aestronglyMeasurable.ae_eq_mk, hM] with x hx hbx
    have habs := abs_le.mp hbx
    dsimp [V']; rw [← hx, min_eq_right habs.2, max_eq_right habs.1]
  have hball_eq (t : ℝ) : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t, V x) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t, V' x :=
    setIntegral_congr_ae measurableSet_ball (by filter_upwards [hVV'] with x hx _; exact hx)
  simp_rw [hball_eq]
  let K : ℝ → ℝ := fun t ↦ (2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2)
  let F : E × ℝ → ℝ := fun p ↦
    V' p.1 * (Metric.ball (0 : E) p.2).indicator (fun _ ↦ (1 : ℝ)) p.1 * K p.2
  have hF_meas : Measurable F := by
    have hopen : IsOpen {p : E × ℝ | ‖p.1‖ < p.2} := isOpen_lt continuous_fst.norm continuous_snd
    let ind : E × ℝ → ℝ := fun p ↦ (Metric.ball (0 : E) p.2).indicator (fun _ ↦ (1 : ℝ)) p.1
    have hind : ind = ({p : E × ℝ | ‖p.1‖ < p.2}).indicator (fun _ ↦ (1 : ℝ)) := by
      funext p
      by_cases hp : ‖p.1‖ < p.2 <;> simp [ind, Metric.mem_ball, dist_zero_right, hp]
    have hind_meas : Measurable ind := by
      rw [hind]; exact measurable_const.indicator hopen.measurableSet
    have hK_meas : Measurable (fun p : E × ℝ ↦ K p.2) := by dsimp [K]; fun_prop
    exact ((hV'_meas.comp measurable_fst).mul hind_meas).mul hK_meas
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hK_int : Integrable K ν := (integrable_gaussRadiusKernel hR).integrableOn
  have hF_prod : Integrable F (volume.prod ν) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨.of_forall fun x ↦ ?_, ?_⟩
    · refine (hK_int.const_mul M).mono (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) ↦ ?_)
      have hK_nn : 0 ≤ K t := by dsimp [K]; positivity
      have hind_le : |(Metric.ball (0 : E) t).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ Metric.ball (0 : E) t <;> simp [hx]
      dsimp [F]
      rw [abs_mul, abs_mul, abs_of_nonneg hK_nn, abs_of_nonneg (mul_nonneg hM0 hK_nn)]
      calc |V' x| * |(Metric.ball (0 : E) t).indicator (fun _ ↦ (1 : ℝ)) x| * K t
          ≤ M * 1 * K t := mul_le_mul_of_nonneg_right
            (mul_le_mul (hV'_bd x) hind_le (abs_nonneg _) hM0) hK_nn
        _ = M * K t := by ring
    · have hexp_int : Integrable (fun x : E ↦ M * Real.exp (-‖x‖ ^ 2 / R ^ 2)) volume :=
        ((integrable_rexp_neg_mul_sq_norm d (by positivity : (0 : ℝ) < 1 / R ^ 2)).const_mul
          M).congr (.of_forall fun x ↦ by ring_nf)
      refine hexp_int.mono hF_meas.aestronglyMeasurable.norm.integral_prod_right'
        (.of_forall fun x ↦ ?_)
      have hnonneg : 0 ≤ ∫ t : ℝ, ‖F (x, t)‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (mul_nonneg hM0 (Real.exp_pos _).le)]
      have heq_t : (fun t : ℝ ↦ ‖F (x, t)‖) =ᵐ[ν] fun t : ℝ ↦
          |V' x| * ((Metric.ball (0 : E) t).indicator (fun _ ↦ (1 : ℝ)) x * K t) := by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) ↦ ?_)
        have hK_nn : 0 ≤ K t := by dsimp [K]; positivity
        have hind_nn : 0 ≤ (Metric.ball (0 : E) t).indicator (fun _ ↦ (1 : ℝ)) x := by
          by_cases hx : x ∈ Metric.ball (0 : E) t <;> simp [hx]
        dsimp [F]
        rw [abs_mul, abs_mul, abs_of_nonneg hind_nn, abs_of_nonneg hK_nn, mul_assoc]
      rw [integral_congr_ae heq_t, integral_const_mul, ← layer_cake_exp R hR x]
      exact mul_le_mul_of_nonneg_right (hV'_bd x) (Real.exp_pos _).le
  have hswap := integral_integral_swap (f := Function.curry F) hF_prod
  dsimp only [Function.curry] at hswap
  have hlhs : ∫ x : E, ∫ t : ℝ, F (x, t) ∂ν =
      ∫ x : E, V' x * Real.exp (-‖x‖ ^ 2 / R ^ 2) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have heq : (fun t : ℝ ↦ F (x, t)) = fun t : ℝ ↦
        V' x * ((Metric.ball (0 : E) t).indicator (fun _ ↦ (1 : ℝ)) x * K t) := by
      funext t; dsimp [F]; ring
    dsimp only; rw [heq, integral_const_mul, ← layer_cake_exp R hR x]
  have hrhs : ∫ t : ℝ, ∫ x : E, F (x, t) ∂volume ∂ν =
      ∫ t in Set.Ioi (0 : ℝ), (∫ x in Metric.ball (0 : E) t, V' x) * K t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have heq : (fun x : E ↦ F (x, t)) =
        (Metric.ball (0 : E) t).indicator (fun x ↦ V' x * K t) := by
      funext x; by_cases hx : x ∈ Metric.ball (0 : E) t <;> simp [F, hx]
    dsimp only; rw [heq, integral_indicator measurableSet_ball, integral_mul_const]
  have hV_lhs : ∫ x : E, V x * ‖(heavyTailGauss d R : E → ℂ) x‖ ^ 2 =
      R ^ (-(d : ℝ)) * ∫ x : E, V' x * Real.exp (-‖x‖ ^ 2 / R ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [heavyTailGauss_ae (d := d) hR, hVV'] with x hx hVx
    rw [hx, hVx, heavyTailGaussFn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity),
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp,
      Complex.ofReal_re, ← Real.exp_nat_mul, Real.rpow_neg hR.le, Real.rpow_natCast]
    have hexp_arg : (2 : ℕ) * (-(1 / (2 * R ^ 2)) * ‖x‖ ^ 2) = -‖x‖ ^ 2 / R ^ 2 := by
      push_cast; ring
    rw [hexp_arg]; ring
  rw [hV_lhs, ← hlhs, hswap, hrhs]

private theorem exists_cstar_potential_lb (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hV_lb : ∀ R : ℝ, R₀ ≤ R → R ^ (-(d : ℝ) / 4) ≤ annulusAvg V R) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ R₁ : ℝ, max (2 * R₀) 1 ≤ R₁ ∧
      ∀ R : ℝ, R₁ ≤ R →
        cstar * ballVAvg V R ≤ (⟪potentialOp V (heavyTailGauss d R), heavyTailGauss d R⟫_ℂ).re := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨M, hM0, hM⟩ := memLp_top_abs_bound hV
  let C₀ : ℝ := M * (volume : Measure E).real (Metric.closedBall (0 : E) (2 * R₀))
  have hC₀ : 0 ≤ C₀ := mul_nonneg hM0 ENNReal.toReal_nonneg
  have hball_small {r : ℝ} (hr : r ≤ 2 * R₀) : -C₀ ≤ ∫ x in Metric.ball (0 : E) r, V x := by
    have hsub : Metric.ball (0 : E) r ⊆ Metric.closedBall 0 (2 * R₀) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr)
    have hnorm : |∫ x in Metric.ball (0 : E) r, V x| ≤ C₀ :=
      (abs_setIntegral_le_of_ae_abs_le hM measure_ball_lt_top).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub measure_closedBall_lt_top.ne) hM0)
    linarith [(abs_le.mp hnorm).1]
  have hball_large {t : ℝ} (ht : 2 * R₀ ≤ t) :
      -C₀ + (∫ x in annulus d (t / 2), V x) ≤ ∫ x in Metric.ball (0 : E) t, V x := by
    have ht_pos : 0 < t := by linarith
    obtain ⟨k, hk1, hk_lo, hk_hi⟩ := exists_pow_two_div_mem_Ico hR₀ ht
    rw [setIntegral_ball_telescoping hd hV ht_pos k]
    have hbase := hball_small hk_hi.le
    have hterm_nn : ∀ j ∈ Finset.range k, 0 ≤ ∫ x in annulus d (t / 2 ^ (j + 1)), V x := by
      intro j hj
      have hpow : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k :=
        pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj)
      have hr_ge : R₀ ≤ t / 2 ^ (j + 1) :=
        hk_lo.trans (div_le_div_of_nonneg_left ht_pos.le (by positivity) hpow)
      have hr_pos : 0 < t / 2 ^ (j + 1) := by positivity
      have hann_pos : 0 ≤ annulusAvg V (t / 2 ^ (j + 1)) :=
        (Real.rpow_pos_of_pos hr_pos _).le.trans (hV_lb _ hr_ge)
      rw [show (∫ x in annulus d (t / 2 ^ (j + 1)), V x) =
        volume.real (annulus d (t / 2 ^ (j + 1))) * annulusAvg V (t / 2 ^ (j + 1)) by
          rw [annulusAvg_def, ← mul_assoc,
            mul_inv_cancel₀ (volume_real_annulus_pos hd hr_pos).ne', one_mul]]
      exact mul_nonneg ENNReal.toReal_nonneg hann_pos
    have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hk1)
    simp only [zero_add, pow_one] at hsingle
    linarith
  let c₁ : ℝ := 2 * (volume : Measure E).real (annulus d 1) * (2 : ℝ)⁻¹ ^ d * Real.exp (-4)
  have hc₁ : 0 < c₁ := by
    have hvol1 := volume_real_annulus_pos hd one_pos
    have hexp := Real.exp_pos (-4 : ℝ)
    dsimp [c₁]; positivity
  have hmain_lb {R : ℝ} (hR : 2 * R₀ ≤ R) :
      c₁ * ballVAvg V R - C₀ * R ^ (-(d : ℝ)) ≤
        (⟪potentialOp V (heavyTailGauss d R), heavyTailGauss d R⟫_ℂ).re := by
    have hR_pos : 0 < R := by linarith
    rw [re_inner_potentialOp_heavyTailGauss_eq hV hR_pos]
    let K : ℝ → ℝ := fun t ↦ (2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2)
    let G : ℝ → ℝ := fun t ↦ ∫ x in Metric.ball (0 : E) t, V x
    have hK_int : IntegrableOn K (Set.Ioi 0) volume :=
      (integrable_gaussRadiusKernel hR_pos).integrableOn
    have hG_int : IntegrableOn (fun t ↦ G t * K t) (Set.Ioi 0) volume := by
      have hmeas_ball : AEStronglyMeasurable G (volume.restrict (Set.Ioi 0)) :=
        (continuousOn_setIntegral_ball hd hV).aestronglyMeasurable measurableSet_Ioi
      let C_d : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
      have hvol_t (t : ℝ) (ht : 0 < t) : volume.real (Metric.ball (0 : E) t) = C_d * t ^ d := by
        rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal]
        · ring
        · have := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1); positivity
      have hdom : IntegrableOn (fun t : ℝ ↦ (M * C_d * 2 / R ^ 2) *
          (t ^ ((d + 1 : ℕ) : ℝ) * Real.exp (-(1 / R ^ 2) * t ^ 2))) (Set.Ioi 0) volume :=
        ((integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / R ^ 2)
          (s := ((d + 1 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) d])).const_mul
          (M * C_d * 2 / R ^ 2)).integrableOn
      refine hdom.integrable.mono (hmeas_ball.mul hK_int.aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) ↦ ?_)
      have hK_nn : 0 ≤ K t := by dsimp [K]; positivity
      have hCd : 0 ≤ C_d := div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)).le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hK_nn,
        Real.norm_of_nonneg (by positivity)]
      have hle_t : |G t| ≤ M * C_d * t ^ d :=
        (abs_setIntegral_le_of_ae_abs_le hM measure_ball_lt_top).trans_eq
          (by rw [hvol_t t ht]; ring)
      calc |G t| * K t ≤ (M * C_d * t ^ d) * ((2 * t / R ^ 2) * Real.exp (-t ^ 2 / R ^ 2)) :=
            mul_le_mul_of_nonneg_right hle_t hK_nn
        _ = (M * C_d * 2 / R ^ 2) * (t ^ ((d + 1 : ℕ) : ℝ) * Real.exp (-(1 / R ^ 2) * t ^ 2)) := by
            rw [Real.rpow_natCast, pow_succ]; ring_nf
    let H : ℝ → ℝ := (Set.Ioc R (2 * R)).indicator fun t ↦ (∫ x in annulus d (t / 2), V x) * K t
    have ha1 : ContinuousOn (fun t : ℝ ↦ annulusAvg V (t / 2)) (Set.Icc R (2 * R)) :=
      (continuousOn_annulusAvg hd hV).comp (by fun_prop) fun t ht ↦ by
        rw [Set.mem_Ioi]; linarith [ht.1]
    have hH_cont : ContinuousOn (fun t : ℝ ↦ (∫ x in annulus d (t / 2), V x) * K t)
        (Set.Icc R (2 * R)) := by
      have hvol_cont : ContinuousOn (fun t : ℝ ↦ volume.real (annulus d (t / 2)))
          (Set.Icc R (2 * R)) :=
        (by fun_prop : ContinuousOn (fun t : ℝ ↦
          (t / 2) ^ d * (volume : Measure E).real (annulus d 1)) (Set.Icc R (2 * R))).congr
          fun t ht ↦ volume_real_annulus_eq hd (by linarith [ht.1] : 0 ≤ t / 2)
      have ha3 : ContinuousOn (fun t : ℝ ↦ ∫ x in annulus d (t / 2), V x) (Set.Icc R (2 * R)) :=
        (hvol_cont.mul ha1).congr fun t ht ↦ by
          have ht2 : 0 < t / 2 := by linarith [ht.1]
          rw [Pi.mul_apply, annulusAvg_def, ← mul_assoc,
            mul_inv_cancel₀ (volume_real_annulus_pos hd ht2).ne', one_mul]
      exact ha3.mul (by dsimp [K]; fun_prop)
    have hH_int_Ioc : IntegrableOn (fun t : ℝ ↦ (∫ x in annulus d (t / 2), V x) * K t)
        (Set.Ioc R (2 * R)) volume := hH_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hH_int_Ioi : IntegrableOn H (Set.Ioi 0) volume :=
      (hH_int_Ioc.integrable_indicator measurableSet_Ioc).integrableOn
    have hpt_le : ∀ t ∈ Set.Ioi (0 : ℝ), -C₀ * K t + H t ≤ G t * K t := by
      intro t ht
      have ht_nn : 0 ≤ t := Set.mem_Ioi.mp ht |>.le
      have hK_nn : 0 ≤ K t := by dsimp [K]; positivity
      by_cases htI : t ∈ Set.Ioc R (2 * R)
      · have hG := hball_large (le_trans hR htI.1.le)
        simp only [H, Set.indicator_of_mem htI]; linarith [mul_le_mul_of_nonneg_right hG hK_nn]
      · simp only [H, Set.indicator_of_notMem htI, add_zero]
        have hG_nn : -C₀ ≤ G t := by
          rcases le_or_gt t (2 * R₀) with hle | hgt
          · exact hball_small hle
          · have ht2 : 0 < t / 2 := by linarith
            have hann := (Real.rpow_pos_of_pos ht2 _).le.trans (hV_lb _ (by linarith))
            rw [annulusAvg_def] at hann
            have h2 := (mul_nonneg_iff_of_pos_left
              (inv_pos.mpr (volume_real_annulus_pos hd ht2))).mp hann
            linarith [hball_large hgt.le]
        exact mul_le_mul_of_nonneg_right hG_nn hK_nn
    have hint_mono : -C₀ + ∫ t in Set.Ioc R (2 * R), (∫ x in annulus d (t / 2), V x) * K t ≤
        ∫ t in Set.Ioi (0 : ℝ), G t * K t := by
      have hsub_Ioc : Set.Ioc R (2 * R) ⊆ Set.Ioi 0 := fun t ht ↦ lt_trans hR_pos ht.1
      have h1 : (∫ t in Set.Ioi (0 : ℝ), (-C₀ * K t + H t)) =
          -C₀ + ∫ t in Set.Ioc R (2 * R), (∫ x in annulus d (t / 2), V x) * K t := by
        rw [integral_add (hK_int.const_mul (-C₀)) hH_int_Ioi, integral_const_mul,
          setIntegral_Ioi_gaussKernel hR_pos, mul_one,
          setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub_Ioc]
      rw [← h1]
      exact setIntegral_mono_on ((hK_int.const_mul (-C₀)).add hH_int_Ioi) hG_int
        measurableSet_Ioi hpt_le
    have hIoc_lb : c₁ * ballVAvg V R ≤
        R ^ (-(d : ℝ)) * ∫ t in Set.Ioc R (2 * R), (∫ x in annulus d (t / 2), V x) * K t := by
      let c₂ : ℝ := (volume : Measure E).real (annulus d 1) * (2 : ℝ)⁻¹ ^ d *
        (2 / R) * Real.exp (-4)
      have hIoc_pt : ∀ t ∈ Set.Ioc R (2 * R),
          R ^ d * c₂ * annulusAvg V (t / 2) ≤ (∫ x in annulus d (t / 2), V x) * K t := by
        intro t ht
        have ht2_pos : 0 < t / 2 := by linarith [ht.1]
        have hann_nn : 0 ≤ annulusAvg V (t / 2) :=
          (Real.rpow_pos_of_pos ht2_pos _).le.trans (hV_lb _ (by linarith [ht.1]))
        have hvol_eq : (∫ x in annulus d (t / 2), V x) =
            (t / 2) ^ d * (volume : Measure E).real (annulus d 1) * annulusAvg V (t / 2) := by
          rw [← volume_real_annulus_eq hd ht2_pos.le, annulusAvg_def, ← mul_assoc,
            mul_inv_cancel₀ (volume_real_annulus_pos hd ht2_pos).ne', one_mul]
        have hpow_ge : R ^ d * (2 : ℝ)⁻¹ ^ d ≤ (t / 2) ^ d := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith [ht.1]) d
        have hK_ge : (2 / R) * Real.exp (-4) ≤ K t := by
          have ht_pos : 0 < t := lt_trans hR_pos ht.1
          have h1 : 2 / R ≤ 2 * t / R ^ 2 := by
            rw [div_le_div_iff₀ hR_pos (sq_pos_of_pos hR_pos)]; nlinarith [ht.1]
          have h2 : Real.exp (-4) ≤ Real.exp (-t ^ 2 / R ^ 2) := Real.exp_le_exp.mpr <| by
            rw [neg_div, neg_le_neg_iff, div_le_iff₀ (sq_pos_of_pos hR_pos)]
            nlinarith [ht.2, hR_pos]
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        rw [hvol_eq]
        calc R ^ d * c₂ * annulusAvg V (t / 2)
            = (R ^ d * (2 : ℝ)⁻¹ ^ d * (volume : Measure E).real (annulus d 1) *
                annulusAvg V (t / 2)) * ((2 / R) * Real.exp (-4)) := by dsimp [c₂]; ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_ge ENNReal.toReal_nonneg) hann_nn)
              hK_ge (by positivity)
              (mul_nonneg (mul_nonneg (pow_nonneg ht2_pos.le _) ENNReal.toReal_nonneg) hann_nn)
      have hset_le : R ^ d * c₂ * ∫ t in Set.Ioc R (2 * R), annulusAvg V (t / 2) ≤
          ∫ t in Set.Ioc R (2 * R), (∫ x in annulus d (t / 2), V x) * K t := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          ((ha1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
          hH_int_Ioc measurableSet_Ioc fun t ht ↦ by simpa [mul_assoc] using hIoc_pt t ht
      have hcov : (∫ t in Set.Ioc R (2 * R), annulusAvg V (t / 2)) =
          2 * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r := by
        have hind : (Set.Ioc R (2 * R)).indicator (fun t : ℝ ↦ annulusAvg V (t / 2)) =
            fun t ↦ (Set.Ioc (R / 2) R).indicator (annulusAvg V) ((1 / 2 : ℝ) • t) := by
          ext t; by_cases ht : t ∈ Set.Ioc R (2 * R)
          · have ht2 : (1 / 2 : ℝ) • t ∈ Set.Ioc (R / 2) R := by
              rw [smul_eq_mul]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
            rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht2, smul_eq_mul]; congr 1; ring
          · have ht2 : (1 / 2 : ℝ) • t ∉ Set.Ioc (R / 2) R := fun h ↦ by
              rw [smul_eq_mul] at h; exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht2]
        rw [← integral_indicator measurableSet_Ioc, hind,
          Measure.integral_comp_smul_of_nonneg volume _ (1 / 2 : ℝ) (hR := by norm_num),
          Module.finrank_self, pow_one, one_div, inv_inv, smul_eq_mul,
          integral_indicator measurableSet_Ioc]
      have hcalc : R ^ (-(d : ℝ)) * (R ^ d * c₂ * (2 * ∫ r in Set.Ioc (R / 2) R, annulusAvg V r)) =
          c₁ * ballVAvg V R := by
        rw [Real.rpow_neg hR_pos.le, Real.rpow_natCast, ballVAvg_def]; dsimp [c₁, c₂]; field_simp
      rw [← hcalc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR_pos.le _); rwa [← hcov]
    calc c₁ * ballVAvg V R - C₀ * R ^ (-(d : ℝ))
        ≤ R ^ (-(d : ℝ)) * (∫ t in Set.Ioc R (2 * R), (∫ x in annulus d (t / 2), V x) * K t) -
            C₀ * R ^ (-(d : ℝ)) := by linarith
      _ = R ^ (-(d : ℝ)) * (-C₀ + ∫ t in Set.Ioc R (2 * R),
            (∫ x in annulus d (t / 2), V x) * K t) := by ring
      _ ≤ R ^ (-(d : ℝ)) * ∫ t in Set.Ioi (0 : ℝ), G t * K t :=
            mul_le_mul_of_nonneg_left hint_mono (Real.rpow_nonneg hR_pos.le _)
  have htend_rpow : Tendsto (fun R : ℝ ↦ C₀ * R ^ (-(3 * (d : ℝ) / 4))) atTop (𝓝 0) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    simpa [neg_div] using (tendsto_const_nhds (x := C₀)).mul
      (tendsto_rpow_neg_atTop (by positivity : 0 < 3 * (d : ℝ) / 4))
  obtain ⟨R_c, hR_c⟩ := Metric.tendsto_atTop.mp htend_rpow (c₁ / 2) (half_pos hc₁)
  let R₁ := max (max (2 * R₀) 1) R_c
  refine ⟨c₁ / 2, half_pos hc₁, R₁, le_max_left _ _, fun R hR ↦ ?_⟩
  have hR_2R0 : 2 * R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR_1 : 1 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hR_pos : 0 < R := by linarith
  have hc_lt := hR_c R ((le_max_right _ _).trans hR)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hR_pos.le _))] at hc_lt
  have hC₀_le : C₀ * R ^ (-(d : ℝ)) ≤ (c₁ / 2) * ballVAvg V R := by
    have hrpow : R ^ (-(d : ℝ)) = R ^ (-(3 * (d : ℝ) / 4)) * R ^ (-(d : ℝ) / 4) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    rw [hrpow, ← mul_assoc]
    calc (C₀ * R ^ (-(3 * (d : ℝ) / 4))) * R ^ (-(d : ℝ) / 4)
        ≤ (c₁ / 2) * R ^ (-(d : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hc_lt.le (Real.rpow_nonneg hR_pos.le _)
      _ ≤ (c₁ / 2) * ballVAvg V R :=
          mul_le_mul_of_nonneg_left (ballVAvg_ge hd hV hR₀ hV_lb hR_2R0) (by positivity)
  linarith [hmain_lb hR_2R0]

private theorem offDiag_potential_heavyTailGauss_le
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x| ≤ M)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    ‖⟪potentialOp V (heavyTailGauss d R₁), heavyTailGauss d R₂⟫_ℂ‖ ≤
      M * (2 * Real.pi) ^ ((d : ℝ) / 2) * R₁ ^ ((d : ℝ) / 2) * R₂ ^ (-(d : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsymm : ⟪potentialOp V (heavyTailGauss d R₁), heavyTailGauss d R₂⟫_ℂ =
      ⟪heavyTailGauss d R₁, potentialOp V (heavyTailGauss d R₂)⟫_ℂ :=
    (isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_potentialOp V)) _ _
  rw [hsymm, L2.inner_def]
  have hint_prod : Integrable (fun x : E ↦
      M * (Real.sqrt ((R₁ ^ d)⁻¹) * Real.sqrt ((R₂ ^ d)⁻¹) *
        Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2))) volume :=
    ((integrable_rexp_neg_mul_sq_norm d
      (by positivity : (0 : ℝ) < 1 / (2 * R₁ ^ 2))).const_mul _).const_mul M
  have hnorm_le : ‖∫ x : E, ⟪(heavyTailGauss d R₁ : E → ℂ) x,
        (potentialOp V (heavyTailGauss d R₂) : E → ℂ) x⟫_ℂ‖ ≤
      M * Real.sqrt ((R₁ ^ d)⁻¹) * Real.sqrt ((R₂ ^ d)⁻¹) *
        ∫ x : E, Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2) := by
    calc ‖∫ x : E, ⟪(heavyTailGauss d R₁ : E → ℂ) x,
            (potentialOp V (heavyTailGauss d R₂) : E → ℂ) x⟫_ℂ‖
        ≤ ∫ x : E, M * (Real.sqrt ((R₁ ^ d)⁻¹) * Real.sqrt ((R₂ ^ d)⁻¹) *
            Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2)) := by
          refine norm_integral_le_of_norm_le hint_prod ?_
          filter_upwards [heavyTailGauss_ae (d := d) hR₁, heavyTailGauss_ae (d := d) hR₂,
            potentialOp_ae hV (heavyTailGauss d R₂), hM] with x hx1 hx2 hpot hxM
          rw [hpot, hx1, hx2, RCLike.inner_apply, norm_mul, norm_mul, starRingEnd_apply, norm_star,
            Complex.norm_real, Real.norm_eq_abs]
          have hfn (R : ℝ) : ‖heavyTailGaussFn d R x‖ =
              Real.sqrt ((R ^ d)⁻¹) * Real.exp (-(1 / (2 * R ^ 2)) * ‖x‖ ^ 2) := by
            dsimp [heavyTailGaussFn]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp,
              Complex.ofReal_re]
          have hn2 : ‖heavyTailGaussFn d R₂ x‖ ≤ Real.sqrt ((R₂ ^ d)⁻¹) := by
            rw [hfn R₂]
            exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
              (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_nonpos]; positivity))
          rw [hfn R₁]
          calc |V x| * ‖heavyTailGaussFn d R₂ x‖ *
                (Real.sqrt ((R₁ ^ d)⁻¹) * Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2))
              ≤ M * Real.sqrt ((R₂ ^ d)⁻¹) *
                  (Real.sqrt ((R₁ ^ d)⁻¹) * Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hxM hn2 (norm_nonneg _) hM0) (by positivity)
            _ = M * (Real.sqrt ((R₁ ^ d)⁻¹) * Real.sqrt ((R₂ ^ d)⁻¹) *
                  Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2)) := by ring
      _ = M * Real.sqrt ((R₁ ^ d)⁻¹) * Real.sqrt ((R₂ ^ d)⁻¹) *
            ∫ x : E, Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2) := by
          rw [integral_const_mul, integral_const_mul]; ring
  have hgauss_int : ∫ x : E, Real.exp (-(1 / (2 * R₁ ^ 2)) * ‖x‖ ^ 2) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * R₁ ^ d := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : (0 : ℝ) < 1 / (2 * R₁ ^ 2)),
      finrank_euclideanSpace_fin,
      show Real.pi / (1 / (2 * R₁ ^ 2)) = (2 * Real.pi) * R₁ ^ 2 by field_simp,
      Real.mul_rpow (by positivity) (sq_nonneg R₁), ← Real.rpow_natCast R₁ 2,
      ← Real.rpow_mul hR₁.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring,
      Real.rpow_natCast]
  have hpow_R1 : Real.sqrt ((R₁ ^ d)⁻¹) * R₁ ^ d = R₁ ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R₁ d, ← Real.rpow_neg hR₁.le,
      ← Real.rpow_mul hR₁.le, ← Real.rpow_add hR₁]; congr 1; ring
  have hpow_R2 : Real.sqrt ((R₂ ^ d)⁻¹) = R₂ ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R₂ d, ← Real.rpow_neg hR₂.le,
      ← Real.rpow_mul hR₂.le]; congr 1; ring
  calc ‖∫ x : E, ⟪(heavyTailGauss d R₁ : E → ℂ) x,
          (potentialOp V (heavyTailGauss d R₂) : E → ℂ) x⟫_ℂ‖
      ≤ M * Real.sqrt ((R₁ ^ d)⁻¹) * Real.sqrt ((R₂ ^ d)⁻¹) *
          ((2 * Real.pi) ^ ((d : ℝ) / 2) * R₁ ^ d) := hnorm_le.trans_eq (by rw [hgauss_int])
    _ = M * (2 * Real.pi) ^ ((d : ℝ) / 2) * (Real.sqrt ((R₁ ^ d)⁻¹) * R₁ ^ d) *
          Real.sqrt ((R₂ ^ d)⁻¹) := by ring
    _ = M * (2 * Real.pi) ^ ((d : ℝ) / 2) * R₁ ^ ((d : ℝ) / 2) * R₂ ^ (-(d : ℝ) / 2) := by
        rw [hpow_R1, hpow_R2]

private theorem heavyTail_conv_diff_ub
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {N : ℕ} {R : Fin N → ℝ} (hR_pos : ∀ j, 0 < R j) (c : Fin N → ℂ) :
    aMax a * ‖∑ j : Fin N, c j • heavyTailGauss d (R j)‖ ^ 2 -
        (⟪convolutionOp a (∑ j : Fin N, c j • heavyTailGauss d (R j)),
          ∑ j : Fin N, c j • heavyTailGauss d (R j)⟫_ℂ).re ≤
      (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 * heavyTailChar a (R j)⁻¹ := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : Fin N → Lp ℂ 2 (volume : Measure E) := fun j ↦ heavyTailGauss d (R j)
  let u : Lp ℂ 2 (volume : Measure E) := ∑ j : Fin N, c j • φ j
  rw [← Lp.norm_fourier_eq u, ← Lp.integral_norm_sq_eq_norm_sq (𝓕 u),
    re_inner_convolutionOp_self ha hsym u, ← integral_const_mul]
  have hFu : ((𝓕 u : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun η ↦ ∑ j : Fin N, c j * ((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η := by
    have hmap : 𝓕 u = ∑ j : Fin N, c j • 𝓕 (φ j) := by
      let e := Lp.fourierTransformₗᵢ E ℂ
      change e (∑ j, c j • φ j) = ∑ j, c j • e (φ j)
      simp only [map_sum, map_smul]
    rw [hmap]
    filter_upwards [lp_coeFn_sum (μ := (volume : Measure E)) Finset.univ
        (fun j ↦ c j • 𝓕 (φ j)),
      ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (c j) (𝓕 (φ j))] with η hsum hsm
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsm j, Pi.smul_apply, smul_eq_mul]
  have hint_j (j : Fin N) : Integrable (fun η : E ↦
      (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
        ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume := by
    refine (integrable_lp_norm_sq (𝓕 (φ j))).bdd_mul (c := 2 * ∫ z : E, ‖a z‖)
      ((continuous_const.sub ((continuous_kernelFourierRe ha).comp
        (continuous_const_smul _))).aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, kernelFourierRe_def]
    have ha_bd := (Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a ((2 * Real.pi) • η))
    have hmax_bd : |aMax a| ≤ ∫ z : E, ‖a z‖ := by
      have ha0 : -(∫ z : E, ‖a z‖) ≤ aMax a := by
        have h0 : -(∫ z : E, ‖a z‖) ≤ kernelFourierRe a 0 := by
          rw [kernelFourierRe_def]
          linarith [(abs_le.mp (Complex.abs_re_le_norm (kernelFourier a 0))).1,
            norm_kernelFourier_le a 0]
        exact h0.trans (kernelFourierRe_le_aMax a 0)
      have ha2 : aMax a ≤ ∫ z : E, ‖a z‖ := by
        rw [aMax_def]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨ξ, rfl⟩
        rw [kernelFourierRe_def]
        exact le_trans (le_abs_self _)
          ((Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a ξ))
      exact abs_le.mpr ⟨ha0, ha2⟩
    exact (abs_sub _ _).trans (by linarith)
  have hint_u : Integrable (fun η : E ↦ aMax a * ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2)
      volume := (integrable_lp_norm_sq (𝓕 u)).const_mul _
  have hint_u2 := integrable_kernelFourierRe_mul_fourier_sq ha u
  have hint_sum : Integrable (fun η : E ↦ (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 *
      ((aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
        ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2)) volume :=
    (integrable_finsetSum _ fun j _ ↦ (hint_j j).const_mul _).const_mul _
  have hae_le : ∀ᵐ η ∂(volume : Measure E),
      aMax a * ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 -
        kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 ≤
        (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 *
          ((aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
            ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) := by
    filter_upwards [hFu] with η hη
    rw [hη, ← sub_mul]
    have hcs : ‖∑ j : Fin N, c j * ((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 ≤
        (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 *
          ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 := by
      have h1 : ‖∑ j : Fin N, c j * ((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ≤
          ∑ j : Fin N, ‖c j‖ * ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ
          (fun j ↦ c j * ((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η)
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j : Fin N ↦ ‖c j‖ * ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖)
      simp only [Finset.card_univ, Fintype.card_fin, mul_pow] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
          ‖∑ j : Fin N, c j * ((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2
        ≤ (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
            ((N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 *
              ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr (kernelFourierRe_le_aMax a _))
      _ = (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 *
            ((aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
              ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  calc (∫ η : E, aMax a * ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) -
        ∫ η : E, kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2
      = ∫ η : E, (aMax a * ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 -
          kernelFourierRe a ((2 * Real.pi) • η) *
            ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) := (integral_sub hint_u hint_u2).symm
    _ ≤ ∫ η : E, (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 *
          ((aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
            ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) :=
        integral_mono_ae (hint_u.sub hint_u2) hint_sum hae_le
    _ = (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 * heavyTailChar a (R j)⁻¹ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hint_j j).const_mul _]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul]; congr 1
        have h1 : Integrable (fun η : E ↦
            aMax a * ‖((𝓕 (φ j) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume :=
          (integrable_lp_norm_sq (𝓕 (φ j))).const_mul _
        have h2 := integrable_kernelFourierRe_mul_fourier_sq ha (φ j)
        simp_rw [sub_mul]
        rw [integral_sub h1 h2, integral_const_mul,
          Lp.integral_norm_sq_eq_norm_sq (𝓕 (φ j)), Lp.norm_fourier_eq (φ j),
          ← re_inner_convolutionOp_self ha hsym (φ j)]
        exact re_inner_aMax_sub_convolutionOp_heavyTailGauss ha hsym (hR_pos j)

private theorem heavyTail_pot_quad_lb
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {cstar : ℝ} (hcstar : 0 < cstar)
    {φ : Fin N → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {w : Fin N → ℝ} (hw_pos : ∀ j, 0 < w j)
    (hdiag : ∀ j : Fin N, cstar * w j ≤ (⟪potentialOp V (φ j), φ j⟫_ℂ).re)
    (hoff : ∀ j k : Fin N, j ≠ k →
      ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖ ≤ (cstar / (4 * ((N : ℝ) + 1))) * Real.sqrt (w j * w k))
    (c : Fin N → ℂ) :
    (3 * cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j ≤
      (⟪potentialOp V (∑ j : Fin N, c j • φ j), ∑ j : Fin N, c j • φ j⟫_ℂ).re := by
  let u := ∑ j : Fin N, c j • φ j
  have hexpand : (⟪potentialOp V u, u⟫_ℂ).re =
      ∑ j : Fin N, (‖c j‖ ^ 2 * (⟪potentialOp V (φ j), φ j⟫_ℂ).re +
        ∑ k ∈ Finset.univ.erase j, (⟪c j • potentialOp V (φ j), c k • φ k⟫_ℂ).re) := by
    dsimp [u]
    rw [map_sum, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    have hcj : starRingEnd ℂ (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; push_cast; rfl
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hcj, Complex.re_ofReal_mul]
  have hdiag_lb : cstar * ∑ j : Fin N, ‖c j‖ ^ 2 * w j ≤
      ∑ j : Fin N, ‖c j‖ ^ 2 * (⟪potentialOp V (φ j), φ j⟫_ℂ).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm cstar, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdiag j) (sq_nonneg _)
  have hoff_sum : -(cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j ≤
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, (⟪c j • potentialOp V (φ j), c k • φ k⟫_ℂ).re := by
    have h1 (j : Fin N) {k : Fin N} (hk : k ∈ Finset.univ.erase j) :
        ‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖ ≤
          (cstar / (4 * ((N : ℝ) + 1))) *
            ((‖c j‖ * Real.sqrt (w j)) * (‖c k‖ * Real.sqrt (w k))) := by
      have hbd := hoff j k (Finset.ne_of_mem_erase hk).symm
      rw [Real.sqrt_mul (hw_pos j).le] at hbd
      calc ‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖
          ≤ ‖c j‖ * ‖c k‖ * ((cstar / (4 * ((N : ℝ) + 1))) *
              (Real.sqrt (w j) * Real.sqrt (w k))) :=
            mul_le_mul_of_nonneg_left hbd (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    have hsq_eq : ∑ j : Fin N, (‖c j‖ * Real.sqrt (w j)) ^ 2 = ∑ j : Fin N, ‖c j‖ ^ 2 * w j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_pos j).le]
    have hneg_le : ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          ‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖ ≤
        (cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j := by
      have hs1 : ∑ j : Fin N, ∑ k : Fin N, (cstar / (4 * ((N : ℝ) + 1))) *
            ((‖c j‖ * Real.sqrt (w j)) * (‖c k‖ * Real.sqrt (w k))) =
          (cstar / (4 * ((N : ℝ) + 1))) * (∑ j : Fin N, ‖c j‖ * Real.sqrt (w j)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
      calc ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            ‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖
          ≤ ∑ j : Fin N, ∑ k : Fin N, (cstar / (4 * ((N : ℝ) + 1))) *
              ((‖c j‖ * Real.sqrt (w j)) * (‖c k‖ * Real.sqrt (w k))) :=
            Finset.sum_le_sum fun j _ ↦ (Finset.sum_le_sum fun k hk ↦ h1 j hk).trans
              (Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity)
        _ = (cstar / (4 * ((N : ℝ) + 1))) * (∑ j : Fin N, ‖c j‖ * Real.sqrt (w j)) ^ 2 := hs1
        _ ≤ (cstar / (4 * ((N : ℝ) + 1))) * ((N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j) := by
            rw [← hsq_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
              (s := Finset.univ) (f := fun j : Fin N ↦ ‖c j‖ * Real.sqrt (w j))
        _ = ((N : ℝ) / ((N : ℝ) + 1)) * ((cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j) := by
            field_simp
        _ ≤ (cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j :=
            mul_le_of_le_one_left (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hw_pos j).le))
              ((div_le_one (by positivity)).mpr (by linarith))
    have hterm_ge (j k : Fin N) : -(‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖) ≤
        (⟪c j • potentialOp V (φ j), c k • φ k⟫_ℂ).re := by
      have hab := abs_le.mp (Complex.abs_re_le_norm (⟪c j • potentialOp V (φ j), c k • φ k⟫_ℂ))
      have hnorm : ‖⟪c j • potentialOp V (φ j), c k • φ k⟫_ℂ‖ =
          ‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖ := by
        rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, starRingEnd_apply, norm_star]
        ring
      linarith [hab.1, hnorm]
    calc -(cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j
        ≤ -(∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            ‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖) := by linarith
      _ = ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            -(‖c j‖ * ‖c k‖ * ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖) := by
          simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            (⟪c j • potentialOp V (φ j), c k • φ k⟫_ℂ).re :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_ge j k
  rw [hexpand, Finset.sum_add_distrib]; linarith

private theorem offDiag_potential_heavyTailGauss_pow4_le (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R₀ M R₁ gap : ℝ} (hR₀ : 0 < R₀) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x| ≤ M)
    (hV_lb : ∀ R : ℝ, R₀ ≤ R → R ^ (-(d : ℝ) / 4) ≤ annulusAvg V R)
    (hR₁_1 : 1 ≤ R₁) (hR₁_2R0 : 2 * R₀ ≤ R₁)
    (hRm : M * (2 * Real.pi) ^ ((d : ℝ) / 2) * R₁ ^ (-(d : ℝ) / 2) ≤ gap)
    {N : ℕ} (j k : Fin N) (hjk : j ≠ k) :
    let R : Fin N → ℝ := fun i ↦ R₁ ^ (4 ^ (i : ℕ))
    ‖⟪potentialOp V (heavyTailGauss d (R j)), heavyTailGauss d (R k)⟫_ℂ‖ ≤
      gap * Real.sqrt (ballVAvg V (R j) * ballVAvg V (R k)) := by
  intro R
  wlog hlt : j < k generalizing j k
  · have hsymm : ⟪potentialOp V (heavyTailGauss d (R j)), heavyTailGauss d (R k)⟫_ℂ =
        starRingEnd ℂ ⟪potentialOp V (heavyTailGauss d (R k)), heavyTailGauss d (R j)⟫_ℂ := by
      have hs : ⟪potentialOp V (heavyTailGauss d (R j)), heavyTailGauss d (R k)⟫_ℂ =
          ⟪heavyTailGauss d (R j), potentialOp V (heavyTailGauss d (R k))⟫_ℂ :=
        (isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_potentialOp V)) _ _
      rw [hs, inner_conj_symm]
    rw [hsymm, Complex.norm_conj, mul_comm (ballVAvg V (R j))]
    exact this k j hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)
  have hR_ge (i : Fin N) : R₁ ≤ R i :=
    le_self_pow₀ hR₁_1 (pow_ne_zero _ (by norm_num))
  have hR_pos (i : Fin N) : 0 < R i := by linarith [hR₁_1, hR_ge i]
  have hw_ge (i : Fin N) : (R i) ^ (-(d : ℝ) / 4) ≤ ballVAvg V (R i) :=
    ballVAvg_ge hd hV hR₀ hV_lb (hR₁_2R0.trans (hR_ge i))
  have hR_pow4 : (R j) ^ 4 ≤ R k := by
    dsimp [R]
    have h1 : (4 : ℕ) ^ (j : ℕ) * 4 ≤ 4 ^ (k : ℕ) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
    rw [← pow_mul]; exact pow_le_pow_right₀ hR₁_1 h1
  have hoff := offDiag_potential_heavyTailGauss_le hV hM0 hM (hR_pos j) (hR_pos k)
  have hpow_le : R j ^ ((d : ℝ) / 2) * R k ^ (-(d : ℝ) / 2) ≤
      R₁ ^ (-(d : ℝ) / 2) * Real.sqrt (R j ^ (-(d : ℝ) / 4) * R k ^ (-(d : ℝ) / 4)) := by
    have h1 : Real.sqrt (R j ^ (-(d : ℝ) / 4) * R k ^ (-(d : ℝ) / 4)) =
        R j ^ (-(d : ℝ) / 8) * R k ^ (-(d : ℝ) / 8) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg (hR_pos j).le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hR_pos j).le, ← Real.rpow_mul (hR_pos k).le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hRk4 : R k ^ (-(3 * (d : ℝ)) / 8) ≤ R j ^ (-(3 * (d : ℝ)) / 2) :=
      (Real.rpow_le_rpow_of_nonpos (pow_pos (hR_pos j) 4) hR_pow4
        (by have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; linarith)).trans_eq
        (by rw [← Real.rpow_natCast (R j) 4, ← Real.rpow_mul (hR_pos j).le]; congr 1; ring)
    have hRj_R1 : R j ^ (-(7 * (d : ℝ)) / 8) ≤ R₁ ^ (-(d : ℝ) / 2) := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith [hR_ge j]) (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) (hR_ge j) (by linarith))
    rw [h1, show R k ^ (-(d : ℝ) / 2) = R k ^ (-(3 * (d : ℝ)) / 8) * R k ^ (-(d : ℝ) / 8) by
      rw [← Real.rpow_add (hR_pos k)]; congr 1; ring]
    calc R j ^ ((d : ℝ) / 2) * (R k ^ (-(3 * (d : ℝ)) / 8) * R k ^ (-(d : ℝ) / 8))
        ≤ R j ^ ((d : ℝ) / 2) * (R j ^ (-(3 * (d : ℝ)) / 2) * R k ^ (-(d : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRk4
            (Real.rpow_nonneg (hR_pos k).le _)) (Real.rpow_nonneg (hR_pos j).le _)
      _ = R j ^ (-(7 * (d : ℝ)) / 8) * (R j ^ (-(d : ℝ) / 8) * R k ^ (-(d : ℝ) / 8)) := by
          rw [← mul_assoc, show R j ^ ((d : ℝ) / 2) * R j ^ (-(3 * (d : ℝ)) / 2) =
            R j ^ (-(7 * (d : ℝ)) / 8) * R j ^ (-(d : ℝ) / 8) by
            rw [← Real.rpow_add (hR_pos j), ← Real.rpow_add (hR_pos j)]; congr 1; ring]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRj_R1
            (mul_nonneg (Real.rpow_nonneg (hR_pos j).le _) (Real.rpow_nonneg (hR_pos k).le _))
  have hw_lb : Real.sqrt (R j ^ (-(d : ℝ) / 4) * R k ^ (-(d : ℝ) / 4)) ≤
      Real.sqrt (ballVAvg V (R j) * ballVAvg V (R k)) :=
    Real.sqrt_le_sqrt (mul_le_mul (hw_ge j) (hw_ge k) (Real.rpow_nonneg (hR_pos k).le _)
      (le_trans (Real.rpow_nonneg (hR_pos j).le _) (hw_ge j)))
  have hpi_nn : 0 ≤ M * (2 * Real.pi) ^ ((d : ℝ) / 2) :=
    mul_nonneg hM0 (Real.rpow_nonneg (by positivity) _)
  calc ‖⟪potentialOp V (heavyTailGauss d (R j)), heavyTailGauss d (R k)⟫_ℂ‖
      ≤ (M * (2 * Real.pi) ^ ((d : ℝ) / 2)) * (R j ^ ((d : ℝ) / 2) * R k ^ (-(d : ℝ) / 2)) :=
        hoff.trans_eq (by ring)
    _ ≤ (M * (2 * Real.pi) ^ ((d : ℝ) / 2)) *
          (R₁ ^ (-(d : ℝ) / 2) * Real.sqrt (R j ^ (-(d : ℝ) / 4) * R k ^ (-(d : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left hpow_le hpi_nn
    _ = (M * (2 * Real.pi) ^ ((d : ℝ) / 2) * R₁ ^ (-(d : ℝ) / 2)) *
          Real.sqrt (R j ^ (-(d : ℝ) / 4) * R k ^ (-(d : ℝ) / 4)) := by ring
    _ ≤ gap * Real.sqrt (ballVAvg V (R j) * ballVAvg V (R k)) :=
        mul_le_mul hRm hw_lb (Real.sqrt_nonneg _)
          (le_trans (mul_nonneg hpi_nn (Real.rpow_nonneg (by linarith) _)) hRm)

/-- **Heavy-tail discrete spectrum theorem (`\label{thm_heavy_tail}`, `main.tex:749-756`)**:
If `0 < d`, `a ∈ L¹(ℝᵈ)` satisfies `a(-x) = conj(a(x))`, `V ∈ L^∞(ℝᵈ)` vanishes at infinity,
`μ₁ = a_max`, `⟨V⟩(R) ≥ R^{-d/4}` for all sufficiently large `R`, and `ℓ_{â}(R⁻¹) / ⟨V⟩(R) → 0`
as `R → ∞`, then `nonlocalOp a V` has infinitely many discrete eigenvalues in
`(μ₁, a_max + V_max]` accumulating at `μ₁` (generalizing `\label{thm_heavy_tail}` by omitting
the automatic positivity and origin-maximum conditions `0 < a_max` and `a_max = Re â(0)`). -/
theorem theorem_thm_heavy_tail (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hmu1 : muOne a V = aMax a)
    (hV_lb : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → R ^ (-(d : ℝ) / 4) ≤ annulusAvg V R)
    (hRatio : Tendsto (fun R : ℝ ↦ heavyTailChar a R⁻¹ / annulusAvg V R) atTop (𝓝 0)) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hH : ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure E)) := not_finiteDimensional_L2 hd
  have hT : IsSelfAdjoint (-nonlocalOp a V) := (isSelfAdjoint_nonlocalOp hsym V).neg
  have hess : essentialInf (-nonlocalOp a V) = -muOne a V :=
    essentialInf_neg_nonlocalOp hd ha hsym hV hV0
  obtain ⟨R₀, hR₀, hV_lb'⟩ := hV_lb
  obtain ⟨cstar, hcstar, R_p, hR_p_ge, hV_pot_lb⟩ := exists_cstar_potential_lb hd hV hR₀ hV_lb'
  obtain ⟨M, hM0, hM⟩ := memLp_top_abs_bound hV
  have hRatio_ball := tendsto_heavyTailChar_div_ballVAvg hd ha hV hR₀ hV_lb' hRatio
  refine infinite_inter_Ioc_and_accPt_of_neg_discreteEigenvaluesBelow hd ha hsym hV hV0 ?_
  have hTFAE := tfae_infinite_discreteEigenvaluesBelow hH hT
  refine (hTFAE.out 1 5).mpr fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨⊥, inferInstance, Nat.zero_le _, fun x hx hx0 ↦
      (hx0 ((Submodule.mem_bot ℂ).mp hx)).elim⟩
  have hgap_pos : 0 < cstar / (4 * ((N : ℝ) + 1)) := by positivity
  obtain ⟨R_f, hR_f⟩ := Metric.tendsto_atTop.mp hRatio_ball (cstar / (4 * ((N : ℝ) + 1))) hgap_pos
  have htend_M : Tendsto (fun R : ℝ ↦ M * (2 * Real.pi) ^ ((d : ℝ) / 2) *
      R ^ (-(d : ℝ) / 2)) atTop (𝓝 0) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    simpa [neg_div] using (tendsto_const_nhds (x := M * (2 * Real.pi) ^ ((d : ℝ) / 2))).mul
      (tendsto_rpow_neg_atTop (by positivity : 0 < (d : ℝ) / 2))
  obtain ⟨R_m, hR_m⟩ := Metric.tendsto_atTop.mp htend_M (cstar / (4 * ((N : ℝ) + 1))) hgap_pos
  let R₁ := max (max R_p R_f) (max R_m 1)
  have hR₁_Rp : R_p ≤ R₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁_Rf : R_f ≤ R₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hR₁_Rm : R_m ≤ R₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₁_1 : 1 ≤ R₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hR₁_2R0 : 2 * R₀ ≤ R₁ := (le_max_left _ _).trans (hR_p_ge.trans hR₁_Rp)
  let R : Fin N → ℝ := fun j ↦ R₁ ^ (4 ^ (j : ℕ))
  have hR_ge_R1 (j : Fin N) : R₁ ≤ R j := le_self_pow₀ hR₁_1 (pow_ne_zero _ (by norm_num))
  have hR_pos (j : Fin N) : 0 < R j := by linarith [hR₁_1, hR_ge_R1 j]
  have hw_pos (j : Fin N) : 0 < ballVAvg V (R j) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (hR_pos j) _)
      (ballVAvg_ge hd hV hR₀ hV_lb' (hR₁_2R0.trans (hR_ge_R1 j)))
  let φ : Fin N → Lp ℂ 2 (volume : Measure E) := fun j ↦ heavyTailGauss d (R j)
  let w : Fin N → ℝ := fun j ↦ ballVAvg V (R j)
  have hconv_ub (c : Fin N → ℂ) :
      aMax a * ‖∑ j : Fin N, c j • φ j‖ ^ 2 -
          (⟪convolutionOp a (∑ j : Fin N, c j • φ j), ∑ j : Fin N, c j • φ j⟫_ℂ).re ≤
        (cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j := by
    refine (heavyTail_conv_diff_ub ha hsym hR_pos c).trans ?_
    have hterm (j : Fin N) : ‖c j‖ ^ 2 * heavyTailChar a (R j)⁻¹ ≤
        ‖c j‖ ^ 2 * ((cstar / (4 * ((N : ℝ) + 1))) * w j) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hrf := hR_f (R j) (hR₁_Rf.trans (hR_ge_R1 j))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (heavyTailChar_nonneg a _) (hw_pos j).le)] at hrf
      exact (div_le_iff₀ (hw_pos j)).mp hrf.le
    calc (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 * heavyTailChar a (R j)⁻¹
        ≤ (N : ℝ) * ∑ j : Fin N, ‖c j‖ ^ 2 * ((cstar / (4 * ((N : ℝ) + 1))) * w j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (Nat.cast_nonneg _)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * ((cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j) := by
          have heq : ∑ j : Fin N, ‖c j‖ ^ 2 * ((cstar / (4 * ((N : ℝ) + 1))) * w j) =
              (cstar / (4 * ((N : ℝ) + 1))) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          rw [heq]; field_simp
      _ ≤ (cstar / 4) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j :=
          mul_le_of_le_one_left (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hw_pos j).le))
            ((div_le_one (by positivity)).mpr (by linarith))
  have hoff_pot (j k : Fin N) (hjk : j ≠ k) :
      ‖⟪potentialOp V (φ j), φ k⟫_ℂ‖ ≤ (cstar / (4 * ((N : ℝ) + 1))) * Real.sqrt (w j * w k) := by
    have hRm := hR_m R₁ hR₁_Rm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hM0 (by positivity))
      (Real.rpow_nonneg (by linarith) _))] at hRm
    exact offDiag_potential_heavyTailGauss_pow4_le hd hV hR₀ hM0 hM hV_lb' hR₁_1 hR₁_2R0
      hRm.le j k hjk
  have hform_pos (c : Fin N → ℂ) :
      (cstar / 2) * ∑ j : Fin N, ‖c j‖ ^ 2 * w j ≤
        (⟪nonlocalOp a V (∑ j, c j • φ j), ∑ j, c j • φ j⟫_ℂ).re -
          muOne a V * ‖∑ j, c j • φ j‖ ^ 2 := by
    let u := ∑ j : Fin N, c j • φ j
    have hsplit : (⟪nonlocalOp a V u, u⟫_ℂ).re - muOne a V * ‖u‖ ^ 2 =
        (⟪potentialOp V u, u⟫_ℂ).re - (aMax a * ‖u‖ ^ 2 - (⟪convolutionOp a u, u⟫_ℂ).re) := by
      rw [nonlocalOp_apply, inner_add_left, Complex.add_re, hmu1]; ring
    have hpot_lb := heavyTail_pot_quad_lb hcstar hw_pos
      (fun j ↦ hV_pot_lb (R j) (hR₁_Rp.trans (hR_ge_R1 j))) hoff_pot c
    linarith [hconv_ub c]
  have hsum_pos {c : Fin N → ℂ} {j : Fin N} (hcj : c j ≠ 0) :
      0 < ∑ i : Fin N, ‖c i‖ ^ 2 * w i :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hcj)) (hw_pos j))
      (Finset.single_le_sum (f := fun i : Fin N ↦ ‖c i‖ ^ 2 * w i)
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (hw_pos i).le) (Finset.mem_univ j))
  have hli : LinearIndependent ℂ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hcj
    have hpos_qf := lt_of_lt_of_le (mul_pos (half_pos hcstar) (hsum_pos hcj)) (hform_pos c)
    rw [hc, map_zero, inner_zero_left, Complex.zero_re, norm_zero, zero_pow two_ne_zero,
      mul_zero, sub_zero] at hpos_qf
    exact lt_irrefl 0 hpos_qf
  let Vsub := Submodule.span ℂ (Set.range φ)
  have hV_fd : FiniteDimensional ℂ Vsub := FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
  have hV_dim : N ≤ Module.finrank ℂ Vsub := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨Vsub, hV_fd, hV_dim, fun x hx hx0 ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, c j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx0 (Finset.sum_eq_zero fun j _ ↦ by simp [hall j])
  have hpos_qf := lt_of_lt_of_le (mul_pos (half_pos hcstar) (hsum_pos hj₀)) (hform_pos c)
  rw [neg_apply, inner_neg_left, Complex.neg_re, hess]
  linarith

end HeavyTail

end Papers.arxiv_2311_08906
