module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne
public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import PaperLib.Analysis.HarmonicAnalysis.DavidJourneCorollaries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Calderón Commutator Kernel and Smooth Pointwise Hilbert Transform

This module establishes the standard Calderón–Zygmund kernel estimates ($\delta = 1$) for the
first Calderón commutator kernel $K_A(x, y) = \pi^{-1} \frac{A(x) - A(y)}{(x - y)^2}$ (and its
unnormalized variant) associated to a Lipschitz function $A : \mathbb{R} \to \mathbb{R}$, together
with the smooth principal-value Hilbert transform `hilbertSmoothApply` on real test functions
$\varphi \in \mathcal{D}(\top, \mathbb{R})$ and its almost-everywhere agreement with
`MeasureTheory.hilbertTransform`. All results are proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.calderonCommutatorKernel`: the $\pi^{-1}$-normalized off-diagonal
  Calderón commutator kernel $K_A(x, y) = \pi^{-1} \frac{A(x) - A(y)}{(x - y)^2}$.
* `Papers.arxiv_2308_10887.calderonCommutatorRawKernel`: the unnormalized Calderón commutator
  kernel $(A(x) - A(y)) / (x - y)^2$.
* `Papers.arxiv_2308_10887.isStandardCZKernel_calderonCommutatorKernel`: standard
  Calderón–Zygmund kernel estimates ($\delta = 1$) for $K_A$ when $A$ is $L$-Lipschitz.
* `Papers.arxiv_2308_10887.intervalIndicatorL2`: the $L^2(\mathbb{R}; \mathbb{C})$ class of
  $\mathbf{1}_{[a, b]}$.
* `Papers.arxiv_2308_10887.hilbertSmoothApply`: smooth pointwise principal-value Hilbert
  transform of a test function $\varphi \in \mathcal{D}(\top, \mathbb{R})$.
* `Papers.arxiv_2308_10887.ae_hilbertTransform_testFunction_eq`: almost-everywhere agreement of
  `MeasureTheory.hilbertTransform` on a real test function with `hilbertSmoothApply`.

## Source correspondence

* `main.tex`: §1.4 (definition of the first Calderón commutator
  $\mathcal{C}_A$ and standard Calderón–Zygmund kernel estimates for Lipschitz profiles $A$).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_10887

/-! ### 1. Calderón Commutator Kernel and Standard Kernel Estimates -/

/-- Normalized first Calderón commutator kernel
$K_A(x, y) = \pi^{-1} \frac{A(x) - A(y)}{(x - y)^2}$ valued in $\mathbb{C}$ (vanishing on the
diagonal $x = y$). -/
@[expose] noncomputable def calderonCommutatorKernel (A : ℝ → ℝ) (x y : ℝ) : ℂ :=
  ((Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `calderonCommutatorKernel`. -/
theorem calderonCommutatorKernel_def (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorKernel A x y = ((Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem calderonCommutatorKernel_apply (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorKernel A x y = ((Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2) : ℝ) : ℂ) :=
  rfl

/-- Unnormalized (raw) first Calderón commutator kernel $(A(x) - A(y)) / (x - y)^2$ matching the
source's normalization without $\pi^{-1}$. -/
@[expose] noncomputable def calderonCommutatorRawKernel (A : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (((A x - A y) / (x - y) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `calderonCommutatorRawKernel`. -/
theorem calderonCommutatorRawKernel_def (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorRawKernel A x y = (((A x - A y) / (x - y) ^ 2 : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem calderonCommutatorRawKernel_apply (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorRawKernel A x y = (((A x - A y) / (x - y) ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Relation between raw and $\pi^{-1}$-normalized Calderón commutator kernels. -/
theorem calderonCommutatorRawKernel_eq_pi_mul (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorRawKernel A x y = (Real.pi : ℂ) * calderonCommutatorKernel A x y := by
  simp only [calderonCommutatorRawKernel_def, calderonCommutatorKernel_def]
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Antisymmetry of `calderonCommutatorKernel`: $K_A(y, x) = -K_A(x, y)$. -/
theorem calderonCommutatorKernel_antisymm (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorKernel A y x = -calderonCommutatorKernel A x y := by
  simp only [calderonCommutatorKernel_def, ← Complex.ofReal_neg]
  congr 1
  have hsq : (y - x) ^ 2 = (x - y) ^ 2 := by ring
  rw [hsq]
  ring

/-- Antisymmetry of `calderonCommutatorRawKernel`: $K_A^{\mathrm{raw}}(y, x) =
-K_A^{\mathrm{raw}}(x, y)$. -/
theorem calderonCommutatorRawKernel_antisymm (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorRawKernel A y x = -calderonCommutatorRawKernel A x y := by
  rw [calderonCommutatorRawKernel_eq_pi_mul, calderonCommutatorRawKernel_eq_pi_mul,
    calderonCommutatorKernel_antisymm, mul_neg]

private lemma raw_kernel_size_and_smooth {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) :
    (∀ x y : ℝ, x ≠ y → |((A x - A y) / (x - y) ^ 2)| ≤ (L : ℝ) * dist x y ^ (-(1 : ℝ))) ∧
    (∀ x y y' : ℝ, 2 * dist y y' < dist x y' →
      |(A x - A y) / (x - y) ^ 2 - (A x - A y') / (x - y') ^ 2| ≤
        (14 * (L : ℝ)) * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-((1 : ℝ) + 1)))) := by
  have hlip : ∀ u v : ℝ, |A u - A v| ≤ (L : ℝ) * |u - v| := fun u v ↦ by
    simpa only [Real.dist_eq] using hA.dist_le_mul u v
  refine ⟨fun x y hxy ↦ ?_, fun x y y' h ↦ ?_⟩
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hpos : 0 < |x - y| := abs_pos.mpr hne
    rw [abs_div, abs_pow, sq, Real.dist_eq, Real.rpow_neg hpos.le, Real.rpow_one,
      div_le_iff₀ (mul_pos hpos hpos)]
    calc |A x - A y| ≤ (L : ℝ) * |x - y| := hlip x y
      _ = (L : ℝ) * |x - y|⁻¹ * (|x - y| * |x - y|) := by field_simp [hpos.ne']
  · simp_rw [Real.dist_eq] at h ⊢
    have hxy'_pos : 0 < |x - y'| := lt_of_le_of_lt (by positivity) h
    have hxy_ge : |x - y'| / 2 ≤ |x - y| := by
      have htri : |x - y'| ≤ |x - y| + |y - y'| := by
        simpa only [Real.dist_eq] using dist_triangle x y y'
      linarith
    have hxy_pos : 0 < |x - y| := lt_of_lt_of_le (half_pos hxy'_pos) hxy_ge
    have hxy_ne : (x - y) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr fun heq ↦ by
      subst heq; simp at hxy_pos)
    have hxy'_ne : (x - y') ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr fun heq ↦ by
      subst heq; simp at hxy'_pos)
    have hdecomp : (A x - A y) / (x - y) ^ 2 - (A x - A y') / (x - y') ^ 2 =
        (A y' - A y) / (x - y) ^ 2 +
          (A x - A y') * ((y - y') * ((x - y) + (x - y'))) /
            ((x - y) ^ 2 * (x - y') ^ 2) := by
      rw [div_sub_div _ _ hxy_ne hxy'_ne,
        show (A y' - A y) / (x - y) ^ 2 =
          ((A y' - A y) * (x - y') ^ 2) / ((x - y) ^ 2 * (x - y') ^ 2) from
          (mul_div_mul_right _ _ hxy'_ne).symm,
        ← add_div]
      congr 1
      ring
    rw [hdecomp]
    have hsq_ge : (|x - y'| / 2) ^ 2 ≤ |x - y| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hxy_ge 2
    have hterm1 : |(A y' - A y) / (x - y) ^ 2| ≤ 4 * (L : ℝ) * |y - y'| / |x - y'| ^ 2 := by
      rw [abs_div, abs_pow, abs_sub_comm (A y') (A y)]
      calc |A y - A y'| / |x - y| ^ 2
          ≤ ((L : ℝ) * |y - y'|) / (|x - y'| / 2) ^ 2 :=
            div_le_div₀ (mul_nonneg L.coe_nonneg (abs_nonneg _)) (hlip y y')
              (by positivity) hsq_ge
        _ = 4 * (L : ℝ) * |y - y'| / |x - y'| ^ 2 := by ring
    have hsum_le : |(x - y) + (x - y')| ≤ 5 / 2 * |x - y'| := by
      have hxy_le : |x - y| ≤ 3 / 2 * |x - y'| := by
        have htri : |x - y| ≤ |x - y'| + |y' - y| := by
          simpa only [Real.dist_eq] using dist_triangle x y' y
        rw [abs_sub_comm y' y] at htri
        linarith
      linarith [abs_add_le (x - y) (x - y')]
    have hterm2 : |(A x - A y') * ((y - y') * ((x - y) + (x - y'))) /
          ((x - y) ^ 2 * (x - y') ^ 2)| ≤
        10 * (L : ℝ) * |y - y'| / |x - y'| ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
      have hnum : |A x - A y'| * (|y - y'| * |(x - y) + (x - y')|) ≤
          ((L : ℝ) * |x - y'|) * (|y - y'| * (5 / 2 * |x - y'|)) :=
        mul_le_mul (hlip x y')
          (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) (by positivity) (by positivity)
      have hden : (|x - y'| / 2) ^ 2 * |x - y'| ^ 2 ≤ |x - y| ^ 2 * |x - y'| ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
      calc |A x - A y'| * (|y - y'| * |(x - y) + (x - y')|) / (|x - y| ^ 2 * |x - y'| ^ 2)
          ≤ (((L : ℝ) * |x - y'|) * (|y - y'| * (5 / 2 * |x - y'|))) /
              ((|x - y'| / 2) ^ 2 * |x - y'| ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 10 * (L : ℝ) * |y - y'| / |x - y'| ^ 2 := by
            field_simp [hxy'_pos.ne']
            ring
    have hrpow :
        |y - y'| ^ (1 : ℝ) * |x - y'| ^ (-((1 : ℝ) + 1)) = |y - y'| / |x - y'| ^ 2 := by
      rw [Real.rpow_one, show -((1 : ℝ) + 1) = -(2 : ℝ) by ring,
        Real.rpow_neg (abs_nonneg _), Real.rpow_two, div_eq_mul_inv]
    rw [hrpow]
    calc |(A y' - A y) / (x - y) ^ 2 +
            (A x - A y') * ((y - y') * ((x - y) + (x - y'))) / ((x - y) ^ 2 * (x - y') ^ 2)|
        ≤ |(A y' - A y) / (x - y) ^ 2| +
            |(A x - A y') * ((y - y') * ((x - y) + (x - y'))) / ((x - y) ^ 2 * (x - y') ^ 2)| :=
          abs_add_le _ _
      _ ≤ 4 * (L : ℝ) * |y - y'| / |x - y'| ^ 2 + 10 * (L : ℝ) * |y - y'| / |x - y'| ^ 2 :=
          add_le_add hterm1 hterm2
      _ = (14 * (L : ℝ)) * (|y - y'| / |x - y'| ^ 2) := by ring

/-- When $A : \mathbb{R} \to \mathbb{R}$ is $L$-Lipschitz, the raw Calderón commutator kernel
$(A(x) - A(y)) / (x - y)^2$ is a standard Calderón–Zygmund kernel of exponent $\delta = 1$ with
size constant $L$ and smoothness constant $14 L$. -/
theorem isStandardCZKernel_calderonCommutatorRawKernel {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    MeasureTheory.IsStandardCZKernel (calderonCommutatorRawKernel A) L (14 * L) 1 := by
  obtain ⟨hsz, hsm⟩ := raw_kernel_size_and_smooth hA
  have hcontA : Continuous A := hA.continuous
  have hm : StronglyMeasurable (Function.uncurry (calderonCommutatorRawKernel A)) := by
    have hmeas : Measurable (Function.uncurry (calderonCommutatorRawKernel A)) := by
      change Measurable fun p : ℝ × ℝ ↦ (((A p.1 - A p.2) / (p.1 - p.2) ^ 2 : ℝ) : ℂ)
      exact Complex.measurable_ofReal.comp
        (((hcontA.measurable.comp measurable_fst).sub
          (hcontA.measurable.comp measurable_snd)).div
          ((measurable_fst.sub measurable_snd).pow_const 2))
    exact hmeas.stronglyMeasurable
  refine ⟨inferInstance, hm, one_pos, fun x y hxy ↦ ?_, fun x y y' h ↦ ?_, fun x x' y h ↦ ?_⟩
  · rw [calderonCommutatorRawKernel_apply, Complex.norm_real, Real.norm_eq_abs,
      Module.finrank_self, Nat.cast_one]
    exact hsz x y hxy
  · rw [calderonCommutatorRawKernel_apply, calderonCommutatorRawKernel_apply,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Module.finrank_self, Nat.cast_one, NNReal.coe_mul, NNReal.coe_ofNat]
    exact hsm x y y' h
  · have hanti : ‖calderonCommutatorRawKernel A x y - calderonCommutatorRawKernel A x' y‖ =
        ‖calderonCommutatorRawKernel A y x - calderonCommutatorRawKernel A y x'‖ := by
      rw [calderonCommutatorRawKernel_antisymm A y x, calderonCommutatorRawKernel_antisymm A y x',
        neg_sub_neg, norm_sub_rev]
    rw [hanti, calderonCommutatorRawKernel_apply, calderonCommutatorRawKernel_apply,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Module.finrank_self, Nat.cast_one, NNReal.coe_mul, NNReal.coe_ofNat, dist_comm x' y]
    rw [dist_comm x' y] at h
    exact hsm y x x' h

/-- When $A : \mathbb{R} \to \mathbb{R}$ is $L$-Lipschitz, the $\pi^{-1}$-normalized Calderón
commutator kernel `calderonCommutatorKernel A` is a standard Calderón–Zygmund kernel of exponent
$\delta = 1$ with size constant $\pi^{-1} L$ and smoothness constant $14 \pi^{-1} L$. -/
theorem isStandardCZKernel_calderonCommutatorKernel {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    MeasureTheory.IsStandardCZKernel (calderonCommutatorKernel A)
      (Real.pi⁻¹.toNNReal * L) (Real.pi⁻¹.toNNReal * (14 * L)) 1 := by
  rcases isStandardCZKernel_calderonCommutatorRawKernel hA with ⟨hfin, hm, hδ, hsz, hs₂, hs₁⟩
  have hpi_nn : (Real.pi⁻¹.toNNReal : ℝ) = Real.pi⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr Real.pi_pos.le)
  have hnorm_pi : ‖((Real.pi⁻¹ : ℝ) : ℂ)‖ = Real.pi⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have heq : calderonCommutatorKernel A =
      fun x y ↦ ((Real.pi⁻¹ : ℝ) : ℂ) * calderonCommutatorRawKernel A x y := by
    ext x y
    rw [calderonCommutatorKernel_def, calderonCommutatorRawKernel_def, ← Complex.ofReal_mul]
  rw [heq]
  refine ⟨hfin, hm.const_mul ((Real.pi⁻¹ : ℝ) : ℂ), hδ,
    fun x y hxy ↦ ?_, fun x y y' h ↦ ?_, fun x x' y h ↦ ?_⟩
  · rw [norm_mul, hnorm_pi, NNReal.coe_mul, hpi_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsz x y hxy) (inv_nonneg.mpr Real.pi_pos.le)
  · rw [← mul_sub, norm_mul, hnorm_pi, NNReal.coe_mul, hpi_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs₂ x y y' h) (inv_nonneg.mpr Real.pi_pos.le)
  · rw [← mul_sub, norm_mul, hnorm_pi, NNReal.coe_mul, hpi_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs₁ x x' y h) (inv_nonneg.mpr Real.pi_pos.le)

/-! ### 2. Interval Indicators and Smooth Pointwise Hilbert Transform of Test Functions -/

/-- The $L^2(\mathbb{R}; \mathbb{C})$ class of the indicator function $\mathbf{1}_{[a, b]}$. -/
@[expose] noncomputable def intervalIndicatorL2 (a b : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
    (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Icc_lt_top.ne)).toLp ((Set.Icc a b).indicator fun _ ↦ (1 : ℂ))

/-- Definitional unfolding of `intervalIndicatorL2`. -/
theorem intervalIndicatorL2_def (a b : ℝ) :
    intervalIndicatorL2 a b =
      (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
        (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet (1 : ℂ)
        (Or.inr measure_Icc_lt_top.ne)).toLp ((Set.Icc a b).indicator fun _ ↦ (1 : ℂ)) :=
  rfl

/-- Almost-everywhere representative of `intervalIndicatorL2 a b`. -/
theorem coeFn_intervalIndicatorL2 (a b : ℝ) :
    (intervalIndicatorL2 a b : ℝ → ℂ) =ᵐ[volume] (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) :=
  (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
    (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Icc_lt_top.ne)).coeFn_toLp

/-- Smooth principal-value Hilbert transform of a real test function
$\varphi \in \mathcal{D}(\top, \mathbb{R})$:
$$\mathrm{hilbertSmoothApply}\,\varphi(x) =
  \frac{1}{\pi} \int_0^\infty \frac{\varphi(x - t) - \varphi(x + t)}{t} \, dt.$$ -/
@[expose] noncomputable def hilbertSmoothApply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t

/-- Definitional unfolding of `hilbertSmoothApply`. -/
theorem hilbertSmoothApply_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    hilbertSmoothApply φ x =
      Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t :=
  rfl

@[simp, grind =]
theorem hilbertSmoothApply_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    hilbertSmoothApply φ x =
      Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t :=
  rfl

/-- Quantitative support radius, supremum bound, and Lipschitz constant for a real test
function $\varphi \in \mathcal{D}(\top, \mathbb{R})$. -/
theorem exists_sup_and_lip_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ M₀ M₁ R : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 < R ∧
      tsupport (φ : ℝ → ℝ) ⊆ Metric.closedBall (0 : ℝ) R ∧
      (∀ x : ℝ, |φ x| ≤ M₀) ∧
      (∀ x y : ℝ, |φ x - φ y| ≤ M₁ * |x - y|) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    φ.hasCompactSupport.isCompact.isBounded
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsupp : tsupport (φ : ℝ → ℝ) ⊆ Metric.closedBall (0 : ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨B₀, hB₀⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hd_cont : Continuous (deriv (φ : ℝ → ℝ)) :=
    (φ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl
  have hd_cs : HasCompactSupport (deriv (φ : ℝ → ℝ)) := φ.hasCompactSupport.deriv
  obtain ⟨B₁, hB₁⟩ := hd_cs.exists_bound_of_continuous hd_cont
  set M₀ : ℝ := max B₀ 0
  set M₁ : ℝ := max B₁ 0
  refine ⟨M₀, M₁, R, le_max_right _ _, le_max_right _ _, hR_pos, hsupp,
    fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [Real.norm_eq_abs] using (hB₀ x).trans (le_max_left _ _)
  · have hdiff : Differentiable ℝ (φ : ℝ → ℝ) := φ.contDiff.differentiable (by simp)
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (C := M₁)
      (fun z _ ↦ hdiff z) (fun z _ ↦ (hB₁ z).trans (le_max_left B₁ 0)) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using hlip

private lemma norm_sub_add_div_le_of_lip {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {M₁ R B x t : ℝ}
    (hsupp : tsupport (φ : ℝ → ℝ) ⊆ Metric.closedBall (0 : ℝ) R)
    (hlip : ∀ u v : ℝ, |φ u - φ v| ≤ M₁ * |u - v|)
    (hB : |x| + R < B) (ht : 0 < t) :
    ‖(φ (x - t) - φ (x + t)) / t‖ ≤ (Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁) t := by
  by_cases htB : t ≤ B
  · rw [indicator_of_mem (show t ∈ Set.Ioc 0 B from ⟨ht, htB⟩),
      Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |φ (x - t) - φ (x + t)| ≤ M₁ * |(x - t) - (x + t)| := hlip _ _
      _ = 2 * M₁ * t := by
          rw [show (x - t) - (x + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)]; ring
  · rw [indicator_of_notMem (show t ∉ Set.Ioc 0 B from fun hm ↦ htB hm.2)]
    have hgt : |x| + R < t := lt_trans hB (not_le.mp htB)
    have h1 : x - t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
      have hle := mem_closedBall_zero_iff.mp (hsupp hm); rw [Real.norm_eq_abs] at hle
      have htri := abs_sub_abs_le_abs_sub t x
      rw [abs_of_pos ht, abs_sub_comm t x] at htri; linarith
    have h2 : x + t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
      have hle := mem_closedBall_zero_iff.mp (hsupp hm); rw [Real.norm_eq_abs] at hle
      have htri := abs_sub_abs_le_abs_sub t (-x)
      rw [abs_of_pos ht, abs_neg, sub_neg_eq_add, add_comm t x] at htri; linarith
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      sub_self, zero_div, norm_zero]

/-- Integrability of the principal-value difference quotient $(φ(x - t) - φ(x + t)) / t$ on
$(0, \infty)$ for every $\varphi \in \mathcal{D}(\top, \mathbb{R})$ and $x \in \mathbb{R}$. -/
theorem integrableOn_hilbertSmooth_slice (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (φ (x - t) - φ (x + t)) / t) (Set.Ioi 0) volume := by
  obtain ⟨_, M₁, R, _, _, _, hsupp, _, hlip⟩ := exists_sup_and_lip_testFunction φ
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (φ (x - t) - φ (x + t)) / t)
      (volume.restrict (Set.Ioi 0)) :=
    (((φ.continuous.comp (continuous_const.sub continuous_id)).sub
      (φ.continuous.comp (continuous_const.add continuous_id))).measurable.div
      measurable_id).aestronglyMeasurable
  set B : ℝ := |x| + R + 1
  have hdom : IntegrableOn
      ((Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁)) (Set.Ioi 0) volume :=
    Integrable.integrableOn <| (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact norm_sub_add_div_le_of_lip hsupp hlip (by dsimp [B]; linarith) ht

/-- Continuity of `hilbertSmoothApply φ` on $\mathbb{R}$. -/
theorem continuous_hilbertSmoothApply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Continuous (hilbertSmoothApply φ) := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  obtain ⟨_, M₁, R, _, _, _, hsupp, _, hlip⟩ := exists_sup_and_lip_testFunction φ
  set B : ℝ := |x₀| + R + 2
  have hdom : IntegrableOn ((Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁)) (Set.Ioi 0) volume :=
    Integrable.integrableOn <| (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  refine continuousAt_of_dominated (bound := (Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁))
    ?_ ?_ hdom ?_
  · exact .of_forall fun x ↦
      (((φ.continuous.comp (continuous_const.sub continuous_id)).sub
        (φ.continuous.comp (continuous_const.add continuous_id))).measurable.div
        measurable_id).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    have hx_le : |x| ≤ |x₀| + 1 := by
      have hd : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact norm_sub_add_div_le_of_lip hsupp hlip (by dsimp [B]; linarith) ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact (((φ.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).sub
      (φ.continuous.continuousAt.comp (continuousAt_id.add continuousAt_const))).div_const t)

/-- Differentiability and derivative commutation for `hilbertSmoothApply`:
$(\mathrm{hilbertSmoothApply}\,\varphi)' = \mathrm{hilbertSmoothApply}\,(\varphi')$. -/
theorem hasDerivAt_hilbertSmoothApply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x₀ : ℝ) :
    HasDerivAt (hilbertSmoothApply φ)
      (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x₀) x₀ := by
  let dφ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  have hdφ_eq : ∀ z : ℝ, (dφ : ℝ → ℝ) z = deriv (φ : ℝ → ℝ) z := fun z ↦ by
    simpa [dφ] using TestFunction.lineDerivOp_one_apply_eq_deriv φ z
  obtain ⟨_, M₂, R, _, _, _, hsupp_d, _, hlip_d⟩ := exists_sup_and_lip_testFunction dφ
  set B : ℝ := |x₀| + R + 2
  set bound : ℝ → ℝ := (Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₂)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume :=
    Integrable.integrableOn <| (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  have hdiff_φ : ∀ z : ℝ, HasDerivAt (φ : ℝ → ℝ) (dφ z) z := fun z ↦ by
    rw [hdφ_eq z]
    exact (φ.contDiff.differentiable (by simp) z).hasDerivAt
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun x t ↦ (φ (x - t) - φ (x + t)) / t)
    (F' := fun x t ↦ (dφ (x - t) - dφ (x + t)) / t)
    (s := Metric.ball x₀ 1) (bound := bound) (Metric.ball_mem_nhds x₀ one_pos)
    (.of_forall fun x ↦
      (((φ.continuous.comp (continuous_const.sub continuous_id)).sub
        (φ.continuous.comp (continuous_const.add continuous_id))).measurable.div
        measurable_id).aestronglyMeasurable)
    (integrableOn_hilbertSmooth_slice φ x₀)
    (((dφ.continuous.comp (continuous_const.sub continuous_id)).sub
      (dφ.continuous.comp (continuous_const.add continuous_id))).measurable.div
      measurable_id).aestronglyMeasurable
    ?_ hbound_int ?_
  · exact hparam.2.const_mul Real.pi⁻¹
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x hx
    have hx_le : |x| ≤ |x₀| + 1 := by
      have hd : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    exact norm_sub_add_div_le_of_lip hsupp_d hlip_d (by dsimp [B]; linarith) ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ x _
    have hd1 : HasDerivAt (fun x : ℝ ↦ φ (x - t)) (dφ (x - t)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hdiff_φ (x - t)).comp x ((hasDerivAt_id' x).sub_const t)
    have hd2 : HasDerivAt (fun x : ℝ ↦ φ (x + t)) (dφ (x + t)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hdiff_φ (x + t)).comp x ((hasDerivAt_id' x).add_const t)
    exact (hd1.sub hd2).div_const t

/-- Off the support of $\varphi$, `hilbertSmoothApply φ x` equals the non-singular Hilbert
integral $\pi^{-1} \int_{\mathbb{R}} \frac{\varphi(y)}{x - y} \, dy$. -/
theorem hilbertSmoothApply_eq_integral_of_notMem_tsupport (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {x : ℝ}
    (hx : x ∉ tsupport (φ : ℝ → ℝ)) :
    hilbertSmoothApply φ x = Real.pi⁻¹ * ∫ y : ℝ, φ y / (x - y) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds hx)
  obtain ⟨M₀, _, R, hM₀, _, _, hsupp, hsup, _⟩ := exists_sup_and_lip_testFunction φ
  have hne : ∀ y ∈ tsupport (φ : ℝ → ℝ), δ ≤ |x - y| := fun y hy ↦ by
    by_contra hlt
    exact hball (show y ∈ Metric.ball x δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact not_le.mp hlt) hy
  set B : ℝ := |x| + R + 1
  have hint_pos : IntegrableOn (fun t : ℝ ↦ φ (x - t) / t) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn ((Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ M₀ / δ)) (Set.Ioi 0) volume :=
      Integrable.integrableOn <| (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)
    refine hdom.mono' (((φ.continuous.comp (continuous_const.sub continuous_id)).measurable.div
      measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    by_cases htB : t ≤ B
    · rw [indicator_of_mem (show t ∈ Set.Ioc 0 B from ⟨ht, htB⟩),
        Real.norm_eq_abs, abs_div, abs_of_pos ht]
      by_cases hmem : x - t ∈ tsupport (φ : ℝ → ℝ)
      · have hδt : δ ≤ t := by
          have := hne (x - t) hmem
          rwa [show x - (x - t) = t by ring, abs_of_pos ht] at this
        exact div_le_div₀ hM₀ (hsup _) hδ hδt
      · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero, zero_div]
        positivity
    · rw [indicator_of_notMem (show t ∉ Set.Ioc 0 B from fun hm ↦ htB hm.2)]
      have hgt : |x| + R < t := by dsimp [B] at htB; linarith
      have h1 : x - t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
        have hle := mem_closedBall_zero_iff.mp (hsupp hm)
        rw [Real.norm_eq_abs] at hle
        have htri := abs_sub_abs_le_abs_sub t x
        rw [abs_of_pos ht, abs_sub_comm t x] at htri; linarith
      rw [image_eq_zero_of_notMem_tsupport h1, zero_div, norm_zero]
  have hint_neg : IntegrableOn (fun t : ℝ ↦ φ (x + t) / t) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn ((Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ M₀ / δ)) (Set.Ioi 0) volume :=
      Integrable.integrableOn <| (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)
    refine hdom.mono' (((φ.continuous.comp (continuous_const.add continuous_id)).measurable.div
      measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    by_cases htB : t ≤ B
    · rw [indicator_of_mem (show t ∈ Set.Ioc 0 B from ⟨ht, htB⟩),
        Real.norm_eq_abs, abs_div, abs_of_pos ht]
      by_cases hmem : x + t ∈ tsupport (φ : ℝ → ℝ)
      · have hδt : δ ≤ t := by
          have := hne (x + t) hmem
          rwa [show x - (x + t) = -t by ring, abs_neg, abs_of_pos ht] at this
        exact div_le_div₀ hM₀ (hsup _) hδ hδt
      · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero, zero_div]
        positivity
    · rw [indicator_of_notMem (show t ∉ Set.Ioc 0 B from fun hm ↦ htB hm.2)]
      have hgt : |x| + R < t := by dsimp [B] at htB; linarith
      have h2 : x + t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
        have hle := mem_closedBall_zero_iff.mp (hsupp hm)
        rw [Real.norm_eq_abs] at hle
        have htri := abs_sub_abs_le_abs_sub t (-x)
        rw [abs_of_pos ht, abs_neg, sub_neg_eq_add, add_comm t x] at htri; linarith
      rw [image_eq_zero_of_notMem_tsupport h2, zero_div, norm_zero]
  have hint_full : Integrable (fun y : ℝ ↦ φ y / (x - y)) volume := by
    have hdom : Integrable (fun y : ℝ ↦ |φ y| * δ⁻¹) volume :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_const δ⁻¹
    refine hdom.mono' ((φ.continuous.measurable.div
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_div]
    by_cases hy : y ∈ tsupport (φ : ℝ → ℝ)
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ (hne y hy)) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, zero_div, zero_mul]
  rw [hilbertSmoothApply_def]
  congr 1
  have hsub_fn : (fun t : ℝ ↦ (φ (x - t) - φ (x + t)) / t) =
      fun t : ℝ ↦ φ (x - t) / t - φ (x + t) / t := funext fun t ↦ sub_div _ _ _
  rw [hsub_fn, integral_sub hint_pos hint_neg]
  have hcov_all : ∫ y : ℝ, φ y / (x - y) = ∫ u : ℝ, φ (x - u) / u := by
    have h1 := integral_sub_left_eq_self (fun y : ℝ ↦ φ y / (x - y)) volume x
    rw [← h1]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; rw [show x - (x - u) = u by ring]
  have hint_u : Integrable (fun u : ℝ ↦ φ (x - u) / u) volume := by
    have h1 : Integrable (fun u : ℝ ↦ φ (x - u) / (x - (x - u))) volume :=
      hint_full.comp_sub_left x
    exact h1.congr (.of_forall fun u ↦ by dsimp only; rw [show x - (x - u) = u by ring])
  have hsplit_u := (integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi hint_u).symm
  rw [hcov_all, hsplit_u, Set.compl_Ioi, integral_Iic_eq_integral_Iio]
  have hneg_part : ∫ u in Set.Iio (0 : ℝ), φ (x - u) / u =
      -∫ t in Set.Ioi (0 : ℝ), φ (x + t) / t := by
    have h1 := integral_neg_eq_self
      ((Set.Iio (0 : ℝ)).indicator fun u : ℝ ↦ φ (x - u) / u) volume
    rw [integral_indicator measurableSet_Iio] at h1
    rw [← h1, ← integral_indicator measurableSet_Ioi, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [Pi.neg_apply]
    by_cases ht : 0 < t
    · have hnt : -t < 0 := neg_lt_zero.mpr ht
      rw [indicator_of_mem (show -t ∈ Set.Iio 0 from hnt),
        indicator_of_mem (show t ∈ Set.Ioi 0 from ht), sub_neg_eq_add, div_neg]
    · have hnt : ¬(-t < 0) := fun h ↦ ht (neg_lt_zero.mp h)
      rw [indicator_of_notMem (show -t ∉ Set.Iio 0 from hnt),
        indicator_of_notMem (show t ∉ Set.Ioi 0 from ht), neg_zero]
  rw [hneg_part, sub_eq_add_neg]

private lemma memLp_hilbertSmoothApply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemLp (fun x : ℝ ↦ (hilbertSmoothApply φ x : ℂ)) 2 volume := by
  obtain ⟨M₀, M₁, R, hM₀, hM₁, hR, hsupp, hsup, hlip⟩ := exists_sup_and_lip_testFunction φ
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (hilbertSmoothApply φ x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_hilbertSmoothApply φ)).aestronglyMeasurable
  set C₁ : ℝ := Real.pi⁻¹ * (2 * M₁ * (3 * R + 1))
  set C₂ : ℝ := Real.pi⁻¹ * (∫ y : ℝ, |φ y|)
  have hφ_int : Integrable (fun y : ℝ ↦ |φ y|) volume :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  have hdom : MemLp
      ((Metric.closedBall (0 : ℝ) (2 * R)).indicator (fun _ ↦ C₁) +
        (Set.Ioi (2 * R)).indicator (fun x ↦ C₂ * (x - R)⁻¹) +
        (Set.Iio (-(2 * R))).indicator (fun x ↦ C₂ * (-x - R)⁻¹)) 2 volume := by
    refine MemLp.add (MemLp.add ?_ ?_) ?_
    · exact memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet C₁
        (Or.inr (isCompact_closedBall (0 : ℝ) (2 * R)).measure_lt_top.ne)
    · have hm1 : AEStronglyMeasurable (fun x : ℝ ↦ C₂ * (x - R)⁻¹)
          (volume.restrict (Set.Ioi (2 * R))) :=
        (measurable_const.mul (measurable_id.sub measurable_const).inv).aestronglyMeasurable
      rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet, memLp_iff,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm1,
        ENNReal.toReal_ofNat]
      have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 : ℝ))) (Set.Ioi R) volume :=
        integrableOn_Ioi_rpow_of_lt (show -(2 : ℝ) < -1 by norm_num) hR
      have h2 : IntegrableOn (fun x : ℝ ↦ (x - R) ^ (-(2 : ℝ))) (Set.Ioi (2 * R)) volume := by
        have hcomp : IntegrableOn (fun x : ℝ ↦ (x - R) ^ (-(2 : ℝ)))
            ((fun x : ℝ ↦ x - R) ⁻¹' Set.Ioi R) volume :=
          ((measurePreserving_sub_right volume R).integrableOn_comp_preimage
            (Homeomorph.subRight R).measurableEmbedding).mpr h1
        exact hcomp.mono_set fun x (hx : 2 * R < x) ↦ show R < x - R by linarith
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hint_sq : IntegrableOn (fun x : ℝ ↦ (C₂ * (x - R)⁻¹) ^ 2)
          (Set.Ioi (2 * R)) volume := by
        refine IntegrableOn.congr_fun (h2.const_mul (C₂ ^ 2))
          (fun x (hx : 2 * R < x) ↦ ?_) measurableSet_Ioi
        have hpos : 0 < x - R := by linarith
        rw [Real.rpow_neg hpos.le, Real.rpow_two, ← inv_pow, ← mul_pow]
      have hfin := hint_sq.2; rw [HasFiniteIntegral] at hfin
      refine ((setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans_lt hfin).ne
      rw [ENNReal.rpow_ofNat, eNorm_pow]
    · have hm2 : AEStronglyMeasurable (fun x : ℝ ↦ C₂ * (-x - R)⁻¹)
          (volume.restrict (Set.Iio (-(2 * R)))) :=
        (measurable_const.mul (measurable_id.neg.sub measurable_const).inv).aestronglyMeasurable
      rw [memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet, memLp_iff,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm2,
        ENNReal.toReal_ofNat]
      have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 : ℝ))) (Set.Ioi R) volume :=
        integrableOn_Ioi_rpow_of_lt (show -(2 : ℝ) < -1 by norm_num) hR
      have hcomp1 : IntegrableOn (fun y : ℝ ↦ (y - R) ^ (-(2 : ℝ))) (Set.Ioi (2 * R)) volume :=
        (((measurePreserving_sub_right volume R).integrableOn_comp_preimage
          (Homeomorph.subRight R).measurableEmbedding).mpr h1).mono_set
          fun x (hx : 2 * R < x) ↦ show R < x - R by linarith
      have h2 : IntegrableOn (fun x : ℝ ↦ (-x - R) ^ (-(2 : ℝ)))
          (Set.Iio (-(2 * R))) volume :=
        (((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).mpr hcomp1).mono_set
          fun x (hx : x < -(2 * R)) ↦ show 2 * R < -x by linarith
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hint_sq : IntegrableOn (fun x : ℝ ↦ (C₂ * (-x - R)⁻¹) ^ 2)
          (Set.Iio (-(2 * R))) volume := by
        refine IntegrableOn.congr_fun (h2.const_mul (C₂ ^ 2))
          (fun x (hx : x < -(2 * R)) ↦ ?_) measurableSet_Iio
        have hpos : 0 < -x - R := by linarith
        rw [Real.rpow_neg hpos.le, Real.rpow_two, ← inv_pow, ← mul_pow]
      have hfin := hint_sq.2; rw [HasFiniteIntegral] at hfin
      refine ((setLIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_).trans_lt hfin).ne
      rw [ENNReal.rpow_ofNat, eNorm_pow]
  refine MemLp.mono' hdom hmeas (.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hx_ball : |x| ≤ 2 * R
  · have hmem_ball : x ∈ Metric.closedBall (0 : ℝ) (2 * R) := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hx_ball
    have hnot1 : x ∉ Set.Ioi (2 * R) := fun hm ↦ by linarith [le_abs_self x, show 2 * R < x from hm]
    have hnot2 : x ∉ Set.Iio (-(2 * R)) := fun hm ↦ by
      linarith [neg_le_abs x, show x < -(2 * R) from hm]
    simp only [Pi.add_apply, indicator_of_mem hmem_ball, indicator_of_notMem hnot1,
      indicator_of_notMem hnot2, add_zero]
    rw [hilbertSmoothApply_def, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    set B : ℝ := 3 * R + 1
    have hdom_slice : IntegrableOn ((Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁))
        (Set.Ioi 0) volume :=
      Integrable.integrableOn <| (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)
    calc |∫ t in Set.Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t|
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(φ (x - t) - φ (x + t)) / t‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi (0 : ℝ)))
                (fun t : ℝ ↦ (φ (x - t) - φ (x + t)) / t)
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁) t := by
          refine setIntegral_mono_on (integrableOn_hilbertSmooth_slice φ x).norm hdom_slice
            measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          exact norm_sub_add_div_le_of_lip hsupp hlip (by dsimp [B]; linarith) ht
      _ = 2 * M₁ * (3 * R + 1) := by
          have heq : ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁) t =
              ∫ t : ℝ, (Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ 2 * M₁) t :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun t (ht : t ∉ Set.Ioi (0 : ℝ)) ↦
              indicator_of_notMem (show t ∉ Set.Ioc 0 B from fun hm ↦ ht hm.1) _
          rw [heq, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le
            (by dsimp [B]; positivity), sub_zero, smul_eq_mul, mul_comm]
  · have hx_gt : 2 * R < |x| := not_le.mp hx_ball
    have hx_not_supp : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
      have hle := mem_closedBall_zero_iff.mp (hsupp hm); rw [Real.norm_eq_abs] at hle; linarith
    have hx_not_ball : x ∉ Metric.closedBall (0 : ℝ) (2 * R) := fun hm ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm; exact hx_ball hm
    rw [hilbertSmoothApply_eq_integral_of_notMem_tsupport φ hx_not_supp,
      abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hdist_ge : ∀ y ∈ tsupport (φ : ℝ → ℝ), |x| - R ≤ |x - y| := fun y hy ↦ by
      have hy_le := mem_closedBall_zero_iff.mp (hsupp hy); rw [Real.norm_eq_abs] at hy_le
      linarith [abs_sub_abs_le_abs_sub x y]
    have hint_div : Integrable (fun y : ℝ ↦ φ y / (x - y)) volume := by
      refine (hφ_int.mul_const (|x| - R)⁻¹).mono'
        ((φ.continuous.measurable.div
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_div]
      by_cases hy : y ∈ tsupport (φ : ℝ → ℝ)
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (hdist_ge y hy)) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, zero_div, zero_mul]
    have htail : Real.pi⁻¹ * |∫ y : ℝ, φ y / (x - y)| ≤ C₂ * (|x| - R)⁻¹ := by
      calc Real.pi⁻¹ * |∫ y : ℝ, φ y / (x - y)|
          ≤ Real.pi⁻¹ * ∫ y : ℝ, ‖φ y / (x - y)‖ :=
            mul_le_mul_of_nonneg_left (by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y : ℝ ↦ φ y / (x - y)))
              (inv_nonneg.mpr Real.pi_pos.le)
        _ ≤ Real.pi⁻¹ * ∫ y : ℝ, |φ y| * (|x| - R)⁻¹ := by
            refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
              (.of_forall fun _ ↦ norm_nonneg _) (hφ_int.mul_const _) (.of_forall fun y ↦ ?_))
              (inv_nonneg.mpr Real.pi_pos.le)
            dsimp only; rw [Real.norm_eq_abs, abs_div]
            by_cases hy : y ∈ tsupport (φ : ℝ → ℝ)
            · rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (hdist_ge y hy))
                (abs_nonneg _)
            · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, zero_div, zero_mul]
        _ = C₂ * (|x| - R)⁻¹ := by rw [integral_mul_const]; dsimp [C₂]; ring
    rcases lt_or_gt_of_ne (fun h : x = 0 ↦ by simp [h] at hx_gt; linarith) with hx_neg | hx_pos
    · have h1 : x < -(2 * R) := by rw [abs_of_neg hx_neg] at hx_gt; linarith
      have hnot1 : x ∉ Set.Ioi (2 * R) := fun hm ↦ by linarith [show 2 * R < x from hm]
      simp only [Pi.add_apply, indicator_of_notMem hx_not_ball, indicator_of_notMem hnot1,
        indicator_of_mem (show x ∈ Set.Iio (-(2 * R)) from h1), zero_add]
      rwa [abs_of_neg hx_neg] at htail
    · have h1 : 2 * R < x := by rwa [abs_of_pos hx_pos] at hx_gt
      have hnot2 : x ∉ Set.Iio (-(2 * R)) := fun hm ↦ by linarith [show x < -(2 * R) from hm]
      simp only [Pi.add_apply, indicator_of_notMem hx_not_ball,
        indicator_of_mem (show x ∈ Set.Ioi (2 * R) from h1),
        indicator_of_notMem hnot2, zero_add, add_zero]
      rwa [abs_of_pos hx_pos] at htail

private lemma tendsto_intervalIntegral_sin_two_pi_mul_div (ξ : ℝ) (hξ : ξ ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(N : ℝ), Real.sin (2 * Real.pi * ξ * t) / t)
      atTop (𝓝 (if 0 < ξ then Real.pi / 2 else -(Real.pi / 2))) := by
  by_cases hpos : 0 < ξ
  · rw [ite_eq_left hpos]
    have ha : 0 < 2 * Real.pi * ξ := mul_pos (mul_pos two_pos Real.pi_pos) hpos
    exact (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  · rw [ite_eq_right hpos]
    have hneg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hξ
    have ha : 0 < 2 * Real.pi * (-ξ) := mul_pos (mul_pos two_pos Real.pi_pos) (neg_pos.mpr hneg)
    have ht := ((TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha).comp
      tendsto_natCast_atTop_atTop).neg
    refine ht.congr fun N ↦ ?_
    rw [Function.comp_apply, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 2 * Real.pi * ξ * t = -(2 * Real.pi * (-ξ) * t) by ring, Real.sin_neg, neg_div]

private lemma exists_bound_intervalIntegral_sin_mul_div :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a R : ℝ), 0 ≤ R → |∫ t in (0 : ℝ)..R, Real.sin (a * t) / t| ≤ C := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp TauCeti.Contour.tendsto_integral_sinc_atTop 1 zero_lt_one)
  set K₀ : ℝ := max R₀ 0
  have hcont : Continuous fun B : ℝ ↦ ∫ u in (0 : ℝ)..B, Real.sinc u :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 K₀) hcont.continuousOn
  refine ⟨max |M| (Real.pi / 2 + 1), le_max_of_le_left (abs_nonneg M), fun a R hR ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [le_max_of_le_left (abs_nonneg M)]
  · have hcov1 : ∫ t in (0 : ℝ)..R, Real.sin (a * t) / t =
        ∫ u in (0 : ℝ)..(a * R), Real.sin u / u := by
      have h1 : ∫ t in (0 : ℝ)..R, Real.sin (a * t) / t =
          a * ∫ t in (0 : ℝ)..R, Real.sin (a * t) / (a * t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        by_cases ht : t = 0
        · simp [ht]
        · field_simp [ht, ha]
      rw [h1, intervalIntegral.mul_integral_comp_mul_left
        (f := fun u : ℝ ↦ Real.sin u / u) (a := (0 : ℝ)) (b := R) (c := a), mul_zero]
    have hcov2 : |∫ u in (0 : ℝ)..(a * R), Real.sin u / u| =
        |∫ u in (0 : ℝ)..(|a| * R), Real.sin u / u| := by
      rcases lt_or_gt_of_ne ha with haneg | hapos
      · rw [abs_of_neg haneg]
        have hc := intervalIntegral.integral_comp_neg
          (f := fun u : ℝ ↦ Real.sin u / u) (a := (0 : ℝ)) (b := -a * R)
        simp only [neg_zero, neg_neg, Real.sin_neg, neg_div_neg_eq, neg_mul] at hc
        rw [intervalIntegral.integral_symm 0 (a * R)] at hc
        rw [neg_mul, hc, abs_neg]
      · rw [abs_of_pos hapos]
    set B : ℝ := |a| * R
    have hB : 0 ≤ B := mul_nonneg (abs_nonneg a) hR
    have hsinc_eq : ∫ u in (0 : ℝ)..B, Real.sin u / u = ∫ u in (0 : ℝ)..B, Real.sinc u := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu _
      exact (Real.sinc_of_ne_zero (by simpa using hu)).symm
    rw [hcov1, hcov2, hsinc_eq]
    rcases le_or_gt B K₀ with hBK | hBK
    · exact ((hM B ⟨hB, hBK⟩).trans (le_abs_self M)).trans (le_max_left _ _)
    · have h1 := hR₀ B ((le_max_left R₀ 0).trans hBK.le)
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : |∫ u in (0 : ℝ)..B, Real.sinc u| ≤ Real.pi / 2 + 1 := by
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      exact h2.trans (le_max_right _ _)

/-- Almost-everywhere agreement of `MeasureTheory.hilbertTransform` on a real test function with
the smooth principal-value integral `hilbertSmoothApply φ`. -/
theorem ae_hilbertTransform_testFunction_eq (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∀ᵐ x : ℝ, MeasureTheory.hilbertTransform (MeasureTheory.testFunctionToLpComplex φ) x =
      (hilbertSmoothApply φ x : ℂ) := by
  let gLp : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_hilbertSmoothApply φ).toLp (fun x ↦ (hilbertSmoothApply φ x : ℂ))
  suffices hLp_eq :
      MeasureTheory.hilbertTransform (MeasureTheory.testFunctionToLpComplex φ) = gLp by
    rw [hLp_eq]
    exact (memLp_hilbertSmoothApply φ).coeFn_toLp
  refine MeasureTheory.lpToDistribution_injective (ContinuousLinearMap.ext fun ψ ↦ ?_)
  change inner ℂ (MeasureTheory.testFunctionToLpComplex ψ)
      (MeasureTheory.hilbertTransform (MeasureTheory.testFunctionToLpComplex φ)) =
    inner ℂ (MeasureTheory.testFunctionToLpComplex ψ) gLp
  rw [MeasureTheory.inner_testFunctionToLpComplex, MeasureTheory.inner_testFunctionToLpComplex,
    ← MeasureTheory.hilbertDistOp_apply]
  have hrhs_smooth : ∫ x : ℝ, gLp x * (ψ x : ℂ) =
      ∫ x : ℝ, (hilbertSmoothApply φ x : ℂ) * (ψ x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_hilbertSmoothApply φ).coeFn_toLp] with x hx
    rw [hx]
  rw [hrhs_smooth]
  let φS : SchwartzMap ℝ ℂ := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let ψS : SchwartzMap ℝ ℂ := (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ψ.contDiff)
  have hφS_coe : ∀ x : ℝ, φS x = (φ x : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
  have hψS_coe : ∀ x : ℝ, ψS x = (ψ x : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
  have hφ_toLp : MeasureTheory.testFunctionToLpComplex φ = φS.toLp 2 := by
    apply Lp.ext
    filter_upwards [MeasureTheory.coeFn_testFunctionToLpComplex φ, φS.coeFn_toLp 2] with x h1 h2
    rw [h1, h2, hφS_coe]
  have hψ_toLp : MeasureTheory.testFunctionToLpComplex ψ = ψS.toLp 2 := by
    apply Lp.ext
    filter_upwards [MeasureTheory.coeFn_testFunctionToLpComplex ψ, ψS.coeFn_toLp 2] with x h1 h2
    rw [h1, h2, hψS_coe]
  have hlhs : MeasureTheory.hilbertDistOp φ ψ =
      ∫ ξ : ℝ, TauCeti.rieszSymbol (1 : ℝ) ξ * 𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ) := by
    rw [MeasureTheory.hilbertDistOp_apply, ← MeasureTheory.inner_testFunctionToLpComplex,
      ← Lp.inner_fourier_eq (MeasureTheory.testFunctionToLpComplex ψ)
        (MeasureTheory.hilbertTransform (MeasureTheory.testFunctionToLpComplex φ)),
      MeasureTheory.hilbertTransform_def, TauCeti.fourier_rieszTransform, L2.inner_def,
      hφ_toLp, hψ_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) ((𝓕 φS).toLp 2),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ), (𝓕 φS).coeFn_toLp 2, (𝓕 ψS).coeFn_toLp 2]
      with ξ h1 h2 h3 h4
    rw [RCLike.inner_apply, h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul]
  obtain ⟨_, M₁, Rφ, _, _, _, hsupp_φ, _, hlip_φ⟩ := exists_sup_and_lip_testFunction φ
  obtain ⟨_, _, Rψ, _, _, _, hsupp_ψ, _, _⟩ := exists_sup_and_lip_testFunction ψ
  let N₀ : ℕ := Nat.ceil (Rψ + Rφ + 1)
  have hrhs_trunc : ∀ N : ℕ, N₀ ≤ N →
      ∫ x : ℝ, (hilbertSmoothApply φ x : ℂ) * (ψ x : ℂ) =
        (Real.pi⁻¹ : ℂ) * ∫ t in Set.Ioc (0 : ℝ) (N : ℝ),
          ((∫ x : ℝ, ((φ (x - t) - φ (x + t) : ℝ) : ℂ) * (ψ x : ℂ)) / (t : ℂ)) := by
    intro N hN
    have hN_gt : Rψ + Rφ < (N : ℝ) := by
      have h1 : Rψ + Rφ + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    have hx_eq : ∀ x : ℝ, (hilbertSmoothApply φ x : ℂ) * (ψ x : ℂ) =
        (Real.pi⁻¹ : ℂ) * (∫ t in Set.Ioc (0 : ℝ) (N : ℝ),
          (((φ (x - t) - φ (x + t)) / t : ℝ) : ℂ) * (ψ x : ℂ)) := fun x ↦ by
      by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
      · have hx_le : |x| ≤ Rψ := by
          have := mem_closedBall_zero_iff.mp (hsupp_ψ hxψ)
          rwa [Real.norm_eq_abs] at this
        have htrunc_t : ∫ t in Set.Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t =
            ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), (φ (x - t) - φ (x + t)) / t := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          by_cases ht0 : 0 < t
          · by_cases htN : t ≤ (N : ℝ)
            · rw [indicator_of_mem (show t ∈ Set.Ioi 0 from ht0),
                indicator_of_mem (show t ∈ Set.Ioc 0 (N : ℝ) from ⟨ht0, htN⟩)]
            · rw [indicator_of_mem (show t ∈ Set.Ioi 0 from ht0),
                indicator_of_notMem (show t ∉ Set.Ioc 0 (N : ℝ) from fun hm ↦ htN hm.2)]
              have ht_gt : Rψ + Rφ < t := lt_of_lt_of_le hN_gt (not_le.mp htN).le
              have h1 : x - t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
                have hle := mem_closedBall_zero_iff.mp (hsupp_φ hm)
                rw [Real.norm_eq_abs] at hle
                have htri := abs_sub_abs_le_abs_sub t x
                rw [abs_of_pos ht0, abs_sub_comm t x] at htri; linarith
              have h2 : x + t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
                have hle := mem_closedBall_zero_iff.mp (hsupp_φ hm)
                rw [Real.norm_eq_abs] at hle
                have htri := abs_sub_abs_le_abs_sub t (-x)
                rw [abs_of_pos ht0, abs_neg, sub_neg_eq_add, add_comm t x] at htri; linarith
              rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
                sub_self, zero_div]
          · rw [indicator_of_notMem (show t ∉ Set.Ioi 0 from ht0),
              indicator_of_notMem (show t ∉ Set.Ioc 0 (N : ℝ) from fun hm ↦ ht0 hm.1)]
        have hint_r : IntegrableOn (fun t : ℝ ↦ (φ (x - t) - φ (x + t)) / t)
            (Set.Ioc 0 (N : ℝ)) volume :=
          (integrableOn_hilbertSmooth_slice φ x).mono_set Set.Ioc_subset_Ioi_self
        have hclm := Complex.ofRealCLM.integral_comp_comm hint_r
        simp only [Complex.ofRealCLM_apply] at hclm
        rw [hilbertSmoothApply_def, htrunc_t, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
        congr 1; rw [← hclm, integral_mul_const]
      · simp [image_eq_zero_of_notMem_tsupport hxψ]
    simp_rw [hx_eq]
    rw [integral_const_mul]
    congr 1
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        (((φ (p.1 - p.2) - φ (p.1 + p.2)) / p.2 : ℝ) : ℂ) * (ψ p.1 : ℂ))
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ)))) := by
      have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ ‖ψ p.1‖ * (2 * M₁))
          (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ)))) :=
        (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.mul_prod
          (integrableOn_const measure_Ioc_lt_top.ne)
      have hmeas_c : Measurable fun p : ℝ × ℝ ↦
          (((φ (p.1 - p.2) - φ (p.1 + p.2)) / p.2 : ℝ) : ℂ) * (ψ p.1 : ℂ) :=
        (Complex.measurable_ofReal.comp
          (((φ.continuous.comp (continuous_fst.sub continuous_snd)).sub
            (φ.continuous.comp (continuous_fst.add continuous_snd))).measurable.div
            measurable_snd)).mul
          (Complex.measurable_ofReal.comp (ψ.continuous.comp continuous_fst).measurable)
      refine hdom_prod.mono' hmeas_c.aestronglyMeasurable ?_
      have hae_t : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))),
          p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) (N : ℝ) := by
        have hmr : (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ)))) =
            (volume.prod volume).restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) (N : ℝ)) := by
          conv_rhs => rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hmr]
        exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)
      filter_upwards [hae_t] with ⟨x, t⟩ ht
      have ht0 : 0 < t := ht.2.1
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos ht0, mul_comm ‖ψ x‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ ht0]
      calc |φ (x - t) - φ (x + t)| ≤ M₁ * |(x - t) - (x + t)| := hlip_φ _ _
        _ = 2 * M₁ * t := by
            rw [show (x - t) - (x + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)]
            ring
    rw [integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Complex.ofReal_div]; ring
  have hft_shift : ∀ (h ξ : ℝ),
      𝓕 (fun x : ℝ ↦ φS (x + h)) ξ =
        Complex.exp (2 * Real.pi * ξ * h * Complex.I) * 𝓕 φS ξ := fun h ξ ↦ by
    change 𝓕 (fun x : ℝ ↦ φS (x + h)) ξ =
      Complex.exp (2 * Real.pi * ξ * h * Complex.I) * 𝓕 (⇑φS) ξ
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul, ← integral_add_right_eq_self (fun u : ℝ ↦
        Complex.exp (2 * Real.pi * ξ * h * Complex.I) *
          (Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) • φS u)) h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hshift_inner : ∀ t : ℝ,
      ∫ x : ℝ, ((φ (x - t) - φ (x + t) : ℝ) : ℂ) * (ψ x : ℂ) =
        ∫ ξ : ℝ, ((-2 * Complex.I) * Complex.sin (2 * Real.pi * ξ * t)) *
          𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ) := fun t ↦ by
    let τ_neg : Lp ℂ 2 (volume : Measure ℝ) :=
      (volume : Measure ℝ).translateLp 2 (-t) (φS.toLp 2 volume)
    let τ_pos : Lp ℂ 2 (volume : Measure ℝ) :=
      (volume : Measure ℝ).translateLp 2 t (φS.toLp 2 volume)
    have hτ_neg : ⇑τ_neg =ᵐ[volume] fun x : ℝ ↦ φS (x + -t) :=
      (Measure.coeFn_translateLp (-t) (φS.toLp 2 volume)).trans
        ((measurePreserving_add_right (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae_eq_comp
          (φS.coeFn_toLp 2))
    have hτ_pos : ⇑τ_pos =ᵐ[volume] fun x : ℝ ↦ φS (x + t) :=
      (Measure.coeFn_translateLp t (φS.toLp 2 volume)).trans
        ((measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae_eq_comp
          (φS.coeFn_toLp 2))
    have hneg_L2 : MemLp (fun x : ℝ ↦ φS (x + -t)) 2 volume :=
      (φS.memLp 2).comp_measurePreserving (measurePreserving_add_right volume (-t))
    have hpos_L2 : MemLp (fun x : ℝ ↦ φS (x + t)) 2 volume :=
      (φS.memLp 2).comp_measurePreserving (measurePreserving_add_right volume t)
    have hτ_neg_eq : τ_neg = hneg_L2.toLp (fun x : ℝ ↦ φS (x + -t)) :=
      Lp.ext (hτ_neg.trans hneg_L2.coeFn_toLp.symm)
    have hτ_pos_eq : τ_pos = hpos_L2.toLp (fun x : ℝ ↦ φS (x + t)) :=
      Lp.ext (hτ_pos.trans hpos_L2.coeFn_toLp.symm)
    have hinner_sp : ∫ x : ℝ, ((φ (x - t) - φ (x + t) : ℝ) : ℂ) * (ψ x : ℂ) =
        inner ℂ (ψS.toLp 2 volume) (τ_neg - τ_pos) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ψS.coeFn_toLp 2, Lp.coeFn_sub τ_neg τ_pos, hτ_neg, hτ_pos]
        with x hψ hsub h1 h2
      rw [RCLike.inner_apply, hψ, hsub, Pi.sub_apply, h1, h2, ← sub_eq_add_neg,
        hφS_coe, hφS_coe, hψS_coe, Complex.conj_ofReal]
      push_cast; ring
    have hfour := Lp.inner_fourier_eq (ψS.toLp 2 volume) (τ_neg - τ_pos)
    rw [hinner_sp, ← hfour,
      show 𝓕 (τ_neg - τ_pos) = 𝓕 τ_neg - 𝓕 τ_pos from (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _,
      SchwartzMap.toLp_fourier_eq, L2.inner_def]
    have hf_neg := (φS.integrable.comp_add_right (-t)).coeFn_fourier_toLp hneg_L2
    have hf_pos := (φS.integrable.comp_add_right t).coeFn_fourier_toLp hpos_L2
    rw [← hτ_neg_eq] at hf_neg; rw [← hτ_pos_eq] at hf_pos
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 ψS).coeFn_toLp 2, Lp.coeFn_sub (𝓕 τ_neg) (𝓕 τ_pos), hf_neg, hf_pos]
      with ξ hψ hsub h1 h2
    rw [RCLike.inner_apply, hψ, hsub, Pi.sub_apply, h1, h2, hft_shift (-t) ξ, hft_shift t ξ]
    let z : ℂ := ((2 * Real.pi * ξ * t : ℝ) : ℂ)
    have hexp_diff : Complex.exp (2 * Real.pi * ξ * ((-t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (2 * Real.pi * ξ * t * Complex.I) =
        (-2 * Complex.I) * Complex.sin (2 * Real.pi * ξ * t) := by
      have he1 : (2 * Real.pi * ξ * ((-t : ℝ) : ℂ)) * Complex.I = (-z) * Complex.I := by
        rw [Complex.ofReal_neg]; dsimp [z]; push_cast; ring
      have he2 : (2 * Real.pi * ξ * t : ℂ) * Complex.I = z * Complex.I := by
        dsimp [z]; push_cast; ring
      rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      dsimp [z]; push_cast; ring
    calc (Complex.exp (2 * Real.pi * ξ * ((-t : ℝ) : ℂ) * Complex.I) * 𝓕 φS ξ -
            Complex.exp (2 * Real.pi * ξ * t * Complex.I) * 𝓕 φS ξ) *
          starRingEnd ℂ (𝓕 ψS ξ)
        = (Complex.exp (2 * Real.pi * ξ * ((-t : ℝ) : ℂ) * Complex.I) -
            Complex.exp (2 * Real.pi * ξ * t * Complex.I)) *
            𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ) := by ring
      _ = ((-2 * Complex.I) * Complex.sin (2 * Real.pi * ξ * t)) *
            𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ) := by rw [hexp_diff]
  let F : ℕ → ℂ := fun N ↦
    ∫ ξ : ℝ, (Real.pi⁻¹ : ℂ) * ((-2 * Complex.I) *
      ((∫ t in (0 : ℝ)..(N : ℝ), Real.sin (2 * Real.pi * ξ * t) / t : ℝ) : ℂ)) *
      𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ)
  have hfreq_trunc : ∀ N : ℕ, N₀ ≤ N →
      ∫ x : ℝ, (hilbertSmoothApply φ x : ℂ) * (ψ x : ℂ) = F N := fun N hN ↦ by
    dsimp only [F]
    rw [hrhs_trunc N hN]; simp_rw [hshift_inner]
    set C₁ : ℝ := SchwartzMap.seminorm ℝ 1 0 (𝓕 φS)
    have hC₁ : ∀ ξ : ℝ, |ξ| * ‖𝓕 φS ξ‖ ≤ C₁ := fun ξ ↦ by
      simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 1 0 (𝓕 φS) ξ
    have hprod_fub : Integrable (fun p : ℝ × ℝ ↦
        (((-2 * Complex.I) * Complex.sin (2 * Real.pi * p.2 * p.1)) *
          𝓕 φS p.2 * starRingEnd ℂ (𝓕 ψS p.2)) / (p.1 : ℂ))
        ((volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (4 * Real.pi * C₁) * ‖𝓕 ψS p.2‖)
          ((volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod volume) :=
        (((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
          (𝓕 ψS).integrable.norm).const_mul (4 * Real.pi * C₁)).congr
          (.of_forall fun p ↦ by dsimp only; ring)
      have hmeas : Measurable fun p : ℝ × ℝ ↦
          (((-2 * Complex.I) * Complex.sin (2 * Real.pi * p.2 * p.1)) *
            𝓕 φS p.2 * starRingEnd ℂ (𝓕 ψS p.2)) / (p.1 : ℂ) := by
        have hsin : Measurable fun p : ℝ × ℝ ↦ Complex.sin (2 * Real.pi * p.2 * p.1) :=
          Complex.continuous_sin.measurable.comp (by fun_prop)
        have hφm : Measurable fun p : ℝ × ℝ ↦ 𝓕 φS p.2 :=
          (𝓕 φS).continuous.measurable.comp measurable_snd
        have hψm : Measurable fun p : ℝ × ℝ ↦ starRingEnd ℂ (𝓕 ψS p.2) :=
          Complex.continuous_conj.measurable.comp ((𝓕 ψS).continuous.measurable.comp measurable_snd)
        exact (((measurable_const.mul hsin).mul hφm).mul hψm).div
          (Complex.measurable_ofReal.comp measurable_fst)
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      have hae_t : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod volume,
          p ∈ Set.Ioc (0 : ℝ) (N : ℝ) ×ˢ (Set.univ : Set ℝ) := by
        have hmr : ((volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod volume) =
            (volume.prod volume).restrict (Set.Ioc (0 : ℝ) (N : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
          conv_rhs => rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hmr]
        exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
      filter_upwards [hae_t] with ⟨t, ξ⟩ ht
      have ht0 : 0 < t := ht.1.1
      have hnorm2I : ‖(-2 : ℂ) * Complex.I‖ = 2 := by
        rw [norm_mul, show (-2 : ℂ) = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat,
          Complex.norm_I, mul_one]
      have hsin_eq :
          ‖Complex.sin (2 * Real.pi * ξ * t)‖ = |Real.sin (2 * Real.pi * ξ * t)| := by
        rw [show (2 : ℂ) * Real.pi * ξ * t = ((2 * Real.pi * ξ * t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div, norm_mul, norm_mul, norm_mul, hnorm2I, hsin_eq,
        Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, abs_of_pos ht0, div_le_iff₀ ht0]
      calc 2 * |Real.sin (2 * Real.pi * ξ * t)| * ‖𝓕 φS ξ‖ * ‖𝓕 ψS ξ‖
          ≤ 2 * |2 * Real.pi * ξ * t| * ‖𝓕 φS ξ‖ * ‖𝓕 ψS ξ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two) (norm_nonneg _))
              (norm_nonneg _)
        _ = 4 * Real.pi * (|ξ| * ‖𝓕 φS ξ‖) * ‖𝓕 ψS ξ‖ * t := by
              rw [abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos ht0]; ring
        _ ≤ 4 * Real.pi * C₁ * ‖𝓕 ψS ξ‖ * t := by gcongr; exact hC₁ ξ
    rw [← integral_const_mul]
    have hinner_t : ∀ t : ℝ,
        (Real.pi⁻¹ : ℂ) * ((∫ ξ : ℝ, ((-2 * Complex.I) * Complex.sin (2 * Real.pi * ξ * t)) *
          𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ)) / (t : ℂ)) =
        ∫ ξ : ℝ, (Real.pi⁻¹ : ℂ) * ((((-2 * Complex.I) * Complex.sin (2 * Real.pi * ξ * t)) *
          𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ)) / (t : ℂ)) := fun t ↦ by
      rw [div_eq_mul_inv, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ by ring)
    simp_rw [hinner_t]
    rw [integral_integral_swap (hprod_fub.const_mul (Real.pi⁻¹ : ℂ))]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    have hcongr : ∫ t in (0 : ℝ)..(N : ℝ),
        (Real.pi⁻¹ : ℂ) * ((((-2 * Complex.I) * Complex.sin (2 * Real.pi * ξ * t)) *
          𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ)) / (t : ℂ)) =
        ((Real.pi⁻¹ : ℂ) * (-2 * Complex.I) * 𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ)) *
          ∫ t in (0 : ℝ)..(N : ℝ), ((Real.sin (2 * Real.pi * ξ * t) / t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Complex.ofReal_div, Complex.ofReal_sin]; push_cast; ring
    have hint_sin : IntervalIntegrable (fun t : ℝ ↦ Real.sin (2 * Real.pi * ξ * t) / t)
        volume 0 (N : ℝ) := by
      have hsc : IntervalIntegrable
          (fun t : ℝ ↦ (2 * Real.pi * ξ) * Real.sinc (2 * Real.pi * ξ * t))
          volume 0 (N : ℝ) :=
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).intervalIntegrable
          0 (N : ℝ) |>.const_mul (2 * Real.pi * ξ)
      refine hsc.congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t (ht0 : t ≠ 0)
      by_cases hξ0 : ξ = 0
      · simp [hξ0]
      · have hne : 2 * Real.pi * ξ * t ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ0) ht0
        rw [Real.sinc_of_ne_zero hne, mul_div_assoc',
          mul_div_mul_left _ _ (left_ne_zero_of_mul hne)]
    have hclm := Complex.ofRealCLM.integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mp hint_sin)
    simp only [Complex.ofRealCLM_apply] at hclm
    rw [hcongr, intervalIntegral.integral_of_le (Nat.cast_nonneg N), hclm,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg N)]; ring
  obtain ⟨C_sin, hC_sin_nn, hC_sin⟩ := exists_bound_intervalIntegral_sin_mul_div
  set C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕 φS)
  have hC₀ : ∀ ξ : ℝ, ‖𝓕 φS ξ‖ ≤ C₀ := fun ξ ↦ by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 (𝓕 φS) ξ
  have hdom_lim : Integrable (fun ξ : ℝ ↦ (Real.pi⁻¹ * (2 * C_sin) * C₀) * ‖𝓕 ψS ξ‖) volume :=
    (𝓕 ψS).integrable.norm.const_mul _
  have htend_rhs : Tendsto F atTop
      (𝓝 (∫ ξ : ℝ, TauCeti.rieszSymbol (1 : ℝ) ξ * 𝓕 φS ξ * starRingEnd ℂ (𝓕 ψS ξ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ (Real.pi⁻¹ * (2 * C_sin) * C₀) * ‖𝓕 ψS ξ‖)
      (fun N ↦ ?_) hdom_lim (fun N ↦ .of_forall fun ξ ↦ ?_) ?_
    · let g : ℝ × ℝ → ℝ := fun p ↦ (2 * Real.pi * p.1) * Real.sinc (2 * Real.pi * p.1 * p.2)
      have hg_cont : Continuous g :=
        (continuous_const.mul continuous_fst).mul (Real.continuous_sinc.comp (by fun_prop))
      have hsm_int : StronglyMeasurable
          (fun ξ : ℝ ↦ ∫ t in (0 : ℝ)..(N : ℝ), Real.sin (2 * Real.pi * ξ * t) / t) := by
        have heq : (fun ξ : ℝ ↦ ∫ t in (0 : ℝ)..(N : ℝ), Real.sin (2 * Real.pi * ξ * t) / t) =
            fun ξ : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g (ξ, t) := by
          ext ξ; rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          dsimp [g]
          by_cases hξ0 : ξ = 0
          · simp [hξ0]
          · have hne : 2 * Real.pi * ξ * t ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ0) ht.1.ne'
            rw [Real.sinc_of_ne_zero hne, mul_div_assoc',
              mul_div_mul_left _ _ (left_ne_zero_of_mul hne)]
        rw [heq]; exact hg_cont.stronglyMeasurable.integral_prod_right'
      exact (((stronglyMeasurable_const.mul (stronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable hsm_int))).mul
        (𝓕 φS).continuous.stronglyMeasurable).mul
        (Complex.continuous_conj.comp (𝓕 ψS).continuous).stronglyMeasurable).aestronglyMeasurable
    · have hnorm2I : ‖(-2 : ℂ) * Complex.I‖ = 2 := by
        rw [norm_mul, show (-2 : ℂ) = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat,
          Complex.norm_I, mul_one]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm2I, norm_inv,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, RCLike.norm_conj]
      calc Real.pi⁻¹ * (2 * |∫ t in (0 : ℝ)..(N : ℝ), Real.sin (2 * Real.pi * ξ * t) / t|) *
            ‖𝓕 φS ξ‖ * ‖𝓕 ψS ξ‖
          ≤ Real.pi⁻¹ * (2 * C_sin) * C₀ * ‖𝓕 ψS ξ‖ := by
              gcongr
              · exact hC_sin (2 * Real.pi * ξ) N (Nat.cast_nonneg N)
              · exact hC₀ ξ
        _ = (Real.pi⁻¹ * (2 * C_sin) * C₀) * ‖𝓕 ψS ξ‖ := by ring
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ (hξ : ξ ≠ 0)
      have hlim_sin := (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_intervalIntegral_sin_two_pi_mul_div ξ hξ)
      have hlim_prod := (((tendsto_const_nhds (x := (Real.pi⁻¹ : ℂ))).mul
        ((tendsto_const_nhds (x := (-2 : ℂ) * Complex.I)).mul hlim_sin)).mul
        (tendsto_const_nhds (x := 𝓕 φS ξ))).mul
        (tendsto_const_nhds (x := starRingEnd ℂ (𝓕 ψS ξ)))
      have hlim_eq :
          (Real.pi⁻¹ : ℂ) * ((-2 : ℂ) * Complex.I *
            ((if 0 < ξ then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ)) =
          TauCeti.rieszSymbol (1 : ℝ) ξ := by
        rw [TauCeti.rieszSymbol_apply]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        by_cases hpos : 0 < ξ
        · rw [ite_eq_left hpos, Complex.ofReal_div, Complex.ofReal_ofNat,
            RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, abs_of_pos hpos,
            div_self hpos.ne', Complex.ofReal_one]; field_simp [hpi]
        · have hneg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hξ
          rw [ite_eq_right hpos, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
            RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, abs_of_neg hneg,
            Complex.ofReal_div, Complex.ofReal_neg]
          field_simp [hpi, hneg.ne]
      simpa only [Function.comp_apply, hlim_eq] using hlim_prod
  have htend_lhs :
      Tendsto F atTop (𝓝 (∫ x : ℝ, (hilbertSmoothApply φ x : ℂ) * (ψ x : ℂ))) :=
    Tendsto.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ hfreq_trunc N hN⟩)
      (tendsto_const_nhds (x := ∫ x : ℝ, (hilbertSmoothApply φ x : ℂ) * (ψ x : ℂ)))
  rw [hlhs]
  exact tendsto_nhds_unique htend_rhs htend_lhs

end Papers.arxiv_2308_10887

end
