module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Taariq Mowzer, "Convergence in
   distribution of the Bernstein-Durrmeyer kernel and pointwise convergence of a generalised
   operator for functions of bounded variation", arXiv:2303.11061,
   https://arxiv.org/abs/2303.11061, DOI: https://doi.org/10.1016/j.jat.2024.106086. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_11061.Operators
public import Papers.arxiv_2303_11061.BetaNormalApprox
public import Papers.arxiv_2303_11061.CompactAndBoundedConvergence

import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Normality of the Bernstein-Durrmeyer Kernel

Probabilistic mixture representation of `Polynomial.bernsteinDurrmeyerKernel n x` and asymptotic
normality of the standardized Bernstein–Durrmeyer kernel toward `N(0, 2x(1 - x))` for `x ∈ (0, 1)`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11061.bernsteinDurrmeyerMixture` (`_def`, `_apply`, `_eq_of_eq`,
  `measurable_`, `aemeasurable_`), `Papers.arxiv_2303_11061.kernelMeasure` (`_def`,
  `isProbabilityMeasure_kernelMeasure`, `nullSingletonClass_kernelMeasure`).
* `Papers.arxiv_2303_11061.hasLaw_bernsteinDurrmeyerMixture`,
  `Papers.arxiv_2303_11061.probReal_bernsteinDurrmeyerMixture_le`,
  `Papers.arxiv_2303_11061.probReal_bernsteinDurrmeyerMixture_le_of_mem_Icc`,
  `Papers.arxiv_2303_11061.exists_bernsteinDurrmeyerMixture`.
* `Papers.arxiv_2303_11061.mixture_tendstoInDistribution_normal`,
  `Papers.arxiv_2303_11061.kernel_rv_tendstoInDistribution_normal`.
* `Papers.arxiv_2303_11061.rescaledKernelDensity` (`_def`, `_apply`),
  `Papers.arxiv_2303_11061.rescaledKernelMeasure` (`_def`, `_eq_map`),
  `Papers.arxiv_2303_11061.isProbabilityMeasure_rescaledKernelMeasure`,
  `Papers.arxiv_2303_11061.rescaledKernelMeasure_real_Iic_tendsto`,
  `Papers.arxiv_2303_11061.kernel_normal_convergence_iff`,
  `Papers.arxiv_2303_11061.rescaledKernelMeasure_tendsto_gaussianReal`,
  `Papers.arxiv_2303_11061.rescaledKernelMeasure_half_tendsto_gaussianReal`.

## Source correspondence

Corresponds to `Manuscript.tex`:
* Section 1, `\label{thrm:normal_convergence_kernel}` and lines 65–68;
* Section 3, Equation (8) and `\label{thrm:X_goes_normal}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11061

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Binomial–beta mixture and kernel probability measure -/

/-- Binomial–beta mixture random variable `∑ k = 0^n 1_{C = k} B_k`. -/
noncomputable def bernsteinDurrmeyerMixture {Ω : Type*} (n : ℕ) (C : Ω → ℕ) (B : ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ({ω | C ω = k} : Set Ω).indicator (B k) ω

/-- Function-level unfolding of `bernsteinDurrmeyerMixture`. -/
theorem bernsteinDurrmeyerMixture_def {Ω : Type*} (n : ℕ) (C : Ω → ℕ) (B : ℕ → Ω → ℝ) :
    bernsteinDurrmeyerMixture n C B = fun ω ↦
      ∑ k ∈ Finset.range (n + 1), ({ω | C ω = k} : Set Ω).indicator (B k) ω := by rfl

/-- Pointwise evaluation of `bernsteinDurrmeyerMixture`. -/
@[simp, grind =]
theorem bernsteinDurrmeyerMixture_apply {Ω : Type*} (n : ℕ) (C : Ω → ℕ) (B : ℕ → Ω → ℝ)
    (ω : Ω) : bernsteinDurrmeyerMixture n C B ω =
      ∑ k ∈ Finset.range (n + 1), ({ω | C ω = k} : Set Ω).indicator (B k) ω := by rfl

/-- When `C ω = k` with `k ≤ n`, `bernsteinDurrmeyerMixture n C B ω` evaluates to `B k ω`. -/
theorem bernsteinDurrmeyerMixture_eq_of_eq {Ω : Type*} {n k : ℕ} {C : Ω → ℕ} {B : ℕ → Ω → ℝ}
    {ω : Ω} (hk : k ≤ n) (hC : C ω = k) : bernsteinDurrmeyerMixture n C B ω = B k ω := by
  rw [bernsteinDurrmeyerMixture_apply,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · exact Set.indicator_of_mem hC _
  · exact fun j _ hjk ↦ Set.indicator_of_notMem (fun (hCj : C ω = j) ↦ hjk (hCj.symm.trans hC)) _

/-- `bernsteinDurrmeyerMixture n C B` is measurable whenever `C` and `B k` (`k ≤ n`) are. -/
theorem measurable_bernsteinDurrmeyerMixture {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {C : Ω → ℕ} {B : ℕ → Ω → ℝ} (hC : Measurable C) (hB : ∀ k ≤ n, Measurable (B k)) :
    Measurable (bernsteinDurrmeyerMixture n C B) := by
  rw [bernsteinDurrmeyerMixture_def]
  exact Finset.measurable_sum _ fun k hk ↦
    (hB k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).indicator (hC (measurableSet_singleton k))

/-- `bernsteinDurrmeyerMixture n C B` is `AEMeasurable` whenever `C` and `B k` (`k ≤ n`) are. -/
theorem aemeasurable_bernsteinDurrmeyerMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {C : Ω → ℕ} {B : ℕ → Ω → ℝ} (hC : AEMeasurable C P)
    (hB : ∀ k ≤ n, AEMeasurable (B k) P) : AEMeasurable (bernsteinDurrmeyerMixture n C B) P := by
  let B' : ℕ → Ω → ℝ := fun k ↦ if hk : k ≤ n then (hB k hk).mk (B k) else 0
  have hae_B : ∀ᵐ ω ∂P, ∀ k ∈ (Finset.range (n + 1) : Set ℕ), B k ω = B' k ω := by
    rw [ae_ball_iff (Finset.range (n + 1)).countable_toSet]; intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hB k hk_le).ae_eq_mk.mono fun ω hω ↦ by simpa only [B', dite_eq_left hk_le] using hω
  refine ⟨bernsteinDurrmeyerMixture n (hC.mk C) B', measurable_bernsteinDurrmeyerMixture
    hC.measurable_mk fun k hk ↦ ?_, ?_⟩
  · simp only [B', dite_eq_left hk]; exact (hB k hk).measurable_mk
  · filter_upwards [hC.ae_eq_mk, hae_B] with ω hωC hωB
    simp only [bernsteinDurrmeyerMixture_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hCk : C ω = k
    · rw [Set.indicator_of_mem hCk, Set.indicator_of_mem (hωC.symm.trans hCk), hωB k hk]
    · rw [Set.indicator_of_notMem hCk, Set.indicator_of_notMem (fun h ↦ hCk (hωC.trans h))]

/-- Probability measure on `ℝ` with density `Polynomial.bernsteinDurrmeyerKernel n x`
restricted to `[0, 1]` against Lebesgue measure. -/
noncomputable def kernelMeasure (n : ℕ) (x : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
    (fun t ↦ ENNReal.ofReal (Polynomial.bernsteinDurrmeyerKernel n x t))

/-- Unfolding lemma for `kernelMeasure`. -/
theorem kernelMeasure_def (n : ℕ) (x : ℝ) : kernelMeasure n x =
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal (Polynomial.bernsteinDurrmeyerKernel n x t)) := by
  rfl

/-- For `x ∈ [0, 1]`, `kernelMeasure n x` is a probability measure. -/
theorem isProbabilityMeasure_kernelMeasure {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (kernelMeasure n x) := by
  refine ⟨?_⟩
  rw [kernelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Polynomial.continuous_bernsteinDurrmeyerKernel_right n x).integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht ↦ Polynomial.bernsteinDurrmeyerKernel_nonneg n hx ht)),
    Polynomial.integral_bernsteinDurrmeyerKernel_right, ENNReal.ofReal_one]

/-- The measure `kernelMeasure n x` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_kernelMeasure (n : ℕ) (x : ℝ) :
    NullSingletonClass (kernelMeasure n x) := by rw [kernelMeasure_def]; infer_instance

private lemma betaPDFReal_nat_ae_eq_succ_mul_eval_bernsteinPolynomial {n k : ℕ} (hk : k ≤ n) :
    betaPDFReal ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ ((n : ℝ) + 1) * (bernsteinPolynomial ℝ n k).eval t := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with t ht0 ht1 htIcc
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne htIcc.1 (Ne.symm ht0), lt_of_le_of_ne htIcc.2 ht1⟩
  have h := bernsteinBasis_eq_inv_succ_mul_betaPDFReal (n := n) (k := (k : ℝ))
    (by linarith : (-1 : ℝ) < k) (by exact_mod_cast Nat.lt_succ_of_le hk) ht
  rw [bernsteinBasis_natCast_eq_eval_bernsteinPolynomial hk htIcc, ← Nat.cast_sub hk] at h
  exact h.symm

private lemma kernelMeasure_apply_eq_sum {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {s : Set ℝ} (hs : MeasurableSet s) :
    kernelMeasure n x s =
      ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal ((bernsteinPolynomial ℝ n k).eval x) *
        betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1) s := by
  rw [kernelMeasure_def, withDensity_apply _ hs]
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ENNReal.ofReal (Polynomial.bernsteinDurrmeyerKernel n x t) =
        ∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal ((bernsteinPolynomial ℝ n k).eval x *
            (((n : ℝ) + 1) * (bernsteinPolynomial ℝ n k).eval t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg
        (Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2)
        (mul_nonneg (by positivity) (Polynomial.bernsteinPolynomial_eval_nonneg ht.1 ht.2)),
      Polynomial.bernsteinDurrmeyerKernel_apply, Finset.mul_sum]
    exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [setLIntegral_congr_fun_ae hs (h1.mono fun t ht _ ↦ ht),
    lintegral_finsetSum (Finset.range (n + 1)) (f := fun k t ↦
      ENNReal.ofReal ((bernsteinPolynomial ℝ n k).eval x *
        (((n : ℝ) + 1) * (bernsteinPolynomial ℝ n k).eval t))) fun k _ ↦
      ((continuous_const.mul (continuous_const.mul
        (bernsteinPolynomial ℝ n k).continuous)).measurable).ennreal_ofReal]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbeta : betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1) s =
      ∫⁻ t in s, ENNReal.ofReal (((n : ℝ) + 1) * (bernsteinPolynomial ℝ n k).eval t)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [setLIntegral_congr_fun_ae hs
      ((betaPDFReal_nat_ae_eq_succ_mul_eval_bernsteinPolynomial hk_le).mono fun t ht _ ↦
        congrArg ENNReal.ofReal ht.symm)]
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs,
      Measure.restrict_restrict hs, ← lintegral_indicator hs,
      ← lintegral_indicator (hs.inter measurableSet_Icc)]
    congr 1; ext t; by_cases hts : t ∈ s
    · by_cases htI : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hts,
          Set.indicator_of_mem (⟨hts, htI⟩ : t ∈ s ∩ Set.Icc (0 : ℝ) 1)]
      · have ht_ioo : ¬ (0 < t ∧ t < 1) := fun h ↦ htI ⟨h.1.le, h.2.le⟩
        rw [Set.indicator_of_mem hts,
          Set.indicator_of_notMem (fun (h : t ∈ s ∩ Set.Icc (0 : ℝ) 1) ↦ htI h.2), betaPDFReal,
          ite_eq_right_iff.mpr fun h ↦ absurd h ht_ioo, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hts,
        Set.indicator_of_notMem (fun (h : t ∈ s ∩ Set.Icc (0 : ℝ) 1) ↦ hts h.1)]
  rw [hbeta, ← lintegral_const_mul (ENNReal.ofReal ((bernsteinPolynomial ℝ n k).eval x))
    (f := fun t ↦ ENNReal.ofReal (((n : ℝ) + 1) * (bernsteinPolynomial ℝ n k).eval t))
    ((continuous_const.mul (bernsteinPolynomial ℝ n k).continuous).measurable).ennreal_ofReal]
  exact setLIntegral_congr_fun hs fun t _ ↦
    ENNReal.ofReal_mul (Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2)

/-- If `C ~ Bin(n, x)` and `B k ~ Beta(k + 1, n - k + 1)` are independent of `C` for `k ≤ n`,
then `bernsteinDurrmeyerMixture n C B` has law `kernelMeasure n x`. -/
theorem hasLaw_bernsteinDurrmeyerMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {C : Ω → ℕ} {B : ℕ → Ω → ℝ}
    (hC : HasLaw C (binomial n ⟨x, hx.1, hx.2⟩) P)
    (hB : ∀ k ≤ n, HasLaw (B k) (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) P)
    (hind : ∀ k ≤ n, IndepFun C (B k) P) :
    HasLaw (bernsteinDurrmeyerMixture n C B) (kernelMeasure n x) P := by
  have hm := aemeasurable_bernsteinDurrmeyerMixture hC.aemeasurable
    fun k hk ↦ (hB k hk).aemeasurable
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply_of_aemeasurable hm hs, kernelMeasure_apply_eq_sum hx hs]
  have hpre : bernsteinDurrmeyerMixture n C B ⁻¹' s =ᵐ[P]
      (⋃ k ∈ Finset.range (n + 1), (C ⁻¹' {k} ∩ B k ⁻¹' s) : Set Ω) := by
    filter_upwards [ae_le_of_hasLaw_binomial hC] with ω hω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨C ω, hω, rfl, by rw [bernsteinDurrmeyerMixture_eq_of_eq hω rfl] at h; exact h⟩,
      fun ⟨k, hk, hCk, hBk⟩ ↦ by rw [bernsteinDurrmeyerMixture_eq_of_eq hk hCk]; exact hBk⟩
  rw [measure_congr hpre, measure_biUnion_finset₀]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [(hind k hk_le).measure_inter_preimage_eq_mul {k} s (measurableSet_singleton k) hs,
      ← Measure.map_apply_of_aemeasurable hC.aemeasurable (measurableSet_singleton k), hC.map_eq,
      ← Measure.map_apply_of_aemeasurable (hB k hk_le).aemeasurable hs, (hB k hk_le).map_eq,
      binomial_singleton]
    simp [bernsteinPolynomial]
  · exact fun i _ j _ hij ↦ (Disjoint.inter_right _ (Disjoint.inter_left _ (Set.disjoint_left.mpr
      fun ω (hi : C ω = i) (hj : C ω = j) ↦ hij (hi.symm.trans hj)))).aedisjoint
  · exact fun k hk ↦ (hC.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton k)).inter
      ((hB k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).aemeasurable.nullMeasurableSet_preimage
        hs)

/-- Sublevel probability formula for `bernsteinDurrmeyerMixture`:
`P(X_n ≤ z) = ∫ t in 0..z, (Set.Icc 0 1).indicator (K_n(x, ·)) t`. -/
theorem probReal_bernsteinDurrmeyerMixture_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {C : Ω → ℕ} {B : ℕ → Ω → ℝ}
    (hC : HasLaw C (binomial n ⟨x, hx.1, hx.2⟩) P)
    (hB : ∀ k ≤ n, HasLaw (B k) (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) P)
    (hind : ∀ k ≤ n, IndepFun C (B k) P) (z : ℝ) :
    P.real {ω | bernsteinDurrmeyerMixture n C B ω ≤ z} =
      ∫ t in (0 : ℝ)..z,
        (Set.Icc (0 : ℝ) 1).indicator (Polynomial.bernsteinDurrmeyerKernel n x) t := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (Polynomial.bernsteinDurrmeyerKernel n x)
  have hf_int : Integrable f volume :=
    ((Polynomial.continuous_bernsteinDurrmeyerKernel_right n x).integrableOn_Icc
      ).integrable_indicator measurableSet_Icc
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t :=
    Set.indicator_nonneg fun t ht ↦ Polynomial.bernsteinDurrmeyerKernel_nonneg n hx ht
  have hlaw := hasLaw_bernsteinDurrmeyerMixture hx hC hB hind
  rw [hlaw.measureReal_eq (p := (· ≤ z)) measurableSet_Iic, Set.Iic_def, kernelMeasure_def,
    measureReal_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,
    ← lintegral_indicator (measurableSet_Iic.inter measurableSet_Icc)]
  have hind_eq : (Set.Iic z ∩ Set.Icc (0 : ℝ) 1).indicator
        (fun t ↦ ENNReal.ofReal (Polynomial.bernsteinDurrmeyerKernel n x t)) =
      (Set.Iic z).indicator (fun t ↦ ENNReal.ofReal (f t)) := by
    ext t; by_cases htz : t ∈ Set.Iic z
    · by_cases htI : t ∈ Set.Icc (0 : ℝ) 1
      · simp [f, htz, htI]
      · simp [f, htz, htI]
    · simp [htz]
  rw [hind_eq, lintegral_indicator measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ hf_nonneg t)]
  rcases le_or_gt 0 z with hz | hz
  · rw [intervalIntegral.integral_of_le hz, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_; filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · have htI : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ ht.not_ge h.1
      simp only [f, Set.indicator_apply, htI, ↓reduceIte, ite_self]
    · simp only [f, Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc, ht, true_and]
  · rw [intervalIntegral.integral_of_ge hz.le, setIntegral_eq_zero_of_forall_eq_zero
        (fun (t : ℝ) (ht : t ∈ Set.Iic z) ↦
          Set.indicator_of_notMem (fun (h : t ∈ Set.Icc (0 : ℝ) 1) ↦ (lt_of_le_of_lt ht hz).not_ge
            h.1) _),
      ← integral_indicator measurableSet_Ioc, integral_eq_zero_of_ae _, neg_zero]
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0
    by_cases ht : t ∈ Set.Ioc z 0
    · have htI : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ (lt_of_le_of_ne ht.2 ht0).not_ge h.1
      rw [Set.indicator_of_mem ht, Set.indicator_of_notMem htI]; rfl
    · rw [Set.indicator_of_notMem ht]; rfl

/-- Sublevel probability formula for `bernsteinDurrmeyerMixture` when `z ∈ [0, 1]`:
`P(X_n ≤ z) = ∫ t in 0..z, K_n(x, t)`. -/
theorem probReal_bernsteinDurrmeyerMixture_le_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {C : Ω → ℕ}
    {B : ℕ → Ω → ℝ} (hC : HasLaw C (binomial n ⟨x, hx.1, hx.2⟩) P)
    (hB : ∀ k ≤ n, HasLaw (B k) (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) P)
    (hind : ∀ k ≤ n, IndepFun C (B k) P) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | bernsteinDurrmeyerMixture n C B ω ≤ z} =
      ∫ t in (0 : ℝ)..z, Polynomial.bernsteinDurrmeyerKernel n x t := by
  rw [probReal_bernsteinDurrmeyerMixture_le hx hC hB hind z]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hz.1] at ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hz.2⟩
  exact Set.indicator_of_mem ht' _

/-- Explicit product-space realization of the binomial–beta mixture for every `n` and
`x ∈ [0, 1]`. -/
theorem exists_bernsteinDurrmeyerMixture (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : Ω → ℕ) (B : ℕ → Ω → ℝ), HasLaw C (binomial n ⟨x, hx.1, hx.2⟩) P ∧
      (∀ k ≤ n, HasLaw (B k) (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) P) ∧
      (∀ k ≤ n, IndepFun C (B k) P) ∧
      HasLaw (bernsteinDurrmeyerMixture n C B) (kernelMeasure n x) P := by
  let μB : ℕ → Measure ℝ := fun k ↦ betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)
  let _ : ∀ k, IsProbabilityMeasure (μB k) :=
    fun k ↦ isProbabilityMeasureBeta (by positivity) (by positivity)
  let P : Measure (ℕ × (ℕ → ℝ)) := (binomial n ⟨x, hx.1, hx.2⟩).prod (Measure.infinitePi μB)
  let _ : IsProbabilityMeasure P := inferInstance
  have hC : HasLaw (Prod.fst : ℕ × (ℕ → ℝ) → ℕ) (binomial n ⟨x, hx.1, hx.2⟩) P :=
    measurePreserving_fst.hasLaw
  have hB : ∀ k ≤ n, HasLaw (fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 k) (μB k) P := fun k _ ↦
    (measurePreserving_eval_infinitePi μB k).comp measurePreserving_snd |>.hasLaw
  have hind : ∀ k ≤ n, IndepFun (Prod.fst : ℕ × (ℕ → ℝ) → ℕ) (fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 k) P :=
    fun k _ ↦ indepFun_prod (X := id) (Y := fun f : ℕ → ℝ ↦ f k) measurable_id
      (measurable_pi_apply k)
  exact ⟨ℕ × (ℕ → ℝ), inferInstance, P, inferInstance, Prod.fst, fun k ω ↦ ω.2 k, hC, hB, hind,
    hasLaw_bernsteinDurrmeyerMixture hx hC hB hind⟩

/-! ### Asymptotic normality of the mixture and the Bernstein-Durrmeyer kernel -/

private noncomputable def mixtureTestFn (n : ℕ) (x z α : ℝ) : ℝ :=
  if x * n + α * √(n : ℝ) ∈ Set.Icc (0 : ℝ) n then
    (betaMeasure (x * n + α * √(n : ℝ) + 1)
      ((n : ℝ) - (x * n + α * √(n : ℝ)) + 1)).real {t | √(n : ℝ) * (t - x) ≤ z}
  else 0

private lemma abs_mixtureTestFn_le_one (n : ℕ) (x z α : ℝ) : |mixtureTestFn n x z α| ≤ 1 := by
  rw [mixtureTestFn]; split_ifs with hmem
  · let _ : IsProbabilityMeasure
        (betaMeasure (x * n + α * √(n : ℝ) + 1) ((n : ℝ) - (x * n + α * √(n : ℝ)) + 1)) :=
      isProbabilityMeasureBeta (by linarith [hmem.1]) (by linarith [hmem.2])
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  · norm_num

private lemma measurable_mixtureTestFn (n : ℕ) (x z : ℝ) : Measurable (mixtureTestFn n x z) := by
  classical
  let kReal : ℝ → ℝ := fun α ↦ x * n + α * √(n : ℝ)
  let K : Set ℝ := kReal ⁻¹' Set.Icc (0 : ℝ) n
  let S : Set ℝ := {t : ℝ | √(n : ℝ) * (t - x) ≤ z}
  let D : Set (ℝ × ℝ) := K ×ˢ Set.Ioo (0 : ℝ) 1
  have hk_cont : Continuous kReal := continuous_const.add (continuous_id.mul continuous_const)
  have hS : MeasurableSet S := (isClosed_Iic.preimage
    (continuous_const.mul (continuous_id.sub continuous_const))).measurableSet
  have hD : MeasurableSet D :=
    (measurableSet_Icc.preimage hk_cont.measurable).prod measurableSet_Ioo
  let F : ℝ × ℝ → ℝ := fun p ↦ (Real.Gamma ((n : ℝ) + 2) /
      (Real.Gamma (kReal p.1 + 1) * Real.Gamma ((n : ℝ) - kReal p.1 + 1))) *
    p.2 ^ (kReal p.1) * (1 - p.2) ^ ((n : ℝ) - kReal p.1)
  have hk1 : ContinuousOn (fun p : ℝ × ℝ ↦ kReal p.1 + 1) D :=
    ((hk_cont.comp continuous_fst).add continuous_const).continuousOn
  have hk2 : ContinuousOn (fun p : ℝ × ℝ ↦ (n : ℝ) - kReal p.1 + 1) D :=
    ((continuous_const.sub (hk_cont.comp continuous_fst)).add continuous_const).continuousOn
  have hG1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma (kReal p.1 + 1)) D :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.comp hk1 fun p hp ↦
      Set.mem_Ioi.mpr (by linarith [hp.1.1])
  have hG2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma ((n : ℝ) - kReal p.1 + 1)) D :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.comp hk2 fun p hp ↦
      Set.mem_Ioi.mpr (by linarith [hp.1.2])
  have hpow1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ (kReal p.1)) D :=
    continuous_snd.continuousOn.rpow (hk_cont.comp continuous_fst).continuousOn
      fun p hp ↦ Or.inl hp.2.1.ne'
  have hpow2 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.2) ^ ((n : ℝ) - kReal p.1)) D :=
    (continuous_const.sub continuous_snd).continuousOn.rpow
      (continuous_const.sub (hk_cont.comp continuous_fst)).continuousOn
      fun p hp ↦ Or.inl (sub_pos.mpr hp.2.2).ne'
  have hF_cont : ContinuousOn F D :=
    ((continuousOn_const.div (hG1.mul hG2) fun p hp ↦ mul_ne_zero
      (Real.Gamma_pos_of_pos (by linarith [hp.1.1])).ne'
      (Real.Gamma_pos_of_pos (by linarith [hp.1.2])).ne').mul hpow1).mul hpow2
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (D.piecewise F 0 p)
  have h_eq : mixtureTestFn n x z = fun α ↦ (∫⁻ t in S, G (α, t)).toReal := by
    ext α; rw [mixtureTestFn]
    by_cases hα : α ∈ K
    · have hα' : x * n + α * √(n : ℝ) ∈ Set.Icc (0 : ℝ) n := hα
      rw [ite_eq_left hα', TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
        measureReal_def, withDensity_apply _ hS]
      congr 1; refine setLIntegral_congr_fun hS fun t _ ↦ ?_; simp only [G]
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.piecewise_eq_of_mem _ _ _ (⟨hα, ht⟩ : (α, t) ∈ D)]
        congr 1; rw [betaPDFReal, ite_eq_left ⟨ht.1, ht.2⟩, ProbabilityTheory.beta, one_div_div]
        have hsum : (kReal α + 1) + ((n : ℝ) - kReal α + 1) = (n : ℝ) + 2 := by ring
        rw [hsum, add_sub_cancel_right, add_sub_cancel_right]
      · rw [Set.piecewise_eq_of_notMem _ _ _ (fun h ↦ ht (Set.mem_prod.mp h).2), Pi.zero_apply,
          betaPDFReal, ite_eq_right (fun h : 0 < t ∧ t < 1 ↦ ht h)]
    · have hα' : x * n + α * √(n : ℝ) ∉ Set.Icc (0 : ℝ) n := hα
      rw [ite_eq_right hα']
      have hG0 : ∀ t, G (α, t) = 0 := fun t ↦ by
        dsimp [G]; rw [Set.piecewise_eq_of_notMem _ _ _ (fun h ↦ hα (Set.mem_prod.mp h).1),
          Pi.zero_apply, ENNReal.ofReal_zero]
      simp_rw [hG0, lintegral_zero, ENNReal.toReal_zero]
  rw [h_eq]
  exact (Measurable.lintegral_prod_right' (ν := volume.restrict S)
    (ContinuousOn.measurable_piecewise hF_cont continuous_zero.continuousOn hD).ennreal_ofReal
    ).ennreal_toReal

private lemma mixtureTestFn_tendsto_of_seq {x z a₀ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 a₀)) :
    Tendsto (fun n : ℕ ↦ mixtureTestFn n x z (α n)) atTop
      (𝓝 (cdf (gaussianReal 0 ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) (z - a₀))) := by
  let v₁ : ℝ≥0 := ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  let k : ℕ → ℝ := fun n ↦ x * n + α n * √(n : ℝ)
  let μ : ℕ → Measure ℝ := fun n ↦
    if k n ∈ Set.Icc (0 : ℝ) n then betaMeasure (k n + 1) ((n : ℝ) - k n + 1) else Measure.dirac 0
  let _ : ∀ n : ℕ, IsProbabilityMeasure (μ n) := fun n ↦ by
    dsimp [μ]; split_ifs with h
    · exact isProbabilityMeasureBeta (by linarith [h.1]) (by linarith [h.2])
    · infer_instance
  have hk_lim : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (k n / n - x)) atTop (𝓝 a₀) := by
    refine hα.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [k]; field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne']
    calc α n * n = α n * (√(n : ℝ) * √(n : ℝ)) := by rw [Real.mul_self_sqrt hn0.le]
      _ = √(n : ℝ) * (x * n + α n * √(n : ℝ) - x * n) := by ring
  have hk_div : Tendsto (fun n : ℕ ↦ k n / n) atTop (𝓝 x) := by
    have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hdiff : Tendsto (fun n : ℕ ↦ k n / n - x) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ (by simpa only [zero_mul] using hinv.mul hk_lim)
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [(Real.sqrt_pos.mpr (by exact_mod_cast hn : (0 : ℝ) < n)).ne']
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const x
  have hev_mem : ∀ᶠ n : ℕ in atTop, k n ∈ Set.Icc (0 : ℝ) n := by
    filter_upwards [hk_div.eventually (isOpen_Ioo.mem_nhds hx), eventually_ge_atTop 1] with n hkn hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨((div_pos_iff_of_pos_right hn0).mp hkn.1).le, ((div_lt_one hn0).mp hkn.2).le⟩
  have hB : ∀ᶠ n : ℕ in atTop,
      HasLaw (id : ℝ → ℝ) (betaMeasure (k n + 1) ((n : ℝ) - k n + 1)) (μ n) :=
    hev_mem.mono fun n hn ↦ ⟨aemeasurable_id, by dsimp [μ]; rw [ite_eq_left hn, Measure.map_id]⟩
  have hconv := beta_nat_eventually_tendstoInDistribution_normal hx hk_lim
    (B := fun _ ↦ id) (fun _ ↦ aemeasurable_id) hB (HasLaw.id (μ := gaussianReal a₀ v₁))
  have hv₁ : v₁ ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  have _ : NullSingletonClass ((gaussianReal a₀ v₁).map id) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal hv₁
  have hcdf_lim := hconv.tendsto_cdf z
  have hlim_eq : (1 + TauCeti.Real.erf ((z - a₀) / √(2 * ↑v₁))) / 2 =
      cdf (gaussianReal 0 v₁) (z - a₀) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq 0 hv₁ (z - a₀), sub_zero]
  rw [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_eq a₀ hv₁ z, hlim_eq] at hcdf_lim
  refine hcdf_lim.congr' ?_
  filter_upwards [hev_mem] with n hn
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, mixtureTestFn,
    ite_eq_left hn]
  dsimp [μ]; rw [ite_eq_left hn]; rfl

/-- Asymptotic normality of the standardized binomial–beta mixture: `√n * (X_n - x)` converges
in distribution to `N(0, 2x(1 - x))`. -/
theorem mixture_tendstoInDistribution_normal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {C : (n : ℕ) → Ω n → ℕ}
    (hC : ∀ n, HasLaw (C n) (binomial n ⟨x, hx.1.le, hx.2.le⟩) (P n))
    {B : (n : ℕ) → ℕ → Ω n → ℝ}
    (hB : ∀ n k, k ≤ n → HasLaw (B n k) (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) (P n))
    (hind : ∀ n k, k ≤ n → IndepFun (C n) (B n k) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (bernsteinDurrmeyerMixture n (C n) (B n) ω - x))
      atTop Z P P' := by
  let v₁ : ℝ≥0 := ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  let v₂ : ℝ≥0 := ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  have hv₁ : v₁ ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos (mul_pos two_pos hx.1) (sub_pos.mpr hx.2)).ne'
  have _ : NullSingletonClass (P'.map Z) := by
    rw [hZ.map_eq]; exact nullSingletonClass_gaussianReal hv₂
  let Y : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ √(n : ℝ) * (bernsteinDurrmeyerMixture n (C n) (B n) ω - x)
  have hYm : ∀ n : ℕ, AEMeasurable (Y n) (P n) := fun n ↦
    (continuous_const.mul (continuous_id.sub continuous_const)).measurable.comp_aemeasurable
      (aemeasurable_bernsteinDurrmeyerMixture (hC n).aemeasurable
        fun k hk ↦ (hB n k hk).aemeasurable)
  refine TendstoInDistribution.of_tendsto_cdf hYm hZ.aemeasurable fun z ↦ ?_
  rw [hZ.map_eq]
  let h : ℝ → ℝ := fun α ↦ cdf (gaussianReal 0 v₁) (z - α)
  have _ : NullSingletonClass (gaussianReal 0 v₁) := nullSingletonClass_gaussianReal hv₁
  have hh_cont : Continuous h := (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 v₁)).comp
    (continuous_const.sub continuous_id)
  have hint_lim := tendsto_integral_comp_of_tendstoInDistribution
    (binomial_tendstoInDistribution_normal hx hC (HasLaw.id (μ := gaussianReal 0 v₁)))
    (fun n ↦ measurable_mixtureTestFn n x z) ⟨1, fun n α ↦ abs_mixtureTestFn_le_one n x z α⟩
    (fun a b _ ↦ ((tendstoUniformlyOn_and_continuousOn_iff_seq isCompact_Icc h
      (mixtureTestFn · x z)).mpr fun α a₀ _ hα ↦ mixtureTestFn_tendsto_of_seq hx hα).1)
    hh_cont.measurable (by rw [show {α : ℝ | ¬ ContinuousAt h α} = ∅ from
        Set.eq_empty_of_forall_notMem fun α hn ↦ hn hh_cont.continuousAt]; exact isClosed_empty)
    (by rw [show {ω : ℝ | ContinuousAt h (id ω)} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun _ ↦ hh_cont.continuousAt, measure_univ])
  have hint_id : ∫ α, h α ∂(gaussianReal 0 v₁) = cdf (gaussianReal 0 v₂) z := by
    have hv_add : v₁ + v₁ = v₂ :=
      NNReal.eq (show x * (1 - x) + x * (1 - x) = 2 * x * (1 - x) by ring)
    rw [show h = fun α ↦ cdf (gaussianReal 0 v₁) (z - α) from rfl, ← Measure.cdf_conv
      (gaussianReal 0 v₁) (gaussianReal 0 v₁) z, gaussianReal_conv_gaussianReal, zero_add, hv_add]
  simp only [id_eq] at hint_lim; rw [hint_id] at hint_lim
  refine hint_lim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hmix_law := hasLaw_bernsteinDurrmeyerMixture (Set.Ioo_subset_Icc_self hx) (hC n) (hB n)
    (hind n)
  let T : Set ℝ := {t : ℝ | √(n : ℝ) * (t - x) ≤ z}
  have hT : MeasurableSet T := (isClosed_Iic.preimage
    (continuous_const.mul (continuous_id.sub continuous_const))).measurableSet
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let g : ℕ → ℝ := fun k ↦ mixtureTestFn n x z (√(n : ℝ) * ((k : ℝ) / n - x))
  have hg_int : ∫ ω, mixtureTestFn n x z (√(n : ℝ) * ((C n ω : ℝ) / n - x)) ∂(P n) =
      ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x * g k := by
    change (P n)[g ∘ C n] = _
    rw [(hC n).integral_comp Measurable.of_discrete.aestronglyMeasurable, integral_binomial,
      ← n.range_succ_eq_Iic]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; simp [bernsteinPolynomial]
  have hg_val : ∀ k ∈ Finset.range (n + 1), g k =
      (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)).real T := fun k hk ↦ by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have harg : x * n + (√(n : ℝ) * ((k : ℝ) / n - x)) * √(n : ℝ) = k := by
      field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne']; rw [Real.sq_sqrt hn0.le]; ring
    dsimp [g]; rw [mixtureTestFn, harg, ite_eq_left ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk_le⟩,
      Nat.cast_sub hk_le]
  rw [hg_int, Finset.sum_congr rfl fun k hk ↦ by rw [hg_val k hk], cdf_eq_real,
    map_measureReal_apply_of_aemeasurable (hYm n) measurableSet_Iic,
    show Y n ⁻¹' Set.Iic z = (bernsteinDurrmeyerMixture n (C n) (B n)) ⁻¹' T from rfl,
    ← map_measureReal_apply_of_aemeasurable hmix_law.aemeasurable hT, hmix_law.map_eq,
    measureReal_def, kernelMeasure_apply_eq_sum (Set.Ioo_subset_Icc_self hx) hT,
    ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    let _ : IsProbabilityMeasure (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) :=
      isProbabilityMeasureBeta (by positivity) (by positivity)
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Polynomial.bernsteinPolynomial_eval_nonneg hx.1.le hx.2.le),
      ← measureReal_def]
  · intro k _; let _ : IsProbabilityMeasure (betaMeasure ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) :=
      isProbabilityMeasureBeta (by positivity) (by positivity)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-! ### Convergence of the rescaled Bernstein-Durrmeyer kernel -/

/-- Any sequence of random variables `X n ~ kernelMeasure n x` satisfies
`√n * (X n - x) → N(0, 2x(1 - x))` in distribution for fixed `x ∈ (0, 1)`. -/
theorem kernel_rv_tendstoInDistribution_normal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ}
    (hX : ∀ n, HasLaw (X n) (kernelMeasure n x) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (X n ω - x)) atTop Z P P' := by
  choose Ω₀ mΩ₀ P₀ hP₀ C₀ B₀ hCB₀ using
    fun n ↦ exists_bernsteinDurrmeyerMixture n (Set.Ioo_subset_Icc_self hx)
  have hmix := mixture_tendstoInDistribution_normal hx (fun n ↦ (hCB₀ n).1)
    (fun n k hk ↦ (hCB₀ n).2.1 k hk) (fun n k hk ↦ (hCB₀ n).2.2.1 k hk) hZ
  have hm : ∀ n : ℕ, AEMeasurable (fun ω ↦ √(n : ℝ) * (X n ω - x)) (P n) := fun n ↦
    (continuous_const.mul (continuous_id.sub continuous_const)).measurable.comp_aemeasurable
      (hX n).aemeasurable
  refine ⟨hm, hZ.aemeasurable, ?_⟩
  have hmap_eq : ∀ n : ℕ, (P n).map (fun ω ↦ √(n : ℝ) * (X n ω - x)) =
      (P₀ n).map (fun ω ↦ √(n : ℝ) * (bernsteinDurrmeyerMixture n (C₀ n) (B₀ n) ω - x)) := by
    intro n; let g : ℝ → ℝ := fun u ↦ √(n : ℝ) * (u - x)
    have hg : Measurable g := (continuous_const.mul (continuous_id.sub continuous_const)).measurable
    change (P n).map (g ∘ X n) = (P₀ n).map (g ∘ bernsteinDurrmeyerMixture n (C₀ n) (B₀ n))
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hX n).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hCB₀ n).2.2.2.aemeasurable,
      (hX n).map_eq, (hCB₀ n).2.2.2.map_eq]
  simpa only [hmap_eq] using hmix.tendsto

/-- Density of the standardized Bernstein-Durrmeyer kernel
`(1 / √n) (Set.Icc 0 1).indicator (K_n(x, ·)) (t / √n + x)`. -/
noncomputable def rescaledKernelDensity (n : ℕ) (x t : ℝ) : ℝ :=
  (1 / √(n : ℝ)) *
    (Set.Icc (0 : ℝ) 1).indicator (Polynomial.bernsteinDurrmeyerKernel n x) (t / √(n : ℝ) + x)

/-- Function-level unfolding of `rescaledKernelDensity`. -/
theorem rescaledKernelDensity_def (n : ℕ) (x : ℝ) : rescaledKernelDensity n x =
    fun t ↦ (1 / √(n : ℝ)) *
      (Set.Icc (0 : ℝ) 1).indicator (Polynomial.bernsteinDurrmeyerKernel n x) (t / √(n : ℝ) +
        x) := by
  rfl

/-- Pointwise evaluation of `rescaledKernelDensity`. -/
@[simp, grind =]
theorem rescaledKernelDensity_apply (n : ℕ) (x t : ℝ) : rescaledKernelDensity n x t =
    (1 / √(n : ℝ)) *
      (Set.Icc (0 : ℝ) 1).indicator (Polynomial.bernsteinDurrmeyerKernel n x) (t / √(n : ℝ) +
        x) := by
  rfl

/-- Measure on `ℝ` with density `rescaledKernelDensity n x` with respect to Lebesgue measure. -/
noncomputable def rescaledKernelMeasure (n : ℕ) (x : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (rescaledKernelDensity n x t))

/-- Unfolding lemma for `rescaledKernelMeasure`. -/
theorem rescaledKernelMeasure_def (n : ℕ) (x : ℝ) : rescaledKernelMeasure n x =
    volume.withDensity (fun t ↦ ENNReal.ofReal (rescaledKernelDensity n x t)) := by rfl

/-- For `1 ≤ n`, pushing `kernelMeasure n x` forward along `u ↦ √n * (u - x)` yields
`rescaledKernelMeasure n x`. -/
theorem rescaledKernelMeasure_eq_map {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    rescaledKernelMeasure n x = (kernelMeasure n x).map (fun u ↦ √(n : ℝ) * (u - x)) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let φ : ℝ → ℝ := fun t ↦ t / √(n : ℝ) + x
  have hψ_meas : Measurable (fun u : ℝ ↦ √(n : ℝ) * (u - x)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).measurable
  have hderiv : ∀ t : ℝ, HasDerivAt φ (1 / √(n : ℝ)) t := fun t ↦ by
    simpa only [one_div] using ((hasDerivAt_id' t).div_const √(n : ℝ)).add_const x
  have hinj : InjOn φ Set.univ := fun a _ b _ hab ↦ by
    dsimp [φ] at hab; field_simp [hs.ne'] at hab; linarith
  ext s hs_meas
  rw [rescaledKernelMeasure_def, withDensity_apply _ hs_meas, Measure.map_apply hψ_meas hs_meas,
    kernelMeasure_def, withDensity_apply _ (hψ_meas hs_meas),
    Measure.restrict_restrict (hψ_meas hs_meas),
    ← lintegral_indicator ((hψ_meas hs_meas).inter measurableSet_Icc)]
  have hind_eq : (((fun u : ℝ ↦ √(n : ℝ) * (u - x)) ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1).indicator
        (fun u ↦ ENNReal.ofReal (Polynomial.bernsteinDurrmeyerKernel n x u)) =
      ((fun u : ℝ ↦ √(n : ℝ) * (u - x)) ⁻¹' s).indicator (fun u ↦ ENNReal.ofReal
        ((Set.Icc (0 : ℝ) 1).indicator (Polynomial.bernsteinDurrmeyerKernel n x) u)) := by
    ext u; by_cases hus : u ∈ (fun u : ℝ ↦ √(n : ℝ) * (u - x)) ⁻¹' s
    · by_cases huI : u ∈ Set.Icc (0 : ℝ) 1
      · simp [hus, huI]
      · simp [hus, huI]
    · simp [hus]
  rw [hind_eq, lintegral_indicator (hψ_meas hs_meas)]
  have himage : φ '' s = (fun u : ℝ ↦ √(n : ℝ) * (u - x)) ⁻¹' s := by
    ext u; simp only [Set.mem_image, Set.mem_preimage, φ]
    refine ⟨fun ⟨t, hts, htu⟩ ↦ ?_, fun hu ↦ ⟨√(n : ℝ) * (u - x), hu, ?_⟩⟩
    · rw [← htu, show √(n : ℝ) * (t / √(n : ℝ) + x - x) = t by field_simp [hs.ne']; ring]; exact hts
    · field_simp [hs.ne']; ring
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul hs_meas
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) (hinj.mono (Set.subset_univ _))]
  refine setLIntegral_congr_fun hs_meas fun t _ ↦ ?_
  rw [abs_of_pos (one_div_pos.mpr hs), ← ENNReal.ofReal_mul (one_div_nonneg.mpr hs.le),
    rescaledKernelDensity_apply]

/-- For `1 ≤ n` and `x ∈ [0, 1]`, `rescaledKernelMeasure n x` is a probability measure. -/
theorem isProbabilityMeasure_rescaledKernelMeasure {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (rescaledKernelMeasure n x) := by
  rw [rescaledKernelMeasure_eq_map hn x]
  have _ : IsProbabilityMeasure (kernelMeasure n x) := isProbabilityMeasure_kernelMeasure hx
  infer_instance

/-- For fixed `x ∈ (0, 1)` and `z : ℝ`, `(rescaledKernelMeasure n x).real (Set.Iic z)` converges
to the `N(0, 2x(1 - x))` cumulative distribution function at `z`. -/
theorem rescaledKernelMeasure_real_Iic_tendsto {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (rescaledKernelMeasure n x).real (Set.Iic z)) atTop
      (𝓝 (cdf (gaussianReal 0 ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩) z)) := by
  let v₂ : ℝ≥0 := ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos (mul_pos two_pos hx.1) (sub_pos.mpr hx.2)).ne'
  let _ : ∀ n : ℕ, IsProbabilityMeasure (kernelMeasure n x) :=
    fun _ ↦ isProbabilityMeasure_kernelMeasure (Set.Ioo_subset_Icc_self hx)
  have ht := kernel_rv_tendstoInDistribution_normal (P := fun n ↦ kernelMeasure n x)
    (X := fun _ u ↦ u) (Z := id) hx (fun _ ↦ HasLaw.id) (HasLaw.id (μ := gaussianReal 0 v₂))
  have _ : NullSingletonClass ((gaussianReal 0 v₂).map id) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal hv₂
  have hcdf := ht.tendsto_cdf z
  rw [Measure.map_id] at hcdf
  refine hcdf.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  rw [cdf_eq_real, ← rescaledKernelMeasure_eq_map hn x]

/-- Equivalence between weak convergence of the rescaled kernel measures
`(1 / √n) K_n(x, t / √n + x) dt` and convergence in distribution of `√n (X_n - x)` for
`X_n ~ K_n(x, t) dt`. -/
theorem kernel_normal_convergence_iff {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ}
    (hX : ∀ n, HasLaw (X n) (kernelMeasure n x) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩) P') :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦ ⟨rescaledKernelMeasure (n + 1) x,
        isProbabilityMeasure_rescaledKernelMeasure (Nat.succ_pos n)
          (Set.Ioo_subset_Icc_self hx)⟩)
      atTop (𝓝 ⟨gaussianReal 0 ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩) ↔
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (X n ω - x)) atTop Z P P' := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω ↦ √(n : ℝ) * (X n ω - x)) (P n) := fun n ↦
    (continuous_const.mul (continuous_id.sub continuous_const)).measurable.comp_aemeasurable
      (hX n).aemeasurable
  have hmap_eq : ∀ n : ℕ,
      (P (n + 1)).map (fun ω ↦ √((n + 1 : ℕ) : ℝ) * (X (n + 1) ω - x)) =
        rescaledKernelMeasure (n + 1) x := fun n ↦ by
    let g : ℝ → ℝ := fun u ↦ √((n + 1 : ℕ) : ℝ) * (u - x)
    have hg : Measurable g := (continuous_const.mul (continuous_id.sub continuous_const)).measurable
    change (P (n + 1)).map (g ∘ X (n + 1)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hX (n + 1)).aemeasurable,
      (hX (n + 1)).map_eq, ← rescaledKernelMeasure_eq_map (Nat.succ_pos n) x]
  let μX : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(P n).map (fun ω ↦ √(n : ℝ) * (X n ω - x)), inferInstance⟩
  let μK : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨rescaledKernelMeasure (n + 1) x,
    isProbabilityMeasure_rescaledKernelMeasure (Nat.succ_pos n) (Set.Ioo_subset_Icc_self hx)⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩,
    instIsProbabilityMeasureGaussianReal _ _⟩
  have hXK : ∀ n : ℕ, μX (n + 1) = μK n :=
    fun n ↦ ProbabilityMeasure.toMeasure_injective (hmap_eq n)
  have hlim : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = ν :=
    ProbabilityMeasure.toMeasure_injective hZ.map_eq
  refine ⟨fun ht ↦ ⟨hm, hZ.aemeasurable, ?_⟩, fun ht ↦ ?_⟩
  · change Tendsto (β := ProbabilityMeasure ℝ) μX atTop (𝓝 ⟨P'.map Z, inferInstance⟩)
    rw [hlim]; exact (tendsto_add_atTop_iff_nat 1).mp (ht.congr fun n ↦ (hXK n).symm)
  · have htX : Tendsto (β := ProbabilityMeasure ℝ) μX atTop (𝓝 ν) := by
      have h := ht.tendsto
      change Tendsto (β := ProbabilityMeasure ℝ) μX atTop (𝓝 ⟨P'.map Z, inferInstance⟩) at h
      rwa [hlim] at h
    exact (htX.comp (tendsto_add_atTop_nat 1)).congr hXK

/-- Weak convergence of `rescaledKernelMeasure (n + 1) x` to `N(0, 2x(1 - x))` in
`ProbabilityMeasure ℝ` for fixed `x ∈ (0, 1)`. -/
theorem rescaledKernelMeasure_tendsto_gaussianReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦ ⟨rescaledKernelMeasure (n + 1) x,
        isProbabilityMeasure_rescaledKernelMeasure (Nat.succ_pos n)
          (Set.Ioo_subset_Icc_self hx)⟩)
      atTop (𝓝 ⟨gaussianReal 0 ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩) := by
  let v₂ : ℝ≥0 := ⟨2 * x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  let _ : ∀ n : ℕ, IsProbabilityMeasure (kernelMeasure n x) :=
    fun _ ↦ isProbabilityMeasure_kernelMeasure (Set.Ioo_subset_Icc_self hx)
  let _ : IsProbabilityMeasure (gaussianReal 0 v₂) := instIsProbabilityMeasureGaussianReal _ _
  exact (kernel_normal_convergence_iff hx (fun _ ↦ HasLaw.id) (HasLaw.id (μ := gaussianReal 0 v₂))
    ).mpr (kernel_rv_tendstoInDistribution_normal hx (fun _ ↦ HasLaw.id)
      (HasLaw.id (μ := gaussianReal 0 v₂)))

/-- Concrete midpoint (`x = 1 / 2`) witness: `rescaledKernelMeasure (n + 1) (1 / 2)` converges
weakly in `ProbabilityMeasure ℝ` to the centered Gaussian `N(0, 1 / 2)`. -/
theorem rescaledKernelMeasure_half_tendsto_gaussianReal :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦
        ⟨rescaledKernelMeasure (n + 1) (1 / 2),
          isProbabilityMeasure_rescaledKernelMeasure (Nat.succ_pos n)
            ⟨by norm_num, by norm_num⟩⟩)
      atTop (𝓝 ⟨gaussianReal 0 (1 / 2), instIsProbabilityMeasureGaussianReal _ _⟩) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv : (⟨2 * (1 / 2 : ℝ) * (1 - 1 / 2), by nlinarith [hx.1, hx.2]⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by
    ext; norm_num [NNReal.coe_ofNat]
  have h := rescaledKernelMeasure_tendsto_gaussianReal hx
  simpa only [hv] using h

end Papers.arxiv_2303_11061
