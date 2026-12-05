module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On Stein's lemma in
   hypotheses testing in general non-asymptotic case", arXiv:2302.12684 (v1),
   https://arxiv.org/abs/2302.12684v1, DOI: https://doi.org/10.1007/s11203-022-09278-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12684.IndependentExample
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# I.i.d. Stein's Lemma Asymptotic Limit and `\eqref{Stein11f}` Erratum Witness

Derivation of Stein's asymptotic lemma (`\eqref{Stein01}`) from the non-asymptotic i.i.d. rate
bounds in `Papers.arxiv_2302_12684.IndependentExample`, together with a compiling Gaussian
counterexample family for all `n ≥ 1` documenting the missing `+ 1` / `+ h(α)` lower-bound
numerator term in equation `\eqref{Stein11f}`.

## Main declarations

* `Papers.arxiv_2302_12684.iid_stein_rate_bounds`: Non-asymptotic per-sample rate bounds for
  i.i.d. observations `(P₀, Q₀)`.
* `Papers.arxiv_2302_12684.iid_stein_asymptotic_limit`: Double limit
  `lim_{α → 0⁺} lim_{n → ∞} (1 / n) ln β_n(α) = -D(P₀ ‖ Q₀)` (`\eqref{Stein01}`).
* `Papers.arxiv_2302_12684.erratum_stein11f_counterexample_forall_ge_one`: Gaussian witness
  showing that the un-shifted lower bound `-D(P₁^n ‖ Q₁^n) / (1 - α) ≤ ln β(α)` in
  `\eqref{Stein11f}` fails for every `n ≥ 1` at `α = 1 / 2` with uniform constant `C = 2`.
* `Papers.arxiv_2302_12684.erratum_stein11f_counterexample`: Specialization at `n = 1`.

## Source correspondence

* Section 1: i.i.d. hypothesis testing model and Stein's
  asymptotic exponent (`arXiv:2302.12684v1`).
* Section 3, Example 3 (–): independent observations rate
  bound and missing lower-bound shift discrepancy (`arXiv:2302.12684v1`).

## Formalization Notes

* Equation `\eqref{Stein11f}` omits the `+ 1` (or `+ h(α)`) numerator shift from `\eqref{Stein11}`
  and `\eqref{Stein11aa}`; `erratum_stein11f_counterexample_forall_ge_one` exhibits a family of
  Gaussian product models satisfying all hypotheses of Example 3 with `C = 2` for every `n ≥ 1`
  where `ln β(1/2) < -D(P₁^n ‖ Q₁^n) / (1 - 1/2)`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_12684

section IidAsymptoticStein

/-- Non-asymptotic per-sample rate bounds for i.i.d. observations `(P₀, Q₀)` on `Fin n → X`
with `0 < n` and `0 < α < 1`. -/
theorem iid_stein_rate_bounds {X : Type*} [MeasurableSpace X]
    (P₀ Q₀ : Measure X) (h : EquivMeasures P₀ Q₀)
    (hsq : Integrable (fun y ↦ (llr P₀ Q₀ y) ^ 2) P₀)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence P₀ Q₀ + Real.binEntropy α / n) / (1 - α) ≤
        (1 / (n : ℝ)) *
          Real.log (minTypeIIError (Measure.pi fun _ : Fin n ↦ P₀)
            (Measure.pi fun _ : Fin n ↦ Q₀) α) ∧
      (1 / (n : ℝ)) *
          Real.log (minTypeIIError (Measure.pi fun _ : Fin n ↦ P₀)
            (Measure.pi fun _ : Fin n ↦ Q₀) α) ≤
        -klDivergence P₀ Q₀ +
          α ^ (-(1 : ℝ) / 2) * llrStdDev P₀ Q₀ / Real.sqrt n := by
  let Pn : Measure (Fin n → X) := Measure.pi fun _ ↦ P₀
  let Qn : Measure (Fin n → X) := Measure.pi fun _ ↦ Q₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi := equivMeasures_pi (fun _ : Fin n ↦ P₀) (fun _ : Fin n ↦ Q₀) (fun _ ↦ h)
  have hpi_sq := pi_integrable_llr_sq (fun _ : Fin n ↦ P₀) (fun _ : Fin n ↦ Q₀)
    (fun _ ↦ h) (fun _ ↦ hsq)
  obtain ⟨hlow, hup⟩ := stein_nonasymptotic_chebyshev_bounds Pn Qn hpi hpi_sq hα0 hα1
  have hkl_pi : klDivergence Pn Qn = (n : ℝ) * klDivergence P₀ Q₀ := by
    rw [klDivergence_pi_eq_sum (fun _ : Fin n ↦ P₀) (fun _ : Fin n ↦ Q₀) (fun _ ↦ h)]
    simp
  have hr_pi : llrStdDev Pn Qn = Real.sqrt n * llrStdDev P₀ Q₀ := by
    have hsq_eq : (llrStdDev Pn Qn) ^ 2 = ((Real.sqrt n) * llrStdDev P₀ Q₀) ^ 2 := by
      rw [pi_llrStdDev_sq (fun _ : Fin n ↦ P₀) (fun _ : Fin n ↦ Q₀) (fun _ ↦ h) (fun _ ↦ hsq),
        mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      simp
    have hnonneg : 0 ≤ Real.sqrt n * llrStdDev P₀ Q₀ :=
      mul_nonneg (Real.sqrt_nonneg _) (llrStdDev_nonneg P₀ Q₀)
    rw [← Real.sqrt_sq (llrStdDev_nonneg Pn Qn), hsq_eq, Real.sqrt_sq hnonneg]
  rw [hkl_pi] at hlow hup
  rw [hr_pi] at hup
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hlow_div : -((n : ℝ) * klDivergence P₀ Q₀ + Real.binEntropy α) / (1 - α) / (n : ℝ) ≤
      Real.log (minTypeIIError Pn Qn α) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlow (le_of_lt hn_pos)
  have hup_div : Real.log (minTypeIIError Pn Qn α) / (n : ℝ) ≤
      (-((n : ℝ) * klDivergence P₀ Q₀) +
          α ^ (-(1 : ℝ) / 2) * (Real.sqrt n * llrStdDev P₀ Q₀)) / (n : ℝ) :=
    div_le_div_of_nonneg_right hup (le_of_lt hn_pos)
  refine ⟨?_, ?_⟩
  · have hlhs :
        -(klDivergence P₀ Q₀ + Real.binEntropy α / (n : ℝ)) / (1 - α) =
          -((n : ℝ) * klDivergence P₀ Q₀ + Real.binEntropy α) / (1 - α) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt h1m]
    have hrhs :
        (1 / (n : ℝ)) * Real.log (minTypeIIError Pn Qn α) =
          Real.log (minTypeIIError Pn Qn α) / (n : ℝ) := by
      ring
    rw [hlhs, hrhs]
    exact hlow_div
  · have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrhs :
        -klDivergence P₀ Q₀ + α ^ (-(1 : ℝ) / 2) * llrStdDev P₀ Q₀ / Real.sqrt n =
          (-((n : ℝ) * klDivergence P₀ Q₀) +
            α ^ (-(1 : ℝ) / 2) * (Real.sqrt n * llrStdDev P₀ Q₀)) / (n : ℝ) := by
      calc
        -klDivergence P₀ Q₀ + α ^ (-(1 : ℝ) / 2) * llrStdDev P₀ Q₀ / Real.sqrt n
            = -klDivergence P₀ Q₀ +
                (α ^ (-(1 : ℝ) / 2) * (Real.sqrt n * llrStdDev P₀ Q₀)) / (n : ℝ) := by
              congr 1
              rw [eq_div_iff (ne_of_gt hn_pos)]
              calc
                (α ^ (-(1 : ℝ) / 2) * llrStdDev P₀ Q₀ / Real.sqrt n) * (n : ℝ)
                    = (α ^ (-(1 : ℝ) / 2) * llrStdDev P₀ Q₀ / Real.sqrt n) *
                        (Real.sqrt n * Real.sqrt n) := by
                      rw [Real.mul_self_sqrt (le_of_lt hn_pos)]
                _ = α ^ (-(1 : ℝ) / 2) * (Real.sqrt n * llrStdDev P₀ Q₀) := by
                      field_simp [ne_of_gt hsqrt_pos]
        _ = (-((n : ℝ) * klDivergence P₀ Q₀) +
              α ^ (-(1 : ℝ) / 2) * (Real.sqrt n * llrStdDev P₀ Q₀)) / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]
    have hlhs :
        (1 / (n : ℝ)) * Real.log (minTypeIIError Pn Qn α) =
          Real.log (minTypeIIError Pn Qn α) / (n : ℝ) := by
      ring
    rw [hlhs, hrhs]
    exact hup_div

/-- Stein's asymptotic lemma (`\eqref{Stein01}`): under assumption **I** and square-integrability
of `ln(dP₀/dQ₀)`, the non-asymptotic bounds imply
`lim_{α → 0⁺} lim_{n → ∞} (1 / n) ln β_n(α) = -D(P₀ ‖ Q₀)`. -/
theorem iid_stein_asymptotic_limit {X : Type*} [MeasurableSpace X]
    (P₀ Q₀ : Measure X) (h : EquivMeasures P₀ Q₀)
    (hsq : Integrable (fun y ↦ (llr P₀ Q₀ y) ^ 2) P₀) :
    ∀ ε > 0, ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ α ∈ Set.Ioo (0 : ℝ) α₀, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      |(1 / (n : ℝ)) *
          Real.log (minTypeIIError (Measure.pi fun _ : Fin n ↦ P₀)
            (Measure.pi fun _ : Fin n ↦ Q₀) α) -
        (-klDivergence P₀ Q₀)| < ε := by
  intro ε hε
  let D : ℝ := klDivergence P₀ Q₀
  have hD_nonneg : 0 ≤ D := klDivergence_nonneg P₀ Q₀
  let α₀ : ℝ := min (1 / 2) (ε / (4 * (D + 1)))
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hα₀_le_half : α₀ ≤ 1 / 2 := min_le_left _ _
  have hα₀_le_one : α₀ ≤ 1 := hα₀_le_half.trans (by norm_num)
  refine ⟨α₀, hα₀_pos, hα₀_le_one, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := hα.1
  have hα_lt : α < α₀ := hα.2
  have hα_half : α < 1 / 2 := lt_of_lt_of_le hα_lt hα₀_le_half
  have hα1 : α < 1 := lt_trans hα_half (by norm_num)
  have h1m_half : (1 / 2 : ℝ) < 1 - α := by linarith
  have h1m_pos : 0 < 1 - α := by linarith
  have hD_gap : D * α / (1 - α) < ε / 2 := by
    have hα_bd : α < ε / (4 * (D + 1)) := lt_of_lt_of_le hα_lt (min_le_right _ _)
    have hmul1 : D * α / (1 - α) ≤ 2 * (D * α) := by
      rw [div_le_iff₀ h1m_pos]
      have : 0 ≤ D * α := mul_nonneg hD_nonneg (le_of_lt hα0)
      nlinarith
    have hmul2 : 2 * (D * α) < ε / 2 := by
      have hmul' : D * α ≤ (D + 1) * α := by nlinarith
      have h4 : 4 * (D + 1) * α < ε := by
        rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * (D + 1)), mul_comm] at hα_bd
      linarith
    linarith
  let K : ℝ := α ^ (-(1 : ℝ) / 2) * llrStdDev P₀ Q₀
  have hK_nonneg : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (le_of_lt hα0) _) (llrStdDev_nonneg P₀ Q₀)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / ε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((K / ε) ^ 2)
  refine ⟨max N₁ N₂ + 1, fun n hn hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨hlow, hup⟩ := iid_stein_rate_bounds P₀ Q₀ h hsq hn1 hα0 hα1
  have hnN₁ : (N₁ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₁ < n)
  have hnN₂ : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₂ < n)
  have hbin_bd : Real.binEntropy α / (n : ℝ) / (1 - α) < ε / 2 := by
    have hbin1 : Real.binEntropy α ≤ 1 := binEntropy_le_one α
    have hbin_nonneg : 0 ≤ Real.binEntropy α := Real.binEntropy_nonneg (le_of_lt hα0) (le_of_lt hα1)
    have hinv : 1 / (n : ℝ) < ε / 4 := by
      have hdiv : 4 / ε < (n : ℝ) := hN₁.trans hnN₁
      have h4 : 4 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hdiv
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hstep : Real.binEntropy α / (n : ℝ) / (1 - α) ≤ 2 * (1 / (n : ℝ)) := by
      rw [div_le_iff₀ h1m_pos]
      have hdiv_le : Real.binEntropy α / (n : ℝ) ≤ 1 / (n : ℝ) :=
        div_le_div_of_nonneg_right hbin1 (le_of_lt hn_pos)
      have hnonneg' : 0 ≤ 1 / (n : ℝ) := by positivity
      nlinarith
    linarith
  have hup_gap : K / Real.sqrt n < ε := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hK_lt : (K / ε) ^ 2 < (n : ℝ) := hN₂.trans hnN₂
    have hsqrt_gt : K / ε < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hK_nonneg (le_of_lt hε))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hK_lt
    exact (div_lt_iff₀ hsqrt_pos).mpr (by
      have := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith)
  dsimp only [K, D] at hup_gap hbin_bd hD_gap
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · have hdecomp :
        -(klDivergence P₀ Q₀ + Real.binEntropy α / (n : ℝ)) / (1 - α) -
            (-klDivergence P₀ Q₀) =
          -(klDivergence P₀ Q₀ * α / (1 - α) +
            Real.binEntropy α / (n : ℝ) / (1 - α)) := by
      field_simp [ne_of_gt h1m_pos]
      ring
    linarith
  · linarith

end IidAsymptoticStein

section ErratumCounterexample

private lemma gaussianReal_zero_measureReal_Ici {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ici (0 : ℝ)) = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hneg : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v))
  have hsymm : (gaussianReal 0 v).real (Set.Iic 0) = (gaussianReal 0 v).real (Set.Ici 0) := by
    conv_rhs => rw [← hneg]
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici]
    congr 2
    ext x
    simp
  have hunion : (Set.Iic (0 : ℝ)) ∪ (Set.Ici 0) = Set.univ := Set.Iic_union_Ici
  have hinter : (Set.Iic (0 : ℝ)) ∩ (Set.Ici 0) = {0} := by
    rw [Set.Iic_inter_Ici, Set.Icc_self]
  have hadd := measureReal_union_add_inter (μ := gaussianReal 0 v)
    (s := Set.Iic 0) (t := Set.Ici 0) measurableSet_Ici
  have hzero : (gaussianReal 0 v).real {0} = 0 := by
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  rw [hunion, hinter, probReal_univ, hzero, hsymm] at hadd
  linarith

private lemma gaussianReal_zero_one_two_equivMeasures :
    EquivMeasures (gaussianReal 0 1) (gaussianReal 0 2) where
  isProbP := inferInstance
  isProbQ := inferInstance
  acPQ := InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal 0 0
    one_ne_zero (by norm_num : (2 : ℝ≥0) ≠ 0)
  acQP := InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal 0 0
    (by norm_num : (2 : ℝ≥0) ≠ 0) one_ne_zero
  integrableLLR := InformationTheory.integrable_llr_gaussianReal 0 0
    one_ne_zero (by norm_num : (2 : ℝ≥0) ≠ 0)

private lemma equivMeasures_self {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] :
    EquivMeasures μ μ where
  isProbP := inferInstance
  isProbQ := inferInstance
  acPQ := Measure.AbsolutelyContinuous.rfl
  acQP := Measure.AbsolutelyContinuous.rfl
  integrableLLR := by
    have hrn : μ.rnDeriv μ =ᵐ[μ] 1 := Measure.rnDeriv_self μ
    have hllr : llr μ μ =ᵐ[μ] fun _ : Y ↦ (0 : ℝ) := by
      filter_upwards [hrn] with y hy
      simp [llr_def, hy]
    exact (integrable_zero Y ℝ μ).congr hllr.symm

private lemma klDivergence_self_eq_zero {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] :
    klDivergence μ μ = 0 := by
  rw [klDivergence_def, InformationTheory.klDiv_self, ENNReal.toReal_zero]

private lemma integral_llr_sq_self {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SigmaFinite μ] :
    ∫ y, (llr μ μ y) ^ 2 ∂μ = 0 := by
  have hrn : μ.rnDeriv μ =ᵐ[μ] 1 := Measure.rnDeriv_self μ
  have hllr : (fun y ↦ (llr μ μ y) ^ 2) =ᵐ[μ] fun _ : Y ↦ (0 : ℝ) := by
    filter_upwards [hrn] with y hy
    simp [llr_def, hy]
  rw [integral_congr_ae hllr, integral_zero]

private lemma klDivergence_gaussianReal_zero_one_two :
    klDivergence (gaussianReal 0 1) (gaussianReal 0 2) = (Real.log 2 - 1 / 2) / 2 := by
  rw [klDivergence_def, InformationTheory.toReal_klDiv_gaussianReal 0 0
    one_ne_zero (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_num
  ring

private lemma gaussianReal_zero_one_integrable_pow_two :
    Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
  simpa using InformationTheory.integrable_sub_sq_of_memLp_two
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top) 0

private lemma gaussianReal_zero_one_integrable_pow_four :
    Integrable (fun y : ℝ ↦ y ^ 4) (gaussianReal 0 1) := by
  have h4 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 ENNReal.ofNat_ne_top).integrable_norm_rpow
    (by norm_num) ENNReal.ofNat_ne_top
  refine h4.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  have heq : ‖id y‖ ^ ENNReal.toReal 4 = |y| ^ (4 : ℕ) := by
    simp only [id_eq, ENNReal.toReal_ofNat, Real.norm_eq_abs]
    exact_mod_cast Real.rpow_natCast |y| 4
  dsimp only
  rw [heq]
  calc
    |y| ^ (4 : ℕ) = (|y| ^ 2) ^ 2 := by ring
    _ = (y ^ 2) ^ 2 := by rw [sq_abs]
    _ = y ^ 4 := by ring

private lemma gaussianReal_zero_one_two_integrable_llr_sq :
    Integrable (fun y : ℝ ↦ (llr (gaussianReal 0 1) (gaussianReal 0 2) y) ^ 2)
      (gaussianReal 0 1) := by
  have hae := InformationTheory.llr_gaussianReal_ae 0 0
    one_ne_zero (by norm_num : (2 : ℝ≥0) ≠ 0)
  have hpoly : Integrable (fun y : ℝ ↦ (2⁻¹ * Real.log 2 - y ^ 2 / 4) ^ 2) (gaussianReal 0 1) := by
    have hexp :
        (fun y : ℝ ↦ (2⁻¹ * Real.log 2 - y ^ 2 / 4) ^ 2) =
          fun y : ℝ ↦ ((2⁻¹ * Real.log 2) ^ 2 - (2⁻¹ * Real.log 2 / 2) * y ^ 2) +
            (1 / 16 : ℝ) * y ^ 4 := by
      ext y
      ring
    rw [hexp]
    exact ((integrable_const _).sub
      (gaussianReal_zero_one_integrable_pow_two.const_mul _)).add
      (gaussianReal_zero_one_integrable_pow_four.const_mul _)
  refine hpoly.congr ?_
  filter_upwards [hae] with y hy
  rw [hy]
  norm_num [div_one]
  ring_nf

private lemma gaussianReal_zero_one_two_centered_llr_sq :
    ∫ y, (llr (gaussianReal 0 1) (gaussianReal 0 2) y) ^ 2 ∂(gaussianReal 0 1) -
      (klDivergence (gaussianReal 0 1) (gaussianReal 0 2)) ^ 2 = 1 / 8 := by
  rw [← integral_centered_llr_sq _ _ gaussianReal_zero_one_two_equivMeasures
    gaussianReal_zero_one_two_integrable_llr_sq]
  have hae := InformationTheory.llr_gaussianReal_ae 0 0
    one_ne_zero (by norm_num : (2 : ℝ≥0) ≠ 0)
  have hkl := klDivergence_gaussianReal_zero_one_two
  have hae_sq :
      (fun y : ℝ ↦ (klDivergence (gaussianReal 0 1) (gaussianReal 0 2) -
        llr (gaussianReal 0 1) (gaussianReal 0 2) y) ^ 2) =ᵐ[gaussianReal 0 1]
        fun y : ℝ ↦ ((1 / 16 : ℝ) * y ^ 4 - (1 / 8 : ℝ) * y ^ 2) + 1 / 16 := by
    filter_upwards [hae] with y hy
    rw [hkl, hy]
    norm_num [div_one]
    ring
  rw [integral_congr_ae hae_sq]
  change ∫ y : ℝ, (((1 / 16 : ℝ) * y ^ 4 - (1 / 8 : ℝ) * y ^ 2) + 1 / 16) ∂(gaussianReal 0 1) =
    1 / 8
  rw [integral_add
      (f := fun y : ℝ ↦ (1 / 16 : ℝ) * y ^ 4 - (1 / 8 : ℝ) * y ^ 2)
      ((gaussianReal_zero_one_integrable_pow_four.const_mul _).sub
        (gaussianReal_zero_one_integrable_pow_two.const_mul _))
      (integrable_const _),
    integral_sub
      (f := fun y : ℝ ↦ (1 / 16 : ℝ) * y ^ 4)
      (gaussianReal_zero_one_integrable_pow_four.const_mul _)
      (gaussianReal_zero_one_integrable_pow_two.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hm4 : ∫ y : ℝ, y ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hm2 : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [hm4, hm2]
  norm_num

/-- **Counterexample to the un-shifted lower bound in `\eqref{Stein11f}` for all `n ≥ 1`**:
For every `n ≥ 1`, taking `P_i = 𝒩(0, 1)` for all `i`, `Q_0 = 𝒩(0, 2)`, `Q_i = 𝒩(0, 1)` for
`i > 0`, and `α = 1 / 2`:
1. Standing assumption **I** (`EquivMeasures`) holds on every coordinate and on the product, with
   `0 < D(P₁^n ‖ Q₁^n)`.
2. The variance-to-divergence condition `\eqref{Stein11c}` holds uniformly for all `n ≥ 1` with the
   same constant `C = 2 > 0`.
3. Taking `D = { x : Fin n → ℝ | 0 ≤ x ⟨0, hn⟩ }` gives `α(D) = 1 / 2` and `β(D) = 1 / 2`, so
   `ln β(1 / 2) ≤ -ln 2 < -D(P₁^n ‖ Q₁^n) / (1 - 1 / 2)` for every `n ≥ 1`. -/
theorem erratum_stein11f_counterexample_forall_ge_one (n : ℕ) (hn : 1 ≤ n) :
    let P₀ : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let Q₀ : Fin n → Measure ℝ := fun i ↦ if i.1 = 0 then gaussianReal 0 2 else gaussianReal 0 1
    let P : Measure (Fin n → ℝ) := Measure.pi P₀
    let Q : Measure (Fin n → ℝ) := Measure.pi Q₀
    EquivMeasures P Q ∧
      0 < klDivergence P Q ∧
      (∃ C : ℝ, 0 < C ∧
        ∑ i : Fin n,
          (∫ y, (llr (P₀ i) (Q₀ i) y) ^ 2 ∂(P₀ i) - (klDivergence (P₀ i) (Q₀ i)) ^ 2) ≤
            C ^ 2 * ∑ i : Fin n, klDivergence (P₀ i) (Q₀ i)) ∧
      Real.log (minTypeIIError P Q (1 / 2)) < -(klDivergence P Q) / (1 - 1 / 2) := by
  dsimp only
  let P₀ : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let Q₀ : Fin n → Measure ℝ := fun i ↦ if i.1 = 0 then gaussianReal 0 2 else gaussianReal 0 1
  let P : Measure (Fin n → ℝ) := Measure.pi P₀
  let Q : Measure (Fin n → ℝ) := Measure.pi Q₀
  have hi₀ : 0 < n := hn
  let i₀ : Fin n := ⟨0, hi₀⟩
  have hPQ₀ : ∀ i : Fin n, EquivMeasures (P₀ i) (Q₀ i) := by
    intro i
    by_cases hi : i.1 = 0
    · simpa [P₀, Q₀, hi] using gaussianReal_zero_one_two_equivMeasures
    · simpa [P₀, Q₀, hi] using equivMeasures_self (gaussianReal 0 1)
  have hPQ : EquivMeasures P Q := equivMeasures_pi P₀ Q₀ hPQ₀
  have hkl_i : ∀ i : Fin n,
      klDivergence (P₀ i) (Q₀ i) = if i = i₀ then (Real.log 2 - 1 / 2) / 2 else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp [P₀, Q₀, i₀, klDivergence_gaussianReal_zero_one_two]
    · have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [P₀, Q₀, hi, hi0, klDivergence_self_eq_zero]
  have hkl_sum :
      ∑ i : Fin n, klDivergence (P₀ i) (Q₀ i) = (Real.log 2 - 1 / 2) / 2 := by
    rw [Finset.sum_eq_single i₀]
    · simp [hkl_i i₀]
    · intro i _ hi
      simp [hkl_i i, hi]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hkl : klDivergence P Q = (Real.log 2 - 1 / 2) / 2 := by
    rw [klDivergence_pi_eq_sum P₀ Q₀ hPQ₀, hkl_sum]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hkl_pos : 0 < klDivergence P Q := by
    rw [hkl]
    linarith
  have hvar_i : ∀ i : Fin n,
      (∫ y, (llr (P₀ i) (Q₀ i) y) ^ 2 ∂(P₀ i) - (klDivergence (P₀ i) (Q₀ i)) ^ 2) =
        if i = i₀ then 1 / 8 else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp [P₀, Q₀, i₀, gaussianReal_zero_one_two_centered_llr_sq]
    · have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [P₀, Q₀, hi, hi0, integral_llr_sq_self, klDivergence_self_eq_zero]
  have hvar_sum :
      ∑ i : Fin n,
        (∫ y, (llr (P₀ i) (Q₀ i) y) ^ 2 ∂(P₀ i) - (klDivergence (P₀ i) (Q₀ i)) ^ 2) = 1 / 8 := by
    rw [Finset.sum_eq_single i₀]
    · simp [hvar_i i₀]
    · intro i _ hi
      simp [hvar_i i, hi]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hcond : ∃ C : ℝ, 0 < C ∧
      ∑ i : Fin n,
        (∫ y, (llr (P₀ i) (Q₀ i) y) ^ 2 ∂(P₀ i) - (klDivergence (P₀ i) (Q₀ i)) ^ 2) ≤
          C ^ 2 * ∑ i : Fin n, klDivergence (P₀ i) (Q₀ i) := by
    refine ⟨2, by norm_num, ?_⟩
    rw [hvar_sum, hkl_sum]
    linarith
  let D : Set (Fin n → ℝ) := { x : Fin n → ℝ | 0 ≤ x i₀ }
  let S : ∀ _ : Fin n, Set ℝ := fun i ↦ if i = i₀ then Set.Ici (0 : ℝ) else Set.univ
  have hD_eq : D = Set.pi Set.univ S := by
    ext x
    simp only [D, S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx i
      by_cases hi : i = i₀
      · subst hi
        simpa using hx
      · simp [hi]
    · intro hx
      simpa using hx i₀
  have hD_meas : MeasurableSet D := by
    rw [hD_eq]
    refine MeasurableSet.univ_pi fun i ↦ ?_
    by_cases hi : i = i₀ <;> simp [S, hi, measurableSet_Ici]
  have hprobP : ∀ i : Fin n, IsProbabilityMeasure (P₀ i) := fun i ↦ (hPQ₀ i).isProbP
  have hprobQ : ∀ i : Fin n, IsProbabilityMeasure (Q₀ i) := fun i ↦ (hPQ₀ i).isProbQ
  have hPD : P.real D = 1 / 2 := by
    rw [hD_eq, measureReal_def, Measure.pi_pi]
    simp only [ENNReal.toReal_prod, ← measureReal_def]
    rw [Finset.prod_eq_single i₀]
    · simp only [S, ↓reduceIte, P₀]
      exact gaussianReal_zero_measureReal_Ici one_ne_zero
    · intro i _ hi
      simp [S, hi, probReal_univ]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hQD : Q.real D = 1 / 2 := by
    rw [hD_eq, measureReal_def, Measure.pi_pi]
    simp only [ENNReal.toReal_prod, ← measureReal_def]
    rw [Finset.prod_eq_single i₀]
    · simp only [S, ↓reduceIte, Q₀, i₀]
      exact gaussianReal_zero_measureReal_Ici (by norm_num : (2 : ℝ≥0) ≠ 0)
    · intro i _ hi
      simp [S, hi, probReal_univ]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hP_prob : IsProbabilityMeasure P := hPQ.isProbP
  have hαD : typeIError P D ≤ 1 / 2 := by
    have hcomp : P.real D + P.real Dᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hD_meas.compl,
        Set.union_compl_self, probReal_univ]
    rw [typeIError_def]
    linarith
  have hβ_le : minTypeIIError P Q (1 / 2) ≤ 1 / 2 := by
    calc
      minTypeIIError P Q (1 / 2) ≤ typeIIError Q D :=
        minTypeIIError_le_of_measurableSet P Q hD_meas hαD
      _ = 1 / 2 := by rw [typeIIError_def, hQD]
  have hβ_pos : 0 < minTypeIIError P Q (1 / 2) :=
    minTypeIIError_pos P Q hPQ (by norm_num) (by norm_num)
  have hlog_le : Real.log (minTypeIIError P Q (1 / 2)) ≤ -Real.log 2 := by
    calc
      Real.log (minTypeIIError P Q (1 / 2))
          ≤ Real.log (1 / 2) := Real.log_le_log hβ_pos hβ_le
      _ = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hrhs : -(klDivergence P Q) / (1 - 1 / 2) = -Real.log 2 + 1 / 2 := by
    rw [hkl]
    ring
  refine ⟨hPQ, hkl_pos, hcond, ?_⟩
  linarith

/-- **Counterexample to the un-shifted lower bound in `\eqref{Stein11f}` at `n = 1`**:
For `n = 1`, `P = (𝒩(0, 1))^⊗1`, `Q = (𝒩(0, 2))^⊗1`, and `α = 1 / 2`:
1. Standing assumption **I** (`EquivMeasures P Q`) holds with `0 < D(P ‖ Q)`.
2. The variance-to-divergence condition `\eqref{Stein11c}` holds with `C = 2 > 0`.
3. Taking `D = { x : Fin 1 → ℝ | 0 ≤ x 0 }` gives `α(D) = 1 / 2` and `β(D) = 1 / 2`, so
   `ln β(1 / 2) ≤ -ln 2 < -D(P ‖ Q) / (1 - 1 / 2)`, refuting the un-shifted lower bound
   `-D(P ‖ Q) / (1 - α) ≤ ln β(α)` printed in `\eqref{Stein11f}` (which requires the `+ 1` or
   `+ h(α)` numerator shift from `\eqref{Stein11}` and `\eqref{Stein11aa}`). -/
theorem erratum_stein11f_counterexample :
    let P₀ : Measure ℝ := gaussianReal 0 1
    let Q₀ : Measure ℝ := gaussianReal 0 2
    let P : Measure (Fin 1 → ℝ) := Measure.pi (fun _ : Fin 1 ↦ P₀)
    let Q : Measure (Fin 1 → ℝ) := Measure.pi (fun _ : Fin 1 ↦ Q₀)
    EquivMeasures P Q ∧
      0 < klDivergence P Q ∧
      (∃ C : ℝ, 0 < C ∧
        ∑ _ : Fin 1,
          (∫ y, (llr P₀ Q₀ y) ^ 2 ∂P₀ - (klDivergence P₀ Q₀) ^ 2) ≤
            C ^ 2 * ∑ _ : Fin 1, klDivergence P₀ Q₀) ∧
      Real.log (minTypeIIError P Q (1 / 2)) < -(klDivergence P Q) / (1 - 1 / 2) := by
  simpa [Fin.forall_fin_one] using erratum_stein11f_counterexample_forall_ge_one 1 (le_refl 1)

end ErratumCounterexample

end Papers.arxiv_2302_12684
