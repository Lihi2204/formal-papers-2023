module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, Amir Yehudayoff, "The
   discrepancy of greater-than", arXiv:2309.08703 (v1), https://arxiv.org/abs/2309.08703.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_08703.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lower Bound on the Discrepancy of the Greater-Than Matrix

This module formalizes Section 2 ("The lower bound") of Srinivasan and Yehudayoff, proving
unconditionally under standard Lean axioms that
$$\mathrm{disc}(G_n) = \mathrm{disc}(G^{\mathrm{toep}}_n) \geq \frac{\pi}{2(\ln n + 2\pi)}$$
for all $n \geq 1$.

## Main declarations

- `IsComplexMeasureDensity`: bounded measurable density $\nu : \mathbb{R} \to \mathbb{C}$ on
  $[0, 1)$.
- `fourierCoeff`: Fourier coefficient $\hat{\nu}(\ell) = \int_0^1 e^{2\pi i \ell t} \nu(t)\,dt$.
- `measureDualNorm`: dual norm
  $\|\nu\| = \sup_{\|f\|_\infty = 1} |\int_0^1 \nu(t) f(t)\,dt|$.
- `measureDualNorm_le_integral_norm`: upper bound $\|\nu\| \leq \int_0^1 \|\nu(t)\|\,dt$.
- `exists_bennett_measure`: Bennett's one-sided Fourier-step complex measure density
  (Lemma `lem:B`) with $\|\nu\| \leq \ln n / \pi + 2$.
- `matrixDiscrepancy_greaterThanToeplitz_ge`: lower bound on $\mathrm{disc}(G^{\mathrm{toep}}_n)$.
- `matrixDiscrepancy_greaterThanHankel_ge`: lower bound on $\mathrm{disc}(G_n)$.

## Source correspondence

- `IsComplexMeasureDensity`, `fourierCoeff`, `measureDualNorm`: definitions of complex measure,
  Fourier transform, and norm (`greater_than_discrepancy_2.tex`, lines 420--424).
- `exists_bennett_measure`: Lemma `lem:B` (`greater_than_discrepancy_2.tex`, lines 427--444),
  proved directly via an explicit Fejér-averaged one-sided Dirichlet polynomial.
- `matrixDiscrepancy_greaterThanToeplitz_ge`, `matrixDiscrepancy_greaterThanHankel_ge`: Proof
  of lower bound (`greater_than_discrepancy_2.tex`, lines 458--470).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08703

open scoped BigOperators
open MeasureTheory

/-- A bounded measurable density $\nu : \mathbb{R} \to \mathbb{C}$ representing an absolutely
continuous complex measure on $[0, 1)$. -/
@[expose] def IsComplexMeasureDensity (ν : ℝ → ℂ) : Prop :=
  Measurable ν ∧ ∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖ν t‖ ≤ C

theorem isComplexMeasureDensity_def (ν : ℝ → ℂ) :
    IsComplexMeasureDensity ν ↔ Measurable ν ∧ ∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖ν t‖ ≤ C :=
  Iff.rfl

/-- The $\ell$-th Fourier coefficient
$\hat{\nu}(\ell) = \int_0^1 e^{2 \pi i \ell t} \nu(t)\,dt$ of $\nu$ on $[0, 1)$. -/
@[expose] noncomputable def fourierCoeff (ν : ℝ → ℂ) (l : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ)) * ν t

theorem fourierCoeff_def (ν : ℝ → ℂ) (l : ℤ) :
    fourierCoeff ν l =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ)) * ν t :=
  rfl

/-- The dual norm $\|\nu\| = \sup_{\|f\|_\infty = 1} |\int_0^1 \nu(t) f(t)\,dt|$ of a complex
measure density $\nu$ on $[0, 1)$. -/
@[expose] noncomputable def measureDualNorm (ν : ℝ → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ f : ℝ → ℂ, Measurable f ∧ (∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ ≤ 1) ∧
    (∃ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ = 1) ∧ r = ‖∫ t in (0 : ℝ)..1, ν t * f t‖ }

theorem measureDualNorm_def (ν : ℝ → ℂ) :
    measureDualNorm ν =
      sSup { r : ℝ | ∃ f : ℝ → ℂ, Measurable f ∧ (∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ ≤ 1) ∧
        (∃ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ = 1) ∧ r = ‖∫ t in (0 : ℝ)..1, ν t * f t‖ } :=
  rfl

private lemma intervalIntegrable_of_measurable_bounded_Ico {α : Type*} [NormedAddCommGroup α]
    [MeasurableSpace α] [SecondCountableTopology α] [BorelSpace α] {g : ℝ → α}
    (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g t‖ ≤ C) :
    IntervalIntegrable g volume 0 1 := by
  let B : ℝ := max (max C 0) ‖g 1‖
  refine (intervalIntegrable_const (c := B)).mono_fun' hg_meas.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact le_max_right _ _
  · exact (hg_bdd t ⟨ht.1.le, ht1⟩).trans ((le_max_left _ _).trans (le_max_left _ _))

private lemma isComplexMeasureDensity_intervalIntegrable_norm {ν : ℝ → ℂ}
    (hν : IsComplexMeasureDensity ν) : IntervalIntegrable (fun t ↦ ‖ν t‖) volume 0 1 := by
  obtain ⟨hν_meas, C, hν_bdd⟩ := hν
  exact intervalIntegrable_of_measurable_bounded_Ico hν_meas.norm (C := C)
    fun t ht ↦ by rw [norm_norm]; exact hν_bdd t ht

private lemma norm_integral_mul_le_integral_norm {ν f : ℝ → ℂ} (hν : IsComplexMeasureDensity ν)
    (hf : Measurable f) (hf1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ ≤ 1) :
    ‖∫ t in (0 : ℝ)..1, ν t * f t‖ ≤ ∫ t in (0 : ℝ)..1, ‖ν t‖ := by
  obtain ⟨hν_meas, C, hν_bdd⟩ := hν
  have hint_norm := isComplexMeasureDensity_intervalIntegrable_norm ⟨hν_meas, C, hν_bdd⟩
  have hint_prod : IntervalIntegrable (fun t ↦ ‖ν t * f t‖) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bounded_Ico (hν_meas.mul hf).norm (C := max C 0)
      fun t ht ↦ ?_
    rw [norm_norm, norm_mul]
    calc ‖ν t‖ * ‖f t‖ ≤ max C 0 * 1 :=
          mul_le_mul ((hν_bdd t ht).trans (le_max_left _ _)) (hf1 t ht) (norm_nonneg _)
            (le_max_right _ _)
      _ = max C 0 := mul_one _
  calc ‖∫ t in (0 : ℝ)..1, ν t * f t‖ ≤ ∫ t in (0 : ℝ)..1, ‖ν t * f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ ∫ t in (0 : ℝ)..1, ‖ν t‖ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine setIntegral_mono_ae_restrict hint_prod.1 hint_norm.1 ?_
      have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), t ≠ (1 : ℝ) :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 1))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t ht ht1
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf1 t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩)

private lemma measureDualNorm_bddAbove {ν : ℝ → ℂ} (hν : IsComplexMeasureDensity ν) :
    BddAbove { r : ℝ | ∃ f : ℝ → ℂ, Measurable f ∧ (∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ ≤ 1) ∧
      (∃ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ = 1) ∧ r = ‖∫ t in (0 : ℝ)..1, ν t * f t‖ } := by
  refine ⟨∫ t in (0 : ℝ)..1, ‖ν t‖, ?_⟩
  rintro r ⟨f, hf, hf1, _, rfl⟩
  exact norm_integral_mul_le_integral_norm hν hf hf1

/-- The dual norm $\|\nu\|$ is bounded above by $\int_0^1 \|\nu(t)\|\,dt$. -/
theorem measureDualNorm_le_integral_norm {ν : ℝ → ℂ} (hν : IsComplexMeasureDensity ν) :
    measureDualNorm ν ≤ ∫ t in (0 : ℝ)..1, ‖ν t‖ := by
  rw [measureDualNorm_def]
  refine csSup_le ⟨‖∫ t in (0 : ℝ)..1, ν t * (1 : ℂ)‖, fun _ ↦ 1, measurable_const,
    fun _ _ ↦ by simp, ⟨0, by simp, by simp⟩, rfl⟩ ?_
  rintro r ⟨f, hf, hf1, _, rfl⟩
  exact norm_integral_mul_le_integral_norm hν hf hf1

/-- For any measurable $f : \mathbb{R} \to \mathbb{C}$ with $\|f(t)\| \leq 1$ on $[0, 1)$,
$|\int_0^1 \nu(t) f(t)\,dt| \leq \|\nu\|$. -/
theorem norm_integral_mul_le_measureDualNorm {ν f : ℝ → ℂ} (hν : IsComplexMeasureDensity ν)
    (hf : Measurable f) (hf1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f t‖ ≤ 1) :
    ‖∫ t in (0 : ℝ)..1, ν t * f t‖ ≤ measureDualNorm ν := by
  let f' : ℝ → ℂ := fun t ↦ if t = 0 then 1 else f t
  have hf'_le : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f' t‖ ≤ 1 := by
    intro t ht; dsimp [f']; split_ifs <;> simp [hf1 t ht]
  have hint_eq : (∫ t in (0 : ℝ)..1, ν t * f' t) = ∫ t in (0 : ℝ)..1, ν t * f t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne0] with t ht _
    simp [f', ht]
  rw [← hint_eq, measureDualNorm_def]
  exact le_csSup (measureDualNorm_bddAbove hν)
    ⟨f', Measurable.ite (measurableSet_singleton 0) measurable_const hf,
      hf'_le, ⟨0, by simp, by simp [f']⟩, rfl⟩

private lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hrew : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hrew : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hrew, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma norm_exp_two_pi_I_mul_real (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma norm_exp_neg_two_pi_I_mul_real (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : -2 * Real.pi * Complex.I * (x : ℂ) = (((-2 * Real.pi * x : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * x)

private lemma integral_exp_two_pi_I_mul_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, false_or]
      exact hm
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) t := by
      intro t _
      have h2 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
      have h3 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := (Complex.hasDerivAt_exp _).comp t h2
      simpa [mul_div_cancel_right₀ _ hc] using h3.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, Complex.exp_eq_one_iff]
      exact ⟨m, by dsimp [c]; ring⟩
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [hexp1, hexp0]; simp

private noncomputable def bennettKernelOne (t : ℝ) : ℂ :=
  1 + Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))

private lemma bennettKernelOne_spec :
    IsComplexMeasureDensity bennettKernelOne ∧
      (∀ l : ℤ, |l| ≤ (1 : ℤ) → fourierCoeff bennettKernelOne l = if 0 ≤ l then 1 else 0) ∧
      measureDualNorm bennettKernelOne ≤ Real.log (1 : ℕ) / Real.pi + 2 := by
  have hbnd : ∀ t : ℝ, ‖bennettKernelOne t‖ ≤ 2 := fun t ↦ by
    dsimp [bennettKernelOne]
    calc ‖1 + Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))‖ ≤
          ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, norm_exp_neg_two_pi_I_mul_real]; norm_num
  have hdens : IsComplexMeasureDensity bennettKernelOne :=
    ⟨by unfold bennettKernelOne; fun_prop, 2, fun t _ ↦ hbnd t⟩
  refine ⟨hdens, ?_, ?_⟩
  · intro l hl; rw [fourierCoeff_def]
    have hrew : ∀ t : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ)) * bennettKernelOne t =
          Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * ((l - 1 : ℤ) : ℂ) * (t : ℂ)) := fun t ↦ by
      dsimp [bennettKernelOne]; rw [mul_add, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_exp_two_pi_I_mul_int l, integral_exp_two_pi_I_mul_int (l - 1)]
    have hl_bounds := abs_le.mp hl
    have hl_cases : l = -1 ∨ l = 0 ∨ l = 1 := by omega
    rcases hl_cases with rfl | rfl | rfl <;> norm_num
  · calc measureDualNorm bennettKernelOne ≤ ∫ t in (0 : ℝ)..1, ‖bennettKernelOne t‖ :=
          measureDualNorm_le_integral_norm hdens
      _ ≤ ∫ _t in (0 : ℝ)..1, (2 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (isComplexMeasureDensity_intervalIntegrable_norm hdens) intervalIntegrable_const
          fun t _ ↦ hbnd t
      _ = Real.log (1 : ℕ) / Real.pi + 2 := by simp

private noncomputable def bennettKernel (n : ℕ) (t : ℝ) : ℂ :=
  ((2 * n : ℝ) : ℂ)⁻¹ *
    ∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))

private lemma norm_bennettKernel_le_two_mul_add_half (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    ‖bennettKernel n t‖ ≤ 2 * (n : ℝ) + 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp [bennettKernel]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  have hsum_norm :
      ‖∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ ≤
        ∑ m ∈ Finset.Ico n (3 * n), ((m : ℝ) + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ (norm_sum_le _ _).trans ?_)
    have hk1 : ∀ k ∈ Finset.range (m + 1),
        ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := fun k _ ↦ by
      have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
          -2 * Real.pi * Complex.I * (((k : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
      rw [harg, norm_exp_neg_two_pi_I_mul_real]
    rw [Finset.sum_congr rfl hk1]; simp
  have hnat_sum : 2 * ∑ m ∈ Finset.Ico n (3 * n), (m + 1) = 8 * n ^ 2 + 2 * n := by
    have hrew : ∑ m ∈ Finset.Ico n (3 * n), (m + 1) =
        ∑ j ∈ Finset.range (2 * n), (n + j + 1) := by
      have h3n : 3 * n = n + 2 * n := by omega
      have hsub : n + 2 * n - n = 2 * n := by omega
      rw [h3n, Finset.sum_Ico_eq_sum_range, hsub]
    rw [hrew, two_mul]
    conv_lhs =>
      arg 2
      rw [← Finset.sum_range_reflect (fun j ↦ n + j + 1) (2 * n)]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (2 * n),
        (n + j + 1) + (n + (2 * n - 1 - j) + 1) = 4 * n + 1 := fun j hj ↦ by
      rw [Finset.mem_range] at hj; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have hreal_sum : ∑ m ∈ Finset.Ico n (3 * n), ((m : ℝ) + 1) = 4 * (n : ℝ) ^ 2 + (n : ℝ) := by
    have hcast : (2 : ℝ) * ∑ m ∈ Finset.Ico n (3 * n), ((m : ℝ) + 1) =
        8 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by exact_mod_cast hnat_sum
    linarith
  calc (2 * (n : ℝ))⁻¹ *
        ‖∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ ≤
        (2 * (n : ℝ))⁻¹ * (4 * (n : ℝ) ^ 2 + (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (hsum_norm.trans_eq hreal_sum) (by positivity)
    _ = 2 * (n : ℝ) + 1 / 2 := by field_simp [hn_pos.ne']; ring

private lemma bennettKernel_isComplexMeasureDensity (n : ℕ) (hn : 2 ≤ n) :
    IsComplexMeasureDensity (bennettKernel n) :=
  ⟨by unfold bennettKernel; fun_prop, 2 * (n : ℝ) + 1 / 2,
    fun t _ ↦ norm_bennettKernel_le_two_mul_add_half n hn t⟩

private lemma fourierCoeff_bennettKernel (n : ℕ) (hn : 2 ≤ n) (l : ℤ) (hl : |l| ≤ (n : ℤ)) :
    fourierCoeff (bennettKernel n) l = if 0 ≤ l then 1 else 0 := by
  have hl_bounds := abs_le.mp hl
  rw [fourierCoeff_def]
  have hrew : ∀ t : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ)) * bennettKernel n t =
        ((2 * n : ℝ) : ℂ)⁻¹ *
          ∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((l - (k : ℤ) : ℤ) : ℂ) * (t : ℂ)) := fun t ↦ by
    dsimp [bennettKernel]; rw [mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, integral_finset_sum]
  · have hsum_m :
        (∑ m ∈ Finset.Ico n (3 * n),
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (m + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((l - (k : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
          ∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
            if l - (k : ℤ) = 0 then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_finset_sum]
      · exact Finset.sum_congr rfl fun k _ ↦ integral_exp_two_pi_I_mul_int (l - (k : ℤ))
      · intro k _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [hsum_m]
    split_ifs with hl0
    · have hl_eq : (l.toNat : ℤ) = l := Int.toNat_of_nonneg hl0
      have hl_bound : l.toNat ≤ n := by omega
      have hinner : ∀ m ∈ Finset.Ico n (3 * n),
          (∑ k ∈ Finset.range (m + 1), if l - (k : ℤ) = 0 then (1 : ℂ) else 0) = 1 := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hmem : l.toNat ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single l.toNat]
        · have hlk : l - (l.toNat : ℤ) = 0 := by omega
          rw [hlk]; simp
        · intro k _ hkne
          have hlk : l - (k : ℤ) ≠ 0 := by omega
          simp [hlk]
        · intro hnot; exact False.elim (hnot hmem)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Ico]
      have hcard : 3 * n - n = 2 * n := by omega
      rw [hcard, nsmul_eq_mul, mul_one]; push_cast
      exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
    · have hinner : ∀ m ∈ Finset.Ico n (3 * n),
          (∑ k ∈ Finset.range (m + 1), if l - (k : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
        intro m _
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hlk : l - (k : ℤ) ≠ 0 := by omega
        simp [hlk]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const_zero, mul_zero]
  · intro m _; exact Continuous.intervalIntegrable (by fun_prop) 0 1

private lemma norm_one_sub_exp_neg_two_pi_I (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))‖ = 2 * Real.sin (Real.pi * t) := by
  have hsin_nonneg : 0 ≤ 2 * Real.sin (Real.pi * t) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le ht0) (mul_le_of_le_one_right Real.pi_pos.le ht1))
  have harg :
      -2 * Real.pi * Complex.I * (t : ℂ) = (((-2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hre :
      (1 - (Complex.cos ((-2 * Real.pi * t : ℝ) : ℂ) +
        Complex.sin ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)).re =
        1 - Real.cos (2 * Real.pi * t) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]
    have hneg : -2 * Real.pi * t = -(2 * Real.pi * t) := by ring
    rw [hneg, Real.cos_neg]
  have him :
      (1 - (Complex.cos ((-2 * Real.pi * t : ℝ) : ℂ) +
        Complex.sin ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)).im =
        Real.sin (2 * Real.pi * t) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im,
      Complex.I_re, mul_zero, add_zero, zero_add, zero_sub]
    have hneg : -2 * Real.pi * t = -(2 * Real.pi * t) := by ring
    rw [hneg, Real.sin_neg, neg_neg]
  have hsq :
      ‖1 - (Complex.cos ((-2 * Real.pi * t : ℝ) : ℂ) +
        Complex.sin ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (2 * Real.sin (Real.pi * t)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
      rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
    have hsin :
        Real.sin (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
      rw [h2, Real.sin_two_mul]
    rw [hcos, hsin]
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * t)
    nlinarith [sq_nonneg (Real.sin (Real.pi * t)), sq_nonneg (Real.cos (Real.pi * t))]
  exact (sq_eq_sq₀ (norm_nonneg _) hsin_nonneg).mp hsq

private lemma geom_sum_mul_one_sub (z : ℂ) (m : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range (m + 1), z ^ k = 1 - z ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma bennettKernel_closed_form (n : ℕ) (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    bennettKernel n t =
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)))⁻¹ -
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) ^ (n + 1) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) ^ (2 * n)) /
          (((2 * n : ℝ) : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) ^ 2) := by
  set z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))
  have hz_ne_one : z ≠ 1 := by
    intro hz1; rw [Complex.exp_eq_one_iff] at hz1; obtain ⟨k, hk⟩ := hz1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have htk : -(t : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by
      calc 2 * Real.pi * Complex.I * -(t : ℂ) = -2 * Real.pi * Complex.I * (t : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring)
    have htk_real : -t = (k : ℝ) := by exact_mod_cast htk
    have hk_int_lt : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    have hk_int_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    omega
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n_ne : ((2 * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hinner : ∀ m : ℕ,
      (1 - z) * ∑ k ∈ Finset.range (m + 1),
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = 1 - z ^ (m + 1) := by
    intro m
    have hpow : ∀ k : ℕ,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = z ^ k := fun k ↦ by
      dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]; exact geom_sum_mul_one_sub z m
  have hsum1 : (∑ _m ∈ Finset.Ico n (3 * n), (1 : ℂ)) = ((2 * n : ℝ) : ℂ) := by
    rw [Finset.sum_const, Nat.card_Ico]
    have h3n : 3 * n - n = 2 * n := by omega
    rw [h3n, nsmul_eq_mul, mul_one]; push_cast; ring
  have hsum2 : (∑ m ∈ Finset.Ico n (3 * n), z ^ (m + 1)) =
      z ^ (n + 1) * ∑ j ∈ Finset.range (2 * n), z ^ j := by
    have h3n : 3 * n = n + 2 * n := by omega
    have hsub : n + 2 * n - n = 2 * n := by omega
    rw [h3n, Finset.sum_Ico_eq_sum_range, hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_add]; congr 1; omega
  have houter :
      (1 - z) ^ 2 * ∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
        ((2 * n : ℝ) : ℂ) * (1 - z) - z ^ (n + 1) * (1 - z ^ (2 * n)) := by
    calc (1 - z) ^ 2 * ∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
          (1 - z) * ∑ m ∈ Finset.Ico n (3 * n), (1 - z ^ (m + 1)) := by
          rw [sq, mul_assoc, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun m _ ↦ hinner m
      _ = (1 - z) * ((∑ _m ∈ Finset.Ico n (3 * n), (1 : ℂ)) -
            ∑ m ∈ Finset.Ico n (3 * n), z ^ (m + 1)) := by rw [Finset.sum_sub_distrib]
      _ = ((2 * n : ℝ) : ℂ) * (1 - z) -
            z ^ (n + 1) * ((1 - z) * ∑ j ∈ Finset.range (2 * n), z ^ j) := by
        rw [hsum1, hsum2]; ring
      _ = ((2 * n : ℝ) : ℂ) * (1 - z) - z ^ (n + 1) * (1 - z ^ (2 * n)) := by
        have hgeom : (1 - z) * ∑ j ∈ Finset.range (2 * n), z ^ j = 1 - z ^ (2 * n) := by
          have h2n_eq : 2 * n - 1 + 1 = 2 * n := by omega
          conv_lhs => rw [← h2n_eq]
          rw [geom_sum_mul_one_sub, h2n_eq]
        rw [hgeom]
  dsimp [bennettKernel]
  have hden : ((2 * n : ℝ) : ℂ) * (1 - z) ^ 2 ≠ 0 := mul_ne_zero h2n_ne (pow_ne_zero 2 h1z_ne)
  apply mul_left_cancel₀ hden
  calc ((2 * n : ℝ) : ℂ) * (1 - z) ^ 2 *
        (((2 * n : ℝ) : ℂ)⁻¹ *
          ∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
        (1 - z) ^ 2 *
          ∑ m ∈ Finset.Ico n (3 * n), ∑ k ∈ Finset.range (m + 1),
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
        rw [mul_comm (((2 * n : ℝ) : ℂ)) ((1 - z) ^ 2), mul_assoc,
          ← mul_assoc (((2 * n : ℝ) : ℂ)), mul_inv_cancel₀ h2n_ne, one_mul]
    _ = ((2 * n : ℝ) : ℂ) * (1 - z) - z ^ (n + 1) * (1 - z ^ (2 * n)) := houter
    _ = ((2 * n : ℝ) : ℂ) * (1 - z) ^ 2 *
          ((1 - z)⁻¹ - z ^ (n + 1) * (1 - z ^ (2 * n)) / (((2 * n : ℝ) : ℂ) * (1 - z) ^ 2)) := by
        conv_rhs => rw [mul_sub, mul_div_cancel₀ _ hden]
        congr 1; rw [sq, mul_assoc, mul_assoc, mul_inv_cancel₀ h1z_ne, mul_one]

private lemma norm_bennettKernel_le_trig (n : ℕ) (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖bennettKernel n t‖ ≤
      1 / (2 * Real.sin (Real.pi * t)) + 1 / (4 * (n : ℝ) * Real.sin (Real.pi * t) ^ 2) := by
  set z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))
  have hz_norm : ‖z‖ = 1 := norm_exp_neg_two_pi_I_mul_real t
  have h1z_norm : ‖1 - z‖ = 2 * Real.sin (Real.pi * t) :=
    norm_one_sub_exp_neg_two_pi_I t ht0.le ht1.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [bennettKernel_closed_form n hn ht0 ht1]
  calc ‖(1 - z)⁻¹ - z ^ (n + 1) * (1 - z ^ (2 * n)) / (((2 * n : ℝ) : ℂ) * (1 - z) ^ 2)‖ ≤
        ‖(1 - z)⁻¹‖ + ‖z ^ (n + 1) * (1 - z ^ (2 * n)) / (((2 * n : ℝ) : ℂ) * (1 - z) ^ 2)‖ :=
      norm_sub_le _ _
    _ = ‖1 - z‖⁻¹ +
          (‖z‖ ^ (n + 1) * ‖1 - z ^ (2 * n)‖) / (‖((2 * n : ℝ) : ℂ)‖ * ‖1 - z‖ ^ 2) := by
      rw [norm_inv, norm_div, norm_mul, norm_pow, norm_mul, norm_pow]
    _ ≤ (2 * Real.sin (Real.pi * t))⁻¹ +
          (1 * 2) / ((2 * (n : ℝ)) * (2 * Real.sin (Real.pi * t)) ^ 2) := by
      have hnum : ‖1 - z ^ (2 * n)‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_pow, hz_norm]; norm_num)
      have h2n_norm : ‖((2 * n : ℝ) : ℂ)‖ = 2 * (n : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h1z_norm, hz_norm, one_pow, one_mul, h2n_norm, one_mul]
      gcongr
    _ = 1 / (2 * Real.sin (Real.pi * t)) + 1 / (4 * (n : ℝ) * Real.sin (Real.pi * t) ^ 2) := by ring

private lemma log_four_lt : Real.log 4 < 3 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (4 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 := by
    have hexp3 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    rw [hexp3]
    calc (4 : ℝ) ^ 2 = 16 := by norm_num
      _ < (2.7 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

private noncomputable def bennettDelta (n : ℕ) : ℝ := 1 / (4 * (n : ℝ))

private lemma bennettDelta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < bennettDelta n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp [bennettDelta]; positivity

private lemma bennettDelta_lt_half {n : ℕ} (hn : 2 ≤ n) : bennettDelta n < 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp [bennettDelta]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma sin_pi_mul_pos_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (bennettDelta n) (1 - bennettDelta n)) : 0 < Real.sin (Real.pi * t) := by
  have hδ := bennettDelta_pos hn
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hδ ht.1)) ?_
  calc Real.pi * t ≤ Real.pi * (1 - bennettDelta n) := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
    _ < Real.pi := by nlinarith [Real.pi_pos, hδ]

private lemma sin_pi_mul_pos_of_mem_half {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (bennettDelta n) (1 / 2 : ℝ)) : 0 < Real.sin (Real.pi * t) :=
  sin_pi_mul_pos_of_mem_Icc hn ⟨ht.1, ht.2.trans (by linarith [bennettDelta_lt_half hn])⟩

private lemma integral_inv_sin_pi_mul_le (n : ℕ) (hn : 2 ≤ n) :
    (∫ t in bennettDelta n..(1 / 2 : ℝ), 1 / Real.sin (Real.pi * t)) ≤
      (Real.log n + Real.log 4) / Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ_pos := bennettDelta_pos hn
  have hδ_lt_half := bennettDelta_lt_half hn
  have hsin_half_pos : ∀ t ∈ Set.Icc (bennettDelta n) (1 / 2 : ℝ),
      0 < Real.sin (Real.pi * t / 2) := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos (lt_of_lt_of_le hδ_pos ht.1)) (by norm_num))
      (by nlinarith [ht.2, Real.pi_pos])
  have hcos_half_pos : ∀ t ∈ Set.Icc (bennettDelta n) (1 / 2 : ℝ),
      0 < Real.cos (Real.pi * t / 2) := fun t ht ↦ by
    have hpos : 0 < Real.pi * t / 2 :=
      div_pos (mul_pos Real.pi_pos (lt_of_lt_of_le hδ_pos ht.1)) (by norm_num)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  let F : ℝ → ℝ :=
    fun t ↦ Real.pi⁻¹ * Real.log (Real.sin (Real.pi * t / 2) / Real.cos (Real.pi * t / 2))
  have hderiv : ∀ t ∈ Set.uIcc (bennettDelta n) (1 / 2 : ℝ),
      HasDerivAt F (1 / Real.sin (Real.pi * t)) t := by
    intro t ht; rw [Set.uIcc_of_le hδ_lt_half.le] at ht
    have hs := hsin_half_pos t ht; have hc := hcos_half_pos t ht
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / 2) (Real.pi / 2) t := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id t).const_mul (Real.pi / 2))
    have hds : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / 2))
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) t := (Real.hasDerivAt_sin _).comp t hlin
    have hdc : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x / 2))
        (-Real.sin (Real.pi * t / 2) * (Real.pi / 2)) t := (Real.hasDerivAt_cos _).comp t hlin
    have hdl := ((hds.div hdc hc.ne').log (div_ne_zero hs.ne' hc.ne')).const_mul Real.pi⁻¹
    simp only [Pi.div_apply] at hdl
    convert hdl using 1
    have hsin2 : Real.sin (Real.pi * t) =
        2 * Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * t / 2) := by
      have h2 : Real.pi * t = 2 * (Real.pi * t / 2) := by ring
      conv_lhs => rw [h2]; exact Real.sin_two_mul (Real.pi * t / 2)
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
    have hnum : (Real.cos (Real.pi * t / 2) * (Real.pi / 2)) * Real.cos (Real.pi * t / 2) -
        Real.sin (Real.pi * t / 2) * (-Real.sin (Real.pi * t / 2) * (Real.pi / 2)) =
        Real.pi / 2 := by
      calc _ = (Real.sin (Real.pi * t / 2) ^ 2 + Real.cos (Real.pi * t / 2) ^ 2) *
              (Real.pi / 2) := by ring
        _ = Real.pi / 2 := by rw [hpyth, one_mul]
    rw [hnum, hsin2]; field_simp [Real.pi_ne_zero, hs.ne', hc.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sin (Real.pi * t))
      volume (bennettDelta n) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ_lt_half.le]
    exact ContinuousOn.div continuousOn_const (by fun_prop)
      fun t ht ↦ (sin_pi_mul_pos_of_mem_half hn ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF_half : F (1 / 2) = 0 := by
    dsimp [F]; have harg : Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four, Real.cos_pi_div_four,
      div_self (by positivity), Real.log_one, mul_zero]
  rw [hF_half, zero_sub]
  have hδ_mem : bennettDelta n ∈ Set.Icc (bennettDelta n) (1 / 2 : ℝ) := ⟨le_rfl, hδ_lt_half.le⟩
  have hratio_pos :
      0 < Real.cos (Real.pi * bennettDelta n / 2) / Real.sin (Real.pi * bennettDelta n / 2) :=
    div_pos (hcos_half_pos _ hδ_mem) (hsin_half_pos _ hδ_mem)
  have hneg_log :
      -(Real.pi⁻¹ *
          Real.log (Real.sin (Real.pi * bennettDelta n / 2) /
            Real.cos (Real.pi * bennettDelta n / 2))) =
        Real.log (Real.cos (Real.pi * bennettDelta n / 2) /
          Real.sin (Real.pi * bennettDelta n / 2)) / Real.pi := by
    rw [mul_comm Real.pi⁻¹, neg_mul_eq_neg_mul,
      ← Real.log_inv (Real.sin (Real.pi * bennettDelta n / 2) /
        Real.cos (Real.pi * bennettDelta n / 2)),
      inv_div, ← div_eq_mul_inv]
  rw [hneg_log]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hratio_le :
      Real.cos (Real.pi * bennettDelta n / 2) / Real.sin (Real.pi * bennettDelta n / 2) ≤
        4 * (n : ℝ) := by
    have hjordan :
        2 / Real.pi * (Real.pi * bennettDelta n / 2) ≤ Real.sin (Real.pi * bennettDelta n / 2) :=
      Real.mul_le_sin (by positivity) (by nlinarith [hδ_lt_half, Real.pi_pos])
    have hsin_lb : 1 / (4 * (n : ℝ)) ≤ Real.sin (Real.pi * bennettDelta n / 2) := by
      have heq : 2 / Real.pi * (Real.pi * bennettDelta n / 2) = 1 / (4 * (n : ℝ)) := by
        dsimp [bennettDelta]; field_simp [Real.pi_ne_zero, hn_pos.ne']
      linarith
    calc Real.cos (Real.pi * bennettDelta n / 2) / Real.sin (Real.pi * bennettDelta n / 2) ≤
          1 / (1 / (4 * (n : ℝ))) :=
        div_le_div₀ zero_le_one (Real.cos_le_one _) (by positivity) hsin_lb
      _ = 4 * (n : ℝ) := by field_simp [hn_pos.ne']
  calc Real.log (Real.cos (Real.pi * bennettDelta n / 2) /
        Real.sin (Real.pi * bennettDelta n / 2)) ≤
        Real.log (4 * (n : ℝ)) := Real.log_le_log hratio_pos hratio_le
    _ = Real.log n + Real.log 4 := by rw [Real.log_mul (by norm_num) hn_pos.ne', add_comm]

private lemma integral_inv_sin_pi_mul_sq_le (n : ℕ) (hn : 2 ≤ n) :
    (∫ t in bennettDelta n..(1 / 2 : ℝ), 1 / Real.sin (Real.pi * t) ^ 2) ≤
      2 * (n : ℝ) / Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ_pos := bennettDelta_pos hn
  have hδ_lt_half := bennettDelta_lt_half hn
  let F : ℝ → ℝ := fun t ↦ -(Real.pi⁻¹ * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)))
  have hderiv : ∀ t ∈ Set.uIcc (bennettDelta n) (1 / 2 : ℝ),
      HasDerivAt F (1 / Real.sin (Real.pi * t) ^ 2) t := by
    intro t ht; rw [Set.uIcc_of_le hδ_lt_half.le] at ht
    have hs := sin_pi_mul_pos_of_mem_half hn ht
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi)
    have hdc : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
        (-Real.sin (Real.pi * t) * Real.pi) t := (Real.hasDerivAt_cos _).comp t hlin
    have hds : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
        (Real.cos (Real.pi * t) * Real.pi) t := (Real.hasDerivAt_sin _).comp t hlin
    have hdl := ((hdc.div hds hs.ne').const_mul Real.pi⁻¹).neg
    convert hdl using 1
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * t)
    have hnum : (-Real.sin (Real.pi * t) * Real.pi) * Real.sin (Real.pi * t) -
        Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi) = -Real.pi := by
      calc _ = -(Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) * Real.pi := by ring
        _ = -Real.pi := by rw [hpyth]; ring
    rw [hnum]; field_simp [Real.pi_ne_zero, hs.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sin (Real.pi * t) ^ 2)
      volume (bennettDelta n) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ_lt_half.le]
    exact ContinuousOn.div continuousOn_const
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (Real.pi * x)).pow 2).continuousOn
      fun t ht ↦ pow_ne_zero 2 (sin_pi_mul_pos_of_mem_half hn ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF_half : F (1 / 2) = 0 := by
    dsimp [F]; have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two, zero_div, mul_zero, neg_zero]
  rw [hF_half, zero_sub]; dsimp [F]; rw [neg_neg, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hjordan : 2 / Real.pi * (Real.pi * bennettDelta n) ≤ Real.sin (Real.pi * bennettDelta n) :=
    Real.mul_le_sin (by positivity) (by nlinarith [hδ_lt_half, Real.pi_pos])
  have hsin_lb : 1 / (2 * (n : ℝ)) ≤ Real.sin (Real.pi * bennettDelta n) := by
    have heq : 2 / Real.pi * (Real.pi * bennettDelta n) = 1 / (2 * (n : ℝ)) := by
      dsimp [bennettDelta]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
    linarith
  calc Real.cos (Real.pi * bennettDelta n) / Real.sin (Real.pi * bennettDelta n) ≤
        1 / (1 / (2 * (n : ℝ))) :=
      div_le_div₀ zero_le_one (Real.cos_le_one _) (by positivity) hsin_lb
    _ = 2 * (n : ℝ) := by field_simp [hn_pos.ne']

private lemma integral_symm_unit_interval {h : ℝ → ℝ} {δ : ℝ} (hh : ∀ t, h (1 - t) = h t)
    (h1 : IntervalIntegrable h volume δ (1 / 2))
    (h2 : IntervalIntegrable h volume (1 / 2) (1 - δ)) :
    (∫ t in δ..(1 - δ), h t) = 2 * ∫ t in δ..(1 / 2 : ℝ), h t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hcomp : (∫ t in (1 / 2 : ℝ)..(1 - δ), h t) = ∫ t in δ..(1 / 2 : ℝ), h t := by
    have hsub := intervalIntegral.integral_comp_sub_left h 1 (a := δ) (b := 1 / 2)
    simp_rw [hh] at hsub
    have h1_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1_half] at hsub; exact hsub.symm
  rw [hcomp]; ring

private lemma intervalIntegrable_left_half {h : ℝ → ℝ} {δ : ℝ} (hδ : δ < 1 / 2)
    (hh : IntervalIntegrable h volume δ (1 - δ)) : IntervalIntegrable h volume δ (1 / 2) :=
  hh.mono_set (by
    rw [Set.uIcc_of_le hδ.le, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith))

private lemma intervalIntegrable_right_half {h : ℝ → ℝ} {δ : ℝ} (hδ : δ < 1 / 2)
    (hh : IntervalIntegrable h volume δ (1 - δ)) : IntervalIntegrable h volume (1 / 2) (1 - δ) :=
  hh.mono_set (by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left hδ.le)

private lemma integral_norm_bennettKernel_le (n : ℕ) (hn : 2 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖bennettKernel n t‖) ≤ Real.log n / Real.pi + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set δ : ℝ := bennettDelta n
  have hδ_pos := bennettDelta_pos hn
  have hδ_lt_half := bennettDelta_lt_half hn
  have hcont_norm : Continuous (fun t : ℝ ↦ ‖bennettKernel n t‖) := by
    unfold bennettKernel; fun_prop
  have hint_0_δ : IntervalIntegrable (fun t ↦ ‖bennettKernel n t‖) volume 0 δ :=
    hcont_norm.intervalIntegrable 0 δ
  have hint_δ_1mδ : IntervalIntegrable (fun t ↦ ‖bennettKernel n t‖) volume δ (1 - δ) :=
    hcont_norm.intervalIntegrable δ (1 - δ)
  have hint_1mδ_1 : IntervalIntegrable (fun t ↦ ‖bennettKernel n t‖) volume (1 - δ) 1 :=
    hcont_norm.intervalIntegrable (1 - δ) 1
  have hsplit : (∫ t in (0 : ℝ)..1, ‖bennettKernel n t‖) =
      (∫ t in (0 : ℝ)..δ, ‖bennettKernel n t‖) +
        (∫ t in δ..(1 - δ), ‖bennettKernel n t‖) +
        (∫ t in (1 - δ)..1, ‖bennettKernel n t‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_0_δ.trans hint_δ_1mδ) hint_1mδ_1,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0_δ hint_δ_1mδ]
  have hδ_val : δ * (2 * (n : ℝ) + 1 / 2) = 1 / 2 + 1 / (8 * (n : ℝ)) := by
    dsimp [δ, bennettDelta]; field_simp [hn_pos.ne']; ring
  have hleft : (∫ t in (0 : ℝ)..δ, ‖bennettKernel n t‖) ≤ 1 / 2 + 1 / (8 * (n : ℝ)) := by
    calc (∫ t in (0 : ℝ)..δ, ‖bennettKernel n t‖) ≤
          ∫ _t in (0 : ℝ)..δ, (2 * (n : ℝ) + 1 / 2) :=
        intervalIntegral.integral_mono_on hδ_pos.le hint_0_δ intervalIntegrable_const fun t _ ↦
          norm_bennettKernel_le_two_mul_add_half n hn t
      _ = 2 * (δ * (n : ℝ)) + δ * 2⁻¹ := by simp
      _ = δ * (2 * (n : ℝ) + 1 / 2) := by ring
      _ = 1 / 2 + 1 / (8 * (n : ℝ)) := hδ_val
  have hright : (∫ t in (1 - δ)..1, ‖bennettKernel n t‖) ≤ 1 / 2 + 1 / (8 * (n : ℝ)) := by
    calc (∫ t in (1 - δ)..1, ‖bennettKernel n t‖) ≤
          ∫ _t in (1 - δ)..1, (2 * (n : ℝ) + 1 / 2) :=
        intervalIntegral.integral_mono_on (by linarith) hint_1mδ_1 intervalIntegrable_const
          fun t _ ↦ norm_bennettKernel_le_two_mul_add_half n hn t
      _ = 2 * ((1 - (1 - δ)) * (n : ℝ)) + (1 - (1 - δ)) * 2⁻¹ := by simp
      _ = δ * (2 * (n : ℝ) + 1 / 2) := by ring
      _ = 1 / 2 + 1 / (8 * (n : ℝ)) := hδ_val
  let g1 : ℝ → ℝ := fun t ↦ 1 / (2 * Real.sin (Real.pi * t))
  let g2 : ℝ → ℝ := fun t ↦ 1 / (4 * (n : ℝ) * Real.sin (Real.pi * t) ^ 2)
  have hδ_le_1mδ : δ ≤ 1 - δ := by linarith
  have hg1_int : IntervalIntegrable g1 volume δ (1 - δ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ_le_1mδ]
    exact ContinuousOn.div continuousOn_const (by fun_prop)
      fun t ht ↦ mul_ne_zero (by norm_num) (sin_pi_mul_pos_of_mem_Icc hn ht).ne'
  have hg2_int : IntervalIntegrable g2 volume δ (1 - δ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ_le_1mδ]
    exact ContinuousOn.div continuousOn_const
      (continuousOn_const.mul
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (Real.pi * x)).pow 2).continuousOn)
      fun t ht ↦ mul_ne_zero (by positivity)
        (pow_ne_zero 2 (sin_pi_mul_pos_of_mem_Icc hn ht).ne')
  have hmid_le : (∫ t in δ..(1 - δ), ‖bennettKernel n t‖) ≤
      (∫ t in δ..(1 - δ), g1 t) + (∫ t in δ..(1 - δ), g2 t) := by
    rw [← intervalIntegral.integral_add hg1_int hg2_int]
    refine intervalIntegral.integral_mono_on hδ_le_1mδ hint_δ_1mδ (hg1_int.add hg2_int)
      fun t ht ↦ norm_bennettKernel_le_trig n hn (lt_of_lt_of_le hδ_pos ht.1)
        (lt_of_le_of_lt ht.2 (by linarith))
  have hg1_val : (∫ t in δ..(1 - δ), g1 t) ≤ (Real.log n + Real.log 4) / Real.pi := by
    rw [integral_symm_unit_interval (fun t ↦ by
          dsimp [g1]; have hpi : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
          rw [hpi, Real.sin_pi_sub])
        (intervalIntegrable_left_half hδ_lt_half hg1_int)
        (intervalIntegrable_right_half hδ_lt_half hg1_int)]
    have hpull : (∫ t in δ..(1 / 2 : ℝ), g1 t) =
        (1 / 2 : ℝ) * ∫ t in δ..(1 / 2 : ℝ), 1 / Real.sin (Real.pi * t) := by
      have heq : ∀ t, g1 t = (1 / 2 : ℝ) * (1 / Real.sin (Real.pi * t)) := fun t ↦ by
        dsimp [g1]; ring
      simp_rw [heq, intervalIntegral.integral_const_mul]
    rw [hpull]; linarith [integral_inv_sin_pi_mul_le n hn]
  have hg2_val : (∫ t in δ..(1 - δ), g2 t) ≤ 1 / Real.pi := by
    rw [integral_symm_unit_interval (fun t ↦ by
          dsimp [g2]; have hpi : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
          rw [hpi, Real.sin_pi_sub])
        (intervalIntegrable_left_half hδ_lt_half hg2_int)
        (intervalIntegrable_right_half hδ_lt_half hg2_int)]
    have hpull : (∫ t in δ..(1 / 2 : ℝ), g2 t) =
        (1 / (4 * (n : ℝ))) * ∫ t in δ..(1 / 2 : ℝ), 1 / Real.sin (Real.pi * t) ^ 2 := by
      have heq : ∀ t, g2 t = (1 / (4 * (n : ℝ))) * (1 / Real.sin (Real.pi * t) ^ 2) :=
        fun t ↦ by dsimp [g2]; ring
      simp_rw [heq, intervalIntegral.integral_const_mul]
    rw [hpull]
    have h2 := integral_inv_sin_pi_mul_sq_le n hn
    calc 2 * ((1 / (4 * (n : ℝ))) * ∫ t in δ..(1 / 2 : ℝ), 1 / Real.sin (Real.pi * t) ^ 2) ≤
          2 * ((1 / (4 * (n : ℝ))) * (2 * (n : ℝ) / Real.pi)) := by gcongr
      _ = 1 / Real.pi := by field_simp [hn_pos.ne']; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlog4 := log_four_lt
  have hconst_bound :
      (1 / 2 + 1 / (8 * (n : ℝ))) + ((Real.log n + Real.log 4) / Real.pi + 1 / Real.pi) +
        (1 / 2 + 1 / (8 * (n : ℝ))) ≤ Real.log n / Real.pi + 2 := by
    have h1n : 1 / (4 * (n : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hfrac : (Real.log 4 + 1) / Real.pi ≤ (3 / 2 + 1) / 3 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hpi3.le
    have hrew : (1 / 2 + 1 / (8 * (n : ℝ))) + ((Real.log n + Real.log 4) / Real.pi + 1 / Real.pi) +
        (1 / 2 + 1 / (8 * (n : ℝ))) =
        Real.log n / Real.pi + (1 + 1 / (4 * (n : ℝ)) + (Real.log 4 + 1) / Real.pi) := by ring
    rw [hrew]; linarith
  linarith

/-- Bennett's complex measure lemma (`lem:B`, lines 427--444): for every $n \geq 1$, there is a
bounded measurable density $\nu : \mathbb{R} \to \mathbb{C}$ on $[0, 1)$ whose Fourier
coefficients satisfy $\hat{\nu}(\ell) = 1_{0 \leq \ell}$ for $|\ell| \leq n$ and whose dual norm
satisfies $\|\nu\| \leq \ln n / \pi + 2$. -/
theorem exists_bennett_measure (n : ℕ) (hn : 1 ≤ n) :
    ∃ ν : ℝ → ℂ, IsComplexMeasureDensity ν ∧
      (∀ l : ℤ, |l| ≤ (n : ℤ) → fourierCoeff ν l = if 0 ≤ l then 1 else 0) ∧
      measureDualNorm ν ≤ Real.log n / Real.pi + 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨bennettKernelOne, bennettKernelOne_spec⟩
  · have hdens := bennettKernel_isComplexMeasureDensity n hn2
    exact ⟨bennettKernel n, hdens, fourierCoeff_bennettKernel n hn2,
      (measureDualNorm_le_integral_norm hdens).trans (integral_norm_bennettKernel_le n hn2)⟩

private lemma intervalIntegrable_mul_exp_int {ν : ℝ → ℂ} (hν : IsComplexMeasureDensity ν) (m : ℤ) :
    IntervalIntegrable
      (fun t : ℝ ↦ ν t * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
      volume 0 1 := by
  obtain ⟨hν_meas, C, hC⟩ := hν
  have hexp_meas : Measurable
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) :=
    Continuous.measurable (by fun_prop)
  refine intervalIntegrable_of_measurable_bounded_Ico (hν_meas.mul hexp_meas) (C := C)
    fun t ht ↦ ?_
  rw [norm_mul]
  have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) =
      2 * Real.pi * Complex.I * (((m : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
  rw [harg, norm_exp_two_pi_I_mul_real, mul_one]; exact hC t ht

private lemma integral_mul_bilinearForm_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) {ν : ℝ → ℂ} (hν : IsComplexMeasureDensity ν)
    (c : ℂ) (α β : Fin n → ℤ) :
    (∫ t in (0 : ℝ)..1,
      ν t * bilinearForm M μ
        (fun j ↦ c * Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)))
        (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ)))) =
      ∑ j : Fin n, ∑ k : Fin n,
        (c * (M j k : ℂ) * ((μ (j, k)).toReal : ℂ)) * fourierCoeff ν (α j + β k) := by
  have hrew : ∀ t : ℝ,
      ν t * bilinearForm M μ
        (fun j ↦ c * Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)))
        (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) =
      ∑ j : Fin n, ∑ k : Fin n,
        (c * (M j k : ℂ) * ((μ (j, k)).toReal : ℂ)) *
          (ν t * Complex.exp (2 * Real.pi * Complex.I * ((α j + β k : ℤ) : ℂ) * (t : ℂ))) := by
    intro t; rw [bilinearForm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((α j + β k : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ν t * ((M j k : ℂ) * ((μ (j, k)).toReal : ℂ) *
          (c * Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) =
          (c * (M j k : ℂ) * ((μ (j, k)).toReal : ℂ)) *
            (ν t * (Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hrew]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, fourierCoeff_def]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ by ring
    · intro k _; exact (intervalIntegrable_mul_exp_int hν (α j + β k)).const_mul _
  · intro j _
    exact intervalIntegrable_finset_sum fun k _ ↦
      (intervalIntegrable_mul_exp_int hν (α j + β k)).const_mul _

private lemma half_le_norm_integral_bilinearForm_toeplitz {n : ℕ} (hn : 1 ≤ n)
    (μ : PMF (Fin n × Fin n)) {ν : ℝ → ℂ} (hν : IsComplexMeasureDensity ν)
    (hν_hat : ∀ l : ℤ, |l| ≤ (n : ℤ) → fourierCoeff ν l = if 0 ≤ l then 1 else 0) :
    ∃ x y : ℝ → Fin n → ℂ,
      Continuous (fun t ↦ bilinearForm (greaterThanToeplitz n) μ (x t) (y t)) ∧
      (∀ t : ℝ, IsUnitLInf (x t) ∧ IsUnitLInf (y t)) ∧
      (1 / 2 : ℝ) ≤
        ‖∫ t in (0 : ℝ)..1, ν t * bilinearForm (greaterThanToeplitz n) μ (x t) (y t)‖ := by
  have : NeZero n := ⟨by omega⟩
  have hsum_one : ∑ j : Fin n, ∑ k : Fin n, (μ (j, k)).toReal = 1 := by
    rw [← Fintype.sum_prod_type']
    have htsum : ∑ a : Fin n × Fin n, μ a = 1 := by simpa [tsum_fintype] using PMF.tsum_coe μ
    have hreal : (∑ a : Fin n × Fin n, μ a).toReal = 1 := by rw [htsum, ENNReal.toReal_one]
    rw [← hreal, ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top μ a]
  let p_ge : ℝ := ∑ j : Fin n, ∑ k : Fin n, if k.1 ≤ j.1 then (μ (j, k)).toReal else 0
  let p_lt : ℝ := ∑ j : Fin n, ∑ k : Fin n, if ¬(k.1 ≤ j.1) then (μ (j, k)).toReal else 0
  have hp_sum : p_ge + p_lt = 1 := by
    dsimp [p_ge, p_lt]; rw [← Finset.sum_add_distrib]
    have hinner : ∀ j : Fin n,
        (∑ k : Fin n, if k.1 ≤ j.1 then (μ (j, k)).toReal else 0) +
          (∑ k : Fin n, if ¬(k.1 ≤ j.1) then (μ (j, k)).toReal else 0) =
          ∑ k : Fin n, (μ (j, k)).toReal := fun j ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
    simp_rw [hinner]; exact hsum_one
  have hunit : ∀ (c : ℂ) (hc : ‖c‖ = 1) (γ : Fin n → ℤ) (t : ℝ),
      IsUnitLInf (fun i ↦ c * Complex.exp (2 * Real.pi * Complex.I * (γ i : ℂ) * (t : ℂ))) := by
    intro c hc γ t
    refine (isUnitLInf_iff _).mpr ⟨fun i ↦ ?_, ⟨0, ?_⟩⟩
    · have harg : 2 * Real.pi * Complex.I * (γ i : ℂ) * (t : ℂ) =
          2 * Real.pi * Complex.I * (((γ i : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, hc, one_mul, harg, norm_exp_two_pi_I_mul_real]
    · have harg : 2 * Real.pi * Complex.I * (γ 0 : ℂ) * (t : ℂ) =
          2 * Real.pi * Complex.I * (((γ 0 : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, hc, one_mul, harg, norm_exp_two_pi_I_mul_real]
  by_cases hp : (1 / 2 : ℝ) ≤ p_ge
  · let α : Fin n → ℤ := fun j ↦ (j.1 : ℤ)
    let β : Fin n → ℤ := fun k ↦ -(k.1 : ℤ)
    refine ⟨fun t j ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)),
      fun t k ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ)),
      by simp only [bilinearForm_apply]; fun_prop,
      fun t ↦ ⟨hunit 1 norm_one α t, hunit 1 norm_one β t⟩, ?_⟩
    have hid : (p_ge : ℂ) =
        ∫ t in (0 : ℝ)..1, ν t * bilinearForm (greaterThanToeplitz n) μ
          (fun j ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)))
          (fun k ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) := by
      have hsimp : ∀ t,
          (fun k ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) =
          (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) := fun _ ↦ by
        ext k; ring
      simp_rw [hsimp]; rw [integral_mul_bilinearForm_exp (greaterThanToeplitz n) μ hν 1 α β]
      dsimp [p_ge, α, β]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hj := j.2; have hk := k.2
      rw [hν_hat _ (abs_le.mpr ⟨by omega, by omega⟩), greaterThanToeplitz_apply]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · simp
    rw [← hid, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hp
  · have hp_lt : (1 / 2 : ℝ) ≤ p_lt := by linarith
    let α : Fin n → ℤ := fun j ↦ -((j.1 : ℤ) + 1)
    let β : Fin n → ℤ := fun k ↦ (k.1 : ℤ)
    refine ⟨fun t j ↦ (-1) * Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)),
      fun t k ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ)),
      by simp only [bilinearForm_apply]; fun_prop,
      fun t ↦ ⟨hunit (-1) (by simp) α t, hunit 1 norm_one β t⟩, ?_⟩
    have hid : (p_lt : ℂ) =
        ∫ t in (0 : ℝ)..1, ν t * bilinearForm (greaterThanToeplitz n) μ
          (fun j ↦ (-1) * Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (t : ℂ)))
          (fun k ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) := by
      have hsimp : ∀ t,
          (fun k ↦ 1 * Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) =
          (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (β k : ℂ) * (t : ℂ))) := fun _ ↦ by
        ext k; ring
      simp_rw [hsimp]; rw [integral_mul_bilinearForm_exp (greaterThanToeplitz n) μ hν (-1) α β]
      dsimp [p_lt, α, β]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hj := j.2; have hk := k.2
      rw [hν_hat _ (abs_le.mpr ⟨by omega, by omega⟩), greaterThanToeplitz_apply]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · omega
    rw [← hid, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hp_lt

/-- Section 2 lower bound for the Toeplitz greater-than matrix (`greater_than_discrepancy_2.tex`,
lines 458--470): for all $n \geq 1$,
$\mathrm{disc}(G^{\mathrm{toep}}_n) \geq \frac{\pi}{2(\ln n + 2\pi)}$. -/
theorem matrixDiscrepancy_greaterThanToeplitz_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.pi / (2 * (Real.log n + 2 * Real.pi)) ≤ matrixDiscrepancy (greaterThanToeplitz n) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hden_pos : 0 < Real.log n + 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨ν, hν, hν_hat, hν_norm⟩ := exists_bennett_measure n hn
  refine le_matrixDiscrepancy_of_forall_pmf fun μ ↦ ?_
  obtain ⟨x, y, hf_cont, hxy_unit, hhalf⟩ :=
    half_le_norm_integral_bilinearForm_toeplitz hn μ hν hν_hat
  let f : ℝ → ℂ := fun t ↦ bilinearForm (greaterThanToeplitz n) μ (x t) (y t)
  set D : ℝ := matrixDiscrepancyWrt (greaterThanToeplitz n) μ
  have hf_le_D : ∀ t : ℝ, ‖f t‖ ≤ D := fun t ↦
    norm_bilinearForm_le_matrixDiscrepancyWrt
      (greaterThanToeplitz n) μ (hxy_unit t).1 (hxy_unit t).2
  have hD_nonneg : 0 ≤ D := matrixDiscrepancyWrt_nonneg (greaterThanToeplitz n) μ
  have hD_pos : 0 < D := by
    by_contra hD0
    have hD_eq : D = 0 := le_antisymm (not_lt.mp hD0) hD_nonneg
    have hf0 : ∀ t : ℝ, f t = 0 := fun t ↦ norm_le_zero_iff.mp (hD_eq ▸ hf_le_D t)
    have hint0 : (∫ t in (0 : ℝ)..1, ν t * f t) = 0 := by simp [hf0]
    rw [hint0, norm_zero] at hhalf; linarith
  let g : ℝ → ℂ := fun t ↦ ((D⁻¹ : ℝ) : ℂ) * f t
  have hg1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g t‖ ≤ 1 := fun t _ ↦ by
    dsimp [g]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_pos),
      inv_mul_le_iff₀ hD_pos, mul_one]; exact hf_le_D t
  have hdual : D⁻¹ * (1 / 2) ≤ measureDualNorm ν := by
    calc D⁻¹ * (1 / 2) ≤ D⁻¹ * ‖∫ t in (0 : ℝ)..1, ν t * f t‖ :=
          mul_le_mul_of_nonneg_left hhalf (inv_nonneg.mpr hD_pos.le)
      _ = ‖∫ t in (0 : ℝ)..1, ν t * g t‖ := by
        have hpull : (∫ t in (0 : ℝ)..1, ν t * g t) =
            ((D⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, ν t * f t := by
          have hrew : ∀ t : ℝ, ν t * g t = ((D⁻¹ : ℝ) : ℂ) * (ν t * f t) := fun t ↦ by
            dsimp [g]; ring
          simp_rw [hrew, intervalIntegral.integral_const_mul]
        rw [hpull, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_pos)]
      _ ≤ measureDualNorm ν :=
        norm_integral_mul_le_measureDualNorm hν (measurable_const.mul hf_cont.measurable) hg1
  have hcomb : D⁻¹ * (1 / 2) ≤ (Real.log n + 2 * Real.pi) / Real.pi := by
    have hrew : Real.log n / Real.pi + 2 = (Real.log n + 2 * Real.pi) / Real.pi := by
      field_simp [Real.pi_ne_zero]
    linarith [hdual, hν_norm]
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * Real.pi * D)
  have hleft_eq : 2 * Real.pi * D * (D⁻¹ * (1 / 2)) = Real.pi := by field_simp [hD_pos.ne']
  have hright_eq : 2 * Real.pi * D * ((Real.log n + 2 * Real.pi) / Real.pi) =
      2 * (Real.log n + 2 * Real.pi) * D := by field_simp [Real.pi_ne_zero]
  linarith

/-- Section 2 lower bound for the Hankel greater-than matrix (`greater_than_discrepancy_2.tex`,
lines 458--470): for all $n \geq 1$,
$\mathrm{disc}(G_n) \geq \frac{\pi}{2(\ln n + 2\pi)}$. -/
theorem matrixDiscrepancy_greaterThanHankel_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.pi / (2 * (Real.log n + 2 * Real.pi)) ≤ matrixDiscrepancy (greaterThanHankel n) := by
  rw [← matrixDiscrepancy_greaterThanToeplitz_eq]
  exact matrixDiscrepancy_greaterThanToeplitz_ge n hn

end Papers.arxiv_2309_08703
