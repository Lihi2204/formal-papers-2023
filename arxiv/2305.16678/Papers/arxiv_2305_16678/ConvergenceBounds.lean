module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prit Pritam Paikaray, Sanghamitra Beuria,
   Nigam Chandra Parida, "Numerical Approximation of Stochastic Volterra-Fredholm Integral
   Equation using Walsh Function", arXiv:2305.16678, https://arxiv.org/abs/2305.16678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16678.ErrorBounds
public import Papers.arxiv_2305_16678.LinearSystem

import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 5 Convergence Helpers: Integral, Itô Isometry, and Measurability Bounds

This module provides modular measurability, Itô-isometry slice, and deterministic/stochastic
Fredholm–Volterra kernel error bounds used by `Convergence.lean` to prove Theorem 5.3
(`main.tex:331-485`) of Paikaray, Beuria, and Parida (`arXiv:2305.16678`), strictly inside
`namespace Papers.arxiv_2305_16678`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix Set TauCeti TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2305_16678

/-! ### Algebraic, 2D Walsh, and Measurability Helpers -/

lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 7 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d),
    sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

lemma kernel_mul_error_sq_le {K K_m x x_m L ρ σ h : ℝ}
    (hK_err : |K - K_m| ≤ Real.sqrt 2 * L * h)
    (hK_bd : |K| ≤ ρ) (hx_bd : |x| ≤ σ)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hh : 0 ≤ h) :
    (K * x - K_m * x_m) ^ 2 ≤
      2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
        2 * (ρ + Real.sqrt 2 * L * h) ^ 2 * (x - x_m) ^ 2 := by
  have h1 : |K * x - K_m * x_m| ≤
      Real.sqrt 2 * L * h * σ + (ρ + Real.sqrt 2 * L * h) * |x - x_m| := by
    calc |K * x - K_m * x_m|
        = |K * (x - x_m) + (K - K_m) * x - (K - K_m) * (x - x_m)| := by ring_nf
      _ ≤ |K * (x - x_m) + (K - K_m) * x| + |(K - K_m) * (x - x_m)| := abs_sub _ _
      _ ≤ |K * (x - x_m)| + |(K - K_m) * x| + |(K - K_m) * (x - x_m)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |K| * |x - x_m| + |K - K_m| * |x| + |K - K_m| * |x - x_m| := by simp [abs_mul]
      _ ≤ ρ * |x - x_m| + (Real.sqrt 2 * L * h) * σ + (Real.sqrt 2 * L * h) * |x - x_m| := by
          gcongr
      _ = Real.sqrt 2 * L * h * σ + (ρ + Real.sqrt 2 * L * h) * |x - x_m| := by ring
  have h2 : (K * x - K_m * x_m) ^ 2 ≤
      (Real.sqrt 2 * L * h * σ + (ρ + Real.sqrt 2 * L * h) * |x - x_m|) ^ 2 := by
    have hnonneg : 0 ≤ Real.sqrt 2 * L * h * σ + (ρ + Real.sqrt 2 * L * h) * |x - x_m| :=
      by positivity
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
  nlinarith [sq_nonneg (Real.sqrt 2 * L * h * σ - (ρ + Real.sqrt 2 * L * h) * |x - x_m|),
    sq_abs (x - x_m)]

lemma abs_walshApprox2D_le {K : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hK_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |K s t| ≤ ρ)
    (hK_inner : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ K s t) volume 0 1)
    (m : ℕ) (x y : ℝ) :
    |walshApprox2D m K x y| ≤ (m : ℝ) ^ 2 * ρ := by
  have hcoeff : ∀ i j : ℕ, |walshCoeff2D K i j| ≤ ρ := fun i j ↦ by
    rw [walshCoeff2D_def]
    have hinner : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..1, K s t * walsh i s * walsh j t| ≤ ρ :=
      fun s hs ↦ by
        have hint : IntervalIntegrable (fun t ↦ K s t * walsh i s * walsh j t) volume 0 1 := by
          have : (fun t ↦ K s t * walsh i s * walsh j t) =
              fun t ↦ (K s t * walsh i s) * walsh j t := rfl
          rw [this]
          exact intervalIntegrable_mul_walsh ((hK_inner s hs).mul_const _) j
        have hnorm : |∫ t in (0 : ℝ)..1, K s t * walsh i s * walsh j t| ≤
            ∫ t in (0 : ℝ)..1, |K s t * walsh i s * walsh j t| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
            (f := fun t ↦ K s t * walsh i s * walsh j t) (by norm_num : (0 : ℝ) ≤ 1)
        have hpt : ∀ t ∈ Icc (0 : ℝ) 1, |K s t * walsh i s * walsh j t| ≤ ρ := fun t ht ↦ by
          rw [abs_mul, abs_mul]
          calc |K s t| * |walsh i s| * |walsh j t|
              ≤ ρ * 1 * 1 := by
                gcongr
                · exact hK_bd s hs t ht
                · exact abs_walsh_le_one i s
                · exact abs_walsh_le_one j t
            _ = ρ := by ring
        have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          hint.abs intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
        exact hnorm.trans hmono
    have houter_norm : |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, K s t * walsh i s * walsh j t| ≤
        ∫ s in (0 : ℝ)..1, |∫ t in (0 : ℝ)..1, K s t * walsh i s * walsh j t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ ∫ t in (0 : ℝ)..1, K s t * walsh i s * walsh j t)
        (by norm_num : (0 : ℝ) ≤ 1)
    by_cases houter_int : IntervalIntegrable
        (fun s ↦ ∫ t in (0 : ℝ)..1, K s t * walsh i s * walsh j t) volume 0 1
    · have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        houter_int.abs intervalIntegrable_const hinner
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
      exact houter_norm.trans hmono
    · rw [intervalIntegral.integral_undef houter_int, abs_zero]
      exact hρ
  rw [walshApprox2D_def]
  calc |∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, walshCoeff2D K i j * walsh i x * walsh j y|
      ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          |walshCoeff2D K i j * walsh i x * walsh j y| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range m, ρ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        calc |walshCoeff2D K i j| * |walsh i x| * |walsh j y|
            ≤ ρ * 1 * 1 := by
              gcongr
              · exact hcoeff i j
              · exact abs_walsh_le_one i x
              · exact abs_walsh_le_one j y
          _ = ρ := by ring
    _ = (m : ℝ) ^ 2 * ρ := by simp [sq]; ring

lemma stronglyMeasurable_walshCoeff2D {Ω : Type*} [MeasurableSpace Ω]
    {K : ℝ → ℝ → Ω → ℝ}
    (hK : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ K p.1 p.2.1 p.2.2)) (i j : ℕ) :
    StronglyMeasurable (fun ω ↦ walshCoeff2D (fun u v ↦ K u v ω) i j) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let F_in : ℝ → ℝ × Ω → ℝ := fun v p ↦ K p.1 v p.2 * walsh i p.1 * walsh j v
  have hF_in : StronglyMeasurable (Function.uncurry F_in) := by
    have hK' : StronglyMeasurable (fun q : ℝ × ℝ × Ω ↦ K q.2.1 q.1 q.2.2) :=
      hK.comp_measurable ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    exact (hK'.mul ((measurable_walsh i).comp (measurable_fst.comp measurable_snd)
      |>.stronglyMeasurable)).mul
      ((measurable_walsh j).comp measurable_fst).stronglyMeasurable
  let G_in : ℝ → Ω → ℝ := fun s ω ↦ ∫ v in Ioc (0 : ℝ) 1, K s v ω * walsh i s * walsh j v
  have hG_in : StronglyMeasurable (Function.uncurry G_in) :=
    hF_in.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) 1))
  have houter := hG_in.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) 1))
  have h_eq : (fun ω ↦ walshCoeff2D (fun u v ↦ K u v ω) i j) =
      fun ω ↦ ∫ s in Ioc (0 : ℝ) 1, G_in s ω := by
    ext ω
    simp only [walshCoeff2D_def, G_in,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [h_eq]
  exact houter

lemma stronglyMeasurable_walshApprox2DProc {Ω : Type*} [MeasurableSpace Ω]
    {K : ℝ → ℝ → Ω → ℝ}
    (hK : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ K p.1 p.2.1 p.2.2))
    (m : ℕ) (t : ℝ) :
    StronglyMeasurable (fun p : ℝ × Ω ↦ walshApprox2DProc m K p.1 t p.2) := by
  have hfun : (fun p : ℝ × Ω ↦ walshApprox2DProc m K p.1 t p.2) =
      fun p ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        walshCoeff2D (fun u v ↦ K u v p.2) i j * walsh i p.1 * walsh j t := by
    ext ⟨s, ω⟩; simp [walshApprox2DProc_apply, walshApprox2D_def]
  rw [hfun]
  refine (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_).stronglyMeasurable
  have hc : Measurable (fun p : ℝ × Ω ↦ walshCoeff2D (fun u v ↦ K u v p.2) i j) :=
    (stronglyMeasurable_walshCoeff2D hK i j).measurable.comp measurable_snd
  have hwi : Measurable (fun p : ℝ × Ω ↦ walsh i p.1) :=
    (measurable_walsh i).comp measurable_fst
  exact (hc.mul hwi).mul measurable_const

lemma stronglyMeasurable_walshApprox2D_slice (k : ℝ → ℝ → ℝ) (m : ℕ) (t : ℝ) :
    StronglyMeasurable (fun s : ℝ ↦ walshApprox2D m k s t) := by
  have hfun : (fun s : ℝ ↦ walshApprox2D m k s t) =
      fun s ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        walshCoeff2D k i j * walsh i s * walsh j t := by
    ext s; simp [walshApprox2D_def]
  rw [hfun]
  refine (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_).stronglyMeasurable
  exact (measurable_const.mul (measurable_walsh i)).mul measurable_const

lemma intervalIntegrable_of_integrableOn_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_meas : StronglyMeasurable f)
    (hf_sq : IntegrableOn (fun s ↦ f s ^ 2) (Ioo a b) volume) :
    IntervalIntegrable f volume a b := by
  have hfin : volume (Ioo a b) < ⊤ := by simp
  have hIoo : IntegrableOn f (Ioo a b) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).add hf_sq).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f s| - 1), sq_abs (f s)]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm)

lemma ae_not_dyadic_volume (k : ℕ) :
    ∀ᵐ s : ℝ ∂volume, 0 ≤ s → s < 1 →
      ∃ a : ℕ, a < 2 ^ k ∧ s ∈ Ioo ((a : ℝ) / ((2 ^ k : ℕ) : ℝ))
        (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  have hgt0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    rw [ae_iff]; simp
  have hne : ∀ᵐ s : ℝ ∂volume, ∀ r : ℕ, s ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    rw [ae_all_iff]; intro r; rw [ae_iff]; simp
  filter_upwards [hgt0, hne] with s hs0 hs_ne hs_nn hs_lt1
  have hpow : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have ha_lt : ⌊s * ((2 ^ k : ℕ) : ℝ)⌋₊ < 2 ^ k :=
    (Nat.floor_lt (mul_nonneg hs_nn hpow.le)).mpr (by nlinarith [hs_lt1])
  refine ⟨⌊s * ((2 ^ k : ℕ) : ℝ)⌋₊, ha_lt, ?_, ?_⟩
  · have hle : (⌊s * ((2 ^ k : ℕ) : ℝ)⌋₊ : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ s :=
      (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hs_nn hpow.le))
    exact lt_of_le_of_ne hle (hs_ne _).symm
  · rw [lt_div_iff₀ hpow, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (s * ((2 ^ k : ℕ) : ℝ))

/-! ### Time Measure Null-Set and Itô Isometry Slice Bounds -/

private lemma timeMeasure_singleton_eq_zero {T x : ℝ≥0} :
    timeMeasure T ({x} : Set ℝ≥0) = 0 := by
  have hpre : NNReal.toReal ⁻¹' ({(x : ℝ)} : Set ℝ) = ({x} : Set ℝ≥0) := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, NNReal.coe_inj]
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ {(x : ℝ)}) (map_coe_timeMeasure T)
  rw [Measure.map_apply NNReal.continuous_coe.measurable (MeasurableSet.singleton _), hpre] at hmap
  rw [hmap, Measure.restrict_apply (MeasurableSet.singleton _)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma ae_not_dyadic_timeMeasure (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T),
      0 < (s : ℝ) ∧ ∀ r : ℕ, (s : ℝ) ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  have hgt0 : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), 0 < (s : ℝ) := by
    have h0 := timeMeasure_singleton_eq_zero (T := T) (x := 0)
    rw [ae_iff]; convert h0 using 2; ext s
    simp only [Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext (le_antisymm h s.2), fun h ↦ h ▸ le_rfl⟩
  have hfin : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T),
      ∀ r : ℕ, (s : ℝ) ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    rw [ae_all_iff]; intro r
    by_cases hr_nonneg : 0 ≤ (r : ℝ) / ((2 ^ k : ℕ) : ℝ)
    · set x : ℝ≥0 := ⟨(r : ℝ) / ((2 ^ k : ℕ) : ℝ), hr_nonneg⟩
      have hx := timeMeasure_singleton_eq_zero (T := T) (x := x)
      rw [ae_iff]; convert hx using 2; ext s
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    · refine Filter.Eventually.of_forall fun s h ↦ hr_nonneg (h ▸ s.2)
  exact hgt0.and hfin

private lemma ae_lt_timeMeasure (T : ℝ≥0) :
    ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), (s : ℝ) < (T : ℝ) := by
  have ht_eq : timeMeasure T ({T} : Set ℝ≥0) = 0 := timeMeasure_singleton_eq_zero
  have hle : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), (s : ℝ) ≤ (T : ℝ) := by
    have h_mem : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), s ∈ Set.Iic T := by
      rw [ae_iff]
      have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Set.Iic (T : ℝ))ᶜ) (map_coe_timeMeasure T)
      rw [Measure.map_apply NNReal.continuous_coe.measurable (measurableSet_Iic.compl)] at hmap
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' (Set.Iic (T : ℝ))ᶜ = (Set.Iic T)ᶜ := by
        ext s; simp
      rw [hpre, Measure.restrict_apply (measurableSet_Iic.compl)] at hmap
      have hnull : (Set.Iic (T : ℝ))ᶜ ∩ Set.Ioc 0 (T : ℝ) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iic, not_le,
          Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 _; exact hx1
      rw [hnull, measure_empty] at hmap
      convert hmap using 2
    filter_upwards [h_mem] with s hs; exact NNReal.coe_le_coe.mpr hs
  have hne : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), s ≠ T := by
    rw [ae_iff]; convert ht_eq using 2; ext s; simp
  filter_upwards [hle, hne] with s hs_le hs_ne
  exact lt_of_le_of_ne hs_le (fun heq ↦ hs_ne (Subtype.ext heq))

lemma itoIntegral_sq_le_of_slice_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    {k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {A B_coeff : ℝ} (hA : 0 ≤ A)
    {diffSq : ℝ → Ω → ℝ}
    (hdiff_int_P : ∀ s ∈ Ico (0 : ℝ) 1, Integrable (fun ω ↦ diffSq s ω) P)
    (hdiff_int_Ioo : Integrable (fun s : ℝ ↦ ∫ ω, diffSq s ω ∂P) (volume.restrict (Ioo 0 1)))
    (hbd_slice : ∀ s : ℝ≥0, 0 < (s : ℝ) → (s : ℝ) < t →
      (∃ a : ℕ, a < 2 ^ k ∧ (s : ℝ) ∈ Ioo ((a : ℝ) / ((2 ^ k : ℕ) : ℝ))
        (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) →
      ∀ᵐ ω ∂P, (H s ω) ^ 2 ≤ A + B_coeff * diffSq (s : ℝ) ω) :
    ∫ ω, (hB.itoIntegral H ⟨t, ht0.le⟩ ω) ^ 2 ∂P ≤
      A + B_coeff * ∫ s in Ioo (0 : ℝ) t, ∫ ω, diffSq s ω ∂P := by
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  set T : ℝ≥0 := ⟨t, ht0.le⟩
  have : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure_univ]⟩
  rw [hB.integral_sq_itoIntegral hc hH T]
  have hint_H : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure T).prod P) := by
    have h1 : Integrable (fun x : ℝ≥0 × Ω ↦ Function.uncurry H x ^ 2)
        ((timeMeasure T).prod P) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hH.memLp_timeMeasure T).integrable_sq
    exact h1
  rw [integral_prod _ hint_H]
  have hH_ae_int : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), Integrable (fun ω ↦ (H s ω) ^ 2) P :=
    (integrable_prod_iff hint_H.aestronglyMeasurable).mp hint_H |>.1
  have hdiff_Ioc_t : Integrable (fun s : ℝ ↦ ∫ ω, diffSq s ω ∂P)
      (volume.restrict (Ioc 0 t)) := by
    have hIoo_on : IntegrableOn (fun s : ℝ ↦ ∫ ω, diffSq s ω ∂P) (Ioo 0 1) volume :=
      hdiff_int_Ioo
    have hIoc1 : Integrable (fun s : ℝ ↦ ∫ ω, diffSq s ω ∂P) (volume.restrict (Ioc 0 1)) :=
      hIoo_on.congr_set_ae Ioo_ae_eq_Ioc.symm
    exact hIoc1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht1.le) le_rfl)
  have hdiff_tm : Integrable (fun s : ℝ≥0 ↦ ∫ ω, diffSq (s : ℝ) ω ∂P) (timeMeasure T) := by
    have hcomp : (fun s : ℝ≥0 ↦ ∫ ω, diffSq (s : ℝ) ω ∂P) =
        (fun s : ℝ ↦ ∫ ω, diffSq s ω ∂P) ∘ ((↑) : ℝ≥0 → ℝ) := rfl
    rw [hcomp, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
      map_coe_timeMeasure]
    exact hdiff_Ioc_t
  have hΦ_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, (H s ω) ^ 2 ∂P) (timeMeasure T) :=
    hint_H.integral_prod_left
  have hΨ_int : Integrable (fun s : ℝ≥0 ↦ A + B_coeff * ∫ ω, diffSq (s : ℝ) ω ∂P)
      (timeMeasure T) :=
    (integrable_const A).add (hdiff_tm.const_mul B_coeff)
  have hle_tm : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T),
      ∫ ω, (H s ω) ^ 2 ∂P ≤ A + B_coeff * ∫ ω, diffSq (s : ℝ) ω ∂P := by
    filter_upwards [hH_ae_int, ae_lt_timeMeasure T, ae_not_dyadic_timeMeasure k T]
      with s hs_int hs_lt ⟨hs_pos, hs_ne⟩
    have hs_lt1 : (s : ℝ) < 1 := lt_trans hs_lt ht1
    have hpow : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    set a : ℕ := ⌊(s : ℝ) * ((2 ^ k : ℕ) : ℝ)⌋₊
    have ha_lt : a < 2 ^ k := (Nat.floor_lt (mul_nonneg hs_pos.le hpow.le)).mpr (by
      nlinarith [hs_lt1])
    have hs_Ioo : (s : ℝ) ∈ Ioo ((a : ℝ) / ((2 ^ k : ℕ) : ℝ))
        (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
      constructor
      · have hle : (a : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (s : ℝ) :=
          (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hs_pos.le hpow.le))
        exact lt_of_le_of_ne hle (hs_ne a).symm
      · rw [lt_div_iff₀ hpow, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one ((s : ℝ) * ((2 ^ k : ℕ) : ℝ))
    have hdiff_s := hdiff_int_P (s : ℝ) ⟨s.2, hs_lt1⟩
    have hrhs_P : Integrable (fun ω ↦ A + B_coeff * diffSq (s : ℝ) ω) P :=
      (integrable_const A).add (hdiff_s.const_mul B_coeff)
    have hmono_P := integral_mono_ae hs_int hrhs_P
      (hbd_slice s hs_pos hs_lt ⟨a, ha_lt, hs_Ioo⟩)
    rw [integral_add (integrable_const A) (hdiff_s.const_mul B_coeff), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hmono_P
    exact hmono_P
  have hmono_tm := integral_mono_ae hΦ_int hΨ_int hle_tm
  rw [integral_add (integrable_const A) (hdiff_tm.const_mul B_coeff), integral_const,
    integral_const_mul, smul_eq_mul] at hmono_tm
  have htm_real : (timeMeasure T).real Set.univ = t := by
    rw [Measure.real, timeMeasure_univ T, ENNReal.coe_toReal]
    rfl
  have hdiff_eq : ∫ s : ℝ≥0, ∫ ω, diffSq (s : ℝ) ω ∂P ∂(timeMeasure T) =
      ∫ s in Ioo (0 : ℝ) t, ∫ ω, diffSq s ω ∂P := by
    have hmap_int : ∫ s : ℝ, ∫ ω, diffSq s ω ∂P ∂(Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T)) =
        ∫ s : ℝ≥0, ∫ ω, diffSq (s : ℝ) ω ∂P ∂(timeMeasure T) :=
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map _
    rw [map_coe_timeMeasure] at hmap_int
    exact hmap_int.symm.trans integral_Ioc_eq_integral_Ioo
  rw [htm_real, hdiff_eq] at hmono_tm
  have htA : t * A ≤ A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1.le hA
  exact hmono_tm.trans (add_le_add htA le_rfl)

/-! ### Pathwise Fredholm and Volterra Kernel Integral Error Bounds -/

lemma fredholm_integral_error_sq_le {α β t : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (ht_Ico : t ∈ Ico (0 : ℝ) 1) {k_idx j : ℕ} (hj : j < 2 ^ k_idx)
    (ht_Ioo : t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ))
      (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)))
    {k : ℝ → ℝ → ℝ} {x x_m : ℝ → ℝ} {L ρ σ : ℝ}
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hk_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k s t' - k u v| ≤ L * Real.sqrt ((s - u) ^ 2 + (t' - v) ^ 2))
    (hk_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |k s t'| ≤ ρ)
    (hx_bd : ∀ s ∈ Icc (0 : ℝ) 1, |x s| ≤ σ)
    (hk_s : StronglyMeasurable (fun s ↦ k s t))
    (hx_s : StronglyMeasurable x) (hxm_s : StronglyMeasurable x_m)
    (hxm_int01 : IntervalIntegrable x_m volume 0 1)
    (hdiff_01 : IntegrableOn (fun s ↦ (x s - x_m s) ^ 2) (Ioo (0 : ℝ) 1) volume) :
    let h : ℝ := ((2 ^ k_idx : ℕ) : ℝ)⁻¹
    IntervalIntegrable (fun s ↦ k s t * x s) volume α β ∧
    IntervalIntegrable (fun s ↦ walshApprox2D (2 ^ k_idx) k s t * x_m s) volume α β ∧
    (∫ s in α..β, (k s t * x s - walshApprox2D (2 ^ k_idx) k s t * x_m s)) ^ 2 ≤
      2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
        2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
          ∫ s in Ioo α β, (x s - x_m s) ^ 2 := by
  intro h
  have hh : 0 ≤ h := by positivity
  have hkx_int_ab : IntervalIntegrable (fun s ↦ k s t * x s) volume α β := by
    have h01 : IntervalIntegrable (fun s ↦ k s t * x s) volume 0 1 := by
      refine ((intervalIntegrable_const (c := ρ * σ)).mono_fun (hk_s.mul hx_s).aestronglyMeasurable
        ?_)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hs01 := Ioc_subset_Icc_self hs
      have ht01 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht_Ico
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hk_bd s hs01 t ht01) (hx_bd s hs01) (abs_nonneg _) hρ).trans
        (le_abs_self _)
    exact h01.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le hαβ]
      exact Set.Icc_subset_Icc hα0 hβ1)
  have hkm_s : StronglyMeasurable (fun s ↦ walshApprox2D (2 ^ k_idx) k s t) :=
    stronglyMeasurable_walshApprox2D_slice k (2 ^ k_idx) t
  have hkmx_int_ab : IntervalIntegrable (fun s ↦ walshApprox2D (2 ^ k_idx) k s t * x_m s)
      volume α β := by
    have hk_inner : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun u ↦ k s u) volume 0 1 :=
      intervalIntegrable_2D_inner_of_lipschitz hk_lip
    have hkm_bd : ∀ s : ℝ, |walshApprox2D (2 ^ k_idx) k s t| ≤ ((2 ^ k_idx : ℕ) : ℝ) ^ 2 * ρ :=
      fun s ↦ abs_walshApprox2D_le hρ hk_bd hk_inner (2 ^ k_idx) s t
    have h01 : IntervalIntegrable (fun s ↦ walshApprox2D (2 ^ k_idx) k s t * x_m s) volume 0 1 := by
      refine ((hxm_int01.abs.const_mul (((2 ^ k_idx : ℕ) : ℝ) ^ 2 * ρ)).mono_fun
        (hkm_s.mul hxm_s).aestronglyMeasurable ?_)
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hkm_bd s) (abs_nonneg _)
    exact h01.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le hαβ]
      exact Set.Icc_subset_Icc hα0 hβ1)
  refine ⟨hkx_int_ab, hkmx_int_ab, ?_⟩
  set g_F : ℝ → ℝ := fun s ↦ k s t * x s - walshApprox2D (2 ^ k_idx) k s t * x_m s
  have hgF_int : IntervalIntegrable g_F volume α β := hkx_int_ab.sub hkmx_int_ab
  have hgF_ae : ∀ᵐ s ∂(volume.restrict (Ioo α β)),
      g_F s ^ 2 ≤ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
        2 * (ρ + Real.sqrt 2 * L * h) ^ 2 * (x s - x_m s) ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ae_not_dyadic_volume k_idx),
      ae_restrict_mem measurableSet_Ioo] with s hs_nd hs_ab
    have hs_nn : 0 ≤ s := le_trans hα0 hs_ab.1.le
    have hs_lt1 : s < 1 := lt_of_lt_of_le hs_ab.2 hβ1
    obtain ⟨a, ha, hs_Ioo⟩ := hs_nd hs_nn hs_lt1
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs_nn, hs_lt1.le⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht_Ico
    have hK_err : |k s t - walshApprox2D (2 ^ k_idx) k s t| ≤ Real.sqrt 2 * L * h :=
      theorem_5_2_pointwise_of_mem_Ioo hL hk_lip ha hj hs_Ioo ht_Ioo
    exact kernel_mul_error_sq_le hK_err (hk_bd s hs01 t ht01) (hx_bd s hs01) hL hρ hσ hh
  have hgF_sm : StronglyMeasurable g_F := (hk_s.mul hx_s).sub (hkm_s.mul hxm_s)
  have hdiff_ab : IntegrableOn (fun s ↦ (x s - x_m s) ^ 2) (Ioo α β) volume :=
    hdiff_01.mono_set (Set.Ioo_subset_Ioo hα0 hβ1)
  have hfin_ab : volume (Ioo α β) < ⊤ := by simp
  have hRHS_int : IntegrableOn
      (fun s ↦ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
        2 * (ρ + Real.sqrt 2 * L * h) ^ 2 * (x s - x_m s) ^ 2) (Ioo α β) volume :=
    (integrableOn_const (hs := hfin_ab.ne)).add (hdiff_ab.const_mul _)
  have hgF_sq_int : IntegrableOn (fun s ↦ g_F s ^ 2) (Ioo α β) volume :=
    hRHS_int.mono' (hgF_sm.pow 2).aestronglyMeasurable (by
      filter_upwards [hgF_ae] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs)
  have hgF_sq_interval : IntervalIntegrable (fun s ↦ g_F s ^ 2) volume α β :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).mpr
      (hgF_sq_int.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hcs := intervalIntegral.sq_integral_le_sub_mul_integral_sq hαβ hgF_int hgF_sq_interval
  have hmono := integral_mono_ae hgF_sq_int hRHS_int hgF_ae
  rw [integral_add (integrableOn_const (hs := hfin_ab.ne)) (hdiff_ab.const_mul _),
    setIntegral_const, integral_const_mul, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ)] at hmono
  have hrhs_eq : ∫ s in α..β, g_F s ^ 2 = ∫ s in Ioo α β, g_F s ^ 2 := by
    rw [intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo]
  rw [hrhs_eq] at hcs
  have hba_nn : 0 ≤ β - α := sub_nonneg.mpr hαβ
  calc (∫ s in α..β, g_F s) ^ 2
      ≤ (β - α) * ∫ s in Ioo α β, g_F s ^ 2 := hcs
    _ ≤ (β - α) * ((β - α) * (2 * (Real.sqrt 2 * L * h * σ) ^ 2) +
          2 * (ρ + Real.sqrt 2 * L * h) ^ 2 * ∫ s in Ioo α β, (x s - x_m s) ^ 2) :=
        mul_le_mul_of_nonneg_left hmono hba_nn
    _ = 2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
          2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 * ∫ s in Ioo α β, (x s - x_m s) ^ 2 := by
        ring

lemma volterra_integral_error_sq_le {t : ℝ} (ht_Ico : t ∈ Ico (0 : ℝ) 1)
    {k_idx j : ℕ} (hj : j < 2 ^ k_idx)
    (ht_Ioo : t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ))
      (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ)))
    {k₁ : ℝ → ℝ → ℝ} {x x_m : ℝ → ℝ} {L₁ ρ₁ σ : ℝ}
    (hL₁ : 0 ≤ L₁) (hρ₁ : 0 ≤ ρ₁) (hσ : 0 ≤ σ)
    (hk₁_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₁ s t' - k₁ u v| ≤ L₁ * Real.sqrt ((s - u) ^ 2 + (t' - v) ^ 2))
    (hk₁_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |k₁ s t'| ≤ ρ₁)
    (hx_bd : ∀ s ∈ Icc (0 : ℝ) 1, |x s| ≤ σ)
    (hk₁_s : StronglyMeasurable (fun s ↦ k₁ s t))
    (hx_s : StronglyMeasurable x) (hxm_s : StronglyMeasurable x_m)
    (hxm_int01 : IntervalIntegrable x_m volume 0 1)
    (hdiff_01 : IntegrableOn (fun s ↦ (x s - x_m s) ^ 2) (Ioo (0 : ℝ) 1) volume) :
    let h : ℝ := ((2 ^ k_idx : ℕ) : ℝ)⁻¹
    IntervalIntegrable (fun s ↦ k₁ s t * x s) volume 0 t ∧
    IntervalIntegrable (fun s ↦ walshApprox2D (2 ^ k_idx) k₁ s t * x_m s) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, (k₁ s t * x s - walshApprox2D (2 ^ k_idx) k₁ s t * x_m s)) ^ 2 ≤
      2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
        2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 * ∫ s in Ioo (0 : ℝ) t, (x s - x_m s) ^ 2 := by
  intro h
  obtain ⟨h1, h2, hbd⟩ := fredholm_integral_error_sq_le (α := 0) (β := t) le_rfl ht_Ico.1
    ht_Ico.2.le ht_Ico hj ht_Ioo hL₁ hρ₁ hσ hk₁_lip hk₁_bd hx_bd hk₁_s hx_s hxm_s
    hxm_int01 hdiff_01
  refine ⟨h1, h2, ?_⟩
  have htsq : t ^ 2 ≤ 1 := by
    have ht1 : t ≤ 1 := ht_Ico.2.le
    nlinarith [ht_Ico.1]
  have ht1 : t ≤ 1 := ht_Ico.2.le
  have hint_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) t, (x s - x_m s) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hsub0 : t - 0 = t := sub_zero t
  rw [hsub0] at hbd
  calc (∫ s in (0 : ℝ)..t, (k₁ s t * x s - walshApprox2D (2 ^ k_idx) k₁ s t * x_m s)) ^ 2
      ≤ 2 * t ^ 2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
          2 * t * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 * ∫ s in Ioo (0 : ℝ) t, (x s - x_m s) ^ 2 := hbd
    _ ≤ 2 * 1 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
          2 * 1 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 * ∫ s in Ioo (0 : ℝ) t, (x s - x_m s) ^ 2 := by
        gcongr
    _ = 2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
          2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 * ∫ s in Ioo (0 : ℝ) t, (x s - x_m s) ^ 2 := by
        ring

/-! ### Expected Mean-Square Pointwise Inequality -/

lemma expected_error_pointwise_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (k_idx : ℕ) {f x x_m : ℝ → Ω → ℝ} {k k₁ k₂ : ℝ → ℝ → Ω → ℝ}
    {C L L₁ L₂ σ ρ ρ₁ ρ₂ : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hf_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |f s ω - f t ω| ≤ C * |s - t|)
    (hk_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k s t ω - k u v ω| ≤ L * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₁_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₁ s t ω - k₁ u v ω| ≤ L₁ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hk₂_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |k₂ s t ω - k₂ u v ω| ≤ L₂ * Real.sqrt ((s - u) ^ 2 + (t - v) ^ 2))
    (hx_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, |x s ω| ≤ σ)
    (hk_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k s t ω| ≤ ρ)
    (hk₁_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₁ s t ω| ≤ ρ₁)
    (hk₂_bd : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |k₂ s t ω| ≤ ρ₂)
    (hx_meas : StronglyMeasurable (Function.uncurry x))
    (hxm_meas : StronglyMeasurable (Function.uncurry x_m))
    (hk_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k p.1 p.2.1 p.2.2))
    (hk₁_meas : StronglyMeasurable (fun p : ℝ × ℝ × Ω ↦ k₁ p.1 p.2.1 p.2.2))
    (hdiff_int : ∀ t ∈ Ico (0 : ℝ) 1, Integrable (fun ω ↦ (x t ω - x_m t ω) ^ 2) P)
    (he_int_Ioo : Integrable (fun s : ℝ ↦ ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P)
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hdiff_prod : Integrable (fun p : Ω × ℝ ↦ (x p.2 p.1 - x_m p.2 p.1) ^ 2)
      (P.prod (volume.restrict (Ioo (0 : ℝ) 1))))
    (hk₂_bi : ∀ t ∈ Ico (0 : ℝ) 1,
      BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω))
    (hk₂m_bi : ∀ t ∈ Ico (0 : ℝ) 1, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_m (s : ℝ) ω))
    (hx_sol : ∀ t : ℝ, (ht : t ∈ Ico (0 : ℝ) 1) → ∀ᵐ ω ∂P,
      x t ω = f t ω + (∫ s in α..β, k s t ω * x s ω) +
        (∫ s in (0 : ℝ)..t, k₁ s t ω * x s ω) +
        hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') ⟨t, ht.1⟩ ω)
    (hxm_sol : ∀ t : ℝ, (ht : t ∈ Ico (0 : ℝ) 1) → ∀ᵐ ω ∂P,
      x_m t ω = walshApproxProc (2 ^ k_idx) f t ω +
        (∫ s in α..β, walshApprox2DProc (2 ^ k_idx) k s t ω * x_m s ω) +
        (∫ s in (0 : ℝ)..t, walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m s ω) +
        hB.itoIntegral
          (fun (s : ℝ≥0) ω' ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' * x_m (s : ℝ) ω')
          ⟨t, ht.1⟩ ω)
    {j : ℕ} (hj : j < 2 ^ k_idx) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k_idx : ℕ) : ℝ))
      (((j + 1 : ℕ) : ℝ) / ((2 ^ k_idx : ℕ) : ℝ))) :
    let h : ℝ := ((2 ^ k_idx : ℕ) : ℝ)⁻¹
    let R₁ : ℝ := 7 * (C ^ 2 + 2 * (β - α) ^ 2 * (Real.sqrt 2 * L * σ) ^ 2 +
      2 * (Real.sqrt 2 * L₁ * σ) ^ 2 + 2 * (Real.sqrt 2 * L₂ * σ) ^ 2) * h ^ 2
    let R_Fred : ℝ := 14 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2
    let R_Volt : ℝ := 14 * ((ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 + (ρ₂ + Real.sqrt 2 * L₂ * h) ^ 2)
    ∫ ω, (x t ω - x_m t ω) ^ 2 ∂P ≤
      R₁ + R_Fred * (∫ s in Ioo α β, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P) +
        R_Volt * (∫ s in Ioo (0 : ℝ) t, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P) := by
  intro h R₁ R_Fred R_Volt
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hh : 0 ≤ h := by positivity
  have hm_pos : (0 : ℝ) < ((2 ^ k_idx : ℕ) : ℝ) := by positivity
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (by
    rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hj)
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  set T : ℝ≥0 := ⟨t, ht0.le⟩
  set H_orig : ℝ≥0 → Ω → ℝ := fun s ω ↦ k₂ (s : ℝ) t ω * x (s : ℝ) ω
  set H_approx : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω * x_m (s : ℝ) ω
  set H_diff : ℝ≥0 → Ω → ℝ := H_orig - H_approx
  have hH_diff_bi : BrownianIntegrable ℱ P H_diff :=
    (hk₂_bi t ht_Ico).sub (hk₂m_bi t ht_Ico)
  have hito_sub :=
    (hB.itoIntegral_sub_indist hc (hk₂_bi t ht_Ico) (hk₂m_bi t ht_Ico)).ae_eq_eval T
  have hdiff_path_01 : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ (x s ω - x_m s ω) ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (integrable_prod_iff hdiff_prod.aestronglyMeasurable).mp hdiff_prod |>.1
  have hk_slice_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ k p.1 t p.2) :=
    hk_meas.comp_measurable (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hk₁_slice_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ k₁ p.1 t p.2) :=
    hk₁_meas.comp_measurable (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpt_ω : ∀ᵐ ω ∂P,
      (x t ω - x_m t ω) ^ 2 ≤
        7 * ((C * h) ^ 2 +
          (2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
            2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
              ∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2) +
          (2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
            2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 *
              ∫ s in Ioo (0 : ℝ) t, (x s ω - x_m s ω) ^ 2) +
          (hB.itoIntegral H_diff T ω) ^ 2) := by
    filter_upwards [hf_lip, hk_lip, hk₁_lip, hx_bd, hk_bd, hk₁_bd, hdiff_path_01,
      hx_sol t ht_Ico, hxm_sol t ht_Ico, hito_sub]
      with ω hω_f hω_k hω_k₁ hω_x hω_kbd hω_k₁bd hω_diff hω_sol hω_msol hω_ito
    have hx_path_sm : StronglyMeasurable (fun s ↦ x s ω) :=
      hx_meas.comp_measurable (measurable_id.prodMk measurable_const)
    have hxm_path_sm : StronglyMeasurable (fun s ↦ x_m s ω) :=
      hxm_meas.comp_measurable (measurable_id.prodMk measurable_const)
    have hx_int01 : IntervalIntegrable (fun s ↦ x s ω) volume 0 1 := by
      refine ((intervalIntegrable_const (c := σ)).mono_fun
        hx_path_sm.aestronglyMeasurable ?_)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      simpa [Real.norm_eq_abs] using (hω_x s (Ioc_subset_Icc_self hs)).trans (le_abs_self σ)
    have hdiff_int01 : IntervalIntegrable (fun s ↦ x s ω - x_m s ω) volume 0 1 :=
      intervalIntegrable_of_integrableOn_sq (by norm_num) (hx_path_sm.sub hxm_path_sm) hω_diff
    have hxm_int01 : IntervalIntegrable (fun s ↦ x_m s ω) volume 0 1 := by
      simpa using hx_int01.sub hdiff_int01
    have hk_s : StronglyMeasurable (fun s ↦ k s t ω) :=
      hk_slice_sm.comp_measurable (measurable_id.prodMk measurable_const)
    have hk₁_s : StronglyMeasurable (fun s ↦ k₁ s t ω) :=
      hk₁_slice_sm.comp_measurable (measurable_id.prodMk measurable_const)
    obtain ⟨hkx_int_ab, hkmx_int_ab, hIF_err⟩ :=
      fredholm_integral_error_sq_le hα0 hαβ hβ1 ht_Ico hj ht hL hρ hσ hω_k hω_kbd hω_x
        hk_s hx_path_sm hxm_path_sm hxm_int01 hω_diff
    obtain ⟨hk₁x_int_0t, hk₁mx_int_0t, hIV_err⟩ :=
      volterra_integral_error_sq_le ht_Ico hj ht hL₁ hρ₁ hσ hω_k₁ hω_k₁bd hω_x
        hk₁_s hx_path_sm hxm_path_sm hxm_int01 hω_diff
    have hkmx_int_ab' : IntervalIntegrable
        (fun s ↦ walshApprox2DProc (2 ^ k_idx) k s t ω * x_m s ω) volume α β := by
      simpa only [walshApprox2DProc_apply] using hkmx_int_ab
    have hk₁mx_int_0t' : IntervalIntegrable
        (fun s ↦ walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m s ω) volume 0 t := by
      simpa only [walshApprox2DProc_apply] using hk₁mx_int_0t
    have heq_x : x t ω - x_m t ω =
        (f t ω - walshApproxProc (2 ^ k_idx) f t ω) +
        (∫ s in α..β, (k s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k s t ω * x_m s ω)) +
        (∫ s in (0 : ℝ)..t,
          (k₁ s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m s ω)) +
        hB.itoIntegral H_diff T ω := by
      have h1 := intervalIntegral.integral_sub hkx_int_ab hkmx_int_ab'
      have h2 := intervalIntegral.integral_sub hk₁x_int_0t hk₁mx_int_0t'
      have h3 : hB.itoIntegral H_diff T ω =
          hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') T ω -
          hB.itoIntegral
            (fun (s : ℝ≥0) ω' ↦ walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω' * x_m (s : ℝ) ω')
            T ω := hω_ito
      linarith [hω_sol, hω_msol]
    have hf_err : (f t ω - walshApproxProc (2 ^ k_idx) f t ω) ^ 2 ≤ (C * h) ^ 2 := by
      have hpt := theorem_5_1_pointwise_of_mem_Ioo hC hω_f hj ht
      rw [walshApproxProc_apply]
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.mp hpt]) (abs_le.mp hpt).2
    have hIF_err' :
        (∫ s in α..β, (k s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k s t ω * x_m s ω)) ^ 2 ≤
        2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
          2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
            ∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2 := by
      simpa only [walshApprox2DProc_apply] using hIF_err
    have hIV_err' :
        (∫ s in (0 : ℝ)..t,
          (k₁ s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m s ω)) ^ 2 ≤
        2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
          2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 *
            ∫ s in Ioo (0 : ℝ) t, (x s ω - x_m s ω) ^ 2 := by
      simpa only [walshApprox2DProc_apply] using hIV_err
    rw [heq_x]
    have h4 := sq_add_four_le (f t ω - walshApproxProc (2 ^ k_idx) f t ω)
      (∫ s in α..β, (k s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k s t ω * x_m s ω))
      (∫ s in (0 : ℝ)..t,
        (k₁ s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m s ω))
      (hB.itoIntegral H_diff T ω)
    calc (_ + _ + _ + _) ^ 2
        ≤ 7 * ((f t ω - walshApproxProc (2 ^ k_idx) f t ω) ^ 2 +
            (∫ s in α..β, (k s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k s t ω * x_m s ω)) ^ 2 +
            (∫ s in (0 : ℝ)..t,
              (k₁ s t ω * x s ω - walshApprox2DProc (2 ^ k_idx) k₁ s t ω * x_m s ω)) ^ 2 +
            (hB.itoIntegral H_diff T ω) ^ 2) := h4
      _ ≤ 7 * ((C * h) ^ 2 + _ + _ + (hB.itoIntegral H_diff T ω) ^ 2) := by
          gcongr
  have hsub_ab : Integrable (fun p : Ω × ℝ ↦ (x p.2 p.1 - x_m p.2 p.1) ^ 2)
      (P.prod (volume.restrict (Ioo α β))) :=
    hdiff_prod.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Set.Ioo_subset_Ioo hα0 hβ1) le_rfl))
  have hsub_0t : Integrable (fun p : Ω × ℝ ↦ (x p.2 p.1 - x_m p.2 p.1) ^ 2)
      (P.prod (volume.restrict (Ioo (0 : ℝ) t))) :=
    hdiff_prod.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Set.Ioo_subset_Ioo le_rfl ht1.le) le_rfl))
  have hint_ab : Integrable (fun ω ↦ ∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2) P :=
    hsub_ab.integral_prod_left
  have hint_0t : Integrable (fun ω ↦ ∫ s in Ioo (0 : ℝ) t, (x s ω - x_m s ω) ^ 2) P :=
    hsub_0t.integral_prod_left
  have hswap_ab_eq : ∫ ω, (∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2) ∂P =
      ∫ s in Ioo α β, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P :=
    integral_integral_swap hsub_ab
  have hswap_0t_eq : ∫ ω, (∫ s in Ioo (0 : ℝ) t, (x s ω - x_m s ω) ^ 2) ∂P =
      ∫ s in Ioo (0 : ℝ) t, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P :=
    integral_integral_swap hsub_0t
  have hito_sq_int : Integrable (fun ω ↦ (hB.itoIntegral H_diff T ω) ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (hB.memLp_itoIntegral hc hH_diff_bi T).integrable_sq
  have hRHS_P_int : Integrable (fun ω ↦
      7 * ((C * h) ^ 2 +
        (2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
          2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
            ∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2) +
        (2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
          2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 *
            ∫ s in Ioo (0 : ℝ) t, (x s ω - x_m s ω) ^ 2) +
        (hB.itoIntegral H_diff T ω) ^ 2)) P :=
    ((((integrable_const _).add ((integrable_const _).add (hint_ab.const_mul _))).add
      ((integrable_const _).add (hint_0t.const_mul _))).add hito_sq_int).const_mul 7
  have hmono_P := integral_mono_ae (hdiff_int t ht_Ico) hRHS_P_int hpt_ω
  have h12_int : Integrable (fun ω ↦
      (C * h) ^ 2 +
        (2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
          2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
            ∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2) +
        (2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
          2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 *
            ∫ s in Ioo (0 : ℝ) t, (x s ω - x_m s ω) ^ 2)) P :=
    ((integrable_const _).add ((integrable_const _).add (hint_ab.const_mul _))).add
      ((integrable_const _).add (hint_0t.const_mul _))
  have h1_int : Integrable (fun ω ↦
      (C * h) ^ 2 +
        (2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
          2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
            ∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2)) P :=
    (integrable_const _).add ((integrable_const _).add (hint_ab.const_mul _))
  have hf_ab_int : Integrable (fun ω ↦
      2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
        2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
          ∫ s in Ioo α β, (x s ω - x_m s ω) ^ 2) P :=
    (integrable_const _).add (hint_ab.const_mul _)
  have hf_0t_int : Integrable (fun ω ↦
      2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
        2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 *
          ∫ s in Ioo (0 : ℝ) t, (x s ω - x_m s ω) ^ 2) P :=
    (integrable_const _).add (hint_0t.const_mul _)
  rw [integral_const_mul, integral_add h12_int hito_sq_int, integral_add h1_int hf_0t_int,
    integral_add (integrable_const _) hf_ab_int,
    integral_add (integrable_const _) (hint_ab.const_mul _),
    integral_add (integrable_const _) (hint_0t.const_mul _)] at hmono_P
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hmono_P
  rw [hswap_ab_eq, hswap_0t_eq] at hmono_P
  have hito_bd : ∫ ω, (hB.itoIntegral H_diff T ω) ^ 2 ∂P ≤
      2 * (Real.sqrt 2 * L₂ * h * σ) ^ 2 +
        2 * (ρ₂ + Real.sqrt 2 * L₂ * h) ^ 2 *
          ∫ s in Ioo (0 : ℝ) t, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P := by
    refine itoIntegral_sq_le_of_slice_bound (k := k_idx) hB hc hH_diff_bi ht0 ht1
      (by positivity) hdiff_int he_int_Ioo fun s hs0 hs_t ⟨a, ha, hs_Ioo⟩ ↦ ?_
    filter_upwards [hk₂_lip, hk₂_bd, hx_bd] with ω hω_k₂ hω_k₂bd hω_x
    have hs01 : (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨s.2, (hs_t.trans ht1).le⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht_Ico
    have hK_err : |k₂ (s : ℝ) t ω - walshApprox2DProc (2 ^ k_idx) k₂ (s : ℝ) t ω| ≤
        Real.sqrt 2 * L₂ * h := by
      rw [walshApprox2DProc_apply]
      exact theorem_5_2_pointwise_of_mem_Ioo hL₂ hω_k₂ ha hj hs_Ioo ht
    simpa only [H_diff, H_orig, H_approx, Pi.sub_apply] using
      kernel_mul_error_sq_le hK_err (hω_k₂bd (s : ℝ) hs01 t ht01) (hω_x (s : ℝ) hs01)
        hL₂ hρ₂ hσ hh
  calc ∫ ω, (x t ω - x_m t ω) ^ 2 ∂P
      ≤ 7 * ((C * h) ^ 2 +
          (2 * (β - α) ^ 2 * (Real.sqrt 2 * L * h * σ) ^ 2 +
            2 * (β - α) * (ρ + Real.sqrt 2 * L * h) ^ 2 *
              ∫ s in Ioo α β, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P) +
          (2 * (Real.sqrt 2 * L₁ * h * σ) ^ 2 +
            2 * (ρ₁ + Real.sqrt 2 * L₁ * h) ^ 2 *
              ∫ s in Ioo (0 : ℝ) t, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P) +
          (2 * (Real.sqrt 2 * L₂ * h * σ) ^ 2 +
            2 * (ρ₂ + Real.sqrt 2 * L₂ * h) ^ 2 *
              ∫ s in Ioo (0 : ℝ) t, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P)) := by
          linarith [hmono_P, hito_bd]
    _ = R₁ + R_Fred * (∫ s in Ioo α β, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P) +
          R_Volt * (∫ s in Ioo (0 : ℝ) t, ∫ ω, (x s ω - x_m s ω) ^ 2 ∂P) := by
        dsimp [R₁, R_Fred, R_Volt]; ring

end Papers.arxiv_2305_16678

end
