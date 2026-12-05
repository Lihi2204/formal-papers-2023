module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Huo, Yasutaka Shimizu, "A tail estimate
   for empirical processes of multivariate Gaussian under general dependence", arXiv:2303.11635,
   https://arxiv.org/abs/2303.11635. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11635.IndicatorGrid

/-!
# Quantile Bracketing and Convergence Rates for Gaussian Indicator Empirical Processes

Full-class quantile bracketing (Lemma 5.2), explicit polynomial-exponent bounds, and little-$o$
convergence rates (Theorem 5.3 and the abstract $o(n^{-1/2 + \varepsilon})$ bound) for centered
half-line indicators under stationary centered Gaussian sequences with general dependence.

## Main declarations

- **Quantile bracketing over all indicators**: `indicatorChainingConst`,
  `empiricalProcessSize_indicatorClass_le_of_le_half`,
  `empiricalProcessSize_indicatorClass_le_of_nonneg_corr`.
- **Polynomial-exponent & little-$o$ rates**: `empiricalProcessSize_indicatorClass_le_rpow`,
  `tendsto_empiricalProcessSize_indicatorClass_div_rpow`,
  `tendsto_empiricalProcessSize_indicatorClass_div_nat_rpow`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.11635v1`):
- Section 5, Lemma 5.2 (`\label{kl}`, lines 197–250):
  `empiricalProcessSize_indicatorClass_le_of_le_half`,
  `empiricalProcessSize_indicatorClass_le_of_nonneg_corr`.
- Section 5, Theorem 5.3 (lines 252–262) & Abstract rate `o(n^{-1/2 + ε})` (line 66):
  `empiricalProcessSize_indicatorClass_le_rpow`,
  `tendsto_empiricalProcessSize_indicatorClass_div_rpow`,
  `tendsto_empiricalProcessSize_indicatorClass_div_nat_rpow`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_11635

/-! ### 1. Quantile Bracketing Over All Half-Line Indicators (Lemma 5.2) -/

private lemma indicator_le_bracketing {γ : Measure ℝ} [IsProbabilityMeasure γ]
    [NullSingletonClass γ] {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∃ gLo gHi : ℝ → ℝ,
      gLo ∈ (by classical exact insert 0 (dyadicGridFinset γ m)) ∧
      gHi ∈ (by classical exact insert 0 (dyadicGridFinset γ m)) ∧
      ∀ t : ℝ, gLo t - (1 / 2 : ℝ) ^ m ≤ centeredIndicator γ x t ∧
        centeredIndicator γ x t ≤ gHi t + (1 / 2 : ℝ) ^ m := by
  classical
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ge2 : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm
  let p : ℝ := ProbabilityTheory.cdf γ x
  have hp0 : 0 ≤ p := ProbabilityTheory.cdf_nonneg γ x
  have hp1 : p ≤ 1 := ProbabilityTheory.cdf_le_one γ x
  let j0 : ℕ := Nat.floor (p * (2 : ℝ) ^ m)
  have hfl_le : (j0 : ℝ) ≤ p * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
  have hlt_fl : p * (2 : ℝ) ^ m < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_inv : (1 / 2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by rw [one_div_pow]
  by_cases hj0_zero : j0 = 0
  · refine ⟨0, centeredIndicator γ (dyadicQuantile γ m 1),
      Finset.mem_insert_self 0 _, ?_, fun t ↦ ?_⟩
    · rw [dyadicGridFinset_def]
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨zero_lt_one, by omega⟩))
    · have hp_lt1 : p < 1 / (2 : ℝ) ^ m := by
        rw [lt_div_iff₀ hm_pos]; rw [hj0_zero] at hlt_fl; simpa using hlt_fl
      have hx_le_q1 : x ≤ dyadicQuantile γ m 1 := by
        rw [dyadicQuantile_def, show ((1 : ℕ) : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m by simp]
        refine le_of_lt ((Measure.lt_quantile_iff γ (div_pos one_pos hm_pos)
          (by rw [div_lt_one hm_pos]; exact_mod_cast (show 1 < 2 ^ m by omega))).mpr ?_)
        exact hp_lt1
      have hcdf_q1 : ProbabilityTheory.cdf γ (dyadicQuantile γ m 1) = 1 / (2 : ℝ) ^ m := by
        simpa using cdf_dyadicQuantile_eq (γ := γ) zero_lt_one (show 1 < 2 ^ m by omega)
      constructor
      · simp only [Pi.zero_apply, zero_sub, centeredIndicator_def, hpow_inv]
        have hind_nn : (0 : ℝ) ≤ (Set.Iic x).indicator (1 : ℝ → ℝ) t :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
        linarith
      · simp only [centeredIndicator_def, hcdf_q1, hpow_inv]
        have hind_mono : (Set.Iic x).indicator (1 : ℝ → ℝ) t ≤
            (Set.Iic (dyadicQuantile γ m 1)).indicator (1 : ℝ → ℝ) t :=
          Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hx_le_q1)
            (fun _ ↦ zero_le_one) t
        linarith
  · by_cases hj0_top : 2 ^ m - 1 ≤ j0
    · refine ⟨centeredIndicator γ (dyadicQuantile γ m (2 ^ m - 1)), 0,
        ?_, Finset.mem_insert_self 0 _, fun t ↦ ?_⟩
      · rw [dyadicGridFinset_def]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))
      · have hcast_top : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ m := by
          have h1 : 2 ^ m - 1 + 1 = 2 ^ m := by omega
          have h2 : ((2 ^ m - 1 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast h1
          simpa only [Nat.cast_add, Nat.cast_one] using h2
        have h1 : ((2 ^ m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m = 1 - 1 / (2 : ℝ) ^ m := by
          field_simp [hm_pos.ne']
          linarith
        have hp_ge : 1 - 1 / (2 : ℝ) ^ m ≤ p := by
          have hj_ge : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (j0 : ℝ) := Nat.cast_le.mpr hj0_top
          have hdiv : ((2 ^ m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ p :=
            (div_le_iff₀ hm_pos).mpr (hj_ge.trans hfl_le)
          linarith
        have hcdf_qtop : ProbabilityTheory.cdf γ (dyadicQuantile γ m (2 ^ m - 1)) =
            1 - 1 / (2 : ℝ) ^ m := by
          rw [cdf_dyadicQuantile_eq (by omega) (by omega), h1]
        have hqtop_le_x : dyadicQuantile γ m (2 ^ m - 1) ≤ x := by
          rw [dyadicQuantile_def]
          refine (Measure.quantile_le_iff γ
            (div_pos (by exact_mod_cast (show 0 < 2 ^ m - 1 by omega)) hm_pos)
            (by rw [div_lt_one hm_pos]; exact_mod_cast (show 2 ^ m - 1 < 2 ^ m by omega))).mpr ?_
          rw [h1]; exact hp_ge
        constructor
        · simp only [centeredIndicator_def, hcdf_qtop, hpow_inv]
          have hind_mono : (Set.Iic (dyadicQuantile γ m (2 ^ m - 1))).indicator (1 : ℝ → ℝ) t ≤
              (Set.Iic x).indicator (1 : ℝ → ℝ) t :=
            Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hqtop_le_x)
              (fun _ ↦ zero_le_one) t
          linarith
        · simp only [Pi.zero_apply, zero_add, centeredIndicator_def, hpow_inv]
          have hind_le1 : (Set.Iic x).indicator (1 : ℝ → ℝ) t ≤ 1 := by
            by_cases ht : t ≤ x <;> simp [ht]
          linarith
    · have hj0_pos : 0 < j0 := Nat.pos_of_ne_zero hj0_zero
      have hj0_lt : j0 + 1 < 2 ^ m := by omega
      refine ⟨centeredIndicator γ (dyadicQuantile γ m j0),
        centeredIndicator γ (dyadicQuantile γ m (j0 + 1)), ?_, ?_, fun t ↦ ?_⟩
      · rw [dyadicGridFinset_def]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨hj0_pos, by omega⟩))
      · rw [dyadicGridFinset_def]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨by omega, hj0_lt⟩))
      · have hcdf_lo : ProbabilityTheory.cdf γ (dyadicQuantile γ m j0) = (j0 : ℝ) / (2 : ℝ) ^ m :=
          cdf_dyadicQuantile_eq hj0_pos (by omega)
        have hcdf_hi : ProbabilityTheory.cdf γ (dyadicQuantile γ m (j0 + 1)) =
            ((j0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
          cdf_dyadicQuantile_eq (by omega) hj0_lt
        have hq_lo_le : dyadicQuantile γ m j0 ≤ x := by
          rw [dyadicQuantile_def]
          refine (Measure.quantile_le_iff γ (div_pos (Nat.cast_pos.mpr hj0_pos) hm_pos)
            (by rw [div_lt_one hm_pos]; exact_mod_cast (show j0 < 2 ^ m by omega))).mpr ?_
          exact (div_le_iff₀ hm_pos).mpr hfl_le
        have hx_le_q_hi : x ≤ dyadicQuantile γ m (j0 + 1) := by
          rw [dyadicQuantile_def]
          refine le_of_lt ((Measure.lt_quantile_iff γ (div_pos (by positivity) hm_pos)
            (by rw [div_lt_one hm_pos]; exact_mod_cast hj0_lt)).mpr ?_)
          dsimp only [p] at hlt_fl
          rw [lt_div_iff₀ hm_pos]; push_cast; exact hlt_fl
        have hcdf_diff : ((j0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (j0 : ℝ) / (2 : ℝ) ^ m =
            (1 / 2 : ℝ) ^ m := by
          push_cast; rw [hpow_inv, div_sub_div_same]; ring
        constructor
        · simp only [centeredIndicator_def, hcdf_lo]
          have hind_mono : (Set.Iic (dyadicQuantile γ m j0)).indicator (1 : ℝ → ℝ) t ≤
              (Set.Iic x).indicator (1 : ℝ → ℝ) t :=
            Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hq_lo_le)
              (fun _ ↦ zero_le_one) t
          have hp_le_hi : p ≤ ((j0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
            rw [le_div_iff₀ hm_pos]; push_cast; exact hlt_fl.le
          linarith
        · simp only [centeredIndicator_def, hcdf_hi]
          have hind_mono : (Set.Iic x).indicator (1 : ℝ → ℝ) t ≤
              (Set.Iic (dyadicQuantile γ m (j0 + 1))).indicator (1 : ℝ → ℝ) t :=
            Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hx_le_q_hi)
              (fun _ ↦ zero_le_one) t
          have hlo_le_p : (j0 : ℝ) / (2 : ℝ) ^ m ≤ p := (div_le_iff₀ hm_pos).mpr hfl_le
          linarith

/-- Universal constant `C_ind = max (2 * √6 / (log 2)^(3/2)) 2` appearing in Lemma 5.2. -/
def indicatorChainingConst : ℝ :=
  max (2 * Real.sqrt 6 / (Real.log 2) ^ ((3 : ℝ) / 2)) 2

lemma indicatorChainingConst_pos : 0 < indicatorChainingConst :=
  lt_of_lt_of_le zero_lt_two (le_max_right _ _)

private lemma aemeasurable_empiricalProcessSup_indicatorClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {n : ℕ} (hn : 0 < n) (hLaw : ∀ k < n, HasLaw (X k) γ P) :
    AEMeasurable (empiricalProcessSup P X n (indicatorClass γ)) P := by
  let D : Set (ℝ → ℝ) := Set.range (fun q : ℚ ↦ centeredIndicator γ q)
  have hDcount : D.Countable := Set.countable_range _
  have hDF : D ⊆ indicatorClass γ := by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩
  have hcenter : ∀ y : ℝ, ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω')
      (centeredIndicator γ y) ∂P = 0 := fun y ↦ by
    rw [integral_empiricalExpectation_of_hasLaw hn hLaw
      ((memLp_centeredIndicator γ y 2).integrable one_le_two), integral_centeredIndicator]
  have hbound : ∀ (ω : Ω) (y : ℝ),
      |empiricalExpectation (fun k : Fin n ↦ X k ω) (centeredIndicator γ y) -
        ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') (centeredIndicator γ y) ∂P| ≤ 1 :=
    fun ω y ↦ by
      rw [hcenter y, sub_zero, empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * |∑ k : Fin n, centeredIndicator γ y (X k ω)|
          ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ abs_centeredIndicator_le_one γ _ _)
        _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have hEq : ∀ ω : Ω, empiricalProcessSup P X n (indicatorClass γ) ω =
      empiricalProcessSup P X n D ω := fun ω ↦ by
    rw [empiricalProcessSup_def, empiricalProcessSup_def]
    refine le_antisymm (csSup_le ⟨_, ⟨centeredIndicator γ 0, ⟨0, rfl⟩, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨q, _, hpt_lim⟩ := tendsto_centeredIndicator_rat_right γ x
      have hval_lim : Tendsto (fun r : ℕ ↦
          |empiricalExpectation (fun k : Fin n ↦ X k ω) (centeredIndicator γ (q r)) -
            ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω')
              (centeredIndicator γ (q r)) ∂P|) atTop
          (𝓝 |empiricalExpectation (fun k : Fin n ↦ X k ω) (centeredIndicator γ x) -
            ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω')
              (centeredIndicator γ x) ∂P|) := by
        simp_rw [hcenter, sub_zero, empiricalExpectation_def]
        exact ((tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun k _ ↦
          hpt_lim (X k.1 ω)).const_mul _).abs
      have hbdd : BddAbove ((fun f ↦ |empiricalExpectation (fun k : Fin n ↦ X k ω) f -
          ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P|) '' D) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
        exact hbound ω (r : ℝ)
      exact le_of_tendsto' hval_lim fun r ↦
        le_csSup hbdd ⟨centeredIndicator γ (q r), ⟨q r, rfl⟩, rfl⟩
    · refine csSup_le_csSup ?_ ⟨_, ⟨centeredIndicator γ (0 : ℚ), ⟨0, rfl⟩, rfl⟩⟩
        (Set.image_mono hDF)
      refine ⟨1, ?_⟩
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact hbound ω y
  have hsup_eq : empiricalProcessSup P X n (indicatorClass γ) =
      fun ω ↦ empiricalSupDiscrepancy γ D (fun k : Fin n ↦ X k ω) := funext fun ω ↦
    (hEq ω).trans (empiricalProcessSup_eq_empiricalSupDiscrepancy hn hLaw
      (fun g hg ↦ by
        obtain ⟨q, rfl⟩ := hg
        exact (memLp_centeredIndicator γ q 2).integrable one_le_two) ω)
  rw [hsup_eq]
  exact (measurable_empiricalSupDiscrepancy γ hDcount fun g hg ↦ by
    obtain ⟨q, rfl⟩ := hg; exact measurable_centeredIndicator γ q).comp_aemeasurable
    (AEMeasurable.of_eval fun k : Fin n ↦ (hLaw k.1 k.isLt).aemeasurable)

/-- **Full indicator class size bound (Lemma 5.2)**: for every `0 < δ ≤ 1 / 2`,
`empiricalProcessSize P X n (indicatorClass γ) ≤ indicatorChainingConst * ((log (1 / δ))^(3/2) *
(√absCorrSum / n) + δ)`. -/
theorem empiricalProcessSize_indicatorClass_le_of_le_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) ≤
      indicatorChainingConst *
        ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) * (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) + δ) := by
  classical
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  have hv_ne : NNReal.mk σ hσ.le ≠ 0 := fun h ↦ hσ.ne' (congrArg NNReal.toReal h)
  have _ : NullSingletonClass γ := nullSingletonClass_gaussianReal hv_ne
  obtain ⟨m, hm1, hm_lt, hm_le⟩ := exists_dyadic_level hδ0 hδ1
  have h2m_bound : (1 / 2 : ℝ) ^ m ≤ 2 * δ := by
    have hpow1 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m / 2 := by rw [pow_succ]; ring
    linarith
  have hpt_sup : ∀ ω : Ω,
      empiricalProcessSup P X n (indicatorClass γ) ω ≤
        empiricalProcessSup P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) ω + 2 * δ := by
    intro ω
    rw [empiricalProcessSup_def]
    refine Real.sSup_le ?_ (add_nonneg (empiricalProcessSup_nonneg P X n _ ω) (by positivity))
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨gLo, gHi, hgLo, hgHi, hbr⟩ := indicator_le_bracketing (γ := γ) hm1 x
    have hcenter_x : ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω')
        (centeredIndicator γ x) ∂P = 0 := by
      rw [integral_empiricalExpectation_of_hasLaw hn (fun k _ ↦ hLaw k)
        ((memLp_centeredIndicator γ x 2).integrable one_le_two), integral_centeredIndicator]
    have hcenter_s : ∀ g ∈ insert (0 : ℝ → ℝ) (dyadicGridFinset γ m),
        ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') g ∂P = 0 := fun g hg ↦ by
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · simp
      · rw [dyadicGridFinset_def] at hg'
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg'
        rw [integral_empiricalExpectation_of_hasLaw hn (fun k _ ↦ hLaw k)
          ((memLp_centeredIndicator γ _ 2).integrable one_le_two), integral_centeredIndicator]
    have hemp_mono : ∀ u v : ℝ → ℝ, (∀ t, u t ≤ v t) →
        empiricalExpectation (fun k : Fin n ↦ X k ω) u ≤
          empiricalExpectation (fun k : Fin n ↦ X k ω) v := fun u v huv ↦ by
      simp_rw [empiricalExpectation_def]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ huv _) (by positivity)
    have hemp_const : ∀ u : ℝ → ℝ, ∀ c : ℝ,
        empiricalExpectation (fun k : Fin n ↦ X k ω) (fun t ↦ u t + c) =
          empiricalExpectation (fun k : Fin n ↦ X k ω) u + c := fun u c ↦ by
      simp_rw [empiricalExpectation_def, Fintype.card_fin]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
    have hlo_ineq : empiricalExpectation (fun k : Fin n ↦ X k ω) gLo - (1 / 2 : ℝ) ^ m ≤
        empiricalExpectation (fun k : Fin n ↦ X k ω) (centeredIndicator γ x) := by
      have h := hemp_mono (fun t ↦ gLo t + -((1 / 2 : ℝ) ^ m)) (centeredIndicator γ x)
        fun t ↦ by linarith [(hbr t).1]
      rw [hemp_const] at h; linarith
    have hhi_ineq : empiricalExpectation (fun k : Fin n ↦ X k ω) (centeredIndicator γ x) ≤
        empiricalExpectation (fun k : Fin n ↦ X k ω) gHi + (1 / 2 : ℝ) ^ m := by
      have h := hemp_mono (centeredIndicator γ x) (fun t ↦ gHi t + (1 / 2 : ℝ) ^ m)
        fun t ↦ (hbr t).2
      rw [hemp_const] at h; exact h
    have hbound_elem : ∀ g ∈ insert (0 : ℝ → ℝ) (dyadicGridFinset γ m),
        |empiricalExpectation (fun k : Fin n ↦ X k ω) g| ≤
          empiricalProcessSup P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) ω := fun g hg ↦ by
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · simp [empiricalProcessSup_nonneg]
      · rw [empiricalProcessSup_def]
        refine le_csSup (((dyadicGridFinset γ m).finite_toSet.image _).bddAbove) ?_
        refine ⟨g, Finset.mem_coe.mpr hg', ?_⟩
        dsimp only
        rw [hcenter_s g hg, sub_zero]
    dsimp only
    rw [hcenter_x, sub_zero, abs_le]
    have hbLo := abs_le.mp (hbound_elem gLo hgLo)
    have hbHi := abs_le.mp (hbound_elem gHi hgHi)
    constructor <;> linarith
  have hint_grid : Integrable
      (empiricalProcessSup P X n (dyadicGridFinset γ m : Set (ℝ → ℝ))) P := by
    have hfin : (dyadicGridFinset γ m : Set (ℝ → ℝ)).Finite := (dyadicGridFinset γ m).finite_toSet
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · refine AEMeasurable.aestronglyMeasurable ?_
      have hgrid_eq : empiricalProcessSup P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) =
          fun ω ↦ empiricalSupDiscrepancy γ (dyadicGridFinset γ m : Set (ℝ → ℝ))
            (fun k : Fin n ↦ X k ω) := funext fun ω ↦
        empiricalProcessSup_eq_empiricalSupDiscrepancy hn (fun k _ ↦ hLaw k)
          (fun g hg ↦ by
            have hg' := Finset.mem_coe.mp hg
            rw [dyadicGridFinset_def] at hg'
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg'
            exact (memLp_centeredIndicator γ _ 2).integrable one_le_two) ω
      rw [hgrid_eq]
      exact (measurable_empiricalSupDiscrepancy γ hfin.countable fun g hg ↦ by
        have hg' := Finset.mem_coe.mp hg
        rw [dyadicGridFinset_def] at hg'
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg'
        exact measurable_centeredIndicator γ _).comp_aemeasurable
        (AEMeasurable.of_eval fun k : Fin n ↦ (hLaw k.1).aemeasurable)
    · rw [Real.norm_of_nonneg (empiricalProcessSup_nonneg P X n _ ω), empiricalProcessSup_def]
      refine Real.sSup_le ?_ zero_le_one
      rintro _ ⟨g, hg, rfl⟩
      have hg' := Finset.mem_coe.mp hg
      rw [dyadicGridFinset_def] at hg'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg'
      have hc0 : ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω')
          (centeredIndicator γ (dyadicQuantile γ m j)) ∂P = 0 := by
        rw [integral_empiricalExpectation_of_hasLaw hn (fun k _ ↦ hLaw k)
          ((memLp_centeredIndicator γ _ 2).integrable one_le_two), integral_centeredIndicator]
      dsimp only
      rw [hc0, sub_zero, empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * |∑ k : Fin n, centeredIndicator γ (dyadicQuantile γ m j) (X k ω)|
          ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ abs_centeredIndicator_le_one γ _ _)
        _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have hint_ind : Integrable (empiricalProcessSup P X n (indicatorClass γ)) P :=
    Integrable.mono' (hint_grid.add (integrable_const (2 * δ)))
      (aemeasurable_empiricalProcessSup_indicatorClass hn (fun k _ ↦ hLaw k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (empiricalProcessSup_nonneg P X n _ ω)]; exact hpt_sup ω)
  have hint_mono : empiricalProcessSize P X n (indicatorClass γ) ≤
      empiricalProcessSize P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) + 2 * δ := by
    rw [empiricalProcessSize_def, empiricalProcessSize_def]
    calc ∫ ω, empiricalProcessSup P X n (indicatorClass γ) ω ∂P
        ≤ ∫ ω, (empiricalProcessSup P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) ω + 2 * δ) ∂P :=
          integral_mono hint_ind (hint_grid.add (integrable_const _)) hpt_sup
      _ = (∫ ω, empiricalProcessSup P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) ω ∂P) +
            ∫ _ω, (2 * δ) ∂P := integral_add hint_grid (integrable_const _)
      _ = (∫ ω, empiricalProcessSup P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) ω ∂P) + 2 * δ := by
          simp
  have hm_log : (m : ℝ) ≤ Real.log (1 / δ) / Real.log 2 := by
    have h2m : (2 : ℝ) ^ m ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0, mul_comm, ← le_div_iff₀ (by positivity)]
      simpa [one_div, inv_pow] using hm_le
    have hlog := Real.log_le_log (by positivity) h2m
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1_le_inv : 1 ≤ 1 / δ := (one_le_div hδ0).mpr (hδ1.trans (by norm_num))
  have hrpow_le : (m : ℝ) ^ ((3 : ℝ) / 2) ≤
      (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) / (Real.log 2) ^ ((3 : ℝ) / 2) := by
    rw [← Real.div_rpow (Real.log_nonneg h1_le_inv) hlog2_pos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm_log (by positivity)
  have hB_nn : 0 ≤ Real.sqrt (absCorrSum P X σ n) / (n : ℝ) := by positivity
  have hgrid_bd : empiricalProcessSize P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) ≤
      indicatorChainingConst *
        ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) * (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))) := by
    refine (empiricalProcessSize_dyadicGridFinset_le hX hσ hLaw hn hm1).trans ?_
    have hc1 : 2 * Real.sqrt 6 / (Real.log 2) ^ ((3 : ℝ) / 2) ≤ indicatorChainingConst :=
      le_max_left _ _
    calc (2 * Real.sqrt 6) * (m : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))
        ≤ (2 * Real.sqrt 6) *
            ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) / (Real.log 2) ^ ((3 : ℝ) / 2)) *
            (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by gcongr
      _ = (2 * Real.sqrt 6 / (Real.log 2) ^ ((3 : ℝ) / 2)) *
            ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) *
              (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))) := by ring
      _ ≤ indicatorChainingConst *
            ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) *
              (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))) := by
          gcongr
          exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg h1_le_inv) _) hB_nn
  have hc2 : 2 ≤ indicatorChainingConst := le_max_right _ _
  calc empiricalProcessSize P X n (indicatorClass γ)
      ≤ empiricalProcessSize P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) + 2 * δ := hint_mono
    _ ≤ indicatorChainingConst *
          ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) * (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))) +
          indicatorChainingConst * δ := by gcongr
    _ = indicatorChainingConst *
          ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) *
            (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) + δ) := by
        ring

/-- Nonnegative-correlation specialization of Lemma 5.2 using `signedCorrSum` (`Δ_n`). -/
theorem empiricalProcessSize_indicatorClass_le_of_nonneg_corr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {n : ℕ} (hn : 0 < n) (hcorr : ∀ i < n, ∀ j < n, 0 ≤ corrEntry P X σ i j)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) ≤
      indicatorChainingConst *
        ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) *
          (Real.sqrt (signedCorrSum P X σ n) / (n : ℝ)) + δ) := by
  rw [← absCorrSum_eq_signedCorrSum_of_nonneg hcorr]
  exact empiricalProcessSize_indicatorClass_le_of_le_half hX hσ hLaw hn hδ0 hδ1

/-! ### 2. Polynomial-Exponent and Little-$o$ Convergence Rates (Theorem 5.3) -/

private lemma rpow_optimize_step {p : ℕ} (hp : 1 ≤ p) {B : ℝ} (hB0 : 0 < B)
    (hB1 : B ≤ (1 / 2 : ℝ) ^ (((2 * (p : ℝ) + 3) / (2 * (p : ℝ))))) :
    let θ : ℝ := (2 * (p : ℝ)) / (2 * (p : ℝ) + 3)
    0 < B ^ θ ∧ B ^ θ ≤ 1 / 2 ∧
      (Real.log (1 / (B ^ θ))) ^ ((3 : ℝ) / 2) * B + B ^ θ ≤
        ((p : ℝ) ^ ((3 : ℝ) / 2) + 1) * B ^ θ := by
  intro θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hden_pos : (0 : ℝ) < 2 * (p : ℝ) + 3 := by linarith
  have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
  have hδ_pos : 0 < B ^ θ := Real.rpow_pos_of_pos hB0 θ
  have hδ_le : B ^ θ ≤ 1 / 2 := by
    have h1 := Real.rpow_le_rpow hB0.le hB1 hθ_pos.le
    rw [← Real.rpow_mul (by norm_num)] at h1
    have hexp : ((2 * (p : ℝ) + 3) / (2 * (p : ℝ))) * θ = 1 := by
      dsimp only [θ]; field_simp [hp_pos.ne', hden_pos.ne']
    rwa [hexp, Real.rpow_one] at h1
  refine ⟨hδ_pos, hδ_le, ?_⟩
  let u : ℝ := 1 / B ^ θ
  have hu_ge1 : 1 ≤ u := (one_le_div hδ_pos).mpr (hδ_le.trans (by norm_num))
  have hlog_u : Real.log u ≤ u ^ (1 / (p : ℝ)) * (p : ℝ) := by
    have hu_rpow_pos : 0 < u ^ (1 / (p : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have h1 := Real.log_le_sub_one_of_pos hu_rpow_pos
    rw [Real.log_rpow (by positivity), one_div_mul_eq_div, div_le_iff₀ hp_pos] at h1
    nlinarith
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge1
  have hrpow_log : (Real.log u) ^ ((3 : ℝ) / 2) ≤
      (p : ℝ) ^ ((3 : ℝ) / 2) * (u ^ (1 / (p : ℝ))) ^ ((3 : ℝ) / 2) := by
    calc (Real.log u) ^ ((3 : ℝ) / 2)
        ≤ (u ^ (1 / (p : ℝ)) * (p : ℝ)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hlog_nn hlog_u (by positivity)
      _ = (p : ℝ) ^ ((3 : ℝ) / 2) * (u ^ (1 / (p : ℝ))) ^ ((3 : ℝ) / 2) := by
          rw [Real.mul_rpow (by positivity) hp_pos.le, mul_comm]
  have hu_pow_B : (u ^ (1 / (p : ℝ))) ^ ((3 : ℝ) / 2) * B = B ^ θ := by
    dsimp only [u]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg hB0.le, ← Real.rpow_mul hB0.le, ← Real.rpow_add_one hB0.ne']
    congr 1
    dsimp only [θ]
    field_simp [hp_pos.ne', hden_pos.ne']
    ring
  calc (Real.log (1 / B ^ θ)) ^ ((3 : ℝ) / 2) * B + B ^ θ
      ≤ ((p : ℝ) ^ ((3 : ℝ) / 2) * (u ^ (1 / (p : ℝ))) ^ ((3 : ℝ) / 2)) * B + B ^ θ := by
        gcongr
    _ = (p : ℝ) ^ ((3 : ℝ) / 2) * ((u ^ (1 / (p : ℝ))) ^ ((3 : ℝ) / 2) * B) + B ^ θ := by ring
    _ = ((p : ℝ) ^ ((3 : ℝ) / 2) + 1) * B ^ θ := by rw [hu_pow_B]; ring

/-- **Explicit polynomial-exponent bound for indicators (Theorem 5.3, quantitative form)**:
for every `0 < ε < 1`, there exist `η ∈ (ε, 1)` and `C > 0` (depending only on `ε`) such that
whenever `√(absCorrSum P X σ n) / n ≤ 1`,
`empiricalProcessSize P X n (indicatorClass γ) ≤ C * (√(absCorrSum P X σ n) / n) ^ η`. -/
theorem empiricalProcessSize_indicatorClass_le_rpow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (η C : ℝ), ε < η ∧ η < 1 ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ},
        IsGaussianProcess X P → ∀ {σ : ℝ} (hσ : 0 < σ),
        (∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P) →
        ∀ {n : ℕ}, 0 < n →
        Real.sqrt (absCorrSum P X σ n) / (n : ℝ) ≤ 1 →
        empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) ≤
          C * (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) ^ η := by
  let p : ℕ := Nat.ceil (3 * ε / (2 * (1 - ε))) + 1
  have hp1 : 1 ≤ p := Nat.le_add_left 1 _
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hp_gt : 3 * ε / (2 * (1 - ε)) < (p : ℝ) := by
    have hceil : 3 * ε / (2 * (1 - ε)) ≤ (Nat.ceil (3 * ε / (2 * (1 - ε))) : ℝ) := Nat.le_ceil _
    have hcast : (p : ℝ) = (Nat.ceil (3 * ε / (2 * (1 - ε))) : ℝ) + 1 := by
      dsimp only [p]; push_cast; rfl
    linarith
  let η : ℝ := (2 * (p : ℝ)) / (2 * (p : ℝ) + 3)
  have hden_pos : 0 < 2 * (p : ℝ) + 3 := by linarith
  have hη_gt : ε < η := by
    dsimp only [η]
    rw [lt_div_iff₀ hden_pos]
    have h1 := (div_lt_iff₀ (by linarith : 0 < 2 * (1 - ε))).mp hp_gt
    nlinarith
  have hη_lt : η < 1 := by
    dsimp only [η]; rw [div_lt_one hden_pos]; linarith
  let threshold : ℝ := (1 / 2 : ℝ) ^ (((2 * (p : ℝ) + 3) / (2 * (p : ℝ))))
  have hthresh_pos : 0 < threshold := Real.rpow_pos_of_pos (by norm_num) _
  let C_hi : ℝ := indicatorChainingConst * ((Real.log 2) ^ ((3 : ℝ) / 2) + 1 / 2) / threshold ^ η
  let C : ℝ := max (indicatorChainingConst * ((p : ℝ) ^ ((3 : ℝ) / 2) + 1)) C_hi
  have hC_hi_pos : 0 < C_hi := by
    have := indicatorChainingConst_pos
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_hi_pos (le_max_right _ _)
  refine ⟨η, C, hη_gt, hη_lt, hC_pos, fun {Ω} _ {P} {X} hX {σ} hσ hLaw {n} hn hB_le1 ↦ ?_⟩
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let B : ℝ := Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
  have hB_pos : 0 < B := div_pos (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (Nat.cast_pos.mpr hn) (le_absCorrSum_of_hasLaw hσ hLaw)))
    (Nat.cast_pos.mpr hn)
  by_cases hB_small : B ≤ threshold
  · obtain ⟨hδ0, hδ1, hopt⟩ := rpow_optimize_step hp1 hB_pos hB_small
    refine (empiricalProcessSize_indicatorClass_le_of_le_half hX hσ hLaw hn hδ0 hδ1).trans ?_
    calc indicatorChainingConst * ((Real.log (1 / B ^ η)) ^ ((3 : ℝ) / 2) * B + B ^ η)
        ≤ indicatorChainingConst * (((p : ℝ) ^ ((3 : ℝ) / 2) + 1) * B ^ η) := by
          gcongr
          exact indicatorChainingConst_pos.le
      _ = (indicatorChainingConst * ((p : ℝ) ^ ((3 : ℝ) / 2) + 1)) * B ^ η := by ring
      _ ≤ C * B ^ η := by gcongr; exact le_max_left _ _
  · push Not at hB_small
    have hhalf := empiricalProcessSize_indicatorClass_le_of_le_half hX hσ hLaw hn
      (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    have hdiv1 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hdiv1] at hhalf
    have hlog_nn : 0 ≤ (Real.log 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_nonneg (Real.log_nonneg one_le_two) _
    have hbd_const : empiricalProcessSize P X n
        (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) ≤
        indicatorChainingConst * ((Real.log 2) ^ ((3 : ℝ) / 2) + 1 / 2) := by
      refine hhalf.trans ?_
      have h1 : (Real.log 2) ^ ((3 : ℝ) / 2) * B ≤ (Real.log 2) ^ ((3 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hB_le1 hlog_nn
      have h2 := indicatorChainingConst_pos.le
      nlinarith
    have hthresh_rpow : threshold ^ η ≤ B ^ η :=
      Real.rpow_le_rpow hthresh_pos.le hB_small.le (hε0.trans hη_gt).le
    calc empiricalProcessSize P X n (indicatorClass _)
        ≤ indicatorChainingConst * ((Real.log 2) ^ ((3 : ℝ) / 2) + 1 / 2) := hbd_const
      _ = C_hi * threshold ^ η := by
          dsimp only [C_hi]; field_simp [(Real.rpow_pos_of_pos hthresh_pos η).ne']
      _ ≤ C * B ^ η := by
          exact mul_le_mul (le_max_right _ _) hthresh_rpow (by positivity) hC_pos.le

/-- **Asymptotic little-$o$ convergence rate for indicators (Theorem 5.3)**:
for every `0 < ε < 1`, whenever `√(absCorrSum P X σ n) / n → 0` as `n → ∞`,
`empiricalProcessSize P X n (indicatorClass γ) / (√(absCorrSum P X σ n) / n) ^ ε → 0`. -/
theorem tendsto_empiricalProcessSize_indicatorClass_div_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    (hB_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
      empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) /
        (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) ^ ε) atTop (𝓝 0) := by
  obtain ⟨η, C, hη_gt, _, hC_pos, hbd⟩ := empiricalProcessSize_indicatorClass_le_rpow hε0 hε1
  let B : ℕ → ℝ := fun n ↦ Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
  have hB_pos : ∀ n ≥ 1, 0 < B n := fun n hn ↦ div_pos (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (Nat.cast_pos.mpr hn) (le_absCorrSum_of_hasLaw hσ hLaw)))
    (Nat.cast_pos.mpr hn)
  have hev_le1 : ∀ᶠ n in atTop, B n ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hB_lim) 1 zero_lt_one] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    exact hn.le
  have hev_bound : ∀ᶠ n in atTop,
      empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) /
        (B n) ^ ε ≤ C * (B n) ^ (η - ε) := by
    filter_upwards [eventually_ge_atTop 1, hev_le1] with n hn1 hBn1
    have hBp := hB_pos n hn1
    have h1 := hbd hX hσ hLaw hn1 hBn1
    calc empiricalProcessSize P X n (indicatorClass _) / (B n) ^ ε
        ≤ (C * (B n) ^ η) / (B n) ^ ε := div_le_div_of_nonneg_right h1 (by positivity)
      _ = C * ((B n) ^ η / (B n) ^ ε) := mul_div_assoc _ _ _
      _ = C * (B n) ^ (η - ε) := by rw [← Real.rpow_sub hBp]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ C * (B n) ^ (η - ε)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (B n) ^ (η - ε)) atTop (𝓝 ((0 : ℝ) ^ (η - ε))) :=
      hB_lim.rpow_const (Or.inr (sub_pos.mpr hη_gt).le)
    rw [Real.zero_rpow (sub_pos.mpr hη_gt).ne'] at h0
    simpa using h0.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ hev_bound
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact div_nonneg (empiricalProcessSize_nonneg P X n _) (by positivity)

/-- **Near-parametric `o(n^{-1/2 + ε})` rate under linear correlation growth**:
whenever `absCorrSum P X σ n ≤ M * n` for all `n ≥ 1` (e.g., summable pairwise correlations or
short-range dependence), for every `0 < ε < 1 / 2`,
`empiricalProcessSize P X n (indicatorClass γ) / n ^ (-1/2 + ε) → 0` as `n → ∞`. -/
theorem tendsto_empiricalProcessSize_indicatorClass_div_nat_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {M : ℝ} (hM : 0 < M) (hcorr_lin : ∀ n ≥ 1, absCorrSum P X σ n ≤ M * (n : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) /
        (n : ℝ) ^ (-(1 / 2 : ℝ) + ε)) atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun n ↦ Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
  have hB_le : ∀ n ≥ 1, B n ≤ Real.sqrt M * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [B]
    calc Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
        ≤ Real.sqrt (M * (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hcorr_lin n hn)) hn_pos.le
      _ = (Real.sqrt M * Real.sqrt (n : ℝ)) / (n : ℝ) := by rw [Real.sqrt_mul hM.le]
      _ = Real.sqrt M * ((n : ℝ) ^ ((1 / 2 : ℝ)) * (n : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.sqrt_eq_rpow (n : ℝ), div_eq_mul_inv, Real.rpow_neg_one, mul_assoc]
      _ = Real.sqrt M * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hnat_lim : Tendsto (fun n : ℕ ↦ Real.sqrt M * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul (Real.sqrt M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnat_lim
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hB_le n hn
  let α : ℝ := 1 - 2 * ε
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  have hmain := tendsto_empiricalProcessSize_indicatorClass_div_rpow hX hσ hLaw hB_lim hα0 hα1
  have hmain_mul : Tendsto (fun n : ℕ ↦
      (empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) /
        (B n) ^ α) * (Real.sqrt M) ^ α) atTop (𝓝 0) := by
    simpa using hmain.mul_const ((Real.sqrt M) ^ α)
  have hev_le : ∀ᶠ n in atTop,
      empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) /
        (n : ℝ) ^ (-(1 / 2 : ℝ) + ε) ≤
      (empiricalProcessSize P X n (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le))) /
        (B n) ^ α) * (Real.sqrt M) ^ α := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hBp : 0 < B n := div_pos (Real.sqrt_pos.mpr
      (lt_of_lt_of_le (Nat.cast_pos.mpr hn) (le_absCorrSum_of_hasLaw hσ hLaw))) hn_pos
    have hBrpow : (B n) ^ α ≤ (Real.sqrt M) ^ α * (n : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
      calc (B n) ^ α
          ≤ (Real.sqrt M * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ α :=
            Real.rpow_le_rpow hBp.le (hB_le n hn) hα0.le
        _ = (Real.sqrt M) ^ α * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ α :=
            Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt M) ^ α * (n : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 2; dsimp only [α]; ring
    have hsize_nn := empiricalProcessSize_nonneg P X n
      (indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le)))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc empiricalProcessSize P X n (indicatorClass _) * (B n) ^ α
        ≤ empiricalProcessSize P X n (indicatorClass _) *
            ((Real.sqrt M) ^ α * (n : ℝ) ^ (-(1 / 2 : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_left hBrpow hsize_nn
      _ = empiricalProcessSize P X n (indicatorClass _) * (Real.sqrt M) ^ α *
            (n : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain_mul ?_ hev_le
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_nonneg (empiricalProcessSize_nonneg P X n _) (by positivity)

end Papers.arxiv_2303_11635
