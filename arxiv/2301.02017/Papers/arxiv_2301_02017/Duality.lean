module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.IntegralRepr

/-!
# $L_1$-$L_\infty$ Duality on Zero-Mean Functions on `AddCircle (2 * π)`

This module establishes the duality relation `\eqref{f4}` from `arXiv:2301.02017`:
for every continuous `2π`-periodic function `K : C(AddCircle (2 * π), ℝ)`,
$$\sup_{\varphi \in B_1^0} \int K(t)\varphi(t)\,dt
  = \inf_{\lambda \in \mathbb{R}} \|K - \lambda\|_C$$
via a direct two-spike test function construction using `AddCircle.volume_closedBall`.

## Source correspondence

* `main.tex` (`arXiv:2301.02017`, ).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Finset Real

public section

local instance instFactTwoPiPosDuality : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Exact formula for best constant approximation on `AddCircle (2 * π)`:
`⨅ lam : ℝ, ‖K - ContinuousMap.const _ lam‖ = (K tMax - K tMin) / 2` for global extrema `tMax`,
`tMin`. -/
theorem exists_isMaxOn_isMinOn_iInf_norm_sub_const (K : C(AddCircle (2 * Real.pi), ℝ)) :
    ∃ tMax tMin : AddCircle (2 * Real.pi),
      IsMaxOn K Set.univ tMax ∧ IsMinOn K Set.univ tMin ∧
        (⨅ lam : ℝ, ‖K - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖) =
          (K tMax - K tMin) / 2 := by
  obtain ⟨tMax, -, hMax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty K.continuous.continuousOn
  obtain ⟨tMin, -, hMin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty K.continuous.continuousOn
  refine ⟨tMax, tMin, hMax, hMin, le_antisymm ?_ ?_⟩
  · let lam₀ : ℝ := (K tMax + K tMin) / 2
    have hbdd : BddBelow (Set.range fun lam : ℝ ↦
        ‖K - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖) :=
      ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ norm_nonneg _⟩
    refine (ciInf_le hbdd lam₀).trans ?_
    rw [ContinuousMap.norm_eq_iSup_norm]
    refine ciSup_le fun t ↦ ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs]
    have ht_le : K t ≤ K tMax := hMax (Set.mem_univ t)
    have ht_ge : K tMin ≤ K t := hMin (Set.mem_univ t)
    rw [abs_le]
    constructor <;> dsimp only [lam₀] <;> linarith
  · refine le_ciInf fun lam ↦ ?_
    have h1 : |K tMax - lam| ≤ ‖K - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ := by
      simpa [Real.norm_eq_abs] using (K - ContinuousMap.const _ lam).norm_coe_le_norm tMax
    have h2 : |K tMin - lam| ≤ ‖K - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ := by
      simpa [Real.norm_eq_abs] using (K - ContinuousMap.const _ lam).norm_coe_le_norm tMin
    have hsub : K tMax - K tMin ≤ |K tMax - lam| + |K tMin - lam| := by
      calc K tMax - K tMin = (K tMax - lam) - (K tMin - lam) := by ring
        _ ≤ |K tMax - lam| + |K tMin - lam| := by
          linarith [le_abs_self (K tMax - lam), neg_le_abs (K tMin - lam)]
    linarith

/-- Two-spike zero-mean $L_1$ unit-ball approximation for duality `\eqref{f4}`:
for any `K : C(AddCircle (2 * π), ℝ)` and `ε > 0`, there is `φ ∈ L₁` with `∫ φ = 0`, `‖φ‖ ≤ 1`,
and `(⨅ lam, ‖K - const lam‖) - ε ≤ ∫ t, K t * φ t`. -/
theorem exists_unitBall_zeroMean_integral_ge (K : C(AddCircle (2 * Real.pi), ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))),
      (∫ t : AddCircle (2 * Real.pi), φ t = 0) ∧ ‖φ‖ ≤ 1 ∧
        (⨅ lam : ℝ, ‖K - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖) - ε ≤
          ∫ t : AddCircle (2 * Real.pi), K t * φ t := by
  obtain ⟨tMax, tMin, _, _, hI⟩ := exists_isMaxOn_isMinOn_iInf_norm_sub_const K
  obtain ⟨δ₁, hδ₁, hc₁⟩ :=
    Metric.continuousAt_iff.mp (K.continuous.continuousAt (x := tMax)) ε hε
  obtain ⟨δ₂, hδ₂, hc₂⟩ :=
    Metric.continuousAt_iff.mp (K.continuous.continuousAt (x := tMin)) ε hε
  let r : ℝ := min (Real.pi / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr_pi : 2 * r ≤ 2 * Real.pi := by
    have hr1 : r ≤ Real.pi / 2 := min_le_left _ _
    linarith
  have hr_d1 : r < δ₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hr_d2 : r < δ₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  let B₁ : Set (AddCircle (2 * Real.pi)) := Metric.closedBall tMax r
  let B₂ : Set (AddCircle (2 * Real.pi)) := Metric.closedBall tMin r
  let w : ℝ := 1 / (4 * r)
  have hw_pos : 0 < w := by positivity
  let g₁ : AddCircle (2 * Real.pi) → ℝ := B₁.indicator (fun _ ↦ w)
  let g₂ : AddCircle (2 * Real.pi) → ℝ := B₂.indicator (fun _ ↦ w)
  let g : AddCircle (2 * Real.pi) → ℝ := fun t ↦ g₁ t - g₂ t
  have hB₁_m : MeasurableSet B₁ := isClosed_closedBall.measurableSet
  have hB₂_m : MeasurableSet B₂ := isClosed_closedBall.measurableSet
  have hg_m : Measurable g :=
    (measurable_const.indicator hB₁_m).sub (measurable_const.indicator hB₂_m)
  have hg_bound : ∀ t : AddCircle (2 * Real.pi), ‖g t‖ ≤ w := fun t ↦ by
    rw [Real.norm_eq_abs]
    have hg1_r : 0 ≤ g₁ t ∧ g₁ t ≤ w := by
      dsimp only [g₁, Set.indicator]
      split_ifs <;> [exact ⟨hw_pos.le, le_rfl⟩; exact ⟨le_rfl, hw_pos.le⟩]
    have hg2_r : 0 ≤ g₂ t ∧ g₂ t ≤ w := by
      dsimp only [g₂, Set.indicator]
      split_ifs <;> [exact ⟨hw_pos.le, le_rfl⟩; exact ⟨le_rfl, hw_pos.le⟩]
    rw [abs_le]
    constructor <;> dsimp only [g] <;> linarith
  have hmemLp : MemLp g 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    MemLp.of_bound hg_m.aestronglyMeasurable w (Filter.Eventually.of_forall hg_bound)
  let φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) := hmemLp.toLp g
  have hφ_ae : (φ : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] g := hmemLp.coeFn_toLp
  have hvol1 : volume B₁ = ENNReal.ofReal (2 * r) := by
    rw [AddCircle.volume_closedBall, min_eq_right hr_pi]
  have hvol2 : volume B₂ = ENNReal.ofReal (2 * r) := by
    rw [AddCircle.volume_closedBall, min_eq_right hr_pi]
  have hvol1_real : volume.real B₁ = 2 * r := by
    rw [Measure.real, hvol1, ENNReal.toReal_ofReal (by positivity)]
  have hvol2_real : volume.real B₂ = 2 * r := by
    rw [Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
  have hint_g₁ : Integrable g₁ := by
    rw [integrable_indicator_iff hB₁_m]
    exact integrableOn_const (by rw [hvol1]; exact ENNReal.ofReal_ne_top)
  have hint_g₂ : Integrable g₂ := by
    rw [integrable_indicator_iff hB₂_m]
    exact integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  have hint1 : ∫ t, g₁ t = 1 / 2 := by
    rw [integral_indicator hB₁_m, setIntegral_const, smul_eq_mul, hvol1_real]
    dsimp only [w]
    field_simp [hr_pos.ne']; norm_num
  have hint2 : ∫ t, g₂ t = 1 / 2 := by
    rw [integral_indicator hB₂_m, setIntegral_const, smul_eq_mul, hvol2_real]
    dsimp only [w]
    field_simp [hr_pos.ne']; norm_num
  have hmean : ∫ t : AddCircle (2 * Real.pi), φ t = 0 := by
    rw [integral_congr_ae hφ_ae]
    change ∫ t, (g₁ t - g₂ t) = 0
    rw [integral_sub hint_g₁ hint_g₂, hint1, hint2, sub_self]
  have hnorm : ‖φ‖ ≤ 1 := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    have hae_norm : (fun t ↦ ‖φ t‖) =ᵐ[volume] fun t ↦ |g t| := by
      filter_upwards [hφ_ae] with t ht
      rw [ht, Real.norm_eq_abs]
    rw [integral_congr_ae hae_norm]
    have htri_pt : ∀ t, |g t| ≤ g₁ t + g₂ t := fun t ↦ by
      have h1 : 0 ≤ g₁ t := by dsimp only [g₁, Set.indicator]; split_ifs <;> positivity
      have h2 : 0 ≤ g₂ t := by dsimp only [g₂, Set.indicator]; split_ifs <;> positivity
      calc |g₁ t - g₂ t| ≤ |g₁ t| + |g₂ t| := abs_sub _ _
        _ = g₁ t + g₂ t := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
    have hint_abs : Integrable (fun t ↦ |g t|) :=
      (hmemLp.integrable le_rfl).norm.congr (Filter.Eventually.of_forall fun t ↦ Real.norm_eq_abs _)
    calc ∫ t, |g t| ≤ ∫ t, (g₁ t + g₂ t) := integral_mono hint_abs (hint_g₁.add hint_g₂) htri_pt
      _ = (∫ t, g₁ t) + ∫ t, g₂ t := integral_add hint_g₁ hint_g₂
      _ = 1 := by rw [hint1, hint2]; norm_num
  have hKg1_int : Integrable (fun t ↦ K t * g₁ t) :=
    hint_g₁.bdd_mul K.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ K.norm_coe_le_norm t)
  have hKg2_int : Integrable (fun t ↦ K t * g₂ t) :=
    hint_g₂.bdd_mul K.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ K.norm_coe_le_norm t)
  have hKg_eq : (∫ t, K t * φ t) = (∫ t, K t * g₁ t) - ∫ t, K t * g₂ t := by
    have hae_K : (fun t ↦ K t * φ t) =ᵐ[volume] fun t ↦ K t * g₁ t - K t * g₂ t := by
      filter_upwards [hφ_ae] with t ht
      rw [ht]
      change K t * (g₁ t - g₂ t) = K t * g₁ t - K t * g₂ t
      ring
    rw [integral_congr_ae hae_K, integral_sub hKg1_int hKg2_int]
  have hlo1 : (K tMax - ε) / 2 ≤ ∫ t, K t * g₁ t := by
    have hconst_int : Integrable (B₁.indicator fun _ ↦ (K tMax - ε) * w) := by
      rw [integrable_indicator_iff hB₁_m]
      exact integrableOn_const (by rw [hvol1]; exact ENNReal.ofReal_ne_top)
    have hpt1 : ∀ t, B₁.indicator (fun _ ↦ (K tMax - ε) * w) t ≤ K t * g₁ t := by
      intro t
      by_cases ht : t ∈ B₁
      · have hdist : dist t tMax < δ₁ := (Metric.mem_closedBall.mp ht).trans_lt hr_d1
        have hKt := Real.dist_eq (K t) (K tMax) ▸ hc₁ hdist
        have hK_ge : K tMax - ε ≤ K t := by linarith [(abs_lt.mp hKt).1]
        simp only [g₁, ht, Set.indicator_of_mem]
        exact mul_le_mul_of_nonneg_right hK_ge hw_pos.le
      · simp [g₁, ht]
    calc (K tMax - ε) / 2 = ((K tMax - ε) * w) * (2 * r) := by
          dsimp only [w]; field_simp [hr_pos.ne']; norm_num
      _ = ∫ t, B₁.indicator (fun _ ↦ (K tMax - ε) * w) t := by
          rw [integral_indicator hB₁_m, setIntegral_const, smul_eq_mul, hvol1_real, mul_comm]
      _ ≤ ∫ t, K t * g₁ t := integral_mono hconst_int hKg1_int hpt1
  have hhi2 : ∫ t, K t * g₂ t ≤ (K tMin + ε) / 2 := by
    have hconst_int : Integrable (B₂.indicator fun _ ↦ (K tMin + ε) * w) := by
      rw [integrable_indicator_iff hB₂_m]
      exact integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
    have hpt2 : ∀ t, K t * g₂ t ≤ B₂.indicator (fun _ ↦ (K tMin + ε) * w) t := by
      intro t
      by_cases ht : t ∈ B₂
      · have hdist : dist t tMin < δ₂ := (Metric.mem_closedBall.mp ht).trans_lt hr_d2
        have hKt := Real.dist_eq (K t) (K tMin) ▸ hc₂ hdist
        have hK_le : K t ≤ K tMin + ε := by linarith [(abs_lt.mp hKt).2]
        simp only [g₂, ht, Set.indicator_of_mem]
        exact mul_le_mul_of_nonneg_right hK_le hw_pos.le
      · simp [g₂, ht]
    calc ∫ t, K t * g₂ t ≤ ∫ t, B₂.indicator (fun _ ↦ (K tMin + ε) * w) t :=
          integral_mono hKg2_int hconst_int hpt2
      _ = ((K tMin + ε) * w) * (2 * r) := by
          rw [integral_indicator hB₂_m, setIntegral_const, smul_eq_mul, hvol2_real, mul_comm]
      _ = (K tMin + ε) / 2 := by
          dsimp only [w]; field_simp [hr_pos.ne']; norm_num
  refine ⟨φ, hmean, hnorm, ?_⟩
  rw [hI]
  linarith [hKg_eq]

/-- $L_1$-$L_\infty$ Duality `\eqref{f4}`:
`sSup { ∫ t, K t * φ t | φ ∈ B₁⁰ } = ⨅ lam : ℝ, ‖K - ContinuousMap.const _ lam‖`. -/
theorem sSup_integral_unitBall_zeroMean_eq (K : C(AddCircle (2 * Real.pi), ℝ)) :
    sSup { r : ℝ | ∃ φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))),
      (∫ t : AddCircle (2 * Real.pi), φ t = 0) ∧ ‖φ‖ ≤ 1 ∧
        r = ∫ t : AddCircle (2 * Real.pi), K t * φ t } =
      ⨅ lam : ℝ, ‖K - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ := by
  let S : Set ℝ := { r : ℝ | ∃ φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))),
    (∫ t : AddCircle (2 * Real.pi), φ t = 0) ∧ ‖φ‖ ≤ 1 ∧
      r = ∫ t : AddCircle (2 * Real.pi), K t * φ t }
  have hS_ne : S.Nonempty := ⟨0, 0, by
      have hz := Lp.coeFn_zero ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))
      exact integral_eq_zero_of_ae hz, by simp, by
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))] with t ht
      rw [ht, Pi.zero_apply, mul_zero]⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖K‖, fun r ⟨φ, _, hφ, hr⟩ ↦ ?_⟩
    rw [hr]
    calc ∫ t, K t * φ t ≤ |∫ t, K t * φ t| := le_abs_self _
      _ ≤ ‖K‖ * ‖φ‖ := norm_integral_mul_kernel_self_le K φ
      _ ≤ ‖K‖ * 1 := mul_le_mul_of_nonneg_left hφ (norm_nonneg K)
      _ = ‖K‖ := mul_one _
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne fun r ⟨φ, hmean, hnorm, hr⟩ ↦ ?_
    rw [hr]
    refine le_ciInf fun lam ↦ ?_
    have hint_lam : Integrable (fun t : AddCircle (2 * Real.pi) ↦ lam * φ t) :=
      (L1.integrable_coeFn φ).const_mul lam
    have hshift : (∫ t, K t * φ t) = ∫ t, (K t - lam) * φ t := by
      have hlam_zero : ∫ t, lam * φ t = 0 := by
        rw [integral_const_mul, hmean, mul_zero]
      rw [← sub_zero (∫ t, K t * φ t), ← hlam_zero,
        ← integral_sub (integrable_continuous_mul_lp_self K φ) hint_lam]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      ring
    rw [hshift]
    let Klam : C(AddCircle (2 * Real.pi), ℝ) := K - ContinuousMap.const _ lam
    calc ∫ t, (K t - lam) * φ t ≤ |∫ t, Klam t * φ t| := le_abs_self _
      _ ≤ ‖Klam‖ * ‖φ‖ := norm_integral_mul_kernel_self_le Klam φ
      _ ≤ ‖Klam‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg Klam)
      _ = ‖Klam‖ := mul_one _
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨φ, hmean, hnorm, hge⟩ := exists_unitBall_zeroMean_integral_ge K hε
    have hmem : (∫ t, K t * φ t) ∈ S := ⟨φ, hmean, hnorm, rfl⟩
    linarith [le_csSup hS_bdd hmem]

end

end

end Papers.arxiv_2301_02017
