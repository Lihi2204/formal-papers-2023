module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v2), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_03229.SmoothRateEquiv

import TauCeti.Probability.Density

/-!
# Uniform Concentration for Smoothed LAD Hessian Components

Probability filter bridge, entrywise Hessian expansion, weighted Bernstein concentration, and
uniform-in-parameter bounds for the first- and second-derivative components of the rescaled
smoothed LAD Hessian on shrinking `freqScale` neighborhoods of `θ₀` (`arXiv:2301.03229v2`,
Appendix, Equations `(9)`–`(12)`).

## Main declarations

* `tendsto_measureReal_compl_of_ae_eventually`: converts `a.e.` eventual convergence along
  `atTop ×ˢ atTop` into convergence in probability.
* `rescaledSmoothHessian_observedSignal_eq`: entrywise expansion of `rescaledSmoothHessian` in
  terms of `wScale`, `unitPartial`, and `unitSecondPartial`.
* `prob_abs_avg_weighted_centered_ge_le`: exponential Bernstein tail bound for weighted centered
  sample averages of bounded functions of independent noise variables.
* `exists_delta_tendsto_measureReal_sup_hessian_secondPart`: uniform convergence in probability
  to `0` of the second-partial term in `rescaledSmoothHessian`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

private lemma observedSignal_eq {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) : observedSignal θ₀ ε t s ω = sinusoidSignal θ₀ t s + ε (t, s) ω := rfl

private lemma abs_coord_le_norm {p : ℕ} (v : Param p) (x : Fin p × Fin 4) : |v x| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x

private lemma tendsto_mul_atTop_prod :
    Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * q.2) (atTop ×ˢ atTop) atTop :=
  Filter.Tendsto.atTop_mul_atTop₀
    (tendsto_natCast_atTop_atTop.comp tendsto_fst)
    (tendsto_natCast_atTop_atTop.comp tendsto_snd)

private lemma rpow_poly_mul_exp_neg_rpow_tendsto_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c * x ^ ((1 : ℝ) / 4))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ (1 / c) ^ (4 * k) * ((c * y) ^ (4 * k) * Real.exp (-(c * y))))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * k)).comp
        (tendsto_id.const_mul_atTop hc)).const_mul ((1 / c) ^ (4 * k))
  have h2 := h1.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦
      mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hpow : (x ^ ((1 : ℝ) / 4)) ^ (4 * k) = x ^ k := by
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) (4 * k), ← Real.rpow_mul hx,
      show ((1 : ℝ) / 4) * ((4 * k : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hcoeff : (1 / c) ^ (4 * k) * (c * x ^ ((1 : ℝ) / 4)) ^ (4 * k) =
      (x ^ ((1 : ℝ) / 4)) ^ (4 * k) := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc.ne', one_pow, one_mul]
  dsimp only [Function.comp_def]
  have hmul_eq : x ^ k * Real.exp (-c * x ^ ((1 : ℝ) / 4)) =
      (1 / c) ^ (4 * k) * ((c * x ^ ((1 : ℝ) / 4)) ^ (4 * k) *
        Real.exp (-(c * x ^ ((1 : ℝ) / 4)))) := by
    rw [← mul_assoc ((1 / c) ^ (4 * k)), hcoeff, hpow, neg_mul]
  rw [hmul_eq]

/-! ### 1. Filter bridge, Hessian expansion, and weighted Bernstein concentration -/

/-- If `E q ω` is measurable and holds eventually in `atTop ×ˢ atTop` for `P`-almost every `ω`,
then `P.real {ω | ¬ E q ω}` converges to `0` along `atTop ×ˢ atTop`. -/
theorem tendsto_measureReal_compl_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ × ℕ → Ω → Prop}
    (hE_meas : ∀ q : ℕ × ℕ, MeasurableSet {ω | E q ω})
    (hae : ∀ᵐ ω ∂P, ∀ᶠ q in (atTop : Filter ℕ) ×ˢ atTop, E q ω) :
    Tendsto (fun q : ℕ × ℕ ↦ P.real {ω | ¬ E q ω}) (atTop ×ˢ atTop) (𝓝 0) := by
  let B : ℕ → Set Ω := fun N ↦ {ω | ∃ q : ℕ × ℕ, N ≤ q.1 ∧ N ≤ q.2 ∧ ¬ E q ω}
  have hB_meas : ∀ N : ℕ, MeasurableSet (B N) := fun N ↦ by
    have heq : B N = ⋃ q : {q : ℕ × ℕ // N ≤ q.1 ∧ N ≤ q.2}, {ω | ¬ E q.1 ω} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop, Prod.exists]
      exact ⟨fun ⟨a, b, h1, h2, hE⟩ ↦ ⟨a, b, ⟨h1, h2⟩, hE⟩,
        fun ⟨a, b, ⟨h1, h2⟩, hE⟩ ↦ ⟨a, b, h1, h2, hE⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun q ↦ (hE_meas q.1).compl
  have hB_anti : Antitone B := fun m n hmn ω ⟨q, h1, h2, hE⟩ ↦ ⟨q, hmn.trans h1, hmn.trans h2, hE⟩
  have hB_inter : ⋂ N : ℕ, B N ⊆ {ω | ¬ ∀ᶠ q in (atTop : Filter ℕ) ×ˢ atTop, E q ω} := by
    intro ω hω hev
    obtain ⟨p₁, hp₁, p₂, hp₂, hiff⟩ := Filter.eventually_prod_iff.mp hev
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hp₁
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hp₂
    obtain ⟨q, h1, h2, hE⟩ := Set.mem_iInter.mp hω (max N₁ N₂)
    exact hE (hiff (hN₁ q.1 ((le_max_left N₁ N₂).trans h1))
      (hN₂ q.2 ((le_max_right N₁ N₂).trans h2)))
  have hB_lim : Tendsto (fun N : ℕ ↦ P (B N)) atTop (𝓝 (P (⋂ N : ℕ, B N))) :=
    tendsto_measure_iInter_atTop (fun N ↦ (hB_meas N).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top P _⟩
  have hnull : P (⋂ N : ℕ, B N) = 0 :=
    measure_mono_null hB_inter (ae_iff.mp hae)
  rw [hnull] at hB_lim
  have hB_real : Tendsto (fun N : ℕ ↦ P.real (B N)) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ⊤)).comp hB_lim
  rw [Metric.tendsto_nhds] at hB_real ⊢
  intro r hr
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hB_real ⊢
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB_real r hr)
  refine (Filter.eventually_prod_iff (p := fun q : ℕ × ℕ ↦ P.real {ω | ¬ E q ω} < r)).mpr
    ⟨fun T ↦ N ≤ T, eventually_ge_atTop N, fun S ↦ N ≤ S, eventually_ge_atTop N,
      fun {T} hT {S} hS ↦ ?_⟩
  have hsub : {ω | ¬ E (T, S) ω} ⊆ B N := fun ω hω ↦ ⟨(T, S), hT, hS, hω⟩
  exact (measureReal_mono hsub).trans_lt (hN N le_rfl)

private lemma invRateFactor_eq {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (j : Fin 4) :
    invRateFactor T S j = (Real.sqrt ((T : ℝ) * S))⁻¹ * (freqFactor T S j)⁻¹ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hT32 : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) ^ ((1 : ℝ) / 2) * T := by
    rw [← Real.rpow_add_one hT_pos.ne']; norm_num
  have hS32 : (S : ℝ) ^ ((3 : ℝ) / 2) = (S : ℝ) ^ ((1 : ℝ) / 2) * S := by
    rw [← Real.rpow_add_one hS_pos.ne']; norm_num
  rw [invRateFactor_def, rateFactor_def, freqFactor_def]
  fin_cases j
  · simp
  · simp
  · dsimp only
    rw [hT32, Real.sqrt_mul hT_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_inv, mul_inv,
      mul_inv]
    ring
  · dsimp only
    rw [hS32, Real.sqrt_mul hT_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_inv, mul_inv,
      mul_inv]
    ring

/-- Entrywise expansion of `rescaledSmoothHessian (observedSignal θ₀ ε)` in terms of `wScale`,
`unitPartial`, and `unitSecondPartial`. -/
lemma rescaledSmoothHessian_observedSignal_eq {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (ω : Ω) (θ : Param p) (x₁ x₂ : Fin p × Fin 4) :
    rescaledSmoothHessian (observedSignal θ₀ ε) T S ω θ x₁ x₂ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (wScale T S t s x₁.2 * wScale T S t s x₂.2) *
          (smoothAbsDeriv2 (smoothRate T S)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
            (unitPartial θ x₁.1 x₁.2 t s * unitPartial θ x₂.1 x₂.2 t s) -
          smoothAbsDeriv (smoothRate T S)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
            (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0)) := by
  have hTS_nn : (0 : ℝ) ≤ (T : ℝ) * S := by positivity
  have hTS_ne : (T : ℝ) * S ≠ 0 := by positivity
  have hpref : ((T * S : ℝ) * (invRateFactor T S x₁.2 * invRateFactor T S x₂.2)) =
      (freqFactor T S x₁.2)⁻¹ * (freqFactor T S x₂.2)⁻¹ := by
    rw [invRateFactor_eq hT hS x₁.2, invRateFactor_eq hT hS x₂.2]
    calc ((T * S : ℝ) * (((Real.sqrt ((T : ℝ) * S))⁻¹ * (freqFactor T S x₁.2)⁻¹) *
            ((Real.sqrt ((T : ℝ) * S))⁻¹ * (freqFactor T S x₂.2)⁻¹)))
        = (((T : ℝ) * S) * ((Real.sqrt ((T : ℝ) * S)) ^ 2)⁻¹) *
            ((freqFactor T S x₁.2)⁻¹ * (freqFactor T S x₂.2)⁻¹) := by
          rw [sq, mul_inv]; ring
      _ = (freqFactor T S x₁.2)⁻¹ * (freqFactor T S x₂.2)⁻¹ := by
          rw [Real.sq_sqrt hTS_nn, mul_inv_cancel₀ hTS_ne, one_mul]
  rw [rescaledSmoothHessian_apply, smoothLADHessian_apply, hpref,
    mul_left_comm ((freqFactor T S x₁.2)⁻¹ * (freqFactor T S x₂.2)⁻¹), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have harg : observedSignal θ₀ ε t s ω - sinusoidSignal θ t s =
      sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω := by
    rw [observedSignal_eq]; ring
  have hp1 : signalPartial θ x₁ t s = freqFactor t s x₁.2 * unitPartial θ x₁.1 x₁.2 t s := rfl
  have hp2 : signalPartial θ x₂ t s = freqFactor t s x₂.2 * unitPartial θ x₂.1 x₂.2 t s := rfl
  have hsp : signalSecondPartial θ x₁ x₂ t s =
      freqFactor t s x₁.2 * freqFactor t s x₂.2 *
        (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0) := by
    rw [signalSecondPartial_def]
    by_cases hk : x₁.1 = x₂.1
    · simp only [hk, ↓reduceIte]
      rcases x₁ with ⟨k₁, j₁⟩; rcases x₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      fin_cases j₁ <;> fin_cases j₂ <;> rfl
    · simp only [hk, ↓reduceIte, mul_zero]
  have hw_eq : ∀ j : Fin 4, wScale T S t s j = freqFactor t s j * (freqFactor T S j)⁻¹ :=
    fun _ ↦ mul_comm _ _
  rw [harg, hp1, hp2, hsp]
  simp only [hw_eq]
  ring

/-- Exponential Bernstein tail bound for weighted centered sample averages of bounded measurable
functions of independent noise variables. -/
lemma prob_abs_avg_weighted_centered_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ}
    (hindep : iIndepFun ε P) (hmeas : ∀ t s, Measurable (ε (t, s)))
    (a : ℕ × ℕ → ℝ) {B₀ : ℝ} (hB₀ : 0 < B₀) (ha : ∀ u, |a u| ≤ B₀)
    (φ : ℕ × ℕ → ℝ → ℝ) (hφ_meas : ∀ u, Measurable (φ u))
    (hφ_nn : ∀ u x, 0 ≤ φ u x) {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hφ_le : ∀ u x, φ u x ≤ M₀)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) {η : ℝ} (hη : 0 < η) :
    P.real {ω | η ≤ |((T * S : ℝ)⁻¹) *
      ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        a (t, s) * (φ (t, s) (ε (t, s) ω) - ∫ ω', φ (t, s) (ε (t, s) ω') ∂P)|} ≤
      2 * Real.exp (-((η / 2) * min (1 / (2 * B₀)) (η / (4 * B₀ ^ 2 * M₀))) *
        (((T : ℝ) * S) / M₀)) := by
  let Y : ℕ × ℕ → Ω → ℝ := fun u ω ↦
    a u * (φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P)
  have hY_meas : ∀ u, Measurable (Y u) := fun u ↦
    measurable_const.mul (((hφ_meas u).comp (hmeas u.1 u.2)).sub measurable_const)
  have hY_ind : iIndepFun Y P :=
    hindep.comp (fun u x ↦ a u * (φ u x - ∫ ω', φ u (ε u ω') ∂P))
      fun u ↦ measurable_const.mul ((hφ_meas u).sub measurable_const)
  have hint_nn : ∀ u, 0 ≤ ∫ ω', φ u (ε u ω') ∂P := fun u ↦
    integral_nonneg fun ω' ↦ hφ_nn u (ε u ω')
  have hint_le : ∀ u, ∫ ω', φ u (ε u ω') ∂P ≤ M₀ := fun u ↦ by
    calc ∫ ω', φ u (ε u ω') ∂P ≤ ∫ _ω', M₀ ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω' ↦ hφ_nn u (ε u ω'))
            (integrable_const M₀) (ae_of_all _ fun ω' ↦ hφ_le u (ε u ω'))
      _ = M₀ := by simp
  have hY_bd : ∀ u ω, |Y u ω| ≤ B₀ * M₀ := fun u ω ↦ by
    have hdiff : |φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P| ≤ M₀ :=
      abs_le.mpr ⟨by linarith [hφ_nn u (ε u ω), hint_le u],
        by linarith [hφ_le u (ε u ω), hint_nn u]⟩
    calc |Y u ω| = |a u| * |φ u (ε u ω) - ∫ ω', φ u (ε u ω') ∂P| := abs_mul _ _
      _ ≤ B₀ * M₀ := mul_le_mul (ha u) hdiff (abs_nonneg _) hB₀.le
  have hY_mean : ∀ u ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, ∫ ω, Y u ω ∂P = 0 := fun u _ ↦ by
    have hint1 : Integrable (fun ω ↦ φ u (ε u ω)) P :=
      Integrable.of_bound ((hφ_meas u).comp (hmeas u.1 u.2)).aestronglyMeasurable M₀
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn u (ε u ω))]
          exact hφ_le u (ε u ω))
    simp only [Y, integral_const_mul, integral_sub hint1 (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hY_var : ∀ u ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S,
      ∫ ω, (Y u ω) ^ 2 ∂P ≤ (B₀ * M₀) ^ 2 := fun u _ ↦ by
    have hsq : ∀ ω, (Y u ω) ^ 2 ≤ (B₀ * M₀) ^ 2 := fun ω ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hY_bd u ω) 2
    calc ∫ ω, (Y u ω) ^ 2 ∂P ≤ ∫ _ω, (B₀ * M₀) ^ 2 ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
            (ae_of_all _ hsq)
      _ = (B₀ * M₀) ^ 2 := by simp
  let lam : ℝ := (min (1 / (2 * B₀)) (η / (4 * B₀ ^ 2 * M₀))) / M₀
  have hlam : 0 < lam := by positivity
  have hlamB : lam * (B₀ * M₀) ≤ 1 / 2 := by
    calc lam * (B₀ * M₀)
        = min (1 / (2 * B₀)) (η / (4 * B₀ ^ 2 * M₀)) * B₀ := by
          dsimp only [lam]; field_simp [hM₀.ne']
      _ ≤ (1 / (2 * B₀)) * B₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) hB₀.le
      _ = 1 / 2 := by field_simp [hB₀.ne']
  have hTS : (0 : ℝ) < (T : ℝ) * S := mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  have hbnd := prob_abs_avg_bernstein_ge_le hY_ind hY_meas hY_bd
    (Finset.Icc 1 T ×ˢ Finset.Icc 1 S) hY_mean hY_var hlam hlamB hTS (η := η)
  simp only [Finset.sum_product] at hbnd
  refine hbnd.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hcard : (((Finset.Icc 1 T ×ˢ Finset.Icc 1 S).card : ℕ) : ℝ) = (T : ℝ) * S := by
    simp [Finset.card_product, Nat.card_Icc]
  have hlamV : 2 * lam * (B₀ * M₀) ^ 2 ≤ η / 2 := by
    calc 2 * lam * (B₀ * M₀) ^ 2
        = min (1 / (2 * B₀)) (η / (4 * B₀ ^ 2 * M₀)) * (2 * B₀ ^ 2 * M₀) := by
          dsimp only [lam]; field_simp [hM₀.ne']
      _ ≤ (η / (4 * B₀ ^ 2 * M₀)) * (2 * B₀ ^ 2 * M₀) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = η / 2 := by field_simp [hB₀.ne', hM₀.ne']; norm_num
  rw [hcard]
  have hexp_eq : ((T : ℝ) * S) * 2 * lam ^ 2 * (B₀ * M₀) ^ 2 - lam * ((T : ℝ) * S) * η =
      lam * ((T : ℝ) * S) * (2 * lam * (B₀ * M₀) ^ 2 - η) := by ring
  rw [hexp_eq]
  have hneg : 2 * lam * (B₀ * M₀) ^ 2 - η ≤ -(η / 2) := by linarith
  calc lam * ((T : ℝ) * S) * (2 * lam * (B₀ * M₀) ^ 2 - η)
      ≤ lam * ((T : ℝ) * S) * (-(η / 2)) :=
        mul_le_mul_of_nonneg_left hneg (by positivity)
    _ = -((η / 2) * min (1 / (2 * B₀)) (η / (4 * B₀ ^ 2 * M₀))) * (((T : ℝ) * S) / M₀) := by
        dsimp only [lam]; ring

/-! ### 2. Uniform vanishing of the second-partial Hessian term -/

private lemma abs_smoothAbsDeriv_shift_sub_le_indicator {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r)
    {h : ℝ} (hh : |h| ≤ r) (z : ℝ) :
    |smoothAbsDeriv β (h + z) - smoothAbsDeriv β z| ≤
      2 * (Set.Icc (-(r + β⁻¹)) (r + β⁻¹)).indicator (1 : ℝ → ℝ) z := by
  by_cases hz : z ∈ Set.Icc (-(r + β⁻¹)) (r + β⁻¹)
  · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
    calc |smoothAbsDeriv β (h + z) - smoothAbsDeriv β z|
        ≤ |smoothAbsDeriv β (h + z)| + |smoothAbsDeriv β z| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_smoothAbsDeriv_le_one hβ _) (abs_smoothAbsDeriv_le_one hβ _)
      _ = 2 := by norm_num
  · simp only [Set.indicator_of_notMem hz, mul_zero]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
    obtain ⟨hh1, hh2⟩ := abs_le.mp hh
    rcases hz with hlt | hgt
    · have hz1 : ¬ |z| ≤ β⁻¹ := by
        by_contra habs; linarith [(abs_le.mp habs).1]
      have hz2 : ¬ 0 < z := not_lt.mpr (by linarith [inv_pos.mpr hβ])
      have hhz1 : ¬ |h + z| ≤ β⁻¹ := by
        by_contra habs; linarith [(abs_le.mp habs).1]
      have hhz2 : ¬ 0 < h + z := not_lt.mpr (by linarith [inv_pos.mpr hβ])
      simp [smoothAbsDeriv_def, hz1, hz2, hhz1, hhz2]
    · have hz1 : ¬ |z| ≤ β⁻¹ := not_le.mpr (by linarith [le_abs_self z])
      have hz2 : 0 < z := by linarith [inv_pos.mpr hβ]
      have hhz1 : ¬ |h + z| ≤ β⁻¹ := not_le.mpr (by linarith [le_abs_self (h + z)])
      have hhz2 : 0 < h + z := by linarith [inv_pos.mpr hβ]
      simp [smoothAbsDeriv_def, hz1, hz2, hhz1, hhz2]

private lemma expectation_indicator_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {M_g : ℝ} (hMg : ∀ x, g x ≤ M_g)
    {R : ℝ} (hR : 0 ≤ R) (u : ℕ × ℕ) :
    ∫ ω, (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε u ω) ∂P ≤ 2 * M_g * R := by
  have hind_meas : Measurable ((Set.Icc (-R) R).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Icc
  have hmap : P.map (ε u) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    (hnoise.identDistrib u.1 u.2).map_eq.trans hnoise.map_eq
  rw [← MeasureTheory.integral_map ((hnoise.measurable u.1 u.2).aemeasurable)
        hind_meas.aestronglyMeasurable,
      hmap, TauCeti.Probability.integral_withDensity_ofReal hnoise.continuous.aemeasurable
        (ae_of_all _ hnoise.nonneg)]
  have hint_g : Integrable g volume := integrable_of_isLADNoise hnoise
  have heq : ∫ x, g x • (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) x =
      ∫ x in Set.Icc (-R) R, g x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx]
  rw [heq]
  calc ∫ x in Set.Icc (-R) R, g x
      ≤ ∫ _x in Set.Icc (-R) R, M_g :=
        MeasureTheory.setIntegral_mono_on hint_g.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (fun x _ ↦ hMg x)
    _ = 2 * M_g * R := by
        rw [MeasureTheory.setIntegral_const]
        simp only [Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R), smul_eq_mul]
        ring

private lemma expectation_smoothAbsDeriv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {M_g : ℝ} (hMg : ∀ x, g x ≤ M_g)
    {β : ℝ} (hβ : 0 < β) (u : ℕ × ℕ) :
    |∫ ω, smoothAbsDeriv β (ε u ω) ∂P| ≤ 8 * M_g * β⁻¹ := by
  have hmeas_d1 : Measurable (smoothAbsDeriv β) := by
    have h1 : Measurable (fun x : ℝ ↦ (-β ^ 2 * |x| + 2 * β) * x) := by fun_prop
    have h2 : Measurable (fun x : ℝ ↦ if (0 : ℝ) < x then (1 : ℝ) else -1) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    exact h1.ite (measurableSet_Iic.preimage measurable_norm) h2
  let sgn : ℝ → ℝ := fun x ↦ if β⁻¹ < x then 1 else if x < -β⁻¹ then -1 else 0
  have hsgn_meas : Measurable sgn :=
    Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hdiff_bd : ∀ x, |smoothAbsDeriv β x - sgn x| ≤
      2 * (Set.Icc (-β⁻¹) β⁻¹).indicator (1 : ℝ → ℝ) x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-β⁻¹) β⁻¹
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one, sgn]
      have h1 : ¬ β⁻¹ < x := not_lt.mpr (Set.mem_Icc.mp hx).2
      have h2 : ¬ x < -β⁻¹ := not_lt.mpr (Set.mem_Icc.mp hx).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_zero]
      exact (abs_smoothAbsDeriv_le_one hβ x).trans (by norm_num)
    · simp only [Set.indicator_of_notMem hx, mul_zero]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · have hz1 : ¬ |x| ≤ β⁻¹ := by by_contra habs; linarith [(abs_le.mp habs).1]
        have hz2 : ¬ 0 < x := not_lt.mpr (by linarith [inv_pos.mpr hβ])
        have hz3 : ¬ β⁻¹ < x := not_lt.mpr (by linarith [inv_pos.mpr hβ])
        simp [smoothAbsDeriv_def, sgn, hz1, hz2, hlt, hz3]
      · have hz1 : ¬ |x| ≤ β⁻¹ := not_le.mpr (by linarith [le_abs_self x])
        have hz2 : 0 < x := by linarith [inv_pos.mpr hβ]
        simp [smoothAbsDeriv_def, sgn, hz1, hz2, hgt]
  have hint_sgn : |∫ ω, sgn (ε u ω) ∂P| ≤ 4 * M_g * β⁻¹ := by
    have hmap_u : P.map (ε u) = P.map (ε (1, 1)) := (hnoise.identDistrib u.1 u.2).map_eq
    have heq_sgn : ∫ ω, sgn (ε u ω) ∂P =
        P.real (ε u ⁻¹' Set.Ioi β⁻¹) - P.real (ε u ⁻¹' Set.Iio (-β⁻¹)) := by
      have h1 : (fun ω ↦ sgn (ε u ω)) =
          (fun ω ↦ (ε u ⁻¹' Set.Ioi β⁻¹).indicator (fun _ ↦ (1 : ℝ)) ω -
            (ε u ⁻¹' Set.Iio (-β⁻¹)).indicator (fun _ ↦ (1 : ℝ)) ω) := by
        ext ω
        simp only [sgn, Set.indicator, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        split_ifs <;> linarith [inv_pos.mpr hβ]
      rw [h1, integral_sub
        ((integrable_const (1 : ℝ)).indicator ((hnoise.measurable u.1 u.2) measurableSet_Ioi))
        ((integrable_const (1 : ℝ)).indicator ((hnoise.measurable u.1 u.2) measurableSet_Iio)),
        MeasureTheory.integral_indicator_const _ ((hnoise.measurable u.1 u.2) measurableSet_Ioi),
        MeasureTheory.integral_indicator_const _ ((hnoise.measurable u.1 u.2) measurableSet_Iio)]
      simp [smul_eq_mul]
    rw [heq_sgn]
    have hpos_m : P.real (ε u ⁻¹' Set.Ioi β⁻¹) = 1 - cdf (P.map (ε (1, 1))) β⁻¹ := by
      have hcompl :=
        probReal_add_probReal_compl (μ := P.map (ε (1, 1))) (measurableSet_Iic (a := β⁻¹))
      rw [show P.real (ε u ⁻¹' Set.Ioi β⁻¹) = (P.map (ε u)).real (Set.Ioi β⁻¹) by
            simp only [Measure.real,
              Measure.map_apply (hnoise.measurable u.1 u.2) measurableSet_Ioi],
          hmap_u, ← Set.compl_Iic, cdf_eq_real]
      linarith
    have hneg_m : P.real (ε u ⁻¹' Set.Iio (-β⁻¹)) ≤ cdf (P.map (ε (1, 1))) (-β⁻¹) := by
      rw [show P.real (ε u ⁻¹' Set.Iio (-β⁻¹)) = (P.map (ε u)).real (Set.Iio (-β⁻¹)) by
            simp only [Measure.real,
              Measure.map_apply (hnoise.measurable u.1 u.2) measurableSet_Iio],
          hmap_u, cdf_eq_real]
      exact measureReal_mono Set.Iio_subset_Iic_self
    have hneg_m2 : cdf (P.map (ε (1, 1))) (-β⁻¹) - P.real (ε u ⁻¹' Set.Iio (-β⁻¹)) ≤
        P.real (ε u ⁻¹' Set.Icc (-β⁻¹) β⁻¹) := by
      rw [show P.real (ε u ⁻¹' Set.Iio (-β⁻¹)) = (P.map (ε u)).real (Set.Iio (-β⁻¹)) by
            simp only [Measure.real,
              Measure.map_apply (hnoise.measurable u.1 u.2) measurableSet_Iio],
          show P.real (ε u ⁻¹' Set.Icc (-β⁻¹) β⁻¹) =
              (P.map (ε u)).real (Set.Icc (-β⁻¹) β⁻¹) by
            simp only [Measure.real,
              Measure.map_apply (hnoise.measurable u.1 u.2) measurableSet_Icc],
          hmap_u, cdf_eq_real]
      have hsub_set : Set.Iic (-β⁻¹) ⊆ Set.Iio (-β⁻¹) ∪ Set.Icc (-β⁻¹) β⁻¹ := fun x hx ↦ by
        rcases lt_or_eq_of_le hx with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr ⟨le_rfl, by linarith [inv_pos.mpr hβ]⟩
      linarith [measureReal_mono (μ := P.map (ε (1, 1))) hsub_set,
        measureReal_union_le (μ := P.map (ε (1, 1))) (Set.Iio (-β⁻¹)) (Set.Icc (-β⁻¹) β⁻¹)]
    have hcdf_diff : cdf (P.map (ε (1, 1))) β⁻¹ - cdf (P.map (ε (1, 1))) (-β⁻¹) ≤
        P.real (ε u ⁻¹' Set.Icc (-β⁻¹) β⁻¹) := by
      rw [show P.real (ε u ⁻¹' Set.Icc (-β⁻¹) β⁻¹) =
              (P.map (ε u)).real (Set.Icc (-β⁻¹) β⁻¹) by
            simp only [Measure.real,
              Measure.map_apply (hnoise.measurable u.1 u.2) measurableSet_Icc],
          hmap_u, cdf_eq_real, cdf_eq_real]
      have hsub_set : Set.Iic β⁻¹ ⊆ Set.Iic (-β⁻¹) ∪ Set.Icc (-β⁻¹) β⁻¹ := fun x hx ↦ by
        rcases le_or_gt x (-β⁻¹) with hle | hgt
        · exact Or.inl hle
        · exact Or.inr ⟨hgt.le, hx⟩
      linarith [measureReal_mono (μ := P.map (ε (1, 1))) hsub_set,
        measureReal_union_le (μ := P.map (ε (1, 1))) (Set.Iic (-β⁻¹)) (Set.Icc (-β⁻¹) β⁻¹)]
    have hicc_bd : P.real (ε u ⁻¹' Set.Icc (-β⁻¹) β⁻¹) ≤ 2 * M_g * β⁻¹ := by
      have h1 := expectation_indicator_abs_le hnoise hMg (inv_nonneg.mpr hβ.le) u
      change ∫ ω, (ε u ⁻¹' Set.Icc (-β⁻¹) β⁻¹).indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ 2 * M_g * β⁻¹
        at h1
      rw [MeasureTheory.integral_indicator_const _ ((hnoise.measurable u.1 u.2) measurableSet_Icc),
        smul_eq_mul, mul_one] at h1
      exact h1
    have hhalf := hnoise.cdf_zero
    have hcdf_mono : Monotone (cdf (P.map (ε (1, 1)))) := monotone_cdf _
    have hcdf_up : 1 / 2 ≤ cdf (P.map (ε (1, 1))) β⁻¹ :=
      hhalf ▸ hcdf_mono (inv_nonneg.mpr hβ.le)
    have hcdf_dn : cdf (P.map (ε (1, 1))) (-β⁻¹) ≤ 1 / 2 :=
      hhalf ▸ hcdf_mono (by linarith [inv_pos.mpr hβ])
    rw [hpos_m]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint1 : Integrable (fun ω ↦ smoothAbsDeriv β (ε u ω)) P :=
    Integrable.of_bound (hmeas_d1.comp (hnoise.measurable u.1 u.2)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_smoothAbsDeriv_le_one hβ _)
  have hint2 : Integrable (fun ω ↦ sgn (ε u ω)) P :=
    Integrable.of_bound (hsgn_meas.comp (hnoise.measurable u.1 u.2)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Function.comp_def, sgn]; split_ifs <;> norm_num)
  have hint_diff : |∫ ω, (smoothAbsDeriv β (ε u ω) - sgn (ε u ω)) ∂P| ≤ 4 * M_g * β⁻¹ := by
    calc |∫ ω, (smoothAbsDeriv β (ε u ω) - sgn (ε u ω)) ∂P|
        ≤ ∫ ω, |smoothAbsDeriv β (ε u ω) - sgn (ε u ω)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, 2 * (Set.Icc (-β⁻¹) β⁻¹).indicator (1 : ℝ → ℝ) (ε u ω) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (((integrable_const (1 : ℝ)).indicator
              ((hnoise.measurable u.1 u.2) measurableSet_Icc)).const_mul 2)
            (ae_of_all _ fun ω ↦ hdiff_bd (ε u ω))
      _ = 2 * ∫ ω, (Set.Icc (-β⁻¹) β⁻¹).indicator (1 : ℝ → ℝ) (ε u ω) ∂P :=
          integral_const_mul _ _
      _ ≤ 2 * (2 * M_g * β⁻¹) :=
          mul_le_mul_of_nonneg_left
            (expectation_indicator_abs_le hnoise hMg (inv_nonneg.mpr hβ.le) u) zero_le_two
      _ = 4 * M_g * β⁻¹ := by ring
  rw [← sub_add_cancel (∫ ω, smoothAbsDeriv β (ε u ω) ∂P) (∫ ω, sgn (ε u ω) ∂P),
    ← integral_sub hint1 hint2]
  linarith [abs_add_le (∫ ω, (smoothAbsDeriv β (ε u ω) - sgn (ε u ω)) ∂P) (∫ ω, sgn (ε u ω) ∂P)]

/-- Uniform convergence in probability to `0` of the second-partial term in
`rescaledSmoothHessian` over `{θ | ‖freqScale T S (θ - θ₀)‖ ≤ δ}` for small `δ > 0`. -/
theorem exists_delta_tendsto_measureReal_sup_hessian_secondPart
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {M : ℝ} (hM : 0 ≤ M) {θ₀ : Param p} (hθ₀ : ∀ k, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M)
    (x₁ x₂ : Fin p × Fin 4) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, Tendsto
      (fun q : ℕ × ℕ ↦
        P.real {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
          η ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
              smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0)|})
      (atTop ×ˢ atTop) (𝓝 0) := by
  by_cases hsame : x₁.1 = x₂.1
  · obtain ⟨M_g', hMg'⟩ := bddAbove_range_of_isLADNoise hnoise
    let M_g : ℝ := max M_g' 1
    have hMg : ∀ x, g x ≤ M_g := fun x ↦ (hMg' ⟨x, rfl⟩).trans (le_max_left _ _)
    let C_U : ℝ := 4 + 6 * M
    let C_lip : ℝ := 2 + 4 * M
    let C_sig : ℝ := 4 * (p : ℝ) * (1 + 2 * M)
    let δ : ℝ := min 1 (min (η / (4 * C_lip)) (η / (32 * C_U * M_g * C_sig + 1)))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, ?_⟩
    let r : ℝ := C_sig * δ
    have hr : 0 ≤ r := by positivity
    let E₁ : ℕ × ℕ → Set Ω := fun q ↦
      {ω | η / 3 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
            unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
          smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω)|}
    let c₂ : ℝ := 4 * M_g * r + η / (12 * C_U)
    let E₂ : ℕ × ℕ → Set Ω := fun q ↦
      {ω | c₂ ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        (Set.Icc (-(r + (smoothRate q.1 q.2)⁻¹)) (r + (smoothRate q.1 q.2)⁻¹)).indicator
          (1 : ℝ → ℝ) (ε (t, s) ω)}
    have hβ_tend : Tendsto (fun q : ℕ × ℕ ↦ smoothRate q.1 q.2) (atTop ×ˢ atTop) atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)).comp tendsto_mul_atTop_prod
    have hE₁_tend : Tendsto (fun q ↦ P.real (E₁ q)) (atTop ×ˢ atTop) (𝓝 0) := by
      have hdom : Tendsto (fun q : ℕ × ℕ ↦
          2 * Real.exp
            (-((η / 12) * min (1 / (2 * (2 * C_U))) ((η / 6) / (4 * (2 * C_U) ^ 2 * 1))) *
              (((q.1 : ℝ) * q.2) / 1))) (atTop ×ˢ atTop) (𝓝 0) := by
        have hc : 0 <
            (η / 12) * min (1 / (2 * (2 * C_U))) ((η / 6) / (4 * (2 * C_U) ^ 2 * 1)) := by
          positivity
        simpa [Function.comp_def, div_one] using
          ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).comp
            tendsto_mul_atTop_prod).const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk
          (Filter.eventually_ge_atTop (1 : ℕ)),
        hβ_tend.eventually (eventually_gt_atTop (8 * M_g * C_U / (η / 6)))] with q ⟨hT, hS⟩ hβ_gt
      have hβ : 0 < smoothRate q.1 q.2 := smoothRate_pos hT hS
      let a : ℕ × ℕ → ℝ := fun u ↦
        if u.1 ∈ Finset.Icc 1 q.1 ∧ u.2 ∈ Finset.Icc 1 q.2 then
          2 * (wScale q.1 q.2 u.1 u.2 x₁.2 * wScale q.1 q.2 u.1 u.2 x₂.2 *
            unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 u.1 u.2)
        else 0
      have hU₀ : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
          |unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s| ≤ C_U := fun t ht s hs ↦
        ((unitPartial_and_second_bounds hM hθ₀ hT hS zero_le_one
          (by rw [sub_self, map_zero, norm_zero]) ht hs).2 x₁.1 x₁.2 x₂.2).1
      have ha_bd : ∀ u, |a u| ≤ 2 * C_U := fun u ↦ by
        dsimp only [a]; split_ifs with hu
        · calc |2 * (wScale q.1 q.2 u.1 u.2 x₁.2 * wScale q.1 q.2 u.1 u.2 x₂.2 *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 u.1 u.2)|
              = 2 * (|wScale q.1 q.2 u.1 u.2 x₁.2| * |wScale q.1 q.2 u.1 u.2 x₂.2| *
                  |unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 u.1 u.2|) := by
                simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * (1 * 1 * C_U) := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
                (by rw [abs_of_nonneg (wScale_nonneg _ _ _ _ _)]
                    exact wScale_le_one hT hS hu.1 hu.2 _)
                (by rw [abs_of_nonneg (wScale_nonneg _ _ _ _ _)]
                    exact wScale_le_one hT hS hu.1 hu.2 _)
                (abs_nonneg _) zero_le_one) (hU₀ _ hu.1 _ hu.2) (abs_nonneg _) (by positivity))
                zero_le_two
            _ = 2 * C_U := by ring
        · rw [abs_zero]; positivity
      let φ : ℕ × ℕ → ℝ → ℝ := fun _ x ↦ (smoothAbsDeriv (smoothRate q.1 q.2) x + 1) / 2
      have hmeas_d1 : Measurable (smoothAbsDeriv (smoothRate q.1 q.2)) := by
        have h1 : Measurable
            (fun x : ℝ ↦ (-(smoothRate q.1 q.2) ^ 2 * |x| + 2 * smoothRate q.1 q.2) * x) :=
          by fun_prop
        have h2 : Measurable (fun x : ℝ ↦ if (0 : ℝ) < x then (1 : ℝ) else -1) :=
          Measurable.ite measurableSet_Ioi measurable_const measurable_const
        exact h1.ite (measurableSet_Iic.preimage measurable_norm) h2
      have hmean_bd : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
          |∫ ω', smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω') ∂P| ≤ η / (6 * C_U) := by
        intro t _ s _
        have hb1 := expectation_smoothAbsDeriv_le hnoise hMg hβ (t, s)
        have hmul : 8 * M_g * (smoothRate q.1 q.2)⁻¹ ≤ η / (6 * C_U) := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hβ (by positivity)]
          have h1 := (div_lt_iff₀ (by positivity : 0 < η / 6)).mp hβ_gt
          nlinarith
        linarith
      have hts_nn : (0 : ℝ) ≤ ((q.1 * q.2 : ℝ)⁻¹) := by positivity
      have hts_eq : ((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2) = 1 :=
        inv_mul_cancel₀ (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)).ne'
      have hsub : E₁ q ⊆ {ω | η / 6 ≤ |((q.1 * q.2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            a (t, s) * (φ (t, s) (ε (t, s) ω) - ∫ ω', φ (t, s) (ε (t, s) ω') ∂P)|} := by
        intro ω hω
        simp only [E₁, Set.mem_ofPred_eq] at hω ⊢
        have hterm_eq : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
            a (t, s) * (φ (t, s) (ε (t, s) ω) - ∫ ω', φ (t, s) (ε (t, s) ω') ∂P) =
              (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
                smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) -
              (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
                (∫ ω', smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω') ∂P) := by
          intro t ht s hs
          have hint_d1 :
              Integrable (fun ω' ↦ smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω')) P :=
            Integrable.of_bound (hmeas_d1.comp (hnoise.measurable t s)).aestronglyMeasurable 1
              (ae_of_all _ fun ω' ↦ by
                rw [Real.norm_eq_abs]; exact abs_smoothAbsDeriv_le_one hβ _)
          simp only [a, φ, ht, hs, and_self, ↓reduceIte]
          rw [integral_div, integral_add hint_d1 (integrable_const _),
            integral_const, probReal_univ, one_smul]
          ring
        have hbias : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
              (∫ ω', smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)| ≤ η / 6 := by
          rw [abs_mul, abs_of_nonneg hts_nn]
          calc ((q.1 * q.2 : ℝ)⁻¹) * |∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, _|
              ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                  (C_U * (η / (6 * C_U))) := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun s hs ↦ ?_))) hts_nn
                rw [abs_mul]
                have hwU : |wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
                    unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s| ≤ C_U := by
                  have := ha_bd (t, s)
                  simp only [a, ht, hs, and_self, ↓reduceIte, abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
                  rw [abs_mul, abs_mul]
                  linarith
                exact mul_le_mul hwU (hmean_bd t ht s hs) (abs_nonneg _) (by positivity)
            _ = η / 6 := by
                simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
                have hne : C_U ≠ 0 := by positivity
                calc ((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * ((q.2 : ℝ) * (C_U * (η / (6 * C_U)))))
                    = (((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2)) * (C_U * (η / (6 * C_U))) := by ring
                  _ = η / 6 := by rw [hts_eq, one_mul]; field_simp [hne]
        have hsum_eq : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              a (t, s) * (φ (t, s) (ε (t, s) ω) - ∫ ω', φ (t, s) (ε (t, s) ω') ∂P) =
            (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
                smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω)) -
            (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
                (∫ ω', smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω') ∂P)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s hs ↦ hterm_eq t ht s hs
        rw [hsum_eq]
        linarith [abs_sub_abs_le_abs_sub
          (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
              smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω))
          (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
              (∫ ω', smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω') ∂P))]
      refine (measureReal_mono hsub).trans ?_
      exact (prob_abs_avg_weighted_centered_ge_le hnoise.1 hnoise.2.1
        a (by positivity) ha_bd φ (fun _ ↦ (hmeas_d1.add measurable_const).div_const 2)
        (fun _ x ↦ by dsimp only [φ]; linarith [(abs_le.mp (abs_smoothAbsDeriv_le_one hβ x)).1])
        zero_lt_one
        (fun _ x ↦ by dsimp only [φ]; linarith [(abs_le.mp (abs_smoothAbsDeriv_le_one hβ x)).2])
        hT hS (by positivity : 0 < η / 6)).trans_eq (by congr 1; congr 1; ring)
    have hE₂_tend : Tendsto (fun q ↦ P.real (E₂ q)) (atTop ×ˢ atTop) (𝓝 0) := by
      have hc₂ : 0 < c₂ := by positivity
      have hdom : Tendsto (fun q : ℕ × ℕ ↦
          2 * Real.exp (-((c₂ / 4) * min (1 / (2 * 1)) ((c₂ / 2) / (4 * 1 ^ 2 * 1))) *
            (((q.1 : ℝ) * q.2) / 1))) (atTop ×ˢ atTop) (𝓝 0) := by
        have hc : 0 < (c₂ / 4) * min (1 / (2 * 1)) ((c₂ / 2) / (4 * 1 ^ 2 * 1)) := by positivity
        simpa [Function.comp_def, div_one] using
          ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).comp
            tendsto_mul_atTop_prod).const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk
          (Filter.eventually_ge_atTop (1 : ℕ)),
        hβ_tend.eventually (eventually_gt_atTop (2 * M_g / (η / (24 * C_U))))] with q ⟨hT, hS⟩ hβ_gt
      have hβ : 0 < smoothRate q.1 q.2 := smoothRate_pos hT hS
      let R : ℝ := r + (smoothRate q.1 q.2)⁻¹
      have hR : 0 ≤ R := by positivity
      have hR_bd : 2 * M_g * R ≤ c₂ / 2 := by
        have hmul : 2 * M_g * (smoothRate q.1 q.2)⁻¹ ≤ η / (24 * C_U) := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hβ (by positivity)]
          have h1 := (div_lt_iff₀ (by positivity : 0 < η / (24 * C_U))).mp hβ_gt
          rw [mul_div_assoc', lt_div_iff₀ (by positivity : 0 < 24 * C_U)] at h1
          nlinarith
        calc 2 * M_g * R = 2 * M_g * r + 2 * M_g * (smoothRate q.1 q.2)⁻¹ := by
              dsimp only [R]; ring
          _ ≤ 2 * M_g * r + η / (24 * C_U) := add_le_add_right hmul (2 * M_g * r)
          _ = c₂ / 2 := by dsimp only [c₂]; field_simp; ring
      have hsub : E₂ q ⊆ {ω | c₂ / 2 ≤ |((q.1 * q.2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            1 * ((Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω) -
              ∫ ω', (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω') ∂P)|} := by
        intro ω hω
        simp only [E₂, Set.mem_ofPred_eq, one_mul] at hω ⊢
        have hts_nn : (0 : ℝ) ≤ ((q.1 * q.2 : ℝ)⁻¹) := by positivity
        have hint_avg : ((q.1 * q.2 : ℝ)⁻¹) *
            ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              ∫ ω', (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω') ∂P ≤ c₂ / 2 := by
          calc ((q.1 * q.2 : ℝ)⁻¹) *
                ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                  ∫ ω', (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω') ∂P
              ≤ ((q.1 * q.2 : ℝ)⁻¹) *
                  ∑ _t ∈ Finset.Icc 1 q.1, ∑ _s ∈ Finset.Icc 1 q.2, (c₂ / 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
                  (expectation_indicator_abs_le hnoise hMg hR (t, s)).trans hR_bd) hts_nn
            _ = c₂ / 2 := by
                simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
                have hne : ((q.1 : ℝ) * q.2) ≠ 0 :=
                  (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)).ne'
                field_simp [hne]
        have hdiff_eq : ((q.1 * q.2 : ℝ)⁻¹) *
              ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                ((Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω) -
                  ∫ ω', (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω') ∂P) =
            (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω)) -
              (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                ∫ ω', (Set.Icc (-R) R).indicator (1 : ℝ → ℝ) (ε (t, s) ω') ∂P) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_sub_distrib]
        rw [hdiff_eq]
        refine (le_abs_self _).trans' ?_
        linarith
      refine (measureReal_mono hsub).trans ?_
      exact (prob_abs_avg_weighted_centered_ge_le hnoise.1 hnoise.2.1
        (fun _ ↦ 1) zero_lt_one (fun _ ↦ by norm_num)
        (fun _ ↦ (Set.Icc (-R) R).indicator (1 : ℝ → ℝ))
        (fun _ ↦ measurable_const.indicator measurableSet_Icc)
        (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        zero_lt_one
        (fun _ x ↦ by by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx])
        hT hS (half_pos hc₂)).trans_eq (by congr 1; congr 1; ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hE₁_tend.add hE₂_tend) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [(Filter.eventually_ge_atTop (1 : ℕ)).prod_mk
        (Filter.eventually_ge_atTop (1 : ℕ))] with q ⟨hT, hS⟩
    have hβ : 0 < smoothRate q.1 q.2 := smoothRate_pos hT hS
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hsub : {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ δ ∧
        η ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
            smoothAbsDeriv (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
            (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0)|} ⊆
        E₁ q ∪ E₂ q := by
      intro ω ⟨θ, hθ_ball, hge⟩
      simp only [hsame, ↓reduceIte] at hge
      rw [← hsame] at hge
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      obtain ⟨h1, h2⟩ := hnot
      simp only [E₁, E₂, Set.mem_ofPred_eq, not_le] at h1 h2
      have hub := fun (t : ℕ) (ht : t ∈ Finset.Icc 1 q.1) (s : ℕ) (hs : s ∈ Finset.Icc 1 q.2) ↦
        unitPartial_and_second_bounds hM hθ₀ hT hS hδ1 hθ_ball ht hs
      have hU₀_bd : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
          |unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s| ≤ C_U := fun t ht s hs ↦
        ((unitPartial_and_second_bounds hM hθ₀ hT hS zero_le_one
          (by rw [sub_self, map_zero, norm_zero]) ht hs).2 x₁.1 x₁.2 x₂.2).1
      have hts_nn : (0 : ℝ) ≤ ((q.1 * q.2 : ℝ)⁻¹) := by positivity
      have hts_eq : ((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2) = 1 :=
        inv_mul_cancel₀ (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)).ne'
      have hdiff_le : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
            (smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
            smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s)| < 2 * (η / 3) := by
        have hterm : ∀ t ∈ Finset.Icc 1 q.1, ∀ s ∈ Finset.Icc 1 q.2,
            |(wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
              (smoothAbsDeriv (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
                unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
              smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s)| ≤
              C_lip * δ + 2 * C_U *
                (Set.Icc (-(r + (smoothRate q.1 q.2)⁻¹)) (r + (smoothRate q.1 q.2)⁻¹)).indicator
                  (1 : ℝ → ℝ) (ε (t, s) ω) := by
          intro t ht s hs
          have hw1 : |wScale q.1 q.2 t s x₁.2| ≤ 1 := by
            rw [abs_of_nonneg (wScale_nonneg _ _ _ _ _)]; exact wScale_le_one hT hS ht hs _
          have hw2 : |wScale q.1 q.2 t s x₂.2| ≤ 1 := by
            rw [abs_of_nonneg (wScale_nonneg _ _ _ _ _)]; exact wScale_le_one hT hS ht hs _
          have hsig : |sinusoidSignal θ₀ t s - sinusoidSignal θ t s| ≤ r := by
            rw [abs_sub_comm]
            exact abs_sinusoidSignal_sub_le_of_freqScale hM hθ₀ hT hS hθ_ball ht hs
          have hd1_diff := abs_smoothAbsDeriv_shift_sub_le_indicator hβ hr hsig (ε (t, s) ω)
          have hU_diff := ((hub t ht s hs).2 x₁.1 x₁.2 x₂.2).2
          have hsplit : smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
            smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s =
            smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              (unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s - unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) +
            (smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
              smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω)) *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s := by ring
          let D := smoothAbsDeriv (smoothRate q.1 q.2)
              (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
            unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
          smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
            unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s
          calc |(wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) * D|
              = |wScale q.1 q.2 t s x₁.2| * |wScale q.1 q.2 t s x₂.2| * |D| := by
                simp only [abs_mul]
            _ ≤ 1 * 1 * |D| := mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one)
                le_rfl (abs_nonneg D) (by norm_num)
            _ = |D| := by ring
            _ ≤ 1 * (C_lip * δ) +
                (2 * (Set.Icc (-(r + (smoothRate q.1 q.2)⁻¹))
                  (r + (smoothRate q.1 q.2)⁻¹)).indicator (1 : ℝ → ℝ) (ε (t, s) ω)) * C_U := by
                have hCU_nn : 0 ≤ C_U := by dsimp only [C_U]; positivity
                have hterm1 : |smoothAbsDeriv (smoothRate q.1 q.2)
                      (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
                    (unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
                      unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s)| ≤ 1 * (C_lip * δ) := by
                  rw [abs_mul]
                  exact mul_le_mul (abs_smoothAbsDeriv_le_one hβ _) hU_diff
                    (abs_nonneg _) zero_le_one
                have hterm2 : |(smoothAbsDeriv (smoothRate q.1 q.2)
                      (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) -
                    smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω)) *
                    unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s| ≤
                    (2 * (Set.Icc (-(r + (smoothRate q.1 q.2)⁻¹))
                      (r + (smoothRate q.1 q.2)⁻¹)).indicator (1 : ℝ → ℝ) (ε (t, s) ω)) * C_U := by
                  rw [abs_mul]
                  exact mul_le_mul hd1_diff (hU₀_bd t ht s hs) (abs_nonneg _)
                    (mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
                dsimp only [D]; rw [hsplit]
                exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
            _ = C_lip * δ + 2 * C_U * _ := by ring
        let S_ind : ℝ := ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (Set.Icc (-(r + (smoothRate q.1 q.2)⁻¹)) (r + (smoothRate q.1 q.2)⁻¹)).indicator
            (1 : ℝ → ℝ) (ε (t, s) ω)
        have hsum_le : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            |(wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
              (smoothAbsDeriv (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
                unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
              smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s)| ≤
            C_lip * δ + 2 * C_U * (((q.1 * q.2 : ℝ)⁻¹) * S_ind) := by
          calc ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, |_|
              ≤ ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
                  (C_lip * δ + 2 * C_U *
                    (Set.Icc (-(r + (smoothRate q.1 q.2)⁻¹))
                      (r + (smoothRate q.1 q.2)⁻¹)).indicator (1 : ℝ → ℝ) (ε (t, s) ω)) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun s hs ↦ hterm t ht s hs) hts_nn
            _ = C_lip * δ + 2 * C_U * (((q.1 * q.2 : ℝ)⁻¹) * S_ind) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                  Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
                change ((q.1 * q.2 : ℝ)⁻¹) *
                    (C_lip * ((q.2 : ℝ) * ((q.1 : ℝ) * δ)) + 2 * C_U * S_ind) =
                  C_lip * δ + 2 * C_U * (((q.1 * q.2 : ℝ)⁻¹) * S_ind)
                have hring : ((q.1 * q.2 : ℝ)⁻¹) *
                      (C_lip * ((q.2 : ℝ) * ((q.1 : ℝ) * δ)) + 2 * C_U * S_ind) =
                    (((q.1 * q.2 : ℝ)⁻¹) * ((q.1 : ℝ) * q.2)) * (C_lip * δ) +
                      2 * C_U * (((q.1 * q.2 : ℝ)⁻¹) * S_ind) := by ring
                rw [hring, hts_eq, one_mul]
        have h1_lt : C_lip * δ ≤ η / 4 := by
          have hδ_le : δ ≤ η / (4 * C_lip) := (min_le_right _ _).trans (min_le_left _ _)
          calc C_lip * δ ≤ C_lip * (η / (4 * C_lip)) :=
                mul_le_mul_of_nonneg_left hδ_le (by positivity)
            _ = η / 4 := by field_simp [(by positivity : C_lip ≠ 0)]
        have h2_lt : 2 * C_U * c₂ ≤ η / 4 + η / 6 := by
          have hδ_le : δ ≤ η / (32 * C_U * M_g * C_sig + 1) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hpart1 : 8 * C_U * M_g * (C_sig * δ) ≤ η / 4 := by
            have hmul : (32 * C_U * M_g * C_sig) * δ ≤ η := by
              have hle1 : (32 * C_U * M_g * C_sig) * δ ≤
                  (32 * C_U * M_g * C_sig + 1) * (η / (32 * C_U * M_g * C_sig + 1)) :=
                mul_le_mul (by linarith) hδ_le (by positivity) (by positivity)
              rwa [mul_div_cancel₀ _ (by positivity)] at hle1
            linarith
          have hpart2 : 2 * C_U * (η / (12 * C_U)) = η / 6 := by
            field_simp [(by positivity : C_U ≠ 0)]; ring
          dsimp only [c₂, r]; linarith
        have habs_sum : |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
              (smoothAbsDeriv (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
                unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
              smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s)| ≤
            ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              |(wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
                (smoothAbsDeriv (smoothRate q.1 q.2)
                    (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
                  unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
                smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
                  unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s)| := by
          rw [abs_mul, abs_of_nonneg hts_nn]
          exact mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦
              Finset.abs_sum_le_sum_abs _ _)) hts_nn
        linarith [mul_lt_mul_of_pos_left h2 (by positivity : 0 < 2 * C_U)]
      have hsplit_avg : ((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
              smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s =
          (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
              (smoothAbsDeriv (smoothRate q.1 q.2)
                  (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
                unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
              smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
                unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s)) +
          (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
              smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsplit_avg] at hge
      linarith [abs_add_le
        (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
            (smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s -
            smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω) *
              unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s))
        (((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2 *
            unitSecondPartial θ₀ x₁.1 x₁.2 x₂.2 t s) *
            smoothAbsDeriv (smoothRate q.1 q.2) (ε (t, s) ω))]
    exact (measureReal_mono hsub).trans (measureReal_union_le (E₁ q) (E₂ q))
  · refine ⟨1, zero_lt_one, ?_⟩
    have hemp : ∀ q : ℕ × ℕ,
        {ω | ∃ θ : Param p, ‖freqScale q.1 q.2 (θ - θ₀)‖ ≤ 1 ∧
          η ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
              smoothAbsDeriv (smoothRate q.1 q.2)
                (sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω) *
              (if x₁.1 = x₂.1 then unitSecondPartial θ x₁.1 x₁.2 x₂.2 t s else 0)|} = ∅ := by
      intro q; ext ω
      simp only [hsame, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le]
      exact fun _ _ ↦ hη
    simp only [hemp, measureReal_empty, tendsto_const_nhds]

end Papers.arxiv_2301_03229

end
