module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.UnivariatePower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian

/-!
# Tube Occupancy and Conditional Lower-Ball Concentration for Isotonic Subgroup Selection

This module formalizes the multiplicative Chernoff hypercube occupancy bound (Lemma 18), the
conditional sub-Gaussian lower-ball response concentration bound (Lemma 19) with its `d = 1`
specialization, and the two-dimensional counterexample to the literal `sup_{x ∈ S₀} ‖x - x_s‖`
radius choice from Appendix A.2 of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».lemma_chernoff_for_power_bound`:
  multiplicative Chernoff occupancy bound for hypercube pairs `(S₀ j, S₁ j)` (Lemma 18).
* `Papers.«arxiv-2305.04852».lemma_hoeffding_for_power_bound`,
  `Papers.«arxiv-2305.04852».lemma_hoeffding_for_power_bound_dim_one`:
  conditional sub-Gaussian lower-ball concentration (Lemma 19) and `d = 1` specialization.
* `Papers.«arxiv-2305.04852».not_lemma_hoeffding_for_power_bound_dim_two`:
  two-dimensional counterexample to the literal `sup_{x ∈ S₀} ‖x - x_s‖` radius choice.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-- The `sampleMeasure` probability of `sampleCovariates ⁻¹' A` equals the product marginal
probability of `A`. -/
lemma sampleMeasure_real_preimage_sampleCovariates {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) {A : Set (Fin n → (Fin d → ℝ))} (hA : MeasurableSet A) :
    (P.sampleMeasure n).real (sampleCovariates ⁻¹' A) =
      (Measure.pi fun _ : Fin n ↦ P.marginal).real A := by
  classical
  let _ := (isJointProbLaw_def P).mp hP |>.1
  have hcov : Measurable (sampleCovariates (d := d) (n := n)) := by
    rw [funext sampleCovariates_def]
    exact measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  rw [hP.sampleMeasure_real_apply_eq_integral (hA.preimage hcov)]
  have hpt : (fun X : Fin n → (Fin d → ℝ) ↦
      (P.condSampleMeasure X).real (sampleCovariates ⁻¹' A)) = A.indicator 1 := by
    ext X
    let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
      fun i ↦ hP.isProbabilityMeasure_cond (X i)
    rw [P.condSampleMeasure_real_apply X (hA.preimage hcov)]
    have hpre : {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈ sampleCovariates ⁻¹' A} =
        if X ∈ A then Set.univ else ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, sampleCovariates_mk]
      split_ifs with h <;> simp [h]
    rw [hpre]; by_cases h : X ∈ A <;> simp [h]
  rw [hpt, integral_indicator_one hA]

/-- Multiplicative Chernoff occupancy bound for hypercube pairs `(S₀ j, S₁ j)` (Lemma 18). -/
theorem lemma_chernoff_for_power_bound {d n m q : ℕ} {δ τ σ γ lam θ r : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hθ : 1 < θ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {P : CovariateResponseLaw d} (hP : P ∈ classMon d σ ∩ classReg d τ γ lam θ)
    {S₀ S₁ : Fin q → Set (Fin d → ℝ)}
    (hq : q ≤ ⌊(9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1))⌋₊)
    (hS₀_meas : ∀ j : Fin q, MeasurableSet (S₀ j))
    (hS₁_meas : ∀ j : Fin q, MeasurableSet (S₁ j))
    (hmass : ∀ j : Fin q, θ⁻¹ * r ^ d ≤ min (P.marginal.real (S₀ j)) (P.marginal.real (S₁ j)))
    (hmr : 8 * θ * Real.log (4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / δ) ≤ (m : ℝ) * r ^ d) :
    (P.sampleMeasure n).real (⋃ j : Fin q,
      ({𝒟 : Sample d n | r ^ d / (2 * θ) ≤
          (∑ i : Fin n, (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) ((𝒟 i).1)) / (n : ℝ)}ᶜ ∪
        {𝒟 : Sample d n | r ^ d / (2 * θ) ≤
          (∑ i : Fin m,
            (S₁ j).indicator (1 : (Fin d → ℝ) → ℝ) ((𝒟 (Fin.castLE hmn i)).1)) / (m : ℝ)}ᶜ)) ≤
      δ / 2 := by
  classical
  have hprob : IsJointProbLaw P := (mem_classMon_iff.mp hP.1).1
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hmn)
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  let s_m : Finset (Fin n) := Finset.univ.image (Fin.castLE hmn)
  have hs_m_card : s_m.card = m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hmn), Finset.card_univ,
      Fintype.card_fin]
  let A₀ (j : Fin q) : Set (Fin n → (Fin d → ℝ)) :=
    {X | (∑ i ∈ (Finset.univ : Finset (Fin n)),
      (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) (X i)) < (n : ℝ) * (θ⁻¹ * r ^ d) / 2}
  let A₁ (j : Fin q) : Set (Fin n → (Fin d → ℝ)) :=
    {X | (∑ i ∈ s_m, (S₁ j).indicator (1 : (Fin d → ℝ) → ℝ) (X i)) <
      (m : ℝ) * (θ⁻¹ * r ^ d) / 2}
  let E_X : Set (Fin n → (Fin d → ℝ)) := ⋃ j : Fin q, (A₀ j ∪ A₁ j)
  have hEX_meas : MeasurableSet E_X := MeasurableSet.iUnion fun j ↦
    (measurableSet_lt (Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_const.indicator (hS₀_meas j)).comp (measurable_pi_apply i))
      measurable_const).union
    (measurableSet_lt (Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_const.indicator (hS₁_meas j)).comp (measurable_pi_apply i))
      measurable_const)
  have hpre : (⋃ j : Fin q,
      ({𝒟 : Sample d n | r ^ d / (2 * θ) ≤
          (∑ i : Fin n, (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) ((𝒟 i).1)) / (n : ℝ)}ᶜ ∪
        {𝒟 : Sample d n | r ^ d / (2 * θ) ≤
          (∑ i : Fin m,
            (S₁ j).indicator (1 : (Fin d → ℝ) → ℝ) ((𝒟 (Fin.castLE hmn i)).1)) / (m : ℝ)}ᶜ)) =
      sampleCovariates ⁻¹' E_X := by
    ext 𝒟; rw [Set.mem_preimage, sampleCovariates_def]
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
      E_X, A₀, A₁, not_le]
    refine exists_congr fun j ↦ or_congr ?_ ?_
    · rw [div_lt_iff₀ hn_pos, show r ^ d / (2 * θ) * (n : ℝ) = (n : ℝ) * (θ⁻¹ * r ^ d) / 2 by
        field_simp [hθ_pos.ne']]
    · have hsum_im : (∑ i ∈ s_m, (S₁ j).indicator (1 : (Fin d → ℝ) → ℝ) ((𝒟 i).1)) =
          ∑ i : Fin m, (S₁ j).indicator 1 ((𝒟 (Fin.castLE hmn i)).1) :=
        Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hmn h
      rw [← hsum_im, div_lt_iff₀ hm_pos,
        show r ^ d / (2 * θ) * (m : ℝ) = (m : ℝ) * (θ⁻¹ * r ^ d) / 2 by
          field_simp [hθ_pos.ne']]
  rw [hpre, sampleMeasure_real_preimage_sampleCovariates hprob hEX_meas]
  let μX : Measure (Fin n → (Fin d → ℝ)) := Measure.pi fun _ : Fin n ↦ P.marginal
  have hexp_term : ∀ j : Fin q, μX.real (A₀ j ∪ A₁ j) ≤
      2 * Real.exp (-(m : ℝ) * r ^ d / (8 * θ)) := fun j ↦ by
    have hb0 : μX.real (A₀ j) ≤ Real.exp (-(m : ℝ) * r ^ d / (8 * θ)) := by
      have h := pi_marginal_count_lt_half_le_exp hprob (Finset.univ : Finset (Fin n)) (hS₀_meas j)
        ((hmass j).trans (min_le_left _ _))
      simp only [Finset.card_univ, Fintype.card_fin] at h
      refine h.trans (Real.exp_le_exp.mpr ?_)
      have hmul := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn)
        (mul_nonneg (inv_nonneg.mpr hθ_pos.le) (pow_nonneg hr.1.le d))
      calc -(n : ℝ) * (θ⁻¹ * r ^ d) / 8 ≤ -(m : ℝ) * (θ⁻¹ * r ^ d) / 8 := by linarith
        _ = -(m : ℝ) * r ^ d / (8 * θ) := by ring
    have hb1 : μX.real (A₁ j) ≤ Real.exp (-(m : ℝ) * r ^ d / (8 * θ)) := by
      have h := pi_marginal_count_lt_half_le_exp hprob s_m (hS₁_meas j)
        ((hmass j).trans (min_le_right _ _))
      rw [hs_m_card] at h; exact h.trans_eq (congrArg Real.exp (by ring))
    exact (measureReal_union_le _ _).trans (by linarith)
  let Q_max : ℝ := (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1))
  have hQ_pos : 0 < Q_max := mul_pos (mul_pos (by positivity) hθ_pos) (Real.rpow_pos_of_pos hr.1 _)
  have hq_le_Q : (q : ℝ) ≤ Q_max := (Nat.cast_le.mpr hq).trans (Nat.floor_le hQ_pos.le)
  have hexp_le : Real.exp (-(m : ℝ) * r ^ d / (8 * θ)) ≤ δ / (4 * Q_max) := by
    have h4Q : 4 * Q_max = 4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) := by dsimp [Q_max]; ring
    have hlog_le : Real.log (4 * Q_max / δ) ≤ (m : ℝ) * r ^ d / (8 * θ) := by
      rw [h4Q, le_div_iff₀ (by positivity)]; linarith [hmr]
    calc Real.exp (-(m : ℝ) * r ^ d / (8 * θ))
        ≤ Real.exp (-Real.log (4 * Q_max / δ)) :=
          Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith)
      _ = δ / (4 * Q_max) := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1), inv_div]
  calc μX.real E_X
      ≤ μX.real (⋃ j ∈ (Finset.univ : Finset (Fin q)), (A₀ j ∪ A₁ j)) :=
        measureReal_mono (by intro X hX; simpa [E_X] using hX) (measure_ne_top μX _)
    _ ≤ ∑ j : Fin q, μX.real (A₀ j ∪ A₁ j) := measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _j : Fin q, (2 * Real.exp (-(m : ℝ) * r ^ d / (8 * θ))) :=
        Finset.sum_le_sum fun j _ ↦ hexp_term j
    _ = 2 * (q : ℝ) * Real.exp (-(m : ℝ) * r ^ d / (8 * θ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 2 * Q_max * (δ / (4 * Q_max)) :=
        mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) (by positivity)
    _ = δ / 2 := by field_simp [hQ_pos.ne']; ring

/-- Positivity of the LIL-matched response concentration weight
`2.0808 * Real.log (5.2 * m / α) + 3 * Real.log (Real.log (2 * n))`. -/
lemma lil_hoeffding_weight_pos {n m : ℕ} {α : ℝ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
      3 * Real.log (Real.log (2 * (n : ℝ))) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := hm_ge1.trans (by exact_mod_cast hmn)
  have h52_ge : Real.exp 1 ≤ (5.2 : ℝ) * (m : ℝ) / α :=
    (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 5.2)).trans
      ((by linarith : (5.2 : ℝ) ≤ (5.2 : ℝ) * (m : ℝ) / 1).trans
        (div_le_div_of_nonneg_left (by positivity) hα.1 hα.2.le))
  have hlog1 : 1 ≤ Real.log ((5.2 : ℝ) * (m : ℝ) / α) :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) h52_ge)
  have hlog2n : (2 / 3 : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    ((by norm_num : (2 / 3 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le).trans
      (Real.log_le_log two_pos (by linarith))
  have h23 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hllog : -(1 / 2 : ℝ) ≤ Real.log (Real.log (2 * (n : ℝ))) :=
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] :
      -(1 / 2 : ℝ) ≤ Real.log (2 / 3 : ℝ)).trans (Real.log_le_log (by norm_num) hlog2n)
  linarith

/-- Conditional sub-Gaussian lower-ball response concentration (Lemma 19) under explicit lower-ball
margin `τ + lam * r ^ γ ≤ P.regFun (X i)` for `i ∈ lowerBallIndices (x_s s) (r_s s) X`. -/
theorem lemma_hoeffding_for_power_bound {d n m l : ℕ} {δ τ σ γ lam θ α r : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hlm : l ≤ m)
    {P : CovariateResponseLaw d} (hP : P ∈ classMon d σ ∩ classReg d τ γ lam θ)
    (X : Fin n → (Fin d → ℝ)) (x_s : Fin l → (Fin d → ℝ)) (r_s : Fin l → ℝ)
    (hrad : ∀ s : Fin l, ∀ i ∈ lowerBallIndices (x_s s) (r_s s) X,
      τ + lam * r ^ γ ≤ P.regFun (X i))
    (hcard : ∀ s : Fin l,
      2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) *
        (2 * Real.log (2 * (m : ℝ) / δ) +
          (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
          3 * Real.log (Real.log (2 * (n : ℝ)))) ≤
        ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)) :
    (P.condSampleMeasure X).real (⋃ s : Fin l,
      {𝒟 : Sample d n |
        τ + σ * Real.sqrt
            (((2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
                3 * Real.log (Real.log (2 * (n : ℝ)))) /
              ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)) ≤
          (∑ i ∈ lowerBallIndices (x_s s) (r_s s) X, (𝒟 i).2) /
            ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)}ᶜ) ≤
      δ / 2 := by
  classical
  obtain ⟨hprob, _, hsubG⟩ := mem_classMon_iff.mp hP.1
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hprob.isProbabilityMeasure_cond (X i)
  let μY : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ P.cond (X i)
  let w : ℝ := (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
    3 * Real.log (Real.log (2 * (n : ℝ)))
  have hw_pos : 0 < w := lil_hoeffding_weight_pos hm1 hmn hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlog_md_pos : 0 < Real.log (2 * (m : ℝ) / δ) := Real.log_pos (by
    rw [lt_div_iff₀ hδ.1]
    linarith [hδ.2, show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1])
  let B_s (s : Fin l) : Finset (Fin n) := lowerBallIndices (x_s s) (r_s s) X
  let E_s (s : Fin l) : Set (Sample d n) :=
    {𝒟 : Sample d n | τ + σ * Real.sqrt (w / ((B_s s).card : ℝ)) ≤
      (∑ i ∈ B_s s, (𝒟 i).2) / ((B_s s).card : ℝ)}ᶜ
  have hEs_meas : ∀ s : Fin l, MeasurableSet (E_s s) := fun s ↦
    (measurableSet_le measurable_const ((Finset.measurable_fun_sum (B_s s) fun i _ ↦
      measurable_snd.comp (measurable_pi_apply i)).div_const _)).compl
  rw [P.condSampleMeasure_real_apply X (MeasurableSet.iUnion hEs_meas)]
  let W : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ P.regFun (X i) - y i
  have hW_indep : iIndepFun W μY :=
    iIndepFun_pi fun _ ↦ (measurable_const.sub measurable_id).aemeasurable
  have hW_subG : ∀ i : Fin n, HasSubgaussianMGF (W i) ⟨σ ^ 2, sq_nonneg σ⟩ μY := fun i ↦ by
    have heq : W i = (-(fun u : ℝ ↦ u - P.regFun (X i))) ∘ Function.eval i := by ext y; simp [W]
    rw [heq]
    have hneg := (hsubG (X i)).neg
    rw [← (measurePreserving_eval (fun j : Fin n ↦ P.cond (X j)) i).map_eq] at hneg
    exact HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable hneg
  have hterm : ∀ s : Fin l, μY.real {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈ E_s s} ≤
      δ / (2 * (m : ℝ)) := fun s ↦ by
    let N : ℝ := ((B_s s).card : ℝ)
    have hrg_pos : 0 < r ^ (2 * γ) := Real.rpow_pos_of_pos hr.1 (2 * γ)
    have hN_ge : 2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) *
        (2 * Real.log (2 * (m : ℝ) / δ) + w) ≤ N := by
      simpa only [w, N, B_s, add_assoc] using hcard s
    have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_ge
    let a : ℝ := 4 * σ ^ 2 * N * Real.log (2 * (m : ℝ) / δ)
    let b : ℝ := 2 * σ ^ 2 * N * w
    have ha_nn : 0 ≤ a := by dsimp [a]; positivity
    have hb_nn : 0 ≤ b := by dsimp [b]; positivity
    have hr2g : (r ^ γ) ^ 2 = r ^ (2 * γ) := by
      rw [← Real.rpow_natCast (r ^ γ) 2, ← Real.rpow_mul hr.1.le]; congr 1; ring
    have hab_le : a + b ≤ (N * (lam * r ^ γ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hN_ge
        (mul_nonneg hN_pos.le (mul_nonneg (sq_nonneg lam) hrg_pos.le))
      calc a + b
          = (N * (lam ^ 2 * r ^ (2 * γ))) *
              (2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) * (2 * Real.log (2 * (m : ℝ) / δ) + w)) := by
            dsimp [a, b]; field_simp [hlam.ne', hrg_pos.ne']; ring
        _ ≤ (N * (lam ^ 2 * r ^ (2 * γ))) * N := hm
        _ = (N * (lam * r ^ γ)) ^ 2 := by rw [mul_pow, mul_pow, hr2g]; ring
    have hsqrt_sum : Real.sqrt (a / 2) + Real.sqrt (b / 2) ≤ N * (lam * r ^ γ) := by
      have hsq : (Real.sqrt (a / 2) + Real.sqrt (b / 2)) ^ 2 ≤ a + b := by
        have ha2 : Real.sqrt (a / 2) ^ 2 = a / 2 := Real.sq_sqrt (div_nonneg ha_nn zero_le_two)
        have hb2 : Real.sqrt (b / 2) ^ 2 = b / 2 := Real.sq_sqrt (div_nonneg hb_nn zero_le_two)
        nlinarith [sq_nonneg (Real.sqrt (a / 2) - Real.sqrt (b / 2))]
      exact le_of_sq_le_sq (hsq.trans hab_le)
        (mul_nonneg hN_pos.le (mul_nonneg hlam.le (Real.rpow_nonneg hr.1.le γ)))
    have hb_eq : Real.sqrt (b / 2) = σ * Real.sqrt (w * N) := by
      rw [show b / 2 = (σ * Real.sqrt (w * N)) ^ 2 by
        dsimp [b]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
        Real.sqrt_sq (by positivity)]
    let ε : ℝ := N * (lam * r ^ γ) - σ * Real.sqrt (w * N)
    have hε_ge : Real.sqrt (a / 2) ≤ ε := by dsimp [ε]; linarith [hsqrt_sum, hb_eq]
    have hε_nn : 0 ≤ ε := (Real.sqrt_nonneg _).trans hε_ge
    have hsub : {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈ E_s s} ⊆
        {y : Fin n → ℝ | ε ≤ ∑ i ∈ B_s s, W i y} := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, E_s, Set.mem_compl_iff, not_le] at hy ⊢
      change (∑ i ∈ B_s s, y i) / N < τ + σ * Real.sqrt (w / N) at hy
      have hy_sum : ∑ i ∈ B_s s, y i < N * τ + σ * Real.sqrt (w * N) := by
        have hm := (div_lt_iff₀ hN_pos).mp hy
        have hwn : Real.sqrt (w / N) * N = Real.sqrt (w * N) := by
          rw [← Real.sqrt_sq hN_pos.le, ← Real.sqrt_mul (by positivity) (N ^ 2),
            Real.sqrt_sq hN_pos.le]
          congr 1; field_simp [hN_pos.ne']
        nlinarith
      have hreg_sum : N * (τ + lam * r ^ γ) ≤ ∑ i ∈ B_s s, P.regFun (X i) := by
        calc N * (τ + lam * r ^ γ)
            = ∑ _i ∈ B_s s, (τ + lam * r ^ γ) := by simp [N, mul_add]
          _ ≤ ∑ i ∈ B_s s, P.regFun (X i) := Finset.sum_le_sum fun i hi ↦ hrad s i hi
      have hW_eq : ∑ i ∈ B_s s, W i y = ∑ i ∈ B_s s, P.regFun (X i) - ∑ i ∈ B_s s, y i := by
        simp [W, Finset.sum_sub_distrib]
      dsimp [ε]; linarith
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep
      (c := fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩) (s := B_s s) (fun i _ ↦ hW_subG i) hε_nn
    have hexp_le : Real.exp (-ε ^ 2 / (2 * ↑(∑ _i ∈ B_s s, (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)))) ≤
        δ / (2 * (m : ℝ)) := by
      rw [show (↑(∑ _i ∈ B_s s, (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) : ℝ) = N * σ ^ 2 by simp [N]]
      have ha_sq : a / 2 ≤ ε ^ 2 :=
        (Real.sq_sqrt (div_nonneg ha_nn zero_le_two)).symm.le.trans
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hε_ge 2)
      have hdiv_ge : Real.log (2 * (m : ℝ) / δ) ≤ ε ^ 2 / (2 * (N * σ ^ 2)) := by
        calc Real.log (2 * (m : ℝ) / δ)
            = (a / 2) / (2 * (N * σ ^ 2)) := by dsimp [a]; field_simp [hN_pos.ne', hσ.ne']; ring
          _ ≤ ε ^ 2 / (2 * (N * σ ^ 2)) := div_le_div_of_nonneg_right ha_sq (by positivity)
      calc Real.exp (-ε ^ 2 / (2 * (N * σ ^ 2)))
          ≤ Real.exp (-Real.log (2 * (m : ℝ) / δ)) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        _ = δ / (2 * (m : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1), inv_div]
    exact (measureReal_mono hsub (measure_ne_top μY _)).trans (hhoeff.trans hexp_le)
  have hunion : {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈ ⋃ s : Fin l, E_s s} =
      ⋃ s ∈ (Finset.univ : Finset (Fin l)),
        {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈ E_s s} := by ext y; simp
  rw [hunion]
  calc μY.real (⋃ s ∈ (Finset.univ : Finset (Fin l)), {y | (fun i ↦ (X i, y i)) ∈ E_s s})
      ≤ ∑ s : Fin l, μY.real {y | (fun i ↦ (X i, y i)) ∈ E_s s} :=
        measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _s : Fin l, (δ / (2 * (m : ℝ))) := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (l : ℝ) * (δ / (2 * (m : ℝ))) := by simp
    _ ≤ (m : ℝ) * (δ / (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlm) (div_nonneg hδ.1.le (by positivity))
    _ = δ / 2 := by field_simp [hm_pos.ne']

/-- In dimension `d = 1`, the literal `r_s = sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ (j_s s))` radius
choice automatically satisfies the lower-ball margin hypothesis in Lemma 19. -/
theorem lemma_hoeffding_for_power_bound_dim_one {n m l q : ℕ} {δ τ σ γ lam θ α r : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hlm : l ≤ m)
    {P : CovariateResponseLaw 1} (hP : P ∈ classMon 1 σ ∩ classReg 1 τ γ lam θ)
    {S₀ : Fin q → Set (Fin 1 → ℝ)} {z₀ : Fin q → (Fin 1 → ℝ)}
    (hS₀_eq : ∀ j : Fin q, S₀ j = Metric.closedBall (z₀ j) r)
    (hS₀_sup : ∀ j : Fin q, S₀ j ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun)
    (X : Fin n → (Fin 1 → ℝ)) (x_s : Fin l → (Fin 1 → ℝ)) (j_s : Fin l → Fin q)
    (hx_dom : ∀ s : Fin l, ∀ y ∈ S₀ (j_s s), y ≤ x_s s)
    (hcard : ∀ s : Fin l,
      2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) *
        (2 * Real.log (2 * (m : ℝ) / δ) +
          (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
          3 * Real.log (Real.log (2 * (n : ℝ)))) ≤
        ((lowerBallIndices (x_s s) (sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ (j_s s))) X).card : ℝ)) :
    let r_s : Fin l → ℝ := fun s ↦ sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ (j_s s))
    (P.condSampleMeasure X).real (⋃ s : Fin l,
      {𝒟 : Sample 1 n |
        τ + σ * Real.sqrt
            (((2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
                3 * Real.log (Real.log (2 * (n : ℝ)))) /
              ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)) ≤
          (∑ i ∈ lowerBallIndices (x_s s) (r_s s) X, (𝒟 i).2) /
            ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)}ᶜ) ≤
      δ / 2 := by
  intro r_s
  have hmono : Monotone P.regFun := (mem_classMon_iff.mp hP.1).2.1
  refine lemma_hoeffding_for_power_bound hδ hσ hlam hα hr hm1 hmn hlm hP X x_s r_s ?_ hcard
  intro s i hi
  let y_lo : Fin 1 → ℝ := fun _ ↦ z₀ (j_s s) 0 - r
  have hy_mem : y_lo ∈ S₀ (j_s s) := by
    rw [hS₀_eq (j_s s), Metric.mem_closedBall, dist_eq_norm, norm_fin_one]
    simp [y_lo, abs_of_pos hr.1]
  have hrs_le : r_s s ≤ x_s s 0 - (z₀ (j_s s) 0 - r) := by
    refine csSup_le ⟨‖y_lo - x_s s‖, y_lo, hy_mem, rfl⟩ ?_
    rintro _ ⟨x, hxS, rfl⟩; dsimp only
    have hx_le : x 0 ≤ x_s s 0 := hx_dom s x hxS 0
    have hx_ball : |x 0 - z₀ (j_s s) 0| ≤ r := by
      rw [hS₀_eq (j_s s), Metric.mem_closedBall, dist_eq_norm, norm_fin_one] at hxS; exact hxS
    rw [norm_fin_one, Pi.sub_apply, abs_of_nonpos (by linarith)]
    linarith [(abs_le.mp hx_ball).1]
  obtain ⟨hi_le, hi_norm⟩ := mem_lowerBallIndices_iff.mp hi
  rw [norm_fin_one, Pi.sub_apply, abs_of_nonpos (by linarith [hi_le 0])] at hi_norm
  exact (mem_superLevelSet_iff.mp (hS₀_sup (j_s s) hy_mem)).trans
    (hmono fun c ↦ by rw [Subsingleton.elim c 0]; dsimp [y_lo]; linarith)

/-- Regression function, `classMon` membership, and conditional point-mass evaluation for a
deterministic response kernel `Kernel.deterministic η`. -/
lemma deterministicLaw_props {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    {η : (Fin d → ℝ) → ℝ} (hη_meas : Measurable η) (hη_mono : Monotone η) (σ : ℝ) :
    let P : CovariateResponseLaw d := ⟨μ, Kernel.deterministic η hη_meas⟩
    P.regFun = η ∧ P ∈ classMon d σ ∧
      ∀ {n : ℕ} (X : Fin n → (Fin d → ℝ)) {E : Set (Sample d n)}, MeasurableSet E →
        (fun i ↦ (X i, η (X i))) ∈ E → (P.condSampleMeasure X).real E = 1 := by
  intro P
  have hprob : IsJointProbLaw P := (isJointProbLaw_def P).mpr ⟨inferInstance, inferInstance⟩
  have hreg : P.regFun = η := by
    ext x; rw [CovariateResponseLaw.regFun_def]
    change ∫ y, y ∂(Kernel.deterministic η hη_meas x) = η x
    rw [Kernel.deterministic_apply, integral_dirac]
  have hmon : P ∈ classMon d σ := by
    refine mem_classMon_iff.mpr ⟨hprob, hreg ▸ hη_mono, fun x ↦ ?_⟩
    rw [hreg]; change HasSubgaussianMGF (fun y ↦ y - η x) _ (Kernel.deterministic η hη_meas x)
    rw [Kernel.deterministic_apply]
    refine ⟨fun _ ↦ (integrable_const (1 : ℝ)).congr ?_, fun t ↦ ?_⟩
    · rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_) (by simp : (Measure.dirac (η x)) ({η x}ᶜ) = 0)
      intro hyx; simp [Set.mem_singleton_iff.mp hyx] at hy
    · rw [mgf, integral_dirac, sub_self, mul_zero, Real.exp_zero]
      exact Real.one_le_exp (div_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg t)) zero_le_two)
  refine ⟨hreg, hmon, fun {n} X {E} hE hmem ↦ ?_⟩
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hprob.isProbabilityMeasure_cond (X i)
  let μY : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ P.cond (X i)
  rw [P.condSampleMeasure_real_apply X hE]
  let S_pt : Set (Fin n → ℝ) := Set.pi Set.univ fun i : Fin n ↦ {η (X i)}
  have hS_one : μY S_pt = 1 := by
    rw [Measure.pi_pi]; refine Finset.prod_eq_one fun i _ ↦ ?_
    change Kernel.deterministic η hη_meas (X i) {η (X i)} = 1
    rw [Kernel.deterministic_apply]; simp
  have hS_sub : S_pt ⊆ {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈ E} := fun y hy ↦ by
    have hy_eq : y = fun i ↦ η (X i) := by
      ext i; exact Set.mem_singleton_iff.mp (hy i (Set.mem_univ i))
    simpa [hy_eq] using hmem
  exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    ((by simp [Measure.real, hS_one] : (1 : ℝ) = μY.real S_pt).trans_le
      (measureReal_mono hS_sub (measure_ne_top μY _)))

/-- Two-dimensional counterexample to the literal `r_s = sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ (j_s s))`
radius choice in Lemma 19: there exist `P ∈ classMon 2 (1 / 100) ∩ classReg 2 0 1 8 5`, hypercube
`S₀ 0 ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun` at `r = 1 / 8`, `x_s 0 ≥ S₀ 0`, and
`X 0 ∈ P.marginal.support` satisfying the lower-ball cardinality bound while the conditional
failure probability equals `1 > δ / 2`. -/
theorem not_lemma_hoeffding_for_power_bound_dim_two :
    ∃ (P : CovariateResponseLaw 2) (S₀ : Fin 1 → Set (Fin 2 → ℝ))
      (X : Fin 1 → (Fin 2 → ℝ)) (x_s : Fin 1 → (Fin 2 → ℝ)),
      let σ : ℝ := 1 / 100
      let τ : ℝ := 0
      let γ : ℝ := 1
      let lam : ℝ := 8
      let θ : ℝ := 5
      let α : ℝ := 1 / 2
      let δ : ℝ := 1
      let r : ℝ := 1 / 8
      let r_s : Fin 1 → ℝ := fun s ↦ sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ s)
      P ∈ classMon 2 σ ∩ classReg 2 τ γ lam θ ∧
      S₀ 0 ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun ∧
      θ⁻¹ * r ^ 2 ≤ P.marginal.real (S₀ 0) ∧
      X 0 ∈ P.marginal.support ∧
      (∀ y ∈ S₀ 0, y ≤ x_s 0) ∧
      (2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) *
          (2 * Real.log (2 * (1 : ℝ) / δ) +
            (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (1 : ℝ) / α) +
            3 * Real.log (Real.log (2 * (1 : ℝ)))) ≤
        ((lowerBallIndices (x_s 0) (r_s 0) X).card : ℝ)) ∧
      δ / 2 < (P.condSampleMeasure X).real (⋃ s : Fin 1,
        {𝒟 : Sample 2 1 |
          τ + σ * Real.sqrt
              (((2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (1 : ℝ) / α) +
                  3 * Real.log (Real.log (2 * (1 : ℝ)))) /
                ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)) ≤
            (∑ i ∈ lowerBallIndices (x_s s) (r_s s) X, (𝒟 i).2) /
              ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)}ᶜ) := by
  let η : (Fin 2 → ℝ) → ℝ := fun u ↦ 32 * u 1 - 4
  have hη_cont : Continuous η := (continuous_const.mul (continuous_apply 1)).sub continuous_const
  have hη_mono : Monotone η := fun a b hab ↦ by dsimp [η]; linarith [hab 1]
  obtain ⟨hreg, hmon, hdet⟩ := deterministicLaw_props (μ := unitCubeUnif 2) hη_cont.measurable
    hη_mono (1 / 100)
  let P : CovariateResponseLaw 2 := ⟨unitCubeUnif 2, Kernel.deterministic η hη_cont.measurable⟩
  let z₀ : Fin 2 → ℝ := fun _ ↦ 3 / 8
  let S₀ : Fin 1 → Set (Fin 2 → ℝ) := fun _ ↦ Metric.closedBall z₀ (1 / 8)
  let X : Fin 1 → (Fin 2 → ℝ) := fun _ i ↦ if i = 0 then 1 else 0
  let x_s : Fin 1 → (Fin 2 → ℝ) := fun _ i ↦ if i = 0 then 1 else 1 / 2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨P, S₀, X, x_s, ?_⟩; dsimp only
  have hP_reg : P ∈ classReg 2 0 1 8 5 := by
    refine mem_classReg_iff.mpr ⟨(mem_classMon_iff.mp hmon).1, ?_, ?_⟩
    · intro x hx ρ hρ
      have hxc : x ∈ unitCube 2 := by simpa [P, support_unitCubeUnif] using hx.2
      obtain ⟨hlo, hhi⟩ := unitCubeUnif_real_closedBall_bounds hxc hρ
      have h2r : 0 ≤ (2 * ρ) ^ 2 := sq_nonneg _
      exact ⟨(mul_le_of_le_one_left (sq_nonneg ρ) (by norm_num)).trans hlo,
        hhi.trans (le_mul_of_one_le_left h2r (by norm_num))⟩
    · intro x hx ρ hρ
      have hxc : x ∈ unitCube 2 := by simpa [P, support_unitCubeUnif] using hx.2
      have hx_sup : 0 ≤ η x := hreg ▸ mem_superLevelSet_iff.mp hx.1
      have hx1_ge : 1 / 8 ≤ x 1 := by dsimp [η] at hx_sup; linarith
      let w_pt : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 else min 1 (x 1 + ρ)
      refine ⟨w_pt, ?_, ?_⟩
      · rw [← supClosedBall_def, mem_supClosedBall_iff hρ.1.le]; intro i
        have hxi := mem_unitCube_iff.mp hxc i
        fin_cases i
        · simp [w_pt, hρ.1.le]
        · change |min 1 (x 1 + ρ) - x 1| ≤ ρ
          have hxi1 : 0 ≤ x 1 ∧ x 1 ≤ 1 := hxi
          rw [abs_le]
          rcases le_total 1 (x 1 + ρ) with h1 | h1
          · rw [min_eq_left h1]; exact ⟨by linarith [hρ.1, hxi1.2], by linarith [hρ.1, hxi1.2]⟩
          · rw [min_eq_right h1]; exact ⟨by linarith [hρ.1], by linarith [hρ.1]⟩
      · rw [mem_superLevelSet_iff, hreg, Real.rpow_one]; dsimp [η, w_pt]
        rcases le_total 1 (x 1 + ρ) with hc1 | hc1
        · rw [min_eq_left hc1]; linarith [hρ.2]
        · rw [min_eq_right hc1]; linarith [hρ.1]
  have hS0_sup : S₀ 0 ⊆ superLevelSet (0 + 8 * (1 / 8 : ℝ) ^ (1 : ℝ)) P.regFun := fun x hx ↦ by
    dsimp [S₀, z₀] at hx; rw [← supClosedBall_def, mem_supClosedBall_iff (by norm_num)] at hx
    rw [mem_superLevelSet_iff, hreg, Real.rpow_one]; dsimp [η]
    linarith [(abs_le.mp (hx 1)).1]
  have hmass : (5 : ℝ)⁻¹ * (1 / 8 : ℝ) ^ 2 ≤ P.marginal.real (S₀ 0) := by
    have hz0 : z₀ ∈ unitCube 2 := mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num [z₀], by norm_num [z₀]⟩
    have hr18 : (1 / 8 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact (by norm_num : (5 : ℝ)⁻¹ * (1 / 8 : ℝ) ^ 2 ≤ (1 / 8) ^ 2).trans
      (unitCubeUnif_real_closedBall_bounds hz0 hr18).1
  have hX0_supp : X 0 ∈ P.marginal.support := by
    rw [show P.marginal = unitCubeUnif 2 from rfl, support_unitCubeUnif, mem_unitCube_iff]
    intro i; fin_cases i <;> simp [X]
  have hx_dom : ∀ y ∈ S₀ 0, y ≤ x_s 0 := fun y hy i ↦ by
    dsimp [S₀, z₀] at hy; rw [← supClosedBall_def, mem_supClosedBall_iff (by norm_num)] at hy
    fin_cases i
    · have h0 := (abs_le.mp (hy 0)).2; simp [x_s]; linarith
    · have h1 := (abs_le.mp (hy 1)).2; dsimp [x_s]; linarith
  let r₀ : ℝ := sSup ((fun x ↦ ‖x - x_s 0‖) '' S₀ 0)
  have hr₀_ge : (3 / 4 : ℝ) ≤ r₀ := by
    let y_c : Fin 2 → ℝ := fun _ ↦ 1 / 4
    have hy_mem : y_c ∈ S₀ 0 := by
      dsimp [S₀, z₀]; rw [← supClosedBall_def, mem_supClosedBall_iff (by norm_num)]
      intro _; dsimp [y_c]; norm_num
    have hbdd : BddAbove ((fun x ↦ ‖x - x_s 0‖) '' S₀ 0) := by
      refine ⟨2, ?_⟩; rintro _ ⟨x, hx, rfl⟩; dsimp only
      dsimp [S₀, z₀] at hx; rw [← supClosedBall_def, mem_supClosedBall_iff (by norm_num)] at hx
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i
      · have h0 := abs_le.mp (hx 0); simp only [Fin.zero_eta, Pi.sub_apply, x_s, ↓reduceIte,
          Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
      · have h1 := abs_le.mp (hx 1)
        change |x 1 - x_s 0 1| ≤ 2; dsimp [x_s]; rw [abs_le]
        exact ⟨by linarith, by linarith⟩
    have hnorm : (3 / 4 : ℝ) ≤ ‖y_c - x_s 0‖ :=
      (by simp [y_c, x_s]; norm_num : (3 / 4 : ℝ) ≤ ‖(y_c - x_s 0) 0‖).trans
        (norm_le_pi_norm (y_c - x_s 0) 0)
    exact hnorm.trans (le_csSup hbdd ⟨y_c, hy_mem, rfl⟩)
  have h0_mem : (0 : Fin 1) ∈ lowerBallIndices (x_s 0) r₀ X := by
    rw [mem_lowerBallIndices_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [X, x_s], ?_⟩
    refine ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun i ↦ ?_).trans
      (by linarith : (1 / 2 : ℝ) ≤ r₀)
    fin_cases i <;> simp [X, x_s]
  have hcard_eq : lowerBallIndices (x_s 0) r₀ X = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨h0_mem, fun i _ ↦ Subsingleton.elim i 0⟩
  have hcard_ge : 2 * (1 / 100 : ℝ) ^ 2 / (8 ^ 2 * (1 / 8 : ℝ) ^ (2 * (1 : ℝ))) *
      (2 * Real.log (2 * 1 / 1) + (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * 1 / (1 / 2)) +
        3 * Real.log (Real.log (2 * 1))) ≤ ((lowerBallIndices (x_s 0) r₀ X).card : ℝ) := by
    rw [hcard_eq, Finset.card_singleton, Nat.cast_one,
      show (2 : ℝ) * 1 / 1 = 2 by norm_num, show (5.2 : ℝ) * 1 / (1 / 2) = 10.4 by norm_num,
      show (2 : ℝ) * 1 = 2 by norm_num, show (1 / 8 : ℝ) ^ (2 : ℝ) = 1 / 64 by norm_num]
    have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hl2 : Real.log (10.4 : ℝ) ≤ 9.4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10.4)]
    have hl3 : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos (Real.log_pos one_lt_two).le hl1
    linarith
  refine ⟨⟨hmon, hP_reg⟩, hS0_sup, hmass, hX0_supp, hx_dom, hcard_ge, ?_⟩
  let E_bad : Set (Sample 2 1) := ⋃ s : Fin 1,
    {𝒟 : Sample 2 1 |
      0 + (1 / 100 : ℝ) * Real.sqrt
          (((2.0808 : ℝ) * Real.log ((5.2 : ℝ) * 1 / (1 / 2)) +
              3 * Real.log (Real.log (2 * 1))) /
            ((lowerBallIndices (x_s s) (sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ s)) X).card : ℝ)) ≤
        (∑ i ∈ lowerBallIndices (x_s s) (sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ s)) X, (𝒟 i).2) /
          ((lowerBallIndices (x_s s) (sSup ((fun x ↦ ‖x - x_s s‖) '' S₀ s)) X).card : ℝ)}ᶜ
  have hE_meas : MeasurableSet E_bad := MeasurableSet.iUnion fun s ↦
    (measurableSet_le measurable_const ((Finset.measurable_fun_sum _ fun i _ ↦
      measurable_snd.comp (measurable_pi_apply i)).div_const _)).compl
  have hmem_bad : (fun i : Fin 1 ↦ (X i, η (X i))) ∈ E_bad := by
    refine Set.mem_iUnion.mpr ⟨0, Set.mem_compl ?_⟩
    rw [Set.mem_ofPred_eq, not_le]
    change (∑ i ∈ lowerBallIndices (x_s 0) r₀ X, η (X i)) /
        ((lowerBallIndices (x_s 0) r₀ X).card : ℝ) < _
    rw [hcard_eq, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, div_one]
    have hηX0 : η (X 0) = -4 := by simp [η, X]
    rw [hηX0]
    linarith [Real.sqrt_nonneg ((2.0808 : ℝ) * Real.log ((5.2 : ℝ) * 1 / (1 / 2)) +
      3 * Real.log (Real.log (2 * 1)))]
  rw [hdet X hE_meas hmem_bad]; norm_num

/-- Elementary bound `Real.log (c * u) ≤ c * logPlus u` for `1 ≤ c` and `0 < u`. -/
lemma log_mul_le_mul_logPlus {c u : ℝ} (hc : 1 ≤ c) (hu : 0 < u) :
    Real.log (c * u) ≤ c * logPlus u := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have h1 : Real.log c ≤ (c - 1) * logPlus u :=
    (Real.log_le_sub_one_of_pos hc_pos).trans
      (le_mul_of_one_le_right (sub_nonneg.mpr hc) (one_le_logPlus u))
  rw [Real.log_mul hc_pos.ne' hu.ne']
  linarith [le_logPlus_of_pos hu]

/-- Sum of `S.indicator 1 (X i)` over a finite index type equals the cardinality of
`{i | X i ∈ S}`. -/
lemma sum_indicator_one_eq_card_filter {ι α : Type*} [Fintype ι] (S : Set α)
    [DecidablePred (· ∈ S)] (X : ι → α) :
    (∑ i : ι, S.indicator (1 : α → ℝ) (X i)) =
      ((Finset.univ.filter fun i : ι ↦ X i ∈ S).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : X i ∈ S <;> simp [h]
end

end Papers.arxiv_2305_04852
