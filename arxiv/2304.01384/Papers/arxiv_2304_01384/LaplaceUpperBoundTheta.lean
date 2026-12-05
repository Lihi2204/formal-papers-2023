module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.LaplaceUpperBoundHelpers

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Probability.Density

/-!
# Weak-Limit Characterization of $\theta^*$ for Lemma 4.4(f)

This module proves Lemma 4.4 part `(f)` (`\label{lem:charf}`, `ae_theta_fiber_eq`), showing that
almost surely under any weak limit point $Q^*$, the sixth component $\theta^*$ disintegrates as
$e^{-s} \check\Lambda^*(e_x \mid s) G(\check{\mathbf{L}}^*(s))_{x, y}\,ds$. All results hold under
standard Lean axioms.

## Main declarations and source correspondence

- Lemma 4.4 part `(f)` (`main.tex`, lines 920–988):
  `ae_theta_fiber_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

section ThetaFiberCharacterization

private lemma abs_sub_le_of_toNNReal (s t : ℝ) :
    |((Real.toNNReal s : ℝ) - (Real.toNNReal t : ℝ))| ≤ |s - t| := by
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · rw [Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]
  · push Not at ht
    rw [Real.coe_toNNReal s hs, Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, sub_zero,
      abs_of_nonneg hs, abs_of_nonneg (by linarith)]
    linarith
  · push Not at hs
    rw [Real.toNNReal_of_nonpos hs.le, NNReal.coe_zero, zero_sub, Real.coe_toNNReal t ht, abs_neg,
      abs_of_nonneg ht, abs_of_nonpos (by linarith)]
    linarith
  · push Not at hs ht
    rw [Real.toNNReal_of_nonpos hs.le, Real.toNNReal_of_nonpos ht.le]
    simp [abs_nonneg]

private lemma l1Dist_empirical_controlledRevL_le {S Ω' : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (Xbar : ℕ → Ω' → S) (n : ℕ) (ω : Ω') {T : ℝ} (hTn : T ≤ harmonicTime n)
    {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    l1Dist (empiricalMeasure (fun i ↦ Xbar i ω) (stepIndex (harmonicTime n - u)))
        (controlledRevL Xbar n ω (Real.toNNReal u)) ≤
      2 / ((stepIndex (harmonicTime n - T) : ℝ) + 2) := by
  set s := harmonicTime n - u
  have hs0 : 0 ≤ s := sub_nonneg.mpr (huT.trans hTn)
  set j := stepIndex s
  have hj_ge : stepIndex (harmonicTime n - T) ≤ j := stepIndex_mono (sub_le_sub_left huT _)
  have hcoe_u : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu0
  let emp := fun m ↦ empiricalMeasure (fun i ↦ Xbar i ω) m
  have hrev_eq : controlledRevL Xbar n ω (Real.toNNReal u) = probHarmonicInterp emp s := by
    change probHarmonicTimeRev emp n (Real.toNNReal u : ℝ) = _
    rw [hcoe_u, probHarmonicTimeRev_of_nonneg _ _ hu0]
  rw [hrev_eq]
  have hκ0 : 0 ≤ ((j : ℝ) + 2) * (s - leftGridTime s) :=
    mul_nonneg (by positivity) (sub_leftGridTime_nonneg hs0)
  have hκ1 : ((j : ℝ) + 2) * (s - leftGridTime s) ≤ 1 := by
    have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    calc ((j : ℝ) + 2) * (s - leftGridTime s)
        ≤ ((j : ℝ) + 2) * ((j : ℝ) + 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (sub_leftGridTime_lt s).le hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  set κ := ((j : ℝ) + 2) * (s - leftGridTime s)
  have hcomb : probHarmonicInterp emp s = convexCombProb κ hκ0 hκ1 (emp (j + 1)) (emp j) := by
    refine ext_probMass fun z ↦ ?_
    rw [← probVec_apply, probVec_probHarmonicInterp, harmonicInterp_of_nonneg _ hs0,
      probMass_convexCombProb]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, probVec_apply]
    ring
  rw [hcomb, l1Dist_def]
  have hdiff_vec : probVec (emp j) -
      probVec (convexCombProb κ hκ0 hκ1 (emp (j + 1)) (emp j)) =
      (-κ) • (probVec (emp (j + 1)) - probVec (emp j)) := by
    ext z; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, probVec_apply,
      probMass_convexCombProb]; ring
  rw [hdiff_vec, l1Norm_smul, abs_neg, abs_of_nonneg hκ0]
  have hle_j : κ * l1Dist (emp (j + 1)) (emp j) ≤ 2 / ((j : ℝ) + 2) :=
    (mul_le_of_le_one_left (l1Dist_nonneg _ _) hκ1).trans (l1Dist_empiricalMeasure_succ_le _ j)
  refine hle_j.trans (div_le_div_of_nonneg_left zero_le_two (by positivity) ?_)
  exact add_le_add_left (Nat.cast_le.mpr hj_ge) 2

/-- **Lemma 4.4 part `(f)` (`\ref{lem:charf}`)**: $Q^*$-almost surely, $\theta^*$ satisfies the
kernel product disintegration with density
$e^{-s}\check\Lambda^*(e_x \mid s) G(\check{\mathbf{L}}^*(s))_{x,y}$. -/
theorem ae_theta_fiber_eq {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {L_G : ℝ} (hLG : HasKernelLipschitz G L_G) (x₀ : S)
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    {Qstar : ProbabilityMeasure (ControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar))
    (hae_lam : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleLambda z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
          ∫⁻ s in B, ENNReal.ofReal (probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
            ∂nnrealLebesgue)
    {G_test : ℕ → ℕ → C_c(ℝ≥0, ℝ)}
    (hEmb : Topology.IsEmbedding (fun (μ : LocallyFiniteMeasure ℝ≥0) (p : ℕ × ℕ) ↦
      ∫ s, G_test p.1 p.2 s ∂(μ : Measure ℝ≥0))) :
    ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x y : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleTheta z : Measure (S × S × ℝ≥0)) ({x} ×ˢ ({y} ×ˢ B)) =
          ∫⁻ s in B, ENNReal.ofReal (Real.exp (-(s : ℝ)) *
            probMass (disintegrateLambda x₀ (tupleLambda z) s) x * G (tupleL z s) x y)
            ∂nnrealLebesgue := by
  classical
  have hae_lip_L : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      tupleL z ∈ compactL1LipschitzPaths S := by
    let F_lip : Set (ControlledTupleSpace S) := tupleL ⁻¹' compactL1LipschitzPaths S
    have hclosed : IsClosed F_lip :=
      (isCompact_compactL1LipschitzPaths S).isClosed.preimage continuous_tupleL
    exact ae_mem_of_isClosed_of_forall_ae
      (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
      (fun _ ↦ rfl) hQ hclosed fun k ↦ Filter.Eventually.of_forall fun ω s t ↦
        l1Dist_controlledRevL_le (Xbar k) (n k) ω s t
  have h_abs_int : ∀ (x y : S) (p : ℕ × ℕ),
      ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        ∫ s, G_test p.1 p.2 s ∂(fiberMeasure2 (tupleTheta z : Measure _) x y : Measure ℝ≥0) =
          ∫ u in (0 : ℝ)..(ccSupportBound (G_test p.1 p.2) : ℝ),
            Real.exp (-u) * probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
              G (tupleL z (Real.toNNReal u)) x y *
                (G_test p.1 p.2) (Real.toNNReal u) := by
    intro x y p
    let h : C_c(ℝ≥0, ℝ) := G_test p.1 p.2
    let T : ℝ≥0 := ccSupportBound h
    let h_cont_real : ℝ → ℝ := fun u ↦ h (Real.toNNReal u)
    have hh_cont : Continuous h_cont_real := (map_continuous h).comp continuous_real_toNNReal
    obtain ⟨M_h, hM_h⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
        hh_cont.continuousOn
    have hM_h_nn : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), |h_cont_real u| ≤ max M_h 0 := fun u hu ↦
      (Real.norm_eq_abs _ ▸ hM_h u hu).trans (le_max_left _ _)
    let bcf2 : (S × S × ℝ≥0) →ᵇ ℝ := liftBcf2 x y h
    have heach_q : ∀ q : ℕ, (0 < q) →
        ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
          |(∫ s, h s ∂(fiberMeasure2 (tupleTheta z : Measure _) x y : Measure ℝ≥0)) -
            ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
              G (tupleL z (Real.toNNReal u)) x y * h_cont_real u| ≤
            4 * max M_h 0 * L_G * (T : ℝ) * (1 / (q : ℝ)) := by
      intro q hq
      let Δ : ℝ := 1 / (q : ℝ)
      have hΔ : 0 < Δ := by positivity
      let N : ℕ := Nat.ceil ((T : ℝ) * (q : ℝ))
      have hTN : (T : ℝ) ≤ (N : ℝ) * Δ := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        have h1 : (T : ℝ) * (q : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
        dsimp only [Δ]; rw [mul_one_div, le_div_iff₀ hq_pos]; exact h1
      let phi : ℕ → C_c(ℝ≥0, ℝ) := fun i ↦
        ⟨⟨fun s ↦ h s * hatBasis Δ i (s : ℝ),
          (map_continuous h).mul ((continuous_hatBasis Δ i).comp NNReal.continuous_coe)⟩,
          HasCompactSupport.of_support_subset_isCompact h.hasCompactSupport fun _ hs ↦
            subset_tsupport h (left_ne_zero_of_mul hs)⟩
      let Φ_q : ControlledTupleSpace S → ℝ := fun z ↦
        (∫ q', bcf2 q' ∂(tupleTheta z : Measure _)) -
          ∑ i ∈ Finset.range (N + 1),
            G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y *
              ∫ w, liftCc1 x (expNegMulCc (phi i)) w ∂(tupleLambda z : Measure (S × ℝ≥0))
      have hΦq_cont : Continuous Φ_q := by
        refine ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf2).comp
          continuous_tupleTheta).sub ?_
        refine continuous_finsetSum (Finset.range (N + 1)) fun i _ ↦ ?_
        have hG_i : Continuous (fun z : ControlledTupleSpace S ↦
            G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y) :=
          (hLG.continuous_apply x y).comp
            ((continuous_eval_const (Real.toNNReal ((i : ℝ) * Δ))).comp continuous_tupleL)
        have hL_i : Continuous (fun z : ControlledTupleSpace S ↦
            ∫ w, liftCc1 x (expNegMulCc (phi i)) w ∂(tupleLambda z : Measure (S × ℝ≥0))) :=
          (LocallyFiniteMeasure.continuous_integral (liftCc1 x (expNegMulCc (phi i)))).comp
            continuous_tupleLambda
        exact hG_i.mul hL_i
      have h_est_q : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
          |Φ_q z| ≤ 2 * max M_h 0 * L_G * (T : ℝ) * Δ := by
        let Φ_eff : ControlledTupleSpace S → ℝ := fun z ↦
          max (|Φ_q z| - 2 * max M_h 0 * L_G * (T : ℝ) * Δ) 0
        have hΦeff_cont : Continuous Φ_eff :=
          ((continuous_abs.comp hΦq_cont).sub continuous_const).max continuous_const
        let termExp : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun i k σ ↦
          if ∀ j, |σ j| ≤ 1 then
            |∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-s) * (phi i (Real.toNNReal s)) *
              (σ (stepIndex (harmonicTime (n k) - s) + 1) -
                σ (stepIndex (harmonicTime (n k) - s)))|
          else 0
        let b_err : ℕ → ℝ := fun k ↦
          max M_h 0 * (3 / (n k : ℝ)) * (T : ℝ) +
            max M_h 0 * (T : ℝ) * L_G *
              (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) +
            ∑ i ∈ Finset.range (N + 1), sSup (termExp i k '' Set.univ)
        have hb_err_tendsto : Tendsto b_err atTop (𝓝 0) := by
          have ht1 : Tendsto (fun k ↦ max M_h 0 * (3 / (n k : ℝ)) * (T : ℝ)) atTop (𝓝 0) := by
            have hinv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_top)
            simpa [div_eq_mul_inv] using
              ((tendsto_const_nhds.mul ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv)).mul
                (tendsto_const_nhds (x := (T : ℝ))))
          have ht2 : Tendsto (fun k ↦ max M_h 0 * (T : ℝ) * L_G *
              (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2))) atTop (𝓝 0) := by
            have hstep := tendsto_stepIndex_atTop.comp
              ((tendsto_harmonicTime_atTop.comp hn_top).atTop_add
                (tendsto_const_nhds (x := -(T : ℝ))))
            have hinv : Tendsto (fun k ↦
                ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
              simpa [Function.comp_def, ← sub_eq_add_neg] using tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop.comp hstep).atTop_add
                  (tendsto_const_nhds (x := (2 : ℝ))))
            simpa [div_eq_mul_inv] using
              ((tendsto_const_nhds (x := max M_h 0 * (T : ℝ) * L_G)).mul
                ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv))
          have ht3_i : ∀ i : ℕ,
              Tendsto (fun k ↦ sSup (termExp i k '' Set.univ)) atTop (𝓝 0) := fun i ↦ by
            rw [Metric.tendsto_atTop]; intro ε hε
            have hphi_cont : Continuous (fun s : ℝ ↦
                Real.exp (-s) * (phi i (Real.toNNReal s))) :=
              (Real.continuous_exp.comp continuous_neg).mul
                ((map_continuous (phi i)).comp continuous_real_toNNReal)
            obtain ⟨N₁, hN₁⟩ := uniform_tendsto_integral_mul_sub_stepIndex_succ
              hphi_cont (NNReal.coe_nonneg T) (half_pos hε)
            obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop N₁)
            refine ⟨K₁, fun k hk ↦ ?_⟩
            have hnn : 0 ≤ sSup (termExp i k '' Set.univ) := by
              refine Real.sSup_nonneg ?_
              rintro _ ⟨σ, _, rfl⟩
              dsimp only [termExp]
              split_ifs <;> [exact abs_nonneg _; exact le_rfl]
            have hle : sSup (termExp i k '' Set.univ) ≤ ε / 2 := by
              refine Real.sSup_le ?_ (half_pos hε).le
              rintro _ ⟨σ, _, rfl⟩
              dsimp only [termExp]
              split_ifs with hσ
              · exact (hN₁ (n k) (hK₁ k hk) σ hσ).le
              · exact (half_pos hε).le
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
            exact hle.trans_lt (half_lt_self hε)
          have ht3 : Tendsto (fun k ↦ ∑ i ∈ Finset.range (N + 1), sSup (termExp i k '' Set.univ))
              atTop (𝓝 0) := by
            have hz : (0 : ℝ) = ∑ _i ∈ Finset.range (N + 1), (0 : ℝ) := by simp
            rw [hz]
            exact tendsto_finsetSum (Finset.range (N + 1)) fun i _ ↦ ht3_i i
          simpa [b_err] using (ht1.add ht2).add ht3
        have hae0 : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)), Φ_eff z = 0 := by
          refine ae_eq_zero_of_tendsto_ae_bound
            (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
            (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
            (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
            (fun _ ↦ rfl) hQ hΦeff_cont hb_err_tendsto ?_
          filter_upwards [(tendsto_harmonicTime_atTop.comp hn_top).eventually_ge_atTop (T : ℝ)]
            with k hTk
          refine Filter.Eventually.of_forall fun ω ↦ ?_
          dsimp only [Φ_eff]
          rw [abs_of_nonneg (le_max_right _ _)]
          refine max_le ?_ (add_nonneg (add_nonneg
            (mul_nonneg (mul_nonneg (le_max_right _ _) (div_nonneg (by norm_num)
              (Nat.cast_nonneg _))) (NNReal.coe_nonneg T))
            (mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (NNReal.coe_nonneg T))
              hLG.1.le) (div_nonneg (by norm_num) (by positivity))))
            (Finset.sum_nonneg fun i _ ↦ Real.sSup_nonneg (by
              rintro _ ⟨σ, _, rfl⟩; dsimp only [termExp]
              split_ifs <;> [exact abs_nonneg _; exact le_rfl])))
          dsimp only [Φ_q, tupleTheta_controlledTuple, tupleL_controlledTuple,
            tupleLambda_controlledTuple]
          let ρ_θ : ℝ≥0 → ℝ := fun s ↦
            if (s : ℝ) < harmonicTime (n k) ∧
                Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ))) ω = x
            then harmonicDiscountDensity (n k) s *
              G (empiricalMeasure (fun i ↦ Xbar k i ω)
                (stepIndex (harmonicTime (n k) - (s : ℝ)))) x y
            else 0
          have hm_idx : Measurable (fun s : ℝ≥0 ↦ stepIndex (harmonicTime (n k) - (s : ℝ))) :=
            measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)
          have hρ_θ_meas : Measurable ρ_θ :=
            Measurable.ite
              ((measurableSet_lt measurable_coe_nnreal_real measurable_const).inter
                (((Measurable.of_discrete (f := fun j ↦ Xbar k j ω)).comp hm_idx)
                  (measurableSet_singleton x)))
              ((measurable_harmonicDiscountDensity (n k)).mul
                ((Measurable.of_discrete (f := fun j ↦
                  G (empiricalMeasure (fun i ↦ Xbar k i ω) j) x y)).comp hm_idx))
              measurable_const
          have hρ_θ_nn : ∀ s, 0 ≤ ρ_θ s := fun s ↦ by
            dsimp [ρ_θ]; split_ifs
            · exact mul_nonneg (harmonicDiscountDensity_nonneg _ _) ((hG _).nonneg _ _)
            · exact le_rfl
          have h_θ_spec : ∀ {B : Set ℝ≥0}, MeasurableSet B →
              (fiberMeasure2 (controlledTheta G hG (Xbar k) (hn k) ω :
                Measure (S × S × ℝ≥0)) x y : Measure ℝ≥0) B =
                ∫⁻ s in B, ENNReal.ofReal (ρ_θ s) ∂nnrealLebesgue := fun {B} hB ↦ by
            rw [fiberMeasure2_apply _ x y hB,
              controlledTheta_apply_singleton_prod G hG (Xbar k) (hn k) ω x y hB]
            refine setLIntegral_congr_fun hB fun s _ ↦ ?_
            by_cases hx_eq : Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ))) ω = x
            · by_cases hlt : (s : ℝ) < harmonicTime (n k)
              · simp [ρ_θ, hx_eq, hlt]
              · simp [ρ_θ, harmonicDiscountDensity_apply, hx_eq, hlt]
            · simp [ρ_θ, hx_eq]
          have h_int_θ : (∫ q', bcf2 q' ∂(controlledTheta G hG (Xbar k) (hn k) ω :
                Measure (S × S × ℝ≥0))) =
              ∫ u in (0 : ℝ)..(T : ℝ), ρ_θ (Real.toNNReal u) * h_cont_real u := by
            rw [← integral_fiberMeasure2]
            exact integral_cc_of_nnrealDensity hρ_θ_meas hρ_θ_nn h_θ_spec h
              (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
          have hG_le1 : ∀ (m : ProbabilityMeasure S) (a b : S), G m a b ≤ 1 := fun m a b ↦
            (Finset.single_le_sum (f := fun z ↦ G m a z) (fun z _ ↦ (hG m).nonneg a z)
              (Finset.mem_univ b)).trans_eq ((hG m).row_sum a)
          have h_int_lam_sum :
              (∑ i ∈ Finset.range (N + 1),
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  ∫ w, liftCc1 x (expNegMulCc (phi i)) w
                    ∂(controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0))) =
              ∫ u in (0 : ℝ)..(T : ℝ),
                (Real.exp (-u) *
                  ({x} : Set S).indicator (1 : S → ℝ)
                    (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω) *
                  ∑ i ∈ Finset.range (N + 1),
                    G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                      hatBasis Δ i u) * h_cont_real u := by
            have h_i : ∀ i : ℕ,
                (∫ w, liftCc1 x (expNegMulCc (phi i)) w
                  ∂(controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0))) =
                ∫ u in (0 : ℝ)..(T : ℝ),
                  Real.exp (-u) *
                    ({x} : Set S).indicator (1 : S → ℝ)
                      (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω) *
                    hatBasis Δ i u * h_cont_real u := fun i ↦ by
              rw [← integral_fiberMeasure1]
              have hcc := integral_cc_of_nnrealDensity (measurable_rhoLambda (Xbar k) (n k) ω x)
                (fun s ↦ (rhoLambda_bounds (Xbar k) (n k) ω x s).1)
                (fun hB ↦ fiberMeasure1_controlledRevLambda_eq (Xbar k) (n k) ω x hB)
                (expNegMulCc (phi i)) (fun s hs ↦ by
                  change Real.exp (-(s : ℝ)) * (h s * hatBasis Δ i (s : ℝ)) = 0
                  rw [apply_eq_zero_of_ge_ccSupportBound h hs.le, zero_mul, mul_zero])
              rw [hcc, intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
                intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
                ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
              refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
              have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
              have hlt : (Real.toNNReal u : ℝ) < harmonicTime (n k) := hcoe.symm ▸ hu.2.trans_le hTk
              change rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u) *
                  (Real.exp (-(Real.toNNReal u : ℝ)) *
                    (h (Real.toNNReal u) * hatBasis Δ i (Real.toNNReal u : ℝ))) = _
              rw [hcoe, rhoLambda_apply]
              dsimp only [h_cont_real]
              by_cases hx : Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω = x
              · have hm : Real.toNNReal u ∈ {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
                    Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω = x} := by
                  simpa [hcoe] using ⟨hu.2.trans_le hTk, hx⟩
                rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_singleton_iff.mpr hx),
                  Pi.one_apply, Pi.one_apply]; ring
              · have hm : Real.toNNReal u ∉ {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
                    Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω = x} := by
                  intro h1; exact hx (by simpa [hcoe] using h1.2)
                rw [Set.indicator_of_notMem hm,
                  Set.indicator_of_notMem (fun h1 ↦ hx (Set.mem_singleton_iff.mp h1))]; ring
            have hi_term : ∀ i : ℕ, IntervalIntegrable (fun u ↦
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  (Real.exp (-u) *
                    ({x} : Set S).indicator (1 : S → ℝ)
                      (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω) *
                    hatBasis Δ i u * h_cont_real u)) volume 0 (T : ℝ) := fun i ↦ by
              have hm_ind : Measurable (fun u : ℝ ↦
                  ({x} : Set S).indicator (1 : S → ℝ)
                    (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω)) :=
                (Measurable.of_discrete (f := fun j ↦
                  ({x} : Set S).indicator (1 : S → ℝ) (Xbar k (j + 1) ω))).comp
                  (measurable_stepIndex.comp (measurable_const.sub measurable_id))
              have hcont_i : Continuous (fun u : ℝ ↦
                  Real.exp (-u) * hatBasis Δ i u * h_cont_real u) :=
                ((Real.continuous_exp.comp continuous_neg).mul (continuous_hatBasis Δ i)).mul
                  hh_cont
              have hi_inner : IntervalIntegrable (fun u ↦
                  ({x} : Set S).indicator (1 : S → ℝ)
                    (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω) *
                  (Real.exp (-u) * hatBasis Δ i u * h_cont_real u)) volume 0 (T : ℝ) := by
                refine ((hcont_i.intervalIntegrable 0 (T : ℝ)).norm.const_mul 1).mono_fun'
                  (hm_ind.aestronglyMeasurable.mul hcont_i.aestronglyMeasurable)
                  (Filter.Eventually.of_forall fun u ↦ ?_)
                change ‖({x} : Set S).indicator (1 : S → ℝ)
                    (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω) *
                    (Real.exp (-u) * hatBasis Δ i u * h_cont_real u)‖ ≤
                  1 * ‖Real.exp (-u) * hatBasis Δ i u * h_cont_real u‖
                rw [Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
                refine mul_le_of_le_one_left (abs_nonneg _) ?_
                by_cases hx : Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω = x <;> simp [hx]
              refine (hi_inner.const_mul
                (G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y)).congr_ae
                (Filter.Eventually.of_forall fun u ↦ ?_)
              dsimp only; ring
            simp_rw [h_i, ← intervalIntegral.integral_const_mul]
            rw [← intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := (T : ℝ))
              fun i _ ↦ hi_term i]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            have hlhs : ∑ i ∈ Finset.range (N + 1),
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  (Real.exp (-u) *
                    ({x} : Set S).indicator (1 : S → ℝ)
                      (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω) *
                    hatBasis Δ i u * h_cont_real u) =
                (Real.exp (-u) *
                  ({x} : Set S).indicator (1 : S → ℝ)
                    (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω) *
                  ∑ i ∈ Finset.range (N + 1),
                    G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                      hatBasis Δ i u) * h_cont_real u := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            exact hlhs
          let σω : ℕ → ℝ := fun j ↦ ({x} : Set S).indicator (1 : S → ℝ) (Xbar k j ω)
          have hσω_bdd : ∀ j, |σω j| ≤ 1 := fun j ↦ by
            dsimp [σω]; by_cases hj : Xbar k j ω = x <;> simp [hj]
          let g_ω : ℝ → ℝ := fun u ↦
            ∑ i ∈ Finset.range (N + 1),
              G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                hatBasis Δ i u
          let f₁ : ℝ → ℝ := fun u ↦
            (stepWeight (harmonicTime (n k) - u) / (n k : ℝ) - Real.exp (-u)) *
              σω (stepIndex (harmonicTime (n k) - u)) *
                G (empiricalMeasure (fun i ↦ Xbar k i ω)
                  (stepIndex (harmonicTime (n k) - u))) x y * h_cont_real u
          let f₂ : ℝ → ℝ := fun u ↦
            Real.exp (-u) * σω (stepIndex (harmonicTime (n k) - u)) *
              (G (empiricalMeasure (fun i ↦ Xbar k i ω)
                  (stepIndex (harmonicTime (n k) - u))) x y -
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y) * h_cont_real u
          let f₃ : ℝ → ℝ := fun u ↦
            Real.exp (-u) * σω (stepIndex (harmonicTime (n k) - u)) *
              (G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y - g_ω u) *
                h_cont_real u
          let f₄ : ℝ → ℝ := fun u ↦
            ∑ i ∈ Finset.range (N + 1),
              G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                (Real.exp (-u) * (phi i (Real.toNNReal u)) *
                  (σω (stepIndex (harmonicTime (n k) - u)) -
                    σω (stepIndex (harmonicTime (n k) - u) + 1)))
          have hi_θ : IntervalIntegrable
              (fun u ↦ ρ_θ (Real.toNNReal u) * h_cont_real u) volume 0 (T : ℝ) := by
            refine intervalIntegrable_nnrealDensity_mul hρ_θ_meas hρ_θ_nn
              (M := (n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k))) (fun s ↦ ?_) hh_cont
              0 (T : ℝ)
            dsimp only [ρ_θ]; rw [harmonicDiscountDensity_apply]
            split_ifs with h1 h2
            · exact (mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (stepWeight_pos _).le) (hG_le1 _ _ _)).trans (mul_le_mul_of_nonneg_left
                  (stepWeight_mono (sub_le_self _ (NNReal.coe_nonneg _)))
                  (inv_nonneg.mpr (Nat.cast_nonneg _)))
            · exact absurd h1.1 h2
            · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (stepWeight_pos _).le
          have hi_lam_sum : IntervalIntegrable (fun u ↦
              (Real.exp (-u) * σω (stepIndex (harmonicTime (n k) - u) + 1) * g_ω u) *
                h_cont_real u) volume 0 (T : ℝ) := by
            have hi_i : ∀ i ∈ Finset.range (N + 1), IntervalIntegrable (fun u ↦
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  (Real.exp (-u) * hatBasis Δ i u * h_cont_real u) *
                  σω (stepIndex (harmonicTime (n k) - u) + 1)) volume 0 (T : ℝ) := fun i _ ↦ by
              have hm_ind : Measurable (fun u : ℝ ↦
                  σω (stepIndex (harmonicTime (n k) - u) + 1)) :=
                (Measurable.of_discrete (f := fun j ↦ σω (j + 1))).comp
                  (measurable_stepIndex.comp (measurable_const.sub measurable_id))
              have hcont_i : Continuous (fun u : ℝ ↦
                  G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                    (Real.exp (-u) * hatBasis Δ i u * h_cont_real u)) :=
                continuous_const.mul (((Real.continuous_exp.comp continuous_neg).mul
                  (continuous_hatBasis Δ i)).mul hh_cont)
              refine ((hcont_i.intervalIntegrable 0 (T : ℝ)).norm.const_mul 1).mono_fun'
                (hcont_i.aestronglyMeasurable.mul hm_ind.aestronglyMeasurable)
                (Filter.Eventually.of_forall fun u ↦ ?_)
              change ‖G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                    (Real.exp (-u) * hatBasis Δ i u * h_cont_real u) *
                    σω (stepIndex (harmonicTime (n k) - u) + 1)‖ ≤
                  1 * ‖G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                    (Real.exp (-u) * hatBasis Δ i u * h_cont_real u)‖
              rw [Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (hσω_bdd (stepIndex (harmonicTime (n k) - u) + 1))
            refine (IntervalIntegrable.sum (Finset.range (N + 1)) hi_i).congr_ae
              (Filter.Eventually.of_forall fun u ↦ ?_)
            rw [Finset.sum_apply]
            dsimp only [g_ω]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          have hm_rev_r : Measurable (fun u : ℝ ↦ stepIndex (harmonicTime (n k) - u)) :=
            measurable_stepIndex.comp (measurable_const.sub measurable_id)
          have hL_cont : Continuous (fun u : ℝ ↦
              G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y) :=
            (hLG.continuous_apply x y).comp
              ((controlledRevL (Xbar k) (n k) ω).continuous.comp continuous_real_toNNReal)
          have hg_cont : Continuous g_ω := continuous_finsetSum (Finset.range (N + 1)) fun i _ ↦
            continuous_const.mul (continuous_hatBasis Δ i)
          have hi_f1 : IntervalIntegrable f₁ volume 0 (T : ℝ) := by
            have hm1 : Measurable f₁ :=
              ((((measurable_stepWeight.comp (measurable_const.sub measurable_id)).div_const
                  (n k : ℝ)).sub (Real.continuous_exp.comp continuous_neg).measurable).mul
                ((Measurable.of_discrete (f := σω)).comp hm_rev_r)).mul
                ((Measurable.of_discrete (f := fun j ↦
                  G (empiricalMeasure (fun i ↦ Xbar k i ω) j) x y)).comp hm_rev_r) |>.mul
                  hh_cont.measurable
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)]
            refine ⟨hm1.aestronglyMeasurable, HasFiniteIntegral.restrict_of_bounded
              (C := max M_h 0 * (3 / (n k : ℝ))) measure_Ioc_lt_top ?_⟩
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
            dsimp only [f₁]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            have h1 := abs_stepWeight_div_sub_exp_neg_le (hn k) hmem.1 (hmem.2.trans hTk)
            have h2 := hσω_bdd (stepIndex (harmonicTime (n k) - u))
            have hG_bd : |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                (stepIndex (harmonicTime (n k) - u))) x y| ≤ 1 := by
              rw [abs_of_nonneg ((hG _).nonneg _ _)]; exact hG_le1 _ _ _
            have h3 := hM_h_nn u hmem
            calc |stepWeight (harmonicTime (n k) - u) / (n k : ℝ) - Real.exp (-u)| *
                  |σω (stepIndex (harmonicTime (n k) - u))| *
                  |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                    (stepIndex (harmonicTime (n k) - u))) x y| *
                  |h_cont_real u|
                ≤ (3 / (n k : ℝ)) * 1 * 1 * max M_h 0 :=
                  mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                    hG_bd (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
              _ = max M_h 0 * (3 / (n k : ℝ)) := by ring
          have hi_f2 : IntervalIntegrable f₂ volume 0 (T : ℝ) := by
            have hm2 : Measurable f₂ :=
              (((Real.continuous_exp.comp continuous_neg).measurable.mul
                ((Measurable.of_discrete (f := σω)).comp hm_rev_r)).mul
                (((Measurable.of_discrete (f := fun j ↦
                  G (empiricalMeasure (fun i ↦ Xbar k i ω) j) x y)).comp hm_rev_r).sub
                  hL_cont.measurable)).mul hh_cont.measurable
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)]
            refine ⟨hm2.aestronglyMeasurable, HasFiniteIntegral.restrict_of_bounded
              (C := max M_h 0 * L_G *
                (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)))
              measure_Ioc_lt_top ?_⟩
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
            dsimp only [f₂]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            have hexp : |Real.exp (-u)| ≤ 1 := by
              rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hmem.1]
            have hsw := hσω_bdd (stepIndex (harmonicTime (n k) - u))
            have hL_step := l1Dist_empirical_controlledRevL_le (Xbar k) (n k) ω hTk hmem.1 hmem.2
            have hG_diff : |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                  (stepIndex (harmonicTime (n k) - u))) x y -
                  G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y| ≤
                L_G * (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) :=
              (hLG.abs_sub_le _ _ x y).trans (mul_le_mul_of_nonneg_left hL_step hLG.1.le)
            calc |Real.exp (-u)| * |σω (stepIndex (harmonicTime (n k) - u))| *
                  |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                      (stepIndex (harmonicTime (n k) - u))) x y -
                    G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y| *
                  |h_cont_real u|
                ≤ 1 * 1 * (L_G * (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2))) *
                    max M_h 0 :=
                  mul_le_mul (mul_le_mul (mul_le_mul hexp hsw (abs_nonneg _) zero_le_one)
                    hG_diff (abs_nonneg _) (by positivity)) (hM_h_nn u hmem) (abs_nonneg _)
                    (mul_nonneg (by positivity) (mul_nonneg hLG.1.le (by positivity)))
              _ = max M_h 0 * L_G *
                  (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) := by ring
          have hi_f3 : IntervalIntegrable f₃ volume 0 (T : ℝ) := by
            have hm3 : Measurable f₃ :=
              (((Real.continuous_exp.comp continuous_neg).measurable.mul
                ((Measurable.of_discrete (f := σω)).comp hm_rev_r)).mul
                (hL_cont.measurable.sub hg_cont.measurable)).mul hh_cont.measurable
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)]
            refine ⟨hm3.aestronglyMeasurable, HasFiniteIntegral.restrict_of_bounded
              (C := 2 * max M_h 0 * L_G * Δ) measure_Ioc_lt_top ?_⟩
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
            dsimp only [f₃]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
            have hexp : |Real.exp (-u)| ≤ 1 := by
              rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hmem.1]
            have hsw := hσω_bdd (stepIndex (harmonicTime (n k) - u))
            have hg_lip : ∀ s t : ℝ,
                |G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s)) x y -
                  G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal t)) x y| ≤
                (2 * L_G) * |s - t| := fun s t ↦ by
              refine (hLG.abs_sub_le _ _ x y).trans ?_
              have hL0 := l1Dist_controlledRevL_le (Xbar k) (n k) ω (Real.toNNReal t)
                (Real.toNNReal s)
              have hL : l1Dist (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s))
                  (controlledRevL (Xbar k) (n k) ω (Real.toNNReal t)) ≤ 2 * |s - t| :=
                hL0.trans (by
                  rw [show ((Real.toNNReal s : ℝ) - (Real.toNNReal t : ℝ)) =
                    (Real.toNNReal s : ℝ) - (Real.toNNReal t : ℝ) from rfl]
                  exact mul_le_mul_of_nonneg_left (abs_sub_le_of_toNNReal s t) zero_le_two)
              calc L_G * l1Dist (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s))
                    (controlledRevL (Xbar k) (n k) ω (Real.toNNReal t))
                  ≤ L_G * (2 * |s - t|) := mul_le_mul_of_nonneg_left hL hLG.1.le
                _ = (2 * L_G) * |s - t| := by ring
            have hhat : |G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y - g_ω u| ≤
                (2 * L_G) * Δ :=
              abs_sub_sum_mul_hatBasis_le hΔ (mul_nonneg zero_le_two hLG.1.le) N hg_lip
                hmem.1 (hmem.2.trans hTN)
            calc |Real.exp (-u)| * |σω (stepIndex (harmonicTime (n k) - u))| *
                  |G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y - g_ω u| *
                  |h_cont_real u|
                ≤ 1 * 1 * ((2 * L_G) * Δ) * max M_h 0 :=
                  mul_le_mul (mul_le_mul (mul_le_mul hexp hsw (abs_nonneg _) zero_le_one)
                    hhat (abs_nonneg _) (by positivity)) (hM_h_nn u hmem) (abs_nonneg _)
                    (mul_nonneg (by positivity)
                      (mul_nonneg (mul_nonneg zero_le_two hLG.1.le) hΔ.le))
              _ = 2 * max M_h 0 * L_G * Δ := by ring
          have hi_f4 : IntervalIntegrable f₄ volume 0 (T : ℝ) := by
            have hsum : IntervalIntegrable (∑ i ∈ Finset.range (N + 1), fun u ↦
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  (Real.exp (-u) * (phi i (Real.toNNReal u)) *
                    (σω (stepIndex (harmonicTime (n k) - u)) -
                      σω (stepIndex (harmonicTime (n k) - u) + 1)))) volume 0 (T : ℝ) := by
              refine IntervalIntegrable.sum (Finset.range (N + 1)) fun i _ ↦ ?_
              have hcont_i : Continuous (fun u : ℝ ↦
                  Real.exp (-u) * (phi i (Real.toNNReal u))) :=
                (Real.continuous_exp.comp continuous_neg).mul
                  ((map_continuous (phi i)).comp continuous_real_toNNReal)
              have hm_σdiff : Measurable (fun u : ℝ ↦
                  σω (stepIndex (harmonicTime (n k) - u)) -
                    σω (stepIndex (harmonicTime (n k) - u) + 1)) :=
                ((Measurable.of_discrete (f := σω)).comp hm_rev_r).sub
                  ((Measurable.of_discrete (f := fun j ↦ σω (j + 1))).comp hm_rev_r)
              have hi_inner : IntervalIntegrable (fun u ↦
                  (Real.exp (-u) * (phi i (Real.toNNReal u))) *
                    (σω (stepIndex (harmonicTime (n k) - u)) -
                      σω (stepIndex (harmonicTime (n k) - u) + 1))) volume 0 (T : ℝ) := by
                refine ((hcont_i.intervalIntegrable 0 (T : ℝ)).norm.const_mul 2).mono_fun'
                  (hcont_i.aestronglyMeasurable.mul hm_σdiff.aestronglyMeasurable)
                  (Filter.Eventually.of_forall fun u ↦ ?_)
                change ‖(Real.exp (-u) * (phi i (Real.toNNReal u))) *
                    (σω (stepIndex (harmonicTime (n k) - u)) -
                      σω (stepIndex (harmonicTime (n k) - u) + 1))‖ ≤
                  2 * ‖Real.exp (-u) * (phi i (Real.toNNReal u))‖
                rw [Real.norm_eq_abs, abs_mul, mul_comm 2, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
                  linarith [hσω_bdd (stepIndex (harmonicTime (n k) - u)),
                    hσω_bdd (stepIndex (harmonicTime (n k) - u) + 1)])) (abs_nonneg _)
              exact hi_inner.const_mul _
            refine hsum.congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
            simp only [Finset.sum_apply, f₄]
          have h_eq_on : EqOn (fun u ↦ ρ_θ (Real.toNNReal u) * h_cont_real u -
              (Real.exp (-u) * σω (stepIndex (harmonicTime (n k) - u) + 1) * g_ω u) *
                h_cont_real u)
              (fun u ↦ f₁ u + f₂ u + f₃ u + f₄ u) (Ioo 0 (T : ℝ)) := fun u hu ↦ by
            have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
            have hlt : u < harmonicTime (n k) := hu.2.trans_le hTk
            have hρ : ρ_θ (Real.toNNReal u) = (stepWeight (harmonicTime (n k) - u) / (n k : ℝ)) *
                σω (stepIndex (harmonicTime (n k) - u)) *
                  G (empiricalMeasure (fun i ↦ Xbar k i ω)
                    (stepIndex (harmonicTime (n k) - u))) x y := by
              dsimp only [ρ_θ, σω]; rw [harmonicDiscountDensity_apply, hcoe]
              by_cases hx : Xbar k (stepIndex (harmonicTime (n k) - u)) ω = x
              · simp [hlt, hx, div_eq_inv_mul]
              · simp [hlt, hx]
            have hf4_u : f₄ u = Real.exp (-u) * g_ω u * h_cont_real u *
                (σω (stepIndex (harmonicTime (n k) - u)) -
                  σω (stepIndex (harmonicTime (n k) - u) + 1)) := by
              dsimp only [f₄, g_ω]
              have hphi_u : ∀ i : ℕ, phi i (Real.toNNReal u) =
                  h_cont_real u * hatBasis Δ i u := fun i ↦ by
                change h (Real.toNNReal u) * hatBasis Δ i (Real.toNNReal u : ℝ) = _
                rw [hcoe]
              simp_rw [hphi_u]
              have hrhs : Real.exp (-u) *
                  (∑ i ∈ Finset.range (N + 1),
                    G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                      hatBasis Δ i u) *
                  h_cont_real u *
                  (σω (stepIndex (harmonicTime (n k) - u)) -
                    σω (stepIndex (harmonicTime (n k) - u) + 1)) =
                  ∑ i ∈ Finset.range (N + 1),
                    G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                      (Real.exp (-u) * (h_cont_real u * hatBasis Δ i u) *
                        (σω (stepIndex (harmonicTime (n k) - u)) -
                          σω (stepIndex (harmonicTime (n k) - u) + 1))) := by
                rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
              exact hrhs.symm
            change ρ_θ (Real.toNNReal u) * h_cont_real u -
                (Real.exp (-u) * σω (stepIndex (harmonicTime (n k) - u) + 1) * g_ω u) *
                  h_cont_real u = f₁ u + f₂ u + f₃ u + f₄ u
            rw [hρ, hf4_u]
            dsimp only [f₁, f₂, f₃]
            ring
          have hΦ_eq : (∫ q', bcf2 q' ∂(controlledTheta G hG (Xbar k) (hn k) ω :
                Measure (S × S × ℝ≥0))) -
              ∑ i ∈ Finset.range (N + 1),
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  ∫ w, liftCc1 x (expNegMulCc (phi i)) w
                    ∂(controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) =
              ((∫ u in (0 : ℝ)..(T : ℝ), f₁ u) + ∫ u in (0 : ℝ)..(T : ℝ), f₂ u) +
                (∫ u in (0 : ℝ)..(T : ℝ), f₃ u) + ∫ u in (0 : ℝ)..(T : ℝ), f₄ u := by
            rw [h_int_θ, h_int_lam_sum, ← intervalIntegral.integral_sub hi_θ hi_lam_sum,
              ← intervalIntegral.integral_add hi_f1 hi_f2,
              ← intervalIntegral.integral_add (hi_f1.add hi_f2) hi_f3,
              ← intervalIntegral.integral_add ((hi_f1.add hi_f2).add hi_f3) hi_f4,
              intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
              intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
              ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
            exact setIntegral_congr_fun measurableSet_Ioo h_eq_on
          rw [hΦ_eq]
          have hf1_bd : |∫ u in (0 : ℝ)..(T : ℝ), f₁ u| ≤
              max M_h 0 * (3 / (n k : ℝ)) * (T : ℝ) := by
            rw [← Real.norm_eq_abs]
            have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := (T : ℝ)) (f := f₁) (C := max M_h 0 * (3 / (n k : ℝ))) fun u hu ↦ by
              rw [uIoc_of_le (NNReal.coe_nonneg T)] at hu
              have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
              dsimp only [f₁]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              have h1 := abs_stepWeight_div_sub_exp_neg_le (hn k) hmem.1 (hmem.2.trans hTk)
              have h2 := hσω_bdd (stepIndex (harmonicTime (n k) - u))
              have hG_bd : |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                  (stepIndex (harmonicTime (n k) - u))) x y| ≤ 1 := by
                rw [abs_of_nonneg ((hG _).nonneg _ _)]; exact hG_le1 _ _ _
              calc |stepWeight (harmonicTime (n k) - u) / (n k : ℝ) - Real.exp (-u)| *
                    |σω (stepIndex (harmonicTime (n k) - u))| *
                    |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                      (stepIndex (harmonicTime (n k) - u))) x y| *
                    |h_cont_real u|
                  ≤ (3 / (n k : ℝ)) * 1 * 1 * max M_h 0 :=
                    mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                      hG_bd (abs_nonneg _) (by positivity)) (hM_h_nn u hmem) (abs_nonneg _)
                      (by positivity)
                _ = max M_h 0 * (3 / (n k : ℝ)) := by ring
            simpa [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)] using hb
          have hf2_bd : |∫ u in (0 : ℝ)..(T : ℝ), f₂ u| ≤
              max M_h 0 * (T : ℝ) * L_G *
                (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) := by
            rw [← Real.norm_eq_abs]
            have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := (T : ℝ)) (f := f₂)
              (C := max M_h 0 * L_G *
                (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2))) fun u hu ↦ by
              rw [uIoc_of_le (NNReal.coe_nonneg T)] at hu
              have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
              dsimp only [f₂]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              have hexp : |Real.exp (-u)| ≤ 1 := by
                rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hmem.1]
              have hsw := hσω_bdd (stepIndex (harmonicTime (n k) - u))
              have hL_step := l1Dist_empirical_controlledRevL_le (Xbar k) (n k) ω hTk hmem.1 hmem.2
              have hG_diff : |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                    (stepIndex (harmonicTime (n k) - u))) x y -
                    G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y| ≤
                  L_G * (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) :=
                (hLG.abs_sub_le _ _ x y).trans (mul_le_mul_of_nonneg_left hL_step hLG.1.le)
              calc |Real.exp (-u)| * |σω (stepIndex (harmonicTime (n k) - u))| *
                    |G (empiricalMeasure (fun i ↦ Xbar k i ω)
                        (stepIndex (harmonicTime (n k) - u))) x y -
                      G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y| *
                    |h_cont_real u|
                  ≤ 1 * 1 * (L_G * (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2))) *
                      max M_h 0 :=
                    mul_le_mul (mul_le_mul (mul_le_mul hexp hsw (abs_nonneg _) zero_le_one)
                      hG_diff (abs_nonneg _) (by positivity)) (hM_h_nn u hmem) (abs_nonneg _)
                      (mul_nonneg (by positivity) (mul_nonneg hLG.1.le (by positivity)))
                _ = max M_h 0 * L_G *
                    (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) := by ring
            calc ‖∫ u in (0 : ℝ)..(T : ℝ), f₂ u‖
                ≤ max M_h 0 * L_G *
                    (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) *
                    |(T : ℝ) - 0| := hb
              _ = max M_h 0 * (T : ℝ) * L_G *
                    (2 / ((stepIndex (harmonicTime (n k) - (T : ℝ)) : ℝ) + 2)) := by
                  rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)]; ring
          have hf3_bd : |∫ u in (0 : ℝ)..(T : ℝ), f₃ u| ≤
              2 * max M_h 0 * L_G * (T : ℝ) * Δ := by
            rw [← Real.norm_eq_abs]
            have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := (T : ℝ)) (f := f₃) (C := 2 * max M_h 0 * L_G * Δ) fun u hu ↦ by
              rw [uIoc_of_le (NNReal.coe_nonneg T)] at hu
              have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
              dsimp only [f₃]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              have hexp : |Real.exp (-u)| ≤ 1 := by
                rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hmem.1]
              have hsw := hσω_bdd (stepIndex (harmonicTime (n k) - u))
              have hg_lip : ∀ s t : ℝ,
                  |G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s)) x y -
                    G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal t)) x y| ≤
                  (2 * L_G) * |s - t| := fun s t ↦ by
                refine (hLG.abs_sub_le _ _ x y).trans ?_
                have hL0 := l1Dist_controlledRevL_le (Xbar k) (n k) ω (Real.toNNReal t)
                  (Real.toNNReal s)
                have hL : l1Dist (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s))
                    (controlledRevL (Xbar k) (n k) ω (Real.toNNReal t)) ≤ 2 * |s - t| :=
                  hL0.trans (by
                    rw [show ((Real.toNNReal s : ℝ) - (Real.toNNReal t : ℝ)) =
                      (Real.toNNReal s : ℝ) - (Real.toNNReal t : ℝ) from rfl]
                    exact mul_le_mul_of_nonneg_left (abs_sub_le_of_toNNReal s t) zero_le_two)
                calc L_G * l1Dist (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s))
                      (controlledRevL (Xbar k) (n k) ω (Real.toNNReal t))
                    ≤ L_G * (2 * |s - t|) := mul_le_mul_of_nonneg_left hL hLG.1.le
                  _ = (2 * L_G) * |s - t| := by ring
              have hhat : |G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y - g_ω u| ≤
                  (2 * L_G) * Δ :=
                abs_sub_sum_mul_hatBasis_le hΔ (mul_nonneg zero_le_two hLG.1.le) N hg_lip
                  hmem.1 (hmem.2.trans hTN)
              calc |Real.exp (-u)| * |σω (stepIndex (harmonicTime (n k) - u))| *
                    |G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x y - g_ω u| *
                    |h_cont_real u|
                  ≤ 1 * 1 * ((2 * L_G) * Δ) * max M_h 0 :=
                    mul_le_mul (mul_le_mul (mul_le_mul hexp hsw (abs_nonneg _) zero_le_one)
                      hhat (abs_nonneg _) (by positivity)) (hM_h_nn u hmem) (abs_nonneg _)
                      (mul_nonneg (by positivity)
                        (mul_nonneg (mul_nonneg zero_le_two hLG.1.le) hΔ.le))
                _ = 2 * max M_h 0 * L_G * Δ := by ring
            calc ‖∫ u in (0 : ℝ)..(T : ℝ), f₃ u‖
                ≤ 2 * max M_h 0 * L_G * Δ * |(T : ℝ) - 0| := hb
              _ = 2 * max M_h 0 * L_G * (T : ℝ) * Δ := by
                  rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)]; ring
          have hf4_bd : |∫ u in (0 : ℝ)..(T : ℝ), f₄ u| ≤
              ∑ i ∈ Finset.range (N + 1), sSup (termExp i k '' Set.univ) := by
            have hi_4i : ∀ i ∈ Finset.range (N + 1), IntervalIntegrable (fun u ↦
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  (Real.exp (-u) * (phi i (Real.toNNReal u)) *
                    (σω (stepIndex (harmonicTime (n k) - u)) -
                      σω (stepIndex (harmonicTime (n k) - u) + 1)))) volume 0 (T : ℝ) :=
              fun i _ ↦ by
                have hcont_i : Continuous (fun u : ℝ ↦
                    Real.exp (-u) * (phi i (Real.toNNReal u))) :=
                  (Real.continuous_exp.comp continuous_neg).mul
                    ((map_continuous (phi i)).comp continuous_real_toNNReal)
                have hm_σdiff : Measurable (fun u : ℝ ↦
                    σω (stepIndex (harmonicTime (n k) - u)) -
                      σω (stepIndex (harmonicTime (n k) - u) + 1)) :=
                  ((Measurable.of_discrete (f := σω)).comp hm_rev_r).sub
                    ((Measurable.of_discrete (f := fun j ↦ σω (j + 1))).comp hm_rev_r)
                have hi_inner : IntervalIntegrable (fun u ↦
                    (Real.exp (-u) * (phi i (Real.toNNReal u))) *
                      (σω (stepIndex (harmonicTime (n k) - u)) -
                        σω (stepIndex (harmonicTime (n k) - u) + 1))) volume 0 (T : ℝ) := by
                  refine ((hcont_i.intervalIntegrable 0 (T : ℝ)).norm.const_mul 2).mono_fun'
                    (hcont_i.aestronglyMeasurable.mul hm_σdiff.aestronglyMeasurable)
                    (Filter.Eventually.of_forall fun u ↦ ?_)
                  change ‖(Real.exp (-u) * (phi i (Real.toNNReal u))) *
                      (σω (stepIndex (harmonicTime (n k) - u)) -
                        σω (stepIndex (harmonicTime (n k) - u) + 1))‖ ≤
                    2 * ‖Real.exp (-u) * (phi i (Real.toNNReal u))‖
                  rw [Real.norm_eq_abs, abs_mul, mul_comm 2, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
                    linarith [hσω_bdd (stepIndex (harmonicTime (n k) - u)),
                      hσω_bdd (stepIndex (harmonicTime (n k) - u) + 1)])) (abs_nonneg _)
                exact hi_inner.const_mul _
            have hrew4 : ∫ u in (0 : ℝ)..(T : ℝ), f₄ u = ∑ i ∈ Finset.range (N + 1),
                G (controlledRevL (Xbar k) (n k) ω (Real.toNNReal ((i : ℝ) * Δ))) x y *
                  ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) * (phi i (Real.toNNReal u)) *
                    (σω (stepIndex (harmonicTime (n k) - u)) -
                      σω (stepIndex (harmonicTime (n k) - u) + 1)) := by
              dsimp only [f₄]
              rw [intervalIntegral.integral_finsetSum hi_4i]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact intervalIntegral.integral_const_mul _ _
            rw [hrew4]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [abs_mul]
            have hG_bd : |G (controlledRevL (Xbar k) (n k) ω
                (Real.toNNReal ((i : ℝ) * Δ))) x y| ≤ 1 := by
              rw [abs_of_nonneg ((hG _).nonneg _ _)]; exact hG_le1 _ _ _
            have hbdd_i : BddAbove (termExp i k '' Set.univ) := by
              have hcont_i : Continuous (fun s : ℝ ↦
                  Real.exp (-s) * (phi i (Real.toNNReal s))) :=
                (Real.continuous_exp.comp continuous_neg).mul
                  ((map_continuous (phi i)).comp continuous_real_toNNReal)
              obtain ⟨M_i, hM_i⟩ :=
                (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
                  hcont_i.continuousOn
              refine ⟨(2 * max M_i 0) * (T : ℝ), ?_⟩
              rintro _ ⟨σ, _, rfl⟩
              dsimp only [termExp]
              split_ifs with hσ
              · rw [← Real.norm_eq_abs]
                have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
                  (b := (T : ℝ)) (C := 2 * max M_i 0) fun s hs ↦ by
                  rw [uIoc_of_le (NNReal.coe_nonneg T)] at hs
                  rw [Real.norm_eq_abs, abs_mul]
                  have hs1 : |Real.exp (-s) * (phi i (Real.toNNReal s))| ≤ max M_i 0 :=
                    (Real.norm_eq_abs _ ▸ hM_i s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _)
                  have hs2 : |σ (stepIndex (harmonicTime (n k) - s) + 1) -
                      σ (stepIndex (harmonicTime (n k) - s))| ≤ 2 :=
                    (abs_sub _ _).trans (by
                      linarith [hσ (stepIndex (harmonicTime (n k) - s) + 1),
                        hσ (stepIndex (harmonicTime (n k) - s))])
                  exact (mul_le_mul hs1 hs2 (abs_nonneg _) (le_max_right _ _)).trans_eq
                    (by ring)
                simpa [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)] using hb
              · positivity
            have hmem_i : |∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) * (phi i (Real.toNNReal u)) *
                  (σω (stepIndex (harmonicTime (n k) - u)) -
                    σω (stepIndex (harmonicTime (n k) - u) + 1))| ≤
                sSup (termExp i k '' Set.univ) := by
              have hneg : ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) * (phi i (Real.toNNReal u)) *
                    (σω (stepIndex (harmonicTime (n k) - u)) -
                      σω (stepIndex (harmonicTime (n k) - u) + 1)) =
                  -(∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) * (phi i (Real.toNNReal u)) *
                    (σω (stepIndex (harmonicTime (n k) - u) + 1) -
                      σω (stepIndex (harmonicTime (n k) - u)))) := by
                rw [← intervalIntegral.integral_neg]
                refine intervalIntegral.integral_congr fun u _ ↦ by ring
              rw [hneg, abs_neg]
              simpa [termExp, hσω_bdd] using le_csSup hbdd_i ⟨σω, Set.mem_univ _, rfl⟩
            exact (mul_le_mul hG_bd hmem_i (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          have htri := ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add hf1_bd hf2_bd)) hf3_bd)) hf4_bd))
          dsimp only [b_err]; linarith [htri]
        filter_upwards [hae0] with z hz
        dsimp [Φ_eff] at hz
        linarith [le_max_left (|Φ_q z| - 2 * max M_h 0 * L_G * (T : ℝ) * Δ) 0, hz]
      filter_upwards [hae_lam, hae_lip_L, h_est_q] with z hz_lam hz_lip hz_q
      have hsum_eq : ∑ i ∈ Finset.range (N + 1),
          G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y *
            ∫ w, liftCc1 x (expNegMulCc (phi i)) w ∂(tupleLambda z : Measure (S × ℝ≥0)) =
          ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
            (∑ i ∈ Finset.range (N + 1),
              G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y * hatBasis Δ i u) *
            h_cont_real u := by
        let ρ_d : ℝ≥0 → ℝ := fun s ↦ probMass (disintegrateLambda x₀ (tupleLambda z) s) x
        have hρ_d_m : Measurable ρ_d :=
          (measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z))) x
        have h_fib_lam : ∀ {C : Set ℝ≥0}, MeasurableSet C →
            (fiberMeasure1 (tupleLambda z : Measure (S × ℝ≥0)) x : Measure ℝ≥0) C =
              ∫⁻ s in C, ENNReal.ofReal (ρ_d s) ∂nnrealLebesgue := fun {C} hC ↦ by
          rw [fiberMeasure1_apply _ x hC]; exact hz_lam x hC
        have hi_z : ∀ i ∈ Finset.range (N + 1), IntervalIntegrable (fun u ↦
            G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y *
              (ρ_d (Real.toNNReal u) *
                (Real.exp (-u) * (h_cont_real u * hatBasis Δ i u)))) volume 0 (T : ℝ) :=
          fun i _ ↦ by
            have hcont_i : Continuous (fun u : ℝ ↦
                Real.exp (-u) * (h_cont_real u * hatBasis Δ i u)) :=
              (Real.continuous_exp.comp continuous_neg).mul
                (hh_cont.mul (continuous_hatBasis Δ i))
            exact (intervalIntegrable_nnrealDensity_mul hρ_d_m (fun s ↦ probMass_nonneg _ x)
              (fun s ↦ probMass_le_one _ x) hcont_i 0 (T : ℝ)).const_mul _
        have hterm_z : ∀ i : ℕ,
            (∫ w, liftCc1 x (expNegMulCc (phi i)) w ∂(tupleLambda z : Measure (S × ℝ≥0))) =
            ∫ u in (0 : ℝ)..(T : ℝ), ρ_d (Real.toNNReal u) *
              (Real.exp (-u) * (h_cont_real u * hatBasis Δ i u)) := fun i ↦ by
          rw [← integral_fiberMeasure1]
          have hcc := integral_cc_of_nnrealDensity hρ_d_m (fun s ↦ probMass_nonneg _ x) h_fib_lam
            (expNegMulCc (phi i)) (fun s hs ↦ by
              change Real.exp (-(s : ℝ)) * (h s * hatBasis Δ i (s : ℝ)) = 0
              rw [apply_eq_zero_of_ge_ccSupportBound h hs.le, zero_mul, mul_zero])
          rw [hcc, intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
            intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
          change ρ_d (Real.toNNReal u) * (Real.exp (-(Real.toNNReal u : ℝ)) *
              (h (Real.toNNReal u) * hatBasis Δ i (Real.toNNReal u : ℝ))) = _
          rw [hcoe]
        simp_rw [hterm_z, ← intervalIntegral.integral_const_mul]
        rw [← intervalIntegral.integral_finsetSum hi_z]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hlhs : ∑ i ∈ Finset.range (N + 1),
            G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y *
              (ρ_d (Real.toNNReal u) * (Real.exp (-u) * (h_cont_real u * hatBasis Δ i u))) =
            Real.exp (-u) * ρ_d (Real.toNNReal u) *
              (∑ i ∈ Finset.range (N + 1),
                G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y * hatBasis Δ i u) *
              h_cont_real u := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        exact hlhs
      have happrox : |(∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
            (∑ i ∈ Finset.range (N + 1),
              G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y * hatBasis Δ i u) *
            h_cont_real u) -
          ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
            G (tupleL z (Real.toNNReal u)) x y * h_cont_real u| ≤
          2 * max M_h 0 * L_G * (T : ℝ) * Δ := by
        let ρ_d : ℝ≥0 → ℝ := fun s ↦ probMass (disintegrateLambda x₀ (tupleLambda z) s) x
        have hρ_d_m : Measurable ρ_d :=
          (measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z))) x
        let g_z : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range (N + 1),
          G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y * hatBasis Δ i u
        have hg_z_cont : Continuous g_z := continuous_finsetSum (Finset.range (N + 1)) fun i _ ↦
          continuous_const.mul (continuous_hatBasis Δ i)
        have hLz_cont : Continuous (fun u : ℝ ↦ G (tupleL z (Real.toNNReal u)) x y) :=
          (hLG.continuous_apply x y).comp
            ((tupleL z).continuous.comp continuous_real_toNNReal)
        have hi_z1 : IntervalIntegrable (fun u ↦ Real.exp (-u) *
            ρ_d (Real.toNNReal u) * g_z u * h_cont_real u) volume 0 (T : ℝ) :=
          (intervalIntegrable_nnrealDensity_mul hρ_d_m (fun _ ↦ probMass_nonneg _ x)
            (fun _ ↦ probMass_le_one _ x)
            (((Real.continuous_exp.comp continuous_neg).mul hg_z_cont).mul hh_cont) 0
            (T : ℝ)).congr_ae (Filter.Eventually.of_forall fun u ↦ by
              simp only [Pi.mul_apply, Function.comp_apply]; ring)
        have hi_z2 : IntervalIntegrable (fun u ↦ Real.exp (-u) *
            ρ_d (Real.toNNReal u) * G (tupleL z (Real.toNNReal u)) x y *
              h_cont_real u) volume 0 (T : ℝ) :=
          (intervalIntegrable_nnrealDensity_mul hρ_d_m (fun _ ↦ probMass_nonneg _ x)
            (fun _ ↦ probMass_le_one _ x)
            (((Real.continuous_exp.comp continuous_neg).mul hLz_cont).mul hh_cont) 0
            (T : ℝ)).congr_ae (Filter.Eventually.of_forall fun u ↦ by
              simp only [Pi.mul_apply, Function.comp_apply]; ring)
        have heq_sub : (∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
              ρ_d (Real.toNNReal u) * g_z u * h_cont_real u) -
            ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
              ρ_d (Real.toNNReal u) * G (tupleL z (Real.toNNReal u)) x y * h_cont_real u =
            ∫ u in (0 : ℝ)..(T : ℝ), ρ_d (Real.toNNReal u) *
              (Real.exp (-u) * (g_z u - G (tupleL z (Real.toNNReal u)) x y) *
                h_cont_real u) := by
          rw [← intervalIntegral.integral_sub hi_z1 hi_z2]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_; ring
        rw [heq_sub, ← Real.norm_eq_abs]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := (T : ℝ)) (f := fun u ↦ ρ_d (Real.toNNReal u) *
            (Real.exp (-u) * (g_z u - G (tupleL z (Real.toNNReal u)) x y) * h_cont_real u))
          (C := 2 * max M_h 0 * L_G * Δ) fun u hu ↦ by
          rw [uIoc_of_le (NNReal.coe_nonneg T)] at hu
          have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hρ_bd : |ρ_d (Real.toNNReal u)| ≤ 1 := by
            rw [abs_of_nonneg (probMass_nonneg _ x)]; exact probMass_le_one _ x
          have hexp : |Real.exp (-u)| ≤ 1 := by
            rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hmem.1]
          have hg_lip : ∀ s t : ℝ,
              |G (tupleL z (Real.toNNReal s)) x y - G (tupleL z (Real.toNNReal t)) x y| ≤
              (2 * L_G) * |s - t| := fun s t ↦ by
            refine (hLG.abs_sub_le _ _ x y).trans ?_
            have hL0 := hz_lip (Real.toNNReal t) (Real.toNNReal s)
            have hL : l1Dist (tupleL z (Real.toNNReal s)) (tupleL z (Real.toNNReal t)) ≤
                2 * |s - t| :=
              hL0.trans (by
                rw [show ((Real.toNNReal s : ℝ) - (Real.toNNReal t : ℝ)) =
                  (Real.toNNReal s : ℝ) - (Real.toNNReal t : ℝ) from rfl]
                exact mul_le_mul_of_nonneg_left (abs_sub_le_of_toNNReal s t) zero_le_two)
            calc L_G * l1Dist (tupleL z (Real.toNNReal s)) (tupleL z (Real.toNNReal t))
                ≤ L_G * (2 * |s - t|) := mul_le_mul_of_nonneg_left hL hLG.1.le
              _ = (2 * L_G) * |s - t| := by ring
          have hhat : |g_z u - G (tupleL z (Real.toNNReal u)) x y| ≤ (2 * L_G) * Δ := by
            rw [abs_sub_comm]
            exact abs_sub_sum_mul_hatBasis_le hΔ (mul_nonneg zero_le_two hLG.1.le) N hg_lip
              hmem.1 (hmem.2.trans hTN)
          have hinner_bd : |Real.exp (-u)| * |g_z u - G (tupleL z (Real.toNNReal u)) x y| *
                |h_cont_real u| ≤ 1 * ((2 * L_G) * Δ) * max M_h 0 :=
            mul_le_mul (mul_le_mul hexp hhat (abs_nonneg _) zero_le_one)
              (hM_h_nn u hmem) (abs_nonneg _)
              (mul_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two hLG.1.le) hΔ.le))
          calc |ρ_d (Real.toNNReal u)| * (|Real.exp (-u)| *
                |g_z u - G (tupleL z (Real.toNNReal u)) x y| * |h_cont_real u|)
              ≤ 1 * (1 * ((2 * L_G) * Δ) * max M_h 0) :=
                mul_le_mul hρ_bd hinner_bd (by positivity) zero_le_one
            _ = 2 * max M_h 0 * L_G * Δ := by ring
        calc ‖∫ u in (0 : ℝ)..(T : ℝ), ρ_d (Real.toNNReal u) *
                (Real.exp (-u) * (g_z u - G (tupleL z (Real.toNNReal u)) x y) *
                  h_cont_real u)‖
            ≤ 2 * max M_h 0 * L_G * Δ * |(T : ℝ) - 0| := hb
          _ = 2 * max M_h 0 * L_G * (T : ℝ) * Δ := by
              rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)]; ring
      rw [integral_fiberMeasure2]
      have hcomb : (∫ q', bcf2 q' ∂(tupleTheta z : Measure _)) -
          ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
            G (tupleL z (Real.toNNReal u)) x y * h_cont_real u =
          Φ_q z + (∑ i ∈ Finset.range (N + 1),
            G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y *
              ∫ w, liftCc1 x (expNegMulCc (phi i)) w ∂(tupleLambda z : Measure (S × ℝ≥0)) -
            ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
              G (tupleL z (Real.toNNReal u)) x y * h_cont_real u) := by
        dsimp only [Φ_q]; ring
      rw [hcomb]
      refine (abs_add_le _ _).trans ?_
      rw [hsum_eq]
      calc |Φ_q z| + |(∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
              (∑ i ∈ Finset.range (N + 1),
                G (tupleL z (Real.toNNReal ((i : ℝ) * Δ))) x y * hatBasis Δ i u) *
              h_cont_real u) -
            ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
              G (tupleL z (Real.toNNReal u)) x y * h_cont_real u|
          ≤ 2 * max M_h 0 * L_G * (T : ℝ) * Δ + 2 * max M_h 0 * L_G * (T : ℝ) * Δ :=
            add_le_add hz_q happrox
        _ = 4 * max M_h 0 * L_G * (T : ℝ) * (1 / (q : ℝ)) := by dsimp [Δ]; ring
    have hall_q : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)), ∀ q : ℕ, 0 < q →
        |(∫ s, h s ∂(fiberMeasure2 (tupleTheta z : Measure _) x y : Measure ℝ≥0)) -
          ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
            G (tupleL z (Real.toNNReal u)) x y * h_cont_real u| ≤
          4 * max M_h 0 * L_G * (T : ℝ) * (1 / (q : ℝ)) := by
      have : ∀ q : ℕ, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)), 0 < q →
          |(∫ s, h s ∂(fiberMeasure2 (tupleTheta z : Measure _) x y : Measure ℝ≥0)) -
            ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
              G (tupleL z (Real.toNNReal u)) x y * h_cont_real u| ≤
            4 * max M_h 0 * L_G * (T : ℝ) * (1 / (q : ℝ)) := fun q ↦ by
        by_cases hq : 0 < q
        · exact (heach_q q hq).mono fun z hz _ ↦ hz
        · exact Filter.Eventually.of_forall fun z h ↦ absurd h hq
      exact ae_all_iff.mpr this
    filter_upwards [hall_q] with z hz
    have htend : Tendsto (fun q : ℕ ↦ 4 * max M_h 0 * L_G * (T : ℝ) * (1 / (q : ℝ)))
        atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := 4 * max M_h 0 * L_G * (T : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hle0 : |(∫ s, h s ∂(fiberMeasure2 (tupleTheta z : Measure _) x y : Measure ℝ≥0)) -
        ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-u) *
          probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
          G (tupleL z (Real.toNNReal u)) x y * h_cont_real u| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (htend.comp (tendsto_add_atTop_nat 1))
        fun q ↦ hz (q + 1) (Nat.succ_pos q)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  have hall : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x y : S) (p : ℕ × ℕ),
        ∫ s, G_test p.1 p.2 s ∂(fiberMeasure2 (tupleTheta z : Measure _) x y : Measure ℝ≥0) =
          ∫ u in (0 : ℝ)..(ccSupportBound (G_test p.1 p.2) : ℝ),
            Real.exp (-u) * probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal u)) x *
              G (tupleL z (Real.toNNReal u)) x y *
                (G_test p.1 p.2) (Real.toNNReal u) := by
    rw [ae_all_iff]; intro x
    rw [ae_all_iff]; intro y
    rw [ae_all_iff]; intro p
    exact h_abs_int x y p
  filter_upwards [hall] with z hz x y B hB
  have hG_le1 : ∀ (m : ProbabilityMeasure S) (a b : S), G m a b ≤ 1 := fun m a b ↦
    (Finset.single_le_sum (f := fun w ↦ G m a w) (fun w _ ↦ (hG m).nonneg a w)
      (Finset.mem_univ b)).trans_eq ((hG m).row_sum a)
  let ρ : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(s : ℝ)) *
    probMass (disintegrateLambda x₀ (tupleLambda z) s) x * G (tupleL z s) x y
  have hρ_m : Measurable ρ :=
    (((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.mul
      ((measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z)))
        x)).mul
      (((hLG.continuous_apply x y).measurable).comp (tupleL z).continuous.measurable))
  have hρ_le : ∀ s, ρ s ≤ 1 := fun s ↦ by
    dsimp only [ρ]
    have h1 : Real.exp (-(s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
    have h2 : Real.exp (-(s : ℝ)) *
        probMass (disintegrateLambda x₀ (tupleLambda z) s) x ≤ 1 :=
      (mul_le_of_le_one_right (Real.exp_pos _).le (probMass_le_one _ x)).trans h1
    exact (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ x))
      (hG_le1 _ x y)).trans h2
  let ν_rhs : LocallyFiniteMeasure ℝ≥0 := nnrealWithDensityLFM ρ hρ_le
  have hν_eq : (fiberMeasure2 (tupleTheta z : Measure (S × S × ℝ≥0)) x y : Measure ℝ≥0) =
      (ν_rhs : Measure ℝ≥0) := by
    refine locallyFiniteMeasure_eq_of_forall_cc hEmb fun i j ↦ ?_
    rw [hz x y (i, j)]
    let h := G_test i j
    rw [integral_cc_of_nnrealDensity hρ_m
      (fun s ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ x))
        ((hG _).nonneg x y))
      (fun {C} hC ↦ by change (nnrealLebesgue.withDensity _) C = _; exact withDensity_apply _ hC)
      h (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le),
      intervalIntegral.integral_of_le (NNReal.coe_nonneg (ccSupportBound h)),
      intervalIntegral.integral_of_le (NNReal.coe_nonneg (ccSupportBound h)),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
    dsimp only [ρ]; rw [hcoe]
  rw [← fiberMeasure2_apply _ x y hB, hν_eq]
  change (nnrealLebesgue.withDensity _) B = _
  exact withDensity_apply _ hB

end ThetaFiberCharacterization

end Papers.arxiv_2304_01384
