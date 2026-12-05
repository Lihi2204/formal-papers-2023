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

public import Papers.arxiv_2304_01384.LaplaceUpperBoundMartingale
public import Papers.arxiv_2304_01384.LaplaceUpperBoundTheta

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Probability.Density

/-!
# Weak-Limit Characterization for Controlled Self-Interacting Markov Chains

This module proves parts `(c)`–`(f)` of Lemma 4.4 and assembles the full
almost-sure weak-limit characterization `ae_weakLimitCharacterization` (and its
$\mathcal{V}^d$-indexed counterpart `ae_weakLimitCharacterization_unitCoord`) from Section 4.1
(`main.tex`, lines 772–992) of Amarjit Budhiraja, Adam Waterbury,
and Pavlos Zoubouloglou, *Large deviations for empirical measures of self-interacting Markov chains*
(`arXiv:2304.01384`). Theorem 4.1 is formalized in
`Papers.arxiv_2304_01384.LaplaceUpperBoundTheorem`. All results hold under standard Lean axioms.

## Main declarations and source correspondence

- Lemma 4.4 parts `(c)`–`(f)` (`\label{lemchar}`, lines 830–981):
  `ae_beta_gamma_theta_identities`.
- Complete Lemma 4.4 (`\label{lemchar}` parts `(a)`–`(g)`, lines 772–992):
  `ae_weakLimitCharacterization`, `ae_weakLimitCharacterization_unitCoord`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

section WeakLimitCharacterizationProof

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- **Lemma 4.4 parts `(c)`–`(f)`**: almost-sure marginal identities, $\gamma^*$ and $\theta^*$
integral representations, and off-$A_+$ vanishing for $\beta^*$. -/
theorem ae_beta_gamma_theta_identities {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {L_G : ℝ} (hLG : HasKernelLipschitz G L_G) (A : Matrix S S ℝ) (x₀ : S)
    (hchain : ∀ k, IsAdaptedControlledChain x₀ (P' k) (Xbar k) (mubar k))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    (hadm : ∀ k, IsSupportAdmissibleControl A (P' k) (Xbar k) (mubar k) (n k))
    {Qstar : ProbabilityMeasure (ControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar))
    (hae_lam : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleLambda z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
          ∫⁻ s in B, ENNReal.ofReal (probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
            ∂nnrealLebesgue) :
    ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      (marginal13Prob (tupleBeta z) = tupleGamma z ∧
        marginal23Prob (tupleBeta z) = tupleGamma z ∧
        marginal13Prob (tupleTheta z) = tupleGamma z) ∧
      (∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleGamma z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
          ∫⁻ s in B, ENNReal.ofReal
            (Real.exp (-(s : ℝ)) * probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
            ∂nnrealLebesgue) ∧
      (∀ p ∉ posSupport A, ∀ {B : Set ℝ≥0}, MeasurableSet B →
        (tupleBeta z : Measure (S × S × ℝ≥0)) ({p.1} ×ˢ ({p.2} ×ˢ B)) = 0) ∧
      (∀ (x y : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleTheta z : Measure (S × S × ℝ≥0)) ({x} ×ˢ ({y} ×ˢ B)) =
          ∫⁻ s in B, ENNReal.ofReal (Real.exp (-(s : ℝ)) *
            probMass (disintegrateLambda x₀ (tupleLambda z) s) x * G (tupleL z s) x y)
            ∂nnrealLebesgue) := by
  classical
  obtain ⟨G_test, hEmb⟩ := LocallyFiniteMeasure.exists_isEmbedding_pi_nat_prod (X := ℝ≥0)
  have h13_theta : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      marginal13Prob (tupleTheta z) = marginal13Prob (tupleBeta z) := by
    let F_closed : Set (ControlledTupleSpace S) :=
      {z | marginal13Prob (tupleTheta z) = marginal13Prob (tupleBeta z)}
    have hcont13 : Continuous (fun ξ : ProbabilityMeasure (S × S × ℝ≥0) ↦ marginal13Prob ξ) :=
      ProbabilityMeasure.continuous_map (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hclosed : IsClosed F_closed :=
      isClosed_eq (hcont13.comp continuous_tupleTheta) (hcont13.comp continuous_tupleBeta)
    refine ae_mem_of_isClosed_of_forall_ae
      (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
      (fun _ ↦ rfl) hQ hclosed fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    change marginal13Prob (controlledTheta G hG (Xbar k) (hn k) ω) =
      marginal13Prob (controlledBeta (Xbar k) (mubar k) (hn k) ω)
    exact ProbabilityMeasure.toMeasure_injective
      (map_fst_snd_snd_controlledBeta_eq_controlledTheta G hG (Xbar k) (mubar k) (hn k) ω).symm
  have h_beta13_gamma : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      marginal13Prob (tupleBeta z) = tupleGamma z := by
    have heach : ∀ (x : S) (p : ℕ × ℕ), ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        (∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (marginal13Prob (tupleBeta z) : Measure _) x :
          Measure ℝ≥0)) -
          ∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (tupleGamma z : Measure _) x : Measure ℝ≥0) =
          0 := fun x p ↦ by
      let h : C_c(ℝ≥0, ℝ) := G_test p.1 p.2
      let bcf : (S × ℝ≥0) →ᵇ ℝ := liftBcf1 x h
      let bcf13 : (S × S × ℝ≥0) →ᵇ ℝ :=
        bcf.compContinuous ⟨fun q ↦ (q.1, q.2.2),
          continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩
      let Φ : ControlledTupleSpace S → ℝ := fun z ↦
        (∫ q, bcf13 q ∂(tupleBeta z : Measure _)) - ∫ w, bcf w ∂(tupleGamma z : Measure _)
      have hΦ_cont : Continuous Φ :=
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf13).comp
          continuous_tupleBeta).sub
          ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf).comp
            continuous_tupleGamma)
      have hrew : ∀ z : ControlledTupleSpace S,
          (∫ s, h s ∂(fiberMeasure1 (marginal13Prob (tupleBeta z) : Measure (S × ℝ≥0)) x :
            Measure ℝ≥0)) -
            ∫ s, h s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x : Measure ℝ≥0) =
            Φ z := fun z ↦ by
        rw [integral_fiberMeasure1_prob, integral_fiberMeasure1_prob]
        have hmap : ∫ w, bcf w ∂((tupleBeta z : Measure (S × S × ℝ≥0)).map
            (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2))) = ∫ q, bcf13 q ∂(tupleBeta z : Measure _) :=
          integral_map (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable
            bcf.continuous.aestronglyMeasurable
        change (∫ w, bcf w ∂((tupleBeta z : Measure (S × S × ℝ≥0)).map
            (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)))) -
          ∫ w, bcf w ∂(tupleGamma z : Measure (S × ℝ≥0)) = _
        rw [hmap]
      change ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
          (∫ s, h s ∂(fiberMeasure1 (marginal13Prob (tupleBeta z) : Measure (S × ℝ≥0)) x :
            Measure ℝ≥0)) -
            ∫ s, h s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x : Measure ℝ≥0) = 0
      simp_rw [hrew]
      let T := ccSupportBound h
      let h_cont_real : ℝ → ℝ := fun s ↦ h (Real.toNNReal s)
      have hh_cont : Continuous h_cont_real := (map_continuous h).comp continuous_real_toNNReal
      let h_exp_real : ℝ → ℝ := fun s ↦ h_cont_real s * Real.exp (-s)
      have hh_exp_cont : Continuous h_exp_real :=
        hh_cont.mul (Real.continuous_exp.comp continuous_neg)
      obtain ⟨M_h, hM_h⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
          hh_cont.continuousOn
      have hM_h_nn : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), |h_cont_real u| ≤ max M_h 0 := fun u hu ↦
        (Real.norm_eq_abs _ ▸ hM_h u hu).trans (le_max_left _ _)
      let termExp : ℕ → (ℕ → ℝ) → ℝ := fun k σ ↦
        if ∀ j, |σ j| ≤ 1 then
          |∫ s in (0 : ℝ)..(T : ℝ), h_exp_real s *
            (σ (stepIndex (harmonicTime (n k) - s) + 1) -
              σ (stepIndex (harmonicTime (n k) - s)))|
        else 0
      let b_err : ℕ → ℝ := fun k ↦
        2 * max M_h 0 * (3 / (n k : ℝ)) * (T : ℝ) + sSup (termExp k '' Set.univ)
      have hb_err_tendsto : Tendsto b_err atTop (𝓝 0) := by
        have ht1 : Tendsto (fun k ↦ 2 * max M_h 0 * (3 / (n k : ℝ)) * (T : ℝ)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_top)
          simpa [div_eq_mul_inv] using
            ((tendsto_const_nhds.mul ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv)).mul
              (tendsto_const_nhds (x := (T : ℝ))))
        have ht2 : Tendsto (fun k ↦ sSup (termExp k '' Set.univ)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := uniform_tendsto_integral_mul_sub_stepIndex_succ
            hh_exp_cont (NNReal.coe_nonneg T) (half_pos hε)
          obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop N₁)
          refine ⟨K₁, fun k hk ↦ ?_⟩
          have hnn : 0 ≤ sSup (termExp k '' Set.univ) := by
            refine Real.sSup_nonneg ?_
            rintro _ ⟨σ, _, rfl⟩
            dsimp only [termExp]
            split_ifs
            · exact abs_nonneg _
            · exact le_rfl
          have hle_half : sSup (termExp k '' Set.univ) ≤ ε / 2 := by
            refine Real.sSup_le ?_ (half_pos hε).le
            rintro _ ⟨σ, _, rfl⟩
            dsimp only [termExp]
            split_ifs with hσ
            · exact (hN₁ (n k) (hK₁ k hk) σ hσ).le
            · exact (half_pos hε).le
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
          exact hle_half.trans_lt (half_lt_self hε)
        simpa [b_err] using ht1.add ht2
      refine ae_eq_zero_of_tendsto_ae_bound
        (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
        (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
        (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
        (fun _ ↦ rfl) hQ hΦ_cont hb_err_tendsto ?_
      filter_upwards [(tendsto_harmonicTime_atTop.comp hn_top).eventually_ge_atTop (T : ℝ)]
        with k hTk
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [Φ, tupleBeta_controlledTuple, tupleGamma_controlledTuple]
      let ρ_β13 : ℝ≥0 → ℝ := fun s ↦
        if (s : ℝ) < harmonicTime (n k) ∧ Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ))) ω = x
        then harmonicDiscountDensity (n k) s else 0
      let ρ_γ : ℝ≥0 → ℝ := fun s ↦
        if (s : ℝ) < harmonicTime (n k) ∧
            Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ)) + 1) ω = x
        then harmonicDiscountDensity (n k) s else 0
      have hm_idx : Measurable (fun s : ℝ≥0 ↦ stepIndex (harmonicTime (n k) - (s : ℝ))) :=
        measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)
      have hρ_β13_meas : Measurable ρ_β13 :=
        Measurable.ite
          ((measurableSet_lt measurable_coe_nnreal_real measurable_const).inter
            (((Measurable.of_discrete (f := fun j ↦ Xbar k j ω)).comp hm_idx)
              (measurableSet_singleton x)))
          (measurable_harmonicDiscountDensity (n k)) measurable_const
      have hρ_γ_meas : Measurable ρ_γ :=
        Measurable.ite
          ((measurableSet_lt measurable_coe_nnreal_real measurable_const).inter
            (((Measurable.of_discrete (f := fun j ↦ Xbar k (j + 1) ω)).comp hm_idx)
              (measurableSet_singleton x)))
          (measurable_harmonicDiscountDensity (n k)) measurable_const
      have hρ_β13_nn : ∀ s, 0 ≤ ρ_β13 s := fun s ↦ by
        dsimp [ρ_β13]; split_ifs
        · exact harmonicDiscountDensity_nonneg _ _
        · exact le_rfl
      have hρ_γ_nn : ∀ s, 0 ≤ ρ_γ s := fun s ↦ by
        dsimp [ρ_γ]; split_ifs
        · exact harmonicDiscountDensity_nonneg _ _
        · exact le_rfl
      have h_β13_spec : ∀ {B : Set ℝ≥0}, MeasurableSet B →
          (fiberMeasure1 (marginal13Prob (controlledBeta (Xbar k) (mubar k) (hn k) ω) :
            Measure (S × ℝ≥0)) x : Measure ℝ≥0) B =
            ∫⁻ s in B, ENNReal.ofReal (ρ_β13 s) ∂nnrealLebesgue := fun {B} hB ↦ by
        rw [fiberMeasure1_apply _ x hB]
        change ((controlledBeta (Xbar k) (mubar k) (hn k) ω : Measure (S × S × ℝ≥0)).map
            (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2))) ({x} ×ˢ B) = _
        have hm13 : Measurable (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        rw [Measure.map_apply hm13 ((measurableSet_singleton x).prod hB)]
        have hpre : (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)) ⁻¹' ({x} ×ˢ B) =
            ⋃ y ∈ (Finset.univ : Finset S), ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ B) := by
          ext ⟨a, b, s⟩; simp
        rw [hpre, measure_biUnion_finset (fun y _ z _ hyz ↦
          Set.disjoint_left.mpr fun _ h1 h2 ↦ hyz (Set.eq_of_mem_singleton h1.2.1 ▸
            Set.eq_of_mem_singleton h2.2.1))
          (fun y _ ↦ (measurableSet_singleton x).prod ((measurableSet_singleton y).prod hB))]
        simp_rw [controlledBeta_apply_singleton_prod _ _ (hn k) ω x _ hB]
        have hind_meas : ∀ y : S, Measurable (fun u : ℝ≥0 ↦
            {u_1 : ℝ≥0 | Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ))) ω = x}.indicator
              (fun u_1 ↦ ENNReal.ofReal (harmonicDiscountDensity (n k) u_1 *
                probMass (mubar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω) y)) u) :=
          fun y ↦ (((measurable_harmonicDiscountDensity (n k)).mul
            ((Measurable.of_discrete (f := fun j ↦ probMass (mubar k (j + 1) ω) y)).comp
              hm_idx)).ennreal_ofReal).indicator
            (((Measurable.of_discrete (f := fun j ↦ Xbar k j ω)).comp hm_idx)
              (measurableSet_singleton x))
        rw [← lintegral_finsetSum _ fun y _ ↦ hind_meas y]
        refine setLIntegral_congr_fun hB fun s _ ↦ ?_
        by_cases hx_eq : Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ))) ω = x
        · have hsum_one : ∑ y : S, ENNReal.ofReal (harmonicDiscountDensity (n k) s *
              probMass (mubar k (stepIndex (harmonicTime (n k) - (s : ℝ)) + 1) ω) y) =
              ENNReal.ofReal (harmonicDiscountDensity (n k) s) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
              mul_nonneg (harmonicDiscountDensity_nonneg _ _) (probMass_nonneg _ y),
              ← Finset.mul_sum, sum_probMass, mul_one]
          simp only [mem_ofPred_eq, hx_eq, indicator_of_mem, hsum_one, ρ_β13]
          by_cases hlt : (s : ℝ) < harmonicTime (n k)
          · simp [hlt]
          · simp [harmonicDiscountDensity_apply, hlt]
        · simp [hx_eq, ρ_β13]
      have h_γ_spec : ∀ {B : Set ℝ≥0}, MeasurableSet B →
          (fiberMeasure1 (controlledGamma (Xbar k) (hn k) ω : Measure (S × ℝ≥0)) x :
            Measure ℝ≥0) B =
            ∫⁻ s in B, ENNReal.ofReal (ρ_γ s) ∂nnrealLebesgue := fun {B} hB ↦ by
        rw [fiberMeasure1_apply _ x hB, controlledGamma_apply_singleton_prod _ (hn k) ω x hB]
        refine setLIntegral_congr_fun hB fun s _ ↦ ?_
        by_cases hx_eq : Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ)) + 1) ω = x
        · by_cases hlt : (s : ℝ) < harmonicTime (n k)
          · simp [ρ_γ, hx_eq, hlt]
          · simp [ρ_γ, harmonicDiscountDensity_apply, hx_eq, hlt]
        · simp [ρ_γ, hx_eq]
      have h_int13 : (∫ q, bcf13 q ∂(controlledBeta (Xbar k) (mubar k) (hn k) ω :
            Measure (S × S × ℝ≥0))) =
          ∫ u in (0 : ℝ)..(T : ℝ), ρ_β13 (Real.toNNReal u) * h_cont_real u := by
        have h1 : (∫ q, bcf13 q ∂(controlledBeta (Xbar k) (mubar k) (hn k) ω :
              Measure (S × S × ℝ≥0))) =
            ∫ w, bcf w ∂(marginal13Prob (controlledBeta (Xbar k) (mubar k) (hn k) ω) :
              Measure (S × ℝ≥0)) := by
          have hmap : ∫ w, bcf w ∂((controlledBeta (Xbar k) (mubar k) (hn k) ω :
              Measure (S × S × ℝ≥0)).map (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2))) =
              ∫ q, bcf13 q ∂(controlledBeta (Xbar k) (mubar k) (hn k) ω :
                Measure (S × S × ℝ≥0)) :=
            integral_map (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable
              bcf.continuous.aestronglyMeasurable
          exact hmap.symm
        rw [h1, ← integral_fiberMeasure1_prob]
        exact integral_cc_of_nnrealDensity hρ_β13_meas hρ_β13_nn h_β13_spec h
          (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
      have h_intγ : (∫ w, bcf w ∂(controlledGamma (Xbar k) (hn k) ω : Measure (S × ℝ≥0))) =
          ∫ u in (0 : ℝ)..(T : ℝ), ρ_γ (Real.toNNReal u) * h_cont_real u := by
        rw [← integral_fiberMeasure1_prob]
        exact integral_cc_of_nnrealDensity hρ_γ_meas hρ_γ_nn h_γ_spec h
          (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
      rw [h_int13, h_intγ]
      let σω : ℕ → ℝ := fun j ↦ ({x} : Set S).indicator (1 : S → ℝ) (Xbar k j ω)
      have hσω_bdd : ∀ j, |σω j| ≤ 1 := fun j ↦ by
        dsimp [σω]; by_cases hj : Xbar k j ω = x <;> simp [hj]
      let fnDiff : ℝ → ℝ := fun u ↦ h_cont_real u *
        (stepWeight (harmonicTime (n k) - u) / (n k : ℝ) - Real.exp (-u)) *
        (σω (stepIndex (harmonicTime (n k) - u)) - σω (stepIndex (harmonicTime (n k) - u) + 1))
      let fnExp : ℝ → ℝ := fun u ↦ h_exp_real u *
        (σω (stepIndex (harmonicTime (n k) - u) + 1) - σω (stepIndex (harmonicTime (n k) - u)))
      have hm_idx_r : Measurable (fun u : ℝ ↦ stepIndex (harmonicTime (n k) - u)) :=
        measurable_stepIndex.comp (measurable_const.sub measurable_id)
      have hm_σ : Measurable (fun u : ℝ ↦ σω (stepIndex (harmonicTime (n k) - u) + 1) -
          σω (stepIndex (harmonicTime (n k) - u))) :=
        ((Measurable.of_discrete (f := fun j ↦ σω (j + 1))).comp hm_idx_r).sub
          ((Measurable.of_discrete (f := σω)).comp hm_idx_r)
      have hi1 : IntervalIntegrable
          (fun u ↦ ρ_β13 (Real.toNNReal u) * h_cont_real u) volume 0 (T : ℝ) := by
        refine ((hh_cont.intervalIntegrable 0 (T : ℝ)).norm.const_mul
          (max ((n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k))) 0)).mono_fun'
          ((hρ_β13_meas.comp continuous_real_toNNReal.measurable).aestronglyMeasurable.mul
            hh_cont.aestronglyMeasurable) (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_β13_nn _)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        dsimp only [ρ_β13]; rw [harmonicDiscountDensity_apply]
        by_cases hlt : (Real.toNNReal u : ℝ) < harmonicTime (n k)
        · by_cases hx : Xbar k (stepIndex (harmonicTime (n k) - (Real.toNNReal u : ℝ))) ω = x
          · simp only [hlt, hx, and_self, ↓reduceIte]
            have hle_sw : (n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k) - (Real.toNNReal u : ℝ)) ≤
                (n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k)) :=
              mul_le_mul_of_nonneg_left (stepWeight_mono (sub_le_self _ (NNReal.coe_nonneg _)))
                (by positivity)
            exact hle_sw.trans (le_max_left _ _)
          · simp only [hlt, hx, and_false, ↓reduceIte]; exact le_max_right _ _
        · simp only [hlt, false_and, ↓reduceIte]; exact le_max_right _ _
      have hi2 : IntervalIntegrable
          (fun u ↦ ρ_γ (Real.toNNReal u) * h_cont_real u) volume 0 (T : ℝ) := by
        refine ((hh_cont.intervalIntegrable 0 (T : ℝ)).norm.const_mul
          (max ((n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k))) 0)).mono_fun'
          ((hρ_γ_meas.comp continuous_real_toNNReal.measurable).aestronglyMeasurable.mul
            hh_cont.aestronglyMeasurable) (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_γ_nn _)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        dsimp only [ρ_γ]; rw [harmonicDiscountDensity_apply]
        by_cases hlt : (Real.toNNReal u : ℝ) < harmonicTime (n k)
        · by_cases hx :
              Xbar k (stepIndex (harmonicTime (n k) - (Real.toNNReal u : ℝ)) + 1) ω = x
          · simp only [hlt, hx, and_self, ↓reduceIte]
            have hle_sw : (n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k) - (Real.toNNReal u : ℝ)) ≤
                (n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k)) :=
              mul_le_mul_of_nonneg_left (stepWeight_mono (sub_le_self _ (NNReal.coe_nonneg _)))
                (by positivity)
            exact hle_sw.trans (le_max_left _ _)
          · simp only [hlt, hx, and_false, ↓reduceIte]; exact le_max_right _ _
        · simp only [hlt, false_and, ↓reduceIte]; exact le_max_right _ _
      have hi_exp : IntervalIntegrable fnExp volume 0 (T : ℝ) := by
        refine ((hh_exp_cont.intervalIntegrable 0 (T : ℝ)).norm.const_mul 2).mono_fun'
          (hh_exp_cont.measurable.mul hm_σ).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u ↦ ?_)
        change |fnExp u| ≤ 2 * ‖h_exp_real u‖
        rw [abs_mul, Real.norm_eq_abs, mul_comm 2]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (by linarith [hσω_bdd (stepIndex (harmonicTime (n k) - u) + 1),
            hσω_bdd (stepIndex (harmonicTime (n k) - u))])) (abs_nonneg _)
      have h_id_on : EqOn (fun u : ℝ ↦ ρ_β13 (Real.toNNReal u) * h_cont_real u -
          ρ_γ (Real.toNNReal u) * h_cont_real u) (fun u : ℝ ↦ fnDiff u - fnExp u)
          (Ioo 0 (T : ℝ)) := fun u hu ↦ by
        have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
        have hlt : u < harmonicTime (n k) := hu.2.trans_le hTk
        have h1 : ρ_β13 (Real.toNNReal u) = (stepWeight (harmonicTime (n k) - u) / (n k : ℝ)) *
            σω (stepIndex (harmonicTime (n k) - u)) := by
          dsimp only [ρ_β13, σω]; rw [harmonicDiscountDensity_apply, hcoe]
          by_cases hx_eq : Xbar k (stepIndex (harmonicTime (n k) - u)) ω = x
          · simp [hlt, hx_eq, div_eq_mul_inv, mul_comm]
          · simp [hlt, hx_eq]
        have h2 : ρ_γ (Real.toNNReal u) = (stepWeight (harmonicTime (n k) - u) / (n k : ℝ)) *
            σω (stepIndex (harmonicTime (n k) - u) + 1) := by
          dsimp only [ρ_γ, σω]; rw [harmonicDiscountDensity_apply, hcoe]
          by_cases hx_eq : Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω = x
          · simp [hlt, hx_eq, div_eq_mul_inv, mul_comm]
          · simp [hlt, hx_eq]
        dsimp only [fnDiff, fnExp, h_exp_real]
        rw [h1, h2]; ring
      have hi_diff : IntervalIntegrable fnDiff volume 0 (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)]
        have hi_sum := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)).mp
          ((hi1.sub hi2).add hi_exp)).congr_set_ae Ioo_ae_eq_Ioc
        refine (hi_sum.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
        linarith [h_id_on hu]
      have h_split_int : (∫ u in (0 : ℝ)..(T : ℝ), ρ_β13 (Real.toNNReal u) * h_cont_real u) -
          (∫ u in (0 : ℝ)..(T : ℝ), ρ_γ (Real.toNNReal u) * h_cont_real u) =
          (∫ u in (0 : ℝ)..(T : ℝ), fnDiff u) - ∫ u in (0 : ℝ)..(T : ℝ), fnExp u := by
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub hi_diff hi_exp,
          intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
          intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo h_id_on
      have h_diff_bd : |∫ u in (0 : ℝ)..(T : ℝ), fnDiff u| ≤
          2 * max M_h 0 * (3 / (n k : ℝ)) * (T : ℝ) := by
        rw [← Real.norm_eq_abs]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (T : ℝ))
          (f := fnDiff) (C := 2 * max M_h 0 * (3 / (n k : ℝ))) fun u hu ↦ by
          rw [uIoc_of_le (NNReal.coe_nonneg T)] at hu
          have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
          dsimp only [fnDiff]
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |h_cont_real u| ≤ max M_h 0 := hM_h_nn u hmem
          have h2 : |stepWeight (harmonicTime (n k) - u) / (n k : ℝ) - Real.exp (-u)| ≤
              3 / (n k : ℝ) :=
            abs_stepWeight_div_sub_exp_neg_le (hn k) hmem.1 (hmem.2.trans hTk)
          have h3 : |σω (stepIndex (harmonicTime (n k) - u)) -
              σω (stepIndex (harmonicTime (n k) - u) + 1)| ≤ 2 :=
            (abs_sub _ _).trans (by
              linarith [hσω_bdd (stepIndex (harmonicTime (n k) - u)),
                hσω_bdd (stepIndex (harmonicTime (n k) - u) + 1)])
          calc |h_cont_real u| *
                |stepWeight (harmonicTime (n k) - u) / (n k : ℝ) - Real.exp (-u)| *
                |σω (stepIndex (harmonicTime (n k) - u)) -
                  σω (stepIndex (harmonicTime (n k) - u) + 1)|
              ≤ max M_h 0 * (3 / (n k : ℝ)) * 2 :=
                mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)) h3
                  (abs_nonneg _) (by positivity)
            _ = 2 * max M_h 0 * (3 / (n k : ℝ)) := by ring
        simpa [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)] using hb
      have h_exp_bd : |∫ u in (0 : ℝ)..(T : ℝ), fnExp u| ≤ sSup (termExp k '' Set.univ) := by
        have hbdd : BddAbove (termExp k '' Set.univ) := by
          obtain ⟨M_e, hM_e⟩ :=
            (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
              hh_exp_cont.continuousOn
          refine ⟨(2 * max M_e 0) * (T : ℝ), ?_⟩
          rintro _ ⟨σ, _, rfl⟩
          dsimp only [termExp]
          split_ifs with hσ
          · rw [← Real.norm_eq_abs]
            have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := (T : ℝ)) (C := 2 * max M_e 0) fun s hs ↦ by
              rw [uIoc_of_le (NNReal.coe_nonneg T)] at hs
              rw [Real.norm_eq_abs, abs_mul]
              have hs1 : |h_exp_real s| ≤ max M_e 0 :=
                (Real.norm_eq_abs _ ▸ hM_e s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _)
              have hs2 : |σ (stepIndex (harmonicTime (n k) - s) + 1) -
                  σ (stepIndex (harmonicTime (n k) - s))| ≤ 2 :=
                (abs_sub _ _).trans (by
                  linarith [hσ (stepIndex (harmonicTime (n k) - s) + 1),
                    hσ (stepIndex (harmonicTime (n k) - s))])
              exact (mul_le_mul hs1 hs2 (abs_nonneg _) (le_max_right _ _)).trans_eq (by ring)
            simpa [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)] using hb
          · positivity
        have hmem := le_csSup hbdd ⟨σω, Set.mem_univ _, rfl⟩
        simpa [termExp, hσω_bdd, fnExp] using hmem
      rw [h_split_int]
      exact (abs_sub _ _).trans (add_le_add h_diff_bd h_exp_bd)
    have heach_x : ∀ x : S, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        ∀ p : ℕ × ℕ,
          (∫ s, G_test p.1 p.2 s
              ∂(fiberMeasure1 (marginal13Prob (tupleBeta z) : Measure (S × ℝ≥0)) x :
                Measure ℝ≥0)) -
            ∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x :
              Measure ℝ≥0) = 0 := fun x ↦ ae_all_iff.mpr fun p ↦ heach x p
    rw [← ae_all_iff] at heach_x
    filter_upwards [heach_x] with z hz
    refine probMeasure_state_time_ext fun x ↦ ?_
    exact locallyFiniteMeasure_eq_of_forall_cc hEmb fun i j ↦ sub_eq_zero.mp (hz x (i, j))
  have h_beta23_gamma : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      marginal23Prob (tupleBeta z) = tupleGamma z := by
    have heach : ∀ (x : S) (p : ℕ × ℕ), ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        (∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (marginal23Prob (tupleBeta z) : Measure _) x :
          Measure ℝ≥0)) -
          ∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (tupleGamma z : Measure _) x : Measure ℝ≥0) =
          0 := fun x p ↦ by
      let h : C_c(ℝ≥0, ℝ) := G_test p.1 p.2
      let bcf : (S × ℝ≥0) →ᵇ ℝ := liftBcf1 x h
      let bcf23 : (S × S × ℝ≥0) →ᵇ ℝ :=
        bcf.compContinuous ⟨fun q ↦ (q.2.1, q.2.2), continuous_snd⟩
      let Φ : ControlledTupleSpace S → ℝ := fun z ↦
        (∫ q, bcf23 q ∂(tupleBeta z : Measure _)) - ∫ w, bcf w ∂(tupleGamma z : Measure _)
      have hΦ_cont : Continuous Φ :=
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf23).comp
          continuous_tupleBeta).sub
          ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf).comp
            continuous_tupleGamma)
      have hrew : ∀ z : ControlledTupleSpace S,
          (∫ s, h s ∂(fiberMeasure1 (marginal23Prob (tupleBeta z) : Measure (S × ℝ≥0)) x :
            Measure ℝ≥0)) -
            ∫ s, h s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x : Measure ℝ≥0) =
            Φ z := fun z ↦ by
        rw [integral_fiberMeasure1_prob, integral_fiberMeasure1_prob]
        have hmap : ∫ w, bcf w ∂((tupleBeta z : Measure (S × S × ℝ≥0)).map Prod.snd) =
            ∫ q, bcf23 q ∂(tupleBeta z : Measure _) :=
          integral_map measurable_snd.aemeasurable bcf.continuous.aestronglyMeasurable
        change (∫ w, bcf w ∂((tupleBeta z : Measure (S × S × ℝ≥0)).map Prod.snd)) -
          ∫ w, bcf w ∂(tupleGamma z : Measure (S × ℝ≥0)) = _
        rw [hmap]
      change ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
          (∫ s, h s ∂(fiberMeasure1 (marginal23Prob (tupleBeta z) : Measure (S × ℝ≥0)) x :
            Measure ℝ≥0)) -
            ∫ s, h s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x : Measure ℝ≥0) = 0
      simp_rw [hrew]
      let T := ccSupportBound h
      let h_cont_real : ℝ → ℝ := fun s ↦ h (Real.toNNReal s)
      let M_h_norm : ℝ := ‖h.toBoundedContinuousFunction‖
      let b_l2 : ℕ → ℝ := fun k ↦ (M_h_norm ^ 2) / (n k : ℝ)
      have hb_l2_tendsto : Tendsto b_l2 atTop (𝓝 0) := by
        have hinv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_top)
        simpa [b_l2, div_eq_mul_inv] using (tendsto_const_nhds (x := M_h_norm ^ 2)).mul hinv
      refine ae_eq_zero_of_tendsto_l2_bound
        (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
        (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
        (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
        (fun _ ↦ rfl) hQ hΦ_cont hb_l2_tendsto ?_
      filter_upwards [(tendsto_harmonicTime_atTop.comp hn_top).eventually_ge_atTop (T : ℝ)]
        with k hTk
      obtain ⟨𝒢, h𝒢⟩ := hchain k
      let w : ℕ → ℝ := fun j ↦
        (n k : ℝ)⁻¹ * ∫ s in harmonicTime j..harmonicTime (j + 1),
          stepWeight s * h (Real.toNNReal (harmonicTime (n k) - s))
      have h_id_ω : ∀ ω : Ω' k, Φ (controlledTuple G hG (Xbar k) (mubar k) (hn k) ω) =
          -(∑ j ∈ Finset.range (n k), w j *
            (({x} : Set S).indicator (1 : S → ℝ) (Xbar k (j + 1) ω) -
              probMass (mubar k (j + 1) ω) x)) := fun ω ↦ by
        exact controlledBeta_marginal23_sub_gamma_formula (Xbar k) (mubar k) (hn k) ω x h hTk
      have h_sq_eq : (fun ω ↦ (Φ (controlledTuple G hG (Xbar k) (mubar k) (hn k) ω)) ^ 2) =
          fun ω ↦ (∑ j ∈ Finset.range (n k), w j *
            (({x} : Set S).indicator (1 : S → ℝ) (Xbar k (j + 1) ω) -
              probMass (mubar k (j + 1) ω) x)) ^ 2 := funext fun ω ↦ by
        rw [h_id_ω ω, neg_sq]
      obtain ⟨hint_sq, hl2_bd⟩ := h𝒢.integral_martingale_diff_sq_le x (n := n k) w
      rw [h_sq_eq]
      refine ⟨hint_sq, hl2_bd.trans ?_⟩
      have hw_le : ∀ j : ℕ, |w j| ≤ M_h_norm / (n k : ℝ) := fun j ↦ by
        have hstep_ae : ∀ᵐ s ∂volume, s ∈ uIoc (harmonicTime j) (harmonicTime (j + 1)) →
            stepWeight s * h (Real.toNNReal (harmonicTime (n k) - s)) =
              ((j : ℝ) + 2) * h (Real.toNNReal (harmonicTime (n k) - s)) :=
          (ae_stepIndex_eq_on_uIoc_succ j).mono fun s hs hmem ↦ by
            rw [stepWeight_def, hs hmem]
        have hint_rew : (∫ s in harmonicTime j..harmonicTime (j + 1),
            stepWeight s * h (Real.toNNReal (harmonicTime (n k) - s))) =
            ((j : ℝ) + 2) * ∫ s in harmonicTime j..harmonicTime (j + 1),
              h (Real.toNNReal (harmonicTime (n k) - s)) := by
          rw [intervalIntegral.integral_congr_ae hstep_ae, intervalIntegral.integral_const_mul]
        dsimp only [w]
        rw [hint_rew, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n k : ℝ)⁻¹),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2), ← Real.norm_eq_abs]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := harmonicTime j) (b := harmonicTime (j + 1)) (C := M_h_norm) fun s _ ↦ by
          change ‖h.toBoundedContinuousFunction (Real.toNNReal (harmonicTime (n k) - s))‖ ≤
            M_h_norm
          exact h.toBoundedContinuousFunction.norm_coe_le_norm _
        have hlen : |harmonicTime (j + 1) - harmonicTime j| = ((j : ℝ) + 2)⁻¹ := by
          rw [harmonicTime_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
        rw [hlen] at hb
        have hmul_le : ((j : ℝ) + 2) *
            ‖∫ s in harmonicTime j..harmonicTime (j + 1),
              h (Real.toNNReal (harmonicTime (n k) - s))‖ ≤ M_h_norm := by
          calc ((j : ℝ) + 2) * ‖∫ s in harmonicTime j..harmonicTime (j + 1),
                h (Real.toNNReal (harmonicTime (n k) - s))‖
              ≤ ((j : ℝ) + 2) * (M_h_norm * ((j : ℝ) + 2)⁻¹) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = M_h_norm := by
                rw [mul_comm M_h_norm _, ← mul_assoc,
                  mul_inv_cancel₀ (by positivity : ((j : ℝ) + 2) ≠ 0), one_mul]
        calc (n k : ℝ)⁻¹ * (((j : ℝ) + 2) * ‖∫ s in harmonicTime j..harmonicTime (j + 1),
              h (Real.toNNReal (harmonicTime (n k) - s))‖)
            ≤ (n k : ℝ)⁻¹ * M_h_norm := mul_le_mul_of_nonneg_left hmul_le (by positivity)
          _ = M_h_norm / (n k : ℝ) := by rw [div_eq_mul_inv, mul_comm]
      have hsq_sum : ∑ j ∈ Finset.range (n k), (w j) ^ 2 ≤ b_l2 k := by
        have hterm : ∀ j : ℕ, (w j) ^ 2 ≤ (M_h_norm / (n k : ℝ)) ^ 2 := fun j ↦ by
          rw [← sq_abs (w j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hw_le j) 2
        calc ∑ j ∈ Finset.range (n k), (w j) ^ 2
            ≤ ∑ _ ∈ Finset.range (n k), (M_h_norm / (n k : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (n k : ℝ) * (M_h_norm / (n k : ℝ)) ^ 2 := by simp
          _ = M_h_norm ^ 2 / (n k : ℝ) := by
              have hnpos : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hn k))
              field_simp
      exact hsq_sum
    have heach_x : ∀ x : S, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        ∀ p : ℕ × ℕ,
          (∫ s, G_test p.1 p.2 s
              ∂(fiberMeasure1 (marginal23Prob (tupleBeta z) : Measure (S × ℝ≥0)) x :
                Measure ℝ≥0)) -
            ∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x :
              Measure ℝ≥0) = 0 := fun x ↦ ae_all_iff.mpr fun p ↦ heach x p
    rw [← ae_all_iff] at heach_x
    filter_upwards [heach_x] with z hz
    refine probMeasure_state_time_ext fun x ↦ ?_
    exact locallyFiniteMeasure_eq_of_forall_cc hEmb fun i j ↦ sub_eq_zero.mp (hz x (i, j))
  have h_gamma_eq : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleGamma z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
          ∫⁻ s in B, ENNReal.ofReal
            (Real.exp (-(s : ℝ)) * probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
            ∂nnrealLebesgue := by
    have heach : ∀ (x : S) (p : ℕ × ℕ), ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        (∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (tupleGamma z : Measure _) x : Measure ℝ≥0)) -
          ∫ w, liftCc1 x (expNegMulCc (G_test p.1 p.2)) w
            ∂(tupleLambda z : Measure (S × ℝ≥0)) = 0 := fun x p ↦ by
      let h : C_c(ℝ≥0, ℝ) := G_test p.1 p.2
      let bcf : (S × ℝ≥0) →ᵇ ℝ := liftBcf1 x h
      let h_exp_cc : C_c(S × ℝ≥0, ℝ) := liftCc1 x (expNegMulCc h)
      let Φ : ControlledTupleSpace S → ℝ := fun z ↦
        (∫ w, bcf w ∂(tupleGamma z : Measure _)) - ∫ w, h_exp_cc w ∂(tupleLambda z : Measure _)
      have hΦ_cont : Continuous Φ :=
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf).comp
          continuous_tupleGamma).sub
          ((LocallyFiniteMeasure.continuous_integral h_exp_cc).comp continuous_tupleLambda)
      have hrew : ∀ z : ControlledTupleSpace S,
          (∫ s, h s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x : Measure ℝ≥0)) -
            ∫ w, h_exp_cc w ∂(tupleLambda z : Measure (S × ℝ≥0)) = Φ z := fun z ↦ by
        rw [integral_fiberMeasure1_prob]
      change ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
          (∫ s, h s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x : Measure ℝ≥0)) -
            ∫ w, h_exp_cc w ∂(tupleLambda z : Measure (S × ℝ≥0)) = 0
      simp_rw [hrew]
      let T := ccSupportBound h
      let h_cont_real : ℝ → ℝ := fun s ↦ h (Real.toNNReal s)
      have hh_cont : Continuous h_cont_real := (map_continuous h).comp continuous_real_toNNReal
      obtain ⟨M_h, hM_h⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
          hh_cont.continuousOn
      have hM_h_nn : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), |h_cont_real u| ≤ max M_h 0 := fun u hu ↦
        (Real.norm_eq_abs _ ▸ hM_h u hu).trans (le_max_left _ _)
      let b_err : ℕ → ℝ := fun k ↦ max M_h 0 * (3 / (n k : ℝ)) * (T : ℝ)
      have hb_err_tendsto : Tendsto b_err atTop (𝓝 0) := by
        have hinv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_top)
        simpa [b_err, div_eq_mul_inv] using
          ((tendsto_const_nhds.mul ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv)).mul
            (tendsto_const_nhds (x := (T : ℝ))))
      refine ae_eq_zero_of_tendsto_ae_bound
        (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
        (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
        (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
        (fun _ ↦ rfl) hQ hΦ_cont hb_err_tendsto ?_
      filter_upwards [(tendsto_harmonicTime_atTop.comp hn_top).eventually_ge_atTop (T : ℝ)]
        with k hTk
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [Φ, tupleGamma_controlledTuple, tupleLambda_controlledTuple]
      let ρ_γ : ℝ≥0 → ℝ := fun s ↦
        if (s : ℝ) < harmonicTime (n k) ∧
            Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ)) + 1) ω = x
        then harmonicDiscountDensity (n k) s else 0
      let ρ_lam : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(s : ℝ)) * rhoLambda (Xbar k) (n k) ω x s
      have hm_idx : Measurable (fun s : ℝ≥0 ↦ stepIndex (harmonicTime (n k) - (s : ℝ))) :=
        measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)
      have hρ_γ_meas : Measurable ρ_γ :=
        Measurable.ite
          ((measurableSet_lt measurable_coe_nnreal_real measurable_const).inter
            (((Measurable.of_discrete (f := fun j ↦ Xbar k (j + 1) ω)).comp hm_idx)
              (measurableSet_singleton x)))
          (measurable_harmonicDiscountDensity (n k)) measurable_const
      have hρ_γ_nn : ∀ s, 0 ≤ ρ_γ s := fun s ↦ by
        dsimp [ρ_γ]; split_ifs
        · exact harmonicDiscountDensity_nonneg _ _
        · exact le_rfl
      have h_γ_spec : ∀ {B : Set ℝ≥0}, MeasurableSet B →
          (fiberMeasure1 (controlledGamma (Xbar k) (hn k) ω : Measure (S × ℝ≥0)) x :
            Measure ℝ≥0) B =
            ∫⁻ s in B, ENNReal.ofReal (ρ_γ s) ∂nnrealLebesgue := fun {B} hB ↦ by
        rw [fiberMeasure1_apply _ x hB, controlledGamma_apply_singleton_prod _ (hn k) ω x hB]
        refine setLIntegral_congr_fun hB fun s _ ↦ ?_
        by_cases hx_eq : Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ)) + 1) ω = x
        · by_cases hlt : (s : ℝ) < harmonicTime (n k)
          · simp [ρ_γ, hx_eq, hlt]
          · simp [ρ_γ, harmonicDiscountDensity_apply, hx_eq, hlt]
        · simp [ρ_γ, hx_eq]
      have h_intγ : (∫ w, bcf w ∂(controlledGamma (Xbar k) (hn k) ω : Measure (S × ℝ≥0))) =
          ∫ u in (0 : ℝ)..(T : ℝ), ρ_γ (Real.toNNReal u) * h_cont_real u := by
        rw [← integral_fiberMeasure1_prob]
        exact integral_cc_of_nnrealDensity hρ_γ_meas hρ_γ_nn h_γ_spec h
          (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
      have h_intlam : (∫ w, h_exp_cc w
            ∂(controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0))) =
          ∫ u in (0 : ℝ)..(T : ℝ), ρ_lam (Real.toNNReal u) * h_cont_real u := by
        change ∫ w, liftCc1 x (expNegMulCc h) w
          ∂(controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) = _
        rw [← integral_fiberMeasure1]
        have h_cc := integral_cc_of_nnrealDensity (measurable_rhoLambda (Xbar k) (n k) ω x)
          (fun s ↦ (rhoLambda_bounds (Xbar k) (n k) ω x s).1)
          (fun hB ↦ fiberMeasure1_controlledRevLambda_eq (Xbar k) (n k) ω x hB)
          (expNegMulCc h) (fun s hs ↦ by
            have hT0 : ccSupportBound h < s := hs
            change Real.exp (-(s : ℝ)) * h s = 0
            rw [apply_eq_zero_of_ge_ccSupportBound h hT0.le, mul_zero])
        rw [h_cc]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        change rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u) *
            (Real.exp (-(Real.toNNReal u : ℝ)) * h (Real.toNNReal u)) =
          (Real.exp (-(Real.toNNReal u : ℝ)) * rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u)) *
            h (Real.toNNReal u)
        ring
      have hi1 : IntervalIntegrable
          (fun u ↦ ρ_γ (Real.toNNReal u) * h_cont_real u) volume 0 (T : ℝ) := by
        refine intervalIntegrable_nnrealDensity_mul hρ_γ_meas hρ_γ_nn
          (M := (n k : ℝ)⁻¹ * stepWeight (harmonicTime (n k))) (fun s ↦ ?_) hh_cont 0 (T : ℝ)
        dsimp only [ρ_γ]; rw [harmonicDiscountDensity_apply]
        by_cases hcond : (s : ℝ) < harmonicTime (n k) ∧
            Xbar k (stepIndex (harmonicTime (n k) - (s : ℝ)) + 1) ω = x
        · simp only [hcond, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (stepWeight_mono (sub_le_self _ (NNReal.coe_nonneg _)))
            (by positivity)
        · simp only [hcond, ↓reduceIte]
          exact mul_nonneg (by positivity) (stepWeight_pos _).le
      have hi2 : IntervalIntegrable
          (fun u ↦ ρ_lam (Real.toNNReal u) * h_cont_real u) volume 0 (T : ℝ) := by
        refine intervalIntegrable_nnrealDensity_mul
          ((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.mul
            (measurable_rhoLambda (Xbar k) (n k) ω x))
          (fun s ↦ mul_nonneg (Real.exp_pos _).le (rhoLambda_bounds _ _ _ _ s).1)
          (M := 1)
          (fun s ↦ (mul_le_of_le_one_right (Real.exp_pos _).le
            (rhoLambda_bounds _ _ _ _ s).2).trans (Real.exp_le_one_iff.mpr (by simp)))
          hh_cont 0 (T : ℝ)
      rw [h_intγ, h_intlam, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (T : ℝ))
        (f := fun u ↦ ρ_γ (Real.toNNReal u) * h_cont_real u -
          ρ_lam (Real.toNNReal u) * h_cont_real u)
        (C := max M_h 0 * (3 / (n k : ℝ))) fun u hu ↦ by
        rw [uIoc_of_le (NNReal.coe_nonneg T)] at hu
        have hmem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2⟩
        have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        have hsub : |ρ_γ (Real.toNNReal u) - ρ_lam (Real.toNNReal u)| ≤ 3 / (n k : ℝ) := by
          dsimp only [ρ_γ, ρ_lam]; rw [harmonicDiscountDensity_apply, rhoLambda_apply]
          rw [hcoe]
          by_cases hlt : u < harmonicTime (n k)
          · by_cases hx : Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω = x
            · have hmem_ind : Real.toNNReal u ∈ {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
                  Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω = x} := by
                simpa [hcoe] using ⟨hlt, hx⟩
              rw [Set.indicator_of_mem hmem_ind, Pi.one_apply, mul_one]
              simp only [hlt, hx, and_self, ↓reduceIte, ← div_eq_inv_mul]
              exact abs_stepWeight_div_sub_exp_neg_le (hn k) hmem.1 (hmem.2.trans hTk)
            · have hnmem_ind : Real.toNNReal u ∉ {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
                  Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω = x} := by
                intro hm; exact hx (by simpa [hcoe] using hm.2)
              rw [Set.indicator_of_notMem hnmem_ind, mul_zero, sub_zero]
              simp only [hlt, hx, and_false, ↓reduceIte, abs_zero]
              exact div_nonneg (by positivity) (Nat.cast_nonneg _)
          · have hnmem_ind : Real.toNNReal u ∉ {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
                Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω = x} := by
              intro hm; exact hlt (by simpa [hcoe] using hm.1)
            rw [Set.indicator_of_notMem hnmem_ind, mul_zero, sub_zero]
            simp only [hlt, false_and, ↓reduceIte, abs_zero]
            exact div_nonneg (by positivity) (Nat.cast_nonneg _)
        calc |ρ_γ (Real.toNNReal u) - ρ_lam (Real.toNNReal u)| * |h_cont_real u|
            ≤ (3 / (n k : ℝ)) * max M_h 0 :=
              mul_le_mul hsub (hM_h_nn u hmem) (abs_nonneg _) (by positivity)
          _ = max M_h 0 * (3 / (n k : ℝ)) := mul_comm _ _
      simpa [sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)] using hb
    have heach_x : ∀ x : S, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        ∀ p : ℕ × ℕ,
          (∫ s, G_test p.1 p.2 s ∂(fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x :
              Measure ℝ≥0)) -
            ∫ w, liftCc1 x (expNegMulCc (G_test p.1 p.2)) w
              ∂(tupleLambda z : Measure (S × ℝ≥0)) = 0 := fun x ↦ ae_all_iff.mpr fun p ↦ heach x p
    rw [← ae_all_iff] at heach_x
    filter_upwards [hae_lam, heach_x] with z hz_lam hz_eq x B hB
    let ν_rhs : LocallyFiniteMeasure ℝ≥0 :=
      nnrealWithDensityLFM
        (fun s ↦ Real.exp (-(s : ℝ)) * probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
        (fun s ↦ (mul_le_of_le_one_right (Real.exp_pos _).le
          (probMass_le_one _ x)).trans (Real.exp_le_one_iff.mpr (by simp)))
    have hν_eq : (fiberMeasure1 (tupleGamma z : Measure (S × ℝ≥0)) x : Measure ℝ≥0) =
        (ν_rhs : Measure ℝ≥0) := by
      refine locallyFiniteMeasure_eq_of_forall_cc hEmb fun i j ↦ ?_
      have h1 := sub_eq_zero.mp (hz_eq x (i, j))
      rw [h1, ← integral_fiberMeasure1 _ x (expNegMulCc (G_test i j))]
      let ρ_d : ℝ≥0 → ℝ := fun s ↦ probMass (disintegrateLambda x₀ (tupleLambda z) s) x
      have hρ_d_m : Measurable ρ_d :=
        (measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z))) x
      have h_fib_lam : ∀ {C : Set ℝ≥0}, MeasurableSet C →
          (fiberMeasure1 (tupleLambda z : Measure (S × ℝ≥0)) x : Measure ℝ≥0) C =
            ∫⁻ s in C, ENNReal.ofReal (ρ_d s) ∂nnrealLebesgue := fun {C} hC ↦ by
        rw [fiberMeasure1_apply _ x hC]; exact hz_lam x hC
      let h := G_test i j
      rw [integral_cc_of_nnrealDensity hρ_d_m (fun s ↦ probMass_nonneg _ x) h_fib_lam
          (expNegMulCc h) (fun s hs ↦ by
            change Real.exp (-(s : ℝ)) * h s = 0
            rw [apply_eq_zero_of_ge_ccSupportBound h hs.le, mul_zero]),
        integral_cc_of_nnrealDensity
          ((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.mul hρ_d_m)
          (fun s ↦ mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ x))
          (fun {C} hC ↦ by
            change (nnrealLebesgue.withDensity _) C = _
            exact withDensity_apply _ hC)
          h (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change ρ_d (Real.toNNReal u) * (Real.exp (-(Real.toNNReal u : ℝ)) * h (Real.toNNReal u)) =
        (Real.exp (-(Real.toNNReal u : ℝ)) * ρ_d (Real.toNNReal u)) * h (Real.toNNReal u)
      ring
    rw [← fiberMeasure1_apply _ x hB, hν_eq]
    change (nnrealLebesgue.withDensity _) B = _
    exact withDensity_apply _ hB
  have h_beta_off : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ p ∉ posSupport A, ∀ {B : Set ℝ≥0}, MeasurableSet B →
        (tupleBeta z : Measure (S × S × ℝ≥0)) ({p.1} ×ˢ ({p.2} ×ˢ B)) = 0 := by
    let F_closed : Set (ControlledTupleSpace S) :=
      {z | ∀ p ∉ posSupport A, (tupleBeta z : Measure (S × S × ℝ≥0)) ({p.1} ×ˢ ({p.2} ×ˢ univ)) = 0}
    have hclosed : IsClosed F_closed := by
      have heq : F_closed = ⋂ p ∈ (posSupport A)ᶜ.toFinite.toFinset,
          {z : ControlledTupleSpace S |
            (tupleBeta z : Measure (S × S × ℝ≥0)) ({p.1} ×ˢ ({p.2} ×ˢ univ)) = 0} := by
        ext z; simp [F_closed]
      rw [heq]
      refine isClosed_biInter fun p _ ↦ ?_
      let bcf : (S × S × ℝ≥0) →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun q ↦ if q.1 = p.1 ∧ q.2.1 = p.2 then (1 : ℝ) else 0, by
            refine continuous_of_discreteTopology (f := fun (q : S × S) ↦
              if q.1 = p.1 ∧ q.2 = p.2 then (1 : ℝ) else 0) |>.comp
              (continuous_fst.prodMk (continuous_fst.comp continuous_snd))⟩
          1 (fun a b ↦ by
            by_cases ha : a.1 = p.1 ∧ a.2.1 = p.2 <;>
              by_cases hb : b.1 = p.1 ∧ b.2.1 = p.2 <;>
              simp [ha, hb])
      have hcont_int : Continuous (fun z : ControlledTupleSpace S ↦
          ∫ q, bcf q ∂(tupleBeta z : Measure (S × S × ℝ≥0))) :=
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf).comp
          continuous_tupleBeta
      have heq_set : {z : ControlledTupleSpace S |
          (tupleBeta z : Measure (S × S × ℝ≥0)) ({p.1} ×ˢ ({p.2} ×ˢ univ)) = 0} =
          (fun z : ControlledTupleSpace S ↦
            ∫ q, bcf q ∂(tupleBeta z : Measure (S × S × ℝ≥0))) ⁻¹' {0} := by
        ext z; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        have hind : (fun q : S × S × ℝ≥0 ↦ bcf q) =
            ({p.1} ×ˢ ({p.2} ×ˢ univ)).indicator (1 : S × S × ℝ≥0 → ℝ) := by
          ext ⟨a, b, s⟩
          change (if a = p.1 ∧ b = p.2 then (1 : ℝ) else 0) = _
          by_cases ha : a = p.1 <;> by_cases hb : b = p.2 <;> simp [ha, hb]
        rw [hind, integral_indicator_one ((measurableSet_singleton p.1).prod
          ((measurableSet_singleton p.2).prod MeasurableSet.univ))]
        change (tupleBeta z : Measure (S × S × ℝ≥0)) ({p.1} ×ˢ ({p.2} ×ˢ univ)) = 0 ↔
          ((tupleBeta z : Measure (S × S × ℝ≥0)).real ({p.1} ×ˢ ({p.2} ×ˢ univ))) = 0
        rw [Measure.real, ENNReal.toReal_eq_zero_iff]
        exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (measure_ne_top _ _)⟩
      rw [heq_set]
      exact isClosed_singleton.preimage hcont_int
    have hae_mem := ae_mem_of_isClosed_of_forall_ae
      (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
      (fun _ ↦ rfl) hQ hclosed fun k ↦ by
        filter_upwards [ae_controlledBeta_off_posSupport (hn k) (hadm k)] with ω hω p hp
        exact hω p hp
    filter_upwards [hae_mem] with z hz p hp B _
    exact measure_mono_null (Set.prod_mono_right (Set.prod_mono_right (Set.subset_univ B)))
      (hz p hp)
  have h_theta_eq : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x y : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleTheta z : Measure (S × S × ℝ≥0)) ({x} ×ˢ ({y} ×ˢ B)) =
          ∫⁻ s in B, ENNReal.ofReal (Real.exp (-(s : ℝ)) *
            probMass (disintegrateLambda x₀ (tupleLambda z) s) x * G (tupleL z s) x y)
            ∂nnrealLebesgue :=
    ae_theta_fiber_eq P' hX hmu G hG hLG x₀ hn hn_top hQ hae_lam hEmb
  filter_upwards [hae_lam, h13_theta, h_beta13_gamma, h_beta23_gamma, h_gamma_eq, h_beta_off,
    h_theta_eq] with z hz_lam hz_13 hz_b13 hz_b23 hz_gamma hz_off hz_theta
  exact ⟨⟨hz_b13, hz_b23, hz_13.trans hz_b13⟩, hz_gamma, hz_off, hz_theta⟩

/-- **Complete Lemma 4.4**: $Q^*$-almost every weak limit point of
`controlledTupleLaw` satisfies `WeakLimitCharacterization G A x₀`. -/
theorem ae_weakLimitCharacterization {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {L_G : ℝ} (hLG : HasKernelLipschitz G L_G) (A : Matrix S S ℝ) (x₀ : S)
    (hchain : ∀ k, IsAdaptedControlledChain x₀ (P' k) (Xbar k) (mubar k))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    (hadm : ∀ k, IsSupportAdmissibleControl A (P' k) (Xbar k) (mubar k) (n k))
    {Qstar : ProbabilityMeasure (ControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar)) :
    ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      WeakLimitCharacterization G A x₀ z := by
  have hae_lam := ae_lambda_marginal_eq P' hX hmu G hG hn hn_top hQ x₀
  have hae_evol := ae_evol_L P' hX hmu G hG hn hn_top hQ x₀ hae_lam
  have hae_bgt := ae_beta_gamma_theta_identities P' hX hmu G hG hLG A x₀ hchain hn hn_top hadm hQ
    hae_lam
  have hae_T := ae_traj_T P' hX hmu G hG A x₀ hchain hn hn_top hadm hQ
  filter_upwards [hae_lam, hae_evol, hae_bgt, hae_T] with z h_lam h_evol h_bgt h_T
  exact ⟨h_lam, h_evol, h_bgt.1, h_bgt.2.1, h_bgt.2.2.1, h_bgt.2.2.2, h_T⟩

/-- **Lemma 4.4 ($\mathcal{V}^d$ pushforward)**: $Q_{\mathcal{V}}^*$-almost every weak limit point
in `UnitCoordControlledTupleSpace S` maps back to a point satisfying
`WeakLimitCharacterization G A x₀`. -/
theorem ae_weakLimitCharacterization_unitCoord {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {L_G : ℝ} (hLG : HasKernelLipschitz G L_G) (A : Matrix S S ℝ) (x₀ : S)
    (hchain : ∀ k, IsAdaptedControlledChain x₀ (P' k) (Xbar k) (mubar k))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    (hadm : ∀ k, IsSupportAdmissibleControl A (P' k) (Xbar k) (mubar k) (n k))
    {QstarU : ProbabilityMeasure (UnitCoordControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ mapUnitCoordLaw (controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k)))
      atTop (𝓝 QstarU)) :
    ∀ᵐ w ∂(QstarU : Measure (UnitCoordControlledTupleSpace S)),
      WeakLimitCharacterization G A x₀ ((controlledTupleUnitCoordHomeomorph S).symm w) := by
  let e := controlledTupleUnitCoordHomeomorph S
  let Qstar : ProbabilityMeasure (ControlledTupleSpace S) :=
    ⟨(QstarU : Measure _).map e.symm,
      (Measure.isProbabilityMeasure_map_iff e.symm.continuous.aemeasurable).mpr inferInstance⟩
  have hQ' : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hQ ⊢
    intro f
    let fU : UnitCoordControlledTupleSpace S →ᵇ ℝ := f.compContinuous ⟨e.symm, e.symm.continuous⟩
    have h1 := hQ fU
    have h_lhs : ∀ k, ∫ w, fU w ∂(mapUnitCoordLaw
        (controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k)) :
        Measure (UnitCoordControlledTupleSpace S)) =
        ∫ z, f z ∂(controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k) :
          Measure (ControlledTupleSpace S)) := fun k ↦ by
      change ∫ w, fU w ∂((controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k) :
        Measure (ControlledTupleSpace S)).map e) = _
      rw [integral_map e.continuous.aemeasurable fU.continuous.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [fU]
    have h_rhs : ∫ w, fU w ∂(QstarU : Measure (UnitCoordControlledTupleSpace S)) =
        ∫ z, f z ∂(Qstar : Measure (ControlledTupleSpace S)) := by
      change _ = ∫ z, f z ∂((QstarU : Measure (UnitCoordControlledTupleSpace S)).map e.symm)
      rw [integral_map e.symm.continuous.aemeasurable f.continuous.aestronglyMeasurable]
      rfl
    simpa [h_lhs, h_rhs] using h1
  have hae := ae_weakLimitCharacterization P' hX hmu G hG hLG A x₀ hchain hn hn_top hadm hQ'
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  rw [ae_iff]
  refine measure_mono_null (Set.preimage_mono hs_sub) ?_
  have hmap_eq : (Qstar : Measure (ControlledTupleSpace S)) s =
      (QstarU : Measure (UnitCoordControlledTupleSpace S)) (e.symm ⁻¹' s) :=
    Measure.map_apply e.symm.continuous.measurable hs_meas
  exact hmap_eq ▸ hs_zero

end WeakLimitCharacterizationProof

end Papers.arxiv_2304_01384

