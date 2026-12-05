module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.MarkovRollout
public import Papers.arxiv_2310_19807.MdpWitness

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic i.i.d. Product-Space and Canonical Markov-Rollout Non-Vacuity Witnesses

Non-vacuity witnesses on the concrete 2-state, 4-action, 2-agent trigonometric MDP witness
(`pmfKernel witnessTrans, witnessReward, witnessInit.toMeasure, witnessPolicy, witnessScore`)
with geometric-horizon trajectory advantage estimation (`geomAdvantageEst`), covering:
1. i.i.d. product-space damped empirical NPG direction sample complexity (`Lemma A.2`);
2. canonical multi-round Markov-rollout `FedNPG-ADMM` sample complexity (`Theorem 4.3` & `Table 1`);
3. multi-step `T`-inner-round `FedNPG-ADMM` communication complexity without vacuous hypotheses.

## Main declarations

- `witness_sample_complexity_iid_product_nonvacuous`
- `witness_fednpg_admm_stochastic_markov_nonvacuous`
- `witness_fednpg_admm_multistep_comm_bound_nonvacuous`
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

private theorem ceil_max_one_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ≤ ((max 1 (Nat.ceil x) : ℕ) : ℝ) ∧ ((max 1 (Nat.ceil x) : ℕ) : ℝ) ≤ x + 1 := by
  refine ⟨(Nat.le_ceil x).trans (by exact_mod_cast le_max_right 1 (Nat.ceil x)), ?_⟩
  by_cases hc : Nat.ceil x = 0
  · rw [hc, max_eq_left (Nat.zero_le 1), Nat.cast_one]; linarith
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr hc)]; exact (Nat.ceil_lt_add_one hx).le

/-- Non-vacuity witness for damped Lemma A.2 (`fedEmpirical_npg_direction_sample_complexity`) on
the genuine `d = 2, N = 2` i.i.d. product probability measure
`iidProdMeasure (κ := Fin 2 × Fin B) (geomSampleMeasure ...)` with geometric-horizon advantage
rollouts: for every `eps' > 0`, proves genuine inter-agent stochastic disagreement and expected
NPG-direction MSE `≤ eps'` without any pointwise empirical Fisher lower bound. -/
theorem witness_sample_complexity_iid_product_nonvacuous (eps' : ℝ) (heps' : 0 < eps') :
    let θ := witnessInitIterate.theta
    let B := max 1 (Nat.ceil (npgDampedSampleConst 1 1 (1 / 48) /
      ((Fintype.card (Fin 2) : ℝ) * (1 - (1 / 2 : ℝ)) ^ 4 * eps')))
    let q := geomSampleMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
      (witnessPolicy θ)
    let prob := iidProdMeasure (κ := Fin 2 × Fin B) q
    let advHat :
        (Fin 2 × Fin B → (Fin 2 × Fin 4) × GeomAdvSample (Fin 2) (Fin 4)) →
          Fin 2 → Fin B → ℝ :=
      fun ω i b ↦ geomAdvantageEst witnessReward (1 / 2) (ω (i, b)).1.1 (ω (i, b)).1.2 (ω (i, b)).2
    let sVec :
        (Fin 2 × Fin B → (Fin 2 × Fin 4) × GeomAdvSample (Fin 2) (Fin 4)) →
          Fin 2 → Fin B → EuclideanSpace ℝ (Fin 2) :=
      fun ω i b ↦ witnessScore θ (ω (i, b)).1.1 (ω (i, b)).1.2
    let reg := dampedReg 1 (Fintype.card (Fin 2)) B
    (∃ ω, agentEmpiricalGrad (1 / 2) advHat sVec ω 0 ≠
        agentEmpiricalGrad (1 / 2) advHat sVec ω 1) ∧
      ∫ ω, ‖exactNpgDir (fedEmpiricalFisher reg sVec ω)
            (fedEmpiricalGrad (1 / 2) advHat sVec ω) -
          mdpExactNpgDir (pmfKernel witnessTrans) witnessReward (1 / 2) witnessInit.toMeasure
            (witnessPolicy θ) (witnessScore θ)‖ ^ 2 ∂prob ≤ eps' := by
  intro θ B q prob advHat sVec reg
  have hj := witness_joint_assumptions_satisfied
  have hr0 : ∀ s a, 0 ≤ witnessReward s a := fun s a ↦ (hj.1 s a).1
  have hrR : ∀ s a, witnessReward s a ≤ 1 := fun s a ↦ (hj.1 s a).2
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hB_low : npgDampedSampleConst 1 1 (1 / 48) /
      ((Fintype.card (Fin 2) : ℝ) * (1 - (1 / 2 : ℝ)) ^ 4 * eps') ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hq_prob : IsProbabilityMeasure q :=
    isProbabilityMeasure_geomSampleMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  have hprob : IsProbabilityMeasure prob := isProbabilityMeasure_iidProdMeasure q
  have hvis_prob : IsProbabilityMeasure
      (visitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ)) :=
    isProbabilityMeasure_visitationMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  have hgrad_le : ‖mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
      witnessInit.toMeasure (witnessPolicy θ) (witnessScore θ)‖ ≤
      1 * 1 / (1 - (1 / 2 : ℝ)) ^ 2 := by
    rw [mdpPolicyGrad_def]
    exact norm_policyGrad_expectedReturn_le (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      hr0 hrR witnessReward_measurable witnessInit.toMeasure (witnessPolicy θ)
      (witnessPolicy_measurable θ) (hj.2.2.1 θ)
  have hs_sa_meas : Measurable (fun sa : Fin 2 × Fin 4 ↦ witnessScore θ sa.1 sa.2) :=
    Measurable.of_discrete
  have hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b) := fun i b ↦
    (measurable_geomAdvantageEst witnessReward_measurable (1 / 2)).comp
      (measurable_pi_apply (i, b))
  have hadv : ∀ ω i b, |advHat ω i b| ≤ 1 / (1 - (1 / 2 : ℝ)) := fun ω i b ↦
    abs_geomAdvantageEst_le (by norm_num : (1 / 2 : ℝ) < 1) hr0 hrR _ _ _
  have hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b) := fun i b ↦
    hs_sa_meas.comp (measurable_fst.comp (measurable_pi_apply (i, b)))
  have hs : ∀ ω i b, ‖sVec ω i b‖ ≤ 1 := fun ω i b ↦ hj.2.2.1 θ _ _
  let φg : (Fin 2 × Fin 4) × GeomAdvSample (Fin 2) (Fin 4) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ samplePolicyGrad (1 / 2)
      (geomAdvantageEst witnessReward (1 / 2) p.1.1 p.1.2 p.2)
      (witnessScore θ p.1.1 p.1.2)
  let ΦF : (Fin 2 × Fin 4) × GeomAdvSample (Fin 2) (Fin 4) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun p ↦ sampleFisherMatrix (witnessScore θ p.1.1 p.1.2)
  have hφg_meas : Measurable φg :=
    (measurable_samplePolicyGrad (1 / 2)).comp
      ((measurable_geomAdvantageEst witnessReward_measurable (1 / 2)).prodMk
        (hs_sa_meas.comp measurable_fst))
  have hφg_bd : ∀ p, ‖φg p‖ ≤ 1 * 1 / (1 - (1 / 2 : ℝ)) ^ 2 := fun p ↦
    norm_samplePolicyGrad_le (by norm_num : (1 / 2 : ℝ) < 1)
      (abs_geomAdvantageEst_le (by norm_num : (1 / 2 : ℝ) < 1) hr0 hrR _ _ _)
      (hj.2.2.1 θ _ _)
  have hΦF_meas : Measurable ΦF :=
    measurable_sampleFisherMatrix.comp (hs_sa_meas.comp measurable_fst)
  have hΦF_bd : ∀ p r' c', |ΦF p r' c'| ≤ (1 : ℝ) ^ 2 := fun p r' c' ↦
    abs_sampleFisherMatrix_apply_le (hj.2.2.1 θ _ _) r' c'
  let FTrue := fisherMatrix (visitationMeasure (pmfKernel witnessTrans) (1 / 2)
    witnessInit.toMeasure (witnessPolicy θ)) (witnessScore θ)
  let gradTrue := mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
    witnessInit.toMeasure (witnessPolicy θ) (witnessScore θ)
  have hmean_g : ∫ p, φg p ∂q = gradTrue := by
    rw [integral_geomSampleMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
      hφg_meas.stronglyMeasurable hφg_bd]
    have hinner : ∀ sa : Fin 2 × Fin 4,
        ∫ z, φg (sa, z) ∂(geomAdvantageMeasure (pmfKernel witnessTrans) (1 / 2)
          (witnessPolicy θ) sa.1 sa.2) =
          (1 - (1 / 2 : ℝ))⁻¹ •
            (advantage (pmfKernel witnessTrans) witnessReward (1 / 2) (witnessPolicy θ)
              sa.1 sa.2 • witnessScore θ sa.1 sa.2) := fun sa ↦ by
      simp_rw [φg, samplePolicyGrad_def, integral_smul]
      rw [integral_smul_const
          (fun z ↦ geomAdvantageEst witnessReward (1 / 2) sa.1 sa.2 z)
          (witnessScore θ sa.1 sa.2),
        integral_geomAdvantageEst (pmfKernel witnessTrans) (by norm_num) (by norm_num) hr0 hrR
          witnessReward_measurable (witnessPolicy θ) (witnessPolicy_measurable θ) sa.1 sa.2]
    simp_rw [hinner]
    rw [integral_smul, ← policyGradFromVisitation_def, ← mdpPolicyGrad_def]
  have hmean_F : ∀ r' c', ∫ p, ΦF p r' c' ∂q = FTrue r' c' := fun r' c' ↦ by
    rw [integral_geomSampleMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
      (f := fun p ↦ ΦF p r' c')
      ((Matrix.measurable_apply (i := r') (j := c')).comp hΦF_meas).stronglyMeasurable
      (fun p ↦ by simpa only [Real.norm_eq_abs] using hΦF_bd p r' c')]
    have hinner : ∀ sa : Fin 2 × Fin 4,
        ∫ z : GeomAdvSample (Fin 2) (Fin 4), ΦF (sa, z) r' c'
          ∂(geomAdvantageMeasure (pmfKernel witnessTrans) (1 / 2)
            (witnessPolicy θ) sa.1 sa.2) =
          WithLp.ofLp (witnessScore θ sa.1 sa.2) r' *
            WithLp.ofLp (witnessScore θ sa.1 sa.2) c' := fun sa ↦ by
      have := isProbabilityMeasure_geomAdvantageMeasure (pmfKernel witnessTrans) (γ := 1 / 2)
        (by norm_num) (by norm_num) (witnessPolicy θ) (witnessPolicy_measurable θ) sa.1 sa.2
      simp only [ΦF, sampleFisherMatrix_def, Matrix.of_apply, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    simp_rw [hinner]
    simp [FTrue, fisherMatrix_def]
  let wTrue := exactNpgDir FTrue gradTrue
  have hΦFw_meas : Measurable (fun p ↦ matVec (ΦF p) wTrue) :=
    measurable_matVec.comp (hΦF_meas.prodMk measurable_const)
  have hΦFw_bd : ∀ p, ‖matVec (ΦF p) wTrue‖ ≤ (1 : ℝ) ^ 2 * ‖wTrue‖ := fun p ↦
    norm_matVec_sampleFisherMatrix_le (hj.2.2.1 θ _ _) wTrue
  have hmean_Fw : ∫ p, matVec (ΦF p) wTrue ∂q = matVec FTrue wTrue := by
    rw [integral_geomSampleMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
      hΦFw_meas.stronglyMeasurable hΦFw_bd]
    have hinner : ∀ sa : Fin 2 × Fin 4,
        ∫ z : GeomAdvSample (Fin 2) (Fin 4), matVec (ΦF (sa, z)) wTrue
          ∂(geomAdvantageMeasure (pmfKernel witnessTrans) (1 / 2)
            (witnessPolicy θ) sa.1 sa.2) =
          ⟪witnessScore θ sa.1 sa.2, wTrue⟫ • witnessScore θ sa.1 sa.2 := fun sa ↦ by
      have := isProbabilityMeasure_geomAdvantageMeasure (pmfKernel witnessTrans) (γ := 1 / 2)
        (by norm_num) (by norm_num) (witnessPolicy θ) (witnessPolicy_measurable θ) sa.1 sa.2
      simp only [ΦF, matVec_sampleFisherMatrix_eq, integral_const, probReal_univ, one_smul]
    simp_rw [hinner]
    exact (matVec_fisherMatrix_eq (integrable_fisherMatrix_entry_of_forall
      (visitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
        (witnessPolicy θ))
      (witnessScore_measurable θ) (hj.2.2.1 θ)) wTrue).symm
  have hsc := fedEmpirical_npg_direction_sample_complexity prob (by norm_num : 1 ≤ 2) hB_pos
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 48)
    (by norm_num : (1 / 2 : ℝ) < 1) (fisherMatrix_isHermitian _ _) (hj.2.2.2.2 θ) hgrad_le
    hadv_meas hadv hs_meas hs
    (fun i b ↦ iidProdMeasure_unbiased_vec q hφg_meas hφg_bd hmean_g (i, b))
    (fun _ _ hne ↦ iidProdMeasure_orth_vec q hφg_meas hφg_bd hmean_g hne)
    (fun i b r' c' ↦ iidProdMeasure_unbiased_mat q hΦF_meas hΦF_bd hmean_F (i, b) r' c')
    (fun _ _ hne ↦ iidProdMeasure_orth_vec q hΦFw_meas hΦFw_bd hmean_Fw hne)
    (fun _ _ _ _ hiso ↦ iidProdMeasure_fourth_moment_isolated_zero q hΦF_meas hΦF_bd hmean_F hiso)
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := witness_init_geomSampleGrad_ne
    refine ⟨fun p ↦ if p.1 = 0 then ((0, 0), z) else ((0, 2), z), ?_⟩
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    have heval : ∀ i : Fin 2, agentEmpiricalGrad (1 / 2) advHat sVec
        (fun p ↦ if p.1 = 0 then ((0, 0), z) else ((0, 2), z)) i =
        if i = 0 then
          samplePolicyGrad (1 / 2) (geomAdvantageEst witnessReward (1 / 2) 0 0 z)
            (witnessScore θ 0 0)
        else
          samplePolicyGrad (1 / 2) (geomAdvantageEst witnessReward (1 / 2) 0 2 z)
            (witnessScore θ 0 2) := fun i ↦ by
      rw [agentEmpiricalGrad_def]
      split_ifs with hi
      · simp only [advHat, sVec, hi, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hBne, one_smul]
      · simp only [advHat, sVec, hi, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hBne, one_smul]
    rw [heval 0, heval 1]
    simp only [↓reduceIte, one_ne_zero]
    exact hz
  · rw [mdpExactNpgDir_def]
    exact hsc.2 eps' heps' hB_low

/-- Non-vacuity witness for Theorem 4.3 (`fednpg_admm_mdp_markov_rollout_sample_complexity`) on
the canonical `d = 2, N = 2` stochastic Markov rollout at `eps = 1 / 1000 < ‖∇ J(θ^0)‖^2`: proves
strict progress below the initial gradient norm squared, genuine inter-agent stochastic
disagreement at round `0`, and linear `1 / N` sample complexity from Assumptions 4.1–4.2 alone. -/
theorem witness_fednpg_admm_stochastic_markov_nonvacuous :
    let γ : ℝ := 1 / 2; let R : ℝ := 1; let G : ℝ := 1; let M : ℝ := 4; let μF : ℝ := 1 / 48
    let eps : ℝ := 1 / 1000
    let K := max 1 (Nat.ceil (fedNpgAdmmMultiIterConst M G R γ μF / eps))
    let B := max 1 (Nat.ceil (fedNpgAdmmMultiBatchConst G R μF /
      ((Fintype.card (Fin 2) : ℝ) * (1 - γ) ^ 4 * eps)))
    let T := max 1 (Nat.ceil ((72 * G ^ 2 / μF) *
      Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps))))
    let η := mdpMultiStepStepsize M G R γ μF
    let prob := mdpRolloutMeasure (pmfKernel witnessTrans) witnessReward γ G η
      witnessInit.toMeasure witnessPolicy witnessScore (ι := Fin 2) K B T
      witnessInitIterate.theta
    let θ := mdpRolloutTraj (pmfKernel witnessTrans) witnessReward γ G η witnessScore
      (ι := Fin 2) K B T witnessInitIterate.theta
    let grad := fun u ↦ mdpPolicyGrad (pmfKernel witnessTrans) witnessReward γ
      witnessInit.toMeasure (witnessPolicy u) (witnessScore u)
    eps < ‖grad witnessInitIterate.theta‖ ^ 2 ∧
      (∃ ω : Fin K → MdpRolloutBatch (Fin 2) B (Fin 2) (Fin 4),
        agentEmpiricalGrad γ
          (mdpRolloutAdv witnessReward γ (K := K) (B := B) 0)
          (mdpRolloutScore (pmfKernel witnessTrans) witnessReward γ G η witnessScore
            K B T witnessInitIterate.theta 0) ω 0 ≠
        agentEmpiricalGrad γ
          (mdpRolloutAdv witnessReward γ (K := K) (B := B) 0)
          (mdpRolloutScore (pmfKernel witnessTrans) witnessReward γ G η witnessScore
            K B T witnessInitIterate.theta 0) ω 1) ∧
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂prob ≤ eps ∧
      (fedNpgAdmmTotalSamplesPerAgent K B : ℝ) ≤
        (fedNpgAdmmMultiIterConst M G R γ μF / eps + 1) *
          (fedNpgAdmmMultiBatchConst G R μF /
            ((Fintype.card (Fin 2) : ℝ) * (1 - γ) ^ 4 * eps) + 1) := by
  intro γ R G M μF eps K B T η prob θ grad
  have hj := witness_joint_assumptions_satisfied
  have hr0 : ∀ s a, 0 ≤ witnessReward s a := fun s a ↦ (hj.1 s a).1
  have hrR : ∀ s a, witnessReward s a ≤ R := fun s a ↦ (hj.1 s a).2
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_bd := ceil_max_one_bounds (div_nonneg (fedNpgAdmmMultiIterConst_nonneg (M := M) (G := G)
    (R := R) (γ := γ) (μF := μF) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num : (0 : ℝ) ≤ eps))
  have hB_bd := ceil_max_one_bounds (div_nonneg (fedNpgAdmmMultiBatchConst_nonneg G R μF)
    (by positivity : 0 ≤ (Fintype.card (Fin 2) : ℝ) * (1 - γ) ^ 4 * eps))
  have hT_low : (72 * G ^ 2 / μF) *
      Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hmain := fednpg_admm_mdp_markov_rollout_sample_complexity (pmfKernel witnessTrans)
    (by norm_num : 1 ≤ 2) (by norm_num) (by norm_num) hr0 hrR witnessReward_measurable
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : 0 < eps) witnessInit.toMeasure
    witnessPolicy_measurable witnessScore_measurable hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2
    hK_pos hB_pos witnessInitIterate.theta hK_bd.1 hK_bd.2 hB_bd.1 hB_bd.2 hT_low
  refine ⟨?_, ?_, hmain.1, hmain.2⟩
  · dsimp only [grad, eps]; linarith [witness_init_grad_norm_sq_ge]
  · obtain ⟨z, hz⟩ := witness_init_geomSampleGrad_ne
    refine ⟨fun _ p ↦ if p.1 = 0 then ((0, 0), z) else ((0, 2), z), ?_⟩
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    have heval : ∀ i : Fin 2, agentEmpiricalGrad γ
        (mdpRolloutAdv witnessReward γ (K := K) (B := B) 0)
        (mdpRolloutScore (pmfKernel witnessTrans) witnessReward γ G η witnessScore
          K B T witnessInitIterate.theta 0)
        (fun _ p ↦ if p.1 = 0 then ((0, 0), z) else ((0, 2), z)) i =
        if i = 0 then
          samplePolicyGrad (1 / 2) (geomAdvantageEst witnessReward (1 / 2) 0 0 z)
            (witnessScore witnessInitIterate.theta 0 0)
        else
          samplePolicyGrad (1 / 2) (geomAdvantageEst witnessReward (1 / 2) 0 2 z)
            (witnessScore witnessInitIterate.theta 0 2) := fun i ↦ by
      rw [agentEmpiricalGrad_def]
      simp_rw [mdpRolloutAdv_of_lt witnessReward γ hK_pos,
        mdpRolloutScore_of_lt (pmfKernel witnessTrans) witnessReward γ G η witnessScore hK_pos,
        mdpRolloutTraj_zero]
      split_ifs with hi
      · dsimp only [γ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hBne, one_smul]
      · dsimp only [γ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hBne, one_smul]
    rw [heval 0, heval 1]
    simp only [↓reduceIte, one_ne_zero]
    exact hz

/-- Non-vacuity witness for `fednpg_admm_mdp_markov_rollout_multistep_comm_bound` on the
canonical `d = 2, N = 2` stochastic Markov rollout at `eps = 1 / 1000 < ‖∇ J(θ^0)‖^2`: proves
strict progress below the initial gradient norm squared, expected stationary convergence `≤ eps`,
`O(d * T * (1 - γ)⁻⁴ * eps⁻¹)` total uplink scalars per agent, and strictly positive communication
`0 < fedNpgAdmmTotalCommPerAgent K T 2`. -/
theorem witness_fednpg_admm_multistep_comm_bound_nonvacuous :
    let γ : ℝ := 1 / 2; let R : ℝ := 1; let G : ℝ := 1; let M : ℝ := 4; let μF : ℝ := 1 / 48
    let eps : ℝ := 1 / 1000
    let K := max 1 (Nat.ceil (fedNpgAdmmMultiIterConst M G R γ μF / eps))
    let B := max 1 (Nat.ceil (fedNpgAdmmMultiBatchConst G R μF /
      ((Fintype.card (Fin 2) : ℝ) * (1 - γ) ^ 4 * eps)))
    let T := max 1 (Nat.ceil ((72 * G ^ 2 / μF) *
      Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps))))
    let η := mdpMultiStepStepsize M G R γ μF
    let prob := mdpRolloutMeasure (pmfKernel witnessTrans) witnessReward γ G η
      witnessInit.toMeasure witnessPolicy witnessScore (ι := Fin 2) K B T
      witnessInitIterate.theta
    let θ := mdpRolloutTraj (pmfKernel witnessTrans) witnessReward γ G η witnessScore
      (ι := Fin 2) K B T witnessInitIterate.theta
    let grad := fun u ↦ mdpPolicyGrad (pmfKernel witnessTrans) witnessReward γ
      witnessInit.toMeasure (witnessPolicy u) (witnessScore u)
    eps < ‖grad witnessInitIterate.theta‖ ^ 2 ∧
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂prob ≤ eps ∧
      (fedNpgAdmmTotalCommPerAgent K T 2 : ℝ) ≤ 2 * (T : ℝ) * (2 : ℝ) *
        (fedNpgAdmmMultiIterConst M G R γ μF / eps + 1) ∧
      0 < fedNpgAdmmTotalCommPerAgent K T 2 := by
  intro γ R G M μF eps K B T η prob θ grad
  have hj := witness_joint_assumptions_satisfied
  have hr0 : ∀ s a, 0 ≤ witnessReward s a := fun s a ↦ (hj.1 s a).1
  have hrR : ∀ s a, witnessReward s a ≤ R := fun s a ↦ (hj.1 s a).2
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hT_pos : 1 ≤ T := le_max_left _ _
  have hK_bd := ceil_max_one_bounds (div_nonneg (fedNpgAdmmMultiIterConst_nonneg (M := M) (G := G)
    (R := R) (γ := γ) (μF := μF) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num : (0 : ℝ) ≤ eps))
  have hB_low : fedNpgAdmmMultiBatchConst G R μF /
      ((Fintype.card (Fin 2) : ℝ) * (1 - γ) ^ 4 * eps) ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hT_low : (72 * G ^ 2 / μF) *
      Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hcomm := fednpg_admm_mdp_markov_rollout_multistep_comm_bound (pmfKernel witnessTrans)
    (by norm_num : 1 ≤ 2) (by norm_num) (by norm_num) hr0 hrR witnessReward_measurable
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : 0 < eps) witnessInit.toMeasure
    witnessPolicy_measurable witnessScore_measurable hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2
    hK_pos hB_pos hT_pos witnessInitIterate.theta hK_bd.1 hK_bd.2 hB_low hT_low
  refine ⟨?_, hcomm.1, hcomm.2.1, hcomm.2.2⟩
  dsimp only [grad, eps]
  linarith [witness_init_grad_norm_sq_ge]

end Papers.arxiv_2310_19807
