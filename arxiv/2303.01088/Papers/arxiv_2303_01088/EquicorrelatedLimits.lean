module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.IidLimits
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Equicorrelated Limits and Finite-Window Truncation for Gaussian Order Statistics

Formalizes Lemmas 3.3 (including the counterexample and repaired sign for Eq. `Le3.4.1`), 3.4,
and 3.5 of Ning and Tan, *"The asymptotic relation between the first crossing point and the last
exit time of Gaussian order statistics sequences"* (`arXiv:2303.01088v1`). All results use only
standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Conditioning and Equicorrelated Row Probability Helpers -/

private theorem tendsto_log_inv_nhdsGT' : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem tendsto_finset_prod' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem map_common_eq_pi {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {U : Fin d → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU_meas : ∀ j : Fin d, Measurable (U j))
    (hproc : IsGaussianProcess (Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U) P)
    (hU_mean : ∀ j : Fin d, ∫ ω, U j ω ∂P = 0)
    (hU_cov : ∀ j k : Fin d, cov[U j, U k; P] = if j = k then 1 else 0) :
    P.map (fun ω j ↦ U j ω) = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
  have hGU : IsGaussianProcess U P := hproc.comp_right Sum.inr
  have hGvec : HasGaussianLaw (fun ω (j : Fin d) ↦ U j ω) P :=
    HasGaussianLaw.map_of_measurable
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj ⟨j, Finset.mem_univ j⟩)
      (hGU.hasGaussianLaw Finset.univ) (ContinuousLinearMap.continuous _).measurable
  have hiInd : iIndepFun U P :=
    hGvec.iIndepFun_of_covariance_eq_zero fun l k hlk ↦ by rw [hU_cov]; simp [hlk]
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hU_meas j).aemeasurable).mp hiInd]
  congr 1; ext j
  have hv : Var[U j; P] = 1 := by rw [← covariance_self (hU_meas j).aemeasurable, hU_cov]; simp
  rw [(hGU.hasGaussianLaw_eval j).map_eq_gaussianReal, hU_mean j, hv]; simp

private theorem equiCorrArray_finset_prob_eq_integral {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {U : Fin d → Ω → ℝ} {P : Measure Ω}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0))
    (hU_meas : ∀ j : Fin d, Measurable (U j))
    (hproc : IsGaussianProcess (Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U) P)
    (hU_mean : ∀ j : Fin d, ∫ ω, U j ω ∂P = 0)
    (hU_cov : ∀ j k : Fin d, cov[U j, U k; P] = if j = k then 1 else 0)
    (hξU_cov : ∀ (i : ℤ) (l k : Fin d), cov[ξ i l, U k; P] = 0)
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (ρ_val : ℝ) (I : Finset ℤ) (t : ℤ → ℝ) :
    P.real (⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd (equiCorrArray ρ_val ξ U) i ω ≤ t i}) =
      ∫ z : Fin d → ℝ,
        ∏ i ∈ I, P.real {ω |
          orderStatSeq hr₁ hrd (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) i ω ≤ t i}
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have : IsProbabilityMeasure P := hξ.isProb
  have hind : IndepFun (fun ω (p : ℤ × Fin d) ↦ ξ p.1 p.2 ω) (fun ω j ↦ U j ω) P :=
    hproc.indepFun_of_covariance_eq_zero (fun p ↦ (hξ.measurable p.1 p.2).aemeasurable)
      (fun j ↦ (hU_meas j).aemeasurable) (fun p k ↦ hξU_cov p.1 p.2 k)
  let S : Set (((ℤ × Fin d) → ℝ) × (Fin d → ℝ)) :=
    ⋂ i ∈ I, {q | TauCeti.orderStatistic ⟨d - r, by omega⟩
      (fun j ↦ Real.sqrt (1 - ρ_val) * q.1 (i, j) + Real.sqrt ρ_val * q.2 j) ≤ t i}
  have hS : MeasurableSet S := Finset.measurableSet_biInter _ fun i _ ↦
    measurableSet_le ((TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_const.mul ((measurable_pi_apply (i, j)).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))) measurable_const
  have hpre : (⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd (equiCorrArray ρ_val ξ U) i ω ≤ t i}) =
      {ω | ((fun ω (p : ℤ × Fin d) ↦ ξ p.1 p.2 ω) ω, (fun ω j ↦ U j ω) ω) ∈ S} := by
    ext ω; simp [S, orderStatSeq_def, equiCorrArray_apply]
  rw [hpre, probReal_preimage_prod_of_indepFun (measurable_pi_iff.mpr fun p ↦ hξ.measurable p.1 p.2)
    (measurable_pi_iff.mpr hU_meas) hind hS, map_common_eq_pi hU_meas hproc hU_mean hU_cov]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hrow := hξ.iIndepFun_of_iid (fun n hn ↦ by simp [Nat.ne_of_gt (by omega : 0 < n)]) I
  have heq : {ω | ((fun ω (p : ℤ × Fin d) ↦ ξ p.1 p.2 ω) ω, z) ∈ S} =
      ⋂ idx : I, {ω | orderStatSeq hr₁ hrd (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) idx.1 ω ≤
        t idx.1} := by ext ω; simp [S, orderStatSeq_def, equiCorrArray_apply]
  have hP : P (⋂ idx : I, {ω | orderStatSeq hr₁ hrd
      (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) idx.1 ω ≤ t idx.1}) =
      ∏ idx : I, P {ω | orderStatSeq hr₁ hrd
        (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) idx.1 ω ≤ t idx.1} :=
    hrow.meas_iInter fun idx ↦ ⟨{v : Fin d → ℝ | TauCeti.orderStatistic ⟨d - r, by omega⟩
      (fun j ↦ Real.sqrt (1 - ρ_val) * v j + Real.sqrt ρ_val * z j) ≤ t idx.1},
      measurableSet_le ((TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const.mul (measurable_pi_apply j)).add measurable_const)) measurable_const,
      by ext ω; simp [orderStatSeq_def, equiCorrArray_apply]⟩
  change P.real {ω | ((fun ω (p : ℤ × Fin d) ↦ ξ p.1 p.2 ω) ω, z) ∈ S} = _
  rw [heq, measureReal_def, hP, ENNReal.toReal_prod,
    Finset.prod_coe_sort (s := I) (f := fun i ↦ (P {ω | orderStatSeq hr₁ hrd
      (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) i ω ≤ t i}).toReal)]; rfl

private theorem probReal_equiCorr_row_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {P : Measure Ω}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0)) (hd : 1 ≤ d)
    {ρ_val : ℝ} (hρ1 : ρ_val < 1) (z : Fin d → ℝ) (i : ℤ) (t : ℝ) :
    P.real {ω | orderStatSeq (le_refl 1) hd (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) i ω ≤ t} =
      ∏ j : Fin d, (1 - gaussianQ ((t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val))) := by
  have : IsProbabilityMeasure P := hξ.isProb
  have hs : 0 < Real.sqrt (1 - ρ_val) := Real.sqrt_pos.mpr (sub_pos.mpr hρ1)
  have heq : {ω | orderStatSeq (le_refl 1) hd (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) i ω ≤ t} =
      ⋂ j : Fin d, {ω | ξ i j ω ≤ (t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val)} := by
    ext ω; simp only [Set.mem_ofPred_eq, orderStatSeq_one_eq_sup' hd, Finset.sup'_le_iff,
      Finset.mem_univ, true_implies, equiCorrArray_apply, Set.mem_iInter]
    exact forall_congr' fun j ↦ ⟨fun h ↦ (le_div_iff₀' hs).mpr (by linarith),
      fun h ↦ by linarith [(le_div_iff₀' hs).mp h]⟩
  have hP := (hξ.iIndepFun_row i).meas_iInter fun j ↦
    ⟨Set.Iic ((t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val)), measurableSet_Iic, rfl⟩
  simp only [Set.preimage, Set.mem_Iic] at hP
  rw [heq, measureReal_def, hP, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change P.real {ω | ξ i j ω ≤ _} = _
  rw [show {ω | ξ i j ω ≤ (t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val)} =
      ((ξ i j) ⁻¹' Set.Ioi ((t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val)))ᶜ by ext ω; simp,
    probReal_compl_eq_one_sub (measurableSet_Ioi.preimage (hξ.measurable i j)),
    measureReal_def, ← Measure.map_apply (hξ.measurable i j) measurableSet_Ioi,
    (hξ.hasLaw_eval i j).map_eq, ← measureReal_def, ← gaussianQ_eq_measureReal_Ioi]

private theorem probReal_equiCorr_row_full {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {P : Measure Ω}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0)) (hd : 1 ≤ d)
    {ρ_val : ℝ} (hρ1 : ρ_val < 1) (z : Fin d → ℝ) (i : ℤ) (t : ℝ) :
    P.real {ω | orderStatSeq hd le_rfl (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) i ω ≤ t} =
      1 - ∏ j : Fin d, gaussianQ ((t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val)) := by
  have : IsProbabilityMeasure P := hξ.isProb
  have hs : 0 < Real.sqrt (1 - ρ_val) := Real.sqrt_pos.mpr (sub_pos.mpr hρ1)
  have hcompl : {ω | orderStatSeq hd le_rfl (equiCorrArray ρ_val ξ (fun j _ ↦ z j)) i ω ≤ t} =
      (⋂ j : Fin d,
        (ξ i j) ⁻¹' Set.Ioi ((t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val)))ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi,
      ← not_lt, orderStatSeq_full_eq_inf' hd, Finset.lt_inf'_iff, Finset.mem_univ, true_implies,
      equiCorrArray_apply]
    exact not_congr (forall_congr' fun j ↦ ⟨fun h ↦ (div_lt_iff₀' hs).mpr (by linarith),
      fun h ↦ by linarith [(div_lt_iff₀' hs).mp h]⟩)
  have hP := (hξ.iIndepFun_row i).meas_iInter fun j ↦
    ⟨Set.Ioi ((t - Real.sqrt ρ_val * z j) / Real.sqrt (1 - ρ_val)), measurableSet_Ioi, rfl⟩
  rw [hcompl, probReal_compl_eq_one_sub (MeasurableSet.iInter fun j ↦
    measurableSet_Ioi.preimage (hξ.measurable i j)), measureReal_def, hP, ENNReal.toReal_prod]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Measure.map_apply (hξ.measurable i j) measurableSet_Ioi, (hξ.hasLaw_eval i j).map_eq,
    ← measureReal_def, ← gaussianQ_eq_measureReal_Ioi]

/-! ### 2. Lemma 3.3: Finite-Window Limits for Equicorrelated Arrays and Sign Counterexample -/

private theorem tendsto_normA_mul_sqrt_rho {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {ρ : ℝ → ℝ} {γ : ℝ} (hρ_bdd : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c)
    (hρ_lim : Tendsto (fun β ↦ ρ β * |Real.log β|) (𝓝[>] 0) (𝓝 γ)) :
    Tendsto (fun β ↦ normA d r (β / Real.sqrt (1 - ρ β)) * Real.sqrt (ρ β / (1 - ρ β)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (2 * (r : ℝ)⁻¹ * γ))) ∧
    Tendsto (fun β ↦ ρ β / (1 - ρ β)) (𝓝[>] 0) (𝓝 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_nhds := tendsto_scaled_step hρ_bdd
  have hρ_log : Tendsto (fun β ↦ ρ β * Real.log β⁻¹) (𝓝[>] 0) (𝓝 γ) :=
    hρ_lim.congr' (eventually_log_inv_eq_abs_log.mono fun _ h ↦ by rw [← h])
  have hρ_zero : Tendsto ρ (𝓝[>] 0) (𝓝 0) :=
    (hρ_log.div_atTop tendsto_log_inv_nhdsGT').congr'
      (tendsto_log_inv_nhdsGT'.eventually_gt_atTop 0 |>.mono fun β hL ↦
        mul_div_cancel_right₀ _ hL.ne')
  have h1m_one : Tendsto (fun β ↦ 1 - ρ β) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_zero
  refine ⟨?_, ?_⟩
  · have hlog_rat : Tendsto (fun β ↦ Real.log (β / Real.sqrt (1 - ρ β))⁻¹ / Real.log β⁻¹)
        (𝓝[>] 0) (𝓝 1) := by
      have hsqrt1 : Tendsto (fun β ↦ Real.sqrt (1 - ρ β)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Function.comp_def, Real.sqrt_one] using
          (Real.continuous_sqrt.tendsto 1).comp h1m_one
      have hnum : Tendsto (fun β ↦ Real.log (Real.sqrt (1 - ρ β))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hsqrt1
      have hbase : Tendsto (fun β ↦ 1 + Real.log (Real.sqrt (1 - ρ β)) / Real.log β⁻¹)
          (𝓝[>] 0) (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hnum.div_atTop tendsto_log_inv_nhdsGT')
      refine hbase.congr' ?_
      rcases hρ_bdd with ⟨_, _, hρc⟩
      filter_upwards [self_mem_nhdsWithin, hρc, tendsto_log_inv_nhdsGT'.eventually_gt_atTop 0]
        with β (hβ : 0 < β) hρβ hL
      have hs : 0 < Real.sqrt (1 - ρ β) := Real.sqrt_pos.mpr (by linarith [hρβ.2])
      rw [show (β / Real.sqrt (1 - ρ β))⁻¹ = Real.sqrt (1 - ρ β) * β⁻¹ by
          rw [inv_div, div_eq_mul_inv],
        Real.log_mul hs.ne' (inv_pos.mpr hβ).ne', add_div, div_self hL.ne']; ring
    have hfac2 : Tendsto (fun β ↦ Real.sqrt ((2 / (r : ℝ)) *
        (Real.log (β / Real.sqrt (1 - ρ β))⁻¹ / Real.log β⁻¹) * (ρ β * Real.log β⁻¹) / (1 - ρ β)))
        (𝓝[>] 0) (𝓝 (Real.sqrt (2 * (r : ℝ)⁻¹ * γ))) := by
      have h1 := (((tendsto_const_nhds (x := 2 / (r : ℝ))).mul hlog_rat).mul hρ_log).div
        h1m_one one_ne_zero
      rw [show 2 / (r : ℝ) * 1 * γ / 1 = 2 * (r : ℝ)⁻¹ * γ by ring] at h1
      exact (Real.continuous_sqrt.tendsto _).comp h1
    have hprod := ((tendsto_normA_div_sqrt_log hr₁ hrd).comp hh_nhds).mul hfac2
    rw [one_mul] at hprod; refine hprod.congr' ?_
    rcases hρ_bdd with ⟨_, _, hρc⟩
    filter_upwards [hρc, tendsto_log_inv_nhdsGT'.eventually_gt_atTop 0,
      (tendsto_log_inv_nhdsGT'.comp hh_nhds).eventually_gt_atTop 0] with β hρβ hL hLh
    have h1m : 0 < 1 - ρ β := by linarith [hρβ.2]
    have hrew : (2 / (r : ℝ)) * (Real.log (β / Real.sqrt (1 - ρ β))⁻¹ / Real.log β⁻¹) *
        (ρ β * Real.log β⁻¹) / (1 - ρ β) =
        ((2 / (r : ℝ)) * Real.log (β / Real.sqrt (1 - ρ β))⁻¹) * (ρ β / (1 - ρ β)) := by
      field_simp [hL.ne', h1m.ne']; rw [one_div]; exact mul_div_cancel_right₀ _ hL.ne'
    dsimp only [Function.comp_def] at hLh ⊢
    have hsq1 : Real.sqrt (2 / (r : ℝ) * Real.log (β / Real.sqrt (1 - ρ β))⁻¹ *
        (ρ β / (1 - ρ β))) =
        Real.sqrt (2 / (r : ℝ) * Real.log (β / Real.sqrt (1 - ρ β))⁻¹) *
        Real.sqrt (ρ β / (1 - ρ β)) :=
      Real.sqrt_mul (by positivity) _
    rw [hrew, hsq1, ← mul_assoc,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
  · have hdiv := hρ_zero.div h1m_one one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv

private theorem tendsto_window_prod_one_sub_of_E {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {ρ : ℝ → ℝ} (hρ : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c)
    (a : ℝ) (w : Fin r → ℝ) {L : ℝ}
    (hE : Tendsto (fun β : ℝ ↦ (Nat.choose d r : ℝ)⁻¹ *
      Real.exp (-(r : ℝ) * normA d r (β / Real.sqrt (1 - ρ β)) *
        Real.sqrt (ρ β / (1 - ρ β)) * (a - (r : ℝ)⁻¹ * ∑ j : Fin r, w j) -
        (1 / 2) * (ρ β / (1 - ρ β)) * ∑ j : Fin r, (a - w j) ^ 2)) (𝓝[>] 0) (𝓝 L)) :
    let u : ℝ → ℝ := fun β ↦ (normB d r β (ρ β) + Real.sqrt (ρ β) * a) * β⁻¹
    Tendsto (fun β : ℝ ↦ ∏ m ∈ Finset.range (⌈u β + β⁻¹⌉₊ - ⌈u β⌉₊),
        (1 - ∏ j : Fin r, gaussianQ
          ((β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β))))
      (𝓝[>] 0) (𝓝 (Real.exp (-L))) := by
  intro u; rcases hρ with ⟨c, hc1, hρc⟩
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  let h : ℝ → ℝ := fun β ↦ β / Real.sqrt (1 - ρ β)
  let M : ℝ := Real.sqrt (max c 0 / (1 - c))
  let B' : ℝ := M * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    fun j : Fin r ↦ |a - w j|)
  have hsum : Tendsto (fun β : ℝ ↦ ∑ m ∈ Finset.range (⌈u β + β⁻¹⌉₊ - ⌈u β⌉₊),
      ∏ j : Fin r, gaussianQ
        ((β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β)))
      (𝓝[>] 0) (𝓝 L) := by
    have hmul := (tendsto_window_prod_gaussianQ_div hr₁ hrd ⟨c, hc1, hρc⟩ a w).mul hE
    rw [one_mul] at hmul
    exact hmul.congr' (Eventually.of_forall fun β ↦ div_mul_cancel₀ _ (by positivity))
  refine tendsto_finset_prod_one_sub (ε := fun β ↦ gaussianQ (normA d r (h β) - B'))
    (tendsto_gaussianQ_atTop.comp (((tendsto_normA_atTop hr₁ hrd).comp
      (tendsto_scaled_step ⟨c, hc1, hρc⟩)).atTop_add tendsto_const_nhds)) ?_ hsum
  filter_upwards [self_mem_nhdsWithin, hρc] with β (hβ : 0 < β) hρβ m _
  have h1m : 0 < Real.sqrt (1 - ρ β) := Real.sqrt_pos.mpr (by linarith [hρβ.2])
  have hs_le : Real.sqrt (ρ β / (1 - ρ β)) ≤ M := Real.sqrt_le_sqrt (div_le_div₀ (le_max_right c 0)
    (hρβ.2.le.trans (le_max_left c 0)) (sub_pos.mpr hc1) (by linarith [hρβ.2]))
  refine ⟨Finset.prod_nonneg fun _ _ ↦ gaussianQ_nonneg _, ?_⟩
  let j0 : Fin r := ⟨0, by omega⟩
  have harg_ge : normA d r (h β) - B' ≤
      (β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j0) / Real.sqrt (1 - ρ β) := by
    have hge_u : u β ≤ ((⌈u β⌉₊ + m : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right ⌈u β⌉₊ m)
    have h1 := div_le_div_of_nonneg_right (show β * u β - Real.sqrt (ρ β) * w j0 ≤
      β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j0 by nlinarith) h1m.le
    have h2 : (β * u β - Real.sqrt (ρ β) * w j0) / Real.sqrt (1 - ρ β) =
        normA d r (h β) + Real.sqrt (ρ β / (1 - ρ β)) * (a - w j0) := by
      dsimp only [u, h]; rw [normB_apply, Real.sqrt_div hρβ.1 (1 - ρ β)]
      field_simp [hβ.ne', h1m.ne']; ring
    have hab := neg_le_abs (Real.sqrt (ρ β / (1 - ρ β)) * (a - w j0))
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hab
    have hle_B : Real.sqrt (ρ β / (1 - ρ β)) * |a - w j0| ≤ B' :=
      mul_le_mul hs_le (Finset.le_sup' (fun k : Fin r ↦ |a - w k|) (Finset.mem_univ j0))
        (abs_nonneg _) (Real.sqrt_nonneg _)
    linarith
  calc ∏ j : Fin r, gaussianQ
        ((β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β))
      ≤ gaussianQ
          ((β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j0) / Real.sqrt (1 - ρ β)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
        exact mul_le_of_le_one_right (gaussianQ_nonneg _) (prod_le_one_of_nonneg _
          (fun _ _ ↦ gaussianQ_nonneg _) fun _ _ ↦ (gaussianQ_lt_one _).le)
    _ ≤ gaussianQ (normA d r (h β) - B') := antitone_gaussianQ harg_ge

private theorem tendsto_E_strong {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {ρ : ℝ → ℝ} {γ : ℝ} (hρ_bdd : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c)
    (hρ_lim : Tendsto (fun β ↦ ρ β * |Real.log β|) (𝓝[>] 0) (𝓝 γ)) (a : ℝ) (w : Fin r → ℝ) :
    Tendsto (fun β : ℝ ↦ (Nat.choose d r : ℝ)⁻¹ *
      Real.exp (-(r : ℝ) * normA d r (β / Real.sqrt (1 - ρ β)) *
        Real.sqrt (ρ β / (1 - ρ β)) * (a - (r : ℝ)⁻¹ * ∑ j : Fin r, w j) -
        (1 / 2) * (ρ β / (1 - ρ β)) * ∑ j : Fin r, (a - w j) ^ 2))
      (𝓝[>] 0) (𝓝 ((Nat.choose d r : ℝ)⁻¹ *
        Real.exp (-(r : ℝ) * Real.sqrt (2 * (r : ℝ)⁻¹ * γ) *
          (a - (r : ℝ)⁻¹ * ∑ j : Fin r, w j)))) := by
  have ⟨hAρ, hrat0⟩ := tendsto_normA_mul_sqrt_rho hr₁ hrd hρ_bdd hρ_lim
  have h1 := ((tendsto_const_nhds (x := -(r : ℝ))).mul hAρ).mul
    (tendsto_const_nhds (x := a - (r : ℝ)⁻¹ * ∑ j : Fin r, w j))
  have h2 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hrat0).mul
    (tendsto_const_nhds (x := ∑ j : Fin r, (a - w j) ^ 2))
  exact tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
    (by simpa only [mul_zero, zero_mul, sub_zero, mul_assoc] using h1.sub h2))

private theorem tendsto_equiCorr_windows {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {U : Fin d → Ω → ℝ} {P : Measure Ω} {ρ : ℝ → ℝ}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0))
    (hU_meas : ∀ j : Fin d, Measurable (U j))
    (hproc : IsGaussianProcess (Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U) P)
    (hU_mean : ∀ j : Fin d, ∫ ω, U j ω ∂P = 0)
    (hU_cov : ∀ j k : Fin d, cov[U j, U k; P] = if j = k then 1 else 0)
    (hξU_cov : ∀ (i : ℤ) (l k : Fin d), cov[ξ i l, U k; P] = 0)
    (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hρ_bdd : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < ρ β ∧ ρ β < c)
    (u : ℝ → ℝ → ℝ) (hu_pos : ∀ a, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < u a β)
    (f : ℝ → (Fin d → ℝ) → ℝ → ℝ)
    (hrow : ∀ β, ρ β < 1 → ∀ z i t, P.real {ω |
      orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ (fun j _ ↦ z j)) i ω ≤ t} = f β z t)
    (hmeas : ∀ β t, Measurable fun z ↦ f β z t) (hbdd : ∀ β t z, 0 ≤ f β z t ∧ f β z t ≤ 1)
    (L : ℝ → (Fin d → ℝ) → ℝ)
    (hlim : ∀ a z, Tendsto (fun β ↦ ∏ m ∈ Finset.range (⌈u a β + β⁻¹⌉₊ - ⌈u a β⌉₊),
      f β z (β * ((⌈u a β⌉₊ + m : ℕ) : ℝ))) (𝓝[>] 0) (𝓝 (L a z))) (x y : ℝ) :
    let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    Tendsto (fun β ↦ P.real (negWindowEvent β (u x β)
        (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U)))) (𝓝[>] 0) (𝓝 (∫ z, L x z ∂μ)) ∧
    Tendsto (fun β ↦ P.real (posWindowEvent β (u y β)
        (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U)))) (𝓝[>] 0) (𝓝 (∫ z, L y z ∂μ)) ∧
    Tendsto (fun β ↦ P.real (negWindowEvent β (u x β)
          (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U)) ∩
        posWindowEvent β (u y β) (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z, L x z * L y z ∂μ)) := by
  intro μ
  let F : ℝ → ℝ → (Fin d → ℝ) → ℝ := fun a β z ↦
    ∏ m ∈ Finset.range (⌈u a β + β⁻¹⌉₊ - ⌈u a β⌉₊), f β z (β * ((⌈u a β⌉₊ + m : ℕ) : ℝ))
  have hFm : ∀ a β, Measurable (F a β) := fun a β ↦ Finset.measurable_prod _ fun _ _ ↦ hmeas β _
  have hFb : ∀ a β z, 0 ≤ F a β z ∧ F a β z ≤ 1 := fun a β z ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ (hbdd β _ z).1,
     prod_le_one_of_nonneg _ (fun _ _ ↦ (hbdd β _ z).1) fun _ _ ↦ (hbdd β _ z).2⟩
  have h_one : ∀ a, Tendsto (fun β ↦ ∫ z, F a β z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, L a z ∂μ)) := fun a ↦
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun β ↦ (hFm a β).aestronglyMeasurable)
      (Eventually.of_forall fun β ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hFb a β z).1]; exact (hFb a β z).2)
      (integrable_const 1) (Eventually.of_forall fun z ↦ hlim a z)
  have h_both : Tendsto (fun β ↦ ∫ z, F x β z * F y β z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, L x z * L y z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun β ↦ ((hFm x β).mul (hFm y β)).aestronglyMeasurable)
      (Eventually.of_forall fun β ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hFb x β z).1 (hFb y β z).1)]
        exact (mul_le_of_le_one_right (hFb x β z).1 (hFb y β z).2).trans (hFb x β z).2)
      (integrable_const 1) (Eventually.of_forall fun z ↦ (hlim x z).mul (hlim y z))
  rcases hρ_bdd with ⟨c, hc1, hρc⟩
  have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      P.real (negWindowEvent β (u x β) (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U))) =
        ∫ z, F x β z ∂μ ∧
      P.real (posWindowEvent β (u y β) (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U))) =
        ∫ z, F y β z ∂μ ∧
      P.real (negWindowEvent β (u x β) (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U)) ∩
        posWindowEvent β (u y β) (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U))) =
        ∫ z, F x β z * F y β z ∂μ := by
    filter_upwards [self_mem_nhdsWithin, hρc, hu_pos x, hu_pos y] with β hβ hρβ hux huy
    have ⟨hfn, hfp, hdisj, hneg, hpos, hinter⟩ :=
      window_finsets_spec hβ hux huy (orderStatSeq hr₁ hrd (equiCorrArray (ρ β) ξ U))
    have hr := hrow β (hρβ.2.trans hc1)
    refine ⟨?_, ?_, ?_⟩
    · rw [hneg, equiCorrArray_finset_prob_eq_integral hξ hU_meas hproc hU_mean hU_cov hξU_cov]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Finset.prod_image fun a _ b _ h ↦ hfn h]
      exact Finset.prod_congr rfl fun m _ ↦ by
        rw [hr]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
    · rw [hpos, equiCorrArray_finset_prob_eq_integral hξ hU_meas hproc hU_mean hU_cov hξU_cov]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Finset.prod_image fun a _ b _ h ↦ hfp h]
      exact Finset.prod_congr rfl fun m _ ↦ by
        rw [hr]; simp only [Int.natAbs_natCast]
    · rw [hinter, equiCorrArray_finset_prob_eq_integral hξ hU_meas hproc hU_mean hU_cov hξU_cov]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Finset.prod_union hdisj, Finset.prod_image fun a _ b _ h ↦ hfn h,
        Finset.prod_image fun a _ b _ h ↦ hfp h]
      congr 1 <;> exact Finset.prod_congr rfl fun m _ ↦ by
        rw [hr]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
  exact ⟨(h_one x).congr' (hev.mono fun _ h ↦ h.1.symm),
    (h_one y).congr' (hev.mono fun _ h ↦ h.2.1.symm),
    h_both.congr' (hev.mono fun _ h ↦ h.2.2.symm)⟩

section Lemma33

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {ξ : ℤ → Fin d → Ω → ℝ} {U : Fin d → Ω → ℝ} {P : Measure Ω} {ρ : ℝ → ℝ} {γ : ℝ}
  (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0))
  (hU_meas : ∀ j : Fin d, Measurable (U j))
  (hproc : IsGaussianProcess (Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U) P)
  (hU_mean : ∀ j : Fin d, ∫ ω, U j ω ∂P = 0)
  (hU_cov : ∀ j k : Fin d, cov[U j, U k; P] = if j = k then 1 else 0)
  (hξU_cov : ∀ (i : ℤ) (l k : Fin d), cov[ξ i l, U k; P] = 0)
  (hd : 1 ≤ d)
  (hρ_bdd : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < ρ β ∧ ρ β < c)
  (hρ_lim : Tendsto (fun β ↦ ρ β * |Real.log β|) (𝓝[>] 0) (𝓝 γ))

include hξ hU_meas hproc hU_mean hU_cov hξU_cov hd hρ_bdd hρ_lim

private theorem lemma_3_3_part1_all (x y : ℝ) :
    let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    let L : ℝ → (Fin d → ℝ) → ℝ := fun a z ↦
      Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp (-Real.sqrt (2 * γ) * (a - z j)))
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongOne d β (ρ β) x)
        (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U)))) (𝓝[>] 0) (𝓝 (∫ z, L x z ∂μ)) ∧
    Tendsto (fun β ↦ P.real (posWindowEvent β (normUStrongOne d β (ρ β) y)
        (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U)))) (𝓝[>] 0) (𝓝 (∫ z, L y z ∂μ)) ∧
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongOne d β (ρ β) x)
          (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U)) ∩
        posWindowEvent β (normUStrongOne d β (ρ β) y)
          (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z, L x z * L y z ∂μ)) := by
  have hρ0 : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c :=
    hρ_bdd.imp fun _ ⟨hc, h⟩ ↦ ⟨hc, h.mono fun _ hβ ↦ ⟨hβ.1.le, hβ.2⟩⟩
  refine tendsto_equiCorr_windows hξ hU_meas hproc hU_mean hU_cov hξU_cov (le_refl 1) hd hρ_bdd
    (fun a β ↦ normUStrongOne d β (ρ β) a)
    (fun a ↦ (tendsto_strong_u_pos le_rfl hd hρ0 a).mono fun _ h ↦ by
      simpa only [normUStrongOne_apply] using h)
    (fun β z t ↦ ∏ j : Fin d, (1 - gaussianQ ((t - Real.sqrt (ρ β) * z j) / Real.sqrt (1 - ρ β))))
    (fun _ h1 ↦ probReal_equiCorr_row_one hξ hd h1)
    (fun _ _ ↦ Finset.measurable_prod _ fun j _ ↦ measurable_const.sub
      (continuous_gaussianQ.measurable.comp
        ((measurable_const.sub (measurable_const.mul (measurable_pi_apply j))).div_const _)))
    (fun _ _ _ ↦ ⟨Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (gaussianQ_lt_one _).le,
      prod_le_one_of_nonneg _ (fun _ _ ↦ sub_nonneg.mpr (gaussianQ_lt_one _).le) fun _ _ ↦
        sub_le_self _ (gaussianQ_nonneg _)⟩)
    (fun a z ↦ Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp (-Real.sqrt (2 * γ) * (a - z j))))
    (fun a z ↦ ?_) x y
  have hprod := tendsto_finset_prod' Finset.univ fun j _ ↦ by
    have hE := tendsto_E_strong (d := d) (r := 1) le_rfl hd hρ0 hρ_lim a (fun _ : Fin 1 ↦ z j)
    simpa [normUStrongOne_apply, Nat.choose_one_right] using
      tendsto_window_prod_one_sub_of_E (d := d) (r := 1) le_rfl hd hρ0 a (fun _ : Fin 1 ↦ z j) hE
  have hrhs :
      (∏ j : Fin d, Real.exp
          (-((d : ℝ)⁻¹ * Real.exp (-(Real.sqrt 2 * Real.sqrt γ * (a - z j)))))) =
      Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp (-Real.sqrt (2 * γ) * (a - z j))) := by
    rw [← Real.exp_sum, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.sqrt_mul two_pos.le]; ring
  rw [hrhs] at hprod
  refine hprod.congr fun β ↦ ?_
  rw [Finset.prod_comm]
  simp only [normUStrongOne_apply, normB_apply, Nat.cast_add]

private theorem lemma_3_3_part2_all (x y : ℝ) :
    let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    let L : ℝ → (Fin d → ℝ) → ℝ := fun a z ↦
      Real.exp (-Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (a - ∑ j : Fin d, z j)))
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongFull d β (ρ β) x)
        (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U)))) (𝓝[>] 0) (𝓝 (∫ z, L x z ∂μ)) ∧
    Tendsto (fun β ↦ P.real (posWindowEvent β (normUStrongFull d β (ρ β) y)
        (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U)))) (𝓝[>] 0) (𝓝 (∫ z, L y z ∂μ)) ∧
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongFull d β (ρ β) x)
          (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U)) ∩
        posWindowEvent β (normUStrongFull d β (ρ β) y)
          (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z, L x z * L y z ∂μ)) := by
  have hρ0 : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c :=
    hρ_bdd.imp fun _ ⟨hc, h⟩ ↦ ⟨hc, h.mono fun _ hβ ↦ ⟨hβ.1.le, hβ.2⟩⟩
  refine tendsto_equiCorr_windows hξ hU_meas hproc hU_mean hU_cov hξU_cov hd le_rfl hρ_bdd
    (fun a β ↦ normUStrongFull d β (ρ β) a)
    (fun a ↦ (tendsto_strong_u_pos hd le_rfl hρ0 ((d : ℝ)⁻¹ * a)).mono fun _ h ↦ by
      simpa only [normUStrongFull_apply, mul_assoc] using h)
    (fun β z t ↦ 1 - ∏ j : Fin d, gaussianQ ((t - Real.sqrt (ρ β) * z j) / Real.sqrt (1 - ρ β)))
    (fun _ h1 ↦ probReal_equiCorr_row_full hξ hd h1)
    (fun _ _ ↦ measurable_const.sub (Finset.measurable_prod _ fun j _ ↦
      continuous_gaussianQ.measurable.comp
        ((measurable_const.sub (measurable_const.mul (measurable_pi_apply j))).div_const _)))
    (fun _ _ _ ↦ ⟨sub_nonneg.mpr (prod_le_one_of_nonneg _ (fun _ _ ↦ gaussianQ_nonneg _)
        fun _ _ ↦ (gaussianQ_lt_one _).le),
      sub_le_self _ (Finset.prod_nonneg fun _ _ ↦ gaussianQ_nonneg _)⟩)
    (fun a z ↦ Real.exp (-Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (a - ∑ j : Fin d, z j))))
    (fun a z ↦ ?_) x y
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hE := tendsto_E_strong (d := d) (r := d) hd le_rfl hρ0 hρ_lim ((d : ℝ)⁻¹ * a) z
  have hw := tendsto_window_prod_one_sub_of_E (d := d) (r := d) hd le_rfl hρ0 ((d : ℝ)⁻¹ * a) z hE
  have hlim_eq : (Nat.choose d d : ℝ)⁻¹ * Real.exp (-(d : ℝ) * Real.sqrt (2 * (d : ℝ)⁻¹ * γ) *
      ((d : ℝ)⁻¹ * a - (d : ℝ)⁻¹ * ∑ j : Fin d, z j)) =
      Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (a - ∑ j : Fin d, z j)) := by
    rw [Nat.choose_self, Nat.cast_one, inv_one, one_mul]; congr 1; field_simp [hd_ne]
  rw [hlim_eq] at hw; exact hw.congr fun _ ↦ by simp only [normUStrongFull_apply, mul_assoc]

/-- Negative-window marginal limit for the maximum (`r = 1`) of an equicorrelated Gaussian array
in the strong-dependence regime `ρ β * |log β| → γ > 0`. -/
theorem lemma_3_3_part1_neg (x : ℝ) :
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongOne d β (ρ β) x)
        (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp (-Real.sqrt (2 * γ) * (x - z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) :=
  (lemma_3_3_part1_all hξ hU_meas hproc hU_mean hU_cov hξU_cov hd hρ_bdd hρ_lim x 0).1

/-- Positive-window marginal limit for the maximum (`r = 1`) of an equicorrelated Gaussian array
in the strong-dependence regime `ρ β * |log β| → γ`. -/
theorem lemma_3_3_part1_pos (y : ℝ) :
    Tendsto (fun β ↦ P.real (posWindowEvent β (normUStrongOne d β (ρ β) y)
        (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp (-Real.sqrt (2 * γ) * (y - z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) :=
  (lemma_3_3_part1_all hξ hU_meas hproc hU_mean hU_cov hξU_cov hd hρ_bdd hρ_lim 0 y).2.1

/-- Joint finite-window limit for the maximum (`r = 1`) of an equicorrelated Gaussian array under
`ρ β * |log β| → γ`. -/
theorem lemma_3_3_part1 (x y : ℝ) :
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongOne d β (ρ β) x)
          (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U)) ∩
        posWindowEvent β (normUStrongOne d β (ρ β) y)
          (orderStatSeq (le_refl 1) hd (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d,
          (Real.exp (-Real.sqrt (2 * γ) * (x - z j)) + Real.exp (-Real.sqrt (2 * γ) * (y - z j))))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  have h := (lemma_3_3_part1_all hξ hU_meas hproc hU_mean hU_cov hξU_cov hd hρ_bdd hρ_lim
    x y).2.2
  convert h using 2
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [← Real.exp_add]; congr 1; rw [Finset.sum_add_distrib]; ring)

/-- Negative-window marginal limit for the minimum (`r = d`) of an equicorrelated Gaussian array
with the repaired negative exponent sign. -/
theorem lemma_3_3_part2_neg (x : ℝ) :
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongFull d β (ρ β) x)
        (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (x - ∑ j : Fin d, z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) :=
  (lemma_3_3_part2_all hξ hU_meas hproc hU_mean hU_cov hξU_cov hd hρ_bdd hρ_lim x 0).1

/-- Positive-window marginal limit for the minimum (`r = d`) of an equicorrelated Gaussian array
with the repaired negative exponent sign. -/
theorem lemma_3_3_part2_pos (y : ℝ) :
    Tendsto (fun β ↦ P.real (posWindowEvent β (normUStrongFull d β (ρ β) y)
        (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (y - ∑ j : Fin d, z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) :=
  (lemma_3_3_part2_all hξ hU_meas hproc hU_mean hU_cov hξU_cov hd hρ_bdd hρ_lim 0 y).2.1

/-- Joint finite-window limit for the minimum (`r = d`) of an equicorrelated Gaussian array under
`ρ β * |log β| → γ` with the repaired negative exponent sign. -/
theorem lemma_3_3_part2 (x y : ℝ) :
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongFull d β (ρ β) x)
          (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U)) ∩
        posWindowEvent β (normUStrongFull d β (ρ β) y)
          (orderStatSeq hd le_rfl (equiCorrArray (ρ β) ξ U))))
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-(Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (x - ∑ j : Fin d, z j)) +
          Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (y - ∑ j : Fin d, z j))))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  have h := (lemma_3_3_part2_all hξ hU_meas hproc hU_mean hU_cov hξU_cov hd hρ_bdd hρ_lim
    x y).2.2
  convert h using 2
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [← Real.exp_add, ← neg_add])

end Lemma33

/-- Counterexample to the literal positive-sign exponent in the `r = d` finite-window limit:
at `d = 1`, `γ = 1 / 2`, `x = 1`, `y = 1`, the literal RHS is strictly smaller than the true
limit, and a concrete equicorrelated Gaussian array fails to converge to the literal RHS. -/
theorem lemma_3_3_part2_literal_counterexample :
    (∫ z : Fin 1 → ℝ, Real.exp (-(Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)) + Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)))) ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) <
      (∫ z : Fin 1 → ℝ, Real.exp (-(Real.exp (-Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)) + Real.exp (-Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)))) ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : ℤ → Fin 1 → Ω → ℝ) (U : Fin 1 → Ω → ℝ) (ρ : ℝ → ℝ),
      IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0) ∧
      (∀ j : Fin 1, Measurable (U j)) ∧
      IsGaussianProcess (Sum.elim (fun p : ℤ × Fin 1 ↦ ξ p.1 p.2) U) P ∧
      (∀ j : Fin 1, ∫ ω, U j ω ∂P = 0) ∧
      (∀ j k : Fin 1, cov[U j, U k; P] = if j = k then 1 else 0) ∧
      (∀ (i : ℤ) (l k : Fin 1), cov[ξ i l, U k; P] = 0) ∧
      (∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < ρ β ∧ ρ β < c) ∧
      Tendsto (fun β ↦ ρ β * |Real.log β|) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      ¬ Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongFull 1 β (ρ β) 1)
            (orderStatSeq le_rfl le_rfl (equiCorrArray (ρ β) ξ U)) ∩
          posWindowEvent β (normUStrongFull 1 β (ρ β) 1)
            (orderStatSeq le_rfl le_rfl (equiCorrArray (ρ β) ξ U))))
        (𝓝[>] 0) (𝓝 (∫ z : Fin 1 → ℝ, Real.exp (-(Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
          (1 - ∑ j : Fin 1, z j)) + Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
          (1 - ∑ j : Fin 1, z j)))) ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1))) := by
  have hsqrt1 : Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) = 1 := by norm_num
  have hlt : (∫ z : Fin 1 → ℝ, Real.exp (-(Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)) + Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)))) ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) <
      (∫ z : Fin 1 → ℝ, Real.exp (-(Real.exp (-Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)) + Real.exp (-Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
        (1 - ∑ j : Fin 1, z j)))) ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) := by
    let μ1 : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let g₁ : ℝ → ℝ := fun u ↦ Real.exp (-2 * Real.exp (u + 1))
    let g₂ : ℝ → ℝ := fun u ↦ Real.exp (-2 * Real.exp (u - 1))
    have hc_base : Continuous fun u : ℝ ↦ Real.exp (-2 * Real.exp (1 - u)) := by fun_prop
    have heval := (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)).map_eq
    have hneg : (gaussianReal 0 1).map (fun u : ℝ ↦ -u) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have hlhs : (∫ z : Fin 1 → ℝ, Real.exp (-(Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
          (1 - ∑ j : Fin 1, z j)) + Real.exp (Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
          (1 - ∑ j : Fin 1, z j)))) ∂μ1) = ∫ u : ℝ, g₁ u ∂(gaussianReal 0 1) := by
      have h1 : (∫ u : ℝ, Real.exp (-2 * Real.exp (1 - u)) ∂(gaussianReal 0 1)) =
          ∫ z : Fin 1 → ℝ, Real.exp (-2 * Real.exp (1 - z 0)) ∂μ1 := by
        rw [← heval, integral_map (measurable_pi_apply 0).aemeasurable
          hc_base.aestronglyMeasurable]
      have h2 : (∫ u : ℝ, Real.exp (-2 * Real.exp (1 - u)) ∂(gaussianReal 0 1)) =
          ∫ u : ℝ, g₁ u ∂(gaussianReal 0 1) := by
        conv_lhs => rw [← hneg]
        rw [integral_map measurable_neg.aemeasurable hc_base.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only [g₁]; rw [show 1 - -u = u + 1 by ring])
      rw [← h2, h1]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [hsqrt1, Fin.sum_univ_one, one_mul]; congr 1; ring)
    have hrhs : (∫ z : Fin 1 → ℝ, Real.exp (-(Real.exp (-Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
          (1 - ∑ j : Fin 1, z j)) + Real.exp (-Real.sqrt (2 * (1 : ℝ)⁻¹ * (1 / 2)) *
          (1 - ∑ j : Fin 1, z j)))) ∂μ1) = ∫ u : ℝ, g₂ u ∂(gaussianReal 0 1) := by
      have h1 : (∫ u : ℝ, g₂ u ∂(gaussianReal 0 1)) = ∫ z : Fin 1 → ℝ, g₂ (z 0) ∂μ1 := by
        rw [← heval, integral_map (measurable_pi_apply 0).aemeasurable
          (by fun_prop : Continuous g₂).aestronglyMeasurable]
      rw [h1]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [g₂, hsqrt1, Fin.sum_univ_one]; congr 1
        rw [show -(1 : ℝ) * (1 - z 0) = z 0 - 1 by ring]; ring)
    rw [hlhs, hrhs]
    have hg : ∀ c : ℝ, Integrable (fun u ↦ Real.exp (-2 * Real.exp (u + c))) (gaussianReal 0 1) :=
      fun c ↦ Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          linarith [Real.exp_pos (u + c)])
    have hg1 : Integrable g₁ (gaussianReal 0 1) := hg 1
    have hg2 : Integrable g₂ (gaussianReal 0 1) := by
      simpa only [g₂, sub_eq_add_neg] using hg (-1)
    have hpos : 0 < ∫ u : ℝ, (g₂ u - g₁ u) ∂(gaussianReal 0 1) := by
      rw [integral_pos_iff_support_of_nonneg (fun u ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr
        (by linarith [Real.exp_lt_exp.mpr (show u - 1 < u + 1 by linarith)]))) (hg2.sub hg1)]
      have hsupp : Function.support (fun u ↦ g₂ u - g₁ u) = Set.univ := by
        ext u; simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (sub_pos.mpr (Real.exp_lt_exp.mpr
          (by linarith [Real.exp_lt_exp.mpr (show u - 1 < u + 1 by linarith)]))).ne'
      rw [hsupp, measure_univ]; exact zero_lt_one
    linarith [integral_sub hg2 hg1]
  refine ⟨hlt, ?_⟩
  rcases exists_iid_gaussian_array_with_common 1 with
    ⟨Ω, mΩ, P, ξ, U, hξ, hUm, hproc, hUmean, hUcov, hξU⟩
  have hρ_bdd : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < normRho (1 / 2) β ∧ normRho (1 / 2) β < c :=
    ⟨1 / 2, by norm_num, by
      filter_upwards [eventually_log_inv_eq_abs_log, tendsto_log_inv_nhdsGT'.eventually_gt_atTop 1]
        with β hL hL1
      rw [normRho_apply, ← hL]
      exact ⟨div_pos (by norm_num) (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩⟩
  have hρ_lim : Tendsto (fun β ↦ normRho (1 / 2) β * |Real.log β|) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_normRho_mul_abs_log (1 / 2)
  have htrue := lemma_3_3_part2 (d := 1) (γ := 1 / 2) hξ hUm hproc hUmean hUcov hξU le_rfl
    hρ_bdd hρ_lim 1 1
  simp only [Nat.cast_one] at htrue
  exact ⟨Ω, mΩ, P, ξ, U, normRho (1 / 2), hξ, hUm, hproc, hUmean, hUcov, hξU, hρ_bdd, hρ_lim,
    fun hlit ↦ hlt.ne (tendsto_nhds_unique hlit htrue)⟩

/-! ### 3. Lemma 3.4: Finite-Window Truncation for Stationary Gaussian Order Statistics -/

private theorem tendsto_window_tail_error {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (a : ℝ) :
    let u : ℝ → ℝ := fun β ↦ (normB d r β (normRho γ β) + Real.sqrt (normRho γ β) * a) * β⁻¹
    Tendsto (fun β ↦ P.real {ω | β * u β < orderStatSeq hr₁ hrd X 0 ω} +
      ∑' k : ℕ, P.real {ω | β * ((⌈u β + β⁻¹⌉₊ + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd X 0 ω})
      (𝓝[>] 0) (𝓝 0) := by
  intro u
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₁
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  let h : ℝ → ℝ := fun β ↦ β / Real.sqrt (1 - normRho γ β)
  have hρ_bdd := normRho_bdd_half hγ
  have hh_nhds : Tendsto h (𝓝[>] 0) (𝓝[>] 0) := tendsto_scaled_step hρ_bdd
  have hA_top : Tendsto (fun β ↦ normA d r (h β)) (𝓝[>] 0) atTop :=
    (tendsto_normA_atTop hr₁ hrd).comp hh_nhds
  have hρ_lim : Tendsto (fun β ↦ normRho γ β * |Real.log β|) (𝓝[>] 0) (𝓝 γ) :=
    tendsto_normRho_mul_abs_log γ
  have hρ_zero : Tendsto (normRho γ) (𝓝[>] 0) (𝓝 0) :=
    ((tendsto_const_nhds (x := γ)).div_atTop tendsto_log_inv_nhdsGT').congr'
      (eventually_log_inv_eq_abs_log.mono fun β hL ↦ by rw [normRho_apply, hL])
  have h1m_lim : Tendsto (fun β ↦ Real.sqrt (1 - normRho γ β)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun β ↦ 1 - normRho γ β) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_zero
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hrem_zero : Tendsto (fun β ↦ Real.sqrt (normRho γ β) * a) (𝓝[>] 0) (𝓝 0) := by
    have hs0 : Tendsto (fun β ↦ Real.sqrt (normRho γ β)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hρ_zero
    simpa only [zero_mul] using hs0.mul (tendsto_const_nhds (x := a))
  have hβu_top : Tendsto (fun β ↦ β * u β) (𝓝[>] 0) atTop :=
    ((Filter.Tendsto.pos_mul_atTop zero_lt_one h1m_lim hA_top).atTop_add hrem_zero).congr' (by
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      dsimp only [Function.comp_def, u, h]; rw [normB_apply]; field_simp [hβ.ne'])
  have hbd_zero : Tendsto (fun β ↦ P.real {ω | β * u β < orderStatSeq hr₁ hrd X 0 ω})
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [Function.comp_def, zero_pow (by omega : r ≠ 0), mul_zero] using
        (tendsto_const_nhds (x := (Nat.choose d r : ℝ))).mul
          ((tendsto_gaussianQ_atTop.comp hβu_top).pow r))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun β ↦
        measureReal_orderStatSeq_gt_le_choose_mul hX hr₁ hrd 0 (β * u β))
  let C : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2) * (r : ℝ)⁻¹
  have hC_pos : 0 < C := by positivity
  let K : ℝ := (Nat.choose d r : ℝ) * 2 * (Real.exp (γ + (r : ℝ) / 2) * (4 / C)) *
    ((4 / (r : ℝ)) ^ (r + 1))
  have hup_lim : Tendsto (fun β : ℝ ↦ K * ((((r : ℝ) / 4) * normA d r (h β)) ^ (r + 1) *
      Real.exp (-(((r : ℝ) / 4) * normA d r (h β))))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (r + 1)).comp
        (Tendsto.const_mul_atTop (by positivity) hA_top))
  have hpref : Tendsto (fun β ↦ C * (h β)⁻¹ * (normA d r (h β)) ^ (-((r : ℝ) + 1)) *
      Real.exp (-(r : ℝ) / 2 * (normA d r (h β)) ^ 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_normA_prefactor hr₁ hrd hh_nhds
  have hAρ_sq :
      Tendsto (fun β ↦ (normA d r (h β) * Real.sqrt (normRho γ β / (1 - normRho γ β))) ^ 2)
      (𝓝[>] 0) (𝓝 (2 * (r : ℝ)⁻¹ * γ)) := by
    simpa only [Real.sq_sqrt (show 0 ≤ 2 * (r : ℝ)⁻¹ * γ by positivity)] using
      (tendsto_normA_mul_sqrt_rho hr₁ hrd hρ_bdd hρ_lim).1.pow 2
  have htail_zero : Tendsto (fun β ↦
      ∑' k : ℕ, P.real {ω | β * ((⌈u β + β⁻¹⌉₊ + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd X 0 ω})
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ measureReal_nonneg) ?_
    rcases hρ_bdd with ⟨c, hc1, hρc⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hρc, hA_top.eventually_gt_atTop 0,
      hβu_top.eventually_gt_atTop 1,
      h1m_lim.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
      hrem_zero.eventually (Ioi_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)),
      hpref.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      hAρ_sq.eventually (Iio_mem_nhds (show 2 * (r : ℝ)⁻¹ * γ < 2 * (r : ℝ)⁻¹ * γ + 1 by linarith))]
      with β hβ hρβ hAp hβu1 h1m_half hrem_gt hpref2 hAρ2
    have hβ_pos : 0 < β := hβ.1
    set ρβ : ℝ := normRho γ β; set A : ℝ := normA d r (h β); set t₁ : ℝ := β * u β + 1
    have h1m_pos : 0 < 1 - ρβ := by linarith [hρβ.2]
    have hs_pos : 0 < Real.sqrt (1 - ρβ) := Real.sqrt_pos.mpr h1m_pos
    have hh_pos : 0 < h β := div_pos hβ_pos hs_pos
    have ht₁_gt1 : 1 < t₁ := by linarith
    have ht₁_pos : 0 < t₁ := by linarith
    have hterm_le : ∀ k : ℕ, P.real {ω | β * ((⌈u β + β⁻¹⌉₊ + k : ℕ) : ℝ) <
        orderStatSeq hr₁ hrd X 0 ω} ≤
        (Nat.choose d r : ℝ) * (((t₁ / β + (k : ℝ)) * β) ^ (-(0 : ℝ)) *
          Real.exp (-((r : ℝ) / 2) * ((t₁ / β + (k : ℝ)) * β) ^ 2)) := fun k ↦ by
      have harg : (t₁ / β + (k : ℝ)) * β = t₁ + (k : ℝ) * β := by field_simp [hβ_pos.ne']
      have hge : t₁ + (k : ℝ) * β ≤ β * ((⌈u β + β⁻¹⌉₊ + k : ℕ) : ℝ) := by
        have h1 : β * (u β + β⁻¹) = t₁ := by dsimp only [t₁]; field_simp [hβ_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left (Nat.le_ceil (u β + β⁻¹)) hβ_pos.le
        push_cast; linarith
      refine (measureReal_orderStatSeq_gt_le_choose_mul hX hr₁ hrd 0 _).trans
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have hq : gaussianQ (β * ((⌈u β + β⁻¹⌉₊ + k : ℕ) : ℝ)) ≤
          Real.exp (-(t₁ + (k : ℝ) * β) ^ 2 / 2) :=
        (antitone_gaussianQ hge).trans
          ((gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity)).trans
            (by linarith [Real.exp_nonneg (-(t₁ + (k : ℝ) * β) ^ 2 / 2)]))
      calc (gaussianQ (β * ((⌈u β + β⁻¹⌉₊ + k : ℕ) : ℝ))) ^ r
          ≤ (Real.exp (-(t₁ + (k : ℝ) * β) ^ 2 / 2)) ^ r :=
            pow_le_pow_left₀ (gaussianQ_nonneg _) hq r
        _ = _ := by rw [← Real.exp_nat_mul, harg, neg_zero, Real.rpow_zero, one_mul]; congr 1; ring
    have hsumm : Summable (fun k : ℕ ↦ (Nat.choose d r : ℝ) *
        (((t₁ / β + (k : ℝ)) * β) ^ (-(0 : ℝ)) *
          Real.exp (-((r : ℝ) / 2) * ((t₁ / β + (k : ℝ)) * β) ^ 2))) :=
      ((summable_pow_exp_step hβ_pos (c := (r : ℝ) / 2) (p := 0) (by positivity) le_rfl
        ht₁_pos).mul_left (Nat.choose d r : ℝ)).congr fun k ↦ by
        rw [add_mul, div_mul_cancel₀ _ hβ_pos.ne']
    have htsum_le :=
      (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm_le hsumm).tsum_le_tsum
        hterm_le hsumm
    rw [tsum_mul_left] at htsum_le
    have hbound := tsum_pow_exp_neg_sq_le hβ_pos (c := (r : ℝ) / 2) (p := 0) (u := t₁ / β)
      (by positivity) le_rfl (div_pos ht₁_pos hβ_pos)
    simp only [div_mul_cancel₀ _ hβ_pos.ne', neg_zero, Real.rpow_zero, one_mul] at htsum_le hbound
    have hfac_le : 1 + (2 * ((r : ℝ) / 2) * (t₁ / β) * β ^ 2)⁻¹ ≤ 2 * β⁻¹ := by
      have hden : β ≤ 2 * ((r : ℝ) / 2) * (t₁ / β) * β ^ 2 := by
        rw [show 2 * ((r : ℝ) / 2) * (t₁ / β) * β ^ 2 = (r : ℝ) * t₁ * β by field_simp [hβ_pos.ne']]
        exact (one_mul β).symm.trans_le
          (mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hr_ge1 ht₁_gt1.le) hβ_pos.le)
      linarith [inv_anti₀ hβ_pos hden, (one_le_inv₀ hβ_pos).mpr hβ.2.le]
    have hinv_le : β⁻¹ ≤ 2 * (h β)⁻¹ := by
      have h1 : (h β)⁻¹ = Real.sqrt (1 - ρβ) * β⁻¹ := by
        dsimp only [h]; rw [inv_div, div_eq_mul_inv]
      nlinarith [inv_pos.mpr hβ_pos]
    have hpref_le : (h β)⁻¹ * Real.exp (-((r : ℝ) / 2) * A ^ 2) ≤ (2 / C) * A ^ (r + 1) := by
      have hpow : A ^ (-((r : ℝ) + 1)) = (A ^ (r + 1))⁻¹ := by
        rw [Real.rpow_neg hAp.le, show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hpow, show -(r : ℝ) / 2 = -((r : ℝ) / 2) by ring] at hpref2
      have h1 : C * (h β)⁻¹ * Real.exp (-((r : ℝ) / 2) * A ^ 2) ≤ 2 * A ^ (r + 1) := by
        have hpos_p : 0 < A ^ (r + 1) := pow_pos hAp (r + 1)
        have h2 := (mul_lt_mul_of_pos_right hpref2 hpos_p).le
        have h3 : C * (h β)⁻¹ * (A ^ (r + 1))⁻¹ * Real.exp (-((r : ℝ) / 2) * A ^ 2) * A ^ (r + 1) =
            C * (h β)⁻¹ * Real.exp (-((r : ℝ) / 2) * A ^ 2) := by field_simp [hpos_p.ne']
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀' hC_pos]; linarith
    have hρA_le : ((r : ℝ) / 2) * ρβ * A ^ 2 ≤ γ + (r : ℝ) / 2 := by
      have hsq_eq : (A * Real.sqrt (ρβ / (1 - ρβ))) ^ 2 = A ^ 2 * (ρβ / (1 - ρβ)) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hρβ.1 h1m_pos.le)]
      have hprod_eq : ρβ * A ^ 2 = (1 - ρβ) * (A * Real.sqrt (ρβ / (1 - ρβ))) ^ 2 := by
        rw [hsq_eq]; field_simp [h1m_pos.ne']
      have h1 : ρβ * A ^ 2 ≤ 2 * (r : ℝ)⁻¹ * γ + 1 := by
        rw [hprod_eq]
        exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith [hρβ.1])).trans hAρ2.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (r : ℝ) / 2 by positivity)
      rw [show (r : ℝ) / 2 * (2 * (r : ℝ)⁻¹ * γ + 1) = γ + (r : ℝ) / 2 by
        field_simp [hr_pos.ne']] at h2
      linarith
    have ht₁_sq : (1 - ρβ) * A ^ 2 + (1 / 2) * A ≤ t₁ ^ 2 := by
      have ht₁_eq : t₁ = Real.sqrt (1 - ρβ) * A + (1 + Real.sqrt ρβ * a) := by
        dsimp only [t₁, u, A, h]; rw [normB_apply]; field_simp [hβ_pos.ne']; ring
      have hsq : (Real.sqrt (1 - ρβ) * A) ^ 2 = (1 - ρβ) * A ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1m_pos.le]
      have h1 : (1 / 2 : ℝ) * A ≤ Real.sqrt (1 - ρβ) * A :=
        mul_le_mul_of_nonneg_right h1m_half.le hAp.le
      have h2 : (1 / 4 : ℝ) * A ≤ Real.sqrt (1 - ρβ) * A * (1 + Real.sqrt ρβ * a) := by
        have := mul_le_mul h1 (show (1 / 2 : ℝ) ≤ 1 + Real.sqrt ρβ * a by linarith)
          (by norm_num) (mul_nonneg hs_pos.le hAp.le)
        linarith
      rw [ht₁_eq, add_sq, hsq]; linarith [sq_nonneg (1 + Real.sqrt ρβ * a)]
    have hexp_le : β⁻¹ * Real.exp (-((r : ℝ) / 2) * t₁ ^ 2) ≤
        Real.exp (γ + (r : ℝ) / 2) * (4 / C) * (A ^ (r + 1) * Real.exp (-(((r : ℝ) / 4) * A))) := by
      have harg_le : -((r : ℝ) / 2) * t₁ ^ 2 ≤
          (γ + (r : ℝ) / 2) + -((r : ℝ) / 2) * A ^ 2 + -(((r : ℝ) / 4) * A) := by
        have := mul_le_mul_of_nonneg_left ht₁_sq (show 0 ≤ (r : ℝ) / 2 by positivity)
        linarith
      calc β⁻¹ * Real.exp (-((r : ℝ) / 2) * t₁ ^ 2)
          ≤ (2 * (h β)⁻¹) * Real.exp ((γ + (r : ℝ) / 2) + -((r : ℝ) / 2) * A ^ 2 +
              -(((r : ℝ) / 4) * A)) :=
            mul_le_mul hinv_le (Real.exp_le_exp.mpr harg_le) (Real.exp_nonneg _) (by positivity)
        _ = Real.exp (γ + (r : ℝ) / 2) * (2 * ((h β)⁻¹ * Real.exp (-((r : ℝ) / 2) * A ^ 2))) *
              Real.exp (-(((r : ℝ) / 4) * A)) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (γ + (r : ℝ) / 2) * (2 * ((2 / C) * A ^ (r + 1))) *
              Real.exp (-(((r : ℝ) / 4) * A)) := by gcongr
        _ = _ := by ring
    have hpow_rew : A ^ (r + 1) = (4 / (r : ℝ)) ^ (r + 1) * (((r : ℝ) / 4) * A) ^ (r + 1) := by
      rw [← mul_pow]; congr 1; field_simp [hr_pos.ne']
    calc ∑' k : ℕ, P.real {ω | β * ((⌈u β + β⁻¹⌉₊ + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd X 0 ω}
        ≤ (Nat.choose d r : ℝ) * (Real.exp (-((r : ℝ) / 2) * t₁ ^ 2) *
            (1 + (2 * ((r : ℝ) / 2) * (t₁ / β) * β ^ 2)⁻¹)) :=
          htsum_le.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))
      _ ≤ (Nat.choose d r : ℝ) * (Real.exp (-((r : ℝ) / 2) * t₁ ^ 2) * (2 * β⁻¹)) := by gcongr
      _ = (Nat.choose d r : ℝ) * 2 * (β⁻¹ * Real.exp (-((r : ℝ) / 2) * t₁ ^ 2)) := by ring
      _ ≤ (Nat.choose d r : ℝ) * 2 * (Real.exp (γ + (r : ℝ) / 2) * (4 / C) *
            (A ^ (r + 1) * Real.exp (-(((r : ℝ) / 4) * A)))) := by gcongr
      _ = _ := by rw [hpow_rew]; dsimp only [K]; ring
  simpa only [add_zero] using hbd_zero.add htail_zero

private theorem abs_sub_probReal_le_symmDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |P.real A - P.real B| ≤ P.real (A \ B) + P.real (B \ A) := by
  have h1 : P.real A = P.real (A ∩ B) + P.real (A \ B) := by
    rw [← measureReal_union
      (Set.disjoint_of_subset_left Set.inter_subset_right disjoint_sdiff_self_right)
      (hA.diff hB), Set.inter_union_sdiff]
  have h2 : P.real B = P.real (A ∩ B) + P.real (B \ A) := by
    rw [← measureReal_union
      (Set.disjoint_of_subset_left Set.inter_subset_left disjoint_sdiff_self_right)
      (hB.diff hA), Set.inter_comm, Set.inter_union_sdiff]
  rw [h1, h2, add_sub_add_left_eq_sub, abs_le]
  exact ⟨by linarith [measureReal_nonneg (μ := P) (s := A \ B)],
    by linarith [measureReal_nonneg (μ := P) (s := B \ A)]⟩

private theorem probReal_neg_symmDiff_le {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let Y := orderStatSeq hr₁ hrd X
    P.real ({ω | -(u : EReal) ≤ firstCrossing β Y ω} \ negWindowEvent β u Y) +
      P.real (negWindowEvent β u Y \ {ω | -(u : EReal) ≤ firstCrossing β Y ω}) ≤
      P.real {ω | β * u < Y 0 ω} +
        ∑' k : ℕ, P.real {ω | β * ((⌈u + β⁻¹⌉₊ + k : ℕ) : ℝ) < Y 0 ω} := by
  intro Y; have : IsProbabilityMeasure P := hX.isProb
  have hsub1 : {ω | -(u : EReal) ≤ firstCrossing β Y ω} \ negWindowEvent β u Y ⊆
      {ω | β * u < Y (-((⌊u⌋₊ : ℕ) : ℤ)) ω} := by
    intro ω ⟨hA, hW⟩
    simp only [Set.mem_ofPred_eq, firstCrossing_ge_iff] at hA
    simp only [mem_negWindowEvent_iff, not_forall, not_le] at hW
    rcases hW with ⟨i, _, hle, hgt⟩
    have heq : (i : ℝ) = -u := le_antisymm hle (not_lt.mp fun hlt ↦ (hA i hlt).not_gt hgt)
    have hi_neg : i < 0 := by exact_mod_cast (show (i : ℝ) < 0 by linarith)
    have hfl : ⌊u⌋₊ = i.natAbs := by
      have : u = (i.natAbs : ℝ) := by
        have h1 : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by
          exact_mod_cast (show -(i.natAbs : ℤ) = i by omega)
        linarith
      rw [this, Nat.floor_natCast]
    rw [show -((⌊u⌋₊ : ℕ) : ℤ) = i by rw [hfl]; omega]; simpa [heq] using hgt
  have hsub2 : negWindowEvent β u Y \ {ω | -(u : EReal) ≤ firstCrossing β Y ω} ⊆
      ⋃ k : ℕ, {ω | β * ((⌈u + β⁻¹⌉₊ + k : ℕ) : ℝ) < Y (-((⌈u + β⁻¹⌉₊ + k : ℕ) : ℤ)) ω} := by
    intro ω ⟨hW, hA⟩
    simp only [mem_negWindowEvent_iff] at hW
    simp only [Set.mem_ofPred_eq, firstCrossing_ge_iff, not_forall, not_le] at hA
    rcases hA with ⟨i, hlt, hgt⟩
    have hle : (i : ℝ) ≤ -u - β⁻¹ := not_lt.mp fun h1 ↦ (hW i h1 hlt.le).not_gt hgt
    have hi_neg : i < 0 := by exact_mod_cast lt_of_lt_of_le hlt (neg_nonpos.mpr hu.le)
    have hi_eq : -(i.natAbs : ℤ) = i := by omega
    have hcast : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
    have hge : ⌈u + β⁻¹⌉₊ ≤ i.natAbs := Nat.ceil_le.mpr (by linarith)
    refine Set.mem_iUnion.mpr ⟨i.natAbs - ⌈u + β⁻¹⌉₊, ?_⟩
    rw [Nat.add_sub_of_le hge, hi_eq]
    rwa [show β * (i.natAbs : ℝ) = -β * (i : ℝ) by rw [← hcast]; ring]
  have h1 := (measureReal_mono hsub1 (measure_ne_top P _)).trans_eq
    ((measureReal_orderStatSeq_gt_eq hX hr₁ hrd (-((⌊u⌋₊ : ℕ) : ℤ)) (β * u)).trans
      (measureReal_orderStatSeq_gt_eq hX hr₁ hrd 0 (β * u)).symm)
  have h2 := (measureReal_mono hsub2 (measure_ne_top P _)).trans
    ((probReal_iUnion_le (summable_orderStatSeq_tail hX hr₁ hrd hβ
      (Nat.ceil_pos.mpr (add_pos hu (inv_pos.mpr hβ))) _)).trans_eq (tsum_congr fun k ↦
        (measureReal_orderStatSeq_gt_eq hX hr₁ hrd (-((⌈u + β⁻¹⌉₊ + k : ℕ) : ℤ)) _).trans
          (measureReal_orderStatSeq_gt_eq hX hr₁ hrd 0 _).symm))
  linarith

private theorem probReal_pos_symmDiff_le {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let Y := orderStatSeq hr₁ hrd X
    P.real ({ω | lastExit β Y ω ≤ (u : EReal)} \ posWindowEvent β u Y) +
      P.real (posWindowEvent β u Y \ {ω | lastExit β Y ω ≤ (u : EReal)}) ≤
      P.real {ω | β * u < Y 0 ω} +
        ∑' k : ℕ, P.real {ω | β * ((⌈u + β⁻¹⌉₊ + k : ℕ) : ℝ) < Y 0 ω} := by
  intro Y; have : IsProbabilityMeasure P := hX.isProb
  have hsub1 : {ω | lastExit β Y ω ≤ (u : EReal)} \ posWindowEvent β u Y ⊆
      {ω | β * u < Y ((⌊u⌋₊ : ℕ) : ℤ) ω} := by
    intro ω ⟨hA, hW⟩
    simp only [Set.mem_ofPred_eq, lastExit_le_iff] at hA
    simp only [mem_posWindowEvent_iff, not_forall, not_le] at hW
    rcases hW with ⟨k, hge, _, hgt⟩
    have hk_nn : 0 ≤ k := by exact_mod_cast (hu.trans_le hge).le
    have hk_eq : (k.natAbs : ℤ) = k := by omega
    have hcast : ((k.natAbs : ℕ) : ℝ) = (k : ℝ) := by rw [← Int.cast_natCast, hk_eq]
    have heq : (k.natAbs : ℝ) = u := le_antisymm
      (not_lt.mp fun hlt ↦ (hA k.natAbs (by linarith)).not_gt (by rwa [hk_eq, hcast])) (by linarith)
    rw [show ⌊u⌋₊ = k.natAbs by rw [← heq, Nat.floor_natCast], hk_eq]; rwa [← hcast, heq] at hgt
  have hsub2 : posWindowEvent β u Y \ {ω | lastExit β Y ω ≤ (u : EReal)} ⊆
      ⋃ k : ℕ, {ω | β * ((⌈u + β⁻¹⌉₊ + k : ℕ) : ℝ) < Y ((⌈u + β⁻¹⌉₊ + k : ℕ) : ℤ) ω} := by
    intro ω ⟨hW, hA⟩
    simp only [mem_posWindowEvent_iff] at hW
    simp only [Set.mem_ofPred_eq, lastExit_le_iff, not_forall, not_le] at hA
    rcases hA with ⟨k, hgt_u, hgt⟩
    have hge : u + β⁻¹ ≤ (k : ℝ) := not_lt.mp fun hlt ↦
      (hW (k : ℤ) (by simpa only [Int.cast_natCast] using hgt_u.le)
        (by simpa only [Int.cast_natCast] using hlt)).not_gt
        (by simpa only [Int.cast_natCast] using hgt)
    exact Set.mem_iUnion.mpr ⟨k - ⌈u + β⁻¹⌉₊, by rwa [Nat.add_sub_of_le (Nat.ceil_le.mpr hge)]⟩
  have h1 := (measureReal_mono hsub1 (measure_ne_top P _)).trans_eq
    ((measureReal_orderStatSeq_gt_eq hX hr₁ hrd ((⌊u⌋₊ : ℕ) : ℤ) (β * u)).trans
      (measureReal_orderStatSeq_gt_eq hX hr₁ hrd 0 (β * u)).symm)
  have h2 := (measureReal_mono hsub2 (measure_ne_top P _)).trans
    ((probReal_iUnion_le (summable_orderStatSeq_tail hX hr₁ hrd hβ
      (Nat.ceil_pos.mpr (add_pos hu (inv_pos.mpr hβ))) _)).trans_eq (tsum_congr fun k ↦
        (measureReal_orderStatSeq_gt_eq hX hr₁ hrd ((⌈u + β⁻¹⌉₊ + k : ℕ) : ℤ) _).trans
          (measureReal_orderStatSeq_gt_eq hX hr₁ hrd 0 _).symm))
  linarith

private theorem lemma_3_4_all_gen {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (ax ay : ℝ) :
    let ux : ℝ → ℝ := fun β ↦ (normB d r β (normRho γ β) + Real.sqrt (normRho γ β) * ax) * β⁻¹
    let uy : ℝ → ℝ := fun β ↦ (normB d r β (normRho γ β) + Real.sqrt (normRho γ β) * ay) * β⁻¹
    let Y := orderStatSeq hr₁ hrd X
    Tendsto (fun β ↦ |P.real {ω | -(ux β : EReal) ≤ firstCrossing β Y ω} -
        P.real (negWindowEvent β (ux β) Y)|) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β ↦ |P.real {ω | lastExit β Y ω ≤ (uy β : EReal)} -
        P.real (posWindowEvent β (uy β) Y)|) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β ↦ |P.real {ω | -(ux β : EReal) ≤ firstCrossing β Y ω ∧
          lastExit β Y ω ≤ (uy β : EReal)} -
        P.real (negWindowEvent β (ux β) Y ∩ posWindowEvent β (uy β) Y)|) (𝓝[>] 0) (𝓝 0) := by
  intro ux uy Y; have : IsProbabilityMeasure P := hX.isProb
  have hmY : ∀ i, Measurable (Y i) := fun i ↦ measurable_orderStatSeq hr₁ hrd (hX.measurable i)
  have hsum := (tendsto_window_tail_error hX hr₁ hrd hγ ax).add
    (tendsto_window_tail_error hX hr₁ hrd hγ ay)
  rw [add_zero] at hsum
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_window_tail_error hX hr₁ hrd hγ ax) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [self_mem_nhdsWithin,
            tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) ax] with β (hβ : 0 < β) hux
          exact (abs_sub_probReal_le_symmDiff (P := P)
            (measurableSet_firstCrossing_ge β hmY (ux β))
            (measurableSet_negWindowEvent β (ux β) hmY)).trans
              (probReal_neg_symmDiff_le hX hr₁ hrd hβ hux)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_window_tail_error hX hr₁ hrd hγ ay) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by filter_upwards [self_mem_nhdsWithin,
            tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) ay] with β (hβ : 0 < β) huy
          exact (abs_sub_probReal_le_symmDiff (P := P)
            (measurableSet_lastExit_le β (fun i ↦ hmY i) (uy β))
            (measurableSet_posWindowEvent β (uy β) hmY)).trans
              (probReal_pos_symmDiff_le hX hr₁ hrd hβ huy)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) ax,
    tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) ay] with β (hβ : 0 < β) hux huy
  let A1 := {ω | -(ux β : EReal) ≤ firstCrossing β Y ω}
  let A2 := {ω | lastExit β Y ω ≤ (uy β : EReal)}
  let W1 := negWindowEvent β (ux β) Y; let W2 := posWindowEvent β (uy β) Y
  have hdiff1 : P.real ((A1 ∩ A2) \ (W1 ∩ W2)) ≤ P.real (A1 \ W1) + P.real (A2 \ W2) :=
    (measureReal_mono (s₁ := (A1 ∩ A2) \ (W1 ∩ W2)) (s₂ := (A1 \ W1) ∪ (A2 \ W2))
      (fun ω ⟨⟨h1, h2⟩, hW⟩ ↦ by
        by_cases hw1 : ω ∈ W1
        · exact Or.inr ⟨h2, fun hw2 ↦ hW ⟨hw1, hw2⟩⟩
        · exact Or.inl ⟨h1, hw1⟩) (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hdiff2 : P.real ((W1 ∩ W2) \ (A1 ∩ A2)) ≤ P.real (W1 \ A1) + P.real (W2 \ A2) :=
    (measureReal_mono (s₁ := (W1 ∩ W2) \ (A1 ∩ A2)) (s₂ := (W1 \ A1) ∪ (W2 \ A2))
      (fun ω ⟨⟨h1, h2⟩, hA⟩ ↦ by
        by_cases ha1 : ω ∈ A1
        · exact Or.inr ⟨h2, fun ha2 ↦ hA ⟨ha1, ha2⟩⟩
        · exact Or.inl ⟨h1, ha1⟩) (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have htri := abs_sub_probReal_le_symmDiff (P := P)
    ((measurableSet_firstCrossing_ge β hmY (ux β)).inter
      (measurableSet_lastExit_le β (fun i ↦ hmY i) (uy β)))
    ((measurableSet_negWindowEvent β (ux β) hmY).inter
      (measurableSet_posWindowEvent β (uy β) hmY))
  change |P.real (A1 ∩ A2) - P.real (W1 ∩ W2)| ≤ _
  change |P.real (A1 ∩ A2) - P.real (W1 ∩ W2)| ≤
    P.real ((A1 ∩ A2) \ (W1 ∩ W2)) + P.real ((W1 ∩ W2) \ (A1 ∩ A2)) at htri
  linarith [htri, hdiff1, hdiff2, probReal_neg_symmDiff_le hX hr₁ hrd hβ hux,
    probReal_pos_symmDiff_le hX hr₁ hrd hβ huy]

section Lemma34

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
  (hX : IsIndepCopyGaussianArray X P r_cov) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)

include hX hd hγ

/-- Negative-window marginal finite-window truncation error vanishes for `r = 1`. -/
theorem lemma_3_4_part1_neg (x : ℝ) :
    Tendsto (fun β ↦ |P.real {ω | -(normUStrongOne d β (normRho γ β) x : EReal) ≤
          firstCrossing β (orderStatSeq (le_refl 1) hd X) ω} -
        P.real (negWindowEvent β (normUStrongOne d β (normRho γ β) x)
          (orderStatSeq (le_refl 1) hd X))|) (𝓝[>] 0) (𝓝 0) := by
  simpa [normUStrongOne_apply] using (lemma_3_4_all_gen hX le_rfl hd hγ x 0).1

/-- Positive-window marginal finite-window truncation error vanishes for `r = 1`. -/
theorem lemma_3_4_part1_pos (y : ℝ) :
    Tendsto (fun β ↦ |P.real {ω | lastExit β (orderStatSeq (le_refl 1) hd X) ω ≤
          (normUStrongOne d β (normRho γ β) y : EReal)} -
        P.real (posWindowEvent β (normUStrongOne d β (normRho γ β) y)
          (orderStatSeq (le_refl 1) hd X))|) (𝓝[>] 0) (𝓝 0) := by
  simpa [normUStrongOne_apply] using (lemma_3_4_all_gen hX le_rfl hd hγ 0 y).2.1

/-- Joint finite-window truncation error vanishes as `β → 0⁺` for `r = 1`. -/
theorem lemma_3_4_part1 (x y : ℝ) :
    Tendsto (fun β ↦ |P.real {ω | -(normUStrongOne d β (normRho γ β) x : EReal) ≤
          firstCrossing β (orderStatSeq (le_refl 1) hd X) ω ∧
          lastExit β (orderStatSeq (le_refl 1) hd X) ω ≤
            (normUStrongOne d β (normRho γ β) y : EReal)} -
        P.real (negWindowEvent β (normUStrongOne d β (normRho γ β) x)
            (orderStatSeq (le_refl 1) hd X) ∩
          posWindowEvent β (normUStrongOne d β (normRho γ β) y)
            (orderStatSeq (le_refl 1) hd X))|) (𝓝[>] 0) (𝓝 0) := by
  simpa [normUStrongOne_apply] using (lemma_3_4_all_gen hX le_rfl hd hγ x y).2.2

/-- Negative-window marginal finite-window truncation error vanishes for `r = d`. -/
theorem lemma_3_4_part2_neg (x : ℝ) :
    Tendsto (fun β ↦ |P.real {ω | -(normUStrongFull d β (normRho γ β) x : EReal) ≤
          firstCrossing β (orderStatSeq hd le_rfl X) ω} -
        P.real (negWindowEvent β (normUStrongFull d β (normRho γ β) x)
          (orderStatSeq hd le_rfl X))|) (𝓝[>] 0) (𝓝 0) := by
  simpa [normUStrongFull_apply, mul_assoc] using
    (lemma_3_4_all_gen hX hd le_rfl hγ ((d : ℝ)⁻¹ * x) 0).1

/-- Positive-window marginal finite-window truncation error vanishes for `r = d`. -/
theorem lemma_3_4_part2_pos (y : ℝ) :
    Tendsto (fun β ↦ |P.real {ω | lastExit β (orderStatSeq hd le_rfl X) ω ≤
          (normUStrongFull d β (normRho γ β) y : EReal)} -
        P.real (posWindowEvent β (normUStrongFull d β (normRho γ β) y)
          (orderStatSeq hd le_rfl X))|) (𝓝[>] 0) (𝓝 0) := by
  simpa [normUStrongFull_apply, mul_assoc] using
    (lemma_3_4_all_gen hX hd le_rfl hγ 0 ((d : ℝ)⁻¹ * y)).2.1

/-- Joint finite-window truncation error vanishes as `β → 0⁺` for `r = d`. -/
theorem lemma_3_4_part2 (x y : ℝ) :
    Tendsto (fun β ↦ |P.real {ω | -(normUStrongFull d β (normRho γ β) x : EReal) ≤
          firstCrossing β (orderStatSeq hd le_rfl X) ω ∧
          lastExit β (orderStatSeq hd le_rfl X) ω ≤
            (normUStrongFull d β (normRho γ β) y : EReal)} -
        P.real (negWindowEvent β (normUStrongFull d β (normRho γ β) x)
            (orderStatSeq hd le_rfl X) ∩
          posWindowEvent β (normUStrongFull d β (normRho γ β) y)
            (orderStatSeq hd le_rfl X))|) (𝓝[>] 0) (𝓝 0) := by
  simpa [normUStrongFull_apply, mul_assoc] using
    (lemma_3_4_all_gen hX hd le_rfl hγ ((d : ℝ)⁻¹ * x) ((d : ℝ)⁻¹ * y)).2.2

end Lemma34

/-! ### 4. Lemma 3.5: Finite-Window Limit in the Very Strong Dependence Regime -/

/-- For an equicorrelated standard Gaussian sequence with `0 ≤ ρ β < c < 1` and
`ρ β * |log β| → ∞`, the joint finite-window non-exceedance probability converges to
`Φ(min x y)`. -/
theorem lemma_3_5 {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℤ → Ω → ℝ} {U : Ω → ℝ} {P : Measure Ω} {ρ : ℝ → ℝ}
    (hξ : IsStationaryStdGaussianSeq ξ P (fun n ↦ if n = 0 then 1 else 0))
    (hU_meas : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    (hξU : IndepFun (fun ω i ↦ ξ i ω) U P)
    (hρ_bdd : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c)
    (hρ_top : Tendsto (fun β ↦ ρ β * |Real.log β|) (𝓝[>] 0) atTop) (x y : ℝ) :
    Tendsto (fun β ↦ P.real (negWindowEvent β (normUStrongFull 1 β (ρ β) x)
          (equiCorrSeq (ρ β) ξ U) ∩
        posWindowEvent β (normUStrongFull 1 β (ρ β) y) (equiCorrSeq (ρ β) ξ U)))
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min x y))) := by
  have : IsProbabilityMeasure P := hξ.isProb
  rcases hρ_bdd with ⟨c, hc1, hρc⟩
  have hρ0 : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c := ⟨c, hc1, hρc⟩
  let h : ℝ → ℝ := fun β ↦ β / Real.sqrt (1 - ρ β)
  have hh_nhds := tendsto_scaled_step hρ0
  have hAρ_top :
      Tendsto (fun β ↦ normA 1 1 (h β) * Real.sqrt (ρ β / (1 - ρ β))) (𝓝[>] 0) atTop := by
    have hsqrt_top := Real.tendsto_sqrt_atTop.comp
      (hρ_top.congr' (eventually_log_inv_eq_abs_log.mono fun _ hL ↦ by rw [← hL]))
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hsqrt_top)
    filter_upwards [self_mem_nhdsWithin, hρc,
      tendsto_log_inv_nhdsGT'.eventually_gt_atTop (max (-2 * Real.log (1 - c)) 1),
      ((tendsto_normA_div_sqrt_log (d := 1) (r := 1) le_rfl le_rfl).comp hh_nhds).eventually
        (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with β (hβ : 0 < β) hρβ hL hAd
    have h1m : 0 < 1 - ρ β := by linarith [hρβ.2]
    have hLh_ge : Real.log β⁻¹ / 2 ≤ Real.log (h β)⁻¹ := by
      rw [show (h β)⁻¹ = Real.sqrt (1 - ρ β) * β⁻¹ by dsimp only [h]; rw [inv_div, div_eq_mul_inv],
        Real.log_mul (Real.sqrt_pos.mpr h1m).ne' (inv_pos.mpr hβ).ne', Real.log_sqrt h1m.le]
      have hlog := Real.log_le_log (sub_pos.mpr hc1) (by linarith [hρβ.2] : 1 - c ≤ 1 - ρ β)
      linarith [hL, le_max_left (-2 * Real.log (1 - c)) 1, le_max_right (-2 * Real.log (1 - c)) 1]
    have hL_pos : 0 < Real.log β⁻¹ := zero_lt_one.trans_le ((le_max_right _ _).trans hL.le)
    have hA_ge : Real.sqrt (Real.log β⁻¹) / 2 ≤ normA 1 1 (h β) := by
      simp only [Function.comp_def, Nat.cast_one] at hAd
      have h1 := ((lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mp hAd).le
      have h2 := Real.sqrt_le_sqrt
        (show Real.log β⁻¹ ≤ (2 / (1 : ℝ)) * Real.log (h β)⁻¹ by linarith)
      linarith
    calc (1 / 2) * Real.sqrt (ρ β * Real.log β⁻¹)
        = (Real.sqrt (Real.log β⁻¹) / 2) * Real.sqrt (ρ β) := by rw [Real.sqrt_mul hρβ.1]; ring
      _ ≤ normA 1 1 (h β) * Real.sqrt (ρ β / (1 - ρ β)) := mul_le_mul hA_ge
          (Real.sqrt_le_sqrt ((le_div_iff₀ h1m).mpr (by nlinarith [hρβ.1])))
          (Real.sqrt_nonneg _) ((div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans hA_ge)
  let F : ℝ → ℝ → ℝ → ℝ := fun a β z ↦ ∏ m ∈ Finset.range
    (⌈normUStrongFull 1 β (ρ β) a + β⁻¹⌉₊ - ⌈normUStrongFull 1 β (ρ β) a⌉₊),
    (1 - gaussianQ ((β * ((⌈normUStrongFull 1 β (ρ β) a⌉₊ + m : ℕ) : ℝ) -
      Real.sqrt (ρ β) * z) / Real.sqrt (1 - ρ β)))
  have hF_01 : ∀ a β z, 0 ≤ F a β z ∧ F a β z ≤ 1 := fun a β z ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (gaussianQ_lt_one _).le,
      prod_le_one_of_nonneg _ (fun _ _ ↦ sub_nonneg.mpr (gaussianQ_lt_one _).le)
        fun _ _ ↦ sub_le_self _ (gaussianQ_nonneg _)⟩
  have hF_lim_lt : ∀ a z : ℝ, z < a → Tendsto (fun β ↦ F a β z) (𝓝[>] 0) (𝓝 1) := fun a z hza ↦ by
    have hE0 : Tendsto (fun β : ℝ ↦ (Nat.choose 1 1 : ℝ)⁻¹ *
        Real.exp (-((1 : ℕ) : ℝ) * normA 1 1 (h β) * Real.sqrt (ρ β / (1 - ρ β)) *
          (a - ((1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 1, z) - (1 / 2) * (ρ β / (1 - ρ β)) *
          ∑ _ : Fin 1, (a - z) ^ 2)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.atTop_mul_const (sub_pos.mpr hza) hAρ_top)))
        (Eventually.of_forall fun _ ↦ by positivity) (hρc.mono fun β hρβ ↦ by
          simp only [Function.comp_def, Nat.choose_self, Nat.cast_one, inv_one, one_mul,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hq : 0 ≤ ρ β / (1 - ρ β) := div_nonneg hρβ.1 (by linarith [hρβ.2])
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (a - z)]))
    simpa [F, normUStrongFull_apply] using
      tendsto_window_prod_one_sub_of_E (d := 1) (r := 1) le_rfl le_rfl hρ0 a (fun _ : Fin 1 ↦ z) hE0
  have hF_lim_gt : ∀ a z : ℝ, a < z → Tendsto (fun β ↦ F a β z) (𝓝[>] 0) (𝓝 0) := fun a z haz ↦ by
    let M : ℝ := Real.sqrt (max c 0 / (1 - c))
    have hE_top : Tendsto (fun β : ℝ ↦ (Nat.choose 1 1 : ℝ)⁻¹ *
        Real.exp (-((1 : ℕ) : ℝ) * normA 1 1 (h β) * Real.sqrt (ρ β / (1 - ρ β)) *
          (a - ((1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 1, z) - (1 / 2) * (ρ β / (1 - ρ β)) *
          ∑ _ : Fin 1, (a - z) ^ 2)) (𝓝[>] 0) atTop :=
      tendsto_atTop_mono' (𝓝[>] 0) (hρc.mono fun β hρβ ↦ by
        simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        apply Real.exp_le_exp.mpr
        have hleM : ρ β / (1 - ρ β) ≤ M ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg (le_max_right c 0) (sub_pos.mpr hc1).le)]
          exact div_le_div₀ (le_max_right c 0) (hρβ.2.le.trans (le_max_left c 0))
            (sub_pos.mpr hc1) (by linarith [hρβ.2])
        nlinarith [sq_nonneg (a - z)]) (Real.tendsto_exp_atTop.comp
        ((Tendsto.atTop_mul_const (sub_pos.mpr haz) hAρ_top).atTop_add
          (tendsto_const_nhds (x := -(1 / 2) * M ^ 2 * (a - z) ^ 2))))
    refine tendsto_finset_prod_one_sub_zero
      (Eventually.of_forall fun _ _ _ ↦ (gaussianQ_lt_one _).le) ?_
    have hrat := tendsto_window_prod_gaussianQ_div (d := 1) (r := 1) le_rfl le_rfl hρ0 a
      (fun _ : Fin 1 ↦ z)
    exact (Filter.Tendsto.pos_mul_atTop zero_lt_one hrat hE_top).congr'
      (Eventually.of_forall fun β ↦ by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
          normUStrongFull_apply, Nat.cast_one, inv_one, mul_one]
        exact div_mul_cancel₀ _ (by
          simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul]
          exact (Real.exp_pos _).ne'))
  have hsingle0 : ∀ a : ℝ, (gaussianReal 0 1) {a} = 0 := fun a ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton a),
      setLIntegral_measure_zero {a} _ Real.volume_singleton]
  have hae : ∀ᵐ z ∂(gaussianReal 0 1),
      Tendsto (fun β ↦ F x β z * F y β z) (𝓝[>] 0)
        (𝓝 ((Set.Iio (min x y)).indicator (1 : ℝ → ℝ) z)) := by
    have hnull : (gaussianReal 0 1) ({x} ∪ {y}) = 0 :=
      le_antisymm ((measure_union_le _ _).trans (by rw [hsingle0, hsingle0, add_zero])) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hz
    by_cases hzm : z < min x y
    · rw [Set.indicator_of_mem hzm]
      simpa using (hF_lim_lt x z (hzm.trans_le (min_le_left _ _))).mul
        (hF_lim_lt y z (hzm.trans_le (min_le_right _ _)))
    · rw [Set.indicator_of_notMem hzm]
      rcases min_cases x y with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact squeeze_zero (fun β ↦ mul_nonneg (hF_01 x β z).1 (hF_01 y β z).1)
          (fun β ↦ mul_le_of_le_one_right (hF_01 x β z).1 (hF_01 y β z).2)
          (hF_lim_gt x z (lt_of_le_of_ne (hm ▸ not_lt.mp hzm) (Ne.symm hz.1)))
      · exact squeeze_zero (fun β ↦ mul_nonneg (hF_01 x β z).1 (hF_01 y β z).1)
          (fun β ↦ mul_le_of_le_one_left (hF_01 y β z).1 (hF_01 x β z).2)
          (hF_lim_gt y z (lt_of_le_of_ne (hm ▸ not_lt.mp hzm) (Ne.symm hz.2)))
  have hint_eq : ∫ z, (Set.Iio (min x y)).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) (min x y) := by
    rw [integral_indicator_one measurableSet_Iio, cdf_eq_real,
      show Set.Iic (min x y) = Set.Iio (min x y) ∪ {min x y} from (Set.Iio_union_right).symm,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
        (measurableSet_singleton _)]
    simp only [measureReal_def, hsingle0, ENNReal.toReal_zero, add_zero]
  have hF_meas : ∀ a β, Measurable (F a β) := fun a β ↦ Finset.measurable_prod _ fun _ _ ↦
    measurable_const.sub (continuous_gaussianQ.measurable.comp
      ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _))
  have hlim : Tendsto (fun β ↦ ∫ z, F x β z * F y β z ∂(gaussianReal 0 1))
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (min x y))) := by
    rw [← hint_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun β ↦ ((hF_meas x β).mul (hF_meas y β)).aestronglyMeasurable)
      (Eventually.of_forall fun β ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hF_01 x β z).1 (hF_01 y β z).1)]
        exact (mul_le_of_le_one_right (hF_01 x β z).1 (hF_01 y β z).2).trans (hF_01 x β z).2)
      (integrable_const 1) hae
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hρc,
    tendsto_strong_u_pos (d := 1) (r := 1) le_rfl le_rfl hρ0 x,
    tendsto_strong_u_pos (d := 1) (r := 1) le_rfl le_rfl hρ0 y] with β (hβ : 0 < β) hρβ hux huy
  have hux' : 0 < normUStrongFull 1 β (ρ β) x := by simpa [normUStrongFull_apply] using hux
  have huy' : 0 < normUStrongFull 1 β (ρ β) y := by simpa [normUStrongFull_apply] using huy
  have ⟨hfn, hfp, hdisj, _, _, hinter⟩ := window_finsets_spec hβ hux' huy' (equiCorrSeq (ρ β) ξ U)
  set I : Finset ℤ := _ ∪ _
  let S : Set ((ℤ → ℝ) × ℝ) := ⋂ i ∈ I, {q | Real.sqrt (1 - ρ β) * q.1 i +
    Real.sqrt (ρ β) * q.2 ≤ β * (i.natAbs : ℝ)}
  have hS : MeasurableSet S := Finset.measurableSet_biInter _ fun i _ ↦
    measurableSet_le ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul measurable_snd)) measurable_const
  have hpre : (⋂ i ∈ I, {ω | equiCorrSeq (ρ β) ξ U i ω ≤ β * (i.natAbs : ℝ)}) =
      {ω | ((fun ω i ↦ ξ i ω) ω, U ω) ∈ S} := by ext ω; simp [S, equiCorrSeq_apply]
  rw [hinter, hpre, probReal_preimage_prod_of_indepFun (measurable_pi_iff.mpr hξ.measurable)
    hU_meas hξU hS, hU_law.map_eq]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hs : 0 < Real.sqrt (1 - ρ β) := Real.sqrt_pos.mpr (by linarith [hρβ.2])
  have hind := hξ.toIndepCopyOne.iIndepFun_of_iid
    (fun n hn ↦ by simp [Nat.ne_of_gt (by omega : 0 < n)]) I
  have heq : {ω | ((fun ω i ↦ ξ i ω) ω, z) ∈ S} =
      ⋂ idx : I, {ω | ξ idx.1 ω ≤ (β * (idx.1.natAbs : ℝ) - Real.sqrt (ρ β) * z) /
        Real.sqrt (1 - ρ β)} := by
    ext ω; simp only [Set.mem_ofPred_eq, S, Set.mem_iInter]
    exact ⟨fun h idx ↦ (le_div_iff₀' hs).mpr (by linarith [h idx.1 idx.2]),
      fun h i hi ↦ by linarith [(le_div_iff₀' hs).mp (h ⟨i, hi⟩)]⟩
  have hP := hind.meas_iInter fun idx : I ↦ ⟨{v : Fin 1 → ℝ | v 0 ≤ (β * (idx.1.natAbs : ℝ) -
      Real.sqrt (ρ β) * z) / Real.sqrt (1 - ρ β)},
    measurableSet_le (measurable_pi_apply 0) measurable_const, rfl⟩
  simp only [Set.preimage_ofPred_eq] at hP
  symm; change P.real {ω | ((fun ω i ↦ ξ i ω) ω, z) ∈ S} = _
  rw [heq, measureReal_def, hP, ENNReal.toReal_prod,
    Finset.prod_coe_sort (s := I) (f := fun i ↦ (P {ω | ξ i ω ≤
      (β * (i.natAbs : ℝ) - Real.sqrt (ρ β) * z) / Real.sqrt (1 - ρ β)}).toReal)]
  have hterm : ∀ i : ℤ, (P {ω | ξ i ω ≤ (β * (i.natAbs : ℝ) - Real.sqrt (ρ β) * z) /
      Real.sqrt (1 - ρ β)}).toReal =
      1 - gaussianQ ((β * (i.natAbs : ℝ) - Real.sqrt (ρ β) * z) / Real.sqrt (1 - ρ β)) :=
    fun i ↦ by
      change P.real {ω | ξ i ω ≤ _} = _
      rw [show {ω | ξ i ω ≤ (β * (i.natAbs : ℝ) - Real.sqrt (ρ β) * z) / Real.sqrt (1 - ρ β)} =
          ((ξ i) ⁻¹' Set.Ioi ((β * (i.natAbs : ℝ) - Real.sqrt (ρ β) * z) /
            Real.sqrt (1 - ρ β)))ᶜ by ext ω; simp,
        probReal_compl_eq_one_sub (measurableSet_Ioi.preimage (hξ.measurable i)),
        measureReal_def, ← Measure.map_apply (hξ.measurable i) measurableSet_Ioi,
        (hξ.toIndepCopyOne.hasLaw_eval i 0).map_eq, ← measureReal_def,
        ← gaussianQ_eq_measureReal_Ioi]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_union hdisj,
    Finset.prod_image fun a _ b _ hab ↦ hfn hab, Finset.prod_image fun a _ b _ hab ↦ hfp hab]
  dsimp only [F]
  congr 1; exact Finset.prod_congr rfl fun m _ ↦ by
    simp only [Int.natAbs_neg, Int.natAbs_natCast]

end

end Papers.arxiv_2303_01088
