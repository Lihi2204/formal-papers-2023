module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic

import Mathlib.Probability.Martingale.Convergence

/-! # Robbins–Siegmund Almost-Supermartingale Convergence Helper (`arXiv:2303.11789v12`)

Self-contained internal proof of the Robbins–Siegmund almost-supermartingale convergence theorem
directly on Mathlib under standard Lean axioms, used by `robbins_siegmund_lemmaA3` in
`Papers/arxiv_2303_11789/KeyLemmas.lean`. -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2303_11789

/-! ### Nonnegative supermartingale convergence -/

section NonnegSupermartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {Z : ℕ → Ω → ℝ}

private lemma eLpNorm_one_neg_le_of_supermartingale_of_nonneg [IsFiniteMeasure μ]
    (hZ : Supermartingale Z ℱ μ) (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n) (n : ℕ) :
    eLpNorm ((-Z) n) 1 μ ≤ (Real.toNNReal (∫ ω, Z 0 ω ∂μ) : ℝ≥0∞) := by
  rw [Pi.neg_apply, eLpNorm_neg,
    eLpNorm_one_eq_lintegral_eNorm (hZ.integrable n).aestronglyMeasurable]
  have h_enorm : (∫⁻ ω, ‖Z n ω‖ₑ ∂μ) = ENNReal.ofReal (∫ ω, Z n ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hZ.integrable n) (hZ_nonneg n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hZ_nonneg n] with ω hω using Real.eNorm_eq_ofReal hω
  rw [h_enorm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ∫ ω in Set.univ, Z n ω ∂μ ≤ ∫ ω in Set.univ, Z 0 ω ∂μ :=
    hZ.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hle
  exact hle.trans (Real.le_coe_toNNReal (∫ ω, Z 0 ω ∂μ))

private lemma supermartingale_ae_tendsto_limitProcess_of_nonneg [IsFiniteMeasure μ]
    (hZ : Supermartingale Z ℱ μ) (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (ℱ.limitProcess Z μ ω))) ∧
      0 ≤ᵐ[μ] ℱ.limitProcess Z μ := by
  have hbdd : ∀ n, eLpNorm ((-Z) n) 1 μ ≤ (Real.toNNReal (∫ ω, Z 0 ω ∂μ) : ℝ≥0∞) :=
    eLpNorm_one_neg_le_of_supermartingale_of_nonneg hZ hZ_nonneg
  have hbdd' : ⨆ n, eLpNorm ((-Z) n) 1 μ < ∞ :=
    lt_of_le_of_lt (iSup_le hbdd) ENNReal.coe_lt_top
  have htendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (ℱ.limitProcess Z μ ω)) := by
    filter_upwards [hZ.neg.ae_tendsto_limitProcess hbdd', ℱ.limitProcess_neg Z] with ω h_lim h_neg
    have h_lim' : Tendsto (fun n ↦ -Z n ω) atTop (𝓝 (-ℱ.limitProcess Z μ ω)) := by
      simpa only [Pi.neg_apply, h_neg] using h_lim
    simpa only [neg_neg] using h_lim'.neg
  refine ⟨htendsto, ?_⟩
  filter_upwards [htendsto, ae_all_iff.mpr hZ_nonneg] with ω h_lim h_nonneg
  exact ge_of_tendsto' h_lim h_nonneg

private lemma supermartingale_exists_nonneg_ae_tendsto [IsFiniteMeasure μ]
    (hZ : Supermartingale Z ℱ μ) (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n) :
    ∀ᵐ ω ∂μ, ∃ z ≥ 0, Tendsto (fun n ↦ Z n ω) atTop (𝓝 z) := by
  obtain ⟨htendsto, hlim_nonneg⟩ := supermartingale_ae_tendsto_limitProcess_of_nonneg hZ hZ_nonneg
  filter_upwards [htendsto, hlim_nonneg] with ω h_tendsto h_nonneg
  exact ⟨ℱ.limitProcess Z μ ω, h_nonneg, h_tendsto⟩

end NonnegSupermartingale

/-! ### Internal almost-supermartingale bundle -/

section AlmostSupermartingaleDef

private structure IsAlmostSupermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (V β D ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop where
  stronglyAdapted_V : StronglyAdapted ℱ V
  stronglyAdapted_β : StronglyAdapted ℱ β
  stronglyAdapted_D : StronglyAdapted ℱ D
  stronglyAdapted_ξ : StronglyAdapted ℱ ξ
  integrable_V : ∀ n, Integrable (V n) μ
  ae_nonneg_V : ∀ n, 0 ≤ᵐ[μ] V n
  ae_nonneg_β : ∀ n, 0 ≤ᵐ[μ] β n
  ae_nonneg_D : ∀ n, 0 ≤ᵐ[μ] D n
  ae_nonneg_ξ : ∀ n, 0 ≤ᵐ[μ] ξ n
  condExp_le : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + β n ω) * V n ω - D n ω + ξ n ω

private lemma IsAlmostSupermartingale.congr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {V β D ξ V' β' D' ξ' : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hV_adp : StronglyAdapted ℱ V') (hβ_adp : StronglyAdapted ℱ β')
    (hD_adp : StronglyAdapted ℱ D') (hξ_adp : StronglyAdapted ℱ ξ')
    (hV_eq : ∀ n, V n =ᵐ[μ] V' n) (hβ_eq : ∀ n, β n =ᵐ[μ] β' n)
    (hD_eq : ∀ n, D n =ᵐ[μ] D' n) (hξ_eq : ∀ n, ξ n =ᵐ[μ] ξ' n) :
    IsAlmostSupermartingale V' β' D' ξ' ℱ μ := by
  refine ⟨hV_adp, hβ_adp, hD_adp, hξ_adp,
    fun n ↦ (integrable_congr (hV_eq n)).mp (h.integrable_V n),
    fun n ↦ (h.ae_nonneg_V n).trans_eq (hV_eq n),
    fun n ↦ (h.ae_nonneg_β n).trans_eq (hβ_eq n),
    fun n ↦ (h.ae_nonneg_D n).trans_eq (hD_eq n),
    fun n ↦ (h.ae_nonneg_ξ n).trans_eq (hξ_eq n), fun n ↦ ?_⟩
  filter_upwards [condExp_congr_ae (hV_eq (n + 1)), h.condExp_le n, hV_eq n, hβ_eq n, hD_eq n,
    hξ_eq n] with ω hcond hle hVn hβn hDn hξn
  rw [← hcond, ← hVn, ← hβn, ← hDn, ← hξn]
  exact hle

end AlmostSupermartingaleDef

/-! ### Robbins–Siegmund convergence proof -/

section RobbinsSiegmundTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {V β D ξ : ℕ → Ω → ℝ}

private noncomputable def rsIntegratingFactor (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ range n, (1 + β k ω)⁻¹

private lemma rsIntegratingFactor_zero (β : ℕ → Ω → ℝ) (ω : Ω) :
    rsIntegratingFactor β 0 ω = 1 :=
  prod_range_zero _

private lemma rsIntegratingFactor_succ (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rsIntegratingFactor β (n + 1) ω = rsIntegratingFactor β n ω * (1 + β n ω)⁻¹ :=
  prod_range_succ _ n

private lemma rsIntegratingFactor_pos (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    0 < rsIntegratingFactor β n ω :=
  Finset.prod_pos fun k _ ↦ inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (hβ0 k ω))

private lemma rsIntegratingFactor_nonneg (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    0 ≤ rsIntegratingFactor β n ω :=
  (rsIntegratingFactor_pos hβ0 n ω).le

private lemma rsIntegratingFactor_le_one (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    rsIntegratingFactor β n ω ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (hβ0 k ω)))
    fun k _ ↦ inv_le_one_of_one_le₀ (le_add_of_nonneg_right (hβ0 k ω))

private lemma rsIntegratingFactor_succ_mul (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) (ω : Ω) :
    rsIntegratingFactor β (n + 1) ω * (1 + β n ω) = rsIntegratingFactor β n ω := by
  have hpos : 1 + β n ω ≠ 0 := by linarith [hβ0 n ω]
  rw [rsIntegratingFactor_succ, mul_assoc, inv_mul_cancel₀ hpos, mul_one]

private lemma stronglyMeasurable_rsIntegratingFactor_succ (hβ : StronglyAdapted ℱ β) (n : ℕ) :
    StronglyMeasurable[ℱ n] (rsIntegratingFactor β (n + 1)) := by
  induction n with
  | zero =>
    have h1 : rsIntegratingFactor β 1 = fun ω ↦ 1 * (1 + β 0 ω)⁻¹ :=
      funext (rsIntegratingFactor_succ β 0)
    have hβ0_meas : StronglyMeasurable[ℱ 0] (β 0) := hβ 0
    exact h1 ▸ stronglyMeasurable_const.mul (stronglyMeasurable_const.add hβ0_meas).inv₀
  | succ k ih =>
    have hsucc : rsIntegratingFactor β (k + 2) =
        fun ω ↦ rsIntegratingFactor β (k + 1) ω * (1 + β (k + 1) ω)⁻¹ :=
      funext (rsIntegratingFactor_succ β (k + 1))
    have hβk_meas : StronglyMeasurable[ℱ (k + 1)] (β (k + 1)) := hβ (k + 1)
    exact hsucc ▸ (ih.mono (ℱ.mono k.le_succ)).mul (stronglyMeasurable_const.add hβk_meas).inv₀

private lemma stronglyMeasurable_rsIntegratingFactor (hβ : StronglyAdapted ℱ β) (n : ℕ) :
    StronglyMeasurable[ℱ n] (rsIntegratingFactor β n) := by
  cases n with
  | zero => exact funext (rsIntegratingFactor_zero β) ▸ stronglyMeasurable_const
  | succ k => exact (stronglyMeasurable_rsIntegratingFactor_succ hβ k).mono (ℱ.mono k.le_succ)

private lemma integrable_rsIntegratingFactor_mul_V
    (h : IsAlmostSupermartingale V β D ξ ℱ μ) (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) :
    Integrable (fun ω ↦ rsIntegratingFactor β n ω * V n ω) μ := by
  refine (h.integrable_V n).bdd_mul (c := 1)
    ((stronglyMeasurable_rsIntegratingFactor h.stronglyAdapted_β n).mono
      (ℱ.le n)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rsIntegratingFactor_nonneg hβ0 n ω)]
  exact rsIntegratingFactor_le_one hβ0 n ω

private lemma condExp_rsIntegratingFactor_succ_mul_V_le
    (h : IsAlmostSupermartingale V β D ξ ℱ μ) (hβ0 : ∀ n ω, 0 ≤ β n ω) (n : ℕ) :
    μ[fun ω ↦ rsIntegratingFactor β (n + 1) ω * V (n + 1) ω | ℱ n] ≤ᵐ[μ]
      fun ω ↦ rsIntegratingFactor β n ω * V n ω -
        rsIntegratingFactor β (n + 1) ω * D n ω +
        rsIntegratingFactor β (n + 1) ω * ξ n ω := by
  have hpull : μ[fun ω ↦ rsIntegratingFactor β (n + 1) ω * V (n + 1) ω | ℱ n] =ᵐ[μ]
      fun ω ↦ rsIntegratingFactor β (n + 1) ω * μ[V (n + 1) | ℱ n] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β n)
      (integrable_rsIntegratingFactor_mul_V h hβ0 (n + 1)) (h.integrable_V (n + 1))
  filter_upwards [hpull, h.condExp_le n] with ω hω hle
  rw [hω]
  calc rsIntegratingFactor β (n + 1) ω * μ[V (n + 1) | ℱ n] ω
      ≤ rsIntegratingFactor β (n + 1) ω * ((1 + β n ω) * V n ω - D n ω + ξ n ω) :=
        mul_le_mul_of_nonneg_left hle (rsIntegratingFactor_nonneg hβ0 (n + 1) ω)
    _ = (rsIntegratingFactor β (n + 1) ω * (1 + β n ω)) * V n ω -
          rsIntegratingFactor β (n + 1) ω * D n ω +
          rsIntegratingFactor β (n + 1) ω * ξ n ω := by ring
    _ = rsIntegratingFactor β n ω * V n ω -
          rsIntegratingFactor β (n + 1) ω * D n ω +
          rsIntegratingFactor β (n + 1) ω * ξ n ω := by
        rw [rsIntegratingFactor_succ_mul hβ0 n ω]

private noncomputable def rsCumNoise (β ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * ξ k ω

private lemma rsCumNoise_zero (β ξ : ℕ → Ω → ℝ) (ω : Ω) :
    rsCumNoise β ξ 0 ω = 0 :=
  sum_range_zero _

private lemma rsCumNoise_succ (β ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rsCumNoise β ξ (n + 1) ω =
      rsCumNoise β ξ n ω + rsIntegratingFactor β (n + 1) ω * ξ n ω :=
  sum_range_succ _ n

private lemma rsCumNoise_nonneg (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (n : ℕ) (ω : Ω) :
    0 ≤ rsCumNoise β ξ n ω :=
  sum_nonneg fun k _ ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hξ0 k ω)

private lemma rsCumNoise_mono (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (ω : Ω) :
    Monotone (fun n ↦ rsCumNoise β ξ n ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [rsCumNoise_succ]
    exact le_add_of_nonneg_right
      (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) (hξ0 n ω))

private lemma stronglyMeasurable_rsCumNoise_succ
    (hβ : StronglyAdapted ℱ β) (hξ : StronglyAdapted ℱ ξ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (rsCumNoise β ξ (n + 1)) := by
  induction n with
  | zero =>
    exact funext (rsCumNoise_succ β ξ 0) ▸ stronglyMeasurable_const.add
      ((stronglyMeasurable_rsIntegratingFactor_succ hβ 0).mul (hξ 0))
  | succ k ih =>
    exact funext (rsCumNoise_succ β ξ (k + 1)) ▸ (ih.mono (ℱ.mono k.le_succ)).add
      ((stronglyMeasurable_rsIntegratingFactor_succ hβ (k + 1)).mul (hξ (k + 1)))

private def rsActiveEvent (β ξ : ℕ → Ω → ℝ) (K : ℕ) (n : ℕ) : Set Ω :=
  {ω | rsCumNoise β ξ (n + 1) ω ≤ K}

private lemma measurableSet_rsActiveEvent
    (hβ : StronglyAdapted ℱ β) (hξ : StronglyAdapted ℱ ξ) (K n : ℕ) :
    MeasurableSet[ℱ n] (rsActiveEvent β ξ K n) :=
  measurableSet_le (stronglyMeasurable_rsCumNoise_succ hβ hξ n).measurable measurable_const

private lemma integrable_indicator_rsCumNoise_term [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) :
    Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * ξ n ω)) μ := by
  have hmeas_E : MeasurableSet[ℱ n] (rsActiveEvent β ξ K n) :=
    measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K n
  have hmeas : StronglyMeasurable[ℱ n] ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * ξ n ω)) :=
    ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β n).mul
      (h.stronglyAdapted_ξ n)).indicator hmeas_E
  refine (integrable_const (K : ℝ)).mono' (hmeas.mono (ℱ.le n)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ rsActiveEvent β ξ K n
  · rw [indicator_of_mem hω, Real.norm_of_nonneg
      (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) (hξ0 n ω))]
    have hA_le : rsCumNoise β ξ (n + 1) ω ≤ K := hω
    rw [rsCumNoise_succ] at hA_le
    linarith [rsCumNoise_nonneg hβ0 hξ0 n ω]
  · rw [indicator_of_notMem hω, norm_zero]
    positivity

private lemma integrable_indicator_rsDissipation_term [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) :
    Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * D n ω)) μ := by
  have hmeas_E : MeasurableSet[ℱ n] (rsActiveEvent β ξ K n) :=
    measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K n
  have hmeas : StronglyMeasurable[ℱ n] ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * D n ω)) :=
    ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β n).mul
      (h.stronglyAdapted_D n)).indicator hmeas_E
  have hPV_int : Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β n ω * V n ω)) μ :=
    (integrable_rsIntegratingFactor_mul_V h hβ0 n).indicator (ℱ.le n _ hmeas_E)
  have hPξ_int : Integrable ((rsActiveEvent β ξ K n).indicator
      (fun ω ↦ rsIntegratingFactor β (n + 1) ω * ξ n ω)) μ :=
    integrable_indicator_rsCumNoise_term h hβ0 hξ0 K n
  have hcond_nonneg : 0 ≤ᵐ[μ]
      μ[fun ω ↦ rsIntegratingFactor β (n + 1) ω * V (n + 1) ω | ℱ n] := by
    refine condExp_nonneg ?_
    filter_upwards [h.ae_nonneg_V (n + 1)] with ω hω
    exact mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) hω
  refine (hPV_int.add hPξ_int).mono' (hmeas.mono (ℱ.le n)).aestronglyMeasurable ?_
  filter_upwards [hcond_nonneg, condExp_rsIntegratingFactor_succ_mul_V_le h hβ0 n] with ω h0 hle
  by_cases hω : ω ∈ rsActiveEvent β ξ K n
  · simp only [Pi.add_apply, indicator_of_mem hω, Real.norm_of_nonneg
      (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (n + 1) ω) (hD0 n ω))]
    simp only [Pi.zero_apply] at h0
    linarith
  · simp [hω]

private noncomputable def rsLocalizedProcess (V β D ξ : ℕ → Ω → ℝ) (K : ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  V 0 ω + K + ∑ k ∈ range n, (rsActiveEvent β ξ K k).indicator
    (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω' -
      rsIntegratingFactor β k ω' * V k ω' +
      rsIntegratingFactor β (k + 1) ω' * D k ω' -
      rsIntegratingFactor β (k + 1) ω' * ξ k ω') ω

private lemma rsLocalizedProcess_zero (V β D ξ : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    rsLocalizedProcess V β D ξ K 0 ω = V 0 ω + K := by
  simp [rsLocalizedProcess]

private lemma rsLocalizedProcess_succ (V β D ξ : ℕ → Ω → ℝ) (K n : ℕ) (ω : Ω) :
    rsLocalizedProcess V β D ξ K (n + 1) ω =
      rsLocalizedProcess V β D ξ K n ω +
        (rsActiveEvent β ξ K n).indicator
          (fun ω' ↦ rsIntegratingFactor β (n + 1) ω' * V (n + 1) ω' -
            rsIntegratingFactor β n ω' * V n ω' +
            rsIntegratingFactor β (n + 1) ω' * D n ω' -
            rsIntegratingFactor β (n + 1) ω' * ξ n ω') ω := by
  rw [rsLocalizedProcess, sum_range_succ, ← add_assoc, ← rsLocalizedProcess]

private lemma rsLocalizedProcess_eq_of_forall_mem
    (K n : ℕ) (ω : Ω) (hmem : ∀ k < n, ω ∈ rsActiveEvent β ξ K k) :
    rsLocalizedProcess V β D ξ K n ω =
      rsIntegratingFactor β n ω * V n ω +
        (∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * D k ω) +
        ((K : ℝ) - rsCumNoise β ξ n ω) := by
  induction n with
  | zero =>
    rw [rsLocalizedProcess_zero, rsIntegratingFactor_zero, one_mul, sum_range_zero,
      rsCumNoise_zero, add_zero, sub_zero]
  | succ m ih =>
    rw [rsLocalizedProcess_succ, ih (fun k hk ↦ hmem k (Nat.lt_succ_of_lt hk)),
      indicator_of_mem (hmem m (Nat.lt_succ_self m)), sum_range_succ, rsCumNoise_succ]
    ring

private lemma exists_stopped_index_rsLocalizedProcess
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) (ω : Ω) :
    ∃ r ≤ n,
      rsLocalizedProcess V β D ξ K n ω =
        rsIntegratingFactor β r ω * V r ω +
          (∑ k ∈ range r, rsIntegratingFactor β (k + 1) ω * D k ω) +
          ((K : ℝ) - rsCumNoise β ξ r ω) ∧
      rsCumNoise β ξ r ω ≤ K ∧
      (r < n → ω ∉ rsActiveEvent β ξ K r) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_, fun hlt ↦ (Nat.not_lt_zero 0 hlt).elim⟩
    · rw [rsLocalizedProcess_zero, rsIntegratingFactor_zero, one_mul, sum_range_zero,
        rsCumNoise_zero, add_zero, sub_zero]
    · rw [rsCumNoise_zero]
      positivity
  | succ m ih =>
    obtain ⟨r, hrm, heq, hAr, hstop⟩ := ih
    rcases lt_or_eq_of_le hrm with hlt | rfl
    · have hnot_r : ω ∉ rsActiveEvent β ξ K r := hstop hlt
      have hnot_m : ω ∉ rsActiveEvent β ξ K m := fun hm ↦
        hnot_r ((rsCumNoise_mono hβ0 hξ0 ω (Nat.succ_le_succ hlt.le)).trans hm)
      refine ⟨r, hrm.trans m.le_succ, ?_, hAr, fun _ ↦ hnot_r⟩
      rw [rsLocalizedProcess_succ, indicator_of_notMem hnot_m, add_zero, heq]
    · by_cases hm : ω ∈ rsActiveEvent β ξ K r
      · refine ⟨r + 1, le_rfl, ?_, hm, fun hlt ↦ (Nat.lt_irrefl (r + 1) hlt).elim⟩
        rw [rsLocalizedProcess_succ, indicator_of_mem hm, heq, sum_range_succ, rsCumNoise_succ]
        ring
      · refine ⟨r, r.le_succ, ?_, hAr, fun _ ↦ hm⟩
        rw [rsLocalizedProcess_succ, indicator_of_notMem hm, add_zero, heq]

private lemma ae_nonneg_rsLocalizedProcess
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K n : ℕ) :
    0 ≤ᵐ[μ] rsLocalizedProcess V β D ξ K n := by
  filter_upwards [ae_all_iff.mpr h.ae_nonneg_V] with ω hVω
  simp only [Pi.zero_apply] at hVω ⊢
  obtain ⟨r, _, heq, hAr, _⟩ := exists_stopped_index_rsLocalizedProcess hβ0 hξ0 K n ω
  rw [heq]
  have h1 : 0 ≤ rsIntegratingFactor β r ω * V r ω :=
    mul_nonneg (rsIntegratingFactor_nonneg hβ0 r ω) (hVω r)
  have h2 : 0 ≤ ∑ k ∈ range r, rsIntegratingFactor β (k + 1) ω * D k ω :=
    sum_nonneg fun k _ ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hD0 k ω)
  linarith [sub_nonneg.mpr hAr]

private lemma supermartingale_rsLocalizedProcess [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (K : ℕ) :
    Supermartingale (rsLocalizedProcess V β D ξ K) ℱ μ := by
  let R : ℕ → Ω → ℝ := fun k ↦ (rsActiveEvent β ξ K k).indicator
    (fun ω ↦ rsIntegratingFactor β k ω * V k ω -
      rsIntegratingFactor β (k + 1) ω * D k ω +
      rsIntegratingFactor β (k + 1) ω * ξ k ω)
  have hR_meas : ∀ k, StronglyMeasurable[ℱ k] (R k) := fun k ↦
    (((stronglyMeasurable_rsIntegratingFactor h.stronglyAdapted_β k).mul
      (h.stronglyAdapted_V k)).sub
      ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β k).mul
        (h.stronglyAdapted_D k)) |>.add
      ((stronglyMeasurable_rsIntegratingFactor_succ h.stronglyAdapted_β k).mul
        (h.stronglyAdapted_ξ k))).indicator
      (measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k)
  have hR_int : ∀ k, Integrable (R k) μ := fun k ↦ by
    have hE := measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k
    have h1 := (integrable_rsIntegratingFactor_mul_V h hβ0 k).indicator (ℱ.le k _ hE)
    have h2 := integrable_indicator_rsDissipation_term h hβ0 hD0 hξ0 K k
    have h3 := integrable_indicator_rsCumNoise_term h hβ0 hξ0 K k
    refine (h1.sub h2 |>.add h3).congr (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ rsActiveEvent β ξ K k <;> simp [R, hω]
  have hPV_succ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      ((rsActiveEvent β ξ K k).indicator
        (fun ω ↦ rsIntegratingFactor β (k + 1) ω * V (k + 1) ω)) := fun k ↦
    ((stronglyMeasurable_rsIntegratingFactor h.stronglyAdapted_β (k + 1)).mul
      (h.stronglyAdapted_V (k + 1))).indicator
      (ℱ.mono k.le_succ _ (measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k))
  have hPV_succ_int : ∀ k, Integrable ((rsActiveEvent β ξ K k).indicator
      (fun ω ↦ rsIntegratingFactor β (k + 1) ω * V (k + 1) ω)) μ := fun k ↦
    (integrable_rsIntegratingFactor_mul_V h hβ0 (k + 1)).indicator
      (ℱ.le k _ (measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k))
  have hstep_eq : ∀ k ω, rsLocalizedProcess V β D ξ K (k + 1) ω -
      rsLocalizedProcess V β D ξ K k ω =
      (rsActiveEvent β ξ K k).indicator
        (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω') ω - R k ω := fun k ω ↦ by
    rw [rsLocalizedProcess_succ, add_sub_cancel_left]
    by_cases hω : ω ∈ rsActiveEvent β ξ K k
    · simp only [R, indicator_of_mem hω]; ring
    · simp [R, hω]
  have hadp : StronglyAdapted ℱ (rsLocalizedProcess V β D ξ K) := by
    intro n
    induction n with
    | zero =>
      exact funext (rsLocalizedProcess_zero V β D ξ K) ▸
        (h.stronglyAdapted_V 0).add stronglyMeasurable_const
    | succ k ih =>
      have hsucc : rsLocalizedProcess V β D ξ K (k + 1) =
          fun ω ↦ rsLocalizedProcess V β D ξ K k ω +
            ((rsActiveEvent β ξ K k).indicator
              (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω') ω - R k ω) :=
        funext fun ω ↦ by linarith [hstep_eq k ω]
      exact hsucc ▸ (ih.mono (ℱ.mono k.le_succ)).add
        ((hPV_succ_meas k).sub ((hR_meas k).mono (ℱ.mono k.le_succ)))
  have hint : ∀ n, Integrable (rsLocalizedProcess V β D ξ K n) μ := by
    intro n
    induction n with
    | zero =>
      exact funext (rsLocalizedProcess_zero V β D ξ K) ▸
        (h.integrable_V 0).add (integrable_const (K : ℝ))
    | succ k ih =>
      have hsucc : rsLocalizedProcess V β D ξ K (k + 1) =
          fun ω ↦ rsLocalizedProcess V β D ξ K k ω +
            ((rsActiveEvent β ξ K k).indicator
              (fun ω' ↦ rsIntegratingFactor β (k + 1) ω' * V (k + 1) ω') ω - R k ω) :=
        funext fun ω ↦ by linarith [hstep_eq k ω]
      exact hsucc ▸ ih.add ((hPV_succ_int k).sub (hR_int k))
  refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
  have hsub_eq : rsLocalizedProcess V β D ξ K k - rsLocalizedProcess V β D ξ K (k + 1) =
      R k - (rsActiveEvent β ξ K k).indicator
        (fun ω ↦ rsIntegratingFactor β (k + 1) ω * V (k + 1) ω) :=
    funext fun ω ↦ by simp only [Pi.sub_apply]; linarith [hstep_eq k ω]
  rw [hsub_eq]
  have hE := measurableSet_rsActiveEvent h.stronglyAdapted_β h.stronglyAdapted_ξ K k
  have hR_cond : μ[R k | ℱ k] = R k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hR_meas k) (hR_int k)
  filter_upwards [condExp_sub (hR_int k) (hPV_succ_int k) (ℱ k),
    condExp_indicator (integrable_rsIntegratingFactor_mul_V h hβ0 (k + 1)) hE,
    condExp_rsIntegratingFactor_succ_mul_V_le h hβ0 k] with ω hsub h_ind hle
  simp only [Pi.zero_apply, Pi.sub_apply] at hsub h_ind ⊢
  rw [hsub, hR_cond, h_ind]
  by_cases hω : ω ∈ rsActiveEvent β ξ K k
  · simp only [R, indicator_of_mem hω]; linarith
  · simp [R, hω]

private lemma exists_ge_one_and_tendsto_prod_one_add
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα_sum : Summable α) :
    ∃ B ≥ 1, (∀ n, (∏ k ∈ range n, (1 + α k)) ≤ B) ∧
      Tendsto (fun n ↦ ∏ k ∈ range n, (1 + α k)) atTop (𝓝 B) := by
  let Q : ℕ → ℝ := fun n ↦ ∏ k ∈ range n, (1 + α k)
  have hQ_pos : ∀ n, 0 < Q n := fun n ↦
    Finset.prod_pos fun k _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (hα0 k)
  have hQ_mono : Monotone Q := monotone_nat_of_le_succ fun n ↦ by
    dsimp [Q]
    rw [prod_range_succ]
    exact le_mul_of_one_le_right (hQ_pos n).le (le_add_of_nonneg_right (hα0 n))
  have hQ_bdd : BddAbove (Set.range Q) := by
    refine ⟨Real.exp (∑' k, α k), ?_⟩
    rintro _ ⟨n, rfl⟩
    calc Q n = ∏ k ∈ range n, (1 + α k) := rfl
      _ ≤ ∏ k ∈ range n, Real.exp (α k) :=
          Finset.prod_le_prod₀ (fun k _ ↦ add_nonneg zero_le_one (hα0 k))
            fun k _ ↦ by linarith [Real.add_one_le_exp (α k)]
      _ = Real.exp (∑ k ∈ range n, α k) := (Real.exp_sum (range n) α).symm
      _ ≤ Real.exp (∑' k, α k) :=
          Real.exp_le_exp.mpr (hα_sum.sum_le_tsum (range n) fun k _ ↦ hα0 k)
  refine ⟨⨆ n, Q n, ?_, fun n ↦ le_ciSup hQ_bdd n, tendsto_atTop_ciSup hQ_mono hQ_bdd⟩
  have h0 : Q 0 = 1 := prod_range_zero _
  exact h0 ▸ le_ciSup hQ_bdd 0

private lemma ae_summable_and_exists_tendsto_on_event_of_nonneg [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hD0 : ∀ n ω, 0 ≤ D n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω) → Summable (fun n ↦ ξ n ω) →
      Summable (fun n ↦ D n ω) ∧ ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  have hZ_conv : ∀ K : ℕ, ∀ᵐ ω ∂μ, ∃ z ≥ 0,
      Tendsto (fun n ↦ rsLocalizedProcess V β D ξ K n ω) atTop (𝓝 z) := fun K ↦
    supermartingale_exists_nonneg_ae_tendsto
      (supermartingale_rsLocalizedProcess h hβ0 hD0 hξ0 K)
      (ae_nonneg_rsLocalizedProcess h hβ0 hD0 hξ0 K)
  filter_upwards [ae_all_iff.mpr h.ae_nonneg_V, ae_all_iff.mpr hZ_conv] with ω hVω hZω
    hβ_sum hξ_sum
  simp only [Pi.zero_apply] at hVω
  have hPξ_sum : Summable (fun k ↦ rsIntegratingFactor β (k + 1) ω * ξ k ω) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hξ0 k ω))
      (fun k ↦ mul_le_of_le_one_left (hξ0 k ω) (rsIntegratingFactor_le_one hβ0 (k + 1) ω))
      hξ_sum
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω)
  have hmem_all : ∀ k, ω ∈ rsActiveEvent β ξ K k := fun k ↦
    (hPξ_sum.sum_le_tsum (range (k + 1)) fun i _ ↦
      mul_nonneg (rsIntegratingFactor_nonneg hβ0 (i + 1) ω) (hξ0 i ω)).trans hK
  obtain ⟨z, _, hz⟩ := hZω K
  let W : ℕ → ℝ := fun n ↦ rsIntegratingFactor β n ω * V n ω +
    ∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * D k ω
  have hW_eq : W = fun n ↦ rsLocalizedProcess V β D ξ K n ω -
      ((K : ℝ) - rsCumNoise β ξ n ω) := funext fun n ↦ by
    rw [rsLocalizedProcess_eq_of_forall_mem K n ω (fun k _ ↦ hmem_all k)]
    dsimp [W]; ring
  have hW_tendsto : Tendsto W atTop
      (𝓝 (z - ((K : ℝ) - ∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω))) :=
    hW_eq ▸ hz.sub (tendsto_const_nhds.sub hPξ_sum.hasSum.tendsto_sum_nat)
  obtain ⟨M, hM⟩ := hW_tendsto.bddAbove_range
  have hPD_sum : Summable (fun k ↦ rsIntegratingFactor β (k + 1) ω * D k ω) := by
    refine summable_of_sum_range_le
      (fun k ↦ mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hD0 k ω)) (c := M)
      fun n ↦ ?_
    have hWn : W n ≤ M := hM (Set.mem_range_self n)
    dsimp [W] at hWn
    linarith [mul_nonneg (rsIntegratingFactor_nonneg hβ0 n ω) (hVω n)]
  have hPV_tendsto : Tendsto (fun n ↦ rsIntegratingFactor β n ω * V n ω) atTop
      (𝓝 (z - ((K : ℝ) - ∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω) -
        ∑' k, rsIntegratingFactor β (k + 1) ω * D k ω)) := by
    have hsub : (fun n ↦ rsIntegratingFactor β n ω * V n ω) =
        fun n ↦ W n - ∑ k ∈ range n, rsIntegratingFactor β (k + 1) ω * D k ω :=
      funext fun n ↦ by dsimp [W]; ring
    exact hsub ▸ hW_tendsto.sub hPD_sum.hasSum.tendsto_sum_nat
  obtain ⟨B, _, hQ_le, hQ_tendsto⟩ :=
    exists_ge_one_and_tendsto_prod_one_add (fun k ↦ hβ0 k ω) hβ_sum
  have hQP : ∀ n, (∏ k ∈ range n, (1 + β k ω)) * rsIntegratingFactor β n ω = 1 := fun n ↦ by
    rw [rsIntegratingFactor, prod_inv_distrib, mul_inv_cancel₀]
    exact prod_ne_zero_iff.mpr fun k _ ↦ by linarith [hβ0 k ω]
  have hD_sum : Summable (fun k ↦ D k ω) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hD0 k ω) (fun k ↦ ?_) (hPD_sum.mul_left B)
    calc D k ω = (∏ i ∈ range (k + 1), (1 + β i ω)) *
        (rsIntegratingFactor β (k + 1) ω * D k ω) := by
          rw [← mul_assoc, hQP (k + 1), one_mul]
      _ ≤ B * (rsIntegratingFactor β (k + 1) ω * D k ω) :=
          mul_le_mul_of_nonneg_right (hQ_le (k + 1))
            (mul_nonneg (rsIntegratingFactor_nonneg hβ0 (k + 1) ω) (hD0 k ω))
  have hV_tendsto : Tendsto (fun n ↦ V n ω) atTop
      (𝓝 (B * (z - ((K : ℝ) - ∑' k, rsIntegratingFactor β (k + 1) ω * ξ k ω) -
        ∑' k, rsIntegratingFactor β (k + 1) ω * D k ω))) := by
    have hV_eq : (fun n ↦ V n ω) =
        fun n ↦ (∏ k ∈ range n, (1 + β k ω)) * (rsIntegratingFactor β n ω * V n ω) :=
      funext fun n ↦ by rw [← mul_assoc, hQP n, one_mul]
    exact hV_eq ▸ hQ_tendsto.mul hPV_tendsto
  exact ⟨hD_sum, _, ge_of_tendsto' hV_tendsto hVω, hV_tendsto⟩

private lemma ae_summable_and_exists_tendsto_on_event [IsFiniteMeasure μ]
    (h : IsAlmostSupermartingale V β D ξ ℱ μ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω) → Summable (fun n ↦ ξ n ω) →
      Summable (fun n ↦ D n ω) ∧ ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  let β' : ℕ → Ω → ℝ := fun n ω ↦ max (β n ω) 0
  let D' : ℕ → Ω → ℝ := fun n ω ↦ max (D n ω) 0
  let ξ' : ℕ → Ω → ℝ := fun n ω ↦ max (ξ n ω) 0
  have hβ_eq : ∀ n, β n =ᵐ[μ] β' n := fun n ↦ by
    filter_upwards [h.ae_nonneg_β n] with ω hω using (max_eq_left hω).symm
  have hD_eq : ∀ n, D n =ᵐ[μ] D' n := fun n ↦ by
    filter_upwards [h.ae_nonneg_D n] with ω hω using (max_eq_left hω).symm
  have hξ_eq : ∀ n, ξ n =ᵐ[μ] ξ' n := fun n ↦ by
    filter_upwards [h.ae_nonneg_ξ n] with ω hω using (max_eq_left hω).symm
  have h' : IsAlmostSupermartingale V β' D' ξ' ℱ μ :=
    h.congr h.stronglyAdapted_V
      (fun n ↦ @StronglyMeasurable.sup _ _ _ _ (ℱ n) _ _ _
        (h.stronglyAdapted_β n) stronglyMeasurable_const)
      (fun n ↦ @StronglyMeasurable.sup _ _ _ _ (ℱ n) _ _ _
        (h.stronglyAdapted_D n) stronglyMeasurable_const)
      (fun n ↦ @StronglyMeasurable.sup _ _ _ _ (ℱ n) _ _ _
        (h.stronglyAdapted_ξ n) stronglyMeasurable_const)
      (fun _ ↦ EventuallyEq.rfl) hβ_eq hD_eq hξ_eq
  filter_upwards [ae_summable_and_exists_tendsto_on_event_of_nonneg h'
      (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _),
    ae_all_iff.mpr hβ_eq, ae_all_iff.mpr hD_eq, ae_all_iff.mpr hξ_eq] with ω hω hβω hDω hξω
    hβ_sum hξ_sum
  obtain ⟨hD'_sum, hV_conv⟩ :=
    hω (by simpa only [← hβω] using hβ_sum) (by simpa only [← hξω] using hξ_sum)
  exact ⟨by simpa only [hDω] using hD'_sum, hV_conv⟩

/-- **Robbins–Siegmund almost-supermartingale convergence theorem**: for adapted processes
`(V, β, D, ξ)` on a finite measure space with `V n` integrable, `V n, β n, D n, ξ n ≥ 0` a.e.,
`μ[V (n + 1) | ℱ n] ≤ᵐ[μ] (1 + β n) * V n - D n + ξ n`, and a.e. summable `β` and `ξ`, the
dissipation series `∑ n, D n` converges a.e. and `V n` converges a.e. to a finite nonnegative
limit `v ≥ 0`. -/
theorem robbinsSiegmund_ae_summable_and_exists_tendsto [IsFiniteMeasure μ]
    (hV_adp : StronglyAdapted ℱ V) (hβ_adp : StronglyAdapted ℱ β)
    (hD_adp : StronglyAdapted ℱ D) (hξ_adp : StronglyAdapted ℱ ξ)
    (hV_int : ∀ n, Integrable (V n) μ)
    (hV_nn : ∀ n, 0 ≤ᵐ[μ] V n) (hβ_nn : ∀ n, 0 ≤ᵐ[μ] β n)
    (hD_nn : ∀ n, 0 ≤ᵐ[μ] D n) (hξ_nn : ∀ n, 0 ≤ᵐ[μ] ξ n)
    (hcond : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + β n ω) * V n ω - D n ω + ξ n ω)
    (hβ : ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω)) (hξ : ∀ᵐ ω ∂μ, Summable (fun n ↦ ξ n ω)) :
    (∀ᵐ ω ∂μ, Summable (fun n ↦ D n ω)) ∧
      ∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
  have hASM : IsAlmostSupermartingale V β D ξ ℱ μ :=
    ⟨hV_adp, hβ_adp, hD_adp, hξ_adp, hV_int, hV_nn, hβ_nn, hD_nn, hξ_nn, hcond⟩
  refine eventually_and.mp ?_
  filter_upwards [ae_summable_and_exists_tendsto_on_event hASM, hβ, hξ] with ω hω hβω hξω
  exact hω hβω hξω

end RobbinsSiegmundTheorem

end Papers.arxiv_2303_11789
