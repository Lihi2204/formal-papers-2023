module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.CovarianceHS
public import Papers.arxiv_2306_11704.FunctionalDelta
public import PaperLib.Statistics.Survival.KaplanMeier.UniformRate

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reverse Kaplan--Meier IPCW Weights and Tight `O_p(n^{-1/2})` Covariance Operator Rates

Formalization of Section 5.1 / 5.3 (`Chapter1.tex` lines 542--544, 575--580, 703--706) of *Causal
survival embeddings: non-parametric counterfactual inference under censoring* (`arXiv:2306.11704v1`)
under standard Lean axioms:

- `reverseKaplanMeier` and `ipcwSampleWeights`, with deterministic uncensored positivity
  (`reverseKaplanMeier_pos_of_uncensored`, `ipcwSampleWeights_nonneg`).
- Uniform `O_p(n_k^{-1/2})` reciprocal convergence rate (`isBigOInProbability_reverseKM_inv_sub`)
  and universal Hilbert empirical mean rate (`isBigOInProbability_norm_iid_hilbertMean_sub`).
- Master IPCW Hilbert-space empirical mean rate (`isBigOInProbability_ipcw_hilbertMean_sub`),
  specializing to:
  1. `|n_k⁻¹ ∑ W_i - 1| = O_p(n_k^{-1/2})`, `n_k⁻¹ ∑ W_i - 1 = o_p(1)` (Erratum 6b repair),
     and `n_k⁻¹ ∑ W_i = O_p(1)` (`isBigOInProbability_ipcwWeightMean_sub_one`).
  2. `‖n_k⁻¹ ∑ W_i (k(·, X_i) - μ_{X⁰})‖_G = O_p(n_k^{-1/2})` and
     `‖n_k⁻¹ ∑ W_i (l(·, T*_i) - μ_{T⁰})‖_H = O_p(n_k^{-1/2})` (`L703`).
  3. Tight covariance operator rates `\label{t1}` (`isBigOInProbability_empCovOpXX_sub_covOpSelf`)
     and `\label{t2}` (`isBigOInProbability_empCovOpTX_sub_covOp`) in both Hilbert--Schmidt and
     operator norms (`L575--580`, `L705--706`).
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

/-! ### Reverse Kaplan--Meier IPCW Weights and Master Hilbert Empirical Process -/

section ReverseKMAndIPCW

/-- Marginal reverse Kaplan--Meier survival estimator `Ĝ_0(t)` obtained by flipping the event
indicators `δ_i ↦ !δ_i` (`Chapter1.tex` line 542). -/
noncomputable def reverseKaplanMeier {n : ℕ} (tStar : Fin n → ℝ) (δ : Fin n → Bool)
    (t : ℝ) : ℝ :=
  ProbabilityTheory.kaplanMeier tStar (fun i ↦ !δ i) t

/-- Definitional unfolding of `reverseKaplanMeier`. -/
theorem reverseKaplanMeier_def {n : ℕ} (tStar : Fin n → ℝ) (δ : Fin n → Bool) (t : ℝ) :
    reverseKaplanMeier tStar δ t =
      ProbabilityTheory.kaplanMeier tStar (fun i ↦ !δ i) t := by rfl

/-- Sample IPCW weights `W_i = Δ_i / Ĝ_0(T*_i)` (`0` when `δ_i = false`). -/
noncomputable def ipcwSampleWeights {n : ℕ} (tStar : Fin n → ℝ) (δ : Fin n → Bool)
    (i : Fin n) : ℝ :=
  if δ i then (reverseKaplanMeier tStar δ (tStar i))⁻¹ else 0

/-- Definitional unfolding of `ipcwSampleWeights`. -/
theorem ipcwSampleWeights_def {n : ℕ} (tStar : Fin n → ℝ) (δ : Fin n → Bool) (i : Fin n) :
    ipcwSampleWeights tStar δ i =
      if δ i then (reverseKaplanMeier tStar δ (tStar i))⁻¹ else 0 := by rfl

/-- **Deterministic Uncensored Positivity (Assumption `vi` sample well-posedness)**:
At every uncensored observation `δ i = true`, `0 < reverseKaplanMeier tStar δ (tStar i)`, so
`Ĝ_0(T*_i)⁻¹ < ∞` holds deterministically without extra sample-path assumptions. -/
theorem reverseKaplanMeier_pos_of_uncensored {n : ℕ} (tStar : Fin n → ℝ) (δ : Fin n → Bool)
    {i : Fin n} (hδ : δ i = true) :
    0 < reverseKaplanMeier tStar δ (tStar i) := by
  rw [reverseKaplanMeier_def, ProbabilityTheory.kaplanMeier_pos_iff]
  intro u _ hu
  rw [ProbabilityTheory.eventCountAt_def, ProbabilityTheory.atRiskCount_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1.symm.le
  · have hi_mem : i ∈ Finset.univ.filter (fun j ↦ u ≤ tStar j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩
    rw [← heq] at hi_mem
    have hfalse := (Finset.mem_filter.mp hi_mem).2.2
    simp [hδ] at hfalse

/-- Sample IPCW weights `ipcwSampleWeights tStar δ i` are always nonnegative. -/
theorem ipcwSampleWeights_nonneg {n : ℕ} (tStar : Fin n → ℝ) (δ : Fin n → Bool) (i : Fin n) :
    0 ≤ ipcwSampleWeights tStar δ i := by
  rw [ipcwSampleWeights_def]
  split_ifs with h
  · exact inv_nonneg.mpr (reverseKaplanMeier_pos_of_uncensored tStar δ h).le
  · exact le_rfl

private lemma ae_ne_of_indepFun_nullSingleton {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μC] [NullSingletonClass μC]
    (hInd : IndepFun C T P) (hC : HasLaw C μC P) (hT : HasLaw T μT P) :
    ∀ᵐ ω ∂P, C ω ≠ T ω := by
  rw [ae_iff]
  have hprod : HasLaw (fun ω ↦ (C ω, T ω)) (μC.prod μT) P := hInd.hasLaw_prod hC hT
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {ω : Ω | ¬ C ω ≠ T ω} = (fun ω ↦ (C ω, T ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
    ext ω; simp
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hC.aemeasurable.prodMk hT.aemeasurable)
    hdiag_meas, hprod.map_eq, Measure.prod_apply_symm hdiag_meas]
  simp

private lemma reverseKaplanMeier_eq_kaplanMeier_of_ne {Ω : Type*} {n : ℕ}
    {T C : Fin n → Ω → ℝ} {ω : Ω} (hne : ∀ i : Fin n, C i ω ≠ T i ω) :
    reverseKaplanMeier (fun i ↦ ProbabilityTheory.censoredTime (T i) (C i) ω)
        (fun i ↦ ProbabilityTheory.eventIndicator (T i) (C i) ω) =
      ProbabilityTheory.kaplanMeier (fun i ↦ ProbabilityTheory.censoredTime (C i) (T i) ω)
        (fun i ↦ ProbabilityTheory.eventIndicator (C i) (T i) ω) := by
  have ht : (fun i ↦ ProbabilityTheory.censoredTime (T i) (C i) ω) =
      fun i ↦ ProbabilityTheory.censoredTime (C i) (T i) ω :=
    funext fun i ↦ by
      rw [ProbabilityTheory.censoredTime_apply, ProbabilityTheory.censoredTime_apply, min_comm]
  have hδ : (fun i ↦ !ProbabilityTheory.eventIndicator (T i) (C i) ω) =
      fun i ↦ ProbabilityTheory.eventIndicator (C i) (T i) ω := by
    funext i
    rw [ProbabilityTheory.eventIndicator_apply, ProbabilityTheory.eventIndicator_apply]
    have hlt_iff : ¬ (T i ω ≤ C i ω) ↔ C i ω ≤ T i ω := by
      constructor
      · intro h; exact (lt_of_not_ge h).le
      · intro h hle; exact hne i (le_antisymm h hle)
    by_cases h : T i ω ≤ C i ω <;> simp [h, hlt_iff.mp, mt hlt_iff.mpr]
  ext t
  rw [reverseKaplanMeier_def, ht, hδ]

/-- **Uniform `O_p(n_k^{-1/2})` Rate for Reciprocal Reverse Kaplan--Meier (`Chapter1.tex` L542)**:
Under independent atomless control-arm censoring (`NullSingletonClass μC`) and positive horizon
product `0 < survivalFun μC τ * μT.real (Set.Ici τ)`, `sup_{t ≤ τ} |Ĝ_0(t)⁻¹ - G_0(t)⁻¹| =
O_p(n_k^{-1/2})`. -/
theorem isBigOInProbability_reverseKM_inv_sub
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μC] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (C k i ω, T k i ω)) (P k))
    (h_indep_CT : ∀ k i, IndepFun (C k i) (T k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k))
    (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ : 0 < ProbabilityTheory.survivalFun μC τ * μT.real (Set.Ici τ)) :
    IsBigOInProbability P
      (fun k ω ↦ sSup ((fun t : ℝ ↦
        |(reverseKaplanMeier (fun i ↦ ProbabilityTheory.censoredTime (T k i) (C k i) ω)
            (fun i ↦ ProbabilityTheory.eventIndicator (T k i) (C k i) ω) t)⁻¹ -
          (ProbabilityTheory.survivalFun μC t)⁻¹|) '' Set.Iic τ))
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  have hkm := ProbabilityTheory.isBigOInProbability_sup_inv_kaplanMeier_sub
    μC μT hn hn_top h_indep_pairs h_indep_CT h_law_C h_law_T hτ
  refine isBigOInProbability_of_ae_le hkm fun k ↦ ?_
  have hae_all : ∀ᵐ ω ∂(P k), ∀ i : Fin (n k), C k i ω ≠ T k i ω :=
    eventually_all.mpr fun i ↦ ae_ne_of_indepFun_nullSingleton (h_indep_CT k i)
      (h_law_C k i) (h_law_T k i)
  filter_upwards [hae_all] with ω hω
  have hrev : reverseKaplanMeier (fun i ↦ ProbabilityTheory.censoredTime (T k i) (C k i) ω)
        (fun i ↦ ProbabilityTheory.eventIndicator (T k i) (C k i) ω) =
      ProbabilityTheory.kaplanMeier (fun i ↦ ProbabilityTheory.censoredTime (C k i) (T k i) ω)
        (fun i ↦ ProbabilityTheory.eventIndicator (C k i) (T k i) ω) :=
    reverseKaplanMeier_eq_kaplanMeier_of_ne hω
  rw [hrev]

/-- **Universal i.i.d. Hilbert-Space Empirical Mean `O_p(n_k^{-1/2})` Rate**:
For any complete real inner product space `E` (without separability or Borel hypotheses on `E`) and
any bounded `AEStronglyMeasurable` map `Φ : α → E`, the i.i.d. empirical average converges at rate
`O_p(n_k^{-1/2})` in `E`-norm. -/
theorem isBigOInProbability_norm_iid_hilbertMean_sub
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Φ : α → E} (hΦ : AEStronglyMeasurable Φ ν) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ a, ‖Φ a‖ ≤ B)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    {U : ∀ k, Fin (n k) → Ω k → α}
    (h_indep : ∀ k, iIndepFun (U k) (P k))
    (h_law : ∀ k i, HasLaw (U k i) ν (P k)) :
    IsBigOInProbability P
      (fun k ω ↦ ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (U k i ω)) - ∫ a, Φ a ∂ν‖)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  have _ := hB0
  let m_E : E := ∫ a, Φ a ∂ν
  have hm_norm : ‖m_E‖ ≤ B :=
    (norm_integral_le_integral_norm Φ).trans
      ((integral_mono (Integrable.of_bound hΦ B (.of_forall hB)).norm (integrable_const B) hB).trans
        (by simp [probReal_univ]))
  let Ψ : α → E := fun a ↦ Φ a - m_E
  have hΨ_asm : AEStronglyMeasurable Ψ ν := hΦ.sub aestronglyMeasurable_const
  have hΨ_bd : ∀ a, ‖Ψ a‖ ≤ 2 * B := fun a ↦
    (norm_sub_le _ _).trans (by linarith [hB a, hm_norm])
  have hΨ_int : Integrable Ψ ν := Integrable.of_bound hΨ_asm (2 * B) (.of_forall hΨ_bd)
  have hΨ_mean : ∫ a, Ψ a ∂ν = 0 := by
    rw [integral_sub (Integrable.of_bound hΦ B (.of_forall hB)) (integrable_const m_E),
      integral_const, probReal_univ, one_smul, sub_self]
  refine isBigOInProbability_of_second_moment_le (C := (2 * B) ^ 2) (fun k ↦ ?_) (fun k ↦ ?_)
  · have hsum1 : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin (n k), Φ (U k i ω)) (P k) :=
      (Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin (n k))) fun i _ ↦
        ((h_law k i).map_eq ▸ hΦ).comp_aemeasurable (h_law k i).aemeasurable).congr
        (.of_forall fun ω ↦ by simp [Finset.sum_apply])
    have hsum_asm : AEStronglyMeasurable
        (fun ω ↦ (n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (U k i ω)) - m_E) (P k) :=
      (hsum1.const_smul (n k : ℝ)⁻¹).sub aestronglyMeasurable_const
    refine Integrable.of_bound (hsum_asm.norm.pow 2) ((2 * B) ^ 2) (.of_forall fun ω ↦ ?_)
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hsub : (n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (U k i ω)) - m_E =
        (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Ψ (U k i ω) := by
      simp only [Ψ, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne',
        one_smul]
    have hle_ω : ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (U k i ω)) - m_E‖ ≤ 2 * B := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n k : ℝ)⁻¹ * ‖∑ i : Fin (n k), Ψ (U k i ω)‖
          ≤ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖Ψ (U k i ω)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n k : ℝ)⁻¹ * ∑ _i : Fin (n k), (2 * B) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΨ_bd _)
              (inv_nonneg.mpr hn_pos.le)
        _ = 2 * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hle_ω 2
  · have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hpt : ∀ ω, ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (U k i ω)) - m_E‖ ^ 2 =
        (n k : ℝ)⁻¹ ^ 2 * ∑ i : Fin (n k), ∑ j : Fin (n k),
          ⟪Ψ (U k i ω), Ψ (U k j ω)⟫_ℝ := fun ω ↦ by
      have hsub : (n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (U k i ω)) - m_E =
          (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Ψ (U k i ω) := by
        simp only [Ψ, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne',
          one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
    have hinner_int : ∀ i j : Fin (n k),
        Integrable (fun ω ↦ ⟪Ψ (U k i ω), Ψ (U k j ω)⟫_ℝ) (P k) := fun i j ↦ by
      have hi_asm : AEStronglyMeasurable (fun ω ↦ Ψ (U k i ω)) (P k) :=
        ((h_law k i).map_eq ▸ hΨ_asm).comp_aemeasurable (h_law k i).aemeasurable
      have hj_asm : AEStronglyMeasurable (fun ω ↦ Ψ (U k j ω)) (P k) :=
        ((h_law k j).map_eq ▸ hΨ_asm).comp_aemeasurable (h_law k j).aemeasurable
      refine Integrable.of_bound (hi_asm.inner hj_asm) ((2 * B) ^ 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |⟪Ψ (U k i ω), Ψ (U k j ω)⟫_ℝ|
          ≤ ‖Ψ (U k i ω)‖ * ‖Ψ (U k j ω)‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * B) * (2 * B) :=
            mul_le_mul (hΨ_bd _) (hΨ_bd _) (norm_nonneg _) (by positivity)
        _ = (2 * B) ^ 2 := (sq _).symm
    have hoff : ∀ i j : Fin (n k), i ≠ j →
        ∫ ω, ⟪Ψ (U k i ω), Ψ (U k j ω)⟫_ℝ ∂(P k) = 0 := fun i j hij ↦ by
      have hprod : HasLaw (fun ω ↦ (U k i ω, U k j ω)) (ν.prod ν) (P k) :=
        ((h_indep k).indepFun hij).hasLaw_prod (h_law k i) (h_law k j)
      let φ2 : α × α → ℝ := fun p ↦ ⟪Ψ p.1, Ψ p.2⟫_ℝ
      have hφ2_asm : AEStronglyMeasurable φ2 (ν.prod ν) :=
        (hΨ_asm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).inner
          (hΨ_asm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      have hφ2_int : Integrable φ2 (ν.prod ν) :=
        Integrable.of_bound hφ2_asm ((2 * B) ^ 2) (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hΨ_bd _) (hΨ_bd _) (norm_nonneg _) (by positivity)).trans_eq
              (sq _).symm))
      calc ∫ ω, ⟪Ψ (U k i ω), Ψ (U k j ω)⟫_ℝ ∂(P k)
          = ∫ p, φ2 p ∂((P k).map (fun ω ↦ (U k i ω, U k j ω))) :=
            (integral_map hprod.aemeasurable (hprod.map_eq ▸ hφ2_asm)).symm
        _ = ∫ a, (∫ b, ⟪Ψ a, Ψ b⟫_ℝ ∂ν) ∂ν := by
            rw [hprod.map_eq, integral_prod φ2 hφ2_int]
        _ = ∫ a, ⟪Ψ a, ∫ b, Ψ b ∂ν⟫_ℝ ∂ν :=
            integral_congr_ae (.of_forall fun a ↦ by
              simpa only [innerSL_apply_apply] using
                (innerSL ℝ (Ψ a)).integral_comp_comm hΨ_int)
        _ = 0 := by simp [hΨ_mean]
    have hdiag : ∀ i : Fin (n k),
        ∫ ω, ∑ j : Fin (n k), ⟪Ψ (U k i ω), Ψ (U k j ω)⟫_ℝ ∂(P k) ≤ (2 * B) ^ 2 := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hinner_int i j, Finset.sum_eq_single i]
      · refine (integral_mono (hinner_int i i) (integrable_const ((2 * B) ^ 2)) fun ω ↦ ?_).trans
          (by simp [probReal_univ])
        rw [real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hΨ_bd _) 2
      · intro j _ hji; exact hoff i j hji.symm
      · simp
    rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hinner_int i j,
      show ((Real.sqrt (n k : ℝ))⁻¹) ^ 2 = (n k : ℝ)⁻¹ by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg (n k))]]
    calc (n k : ℝ)⁻¹ ^ 2 * ∑ i : Fin (n k), ∫ ω, ∑ j : Fin (n k),
            ⟪Ψ (U k i ω), Ψ (U k j ω)⟫_ℝ ∂(P k)
        ≤ (n k : ℝ)⁻¹ ^ 2 * ((n k : ℝ) * (2 * B) ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun i _ ↦ hdiag i).trans_eq (by simp)) (sq_nonneg _)
      _ = (2 * B) ^ 2 * (n k : ℝ)⁻¹ := by field_simp [hn_pos.ne']

/-- Bundled control-arm population & sample assumptions `(iv)`, `(v)`, and `(vi)` (`Chapter1.tex`
lines 539--544) for reverse Kaplan--Meier IPCW estimation on horizon `(-∞, τ]`. -/
structure ControlArmIPCWSetup {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop]
    [MeasurableSpace 𝒳] (P_pop : Measure Ω_pop) [IsProbabilityMeasure P_pop]
    (Z_pop : Ω_pop → Bool) (T_pop C_pop : Ω_pop → ℝ) (X_pop : Ω_pop → 𝒳)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (n : ℕ → ℕ)
    (T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ) (X_s : ∀ k, Fin (n k) → Ω k → 𝒳) (τ : ℝ) : Prop where
  /-- Control arm `{Z = false}` has positive probability. -/
  hZ0 : P_pop {ω | Z_pop ω = false} ≠ 0
  /-- Measurability of latent control-arm survival time `T⁰`. -/
  hT_meas : Measurable T_pop
  /-- Measurability of latent control-arm censoring time `C⁰`. -/
  hC_meas : Measurable C_pop
  /-- Measurability of covariate `X⁰`. -/
  hX_meas : Measurable X_pop
  /-- Atomless control-arm censoring distribution (`Erratum 4` sharp hypothesis). -/
  nullSingleton_C : NullSingletonClass ((armMeasure P_pop Z_pop false).map C_pop)
  /-- Assumption `(v)` part 1: `C ⟂ T | Z = 0`. -/
  indep_CT : IndepFun C_pop T_pop (armMeasure P_pop Z_pop false)
  /-- Assumption `(v)` part 2: `Δ ⟂ X | T, Z = 0`. -/
  condIndep_ΔX :
    (ProbabilityTheory.eventIndicator T_pop C_pop) ⟂ᵢ[T_pop, hT_meas; armMeasure P_pop Z_pop false]
      X_pop
  /-- Latent control survival support lies in `(-∞, τ]`. -/
  support_T_le_τ : (armMeasure P_pop Z_pop false) {ω | τ < T_pop ω} = 0
  /-- Assumption `(vi)` / Gill--Breslow--Crowley positivity at horizon `τ`:
  `0 < G_0(τ) * P(T⁰ ≥ τ | Z = 0)`. -/
  pos_horizon :
    0 < ProbabilityTheory.survivalFun ((armMeasure P_pop Z_pop false).map C_pop) τ *
      ((armMeasure P_pop Z_pop false).map T_pop).real (Set.Ici τ)
  /-- Positive control sample sizes `1 ≤ n_k`. -/
  hn : ∀ k, 1 ≤ n k
  /-- Growing control sample sizes `n_k → ∞`. -/
  hn_top : Tendsto n atTop atTop
  /-- Assumption `(iv)` (control arm): `(T_{k,i}, C_{k,i}, X_{k,i})` are mutually independent. -/
  indep_samples : ∀ k, iIndepFun (fun i ω ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) (P k)
  /-- Assumption `(iv)` (control arm): each `(T_{k,i}, C_{k,i}, X_{k,i})` has control-arm law. -/
  law_samples : ∀ k i, HasLaw (fun ω ↦ (T_s k i ω, C_s k i ω, X_s k i ω))
    ((armMeasure P_pop Z_pop false).map (fun ω ↦ (T_pop ω, C_pop ω, X_pop ω))) (P k)

/-- **Master IPCW Hilbert-Space Empirical Mean `O_p(n_k^{-1/2})` Rate**:
Under `ControlArmIPCWSetup`, for any complete real inner product space `E` and any bounded
`AEStronglyMeasurable` map `Ψ : 𝒳 × ℝ → E`, the reverse-Kaplan--Meier IPCW empirical average
`n_k⁻¹ ∑_{i=1}^{n_k} W_{k,i} • Ψ(X_{k,i}, T*_{k,i})` converges to `E[Ψ(X⁰, T⁰) | Z = 0]` at rate
`O_p(n_k^{-1/2})` in `E`-norm. -/
theorem isBigOInProbability_ipcw_hilbertMean_sub
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳} {τ : ℝ}
    (hS : ControlArmIPCWSetup P_pop Z_pop T_pop C_pop X_pop P n T_s C_s X_s τ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ψ : 𝒳 × ℝ → E}
    (hΨ : AEStronglyMeasurable Ψ ((armMeasure P_pop Z_pop false).map (fun ω ↦ (X_pop ω, T_pop ω))))
    {M_Ψ : ℝ} (hMΨ0 : 0 ≤ M_Ψ) (hMΨ : ∀ xt : 𝒳 × ℝ, ‖Ψ xt‖ ≤ M_Ψ) :
    let P0 := armMeasure P_pop Z_pop false
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ (X_s k i ω, tStar i)) -
          ∫ xt, Ψ xt ∂(P0.map (fun ω' ↦ (X_pop ω', T_pop ω')))‖)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  intro P0
  have : IsProbabilityMeasure P0 := isProbabilityMeasure_armMeasure hS.hZ0
  let μT : Measure ℝ := P0.map T_pop
  let μC : Measure ℝ := P0.map C_pop
  have : IsProbabilityMeasure μT :=
    (Measure.isProbabilityMeasure_map_iff hS.hT_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μC :=
    (Measure.isProbabilityMeasure_map_iff hS.hC_meas.aemeasurable).mpr inferInstance
  have : NullSingletonClass μC := hS.nullSingleton_C
  let ν : Measure (ℝ × ℝ × 𝒳) := P0.map (fun ω ↦ (T_pop ω, C_pop ω, X_pop ω))
  have htriple_meas : Measurable (fun ω ↦ (T_pop ω, C_pop ω, X_pop ω)) :=
    hS.hT_meas.prodMk (hS.hC_meas.prodMk hS.hX_meas)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff htriple_meas.aemeasurable).mpr inferInstance
  have hSτ_pos : 0 < ProbabilityTheory.survivalFun μC τ := by
    by_contra! hle
    have h0 : ProbabilityTheory.survivalFun μC τ = 0 :=
      le_antisymm hle (ProbabilityTheory.survivalFun_nonneg μC τ)
    have hpos := hS.pos_horizon
    change 0 < ProbabilityTheory.survivalFun μC τ * μT.real (Set.Ici τ) at hpos
    rw [h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  let g_inv : ℝ → ℝ := fun t ↦
    if t ≤ τ then (ProbabilityTheory.survivalFun μC t)⁻¹ else 0
  have hg_meas : Measurable g_inv :=
    Measurable.ite measurableSet_Iic
      ((Antitone.measurable (ProbabilityTheory.antitone_survivalFun μC)).inv) measurable_const
  let proj_XT : ℝ × ℝ × 𝒳 → 𝒳 × ℝ := fun tcx ↦ (tcx.2.2, tcx.1)
  have hproj_XT : Measurable proj_XT := measurable_snd.snd.prodMk measurable_fst
  have hmap_XT : ν.map proj_XT = P0.map (fun ω ↦ (X_pop ω, T_pop ω)) := by
    rw [Measure.map_map hproj_XT htriple_meas]; rfl
  let ev_set : Set (ℝ × ℝ × 𝒳) := {tcx | tcx.1 ≤ tcx.2.1}
  have hev_meas : MeasurableSet ev_set := measurableSet_le measurable_fst measurable_snd.fst
  let Φ : ℝ × ℝ × 𝒳 → E :=
    ev_set.indicator (fun tcx ↦ g_inv tcx.1 • Ψ (proj_XT tcx))
  have hΦ_asm : AEStronglyMeasurable Φ ν :=
    ((hg_meas.comp measurable_fst).aestronglyMeasurable.smul
      ((hmap_XT ▸ hΨ).comp_measurable hproj_XT)).indicator hev_meas
  have hΦ_bd : ∀ tcx : ℝ × ℝ × 𝒳, ‖Φ tcx‖ ≤ (ProbabilityTheory.survivalFun μC τ)⁻¹ * M_Ψ :=
    fun tcx ↦ by
      by_cases hev : tcx ∈ ev_set
      · dsimp [Φ]
        rw [Set.indicator_of_mem hev]
        dsimp [g_inv]
        split_ifs with htτ
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
            (ProbabilityTheory.survivalFun_nonneg μC _))]
          exact mul_le_mul (inv_anti₀ hSτ_pos (ProbabilityTheory.antitone_survivalFun μC htτ))
            (hMΨ _) (norm_nonneg _) (by positivity)
        · simp only [zero_smul, norm_zero]; positivity
      · dsimp [Φ]
        rw [Set.indicator_of_notMem hev, norm_zero]
        positivity
  have hmean_eq : ∫ tcx, Φ tcx ∂ν = ∫ xt, Ψ xt ∂(P0.map (fun ω ↦ (X_pop ω, T_pop ω))) := by
    have hpull : ∫ tcx, Φ tcx ∂ν = ∫ ω, Φ (T_pop ω, C_pop ω, X_pop ω) ∂P0 :=
      integral_map htriple_meas.aemeasurable hΦ_asm
    let φ_TX : ℝ × 𝒳 → E := fun tx ↦ Ψ (tx.2, tx.1)
    have hswap_map : (P0.map (fun ω ↦ (T_pop ω, X_pop ω))).map Prod.swap =
        P0.map (fun ω ↦ (X_pop ω, T_pop ω)) := by
      rw [Measure.map_map measurable_swap (hS.hT_meas.prodMk hS.hX_meas)]; rfl
    have hφ_asm : AEStronglyMeasurable φ_TX (P0.map (fun ω ↦ (T_pop ω, X_pop ω))) :=
      (hswap_map ▸ hΨ).comp_measurable measurable_swap
    have hφ_int : Integrable φ_TX (P0.map (fun ω ↦ (T_pop ω, X_pop ω))) :=
      Integrable.of_bound hφ_asm M_Ψ (.of_forall fun tx ↦ hMΨ (tx.2, tx.1))
    have hae_T_le : ∀ᵐ tx ∂(P0.map (fun ω ↦ (T_pop ω, X_pop ω))), tx.1 ≤ τ := by
      rw [ae_iff, show {tx : ℝ × 𝒳 | ¬ tx.1 ≤ τ} = {tx : ℝ × 𝒳 | τ < tx.1} by ext tx; simp,
        Measure.map_apply (hS.hT_meas.prodMk hS.hX_meas)
          (measurableSet_lt measurable_const measurable_fst)]
      exact hS.support_T_le_τ
    have hae_prop := censoringPropensity_ae_eq_survivalFun hS.hZ0 hS.hT_meas hS.hC_meas
      hS.hX_meas hS.indep_CT hS.condIndep_ΔX
    have hae_pos : ∀ᵐ tx ∂(P0.map (fun ω ↦ (T_pop ω, X_pop ω))),
        0 < censoringPropensity P_pop Z_pop T_pop C_pop X_pop tx := by
      filter_upwards [hae_prop, hae_T_le] with tx htx ht_le
      rw [htx]
      exact hSτ_pos.trans_le (ProbabilityTheory.antitone_survivalFun μC ht_le)
    have hipcw := ipcw_integral_eq hS.hT_meas hS.hC_meas hS.hX_meas hae_pos hφ_int
    have hunc_abs : uncensoredControlLaw P_pop Z_pop T_pop C_pop X_pop ≪
        P0.map (fun ω ↦ (T_pop ω, X_pop ω)) := by
      rw [uncensoredControlLaw_eq_withDensity P_pop Z_pop hS.hT_meas hS.hC_meas hS.hX_meas]
      exact withDensity_absolutelyContinuous _ _
    have hunc_congr :
        ∫ tx, (censoringPropensity P_pop Z_pop T_pop C_pop X_pop tx)⁻¹ • φ_TX tx
            ∂(uncensoredControlLaw P_pop Z_pop T_pop C_pop X_pop) =
          ∫ tx, g_inv tx.1 • φ_TX tx ∂(uncensoredControlLaw P_pop Z_pop T_pop C_pop X_pop) := by
      refine integral_congr_ae ?_
      filter_upwards [hunc_abs.ae_le hae_prop, hunc_abs.ae_le hae_T_le] with tx htx ht_le
      simp [g_inv, ht_le, htx, μC, P0]
    have hunc_pull :
        ∫ tx, g_inv tx.1 • φ_TX tx ∂(uncensoredControlLaw P_pop Z_pop T_pop C_pop X_pop) =
          ∫ ω, Φ (T_pop ω, C_pop ω, X_pop ω) ∂P0 := by
      rw [uncensoredControlLaw_eq_map_latent P_pop Z_pop hS.hT_meas hS.hC_meas X_pop]
      have hsΔ : MeasurableSet {ω | ProbabilityTheory.eventIndicator T_pop C_pop ω = true} :=
        ProbabilityTheory.measurable_eventIndicator hS.hT_meas hS.hC_meas
          (measurableSet_singleton true)
      have hgφ_asm : AEStronglyMeasurable (fun tx : ℝ × 𝒳 ↦ g_inv tx.1 • φ_TX tx)
          ((P0.restrict {ω | ProbabilityTheory.eventIndicator T_pop C_pop ω = true}).map
            (fun ω ↦ (T_pop ω, X_pop ω))) := by
        have hle_map : (P0.restrict {ω | ProbabilityTheory.eventIndicator T_pop C_pop ω = true}).map
            (fun ω ↦ (T_pop ω, X_pop ω)) ≤ P0.map (fun ω ↦ (T_pop ω, X_pop ω)) :=
          Measure.map_mono Measure.restrict_le_self (hS.hT_meas.prodMk hS.hX_meas)
        exact ((hg_meas.comp measurable_fst).aestronglyMeasurable.smul hφ_asm).mono_measure hle_map
      rw [integral_map (hS.hT_meas.prodMk hS.hX_meas).aemeasurable hgφ_asm,
        ← integral_indicator hsΔ]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases htc : T_pop ω ≤ C_pop ω
      · simp [Φ, ev_set, proj_XT, φ_TX, htc]
      · simp [Φ, ev_set, htc]
    have hlhs : ∫ xt, Ψ xt ∂(P0.map (fun ω ↦ (X_pop ω, T_pop ω))) =
        ∫ ω, φ_TX (T_pop ω, X_pop ω) ∂P0 := by
      rw [← hswap_map, integral_map measurable_swap.aemeasurable (hswap_map ▸ hΨ)]
      exact integral_map (hS.hT_meas.prodMk hS.hX_meas).aemeasurable hφ_asm
    rw [hpull, ← hunc_pull, ← hunc_congr, ← hipcw, hlhs]
  have horacle := isBigOInProbability_norm_iid_hilbertMean_sub ν hΦ_asm (by positivity) hΦ_bd
    hS.hn hS.indep_samples hS.law_samples
  rw [hmean_eq] at horacle
  have h_indep_CT_pairs : ∀ k, iIndepFun (fun i ω ↦ (C_s k i ω, T_s k i ω)) (P k) := fun k ↦
    (hS.indep_samples k).comp (fun _ ↦ fun tcx : ℝ × ℝ × 𝒳 ↦ (tcx.2.1, tcx.1))
      (fun _ ↦ measurable_snd.fst.prodMk measurable_fst)
  have h_law_C : ∀ k i, HasLaw (C_s k i) μC (P k) := fun k i ↦
    { aemeasurable := measurable_snd.fst.comp_aemeasurable (hS.law_samples k i).aemeasurable
      map_eq := by
        change (P k).map ((fun tcx : ℝ × ℝ × 𝒳 ↦ tcx.2.1) ∘
          fun ω ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) = μC
        rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.fst.aemeasurable
          (hS.law_samples k i).aemeasurable, (hS.law_samples k i).map_eq,
          Measure.map_map measurable_snd.fst htriple_meas]; rfl }
  have h_law_T : ∀ k i, HasLaw (T_s k i) μT (P k) := fun k i ↦
    { aemeasurable := measurable_fst.comp_aemeasurable (hS.law_samples k i).aemeasurable
      map_eq := by
        change (P k).map ((fun tcx : ℝ × ℝ × 𝒳 ↦ tcx.1) ∘
          fun ω ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) = μT
        rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hS.law_samples k i).aemeasurable, (hS.law_samples k i).map_eq,
          Measure.map_map measurable_fst htriple_meas]; rfl }
  have h_indep_CT : ∀ k i, IndepFun (C_s k i) (T_s k i) (P k) := fun k i ↦ by
    rw [indepFun_iff_map_prod_eq_prod_map_map (h_law_C k i).aemeasurable (h_law_T k i).aemeasurable]
    have h1 : (P k).map (fun ω ↦ (C_s k i ω, T_s k i ω)) =
        ν.map (fun tcx : ℝ × ℝ × 𝒳 ↦ (tcx.2.1, tcx.1)) := by
      change (P k).map ((fun tcx : ℝ × ℝ × 𝒳 ↦ (tcx.2.1, tcx.1)) ∘
        fun ω ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable
        (measurable_snd.fst.prodMk measurable_fst).aemeasurable
        (hS.law_samples k i).aemeasurable, (hS.law_samples k i).map_eq]
    have h2 : ν.map (fun tcx : ℝ × ℝ × 𝒳 ↦ (tcx.2.1, tcx.1)) = μC.prod μT := by
      rw [Measure.map_map (measurable_snd.fst.prodMk measurable_fst) htriple_meas]
      exact (indepFun_iff_map_prod_eq_prod_map_map hS.hC_meas.aemeasurable
        hS.hT_meas.aemeasurable).mp hS.indep_CT
    rw [h1, h2, (h_law_C k i).map_eq, (h_law_T k i).map_eq]
  have hrev_rate := isBigOInProbability_reverseKM_inv_sub μT μC hS.hn hS.hn_top
    h_indep_CT_pairs h_indep_CT h_law_T h_law_C hS.pos_horizon
  refine isBigOInProbability_of_ae_le (horacle.add (hrev_rate.smul M_Ψ)) fun k ↦ ?_
  have hae_T_le_k : ∀ᵐ ω ∂(P k), ∀ i : Fin (n k), T_s k i ω ≤ τ := by
    refine eventually_all.mpr fun i ↦ ?_
    rw [ae_iff, show {ω : Ω k | ¬ T_s k i ω ≤ τ} = T_s k i ⁻¹' Set.Ioi τ by ext ω; simp,
      ← Measure.map_apply_of_aemeasurable (h_law_T k i).aemeasurable measurableSet_Ioi,
      (h_law_T k i).map_eq, Measure.map_apply hS.hT_meas measurableSet_Ioi]
    exact hS.support_T_le_τ
  filter_upwards [hae_T_le_k] with ω hTω
  let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
  let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
  let W := ipcwSampleWeights tStar δ
  let S_sup : ℝ := sSup ((fun t : ℝ ↦
    |(reverseKaplanMeier tStar δ t)⁻¹ - (ProbabilityTheory.survivalFun μC t)⁻¹|) '' Set.Iic τ)
  have hbdd_sup : BddAbove ((fun t : ℝ ↦
      |(reverseKaplanMeier tStar δ t)⁻¹ - (ProbabilityTheory.survivalFun μC t)⁻¹|) ''
      Set.Iic τ) := by
    let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hS.hn k)
    have hkm_inv_bd : ∀ t : ℝ, (reverseKaplanMeier tStar δ t)⁻¹ ≤ (n k : ℝ) ^ (n k) := fun t ↦ by
      rw [reverseKaplanMeier_def]
      rcases eq_or_lt_of_le (ProbabilityTheory.kaplanMeier_nonneg tStar (fun j ↦ !δ j) t) with
          h0 | hpos
      · rw [← h0, inv_zero]; positivity
      · let F := (ProbabilityTheory.eventTimeFinset tStar (fun j ↦ !δ j)).filter (· ≤ t)
        have hcard : F.card ≤ n k := (Finset.card_filter_le _ _).trans (by
          rw [ProbabilityTheory.eventTimeFinset_def]
          exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (by simp)))
        have hm1 : (1 : ℝ) ≤ n k := Nat.one_le_cast.mpr (hS.hn k)
        have hfac : ∀ u ∈ F, (n k : ℝ)⁻¹ ≤
            1 - (ProbabilityTheory.eventCountAt tStar (fun j ↦ !δ j) u : ℝ) /
              (ProbabilityTheory.atRiskCount tStar u : ℝ) := fun u hu ↦ by
          have hYr : (0 : ℝ) < ProbabilityTheory.atRiskCount tStar u := Nat.cast_pos.mpr
            (ProbabilityTheory.atRiskCount_pos_of_mem_eventTimeFinset (Finset.mem_filter.mp hu).1)
          have hd_lt : ProbabilityTheory.eventCountAt tStar (fun j ↦ !δ j) u <
              ProbabilityTheory.atRiskCount tStar u :=
            (ProbabilityTheory.kaplanMeier_pos_iff.mp hpos) u (Finset.mem_filter.mp hu).1
              (Finset.mem_filter.mp hu).2
          have hdiff : (1 : ℝ) ≤ (ProbabilityTheory.atRiskCount tStar u : ℝ) -
              ProbabilityTheory.eventCountAt tStar (fun j ↦ !δ j) u := by
            have : (ProbabilityTheory.eventCountAt tStar (fun j ↦ !δ j) u : ℝ) + 1 ≤
                ProbabilityTheory.atRiskCount tStar u := mod_cast hd_lt
            linarith
          calc (n k : ℝ)⁻¹ ≤ (ProbabilityTheory.atRiskCount tStar u : ℝ)⁻¹ :=
                inv_anti₀ hYr (Nat.cast_le.mpr
                  ((ProbabilityTheory.atRiskCount_le_card tStar u).trans_eq (by simp)))
            _ ≤ ((ProbabilityTheory.atRiskCount tStar u : ℝ) -
                  ProbabilityTheory.eventCountAt tStar (fun j ↦ !δ j) u) /
                  (ProbabilityTheory.atRiskCount tStar u : ℝ) := by
                rw [← one_div]; exact div_le_div_of_nonneg_right hdiff hYr.le
            _ = _ := by field_simp [hYr.ne']
        have hprod : ((n k : ℝ) ^ (n k))⁻¹ ≤
            ProbabilityTheory.kaplanMeier tStar (fun j ↦ !δ j) t := by
          rw [ProbabilityTheory.kaplanMeier_def,
            show (ProbabilityTheory.eventTimeFinset tStar (fun j ↦ !δ j)).filter (· ≤ t) = F
              from rfl, ← inv_pow]
          calc ((n k : ℝ)⁻¹) ^ (n k) ≤ ((n k : ℝ)⁻¹) ^ F.card :=
                pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hm1) hcard
            _ = ∏ _u ∈ F, (n k : ℝ)⁻¹ := (Finset.prod_const _).symm
            _ ≤ ∏ u ∈ F,
                  (1 - (ProbabilityTheory.eventCountAt tStar (fun j ↦ !δ j) u : ℝ) /
                    (ProbabilityTheory.atRiskCount tStar u : ℝ)) := by
                gcongr with u hu; exact hfac u hu
        exact inv_le_of_inv_le₀ (by positivity) hprod
    refine ⟨(n k : ℝ) ^ (n k) + (ProbabilityTheory.survivalFun μC τ)⁻¹, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hkm_inv_bd t
    have h2 := inv_anti₀ hSτ_pos (ProbabilityTheory.antitone_survivalFun μC ht)
    have h3 : 0 ≤ (reverseKaplanMeier tStar δ t)⁻¹ :=
      inv_nonneg.mpr (ProbabilityTheory.kaplanMeier_nonneg _ _ _)
    have h4 : 0 ≤ (ProbabilityTheory.survivalFun μC t)⁻¹ :=
      inv_nonneg.mpr (ProbabilityTheory.survivalFun_nonneg _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS_sup_nn : 0 ≤ S_sup :=
    (abs_nonneg _).trans (le_csSup hbdd_sup ⟨τ, le_rfl, rfl⟩)
  have hterm_diff : ∀ i : Fin (n k),
      ‖W i • Ψ (X_s k i ω, tStar i) - Φ (T_s k i ω, C_s k i ω, X_s k i ω)‖ ≤
        M_Ψ * S_sup := fun i ↦ by
    by_cases htc : T_s k i ω ≤ C_s k i ω
    · have hδi : δ i = true := ProbabilityTheory.eventIndicator_eq_true_iff.mpr htc
      have htStar_eq : tStar i = T_s k i ω := by
        simp [tStar, ProbabilityTheory.censoredTime_apply, min_eq_left htc]
      have hWi : W i = (reverseKaplanMeier tStar δ (T_s k i ω))⁻¹ := by
        simp [W, ipcwSampleWeights_def, hδi, htStar_eq]
      have hΦi : Φ (T_s k i ω, C_s k i ω, X_s k i ω) =
          (ProbabilityTheory.survivalFun μC (T_s k i ω))⁻¹ • Ψ (X_s k i ω, T_s k i ω) := by
        simp [Φ, ev_set, g_inv, proj_XT, htc, hTω i]
      rw [hWi, htStar_eq, hΦi, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hMΨ _) (le_csSup hbdd_sup ⟨T_s k i ω, hTω i, rfl⟩)
        (abs_nonneg _) hMΨ0
    · have hδi : δ i = false :=
        Bool.eq_false_iff.mpr (mt ProbabilityTheory.eventIndicator_eq_true_iff.mp htc)
      have hWi : W i = 0 := by simp [W, ipcwSampleWeights_def, hδi]
      have hΦi : Φ (T_s k i ω, C_s k i ω, X_s k i ω) = 0 := by simp [Φ, ev_set, htc]
      rw [hWi, hΦi, zero_smul, sub_zero, norm_zero]
      positivity
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hS.hn k)
  have hplug_le :
      ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ (X_s k i ω, tStar i)) -
          (n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (T_s k i ω, C_s k i ω, X_s k i ω))‖ ≤
        M_Ψ * S_sup := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n k : ℝ)⁻¹ * ‖∑ i : Fin (n k),
            (W i • Ψ (X_s k i ω, tStar i) - Φ (T_s k i ω, C_s k i ω, X_s k i ω))‖
        ≤ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (M_Ψ * S_sup) :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_diff i))
            (inv_nonneg.mpr hn_pos.le)
      _ = M_Ψ * S_sup := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  rw [abs_of_nonneg (norm_nonneg _)]
  have htri :
      ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ (X_s k i ω, tStar i)) -
          ∫ xt, Ψ xt ∂(P0.map (fun ω' ↦ (X_pop ω', T_pop ω')))‖ ≤
        ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (T_s k i ω, C_s k i ω, X_s k i ω)) -
            ∫ xt, Ψ xt ∂(P0.map (fun ω' ↦ (X_pop ω', T_pop ω')))‖ +
          M_Ψ * S_sup := by
    calc ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ (X_s k i ω, tStar i)) -
            ∫ xt, Ψ xt ∂(P0.map (fun ω' ↦ (X_pop ω', T_pop ω')))‖
        = ‖((n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (T_s k i ω, C_s k i ω, X_s k i ω)) -
              ∫ xt, Ψ xt ∂(P0.map (fun ω' ↦ (X_pop ω', T_pop ω')))) +
            ((n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ (X_s k i ω, tStar i)) -
              (n k : ℝ)⁻¹ • (∑ i : Fin (n k), Φ (T_s k i ω, C_s k i ω, X_s k i ω)))‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hplug_le)
  exact htri.trans (le_abs_self _)

/-- **IPCW Weight Average Rate (`Chapter1.tex` line 705, Erratum 6b sharp repair)**:
`|n_k⁻¹ ∑ W_{k,i} - 1| = O_p(n_k^{-1/2})`, hence `n_k⁻¹ ∑ W_{k,i} - 1 = o_p(1)` and
`n_k⁻¹ ∑ W_{k,i} = O_p(1)`. -/
theorem isBigOInProbability_ipcwWeightMean_sub_one
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳} {τ : ℝ}
    (hS : ControlArmIPCWSetup P_pop Z_pop T_pop C_pop X_pop P n T_s C_s X_s τ) :
    IsBigOInProbability P
        (fun k ω ↦
          let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
          let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
          |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), ipcwSampleWeights tStar δ i) - 1|)
        (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) ∧
      IsLittleOInProbability P
        (fun k ω ↦
          let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
          let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
          (n k : ℝ)⁻¹ * (∑ i : Fin (n k), ipcwSampleWeights tStar δ i) - 1)
        (fun _ ↦ 1) ∧
      IsBigOInProbability P
        (fun k ω ↦
          let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
          let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
          (n k : ℝ)⁻¹ * ∑ i : Fin (n k), ipcwSampleWeights tStar δ i)
        (fun _ ↦ 1) := by
  let P0 := armMeasure P_pop Z_pop false
  have : IsProbabilityMeasure P0 := isProbabilityMeasure_armMeasure hS.hZ0
  have : IsProbabilityMeasure (P0.map (fun ω ↦ (X_pop ω, T_pop ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hS.hX_meas.prodMk hS.hT_meas).aemeasurable).mpr
      inferInstance
  have hm := isBigOInProbability_ipcw_hilbertMean_sub (E := ℝ) hS
    (Ψ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const zero_le_one (fun _ ↦ by simp)
  have hrate : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), ipcwSampleWeights tStar δ i) - 1|)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
    refine isBigOInProbability_of_ae_le hm fun k ↦ .of_forall fun ω ↦ ?_
    simp [probReal_univ, Real.norm_eq_abs]
  have hr_lim : Tendsto (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_atTop.mpr (fun b ↦ by
        obtain ⟨N, hN⟩ :=
          Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.hn_top ⌈max b 0 ^ 2⌉₊)
        exact ⟨N, fun k hk ↦ (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans
          (Nat.cast_le.mpr (hN k hk)))).trans' (le_max_left b 0)⟩))
  have hlo : IsLittleOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        (n k : ℝ)⁻¹ * (∑ i : Fin (n k), ipcwSampleWeights tStar δ i) - 1)
      (fun _ ↦ 1) := by
    have h1 := hrate.isLittleOInProbability_one_of_tendsto_zero hr_lim
    exact isLittleOInProbability_of_ae_le h1 (.of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  have hbo1 : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        (n k : ℝ)⁻¹ * ∑ i : Fin (n k), ipcwSampleWeights tStar δ i)
      (fun _ ↦ 1) := by
    have hconst : IsBigOInProbability P (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) :=
      isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp
    have hrate1 : IsBigOInProbability P
        (fun k ω ↦
          let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
          let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
          (n k : ℝ)⁻¹ * (∑ i : Fin (n k), ipcwSampleWeights tStar δ i) - 1)
        (fun _ ↦ 1) :=
      (isBigOInProbability_iff_abs P _ _).mp (hrate.mono (C := 1) fun k ↦ by
        simp only [abs_one, mul_one, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (hS.hn k))))
    exact isBigOInProbability_of_ae_le (hrate1.add hconst)
      fun _ ↦ .of_forall fun _ ↦ by simp only [sub_add_cancel]; exact le_rfl
  exact ⟨hrate, hlo, hbo1⟩

private noncomputable def rankOneColBilin {G H ι : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ G) : G →L[ℝ] H →L[ℝ] lp (fun _ : ι ↦ H) 2 :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ rankOneColumn b u v
          map_add' := fun v₁ v₂ ↦ by
            ext i; simp only [rankOneColumn_apply, lp.coeFn_add, Pi.add_apply, smul_add]
          map_smul' := fun c v ↦ by
            ext i
            simp only [rankOneColumn_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
            exact smul_comm ⟪b i, u⟫_ℝ c v }
      map_add' := fun u₁ u₂ ↦ by
        ext v i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, rankOneColumn_apply,
          lp.coeFn_add, Pi.add_apply, inner_add_right, add_smul]
      map_smul' := fun c u ↦ by
        ext v i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          rankOneColumn_apply, lp.coeFn_smul, Pi.smul_apply, real_inner_smul_right]
        exact mul_smul c ⟪b i, u⟫_ℝ v }
    1 fun u v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_rankOneColumn, one_mul]

private lemma rankOneColBilin_apply {G H ι : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ G) (u : G) (v : H) :
    rankOneColBilin b u v = rankOneColumn b u v := rfl

/-- **Tight IPCW Cross-Covariance Rate `\label{t2}` (`Chapter1.tex` L578, L703--706)**:
Under `ControlArmIPCWSetup` and Assumption `(i)` (`k(x, x) ≤ Ck`, `l(t, t) ≤ Cl`), both the
Hilbert--Schmidt norm and operator norm of `𝒞̂*_{TX} - 𝒞_{TX}` are `O_p(n_k^{-1/2})`. -/
theorem isBigOInProbability_empCovOpTX_sub_covOp
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳} {τ : ℝ}
    (hS : ControlArmIPCWSetup P_pop Z_pop T_pop C_pop X_pop P n T_s C_s X_s τ)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map T_pop))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl) :
    let μTX0 := (armMeasure P_pop Z_pop false).map (fun ω ↦ (X_pop ω, T_pop ω))
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (empCovOpTX G H (fun i ↦ X_s k i ω) tStar W - covOp G H μTX0).hilbertSchmidtNorm)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) ∧
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        ‖empCovOpTX G H (fun i ↦ X_s k i ω) tStar W - covOp G H μTX0‖)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  intro μTX0
  let P0 := armMeasure P_pop Z_pop false
  have : IsProbabilityMeasure P0 := isProbabilityMeasure_armMeasure hS.hZ0
  have : IsProbabilityMeasure μTX0 :=
    (Measure.isProbabilityMeasure_map_iff (hS.hX_meas.prodMk hS.hT_meas).aemeasurable).mpr
      inferInstance
  have hfst_map : μTX0.map Prod.fst = P0.map X_pop := by
    rw [Measure.map_map measurable_fst (hS.hX_meas.prodMk hS.hT_meas)]; rfl
  have hsnd_map : μTX0.map Prod.snd = P0.map T_pop := by
    rw [Measure.map_map measurable_snd (hS.hX_meas.prodMk hS.hT_meas)]; rfl
  have hGj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun G xt.1 1) μTX0 :=
    (hfst_map ▸ hG_meas).comp_measurable measurable_fst
  have hHj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun H xt.2 1) μTX0 :=
    (hsnd_map ▸ hH_meas).comp_measurable measurable_snd
  have hG_int : Integrable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun G xt.1 1) μTX0 :=
    Integrable.of_bound hGj (Real.sqrt Ck) (.of_forall fun xt ↦ by
      rw [norm_kerFun_one G xt.1]; exact Real.sqrt_le_sqrt (hCk.1 xt.1))
  have hH_int : Integrable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun H xt.2 1) μTX0 :=
    Integrable.of_bound hHj (Real.sqrt Cl) (.of_forall fun xt ↦ by
      rw [norm_kerFun_one H xt.2]; exact Real.sqrt_le_sqrt (hCl.1 xt.2))
  have hint_prod : Integrable
      (fun xt : 𝒳 × ℝ ↦ ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun H xt.2 1‖) μTX0 :=
    Integrable.of_bound (hGj.norm.mul hHj.norm) (Real.sqrt Ck * Real.sqrt Cl)
      (.of_forall fun xt ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (by rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xt.1))
          (by rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCl.1 xt.2))
          (norm_nonneg _) (Real.sqrt_nonneg _))
  let μX : G := ∫ xt : 𝒳 × ℝ, RKHS.kerFun G xt.1 1 ∂μTX0
  let μT : H := ∫ xt : 𝒳 × ℝ, RKHS.kerFun H xt.2 1 ∂μTX0
  have hμX_bd : ‖μX‖ ≤ Real.sqrt Ck :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hG_int.norm (integrable_const (Real.sqrt Ck)) fun xt ↦ by
        rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xt.1)).trans
        (by simp [probReal_univ]))
  have hμT_bd : ‖μT‖ ≤ Real.sqrt Cl :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hH_int.norm (integrable_const (Real.sqrt Cl)) fun xt ↦ by
        rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCl.1 xt.2)).trans
        (by simp [probReal_univ]))
  let Ψ_K : 𝒳 × ℝ → G := fun xt ↦ RKHS.kerFun G xt.1 1 - μX
  have hΨK_int : Integrable Ψ_K μTX0 := hG_int.sub (integrable_const μX)
  have hΨK_zero : ∫ xt, Ψ_K xt ∂μTX0 = 0 := by
    rw [integral_sub hG_int (integrable_const μX), integral_const, probReal_univ, one_smul,
      sub_self]
  have hKbar_rate := isBigOInProbability_ipcw_hilbertMean_sub hS hΨK_int.aestronglyMeasurable
    (M_Ψ := 2 * Real.sqrt Ck) (by positivity) fun xt ↦
      (norm_sub_le _ _).trans (by
        have h1 : ‖RKHS.kerFun G xt.1 1‖ ≤ Real.sqrt Ck := by
          rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xt.1)
        linarith)
  dsimp only at hKbar_rate
  rw [show (armMeasure P_pop Z_pop false).map (fun ω' ↦ (X_pop ω', T_pop ω')) = μTX0 from rfl,
    hΨK_zero] at hKbar_rate
  let Ψ_L : 𝒳 × ℝ → H := fun xt ↦ RKHS.kerFun H xt.2 1 - μT
  have hΨL_int : Integrable Ψ_L μTX0 := hH_int.sub (integrable_const μT)
  have hΨL_zero : ∫ xt, Ψ_L xt ∂μTX0 = 0 := by
    rw [integral_sub hH_int (integrable_const μT), integral_const, probReal_univ, one_smul,
      sub_self]
  have hLbar_rate := isBigOInProbability_ipcw_hilbertMean_sub hS hΨL_int.aestronglyMeasurable
    (M_Ψ := 2 * Real.sqrt Cl) (by positivity) fun xt ↦
      (norm_sub_le _ _).trans (by
        have h1 : ‖RKHS.kerFun H xt.2 1‖ ≤ Real.sqrt Cl := by
          rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCl.1 xt.2)
        linarith)
  dsimp only at hLbar_rate
  rw [show (armMeasure P_pop Z_pop false).map (fun ω' ↦ (X_pop ω', T_pop ω')) = μTX0 from rfl,
    hΨL_zero] at hLbar_rate
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ G
  let Ψ_col : 𝒳 × ℝ → lp (fun _ : ι ↦ H) 2 :=
    fun xt ↦ rankOneColumn b (Ψ_K xt) (Ψ_L xt)
  have hΨcol_asm : AEStronglyMeasurable Ψ_col μTX0 :=
    ((rankOneColBilin b).aestronglyMeasurable_comp₂ hΨK_int.aestronglyMeasurable
      hΨL_int.aestronglyMeasurable).congr (.of_forall fun _ ↦ rankOneColBilin_apply _ _ _)
  have hΨcol_bd : ∀ xt : 𝒳 × ℝ, ‖Ψ_col xt‖ ≤ (2 * Real.sqrt Ck) * (2 * Real.sqrt Cl) :=
    fun xt ↦ by
      rw [norm_rankOneColumn]
      exact mul_le_mul
        ((norm_sub_le _ _).trans (by
          have : ‖RKHS.kerFun G xt.1 1‖ ≤ Real.sqrt Ck := by
            rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xt.1)
          linarith))
        ((norm_sub_le _ _).trans (by
          have : ‖RKHS.kerFun H xt.2 1‖ ≤ Real.sqrt Cl := by
            rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCl.1 xt.2)
          linarith))
        (norm_nonneg _) (by positivity)
  have hΨcol_int : Integrable Ψ_col μTX0 :=
    Integrable.of_bound hΨcol_asm _ (.of_forall hΨcol_bd)
  have hcol_rate := isBigOInProbability_ipcw_hilbertMean_sub hS hΨcol_asm
    (by positivity) hΨcol_bd
  have hcol_pop : b.columnOperator (∫ xt, Ψ_col xt ∂μTX0) = centeredCovOp G H μTX0 μX μT := by
    rw [← b.columnOperator.integral_comp_comm hΨcol_int, centeredCovOp_def]
    exact integral_congr_ae (.of_forall fun xt ↦ columnOperator_rankOneColumn b _ _)
  have hW_rate := (isBigOInProbability_ipcwWeightMean_sub_one hS).1
  have hHS_rate : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (empCovOpTX G H (fun i ↦ X_s k i ω) tStar W - covOp G H μTX0).hilbertSchmidtNorm)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
    let Y_maj :=
      ((hcol_rate.add (hKbar_rate.smul ‖μT‖)).add (hLbar_rate.smul ‖μX‖)).add
        (hW_rate.smul (‖μX‖ * ‖μT‖))
    refine isBigOInProbability_of_ae_le Y_maj fun k ↦ .of_forall fun ω ↦ ?_
    let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
    let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
    let W := ipcwSampleWeights tStar δ
    have hle := hilbertSchmidtNorm_empCovOpTX_sub_covOp_le (G := G) (H := H)
      (fun i ↦ X_s k i ω) tStar W hG_int hH_int hint_prod rfl rfl
    have hT1_eq :
        ((n k : ℝ)⁻¹ • ∑ i : Fin (n k),
            W i • rankOneOp G H (Ψ_K (X_s k i ω, tStar i)) (Ψ_L (X_s k i ω, tStar i)) -
          centeredCovOp G H μTX0 μX μT).hilbertSchmidtNorm =
        ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_col (X_s k i ω, tStar i)) -
            ∫ xt, Ψ_col xt ∂μTX0‖ := by
      rw [← hcol_pop, ← columnOperator_sum_rankOneColumn b Finset.univ W
        (fun i ↦ Ψ_K (X_s k i ω, tStar i)) (fun i ↦ Ψ_L (X_s k i ω, tStar i)),
        ← map_smul, ← map_sub, b.hilbertSchmidtNorm_columnOperator]
    have hhs_nn : 0 ≤ (empCovOpTX G H (fun i ↦ X_s k i ω) tStar W -
        covOp G H μTX0).hilbertSchmidtNorm := by
      rw [(empCovOpTX G H (fun i ↦ X_s k i ω) tStar W - covOp G H μTX0).hilbertSchmidtNorm_eq_sqrt
        b]
      exact Real.sqrt_nonneg _
    rw [abs_of_nonneg hhs_nn]
    have hsum_le : (empCovOpTX G H (fun i ↦ X_s k i ω) tStar W -
        covOp G H μTX0).hilbertSchmidtNorm ≤
        ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_col (X_s k i ω, tStar i)) -
            ∫ xt, Ψ_col xt ∂μTX0‖ +
          ‖μT‖ * ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_K (X_s k i ω, tStar i)) - 0‖ +
          ‖μX‖ * ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_L (X_s k i ω, tStar i)) - 0‖ +
          (‖μX‖ * ‖μT‖) * |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W i) - 1| := by
      refine hle.trans ?_
      rw [hT1_eq]
      simp only [sub_zero]
      linarith
    exact hsum_le.trans (le_abs_self _)
  refine ⟨hHS_rate, isBigOInProbability_of_ae_le hHS_rate fun k ↦ .of_forall fun ω ↦ ?_⟩
  let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
  let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
  let W := ipcwSampleWeights tStar δ
  have hop := norm_empCovOpTX_sub_covOp_le_hilbertSchmidtNorm G H (fun i ↦ X_s k i ω) tStar W
    hGj hHj hint_prod
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hop.trans (le_abs_self _)

private noncomputable def rankOneOpBilin (G H : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] : G →L[ℝ] H →L[ℝ] (G →L[ℝ] H) :=
  (ContinuousLinearMap.smulRightL ℝ G H).comp (innerSL ℝ)

private lemma rankOneOpBilin_apply {G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : G) (v : H) :
    rankOneOpBilin G H u v = rankOneOp G H u v := by
  ext f; simp [rankOneOpBilin]

private lemma columnOperator_integral_diag_eq_centeredCovOp
    {𝒳 G ι : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]
    (b : HilbertBasis ι ℝ G) {μX0 : Measure 𝒳} {μTX0 : Measure (𝒳 × ℝ)}
    (hfst_map : μTX0.map Prod.fst = μX0)
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX0)
    (μX : G) {Ψ_col : 𝒳 × ℝ → lp (fun _ : ι ↦ G) 2}
    (hΨcol_eq : ∀ xt, Ψ_col xt = rankOneColumn b (RKHS.kerFun G xt.1 1 - μX)
      (RKHS.kerFun G xt.1 1 - μX))
    (hΨcol_int : Integrable Ψ_col μTX0) :
    b.columnOperator (∫ xt, Ψ_col xt ∂μTX0) =
      centeredCovOp G G (μX0.map (fun x : 𝒳 ↦ (x, x))) μX μX := by
  have hdiag_meas : Measurable (fun x : 𝒳 ↦ (x, x)) := measurable_id.prodMk measurable_id
  let μdiag := μX0.map (fun x : 𝒳 ↦ (x, x))
  have hG1_diag : AEStronglyMeasurable (fun xx : 𝒳 × 𝒳 ↦ RKHS.kerFun G xx.1 1) μdiag := by
    have : μdiag.map Prod.fst = μX0 := by
      rw [Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id
    exact (this ▸ hG_meas).comp_measurable measurable_fst
  have hG2_diag : AEStronglyMeasurable (fun xx : 𝒳 × 𝒳 ↦ RKHS.kerFun G xx.2 1) μdiag := by
    have : μdiag.map Prod.snd = μX0 := by
      rw [Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id
    exact (this ▸ hG_meas).comp_measurable measurable_snd
  rw [← b.columnOperator.integral_comp_comm hΨcol_int, centeredCovOp_def]
  have h1 : ∫ xt, b.columnOperator (Ψ_col xt) ∂μTX0 =
      ∫ x, rankOneOp G G (RKHS.kerFun G x 1 - μX) (RKHS.kerFun G x 1 - μX) ∂μX0 := by
    have hfn_eq : (fun xt : 𝒳 × ℝ ↦ b.columnOperator (Ψ_col xt)) =
        (fun x : 𝒳 ↦ rankOneOp G G (RKHS.kerFun G x 1 - μX) (RKHS.kerFun G x 1 - μX)) ∘
          Prod.fst := funext fun xt ↦ by rw [hΨcol_eq, columnOperator_rankOneColumn]; rfl
    have hx_asm : AEStronglyMeasurable
        (fun x : 𝒳 ↦ rankOneOp G G (RKHS.kerFun G x 1 - μX) (RKHS.kerFun G x 1 - μX)) μX0 :=
      ((rankOneOpBilin G G).aestronglyMeasurable_comp₂
        (hG_meas.sub aestronglyMeasurable_const) (hG_meas.sub aestronglyMeasurable_const)).congr
        (.of_forall fun _ ↦ rankOneOpBilin_apply _ _)
    rw [hfn_eq, ← hfst_map]
    exact (integral_map measurable_fst.aemeasurable (hfst_map ▸ hx_asm)).symm
  have h2 : ∫ xx : 𝒳 × 𝒳,
        rankOneOp G G (RKHS.kerFun G xx.1 1 - μX) (RKHS.kerFun G xx.2 1 - μX) ∂μdiag =
      ∫ x : 𝒳, rankOneOp G G (RKHS.kerFun G x 1 - μX) (RKHS.kerFun G x 1 - μX) ∂μX0 := by
    have hd_asm : AEStronglyMeasurable
        (fun xx : 𝒳 × 𝒳 ↦
          rankOneOp G G (RKHS.kerFun G xx.1 1 - μX) (RKHS.kerFun G xx.2 1 - μX)) μdiag :=
      ((rankOneOpBilin G G).aestronglyMeasurable_comp₂
        (hG1_diag.sub aestronglyMeasurable_const) (hG2_diag.sub aestronglyMeasurable_const)).congr
        (.of_forall fun _ ↦ rankOneOpBilin_apply _ _)
    exact integral_map hdiag_meas.aemeasurable hd_asm
  exact h1.trans h2.symm

/-- **Tight IPCW Auto-Covariance Rate `\label{t1}` (`Chapter1.tex` L576, L705--706)**:
Under `ControlArmIPCWSetup` and `k(x, x) ≤ Ck`, both the Hilbert--Schmidt norm and operator norm of
`𝒞̂*_{XX} - 𝒞_{XX}` are `O_p(n_k^{-1/2})`. -/
theorem isBigOInProbability_empCovOpXX_sub_covOpSelf
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳} {τ : ℝ}
    (hS : ControlArmIPCWSetup P_pop Z_pop T_pop C_pop X_pop P n T_s C_s X_s τ)
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [RKHS ℝ G 𝒳 ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    {Ck : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck) :
    let μX0 := (armMeasure P_pop Z_pop false).map X_pop
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (empCovOpXX G (fun i ↦ X_s k i ω) W - covOpSelf G μX0).hilbertSchmidtNorm)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) ∧
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        ‖empCovOpXX G (fun i ↦ X_s k i ω) W - covOpSelf G μX0‖)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  intro μX0
  change AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1) μX0 at hG_meas
  let P0 := armMeasure P_pop Z_pop false
  have : IsProbabilityMeasure P0 := isProbabilityMeasure_armMeasure hS.hZ0
  have : IsProbabilityMeasure μX0 :=
    (Measure.isProbabilityMeasure_map_iff hS.hX_meas.aemeasurable).mpr inferInstance
  let μTX0 := P0.map (fun ω ↦ (X_pop ω, T_pop ω))
  have : IsProbabilityMeasure μTX0 :=
    (Measure.isProbabilityMeasure_map_iff (hS.hX_meas.prodMk hS.hT_meas).aemeasurable).mpr
      inferInstance
  have hfst_map : μTX0.map Prod.fst = μX0 := by
    rw [Measure.map_map measurable_fst (hS.hX_meas.prodMk hS.hT_meas)]; rfl
  have hGj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun G xt.1 1) μTX0 :=
    (hfst_map ▸ hG_meas).comp_measurable measurable_fst
  have hint_sq : Integrable (fun x : 𝒳 ↦ ‖RKHS.kerFun G x 1‖ ^ 2) μX0 :=
    Integrable.of_bound (hG_meas.norm.pow 2) Ck (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_kerFun_one,
        Real.sq_sqrt (rkhs_kernel_diag_nonneg G x)]
      exact hCk.1 x)
  let μdiag := μX0.map (fun x : 𝒳 ↦ (x, x))
  have hdiag_meas : Measurable (fun x : 𝒳 ↦ (x, x)) := measurable_id.prodMk measurable_id
  have : IsProbabilityMeasure μdiag :=
    (Measure.isProbabilityMeasure_map_iff hdiag_meas.aemeasurable).mpr inferInstance
  have hG1_diag : AEStronglyMeasurable (fun xx : 𝒳 × 𝒳 ↦ RKHS.kerFun G xx.1 1) μdiag := by
    have : μdiag.map Prod.fst = μX0 := by
      rw [Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id
    exact (this ▸ hG_meas).comp_measurable measurable_fst
  have hG2_diag : AEStronglyMeasurable (fun xx : 𝒳 × 𝒳 ↦ RKHS.kerFun G xx.2 1) μdiag := by
    have : μdiag.map Prod.snd = μX0 := by
      rw [Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id
    exact (this ▸ hG_meas).comp_measurable measurable_snd
  have hG1_int : Integrable (fun xx : 𝒳 × 𝒳 ↦ RKHS.kerFun G xx.1 1) μdiag :=
    Integrable.of_bound hG1_diag (Real.sqrt Ck) (.of_forall fun xx ↦ by
      rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xx.1))
  have hG2_int : Integrable (fun xx : 𝒳 × 𝒳 ↦ RKHS.kerFun G xx.2 1) μdiag :=
    Integrable.of_bound hG2_diag (Real.sqrt Ck) (.of_forall fun xx ↦ by
      rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xx.2))
  have hint_diag : Integrable
      (fun xx : 𝒳 × 𝒳 ↦ ‖RKHS.kerFun G xx.1 1‖ * ‖RKHS.kerFun G xx.2 1‖) μdiag :=
    Integrable.of_bound (hG1_diag.norm.mul hG2_diag.norm) Ck (.of_forall fun xx ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (by rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xx.1))
        (by rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xx.2))
        (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hCk.2))
  let μX : G := ∫ xx : 𝒳 × 𝒳, RKHS.kerFun G xx.1 1 ∂μdiag
  have hμX2 : μX = ∫ xx : 𝒳 × 𝒳, RKHS.kerFun G xx.2 1 ∂μdiag := by
    dsimp only [μX, μdiag]
    rw [integral_map hdiag_meas.aemeasurable hG1_diag,
      integral_map hdiag_meas.aemeasurable hG2_diag]
  have hμX_TX0 : μX = ∫ xt : 𝒳 × ℝ, RKHS.kerFun G xt.1 1 ∂μTX0 := by
    dsimp only [μX, μdiag]
    rw [integral_map hdiag_meas.aemeasurable hG1_diag, ← hfst_map,
      integral_map measurable_fst.aemeasurable (hfst_map ▸ hG_meas)]
  let Ψ_K : 𝒳 × ℝ → G := fun xt ↦ RKHS.kerFun G xt.1 1 - μX
  have hΨK_asm : AEStronglyMeasurable Ψ_K μTX0 := hGj.sub aestronglyMeasurable_const
  have hμX_bd : ‖μX‖ ≤ Real.sqrt Ck :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hG1_int.norm (integrable_const (Real.sqrt Ck)) fun xx ↦ by
        rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xx.1)).trans
        (by simp [probReal_univ]))
  have hΨK_zero : ∫ xt, Ψ_K xt ∂μTX0 = 0 := by
    rw [integral_sub (Integrable.of_bound hGj (Real.sqrt Ck) (.of_forall fun xt ↦ by
      rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xt.1))) (integrable_const μX),
      ← hμX_TX0, integral_const, probReal_univ, one_smul, sub_self]
  have hKbar_rate := isBigOInProbability_ipcw_hilbertMean_sub hS hΨK_asm
    (M_Ψ := 2 * Real.sqrt Ck) (by positivity) fun xt ↦
      (norm_sub_le _ _).trans (by
        have : ‖RKHS.kerFun G xt.1 1‖ ≤ Real.sqrt Ck := by
          rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xt.1)
        linarith)
  dsimp only at hKbar_rate
  rw [show (armMeasure P_pop Z_pop false).map (fun ω' ↦ (X_pop ω', T_pop ω')) = μTX0 from rfl,
    hΨK_zero] at hKbar_rate
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ G
  let Ψ_col : 𝒳 × ℝ → lp (fun _ : ι ↦ G) 2 :=
    fun xt ↦ rankOneColumn b (Ψ_K xt) (Ψ_K xt)
  have hΨcol_asm : AEStronglyMeasurable Ψ_col μTX0 :=
    ((rankOneColBilin b).aestronglyMeasurable_comp₂ hΨK_asm hΨK_asm).congr
      (.of_forall fun _ ↦ rankOneColBilin_apply _ _ _)
  have hΨcol_bd : ∀ xt : 𝒳 × ℝ, ‖Ψ_col xt‖ ≤ (2 * Real.sqrt Ck) ^ 2 := fun xt ↦ by
    rw [norm_rankOneColumn, sq]
    have h1 : ‖Ψ_K xt‖ ≤ 2 * Real.sqrt Ck := (norm_sub_le _ _).trans (by
      have : ‖RKHS.kerFun G xt.1 1‖ ≤ Real.sqrt Ck := by
        rw [norm_kerFun_one]; exact Real.sqrt_le_sqrt (hCk.1 xt.1)
      linarith)
    exact mul_le_mul h1 h1 (norm_nonneg _) (by positivity)
  have hcol_rate := isBigOInProbability_ipcw_hilbertMean_sub hS hΨcol_asm
    (by positivity) hΨcol_bd
  have hcol_pop : b.columnOperator (∫ xt, Ψ_col xt ∂μTX0) = centeredCovOp G G μdiag μX μX :=
    columnOperator_integral_diag_eq_centeredCovOp b hfst_map hG_meas μX (fun _ ↦ rfl)
      (Integrable.of_bound hΨcol_asm _ (.of_forall hΨcol_bd))
  have hW_rate := (isBigOInProbability_ipcwWeightMean_sub_one hS).1
  have hHS_rate : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (empCovOpXX G (fun i ↦ X_s k i ω) W - covOpSelf G μX0).hilbertSchmidtNorm)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
    let Y_maj :=
      ((hcol_rate.add (hKbar_rate.smul ‖μX‖)).add (hKbar_rate.smul ‖μX‖)).add
        (hW_rate.smul (‖μX‖ * ‖μX‖))
    refine isBigOInProbability_of_ae_le Y_maj fun k ↦ .of_forall fun ω ↦ ?_
    let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
    let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
    let W := ipcwSampleWeights tStar δ
    have heq_emp : empCovOpXX G (fun i ↦ X_s k i ω) W =
        empCovOpTX G G (fun i ↦ X_s k i ω) (fun i ↦ X_s k i ω) W :=
      ContinuousLinearMap.ext fun f ↦ by simp [empCovOpXX_apply, empCovOpTX_apply]
    have hle := hilbertSchmidtNorm_empCovOpTX_sub_covOp_le (G := G) (H := G)
      (fun i ↦ X_s k i ω) (fun i ↦ X_s k i ω) W hG1_int hG2_int hint_diag rfl hμX2
    dsimp only
    rw [heq_emp, covOpSelf_eq_covOp_diag G hG_meas]
    have hT1_eq :
        ((n k : ℝ)⁻¹ • ∑ i : Fin (n k),
            W i • rankOneOp G G (Ψ_K (X_s k i ω, tStar i)) (Ψ_K (X_s k i ω, tStar i)) -
          centeredCovOp G G μdiag μX μX).hilbertSchmidtNorm =
        ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_col (X_s k i ω, tStar i)) -
            ∫ xt, Ψ_col xt ∂μTX0‖ := by
      rw [← hcol_pop, ← columnOperator_sum_rankOneColumn b Finset.univ W
        (fun i ↦ Ψ_K (X_s k i ω, tStar i)) (fun i ↦ Ψ_K (X_s k i ω, tStar i)),
        ← map_smul, ← map_sub, b.hilbertSchmidtNorm_columnOperator]
    have hhs_nn : 0 ≤ (empCovOpTX G G (fun i ↦ X_s k i ω) (fun i ↦ X_s k i ω) W -
        covOp G G μdiag).hilbertSchmidtNorm := by
      rw [(empCovOpTX G G (fun i ↦ X_s k i ω) (fun i ↦ X_s k i ω) W -
        covOp G G μdiag).hilbertSchmidtNorm_eq_sqrt b]
      exact Real.sqrt_nonneg _
    rw [abs_of_nonneg hhs_nn]
    have hsum_le : (empCovOpTX G G (fun i ↦ X_s k i ω) (fun i ↦ X_s k i ω) W -
        covOp G G μdiag).hilbertSchmidtNorm ≤
        ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_col (X_s k i ω, tStar i)) -
            ∫ xt, Ψ_col xt ∂μTX0‖ +
          ‖μX‖ * ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_K (X_s k i ω, tStar i)) - 0‖ +
          ‖μX‖ * ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), W i • Ψ_K (X_s k i ω, tStar i)) - 0‖ +
          (‖μX‖ * ‖μX‖) * |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W i) - 1| := by
      refine hle.trans ?_
      rw [hT1_eq]
      simp only [sub_zero]
      linarith
    exact hsum_le.trans (le_abs_self _)
  refine ⟨hHS_rate, isBigOInProbability_of_ae_le hHS_rate fun k ↦ .of_forall fun ω ↦ ?_⟩
  let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
  let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
  let W := ipcwSampleWeights tStar δ
  have hop := norm_empCovOpXX_sub_covOpSelf_le G (fun i ↦ X_s k i ω) W hG_meas hint_sq
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hop.trans (le_abs_self _)

end ReverseKMAndIPCW

end

end Papers.arxiv_2306_11704
