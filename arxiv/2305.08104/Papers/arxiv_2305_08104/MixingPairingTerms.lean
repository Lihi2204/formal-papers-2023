module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08104.DisplacementBound

/-!
# Residual Pairing Term Bounds ($T_1$ and $T_5$) for Lemma 4

This module establishes the individual pairing term bounds entering the decomposition
$\psi_k = T_1 + T_2 + T_3 + T_4 + T_5$ in Lemma 4 of Dal Fabbro, Mitra,
and Pappas (*"Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
Markovian Sampling"*, `arXiv:2305.08104v1`):

* `psiAt_lipschitz_pairing_bound`: common Young-inequality and Lemma 3 (`lemma_claim_2`) bound
  used for both $T_3$ and $T_4$ via 2-Lipschitz continuity;
* `lemma_claim_3_T5_eq_zero`: unbiasedness of the quantizer yields $\mathbb{E}[T_5] = 0$;
* `lemma_claim_3_T1_bound`: bounds $\mathbb{E}[T_1]$ via Young's inequality, `lemma_claim_2`,
  and the unquantized second-moment bound (`integral_norm_unquantizedFedDirAt_sq_le`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2305_08104

section MixingPairingTerms

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Step-size product bounds implied by $\alpha \le \frac{1}{484 \tau \max\{1, \zeta\}}$. -/
lemma alpha_tau_zeta_le_bounds {α ζ : ℝ} {τ : ℕ} (hα : α ≤ 1 / (484 * (τ : ℝ) * max 1 ζ)) :
    α * (τ : ℝ) * max 1 ζ ≤ 1 / 484 ∧ α * (τ : ℝ) ≤ 1 / 484 := by
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · simp
  · have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
    have hζ'_ge1 : 1 ≤ max 1 ζ := le_max_left 1 ζ
    have h1 : α * (484 * (τ : ℝ) * max 1 ζ) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hα
    have h2 : α * (τ : ℝ) * max 1 ζ ≤ 1 / 484 := by linarith
    exact ⟨h2, by nlinarith⟩

/-- Common pairing bound for the Lipschitz perturbation terms $T_3$ and $T_4$ in Lemma 4. -/
lemma psiAt_lipschitz_pairing_bound {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα_pos : 0 < α) (θStar : EuclideanSpace ℝ (Fin m))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {q τ k : ℕ} (hτ : 1 ≤ τ)
    (hα : α ≤ 1 / (484 * (τ : ℝ) * max 1 ζ)) (hk : 2 * τ ≤ k)
    (hcl2 : (∫ ω : QFedTDProbSpace N S Ωq, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω
        ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
      480 * α ^ 2 * (τ : ℝ) ^ 2 * p * (max 1 ζ) *
        (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
        α ^ 2 * (τ : ℝ) ^ 2 * p * (max 1 (max rbar ‖θStar‖)) ^ 2 *
          (360 * (max 1 ζ) / (N : ℝ) + 4 * α ^ q))
    {T : QFedTDProbSpace N S Ωq → ℝ}
    (hT_int : Integrable T (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1))
    (hT_pt : ∀ ω, T ω ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) *
      (2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
        ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖)) :
    (∫ ω, T ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
      1441 * α * (τ : ℝ) * p * (max 1 ζ) *
        (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
        6 * α * (τ : ℝ) * p * (max 1 (max rbar ‖θStar‖)) ^ 2 *
          (180 * (max 1 ζ) / (N : ℝ) + 2 * α ^ q) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  obtain ⟨_, hατ_le⟩ := alpha_tau_zeta_le_bounds hα
  have hη_pos : 0 < α * (τ : ℝ) := mul_pos hα_pos hτ_pos
  have hδ_nn : 0 ≤ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hθk_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hθktau_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ)
  let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
    let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ pre.2.1 t) (fun t ↦ pre.2.2 t)
    let θd := qfedTDPrefixIter Φ rμ γ Q θ₀ α (k - τ)
      (fun j t ↦ pre.1 j ⟨t.1, by omega⟩)
      (fun t ↦ pre.2.1 ⟨t.1, by omega⟩) (fun t ↦ pre.2.2 ⟨t.1, by omega⟩)
    2 * ‖θStar - θd‖ * ‖θk - θd‖
  have hf_eq (ω : QFedTDProbSpace N S Ωq) :
      fPre (qfedTDStepSplit N k ω).1 =
        2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
          ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ := by
    dsimp only [fPre]
    rw [qfedTDStepSplit_def, qfedTDIterate_eq_qfedTDPrefixIter, qfedTDIterate_eq_qfedTDPrefixIter]
  have h2_int : Integrable (fun ω ↦ 2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
      ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) μ := by
    have h1 := (((memLp_const θStar).sub hθktau_memLp).norm.const_mul 2).integrable_mul
      (hθk_memLp.sub hθktau_memLp).norm
    exact h1.congr (ae_of_all _ fun ω ↦ by dsimp [Pi.mul_apply])
  have hf_int_ω : Integrable (fun ω ↦ fPre (qfedTDStepSplit N k ω).1) μ := by
    simpa only [hf_eq] using h2_int
  have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
    have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
        Prod.fst ∘ qfedTDStepSplit N k := rfl
    rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
    refine (integrable_map_measure ?_
      (measurable_fst.comp
        (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k)).aemeasurable).mpr ?_
    · rw [← hfst, qfedTDMeasure_map_stepSplit_fst]
      let restK : QFedTDPrefixSpace N S Ωq k →
          (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool) :=
        fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
          (fun t ↦ pre.2.1 t), (fun t ↦ pre.2.2 t))
      let restD : QFedTDPrefixSpace N S Ωq k →
          (Fin N → Fin (k - τ + 1) → S) × (Fin (k - τ) → Fin N → Ωq) ×
            (Fin (k - τ) → Fin N → Bool) :=
        fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, by omega⟩),
          (fun t ↦ pre.2.1 ⟨t.1, by omega⟩), (fun t ↦ pre.2.2 ⟨t.1, by omega⟩))
      have hrK : Measurable restK := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
      have hrD : Measurable restD := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
      have hθK := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α k).comp hrK
      have hθD := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α (k - τ)).comp hrD
      exact ((((measurable_const.sub hθD).norm.const_mul 2).mul
        (hθK.sub hθD).norm)).aestronglyMeasurable
    · exact hf_int_ω
  have hterm_int (i : Fin N) :
      Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) *
        (2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
          ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
            qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖)) μ := by
    have hb_meas :
        Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine h2_int.mono' (hb_meas.aestronglyMeasurable.mul h2_int.1) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erasureIndicator_nonneg _)]
    have hpos : 0 ≤ 2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
        ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ := by
      positivity
    rw [abs_of_nonneg hpos]
    exact mul_le_of_le_one_left hpos (erasureIndicator_le_one _)
  have hstep1 :
      (∫ ω, T ω ∂μ) ≤
        2 * p * ∫ ω, ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
          ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ∂μ := by
    calc
      (∫ ω, T ω ∂μ)
          ≤ ∫ ω, ((N : ℝ)⁻¹) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) *
              (2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
                ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
                  qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) ∂μ :=
            integral_mono_ae hT_int
              ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _)
              (ae_of_all _ hT_pt)
      _ = ((N : ℝ)⁻¹) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) *
            (2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
              ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
                qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) ∂μ := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
      _ = ((N : ℝ)⁻¹) * ∑ _ : Fin N, p * ∫ ω,
            2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
              ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
                qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ∂μ := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [← hf_eq]
            rw [integral_erasure_mul_pref_eq (f := fPre) i hfPre_int]
      _ = 2 * p * ∫ ω, ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
            ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
              qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ∂μ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp_rw [mul_assoc]
            rw [integral_const_mul]
            field_simp [hN_pos.ne']
  have ham_pt (ω : QFedTDProbSpace N S Ωq) :
      2 * p * (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
        ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) ≤
      (α * (τ : ℝ) * p / 2) * δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω +
        (2 * p / (α * (τ : ℝ))) * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω := by
    have ham := two_mul_le_div_add_mul (η := 2 / (α * (τ : ℝ))) (by positivity)
      (x := ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖)
      (y := ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖)
    rw [δSqAt_def, δDiffSqAt_def]
    have h1 :
        ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 / (2 / (α * (τ : ℝ))) =
          (α * (τ : ℝ) / 2) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 := by
      field_simp [hη_pos.ne']
    rw [h1] at ham
    calc
      2 * p * (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
          ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
            qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖)
          = p * (2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
              ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
                qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) := by ring
      _ ≤ p * ((α * (τ : ℝ) / 2) *
              ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 +
            (2 / (α * (τ : ℝ))) *
              ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
                qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ham hp0
      _ = (α * (τ : ℝ) * p / 2) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 +
            (2 * p / (α * (τ : ℝ))) *
              ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
                qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 := by ring
  have hsplit_ktau (ω : QFedTDProbSpace N S Ωq) :
      δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ≤
        2 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 2 * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω := by
    rw [δSqAt_def, δSqAt_def, δDiffSqAt_def]
    have hsp : θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω =
        (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω) +
          (qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) := by abel
    rw [hsp]
    exact (norm_add_sq_le_two_mul _ _).trans_eq (by ring)
  have hcomb_pt (ω : QFedTDProbSpace N S Ωq) :
      2 * p * (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
        ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) ≤
      (α * (τ : ℝ) * p) * δSqAt Φ rμ γ Q θ₀ α θStar k ω +
        (3 * p / (α * (τ : ℝ))) * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω := by
    have h1 := ham_pt ω
    have h2 := mul_le_mul_of_nonneg_left (hsplit_ktau ω)
      (show 0 ≤ α * (τ : ℝ) * p / 2 by positivity)
    have hη_le_inv : α * (τ : ℝ) ≤ 1 / (α * (τ : ℝ)) := by
      rw [le_div_iff₀ hη_pos]
      nlinarith
    have hdiff_nn_pt : 0 ≤ δDiffSqAt Φ rμ γ Q θ₀ α k τ ω := sq_nonneg _
    have h3 : (α * (τ : ℝ) * p + 2 * p / (α * (τ : ℝ))) * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ≤
        (3 * p / (α * (τ : ℝ))) * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω := by
      refine mul_le_mul_of_nonneg_right ?_ hdiff_nn_pt
      have : α * (τ : ℝ) * p ≤ (1 / (α * (τ : ℝ))) * p :=
        mul_le_mul_of_nonneg_right hη_le_inv hp0
      linarith [show (1 / (α * (τ : ℝ))) * p + 2 * p / (α * (τ : ℝ)) =
        3 * p / (α * (τ : ℝ)) by ring]
    linarith
  have hi_L : Integrable (fun ω ↦ 2 * p *
      (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
        ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
          qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖)) μ := by
    have h1 := (((memLp_const θStar).sub hθktau_memLp).norm.const_mul (2 * p)).integrable_mul
      (hθk_memLp.sub hθktau_memLp).norm
    exact h1.congr (ae_of_all _ fun ω ↦ by dsimp [Pi.mul_apply]; ring)
  have hi_R1 :=
    (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul
      (α * (τ : ℝ) * p)
  have hi_R2 :=
    (integrable_δDiffSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k τ).const_mul
      (3 * p / (α * (τ : ℝ)))
  have hstep2 :
      2 * p * (∫ ω, ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
          ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
            qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ∂μ) ≤
        (α * (τ : ℝ) * p) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          (3 * p / (α * (τ : ℝ))) * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) := by
    rw [← integral_const_mul]
    calc
      (∫ ω, 2 * p * (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
          ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
            qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) ∂μ)
          ≤ ∫ ω, ((α * (τ : ℝ) * p) * δSqAt Φ rμ γ Q θ₀ α θStar k ω +
              (3 * p / (α * (τ : ℝ))) * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω) ∂μ :=
            integral_mono_ae hi_L (hi_R1.add hi_R2) (ae_of_all _ hcomb_pt)
      _ = (α * (τ : ℝ) * p) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            (3 * p / (α * (τ : ℝ))) * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) := by
            rw [integral_add hi_R1 hi_R2, integral_const_mul, integral_const_mul]
  have hstep3 :
      (3 * p / (α * (τ : ℝ))) * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
        1440 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          3 * α * (τ : ℝ) * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q) := by
    calc
      (3 * p / (α * (τ : ℝ))) * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ)
          ≤ (3 * p / (α * (τ : ℝ))) * (480 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' *
              (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q)) :=
            mul_le_mul_of_nonneg_left hcl2 (by positivity)
      _ = 1440 * α * (τ : ℝ) * p ^ 2 * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            3 * α * (τ : ℝ) * p ^ 2 * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q) := by
            field_simp [hα_pos.ne', hτ_pos.ne']
            ring
      _ ≤ 1440 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            3 * α * (τ : ℝ) * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q) := by
            have hp_sq : p ^ 2 ≤ p := by nlinarith
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp_sq (by positivity))
                  (zero_le_one.trans hζ'_ge1)) hδ_nn
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp_sq (by positivity)) (sq_nonneg σ)) (by positivity)
  calc
    (∫ ω, T ω ∂μ)
        ≤ 2 * p * (∫ ω, ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
            ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω -
              qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ∂μ) := hstep1
    _ ≤ (α * (τ : ℝ) * p) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          (3 * p / (α * (τ : ℝ))) * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) := hstep2
    _ ≤ (α * (τ : ℝ) * p) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          (1440 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            3 * α * (τ : ℝ) * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q)) :=
        add_le_add le_rfl hstep3
    _ ≤ 1441 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          6 * α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
        have h1 : (1 + 1440 * ζ') * (α * (τ : ℝ) * p *
            (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ)) ≤
            (1441 * ζ') * (α * (τ : ℝ) * p *
              (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h3_eq : 3 * α * (τ : ℝ) * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q) =
            6 * α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by ring
        linarith

/-- Unbiasedness of the quantizer ensures $\mathbb{E}[T_5] = 0$ in Lemma 4. -/
lemma lemma_claim_3_T5_eq_zero {N m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    (α : ℝ) (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar,
        aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
          ((N : ℝ)⁻¹) • ∑ i : Fin N,
            erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k⟫
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) = 0 := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let F : QFedTDPrefixSpace N S Ωq k → (Fin N → Bool) → EuclideanSpace ℝ (Fin m) := fun pre _ ↦
    ((N : ℝ)⁻¹) • (qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ pre.2.1 t)
      (fun t ↦ pre.2.2 t) - θStar)
  let g : QFedTDPrefixSpace N S Ωq k → Fin N → EuclideanSpace ℝ (Fin m) := fun pre i ↦
    let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ pre.2.1 t)
      (fun t ↦ pre.2.2 t)
    tdDir Φ γ θk (pre.1 i ⟨k, by omega⟩, rμ (pre.1 i ⟨k, by omega⟩),
      pre.1 i ⟨k + 1, by omega⟩)
  have hF_eq (ω : QFedTDProbSpace N S Ωq) (b : Fin N → Bool) :
      F (qfedTDStepSplit N k ω).1 b =
        ((N : ℝ)⁻¹) • (qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar) := by
    dsimp only [F]
    rw [qfedTDStepSplit_def, qfedTDIterate_eq_qfedTDPrefixIter]
  have hg_eq (ω : QFedTDProbSpace N S Ωq) (i : Fin N) :
      g (qfedTDStepSplit N k ω).1 i = localTDAt Φ rμ γ Q θ₀ α ω i k := by
    dsimp only [g]
    rw [qfedTDStepSplit_def, localTDAt_def, obsAt_def, qfedTDIterate_eq_qfedTDPrefixIter]
  have hrew :
      (fun ω : QFedTDProbSpace N S Ωq ↦
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar,
          aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
            ((N : ℝ)⁻¹) • ∑ i : Fin N,
              erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k⟫) =
      fun ω ↦
        ⟪F (qfedTDStepSplit N k ω).1 (qfedTDStepSplit N k ω).2.2,
          ∑ i : Fin N, erasureIndicator ((qfedTDStepSplit N k ω).2.2 i) •
            (Q (g (qfedTDStepSplit N k ω).1 i) ((qfedTDStepSplit N k ω).2.1 i) -
              g (qfedTDStepSplit N k ω).1 i)⟫ := by
    ext ω
    rw [aggDirAt_def, ← smul_sub, ← Finset.sum_sub_distrib, inner_smul_right,
      hF_eq ω (qfedTDStepSplit N k ω).2.2,
      inner_smul_left, starRingEnd_apply, star_trivial]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, hg_eq, qfedTDStepSplit_def, localTDAt_def]
  have hint_ω : Integrable (fun ω : QFedTDProbSpace N S Ωq ↦
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar,
        aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
          ((N : ℝ)⁻¹) • ∑ i : Fin N,
            erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k⟫) μ := by
    have hθk := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
    have hagg := memLp_aggDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
    have hgN : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
        ((N : ℝ)⁻¹) • ∑ i : Fin N,
          erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k) 2 μ := by
      refine MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ ?_) ((N : ℝ)⁻¹)
      exact memLp_erasureIndicator_smul
        (memLp_localTDAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i) k i
    exact MemLp.integrable_inner (hθk.sub (memLp_const θStar)) (hagg.sub hgN)
  have hInt : Integrable
      (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        ⟪F x.1 x.2.2, ∑ i : Fin N, erasureIndicator (x.2.2 i) •
          (Q (g x.1 i) (x.2.1 i) - g x.1 i)⟫)
      ((qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k).prod
        ((agentQuantMeasure N μq).prod (agentErasureMeasure N p hp0 hp1))) := by
    rw [← qfedTDMeasure_map_stepSplit]
    refine (integrable_map_measure ?_
      (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable).mpr ?_
    · let rest : QFedTDPrefixSpace N S Ωq k →
          (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool) :=
        fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
          (fun t ↦ pre.2.1 t), (fun t ↦ pre.2.2 t))
      have hrest : Measurable rest := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
      have hF_meas :
          Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
            F x.1 x.2.2) :=
        (((measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α k).comp hrest).sub
          measurable_const).const_smul ((N : ℝ)⁻¹) |>.comp measurable_fst
      have hsum_meas :
          Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
            ∑ i : Fin N, erasureIndicator (x.2.2 i) • (Q (g x.1 i) (x.2.1 i) - g x.1 i)) := by
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have hb_m :
            Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
              erasureIndicator (x.2.2 i)) :=
          (measurable_of_countable erasureIndicator).comp
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
        have hg_m :
            Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
              g x.1 i) :=
          (measurable_prefixLocalTD Φ rμ γ hQ.measurable_uncurry θ₀ α k i).comp measurable_fst
        have hQ_m : Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
            Q (g x.1 i) (x.2.1 i)) :=
          hQ.measurable_uncurry.comp
            (hg_m.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
        exact hb_m.smul (hQ_m.sub hg_m)
      exact (continuous_inner.measurable.comp (hF_meas.prodMk hsum_meas)).aestronglyMeasurable
    · dsimp only [Function.comp_def]
      rw [← hrew]
      exact hint_ω
  rw [hrew]
  exact integral_step_quant_inner_eq_zero hQ F g hInt

/-- Upper bound on $\mathbb{E}[T_1]$ in Lemma 4. -/
lemma lemma_claim_3_T1_bound {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → ℝ} (hπ : IsProbDist π) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα_pos : 0 < α) (θStar : EuclideanSpace ℝ (Fin m))
    (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q τ k : ℕ} (hq : 2 ≤ q) (hτ : 1 ≤ τ) (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q))
    (hα : α ≤ 1 / (484 * (τ : ℝ) * max 1 ζ)) (hk : 2 * τ ≤ k) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω,
        ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
          localTDAt Φ rμ γ Q θ₀ α ω i k -
        steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k⟫
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    304 * α * (τ : ℝ) * (max 1 ζ) * p *
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
      α * (τ : ℝ) * p * (max 1 (max rbar ‖θStar‖)) ^ 2 *
        (300 * (max 1 ζ) / (N : ℝ) + 3 * α ^ q) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  obtain ⟨_, hατ_le⟩ := alpha_tau_zeta_le_bounds hα
  have hα_le_eighth : α ≤ 1 / 8 := by nlinarith
  have hη_pos : 0 < α * (τ : ℝ) := mul_pos hα_pos hτ_pos
  have hδ_nn : 0 ≤ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  let gN (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
    ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k
  let gBarN (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
    steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k
  have hgN_memLp : MemLp gN 2 μ := by
    refine MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ ?_) ((N : ℝ)⁻¹)
    exact memLp_erasureIndicator_smul
      (memLp_localTDAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i) k i
  have hgBarN_memLp : MemLp gBarN 2 μ :=
    memLp_steadyFedDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ π s₀ hQ θ₀ α hp0 hp1 k
  have hθk_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hθktau_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ)
  have hT₁_int : Integrable (fun ω ↦
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω,
        gN ω - gBarN ω⟫) μ :=
    MemLp.integrable_inner (hθk_memLp.sub hθktau_memLp) (hgN_memLp.sub hgBarN_memLp)
  have hcl2 := lemma_claim_2 hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ hα_pos.le θStar hθStar
    hp0 hp1 hq hτ htau hα hk
  have hpt (ω : QFedTDProbSpace N S Ωq) :
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω,
          gN ω - gBarN ω⟫ ≤
        (2 * α * (τ : ℝ))⁻¹ * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω +
          α * (τ : ℝ) * ‖gN ω‖ ^ 2 +
          α * (τ : ℝ) * ‖gBarN ω‖ ^ 2 := by
    rw [δDiffSqAt_def]
    have hcs := real_inner_le_norm
      (qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)
      (gN ω - gBarN ω)
    have ham := two_mul_le_div_add_mul (η := α * (τ : ℝ)) hη_pos
      (x := ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖)
      (y := ‖gN ω - gBarN ω‖)
    have hsq : ‖gN ω - gBarN ω‖ ^ 2 ≤ 2 * (‖gN ω‖ ^ 2 + ‖gBarN ω‖ ^ 2) :=
      (norm_sub_sq_le_two_mul (gN ω) (gBarN ω)).trans_eq (by ring)
    have hmul : (α * (τ : ℝ)) * ‖gN ω - gBarN ω‖ ^ 2 ≤
        2 * α * (τ : ℝ) * ‖gN ω‖ ^ 2 + 2 * α * (τ : ℝ) * ‖gBarN ω‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq hη_pos.le).trans_eq (by ring)
    have hdiv_eq :
        ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 /
          (α * (τ : ℝ)) =
        2 * ((2 * α * (τ : ℝ))⁻¹ *
          ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2) := by
      field_simp [hη_pos.ne']
    linarith only [hcs, ham, hmul, hdiv_eq]
  have hi_s1 : Integrable (fun ω ↦ (2 * α * (τ : ℝ))⁻¹ * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω) μ :=
    (integrable_δDiffSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k τ).const_mul
      ((2 * α * (τ : ℝ))⁻¹)
  have hi_s2 : Integrable (fun ω ↦ α * (τ : ℝ) * ‖gN ω‖ ^ 2) μ :=
    hgN_memLp.norm.integrable_sq.const_mul (α * (τ : ℝ))
  have hi_s3 : Integrable (fun ω ↦ α * (τ : ℝ) * ‖gBarN ω‖ ^ 2) μ :=
    hgBarN_memLp.norm.integrable_sq.const_mul (α * (τ : ℝ))
  have hi_s12 : Integrable (fun ω ↦ (2 * α * (τ : ℝ))⁻¹ * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω +
      α * (τ : ℝ) * ‖gN ω‖ ^ 2) μ := hi_s1.add hi_s2
  have hsplit_int :
      (∫ ω, ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω,
          gN ω - gBarN ω⟫ ∂μ) ≤
        (2 * α * (τ : ℝ))⁻¹ * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) +
          α * (τ : ℝ) * (∫ ω, ‖gN ω‖ ^ 2 ∂μ) +
          α * (τ : ℝ) * (∫ ω, ‖gBarN ω‖ ^ 2 ∂μ) := by
    calc
      (∫ ω, ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω,
          gN ω - gBarN ω⟫ ∂μ)
          ≤ ∫ ω, ((2 * α * (τ : ℝ))⁻¹ * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω +
              α * (τ : ℝ) * ‖gN ω‖ ^ 2 + α * (τ : ℝ) * ‖gBarN ω‖ ^ 2) ∂μ :=
            integral_mono_ae hT₁_int (hi_s12.add hi_s3) (ae_of_all _ hpt)
      _ = (2 * α * (τ : ℝ))⁻¹ * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) +
            α * (τ : ℝ) * (∫ ω, ‖gN ω‖ ^ 2 ∂μ) +
            α * (τ : ℝ) * (∫ ω, ‖gBarN ω‖ ^ 2 ∂μ) := by
            rw [integral_add hi_s12 hi_s3, integral_add hi_s1 hi_s2,
              integral_const_mul, integral_const_mul, integral_const_mul]
  have hS₁_bd :
      (2 * α * (τ : ℝ))⁻¹ * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
        240 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
    have hcl2' :
        (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
          480 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q) := hcl2
    calc
      (2 * α * (τ : ℝ))⁻¹ * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ)
          ≤ (2 * α * (τ : ℝ))⁻¹ * (480 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' *
              (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q)) :=
            mul_le_mul_of_nonneg_left hcl2' (by positivity)
      _ = 240 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
            field_simp [hα_pos.ne', hτ_pos.ne']
            ring
  have hgN_bd := integral_norm_unquantizedFedDirAt_sq_le hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ
    θ₀ hα_pos.le θStar hθStar hp0 hp1 htau (by omega : τ ≤ k)
  change (∫ ω, ‖gN ω‖ ^ 2 ∂μ) ≤
    8 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
      32 * σ ^ 2 * p / (N : ℝ) + 8 * p ^ 2 * σ ^ 2 * α ^ (2 * q) at hgN_bd
  have hS₃_bd :
      (∫ ω, ‖gBarN ω‖ ^ 2 ∂μ) ≤ 4 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) := by
    have hpt3 (ω : QFedTDProbSpace N S Ωq) :
        ‖gBarN ω‖ ^ 2 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
          erasureIndicator (ω.2.2 k i) * (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) := by
      dsimp only [gBarN]
      rw [steadyFedDirAt_def, δSqAt_def, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, inv_pow]
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (fun i : Fin N ↦
        erasureIndicator (ω.2.2 k i) •
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω))
      have hterm (i : Fin N) :
          ‖erasureIndicator (ω.2.2 k i) •
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ≤
          erasureIndicator (ω.2.2 k i) *
            (4 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _), mul_pow,
          erasureIndicator_sq]
        refine mul_le_mul_of_nonneg_left ?_ (erasureIndicator_nonneg _)
        have hlip := norm_steadyTDDir_sub_le hΦ hP rμ hγ₀ hγ₁ hπ
          (qfedTDIterate Φ rμ γ Q θ₀ α k ω) θStar
        rw [hθStar, sub_zero, norm_sub_rev] at hlip
        nlinarith [norm_nonneg (steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)),
          norm_nonneg (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω)]
      calc
        ((N : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2
            ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ i : Fin N,
                erasureIndicator (ω.2.2 k i) *
                  (4 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity))) (by positivity)
        _ = ((N : ℝ)⁻¹) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) *
              (4 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ ^ 2) := by
              field_simp [hN_pos.ne']
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
      let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
        (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
        (fun t ↦ pre.2.1 t) (fun t ↦ pre.2.2 t)
      4 * ‖θStar - θk‖ ^ 2
    have hf_eq (ω : QFedTDProbSpace N S Ωq) :
        fPre (qfedTDStepSplit N k ω).1 = 4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω := by
      dsimp only [fPre]
      rw [qfedTDStepSplit_def, δSqAt_def, qfedTDIterate_eq_qfedTDPrefixIter]
    have h4_int : Integrable (fun ω ↦ 4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) μ :=
      (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul 4
    have hf_int_ω : Integrable (fun ω ↦ fPre (qfedTDStepSplit N k ω).1) μ := by
      simpa only [hf_eq] using h4_int
    have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
      have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
          Prod.fst ∘ qfedTDStepSplit N k := rfl
      rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
      refine (integrable_map_measure ?_
        (measurable_fst.comp
          (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k)).aemeasurable).mpr ?_
      · rw [← hfst, qfedTDMeasure_map_stepSplit_fst]
        let rest : QFedTDPrefixSpace N S Ωq k →
            (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool) :=
          fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
            (fun t ↦ pre.2.1 t), (fun t ↦ pre.2.2 t))
        have hrest : Measurable rest := by
          refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
          · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
              (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
          · exact Measurable.of_eval fun t ↦
              (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
          · exact Measurable.of_eval fun t ↦
              (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
        have hθ := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α k).comp hrest
        exact (((measurable_const.sub hθ).norm.pow_const 2).const_mul 4).aestronglyMeasurable
      · exact hf_int_ω
    have hterm_int (i : Fin N) :
        Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) *
          (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω)) μ := by
      have hb_meas :
          Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
        (measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd)))
      refine h4_int.mono' (hb_meas.aestronglyMeasurable.mul h4_int.1)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erasureIndicator_nonneg _)]
      have hpos : 0 ≤ 4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω := mul_nonneg (by norm_num) (sq_nonneg _)
      rw [abs_of_nonneg hpos]
      exact mul_le_of_le_one_left hpos (erasureIndicator_le_one _)
    calc
      (∫ ω, ‖gBarN ω‖ ^ 2 ∂μ)
          ≤ ∫ ω, ((N : ℝ)⁻¹) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) *
              (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) ∂μ :=
            integral_mono_ae hgBarN_memLp.norm.integrable_sq
              ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _)
              (ae_of_all _ hpt3)
      _ = ((N : ℝ)⁻¹) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) *
            (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) ∂μ := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
      _ = ((N : ℝ)⁻¹) * ∑ _ : Fin N, p * (4 * ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [← hf_eq]
            rw [integral_erasure_mul_pref_eq (f := fPre) i hfPre_int]
            simp_rw [hf_eq]
            rw [integral_const_mul]
      _ = 4 * p * ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
  have hp_sq : p ^ 2 ≤ p := by nlinarith
  have hα2q : 8 * α ^ (2 * q) ≤ α ^ q := by
    have hq_sub : 2 * q = q + q := by ring
    rw [hq_sub, pow_add]
    have hαq_le : α ^ q ≤ (1 / 8) ^ 2 :=
      (pow_le_pow_left₀ hα_pos.le hα_le_eighth q).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq)
    nlinarith [pow_nonneg hα_pos.le q]
  have hfin :
      (240 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q)) +
        α * (τ : ℝ) * (8 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          32 * σ ^ 2 * p / (N : ℝ) + 8 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) +
        α * (τ : ℝ) * (4 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ)) ≤
      304 * α * (τ : ℝ) * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
        α * (τ : ℝ) * p * σ ^ 2 * (300 * ζ' / (N : ℝ) + 3 * α ^ q) := by
    set I : ℝ := ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ
    have hc_δ : (240 * ζ' + 12) * α * (τ : ℝ) * p * I ≤
        304 * α * (τ : ℝ) * ζ' * p * I := by
      have h1 : 240 * ζ' + 12 ≤ 304 * ζ' := by linarith
      have h2 : (240 * ζ' + 12) * α * (τ : ℝ) * p ≤ 304 * α * (τ : ℝ) * ζ' * p :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hα_pos.le) hτ_pos.le) hp0).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right h2 hδ_nn
    have hc_N : α * (τ : ℝ) * (212 * (σ ^ 2 * p / (N : ℝ))) ≤
        α * (τ : ℝ) * (300 * ζ' * (σ ^ 2 * p / (N : ℝ))) := by
      have h1 : 212 ≤ 300 * ζ' := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hη_pos.le
    have hc_q : α * (τ : ℝ) * (8 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) ≤
        α * (τ : ℝ) * (p * σ ^ 2 * α ^ q) := by
      refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      calc
        8 * p ^ 2 * σ ^ 2 * α ^ (2 * q) = p ^ 2 * σ ^ 2 * (8 * α ^ (2 * q)) := by ring
        _ ≤ p * σ ^ 2 * α ^ q :=
            mul_le_mul (mul_le_mul_of_nonneg_right hp_sq (sq_nonneg σ)) hα2q
              (by positivity) (by positivity)
    have hrew_L :
        (240 * α * (τ : ℝ) * p * ζ' * I +
            α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q)) +
          α * (τ : ℝ) * (8 * p * I +
            32 * σ ^ 2 * p / (N : ℝ) + 8 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) +
          α * (τ : ℝ) * (4 * p * I) =
        (240 * ζ' + 12) * α * (τ : ℝ) * p * I +
          α * (τ : ℝ) * (180 * ζ' * (σ ^ 2 * p / (N : ℝ))) +
          α * (τ : ℝ) * (212 * (σ ^ 2 * p / (N : ℝ))) -
          α * (τ : ℝ) * (180 * (σ ^ 2 * p / (N : ℝ))) +
          α * (τ : ℝ) * (2 * p * σ ^ 2 * α ^ q) +
          α * (τ : ℝ) * (8 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) := by ring
    have hrew_R :
        304 * α * (τ : ℝ) * ζ' * p * I +
          α * (τ : ℝ) * p * σ ^ 2 * (300 * ζ' / (N : ℝ) + 3 * α ^ q) =
        304 * α * (τ : ℝ) * ζ' * p * I +
          α * (τ : ℝ) * (300 * ζ' * (σ ^ 2 * p / (N : ℝ))) +
          α * (τ : ℝ) * (2 * p * σ ^ 2 * α ^ q) +
          α * (τ : ℝ) * (p * σ ^ 2 * α ^ q) := by ring
    have hnonneg_N : 0 ≤ α * (τ : ℝ) * (180 * (σ ^ 2 * p / (N : ℝ))) := by positivity
    have hnonneg_ζN : 0 ≤ α * (τ : ℝ) * (180 * ζ' * (σ ^ 2 * p / (N : ℝ))) := by positivity
    have hle_ζN :
        α * (τ : ℝ) * (180 * ζ' * (σ ^ 2 * p / (N : ℝ))) ≤
          α * (τ : ℝ) * (300 * ζ' * (σ ^ 2 * p / (N : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hη_pos.le
      linarith
    linarith only [hc_δ, hc_N, hc_q, hrew_L, hrew_R, hnonneg_N, hnonneg_ζN, hle_ζN]
  calc
    (∫ ω, ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω,
        gN ω - gBarN ω⟫ ∂μ)
        ≤ (2 * α * (τ : ℝ))⁻¹ * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) +
            α * (τ : ℝ) * (∫ ω, ‖gN ω‖ ^ 2 ∂μ) +
            α * (τ : ℝ) * (∫ ω, ‖gBarN ω‖ ^ 2 ∂μ) := hsplit_int
    _ ≤ (240 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q)) +
          α * (τ : ℝ) * (8 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            32 * σ ^ 2 * p / (N : ℝ) + 8 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) +
          α * (τ : ℝ) * (4 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ)) :=
        add_le_add (add_le_add hS₁_bd
          (mul_le_mul_of_nonneg_left hgN_bd hη_pos.le))
          (mul_le_mul_of_nonneg_left hS₃_bd hη_pos.le)
    _ ≤ 304 * α * (τ : ℝ) * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          α * (τ : ℝ) * p * σ ^ 2 * (300 * ζ' / (N : ℝ) + 3 * α ^ q) := hfin

end MixingPairingTerms

end Papers.arxiv_2305_08104
