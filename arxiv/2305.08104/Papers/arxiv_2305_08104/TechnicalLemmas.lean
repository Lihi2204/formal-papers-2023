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

public import Papers.arxiv_2305_08104.MixingPairingTerms

/-!
# Mixing-Time Residual Pairing Bound (Lemma 4)

This module formalizes Lemma 4 of Dal Fabbro, Mitra, and Pappas
(*"Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under Markovian
Sampling"*, `arXiv:2305.08104v1`):

* `lemma_claim_3`: decomposes $\psi_k = \langle \mathbf{v}_k -
  \bar{\mathbf{g}}_N(\theta_k), \theta_k - \theta^* \rangle = T_1 + T_2 + T_3 + T_4 + T_5$
  and bounds $\mathbb{E}[\psi_k]$ using `lemma_claim_1`, `lemma_claim_2`, and the geometric
  mixing time (`IsTDMixingTime`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2305_08104

section TechnicalLemmas

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma lemma_claim_3_T2_bound {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα₀ : 0 ≤ α) (θStar : EuclideanSpace ℝ (Fin m))
    (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q τ k : ℕ} (hq : 2 ≤ q) (hτ : 1 ≤ τ) (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q))
    (hα : α ≤ 1 / (484 * (τ : ℝ) * max 1 ζ)) (hk : 2 * τ ≤ k) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
        ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
        ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    5 * α * (τ : ℝ) * p * (max 1 ζ) *
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
      α * (τ : ℝ) * p * (max 1 (max rbar ‖θStar‖)) ^ 2 *
        ((max 1 ζ) / (N : ℝ) + 3 * α ^ q) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hθStar_le_σ : ‖θStar‖ ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hατζ_le, hατ_le⟩ := alpha_tau_zeta_le_bounds hα
  have hα_le_1 : α ≤ 1 := by nlinarith
  have hθktau_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ)
  have hcl2 := lemma_claim_2 hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ hα₀ θStar hθStar
    hp0 hp1 hq hτ htau hα hk
  have hrew :
      (fun ω : QFedTDProbSpace N S Ωq ↦
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
            tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
          ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫) =
      fun ω ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) *
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫ := by
    ext ω
    rw [← smul_sub, inner_smul_right, ← Finset.sum_sub_distrib, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, inner_smul_right]
  have hterm_int (i : Fin N) :
      Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) *
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫) μ := by
    have hb_meas :
        Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    let h_i (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
      tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
        steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)
    have hh_memLp : MemLp h_i 2 μ := by
      have htd : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)) 2 μ := by
        have hm : AEStronglyMeasurable (fun ω : QFedTDProbSpace N S Ωq ↦
            tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)) μ := by
          have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
              tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2)) := by
            refine measurable_from_prod_countable_left fun q ↦ ?_
            have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦
                tdDir Φ γ θ (q.1, rμ q.1, q.2)) := by
              rw [funext fun θ ↦ tdDir_def Φ γ θ _]
              fun_prop
            exact hcont.measurable
          have hobs : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
              (ω.1 i k, ω.1 i (k + 1))) :=
            ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
              ((measurable_pi_apply (k + 1)).comp ((measurable_pi_apply i).comp measurable_fst))
          exact (hstep.comp ((measurable_qfedTDIterate Φ rμ γ hQ.measurable_uncurry θ₀ α
            (k - τ)).prodMk hobs)).aestronglyMeasurable
        refine ((hθktau_memLp.norm.const_mul 2).add (memLp_const (2 * rbar))).mono' hm
          (ae_of_all _ fun ω ↦ ?_)
        simp only [Pi.add_apply]
        exact norm_tdDir_le_two hΦ hγ₀ hγ₁ _ (o := obsAt rμ ω i k) (hr (ω.1 i k))
      exact htd.sub (memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π hθktau_memLp)
    have hin := MemLp.integrable_inner (hθktau_memLp.sub (memLp_const θStar)) hh_memLp
    refine hin.norm.mono' (hb_meas.aestronglyMeasurable.mul hin.1) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.sub_apply, h_i]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erasureIndicator_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (erasureIndicator_le_one _)
  have hagent_bd (i : Fin N) :
      (∫ ω, erasureIndicator (ω.2.2 k i) *
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫ ∂μ) ≤
      2 * p * α * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ∂μ) +
        2 * p * α ^ (q + 1) * σ ^ 2 := by
    let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
      let θd := qfedTDPrefixIter Φ rμ γ Q θ₀ α (k - τ)
        (fun j t ↦ pre.1 j ⟨t.1, by omega⟩)
        (fun t ↦ pre.2.1 ⟨t.1, by omega⟩) (fun t ↦ pre.2.2 ⟨t.1, by omega⟩)
      ⟪θd - θStar,
        tdDir Φ γ θd (pre.1 i ⟨k, by omega⟩, rμ (pre.1 i ⟨k, by omega⟩),
          pre.1 i ⟨k + 1, by omega⟩) - steadyTDDir Φ Pμ rμ γ π θd⟫
    have hf_eq (ω : QFedTDProbSpace N S Ωq) :
        fPre (qfedTDStepSplit N k ω).1 =
          ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
            tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
              steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫ := by
      dsimp only [fPre]
      rw [qfedTDStepSplit_def, obsAt_def, qfedTDIterate_eq_qfedTDPrefixIter]
    have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
      have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
          Prod.fst ∘ qfedTDStepSplit N k := rfl
      rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
      refine (integrable_map_measure ?_
        (measurable_fst.comp
          (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k)).aemeasurable).mpr ?_
      · rw [← hfst, qfedTDMeasure_map_stepSplit_fst]
        let rest : QFedTDPrefixSpace N S Ωq k →
            (Fin N → Fin (k - τ + 1) → S) × (Fin (k - τ) → Fin N → Ωq) ×
              (Fin (k - τ) → Fin N → Bool) :=
          fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, by omega⟩),
            (fun t ↦ pre.2.1 ⟨t.1, by omega⟩), (fun t ↦ pre.2.2 ⟨t.1, by omega⟩))
        have hrest : Measurable rest := by
          refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
          · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
              (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
          · exact Measurable.of_eval fun t ↦
              (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
          · exact Measurable.of_eval fun t ↦
              (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
        have hθ := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α (k - τ)).comp
          hrest
        have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
            tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2) - steadyTDDir Φ Pμ rμ γ π q.1) := by
          refine measurable_from_prod_countable_left fun q ↦ ?_
          dsimp only
          have hfun : (fun θ : EuclideanSpace ℝ (Fin m) ↦
              tdDir Φ γ θ (q.1, rμ q.1, q.2) - steadyTDDir Φ Pμ rμ γ π θ) =
              fun θ ↦ tdDir Φ γ θ (q.1, rμ q.1, q.2) -
                ∑ s : S, π s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s') :=
            funext fun θ ↦ by rw [steadyTDDir_def]
          rw [hfun]
          exact ((measurable_tdDir_eval Φ rμ γ).comp
            (measurable_id.prodMk (measurable_const (a := q)))).sub
            (Finset.measurable_sum Finset.univ fun s _ ↦
              (Finset.measurable_sum Finset.univ fun s' _ ↦
                ((measurable_tdDir_eval Φ rμ γ).comp
                  (measurable_id.prodMk (measurable_const (a := (s, s'))))).const_smul
                  (Pμ s s')).const_smul (π s))
        have hobs : Measurable (fun pre : QFedTDPrefixSpace N S Ωq k ↦
            (pre.1 i ⟨k, by omega⟩, pre.1 i ⟨k + 1, by omega⟩)) :=
          ((measurable_pi_apply (⟨k, by omega⟩ : Fin (k + 2))).comp
            ((measurable_pi_apply i).comp measurable_fst)).prodMk
            ((measurable_pi_apply (⟨k + 1, by omega⟩ : Fin (k + 2))).comp
              ((measurable_pi_apply i).comp measurable_fst))
        exact (continuous_inner.measurable.comp
          ((hθ.sub measurable_const).prodMk (hstep.comp (hθ.prodMk hobs)))).aestronglyMeasurable
      · dsimp only [Function.comp_def]
        rw [funext hf_eq]
        let h_i (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)
        have hh_memLp : MemLp h_i 2 μ := by
          have htd : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
              tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)) 2 μ := by
            have hm : AEStronglyMeasurable (fun ω : QFedTDProbSpace N S Ωq ↦
                tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)) μ := by
              have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
                  tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2)) := by
                refine measurable_from_prod_countable_left fun q ↦ ?_
                have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦
                    tdDir Φ γ θ (q.1, rμ q.1, q.2)) := by
                  rw [funext fun θ ↦ tdDir_def Φ γ θ _]
                  fun_prop
                exact hcont.measurable
              have hobs : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
                  (ω.1 i k, ω.1 i (k + 1))) :=
                ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
                  ((measurable_pi_apply (k + 1)).comp ((measurable_pi_apply i).comp measurable_fst))
              exact (hstep.comp ((measurable_qfedTDIterate Φ rμ γ hQ.measurable_uncurry θ₀ α
                (k - τ)).prodMk hobs)).aestronglyMeasurable
            refine ((hθktau_memLp.norm.const_mul 2).add (memLp_const (2 * rbar))).mono' hm
              (ae_of_all _ fun ω ↦ ?_)
            simp only [Pi.add_apply]
            exact norm_tdDir_le_two hΦ hγ₀ hγ₁ _ (o := obsAt rμ ω i k) (hr (ω.1 i k))
          exact htd.sub (memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π hθktau_memLp)
        exact MemLp.integrable_inner (hθktau_memLp.sub (memLp_const θStar)) hh_memLp
    have hpt_mix (ω : QFedTDProbSpace N S Ωq) :
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
            (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫ ≤
        2 * α * δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω + 2 * α ^ (q + 1) * σ ^ 2 := by
      rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
      · have hmix := norm_condTDDir_sub_steadyTDDir_le_of_isTDMixingTime hP htau
          (le_refl τ) (ω.1 i (k - τ)) (qfedTDIterate Φ rμ γ Q θ₀ 0 (k - τ) ω)
        rw [zero_pow (by omega : q ≠ 0), zero_mul] at hmix
        have hdiff0 : condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
            (qfedTDIterate Φ rμ γ Q θ₀ 0 (k - τ) ω) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ 0 (k - τ) ω) = 0 :=
          norm_le_zero_iff.mp hmix
        simp [hdiff0]
      · have hcs := real_inner_le_norm (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar)
          (condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
            (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω))
        have hmix := norm_condTDDir_sub_steadyTDDir_le_of_isTDMixingTime hP htau
          (le_refl τ) (ω.1 i (k - τ)) (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)
        rw [norm_sub_rev (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) θStar] at hcs
        have hnorm_le : ‖qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + 1 ≤
            ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + 2 * σ := by
          have htri : ‖qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ≤
              ‖θStar‖ + ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ := by
            simpa using norm_sub_le θStar (θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)
          linarith
        have hquad :
            ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
              (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + 2 * σ) ≤
            (2 / α) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 + 2 * α * σ ^ 2 := by
          have ham := two_mul_le_div_add_mul (η := α) hα_pos
            (x := ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) (y := σ)
          have hsq_le : ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 ≤
              (1 / α) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 := by
            simpa using mul_le_mul_of_nonneg_right (one_le_one_div hα_pos hα_le_1) (sq_nonneg _)
          have hdiv_eq :
              ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 / α + α * σ ^ 2 +
                (1 / α) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 =
              (2 / α) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 +
                α * σ ^ 2 := by ring
          linarith [mul_nonneg hα_pos.le (sq_nonneg σ)]
        have hαq_le_α2 : α ^ q ≤ α ^ 2 :=
          pow_le_pow_of_le_one hα₀ hα_le_1 hq
        have hαq_div : α ^ q * (2 / α) ≤ 2 * α := by
          have h1 : α ^ q * (2 / α) ≤ α ^ 2 * (2 / α) :=
            mul_le_mul_of_nonneg_right hαq_le_α2 (by positivity)
          have h2 : α ^ 2 * (2 / α) = 2 * α := by
            field_simp [hα_pos.ne']
          linarith
        rw [δSqAt_def]
        calc
          ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
              condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
                (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
              steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫
              ≤ ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
                  (α ^ q * (‖qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + 1)) :=
                hcs.trans (mul_le_mul_of_nonneg_left hmix (norm_nonneg _))
          _ ≤ ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
                (α ^ q * (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + 2 * σ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg hα₀ q)) (norm_nonneg _)
          _ = α ^ q * (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
                (‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + 2 * σ)) := by ring
          _ ≤ α ^ q * ((2 / α) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 +
                2 * α * σ ^ 2) :=
                mul_le_mul_of_nonneg_left hquad (pow_nonneg hα₀ q)
          _ = (α ^ q * (2 / α)) * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 +
                2 * α ^ (q + 1) * σ ^ 2 := by
                rw [pow_succ']
                ring
          _ ≤ 2 * α * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ ^ 2 +
                2 * α ^ (q + 1) * σ ^ 2 :=
                add_le_add_left (mul_le_mul_of_nonneg_right hαq_div (sq_nonneg _)) _
    have hint_L : Integrable (fun ω ↦
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
            (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫) μ := by
      have hcond : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
          condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
            (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)) 2 μ := by
        have hm : AEStronglyMeasurable (fun ω : QFedTDProbSpace N S Ωq ↦
            condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
              (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)) μ := by
          have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × S ↦
              condTDDir Φ Pμ rμ γ τ q.2 q.1) := by
            refine measurable_from_prod_countable_left fun s ↦ ?_
            dsimp only
            have hfun : (fun θ : EuclideanSpace ℝ (Fin m) ↦
                condTDDir Φ Pμ rμ γ τ s θ) =
                fun θ ↦ ∑ s₁ : S, (Pμ ^ τ) s s₁ • ∑ s' : S, Pμ s₁ s' •
                  tdDir Φ γ θ (s₁, rμ s₁, s') :=
              funext fun θ ↦ condTDDir_def Φ Pμ rμ γ τ s θ
            rw [hfun]
            exact Finset.measurable_sum Finset.univ fun s₁ _ ↦
              (Finset.measurable_sum Finset.univ fun s' _ ↦
                ((measurable_tdDir_eval Φ rμ γ).comp
                  (measurable_id.prodMk (measurable_const (a := (s₁, s'))))).const_smul
                  (Pμ s₁ s')).const_smul ((Pμ ^ τ) s s₁)
          exact (hstep.comp ((measurable_qfedTDIterate Φ rμ γ hQ.measurable_uncurry θ₀ α
            (k - τ)).prodMk ((measurable_pi_apply (k - τ)).comp
              ((measurable_pi_apply i).comp measurable_fst)))).aestronglyMeasurable
        refine ((hθktau_memLp.norm.const_mul 2).add (memLp_const rbar)).mono' hm
          (ae_of_all _ fun ω ↦ ?_)
        simp only [Pi.add_apply]
        rw [condTDDir_def]
        calc
          ‖∑ s : S, (Pμ ^ τ) (ω.1 i (k - τ)) s •
              ∑ s' : S, Pμ s s' •
                tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (s, rμ s, s')‖
              ≤ ∑ s : S, ‖(Pμ ^ τ) (ω.1 i (k - τ)) s •
                  ∑ s' : S, Pμ s s' •
                    tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (s, rμ s, s')‖ :=
                norm_sum_le _ _
          _ ≤ ∑ s : S, (Pμ ^ τ) (ω.1 i (k - τ)) s *
                (2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + rbar) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [norm_smul, Real.norm_of_nonneg ((hP.pow τ).nonneg _ _)]
                refine mul_le_mul_of_nonneg_left ?_ ((hP.pow τ).nonneg _ _)
                calc
                  ‖∑ s' : S, Pμ s s' •
                      tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (s, rμ s, s')‖
                      ≤ ∑ s' : S, ‖Pμ s s' •
                          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (s, rμ s, s')‖ :=
                        norm_sum_le _ _
                  _ ≤ ∑ s' : S, Pμ s s' *
                        (2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + rbar) := by
                        refine Finset.sum_le_sum fun s' _ ↦ ?_
                        rw [norm_smul, Real.norm_of_nonneg (hP.nonneg _ _)]
                        exact mul_le_mul_of_nonneg_left
                          (norm_tdDir_le hΦ hγ₀ hγ₁ _ (hr s)) (hP.nonneg _ _)
                  _ = 2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + rbar := by
                        rw [← Finset.sum_mul, hP.row_sum s, one_mul]
          _ = 2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ + rbar := by
                rw [← Finset.sum_mul, (hP.pow τ).row_sum _, one_mul]
      exact MemLp.integrable_inner (hθktau_memLp.sub (memLp_const θStar))
        (hcond.sub (memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π hθktau_memLp))
    have hint_R1 :=
      (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 (k - τ)).const_mul
        (2 * α)
    simp_rw [← hf_eq]
    rw [integral_erasure_mul_pref_eq (f := fPre) i hfPre_int]
    simp_rw [hf_eq]
    rw [psiAt_T2_mixing_pairing_eq hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ α θStar hp0 hp1
      (by omega : τ ≤ k) i]
    calc
      p * (∫ ω, ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
            (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫ ∂μ)
          ≤ p * ∫ ω, (2 * α * δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω +
              2 * α ^ (q + 1) * σ ^ 2) ∂μ :=
            mul_le_mul_of_nonneg_left
              (integral_mono_ae hint_L (hint_R1.add (integrable_const _)) (ae_of_all _ hpt_mix))
              hp0
      _ = 2 * p * α * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ∂μ) +
            2 * p * α ^ (q + 1) * σ ^ 2 := by
            rw [integral_add hint_R1 (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
            ring
  have hsplit_ktau_int :
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ∂μ) ≤
        2 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          2 * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) := by
    have hpt (ω : QFedTDProbSpace N S Ωq) :
        δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ≤
          2 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 2 * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω := by
      rw [δSqAt_def, δSqAt_def, δDiffSqAt_def]
      have hsp : θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω =
          (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω) +
            (qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) := by abel
      rw [hsp]
      exact (norm_add_sq_le_two_mul _ _).trans_eq (by ring)
    have hi1 :=
      (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul 2
    have hi2 :=
      (integrable_δDiffSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k τ).const_mul 2
    calc
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ∂μ)
          ≤ ∫ ω, (2 * δSqAt Φ rμ γ Q θ₀ α θStar k ω +
              2 * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω) ∂μ :=
            integral_mono_ae
              (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 (k - τ))
              (hi1.add hi2) (ae_of_all _ hpt)
      _ = 2 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            2 * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have hα_le_484 : α ≤ 1 / 484 := by
    have h1 := mul_le_mul_of_nonneg_left hτ_ge1 hα₀
    linarith
  have hcoeff_δ : 4 + 1920 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' ≤ 5 * (τ : ℝ) * ζ' := by
    have hprod : α ^ 2 * (τ : ℝ) ^ 2 * ζ' ≤ (1 / 484) * (1 / 484) := by
      have heq : α ^ 2 * (τ : ℝ) ^ 2 * ζ' = (α * (τ : ℝ)) * (α * (τ : ℝ) * ζ') := by ring
      rw [heq]
      exact mul_le_mul hατ_le hατζ_le (by positivity) (by positivity)
    have hterm : 1920 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' ≤ 1 := by
      calc
        1920 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' =
            (1920 * (α ^ 2 * (τ : ℝ) ^ 2 * ζ')) * p := by ring
        _ ≤ (1920 * ((1 / 484) * (1 / 484))) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hp1 hp0 (by positivity)
        _ ≤ 1 := by norm_num
    have h5 : (5 : ℝ) ≤ 5 * (τ : ℝ) * ζ' := by
      calc
        (5 : ℝ) = 5 * 1 * 1 := by ring
        _ ≤ 5 * (τ : ℝ) * ζ' :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτ_ge1 (by positivity))
              hζ'_ge1 zero_le_one (by positivity)
    linarith
  have hcoeff_N : 1440 * α ^ 2 * (τ : ℝ) * p * ζ' ≤ ζ' := by
    have hcoeff1 : 1440 * α ^ 2 * (τ : ℝ) * p ≤ 1 := by
      calc
        1440 * α ^ 2 * (τ : ℝ) * p = (1440 * α * (α * (τ : ℝ))) * p := by ring
        _ ≤ (1440 * (1 / 484) * (1 / 484)) * 1 :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hα_le_484 (by positivity))
                hατ_le (by positivity) (by positivity))
              hp1 hp0 (by positivity)
        _ ≤ 1 := by norm_num
    calc
      1440 * α ^ 2 * (τ : ℝ) * p * ζ' ≤ 1 * ζ' :=
          mul_le_mul_of_nonneg_right hcoeff1 (zero_le_one.trans hζ'_ge1)
      _ = ζ' := one_mul _
  have hcoeff_q : 16 * α ^ 2 * (τ : ℝ) * p * α ^ q + 2 * α ^ q / (τ : ℝ) ≤ 3 * α ^ q := by
    have hcoeff1 : 16 * α ^ 2 * (τ : ℝ) * p ≤ 1 := by
      calc
        16 * α ^ 2 * (τ : ℝ) * p = (16 * α * (α * (τ : ℝ))) * p := by ring
        _ ≤ (16 * (1 / 484) * (1 / 484)) * 1 :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hα_le_484 (by positivity))
                hατ_le (by positivity) (by positivity))
              hp1 hp0 (by positivity)
        _ ≤ 1 := by norm_num
    have h1 : 16 * α ^ 2 * (τ : ℝ) * p * α ^ q ≤ 1 * α ^ q :=
      mul_le_mul_of_nonneg_right hcoeff1 (pow_nonneg hα₀ q)
    have hdiv_le : 2 * α ^ q / (τ : ℝ) ≤ 2 * α ^ q :=
      div_le_self (by positivity) hτ_ge1
    linarith
  have hsingle :
      2 * p * α * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ∂μ) +
        2 * p * α ^ (q + 1) * σ ^ 2 ≤
      5 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
        α * (τ : ℝ) * p * σ ^ 2 * (ζ' / (N : ℝ) + 3 * α ^ q) := by
    have hcl2' :
        (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
          480 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q) := hcl2
    have hδ_nn : 0 ≤ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc
      2 * p * α * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ) ω ∂μ) +
          2 * p * α ^ (q + 1) * σ ^ 2
          ≤ 2 * p * α * (2 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              2 * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ)) +
            2 * p * α ^ (q + 1) * σ ^ 2 :=
            add_le_add
              (mul_le_mul_of_nonneg_left hsplit_ktau_int (by positivity))
              le_rfl
      _ ≤ 2 * p * α * (2 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              2 * (480 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' *
                (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
                α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (360 * ζ' / (N : ℝ) + 4 * α ^ q))) +
            2 * p * α ^ (q + 1) * σ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcl2' zero_le_two)) (by positivity))
              le_rfl
      _ = (4 + 1920 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ') *
            (α * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ)) +
            α * (τ : ℝ) * p * σ ^ 2 *
              ((1440 * α ^ 2 * (τ : ℝ) * p * ζ') / (N : ℝ) +
                (16 * α ^ 2 * (τ : ℝ) * p * α ^ q + 2 * α ^ q / (τ : ℝ))) := by
            rw [pow_succ']
            field_simp [hτ_pos.ne']
            ring
      _ ≤ (5 * (τ : ℝ) * ζ') * (α * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ)) +
            α * (τ : ℝ) * p * σ ^ 2 * (ζ' / (N : ℝ) + 3 * α ^ q) :=
            add_le_add
              (mul_le_mul_of_nonneg_right hcoeff_δ
                (mul_nonneg (mul_nonneg hα₀ hp0) hδ_nn))
              (mul_le_mul_of_nonneg_left
                (add_le_add (div_le_div_of_nonneg_right hcoeff_N hN_pos.le) hcoeff_q)
                (mul_nonneg (mul_nonneg (mul_nonneg hα₀ hτ_pos.le) hp0) (sq_nonneg σ)))
      _ = 5 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            α * (τ : ℝ) * p * σ ^ 2 * (ζ' / (N : ℝ) + 3 * α ^ q) := by ring
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  calc
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) *
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫ ∂μ
        ≤ ((N : ℝ)⁻¹) * ∑ _ : Fin N,
            (5 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              α * (τ : ℝ) * p * σ ^ 2 * (ζ' / (N : ℝ) + 3 * α ^ q)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            (hagent_bd i).trans hsingle) (by positivity)
    _ = 5 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          α * (τ : ℝ) * p * σ ^ 2 * (ζ' / (N : ℝ) + 3 * α ^ q) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']

/-- **Lemma 4**: For $\alpha \le \frac{1}{484\tau\zeta'}$ and
$k \ge 2\tau$, the expected residual inner product $\psi_k = \langle \mathbf{v}_k -
\bar{\mathbf{g}}_N(\theta_k), \theta_k - \theta^* \rangle$ satisfies
$$\mathbb{E}[\psi_k] \le \alpha \tau p \left(3191 \zeta' \mathbb{E}[\delta_k^2] +
\sigma^2 \left(\frac{2461 \zeta'}{N} + 30 \alpha^q\right)\right).$$ -/
theorem lemma_claim_3 {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → ℝ} (hπ : IsProbDist π) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα₀ : 0 ≤ α) (θStar : EuclideanSpace ℝ (Fin m))
    (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q τ k : ℕ} (hq : 2 ≤ q) (hτ : 1 ≤ τ) (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q))
    (hα : α ≤ 1 / (484 * (τ : ℝ) * max 1 ζ)) (hk : 2 * τ ≤ k) :
    (∫ ω : QFedTDProbSpace N S Ωq, psiAt Φ Pμ rμ γ π Q θ₀ α θStar ω k
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    α * (τ : ℝ) * p *
      (3191 * (max 1 ζ) *
        (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
        (max 1 (max rbar ‖θStar‖)) ^ 2 *
          (2461 * (max 1 ζ) / (N : ℝ) + 30 * α ^ q)) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  obtain ⟨_, hατ_le⟩ := alpha_tau_zeta_le_bounds hα
  have hα_le_eighth : α ≤ 1 / 8 := by nlinarith
  let gN (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
    ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k
  let gN_tau (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
    ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
      tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)
  let gBarN (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
    steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k
  let gBarN_tau (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
    ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
      steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)
  let T₁ (ω : QFedTDProbSpace N S Ωq) : ℝ :=
    ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω,
      gN ω - gBarN ω⟫
  let T₂ (ω : QFedTDProbSpace N S Ωq) : ℝ :=
    ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar, gN_tau ω - gBarN_tau ω⟫
  let T₃ (ω : QFedTDProbSpace N S Ωq) : ℝ :=
    ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar, gN ω - gN_tau ω⟫
  let T₄ (ω : QFedTDProbSpace N S Ωq) : ℝ :=
    ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar, gBarN_tau ω - gBarN ω⟫
  let T₅ (ω : QFedTDProbSpace N S Ωq) : ℝ :=
    ⟪qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar,
      aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) - gN ω⟫
  have hpsi_split (ω : QFedTDProbSpace N S Ωq) :
      psiAt Φ Pμ rμ γ π Q θ₀ α θStar ω k =
        T₁ ω + T₂ ω + T₃ ω + T₄ ω + T₅ ω := by
    dsimp only [T₁, T₂, T₃, T₄, T₅, gBarN]
    rw [psiAt_def, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_sub_left,
      inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_sub_right, inner_sub_right]
    simp only [real_inner_comm]
    ring
  have memLp_erasure_smul (i : Fin N)
      {f : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 μ) :
      MemLp (fun ω ↦ erasureIndicator (ω.2.2 k i) • f ω) 2 μ := by
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine hf.norm.mono' (hb_meas.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _)
  have hgN_memLp : MemLp gN 2 μ :=
    MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ memLp_erasure_smul i
      (memLp_localTDAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i)) ((N : ℝ)⁻¹)
  have hgN_tau_memLp : MemLp gN_tau 2 μ := by
    refine MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ memLp_erasure_smul i ?_)
      ((N : ℝ)⁻¹)
    let f_i (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
      tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)
    have hf_i_memLp : MemLp f_i 2 μ := by
      have hθ := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ)
      have hm : AEStronglyMeasurable f_i μ := by
        have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
            tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2)) := by
          refine measurable_from_prod_countable_left fun p ↦ ?_
          have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦
              tdDir Φ γ θ (p.1, rμ p.1, p.2)) := by
            rw [funext fun θ ↦ tdDir_def Φ γ θ _]
            fun_prop
          exact hcont.measurable
        have hobs : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
            (ω.1 i k, ω.1 i (k + 1))) :=
          ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
            ((measurable_pi_apply (k + 1)).comp ((measurable_pi_apply i).comp measurable_fst))
        exact (hstep.comp ((measurable_qfedTDIterate Φ rμ γ hQ.measurable_uncurry θ₀ α
          (k - τ)).prodMk hobs)).aestronglyMeasurable
      have hbd := (hθ.norm.const_mul 2).add (memLp_const (2 * rbar))
      refine hbd.mono' hm (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply]
      exact norm_tdDir_le_two hΦ hγ₀ hγ₁ _ (o := obsAt rμ ω i k) (hr (ω.1 i k))
    exact hf_i_memLp
  have hgBarN_memLp : MemLp gBarN 2 μ :=
    memLp_steadyFedDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ π s₀ hQ θ₀ α hp0 hp1 k
  have hgBarN_tau_memLp : MemLp gBarN_tau 2 μ :=
    MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ memLp_erasure_smul i
      (memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π
        (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ)))) ((N : ℝ)⁻¹)
  have hθk_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hθktau_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ)
  have hT₁_int : Integrable T₁ μ :=
    MemLp.integrable_inner (hθk_memLp.sub hθktau_memLp) (hgN_memLp.sub hgBarN_memLp)
  have hT₂_int : Integrable T₂ μ :=
    MemLp.integrable_inner (hθktau_memLp.sub (memLp_const θStar))
      (hgN_tau_memLp.sub hgBarN_tau_memLp)
  have hT₃_int : Integrable T₃ μ :=
    MemLp.integrable_inner (hθktau_memLp.sub (memLp_const θStar)) (hgN_memLp.sub hgN_tau_memLp)
  have hT₄_int : Integrable T₄ μ :=
    MemLp.integrable_inner (hθktau_memLp.sub (memLp_const θStar))
      (hgBarN_tau_memLp.sub hgBarN_memLp)
  have hT₅_int : Integrable T₅ μ :=
    MemLp.integrable_inner (hθk_memLp.sub (memLp_const θStar))
      ((memLp_aggDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).sub hgN_memLp)
  have hT₂_bd :
      (∫ ω, T₂ ω ∂μ) ≤
        5 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          α * (τ : ℝ) * p * σ ^ 2 * (ζ' / (N : ℝ) + 3 * α ^ q) :=
    lemma_claim_3_T2_bound hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ hα₀ θStar hθStar
      hp0 hp1 hq hτ htau hα hk
  have hT₅_eq_zero : (∫ ω, T₅ ω ∂μ) = 0 :=
    lemma_claim_3_T5_eq_zero hΦ Pμ hP hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k
  have hint12 : Integrable (fun ω ↦ T₁ ω + T₂ ω) μ := hT₁_int.add hT₂_int
  have hint123 : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω) μ := hint12.add hT₃_int
  have hint1234 : Integrable (fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω) μ := hint123.add hT₄_int
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · have hT₁_0 : T₁ = fun _ ↦ 0 := by
      ext ω
      dsimp only [T₁]
      rw [qfedTDIterate_stepSize_zero, qfedTDIterate_stepSize_zero, sub_self, inner_zero_left]
    have hT₃_0 : T₃ = fun _ ↦ 0 := by
      ext ω
      dsimp only [T₃, gN, gN_tau]
      simp_rw [localTDAt_def]
      rw [qfedTDIterate_stepSize_zero, qfedTDIterate_stepSize_zero, sub_self, inner_zero_right]
    have hT₄_0 : T₄ = fun _ ↦ 0 := by
      ext ω
      dsimp only [T₄, gBarN, gBarN_tau]
      simp_rw [steadyFedDirAt_def]
      rw [qfedTDIterate_stepSize_zero, qfedTDIterate_stepSize_zero, sub_self, inner_zero_right]
    have hT₂_0 : (∫ ω, T₂ ω ∂μ) ≤ 0 := by
      simpa using hT₂_bd
    simp_rw [hpsi_split]
    rw [integral_add hint1234 hT₅_int,
      integral_add hint123 hT₄_int,
      integral_add hint12 hT₃_int,
      integral_add hT₁_int hT₂_int,
      hT₁_0, hT₃_0, hT₄_0, hT₅_eq_zero]
    simp only [integral_zero, zero_add, add_zero]
    linarith
  have hcl2 := lemma_claim_2 hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ hα₀ θStar hθStar
    hp0 hp1 hq hτ htau hα hk
  have hT₁_bd :
      (∫ ω, T₁ ω ∂μ) ≤
        304 * α * (τ : ℝ) * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          α * (τ : ℝ) * p * σ ^ 2 * (300 * ζ' / (N : ℝ) + 3 * α ^ q) :=
    lemma_claim_3_T1_bound hN hΦ Pμ hP hr hγ₀ hγ₁ hπ s₀ hQ θ₀ hα_pos θStar hθStar
      hp0 hp1 hq hτ htau hα hk
  have hT₃_bd :
      (∫ ω, T₃ ω ∂μ) ≤
        1441 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          6 * α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
    refine psiAt_lipschitz_pairing_bound hN Pμ hP hγ₀ hγ₁ s₀ hQ θ₀ hα_pos θStar
      hp0 hp1 hτ hα hk hcl2 hT₃_int fun ω ↦ ?_
    dsimp only [T₃, gN, gN_tau]
    rw [← smul_sub, inner_smul_right, ← Finset.sum_sub_distrib, inner_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [localTDAt_def, ← smul_sub, inner_smul_right]
    refine mul_le_mul_of_nonneg_left ?_ (erasureIndicator_nonneg _)
    have hcs := real_inner_le_norm (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar)
      (tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k) -
        tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k))
    have hlip := norm_tdDir_sub_le hΦ hγ₀ hγ₁
      (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)
    rw [norm_sub_rev (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) θStar] at hcs
    calc
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k) -
            tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)⟫
          ≤ ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
              ‖tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k) -
                tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k)‖ := hcs
      _ ≤ ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
            (2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) :=
            mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = 2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
            ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ := by ring
  have hT₄_bd :
      (∫ ω, T₄ ω ∂μ) ≤
        1441 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          6 * α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
    refine psiAt_lipschitz_pairing_bound hN Pμ hP hγ₀ hγ₁ s₀ hQ θ₀ hα_pos θStar
      hp0 hp1 hτ hα hk hcl2 hT₄_int fun ω ↦ ?_
    dsimp only [T₄, gBarN_tau, gBarN]
    rw [steadyFedDirAt_def, ← smul_sub, inner_smul_right, ← Finset.sum_sub_distrib, inner_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [← smul_sub, inner_smul_right]
    refine mul_le_mul_of_nonneg_left ?_ (erasureIndicator_nonneg _)
    have hcs := real_inner_le_norm (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar)
      (steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
        steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω))
    have hlip := norm_steadyTDDir_sub_le hΦ hP rμ hγ₀ hγ₁ hπ
      (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (qfedTDIterate Φ rμ γ Q θ₀ α k ω)
    rw [norm_sub_rev (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) θStar] at hcs
    rw [norm_sub_rev (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)
      (qfedTDIterate Φ rμ γ Q θ₀ α k ω)] at hlip
    calc
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫
          ≤ ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
              ‖steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
                steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ := hcs
      _ ≤ ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
            (2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖) :=
            mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = 2 * ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ *
            ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω‖ := by ring
  simp_rw [hpsi_split]
  rw [integral_add hint1234 hT₅_int,
    integral_add hint123 hT₄_int,
    integral_add hint12 hT₃_int,
    integral_add hT₁_int hT₂_int, hT₅_eq_zero, add_zero]
  calc
    (∫ ω, T₁ ω ∂μ) + (∫ ω, T₂ ω ∂μ) + (∫ ω, T₃ ω ∂μ) + (∫ ω, T₄ ω ∂μ)
        ≤ (304 * α * (τ : ℝ) * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              α * (τ : ℝ) * p * σ ^ 2 * (300 * ζ' / (N : ℝ) + 3 * α ^ q)) +
            (5 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              α * (τ : ℝ) * p * σ ^ 2 * (ζ' / (N : ℝ) + 3 * α ^ q)) +
            (1441 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              6 * α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q)) +
            (1441 * α * (τ : ℝ) * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
              6 * α * (τ : ℝ) * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q)) :=
          add_le_add (add_le_add (add_le_add hT₁_bd hT₂_bd) hT₃_bd) hT₄_bd
    _ = α * (τ : ℝ) * p *
          (3191 * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            σ ^ 2 * (2461 * ζ' / (N : ℝ) + 30 * α ^ q)) := by ring

end TechnicalLemmas

end Papers.arxiv_2305_08104
