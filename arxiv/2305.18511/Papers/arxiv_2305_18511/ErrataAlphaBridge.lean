module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18511.JointWitness

/-!
# Contextual Bandits with Budgeted Information Reveal: Gap, Alpha, and Bridge Errata

Formalizes genuine intended-domain counterexamples refuting the minimum-gap formula, inverted
competitive-ratio factor, and Algorithm 2 vs. Algorithm 3 bridging claim in the compiled source
`arXiv:2305.18511v1`:

1. `erratum_formula_etaMin_eq_zero_lt_etaMinPos`: literal `min_s max(u^*_s - v^*, 0) = 0` vs. the
   positive minimum gap `η_{min}^+ > 0` (`auxiliary.tex:351`).
2. `erratum_inverted_alpha_theorem1`: inverted competitive-ratio factor
   `α = (1 + 1/(c - 1)) / η_{min}` in Theorem 1 (`UCB.tex:67,71-78`).
3. `erratum_bridging_alg2_vs_alg3`: Algorithm 2 vs. Algorithm 3 auxiliary value bridging
   discrepancy in the proof of Theorem 1 (`proofs.tex:449-458`).

## Source correspondence
- `auxiliary.tex:351`, `UCB.tex:67,71-78`, `proofs.tex:449-458`.

## Formalization Notes
Logs compiling counterexamples for Errata 1 and 2 in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

/-! ### 1. Erratum 1: Literal `etaMin` Formula Equal to `0` (`auxiliary.tex:351`) -/

section Erratum1

private noncomputable def etaMinCounterPhi : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0, 0 => WithLp.toLp 2 ![1 / 2, 0]
  | 0, 1 => WithLp.toLp 2 ![0, 0]
  | 1, 0 => WithLp.toLp 2 ![1 / 2, 0]
  | 1, 1 => WithLp.toLp 2 ![1, 0]

/-- `2 × 2 × 2` `[0, 1]`-reward linear contextual bandit where context `0` has `u^*_0 - v^* = 0`
and context `1` has `u^*_1 - v^* = 1 / 2`, distinguishing `etaMin = 0` from `etaMinPos = 1 / 2`.
-/
noncomputable def etaMinCounterBandit : LinearContextualBandit 2 2 2 where
  phi := etaMinCounterPhi
  thetaStar := WithLp.toLp 2 ![1, 0]
  pStar := ![1 / 2, 1 / 2]
  pStar_nonneg k := by fin_cases k <;> norm_num
  pStar_sum_one := by simp [Fin.sum_univ_two]; norm_num

private lemma etaMinCounter_inner (k a : Fin 2) :
    inner ℝ etaMinCounterBandit.thetaStar (etaMinCounterBandit.phi k a) =
      etaMinCounterPhi k a 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [etaMinCounterBandit, RCLike.inner_apply]

private lemma etaMinCounter_uStar (k : Fin 2) :
    etaMinCounterBandit.uStar k = if k = 0 then 1 / 2 else 1 := by
  rw [LinearContextualBandit.uStar_eq_sup', sup'_fin_two, etaMinCounter_inner, etaMinCounter_inner]
  fin_cases k <;> norm_num [etaMinCounterPhi]

private lemma etaMinCounter_vStar : etaMinCounterBandit.vStar = 1 / 2 := by
  have hb : ∀ a : Fin 2, inner ℝ etaMinCounterBandit.thetaStar
      (etaMinCounterBandit.barPhi a) = 1 / 2 := fun a ↦ by
    rw [LinearContextualBandit.inner_thetaStar_barPhi, Fin.sum_univ_two, etaMinCounter_inner,
      etaMinCounter_inner]
    fin_cases a <;> norm_num [etaMinCounterBandit, etaMinCounterPhi]
  rw [LinearContextualBandit.vStar_eq_sup', sup'_fin_two, hb 0, hb 1, max_self]

/-- Erratum 1 (`auxiliary.tex:351`): on a `[0, 1]`-reward bandit satisfying `0 ≤ u^*_s - v^* ≤ 1`
for all `s`, the literal formula `min_s max(u^*_s - v^*, 0)` equals `0` whereas `etaMinPos = 1 / 2`
is strictly positive. -/
theorem erratum_formula_etaMin_eq_zero_lt_etaMinPos :
    (∀ k a, inner ℝ etaMinCounterBandit.thetaStar (etaMinCounterBandit.phi k a) ∈ Set.Icc 0 1) ∧
      (∀ s, 0 ≤ etaMinCounterBandit.uStar s - etaMinCounterBandit.vStar ∧
        etaMinCounterBandit.uStar s - etaMinCounterBandit.vStar ≤ 1) ∧
      etaMinCounterBandit.etaMin = 0 ∧
      etaMinCounterBandit.etaMinPos = 1 / 2 ∧
      etaMinCounterBandit.etaMin < etaMinCounterBandit.etaMinPos := by
  have hRew : ∀ k a,
      inner ℝ etaMinCounterBandit.thetaStar (etaMinCounterBandit.phi k a) ∈ Set.Icc 0 1 :=
    fun k a ↦ by
      rw [etaMinCounter_inner]
      fin_cases k <;> fin_cases a <;> norm_num [etaMinCounterPhi]
  have hGap : ∀ s, 0 ≤ etaMinCounterBandit.uStar s - etaMinCounterBandit.vStar ∧
      etaMinCounterBandit.uStar s - etaMinCounterBandit.vStar ≤ 1 := fun s ↦ by
    rw [etaMinCounter_uStar, etaMinCounter_vStar]
    fin_cases s <;> norm_num
  have hMin : etaMinCounterBandit.etaMin = 0 := by
    rw [LinearContextualBandit.etaMin_def]
    refine le_antisymm ?_ (le_ciInf fun s ↦ le_max_right _ _)
    exact (ciInf_le (Finite.bddBelow_range _) 0).trans_eq (by
      rw [etaMinCounter_uStar, etaMinCounter_vStar]; norm_num)
  have hPos : etaMinCounterBandit.etaMinPos = 1 / 2 := by
    classical
    rw [LinearContextualBandit.etaMinPos_def]
    dsimp only
    have hs : (Finset.univ.image fun s : Fin 2 ↦
        etaMinCounterBandit.uStar s - etaMinCounterBandit.vStar).filter (fun x ↦ 0 < x) =
        {1 / 2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, rfl⟩, hx⟩
        fin_cases s <;> simp_all [etaMinCounter_uStar, etaMinCounter_vStar]
        norm_num
      · rintro rfl
        refine ⟨⟨1, ?_⟩, by norm_num⟩
        rw [etaMinCounter_uStar, etaMinCounter_vStar]; norm_num
    split_ifs with hne
    · exact finset_min'_singleton_eq hne hs
    · exfalso; rw [hs] at hne; exact hne (Finset.singleton_nonempty _)
  refine ⟨hRew, hGap, hMin, hPos, by linarith⟩

end Erratum1

/-! ### 2. Erratum 2: Inverted `α` (`UCB.tex:67,71-78`) & Alg 2 vs. Alg 3 (`proofs.tex:449-458`)
-/

section Erratum2

private noncomputable def invAlphaPhi : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0, 0 => WithLp.toLp 2 ![1, 0]
  | 0, 1 => WithLp.toLp 2 ![998 / 1000, 0]
  | 1, 0 => WithLp.toLp 2 ![998 / 1000, 0]
  | 1, 1 => WithLp.toLp 2 ![1, 0]

/-- `2 × 2 × 2` `[0, 1]`-reward linear contextual bandit with `etaMin = etaMinPos = 1 / 1000`,
refuting Theorem 1's literal inverted factor `α_lit = (1 + 1 / (c - 1)) / η_{min} > 1`. -/
noncomputable def invAlphaBandit : LinearContextualBandit 2 2 2 where
  phi := invAlphaPhi
  thetaStar := WithLp.toLp 2 ![1, 0]
  pStar := ![1 / 2, 1 / 2]
  pStar_nonneg k := by fin_cases k <;> norm_num
  pStar_sum_one := by simp [Fin.sum_univ_two]; norm_num

private lemma invAlpha_inner (k a : Fin 2) :
    inner ℝ invAlphaBandit.thetaStar (invAlphaBandit.phi k a) = invAlphaPhi k a 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [invAlphaBandit, RCLike.inner_apply]

private lemma invAlpha_uStar (k : Fin 2) : invAlphaBandit.uStar k = 1 := by
  rw [LinearContextualBandit.uStar_eq_sup', sup'_fin_two, invAlpha_inner, invAlpha_inner]
  fin_cases k <;> norm_num [invAlphaPhi]

private lemma invAlpha_vStar : invAlphaBandit.vStar = 999 / 1000 := by
  have hb : ∀ a : Fin 2, inner ℝ invAlphaBandit.thetaStar (invAlphaBandit.barPhi a) =
      999 / 1000 := fun a ↦ by
    rw [LinearContextualBandit.inner_thetaStar_barPhi, Fin.sum_univ_two, invAlpha_inner,
      invAlpha_inner]
    fin_cases a <;> norm_num [invAlphaBandit, invAlphaPhi]
  rw [LinearContextualBandit.vStar_eq_sup', sup'_fin_two, hb 0, hb 1, max_self]

/-- Erratum 2a (`UCB.tex:67,71-78`): with the paper's inverted factor
`α_lit = (1 + 1 / (c - 1)) / η_{min} > 1`, Theorem 1 asserts a negative upper bound
`RHS_lit < 0 ≤ E[alg3Regret]` on a `[0, 1]`-reward instance with `B = 5 > 2|A|` and `0 < η_{min}`.
-/
theorem erratum_inverted_alpha_theorem1 :
    (∀ k a, inner ℝ invAlphaBandit.thetaStar (invAlphaBandit.phi k a) ∈ Set.Icc 0 1) ∧
      (∀ s, 0 < invAlphaBandit.uStar s - invAlphaBandit.vStar ∧
        invAlphaBandit.uStar s - invAlphaBandit.vStar ≤ 1) ∧
      invAlphaBandit.etaMin = 1 / 1000 ∧
      invAlphaBandit.etaMinPos = 1 / 1000 ∧
      (∀ k a, ‖invAlphaBandit.phi k a‖ ≤ 1) ∧
      ‖invAlphaBandit.thetaStar‖ ≤ 1 ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω)
        (ℱ_act : Filtration ℕ mΩ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : ℕ → Ω → Fin 2) (O η : ℕ → Ω → ℝ),
        (∀ t, ℱ_pre t ≤ ℱ_ctx t) ∧ (∀ t, ℱ_ctx t ≤ ℱ_act t) ∧ (∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) ∧
        (∀ t, Measurable[ℱ_ctx t] (S t)) ∧ iIndepFun S P ∧
        (∀ t k, P.real {ω | S t ω = k} = invAlphaBandit.pStar k) ∧
        (∀ t, Measurable[ℱ_pre (t + 1)] (η t)) ∧
        IsCondSubgaussian ℱ_act P η 1 ∧
        (∀ t, Measurable[ℱ_act t] (O t)) ∧ (∀ t ω, O t ω = 0 ∨ O t ω = 1) ∧
        (∀ t, P[O t | ℱ_ctx t] =ᵐ[P]
          alg3RevealProb invAlphaBandit 5 1 (1 / 2) (fun _ ↦ 0) S O η t) ∧
        let c := (1 + 1 / (5 : ℝ)) ^ (5 : ℝ)
        let α_lit := (1 + 1 / (c - 1)) / invAlphaBandit.etaMin
        Real.sqrt (8 * 1 * 2 * alg3Gamma 2 1 1 1 (1 / 2) ^ 2 *
          Real.log (((2 : ℝ) + 1 * 1 ^ 2 * 1 ^ 2) / 2)) +
          1 * ∑ t : Fin 1, ∫ ω, alg3BetaFinal invAlphaBandit 5 1 (1 / 2)
            (fun _ ↦ 0) S O η t.1 ω ∂P +
          (1 - α_lit) * ∫ ω, clairvoyantRewardOptVal invAlphaBandit 1 5 (fun t ↦ S t.1 ω) ∂P < 0 ∧
        0 ≤ ∫ ω, alg3Regret invAlphaBandit 1 5 1 (1 / 2) (fun _ ↦ 0) S O η ω ∂P := by
  have hRew : ∀ k a, inner ℝ invAlphaBandit.thetaStar (invAlphaBandit.phi k a) ∈ Set.Icc 0 1 :=
    fun k a ↦ by rw [invAlpha_inner]; fin_cases k <;> fin_cases a <;> norm_num [invAlphaPhi]
  have hGap : ∀ s, 0 < invAlphaBandit.uStar s - invAlphaBandit.vStar ∧
      invAlphaBandit.uStar s - invAlphaBandit.vStar ≤ 1 := fun s ↦ by
    rw [invAlpha_uStar, invAlpha_vStar]; norm_num
  have hMin : invAlphaBandit.etaMin = 1 / 1000 := by
    rw [LinearContextualBandit.etaMin_def]
    refine le_antisymm ?_ (le_ciInf fun s ↦ by
      rw [invAlpha_uStar, invAlpha_vStar]; norm_num)
    exact (ciInf_le (Finite.bddBelow_range _) 0).trans_eq (by
      rw [invAlpha_uStar, invAlpha_vStar]; norm_num)
  have hPos : invAlphaBandit.etaMinPos = 1 / 1000 := by
    rw [← invAlphaBandit.etaMin_eq_etaMinPos fun s ↦ (hGap s).1, hMin]
  have hPhi : ∀ k a, ‖invAlphaBandit.phi k a‖ ≤ 1 := fun k a ↦ by
    have hsq : ‖invAlphaBandit.phi k a‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      fin_cases k <;> fin_cases a <;>
        simp [invAlphaBandit, invAlphaPhi, Fin.sum_univ_two] <;> norm_num
    nlinarith [norm_nonneg (invAlphaBandit.phi k a)]
  have hTh : ‖invAlphaBandit.thetaStar‖ ≤ 1 := by
    have hsq : ‖invAlphaBandit.thetaStar‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [invAlphaBandit, Fin.sum_univ_two]
    nlinarith [norm_nonneg invAlphaBandit.thetaStar]
  let p := invAlphaBandit.pStar
  have hp0 : ∀ k, 0 ≤ p k := invAlphaBandit.pStar_nonneg
  have hp1 : ∑ k, p k = 1 := invAlphaBandit.pStar_sum_one
  let P := witnessMeasure p
  have : IsProbabilityMeasure P := isProbabilityMeasure_witnessMeasure hp0 hp1
  let sp : (ℕ → WitnessOmega 2 → ℝ) → ℕ → WitnessOmega 2 → ℝ := fun O t ω ↦
    alg3RevealProb invAlphaBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta t ω
  have hc : ∀ O₁ O₂ t ω, (∀ k < t, O₁ k ω = O₂ k ω) → sp O₁ t ω = sp O₂ t ω :=
    fun O₁ O₂ t ω h ↦ alg3RevealProb_congr_lt invAlphaBandit 5 1 (1 / 2) (fun _ ↦ 0)
      witnessS O₁ O₂ witnessEta t ω h
  have hm : ∀ O t, (∀ k < t, Measurable[witnessActAt 2 k] (O k)) →
      Measurable[witnessCtx 2 t] (sp O t) := fun O t hO ↦ by
    let O' : ℕ → WitnessOmega 2 → ℝ := fun k ω ↦ if k < t then O k ω else 0
    have hO' : ∀ k, Measurable[witnessFiltration 2 k] (O' k) := fun k ↦ by
      rw [witnessFiltration_apply]
      dsimp only [O']
      split_ifs with hk
      · exact hO k hk
      · exact measurable_const
    rw [show sp O t = sp O' t from funext fun ω ↦ hc O O' t ω fun k hk ↦ by simp [O', hk]]
    exact (alg3_measurable (ℱ_act := witnessFiltration 2) (witness_pre_le_ctx 2)
      (witness_ctx_le_filtration 2) (witness_filtration_le_pre_succ 2) invAlphaBandit 5 1 (1 / 2)
      (fun _ ↦ 0) measurable_witnessS hO' measurable_witnessEta t).2.2.2.2.2.2.2.2.2.1
  let O := coupledReveal sp
  have hO_m : ∀ t, Measurable[witnessFiltration 2 t] (O t) := fun t ↦ by
    rw [witnessFiltration_apply]; exact (coupledReveal_measurable_cond sp hc hm).1 t
  have hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1 := coupledReveal_bin sp
  have hO_cond : ∀ t, P[O t | witnessCtx 2 t] =ᵐ[P] sp O t :=
    coupledReveal_condExp hp0 hp1 sp hc hm (fun t ω ↦
      ⟨(alg3Prefix_pd_invariants invAlphaBandit (by norm_num) 1 (1 / 2) (fun _ ↦ le_rfl)
          witnessS O witnessEta t ω).2.2.2.1,
        (alg3Prefix_pd_invariants invAlphaBandit (by norm_num) 1 (1 / 2) (fun _ ↦ le_rfl)
          witnessS O witnessEta t ω).2.2.2.2.1⟩)
  refine ⟨hRew, hGap, hMin, hPos, hPhi, hTh, WitnessOmega 2, inferInstance, witnessPre 2,
    witnessCtx 2, witnessFiltration 2, P, inferInstance, witnessS, O, witnessEta,
    witness_pre_le_ctx 2, witness_ctx_le_filtration 2, witness_filtration_le_pre_succ 2,
    measurable_witnessS, iIndepFun_witnessS hp0 hp1, measureReal_witnessS_eq hp0 hp1,
    measurable_witnessEta, isCondSubgaussianSeq_witnessEta hp0 hp1, hO_m, hO_bin, hO_cond, ?_, ?_⟩
  · have hbar_eq : invAlphaBandit.barPhi 0 = invAlphaBandit.barPhi 1 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, invAlphaBandit, invAlphaPhi]
        norm_num
      · simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, invAlphaBandit, invAlphaPhi]
    have hbeta_zero : ∀ ω, alg3BetaFinal invAlphaBandit 5 1 (1 / 2)
        (fun _ ↦ 0) witnessS O witnessEta 0 ω = 0 := fun ω ↦ by
      have hinv := alg3Prefix_pd_invariants invAlphaBandit (B := 5) (by norm_num) 1 (1 / 2)
        (fun _ ↦ le_rfl) witnessS O witnessEta 0 ω
      have hld0 : invAlphaBandit.learnDiff (alg3TildePair invAlphaBandit 5 1 (1 / 2)
          (fun _ ↦ 0) witnessS O witnessEta 0 ω).1
          (alg3HatPair invAlphaBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω).1 = 0 := by
        rw [LinearContextualBandit.learnDiff_eq_norm]
        have hbar_all : ∀ x : Fin 2, invAlphaBandit.barPhi x = invAlphaBandit.barPhi 0 :=
          fun x ↦ by
            by_cases hx : x = 0
            · simp [hx]
            · have hx1 : x = 1 :=
                Fin.ext (by have := x.isLt; have := Fin.val_ne_of_ne hx; omega)
              simp [hx1, hbar_eq]
        set a₁ := (alg3TildePair invAlphaBandit 5 1 (1 / 2)
          (fun _ ↦ 0) witnessS O witnessEta 0 ω).1
        set a₂ := (alg3HatPair invAlphaBandit 5 1 (1 / 2)
          (fun _ ↦ 0) witnessS O witnessEta 0 ω).1
        rw [hbar_all a₁, hbar_all a₂, sub_self, norm_zero]
      linarith [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2]
    have hcl_eq : ∀ ω, clairvoyantRewardOptVal invAlphaBandit 1 5 (fun t ↦ witnessS t.1 ω) = 1 :=
      fun ω ↦ by
        rw [linearBandit_clairvoyant_one_eq_uStar invAlphaBandit _ (by norm_num),
          invAlpha_uStar, invAlpha_vStar]
        norm_num
    have hc_val : (1 + 1 / (5 : ℝ)) ^ (5 : ℝ) = 7776 / 3125 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num]
      exact (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
    have hlog32 : Real.log (((2 : ℝ) + 1 * 1 ^ 2 * 1 ^ 2) / 2) ≤ 1 / 2 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    have hlog_nn : 0 ≤ Real.log (((2 : ℝ) + 1 * 1 ^ 2 * 1 ^ 2) / 2) :=
      Real.log_nonneg (by norm_num)
    have hγ_bd : alg3Gamma 2 1 1 1 (1 / 2) ≤ 3 := by
      rw [alg3Gamma_def]
      have hsq : Real.sqrt (2 * Real.log (1 / (1 / 2 : ℝ)) +
          2 * Real.log (1 + 1 * 1 ^ 2 * 1 ^ 2 / 2)) ≤ 2 := by
        refine Real.sqrt_le_iff.mpr ⟨zero_le_two, ?_⟩
        have h1 : Real.log (1 + (1 : ℝ) * 1 ^ 2 * 1 ^ 2 / 2) ≤ 1 / 2 := by
          rw [show (1 : ℝ) + 1 * 1 ^ 2 * 1 ^ 2 / 2 = ((2 : ℝ) + 1 * 1 ^ 2 * 1 ^ 2) / 2 by ring]
          exact hlog32
        nlinarith [hlog2, h1]
      linarith
    have hsqrt_bd : Real.sqrt (8 * 1 * 2 * alg3Gamma 2 1 1 1 (1 / 2) ^ 2 *
        Real.log (((2 : ℝ) + 1 * 1 ^ 2 * 1 ^ 2) / 2)) ≤ 9 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hγ_nn : 0 ≤ alg3Gamma 2 1 1 1 (1 / 2) :=
        zero_le_one.trans (one_le_alg3Gamma _ _ _ _ _)
      nlinarith [sq_nonneg (alg3Gamma 2 1 1 1 (1 / 2)), hγ_bd, hlog32, hlog_nn]
    simp only [Fin.val_zero, Fin.sum_univ_one, hbeta_zero, hcl_eq, integral_zero, integral_const,
      smul_eq_mul, probReal_univ, one_mul, mul_zero, add_zero]
    rw [hc_val, hMin]
    linarith [hsqrt_bd]
  · refine integral_nonneg fun ω ↦ ?_
    rw [alg3Regret_def,
      linearBandit_clairvoyant_one_eq_uStar invAlphaBandit _ (by norm_num),
      invAlpha_uStar, invAlpha_vStar, alg3Value_def, Fin.sum_univ_one]
    have h1 := (hRew (witnessS 0 ω)
      (alg3TildePrimePair invAlphaBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω).1).2
    have h2 := (invAlphaBandit.inner_thetaStar_barPhi_mem_Icc hRew
      (alg3HatPair invAlphaBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω).1).2
    simp only [Fin.val_zero]
    rw [max_eq_left (by norm_num : (999 / 1000 : ℝ) ≤ 1)]
    rcases hO_bin 0 ω with h0 | h1'
    · simp [h0]; linarith
    · simp [h1']; linarith

private noncomputable def bridgePhi : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0, 0 => WithLp.toLp 2 ![1, 0]
  | 0, 1 => WithLp.toLp 2 ![0, 0]
  | 1, 0 => WithLp.toLp 2 ![0, 0]
  | 1, 1 => WithLp.toLp 2 ![1 / 100, 19 / 10]

/-- `2 × 2 × 2` `[0, 1]`-reward linear contextual bandit where optimistic UCB uncertainty prefers
the context-unaware action `1` over `0`, separating `alg3AuxValue` from `alg2AuxValue`. -/
noncomputable def bridgeBandit : LinearContextualBandit 2 2 2 where
  phi := bridgePhi
  thetaStar := WithLp.toLp 2 ![1, 0]
  pStar := ![1 / 100, 99 / 100]
  pStar_nonneg k := by fin_cases k <;> norm_num
  pStar_sum_one := by simp [Fin.sum_univ_two]; norm_num

private lemma bridge_inner (k a : Fin 2) :
    inner ℝ bridgeBandit.thetaStar (bridgeBandit.phi k a) = bridgePhi k a 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [bridgeBandit, RCLike.inner_apply]

private lemma bridge_uStar (k : Fin 2) :
    bridgeBandit.uStar k = if k = 0 then 1 else 1 / 100 := by
  rw [LinearContextualBandit.uStar_eq_sup', sup'_fin_two, bridge_inner, bridge_inner]
  fin_cases k <;> norm_num [bridgePhi]

private lemma bridge_vStar : bridgeBandit.vStar = 1 / 100 := by
  have hb : ∀ a : Fin 2, inner ℝ bridgeBandit.thetaStar (bridgeBandit.barPhi a) =
      if a = 0 then 1 / 100 else 99 / 10000 := fun a ↦ by
    rw [LinearContextualBandit.inner_thetaStar_barPhi, Fin.sum_univ_two, bridge_inner,
      bridge_inner]
    fin_cases a <;> norm_num [bridgeBandit, bridgePhi]
  rw [LinearContextualBandit.vStar_eq_sup', sup'_fin_two, hb 0, hb 1]
  norm_num

/-- Erratum 2b (`proofs.tex:449-458`): even after replacing `α` with the corrected competitive ratio
`α_corr = η_{min}^+ (1 - 1 / (1 + 1/B)^B)`, `E[alg3AuxValue]` can remain strictly below both
`E[alg2AuxValue]` and `α_corr * E[V^{Clairvoyant}]`, falsifying the proof's claim
`V^{Clairvoyant} - E[alg3AuxValue] ≤ (1 - α_corr) E[V^{Clairvoyant}]`. -/
theorem erratum_bridging_alg2_vs_alg3 :
    (∀ k a, inner ℝ bridgeBandit.thetaStar (bridgeBandit.phi k a) ∈ Set.Icc 0 1) ∧
      (∀ s, 0 ≤ bridgeBandit.uStar s - bridgeBandit.vStar ∧
        bridgeBandit.uStar s - bridgeBandit.vStar ≤ 1) ∧
      bridgeBandit.etaMinPos = 99 / 100 ∧
      (∀ k a, ‖bridgeBandit.phi k a‖ ≤ 2) ∧
      ‖bridgeBandit.thetaStar‖ ≤ 1 ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω)
        (ℱ_act : Filtration ℕ mΩ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : ℕ → Ω → Fin 2) (O η : ℕ → Ω → ℝ),
        (∀ t, ℱ_pre t ≤ ℱ_ctx t) ∧ (∀ t, ℱ_ctx t ≤ ℱ_act t) ∧ (∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) ∧
        (∀ t, Measurable[ℱ_ctx t] (S t)) ∧ iIndepFun S P ∧
        (∀ t k, P.real {ω | S t ω = k} = bridgeBandit.pStar k) ∧
        (∀ t, Measurable[ℱ_pre (t + 1)] (η t)) ∧
        IsCondSubgaussian ℱ_act P η 1 ∧
        (∀ t, Measurable[ℱ_act t] (O t)) ∧ (∀ t ω, O t ω = 0 ∨ O t ω = 1) ∧
        (∀ t, P[O t | ℱ_ctx t] =ᵐ[P]
          alg3RevealProb bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) S O η t) ∧
        let α_corr := bridgeBandit.etaMinPos * (1 - 1 / (1 + 1 / (5 : ℝ)) ^ (5 : ℝ))
        ∫ ω, alg3AuxValue bridgeBandit 1 S O ω ∂P <
          ∫ ω, alg2AuxValue bridgeBandit 1 5 1 (1 / 2) (fun _ ↦ 0) S O η ω ∂P ∧
        (1 - α_corr) * ∫ ω, clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ S t.1 ω) ∂P <
          ∫ ω, (clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ S t.1 ω) -
            alg3AuxValue bridgeBandit 1 S O ω) ∂P := by
  have hRew : ∀ k a, inner ℝ bridgeBandit.thetaStar (bridgeBandit.phi k a) ∈ Set.Icc 0 1 :=
    fun k a ↦ by rw [bridge_inner]; fin_cases k <;> fin_cases a <;> norm_num [bridgePhi]
  have hGap : ∀ s, 0 ≤ bridgeBandit.uStar s - bridgeBandit.vStar ∧
      bridgeBandit.uStar s - bridgeBandit.vStar ≤ 1 := fun s ↦ by
    rw [bridge_uStar, bridge_vStar]; fin_cases s <;> norm_num
  have hPos : bridgeBandit.etaMinPos = 99 / 100 := by
    classical
    rw [LinearContextualBandit.etaMinPos_def]; dsimp only
    have hs : (Finset.univ.image fun s : Fin 2 ↦
        bridgeBandit.uStar s - bridgeBandit.vStar).filter (fun x ↦ 0 < x) = {99 / 100} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, rfl⟩, hx⟩
        fin_cases s <;> simp_all [bridge_uStar, bridge_vStar]
        norm_num
      · rintro rfl
        refine ⟨⟨0, ?_⟩, by norm_num⟩
        rw [bridge_uStar, bridge_vStar]; norm_num
    split_ifs with hne
    · exact finset_min'_singleton_eq hne hs
    · exfalso; rw [hs] at hne; exact hne (Finset.singleton_nonempty _)
  have hPhi : ∀ k a, ‖bridgeBandit.phi k a‖ ≤ 2 := fun k a ↦ by
    have hsq : ‖bridgeBandit.phi k a‖ ^ 2 ≤ 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      fin_cases k <;> fin_cases a <;>
        simp [bridgeBandit, bridgePhi, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (bridgeBandit.phi k a)]
  have hTh : ‖bridgeBandit.thetaStar‖ ≤ 1 := by
    have hsq : ‖bridgeBandit.thetaStar‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [bridgeBandit, Fin.sum_univ_two]
    nlinarith [norm_nonneg bridgeBandit.thetaStar]
  let p := bridgeBandit.pStar
  have hp0 : ∀ k, 0 ≤ p k := bridgeBandit.pStar_nonneg
  have hp1 : ∑ k, p k = 1 := bridgeBandit.pStar_sum_one
  let P := witnessMeasure p
  have : IsProbabilityMeasure P := isProbabilityMeasure_witnessMeasure hp0 hp1
  let sp : (ℕ → WitnessOmega 2 → ℝ) → ℕ → WitnessOmega 2 → ℝ := fun O t ω ↦
    alg3RevealProb bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta t ω
  have hc : ∀ O₁ O₂ t ω, (∀ k < t, O₁ k ω = O₂ k ω) → sp O₁ t ω = sp O₂ t ω :=
    fun O₁ O₂ t ω h ↦ alg3RevealProb_congr_lt bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0)
      witnessS O₁ O₂ witnessEta t ω h
  have hm : ∀ O t, (∀ k < t, Measurable[witnessActAt 2 k] (O k)) →
      Measurable[witnessCtx 2 t] (sp O t) := fun O t hO ↦ by
    let O' : ℕ → WitnessOmega 2 → ℝ := fun k ω ↦ if k < t then O k ω else 0
    have hO' : ∀ k, Measurable[witnessFiltration 2 k] (O' k) := fun k ↦ by
      rw [witnessFiltration_apply]
      dsimp only [O']
      split_ifs with hk
      · exact hO k hk
      · exact measurable_const
    rw [show sp O t = sp O' t from funext fun ω ↦ hc O O' t ω fun k hk ↦ by simp [O', hk]]
    exact (alg3_measurable (ℱ_act := witnessFiltration 2) (witness_pre_le_ctx 2)
      (witness_ctx_le_filtration 2) (witness_filtration_le_pre_succ 2) bridgeBandit 5 1 (1 / 2)
      (fun _ ↦ 0) measurable_witnessS hO' measurable_witnessEta t).2.2.2.2.2.2.2.2.2.1
  let O := coupledReveal sp
  have hO_m : ∀ t, Measurable[witnessFiltration 2 t] (O t) := fun t ↦ by
    rw [witnessFiltration_apply]; exact (coupledReveal_measurable_cond sp hc hm).1 t
  have hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1 := coupledReveal_bin sp
  have hO_cond : ∀ t, P[O t | witnessCtx 2 t] =ᵐ[P] sp O t :=
    coupledReveal_condExp hp0 hp1 sp hc hm (fun t ω ↦
      ⟨(alg3Prefix_pd_invariants bridgeBandit (by norm_num) 1 (1 / 2) (fun _ ↦ le_rfl)
          witnessS O witnessEta t ω).2.2.2.1,
        (alg3Prefix_pd_invariants bridgeBandit (by norm_num) 1 (1 / 2) (fun _ ↦ le_rfl)
          witnessS O witnessEta t ω).2.2.2.2.1⟩)
  have hr0_pos : 0 < alg3Radius 2 (1 / (1 : ℝ) ^ 2) (1 / 2) 1 :=
    zero_lt_one.trans_le (one_le_alg3Radius _ _ _ _)
  have hnorm_bar0 : ‖bridgeBandit.barPhi 0‖ = 1 / 100 := by
    have hsq : ‖bridgeBandit.barPhi 0‖ ^ 2 = (1 / 100 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, bridgeBandit, bridgePhi]
    nlinarith [norm_nonneg (bridgeBandit.barPhi 0)]
  have hnorm_bar1 : (1881 / 1000 : ℝ) ≤ ‖bridgeBandit.barPhi 1‖ := by
    have h1 : (bridgeBandit.barPhi 1) 1 = 1881 / 1000 := by
      simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, bridgeBandit, bridgePhi]
      norm_num
    have hc1 := PiLp.norm_apply_le (bridgeBandit.barPhi 1) 1
    simpa [h1] using hc1
  have hV0 : ∀ ω, alg3TildeV bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun ω ↦ by
    rw [alg3TildeV_def, Matrix.ridgeDesign_zero]; norm_num
  have hTh0 : ∀ ω, alg3TildeThetaBar bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0)
      witnessS O witnessEta 0 ω = 0 := fun ω ↦ by
    rw [alg3TildeThetaBar_def, Matrix.ridgeEstimator_zero]
  have hHV0 : ∀ ω, alg3HatV bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun ω ↦ by
    rw [alg3HatV_def, alg3Prefix_zero, Matrix.ridgeDesign_zero]; norm_num
  have hHTh0 : ∀ ω, alg3HatThetaBar bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0)
      witnessS O witnessEta 0 ω = 0 := fun ω ↦ by
    rw [alg3HatThetaBar_def, alg3Prefix_zero, Matrix.ridgeEstimator_zero]
  have hbar_best : ∀ ω,
      (alg3TildePair bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω).1 = 1 ∧
      (alg3HatPair bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω).1 = 1 :=
    fun ω ↦ by
      have hsub : ∀ V thetaBar r, V = (1 : Matrix (Fin 2) (Fin 2) ℝ) → thetaBar = 0 → 0 < r →
          (ucbBestPair V thetaBar r bridgeBandit.barPhi).1 = 1 := by
        rintro V thetaBar r rfl rfl hr
        rw [ucbBestPair_fst, ucbBestAction_fin_two, ite_eq_left_iff]
        intro hnot
        exfalso; apply hnot
        simp only [ucbIndex_def, inner_zero_right, zero_add, inv_one, Matrix.quadNorm_one]
        exact mul_lt_mul_of_pos_left (by linarith [hnorm_bar0, hnorm_bar1]) hr
      refine ⟨?_, ?_⟩
      · rw [alg3TildePair_def]
        exact hsub _ _ _ (hV0 ω) (hTh0 ω) (by
          rw [alg3TildeRadius_def]; exact zero_lt_one.trans_le (one_le_alg3Radius _ _ _ _))
      · rw [alg3HatPair_def]
        exact hsub _ _ _ (hHV0 ω) (hHTh0 ω) (by
          rw [alg3HatRadius_def]; exact zero_lt_one.trans_le (one_le_alg3Radius _ _ _ _))
  have hprob0 : ∀ ω, witnessS 0 ω = 0 →
      alg3RevealProb bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω = 0 :=
    fun ω hS0 ↦ by
      rw [alg3RevealProb_def, alg3PDStep_def]
      set r0 := alg3Radius 2 (1 / (1 : ℝ) ^ 2) (1 / 2) 1
      have hr0' : alg3TildeRadius bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0)
          witnessS O witnessEta 0 ω = r0 := by rw [alg3TildeRadius_def, hV0]
      have hphi0_norm : ‖bridgeBandit.phi 0 0‖ = 1 := by
        have hsq : ‖bridgeBandit.phi 0 0‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [bridgeBandit, bridgePhi, Fin.sum_univ_two]
        nlinarith [norm_nonneg (bridgeBandit.phi 0 0)]
      have hphi1_norm : ‖bridgeBandit.phi 0 1‖ = 0 := by
        rw [norm_eq_zero]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [bridgeBandit, bridgePhi]
      have hp_best : (alg3TildePrimePair bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0)
          witnessS O witnessEta 0 ω).1 = 0 := by
        rw [alg3TildePrimePair_def, hV0, hTh0, hr0', hS0, ucbBestPair_fst, ucbBestAction_fin_two]
        simp only [ucbIndex_def, inner_zero_right, zero_add, inv_one, Matrix.quadNorm_one,
          hphi0_norm, hphi1_norm, mul_one, mul_zero]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hr0_pos.le)
      have hb1 : (ucbBestPair (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 r0 bridgeBandit.barPhi).1 = 1 := by
        have h := (hbar_best ω).1
        rwa [alg3TildePair_def, hV0, hTh0, hr0'] at h
      have hp0 : (ucbBestPair (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 r0 (bridgeBandit.phi 0)).1 = 0 := by
        rwa [alg3TildePrimePair_def, hV0, hTh0, hr0', hS0] at hp_best
      have hv_tilde : inner ℝ (bridgeBandit.barPhi 1) (alg3TildePair bridgeBandit 5 1 (1 / 2)
          (fun _ ↦ 0) witnessS O witnessEta 0 ω).2 = r0 * ‖bridgeBandit.barPhi 1‖ := by
        rw [alg3TildePair_def, hV0, hTh0, hr0', ucbBestPair_snd, ← ucbBestPair_fst, hb1,
          inner_ucbBestTheta_eq Matrix.PosDef.one]
        simp
      have hu_tilde : inner ℝ (bridgeBandit.phi 0 0) (alg3TildePrimePair bridgeBandit 5 1 (1 / 2)
          (fun _ ↦ 0) witnessS O witnessEta 0 ω).2 = r0 := by
        rw [alg3TildePrimePair_def, hS0, hV0, hTh0, hr0', ucbBestPair_snd, ← ucbBestPair_fst, hp0,
          inner_ucbBestTheta_eq Matrix.PosDef.one]
        simp [hphi0_norm]
      classical
      rw [primalDualLearnStep_def]
      dsimp only
      rw [(hbar_best ω).1, (hbar_best ω).2, hp_best, hS0, hv_tilde, hu_tilde,
        LinearContextualBandit.learnDiff_self]
      have hcand : (primalDualLearnCandidate (fun _ ↦ (1 : Fin 2) = 1)
          (fun _ ↦ r0 - r0 * ‖bridgeBandit.barPhi 1‖) (fun _ ↦ 0) (fun _ ↦ 0) 0
          (alg3Prefix bridgeBandit 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta 0 ω).2.1.y).2 =
          0 := by
        rw [primalDualLearnCandidate_def]; simp
      rw [hcand]
      have hdlt_neg : r0 - r0 * ‖bridgeBandit.barPhi 1‖ < 0 := by
        nlinarith [hr0_pos, hnorm_bar1]
      split_ifs with h
      · exfalso
        rw [alg3Prefix_zero] at h
        dsimp only at h
        linarith [h.2, hdlt_neg]
      · rfl
  have haux3_int : ∫ ω, alg3AuxValue bridgeBandit 1 witnessS O ω ∂P = 1 / 100 := by
    have heq : alg3AuxValue bridgeBandit 1 witnessS O = fun ω ↦
        (bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar) * O 0 ω + bridgeBandit.vStar := by
      ext ω; rw [alg3AuxValue_def, Fin.sum_univ_one]; simp only [Fin.val_zero]; ring
    have hg_meas : Measurable[witnessCtx 2 0]
        (fun ω ↦ bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar) :=
      (Measurable.of_discrete (f := fun k ↦ bridgeBandit.uStar k - bridgeBandit.vStar)).comp
        (measurable_witnessS 0)
    have hO_int : Integrable (O 0) P := Integrable.of_bound
      ((hO_m 0).mono ((witnessFiltration 2).le 0) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rcases hO_bin 0 ω with h | h <;> simp [h])
    have hg_bd : ∀ ω, |bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar| ≤ 1 := fun ω ↦ by
      rw [abs_le]; exact ⟨by linarith [(hGap (witnessS 0 ω)).1], (hGap (witnessS 0 ω)).2⟩
    have hprod_int : Integrable
        (fun ω ↦ (bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar) * O 0 ω) P :=
      hO_int.bdd_mul (hg_meas.mono ((witness_ctx_le_act 2 0).trans (witness_act_le_top 2 0))
        le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using hg_bd ω)
    have hce_mul := condExp_mul_of_aestronglyMeasurable_left
      hg_meas.aestronglyMeasurable hprod_int hO_int
    have hprod_ae : P[(fun ω ↦ bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar) * O 0 |
        witnessCtx 2 0] =ᵐ[P] 0 := by
      filter_upwards [hce_mul, hO_cond 0] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
      dsimp only [Pi.zero_apply, sp]
      by_cases hS0 : witnessS 0 ω = 0
      · rw [hprob0 ω hS0, mul_zero]
      · have hS1 : witnessS 0 ω = 1 :=
          Fin.ext (by have := (witnessS 0 ω).isLt; have := Fin.val_ne_of_ne hS0; omega)
        rw [hS1, bridge_uStar, bridge_vStar]; norm_num
    have hzero : ∫ ω, (bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar) * O 0 ω ∂P = 0 := by
      have heq_mul : (fun ω ↦ (bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar) * O 0 ω) =
          (fun ω ↦ bridgeBandit.uStar (witnessS 0 ω) - bridgeBandit.vStar) * O 0 := rfl
      rw [heq_mul, ← integral_condExp ((witness_ctx_le_act 2 0).trans (witness_act_le_top 2 0)),
        integral_congr_ae hprod_ae]
      simp only [Pi.zero_apply, integral_zero]
    rw [heq, integral_add hprod_int (integrable_const _), hzero, zero_add, integral_const,
      smul_eq_mul, probReal_univ, one_mul, bridge_vStar]
  have hcl_int : ∫ ω, clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ witnessS t.1 ω) ∂P =
      199 / 10000 := by
    let g : Fin 2 → ℝ := fun k ↦ max (bridgeBandit.uStar k) bridgeBandit.vStar
    have heq : (fun ω ↦ clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ witnessS t.1 ω)) =
        fun ω ↦ g (witnessS 0 ω) := funext fun ω ↦ by
      rw [linearBandit_clairvoyant_one_eq_uStar bridgeBandit _ (by norm_num)]
      rfl
    rw [heq, integral_comp_witnessS_zero hp0 hp1 g, Fin.sum_univ_two]
    dsimp only [g, p]
    rw [bridge_uStar, bridge_uStar, bridge_vStar]
    simp [bridgeBandit]
    norm_num
  have hint1 : Integrable
      (fun ω ↦ clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ witnessS t.1 ω)) P := by
    have hm1 : Measurable (fun ω : WitnessOmega 2 ↦
        clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ witnessS t.1 ω)) := by
      have : (fun ω : WitnessOmega 2 ↦
          clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ witnessS t.1 ω)) =
          fun ω ↦ max (bridgeBandit.uStar (witnessS 0 ω)) bridgeBandit.vStar := funext fun ω ↦ by
        rw [linearBandit_clairvoyant_one_eq_uStar bridgeBandit _ (by norm_num), Fin.val_zero]
      rw [this]
      exact (Measurable.of_discrete (f := fun k ↦ max (bridgeBandit.uStar k)
        bridgeBandit.vStar)).comp ((measurable_witnessS 0).mono
          ((witness_ctx_le_act 2 0).trans (witness_act_le_top 2 0)) le_rfl)
    exact Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [linearBandit_clairvoyant_one_eq_uStar bridgeBandit _ (by norm_num),
        Fin.val_zero, Real.norm_eq_abs, abs_le]
      have hu := bridgeBandit.uStar_mem_Icc_of_unit_rewards hRew (witnessS 0 ω)
      have hv := bridgeBandit.vStar_mem_Icc_of_unit_rewards hRew
      have hmr := le_max_right (bridgeBandit.uStar (witnessS 0 ω)) bridgeBandit.vStar
      exact ⟨by linarith [hv.1, hmr], max_le hu.2 hv.2⟩)
  have halg2_ge : bridgeBandit.etaMinPos * (1 - 1 / (1 + 1 / (5 : ℝ)) ^ (5 : ℝ)) *
      (199 / 10000) ≤
      ∫ ω, alg2AuxValue bridgeBandit 1 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta ω ∂P := by
    let g : Fin 2 → ℝ := fun k ↦
      clairvoyantRewardObj bridgeBandit 1 (fun _ ↦ k)
        (primalDualWithLearn bridgeBandit 1 5 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun _ ↦ k)).o
    have heq : alg2AuxValue bridgeBandit 1 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta =
        fun ω ↦ g (witnessS 0 ω) := funext fun ω ↦ by
      have hs : (fun t : Fin 1 ↦ witnessS t.1 ω) = fun _ ↦ witnessS 0 ω :=
        funext fun t ↦ by rw [Fin.eq_zero t, Fin.val_zero]
      have ht1 : (fun t : Fin 1 ↦ (alg3TildePair bridgeBandit 5 1 (1 / 2)
          (fun _ ↦ 0) witnessS O witnessEta t.1 ω).1) = fun _ ↦ 1 :=
        funext fun t ↦ by rw [Fin.eq_zero t, Fin.val_zero]; exact (hbar_best ω).1
      have ht2 : (fun t : Fin 1 ↦ (alg3HatPair bridgeBandit 5 1 (1 / 2)
          (fun _ ↦ 0) witnessS O witnessEta t.1 ω).1) = fun _ ↦ 1 :=
        funext fun t ↦ by rw [Fin.eq_zero t, Fin.val_zero]; exact (hbar_best ω).2
      rw [alg2AuxValue_def, hs, ht1, ht2]
    have halg2_int : Integrable (alg2AuxValue bridgeBandit 1 5 1 (1 / 2) (fun _ ↦ 0)
        witnessS O witnessEta) P := by
      rw [heq]
      exact Integrable.of_bound ((Measurable.of_discrete (f := g)).comp
        ((measurable_witnessS 0).mono
          ((witness_ctx_le_act 2 0).trans (witness_act_le_top 2 0)) le_rfl)).aestronglyMeasurable
        (max |g 0| |g 1|) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          by_cases h0 : witnessS 0 ω = 0
          · rw [h0]; exact le_max_left _ _
          · have h1 : witnessS 0 ω = 1 :=
              Fin.ext (by have := (witnessS 0 ω).isLt; have := Fin.val_ne_of_ne h0; omega)
            rw [h1]; exact le_max_right _ _)
    have h_pw : ∀ ω, bridgeBandit.etaMinPos * (1 - 1 / (1 + 1 / (5 : ℝ)) ^ (5 : ℝ)) *
          clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ witnessS t.1 ω) ≤
        alg2AuxValue bridgeBandit 1 5 1 (1 / 2) (fun _ ↦ 0) witnessS O witnessEta ω := fun ω ↦ by
      rw [alg2AuxValue_def]
      exact primalDualWithLearn_competitive_clairvoyant_reward_of_unit_rewards bridgeBandit 1
        (by norm_num) _ _ _ (fun _ ↦ le_rfl) _ hRew
    have hmono := integral_mono (hint1.const_mul _) halg2_int h_pw
    rwa [integral_const_mul, hcl_int] at hmono
  have hdiff_int : ∫ ω, (clairvoyantRewardOptVal bridgeBandit 1 5 (fun t ↦ witnessS t.1 ω) -
      alg3AuxValue bridgeBandit 1 witnessS O ω) ∂P = 99 / 10000 := by
    have hint2 : Integrable (alg3AuxValue bridgeBandit 1 witnessS O) P := by
      have hm2 : Measurable (alg3AuxValue bridgeBandit 1 witnessS O) := by
        have : alg3AuxValue bridgeBandit 1 witnessS O = fun ω ↦
            bridgeBandit.uStar (witnessS 0 ω) * O 0 ω + bridgeBandit.vStar * (1 - O 0 ω) := by
          ext ω; rw [alg3AuxValue_def, Fin.sum_univ_one, Fin.val_zero]
        rw [this]
        exact ((Measurable.of_discrete (f := bridgeBandit.uStar)).comp
          ((measurable_witnessS 0).mono
            ((witness_ctx_le_act 2 0).trans (witness_act_le_top 2 0)) le_rfl)).mul
          ((hO_m 0).mono ((witnessFiltration 2).le 0) le_rfl) |>.add
            (measurable_const.mul (measurable_const.sub
              ((hO_m 0).mono ((witnessFiltration 2).le 0) le_rfl)))
      exact Integrable.of_bound hm2.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [alg3AuxValue_def, Fin.sum_univ_one, Fin.val_zero, Real.norm_eq_abs, abs_le]
        have hu := bridgeBandit.uStar_mem_Icc_of_unit_rewards hRew (witnessS 0 ω)
        have hv := bridgeBandit.vStar_mem_Icc_of_unit_rewards hRew
        rcases hO_bin 0 ω with h0 | h1
        · simp [h0]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
        · simp [h1]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2])
    rw [integral_sub hint1 hint2, hcl_int, haux3_int]; norm_num
  have hc_val : (1 + 1 / (5 : ℝ)) ^ (5 : ℝ) = 7776 / 3125 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  refine ⟨hRew, hGap, hPos, hPhi, hTh, WitnessOmega 2, inferInstance, witnessPre 2, witnessCtx 2,
    witnessFiltration 2, P, inferInstance, witnessS, O, witnessEta, witness_pre_le_ctx 2,
    witness_ctx_le_filtration 2, witness_filtration_le_pre_succ 2, measurable_witnessS,
    iIndepFun_witnessS hp0 hp1, measureReal_witnessS_eq hp0 hp1, measurable_witnessEta,
    isCondSubgaussianSeq_witnessEta hp0 hp1, hO_m, hO_bin, hO_cond, ?_, ?_⟩
  · rw [hPos, hc_val] at halg2_ge
    norm_num at halg2_ge
    rw [haux3_int]
    linarith
  · rw [hcl_int, hdiff_int, hPos, hc_val]
    norm_num

end Erratum2

end Papers.arxiv_2305_18511

end
