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

public import Papers.arxiv_2304_01384.ControlledCostHelpers
public import Papers.arxiv_2304_01384.LaplaceUpperBoundTheorem
public import Papers.arxiv_2304_01384.LevelSetCompactness

/-!
# Controlled Cost Convergence and Laplace Lower Bound (Sections 6.3–6.4, Lemma 6.6, Theorem 5.1)

This module completes the proof of the Laplace lower bound (Theorem 5.1) from
Section 6.3–6.4 of Budhiraja–Waterbury–Zoubouloglou, *Large deviations for empirical measures of
self-interacting Markov chains* (`arXiv:2304.01384`).

## Main results

- **Section 6.3 (`\label{lem:costest}`, Lemma 6.6)**:
  - `expected_controlCost_le_nonasymptotic`: non-asymptotic upper bound on the expected normalized
    relative-entropy cost of `constructedLaw p n` for all `n ≥ p.n₁`.
  - `limsup_expected_controlCost_le`: **Lemma 6.6** — asymptotic cost upper bound
    `limsup n⁻¹ * E[∑_{k < n} R(μ̄^n_{k+1} ‖ G(L̄^n_{k+1})(X̄^n_k, ·))] ≤ I(M3, η3) + 2ε`.
- **Section 6.4 (`\label{thm:lowbd}`, Theorem 5.1)**:
  - `limsup_scaledNegLogLaplace_le_of_l1Dist_lipschitz`: Laplace lower bound for every
    `l1Dist`-Lipschitz function `F : ProbabilityMeasure S → ℝ`.
  - `hasLaplaceLowerBound_simc`, `hasLaplaceLowerBound_simc_add_one`,
    `laplaceLowerBound_simc_apply`: **Theorem 5.1** — full Laplace lower bound for all bounded
    continuous functions `F ∈ C_b(P(S))` at speeds `n⁻¹` and `(n + 1)⁻¹`, upgraded via the
    Dupuis–Ellis Lipschitz sufficiency theorem.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private theorem integrableOn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : ι → α → ℝ} (t : Finset ι) (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun ω ↦ ∑ i ∈ t, f i ω) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a t)
    have h2 : IntegrableOn (fun ω ↦ ∑ i ∈ t, f i ω) s μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h12 : IntegrableOn (fun ω ↦ f a ω + ∑ i ∈ t, f i ω) s μ := h1.add h2
    simpa [Finset.sum_insert ha] using h12

/-! ### 1. Section 6.3: Block Cost Bound and Lemma 6.6 -/

section CostConvergence

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {G : ProbabilityMeasure S → Matrix S S ℝ} {hG : ∀ m, IsStochasticMatrix (G m)}
  {A : Matrix S S ℝ} {x₀ : S} {F : ProbabilityMeasure S → ℝ} {ε L_F : ℝ}
  {hLF : 0 < L_F} {hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂}
  (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Per-block `goodEvent` relative-entropy cost bound: for every `n ≥ p.n₁` and every block `j`,
the expected block cost over `goodEvent` is bounded by the block rate integral plus
`A₁ * ε₀ + B₁ * ε₁ + O(1 / n)`. -/
private theorem block_goodEvent_cost_le (hAff : IsKernelAffine G) {n : ℕ} (hn : p.n₁ ≤ n)
    (j : Fin (p.sub.lMax + 1)) :
    (n : ℝ)⁻¹ * ∫ ω in {ω | goodEvent p n ω},
        (∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal)
        ∂constructedLaw p n ≤
      Real.exp (-p.pc.T) *
        (∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j), Real.exp s * blockCostRate p j s) +
        (p.A₁ * p.ε₀ + p.B₁ * p.ε₁) +
        ((4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + 3 * p.pc.T * |Real.log p.δ₁|) /
          (n : ℝ) := by
  classical
  have hn1 : 1 ≤ n := p.hn₁_ge1.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hLh_nn : 0 ≤ p.L_h := by rw [p.hLh_eq]; positivity [delta1_pos p]
  have hT_nn : 0 ≤ p.pc.T := by linarith [p.pc.hT_ge1]
  let a : ℕ := mIdx p n j + p.kStar
  let b : ℕ := endIdx p n j - 1
  have hm_ge1 : 1 ≤ mIdx p n j := by have := r1_add_k1_add_two_le_mIdx p hn j; omega
  have ha_add_kStar_le_b : a + p.kStar ≤ b := by
    have h1 := mIdx_add_kStar_succ_le_pIdx p hn j
    have h2 := pIdx_add_kStar_succ_le_endIdx p hn j; omega
  have hb_sub_kStar_ge_a : a ≤ b - p.kStar := by omega
  have hb_le_n : b ≤ n := by have := endIdx_le_n p n j; omega
  have hm0_le : stepIndex (harmonicTime n - p.pc.T) ≤ mIdx p n j :=
    mIdx_zero_eq p n ▸ mIdx_mono p n (Fin.zero_le j)
  let tk : ℕ → ℝ := fun k ↦ harmonicTime k - (harmonicTime n - p.pc.T)
  have htk_mem : ∀ {k : ℕ}, mIdx p n j + 1 ≤ k → k ≤ endIdx p n j →
      tk k ∈ Set.Icc ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) := fun {k} hk1 hk2 ↦ by
    dsimp only [tk]
    constructor
    · have hlt : harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub <
          harmonicTime (mIdx p n j + 1) :=
        lt_harmonicTime_stepIndex_succ (harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub)
      linarith [harmonicTime_mono hk1]
    · have hle_end : harmonicTime (endIdx p n j) ≤
          harmonicTime n - p.pc.T + p.sub.blockEnd j := by
        rw [endIdx_eq_ite_cost, blockEnd_eq_ite_cost]; split_ifs with hj
        · exact harmonicTime_stepIndex_le (by
            have : 0 ≤ ((j.1 : ℝ) + 1) * p.sub.cSub := by positivity [p.sub.cSub_pos]
            linarith [p.hn₁_T n hn])
        · linarith
      linarith [harmonicTime_mono hk2]
  have htk_Icc_T : ∀ {k : ℕ}, mIdx p n j + 1 ≤ k → k ≤ endIdx p n j →
      tk k ∈ Set.Icc (0 : ℝ) p.pc.T := fun hk1 hk2 ↦ by
    have hm := htk_mem hk1 hk2
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le).trans hm.1,
      hm.2.trans (p.sub.blockEnd_le_T j)⟩
  have hM3_min : ∀ s : ℝ, p.pc.δ / 8 ≤ minProbMass (p.pc.M3 s) := fun s ↦ by
    rw [minProbMass_def, Finset.le_inf'_iff]; intro x _
    linarith [p.pc.hM3_low s x, p.pc.hδ_pos]
  let S_sup : (ℕ → S) → ℝ := fun ω ↦ supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T
  let winDist : ℕ → (ℕ → S) → ℝ := fun r ω ↦
    l1Dist (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) (fstProb (p.sub.blockBeta j))
  have hpt_good : ∀ ω, goodEvent p n ω →
      (∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal) ≤
        (4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| +
          (n : ℝ) * (p.L_h * S_sup ω + p.L_h * p.ε₀) +
          |Real.log p.δ₁| * ∑ r ∈ Finset.Ico (a + p.kStar) b, winDist r ω +
          ∑ r ∈ Finset.Ico (a + p.kStar) b, blockCostRate p j (tk r) := fun ω hgood ↦ by
    have hsplit1 : ∑ k ∈ Finset.Ico (mIdx p n j - 1) b, (stepKLCost p n k ω).toReal =
        (∑ k ∈ Finset.Ico (mIdx p n j - 1) a, (stepKLCost p n k ω).toReal) +
          (∑ k ∈ Finset.Ico a (b - p.kStar), (stepKLCost p n k ω).toReal) +
          ∑ k ∈ Finset.Ico (b - p.kStar) b, (stepKLCost p n k ω).toReal := by
      rw [Finset.sum_Ico_consecutive _ (by omega : mIdx p n j - 1 ≤ a) hb_sub_kStar_ge_a,
        Finset.sum_Ico_consecutive _ (by omega : mIdx p n j - 1 ≤ b - p.kStar) (by omega)]
    have hwarm_bd : ∑ k ∈ Finset.Ico (mIdx p n j - 1) a, (stepKLCost p n k ω).toReal ≤
        ((p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| := by
      calc _ ≤ ∑ _k ∈ Finset.Ico (mIdx p n j - 1) a, |Real.log (p.δ₁ / 2)| :=
            Finset.sum_le_sum fun k hk ↦ by
              have hmem := Finset.mem_Ico.mp hk
              have hkn : k < n := by omega
              have hbd := stepKLCost_pointwise_bounds p hn ω hkn
              rcases eq_or_lt_of_le hmem.1 with heq | hlt
              · have hnot2 : ¬ (firstGoodIdx p ω ≤ k ∧ k < firstGoodIdx p ω + p.k₁) := by
                  rintro ⟨_, hlt⟩
                  have h1 := r1_add_k1_add_two_le_mIdx p hn j
                  have h2 := firstGoodIdx_lt_r1 p hgood.1
                  have h3 : firstGoodIdx p ω + p.k₁ ≤ k := by
                    rw [← heq]; exact Nat.le_sub_one_of_lt
                      (lt_of_lt_of_le (Nat.add_lt_add_right h2 p.k₁)
                        (Nat.le_trans (Nat.le_add_right _ 2) h1))
                  exact not_lt.mpr h3 hlt
                have hnot3 : ¬ (∃ i : Fin (p.sub.lMax + 1), mIdx p n i ≤ k ∧
                    k < mIdx p n i + p.kStar) := by
                  rintro ⟨i, hi1, hi2⟩
                  by_cases hij : i.1 < j.1
                  · have h1 := endIdx_pred_le_mIdx_pred p (n := n) hij
                    have h2 := mIdx_add_kStar_succ_le_pIdx p hn i
                    have h3 := pIdx_add_kStar_succ_le_endIdx p hn i
                    have h4 : mIdx p n i + p.kStar ≤ k := by
                      rw [← heq]
                      exact Nat.le_sub_one_of_lt
                        (lt_of_lt_of_le (Nat.lt_succ_self _)
                          (h2.trans ((Nat.le_add_right _ p.kStar).trans
                            ((Nat.le_succ _).trans (h3.trans h1)))))
                    exact not_lt.mpr h4 hi2
                  · have hle := mIdx_mono p n (show j ≤ i from not_lt.mp hij)
                    exact not_lt.mpr (hle.trans hi1)
                      (heq ▸ Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_ge1) Nat.zero_lt_one)
                exact (hbd.2.2.2.2.2 hnot2 hnot3).trans (abs_log_delta1_le_half p)
              · exact hbd.2.2.2.2.1 ⟨j, by omega, by omega⟩
        _ = ((p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have hcard : a - (mIdx p n j - 1) = p.kStar + 1 := by omega
            rw [hcard]; push_cast; ring
    have htail_bd : ∑ k ∈ Finset.Ico (b - p.kStar) b, (stepKLCost p n k ω).toReal ≤
        (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| := by
      calc _ ≤ ∑ _k ∈ Finset.Ico (b - p.kStar) b, |Real.log p.δ₁| :=
            Finset.sum_le_sum fun k hk ↦ by
              have hmem := Finset.mem_Ico.mp hk
              rw [stepKLCost_eq_blockStepKL p hn j (by omega) hmem.2 hgood]
              have hmin := minProbMass_empiricalMeasure_ge_delta_div_eight p hn j (k := k)
                (by omega) ⟨hgood.1, hgood.2.1, fun i _ ↦ hgood.2.2 i,
                  fun ⟨r, hr1, hr2, hd⟩ ↦ hgood.2.2 j ⟨r, hr1, by omega, hd⟩⟩
              exact blockStepKL_le_abs_log p hmin
        _ = (p.kStar : ℝ) * |Real.log p.δ₁| := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have hcard : b - (b - p.kStar) = p.kStar := by omega
            rw [hcard]
        _ ≤ (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| :=
            mul_le_mul_of_nonneg_left (abs_log_delta1_le_half p) (Nat.cast_nonneg _)
    have hmain_step : ∀ k ∈ Finset.Ico a (b - p.kStar),
        (stepKLCost p n k ω).toReal ≤
          ((p.kStar : ℝ) + 1)⁻¹ *
            (∑ i ∈ Finset.range (p.kStar + 1), blockStepKL p j (ω k) (p.pc.M3 (tk (k + i)))) +
            (p.L_h * S_sup ω + p.L_h * p.ε₀) := fun k hk ↦ by
      have hmem := Finset.mem_Ico.mp hk
      rw [stepKLCost_eq_blockStepKL p hn j hmem.1 (by omega) hgood]
      have hmin_k := minProbMass_empiricalMeasure_ge_delta_div_eight p hn j hmem.1
        ⟨hgood.1, hgood.2.1, fun i _ ↦ hgood.2.2 i,
          fun ⟨r, hr1, hr2, hd⟩ ↦ hgood.2.2 j ⟨r, hr1, by omega, hd⟩⟩
      have hemp_eq : empiricalMeasure ω k = controlledMacroPath p n ω (tk k) := by
        change empiricalMeasure ω k =
          probHarmonicInterp (empiricalMeasure ω) (harmonicTime n - p.pc.T + tk k)
        dsimp only [tk]
        rw [add_sub_cancel, probHarmonicInterp_harmonicTime]
      have htk_T := htk_Icc_T (k := k) (by have := p.hkStar_ge1; omega) (by omega)
      have h1 : blockStepKL p j (ω k) (empiricalMeasure ω k) ≤
          blockStepKL p j (ω k) (p.pc.M3 (tk k)) + p.L_h * S_sup ω := by
        have hlip := blockStepKL_lip p hAff j (ω k) hmin_k (hM3_min (tk k))
        have hdist : l1Dist (empiricalMeasure ω k) (p.pc.M3 (tk k)) ≤ S_sup ω := by
          rw [hemp_eq]; exact l1Dist_le_supL1DistOn htk_T
        have hmul := mul_le_mul_of_nonneg_left hdist hLh_nn
        linarith [(abs_le.mp hlip).2]
      have h2 : ∀ i ∈ Finset.range (p.kStar + 1),
          blockStepKL p j (ω k) (p.pc.M3 (tk k)) ≤
            blockStepKL p j (ω k) (p.pc.M3 (tk (k + i))) + p.L_h * p.ε₀ := fun i hi ↦ by
        have hi_le : i ≤ p.kStar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have htki_T := htk_Icc_T (k := k + i) (by have := p.hkStar_ge1; omega) (by omega)
        have hlip := blockStepKL_lip p hAff j (ω k) (hM3_min (tk k)) (hM3_min (tk (k + i)))
        have hdiff_t : |tk k - tk (k + i)| ≤ p.ε₀ / 2 := by
          have hsub_eq : tk (k + i) - tk k = harmonicTime (k + i) - harmonicTime k := by
            dsimp only [tk]; ring
          rw [abs_sub_comm, abs_of_nonneg (hsub_eq ▸ sub_nonneg.mpr
            (harmonicTime_mono (Nat.le_add_right k i))), hsub_eq,
            harmonicTime_sub_harmonicTime (Nat.le_add_right k i)]
          have hm0_pos : (0 : ℝ) < (stepIndex (harmonicTime n - p.pc.T) : ℝ) := by
            have := p.hn₁_m0 n hn
            exact_mod_cast (by omega : 0 < stepIndex (harmonicTime n - p.pc.T))
          calc ∑ r ∈ Finset.Ico k (k + i), ((r : ℝ) + 2)⁻¹
              ≤ ∑ _r ∈ Finset.Ico k (k + i), (stepIndex (harmonicTime n - p.pc.T) : ℝ)⁻¹ :=
                Finset.sum_le_sum fun r hr ↦ inv_anti₀ hm0_pos (by
                  have hr_ge : stepIndex (harmonicTime n - p.pc.T) ≤ r :=
                    hm0_le.trans (by have := (Finset.mem_Ico.mp hr).1; omega)
                  have hcast : (stepIndex (harmonicTime n - p.pc.T) : ℝ) ≤ (r : ℝ) := by
                    exact_mod_cast hr_ge
                  linarith)
            _ = (i : ℝ) / (stepIndex (harmonicTime n - p.pc.T) : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
                  div_eq_mul_inv]
            _ ≤ (p.kStar : ℝ) / (stepIndex (harmonicTime n - p.pc.T) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hi_le) hm0_pos.le
            _ ≤ p.ε₀ / 2 := by
                rw [div_le_div_iff₀ hm0_pos two_pos]
                have hkmax : (p.kStar : ℝ) ≤ max (p.kStar : ℝ) (max p.sub.cSub 1) := le_max_left _ _
                linarith [p.hn₁_kStar_m0 n hn]
        have hM3_dist : l1Dist (p.pc.M3 (tk k)) (p.pc.M3 (tk (k + i))) ≤ p.ε₀ := by
          have := p.pc.hM3_lip (tk k) htk_T.1 (tk (k + i)) htki_T.1
          linarith
        have hmul := mul_le_mul_of_nonneg_left hM3_dist hLh_nn
        linarith [(abs_le.mp hlip).2]
      have havg : blockStepKL p j (ω k) (p.pc.M3 (tk k)) ≤
          ((p.kStar : ℝ) + 1)⁻¹ *
            (∑ i ∈ Finset.range (p.kStar + 1), blockStepKL p j (ω k) (p.pc.M3 (tk (k + i)))) +
            p.L_h * p.ε₀ := by
        have hsum := Finset.sum_le_sum h2
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
        have hpos : (0 : ℝ) < (p.kStar : ℝ) + 1 := by positivity
        have hcast : ((p.kStar + 1 : ℕ) : ℝ) = (p.kStar : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_add, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul] at hmul
        exact hmul
      linarith
    have hdouble :
        ∑ k ∈ Finset.Ico a (b - p.kStar), ((p.kStar : ℝ) + 1)⁻¹ *
          (∑ i ∈ Finset.range (p.kStar + 1), blockStepKL p j (ω k) (p.pc.M3 (tk (k + i)))) ≤
        2 * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
          ∑ r ∈ Finset.Ico (a + p.kStar) b,
            ∑ x : S, probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x *
              blockStepKL p j x (p.pc.M3 (tk r)) := by
      have hreidx :
          (∑ k ∈ Finset.Ico a (b - p.kStar),
            ∑ i ∈ Finset.range (p.kStar + 1),
              ((p.kStar : ℝ) + 1)⁻¹ * blockStepKL p j (ω k) (p.pc.M3 (tk (k + i)))) ≤
          ∑ r ∈ Finset.Ico a b,
            ((p.kStar : ℝ) + 1)⁻¹ *
              ∑ l ∈ Finset.range (p.kStar + 1),
                blockStepKL p j (ω (r - p.kStar + l)) (p.pc.M3 (tk r)) := by
        let dom := (Finset.Ico a (b - p.kStar)).sigma (fun _ ↦ Finset.range (p.kStar + 1))
        let cod := (Finset.Ico a b).sigma (fun _ ↦ Finset.range (p.kStar + 1))
        let φ : ((_ : ℕ) × ℕ) → ((_ : ℕ) × ℕ) := fun x ↦ ⟨x.1 + x.2, p.kStar - x.2⟩
        let g : ((_ : ℕ) × ℕ) → ℝ := fun y ↦
          ((p.kStar : ℝ) + 1)⁻¹ * blockStepKL p j (ω (y.1 - p.kStar + y.2)) (p.pc.M3 (tk y.1))
        have hsub : dom.image φ ⊆ cod := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [dom, cod, φ, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx ⊢
          omega
        have hinj : Set.InjOn φ dom := by
          intro x hx y hy heq
          simp only [dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico,
            Finset.mem_range] at hx hy
          have h1 : x.1 + x.2 = y.1 + y.2 := congrArg Sigma.fst heq
          have h2 : p.kStar - x.2 = p.kStar - y.2 := by simpa [φ] using congrArg Sigma.snd heq
          have hx2 : x.2 = y.2 := by omega
          have hx1 : x.1 = y.1 := by omega
          exact Sigma.ext hx1 (heq_of_eq hx2)
        have hval : ∀ x ∈ dom, ((p.kStar : ℝ) + 1)⁻¹ *
            blockStepKL p j (ω x.1) (p.pc.M3 (tk (x.1 + x.2))) = g (φ x) := fun x hx ↦ by
          simp only [dom, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
          have hk_eq : x.1 + x.2 - p.kStar + (p.kStar - x.2) = x.1 := by omega
          dsimp only [g, φ]; rw [hk_eq]
        rw [Finset.sum_sigma', Finset.sum_congr rfl hval, ← Finset.sum_image (f := g) hinj]
        calc ∑ y ∈ dom.image φ, g y
            ≤ ∑ y ∈ cod, g y :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                mul_nonneg (by positivity) ENNReal.toReal_nonneg
          _ = ∑ r ∈ Finset.Ico a b, ((p.kStar : ℝ) + 1)⁻¹ *
                ∑ l ∈ Finset.range (p.kStar + 1),
                  blockStepKL p j (ω (r - p.kStar + l)) (p.pc.M3 (tk r)) := by
              symm
              calc ∑ r ∈ Finset.Ico a b, ((p.kStar : ℝ) + 1)⁻¹ *
                    ∑ l ∈ Finset.range (p.kStar + 1),
                      blockStepKL p j (ω (r - p.kStar + l)) (p.pc.M3 (tk r))
                  = ∑ r ∈ Finset.Ico a b, ∑ l ∈ Finset.range (p.kStar + 1),
                      ((p.kStar : ℝ) + 1)⁻¹ *
                        blockStepKL p j (ω (r - p.kStar + l)) (p.pc.M3 (tk r)) :=
                    Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
                _ = ∑ y ∈ cod, g y := Finset.sum_sigma' _ _ _
      have hrew : ∀ r : ℕ,
          ((p.kStar : ℝ) + 1)⁻¹ *
              ∑ l ∈ Finset.range (p.kStar + 1),
                blockStepKL p j (ω (r - p.kStar + l)) (p.pc.M3 (tk r)) =
            ∑ x : S, probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x *
              blockStepKL p j x (p.pc.M3 (tk r)) := fun r ↦ by
        simp_rw [probMass_empiricalMeasure, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
        rw [show ((p.kStar + 1 : ℕ) : ℝ) = (p.kStar : ℝ) + 1 by push_cast; ring]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_eq_single (ω (r - p.kStar + l))]
        · simp
        · intro x _ hne
          rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsplit_r : ∀ f : ℕ → ℝ,
          ∑ r ∈ Finset.Ico a b, f r =
            (∑ r ∈ Finset.Ico a (a + p.kStar), f r) + ∑ r ∈ Finset.Ico (a + p.kStar) b, f r :=
        fun f ↦ (Finset.sum_Ico_consecutive f (Nat.le_add_right a p.kStar) ha_add_kStar_le_b).symm
      have hbd_front : ∑ r ∈ Finset.Ico a (a + p.kStar),
          ∑ x : S, probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x *
            blockStepKL p j x (p.pc.M3 (tk r)) ≤ 2 * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| := by
        calc _ ≤ ∑ _r ∈ Finset.Ico a (a + p.kStar), |Real.log p.δ₁| :=
              Finset.sum_le_sum fun r _ ↦
                (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
                  (blockStepKL_le_abs_log p (hM3_min (tk r))) (probMass_nonneg _ x)).trans_eq
                  (by rw [← Finset.sum_mul, sum_probMass, one_mul])
          _ = (p.kStar : ℝ) * |Real.log p.δ₁| := by
              rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
          _ ≤ 2 * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| := by
              have h1 := abs_log_delta1_le_half p
              have hk0 : (0 : ℝ) ≤ (p.kStar : ℝ) := Nat.cast_nonneg _
              nlinarith [abs_nonneg (Real.log (p.δ₁ / 2))]
      calc _ = ∑ k ∈ Finset.Ico a (b - p.kStar),
              ∑ i ∈ Finset.range (p.kStar + 1),
                ((p.kStar : ℝ) + 1)⁻¹ * blockStepKL p j (ω k) (p.pc.M3 (tk (k + i))) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
        _ ≤ _ := hreidx
        _ = (∑ r ∈ Finset.Ico a (a + p.kStar), _) + ∑ r ∈ Finset.Ico (a + p.kStar) b, _ := by
            simp_rw [hrew]; exact hsplit_r _
        _ ≤ _ := add_le_add hbd_front le_rfl
    have hwin_cmp : ∀ r ∈ Finset.Ico (a + p.kStar) b,
        ∑ x : S, probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x *
            blockStepKL p j x (p.pc.M3 (tk r)) ≤
          blockCostRate p j (tk r) + |Real.log p.δ₁| * winDist r ω := fun r _ ↦ by
      change _ ≤ (∑ x : S, probMass (fstProb (p.sub.blockBeta j)) x *
        blockStepKL p j x (p.pc.M3 (tk r))) + |Real.log p.δ₁| * winDist r ω
      dsimp only [winDist]
      have hdiff : (∑ x : S, probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x *
            blockStepKL p j x (p.pc.M3 (tk r))) -
          (∑ x : S, probMass (fstProb (p.sub.blockBeta j)) x *
            blockStepKL p j x (p.pc.M3 (tk r))) ≤
          |Real.log p.δ₁| * l1Dist (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar)
            (fstProb (p.sub.blockBeta j)) := by
        rw [← Finset.sum_sub_distrib, l1Dist_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← sub_mul]
        calc (probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x -
                probMass (fstProb (p.sub.blockBeta j)) x) * blockStepKL p j x (p.pc.M3 (tk r))
            ≤ |probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x -
                probMass (fstProb (p.sub.blockBeta j)) x| * blockStepKL p j x (p.pc.M3 (tk r)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) ENNReal.toReal_nonneg
          _ ≤ |probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x -
                probMass (fstProb (p.sub.blockBeta j)) x| * |Real.log p.δ₁| :=
              mul_le_mul_of_nonneg_left (blockStepKL_le_abs_log p (hM3_min (tk r))) (abs_nonneg _)
          _ = |Real.log p.δ₁| * |probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x
                - probMass (fstProb (p.sub.blockBeta j)) x| := mul_comm _ _
      linarith
    have hmain_sum : ∑ k ∈ Finset.Ico a (b - p.kStar), (stepKLCost p n k ω).toReal ≤
        2 * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
          (n : ℝ) * (p.L_h * S_sup ω + p.L_h * p.ε₀) +
          |Real.log p.δ₁| * ∑ r ∈ Finset.Ico (a + p.kStar) b, winDist r ω +
          ∑ r ∈ Finset.Ico (a + p.kStar) b, blockCostRate p j (tk r) := by
      have hcard_le : ((b - p.kStar - a : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : b - p.kStar - a ≤ n)
      have hconst_nn : 0 ≤ p.L_h * S_sup ω + p.L_h * p.ε₀ :=
        add_nonneg (mul_nonneg hLh_nn (supL1DistOn_nonneg hT_nn)) (mul_nonneg hLh_nn p.hε₀_pos.le)
      calc _ ≤ ∑ k ∈ Finset.Ico a (b - p.kStar),
              (((p.kStar : ℝ) + 1)⁻¹ *
                (∑ i ∈ Finset.range (p.kStar + 1), blockStepKL p j (ω k) (p.pc.M3 (tk (k + i)))) +
                (p.L_h * S_sup ω + p.L_h * p.ε₀)) := Finset.sum_le_sum hmain_step
        _ = (∑ k ∈ Finset.Ico a (b - p.kStar), ((p.kStar : ℝ) + 1)⁻¹ *
              (∑ i ∈ Finset.range (p.kStar + 1), blockStepKL p j (ω k) (p.pc.M3 (tk (k + i))))) +
            ((b - p.kStar - a : ℕ) : ℝ) * (p.L_h * S_sup ω + p.L_h * p.ε₀) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (2 * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
              ∑ r ∈ Finset.Ico (a + p.kStar) b,
                ∑ x : S, probMass (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar) x *
                  blockStepKL p j x (p.pc.M3 (tk r))) +
            (n : ℝ) * (p.L_h * S_sup ω + p.L_h * p.ε₀) :=
            add_le_add hdouble (mul_le_mul_of_nonneg_right hcard_le hconst_nn)
        _ ≤ (2 * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
              ∑ r ∈ Finset.Ico (a + p.kStar) b,
                (blockCostRate p j (tk r) + |Real.log p.δ₁| * winDist r ω)) +
            (n : ℝ) * (p.L_h * S_sup ω + p.L_h * p.ε₀) :=
            add_le_add (add_le_add le_rfl (Finset.sum_le_sum hwin_cmp)) le_rfl
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith [hsplit1, hwarm_bd, htail_bd, hmain_sum]
  -- Deterministic Riemann sum bound
  have hriem : (n : ℝ)⁻¹ * ∑ r ∈ Finset.Ico (a + p.kStar) b, blockCostRate p j (tk r) ≤
      p.L_h * p.ε₀ + Real.exp (-p.pc.T) *
        (∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j), Real.exp s * blockCostRate p j s) +
        3 * p.pc.T * |Real.log p.δ₁| / (n : ℝ) := by
    let u₁ : ℝ := harmonicTime (a + p.kStar)
    let u₂ : ℝ := harmonicTime b
    have hu₁₂ : u₁ ≤ u₂ := harmonicTime_mono ha_add_kStar_le_b
    have hu₁_ge : harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub ≤ u₁ := by
      have h1 := (htk_mem (k := a + p.kStar) (by have := p.hkStar_ge1; omega) (by omega)).1
      dsimp only [tk, u₁] at h1 ⊢; linarith
    have hu₂_le : u₂ ≤ harmonicTime n - p.pc.T + p.sub.blockEnd j := by
      have h2 := (htk_mem (k := b) (by have := p.hkStar_ge1; omega) (by omega)).2
      dsimp only [tk, u₂] at h2 ⊢; linarith
    have hsum_eq : ∑ r ∈ Finset.Ico (a + p.kStar) b, blockCostRate p j (tk r) =
        ∫ u in u₁..u₂, stepWeight u * blockCostRate p j (tk (stepIndex u)) := by
      simpa [smul_eq_mul, u₁, u₂] using
        (integral_stepWeight_smul_comp_stepIndex_harmonicTime ha_add_kStar_le_b
          (fun r ↦ blockCostRate p j (tk r))).symm
    have hint_lhs : IntervalIntegrable
        (fun u ↦ stepWeight u * blockCostRate p j (tk (stepIndex u))) volume u₁ u₂ := by
      simpa [stepWeight_def] using intervalIntegrable_comp_stepIndex
        (fun r ↦ ((r : ℝ) + 2) * blockCostRate p j (tk r)) u₁ u₂
    have hcont_g : ContinuousOn (fun u ↦ blockCostRate p j (u - (harmonicTime n - p.pc.T)))
        (Set.Icc (harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub)
          (harmonicTime n - p.pc.T + p.sub.blockEnd j)) :=
      (continuousOn_blockCostRate p hAff j).comp (continuous_id.sub continuous_const).continuousOn
        fun u hu ↦ by
          have : 0 ≤ (j.1 : ℝ) * p.sub.cSub := mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le
          exact Set.mem_Ici.mpr (by linarith [hu.1])
    have hint_sw_g : ∀ c d : ℝ,
        harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub ≤ c → c ≤ d →
        d ≤ harmonicTime n - p.pc.T + p.sub.blockEnd j →
        IntervalIntegrable
          (fun u ↦ stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)))
          volume c d := fun c d hc hcd hd ↦ by
      have h1 : IntegrableOn stepWeight (Set.Icc c d) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mp (intervalIntegrable_stepWeight c d)
      have h2 : ContinuousOn (fun u ↦ blockCostRate p j (u - (harmonicTime n - p.pc.T)))
          (Set.Icc c d) := hcont_g.mono fun u hu ↦ ⟨hc.trans hu.1, hu.2.trans hd⟩
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (h1.mul_continuousOn h2 isCompact_Icc)
    have hstep_a : ∫ u in u₁..u₂, stepWeight u * blockCostRate p j (tk (stepIndex u)) ≤
        (∫ u in u₁..u₂, stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T))) +
          (n : ℝ) * (p.L_h * p.ε₀) := by
      have hint_rhs : IntervalIntegrable
          (fun u ↦ stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)) +
            stepWeight u * (p.L_h * p.ε₀)) volume u₁ u₂ :=
        (hint_sw_g u₁ u₂ hu₁_ge hu₁₂ hu₂_le).add
          ((intervalIntegrable_stepWeight u₁ u₂).mul_const _)
      have hmono : ∫ u in u₁..u₂, stepWeight u * blockCostRate p j (tk (stepIndex u)) ≤
          ∫ u in u₁..u₂, (stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)) +
            stepWeight u * (p.L_h * p.ε₀)) := by
        refine intervalIntegral.integral_mono_on hu₁₂ hint_lhs hint_rhs fun u hu ↦ ?_
        have hu_nn : 0 ≤ u := by
          have : 0 ≤ (j.1 : ℝ) * p.sub.cSub := mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le
          linarith [hu.1, hu₁_ge, p.hn₁_T n hn]
        have hstep_ge : a + p.kStar ≤ stepIndex u := by
          have := stepIndex_mono hu.1; rwa [stepIndex_harmonicTime] at this
        have hs1 : 0 ≤ tk (stepIndex u) := by
          have := htk_Icc_T (k := stepIndex u) (by have := p.hkStar_ge1; omega)
            (by have := stepIndex_mono hu.2; rw [stepIndex_harmonicTime] at this; omega)
          exact this.1
        have hs2 : 0 ≤ u - (harmonicTime n - p.pc.T) := by
          have : 0 ≤ (j.1 : ℝ) * p.sub.cSub := mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le
          linarith [hu.1, hu₁_ge]
        have hdiff_u : |tk (stepIndex u) - (u - (harmonicTime n - p.pc.T))| ≤ p.ε₀ / 2 := by
          have heq : tk (stepIndex u) - (u - (harmonicTime n - p.pc.T)) =
              -(u - leftGridTime u) := by
            change harmonicTime (stepIndex u) - (harmonicTime n - p.pc.T) -
              (u - (harmonicTime n - p.pc.T)) = -(u - harmonicTime (stepIndex u))
            ring
          rw [heq, abs_neg, abs_of_nonneg (sub_leftGridTime_nonneg hu_nn)]
          have hlt := sub_leftGridTime_lt u
          have hm0_le_u : stepIndex (harmonicTime n - p.pc.T) ≤ stepIndex u :=
            hm0_le.trans (by omega)
          have hinv : ((stepIndex u : ℝ) + 2)⁻¹ ≤
              ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by
              have : (stepIndex (harmonicTime n - p.pc.T) : ℝ) ≤ (stepIndex u : ℝ) := by
                exact_mod_cast hm0_le_u
              linarith)
          have h4 := p.hn₁_inv n hn
          have hdiv : ((stepIndex (harmonicTime n - p.pc.T) : ℝ) + 1)⁻¹ ≤ p.ε₀ / 2 := by
            rw [div_le_iff₀ (by positivity)] at h4
            rw [le_div_iff₀ two_pos, inv_mul_eq_div, div_le_iff₀ (by positivity)]
            linarith
          exact hlt.le.trans (hinv.trans hdiv)
        have hlip := blockCostRate_lip p hAff j hs1 hs2
        have hg_le : blockCostRate p j (tk (stepIndex u)) ≤
            blockCostRate p j (u - (harmonicTime n - p.pc.T)) + p.L_h * p.ε₀ := by
          have := (abs_le.mp hlip).2
          have := mul_le_mul_of_nonneg_left hdiff_u (by positivity : (0 : ℝ) ≤ 2 * p.L_h)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hg_le (stepWeight_pos u).le
        linarith
      rw [intervalIntegral.integral_add (hint_sw_g u₁ u₂ hu₁_ge hu₁₂ hu₂_le)
        ((intervalIntegrable_stepWeight u₁ u₂).mul_const _), intervalIntegral.integral_mul_const,
        integral_stepWeight_harmonicTime ha_add_kStar_le_b] at hmono
      have hcard_le : (b : ℝ) - ((a + p.kStar : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb_le_n
        linarith [Nat.cast_nonneg (α := ℝ) (a + p.kStar)]
      have := mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hLh_nn p.hε₀_pos.le)
      linarith
    have hstep_b :
        (∫ u in u₁..u₂, stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T))) ≤
        ∫ u in (harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub)..
            (harmonicTime n - p.pc.T + p.sub.blockEnd j),
          stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)) := by
      let L := harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub
      let R := harmonicTime n - p.pc.T + p.sub.blockEnd j
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sw_g L u₁ le_rfl hu₁_ge (hu₁₂.trans hu₂_le))
        (hint_sw_g u₁ u₂ hu₁_ge hu₁₂ hu₂_le)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sw_g L u₂ le_rfl (hu₁_ge.trans hu₁₂) hu₂_le)
        (hint_sw_g u₂ R (hu₁_ge.trans hu₁₂) hu₂_le le_rfl)
      have hnn1 :
          0 ≤ ∫ u in L..u₁, stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)) :=
        intervalIntegral.integral_nonneg hu₁_ge fun u _ ↦
          mul_nonneg (stepWeight_pos u).le (blockCostRate_nonneg p j _)
      have hnn2 :
          0 ≤ ∫ u in u₂..R, stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)) :=
        intervalIntegral.integral_nonneg hu₂_le fun u _ ↦
          mul_nonneg (stepWeight_pos u).le (blockCostRate_nonneg p j _)
      linarith
    have hshift : (∫ u in (harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub)..
          (harmonicTime n - p.pc.T + p.sub.blockEnd j),
          stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T))) =
        ∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j),
          stepWeight (harmonicTime n - (p.pc.T - s)) * blockCostRate p j s := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun u ↦ stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)))
        (harmonicTime n - p.pc.T) (a := (j.1 : ℝ) * p.sub.cSub) (b := p.sub.blockEnd j)
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [add_sub_cancel_left, show harmonicTime n - p.pc.T + s =
        harmonicTime n - (p.pc.T - s) by ring]
    have hle_j : (j.1 : ℝ) * p.sub.cSub ≤ p.sub.blockEnd j := by
      rw [blockEnd_eq_ite_cost]; split_ifs with hj
      · linarith [p.sub.cSub_pos]
      · have hj_eq : j.1 = p.sub.lMax := by omega
        rw [hj_eq]; linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
    have hint_s : IntervalIntegrable
        (fun s ↦ (n : ℝ)⁻¹ * (stepWeight (harmonicTime n - (p.pc.T - s)) * blockCostRate p j s))
        volume ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) := by
      have h1 := (hint_sw_g _ _ le_rfl (by linarith) le_rfl).comp_add_left (harmonicTime n - p.pc.T)
      rw [add_sub_cancel_left, add_sub_cancel_left] at h1
      have h2 : (fun s ↦ stepWeight (harmonicTime n - (p.pc.T - s)) * blockCostRate p j s) =
          fun s ↦ stepWeight (harmonicTime n - p.pc.T + s) *
            blockCostRate p j (harmonicTime n - p.pc.T + s - (harmonicTime n - p.pc.T)) := by
        ext s; rw [add_sub_cancel_left, show harmonicTime n - p.pc.T + s =
          harmonicTime n - (p.pc.T - s) by ring]
      have h1' : IntervalIntegrable
          (fun s ↦ stepWeight (harmonicTime n - (p.pc.T - s)) * blockCostRate p j s)
          volume ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) := h2 ▸ h1
      exact h1'.const_mul _
    have hint_exp : IntervalIntegrable
        (fun s ↦ Real.exp (-p.pc.T) * (Real.exp s * blockCostRate p j s) +
          3 / (n : ℝ) * |Real.log p.δ₁|)
        volume ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) := by
      have hcont : ContinuousOn (fun s ↦ Real.exp s * blockCostRate p j s)
          (Set.Icc ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j)) :=
        Real.continuous_exp.continuousOn.mul ((continuousOn_blockCostRate p hAff j).mono
          fun s hs ↦ (mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le).trans hs.1)
      exact ((hcont.intervalIntegrable_of_Icc hle_j).const_mul _).add intervalIntegrable_const
    have hstep_c : (n : ℝ)⁻¹ * (∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j),
          stepWeight (harmonicTime n - (p.pc.T - s)) * blockCostRate p j s) ≤
        Real.exp (-p.pc.T) *
          (∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j), Real.exp s * blockCostRate p j s) +
          3 * p.pc.T * |Real.log p.δ₁| / (n : ℝ) := by
      have hmono := intervalIntegral.integral_mono_on hle_j hint_s hint_exp fun s hs ↦ by
        have hs0 : 0 ≤ p.pc.T - s := by linarith [hs.2, p.sub.blockEnd_le_T j]
        have hsn : p.pc.T - s ≤ harmonicTime n := by
          have : 0 ≤ (j.1 : ℝ) * p.sub.cSub := mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le
          linarith [hs.1, p.hn₁_T n hn]
        have hsw := abs_stepWeight_div_sub_exp_neg_le hn1 hs0 hsn
        have hsw_le : stepWeight (harmonicTime n - (p.pc.T - s)) / (n : ℝ) ≤
            Real.exp (-(p.pc.T - s)) + 3 / (n : ℝ) := by linarith [(abs_le.mp hsw).2]
        have hexp_eq : Real.exp (-(p.pc.T - s)) = Real.exp (-p.pc.T) * Real.exp s := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_right hsw_le (blockCostRate_nonneg p j s)
        have hbd := mul_le_mul_of_nonneg_left (blockCostRate_le_abs_log p j s)
          (by positivity : (0 : ℝ) ≤ 3 / (n : ℝ))
        have heq1 : (n : ℝ)⁻¹ * (stepWeight (harmonicTime n - (p.pc.T - s)) * blockCostRate p j s) =
            stepWeight (harmonicTime n - (p.pc.T - s)) / (n : ℝ) * blockCostRate p j s := by
          rw [div_eq_mul_inv]; ring
        rw [heq1]; rw [hexp_eq] at hmul; linarith
      have hint_e1 : IntervalIntegrable
          (fun s ↦ Real.exp (-p.pc.T) * (Real.exp s * blockCostRate p j s)) volume
          ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) := by
        have hcont_e : ContinuousOn (fun s ↦ Real.exp s * blockCostRate p j s)
            (Set.Icc ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j)) :=
          Real.continuous_exp.continuousOn.mul ((continuousOn_blockCostRate p hAff j).mono
            fun s hs ↦ (mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le).trans hs.1)
        exact (hcont_e.intervalIntegrable_of_Icc hle_j).const_mul _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hint_e1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : p.sub.blockEnd j - (j.1 : ℝ) * p.sub.cSub ≤ p.pc.T := by
        have : 0 ≤ (j.1 : ℝ) * p.sub.cSub := mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le
        linarith [p.sub.blockEnd_le_T j]
      have herr : (p.sub.blockEnd j - (j.1 : ℝ) * p.sub.cSub) * (3 / (n : ℝ) * |Real.log p.δ₁|) ≤
          3 * p.pc.T * |Real.log p.δ₁| / (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hlen
          (by positivity : (0 : ℝ) ≤ 3 / (n : ℝ) * |Real.log p.δ₁|)
        linarith [show p.pc.T * (3 / (n : ℝ) * |Real.log p.δ₁|) =
          3 * p.pc.T * |Real.log p.δ₁| / (n : ℝ) by ring]
      linarith
    calc (n : ℝ)⁻¹ * ∑ r ∈ Finset.Ico (a + p.kStar) b, blockCostRate p j (tk r)
        = (n : ℝ)⁻¹ * ∫ u in u₁..u₂, stepWeight u * blockCostRate p j (tk (stepIndex u)) := by
          rw [hsum_eq]
      _ ≤ (n : ℝ)⁻¹ * ((∫ u in u₁..u₂, stepWeight u *
              blockCostRate p j (u - (harmonicTime n - p.pc.T))) + (n : ℝ) * (p.L_h * p.ε₀)) :=
          mul_le_mul_of_nonneg_left hstep_a (inv_nonneg.mpr hn_pos.le)
      _ = p.L_h * p.ε₀ + (n : ℝ)⁻¹ *
            ∫ u in u₁..u₂, stepWeight u * blockCostRate p j (u - (harmonicTime n - p.pc.T)) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, add_comm]
      _ ≤ p.L_h * p.ε₀ + (n : ℝ)⁻¹ *
            ∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j),
              stepWeight (harmonicTime n - (p.pc.T - s)) * blockCostRate p j s := by
          rw [← hshift]; exact add_le_add_right (mul_le_mul_of_nonneg_left hstep_b
            (inv_nonneg.mpr hn_pos.le)) _
      _ ≤ _ := by linarith [hstep_c]
  -- Integrate the pointwise bound over goodEvent
  let G_set : Set (ℕ → S) := {ω | goodEvent p n ω}
  have hG_meas : MeasurableSet G_set := measurableSet_goodEvent p hn
  have hmeas_sum : Measurable (fun ω : ℕ → S ↦
      ∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal) :=
    Finset.measurable_sum _ fun k _ ↦ ENNReal.measurable_toReal.comp (measurable_stepKLCost p n k)
  have hint_lhs : IntegrableOn (fun ω : ℕ → S ↦
      ∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal)
      G_set (constructedLaw p n) := by
    let B_unif := (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
      ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
      (n : ℝ) * |Real.log p.δ₁|
    exact (Integrable.of_bound hmeas_sum.aestronglyMeasurable B_unif
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb_le_n))
          (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans
            (sum_stepKLCost_le_uniform p hn ω))).integrableOn
  have hint_S : IntegrableOn S_sup G_set (constructedLaw p n) :=
    (Integrable.of_bound
      (measurable_supL1DistOn_controlledMacroPath p le_rfl).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (supL1DistOn_nonneg hT_nn)]
        exact supL1DistOn_le_two hT_nn)).integrableOn
  have hint_win : ∀ r : ℕ, IntegrableOn (winDist r) G_set (constructedLaw p n) := fun r ↦ by
    have hm : Measurable (winDist r) := by
      dsimp only [winDist]; simp_rw [l1Dist_eq_sum]
      exact Finset.measurable_sum _ fun x _ ↦ continuous_abs.measurable.comp
        (((measurable_iff_forall_probMass.mp (measurable_empiricalMeasure p.kStar fun i _ ↦
          measurable_pi_apply (r - p.kStar + i))) x).sub measurable_const)
    exact (Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (l1Dist_nonneg _ _)]
      exact l1Dist_le_two _ _)).integrableOn
  let cDet : ℝ := (4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + (n : ℝ) * (p.L_h * p.ε₀) +
    ∑ r ∈ Finset.Ico (a + p.kStar) b, blockCostRate p j (tk r)
  have hint_rhs : IntegrableOn (fun ω : ℕ → S ↦
      cDet + ((n : ℝ) * p.L_h) * S_sup ω +
        |Real.log p.δ₁| * ∑ r ∈ Finset.Ico (a + p.kStar) b, winDist r ω)
      G_set (constructedLaw p n) :=
    ((integrable_const cDet).integrableOn.add (hint_S.const_mul _)).add
      ((integrableOn_finset_sum _ fun r _ ↦ hint_win r).const_mul _)
  have hint_mono : ∫ ω in G_set,
      (∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal)
      ∂constructedLaw p n ≤
      ∫ ω in G_set, (cDet + ((n : ℝ) * p.L_h) * S_sup ω +
        |Real.log p.δ₁| * ∑ r ∈ Finset.Ico (a + p.kStar) b, winDist r ω) ∂constructedLaw p n := by
    refine setIntegral_mono_on hint_lhs hint_rhs hG_meas fun ω hω ↦ ?_
    have h := hpt_good ω hω; dsimp only [cDet]; linarith
  have hS_int_le : ∫ ω in G_set, S_sup ω ∂constructedLaw p n ≤
      p.d₃_adj * p.ε₀ + 2 * p.d₄ * p.ε₁ := by
    have hfull_int : Integrable S_sup (constructedLaw p n) :=
      Integrable.of_bound (measurable_supL1DistOn_controlledMacroPath p le_rfl).aestronglyMeasurable
        2 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (supL1DistOn_nonneg hT_nn)]
          exact supL1DistOn_le_two hT_nn)
    exact (setIntegral_le_integral hfull_int (Eventually.of_forall fun ω ↦
      supL1DistOn_nonneg hT_nn)).trans (expected_sup_l1Dist_Icc_T_le p hn)
  have hwin_sum_le : ∫ ω in G_set, (∑ r ∈ Finset.Ico (a + p.kStar) b, winDist r ω)
      ∂constructedLaw p n ≤ (n : ℝ) * p.ε₀ := by
    rw [integral_finset_sum_prob _ fun r _ ↦ hint_win r]
    calc ∑ r ∈ Finset.Ico (a + p.kStar) b, ∫ ω in G_set, winDist r ω ∂constructedLaw p n
        ≤ ∑ _r ∈ Finset.Ico (a + p.kStar) b, p.ε₀ := Finset.sum_le_sum fun r hr ↦ by
            have hmem := Finset.mem_Ico.mp hr
            exact expected_window_l1Dist_goodEvent_le p hn j (by omega) (by omega)
      _ = ((b - (a + p.kStar) : ℕ) : ℝ) * p.ε₀ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (n : ℝ) * p.ε₀ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : b - (a + p.kStar) ≤ n)) p.hε₀_pos.le
  have hcDet_nn : 0 ≤ cDet := by
    dsimp only [cDet]
    exact add_nonneg (add_nonneg (by positivity) (by positivity [p.hε₀_pos]))
      (Finset.sum_nonneg fun r _ ↦ blockCostRate_nonneg p j (tk r))
  have hrhs_eval : ∫ ω in G_set, (cDet + ((n : ℝ) * p.L_h) * S_sup ω +
        |Real.log p.δ₁| * ∑ r ∈ Finset.Ico (a + p.kStar) b, winDist r ω) ∂constructedLaw p n ≤
      cDet + ((n : ℝ) * p.L_h) * (p.d₃_adj * p.ε₀ + 2 * p.d₄ * p.ε₁) +
        |Real.log p.δ₁| * ((n : ℝ) * p.ε₀) := by
    have h12 : IntegrableOn (fun ω ↦ cDet + ((n : ℝ) * p.L_h) * S_sup ω) G_set
        (constructedLaw p n) := (integrable_const cDet).integrableOn.add (hint_S.const_mul _)
    have h3 : IntegrableOn (fun ω ↦ |Real.log p.δ₁| *
        ∑ r ∈ Finset.Ico (a + p.kStar) b, winDist r ω) G_set (constructedLaw p n) :=
      (integrableOn_finset_sum _ fun r _ ↦ hint_win r).const_mul _
    rw [integral_add h12 h3,
      integral_add (integrable_const cDet).integrableOn (hint_S.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul]
    have hprob_le : (constructedLaw p n).real G_set ≤ 1 := measureReal_le_one
    exact add_le_add
      (add_le_add (mul_le_of_le_one_left hcDet_nn hprob_le)
        (mul_le_mul_of_nonneg_left hS_int_le (mul_nonneg hn_pos.le hLh_nn)))
      (mul_le_mul_of_nonneg_left hwin_sum_le (abs_nonneg _))
  have hcomb := mul_le_mul_of_nonneg_left (hint_mono.trans hrhs_eval) (inv_nonneg.mpr hn_pos.le)
  have hdiv_eq : (n : ℝ)⁻¹ * (cDet + ((n : ℝ) * p.L_h) * (p.d₃_adj * p.ε₀ + 2 * p.d₄ * p.ε₁) +
        |Real.log p.δ₁| * ((n : ℝ) * p.ε₀)) =
      (4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| / (n : ℝ) +
        (n : ℝ)⁻¹ * ∑ r ∈ Finset.Ico (a + p.kStar) b, blockCostRate p j (tk r) +
        (|Real.log p.δ₁| + (1 + p.d₃_adj) * p.L_h) * p.ε₀ + (2 * p.d₄ * p.L_h) * p.ε₁ := by
    dsimp only [cDet]; field_simp [hn_pos.ne']; ring
  rw [hdiv_eq] at hcomb
  have hA1 : (|Real.log p.δ₁| + (1 + p.d₃_adj) * p.L_h) * p.ε₀ + p.L_h * p.ε₀ ≤ p.A₁ * p.ε₀ := by
    rw [p.hA₁_eq]; nlinarith [hLh_nn, p.hε₀_pos]
  rw [p.hB₁_eq]
  have hdiv_add : (4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| / (n : ℝ) +
      3 * p.pc.T * |Real.log p.δ₁| / (n : ℝ) =
      ((4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + 3 * p.pc.T * |Real.log p.δ₁|) /
        (n : ℝ) := (add_div _ _ _).symm
  linarith [hcomb, hriem, hA1, hdiv_add]

/-- Non-asymptotic upper bound on the expected normalized relative-entropy cost for all `n ≥ p.n₁`.
-/
theorem expected_controlCost_le_nonasymptotic (hAff : IsKernelAffine G) {n : ℕ} (hn : p.n₁ ≤ n) :
    (∫⁻ ω, ∑ k ∈ Finset.range n, stepKLCost p n k ω ∂constructedLaw p n) ≠ ∞ ∧
      (n : ℝ)⁻¹ * (∫⁻ ω, ∑ k ∈ Finset.range n, stepKLCost p n k ω ∂constructedLaw p n).toReal ≤
        Real.exp (-p.pc.T) * (∫ s in Set.Icc (0 : ℝ) p.pc.T, Real.exp s *
          (klDiv (p.pc.η3 s : Measure (S × S))
            (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) :
              Measure (S × S))).toReal) +
          (p.C₁ * p.ε₁ + ((p.sub.lMax : ℝ) + 1) * (p.A₁ * p.ε₀ + p.B₁ * p.ε₁)) +
          ((stepIndex (harmonicTime n - p.pc.T) : ℝ) / (n : ℝ)) * |Real.log p.δ₁| +
          ((2 * (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
            ((p.sub.lMax + 1 : ℕ) : ℝ) *
              ((5 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| +
                3 * p.pc.T * |Real.log p.δ₁|)) / (n : ℝ)) := by
  have hn1 : 1 ≤ n := p.hn₁_ge1.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let B_unif : ℝ := (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
    ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
    (n : ℝ) * |Real.log p.δ₁|
  let S_kl : (ℕ → S) → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, (stepKLCost p n k ω).toReal
  have hS_eq : ∀ ω : ℕ → S, ∑ k ∈ Finset.range n, stepKLCost p n k ω = ENNReal.ofReal (S_kl ω) := by
    intro ω
    have hfin : ∀ k ∈ Finset.range n, stepKLCost p n k ω ≠ ∞ := fun k hk ↦
      (stepKLCost_pointwise_bounds p hn ω (Finset.mem_range.mp hk)).1
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr hfin), ENNReal.toReal_sum hfin]
  have hS_meas : Measurable S_kl :=
    Finset.measurable_sum _ fun k _ ↦ ENNReal.measurable_toReal.comp (measurable_stepKLCost p n k)
  have hS_int : Integrable S_kl (constructedLaw p n) :=
    Integrable.of_bound hS_meas.aestronglyMeasurable B_unif (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      exact sum_stepKLCost_le_uniform p hn ω)
  have hlint_eq : ∫⁻ ω, ∑ k ∈ Finset.range n, stepKLCost p n k ω ∂constructedLaw p n =
      ENNReal.ofReal (∫ ω, S_kl ω ∂constructedLaw p n) := by
    simp_rw [hS_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hS_int
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).symm
  refine ⟨by rw [hlint_eq]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hlint_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
  let G_set : Set (ℕ → S) := {ω | goodEvent p n ω}
  have hG_meas : MeasurableSet G_set := measurableSet_goodEvent p hn
  rw [← integral_add_compl hG_meas hS_int, mul_add]
  have hbad : (n : ℝ)⁻¹ * ∫ ω in G_setᶜ, S_kl ω ∂constructedLaw p n ≤
      ((p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
        ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)|) / (n : ℝ) +
        p.C₁ * p.ε₁ := by
    have hpt : ∀ ω ∈ G_setᶜ, S_kl ω ≤ B_unif := fun ω _ ↦ sum_stepKLCost_le_uniform p hn ω
    have hmono : ∫ ω in G_setᶜ, S_kl ω ∂constructedLaw p n ≤
        (constructedLaw p n).real G_setᶜ * B_unif := by
      have h1 := setIntegral_mono_on hS_int.integrableOn (integrable_const B_unif).integrableOn
        hG_meas.compl hpt
      rwa [setIntegral_const, smul_eq_mul] at h1
    have hprob_le1 : (constructedLaw p n).real G_setᶜ ≤ 1 := measureReal_le_one
    have hprob_le3 : (constructedLaw p n).real G_setᶜ ≤ 3 * p.ε₁ := prob_not_goodEvent_le p hn
    have hM_nn : 0 ≤ (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
        ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| := by positivity
    have hB_est : (constructedLaw p n).real G_setᶜ * B_unif ≤
        ((p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
          ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)|) +
          (3 * p.ε₁) * ((n : ℝ) * |Real.log p.δ₁|) := by
      dsimp only [B_unif]; rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left hM_nn hprob_le1)
        (mul_le_mul_of_nonneg_right hprob_le3 (by positivity))
    have hC1_ge : 3 * |Real.log p.δ₁| ≤ p.C₁ := by
      rw [p.hC₁_eq]
      have hsq : (3 : ℝ) ≤ ((p.sub.lMax : ℝ) + 3) ^ 2 := by
        have hl : (0 : ℝ) ≤ (p.sub.lMax : ℝ) := Nat.cast_nonneg _
        nlinarith
      nlinarith [abs_nonneg (Real.log p.δ₁)]
    have hmul := mul_le_mul_of_nonneg_left (hmono.trans hB_est) (inv_nonneg.mpr hn_pos.le)
    have hrew : (n : ℝ)⁻¹ * (((p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
          ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)|) +
          (3 * p.ε₁) * ((n : ℝ) * |Real.log p.δ₁|)) =
        ((p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
          ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)|) / (n : ℝ) +
          3 * |Real.log p.δ₁| * p.ε₁ := by field_simp [hn_pos.ne']
    rw [hrew] at hmul
    nlinarith [hC1_ge, p.hε₁_pos]
  have hgood_part : ∀ ω : ℕ → S, S_kl ω =
      (∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), (stepKLCost p n k ω).toReal) +
        ∑ j : Fin (p.sub.lMax + 1),
          ∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal :=
    fun ω ↦ sum_range_partition_blocks p hn (fun k ↦ (stepKLCost p n k ω).toReal) (by
      have h := (stepKLCost_pointwise_bounds p hn ω (by omega : n - 1 < n)).2.1 rfl
      simp [h])
  have hint_p2 : IntegrableOn (fun ω : ℕ → S ↦
      ∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), (stepKLCost p n k ω).toReal)
      G_set (constructedLaw p n) := by
    have hm : Measurable (fun ω : ℕ → S ↦
        ∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), (stepKLCost p n k ω).toReal) :=
      Finset.measurable_sum _ fun k _ ↦ ENNReal.measurable_toReal.comp (measurable_stepKLCost p n k)
    exact (Integrable.of_bound hm.aestronglyMeasurable B_unif (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      have hm0_le : mIdx p n ⟨0, Nat.succ_pos _⟩ - 1 ≤ n := by
        have := mIdx_lt_endIdx p hn ⟨0, Nat.succ_pos _⟩
        have := endIdx_le_n p n ⟨0, Nat.succ_pos _⟩; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm0_le)
        (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (sum_stepKLCost_le_uniform p hn ω))).integrableOn
  have hint_blk : ∀ j : Fin (p.sub.lMax + 1), IntegrableOn (fun ω : ℕ → S ↦
      ∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal)
      G_set (constructedLaw p n) := fun j ↦ by
    have hm : Measurable (fun ω : ℕ → S ↦
        ∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal) :=
      Finset.measurable_sum _ fun k _ ↦ ENNReal.measurable_toReal.comp (measurable_stepKLCost p n k)
    exact (Integrable.of_bound hm.aestronglyMeasurable B_unif (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      have hend : endIdx p n j - 1 ≤ n := by have := endIdx_le_n p n j; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hend))
        (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (sum_stepKLCost_le_uniform p hn ω))).integrableOn
  have hp2_bd : (n : ℝ)⁻¹ * ∫ ω in G_set,
      (∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), (stepKLCost p n k ω).toReal)
      ∂constructedLaw p n ≤
      (p.k₁ : ℝ) * |Real.log (warmupFloor p)| / (n : ℝ) +
        ((stepIndex (harmonicTime n - p.pc.T) : ℝ) / (n : ℝ)) * |Real.log p.δ₁| := by
    let m0 := mIdx p n ⟨0, Nat.succ_pos _⟩
    have hm0_eq : m0 = stepIndex (harmonicTime n - p.pc.T) := mIdx_zero_eq p n
    have hpt2 : ∀ ω ∈ G_set,
        ∑ k ∈ Finset.range (m0 - 1), (stepKLCost p n k ω).toReal ≤
          (p.k₁ : ℝ) * |Real.log (warmupFloor p)| + (m0 : ℝ) * |Real.log p.δ₁| := fun ω _ ↦ by
      classical
      let W2 : Finset ℕ := Finset.Ico (firstGoodIdx p ω) (firstGoodIdx p ω + p.k₁)
      have hm0_le : m0 - 1 ≤ n := by
        have := mIdx_lt_endIdx p hn ⟨0, Nat.succ_pos _⟩
        have := endIdx_le_n p n ⟨0, Nat.succ_pos _⟩; omega
      have hterm : ∀ k ∈ Finset.range (m0 - 1), (stepKLCost p n k ω).toReal ≤
          (if k ∈ W2 then |Real.log (warmupFloor p)| else 0) + |Real.log p.δ₁| := fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        have hbd := stepKLCost_pointwise_bounds p hn ω (lt_of_lt_of_le hk_lt hm0_le)
        by_cases h2 : firstGoodIdx p ω ≤ k ∧ k < firstGoodIdx p ω + p.k₁
        · have hk2 : k ∈ W2 := Finset.mem_Ico.mpr h2
          simp only [hk2, ↓reduceIte]; linarith [hbd.2.2.2.1 h2, abs_nonneg (Real.log p.δ₁)]
        · have hnot3 : ¬ (∃ j : Fin (p.sub.lMax + 1), mIdx p n j ≤ k ∧
              k < mIdx p n j + p.kStar) := by
            rintro ⟨j, hj1, _⟩
            have hj0 : m0 ≤ mIdx p n j :=
              mIdx_mono p n
                (show (⟨0, Nat.succ_pos _⟩ : Fin (p.sub.lMax + 1)) ≤ j from Fin.zero_le j)
            exact absurd (hj0.trans hj1) (not_le.mpr (lt_of_lt_of_le hk_lt (Nat.sub_le m0 1)))
          have hnn : 0 ≤ if k ∈ W2 then |Real.log (warmupFloor p)| else 0 := by
            split_ifs <;> positivity
          linarith [hbd.2.2.2.2.2 h2 hnot3]
      have hcardW2 : (Finset.filter (· ∈ W2) (Finset.range (m0 - 1))).card ≤ p.k₁ :=
        (Finset.card_le_card fun k hk ↦ (Finset.mem_filter.mp hk).2).trans (by simp [W2])
      calc _ ≤ ∑ k ∈ Finset.range (m0 - 1),
              ((if k ∈ W2 then |Real.log (warmupFloor p)| else 0) + |Real.log p.δ₁|) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.filter (· ∈ W2) (Finset.range (m0 - 1))).card : ℝ) *
              |Real.log (warmupFloor p)| + ((m0 - 1 : ℕ) : ℝ) * |Real.log p.δ₁| := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ (p.k₁ : ℝ) * |Real.log (warmupFloor p)| + (m0 : ℝ) * |Real.log p.δ₁| :=
            add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcardW2) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m0 1) (abs_nonneg _))
    have hmono := setIntegral_mono_on hint_p2 (integrable_const _).integrableOn hG_meas hpt2
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hle1 : (constructedLaw p n).real G_set *
        ((p.k₁ : ℝ) * |Real.log (warmupFloor p)| + (m0 : ℝ) * |Real.log p.δ₁|) ≤
        (p.k₁ : ℝ) * |Real.log (warmupFloor p)| + (m0 : ℝ) * |Real.log p.δ₁| :=
      mul_le_of_le_one_left (by positivity) measureReal_le_one
    have hmul := mul_le_mul_of_nonneg_left (hmono.trans hle1) (inv_nonneg.mpr hn_pos.le)
    rw [hm0_eq] at hmul
    have hrew : (n : ℝ)⁻¹ * ((p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
          (stepIndex (harmonicTime n - p.pc.T) : ℝ) * |Real.log p.δ₁|) =
        (p.k₁ : ℝ) * |Real.log (warmupFloor p)| / (n : ℝ) +
          ((stepIndex (harmonicTime n - p.pc.T) : ℝ) / (n : ℝ)) * |Real.log p.δ₁| := by
      field_simp [hn_pos.ne']
    rwa [hrew] at hmul
  have hgood_split : (n : ℝ)⁻¹ * ∫ ω in G_set, S_kl ω ∂constructedLaw p n =
      (n : ℝ)⁻¹ * (∫ ω in G_set,
        (∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), (stepKLCost p n k ω).toReal)
        ∂constructedLaw p n) +
      ∑ j : Fin (p.sub.lMax + 1), (n : ℝ)⁻¹ * (∫ ω in G_set,
        (∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal)
        ∂constructedLaw p n) := by
    have heq : (fun ω ↦ S_kl ω) = fun ω ↦
        (∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), (stepKLCost p n k ω).toReal) +
          ∑ j : Fin (p.sub.lMax + 1),
            ∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal :=
      funext hgood_part
    rw [heq, integral_add hint_p2 (integrableOn_finset_sum _ fun j _ ↦ hint_blk j),
      integral_finset_sum_prob _ fun j _ ↦ hint_blk j, mul_add, Finset.mul_sum]
  have hblk_sum : ∑ j : Fin (p.sub.lMax + 1), (n : ℝ)⁻¹ * (∫ ω in G_set,
        (∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), (stepKLCost p n k ω).toReal)
        ∂constructedLaw p n) ≤
      Real.exp (-p.pc.T) * (∫ s in Set.Icc (0 : ℝ) p.pc.T, Real.exp s *
          (klDiv (p.pc.η3 s : Measure (S × S))
            (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) :
              Measure (S × S))).toReal) +
        ((p.sub.lMax : ℝ) + 1) * (p.A₁ * p.ε₀ + p.B₁ * p.ε₁) +
        ((p.sub.lMax + 1 : ℕ) : ℝ) *
          ((4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + 3 * p.pc.T * |Real.log p.δ₁|) /
            (n : ℝ) := by
    calc _ ≤ ∑ j : Fin (p.sub.lMax + 1), (Real.exp (-p.pc.T) *
              (∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j),
                Real.exp s * blockCostRate p j s) +
              (p.A₁ * p.ε₀ + p.B₁ * p.ε₁) +
              ((4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| +
                3 * p.pc.T * |Real.log p.δ₁|) / (n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ block_goodEvent_cost_le p hAff hn j
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, sum_block_integrals_eq_Icc_T p hAff]
          push_cast; ring
  rw [hgood_split]
  have halg : ((p.k₁ : ℝ) * |Real.log (warmupFloor p)| / (n : ℝ) +
        ((p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
          ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)|) / (n : ℝ) +
        ((p.sub.lMax + 1 : ℕ) : ℝ) *
          ((4 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + 3 * p.pc.T * |Real.log p.δ₁|) /
            (n : ℝ)) =
      (2 * (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
        ((p.sub.lMax + 1 : ℕ) : ℝ) *
          ((5 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + 3 * p.pc.T * |Real.log p.δ₁|)) /
        (n : ℝ) := by field_simp [hn_pos.ne']; ring
  linarith [hp2_bd, hblk_sum, hbad, halg]

/-- **Lemma 6.6 (`\label{lem:costest}`, `main.tex:2250-2589`)**: asymptotic upper bound on the
normalized controlled relative-entropy cost along `constructedLaw p n`. -/
theorem limsup_expected_controlCost_le (hAff : IsKernelAffine G) :
    limsup (fun n : ℕ ↦ ((((n : ℝ)⁻¹ : ℝ) : EReal) *
        ((∫⁻ ω, ∑ k ∈ Finset.range n, stepKLCost p n k ω ∂constructedLaw p n : ℝ≥0∞) : EReal)))
      atTop ≤
      ((Real.exp (-p.pc.T) * (∫ s in Set.Icc (0 : ℝ) p.pc.T, Real.exp s *
          (klDiv (p.pc.η3 s : Measure (S × S))
            (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) :
              Measure (S × S))).toReal) + 2 * ε : ℝ) : EReal) := by
  let I_rate : ℝ := Real.exp (-p.pc.T) * (∫ s in Set.Icc (0 : ℝ) p.pc.T, Real.exp s *
    (klDiv (p.pc.η3 s : Measure (S × S))
      (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) : Measure (S × S))).toReal)
  let M_num : ℝ := 2 * (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
    ((p.sub.lMax + 1 : ℕ) : ℝ) *
      ((5 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + 3 * p.pc.T * |Real.log p.δ₁|)
  let rhs : ℕ → ℝ := fun n ↦ I_rate + ε +
    ((stepIndex (harmonicTime n - p.pc.T) : ℝ) / (n : ℝ)) * |Real.log p.δ₁| + M_num / (n : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((((n : ℝ)⁻¹ : ℝ) : EReal) *
        ((∫⁻ ω, ∑ k ∈ Finset.range n, stepKLCost p n k ω ∂constructedLaw p n : ℝ≥0∞) : EReal)) ≤
      (rhs n : EReal) := by
    filter_upwards [eventually_ge_atTop p.n₁] with n hn
    obtain ⟨hfin, hbd⟩ := expected_controlCost_le_nonasymptotic p hAff hn
    rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    dsimp only [rhs, I_rate, M_num]; linarith [p.hcost_eps]
  have htend_rhs : Tendsto (fun n : ℕ ↦ (rhs n : EReal)) atTop
      (𝓝 ((I_rate + ε + Real.exp (-p.pc.T) * |Real.log p.δ₁| : ℝ) : EReal)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((stepIndex (harmonicTime n - p.pc.T) : ℝ) / (n : ℝ)) *
        |Real.log p.δ₁|) atTop (𝓝 (Real.exp (-p.pc.T) * |Real.log p.δ₁|)) :=
      (tendsto_stepIndex_div_exp_neg p.pc.T).mul_const _
    have h2 : Tendsto (fun n : ℕ ↦ M_num / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def] using
        (tendsto_const_nhds (x := M_num)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hr : Tendsto rhs atTop (𝓝 (I_rate + ε + Real.exp (-p.pc.T) * |Real.log p.δ₁|)) := by
      simpa [rhs, add_zero] using ((tendsto_const_nhds (x := I_rate + ε)).add h1).add h2
    exact EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp hr
  have htail : Real.exp (-p.pc.T) * |Real.log p.δ₁| ≤ ε := by
    have hexp : Real.exp (-p.pc.T) ≤ Real.exp (-p.pc.T + 1) := Real.exp_le_exp.mpr (by linarith)
    have h1 := p.pc.hT_bnd1
    rw [← p.hδ₁_eq] at h1
    exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans h1
  calc limsup (fun n : ℕ ↦ ((((n : ℝ)⁻¹ : ℝ) : EReal) *
          ((∫⁻ ω, ∑ k ∈ Finset.range n, stepKLCost p n k ω ∂constructedLaw p n : ℝ≥0∞) : EReal)))
        atTop
      ≤ limsup (fun n : ℕ ↦ (rhs n : EReal)) atTop := limsup_le_limsup hev
    _ = ((I_rate + ε + Real.exp (-p.pc.T) * |Real.log p.δ₁| : ℝ) : EReal) := htend_rhs.limsup_eq
    _ ≤ ((I_rate + 2 * ε : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)

end CostConvergence

/-! ### 2. Section 6.4: Proof of Theorem 5.1 (Laplace Lower Bound) -/

section LaplaceLowerBound

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- **Section 6.4 (`main.tex:2590-2630`)**: Laplace lower bound for any `l1Dist`-Lipschitz function
$F : \mathcal{P}(S) \to \mathbb{R}$ under `IsRegularSelfInteractingModel`. -/
theorem limsup_scaledNegLogLaplace_le_of_l1Dist_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X)
    {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂ : ProbabilityMeasure S, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) :
    limsup (fun n : ℕ ↦ scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
      (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F) atTop ≤
      laplaceDual (simcRate G hreg.1 A) F := by
  have hG := hreg.1
  have hX := hreg.2.1
  have hAff := hreg.2.2.1
  have hComm := hreg.2.2.2.1
  have hFix := hreg.2.2.2.2.1
  have hFcont : Continuous F := continuous_of_l1Dist_lipschitz hFLip
  have hFm : Measurable F := hFcont.measurable
  have hdual_ne_top : laplaceDual (simcRate G hG A) F ≠ ⊤ :=
    laplaceDual_simcRate_ne_top hG hComm hFix F
  have hdual_ne_bot : laplaceDual (simcRate G hG A) F ≠ ⊥ :=
    laplaceDual_simcRate_ne_bot hG A hLF hFLip
  set d : ℝ := (laplaceDual (simcRate G hG A) F).toReal
  have hd_eq : (d : EReal) = laplaceDual (simcRate G hG A) F :=
    EReal.coe_toReal hdual_ne_top hdual_ne_bot
  rw [← hd_eq]
  have hstep_eps : ∀ ε > (0 : ℝ),
      limsup (fun n : ℕ ↦ scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
        (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F) atTop ≤
      ((d + (9 + 2 * (Fintype.card S : ℝ)) * ε : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨p⟩ := exists_controlledConstructionParams hreg hLF hFLip hε
    have hT_nn : 0 ≤ p.pc.T := by linarith [p.pc.hT_ge1]
    let I_rate : ℝ := Real.exp (-p.pc.T) * (∫ s in Set.Icc (0 : ℝ) p.pc.T, Real.exp s *
      (klDiv (p.pc.η3 s : Measure (S × S))
        (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) : Measure (S × S))).toReal)
    let M_num : ℝ := 2 * (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
      ((p.sub.lMax + 1 : ℕ) : ℝ) *
        ((5 * (p.kStar : ℝ) + 1) * |Real.log (p.δ₁ / 2)| + 3 * p.pc.T * |Real.log p.δ₁|)
    let rhs : ℕ → ℝ := fun n ↦ (F (p.pc.M3 p.pc.T) + ε) + (I_rate + ε +
      ((stepIndex (harmonicTime n - p.pc.T) : ℝ) / (n : ℝ)) * |Real.log p.δ₁| + M_num / (n : ℝ))
    have hev : ∀ᶠ n : ℕ in atTop,
        scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
          (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F ≤ (rhs n : EReal) := by
      filter_upwards [eventually_ge_atTop p.n₁] with n hn
      have hn1 : 1 ≤ n := p.hn₁_ge1.trans hn
      have hvar := scaledNegLogLaplace_le_of_isAdaptedControlledChain hG hX hn1 hFm
        (isAdaptedControlledChain_feedbackCanonicalLaw G hG x₀ (constructedFeedbackPolicy p n))
      obtain ⟨hfin, hcost_bd⟩ := expected_controlCost_le_nonasymptotic p hAff hn
      have hF_bd : (∫ ω, F (empiricalMeasure ω n) ∂constructedLaw p n) ≤
          F (p.pc.M3 p.pc.T) + ε := by
        have hF_int : Integrable (fun ω : ℕ → S ↦ F (empiricalMeasure ω n)) (constructedLaw p n) :=
          Integrable.of_bound (hFm.comp (measurable_empiricalMeasure n fun i _ ↦
            measurable_pi_apply i)).aestronglyMeasurable (|F (p.pc.M3 p.pc.T)| + 2 * L_F)
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]
              have h1 := hFLip (empiricalMeasure ω n) (p.pc.M3 p.pc.T)
              have h2 := l1Dist_le_two (empiricalMeasure ω n) (p.pc.M3 p.pc.T)
              have h12 : |F (empiricalMeasure ω n) - F (p.pc.M3 p.pc.T)| ≤ 2 * L_F :=
                h1.trans (by nlinarith)
              exact abs_le.mpr ⟨by linarith [(abs_le.mp h12).1, neg_le_abs (F (p.pc.M3 p.pc.T))],
                by linarith [(abs_le.mp h12).2, le_abs_self (F (p.pc.M3 p.pc.T))]⟩)
        have hS_int : Integrable (fun ω : ℕ → S ↦
            supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T) (constructedLaw p n) :=
          Integrable.of_bound (measurable_supL1DistOn_controlledMacroPath p
            le_rfl).aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (supL1DistOn_nonneg hT_nn)]
              exact supL1DistOn_le_two hT_nn)
        have hpt : ∀ ω : ℕ → S, F (empiricalMeasure ω n) ≤
            F (p.pc.M3 p.pc.T) + L_F * supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T :=
          fun ω ↦ by
            have h1 := (abs_le.mp (hFLip (empiricalMeasure ω n) (p.pc.M3 p.pc.T))).2
            have h2 : l1Dist (empiricalMeasure ω n) (p.pc.M3 p.pc.T) ≤
                supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T := by
              rw [← controlledMacroPath_T p n ω]
              exact l1Dist_le_supL1DistOn ⟨hT_nn, le_rfl⟩
            have := mul_le_mul_of_nonneg_left h2 hLF.le
            linarith
        calc ∫ ω, F (empiricalMeasure ω n) ∂constructedLaw p n
            ≤ ∫ ω, (F (p.pc.M3 p.pc.T) +
                L_F * supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T)
                ∂constructedLaw p n :=
              integral_mono hF_int ((integrable_const _).add (hS_int.const_mul _)) hpt
          _ = F (p.pc.M3 p.pc.T) + L_F *
                ∫ ω, supL1DistOn (controlledMacroPath p n ω) p.pc.M3 0 p.pc.T
                  ∂constructedLaw p n := by
              rw [integral_add (integrable_const _) (hS_int.const_mul _), integral_const,
                probReal_univ, one_smul, integral_const_mul]
          _ ≤ F (p.pc.M3 p.pc.T) + L_F * (p.d₃_adj * p.ε₀ + 2 * p.d₄ * p.ε₁) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (expected_sup_l1Dist_Icc_T_le p hn)
                hLF.le) _
          _ ≤ F (p.pc.M3 p.pc.T) + ε := by linarith [p.hF_eps]
      refine hvar.trans ?_
      change ((∫ ω, F (empiricalMeasure ω n) ∂constructedLaw p n : ℝ) : EReal) +
          ((((n : ℝ)⁻¹ : ℝ) : EReal) *
            ((∫⁻ ω, ∑ k ∈ Finset.range n, stepKLCost p n k ω ∂constructedLaw p n : ℝ≥0∞) : EReal)) ≤
        (rhs n : EReal)
      rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [rhs, I_rate, M_num]
      linarith [hF_bd, hcost_bd, p.hcost_eps]
    have htend_rhs : Tendsto (fun n : ℕ ↦ (rhs n : EReal)) atTop
        (𝓝 ((F (p.pc.M3 p.pc.T) + I_rate + 2 * ε +
          Real.exp (-p.pc.T) * |Real.log p.δ₁| : ℝ) : EReal)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((stepIndex (harmonicTime n - p.pc.T) : ℝ) / (n : ℝ)) *
          |Real.log p.δ₁|) atTop (𝓝 (Real.exp (-p.pc.T) * |Real.log p.δ₁|)) :=
        (tendsto_stepIndex_div_exp_neg p.pc.T).mul_const _
      have h2 : Tendsto (fun n : ℕ ↦ M_num / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, Function.comp_def] using
          (tendsto_const_nhds (x := M_num)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hr : Tendsto rhs atTop
          (𝓝 (F (p.pc.M3 p.pc.T) + I_rate + 2 * ε + Real.exp (-p.pc.T) * |Real.log p.δ₁|)) := by
        have hlim := (tendsto_const_nhds (x := F (p.pc.M3 p.pc.T) + ε)).add
          (((tendsto_const_nhds (x := I_rate + ε)).add h1).add h2)
        refine hlim.trans (by rw [show F (p.pc.M3 p.pc.T) + ε +
          (I_rate + ε + Real.exp (-p.pc.T) * |Real.log p.δ₁| + 0) =
          F (p.pc.M3 p.pc.T) + I_rate + 2 * ε + Real.exp (-p.pc.T) * |Real.log p.δ₁| by ring])
      exact EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp hr
    have htail : Real.exp (-p.pc.T) * |Real.log p.δ₁| ≤ ε := by
      have hexp : Real.exp (-p.pc.T) ≤ Real.exp (-p.pc.T + 1) := Real.exp_le_exp.mpr (by linarith)
      have h1 := p.pc.hT_bnd1
      rw [← p.hδ₁_eq] at h1
      exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans h1
    calc limsup (fun n : ℕ ↦ scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
            (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F) atTop
        ≤ limsup (fun n : ℕ ↦ (rhs n : EReal)) atTop := limsup_le_limsup hev
      _ = ((F (p.pc.M3 p.pc.T) + I_rate + 2 * ε +
            Real.exp (-p.pc.T) * |Real.log p.δ₁| : ℝ) : EReal) := htend_rhs.limsup_eq
      _ ≤ ((d + (9 + 2 * (Fintype.card S : ℝ)) * ε : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by dsimp only [d, I_rate]; linarith [p.pc.hcost_le, htail])
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  have hdz : d < z := EReal.coe_lt_coe_iff.mp hz
  let c : ℝ := 9 + 2 * (Fintype.card S : ℝ)
  have hc_pos : 0 < c := by positivity
  let ε : ℝ := (z - d) / (2 * c)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hdz) (by positivity)
  have hle := hstep_eps ε hε_pos
  have hcz : d + c * ε ≤ z := by
    dsimp only [ε]; field_simp [hc_pos.ne']; linarith
  exact hle.trans (EReal.coe_le_coe_iff.mpr hcz)

/-- **Theorem 5.1 (`\label{thm:lowbd}`, `main.tex:1098-1104`)**: full Laplace lower bound for every
bounded continuous $F \in C_b(\mathcal{P}(S))$ at speed $n^{-1}$, upgraded from `l1Dist`-Lipschitz
functions via the Dupuis–Ellis Lipschitz sufficiency theorem. -/
theorem hasLaplaceLowerBound_simc {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) :
    HasLaplaceLowerBound atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) := by
  let _ : PseudoMetricSpace (ProbabilityMeasure S) :=
    (probSimplexHomeomorph S).isInducing.comapPseudoMetricSpace
  have hLipG : IsKernelLipschitz G := ⟨Fintype.card S, hreg.2.2.1.hasKernelLipschitz_card hreg.1⟩
  have hgood : IsGoodRateFunction (simcRate G hreg.1 A) :=
    isGoodRateFunction_simcRate hreg.1 hLipG A
  have hup : HasLaplaceUpperBound atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) :=
    hasLaplaceUpperBound_simc hreg.1 hLipG hreg.2.2.2.1.2.2.1 hreg.2.1
  have hlow_lip : HasLipschitzLaplaceLowerBound atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) := by
    rw [hasLipschitzLaplaceLowerBound_def]
    rintro F ⟨K, hFK⟩
    refine limsup_scaledNegLogLaplace_le_of_l1Dist_lipschitz hreg (L_F := (K : ℝ) + 1)
      (by positivity) fun m₁ m₂ ↦ ?_
    have hdist := lipschitzWith_iff_dist_le_mul.mp hFK m₁ m₂
    rw [Real.dist_eq] at hdist
    have hdm : dist m₁ m₂ ≤ l1Dist m₁ m₂ := dist_probSimplexHomeomorph_le_l1Dist m₁ m₂
    calc |F m₁ - F m₂| ≤ (K : ℝ) * dist m₁ m₂ := hdist
      _ ≤ (K : ℝ) * l1Dist m₁ m₂ := mul_le_mul_of_nonneg_left hdm K.2
      _ ≤ ((K : ℝ) + 1) * l1Dist m₁ m₂ :=
          mul_le_mul_of_nonneg_right (by linarith) (l1Dist_nonneg m₁ m₂)
  have hε_tend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < (n : ℝ≥0)⁻¹ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hμ_univ : ∀ᶠ n : ℕ in atTop,
      P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) Set.univ ≤ 1 :=
    Eventually.of_forall fun n ↦ by
      have _ : IsProbabilityMeasure (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_empiricalMeasure n fun i _ ↦ hreg.2.1.measurable_step i).aemeasurable).mpr
          inferInstance
      exact prob_le_one
  exact (hasLaplacePrinciple_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound
    hε_tend hε_pos hμ_univ hgood hup hlow_lip).hasLaplaceLowerBound

/-- **Theorem 5.1 (`\label{thm:lowbd}`, speed $(n + 1)^{-1}$)**: equivalent speed-shifted Laplace
lower bound for the empirical measures $L^{n+1}$. -/
theorem hasLaplaceLowerBound_simc_add_one {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) :
    HasLaplaceLowerBound atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) := by
  let _ : PseudoMetricSpace (ProbabilityMeasure S) :=
    (probSimplexHomeomorph S).isInducing.comapPseudoMetricSpace
  have hLipG : IsKernelLipschitz G := ⟨Fintype.card S, hreg.2.2.1.hasKernelLipschitz_card hreg.1⟩
  have hgood : IsGoodRateFunction (simcRate G hreg.1 A) :=
    isGoodRateFunction_simcRate hreg.1 hLipG A
  have hup := hasLaplaceUpperBound_simc hreg.1 hLipG hreg.2.2.2.1.2.2.1 hreg.2.1
  have hlow := hasLaplaceLowerBound_simc hreg
  have hε_tend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < (n : ℝ≥0)⁻¹ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hε1_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hε1_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
    Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)
  have _ : ∀ n : ℕ, IsProbabilityMeasure (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff
      (measurable_empiricalMeasure n fun i _ ↦ hreg.2.1.measurable_step i).aemeasurable).mpr
      inferInstance
  have hldp : HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) :=
    hasLDP_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound hε_tend hε_pos
      (Eventually.of_forall fun _ ↦ prob_le_one) hgood hup hlow.hasLipschitzLaplaceLowerBound
  have hldp1 := (hasLDP_inv_iff_add_one_inv
    (μ := fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
    (I := simcRate G hreg.1 A)).mp hldp
  exact (hasLaplacePrinciple_prob_of_hasLDP hε1_tend hε1_pos hldp1).hasLaplaceLowerBound

/-- **Theorem 5.1**: direct pointwise statement for a fixed bounded continuous
function $F \in C_b(\mathcal{P}(S))$,
$$\limsup_{n \to \infty} \left(-n^{-1} \log \mathbb{E}\left[e^{-n F(L^{n+1})}\right]\right)
  \le \inf_{m \in \mathcal{P}(S)} [F(m) + I(m)].$$ -/
theorem laplaceLowerBound_simc_apply {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) (F : ProbabilityMeasure S →ᵇ ℝ) :
    limsup (fun n : ℕ ↦ scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
      (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F) atTop ≤
      ⨅ m : ProbabilityMeasure S, (F m : EReal) + (simcRate G hreg.1 A m : EReal) := by
  have h := (hasLaplaceLowerBound_def _ _ _ _).mp (hasLaplaceLowerBound_simc hreg) F
  rwa [laplaceDual_eq_sInf_range] at h

end LaplaceLowerBound

end Papers.arxiv_2304_01384
