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

public import Papers.arxiv_2304_01384.ControlledProcessConvergence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Interacting Markov Chains: Controlled Cost Helper Estimates (Section 6.3)

This module supplies the pointwise step relative-entropy bounds, local Lipschitz continuity of
per-block relative entropies, measurability of `goodEvent`, block index partitioning, and
deterministic block cost-rate integral identifications used in the proof of Lemma 6.6 in
`Papers.arxiv_2304_01384.ControlledCostConvergence`, for Amarjit Budhiraja, Adam Waterbury, and
Pavlos Zoubouloglou, *Large deviations for empirical measures of self-interacting Markov chains*
(`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations

- `stepKLCost`, `blockStepKL`, `warmupFloor`, `blockStepKL_le_abs_log`, `blockStepKL_lip`,
  `stepKLCost_eq_blockStepKL`, `stepKLCost_pointwise_bounds`, `sum_stepKLCost_le_uniform`.
- `measurable_stepKLCost`, `measurableSet_goodEvent`, `sum_range_partition_blocks`,
  `blockCostRate`, `blockCostRate_nonneg`, `blockCostRate_le_abs_log`, `blockCostRate_lip`,
  `continuousOn_blockCostRate`, `blockCostRate_eq_eta3_klDiv`, `sum_block_integrals_eq_Icc_T`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {G : ProbabilityMeasure S → Matrix S S ℝ} {hG : ∀ m, IsStochasticMatrix (G m)}
  {A : Matrix S S ℝ} {x₀ : S} {F : ProbabilityMeasure S → ℝ} {ε L_F : ℝ} {hLF : 0 < L_F}
  {hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂}

section StepCostHelpers

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

theorem blockEnd_eq_ite_cost (j : Fin (p.sub.lMax + 1)) :
    p.sub.blockEnd j = if j.1 < p.sub.lMax then ((j.1 : ℝ) + 1) * p.sub.cSub else p.pc.T := rfl

theorem endIdx_eq_ite_cost (n : ℕ) (j : Fin (p.sub.lMax + 1)) :
    endIdx p n j = if j.1 < p.sub.lMax
      then stepIndex (harmonicTime n - p.pc.T + ((j.1 : ℝ) + 1) * p.sub.cSub) else n := rfl

theorem mIdx_eq_stepIndex_cost (n : ℕ) (j : Fin (p.sub.lMax + 1)) :
    mIdx p n j = stepIndex (harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub) := rfl

/-- Step relative entropy $R(\bar\mu_{k+1}^n \| G(\bar L^{k+1})(\bar X_k^n, \cdot))$ for the
constructed policy at horizon $n$ and step $k$. -/
noncomputable def stepKLCost (n k : ℕ) (ω : ℕ → S) : ℝ≥0∞ :=
  klDiv (feedbackControlSeq G hG x₀ (constructedFeedbackPolicy p n) (k + 1) ω : Measure S)
    (kernelRowProb (G (empiricalMeasure ω k)) (hG _) (ω k) : Measure S)

/-- Deterministic per-state relative entropy $h_j(x, m) = R(\beta^j_{2|1}(\cdot \mid x) \|
G(m)(x, \cdot))$ for refined block $j$. -/
noncomputable def blockStepKL (j : Fin (p.sub.lMax + 1)) (x : S) (m : ProbabilityMeasure S) : ℝ :=
  (klDiv (kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) x : Measure S)
    (kernelRowProb (G m) (hG m) x : Measure S)).toReal

/-- Positive lower floor used to uniformly bound Phase 2 warmup relative entropy. -/
noncomputable def warmupFloor : ℝ :=
  min (p.pc.δ₀_A * (p.aStar / ((p.k₁ : ℝ) + 2))) (p.δ₁ / 2)

theorem delta1_pos : 0 < p.δ₁ := by
  rw [p.hδ₁_eq]; exact div_pos (mul_pos p.pc.hδ_pos p.pc.hδ₀A_pos) (by positivity)

theorem delta1_le_one : p.δ₁ ≤ 1 := by
  rw [p.hδ₁_eq]; linarith [p.pc.hδA_le]

theorem warmupFloor_pos : 0 < warmupFloor p :=
  lt_min (mul_pos p.pc.hδ₀A_pos (div_pos p.haStar_pos (by positivity)))
    (half_pos (delta1_pos p))

theorem warmupFloor_le_half_delta1 : warmupFloor p ≤ p.δ₁ / 2 := min_le_right _ _

theorem abs_log_delta1_le_half : |Real.log p.δ₁| ≤ |Real.log (p.δ₁ / 2)| := by
  have h1 : 0 < p.δ₁ := delta1_pos p
  have h2 : p.δ₁ ≤ 1 := delta1_le_one p
  have h3 : 0 < p.δ₁ / 2 := half_pos h1
  have h4 : p.δ₁ / 2 ≤ 1 := by linarith
  rw [abs_of_nonpos (Real.log_nonpos h1.le h2), abs_of_nonpos (Real.log_nonpos h3.le h4)]
  exact neg_le_neg (Real.log_le_log h3 (by linarith))

private theorem klDiv_kernelRowProb_le_of_minProbMass {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hK_zero : ∀ x y, K x y = 0 ↔ (x, y) ∉ posSupport A)
    {m : ProbabilityMeasure S} {r : ℝ} (hr0 : 0 < r) (hr1 : p.pc.δ₀_A * r ≤ 1)
    (hm : r ≤ minProbMass m) (x : S) :
    klDiv (kernelRowProb K hK x : Measure S) (kernelRowProb (G m) (hG m) x : Measure S) ≤
      ENNReal.ofReal |Real.log (p.pc.δ₀_A * r)| := by
  refine klDiv_le_ofReal_abs_log_of_lower (E := {y : S | (x, y) ∈ posSupport A})
    (mul_pos p.pc.hδ₀A_pos hr0) hr1 ?_ ?_
  · intro y hy; rw [probMass_kernelRowProb]; exact (hK_zero x y).mpr hy
  · intro y hy; rw [probMass_kernelRowProb]
    exact (mul_le_mul_of_nonneg_left hm p.pc.hδ₀A_pos.le).trans (p.pc.hG_low x y hy m)

theorem blockStepKL_le_abs_log {j : Fin (p.sub.lMax + 1)} {x : S}
    {m : ProbabilityMeasure S} (hm : p.pc.δ / 8 ≤ minProbMass m) :
    blockStepKL p j x m ≤ |Real.log p.δ₁| := by
  have hδ₁ : p.pc.δ₀_A * (p.pc.δ / 8) = p.δ₁ := by rw [p.hδ₁_eq]; ring
  have hkl := klDiv_kernelRowProb_le_of_minProbMass p (p.sub.isStochasticMatrix_blockTrans j)
    (p.sub.blockTrans_eq_zero_iff j) (div_pos p.pc.hδ_pos (by positivity))
    (hδ₁.le.trans (delta1_le_one p)) hm x
  rw [hδ₁] at hkl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
    (ENNReal.toReal_ofReal (abs_nonneg _))

/-- Local Lipschitz bound for `blockStepKL` on `{m | δ / 8 ≤ minProbMass m}`. -/
theorem blockStepKL_lip (hAff : IsKernelAffine G) (j : Fin (p.sub.lMax + 1)) (x : S)
    {m₁ m₂ : ProbabilityMeasure S} (hm₁ : p.pc.δ / 8 ≤ minProbMass m₁)
    (hm₂ : p.pc.δ / 8 ≤ minProbMass m₂) :
    |blockStepKL p j x m₁ - blockStepKL p j x m₂| ≤ p.L_h * l1Dist m₁ m₂ := by
  classical
  have hLip := hAff.hasKernelLipschitz_card hG
  have hδ₁_eq : p.pc.δ₀_A * (p.pc.δ / 8) = p.δ₁ := by rw [p.hδ₁_eq]; ring
  have hpert := abs_toReal_klDiv_sub_le_of_lower
    (ν := kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) x)
    (μ₁ := kernelRowProb (G m₁) (hG m₁) x) (μ₂ := kernelRowProb (G m₂) (hG m₂) x)
    (E := {y : S | (x, y) ∈ posSupport A}) (delta1_pos p)
    (fun y hy ↦ by rw [probMass_kernelRowProb]; exact (p.sub.blockTrans_eq_zero_iff j x y).mpr hy)
    (fun y hy ↦ by
      rw [probMass_kernelRowProb, ← hδ₁_eq]
      exact (mul_le_mul_of_nonneg_left hm₁ p.pc.hδ₀A_pos.le).trans (p.pc.hG_low x y hy m₁))
    (fun y hy ↦ by
      rw [probMass_kernelRowProb, ← hδ₁_eq]
      exact (mul_le_mul_of_nonneg_left hm₂ p.pc.hδ₀A_pos.le).trans (p.pc.hG_low x y hy m₂))
  have hrow : (∑ y : S, if y ∈ {y : S | (x, y) ∈ posSupport A}
        then |probMass (kernelRowProb (G m₁) (hG m₁) x) y -
          probMass (kernelRowProb (G m₂) (hG m₂) x) y| else 0) ≤
      (Fintype.card S : ℝ) * l1Dist m₁ m₂ := by
    calc _ ≤ ∑ y : S, |G m₁ x y - G m₂ x y| := Finset.sum_le_sum fun y _ ↦ by
            split_ifs
            · simp [probMass_kernelRowProb]
            · exact abs_nonneg _
      _ ≤ ∑ x' : S, ∑ y : S, |G m₁ x' y - G m₂ x' y| :=
            Finset.single_le_sum (f := fun x' : S ↦ ∑ y : S, |G m₁ x' y - G m₂ x' y|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
      _ ≤ (Fintype.card S : ℝ) * l1Dist m₁ m₂ := hLip.2 m₁ m₂
  calc |blockStepKL p j x m₁ - blockStepKL p j x m₂|
      ≤ p.δ₁⁻¹ * ((Fintype.card S : ℝ) * l1Dist m₁ m₂) :=
        hpert.trans (mul_le_mul_of_nonneg_left hrow (inv_nonneg.mpr (delta1_pos p).le))
    _ = p.L_h * l1Dist m₁ m₂ := by rw [p.hLh_eq]; ring

theorem stepKLCost_eq_blockStepKL {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1))
    {k : ℕ} (hk₁ : mIdx p n j + p.kStar ≤ k) (hk₂ : k < endIdx p n j - 1) {ω : ℕ → S}
    (hgood : goodEvent p n ω) :
    (stepKLCost p n k ω).toReal = blockStepKL p j (ω k) (empiricalMeasure ω k) := by
  have hkn : k < n := by have := endIdx_le_n p n j; omega
  have hready : phase3ReadyHist p n j (fun i : Fin (k + 1) ↦ ω i.1) := by
    rw [phase3ReadyHist_iff_goodUpTo p hn (by omega)]
    exact ⟨hgood.1, hgood.2.1, fun i _ ↦ hgood.2.2 i, fun ⟨r, hr1, hr2, hd⟩ ↦
      hgood.2.2 j ⟨r, hr1, by omega, hd⟩⟩
  have hstep := constructedFeedbackPolicy_block p j (by omega) (by omega)
    (fun i : Fin (k + 1) ↦ ω i.1) hready
  have hctrl : feedbackControlSeq G hG x₀ (constructedFeedbackPolicy p n) (k + 1) ω =
      kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) (ω k) := by
    have h1 := feedbackControlSeq_succ_of_lt G hG x₀ (constructedFeedbackPolicy p n) hkn ω
    have h2 := feedbackStepProb_of_lt G hG (constructedFeedbackPolicy p n) hkn
      (fun i : Fin (k + 1) ↦ ω i.1)
    rw [h1, ← h2]; simpa [Fin.last] using hstep
  dsimp only [stepKLCost, blockStepKL]; rw [hctrl]

/-- Pointwise step KL bounds across all phases for every path `ω : ℕ → S` and every `k < n`. -/
theorem stepKLCost_pointwise_bounds {n : ℕ} (hn : p.n₁ ≤ n) (ω : ℕ → S) {k : ℕ}
    (hk : k < n) :
    stepKLCost p n k ω ≠ ∞ ∧
      (k = n - 1 → stepKLCost p n k ω = 0) ∧
      ((¬ phase1Good p ω ∨ k < firstGoodIdx p ω) → stepKLCost p n k ω = 0) ∧
      (firstGoodIdx p ω ≤ k ∧ k < firstGoodIdx p ω + p.k₁ →
        (stepKLCost p n k ω).toReal ≤ |Real.log (warmupFloor p)|) ∧
      ((∃ j : Fin (p.sub.lMax + 1), mIdx p n j ≤ k ∧ k < mIdx p n j + p.kStar) →
        (stepKLCost p n k ω).toReal ≤ |Real.log (p.δ₁ / 2)|) ∧
      (¬ (firstGoodIdx p ω ≤ k ∧ k < firstGoodIdx p ω + p.k₁) →
        ¬ (∃ j : Fin (p.sub.lMax + 1), mIdx p n j ≤ k ∧ k < mIdx p n j + p.kStar) →
        (stepKLCost p n k ω).toReal ≤ |Real.log p.δ₁|) := by
  classical
  let u : Fin (k + 1) → S := fun i ↦ ω i.1
  have hu_emp : empiricalMeasureOfFintype u = empiricalMeasure ω k :=
    (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω k).symm
  have hctrl_eq : feedbackControlSeq G hG x₀ (constructedFeedbackPolicy p n) (k + 1) ω =
      constructedFeedbackPolicy p n ⟨k, hk⟩ u :=
    feedbackControlSeq_succ_of_lt G hG x₀ (constructedFeedbackPolicy p n) hk ω
  have hGstep : constructedFeedbackPolicy p n ⟨k, hk⟩ u =
      kernelRowProb (G (empiricalMeasure ω k)) (hG _) (ω k) → stepKLCost p n k ω = 0 := fun h ↦ by
    dsimp only [stepKLCost]; rw [hctrl_eq, h]; simp
  have h0_le : ∀ r : ℝ, (0 : ℝ≥0∞).toReal ≤ |Real.log r| := fun _ ↦ by simp [abs_nonneg]
  have hm0_ge := r1_add_k1_add_two_le_mIdx p hn ⟨0, Nat.succ_pos _⟩
  by_cases h1u : phase1GoodUpTo p u
  · obtain ⟨h1, ht0_le⟩ := (phase1GoodUpTo_iff_firstGoodIdx_le p ω).mp h1u
    have ht0_eq : firstGoodIdxUpTo p u = firstGoodIdx p ω :=
      firstGoodIdxUpTo_eq_firstGoodIdx p h1 ht0_le
    by_cases hp2 : k + 1 < mIdx p n ⟨0, Nat.succ_pos _⟩
    · by_cases htau : ¬ tau0TriggeredUpToHist p (firstGoodIdxUpTo p u) k u
      · have htau_path : ¬ tau0TriggeredUpTo p (firstGoodIdx p ω) k ω := by
          rw [ht0_eq, tau0TriggeredUpToHist_iff p le_rfl] at htau; exact htau
        have hval : feedbackControlSeq G hG x₀ (constructedFeedbackPolicy p n) (k + 1) ω =
            kernelRowProb p.pc.Q p.pc.hQ_stoch (ω k) := by
          have hstep := constructedFeedbackPolicy_phase2 p hn hp2 u h1u htau
          have h2 := feedbackStepProb_of_lt G hG (constructedFeedbackPolicy p n) hk u
          rw [hctrl_eq, ← h2]; simpa [u, Fin.last] using hstep
        have hnot_blk : ¬ (∃ j : Fin (p.sub.lMax + 1), mIdx p n j ≤ k ∧
            k < mIdx p n j + p.kStar) := by
          rintro ⟨j, hj1, _⟩
          have hj0 : mIdx p n ⟨0, Nat.succ_pos _⟩ ≤ mIdx p n j :=
            mIdx_mono p n (show (⟨0, Nat.succ_pos _⟩ : Fin (p.sub.lMax + 1)) ≤ j from Fin.zero_le j)
          omega
        have hkn1 : k ≠ n - 1 := by
          have := mIdx_lt_endIdx p hn ⟨0, Nat.succ_pos _⟩
          have := endIdx_le_n p n ⟨0, Nat.succ_pos _⟩; omega
        by_cases hwarm : k < firstGoodIdx p ω + p.k₁
        · have hmin := minProbMass_empiricalMeasure_ge_aStar_div p h1 ht0_le hwarm.le
          have hr_le : warmupFloor p ≤ p.pc.δ₀_A * minProbMass (empiricalMeasure ω k) :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hmin p.pc.hδ₀A_pos.le)
          have hkl : stepKLCost p n k ω ≤ ENNReal.ofReal |Real.log (warmupFloor p)| := by
            dsimp only [stepKLCost]; rw [hval]
            refine klDiv_le_ofReal_abs_log_of_lower (E := {y : S | (ω k, y) ∈ posSupport A})
              (warmupFloor_pos p) ((warmupFloor_le_half_delta1 p).trans
                (by linarith [delta1_le_one p])) ?_ ?_
            · intro y hy; rw [probMass_kernelRowProb]; exact (p.pc.hQ_zero _ _).mpr hy
            · intro y hy; rw [probMass_kernelRowProb]
              exact hr_le.trans (p.pc.hG_low _ y hy _)
          refine ⟨(lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne, fun h ↦ absurd h hkn1,
            fun h ↦ h.elim (absurd h1) (by omega),
            fun _ ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
              (ENNReal.toReal_ofReal (abs_nonneg _)),
            fun h ↦ absurd h hnot_blk, fun h _ ↦ absurd ⟨ht0_le, hwarm⟩ h⟩
        · push Not at hwarm
          have hmin := minProbMass_empiricalMeasure_ge_delta_div_eight_phase2 p hwarm htau_path
          have hδ₁ : p.pc.δ₀_A * (p.pc.δ / 8) = p.δ₁ := by rw [p.hδ₁_eq]; ring
          have hkl : stepKLCost p n k ω ≤ ENNReal.ofReal |Real.log p.δ₁| := by
            dsimp only [stepKLCost]; rw [hval, ← hδ₁]
            exact klDiv_kernelRowProb_le_of_minProbMass p p.pc.hQ_stoch p.pc.hQ_zero
              (div_pos p.pc.hδ_pos (by positivity)) (hδ₁.le.trans (delta1_le_one p)) hmin (ω k)
          have htoReal : (stepKLCost p n k ω).toReal ≤ |Real.log p.δ₁| :=
            (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
              (ENNReal.toReal_ofReal (abs_nonneg _))
          refine ⟨(lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne, fun h ↦ absurd h hkn1,
            fun h ↦ h.elim (absurd h1) (by omega),
            fun h ↦ by omega, fun h ↦ absurd h hnot_blk, fun _ _ ↦ htoReal⟩
      · have hzero : stepKLCost p n k ω = 0 := hGstep (by
          rw [constructedFeedbackPolicy_eq_G_of_fallback p ⟨k, hk⟩ u
            (Or.inr (Or.inl ⟨hp2, not_not.mp htau⟩)), hu_emp]; rfl)
        rw [hzero]; exact ⟨by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ h0_le _,
          fun _ ↦ h0_le _, fun _ _ ↦ h0_le _⟩
    · by_cases hblk : ∃ j : Fin (p.sub.lMax + 1), mIdx p n j ≤ k + 1 ∧ k + 1 < endIdx p n j
      · let j := Classical.choose hblk
        have hj_spec : mIdx p n j ≤ k + 1 ∧ k + 1 < endIdx p n j := Classical.choose_spec hblk
        have hkn1 : k ≠ n - 1 := by have := endIdx_le_n p n j; omega
        have hnot_warm2 : ¬ (firstGoodIdx p ω ≤ k ∧ k < firstGoodIdx p ω + p.k₁) := by
          have := firstGoodIdx_lt_r1 p h1; omega
        by_cases hready : phase3ReadyHist p n j u
        · have hval : feedbackControlSeq G hG x₀ (constructedFeedbackPolicy p n) (k + 1) ω =
              kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) (ω k) := by
            have hstep := constructedFeedbackPolicy_block p j hj_spec.1 hj_spec.2 u hready
            have h2 := feedbackStepProb_of_lt G hG (constructedFeedbackPolicy p n) hk u
            rw [hctrl_eq, ← h2]; simpa [u, Fin.last] using hstep
          rcases eq_or_lt_of_le hj_spec.1 with hm_eq | hm_lt
          · have hk_eq : k = mIdx p n j - 1 := by omega
            have hcast : ∀ {a b : ℕ} (_ : a = b),
                phase3ReadyHist p n j (fun i : Fin (a + 1) ↦ ω i.1) →
                phase3ReadyHist p n j (fun i : Fin (b + 1) ↦ ω i.1) := by
              intro a b hab h; subst hab; exact h
            have hready' := hcast hk_eq hready
            obtain ⟨h1', h2', hpr'⟩ := (phase3ReadyHist_entry_iff p hn j ω).mp hready'
            have hmin := minProbMass_empiricalMeasure_ge_delta_div_eight_blockEntry p hn j h1' h2'
              hpr'
            rw [← hk_eq] at hmin
            have hδ₁ : p.pc.δ₀_A * (p.pc.δ / 8) = p.δ₁ := by rw [p.hδ₁_eq]; ring
            have hkl : stepKLCost p n k ω ≤ ENNReal.ofReal |Real.log p.δ₁| := by
              dsimp only [stepKLCost]; rw [hval, ← hδ₁]
              exact klDiv_kernelRowProb_le_of_minProbMass p (p.sub.isStochasticMatrix_blockTrans j)
                (p.sub.blockTrans_eq_zero_iff j) (div_pos p.pc.hδ_pos (by positivity))
                (hδ₁.le.trans (delta1_le_one p)) hmin (ω k)
            have htoReal : (stepKLCost p n k ω).toReal ≤ |Real.log p.δ₁| :=
              (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
                (ENNReal.toReal_ofReal (abs_nonneg _))
            refine ⟨(lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne, fun h ↦ absurd h hkn1,
              fun h ↦ h.elim (absurd h1) (by omega),
              fun h ↦ absurd h hnot_warm2, fun _ ↦ htoReal.trans (abs_log_delta1_le_half p),
              fun _ _ ↦ htoReal⟩
          · have hmj_le : mIdx p n j ≤ k := by omega
            have hgood_k := (phase3ReadyHist_iff_goodUpTo p hn hmj_le ω).mp hready
            by_cases hwarm3 : k < mIdx p n j + p.kStar
            · have hmin := (minProbMass_empiricalMeasure_ge_delta_div_eight_kStar_warmup p hn j
                hmj_le hwarm3.le hgood_k.1 hgood_k.2.1 hgood_k.2.2.1).2
              have hδ₁h : p.pc.δ₀_A * (p.pc.δ / 16) = p.δ₁ / 2 := by rw [p.hδ₁_eq]; ring
              have hkl : stepKLCost p n k ω ≤ ENNReal.ofReal |Real.log (p.δ₁ / 2)| := by
                dsimp only [stepKLCost]; rw [hval, ← hδ₁h]
                exact klDiv_kernelRowProb_le_of_minProbMass p
                  (p.sub.isStochasticMatrix_blockTrans j) (p.sub.blockTrans_eq_zero_iff j)
                  (div_pos p.pc.hδ_pos (by positivity))
                  (hδ₁h.le.trans (by linarith [delta1_le_one p])) hmin (ω k)
              have htoReal : (stepKLCost p n k ω).toReal ≤ |Real.log (p.δ₁ / 2)| :=
                (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
                  (ENNReal.toReal_ofReal (abs_nonneg _))
              refine ⟨(lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne, fun h ↦ absurd h hkn1,
                fun h ↦ h.elim (absurd h1) (by omega),
                fun h ↦ absurd h hnot_warm2, fun _ ↦ htoReal,
                fun _ h ↦ absurd ⟨j, hmj_le, hwarm3⟩ h⟩
            · push Not at hwarm3
              have hmin := minProbMass_empiricalMeasure_ge_delta_div_eight p hn j hwarm3 hgood_k
              have hδ₁ : p.pc.δ₀_A * (p.pc.δ / 8) = p.δ₁ := by rw [p.hδ₁_eq]; ring
              have hkl : stepKLCost p n k ω ≤ ENNReal.ofReal |Real.log p.δ₁| := by
                dsimp only [stepKLCost]; rw [hval, ← hδ₁]
                exact klDiv_kernelRowProb_le_of_minProbMass p
                  (p.sub.isStochasticMatrix_blockTrans j) (p.sub.blockTrans_eq_zero_iff j)
                  (div_pos p.pc.hδ_pos (by positivity)) (hδ₁.le.trans (delta1_le_one p)) hmin (ω k)
              have htoReal : (stepKLCost p n k ω).toReal ≤ |Real.log p.δ₁| :=
                (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
                  (ENNReal.toReal_ofReal (abs_nonneg _))
              refine ⟨(lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne, fun h ↦ absurd h hkn1,
                fun h ↦ h.elim (absurd h1) (by omega),
                fun h ↦ absurd h hnot_warm2, fun _ ↦ htoReal.trans (abs_log_delta1_le_half p),
                fun _ _ ↦ htoReal⟩
        · have hzero : stepKLCost p n k ω = 0 := hGstep (by
            rw [constructedFeedbackPolicy_eq_G_of_fallback p ⟨k, hk⟩ u
              (Or.inr (Or.inr ⟨hp2, fun j' hj1 hj2 ↦ by
                have hjeq : j' = j := block_index_unique p ⟨hj1, hj2⟩ hj_spec
                exact hjeq ▸ hready⟩)), hu_emp]; rfl)
          rw [hzero]; exact ⟨by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ h0_le _,
            fun _ ↦ h0_le _, fun _ _ ↦ h0_le _⟩
      · have hzero : stepKLCost p n k ω = 0 := hGstep (by
          rw [constructedFeedbackPolicy_eq_G_of_fallback p ⟨k, hk⟩ u
            (Or.inr (Or.inr ⟨hp2, fun j' hj1 hj2 ↦ absurd ⟨j', hj1, hj2⟩ hblk⟩)), hu_emp]; rfl)
        rw [hzero]; exact ⟨by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ h0_le _,
          fun _ ↦ h0_le _, fun _ _ ↦ h0_le _⟩
  · have hzero : stepKLCost p n k ω = 0 := hGstep (by
      rw [constructedFeedbackPolicy_eq_G_of_fallback p ⟨k, hk⟩ u (Or.inl h1u), hu_emp]; rfl)
    rw [hzero]; exact ⟨by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ h0_le _,
      fun _ ↦ h0_le _, fun _ _ ↦ h0_le _⟩

/-- Uniform pathwise bound on the total step KL cost over `k < n`:
`∑_{k < n} (stepKLCost p n k ω).toReal ≤ M_const + n * |log δ₁|`. -/
theorem sum_stepKLCost_le_uniform {n : ℕ} (hn : p.n₁ ≤ n) (ω : ℕ → S) :
    (∑ k ∈ Finset.range n, (stepKLCost p n k ω).toReal) ≤
      (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
        ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
        (n : ℝ) * |Real.log p.δ₁| := by
  classical
  let W2 : Finset ℕ := Finset.Ico (firstGoodIdx p ω) (firstGoodIdx p ω + p.k₁)
  let W3 : Finset ℕ := Finset.univ.biUnion fun j : Fin (p.sub.lMax + 1) ↦
    Finset.Ico (mIdx p n j) (mIdx p n j + p.kStar)
  have hpt : ∀ k ∈ Finset.range n, (stepKLCost p n k ω).toReal ≤
      (if k ∈ W2 then |Real.log (warmupFloor p)| else 0) +
        (if k ∈ W3 then |Real.log (p.δ₁ / 2)| else 0) + |Real.log p.δ₁| := fun k hk ↦ by
    have hbd := stepKLCost_pointwise_bounds p hn ω (Finset.mem_range.mp hk)
    by_cases h2 : firstGoodIdx p ω ≤ k ∧ k < firstGoodIdx p ω + p.k₁
    · have hk2 : k ∈ W2 := Finset.mem_Ico.mpr h2
      have h1 := hbd.2.2.2.1 h2
      have hnn1 : 0 ≤ if k ∈ W3 then |Real.log (p.δ₁ / 2)| else 0 := by
        split_ifs <;> positivity
      simp only [hk2, ↓reduceIte]; linarith [abs_nonneg (Real.log p.δ₁)]
    · by_cases h3 : ∃ j : Fin (p.sub.lMax + 1), mIdx p n j ≤ k ∧ k < mIdx p n j + p.kStar
      · have hk3 : k ∈ W3 := by
          obtain ⟨j, hj1, hj2⟩ := h3
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_Ico.mpr ⟨hj1, hj2⟩⟩
        have h1 := hbd.2.2.2.2.1 h3
        have hnn2 : 0 ≤ if k ∈ W2 then |Real.log (warmupFloor p)| else 0 := by
          split_ifs <;> positivity
        simp only [hk3, ↓reduceIte]; linarith [abs_nonneg (Real.log p.δ₁)]
      · have h1 := hbd.2.2.2.2.2 h2 h3
        have hnn2 : 0 ≤ if k ∈ W2 then |Real.log (warmupFloor p)| else 0 := by
          split_ifs <;> positivity
        have hnn3 : 0 ≤ if k ∈ W3 then |Real.log (p.δ₁ / 2)| else 0 := by
          split_ifs <;> positivity
        linarith
  have hsum_ind : ∀ (W : Finset ℕ) (c : ℝ),
      ∑ k ∈ Finset.range n, (if k ∈ W then c else 0) =
        (((Finset.range n).filter (· ∈ W)).card : ℝ) * c := fun W c ↦ by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcardW2 : ((Finset.range n).filter (· ∈ W2)).card ≤ p.k₁ :=
    (Finset.card_le_card fun k hk ↦ (Finset.mem_filter.mp hk).2).trans (by simp [W2])
  have hcardW3 : ((Finset.range n).filter (· ∈ W3)).card ≤ (p.sub.lMax + 1) * p.kStar := by
    calc ((Finset.range n).filter (· ∈ W3)).card ≤ W3.card :=
          Finset.card_le_card fun k hk ↦ (Finset.mem_filter.mp hk).2
      _ ≤ ∑ j : Fin (p.sub.lMax + 1), (Finset.Ico (mIdx p n j) (mIdx p n j + p.kStar)).card :=
          Finset.card_biUnion_le
      _ = (p.sub.lMax + 1) * p.kStar := by simp
  calc ∑ k ∈ Finset.range n, (stepKLCost p n k ω).toReal
      ≤ ∑ k ∈ Finset.range n, ((if k ∈ W2 then |Real.log (warmupFloor p)| else 0) +
          (if k ∈ W3 then |Real.log (p.δ₁ / 2)| else 0) + |Real.log p.δ₁|) :=
        Finset.sum_le_sum hpt
    _ = (((Finset.range n).filter (· ∈ W2)).card : ℝ) * |Real.log (warmupFloor p)| +
          (((Finset.range n).filter (· ∈ W3)).card : ℝ) * |Real.log (p.δ₁ / 2)| +
          (n : ℝ) * |Real.log p.δ₁| := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_ind, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
    _ ≤ (p.k₁ : ℝ) * |Real.log (warmupFloor p)| +
          ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) * |Real.log (p.δ₁ / 2)| +
          (n : ℝ) * |Real.log p.δ₁| := by
        have h2R : (((Finset.range n).filter (· ∈ W2)).card : ℝ) ≤ (p.k₁ : ℝ) := by
          exact_mod_cast hcardW2
        have h3R : (((Finset.range n).filter (· ∈ W3)).card : ℝ) ≤
            ((p.sub.lMax + 1 : ℕ) : ℝ) * (p.kStar : ℝ) := by
          exact_mod_cast hcardW3
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right h2R (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h3R (abs_nonneg _))) le_rfl

theorem measurable_stepKLCost (n k : ℕ) : Measurable (stepKLCost p n k) :=
  (isAdaptedControlledChain_feedbackCanonicalLaw G hG x₀
    (constructedFeedbackPolicy p n)).measurable_step_klDiv hG k

theorem measurableSet_goodEvent {n : ℕ} (hn : p.n₁ ≤ n) :
    MeasurableSet {ω : ℕ → S | goodEvent p n ω} := by
  classical
  let πm : (ℕ → S) → (Fin (n - 1 + 1) → S) := fun ω i ↦ ω i.1
  have hπm : Measurable πm := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let jLast : Fin (p.sub.lMax + 1) := Fin.last p.sub.lMax
  have hlast_end : endIdx p n jLast = n := endIdx_last p n
  have hlast_le : mIdx p n jLast ≤ n - 1 := by
    have := mIdx_lt_endIdx p hn jLast; rw [hlast_end] at this; omega
  have hEq : {ω : ℕ → S | goodEvent p n ω} =
      πm ⁻¹' {u : Fin (n - 1 + 1) → S | phase3ReadyHist p n jLast u} := by
    ext ω
    have hready := phase3ReadyHist_iff_goodUpTo p hn hlast_le ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, πm, hready]
    constructor
    · rintro ⟨h1, h2, hall⟩
      refine ⟨h1, h2, fun i _ ↦ hall i, ?_⟩
      have hj := (blockGood_iff p jLast ω).mp (hall jLast)
      rwa [hlast_end] at hj
    · rintro ⟨h1, h2, hpr, hlast⟩
      refine ⟨h1, h2, fun j ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp j.2) with hj_eq | hj_lt
      · have hj_last : j = jLast := Fin.ext hj_eq
        rw [hj_last, blockGood_iff, hlast_end]; exact hlast
      · exact hpr j hj_lt
  rw [hEq]; exact hπm MeasurableSet.of_discrete

/-- Exact partition of `∑ k < n` into Phase 1/2 (`k < mIdx 0 - 1`), each refined block
`[mIdx j - 1, endIdx j - 1)`, and the terminal step `n - 1`. -/
theorem sum_range_partition_blocks {n : ℕ} (hn : p.n₁ ≤ n) (f : ℕ → ℝ) (hf_last : f (n - 1) = 0) :
    ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), f k) +
        ∑ j : Fin (p.sub.lMax + 1), ∑ k ∈ Finset.Ico (mIdx p n j - 1) (endIdx p n j - 1), f k := by
  have hn1 : 1 ≤ n := p.hn₁_ge1.trans hn
  have htele : ∀ r : ℕ, (hr : r ≤ p.sub.lMax) →
      ∑ j : Fin (r + 1),
        ∑ k ∈ Finset.Ico (mIdx p n ⟨j.1, by omega⟩ - 1) (endIdx p n ⟨j.1, by omega⟩ - 1), f k =
      ∑ k ∈ Finset.Ico (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1) (endIdx p n ⟨r, by omega⟩ - 1), f k := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hr)]
      have hlt_r : (⟨r, by omega⟩ : Fin (p.sub.lMax + 1)).1 < p.sub.lMax := by dsimp; omega
      have h1 : mIdx p n ⟨0, Nat.succ_pos _⟩ - 1 ≤ endIdx p n ⟨r, by omega⟩ - 1 := by
        have := mIdx_mono p n (show (⟨0, Nat.succ_pos _⟩ : Fin (p.sub.lMax + 1)) ≤ ⟨r, by omega⟩
          from Fin.zero_le _)
        have := mIdx_lt_endIdx p hn ⟨r, by omega⟩; omega
      have heq_m : mIdx p n ⟨r + 1, by omega⟩ = endIdx p n ⟨r, by omega⟩ :=
        (endIdx_eq_mIdx_succ p n ⟨r, by omega⟩ hlt_r).symm
      have h2 : endIdx p n ⟨r, by omega⟩ - 1 ≤ endIdx p n ⟨r + 1, by omega⟩ - 1 := by
        have := mIdx_lt_endIdx p hn ⟨r + 1, by omega⟩; omega
      rw [heq_m, Finset.sum_Ico_consecutive f h1 h2]
  have hsplit_last : ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range (n - 1), f k := by
    have hEq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hEq, Finset.sum_range_succ, hf_last, add_zero]
  have hsplit_m0 : ∑ k ∈ Finset.range (n - 1), f k =
      (∑ k ∈ Finset.range (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1), f k) +
        ∑ k ∈ Finset.Ico (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1) (n - 1), f k := by
    have hm0_le : mIdx p n ⟨0, Nat.succ_pos _⟩ - 1 ≤ n - 1 := by
      have := mIdx_lt_endIdx p hn ⟨0, Nat.succ_pos _⟩
      have := endIdx_le_n p n ⟨0, Nat.succ_pos _⟩; omega
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive f (Nat.zero_le _) hm0_le).symm
  rw [hsplit_last, hsplit_m0]
  congr 1
  have hfull := htele p.sub.lMax le_rfl
  have hend : endIdx p n ⟨p.sub.lMax, Nat.lt_succ_self _⟩ = n := endIdx_last p n
  rw [hend] at hfull
  exact hfull.symm

/-- Deterministic block integrand $g_j(s) = \sum_{x \in S} \beta^j_{(1)}(x)\, h_j(x, \hat M^3(s))$
matching $R(\hat\eta^3(s) \| \hat\eta^3_{(1)}(s) \otimes G(\hat M^3(s)))$ on refined block $j$. -/
noncomputable def blockCostRate (j : Fin (p.sub.lMax + 1)) (s : ℝ) : ℝ :=
  ∑ x : S, probMass (fstProb (p.sub.blockBeta j)) x * blockStepKL p j x (p.pc.M3 s)

theorem blockCostRate_nonneg (j : Fin (p.sub.lMax + 1)) (s : ℝ) :
    0 ≤ blockCostRate p j s :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (probMass_nonneg _ x) ENNReal.toReal_nonneg

theorem blockCostRate_le_abs_log (j : Fin (p.sub.lMax + 1)) (s : ℝ) :
    blockCostRate p j s ≤ |Real.log p.δ₁| := by
  have hmin : p.pc.δ / 8 ≤ minProbMass (p.pc.M3 s) := by
    rw [minProbMass_def, Finset.le_inf'_iff]; intro x _
    linarith [p.pc.hM3_low s x, p.pc.hδ_pos]
  calc blockCostRate p j s
      ≤ ∑ x : S, probMass (fstProb (p.sub.blockBeta j)) x * |Real.log p.δ₁| :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (blockStepKL_le_abs_log p hmin) (probMass_nonneg _ x)
    _ = |Real.log p.δ₁| := by rw [← Finset.sum_mul, sum_probMass, one_mul]

theorem blockCostRate_lip (hAff : IsKernelAffine G) (j : Fin (p.sub.lMax + 1))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |blockCostRate p j s₁ - blockCostRate p j s₂| ≤ 2 * p.L_h * |s₁ - s₂| := by
  have hmin : ∀ s : ℝ, p.pc.δ / 8 ≤ minProbMass (p.pc.M3 s) := fun s ↦ by
    rw [minProbMass_def, Finset.le_inf'_iff]; intro x _
    linarith [p.pc.hM3_low s x, p.pc.hδ_pos]
  have hLh_nn : 0 ≤ p.L_h := by rw [p.hLh_eq]; positivity [delta1_pos p]
  dsimp only [blockCostRate]
  rw [← Finset.sum_sub_distrib]
  calc |∑ x : S, (probMass (fstProb (p.sub.blockBeta j)) x * blockStepKL p j x (p.pc.M3 s₁) -
          probMass (fstProb (p.sub.blockBeta j)) x * blockStepKL p j x (p.pc.M3 s₂))|
      ≤ ∑ x : S, probMass (fstProb (p.sub.blockBeta j)) x *
          |blockStepKL p j x (p.pc.M3 s₁) - blockStepKL p j x (p.pc.M3 s₂)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (probMass_nonneg _ x)])
    _ ≤ ∑ x : S, probMass (fstProb (p.sub.blockBeta j)) x *
          (p.L_h * l1Dist (p.pc.M3 s₁) (p.pc.M3 s₂)) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (blockStepKL_lip p hAff j x (hmin s₁) (hmin s₂)) (probMass_nonneg _ x)
    _ = p.L_h * l1Dist (p.pc.M3 s₁) (p.pc.M3 s₂) := by
        rw [← Finset.sum_mul, sum_probMass, one_mul]
    _ ≤ p.L_h * (2 * |s₁ - s₂|) :=
        mul_le_mul_of_nonneg_left (p.pc.hM3_lip s₁ hs₁ s₂ hs₂) hLh_nn
    _ = 2 * p.L_h * |s₁ - s₂| := by ring

theorem continuousOn_blockCostRate (hAff : IsKernelAffine G) (j : Fin (p.sub.lMax + 1)) :
    ContinuousOn (blockCostRate p j) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε' hε'
  have hLh_nn : 0 ≤ p.L_h := by rw [p.hLh_eq]; positivity [delta1_pos p]
  refine ⟨ε' / (2 * p.L_h + 1), by positivity, fun t ht hst ↦ ?_⟩
  rw [Real.dist_eq] at hst ⊢
  calc |blockCostRate p j t - blockCostRate p j s|
      ≤ 2 * p.L_h * |t - s| := blockCostRate_lip p hAff j ht hs
    _ ≤ (2 * p.L_h + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (2 * p.L_h + 1) * (ε' / (2 * p.L_h + 1)) :=
        mul_lt_mul_of_pos_left hst (by positivity)
    _ = ε' := mul_div_cancel₀ _ (by positivity)

theorem blockCostRate_eq_eta3_klDiv (j : Fin (p.sub.lMax + 1)) {s : ℝ}
    (hs : s ∈ Set.Ico ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j)) :
    blockCostRate p j s =
      (klDiv (p.pc.η3 s : Measure (S × S))
        (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) : Measure (S × S))).toReal :=
  by
  have hη : p.pc.η3 s = p.sub.blockBeta j := p.sub.eta3_const_subblock j hs
  rw [hη, klDiv_semiDirectProb_eq_sum_disintegrateRow]
  have hrow_eq : ∀ x : S, disintegrateRow (p.sub.blockBeta j) x =
      kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) x := fun x ↦
    ext_probMass fun y ↦ by
      rw [probMass_kernelRowProb]; exact (disintegrateMatrix_apply (p.sub.blockBeta j) x y).symm
  have hmin : p.pc.δ / 8 ≤ minProbMass (p.pc.M3 s) := by
    rw [minProbMass_def, Finset.le_inf'_iff]; intro x _
    linarith [p.pc.hM3_low s x, p.pc.hδ_pos]
  have hfin : ∀ x : S,
      klDiv (disintegrateRow (p.sub.blockBeta j) x : Measure S)
        (kernelRowProb (G (p.pc.M3 s)) (hG _) x : Measure S) ≠ ∞ := fun x ↦ by
    rw [hrow_eq x]
    have hδ₁ : p.pc.δ₀_A * (p.pc.δ / 8) = p.δ₁ := by rw [p.hδ₁_eq]; ring
    have hkl := klDiv_kernelRowProb_le_of_minProbMass p (p.sub.isStochasticMatrix_blockTrans j)
      (p.sub.blockTrans_eq_zero_iff j) (div_pos p.pc.hδ_pos (by positivity))
      (hδ₁.le.trans (delta1_le_one p)) hmin x
    exact (lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne
  rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (probMass_nonneg _ x), hrow_eq x]; rfl

theorem sum_block_integrals_eq_Icc_T (hAff : IsKernelAffine G) :
    (∑ j : Fin (p.sub.lMax + 1),
        ∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j),
          Real.exp s * blockCostRate p j s) =
      ∫ s in Set.Icc (0 : ℝ) p.pc.T, Real.exp s *
        (klDiv (p.pc.η3 s : Measure (S × S))
          (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) : Measure (S × S))).toReal :=
  by
  let φ : ℝ → ℝ := fun s ↦ Real.exp s *
    (klDiv (p.pc.η3 s : Measure (S × S))
      (semiDirectProb (fstProb (p.pc.η3 s)) (G (p.pc.M3 s)) (hG _) : Measure (S × S))).toReal
  have hpiece : ∀ j : Fin (p.sub.lMax + 1),
      (∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j), Real.exp s * blockCostRate p j s) =
        ∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd j), φ s := fun j ↦ by
    have hle : (j.1 : ℝ) * p.sub.cSub ≤ p.sub.blockEnd j := by
      rw [blockEnd_eq_ite_cost]; split_ifs with hj
      · linarith [p.sub.cSub_pos]
      · have hj_eq : j.1 = p.sub.lMax := by omega
        rw [hj_eq]; linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hle]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (p.sub.blockEnd j))] with s hs hmem
    have hs_ico : s ∈ Set.Ico ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) :=
      ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩
    dsimp only [φ]; rw [blockCostRate_eq_eta3_klDiv p j hs_ico]
  have hint_j : ∀ j : Fin (p.sub.lMax + 1),
      IntervalIntegrable φ volume ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) := fun j ↦ by
    have hle : (j.1 : ℝ) * p.sub.cSub ≤ p.sub.blockEnd j := by
      rw [blockEnd_eq_ite_cost]; split_ifs with hj
      · linarith [p.sub.cSub_pos]
      · have hj_eq : j.1 = p.sub.lMax := by omega
        rw [hj_eq]; linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
    have hcont : ContinuousOn (fun s ↦ Real.exp s * blockCostRate p j s)
        (Set.Icc ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j)) :=
      Real.continuous_exp.continuousOn.mul ((continuousOn_blockCostRate p hAff j).mono
        fun s hs ↦ (mul_nonneg (Nat.cast_nonneg _) p.sub.cSub_pos.le).trans hs.1)
    refine (hcont.intervalIntegrable_of_Icc hle).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hle]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (p.sub.blockEnd j))] with s hs hmem
    have hs_ico : s ∈ Set.Ico ((j.1 : ℝ) * p.sub.cSub) (p.sub.blockEnd j) :=
      ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩
    dsimp only [φ]; rw [blockCostRate_eq_eta3_klDiv p j hs_ico]
  simp_rw [hpiece]
  have htele : ∀ r : ℕ, (hr : r ≤ p.sub.lMax) →
      (∑ j : Fin (r + 1),
        ∫ s in ((j.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd ⟨j.1, by omega⟩), φ s) =
      ∫ s in (0 : ℝ)..(p.sub.blockEnd ⟨r, by omega⟩), φ s ∧
        IntervalIntegrable φ volume 0 (p.sub.blockEnd ⟨r, by omega⟩) := by
    intro r; induction r with
    | zero =>
      intro _; rw [Fin.sum_univ_one]
      refine ⟨by simp only [Fin.val_zero, Nat.cast_zero, zero_mul], ?_⟩
      have h0 := hint_j ⟨0, Nat.succ_pos _⟩
      rwa [Nat.cast_zero, zero_mul] at h0
    | succ r ih =>
      intro hr
      obtain ⟨hsum_prev, hint_prev⟩ := ih (Nat.le_of_succ_le hr)
      have hbend_prev : p.sub.blockEnd ⟨r, by omega⟩ = ((r + 1 : ℕ) : ℝ) * p.sub.cSub := by
        rw [blockEnd_eq_ite_cost,
          ite_eq_left_iff.mpr fun h ↦ absurd (show r < p.sub.lMax by omega) h]
        push_cast; ring
      have hint_curr : IntervalIntegrable φ volume (((r + 1 : ℕ) : ℝ) * p.sub.cSub)
          (p.sub.blockEnd ⟨r + 1, by omega⟩) := hint_j ⟨r + 1, by omega⟩
      rw [Fin.sum_univ_castSucc]
      change (∑ x : Fin (r + 1),
          ∫ s in ((x.1 : ℝ) * p.sub.cSub)..(p.sub.blockEnd ⟨x.1, by omega⟩), φ s) +
        (∫ s in (((r + 1 : ℕ) : ℝ) * p.sub.cSub)..(p.sub.blockEnd ⟨r + 1, by omega⟩), φ s) = _ ∧ _
      rw [hsum_prev, hbend_prev]
      rw [hbend_prev] at hint_prev
      exact ⟨intervalIntegral.integral_add_adjacent_intervals hint_prev hint_curr,
        hint_prev.trans hint_curr⟩
  have hfull := (htele p.sub.lMax le_rfl).1
  have hbend_last : p.sub.blockEnd ⟨p.sub.lMax, Nat.lt_succ_self _⟩ = p.pc.T := by
    rw [blockEnd_eq_ite_cost]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
  rw [hbend_last, intervalIntegral.integral_of_le (by linarith [p.pc.hT_ge1]),
    ← integral_Icc_eq_integral_Ioc] at hfull
  exact hfull

end StepCostHelpers

end Papers.arxiv_2304_01384
