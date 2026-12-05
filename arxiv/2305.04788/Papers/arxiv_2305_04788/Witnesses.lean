module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04788.Defs
public import Papers.arxiv_2305_04788.Preliminaries
public import Papers.arxiv_2305_04788.Phase1
public import Papers.arxiv_2305_04788.EF1Surplus
public import Papers.arxiv_2305_04788.ThreeAgentsTEFX
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witnesses for `Papers.arxiv_2305_04788`

This module provides unconditional, concrete, non-degenerate intended-domain witnesses showing
that the joint hypotheses of the paper's core structures and headline theorems are simultaneously
satisfiable on nontrivial multi-agent, multi-chore instances with heterogeneous positive additive
disutilities.
-/

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible

public section

private lemma two_three_mpb_and_het (d : AdditiveValuation 2 3 ℝ) {p : Fin 3 → ℝ}
    (hp : ∀ c, 0 < p c) (hpos : ∀ i c, 0 < d.weight i c)
    (hne : d.weight 0 0 ≠ d.weight 1 0)
    (hle : ∀ i c, p c ≤ d.weight i c) (hex : ∀ i, ∃ c, d.weight i c = p c) :
    (∀ i c, 0 < d.weight i c) ∧ d.weight 0 ≠ d.weight 1 ∧
      ∀ i : Fin 2, mpb (by decide : 0 < 3) d p i = 1 := by
  refine ⟨hpos, fun h ↦ hne (congrFun h 0), fun i ↦ ?_⟩
  apply mpb_eq_of_le_of_exists (by decide : 0 < 3) d p i
  · intro c
    rw [le_painPerBuck_iff d (hp c), one_mul]
    exact hle i c
  · obtain ⟨c, hc⟩ := hex i
    exact ⟨c, (painPerBuck_eq_iff d (hp c).ne').mpr (by linarith)⟩

/-- Concrete non-degenerate `2`-agent, `3`-chore heterogeneous positive Fisher market with a
genuinely fractional Fisher equilibrium (`x 0 2 = x 1 2 = 1 / 2`) witnessing the joint hypotheses
of Proposition 1 (`fisherEquilibrium_isChoreFPO`, `fisherEquilibrium_isChoreFPO_of_pos`). -/
theorem witness_fisherEquilibrium_fPO :
    ∃ (F : ChoreFisherMarket 2 3) (x : Fin 2 → Fin 3 → ℝ) (p : Fin 3 → ℝ),
      (∀ i c, 0 < F.disutility.weight i c) ∧
      F.disutility.weight 0 ≠ F.disutility.weight 1 ∧
      IsFisherEquilibrium (by decide : 0 < 3) F x p ∧
      (∀ i, 0 < mpb (by decide : 0 < 3) F.disutility p i) ∧
      IsChoreFPO F.disutility x := by
  have hm : 0 < 3 := by decide
  let d : AdditiveValuation 2 3 ℝ :=
    { weight := ![![1, 2, 1], ![2, 1, 1]]
      weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num }
  let F : ChoreFisherMarket 2 3 :=
    { disutility := d
      liability := ![3 / 2, 3 / 2]
      liability_pos := fun i ↦ by fin_cases i <;> norm_num }
  let p : Fin 3 → ℝ := ![1, 1, 1]
  have hp : ∀ c : Fin 3, 0 < p c := fun c ↦ by fin_cases c <;> norm_num [p]
  let x : Fin 2 → Fin 3 → ℝ := ![![1, 0, 1 / 2], ![0, 1, 1 / 2]]
  obtain ⟨hpos, hhet, hmpb⟩ := two_three_mpb_and_het d hp
    (fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [d]) (by norm_num [d])
    (fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [d, p])
    (fun i ↦ ⟨2, by fin_cases i <;> norm_num [d, p]⟩)
  have heq : IsFisherEquilibrium hm F x p := by
    refine ⟨hp, ?_, ?_, ?_⟩
    · refine ⟨fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [x],
        fun c ↦ by fin_cases c <;> norm_num [x, Fin.sum_univ_two]⟩
    · intro i
      rw [income_fin_three]
      fin_cases i <;> norm_num [x, p, F]
    · intro i c hc
      rw [hmpb i, painPerBuck_eq_iff F.disutility (hp c).ne']
      fin_cases i <;> fin_cases c
      all_goals first | (norm_num [x] at hc; done) | norm_num [F, d, p]
  exact ⟨F, x, p, hpos, hhet, heq, fun i ↦ by rw [hmpb i]; norm_num,
    fisherEquilibrium_isChoreFPO_of_pos hm heq hpos⟩

/-- Concrete non-degenerate `2`-agent, `3`-chore heterogeneous integral Fisher equilibrium that is
`pEF1`, jointly witnessing the hypotheses of Proposition 2
(`isChoreEF1_of_isPEF1_of_fisherEquilibrium`). -/
theorem witness_pef1_fisherEquilibrium :
    ∃ (F : ChoreFisherMarket 2 3) (A : BundleAllocation 2 3) (p : Fin 3 → ℝ),
      A.IsComplete ∧
      (∀ i c, 0 < F.disutility.weight i c) ∧
      F.disutility.weight 0 ≠ F.disutility.weight 1 ∧
      IsPEF1 p A ∧
      IsFisherEquilibrium (by decide : 0 < 3) F (integralToFractional A) p ∧
      IsChoreEF1 F.disutility A := by
  have hm : 0 < 3 := by decide
  let d : AdditiveValuation 2 3 ℝ :=
    { weight := ![![1, 4, 1], ![4, 2, 4]]
      weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num }
  let F : ChoreFisherMarket 2 3 :=
    { disutility := d
      liability := ![2, 2]
      liability_pos := fun i ↦ by fin_cases i <;> norm_num }
  let p : Fin 3 → ℝ := ![1, 2, 1]
  have hp : ∀ c : Fin 3, 0 < p c := fun c ↦ by fin_cases c <;> norm_num [p]
  let assign : Fin 3 → Fin 2 := ![0, 1, 0]
  let A : BundleAllocation 2 3 := BundleAllocation.ofAssignment assign
  have hcomp : A.IsComplete := BundleAllocation.isComplete_ofAssignment assign
  have hA0 : A.bundle 0 = {0, 2} := by
    ext c; rw [BundleAllocation.mem_ofAssignment]; fin_cases c <;> decide
  have hA1 : A.bundle 1 = {1} := by
    ext c; rw [BundleAllocation.mem_ofAssignment]; fin_cases c <;> decide
  have hpay0 : bundlePayment p (A.bundle 0) = 2 := by
    rw [hA0, bundlePayment_pair p (by decide : (0 : Fin 3) ≠ 2)]; norm_num [p]
  have hpay1 : bundlePayment p (A.bundle 1) = 2 := by
    rw [hA1, bundlePayment_singleton]; norm_num [p]
  obtain ⟨hpos, hhet, hmpb⟩ := two_three_mpb_and_het d hp
    (fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [d]) (by norm_num [d])
    (fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [d, p])
    (fun i ↦ by
      fin_cases i
      · exact ⟨0, by norm_num [d, p]⟩
      · exact ⟨1, by norm_num [d, p]⟩)
  have heq : IsFisherEquilibrium hm F (integralToFractional A) p := by
    refine ⟨hp, isFractionalAllocation_integralToFractional hcomp, ?_, ?_⟩
    · intro i
      rw [income_integralToFractional]
      fin_cases i
      · change bundlePayment p (A.bundle 0) = F.liability 0
        rw [hpay0]; norm_num [F]
      · change bundlePayment p (A.bundle 1) = F.liability 1
        rw [hpay1]; norm_num [F]
    · intro i c hc
      have hmem : c ∈ A.bundle i := integralToFractional_pos_iff.mp hc
      rw [hmpb i, painPerBuck_eq_iff F.disutility (hp c).ne']
      fin_cases i
      · change c ∈ A.bundle 0 at hmem
        rw [hA0] at hmem
        rcases Finset.mem_insert.mp hmem with rfl | hc2
        · norm_num [F, d, p]
        · rw [Finset.mem_singleton.mp hc2]; norm_num [F, d, p]
      · change c ∈ A.bundle 1 at hmem
        rw [hA1] at hmem
        rw [Finset.mem_singleton.mp hmem]; norm_num [F, d, p]
  have hpef1 : IsPEF1 p A := by
    intro i j
    right
    have her0 : (A.bundle 0).erase 0 = {2} := by rw [hA0]; decide
    have her1 : (A.bundle 1).erase 1 = ∅ := by rw [hA1]; decide
    fin_cases i
    · refine ⟨0, by change (0 : Fin 3) ∈ A.bundle 0; rw [hA0]; decide, ?_⟩
      change bundlePayment p ((A.bundle 0).erase 0) ≤ bundlePayment p (A.bundle j)
      rw [her0, bundlePayment_singleton]
      fin_cases j
      · change p 2 ≤ bundlePayment p (A.bundle 0); rw [hpay0]; norm_num [p]
      · change p 2 ≤ bundlePayment p (A.bundle 1); rw [hpay1]; norm_num [p]
    · refine ⟨1, by change (1 : Fin 3) ∈ A.bundle 1; rw [hA1]; decide, ?_⟩
      change bundlePayment p ((A.bundle 1).erase 1) ≤ bundlePayment p (A.bundle j)
      rw [her1, bundlePayment_empty]
      fin_cases j
      · change 0 ≤ bundlePayment p (A.bundle 0); rw [hpay0]; norm_num
      · change 0 ≤ bundlePayment p (A.bundle 1); rw [hpay1]; norm_num
  exact ⟨F, A, p, hcomp, hpos, hhet, hpef1, heq,
    isChoreEF1_of_isPEF1_of_fisherEquilibrium hm hpef1 heq⟩

/-- Concrete non-degenerate `2`-agent, `3`-chore heterogeneous positive `(1 - ε)`-CEEI with
`ε = surplusEps 2 3 = 1 / 30` witnessing the joint hypotheses of Algorithm 1
(`fairAndEfficient_of_approxCEEI`) and producing a verified `EF1` + `fPO` `SurplusAllocation`. -/
theorem witness_approxCEEI_and_surplusAlloc :
    ∃ (d : AdditiveValuation 2 3 ℝ) (x : Fin 2 → Fin 3 → ℝ) (p : Fin 3 → ℝ),
      (∀ i c, 0 < d.weight i c) ∧
      d.weight 0 ≠ d.weight 1 ∧
      IsApproxCEEI (by decide : 0 < 3) d (surplusEps 2 3) x p ∧
      ∃ S : SurplusAllocation 2 3,
        S.surplus ≤ 1 ∧
        IsChoreEF1 (S.expandedValuation d) S.alloc ∧
        IsChoreFPO (S.expandedValuation d) (integralToFractional S.alloc) := by
  have hn : 0 < 2 := by decide
  have hm : 0 < 3 := by decide
  have hε_val : surplusEps 2 3 = 1 / 30 := by
    have hmul := surplusEps_mul_five_nm hn hm
    norm_num at hmul
    linarith
  let d : AdditiveValuation 2 3 ℝ :=
    { weight := ![![2 / 3, 4 / 3, 2 / 3], ![4 / 3, 2 / 3, 2 / 3]]
      weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num }
  let p : Fin 3 → ℝ := ![2 / 3, 2 / 3, 2 / 3]
  have hp : ∀ c : Fin 3, 0 < p c := fun c ↦ by fin_cases c <;> norm_num [p]
  let x : Fin 2 → Fin 3 → ℝ := ![![1, 0, 1 / 2], ![0, 1, 1 / 2]]
  obtain ⟨hpos, hhet, hmpb⟩ := two_three_mpb_and_het d hp
    (fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [d]) (by norm_num [d])
    (fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [d, p])
    (fun i ↦ ⟨2, by fin_cases i <;> norm_num [d, p]⟩)
  have hceei : IsApproxCEEI hm d (surplusEps 2 3) x p := by
    refine ⟨(surplusEps_pos hn hm).le,
      (surplusEps_le_one_fifth hn hm).trans (by norm_num), hp, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i c ↦ by fin_cases i <;> fin_cases c <;> norm_num [x],
        fun c ↦ by fin_cases c <;> norm_num [x, Fin.sum_univ_two]⟩
    · intro i
      rw [income_fin_three, hε_val]
      fin_cases i <;> norm_num [x, p]
    · intro i
      rw [income_fin_three, hε_val]
      fin_cases i <;> norm_num [x, p]
    · intro i c hc
      rw [hmpb i, painPerBuck_eq_iff d (hp c).ne']
      fin_cases i <;> fin_cases c
      all_goals first | (norm_num [x] at hc; done) | norm_num [d, p]
  exact ⟨d, x, p, hpos, hhet, hceei,
    fairAndEfficient_of_approxCEEI hn hm hpos le_rfl hceei⟩

/-- Concrete non-degenerate `3`-agent, `4`-chore heterogeneous strictly positive instance that is
also non-degenerate (`IsNonDegenerate`), witnessing Theorem 2
(`exists_proportional_or_tEFX_three_agents`, `three_agents_per_agent_prop_or_tEFX`),
Theorem 1 (`exists_ef1_fpo_with_surplus`), and Appendix A (`IsNonDegenerate`). -/
theorem witness_nonDegenerate_three_agents :
    ∃ d : AdditiveValuation 3 4 ℝ,
      (∀ i c, 0 < d.weight i c) ∧
      d.weight 0 ≠ d.weight 1 ∧
      d.weight 1 ≠ d.weight 2 ∧
      IsNonDegenerate d ∧
      (∃ A : BundleAllocation 3 4, A.IsComplete ∧
        (IsChoreProportional d A ∨ IsChoreTEFX d A)) := by
  let d : AdditiveValuation 3 4 ℝ :=
    { weight := fun i c ↦ ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (c.val + 1)
      weight_nonneg := fun i c ↦ by positivity }
  have hpos : ∀ i c, 0 < d.weight i c := fun i c ↦ by dsimp only [d]; positivity
  have h01 : d.weight 0 ≠ d.weight 1 := fun h ↦ by have h0 := congrFun h 0; norm_num [d] at h0
  have h12 : d.weight 1 ≠ d.weight 2 := fun h ↦ by have h0 := congrFun h 0; norm_num [d] at h0
  have hnd : IsNonDegenerate d := by
    intro i S T hne heq
    have hfactor : ∀ U : Finset (Fin 4),
        d.bundleVal i U = ((i.val + 1 : ℕ) : ℝ) * ∑ c ∈ U, (2 : ℝ) ^ (c.val + 1) := fun U ↦ by
      simp only [AdditiveValuation.bundleVal, d, Finset.mul_sum]
    rw [hfactor S, hfactor T] at heq
    have hi_ne : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum : ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) = ∑ c ∈ T, (2 : ℝ) ^ (c.val + 1) :=
      mul_left_cancel₀ hi_ne heq
    have hsum_nat : ∑ c ∈ S, 2 ^ (c.val + 1) = ∑ c ∈ T, 2 ^ (c.val + 1) := by
      exact_mod_cast hsum
    have hsym_ne : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hne (symmDiff_eq_bot.mp hempty)
    let cMax : Fin 4 := (symmDiff S T).max' hsym_ne
    have hcMax_mem : cMax ∈ symmDiff S T := Finset.max'_mem _ hsym_ne
    have hlow : ∀ U : Finset (Fin 4), (∀ c ∈ U, c < cMax) →
        ∑ c ∈ U, 2 ^ (c.val + 1) < 2 ^ (cMax.val + 1) := by
      intro U hU
      have hsub : U ⊆ Finset.univ.filter fun c : Fin 4 ↦ c.val < cMax.val := fun c hc ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, hU c hc⟩
      have h1 : ∑ c ∈ U, 2 ^ (c.val + 1) ≤
          ∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ c.val < cMax.val), 2 ^ (c.val + 1) :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∀ k : Fin 4,
          ∑ c ∈ Finset.univ.filter (fun c : Fin 4 ↦ c.val < k.val), 2 ^ (c.val + 1) <
            2 ^ (k.val + 1) := by decide
      have h2' := h2 cMax
      omega
    have hdiff : ∑ c ∈ S \ T, 2 ^ (c.val + 1) = ∑ c ∈ T \ S, 2 ^ (c.val + 1) := by
      have h1 := Finset.sum_sdiff (f := fun c : Fin 4 ↦ 2 ^ (c.val + 1))
        (Finset.inter_subset_left (s₁ := S) (s₂ := T))
      have h2 := Finset.sum_sdiff (f := fun c : Fin 4 ↦ 2 ^ (c.val + 1))
        (Finset.inter_subset_right (s₁ := S) (s₂ := T))
      rw [Finset.sdiff_inter_self_left] at h1
      rw [Finset.sdiff_inter_self_right] at h2
      omega
    rcases Finset.mem_symmDiff.mp hcMax_mem with ⟨hS, hT⟩ | ⟨hT, hS⟩
    · have hge : 2 ^ (cMax.val + 1) ≤ ∑ c ∈ S \ T, 2 ^ (c.val + 1) :=
        Finset.single_le_sum (f := fun c : Fin 4 ↦ 2 ^ (c.val + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hS, hT⟩)
      have hlt : ∑ c ∈ T \ S, 2 ^ (c.val + 1) < 2 ^ (cMax.val + 1) := by
        refine hlow (T \ S) fun c hc ↦ ?_
        have hm := Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hc))
        have hle := Finset.le_max' (symmDiff S T) c hm
        have hne_c : c ≠ cMax := fun h ↦ hT (h ▸ (Finset.mem_sdiff.mp hc).1)
        exact lt_of_le_of_ne hle hne_c
      omega
    · have hge : 2 ^ (cMax.val + 1) ≤ ∑ c ∈ T \ S, 2 ^ (c.val + 1) :=
        Finset.single_le_sum (f := fun c : Fin 4 ↦ 2 ^ (c.val + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hT, hS⟩)
      have hlt : ∑ c ∈ S \ T, 2 ^ (c.val + 1) < 2 ^ (cMax.val + 1) := by
        refine hlow (S \ T) fun c hc ↦ ?_
        have hm := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hc))
        have hle := Finset.le_max' (symmDiff S T) c hm
        have hne_c : c ≠ cMax := fun h ↦ hS (h ▸ (Finset.mem_sdiff.mp hc).1)
        exact lt_of_le_of_ne hle hne_c
      omega
  exact ⟨d, hpos, h01, h12, hnd, exists_proportional_or_tEFX_three_agents d⟩

end

end Papers.arxiv_2305_04788
