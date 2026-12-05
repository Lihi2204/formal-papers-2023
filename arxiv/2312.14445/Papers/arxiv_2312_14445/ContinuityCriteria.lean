module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Bender, S. E. Ferrando, K. Gajewski, A.
   L. Gonzalez, "Superhedging Supermartingales", arXiv:2312.14445,
   https://arxiv.org/abs/2312.14445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14445.Conditions

/-!
# Continuity-from-Below Criteria and Trajectorial Completion Stability

This module establishes the general and trajectorially complete sufficient criteria for continuity
from below `(L_{(S, j)})`, Assumption `(L)`-a.e., and structural hypothesis `(H.1)` from Section 7
and Appendix C of Bender–Ferrando–Gajewski–Gonzalez (*Superhedging Supermartingales*,
`arXiv:2312.14445`), together with invariance of node classifications under trajectorial
completion. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14445.isGoodNode_iff_exists_notMem_arbNodeSet`,
  `Papers.arxiv_2312_14445.not_isGoodNode_of_typeII`,
  `Papers.arxiv_2312_14445.isGoodNode_congr`,
  `Papers.arxiv_2312_14445.exists_good_zero_step_of_flat_or_typeI`: fundamental properties of
  good and bad nodes relative to the arbitrage path set `N(S, j)`.
* `Papers.arxiv_2312_14445.theorem_proofOfL`: under hypotheses `(H.4)` and `(H.5)`, continuity
  from below `(L_{(S, j)})` holds at `(S, j)` if and only if `(S, j)` is a good node.
* `Papers.arxiv_2312_14445.cor_L_ae_of_H4_H5`: under `(H.4)`, `(H.5)`, and goodness of the
  initial node `(S0, 0)`, Assumption `(L)`-a.e. holds.
* `Papers.arxiv_2312_14445.theorem_L`: under trajectorial completeness and `(H.2)`, Assumption
  `(L)`-a.e. holds and `(L_{(S, j)})` fails precisely at type II arbitrage nodes.
* `Papers.arxiv_2312_14445.cor_L`: under trajectorial completeness and `(H.3)`, both Assumption
  `(L)`-a.e. and hypothesis `(H.1)` hold.
* `Papers.arxiv_2312_14445.isUpDownNode_trajCompletion_iff`,
  `Papers.arxiv_2312_14445.isFlatNode_trajCompletion_iff`,
  `Papers.arxiv_2312_14445.isArbitrageNode_trajCompletion_iff`,
  `Papers.arxiv_2312_14445.isTypeIArbitrageNode_trajCompletion_iff`,
  `Papers.arxiv_2312_14445.isTypeIIArbitrageNode_trajCompletion_iff`: trajectorial completion
  preserves node types.

## Source correspondence

Reference: `main.tex` (`arXiv:2312.14445`).

* Section 7 prose on trajectorial completion preserving node types:
  `isUpDownNode_trajCompletion_iff`, `isFlatNode_trajCompletion_iff`,
  `isArbitrageNode_trajCompletion_iff`, `isTypeIArbitrageNode_trajCompletion_iff`,
  `isTypeIIArbitrageNode_trajCompletion_iff`.
* `\label{thm:L}`: `theorem_L`.
* `\label{cor:L}`: `cor_L`.
* `\label{proofOfL}`: `theorem_proofOfL`.
* `\label{cor:L-a.e.}`: `cor_L_ae_of_H4_H5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14445

open PaperLib.ProbabilityTheory.Superhedging Filter Set
open scoped BigOperators

/-! ### Good and bad node helpers -/

/-- A node `(S, j)` is good if and only if its conditional space contains a trajectory outside
the arbitrage path set `arbNodeSet 𝒮 S j`. -/
lemma isGoodNode_iff_exists_notMem_arbNodeSet {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} :
    IsGoodNode 𝒮 S j ↔ ∃ T ∈ condSpace 𝒮 S j, T ∉ arbNodeSet 𝒮 S j := by
  rw [isGoodNode_def]
  have hsub : arbNodeSet 𝒮 S j ⊆ condSpace 𝒮 S j := by
    rw [arbNodeSet_def]
    exact Set.inter_subset_right
  constructor
  · intro hne
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm h hsub)
  · rintro ⟨T, hT, hna⟩ hEq
    exact hna (hEq ▸ hT)

/-- Every type II arbitrage node is bad (not good). -/
lemma not_isGoodNode_of_typeII {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hII : IsTypeIIArbitrageNode 𝒮 S j) : ¬ IsGoodNode 𝒮 S j := by
  rw [isGoodNode_iff_exists_notMem_arbNodeSet]
  rintro ⟨T, hT, hna⟩
  apply hna
  rw [arbNodeSet_def]
  refine ⟨?_, hT⟩
  rw [arbTailSet_def, Set.mem_iUnion₂]
  exact ⟨j, le_rfl, condSpace_subset_arbStepSet_of_typeII hII hT⟩

/-- Goodness of a node depends only on its conditional trajectory space. -/
lemma isGoodNode_congr {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) :
    IsGoodNode 𝒮 T j ↔ IsGoodNode 𝒮 S j := by
  have hEq : condSpace 𝒮 T j = condSpace 𝒮 S j := condSpace_eq_of_mem hT
  rw [isGoodNode_def, isGoodNode_def, arbNodeSet_def, arbNodeSet_def, hEq]

/-- Any zero-increment continuation from a good flat or type I arbitrage node remains good at the
next time step. -/
lemma isGoodNode_succ_of_delta_eq_zero {𝒮 : TrajectorySpace} {S S' : ℕ → ℝ} {n : ℕ}
    (hgood : IsGoodNode 𝒮 S n)
    (hft : IsFlatNode 𝒮 S n ∨ IsTypeIArbitrageNode 𝒮 S n)
    (hS' : S' ∈ condSpace 𝒮 S n) (hd : delta S' n = 0) :
    IsGoodNode 𝒮 S' (n + 1) := by
  rw [isGoodNode_iff_exists_notMem_arbNodeSet] at hgood ⊢
  obtain ⟨T, hT, hna⟩ := hgood
  have hdelta_T : delta T n = 0 := by
    rcases hft with hfl | hI
    · rw [isFlatNode_def] at hfl
      exact hfl.2 T hT
    · by_contra hne
      apply hna
      rw [arbNodeSet_def]
      refine ⟨?_, hT⟩
      rw [arbTailSet_def, Set.mem_iUnion₂]
      refine ⟨n, le_rfl, ?_⟩
      rw [arbStepSet_def]
      rw [isTypeIArbitrageNode_def] at hI
      have hS_mem : S ∈ 𝒮 := (isArbitrageNode_def 𝒮 S n).mp hI.1 |>.1
      exact ⟨hT.1, (isArbitrageNode_congr hT hS_mem).mpr hI.1, hne⟩
  have hT_cond : T ∈ condSpace 𝒮 S' (n + 1) := by
    refine ⟨hT.1, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hle : i ≤ n := Nat.lt_succ_iff.mp hlt
      exact (hT.2 i hle).trans (hS'.2 i hle).symm
    · have hTn : T (n + 1) = T n := sub_eq_zero.mp (delta_def T n ▸ hdelta_T)
      have hS'n : S' (n + 1) = S' n := sub_eq_zero.mp (delta_def S' n ▸ hd)
      rw [hTn, hS'n, hT.2 n le_rfl, hS'.2 n le_rfl]
  refine ⟨T, hT_cond, fun hmem ↦ hna ?_⟩
  rw [arbNodeSet_def] at hmem ⊢
  refine ⟨?_, hT⟩
  have htail := hmem.1
  rw [arbTailSet_def, Set.mem_iUnion₂] at htail ⊢
  obtain ⟨k, hk, hstep⟩ := htail
  exact ⟨k, (Nat.le_succ n).trans hk, hstep⟩

/-- From any good flat or type I arbitrage node `(S, n)`, there exists a continuation
`S' ∈ condSpace 𝒮 S n` with zero increment at step `n` such that `(S', n + 1)` is good. -/
lemma exists_good_zero_step_of_flat_or_typeI {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {n : ℕ}
    (hgood : IsGoodNode 𝒮 S n)
    (hft : IsFlatNode 𝒮 S n ∨ IsTypeIArbitrageNode 𝒮 S n) :
    ∃ S' ∈ condSpace 𝒮 S n, delta S' n = 0 ∧ IsGoodNode 𝒮 S' (n + 1) := by
  have hex : ∃ S' ∈ condSpace 𝒮 S n, delta S' n = 0 := by
    rcases hft with hfl | hI
    · rw [isFlatNode_def] at hfl
      exact ⟨S, self_mem_condSpace hfl.1 n, hfl.2 S (self_mem_condSpace hfl.1 n)⟩
    · rw [isTypeIArbitrageNode_def] at hI
      exact hI.2
  obtain ⟨S', hS', hd⟩ := hex
  exact ⟨S', hS', hd, isGoodNode_succ_of_delta_eq_zero hgood hft hS' hd⟩

/-! ### Private auxiliary lemmas for general continuity from below -/

private lemma sum_Ico_half_pow_le_one (j n : ℕ) :
    ∑ i ∈ Finset.Ico j n, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
  have hrange : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsub : Finset.Ico j n ⊆ Finset.range n := fun i hi ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc
    ∑ i ∈ Finset.Ico j n, (1 / 2 : ℝ) ^ (i + 1)
        ≤ ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 1 - (1 / 2 : ℝ) ^ n := hrange n
    _ ≤ 1 := by
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith

private lemma portfolioVal_truncate_eq_of_max_le (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ)
    {j nf n : ℕ} (hn : max j nf ≤ n) (T : ℕ → ℝ) :
    portfolioVal V0 (fun i U ↦ if i < nf then H0 i U else 0) j n T =
      portfolioVal V0 H0 j nf T := by
  by_cases hjn : j ≤ nf
  · have hfn : nf ≤ n := le_trans (le_max_right j nf) hn
    rw [portfolioVal_split V0 _ hjn hfn T, portfolioVal_def, portfolioVal_def, portfolioVal_def]
    have h1 : ∑ i ∈ Finset.Ico j nf, (if i < nf then H0 i T else 0) * delta T i =
        ∑ i ∈ Finset.Ico j nf, H0 i T * delta T i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_Ico.mp hi).2]
    have h2 : ∑ i ∈ Finset.Ico nf n, (if i < nf then H0 i T else 0) * delta T i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hi).1]
    rw [h1, h2, add_zero]
  · have hfj : nf ≤ j := le_of_not_ge hjn
    rw [portfolioVal_of_le V0 H0 hfj T, portfolioVal_def]
    have hzero : ∑ i ∈ Finset.Ico j n, (if i < nf then H0 i T else 0) * delta T i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [not_lt.mpr (hfj.trans (Finset.mem_Ico.mp hi).1)]
    rw [hzero, add_zero]

private lemma not_propertyL_of_bad {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hbad : ¬ IsGoodNode 𝒮 S j) : ¬ PropertyL 𝒮 S j := by
  intro hL
  have hEq : condSpace 𝒮 S j = arbNodeSet 𝒮 S j := by
    rw [isGoodNode_def, not_ne_iff] at hbad
    exact hbad
  have hnull : overlineI 𝒮 j (indicatorEReal (arbNodeSet 𝒮 S j)) S = 0 := by
    have h := isCondNullSet_arbNodeSet 𝒮 S j
    rw [isCondNullSet_def, condNorm_indicatorEReal] at h
    exact h
  have hI_le : overlineI 𝒮 j (fun _ ↦ (1 : EReal)) S ≤ 0 := by
    rw [← hnull]
    refine overlineI_mono_on_condSpace fun T hT ↦ ?_
    rw [hEq] at hT
    rw [indicatorEReal_of_mem hT]
  have h1_le : (1 : EReal) ≤ overlineI 𝒮 j (fun _ ↦ (1 : EReal)) S := by
    rw [overlineI_def]
    refine le_sInf ?_
    rintro c ⟨V, H, hnp, hcov, rfl⟩
    have hcov' : ∀ T ∈ condSpace 𝒮 S j,
        (portfolioVal 1 (fun _ _ ↦ 0) j j T : EReal) ≤
          nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T) := by
      intro T hT
      simpa [portfolioVal_zero_portfolio] using hcov T hT
    have h1 := hL 1 (fun _ _ ↦ 0) j V H (isCondPortfolio_zero 𝒮 S j) hnp hcov'
    simpa using h1
  exact absurd (h1_le.trans hI_le) (not_le_of_gt zero_lt_one)

private lemma exists_good_step_of_H4 {𝒮 : TrajectorySpace} (h4 : ConditionH4 𝒮)
    {S : ℕ → ℝ} (hS : S ∈ 𝒮) {j : ℕ} (hgood : IsGoodNode 𝒮 S j)
    (Htilde : ℕ → (ℕ → ℝ) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (n : ℕ) (T : ℕ → ℝ),
      (T ∈ 𝒮 ∧ (n ≤ j → T = S) ∧ (j ≤ n → IsGoodNode 𝒮 T n)) →
      ∃ T' : ℕ → ℝ,
        (T' ∈ 𝒮 ∧ (n + 1 ≤ j → T' = S) ∧ (j ≤ n + 1 → IsGoodNode 𝒮 T' (n + 1))) ∧
        T' ∈ condSpace 𝒮 T n ∧
        (j ≤ n →
          (IsUpDownNode 𝒮 T n ∨ delta T' n = 0) ∧
          Htilde n T * delta T' n ≤ δ * (1 / 2 : ℝ) ^ (n + 1)) := by
  intro n T ⟨hT_mem, hT_le, hT_ge⟩
  by_cases hnj : n < j
  · refine ⟨S, ⟨hS, fun _ ↦ rfl, fun hle ↦ ?_⟩, ?_, fun hjn ↦ absurd hjn (not_le_of_gt hnj)⟩
    · have heq : n + 1 = j := Nat.le_antisymm hnj hle
      simpa [heq] using hgood
    · have hTS : T = S := hT_le (Nat.le_of_lt hnj)
      rw [hTS]
      exact self_mem_condSpace hS n
  · have hjn : j ≤ n := not_lt.mp hnj
    have hgood_n : IsGoodNode 𝒮 T n := hT_ge hjn
    have hnot_le : ¬ n + 1 ≤ j := by omega
    rcases node_four_way_classification hT_mem n with hud | hfl | hI | hII
    · let ε : ℝ := δ * (1 / 2 : ℝ) ^ (n + 1) / (|Htilde n T| + 1)
      have hden_pos : 0 < |Htilde n T| + 1 := by linarith [abs_nonneg (Htilde n T)]
      have hnum_pos : 0 < δ * (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hε_pos : 0 < ε := div_pos hnum_pos hden_pos
      have hmul_ε : |Htilde n T| * ε ≤ δ * (1 / 2 : ℝ) ^ (n + 1) := by
        dsimp only [ε]
        have hfrac : |Htilde n T| / (|Htilde n T| + 1) ≤ 1 :=
          (div_le_one hden_pos).mpr (by linarith)
        calc
          |Htilde n T| * (δ * (1 / 2 : ℝ) ^ (n + 1) / (|Htilde n T| + 1))
              = (δ * (1 / 2 : ℝ) ^ (n + 1)) * (|Htilde n T| / (|Htilde n T| + 1)) := by ring
          _ ≤ (δ * (1 / 2 : ℝ) ^ (n + 1)) * 1 :=
            mul_le_mul_of_nonneg_left hfrac hnum_pos.le
          _ = δ * (1 / 2 : ℝ) ^ (n + 1) := mul_one _
      obtain ⟨S1, hS1, S2, hS2, hg1, hg2, hge1, hle2⟩ :=
        (conditionH4_def 𝒮).mp h4 T hT_mem n hgood_n hud ε hε_pos
      by_cases hH : 0 ≤ Htilde n T
      · refine ⟨S2, ⟨hS2.1, fun h ↦ absurd h hnot_le, fun _ ↦ hg2⟩, hS2, fun _ ↦ ⟨Or.inl hud, ?_⟩⟩
        rw [delta_eq_of_mem_condSpace hS2]
        calc
          Htilde n T * (S2 (n + 1) - T n) ≤ Htilde n T * ε :=
            mul_le_mul_of_nonneg_left hle2 hH
          _ = |Htilde n T| * ε := by rw [abs_of_nonneg hH]
          _ ≤ δ * (1 / 2 : ℝ) ^ (n + 1) := hmul_ε
      · have hHneg : Htilde n T < 0 := lt_of_not_ge hH
        refine ⟨S1, ⟨hS1.1, fun h ↦ absurd h hnot_le, fun _ ↦ hg1⟩, hS1, fun _ ↦ ⟨Or.inl hud, ?_⟩⟩
        rw [delta_eq_of_mem_condSpace hS1]
        calc
          Htilde n T * (S1 (n + 1) - T n)
              = (-Htilde n T) * (-(S1 (n + 1) - T n)) := by ring
          _ ≤ (-Htilde n T) * ε :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = |Htilde n T| * ε := by rw [abs_of_neg hHneg]
          _ ≤ δ * (1 / 2 : ℝ) ^ (n + 1) := hmul_ε
    · obtain ⟨S', hS', hd, hg'⟩ :=
        exists_good_zero_step_of_flat_or_typeI hgood_n (Or.inl hfl)
      refine ⟨S', ⟨hS'.1, fun h ↦ absurd h hnot_le, fun _ ↦ hg'⟩, hS',
        fun _ ↦ ⟨Or.inr hd, ?_⟩⟩
      rw [hd, mul_zero]
      positivity
    · obtain ⟨S', hS', hd, hg'⟩ :=
        exists_good_zero_step_of_flat_or_typeI hgood_n (Or.inr hI)
      refine ⟨S', ⟨hS'.1, fun h ↦ absurd h hnot_le, fun _ ↦ hg'⟩, hS',
        fun _ ↦ ⟨Or.inr hd, ?_⟩⟩
      rw [hd, mul_zero]
      positivity
    · exact absurd hgood_n (not_isGoodNode_of_typeII hII)

/-! ### General characterization of `(L_{(S, j)})` and `(L)`-a.e. -/

/-- Under hypotheses `(H.4)` and `(H.5)`, conditional continuity from below `PropertyL 𝒮 S j`
holds at a node `(S, j)` with `S ∈ 𝒮` if and only if `(S, j)` is a good node. -/
theorem theorem_proofOfL {𝒮 : TrajectorySpace}
    (h4 : ConditionH4 𝒮) (h5 : ConditionH5 𝒮) {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ) :
    PropertyL 𝒮 S j ↔ IsGoodNode 𝒮 S j := by
  constructor
  · intro hL
    by_contra hbad
    exact not_propertyL_of_bad hbad hL
  · intro hgood
    rw [propertyL_def]
    intro V0 H0 nf V H hH0 hnp hcov
    rcases eq_top_or_lt_top (nonnegSeries (fun m ↦ (V m : EReal))) with htop | hlt
    · rw [htop]
      exact le_top
    · have hV_nonneg : ∀ m, 0 ≤ V m := fun m ↦
        (isNonnegCondPortfolio_def 𝒮 S j (V m) (H m)).mp (hnp m) |>.2.1
      have hV_sum : Summable V := (nonnegSeries_lt_top_iff hV_nonneg).mp hlt
      rw [nonnegSeries_coe_eq_tsum hV_nonneg hV_sum, EReal.coe_le_coe_iff]
      set Vtot : ℝ := ∑' m, V m
      let Hagg : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ ∑' m, H m i U
      let H0' : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i < nf then H0 i U else 0
      let Htilde : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ Hagg i U - H0' i U
      have hHagg : IsCondPortfolio 𝒮 S j Hagg :=
        isCondPortfolio_tsum fun m ↦ (isNonnegCondPortfolio_def 𝒮 S j (V m) (H m)).mp (hnp m) |>.1
      have hHtilde : IsCondPortfolio 𝒮 S j Htilde := hHagg.sub (hH0.truncate nf)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hstep := exists_good_step_of_H4 h4 hS hgood Htilde hδ
      let Inv (n : ℕ) (T : ℕ → ℝ) : Prop :=
        T ∈ 𝒮 ∧ (n ≤ j → T = S) ∧ (j ≤ n → IsGoodNode 𝒮 T n)
      have hbase : Inv 0 S := ⟨hS, fun _ ↦ rfl, fun h0 ↦ by
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero h0
        simpa [hj0] using hgood⟩
      let seqSub : ∀ n : ℕ, {T : ℕ → ℝ // Inv n T} :=
        Nat.rec ⟨S, hbase⟩ fun n x ↦
          ⟨Classical.choose (hstep n x.1 x.2),
            (Classical.choose_spec (hstep n x.1 x.2)).1⟩
      let seq : ℕ → ℕ → ℝ := fun n ↦ (seqSub n).1
      have htrans : ∀ n : ℕ,
          seq (n + 1) ∈ condSpace 𝒮 (seq n) n ∧
          (j ≤ n →
            (IsUpDownNode 𝒮 (seq n) n ∨ delta (seq (n + 1)) n = 0) ∧
            Htilde n (seq n) * delta (seq (n + 1)) n ≤ δ * (1 / 2 : ℝ) ^ (n + 1)) :=
        fun n ↦ (Classical.choose_spec (hstep n (seqSub n).1 (seqSub n).2)).2
      have hcons : IsConsistentSeq 𝒮 seq := by
        rw [isConsistentSeq_def]
        exact ⟨fun n ↦ (seqSub n).2.1, fun n i hin ↦ ((htrans n).1.2 i hin).symm⟩
      have hgood_tail : ∃ n0 : ℕ, ∀ n, n0 ≤ n → IsGoodNode 𝒮 (seq n) n :=
        ⟨j, fun n hjn ↦ (seqSub n).2.2.2 hjn⟩
      set Ttilde : ℕ → ℝ := diagLimit seq
      have hT_mem : Ttilde ∈ 𝒮 := (conditionH5_def 𝒮).mp h5 seq hcons hgood_tail
      have hseq_j : seq j = S := (seqSub j).2.2.1 le_rfl
      have hT_cond : Ttilde ∈ condSpace 𝒮 S j := by
        refine ⟨hT_mem, fun i hi ↦ ?_⟩
        rw [← hseq_j]
        exact diagLimit_eq_of_le hcons hi
      have hT_cond_i : ∀ i : ℕ, Ttilde ∈ condSpace 𝒮 (seq i) i :=
        fun i ↦ ⟨hT_mem, fun k hk ↦ diagLimit_eq_of_le hcons hk⟩
      have hseq_cond : ∀ i : ℕ, j ≤ i → seq i ∈ condSpace 𝒮 S j := by
        intro i hji
        refine ⟨(seqSub i).2.1, fun k hk ↦ ?_⟩
        rw [← diagLimit_eq_of_le hcons (hk.trans hji)]
        exact hT_cond.2 k hk
      have hdelta_eq : ∀ i : ℕ, delta Ttilde i = delta (seq (i + 1)) i := by
        intro i
        rw [delta_def, delta_def]
        have h1 : Ttilde (i + 1) = seq (i + 1) (i + 1) := diagLimit_apply seq (i + 1)
        have h2 : Ttilde i = seq (i + 1) i := diagLimit_eq_of_le hcons (Nat.le_succ i)
        rw [h1, h2]
      have hpath : ∀ i : ℕ, j ≤ i → IsUpDownNode 𝒮 Ttilde i ∨ delta Ttilde i = 0 := by
        intro i hji
        rcases ((htrans i).2 hji).1 with hud | hd0
        · exact Or.inl ((isUpDownNode_congr (hT_cond_i i) (seqSub i).2.1).mpr hud)
        · exact Or.inr (by rw [hdelta_eq i, hd0])
      have hterm_le : ∀ i : ℕ, j ≤ i →
          Htilde i Ttilde * delta Ttilde i ≤ δ * (1 / 2 : ℝ) ^ (i + 1) := by
        intro i hji
        have hH_eq : Htilde i Ttilde = Htilde i (seq i) :=
          hHtilde i hji Ttilde hT_cond (seq i) (hseq_cond i hji)
            fun k hk ↦ diagLimit_eq_of_le hcons hk
        rw [hH_eq, hdelta_eq i]
        exact ((htrans i).2 hji).2
      have hsum_le : ∀ n : ℕ, ∑ i ∈ Finset.Ico j n, Htilde i Ttilde * delta Ttilde i ≤ δ := by
        intro n
        calc
          ∑ i ∈ Finset.Ico j n, Htilde i Ttilde * delta Ttilde i
              ≤ ∑ i ∈ Finset.Ico j n, δ * (1 / 2 : ℝ) ^ (i + 1) :=
            Finset.sum_le_sum fun i hi ↦ hterm_le i (Finset.mem_Ico.mp hi).1
          _ = δ * ∑ i ∈ Finset.Ico j n, (1 / 2 : ℝ) ^ (i + 1) := by
            rw [Finset.mul_sum]
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (sum_Ico_half_pow_le_one j n) hδ.le
          _ = δ := mul_one δ
      have hev : ∀ᶠ n in atTop,
          nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j n Ttilde : EReal)) ≤
            ((portfolioVal V0 H0 j nf Ttilde + (Vtot - V0) + δ : ℝ) : EReal) := by
        refine Filter.eventually_atTop.mpr ⟨max j nf, fun n hn ↦ ?_⟩
        have hjn : j ≤ n := le_trans (le_max_left j nf) hn
        have hpath_n : ∀ p, j ≤ p → p < n → IsUpDownNode 𝒮 Ttilde p ∨ delta Ttilde p = 0 :=
          fun p hjp _ ↦ hpath p hjp
        have hval_nonneg : ∀ m, 0 ≤ portfolioVal (V m) (H m) j n Ttilde := fun m ↦
          (isNonnegCondPortfolio_def 𝒮 S j (V m) (H m)).mp (hnp m) |>.2.2 n hjn Ttilde hT_cond
        have hval_sum : Summable (fun m ↦ portfolioVal (V m) (H m) j n Ttilde) :=
          summable_portfolioVal_of_upDown_or_flat hnp hV_sum hjn hT_cond hpath_n
        rw [nonnegSeries_coe_eq_tsum hval_nonneg hval_sum,
          tsum_portfolioVal_eq hnp hV_sum hjn hT_cond hpath_n, EReal.coe_le_coe_iff]
        have hdiff : portfolioVal Vtot Hagg j n Ttilde - portfolioVal V0 H0 j nf Ttilde =
            (Vtot - V0) + ∑ i ∈ Finset.Ico j n, Htilde i Ttilde * delta Ttilde i := by
          rw [← portfolioVal_truncate_eq_of_max_le V0 H0 hn Ttilde,
            ← portfolioVal_sub Vtot V0 Hagg H0' j n Ttilde, portfolioVal_def]
        linarith [hsum_le n]
      have hchain : (portfolioVal V0 H0 j nf Ttilde : EReal) ≤
          ((portfolioVal V0 H0 j nf Ttilde + (Vtot - V0) + δ : ℝ) : EReal) := by
        calc
          (portfolioVal V0 H0 j nf Ttilde : EReal)
              ≤ nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j Ttilde) :=
            hcov Ttilde hT_cond
          _ ≤ liminf (fun n ↦ nonnegSeries
                (fun m ↦ (portfolioVal (V m) (H m) j n Ttilde : EReal))) atTop := by
            simp_rw [liminfPortfolio_def]
            exact nonnegSeries_liminf_le (fun m n ↦ (portfolioVal (V m) (H m) j n Ttilde : EReal))
          _ ≤ liminf (fun _ : ℕ ↦
                ((portfolioVal V0 H0 j nf Ttilde + (Vtot - V0) + δ : ℝ) : EReal)) atTop :=
            Filter.liminf_le_liminf hev
          _ = ((portfolioVal V0 H0 j nf Ttilde + (Vtot - V0) + δ : ℝ) : EReal) :=
            Filter.liminf_const _
      have hreal := EReal.coe_le_coe_iff.mp hchain
      linarith

/-- Under hypotheses `(H.4)` and `(H.5)`, if the initial node `(S0, 0)` is good for some
`S0 ∈ 𝒮`, then Assumption `(L)`-a.e. holds on `𝒮`. -/
theorem cor_L_ae_of_H4_H5 {𝒮 : TrajectorySpace}
    (h4 : ConditionH4 𝒮) (h5 : ConditionH5 𝒮)
    {S0 : ℕ → ℝ} (hS0 : S0 ∈ 𝒮) (hgood0 : IsGoodNode 𝒮 S0 0) :
    AssumptionLAE 𝒮 := by
  rw [assumptionLAE_def]
  constructor
  · exact (propertyL_zero_iff hS0).mp ((theorem_proofOfL h4 h5 hS0 0).mpr hgood0)
  · refine isNullSet_subset ?_ (isNullSet_arbTailSet_zero 𝒮)
    intro T hT
    rcases hT with ⟨hbadT, hT_mem⟩
    rw [badLSet_def] at hbadT
    obtain ⟨_, k, hnotL⟩ := hbadT
    have hbad_k : ¬ IsGoodNode 𝒮 T k := mt (theorem_proofOfL h4 h5 hT_mem k).mpr hnotL
    rw [isGoodNode_def, not_ne_iff] at hbad_k
    have hT_node : T ∈ arbNodeSet 𝒮 T k := hbad_k ▸ self_mem_condSpace hT_mem k
    rw [arbNodeSet_def] at hT_node
    have hT_tail := hT_node.1
    rw [arbTailSet_def, Set.mem_iUnion₂] at hT_tail ⊢
    obtain ⟨m, _, hstep⟩ := hT_tail
    exact ⟨m, Nat.zero_le m, hstep⟩

/-! ### Criteria under trajectorial completeness -/

/-- Under trajectorial completeness and `(H.2)`, a node `(S, j)` is good if and only if it is not
a type II arbitrage node. -/
lemma isGoodNode_iff_not_typeII_of_complete_of_H2 {𝒮 : TrajectorySpace}
    (hcomp : IsTrajComplete 𝒮) (h2 : ConditionH2 𝒮) {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ) :
    IsGoodNode 𝒮 S j ↔ ¬ IsTypeIIArbitrageNode 𝒮 S j := by
  constructor
  · exact fun hgood hII ↦ not_isGoodNode_of_typeII hII hgood
  · intro hnotII
    let Inv (n : ℕ) (T : ℕ → ℝ) : Prop :=
      T ∈ 𝒮 ∧ (n ≤ j → T = S) ∧ (j ≤ n → ¬ IsTypeIIArbitrageNode 𝒮 T n)
    have hstep : ∀ (n : ℕ) (T : ℕ → ℝ), Inv n T →
        ∃ T' : ℕ → ℝ, Inv (n + 1) T' ∧ T' ∈ condSpace 𝒮 T n ∧
          (j ≤ n → IsUpDownNode 𝒮 T n ∨ delta T' n = 0) := by
      intro n T ⟨hT_mem, hT_le, hT_ge⟩
      by_cases hnj : n < j
      · refine ⟨S, ⟨hS, fun _ ↦ rfl, fun hle ↦ ?_⟩, ?_, fun hjn ↦ absurd hjn (not_le_of_gt hnj)⟩
        · have heq : n + 1 = j := Nat.le_antisymm hnj hle
          simpa [heq] using hnotII
        · rw [hT_le (Nat.le_of_lt hnj)]
          exact self_mem_condSpace hS n
      · have hjn : j ≤ n := not_lt.mp hnj
        have hnotII_n : ¬ IsTypeIIArbitrageNode 𝒮 T n := hT_ge hjn
        have hnot_le : ¬ n + 1 ≤ j := by omega
        rcases node_four_way_classification hT_mem n with hud | hfl | hI | hII
        · by_cases hT_next : IsTypeIIArbitrageNode 𝒮 T (n + 1)
          · obtain ⟨_, _, hclose⟩ := (conditionH2_def 𝒮).mp h2 T hT_mem (n + 1) hT_next
            obtain ⟨S1, hS1, _, _, _, _, hnot1, _⟩ := hclose 1 zero_lt_one
            have hS1' : S1 ∈ condSpace 𝒮 T n := by simpa using hS1
            exact ⟨S1, ⟨hS1'.1, fun h ↦ absurd h hnot_le, fun _ ↦ hnot1⟩, hS1',
              fun _ ↦ Or.inl hud⟩
          · exact ⟨T, ⟨hT_mem, fun h ↦ absurd h hnot_le, fun _ ↦ hT_next⟩,
              self_mem_condSpace hT_mem n, fun _ ↦ Or.inl hud⟩
        · have hnot_next : ¬ IsTypeIIArbitrageNode 𝒮 T (n + 1) := by
            intro hII_next
            have hud_n : IsUpDownNode 𝒮 T n := by
              simpa using ((conditionH2_def 𝒮).mp h2 T hT_mem (n + 1) hII_next).2.1
            exact not_isUpDownNode_and_isFlatNode ⟨hud_n, hfl⟩
          have hd0 : delta T n = 0 := (isFlatNode_def 𝒮 T n).mp hfl |>.2 T
            (self_mem_condSpace hT_mem n)
          exact ⟨T, ⟨hT_mem, fun h ↦ absurd h hnot_le, fun _ ↦ hnot_next⟩,
            self_mem_condSpace hT_mem n, fun _ ↦ Or.inr hd0⟩
        · obtain ⟨harb, T', hT', hd0⟩ := (isTypeIArbitrageNode_def 𝒮 T n).mp hI
          have hnot_next : ¬ IsTypeIIArbitrageNode 𝒮 T' (n + 1) := by
            intro hII_next
            have hud_T' : IsUpDownNode 𝒮 T' n := by
              simpa using ((conditionH2_def 𝒮).mp h2 T' hT'.1 (n + 1) hII_next).2.1
            have hud_T : IsUpDownNode 𝒮 T n := (isUpDownNode_congr hT' hT_mem).mp hud_T'
            exact (isArbitrageNode_def 𝒮 T n).mp harb |>.2 (Or.inl hud_T)
          exact ⟨T', ⟨hT'.1, fun h ↦ absurd h hnot_le, fun _ ↦ hnot_next⟩, hT',
            fun _ ↦ Or.inr hd0⟩
        · exact absurd hII hnotII_n
    have hbase : Inv 0 S := ⟨hS, fun _ ↦ rfl, fun h0 ↦ by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero h0
      simpa [hj0] using hnotII⟩
    let seqSub : ∀ n : ℕ, {T : ℕ → ℝ // Inv n T} :=
      Nat.rec ⟨S, hbase⟩ fun n x ↦
        ⟨Classical.choose (hstep n x.1 x.2),
          (Classical.choose_spec (hstep n x.1 x.2)).1⟩
    let seq : ℕ → ℕ → ℝ := fun n ↦ (seqSub n).1
    have htrans : ∀ n : ℕ,
        seq (n + 1) ∈ condSpace 𝒮 (seq n) n ∧
        (j ≤ n → IsUpDownNode 𝒮 (seq n) n ∨ delta (seq (n + 1)) n = 0) :=
      fun n ↦ (Classical.choose_spec (hstep n (seqSub n).1 (seqSub n).2)).2
    have hcons : IsConsistentSeq 𝒮 seq := by
      rw [isConsistentSeq_def]
      exact ⟨fun n ↦ (seqSub n).2.1, fun n i hin ↦ ((htrans n).1.2 i hin).symm⟩
    set Ttilde : ℕ → ℝ := diagLimit seq
    have hT_mem : Ttilde ∈ 𝒮 := (isTrajComplete_def 𝒮).mp hcomp seq hcons
    have hseq_j : seq j = S := (seqSub j).2.2.1 le_rfl
    have hT_cond : Ttilde ∈ condSpace 𝒮 S j := by
      refine ⟨hT_mem, fun i hi ↦ ?_⟩
      rw [← hseq_j]
      exact diagLimit_eq_of_le hcons hi
    rw [isGoodNode_iff_exists_notMem_arbNodeSet]
    refine ⟨Ttilde, hT_cond, fun hmem ↦ ?_⟩
    rw [arbNodeSet_def] at hmem
    have htail := hmem.1
    rw [arbTailSet_def, Set.mem_iUnion₂] at htail
    obtain ⟨k, hjk, hstep_k⟩ := htail
    rw [arbStepSet_def] at hstep_k
    rcases (htrans k).2 hjk with hud | hd0
    · have hTk : Ttilde ∈ condSpace 𝒮 (seq k) k :=
        ⟨hT_mem, fun i hi ↦ diagLimit_eq_of_le hcons hi⟩
      have hud' : IsUpDownNode 𝒮 Ttilde k := (isUpDownNode_congr hTk (seqSub k).2.1).mpr hud
      exact (isArbitrageNode_def 𝒮 Ttilde k).mp hstep_k.2.1 |>.2 (Or.inl hud')
    · have hdelta : delta Ttilde k = delta (seq (k + 1)) k := by
        rw [delta_def, delta_def]
        dsimp only [Ttilde]
        rw [diagLimit_apply, diagLimit_eq_of_le hcons (Nat.le_succ k)]
      exact hstep_k.2.2 (hdelta.trans hd0)

/-- Under trajectorial completeness, hypothesis `(H.2)` implies hypothesis `(H.4)`. -/
lemma conditionH4_of_complete_of_H2 {𝒮 : TrajectorySpace}
    (hcomp : IsTrajComplete 𝒮) (h2 : ConditionH2 𝒮) :
    ConditionH4 𝒮 := by
  rw [conditionH4_def]
  intro S hS j _ hud ε hε
  by_cases hex : ∃ U ∈ condSpace 𝒮 S j, IsTypeIIArbitrageNode 𝒮 U (j + 1)
  · obtain ⟨U, hU, hII⟩ := hex
    obtain ⟨_, _, hclose⟩ := (conditionH2_def 𝒮).mp h2 U hU.1 (j + 1) hII
    obtain ⟨S1, hS1, S2, hS2, hge1, hle2, hnot1, hnot2⟩ := hclose ε hε
    have hEq : condSpace 𝒮 U j = condSpace 𝒮 S j := condSpace_eq_of_mem hU
    have hS1' : S1 ∈ condSpace 𝒮 S j := hEq ▸ (by simpa using hS1)
    have hS2' : S2 ∈ condSpace 𝒮 S j := hEq ▸ (by simpa using hS2)
    have hUj : U j = S j := hU.2 j le_rfl
    refine ⟨S1, hS1', S2, hS2',
      (isGoodNode_iff_not_typeII_of_complete_of_H2 hcomp h2 hS1'.1 (j + 1)).mpr hnot1,
      (isGoodNode_iff_not_typeII_of_complete_of_H2 hcomp h2 hS2'.1 (j + 1)).mpr hnot2, ?_, ?_⟩
    · simpa [hUj] using hge1
    · simpa [hUj] using hle2
  · push Not at hex
    obtain ⟨_, ⟨S1, hS1, hpos⟩, ⟨S2, hS2, hneg⟩⟩ := (isUpDownNode_def 𝒮 S j).mp hud
    rw [delta_eq_of_mem_condSpace hS1] at hpos
    rw [delta_eq_of_mem_condSpace hS2] at hneg
    refine ⟨S1, hS1, S2, hS2,
      (isGoodNode_iff_not_typeII_of_complete_of_H2 hcomp h2 hS1.1 (j + 1)).mpr (hex S1 hS1),
      (isGoodNode_iff_not_typeII_of_complete_of_H2 hcomp h2 hS2.1 (j + 1)).mpr (hex S2 hS2),
      by linarith, by linarith⟩

/-- Trajectorial completeness implies hypothesis `(H.5)`. -/
lemma conditionH5_of_isTrajComplete {𝒮 : TrajectorySpace} (hcomp : IsTrajComplete 𝒮) :
    ConditionH5 𝒮 := by
  rw [conditionH5_def]
  exact fun seq hseq _ ↦ (isTrajComplete_def 𝒮).mp hcomp seq hseq

/-- Sufficient conditions for `(L)`-a.e.: if a nonempty trajectory space `𝒮` is trajectorially
complete and satisfies `(H.2)`, then Assumption `(L)`-a.e. holds, and conditional continuity from
below `(L_{(S, j)})` fails at `(S, j)` (`S ∈ 𝒮`) if and only if `(S, j)` is a type II arbitrage
node. -/
theorem theorem_L {𝒮 : TrajectorySpace} (hne : 𝒮.carrier.Nonempty)
    (hcomp : IsTrajComplete 𝒮) (h2 : ConditionH2 𝒮) :
    AssumptionLAE 𝒮 ∧ ∀ S ∈ 𝒮, ∀ j : ℕ, (¬ PropertyL 𝒮 S j ↔ IsTypeIIArbitrageNode 𝒮 S j) := by
  have h4 : ConditionH4 𝒮 := conditionH4_of_complete_of_H2 hcomp h2
  have h5 : ConditionH5 𝒮 := conditionH5_of_isTrajComplete hcomp
  have hchar : ∀ S ∈ 𝒮, ∀ j : ℕ, (¬ PropertyL 𝒮 S j ↔ IsTypeIIArbitrageNode 𝒮 S j) := by
    intro S hS j
    rw [theorem_proofOfL h4 h5 hS j,
      isGoodNode_iff_not_typeII_of_complete_of_H2 hcomp h2 hS j, not_not]
  obtain ⟨S0, hS0⟩ := hne
  have hnotII0 : ¬ IsTypeIIArbitrageNode 𝒮 S0 0 := by
    intro hII0
    have h1 : 1 ≤ (0 : ℕ) := ((conditionH2_def 𝒮).mp h2 S0 hS0 0 hII0).1
    omega
  have hgood0 : IsGoodNode 𝒮 S0 0 :=
    (isGoodNode_iff_not_typeII_of_complete_of_H2 hcomp h2 hS0 0).mpr hnotII0
  exact ⟨cor_L_ae_of_H4_H5 h4 h5 hS0 hgood0, hchar⟩

/-- Hypothesis `(H.3)` implies hypothesis `(H.2)`. -/
lemma conditionH2_of_conditionH3 {𝒮 : TrajectorySpace} (h3 : ConditionH3 𝒮) :
    ConditionH2 𝒮 := by
  rw [conditionH2_def]
  intro S hS j hII
  obtain ⟨hj, hud, _⟩ := (conditionH3_def 𝒮).mp h3 S hS j hII
  refine ⟨hj, hud, fun ε hε ↦ ?_⟩
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  obtain ⟨_, ⟨T1, hT1, hpos1⟩, ⟨T2, hT2, hneg2⟩⟩ := (isUpDownNode_def 𝒮 S (j - 1)).mp hud
  have hdelta1 : T1 j - S (j - 1) > 0 := by
    rw [delta_eq_of_mem_condSpace hT1, hj_eq] at hpos1
    exact hpos1
  have hdelta2 : T2 j - S (j - 1) < 0 := by
    rw [delta_eq_of_mem_condSpace hT2, hj_eq] at hneg2
    exact hneg2
  have hex1 : ∃ S1 ∈ condSpace 𝒮 S (j - 1),
      -ε ≤ S1 j - S (j - 1) ∧ ¬ IsTypeIIArbitrageNode 𝒮 S1 j := by
    by_cases hT1_II : IsTypeIIArbitrageNode 𝒮 T1 j
    · obtain ⟨_, _, S1, hS1, _, _, _, hgt, hnot1, _⟩ :=
        (conditionH3_def 𝒮).mp h3 T1 hT1.1 j hT1_II
      have hS1' : S1 ∈ condSpace 𝒮 S (j - 1) := condSpace_eq_of_mem hT1 ▸ hS1
      exact ⟨S1, hS1', by linarith, hnot1⟩
    · exact ⟨T1, hT1, by linarith, hT1_II⟩
  have hex2 : ∃ S2 ∈ condSpace 𝒮 S (j - 1),
      S2 j - S (j - 1) ≤ ε ∧ ¬ IsTypeIIArbitrageNode 𝒮 S2 j := by
    by_cases hT2_II : IsTypeIIArbitrageNode 𝒮 T2 j
    · obtain ⟨_, _, _, _, S2, hS2, hlt, _, _, hnot2⟩ :=
        (conditionH3_def 𝒮).mp h3 T2 hT2.1 j hT2_II
      have hS2' : S2 ∈ condSpace 𝒮 S (j - 1) := condSpace_eq_of_mem hT2 ▸ hS2
      exact ⟨S2, hS2', by linarith, hnot2⟩
    · exact ⟨T2, hT2, by linarith, hT2_II⟩
  obtain ⟨S1, hS1, hge1, hnot1⟩ := hex1
  obtain ⟨S2, hS2, hle2, hnot2⟩ := hex2
  exact ⟨S1, hS1, S2, hS2, hge1, hle2, hnot1, hnot2⟩

/-- Sufficient conditions for `(L)`-a.e. and `(H.1)`: if a nonempty trajectory space `𝒮` is
trajectorially complete and satisfies `(H.3)`, then both Assumption `(L)`-a.e. and hypothesis
`(H.1)` hold. -/
theorem cor_L {𝒮 : TrajectorySpace} (hne : 𝒮.carrier.Nonempty)
    (hcomp : IsTrajComplete 𝒮) (h3 : ConditionH3 𝒮) :
    AssumptionLAE 𝒮 ∧ ConditionH1 𝒮 := by
  obtain ⟨hLAE, hchar⟩ := theorem_L hne hcomp (conditionH2_of_conditionH3 h3)
  refine ⟨hLAE, ?_⟩
  rw [conditionH1_def]
  intro S hS j _ _ hnL
  have hII : IsTypeIIArbitrageNode 𝒮 S (j + 1) := (hchar S hS (j + 1)).mp hnL
  obtain ⟨_, _, S1, hS1, S2, hS2, hlt2, hlt1, hnot1, hnot2⟩ :=
    (conditionH3_def 𝒮).mp h3 S hS (j + 1) hII
  have hS1' : S1 ∈ condSpace 𝒮 S j := by simpa using hS1
  have hS2' : S2 ∈ condSpace 𝒮 S j := by simpa using hS2
  have hL1 : PropertyL 𝒮 S1 (j + 1) := by
    by_contra hn
    exact hnot1 ((hchar S1 hS1'.1 (j + 1)).mp hn)
  have hL2 : PropertyL 𝒮 S2 (j + 1) := by
    by_contra hn
    exact hnot2 ((hchar S2 hS2'.1 (j + 1)).mp hn)
  exact ⟨S1, hS1', S2, hS2', hlt2.le, hlt1.le, hL2, hL1⟩

/-! ### Invariance of node classifications under trajectorial completion -/

/-- Every one-step increment occurring in the conditional space of `trajCompletion 𝒮` at `(S, j)`
already occurs in `condSpace 𝒮 S j`. -/
lemma exists_mem_condSpace_eq_delta_of_mem_trajCompletion {𝒮 : TrajectorySpace}
    {S T : ℕ → ℝ} {j : ℕ} (hT : T ∈ condSpace (trajCompletion 𝒮) S j) :
    ∃ U ∈ condSpace 𝒮 S j, delta U j = delta T j := by
  obtain ⟨seq, hseq, rfl⟩ := (mem_trajCompletion_iff).mp hT.1
  refine ⟨seq (j + 1), ⟨hseq.1 (j + 1), fun i hi ↦ ?_⟩, ?_⟩
  · rw [← diagLimit_eq_of_le hseq (hi.trans (Nat.le_succ j))]
    exact hT.2 i hi
  · rw [delta_def, delta_def, diagLimit_apply, diagLimit_eq_of_le hseq (Nat.le_succ j)]

/-- Trajectorial completion preserves up-down nodes. -/
lemma isUpDownNode_trajCompletion_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ) :
    IsUpDownNode (trajCompletion 𝒮) S j ↔ IsUpDownNode 𝒮 S j := by
  rw [isUpDownNode_def, isUpDownNode_def]
  have hS_comp : S ∈ trajCompletion 𝒮 := subset_trajCompletion 𝒮 hS
  constructor
  · rintro ⟨_, ⟨T1, hT1, hpos⟩, ⟨T2, hT2, hneg⟩⟩
    obtain ⟨U1, hU1, hd1⟩ := exists_mem_condSpace_eq_delta_of_mem_trajCompletion hT1
    obtain ⟨U2, hU2, hd2⟩ := exists_mem_condSpace_eq_delta_of_mem_trajCompletion hT2
    exact ⟨hS, ⟨U1, hU1, hd1.symm ▸ hpos⟩, ⟨U2, hU2, hd2.symm ▸ hneg⟩⟩
  · rintro ⟨_, ⟨U1, hU1, hpos⟩, ⟨U2, hU2, hneg⟩⟩
    exact ⟨hS_comp,
      ⟨U1, ⟨subset_trajCompletion 𝒮 hU1.1, hU1.2⟩, hpos⟩,
      ⟨U2, ⟨subset_trajCompletion 𝒮 hU2.1, hU2.2⟩, hneg⟩⟩

/-- Trajectorial completion preserves flat nodes. -/
lemma isFlatNode_trajCompletion_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (j : ℕ) :
    IsFlatNode (trajCompletion 𝒮) S j ↔ IsFlatNode 𝒮 S j := by
  rw [isFlatNode_def, isFlatNode_def]
  have hS_comp : S ∈ trajCompletion 𝒮 := subset_trajCompletion 𝒮 hS
  constructor
  · rintro ⟨_, hfl⟩
    exact ⟨hS, fun U hU ↦ hfl U ⟨subset_trajCompletion 𝒮 hU.1, hU.2⟩⟩
  · rintro ⟨_, hfl⟩
    refine ⟨hS_comp, fun T hT ↦ ?_⟩
    obtain ⟨U, hU, hd⟩ := exists_mem_condSpace_eq_delta_of_mem_trajCompletion hT
    exact hd.symm.trans (hfl U hU)

/-- Trajectorial completion preserves arbitrage-free nodes. -/
lemma isArbitrageFreeNode_trajCompletion_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) (j : ℕ) :
    IsArbitrageFreeNode (trajCompletion 𝒮) S j ↔ IsArbitrageFreeNode 𝒮 S j := by
  rw [isArbitrageFreeNode_def, isArbitrageFreeNode_def,
    isUpDownNode_trajCompletion_iff hS j, isFlatNode_trajCompletion_iff hS j]

/-- Trajectorial completion preserves arbitrage nodes. -/
lemma isArbitrageNode_trajCompletion_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) (j : ℕ) :
    IsArbitrageNode (trajCompletion 𝒮) S j ↔ IsArbitrageNode 𝒮 S j := by
  rw [isArbitrageNode_def, isArbitrageNode_def, isArbitrageFreeNode_trajCompletion_iff hS j]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hS, h⟩, fun ⟨_, h⟩ ↦ ⟨subset_trajCompletion 𝒮 hS, h⟩⟩

/-- Trajectorial completion preserves type I arbitrage nodes. -/
lemma isTypeIArbitrageNode_trajCompletion_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) (j : ℕ) :
    IsTypeIArbitrageNode (trajCompletion 𝒮) S j ↔ IsTypeIArbitrageNode 𝒮 S j := by
  rw [isTypeIArbitrageNode_def, isTypeIArbitrageNode_def, isArbitrageNode_trajCompletion_iff hS j]
  constructor
  · rintro ⟨harb, T, hT, hd0⟩
    obtain ⟨U, hU, hd⟩ := exists_mem_condSpace_eq_delta_of_mem_trajCompletion hT
    exact ⟨harb, U, hU, hd.trans hd0⟩
  · rintro ⟨harb, U, hU, hd0⟩
    exact ⟨harb, U, ⟨subset_trajCompletion 𝒮 hU.1, hU.2⟩, hd0⟩

/-- Trajectorial completion preserves type II arbitrage nodes. -/
lemma isTypeIIArbitrageNode_trajCompletion_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) (j : ℕ) :
    IsTypeIIArbitrageNode (trajCompletion 𝒮) S j ↔ IsTypeIIArbitrageNode 𝒮 S j := by
  rw [isTypeIIArbitrageNode_def, isTypeIIArbitrageNode_def,
    isArbitrageNode_trajCompletion_iff hS j]
  constructor
  · rintro ⟨harb, hne⟩
    exact ⟨harb, fun U hU ↦ hne U ⟨subset_trajCompletion 𝒮 hU.1, hU.2⟩⟩
  · rintro ⟨harb, hne⟩
    refine ⟨harb, fun T hT ↦ ?_⟩
    obtain ⟨U, hU, hd⟩ := exists_mem_condSpace_eq_delta_of_mem_trajCompletion hT
    exact hd ▸ hne U hU

end Papers.arxiv_2312_14445
