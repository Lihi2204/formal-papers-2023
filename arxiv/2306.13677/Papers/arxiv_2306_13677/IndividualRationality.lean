module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v3), https://arxiv.org/abs/2306.13677v3,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13677.PricingPolicy

/-!
# Cost-Causation Conformity, Standalone Benchmark Surplus, and Surplus-Gain Zones

This module formalizes Appendix C Lemma 1 and its complete nine-zone
proof (`AppProofs/IndRationality_ProofPayment.tex`, `\label{subeq:case1}`–`\label{subeq:case9}`) of
Ahmed S. Alahmed and Lang Tong, *Dynamic Net Metering for Energy Communities*
(`arXiv:2306.13677v3`), under standard Lean axioms:

1. **Conformity of D-NEM with Axioms 1–4 and Definition 1**:
   `isUniformPayment_dnemPayment`, `isMonotoneCostCausation_dnemPayment`,
   `isProfitNeutral_dnemPayment`, `isIndividuallyRational_dnemPayment`,
   `isCostCausationConforming_dnemPayment`, and `mem_costCausationSet_dnemPayment`
   (`\bm{P}^{\chi^*} \in \mathcal{A}`).
2. **Active Standalone Customer Benchmark under DSO NEM X (`IndRationality_ProofPayment.tex`
   lines 58–62)**: `standaloneOptimalDemand`, `standaloneOptimalSurplus`, three-zone
   characterization `standaloneOptimalSurplus_eq`, single-device net-zero identity
   `standaloneOptimalDemand_singleton_of_mem_Icc`, benchmark optimality
   `nemSurplus_le_standaloneOptimalSurplus`, equivalence of Axiom 3 with
   `standaloneOptimalSurplus \le memberSurplus`, and individual rationality
   `standaloneOptimalSurplus_le_dnemMemberSurplus`.
3. **Nine Surplus-Gain Zone Pieces (`\label{subeq:case1}`–`\label{subeq:case9}`)**: the value of
   joining the community `dnemSurplusGain` (`\Delta S_i^{\chi^*, \mathrm{NEM}^*}(g_i) \ge 0`) and
   exact formulas and lower bounds across all nine `(g_S, g_i)` zone pairs
   (`dnemSurplusGain_case1`–`dnemSurplusGain_case9`).

## Main declarations

* `Papers.arxiv_2306_13677.isCostCausationConforming_dnemPayment`,
  `Papers.arxiv_2306_13677.mem_costCausationSet_dnemPayment`
* `Papers.arxiv_2306_13677.standaloneOptimalDemand`,
  `Papers.arxiv_2306_13677.standaloneOptimalSurplus`,
  `Papers.arxiv_2306_13677.standaloneOptimalSurplus_eq`,
  `Papers.arxiv_2306_13677.standaloneOptimalDemand_singleton_of_mem_Icc`,
  `Papers.arxiv_2306_13677.nemSurplus_le_standaloneOptimalSurplus`,
  `Papers.arxiv_2306_13677.standaloneOptimalSurplus_le_dnemMemberSurplus`
* `Papers.arxiv_2306_13677.dnemSurplusGain`, `Papers.arxiv_2306_13677.dnemSurplusGain_nonneg`,
  `Papers.arxiv_2306_13677.dnemSurplusGain_case1` through
  `Papers.arxiv_2306_13677.dnemSurplusGain_case9`

## Source correspondence

* Appendix C Lemma 1 (`AppProofs/IndRationality_ProofPayment.tex`,
  `\label{subeq:case1}`–`\label{subeq:case9}`): `isCostCausationConforming_dnemPayment`,
  `mem_costCausationSet_dnemPayment`, `standaloneOptimalSurplus_le_dnemMemberSurplus`,
  `standaloneOptimalDemand_singleton_of_mem_Icc`, `dnemSurplusGain_case1`–`dnemSurplusGain_case9`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13677

variable {ι κ : Type*}

/-! ### Appendix C Lemma 1: Cost-causation conformity of D-NEM -/

/-- The D-NEM payment rule satisfies `IsUniformPayment`. -/
theorem isUniformPayment_dnemPayment (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    IsUniformPayment S (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f gS) :=
  isUniformPayment_const S (dnemPayment S K πPlus πMinus dMin dMax f gS)

/-- The D-NEM payment rule satisfies `IsMonotoneCostCausation` whenever `0 \le \pi^- \le \pi^+`. -/
theorem isMonotoneCostCausation_dnemPayment {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ0 : 0 ≤ πMinus) (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    IsMonotoneCostCausation S (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f gS) := by
  rw [isMonotoneCostCausation_iff]
  intro _ _
  refine ⟨fun x y hz ↦ ?_, dnemPayment_zero S K πPlus πMinus dMin dMax f gS⟩
  rw [dnemPayment_def, dnemPayment_def]
  exact mul_le_mul_of_nonneg_left hz (dnemPrice_nonneg S K hπ0 hπ dMin dMax f gS)

/-- When `0 < \pi^- \le \pi^+`, the D-NEM payment function is strictly increasing in `z_i`. -/
theorem strictMono_dnemPayment {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ} (hπ0 : 0 < πMinus)
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    StrictMono (dnemPayment S K πPlus πMinus dMin dMax f gS) := by
  intro x y hz
  rw [dnemPayment_def, dnemPayment_def]
  exact mul_lt_mul_of_pos_left hz (dnemPrice_pos S K hπ0 hπ dMin dMax f gS)

/-- The D-NEM payment rule satisfies `IsProfitNeutral` under members' optimal responses. -/
theorem isProfitNeutral_dnemPayment {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (g : ι → ℝ) :
    IsProfitNeutral S πPlus πMinus
      (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
      (fun i ↦ dnemOptimalNetConsumption S K πPlus πMinus dMin dMax f g i) := by
  rw [isProfitNeutral_iff, sum_dnemPayment]
  have hsum : (∑ i ∈ S, dnemOptimalNetConsumption S K πPlus πMinus dMin dMax f g i) =
      coalitionNetConsumption S K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g := by
    rw [coalitionNetConsumption_def]
    exact Finset.sum_congr rfl fun i _ ↦ dnemOptimalNetConsumption_def S K πPlus πMinus dMin dMax
      f g i
  rw [hsum]
  rcases lt_or_ge (coalitionGeneration S g)
      (coalitionThreshold S K dMin dMax f πPlus) with hlt | hge
  · have hpos := coalitionNetConsumption_dnemOptimalDemand_pos_of_lt πMinus hlt
    rw [dnemPrice_of_lt hlt, nemPayment_of_nonneg πPlus πMinus hpos.le]
  · rcases le_or_gt (coalitionGeneration S g)
        (coalitionThreshold S K dMin dMax f πMinus) with hle | hgt
    · rw [coalitionNetConsumption_dnemOptimalDemand_of_mem_Icc hπ hf_cont ⟨hge, hle⟩,
        mul_zero, nemPayment_zero]
    · have hthresh := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hπ hf_anti
      have hneg := coalitionNetConsumption_dnemOptimalDemand_neg_of_gt hthresh hgt
      rw [dnemPrice_of_gt hthresh hgt, nemPayment_of_neg πPlus πMinus hneg]

/-- Pointwise individual rationality bound: for every member `i \in S` and `d_i \in \mathcal{D}_i`,
the standalone NEM benchmark surplus at `d_i` is at most `dnemMemberSurplus`. -/
theorem nemSurplus_le_dnemMemberSurplus {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) (g : ι → ℝ)
    {d_i : κ → ℝ} (hd_i : d_i ∈ feasibleBundles K (dMin i) (dMax i)) :
    nemSurplus K (U i) πPlus πMinus d_i (g i) ≤
      dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i := by
  have h1 : nemSurplus K (U i) πPlus πMinus d_i (g i) ≤
      memberSurplus K (U i)
        (dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) d_i (g i) := by
    rw [nemSurplus_def, memberSurplus_def]
    linarith [dnemPayment_le_nemPayment S K hreg.piMin_le_piMax dMin dMax f
      (coalitionGeneration S g) (memberNetConsumption K d_i (g i))]
  have hopt := isOptimalMemberBundle_dnemOptimalDemand hreg hi (coalitionGeneration S g) (g i)
  rw [isOptimalMemberBundle_iff] at hopt
  rw [dnemMemberSurplus_def]
  exact h1.trans (hopt.2 d_i hd_i)

/-- The D-NEM payment rule satisfies `IsIndividuallyRational`. -/
theorem isIndividuallyRational_dnemPayment {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    IsIndividuallyRational S K dMin dMax U πPlus πMinus
      (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g := by
  rw [isIndividuallyRational_iff]
  intro i hi d_i hd_i
  rw [← dnemMemberSurplus_def]
  exact nemSurplus_le_dnemMemberSurplus hreg hi g hd_i

/-- Cost-causation conformity of D-NEM: under `IsConcaveCommunity`, the D-NEM pricing policy and
members' optimal demand responses satisfy `IsCostCausationConforming`. -/
theorem isCostCausationConforming_dnemPayment {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    IsCostCausationConforming S K dMin dMax U πPlus πMinus
      (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g))
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g := by
  rw [isCostCausationConforming_iff]
  have hpn := isProfitNeutral_dnemPayment (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hi _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hi _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g
  refine ⟨isUniformPayment_dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g),
    isMonotoneCostCausation_dnemPayment hreg.piMin_nonneg hreg.piMin_le_piMax dMin dMax f
      (coalitionGeneration S g),
    isIndividuallyRational_dnemPayment hreg g, ?_⟩
  have hfun : (fun i ↦ memberNetConsumption K
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g) i) (g i)) =
      (fun i ↦ dnemOptimalNetConsumption S K πPlus πMinus dMin dMax f g i) :=
    funext fun i ↦ (dnemOptimalNetConsumption_def S K πPlus πMinus dMin dMax f g i).symm
  rwa [hfun]

/-- Set-membership form `\bm{P}^{\chi^*} \in \mathcal{A}` of D-NEM cost-causation conformity. -/
theorem mem_costCausationSet_dnemPayment {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (g : ι → ℝ) :
    (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) ∈
      costCausationSet S K dMin dMax U πPlus πMinus
        (dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S g)) g := by
  rw [mem_costCausationSet_iff]
  exact isCostCausationConforming_dnemPayment hreg g

/-! ### Standalone active customer benchmark and the 9 surplus-gain zones -/

@[simp]
theorem coalitionThreshold_singleton (i : ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (f : ι → κ → ℝ → ℝ) (y : ℝ) :
    coalitionThreshold ({i} : Finset ι) K dMin dMax f y =
      memberConsumption K (priceResponsiveDemand dMin dMax f y i) := by
  rw [coalitionThreshold_def, Finset.sum_singleton, memberConsumption_def]
  exact Finset.sum_congr rfl fun k _ ↦ (priceResponsiveDemand_def dMin dMax f y i k).symm

@[simp]
theorem coalitionGeneration_singleton (i : ι) (g : ι → ℝ) :
    coalitionGeneration ({i} : Finset ι) g = g i := by
  rw [coalitionGeneration_def, Finset.sum_singleton]

/-- Standalone active customer `i`'s optimal consumption bundle under regulated NEM X. -/
noncomputable def standaloneOptimalDemand (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (g_i : ℝ) (i : ι) (k : κ) : ℝ :=
  dnemOptimalDemand ({i} : Finset ι) K πPlus πMinus dMin dMax f g_i i k

theorem standaloneOptimalDemand_def (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (g_i : ℝ) (i : ι) :
    standaloneOptimalDemand K πPlus πMinus dMin dMax f g_i i =
      dnemOptimalDemand ({i} : Finset ι) K πPlus πMinus dMin dMax f g_i i := by rfl

/-- For a single device `K = {k}`, whenever standalone generation `g_i` lies in customer `i`'s
standalone net-zero zone `[d_i^{\pi^+}, d_i^{\pi^-}]`, standalone optimal consumption equals `g_i`
and standalone optimal utility equals `U_{ik}(g_i)`. -/
theorem standaloneOptimalDemand_singleton_of_mem_Icc {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus)
    {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {i : ι} {k : κ}
    (hf_cont : ContinuousOn (f i k) (Set.Icc πMinus πPlus)) {g_i : ℝ}
    (hgi : g_i ∈ Set.Icc (optimalDeviceDemand (dMin i k) (dMax i k) (f i k) πPlus)
      (optimalDeviceDemand (dMin i k) (dMax i k) (f i k) πMinus)) :
    standaloneOptimalDemand ({k} : Finset κ) πPlus πMinus dMin dMax f g_i i k = g_i ∧
    memberUtility ({k} : Finset κ) (U i)
      (standaloneOptimalDemand ({k} : Finset κ) πPlus πMinus dMin dMax f g_i i) =
      U i k g_i := by
  have hmem : g_i ∈ Set.Icc
      (coalitionThreshold ({i} : Finset ι) ({k} : Finset κ) dMin dMax f πPlus)
      (coalitionThreshold ({i} : Finset ι) ({k} : Finset κ) dMin dMax f πMinus) := by
    simpa [coalitionThreshold_singleton, memberConsumption_def, priceResponsiveDemand_def] using hgi
  have hbal := coalitionThreshold_dnemPrice_of_mem_Icc (S := ({i} : Finset ι))
    (K := ({k} : Finset κ)) (dMin := dMin) (dMax := dMax) hπ
    (fun j hj k' hk' ↦ by
      rw [Finset.mem_singleton.mp hj, Finset.mem_singleton.mp hk']; exact hf_cont)
    hmem
  rw [coalitionThreshold_singleton, memberConsumption_def, Finset.sum_singleton,
    priceResponsiveDemand_def] at hbal
  have hd : standaloneOptimalDemand ({k} : Finset κ) πPlus πMinus dMin dMax f g_i i k = g_i := by
    rw [standaloneOptimalDemand, dnemOptimalDemand_def]
    exact hbal
  refine ⟨hd, ?_⟩
  rw [memberUtility_def, Finset.sum_singleton, hd]

/-- Standalone active customer `i`'s maximum benchmark surplus `S_i^{\mathrm{NEM}^*}(g_i)`. -/
noncomputable def standaloneOptimalSurplus (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g_i : ℝ) (i : ι) : ℝ :=
  nemSurplus K (U i) πPlus πMinus (standaloneOptimalDemand K πPlus πMinus dMin dMax f g_i i) g_i

theorem standaloneOptimalSurplus_def (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g_i : ℝ) (i : ι) :
    standaloneOptimalSurplus K πPlus πMinus dMin dMax U f g_i i =
      nemSurplus K (U i) πPlus πMinus
        (standaloneOptimalDemand K πPlus πMinus dMin dMax f g_i i) g_i := by rfl

/-- The standalone active customer's maximum NEM X surplus `S_i^{\mathrm{NEM}^*}(g_i)` equals the
singleton-coalition `{i}` D-NEM surplus `S_{i, \{i\}}^{\chi^*}`. -/
theorem standaloneOptimalSurplus_eq_singleton_dnemMemberSurplus {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {i : ι}
    (hf_cont : ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (g : ι → ℝ) :
    standaloneOptimalSurplus K πPlus πMinus dMin dMax U f (g i) i =
      dnemMemberSurplus ({i} : Finset ι) K πPlus πMinus dMin dMax U f g i := by
  have hpn := isProfitNeutral_dnemPayment (S := ({i} : Finset ι)) (dMin := dMin) (dMax := dMax) hπ
    (fun j hj k hk ↦ by rw [Finset.mem_singleton.mp hj]; exact hf_cont k hk)
    (fun j hj k hk ↦ by rw [Finset.mem_singleton.mp hj]; exact hf_anti k hk) g
  rw [isProfitNeutral_iff, Finset.sum_singleton, Finset.sum_singleton,
    dnemOptimalNetConsumption_def, coalitionGeneration_singleton, ← standaloneOptimalDemand_def]
    at hpn
  rw [standaloneOptimalSurplus_def, nemSurplus_def, dnemMemberSurplus_def, memberSurplus_def,
    coalitionGeneration_singleton, ← standaloneOptimalDemand_def, ← hpn]

/-- Three-zone formula for the standalone active customer's optimal surplus
`S_i^{\mathrm{NEM}^*}(g_i)`. -/
theorem standaloneOptimalSurplus_eq {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {U f : ι → κ → ℝ → ℝ} {i : ι}
    (hf_cont : ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) (g_i : ℝ) :
    standaloneOptimalSurplus K πPlus πMinus dMin dMax U f g_i i =
      if g_i < memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) then
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
          πPlus * (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g_i)
      else if g_i ≤ memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) then
        memberUtility K (U i) (standaloneOptimalDemand K πPlus πMinus dMin dMax f g_i i)
      else
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
          πMinus * (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) - g_i) := by
  let g : ι → ℝ := fun _ ↦ g_i
  have hgi : g_i = g i := rfl
  rw [hgi, standaloneOptimalSurplus_eq_singleton_dnemMemberSurplus hπ hf_cont hf_anti g]
  have h_cont' : ∀ j ∈ ({i} : Finset ι), ∀ k ∈ K, ContinuousOn (f j k) (Set.Icc πMinus πPlus) :=
    fun j hj k hk ↦ by rw [Finset.mem_singleton.mp hj]; exact hf_cont k hk
  have h_anti' : ∀ j ∈ ({i} : Finset ι), ∀ k ∈ K, AntitoneOn (f j k) (Set.Icc πMinus πPlus) :=
    fun j hj k hk ↦ by rw [Finset.mem_singleton.mp hj]; exact hf_anti k hk
  split_ifs with hlt hle
  · exact dnemMemberSurplus_of_lt (by simpa using hlt) i
  · have hmem' : coalitionGeneration ({i} : Finset ι) g ∈
        Set.Icc (coalitionThreshold ({i} : Finset ι) K dMin dMax f πPlus)
          (coalitionThreshold ({i} : Finset ι) K dMin dMax f πMinus) := by
      simpa using ⟨not_lt.mp hlt, hle⟩
    have hnet := coalitionNetConsumption_dnemOptimalDemand_of_mem_Icc hπ h_cont' hmem'
    rw [coalitionNetConsumption_def, Finset.sum_singleton] at hnet
    rw [dnemMemberSurplus_def, memberSurplus_def, hnet, dnemPayment_zero, sub_zero,
      coalitionGeneration_singleton, ← standaloneOptimalDemand_def]
  · have hthresh := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hπ h_anti'
    exact dnemMemberSurplus_of_gt hthresh (by simpa using not_le.mp hle) i

theorem standaloneOptimalSurplus_of_lt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g_i : ℝ}
    (hgi : g_i < memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i)) :
    standaloneOptimalSurplus K πPlus πMinus dMin dMax U f g_i i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
        πPlus * (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g_i) := by
  rw [standaloneOptimalSurplus_eq hreg.piMin_le_piMax
    (fun _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g_i]
  simp only [hgi, ↓reduceIte]

theorem standaloneOptimalSurplus_of_mem_Icc {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g_i : ℝ}
    (hgi : g_i ∈ Set.Icc (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i))
      (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i))) :
    standaloneOptimalSurplus K πPlus πMinus dMin dMax U f g_i i =
      memberUtility K (U i) (standaloneOptimalDemand K πPlus πMinus dMin dMax f g_i i) := by
  rw [standaloneOptimalSurplus_eq hreg.piMin_le_piMax
    (fun _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g_i]
  simp only [not_lt.mpr hgi.1, hgi.2, ↓reduceIte]

theorem standaloneOptimalSurplus_of_gt {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g_i : ℝ}
    (hgi : memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) < g_i) :
    standaloneOptimalSurplus K πPlus πMinus dMin dMax U f g_i i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
        πMinus * (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) - g_i) := by
  have hthresh : memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) ≤
      memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) := by
    simpa using coalitionThreshold_le_of_le (S := ({i} : Finset ι)) (dMin := dMin) (dMax := dMax)
      hreg.piMin_le_piMax (fun j hj _ hk ↦ by
        rw [Finset.mem_singleton.mp hj]; exact (hreg.device hi hk).antitoneOn_invMarginal)
  rw [standaloneOptimalSurplus_eq hreg.piMin_le_piMax
    (fun _ hk ↦ (hreg.device hi hk).continuousOn_invMarginal)
    (fun _ hk ↦ (hreg.device hi hk).antitoneOn_invMarginal) g_i]
  simp only [not_lt.mpr (hthresh.trans hgi.le), not_le.mpr hgi, ↓reduceIte]

/-- `standaloneOptimalSurplus` bounds above the standalone NEM benchmark surplus of any feasible
consumption bundle `d_i \in \mathcal{D}_i`. -/
theorem nemSurplus_le_standaloneOptimalSurplus {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ0 : 0 ≤ πMinus) (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    {i : ι}
    (hreg : ∀ k ∈ K,
      IsConcaveDeviceUtility πMinus πPlus (dMin i k) (dMax i k) (U i k) (L i k) (f i k))
    (g_i : ℝ) {d_i : κ → ℝ} (hd_i : d_i ∈ feasibleBundles K (dMin i) (dMax i)) :
    nemSurplus K (U i) πPlus πMinus d_i g_i ≤
      standaloneOptimalSurplus K πPlus πMinus dMin dMax U f g_i i := by
  have hreg_sing : IsConcaveCommunity ({i} : Finset ι) K πMinus πPlus dMin dMax U L f := by
    rw [isConcaveCommunity_iff]
    exact ⟨hπ0, hπ, fun j hj k hk ↦ by rw [Finset.mem_singleton.mp hj]; exact hreg k hk⟩
  rw [standaloneOptimalSurplus_eq_singleton_dnemMemberSurplus hπ
    (fun k hk ↦ (hreg k hk).continuousOn_invMarginal)
    (fun k hk ↦ (hreg k hk).antitoneOn_invMarginal) (fun _ ↦ g_i)]
  exact nemSurplus_le_dnemMemberSurplus hreg_sing (Finset.mem_singleton_self i) (fun _ ↦ g_i) hd_i

/-- Under `IsConcaveCommunity`, `IsIndividuallyRational` is equivalent to every member achieving at
least its maximum standalone NEM X surplus `standaloneOptimalSurplus`. -/
theorem isIndividuallyRational_iff_standaloneOptimalSurplus_le {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} {g : ι → ℝ} :
    IsIndividuallyRational S K dMin dMax U πPlus πMinus P d g ↔
      ∀ i ∈ S, standaloneOptimalSurplus K πPlus πMinus dMin dMax U f (g i) i ≤
        memberSurplus K (U i) (P i) (d i) (g i) := by
  rw [isIndividuallyRational_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi d_i hd_i ↦ ?_⟩
  · rw [standaloneOptimalSurplus_def]
    refine h i hi _ ?_
    rw [mem_feasibleBundles_iff, standaloneOptimalDemand_def]
    exact isFeasibleBundle_dnemOptimalDemand (fun _ hk ↦ (hreg.device hi hk).dMin_le_dMax) (g i)
  · exact (nemSurplus_le_standaloneOptimalSurplus hreg.piMin_nonneg hreg.piMin_le_piMax
      (fun _ hk ↦ hreg.device hi hk) (g i) hd_i).trans (h i hi)

/-- Member `i`'s surplus gain `\Delta S_i^{\chi^*, \mathrm{NEM}^*}` from joining the community `S`
under D-NEM relative to optimal standalone operation under regulated NEM X. -/
noncomputable def dnemSurplusGain (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i -
    standaloneOptimalSurplus K πPlus πMinus dMin dMax U f (g i) i

theorem dnemSurplusGain_def (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (U f : ι → κ → ℝ → ℝ) (g : ι → ℝ) (i : ι) :
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i -
        standaloneOptimalSurplus K πPlus πMinus dMin dMax U f (g i) i := by rfl

/-- Every member `i \in S` achieves at least its maximum standalone NEM X surplus by joining the
community under D-NEM (`S_i^{\mathrm{NEM}^*}(g_i) \le S_i^{\chi^*}(\psi^*(g_i), g_i)`). -/
theorem standaloneOptimalSurplus_le_dnemMemberSurplus {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S)
    (g : ι → ℝ) : standaloneOptimalSurplus K πPlus πMinus dMin dMax U f (g i) i ≤
      dnemMemberSurplus S K πPlus πMinus dMin dMax U f g i := by
  rw [standaloneOptimalSurplus_def]
  refine nemSurplus_le_dnemMemberSurplus hreg hi g ?_
  rw [mem_feasibleBundles_iff, standaloneOptimalDemand_def]
  exact isFeasibleBundle_dnemOptimalDemand (fun _ hk ↦ (hreg.device hi hk).dMin_le_dMax) (g i)

/-- The value of joining the community under D-NEM is non-negative
(`0 \le \Delta S_i^{\chi^*, \mathrm{NEM}^*}(g_i)`). -/
theorem dnemSurplusGain_nonneg {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S)
    (g : ι → ℝ) : 0 ≤ dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  rw [dnemSurplusGain_def]
  exact sub_nonneg.mpr (standaloneOptimalSurplus_le_dnemMemberSurplus hreg hi g)

/-- Surplus gain when both the community and member `i` are net-consuming
(`g_S < f_S(\pi^+)` and `g_i < \bm{1}^\top \bm{d}_i^{\pi^+}`): `dnemSurplusGain = 0`. -/
theorem dnemSurplusGain_case1 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus)
    (hgi : g i < memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i)) :
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i = 0 := by
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_lt hgS,
    standaloneOptimalSurplus_of_lt hreg hi hgi, sub_self]

/-- Surplus gain when `g_S < f_S(\pi^+)` and standalone member `i` lies in its net-zero zone
`[\bm{1}^\top \bm{d}_i^{\pi^+}, \bm{1}^\top \bm{d}_i^{\pi^-}]`. -/
theorem dnemSurplusGain_case2 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus)
    (hgi : g i ∈ Set.Icc (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i))
      (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i))) :
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
        memberUtility K (U i) (standaloneOptimalDemand K πPlus πMinus dMin dMax f (g i) i) -
        πPlus * (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) ∧
    0 ≤ dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  refine ⟨?_, dnemSurplusGain_nonneg hreg hi g⟩
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_lt hgS,
    standaloneOptimalSurplus_of_mem_Icc hreg hi hgi]; ring

/-- Surplus gain and linear lower bound when `g_S < f_S(\pi^+)` and
`\bm{1}^\top \bm{d}_i^{\pi^-} < g_i`. -/
theorem dnemSurplusGain_case3 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g < coalitionThreshold S K dMin dMax f πPlus)
    (hgi : memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) < g i) :
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
        πPlus * (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) +
        πMinus * (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) - g i) ∧
    0 ≤ (πPlus - πMinus) *
      (g i - memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i)) ∧
    (πPlus - πMinus) *
      (g i - memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i)) ≤
        dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_lt hgS, standaloneOptimalSurplus_of_gt hreg hi hgi]
  refine ⟨by ring, mul_nonneg (sub_nonneg.mpr hreg.piMin_le_piMax) (sub_nonneg.mpr hgi.le), ?_⟩
  have hbound := memberSurplus_priceResponsiveDemand_sub_ge
    (fun _ hk ↦ hreg.device hi hk) ⟨hreg.piMin_le_piMax, le_rfl⟩ πMinus (g i)
  rw [memberSurplus_def, memberSurplus_def, memberNetConsumption_def,
    memberNetConsumption_def] at hbound; linarith

/-- Surplus gain and linear lower bound when `g_S \in [f_S(\pi^+), f_S(\pi^-)]` and
`g_i < \bm{1}^\top \bm{d}_i^{\pi^+}`. -/
theorem dnemSurplusGain_case4 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus))
    (hgi : g i < memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i)) :
    let πz := netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πz i) -
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
        πz * (memberConsumption K (priceResponsiveDemand dMin dMax f πz i) - g i) +
        πPlus * (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) ∧
    0 ≤ (πPlus - πz) *
      (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) ∧
    (πPlus - πz) *
      (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) ≤
        dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  have hπz := netZeroPrice_mem_Icc (S := S) (K := K)
    hreg.piMin_le_piMax dMin dMax f (coalitionGeneration S g)
  dsimp only
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_mem_Icc hgS,
    standaloneOptimalSurplus_of_lt hreg hi hgi]
  refine ⟨by ring, mul_nonneg (sub_nonneg.mpr hπz.2) (sub_nonneg.mpr hgi.le), ?_⟩
  have hbound := memberSurplus_priceResponsiveDemand_sub_ge
    (fun _ hk ↦ hreg.device hi hk) hπz πPlus (g i)
  rw [memberSurplus_def, memberSurplus_def, memberNetConsumption_def,
    memberNetConsumption_def] at hbound; linarith

/-- Surplus gain when both the community `S` and standalone member `i` lie in their net-zero
zones. -/
theorem dnemSurplusGain_case5 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus))
    (hgi : g i ∈ Set.Icc (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i))
      (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i))) :
    let πz := netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πz i) -
        memberUtility K (U i) (standaloneOptimalDemand K πPlus πMinus dMin dMax f (g i) i) -
        πz * (memberConsumption K (priceResponsiveDemand dMin dMax f πz i) - g i) ∧
    0 ≤ dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  refine ⟨?_, dnemSurplusGain_nonneg hreg hi g⟩
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_mem_Icc hgS,
    standaloneOptimalSurplus_of_mem_Icc hreg hi hgi]; ring

/-- Surplus gain and linear lower bound when `g_S \in [f_S(\pi^+), f_S(\pi^-)]` and
`\bm{1}^\top \bm{d}_i^{\pi^-} < g_i`. -/
theorem dnemSurplusGain_case6 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionGeneration S g ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus))
    (hgi : memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) < g i) :
    let πz := netZeroPrice S K πPlus πMinus dMin dMax f (coalitionGeneration S g)
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πz i) -
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
        πz * (memberConsumption K (priceResponsiveDemand dMin dMax f πz i) - g i) +
        πMinus * (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) - g i) ∧
    0 ≤ (πz - πMinus) *
      (g i - memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i)) ∧
    (πz - πMinus) *
      (g i - memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i)) ≤
        dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  have hπz := netZeroPrice_mem_Icc (S := S) (K := K)
    hreg.piMin_le_piMax dMin dMax f (coalitionGeneration S g)
  dsimp only
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_mem_Icc hgS,
    standaloneOptimalSurplus_of_gt hreg hi hgi]
  refine ⟨by ring, mul_nonneg (sub_nonneg.mpr hπz.1) (sub_nonneg.mpr hgi.le), ?_⟩
  have hbound := memberSurplus_priceResponsiveDemand_sub_ge
    (fun _ hk ↦ hreg.device hi hk) hπz πMinus (g i)
  rw [memberSurplus_def, memberSurplus_def, memberNetConsumption_def,
    memberNetConsumption_def] at hbound; linarith

/-- Surplus gain and linear lower bound when `f_S(\pi^-) < g_S` and
`g_i < \bm{1}^\top \bm{d}_i^{\pi^+}`. -/
theorem dnemSurplusGain_case7 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g)
    (hgi : g i < memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i)) :
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
        memberUtility K (U i) (priceResponsiveDemand dMin dMax f πPlus i) -
        πMinus * (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) - g i) +
        πPlus * (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) ∧
    0 ≤ (πPlus - πMinus) *
      (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) ∧
    (πPlus - πMinus) *
      (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i) - g i) ≤
        dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  have hthresh_S := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hj _ hk ↦ (hreg.device hj hk).antitoneOn_invMarginal)
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_gt hthresh_S hgS,
    standaloneOptimalSurplus_of_lt hreg hi hgi]
  refine ⟨by ring, mul_nonneg (sub_nonneg.mpr hreg.piMin_le_piMax) (sub_nonneg.mpr hgi.le), ?_⟩
  have hbound := memberSurplus_priceResponsiveDemand_sub_ge
    (fun _ hk ↦ hreg.device hi hk) ⟨le_rfl, hreg.piMin_le_piMax⟩ πPlus (g i)
  rw [memberSurplus_def, memberSurplus_def, memberNetConsumption_def,
    memberNetConsumption_def] at hbound; linarith

/-- Surplus gain when `f_S(\pi^-) < g_S` and standalone member `i` lies in its net-zero zone
`[\bm{1}^\top \bm{d}_i^{\pi^+}, \bm{1}^\top \bm{d}_i^{\pi^-}]`. -/
theorem dnemSurplusGain_case8 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g)
    (hgi : g i ∈ Set.Icc (memberConsumption K (priceResponsiveDemand dMin dMax f πPlus i))
      (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i))) :
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i =
      memberUtility K (U i) (priceResponsiveDemand dMin dMax f πMinus i) -
        memberUtility K (U i) (standaloneOptimalDemand K πPlus πMinus dMin dMax f (g i) i) -
        πMinus * (memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) - g i) ∧
    0 ≤ dnemSurplusGain S K πPlus πMinus dMin dMax U f g i := by
  have hthresh_S := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hj _ hk ↦ (hreg.device hj hk).antitoneOn_invMarginal)
  refine ⟨?_, dnemSurplusGain_nonneg hreg hi g⟩
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_gt hthresh_S hgS,
    standaloneOptimalSurplus_of_mem_Icc hreg hi hgi]; ring

/-- Surplus gain when both the community and member `i` are net-producing
(`f_S(\pi^-) < g_S` and `\bm{1}^\top \bm{d}_i^{\pi^-} < g_i`): `dnemSurplusGain = 0`. -/
theorem dnemSurplusGain_case9 {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) {i : ι} (hi : i ∈ S) {g : ι → ℝ}
    (hgS : coalitionThreshold S K dMin dMax f πMinus < coalitionGeneration S g)
    (hgi : memberConsumption K (priceResponsiveDemand dMin dMax f πMinus i) < g i) :
    dnemSurplusGain S K πPlus πMinus dMin dMax U f g i = 0 := by
  have hthresh_S := coalitionThreshold_le_of_le (dMin := dMin) (dMax := dMax) hreg.piMin_le_piMax
    (fun _ hj _ hk ↦ (hreg.device hj hk).antitoneOn_invMarginal)
  rw [dnemSurplusGain_def, dnemMemberSurplus_of_gt hthresh_S hgS,
    standaloneOptimalSurplus_of_gt hreg hi hgi, sub_self]

end Papers.arxiv_2306_13677

end
