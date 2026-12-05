module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "Operating-Envelopes-Aware Decentralized Welfare Maximization for
   Energy Communities", arXiv:2310.07157 (v1), https://arxiv.org/abs/2310.07157, DOI:
   https://doi.org/10.1109/Allerton58177.2023.10313459. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07157.MemberSchedule
public import Papers.arxiv_2310_07157.Benchmark

/-!
# Individual Rationality, Centralized Welfare, Decentralized Optimality, and Cost-Causation

This module formalizes the main theoretical results of `arXiv:2310.07157v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1** (`thm:IndRat`): individual rationality of the OEs-aware D-NEM mechanism relative
  to the standalone DSO benchmark (`uniformPrice_surplus_ge_benchmark`, `individual_rationality`),
  together with equality on the boundary buy/sell regimes.
- **Lemma 3** (`lem:CentralizedWelfare`): three-zone centralized optimal community schedule
  `centralOptDemand`, aggregate consumption formulas (`centralOptDemand_sum_eq`), piecewise
  maximum welfare `centralOptWelfare` (`centralOptWelfare_piecewise`), global optimality
  (`centralOptDemand_optimal`), and supremum characterization (`centralOptWelfare_eq_sSup`).
- **Theorem 2** (`thm:MktEff`): three-piece aggregate payment sum (`dnem_payment_sum_piecewise`),
  profit neutrality (`dnem_profit_neutrality`), aggregate surplus equality
  (`aggregate_memberOptSurplus_eq_centralOptWelfare`, `aggregate_memberOptSurplus_eq_sSup`),
  and decentralized welfare optimality (`decentralized_welfare_optimality`).
- **Theorem 3** (`thm:equity`): conformity with the generalized cost-causation principle
  (`dnem_weakGeneralizedCostCausation` unconditionally for `0 ≤ τ.piMinus`,
  `dnem_generalizedCostCausation_of_price_pos` when `0 < dnemPrice τ m b`, and the sharp repair
  `dnem_generalizedCostCausation` when `0 < τ.piMinus`).

## Main declarations

- `Papers.«arxiv-2310.07157».uniformPrice_surplus_ge_benchmark`
- `Papers.«arxiv-2310.07157».individual_rationality`
- `Papers.«arxiv-2310.07157».centralOptDemand`
- `Papers.«arxiv-2310.07157».centralOptWelfare`
- `Papers.«arxiv-2310.07157».centralOptDemand_optimal`
- `Papers.«arxiv-2310.07157».centralOptWelfare_eq_sSup`
- `Papers.«arxiv-2310.07157».dnem_profit_neutrality`
- `Papers.«arxiv-2310.07157».aggregate_memberOptSurplus_eq_centralOptWelfare`
- `Papers.«arxiv-2310.07157».aggregate_memberOptSurplus_eq_sSup`
- `Papers.«arxiv-2310.07157».decentralized_welfare_optimality`
- `Papers.«arxiv-2310.07157».dnem_weakGeneralizedCostCausation`
- `Papers.«arxiv-2310.07157».dnem_generalizedCostCausation_of_price_pos`
- `Papers.«arxiv-2310.07157».dnem_generalizedCostCausation`

## Source correspondence

- `MktMech.tex` (`eq:CentralWelfare`, `thm:IndRat`, `eq:Sopt2Benchmark_moel2`).
- `theory.tex` (`thm:MktEff`, `thm:equity`).
- `appendixAV2/IndRatV2.tex` (`tab:Thm1cases`).
- `appendixAV2/WelfareLemV2.tex` (`lem:CentralizedWelfare`, `eq:Lem3pieces`, `eq:Lem3pieces2`,
  `eq:WelfareLem3`).
- `appendixAV2/EffV2.tex` (`eq:Thm2SumN`, `eq:Thm2Wlast`).
- `appendixAV2/EquityV2.tex` (five cost-causation axioms).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset

private lemma nemPayment_eq_piMinus_of_nonpos (τ : NemTariff) {z : ℝ} (hz : z ≤ 0) :
    τ.payment z = τ.piMinus * z := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · rw [τ.payment_zero, mul_zero]
  · exact τ.payment_of_neg hlt

/-! ## Theorem 1: Individual Rationality (`thm:IndRat`) -/

/-- Any uniform community price `p ∈ [π⁻, π⁺]` yields optimal member surplus at least as large
as the standalone DSO benchmark surplus. -/
theorem uniformPrice_surplus_ge_benchmark {κ : Type*} [Fintype κ]
    (τ : NemTariff) (m : Prosumer κ) {p b : ℝ}
    (hp : p ∈ Icc τ.piMinus τ.piPlus) (hfeas : m.IsFeasibleGen b) :
    benchOptSurplus τ m b ≤
      m.utility (memberOptDemand m p b) - p * memberOptNetCons m p b := by
  have hfeas_bench : m.IsFeasibleSchedule b (benchOptDemand τ m b) :=
    benchOptDemand_feasible τ m hfeas
  have hopt := memberOptDemand_optimal m p b hfeas hfeas_bench
  have hpay : p * m.netCons (benchOptDemand τ m b) b ≤
      τ.payment (m.netCons (benchOptDemand τ m b) b) :=
    τ.mul_le_payment hp (m.netCons (benchOptDemand τ m b) b)
  rw [benchOptSurplus_def, benchmarkSurplus_def]
  linarith

/-- **Individual rationality**: under the operating-envelopes-aware D-NEM mechanism, every member
achieves optimal surplus at least equal to her standalone benchmark surplus. -/
theorem individual_rationality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι)
    (hfeas : (m i).IsFeasibleGen (b i)) :
    benchOptSurplus τ (m i) (b i) ≤ memberOptSurplus τ m i b := by
  rw [memberOptSurplus_def, memberSurplus_def, dnemMechanism_payment, ← memberOptNetCons_def]
  exact uniformPrice_surplus_ge_benchmark τ (m i) (dnemPrice_mem_Icc τ m b) hfeas

/-- In the community buy-price zone (`∑ j, b j < σ₁`), any member with `b i ≤ benchDelta2 τ (m i)`
achieves exact surplus parity with the standalone benchmark. -/
theorem memberOptSurplus_eq_benchOptSurplus_buy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι)
    (hfeas : (m i).IsFeasibleGen (b i)) (hzone : ∑ j : ι, b j < dnemSigma1 τ m b)
    (hb : b i ≤ benchDelta2 τ (m i)) :
    memberOptSurplus τ m i b = benchOptSurplus τ (m i) (b i) := by
  have hprice : dnemPrice τ m b = τ.piPlus := dnemPrice_lt τ m b hzone
  have hsched : (m i).IsFeasibleSchedule (b i) (memberOptDemand (m i) τ.piPlus (b i)) :=
    memberOptDemand_feasible (m i) τ.piPlus (b i) hfeas
  have hz_nonneg : 0 ≤ memberOptNetCons (m i) τ.piPlus (b i) := by
    rw [memberOptNetCons_eq_clamp (m i) τ.piPlus (b i) hfeas, ← benchDelta2_def]
    exact le_max_of_le_right (le_min (sub_nonneg.mpr hb) (m i).zMax_nonneg)
  have hle : memberOptSurplus τ m i b ≤ benchOptSurplus τ (m i) (b i) := by
    rw [memberOptSurplus_def, memberSurplus_def, dnemMechanism_payment, hprice,
      ← memberOptNetCons_def, ← τ.payment_of_nonneg hz_nonneg, memberOptNetCons_def,
      ← benchmarkSurplus_def]
    exact benchOptDemand_optimal τ (m i) hfeas (memberOptDemand (m i) τ.piPlus (b i)) hsched
  exact le_antisymm hle (individual_rationality τ m b i hfeas)

/-- In the community sell-price zone (`σ₂ < ∑ j, b j`), any member with
`benchDelta3 τ (m i) ≤ b i` achieves exact surplus parity with the standalone benchmark. -/
theorem memberOptSurplus_eq_benchOptSurplus_sell {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι)
    (hfeas : (m i).IsFeasibleGen (b i)) (hzone : dnemSigma2 τ m b < ∑ j : ι, b j)
    (hb : benchDelta3 τ (m i) ≤ b i) :
    memberOptSurplus τ m i b = benchOptSurplus τ (m i) (b i) := by
  have hprice : dnemPrice τ m b = τ.piMinus := dnemPrice_gt τ m b hzone
  have hsched : (m i).IsFeasibleSchedule (b i) (memberOptDemand (m i) τ.piMinus (b i)) :=
    memberOptDemand_feasible (m i) τ.piMinus (b i) hfeas
  have hz_nonpos : memberOptNetCons (m i) τ.piMinus (b i) ≤ 0 := by
    rw [memberOptNetCons_eq_clamp (m i) τ.piMinus (b i) hfeas, ← benchDelta3_def]
    exact max_le (m i).zMin_nonpos (min_le_of_left_le (sub_nonpos.mpr hb))
  have hle : memberOptSurplus τ m i b ≤ benchOptSurplus τ (m i) (b i) := by
    rw [memberOptSurplus_def, memberSurplus_def, dnemMechanism_payment, hprice,
      ← memberOptNetCons_def, ← nemPayment_eq_piMinus_of_nonpos τ hz_nonpos,
      memberOptNetCons_def, ← benchmarkSurplus_def]
    exact benchOptDemand_optimal τ (m i) hfeas (memberOptDemand (m i) τ.piMinus (b i)) hsched
  exact le_antisymm hle (individual_rationality τ m b i hfeas)

/-! ## Centralized Community Maximum Welfare (`lem:CentralizedWelfare`) -/

/-- Optimal centralized community device consumption schedule across the three aggregate
generation regions. -/
noncomputable def centralOptDemand {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι) (k : κ) : ℝ :=
  if ∑ j : ι, b j < dnemSigma1 τ m b then
    memberOptDemand (m i) τ.piPlus (b i) k
  else if ∑ j : ι, b j ≤ dnemSigma2 τ m b then
    memberOptDemand (m i) (dnemClearingPrice τ m b) (b i) k
  else
    memberOptDemand (m i) τ.piMinus (b i) k

lemma centralOptDemand_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι) (k : κ) :
    centralOptDemand τ m b i k =
      if ∑ j : ι, b j < dnemSigma1 τ m b then
        memberOptDemand (m i) τ.piPlus (b i) k
      else if ∑ j : ι, b j ≤ dnemSigma2 τ m b then
        memberOptDemand (m i) (dnemClearingPrice τ m b) (b i) k
      else
        memberOptDemand (m i) τ.piMinus (b i) k := by
  rfl

/-- Under `dnemPrice`, the decentralized optimal member schedule coincides with `centralOptDemand`
across all three community generation regions. -/
lemma centralOptDemand_eq_memberOptDemand {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι) :
    centralOptDemand τ m b i = memberOptDemand (m i) (dnemPrice τ m b) (b i) := by
  ext k
  rw [centralOptDemand_def, dnemPrice_def]
  split_ifs <;> rfl

lemma centralOptDemand_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι)
    (hb : ∑ j : ι, b j < dnemSigma1 τ m b) :
    centralOptDemand τ m b i = memberOptDemand (m i) τ.piPlus (b i) := by
  rw [centralOptDemand_eq_memberOptDemand, dnemPrice_lt τ m b hb]

lemma centralOptDemand_mem_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι)
    (hb : ∑ j : ι, b j ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b)) :
    centralOptDemand τ m b i = memberOptDemand (m i) (dnemClearingPrice τ m b) (b i) := by
  rw [centralOptDemand_eq_memberOptDemand, dnemPrice_mem_Icc_zone τ m b hb]

lemma centralOptDemand_gt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (i : ι)
    (hb : dnemSigma2 τ m b < ∑ j : ι, b j) :
    centralOptDemand τ m b i = memberOptDemand (m i) τ.piMinus (b i) := by
  rw [centralOptDemand_eq_memberOptDemand, dnemPrice_gt τ m b hb]

/-- Feasibility of the centralized optimal schedule `centralOptDemand`. -/
theorem centralOptDemand_feasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    ∀ i : ι, (m i).IsFeasibleSchedule (b i) (centralOptDemand τ m b i) := by
  intro i
  rw [centralOptDemand_eq_memberOptDemand]
  exact memberOptDemand_feasible (m i) (dnemPrice τ m b) (b i) (hfeas i)

lemma sum_centralOptDemand_eq_agg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    ∑ i : ι, ∑ k : κ, centralOptDemand τ m b i k =
      dnemCommunityAgg m b (dnemPrice τ m b) := by
  rw [dnemCommunityAgg_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [centralOptDemand_eq_memberOptDemand]
  exact memberOptDemand_sum_eq_clamp (m i) (dnemPrice τ m b) (b i) (hfeas i)

/-- Three-piece aggregate consumption formula under `centralOptDemand`. -/
theorem centralOptDemand_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    (∑ j : ι, b j < dnemSigma1 τ m b →
      ∑ i : ι, ∑ k : κ, centralOptDemand τ m b i k = dnemSigma1 τ m b) ∧
    (∑ j : ι, b j ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b) →
      ∑ i : ι, ∑ k : κ, centralOptDemand τ m b i k = ∑ j : ι, b j) ∧
    (dnemSigma2 τ m b < ∑ j : ι, b j →
      ∑ i : ι, ∑ k : κ, centralOptDemand τ m b i k = dnemSigma2 τ m b) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [sum_centralOptDemand_eq_agg τ m b hfeas, dnemCommunityAgg_dnemPrice_lt τ m b h1]
  · rw [sum_centralOptDemand_eq_agg τ m b hfeas, dnemCommunityAgg_dnemPrice_mem_Icc τ m b h2]
  · rw [sum_centralOptDemand_eq_agg τ m b hfeas, dnemCommunityAgg_dnemPrice_gt τ m b h3]

/-- Aggregate community net consumption under `memberOptDemand` at the D-NEM price equals
`dnemCommunityAgg m b (dnemPrice τ m b) - ∑ i, b i`. -/
lemma sum_memberOptNetCons_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    ∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i) =
      dnemCommunityAgg m b (dnemPrice τ m b) - ∑ i : ι, b i := by
  rw [dnemCommunityAgg_sub_sum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact memberOptNetCons_eq_clamp (m i) (dnemPrice τ m b) (b i) (hfeas i)

/-- Three-piece formula for aggregate community net consumption under D-NEM: strictly positive
(importing) below `σ₁`, zero on `[σ₁, σ₂]`, and strictly negative (exporting) above `σ₂`. -/
lemma sum_memberOptNetCons_piecewise {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    (∑ j : ι, b j < dnemSigma1 τ m b →
      ∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i) =
        dnemSigma1 τ m b - ∑ i : ι, b i) ∧
    (∑ j : ι, b j ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b) →
      ∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i) = 0) ∧
    (dnemSigma2 τ m b < ∑ j : ι, b j →
      ∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i) =
        dnemSigma2 τ m b - ∑ i : ι, b i) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [sum_memberOptNetCons_eq τ m b hfeas, dnemCommunityAgg_dnemPrice_lt τ m b h1]
  · rw [sum_memberOptNetCons_eq τ m b hfeas, dnemCommunityAgg_dnemPrice_mem_Icc τ m b h2,
      sub_self]
  · rw [sum_memberOptNetCons_eq τ m b hfeas, dnemCommunityAgg_dnemPrice_gt τ m b h3]

private lemma sum_centralOptNetCons_eq_memberOpt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    ∑ i : ι, (m i).netCons (centralOptDemand τ m b i) (b i) =
      ∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [centralOptDemand_eq_memberOptDemand, memberOptNetCons_def]

private lemma dnemPrice_mul_sum_memberOptNetCons {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    dnemPrice τ m b * (∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
      τ.payment (∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i)) := by
  have hp := sum_memberOptNetCons_piecewise τ m b hfeas
  by_cases h1 : ∑ j : ι, b j < dnemSigma1 τ m b
  · rw [hp.1 h1, dnemPrice_lt τ m b h1, τ.payment_of_nonneg (sub_nonneg.mpr h1.le)]
  · push Not at h1
    by_cases h2 : ∑ j : ι, b j ≤ dnemSigma2 τ m b
    · rw [hp.2.1 ⟨h1, h2⟩, mul_zero, τ.payment_zero]
    · push Not at h2
      rw [hp.2.2 h2, dnemPrice_gt τ m b h2, τ.payment_of_neg (sub_neg.mpr h2)]

/-- Centralized community maximum welfare `communityWelfare τ m b (centralOptDemand τ m b)`. -/
noncomputable def centralOptWelfare {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) : ℝ :=
  communityWelfare τ m b (centralOptDemand τ m b)

lemma centralOptWelfare_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    centralOptWelfare τ m b = communityWelfare τ m b (centralOptDemand τ m b) := by rfl

/-- Three-piece formula for centralized community maximum welfare `centralOptWelfare τ m b`. -/
theorem centralOptWelfare_piecewise {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    (∑ j : ι, b j < dnemSigma1 τ m b →
      centralOptWelfare τ m b =
        (∑ i : ι, (m i).utility (memberOptDemand (m i) τ.piPlus (b i))) -
          τ.piPlus * (dnemSigma1 τ m b - ∑ i : ι, b i)) ∧
    (∑ j : ι, b j ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b) →
      centralOptWelfare τ m b =
        ∑ i : ι, (m i).utility (memberOptDemand (m i) (dnemClearingPrice τ m b) (b i))) ∧
    (dnemSigma2 τ m b < ∑ j : ι, b j →
      centralOptWelfare τ m b =
        (∑ i : ι, (m i).utility (memberOptDemand (m i) τ.piMinus (b i))) -
          τ.piMinus * (dnemSigma2 τ m b - ∑ i : ι, b i)) := by
  have hp := sum_memberOptNetCons_piecewise τ m b hfeas
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [centralOptWelfare_def, communityWelfare_def, sum_centralOptNetCons_eq_memberOpt,
      hp.1 h1, τ.payment_of_nonneg (sub_nonneg.mpr h1.le)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralOptDemand_lt τ m b i h1]
  · rw [centralOptWelfare_def, communityWelfare_def, sum_centralOptNetCons_eq_memberOpt,
      hp.2.1 h2, τ.payment_zero, sub_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralOptDemand_mem_Icc τ m b i h2]
  · rw [centralOptWelfare_def, communityWelfare_def, sum_centralOptNetCons_eq_memberOpt,
      hp.2.2 h3, τ.payment_of_neg (sub_neg.mpr h3)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralOptDemand_gt τ m b i h3]

/-- **Centralized welfare optimality**: `centralOptDemand` achieves the maximum community welfare
over all individually feasible schedules. -/
theorem centralOptDemand_optimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i))
    (d : ι → κ → ℝ) (hd : ∀ i : ι, (m i).IsFeasibleSchedule (b i) (d i)) :
    communityWelfare τ m b d ≤ centralOptWelfare τ m b := by
  set p := dnemPrice τ m b
  have hp_mem : p ∈ Icc τ.piMinus τ.piPlus := dnemPrice_mem_Icc τ m b
  have hsum_opt :
      (∑ i : ι, ((m i).utility (d i) - p * (m i).netCons (d i) (b i))) ≤
        ∑ i : ι, ((m i).utility (memberOptDemand (m i) p (b i)) -
          p * memberOptNetCons (m i) p (b i)) :=
    Finset.sum_le_sum fun i _ ↦ memberOptDemand_optimal (m i) p (b i) (hfeas i) (hd i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    at hsum_opt
  have hpay_d : p * (∑ i : ι, (m i).netCons (d i) (b i)) ≤
      τ.payment (∑ i : ι, (m i).netCons (d i) (b i)) :=
    τ.mul_le_payment hp_mem _
  have hpay_star := dnemPrice_mul_sum_memberOptNetCons τ m b hfeas
  have hutil_eq : ∑ i : ι, (m i).utility (memberOptDemand (m i) p (b i)) =
      ∑ i : ι, (m i).utility (centralOptDemand τ m b i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centralOptDemand_eq_memberOptDemand]
  rw [centralOptWelfare_def, communityWelfare_def, communityWelfare_def,
    sum_centralOptNetCons_eq_memberOpt]
  linarith

/-- The set of feasible centralized community welfare values is bounded above. -/
lemma centralOptWelfare_bddAbove {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    BddAbove {w : ℝ | ∃ d : ι → κ → ℝ,
      (∀ i : ι, (m i).IsFeasibleSchedule (b i) (d i)) ∧ w = communityWelfare τ m b d} := by
  refine ⟨centralOptWelfare τ m b, ?_⟩
  rintro w ⟨d, hd, rfl⟩
  have hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i) := fun i ↦
    ((m i).exists_feasibleSchedule_iff (b i)).mpr ⟨d i, hd i⟩
  exact centralOptDemand_optimal τ m b hfeas d hd

/-- Maximum centralized community welfare `centralOptWelfare` equals the supremum over all
individually feasible schedules. -/
theorem centralOptWelfare_eq_sSup {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    centralOptWelfare τ m b =
      sSup {w : ℝ | ∃ d : ι → κ → ℝ,
        (∀ i : ι, (m i).IsFeasibleSchedule (b i) (d i)) ∧ w = communityWelfare τ m b d} := by
  apply le_antisymm
  · refine le_csSup (centralOptWelfare_bddAbove τ m b) ?_
    exact ⟨centralOptDemand τ m b, centralOptDemand_feasible τ m b hfeas,
      (centralOptWelfare_def τ m b).symm⟩
  · refine csSup_le ⟨centralOptWelfare τ m b,
      ⟨centralOptDemand τ m b, centralOptDemand_feasible τ m b hfeas,
        (centralOptWelfare_def τ m b).symm⟩⟩ ?_
    rintro w ⟨d, hd, rfl⟩
    exact centralOptDemand_optimal τ m b hfeas d hd

/-! ## Theorem 2: Decentralized Welfare Optimality & Profit Neutrality (`thm:MktEff`) -/

/-- Three-piece aggregate community member payment formula under operating-envelopes-aware
D-NEM. -/
theorem dnem_payment_sum_piecewise {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    (∑ j : ι, b j < dnemSigma1 τ m b →
      ∑ i : ι, (dnemMechanism τ m).payment i b
          (memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
        τ.piPlus * (dnemSigma1 τ m b - ∑ i : ι, b i)) ∧
    (∑ j : ι, b j ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b) →
      ∑ i : ι, (dnemMechanism τ m).payment i b
          (memberOptNetCons (m i) (dnemPrice τ m b) (b i)) = 0) ∧
    (dnemSigma2 τ m b < ∑ j : ι, b j →
      ∑ i : ι, (dnemMechanism τ m).payment i b
          (memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
        τ.piMinus * (dnemSigma2 τ m b - ∑ i : ι, b i)) := by
  have hp := sum_memberOptNetCons_piecewise τ m b hfeas
  have hsum :
      ∑ i : ι, (dnemMechanism τ m).payment i b
          (memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
        dnemPrice τ m b * ∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dnemMechanism_payment]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [hsum, hp.1 h1, dnemPrice_lt τ m b h1]
  · rw [hsum, hp.2.1 h2, mul_zero]
  · rw [hsum, hp.2.2 h3, dnemPrice_gt τ m b h3]

/-- Three-piece DSO PCC payment formula under operating-envelopes-aware D-NEM. -/
theorem dnem_dso_payment_piecewise {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    (∑ j : ι, b j < dnemSigma1 τ m b →
      τ.payment (∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
        τ.piPlus * (dnemSigma1 τ m b - ∑ i : ι, b i)) ∧
    (∑ j : ι, b j ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b) →
      τ.payment (∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i)) = 0) ∧
    (dnemSigma2 τ m b < ∑ j : ι, b j →
      τ.payment (∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
        τ.piMinus * (dnemSigma2 τ m b - ∑ i : ι, b i)) := by
  have hp := sum_memberOptNetCons_piecewise τ m b hfeas
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [hp.1 h1, τ.payment_of_nonneg (sub_nonneg.mpr h1.le)]
  · rw [hp.2.1 h2, τ.payment_zero]
  · rw [hp.2.2 h3, τ.payment_of_neg (sub_neg.mpr h3)]

/-- Profit neutrality of the operating-envelopes-aware D-NEM mechanism: aggregate member
payments equal the DSO NEM X bill at the PCC. -/
theorem dnem_profit_neutrality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    ∑ i : ι, (dnemMechanism τ m).payment i b
        (memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
      τ.payment (∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i)) := by
  have hsum :
      ∑ i : ι, (dnemMechanism τ m).payment i b
          (memberOptNetCons (m i) (dnemPrice τ m b) (b i)) =
        dnemPrice τ m b * ∑ i : ι, memberOptNetCons (m i) (dnemPrice τ m b) (b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dnemMechanism_payment]
  rw [hsum]
  exact dnemPrice_mul_sum_memberOptNetCons τ m b hfeas

/-- **Aggregate surplus equals maximum welfare**: the sum of member optimal surpluses under
operating-envelopes-aware D-NEM equals the centralized maximum community welfare. -/
theorem aggregate_memberOptSurplus_eq_centralOptWelfare {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    ∑ i : ι, memberOptSurplus τ m i b = centralOptWelfare τ m b := by
  have hLHS : ∑ i : ι, memberOptSurplus τ m i b =
      (∑ i : ι, (m i).utility (centralOptDemand τ m b i)) -
        ∑ i : ι, (dnemMechanism τ m).payment i b
          (memberOptNetCons (m i) (dnemPrice τ m b) (b i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [memberOptSurplus_def, memberSurplus_def, centralOptDemand_eq_memberOptDemand,
      ← memberOptNetCons_def]
  rw [hLHS, dnem_profit_neutrality τ m b hfeas, centralOptWelfare_def, communityWelfare_def,
    sum_centralOptNetCons_eq_memberOpt]

/-- **Aggregate surplus equals supremum community welfare**: the sum of member optimal surpluses
under D-NEM equals `sSup` over all individually feasible centralized schedules. -/
theorem aggregate_memberOptSurplus_eq_sSup {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    ∑ i : ι, memberOptSurplus τ m i b =
      sSup {w : ℝ | ∃ d : ι → κ → ℝ,
        (∀ i : ι, (m i).IsFeasibleSchedule (b i) (d i)) ∧ w = communityWelfare τ m b d} := by
  rw [aggregate_memberOptSurplus_eq_centralOptWelfare τ m b hfeas,
    centralOptWelfare_eq_sSup τ m b hfeas]

/-- **Decentralized welfare optimality**: `dnemMechanism` paired with the member optimal policy
`memberOptDemand` satisfies `IsDecentralizedWelfareOptimal`. -/
theorem decentralized_welfare_optimality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    IsDecentralizedWelfareOptimal τ m b (dnemMechanism τ m)
      (fun i ↦ memberOptDemand (m i) (dnemPrice τ m b) (b i)) := by
  rw [isDecentralizedWelfareOptimal_iff]
  have hsum_sur :
      ∑ i : ι, memberSurplus (dnemMechanism τ m) i (m i) b
          (memberOptDemand (m i) (dnemPrice τ m b) (b i)) =
        centralOptWelfare τ m b := by
    rw [← aggregate_memberOptSurplus_eq_centralOptWelfare τ m b hfeas]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← memberOptSurplus_def]
  have hwelfare_eq :
      communityWelfare τ m b (fun i ↦ memberOptDemand (m i) (dnemPrice τ m b) (b i)) =
        centralOptWelfare τ m b := by
    rw [centralOptWelfare_def]
    congr 1
    ext i k
    exact (congrFun (centralOptDemand_eq_memberOptDemand τ m b i) k).symm
  refine ⟨fun i ↦ memberOptDemand_feasible (m i) (dnemPrice τ m b) (b i) (hfeas i),
    fun i d hd ↦ ?_, fun d hd ↦ ?_, ?_⟩
  · rw [← memberOptSurplus_def]
    exact memberOptSurplus_optimal τ m i b (hfeas i) hd
  · rw [hsum_sur]
    exact centralOptDemand_optimal τ m b hfeas d hd
  · rw [hsum_sur, hwelfare_eq]

/-- Aggregate community welfare gain over standalone benchmarks is nonnegative whenever all
members have feasible generation. -/
theorem aggregate_memberOptSurplus_ge_sum_benchOptSurplus {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    ∑ i : ι, benchOptSurplus τ (m i) (b i) ≤ centralOptWelfare τ m b := by
  rw [← aggregate_memberOptSurplus_eq_centralOptWelfare τ m b hfeas]
  exact Finset.sum_le_sum fun i _ ↦ individual_rationality τ m b i (hfeas i)

/-! ## Theorem 3: Conformity with Generalized Cost-Causation (`thm:equity`) -/

/-- Equal treatment of equals for the operating-envelopes-aware D-NEM mechanism. -/
lemma dnem_equal_treatment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (z : ι → ℝ) :
    ∀ i j : ι, z i = z j →
      (dnemMechanism τ m).payment i b (z i) = (dnemMechanism τ m).payment j b (z j) := by
  intro i j hij
  rw [dnemMechanism_payment, dnemMechanism_payment, hij]

/-- Monotonicity of member payments in same-sign net consumption magnitude for D-NEM. -/
lemma dnem_monotonicity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (z : ι → ℝ) :
    ∀ i j : ι, |z j| ≤ |z i| → 0 ≤ z i * z j →
      |(dnemMechanism τ m).payment j b (z j)| ≤ |(dnemMechanism τ m).payment i b (z i)| := by
  intro i j hle _
  rw [dnemMechanism_payment, dnemMechanism_payment, abs_mul, abs_mul,
    abs_of_nonneg (dnemPrice_nonneg τ m b)]
  exact mul_le_mul_of_nonneg_left hle (dnemPrice_nonneg τ m b)

/-- **Weak generalized cost-causation**: unconditionally for any `NemTariff` (`0 ≤ τ.piMinus`),
the operating-envelopes-aware D-NEM mechanism satisfies individual rationality, profit neutrality,
equal treatment, monotonicity, and weak cost-causation sign. -/
theorem dnem_weakGeneralizedCostCausation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) :
    WeakGeneralizedCostCausation τ (dnemMechanism τ m) b
      (fun i ↦ memberOptNetCons (m i) (dnemPrice τ m b) (b i))
      (fun i ↦ memberOptSurplus τ m i b)
      (fun i ↦ benchOptSurplus τ (m i) (b i)) where
  individual_rationality i := individual_rationality τ m b i (hfeas i)
  profit_neutrality := dnem_profit_neutrality τ m b hfeas
  equal_treatment := dnem_equal_treatment τ m b _
  monotonicity := dnem_monotonicity τ m b _
  cost_causation_sign_weak i := by
    rw [dnemMechanism_payment]
    exact ⟨fun hz ↦ mul_nonneg (dnemPrice_nonneg τ m b) hz.le,
      fun hz ↦ mul_nonpos_of_nonneg_of_nonpos (dnemPrice_nonneg τ m b) hz.le⟩

/-- **Strict generalized cost-causation at positive price**: whenever `0 < dnemPrice τ m b`, the
operating-envelopes-aware D-NEM mechanism satisfies all five `GeneralizedCostCausation`
conditions. -/
theorem dnem_generalizedCostCausation_of_price_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) (hpos : 0 < dnemPrice τ m b) :
    GeneralizedCostCausation τ (dnemMechanism τ m) b
      (fun i ↦ memberOptNetCons (m i) (dnemPrice τ m b) (b i))
      (fun i ↦ memberOptSurplus τ m i b)
      (fun i ↦ benchOptSurplus τ (m i) (b i)) where
  individual_rationality i := individual_rationality τ m b i (hfeas i)
  profit_neutrality := dnem_profit_neutrality τ m b hfeas
  equal_treatment := dnem_equal_treatment τ m b _
  monotonicity := dnem_monotonicity τ m b _
  cost_causation_sign i := by
    rw [dnemMechanism_payment]
    exact ⟨fun hz ↦ mul_pos hpos hz, fun hz ↦ mul_neg_of_pos_of_neg hpos hz⟩

/-- **Strict generalized cost-causation under positive export rate**: when `0 < τ.piMinus`,
the operating-envelopes-aware D-NEM mechanism satisfies all five `GeneralizedCostCausation`
conditions. -/
theorem dnem_generalizedCostCausation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hfeas : ∀ i : ι, (m i).IsFeasibleGen (b i)) (hpi : 0 < τ.piMinus) :
    GeneralizedCostCausation τ (dnemMechanism τ m) b
      (fun i ↦ memberOptNetCons (m i) (dnemPrice τ m b) (b i))
      (fun i ↦ memberOptSurplus τ m i b)
      (fun i ↦ benchOptSurplus τ (m i) (b i)) :=
  dnem_generalizedCostCausation_of_price_pos τ m b hfeas
    (dnemPrice_pos_of_piMinus_pos τ m b hpi)

end Papers.arxiv_2310_07157
