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

public import Papers.arxiv_2310_07157.Model

/-!
# Standalone Benchmark Prosumer Optimal Response and Surplus

This module formalizes the standalone DSO-prosumer benchmark problem and Lemma 2
(`lem:BenchmarkSur`) from Section II-D and Appendix A (`BenchmarkLemV2.tex`) of
`arXiv:2310.07157v1`, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2310.07157».benchDelta1`..`benchDelta4`: the four renewable-generation
  thresholds (`eq:sigma2`, `eq:sigma3`) partitioning the standalone benchmark policy into five
  regimes.
- `Papers.«arxiv-2310.07157».benchMuPlus`, `benchMuZero`, `benchMuMinus`: canonical shadow prices
  for the import-envelope-binding, self-consumption, and export-envelope-binding zones.
- `Papers.«arxiv-2310.07157».benchOptPrice`, `benchOptDemand`, `benchOptNetCons`,
  `benchOptSurplus`: five-zone optimal benchmark shadow price, device consumption vector
  (`eq:OptConsStandalone`), net consumption, and maximum surplus (`eq:OptSStandalone`).
- `Papers.«arxiv-2310.07157».benchOptDemand_feasible`, `benchOptDemand_optimal`, and
  `benchOptSurplus_monotoneOn`: feasibility, global optimality (Lemma 2), and monotonicity of
  optimal standalone benchmark surplus in renewable generation `b` (`ECmodel.tex`).

## Source correspondence

- `ECmodel.tex` §II-D (`eq:SurplusBench`, `eq:BenchmarkProblem`, monotonicity of
  `S^{*,NEM}_i(b_i)`).
- `appendixAV2/BenchmarkLemV2.tex` (`lem:BenchmarkSur`, `eq:sigma2`, `eq:sigma3`,
  `eq:OptConsStandalone`, `eq:OptSStandalone`).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset

private lemma nemPayment_of_nonpos (τ : NemTariff) {z : ℝ} (hz : z ≤ 0) :
    τ.payment z = τ.piMinus * z := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · rw [τ.payment_zero, mul_zero]
  · exact τ.payment_of_neg hlt

variable {κ : Type*} [Fintype κ]

/-! ### Benchmark Thresholds (`eq:sigma2`, `eq:sigma3`) -/

/-- Second benchmark generation threshold `Δ₂ = m.clampedResponse τ.piPlus`. -/
noncomputable def benchDelta2 (τ : NemTariff) (m : Prosumer κ) : ℝ :=
  m.clampedResponse τ.piPlus

lemma benchDelta2_def (τ : NemTariff) (m : Prosumer κ) :
    benchDelta2 τ m = m.clampedResponse τ.piPlus := by rfl

/-- First benchmark generation threshold `Δ₁ = Δ₂ - m.zMax`. -/
noncomputable def benchDelta1 (τ : NemTariff) (m : Prosumer κ) : ℝ :=
  benchDelta2 τ m - m.zMax

lemma benchDelta1_def (τ : NemTariff) (m : Prosumer κ) :
    benchDelta1 τ m = benchDelta2 τ m - m.zMax := by rfl

/-- Third benchmark generation threshold `Δ₃ = m.clampedResponse τ.piMinus`. -/
noncomputable def benchDelta3 (τ : NemTariff) (m : Prosumer κ) : ℝ :=
  m.clampedResponse τ.piMinus

lemma benchDelta3_def (τ : NemTariff) (m : Prosumer κ) :
    benchDelta3 τ m = m.clampedResponse τ.piMinus := by rfl

/-- Fourth benchmark generation threshold `Δ₄ = Δ₃ - m.zMin`. -/
noncomputable def benchDelta4 (τ : NemTariff) (m : Prosumer κ) : ℝ :=
  benchDelta3 τ m - m.zMin

lemma benchDelta4_def (τ : NemTariff) (m : Prosumer κ) :
    benchDelta4 τ m = benchDelta3 τ m - m.zMin := by rfl

lemma benchDelta1_le_benchDelta2 (τ : NemTariff) (m : Prosumer κ) :
    benchDelta1 τ m ≤ benchDelta2 τ m := by
  rw [benchDelta1_def]
  linarith [m.zMax_nonneg]

lemma benchDelta2_le_benchDelta3 (τ : NemTariff) (m : Prosumer κ) :
    benchDelta2 τ m ≤ benchDelta3 τ m := by
  rw [benchDelta2_def, benchDelta3_def]
  exact m.clampedResponse_antitone τ.piMinus_le_piPlus

lemma benchDelta3_le_benchDelta4 (τ : NemTariff) (m : Prosumer κ) :
    benchDelta3 τ m ≤ benchDelta4 τ m := by
  rw [benchDelta4_def]
  linarith [m.zMin_nonpos]

lemma benchDelta1_le_benchDelta3 (τ : NemTariff) (m : Prosumer κ) :
    benchDelta1 τ m ≤ benchDelta3 τ m :=
  (benchDelta1_le_benchDelta2 τ m).trans (benchDelta2_le_benchDelta3 τ m)

lemma benchDelta2_le_benchDelta4 (τ : NemTariff) (m : Prosumer κ) :
    benchDelta2 τ m ≤ benchDelta4 τ m :=
  (benchDelta2_le_benchDelta3 τ m).trans (benchDelta3_le_benchDelta4 τ m)

lemma benchDelta1_le_benchDelta4 (τ : NemTariff) (m : Prosumer κ) :
    benchDelta1 τ m ≤ benchDelta4 τ m :=
  (benchDelta1_le_benchDelta3 τ m).trans (benchDelta3_le_benchDelta4 τ m)

lemma totalDMin_le_benchDelta2 (τ : NemTariff) (m : Prosumer κ) :
    m.totalDMin ≤ benchDelta2 τ m := by
  rw [benchDelta2_def]
  exact (m.clampedResponse_mem_Icc τ.piPlus).1

lemma benchDelta3_le_totalDMax (τ : NemTariff) (m : Prosumer κ) :
    benchDelta3 τ m ≤ m.totalDMax := by
  rw [benchDelta3_def]
  exact (m.clampedResponse_mem_Icc τ.piMinus).2

lemma isFeasibleGen_of_mem_benchDelta1_benchDelta4 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta1 τ m) (benchDelta4 τ m)) :
    m.IsFeasibleGen b := by
  rw [m.isFeasibleGen_iff]
  have h1 : m.totalDMin ≤ benchDelta2 τ m := totalDMin_le_benchDelta2 τ m
  have h2 : benchDelta3 τ m ≤ m.totalDMax := benchDelta3_le_totalDMax τ m
  have h3 := hb.1
  have h4 := hb.2
  rw [benchDelta1_def] at h3
  rw [benchDelta4_def] at h4
  exact ⟨by linarith, by linarith⟩

lemma isFeasibleGen_of_le_benchDelta1 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hlo : m.totalDMin - b ≤ m.zMax) (hb : b ≤ benchDelta1 τ m) :
    m.IsFeasibleGen b := by
  rw [m.isFeasibleGen_iff]
  have hmax : benchDelta2 τ m ≤ m.totalDMax := by
    rw [benchDelta2_def]
    exact (m.clampedResponse_mem_Icc τ.piPlus).2
  rw [benchDelta1_def] at hb
  exact ⟨hlo, by linarith [m.zMin_le_zMax]⟩

lemma isFeasibleGen_of_benchDelta4_le (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hhi : m.zMin ≤ m.totalDMax - b) (hb : benchDelta4 τ m ≤ b) :
    m.IsFeasibleGen b := by
  rw [m.isFeasibleGen_iff]
  have hmin : m.totalDMin ≤ benchDelta3 τ m := by
    rw [benchDelta3_def]
    exact (m.clampedResponse_mem_Icc τ.piMinus).1
  rw [benchDelta4_def] at hb
  exact ⟨by linarith [m.zMin_le_zMax], hhi⟩

/-! ### Zone Shadow Prices (`BenchmarkLemV2.tex`) -/

/-- Import-envelope-binding benchmark shadow price `μ⁺(b)`. -/
noncomputable def benchMuPlus (τ : NemTariff) (m : Prosumer κ) (b : ℝ) : ℝ :=
  shadowPrice m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
    τ.piPlus (m.satPriceHi τ.piPlus) (m.zMax + b)

lemma benchMuPlus_def (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    benchMuPlus τ m b =
      shadowPrice m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
        τ.piPlus (m.satPriceHi τ.piPlus) (m.zMax + b) := by rfl

/-- Self-consumption benchmark shadow price `μ⁰(b)`. -/
noncomputable def benchMuZero (τ : NemTariff) (m : Prosumer κ) (b : ℝ) : ℝ :=
  shadowPrice m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
    τ.piMinus τ.piPlus b

lemma benchMuZero_def (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    benchMuZero τ m b =
      shadowPrice m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
        τ.piMinus τ.piPlus b := by rfl

/-- Export-envelope-binding benchmark shadow price `μ⁻(b)`. -/
noncomputable def benchMuMinus (τ : NemTariff) (m : Prosumer κ) (b : ℝ) : ℝ :=
  shadowPrice m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
    (m.satPriceLo τ.piMinus) τ.piMinus (m.zMin + b)

lemma benchMuMinus_def (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    benchMuMinus τ m b =
      shadowPrice m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
        (m.satPriceLo τ.piMinus) τ.piMinus (m.zMin + b) := by rfl

/-- Specification of `benchMuPlus`: when `totalDMin - b ≤ zMax` and `b ≤ Δ₁`,
`π⁺ ≤ μ⁺(b)` and total clamped response at `μ⁺(b)` equals `zMax + b`. -/
lemma benchMuPlus_spec (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hlo : m.totalDMin - b ≤ m.zMax) (hhi : b ≤ benchDelta1 τ m) :
    τ.piPlus ≤ benchMuPlus τ m b ∧ m.clampedResponse (benchMuPlus τ m b) = m.zMax + b := by
  have hT_lo : aggClampedDemand m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
      (m.satPriceHi τ.piPlus) ≤ m.zMax + b := by
    rw [← m.clampedResponse_def]
    exact (m.clampedResponse_satPriceHi τ.piPlus).trans (by linarith)
  have hT_hi : m.zMax + b ≤ aggClampedDemand m.dMin m.dMax
      (fun k ↦ (m.device k).invMarginal) τ.piPlus := by
    rw [← m.clampedResponse_def, ← benchDelta2_def]
    rw [benchDelta1_def] at hhi
    linarith
  have hspec := shadowPrice_spec m.dMin m.dMax
    (fun k ↦ (m.device k).invMarginal_cont) (m.le_satPriceHi τ.piPlus) hT_lo hT_hi
  rw [← benchMuPlus_def, ← m.clampedResponse_def] at hspec
  exact ⟨hspec.1.1, hspec.2⟩

/-- Specification of `benchMuZero`: when `b ∈ [Δ₂, Δ₃]`, `μ⁰(b) ∈ [π⁻, π⁺]` and total
clamped response at `μ⁰(b)` equals `b`. -/
lemma benchMuZero_spec (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta2 τ m) (benchDelta3 τ m)) :
    benchMuZero τ m b ∈ Icc τ.piMinus τ.piPlus ∧ m.clampedResponse (benchMuZero τ m b) = b := by
  have hT_lo : aggClampedDemand m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
      τ.piPlus ≤ b := by
    rw [← m.clampedResponse_def, ← benchDelta2_def]
    exact hb.1
  have hT_hi : b ≤ aggClampedDemand m.dMin m.dMax
      (fun k ↦ (m.device k).invMarginal) τ.piMinus := by
    rw [← m.clampedResponse_def, ← benchDelta3_def]
    exact hb.2
  have hspec := shadowPrice_spec m.dMin m.dMax
    (fun k ↦ (m.device k).invMarginal_cont) τ.piMinus_le_piPlus hT_lo hT_hi
  rw [← benchMuZero_def, ← m.clampedResponse_def] at hspec
  exact hspec

/-- Specification of `benchMuMinus`: when `zMin ≤ totalDMax - b` and `Δ₄ ≤ b`,
`μ⁻(b) ≤ π⁻` and total clamped response at `μ⁻(b)` equals `zMin + b`. -/
lemma benchMuMinus_spec (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hlo : m.zMin ≤ m.totalDMax - b) (hhi : benchDelta4 τ m ≤ b) :
    benchMuMinus τ m b ≤ τ.piMinus ∧ m.clampedResponse (benchMuMinus τ m b) = m.zMin + b := by
  have hT_lo : aggClampedDemand m.dMin m.dMax (fun k ↦ (m.device k).invMarginal)
      τ.piMinus ≤ m.zMin + b := by
    rw [← m.clampedResponse_def, ← benchDelta3_def]
    rw [benchDelta4_def] at hhi
    linarith
  have hT_hi : m.zMin + b ≤ aggClampedDemand m.dMin m.dMax
      (fun k ↦ (m.device k).invMarginal) (m.satPriceLo τ.piMinus) := by
    rw [← m.clampedResponse_def]
    exact (by linarith : m.zMin + b ≤ m.totalDMax).trans (m.clampedResponse_satPriceLo τ.piMinus)
  have hspec := shadowPrice_spec m.dMin m.dMax
    (fun k ↦ (m.device k).invMarginal_cont) (m.satPriceLo_le τ.piMinus) hT_lo hT_hi
  rw [← benchMuMinus_def, ← m.clampedResponse_def] at hspec
  exact ⟨hspec.1.2, hspec.2⟩

/-! ### Five-Zone Optimal Consumption, Net Consumption, and Surplus -/

/-- Five-zone benchmark shadow price across the generation intervals partitioned by `Δ₁`–`Δ₄`. -/
noncomputable def benchOptPrice (τ : NemTariff) (m : Prosumer κ) (b : ℝ) : ℝ :=
  if b ≤ benchDelta1 τ m then benchMuPlus τ m b
  else if b ≤ benchDelta2 τ m then τ.piPlus
  else if b ≤ benchDelta3 τ m then benchMuZero τ m b
  else if b ≤ benchDelta4 τ m then τ.piMinus
  else benchMuMinus τ m b

lemma benchOptPrice_def (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    benchOptPrice τ m b =
      if b ≤ benchDelta1 τ m then benchMuPlus τ m b
      else if b ≤ benchDelta2 τ m then τ.piPlus
      else if b ≤ benchDelta3 τ m then benchMuZero τ m b
      else if b ≤ benchDelta4 τ m then τ.piMinus
      else benchMuMinus τ m b := by rfl

/-- Optimal standalone benchmark device consumption vector at generation `b`. -/
noncomputable def benchOptDemand (τ : NemTariff) (m : Prosumer κ) (b : ℝ) (k : κ) : ℝ :=
  clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal (benchOptPrice τ m b)

lemma benchOptDemand_def (τ : NemTariff) (m : Prosumer κ) (b : ℝ) (k : κ) :
    benchOptDemand τ m b k =
      clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal
        (benchOptPrice τ m b) := by rfl

/-- Optimal standalone benchmark net consumption `m.netCons (benchOptDemand τ m b) b`. -/
noncomputable def benchOptNetCons (τ : NemTariff) (m : Prosumer κ) (b : ℝ) : ℝ :=
  m.netCons (benchOptDemand τ m b) b

lemma benchOptNetCons_def (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    benchOptNetCons τ m b = m.netCons (benchOptDemand τ m b) b := by rfl

/-- Optimal standalone benchmark surplus `benchmarkSurplus τ m b (benchOptDemand τ m b)`. -/
noncomputable def benchOptSurplus (τ : NemTariff) (m : Prosumer κ) (b : ℝ) : ℝ :=
  benchmarkSurplus τ m b (benchOptDemand τ m b)

lemma benchOptSurplus_def (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    benchOptSurplus τ m b = benchmarkSurplus τ m b (benchOptDemand τ m b) := by rfl

lemma sum_benchOptDemand_eq (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    ∑ k : κ, benchOptDemand τ m b k = m.clampedResponse (benchOptPrice τ m b) := by
  rw [m.clampedResponse_def, aggClampedDemand_def]
  exact Finset.sum_congr rfl fun k _ ↦ benchOptDemand_def τ m b k

lemma benchOptNetCons_eq_clampedResponse_sub (τ : NemTariff) (m : Prosumer κ) (b : ℝ) :
    benchOptNetCons τ m b = m.clampedResponse (benchOptPrice τ m b) - b := by
  rw [benchOptNetCons_def, m.netCons_def, sum_benchOptDemand_eq]

private lemma benchOptDemand_eq_of_clampedResponse_eq (τ : NemTariff) (m : Prosumer κ)
    {b p : ℝ} (h : m.clampedResponse (benchOptPrice τ m b) = m.clampedResponse p) :
    benchOptDemand τ m b =
      fun k ↦ clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal p := by
  funext k
  rw [benchOptDemand_def]
  rw [m.clampedResponse_def, m.clampedResponse_def] at h
  exact clampedDemand_eq_of_aggClampedDemand_eq m.dMin m.dMax
    (fun j ↦ (m.device j).invMarginal_antitone) h k

private lemma clampedResponse_benchOptPrice_zone1 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hlo : m.totalDMin - b ≤ m.zMax) (hb : b ≤ benchDelta1 τ m) :
    m.clampedResponse (benchOptPrice τ m b) = m.zMax + b := by
  have hp : benchOptPrice τ m b = benchMuPlus τ m b := by
    rw [benchOptPrice_def]
    split_ifs
    rfl
  rw [hp]
  exact (benchMuPlus_spec τ m hlo hb).2

private lemma clampedResponse_benchOptPrice_zone2 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta1 τ m) (benchDelta2 τ m)) :
    m.clampedResponse (benchOptPrice τ m b) = benchDelta2 τ m := by
  by_cases h1 : b ≤ benchDelta1 τ m
  · have hEq : b = benchDelta1 τ m := le_antisymm h1 hb.1
    have hlo : m.totalDMin - b ≤ m.zMax := by
      have hmin := totalDMin_le_benchDelta2 τ m
      rw [hEq, benchDelta1_def]
      linarith
    rw [clampedResponse_benchOptPrice_zone1 τ m hlo h1, hEq, benchDelta1_def]
    ring
  · have hp : benchOptPrice τ m b = τ.piPlus := by
      rw [benchOptPrice_def]
      split_ifs <;> first | rfl | exact absurd hb.2 ‹_›
    rw [hp, ← benchDelta2_def]

private lemma clampedResponse_benchOptPrice_zone3 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta2 τ m) (benchDelta3 τ m)) :
    m.clampedResponse (benchOptPrice τ m b) = b := by
  by_cases h2 : b ≤ benchDelta2 τ m
  · have hEq : b = benchDelta2 τ m := le_antisymm h2 hb.1
    have hmem : b ∈ Icc (benchDelta1 τ m) (benchDelta2 τ m) :=
      ⟨(benchDelta1_le_benchDelta2 τ m).trans hb.1, h2⟩
    rw [clampedResponse_benchOptPrice_zone2 τ m hmem, hEq]
  · have h1 : ¬ b ≤ benchDelta1 τ m :=
      fun h ↦ h2 (h.trans (benchDelta1_le_benchDelta2 τ m))
    have hp : benchOptPrice τ m b = benchMuZero τ m b := by
      rw [benchOptPrice_def]
      split_ifs <;> first | rfl | exact absurd hb.2 ‹_›
    rw [hp]
    exact (benchMuZero_spec τ m hb).2

private lemma clampedResponse_benchOptPrice_zone4 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta3 τ m) (benchDelta4 τ m)) :
    m.clampedResponse (benchOptPrice τ m b) = benchDelta3 τ m := by
  by_cases h3 : b ≤ benchDelta3 τ m
  · have hEq : b = benchDelta3 τ m := le_antisymm h3 hb.1
    have hmem : b ∈ Icc (benchDelta2 τ m) (benchDelta3 τ m) :=
      ⟨(benchDelta2_le_benchDelta3 τ m).trans hb.1, h3⟩
    rw [clampedResponse_benchOptPrice_zone3 τ m hmem, hEq]
  · have h1 : ¬ b ≤ benchDelta1 τ m :=
      fun h ↦ h3 (h.trans (benchDelta1_le_benchDelta3 τ m))
    have h2 : ¬ b ≤ benchDelta2 τ m :=
      fun h ↦ h3 (h.trans (benchDelta2_le_benchDelta3 τ m))
    have hp : benchOptPrice τ m b = τ.piMinus := by
      rw [benchOptPrice_def]
      split_ifs <;> first | rfl | exact absurd hb.2 ‹_›
    rw [hp, ← benchDelta3_def]

private lemma clampedResponse_benchOptPrice_zone5 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hhi : m.zMin ≤ m.totalDMax - b) (hb : benchDelta4 τ m ≤ b) :
    m.clampedResponse (benchOptPrice τ m b) = m.zMin + b := by
  by_cases h4 : b ≤ benchDelta4 τ m
  · have hEq : b = benchDelta4 τ m := le_antisymm h4 hb
    have hmem : b ∈ Icc (benchDelta3 τ m) (benchDelta4 τ m) :=
      ⟨(benchDelta3_le_benchDelta4 τ m).trans hb, h4⟩
    rw [clampedResponse_benchOptPrice_zone4 τ m hmem, hEq, benchDelta4_def]
    ring
  · have h1 : ¬ b ≤ benchDelta1 τ m :=
      fun h ↦ h4 (h.trans (benchDelta1_le_benchDelta4 τ m))
    have h2 : ¬ b ≤ benchDelta2 τ m :=
      fun h ↦ h4 (h.trans (benchDelta2_le_benchDelta4 τ m))
    have h3 : ¬ b ≤ benchDelta3 τ m :=
      fun h ↦ h4 (h.trans (benchDelta3_le_benchDelta4 τ m))
    have hp : benchOptPrice τ m b = benchMuMinus τ m b := by
      rw [benchOptPrice_def]
      split_ifs
      rfl
    rw [hp]
    exact (benchMuMinus_spec τ m hhi hb).2

/-- Optimal benchmark demand in the import-envelope-binding regime `b ≤ Δ₁`. -/
theorem benchOptDemand_of_le_benchDelta1 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ≤ benchDelta1 τ m) :
    benchOptDemand τ m b =
      fun k ↦ clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal
        (benchMuPlus τ m b) := by
  funext k
  have hp : benchOptPrice τ m b = benchMuPlus τ m b := by
    rw [benchOptPrice_def]
    split_ifs
    rfl
  rw [benchOptDemand_def, hp]

/-- Optimal benchmark demand in the unconstrained import regime `b ∈ [Δ₁, Δ₂]`. -/
theorem benchOptDemand_of_mem_benchDelta1_benchDelta2 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta1 τ m) (benchDelta2 τ m)) :
    benchOptDemand τ m b =
      fun k ↦ clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal τ.piPlus := by
  refine benchOptDemand_eq_of_clampedResponse_eq τ m ?_
  rw [clampedResponse_benchOptPrice_zone2 τ m hb, ← benchDelta2_def]

/-- Optimal benchmark demand in the self-consumption regime `b ∈ [Δ₂, Δ₃]`. -/
theorem benchOptDemand_of_mem_benchDelta2_benchDelta3 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta2 τ m) (benchDelta3 τ m)) :
    benchOptDemand τ m b =
      fun k ↦ clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal
        (benchMuZero τ m b) := by
  refine benchOptDemand_eq_of_clampedResponse_eq τ m ?_
  rw [clampedResponse_benchOptPrice_zone3 τ m hb, (benchMuZero_spec τ m hb).2]

/-- Optimal benchmark demand in the unconstrained export regime `b ∈ [Δ₃, Δ₄]`. -/
theorem benchOptDemand_of_mem_benchDelta3_benchDelta4 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta3 τ m) (benchDelta4 τ m)) :
    benchOptDemand τ m b =
      fun k ↦ clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal τ.piMinus := by
  refine benchOptDemand_eq_of_clampedResponse_eq τ m ?_
  rw [clampedResponse_benchOptPrice_zone4 τ m hb, ← benchDelta3_def]

/-- Optimal benchmark demand in the export-envelope-binding regime `Δ₄ ≤ b`. -/
theorem benchOptDemand_of_benchDelta4_le (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : benchDelta4 τ m ≤ b) :
    benchOptDemand τ m b =
      fun k ↦ clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal
        (benchMuMinus τ m b) := by
  by_cases h4 : b ≤ benchDelta4 τ m
  · have hEq : b = benchDelta4 τ m := le_antisymm h4 hb
    have hhi : m.zMin ≤ m.totalDMax - b := by
      have hmax := benchDelta3_le_totalDMax τ m
      rw [hEq, benchDelta4_def]
      linarith
    refine benchOptDemand_eq_of_clampedResponse_eq τ m ?_
    rw [clampedResponse_benchOptPrice_zone5 τ m hhi hb, (benchMuMinus_spec τ m hhi hb).2]
  · funext k
    have h1 : ¬ b ≤ benchDelta1 τ m :=
      fun h ↦ h4 (h.trans (benchDelta1_le_benchDelta4 τ m))
    have h2 : ¬ b ≤ benchDelta2 τ m :=
      fun h ↦ h4 (h.trans (benchDelta2_le_benchDelta4 τ m))
    have h3 : ¬ b ≤ benchDelta3 τ m :=
      fun h ↦ h4 (h.trans (benchDelta3_le_benchDelta4 τ m))
    have hp : benchOptPrice τ m b = benchMuMinus τ m b := by
      rw [benchOptPrice_def]
      split_ifs
      rfl
    rw [benchOptDemand_def, hp]

/-- Optimal benchmark net consumption in the import-envelope-binding regime `b ≤ Δ₁`. -/
theorem benchOptNetCons_of_le_benchDelta1 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hfeas : m.IsFeasibleGen b) (hb : b ≤ benchDelta1 τ m) :
    benchOptNetCons τ m b = m.zMax := by
  rw [benchOptNetCons_eq_clampedResponse_sub]
  rw [clampedResponse_benchOptPrice_zone1 τ m ((m.isFeasibleGen_iff b).mp hfeas).1 hb]
  ring

/-- Optimal benchmark net consumption in the unconstrained import regime `b ∈ [Δ₁, Δ₂]`. -/
theorem benchOptNetCons_of_mem_benchDelta1_benchDelta2 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta1 τ m) (benchDelta2 τ m)) :
    benchOptNetCons τ m b = benchDelta2 τ m - b := by
  rw [benchOptNetCons_eq_clampedResponse_sub, clampedResponse_benchOptPrice_zone2 τ m hb]

/-- Optimal benchmark net consumption in the self-consumption regime `b ∈ [Δ₂, Δ₃]`. -/
theorem benchOptNetCons_of_mem_benchDelta2_benchDelta3 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta2 τ m) (benchDelta3 τ m)) :
    benchOptNetCons τ m b = 0 := by
  rw [benchOptNetCons_eq_clampedResponse_sub, clampedResponse_benchOptPrice_zone3 τ m hb,
    sub_self]

/-- Optimal benchmark net consumption in the unconstrained export regime `b ∈ [Δ₃, Δ₄]`. -/
theorem benchOptNetCons_of_mem_benchDelta3_benchDelta4 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta3 τ m) (benchDelta4 τ m)) :
    benchOptNetCons τ m b = benchDelta3 τ m - b := by
  rw [benchOptNetCons_eq_clampedResponse_sub, clampedResponse_benchOptPrice_zone4 τ m hb]

/-- Optimal benchmark net consumption in the export-envelope-binding regime `Δ₄ ≤ b`. -/
theorem benchOptNetCons_of_benchDelta4_le (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hfeas : m.IsFeasibleGen b) (hb : benchDelta4 τ m ≤ b) :
    benchOptNetCons τ m b = m.zMin := by
  rw [benchOptNetCons_eq_clampedResponse_sub]
  rw [clampedResponse_benchOptPrice_zone5 τ m ((m.isFeasibleGen_iff b).mp hfeas).2 hb]
  ring

/-- Optimal benchmark surplus in the import-envelope-binding regime `b ≤ Δ₁`. -/
theorem benchOptSurplus_of_le_benchDelta1 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hfeas : m.IsFeasibleGen b) (hb : b ≤ benchDelta1 τ m) :
    benchOptSurplus τ m b =
      m.utility (fun k ↦
        clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal (benchMuPlus τ m b)) -
        τ.piPlus * m.zMax := by
  rw [benchOptSurplus_def, benchmarkSurplus_def, ← benchOptNetCons_def]
  rw [benchOptNetCons_of_le_benchDelta1 τ m hfeas hb, benchOptDemand_of_le_benchDelta1 τ m hb]
  rw [τ.payment_of_nonneg m.zMax_nonneg]

/-- Optimal benchmark surplus in the unconstrained import regime `b ∈ [Δ₁, Δ₂]`. -/
theorem benchOptSurplus_of_mem_benchDelta1_benchDelta2 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta1 τ m) (benchDelta2 τ m)) :
    benchOptSurplus τ m b =
      m.utility (fun k ↦
        clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal τ.piPlus) -
        τ.piPlus * (benchDelta2 τ m - b) := by
  rw [benchOptSurplus_def, benchmarkSurplus_def, ← benchOptNetCons_def]
  rw [benchOptNetCons_of_mem_benchDelta1_benchDelta2 τ m hb]
  rw [benchOptDemand_of_mem_benchDelta1_benchDelta2 τ m hb]
  rw [τ.payment_of_nonneg (sub_nonneg.mpr hb.2)]

/-- Optimal benchmark surplus in the self-consumption regime `b ∈ [Δ₂, Δ₃]`. -/
theorem benchOptSurplus_of_mem_benchDelta2_benchDelta3 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta2 τ m) (benchDelta3 τ m)) :
    benchOptSurplus τ m b =
      m.utility (fun k ↦
        clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal (benchMuZero τ m b)) := by
  rw [benchOptSurplus_def, benchmarkSurplus_def, ← benchOptNetCons_def]
  rw [benchOptNetCons_of_mem_benchDelta2_benchDelta3 τ m hb]
  rw [benchOptDemand_of_mem_benchDelta2_benchDelta3 τ m hb, τ.payment_zero, sub_zero]

/-- Optimal benchmark surplus in the unconstrained export regime `b ∈ [Δ₃, Δ₄]`. -/
theorem benchOptSurplus_of_mem_benchDelta3_benchDelta4 (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hb : b ∈ Icc (benchDelta3 τ m) (benchDelta4 τ m)) :
    benchOptSurplus τ m b =
      m.utility (fun k ↦
        clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal τ.piMinus) -
        τ.piMinus * (benchDelta3 τ m - b) := by
  rw [benchOptSurplus_def, benchmarkSurplus_def, ← benchOptNetCons_def]
  rw [benchOptNetCons_of_mem_benchDelta3_benchDelta4 τ m hb]
  rw [benchOptDemand_of_mem_benchDelta3_benchDelta4 τ m hb]
  rw [nemPayment_of_nonpos τ (sub_nonpos.mpr hb.1)]

/-- Optimal benchmark surplus in the export-envelope-binding regime `Δ₄ ≤ b`. -/
theorem benchOptSurplus_of_benchDelta4_le (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hfeas : m.IsFeasibleGen b) (hb : benchDelta4 τ m ≤ b) :
    benchOptSurplus τ m b =
      m.utility (fun k ↦
        clampedDemand (m.dMin k) (m.dMax k) (m.device k).invMarginal (benchMuMinus τ m b)) -
        τ.piMinus * m.zMin := by
  rw [benchOptSurplus_def, benchmarkSurplus_def, ← benchOptNetCons_def]
  rw [benchOptNetCons_of_benchDelta4_le τ m hfeas hb, benchOptDemand_of_benchDelta4_le τ m hb]
  rw [nemPayment_of_nonpos τ m.zMin_nonpos]

/-! ### Lemma 2 (`lem:BenchmarkSur`): Feasibility, Optimality, and Monotonicity -/

private lemma benchOptPrice_mul_sub_le_payment (τ : NemTariff) (m : Prosumer κ) {b z : ℝ}
    (hfeas : m.IsFeasibleGen b) (hz : z ∈ Icc m.zMin m.zMax) :
    benchOptPrice τ m b * (z - benchOptNetCons τ m b) ≤
      τ.payment z - τ.payment (benchOptNetCons τ m b) := by
  have hpiPlus_mem : τ.piPlus ∈ Icc τ.piMinus τ.piPlus := ⟨τ.piMinus_le_piPlus, le_rfl⟩
  have hpiMinus_mem : τ.piMinus ∈ Icc τ.piMinus τ.piPlus := ⟨le_rfl, τ.piMinus_le_piPlus⟩
  by_cases h1 : b ≤ benchDelta1 τ m
  · have hp : benchOptPrice τ m b = benchMuPlus τ m b := by
      rw [benchOptPrice_def]
      split_ifs
      rfl
    have hμ := (benchMuPlus_spec τ m ((m.isFeasibleGen_iff b).mp hfeas).1 h1).1
    have hzStar := benchOptNetCons_of_le_benchDelta1 τ m hfeas h1
    rw [hp, hzStar, τ.payment_of_nonneg m.zMax_nonneg]
    have hdiff : z - m.zMax ≤ 0 := sub_nonpos.mpr hz.2
    have h1' : benchMuPlus τ m b * (z - m.zMax) ≤ τ.piPlus * (z - m.zMax) :=
      mul_le_mul_of_nonpos_right hμ hdiff
    have h2' := τ.mul_le_payment hpiPlus_mem z
    linarith
  · push Not at h1
    by_cases h2 : b ≤ benchDelta2 τ m
    · have hp : benchOptPrice τ m b = τ.piPlus := by
        rw [benchOptPrice_def]
        split_ifs <;> first | rfl | linarith
      have hzStar := benchOptNetCons_of_mem_benchDelta1_benchDelta2 τ m ⟨h1.le, h2⟩
      rw [hp, hzStar, τ.payment_of_nonneg (sub_nonneg.mpr h2)]
      have hpay := τ.mul_le_payment hpiPlus_mem z
      linarith
    · push Not at h2
      by_cases h3 : b ≤ benchDelta3 τ m
      · have hp : benchOptPrice τ m b = benchMuZero τ m b := by
          rw [benchOptPrice_def]
          split_ifs <;> first | rfl | linarith
        have hμ := (benchMuZero_spec τ m ⟨h2.le, h3⟩).1
        have hzStar := benchOptNetCons_of_mem_benchDelta2_benchDelta3 τ m ⟨h2.le, h3⟩
        rw [hp, hzStar, τ.payment_zero, sub_zero, sub_zero]
        exact τ.mul_le_payment hμ z
      · push Not at h3
        by_cases h4 : b ≤ benchDelta4 τ m
        · have hp : benchOptPrice τ m b = τ.piMinus := by
            rw [benchOptPrice_def]
            split_ifs <;> first | rfl | linarith
          have hzStar := benchOptNetCons_of_mem_benchDelta3_benchDelta4 τ m ⟨h3.le, h4⟩
          rw [hp, hzStar, nemPayment_of_nonpos τ (sub_nonpos.mpr h3.le)]
          have hpay := τ.mul_le_payment hpiMinus_mem z
          linarith
        · push Not at h4
          have hp : benchOptPrice τ m b = benchMuMinus τ m b := by
            rw [benchOptPrice_def]
            split_ifs <;> first | rfl | linarith
          have hμ := (benchMuMinus_spec τ m ((m.isFeasibleGen_iff b).mp hfeas).2 h4.le).1
          have hzStar := benchOptNetCons_of_benchDelta4_le τ m hfeas h4.le
          rw [hp, hzStar, nemPayment_of_nonpos τ m.zMin_nonpos]
          have hdiff : 0 ≤ z - m.zMin := sub_nonneg.mpr hz.1
          have h1' : benchMuMinus τ m b * (z - m.zMin) ≤ τ.piMinus * (z - m.zMin) :=
            mul_le_mul_of_nonneg_right hμ hdiff
          have h2' := τ.mul_le_payment hpiMinus_mem z
          linarith

/-- Feasibility of the five-zone benchmark optimal consumption schedule `benchOptDemand τ m b`. -/
theorem benchOptDemand_feasible (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hfeas : m.IsFeasibleGen b) :
    m.IsFeasibleSchedule b (benchOptDemand τ m b) := by
  rw [m.isFeasibleSchedule_iff]
  refine ⟨?_, ?_⟩
  · rw [m.isBoxFeasible_iff]
    intro k
    rw [benchOptDemand_def, m.dMin_def, m.dMax_def]
    exact clampedDemand_mem_Icc (m.device k).dMin_le_dMax _ _
  · rw [← benchOptNetCons_def]
    by_cases h1 : b ≤ benchDelta1 τ m
    · rw [benchOptNetCons_of_le_benchDelta1 τ m hfeas h1]
      exact ⟨m.zMin_le_zMax, le_rfl⟩
    · push Not at h1
      by_cases h2 : b ≤ benchDelta2 τ m
      · rw [benchOptNetCons_of_mem_benchDelta1_benchDelta2 τ m ⟨h1.le, h2⟩]
        rw [benchDelta1_def] at h1
        exact ⟨by linarith [m.zMin_nonpos], by linarith⟩
      · push Not at h2
        by_cases h3 : b ≤ benchDelta3 τ m
        · rw [benchOptNetCons_of_mem_benchDelta2_benchDelta3 τ m ⟨h2.le, h3⟩]
          exact ⟨m.zMin_nonpos, m.zMax_nonneg⟩
        · push Not at h3
          by_cases h4 : b ≤ benchDelta4 τ m
          · rw [benchOptNetCons_of_mem_benchDelta3_benchDelta4 τ m ⟨h3.le, h4⟩]
            rw [benchDelta4_def] at h4
            exact ⟨by linarith, by linarith [m.zMax_nonneg]⟩
          · push Not at h4
            rw [benchOptNetCons_of_benchDelta4_le τ m hfeas h4.le]
            exact ⟨le_rfl, m.zMin_le_zMax⟩

/-- Global optimality of `benchOptDemand` for maximizing `benchmarkSurplus τ m b d` over all
feasible schedules `d`. -/
theorem benchOptDemand_optimal (τ : NemTariff) (m : Prosumer κ) {b : ℝ}
    (hfeas : m.IsFeasibleGen b) (d : κ → ℝ) (hd : m.IsFeasibleSchedule b d) :
    benchmarkSurplus τ m b d ≤ benchOptSurplus τ m b := by
  have hd_box : m.IsBoxFeasible d := ((m.isFeasibleSchedule_iff b d).mp hd).1
  have hz_oe : m.netCons d b ∈ Icc m.zMin m.zMax := ((m.isFeasibleSchedule_iff b d).mp hd).2
  rw [m.isBoxFeasible_iff] at hd_box
  set dStar := benchOptDemand τ m b
  set pStar := benchOptPrice τ m b
  have hutil :
      m.utility d - m.utility dStar ≤ pStar * (m.netCons d b - benchOptNetCons τ m b) := by
    calc m.utility d - m.utility dStar
        = ∑ k : κ, ((m.device k).util (d k) - (m.device k).util (dStar k)) := by
            rw [m.utility_def, m.utility_def, Finset.sum_sub_distrib]
      _ ≤ ∑ k : κ, pStar * (d k - dStar k) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_mem : d k ∈ Icc (m.device k).dMin (m.device k).dMax := by
              rw [← m.dMin_def, ← m.dMax_def]
              exact hd_box k
            dsimp only [dStar]
            rw [benchOptDemand_def, m.dMin_def, m.dMax_def]
            exact concave_clampedDemand_bound (m.device k).dMin_le_dMax
              (m.device k).util_concave (m.device k).hasDeriv (m.device k).invMarginal_spec
              pStar hk_mem
      _ = pStar * (m.netCons d b - benchOptNetCons τ m b) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, benchOptNetCons_def,
              m.netCons_def, m.netCons_def]
            ring
  have hpay := benchOptPrice_mul_sub_le_payment τ m hfeas hz_oe
  rw [benchOptSurplus_def, benchmarkSurplus_def, benchmarkSurplus_def, ← benchOptNetCons_def]
  linarith

/-- Monotonicity of optimal standalone benchmark surplus `benchOptSurplus τ m` in renewable
generation `b` over feasible generation levels `{b : ℝ | m.IsFeasibleGen b}`. -/
theorem benchOptSurplus_monotoneOn (τ : NemTariff) (m : Prosumer κ) :
    MonotoneOn (benchOptSurplus τ m) {b : ℝ | m.IsFeasibleGen b} := by
  intro b₁ hb₁ b₂ hb₂ hb
  change m.IsFeasibleGen b₁ at hb₁
  change m.IsFeasibleGen b₂ at hb₂
  set d₁ := benchOptDemand τ m b₁
  have hfeas₁ : m.IsFeasibleSchedule b₁ d₁ := benchOptDemand_feasible τ m hb₁
  have hd₁_box : m.IsBoxFeasible d₁ := ((m.isFeasibleSchedule_iff b₁ d₁).mp hfeas₁).1
  have hz₁_oe : m.netCons d₁ b₁ ∈ Icc m.zMin m.zMax :=
    ((m.isFeasibleSchedule_iff b₁ d₁).mp hfeas₁).2
  set S₁ := ∑ k : κ, d₁ k
  by_cases hcase : m.zMin ≤ S₁ - b₂
  · have hfeas₁₂ : m.IsFeasibleSchedule b₂ d₁ := by
      rw [m.isFeasibleSchedule_iff]
      refine ⟨hd₁_box, ?_⟩
      rw [m.netCons_def]
      rw [m.netCons_def] at hz₁_oe
      exact ⟨hcase, by linarith [hz₁_oe.2]⟩
    have hopt := benchOptDemand_optimal τ m hb₂ d₁ hfeas₁₂
    have hpay : τ.payment (m.netCons d₁ b₂) ≤ τ.payment (m.netCons d₁ b₁) := by
      refine τ.payment_mono ?_
      rw [m.netCons_def, m.netCons_def]
      linarith
    rw [benchOptSurplus_def, benchmarkSurplus_def]
    rw [benchmarkSurplus_def] at hopt
    linarith
  · push Not at hcase
    have hb₂_hi : m.zMin ≤ m.totalDMax - b₂ := ((m.isFeasibleGen_iff b₂).mp hb₂).2
    set T := m.zMin + b₂
    have hlt : S₁ < m.totalDMax := by linarith
    have hdenom : 0 < m.totalDMax - S₁ := sub_pos.mpr hlt
    set t := (T - S₁) / (m.totalDMax - S₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by linarith)) hdenom.le
    have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right (by linarith) S₁)
    let d₂ : κ → ℝ := fun k ↦ (1 - t) * d₁ k + t * m.dMax k
    have hd₁_box' : ∀ k : κ, d₁ k ∈ Icc (m.dMin k) (m.dMax k) :=
      (m.isBoxFeasible_iff d₁).mp hd₁_box
    have hd₁_le_d₂ : ∀ k : κ, d₁ k ≤ d₂ k := fun k ↦ by
      have hk := (hd₁_box' k).2
      dsimp only [d₂]
      nlinarith
    have hd₂_box : m.IsBoxFeasible d₂ := by
      rw [m.isBoxFeasible_iff]
      intro k
      have hk := hd₁_box' k
      refine ⟨(hk.1).trans (hd₁_le_d₂ k), ?_⟩
      dsimp only [d₂]
      nlinarith [hk.2]
    have hsum₂ : ∑ k : κ, d₂ k = T := by
      calc ∑ k : κ, ((1 - t) * d₁ k + t * m.dMax k)
          = (1 - t) * S₁ + t * m.totalDMax := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← m.totalDMax_def]
        _ = T := by
              dsimp only [t]
              field_simp
              ring
    have hfeas₂ : m.IsFeasibleSchedule b₂ d₂ := by
      rw [m.isFeasibleSchedule_iff]
      refine ⟨hd₂_box, ?_⟩
      rw [m.netCons_def, hsum₂]
      exact ⟨by linarith, by linarith [m.zMin_le_zMax]⟩
    have hutil : m.utility d₁ ≤ m.utility d₂ := m.utility_mono hd₁_box hd₂_box hd₁_le_d₂
    have hpay : τ.payment (m.netCons d₂ b₂) ≤ τ.payment (m.netCons d₁ b₁) := by
      refine τ.payment_mono ?_
      rw [m.netCons_def, hsum₂, m.netCons_def]
      rw [m.netCons_def] at hz₁_oe
      linarith [hz₁_oe.1]
    have hopt := benchOptDemand_optimal τ m hb₂ d₂ hfeas₂
    rw [benchOptSurplus_def, benchmarkSurplus_def]
    rw [benchmarkSurplus_def] at hopt
    linarith

end Papers.arxiv_2310_07157
