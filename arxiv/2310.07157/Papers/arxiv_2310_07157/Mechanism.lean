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
# Operating-Envelopes-Aware Dynamic NEM Mechanism

This module formalizes the operating-envelopes-aware dynamic net energy metering (D-NEM)
pricing and payment mechanism and its structural operating-envelope shift and monotonicity
properties from Section III-A and III-B of `arXiv:2310.07157v1`.

## Main declarations

- `Papers.«arxiv-2310.07157».dnemCommunityAgg`: aggregate OE-clamped community demand at price
  `μ`.
- `Papers.«arxiv-2310.07157».dnemSigma1`, `Papers.«arxiv-2310.07157».dnemSigma2`: community
  generation thresholds `σ₁(b) ≤ σ₂(b)`.
- `Papers.«arxiv-2310.07157».dnemClearingPrice`: canonical market-clearing community price
  `π^z(b) = sInf {μ ∈ [π⁻, π⁺] | dnemCommunityAgg m b μ ≤ ∑ i, b i}` in the middle zone.
- `Papers.«arxiv-2310.07157».dnemPrice`, `Papers.«arxiv-2310.07157».dnemPayment`,
  `Papers.«arxiv-2310.07157».dnemMechanism`: OEs-aware D-NEM pricing and payment mechanism.
- `Papers.«arxiv-2310.07157».dnemPrice_antitone`, `Papers.«arxiv-2310.07157».dnemPrice_mono_oe`:
  antitonicity of `Γ^DNEM(b)` in renewable generation `b` and monotonicity under operating-envelope
  shifts.

## Source correspondence

- `MktMech.tex` (`eq:PricingMechanism`, `eq:PaymentRule`, `eq:MonotonicPrice`, §III-B).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset

/-! ## OEs-Aware D-NEM Pricing and Payment Mechanism -/

/-- Aggregate OE-clamped community demand at uniform price `μ`, given member generation `b`:
`∑ i, max (zMin_i + b_i) (min (R_i(μ)) (zMax_i + b_i))`. -/
noncomputable def dnemCommunityAgg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) (μ : ℝ) : ℝ :=
  ∑ i : ι, max ((m i).zMin + b i) (min ((m i).clampedResponse μ) ((m i).zMax + b i))

lemma dnemCommunityAgg_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) (μ : ℝ) :
    dnemCommunityAgg m b μ =
      ∑ i : ι, max ((m i).zMin + b i) (min ((m i).clampedResponse μ) ((m i).zMax + b i)) := by
  rfl

lemma dnemCommunityAgg_continuous {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) :
    Continuous (dnemCommunityAgg m b) := by
  classical
  rw [show dnemCommunityAgg m b = fun μ ↦
      ∑ i : ι, max ((m i).zMin + b i) (min ((m i).clampedResponse μ) ((m i).zMax + b i)) from
    funext (dnemCommunityAgg_def m b)]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_const.max ((m a).clampedResponse_continuous.min continuous_const)).add ih

lemma dnemCommunityAgg_antitone {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) :
    Antitone (dnemCommunityAgg m b) := by
  intro μ₁ μ₂ hμ
  rw [dnemCommunityAgg_def, dnemCommunityAgg_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact max_le_max_left _ (min_le_min_right _ ((m i).clampedResponse_antitone hμ))

lemma dnemCommunityAgg_mem_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) (μ : ℝ) :
    dnemCommunityAgg m b μ ∈ Icc (∑ i : ι, ((m i).zMin + b i)) (∑ i : ι, ((m i).zMax + b i)) := by
  rw [dnemCommunityAgg_def]
  refine ⟨Finset.sum_le_sum fun i _ ↦ le_max_left _ _, Finset.sum_le_sum fun i _ ↦ ?_⟩
  exact max_le (add_le_add (m i).zMin_le_zMax le_rfl) (min_le_right _ _)

lemma dnemCommunityAgg_sub_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) (μ : ℝ) :
    dnemCommunityAgg m b μ - ∑ i : ι, b i =
      ∑ i : ι, max (m i).zMin (min ((m i).clampedResponse μ - b i) (m i).zMax) := by
  rw [dnemCommunityAgg_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← max_sub_sub_right, ← min_sub_sub_right, add_sub_cancel_right, add_sub_cancel_right]

lemma dnemCommunityAgg_sub_sum_antitone_b {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) {b₁ b₂ : ι → ℝ} (hb : ∀ i, b₁ i ≤ b₂ i) (μ : ℝ) :
    dnemCommunityAgg m b₂ μ - ∑ i : ι, b₂ i ≤ dnemCommunityAgg m b₁ μ - ∑ i : ι, b₁ i := by
  rw [dnemCommunityAgg_sub_sum_eq, dnemCommunityAgg_sub_sum_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact max_le_max_left _ (min_le_min_right _ (sub_le_sub_left (hb i) _))

lemma dnemCommunityAgg_mono_b {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) {b₁ b₂ : ι → ℝ} (hb : ∀ i, b₁ i ≤ b₂ i) (μ : ℝ) :
    dnemCommunityAgg m b₁ μ ≤ dnemCommunityAgg m b₂ μ := by
  rw [dnemCommunityAgg_def, dnemCommunityAgg_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact max_le_max (add_le_add le_rfl (hb i)) (min_le_min_left _ (add_le_add le_rfl (hb i)))

/-- Lower community generation threshold `σ₁(b)` equal to `dnemCommunityAgg m b τ.piPlus`. -/
noncomputable def dnemSigma1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) : ℝ :=
  dnemCommunityAgg m b τ.piPlus

lemma dnemSigma1_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    dnemSigma1 τ m b = dnemCommunityAgg m b τ.piPlus := by rfl

/-- Upper community generation threshold `σ₂(b)` equal to `dnemCommunityAgg m b τ.piMinus`. -/
noncomputable def dnemSigma2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) : ℝ :=
  dnemCommunityAgg m b τ.piMinus

lemma dnemSigma2_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    dnemSigma2 τ m b = dnemCommunityAgg m b τ.piMinus := by rfl

lemma dnemSigma1_le_dnemSigma2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    dnemSigma1 τ m b ≤ dnemSigma2 τ m b := by
  rw [dnemSigma1_def, dnemSigma2_def]
  exact dnemCommunityAgg_antitone m b τ.piMinus_le_piPlus

lemma dnemSigma1_mono_b {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) {b₁ b₂ : ι → ℝ} (hb : ∀ i, b₁ i ≤ b₂ i) :
    dnemSigma1 τ m b₁ ≤ dnemSigma1 τ m b₂ := by
  rw [dnemSigma1_def, dnemSigma1_def]
  exact dnemCommunityAgg_mono_b m hb τ.piPlus

lemma dnemSigma2_mono_b {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) {b₁ b₂ : ι → ℝ} (hb : ∀ i, b₁ i ≤ b₂ i) :
    dnemSigma2 τ m b₁ ≤ dnemSigma2 τ m b₂ := by
  rw [dnemSigma2_def, dnemSigma2_def]
  exact dnemCommunityAgg_mono_b m hb τ.piMinus

private lemma clampedResponse_eq_of_device_eq {κ : Type*} [Fintype κ]
    {m₁ m₂ : Prosumer κ} (hdev : m₁.device = m₂.device) (μ : ℝ) :
    m₁.clampedResponse μ = m₂.clampedResponse μ := by
  rw [Prosumer.clampedResponse_def, Prosumer.clampedResponse_def,
    aggClampedDemand_def, aggClampedDemand_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [clampedDemand_def, clampedDemand_def, Prosumer.dMin_def, Prosumer.dMin_def,
    Prosumer.dMax_def, Prosumer.dMax_def, hdev]

/-- Tightening import operating envelopes (decreasing `zMax`) or relaxing export operating
envelopes (decreasing `zMin`) reduces the aggregate envelope-clamped demand `dnemCommunityAgg`. -/
lemma dnemCommunityAgg_mono_oe {ι κ : Type*} [Fintype ι] [Fintype κ]
    {m₁ m₂ : ι → Prosumer κ} (hdev : ∀ i, (m₁ i).device = (m₂ i).device)
    (hzMin : ∀ i, (m₁ i).zMin ≤ (m₂ i).zMin) (hzMax : ∀ i, (m₁ i).zMax ≤ (m₂ i).zMax)
    (b : ι → ℝ) (μ : ℝ) :
    dnemCommunityAgg m₁ b μ ≤ dnemCommunityAgg m₂ b μ := by
  rw [dnemCommunityAgg_def, dnemCommunityAgg_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [clampedResponse_eq_of_device_eq (hdev i) μ]
  exact max_le_max (add_le_add (hzMin i) le_rfl)
    (min_le_min_left _ (add_le_add (hzMax i) le_rfl))

/-- Operating-envelope shift monotonicity for `dnemSigma1`: tightening import envelopes (`zMax`
smaller) lowers `σ₁`, while tightening export envelopes (`zMin` larger) raises `σ₁`. -/
lemma dnemSigma1_mono_oe {ι κ : Type*} [Fintype ι] [Fintype κ] (τ : NemTariff)
    {m₁ m₂ : ι → Prosumer κ} (hdev : ∀ i, (m₁ i).device = (m₂ i).device)
    (hzMin : ∀ i, (m₁ i).zMin ≤ (m₂ i).zMin) (hzMax : ∀ i, (m₁ i).zMax ≤ (m₂ i).zMax)
    (b : ι → ℝ) :
    dnemSigma1 τ m₁ b ≤ dnemSigma1 τ m₂ b := by
  rw [dnemSigma1_def, dnemSigma1_def]
  exact dnemCommunityAgg_mono_oe hdev hzMin hzMax b τ.piPlus

/-- Operating-envelope shift monotonicity for `dnemSigma2`: tightening import envelopes (`zMax`
smaller) lowers `σ₂`, while tightening export envelopes (`zMin` larger) raises `σ₂`. -/
lemma dnemSigma2_mono_oe {ι κ : Type*} [Fintype ι] [Fintype κ] (τ : NemTariff)
    {m₁ m₂ : ι → Prosumer κ} (hdev : ∀ i, (m₁ i).device = (m₂ i).device)
    (hzMin : ∀ i, (m₁ i).zMin ≤ (m₂ i).zMin) (hzMax : ∀ i, (m₁ i).zMax ≤ (m₂ i).zMax)
    (b : ι → ℝ) :
    dnemSigma2 τ m₁ b ≤ dnemSigma2 τ m₂ b := by
  rw [dnemSigma2_def, dnemSigma2_def]
  exact dnemCommunityAgg_mono_oe hdev hzMin hzMax b τ.piMinus

/-- When no member's operating envelope binds at price `μ`, `dnemCommunityAgg` reduces to
unconstrained aggregate box-clamped demand `∑ i, (m i).clampedResponse μ`. -/
lemma dnemCommunityAgg_eq_sum_of_nonbinding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) (μ : ℝ)
    (hnb : ∀ i, (m i).clampedResponse μ - b i ∈ Icc (m i).zMin (m i).zMax) :
    dnemCommunityAgg m b μ = ∑ i : ι, (m i).clampedResponse μ := by
  rw [dnemCommunityAgg_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlo : (m i).zMin + b i ≤ (m i).clampedResponse μ := le_sub_iff_add_le.mp (hnb i).1
  have hhi : (m i).clampedResponse μ ≤ (m i).zMax + b i := sub_le_iff_le_add.mp (hnb i).2
  rw [min_eq_left hhi, max_eq_right hlo]

lemma dnemSigma1_eq_sum_of_nonbinding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hnb : ∀ i, (m i).clampedResponse τ.piPlus - b i ∈ Icc (m i).zMin (m i).zMax) :
    dnemSigma1 τ m b = ∑ i : ι, (m i).clampedResponse τ.piPlus := by
  rw [dnemSigma1_def]
  exact dnemCommunityAgg_eq_sum_of_nonbinding m b τ.piPlus hnb

lemma dnemSigma2_eq_sum_of_nonbinding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hnb : ∀ i, (m i).clampedResponse τ.piMinus - b i ∈ Icc (m i).zMin (m i).zMax) :
    dnemSigma2 τ m b = ∑ i : ι, (m i).clampedResponse τ.piMinus := by
  rw [dnemSigma2_def]
  exact dnemCommunityAgg_eq_sum_of_nonbinding m b τ.piMinus hnb

/-- When all operating envelopes encompass the full device box bounds `[totalDMin, totalDMax]`,
operating envelopes never bind at any price `μ` and `dnemCommunityAgg` equals
`∑ i, (m i).clampedResponse μ`. -/
lemma dnemCommunityAgg_eq_sum_of_relaxed_oe {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → Prosumer κ) (b : ι → ℝ) (μ : ℝ)
    (hrelax : ∀ i, (m i).zMin ≤ (m i).totalDMin - b i ∧ (m i).totalDMax - b i ≤ (m i).zMax) :
    dnemCommunityAgg m b μ = ∑ i : ι, (m i).clampedResponse μ := by
  refine dnemCommunityAgg_eq_sum_of_nonbinding m b μ fun i ↦ ?_
  have hmem := (m i).clampedResponse_mem_Icc μ
  exact ⟨(hrelax i).1.trans (sub_le_sub_right hmem.1 _),
    (sub_le_sub_right hmem.2 _).trans (hrelax i).2⟩

/-- Existence of a market-clearing price `μ ∈ [π⁻, π⁺]` solving
`dnemCommunityAgg m b μ = ∑ i, b i` when `∑ i, b i ∈ [σ₁(b), σ₂(b)]`. -/
theorem exists_dnemClearingPrice {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b)) :
    ∃ μ ∈ Icc τ.piMinus τ.piPlus, dnemCommunityAgg m b μ = ∑ i : ι, b i := by
  rw [dnemSigma1_def, dnemSigma2_def] at hb
  exact intermediate_value_Icc' τ.piMinus_le_piPlus
    (dnemCommunityAgg_continuous m b).continuousOn ⟨hb.1, hb.2⟩

/-- Canonical market-clearing community price `π^z(b)`, defined via `sInf` so antitonicity in
generation holds unconditionally even when `dnemCommunityAgg` has flat segments. -/
noncomputable def dnemClearingPrice {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) : ℝ :=
  if ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b) then
    sInf {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b μ ≤ ∑ i : ι, b i}
  else
    τ.piMinus

lemma dnemClearingPrice_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    dnemClearingPrice τ m b =
      if ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b) then
        sInf {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b μ ≤ ∑ i : ι, b i}
      else
        τ.piMinus := by
  rfl

lemma dnemClearingPrice_mem_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    dnemClearingPrice τ m b ∈ Icc τ.piMinus τ.piPlus := by
  rw [dnemClearingPrice_def]
  split_ifs with hb
  · have hpiPlus : τ.piPlus ∈
        {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b μ ≤ ∑ i : ι, b i} := by
      refine ⟨⟨τ.piMinus_le_piPlus, le_rfl⟩, ?_⟩
      simpa only [← dnemSigma1_def] using hb.1
    have hne : {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b μ ≤ ∑ i : ι, b i}.Nonempty :=
      ⟨τ.piPlus, hpiPlus⟩
    have hbdd : BddBelow {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b μ ≤ ∑ i : ι, b i} :=
      ⟨τ.piMinus, fun _ hμ ↦ hμ.1.1⟩
    exact ⟨le_csInf hne fun _ hμ ↦ hμ.1.1, csInf_le hbdd hpiPlus⟩
  · exact ⟨le_rfl, τ.piMinus_le_piPlus⟩

/-- When `∑ i, b i ∈ [σ₁(b), σ₂(b)]`, the canonical clearing price `dnemClearingPrice τ m b`
solves the market-clearing equation `dnemCommunityAgg m b μ = ∑ i, b i`. -/
theorem dnemClearingPrice_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b)) :
    dnemCommunityAgg m b (dnemClearingPrice τ m b) = ∑ i : ι, b i := by
  rcases exists_dnemClearingPrice τ m b hb with ⟨μ₀, hμ₀_mem, hμ₀_eq⟩
  let S : Set ℝ := {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b μ ≤ ∑ i : ι, b i}
  have hμ₀_S : μ₀ ∈ S := ⟨hμ₀_mem, hμ₀_eq.le⟩
  have hclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Iic.preimage (dnemCommunityAgg_continuous m b))
  have hbdd : BddBelow S := ⟨τ.piMinus, fun _ hμ ↦ hμ.1.1⟩
  have hinf_mem : sInf S ∈ S := hclosed.csInf_mem ⟨μ₀, hμ₀_S⟩ hbdd
  have hinf_le : sInf S ≤ μ₀ := csInf_le hbdd hμ₀_S
  have hge : ∑ i : ι, b i ≤ dnemCommunityAgg m b (sInf S) :=
    hμ₀_eq.symm.trans_le (dnemCommunityAgg_antitone m b hinf_le)
  rw [dnemClearingPrice_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  exact le_antisymm hinf_mem.2 hge

/-- When aggregate generation lies strictly between `σ₁(b)` and `σ₂(b)`, the canonical clearing
price `dnemClearingPrice τ m b` lies in the open tariff interval `(π⁻, π⁺)`. -/
theorem dnemClearingPrice_mem_Ioo {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hlo : dnemSigma1 τ m b < ∑ i : ι, b i) (hhi : ∑ i : ι, b i < dnemSigma2 τ m b) :
    dnemClearingPrice τ m b ∈ Ioo τ.piMinus τ.piPlus := by
  have hmem := dnemClearingPrice_mem_Icc τ m b
  have heq := dnemClearingPrice_eq τ m b ⟨hlo.le, hhi.le⟩
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h
    rw [← h, ← dnemSigma2_def] at heq
    exact hhi.ne' heq
  · intro h
    rw [h, ← dnemSigma1_def] at heq
    exact hlo.ne heq

/-- Within the middle generation region `[σ₁(b), σ₂(b)]`, the canonical clearing price
`dnemClearingPrice τ m b` is antitone with respect to componentwise increases in `b`. -/
theorem dnemClearingPrice_antitone {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) {b₁ b₂ : ι → ℝ} (hb : ∀ i, b₁ i ≤ b₂ i)
    (hb₁ : ∑ i : ι, b₁ i ∈ Icc (dnemSigma1 τ m b₁) (dnemSigma2 τ m b₁))
    (hb₂ : ∑ i : ι, b₂ i ∈ Icc (dnemSigma1 τ m b₂) (dnemSigma2 τ m b₂)) :
    dnemClearingPrice τ m b₂ ≤ dnemClearingPrice τ m b₁ := by
  rw [dnemClearingPrice_def, ite_eq_left_iff.mpr fun h ↦ absurd hb₂ h,
    dnemClearingPrice_def, ite_eq_left_iff.mpr fun h ↦ absurd hb₁ h]
  have hsub : {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b₁ μ ≤ ∑ i : ι, b₁ i} ⊆
      {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b₂ μ ≤ ∑ i : ι, b₂ i} := by
    intro μ ⟨hμ_mem, hμ_le⟩
    refine ⟨hμ_mem, sub_nonpos.mp ?_⟩
    exact (dnemCommunityAgg_sub_sum_antitone_b m hb μ).trans (sub_nonpos.mpr hμ_le)
  have hne : {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b₁ μ ≤ ∑ i : ι, b₁ i}.Nonempty :=
    ⟨τ.piPlus, ⟨τ.piMinus_le_piPlus, le_rfl⟩, by simpa only [← dnemSigma1_def] using hb₁.1⟩
  have hbdd : BddBelow
      {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m b₂ μ ≤ ∑ i : ι, b₂ i} :=
    ⟨τ.piMinus, fun _ hμ ↦ hμ.1.1⟩
  exact csInf_le_csInf hbdd hne hsub

/-- Operating-envelopes-aware D-NEM community pricing rule `Γ^DNEM(b)` across all three
generation regimes. -/
noncomputable def dnemPrice {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) : ℝ :=
  if ∑ i : ι, b i < dnemSigma1 τ m b then
    τ.piPlus
  else if ∑ i : ι, b i ≤ dnemSigma2 τ m b then
    dnemClearingPrice τ m b
  else
    τ.piMinus

lemma dnemPrice_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    dnemPrice τ m b =
      if ∑ i : ι, b i < dnemSigma1 τ m b then
        τ.piPlus
      else if ∑ i : ι, b i ≤ dnemSigma2 τ m b then
        dnemClearingPrice τ m b
      else
        τ.piMinus := by
  rfl

lemma dnemPrice_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : ∑ i : ι, b i < dnemSigma1 τ m b) :
    dnemPrice τ m b = τ.piPlus := by
  rw [dnemPrice_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h]

lemma dnemPrice_mem_Icc_zone {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b)) :
    dnemPrice τ m b = dnemClearingPrice τ m b := by
  rw [dnemPrice_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hb.1),
    ite_eq_left_iff.mpr fun h ↦ absurd hb.2 h]

lemma dnemPrice_gt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : dnemSigma2 τ m b < ∑ i : ι, b i) :
    dnemPrice τ m b = τ.piMinus := by
  have hge : dnemSigma1 τ m b ≤ ∑ i : ι, b i := (dnemSigma1_le_dnemSigma2 τ m b).trans hb.le
  rw [dnemPrice_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb)]

lemma dnemPrice_mem_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    dnemPrice τ m b ∈ Icc τ.piMinus τ.piPlus := by
  rw [dnemPrice_def]
  split_ifs
  · exact ⟨τ.piMinus_le_piPlus, le_rfl⟩
  · exact dnemClearingPrice_mem_Icc τ m b
  · exact ⟨le_rfl, τ.piMinus_le_piPlus⟩

lemma dnemPrice_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    0 ≤ dnemPrice τ m b :=
  τ.piMinus_nonneg.trans (dnemPrice_mem_Icc τ m b).1

lemma dnemPrice_pos_of_piMinus_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (hpos : 0 < τ.piMinus) :
    0 < dnemPrice τ m b :=
  lt_of_lt_of_le hpos (dnemPrice_mem_Icc τ m b).1

/-- Antitonicity of `dnemPrice` in renewable generation `b`, holding unconditionally even across
flat segments of `dnemCommunityAgg`. -/
theorem dnemPrice_antitone {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) {b₁ b₂ : ι → ℝ} (hb : ∀ i, b₁ i ≤ b₂ i) :
    dnemPrice τ m b₂ ≤ dnemPrice τ m b₁ := by
  by_cases h1 : ∑ i : ι, b₁ i < dnemSigma1 τ m b₁
  · rw [dnemPrice_lt τ m b₁ h1]
    exact (dnemPrice_mem_Icc τ m b₂).2
  · push Not at h1
    by_cases h2 : dnemSigma2 τ m b₂ < ∑ i : ι, b₂ i
    · rw [dnemPrice_gt τ m b₂ h2]
      exact (dnemPrice_mem_Icc τ m b₁).1
    · push Not at h2
      have h1_sub : dnemSigma1 τ m b₂ ≤ ∑ i : ι, b₂ i := by
        have hle := dnemCommunityAgg_sub_sum_antitone_b m hb τ.piPlus
        rw [← dnemSigma1_def, ← dnemSigma1_def] at hle
        linarith
      have h2_sub : ∑ i : ι, b₁ i ≤ dnemSigma2 τ m b₁ := by
        have hle := dnemCommunityAgg_sub_sum_antitone_b m hb τ.piMinus
        rw [← dnemSigma2_def, ← dnemSigma2_def] at hle
        linarith
      have hz₁ : ∑ i : ι, b₁ i ∈ Icc (dnemSigma1 τ m b₁) (dnemSigma2 τ m b₁) := ⟨h1, h2_sub⟩
      have hz₂ : ∑ i : ι, b₂ i ∈ Icc (dnemSigma1 τ m b₂) (dnemSigma2 τ m b₂) := ⟨h1_sub, h2⟩
      rw [dnemPrice_mem_Icc_zone τ m b₁ hz₁, dnemPrice_mem_Icc_zone τ m b₂ hz₂]
      exact dnemClearingPrice_antitone τ m hb hz₁ hz₂

/-- Effect of operating-envelope shifts on `dnemPrice`: tightening import envelopes (`zMax`
smaller) lowers `dnemPrice`, while tightening export envelopes (`zMin` larger) raises it. -/
theorem dnemPrice_mono_oe {ι κ : Type*} [Fintype ι] [Fintype κ] (τ : NemTariff)
    {m₁ m₂ : ι → Prosumer κ} (hdev : ∀ i, (m₁ i).device = (m₂ i).device)
    (hzMin : ∀ i, (m₁ i).zMin ≤ (m₂ i).zMin) (hzMax : ∀ i, (m₁ i).zMax ≤ (m₂ i).zMax)
    (b : ι → ℝ) :
    dnemPrice τ m₁ b ≤ dnemPrice τ m₂ b := by
  by_cases h2 : ∑ i : ι, b i < dnemSigma1 τ m₂ b
  · rw [dnemPrice_lt τ m₂ b h2]
    exact (dnemPrice_mem_Icc τ m₁ b).2
  · push Not at h2
    by_cases h1 : dnemSigma2 τ m₁ b < ∑ i : ι, b i
    · rw [dnemPrice_gt τ m₁ b h1]
      exact (dnemPrice_mem_Icc τ m₂ b).1
    · push Not at h1
      have hσ1 := dnemSigma1_mono_oe τ hdev hzMin hzMax b
      have hσ2 := dnemSigma2_mono_oe τ hdev hzMin hzMax b
      have hz₁ : ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m₁ b) (dnemSigma2 τ m₁ b) :=
        ⟨hσ1.trans h2, h1⟩
      have hz₂ : ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m₂ b) (dnemSigma2 τ m₂ b) :=
        ⟨h2, h1.trans hσ2⟩
      rw [dnemPrice_mem_Icc_zone τ m₁ b hz₁, dnemPrice_mem_Icc_zone τ m₂ b hz₂]
      rw [dnemClearingPrice_def, ite_eq_left_iff.mpr fun h ↦ absurd hz₁ h,
        dnemClearingPrice_def, ite_eq_left_iff.mpr fun h ↦ absurd hz₂ h]
      have hsub : {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m₂ b μ ≤ ∑ i : ι, b i} ⊆
          {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m₁ b μ ≤ ∑ i : ι, b i} := by
        intro μ ⟨hμ_mem, hμ_le⟩
        exact ⟨hμ_mem, (dnemCommunityAgg_mono_oe hdev hzMin hzMax b μ).trans hμ_le⟩
      have hne : {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m₂ b μ ≤ ∑ i : ι, b i}.Nonempty :=
        ⟨τ.piPlus, ⟨τ.piMinus_le_piPlus, le_rfl⟩, by simpa only [← dnemSigma1_def] using hz₂.1⟩
      have hbdd : BddBelow
          {μ ∈ Icc τ.piMinus τ.piPlus | dnemCommunityAgg m₁ b μ ≤ ∑ i : ι, b i} :=
        ⟨τ.piMinus, fun _ hμ ↦ hμ.1.1⟩
      exact csInf_le_csInf hbdd hne hsub

lemma dnemCommunityAgg_dnemPrice_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : ∑ i : ι, b i < dnemSigma1 τ m b) :
    dnemCommunityAgg m b (dnemPrice τ m b) = dnemSigma1 τ m b := by
  rw [dnemPrice_lt τ m b hb, dnemSigma1_def]

lemma dnemCommunityAgg_dnemPrice_mem_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : ∑ i : ι, b i ∈ Icc (dnemSigma1 τ m b) (dnemSigma2 τ m b)) :
    dnemCommunityAgg m b (dnemPrice τ m b) = ∑ i : ι, b i := by
  rw [dnemPrice_mem_Icc_zone τ m b hb]
  exact dnemClearingPrice_eq τ m b hb

lemma dnemCommunityAgg_dnemPrice_gt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (hb : dnemSigma2 τ m b < ∑ i : ι, b i) :
    dnemCommunityAgg m b (dnemPrice τ m b) = dnemSigma2 τ m b := by
  rw [dnemPrice_gt τ m b hb, dnemSigma2_def]

/-- Operating-envelopes-aware D-NEM member payment rule `dnemPrice τ m b * z`. -/
noncomputable def dnemPayment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (_i : ι) (b : ι → ℝ) (z : ℝ) : ℝ :=
  dnemPrice τ m b * z

lemma dnemPayment_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) (b : ι → ℝ) (z : ℝ) :
    dnemPayment τ m i b z = dnemPrice τ m b * z := by rfl

/-- OEs-aware D-NEM mechanism bundled as a `CommunityMechanism`. -/
noncomputable def dnemMechanism {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) : CommunityMechanism ι where
  price := dnemPrice τ m
  payment := dnemPayment τ m

@[simp]
lemma dnemMechanism_price {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) :
    (dnemMechanism τ m).price b = dnemPrice τ m b := by rfl

@[simp]
lemma dnemMechanism_payment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (i : ι) (b : ι → ℝ) (z : ℝ) :
    (dnemMechanism τ m).payment i b z = dnemPrice τ m b * z := by rfl

end Papers.arxiv_2310_07157
