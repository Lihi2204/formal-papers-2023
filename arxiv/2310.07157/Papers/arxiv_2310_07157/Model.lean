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

public import Papers.arxiv_2310_07157.ClampedDemand

/-!
# Energy Community Model, NEM X Tariff, and Cost-Causation Axioms

This module formalizes the energy community model, prosumer surplus functions, DSO NEM X
tariff, benchmark model, and generalized cost-causation principle (Definition 1) from
Section II of `arXiv:2310.07157v1`.

## Main declarations

- `Papers.«arxiv-2310.07157».DeviceUtility`: concave, non-negative, non-decreasing,
  continuously differentiable single-device utility on `[dMin, dMax]` with antitone continuous
  inverse marginal utility.
- `Papers.«arxiv-2310.07157».Prosumer`: community member equipped with devices, box limits,
  and revenue-meter operating envelopes `[zMin, zMax]` (`zMin ≤ 0 ≤ zMax`).
- `Papers.«arxiv-2310.07157».Prosumer.IsFeasibleGen`: feasibility condition (`eq:feasibilityAssum`)
  relating renewable generation `b` and operating envelopes `[zMin, zMax]`.
- `Papers.«arxiv-2310.07157».NemTariff`: DSO NEM X tariff `π⁺ ≥ π⁻ ≥ 0` with pricing rule
  `NemTariff.price` (`Γ^NEM`) and payment rule `NemTariff.payment` (`P^NEM`).
- `Papers.«arxiv-2310.07157».CommunityMechanism`: market mechanism mapping renewable profiles
  `b : ι → ℝ` to a uniform price `Γ^χ(b)` and member payment rules `P^χ_i(b, z_i)`.
- `Papers.«arxiv-2310.07157».GeneralizedCostCausation`: the five axioms of Definition 1
  (`def:CostCausation`): individual rationality, profit neutrality, equal treatment of equals,
  monotonicity, and cost-causation penalty / cost-mitigation reward.

## Source correspondence

- `ECmodel.tex` (`eq:Conslimit`, `eq:Netconsi`, `eq:NetconsN`, `eq:Pcommunity`,
  `eq:ProfitNeutrality`, `eq:Surplusi`, `eq:SurplusMemberOpt`, `eq:feasibilityAssum`,
  `eq:SurplusBench`, `eq:BenchmarkProblem`, `def:CostCausation`).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset

/-- Single-device utility model on `[dMin, dMax]`: concave, non-negative, non-decreasing, and
differentiable with marginal utility `marginal` and continuous antitone inverse marginal utility
`invMarginal`. -/
@[ext]
structure DeviceUtility where
  /-- Lower device consumption limit `dMin ≥ 0`. -/
  dMin : ℝ
  /-- Upper device consumption limit `dMax ≥ dMin`. -/
  dMax : ℝ
  /-- Utility of consumption `U : ℝ → ℝ`. -/
  util : ℝ → ℝ
  /-- Marginal utility `L = U'`. -/
  marginal : ℝ → ℝ
  /-- Inverse marginal utility `f = L⁻¹`. -/
  invMarginal : ℝ → ℝ
  /-- Nonnegativity of the lower consumption limit `0 ≤ dMin`. -/
  dMin_nonneg : 0 ≤ dMin
  /-- Ordering of device consumption limits `dMin ≤ dMax`. -/
  dMin_le_dMax : dMin ≤ dMax
  /-- Nonnegativity of `util` on `[dMin, dMax]`. -/
  util_nonneg : ∀ d ∈ Icc dMin dMax, 0 ≤ util d
  /-- Monotonicity of `util` on `[dMin, dMax]`. -/
  util_monotone : MonotoneOn util (Icc dMin dMax)
  /-- Concavity of `util` on `[dMin, dMax]`. -/
  util_concave : ConcaveOn ℝ (Icc dMin dMax) util
  /-- Differentiability of `util` with derivative `marginal` on `[dMin, dMax]`. -/
  hasDeriv : ∀ d ∈ Icc dMin dMax, HasDerivAt util (marginal d) d
  /-- Continuity of the inverse marginal utility `invMarginal`. -/
  invMarginal_cont : Continuous invMarginal
  /-- Antitonicity of the inverse marginal utility `invMarginal`. -/
  invMarginal_antitone : Antitone invMarginal
  /-- Inverse marginal consistency of `invMarginal` with `marginal` on `[dMin, dMax]`. -/
  invMarginal_spec : IsInverseMarginalOn dMin dMax marginal invMarginal

namespace DeviceUtility

/-- Marginal utility `L` is antitone on `[dMin, dMax]` by concavity of `U`. -/
lemma marginal_antitoneOn (du : DeviceUtility) :
    AntitoneOn du.marginal (Icc du.dMin du.dMax) :=
  SeparableTariff.deriv_antitoneOn_of_concaveOn du.util_concave
    fun x hx ↦ (du.hasDeriv x hx).hasDerivWithinAt

/-- Above `du.marginal du.dMin`, the inverse marginal utility lies at or below `du.dMin`. -/
lemma invMarginal_le_dMin_of_lt (du : DeviceUtility) {p : ℝ}
    (hp : du.marginal du.dMin < p) : du.invMarginal p ≤ du.dMin := by
  have hspec := (isInverseMarginalOn_iff du.dMin du.dMax du.marginal du.invMarginal).mp
    du.invMarginal_spec p
  by_contra! hgt
  by_cases hhi : du.invMarginal p < du.dMax
  · have hmem : du.invMarginal p ∈ Ioo du.dMin du.dMax := ⟨hgt, hhi⟩
    have heq := hspec.1 hmem
    have hanti := du.marginal_antitoneOn
      ⟨le_rfl, du.dMin_le_dMax⟩ ⟨hgt.le, hhi.le⟩ hgt.le
    linarith
  · push Not at hhi
    have hle := hspec.2.2 hhi
    have hanti := du.marginal_antitoneOn
      ⟨le_rfl, du.dMin_le_dMax⟩ ⟨du.dMin_le_dMax, le_rfl⟩ du.dMin_le_dMax
    linarith

/-- Below `du.marginal du.dMax`, the inverse marginal utility lies at or above `du.dMax`. -/
lemma dMax_le_invMarginal_of_lt (du : DeviceUtility) {p : ℝ}
    (hp : p < du.marginal du.dMax) : du.dMax ≤ du.invMarginal p := by
  have hspec := (isInverseMarginalOn_iff du.dMin du.dMax du.marginal du.invMarginal).mp
    du.invMarginal_spec p
  by_contra! hlt
  by_cases hlo : du.dMin < du.invMarginal p
  · have hmem : du.invMarginal p ∈ Ioo du.dMin du.dMax := ⟨hlo, hlt⟩
    have heq := hspec.1 hmem
    have hanti := du.marginal_antitoneOn
      ⟨hlo.le, hlt.le⟩ ⟨du.dMin_le_dMax, le_rfl⟩ hlt.le
    linarith
  · push Not at hlo
    have hle := hspec.2.1 hlo
    have hanti := du.marginal_antitoneOn
      ⟨le_rfl, du.dMin_le_dMax⟩ ⟨du.dMin_le_dMax, le_rfl⟩ du.dMin_le_dMax
    linarith

end DeviceUtility

/-- A community prosumer equipped with a finite family of devices `κ` and revenue-meter
operating envelopes `[zMin, zMax]`. -/
@[ext]
structure Prosumer (κ : Type*) [Fintype κ] where
  /-- Device utilities `U_{ik}` for `k ∈ κ`. -/
  device : κ → DeviceUtility
  /-- Export operating envelope `zMin ≤ 0`. -/
  zMin : ℝ
  /-- Import operating envelope `zMax ≥ 0`. -/
  zMax : ℝ
  /-- Nonpositivity of the export operating envelope `zMin ≤ 0`. -/
  zMin_nonpos : zMin ≤ 0
  /-- Nonnegativity of the import operating envelope `0 ≤ zMax`. -/
  zMax_nonneg : 0 ≤ zMax

namespace Prosumer

variable {κ : Type*} [Fintype κ] (m : Prosumer κ)

/-- Lower consumption limit `dMin_k` of device `k`. -/
def dMin (k : κ) : ℝ := (m.device k).dMin

lemma dMin_def (k : κ) : m.dMin k = (m.device k).dMin := by rfl

/-- Upper consumption limit `dMax_k` of device `k`. -/
def dMax (k : κ) : ℝ := (m.device k).dMax

lemma dMax_def (k : κ) : m.dMax k = (m.device k).dMax := by rfl

/-- Total lower consumption limit `∑ k, dMin_k`. -/
def totalDMin : ℝ := ∑ k : κ, m.dMin k

lemma totalDMin_def : m.totalDMin = ∑ k : κ, m.dMin k := by rfl

/-- Total upper consumption limit `∑ k, dMax_k`. -/
def totalDMax : ℝ := ∑ k : κ, m.dMax k

lemma totalDMax_def : m.totalDMax = ∑ k : κ, m.dMax k := by rfl

lemma totalDMin_nonneg : 0 ≤ m.totalDMin :=
  Finset.sum_nonneg fun k _ ↦ (m.device k).dMin_nonneg

lemma totalDMin_le_totalDMax : m.totalDMin ≤ m.totalDMax :=
  Finset.sum_le_sum fun k _ ↦ (m.device k).dMin_le_dMax

lemma zMin_le_zMax : m.zMin ≤ m.zMax :=
  m.zMin_nonpos.trans m.zMax_nonneg

/-- Total utility `∑ k, (m.device k).util (d k)`. -/
def utility (d : κ → ℝ) : ℝ := ∑ k : κ, (m.device k).util (d k)

lemma utility_def (d : κ → ℝ) : m.utility d = ∑ k : κ, (m.device k).util (d k) := by rfl

/-- Net consumption `∑ k, d k - b` relative to renewable generation `b`. -/
def netCons (_m : Prosumer κ) (d : κ → ℝ) (b : ℝ) : ℝ := (∑ k : κ, d k) - b

lemma netCons_def (d : κ → ℝ) (b : ℝ) : m.netCons d b = (∑ k : κ, d k) - b := by rfl

/-- Device box feasibility `d k ∈ [m.dMin k, m.dMax k]` for every device `k`. -/
def IsBoxFeasible (d : κ → ℝ) : Prop :=
  ∀ k : κ, d k ∈ Icc (m.dMin k) (m.dMax k)

lemma isBoxFeasible_iff (d : κ → ℝ) :
    m.IsBoxFeasible d ↔ ∀ k : κ, d k ∈ Icc (m.dMin k) (m.dMax k) := by rfl

/-- Full prosumer schedule feasibility at renewable generation `b`: box feasibility together
with revenue-meter operating envelopes `m.zMin ≤ ∑ k, d k - b ≤ m.zMax`. -/
def IsFeasibleSchedule (b : ℝ) (d : κ → ℝ) : Prop :=
  m.IsBoxFeasible d ∧ m.netCons d b ∈ Icc m.zMin m.zMax

lemma isFeasibleSchedule_iff (b : ℝ) (d : κ → ℝ) :
    m.IsFeasibleSchedule b d ↔ m.IsBoxFeasible d ∧ m.netCons d b ∈ Icc m.zMin m.zMax := by rfl

/-- Generation feasibility condition `m.totalDMin - b ≤ m.zMax ∧ m.zMin ≤ m.totalDMax - b`
ensuring a valid schedule exists at renewable generation `b`. -/
def IsFeasibleGen (b : ℝ) : Prop :=
  m.totalDMin - b ≤ m.zMax ∧ m.zMin ≤ m.totalDMax - b

lemma isFeasibleGen_iff (b : ℝ) :
    m.IsFeasibleGen b ↔ m.totalDMin - b ≤ m.zMax ∧ m.zMin ≤ m.totalDMax - b := by rfl

/-- Box-clamped demand of prosumer `m` at uniform price `p`. -/
noncomputable def clampedResponse (p : ℝ) : ℝ :=
  aggClampedDemand m.dMin m.dMax (fun k ↦ (m.device k).invMarginal) p

lemma clampedResponse_def (p : ℝ) :
    m.clampedResponse p =
      aggClampedDemand m.dMin m.dMax (fun k ↦ (m.device k).invMarginal) p := by rfl

lemma clampedResponse_antitone : Antitone m.clampedResponse :=
  aggClampedDemand_antitone m.dMin m.dMax fun k ↦ (m.device k).invMarginal_antitone

lemma clampedResponse_continuous : Continuous m.clampedResponse :=
  aggClampedDemand_continuous m.dMin m.dMax fun k ↦ (m.device k).invMarginal_cont

lemma clampedResponse_mem_Icc (p : ℝ) :
    m.clampedResponse p ∈ Icc m.totalDMin m.totalDMax :=
  aggClampedDemand_mem_Icc (fun k ↦ (m.device k).dMin_le_dMax) _ p

/-- Canonical lower saturation price `pMin ≤ p` forcing every device to `dMax`. -/
noncomputable def satPriceLo (p : ℝ) : ℝ :=
  min p (- (1 + ∑ k : κ,
    (|(m.device k).marginal (m.device k).dMin| +
     |(m.device k).marginal (m.device k).dMax|)))

/-- Canonical upper saturation price `pMax ≥ p` forcing every device to `dMin`. -/
noncomputable def satPriceHi (p : ℝ) : ℝ :=
  max p (1 + ∑ k : κ,
    (|(m.device k).marginal (m.device k).dMin| +
     |(m.device k).marginal (m.device k).dMax|))

lemma satPriceLo_le (p : ℝ) : m.satPriceLo p ≤ p := min_le_left _ _

lemma le_satPriceHi (p : ℝ) : p ≤ m.satPriceHi p := le_max_left _ _

lemma clampedResponse_satPriceLo (p : ℝ) :
    m.totalDMax ≤ m.clampedResponse (m.satPriceLo p) := by
  let B : ℝ := 1 + ∑ k : κ,
    (|(m.device k).marginal (m.device k).dMin| +
     |(m.device k).marginal (m.device k).dMax|)
  have hlt : ∀ k : κ, m.satPriceLo p < (m.device k).marginal (m.device k).dMax := by
    intro k
    have hmem : k ∈ (Finset.univ : Finset κ) := Finset.mem_univ k
    have hterm : |(m.device k).marginal (m.device k).dMax| ≤
        |(m.device k).marginal (m.device k).dMin| +
          |(m.device k).marginal (m.device k).dMax| :=
      le_add_of_nonneg_left (abs_nonneg _)
    have hpair_le :
        |(m.device k).marginal (m.device k).dMin| +
          |(m.device k).marginal (m.device k).dMax| ≤
        ∑ j : κ, (|(m.device j).marginal (m.device j).dMin| +
          |(m.device j).marginal (m.device j).dMax|) :=
      Finset.single_le_sum
        (f := fun j : κ ↦ |(m.device j).marginal (m.device j).dMin| +
          |(m.device j).marginal (m.device j).dMax|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    have hsum : |(m.device k).marginal (m.device k).dMax| ≤
        ∑ j : κ, (|(m.device j).marginal (m.device j).dMin| +
          |(m.device j).marginal (m.device j).dMax|) :=
      hterm.trans hpair_le
    have hle : m.satPriceLo p ≤ - B := min_le_right _ _
    have hneg : - B < (m.device k).marginal (m.device k).dMax := by
      have habs := neg_abs_le ((m.device k).marginal (m.device k).dMax)
      linarith
    exact lt_of_le_of_lt hle hneg
  rw [clampedResponse_def, aggClampedDemand_def, totalDMax_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hge := (m.device k).dMax_le_invMarginal_of_lt (hlt k)
  exact le_of_eq (clampedDemand_eq_dMax (m.device k).dMin_le_dMax _ hge).symm

lemma clampedResponse_satPriceHi (p : ℝ) :
    m.clampedResponse (m.satPriceHi p) ≤ m.totalDMin := by
  let B : ℝ := 1 + ∑ k : κ,
    (|(m.device k).marginal (m.device k).dMin| +
     |(m.device k).marginal (m.device k).dMax|)
  have hgt : ∀ k : κ, (m.device k).marginal (m.device k).dMin < m.satPriceHi p := by
    intro k
    have hmem : k ∈ (Finset.univ : Finset κ) := Finset.mem_univ k
    have hterm : |(m.device k).marginal (m.device k).dMin| ≤
        |(m.device k).marginal (m.device k).dMin| +
          |(m.device k).marginal (m.device k).dMax| :=
      le_add_of_nonneg_right (abs_nonneg _)
    have hpair_le :
        |(m.device k).marginal (m.device k).dMin| +
          |(m.device k).marginal (m.device k).dMax| ≤
        ∑ j : κ, (|(m.device j).marginal (m.device j).dMin| +
          |(m.device j).marginal (m.device j).dMax|) :=
      Finset.single_le_sum
        (f := fun j : κ ↦ |(m.device j).marginal (m.device j).dMin| +
          |(m.device j).marginal (m.device j).dMax|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    have hsum : |(m.device k).marginal (m.device k).dMin| ≤
        ∑ j : κ, (|(m.device j).marginal (m.device j).dMin| +
          |(m.device j).marginal (m.device j).dMax|) :=
      hterm.trans hpair_le
    have hle : B ≤ m.satPriceHi p := le_max_right _ _
    have hpos : (m.device k).marginal (m.device k).dMin < B := by
      have habs := le_abs_self ((m.device k).marginal (m.device k).dMin)
      linarith
    exact lt_of_lt_of_le hpos hle
  rw [clampedResponse_def, aggClampedDemand_def, totalDMin_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle := (m.device k).invMarginal_le_dMin_of_lt (hgt k)
  exact le_of_eq (clampedDemand_eq_dMin _ hle)

lemma utility_mono {d₁ d₂ : κ → ℝ} (hd₁ : m.IsBoxFeasible d₁) (hd₂ : m.IsBoxFeasible d₂)
    (hle : ∀ k, d₁ k ≤ d₂ k) :
    m.utility d₁ ≤ m.utility d₂ :=
  Finset.sum_le_sum fun k _ ↦ (m.device k).util_monotone (hd₁ k) (hd₂ k) (hle k)

/-- `IsFeasibleGen b` is necessary and sufficient for the existence of a feasible schedule
`m.IsFeasibleSchedule b d`. -/
lemma exists_feasibleSchedule_iff (b : ℝ) :
    m.IsFeasibleGen b ↔ ∃ d : κ → ℝ, m.IsFeasibleSchedule b d := by
  constructor
  · intro hfeas
    set T := max m.totalDMin (m.zMin + b)
    have hT_lo : m.totalDMin ≤ T := le_max_left _ _
    have hT_hi : T ≤ m.totalDMax := max_le m.totalDMin_le_totalDMax (by linarith [hfeas.2])
    have hT_zMin : m.zMin + b ≤ T := le_max_right _ _
    have hT_zMax : T ≤ m.zMax + b := max_le (by linarith [hfeas.1])
      (by linarith [m.zMin_nonpos, m.zMax_nonneg])
    by_cases hEq : m.totalDMin = m.totalDMax
    · refine ⟨m.dMin, fun k ↦ ⟨le_rfl, (m.device k).dMin_le_dMax⟩, ?_⟩
      change m.totalDMin - b ∈ Icc m.zMin m.zMax
      have hT_eq : T = m.totalDMin := le_antisymm (hT_hi.trans hEq.symm.le) hT_lo
      exact ⟨by linarith, by linarith⟩
    · have hlt : m.totalDMin < m.totalDMax := lt_of_le_of_ne m.totalDMin_le_totalDMax hEq
      let t : ℝ := (T - m.totalDMin) / (m.totalDMax - m.totalDMin)
      have hdenom : 0 < m.totalDMax - m.totalDMin := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hT_lo) hdenom.le
      have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right hT_hi m.totalDMin)
      let d : κ → ℝ := fun k ↦ (1 - t) * m.dMin k + t * m.dMax k
      have hsum : ∑ k : κ, d k = T := by
        calc ∑ k : κ, ((1 - t) * m.dMin k + t * m.dMax k)
            = (1 - t) * m.totalDMin + t * m.totalDMax := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, totalDMin, totalDMax]
          _ = T := by
                dsimp only [t]
                field_simp
                ring
      refine ⟨d, fun k ↦ ⟨?_, ?_⟩, ?_⟩
      · have hk : m.dMin k ≤ m.dMax k := (m.device k).dMin_le_dMax
        dsimp only [d]
        nlinarith [ht0, ht1]
      · have hk : m.dMin k ≤ m.dMax k := (m.device k).dMin_le_dMax
        dsimp only [d]
        nlinarith [ht0, ht1]
      · change (∑ k : κ, d k) - b ∈ Icc m.zMin m.zMax
        rw [hsum]
        exact ⟨by linarith, by linarith⟩
  · rintro ⟨d, hd_box, hd_oe⟩
    have hlo : m.totalDMin ≤ ∑ k : κ, d k :=
      Finset.sum_le_sum fun k _ ↦ (hd_box k).1
    have hhi : ∑ k : κ, d k ≤ m.totalDMax :=
      Finset.sum_le_sum fun k _ ↦ (hd_box k).2
    change (∑ k : κ, d k) - b ∈ Icc m.zMin m.zMax at hd_oe
    exact ⟨by linarith [hd_oe.2], by linarith [hd_oe.1]⟩

end Prosumer

/-- DSO two-rate NEM X tariff `(π⁺, π⁻)` with buy rate `π⁺ ≥ π⁻ ≥ 0`. -/
@[ext]
structure NemTariff where
  /-- Retail buy rate `π⁺`. -/
  piPlus : ℝ
  /-- Export sell rate `π⁻`. -/
  piMinus : ℝ
  /-- Nonnegativity of the export sell rate `0 ≤ π⁻`. -/
  piMinus_nonneg : 0 ≤ piMinus
  /-- Tariff ordering `π⁻ ≤ π⁺`. -/
  piMinus_le_piPlus : piMinus ≤ piPlus

namespace NemTariff

variable (τ : NemTariff)

lemma piPlus_nonneg : 0 ≤ τ.piPlus :=
  τ.piMinus_nonneg.trans τ.piMinus_le_piPlus

/-- DSO NEM X volumetric pricing rule `if 0 ≤ z then π⁺ else π⁻`, implemented via
`SeparableTariff.twoThresholdRate`. -/
noncomputable def price (z : ℝ) : ℝ :=
  SeparableTariff.twoThresholdRate τ.piPlus τ.piMinus z

lemma price_def (z : ℝ) : τ.price z = if 0 ≤ z then τ.piPlus else τ.piMinus := by
  rw [price, SeparableTariff.twoThresholdRate_apply]

lemma price_of_nonneg {z : ℝ} (hz : 0 ≤ z) : τ.price z = τ.piPlus := by
  rw [price_def, ite_eq_left hz]

lemma price_of_neg {z : ℝ} (hz : z < 0) : τ.price z = τ.piMinus := by
  rw [price_def, ite_eq_right (not_le.mpr hz)]

lemma price_mem_Icc (z : ℝ) : τ.price z ∈ Icc τ.piMinus τ.piPlus := by
  rw [price_def]
  split_ifs
  · exact ⟨τ.piMinus_le_piPlus, le_rfl⟩
  · exact ⟨le_rfl, τ.piMinus_le_piPlus⟩

lemma price_nonneg (z : ℝ) : 0 ≤ τ.price z :=
  τ.piMinus_nonneg.trans (τ.price_mem_Icc z).1

lemma price_pos_of_piMinus_pos (h : 0 < τ.piMinus) (z : ℝ) : 0 < τ.price z :=
  lt_of_lt_of_le h (τ.price_mem_Icc z).1

/-- DSO NEM X payment rule `τ.price z * z`, implemented via `SeparableTariff.twoThresholdCost`. -/
noncomputable def payment (z : ℝ) : ℝ :=
  SeparableTariff.twoThresholdCost τ.piPlus τ.piMinus z

lemma payment_def (z : ℝ) : τ.payment z = τ.price z * z := by
  rw [payment, price, SeparableTariff.twoThresholdCost_apply]

lemma payment_of_nonneg {z : ℝ} (hz : 0 ≤ z) : τ.payment z = τ.piPlus * z := by
  rw [payment_def, τ.price_of_nonneg hz]

lemma payment_of_neg {z : ℝ} (hz : z < 0) : τ.payment z = τ.piMinus * z := by
  rw [payment_def, τ.price_of_neg hz]

lemma payment_eq_max (z : ℝ) :
    τ.payment z = max (τ.piPlus * z) (τ.piMinus * z) :=
  SeparableTariff.twoThresholdCost_eq_max τ.piMinus_le_piPlus z

lemma payment_convexOn : ConvexOn ℝ Set.univ τ.payment :=
  SeparableTariff.convexOn_twoThresholdCost τ.piMinus_le_piPlus

lemma payment_continuous : Continuous τ.payment :=
  SeparableTariff.continuous_twoThresholdCost τ.piPlus τ.piMinus

lemma payment_zero : τ.payment 0 = 0 := by
  rw [payment_def, mul_zero]

lemma payment_subadditive (z₁ z₂ : ℝ) :
    τ.payment (z₁ + z₂) ≤ τ.payment z₁ + τ.payment z₂ := by
  rw [payment_eq_max, payment_eq_max, payment_eq_max]
  have h1 : τ.piPlus * (z₁ + z₂) ≤
      max (τ.piPlus * z₁) (τ.piMinus * z₁) + max (τ.piPlus * z₂) (τ.piMinus * z₂) := by
    calc τ.piPlus * (z₁ + z₂) = τ.piPlus * z₁ + τ.piPlus * z₂ := by ring
      _ ≤ max (τ.piPlus * z₁) (τ.piMinus * z₁) + max (τ.piPlus * z₂) (τ.piMinus * z₂) :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
  have h2 : τ.piMinus * (z₁ + z₂) ≤
      max (τ.piPlus * z₁) (τ.piMinus * z₁) + max (τ.piPlus * z₂) (τ.piMinus * z₂) := by
    calc τ.piMinus * (z₁ + z₂) = τ.piMinus * z₁ + τ.piMinus * z₂ := by ring
      _ ≤ max (τ.piPlus * z₁) (τ.piMinus * z₁) + max (τ.piPlus * z₂) (τ.piMinus * z₂) :=
          add_le_add (le_max_right _ _) (le_max_right _ _)
  exact max_le h1 h2

lemma payment_sum_le {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    τ.payment (∑ i : ι, z i) ≤ ∑ i : ι, τ.payment (z i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [payment_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (τ.payment_subadditive (z a) (∑ x ∈ s, z x)).trans (add_le_add le_rfl ih)

lemma payment_mono : Monotone τ.payment := by
  intro z₁ z₂ hz
  rw [payment_eq_max, payment_eq_max]
  exact max_le_max
    (mul_le_mul_of_nonneg_left hz τ.piPlus_nonneg)
    (mul_le_mul_of_nonneg_left hz τ.piMinus_nonneg)

lemma mul_le_payment {p : ℝ} (hp : p ∈ Icc τ.piMinus τ.piPlus) (z : ℝ) :
    p * z ≤ τ.payment z := by
  have h := SeparableTariff.mul_sub_le_twoThresholdCost_sub (pHigh := τ.piPlus)
    (pLow := τ.piMinus) (z₀ := 0) (μ := p) τ.piMinus_le_piPlus
    (fun h ↦ absurd h (lt_irrefl 0)) (fun _ ↦ hp) (fun h ↦ absurd h (lt_irrefl 0)) z
  change p * (z - 0) ≤ τ.payment z - τ.payment 0 at h
  rw [sub_zero, τ.payment_zero, sub_zero] at h
  exact h

end NemTariff

/-- Standalone benchmark surplus `m.utility d - τ.payment (m.netCons d b)`. -/
noncomputable def benchmarkSurplus {κ : Type*} [Fintype κ] (τ : NemTariff) (m : Prosumer κ)
    (b : ℝ) (d : κ → ℝ) : ℝ :=
  m.utility d - τ.payment (m.netCons d b)

lemma benchmarkSurplus_def {κ : Type*} [Fintype κ] (τ : NemTariff) (m : Prosumer κ)
    (b : ℝ) (d : κ → ℝ) :
    benchmarkSurplus τ m b d = m.utility d - τ.payment (m.netCons d b) := by rfl

/-- Community market mechanism specifying a price map `price : (ι → ℝ) → ℝ` and member payment
functions `payment : ι → (ι → ℝ) → ℝ → ℝ`. -/
structure CommunityMechanism (ι : Type*) where
  /-- Announced community price `Γ^χ(b)`. -/
  price : (ι → ℝ) → ℝ
  /-- Member payment rule `P^χ_i(b, z_i)`. -/
  payment : ι → (ι → ℝ) → ℝ → ℝ

/-- Community member surplus `m.utility d - χ.payment i b (m.netCons d (b i))`. -/
noncomputable def memberSurplus {ι κ : Type*} [Fintype κ] (χ : CommunityMechanism ι) (i : ι)
    (m : Prosumer κ) (b : ι → ℝ) (d : κ → ℝ) : ℝ :=
  m.utility d - χ.payment i b (m.netCons d (b i))

lemma memberSurplus_def {ι κ : Type*} [Fintype κ] (χ : CommunityMechanism ι) (i : ι)
    (m : Prosumer κ) (b : ι → ℝ) (d : κ → ℝ) :
    memberSurplus χ i m b d = m.utility d - χ.payment i b (m.netCons d (b i)) := by rfl

/-- Centralized community social welfare
`(∑ i, (m i).utility (d i)) - τ.payment (∑ i, (m i).netCons (d i) (b i))`. -/
noncomputable def communityWelfare {ι κ : Type*} [Fintype ι] [Fintype κ] (τ : NemTariff)
    (m : ι → Prosumer κ) (b : ι → ℝ) (d : ι → κ → ℝ) : ℝ :=
  (∑ i : ι, (m i).utility (d i)) - τ.payment (∑ i : ι, (m i).netCons (d i) (b i))

lemma communityWelfare_def {ι κ : Type*} [Fintype ι] [Fintype κ] (τ : NemTariff)
    (m : ι → Prosumer κ) (b : ι → ℝ) (d : ι → κ → ℝ) :
    communityWelfare τ m b d =
      (∑ i : ι, (m i).utility (d i)) - τ.payment (∑ i : ι, (m i).netCons (d i) (b i)) := by rfl

/-- Generalized cost-causation principle: a mechanism `χ` evaluated at induced net consumptions
`zStar` and achieved member surpluses `sStar` satisfies individual rationality, profit neutrality,
equal treatment of equals, monotonicity, and strict cost-causation sign against benchmark
surpluses `sBench`. -/
structure GeneralizedCostCausation {ι : Type*} [Fintype ι] (τ : NemTariff)
    (χ : CommunityMechanism ι) (b : ι → ℝ)
    (zStar : ι → ℝ) (sStar : ι → ℝ) (sBench : ι → ℝ) : Prop where
  /-- Individual rationality: every member achieves at least benchmark surplus. -/
  individual_rationality : ∀ i : ι, sBench i ≤ sStar i
  /-- Profit neutrality: aggregate member payments equal the DSO PCC bill. -/
  profit_neutrality : ∑ i : ι, χ.payment i b (zStar i) = τ.payment (∑ i : ι, zStar i)
  /-- Equal treatment of equals: equal net consumptions incur equal payments. -/
  equal_treatment : ∀ i j : ι, zStar i = zStar j → χ.payment i b (zStar i) = χ.payment j b (zStar j)
  /-- Monotonicity: smaller same-sign net consumption magnitude incurs smaller payment magnitude. -/
  monotonicity : ∀ i j : ι,
    |zStar j| ≤ |zStar i| → 0 ≤ zStar i * zStar j →
      |χ.payment j b (zStar j)| ≤ |χ.payment i b (zStar i)|
  /-- Cost-causation penalty and cost-mitigation reward: strict positive/negative payment signs
  for strict net importers/exporters. -/
  cost_causation_sign : ∀ i : ι,
    (0 < zStar i → 0 < χ.payment i b (zStar i)) ∧
    (zStar i < 0 → χ.payment i b (zStar i) < 0)

/-- Weak generalized cost-causation principle valid even when `τ.piMinus = 0`, replacing strict
positive/negative payment signs with nonstrict `0 ≤` and `≤ 0` bounds. -/
structure WeakGeneralizedCostCausation {ι : Type*} [Fintype ι] (τ : NemTariff)
    (χ : CommunityMechanism ι) (b : ι → ℝ)
    (zStar : ι → ℝ) (sStar : ι → ℝ) (sBench : ι → ℝ) : Prop where
  /-- Individual rationality: every member achieves at least benchmark surplus. -/
  individual_rationality : ∀ i : ι, sBench i ≤ sStar i
  /-- Profit neutrality: aggregate member payments equal the DSO PCC bill. -/
  profit_neutrality : ∑ i : ι, χ.payment i b (zStar i) = τ.payment (∑ i : ι, zStar i)
  /-- Equal treatment of equals: equal net consumptions incur equal payments. -/
  equal_treatment : ∀ i j : ι, zStar i = zStar j → χ.payment i b (zStar i) = χ.payment j b (zStar j)
  /-- Monotonicity: smaller same-sign net consumption magnitude incurs smaller payment magnitude. -/
  monotonicity : ∀ i j : ι,
    |zStar j| ≤ |zStar i| → 0 ≤ zStar i * zStar j →
      |χ.payment j b (zStar j)| ≤ |χ.payment i b (zStar i)|
  /-- Weak cost-causation sign: nonnegative payment for net import and nonpositive payment for
  net export. -/
  cost_causation_sign_weak : ∀ i : ι,
    (0 < zStar i → 0 ≤ χ.payment i b (zStar i)) ∧
    (zStar i < 0 → χ.payment i b (zStar i) ≤ 0)

/-- Decentralized welfare optimality: a mechanism `χ` with member-optimal schedules `dStar`
induces aggregate member surplus equal to the maximum centralized community welfare over all
individually feasible schedules. -/
def IsDecentralizedWelfareOptimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (χ : CommunityMechanism ι) (dStar : ι → κ → ℝ) : Prop :=
  (∀ i : ι, (m i).IsFeasibleSchedule (b i) (dStar i)) ∧
  (∀ i : ι, ∀ d : κ → ℝ, (m i).IsFeasibleSchedule (b i) d →
    memberSurplus χ i (m i) b d ≤ memberSurplus χ i (m i) b (dStar i)) ∧
  (∀ d : ι → κ → ℝ, (∀ i : ι, (m i).IsFeasibleSchedule (b i) (d i)) →
    communityWelfare τ m b d ≤ ∑ i : ι, memberSurplus χ i (m i) b (dStar i)) ∧
  (∑ i : ι, memberSurplus χ i (m i) b (dStar i) = communityWelfare τ m b dStar)

lemma isDecentralizedWelfareOptimal_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ)
    (χ : CommunityMechanism ι) (dStar : ι → κ → ℝ) :
    IsDecentralizedWelfareOptimal τ m b χ dStar ↔
      (∀ i : ι, (m i).IsFeasibleSchedule (b i) (dStar i)) ∧
      (∀ i : ι, ∀ d : κ → ℝ, (m i).IsFeasibleSchedule (b i) d →
        memberSurplus χ i (m i) b d ≤ memberSurplus χ i (m i) b (dStar i)) ∧
      (∀ d : ι → κ → ℝ, (∀ i : ι, (m i).IsFeasibleSchedule (b i) (d i)) →
        communityWelfare τ m b d ≤ ∑ i : ι, memberSurplus χ i (m i) b (dStar i)) ∧
      (∑ i : ι, memberSurplus χ i (m i) b (dStar i) = communityWelfare τ m b dStar) := by rfl

end Papers.arxiv_2310_07157
