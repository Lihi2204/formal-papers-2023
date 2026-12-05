module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Group Fairness Metrics, Hypothesis Testing Framework, and CVaR Fairness

Core definitions and structural properties for multi-group fairness evaluation
(`arXiv:2312.03867v2`, Sections 2–4 and Appendix B):

1. **Audit outcomes & composite hypothesis testing** (`Section 2`, `def:Hypothesis_Test`):
   individual tuples `(x, g, y, ŷ)`, finite group weights `w : G → ℝ`
   (`ProbabilityTheory.IsProbDist`), i.i.d. product distributions `iidProductPMF`, hypothesis
   regions `nullRegion` and `altRegion`, decision rules `DecisionRule`, and average error
   probability `testErrorProb`.
2. **Max-gap fairness & instantiations** (`Section 3`, `def:multi_group_fairness`,
   `eg:equal_opportunity`, `eg:statistical_parity`): conditional group quality of service
   `condGroupQoS`, group-weighted average quality of service `avgQualityOfService`, per-group
   disparity `groupFairnessGap`, worst-case disparity `maxGapFairness`, and instantiations to
   Equal Opportunity and Statistical Parity.
3. **CVaR multi-group fairness** (`Section 4`, `def:CVaRFairness`, `eg:equal_CVaR`,
   `lem:apx_bounded_CVaR`, `prop:CVaRLowerBound`, `prop:recover_fairness_knwing_g`):
   upper-tail CVaR fairness `cvarFairness`, boundedness in `[0, 1]`, lower-bound dominance
   `cvarFairness ≤ maxGapFairness`, and exact recovery of `maxGapFairness` at `α* = 1 - w g*`.

## Source correspondence

* `main.tex`:
  `\label{def:Hypothesis_Test}`, `\label{prop:CVaRLowerBound}`.
* `theoretical.tex`:
  `\label{lem:apx_bounded_CVaR}`,
  `\label{prop:recover_fairness_knwing_g}`.

## Formalization notes

* In Proposition 2, choosing `α* = 1 - w_{g*} ∈ [0, 1)`
  requires `0 < w_{g*}` at a maximizing group `g*` (which holds automatically when `w` is uniform).
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

section AuditModel

/-- An individual audit observation `z = (x, g, y, ŷ)` consisting of feature vector `x : X`,
protected group `g : G`, true binary label `y : Bool`, and predicted binary label `ŷ : Bool`. -/
abbrev AuditOutcome (X G : Type*) := X × G × Bool × Bool

/-- Feature vector `x` of an audit observation. -/
def AuditOutcome.feat {X G : Type*} (z : AuditOutcome X G) : X := z.1

@[simp]
lemma AuditOutcome.feat_apply {X G : Type*} (x : X) (g : G) (y yHat : Bool) :
    AuditOutcome.feat (x, g, y, yHat) = x := by rfl

/-- Protected group `g` of an audit observation. -/
def AuditOutcome.group {X G : Type*} (z : AuditOutcome X G) : G := z.2.1

@[simp]
lemma AuditOutcome.group_apply {X G : Type*} (x : X) (g : G) (y yHat : Bool) :
    AuditOutcome.group (x, g, y, yHat) = g := by rfl

/-- True binary label `y` of an audit observation. -/
def AuditOutcome.label {X G : Type*} (z : AuditOutcome X G) : Bool := z.2.2.1

@[simp]
lemma AuditOutcome.label_apply {X G : Type*} (x : X) (g : G) (y yHat : Bool) :
    AuditOutcome.label (x, g, y, yHat) = y := by rfl

/-- Predicted binary label `ŷ` of an audit observation. -/
def AuditOutcome.pred {X G : Type*} (z : AuditOutcome X G) : Bool := z.2.2.2

@[simp]
lemma AuditOutcome.pred_apply {X G : Type*} (x : X) (g : G) (y yHat : Bool) :
    AuditOutcome.pred (x, g, y, yHat) = yHat := by rfl

/-- Real-valued binary indicator `1{ŷ = true}` used as the quality-of-service function `L` in
Equal Opportunity and Statistical Parity. -/
def predIndicator {X G : Type*} (z : AuditOutcome X G) : ℝ :=
  if z.pred then 1 else 0

@[simp]
lemma predIndicator_apply {X G : Type*} (z : AuditOutcome X G) :
    predIndicator z = if z.pred then 1 else 0 := by rfl

lemma predIndicator_mem_zero_one {X G : Type*} (z : AuditOutcome X G) :
    predIndicator z = 0 ∨ predIndicator z = 1 := by
  unfold predIndicator
  split_ifs <;> simp

lemma predIndicator_mem_Icc {X G : Type*} (z : AuditOutcome X G) :
    predIndicator z ∈ Set.Icc (0 : ℝ) 1 := by
  rcases predIndicator_mem_zero_one z with h | h <;> rw [h] <;> norm_num

end AuditModel

section HypothesisTesting

variable {Z : Type*}

/-- Null hypothesis region `𝒫₀ = {P | F P = 0}` for an `ε`-test (`eq:hyp_reg_0`). -/
def nullRegion (F : PMF Z → ℝ) : Set (PMF Z) :=
  {P | F P = 0}

@[simp]
lemma mem_nullRegion_iff {F : PMF Z → ℝ} {P : PMF Z} :
    P ∈ nullRegion F ↔ F P = 0 := by rfl

/-- Alternative hypothesis region `𝒫₁(ε) = {P | ε ≤ F P}` for an `ε`-test (`eq:hyp_reg_1`). -/
def altRegion (F : PMF Z → ℝ) (ε : ℝ) : Set (PMF Z) :=
  {P | ε ≤ F P}

@[simp]
lemma mem_altRegion_iff {F : PMF Z → ℝ} {ε : ℝ} {P : PMF Z} :
    P ∈ altRegion F ε ↔ ε ≤ F P := by rfl

/-- A deterministic binary decision function `ψ : Z^n → Bool` (`def:Hypothesis_Test`). -/
abbrev DecisionRule (Z : Type*) (n : ℕ) := (Fin n → Z) → Bool

/-- Independent `n`-fold product distribution `P^n` on `Fin n → Z`, delegating to `PMF.pi`. -/
noncomputable def iidProductPMF (P : PMF Z) (n : ℕ) : PMF (Fin n → Z) :=
  PMF.pi fun _ : Fin n ↦ P

lemma iidProductPMF_def (P : PMF Z) (n : ℕ) :
    iidProductPMF P n = PMF.pi fun _ : Fin n ↦ P := by rfl

@[simp]
lemma iidProductPMF_apply (P : PMF Z) (n : ℕ) (ω : Fin n → Z) :
    iidProductPMF P n ω = ∏ i : Fin n, P (ω i) :=
  PMF.pi_apply (fun _ : Fin n ↦ P) ω

/-- Average probability of error `P_error(ψ) = (P₀^n(ψ = true) + P₁^n(ψ = false)) / 2` under a
uniform prior over `H₀` and `H₁` (`def:Hypothesis_Test`, `eq:error_prob`). -/
noncomputable def testErrorProb [Fintype Z] (P₀ P₁ : PMF Z) (n : ℕ) (ψ : DecisionRule Z n) : ℝ :=
  ((∑ ω : Fin n → Z, if ψ ω = true then (iidProductPMF P₀ n ω).toReal else 0) +
    (∑ ω : Fin n → Z, if ψ ω = false then (iidProductPMF P₁ n ω).toReal else 0)) / 2

lemma testErrorProb_def [Fintype Z] (P₀ P₁ : PMF Z) (n : ℕ) (ψ : DecisionRule Z n) :
    testErrorProb P₀ P₁ n ψ =
      ((∑ ω : Fin n → Z, if ψ ω = true then (iidProductPMF P₀ n ω).toReal else 0) +
        (∑ ω : Fin n → Z, if ψ ω = false then (iidProductPMF P₁ n ω).toReal else 0)) / 2 := by
  rfl

lemma testErrorProb_nonneg [Fintype Z] (P₀ P₁ : PMF Z) (n : ℕ) (ψ : DecisionRule Z n) :
    0 ≤ testErrorProb P₀ P₁ n ψ := by
  unfold testErrorProb
  have h0 : 0 ≤ ∑ ω : Fin n → Z, if ψ ω = true then (iidProductPMF P₀ n ω).toReal else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have h1 : 0 ≤ ∑ ω : Fin n → Z, if ψ ω = false then (iidProductPMF P₁ n ω).toReal else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  linarith

end HypothesisTesting

section MaxGapAndCVaR

variable {Z G : Type*} [Fintype Z]

/-- Marginal group probability `P(G = g)` induced by `P : PMF Z` and group map `group : Z → G`. -/
noncomputable def groupMarginal (P : PMF Z) (group : Z → G) (g : G) : ℝ := by
  classical
  exact ∑ z : Z, if group z = g then (P z).toReal else 0

lemma groupMarginal_apply [DecidableEq G] (P : PMF Z) (group : Z → G) (g : G) :
    groupMarginal P group g = ∑ z : Z, if group z = g then (P z).toReal else 0 := by
  unfold groupMarginal
  congr with z
  split_ifs <;> rfl

lemma groupMarginal_nonneg (P : PMF Z) (group : Z → G) (g : G) :
    0 ≤ groupMarginal P group g := by
  classical
  rw [groupMarginal_apply]
  exact Finset.sum_nonneg fun z _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

lemma sum_groupMarginal [Fintype G] (P : PMF Z) (group : Z → G) :
    ∑ g : G, groupMarginal P group g = 1 := by
  classical
  simp_rw [groupMarginal_apply]
  rw [Finset.sum_comm]
  have hpt : ∀ z : Z,
      (∑ g : G, if group z = g then (P z).toReal else 0) = (P z).toReal := fun z ↦ by
    simp
  simp_rw [hpt]
  exact P.sum_toReal_eq_one

lemma isProbDist_groupMarginal [Fintype G] (P : PMF Z) (group : Z → G) :
    IsProbDist (groupMarginal P group) :=
  isProbDist_iff.mpr ⟨groupMarginal_nonneg P group, sum_groupMarginal P group⟩

/-- Conditional expectation `𝔼_P[L(Z) | G = g]`, guarded to return `0` when `P(G = g) = 0`. -/
noncomputable def condGroupQoS (P : PMF Z) (group : Z → G) (L : Z → ℝ) (g : G) : ℝ := by
  classical
  exact if groupMarginal P group g = 0 then 0
    else (∑ z : Z, if group z = g then (P z).toReal * L z else 0) / groupMarginal P group g

lemma condGroupQoS_eq_div [DecidableEq G] {P : PMF Z} {group : Z → G} {L : Z → ℝ} {g : G}
    (hg : groupMarginal P group g ≠ 0) :
    condGroupQoS P group L g =
      (∑ z : Z, if group z = g then (P z).toReal * L z else 0) / groupMarginal P group g := by
  unfold condGroupQoS
  rw [ite_eq_right hg]
  congr 2 with z
  split_ifs <;> rfl

lemma condGroupQoS_mem_Icc {P : PMF Z} {group : Z → G} {L : Z → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) (g : G) :
    condGroupQoS P group L g ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases hg0 : groupMarginal P group g = 0
  · unfold condGroupQoS
    rw [ite_eq_left hg0]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [condGroupQoS_eq_div hg0]
    have hpos : 0 < groupMarginal P group g :=
      lt_of_le_of_ne (groupMarginal_nonneg P group g) (Ne.symm hg0)
    refine ⟨div_nonneg (Finset.sum_nonneg fun z _ ↦ ?_) hpos.le,
      (div_le_one hpos).mpr ?_⟩
    · split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (hL z).1
      · exact le_rfl
    · rw [groupMarginal_apply]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      split_ifs
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hL z).2
      · exact le_rfl

/-- Group-weighted average quality of service `L̄(w) = ∑_{g ∈ 𝒢} w_g 𝔼_P[L(Z) | G = g]`
(`eq:globaltg`). -/
noncomputable def avgQualityOfService [Fintype G] (P : PMF Z) (group : Z → G) (L : Z → ℝ)
    (w : G → ℝ) : ℝ :=
  ∑ g : G, w g * condGroupQoS P group L g

lemma avgQualityOfService_def [Fintype G] (P : PMF Z) (group : Z → G) (L : Z → ℝ)
    (w : G → ℝ) :
    avgQualityOfService P group L w = ∑ g : G, w g * condGroupQoS P group L g := by rfl

lemma avgQualityOfService_mem_Icc [Fintype G] {P : PMF Z} {group : Z → G} {L : Z → ℝ} {w : G → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) (hw : IsProbDist w) :
    avgQualityOfService P group L w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold avgQualityOfService
  refine ⟨Finset.sum_nonneg fun g _ ↦ mul_nonneg (hw.nonneg g) (condGroupQoS_mem_Icc hL g).1, ?_⟩
  calc ∑ g : G, w g * condGroupQoS P group L g
      ≤ ∑ g : G, w g * 1 := Finset.sum_le_sum fun g _ ↦
        mul_le_mul_of_nonneg_left (condGroupQoS_mem_Icc hL g).2 (hw.nonneg g)
    _ = 1 := by simp [hw.sum_eq_one]

/-- When `w = groupMarginal P group`, the weighted average quality of service equals the
unconditional expectation `𝔼_P[L(Z)]` (`main.tex`, `eg:statistical_parity`). -/
theorem avgQualityOfService_groupMarginal [Fintype G] (P : PMF Z) (group : Z → G) (L : Z → ℝ) :
    avgQualityOfService P group L (groupMarginal P group) = ∑ z : Z, (P z).toReal * L z := by
  classical
  unfold avgQualityOfService
  have hterm : ∀ g : G,
      groupMarginal P group g * condGroupQoS P group L g =
        ∑ z : Z, if group z = g then (P z).toReal * L z else 0 := fun g ↦ by
    by_cases hg0 : groupMarginal P group g = 0
    · rw [hg0, zero_mul]
      have hmarg : (∑ z : Z, if group z = g then (P z).toReal else 0) = 0 := by
        rw [← groupMarginal_apply, hg0]
      have hnonneg : ∀ z ∈ (Finset.univ : Finset Z),
          0 ≤ if group z = g then (P z).toReal else 0 := fun z _ ↦ by
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hmarg
      symm
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      split_ifs with hzg
      · have hpz : (P z).toReal = 0 := by simpa [hzg] using hzero z hz
        rw [hpz, zero_mul]
      · rfl
    · rw [condGroupQoS_eq_div hg0, mul_div_cancel₀ _ hg0]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ by simp

/-- Conditional distribution `P(· | G = g)` on `Z` when `groupMarginal P group g > 0`. -/
noncomputable def condGroupPMF (P : PMF Z) (group : Z → G) (g : G)
    (hg : 0 < groupMarginal P group g) : PMF Z := by
  classical
  let f : Z → ℝ := fun z ↦ if group z = g then (P z).toReal / groupMarginal P group g else 0
  have hf_nn : ∀ z : Z, 0 ≤ f z := fun z ↦ by
    dsimp [f]
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hg.le
    · exact le_rfl
  have hf_sum : ∑ z : Z, ENNReal.ofReal (f z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hf_nn z]
    have hsum_real : (∑ z : Z, f z) = 1 := by
      have hite : ∀ z : Z, f z = (if group z = g then (P z).toReal else 0) /
          groupMarginal P group g := fun z ↦ by
        dsimp [f]
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_div, ← groupMarginal_apply]
      exact div_self hg.ne'
    rw [hsum_real, ENNReal.ofReal_one]
  exact PMF.ofFintype (fun z ↦ ENNReal.ofReal (f z)) hf_sum

@[simp]
lemma condGroupPMF_apply [DecidableEq G] (P : PMF Z) (group : Z → G) (g : G)
    (hg : 0 < groupMarginal P group g) (z : Z) :
    (condGroupPMF P group g hg z).toReal =
      if group z = g then (P z).toReal / groupMarginal P group g else 0 := by
  classical
  unfold condGroupPMF
  simp only [PMF.ofFintype_apply]
  have hnn : 0 ≤ if group z = g then (P z).toReal / groupMarginal P group g else 0 := by
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hg.le
    · exact le_rfl
  rw [ENNReal.toReal_ofReal]
  · split_ifs <;> rfl
  · convert hnn using 2

lemma condGroupQoS_eq_sum_condGroupPMF {P : PMF Z} {group : Z → G} {L : Z → ℝ} {g : G}
    (hg : 0 < groupMarginal P group g) :
    condGroupQoS P group L g = ∑ z : Z, (condGroupPMF P group g hg z).toReal * L z := by
  classical
  rw [condGroupQoS_eq_div hg.ne', Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [condGroupPMF_apply]
  split_ifs <;> ring

/-- Per-group fairness disparity `Δ(g; P, L, w) = |𝔼_P[L(Z) | G = g] - L̄(w)|`
(`eq:garppergroup`). -/
noncomputable def groupFairnessGap [Fintype G] (P : PMF Z) (group : Z → G) (L : Z → ℝ) (w : G → ℝ)
    (g : G) : ℝ :=
  |condGroupQoS P group L g - avgQualityOfService P group L w|

lemma groupFairnessGap_def [Fintype G] (P : PMF Z) (group : Z → G) (L : Z → ℝ) (w : G → ℝ)
    (g : G) :
    groupFairnessGap P group L w g =
      |condGroupQoS P group L g - avgQualityOfService P group L w| := by rfl

lemma groupFairnessGap_nonneg [Fintype G] (P : PMF Z) (group : Z → G) (L : Z → ℝ) (w : G → ℝ)
    (g : G) :
    0 ≤ groupFairnessGap P group L w g :=
  abs_nonneg _

lemma groupFairnessGap_le_one [Fintype G] {P : PMF Z} {group : Z → G} {L : Z → ℝ} {w : G → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) (hw : IsProbDist w) (g : G) :
    groupFairnessGap P group L w g ≤ 1 := by
  have hg := condGroupQoS_mem_Icc (P := P) (group := group) hL g
  have havg := avgQualityOfService_mem_Icc (P := P) (group := group) hL hw
  unfold groupFairnessGap
  rw [abs_le]
  constructor <;> linarith [hg.1, hg.2, havg.1, havg.2]

/-- **Max-gap fairness** `F_MaxGap(P, L, w) = max_{g ∈ 𝒢} Δ(g; P, L, w)`
(`def:multi_group_fairness`, `eq:gapintersec`). -/
noncomputable def maxGapFairness [Fintype G] [Nonempty G] (P : PMF Z) (group : Z → G) (L : Z → ℝ)
    (w : G → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (groupFairnessGap P group L w)

lemma maxGapFairness_def [Fintype G] [Nonempty G] (P : PMF Z) (group : Z → G) (L : Z → ℝ)
    (w : G → ℝ) :
    maxGapFairness P group L w =
      Finset.univ.sup' Finset.univ_nonempty (groupFairnessGap P group L w) := by rfl

lemma le_maxGapFairness [Fintype G] [Nonempty G] (P : PMF Z) (group : Z → G) (L : Z → ℝ)
    (w : G → ℝ) (g : G) :
    groupFairnessGap P group L w g ≤ maxGapFairness P group L w :=
  Finset.le_sup' (groupFairnessGap P group L w) (Finset.mem_univ g)

lemma maxGapFairness_le_iff [Fintype G] [Nonempty G] (P : PMF Z) (group : Z → G) (L : Z → ℝ)
    (w : G → ℝ) (c : ℝ) :
    maxGapFairness P group L w ≤ c ↔ ∀ g : G, groupFairnessGap P group L w g ≤ c := by
  unfold maxGapFairness
  simp

/-- **Lemma 2 (`lem:apx_bounded_CVaR`)**: For `L : Z → {0, 1}` (more generally `L(z) ∈ [0, 1]`) and
`w ∈ Δ^{|𝒢|}`, `0 ≤ F_MaxGap(P, L, w) ≤ 1`. -/
theorem maxGapFairness_mem_Icc [Fintype G] [Nonempty G] {P : PMF Z} {group : Z → G} {L : Z → ℝ}
    {w : G → ℝ} (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) (hw : IsProbDist w) :
    maxGapFairness P group L w ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  refine ⟨(groupFairnessGap_nonneg P group L w g₀).trans (le_maxGapFairness P group L w g₀), ?_⟩
  rw [maxGapFairness_le_iff]
  exact fun g ↦ groupFairnessGap_le_one hL hw g

/-- **Example 2 (`eg:statistical_parity`)**: Statistical Parity violation
`max_{g ∈ 𝒢} |Pr(Ŷ = 1 | G = g) - ∑_{g'} w_{g'} Pr(Ŷ = 1 | G = g')|` equals
`maxGapFairness P AuditOutcome.group predIndicator w`. -/
theorem maxGapFairness_statisticalParity_eq {X : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (P : PMF (AuditOutcome X G)) (w : G → ℝ) :
    maxGapFairness P AuditOutcome.group predIndicator w =
      Finset.univ.sup' Finset.univ_nonempty fun g : G ↦
        |condGroupQoS P AuditOutcome.group predIndicator g -
          ∑ g' : G, w g' * condGroupQoS P AuditOutcome.group predIndicator g'| := by rfl

/-- Conditional distribution `P_Z(· | Y = y₀)` on `AuditOutcome X G` when `P_Z(Y = y₀) > 0`,
used in Example 1 (`eg:equal_opportunity`, `y₀ = false`). -/
noncomputable def condLabelPMF {X : Type*} [Fintype X] [Fintype G]
    (P : PMF (AuditOutcome X G)) (y₀ : Bool)
    (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal else 0) :
    PMF (AuditOutcome X G) := by
  let denom : ℝ := ∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal else 0
  have hnonneg : ∀ z : AuditOutcome X G,
      0 ≤ if z.label = y₀ then (P z).toReal / denom else 0 := fun z ↦ by
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hy₀.le
    · exact le_rfl
  have hsum : ∑ z : AuditOutcome X G,
      ENNReal.ofReal (if z.label = y₀ then (P z).toReal / denom else 0) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hnonneg z]
    have hsum_real :
        (∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal / denom else 0) = 1 := by
      have hite : ∀ z : AuditOutcome X G,
          (if z.label = y₀ then (P z).toReal / denom else 0) =
            (if z.label = y₀ then (P z).toReal else 0) / denom := fun z ↦ by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_div]
      exact div_self hy₀.ne'
    rw [hsum_real, ENNReal.ofReal_one]
  exact PMF.ofFintype
    (fun z ↦ ENNReal.ofReal (if z.label = y₀ then (P z).toReal / denom else 0)) hsum

@[simp]
lemma condLabelPMF_apply {X : Type*} [Fintype X] [Fintype G]
    (P : PMF (AuditOutcome X G)) (y₀ : Bool)
    (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal else 0)
    (z : AuditOutcome X G) :
    (condLabelPMF P y₀ hy₀ z).toReal =
      if z.label = y₀ then
        (P z).toReal / (∑ z' : AuditOutcome X G, if z'.label = y₀ then (P z').toReal else 0)
      else 0 := by
  unfold condLabelPMF
  simp only [PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal]
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg hy₀.le
  · exact le_rfl

/-- Canceling the conditioning mass `P(Y = y₀)` in `condGroupQoS (condLabelPMF P y₀ hy₀)`
recovers the conditional positive-prediction rate `Pr(Ŷ = 1 | Y = y₀, G = g)` (`main.tex`,
`eg:equal_opportunity`). -/
theorem condGroupQoS_condLabelPMF_eq {X : Type*} [Fintype X] [Fintype G] [DecidableEq G]
    (P : PMF (AuditOutcome X G)) (y₀ : Bool)
    (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal else 0) (g : G) :
    condGroupQoS (condLabelPMF P y₀ hy₀) AuditOutcome.group predIndicator g =
      (∑ z : AuditOutcome X G,
        if z.label = y₀ ∧ z.group = g ∧ z.pred = true then (P z).toReal else 0) /
      (∑ z : AuditOutcome X G,
        if z.label = y₀ ∧ z.group = g then (P z).toReal else 0) := by
  let d : ℝ := ∑ z : AuditOutcome X G, if z.label = y₀ then (P z).toReal else 0
  let num : ℝ := ∑ z : AuditOutcome X G,
    if z.label = y₀ ∧ z.group = g ∧ z.pred = true then (P z).toReal else 0
  let den : ℝ := ∑ z : AuditOutcome X G,
    if z.label = y₀ ∧ z.group = g then (P z).toReal else 0
  change condGroupQoS (condLabelPMF P y₀ hy₀) AuditOutcome.group predIndicator g = num / den
  have hd_ne : d ≠ 0 := hy₀.ne'
  have hmarg : groupMarginal (condLabelPMF P y₀ hy₀) AuditOutcome.group g = den / d := by
    rw [groupMarginal_apply]
    simp_rw [condLabelPMF_apply]
    have hpt : ∀ z : AuditOutcome X G,
        (if z.group = g then
          (if z.label = y₀ then (P z).toReal / d else 0) else 0) =
          (if z.label = y₀ ∧ z.group = g then (P z).toReal else 0) / d := fun z ↦ by
      by_cases hzl : z.label = y₀ <;> by_cases hzg : z.group = g <;> simp [hzl, hzg, d]
    rw [Finset.sum_congr rfl fun z _ ↦ hpt z, ← Finset.sum_div]
  by_cases hden : den = 0
  · have hmarg0 : groupMarginal (condLabelPMF P y₀ hy₀) AuditOutcome.group g = 0 := by
      rw [hmarg, hden, zero_div]
    have hlhs : condGroupQoS (condLabelPMF P y₀ hy₀) AuditOutcome.group predIndicator g = 0 := by
      unfold condGroupQoS
      exact ite_eq_left_iff.mpr fun h ↦ absurd hmarg0 h
    rw [hlhs, hden, div_zero]
  · have hmarg_ne : groupMarginal (condLabelPMF P y₀ hy₀) AuditOutcome.group g ≠ 0 := by
      rw [hmarg]
      exact div_ne_zero hden hd_ne
    rw [condGroupQoS_eq_div hmarg_ne, hmarg]
    have hnum : (∑ z : AuditOutcome X G,
        if z.group = g then (condLabelPMF P y₀ hy₀ z).toReal * predIndicator z else 0) =
        num / d := by
      simp_rw [condLabelPMF_apply, predIndicator_apply]
      have hpt : ∀ z : AuditOutcome X G,
          (if z.group = g then
            (if z.label = y₀ then (P z).toReal / d else 0) * (if z.pred then 1 else 0) else 0) =
            (if z.label = y₀ ∧ z.group = g ∧ z.pred = true then (P z).toReal else 0) / d :=
        fun z ↦ by
          by_cases hzl : z.label = y₀ <;> by_cases hzg : z.group = g <;>
            by_cases hzp : z.pred <;> simp [hzl, hzg, hzp, d]
      rw [Finset.sum_congr rfl fun z _ ↦ hpt z, ← Finset.sum_div]
    rw [hnum, div_div_div_cancel_right₀ hd_ne]

/-- **Example 1 (`eg:equal_opportunity`)**: Equal Opportunity violation
`max_{g ∈ 𝒢} |Pr(Ŷ = 1 | Y = 0, G = g) - ∑_{g'} w_{g'} Pr(Ŷ = 1 | Y = 0, G = g')|` equals
`maxGapFairness (condLabelPMF P false hy₀) AuditOutcome.group predIndicator w`. -/
theorem maxGapFairness_equalOpportunity_eq {X : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (P : PMF (AuditOutcome X G)) (w : G → ℝ)
    (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P z).toReal else 0) :
    maxGapFairness (condLabelPMF P false hy₀) AuditOutcome.group predIndicator w =
      Finset.univ.sup' Finset.univ_nonempty fun g : G ↦
        |condGroupQoS (condLabelPMF P false hy₀) AuditOutcome.group predIndicator g -
          ∑ g' : G, w g' *
            condGroupQoS (condLabelPMF P false hy₀) AuditOutcome.group predIndicator g'| := by rfl

/-- Feasible family of group subsets `Q ⊆ 𝒢` with total weight `∑_{g ∈ Q} w_g ≤ 1 - α`
(`def:CVaRFairness`). -/
noncomputable def cvarFeasibleSubsets [Fintype G] (w : G → ℝ) (α : ℝ) : Finset (Finset G) :=
  Finset.univ.powerset.filter fun Q : Finset G ↦ ∑ g ∈ Q, w g ≤ 1 - α

lemma cvarFeasibleSubsets_def [Fintype G] (w : G → ℝ) (α : ℝ) :
    cvarFeasibleSubsets w α =
      Finset.univ.powerset.filter fun Q : Finset G ↦ ∑ g ∈ Q, w g ≤ 1 - α := by rfl

@[simp]
lemma mem_cvarFeasibleSubsets_iff [Fintype G] {w : G → ℝ} {α : ℝ} {Q : Finset G} :
    Q ∈ cvarFeasibleSubsets w α ↔ ∑ g ∈ Q, w g ≤ 1 - α := by
  simp [cvarFeasibleSubsets]

lemma empty_mem_cvarFeasibleSubsets [Fintype G] (w : G → ℝ) {α : ℝ} (hα : α ≤ 1) :
    (∅ : Finset G) ∈ cvarFeasibleSubsets w α := by
  simp [cvarFeasibleSubsets, hα]

lemma cvarFeasibleSubsets_nonempty [Fintype G] (w : G → ℝ) {α : ℝ} (hα : α ≤ 1) :
    (cvarFeasibleSubsets w α).Nonempty :=
  ⟨∅, empty_mem_cvarFeasibleSubsets w hα⟩

/-- **CVaR multi-group fairness** (`def:CVaRFairness`):
`F_CVaR_α(w; P, L) = (1 - α)⁻¹ max_{Q ⊆ 𝒢 : ∑_{g ∈ Q} w_g ≤ 1 - α} ∑_{g ∈ Q} w_g Δ(g; P, L, w)`. -/
noncomputable def cvarFairness [Fintype G] (α : ℝ) (w : G → ℝ) (P : PMF Z) (group : Z → G)
    (L : Z → ℝ) : ℝ :=
  if hα : α < 1 then
    (1 - α)⁻¹ * (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.le)
      (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g)
  else 0

lemma cvarFairness_def [Fintype G] (α : ℝ) (w : G → ℝ) (P : PMF Z) (group : Z → G)
    (L : Z → ℝ) :
    cvarFairness α w P group L =
      if hα : α < 1 then
        (1 - α)⁻¹ * (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.le)
          (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g)
      else 0 := by rfl

lemma cvarFairness_eq_of_lt_one [Fintype G] {α : ℝ} (hα : α < 1) (w : G → ℝ) (P : PMF Z)
    (group : Z → G) (L : Z → ℝ) :
    cvarFairness α w P group L =
      (1 - α)⁻¹ * (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.le)
        (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g) := by
  unfold cvarFairness
  exact dite_eq_left hα

/-- **Example 3 (`eg:equal_CVaR`)**: At `α = 3/4 = 0.75`, `F_CVaR_{0.75}` scales the tail sum over
subsets of total weight at most `1/4` by `4`. -/
theorem cvarFairness_three_quarters [Fintype G] (w : G → ℝ) (P : PMF Z) (group : Z → G)
    (L : Z → ℝ) :
    cvarFairness (3 / 4 : ℝ) w P group L =
      4 * (cvarFeasibleSubsets w (3 / 4 : ℝ)).sup'
        (cvarFeasibleSubsets_nonempty w (by norm_num))
        (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g) := by
  rw [cvarFairness_eq_of_lt_one (by norm_num), show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num]

/-- At `α = 0`, `F_CVaR_0(w; P, L)` equals the `w`-weighted average fairness gap across all
groups (`main.tex`, lines 805–808). -/
theorem cvarFairness_zero [Fintype G] {w : G → ℝ} (hw : IsProbDist w) (P : PMF Z)
    (group : Z → G) (L : Z → ℝ) :
    cvarFairness 0 w P group L = ∑ g : G, w g * groupFairnessGap P group L w g := by
  rw [cvarFairness_eq_of_lt_one zero_lt_one, sub_zero, inv_one, one_mul]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro Q _
    refine Finset.sum_le_univ_sum_of_nonneg fun g ↦
      mul_nonneg (hw.nonneg g) (groupFairnessGap_nonneg P group L w g)
  · have huniv : (Finset.univ : Finset G) ∈ cvarFeasibleSubsets w 0 := by
      simp [cvarFeasibleSubsets, hw.sum_eq_one]
    exact Finset.le_sup'
      (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g) huniv

/-- **Example 3 (`eg:equal_CVaR`)**: Instantiating `F_CVaR_{0.75}` on the Equal Opportunity
distribution `P_EO = P(· | Y = 0)` and indicator `L_EO(z) = 1{ŷ = 1}`
(`main.tex`, lines 815–832). -/
theorem cvarFairness_equalOpportunity_three_quarters {X : Type*} [Fintype X] [Fintype G]
    (w : G → ℝ) (P : PMF (AuditOutcome X G))
    (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P z).toReal else 0) :
    cvarFairness (3 / 4 : ℝ) w (condLabelPMF P false hy₀) AuditOutcome.group predIndicator =
      4 * (cvarFeasibleSubsets w (3 / 4 : ℝ)).sup'
        (cvarFeasibleSubsets_nonempty w (by norm_num))
        (fun Q : Finset G ↦ ∑ g ∈ Q, w g *
          |condGroupQoS (condLabelPMF P false hy₀) AuditOutcome.group predIndicator g -
            ∑ g' : G, w g' *
              condGroupQoS (condLabelPMF P false hy₀) AuditOutcome.group predIndicator g'|) :=
  cvarFairness_three_quarters w (condLabelPMF P false hy₀) AuditOutcome.group predIndicator

lemma cvarFairness_nonneg [Fintype G] (α : ℝ) (w : G → ℝ) (P : PMF Z)
    (group : Z → G) (L : Z → ℝ) :
    0 ≤ cvarFairness α w P group L := by
  by_cases hα : α < 1
  · rw [cvarFairness_eq_of_lt_one hα]
    refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα.le)) ?_
    have hemp := Finset.le_sup'
      (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g)
      (empty_mem_cvarFeasibleSubsets w hα.le)
    rw [Finset.sum_empty] at hemp
    exact hemp
  · unfold cvarFairness
    rw [dite_eq_right hα]

/-- **Proposition 3 (`prop:CVaRLowerBound`)**: For all `L : Z → {0, 1}`
(more generally `L(z) ∈ [0, 1]`), `w ∈ Δ^{|𝒢|}`, and `α ∈ [0, 1)`,
`0 ≤ F_CVaR_α(w; P, L) ≤ F_MaxGap(P, L, w) ≤ 1`. -/
theorem cvarFairness_le_maxGapFairness [Fintype G] [Nonempty G] {α : ℝ} (hα : α < 1) {w : G → ℝ}
    (hw : IsProbDist w) {P : PMF Z} {group : Z → G} {L : Z → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cvarFairness α w P group L ∧
      cvarFairness α w P group L ≤ maxGapFairness P group L w ∧
      maxGapFairness P group L w ≤ 1 := by
  refine ⟨cvarFairness_nonneg α w P group L, ?_, (maxGapFairness_mem_Icc hL hw).2⟩
  rw [cvarFairness_eq_of_lt_one hα]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  rw [inv_mul_le_iff₀ h1α]
  rw [Finset.sup'_le_iff]
  intro Q hQ
  have hQw : ∑ g ∈ Q, w g ≤ 1 - α := mem_cvarFeasibleSubsets_iff.mp hQ
  have hmg_nonneg : 0 ≤ maxGapFairness P group L w := (maxGapFairness_mem_Icc hL hw).1
  calc ∑ g ∈ Q, w g * groupFairnessGap P group L w g
      ≤ ∑ g ∈ Q, w g * maxGapFairness P group L w := Finset.sum_le_sum fun g _ ↦
        mul_le_mul_of_nonneg_left (le_maxGapFairness P group L w g) (hw.nonneg g)
    _ = (∑ g ∈ Q, w g) * maxGapFairness P group L w := by rw [Finset.sum_mul]
    _ ≤ (1 - α) * maxGapFairness P group L w :=
        mul_le_mul_of_nonneg_right hQw hmg_nonneg

/-- **Proposition 2 (`prop:recover_fairness_knwing_g`, general weights)**: When every group has
positive weight `0 < w_g`, there exists `α* ∈ [0, 1)` such that
`F_MaxGap(P, L, w) = F_CVaR_{α*}(w; P, L)`. -/
theorem exists_alpha_cvarFairness_eq_maxGapFairness [Fintype G] [Nonempty G] {w : G → ℝ}
    (hw : IsProbDist w) (hw_pos : ∀ g : G, 0 < w g) {P : PMF Z} {group : Z → G} {L : Z → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ αStar ∈ Set.Ico (0 : ℝ) 1,
      maxGapFairness P group L w = cvarFairness αStar w P group L := by
  obtain ⟨gStar, _, hgStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (groupFairnessGap P group L w)
  let αStar : ℝ := 1 - w gStar
  have hα0 : 0 ≤ αStar := sub_nonneg.mpr (hw.le_one gStar)
  have hα1 : αStar < 1 := sub_lt_self 1 (hw_pos gStar)
  refine ⟨αStar, ⟨hα0, hα1⟩, ?_⟩
  refine le_antisymm ?_ (cvarFairness_le_maxGapFairness hα1 hw hL).2.1
  rw [cvarFairness_eq_of_lt_one hα1]
  have h1α : 1 - αStar = w gStar := by dsimp [αStar]; ring
  have hmem : ({gStar} : Finset G) ∈ cvarFeasibleSubsets w αStar := by
    simp [cvarFeasibleSubsets, h1α]
  have hle_sup := Finset.le_sup'
    (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g) hmem
  simp only [Finset.sum_singleton] at hle_sup
  calc maxGapFairness P group L w
      = groupFairnessGap P group L w gStar := hgStar
    _ = (1 - αStar)⁻¹ * (w gStar * groupFairnessGap P group L w gStar) := by
        rw [h1α, inv_mul_cancel_left₀ (hw_pos gStar).ne']
    _ ≤ (1 - αStar)⁻¹ * (cvarFeasibleSubsets w αStar).sup'
          (cvarFeasibleSubsets_nonempty w hα1.le)
          (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g) :=
        mul_le_mul_of_nonneg_left hle_sup (inv_nonneg.mpr (sub_nonneg.mpr hα1.le))

/-- **Proposition 2 (`prop:recover_fairness_knwing_g`, uniform weights)**: When `w_g = 1 / |𝒢|` for
all `g ∈ 𝒢`, `α* = 1 - 1 / |𝒢| ∈ [0, 1)` satisfies `F_MaxGap(P, L, w) = F_CVaR_{α*}(w; P, L)`. -/
theorem cvarFairness_uniform_eq_maxGapFairness [Fintype G] [Nonempty G] {w : G → ℝ}
    (hw_unif : ∀ g : G, w g = (Fintype.card G : ℝ)⁻¹) {P : PMF Z} {group : Z → G} {L : Z → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) :
    maxGapFairness P group L w = cvarFairness (1 - (Fintype.card G : ℝ)⁻¹) w P group L := by
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hw : IsProbDist w := by
    rw [isProbDist_iff]
    refine ⟨fun g ↦ ?_, ?_⟩
    · rw [hw_unif g]; positivity
    · simp [hw_unif]
  obtain ⟨gStar, _, hgStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (groupFairnessGap P group L w)
  let αStar : ℝ := 1 - (Fintype.card G : ℝ)⁻¹
  have hα1 : αStar < 1 := sub_lt_self 1 (inv_pos.mpr hcard_pos)
  refine le_antisymm ?_ (cvarFairness_le_maxGapFairness hα1 hw hL).2.1
  rw [cvarFairness_eq_of_lt_one hα1]
  have h1α : 1 - αStar = (Fintype.card G : ℝ)⁻¹ := by dsimp [αStar]; ring
  have hmem : ({gStar} : Finset G) ∈ cvarFeasibleSubsets w αStar := by
    simp [cvarFeasibleSubsets, h1α, hw_unif]
  have hle_sup := Finset.le_sup'
    (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g) hmem
  rw [Finset.sum_singleton, hw_unif gStar] at hle_sup
  calc maxGapFairness P group L w
      = groupFairnessGap P group L w gStar := hgStar
    _ = (1 - αStar)⁻¹ * ((Fintype.card G : ℝ)⁻¹ * groupFairnessGap P group L w gStar) := by
        rw [h1α, inv_mul_cancel_left₀ (inv_ne_zero hcard_pos.ne')]
    _ ≤ (1 - αStar)⁻¹ * (cvarFeasibleSubsets w αStar).sup'
          (cvarFeasibleSubsets_nonempty w hα1.le)
          (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g) :=
        mul_le_mul_of_nonneg_left hle_sup (inv_nonneg.mpr (sub_nonneg.mpr hα1.le))

end MaxGapAndCVaR

end Papers.arxiv_2312_03867
