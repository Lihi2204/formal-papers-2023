module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parastoo Sadeghi, Chien-Hung Chien, "On the
   connection between the ABS perturbation methodology and differential privacy",
   arXiv:2303.13771 (v1), https://arxiv.org/abs/2303.13771. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13771.DifferentialPrivacy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# TableBuilder Design Guide, Tightness Bridges, and Minimal-Support Verification

This module extends `Papers.arxiv_2303_13771.DifferentialPrivacy` with the remaining Section 2–3
bridges, tightness guarantees, one-sided asymptotic refinements, and Example 1 minimal-support
verification from Sadeghi and Chien (`arXiv:2303.13771v1`):

1. **Counting query and dataset bridges**: equivalence `isCountingQuery_iff_hasSensitivity`
   between `IsCountingQuery` and `InformationTheory.HasSensitivity` with sensitivity `1`, the
   general predicate-count lemma `isNatCountingQuery_countPred`, and dataset-level differential
   privacy corollaries `proposition_2_isDifferentiallyPrivate` and
   `proposition_3_isDifferentiallyPrivate`.
2. **Closed-form variance, PMF maximum entropy, and unique optimal law**: the ratio formula
   `tableBuilderVar_eq_div`, PMF-level maximum-entropy optimality `tableBuilderPMF_max_entropy` and
   `pmfShannonEntropyReal_tableBuilder_max_entropy`, and existence and uniqueness of the
   maximum-entropy law on `[-D, D]` under a variance cap `existsUnique_max_entropy_pmf_of_var`.
3. **Extended-real privacy-loss characterization, leakage antitonicity, and non-negative
   tightness**:
   the `ℝ≥0∞` likelihood-ratio equivalence `mem_privacyLossSet_iff_ennreal_div`, antitonicity
   `tableBuilderDelta_anti` of `tableBuilderDelta γ D ε` in `ε`, exact cast equivalence
   `nonnegCountingMechanism_map_natCast` in the non-clipping regime `D ≤ q x`, and tightness and
   optimal DP results `proposition_2_nonneg_delta_tight`, `proposition_3_nonneg_dp`, and
   `proposition_3_nonneg_delta_tight` for natural-valued counting mechanisms.
4. **One-sided `nhdsWithin` limits, Example 1 minimal support, and joint witness**: directional
   convergence from above `tendsto_optVar_zero_left_nhdsWithin` and
   `tendsto_optDelta_zero_left_nhdsWithin` as `ι → 0⁻`, rigorous verification
   `example1_min_support_eq_25` that `D* = 25` is the exact minimal support parameter achieving
   `(1/2, 10⁻⁴)`-DP under `ι(D) = -2ε / (10 (4 D² - 1))`, and the unconditional joint-hypothesis
   witness `tableBuilder_standing_hypotheses_witness`.

## Main declarations

- `Papers.arxiv_2303_13771.isCountingQuery_iff_hasSensitivity`,
  `Papers.arxiv_2303_13771.isNatCountingQuery_countPred`,
  `Papers.arxiv_2303_13771.proposition_2_isDifferentiallyPrivate`,
  `Papers.arxiv_2303_13771.proposition_3_isDifferentiallyPrivate`: counting-query and dataset DP
  bridges.
- `Papers.arxiv_2303_13771.tableBuilderVar_eq_div`,
  `Papers.arxiv_2303_13771.tableBuilderPMF_max_entropy`,
  `Papers.arxiv_2303_13771.pmfShannonEntropyReal_tableBuilder_max_entropy`,
  `Papers.arxiv_2303_13771.existsUnique_max_entropy_pmf_of_var`: variance ratio formula and PMF
  maximum-entropy characterization.
- `Papers.arxiv_2303_13771.mem_privacyLossSet_iff_ennreal_div`,
  `Papers.arxiv_2303_13771.tableBuilderDelta_anti`,
  `Papers.arxiv_2303_13771.nonnegCountingMechanism_map_natCast`,
  `Papers.arxiv_2303_13771.proposition_2_nonneg_delta_tight`,
  `Papers.arxiv_2303_13771.proposition_3_nonneg_dp`,
  `Papers.arxiv_2303_13771.proposition_3_nonneg_delta_tight`: extended-real privacy-loss
  characterization, leakage antitonicity, and non-negative mechanism tightness.
- `Papers.arxiv_2303_13771.tendsto_optVar_zero_left_nhdsWithin`,
  `Papers.arxiv_2303_13771.tendsto_optDelta_zero_left_nhdsWithin`,
  `Papers.arxiv_2303_13771.example1_min_support_eq_25`,
  `Papers.arxiv_2303_13771.tableBuilder_standing_hypotheses_witness`: directional asymptotic
  limits, Example 1 minimal support verification, and unconditional joint-hypothesis witness.

## Source correspondence

In `ARXIV.tex` (`arXiv:2303.13771v1`):
- Section 2, Definition 1:
  `isCountingQuery_iff_hasSensitivity`, `isNatCountingQuery_countPred`.
- Section 3.1, Eqs. `\eqref{ABS:optD}`, `\eqref{eq:V1}`, and Proposition 1:
  `tableBuilderVar_eq_div`, `tableBuilderPMF_max_entropy`,
  `pmfShannonEntropyReal_tableBuilder_max_entropy`, `existsUnique_max_entropy_pmf_of_var`.
- Section 3.2, Eq. `\eqref{eq:deltazJ}` and Proposition 2: `mem_privacyLossSet_iff_ennreal_div`,
  `tableBuilderDelta_anti`,
  `nonnegCountingMechanism_map_natCast`, `proposition_2_nonneg_delta_tight`,
  `proposition_2_isDifferentiallyPrivate`.
- Section 3.3, Eqs. `\eqref{eq:Vsolution2222}`–`\eqref{eq:delatasymp}` and
  Proposition 3: `proposition_3_nonneg_dp`,
  `proposition_3_nonneg_delta_tight`, `proposition_3_isDifferentiallyPrivate`,
  `tendsto_optVar_zero_left_nhdsWithin`, `tendsto_optDelta_zero_left_nhdsWithin`.
- Section 3.4 and Example 1:
  `example1_min_support_eq_25`, `tableBuilder_standing_hypotheses_witness`.

## Formalization notes

None (uses the sign-repaired optimal decay parameter `optGamma` established in
`Papers.arxiv_2303_13771.DifferentialPrivacy`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Filter Topology MeasureTheory

namespace Papers.arxiv_2303_13771

section CountingQueryAndEntropyBridges

/-- Equivalence between `IsCountingQuery Adj q` and `InformationTheory.HasSensitivity` with
sensitivity `1` for the real-valued singleton-codomain query `fun x (_ : Unit) ↦ (q x : ℝ)`. -/
theorem isCountingQuery_iff_hasSensitivity {X : Type*} (Adj : X → X → Prop) (q : X → ℤ) :
    IsCountingQuery Adj q ↔
      InformationTheory.HasSensitivity Adj (fun x (_ : Unit) ↦ (q x : ℝ)) 1 := by
  rw [isCountingQuery_iff, InformationTheory.hasSensitivity_iff]
  constructor
  · intro hq x x' hadj _
    have hcast : |(q x : ℝ) - (q x' : ℝ)| = ((|q x - q x'| : ℤ) : ℝ) := by norm_cast
    rw [hcast]
    exact_mod_cast hq hadj
  · intro hs x x' hadj
    have h1 := hs hadj ()
    have hcast : |(q x : ℝ) - (q x' : ℝ)| = ((|q x - q x'| : ℤ) : ℝ) := by norm_cast
    rw [hcast] at h1
    exact_mod_cast h1

/-- Any predicate-counting query `S ↦ #{i | pred (S i) = true}` on `Fin n → Record` is a
natural-valued counting query under `InformationTheory.AdjacentDatasets`. -/
theorem isNatCountingQuery_countPred {Record : Type*} (n : ℕ) (pred : Record → Bool) :
    IsNatCountingQuery (InformationTheory.AdjacentDatasets (Z := Record) (n := n))
      (fun S ↦ (Finset.univ.filter (fun i ↦ pred (S i))).card) := by
  intro S S' hadj
  dsimp only
  rcases hadj.eq_or_hammingDistOne with rfl | hhd
  · simp
  · rw [InformationTheory.hammingDistOne_iff] at hhd
    obtain ⟨i₀, _, hEq⟩ := hhd
    have huniv : Finset.univ = insert i₀ (Finset.univ.erase i₀) :=
      (Finset.insert_erase (Finset.mem_univ i₀)).symm
    have hnot : i₀ ∉ Finset.univ.erase i₀ := Finset.notMem_erase i₀ Finset.univ
    have herase_eq :
        (Finset.univ.erase i₀).filter (fun i ↦ pred (S i)) =
          (Finset.univ.erase i₀).filter (fun i ↦ pred (S' i)) :=
      Finset.filter_congr fun i hi ↦ by rw [hEq i (Finset.ne_of_mem_erase hi)]
    have hcard_split : ∀ T : Fin n → Record,
        (Finset.univ.filter (fun i ↦ pred (T i))).card =
          (if pred (T i₀) then 1 else 0) +
            ((Finset.univ.erase i₀).filter (fun i ↦ pred (T i))).card := by
      intro T
      conv_lhs => rw [huniv, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_of_mem_filter i₀ hm))]
        omega
      · omega
    rw [hcard_split S, hcard_split S', herase_eq]
    push_cast
    cases h1 : pred (S i₀) <;> cases h2 : pred (S' i₀) <;> norm_num

/-- Closed-form ratio representation of `tableBuilderVar γ D`. -/
theorem tableBuilderVar_eq_div (γ : ℝ) (D : ℕ) :
    tableBuilderVar γ D =
      (∑ z ∈ Finset.Icc 1 D, 2 * (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) /
        (2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (-γ * (z : ℝ) ^ 2)) + 1) := by
  rw [tableBuilderVar_eq_two_mul, tableBuilderNormConst_def, tableBuilderZ_def]
  have hmul :
      2 * (∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) =
        ∑ z ∈ Finset.Icc 1 D, 2 * (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [← hmul]
  ring

/-- `PMF ℤ`-level global maximum-entropy optimality of the symmetric TableBuilder distribution
subject to support in `[-D, D]` and second-moment bound `≤ tableBuilderVar γ D`. -/
theorem tableBuilderPMF_max_entropy {γ : ℝ} {D : ℕ} (hγ : 0 ≤ γ) (P : PMF ℤ)
    (hP_supp : P.support ⊆ (supportInterval D : Set ℤ))
    (hP_var : ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * (P z).toReal ≤ tableBuilderVar γ D) :
    intervalShannonEntropy D (fun z ↦ (P z).toReal) ≤
      intervalShannonEntropy D (tableBuilderPmfReal γ D) := by
  refine tableBuilder_max_entropy hγ (fun z ↦ (P z).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) ?_ hP_var
  have htsum : ∑' z : ℤ, P z = ∑ z ∈ supportInterval D, P z :=
    tsum_eq_sum fun z hz ↦ (P.apply_eq_zero_iff z).2 fun hmem ↦ hz (hP_supp hmem)
  have hsum_one : ∑ z ∈ supportInterval D, P z = 1 := htsum.symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum fun z _ ↦ P.apply_ne_top z, hsum_one, ENNReal.toReal_one]

/-- `PMF ↥(supportInterval D)`-level global maximum-entropy optimality using
`InformationTheory.pmfShannonEntropyReal` directly on the subtype `↥(supportInterval D)` under a
second-moment bound. -/
theorem pmfShannonEntropyReal_tableBuilder_max_entropy {γ : ℝ} {D : ℕ} (hγ : 0 ≤ γ)
    (P : PMF ↥(supportInterval D))
    (hP_var :
      ∑ z : ↥(supportInterval D), (z.1 : ℝ) ^ 2 * (P z).toReal ≤ tableBuilderVar γ D) :
    InformationTheory.pmfShannonEntropyReal P ≤
      intervalShannonEntropy D (tableBuilderPmfReal γ D) := by
  classical
  let p : ℤ → ℝ := fun z ↦ if hz : z ∈ supportInterval D then (P ⟨z, hz⟩).toReal else 0
  have hp_eq : ∀ z : ↥(supportInterval D), p z.1 = (P z).toReal :=
    fun z ↦ dite_eq_left z.2
  have hp_nn : ∀ z ∈ supportInterval D, 0 ≤ p z := fun z hz ↦ by
    simp only [p, dite_eq_left hz]
    exact ENNReal.toReal_nonneg
  have hp_sum : ∑ z ∈ supportInterval D, p z = 1 := by
    have hcoe : ∑ z ∈ supportInterval D, p z = ∑ z : ↥(supportInterval D), (P z).toReal := by
      rw [← Finset.sum_coe_sort (supportInterval D)]
      exact Finset.sum_congr rfl fun z _ ↦ hp_eq z
    rw [hcoe, ← ENNReal.toReal_sum fun z _ ↦ P.apply_ne_top z]
    have htsum : ∑' z : ↥(supportInterval D), P z = ∑ z : ↥(supportInterval D), P z :=
      tsum_eq_sum fun z hz ↦ (hz (Finset.mem_univ z)).elim
    have hsum1 : ∑ z : ↥(supportInterval D), P z = 1 := htsum.symm.trans P.tsum_coe
    rw [hsum1, ENNReal.toReal_one]
  have hp_var : ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z ≤ tableBuilderVar γ D := by
    have hcoe :
        ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z =
          ∑ z : ↥(supportInterval D), (z.1 : ℝ) ^ 2 * (P z).toReal := by
      rw [← Finset.sum_coe_sort (supportInterval D) (fun z ↦ (z : ℝ) ^ 2 * p z)]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [hp_eq z]
    rw [hcoe]
    exact hP_var
  have hent :
      InformationTheory.pmfShannonEntropyReal P = intervalShannonEntropy D p := by
    rw [InformationTheory.pmfShannonEntropyReal_def, intervalShannonEntropy_def,
      ← Finset.sum_coe_sort (supportInterval D) (fun z ↦ Real.negMulLog (p z))]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hp_eq z]
  rw [hent]
  exact tableBuilder_max_entropy hγ p hp_nn hp_sum hp_var

/-- Existence and uniqueness of the maximum-entropy probability mass function on `[-D, D]`
subject to zero bias and second moment at most `V`, for `1 ≤ D` and `0 < V < D (D + 1) / 3`. -/
theorem existsUnique_max_entropy_pmf_of_var {D : ℕ} {V : ℝ} (hD : 1 ≤ D)
    (hV_pos : 0 < V) (hV_lt : V < (D : ℝ) * ((D : ℝ) + 1) / 3) :
    ∃! p : ℤ → ℝ,
      (∀ z : ℤ, 0 ≤ p z) ∧
      (∀ z : ℤ, z ∉ supportInterval D → p z = 0) ∧
      (∑ z ∈ supportInterval D, p z = 1) ∧
      (∑ z ∈ supportInterval D, (z : ℝ) * p z = 0) ∧
      (∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z ≤ V) ∧
      (∀ q : ℤ → ℝ,
        (∀ z ∈ supportInterval D, 0 ≤ q z) →
        ∑ z ∈ supportInterval D, q z = 1 →
        (∑ z ∈ supportInterval D, (z : ℝ) * q z = 0) →
        ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * q z ≤ V →
        intervalShannonEntropy D q ≤ intervalShannonEntropy D p) := by
  obtain ⟨γ, ⟨hγ_pos, hγ_var⟩, _⟩ := proposition_1_existsUnique_gamma hD hV_pos hV_lt
  refine ⟨tableBuilderPmfReal γ D,
    ⟨tableBuilderPmfReal_nonneg γ D,
     fun _ hz ↦ tableBuilderPmfReal_of_notMem hz,
     sum_tableBuilderPmfReal γ D,
     sum_mul_tableBuilderPmfReal_eq_zero γ D,
     (tableBuilderVar_def γ D).symm.trans_le hγ_var.le,
     fun q hq_nn hq_sum _ hq_var ↦
       tableBuilder_max_entropy hγ_pos.le q hq_nn hq_sum (hγ_var ▸ hq_var)⟩, ?_⟩
  rintro p' ⟨hp'_nn, hp'_zero, hp'_sum, _, hp'_var, hp'_max⟩
  have hle₁ : intervalShannonEntropy D p' ≤ intervalShannonEntropy D (tableBuilderPmfReal γ D) :=
    tableBuilder_max_entropy hγ_pos.le p' (fun z _ ↦ hp'_nn z) hp'_sum (hγ_var ▸ hp'_var)
  have hle₂ : intervalShannonEntropy D (tableBuilderPmfReal γ D) ≤ intervalShannonEntropy D p' :=
    hp'_max (tableBuilderPmfReal γ D)
      (fun z _ ↦ tableBuilderPmfReal_nonneg γ D z)
      (sum_tableBuilderPmfReal γ D)
      (sum_mul_tableBuilderPmfReal_eq_zero γ D)
      ((tableBuilderVar_def γ D).symm.trans_le hγ_var.le)
  have heq_on : ∀ z ∈ supportInterval D, p' z = tableBuilderPmfReal γ D z :=
    ((tableBuilder_max_entropy_eq_iff hγ_pos p' (fun z _ ↦ hp'_nn z) hp'_sum
      (hγ_var ▸ hp'_var)).mp (le_antisymm hle₁ hle₂)).1
  funext z
  by_cases hz : z ∈ supportInterval D
  · exact heq_on z hz
  · rw [hp'_zero z hz, tableBuilderPmfReal_of_notMem hz]

end CountingQueryAndEntropyBridges

section PrivacyLossTightnessAndLimits

/-- Extended-real likelihood-ratio characterization of `privacyLossSet γ D ε` matching
Eq. `\eqref{eq:deltazJ}` with the `ℝ≥0∞` convention `x / 0 = ⊤` for `x > 0` and `0 / 0 = 0`. -/
theorem mem_privacyLossSet_iff_ennreal_div (γ : ℝ) (D : ℕ) (ε : ℝ) (z : ℤ) :
    z ∈ privacyLossSet γ D ε ↔
      (-(D : ℤ) ≤ z ∧ z ≤ (D : ℤ) + 1) ∧
        ENNReal.ofReal (Real.exp ε) < tableBuilderPMF γ D z / tableBuilderPMF γ D (z - 1) := by
  rw [mem_privacyLossSet_iff, tableBuilderPMF_apply, tableBuilderPMF_apply]
  refine and_congr_right fun _ ↦ ?_
  have ha_nn : 0 ≤ tableBuilderPmfReal γ D z := tableBuilderPmfReal_nonneg γ D z
  have hb_nn : 0 ≤ tableBuilderPmfReal γ D (z - 1) := tableBuilderPmfReal_nonneg γ D (z - 1)
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · rw [← hb0, mul_zero, ENNReal.ofReal_zero]
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · rw [← ha0, ENNReal.ofReal_zero]
      simp
    · have ha_ne : ENNReal.ofReal (tableBuilderPmfReal γ D z) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr ha_pos).ne'
      rw [ENNReal.div_zero ha_ne]
      exact ⟨fun _ ↦ ENNReal.ofReal_lt_top, fun _ ↦ ha_pos⟩
  · have hb_ne0 : ENNReal.ofReal (tableBuilderPmfReal γ D (z - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hb_pos).ne'
    have hb_netop : ENNReal.ofReal (tableBuilderPmfReal γ D (z - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hb_ne0) (Or.inl hb_netop),
      ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (Real.exp_pos ε).le hb_nn)]

/-- Monotonicity (antitonicity) of `tableBuilderDelta γ D ε` in `ε > 0`. -/
theorem tableBuilderDelta_anti {γ : ℝ} (hγ : 0 < γ) (D : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hle : ε₁ ≤ ε₂) :
    tableBuilderDelta γ D ε₂ ≤ tableBuilderDelta γ D ε₁ := by
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
  rw [tableBuilderDelta_eq_sum_privacyLossSet hγ hε₂ D,
    tableBuilderDelta_eq_sum_privacyLossSet hγ hε₁ D]
  have hsub : privacyLossSet γ D ε₂ ⊆ privacyLossSet γ D ε₁ := by
    intro z hz
    rw [mem_privacyLossSet_iff] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have hexp : Real.exp ε₁ ≤ Real.exp ε₂ := Real.exp_le_exp.mpr hle
    have hp_nn : 0 ≤ tableBuilderPmfReal γ D (z - 1) := tableBuilderPmfReal_nonneg γ D (z - 1)
    nlinarith
  calc
    ∑ z ∈ privacyLossSet γ D ε₂,
        (tableBuilderPmfReal γ D z - Real.exp ε₂ * tableBuilderPmfReal γ D (z - 1))
      ≤ ∑ z ∈ privacyLossSet γ D ε₂,
          (tableBuilderPmfReal γ D z - Real.exp ε₁ * tableBuilderPmfReal γ D (z - 1)) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hexp : Real.exp ε₁ ≤ Real.exp ε₂ := Real.exp_le_exp.mpr hle
        have hp_nn : 0 ≤ tableBuilderPmfReal γ D (z - 1) := tableBuilderPmfReal_nonneg γ D (z - 1)
        nlinarith
    _ ≤ ∑ z ∈ privacyLossSet γ D ε₁,
          (tableBuilderPmfReal γ D z - Real.exp ε₁ * tableBuilderPmfReal γ D (z - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ ↦
          sub_nonneg.mpr (mem_privacyLossSet_iff.mp hz).2.le

/-- In the non-clipping regime `D ≤ q x` with `Z` supported on `[-D, D]`, pushing
`nonnegCountingMechanism q Z x` forward along `Nat.cast : ℕ → ℤ` recovers
`additiveNoiseMechanism (fun y ↦ (q y : ℤ)) Z x`. -/
theorem nonnegCountingMechanism_map_natCast {X : Type*} (q : X → ℕ) (Z : PMF ℤ) (D : ℕ) (x : X)
    (hZ : Z.support ⊆ (supportInterval D : Set ℤ)) (hq : D ≤ q x) :
    (nonnegCountingMechanism q Z x).map Nat.cast =
      additiveNoiseMechanism (fun y ↦ (q y : ℤ)) Z x := by
  ext y
  rw [PMF.map_apply]
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hne : ∀ a : ℕ, y ≠ (a : ℤ) := fun a ↦ by omega
    simp only [hne, ↓reduceIte, tsum_zero, additiveNoiseMechanism_apply]
    have hnot : y - (q x : ℤ) ∉ Z.support := by
      intro hmem
      have hIcc := (mem_supportInterval_iff D (y - (q x : ℤ))).mp (Finset.mem_coe.mp (hZ hmem))
      omega
    exact ((Z.apply_eq_zero_iff _).mpr hnot).symm
  · refine (tsum_eq_single 0 fun a ha ↦ ?_).trans ?_
    · split_ifs <;> [omega; rfl]
    · simp [nonnegCountingMechanism_apply_of_le hZ hq 0]
  · have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_pos.le
    refine (tsum_eq_single y.toNat fun a ha ↦ ?_).trans ?_
    · have hne : y ≠ (a : ℤ) := by omega
      simp [hne]
    · simp [hy_eq, nonnegCountingMechanism_apply_of_le hZ hq y.toNat]

/-- Exact tightness of `tableBuilderDelta γ D ε` for non-negative natural-valued counting
mechanisms when `D ≤ q x` everywhere and unit sensitivity is attained. -/
theorem proposition_2_nonneg_delta_tight {X : Type*} {Adj : X → X → Prop} {q : X → ℕ}
    {γ ε δ' : ℝ} {D : ℕ} (hq_ge : ∀ x : X, D ≤ q x)
    (hex : ∃ x x' : X, Adj x x' ∧ |(q x : ℤ) - (q x' : ℤ)| = 1)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hdp : ∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε δ'
        (nonnegCountingMechanism q (tableBuilderPMF γ D) x).toMeasure
        (nonnegCountingMechanism q (tableBuilderPMF γ D) x').toMeasure) :
    tableBuilderDelta γ D ε ≤ δ' := by
  refine proposition_2_tableBuilder_delta_tight hex hγ hε fun x x' hadj ↦ ?_
  have hsupp : (tableBuilderPMF γ D).support ⊆ (supportInterval D : Set ℤ) := by
    rw [support_tableBuilderPMF]
  have hx := nonnegCountingMechanism_map_natCast q (tableBuilderPMF γ D) D x hsupp (hq_ge x)
  have hx' := nonnegCountingMechanism_map_natCast q (tableBuilderPMF γ D) D x' hsupp (hq_ge x')
  rw [← hx, ← hx']
  simpa only [PMF.toMeasure_map (Nat.cast : ℕ → ℤ) _ (measurable_of_countable _)] using
    (hdp hadj).map (measurable_of_countable (Nat.cast : ℕ → ℤ))

/-- Optimal plateau-avoiding `(ε, optDelta ε D ι)`-DP guarantee for non-negative natural-valued
counting mechanisms `nonnegCountingMechanism q (tableBuilderPMF (optGamma ε D ι) D)`. -/
theorem proposition_3_nonneg_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℕ}
    {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) (hq : IsNatCountingQuery Adj q) :
    IsApproxDPMechanism Adj (nonnegCountingMechanism q (tableBuilderPMF (optGamma ε D ι) D))
      ε (optDelta ε D ι) :=
  (proposition_3_optimal_tableBuilder_dp hε hι_neg hι_le hq.isCountingQuery).map
    Int.toNat (measurable_of_countable _)

/-- Exact tightness of `optDelta ε D ι` for non-negative natural-valued counting mechanisms when
`D ≤ q x` everywhere and unit sensitivity is attained. -/
theorem proposition_3_nonneg_delta_tight {X : Type*} {Adj : X → X → Prop} {q : X → ℕ}
    {ε ι δ' : ℝ} {D : ℕ} (hq_ge : ∀ x : X, D ≤ q x)
    (hex : ∃ x x' : X, Adj x x' ∧ |(q x : ℤ) - (q x' : ℤ)| = 1)
    (hε : 0 < ε) (hι_neg : 0 < -ι) (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1))
    (hdp : ∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε δ'
        (nonnegCountingMechanism q (tableBuilderPMF (optGamma ε D ι) D) x).toMeasure
        (nonnegCountingMechanism q (tableBuilderPMF (optGamma ε D ι) D) x').toMeasure) :
    optDelta ε D ι ≤ δ' := by
  rw [← tableBuilderDelta_optGamma_eq hε hι_neg hι_le]
  exact proposition_2_nonneg_delta_tight hq_ge hex (optGamma_pos hε hι_neg hι_le) hε hdp

/-- Dataset-level `InformationTheory.IsDifferentiallyPrivate` specialization of Proposition 2 on
`Fin n → Record` under `InformationTheory.AdjacentDatasets`. -/
theorem proposition_2_isDifferentiallyPrivate {Record : Type*} {n : ℕ}
    {q : (Fin n → Record) → ℤ} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ)
    (hq : IsCountingQuery InformationTheory.AdjacentDatasets q) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S ↦ (additiveNoiseMechanism q (tableBuilderPMF γ D) S).toMeasure)
      ε (tableBuilderDelta γ D ε) :=
  isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism
    (proposition_2_tableBuilder_dp hγ hε D hq)

/-- Dataset-level `InformationTheory.IsDifferentiallyPrivate` specialization of Proposition 3 on
`Fin n → Record` under `InformationTheory.AdjacentDatasets`. -/
theorem proposition_3_isDifferentiallyPrivate {Record : Type*} {n : ℕ}
    {q : (Fin n → Record) → ℤ} {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1))
    (hq : IsCountingQuery InformationTheory.AdjacentDatasets q) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S ↦ (additiveNoiseMechanism q (tableBuilderPMF (optGamma ε D ι) D) S).toMeasure)
      ε (optDelta ε D ι) :=
  isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism
    (proposition_3_optimal_tableBuilder_dp hε hι_neg hι_le hq)

/-- One-sided directional limit `optVar ε D ι → L⁺` as `ι → 0⁻` for `1 ≤ D`, matching
Eq. `\eqref{eq:Vsolution2222}`. -/
theorem tendsto_optVar_zero_left_nhdsWithin (ε : ℝ) {D : ℕ} (hD : 1 ≤ D) :
    let L : ℝ :=
      (∑ z ∈ Finset.Icc 1 D,
        2 * (z : ℝ) ^ 2 * Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) + 1)
    Tendsto (fun ι ↦ optVar ε D ι) (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin L (Set.Ioi L)) := by
  intro L
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_optVar_zero_left ε D, eventually_nhdsWithin_of_forall fun ι hι ↦ ?_⟩
  have hL_eq : L = tableBuilderVar (ε / (2 * (D : ℝ) - 1)) D :=
    (tableBuilderVar_eq_div (ε / (2 * (D : ℝ) - 1)) D).symm
  have hγ_lt : optGamma ε D ι < ε / (2 * (D : ℝ) - 1) := by
    rw [optGamma_def]
    linarith [Set.mem_Iio.mp hι]
  rw [Set.mem_Ioi, hL_eq, optVar_def]
  exact tableBuilderVar_strictAnti hD hγ_lt

/-- One-sided directional limit `optDelta ε D ι → L⁺` as `ι → 0⁻` for `1 ≤ D`, matching
Eq. `\eqref{eq:delatasymp}`. -/
theorem tendsto_optDelta_zero_left_nhdsWithin (ε : ℝ) {D : ℕ} (hD : 1 ≤ D) :
    let L : ℝ :=
      Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (D : ℝ) ^ 2) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) + 1)
    Tendsto (fun ι ↦ optDelta ε D ι) (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin L (Set.Ioi L)) := by
  intro L
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_optDelta_zero_left ε D, eventually_nhdsWithin_of_forall fun ι hι ↦ ?_⟩
  have hL_eq :
      L = tableBuilderNormConst (ε / (2 * (D : ℝ) - 1)) D *
        Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (D : ℝ) ^ 2) := by
    dsimp only [L]
    rw [tableBuilderNormConst_def, tableBuilderZ_def, inv_mul_eq_div]
  have hγ_lt : optGamma ε D ι < ε / (2 * (D : ℝ) - 1) := by
    rw [optGamma_def]
    linarith [Set.mem_Iio.mp hι]
  rw [Set.mem_Ioi, hL_eq, optDelta_def]
  exact tableBuilderTailMass_strictAnti hD hγ_lt

end PrivacyLossTightnessAndLimits

section Example1MinimalSupport

private lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hdiff : ∀ x : ℝ, HasDerivAt g (Real.exp (-x) - (1 - x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + x) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 : ℕ) * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      convert hlin.add hp using 1
      push_cast
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdiff x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ ?_
    rw [(hdiff x).deriv]
    linarith [Real.add_one_le_exp (-x)]
  have hg0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [g] at hg0
  norm_num at hg0
  linarith

private lemma exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hdiff : ∀ x : ℝ, HasDerivAt f (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 : ℕ) * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) ((3 : ℕ) * x ^ 2 / 6) x :=
        (hasDerivAt_pow 3 x).div_const 6
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      convert (hlin.add hp2).sub hp3 using 1
      push_cast
      ring
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdiff x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [(hdiff x).deriv]
    exact sub_nonneg.mpr (exp_neg_le_quadratic (interior_subset hx))
  have hf0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at hf0
  norm_num at hf0
  linarith

private noncomputable def taylorExpPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)

private lemma taylorExpPoly_zero (x : ℝ) : taylorExpPoly 0 x = 0 := by
  simp [taylorExpPoly]

private lemma taylorExpPoly_succ (n : ℕ) (x : ℝ) :
    taylorExpPoly (n + 1) x = taylorExpPoly n x + x ^ n / (n.factorial : ℝ) := by
  simp [taylorExpPoly, Finset.sum_range_succ]

private lemma taylorExpPoly_pos {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    0 < taylorExpPoly n x := by
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h1 : (1 : ℝ) ≤ taylorExpPoly n x := by
    have hterm : x ^ 0 / ((0 : ℕ).factorial : ℝ) ≤ taylorExpPoly n x :=
      Finset.single_le_sum (f := fun k : ℕ ↦ x ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) h0
    simpa using hterm
  linarith

private lemma exp_neg_le_inv_taylorExpPoly {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-y) ≤ (taylorExpPoly n y)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (taylorExpPoly_pos hy hn) (Real.sum_le_exp_of_nonneg hy n)

private lemma exp_neg_ge_inv_taylorExpPoly_err {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (taylorExpPoly n y + y ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)))⁻¹ ≤
      Real.exp (-y) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos y) (Real.exp_bound' hy0 hy1 (by omega))

private lemma sum_Icc_one_zero (f : ℕ → ℝ) : ∑ z ∈ Finset.Icc 1 0, f z = 0 := by simp

private lemma sum_Icc_one_succ (N : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ Finset.Icc 1 (N + 1), f z = (∑ z ∈ Finset.Icc 1 N, f z) + f (N + 1) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1) f

private lemma example1_optDelta_25_le :
    optDelta (1 / 2) 25 (-(2 * (1 / 2 : ℝ) / (10 * (4 * (25 : ℝ) ^ 2 - 1)))) ≤ 1 / 10000 := by
  rw [optDelta_eq]
  have hg25 : (1 / 2 : ℝ) / (2 * ((25 : ℕ) : ℝ) - 1) +
      -(2 * (1 / 2 : ℝ) / (10 * (4 * (25 : ℝ) ^ 2 - 1))) = 127 / 12495 := by norm_num
  rw [hg25]
  have hnum_le : Real.exp (-(127 / 12495 : ℝ) * ((25 : ℕ) : ℝ) ^ 2) ≤
      (taylorExpPoly 10 (15875 / 19992))⁻¹ ^ 8 := by
    have hsplit : Real.exp (-(127 / 12495 : ℝ) * ((25 : ℕ) : ℝ) ^ 2) =
        (Real.exp (-(15875 / 19992 : ℝ))) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; norm_num
    rw [hsplit]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_neg_le_inv_taylorExpPoly (by norm_num) (by omega)) 8
  let p3 : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6
  have hp3_nonneg : ∀ z ∈ Finset.Icc (1 : ℕ) 25, 0 ≤ p3 (127 * (z : ℝ) ^ 2 / 99960) := by
    intro z hz
    obtain ⟨hz1, hz25⟩ := Finset.mem_Icc.mp hz
    have hz_r : (1 : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ 25 := ⟨by exact_mod_cast hz1, by exact_mod_cast hz25⟩
    have hu_nn : 0 ≤ 127 * (z : ℝ) ^ 2 / 99960 := by positivity
    have hu_le : 127 * (z : ℝ) ^ 2 / 99960 ≤ 1 := by nlinarith
    dsimp only [p3]
    nlinarith [sq_nonneg (127 * (z : ℝ) ^ 2 / 99960)]
  have hterm_ge : ∀ z ∈ Finset.Icc (1 : ℕ) 25,
      (p3 (127 * (z : ℝ) ^ 2 / 99960)) ^ 8 ≤ Real.exp (-(127 / 12495 : ℝ) * (z : ℝ) ^ 2) := by
    intro z hz
    have hsplit : Real.exp (-(127 / 12495 : ℝ) * (z : ℝ) ^ 2) =
        (Real.exp (-(127 * (z : ℝ) ^ 2 / 99960))) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsplit]
    exact pow_le_pow_left₀ (hp3_nonneg z hz) (exp_neg_ge_cubic (by positivity)) 8
  have hden_ge :
      2 * (∑ z ∈ Finset.Icc (1 : ℕ) 25, (p3 (127 * (z : ℝ) ^ 2 / 99960)) ^ 8) + 1 ≤
        2 * (∑ z ∈ Finset.Icc (1 : ℕ) 25, Real.exp (-(127 / 12495 : ℝ) * (z : ℝ) ^ 2)) + 1 := by
    linarith [Finset.sum_le_sum hterm_ge]
  have hden_pos :
      0 < 2 * (∑ z ∈ Finset.Icc (1 : ℕ) 25, (p3 (127 * (z : ℝ) ^ 2 / 99960)) ^ 8) + 1 := by
    have hnn : 0 ≤ ∑ z ∈ Finset.Icc (1 : ℕ) 25, (p3 (127 * (z : ℝ) ^ 2 / 99960)) ^ 8 :=
      Finset.sum_nonneg fun z hz ↦ pow_nonneg (hp3_nonneg z hz) 8
    linarith
  have hfrac_le :
      Real.exp (-(127 / 12495 : ℝ) * ((25 : ℕ) : ℝ) ^ 2) /
          (2 * (∑ z ∈ Finset.Icc (1 : ℕ) 25, Real.exp (-(127 / 12495 : ℝ) * (z : ℝ) ^ 2)) + 1) ≤
        (taylorExpPoly 10 (15875 / 19992))⁻¹ ^ 8 /
          (2 * (∑ z ∈ Finset.Icc (1 : ℕ) 25, (p3 (127 * (z : ℝ) ^ 2 / 99960)) ^ 8) + 1) :=
    div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  refine hfrac_le.trans ?_
  dsimp only [p3]
  simp only [sum_Icc_one_succ, sum_Icc_one_zero, taylorExpPoly_succ, taylorExpPoly_zero,
    Nat.factorial]
  norm_num

private lemma example1_optDelta_lt_25_gt {D : ℕ} (hD1 : 1 ≤ D) (hD25 : D < 25) :
    1 / 10000 < optDelta (1 / 2) D (-(2 * (1 / 2 : ℝ) / (10 * (4 * (D : ℝ) ^ 2 - 1)))) := by
  have hD_r : (1 : ℝ) ≤ (D : ℝ) ∧ (D : ℝ) ≤ 24 :=
    ⟨by exact_mod_cast hD1, by exact_mod_cast (show D ≤ 24 by omega)⟩
  have h2D_sub : 0 < 2 * (D : ℝ) - 1 := by linarith
  have h2D_add : 0 < 2 * (D : ℝ) + 1 := by linarith
  have h4D : 4 * (D : ℝ) ^ 2 - 1 = (2 * (D : ℝ) - 1) * (2 * (D : ℝ) + 1) := by ring
  have h4D_pos : 0 < 4 * (D : ℝ) ^ 2 - 1 := by nlinarith
  let gD : ℝ := (1 / 2 : ℝ) / (2 * (D : ℝ) - 1) +
    -(2 * (1 / 2 : ℝ) / (10 * (4 * (D : ℝ) ^ 2 - 1)))
  have hgD_eq : gD = (5 * (D : ℝ) + 2) / (5 * (4 * (D : ℝ) ^ 2 - 1)) := by
    dsimp only [gD]
    rw [h4D]
    field_simp
    ring
  have hgD_ge : (122 / 11515 : ℝ) ≤ gD := by
    rw [hgD_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hfac : 0 ≤ 5 * (24 - (D : ℝ)) * (488 * (D : ℝ) + 197) := by nlinarith
    linarith
  have hgD_sq_le : gD * (D : ℝ) ^ 2 ≤ 70272 / 11515 := by
    rw [hgD_eq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hfac : (5 * (D : ℝ) + 2) * (D : ℝ) ^ 2 * 11515 -
        70272 * (5 * (4 * (D : ℝ) ^ 2 - 1)) =
        5 * ((D : ℝ) - 24) * (11515 * (D : ℝ) ^ 2 - 122 * (D : ℝ) - 2928) := by ring
    have hquad : 0 ≤ 11515 * (D : ℝ) ^ 2 - 122 * (D : ℝ) - 2928 := by nlinarith
    have hnonpos : 5 * ((D : ℝ) - 24) * (11515 * (D : ℝ) ^ 2 - 122 * (D : ℝ) - 2928) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hquad
    linarith
  let numLB : ℝ :=
    (taylorExpPoly 10 (8784 / 11515) +
      (8784 / 11515 : ℝ) ^ 10 * 11 / (((10 : ℕ).factorial : ℝ) * 10))⁻¹ ^ 8
  have hbase_nn :
      0 ≤ (taylorExpPoly 10 (8784 / 11515) +
        (8784 / 11515 : ℝ) ^ 10 * 11 / (((10 : ℕ).factorial : ℝ) * 10))⁻¹ := by
    simp only [taylorExpPoly_succ, taylorExpPoly_zero, Nat.factorial]
    norm_num
  have hnum_ge : numLB ≤ Real.exp (-gD * (D : ℝ) ^ 2) := by
    have h1 : Real.exp (-(70272 / 11515 : ℝ)) ≤ Real.exp (-gD * (D : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsplit : Real.exp (-(70272 / 11515 : ℝ)) = (Real.exp (-(8784 / 11515 : ℝ))) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; norm_num
    have h2 : numLB ≤ (Real.exp (-(8784 / 11515 : ℝ))) ^ 8 := by
      dsimp only [numLB]
      refine pow_le_pow_left₀ hbase_nn ?_ 8
      have hb := exp_neg_ge_inv_taylorExpPoly_err (y := (8784 / 11515 : ℝ))
        (by norm_num) (by norm_num) (by omega : 1 ≤ 10)
      norm_num at hb ⊢
      exact hb
    linarith
  have hsum_le :
      ∑ z ∈ Finset.Icc 1 D, Real.exp (-gD * (z : ℝ) ^ 2) ≤
        ∑ z ∈ Finset.Icc (1 : ℕ) 24, (taylorExpPoly 6 (61 * (z : ℝ) ^ 2 / 46060))⁻¹ ^ 8 := by
    have hsub : Finset.Icc 1 D ⊆ Finset.Icc (1 : ℕ) 24 := Finset.Icc_subset_Icc_right (by omega)
    calc
      ∑ z ∈ Finset.Icc 1 D, Real.exp (-gD * (z : ℝ) ^ 2)
        ≤ ∑ z ∈ Finset.Icc (1 : ℕ) 24, Real.exp (-gD * (z : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
      _ ≤ ∑ z ∈ Finset.Icc (1 : ℕ) 24, (taylorExpPoly 6 (61 * (z : ℝ) ^ 2 / 46060))⁻¹ ^ 8 := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have h1 : Real.exp (-gD * (z : ℝ) ^ 2) ≤ Real.exp (-(122 / 11515 : ℝ) * (z : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (z : ℝ)])
          have hsplit : Real.exp (-(122 / 11515 : ℝ) * (z : ℝ) ^ 2) =
              (Real.exp (-(61 * (z : ℝ) ^ 2 / 46060))) ^ 8 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have h2 : (Real.exp (-(61 * (z : ℝ) ^ 2 / 46060))) ^ 8 ≤
              (taylorExpPoly 6 (61 * (z : ℝ) ^ 2 / 46060))⁻¹ ^ 8 :=
            pow_le_pow_left₀ (Real.exp_pos _).le
              (exp_neg_le_inv_taylorExpPoly (by positivity) (by omega)) 8
          linarith
  let denUB : ℝ :=
    2 * (∑ z ∈ Finset.Icc (1 : ℕ) 24, (taylorExpPoly 6 (61 * (z : ℝ) ^ 2 / 46060))⁻¹ ^ 8) + 1
  have hden_le : 2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (-gD * (z : ℝ) ^ 2)) + 1 ≤ denUB := by
    dsimp only [denUB]; linarith
  have hden_pos : 0 < 2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (-gD * (z : ℝ) ^ 2)) + 1 := by
    have hnn : 0 ≤ ∑ z ∈ Finset.Icc 1 D, Real.exp (-gD * (z : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    linarith
  rw [optDelta_eq]
  have hfrac_ge :
      numLB / denUB ≤
        Real.exp (-gD * (D : ℝ) ^ 2) /
          (2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (-gD * (z : ℝ) ^ 2)) + 1) :=
    div_le_div₀ (Real.exp_pos _).le hnum_ge hden_pos hden_le
  refine lt_of_lt_of_le ?_ hfrac_ge
  dsimp only [numLB, denUB]
  simp only [sum_Icc_one_succ, sum_Icc_one_zero, taylorExpPoly_succ, taylorExpPoly_zero,
    Nat.factorial]
  norm_num

/-- Example 1 minimal-support verification: for target privacy `ε = 1 / 2` and
`δTarget = 1 / 10000` under the benchmark schedule `ι(D) = -2ε / (10 (4 D² - 1))`, the smallest
support parameter `D ≥ 1` meeting `optDelta ε D (ι D) ≤ δTarget` is `D* = 25`. -/
theorem example1_min_support_eq_25 :
    let ε : ℝ := 1 / 2
    let δTarget : ℝ := 1 / 10000
    let ι : ℕ → ℝ := fun D : ℕ ↦ -(2 * ε / (10 * (4 * (D : ℝ) ^ 2 - 1)))
    optDelta ε 25 (ι 25) ≤ δTarget ∧ ∀ D : ℕ, 1 ≤ D → D < 25 → δTarget < optDelta ε D (ι D) :=
  ⟨example1_optDelta_25_le, fun _ hD1 hD25 ↦ example1_optDelta_lt_25_gt hD1 hD25⟩

end Example1MinimalSupport

section StandingHypothesesWitness

/-- Unconditional non-degenerate joint-hypothesis witness on `Fin 3 → Bool` (`D = 2`, `ε = 1`,
`ι = -(1 / 15)`), certifying that the standing hypotheses of Propositions 1, 2, 3 and the
non-clamping regime `D ≤ qNat S` for `nonnegCountingMechanism` are jointly inhabited. -/
theorem tableBuilder_standing_hypotheses_witness :
    let D : ℕ := 2
    let ε : ℝ := 1
    let ι : ℝ := -(1 / 15 : ℝ)
    let Adj := InformationTheory.AdjacentDatasets (Z := Bool) (n := 3)
    let q : (Fin 3 → Bool) → ℤ :=
      fun S ↦ ((Finset.univ.filter (fun i ↦ S i = true)).card : ℤ)
    let qNat : (Fin 3 → Bool) → ℕ :=
      fun S ↦ 2 + (Finset.univ.filter (fun i ↦ S i = true)).card
    1 ≤ D ∧ 0 < ε ∧ 0 < -ι ∧ -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1) ∧
      0 < optGamma ε D ι ∧
      (0 < optVar ε D ι ∧ optVar ε D ι < (D : ℝ) * ((D : ℝ) + 1) / 3) ∧
      (∀ S : Fin 3 → Bool, D ≤ qNat S) ∧
      IsCountingQuery Adj q ∧
      IsNatCountingQuery Adj qNat ∧
      (∃ S S' : Fin 3 → Bool, Adj S S' ∧ |q S - q S'| = 1 ∧
        |(qNat S : ℤ) - (qNat S' : ℤ)| = 1) ∧
      IsApproxDPMechanism Adj (additiveNoiseMechanism q (tableBuilderPMF (optGamma ε D ι) D))
        ε (optDelta ε D ι) ∧
      IsApproxDPMechanism Adj (nonnegCountingMechanism qNat (tableBuilderPMF (optGamma ε D ι) D))
        ε (optDelta ε D ι) := by
  intro D ε ι Adj q qNat
  have hD : 1 ≤ D := by norm_num [D]
  have hε : 0 < ε := by norm_num [ε]
  have hι_neg : 0 < -ι := by norm_num [ι]
  have hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1) := by norm_num [D, ε, ι]
  have hγ_pos : 0 < optGamma ε D ι := optGamma_pos hε hι_neg hι_le
  have hvar : 0 < optVar ε D ι ∧ optVar ε D ι < (D : ℝ) * ((D : ℝ) + 1) / 3 := by
    rw [optVar_def]
    exact proposition_1_variance_bounds hD hγ_pos
  have hqNat_ge : ∀ S : Fin 3 → Bool, D ≤ qNat S := fun S ↦ by dsimp only [D, qNat]; omega
  have hq : IsCountingQuery Adj q := (isNatCountingQuery_boolCount 3).isCountingQuery
  have hqNat : IsNatCountingQuery Adj qNat := by
    intro S S' hadj
    have hstep := isNatCountingQuery_boolCount 3 hadj
    have hdiff : (qNat S : ℤ) - (qNat S' : ℤ) = q S - q S' := by
      dsimp only [qNat, q]
      push_cast
      ring
    rw [hdiff]
    exact hstep
  have hex :
      ∃ S S' : Fin 3 → Bool, Adj S S' ∧ |q S - q S'| = 1 ∧
        |(qNat S : ℤ) - (qNat S' : ℤ)| = 1 := by
    let i₀ : Fin 3 := ⟨0, by decide⟩
    let S : Fin 3 → Bool := fun _ ↦ false
    let S' : Fin 3 → Bool := Function.update S i₀ true
    refine ⟨S, S', InformationTheory.adjacentDatasets_update S i₀ true, ?_⟩
    have hqS : q S = 0 := by dsimp only [q, S]; decide
    have hqS' : q S' = 1 := by dsimp only [q, S', S, i₀]; decide
    have hdiff : (qNat S : ℤ) - (qNat S' : ℤ) = q S - q S' := by
      dsimp only [qNat, q]
      push_cast
      ring
    rw [hdiff, hqS, hqS']
    norm_num
  exact ⟨hD, hε, hι_neg, hι_le, hγ_pos, hvar, hqNat_ge, hq, hqNat, hex,
    proposition_3_optimal_tableBuilder_dp hε hι_neg hι_le hq,
    proposition_3_nonneg_dp hε hι_neg hι_le hqNat⟩

end StandingHypothesesWitness

end Papers.arxiv_2303_13771
