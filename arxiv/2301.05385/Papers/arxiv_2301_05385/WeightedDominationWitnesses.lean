module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Weighted Domination
   and Colouring in Random Graphs", arXiv:2301.05385, https://arxiv.org/abs/2301.05385. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05385.WeightedDomination
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Concrete Witnesses and Counterexample for Weighted Domination

This module provides explicit, self-contained instantiations on canonical `Mathlib` probability
spaces (`Measure.pi` over the uniform law `unitIntervalLaw := volume.restrict (Set.Ioo 0 1)`) for
Section 2 (`\section{Weighted Domination}`, `\label{sec_misc}`) of Ghurumuruhan Ganesan,
*Weighted Domination and Colouring in Random Graphs* (`arXiv:2301.05385v1`), under standard Lean
axioms:

1. **Uniform weight law `unitIntervalLaw`**:
   - `unitIntervalLaw`: `volume.restrict (Set.Ioo (0 : ℝ) 1)`, with proved `IsProbabilityMeasure`,
     `NullSingletonClass`, `unitIntervalLaw (Set.Iic 0) = 0`, and `cdf unitIntervalLaw x = x` on
     `[0, 1]`.
2. **Joint non-vacuity witness for Theorem 1 (`\label{prop1}`)**:
   - `witnessDomNeighborhood`, `witnessDomSeq`, and `nonvacuity_weightedDomination`: constructs a
     4-vertex system (`Fin 4`, `k = 3`) with strictly nested domination neighborhoods `D 0 = {3}`,
     `D 1 = {0, 3}`, `D 2 = {0, 1, 3}`, `D 3 = ∅` and i.i.d. `unitIntervalLaw` weights, verifying
     all hypotheses of Theorem 1 jointly together with the exact domination probability `1 / 24`,
     mutual independence of `{A_{v_l}}`, expectation `13 / 12`, and variance bound
     `Var(R_tot) ≤ E[R_tot]`.
3. **Formal counterexample to the weak-nestedness variance claim
   (`exists_weaklyNestedDom_integral_lt_variance`)**:
   - In Theorem 1 (`\label{prop1}`, `\label{mut_ind}`), the paper asserts `Var(R_tot) ≤ E[R_tot]`
     under the weak nestedness condition (`\label{inclu_cond}`) alone, claiming that all
     off-diagonal covariances `Cov(1_{A_{v_{l₁}}}, 1_{A_{v_{l₂}}})` (`l₁ < l₂`) are non-positive.
     While weak nestedness guarantees `v_l ∈ D(v_{l+1}) \ C(v_l)` for consecutive indices, it does
     not require `v_{l₁} ∈ D(v_{l₂})` for `l₂ ≥ l₁ + 2`, allowing `D(v_{l₁})` and `D(v_{l₂})` to
     share many common neighbors without `v_{l₁} ∈ D(v_{l₂})` and creating positive pairwise
     covariance.
   - `exists_weaklyNestedDom_integral_lt_variance` exhibits a concrete 56-vertex (`Fin 56`, `k = 8`)
     weakly nested system with i.i.d. `unitIntervalLaw` weights where
     `E[R_tot] = 2108747 / 7125300 < 87107167811450057 / 294313110821730000 = Var(R_tot)`.

## Main declarations

- `unitIntervalLaw`
- `witnessDomNeighborhood`
- `witnessDomSeq`
- `nonvacuity_weightedDomination`
- `exists_weaklyNestedDom_integral_lt_variance`

## Source correspondence

Corresponds to Section 2 (`\label{sec_misc}`, `\label{prop1}`, `\label{inclu_cond}`,
`\label{mut_ind}`, lines 224–342) of `main.tex`.
-/

public section

namespace Papers.arxiv_2301_05385

open MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal Finset _root_.ProbabilityTheory

/-! ### 1. Canonical Uniform Law on `(0, 1)` -/

/-- Canonical uniform probability measure on `(0, 1)`. -/
noncomputable def unitIntervalLaw : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional expansion of `unitIntervalLaw`. -/
theorem unitIntervalLaw_def :
    unitIntervalLaw = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  unfold unitIntervalLaw; rfl

instance instIsProbabilityMeasureUnitIntervalLaw : IsProbabilityMeasure unitIntervalLaw where
  measure_univ := by
    rw [unitIntervalLaw_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num

instance instNullSingletonClassUnitIntervalLaw : NullSingletonClass unitIntervalLaw where
  measure_singleton x := by
    rw [unitIntervalLaw_def, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)

/-- `unitIntervalLaw` assigns zero mass to `(-∞, 0]`. -/
theorem unitIntervalLaw_Iic_zero : unitIntervalLaw (Set.Iic 0) = 0 := by
  rw [unitIntervalLaw_def, Measure.restrict_apply measurableSet_Iic]
  have hdisj : Set.Iic (0 : ℝ) ∩ Set.Ioo 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
      iff_false, not_and]; intro h1 h2; linarith
  rw [hdisj, measure_empty]

/-- For `x ∈ [0, 1]`, the cumulative distribution function of `unitIntervalLaw` is `x`. -/
theorem cdf_unitIntervalLaw_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ProbabilityTheory.cdf unitIntervalLaw x = x := by
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, unitIntervalLaw_def,
    Measure.restrict_apply measurableSet_Iic]
  have hvol : volume (Set.Iic x ∩ Set.Ioo (0 : ℝ) 1) = ENNReal.ofReal x := by
    refine le_antisymm ?_ ?_
    · calc volume (Set.Iic x ∩ Set.Ioo (0 : ℝ) 1)
        _ ≤ volume (Set.Ioc (0 : ℝ) x) :=
            measure_mono fun y ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩
        _ = ENNReal.ofReal x := by rw [Real.volume_Ioc, sub_zero]
    · calc ENNReal.ofReal x
        _ = volume (Set.Ioo (0 : ℝ) x) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ volume (Set.Iic x ∩ Set.Ioo (0 : ℝ) 1) :=
            measure_mono fun y ⟨hy0, hyx⟩ ↦ ⟨hyx.le, hy0, lt_of_lt_of_le hyx hx1⟩
  rw [hvol, ENNReal.toReal_ofReal hx0]

/-! ### 2. Joint Non-Vacuity Witness for Theorem 1 (`Fin 4`, `k = 3`) -/

/-- Strictly nested domination neighborhoods on `Fin 4` used in `nonvacuity_weightedDomination`. -/
def witnessDomNeighborhood : Fin 4 → Finset (Fin 4)
  | 0 => {3}
  | 1 => {0, 3}
  | 2 => {0, 1, 3}
  | 3 => ∅

/-- Definitional expansion of `witnessDomNeighborhood`. -/
theorem witnessDomNeighborhood_def :
    witnessDomNeighborhood = fun x : Fin 4 ↦
      match x with
      | 0 => {3}
      | 1 => {0, 3}
      | 2 => {0, 1, 3}
      | 3 => ∅ := by
  unfold witnessDomNeighborhood; rfl

/-- Vertex sequence `![0, 1, 2]` in `Fin 4` used in `nonvacuity_weightedDomination`. -/
def witnessDomSeq : Fin 3 → Fin 4 := ![0, 1, 2]

/-- Definitional expansion of `witnessDomSeq`. -/
theorem witnessDomSeq_def : witnessDomSeq = ![0, 1, 2] := by
  unfold witnessDomSeq; rfl

section NonVacuity

private lemma witnessDomSeq_isWeaklyNested :
    IsWeaklyNestedDom witnessDomNeighborhood witnessDomSeq := by
  refine ⟨fun _ ↦ by decide +revert, fun l hl ↦ ?_⟩
  match l, hl with
  | 0, _ => decide +revert
  | 1, _ => decide +revert

private lemma witnessDomSeq_isStronglyNested :
    IsStronglyNestedDom witnessDomNeighborhood witnessDomSeq := by
  intro l hl
  match l, hl with
  | 0, _ => decide +revert
  | 1, _ => decide +revert

/-- Joint non-vacuity witness for Theorem 1 (`\label{prop1}`): on `Fin 4` with i.i.d.
`unitIntervalLaw` weights and `v = ![0, 1, 2]`, weak and strong nestedness hold jointly,
`P(E_dom) = 1 / 24 = p_dom`, the domination events `{A_{v_l}}` are mutually independent,
`E[R_tot] = 13 / 12`, and `Var(R_tot) ≤ E[R_tot]`. -/
theorem nonvacuity_weightedDomination :
    let P : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 ↦ unitIntervalLaw)
    let S : Fin 4 → (Fin 4 → ℝ) → ℝ := fun u ω ↦ ω u
    IsWeaklyNestedDom witnessDomNeighborhood witnessDomSeq ∧
    IsStronglyNestedDom witnessDomNeighborhood witnessDomSeq ∧
    IsPairwiseWeaklyNestedDom witnessDomNeighborhood witnessDomSeq ∧
    P.real (weightedDomSetEvent S witnessDomNeighborhood witnessDomSeq) = 1 / 24 ∧
    ProbabilityTheory.iIndepSet
      (fun l : Fin 3 ↦ weightedDomVertexEvent S witnessDomNeighborhood (witnessDomSeq l)) P ∧
    ∫ ω, weightedDomCount S witnessDomNeighborhood witnessDomSeq ω ∂P = 13 / 12 ∧
    ProbabilityTheory.variance (weightedDomCount S witnessDomNeighborhood witnessDomSeq) P ≤
      ∫ ω, weightedDomCount S witnessDomNeighborhood witnessDomSeq ω ∂P := by
  intro P S
  have hS_indep : iIndepFun S P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 4 ↦ unitIntervalLaw)
      fun _ ↦ aemeasurable_id
  have hS_meas : ∀ u : Fin 4, AEMeasurable (S u) P :=
    fun u ↦ (measurable_pi_apply u).aemeasurable
  have hS_dist : ∀ u : Fin 4, Measure.map (S u) P = unitIntervalLaw :=
    fun u ↦ (measurePreserving_eval (fun _ : Fin 4 ↦ unitIntervalLaw) u).map_eq
  have hw := witnessDomSeq_isWeaklyNested
  have hs := witnessDomSeq_isStronglyNested
  have hpw := hs.isPairwiseWeaklyNestedDom hw
  have hprob : P.real (weightedDomSetEvent S witnessDomNeighborhood witnessDomSeq) = 1 / 24 := by
    rw [(weightedDomSetEvent_measureReal_eq_and_le unitIntervalLaw_Iic_zero
      hS_indep hS_meas hS_dist hw).1, Fin.prod_univ_three]
    have hc0 : cumulDomDegree witnessDomNeighborhood witnessDomSeq 0 = 2 := by decide
    have hc1 : cumulDomDegree witnessDomNeighborhood witnessDomSeq 1 = 3 := by decide
    have hc2 : cumulDomDegree witnessDomNeighborhood witnessDomSeq 2 = 4 := by decide
    rw [hc0, hc1, hc2]
    norm_num [Nat.cast_ofNat]
  have hind := (iIndepSet_weightedDomVertexEvent_iff unitIntervalLaw_Iic_zero
    hS_indep hS_meas hS_dist hw).mpr hs
  have hint : ∫ ω, weightedDomCount S witnessDomNeighborhood witnessDomSeq ω ∂P = 13 / 12 := by
    rw [integral_weightedDomCount_eq unitIntervalLaw_Iic_zero
      hS_indep hS_meas hS_dist hw.notMem_domNeighborhood, Fin.sum_univ_three]
    have hd0 : weightedDomDegree witnessDomNeighborhood (witnessDomSeq 0) = 2 := by decide
    have hd1 : weightedDomDegree witnessDomNeighborhood (witnessDomSeq 1) = 3 := by decide
    have hd2 : weightedDomDegree witnessDomNeighborhood (witnessDomSeq 2) = 4 := by decide
    rw [hd0, hd1, hd2]
    norm_num [Nat.cast_ofNat]
  have hvar := variance_weightedDomCount_le_of_stronglyNested unitIntervalLaw_Iic_zero
    hS_indep hS_meas hS_dist hw hs
  exact ⟨hw, hs, hpw, hprob, hind, hint, hvar⟩

end NonVacuity

/-! ### 3. Counterexample to Weak-Nestedness Variance Inequality (`Fin 56`, `k = 8`) -/

section Counterexample

private def ceCommonSet : Finset (Fin 56) :=
  (Finset.Ico 8 32).attach.image fun x ↦ ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩

private def cePrivateSet : Finset (Fin 56) :=
  (Finset.Ico 32 56).attach.image fun x ↦ ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩

private def cePrefixSet (i : ℕ) : Finset (Fin 56) :=
  (Finset.range (min i 56)).attach.image fun x ↦
    ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩

private lemma mem_ceCommonSet {u : Fin 56} : u ∈ ceCommonSet ↔ 8 ≤ u.val ∧ u.val < 32 := by
  simp only [ceCommonSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Ico, Fin.ext_iff]
  exact ⟨fun ⟨a, ⟨h1, h2⟩, ha⟩ ↦ ⟨ha ▸ h1, ha ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨u.val, ⟨h1, h2⟩, rfl⟩⟩

private lemma mem_cePrivateSet {u : Fin 56} : u ∈ cePrivateSet ↔ 32 ≤ u.val ∧ u.val < 56 := by
  simp only [cePrivateSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Ico, Fin.ext_iff]
  exact ⟨fun ⟨a, ⟨h1, h2⟩, ha⟩ ↦ ⟨ha ▸ h1, ha ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨u.val, ⟨h1, h2⟩, rfl⟩⟩

private lemma mem_cePrefixSet {i : ℕ} (hi : i ≤ 56) {u : Fin 56} :
    u ∈ cePrefixSet i ↔ u.val < i := by
  simp only [cePrefixSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Fin.ext_iff]
  exact ⟨fun ⟨a, ha, hau⟩ ↦ by omega, fun hu ↦ ⟨u.val, by omega, rfl⟩⟩

private lemma ceCommonSet_card : ceCommonSet.card = 24 := by
  rw [ceCommonSet, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Nat.card_Ico]

private lemma cePrefixSet_card {i : ℕ} (hi : i ≤ 56) : (cePrefixSet i).card = i := by
  rw [cePrefixSet, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Finset.card_range, Nat.min_eq_left hi]

private def ceDomNeighborhood (u : Fin 56) : Finset (Fin 56) :=
  if u.val < 6 then cePrefixSet u.val ∪ ceCommonSet
  else if u.val = 6 then {⟨5, by decide⟩} ∪ cePrivateSet
  else if u.val = 7 then {⟨6, by decide⟩} ∪ ceCommonSet
  else ∅

private def ceSeq : Fin 8 → Fin 56 := fun l ↦ ⟨l.val, by omega⟩

private lemma ceSeq_isWeaklyNested : IsWeaklyNestedDom ceDomNeighborhood ceSeq := by
  refine ⟨fun _ ↦ ?_, fun l hl ↦ ?_⟩
  · simp only [mem_cumulDomNeighborhood_iff]
    rintro ⟨j, _, hj⟩
    have hjlt : j.val < 8 := j.isLt
    dsimp only [ceDomNeighborhood, ceSeq] at hj
    split_ifs at hj with h1 h2 h3
    · rcases Finset.mem_union.mp hj with hp | hc
      · rw [mem_cePrefixSet (by omega)] at hp; dsimp at hp; omega
      · rw [mem_ceCommonSet] at hc; dsimp at hc; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff, mem_cePrivateSet] at hj
      omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff, mem_ceCommonSet] at hj
      omega
    · simp at hj
  · have hl7 : l < 7 := by omega
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · dsimp only [ceDomNeighborhood, ceSeq]
      split_ifs with h1 h2 h3
      · exact Finset.mem_union_left _ ((mem_cePrefixSet (by omega)).mpr (by dsimp; omega))
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
      · omega
    · simp only [mem_cumulDomNeighborhood_iff, Fin.le_iff_val_le_val]
      rintro ⟨j, hjl, hj⟩
      dsimp only [ceDomNeighborhood, ceSeq] at hj hjl
      split_ifs at hj with h1 h2 h3
      · rcases Finset.mem_union.mp hj with hp | hc
        · rw [mem_cePrefixSet (by omega)] at hp; dsimp at hp; omega
        · rw [mem_ceCommonSet] at hc; dsimp at hc; omega
      · simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff, mem_cePrivateSet] at hj
        omega
      · omega
      · simp at hj

private lemma ce_weightedDomDegree_of_lt_six {i : ℕ} (hi : i < 6) :
    weightedDomDegree ceDomNeighborhood ⟨i, by omega⟩ = i + 25 := by
  rw [weightedDomDegree_def]
  have hD : ceDomNeighborhood ⟨i, by omega⟩ = cePrefixSet i ∪ ceCommonSet := by
    simp [ceDomNeighborhood, hi]
  have hdisj : Disjoint (cePrefixSet i) ceCommonSet := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_cePrefixSet (by omega)] at h1
    rw [mem_ceCommonSet] at h2
    omega
  rw [hD, Finset.card_union_of_disjoint hdisj, cePrefixSet_card (by omega), ceCommonSet_card]
  omega

private lemma ce_weightedDomDegree_six :
    weightedDomDegree ceDomNeighborhood ⟨6, by decide⟩ = 26 := by
  rw [weightedDomDegree_def]
  have hD : ceDomNeighborhood ⟨6, by decide⟩ = insert ⟨5, by decide⟩ cePrivateSet := by
    ext u; simp [ceDomNeighborhood]
  have hnot : (⟨5, by decide⟩ : Fin 56) ∉ cePrivateSet := by
    rw [mem_cePrivateSet]; dsimp; omega
  have hPcard : cePrivateSet.card = 24 := by
    rw [cePrivateSet, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Nat.card_Ico]
  rw [hD, Finset.card_insert_of_notMem hnot, hPcard]

private lemma ce_weightedDomDegree_seven :
    weightedDomDegree ceDomNeighborhood ⟨7, by decide⟩ = 26 := by
  rw [weightedDomDegree_def]
  have hD : ceDomNeighborhood ⟨7, by decide⟩ = insert ⟨6, by decide⟩ ceCommonSet := by
    ext u; simp [ceDomNeighborhood]
  have hnot : (⟨6, by decide⟩ : Fin 56) ∉ ceCommonSet := by
    rw [mem_ceCommonSet]; dsimp; omega
  rw [hD, Finset.card_insert_of_notMem hnot, ceCommonSet_card]

private lemma integral_Ioo_zero_one_pow (m : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  simp [Nat.cast_add_one]

private lemma integral_Ioo_zero_y_pow (m : ℕ) {y : ℝ} (hy0 : 0 ≤ y) :
    ∫ x in Set.Ioo (0 : ℝ) y, x ^ m = y ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy0, integral_pow]
  simp [Nat.cast_add_one]

private lemma integral_Ioo_y_one_pow (m : ℕ) {y : ℝ} (hy1 : y ≤ 1) :
    ∫ x in Set.Ioo y (1 : ℝ), x ^ m = (1 - y ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy1, integral_pow]
  simp [Nat.cast_add_one]

private lemma ce_shared_neighborhood_pair_prob {i : ℕ} (hi : i < 6) :
    let P : Measure (Fin 56 → ℝ) := Measure.pi (fun _ : Fin 56 ↦ unitIntervalLaw)
    let S : Fin 56 → (Fin 56 → ℝ) → ℝ := fun u ω ↦ ω u
    P.real (weightedDomVertexEvent S ceDomNeighborhood ⟨i, by omega⟩ ∩
      weightedDomVertexEvent S ceDomNeighborhood ⟨7, by decide⟩) =
      (1 / ((i + 25 : ℕ) : ℝ) + 1 / (26 : ℝ)) / ((i + 27 : ℕ) : ℝ) := by
  intro P S
  have hS_indep : iIndepFun S P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 56 ↦ unitIntervalLaw)
      fun _ ↦ aemeasurable_id
  have hS_meas : ∀ u : Fin 56, Measurable (S u) := fun u ↦ measurable_pi_apply u
  have hS_dist : ∀ u : Fin 56, Measure.map (S u) P = unitIntervalLaw :=
    fun u ↦ (measurePreserving_eval (fun _ : Fin 56 ↦ unitIntervalLaw) u).map_eq
  let vi : Fin 56 := ⟨i, by omega⟩
  let v6 : Fin 56 := ⟨6, by decide⟩
  let v7 : Fin 56 := ⟨7, by decide⟩
  let Pi_set : Finset (Fin 56) := cePrefixSet i
  have hPi_card : Pi_set.card = i := cePrefixSet_card (by omega)
  have hC_card : ceCommonSet.card = 24 := ceCommonSet_card
  have hDi_eq : ceDomNeighborhood vi = Pi_set ∪ ceCommonSet := by
    simp [ceDomNeighborhood, vi, hi, Pi_set]
  have hD7_eq : ceDomNeighborhood v7 = insert v6 ceCommonSet := by
    ext u; simp [ceDomNeighborhood, v7, v6]
  let I : Finset (Fin 56) := Finset.univ.erase v7
  have hv7I : v7 ∉ I := Finset.notMem_erase v7 Finset.univ
  have hv6I : v6 ∈ I := Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ v6⟩
  have hviI : vi ∈ I :=
    Finset.mem_erase.mpr ⟨by simp [vi, v7, Fin.ext_iff]; omega, Finset.mem_univ vi⟩
  have huI_of_mem : ∀ u ∈ Pi_set ∪ ceCommonSet, u ∈ I := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    rcases Finset.mem_union.mp hu with hp | hc
    · rw [mem_cePrefixSet (by omega)] at hp; simp [v7, Fin.ext_iff]; omega
    · rw [mem_ceCommonSet] at hc; simp [v7, Fin.ext_iff]; omega
  let M₀ : Set ((I → ℝ) × ℝ) :=
    {p | (∀ u ∈ Pi_set ∪ ceCommonSet, ∀ hu : u ∈ I, p.1 ⟨u, hu⟩ < p.1 ⟨vi, hviI⟩) ∧
      (∀ hv6 : v6 ∈ I, p.1 ⟨v6, hv6⟩ < p.2) ∧
      (∀ u ∈ ceCommonSet, ∀ hu : u ∈ I, p.1 ⟨u, hu⟩ < p.2)}
  have hM₀_meas : MeasurableSet M₀ := by
    have h1 : MeasurableSet
        {p : (I → ℝ) × ℝ | ∀ u ∈ Pi_set ∪ ceCommonSet, ∀ hu : u ∈ I,
          p.1 ⟨u, hu⟩ < p.1 ⟨vi, hviI⟩} := by
      have heq :
          {p : (I → ℝ) × ℝ | ∀ u ∈ Pi_set ∪ ceCommonSet, ∀ hu : u ∈ I,
            p.1 ⟨u, hu⟩ < p.1 ⟨vi, hviI⟩} =
          ⋂ u ∈ Pi_set ∪ ceCommonSet, ⋂ hu : u ∈ I,
            {p : (I → ℝ) × ℝ | p.1 ⟨u, hu⟩ < p.1 ⟨vi, hviI⟩} := by ext p; simp
      rw [heq]
      refine Finset.measurableSet_biInter _ fun u _ ↦ MeasurableSet.iInter fun hu ↦ ?_
      exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_fst)
    have h2 : MeasurableSet {p : (I → ℝ) × ℝ | ∀ hv6 : v6 ∈ I, p.1 ⟨v6, hv6⟩ < p.2} := by
      have heq : {p : (I → ℝ) × ℝ | ∀ hv6 : v6 ∈ I, p.1 ⟨v6, hv6⟩ < p.2} =
          ⋂ hv6 : v6 ∈ I, {p : (I → ℝ) × ℝ | p.1 ⟨v6, hv6⟩ < p.2} := by ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun hv6 ↦
        measurableSet_lt ((measurable_pi_apply _).comp measurable_fst) measurable_snd
    have h3 : MeasurableSet
        {p : (I → ℝ) × ℝ | ∀ u ∈ ceCommonSet, ∀ hu : u ∈ I, p.1 ⟨u, hu⟩ < p.2} := by
      have heq :
          {p : (I → ℝ) × ℝ | ∀ u ∈ ceCommonSet, ∀ hu : u ∈ I, p.1 ⟨u, hu⟩ < p.2} =
          ⋂ u ∈ ceCommonSet, ⋂ hu : u ∈ I, {p : (I → ℝ) × ℝ | p.1 ⟨u, hu⟩ < p.2} := by
        ext p; simp
      rw [heq]
      refine Finset.measurableSet_biInter _ fun u _ ↦ MeasurableSet.iInter fun hu ↦ ?_
      exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst) measurable_snd
    exact h1.inter (h2.inter h3)
  have hevent_eq :
      weightedDomVertexEvent S ceDomNeighborhood vi ∩
        weightedDomVertexEvent S ceDomNeighborhood v7 =
      {ω | ((fun u : I ↦ S u ω), S v7 ω) ∈ M₀} := by
    ext ω
    simp only [Set.mem_inter_iff, mem_weightedDomVertexEvent_iff, hDi_eq, hD7_eq,
      Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, M₀]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun u hu _ ↦ h1 u hu, fun _ ↦ h2, fun u hu _ ↦ h3 u hu⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun u hu ↦ h1 u hu (huI_of_mem u hu), h2 hv6I,
        fun u hu ↦ h3 u hu (huI_of_mem u (Finset.mem_union_right _ hu))⟩⟩
  have hdis1 := measureReal_prod_mem_of_notMem hS_indep hS_meas hS_dist hv7I hM₀_meas
  rw [hevent_eq, hdis1, unitIntervalLaw_def]
  have hinner : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      P.real {ω | ((fun u : I ↦ S u ω), y) ∈ M₀} =
        y * (y ^ (i + 25) / ((i + 25 : ℕ) : ℝ) +
          y ^ 24 * (1 - y ^ (i + 1)) / ((i + 1 : ℕ) : ℝ)) := by
    intro y ⟨hy0, hy1⟩
    let J : Finset (Fin 56) := Finset.univ.erase vi
    have hviJ : vi ∉ J := Finset.notMem_erase vi Finset.univ
    have hv6J : v6 ∈ J :=
      Finset.mem_erase.mpr ⟨by simp [v6, vi, Fin.ext_iff]; omega, Finset.mem_univ v6⟩
    have huJ_of_mem : ∀ u ∈ Pi_set ∪ ceCommonSet, u ∈ J := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
      rcases Finset.mem_union.mp hu with hp | hc
      · rw [mem_cePrefixSet (by omega)] at hp; simp [vi, Fin.ext_iff]; omega
      · rw [mem_ceCommonSet] at hc; simp [vi, Fin.ext_iff]; omega
    let N₀ : Set ((J → ℝ) × ℝ) :=
      {q | (∀ u ∈ Pi_set, ∀ hu : u ∈ J, q.1 ⟨u, hu⟩ < q.2) ∧
        (∀ u ∈ ceCommonSet, ∀ hu : u ∈ J, q.1 ⟨u, hu⟩ < min q.2 y) ∧
        (∀ hv6 : v6 ∈ J, q.1 ⟨v6, hv6⟩ < y)}
    have hN₀_meas : MeasurableSet N₀ := by
      have h1 : MeasurableSet
          {q : (J → ℝ) × ℝ | ∀ u ∈ Pi_set, ∀ hu : u ∈ J, q.1 ⟨u, hu⟩ < q.2} := by
        have heq : {q : (J → ℝ) × ℝ | ∀ u ∈ Pi_set, ∀ hu : u ∈ J, q.1 ⟨u, hu⟩ < q.2} =
            ⋂ u ∈ Pi_set, ⋂ hu : u ∈ J, {q : (J → ℝ) × ℝ | q.1 ⟨u, hu⟩ < q.2} := by ext q; simp
        rw [heq]
        refine Finset.measurableSet_biInter _ fun u _ ↦ MeasurableSet.iInter fun hu ↦ ?_
        exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst) measurable_snd
      have h2 : MeasurableSet
          {q : (J → ℝ) × ℝ | ∀ u ∈ ceCommonSet, ∀ hu : u ∈ J, q.1 ⟨u, hu⟩ < min q.2 y} := by
        have heq :
            {q : (J → ℝ) × ℝ | ∀ u ∈ ceCommonSet, ∀ hu : u ∈ J, q.1 ⟨u, hu⟩ < min q.2 y} =
            ⋂ u ∈ ceCommonSet, ⋂ hu : u ∈ J, {q : (J → ℝ) × ℝ | q.1 ⟨u, hu⟩ < min q.2 y} := by
          ext q; simp
        rw [heq]
        refine Finset.measurableSet_biInter _ fun u _ ↦ MeasurableSet.iInter fun hu ↦ ?_
        exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
          (measurable_snd.min measurable_const)
      have h3 : MeasurableSet {q : (J → ℝ) × ℝ | ∀ hv6 : v6 ∈ J, q.1 ⟨v6, hv6⟩ < y} := by
        have heq : {q : (J → ℝ) × ℝ | ∀ hv6 : v6 ∈ J, q.1 ⟨v6, hv6⟩ < y} =
            ⋂ hv6 : v6 ∈ J, {q : (J → ℝ) × ℝ | q.1 ⟨v6, hv6⟩ < y} := by ext q; simp
        rw [heq]
        exact MeasurableSet.iInter fun hv6 ↦
          measurableSet_lt ((measurable_pi_apply _).comp measurable_fst) measurable_const
      exact h1.inter (h2.inter h3)
    have hset_y :
        {ω | ((fun u : I ↦ S u ω), y) ∈ M₀} =
        {ω | ((fun u : J ↦ S u ω), S vi ω) ∈ N₀} := by
      ext ω
      simp only [Set.mem_ofPred_eq, M₀, N₀, Finset.mem_union, lt_min_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun u hu _ ↦ h1 u (Or.inl hu) (huI_of_mem u (Finset.mem_union_left _ hu)),
          fun u hu _ ↦ ⟨h1 u (Or.inr hu) (huI_of_mem u (Finset.mem_union_right _ hu)),
            h3 u hu (huI_of_mem u (Finset.mem_union_right _ hu))⟩,
          fun _ ↦ h2 hv6I⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun u hu _ ↦ ?_, fun _ ↦ h3 hv6J,
          fun u hu _ ↦ (h2 u hu (huJ_of_mem u (Finset.mem_union_right _ hu))).2⟩
        rcases hu with hup | huc
        · exact h1 u hup (huJ_of_mem u (Finset.mem_union_left _ hup))
        · exact (h2 u huc (huJ_of_mem u (Finset.mem_union_right _ huc))).1
    rw [hset_y, measureReal_prod_mem_of_notMem hS_indep hS_meas hS_dist hviJ hN₀_meas,
      unitIntervalLaw_def]
    have hinner_x : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        P.real {ω | ((fun u : J ↦ S u ω), x) ∈ N₀} =
          x ^ i * (min x y) ^ 24 * y := by
      intro x ⟨hx0, hx1⟩
      let Uall : Finset (Fin 56) := insert v6 (Pi_set ∪ ceCommonSet)
      let thr : Fin 56 → ℝ :=
        fun u ↦ if u ∈ Pi_set then x else if u ∈ ceCommonSet then min x y else y
      have hv6_ne_Pi : v6 ∉ Pi_set := by rw [mem_cePrefixSet (by omega)]; dsimp [v6]; omega
      have hv6_ne_C : v6 ∉ ceCommonSet := by rw [mem_ceCommonSet]; dsimp [v6]; omega
      have hPi_C_disj : Disjoint Pi_set ceCommonSet := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [mem_cePrefixSet (by omega)] at h1
        rw [mem_ceCommonSet] at h2
        omega
      have hset_x : {ω | ((fun u : J ↦ S u ω), x) ∈ N₀} = ⋂ u ∈ Uall, {ω | S u ω < thr u} := by
        ext ω
        simp only [Set.mem_ofPred_eq, N₀, Set.mem_iInter, Uall, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩ u (rfl | hup | huc)
          · simp only [thr, hv6_ne_Pi, hv6_ne_C, ↓reduceIte]; exact h3 hv6J
          · simp only [thr, hup, ↓reduceIte]
            exact h1 u hup (huJ_of_mem u (Finset.mem_union_left _ hup))
          · have hu_ne_Pi : u ∉ Pi_set := Finset.disjoint_right.mp hPi_C_disj huc
            simp only [thr, hu_ne_Pi, huc, ↓reduceIte]
            exact h2 u huc (huJ_of_mem u (Finset.mem_union_right _ huc))
        · intro h
          refine ⟨fun u hup _ ↦ ?_, fun u huc _ ↦ ?_, fun _ ↦ ?_⟩
          · simpa [thr, hup] using h u (Or.inr (Or.inl hup))
          · have hu_ne_Pi : u ∉ Pi_set := Finset.disjoint_right.mp hPi_C_disj huc
            simpa [thr, hu_ne_Pi, huc] using h u (Or.inr (Or.inr huc))
          · simpa [thr, hv6_ne_Pi, hv6_ne_C] using h v6 (Or.inl rfl)
      rw [hset_x, measureReal_def, hS_indep.meas_biInter (S := Uall)
        (s := fun u ↦ {ω | S u ω < thr u})
        (fun u _ ↦ ⟨Set.Iio (thr u), measurableSet_Iio, rfl⟩), ENNReal.toReal_prod]
      have hterm : ∀ u ∈ Uall, (P {ω | S u ω < thr u}).toReal = thr u := by
        intro u _
        have hpre : {ω | S u ω < thr u} = S u ⁻¹' Set.Iio (thr u) := rfl
        have hIio : unitIntervalLaw (Set.Iio (thr u)) = unitIntervalLaw (Set.Iic (thr u)) := by
          rw [← Set.Iic_sdiff_right, measure_sdiff_null (measure_singleton (thr u))]
        rw [hpre, ← Measure.map_apply (hS_meas u) measurableSet_Iio, hS_dist u, hIio,
          ← measureReal_def, ← ProbabilityTheory.cdf_eq_real]
        refine cdf_unitIntervalLaw_of_mem_Icc ?_ ?_
        · dsimp [thr]; split_ifs <;> linarith [le_min hx0.le hy0.le]
        · dsimp [thr]; split_ifs <;> linarith [min_le_left x y]
      have hprod_split : (∏ u ∈ Uall, thr u) = x ^ i * (min x y) ^ 24 * y := by
        have hv6_not : v6 ∉ Pi_set ∪ ceCommonSet := by
          simp [hv6_ne_Pi, hv6_ne_C]
        dsimp [Uall]
        rw [Finset.prod_insert hv6_not, Finset.prod_union hPi_C_disj]
        have hv6_val : thr v6 = y := by simp [thr, hv6_ne_Pi, hv6_ne_C]
        have hPi_prod : (∏ u ∈ Pi_set, thr u) = x ^ i := by
          rw [Finset.prod_congr rfl (g := fun _ ↦ x) fun u hu ↦ by simp [thr, hu],
            Finset.prod_const, hPi_card]
        have hC_prod : (∏ u ∈ ceCommonSet, thr u) = (min x y) ^ 24 := by
          rw [Finset.prod_congr rfl (g := fun _ ↦ min x y) fun u hu ↦ ?_,
            Finset.prod_const, hC_card]
          have hu_ne_Pi : u ∉ Pi_set := Finset.disjoint_right.mp hPi_C_disj hu
          simp [thr, hu_ne_Pi, hu]
        rw [hv6_val, hPi_prod, hC_prod]
        ring
      calc (∏ u ∈ Uall, (P {ω | S u ω < thr u}).toReal)
          = ∏ u ∈ Uall, thr u := Finset.prod_congr rfl hterm
        _ = x ^ i * (min x y) ^ 24 * y := hprod_split
    rw [setIntegral_congr_fun measurableSet_Ioo hinner_x]
    have hsplit : (Set.Ioo (0 : ℝ) 1) =ᵐ[volume] Set.Ioo (0 : ℝ) y ∪ Set.Ioo y 1 := by
      refine ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton y),
        measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
      · rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
        simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and, not_lt] at hnot
        exact le_antisymm (le_of_not_gt fun hyx ↦ not_lt_of_ge (hnot.2 hyx) hx1) (hnot.1 hx0)
      · rcases hx with ⟨hx0y | hxy1, hnot⟩
        · exact absurd ⟨hx0y.1, lt_trans hx0y.2 hy1⟩ hnot
        · exact absurd ⟨lt_trans hy0 hxy1.1, hxy1.2⟩ hnot
    have hdisj_Ioo : Disjoint (Set.Ioo (0 : ℝ) y) (Set.Ioo y 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
    have hint_cont : Continuous fun x : ℝ ↦ x ^ i * (min x y) ^ 24 * y := by fun_prop
    rw [setIntegral_congr_set hsplit,
      setIntegral_union hdisj_Ioo measurableSet_Ioo
        (hint_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self)
        (hint_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self)]
    have hleft : ∫ x in Set.Ioo (0 : ℝ) y, x ^ i * (min x y) ^ 24 * y =
        y * (y ^ (i + 25) / ((i + 25 : ℕ) : ℝ)) := by
      have hfn : ∀ x ∈ Set.Ioo (0 : ℝ) y, x ^ i * (min x y) ^ 24 * y = y * x ^ (i + 24) := by
        intro x ⟨_, hxy⟩
        rw [min_eq_left hxy.le, pow_add]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hfn, integral_const_mul,
        integral_Ioo_zero_y_pow (i + 24) hy0.le]
    have hright : ∫ x in Set.Ioo y (1 : ℝ), x ^ i * (min x y) ^ 24 * y =
        y * (y ^ 24 * (1 - y ^ (i + 1)) / ((i + 1 : ℕ) : ℝ)) := by
      have hfn : ∀ x ∈ Set.Ioo y (1 : ℝ), x ^ i * (min x y) ^ 24 * y = y ^ 25 * x ^ i := by
        intro x ⟨hyx, _⟩
        rw [min_eq_right hyx.le]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hfn, integral_const_mul,
        integral_Ioo_y_one_pow i hy1.le]
      ring_nf
    rw [hleft, hright]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hrew : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      y * (y ^ (i + 25) / ((i + 25 : ℕ) : ℝ) +
        y ^ 24 * (1 - y ^ (i + 1)) / ((i + 1 : ℕ) : ℝ)) =
      (1 / ((i + 25 : ℕ) : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) * y ^ (i + 26) +
        (1 / ((i + 1 : ℕ) : ℝ)) * y ^ 25 := by
    intro y _
    ring
  have h1_cont : Continuous fun x : ℝ ↦
      (1 / ((i + 25 : ℕ) : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) * x ^ (i + 26) := by fun_prop
  have h2_cont : Continuous fun x : ℝ ↦ (1 / ((i + 1 : ℕ) : ℝ)) * x ^ 25 := by fun_prop
  rw [setIntegral_congr_fun measurableSet_Ioo hrew,
    integral_add
      (h1_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self)
      (h2_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self),
    integral_const_mul, integral_const_mul,
    integral_Ioo_zero_one_pow (i + 26), integral_Ioo_zero_one_pow 25]
  have hi25 : ((i + 25 : ℕ) : ℝ) ≠ 0 := by positivity
  have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hi27 : ((i + 27 : ℕ) : ℝ) ≠ 0 := by positivity
  have h26 : ((25 + 1 : ℕ) : ℝ) = 26 := by norm_num
  have hi26_1 : ((i + 26 + 1 : ℕ) : ℝ) = ((i + 27 : ℕ) : ℝ) := by push_cast; ring
  rw [h26, hi26_1]
  field_simp
  push_cast
  ring

private lemma ce_iid_uniform :
    let P : Measure (Fin 56 → ℝ) := Measure.pi (fun _ : Fin 56 ↦ unitIntervalLaw)
    let S : Fin 56 → (Fin 56 → ℝ) → ℝ := fun u ω ↦ ω u
    iIndepFun S P ∧
    (∀ u : Fin 56, AEMeasurable (S u) P) ∧
    (∀ u : Fin 56, Measure.map (S u) P = unitIntervalLaw) :=
  ⟨ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 56 ↦ unitIntervalLaw) fun _ ↦ aemeasurable_id,
    fun u ↦ (measurable_pi_apply u).aemeasurable,
    fun u ↦ (measurePreserving_eval (fun _ : Fin 56 ↦ unitIntervalLaw) u).map_eq⟩

private lemma ce_pair_prob_5_6 :
    let P : Measure (Fin 56 → ℝ) := Measure.pi (fun _ : Fin 56 ↦ unitIntervalLaw)
    let S : Fin 56 → (Fin 56 → ℝ) → ℝ := fun u ω ↦ ω u
    P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq 5) ∩
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq 6)) = 1 / 1650 := by
  intro P S
  rcases ce_iid_uniform with ⟨hS_indep, hS_meas, hS_dist⟩
  let w : Fin 2 → Fin 56 := ![ceSeq 5, ceSeq 6]
  have hD5 : ceDomNeighborhood (ceSeq 5) = cePrefixSet 5 ∪ ceCommonSet := by
    simp [ceDomNeighborhood, ceSeq]
  have hD6 : ceDomNeighborhood (ceSeq 6) = insert ⟨5, by decide⟩ cePrivateSet := by
    ext u; simp [ceDomNeighborhood, ceSeq]
  have hw0 : w ⟨0, by decide⟩ = ceSeq 5 := rfl
  have hw1 : w ⟨1, by decide⟩ = ceSeq 6 := rfl
  have hw_weak : IsWeaklyNestedDom ceDomNeighborhood w := by
    refine ⟨fun _ ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [mem_cumulDomNeighborhood_iff]
      rintro ⟨j, _, hj⟩
      fin_cases j
      · change w ⟨1, by decide⟩ ∈ ceDomNeighborhood (w ⟨0, by decide⟩) at hj
        rw [hw0, hw1, hD5, Finset.mem_union, mem_cePrefixSet (by omega), mem_ceCommonSet] at hj
        dsimp [ceSeq] at hj
        omega
      · change w ⟨1, by decide⟩ ∈ ceDomNeighborhood (w ⟨1, by decide⟩) at hj
        rw [hw1, hD6, Finset.mem_insert, mem_cePrivateSet] at hj
        simp only [ceSeq, Fin.ext_iff] at hj
        omega
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [cumulDomNeighborhood_zero ceDomNeighborhood w (by decide)]
      change w ⟨0, by decide⟩ ∈
        ceDomNeighborhood (w ⟨1, by decide⟩) \ ceDomNeighborhood (w ⟨0, by decide⟩)
      rw [hw0, hw1, hD5, hD6]
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_union, mem_cePrefixSet (by omega), mem_ceCommonSet]
        dsimp [ceSeq]
        omega
  have hset : weightedDomSetEvent S ceDomNeighborhood w =
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq 5) ∩
        weightedDomVertexEvent S ceDomNeighborhood (ceSeq 6) := by
    ext ω; simp [w, Fin.forall_fin_two]
  rw [← hset, (weightedDomSetEvent_measureReal_eq_and_le unitIntervalLaw_Iic_zero
    hS_indep hS_meas hS_dist hw_weak).1, Fin.prod_univ_two]
  have hc0 : cumulDomDegree ceDomNeighborhood w 0 = 30 := by
    change cumulDomDegree ceDomNeighborhood w ⟨0, by decide⟩ = 30
    rw [cumulDomDegree_zero ceDomNeighborhood w (by decide), hw0]
    exact ce_weightedDomDegree_of_lt_six (by decide)
  have hc1 : cumulDomDegree ceDomNeighborhood w 1 = 55 := by
    rw [cumulDomDegree_def]
    have hC1 : cumulDomNeighborhood ceDomNeighborhood w 1 =
        ceDomNeighborhood (ceSeq 5) ∪ ceDomNeighborhood (ceSeq 6) := by
      ext u
      simp only [w, mem_cumulDomNeighborhood_iff, Finset.mem_union]
      refine ⟨fun ⟨j, _, hu⟩ ↦ by fin_cases j <;> simp_all, ?_⟩
      rintro (hu | hu)
      · exact ⟨0, by decide, hu⟩
      · exact ⟨1, le_rfl, hu⟩
    have hdisj : Disjoint (ceDomNeighborhood (ceSeq 5)) (ceDomNeighborhood (ceSeq 6)) := by
      rw [Finset.disjoint_left, hD5, hD6]
      intro u h1 h2
      rw [Finset.mem_union, mem_cePrefixSet (by omega), mem_ceCommonSet] at h1
      rw [Finset.mem_insert, mem_cePrivateSet, Fin.ext_iff] at h2
      dsimp [ceSeq] at h1 h2
      omega
    rw [hC1, Finset.card_union_of_disjoint hdisj]
    have hd5 : 1 + (ceDomNeighborhood (ceSeq 5)).card = 30 :=
      ce_weightedDomDegree_of_lt_six (i := 5) (by decide)
    have hd6 : 1 + (ceDomNeighborhood (ceSeq 6)).card = 26 :=
      ce_weightedDomDegree_six
    change 1 + ((ceDomNeighborhood (ceSeq 5)).card + (ceDomNeighborhood (ceSeq 6)).card) = 55
    omega
  rw [hc0, hc1]; norm_num [Nat.cast_ofNat]

private lemma ce_pair_prob_6_7 :
    let P : Measure (Fin 56 → ℝ) := Measure.pi (fun _ : Fin 56 ↦ unitIntervalLaw)
    let S : Fin 56 → (Fin 56 → ℝ) → ℝ := fun u ω ↦ ω u
    P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq 6) ∩
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq 7)) = 1 / 1326 := by
  intro P S
  rcases ce_iid_uniform with ⟨hS_indep, hS_meas, hS_dist⟩
  let w : Fin 2 → Fin 56 := ![ceSeq 6, ceSeq 7]
  have hw0 : w ⟨0, by decide⟩ = ceSeq 6 := rfl
  have hw1 : w ⟨1, by decide⟩ = ceSeq 7 := rfl
  have hD6 : ceDomNeighborhood (ceSeq 6) = insert ⟨5, by decide⟩ cePrivateSet := by
    ext u; simp [ceDomNeighborhood, ceSeq]
  have hD7 : ceDomNeighborhood (ceSeq 7) = insert ⟨6, by decide⟩ ceCommonSet := by
    ext u; simp [ceDomNeighborhood, ceSeq]
  have hw_weak : IsWeaklyNestedDom ceDomNeighborhood w := by
    refine ⟨fun _ ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [mem_cumulDomNeighborhood_iff]
      rintro ⟨j, _, hj⟩
      fin_cases j
      · change w ⟨1, by decide⟩ ∈ ceDomNeighborhood (w ⟨0, by decide⟩) at hj
        rw [hw0, hw1, hD6, Finset.mem_insert, mem_cePrivateSet] at hj
        simp only [ceSeq, Fin.ext_iff] at hj
        omega
      · change w ⟨1, by decide⟩ ∈ ceDomNeighborhood (w ⟨1, by decide⟩) at hj
        rw [hw1, hD7, Finset.mem_insert, mem_ceCommonSet] at hj
        simp only [ceSeq, Fin.ext_iff] at hj
        omega
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [cumulDomNeighborhood_zero ceDomNeighborhood w (by decide)]
      change w ⟨0, by decide⟩ ∈
        ceDomNeighborhood (w ⟨1, by decide⟩) \ ceDomNeighborhood (w ⟨0, by decide⟩)
      rw [hw0, hw1, hD6, hD7]
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_insert, mem_cePrivateSet, Fin.ext_iff]
        dsimp [ceSeq]
        omega
  have hset : weightedDomSetEvent S ceDomNeighborhood w =
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq 6) ∩
        weightedDomVertexEvent S ceDomNeighborhood (ceSeq 7) := by
    ext ω; simp [w, Fin.forall_fin_two]
  rw [← hset, (weightedDomSetEvent_measureReal_eq_and_le unitIntervalLaw_Iic_zero
    hS_indep hS_meas hS_dist hw_weak).1, Fin.prod_univ_two]
  have hc0 : cumulDomDegree ceDomNeighborhood w 0 = 26 := by
    change cumulDomDegree ceDomNeighborhood w ⟨0, by decide⟩ = 26
    rw [cumulDomDegree_zero ceDomNeighborhood w (by decide), hw0]
    exact ce_weightedDomDegree_six
  have hc1 : cumulDomDegree ceDomNeighborhood w 1 = 51 := by
    rw [cumulDomDegree_def]
    have hC1 : cumulDomNeighborhood ceDomNeighborhood w 1 =
        ceDomNeighborhood (ceSeq 6) ∪ ceDomNeighborhood (ceSeq 7) := by
      ext u
      simp only [w, mem_cumulDomNeighborhood_iff, Finset.mem_union]
      refine ⟨fun ⟨j, _, hu⟩ ↦ by fin_cases j <;> simp_all, ?_⟩
      rintro (hu | hu)
      · exact ⟨0, by decide, hu⟩
      · exact ⟨1, le_rfl, hu⟩
    have hdisj : Disjoint (ceDomNeighborhood (ceSeq 6)) (ceDomNeighborhood (ceSeq 7)) := by
      rw [Finset.disjoint_left, hD6, hD7]
      intro u h1 h2
      rw [Finset.mem_insert, mem_cePrivateSet, Fin.ext_iff] at h1
      rw [Finset.mem_insert, mem_ceCommonSet, Fin.ext_iff] at h2
      dsimp [ceSeq] at h1 h2
      omega
    rw [hC1, Finset.card_union_of_disjoint hdisj]
    have hd6 : 1 + (ceDomNeighborhood (ceSeq 6)).card = 26 :=
      ce_weightedDomDegree_six
    have hd7 : 1 + (ceDomNeighborhood (ceSeq 7)).card = 26 :=
      ce_weightedDomDegree_seven
    change 1 + ((ceDomNeighborhood (ceSeq 6)).card + (ceDomNeighborhood (ceSeq 7)).card) = 51
    omega
  rw [hc0, hc1]; norm_num [Nat.cast_ofNat]

private lemma ce_pair_indep_of_strong {i j : Fin 8} (hij : i < j) (hj : j.val ≤ 5) :
    let P : Measure (Fin 56 → ℝ) := Measure.pi (fun _ : Fin 56 ↦ unitIntervalLaw)
    let S : Fin 56 → (Fin 56 → ℝ) → ℝ := fun u ω ↦ ω u
    P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq i) ∩
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq j)) =
      P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq i)) *
        P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq j)) := by
  intro P S
  rcases ce_iid_uniform with ⟨hS_indep, hS_meas, hS_dist⟩
  let w : Fin 2 → Fin 56 := ![ceSeq i, ceSeq j]
  have hw0 : w ⟨0, by decide⟩ = ceSeq i := rfl
  have hw1 : w ⟨1, by decide⟩ = ceSeq j := rfl
  have hi6 : i.val < 6 := by omega
  have hj6 : j.val < 6 := by omega
  have hDi : ceDomNeighborhood (ceSeq i) = cePrefixSet i.val ∪ ceCommonSet := by
    simp [ceDomNeighborhood, ceSeq, hi6]
  have hDj : ceDomNeighborhood (ceSeq j) = cePrefixSet j.val ∪ ceCommonSet := by
    simp [ceDomNeighborhood, ceSeq, hj6]
  have hw_weak : IsWeaklyNestedDom ceDomNeighborhood w := by
    refine ⟨fun _ ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [mem_cumulDomNeighborhood_iff]
      rintro ⟨a, _, ha⟩
      fin_cases a
      · change w ⟨1, by decide⟩ ∈ ceDomNeighborhood (w ⟨0, by decide⟩) at ha
        rw [hw0, hw1, hDi, Finset.mem_union, mem_cePrefixSet (by omega), mem_ceCommonSet] at ha
        dsimp [ceSeq] at ha
        omega
      · change w ⟨1, by decide⟩ ∈ ceDomNeighborhood (w ⟨1, by decide⟩) at ha
        rw [hw1, hDj, Finset.mem_union, mem_cePrefixSet (by omega), mem_ceCommonSet] at ha
        dsimp [ceSeq] at ha
        omega
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [cumulDomNeighborhood_zero ceDomNeighborhood w (by decide)]
      change w ⟨0, by decide⟩ ∈
        ceDomNeighborhood (w ⟨1, by decide⟩) \ ceDomNeighborhood (w ⟨0, by decide⟩)
      rw [hw0, hw1, hDi, hDj]
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_union, mem_cePrefixSet (by omega)]
        exact Or.inl hij
      · rw [Finset.mem_union, mem_cePrefixSet (by omega), mem_ceCommonSet]
        dsimp [ceSeq]
        omega
  have hw_strong : IsStronglyNestedDom ceDomNeighborhood w := by
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    change ceDomNeighborhood (w ⟨0, by decide⟩) ⊂ ceDomNeighborhood (w ⟨1, by decide⟩)
    rw [hw0, hw1, hDi, hDj]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finset.mem_union, mem_cePrefixSet (by omega)] at hu ⊢
      rcases hu with hp | hc
      · exact Or.inl (lt_trans hp hij)
      · exact Or.inr hc
    · have hmem : ceSeq i ∈ cePrefixSet j.val ∪ ceCommonSet := by
        rw [Finset.mem_union, mem_cePrefixSet (by omega)]
        exact Or.inl hij
      rw [← heq, Finset.mem_union, mem_cePrefixSet (by omega), mem_ceCommonSet] at hmem
      dsimp [ceSeq] at hmem
      omega
  have hind := (iIndepSet_weightedDomVertexEvent_iff unitIntervalLaw_Iic_zero
    hS_indep hS_meas hS_dist hw_weak).mpr hw_strong
  have hiset := (ProbabilityTheory.iIndepSet_iff _ P).mp hind Finset.univ
    (f := fun a ↦ weightedDomVertexEvent S ceDomNeighborhood (w a))
    (fun a _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  rw [Fin.prod_univ_two] at hiset
  have hbi : (⋂ a ∈ (Finset.univ : Finset (Fin 2)),
      weightedDomVertexEvent S ceDomNeighborhood (w a)) =
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq i) ∩
        weightedDomVertexEvent S ceDomNeighborhood (ceSeq j) := by
    ext ω; simp [w, Fin.forall_fin_two]
  rw [hbi] at hiset
  have hreal := congrArg ENNReal.toReal hiset
  rwa [ENNReal.toReal_mul] at hreal

private lemma ce_pair_indep_with_6 {i : Fin 8} (hi : i.val ≤ 4) :
    let P : Measure (Fin 56 → ℝ) := Measure.pi (fun _ : Fin 56 ↦ unitIntervalLaw)
    let S : Fin 56 → (Fin 56 → ℝ) → ℝ := fun u ω ↦ ω u
    P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq i) ∩
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq 6)) =
      P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq i)) *
        P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq 6)) := by
  intro P S
  have hS_indep : iIndepFun S P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 56 ↦ unitIntervalLaw)
      fun _ ↦ aemeasurable_id
  have hS_meas : ∀ u : Fin 56, Measurable (S u) := fun u ↦ measurable_pi_apply u
  let Bi : Finset (Fin 56) := insert (ceSeq i) (ceDomNeighborhood (ceSeq i))
  let B6 : Finset (Fin 56) := insert (ceSeq 6) (ceDomNeighborhood (ceSeq 6))
  have hi6 : i.val < 6 := by omega
  have hDi : ceDomNeighborhood (ceSeq i) = cePrefixSet i.val ∪ ceCommonSet := by
    simp [ceDomNeighborhood, ceSeq, hi6]
  have hD6 : ceDomNeighborhood (ceSeq 6) = insert ⟨5, by decide⟩ cePrivateSet := by
    ext u; simp [ceDomNeighborhood, ceSeq]
  have hdisj : Disjoint Bi B6 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    dsimp only [Bi, B6] at h1 h2
    rw [Finset.mem_insert, hDi, Finset.mem_union,
      mem_cePrefixSet (by omega), mem_ceCommonSet] at h1
    rw [Finset.mem_insert, hD6, Finset.mem_insert, mem_cePrivateSet] at h2
    simp only [ceSeq, Fin.ext_iff] at h1 h2
    omega
  have hind_fin := hS_indep.indepFun_finset Bi B6 hdisj hS_meas
  let Fi : Set (Bi → ℝ) := {ξ | ∀ u ∈ ceDomNeighborhood (ceSeq i), ∀ hu : u ∈ Bi,
    ξ ⟨u, hu⟩ < ξ ⟨ceSeq i, Finset.mem_insert_self _ _⟩}
  let F6 : Set (B6 → ℝ) := {ξ | ∀ u ∈ ceDomNeighborhood (ceSeq 6), ∀ hu : u ∈ B6,
    ξ ⟨u, hu⟩ < ξ ⟨ceSeq 6, Finset.mem_insert_self _ _⟩}
  have hFi_meas : MeasurableSet Fi := by
    have heq : Fi = ⋂ u ∈ ceDomNeighborhood (ceSeq i), ⋂ hu : u ∈ Bi,
        {ξ : Bi → ℝ | ξ ⟨u, hu⟩ < ξ ⟨ceSeq i, Finset.mem_insert_self _ _⟩} := by ext ξ; simp [Fi]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun u _ ↦ MeasurableSet.iInter fun hu ↦ ?_
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hF6_meas : MeasurableSet F6 := by
    have heq : F6 = ⋂ u ∈ ceDomNeighborhood (ceSeq 6), ⋂ hu : u ∈ B6,
        {ξ : B6 → ℝ | ξ ⟨u, hu⟩ < ξ ⟨ceSeq 6, Finset.mem_insert_self _ _⟩} := by ext ξ; simp [F6]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun u _ ↦ MeasurableSet.iInter fun hu ↦ ?_
    exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hpre_i : (fun ω (u : Bi) ↦ S u ω) ⁻¹' Fi =
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq i) := by
    ext ω
    simp only [Set.mem_preimage, Fi, Set.mem_ofPred_eq, mem_weightedDomVertexEvent_iff]
    exact ⟨fun h u hu ↦ h u hu (Finset.mem_insert_of_mem hu), fun h u hu _ ↦ h u hu⟩
  have hpre_6 : (fun ω (u : B6) ↦ S u ω) ⁻¹' F6 =
      weightedDomVertexEvent S ceDomNeighborhood (ceSeq 6) := by
    ext ω
    simp only [Set.mem_preimage, F6, Set.mem_ofPred_eq, mem_weightedDomVertexEvent_iff]
    exact ⟨fun h u hu ↦ h u hu (Finset.mem_insert_of_mem hu), fun h u hu _ ↦ h u hu⟩
  have hmeas_ind := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind_fin)
    Fi F6 hFi_meas hF6_meas
  rw [hpre_i, hpre_6] at hmeas_ind
  have hreal := congrArg ENNReal.toReal hmeas_ind
  rwa [ENNReal.toReal_mul] at hreal

/-- Formal counterexample to the variance inequality in Theorem 1
(`\label{prop1}`, `\label{mut_ind}`): under the weak nestedness condition (`\label{inclu_cond}`)
alone, `Var(R_tot) ≤ E[R_tot]` can fail. On `Fin 56` (`k = 8`) with i.i.d. `unitIntervalLaw`
weights and the weakly nested neighborhoods `ceDomNeighborhood`, we have
`IsWeaklyNestedDom ceDomNeighborhood ceSeq` yet `E[R_tot] < Var(R_tot)`. -/
theorem exists_weaklyNestedDom_integral_lt_variance :
    ∃ (k n : ℕ) (D : Fin n → Finset (Fin n)) (v : Fin k → Fin n),
      IsWeaklyNestedDom D v ∧
      let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ unitIntervalLaw)
      let S : Fin n → (Fin n → ℝ) → ℝ := fun u ω ↦ ω u
      ∫ ω, weightedDomCount S D v ω ∂P <
        ProbabilityTheory.variance (weightedDomCount S D v) P := by
  refine ⟨8, 56, ceDomNeighborhood, ceSeq, ceSeq_isWeaklyNested, ?_⟩
  dsimp only
  let P : Measure (Fin 56 → ℝ) := Measure.pi (fun _ : Fin 56 ↦ unitIntervalLaw)
  let S : Fin 56 → (Fin 56 → ℝ) → ℝ := fun u ω ↦ ω u
  have hS_indep : iIndepFun S P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 56 ↦ unitIntervalLaw)
      fun _ ↦ aemeasurable_id
  have hS_meas : ∀ u : Fin 56, Measurable (S u) := fun u ↦ measurable_pi_apply u
  have hS_dist : ∀ u : Fin 56, Measure.map (S u) P = unitIntervalLaw :=
    fun u ↦ (measurePreserving_eval (fun _ : Fin 56 ↦ unitIntervalLaw) u).map_eq
  have hw := ceSeq_isWeaklyNested
  let X : Fin 8 → (Fin 56 → ℝ) → ℝ :=
    fun l ↦ (weightedDomVertexEvent S ceDomNeighborhood (ceSeq l)).indicator 1
  have hX_meas : ∀ l : Fin 8,
      MeasurableSet (weightedDomVertexEvent S ceDomNeighborhood (ceSeq l)) :=
    fun l ↦ measurableSet_weightedDomVertexEvent hS_meas ceDomNeighborhood (ceSeq l)
  have hX_memLp : ∀ l : Fin 8, MemLp (X l) 2 P :=
    fun l ↦ MemLp.of_bound ((aestronglyMeasurable_const).indicator (hX_meas l)) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ weightedDomVertexEvent S ceDomNeighborhood (ceSeq l) <;> simp [X, hω])
  have hmarg : ∀ l : Fin 8,
      P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq l)) =
        ((weightedDomDegree ceDomNeighborhood (ceSeq l) : ℝ))⁻¹ :=
    fun l ↦ measureReal_weightedDomVertexEvent unitIntervalLaw_Iic_zero hS_indep
      (fun u ↦ (hS_meas u).aemeasurable) hS_dist (hw.notMem_domNeighborhood l)
  have hdeg0 : weightedDomDegree ceDomNeighborhood (ceSeq 0) = 25 :=
    ce_weightedDomDegree_of_lt_six (i := 0) (by decide)
  have hdeg1 : weightedDomDegree ceDomNeighborhood (ceSeq 1) = 26 :=
    ce_weightedDomDegree_of_lt_six (i := 1) (by decide)
  have hdeg2 : weightedDomDegree ceDomNeighborhood (ceSeq 2) = 27 :=
    ce_weightedDomDegree_of_lt_six (i := 2) (by decide)
  have hdeg3 : weightedDomDegree ceDomNeighborhood (ceSeq 3) = 28 :=
    ce_weightedDomDegree_of_lt_six (i := 3) (by decide)
  have hdeg4 : weightedDomDegree ceDomNeighborhood (ceSeq 4) = 29 :=
    ce_weightedDomDegree_of_lt_six (i := 4) (by decide)
  have hdeg5 : weightedDomDegree ceDomNeighborhood (ceSeq 5) = 30 :=
    ce_weightedDomDegree_of_lt_six (i := 5) (by decide)
  have hdeg6 : weightedDomDegree ceDomNeighborhood (ceSeq 6) = 26 :=
    ce_weightedDomDegree_six
  have hdeg7 : weightedDomDegree ceDomNeighborhood (ceSeq 7) = 26 :=
    ce_weightedDomDegree_seven
  have hE : ∫ ω, weightedDomCount S ceDomNeighborhood ceSeq ω ∂P = 2108747 / 7125300 := by
    rw [integral_weightedDomCount_eq unitIntervalLaw_Iic_zero hS_indep
      (fun u ↦ (hS_meas u).aemeasurable) hS_dist hw.notMem_domNeighborhood]
    simp only [Fin.sum_univ_eight, Fin.isValue, hdeg0, hdeg1, hdeg2, hdeg3, hdeg4, hdeg5,
      hdeg6, hdeg7]
    norm_num [Nat.cast_ofNat]
  have hcov_eq : ∀ a b : Fin 8, cov[X a, X b; P] =
      P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq a) ∩
        weightedDomVertexEvent S ceDomNeighborhood (ceSeq b)) -
      P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq a)) *
        P.real (weightedDomVertexEvent S ceDomNeighborhood (ceSeq b)) := by
    intro a b
    rw [ProbabilityTheory.covariance_eq_sub (hX_memLp a) (hX_memLp b)]
    have hmul : X a * X b =
        (weightedDomVertexEvent S ceDomNeighborhood (ceSeq a) ∩
          weightedDomVertexEvent S ceDomNeighborhood (ceSeq b)).indicator 1 := by
      ext ω
      by_cases ha : ω ∈ weightedDomVertexEvent S ceDomNeighborhood (ceSeq a) <;>
        by_cases hb : ω ∈ weightedDomVertexEvent S ceDomNeighborhood (ceSeq b) <;>
        simp [X, ha, hb]
    rw [hmul, integral_indicator_one ((hX_meas a).inter (hX_meas b)),
      integral_indicator_one (hX_meas a), integral_indicator_one (hX_meas b)]
  have hcov_symm : ∀ a b : Fin 8, cov[X a, X b; P] = cov[X b, X a; P] := by
    intro a b
    rw [hcov_eq, hcov_eq, Set.inter_comm, mul_comm]
  have hcov_zero_strong : ∀ a b : Fin 8, a < b → b.val ≤ 5 → cov[X a, X b; P] = 0 := by
    intro a b hab hb
    rw [hcov_eq, ce_pair_indep_of_strong hab hb, sub_self]
  have hcov_zero_6 : ∀ a : Fin 8, a.val ≤ 4 → cov[X a, X 6; P] = 0 := by
    intro a ha
    rw [hcov_eq, ce_pair_indep_with_6 ha, sub_self]
  have hcov_5_6 : cov[X 5, X 6; P] = 1 / 1650 - (1 / 30) * (1 / 26) := by
    rw [hcov_eq, ce_pair_prob_5_6, hmarg 5, hmarg 6, hdeg5, hdeg6]
    norm_num [Nat.cast_ofNat]
  have hcov_6_7 : cov[X 6, X 7; P] = 1 / 1326 - (1 / 26) * (1 / 26) := by
    rw [hcov_eq, ce_pair_prob_6_7, hmarg 6, hmarg 7, hdeg6, hdeg7]
    norm_num [Nat.cast_ofNat]
  have hcov_i_7 : ∀ (i : ℕ) (hi : i < 6),
      cov[X ⟨i, by omega⟩, X 7; P] =
        (1 / ((i + 25 : ℕ) : ℝ) + 1 / (26 : ℝ)) / ((i + 27 : ℕ) : ℝ) -
          (((i + 25 : ℕ) : ℝ))⁻¹ * (1 / 26) := by
    intro i hi
    rw [hcov_eq]
    have hp := ce_shared_neighborhood_pair_prob hi
    dsimp only at hp
    have h7eq : (⟨7, by decide⟩ : Fin 56) = ceSeq 7 := rfl
    have hieq : (⟨i, by omega⟩ : Fin 56) = ceSeq ⟨i, by omega⟩ := rfl
    have hdegi : weightedDomDegree ceDomNeighborhood (ceSeq ⟨i, by omega⟩) = i + 25 :=
      ce_weightedDomDegree_of_lt_six hi
    rw [h7eq, hieq] at hp
    rw [hp, hmarg ⟨i, by omega⟩, hmarg 7, hdeg7, hdegi]
    push_cast
    norm_num
  have hvar_eq : ProbabilityTheory.variance (weightedDomCount S ceDomNeighborhood ceSeq) P =
      ∑ a : Fin 8, ∑ b : Fin 8, cov[X a, X b; P] := by
    change ProbabilityTheory.variance (fun ω ↦ ∑ l : Fin 8, X l ω) P = _
    exact ProbabilityTheory.variance_fun_sum hX_memLp
  rw [hE, hvar_eq]
  simp only [Fin.sum_univ_eight, Fin.isValue]
  rw [hcov_symm 1 0, hcov_symm 2 0, hcov_symm 2 1, hcov_symm 3 0, hcov_symm 3 1, hcov_symm 3 2,
    hcov_symm 4 0, hcov_symm 4 1, hcov_symm 4 2, hcov_symm 4 3,
    hcov_symm 5 0, hcov_symm 5 1, hcov_symm 5 2, hcov_symm 5 3, hcov_symm 5 4,
    hcov_symm 6 0, hcov_symm 6 1, hcov_symm 6 2, hcov_symm 6 3, hcov_symm 6 4, hcov_symm 6 5,
    hcov_symm 7 0, hcov_symm 7 1, hcov_symm 7 2, hcov_symm 7 3, hcov_symm 7 4, hcov_symm 7 5,
    hcov_symm 7 6]
  rw [hcov_zero_strong 0 1 (by decide) (by decide),
    hcov_zero_strong 0 2 (by decide) (by decide),
    hcov_zero_strong 0 3 (by decide) (by decide),
    hcov_zero_strong 0 4 (by decide) (by decide),
    hcov_zero_strong 0 5 (by decide) (by decide),
    hcov_zero_strong 1 2 (by decide) (by decide),
    hcov_zero_strong 1 3 (by decide) (by decide),
    hcov_zero_strong 1 4 (by decide) (by decide),
    hcov_zero_strong 1 5 (by decide) (by decide),
    hcov_zero_strong 2 3 (by decide) (by decide),
    hcov_zero_strong 2 4 (by decide) (by decide),
    hcov_zero_strong 2 5 (by decide) (by decide),
    hcov_zero_strong 3 4 (by decide) (by decide),
    hcov_zero_strong 3 5 (by decide) (by decide),
    hcov_zero_strong 4 5 (by decide) (by decide),
    hcov_zero_6 0 (by decide), hcov_zero_6 1 (by decide),
    hcov_zero_6 2 (by decide), hcov_zero_6 3 (by decide), hcov_zero_6 4 (by decide),
    hcov_5_6, hcov_6_7]
  have hc07 := hcov_i_7 0 (by decide)
  have hc17 := hcov_i_7 1 (by decide)
  have hc27 := hcov_i_7 2 (by decide)
  have hc37 := hcov_i_7 3 (by decide)
  have hc47 := hcov_i_7 4 (by decide)
  have hc57 := hcov_i_7 5 (by decide)
  change cov[X 0, X 7; P] = _ at hc07
  change cov[X 1, X 7; P] = _ at hc17
  change cov[X 2, X 7; P] = _ at hc27
  change cov[X 3, X 7; P] = _ at hc37
  change cov[X 4, X 7; P] = _ at hc47
  change cov[X 5, X 7; P] = _ at hc57
  rw [hc07, hc17, hc27, hc37, hc47, hc57]
  have hdiag : ∀ l : Fin 8, cov[X l, X l; P] =
      ((weightedDomDegree ceDomNeighborhood (ceSeq l) : ℝ))⁻¹ -
        (((weightedDomDegree ceDomNeighborhood (ceSeq l) : ℝ))⁻¹) ^ 2 := by
    intro l
    rw [hcov_eq, Set.inter_self, hmarg l, sq]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, hdiag 5, hdiag 6, hdiag 7,
    hdeg0, hdeg1, hdeg2, hdeg3, hdeg4, hdeg5, hdeg6, hdeg7]
  push_cast
  norm_num

end Counterexample

end Papers.arxiv_2301_05385
