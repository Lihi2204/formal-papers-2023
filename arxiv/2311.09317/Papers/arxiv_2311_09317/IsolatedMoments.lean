module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_09317.CutBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Isolated-Vertex Bonferroni Bounds and Square-Moment Decay

First- and second-order Bonferroni bounds for `r`-vertex isolation, square-moment decay estimates,
and truncation-parameter equivalence from Bloznelis, Marma, and Vaicekauskas (`arXiv:2311.09317`,
equations `(\ref{X19})`, `(\ref{2023-10-26})`, `(\ref{2023-10-26+1})`, `(\ref{2023-10-25})`, and
`(\ref{Delta+})`), all proved under standard Lean axioms:

1. **Bonferroni bounds for `r`-vertex isolation**: `randomCommunityLaw_real_allIsolated_bounds`,
   `randomCommunityLaw_real_allIsolated_upper_descFactorial`, and support-restricted variants.
2. **Square-moment decay and truncation equivalence**: `communityKappa_sq_le_integral_sq_weight`,
   `tendsto_communityKappa_avgMeasure`, `tendsto_log_div_mul_integral_sq_weight_noniid`,
   `tendsto_sum_communityKappa_sq_div_n_sq`, `tendsto_sum_pair_moment_div_n_sq`,
   `uniform_kappa_and_pair_div_n_tendsto_zero`, and
   `tendsto_communityTruncLambda_iff_tendsto_communityLambda`.

## Source correspondence

Corresponds to equations `(\ref{X19})`, `(\ref{2023-10-26})`, `(\ref{2023-10-26+1})`,
`(\ref{2023-10-25})`, and `(\ref{Delta+})`, as well as the `λ̃ ↔ λ` equivalence in
`main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators BoundedContinuousFunction ENNReal Nat ProbabilityTheory Topology
open scoped unitInterval

/-! ### 0. Measure, continuity, and integrability helpers -/

section Helpers

private lemma ae_le_of_supp {n : ℕ} {μ : Measure (ℕ × unitInterval)}
    (hsupp : μ {p | n < p.1} = 0) : ∀ᵐ p ∂μ, p.1 ≤ n := by
  rw [ae_iff]
  simpa only [not_le] using hsupp

private lemma communityAvgMeasure_supp {n m : ℕ} (_hm : m ≠ 0)
    (μ : Fin m → Measure (ℕ × unitInterval))
    (hsupp : ∀ i, μ i {p | n < p.1} = 0) :
    communityAvgMeasure μ {p | n < p.1} = 0 := by
  rw [communityAvgMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    show (∑ i : Fin m, μ i) {p | n < p.1} = ∑ i : Fin m, μ i {p | n < p.1} by simp]
  simp [hsupp]

private lemma continuous_kappa_integrand :
    Continuous (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) :=
  (continuous_of_discreteTopology.comp continuous_fst).mul continuous_communityDegreeProb

private lemma continuous_sq_mul_degreeProb :
    Continuous (fun p : ℕ × unitInterval ↦
      ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)) :=
  ((continuous_of_discreteTopology.comp continuous_fst).pow 2).mul continuous_communityDegreeProb

private lemma continuous_min_sq_mul_degreeProb (n : ℕ) :
    Continuous (fun p : ℕ × unitInterval ↦
      ((min p.1 n : ℝ) ^ 2) * communityDegreeProb (min p.1 n) (p.2 : ℝ)) := by
  refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
  change Continuous (fun q : unitInterval ↦
    ((min x n : ℝ) ^ 2) * communityDegreeProb (min x n) (q : ℝ))
  simp_rw [communityDegreeProb_def]
  fun_prop

private lemma continuous_min_descFactorial_mul_degreeProb (n : ℕ) :
    Continuous (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial 2 : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ)) := by
  refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
  change Continuous (fun q : unitInterval ↦
    ((min x n).descFactorial 2 : ℝ) * communityDegreeProb (min x n) (q : ℝ))
  simp_rw [communityDegreeProb_def]
  fun_prop

private lemma continuous_descFactorial_mul_degreeProb :
    Continuous (fun p : ℕ × unitInterval ↦
      (p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) :=
  (continuous_of_discreteTopology (f := fun x : ℕ ↦ (x.descFactorial 2 : ℝ))
    |>.comp continuous_fst).mul continuous_communityDegreeProb

/-- Integrability of the `communityKappa` integrand on a probability measure supported on
`p.1 ≤ n`. -/
theorem integrable_kappa_integrand_of_supp {n : ℕ} {μ : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0) :
    Integrable (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) μ := by
  refine Integrable.of_bound continuous_kappa_integrand.aestronglyMeasurable (n : ℝ) ?_
  filter_upwards [ae_le_of_supp hsupp] with p hp
  have hnn : 0 ≤ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  rw [Real.norm_of_nonneg hnn]
  exact (mul_le_mul (by exact_mod_cast hp) (communityDegreeProb_le_one _ p.2.2.2)
    (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (Nat.cast_nonneg _)).trans_eq (mul_one _)

private lemma integrable_sq_mul_degreeProb_of_supp {n : ℕ} {μ : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0) :
    Integrable
      (fun p : ℕ × unitInterval ↦ ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)) μ := by
  refine Integrable.of_bound continuous_sq_mul_degreeProb.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
  filter_upwards [ae_le_of_supp hsupp] with p hp
  have hnn : 0 ≤ ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  rw [Real.norm_of_nonneg hnn]
  have hsq : (p.1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp) 2
  exact (mul_le_mul hsq (communityDegreeProb_le_one _ p.2.2.2)
    (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (sq_nonneg _)).trans_eq (mul_one _)

private lemma integrable_descFactorial_mul_degreeProb_of_supp {n : ℕ}
    {μ : Measure (ℕ × unitInterval)} [IsProbabilityMeasure μ]
    (hsupp : μ {p | n < p.1} = 0) :
    Integrable (fun p : ℕ × unitInterval ↦
      (p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) μ := by
  refine Integrable.of_bound continuous_descFactorial_mul_degreeProb.aestronglyMeasurable
    ((n : ℝ) ^ 2) ?_
  filter_upwards [ae_le_of_supp hsupp] with p hp
  have hnn : 0 ≤ (p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  rw [Real.norm_of_nonneg hnn]
  have hdf : (p.1.descFactorial 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : p.1.descFactorial 2 ≤ p.1 ^ 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, sq]
      exact Nat.mul_le_mul_right p.1 (Nat.sub_le p.1 1)
    have h2 : (p.1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp) 2
    exact (by exact_mod_cast h1 : (p.1.descFactorial 2 : ℝ) ≤ (p.1 : ℝ) ^ 2).trans h2
  exact (mul_le_mul hdf (communityDegreeProb_le_one _ p.2.2.2)
    (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (sq_nonneg _)).trans_eq (mul_one _)

private lemma integrable_min_sq_mul_degreeProb (n : ℕ) (μ : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure μ] :
    Integrable (fun p : ℕ × unitInterval ↦
      ((min p.1 n : ℝ) ^ 2) * communityDegreeProb (min p.1 n) (p.2 : ℝ)) μ := by
  refine Integrable.of_bound (continuous_min_sq_mul_degreeProb n).aestronglyMeasurable
    ((n : ℝ) ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
  have hnn : 0 ≤ ((min p.1 n : ℝ) ^ 2) * communityDegreeProb (min p.1 n) (p.2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  rw [Real.norm_of_nonneg hnn]
  have hsq : (min p.1 n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast min_le_right p.1 n) 2
  exact (mul_le_mul hsq (communityDegreeProb_le_one _ p.2.2.2)
    (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (sq_nonneg _)).trans_eq (mul_one _)

private lemma integrable_min_descFactorial_mul_degreeProb (n : ℕ) (μ : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure μ] :
    Integrable (fun p : ℕ × unitInterval ↦
      ((min p.1 n).descFactorial 2 : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ)) μ := by
  refine Integrable.of_bound (continuous_min_descFactorial_mul_degreeProb n).aestronglyMeasurable
    ((n : ℝ) ^ 2) (Filter.Eventually.of_forall fun p ↦ ?_)
  have hnn : 0 ≤ ((min p.1 n).descFactorial 2 : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  rw [Real.norm_of_nonneg hnn]
  have hdf : ((min p.1 n).descFactorial 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (min p.1 n).descFactorial 2 ≤ (min p.1 n) ^ 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    have h2 : (min p.1 n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast min_le_right p.1 n) 2
    exact (by exact_mod_cast h1 : ((min p.1 n).descFactorial 2 : ℝ) ≤ (min p.1 n : ℝ) ^ 2).trans h2
  exact (mul_le_mul hdf (communityDegreeProb_le_one _ p.2.2.2)
    (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (sq_nonneg _)).trans_eq (mul_one _)

private lemma continuous_sizeDegLogWeight' : Continuous sizeDegLogWeight := by
  have heq : sizeDegLogWeight =
      fun p : ℕ × unitInterval ↦
        ((p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) * Real.log ((p.1 : ℝ) + 1) := by
    funext p
    rw [sizeDegLogWeight_def, sizeDegWeight_def, communityDegreeProb_def]
  rw [heq]
  exact continuous_kappa_integrand.mul
    ((continuous_of_discreteTopology (f := fun x : ℕ ↦ Real.log ((x : ℝ) + 1))).comp
      continuous_fst)

private lemma integrable_sizeDegLogWeight_of_supp {n : ℕ} {μ : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure μ] (hsupp : μ {p | n < p.1} = 0) :
    Integrable sizeDegLogWeight μ := by
  refine Integrable.of_bound continuous_sizeDegLogWeight'.aestronglyMeasurable
    ((n : ℝ) * Real.log ((n : ℝ) + 1)) ?_
  filter_upwards [ae_le_of_supp hsupp] with p hp
  rw [Real.norm_of_nonneg (sizeDegLogWeight_nonneg p)]
  rw [sizeDegLogWeight_def, sizeDegWeight_def, ← communityDegreeProb_def]
  have h1 : (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul (by exact_mod_cast hp) (communityDegreeProb_le_one _ p.2.2.2)
      (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have h2 : Real.log ((p.1 : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hp 1)
  exact mul_le_mul h1 h2 (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.1]))
    (Nat.cast_nonneg _)

private lemma communityTruncKappa_eq_communityKappa_of_supp {n : ℕ}
    {μ : Measure (ℕ × unitInterval)} (hsupp : μ {p | n < p.1} = 0) :
    communityTruncKappa n μ = communityKappa μ := by
  rw [communityTruncKappa_def, communityKappa_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_le_of_supp hsupp] with p hp
  rw [← Nat.cast_min, min_eq_left hp]

private lemma communityKappa_eq_integral_sizeDegWeight (μ : Measure (ℕ × unitInterval)) :
    communityKappa μ = ∫ p, sizeDegWeight p ∂μ := by
  rw [communityKappa_def]
  simp_rw [sizeDegWeight_def, communityDegreeProb_def]

end Helpers

/-! ### 1. Bonferroni bounds for `r`-vertex isolation -/

section BonferroniIsolation

private lemma iInter_powersetCard_one_eq {α β : Type*} {s : Finset α} (A : α → Set β)
    {t : Finset α} (ht : t ∈ s.powersetCard 1) :
    ∃ v ∈ s, (⋂ a ∈ t, A a) = A v := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp ht).2
  refine ⟨v, (Finset.mem_powersetCard.mp ht).1 (hv ▸ Finset.mem_singleton_self v), ?_⟩
  simp [hv]

private lemma iInter_powersetCard_two_eq {α β : Type*} {s : Finset α}
    (A : α → Set β) {t : Finset α} (ht : t ∈ s.powersetCard 2) :
    ∃ u v, u ∈ s ∧ v ∈ s ∧ u ≠ v ∧ (⋂ a ∈ t, A a) = A u ∩ A v := by
  classical
  have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨u, v, huv, htv⟩ := Finset.card_eq_two.mp hcard
  subst htv
  refine ⟨u, v, hsub (Finset.mem_insert_self u {v}),
    hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), huv, ?_⟩
  ext x
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- Sharper Bonferroni upper and lower isolation estimates using `(min x n).descFactorial 2`,
matching `\Delta_{n,k}` in `(\ref{Delta+})`. -/
theorem randomCommunityLaw_real_allIsolated_upper_descFactorial {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≤ n) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] :
    (randomCommunityLaw n μ).real {G | allIsolated (initFinset n r) G} ≤
      1 - (r : ℝ) * (communityTruncKappa n μ / n) +
        ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∫ p, ((min p.1 n).descFactorial 2 : ℝ) *
            communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := by
  set P := randomCommunityLaw n μ
  let s : Finset (Fin n) := initFinset n r
  let A : Fin n → Set (SimpleGraph (Fin n)) := fun v ↦ {G | notIsolatedAt v G}
  have hA : ∀ v ∈ s, MeasurableSet (A v) := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hs_card : s.card = r := by simp [s, card_initFinset, min_eq_left hr]
  have hcompl : ({G : SimpleGraph (Fin n) | allIsolated s G})ᶜ = ⋃ v ∈ s, A v :=
    allIsolated_initFinset_compl_eq n r
  have hlow := ProbabilityTheory.bonferroni_union_lower (P := P) s hA 1
  rw [show 2 * 1 = 2 by omega, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton] at hlow
  have h1 : (-1 : ℝ) ^ (1 - 1) * ∑ t ∈ s.powersetCard 1, P.real (⋂ v ∈ t, A v) =
      (r : ℝ) * (communityTruncKappa n μ / n) := by
    have hterm : ∀ t ∈ s.powersetCard 1,
        P.real (⋂ v ∈ t, A v) = communityTruncKappa n μ / n := fun t ht ↦ by
      obtain ⟨v, _, hv⟩ := iInter_powersetCard_one_eq A ht
      rw [hv]
      exact randomCommunityLaw_real_notIsolatedAt (by omega : 1 ≤ n) μ v
    rw [Nat.sub_self, pow_zero, one_mul, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_powersetCard, hs_card, Nat.choose_one_right, nsmul_eq_mul]
  have hden : (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_descFactorial_two]
  have h2 : ∑ t ∈ s.powersetCard 2, P.real (⋂ v ∈ t, A v) ≤
      ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∫ p, ((min p.1 n).descFactorial 2 : ℝ) *
          communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := by
    have hterm : ∀ t ∈ s.powersetCard 2,
        P.real (⋂ v ∈ t, A v) ≤
          ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
            ∫ p, ((min p.1 n).descFactorial 2 : ℝ) *
              communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := fun t ht ↦ by
      obtain ⟨u, v, _, _, huv, hv⟩ := iInter_powersetCard_two_eq A ht
      rw [hv]
      have hpair := randomCommunityLaw_real_notIsolatedAt_pair_le hn μ huv
      have hrew : (fun p : ℕ × unitInterval ↦
            ((min p.1 n).descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) *
              communityDegreeProb (min p.1 n) (p.2 : ℝ)) =
          fun p : ℕ × unitInterval ↦
            ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
              (((min p.1 n).descFactorial 2 : ℝ) *
                communityDegreeProb (min p.1 n) (p.2 : ℝ)) := by
        funext p
        rw [hden, div_eq_inv_mul]
        ring
      rw [hrew, integral_const_mul] at hpair
      exact hpair
    calc ∑ t ∈ s.powersetCard 2, P.real (⋂ v ∈ t, A v)
        ≤ ∑ _ ∈ s.powersetCard 2, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
            ∫ p, ((min p.1 n).descFactorial 2 : ℝ) *
              communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := Finset.sum_le_sum hterm
      _ = ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ∫ p, ((min p.1 n).descFactorial 2 : ℝ) *
              communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := by
          rw [Finset.sum_const, Finset.card_powersetCard, hs_card, nsmul_eq_mul,
            div_eq_mul_inv]
          ring
  have hcomp : P.real {G | allIsolated s G} = 1 - P.real (⋃ v ∈ s, A v) := by
    rw [← hcompl, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
    ring
  rw [hcomp]
  norm_num at hlow
  linarith

/-- First- and second-order Bonferroni bounds for `r`-vertex isolation under
`randomCommunityLaw n μ` (`(\ref{X19})`, `(\ref{2023-10-26})`). -/
theorem randomCommunityLaw_real_allIsolated_bounds {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≤ n) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] :
    1 - (r : ℝ) * (communityTruncKappa n μ / n) ≤
      (randomCommunityLaw n μ).real {G | allIsolated (initFinset n r) G} ∧
    (randomCommunityLaw n μ).real {G | allIsolated (initFinset n r) G} ≤
      1 - (r : ℝ) * (communityTruncKappa n μ / n) +
        ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∫ p, ((min p.1 n : ℝ) ^ 2) *
            communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := by
  set P := randomCommunityLaw n μ
  let s : Finset (Fin n) := initFinset n r
  let A : Fin n → Set (SimpleGraph (Fin n)) := fun v ↦ {G | notIsolatedAt v G}
  have hA : ∀ v ∈ s, MeasurableSet (A v) := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hs_card : s.card = r := by simp [s, card_initFinset, min_eq_left hr]
  have hcompl : ({G : SimpleGraph (Fin n) | allIsolated s G})ᶜ = ⋃ v ∈ s, A v :=
    allIsolated_initFinset_compl_eq n r
  have hup := ProbabilityTheory.bonferroni_union_upper (P := P) s hA 0
  rw [show 2 * 0 + 1 = 1 by omega, Finset.Icc_self, Finset.sum_singleton] at hup
  have h1 : (-1 : ℝ) ^ (1 - 1) * ∑ t ∈ s.powersetCard 1, P.real (⋂ v ∈ t, A v) =
      (r : ℝ) * (communityTruncKappa n μ / n) := by
    have hterm : ∀ t ∈ s.powersetCard 1,
        P.real (⋂ v ∈ t, A v) = communityTruncKappa n μ / n := fun t ht ↦ by
      obtain ⟨v, _, hv⟩ := iInter_powersetCard_one_eq A ht
      rw [hv]
      exact randomCommunityLaw_real_notIsolatedAt (by omega : 1 ≤ n) μ v
    rw [Nat.sub_self, pow_zero, one_mul, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_powersetCard, hs_card, Nat.choose_one_right, nsmul_eq_mul]
  have hcomp : P.real {G | allIsolated s G} = 1 - P.real (⋃ v ∈ s, A v) := by
    rw [← hcompl, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
    ring
  have hlower : 1 - (r : ℝ) * (communityTruncKappa n μ / n) ≤ P.real {G | allIsolated s G} := by
    rw [h1] at hup
    rw [hcomp]
    linarith
  have hmono :
      ∫ p, ((min p.1 n).descFactorial 2 : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ ≤
      ∫ p, ((min p.1 n : ℝ) ^ 2) * communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := by
    refine integral_mono (integrable_min_descFactorial_mul_degreeProb n μ)
      (integrable_min_sq_mul_degreeProb n μ) fun p ↦ ?_
    have hle : ((min p.1 n).descFactorial 2 : ℝ) ≤ (min p.1 n : ℝ) ^ 2 := by
      have hnat : (min p.1 n).descFactorial 2 ≤ (min p.1 n) ^ 2 := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, sq]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hle (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  have hcoeff : 0 ≤ (r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    positivity
  have hupper := (randomCommunityLaw_real_allIsolated_upper_descFactorial hn hr μ).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hmono hcoeff) _)
  exact ⟨hlower, hupper⟩

/-- Support-restricted specialization of `randomCommunityLaw_real_allIsolated_upper_descFactorial`
removing `min`. -/
theorem randomCommunityLaw_real_allIsolated_upper_descFactorial_of_supp {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≤ n) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ]
    (hsupp : μ {p | n < p.1} = 0) :
    (randomCommunityLaw n μ).real {G | allIsolated (initFinset n r) G} ≤
      1 - (r : ℝ) * (communityKappa μ / n) +
        ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∫ p, (p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) ∂μ := by
  have h := randomCommunityLaw_real_allIsolated_upper_descFactorial hn hr μ
  rw [communityTruncKappa_eq_communityKappa_of_supp hsupp] at h
  have hint :
      ∫ p, ((min p.1 n).descFactorial 2 : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ =
        ∫ p, (p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_le_of_supp hsupp] with p hp
    rw [min_eq_left hp]
  rwa [hint] at h

/-- Support-restricted specialization of `randomCommunityLaw_real_allIsolated_bounds` removing
`min`. -/
theorem randomCommunityLaw_real_allIsolated_bounds_of_supp {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≤ n) (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ]
    (hsupp : μ {p | n < p.1} = 0) :
    1 - (r : ℝ) * (communityKappa μ / n) ≤
      (randomCommunityLaw n μ).real {G | allIsolated (initFinset n r) G} ∧
    (randomCommunityLaw n μ).real {G | allIsolated (initFinset n r) G} ≤
      1 - (r : ℝ) * (communityKappa μ / n) +
        ((r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂μ := by
  have h := randomCommunityLaw_real_allIsolated_bounds hn hr μ
  rw [communityTruncKappa_eq_communityKappa_of_supp hsupp] at h
  have hint :
      ∫ p, ((min p.1 n : ℝ) ^ 2) * communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ =
        ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_le_of_supp hsupp] with p hp
    rw [← Nat.cast_min, min_eq_left hp]
  rwa [hint] at h

end BonferroniIsolation

/-! ### 2. Square-moment decay and truncation equivalence -/

section SquareMomentDecay

/-- Cauchy--Schwarz / Jensen bound `(communityKappa μ) ^ 2 ≤ E[X^2 h(X, Q)]` for probability
measures supported on `{p | p.1 ≤ n}`. -/
theorem communityKappa_sq_le_integral_sq_weight {n : ℕ}
    {μ : Measure (ℕ × unitInterval)} [IsProbabilityMeasure μ]
    (hsupp : μ {p | n < p.1} = 0) :
    (communityKappa μ) ^ 2 ≤
      ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂μ := by
  let f : ℕ × unitInterval → ℝ := fun p ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)
  let c : ℝ := communityKappa μ
  have hf_int : Integrable f μ := integrable_kappa_integrand_of_supp hsupp
  have hf_sq_int : Integrable (fun p ↦ (f p) ^ 2) μ := by
    have hcont : Continuous (fun p ↦ (f p) ^ 2) := continuous_kappa_integrand.pow 2
    refine Integrable.of_bound hcont.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
    filter_upwards [ae_le_of_supp hsupp] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ f p :=
      mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
    have h1 : f p ≤ (n : ℝ) :=
      (mul_le_mul (by exact_mod_cast hp) (communityDegreeProb_le_one _ p.2.2.2)
        (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2) (Nat.cast_nonneg _)).trans_eq (mul_one _)
    exact pow_le_pow_left₀ h0 h1 2
  have hvar_nn : 0 ≤ ∫ p, (f p - c) ^ 2 ∂μ := integral_nonneg fun p ↦ sq_nonneg _
  have hlin : (fun p ↦ (f p - c) ^ 2) = fun p ↦ (f p) ^ 2 - (2 * c) * f p + c ^ 2 := by
    funext p; ring
  have hc_int : Integrable (fun _ : ℕ × unitInterval ↦ c ^ 2) μ := integrable_const _
  rw [hlin,
    integral_add (f := fun p ↦ (f p) ^ 2 - (2 * c) * f p) (g := fun _ ↦ c ^ 2)
      (hf_sq_int.sub (hf_int.const_mul (2 * c))) hc_int,
    integral_sub (f := fun p ↦ (f p) ^ 2) (g := fun p ↦ (2 * c) * f p)
      hf_sq_int (hf_int.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
  have hfc : ∫ p, f p ∂μ = c := by rw [← communityKappa_def]
  rw [hfc] at hvar_nn
  have hcs : c ^ 2 ≤ ∫ p, (f p) ^ 2 ∂μ := by linarith
  refine hcs.trans (integral_mono hf_sq_int (integrable_sq_mul_degreeProb_of_supp hsupp) fun p ↦ ?_)
  dsimp only [f]
  rw [mul_pow]
  have hnn : 0 ≤ communityDegreeProb p.1 (p.2 : ℝ) := communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2
  have hle1 : communityDegreeProb p.1 (p.2 : ℝ) ≤ 1 := communityDegreeProb_le_one _ p.2.2.2
  have hsq : communityDegreeProb p.1 (p.2 : ℝ) ^ 2 ≤ communityDegreeProb p.1 (p.2 : ℝ) := by
    nlinarith
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

private noncomputable def approxAvgProbMeasure {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (n : ℕ) : ProbabilityMeasure (ℕ × unitInterval) :=
  if h : m n ≠ 0 then
    @Measure.toProbabilityMeasure _ _ (communityAvgMeasure (μ n))
      (isProbabilityMeasure_communityAvgMeasure h (μ n))
  else (Measure.dirac (0, (0 : unitInterval))).toProbabilityMeasure

private lemma approxAvgProbMeasure_coe_eq_of_ne {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] {n : ℕ} (hm : m n ≠ 0) :
    (approxAvgProbMeasure μ n : Measure (ℕ × unitInterval)) = communityAvgMeasure (μ n) := by
  simp [approxAvgProbMeasure, hm]

private lemma approxAvgProbMeasure_supp {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0) (n : ℕ) :
    (approxAvgProbMeasure μ n : Measure (ℕ × unitInterval)) {p | n < p.1} = 0 := by
  by_cases hm : m n ≠ 0
  · rw [approxAvgProbMeasure_coe_eq_of_ne μ hm]
    exact communityAvgMeasure_supp hm (μ n) (hsupp n)
  · simp [approxAvgProbMeasure, hm, Measure.dirac_apply]

private lemma approxAvgProbMeasure_tendsto {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (approxAvgProbMeasure μ) atTop (𝓝 P.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  refine (hweak f).congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  exact congrArg (fun ν ↦ ∫ p, f p ∂ν) (approxAvgProbMeasure_coe_eq_of_ne μ (by omega)).symm

private lemma approxAvgProbMeasure_tendsto_logMoment {P : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure P] {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p
        ∂(approxAvgProbMeasure μ n : Measure (ℕ × unitInterval)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p
        ∂(P.toProbabilityMeasure : Measure (ℕ × unitInterval)))) := by
  rw [Measure.coe_toProbabilityMeasure]
  refine hmom.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  exact congrArg (fun ν ↦ ∫ p, sizeDegLogWeight p ∂ν)
    (approxAvgProbMeasure_coe_eq_of_ne μ (by omega)).symm

/-- Non-i.i.d. version of `(\ref{2023-10-28})`: `communityKappa (communityAvgMeasure (μ n))`
converges to `communityKappa P`. -/
theorem tendsto_communityKappa_avgMeasure
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ communityKappa (communityAvgMeasure (μ n))) atTop (𝓝 (communityKappa P)) := by
  have ht := tendsto_kappa_of_tendsto_probabilityMeasure_and_logMoment
    (approxAvgProbMeasure_tendsto μ hweak hm_top) hintP
    (fun n ↦ integrable_sizeDegLogWeight_of_supp (approxAvgProbMeasure_supp μ hsupp n))
    (approxAvgProbMeasure_tendsto_logMoment μ hmom hm_top)
  rw [← communityKappa_eq_integral_sizeDegWeight] at ht
  refine ht.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [← communityKappa_eq_integral_sizeDegWeight, approxAvgProbMeasure_coe_eq_of_ne μ (by omega)]

/-- Non-i.i.d. square-moment decay `(\ref{2023-10-26+1})`:
`(log n / n) * E[X_{n,i_*}^2 h(X_{n,i_*}, Q_{n,i_*})] → 0`. -/
theorem tendsto_log_div_mul_integral_sq_weight_noniid
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun (n : ℕ) ↦ (Real.log (n : ℝ) / (n : ℝ)) *
      ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
        ∂(communityAvgMeasure (μ n))) atTop (𝓝 0) := by
  have ht := tendsto_log_div_mul_integral_sq_weight
    (approxAvgProbMeasure_tendsto μ hweak hm_top) hintP
    (fun n ↦ integrable_sizeDegLogWeight_of_supp (approxAvgProbMeasure_supp μ hsupp n))
    (approxAvgProbMeasure_tendsto_logMoment μ hmom hm_top)
    (approxAvgProbMeasure_supp μ hsupp)
  refine ht.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [approxAvgProbMeasure_coe_eq_of_ne μ (by omega)]
  simp_rw [communityDegreeProb_def]

/-- Sum of squared single-community parameters `(\ref{2023-10-25})`:
`(∑ i, κ_{n,i}^2) / n^2 → 0` when `m(n) ≤ C * n * log n`. -/
theorem tendsto_sum_communityKappa_sq_div_n_sq
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {C : ℝ} (hm_bd : ∀ᶠ n in atTop, (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ)) :
    Tendsto (fun n ↦ (∑ i : Fin (m n), (communityKappa (μ n i)) ^ 2) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hlim := (tendsto_log_div_mul_integral_sq_weight_noniid hintP μ hsupp hweak hmom
    hm_top).const_mul (max C 0)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 2, hm_top.eventually_ge_atTop 1, hm_bd] with n hn2 hm1 hmb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hsum_le : ∑ i : Fin (m n), (communityKappa (μ n i)) ^ 2 ≤
      ∑ i : Fin (m n), ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(μ n i) :=
    Finset.sum_le_sum fun i _ ↦ communityKappa_sq_le_integral_sq_weight (hsupp n i)
  have havg : ∑ i : Fin (m n), ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(μ n i) =
      (m n : ℝ) * ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
        ∂(communityAvgMeasure (μ n)) := by
    rw [integral_communityAvgMeasure (μ n) fun i ↦ integrable_sq_mul_degreeProb_of_supp (hsupp n i)]
    have hm_ne : (m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : m n ≠ 0)
    field_simp [hm_ne]
  have hm_max : (m n : ℝ) ≤ max C 0 * (n : ℝ) * Real.log (n : ℝ) :=
    hmb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hn_pos.le) hlog_pos.le)
  have hint_nn : 0 ≤ ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
      ∂(communityAvgMeasure (μ n)) :=
    integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  calc (∑ i : Fin (m n), (communityKappa (μ n i)) ^ 2) / (n : ℝ) ^ 2
      ≤ ((m n : ℝ) * ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
          ∂(communityAvgMeasure (μ n))) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (hsum_le.trans_eq havg) (sq_nonneg _)
    _ ≤ ((max C 0 * (n : ℝ) * Real.log (n : ℝ)) *
          ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
            ∂(communityAvgMeasure (μ n))) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_max hint_nn) (sq_nonneg _)
    _ = max C 0 * ((Real.log (n : ℝ) / (n : ℝ)) *
          ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
            ∂(communityAvgMeasure (μ n))) := by
        field_simp [hn_pos.ne']

/-- Sum of pair moments `(\ref{Delta+})`:
`(∑ i, Δ_{n,i}) / n^2 → 0` when `m(n) ≤ C * n * log n`. -/
theorem tendsto_sum_pair_moment_div_n_sq
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {C : ℝ} (hm_bd : ∀ᶠ n in atTop, (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ)) :
    Tendsto (fun n ↦ (∑ i : Fin (m n),
      ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n i)) /
        (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hlim := (tendsto_log_div_mul_integral_sq_weight_noniid hintP μ hsupp hweak hmom
    hm_top).const_mul (max C 0)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
    div_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun p ↦
      mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)) (sq_nonneg _))
    ?_ hlim
  filter_upwards [eventually_ge_atTop 2, hm_top.eventually_ge_atTop 1, hm_bd] with n hn2 hm1 hmb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hsum_le : ∑ i : Fin (m n),
        ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n i) ≤
      ∑ i : Fin (m n), ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(μ n i) := by
    refine Finset.sum_le_sum fun i _ ↦ integral_mono
      (integrable_descFactorial_mul_degreeProb_of_supp (hsupp n i))
      (integrable_sq_mul_degreeProb_of_supp (hsupp n i)) fun p ↦ ?_
    have hnat : p.1.descFactorial 2 ≤ p.1 ^ 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat)
      (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  have havg : ∑ i : Fin (m n), ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ) ∂(μ n i) =
      (m n : ℝ) * ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
        ∂(communityAvgMeasure (μ n)) := by
    rw [integral_communityAvgMeasure (μ n) fun i ↦ integrable_sq_mul_degreeProb_of_supp (hsupp n i)]
    have hm_ne : (m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : m n ≠ 0)
    field_simp [hm_ne]
  have hm_max : (m n : ℝ) ≤ max C 0 * (n : ℝ) * Real.log (n : ℝ) :=
    hmb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hn_pos.le) hlog_pos.le)
  have hint_nn : 0 ≤ ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
      ∂(communityAvgMeasure (μ n)) :=
    integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2)
  calc (∑ i : Fin (m n),
          ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n i)) /
          (n : ℝ) ^ 2
      ≤ ((m n : ℝ) * ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
          ∂(communityAvgMeasure (μ n))) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (hsum_le.trans_eq havg) (sq_nonneg _)
    _ ≤ ((max C 0 * (n : ℝ) * Real.log (n : ℝ)) *
          ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
            ∂(communityAvgMeasure (μ n))) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_max hint_nn) (sq_nonneg _)
    _ = max C 0 * ((Real.log (n : ℝ) / (n : ℝ)) *
          ∫ p, ((p.1 : ℝ) ^ 2) * communityDegreeProb p.1 (p.2 : ℝ)
            ∂(communityAvgMeasure (μ n))) := by
        field_simp [hn_pos.ne']

/-- Uniform smallness of `κ_{n,i} / n` and `Δ_{n,i} / n^2` across `i : Fin (m n)`. -/
theorem uniform_kappa_and_pair_div_n_tendsto_zero
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {C : ℝ} (hm_bd : ∀ᶠ n in atTop, (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin (m n),
      communityKappa (μ n i) / (n : ℝ) ≤ ε ∧
        (∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n i)) /
          (n : ℝ) ^ 2 ≤ ε := by
  intro ε hε
  have h1 := (Metric.tendsto_atTop.mp
    (tendsto_sum_communityKappa_sq_div_n_sq hintP μ hsupp hweak hmom hm_top hm_bd)) (ε ^ 2)
    (sq_pos_of_pos hε)
  have h2 := (Metric.tendsto_atTop.mp
    (tendsto_sum_pair_moment_div_n_sq hintP μ hsupp hweak hmom hm_top hm_bd)) ε hε
  filter_upwards [Filter.eventually_atTop.mpr h1,
    Filter.eventually_atTop.mpr h2] with n hsum1 hsum2 i
  have hdist1 : (∑ j : Fin (m n), (communityKappa (μ n j)) ^ 2) / (n : ℝ) ^ 2 < ε ^ 2 := by
    have hnn : 0 ≤ (∑ j : Fin (m n), (communityKappa (μ n j)) ^ 2) / (n : ℝ) ^ 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hsum1
    exact hsum1
  have hdist2 : (∑ j : Fin (m n),
      ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n j)) /
        (n : ℝ) ^ 2 < ε := by
    have hnn : 0 ≤ (∑ j : Fin (m n),
        ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n j)) /
          (n : ℝ) ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun (j : Fin (m n)) _ ↦
        integral_nonneg fun p : ℕ × unitInterval ↦
          mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2))
        (sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hsum2
    exact hsum2
  constructor
  · have hterm : (communityKappa (μ n i) / (n : ℝ)) ^ 2 ≤ ε ^ 2 := by
      rw [div_pow]
      have hsingle : (communityKappa (μ n i)) ^ 2 ≤
          ∑ j : Fin (m n), (communityKappa (μ n j)) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin (m n) ↦ (communityKappa (μ n j)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (div_le_div_of_nonneg_right hsingle (sq_nonneg _)).trans hdist1.le
    have hnn : 0 ≤ communityKappa (μ n i) / (n : ℝ) :=
      div_nonneg (by
        rw [communityKappa_def]
        exact integral_nonneg fun p : ℕ × unitInterval ↦
          mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2))
        (Nat.cast_nonneg _)
    nlinarith
  · have hsingle :
        ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n i) ≤
        ∑ j : Fin (m n),
          ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n j) :=
      Finset.single_le_sum
        (f := fun j : Fin (m n) ↦
          ∫ p, ((p.1.descFactorial 2 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) ∂(μ n j))
        (fun _ _ ↦ integral_nonneg fun p : ℕ × unitInterval ↦
          mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg _ p.2.2.1 p.2.2.2))
        (Finset.mem_univ i)
    exact (div_le_div_of_nonneg_right hsingle (sq_nonneg _)).trans hdist2.le

/-- Equivalence between `communityTruncLambda n (m n) P → c` and
`communityLambda n (m n) P → c`. -/
theorem tendsto_communityTruncLambda_iff_tendsto_communityLambda
    (P : Measure (ℕ × unitInterval)) [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    (m : ℕ → ℕ) (c : ℝ) :
    Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c) ↔
      Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c) := by
  have hκ_pos : 0 < communityKappa P := by
    have hint_w : Integrable (fun p : ℕ × unitInterval ↦
        (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) P :=
      (integrable_sizeDegWeight_of_integrable_logWeight hintP).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only; rw [sizeDegWeight_def, communityDegreeProb_def])
    exact communityKappa_pos_of_communityAlpha_pos hint_w hα
  have hdiff_log :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (communityKappa P - communityTruncKappa n P))
        atTop (𝓝 0) := by
    have ht := tendsto_log_mul_integral_sizeDegWeight_sub_trunc hintP
    refine ht.congr fun n ↦ ?_
    rw [communityKappa_eq_integral_sizeDegWeight, communityTruncKappa_def]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [sizeDegWeight_def, communityDegreeProb_def, Nat.cast_min]
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff_zero : Tendsto (fun n ↦ communityKappa P - communityTruncKappa n P) atTop (𝓝 0) := by
    have hmul := (tendsto_inv_atTop_zero.comp hlog_top).mul hdiff_log
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
    dsimp only [Function.comp_def]
    rw [← mul_assoc]
    field_simp [hlog_ne]
  have htrunc_κ : Tendsto (fun n ↦ communityTruncKappa n P) atTop (𝓝 (communityKappa P)) := by
    have hsub := (tendsto_const_nhds (x := communityKappa P)).sub hdiff_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by ring
  have hdiff_eq (n : ℕ) :
      communityTruncLambda n (m n) P - communityLambda n (m n) P =
        (communityKappa P - communityTruncKappa n P) * ((m n : ℝ) / (n : ℝ)) := by
    rw [communityTruncLambda_def, communityLambda_def]
    ring
  have hzero_of_bound : ∀ {C : ℝ}, (∀ᶠ n in atTop, (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ)) →
      Tendsto (fun n ↦ communityTruncLambda n (m n) P - communityLambda n (m n) P)
        atTop (𝓝 0) := by
    intro C hC
    have hlim := hdiff_log.const_mul (max C 0)
    rw [mul_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with n _
      rw [hdiff_eq]
      have hsub_nn : 0 ≤ communityKappa P - communityTruncKappa n P := by
        simpa only [communityKappa_eq_integral_sizeDegWeight, communityTruncKappa_def,
          sizeDegWeight_def, communityDegreeProb_def, Nat.cast_min] using
          integral_sizeDegWeight_sub_trunc_nonneg hintP n
      exact mul_nonneg hsub_nn (by positivity)
    · filter_upwards [eventually_ge_atTop 2, hC] with n hn2 hmb
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hsub_nn : 0 ≤ communityKappa P - communityTruncKappa n P := by
        simpa only [communityKappa_eq_integral_sizeDegWeight, communityTruncKappa_def,
          sizeDegWeight_def, communityDegreeProb_def, Nat.cast_min] using
          integral_sizeDegWeight_sub_trunc_nonneg hintP n
      have hm_max : (m n : ℝ) / (n : ℝ) ≤ max C 0 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        calc (m n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := hmb
          _ ≤ max C 0 * (n : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left C 0) hn_pos.le) hlog_pos.le
          _ = max C 0 * Real.log (n : ℝ) * (n : ℝ) := by ring
      rw [hdiff_eq]
      exact (mul_le_mul_of_nonneg_left hm_max hsub_nn).trans_eq (by ring)
  constructor
  · intro htrunc
    have hbd : ∀ᶠ n in atTop,
        (m n : ℝ) ≤ (4 / communityKappa P) * (n : ℝ) * Real.log (n : ℝ) := by
      filter_upwards [htrunc.eventually (eventually_ge_nhds (by linarith : c - 1 < c)),
        htrunc_κ.eventually (eventually_ge_nhds (half_lt_self hκ_pos)),
        hlog_top.eventually_ge_atTop (max (1 - c) 1), eventually_ge_atTop 2] with
        n hlam hκ hlog hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      rw [communityTruncLambda_def] at hlam
      have h1 : (communityKappa P / 2) * ((m n : ℝ) / (n : ℝ)) ≤
          communityTruncKappa n P * ((m n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
      have h2 : communityTruncKappa n P * ((m n : ℝ) / (n : ℝ)) ≤
          Real.log (n : ℝ) + (1 - c) := by linarith
      have h3 : 1 - c ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog
      have h4 : (m n : ℝ) / (n : ℝ) ≤ (4 / communityKappa P) * Real.log (n : ℝ) := by
        have hpos2 : 0 < communityKappa P / 2 := half_pos hκ_pos
        have h1' : (m n : ℝ) / (n : ℝ) ≤
            (Real.log (n : ℝ) + (1 - c)) / (communityKappa P / 2) :=
          (le_div_iff₀' hpos2).mpr (h1.trans h2)
        have h5 : (Real.log (n : ℝ) + (1 - c)) / (communityKappa P / 2) ≤
            (4 / communityKappa P) * Real.log (n : ℝ) := by
          rw [div_le_iff₀ hpos2]
          field_simp [hκ_pos.ne']
          linarith
        exact h1'.trans h5
      rw [div_le_iff₀ hn_pos] at h4
      linarith
    have hdz := hzero_of_bound hbd
    have hsub := htrunc.sub hdz
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ sub_sub_cancel _ _
  · intro hlam_t
    have hbd : ∀ᶠ n in atTop,
        (m n : ℝ) ≤ (2 / communityKappa P) * (n : ℝ) * Real.log (n : ℝ) := by
      filter_upwards [hlam_t.eventually (eventually_ge_nhds (by linarith : c - 1 < c)),
        hlog_top.eventually_ge_atTop (max (1 - c) 1), eventually_ge_atTop 2] with n hlam hlog hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [communityLambda_def] at hlam
      have h2 : communityKappa P * ((m n : ℝ) / (n : ℝ)) ≤ Real.log (n : ℝ) + (1 - c) := by
        linarith
      have h3 : 1 - c ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog
      have h4 : (m n : ℝ) / (n : ℝ) ≤ (2 / communityKappa P) * Real.log (n : ℝ) := by
        rw [← le_div_iff₀' hκ_pos] at h2
        have h5 : (Real.log (n : ℝ) + (1 - c)) / communityKappa P ≤
            (2 / communityKappa P) * Real.log (n : ℝ) := by
          rw [div_le_iff₀ hκ_pos]
          field_simp [hκ_pos.ne']
          linarith
        exact h2.trans h5
      rw [div_le_iff₀ hn_pos] at h4
      linarith
    have hdz := hzero_of_bound hbd
    have hadd := hlam_t.add hdz
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ (add_comm _ _).trans (sub_add_cancel _ _)

end SquareMomentDecay

end Papers.arxiv_2311_09317

end
