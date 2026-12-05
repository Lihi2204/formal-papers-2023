module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2311_12634.FermatMeasure
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate $q$-Continuous Laws and Order-Statistic Partitions

Formalization of multivariate $q$-continuous random vectors, block marginals and conditional
$q$-densities, $q$-order statistic event decompositions, the joint $q$-density formula of
ordered statistics via permutation chambers, and non-consistency witnesses for the dependence
system in Sections 2.3 and 3.1 of Malvina Vamvakari, *On $q$-Order Statistics*
(`arXiv:2311.12634`).

## Main declarations

* **Multivariate $q$-continuous calculus**:
  - `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.lintegral_eq_one`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.measureReal_pi_Iic_grid`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.measureReal_pi_Ioc_grid`: total mass,
    multivariate cumulative distribution probabilities at grid tuples via nested Fermat sums,
    and coordinate-box probabilities.
  - `Papers.arxiv_2311_12634.multivariateBlockMarginalQDensity`,
    `Papers.arxiv_2311_12634.multivariateBlockCondQDensity`, and the conditional $q$-density
    theorem `multivariateBlockCondQDensity_eq_cond_prob` on `IsMultivariateQContinuousOn`:
    block marginal and conditional $q$-densities for `(X_0, ..., X_{r-1})` given
    `(X_r, ..., X_{ν-1})`.
* **Order-statistic event decompositions and joint permutation formula**:
  - `Papers.arxiv_2311_12634.orderStatistic_le_iff_exists_finset`,
    `Papers.arxiv_2311_12634.orderStatistic_last_le_iff`,
    `Papers.arxiv_2311_12634.measureReal_orderStatistic_zero_le`,
    `Papers.arxiv_2311_12634.orderStatistic_pair_le_iff`: unconditional event-partition
    identities for `TauCeti.orderStatistic` corresponding to `\label{qdistrib}`, and
    `\label{qdistribjointkr}`.
  - `Papers.arxiv_2311_12634.orderStatistic_pair_le_eq_max_sub`,
    `Papers.arxiv_2311_12634.orderStatistic_qOrderedClosed_chamber_eq_biUnion`,
    `Papers.arxiv_2311_12634.orderStatistic_qOrdered_chamber_eq_biUnion`: exact event identities
    on the $q$-ordered chambers `qorderedClosedSet`
    (`0 < y_0 ≤ q * y_1 < ... ≤ q * y_{ν-1} < y_{ν-1} ≤ β`) and `qorderedSet`
    (`0 < y_0 < q * y_1 < ... < q * y_{ν-1} < y_{ν-1} < β`).
  - `Papers.arxiv_2311_12634.orderStatisticVector`,
    `Papers.arxiv_2311_12634.orderStatisticJointQDensity`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.orderStatisticVector_density_eq`,
    `orderStatisticVector_isMultivariateQContinuousOn` on `IsMultivariateQContinuousOn`,
    and `Papers.arxiv_2311_12634.uniformPermOrderWitness`: Proposition `\label{jointdensityorder}`
    and its explicit uniform-permutation joint $q$-density witness.
* **Errata counterexamples for Section 3.1**:
  - `Papers.arxiv_2311_12634.qdistrib_dependence_inconsistent`: proof that the dependence
    relations `\label{qdep1}` and `\label{qdep2}` are inconsistent via the law of total probability
    whenever `P(Y₀ ≤ y) > 0` and `P(Y₁ ≤ y) ≠ P(Y₁ ≤ q * y)`.
  - `Papers.arxiv_2311_12634.qorder_uniform_marginals_impossible`: proof that no probability
    measure admits non-ordered $q$-uniform marginals on `[0, q^i t]` satisfying `\label{qdep1}`
    and `\label{qdep2}` when `ν ≥ 2`.

## Source correspondence

From `Vamvakari.tex` (Sections 2.3 and 3.1, lines 253--308,
403--546, 684--727, 769--848, 953--984):

* Lines 254, 259:
  `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.lintegral_eq_one`,
  `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.measureReal_pi_Iic_grid`,
  `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.measureReal_pi_Ioc_grid`.
* Lines 275, 303--308:
  `Papers.arxiv_2311_12634.multivariateBlockMarginalQDensity`,
  `Papers.arxiv_2311_12634.multivariateBlockCondQDensity`, and
  `IsMultivariateQContinuousOn.multivariateBlockCondQDensity_eq_cond_prob`.
* Definition `\label{qorderstat}`,
  `\label{qdep1}`--`\label{qdep3}` (lines 415--464):
  `Papers.arxiv_2311_12634.qorderedSet`, `Papers.arxiv_2311_12634.qorderedClosedSet`,
  `Papers.arxiv_2311_12634.qdistrib_dependence_inconsistent`,
  `Papers.arxiv_2311_12634.qorder_uniform_marginals_impossible`.
* Lemmas `\label{qdistrib}` (lines 467--546), `\label{qdistrib2}` (lines 689--727),
  `\label{qdistribjointkr}` (lines 776--848):
  `Papers.arxiv_2311_12634.orderStatistic_le_iff_exists_finset`,
  `Papers.arxiv_2311_12634.orderStatistic_last_le_iff`,
  `Papers.arxiv_2311_12634.measureReal_orderStatistic_zero_le`,
  `Papers.arxiv_2311_12634.orderStatistic_pair_le_iff`,
  `Papers.arxiv_2311_12634.orderStatistic_pair_le_eq_max_sub`.
* Proposition `\label{jointdensityorder}`, `\label{multjointorder}` (lines 958--984):
  `Papers.arxiv_2311_12634.orderStatisticVector`,
  `Papers.arxiv_2311_12634.orderStatisticJointQDensity`,
  `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.orderStatisticVector_density_eq`,
  `IsMultivariateQContinuousOn.orderStatisticVector_isMultivariateQContinuousOn`, and
  `Papers.arxiv_2311_12634.uniformPermOrderWitness`.

## Formalization Notes

* Line 306: writes $f(x_1, \ldots, x_r)$ in the numerator of
  $h_{(X_1,\ldots,X_r)|(X_{r+1},\ldots,X_k)}$ instead of the joint density
  $f(x_1, \ldots, x_k)$; formalized with the joint $k$-variate density numerator.
* Lines 431--464:
  1. Line 432 defines nested intervals $R_{Y_i} := [0, q^{i-1} \beta] = \bigcup_{j=i}^\nu R_j$,
     and Lemma `\label{qdistrib}` assumes each $Y_i$ has $q$-distribution function $F_{Y_i}$ on
     $R_{Y_i}$ of the same functional form satisfying `\label{qdep1}`, and
     `\label{qdep3}`. For $\nu \ge 2$, `\label{qdep1}` and `\label{qdep2}` are mutually
     inconsistent by the law of total probability whenever $P(Y_{i_1} \le y) > 0$ and
     $P(Y_{i_2} \le y) \ne P(Y_{i_2} \le qy)$
     (`Papers.arxiv_2311_12634.qdistrib_dependence_inconsistent`), which in particular rules out
     $q$-uniform marginals $Y_i \sim U_q(0, q^{i-1}t)$ at $y = qt$
     (`Papers.arxiv_2311_12634.qorder_uniform_marginals_impossible`). Moreover, `\label{qdep3}`
     (line 463) writes an undefined subscript $Y_{i_m, q}$ and exponent $q^{i_m - (m - r)} y$
     (whereas line 637 writes $q^{i_m - (m - r - 1)} y$).
  2. Line 978 omits the conditioning variables $Y_{i_2}, \dots, Y_{i_{\nu-1}}$ in the final
     conditional factor (`Y_{i_1} \le y_{(1)} | ...` prints `y_{(\nu)}`).
* Lines 467--848: because the
  assumed dependence axioms-- are mutually inconsistent for
  $\nu \ge 2$, the product formulas `\label{max}`, and `\label{jointkr}` are vacuously true
  under--. We formalize the genuine unconditional event-partition
  identities on `TauCeti.orderStatistic` in full generality alongside the explicit inconsistency
  proofs.
-/

@[expose] public section

namespace Papers.arxiv_2311_12634

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Grid helpers and multivariate $q$-continuity integrals -/

section MultivariateQContinuous

private lemma grid_strictAnti' {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    StrictAnti fun n : ℕ ↦ β * q ^ n :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_left (pow_right_strictAnti₀ hq0 hq1 hmn) hβ

private lemma grid_injective' {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    Function.Injective fun n : ℕ ↦ β * q ^ n :=
  (grid_strictAnti' hq0 hq1 hβ).injective

private lemma grid_mem_Iic_iff {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (m n : ℕ) :
    β * q ^ n ≤ β * q ^ m ↔ m ≤ n :=
  (grid_strictAnti' hq0 hq1 hβ).le_iff_ge

private lemma grid_mem_Ioc_iff {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {m₁ m₂ : ℕ} (n : ℕ) :
    (β * q ^ m₁ < β * q ^ n ∧ β * q ^ n ≤ β * q ^ m₂) ↔ (m₂ ≤ n ∧ n < m₁) := by
  have h1 : β * q ^ m₁ < β * q ^ n ↔ n < m₁ := (grid_strictAnti' hq0 hq1 hβ).lt_iff_gt
  have h2 : β * q ^ n ≤ β * q ^ m₂ ↔ m₂ ≤ n := (grid_strictAnti' hq0 hq1 hβ).le_iff_ge
  exact ⟨fun h ↦ ⟨h2.mp h.2, h1.mp h.1⟩, fun h ↦ ⟨h1.mpr h.2, h2.mpr h.1⟩⟩

private lemma prod_fermat_compl_range_null {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 ≤ β)
    (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ fermatMeasure q β)
      {x : Fin k → ℝ | ∃ i : Fin k, x i ∉ Set.range fun m : ℕ ↦ β * q ^ m} = 0 := by
  have _ : IsFiniteMeasure (fermatMeasure q β) := isFiniteMeasure_fermatMeasure hq0 hq1 hβ
  have hsub : {x : Fin k → ℝ | ∃ i : Fin k, x i ∉ Set.range fun m : ℕ ↦ β * q ^ m} =
      ⋃ i : Fin k, (fun x : Fin k → ℝ ↦ x i) ⁻¹' (Set.range fun m : ℕ ↦ β * q ^ m)ᶜ := by
    ext x
    simp
  rw [hsub]
  refine measure_iUnion_null fun i ↦ ?_
  have hnull : fermatMeasure q β (Set.range fun m : ℕ ↦ β * q ^ m)ᶜ = 0 := by
    have hS : MeasurableSet (Set.range fun m : ℕ ↦ β * q ^ m) :=
      (Set.countable_range _).measurableSet
    rw [fermatMeasure_def, Measure.sum_apply _ hS.compl]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS.compl]
    rw [tsum_eq_zero_iff]
    intro n
    have hmem : β * q ^ n ∈ Set.range fun m : ℕ ↦ β * q ^ m := ⟨n, rfl⟩
    simp [hmem]
  exact Measure.pi_eval_preimage_null _ hnull

private lemma prod_fermat_singleton_grid {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {k : ℕ} (n : Fin k → ℕ) :
    (Measure.pi fun _ : Fin k ↦ fermatMeasure q β) {fun i ↦ β * q ^ (n i)} =
      ENNReal.ofReal (∏ i : Fin k, (1 - q) * β * q ^ (n i)) := by
  have _ : IsFiniteMeasure (fermatMeasure q β) :=
    isFiniteMeasure_fermatMeasure hq0.le hq1 hβ.le
  rw [Measure.pi_singleton]
  have hnn : ∀ i : Fin k, 0 ≤ (1 - q) * β * q ^ (n i) := fun i ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le (n i))
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i]
  exact Finset.prod_congr rfl fun i _ ↦ fermatMeasure_singleton_grid hq0 hq1 hβ (n i)

private lemma lintegral_prod_fermat {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {k : ℕ} (g : (Fin k → ℝ) → ℝ≥0∞) :
    ∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ fermatMeasure q β) =
      ∑' n : Fin k → ℕ,
        ENNReal.ofReal (∏ i : Fin k, (1 - q) * β * q ^ (n i)) * g (fun i ↦ β * q ^ (n i)) := by
  let S : Set (Fin k → ℝ) := Set.range fun n : Fin k → ℕ ↦ (fun i ↦ β * q ^ (n i))
  let φ : (Fin k → ℕ) → (Fin k → ℝ) := fun n i ↦ β * q ^ (n i)
  have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦ by
    ext i
    exact grid_injective' hq0 hq1 hβ (congrFun h i)
  have hS_eq : S = ⋃ n : Fin k → ℕ, {φ n} := by
    ext x
    simp [S, φ]
  have hSc : Sᶜ = {x : Fin k → ℝ | ∃ i : Fin k, x i ∉ Set.range fun m : ℕ ↦ β * q ^ m} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_ofPred_eq, S]
    constructor
    · intro h
      by_contra hall
      push Not at hall
      choose n hn using hall
      exact h n (funext hn)
    · rintro ⟨i, hi⟩ n hn
      exact hi (n i) (congrFun hn i)
  have hS_null : (Measure.pi fun _ : Fin k ↦ fermatMeasure q β) Sᶜ = 0 := by
    rw [hSc]
    exact prod_fermat_compl_range_null hq0.le hq1 hβ.le k
  have hS_meas : MeasurableSet S := (Set.countable_range φ).measurableSet
  have hdisj : Pairwise fun n₁ n₂ : Fin k → ℕ ↦ Disjoint ({φ n₁} : Set (Fin k → ℝ)) {φ n₂} :=
    fun n₁ n₂ hne ↦ Set.disjoint_singleton.2 fun h ↦ hne (hφ_inj h)
  rw [← setLIntegral_univ]
  have hcov : (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).restrict Set.univ =
      (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).restrict S := by
    rw [Measure.restrict_univ]
    exact (Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (show (Measure.pi fun _ : Fin k ↦ fermatMeasure q β) {a | a ∉ S} = 0 from
        hS_null))).symm
  rw [← Measure.restrict_univ (μ := Measure.pi fun _ : Fin k ↦ fermatMeasure q β), hcov,
    Measure.restrict_univ, hS_eq, lintegral_iUnion (fun _ ↦ MeasurableSet.singleton _) hdisj]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    prod_fermat_singleton_grid hq0 hq1 hβ n, mul_comm]
  rfl

/-- Total $q$-integral of a multivariate $q$-continuous density equals `1` under a probability
measure `P` (`Vamvakari.tex` line 254). -/
theorem IsMultivariateQContinuousOn.lintegral_eq_one {q β : ℝ} {k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin k → Ω → ℝ}
    {f : (Fin k → ℝ) → ℝ} (h : IsMultivariateQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    (∑' n : Fin k → ℕ,
      ENNReal.ofReal ((∏ i : Fin k, (1 - q) * β * q ^ (n i)) * f (fun i ↦ β * q ^ (n i)))) = 1 := by
  have huniv :
      ((Measure.pi fun _ : Fin k ↦ fermatMeasure q β).withDensity
        (fun x ↦ ENNReal.ofReal (f x))) Set.univ = 1 := by
    rw [← h.2.1, Measure.map_apply_of_aemeasurable h.1 MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod_fermat hq0 hq1 hβ] at huniv
  rw [← huniv]
  refine tsum_congr fun n ↦ ?_
  have hnn : 0 ≤ ∏ i : Fin k, (1 - q) * β * q ^ (n i) :=
    Finset.prod_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le (n i))
  rw [ENNReal.ofReal_mul hnn]

/-- Multivariate cumulative distribution probability at a grid tuple `fun i ↦ β * q ^ (m i)`
(`Vamvakari.tex` Eq. `\label{inteq}`):
`P.real {ω | ∀ i, X i ω ≤ β * q ^ (m i)} =`
`∑' n, ∏ i, ((1 - q) * (β * q ^ (m i)) * q ^ (n i)) * f (fun i ↦ (β * q ^ (m i)) * q ^ (n i))`. -/
theorem IsMultivariateQContinuousOn.measureReal_pi_Iic_grid {q β : ℝ} {k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Fin k → Ω → ℝ}
    {f : (Fin k → ℝ) → ℝ} (h : IsMultivariateQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (m : Fin k → ℕ) :
    P.real {ω | ∀ i, X i ω ≤ β * q ^ (m i)} =
      ∑' n : Fin k → ℕ,
        (∏ i : Fin k, (1 - q) * (β * q ^ (m i)) * q ^ (n i)) *
          f (fun i ↦ (β * q ^ (m i)) * q ^ (n i)) := by
  let B : Set (Fin k → ℝ) := Set.univ.pi fun i ↦ Set.Iic (β * q ^ (m i))
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hpre : {ω | ∀ i, X i ω ≤ β * q ^ (m i)} = (fun ω i ↦ X i ω) ⁻¹' B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Iic,
      true_implies, B]
  have _ : IsFiniteMeasure (P.map fun ω i ↦ X i ω) := Measure.isFiniteMeasure_map P _
  have hlt_top : (P.map fun ω i ↦ X i ω) B ≠ ∞ := measure_ne_top _ _
  have hm_eq : (P.map fun ω i ↦ X i ω) B =
      ∑' n : Fin k → ℕ,
        ((B.indicator fun x ↦ ENNReal.ofReal (∏ i : Fin k, (1 - q) * β * q ^ (n i)) *
          ENNReal.ofReal (f x)) (fun i ↦ β * q ^ (n i))) := by
    rw [h.2.1, withDensity_apply _ hB_meas, ← lintegral_indicator hB_meas,
      lintegral_prod_fermat hq0 hq1 hβ]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : (fun i ↦ β * q ^ (n i)) ∈ B
    · simp [hn]
    · simp [hn]
  let e : (Fin k → ℕ) ↪ (Fin k → ℕ) :=
    ⟨fun n i ↦ m i + n i, fun n₁ n₂ h ↦ funext fun i ↦ by
      have hi := congrFun h i; dsimp at hi; omega⟩
  have he : ∀ n : Fin k → ℕ, e n = fun i ↦ m i + n i := fun _ ↦ rfl
  have hrange : ∀ n : Fin k → ℕ, n ∉ Set.range e →
      ((B.indicator fun x ↦ ENNReal.ofReal (∏ i : Fin k, (1 - q) * β * q ^ (n i)) *
        ENNReal.ofReal (f x)) (fun i ↦ β * q ^ (n i))) = 0 := by
    intro n hn
    have hnot : ¬ (fun i ↦ β * q ^ (n i)) ∈ B := by
      intro hmem
      apply hn
      refine ⟨fun i ↦ n i - m i, funext fun i ↦ ?_⟩
      have hmi : m i ≤ n i := (grid_mem_Iic_iff hq0 hq1 hβ (m i) (n i)).mp (hmem i trivial)
      change m i + (n i - m i) = n i
      omega
    simp [hnot]
  have hsum_enn : (P.map fun ω i ↦ X i ω) B =
      ∑' n : Fin k → ℕ,
        ENNReal.ofReal ((∏ i : Fin k, (1 - q) * (β * q ^ (m i)) * q ^ (n i)) *
          f (fun i ↦ (β * q ^ (m i)) * q ^ (n i))) := by
    rw [hm_eq, ← Function.Injective.tsum_eq e.injective
      (Function.support_subset_iff.mpr fun n hn ↦ by_contra fun hnot ↦ hn (hrange n hnot))]
    refine tsum_congr fun n ↦ ?_
    have hmem : (fun i ↦ β * q ^ (e n i)) ∈ B := by
      simp only [he, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies,
        grid_mem_Iic_iff hq0 hq1 hβ, B]
      intro i
      exact Nat.le_add_right (m i) (n i)
    have harg : (fun i : Fin k ↦ β * q ^ (e n i)) = fun i ↦ (β * q ^ (m i)) * q ^ (n i) := by
      ext i; rw [he, pow_add]; ring
    have hprod_eq : (∏ i : Fin k, (1 - q) * β * q ^ (e n i)) =
        ∏ i : Fin k, (1 - q) * (β * q ^ (m i)) * q ^ (n i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [he, pow_add]; ring
    have hnn1 : 0 ≤ ∏ i : Fin k, (1 - q) * (β * q ^ (m i)) * q ^ (n i) :=
      Finset.prod_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (mul_nonneg hβ.le (pow_nonneg hq0.le _)))
          (pow_nonneg hq0.le _)
    rw [Set.indicator_of_mem hmem, harg, hprod_eq, ENNReal.ofReal_mul hnn1]
  have hnn : ∀ n : Fin k → ℕ,
      0 ≤ (∏ i : Fin k, (1 - q) * (β * q ^ (m i)) * q ^ (n i)) *
        f (fun i ↦ (β * q ^ (m i)) * q ^ (n i)) := fun n ↦ by
    have hfnn : 0 ≤ f (fun i ↦ (β * q ^ (m i)) * q ^ (n i)) := by
      have heq : (fun i : Fin k ↦ (β * q ^ (m i)) * q ^ (n i)) =
          fun i ↦ β * q ^ (m i + n i) := funext fun i ↦ by rw [pow_add]; ring
      rw [heq]
      exact h.2.2 (fun i ↦ m i + n i)
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (mul_nonneg hβ.le (pow_nonneg hq0.le _)))
        (pow_nonneg hq0.le _)) hfnn
  have hne_top : (∑' n : Fin k → ℕ,
      ENNReal.ofReal ((∏ i : Fin k, (1 - q) * (β * q ^ (m i)) * q ^ (n i)) *
        f (fun i ↦ (β * q ^ (m i)) * q ^ (n i)))) ≠ ∞ := by
    rwa [← hsum_enn]
  have hsumm : Summable fun n : Fin k → ℕ ↦
      (∏ i : Fin k, (1 - q) * (β * q ^ (m i)) * q ^ (n i)) *
        f (fun i ↦ (β * q ^ (m i)) * q ^ (n i)) := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hne_top
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 hB_meas, measureReal_def, hsum_enn,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Probability of a finite multivariate half-open grid box
`∏ i, (β * q ^ (m₁ i), β * q ^ (m₂ i)]` for `m₂ ≤ m₁` (`Vamvakari.tex` Eq. `\label{multdef}`). -/
theorem IsMultivariateQContinuousOn.measureReal_pi_Ioc_grid {q β : ℝ} {k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin k → Ω → ℝ}
    {f : (Fin k → ℝ) → ℝ} (h : IsMultivariateQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) {m₁ m₂ : Fin k → ℕ} (_hm : ∀ i, m₂ i ≤ m₁ i) :
    P.real {ω | ∀ i, β * q ^ (m₁ i) < X i ω ∧ X i ω ≤ β * q ^ (m₂ i)} =
      ∑ n ∈ Fintype.piFinset (fun i ↦ Finset.Ico (m₂ i) (m₁ i)),
        (∏ i : Fin k, (1 - q) * β * q ^ (n i)) * f (fun i ↦ β * q ^ (n i)) := by
  let B : Set (Fin k → ℝ) := Set.univ.pi fun i ↦ Set.Ioc (β * q ^ (m₁ i)) (β * q ^ (m₂ i))
  let F : Finset (Fin k → ℕ) := Fintype.piFinset fun i ↦ Finset.Ico (m₂ i) (m₁ i)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hpre : {ω | ∀ i, β * q ^ (m₁ i) < X i ω ∧ X i ω ≤ β * q ^ (m₂ i)} =
      (fun ω i ↦ X i ω) ⁻¹' B := by
    ext ω; simp [B]
  have hsum_eq : (P.map fun ω i ↦ X i ω) B =
      ∑ n ∈ F, ENNReal.ofReal ((∏ i : Fin k, (1 - q) * β * q ^ (n i)) *
        f (fun i ↦ β * q ^ (n i))) := by
    rw [h.2.1, withDensity_apply _ hB_meas, ← lintegral_indicator hB_meas,
      lintegral_prod_fermat hq0 hq1 hβ, tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : ∀ i, m₂ i ≤ n i ∧ n i < m₁ i := by
        simpa [F, Fintype.mem_piFinset, Finset.mem_Ico] using hn
      have hmem : (fun i ↦ β * q ^ (n i)) ∈ B := fun i _ ↦
        (grid_mem_Ioc_iff hq0 hq1 hβ (n i)).mpr (hn' i)
      have hnn : 0 ≤ ∏ i : Fin k, (1 - q) * β * q ^ (n i) :=
        Finset.prod_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le (n i))
      rw [Set.indicator_of_mem hmem, ENNReal.ofReal_mul hnn]
    · intro n hn
      have hnot : ¬ (fun i ↦ β * q ^ (n i)) ∈ B := fun hmem ↦ hn <| by
        simp only [F, Fintype.mem_piFinset, Finset.mem_Ico]
        intro i
        exact (grid_mem_Ioc_iff hq0 hq1 hβ (n i)).mp (hmem i trivial)
      simp [hnot]
  have hnn : ∀ n : Fin k → ℕ,
      0 ≤ (∏ i : Fin k, (1 - q) * β * q ^ (n i)) * f (fun i ↦ β * q ^ (n i)) := fun n ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le (n i)))
      (h.2.2 n)
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 hB_meas, measureReal_def, hsum_eq,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun n _ ↦ ENNReal.toReal_ofReal (hnn n)

/-- Block marginal $q$-density of a multivariate $q$-density `f` on the trailing `(k - r)`
coordinates indexed by `e : Fin k ≃ Fin r ⊕ Fin m`: sums over the leading `Fin r` Fermat grid
points (`Vamvakari.tex` line 275). -/
noncomputable def multivariateBlockMarginalQDensity (q β : ℝ) {k r m : ℕ}
    (e : Fin k ≃ Fin r ⊕ Fin m) (f : (Fin k → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑' n : Fin r → ℕ,
    (∏ i : Fin r, (1 - q) * β * q ^ (n i)) *
      f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n i)) y (e j))

/-- Unfolding identity for `ProbabilityTheory.multivariateBlockMarginalQDensity`. -/
theorem multivariateBlockMarginalQDensity_def (q β : ℝ) {k r m : ℕ}
    (e : Fin k ≃ Fin r ⊕ Fin m) (f : (Fin k → ℝ) → ℝ) (y : Fin m → ℝ) :
    multivariateBlockMarginalQDensity q β e f y =
      ∑' n : Fin r → ℕ,
        (∏ i : Fin r, (1 - q) * β * q ^ (n i)) *
          f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n i)) y (e j)) :=
  rfl

/-- Conditional $q$-density of the first block `x : Fin r → ℝ` given the second block
`y : Fin m → ℝ` (`Vamvakari.tex` Eq. `\label{multdependqdens}`, repaired with the full $k$-variate
joint density in the numerator): `f(x, y) / g(y)`. -/
noncomputable def multivariateBlockCondQDensity {k r m : ℕ} (e : Fin k ≃ Fin r ⊕ Fin m)
    (f : (Fin k → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ) (x : Fin r → ℝ) (y : Fin m → ℝ) : ℝ :=
  f (fun j ↦ Sum.elim x y (e j)) / g y

/-- Unfolding identity for `ProbabilityTheory.multivariateBlockCondQDensity`. -/
theorem multivariateBlockCondQDensity_def {k r m : ℕ} (e : Fin k ≃ Fin r ⊕ Fin m)
    (f : (Fin k → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ) (x : Fin r → ℝ) (y : Fin m → ℝ) :
    multivariateBlockCondQDensity e f g x y = f (fun j ↦ Sum.elim x y (e j)) / g y := rfl

private lemma block_split_measureReal_grid {q β : ℝ} {k r m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Fin k → Ω → ℝ} {f : (Fin k → ℝ) → ℝ}
    (h : IsMultivariateQContinuousOn q β P X f) (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (e : Fin k ≃ Fin r ⊕ Fin m) (n₂ : Fin m → ℕ) :
    let g := multivariateBlockMarginalQDensity q β e f
    P.real {ω | ∀ j : Fin m,
        q * (β * q ^ (n₂ j)) < X (e.symm (Sum.inr j)) ω ∧
          X (e.symm (Sum.inr j)) ω ≤ β * q ^ (n₂ j)} =
      (∏ j : Fin m, (1 - q) * (β * q ^ (n₂ j))) * g (fun j ↦ β * q ^ (n₂ j)) := by
  intro g
  let S : Fin k → Set ℝ := fun i ↦ match e i with
    | Sum.inl _ => Set.univ
    | Sum.inr j => Set.Ioc (q * (β * q ^ (n₂ j))) (β * q ^ (n₂ j))
  have hS_meas : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi fun i ↦ by
    cases hei : e i <;> simp [S, hei, MeasurableSet.univ, measurableSet_Ioc]
  have hpre : {ω | ∀ j : Fin m,
        q * (β * q ^ (n₂ j)) < X (e.symm (Sum.inr j)) ω ∧
          X (e.symm (Sum.inr j)) ω ≤ β * q ^ (n₂ j)} =
      (fun ω i ↦ X i ω) ⁻¹' (Set.univ.pi S) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hω i
      cases hei : e i with
      | inl _ => simp [S, hei]
      | inr j =>
        have hie : e.symm (Sum.inr j) = i := e.symm_apply_eq.mpr hei.symm
        simpa [S, hei, hie] using hω j
    · intro hω j
      have hωi := hω (e.symm (Sum.inr j))
      simpa [S, e.apply_symm_apply] using hωi
  have _ : IsFiniteMeasure (P.map fun ω i ↦ X i ω) := Measure.isFiniteMeasure_map P _
  have hlt_top : (P.map fun ω i ↦ X i ω) (Set.univ.pi S) ≠ ∞ := measure_ne_top _ _
  let F : (Fin k → ℕ) → ℝ≥0∞ := fun n ↦
    ((Set.univ.pi S).indicator fun x ↦ ENNReal.ofReal (∏ i : Fin k, (1 - q) * β * q ^ (n i)) *
      ENNReal.ofReal (f x)) (fun i ↦ β * q ^ (n i))
  have hm_eq : (P.map fun ω i ↦ X i ω) (Set.univ.pi S) = ∑' n : Fin k → ℕ, F n := by
    rw [h.2.1, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas,
      lintegral_prod_fermat hq0 hq1 hβ]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : (fun i ↦ β * q ^ (n i)) ∈ Set.univ.pi S
    · simp [F, hn]
    · simp [F, hn]
  let inc : (Fin r → ℕ) ↪ (Fin k → ℕ) :=
    ⟨fun n₁ i ↦ Sum.elim n₁ n₂ (e i), fun a b hab ↦ funext fun i ↦ by
      have := congrFun hab (e.symm (Sum.inl i))
      simpa using this⟩
  have hinc : ∀ n₁ i, inc n₁ i = Sum.elim n₁ n₂ (e i) := fun _ _ ↦ rfl
  have hrange : ∀ n : Fin k → ℕ, n ∉ Set.range inc → F n = 0 := by
    intro n hn
    have hnot : ¬ (fun i ↦ β * q ^ (n i)) ∈ Set.univ.pi S := by
      intro hmem
      apply hn
      refine ⟨fun i ↦ n (e.symm (Sum.inl i)), funext fun i ↦ ?_⟩
      cases hei : e i with
      | inl a =>
        have ha : e.symm (Sum.inl a) = i := e.symm_apply_eq.mpr hei.symm
        simp [hinc, hei, ha]
      | inr b =>
        have hi := hmem i trivial
        simp only [S, hei, Set.mem_Ioc] at hi
        have hlt : q ^ (n₂ b + 1) < q ^ (n i) := by
          have h1 : β * q ^ (n₂ b + 1) < β * q ^ (n i) := by
            calc β * q ^ (n₂ b + 1) = q * (β * q ^ (n₂ b)) := by rw [pow_succ']; ring
              _ < β * q ^ (n i) := hi.1
          exact (mul_lt_mul_iff_right₀ hβ).mp (by simpa [mul_comm] using h1)
        have hle : q ^ (n i) ≤ q ^ (n₂ b) := (mul_le_mul_iff_right₀ hβ).mp
          (by simpa [mul_comm] using hi.2)
        have hanti := pow_right_strictAnti₀ hq0 hq1
        have h1 : n i < n₂ b + 1 := hanti.lt_iff_gt.mp hlt
        have h2 : n₂ b ≤ n i := hanti.le_iff_ge.mp hle
        simp only [hinc, hei, Sum.elim_inr]
        omega
    simp [F, hnot]
  have hsum_enn : (P.map fun ω i ↦ X i ω) (Set.univ.pi S) =
      ENNReal.ofReal (∏ j : Fin m, (1 - q) * (β * q ^ (n₂ j))) *
        ∑' n₁ : Fin r → ℕ, ENNReal.ofReal ((∏ i : Fin r, (1 - q) * β * q ^ (n₁ i)) *
          f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i)) (fun i ↦ β * q ^ (n₂ i)) (e j))) := by
    rw [hm_eq, ← Function.Injective.tsum_eq inc.injective
        (Function.support_subset_iff.mpr fun n hn ↦ by_contra fun hnot ↦ hn (hrange n hnot)),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n₁ ↦ ?_
    have hmem : (fun i ↦ β * q ^ (inc n₁ i)) ∈ Set.univ.pi S := fun i _ ↦ by
      cases hei : e i with
      | inl _ => simp [S, hei]
      | inr b =>
        simp only [S, hei, hinc, Sum.elim_inr, Set.mem_Ioc]
        exact ⟨mul_lt_of_lt_one_left (mul_pos hβ (pow_pos hq0 _)) hq1, le_rfl⟩
    have harg : (fun j : Fin k ↦ β * q ^ (inc n₁ j)) =
        fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i)) (fun i ↦ β * q ^ (n₂ i)) (e j) := by
      ext j
      cases hej : e j <;> simp [hinc, hej]
    have hprod_split : (∏ j : Fin k, (1 - q) * β * q ^ (inc n₁ j)) =
        (∏ j : Fin m, (1 - q) * (β * q ^ (n₂ j))) * ∏ i : Fin r, (1 - q) * β * q ^ (n₁ i) := by
      have hpe : (∏ j : Fin k, (1 - q) * β * q ^ (inc n₁ j)) =
          ∏ s : Fin r ⊕ Fin m, Sum.elim (fun i ↦ (1 - q) * β * q ^ (n₁ i))
            (fun j ↦ (1 - q) * (β * q ^ (n₂ j))) s :=
        Fintype.prod_equiv e (fun j ↦ (1 - q) * β * q ^ (inc n₁ j))
          (Sum.elim (fun i ↦ (1 - q) * β * q ^ (n₁ i)) (fun j ↦ (1 - q) * (β * q ^ (n₂ j))))
          (fun j ↦ by cases hej : e j <;> simp [hinc, hej, mul_assoc])
      rw [hpe, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
    have hnn1 : 0 ≤ ∏ j : Fin m, (1 - q) * (β * q ^ (n₂ j)) :=
      Finset.prod_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr hq1.le) (mul_nonneg hβ.le (pow_nonneg hq0.le _))
    have hnn2 : 0 ≤ ∏ i : Fin r, (1 - q) * β * q ^ (n₁ i) :=
      Finset.prod_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le _)
    have hfnn : 0 ≤ f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i))
        (fun i ↦ β * q ^ (n₂ i)) (e j)) := by
      rw [← harg]
      exact h.2.2 (inc n₁)
    simp only [F, Set.indicator_of_mem hmem, harg]
    rw [hprod_split, ENNReal.ofReal_mul hnn1, ENNReal.ofReal_mul hnn2, mul_assoc]
  have hpos_m : 0 < ENNReal.ofReal (∏ j : Fin m, (1 - q) * (β * q ^ (n₂ j))) :=
    ENNReal.ofReal_pos.2 (Finset.prod_pos fun j _ ↦
      mul_pos (sub_pos.mpr hq1) (mul_pos hβ (pow_pos hq0 _)))
  have hsum_ne_top :
      (∑' n₁ : Fin r → ℕ, ENNReal.ofReal ((∏ i : Fin r, (1 - q) * β * q ^ (n₁ i)) *
        f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i)) (fun i ↦ β * q ^ (n₂ i)) (e j)))) ≠ ∞ := by
    intro htop
    rw [hsum_enn, htop, ENNReal.mul_top hpos_m.ne'] at hlt_top
    exact hlt_top rfl
  have hnn : ∀ n₁ : Fin r → ℕ,
      0 ≤ (∏ i : Fin r, (1 - q) * β * q ^ (n₁ i)) *
        f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i)) (fun i ↦ β * q ^ (n₂ i)) (e j)) := fun n₁ ↦ by
    have harg : (fun j : Fin k ↦ β * q ^ (inc n₁ j)) =
        fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i)) (fun i ↦ β * q ^ (n₂ i)) (e j) := by
      ext j; cases hej : e j <;> simp [hinc, hej]
    have hfnn : 0 ≤ f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i))
        (fun i ↦ β * q ^ (n₂ i)) (e j)) := by
      rw [← harg]; exact h.2.2 (inc n₁)
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le _)) hfnn
  have hsumm : Summable fun n₁ : Fin r → ℕ ↦
      (∏ i : Fin r, (1 - q) * β * q ^ (n₁ i)) *
        f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i)) (fun i ↦ β * q ^ (n₂ i)) (e j)) := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hsum_ne_top
  have htsum_eq :
      (∑' n₁ : Fin r → ℕ, ENNReal.ofReal ((∏ i : Fin r, (1 - q) * β * q ^ (n₁ i)) *
        f (fun j ↦ Sum.elim (fun i ↦ β * q ^ (n₁ i)) (fun i ↦ β * q ^ (n₂ i)) (e j)))) =
        ENNReal.ofReal (g (fun j ↦ β * q ^ (n₂ j))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    rfl
  have hnn_m : 0 ≤ ∏ j : Fin m, (1 - q) * (β * q ^ (n₂ j)) :=
    Finset.prod_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr hq1.le) (mul_nonneg hβ.le (pow_nonneg hq0.le _))
  have hg_nn : 0 ≤ g (fun j ↦ β * q ^ (n₂ j)) := by
    dsimp only [g]
    rw [multivariateBlockMarginalQDensity_def]
    exact tsum_nonneg hnn
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 hS_meas, measureReal_def, hsum_enn,
    htsum_eq, ← ENNReal.ofReal_mul hnn_m, ENNReal.toReal_ofReal (mul_nonneg hnn_m hg_nn)]

/-- Block conditional $q$-density ratio identity (`Vamvakari.tex` Eq. `\label{multdependqdens}`):
at grid blocks `x i = β * q ^ (n₁ i)` and `y j = β * q ^ (n₂ j)` with positive marginal
$q$-density `g y ≠ 0`, `multivariateBlockCondQDensity e f g x y` equals the conditional shell
probability divided by `∏ i, (1 - q) * x i`, as well as the ratio of joint and marginal
$q$-densities computed from shell probabilities. -/
theorem IsMultivariateQContinuousOn.multivariateBlockCondQDensity_eq_cond_prob {q β : ℝ}
    {k r m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Fin k → Ω → ℝ} {f : (Fin k → ℝ) → ℝ}
    (h : IsMultivariateQContinuousOn q β P X f) (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (e : Fin k ≃ Fin r ⊕ Fin m) (n₁ : Fin r → ℕ) (n₂ : Fin m → ℕ)
    (hpos : multivariateBlockMarginalQDensity q β e f (fun j ↦ β * q ^ (n₂ j)) ≠ 0) :
    let g := multivariateBlockMarginalQDensity q β e f
    let x : Fin r → ℝ := fun i ↦ β * q ^ (n₁ i)
    let y : Fin m → ℝ := fun j ↦ β * q ^ (n₂ j)
    let Ax : Set Ω := {ω | ∀ i : Fin r, q * x i < X (e.symm (Sum.inl i)) ω ∧
      X (e.symm (Sum.inl i)) ω ≤ x i}
    let By : Set Ω := {ω | ∀ j : Fin m, q * y j < X (e.symm (Sum.inr j)) ω ∧
      X (e.symm (Sum.inr j)) ω ≤ y j}
    multivariateBlockCondQDensity e f g x y =
        (ProbabilityTheory.cond P By).real Ax / (∏ i : Fin r, (1 - q) * x i) ∧
      (ProbabilityTheory.cond P By).real Ax / (∏ i : Fin r, (1 - q) * x i) =
        (P.real (Ax ∩ By) / ((∏ i : Fin r, (1 - q) * x i) * (∏ j : Fin m, (1 - q) * y j))) /
          (P.real By / (∏ j : Fin m, (1 - q) * y j)) ∧
      IsProbabilityMeasure (ProbabilityTheory.cond P By) := by
  intro g x y Ax By
  have hBy_null : NullMeasurableSet By P := by
    have hpre : By = (fun ω i ↦ X i ω) ⁻¹'
        ⋂ j : Fin m, {z : Fin k → ℝ | q * y j < z (e.symm (Sum.inr j)) ∧
          z (e.symm (Sum.inr j)) ≤ y j} := by
      ext ω
      simp [By]
    rw [hpre]
    refine h.1.nullMeasurableSet_preimage (MeasurableSet.iInter fun j ↦ ?_)
    have hset : {z : Fin k → ℝ | q * y j < z (e.symm (Sum.inr j)) ∧
        z (e.symm (Sum.inr j)) ≤ y j} =
        (fun z : Fin k → ℝ ↦ z (e.symm (Sum.inr j))) ⁻¹' Set.Ioc (q * y j) (y j) := by
      ext z; simp
    rw [hset]
    exact (measurable_pi_apply _) measurableSet_Ioc
  have hBy_real : P.real By = (∏ j : Fin m, (1 - q) * y j) * g y :=
    block_split_measureReal_grid h hq0 hq1 hβ e n₂
  let n : Fin k → ℕ := fun l ↦ Sum.elim n₁ n₂ (e l)
  have hAxBy_eq : Ax ∩ By =
      {ω | ∀ l : Fin k, q * (β * q ^ (n l)) < X l ω ∧ X l ω ≤ β * q ^ (n l)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Ax, By, x, y, n]
    constructor
    · rintro ⟨h1, h2⟩ l
      cases hel : e l with
      | inl i =>
        have hle : e.symm (Sum.inl i) = l := e.symm_apply_eq.mpr hel.symm
        simpa [hle] using h1 i
      | inr j =>
        have hle : e.symm (Sum.inr j) = l := e.symm_apply_eq.mpr hel.symm
        simpa [hle] using h2 j
    · intro hω
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · simpa [e.apply_symm_apply] using hω (e.symm (Sum.inl i))
      · simpa [e.apply_symm_apply] using hω (e.symm (Sum.inr j))
  have hprod_split : (∏ l : Fin k, (1 - q) * (β * q ^ (n l))) =
      (∏ i : Fin r, (1 - q) * x i) * ∏ j : Fin m, (1 - q) * y j := by
    have hpe : (∏ l : Fin k, (1 - q) * (β * q ^ (n l))) =
        ∏ s : Fin r ⊕ Fin m, Sum.elim (fun i ↦ (1 - q) * x i) (fun j ↦ (1 - q) * y j) s :=
      Fintype.prod_equiv e (fun l ↦ (1 - q) * (β * q ^ (n l)))
        (Sum.elim (fun i ↦ (1 - q) * x i) (fun j ↦ (1 - q) * y j))
        (fun l ↦ by cases hel : e l <;> simp [n, hel, x, y])
    rw [hpe, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  have hf_eq : (fun l : Fin k ↦ β * q ^ (n l)) = fun l ↦ Sum.elim x y (e l) := by
    ext l; cases hel : e l <;> simp [n, hel, x, y]
  have hAxBy_real : P.real (Ax ∩ By) =
      (∏ i : Fin r, (1 - q) * x i) * (∏ j : Fin m, (1 - q) * y j) *
        f (fun l ↦ Sum.elim x y (e l)) := by
    rw [hAxBy_eq, h.measureReal_Ioc_q_mul_grid hq0 hq1 hβ n, hprod_split, hf_eq]
  have hcond_real : (ProbabilityTheory.cond P By).real Ax = P.real (Ax ∩ By) / P.real By := by
    rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hBy_null, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, div_eq_mul_inv, mul_comm]
  have hprod_x_ne : (∏ i : Fin r, (1 - q) * x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦
      mul_ne_zero (sub_ne_zero.mpr hq1.ne') (mul_pos hβ (pow_pos hq0 _)).ne'
  have hprod_y_ne : (∏ j : Fin m, (1 - q) * y j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦
      mul_ne_zero (sub_ne_zero.mpr hq1.ne') (mul_pos hβ (pow_pos hq0 _)).ne'
  have hPBy_ne : P By ≠ 0 := by
    intro h0
    have h0' : P.real By = 0 := by simp [measureReal_def, h0]
    rw [hBy_real] at h0'
    exact hpos ((mul_eq_zero.mp h0').resolve_left hprod_y_ne)
  have h1 := hcond_real
  rw [hAxBy_real, hBy_real] at h1
  refine ⟨?_, ?_, cond_isProbabilityMeasure hPBy_ne⟩
  · rw [multivariateBlockCondQDensity_def, h1]
    field_simp [hprod_x_ne, hprod_y_ne, hpos]
  · rw [h1, hAxBy_real, hBy_real]
    field_simp [hprod_x_ne, hprod_y_ne, hpos]

end MultivariateQContinuous

/-! ### Unconditional order-statistic event partitions and $q$-ordered chambers -/

section OrderStatisticEvents

/-- The $k$-th order statistic `TauCeti.orderStatistic` satisfies `X_{(k)} ≤ y` iff there is a
subset `S` of `Fin ν` of cardinality at least `k + 1` on which `X i ≤ y` and on whose complement
`y < X i` (`Vamvakari.tex` Eq. `\label{general1}`). -/
theorem orderStatistic_le_iff_exists_finset {ν : ℕ} (k : Fin ν) (x : Fin ν → ℝ) (y : ℝ) :
    TauCeti.orderStatistic k x ≤ y ↔
      ∃ S : Finset (Fin ν), (k : ℕ) + 1 ≤ S.card ∧ (∀ i ∈ S, x i ≤ y) ∧ ∀ i ∈ Sᶜ, y < x i := by
  rw [TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le]
  constructor
  · intro hcard
    refine ⟨Finset.univ.filter (fun i ↦ x i ≤ y), hcard, ?_, ?_⟩
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      exact hi
  · rintro ⟨S, hcard, hle, hgt⟩
    have hsub : S ⊆ Finset.univ.filter (fun i ↦ x i ≤ y) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle i hi⟩
    have hsup : Finset.univ.filter (fun i ↦ x i ≤ y) ⊆ S := fun i hi ↦ by
      by_contra hnot
      exact (hgt i (Finset.mem_compl.mpr hnot)).not_ge (Finset.mem_filter.mp hi).2
    have heq : Finset.univ.filter (fun i ↦ x i ≤ y) = S := Finset.Subset.antisymm hsup hsub
    rwa [heq]

/-- Event-partition decomposition for `P(X_{(k)} ≤ y)` over subsets of size at least `k + 1`
(0-based index `k : Fin ν`, corresponding to `(k + 1)`-st order statistic in `\label{general1}`). -/
theorem measureReal_orderStatistic_le {ν : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Fin ν → Ω → ℝ} (hY : ∀ i : Fin ν, Measurable (Y i))
    (k : Fin ν) (y : ℝ) :
    P.real {ω | TauCeti.orderStatistic k (fun i ↦ Y i ω) ≤ y} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin ν))).filter (fun S ↦ (k : ℕ) + 1 ≤ S.card),
        P.real {ω | (∀ i ∈ S, Y i ω ≤ y) ∧ ∀ i ∈ Sᶜ, y < Y i ω} := by
  classical
  let E : Finset (Fin ν) → Set Ω := fun S ↦ {ω | (∀ i ∈ S, Y i ω ≤ y) ∧ ∀ i ∈ Sᶜ, y < Y i ω}
  let F : Finset (Finset (Fin ν)) :=
    (Finset.univ : Finset (Finset (Fin ν))).filter fun S ↦ (k : ℕ) + 1 ≤ S.card
  have hcov : {ω | TauCeti.orderStatistic k (fun i ↦ Y i ω) ≤ y} = ⋃ S ∈ F, E S := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderStatistic_le_iff_exists_finset, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, F, E]
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset (Fin ν))) E := by
    intro S₁ _ S₂ _ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    ext i
    constructor
    · intro hi
      by_contra hnot
      exact (h₂.2 i (Finset.mem_compl.mpr hnot)).not_ge (h₁.1 i hi)
    · intro hi
      by_contra hnot
      exact (h₁.2 i (Finset.mem_compl.mpr hnot)).not_ge (h₂.1 i hi)
  have hmeas : ∀ S ∈ F, MeasurableSet (E S) := fun S _ ↦ by
    have hES : E S = (⋂ i ∈ S, {ω | Y i ω ≤ y}) ∩ (⋂ i ∈ Sᶜ, {ω | y < Y i ω}) := by
      ext ω; simp [E]
    rw [hES]
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ (hY i) measurableSet_Iic
    · exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ (hY i) measurableSet_Ioi
  rw [hcov, measureReal_biUnion_finset hdisj hmeas]

/-- Maximum order-statistic cumulative characterization: for `0 < ν`,
`X_{(ν-1)} ≤ y` iff `∀ i, X_i ≤ y`. -/
theorem orderStatistic_last_le_iff {ν : ℕ} (x : Fin (ν + 1) → ℝ) (y : ℝ) :
    TauCeti.orderStatistic (Fin.last ν) x ≤ y ↔ ∀ i : Fin (ν + 1), x i ≤ y := by
  rw [TauCeti.orderStatistic_last, Finset.sup'_le_iff]
  simp

/-- Minimum order-statistic complement identity: for `0 < ν`,
`P(X_{(0)} ≤ y) = 1 - P(∀ i, y < X_i)` under any probability measure `P`. -/
theorem measureReal_orderStatistic_zero_le {ν : ℕ} [NeZero ν] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin ν → Ω → ℝ}
    (hY : ∀ i : Fin ν, Measurable (Y i)) (y : ℝ) :
    P.real {ω | TauCeti.orderStatistic 0 (fun i ↦ Y i ω) ≤ y} =
      1 - P.real {ω | ∀ i : Fin ν, y < Y i ω} := by
  have hcompl : {ω | ∀ i : Fin ν, y < Y i ω} =
      {ω | TauCeti.orderStatistic 0 (fun i ↦ Y i ω) ≤ y}ᶜ := by
    ext ω
    simp [TauCeti.orderStatistic_zero]
  have hmeas : MeasurableSet {ω | TauCeti.orderStatistic 0 (fun i ↦ Y i ω) ≤ y} := by
    have hcomp : Measurable fun ω ↦ TauCeti.orderStatistic 0 (fun i ↦ Y i ω) :=
      (TauCeti.measurable_orderStatistic 0).comp (measurable_pi_iff.mpr hY)
    exact hcomp measurableSet_Iic
  have hsum := measureReal_add_measureReal_compl hmeas (μ := P)
  rw [probReal_univ] at hsum
  rw [hcompl]
  linarith

/-- Joint `(X_{(k)}, X_{(r)})` partition characterization: for `k < r` in
`Fin ν` and `y ≤ z`, `X_{(k)} ≤ y ∧ X_{(r)} ≤ z` iff there exist disjoint subsets `S, T` of
`Fin ν` with `k + 1 ≤ S.card` and `r + 1 ≤ S.card + T.card` such that `X ≤ y` on `S`,
`y < X ≤ z` on `T`, and `z < X` on `(S ∪ T)ᶜ`. -/
theorem orderStatistic_pair_le_iff {ν : ℕ} {k r : Fin ν} (_hkr : k < r) (x : Fin ν → ℝ)
    {y z : ℝ} (hyz : y ≤ z) :
    (TauCeti.orderStatistic k x ≤ y ∧ TauCeti.orderStatistic r x ≤ z) ↔
      ∃ S T : Finset (Fin ν), Disjoint S T ∧ (k : ℕ) + 1 ≤ S.card ∧
        (r : ℕ) + 1 ≤ S.card + T.card ∧ (∀ i ∈ S, x i ≤ y) ∧
        (∀ i ∈ T, y < x i ∧ x i ≤ z) ∧ ∀ i ∈ (S ∪ T)ᶜ, z < x i := by
  rw [TauCeti.orderStatistic_le_iff, TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le,
    Nat.lt_iff_add_one_le]
  constructor
  · rintro ⟨hk, hr⟩
    let S : Finset (Fin ν) := Finset.univ.filter fun i ↦ x i ≤ y
    let T : Finset (Fin ν) := Finset.univ.filter fun i ↦ y < x i ∧ x i ≤ z
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro i hiS hiT
      exact (Finset.mem_filter.mp hiT).2.1.not_ge (Finset.mem_filter.mp hiS).2
    have hunion : S ∪ T = Finset.univ.filter fun i ↦ x i ≤ z := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, T]
      constructor
      · rintro (h1 | ⟨_, h2⟩)
        · exact h1.trans hyz
        · exact h2
      · intro hxz
        by_cases hxy : x i ≤ y
        · exact Or.inl hxy
        · exact Or.inr ⟨not_le.mp hxy, hxz⟩
    have hcard : S.card + T.card = (Finset.univ.filter fun i ↦ x i ≤ z).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    refine ⟨S, T, hdisj, hk, hcard ▸ hr, fun i hi ↦ (Finset.mem_filter.mp hi).2,
      fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ ?_⟩
    simp only [Finset.mem_compl, hunion, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hi
    exact hi
  · rintro ⟨S, T, hdisj, hk, hr, hS, hT, _⟩
    have h1 : S ⊆ Finset.univ.filter fun i ↦ x i ≤ y := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS i hi⟩
    have h2 : S ∪ T ⊆ Finset.univ.filter fun i ↦ x i ≤ z := fun i hi ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hiS | hiT
      · exact (hS i hiS).trans hyz
      · exact (hT i hiT).2
    refine ⟨hk.trans (Finset.card_le_card h1), ?_⟩
    rw [← Finset.card_union_of_disjoint hdisj] at hr
    exact hr.trans (Finset.card_le_card h2)

/-- Joint `(X_{(0)}, X_{(ν-1)})` difference identity: for `0 < ν`,
`P(X_{(0)} ≤ y, X_{(ν-1)} ≤ z) = P(∀ i, X_i ≤ z) - P(∀ i, y < X_i ∧ X_i ≤ z)`. -/
theorem orderStatistic_pair_le_eq_max_sub {ν : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Fin (ν + 1) → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (y z : ℝ) :
    P.real {ω | TauCeti.orderStatistic 0 (fun i ↦ Y i ω) ≤ y ∧
        TauCeti.orderStatistic (Fin.last ν) (fun i ↦ Y i ω) ≤ z} =
      P.real {ω | ∀ i, Y i ω ≤ z} - P.real {ω | ∀ i, y < Y i ω ∧ Y i ω ≤ z} := by
  let A : Set Ω := {ω | ∀ i, Y i ω ≤ z}
  let B : Set Ω := {ω | ∀ i, y < Y i ω ∧ Y i ω ≤ z}
  have hsub : B ⊆ A := fun ω hω i ↦ (hω i).2
  have hB_meas : MeasurableSet B := by
    have hB_eq : B = ⋂ i, {ω | y < Y i ω ∧ Y i ω ≤ z} := by ext ω; simp [B]
    rw [hB_eq]
    exact MeasurableSet.iInter fun i ↦ (hY i) measurableSet_Ioc
  have hdiff : {ω | TauCeti.orderStatistic 0 (fun i ↦ Y i ω) ≤ y ∧
      TauCeti.orderStatistic (Fin.last ν) (fun i ↦ Y i ω) ≤ z} = A \ B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, TauCeti.orderStatistic_zero, Finset.inf'_le_iff,
      Finset.mem_univ, true_and, orderStatistic_last_le_iff, A, B]
    constructor
    · rintro ⟨⟨i, hi⟩, hmax⟩
      exact ⟨hmax, fun hall ↦ (hall i).1.not_ge hi⟩
    · rintro ⟨hmax, hnot⟩
      refine ⟨?_, hmax⟩
      by_contra hall
      push Not at hall
      exact hnot fun i ↦ ⟨hall i, hmax i⟩
  rw [hdiff, measureReal_sdiff hsub hB_meas]

/-- The strictly $q$-ordered chamber in `(0, β)^ν` (`\label{qordered}`, line 966):
`0 < y 0 < q * y 1 < y 1 < ... < q * y (ν - 1) < y (ν - 1) < β`. -/
def qorderedSet (q β : ℝ) (ν : ℕ) : Set (Fin ν → ℝ) :=
  {y : Fin ν → ℝ | (∀ i : Fin ν, 0 < y i ∧ y i < β) ∧
    ∀ (i : Fin ν) (hi : i.1 + 1 < ν), y i < q * y ⟨i.1 + 1, hi⟩}

/-- Unfolding identity for `Papers.arxiv_2311_12634.qorderedSet`. -/
theorem qorderedSet_def (q β : ℝ) (ν : ℕ) :
    qorderedSet q β ν =
      {y : Fin ν → ℝ | (∀ i : Fin ν, 0 < y i ∧ y i < β) ∧
        ∀ (i : Fin ν) (hi : i.1 + 1 < ν), y i < q * y ⟨i.1 + 1, hi⟩} := rfl

/-- The grid-closed $q$-ordered chamber in `(0, β]^ν` (`\label{qordered}`, line 420):
`0 < y 0 ≤ q * y 1 < y 1 ≤ ... ≤ q * y (ν - 1) < y (ν - 1) ≤ β`, which includes the actual
grid tuples `(β * q ^ (n i))` with `StrictAnti n` even when `n (ν - 1) = 0` or `n` has
consecutive indices `n i = n (i + 1) + 1`. -/
def qorderedClosedSet (q β : ℝ) (ν : ℕ) : Set (Fin ν → ℝ) :=
  {y : Fin ν → ℝ | (∀ i : Fin ν, 0 < y i ∧ y i ≤ β) ∧
    ∀ (i : Fin ν) (hi : i.1 + 1 < ν), y i ≤ q * y ⟨i.1 + 1, hi⟩}

/-- Unfolding identity for `Papers.arxiv_2311_12634.qorderedClosedSet`. -/
theorem qorderedClosedSet_def (q β : ℝ) (ν : ℕ) :
    qorderedClosedSet q β ν =
      {y : Fin ν → ℝ | (∀ i : Fin ν, 0 < y i ∧ y i ≤ β) ∧
        ∀ (i : Fin ν) (hi : i.1 + 1 < ν), y i ≤ q * y ⟨i.1 + 1, hi⟩} := rfl

/-- Inclusion `qorderedSet q β ν ⊆ qorderedClosedSet q β ν`. -/
theorem qorderedSet_subset_qorderedClosedSet (q β : ℝ) (ν : ℕ) :
    qorderedSet q β ν ⊆ qorderedClosedSet q β ν := fun _ hy ↦
  ⟨fun i ↦ ⟨(hy.1 i).1, (hy.1 i).2.le⟩, fun i hi ↦ (hy.2 i hi).le⟩

/-- Every grid tuple `fun i ↦ β * q ^ (n i)` with `StrictAnti n` lies in `qorderedClosedSet q β ν`
for `0 < q < 1` and `0 < β`. -/
theorem grid_mem_qorderedClosedSet {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) {ν : ℕ}
    {n : Fin ν → ℕ} (hn : StrictAnti n) :
    (fun i : Fin ν ↦ β * q ^ (n i)) ∈ qorderedClosedSet q β ν := by
  refine ⟨fun i ↦ ⟨mul_pos hβ (pow_pos hq0 _),
      mul_le_of_le_one_right hβ.le (pow_le_one₀ hq0.le hq1.le)⟩, fun i hi ↦ ?_⟩
  have hlt : n ⟨i.1 + 1, hi⟩ < n i := hn (by exact Nat.lt_succ_self i.1)
  have hle : n ⟨i.1 + 1, hi⟩ + 1 ≤ n i := hlt
  calc β * q ^ (n i) ≤ β * q ^ (n ⟨i.1 + 1, hi⟩ + 1) :=
        mul_le_mul_of_nonneg_left ((pow_right_strictAnti₀ hq0 hq1).antitone hle) hβ.le
    _ = q * (β * q ^ (n ⟨i.1 + 1, hi⟩)) := by rw [pow_succ']; ring

/-- Measurability of `qorderedClosedSet`. -/
theorem measurableSet_qorderedClosedSet (q β : ℝ) (ν : ℕ) :
    MeasurableSet (qorderedClosedSet q β ν) := by
  have h_eq : qorderedClosedSet q β ν =
      (⋂ i : Fin ν, {y : Fin ν → ℝ | 0 < y i ∧ y i ≤ β}) ∩
        (⋂ i : Fin ν, ⋂ hi : i.1 + 1 < ν, {y : Fin ν → ℝ | y i ≤ q * y ⟨i.1 + 1, hi⟩}) := by
    ext y; simp [qorderedClosedSet_def]
  rw [h_eq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ ?_
    exact (measurable_pi_apply i) measurableSet_Ioc
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
    exact measurableSet_le (measurable_pi_apply i)
      (measurable_const.mul (measurable_pi_apply (⟨i.1 + 1, hi⟩ : Fin ν)))

/-- Measurability of `qorderedSet`. -/
theorem measurableSet_qorderedSet (q β : ℝ) (ν : ℕ) : MeasurableSet (qorderedSet q β ν) := by
  have h_eq : qorderedSet q β ν =
      (⋂ i : Fin ν, {y : Fin ν → ℝ | 0 < y i ∧ y i < β}) ∩
        (⋂ i : Fin ν, ⋂ hi : i.1 + 1 < ν, {y : Fin ν → ℝ | y i < q * y ⟨i.1 + 1, hi⟩}) := by
    ext y; simp [qorderedSet_def]
  rw [h_eq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ ?_
    exact (measurable_pi_apply i) measurableSet_Ioo
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
    exact measurableSet_lt (measurable_pi_apply i)
      (measurable_const.mul (measurable_pi_apply (⟨i.1 + 1, hi⟩ : Fin ν)))

private lemma step_lt_q_mul_of_mem_qorderedClosedSet {q β : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    {ν : ℕ} {y : Fin ν → ℝ} (hy : y ∈ qorderedClosedSet q β ν) {i j : Fin ν} (hij : i < j) :
    y i ≤ q * y j := by
  have hk : ∀ d : ℕ, ∀ (hd : i.1 + 1 + d < ν),
      y i ≤ q * y ⟨i.1 + 1 + d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact hy.2 i hd
    | succ d ih =>
      intro hd
      have hprev : y i ≤ q * y ⟨i.1 + 1 + d, by omega⟩ := ih (by omega)
      have hmid : q * y ⟨i.1 + 1 + d, by omega⟩ ≤ y ⟨i.1 + 1 + d, by omega⟩ :=
        (mul_lt_of_lt_one_left (hy.1 _).1 hq1).le
      have hnext : y ⟨i.1 + 1 + d, by omega⟩ ≤ q * y ⟨i.1 + 1 + (d + 1), hd⟩ :=
        hy.2 ⟨i.1 + 1 + d, by omega⟩ hd
      exact hprev.trans (hmid.trans hnext)
  have hdiff : i.1 + 1 + (j.1 - (i.1 + 1)) = j.1 := by omega
  have hres := hk (j.1 - (i.1 + 1)) (by omega)
  rwa [show (⟨i.1 + 1 + (j.1 - (i.1 + 1)), by omega⟩ : Fin ν) = j from Fin.ext hdiff] at hres

private lemma strictly_mono_of_mem_qorderedClosedSet {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ν : ℕ} {y : Fin ν → ℝ} (hy : y ∈ qorderedClosedSet q β ν) : StrictMono y := by
  intro i j hij
  exact (step_lt_q_mul_of_mem_qorderedClosedSet hq0 hq1 hy hij).trans_lt
    (mul_lt_of_lt_one_left (hy.1 j).1 hq1)

/-- On the grid-closed $q$-ordered chamber `qorderedClosedSet`, any box `∏ i, (q * y i, y i]`
forces all entries `x_i` to be pairwise distinct and therefore partitions across permutations
`Equiv.Perm (Fin ν)`. -/
theorem orderStatistic_qOrderedClosed_chamber_eq_biUnion {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ν : ℕ} {y : Fin ν → ℝ} (hy : y ∈ qorderedClosedSet q β ν) :
    {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < TauCeti.orderStatistic i x ∧
        TauCeti.orderStatistic i x ≤ y i} =
      ⋃ σ : Equiv.Perm (Fin ν),
        {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < x (σ i) ∧ x (σ i) ≤ y i} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hx
    refine ⟨Tuple.sort x, fun i ↦ ?_⟩
    simpa [TauCeti.orderStatistic_def] using hx i
  · rintro ⟨σ, hσ⟩
    have hcomp_mono : Monotone (x ∘ σ) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hi_le : x (σ i) ≤ y i := (hσ i).2
        have hj_gt : q * y j < x (σ j) := (hσ j).1
        have hyij : y i ≤ q * y j :=
          step_lt_q_mul_of_mem_qorderedClosedSet hq0 hq1 hy hlt
        exact (hi_le.trans hyij).trans hj_gt.le
    have hsort : x ∘ Tuple.sort x = x ∘ σ :=
      Tuple.unique_monotone (Tuple.monotone_sort x) hcomp_mono
    intro i
    have heq : TauCeti.orderStatistic i x = x (σ i) := by
      rw [TauCeti.orderStatistic_def]
      exact congrFun hsort i
    rw [heq]
    exact hσ i

/-- Specialization of `orderStatistic_qOrderedClosed_chamber_eq_biUnion` to `qorderedSet`. -/
theorem orderStatistic_qOrdered_chamber_eq_biUnion {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ν : ℕ}
    {y : Fin ν → ℝ} (hy : y ∈ qorderedSet q β ν) :
    {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < TauCeti.orderStatistic i x ∧
        TauCeti.orderStatistic i x ≤ y i} =
      ⋃ σ : Equiv.Perm (Fin ν),
        {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < x (σ i) ∧ x (σ i) ≤ y i} :=
  orderStatistic_qOrderedClosed_chamber_eq_biUnion hq0 hq1
    (qorderedSet_subset_qorderedClosedSet q β ν hy)

/-- Permutation-chamber pairwise disjointness on `qorderedClosedSet`: distinct permutations give
disjoint grid boxes `∏ i, (q * y i, y i]` whenever `y ∈ qorderedClosedSet q β ν`. -/
theorem qOrderedClosed_chamber_pairwise_disjoint {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ν : ℕ}
    {y : Fin ν → ℝ} (hy : y ∈ qorderedClosedSet q β ν) :
    Pairwise fun σ τ : Equiv.Perm (Fin ν) ↦
      Disjoint {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < x (σ i) ∧ x (σ i) ≤ y i}
        {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < x (τ i) ∧ x (τ i) ≤ y i} := by
  intro σ τ hne
  rw [Set.disjoint_left]
  intro x hxσ hxτ
  apply hne
  have hbox_disj : ∀ i j : Fin ν, i < j →
      Disjoint (Set.Ioc (q * y i) (y i)) (Set.Ioc (q * y j) (y j)) := fun i j hij ↦ by
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hyij : y i ≤ q * y j := step_lt_q_mul_of_mem_qorderedClosedSet hq0 hq1 hy hij
    exact (hzi.2.trans hyij).not_gt hzj.1
  refine Equiv.ext fun k ↦ ?_
  by_contra hk
  have hk_ne : k ≠ τ.symm (σ k) := fun h ↦ by
    apply hk
    have := congrArg τ h
    exact (Equiv.apply_symm_apply τ (σ k)).symm.trans this.symm
  have hlt_symm : k < τ.symm (σ k) ∨ τ.symm (σ k) < k := lt_or_gt_of_ne hk_ne
  have hmem : x (σ k) ∈ Set.Ioc (q * y k) (y k) ∩ Set.Ioc (q * y (τ.symm (σ k)))
      (y (τ.symm (σ k))) := ⟨hxσ k, by simpa using hxτ (τ.symm (σ k))⟩
  rcases hlt_symm with h1 | h2
  · exact Set.disjoint_left.mp (hbox_disj _ _ h1) hmem.1 hmem.2
  · exact Set.disjoint_left.mp (hbox_disj _ _ h2) hmem.2 hmem.1

/-- Permutation-chamber pairwise disjointness on `qorderedSet`. -/
theorem qOrdered_chamber_pairwise_disjoint {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ν : ℕ}
    {y : Fin ν → ℝ} (hy : y ∈ qorderedSet q β ν) :
    Pairwise fun σ τ : Equiv.Perm (Fin ν) ↦
      Disjoint {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < x (σ i) ∧ x (σ i) ≤ y i}
        {x : Fin ν → ℝ | ∀ i : Fin ν, q * y i < x (τ i) ∧ x (τ i) ≤ y i} :=
  qOrderedClosed_chamber_pairwise_disjoint hq0 hq1 (qorderedSet_subset_qorderedClosedSet q β ν hy)

end OrderStatisticEvents

/-! ### Proposition `\label{jointdensityorder}`: joint $q$-density of $q$-ordered statistics -/

section JointDensityOrder

/-- The ordered vector of $q$-order statistics `(Y_{(0)}, ..., Y_{(ν-1)})` defined directly
via `TauCeti.orderStatistic`. -/
noncomputable def orderStatisticVector {ν : ℕ} {Ω : Type*} (Y : Fin ν → Ω → ℝ) :
    Fin ν → Ω → ℝ :=
  fun k ω ↦ TauCeti.orderStatistic k (fun i ↦ Y i ω)

/-- Unfolding identity for `Papers.arxiv_2311_12634.orderStatisticVector`. -/
theorem orderStatisticVector_def {ν : ℕ} {Ω : Type*} (Y : Fin ν → Ω → ℝ) (k : Fin ν) (ω : Ω) :
    orderStatisticVector Y k ω = TauCeti.orderStatistic k (fun i ↦ Y i ω) := rfl

/-- Proposition `\label{jointdensityorder}`: joint $q$-density of the $q$-ordered vector
`orderStatisticVector Y` on the $q$-ordered chamber `qorderedClosedSet q β ν`, summing
`f ∘ (y ∘ σ⁻¹)` over all permutations `σ : Equiv.Perm (Fin ν)` (which agrees with the chain-rule
factorization `f_{Y_{i_ν}}(y_{(ν)}) ∏_{j} f_{Y_{i_j}|...}(y_{(j)}|...)` wherever all marginal
densities are positive). Outside `qorderedClosedSet q β ν`, it evaluates to `0`. -/
noncomputable def orderStatisticJointQDensity (q β : ℝ) {ν : ℕ} (f : (Fin ν → ℝ) → ℝ)
    (y : Fin ν → ℝ) : ℝ := by
  classical
  exact if y ∈ qorderedClosedSet q β ν then
    ∑ σ : Equiv.Perm (Fin ν), f (fun i ↦ y (σ⁻¹ i))
  else 0

/-- Unfolding identity for `Papers.arxiv_2311_12634.orderStatisticJointQDensity` inside
`qorderedClosedSet`. -/
theorem orderStatisticJointQDensity_of_mem {q β : ℝ} {ν : ℕ} (f : (Fin ν → ℝ) → ℝ)
    {y : Fin ν → ℝ} (hy : y ∈ qorderedClosedSet q β ν) :
    orderStatisticJointQDensity q β f y =
      ∑ σ : Equiv.Perm (Fin ν), f (fun i ↦ y (σ⁻¹ i)) := by
  classical
  simp [orderStatisticJointQDensity, hy]

/-- Evaluation of `Papers.arxiv_2311_12634.orderStatisticJointQDensity` outside
`qorderedClosedSet`. -/
theorem orderStatisticJointQDensity_of_notMem {q β : ℝ} {ν : ℕ} (f : (Fin ν → ℝ) → ℝ)
    {y : Fin ν → ℝ} (hy : y ∉ qorderedClosedSet q β ν) :
    orderStatisticJointQDensity q β f y = 0 := by
  classical
  simp [orderStatisticJointQDensity, hy]

private lemma prod_q_mul_perm_eq {q β : ℝ} {ν : ℕ} (n : Fin ν → ℕ) (σ : Equiv.Perm (Fin ν)) :
    (∏ i : Fin ν, (1 - q) * (β * q ^ (n (σ⁻¹ i)))) =
      ∏ i : Fin ν, (1 - q) * (β * q ^ (n i)) :=
  Fintype.prod_equiv σ⁻¹ _ _ fun _ ↦ rfl

private lemma strictly_anti_of_grid_mem_qorderedClosedSet {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : 0 < β) {ν : ℕ} {n : Fin ν → ℕ}
    (hn : (fun i ↦ β * q ^ (n i)) ∈ qorderedClosedSet q β ν) : StrictAnti n := by
  have hmono := strictly_mono_of_mem_qorderedClosedSet hq0 hq1 hn
  intro i j hij
  exact (grid_strictAnti' hq0 hq1 hβ).lt_iff_gt.mp (hmono hij)

/-- Joint $q$-density ratio identity for `orderStatisticVector Y` at
every $q$-ordered grid tuple `y i = β * q ^ (n i)` in `qorderedClosedSet q β ν`:
`P(∀ i, q y_i < Y_{(i)} ≤ y_i) / ∏ i, ((1 - q) * y_i) = ∑ σ, f (y ∘ σ⁻¹)`. -/
theorem IsMultivariateQContinuousOn.orderStatisticVector_density_eq {q β : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ} {f : (Fin ν → ℝ) → ℝ}
    (hY : IsMultivariateQContinuousOn q β P Y f) (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {n : Fin ν → ℕ} (hn : (fun i ↦ β * q ^ (n i)) ∈ qorderedClosedSet q β ν) :
    let y : Fin ν → ℝ := fun i ↦ β * q ^ (n i)
    P.real {ω | ∀ i : Fin ν, q * y i < orderStatisticVector Y i ω ∧
        orderStatisticVector Y i ω ≤ y i} /
      (∏ i : Fin ν, (1 - q) * y i) = orderStatisticJointQDensity q β f y := by
  intro y
  have hevent : {ω | ∀ i : Fin ν, q * y i < orderStatisticVector Y i ω ∧
        orderStatisticVector Y i ω ≤ y i} =
      ⋃ σ : Equiv.Perm (Fin ν), {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderStatisticVector_def, Set.mem_iUnion]
    have hch := orderStatistic_qOrderedClosed_chamber_eq_biUnion hq0 hq1 hn
    have heq : (fun i ↦ Y i ω) ∈ {x : Fin ν → ℝ | ∀ i, q * y i < TauCeti.orderStatistic i x ∧
        TauCeti.orderStatistic i x ≤ y i} ↔
        (fun i ↦ Y i ω) ∈ ⋃ σ : Equiv.Perm (Fin ν),
          {x : Fin ν → ℝ | ∀ i, q * y i < x (σ i) ∧ x (σ i) ≤ y i} := by
      rw [hch]
    simpa [Set.mem_iUnion] using heq
  have hdisj : Pairwise fun σ τ : Equiv.Perm (Fin ν) ↦
      Disjoint {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i}
        {ω | ∀ i : Fin ν, q * y i < Y (τ i) ω ∧ Y (τ i) ω ≤ y i} := by
    intro σ τ hστ
    rw [Set.disjoint_left]
    intro ω hσ hτ
    have h1 : (fun i ↦ Y i ω) ∈
        {x : Fin ν → ℝ | ∀ i, q * y i < x (σ i) ∧ x (σ i) ≤ y i} := hσ
    have h2 : (fun i ↦ Y i ω) ∈
        {x : Fin ν → ℝ | ∀ i, q * y i < x (τ i) ∧ x (τ i) ≤ y i} := hτ
    exact Set.disjoint_left.mp (qOrderedClosed_chamber_pairwise_disjoint hq0 hq1 hn hστ) h1 h2
  have hdisj' : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin ν))))
      (fun σ : Equiv.Perm (Fin ν) ↦ {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i}) :=
    fun σ _ τ _ hστ ↦ hdisj hστ
  have hnull : ∀ σ : Equiv.Perm (Fin ν),
      NullMeasurableSet {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i} P := by
    intro σ
    have hpre : {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i} =
        (fun ω i ↦ Y i ω) ⁻¹' ⋂ i : Fin ν, {x : Fin ν → ℝ | q * y i < x (σ i) ∧ x (σ i) ≤ y i} := by
      ext ω; simp
    rw [hpre]
    refine hY.1.nullMeasurableSet_preimage (MeasurableSet.iInter fun i ↦ ?_)
    have hset : {x : Fin ν → ℝ | q * y i < x (σ i) ∧ x (σ i) ≤ y i} =
        (fun x : Fin ν → ℝ ↦ x (σ i)) ⁻¹' Set.Ioc (q * y i) (y i) := by
      ext x; simp
    rw [hset]
    exact (measurable_pi_apply (σ i)) measurableSet_Ioc
  have hP_sum : P.real {ω | ∀ i : Fin ν, q * y i < orderStatisticVector Y i ω ∧
      orderStatisticVector Y i ω ≤ y i} =
      ∑ σ : Equiv.Perm (Fin ν),
        P.real {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i} := by
    rw [hevent, measureReal_def]
    have hunion := measure_biUnion_finset₀ (s := Finset.univ)
      (fun σ _ τ _ hστ ↦ (hdisj hστ).aedisjoint) fun σ _ ↦ hnull σ
    simp only [Finset.mem_univ, Set.iUnion_true] at hunion
    rw [hunion, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hperm_prob : ∀ σ : Equiv.Perm (Fin ν),
      P.real {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i} =
        (∏ i : Fin ν, (1 - q) * y i) * f (fun i ↦ y (σ⁻¹ i)) := fun σ ↦ by
    have hbox : {ω | ∀ i : Fin ν, q * y i < Y (σ i) ω ∧ Y (σ i) ω ≤ y i} =
        {ω | ∀ i : Fin ν, q * (β * q ^ (n (σ⁻¹ i))) < Y i ω ∧ Y i ω ≤ β * q ^ (n (σ⁻¹ i))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, y]
      constructor
      · intro h i; simpa using h (σ⁻¹ i)
      · intro h i; simpa using h (σ i)
    rw [hbox, hY.measureReal_Ioc_q_mul_grid hq0 hq1 hβ (fun i ↦ n (σ⁻¹ i)), prod_q_mul_perm_eq]
  have hprod_ne : (∏ i : Fin ν, (1 - q) * y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦
      mul_ne_zero (sub_ne_zero.mpr hq1.ne') (mul_pos hβ (pow_pos hq0 (n i))).ne'
  rw [hP_sum]
  simp_rw [hperm_prob, ← Finset.mul_sum, mul_div_cancel_left₀ _ hprod_ne]
  exact (orderStatisticJointQDensity_of_mem f hn).symm

/-- When `Y` is $q$-continuous on `[0, β]^ν` and its `orderStatisticVector Y` lies in
`qorderedClosedSet q β ν` a.s., `orderStatisticVector Y` is itself a multivariate $q$-continuous
random vector on `[0, β]^ν` with joint $q$-density `orderStatisticJointQDensity q β f`. -/
theorem IsMultivariateQContinuousOn.orderStatisticVector_isMultivariateQContinuousOn
    {q β : ℝ} {ν : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ} {f : (Fin ν → ℝ) → ℝ}
    (hY : IsMultivariateQContinuousOn q β P Y f) (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (hqord : ∀ᵐ ω ∂P, (fun i ↦ orderStatisticVector Y i ω) ∈ qorderedClosedSet q β ν) :
    IsMultivariateQContinuousOn q β P (orderStatisticVector Y)
      (orderStatisticJointQDensity q β f) := by
  let S : Set (Fin ν → ℝ) := qorderedClosedSet q β ν
  have hord_meas : Measurable (fun (x : Fin ν → ℝ) (i : Fin ν) ↦ TauCeti.orderStatistic i x) :=
    measurable_pi_iff.mpr TauCeti.measurable_orderStatistic
  have hV_meas : AEMeasurable (fun ω i ↦ orderStatisticVector Y i ω) P :=
    hord_meas.comp_aemeasurable hY.1
  have hnn : ∀ n : Fin ν → ℕ, 0 ≤ orderStatisticJointQDensity q β f (fun i ↦ β * q ^ (n i)) := by
    intro n
    by_cases hn : (fun i ↦ β * q ^ (n i)) ∈ S
    · rw [orderStatisticJointQDensity_of_mem f hn]
      exact Finset.sum_nonneg fun σ _ ↦ hY.2.2 (fun i ↦ n (σ⁻¹ i))
    · rw [orderStatisticJointQDensity_of_notMem f hn]
  refine ⟨hV_meas, ?_, hnn⟩
  have hS_meas : MeasurableSet S := measurableSet_qorderedClosedSet q β ν
  have hcompl_null : (P.map fun ω i ↦ orderStatisticVector Y i ω) Sᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hV_meas hS_meas.compl]
    exact ae_iff.mp hqord
  let μ₁ := P.map fun ω i ↦ orderStatisticVector Y i ω
  let μ₂ := (Measure.pi fun _ : Fin ν ↦ fermatMeasure q β).withDensity
    fun y ↦ ENNReal.ofReal (orderStatisticJointQDensity q β f y)
  have hcompl_range₁ :
      μ₁ {y : Fin ν → ℝ | ∃ i : Fin ν, y i ∉ Set.range fun m : ℕ ↦ β * q ^ m} = 0 := by
    have hpre : (fun ω i ↦ orderStatisticVector Y i ω) ⁻¹'
        {y : Fin ν → ℝ | ∃ i : Fin ν, y i ∉ Set.range fun m : ℕ ↦ β * q ^ m} ⊆
        (fun ω i ↦ Y i ω) ⁻¹'
        {x : Fin ν → ℝ | ∃ i : Fin ν, x i ∉ Set.range fun m : ℕ ↦ β * q ^ m} := by
      rintro ω ⟨k, hk⟩
      refine ⟨Tuple.sort (fun i ↦ Y i ω) k, ?_⟩
      simpa [orderStatisticVector_def, TauCeti.orderStatistic_def] using hk
    have hY_null : (P.map fun ω i ↦ Y i ω)
        {x : Fin ν → ℝ | ∃ i : Fin ν, x i ∉ Set.range fun m : ℕ ↦ β * q ^ m} = 0 := by
      rw [hY.2.1]
      exact withDensity_absolutelyContinuous _ _ (prod_fermat_compl_range_null hq0.le hq1 hβ.le ν)
    have hpre_meas : MeasurableSet
        {y : Fin ν → ℝ | ∃ i : Fin ν, y i ∉ Set.range fun m : ℕ ↦ β * q ^ m} := by
      have heq : {y : Fin ν → ℝ | ∃ i : Fin ν, y i ∉ Set.range fun m : ℕ ↦ β * q ^ m} =
          ⋃ i : Fin ν, (fun y : Fin ν → ℝ ↦ y i) ⁻¹' (Set.range fun m : ℕ ↦ β * q ^ m)ᶜ := by
        ext y; simp
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦
        (measurable_pi_apply i) (Set.countable_range _).measurableSet.compl
    dsimp only [μ₁]
    rw [Measure.map_apply_of_aemeasurable hV_meas hpre_meas]
    refine measure_mono_null hpre ?_
    rwa [← Measure.map_apply_of_aemeasurable hY.1 hpre_meas]
  have hcompl_range₂ :
      μ₂ {y : Fin ν → ℝ | ∃ i : Fin ν, y i ∉ Set.range fun m : ℕ ↦ β * q ^ m} = 0 :=
    withDensity_absolutelyContinuous _ _ (prod_fermat_compl_range_null hq0.le hq1 hβ.le ν)
  let G : Set (Fin ν → ℝ) := Set.range fun n : Fin ν → ℕ ↦ (fun i ↦ β * q ^ (n i))
  have hGc : Gᶜ = {y : Fin ν → ℝ | ∃ i : Fin ν, y i ∉ Set.range fun m : ℕ ↦ β * q ^ m} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_ofPred_eq, G]
    constructor
    · intro h; by_contra hall; push Not at hall; choose n hn using hall; exact h n (funext hn)
    · rintro ⟨i, hi⟩ n hn
      exact hi (n i) (congrFun hn i)
  have hG₁ : μ₁ Gᶜ = 0 := hGc ▸ hcompl_range₁
  have hG₂ : μ₂ Gᶜ = 0 := hGc ▸ hcompl_range₂
  have hφ_inj : Function.Injective (fun (n : Fin ν → ℕ) (i : Fin ν) ↦ β * q ^ (n i)) := by
    intro n₁ n₂ h; ext i; exact grid_injective' hq0 hq1 hβ (congrFun h i)
  have hsing : ∀ n : Fin ν → ℕ, μ₁ {fun i ↦ β * q ^ (n i)} = μ₂ {fun i ↦ β * q ^ (n i)} := by
    intro n
    let y : Fin ν → ℝ := fun i ↦ β * q ^ (n i)
    by_cases hn : y ∈ S
    · have hbox : {ω | ∀ i : Fin ν, q * y i < orderStatisticVector Y i ω ∧
          orderStatisticVector Y i ω ≤ y i} =
          (fun ω i ↦ orderStatisticVector Y i ω) ⁻¹'
            (Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i)) := by
        ext ω; simp [y]
      have hsing_eq : μ₁ {y} = ENNReal.ofReal ((∏ i : Fin ν, (1 - q) * y i) *
          orderStatisticJointQDensity q β f y) := by
        have hbox_meas : MeasurableSet (Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i)) :=
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
        have hres : μ₁ (Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i)) =
            μ₁ {y} + μ₁ ((Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i)) \ {y}) := by
          have hsub : {y} ⊆ Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i) := fun _ hz i _ ↦ by
            rw [Set.mem_singleton_iff.mp hz]
            exact ⟨mul_lt_of_lt_one_left (mul_pos hβ (pow_pos hq0 _)) hq1, le_rfl⟩
          rw [← measure_union disjoint_sdiff_self_right
            (hbox_meas.diff (MeasurableSet.singleton _)), Set.union_sdiff_cancel hsub]
        have hdiff_null : μ₁ ((Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i)) \ {y}) = 0 := by
          have hsub_gc : (Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i)) \ {y} ⊆ Gᶜ := by
            rintro z ⟨hz_box, hz_ne⟩
            by_contra hzG
            rw [Set.mem_compl_iff, not_not] at hzG
            obtain ⟨m, rfl⟩ := hzG
            apply hz_ne
            ext i
            have hi := hz_box i trivial
            dsimp only [y, Set.mem_Ioc] at hi
            have hq_eq : q * (β * q ^ (n i)) = β * q ^ (n i + 1) := by rw [pow_succ']; ring
            rw [hq_eq] at hi
            have hm_le := (grid_mem_Ioc_iff hq0 hq1 hβ (m i)).mp hi
            have hmeq : m i = n i := by omega
            simp [y, hmeq]
          exact measure_mono_null hsub_gc hG₁
        have hbox_real :=
          IsMultivariateQContinuousOn.orderStatisticVector_density_eq hY hq0 hq1 hβ hn
        have hprod_ne : (∏ i : Fin ν, (1 - q) * y i) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ ↦
            mul_ne_zero (sub_ne_zero.mpr hq1.ne') (mul_pos hβ (pow_pos hq0 (n i))).ne'
        have hreal : μ₁.real {y} =
            (∏ i : Fin ν, (1 - q) * y i) * orderStatisticJointQDensity q β f y := by
          have hmul_box : (∏ i : Fin ν, (1 - q) * y i) * orderStatisticJointQDensity q β f y =
              P.real {ω | ∀ i : Fin ν, q * y i < orderStatisticVector Y i ω ∧
                orderStatisticVector Y i ω ≤ y i} := by
            dsimp only at hbox_real
            rw [← hbox_real, mul_div_cancel₀ _ hprod_ne]
          rw [hmul_box, hbox, ← map_measureReal_apply_of_aemeasurable hV_meas hbox_meas]
          change μ₁.real {y} = μ₁.real (Set.univ.pi fun i ↦ Set.Ioc (q * y i) (y i))
          rw [measureReal_def, measureReal_def, hres, hdiff_null, add_zero]
        have _ : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map P _
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ {y}), ← measureReal_def, hreal]
      rw [hsing_eq]
      change _ = ((Measure.pi fun _ : Fin ν ↦ fermatMeasure q β).withDensity
          fun y ↦ ENNReal.ofReal (orderStatisticJointQDensity q β f y)) {y}
      rw [withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton,
        prod_fermat_singleton_grid hq0 hq1 hβ n]
      have hprod_nn : 0 ≤ ∏ i : Fin ν, (1 - q) * β * q ^ (n i) :=
        Finset.prod_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le _)
      have hprod_eq : (∏ i : Fin ν, (1 - q) * y i) = ∏ i : Fin ν, (1 - q) * β * q ^ (n i) :=
        Finset.prod_congr rfl fun i _ ↦ by dsimp [y]; ring
      rw [hprod_eq, ENNReal.ofReal_mul hprod_nn, mul_comm]
    · have hyS : y ∈ Sᶜ := hn
      have h1 : μ₁ {y} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hyS) hcompl_null
      have h2 : μ₂ {y} = 0 := by
        change ((Measure.pi fun _ : Fin ν ↦ fermatMeasure q β).withDensity
            fun y ↦ ENNReal.ofReal (orderStatisticJointQDensity q β f y)) {y} = 0
        rw [withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton,
          orderStatisticJointQDensity_of_notMem f hn, ENNReal.ofReal_zero, zero_mul]
      rw [h1, h2]
  ext A hA
  have hcov₁ : μ₁ A = μ₁ (A ∩ G) := by
    have hu : A ⊆ (A ∩ G) ∪ Gᶜ := fun x hx ↦ by
      by_cases hxg : x ∈ G
      · exact Or.inl ⟨hx, hxg⟩
      · exact Or.inr hxg
    exact le_antisymm ((measure_mono hu).trans ((measure_union_le _ _).trans (by simp [hG₁])))
      (measure_mono Set.inter_subset_left)
  have hcov₂ : μ₂ A = μ₂ (A ∩ G) := by
    have hu : A ⊆ (A ∩ G) ∪ Gᶜ := fun x hx ↦ by
      by_cases hxg : x ∈ G
      · exact Or.inl ⟨hx, hxg⟩
      · exact Or.inr hxg
    exact le_antisymm ((measure_mono hu).trans ((measure_union_le _ _).trans (by simp [hG₂])))
      (measure_mono Set.inter_subset_left)
  have hiU : A ∩ G = ⋃ n : {n : Fin ν → ℕ // (fun i ↦ β * q ^ (n i)) ∈ A},
      {fun i ↦ β * q ^ (n.1 i)} := by
    ext y
    simp only [Set.mem_inter_iff, G, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨hyA, n, hn⟩ ↦ ⟨n, hn ▸ hyA, hn.symm⟩, fun ⟨n, hnA, hny⟩ ↦ ⟨hny ▸ hnA, n, hny.symm⟩⟩
  have hdisjU : Pairwise fun n₁ n₂ : {n : Fin ν → ℕ // (fun i ↦ β * q ^ (n i)) ∈ A} ↦
      Disjoint ({fun i ↦ β * q ^ (n₁.1 i)} : Set (Fin ν → ℝ)) {fun i ↦ β * q ^ (n₂.1 i)} :=
    fun n₁ n₂ hne ↦ Set.disjoint_singleton.2 fun h ↦ hne (Subtype.ext (hφ_inj h))
  rw [hcov₁, hcov₂, hiU, measure_iUnion hdisjU fun _ ↦ MeasurableSet.singleton _,
    measure_iUnion hdisjU fun _ ↦ MeasurableSet.singleton _]
  exact tsum_congr fun n ↦ hsing n.1

/-- Non-vacuity and intended-domain joint witness for Proposition `\label{jointdensityorder}`:
an explicit uniform permutation mixture on $q$-ordered grid points yields a density whose
`orderStatisticJointQDensity` equals $\beta^{-\nu}$ throughout `qorderedClosedSet q β ν`. -/
theorem uniformPermOrderWitness {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (ν : ℕ) :
    let f : (Fin ν → ℝ) → ℝ := fun x ↦ by
      classical
      exact if h : ∃ m : Fin ν → ℕ, x = fun i ↦ β * q ^ (m i) then
        let m := h.choose
        if StrictAnti (fun i ↦ m (Tuple.sort x i)) then
          (ν.factorial : ℝ)⁻¹ * ∏ _i : Fin ν, β⁻¹
        else 0
      else 0
    ∀ n : Fin ν → ℕ, (fun i ↦ β * q ^ (n i)) ∈ qorderedClosedSet q β ν →
      orderStatisticJointQDensity q β f (fun i ↦ β * q ^ (n i)) =
        ∏ _i : Fin ν, β⁻¹ := by
  classical
  intro f n hn
  rw [orderStatisticJointQDensity_of_mem f hn]
  have hterm : ∀ σ : Equiv.Perm (Fin ν),
      f (fun i ↦ β * q ^ (n (σ⁻¹ i))) = (ν.factorial : ℝ)⁻¹ * ∏ _i : Fin ν, β⁻¹ := by
    intro σ
    let x : Fin ν → ℝ := fun i ↦ β * q ^ (n (σ⁻¹ i))
    have hex : ∃ m : Fin ν → ℕ, x = fun i ↦ β * q ^ (m i) := ⟨fun i ↦ n (σ⁻¹ i), rfl⟩
    have hm : hex.choose = fun i ↦ n (σ⁻¹ i) := by
      ext i
      exact grid_injective' hq0 hq1 hβ (congrFun hex.choose_spec i).symm
    have hn_anti : StrictAnti n := strictly_anti_of_grid_mem_qorderedClosedSet hq0 hq1 hβ hn
    have hsort_perm : x ∘ σ = fun i ↦ β * q ^ (n i) := by
      ext i; simp [x]
    have hx_mono : StrictMono (x ∘ σ) := by
      rw [hsort_perm]
      exact strictly_mono_of_mem_qorderedClosedSet hq0 hq1 hn
    have hsort_eq : x ∘ Tuple.sort x = x ∘ σ :=
      Tuple.unique_monotone (Tuple.monotone_sort x) hx_mono.monotone
    have hsort_val : Tuple.sort x = σ := by
      refine Equiv.ext fun i ↦ ?_
      have hpt : (x ∘ σ) ((σ⁻¹ * Tuple.sort x) i) = (x ∘ σ) i := by
        change x (σ (σ⁻¹ (Tuple.sort x i))) = x (σ i)
        rw [Equiv.Perm.inv_def, σ.apply_symm_apply]
        exact congrFun hsort_eq i
      have hinj : (σ⁻¹ * Tuple.sort x) i = i := hx_mono.injective hpt
      have hmul := congrArg σ hinj
      simpa [Equiv.Perm.mul_apply] using hmul
    have hsa : StrictAnti (fun i ↦ hex.choose (Tuple.sort x i)) := by
      intro i j hij
      rw [hm, hsort_val]
      simp only [Equiv.Perm.inv_def, σ.symm_apply_apply]
      exact hn_anti hij
    change (if h : ∃ m : Fin ν → ℕ, x = fun i ↦ β * q ^ (m i) then
      if StrictAnti (fun i ↦ h.choose (Tuple.sort x i)) then
        (ν.factorial : ℝ)⁻¹ * ∏ _i : Fin ν, β⁻¹
      else 0 else 0) = _
    rw [dite_eq_left hex, ite_eq_left hsa]
  have hfact_ne : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hfact_ne, one_mul]

end JointDensityOrder

/-! ### Section 3.1 errata counterexamples: dependence inconsistency and marginal impossibility -/

section ErrataCounterexamples

/-- Erratum witness for `\label{sets}`, `\label{qdep3}`:
under any probability measure `P` and `AEMeasurable` variables `Y₀, Y₁ : Ω → ℝ`, the conditioning
relations `\label{qdep1}` (`P(Y₁ ≤ y ∧ Y₀ ≤ y) = P(Y₀ ≤ y) * P(Y₁ ≤ q * y)`) and `\label{qdep2}`
(`P(Y₁ ≤ y ∧ y < Y₀) = P(y < Y₀) * P(Y₁ ≤ y)`) force
`P(Y₀ ≤ y) * (P(Y₁ ≤ y) - P(Y₁ ≤ q * y)) = 0` by the law of total probability. -/
theorem qdistrib_dependence_inconsistent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y₀ Y₁ : Ω → ℝ} (h₀ : AEMeasurable Y₀ P) (h₁ : AEMeasurable Y₁ P)
    {y q : ℝ} (hcond1 : P.real {ω | Y₁ ω ≤ y ∧ Y₀ ω ≤ y} =
      P.real {ω | Y₀ ω ≤ y} * P.real {ω | Y₁ ω ≤ q * y})
    (hcond2 : P.real {ω | Y₁ ω ≤ y ∧ y < Y₀ ω} =
      P.real {ω | y < Y₀ ω} * P.real {ω | Y₁ ω ≤ y}) :
    P.real {ω | Y₀ ω ≤ y} * (P.real {ω | Y₁ ω ≤ y} - P.real {ω | Y₁ ω ≤ q * y}) = 0 := by
  have hpart : {ω | Y₁ ω ≤ y} =
      {ω | Y₁ ω ≤ y ∧ Y₀ ω ≤ y} ∪ {ω | Y₁ ω ≤ y ∧ y < Y₀ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h ↦ by
      by_cases hle : Y₀ ω ≤ y
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, not_le.mp hle⟩, fun h ↦ by rcases h with h | h <;> exact h.1⟩
  have hdisj : Disjoint {ω | Y₁ ω ≤ y ∧ Y₀ ω ≤ y} {ω | Y₁ ω ≤ y ∧ y < Y₀ ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact h2.2.not_ge h1.2
  have hm₀ : NullMeasurableSet {ω | Y₀ ω ≤ y} P := h₀.nullMeasurableSet_preimage measurableSet_Iic
  have hm₀' : NullMeasurableSet {ω | y < Y₀ ω} P := h₀.nullMeasurableSet_preimage measurableSet_Ioi
  have hm₁ : NullMeasurableSet {ω | Y₁ ω ≤ y} P := h₁.nullMeasurableSet_preimage measurableSet_Iic
  have htot : P.real {ω | Y₁ ω ≤ y} =
      P.real {ω | Y₁ ω ≤ y ∧ Y₀ ω ≤ y} + P.real {ω | Y₁ ω ≤ y ∧ y < Y₀ ω} := by
    rw [hpart]
    exact measureReal_union₀ (hm₁.inter hm₀') hdisj.aedisjoint (measure_ne_top _ _)
      (measure_ne_top _ _)
  have hprob_sum : P.real {ω | Y₀ ω ≤ y} + P.real {ω | y < Y₀ ω} = 1 := by
    have hc : {ω | y < Y₀ ω} = {ω | Y₀ ω ≤ y}ᶜ := by ext ω; simp
    have hsum := measureReal_add_measureReal_compl₀ hm₀ (μ := P)
    rw [probReal_univ] at hsum
    rw [hc]
    linarith
  rw [hcond1, hcond2] at htot
  have hsub : P.real {ω | y < Y₀ ω} = 1 - P.real {ω | Y₀ ω ≤ y} := by linarith
  rw [hsub] at htot
  linarith

/-- Corollary of `qdistrib_dependence_inconsistent`: if `Y₀, Y₁` have non-degenerate $q$-uniform
marginals `qUniformMeasure q t` and `qUniformMeasure q (q * t)` (with `0 < q < 1`, `0 < t`),
they cannot simultaneously satisfy and at `y = q * t`. -/
theorem qorder_uniform_marginals_impossible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    {Y₀ Y₁ : Ω → ℝ} (h₀ : HasLaw Y₀ (qUniformMeasure q t) P)
    (h₁ : HasLaw Y₁ (qUniformMeasure q (q * t)) P)
    (hcond1 : P.real {ω | Y₁ ω ≤ q * t ∧ Y₀ ω ≤ q * t} =
      P.real {ω | Y₀ ω ≤ q * t} * P.real {ω | Y₁ ω ≤ q * (q * t)})
    (hcond2 : P.real {ω | Y₁ ω ≤ q * t ∧ q * t < Y₀ ω} =
      P.real {ω | q * t < Y₀ ω} * P.real {ω | Y₁ ω ≤ q * t}) :
    False := by
  have hzero := qdistrib_dependence_inconsistent P h₀.aemeasurable h₁.aemeasurable hcond1 hcond2
  have hp0 : P.real {ω | Y₀ ω ≤ q * t} = q := by
    have hpre : {ω | Y₀ ω ≤ q * t} = {ω | Y₀ ω ≤ t * q ^ 1} := by
      ext ω; simp [mul_comm, pow_one]
    rw [hpre, qUniform_cdf_grid hq0 hq1 ht h₀ 1, pow_one]
  have hp1_top : P.real {ω | Y₁ ω ≤ q * t} = 1 := by
    have hpre : {ω | Y₁ ω ≤ q * t} = {ω | Y₁ ω ≤ (q * t) * q ^ 0} := by simp
    rw [hpre, qUniform_cdf_grid hq0 hq1 (mul_pos hq0 ht) h₁ 0, pow_zero]
  have hp1_q : P.real {ω | Y₁ ω ≤ q * (q * t)} = q := by
    have hpre : {ω | Y₁ ω ≤ q * (q * t)} = {ω | Y₁ ω ≤ (q * t) * q ^ 1} := by
      ext ω; simp [mul_comm, pow_one]
    rw [hpre, qUniform_cdf_grid hq0 hq1 (mul_pos hq0 ht) h₁ 1, pow_one]
  rw [hp0, hp1_top, hp1_q] at hzero
  nlinarith

end ErrataCounterexamples

end Papers.arxiv_2311_12634
