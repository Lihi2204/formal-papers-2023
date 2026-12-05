module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.ChernoffExponents
public import Papers.arxiv_2311_05874.LikelihoodRatioTests

import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Probability.Moments.Variance
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Pair-Count Likelihood Ratio Test and Theorem 5 (arXiv:2311.05874)

Formalization of the pair-count test (`\eqref{eqn:testcount}`), its non-asymptotic Markov
Type-I bound (`\eqref{eqn:type1count}`), Chebyshev Type-II bound (`\eqref{eqn:type2count}`),
Theorem 5 on fixed-`d` strong detection admissibility as `n → ∞`, and a
concrete correlated Bernoulli witness for both the GLRT and the count test from Sections 3 and 5.3
(`main.tex` lines 409--422, 1204--1246) of Vered Paslev and Wasim Huleihel, *Testing Dependency
of Unlabeled Databases* (arXiv:2311.05874v1).

## Main declarations

- **Count test & single-row probabilities**: `Papers.arxiv_2311_05874.rowPairAvgLLR`,
  `Papers.arxiv_2311_05874.countAcceptProb`,
  `Papers.arxiv_2311_05874.countFalseAlarmProb`, `Papers.arxiv_2311_05874.countStat`,
  `Papers.arxiv_2311_05874.countTest`.
- **Error bounds & Theorem 5**:
  `Papers.arxiv_2311_05874.nullDbMeasure_real_countTest_eq_one_le`,
  `Papers.arxiv_2311_05874.altDbMeasure_real_countTest_eq_zero_le`,
  `Papers.arxiv_2311_05874.sup'_altDbMeasure_real_countTest_eq_zero_le`,
  `Papers.arxiv_2311_05874.countFalseAlarmProb_le_exp_cramerRate`,
  `Papers.arxiv_2311_05874.one_sub_countAcceptProb_le_exp_cramerRate`,
  `Papers.arxiv_2311_05874.worstCaseRisk_countTest_le`,
  `Papers.arxiv_2311_05874.tendsto_worstCaseRisk_countTest_zero`,
  `Papers.arxiv_2311_05874.isStrongDetectionAdmissible_countTest`.
- **Bernoulli witness**: `Papers.arxiv_2311_05874.exists_bernoulli_lrt_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Section 3 (`\eqref{eqn:testcount}`, Theorem 5 `\label{thm:IndSum}`, lines 409--422) and Section
  5.3 (lines 1204--1246): `rowPairAvgLLR`, `countAcceptProb`, `countFalseAlarmProb`, `countStat`,
  `countTest`, `nullDbMeasure_real_countTest_eq_one_le`, `altDbMeasure_real_countTest_eq_zero_le`,
  `sup'_altDbMeasure_real_countTest_eq_zero_le`, `countFalseAlarmProb_le_exp_cramerRate`,
  `one_sub_countAcceptProb_le_exp_cramerRate`, `worstCaseRisk_countTest_le`,
  `tendsto_worstCaseRisk_countTest_zero`, `isStrongDetectionAdmissible_countTest`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Pair-count test and Theorem 5 -/

section CountTest

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Normalized `d`-feature log-likelihood ratio `(1 / d) ∑_{l=1}^d llr P Q (x_l, y_l)` of a single
row pair `(x, y)`. -/
noncomputable def rowPairAvgLLR (d : ℕ) (Q P : Measure (α × β))
    (x : Fin d → α) (y : Fin d → β) : ℝ :=
  (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (x l, y l)

/-- Definitional unfolding of `rowPairAvgLLR`. -/
theorem rowPairAvgLLR_def (d : ℕ) (Q P : Measure (α × β)) (x : Fin d → α) (y : Fin d → β) :
    rowPairAvgLLR d Q P x y = (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (x l, y l) := by rfl

/-- Measurability of `rowPairAvgLLR` as a function of `(x, y)`. -/
theorem measurable_rowPairAvgLLR (d : ℕ) (Q P : Measure (α × β)) :
    Measurable (fun p : (Fin d → α) × (Fin d → β) ↦ rowPairAvgLLR d Q P p.1 p.2) := by
  have heq : (fun p : (Fin d → α) × (Fin d → β) ↦ rowPairAvgLLR d Q P p.1 p.2) =
      fun p ↦ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (p.1 l, p.2 l) :=
    funext fun p ↦ rowPairAvgLLR_def d Q P p.1 p.2
  rw [heq]
  refine (Finset.measurable_sum _ fun l _ ↦ ?_).const_mul _
  exact (MeasureTheory.measurable_llr P Q).comp
    (((measurable_pi_apply l).comp measurable_fst).prodMk
      ((measurable_pi_apply l).comp measurable_snd))

/-- Single-row acceptance probability `\mathcal{P}_d` under `P^{\otimes d}`. -/
noncomputable def countAcceptProb (d : ℕ) (P Q : Measure (α × β)) (τ : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin d ↦ P).real
    {w | τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l)}

/-- Definitional unfolding of `countAcceptProb`. -/
theorem countAcceptProb_def (d : ℕ) (P Q : Measure (α × β)) (τ : ℝ) :
    countAcceptProb d P Q τ =
      (Measure.pi fun _ : Fin d ↦ P).real
        {w | τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l)} := by rfl

/-- Nonnegativity of `countAcceptProb`. -/
theorem countAcceptProb_nonneg (d : ℕ) (P Q : Measure (α × β)) (τ : ℝ) :
    0 ≤ countAcceptProb d P Q τ := measureReal_nonneg

/-- Upper bound `countAcceptProb ≤ 1` for probability measures. -/
theorem countAcceptProb_le_one (d : ℕ) (P Q : Measure (α × β)) [IsProbabilityMeasure P] (τ : ℝ) :
    countAcceptProb d P Q τ ≤ 1 := measureReal_le_one

/-- Single-row false-alarm probability `\mathcal{Q}_d` under `Q^{\otimes d}`. -/
noncomputable def countFalseAlarmProb (d : ℕ) (P Q : Measure (α × β)) (τ : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin d ↦ Q).real
    {w | τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l)}

/-- Definitional unfolding of `countFalseAlarmProb`. -/
theorem countFalseAlarmProb_def (d : ℕ) (P Q : Measure (α × β)) (τ : ℝ) :
    countFalseAlarmProb d P Q τ =
      (Measure.pi fun _ : Fin d ↦ Q).real
        {w | τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l)} := by rfl

/-- Nonnegativity of `countFalseAlarmProb`. -/
theorem countFalseAlarmProb_nonneg (d : ℕ) (P Q : Measure (α × β)) (τ : ℝ) :
    0 ≤ countFalseAlarmProb d P Q τ := measureReal_nonneg

/-- Upper bound `countFalseAlarmProb ≤ 1` for probability measures. -/
theorem countFalseAlarmProb_le_one (d : ℕ) (P Q : Measure (α × β)) [IsProbabilityMeasure Q]
    (τ : ℝ) : countFalseAlarmProb d P Q τ ≤ 1 := measureReal_le_one

/-- Pair-count statistic summing indicators `1_{rowPairAvgLLR (X_i, Y_j) ≥ τ}` over all
`i, j : Fin n`. -/
noncomputable def countStat (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ)
    (z : DbPair α β n d) : ℝ :=
  let _ := Classical.propDecidable
  ∑ i : Fin n, ∑ j : Fin n, if τ ≤ rowPairAvgLLR d Q P (z.1 i) (z.2 j) then (1 : ℝ) else 0

/-- Definitional unfolding of `countStat`. -/
theorem countStat_def (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    countStat n d Q P τ z =
      ∑ i : Fin n, ∑ j : Fin n,
        @ite _ (τ ≤ rowPairAvgLLR d Q P (z.1 i) (z.2 j)) (Classical.propDecidable _)
          (1 : ℝ) 0 := by rfl

/-- Measurability of `countStat`. -/
theorem measurable_countStat (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) :
    Measurable (countStat n d Q P τ) := by
  classical
  have heq : countStat n d Q P τ = fun z ↦ ∑ i : Fin n, ∑ j : Fin n,
      if τ ≤ rowPairAvgLLR d Q P (z.1 i) (z.2 j) then (1 : ℝ) else 0 :=
    funext fun z ↦ countStat_def n d Q P τ z
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hpair : Measurable fun z : DbPair α β n d ↦ (z.1 i, z.2 j) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  exact Measurable.ite
    (measurableSet_le measurable_const ((measurable_rowPairAvgLLR d Q P).comp hpair))
    measurable_const measurable_const

/-- Row-permutation invariance of `countStat`. -/
theorem countStat_rowPermuteDb {n d : ℕ} (Q P : Measure (α × β)) (τ : ℝ)
    (σ : Equiv.Perm (Fin n)) (z : DbPair α β n d) :
    countStat n d Q P τ (rowPermuteDb σ z) = countStat n d Q P τ z := by
  classical
  rw [countStat_def, countStat_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rowPermuteDb_apply]
  exact Equiv.sum_comp σ
    (fun j : Fin n ↦ @ite _ (τ ≤ rowPairAvgLLR d Q P (z.1 i) (z.2 j))
      (Classical.propDecidable _) (1 : ℝ) 0)

/-- Pair-count test `\phi_{\mathrm{count}}` (`\eqref{eqn:testcount}`). -/
noncomputable def countTest (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ)
    (z : DbPair α β n d) : Fin 2 :=
  let _ := Classical.propDecidable
  if (1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P Q τ ≤ countStat n d Q P τ z then 1 else 0

/-- Definitional unfolding of `countTest`. -/
theorem countTest_def (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    countTest n d Q P τ z =
      @ite _ ((1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P Q τ ≤ countStat n d Q P τ z)
        (Classical.propDecidable _) 1 0 := by rfl

/-- Acceptance characterization of `countTest`. -/
@[simp, grind =]
theorem countTest_eq_one_iff (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    countTest n d Q P τ z = 1 ↔
      (1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P Q τ ≤ countStat n d Q P τ z := by
  classical
  rw [countTest_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 Fin.zero_ne_one, fun h' ↦ (h h').elim⟩

/-- Rejection characterization of `countTest`. -/
@[simp, grind =]
theorem countTest_eq_zero_iff (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    countTest n d Q P τ z = 0 ↔
      countStat n d Q P τ z < (1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P Q τ := by
  classical
  rw [countTest_def]; split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 Fin.zero_ne_one.symm, fun hlt ↦ (not_le.mpr hlt h).elim⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

/-- Measurability of `countTest`. -/
theorem measurable_countTest (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) :
    Measurable (countTest n d Q P τ) := by
  classical
  have heq : countTest n d Q P τ = fun z ↦
      if (1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P Q τ ≤ countStat n d Q P τ z then 1 else 0 :=
    funext fun z ↦ countTest_def n d Q P τ z
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const (measurable_countStat n d Q P τ))
    measurable_const measurable_const

/-- Row-permutation invariance of `countTest`. -/
theorem countTest_rowPermuteDb {n d : ℕ} (Q P : Measure (α × β)) (τ : ℝ)
    (σ : Equiv.Perm (Fin n)) (z : DbPair α β n d) :
    countTest n d Q P τ (rowPermuteDb σ z) = countTest n d Q P τ z := by
  classical
  rw [countTest_def, countTest_def, countStat_rowPermuteDb]

private lemma integral_sum_sum_pair_nullDbMeasure {n d : ℕ}
    {μX : Measure α} {μY : Measure β} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (f : (Fin d → α) × (Fin d → β) → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∀ p, ‖f p‖ ≤ 1) :
    Integrable (fun z : DbPair α β n d ↦ ∑ i : Fin n, ∑ j : Fin n, f (z.1 i, z.2 j))
      (nullDbMeasure n d (μX.prod μY)) ∧
    ∫ z : DbPair α β n d, (∑ i : Fin n, ∑ j : Fin n, f (z.1 i, z.2 j))
      ∂(nullDbMeasure n d (μX.prod μY)) =
      (n : ℝ) * (n : ℝ) * ∫ p, f p ∂((Measure.pi fun _ : Fin d ↦ μX).prod
        (Measure.pi fun _ : Fin d ↦ μY)) := by
  let proj : Fin n → Fin n → DbPair α β n d → (Fin d → α) × (Fin d → β) :=
    fun i j z ↦ (z.1 i, z.2 j)
  have hproj_meas : ∀ i j, Measurable (proj i j) := fun i j ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hterm_int : ∀ i j, Integrable (fun z : DbPair α β n d ↦ f (proj i j z))
      (nullDbMeasure n d (μX.prod μY)) := fun i j ↦
    Integrable.of_bound (hf_meas.comp (hproj_meas i j)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ hf_bdd (proj i j z))
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j, ?_⟩
  have hterm_exp : ∀ i j : Fin n,
      ∫ z : DbPair α β n d, f (proj i j z) ∂(nullDbMeasure n d (μX.prod μY)) =
        ∫ p, f p ∂((Measure.pi fun _ : Fin d ↦ μX).prod
          (Measure.pi fun _ : Fin d ↦ μY)) := by
    intro i j
    have hmp_ij : MeasurePreserving (proj i j) (nullDbMeasure n d (μX.prod μY))
        ((Measure.pi fun _ : Fin d ↦ μX).prod (Measure.pi fun _ : Fin d ↦ μY)) := by
      rw [nullDbMeasure_prod_eq]
      exact (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μX) i).prod
        (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μY) j)
    rw [← hmp_ij.map_eq, integral_map (hproj_meas i j).aemeasurable hf_meas.aestronglyMeasurable]
  have hint_inner : ∀ i : Fin n,
      ∫ z : DbPair α β n d, (∑ j : Fin n, f (proj i j z)) ∂(nullDbMeasure n d (μX.prod μY)) =
        (n : ℝ) * ∫ p, f p ∂((Measure.pi fun _ : Fin d ↦ μX).prod
          (Measure.pi fun _ : Fin d ↦ μY)) := by
    intro i
    rw [integral_finsetSum _ fun j _ ↦ hterm_int i j,
      Finset.sum_congr rfl fun j _ ↦ hterm_exp i j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j,
    Finset.sum_congr rfl fun i _ ↦ hint_inner i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integral_countStat_nullDbMeasure {n d : ℕ}
    {μX : Measure α} {μY : Measure β} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (P : Measure (α × β)) (τ : ℝ) :
    Integrable (countStat n d (μX.prod μY) P τ) (nullDbMeasure n d (μX.prod μY)) ∧
      ∫ z, countStat n d (μX.prod μY) P τ z ∂(nullDbMeasure n d (μX.prod μY)) =
        (n : ℝ) * (n : ℝ) * countFalseAlarmProb d P (μX.prod μY) τ := by
  let S_pair : Set ((Fin d → α) × (Fin d → β)) := {p | τ ≤ rowPairAvgLLR d (μX.prod μY) P p.1 p.2}
  have hS_pair : MeasurableSet S_pair :=
    measurableSet_le measurable_const (measurable_rowPairAvgLLR d (μX.prod μY) P)
  let indPair : (Fin d → α) × (Fin d → β) → ℝ := S_pair.indicator (fun _ ↦ (1 : ℝ))
  have hindPair_meas : Measurable indPair := measurable_const.indicator hS_pair
  have hindPair_bdd : ∀ p, ‖indPair p‖ ≤ 1 := fun p ↦ by
    dsimp only [indPair]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hmp_arrow := measurePreserving_arrowProdEquivProdArrow α β (Fin d)
    (fun _ ↦ μX) (fun _ ↦ μY)
  have hpre_eq : MeasurableEquiv.arrowProdEquivProdArrow α β (Fin d) ⁻¹' S_pair =
      {w | τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P (μX.prod μY) (w l)} := rfl
  have hindPair_exp : ∫ p, indPair p ∂((Measure.pi fun _ : Fin d ↦ μX).prod
      (Measure.pi fun _ : Fin d ↦ μY)) = countFalseAlarmProb d P (μX.prod μY) τ := by
    dsimp only [indPair]
    rw [integral_indicator_const 1 hS_pair, smul_eq_mul, mul_one,
      ← hmp_arrow.measureReal_preimage hS_pair.nullMeasurableSet, hpre_eq,
      countFalseAlarmProb_def]
  have heq : countStat n d (μX.prod μY) P τ =
      fun z : DbPair α β n d ↦ ∑ i : Fin n, ∑ j : Fin n, indPair (z.1 i, z.2 j) := by
    ext z
    rw [countStat_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [indPair, S_pair]
    rw [Set.indicator_apply]
    split_ifs <;> tauto
  obtain ⟨hint, hexp⟩ := integral_sum_sum_pair_nullDbMeasure (n := n) (d := d)
    (μX := μX) (μY := μY) indPair hindPair_meas hindPair_bdd
  rw [heq]
  exact ⟨hint, hexp.trans (by rw [hindPair_exp])⟩

/-- Type-I error bound for `countTest` via Markov's inequality (`\eqref{eqn:type1count}`). -/
theorem nullDbMeasure_real_countTest_eq_one_le {n d : ℕ} (hn : 1 ≤ n)
    {μX : Measure α} {μY : Measure β} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (P : Measure (α × β)) {τ : ℝ} (hPpos : 0 < countAcceptProb d P (μX.prod μY) τ) :
    (nullDbMeasure n d (μX.prod μY)).real {z | countTest n d (μX.prod μY) P τ z = 1} ≤
      2 * (n : ℝ) * countFalseAlarmProb d P (μX.prod μY) τ /
        countAcceptProb d P (μX.prod μY) τ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < (1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P (μX.prod μY) τ := by positivity
  obtain ⟨hS_int, hint_eq⟩ :=
    integral_countStat_nullDbMeasure (n := n) (d := d) (μX := μX) (μY := μY) P τ
  have hmarkov : ((1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P (μX.prod μY) τ) *
      (nullDbMeasure n d (μX.prod μY)).real
        {z | (1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P (μX.prod μY) τ ≤
          countStat n d (μX.prod μY) P τ z} ≤
      ∫ z, countStat n d (μX.prod μY) P τ z ∂(nullDbMeasure n d (μX.prod μY)) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z ↦ by
      rw [countStat_def]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num)
      hS_int _
  have hset : {z | countTest n d (μX.prod μY) P τ z = 1} =
      {z | (1 / 2 : ℝ) * (n : ℝ) * countAcceptProb d P (μX.prod μY) τ ≤
        countStat n d (μX.prod μY) P τ z} := by
    ext z; exact countTest_eq_one_iff n d (μX.prod μY) P τ z
  rw [hset]
  have hdiv := (le_div_iff₀' hc_pos).mpr (hmarkov.trans_eq hint_eq)
  refine hdiv.trans_eq ?_
  have hPne : countAcceptProb d P (μX.prod μY) τ ≠ 0 := hPpos.ne'
  have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hnne, hPne]

/-- Type-II error bound for `countTest` under any latent permutation `σ`
(`\eqref{eqn:type2count}`). -/
theorem altDbMeasure_real_countTest_eq_zero_le {n d : ℕ} (hn : 1 ≤ n)
    (Q : Measure (α × β)) {P : Measure (α × β)} [IsProbabilityMeasure P] {τ : ℝ}
    (hPpos : 0 < countAcceptProb d P Q τ) (σ : Equiv.Perm (Fin n)) :
    (altDbMeasure n d P σ).real {z | countTest n d Q P τ z = 0} ≤
      4 * (1 - countAcceptProb d P Q τ) / ((n : ℝ) * countAcceptProb d P Q τ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set p := countAcceptProb d P Q τ
  have hmp_perm : MeasurePreserving (rowPermuteDb σ) (altDbMeasure n d P σ)
      (alignedDbMeasure n d P) :=
    ⟨(rowPermuteDb σ).measurable, map_rowPermuteDb_altDbMeasure n d P σ⟩
  have hmeas_zero : NullMeasurableSet {z | countTest n d Q P τ z = 0}
      (alignedDbMeasure n d P) :=
    ((measurable_countTest n d Q P τ) (measurableSet_singleton 0)).nullMeasurableSet
  have hinv : (altDbMeasure n d P σ).real {z | countTest n d Q P τ z = 0} =
      (alignedDbMeasure n d P).real {z | countTest n d Q P τ z = 0} := by
    have hpre : {z | countTest n d Q P τ z = 0} =
        rowPermuteDb σ ⁻¹' {z | countTest n d Q P τ z = 0} := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, countTest_rowPermuteDb]
    conv_lhs => rw [hpre]
    rw [hmp_perm.measureReal_preimage hmeas_zero]
  rw [hinv]
  let μd := Measure.pi fun _ : Fin d ↦ P
  let μnd := Measure.pi fun _ : Fin n ↦ μd
  let indD : (Fin d → α × β) → ℝ := fun w ↦
    if τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l) then 1 else 0
  let S_d : Set (Fin d → α × β) :=
    {w | τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l)}
  have hS_d : MeasurableSet S_d := by
    refine measurableSet_le measurable_const ?_
    refine (Finset.measurable_sum _ fun l _ ↦ ?_).const_mul _
    exact (MeasureTheory.measurable_llr P Q).comp (measurable_pi_apply l)
  have hindD_meas : Measurable indD := Measurable.ite hS_d measurable_const measurable_const
  have hindD_mem : MemLp indD 2 μd := MemLp.of_bound hindD_meas.aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ by dsimp [indD]; split_ifs <;> norm_num)
  have hindD_exp : μd[indD] = p := by
    have heq : indD = S_d.indicator (fun _ ↦ (1 : ℝ)) := by
      ext w; simp [indD, S_d, Set.indicator_apply]
    rw [heq, integral_indicator_const 1 hS_d, smul_eq_mul, mul_one]
    dsimp [p]; rw [countAcceptProb_def]
  have hindD_sq : indD ^ 2 = indD := by
    ext w; dsimp [indD]; split_ifs <;> norm_num
  have hindD_var : Var[indD; μd] = p * (1 - p) := by
    rw [variance_eq_sub hindD_mem, hindD_sq, hindD_exp]; ring
  let Y : Fin n → (Fin n → Fin d → α × β) → ℝ := fun i f ↦ indD (f i)
  have hY_mem : ∀ i : Fin n, MemLp (Y i) 2 μnd := fun i ↦
    hindD_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μd) i)
  have hsum_mem : MemLp (∑ i : Fin n, Y i) 2 μnd :=
    memLp_finsetSum' _ fun i _ ↦ hY_mem i
  have hsum_var : Var[∑ i : Fin n, Y i; μnd] = (n : ℝ) * (p * (1 - p)) := by
    rw [variance_sum_pi (fun _ ↦ hindD_mem), hindD_var, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_exp : μnd[∑ i : Fin n, Y i] = (n : ℝ) * p := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hY_mem i).integrable one_le_two]
    have hY_exp : ∀ i : Fin n, μnd[Y i] = p := fun i ↦ by
      rw [← hindD_exp]
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ μd) i
      change ∫ f, indD (f i) ∂μnd = ∫ w, indD w ∂μd
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        hindD_meas.aestronglyMeasurable]
    simp_rw [hY_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : {z | countTest n d Q P τ z = 0} ⊆
      (rowPairToDbPair α β n d) ''
        {f : Fin n → Fin d → α × β |
          (1 / 2 : ℝ) * (n : ℝ) * p ≤ |(∑ i : Fin n, Y i) f - μnd[∑ i : Fin n, Y i]|} := by
    intro z hz
    refine ⟨(rowPairToDbPair α β n d).symm z, ?_, (rowPairToDbPair α β n d).apply_symm_apply z⟩
    simp only [mem_ofPred_eq, countTest_eq_zero_iff, countStat_def] at hz
    let g : Fin n → Fin n → ℝ := fun i j ↦
      @ite _ (τ ≤ rowPairAvgLLR d Q P (z.1 i) (z.2 j)) (Classical.propDecidable _) (1 : ℝ) 0
    have hdiag_le : ∑ i : Fin n, g i i ≤ ∑ i : Fin n, ∑ j : Fin n, g i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := g i)
        (fun j _ ↦ by dsimp [g]; split_ifs <;> norm_num) (Finset.mem_univ i)
    have hsum_eq : (∑ i : Fin n, Y i) ((rowPairToDbPair α β n d).symm z) =
        ∑ i : Fin n, g i i := by
      simp [Y, indD, g, rowPairAvgLLR_def]
    have hnp : 0 < (n : ℝ) * p := mul_pos hn_pos hPpos
    dsimp only [p, g] at hdiag_le hz hsum_eq hsum_exp ⊢
    rw [mem_ofPred_eq, hsum_eq, hsum_exp, abs_of_nonpos (by linarith)]
    linarith
  have hmap_eq : (alignedDbMeasure n d P).real
      ((rowPairToDbPair α β n d) ''
        {f | (1 / 2 : ℝ) * (n : ℝ) * p ≤ |(∑ i : Fin n, Y i) f - μnd[∑ i : Fin n, Y i]|}) =
      μnd.real
        {f | (1 / 2 : ℝ) * (n : ℝ) * p ≤ |(∑ i : Fin n, Y i) f - μnd[∑ i : Fin n, Y i]|} := by
    rw [measureReal_def, measureReal_def, alignedDbMeasure_def,
      (rowPairToDbPair α β n d).map_apply]
    congr 2; ext f; simp
  refine (measureReal_mono hsub).trans ?_
  rw [hmap_eq]
  have hcheb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hsum_mem (c := (1 / 2 : ℝ) * (n : ℝ) * p) (by positivity))
  have hvar_nn : 0 ≤ Var[∑ i : Fin n, Y i; μnd] / (((1 / 2 : ℝ) * (n : ℝ) * p) ^ 2) :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  rw [← measureReal_def, ENNReal.toReal_ofReal hvar_nn, hsum_var] at hcheb
  refine hcheb.trans_eq ?_
  field_simp [hn_pos.ne', hPpos.ne']; ring

/-- Worst-case Type-II error bound for `countTest`. -/
theorem sup'_altDbMeasure_real_countTest_eq_zero_le {n d : ℕ} (hn : 1 ≤ n)
    (Q : Measure (α × β)) {P : Measure (α × β)} [IsProbabilityMeasure P] {τ : ℝ}
    (hPpos : 0 < countAcceptProb d P Q τ) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
        (fun σ ↦ (altDbMeasure n d P σ).real {z | countTest n d Q P τ z = 0}) ≤
      4 / ((n : ℝ) * countAcceptProb d P Q τ) := by
  refine Finset.sup'_le _ _ fun σ _ ↦ ?_
  refine (altDbMeasure_real_countTest_eq_zero_le hn Q hPpos σ).trans ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [countAcceptProb_nonneg d P Q τ]

/-- Chernoff upper bound on `countFalseAlarmProb` (`\mathcal{Q}_d \le \exp(-d E_Q(\tau))`). -/
theorem countFalseAlarmProb_le_exp_cramerRate {d : ℕ} (hd : 1 ≤ d)
    (P Q : Measure (α × β)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (hintQ : Integrable (llr Q P) Q) {τ : ℝ}
    (hτ : -(InformationTheory.klDiv Q P).toReal ≤ τ)
    (hfin : cramerRate (llr P Q) Q τ ≠ ⊤) :
    countFalseAlarmProb d P Q τ ≤ Real.exp (-(d : ℝ) * (cramerRate (llr P Q) Q τ).toReal) := by
  have hrate := cramerRate_llr_Q_eq_cramerRatePos P Q hQP hintQ hτ
  rw [countFalseAlarmProb_def, hrate]
  exact probReal_pi_empiricalMean_ge_le_exp_cramerRatePos
    (MeasureTheory.measurable_llr P Q).aemeasurable hd τ (hrate ▸ hfin)

/-- Chernoff upper bound on `1 - countAcceptProb` (`1 - \mathcal{P}_d \le \exp(-d E_P(\tau))`). -/
theorem one_sub_countAcceptProb_le_exp_cramerRate {d : ℕ} (hd : 1 ≤ d)
    (P Q : Measure (α × β)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hintP : Integrable (llr P Q) P) {τ : ℝ}
    (hτ : τ ≤ (InformationTheory.klDiv P Q).toReal)
    (hfin : cramerRate (llr P Q) P τ ≠ ⊤) :
    1 - countAcceptProb d P Q τ ≤ Real.exp (-(d : ℝ) * (cramerRate (llr P Q) P τ).toReal) := by
  have hrate := cramerRate_llr_P_eq_cramerRateNeg P Q hPQ hintP hτ
  let S_d : Set (Fin d → α × β) :=
    {w | τ ≤ (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l)}
  have hS_d : MeasurableSet S_d := by
    refine measurableSet_le measurable_const ?_
    refine (Finset.measurable_sum _ fun l _ ↦ ?_).const_mul _
    exact (MeasureTheory.measurable_llr P Q).comp (measurable_pi_apply l)
  have hsub : S_dᶜ ⊆ {w | (d : ℝ)⁻¹ * ∑ l : Fin d, llr P Q (w l) ≤ τ} := by
    intro w hw
    rw [mem_compl_iff, mem_ofPred_eq] at hw
    exact (not_le.mp hw).le
  rw [countAcceptProb_def, ← probReal_compl_eq_one_sub hS_d, hrate]
  exact (measureReal_mono hsub).trans
    (probReal_pi_empiricalMean_le_le_exp_cramerRateNeg
      (MeasureTheory.measurable_llr P Q).aemeasurable hd τ (hrate ▸ hfin))

/-- Chernoff lower bound on `countAcceptProb` (`1 - \exp(-d E_P(\tau)) \le \mathcal{P}_d`). -/
theorem one_sub_exp_cramerRate_le_countAcceptProb {d : ℕ} (hd : 1 ≤ d)
    (P Q : Measure (α × β)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hintP : Integrable (llr P Q) P) {τ : ℝ}
    (hτ : τ ≤ (InformationTheory.klDiv P Q).toReal)
    (hfin : cramerRate (llr P Q) P τ ≠ ⊤) :
    1 - Real.exp (-(d : ℝ) * (cramerRate (llr P Q) P τ).toReal) ≤ countAcceptProb d P Q τ := by
  linarith [one_sub_countAcceptProb_le_exp_cramerRate hd P Q hPQ hintP hτ hfin]

/-- Non-asymptotic worst-case risk bound for `countTest`. -/
theorem worstCaseRisk_countTest_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {μX : Measure α} {μY : Measure β} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {P : Measure (α × β)} [IsProbabilityMeasure P] (hPQ : P ≪ μX.prod μY) (hQP : μX.prod μY ≪ P)
    (hintP : Integrable (llr P (μX.prod μY)) P)
    (hintQ : Integrable (llr (μX.prod μY) P) (μX.prod μY)) {τ : ℝ}
    (hτ : τ ∈ Icc (-(InformationTheory.klDiv (μX.prod μY) P).toReal)
      ((InformationTheory.klDiv P (μX.prod μY)).toReal))
    (hEP_pos : 0 < 1 - Real.exp (-(d : ℝ) * (cramerRate (llr P (μX.prod μY)) P τ).toReal)) :
    worstCaseRisk n d (μX.prod μY) P (countTest n d (μX.prod μY) P τ) ≤
      2 * (n : ℝ) * Real.exp (-(d : ℝ) * (cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ).toReal) /
        (1 - Real.exp (-(d : ℝ) * (cramerRate (llr P (μX.prod μY)) P τ).toReal)) +
      4 / ((n : ℝ) * (1 - Real.exp (-(d : ℝ) * (cramerRate (llr P (μX.prod μY)) P τ).toReal))) := by
  set Q := μX.prod μY
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfinQ := cramerRate_llr_Q_ne_top_of_mem_Icc P Q hPQ hQP hintP hintQ hτ
  have hfinP := cramerRate_llr_P_ne_top_of_mem_Icc P Q hPQ hQP hintP hintQ hτ
  have hP_lb := one_sub_exp_cramerRate_le_countAcceptProb hd P Q hPQ hintP hτ.2 hfinP
  have hPpos : 0 < countAcceptProb d P Q τ := hEP_pos.trans_le hP_lb
  have hQ_ub := countFalseAlarmProb_le_exp_cramerRate hd P Q hQP hintQ hτ.1 hfinQ
  have h1 : (nullDbMeasure n d Q).real {z | countTest n d Q P τ z = 1} ≤
      2 * (n : ℝ) * Real.exp (-(d : ℝ) * (cramerRate (llr P Q) Q τ).toReal) /
        (1 - Real.exp (-(d : ℝ) * (cramerRate (llr P Q) P τ).toReal)) := by
    refine (nullDbMeasure_real_countTest_eq_one_le hn P hPpos).trans ?_
    calc 2 * (n : ℝ) * countFalseAlarmProb d P Q τ / countAcceptProb d P Q τ
      _ ≤ 2 * (n : ℝ) * Real.exp (-(d : ℝ) * (cramerRate (llr P Q) Q τ).toReal) /
            countAcceptProb d P Q τ := by gcongr
      _ ≤ 2 * (n : ℝ) * Real.exp (-(d : ℝ) * (cramerRate (llr P Q) Q τ).toReal) /
            (1 - Real.exp (-(d : ℝ) * (cramerRate (llr P Q) P τ).toReal)) := by gcongr
  have h2 : (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
        (fun σ ↦ (altDbMeasure n d P σ).real {z | countTest n d Q P τ z = 0}) ≤
      4 / ((n : ℝ) * (1 - Real.exp (-(d : ℝ) * (cramerRate (llr P Q) P τ).toReal))) := by
    refine (sup'_altDbMeasure_real_countTest_eq_zero_le hn Q hPpos).trans ?_
    gcongr
  rw [worstCaseRisk_def]
  exact add_le_add h1 h2

private lemma one_sub_exp_neg_ge_half_min {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * min x 1 ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) ≤ 1 / (x + 1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
  have h2 : x / (x + 1) ≤ 1 - Real.exp (-x) := by
    have : 1 - 1 / (x + 1) = x / (x + 1) := by field_simp [show x + 1 ≠ 0 by linarith]; ring
    linarith
  refine le_trans ?_ h2
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_left hx1]
    have : (1 / 2 : ℝ) * x = x / 2 := by ring
    rw [this]; exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  · rw [min_eq_right hx1, mul_one]
    have : (1 / 2 : ℝ) = x / (2 * x) := by field_simp [show x ≠ 0 by linarith]
    rw [this]; exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)

/-- **Theorem 5 (`\label{thm:IndSum}`, Count test strong detection)**: for fixed `d ≥ 1`, under
`\eqref{eqn:Countcond1}` and `\eqref{eqn:Countcond2}`, the worst-case risk of `countTest`
vanishes as `n → ∞`. -/
theorem tendsto_worstCaseRisk_countTest_zero {α β : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    {μX : ∀ k, Measure (α k)} {μY : ∀ k, Measure (β k)}
    [∀ k, IsProbabilityMeasure (μX k)] [∀ k, IsProbabilityMeasure (μY k)]
    {Q P : ∀ k, Measure (α k × β k)} [∀ k, IsProbabilityMeasure (P k)] {τ : ℕ → ℝ}
    (hQ : ∀ k, Q k = (μX k).prod (μY k))
    (hn : Tendsto n atTop atTop)
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k) (hQP : ∀ᶠ k in atTop, Q k ≪ P k)
    (hintP : ∀ᶠ k in atTop, Integrable (llr (P k) (Q k)) (P k))
    (hintQ : ∀ᶠ k in atTop, Integrable (llr (Q k) (P k)) (Q k))
    (hτ : ∀ᶠ k in atTop, τ k ∈ Ioo (-(InformationTheory.klDiv (Q k) (P k)).toReal)
      ((InformationTheory.klDiv (P k) (Q k)).toReal))
    (hEQ : Tendsto (fun k ↦ (d : ℝ) *
      (cramerRate (llr (P k) (Q k)) (Q k) (τ k)).toReal / Real.log (n k)) atTop atTop)
    (hEP : Tendsto (fun k ↦ (n k : ℝ) * (d : ℝ) *
      (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal) atTop atTop) :
    Tendsto (fun k ↦ worstCaseRisk (n k) d (Q k) (P k)
      (countTest (n k) d (Q k) (P k) (τ k))) atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun k ↦ (d : ℝ) * (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal
  let y : ℕ → ℝ := fun k ↦ (d : ℝ) * (cramerRate (llr (P k) (Q k)) (Q k) (τ k)).toReal
  have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg
  have hmin : Tendsto (fun k ↦ (1 / 2 : ℝ) * min ((n k : ℝ) * x k) (n k : ℝ)) atTop atTop := by
    have hnx : Tendsto (fun k ↦ (n k : ℝ) * x k) atTop atTop := by
      simpa [x, mul_assoc] using hEP
    have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) ?_
    exact Filter.tendsto_atTop.mpr fun b ↦
      ((hnx.eventually_ge_atTop b).and (hn_real.eventually_ge_atTop b)).mono fun k ⟨h1, h2⟩ ↦
        le_min h1 h2
  have hden : Tendsto (fun k ↦ (n k : ℝ) * (1 - Real.exp (-x k))) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hmin
    have h1 := mul_le_mul_of_nonneg_left (one_sub_exp_neg_ge_half_min (hx_nn k))
      (Nat.cast_nonneg (n k))
    have h2 : (n k : ℝ) * ((1 / 2 : ℝ) * min (x k) 1) =
        (1 / 2 : ℝ) * min ((n k : ℝ) * x k) (n k : ℝ) := by
      rw [← mul_assoc, mul_comm (n k : ℝ) (1 / 2 : ℝ), mul_assoc,
        mul_min_of_nonneg _ _ (Nat.cast_nonneg (n k)), mul_one]
    linarith
  have hlog_n : Tendsto (fun k ↦ Real.log (n k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hnum : Tendsto (fun k ↦ 2 * (n k : ℝ) ^ 2 * Real.exp (-y k)) atTop (𝓝 0) := by
    have hy_sub : Tendsto (fun k ↦ y k - 2 * Real.log (n k : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ hlog_n
      filter_upwards [hlog_n.eventually (eventually_gt_atTop 0),
        hEQ.eventually (eventually_ge_atTop 3)] with k hlk hyk
      have hyk' : 3 ≤ y k / Real.log (n k : ℝ) := hyk
      rw [le_div_iff₀ hlk] at hyk'
      linarith
    have hev_eq : (fun k ↦ 2 * (n k : ℝ) ^ 2 * Real.exp (-y k)) =ᶠ[atTop]
        (fun k ↦ 2 * Real.exp (-(y k - 2 * Real.log (n k : ℝ)))) := by
      filter_upwards [hn.eventually (eventually_ge_atTop 1)] with k hnk
      have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
      have hsq : (n k : ℝ) ^ 2 = Real.exp (2 * Real.log (n k : ℝ)) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hnk_pos, Real.rpow_two]
      rw [hsq, mul_assoc, ← Real.exp_add]
      congr 2; ring
    refine Tendsto.congr' hev_eq.symm ?_
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hy_sub)).const_mul 2
  have hev : ∀ᶠ k in atTop,
      worstCaseRisk (n k) d (Q k) (P k) (countTest (n k) d (Q k) (P k) (τ k)) ≤
        2 * (n k : ℝ) ^ 2 * Real.exp (-y k) +
          4 / ((n k : ℝ) * (1 - Real.exp (-x k))) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      hden.eventually (eventually_ge_atTop 1), hPQ, hQP, hintP, hintQ, hτ] with
      k hnk hdenk hPQk hQPk hintPk hintQk hτk
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hx_pos : 0 < 1 - Real.exp (-x k) := by
      by_contra hle
      have h0 : (n k : ℝ) * (1 - Real.exp (-x k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnk_pos.le (not_lt.mp hle)
      linarith
    have hQk := hQ k
    dsimp only [x, y] at hdenk hx_pos ⊢
    rw [hQk] at hPQk hQPk hintPk hintQk hτk hdenk hx_pos ⊢
    simp_rw [← neg_mul] at hdenk hx_pos ⊢
    have hwc := worstCaseRisk_countTest_le hnk hd hPQk hQPk hintPk hintQk
      (Ioo_subset_Icc_self hτk) hx_pos
    refine hwc.trans ?_
    have hterm1 :
        2 * (n k : ℝ) * Real.exp (-(d : ℝ) *
            (cramerRate (llr (P k) ((μX k).prod (μY k))) ((μX k).prod (μY k)) (τ k)).toReal) /
            (1 - Real.exp (-(d : ℝ) *
              (cramerRate (llr (P k) ((μX k).prod (μY k))) (P k) (τ k)).toReal)) ≤
          2 * (n k : ℝ) ^ 2 * Real.exp (-(d : ℝ) *
            (cramerRate (llr (P k) ((μX k).prod (μY k))) ((μX k).prod (μY k)) (τ k)).toReal) := by
      have heq : 2 * (n k : ℝ) * Real.exp (-(d : ℝ) *
            (cramerRate (llr (P k) ((μX k).prod (μY k))) ((μX k).prod (μY k)) (τ k)).toReal) /
            (1 - Real.exp (-(d : ℝ) *
              (cramerRate (llr (P k) ((μX k).prod (μY k))) (P k) (τ k)).toReal)) =
          (2 * (n k : ℝ) ^ 2 * Real.exp (-(d : ℝ) *
            (cramerRate (llr (P k) ((μX k).prod (μY k))) ((μX k).prod (μY k)) (τ k)).toReal)) /
            ((n k : ℝ) * (1 - Real.exp (-(d : ℝ) *
              (cramerRate (llr (P k) ((μX k).prod (μY k))) (P k) (τ k)).toReal))) := by
        field_simp [hnk_pos.ne', hx_pos.ne']
      rw [heq]
      exact div_le_self (by positivity) hdenk
    exact add_le_add_left hterm1 _
  have hterm2 : Tendsto (fun k ↦ 4 / ((n k : ℝ) * (1 - Real.exp (-x k)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun k ↦ worstCaseRisk_nonneg _ _ _ _ _) hev
  simpa using hnum.add hterm2

/-- Strong detection admissibility corollary for `countTest`. -/
theorem isStrongDetectionAdmissible_countTest {α β : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    {μX : ∀ k, Measure (α k)} {μY : ∀ k, Measure (β k)}
    [∀ k, IsProbabilityMeasure (μX k)] [∀ k, IsProbabilityMeasure (μY k)]
    {Q P : ∀ k, Measure (α k × β k)} [∀ k, IsProbabilityMeasure (P k)] {τ : ℕ → ℝ}
    (hQ : ∀ k, Q k = (μX k).prod (μY k))
    (hn : Tendsto n atTop atTop)
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k) (hQP : ∀ᶠ k in atTop, Q k ≪ P k)
    (hintP : ∀ᶠ k in atTop, Integrable (llr (P k) (Q k)) (P k))
    (hintQ : ∀ᶠ k in atTop, Integrable (llr (Q k) (P k)) (Q k))
    (hτ : ∀ᶠ k in atTop, τ k ∈ Ioo (-(InformationTheory.klDiv (Q k) (P k)).toReal)
      ((InformationTheory.klDiv (P k) (Q k)).toReal))
    (hEQ : Tendsto (fun k ↦ (d : ℝ) *
      (cramerRate (llr (P k) (Q k)) (Q k) (τ k)).toReal / Real.log (n k)) atTop atTop)
    (hEP : Tendsto (fun k ↦ (n k : ℝ) * (d : ℝ) *
      (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal) atTop atTop) :
    IsStrongDetectionAdmissible n (fun _ ↦ d) Q P :=
  isStrongDetectionAdmissible_of_tendsto_worstCaseRisk
    (fun k ↦ measurable_countTest (n k) d (Q k) (P k) (τ k))
    (tendsto_worstCaseRisk_countTest_zero hd hQ hn hPQ hQP hintP hintQ hτ hEQ hEP)

end CountTest

/-! ### Concrete correlated Bernoulli witness on `Bool` -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private noncomputable def corrBernoulliJoint : Measure (Bool × Bool) :=
  ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, false) +
    ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, true) +
    ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, false) +
    ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, true)

private lemma isProbabilityMeasure_corrBernoulliJoint :
    IsProbabilityMeasure corrBernoulliJoint := by
  refine ⟨?_⟩
  simp only [corrBernoulliJoint, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (3 / 8 : ℝ≥0) + 1 / 8 + 1 / 8 + 3 / 8 = 1)

private lemma corrBernoulliJoint_singleton (a b : Bool) :
    corrBernoulliJoint {(a, b)} =
      if a = b then ((3 / 8 : ℝ≥0) : ℝ≥0∞) else ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> cases b <;>
    simp [corrBernoulliJoint, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma fairBoolMeasure_singleton (a : Bool) :
    fairBoolMeasure {a} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> simp [fairBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma prod_fairBoolMeasure_singleton (a b : Bool) :
    (fairBoolMeasure.prod fairBoolMeasure) {(a, b)} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [← singleton_prod_singleton, Measure.prod_prod, fairBoolMeasure_singleton,
    fairBoolMeasure_singleton]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4)

/-- Concrete intended-domain witness on `Bool` (`Q = fairBoolMeasure × fairBoolMeasure`,
`P = corrBernoulliJoint`, `τ = 0`): verifies finite positive `symmKLDiv`, strictly positive
Chernoff exponents at `τ = 0`, and non-trivial `worstCaseRisk < 1` bounds for both `glrtTest` and
`countTest`. -/
theorem exists_bernoulli_lrt_witness :
    ∃ (μB : Measure Bool) (Q P : Measure (Bool × Bool)),
      IsProbabilityMeasure μB ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P ∧
      Q = μB.prod μB ∧ P ≪ Q ∧ Q ≪ P ∧
      Integrable (llr P Q) P ∧ Integrable (llr Q P) Q ∧
      InformationTheory.jeffreysDiv P Q ≠ ⊤ ∧ 0 < symmKLDiv P Q ∧
      (0 : ℝ) ∈ Ioo (-(InformationTheory.klDiv Q P).toReal)
        ((InformationTheory.klDiv P Q).toReal) ∧
      0 < (cramerRate (llr P Q) Q 0).toReal ∧
      0 < (cramerRate (llr P Q) P 0).toReal ∧
      worstCaseRisk 2 100 Q P (glrtTest 2 100 Q P 0) < 1 ∧
      worstCaseRisk 20 250 Q P (countTest 20 250 Q P 0) < 1 := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have : IsProbabilityMeasure corrBernoulliJoint := isProbabilityMeasure_corrBernoulliJoint
  let Q := fairBoolMeasure.prod fairBoolMeasure
  let P := corrBernoulliJoint
  have hacPQ : P ≪ Q := by
    intro s hs0
    have hsempty : s = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
      have hx0 : Q {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hx) hs0
      rw [prod_fairBoolMeasure_singleton] at hx0; simp at hx0
    simp [hsempty]
  have hacQP : Q ≪ P := by
    intro s hs0
    have hsempty : s = ∅ := by
      ext ⟨a, b⟩; simp only [mem_empty_iff_false, iff_false]; intro hx
      have hx0 : P {(a, b)} = 0 := measure_mono_null (singleton_subset_iff.mpr hx) hs0
      rw [corrBernoulliJoint_singleton] at hx0
      split_ifs at hx0 <;> simp at hx0
    simp [hsempty]
  have hintP : Integrable (llr P Q) P := Integrable.of_finite
  have hintQ : Integrable (llr Q P) Q := Integrable.of_finite
  have hne : P ≠ Q := by
    intro h
    have h1 := congrArg (fun μ : Measure (Bool × Bool) ↦ μ {(true, true)}) h
    dsimp [P, Q] at h1
    rw [corrBernoulliJoint_singleton, prod_fairBoolMeasure_singleton] at h1
    have h1' := ENNReal.coe_inj.mp h1
    norm_num at h1'
  have hklP_pos : 0 < (InformationTheory.klDiv P Q).toReal :=
    ENNReal.toReal_pos (mt InformationTheory.klDiv_eq_zero_iff.mp hne)
      (InformationTheory.klDiv_ne_top hacPQ hintP)
  have hklQ_pos : 0 < (InformationTheory.klDiv Q P).toReal :=
    ENNReal.toReal_pos (mt InformationTheory.klDiv_eq_zero_iff.mp hne.symm)
      (InformationTheory.klDiv_ne_top hacQP hintQ)
  have hj_fin := jeffreysDiv_ne_top_of_ac hacPQ hacQP hintP hintQ
  have hsymm_pos : 0 < symmKLDiv P Q := by
    rw [symmKLDiv_eq_toReal_klDiv_add hj_fin]; linarith
  have hτ0 : (0 : ℝ) ∈ Ioo (-(InformationTheory.klDiv Q P).toReal)
      ((InformationTheory.klDiv P Q).toReal) := ⟨by linarith, hklP_pos⟩
  have hllr_eq : ∀ a b : Bool, llr P Q (a, b) =
      if a = b then Real.log (3 / 2) else Real.log (1 / 2) := by
    intro a b
    have hQne : Q {(a, b)} ≠ 0 := by rw [prod_fairBoolMeasure_singleton]; simp
    rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton P Q (a, b) hQne
      (measure_ne_top Q _)]
    dsimp [P, Q]
    simp only [measureReal_def, corrBernoulliJoint_singleton, prod_fairBoolMeasure_singleton]
    split_ifs <;> (congr 1; norm_num)
  have hmgf_half : mgf (llr P Q) Q (1 / 2) ≤ 97 / 100 := by
    have hsum : mgf (llr P Q) Q (1 / 2) =
        ∑ p : Bool × Bool, Q.real {p} * Real.exp ((1 / 2) * llr P Q p) := by
      rw [mgf, integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_eq_mul]
    have huniv : (Finset.univ : Finset (Bool × Bool)) =
        {(false, false), (false, true), (true, false), (true, true)} := by decide
    rw [hsum, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hllr_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    dsimp [Q]
    simp only [measureReal_def, prod_fairBoolMeasure_singleton]
    have hsqrt1 : Real.sqrt (3 / 2) ≤ 123 / 100 := by rw [Real.sqrt_le_iff]; norm_num
    have hsqrt2 : Real.sqrt (1 / 2) ≤ 71 / 100 := by rw [Real.sqrt_le_iff]; norm_num
    have hexp1 : Real.exp ((1 / 2 : ℝ) * Real.log (3 / 2)) = Real.sqrt (3 / 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.sqrt_eq_rpow]
    have hexp2 : Real.exp ((1 / 2 : ℝ) * Real.log (1 / 2)) = Real.sqrt (1 / 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.sqrt_eq_rpow]
    rw [hexp1, hexp2]
    norm_num at hsqrt1 hsqrt2 ⊢
    linarith
  have hQfin := cramerRate_llr_Q_ne_top_of_mem_Icc P Q hacPQ hacQP hintP hintQ
    (Ioo_subset_Icc_self hτ0)
  have hPfin := cramerRate_llr_P_ne_top_of_mem_Icc P Q hacPQ hacQP hintP hintQ
    (Ioo_subset_Icc_self hτ0)
  have hEQ_lb : -Real.log (97 / 100) ≤ (cramerRate (llr P Q) Q 0).toReal := by
    have hmem : (1 / 2 : ℝ) ∈ integrableExpSet (llr P Q) Q := by simp [integrableExpSet]
    have hle := ENNReal.toReal_mono hQfin (le_cramerRate_of_mem hmem 0)
    have hpos_val : 0 ≤ (1 / 2 : ℝ) * 0 - cgf (llr P Q) Q (1 / 2) := by
      rw [mul_zero, zero_sub, neg_nonneg, cgf]
      exact Real.log_nonpos (mgf_pos (by simp)).le (hmgf_half.trans (by norm_num))
    rw [ENNReal.toReal_ofReal hpos_val] at hle
    have hlog := Real.log_le_log (mgf_pos (by simp)) hmgf_half
    rw [← cgf] at hlog; linarith
  have hEP_eq : (cramerRate (llr P Q) P 0).toReal = (cramerRate (llr P Q) Q 0).toReal := by
    simpa using toReal_cramerRate_llr_P_eq_sub P Q hacPQ hacQP 0 hQfin
  have hEQ_pos : 0 < (cramerRate (llr P Q) Q 0).toReal := by
    have : 0 < -Real.log (97 / 100) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
    linarith
  have hEP_pos : 0 < (cramerRate (llr P Q) P 0).toReal := hEP_eq ▸ hEQ_pos
  let rQ : ℝ := (cramerRate (llr corrBernoulliJoint (fairBoolMeasure.prod fairBoolMeasure))
    (fairBoolMeasure.prod fairBoolMeasure) 0).toReal
  have hrQ_eq : (cramerRate (llr P Q) Q 0).toReal = rQ := rfl
  have hrP_eq : (cramerRate (llr P Q) P 0).toReal = rQ := hEP_eq
  have hexp200 : Real.exp (-(200 : ℝ) * rQ) ≤ (97 / 100 : ℝ) ^ 200 := by
    have h1 : -(200 : ℝ) * rQ ≤ ((200 : ℕ) : ℝ) * Real.log (97 / 100) := by
      have : -Real.log (97 / 100) ≤ rQ := hEQ_lb
      norm_num; linarith
    refine (Real.exp_le_exp.mpr h1).trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp250 : Real.exp (-(250 : ℝ) * rQ) ≤ (97 / 100 : ℝ) ^ 250 := by
    have h1 : -(250 : ℝ) * rQ ≤ ((250 : ℕ) : ℝ) * Real.log (97 / 100) := by
      have : -Real.log (97 / 100) ≤ rQ := hEQ_lb
      norm_num; linarith
    refine (Real.exp_le_exp.mpr h1).trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h10 : (97 / 100 : ℝ) ^ 10 < 3 / 4 := by norm_num
  have hpow200 : (97 / 100 : ℝ) ^ 200 < 1 / 4 := by
    have h20 : (3 / 4 : ℝ) ^ 20 < 1 / 4 := by norm_num
    calc (97 / 100 : ℝ) ^ 200 = ((97 / 100 : ℝ) ^ 10) ^ 20 := by norm_num
      _ < (3 / 4 : ℝ) ^ 20 := pow_lt_pow_left₀ h10 (by positivity) (by decide)
      _ < 1 / 4 := h20
  have hpow250 : (97 / 100 : ℝ) ^ 250 < 1 / 1000 := by
    have h25 : (3 / 4 : ℝ) ^ 25 < 1 / 1000 := by norm_num
    calc (97 / 100 : ℝ) ^ 250 = ((97 / 100 : ℝ) ^ 10) ^ 25 := by norm_num
      _ < (3 / 4 : ℝ) ^ 25 := pow_lt_pow_left₀ h10 (by positivity) (by decide)
      _ < 1 / 1000 := h25
  have hglrt : worstCaseRisk 2 100 Q P (glrtTest 2 100 Q P 0) < 1 := by
    rw [worstCaseRisk_def]
    have h1 := nullDbMeasure_real_glrtTest_eq_one_le_factorial (by norm_num : 1 ≤ 2)
      (by norm_num : 1 ≤ 100) hacQP hintQ hτ0.1.le hQfin
    have h2 := sup'_altDbMeasure_real_glrtTest_eq_zero_le (by norm_num : 1 ≤ 2)
      (by norm_num : 1 ≤ 100) Q hacPQ hintP hτ0.2.le hPfin
    have h1_bound : (nullDbMeasure 2 100 Q).real {z | glrtTest 2 100 Q P 0 z = 1} ≤
        2 * (97 / 100 : ℝ) ^ 200 := by
      have h1_eq : ((2 : ℕ).factorial : ℝ) *
            Real.exp (-(((100 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) *
              (cramerRate (llr P (fairBoolMeasure.prod fairBoolMeasure))
                (fairBoolMeasure.prod fairBoolMeasure) 0).toReal) =
          2 * Real.exp (-(200 : ℝ) * rQ) := by
        change (2 : ℝ) * Real.exp (-((100 : ℝ) * 2) * rQ) = 2 * Real.exp (-(200 : ℝ) * rQ)
        ring_nf
      exact (h1.trans_eq h1_eq).trans (mul_le_mul_of_nonneg_left hexp200 (by norm_num))
    have h2_bound : (Finset.univ : Finset (Equiv.Perm (Fin 2))).sup' Finset.univ_nonempty
          (fun σ ↦ (altDbMeasure 2 100 P σ).real {z | glrtTest 2 100 Q P 0 z = 0}) ≤
        (97 / 100 : ℝ) ^ 200 := by
      have h2_eq : Real.exp (-(((100 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) *
            (cramerRate (llr P Q) P 0).toReal) =
          Real.exp (-(200 : ℝ) * rQ) := by
        rw [hrP_eq]
        ring_nf
      exact (h2.trans_eq h2_eq).trans hexp200
    linarith
  have hcount : worstCaseRisk 20 250 Q P (countTest 20 250 Q P 0) < 1 := by
    have hden_lb : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(250 : ℝ) * rQ) := by linarith
    have hden_pos : 0 < 1 - Real.exp (-(250 : ℝ) * rQ) := by linarith
    have hEP_cond : 0 < 1 - Real.exp (-((250 : ℕ) : ℝ) * (cramerRate (llr P Q) P 0).toReal) := by
      simpa [hrP_eq] using hden_pos
    have hwc := worstCaseRisk_countTest_le (by norm_num : 1 ≤ 20) (by norm_num : 1 ≤ 250)
      hacPQ hacQP hintP hintQ (Ioo_subset_Icc_self hτ0) hEP_cond
    have hwc_eq :
        2 * (20 : ℝ) * Real.exp (-((250 : ℕ) : ℝ) *
            (cramerRate (llr P (fairBoolMeasure.prod fairBoolMeasure))
              (fairBoolMeasure.prod fairBoolMeasure) 0).toReal) /
            (1 - Real.exp (-((250 : ℕ) : ℝ) *
              (cramerRate (llr P (fairBoolMeasure.prod fairBoolMeasure)) P 0).toReal)) +
          4 / ((20 : ℝ) * (1 - Real.exp (-((250 : ℕ) : ℝ) *
            (cramerRate (llr P (fairBoolMeasure.prod fairBoolMeasure)) P 0).toReal))) =
        40 * Real.exp (-(250 : ℝ) * rQ) / (1 - Real.exp (-(250 : ℝ) * rQ)) +
          4 / (20 * (1 - Real.exp (-(250 : ℝ) * rQ))) := by
      have h1 : (cramerRate (llr P (fairBoolMeasure.prod fairBoolMeasure))
          (fairBoolMeasure.prod fairBoolMeasure) 0).toReal = rQ := rfl
      have h2 : (cramerRate (llr P (fairBoolMeasure.prod fairBoolMeasure)) P 0).toReal = rQ :=
        hrP_eq
      rw [h1, h2]
      norm_num
    have hwc' : worstCaseRisk 20 250 Q P (countTest 20 250 Q P 0) ≤
        40 * Real.exp (-(250 : ℝ) * rQ) / (1 - Real.exp (-(250 : ℝ) * rQ)) +
          4 / (20 * (1 - Real.exp (-(250 : ℝ) * rQ))) :=
      hwc.trans_eq hwc_eq
    have ht1 : 40 * Real.exp (-(250 : ℝ) * rQ) / (1 - Real.exp (-(250 : ℝ) * rQ)) ≤
        80 * (97 / 100 : ℝ) ^ 250 := by
      calc 40 * Real.exp (-(250 : ℝ) * rQ) / (1 - Real.exp (-(250 : ℝ) * rQ))
        _ ≤ 40 * ((97 / 100 : ℝ) ^ 250) / (1 / 2 : ℝ) := by gcongr
        _ = 80 * (97 / 100 : ℝ) ^ 250 := by ring
    have ht2 : 4 / (20 * (1 - Real.exp (-(250 : ℝ) * rQ))) ≤ 2 / 5 := by
      calc 4 / (20 * (1 - Real.exp (-(250 : ℝ) * rQ)))
        _ ≤ 4 / (20 * (1 / 2 : ℝ)) := by gcongr
        _ = 2 / 5 := by norm_num
    linarith
  exact ⟨fairBoolMeasure, Q, P, isProbabilityMeasure_fairBoolMeasure, inferInstance,
    isProbabilityMeasure_corrBernoulliJoint, rfl, hacPQ, hacQP, hintP, hintQ, hj_fin,
    hsymm_pos, hτ0, hEQ_pos, hEP_pos, hglrt, hcount⟩

end Witnesses

end Papers.arxiv_2311_05874
