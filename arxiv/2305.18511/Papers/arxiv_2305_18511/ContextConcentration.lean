module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.SelfNormalized.RidgeEllipsoid
public import Papers.arxiv_2305_18511.ProblemSetup
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Contextual Bandits with Budgeted Information Reveal: Context Distribution Concentration

Formalizes the empirical Bernstein context-distribution concentration bounds (Lemma E.1,
`lemma:berstein`; Lemma E.2, `lemma:Cont-distr`) and the deterministic measurable UCB optimization
over the context confidence polytope and parameter confidence ellipsoid (Appendix E,
`subsec:learn_context`, Algorithm E.2, `alg:learning-reward-context`) from `arXiv:2305.18511v1`,
under standard Lean axioms.

## Main declarations
- `empirical_bernstein_upper_le`, `empirical_bernstein_lower_le`: `[0, 1]` i.i.d. empirical
  Bernstein bounds (Lemma E.1, `lemma:berstein`).
- `contextCount`, `empContextDist`, `contextConfRadius`: counts, valid distribution, and radius.
- `context_dist_lt_contextConfRadius_of_lt_two`, `context_dist_concentration_of_two_le`,
  `context_dist_concentration_all`: simultaneous `1 - 2δ` confidence bound (Lemma E.2,
  `lemma:Cont-distr`).
- `contextConfSet`, `ucbContextObj`, `vertexCandidate`, `exists_vertexCandidate_ge`,
  `ucbContextBestTuple`, `ucbContextBestTuple_mem`, `ucbContextBestTuple_isMax`,
  `measurable_ucbContextBestTuple`: polytope optimization and measurable selector
  (Algorithm E.2, `alg:learning-reward-context`).

## Source correspondence
- Compiled source `arXiv:2305.18511v1`, Appendix E (`proof_with_learing_context.tex`):
- Algorithm E.2 (`alg:learning-reward-context`): joint confidence-set optimization step in
  `ucbContextBestTuple`.
- Lemma E.1 (`lemma:berstein`): `empirical_bernstein_upper_le`, `empirical_bernstein_lower_le`.
- Lemma E.2 (`lemma:Cont-distr`): `context_dist_lt_contextConfRadius_of_lt_two`,
  `context_dist_concentration_of_two_le`, `context_dist_concentration_all`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Empirical Bernstein Inequality on `[0, 1]` (Lemma E.1, `lemma:berstein`) -/

section EmpiricalBernsteinBridge

/-- One-sided empirical Bernstein upper confidence bound for `[0, 1]`-valued i.i.d. RVs. -/
theorem empirical_bernstein_upper_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (h_mem : ∀ᵐ ω ∂P, X i₀ ω ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | Real.sqrt (2 * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω) *
          Real.log (2 / δ) / (Fintype.card ι : ℝ)) +
          7 * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
        (∫ y, X i₀ y ∂P) - ProbabilityTheory.sampleMean (fun i ↦ X i ω)} ≤ δ := by
  simpa only [sub_zero, mul_one] using
    ProbabilityTheory.measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le
      hcard i₀ zero_le_one hδ0 hδ1 h_indep h_ident h_mem

/-- One-sided empirical Bernstein lower confidence bound for `[0, 1]`-valued i.i.d. RVs. -/
theorem empirical_bernstein_lower_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P)
    (h_mem : ∀ᵐ ω ∂P, X i₀ ω ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | Real.sqrt (2 * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω) *
          Real.log (2 / δ) / (Fintype.card ι : ℝ)) +
          7 * Real.log (2 / δ) / (3 * ((Fintype.card ι : ℝ) - 1)) <
        ProbabilityTheory.sampleMean (fun i ↦ X i ω) - (∫ y, X i₀ y ∂P)} ≤ δ := by
  simpa only [sub_zero, mul_one] using
    ProbabilityTheory.measureReal_sampleMean_sub_integral_gt_empiricalBernstein_le
      hcard i₀ zero_le_one hδ0 hδ1 h_indep h_ident h_mem

end EmpiricalBernsteinBridge

/-! ### 2. Empirical Context Counts, Distribution Estimate, and Confidence Radius -/

section EmpiricalContextDist

/-- Number of occurrences of context `k` among `S 0, ..., S (t - 1)`. -/
def contextCount {K : ℕ} (S : ℕ → Fin K) (k : Fin K) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i ↦ S i = k)).card

theorem contextCount_def {K : ℕ} (S : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    contextCount S k t = ((Finset.range t).filter (fun i ↦ S i = k)).card := by rfl

@[simp]
theorem contextCount_zero {K : ℕ} (S : ℕ → Fin K) (k : Fin K) : contextCount S k 0 = 0 := by
  simp [contextCount_def]

/-- Recursive step for `contextCount` at `t + 1`. -/
theorem contextCount_succ {K : ℕ} (S : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    contextCount S k (t + 1) = contextCount S k t + if S t = k then 1 else 0 := by
  rw [contextCount_def, contextCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs; · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Each empirical context count is bounded above by `t`. -/
theorem contextCount_le {K : ℕ} (S : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    contextCount S k t ≤ t := by
  rw [contextCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range t)

@[simp]
theorem sum_contextCount_eq {K : ℕ} (S : ℕ → Fin K) (t : ℕ) :
    ∑ k : Fin K, contextCount S k t = t := by
  simp_rw [contextCount_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Indicator-sum representation of `(contextCount S k t : ℝ)` over `Fin t`. -/
theorem contextCount_cast_eq_sum_ite {K : ℕ} (S : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    (contextCount S k t : ℝ) = ∑ i : Fin t, if S i = k then (1 : ℝ) else 0 := by
  rw [contextCount_def, Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if S i = k then (1 : ℝ) else 0) t]

/-- Empirical context distribution estimate after `t` arrivals, defaulting to `e_0` when `t = 0`
so it is always a valid probability distribution on `Fin K`. -/
noncomputable def empContextDist {K : ℕ} [NeZero K] (S : ℕ → Fin K) (t : ℕ) (k : Fin K) : ℝ :=
  if t = 0 then (if k = 0 then 1 else 0) else (contextCount S k t : ℝ) / (t : ℝ)

theorem empContextDist_def {K : ℕ} [NeZero K] (S : ℕ → Fin K) (t : ℕ) (k : Fin K) :
    empContextDist S t k =
      if t = 0 then (if k = 0 then 1 else 0) else (contextCount S k t : ℝ) / (t : ℝ) := by rfl

@[simp]
theorem empContextDist_zero {K : ℕ} [NeZero K] (S : ℕ → Fin K) (k : Fin K) :
    empContextDist S 0 k = if k = 0 then 1 else 0 := by simp [empContextDist_def]

/-- Positive-round formula for `empContextDist`. -/
theorem empContextDist_of_pos {K : ℕ} [NeZero K] (S : ℕ → Fin K) {t : ℕ} (ht : 0 < t)
    (k : Fin K) : empContextDist S t k = (contextCount S k t : ℝ) / (t : ℝ) := by
  simp [empContextDist_def, ht.ne']

/-- Nonnegativity of `empContextDist`. -/
theorem empContextDist_nonneg {K : ℕ} [NeZero K] (S : ℕ → Fin K) (t : ℕ) (k : Fin K) :
    0 ≤ empContextDist S t k := by rw [empContextDist_def]; split_ifs <;> positivity

/-- Unit upper bound for `empContextDist`. -/
theorem empContextDist_le_one {K : ℕ} [NeZero K] (S : ℕ → Fin K) (t : ℕ) (k : Fin K) :
    empContextDist S t k ≤ 1 := by
  rw [empContextDist_def]; split_ifs with ht _
  · exact le_rfl
  · exact zero_le_one
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht))).mpr
      (Nat.cast_le.mpr (contextCount_le S k t))

/-- Every coordinate of `empContextDist` lies in `[0, 1]`. -/
theorem empContextDist_mem_Icc {K : ℕ} [NeZero K] (S : ℕ → Fin K) (t : ℕ) (k : Fin K) :
    empContextDist S t k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨empContextDist_nonneg S t k, empContextDist_le_one S t k⟩

@[simp]
theorem sum_empContextDist_eq_one {K : ℕ} [NeZero K] (S : ℕ → Fin K) (t : ℕ) :
    ∑ k : Fin K, empContextDist S t k = 1 := by
  simp_rw [empContextDist_def]; by_cases ht : t = 0
  · subst ht; simp
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_contextCount_eq, div_self (Nat.cast_ne_zero.mpr ht)]

/-- Empirical Bernstein confidence radius for context `k` at empirical probability `pHat` and
occurrence count `m`. -/
noncomputable def contextConfRadius (K T : ℕ) (δ : ℝ) (pHat : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (2 * pHat * (1 - pHat) * Real.log (2 * K * T / δ) / max (m : ℝ) 1) +
    7 * Real.log (2 * K * T / δ) / (3 * max ((m : ℝ) - 1) 1)

theorem contextConfRadius_def (K T : ℕ) (δ : ℝ) (pHat : ℝ) (m : ℕ) :
    contextConfRadius K T δ pHat m =
      Real.sqrt (2 * pHat * (1 - pHat) * Real.log (2 * K * T / δ) / max (m : ℝ) 1) +
        7 * Real.log (2 * K * T / δ) / (3 * max ((m : ℝ) - 1) 1) := by rfl

private lemma log_two_KT_div_ge {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : Real.log 2 ≤ Real.log (2 * K * T / δ) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by nlinarith))

/-- Nonnegativity of `contextConfRadius` for `1 ≤ K`, `1 ≤ T`, and `0 < δ ≤ 1`. -/
theorem contextConfRadius_nonneg {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (pHat : ℝ) (m : ℕ) : 0 ≤ contextConfRadius K T δ pHat m := by
  rw [contextConfRadius_def]
  have hlog : 0 ≤ Real.log (2 * K * T / δ) :=
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans (log_two_KT_div_ge hK hT hδ0 hδ1)
  exact add_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (by positivity) (by linarith [le_max_right ((m : ℝ) - 1) 1]))

end EmpiricalContextDist

/-! ### 3. Simultaneous Context Distribution Concentration (Lemma E.2, `lemma:Cont-distr`) -/

section ContextDistConcentration

/-- Deterministic bound (`t < 2`): `contextConfRadius` strictly exceeds `1`, hence strictly
exceeds `|M.pStar k - empContextDist S t k|` for every path. -/
theorem context_dist_lt_contextConfRadius_of_lt_two {K A d T : ℕ} [NeZero K] [NeZero T]
    (M : LinearContextualBandit K A d) (S : ℕ → Fin K) {t : ℕ} (ht : t < 2) (k : Fin K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    |M.pStar k - empContextDist S t k| <
      contextConfRadius K T δ (empContextDist S t k) (contextCount S k t) := by
  have hp1 : M.pStar k ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ M.pStar_nonneg j) (Finset.mem_univ k)).trans_eq
      M.pStar_sum_one
  have hhat := empContextDist_mem_Icc S t k
  have habs : |M.pStar k - empContextDist S t k| ≤ 1 :=
    abs_le.mpr ⟨by linarith [M.pStar_nonneg k, hhat.2], by linarith [hp1, hhat.1]⟩
  have hm1 : (contextCount S k t : ℝ) - 1 ≤ 1 := by
    have : (contextCount S k t : ℝ) ≤ 1 := by
      exact_mod_cast (contextCount_le S k t).trans (by omega)
    linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * K * T / δ) :=
    (by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)] :
      (1 / 2 : ℝ) ≤ Real.log 2).trans
      (log_two_KT_div_ge (Nat.pos_of_ne_zero (NeZero.ne K))
        (Nat.pos_of_ne_zero (NeZero.ne T)) hδ0 hδ1)
  rw [contextConfRadius_def, max_eq_right hm1]
  exact habs.trans_lt (lt_add_of_nonneg_of_lt (Real.sqrt_nonneg _) (by linarith))

private lemma identDistrib_fin_of_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} {S : ℕ → Ω → Fin K} {pStar : Fin K → ℝ}
    (hS_meas : ∀ t, Measurable (S t)) (hS_dist : ∀ t k, P.real {ω | S t ω = k} = pStar k)
    (t₀ t₁ : ℕ) : ProbabilityTheory.IdentDistrib (S t₀) (S t₁) P P := by
  refine ⟨(hS_meas t₀).aemeasurable, (hS_meas t₁).aemeasurable,
    Measure.ext_iff_singleton.mpr fun k ↦ ?_⟩
  rw [Measure.map_apply (hS_meas t₀) (measurableSet_singleton k),
    Measure.map_apply (hS_meas t₁) (measurableSet_singleton k),
    ← ENNReal.ofReal_toReal (measure_ne_top P (S t₀ ⁻¹' {k})),
    ← ENNReal.ofReal_toReal (measure_ne_top P (S t₁ ⁻¹' {k}))]
  congr 1; exact (hS_dist t₀ k).trans (hS_dist t₁ k).symm

private lemma unbiasedSampleVariance_indicator_eq {K : ℕ} [NeZero K] (S : ℕ → Fin K) (k : Fin K)
    {t : ℕ} (ht : 2 ≤ t) :
    let x : Fin t → ℝ := fun i ↦ if S i = k then 1 else 0
    ProbabilityTheory.unbiasedSampleVariance x =
      ((t : ℝ) / ((t : ℝ) - 1)) * empContextDist S t k * (1 - empContextDist S t k) := by
  intro x
  have h2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  set m := contextCount S k t; set pHat := empContextDist S t k
  have hsum_x : ∑ i : Fin t, x i = (m : ℝ) := (contextCount_cast_eq_sum_ite S k t).symm
  have hpHat_eq : pHat = (m : ℝ) / (t : ℝ) := empContextDist_of_pos S (by omega) k
  have hmean : ProbabilityTheory.sampleMean x = pHat := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, hsum_x, hpHat_eq]
  have hm_eq : (m : ℝ) = (t : ℝ) * pHat := by rw [hpHat_eq, mul_div_cancel₀ _ ht_pos.ne']
  have hexp : ∀ i : Fin t, (x i - pHat) ^ 2 = x i - 2 * pHat * x i + pHat ^ 2 := fun i ↦ by
    have hsq : x i ^ 2 = x i := by dsimp only [x]; split_ifs <;> norm_num
    linarith [show (x i - pHat) ^ 2 = x i ^ 2 - 2 * pHat * x i + pHat ^ 2 by ring]
  have hss : ∑ i : Fin t, (x i - pHat) ^ 2 = (t : ℝ) * pHat * (1 - pHat) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_eq]; ring
  rw [ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin, hmean, hss]
  field_simp [ht_pos.ne', ht1_pos.ne']

private lemma empBernstein_le_contextConfRadius {K T : ℕ} [NeZero K] [NeZero T]
    (S : ℕ → Fin K) {t : ℕ} (ht : 2 ≤ t) (k : Fin K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let pHat := empContextDist S t k; let m := contextCount S k t
    Real.sqrt (2 * (((t : ℝ) / ((t : ℝ) - 1)) * pHat * (1 - pHat)) *
        Real.log (2 * K * T / δ) / (t : ℝ)) +
      7 * Real.log (2 * K * T / δ) / (3 * ((t : ℝ) - 1)) ≤
    contextConfRadius K T δ pHat m := by
  intro pHat m
  have h2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * K * T / δ) :=
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans
      (log_two_KT_div_ge (Nat.pos_of_ne_zero (NeZero.ne K))
        (Nat.pos_of_ne_zero (NeZero.ne T)) hδ0 hδ1)
  rw [contextConfRadius_def]; refine add_le_add ?_ ?_
  · rw [show 2 * (((t : ℝ) / ((t : ℝ) - 1)) * pHat * (1 - pHat)) *
        Real.log (2 * K * T / δ) / (t : ℝ) =
      2 * pHat * (1 - pHat) * Real.log (2 * K * T / δ) / ((t : ℝ) - 1) by
      field_simp [ht_pos.ne', ht1_pos.ne']]
    refine Real.sqrt_le_sqrt ?_
    by_cases hm0 : m = 0
    · simp [show pHat = 0 from by
        dsimp only [pHat]; rw [empContextDist_of_pos S (by omega), show contextCount S k t = 0 from
          hm0]; simp]
    · by_cases hmt : m = t
      · simp [show pHat = 1 from by
          dsimp only [pHat]; rw [empContextDist_of_pos S (by omega), show contextCount S k t = t
            from hmt, div_self ht_pos.ne']]
      · have hm_lt : m < t := lt_of_le_of_ne (contextCount_le S k t) hmt
        have hm_t1 : max (m : ℝ) 1 ≤ (t : ℝ) - 1 := by
          have hc : (m : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hc; exact max_le hc (by linarith)
        have hm := empContextDist_mem_Icc S t k
        exact div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm.1) (sub_nonneg.mpr hm.2)) hlog_nn)
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hm_t1
  · have hm_le : (m : ℝ) ≤ t := Nat.cast_le.mpr (contextCount_le S k t)
    exact div_le_div_of_nonneg_left (by positivity) (by linarith [le_max_right ((m : ℝ) - 1) 1])
      (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (by norm_num))

/-- Per-`(t, k)` empirical Bernstein concentration bound for `2 ≤ t`. -/
theorem context_dist_concentration_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K A d T : ℕ} [NeZero K] [NeZero T]
    (M : LinearContextualBandit K A d) {S : ℕ → Ω → Fin K} {t : ℕ} (ht : 2 ≤ t)
    (k : Fin K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hS_meas : ∀ u, Measurable (S u))
    (hS_indep : ProbabilityTheory.iIndepFun S P)
    (hS_dist : ∀ u j, P.real {ω | S u ω = j} = M.pStar j) :
    P.real {ω | contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
        (contextCount (fun i ↦ S i ω) k t) <
      |M.pStar k - empContextDist (fun i ↦ S i ω) t k|} ≤ 2 * (δ / (K * T)) := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  have hKT : (0 : ℝ) < (K : ℝ) * T := by positivity
  set δ' : ℝ := δ / (K * T)
  have hδ'0 : 0 < δ' := div_pos hδ0 hKT
  have hδ'1 : δ' ≤ 1 := (div_le_one hKT).mpr (by nlinarith)
  have h2_div : 2 / δ' = 2 * K * T / δ := by dsimp only [δ']; field_simp [hδ0.ne', hKT.ne']
  let f : Fin K → ℝ := fun s ↦ if s = k then 1 else 0
  let X : Fin t → Ω → ℝ := fun i ω ↦ f (S i ω)
  have hi₀ : Fin t := ⟨0, by omega⟩
  have hX_ind : ProbabilityTheory.iIndepFun X P :=
    (hS_indep.precomp Fin.val_injective).comp (fun _ ↦ f) (fun _ ↦ Measurable.of_discrete)
  have hX_id : ∀ i : Fin t, ProbabilityTheory.IdentDistrib (X i) (X hi₀) P P := fun i ↦
    (identDistrib_fin_of_measureReal_eq hS_meas hS_dist i hi₀).comp
      (Measurable.of_discrete : Measurable f)
  have hX_mem : ∀ᵐ ω ∂P, X hi₀ ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun ω ↦ by
    dsimp only [X, f]; split_ifs <;> constructor <;> norm_num
  have hX_int : ∫ y, X hi₀ y ∂P = M.pStar k := by
    rw [show X hi₀ = (S (hi₀ : ℕ) ⁻¹' {k}).indicator 1 from funext fun ω ↦ by
        by_cases h : S (hi₀ : ℕ) ω = k <;> simp [X, f, h],
      integral_indicator_one ((hS_meas (hi₀ : ℕ)) (measurableSet_singleton k))]
    exact hS_dist (hi₀ : ℕ) k
  have hmean : ∀ ω, ProbabilityTheory.sampleMean (fun i ↦ X i ω) =
      empContextDist (fun i ↦ S i ω) t k := fun ω ↦ by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, empContextDist_of_pos _ (by omega)]
    congr 1; exact (contextCount_cast_eq_sum_ite (fun i ↦ S i ω) k t).symm
  have ht2 : 2 ≤ Fintype.card (Fin t) := by simpa using ht
  have hup := empirical_bernstein_upper_le ht2 hi₀ hδ'0 hδ'1 hX_ind hX_id hX_mem
  have hlo := empirical_bernstein_lower_le ht2 hi₀ hδ'0 hδ'1 hX_ind hX_id hX_mem
  let rad : Ω → ℝ := fun ω ↦
    Real.sqrt (2 * ProbabilityTheory.unbiasedSampleVariance (fun i ↦ X i ω) *
      Real.log (2 / δ') / (Fintype.card (Fin t) : ℝ)) +
      7 * Real.log (2 / δ') / (3 * ((Fintype.card (Fin t) : ℝ) - 1))
  let E_up := {ω | rad ω < (∫ y, X hi₀ y ∂P) - ProbabilityTheory.sampleMean (fun i ↦ X i ω)}
  let E_lo := {ω | rad ω < ProbabilityTheory.sampleMean (fun i ↦ X i ω) - (∫ y, X hi₀ y ∂P)}
  have hsub : {ω | contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
        (contextCount (fun i ↦ S i ω) k t) <
      |M.pStar k - empContextDist (fun i ↦ S i ω) t k|} ⊆ E_up ∪ E_lo := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, E_up, E_lo, rad] at hω ⊢
    have hbd := empBernstein_le_contextConfRadius (T := T) (fun i ↦ S i ω) ht k hδ0 hδ1
    dsimp only at hbd
    rw [← unbiasedSampleVariance_indicator_eq (fun i ↦ S i ω) k ht, ← h2_div] at hbd
    have hlt := lt_of_le_of_lt hbd hω; rw [← hX_int, ← hmean ω] at hlt
    simp only [Fintype.card_fin]
    rcases lt_abs.mp hlt with hpos | _; exacts [Or.inl hpos, Or.inr (by linarith)]
  calc
    P.real {ω | contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
          (contextCount (fun i ↦ S i ω) k t) <
        |M.pStar k - empContextDist (fun i ↦ S i ω) t k|}
      ≤ P.real (E_up ∪ E_lo) := measureReal_mono hsub
    _ ≤ P.real E_up + P.real E_lo := measureReal_union_le E_up E_lo
    _ ≤ δ' + δ' := add_le_add hup hlo
    _ = 2 * (δ / (K * T)) := by ring

/-- Per-`(t, k)` empirical Bernstein concentration bound for arbitrary `t : ℕ`. -/
theorem context_dist_concentration_at {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K A d T : ℕ} [NeZero K] [NeZero T]
    (M : LinearContextualBandit K A d) {S : ℕ → Ω → Fin K} (t : ℕ) (k : Fin K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hS_meas : ∀ u, Measurable (S u))
    (hS_indep : ProbabilityTheory.iIndepFun S P)
    (hS_dist : ∀ u j, P.real {ω | S u ω = j} = M.pStar j) :
    P.real {ω | contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
        (contextCount (fun i ↦ S i ω) k t) <
      |M.pStar k - empContextDist (fun i ↦ S i ω) t k|} ≤ 2 * (δ / (K * T)) := by
  by_cases ht : t < 2
  · rw [show {ω | contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
          (contextCount (fun i ↦ S i ω) k t) <
        |M.pStar k - empContextDist (fun i ↦ S i ω) t k|} = ∅ from by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (context_dist_lt_contextConfRadius_of_lt_two M (fun i ↦ S i ω) ht k hδ0 hδ1).le,
      measureReal_empty]; positivity
  · exact context_dist_concentration_of_two_le M (by omega) k hδ0 hδ1 hS_meas hS_indep hS_dist

/-- Simultaneous empirical Bernstein concentration bound for the empirical context distribution
across all rounds `t : Fin T` and contexts `k : Fin K`, holding with probability at least
`1 - 2 * δ`. -/
theorem context_dist_concentration_all {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K A d T : ℕ} [NeZero K] [NeZero T]
    (M : LinearContextualBandit K A d) {S : ℕ → Ω → Fin K} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : ProbabilityTheory.iIndepFun S P)
    (hS_dist : ∀ t k, P.real {ω | S t ω = k} = M.pStar k) :
    P.real {ω | ∃ t : Fin T, ∃ k : Fin K,
        contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
          (contextCount (fun i ↦ S i ω) k t) <
        |M.pStar k - empContextDist (fun i ↦ S i ω) t k|} ≤ 2 * δ := by
  let E : Fin T × Fin K → Set Ω := fun tk ↦
    {ω | contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) tk.1 tk.2)
        (contextCount (fun i ↦ S i ω) tk.2 tk.1) <
      |M.pStar tk.2 - empContextDist (fun i ↦ S i ω) tk.1 tk.2|}
  rw [show {ω | ∃ t : Fin T, ∃ k : Fin K,
      contextConfRadius K T δ (empContextDist (fun i ↦ S i ω) t k)
        (contextCount (fun i ↦ S i ω) k t) <
      |M.pStar k - empContextDist (fun i ↦ S i ω) t k|} = ⋃ tk : Fin T × Fin K, E tk by
    ext ω; simp [E, Prod.exists]]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  calc
    P.real (⋃ tk : Fin T × Fin K, E tk)
      ≤ ∑ tk : Fin T × Fin K, P.real (E tk) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _tk : Fin T × Fin K, 2 * (δ / (K * T)) := Finset.sum_le_sum fun tk _ ↦
        context_dist_concentration_at M tk.1 tk.2 hδ0 hδ1 hS_meas hS_indep hS_dist
    _ = 2 * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; field_simp [hK, hT]

end ContextDistConcentration

/-! ### 4. Context Confidence Polytope & Measurable UCB Maximizer (Algorithm E.2,
  `alg:learning-reward-context`) -/

section ContextConfidencePolytope

/-- Context distribution confidence polytope
`{p ∈ Δ_{K-1} | ∀ k, |p k - pHat k| ≤ zeta k}`. -/
def contextConfSet {K : ℕ} (pHat zeta : Fin K → ℝ) : Set (Fin K → ℝ) :=
  {p | (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∑ k, p k = 1 ∧ ∀ k, |p k - pHat k| ≤ zeta k}

theorem contextConfSet_def {K : ℕ} (pHat zeta : Fin K → ℝ) :
    contextConfSet pHat zeta =
      {p | (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∑ k, p k = 1 ∧ ∀ k, |p k - pHat k| ≤ zeta k} := by rfl

@[simp]
theorem mem_contextConfSet_iff {K : ℕ} {pHat zeta p : Fin K → ℝ} :
    p ∈ contextConfSet pHat zeta ↔
      (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∑ k, p k = 1 ∧ ∀ k, |p k - pHat k| ≤ zeta k := by
  rw [contextConfSet_def]; rfl

/-- The empirical context distribution belongs to `contextConfSet` for any `0 ≤ zeta`. -/
theorem empContextDist_mem_contextConfSet {K : ℕ} [NeZero K] (S : ℕ → Fin K) (t : ℕ)
    {zeta : Fin K → ℝ} (hzeta : ∀ k, 0 ≤ zeta k) :
    empContextDist S t ∈ contextConfSet (empContextDist S t) zeta :=
  ⟨fun k ↦ empContextDist_mem_Icc S t k, sum_empContextDist_eq_one S t,
    fun k ↦ by simpa using hzeta k⟩

/-- Lower coordinate bound `max 0 (pHat k - zeta k)` for `contextConfSet`. -/
def contextConfLower {K : ℕ} (pHat zeta : Fin K → ℝ) (k : Fin K) : ℝ :=
  max 0 (pHat k - zeta k)

theorem contextConfLower_def {K : ℕ} (pHat zeta : Fin K → ℝ) (k : Fin K) :
    contextConfLower pHat zeta k = max 0 (pHat k - zeta k) := by rfl

/-- Upper coordinate bound `min 1 (pHat k + zeta k)` for `contextConfSet`. -/
def contextConfUpper {K : ℕ} (pHat zeta : Fin K → ℝ) (k : Fin K) : ℝ :=
  min 1 (pHat k + zeta k)

theorem contextConfUpper_def {K : ℕ} (pHat zeta : Fin K → ℝ) (k : Fin K) :
    contextConfUpper pHat zeta k = min 1 (pHat k + zeta k) := by rfl

/-- Characterization of `contextConfSet` as the simplex intersected with the coordinate box
`[contextConfLower pHat zeta k, contextConfUpper pHat zeta k]`. -/
theorem mem_contextConfSet_iff_bounds {K : ℕ} {pHat zeta p : Fin K → ℝ} :
    p ∈ contextConfSet pHat zeta ↔
      (∀ k, contextConfLower pHat zeta k ≤ p k ∧ p k ≤ contextConfUpper pHat zeta k) ∧
        ∑ k, p k = 1 := by
  simp only [mem_contextConfSet_iff, contextConfLower_def, contextConfUpper_def, max_le_iff,
    le_min_iff, abs_sub_le_iff]
  refine ⟨fun ⟨hp01, hsum, habs⟩ ↦ ⟨fun k ↦ ⟨⟨(hp01 k).1, by linarith [(habs k).2]⟩,
    ⟨(hp01 k).2, by linarith [(habs k).1]⟩⟩, hsum⟩,
    fun ⟨hb, hsum⟩ ↦ ⟨fun k ↦ ⟨(hb k).1.1, (hb k).2.1⟩, hsum,
      fun k ↦ ⟨by linarith [(hb k).2.2], by linarith [(hb k).1.2]⟩⟩⟩

/-- Context-weighted optimistic UCB objective maximized over `θ` in the `r`-ellipsoid around
`thetaBar`: `⟨∑ k, p_k φ(k, a), thetaBar⟩ + r ‖∑ k, p_k φ(k, a)‖_{V⁻¹}`. -/
noncomputable def ucbContextObj {K A d : ℕ} (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (a : Fin A) (p : Fin K → ℝ) : ℝ :=
  inner ℝ (∑ k, p k • phi k a) thetaBar + r * Matrix.quadNorm V⁻¹ (∑ k, p k • phi k a)

theorem ucbContextObj_def {K A d : ℕ} (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (a : Fin A) (p : Fin K → ℝ) :
    ucbContextObj phi V thetaBar r a p =
      inner ℝ (∑ k, p k • phi k a) thetaBar + r * Matrix.quadNorm V⁻¹ (∑ k, p k • phi k a) := by
  rfl

/-- Convexity of `ucbContextObj` in `p` whenever `V.PosDef` and `0 ≤ r`. -/
theorem ucbContextObj_convex_comb {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (thetaBar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) (a : Fin A)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p q : Fin K → ℝ) :
    ucbContextObj phi V thetaBar r a (fun k ↦ α * p k + β * q k) ≤
      α * ucbContextObj phi V thetaBar r a p + β * ucbContextObj phi V thetaBar r a q := by
  rw [ucbContextObj_def, ucbContextObj_def, ucbContextObj_def]
  set xp := ∑ k, p k • phi k a; set xq := ∑ k, q k • phi k a
  have hx : (∑ k, (α * p k + β * q k) • phi k a) = α • xp + β • xq := by
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]; rfl
  rw [hx, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
  have hnorm : Matrix.quadNorm V⁻¹ (α • xp + β • xq) ≤
      α * Matrix.quadNorm V⁻¹ xp + β * Matrix.quadNorm V⁻¹ xq :=
    (Matrix.quadNorm_add_le_of_posDef hV.inv (α • xp) (β • xq)).trans_eq (by
      rw [Matrix.quadNorm_smul_right, Matrix.quadNorm_smul_right, abs_of_nonneg hα,
        abs_of_nonneg hβ])
  linarith [mul_le_mul_of_nonneg_left hnorm hr]

/-- Candidate extreme-point distribution of `{p | (∀ k, l k ≤ p k ≤ u k) ∧ ∑ k, p k = 1}`
indexed by the single free coordinate `kb.1` and boundary choice `kb.2 : Fin K → Bool`. -/
def vertexCandidate {K : ℕ} (l u : Fin K → ℝ) (kb : Fin K × (Fin K → Bool)) (k : Fin K) : ℝ :=
  if k = kb.1 then 1 - ∑ j ∈ Finset.univ.erase kb.1, (if kb.2 j then u j else l j)
  else if kb.2 k then u k else l k

theorem vertexCandidate_def {K : ℕ} (l u : Fin K → ℝ) (kb : Fin K × (Fin K → Bool))
    (k : Fin K) :
    vertexCandidate l u kb k =
      if k = kb.1 then 1 - ∑ j ∈ Finset.univ.erase kb.1, (if kb.2 j then u j else l j)
      else if kb.2 k then u k else l k := by rfl

@[simp]
theorem vertexCandidate_fst {K : ℕ} (l u : Fin K → ℝ) (kb : Fin K × (Fin K → Bool)) :
    vertexCandidate l u kb kb.1 =
      1 - ∑ j ∈ Finset.univ.erase kb.1, (if kb.2 j then u j else l j) := by
  simp [vertexCandidate_def]

@[simp]
theorem vertexCandidate_of_ne {K : ℕ} (l u : Fin K → ℝ) (kb : Fin K × (Fin K → Bool))
    {k : Fin K} (hk : k ≠ kb.1) :
    vertexCandidate l u kb k = if kb.2 k then u k else l k := by
  simp [vertexCandidate_def, hk]

private lemma perturb_simplex_props {K : ℕ} {l u p : Fin K → ℝ}
    (hp_bd : ∀ k, l k ≤ p k ∧ p k ≤ u k) (hp_sum : ∑ k, p k = 1)
    {i j : Fin K} (hij : i ≠ j) {ε : ℝ} (hε_pos : 0 < ε)
    (hi : l i < p i ∧ p i < u i) (hj : l j < p j ∧ p j < u j)
    (hε_i : ε ≤ u i - p i) (hε_j : ε ≤ p j - l j) (h_hit : ε = u i - p i ∨ ε = p j - l j) :
    let q : Fin K → ℝ := fun k ↦ p k + if k = i then ε else if k = j then -ε else 0
    ((∀ k, l k ≤ q k ∧ q k ≤ u k) ∧ ∑ k, q k = 1) ∧
      (Finset.univ.filter fun k ↦ l k < q k ∧ q k < u k).card <
      (Finset.univ.filter fun k ↦ l k < p k ∧ p k < u k).card := by
  intro q
  refine ⟨⟨fun k ↦ ?_, ?_⟩, Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩⟩
  · by_cases hki : k = i
    · subst hki; simp only [q, ↓reduceIte]; exact ⟨by linarith [hi.1], by linarith⟩
    · by_cases hkj : k = j
      · subst hkj; simp only [q, hki, ↓reduceIte]; exact ⟨by linarith, by linarith [hj.2]⟩
      · simp only [q, hki, hkj, ↓reduceIte, add_zero]; exact hp_bd k
  · simp only [q, Finset.sum_add_distrib, hp_sum]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then ε else if k = j then -ε else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    have hz : (∑ k : Fin K, if k = i then ε else if k = j then -ε else 0) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp [hij.symm, hrest]
    linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_cases hki : k = i
    · subst hki; exact hi
    · by_cases hkj : k = j
      · subst hkj; exact hj
      · simpa [q, hki, hkj] using hk
  · rcases h_hit with heq | heq
    · have hi' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, ↓reduceIte] at hi'
      linarith [hi'.2]
    · have hj' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, hij.symm, ↓reduceIte] at hj'
      linarith [hj'.1]

private lemma exists_few_interior_ge {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (thetaBar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (a : Fin A) {pHat zeta : Fin K → ℝ} :
    let l := contextConfLower pHat zeta; let u := contextConfUpper pHat zeta
    ∀ n : ℕ, ∀ p : Fin K → ℝ, (Finset.univ.filter fun k ↦ l k < p k ∧ p k < u k).card = n →
      p ∈ contextConfSet pHat zeta →
      ∃ q ∈ contextConfSet pHat zeta,
        (Finset.univ.filter fun k ↦ l k < q k ∧ q k < u k).card ≤ 1 ∧
        ucbContextObj phi V thetaBar r a p ≤ ucbContextObj phi V thetaBar r a q := by
  intro l u n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp
    by_cases hcard : (Finset.univ.filter fun k ↦ l k < p k ∧ p k < u k).card ≤ 1
    · exact ⟨p, hp, hcard, le_rfl⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hcard)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      obtain ⟨hp_bd, hp_sum⟩ := mem_contextConfSet_iff_bounds.mp hp
      set ε₁ := min (u i - p i) (p j - l j); set ε₂ := min (p i - l i) (u j - p j)
      have hε₁ : 0 < ε₁ := lt_min (sub_pos.mpr hi.2) (sub_pos.mpr hj.1)
      have hε₂ : 0 < ε₂ := lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hj.2)
      have hε_sum : 0 < ε₁ + ε₂ := add_pos hε₁ hε₂
      obtain ⟨h1_bd, h1_card⟩ := perturb_simplex_props hp_bd hp_sum hij hε₁ hi hj
        (min_le_left _ _) (min_le_right _ _) (min_choice _ _)
      obtain ⟨h2_bd, h2_card⟩ := perturb_simplex_props hp_bd hp_sum hij.symm hε₂ hj hi
        (min_le_right _ _) (min_le_left _ _) (or_comm.mp (min_choice _ _))
      rw [hn] at h1_card h2_card
      let pPlus : Fin K → ℝ := fun k ↦ p k + if k = i then ε₁ else if k = j then -ε₁ else 0
      let pMinus : Fin K → ℝ := fun k ↦ p k + if k = j then ε₂ else if k = i then -ε₂ else 0
      set α := ε₂ / (ε₁ + ε₂); set β := ε₁ / (ε₁ + ε₂)
      have hα : 0 ≤ α := div_nonneg hε₂.le hε_sum.le
      have hβ : 0 ≤ β := div_nonneg hε₁.le hε_sum.le
      have hp_eq : p = fun k ↦ α * pPlus k + β * pMinus k := by
        ext k; dsimp only [α, β, pPlus, pMinus]
        by_cases hki : k = i
        · simp only [hki, hij, ↓reduceIte]; field_simp [hε_sum.ne']; ring
        · by_cases hkj : k = j
          · simp only [hkj, hij.symm, ↓reduceIte]; field_simp [hε_sum.ne']; ring
          · simp only [hki, hkj, ↓reduceIte, add_zero]; field_simp [hε_sum.ne']; ring
      have hcomb := ucbContextObj_convex_comb phi hV thetaBar hr a hα hβ pPlus pMinus
      rw [← hp_eq] at hcomb
      have hαβ : α + β = 1 := by
        dsimp only [α, β]; rw [← add_div, add_comm, div_self hε_sum.ne']
      have hmax : ucbContextObj phi V thetaBar r a p ≤
          max (ucbContextObj phi V thetaBar r a pPlus)
            (ucbContextObj phi V thetaBar r a pMinus) := by
        linarith [mul_le_mul_of_nonneg_left (le_max_left (ucbContextObj phi V thetaBar r a pPlus)
            (ucbContextObj phi V thetaBar r a pMinus)) hα,
          mul_le_mul_of_nonneg_left (le_max_right (ucbContextObj phi V thetaBar r a pPlus)
            (ucbContextObj phi V thetaBar r a pMinus)) hβ,
          show (α + β) * max (ucbContextObj phi V thetaBar r a pPlus)
              (ucbContextObj phi V thetaBar r a pMinus) =
            max (ucbContextObj phi V thetaBar r a pPlus)
              (ucbContextObj phi V thetaBar r a pMinus) by rw [hαβ, one_mul]]
      rcases le_max_iff.mp hmax with hleft | hright
      · obtain ⟨q, hqm, hqc, hqo⟩ :=
          ih _ h1_card pPlus rfl (mem_contextConfSet_iff_bounds.mpr h1_bd)
        exact ⟨q, hqm, hqc, hleft.trans hqo⟩
      · obtain ⟨q, hqm, hqc, hqo⟩ :=
          ih _ h2_card pMinus rfl (mem_contextConfSet_iff_bounds.mpr h2_bd)
        exact ⟨q, hqm, hqc, hright.trans hqo⟩

/-- Finite-vertex attainment: for every `p ∈ contextConfSet pHat zeta` and action `a`, some
`vertexCandidate` remains in `contextConfSet pHat zeta` and achieves at least
`ucbContextObj ... a p`. -/
theorem exists_vertexCandidate_ge {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (thetaBar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (a : Fin A) {pHat zeta p : Fin K → ℝ} (hp : p ∈ contextConfSet pHat zeta) :
    ∃ kb : Fin K × (Fin K → Bool),
      vertexCandidate (contextConfLower pHat zeta) (contextConfUpper pHat zeta) kb ∈
          contextConfSet pHat zeta ∧
        ucbContextObj phi V thetaBar r a p ≤
          ucbContextObj phi V thetaBar r a
            (vertexCandidate (contextConfLower pHat zeta) (contextConfUpper pHat zeta) kb) := by
  classical
  obtain ⟨q, hq_mem, hq_card, hq_obj⟩ := exists_few_interior_ge phi hV thetaBar hr a _ p rfl hp
  obtain ⟨hq_bd, hq_sum⟩ := mem_contextConfSet_iff_bounds.mp hq_mem
  have hK_ne : Nonempty (Fin K) := by
    by_contra hK_emp; have : IsEmpty (Fin K) := not_nonempty_iff.mp hK_emp; simp at hq_sum
  let l := contextConfLower pHat zeta; let u := contextConfUpper pHat zeta
  let S_int : Finset (Fin K) := Finset.univ.filter fun k ↦ l k < q k ∧ q k < u k
  have hk₀_ex : ∃ k₀ : Fin K, ∀ k, k ≠ k₀ → ¬ (l k < q k ∧ q k < u k) := by
    rcases S_int.eq_empty_or_nonempty with hemp | ⟨k₀, hk₀⟩
    · refine ⟨Classical.arbitrary (Fin K), fun k _ hm ↦ ?_⟩
      have : k ∈ S_int := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hm⟩
      rw [hemp] at this; exact Finset.notMem_empty k this
    · exact ⟨k₀, fun k hne hm ↦ hne (Finset.card_le_one.mp hq_card k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hm⟩) k₀ hk₀)⟩
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  let b : Fin K → Bool := fun k ↦ decide (q k = u k)
  have h_bd_eq : ∀ k, k ≠ k₀ → (if b k then u k else l k) = q k := fun k hk ↦ by
    by_cases hku : q k = u k
    · simp [b, hku]
    · have hb : b k = false := by simp [b, hku]
      rcases lt_or_eq_of_le (hq_bd k).1 with hlt | heq
      · exact absurd ⟨hlt, lt_of_le_of_ne (hq_bd k).2 hku⟩ (hk₀ k hk)
      · rw [hb]; exact heq
  have hq_eq : vertexCandidate l u (k₀, b) = q := by
    ext k; by_cases hk : k = k₀
    · subst hk; rw [vertexCandidate_fst]
      rw [Finset.sum_congr rfl fun j hj ↦ h_bd_eq j (Finset.mem_erase.mp hj).1]
      linarith [Finset.add_sum_erase Finset.univ q (Finset.mem_univ k)]
    · rw [vertexCandidate_of_ne _ _ _ hk, h_bd_eq k hk]
  exact ⟨(k₀, b), by rw [hq_eq]; exact hq_mem, by rw [hq_eq]; exact hq_obj⟩

private def allBoolVecs : (K : ℕ) → List (Fin K → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (allBoolVecs k).map (Fin.cons false) ++ (allBoolVecs k).map (Fin.cons true)

private lemma mem_allBoolVecs : ∀ {K : ℕ} (b : Fin K → Bool), b ∈ allBoolVecs K
  | 0, b => by
    have hb : b = Fin.elim0 := funext fun i ↦ Fin.elim0 i; simp [allBoolVecs, hb]
  | k + 1, b => by
    have htail : Fin.tail b ∈ allBoolVecs k := mem_allBoolVecs (Fin.tail b)
    have hcons : Fin.cons (b 0) (Fin.tail b) = b := Fin.cons_self_tail b
    cases hb0 : b 0 <;> simp only [allBoolVecs, List.mem_append, List.mem_map]
    · exact Or.inl ⟨Fin.tail b, htail, by rw [← hb0, hcons]⟩
    · exact Or.inr ⟨Fin.tail b, htail, by rw [← hb0, hcons]⟩

private noncomputable def ucbContextStep {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (pHat zeta : Fin K → ℝ)
    (acc : Fin A × (Fin K → ℝ)) (x : Fin A × Fin K × (Fin K → Bool)) :
    Fin A × (Fin K → ℝ) :=
  let := Classical.propDecidable
  let q := vertexCandidate (contextConfLower pHat zeta) (contextConfUpper pHat zeta) x.2
  if q ∈ contextConfSet pHat zeta ∧ (acc.2 ∉ contextConfSet pHat zeta ∨
      ucbContextObj phi V thetaBar r acc.1 acc.2 < ucbContextObj phi V thetaBar r x.1 q)
  then (x.1, q) else acc

/-- Deterministic fold over `Fin A × Fin K × (Fin K → Bool)` returning the optimal action and
vertex distribution in `contextConfSet pHat zeta`. -/
noncomputable def ucbContextBestActionAndDist {K A d : ℕ} [NeZero A]
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (pHat zeta : Fin K → ℝ) :
    Fin A × (Fin K → ℝ) :=
  let cand := (List.finRange A).flatMap fun a ↦
    (List.finRange K).flatMap fun k₀ ↦ (allBoolVecs K).map fun b ↦ (a, k₀, b)
  cand.foldl (ucbContextStep phi V thetaBar r pHat zeta) (0, pHat)

/-- Closed-form ellipsoid maximizer `thetaBar + (r / ‖x‖_{V⁻¹}) V⁻¹ x` for `x = ∑ k, p_k φ(k, a)`,
totalized to `thetaBar` when `‖x‖_{V⁻¹} = 0` via real division by `0`. -/
noncomputable def ucbContextOptTheta {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (a : Fin A) (p : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  let x := ∑ k : Fin K, p k • phi k a
  thetaBar + (r / Matrix.quadNorm V⁻¹ x) • WithLp.toLp 2 (V⁻¹ *ᵥ x.ofLp)

theorem ucbContextOptTheta_def {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (a : Fin A) (p : Fin K → ℝ) :
    ucbContextOptTheta phi V thetaBar r a p =
      let x := ∑ k : Fin K, p k • phi k a
      thetaBar + (r / Matrix.quadNorm V⁻¹ x) • WithLp.toLp 2 (V⁻¹ *ᵥ x.ofLp) := by rfl

/-- Deterministic measurable maximizer `(aOpt, θOpt, pOpt)` over
`Fin A × ellipsoid × contextConfSet` for the joint UCB context-learning objective. -/
noncomputable def ucbContextBestTuple {K A d : ℕ} [NeZero A]
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (pHat zeta : Fin K → ℝ) :
    Fin A × EuclideanSpace ℝ (Fin d) × (Fin K → ℝ) :=
  let res := ucbContextBestActionAndDist phi V thetaBar r pHat zeta
  (res.1, ucbContextOptTheta phi V thetaBar r res.1 res.2, res.2)

theorem ucbContextBestTuple_def {K A d : ℕ} [NeZero A]
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (pHat zeta : Fin K → ℝ) :
    ucbContextBestTuple phi V thetaBar r pHat zeta =
      ( (ucbContextBestActionAndDist phi V thetaBar r pHat zeta).1,
        ucbContextOptTheta phi V thetaBar r
          (ucbContextBestActionAndDist phi V thetaBar r pHat zeta).1
          (ucbContextBestActionAndDist phi V thetaBar r pHat zeta).2,
        (ucbContextBestActionAndDist phi V thetaBar r pHat zeta).2 ) := by rfl

private lemma mem_cand_list {K A : ℕ} (a : Fin A) (kb : Fin K × (Fin K → Bool)) :
    (a, kb) ∈ (List.finRange A).flatMap fun a' ↦
      (List.finRange K).flatMap fun k₀ ↦ (allBoolVecs K).map fun b ↦ (a', k₀, b) := by
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨a, kb.1, kb.2, mem_allBoolVecs kb.2, rfl⟩

private lemma foldl_ucbContextStep_mono {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (pHat zeta : Fin K → ℝ)
    (L : List (Fin A × Fin K × (Fin K → Bool))) (init : Fin A × (Fin K → ℝ))
    (hinit : init.2 ∈ contextConfSet pHat zeta) :
    (L.foldl (ucbContextStep phi V thetaBar r pHat zeta) init).2 ∈ contextConfSet pHat zeta ∧
      ucbContextObj phi V thetaBar r init.1 init.2 ≤
        ucbContextObj phi V thetaBar r
          (L.foldl (ucbContextStep phi V thetaBar r pHat zeta) init).1
          (L.foldl (ucbContextStep phi V thetaBar r pHat zeta) init).2 := by
  induction L generalizing init with
  | nil => exact ⟨hinit, le_rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    let step := ucbContextStep phi V thetaBar r pHat zeta init x
    have hstep : step.2 ∈ contextConfSet pHat zeta ∧
        ucbContextObj phi V thetaBar r init.1 init.2 ≤
          ucbContextObj phi V thetaBar r step.1 step.2 := by
      dsimp only [step, ucbContextStep]; split_ifs with h
      · rcases h.2 with hnot | hlt
        · exact absurd hinit hnot
        · exact ⟨h.1, hlt.le⟩
      · exact ⟨hinit, le_rfl⟩
    obtain ⟨h1, h2⟩ := ih step hstep.1; exact ⟨h1, hstep.2.trans h2⟩

private lemma foldl_ucbContextStep_ge_of_mem {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (pHat zeta : Fin K → ℝ)
    (L : List (Fin A × Fin K × (Fin K → Bool))) (init : Fin A × (Fin K → ℝ))
    {y : Fin A × Fin K × (Fin K → Bool)} (hyL : y ∈ L)
    (hy_mem : vertexCandidate (contextConfLower pHat zeta) (contextConfUpper pHat zeta) y.2 ∈
      contextConfSet pHat zeta) :
    (L.foldl (ucbContextStep phi V thetaBar r pHat zeta) init).2 ∈ contextConfSet pHat zeta ∧
      ucbContextObj phi V thetaBar r y.1
          (vertexCandidate (contextConfLower pHat zeta) (contextConfUpper pHat zeta) y.2) ≤
        ucbContextObj phi V thetaBar r
          (L.foldl (ucbContextStep phi V thetaBar r pHat zeta) init).1
          (L.foldl (ucbContextStep phi V thetaBar r pHat zeta) init).2 := by
  induction L generalizing init with
  | nil => simp at hyL
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hyL with rfl | hyxs
    · let step := ucbContextStep phi V thetaBar r pHat zeta init y
      have hstep : step.2 ∈ contextConfSet pHat zeta ∧
          ucbContextObj phi V thetaBar r y.1
              (vertexCandidate (contextConfLower pHat zeta) (contextConfUpper pHat zeta) y.2) ≤
            ucbContextObj phi V thetaBar r step.1 step.2 := by
        dsimp only [step, ucbContextStep]; split_ifs with h
        · exact ⟨hy_mem, le_rfl⟩
        · push Not at h; exact ⟨(h hy_mem).1, (h hy_mem).2⟩
      obtain ⟨h1, h2⟩ := foldl_ucbContextStep_mono phi V thetaBar r pHat zeta xs step hstep.1
      exact ⟨h1, hstep.2.trans h2⟩
    · exact ih (ucbContextStep phi V thetaBar r pHat zeta init x) hyxs

private lemma ucbContextOptTheta_spec {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (thetaBar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (a : Fin A) (p : Fin K → ℝ) :
    Matrix.quadNorm V (ucbContextOptTheta phi V thetaBar r a p - thetaBar) ≤ r ∧
      inner ℝ (∑ k : Fin K, p k • phi k a) (ucbContextOptTheta phi V thetaBar r a p) =
        ucbContextObj phi V thetaBar r a p := by
  set x := ∑ k : Fin K, p k • phi k a
  rw [ucbContextOptTheta_def, ucbContextObj_def]; dsimp only
  change Matrix.quadNorm V (thetaBar + (r / Matrix.quadNorm V⁻¹ x) •
      WithLp.toLp 2 (V⁻¹ *ᵥ x.ofLp) - thetaBar) ≤ r ∧
    inner ℝ x (thetaBar + (r / Matrix.quadNorm V⁻¹ x) • WithLp.toLp 2 (V⁻¹ *ᵥ x.ofLp)) =
      inner ℝ x thetaBar + r * Matrix.quadNorm V⁻¹ x
  rw [add_sub_cancel_left]
  let _ := hV.isUnit.invertible
  set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (V⁻¹ *ᵥ x.ofLp)
  have hinner : inner ℝ x v = Matrix.quadNormSq V⁻¹ x := by
    rw [Matrix.quadNormSq_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, v]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnorm : Matrix.quadNorm V v = Matrix.quadNorm V⁻¹ x := by
    rw [Matrix.quadNorm_def, Matrix.quadNorm_def]; congr 1
    simp only [Matrix.quadNormSq_def, v, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
    exact dotProduct_comm _ _
  by_cases hq : Matrix.quadNorm V⁻¹ x = 0
  · have hx0 : x = 0 := by
      by_contra hne
      have hpos := Matrix.quadNormSq_pos_of_posDef hV.inv hne
      rw [Matrix.quadNorm_def, Real.sqrt_eq_zero (Matrix.quadNormSq_nonneg_of_posSemidef
        hV.inv.posSemidef x)] at hq; linarith
    simp [hx0, hr]
  · have hq_pos : 0 < Matrix.quadNorm V⁻¹ x :=
      lt_of_le_of_ne (Matrix.quadNorm_nonneg V⁻¹ x) (Ne.symm hq)
    exact ⟨by rw [Matrix.quadNorm_smul_right, hnorm, abs_of_nonneg (div_nonneg hr hq_pos.le),
      div_mul_cancel₀ _ hq],
      by rw [inner_add_right, inner_smul_right, hinner,
        ← Matrix.sq_quadNorm_of_posSemidef hV.inv.posSemidef x]; field_simp [hq]⟩

/-- Exact objective attainment identity `⟨∑ k, pOpt_k φ(k, aOpt), θOpt⟩ = ucbContextObj ...`. -/
theorem ucbContextBestTuple_obj_eq {K A d : ℕ} [NeZero A]
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (thetaBar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (pHat zeta : Fin K → ℝ) :
    let res := ucbContextBestTuple phi V thetaBar r pHat zeta
    inner ℝ (∑ k : Fin K, res.2.2 k • phi k res.1) res.2.1 =
      ucbContextObj phi V thetaBar r res.1 res.2.2 := by
  rw [ucbContextBestTuple_def]; exact (ucbContextOptTheta_spec phi hV thetaBar hr _ _).2

/-- Feasibility of `ucbContextBestTuple`: `θOpt` lies in the `r`-ellipsoid around `thetaBar` and
`pOpt` lies in `contextConfSet pHat zeta` whenever `contextConfSet pHat zeta` is nonempty. -/
theorem ucbContextBestTuple_mem {K A d : ℕ} [NeZero A]
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (thetaBar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    {pHat zeta : Fin K → ℝ} (hp_ne : (contextConfSet pHat zeta).Nonempty) :
    let res := ucbContextBestTuple phi V thetaBar r pHat zeta
    Matrix.quadNorm V (res.2.1 - thetaBar) ≤ r ∧ res.2.2 ∈ contextConfSet pHat zeta := by
  rw [ucbContextBestTuple_def]
  refine ⟨(ucbContextOptTheta_spec phi hV thetaBar hr _ _).1, ?_⟩
  obtain ⟨p₀, hp₀⟩ := hp_ne
  obtain ⟨kb, hkb_mem, _⟩ := exists_vertexCandidate_ge phi hV thetaBar hr 0 hp₀
  exact (foldl_ucbContextStep_ge_of_mem phi V thetaBar r pHat zeta _ (0, pHat)
    (mem_cand_list 0 kb) hkb_mem).1

/-- Global optimality of `ucbContextBestTuple` over `Fin A × ellipsoid × contextConfSet`. -/
theorem ucbContextBestTuple_isMax {K A d : ℕ} [NeZero A]
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (pHat zeta : Fin K → ℝ)
    (a : Fin A) (θ : EuclideanSpace ℝ (Fin d)) (p : Fin K → ℝ)
    (hθ : Matrix.quadNorm V (θ - thetaBar) ≤ r) (hp : p ∈ contextConfSet pHat zeta) :
    let res := ucbContextBestTuple phi V thetaBar r pHat zeta
    inner ℝ (∑ k, p k • phi k a) θ ≤ inner ℝ (∑ k, res.2.2 k • phi k res.1) res.2.1 := by
  have hr : 0 ≤ r := (Matrix.quadNorm_nonneg V (θ - thetaBar)).trans hθ
  set x := ∑ k : Fin K, p k • phi k a
  have hcs := Matrix.inner_le_quadNorm_mul_quadNorm_inv hV (θ - thetaBar) x
  have hinner_le : inner ℝ x θ ≤ ucbContextObj phi V thetaBar r a p := by
    have hsplit : inner ℝ x θ = inner ℝ x thetaBar + inner ℝ (θ - thetaBar) x := by
      calc inner ℝ x θ = inner ℝ x (thetaBar + (θ - thetaBar)) := by rw [add_sub_cancel]
        _ = inner ℝ x thetaBar + inner ℝ x (θ - thetaBar) := inner_add_right _ _ _
        _ = inner ℝ x thetaBar + inner ℝ (θ - thetaBar) x := by
          rw [real_inner_comm x (θ - thetaBar)]
    have habs : inner ℝ (θ - thetaBar) x ≤ r * Matrix.quadNorm V⁻¹ x :=
      (le_abs_self _).trans
        (hcs.trans (mul_le_mul_of_nonneg_right hθ (Matrix.quadNorm_nonneg V⁻¹ x)))
    rw [ucbContextObj_def]; linarith
  obtain ⟨kb, hkb_mem, hkb_ge⟩ := exists_vertexCandidate_ge phi hV thetaBar hr a hp
  have hfold := (foldl_ucbContextStep_ge_of_mem phi V thetaBar r pHat zeta _ (0, pHat)
    (mem_cand_list a kb) hkb_mem).2
  have hobj_eq := ucbContextBestTuple_obj_eq phi hV thetaBar hr pHat zeta
  rw [ucbContextBestTuple_def] at hobj_eq ⊢
  exact hinner_le.trans (hkb_ge.trans (hfold.trans_eq hobj_eq.symm))

section Measurability

private lemma euclideanSpace_sum_apply {K d : ℕ} (s : Finset (Fin K))
    (f : Fin K → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private lemma measurable_det_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) :
    Measurable[m] (fun ω ↦ (A ω).det) := by
  rw [show (fun ω ↦ (A ω).det) = fun ω ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A ω (σ i) i from
    funext fun ω ↦ Matrix.det_apply' (A ω)]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i)

private lemma measurable_matrix_inv_entry {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} (hV : Measurable[m] V) (i j : Fin d) :
    Measurable[m] (fun ω ↦ (V ω)⁻¹ i j) := by
  have hV_e : ∀ r c : Fin d, Measurable[m] (fun ω ↦ V ω r c) := fun r c ↦
    (@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ r c).comp hV
  have hadj : Measurable[m] (fun ω ↦ (V ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_det_of_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [measurable_const]
    · simpa [Matrix.updateRow_ne hr] using hV_e r c
  rw [show (fun ω ↦ (V ω)⁻¹ i j) = fun ω ↦ (V ω).det⁻¹ * (V ω).adjugate i j from funext fun ω ↦
    by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact (measurable_det_of_entries hV_e).inv.mul hadj

private lemma measurable_weighted_feature_coord {Ω : Type*} {m : MeasurableSpace Ω} {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {a : Ω → Fin A} {p : Ω → Fin K → ℝ}
    (ha : Measurable[m] a) (hp : Measurable[m] p) (i : Fin d) :
    Measurable[m] (fun ω ↦ (∑ k : Fin K, p ω k • phi k (a ω)) i) := by
  simp_rw [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).comp hp).mul
    ((Measurable.of_discrete : Measurable fun b : Fin A ↦ (phi k b) i).comp ha)

private lemma measurable_quadNorm_inv_weighted {Ω : Type*} {m : MeasurableSpace Ω} {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Ω → Matrix (Fin d) (Fin d) ℝ}
    {a : Ω → Fin A} {p : Ω → Fin K → ℝ}
    (hV : Measurable[m] V) (ha : Measurable[m] a) (hp : Measurable[m] p) :
    Measurable[m] (fun ω ↦ Matrix.quadNorm (V ω)⁻¹ (∑ k : Fin K, p ω k • phi k (a ω))) := by
  simp only [Matrix.quadNorm_def, Matrix.quadNormSq_def, dotProduct, Matrix.mulVec]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_weighted_feature_coord phi ha hp i).mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_matrix_inv_entry hV i j).mul
          (measurable_weighted_feature_coord phi ha hp j))).sqrt

private lemma measurable_ucbContextObj {Ω : Type*} {m : MeasurableSpace Ω} {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Ω → Matrix (Fin d) (Fin d) ℝ}
    {thetaBar : Ω → EuclideanSpace ℝ (Fin d)} {r : Ω → ℝ} {a : Ω → Fin A} {p : Ω → Fin K → ℝ}
    (hV : Measurable[m] V) (hthetaBar : Measurable[m] thetaBar) (hr : Measurable[m] r)
    (ha : Measurable[m] a) (hp : Measurable[m] p) :
    Measurable[m] (fun ω ↦ ucbContextObj phi (V ω) (thetaBar ω) (r ω) (a ω) (p ω)) := by
  have hinner : Measurable[m]
      (fun ω ↦ inner ℝ (∑ k : Fin K, p ω k • phi k (a ω)) (thetaBar ω)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).comp hthetaBar).mul
        (measurable_weighted_feature_coord phi ha hp i)
  simp_rw [ucbContextObj_def]
  exact hinner.add (hr.mul (measurable_quadNorm_inv_weighted phi hV ha hp))

private lemma measurableSet_mem_contextConfSet {Ω : Type*} {m : MeasurableSpace Ω} {K : ℕ}
    {p pHat zeta : Ω → Fin K → ℝ}
    (hp : Measurable[m] p) (hpHat : Measurable[m] pHat) (hzeta : Measurable[m] zeta) :
    MeasurableSet[m] {ω | p ω ∈ contextConfSet (pHat ω) (zeta ω)} := by
  rw [show {ω | p ω ∈ contextConfSet (pHat ω) (zeta ω)} =
      (⋂ k : Fin K, {ω | 0 ≤ p ω k} ∩ {ω | p ω k ≤ 1}) ∩ {ω | ∑ k : Fin K, p ω k = 1} ∩
        ⋂ k : Fin K, {ω | |p ω k - pHat ω k| ≤ zeta ω k} by
    ext ω; simp [Set.mem_iInter, Set.mem_inter_iff]; tauto]
  refine ((MeasurableSet.iInter fun k ↦ ?_).inter ?_).inter (MeasurableSet.iInter fun k ↦ ?_)
  · have hpk : Measurable[m] (fun ω ↦ p ω k) := (measurable_pi_apply k).comp hp
    exact (measurableSet_le measurable_const hpk).inter (measurableSet_le hpk measurable_const)
  · exact (Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_pi_apply k).comp hp) (measurableSet_singleton (1 : ℝ))
  · exact measurableSet_le (continuous_abs.measurable.comp (((measurable_pi_apply k).comp hp).sub
      ((measurable_pi_apply k).comp hpHat))) ((measurable_pi_apply k).comp hzeta)

private lemma measurable_ucbContextStep {Ω : Type*} {m : MeasurableSpace Ω} {K A d : ℕ}
    (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)) {V : Ω → Matrix (Fin d) (Fin d) ℝ}
    {thetaBar : Ω → EuclideanSpace ℝ (Fin d)} {r : Ω → ℝ} {pHat zeta : Ω → Fin K → ℝ}
    (hV : Measurable[m] V) (hthetaBar : Measurable[m] thetaBar) (hr : Measurable[m] r)
    (hpHat : Measurable[m] pHat) (hzeta : Measurable[m] zeta)
    (x : Fin A × Fin K × (Fin K → Bool)) {acc1 : Ω → Fin A} {acc2 : Ω → Fin K → ℝ}
    (hacc1 : Measurable[m] acc1) (hacc2 : Measurable[m] acc2) :
    let step := fun ω ↦ ucbContextStep phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω)
      (acc1 ω, acc2 ω) x
    Measurable[m] (fun ω ↦ (step ω).1) ∧ Measurable[m] (fun ω ↦ (step ω).2) := by
  classical
  let q : Ω → Fin K → ℝ := fun ω ↦
    vertexCandidate (contextConfLower (pHat ω) (zeta ω))
      (contextConfUpper (pHat ω) (zeta ω)) x.2
  have hq : Measurable[m] q := measurable_pi_iff.mpr fun k ↦ by
    have hl : ∀ j, Measurable[m] (fun ω ↦ contextConfLower (pHat ω) (zeta ω) j) := fun j ↦
      measurable_const.max (((measurable_pi_apply j).comp hpHat).sub
        ((measurable_pi_apply j).comp hzeta))
    have hu : ∀ j, Measurable[m] (fun ω ↦ contextConfUpper (pHat ω) (zeta ω) j) := fun j ↦
      measurable_const.min (((measurable_pi_apply j).comp hpHat).add
        ((measurable_pi_apply j).comp hzeta))
    dsimp only [q, vertexCandidate]
    by_cases hk : k = x.2.1
    · simp only [hk, ↓reduceIte]
      exact measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ by
        cases x.2.2 j <;> [exact hl j; exact hu j])
    · simp only [hk, ↓reduceIte]; cases x.2.2 k <;> [exact hl k; exact hu k]
  let cond : Ω → Prop := fun ω ↦ q ω ∈ contextConfSet (pHat ω) (zeta ω) ∧
    (acc2 ω ∉ contextConfSet (pHat ω) (zeta ω) ∨
      ucbContextObj phi (V ω) (thetaBar ω) (r ω) (acc1 ω) (acc2 ω) <
        ucbContextObj phi (V ω) (thetaBar ω) (r ω) x.1 (q ω))
  have hcond : MeasurableSet[m] {ω | cond ω} :=
    (measurableSet_mem_contextConfSet hq hpHat hzeta).inter
      ((measurableSet_mem_contextConfSet hacc2 hpHat hzeta).compl.union
        (measurableSet_lt (measurable_ucbContextObj phi hV hthetaBar hr hacc1 hacc2)
          (measurable_ucbContextObj phi hV hthetaBar hr measurable_const hq)))
  refine ⟨?_, ?_⟩
  · rw [show (fun ω ↦ (ucbContextStep phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω)
        (acc1 ω, acc2 ω) x).1) = fun ω ↦ if cond ω then x.1 else acc1 ω from funext fun ω ↦ by
      dsimp only [ucbContextStep, cond]; split_ifs <;> rfl]
    exact Measurable.ite hcond measurable_const hacc1
  · rw [show (fun ω ↦ (ucbContextStep phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω)
        (acc1 ω, acc2 ω) x).2) = fun ω ↦ if cond ω then q ω else acc2 ω from funext fun ω ↦ by
      dsimp only [ucbContextStep, cond]; split_ifs <;> rfl]
    exact Measurable.ite hcond hq hacc2

end Measurability

/-- Measurability of all three components `(aOpt, θOpt, pOpt)` of `ucbContextBestTuple` whenever
`(V, thetaBar, r, pHat, zeta)` are `m`-measurable. -/
theorem measurable_ucbContextBestTuple {Ω : Type*} {m : MeasurableSpace Ω}
    {K A d : ℕ} [NeZero A] (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d))
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {thetaBar : Ω → EuclideanSpace ℝ (Fin d)}
    {r : Ω → ℝ} {pHat zeta : Ω → Fin K → ℝ}
    (hV : Measurable[m] V) (hthetaBar : Measurable[m] thetaBar) (hr : Measurable[m] r)
    (hpHat : Measurable[m] pHat) (hzeta : Measurable[m] zeta) :
    let res := fun ω ↦ ucbContextBestTuple phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω)
    Measurable[m] (fun ω ↦ (res ω).1) ∧ Measurable[m] (fun ω ↦ (res ω).2.1) ∧
      Measurable[m] (fun ω ↦ (res ω).2.2) := by
  have hfold : ∀ (L : List (Fin A × Fin K × (Fin K → Bool)))
      (init1 : Ω → Fin A) (init2 : Ω → Fin K → ℝ),
      Measurable[m] init1 → Measurable[m] init2 →
      let out := fun ω ↦
        L.foldl (ucbContextStep phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω))
          (init1 ω, init2 ω)
      Measurable[m] (fun ω ↦ (out ω).1) ∧ Measurable[m] (fun ω ↦ (out ω).2) := by
    intro L; induction L with
    | nil => intro i1 i2 hi1 hi2; exact ⟨hi1, hi2⟩
    | cons x xs ih =>
      intro i1 i2 hi1 hi2
      obtain ⟨s1, s2⟩ := measurable_ucbContextStep phi hV hthetaBar hr hpHat hzeta x hi1 hi2
      exact ih _ _ s1 s2
  obtain ⟨haOpt, hpOpt⟩ := hfold _ (fun _ ↦ (0 : Fin A)) pHat measurable_const hpHat
  let aOpt := fun ω ↦
    (ucbContextBestActionAndDist phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω)).1
  let pOpt := fun ω ↦
    (ucbContextBestActionAndDist phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω)).2
  have hθOpt : Measurable[m]
      (fun ω ↦ ucbContextOptTheta phi (V ω) (thetaBar ω) (r ω) (aOpt ω) (pOpt ω)) := by
    have hcoeff : Measurable[m] (fun ω ↦
        r ω / Matrix.quadNorm (V ω)⁻¹ (∑ k : Fin K, pOpt ω k • phi k (aOpt ω))) :=
      hr.div (measurable_quadNorm_inv_weighted phi hV haOpt hpOpt)
    have hcoord : ∀ i : Fin d, Measurable[m] (fun ω ↦
        (ucbContextOptTheta phi (V ω) (thetaBar ω) (r ω) (aOpt ω) (pOpt ω)) i) := fun i ↦ by
      simp only [ucbContextOptTheta_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct]
      exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).comp hthetaBar).add
        (hcoeff.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_matrix_inv_entry hV i j).mul
            (measurable_weighted_feature_coord phi haOpt hpOpt j)))
    rw [show (fun ω ↦ ucbContextOptTheta phi (V ω) (thetaBar ω) (r ω) (aOpt ω) (pOpt ω)) =
        fun ω ↦ WithLp.toLp 2 (fun i ↦
          (ucbContextOptTheta phi (V ω) (thetaBar ω) (r ω) (aOpt ω) (pOpt ω)) i) from rfl]
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hcoord)
  simp only [ucbContextBestTuple_def]; exact ⟨haOpt, hθOpt, hpOpt⟩

/-- Product-space measurability of `ucbContextBestTuple`. -/
theorem measurable_ucbContextBestTuple_prod {Ω : Type*} {m : MeasurableSpace Ω}
    {K A d : ℕ} [NeZero A] (phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d))
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {thetaBar : Ω → EuclideanSpace ℝ (Fin d)}
    {r : Ω → ℝ} {pHat zeta : Ω → Fin K → ℝ}
    (hV : Measurable[m] V) (hthetaBar : Measurable[m] thetaBar) (hr : Measurable[m] r)
    (hpHat : Measurable[m] pHat) (hzeta : Measurable[m] zeta) :
    Measurable[m]
      (fun ω ↦ ucbContextBestTuple phi (V ω) (thetaBar ω) (r ω) (pHat ω) (zeta ω)) := by
  obtain ⟨h1, h2, h3⟩ := measurable_ucbContextBestTuple phi hV hthetaBar hr hpHat hzeta
  exact h1.prodMk (h2.prodMk h3)

end ContextConfidencePolytope

end Papers.arxiv_2305_18511

end
