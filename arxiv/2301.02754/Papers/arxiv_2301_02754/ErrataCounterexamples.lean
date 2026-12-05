module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Frequency-Based Optimal Portfolio with Transaction Costs", arXiv:2301.02754 (v1),
   https://arxiv.org/abs/2301.02754, DOI: https://doi.org/10.1109/LCSYS.2023.3334951. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02754.ApproxOptimality
public import Papers.arxiv_2301_02754.DominanceAndSurvival
public import Papers.arxiv_2301_02754.TwoAssetExamples

/-!
# Counterexamples to Unqualified Dominance and Cutoff Statements

This module constructs machine-checked counterexamples on infinite-product Bernoulli probability
spaces `(ℕ → Bool, iidBernoulliMeasure p)` satisfying all Section 2 standing assumptions of Hsieh
and Wong (`arXiv:2301.02754v1`) to witness four statement discrepancies in the source:

1. **Dominance lemma without survival positivity**:
   - `Papers.arxiv_2301_02754.dominanceCounterexampleMeasure` and
     `Papers.arxiv_2301_02754.dominanceCounterexampleReturn`: an i.i.d. two-asset market ($m = 2$,
     $n = 1$, riskless cash $r_f = 0$ with $c_0 = 0$, and risky asset with returns $3/2$ w.p.
     $9/10$ and $-1/2$ w.p. $1/10$, transaction cost $c_1 = 3/5$) satisfying all Section 2 standing
     assumptions (`Papers.arxiv_2301_02754.dominanceCounterexample_isSection2Market`) and the
     dominance ratio condition
     $\mathbb{E}[(1 + \widetilde{\mathcal{X}}_{1,0}) / (1 + \widetilde{\mathcal{X}}_{1,1})] =
     -10/19 \le 1$, yet `Pi.single 1 1` survives only with probability $9/10$
     (`Papers.arxiv_2301_02754.counterexample_dominance_fails_survival`), suffers negative account
     value with probability $1/10$, and fails log-admissibility.
   - `Papers.arxiv_2301_02754.dominanceTotalizedCounterexampleReturn` and
     `Papers.arxiv_2301_02754.counterexample_dominance_totalized_log`: adjusting the downside
     return to $-4001/10000 > -1$ yields a negative fee-adjusted gross return $-1/10000$ w.p.
     $1/10$ where all Section 2 standing assumptions and the dominance ratio inequality hold, yet
     even under totalized real logarithm `reducedFreqELG` at `Pi.single 1 1` is strictly less than
     at riskless cash `Pi.single 0 1`.

2. **Two-asset cutoff discrepancy (`\label{example: two asset toy example}`, $n = 1$)**:
   - `Papers.arxiv_2301_02754.twoAssetCutoffCounterexampleMeasure`,
     `Papers.arxiv_2301_02754.twoAssetCutoffReturn`, and
     `Papers.arxiv_2301_02754.counterexample_twoAsset_n1_approx_vs_exact`: at $c_1 = 1/10$ and
     $p = 4/5 = (4 c_1^2 + 8 c_1 + 3)/(4 + 8 c_1)$, all Section 2 standing assumptions hold, and the
     pure risky portfolio `Pi.single 1 1` satisfies `IsApproxLogOptimalKKT` and maximizes
     `approxFreqELG` on `unitSimplex 2`, yet fails to maximize `reducedFreqELG` (and `freqELG`)
     because `![1 / 6, 5 / 6] ∈ unitSimplex 2` achieves strictly higher expected logarithmic
     growth.

3. **Remark 3.1(i) asymptotic buy-and-hold survival bound (`main_arxiv.tex:446`)**:
   - `Papers.arxiv_2301_02754.counterexample_remark31_asymptotic_strict`: for every
     $c_i \in (0, 1)$ and every rebalancing horizon $n \ge 1$, the survival threshold satisfies
     $c_i^{1/n} - 1 < 0$, so $X_{\min, 0} = 0$ (which violates $X_{\min, 0} > 0$) satisfies the
     threshold condition and riskless cash `Pi.single 0 1` survives with probability $1$ on
     `Papers.arxiv_2301_02754.dominanceCounterexampleMeasure` for all $n \ge 1$.

4. **Two-asset discrepancy (`\label{example: two asset toy example}`, $n = 2$, $c_2 = 0$)**:
   - `Papers.arxiv_2301_02754.twoAssetN2CounterexampleMeasure` and
     `Papers.arxiv_2301_02754.counterexample_twoAsset_n2_approx_vs_exact`: at $c_2 = 0$ and
     $p = 2/3 \in (1/2, 3/4)$, all Section 2 standing assumptions hold, and the quadratic
     approximation weight `twoAssetApproxOptWeightTwo 0 (2 / 3) = ![61 / 113, 52 / 113]`
     maximizes `approxFreqELG` on `unitSimplex 2`, yet fails to maximize `reducedFreqELG` (and
     `freqELG`) because `![1 / 3, 2 / 3] ∈ unitSimplex 2` achieves strictly higher expected
     logarithmic growth.

## Main declarations

* `Papers.arxiv_2301_02754.IsSection2TwoAssetMarket`
* `Papers.arxiv_2301_02754.dominanceCounterexampleMeasure`
* `Papers.arxiv_2301_02754.dominanceCounterexampleReturn`
* `Papers.arxiv_2301_02754.dominanceCounterexample_isSection2Market`
* `Papers.arxiv_2301_02754.dominanceCounterexample_ratio_eq`
* `Papers.arxiv_2301_02754.counterexample_dominance_fails_survival`
* `Papers.arxiv_2301_02754.dominanceCounterexample_bankruptcy_prob`
* `Papers.arxiv_2301_02754.dominanceCounterexample_cash_survival`
* `Papers.arxiv_2301_02754.dominanceCounterexample_not_mem_logAdmissibleSimplex`
* `Papers.arxiv_2301_02754.counterexample_dominance_without_survival`
* `Papers.arxiv_2301_02754.dominanceTotalizedCounterexampleReturn`
* `Papers.arxiv_2301_02754.counterexample_dominance_totalized_log`
* `Papers.arxiv_2301_02754.twoAssetCutoffCounterexampleMeasure`
* `Papers.arxiv_2301_02754.twoAssetCutoffReturn`
* `Papers.arxiv_2301_02754.twoAssetCutoff_isSection2Market`
* `Papers.arxiv_2301_02754.counterexample_twoAsset_n1_approx_vs_exact`
* `Papers.arxiv_2301_02754.counterexample_remark31_asymptotic_strict`
* `Papers.arxiv_2301_02754.twoAssetN2CounterexampleMeasure`
* `Papers.arxiv_2301_02754.counterexample_twoAsset_n2_approx_vs_exact`

## Source correspondence

Anchored to `main_arxiv.tex` (`arXiv:2301.02754v1`):
* `\label{lemma: dominance theorem with costs}`: `dominanceCounterexampleMeasure`,
  `dominanceCounterexampleReturn`, `dominanceCounterexample_ratio_eq`,
  `counterexample_dominance_fails_survival`,
  `dominanceCounterexample_not_mem_logAdmissibleSimplex`,
  `counterexample_dominance_without_survival`,
  `dominanceTotalizedCounterexampleReturn`, `counterexample_dominance_totalized_log`.
* `\label{example: two asset toy example}` ($n = 1$): `twoAssetCutoffCounterexampleMeasure`,
  `twoAssetCutoffReturn`, `counterexample_twoAsset_n1_approx_vs_exact`.
* Remark 3.1(i) (`main_arxiv.tex`, line 446): `counterexample_remark31_asymptotic_strict`.
* `\label{example: two asset toy example}` ($n = 2$, Eq. (14) and $c_2 = 0$, lines 598–614):
  `twoAssetN2CounterexampleMeasure`, `counterexample_twoAsset_n2_approx_vs_exact`.

## Formalization Notes

1. In `\label{lemma: dominance theorem with costs}`, the ratio condition
   $\mathbb{E}[(1 + \widetilde{\mathcal{X}}_{n,i}) / (1 + \widetilde{\mathcal{X}}_{n,j})] \le 1$
   is stated without requiring almost-sure survival positivity
   $1 + \widetilde{\mathcal{X}}_{n,j} > 0$ (or $(1 + X_{\min, j})^n > c_j$). When
   $1 + \widetilde{\mathcal{X}}_{n,j}$ takes negative values with positive probability, the ratio
   expectation can be $\le 1$ while $K^* = e_j$ suffers bankruptcy with positive probability and
   achieves strictly lower expected logarithmic growth than cash.
2. In `\label{example: two asset toy example}` ($n = 1$), the threshold
   $p \ge (4 c_2^2 + 8 c_2 + 3) / (4 + 8 c_2)$ characterizes when the quadratic approximation
   $\widehat{K}^*$ reaches $(0, 1)$, whereas the true log-optimal portfolio remains interior until
   the dominance threshold $p \ge (3 + 4 c_2 - 4 c_2^2) / 4$. At $c_2 = 1/10$ and $p = 4/5$,
   $\widehat{K}^* = (0, 1)$ is optimal for `approxFreqELG` while $K = (1/6, 5/6)$ achieves strictly
   greater `reducedFreqELG`.
3. In Remark 3.1(i) (`main_arxiv.tex`, line 446), the asymptotic limit as $n \to \infty$ of
   $X_{\min, i} > c_i^{1/n} - 1$ is stated as $X_{\min, i} > 0$. Because $c_i^{1/n} - 1 < 0$ for
   all $c_i \in (0, 1)$ and $n \ge 1$, the boundary value $X_{\min, i} = 0$ also satisfies
   $X_{\min, i} > c_i^{1/n} - 1$ for every $n \ge 1$ and yields almost-sure survival for riskless
   cash.
4. In `\label{example: two asset toy example}` ($n = 2$, Equation (14) and line 614), the source
   claims $K_2^* = \widehat{K}_2^*$ on $(1/2 + c_2, p_{\mathrm{dom}}(c_2))$ and explicitly
   $K_2^* = (16 p^2 + 16 p - 12) / (32 p^2 - 16 p + 9)$ for $c_2 = 0$ on $(1/2, 3/4)$. At
   $c_2 = 0$ and $p = 2/3 \in (1/2, 3/4)$, $\widehat{K}^* = (61/113, 52/113)$ maximizes
   `approxFreqELG` whereas $K = (1/3, 2/3)$ achieves strictly greater `reducedFreqELG`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2301_02754

/-! ### Standing assumptions and Bernoulli infinite-product helpers -/

section MarketAndBernoulliHelpers

/-- Standing assumptions of Section 2 for a two-asset discrete-time market on `(Ω, P)` with
initial account value `V₀`, initial prices `S₀`, per-period returns `X`, per-period bounds
`X_min, X_max`, transaction costs `c`, and transaction cost cap `c_max`. -/
def IsSection2TwoAssetMarket {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V₀ : ℝ) (S₀ : Fin 2 → ℝ) (X : ℕ → Ω → Fin 2 → ℝ) (X_min X_max c : Fin 2 → ℝ)
    (c_max : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    0 < V₀ ∧
    (∀ i : Fin 2, 0 < S₀ i) ∧
    (∀ k ω, X k ω 0 = 0) ∧
    (∀ k, Measurable (X k)) ∧
    ProbabilityTheory.iIndepFun X P ∧
    (∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P) ∧
    (∀ i : Fin 2, -1 < X_min i) ∧
    (∀ k ω (i : Fin 2), X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i) ∧
    0 < c_max ∧
    c_max < 1 ∧
    (∀ i : Fin 2, 0 ≤ c i ∧ c i ≤ c_max)

/-- Definitional characterization of `IsSection2TwoAssetMarket`. -/
@[simp, grind =]
theorem isSection2TwoAssetMarket_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V₀ : ℝ) (S₀ : Fin 2 → ℝ) (X : ℕ → Ω → Fin 2 → ℝ) (X_min X_max c : Fin 2 → ℝ)
    (c_max : ℝ) :
    IsSection2TwoAssetMarket P V₀ S₀ X X_min X_max c c_max ↔
      IsProbabilityMeasure P ∧
        0 < V₀ ∧
        (∀ i : Fin 2, 0 < S₀ i) ∧
        (∀ k ω, X k ω 0 = 0) ∧
        (∀ k, Measurable (X k)) ∧
        ProbabilityTheory.iIndepFun X P ∧
        (∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P) ∧
        (∀ i : Fin 2, -1 < X_min i) ∧
        (∀ k ω (i : Fin 2), X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i) ∧
        0 < c_max ∧
        c_max < 1 ∧
        (∀ i : Fin 2, 0 ≤ c i ∧ c i ≤ c_max) :=
  Iff.rfl

private lemma measurable_boolFn {α : Type*} [MeasurableSpace α] (f : Bool → α) :
    Measurable f :=
  measurable_of_countable f

private lemma isSection2TwoAssetMarket_of_bernoulli
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {r_true r_false x_min x_max c₁ c_max : ℝ}
    (hx_min : -1 < x_min)
    (h_false : x_min ≤ r_false ∧ r_false ≤ x_max)
    (h_true : x_min ≤ r_true ∧ r_true ≤ x_max)
    (hc_max0 : 0 < c_max)
    (hc_max : c_max < 1)
    (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ c_max) :
    IsSection2TwoAssetMarket
      (iidBernoulliMeasure p)
      1 ![1, 1]
      (fun (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) ↦
        if i = 0 then 0 else if ω k then r_true else r_false)
      ![0, x_min] ![0, x_max] ![0, c₁] c_max := by
  let _ : IsProbabilityMeasure (iidBernoulliMeasure p) :=
    isProbabilityMeasure_iidBernoulliMeasure hp hp1
  let g : Bool → Fin 2 → ℝ := fun b i ↦ if i = 0 then (0 : ℝ) else if b then r_true else r_false
  have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ measurable_boolFn _
  rw [isSection2TwoAssetMarket_iff]
  refine ⟨inferInstance, zero_lt_one, ?_, fun k ω ↦ rfl, fun k ↦ ?_, ?_, fun k ↦ ?_,
    ?_, fun k ω i ↦ ?_, hc_max0, hc_max, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨zero_lt_one, zero_lt_one⟩
  · exact hg.comp (measurable_pi_apply k)
  · exact (iIndepFun_iidBernoulli hp hp1).comp (fun _ ↦ g) (fun _ ↦ hg)
  · exact (identDistrib_iidBernoulli hp hp1 k 0).comp hg
  · rw [Fin.forall_fin_two]
    exact ⟨by norm_num, hx_min⟩
  · fin_cases i
    · simp
    · cases hωk : ω k
      · simp [h_false.1, h_false.2]
      · simp [h_true.1, h_true.2]
  · rw [Fin.forall_fin_two]
    exact ⟨⟨le_rfl, le_trans hc₁.1 hc₁.2⟩, hc₁⟩

private lemma bernoulliBoolMeasure_true (p : ℝ) :
    bernoulliBoolMeasure p {b : Bool | b = true} = ENNReal.ofReal p := by
  rw [bernoulliBoolMeasure_apply]
  simp

private lemma bernoulliBoolMeasure_false (p : ℝ) :
    bernoulliBoolMeasure p {b : Bool | b = false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliBoolMeasure_apply]
  simp

private lemma measure_iidBernoulli_eval_zero (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : Bool → Prop) :
    iidBernoulliMeasure p {ω | Q (ω 0)} = bernoulliBoolMeasure p {b | Q b} := by
  let _ : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp hp1
  have hpre : {ω : ℕ → Bool | Q (ω 0)} = (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b : Bool | Q b} := rfl
  rw [hpre, iidBernoulliMeasure_def,
    ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
    Measure.infinitePi_map_eval]

private lemma feeAdjustedGrossReturn_one_eq {Ω : Type*} {m : ℕ}
    (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (i : Fin m) (ω : Ω) :
    feeAdjustedGrossReturn X c 1 i ω = 1 + X 0 ω i - c i := by
  rw [feeAdjustedGrossReturn_eq_prod_sub, Finset.range_one, Finset.prod_singleton]

private lemma feeAdjustedReturn_one_eq {Ω : Type*} {m : ℕ}
    (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (i : Fin m) (ω : Ω) :
    feeAdjustedReturn X c 1 i ω = X 0 ω i - c i := by
  rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.range_one, Finset.prod_singleton]
  ring

private lemma reducedFreqELG_single_one {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (i : Fin m) :
    reducedFreqELG P X (Pi.single i 1) c 1 =
      ∫ ω, Real.log (1 + X 0 ω i - c i) ∂P := by
  rw [reducedFreqELG_def, Nat.cast_one, div_one, one_mul, ProbabilityTheory.expectedLogGrowth_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  rw [ProbabilityTheory.portfolioLogGrowth_apply, ProbabilityTheory.portfolioGrossReturn_single,
    feeAdjustedGrossReturn_one_eq]

end MarketAndBernoulliHelpers

/-! ### Counterexample 1: Dominance lemma without survival positivity -/

section Counterexample1

/-- Infinite-product Bernoulli probability measure on `ℕ → Bool` with per-period success
probability `9 / 10`. -/
noncomputable def dominanceCounterexampleMeasure : Measure (ℕ → Bool) :=
  iidBernoulliMeasure (9 / 10)

/-- Definitional unfolding of `dominanceCounterexampleMeasure`. -/
theorem dominanceCounterexampleMeasure_def :
    dominanceCounterexampleMeasure = iidBernoulliMeasure (9 / 10) :=
  rfl

/-- `dominanceCounterexampleMeasure` is a probability measure. -/
instance isProbabilityMeasure_dominanceCounterexampleMeasure :
    IsProbabilityMeasure dominanceCounterexampleMeasure :=
  isProbabilityMeasure_iidBernoulliMeasure (by norm_num) (by norm_num)

/-- Two-asset per-period return process on `ℕ → Bool`: asset `0` is riskless cash (`0`), while
asset `1` returns `3 / 2` on `true` and `-(1 / 2)` on `false`. -/
noncomputable def dominanceCounterexampleReturn (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else if ω k then 3 / 2 else -(1 / 2)

/-- Functional definitional identity for `dominanceCounterexampleReturn`. -/
theorem dominanceCounterexampleReturn_def :
    dominanceCounterexampleReturn =
      fun (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) ↦
        if i = 0 then 0 else if ω k then 3 / 2 else -(1 / 2) :=
  rfl

/-- Pointwise evaluation of `dominanceCounterexampleReturn`. -/
@[simp, grind =]
theorem dominanceCounterexampleReturn_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) :
    dominanceCounterexampleReturn k ω i =
      if i = 0 then 0 else if ω k then 3 / 2 else -(1 / 2) :=
  rfl

/-- Verification of all Section 2 standing assumptions for `dominanceCounterexampleReturn` under
`dominanceCounterexampleMeasure` with `V₀ = 1`, `S₀ = ![1, 1]`, `X_min = ![0, -(1 / 2)]`,
`X_max = ![0, 3 / 2]`, `c = ![0, 3 / 5]`, and `c_max = 3 / 5`. -/
theorem dominanceCounterexample_isSection2Market :
    IsSection2TwoAssetMarket dominanceCounterexampleMeasure 1 ![1, 1]
      dominanceCounterexampleReturn ![0, -(1 / 2)] ![0, 3 / 2] ![0, 3 / 5] (3 / 5) := by
  rw [dominanceCounterexampleMeasure_def, dominanceCounterexampleReturn_def]
  exact isSection2TwoAssetMarket_of_bernoulli (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Verification of the explicit dominance ratio condition for asset `j = 1` against cash `i = 0`
in `dominanceCounterexampleReturn` with `c = ![0, 3 / 5]`: the ratio expectation equals
`-(10 / 19) ≤ 1`. -/
theorem dominanceCounterexample_ratio_eq :
    ∫ ω, feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 0 ω /
        feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 1 ω
      ∂dominanceCounterexampleMeasure = -(10 / 19) := by
  let F : Bool → ℝ := fun b ↦ (1 : ℝ) / (if b then 19 / 10 else -(1 / 10))
  have hfun :
      (fun ω ↦ feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 0 ω /
        feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 1 ω) =
      fun ω ↦ F (ω 0) := by
    ext ω
    rw [feeAdjustedGrossReturn_one_eq, feeAdjustedGrossReturn_one_eq]
    cases h0 : ω 0 <;> simp only [F, dominanceCounterexampleReturn_apply, h0] <;> norm_num
  rw [hfun, dominanceCounterexampleMeasure_def,
    integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
  norm_num [F]

/-- The dominance ratio inequality `≤ 1` holds for `dominanceCounterexampleReturn`. -/
theorem dominanceCounterexample_ratio_le :
    ∫ ω, feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 0 ω /
        feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 1 ω
      ∂dominanceCounterexampleMeasure ≤ 1 := by
  rw [dominanceCounterexample_ratio_eq]
  norm_num

private lemma dominanceCounterexample_account_single_one (ω : ℕ → Bool) :
    accountValueFromPrices 1 (priceProcess ![1, 1] dominanceCounterexampleReturn)
        (Pi.single 1 1) ![0, 3 / 5] 1 ω =
      if ω 0 then 19 / 10 else -(1 / 10) := by
  have hS₀ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := by
    rw [Fin.forall_fin_two]
    norm_num
  rw [accountValueFromPrices_eq_mul_feeAdjusted 1 ![1, 1] dominanceCounterexampleReturn
      (Pi.single 1 1) ![0, 3 / 5] 1 ω hS₀ (single_mem_unitSimplex 1),
    ← portfolioGrossReturn_feeAdjustedGrossReturn_eq dominanceCounterexampleReturn
      (Pi.single 1 1) ![0, 3 / 5] 1 ω (single_mem_unitSimplex 1),
    ProbabilityTheory.portfolioGrossReturn_single, feeAdjustedGrossReturn_one_eq, mul_one]
  cases h0 : ω 0 <;> simp only [dominanceCounterexampleReturn_apply, h0] <;> norm_num

/-- **Counterexample 1 (Failure of survival positivity)**: although `dominanceCounterexampleReturn`
with `c = ![0, 3 / 5]` satisfies all Section 2 standing assumptions and the dominance ratio
inequality `∫ (1 + Xtilde_{1,0}) / (1 + Xtilde_{1,1}) dP = -(10 / 19) ≤ 1`, investing all wealth
in asset `1` (`Pi.single 1 1`) survives only with probability `9 / 10`. -/
theorem counterexample_dominance_fails_survival :
    dominanceCounterexampleMeasure
      {ω | 0 < accountValueFromPrices 1
        (priceProcess ![1, 1] dominanceCounterexampleReturn)
        (Pi.single 1 1) ![0, 3 / 5] 1 ω} = 9 / 10 := by
  have hset :
      {ω | 0 < accountValueFromPrices 1
        (priceProcess ![1, 1] dominanceCounterexampleReturn)
        (Pi.single 1 1) ![0, 3 / 5] 1 ω} =
      {ω : ℕ → Bool | (fun b : Bool ↦ b = true) (ω 0)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dominanceCounterexample_account_single_one]
    cases h0 : ω 0 <;> simp
  rw [hset, dominanceCounterexampleMeasure_def,
    measure_iidBernoulli_eval_zero (9 / 10) (by norm_num) (by norm_num)
      (fun b : Bool ↦ b = true),
    bernoulliBoolMeasure_true, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- In `dominanceCounterexampleReturn`, investing all wealth in asset `1` (`Pi.single 1 1`)
produces strictly negative account value (`V < 0`) with probability `1 / 10`. -/
theorem dominanceCounterexample_bankruptcy_prob :
    dominanceCounterexampleMeasure
      {ω | accountValueFromPrices 1
        (priceProcess ![1, 1] dominanceCounterexampleReturn)
        (Pi.single 1 1) ![0, 3 / 5] 1 ω < 0} = 1 / 10 := by
  have hset :
      {ω | accountValueFromPrices 1
        (priceProcess ![1, 1] dominanceCounterexampleReturn)
        (Pi.single 1 1) ![0, 3 / 5] 1 ω < 0} =
      {ω : ℕ → Bool | (fun b : Bool ↦ b = false) (ω 0)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dominanceCounterexample_account_single_one]
    cases h0 : ω 0 <;> simp
    norm_num
  rw [hset, dominanceCounterexampleMeasure_def,
    measure_iidBernoulli_eval_zero (9 / 10) (by norm_num) (by norm_num)
      (fun b : Bool ↦ b = false),
    bernoulliBoolMeasure_false]
  have h10 : (1 - 9 / 10 : ℝ) = 1 / 10 := by norm_num
  rw [h10, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- In `dominanceCounterexampleReturn`, investing all wealth in riskless cash (`Pi.single 0 1`)
survives with probability `1`. -/
theorem dominanceCounterexample_cash_survival :
    dominanceCounterexampleMeasure
      {ω | 0 < accountValueFromPrices 1
        (priceProcess ![1, 1] dominanceCounterexampleReturn)
        (Pi.single 0 1) ![0, 3 / 5] 1 ω} = 1 := by
  have hS₀ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := by
    rw [Fin.forall_fin_two]
    norm_num
  have hset :
      {ω | 0 < accountValueFromPrices 1
        (priceProcess ![1, 1] dominanceCounterexampleReturn)
        (Pi.single 0 1) ![0, 3 / 5] 1 ω} = Set.univ := by
    ext ω
    rw [Set.mem_ofPred_eq,
      accountValueFromPrices_eq_mul_feeAdjusted 1 ![1, 1] dominanceCounterexampleReturn
        (Pi.single 0 1) ![0, 3 / 5] 1 ω hS₀ (single_mem_unitSimplex 0),
      ← portfolioGrossReturn_feeAdjustedGrossReturn_eq dominanceCounterexampleReturn
        (Pi.single 0 1) ![0, 3 / 5] 1 ω (single_mem_unitSimplex 0),
      ProbabilityTheory.portfolioGrossReturn_single, feeAdjustedGrossReturn_one_eq]
    simp [dominanceCounterexampleReturn_apply]
  rw [hset, measure_univ]

/-- In `dominanceCounterexampleReturn`, `Pi.single 1 1` does not belong to `logAdmissibleSimplex`,
whereas riskless cash `Pi.single 0 1` does belong to `logAdmissibleSimplex`. -/
theorem dominanceCounterexample_not_mem_logAdmissibleSimplex :
    Pi.single 1 (1 : ℝ) ∉
        logAdmissibleSimplex dominanceCounterexampleMeasure dominanceCounterexampleReturn
          ![0, 3 / 5] 1 ∧
      Pi.single 0 (1 : ℝ) ∈
        logAdmissibleSimplex dominanceCounterexampleMeasure dominanceCounterexampleReturn
          ![0, 3 / 5] 1 := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hae : ∀ᵐ ω ∂dominanceCounterexampleMeasure,
        0 < ProbabilityTheory.portfolioGrossReturn (Pi.single 1 (1 : ℝ))
          (feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1) ω :=
      (ProbabilityTheory.isAdmissibleKellyPortfolio_iff.mp
        ((mem_logAdmissibleSimplex_iff _ _ _ _ _).mp hmem).2).2.1
    have hnull : dominanceCounterexampleMeasure
        {ω : ℕ → Bool | (fun b : Bool ↦ b = false) (ω 0)} = 0 := by
      have hsub : {ω : ℕ → Bool | (fun b : Bool ↦ b = false) (ω 0)} ⊆
          {ω | ¬ (0 < ProbabilityTheory.portfolioGrossReturn (Pi.single 1 (1 : ℝ))
            (feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1) ω)} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [ProbabilityTheory.portfolioGrossReturn_single, feeAdjustedGrossReturn_one_eq]
        simp [dominanceCounterexampleReturn_apply, hω]
        norm_num
      exact measure_mono_null hsub (ae_iff.mp hae)
    rw [dominanceCounterexampleMeasure_def,
      measure_iidBernoulli_eval_zero (9 / 10) (by norm_num) (by norm_num)
        (fun b : Bool ↦ b = false),
      bernoulliBoolMeasure_false] at hnull
    have hpos : (0 : ENNReal) < ENNReal.ofReal (1 - 9 / 10) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' hnull
  · refine (mem_logAdmissibleSimplex_iff _ _ _ _ _).mpr
      ⟨single_mem_unitSimplex 0, ProbabilityTheory.isAdmissibleKellyPortfolio_iff.mpr
        ⟨ProbabilityTheory.isProbDist_pi_single 0, Eventually.of_forall fun ω ↦ ?_,
          ProbabilityTheory.integrableLogGrowth_iff.mpr ?_⟩⟩
    · rw [ProbabilityTheory.portfolioGrossReturn_single, feeAdjustedGrossReturn_one_eq]
      simp [dominanceCounterexampleReturn_apply]
    · have hfn :
          ProbabilityTheory.portfolioLogGrowth (Pi.single 0 (1 : ℝ))
            (feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1) =
          fun _ ↦ (0 : ℝ) := by
        ext ω
        rw [ProbabilityTheory.portfolioLogGrowth_apply,
          ProbabilityTheory.portfolioGrossReturn_single, feeAdjustedGrossReturn_one_eq]
        simp [dominanceCounterexampleReturn_apply]
      rw [hfn]
      exact integrable_const 0

/-- Bundled witness for Counterexample 1: `dominanceCounterexampleReturn` satisfies all Section 2
standing assumptions and the dominance ratio condition `= -(10 / 19) ≤ 1` for `j = 1`, yet
`Pi.single 1 1` survives with probability `9 / 10`, suffers negative account value with
probability `1 / 10`, and fails `logAdmissibleSimplex` while riskless cash `Pi.single 0 1`
survives with probability `1` and belongs to `logAdmissibleSimplex`. -/
theorem counterexample_dominance_without_survival :
    IsSection2TwoAssetMarket dominanceCounterexampleMeasure 1 ![1, 1]
        dominanceCounterexampleReturn ![0, -(1 / 2)] ![0, 3 / 2] ![0, 3 / 5] (3 / 5) ∧
      (∫ ω, feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 0 ω /
          feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 1 ω
        ∂dominanceCounterexampleMeasure = -(10 / 19)) ∧
      (∫ ω, feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 0 ω /
          feeAdjustedGrossReturn dominanceCounterexampleReturn ![0, 3 / 5] 1 1 ω
        ∂dominanceCounterexampleMeasure ≤ 1) ∧
      dominanceCounterexampleMeasure
        {ω | 0 < accountValueFromPrices 1
          (priceProcess ![1, 1] dominanceCounterexampleReturn)
          (Pi.single 1 1) ![0, 3 / 5] 1 ω} = 9 / 10 ∧
      dominanceCounterexampleMeasure
        {ω | accountValueFromPrices 1
          (priceProcess ![1, 1] dominanceCounterexampleReturn)
          (Pi.single 1 1) ![0, 3 / 5] 1 ω < 0} = 1 / 10 ∧
      dominanceCounterexampleMeasure
        {ω | 0 < accountValueFromPrices 1
          (priceProcess ![1, 1] dominanceCounterexampleReturn)
          (Pi.single 0 1) ![0, 3 / 5] 1 ω} = 1 ∧
      Pi.single 1 (1 : ℝ) ∉
        logAdmissibleSimplex dominanceCounterexampleMeasure dominanceCounterexampleReturn
          ![0, 3 / 5] 1 ∧
      Pi.single 0 (1 : ℝ) ∈
        logAdmissibleSimplex dominanceCounterexampleMeasure dominanceCounterexampleReturn
          ![0, 3 / 5] 1 :=
  ⟨dominanceCounterexample_isSection2Market, dominanceCounterexample_ratio_eq,
    dominanceCounterexample_ratio_le, counterexample_dominance_fails_survival,
    dominanceCounterexample_bankruptcy_prob, dominanceCounterexample_cash_survival,
    dominanceCounterexample_not_mem_logAdmissibleSimplex.1,
    dominanceCounterexample_not_mem_logAdmissibleSimplex.2⟩

/-- Modified two-asset return process on `ℕ → Bool` where the downside return of asset `1` is
`-(4001 / 10000) > -1`, giving fee-adjusted gross return `5999 / 10000 - 3 / 5 = -(1 / 10000)`
with probability `1 / 10`. -/
noncomputable def dominanceTotalizedCounterexampleReturn
    (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else if ω k then 3 / 2 else -(4001 / 10000)

/-- Functional definitional identity for `dominanceTotalizedCounterexampleReturn`. -/
theorem dominanceTotalizedCounterexampleReturn_def :
    dominanceTotalizedCounterexampleReturn =
      fun (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) ↦
        if i = 0 then 0 else if ω k then 3 / 2 else -(4001 / 10000) :=
  rfl

/-- Pointwise evaluation of `dominanceTotalizedCounterexampleReturn`. -/
@[simp, grind =]
theorem dominanceTotalizedCounterexampleReturn_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) :
    dominanceTotalizedCounterexampleReturn k ω i =
      if i = 0 then 0 else if ω k then 3 / 2 else -(4001 / 10000) :=
  rfl

/-- Verification of all Section 2 standing assumptions for
`dominanceTotalizedCounterexampleReturn`. -/
theorem dominanceTotalizedCounterexample_isSection2Market :
    IsSection2TwoAssetMarket dominanceCounterexampleMeasure 1 ![1, 1]
      dominanceTotalizedCounterexampleReturn ![0, -(4001 / 10000)] ![0, 3 / 2]
      ![0, 3 / 5] (3 / 5) := by
  rw [dominanceCounterexampleMeasure_def, dominanceTotalizedCounterexampleReturn_def]
  exact isSection2TwoAssetMarket_of_bernoulli (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Counterexample 1b (Strict suboptimality under totalized real logarithm)**: when the downside
return is `-(4001 / 10000) > -1` and `c = ![0, 3 / 5]`, all Section 2 standing assumptions and
the dominance ratio inequality `≤ 1` hold for asset `1`, yet `Pi.single 1 1` achieves strictly
lower `reducedFreqELG` than riskless cash `Pi.single 0 1` even under Lean's totalized real
logarithm. -/
theorem counterexample_dominance_totalized_log :
    IsSection2TwoAssetMarket dominanceCounterexampleMeasure 1 ![1, 1]
        dominanceTotalizedCounterexampleReturn ![0, -(4001 / 10000)] ![0, 3 / 2]
        ![0, 3 / 5] (3 / 5) ∧
      (∫ ω, feeAdjustedGrossReturn dominanceTotalizedCounterexampleReturn ![0, 3 / 5] 1 0 ω /
          feeAdjustedGrossReturn dominanceTotalizedCounterexampleReturn ![0, 3 / 5] 1 1 ω
        ∂dominanceCounterexampleMeasure ≤ 1) ∧
      reducedFreqELG dominanceCounterexampleMeasure dominanceTotalizedCounterexampleReturn
        (Pi.single 1 1) ![0, 3 / 5] 1 <
      reducedFreqELG dominanceCounterexampleMeasure dominanceTotalizedCounterexampleReturn
        (Pi.single 0 1) ![0, 3 / 5] 1 := by
  have hratio :
      ∫ ω, feeAdjustedGrossReturn dominanceTotalizedCounterexampleReturn ![0, 3 / 5] 1 0 ω /
          feeAdjustedGrossReturn dominanceTotalizedCounterexampleReturn ![0, 3 / 5] 1 1 ω
        ∂dominanceCounterexampleMeasure ≤ 1 := by
    let F : Bool → ℝ := fun b ↦ (1 : ℝ) / (if b then 19 / 10 else -(1 / 10000))
    have hfun :
        (fun ω ↦ feeAdjustedGrossReturn dominanceTotalizedCounterexampleReturn ![0, 3 / 5] 1 0 ω /
          feeAdjustedGrossReturn dominanceTotalizedCounterexampleReturn ![0, 3 / 5] 1 1 ω) =
        fun ω ↦ F (ω 0) := by
      ext ω
      rw [feeAdjustedGrossReturn_one_eq, feeAdjustedGrossReturn_one_eq]
      cases h0 : ω 0 <;>
        simp only [F, dominanceTotalizedCounterexampleReturn_apply, h0] <;> norm_num
    rw [hfun, dominanceCounterexampleMeasure_def,
      integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
    norm_num [F]
  have helg_lt :
      reducedFreqELG dominanceCounterexampleMeasure dominanceTotalizedCounterexampleReturn
        (Pi.single 1 1) ![0, 3 / 5] 1 <
      reducedFreqELG dominanceCounterexampleMeasure dominanceTotalizedCounterexampleReturn
        (Pi.single 0 1) ![0, 3 / 5] 1 := by
    rw [reducedFreqELG_single_one, reducedFreqELG_single_one]
    have hcash :
        ∫ ω, Real.log (1 + dominanceTotalizedCounterexampleReturn 0 ω 0 -
          (![0, 3 / 5] : Fin 2 → ℝ) 0) ∂dominanceCounterexampleMeasure = 0 := by
      have h0 :
          (fun ω ↦ Real.log (1 + dominanceTotalizedCounterexampleReturn 0 ω 0 -
            (![0, 3 / 5] : Fin 2 → ℝ) 0)) = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [dominanceTotalizedCounterexampleReturn_apply]
      rw [h0, integral_zero]
    let F : Bool → ℝ := fun b ↦ Real.log (if b then 19 / 10 else -(1 / 10000))
    have hrisky_fun :
        (fun ω ↦ Real.log (1 + dominanceTotalizedCounterexampleReturn 0 ω 1 -
          (![0, 3 / 5] : Fin 2 → ℝ) 1)) = fun ω ↦ F (ω 0) := by
      ext ω
      cases h0 : ω 0 <;>
        simp only [F, dominanceTotalizedCounterexampleReturn_apply, h0] <;> norm_num
    rw [hcash, hrisky_fun, dominanceCounterexampleMeasure_def,
      integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
    have hFt : F true = Real.log (19 / 10) := rfl
    have hFf : F false = Real.log (1 / 10000) := Real.log_neg_eq_log (1 / 10000)
    rw [hFt, hFf]
    have hcomb : (9 / 10 : ℝ) * Real.log (19 / 10) + (1 - 9 / 10) * Real.log (1 / 10000) =
        (1 / 10 : ℝ) * Real.log ((19 / 10 : ℝ) ^ 9 * (1 / 10000)) := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    rw [hcomb]
    have hlog_neg : Real.log ((19 / 10 : ℝ) ^ 9 * (1 / 10000)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact ⟨dominanceTotalizedCounterexample_isSection2Market, hratio, helg_lt⟩

end Counterexample1

/-! ### Counterexample 2: Example 3.1 (`n = 1`) approximate vs. exact cutoff -/

section Counterexample2

/-- Infinite-product Bernoulli probability measure on `ℕ → Bool` with per-period success
probability `p = 4 / 5 = (4 * (1 / 10)^2 + 8 * (1 / 10) + 3) / (4 + 8 * (1 / 10))`. -/
noncomputable def twoAssetCutoffCounterexampleMeasure : Measure (ℕ → Bool) :=
  iidBernoulliMeasure (4 / 5)

/-- Definitional unfolding of `twoAssetCutoffCounterexampleMeasure`. -/
theorem twoAssetCutoffCounterexampleMeasure_def :
    twoAssetCutoffCounterexampleMeasure = iidBernoulliMeasure (4 / 5) :=
  rfl

/-- `twoAssetCutoffCounterexampleMeasure` is a probability measure. -/
instance isProbabilityMeasure_twoAssetCutoffCounterexampleMeasure :
    IsProbabilityMeasure twoAssetCutoffCounterexampleMeasure :=
  isProbabilityMeasure_iidBernoulliMeasure (by norm_num) (by norm_num)

/-- Two-asset per-period return process on `ℕ → Bool`: asset `0` is riskless cash (`0`), while
asset `1` returns `1 / 2` on `true` and `-(1 / 2)` on `false`. -/
noncomputable def twoAssetCutoffReturn (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2)

/-- Functional definitional identity for `twoAssetCutoffReturn`. -/
theorem twoAssetCutoffReturn_def :
    twoAssetCutoffReturn =
      fun (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) ↦
        if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2) :=
  rfl

/-- Pointwise evaluation of `twoAssetCutoffReturn`. -/
@[simp, grind =]
theorem twoAssetCutoffReturn_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) :
    twoAssetCutoffReturn k ω i =
      if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2) :=
  rfl

/-- Verification of all Section 2 standing assumptions for `twoAssetCutoffReturn` under
`twoAssetCutoffCounterexampleMeasure` with `V₀ = 1`, `S₀ = ![1, 1]`, `X_min = ![0, -(1 / 2)]`,
`X_max = ![0, 1 / 2]`, `c = ![0, 1 / 10]`, and `c_max = 1 / 10`. -/
theorem twoAssetCutoff_isSection2Market :
    IsSection2TwoAssetMarket twoAssetCutoffCounterexampleMeasure 1 ![1, 1]
      twoAssetCutoffReturn ![0, -(1 / 2)] ![0, 1 / 2] ![0, 1 / 10] (1 / 10) := by
  rw [twoAssetCutoffCounterexampleMeasure_def, twoAssetCutoffReturn_def]
  exact isSection2TwoAssetMarket_of_bernoulli (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At `c_2 = 1 / 10`, the quadratic approximation cutoff formula
`(4 * c_2 ^ 2 + 8 * c_2 + 3) / (4 + 8 * c_2)` evaluates to `4 / 5`. -/
theorem twoAssetCutoff_threshold_eq :
    (4 * (1 / 10 : ℝ) ^ 2 + 8 * (1 / 10) + 3) / (4 + 8 * (1 / 10)) = 4 / 5 := by
  norm_num

/-- Expected single-period fee-adjusted return vector for `twoAssetCutoffReturn` at
`c = ![0, 1 / 10]`: entry `0` is `0` and entry `1` is `1 / 5`. -/
theorem twoAssetCutoff_expectedFeeAdjustedReturn :
    expectedFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 0 = 0 ∧
      expectedFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 1 = 1 / 5 := by
  refine ⟨?_, ?_⟩
  · rw [expectedFeeAdjustedReturn_apply]
    have h0 :
        (fun ω ↦ feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 0 ω) =
          fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [feeAdjustedReturn_one_eq]
      simp [twoAssetCutoffReturn_apply]
    rw [h0, integral_zero]
  · rw [expectedFeeAdjustedReturn_apply]
    let F : Bool → ℝ := fun b ↦ if b then 2 / 5 else -(3 / 5)
    have hfun :
        (fun ω ↦ feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 1 ω) =
          fun ω ↦ F (ω 0) := by
      ext ω
      rw [feeAdjustedReturn_one_eq]
      cases h0 : ω 0 <;> simp only [F, twoAssetCutoffReturn_apply, h0] <;> norm_num
    rw [hfun, twoAssetCutoffCounterexampleMeasure_def,
      integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
    norm_num [F]

/-- Second moment matrix entries of `twoAssetCutoffReturn` at `c = ![0, 1 / 10]` and `n = 1`:
entry `(1, 1)` equals `1 / 5` and all entries involving asset `0` vanish. -/
theorem twoAssetCutoff_secondMoment :
    secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 0 0 = 0 ∧
      secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 0 1 = 0 ∧
      secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 1 0 = 0 ∧
      secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 1 1 = 1 / 5 := by
  have hzero_left : ∀ j : Fin 2,
      secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 0 j = 0 := by
    intro j
    rw [secondMomentFeeAdjustedReturn_apply]
    have h0 :
        (fun ω ↦ feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 0 ω *
          feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 j ω) = fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [feeAdjustedReturn_one_eq]
      simp [twoAssetCutoffReturn_apply]
    rw [h0, integral_zero]
  have h10 :
      secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 1 0 = 0 := by
    rw [secondMomentFeeAdjustedReturn_apply]
    have h0 :
        (fun ω ↦ feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 1 ω *
          feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 0 ω) = fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [feeAdjustedReturn_one_eq (i := 0)]
      simp [twoAssetCutoffReturn_apply]
    rw [h0, integral_zero]
  have h11 :
      secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 1 1 = 1 / 5 := by
    rw [secondMomentFeeAdjustedReturn_apply]
    let F : Bool → ℝ := fun b ↦ (if b then 2 / 5 else -(3 / 5)) * (if b then 2 / 5 else -(3 / 5))
    have hfun :
        (fun ω ↦ feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 1 ω *
          feeAdjustedReturn twoAssetCutoffReturn ![0, 1 / 10] 1 1 ω) = fun ω ↦ F (ω 0) := by
      ext ω
      rw [feeAdjustedReturn_one_eq]
      cases h0 : ω 0 <;> simp only [F, twoAssetCutoffReturn_apply, h0] <;> norm_num
    rw [hfun, twoAssetCutoffCounterexampleMeasure_def,
      integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
    norm_num [F]
  exact ⟨hzero_left 0, hzero_left 1, h10, h11⟩

/-- At `c_2 = 1 / 10` and `p = 4 / 5`, the pure risky weight `Pi.single 1 1` satisfies
`IsApproxLogOptimalKKT` and maximizes `approxFreqELG` over `unitSimplex 2`. -/
theorem twoAssetCutoff_approx_isMaxOn :
    IsApproxLogOptimalKKT twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 (Pi.single 1 1) ∧
      IsMaxOn (fun K ↦ approxFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        K ![0, 1 / 10] 1) (unitSimplex 2) (Pi.single 1 1) := by
  obtain ⟨hμ0, hμ1⟩ := twoAssetCutoff_expectedFeeAdjustedReturn
  obtain ⟨hQ00, hQ01, hQ10, hQ11⟩ := twoAssetCutoff_secondMoment
  have hm := twoAssetCutoff_isSection2Market
  rw [isSection2TwoAssetMarket_iff] at hm
  rcases hm with ⟨_, _, _, _, hmeas, _, _, hmin, hbnd, _, _, _⟩
  have hμ : expectedFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
      ![0, 1 / 10] 1 = ![0, 1 / 5] := by
    ext i
    fin_cases i
    · exact hμ0
    · exact hμ1
  have hQ : secondMomentFeeAdjustedReturn twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
      ![0, 1 / 10] 1 = Matrix.of ![![0, 0], ![0, 1 / 5]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hQ00
    · exact hQ01
    · exact hQ10
    · exact hQ11
  have hkkt : IsApproxLogOptimalKKT twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
      ![0, 1 / 10] 1 (Pi.single 1 1) := by
    rw [isApproxLogOptimalKKT_iff_expanded, hμ, hQ]
    have hdot :
        (Pi.single 1 (1 : ℝ) ⬝ᵥ ![0, 1 / 5] -
          Pi.single 1 (1 : ℝ) ⬝ᵥ
            (Matrix.of ![![0, 0], ![0, 1 / 5]] *ᵥ Pi.single 1 (1 : ℝ))) = 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hdot]
    refine ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases i
      · simp at hi
      · simp [Fin.sum_univ_two]
    · fin_cases i <;> simp [Fin.sum_univ_two]
  have hmax : IsMaxOn (fun K ↦ approxFreqELG twoAssetCutoffCounterexampleMeasure
      twoAssetCutoffReturn K ![0, 1 / 10] 1) (unitSimplex 2) (Pi.single 1 1) := by
    refine (isMaxOn_approxFreqELG_iff_kkt (X_max := ![0, 1 / 2]) le_rfl
      hmeas hmin ?_ (single_mem_unitSimplex 1)).mpr hkkt
    exact fun k ↦ Eventually.of_forall (hbnd k)
  exact ⟨hkkt, hmax⟩

/-- **Counterexample 2 (Approximate vs. exact log-optimal cutoff in Example 3.1, `n = 1`)**:
at `c_2 = 1 / 10` and `p = 4 / 5 = (4 * c_2 ^ 2 + 8 * c_2 + 3) / (4 + 8 * c_2)`:
1. All Section 2 standing assumptions hold (`twoAssetCutoff_isSection2Market`), and
   `Pi.single 1 (1 : ℝ)` satisfies `IsApproxLogOptimalKKT` and is a global maximizer of
   `approxFreqELG` on `unitSimplex 2`;
2. `![1 / 6, 5 / 6] ∈ unitSimplex 2` achieves strictly higher true expected logarithmic growth
   `reducedFreqELG` (and `freqELG`), so `Pi.single 1 (1 : ℝ)` is not log-optimal on `unitSimplex 2`.
   Moreover, the dominance ratio expectation is `15 / 14 > 1`. -/
theorem counterexample_twoAsset_n1_approx_vs_exact :
    IsSection2TwoAssetMarket twoAssetCutoffCounterexampleMeasure 1 ![1, 1]
        twoAssetCutoffReturn ![0, -(1 / 2)] ![0, 1 / 2] ![0, 1 / 10] (1 / 10) ∧
      (4 * (1 / 10 : ℝ) ^ 2 + 8 * (1 / 10) + 3) / (4 + 8 * (1 / 10)) = 4 / 5 ∧
      IsApproxLogOptimalKKT twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![0, 1 / 10] 1 (Pi.single 1 1) ∧
      IsMaxOn (fun K ↦ approxFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        K ![0, 1 / 10] 1) (unitSimplex 2) (Pi.single 1 1) ∧
      (![1 / 6, 5 / 6] : Fin 2 → ℝ) ∈ unitSimplex 2 ∧
      reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        (Pi.single 1 1) ![0, 1 / 10] 1 <
      reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![1 / 6, 5 / 6] ![0, 1 / 10] 1 ∧
      ¬ IsMaxOn (fun K ↦ reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        K ![0, 1 / 10] 1) (unitSimplex 2) (Pi.single 1 1) ∧
      ¬ IsMaxOn (fun K ↦ freqELG twoAssetCutoffCounterexampleMeasure 1
        (priceProcess ![1, 1] twoAssetCutoffReturn) K ![0, 1 / 10] 1)
        (unitSimplex 2) (Pi.single 1 1) ∧
      (1 : ℝ) < ∫ ω, feeAdjustedGrossReturn twoAssetCutoffReturn ![0, 1 / 10] 1 0 ω /
        feeAdjustedGrossReturn twoAssetCutoffReturn ![0, 1 / 10] 1 1 ω
        ∂twoAssetCutoffCounterexampleMeasure := by
  have hK' : (![1 / 6, 5 / 6] : Fin 2 → ℝ) ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  have helg_single :
      reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        (Pi.single 1 1) ![0, 1 / 10] 1 = (1 / 5 : ℝ) * Real.log (4802 / 3125) := by
    rw [reducedFreqELG_single_one]
    let F : Bool → ℝ := fun b ↦ Real.log (if b then 7 / 5 else 2 / 5)
    have hfun :
        (fun ω ↦ Real.log (1 + twoAssetCutoffReturn 0 ω 1 - (![0, 1 / 10] : Fin 2 → ℝ) 1)) =
          fun ω ↦ F (ω 0) := by
      ext ω
      cases h0 : ω 0 <;> simp only [F, twoAssetCutoffReturn_apply, h0] <;> norm_num
    rw [hfun, twoAssetCutoffCounterexampleMeasure_def,
      integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
    have hFt : F true = Real.log (7 / 5) := rfl
    have hFf : F false = Real.log (2 / 5) := rfl
    rw [hFt, hFf]
    have hcomb : (4 / 5 : ℝ) * Real.log (7 / 5) + (1 - 4 / 5) * Real.log (2 / 5) =
        (1 / 5 : ℝ) * Real.log ((7 / 5 : ℝ) ^ 4 * (2 / 5)) := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    rw [hcomb]
    norm_num
  have helg_interior :
      reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![1 / 6, 5 / 6] ![0, 1 / 10] 1 = (1 / 5 : ℝ) * Real.log (128 / 81) := by
    rw [reducedFreqELG_def, Nat.cast_one, div_one, one_mul, ProbabilityTheory.expectedLogGrowth_def]
    let F : Bool → ℝ := fun b ↦ Real.log (if b then 4 / 3 else 1 / 2)
    have hfun :
        (fun ω ↦ ProbabilityTheory.portfolioLogGrowth (![1 / 6, 5 / 6] : Fin 2 → ℝ)
          (feeAdjustedGrossReturn twoAssetCutoffReturn ![0, 1 / 10] 1) ω) =
        fun ω ↦ F (ω 0) := by
      ext ω
      rw [ProbabilityTheory.portfolioLogGrowth_apply,
        portfolioGrossReturn_feeAdjustedGrossReturn_eq twoAssetCutoffReturn ![1 / 6, 5 / 6]
          ![0, 1 / 10] 1 ω hK',
        Fin.sum_univ_two, feeAdjustedReturn_one_eq, feeAdjustedReturn_one_eq]
      cases h0 : ω 0 <;> simp only [F, twoAssetCutoffReturn_apply, h0] <;> norm_num
    rw [hfun, twoAssetCutoffCounterexampleMeasure_def,
      integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
    have hFt : F true = Real.log (4 / 3) := rfl
    have hFf : F false = Real.log (1 / 2) := rfl
    rw [hFt, hFf]
    have hcomb : (4 / 5 : ℝ) * Real.log (4 / 3) + (1 - 4 / 5) * Real.log (1 / 2) =
        (1 / 5 : ℝ) * Real.log ((4 / 3 : ℝ) ^ 4 * (1 / 2)) := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    rw [hcomb]
    norm_num
  have helg_lt :
      reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        (Pi.single 1 1) ![0, 1 / 10] 1 <
      reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        ![1 / 6, 5 / 6] ![0, 1 / 10] 1 := by
    rw [helg_single, helg_interior]
    have hlog : Real.log (4802 / 3125 : ℝ) < Real.log (128 / 81) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hnot_max_red :
      ¬ IsMaxOn (fun K ↦ reducedFreqELG twoAssetCutoffCounterexampleMeasure twoAssetCutoffReturn
        K ![0, 1 / 10] 1) (unitSimplex 2) (Pi.single 1 1) :=
    fun hmax ↦ not_lt_of_ge (hmax hK') helg_lt
  have hnot_max_freq :
      ¬ IsMaxOn (fun K ↦ freqELG twoAssetCutoffCounterexampleMeasure 1
        (priceProcess ![1, 1] twoAssetCutoffReturn) K ![0, 1 / 10] 1)
        (unitSimplex 2) (Pi.single 1 1) := by
    have hS₀ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := by
      rw [Fin.forall_fin_two]
      norm_num
    intro hmax
    have hle := hmax hK'
    rw [Set.mem_ofPred_eq] at hle
    dsimp only at hle
    rw [freqELG_eq_reducedFreqELG twoAssetCutoffCounterexampleMeasure 1 ![1, 1]
        twoAssetCutoffReturn ![1 / 6, 5 / 6] ![0, 1 / 10] 1 one_ne_zero hS₀ hK',
      freqELG_eq_reducedFreqELG twoAssetCutoffCounterexampleMeasure 1 ![1, 1]
        twoAssetCutoffReturn (Pi.single 1 1) ![0, 1 / 10] 1 one_ne_zero hS₀
        (single_mem_unitSimplex 1)] at hle
    exact not_lt_of_ge hle helg_lt
  have hratio_gt :
      (1 : ℝ) < ∫ ω, feeAdjustedGrossReturn twoAssetCutoffReturn ![0, 1 / 10] 1 0 ω /
        feeAdjustedGrossReturn twoAssetCutoffReturn ![0, 1 / 10] 1 1 ω
        ∂twoAssetCutoffCounterexampleMeasure := by
    let F : Bool → ℝ := fun b ↦ (1 : ℝ) / (if b then 7 / 5 else 2 / 5)
    have hfun :
        (fun ω ↦ feeAdjustedGrossReturn twoAssetCutoffReturn ![0, 1 / 10] 1 0 ω /
          feeAdjustedGrossReturn twoAssetCutoffReturn ![0, 1 / 10] 1 1 ω) =
        fun ω ↦ F (ω 0) := by
      ext ω
      rw [feeAdjustedGrossReturn_one_eq, feeAdjustedGrossReturn_one_eq]
      cases h0 : ω 0 <;> simp only [F, twoAssetCutoffReturn_apply, h0] <;> norm_num
    rw [hfun, twoAssetCutoffCounterexampleMeasure_def,
      integral_iidBernoulli_eval0 (by norm_num) (by norm_num) F]
    norm_num [F]
  exact ⟨twoAssetCutoff_isSection2Market, twoAssetCutoff_threshold_eq,
    twoAssetCutoff_approx_isMaxOn.1, twoAssetCutoff_approx_isMaxOn.2, hK', helg_lt,
    hnot_max_red, hnot_max_freq, hratio_gt⟩

end Counterexample2

/-! ### Counterexample 3: Remark 3.1(i) asymptotic buy-and-hold strict inequality -/

section Counterexample3

/-- **Counterexample 3 (Remark 3.1(i) asymptotic buy-and-hold strict inequality)**: for every
`c_i ∈ (0, 1)` and every rebalancing period `n ≥ 1`, the survival threshold satisfies
`c_i ^ (1 / n) - 1 < 0`, so `X_min = 0` (which violates `0 > 0`) satisfies the threshold condition
and riskless cash `Pi.single 0 1` survives with probability `1` under
`dominanceCounterexampleMeasure` for all `n ≥ 1`. -/
theorem counterexample_remark31_asymptotic_strict {c_i : ℝ} (hc0 : 0 < c_i) (hc1 : c_i < 1) :
    (∀ n : ℕ, 1 ≤ n → c_i ^ (1 / (n : ℝ)) - 1 < (0 : ℝ)) ∧
      ¬ ((0 : ℝ) > 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        dominanceCounterexampleMeasure
          {ω | 0 < accountValueFromPrices 1 (priceProcess ![1, 1] twoAssetReturn)
            (Pi.single 0 1) ![c_i, c_i] n ω} = 1 := by
  refine ⟨fun n hn ↦ ?_, by norm_num, fun n _ ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : c_i ^ (1 / (n : ℝ)) < 1 := Real.rpow_lt_one hc0.le hc1 (by positivity)
    linarith
  · have hS₀ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := by
      rw [Fin.forall_fin_two]
      norm_num
    have hset :
        {ω | 0 < accountValueFromPrices 1 (priceProcess ![1, 1] twoAssetReturn)
          (Pi.single 0 1) ![c_i, c_i] n ω} = Set.univ := by
      ext ω
      rw [Set.mem_ofPred_eq,
        accountValueFromPrices_eq_mul_feeAdjusted 1 ![1, 1] twoAssetReturn
          (Pi.single 0 1) ![c_i, c_i] n ω hS₀ (single_mem_unitSimplex 0),
        ← portfolioGrossReturn_feeAdjustedGrossReturn_eq twoAssetReturn
          (Pi.single 0 1) ![c_i, c_i] n ω (single_mem_unitSimplex 0),
        ProbabilityTheory.portfolioGrossReturn_single, feeAdjustedGrossReturn_eq_prod_sub]
      simp [twoAssetReturn_apply, hc1]
    rw [hset, measure_univ]

end Counterexample3

/-! ### Counterexample 4: Example 3.1 (`n = 2`), Eq. (14) & `c₂ = 0` -/

section Counterexample4

/-- Infinite-product Bernoulli probability measure on `ℕ → Bool` with per-period success
probability `p = 2 / 3 ∈ (1 / 2, 3 / 4)`. -/
noncomputable def twoAssetN2CounterexampleMeasure : Measure (ℕ → Bool) :=
  iidBernoulliMeasure (2 / 3)

/-- Definitional unfolding of `twoAssetN2CounterexampleMeasure`. -/
theorem twoAssetN2CounterexampleMeasure_def :
    twoAssetN2CounterexampleMeasure = iidBernoulliMeasure (2 / 3) :=
  rfl

/-- `twoAssetN2CounterexampleMeasure` is a probability measure. -/
instance isProbabilityMeasure_twoAssetN2CounterexampleMeasure :
    IsProbabilityMeasure twoAssetN2CounterexampleMeasure :=
  isProbabilityMeasure_iidBernoulliMeasure (by norm_num) (by norm_num)

/-- **Counterexample 4 (Approximate vs. exact log-optimal portfolio in Example 3.1, `n = 2` and
`c₂ = 0`)**: at `c₂ = 0` and `p = 2 / 3 ∈ (1 / 2, 3 / 4)`:
1. All Section 2 standing assumptions hold with `c_max = 1 / 2`;
2. `twoAssetApproxOptWeightTwo 0 (2 / 3) = ![61 / 113, 52 / 113]` maximizes `approxFreqELG` on
   `unitSimplex 2`;
3. `![1 / 3, 2 / 3] ∈ unitSimplex 2` achieves strictly higher true expected logarithmic growth
   `reducedFreqELG` (and `freqELG`), so `twoAssetApproxOptWeightTwo 0 (2 / 3)` is not log-optimal
   on `unitSimplex 2`. -/
theorem counterexample_twoAsset_n2_approx_vs_exact :
    IsSection2TwoAssetMarket twoAssetN2CounterexampleMeasure 1 ![1, 1]
        twoAssetReturn ![0, -(1 / 2)] ![0, 1 / 2] ![0, 0] (1 / 2) ∧
      ((1 / 2 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < twoAssetDominanceThresholdTwo 0) ∧
      twoAssetApproxOptWeightTwo 0 (2 / 3) = ![61 / 113, 52 / 113] ∧
      IsMaxOn (fun K ↦ approxFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn K ![0, 0] 2)
        (unitSimplex 2) (twoAssetApproxOptWeightTwo 0 (2 / 3)) ∧
      (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ unitSimplex 2 ∧
      reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        (twoAssetApproxOptWeightTwo 0 (2 / 3)) ![0, 0] 2 <
      reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        ![1 / 3, 2 / 3] ![0, 0] 2 ∧
      ¬ IsMaxOn (fun K ↦ reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        K ![0, 0] 2) (unitSimplex 2) (twoAssetApproxOptWeightTwo 0 (2 / 3)) ∧
      ¬ IsMaxOn (fun K ↦ freqELG twoAssetN2CounterexampleMeasure 1
        (priceProcess ![1, 1] twoAssetReturn) K ![0, 0] 2)
        (unitSimplex 2) (twoAssetApproxOptWeightTwo 0 (2 / 3)) := by
  have hm :
      IsSection2TwoAssetMarket twoAssetN2CounterexampleMeasure 1 ![1, 1]
        twoAssetReturn ![0, -(1 / 2)] ![0, 1 / 2] ![0, 0] (1 / 2) := by
    rw [twoAssetN2CounterexampleMeasure_def]
    exact isSection2TwoAssetMarket_of_bernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp_range : (1 / 2 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < twoAssetDominanceThresholdTwo 0 := by
    rw [(twoAsset_n2_zero_cost (2 / 3)).1]
    norm_num
  have hw_eq : twoAssetApproxOptWeightTwo 0 (2 / 3) = ![61 / 113, 52 / 113] := by
    ext i
    fin_cases i <;> simp only [twoAssetApproxOptWeightTwo_apply] <;> norm_num
  have happrox_max :
      IsMaxOn (fun K ↦ approxFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn K ![0, 0] 2)
        (unitSimplex 2) (twoAssetApproxOptWeightTwo 0 (2 / 3)) := by
    rw [twoAssetN2CounterexampleMeasure_def]
    exact (isMaxOn_twoAsset_approx_n2_interior le_rfl (by norm_num) (by norm_num)
      (by norm_num)).2
  have hK_approx : (![61 / 113, 52 / 113] : Fin 2 → ℝ) ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  have hK' : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  have helg_approx :
      reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        (twoAssetApproxOptWeightTwo 0 (2 / 3)) ![0, 0] 2 =
      (1 / 18 : ℝ) * Real.log ((178 / 113 : ℝ) ^ 4 * (100 / 113) ^ 4 * (74 / 113)) := by
    rw [hw_eq, reducedFreqELG_def, ProbabilityTheory.expectedLogGrowth_def]
    let F : Bool → Bool → ℝ := fun b₀ b₁ ↦
      Real.log (if b₀ then if b₁ then 178 / 113 else 100 / 113
        else if b₁ then 100 / 113 else 74 / 113)
    have hfun :
        (fun ω ↦ ProbabilityTheory.portfolioLogGrowth (![61 / 113, 52 / 113] : Fin 2 → ℝ)
          (feeAdjustedGrossReturn twoAssetReturn ![0, 0] 2) ω) =
        fun ω ↦ F (ω 0) (ω 1) := by
      ext ω
      rw [ProbabilityTheory.portfolioLogGrowth_apply,
        portfolioGrossReturn_feeAdjustedGrossReturn_eq twoAssetReturn ![61 / 113, 52 / 113]
          ![0, 0] 2 ω hK_approx,
        Fin.sum_univ_two]
      simp only [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_succ]
      cases h0 : ω 0 <;> cases h1 : ω 1 <;>
        simp only [F, twoAssetReturn_apply, h0, h1] <;> norm_num
    rw [hfun, twoAssetN2CounterexampleMeasure_def,
      integral_iidBernoulli_eval01 (by norm_num) (by norm_num) F]
    have hFtt : F true true = Real.log (178 / 113) := rfl
    have hFtf : F true false = Real.log (100 / 113) := rfl
    have hFft : F false true = Real.log (100 / 113) := rfl
    have hFff : F false false = Real.log (74 / 113) := rfl
    rw [hFtt, hFtf, hFft, hFff]
    have hcomb :
        (1 / (2 : ℕ) : ℝ) *
          ((2 / 3 : ℝ) ^ 2 * Real.log (178 / 113) +
            (2 / 3) * (1 - 2 / 3) * Real.log (100 / 113) +
            (1 - 2 / 3) * (2 / 3) * Real.log (100 / 113) +
            (1 - 2 / 3) ^ 2 * Real.log (74 / 113)) =
        (1 / 18 : ℝ) * Real.log ((178 / 113 : ℝ) ^ 4 * (100 / 113) ^ 4 * (74 / 113)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      ring
    exact hcomb
  have helg_alt :
      reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        ![1 / 3, 2 / 3] ![0, 0] 2 =
      (1 / 18 : ℝ) * Real.log ((11 / 6 : ℝ) ^ 4 * (5 / 6) ^ 4 * (1 / 2)) := by
    rw [reducedFreqELG_def, ProbabilityTheory.expectedLogGrowth_def]
    let F : Bool → Bool → ℝ := fun b₀ b₁ ↦
      Real.log (if b₀ then if b₁ then 11 / 6 else 5 / 6 else if b₁ then 5 / 6 else 1 / 2)
    have hfun :
        (fun ω ↦ ProbabilityTheory.portfolioLogGrowth (![1 / 3, 2 / 3] : Fin 2 → ℝ)
          (feeAdjustedGrossReturn twoAssetReturn ![0, 0] 2) ω) =
        fun ω ↦ F (ω 0) (ω 1) := by
      ext ω
      rw [ProbabilityTheory.portfolioLogGrowth_apply,
        portfolioGrossReturn_feeAdjustedGrossReturn_eq twoAssetReturn ![1 / 3, 2 / 3]
          ![0, 0] 2 ω hK',
        Fin.sum_univ_two]
      simp only [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_succ]
      cases h0 : ω 0 <;> cases h1 : ω 1 <;>
        simp only [F, twoAssetReturn_apply, h0, h1] <;> norm_num
    rw [hfun, twoAssetN2CounterexampleMeasure_def,
      integral_iidBernoulli_eval01 (by norm_num) (by norm_num) F]
    have hFtt : F true true = Real.log (11 / 6) := rfl
    have hFtf : F true false = Real.log (5 / 6) := rfl
    have hFft : F false true = Real.log (5 / 6) := rfl
    have hFff : F false false = Real.log (1 / 2) := rfl
    rw [hFtt, hFtf, hFft, hFff]
    have hcomb :
        (1 / (2 : ℕ) : ℝ) *
          ((2 / 3 : ℝ) ^ 2 * Real.log (11 / 6) +
            (2 / 3) * (1 - 2 / 3) * Real.log (5 / 6) +
            (1 - 2 / 3) * (2 / 3) * Real.log (5 / 6) +
            (1 - 2 / 3) ^ 2 * Real.log (1 / 2)) =
        (1 / 18 : ℝ) * Real.log ((11 / 6 : ℝ) ^ 4 * (5 / 6) ^ 4 * (1 / 2)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      ring
    exact hcomb
  have helg_lt :
      reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        (twoAssetApproxOptWeightTwo 0 (2 / 3)) ![0, 0] 2 <
      reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        ![1 / 3, 2 / 3] ![0, 0] 2 := by
    rw [helg_approx, helg_alt]
    have hlog :
        Real.log ((178 / 113 : ℝ) ^ 4 * (100 / 113) ^ 4 * (74 / 113)) <
          Real.log ((11 / 6 : ℝ) ^ 4 * (5 / 6) ^ 4 * (1 / 2)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hnot_max_red :
      ¬ IsMaxOn (fun K ↦ reducedFreqELG twoAssetN2CounterexampleMeasure twoAssetReturn
        K ![0, 0] 2) (unitSimplex 2) (twoAssetApproxOptWeightTwo 0 (2 / 3)) :=
    fun hmax ↦ not_lt_of_ge (hmax hK') helg_lt
  have hnot_max_freq :
      ¬ IsMaxOn (fun K ↦ freqELG twoAssetN2CounterexampleMeasure 1
        (priceProcess ![1, 1] twoAssetReturn) K ![0, 0] 2)
        (unitSimplex 2) (twoAssetApproxOptWeightTwo 0 (2 / 3)) := by
    have hw_mem : twoAssetApproxOptWeightTwo 0 (2 / 3) ∈ unitSimplex 2 := by
      rw [hw_eq]
      exact hK_approx
    have hS₀ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := by
      rw [Fin.forall_fin_two]
      norm_num
    intro hmax
    have hle := hmax hK'
    rw [Set.mem_ofPred_eq] at hle
    dsimp only at hle
    rw [freqELG_eq_reducedFreqELG twoAssetN2CounterexampleMeasure 1 ![1, 1]
        twoAssetReturn ![1 / 3, 2 / 3] ![0, 0] 2 one_ne_zero hS₀ hK',
      freqELG_eq_reducedFreqELG twoAssetN2CounterexampleMeasure 1 ![1, 1]
        twoAssetReturn (twoAssetApproxOptWeightTwo 0 (2 / 3)) ![0, 0] 2 one_ne_zero hS₀
        hw_mem] at hle
    exact not_lt_of_ge hle helg_lt
  exact ⟨hm, hp_range, hw_eq, happrox_max, hK', helg_lt, hnot_max_red, hnot_max_freq⟩

end Counterexample4

end Papers.arxiv_2301_02754
