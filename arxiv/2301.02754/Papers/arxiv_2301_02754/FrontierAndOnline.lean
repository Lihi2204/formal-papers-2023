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
public import Papers.arxiv_2301_02754.PerformanceMetrics
public import Mathlib.Probability.Moments.Variance

/-!
# Feasible Region, Approximate Efficient Frontier, and Online Sliding-Window Trading

This module formalizes the mean–variance logarithmic growth feasible region, the approximate
feasible region and its Karush–Kuhn–Tucker ($\mathrm{KKT}$) optimality and two-fund properties,
and the data-driven online sliding-window portfolio optimization algorithm of Hsieh and Wong
(`arXiv:2301.02754v1`):

1. **Feasible region and approximate feasible region**:
   - `Papers.arxiv_2301_02754.feasiblePoint` and `Papers.arxiv_2301_02754.feasibleRegion`:
     the map $K \mapsto (\mathbb{E}[\log(V_K(n)/V(0))],\, \mathrm{var}(\log(V_K(n)/V(0))))$ and
     its image over `unitSimplex m`.
   - `Papers.arxiv_2301_02754.approxFeasiblePoint` and
     `Papers.arxiv_2301_02754.approxFeasibleRegion`: the approximate mean–variance image
     $\mathcal{H} = \{(\widehat{g}_n(K),\, \mathrm{var}(\log(1 + K^T \widetilde{\mathcal{X}}_n)))
     : K \in \mathcal{K}\}$, together with
     `Papers.arxiv_2301_02754.fst_approxFeasiblePoint_le_of_isApproxLogOptimalKKT` (KKT points
     maximize the first coordinate over $\mathcal{H}$) and
     `Papers.arxiv_2301_02754.approxFeasiblePoint_convexCombo_fst` (convex combinations of two
     KKT points remain in $\mathcal{H}$ with identical first coordinate).
2. **Online trading via the sliding-window approach**:
   - `Papers.arxiv_2301_02754.windowBlockReturn` and
     `Papers.arxiv_2301_02754.windowBlockReturnOneBased`: $n$-step fee-adjusted block returns
     $\widetilde{\mathcal{X}}_{n,i}(s)$ in zero-based and one-based indexing.
   - `Papers.arxiv_2301_02754.empiricalWindowMeasure`,
     `Papers.arxiv_2301_02754.windowReturnProcess`,
     `Papers.arxiv_2301_02754.slidingWindowExactELG`, and
     `Papers.arxiv_2301_02754.slidingWindowApproxELG`: uniform empirical probability measure on
     a window of $M \ge 1$ blocks, empirical exact and quadratic approximate $\mathrm{ELG}$
     objectives, equivalence bridges
     `Papers.arxiv_2301_02754.slidingWindowExactELG_eq_reducedFreqELG` and
     `Papers.arxiv_2301_02754.slidingWindowApproxELG_eq_approxFreqELG`, and window
     specializations of concavity, attainment, KKT characterization, two-fund mixing, and
     single-asset dominance.
   - `Papers.arxiv_2301_02754.onlineSlidingWindowWealth`: recursive multi-stage account value
     trajectory under time-varying portfolio weights, with positivity preservation and
     non-anticipative prefix congruence.

## Main declarations

* `Papers.arxiv_2301_02754.feasiblePoint`, `Papers.arxiv_2301_02754.feasibleRegion`,
  `Papers.arxiv_2301_02754.approxFeasiblePoint`,
  `Papers.arxiv_2301_02754.approxFeasibleRegion`,
  `Papers.arxiv_2301_02754.nonempty_approxFeasibleRegion`,
  `Papers.arxiv_2301_02754.fst_approxFeasiblePoint_le_of_isApproxLogOptimalKKT`,
  `Papers.arxiv_2301_02754.approxFeasiblePoint_convexCombo_fst`
* `Papers.arxiv_2301_02754.windowBlockReturn`,
  `Papers.arxiv_2301_02754.windowBlockReturnOneBased`,
  `Papers.arxiv_2301_02754.windowBlockReturnOneBased_succ`,
  `Papers.arxiv_2301_02754.windowBlockReturn_eq_feeAdjustedReturn`
* `Papers.arxiv_2301_02754.empiricalWindowMeasure`,
  `Papers.arxiv_2301_02754.isProbabilityMeasure_empiricalWindowMeasure`,
  `Papers.arxiv_2301_02754.integral_empiricalWindowMeasure`,
  `Papers.arxiv_2301_02754.windowReturnProcess`,
  `Papers.arxiv_2301_02754.slidingWindowExactELG`,
  `Papers.arxiv_2301_02754.slidingWindowApproxELG`,
  `Papers.arxiv_2301_02754.slidingWindowExactELG_eq_reducedFreqELG`,
  `Papers.arxiv_2301_02754.slidingWindowApproxELG_eq_approxFreqELG`,
  `Papers.arxiv_2301_02754.concaveOn_slidingWindowExactELG`,
  `Papers.arxiv_2301_02754.exists_isMaxOn_slidingWindowExactELG`,
  `Papers.arxiv_2301_02754.isMaxOn_slidingWindowApproxELG_iff_kkt`,
  `Papers.arxiv_2301_02754.two_fund_slidingWindow`,
  `Papers.arxiv_2301_02754.dominance_slidingWindow`
* `Papers.arxiv_2301_02754.onlineSlidingWindowWealth`,
  `Papers.arxiv_2301_02754.onlineSlidingWindowWealth_def`,
  `Papers.arxiv_2301_02754.onlineSlidingWindowWealth_zero`,
  `Papers.arxiv_2301_02754.onlineSlidingWindowWealth_succ`,
  `Papers.arxiv_2301_02754.onlineSlidingWindowWealth_pos`,
  `Papers.arxiv_2301_02754.onlineSlidingWindowWealth_congr_prefix`,
  `Papers.arxiv_2301_02754.realizedPeriodReturn_onlineSlidingWindowWealth`,
  `Papers.arxiv_2301_02754.realizedLogReturn_onlineSlidingWindowWealth`

## Source correspondence

Anchored to `main_arxiv.tex` (`arXiv:2301.02754v1`):
* Section 4 and `\label{remark: comments on two-fund and efficient frontier}`:
  `feasiblePoint`, `feasibleRegion`, `approxFeasiblePoint`, `approxFeasibleRegion`,
  `nonempty_approxFeasibleRegion`, `fst_approxFeasiblePoint_le_of_isApproxLogOptimalKKT`,
  `approxFeasiblePoint_convexCombo_fst`.
* Section 4:
  `approxFeasiblePoint` and `approxFeasibleRegion` (representing the approximate feasible set
  $\mathcal{H}$ in Example 4.1).
* Section 6 and
  `\label{algorithm: sliding window approach for log-optimum}`:
  `windowBlockReturn`, `windowBlockReturnOneBased`, `windowBlockReturnOneBased_succ`,
  `windowBlockReturn_eq_feeAdjustedReturn`, `empiricalWindowMeasure`,
  `isProbabilityMeasure_empiricalWindowMeasure`, `integral_empiricalWindowMeasure`,
  `windowReturnProcess`, `slidingWindowExactELG`, `slidingWindowApproxELG`,
  `slidingWindowExactELG_eq_reducedFreqELG`, `slidingWindowApproxELG_eq_approxFreqELG`,
  `concaveOn_slidingWindowExactELG`, `exists_isMaxOn_slidingWindowExactELG`,
  `isMaxOn_slidingWindowApproxELG_iff_kkt`, `two_fund_slidingWindow`, `dominance_slidingWindow`,
  `onlineSlidingWindowWealth`, `onlineSlidingWindowWealth_def`, `onlineSlidingWindowWealth_zero`,
  `onlineSlidingWindowWealth_succ`, `onlineSlidingWindowWealth_pos`,
  `onlineSlidingWindowWealth_congr_prefix`,
  `realizedPeriodReturn_onlineSlidingWindowWealth`,
  `realizedLogReturn_onlineSlidingWindowWealth`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2301_02754

/-! ### Feasible region and approximate feasible region -/

section FeasibleRegion

/-- Mean–variance logarithmic growth point
$(\mathbb{E}[\log(V_K(n)/V(0))],\, \mathrm{var}(\log(V_K(n)/V(0))))$ associated with portfolio
weights `K` over rebalancing horizon `n`. -/
noncomputable def feasiblePoint {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K : Fin m → ℝ) : ℝ × ℝ :=
  (∫ ω, Real.log (accountValueFromPrices V₀ S K c n ω / V₀) ∂P,
    ProbabilityTheory.variance
      (fun ω ↦ Real.log (accountValueFromPrices V₀ S K c n ω / V₀)) P)

/-- Functional definitional identity for `feasiblePoint`. -/
theorem feasiblePoint_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    feasiblePoint P V₀ S c n = fun K ↦
      (∫ ω, Real.log (accountValueFromPrices V₀ S K c n ω / V₀) ∂P,
        ProbabilityTheory.variance
          (fun ω ↦ Real.log (accountValueFromPrices V₀ S K c n ω / V₀)) P) :=
  rfl

/-- Pointwise evaluation formula for `feasiblePoint`. -/
@[simp, grind =]
theorem feasiblePoint_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K : Fin m → ℝ) :
    feasiblePoint P V₀ S c n K =
      (∫ ω, Real.log (accountValueFromPrices V₀ S K c n ω / V₀) ∂P,
        ProbabilityTheory.variance
          (fun ω ↦ Real.log (accountValueFromPrices V₀ S K c n ω / V₀)) P) :=
  rfl

/-- The feasible region in $(\mathbb{E}[\log(V_K(n)/V(0))],\, \mathrm{var}(\log(V_K(n)/V(0))))$
space mapped out by all portfolio weights `K ∈ unitSimplex m`. -/
noncomputable def feasibleRegion {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    Set (ℝ × ℝ) :=
  feasiblePoint P V₀ S c n '' unitSimplex m

/-- Definitional unfolding of `feasibleRegion`. -/
theorem feasibleRegion_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    feasibleRegion P V₀ S c n = feasiblePoint P V₀ S c n '' unitSimplex m :=
  rfl

/-- Membership characterization for `feasibleRegion`. -/
@[simp, grind =]
theorem mem_feasibleRegion_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (p : ℝ × ℝ) :
    p ∈ feasibleRegion P V₀ S c n ↔
      ∃ K ∈ unitSimplex m, feasiblePoint P V₀ S c n K = p :=
  Iff.rfl

/-- Every portfolio `K ∈ unitSimplex m` maps into `feasibleRegion P V₀ S c n`. -/
theorem feasiblePoint_mem_feasibleRegion {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ)
    {K : Fin m → ℝ} (hK : K ∈ unitSimplex m) :
    feasiblePoint P V₀ S c n K ∈ feasibleRegion P V₀ S c n :=
  ⟨K, hK, rfl⟩

/-- Whenever `0 < m`, `feasibleRegion P V₀ S c n` is nonempty. -/
theorem nonempty_feasibleRegion {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (hm : 0 < m) :
    (feasibleRegion P V₀ S c n).Nonempty :=
  (nonempty_unitSimplex hm).image _

/-- When `1 ≤ n`, the first coordinate of `feasiblePoint P V₀ S c n K` equals
`n * freqELG P V₀ S K c n`. -/
theorem feasiblePoint_fst_eq_mul_freqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (c : Fin m → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (K : Fin m → ℝ) :
    (feasiblePoint P V₀ S c n K).1 = (n : ℝ) * freqELG P V₀ S K c n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [feasiblePoint_apply, freqELG_def, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]

/-- Approximate mean–variance logarithmic growth point
$(\widehat{g}_n(K),\, \mathrm{var}(\log(1 + K^T \widetilde{\mathcal{X}}_n)))$ associated with
portfolio weights `K` over rebalancing horizon `n`. -/
noncomputable def approxFeasiblePoint {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K : Fin m → ℝ) : ℝ × ℝ :=
  (approxFreqELG P X K c n,
    ProbabilityTheory.variance
      (fun ω ↦ Real.log (1 + ∑ i, K i * feeAdjustedReturn X c n i ω)) P)

/-- Functional definitional identity for `approxFeasiblePoint`. -/
theorem approxFeasiblePoint_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    approxFeasiblePoint P X c n = fun K ↦
      (approxFreqELG P X K c n,
        ProbabilityTheory.variance
          (fun ω ↦ Real.log (1 + ∑ i, K i * feeAdjustedReturn X c n i ω)) P) :=
  rfl

/-- Pointwise evaluation formula for `approxFeasiblePoint`. -/
@[simp, grind =]
theorem approxFeasiblePoint_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K : Fin m → ℝ) :
    approxFeasiblePoint P X c n K =
      (approxFreqELG P X K c n,
        ProbabilityTheory.variance
          (fun ω ↦ Real.log (1 + ∑ i, K i * feeAdjustedReturn X c n i ω)) P) :=
  rfl

/-- When `V₀ ≠ 0`, `∀ i, S₀ i ≠ 0`, and `K ∈ unitSimplex m`, the variance coordinate of
`feasiblePoint P V₀ (priceProcess S₀ X) c n K` agrees with the variance coordinate of
`approxFeasiblePoint P X c n K`. -/
theorem feasiblePoint_snd_eq_approxFeasiblePoint_snd {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S₀ : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ)
    (c : Fin m → ℝ) (n : ℕ) {K : Fin m → ℝ} (hV₀ : V₀ ≠ 0)
    (hS₀ : ∀ i, S₀ i ≠ 0) (hK : K ∈ unitSimplex m) :
    (feasiblePoint P V₀ (priceProcess S₀ X) c n K).2 =
      (approxFeasiblePoint P X c n K).2 := by
  rw [feasiblePoint_apply, approxFeasiblePoint_apply]
  refine ProbabilityTheory.variance_congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [accountValueFromPrices_eq_mul_feeAdjusted V₀ S₀ X K c n ω hS₀ hK,
    mul_div_cancel_right₀ _ hV₀]

/-- The approximate feasible region $\mathcal{H}$ in $(\widehat{g}_n(K),\,
\mathrm{var}(\log(1 + K^T \widetilde{\mathcal{X}}_n)))$ space mapped out by all portfolio
weights `K ∈ unitSimplex m`. -/
noncomputable def approxFeasibleRegion {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    Set (ℝ × ℝ) :=
  approxFeasiblePoint P X c n '' unitSimplex m

/-- Definitional unfolding of `approxFeasibleRegion`. -/
theorem approxFeasibleRegion_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    approxFeasibleRegion P X c n = approxFeasiblePoint P X c n '' unitSimplex m :=
  rfl

/-- Membership characterization for `approxFeasibleRegion`. -/
@[simp, grind =]
theorem mem_approxFeasibleRegion_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (p : ℝ × ℝ) :
    p ∈ approxFeasibleRegion P X c n ↔
      ∃ K ∈ unitSimplex m, approxFeasiblePoint P X c n K = p :=
  Iff.rfl

/-- Every portfolio `K ∈ unitSimplex m` maps into `approxFeasibleRegion P X c n`. -/
theorem approxFeasiblePoint_mem_approxFeasibleRegion {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    {K : Fin m → ℝ} (hK : K ∈ unitSimplex m) :
    approxFeasiblePoint P X c n K ∈ approxFeasibleRegion P X c n :=
  ⟨K, hK, rfl⟩

/-- Whenever `0 < m`, `approxFeasibleRegion P X c n` is nonempty. -/
theorem nonempty_approxFeasibleRegion {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (hm : 0 < m) :
    (approxFeasibleRegion P X c n).Nonempty :=
  (nonempty_unitSimplex hm).image _

/-- Positive-semidefinite form: any KKT point `KHatStar ∈ unitSimplex m` maximizes the first
coordinate `.1` over `approxFeasibleRegion P X c n`. -/
theorem fst_approxFeasiblePoint_le_of_isApproxLogOptimalKKT_of_posSemidef
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    {KHatStar : Fin m → ℝ}
    (hn : 1 ≤ n) (hQ : (secondMomentFeeAdjustedReturn P X c n).PosSemidef)
    (hKHatStar : KHatStar ∈ unitSimplex m)
    (hkkt : IsApproxLogOptimalKKT P X c n KHatStar) :
    ∀ p ∈ approxFeasibleRegion P X c n, p.1 ≤ (approxFeasiblePoint P X c n KHatStar).1 := by
  intro p hp
  rcases (mem_approxFeasibleRegion_iff P X c n p).mp hp with ⟨K, hK, rfl⟩
  have hmax := (isMaxOn_approxFreqELG_iff_kkt_of_posSemidef hn hQ hKHatStar).mpr hkkt
  rw [approxFeasiblePoint_apply, approxFeasiblePoint_apply]
  exact hmax hK

/-- Any KKT point `KHatStar ∈ unitSimplex m` of the quadratic approximation maximizes the first
coordinate `.1` over `approxFeasibleRegion P X c n`. -/
theorem fst_approxFeasiblePoint_le_of_isApproxLogOptimalKKT
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    {KHatStar : Fin m → ℝ}
    (hn : 1 ≤ n) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hKHatStar : KHatStar ∈ unitSimplex m)
    (hkkt : IsApproxLogOptimalKKT P X c n KHatStar) :
    ∀ p ∈ approxFeasibleRegion P X c n, p.1 ≤ (approxFeasiblePoint P X c n KHatStar).1 := by
  intro p hp
  rcases (mem_approxFeasibleRegion_iff P X c n p).mp hp with ⟨K, hK, rfl⟩
  have hmax := (isMaxOn_approxFreqELG_iff_kkt hn hX_meas hX_min hX_bnd hKHatStar).mpr hkkt
  rw [approxFeasiblePoint_apply, approxFeasiblePoint_apply]
  exact hmax hK

/-- Positive-semidefinite form: for two KKT points `K', K'' ∈ unitSimplex m` and `α ∈ [0, 1]`,
the convex combination `convexCombo α K' K''` maps into `approxFeasibleRegion P X c n` with
identical first coordinate `.1`. -/
theorem approxFeasiblePoint_convexCombo_fst_of_posSemidef
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    {K' K'' : Fin m → ℝ} {α : ℝ}
    (hn : 1 ≤ n) (hQ : (secondMomentFeeAdjustedReturn P X c n).PosSemidef)
    (hK' : K' ∈ unitSimplex m) (hK'' : K'' ∈ unitSimplex m)
    (hkkt' : IsApproxLogOptimalKKT P X c n K')
    (hkkt'' : IsApproxLogOptimalKKT P X c n K'')
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    approxFeasiblePoint P X c n (convexCombo α K' K'') ∈ approxFeasibleRegion P X c n ∧
      (approxFeasiblePoint P X c n (convexCombo α K' K'')).1 =
        (approxFeasiblePoint P X c n K').1 := by
  obtain ⟨hmem, _, hval⟩ :=
    two_fund_theorem_of_posSemidef hn hQ hK' hK'' hkkt' hkkt'' hα
  exact ⟨approxFeasiblePoint_mem_approxFeasibleRegion P X c n hmem, hval⟩

/-- For two KKT points `K', K'' ∈ unitSimplex m` and `α ∈ [0, 1]`, `convexCombo α K' K''` stays
in `approxFeasibleRegion P X c n` with identical first coordinate `.1`. -/
theorem approxFeasiblePoint_convexCombo_fst
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    {K' K'' : Fin m → ℝ} {α : ℝ}
    (hn : 1 ≤ n) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hK' : K' ∈ unitSimplex m) (hK'' : K'' ∈ unitSimplex m)
    (hkkt' : IsApproxLogOptimalKKT P X c n K')
    (hkkt'' : IsApproxLogOptimalKKT P X c n K'')
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    approxFeasiblePoint P X c n (convexCombo α K' K'') ∈ approxFeasibleRegion P X c n ∧
      (approxFeasiblePoint P X c n (convexCombo α K' K'')).1 =
        (approxFeasiblePoint P X c n K').1 := by
  obtain ⟨hmem, _, hval⟩ :=
    two_fund_theorem hn hX_meas hX_min hX_bnd hK' hK'' hkkt' hkkt'' hα
  exact ⟨approxFeasiblePoint_mem_approxFeasibleRegion P X c n hmem, hval⟩

end FeasibleRegion

/-! ### Online trading via sliding window approach -/

section SlidingWindowOnline

/-- Zero-based $n$-period fee-adjusted compound return
$\widetilde{\mathcal{X}}_{n,i}(s) = \prod_{k = ns}^{n(s+1)-1}(1 + X_i(k)) - 1 - c_i$ on block
`s : ℕ`. -/
def windowBlockReturn {m : ℕ} (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n s : ℕ)
    (i : Fin m) : ℝ :=
  (∏ k ∈ Finset.Ico (n * s) (n * (s + 1)), (1 + x k i)) - 1 - c i

/-- Functional definitional identity for `windowBlockReturn`. -/
theorem windowBlockReturn_def {m : ℕ} (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n s : ℕ) :
    windowBlockReturn x c n s = fun i ↦
      (∏ k ∈ Finset.Ico (n * s) (n * (s + 1)), (1 + x k i)) - 1 - c i :=
  rfl

/-- Coordinatewise evaluation of `windowBlockReturn`. -/
@[simp, grind =]
theorem windowBlockReturn_apply {m : ℕ} (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n s : ℕ)
    (i : Fin m) :
    windowBlockReturn x c n s i =
      (∏ k ∈ Finset.Ico (n * s) (n * (s + 1)), (1 + x k i)) - 1 - c i :=
  rfl

/-- One-based $n$-period fee-adjusted compound return
$\prod_{k = n(s-1)}^{ns - 1}(1 + X_i(k)) - 1 - c_i$ matching Step 1 of Algorithm 1. -/
def windowBlockReturnOneBased {m : ℕ} (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n s : ℕ)
    (i : Fin m) : ℝ :=
  (∏ k ∈ Finset.Ico (n * (s - 1)) (n * s), (1 + x k i)) - 1 - c i

/-- Functional definitional identity for `windowBlockReturnOneBased`. -/
theorem windowBlockReturnOneBased_def {m : ℕ} (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ)
    (n s : ℕ) :
    windowBlockReturnOneBased x c n s = fun i ↦
      (∏ k ∈ Finset.Ico (n * (s - 1)) (n * s), (1 + x k i)) - 1 - c i :=
  rfl

/-- Coordinatewise evaluation of `windowBlockReturnOneBased`. -/
@[simp, grind =]
theorem windowBlockReturnOneBased_apply {m : ℕ} (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ)
    (n s : ℕ) (i : Fin m) :
    windowBlockReturnOneBased x c n s i =
      (∏ k ∈ Finset.Ico (n * (s - 1)) (n * s), (1 + x k i)) - 1 - c i :=
  rfl

/-- Index-shift identity `windowBlockReturnOneBased x c n (s + 1) i = windowBlockReturn x c n s i`
relating one-based and zero-based block returns. -/
theorem windowBlockReturnOneBased_succ {m : ℕ} (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ)
    (n s : ℕ) (i : Fin m) :
    windowBlockReturnOneBased x c n (s + 1) i = windowBlockReturn x c n s i := by
  rw [windowBlockReturnOneBased_apply, windowBlockReturn_apply, Nat.add_sub_cancel]

/-- Identification of `windowBlockReturn x c n s i` with the single-block fee-adjusted return
`feeAdjustedReturn (fun k (_ : Unit) i ↦ x (n * s + k) i) c n i ()`. -/
theorem windowBlockReturn_eq_feeAdjustedReturn {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) (n s : ℕ) (i : Fin m) :
    windowBlockReturn x c n s i =
      feeAdjustedReturn (fun k (_ : Unit) i ↦ x (n * s + k) i) c n i () := by
  rw [windowBlockReturn_apply, feeAdjustedReturn_apply, compoundReturn_apply]
  have hupper : n * (s + 1) = n * s + n := by ring
  have hsub : n * s + n - n * s = n := Nat.add_sub_cancel_left (n * s) n
  rw [hupper, Finset.prod_Ico_eq_prod_range, hsub]

/-- Prefix congruence for `windowBlockReturn`: if `x` and `x'` agree on `< n * (s + 1)`, then
`windowBlockReturn x c n s i = windowBlockReturn x' c n s i`. -/
theorem windowBlockReturn_congr_prefix {m : ℕ} {x x' : ℕ → Fin m → ℝ}
    (c : Fin m → ℝ) (n s : ℕ) (i : Fin m)
    (hx : ∀ t < n * (s + 1), x t = x' t) :
    windowBlockReturn x c n s i = windowBlockReturn x' c n s i := by
  rw [windowBlockReturn_apply, windowBlockReturn_apply]
  congr 2
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  rw [hx t (Finset.mem_Ico.mp ht).2]

private lemma one_add_sum_mul_pos_of_unitSimplex {m : ℕ} {K w : Fin m → ℝ}
    (hK : K ∈ unitSimplex m) (hw : ∀ i, 0 < 1 + w i) :
    0 < 1 + ∑ i, K i * w i := by
  have hsum_eq : 1 + ∑ i, K i * w i = ∑ i, K i * (1 + w i) := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_eq_one_of_mem_unitSimplex hK]
  rw [hsum_eq]
  have hne : (∑ i : Fin m, K i) ≠ 0 := by
    rw [sum_eq_one_of_mem_unitSimplex hK]
    exact one_ne_zero
  obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hi₀_pos : 0 < K i₀ := lt_of_le_of_ne' (nonneg_of_mem_unitSimplex hK i₀) hi₀_ne
  have hterm_pos : 0 < K i₀ * (1 + w i₀) := mul_pos hi₀_pos (hw i₀)
  have hle : K i₀ * (1 + w i₀) ≤ ∑ i, K i * (1 + w i) :=
    Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (nonneg_of_mem_unitSimplex hK i) (hw i).le)
      (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hterm_pos hle

/-- Uniform empirical probability measure on `Fin M` assigning mass `M⁻¹` to each window block
`j : Fin M`. -/
noncomputable def empiricalWindowMeasure (M : ℕ) : Measure (Fin M) :=
  ENNReal.ofReal (M : ℝ)⁻¹ • ∑ j : Fin M, Measure.dirac j

/-- Definitional unfolding of `empiricalWindowMeasure`. -/
theorem empiricalWindowMeasure_def (M : ℕ) :
    empiricalWindowMeasure M = ENNReal.ofReal (M : ℝ)⁻¹ • ∑ j : Fin M, Measure.dirac j :=
  rfl

/-- For `1 ≤ M`, `empiricalWindowMeasure M` is a probability measure on `Fin M`. -/
theorem isProbabilityMeasure_empiricalWindowMeasure {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (empiricalWindowMeasure M) := by
  refine ⟨?_⟩
  have hsum_univ : (∑ j : Fin M, Measure.dirac j) Set.univ = (M : ℝ≥0∞) := by
    have hgen : ∀ s : Finset (Fin M),
        (∑ j ∈ s, Measure.dirac j) Set.univ = (s.card : ℝ≥0∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, ih, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one, add_comm]
    simp [hgen Finset.univ]
  rw [empiricalWindowMeasure_def, smul_apply, hsum_univ, smul_eq_mul]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le),
    inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]

/-- Integration against `empiricalWindowMeasure M` for `1 ≤ M` equals the uniform empirical
average `(1 / M) * ∑ j : Fin M, f j`. -/
theorem integral_empiricalWindowMeasure {M : ℕ} (hM : 1 ≤ M) (f : Fin M → ℝ) :
    ∫ j, f j ∂(empiricalWindowMeasure M) = (1 / (M : ℝ)) * ∑ j : Fin M, f j := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [empiricalWindowMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun j _ ↦ Integrable.of_finite)]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hM_pos.le),
    one_div]

/-- Window return process on sample space `Fin M` at stage `k`, indexing the `step`-th per-period
return inside block `k - M + j.val`. -/
def windowReturnProcess {m : ℕ} (x : ℕ → Fin m → ℝ) (n k M : ℕ)
    (step : ℕ) (j : Fin M) (i : Fin m) : ℝ :=
  x (n * (k - M + j.val) + step) i

/-- Functional definitional identity for `windowReturnProcess`. -/
theorem windowReturnProcess_def {m : ℕ} (x : ℕ → Fin m → ℝ) (n k M : ℕ) :
    windowReturnProcess x n k M = fun step j i ↦ x (n * (k - M + j.val) + step) i :=
  rfl

/-- Pointwise evaluation formula for `windowReturnProcess`. -/
@[simp, grind =]
theorem windowReturnProcess_apply {m : ℕ} (x : ℕ → Fin m → ℝ) (n k M : ℕ)
    (step : ℕ) (j : Fin M) (i : Fin m) :
    windowReturnProcess x n k M step j i = x (n * (k - M + j.val) + step) i :=
  rfl

/-- Identification of `feeAdjustedReturn (windowReturnProcess x n k M) c n i j` with
`windowBlockReturn x c n (k - M + j.val) i`. -/
theorem feeAdjustedReturn_windowReturnProcess_eq {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) (n k M : ℕ) (i : Fin m) (j : Fin M) :
    feeAdjustedReturn (windowReturnProcess x n k M) c n i j =
      windowBlockReturn x c n (k - M + j.val) i := by
  rw [windowBlockReturn_eq_feeAdjustedReturn, feeAdjustedReturn_apply, feeAdjustedReturn_apply,
    compoundReturn_apply, compoundReturn_apply]
  simp only [windowReturnProcess_apply]

/-- Identification of `feeAdjustedGrossReturn (windowReturnProcess x n k M) c n i j` with
`1 + windowBlockReturn x c n (k - M + j.val) i`. -/
theorem feeAdjustedGrossReturn_windowReturnProcess_eq {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) (n k M : ℕ) (i : Fin m) (j : Fin M) :
    feeAdjustedGrossReturn (windowReturnProcess x n k M) c n i j =
      1 + windowBlockReturn x c n (k - M + j.val) i := by
  rw [feeAdjustedGrossReturn_apply, feeAdjustedReturn_windowReturnProcess_eq]

/-- Empirical sliding-window expected logarithmic growth objective at stage `k` with window size
`M` and rebalancing period `n`. -/
noncomputable def slidingWindowExactELG {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k M : ℕ) : ℝ :=
  (1 / (n * M : ℝ)) *
    ∑ j : Fin M, Real.log (1 + ∑ i, K i * windowBlockReturn x c n (k - M + j.val) i)

/-- Definitional unfolding of `slidingWindowExactELG`. -/
theorem slidingWindowExactELG_def {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k M : ℕ) :
    slidingWindowExactELG x K c n k M =
      (1 / (n * M : ℝ)) *
        ∑ j : Fin M, Real.log (1 + ∑ i, K i * windowBlockReturn x c n (k - M + j.val) i) :=
  rfl

/-- Pointwise evaluation formula for `slidingWindowExactELG`. -/
@[simp, grind =]
theorem slidingWindowExactELG_apply {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k M : ℕ) :
    slidingWindowExactELG x K c n k M =
      (1 / (n * M : ℝ)) *
        ∑ j : Fin M, Real.log (1 + ∑ i, K i * windowBlockReturn x c n (k - M + j.val) i) :=
  rfl

/-- Empirical sliding-window quadratic approximate expected logarithmic growth objective at stage
`k` with window size `M` and rebalancing period `n`. -/
noncomputable def slidingWindowApproxELG {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k M : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    (∑ i, K i * ((1 / (M : ℝ)) * ∑ j : Fin M, windowBlockReturn x c n (k - M + j.val) i) -
      (1 / 2) * ∑ i, ∑ i', K i * K i' *
        ((1 / (M : ℝ)) *
          ∑ j : Fin M,
            windowBlockReturn x c n (k - M + j.val) i *
              windowBlockReturn x c n (k - M + j.val) i'))

/-- Definitional unfolding of `slidingWindowApproxELG`. -/
theorem slidingWindowApproxELG_def {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k M : ℕ) :
    slidingWindowApproxELG x K c n k M =
      (1 / (n : ℝ)) *
        (∑ i, K i * ((1 / (M : ℝ)) * ∑ j : Fin M, windowBlockReturn x c n (k - M + j.val) i) -
          (1 / 2) * ∑ i, ∑ i', K i * K i' *
            ((1 / (M : ℝ)) *
              ∑ j : Fin M,
                windowBlockReturn x c n (k - M + j.val) i *
                  windowBlockReturn x c n (k - M + j.val) i')) :=
  rfl

/-- Pointwise evaluation formula for `slidingWindowApproxELG`. -/
@[simp, grind =]
theorem slidingWindowApproxELG_apply {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k M : ℕ) :
    slidingWindowApproxELG x K c n k M =
      (1 / (n : ℝ)) *
        (∑ i, K i * ((1 / (M : ℝ)) * ∑ j : Fin M, windowBlockReturn x c n (k - M + j.val) i) -
          (1 / 2) * ∑ i, ∑ i', K i * K i' *
            ((1 / (M : ℝ)) *
              ∑ j : Fin M,
                windowBlockReturn x c n (k - M + j.val) i *
                  windowBlockReturn x c n (k - M + j.val) i')) :=
  rfl

/-- Non-anticipativity of `slidingWindowExactELG`: when `M ≤ k` and `x` agrees with `x'` on
`< n * k`, `slidingWindowExactELG x K c n k M = slidingWindowExactELG x' K c n k M`. -/
theorem slidingWindowExactELG_congr_prefix {m : ℕ} {x x' : ℕ → Fin m → ℝ}
    (K c : Fin m → ℝ) {n k M : ℕ} (hMk : M ≤ k)
    (hx : ∀ t < n * k, x t = x' t) :
    slidingWindowExactELG x K c n k M = slidingWindowExactELG x' K c n k M := by
  have hblk : ∀ (j : Fin M) (i : Fin m),
      windowBlockReturn x c n (k - M + j.val) i =
        windowBlockReturn x' c n (k - M + j.val) i := by
    intro j i
    have hle : n * (k - M + j.val + 1) ≤ n * k := Nat.mul_le_mul_left n (by omega)
    exact windowBlockReturn_congr_prefix c n (k - M + j.val) i
      fun t ht ↦ hx t (lt_of_lt_of_le ht hle)
  rw [slidingWindowExactELG_apply, slidingWindowExactELG_apply]
  simp_rw [hblk]

/-- Non-anticipativity of `slidingWindowApproxELG`: when `M ≤ k` and `x` agrees with `x'` on
`< n * k`, `slidingWindowApproxELG x K c n k M = slidingWindowApproxELG x' K c n k M`. -/
theorem slidingWindowApproxELG_congr_prefix {m : ℕ} {x x' : ℕ → Fin m → ℝ}
    (K c : Fin m → ℝ) {n k M : ℕ} (hMk : M ≤ k)
    (hx : ∀ t < n * k, x t = x' t) :
    slidingWindowApproxELG x K c n k M = slidingWindowApproxELG x' K c n k M := by
  have hblk : ∀ (j : Fin M) (i : Fin m),
      windowBlockReturn x c n (k - M + j.val) i =
        windowBlockReturn x' c n (k - M + j.val) i := by
    intro j i
    have hle : n * (k - M + j.val + 1) ≤ n * k := Nat.mul_le_mul_left n (by omega)
    exact windowBlockReturn_congr_prefix c n (k - M + j.val) i
      fun t ht ↦ hx t (lt_of_lt_of_le ht hle)
  rw [slidingWindowApproxELG_apply, slidingWindowApproxELG_apply]
  simp_rw [hblk]

/-- Bridge theorem identifying `slidingWindowExactELG x K c n k M` with
`reducedFreqELG (empiricalWindowMeasure M) (windowReturnProcess x n k M) K c n` for `1 ≤ M`
and `K ∈ unitSimplex m`. -/
theorem slidingWindowExactELG_eq_reducedFreqELG {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hK : K ∈ unitSimplex m) :
    slidingWindowExactELG x K c n k M =
      reducedFreqELG (empiricalWindowMeasure M) (windowReturnProcess x n k M) K c n := by
  rw [slidingWindowExactELG_apply, reducedFreqELG_def, ProbabilityTheory.expectedLogGrowth_def,
    integral_empiricalWindowMeasure hM]
  have hterm : ∀ j : Fin M,
      ProbabilityTheory.portfolioLogGrowth K
        (feeAdjustedGrossReturn (windowReturnProcess x n k M) c n) j =
      Real.log (1 + ∑ i, K i * windowBlockReturn x c n (k - M + j.val) i) := by
    intro j
    rw [ProbabilityTheory.portfolioLogGrowth_apply,
      portfolioGrossReturn_feeAdjustedGrossReturn_eq (windowReturnProcess x n k M) K c n j hK]
    simp_rw [feeAdjustedReturn_windowReturnProcess_eq]
  simp_rw [hterm]
  have hmul : (1 / (n * M : ℝ)) = (1 / (n : ℝ)) * (1 / (M : ℝ)) := by
    ring
  rw [hmul, mul_assoc]

/-- Bridge theorem identifying `slidingWindowApproxELG x K c n k M` with
`approxFreqELG (empiricalWindowMeasure M) (windowReturnProcess x n k M) K c n` for `1 ≤ M`. -/
theorem slidingWindowApproxELG_eq_approxFreqELG {m : ℕ} (x : ℕ → Fin m → ℝ)
    (K c : Fin m → ℝ) (n k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    slidingWindowApproxELG x K c n k M =
      approxFreqELG (empiricalWindowMeasure M) (windowReturnProcess x n k M) K c n := by
  rw [slidingWindowApproxELG_apply, approxFreqELG_eq_sum]
  have hexp : ∀ i, expectedFeeAdjustedReturn (empiricalWindowMeasure M)
      (windowReturnProcess x n k M) c n i =
      (1 / (M : ℝ)) * ∑ j : Fin M, windowBlockReturn x c n (k - M + j.val) i := by
    intro i
    rw [expectedFeeAdjustedReturn_apply, integral_empiricalWindowMeasure hM]
    simp_rw [feeAdjustedReturn_windowReturnProcess_eq]
  have hsec : ∀ i i', secondMomentFeeAdjustedReturn (empiricalWindowMeasure M)
      (windowReturnProcess x n k M) c n i i' =
      (1 / (M : ℝ)) * ∑ j : Fin M,
        windowBlockReturn x c n (k - M + j.val) i *
          windowBlockReturn x c n (k - M + j.val) i' := by
    intro i i'
    rw [secondMomentFeeAdjustedReturn_apply, integral_empiricalWindowMeasure hM]
    simp_rw [feeAdjustedReturn_windowReturnProcess_eq]
  simp_rw [hexp, hsec]
  refine congrArg ((1 / (n : ℝ)) * ·)
    (congrArg (_ - ·) (congrArg ((1 / 2) * ·) ?_))
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  ring

/-- Concavity of `K ↦ slidingWindowExactELG x K c n k M` on `unitSimplex m` whenever every
block in the window `[k - M, k)` has positive fee-adjusted gross return for every asset. -/
theorem concaveOn_slidingWindowExactELG {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) {n k M : ℕ} (hM : 1 ≤ M)
    (hpos : ∀ j : Fin M, ∀ i : Fin m, 0 < 1 + windowBlockReturn x c n (k - M + j.val) i) :
    ConcaveOn ℝ (unitSimplex m) (fun K ↦ slidingWindowExactELG x K c n k M) := by
  have hprob : IsProbabilityMeasure (empiricalWindowMeasure M) :=
    isProbabilityMeasure_empiricalWindowMeasure hM
  have h_pos : ∀ᵐ j ∂(empiricalWindowMeasure M),
      ∀ i, 0 < feeAdjustedGrossReturn (windowReturnProcess x n k M) c n i j :=
    Eventually.of_forall fun j i ↦ by
      rw [feeAdjustedGrossReturn_windowReturnProcess_eq]
      exact hpos j i
  have h_int : ∀ K ∈ unitSimplex m,
      ProbabilityTheory.IntegrableLogGrowth (empiricalWindowMeasure M)
        (feeAdjustedGrossReturn (windowReturnProcess x n k M) c n) K := by
    intro K _
    rw [ProbabilityTheory.integrableLogGrowth_iff]
    exact Integrable.of_finite
  have hconc := concaveOn_reducedFreqELG_of_pos h_pos h_int
  refine ⟨convex_unitSimplex m, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  have hcombo : a • K₁ + b • K₂ ∈ unitSimplex m :=
    convex_unitSimplex m hK₁ hK₂ ha hb hab
  dsimp only
  rw [slidingWindowExactELG_eq_reducedFreqELG x K₁ c n k hM hK₁,
    slidingWindowExactELG_eq_reducedFreqELG x K₂ c n k hM hK₂,
    slidingWindowExactELG_eq_reducedFreqELG x (a • K₁ + b • K₂) c n k hM hcombo]
  exact hconc.2 hK₁ hK₂ ha hb hab

/-- Continuity of `K ↦ slidingWindowExactELG x K c n k M` on `unitSimplex m` whenever every
block in the window `[k - M, k)` has positive fee-adjusted gross return for every asset. -/
theorem continuousOn_slidingWindowExactELG {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) (n k M : ℕ)
    (hpos : ∀ j : Fin M, ∀ i : Fin m, 0 < 1 + windowBlockReturn x c n (k - M + j.val) i) :
    ContinuousOn (fun K ↦ slidingWindowExactELG x K c n k M) (unitSimplex m) := by
  have hfun : (fun K : Fin m → ℝ ↦ slidingWindowExactELG x K c n k M) = fun K ↦
      (1 / (n * M : ℝ)) *
        ∑ j : Fin M, Real.log (1 + ∑ i, K i * windowBlockReturn x c n (k - M + j.val) i) := by
    ext K
    exact slidingWindowExactELG_apply x K c n k M
  rw [hfun]
  refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
  intro K hK
  have hgross_pos : 0 < 1 + ∑ i, K i * windowBlockReturn x c n (k - M + j.val) i :=
    one_add_sum_mul_pos_of_unitSimplex hK (hpos j)
  have hcont_inner :
      Continuous (fun K : Fin m → ℝ ↦
        1 + ∑ i, K i * windowBlockReturn x c n (k - M + j.val) i) :=
    continuous_const.add
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const)
  exact (ContinuousAt.log hcont_inner.continuousAt hgross_pos.ne').continuousWithinAt

/-- Existence of a maximizer `KStar ∈ unitSimplex m` for `K ↦ slidingWindowExactELG x K c n k M`
on every window `[k - M, k)` when `0 < m` and every block in the window has positive fee-adjusted
gross return for every asset. -/
theorem exists_isMaxOn_slidingWindowExactELG {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) {n k M : ℕ} (hm : 0 < m)
    (hpos : ∀ j : Fin M, ∀ i : Fin m, 0 < 1 + windowBlockReturn x c n (k - M + j.val) i) :
    ∃ KStar ∈ unitSimplex m,
      IsMaxOn (fun K ↦ slidingWindowExactELG x K c n k M) (unitSimplex m) KStar :=
  (isCompact_unitSimplex m).exists_isMaxOn (nonempty_unitSimplex hm)
    (continuousOn_slidingWindowExactELG x c n k M hpos)

/-- Necessary and sufficient Karush–Kuhn–Tucker optimality conditions for
`slidingWindowApproxELG x · c n k M` on `unitSimplex m` for every window `[k - M, k)`. -/
theorem isMaxOn_slidingWindowApproxELG_iff_kkt {m : ℕ}
    (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ) {n k M : ℕ} {KStar : Fin m → ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hKStar : KStar ∈ unitSimplex m) :
    IsMaxOn (fun K ↦ slidingWindowApproxELG x K c n k M) (unitSimplex m) KStar ↔
      IsApproxLogOptimalKKT (empiricalWindowMeasure M) (windowReturnProcess x n k M) c n KStar := by
  have hfun : (fun K ↦ slidingWindowApproxELG x K c n k M) =
      fun K ↦ approxFreqELG (empiricalWindowMeasure M) (windowReturnProcess x n k M) K c n := by
    ext K
    exact slidingWindowApproxELG_eq_approxFreqELG x K c n k hM
  rw [hfun]
  have hprob : IsProbabilityMeasure (empiricalWindowMeasure M) :=
    isProbabilityMeasure_empiricalWindowMeasure hM
  have hQ : (secondMomentFeeAdjustedReturn (empiricalWindowMeasure M)
      (windowReturnProcess x n k M) c n).PosSemidef :=
    posSemidef_secondMomentFeeAdjustedReturn fun _ _ ↦ Integrable.of_finite
  exact isMaxOn_approxFreqELG_iff_kkt_of_posSemidef hn hQ hKStar

/-- Two-fund theorem on the sliding window `[k - M, k)`: any convex combination
`convexCombo α K' K''` (`α ∈ [0, 1]`) of two KKT-optimal weights `K', K'' ∈ unitSimplex m` stays
in `unitSimplex m`, satisfies `IsApproxLogOptimalKKT` on the empirical window measure, and achieves
the same `slidingWindowApproxELG`. -/
theorem two_fund_slidingWindow {m : ℕ}
    (x : ℕ → Fin m → ℝ) (c : Fin m → ℝ) {n k M : ℕ}
    {K' K'' : Fin m → ℝ} {α : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hK' : K' ∈ unitSimplex m) (hK'' : K'' ∈ unitSimplex m)
    (hkkt' :
      IsApproxLogOptimalKKT (empiricalWindowMeasure M) (windowReturnProcess x n k M) c n K')
    (hkkt'' :
      IsApproxLogOptimalKKT (empiricalWindowMeasure M) (windowReturnProcess x n k M) c n K'')
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    convexCombo α K' K'' ∈ unitSimplex m ∧
      IsApproxLogOptimalKKT (empiricalWindowMeasure M) (windowReturnProcess x n k M) c n
        (convexCombo α K' K'') ∧
      slidingWindowApproxELG x (convexCombo α K' K'') c n k M =
        slidingWindowApproxELG x K' c n k M := by
  have hprob : IsProbabilityMeasure (empiricalWindowMeasure M) :=
    isProbabilityMeasure_empiricalWindowMeasure hM
  have hQ : (secondMomentFeeAdjustedReturn (empiricalWindowMeasure M)
      (windowReturnProcess x n k M) c n).PosSemidef :=
    posSemidef_secondMomentFeeAdjustedReturn fun _ _ ↦ Integrable.of_finite
  obtain ⟨hmem, hkkt, heq⟩ :=
    two_fund_theorem_of_posSemidef hn hQ hK' hK'' hkkt' hkkt'' hα
  rw [← slidingWindowApproxELG_eq_approxFreqELG x (convexCombo α K' K'') c n k hM,
    ← slidingWindowApproxELG_eq_approxFreqELG x K' c n k hM] at heq
  exact ⟨hmem, hkkt, heq⟩

/-- Single-asset dominance on the sliding window `[k - M, k)` over `logAdmissibleSimplex`:
if asset `j` has positive fee-adjusted gross block return on every block in the window and the
empirical average ratio against asset `j` is at most `1` for all `i ≠ j`, then `Pi.single j 1`
maximizes `slidingWindowExactELG` over `logAdmissibleSimplex`. -/
theorem dominance_slidingWindow_logAdmissible {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) {n k M : ℕ} {j : Fin m}
    (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hj_pos : ∀ s : Fin M, 0 < 1 + windowBlockReturn x c n (k - M + s.val) j)
    (hdom : ∀ i, i ≠ j →
      (1 / (M : ℝ)) * ∑ s : Fin M,
        (1 + windowBlockReturn x c n (k - M + s.val) i) /
          (1 + windowBlockReturn x c n (k - M + s.val) j) ≤ 1) :
    Pi.single j (1 : ℝ) ∈
        logAdmissibleSimplex (empiricalWindowMeasure M) (windowReturnProcess x n k M) c n ∧
      ∀ K ∈ logAdmissibleSimplex (empiricalWindowMeasure M) (windowReturnProcess x n k M) c n,
        slidingWindowExactELG x K c n k M ≤
          slidingWindowExactELG x (Pi.single j 1) c n k M := by
  have hprob : IsProbabilityMeasure (empiricalWindowMeasure M) :=
    isProbabilityMeasure_empiricalWindowMeasure hM
  have hj_ae : ∀ᵐ s ∂(empiricalWindowMeasure M),
      0 < feeAdjustedGrossReturn (windowReturnProcess x n k M) c n j s :=
    Eventually.of_forall fun s ↦ by
      rw [feeAdjustedGrossReturn_windowReturnProcess_eq]
      exact hj_pos s
  have hj_int : ProbabilityTheory.IntegrableLogGrowth (empiricalWindowMeasure M)
      (feeAdjustedGrossReturn (windowReturnProcess x n k M) c n) (Pi.single j 1) := by
    rw [ProbabilityTheory.integrableLogGrowth_iff]
    exact Integrable.of_finite
  have h_ratio_int : ∀ i, Integrable
      (fun s ↦ feeAdjustedGrossReturn (windowReturnProcess x n k M) c n i s /
        feeAdjustedGrossReturn (windowReturnProcess x n k M) c n j s)
      (empiricalWindowMeasure M) := fun _ ↦ Integrable.of_finite
  have hdom' : ∀ i, i ≠ j →
      ∫ s, feeAdjustedGrossReturn (windowReturnProcess x n k M) c n i s /
        feeAdjustedGrossReturn (windowReturnProcess x n k M) c n j s
        ∂(empiricalWindowMeasure M) ≤ 1 := by
    intro i hij
    rw [integral_empiricalWindowMeasure hM]
    simp_rw [feeAdjustedGrossReturn_windowReturnProcess_eq]
    exact hdom i hij
  obtain ⟨hj_mem, hmax⟩ :=
    dominance_with_costs_logAdmissible hn hj_ae hj_int h_ratio_int hdom'
  refine ⟨hj_mem, fun K hK ↦ ?_⟩
  have hK_simplex : K ∈ unitSimplex m := (mem_logAdmissibleSimplex_iff _ _ _ _ K).mp hK |>.1
  rw [slidingWindowExactELG_eq_reducedFreqELG x K c n k hM hK_simplex,
    slidingWindowExactELG_eq_reducedFreqELG x (Pi.single j 1) c n k hM (single_mem_unitSimplex j)]
  exact hmax K hK

/-- Single-asset dominance on the sliding window `[k - M, k)` over `unitSimplex m`: if every asset
has positive fee-adjusted gross block return on every block in the window and the empirical
average ratio against asset `j` is at most `1` for all `i ≠ j`, then `Pi.single j 1` maximizes
`slidingWindowExactELG` over `unitSimplex m`. -/
theorem dominance_slidingWindow {m : ℕ} (x : ℕ → Fin m → ℝ)
    (c : Fin m → ℝ) {n k M : ℕ} {j : Fin m}
    (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hpos : ∀ s : Fin M, ∀ i : Fin m, 0 < 1 + windowBlockReturn x c n (k - M + s.val) i)
    (hdom : ∀ i, i ≠ j →
      (1 / (M : ℝ)) * ∑ s : Fin M,
        (1 + windowBlockReturn x c n (k - M + s.val) i) /
          (1 + windowBlockReturn x c n (k - M + s.val) j) ≤ 1) :
    IsMaxOn (fun K ↦ slidingWindowExactELG x K c n k M) (unitSimplex m) (Pi.single j 1) := by
  have hprob : IsProbabilityMeasure (empiricalWindowMeasure M) :=
    isProbabilityMeasure_empiricalWindowMeasure hM
  obtain ⟨_, hmax⟩ := dominance_slidingWindow_logAdmissible x c hn hM (fun s ↦ hpos s j) hdom
  intro K hK
  rw [Set.mem_ofPred_eq]
  dsimp only
  refine hmax K ((mem_logAdmissibleSimplex_iff _ _ _ _ K).mpr ⟨hK, ?_⟩)
  refine ProbabilityTheory.isAdmissibleKellyPortfolio_iff.mpr
    ⟨PaperLib.Optimization.mem_piStdSimplex_iff.mp hK,
      Eventually.of_forall fun s ↦ ?_, ?_⟩
  · rw [portfolioGrossReturn_feeAdjustedGrossReturn_eq (windowReturnProcess x n k M) K c n s hK]
    simp_rw [feeAdjustedReturn_windowReturnProcess_eq]
    exact one_add_sum_mul_pos_of_unitSimplex hK (hpos s)
  · rw [ProbabilityTheory.integrableLogGrowth_iff]
    exact Integrable.of_finite

/-- Online sliding-window wealth recursion across rebalancing stages `s : ℕ` under time-varying
portfolio weight sequence `Kseq : ℕ → Fin m → ℝ` and proportional transaction costs `c`. -/
def onlineSlidingWindowWealth {m : ℕ} (V₀ : ℝ) (x : ℕ → Fin m → ℝ)
    (Kseq : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => V₀
  | s + 1 =>
    onlineSlidingWindowWealth V₀ x Kseq c n s *
      (1 + ∑ i, Kseq s i * windowBlockReturn x c n s i)

/-- Definitional recursion characterization of `onlineSlidingWindowWealth`. -/
theorem onlineSlidingWindowWealth_def {m : ℕ} (V₀ : ℝ) (x : ℕ → Fin m → ℝ)
    (Kseq : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    onlineSlidingWindowWealth V₀ x Kseq c n 0 = V₀ ∧
      ∀ s, onlineSlidingWindowWealth V₀ x Kseq c n (s + 1) =
        onlineSlidingWindowWealth V₀ x Kseq c n s *
          (1 + ∑ i, Kseq s i * windowBlockReturn x c n s i) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Initial account value `onlineSlidingWindowWealth V₀ x Kseq c n 0 = V₀`. -/
@[simp, grind =]
theorem onlineSlidingWindowWealth_zero {m : ℕ} (V₀ : ℝ) (x : ℕ → Fin m → ℝ)
    (Kseq : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    onlineSlidingWindowWealth V₀ x Kseq c n 0 = V₀ :=
  rfl

/-- One-rebalancing-stage recursion for `onlineSlidingWindowWealth`. -/
@[simp, grind =]
theorem onlineSlidingWindowWealth_succ {m : ℕ} (V₀ : ℝ) (x : ℕ → Fin m → ℝ)
    (Kseq : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n s : ℕ) :
    onlineSlidingWindowWealth V₀ x Kseq c n (s + 1) =
      onlineSlidingWindowWealth V₀ x Kseq c n s *
        (1 + ∑ i, Kseq s i * windowBlockReturn x c n s i) :=
  rfl

/-- Closed-form compounding product formula for `onlineSlidingWindowWealth` over `s` stages. -/
theorem onlineSlidingWindowWealth_eq_mul_prod {m : ℕ} (V₀ : ℝ) (x : ℕ → Fin m → ℝ)
    (Kseq : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n s : ℕ) :
    onlineSlidingWindowWealth V₀ x Kseq c n s =
      V₀ * ∏ t ∈ Finset.range s, (1 + ∑ i, Kseq t i * windowBlockReturn x c n t i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [onlineSlidingWindowWealth_succ, ih, Finset.prod_range_succ]
    ring

/-- Strict positivity of `onlineSlidingWindowWealth V₀ x Kseq c n s` whenever `0 < V₀`, every
selected portfolio `Kseq s` lies in `unitSimplex m`, and every block gross fee-adjusted return
`1 + windowBlockReturn x c n s i` is strictly positive. -/
theorem onlineSlidingWindowWealth_pos {m : ℕ} {V₀ : ℝ}
    {x : ℕ → Fin m → ℝ} {Kseq : ℕ → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    (hV₀ : 0 < V₀) (hK : ∀ s, Kseq s ∈ unitSimplex m)
    (hpos : ∀ s i, 0 < 1 + windowBlockReturn x c n s i) (s : ℕ) :
    0 < onlineSlidingWindowWealth V₀ x Kseq c n s := by
  induction s with
  | zero =>
    rw [onlineSlidingWindowWealth_zero]
    exact hV₀
  | succ s ih =>
    rw [onlineSlidingWindowWealth_succ]
    exact mul_pos ih (one_add_sum_mul_pos_of_unitSimplex (hK s) (hpos s))

/-- Non-anticipativity (causality) of `onlineSlidingWindowWealth`: if `x` and `x'` agree on
`< n * s` and `Kseq` and `Kseq'` agree on `< s`, then
`onlineSlidingWindowWealth V₀ x Kseq c n s = onlineSlidingWindowWealth V₀ x' Kseq' c n s`. -/
theorem onlineSlidingWindowWealth_congr_prefix {m : ℕ} (V₀ : ℝ)
    {x x' : ℕ → Fin m → ℝ} {Kseq Kseq' : ℕ → Fin m → ℝ} (c : Fin m → ℝ) (n s : ℕ)
    (hx : ∀ t < n * s, x t = x' t) (hK : ∀ t < s, Kseq t = Kseq' t) :
    onlineSlidingWindowWealth V₀ x Kseq c n s =
      onlineSlidingWindowWealth V₀ x' Kseq' c n s := by
  induction s with
  | zero =>
    rw [onlineSlidingWindowWealth_zero, onlineSlidingWindowWealth_zero]
  | succ s ih =>
    rw [onlineSlidingWindowWealth_succ, onlineSlidingWindowWealth_succ]
    have hx_prev : ∀ t < n * s, x t = x' t := fun t ht ↦
      hx t (lt_of_lt_of_le ht (Nat.mul_le_mul_left n (Nat.le_succ s)))
    have hK_prev : ∀ t < s, Kseq t = Kseq' t := fun t ht ↦
      hK t (Nat.lt_succ_of_lt ht)
    rw [ih hx_prev hK_prev, hK s (Nat.lt_succ_self s)]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [windowBlockReturn_congr_prefix c n s i hx]

/-- Coordinatewise prefix non-anticipativity for `onlineSlidingWindowWealth`. -/
theorem onlineSlidingWindowWealth_congr_prefix_coord {m : ℕ} (V₀ : ℝ)
    {x x' : ℕ → Fin m → ℝ} {Kseq Kseq' : ℕ → Fin m → ℝ} (c : Fin m → ℝ) (n s : ℕ)
    (hx : ∀ t < n * s, ∀ i, x t i = x' t i)
    (hK : ∀ t < s, ∀ i, Kseq t i = Kseq' t i) :
    onlineSlidingWindowWealth V₀ x Kseq c n s =
      onlineSlidingWindowWealth V₀ x' Kseq' c n s :=
  onlineSlidingWindowWealth_congr_prefix V₀ c n s
    (fun t ht ↦ funext (hx t ht)) (fun t ht ↦ funext (hK t ht))

/-- Realized single-stage return of `onlineSlidingWindowWealth V₀ x Kseq c n` at stage `s`
whenever `onlineSlidingWindowWealth V₀ x Kseq c n s ≠ 0`. -/
theorem realizedPeriodReturn_onlineSlidingWindowWealth {m : ℕ} (V₀ : ℝ)
    (x : ℕ → Fin m → ℝ) (Kseq : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (n s : ℕ)
    (hVs : onlineSlidingWindowWealth V₀ x Kseq c n s ≠ 0) :
    realizedPeriodReturn (onlineSlidingWindowWealth V₀ x Kseq c n) s =
      ∑ i, Kseq s i * windowBlockReturn x c n s i := by
  rw [realizedPeriodReturn_apply, onlineSlidingWindowWealth_succ]
  field_simp [hVs]
  ring

/-- Additive logarithmic return decomposition of `onlineSlidingWindowWealth V₀ x Kseq c n` over
`N` rebalancing stages when `0 < V₀`, `∀ s, Kseq s ∈ unitSimplex m`, and all block gross
fee-adjusted returns are strictly positive. -/
theorem realizedLogReturn_onlineSlidingWindowWealth {m : ℕ} {V₀ : ℝ}
    {x : ℕ → Fin m → ℝ} {Kseq : ℕ → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    (hV₀ : 0 < V₀) (hK : ∀ s, Kseq s ∈ unitSimplex m)
    (hpos : ∀ s i, 0 < 1 + windowBlockReturn x c n s i) (N : ℕ) :
    realizedLogReturn (onlineSlidingWindowWealth V₀ x Kseq c n) N =
      ∑ s ∈ Finset.range N, Real.log (1 + ∑ i, Kseq s i * windowBlockReturn x c n s i) := by
  rw [realizedLogReturn_eq_sum_log fun s _ ↦ onlineSlidingWindowWealth_pos hV₀ hK hpos s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [realizedPeriodReturn_onlineSlidingWindowWealth V₀ x Kseq c n s
    (onlineSlidingWindowWealth_pos hV₀ hK hpos s).ne']

end SlidingWindowOnline

end Papers.arxiv_2301_02754
