module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import PaperLib.Probability.RandomMeasure.FactorialPoissonConvergence
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Definitions and Point-Process Carriers for Extreme Order Statistics and Partial Sums

Canonical extreme-value limit families, standing i.i.d. maximum-domain-of-attraction assumptions,
block partial sums, `k`-th largest order statistics, single- and multi-level exceedance point
processes, thinned multilevel Poisson processes, and the conditional coupling sequence from
Li and Tan (`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».IsAdmissibleEVD`,
  `Papers.«arxiv-2312.09499».IsStandardIIDMaxDomain`: admissible extreme-value laws (`Λ`, `Φ_α`
  for `α > 2`, `Ψ_α` for `α > 0`) and standing finite-variance i.i.d. domain-of-attraction
  hypotheses.
- `Papers.«arxiv-2312.09499».partialSum`, `Papers.«arxiv-2312.09499».partialSumRange`,
  `Papers.«arxiv-2312.09499».kthMax`, `Papers.«arxiv-2312.09499».kthMaxRange`,
  `Papers.«arxiv-2312.09499».intervalMax`: block partial sums `S_n`, `S_{m,n}`, `k`-th largest
  order statistics `M_n^{(k)}`, `M_{m,n}^{(k)}`, and interval block maxima `M_n^X(a, b]`.
- `Papers.«arxiv-2312.09499».threshold`, `Papers.«arxiv-2312.09499».exceedanceMeasure`,
  `Papers.«arxiv-2312.09499».exceedanceProcess`,
  `Papers.«arxiv-2312.09499».poissonIntervalMeasure`,
  `Papers.«arxiv-2312.09499».poissonIntervalLaw`: single-level exceedance point process `N_n^X`
  and homogeneous Poisson point process law on `(0, 1]`.
- `Papers.«arxiv-2312.09499».multilevelExceedanceMeasure`,
  `Papers.«arxiv-2312.09499».multilevelExceedanceProcess`,
  `Papers.«arxiv-2312.09499».thinnedMultilevelPoissonLaw`,
  `Papers.«arxiv-2312.09499».jointOrderStatLimit`: multilevel exceedance point process
  `\widetilde{N}_n^X`, thinned multilevel Poisson process `\widetilde{N}`, and joint limit
  distribution `H(x_1, ..., x_k)`.
- `Papers.«arxiv-2312.09499».coupledSeq`,
  `Papers.«arxiv-2312.09499».coupledExceedanceMeasure`,
  `Papers.«arxiv-2312.09499».coupledExceedanceProcess`: coupling sequence `Z_i` and its
  exceedance point process `N_n^Z`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`):
  - Section 1 (lines 61–66) & Theorem 2.1 (line 138): `IsAdmissibleEVD`,
    `IsStandardIIDMaxDomain`.
  - Section 2 (`\label{eq2.1}`, lines 120–129): `partialSum`, `kthMax`, `threshold`,
    `exceedanceMeasure`, `exceedanceProcess`, `poissonIntervalMeasure`, `poissonIntervalLaw`.
  - Section 2 (`\label{eqt2.1}`, lines 155–184): `multilevelExceedanceMeasure`,
    `multilevelExceedanceProcess`, `thinnedMultilevelPoissonLaw`, `jointOrderStatLimit`.
  - Lemma 2.8 (line 286) & Lemma 2.9 (`\label{eq2.9.1}`, lines 302–315): `intervalMax`,
    `coupledSeq`, `coupledExceedanceMeasure`, `coupledExceedanceProcess`.
  - Section 3 (line 475): `partialSumRange`, `kthMaxRange`.

## Formalization notes

- In Corollary 2.6 (lines 189–195), the ordering hypothesis `x₁ ≥ x₂` (present in lines 156–167
  for multilevel thresholds) is omitted; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2312_09499

/-! ### 1. Admissible Extreme-Value Distributions and Standing Hypotheses -/

/-- A Borel measure `G` on `ℝ` is one of the admissible extreme-value limit laws in Theorem 2.1:
standard Gumbel `Λ`, Fréchet `Φ_α` with shape parameter `α > 2`, or reversed Weibull `Ψ_α` with
shape parameter `α > 0`. -/
def IsAdmissibleEVD (G : Measure ℝ) : Prop :=
  G = stdGumbelMeasure ∨ (∃ α : ℝ, 2 < α ∧ G = frechetMeasure α) ∨
    (∃ α : ℝ, 0 < α ∧ G = reversedWeibullMeasure α)

/-- Definitional unfolding of `IsAdmissibleEVD`. -/
theorem isAdmissibleEVD_iff (G : Measure ℝ) :
    IsAdmissibleEVD G ↔ G = stdGumbelMeasure ∨ (∃ α : ℝ, 2 < α ∧ G = frechetMeasure α) ∨
      (∃ α : ℝ, 0 < α ∧ G = reversedWeibullMeasure α) := Iff.rfl

/-- Every admissible extreme-value law is a Borel probability measure on `ℝ`. -/
theorem IsAdmissibleEVD.isProbabilityMeasure {G : Measure ℝ} (hG : IsAdmissibleEVD G) :
    IsProbabilityMeasure G := by
  rcases hG with rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
  · infer_instance
  · exact isProbabilityMeasure_frechetMeasure (by linarith)
  · exact isProbabilityMeasure_reversedWeibullMeasure hα

/-- Every admissible extreme-value law is non-degenerate. -/
theorem IsAdmissibleEVD.isNonDegenerateLaw {G : Measure ℝ} (hG : IsAdmissibleEVD G) :
    IsNonDegenerateLaw G := by
  rcases hG with rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
  · infer_instance
  · exact isNonDegenerateLaw_frechetMeasure (by linarith)
  · exact isNonDegenerateLaw_reversedWeibullMeasure hα

/-- The cumulative distribution function of every admissible extreme-value law is continuous on
`ℝ`. -/
theorem IsAdmissibleEVD.continuous_cdf {G : Measure ℝ} (hG : IsAdmissibleEVD G) :
    Continuous (cdf G) := by
  rcases hG with rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
  · exact continuous_cdf_stdGumbelMeasure
  · exact continuous_cdf_frechetMeasure (by linarith)
  · exact continuous_cdf_reversedWeibullMeasure hα

/-- Standing hypotheses of Theorems 2.1, 2.3–2.5, and 3.1: `{X_n}_{n ≥ 0}` is an i.i.d. sequence
of real random variables on `(Ω, P)` with non-degenerate common law `μ`, zero mean, unit second
moment, and block maxima attracted to an admissible extreme-value law `G` along `(a_n⁻¹, b_n)`. -/
structure IsStandardIIDMaxDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (μ G : Measure ℝ) (a b : ℕ → ℝ) : Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Each `X n` is measurable. -/
  measurable : ∀ n : ℕ, Measurable (X n)
  /-- The sequence `X` is mutually independent under `P`. -/
  indep : iIndepFun X P
  /-- Each `X n` has distribution `μ` under `P`. -/
  hasLaw : ∀ n : ℕ, HasLaw (X n) μ P
  /-- The common distribution `μ` is non-degenerate. -/
  nonDegenerate : IsNonDegenerateLaw μ
  /-- `X 0` is square-integrable under `P`. -/
  memLp_two : MemLp (X 0) 2 P
  /-- `X 0` has expectation `0`. -/
  integral_eq_zero : ∫ ω, X 0 ω ∂P = 0
  /-- `X 0` has second moment `1`. -/
  integral_sq_eq_one : ∫ ω, X 0 ω ^ 2 ∂P = 1
  /-- The limiting extreme-value law `G` is Gumbel, Fréchet (`α > 2`), or reversed Weibull
  (`α > 0`). -/
  admissibleEVD : IsAdmissibleEVD G
  /-- Block maxima of `μ` converge in distribution to `G` under centering `b` and scaling `a⁻¹`,
  matching `P(a_n(M_n - b_n) ≤ x) → G(x)`. -/
  maxDomain : InMaxDomainOfAttractionAlong μ G (fun n ↦ (a n)⁻¹) b

/-- Every coordinate `X n` in `IsStandardIIDMaxDomain` is square-integrable. -/
theorem IsStandardIIDMaxDomain.memLp_two_of_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) (n : ℕ) : MemLp (X n) 2 P :=
  (((h.hasLaw n).identDistrib (h.hasLaw 0)).memLp_iff).mpr h.memLp_two

/-- Every coordinate `X n` in `IsStandardIIDMaxDomain` has mean `0`. -/
theorem IsStandardIIDMaxDomain.integral_eq_zero_of_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) (n : ℕ) : ∫ ω, X n ω ∂P = 0 := by
  have heq := ((h.hasLaw n).identDistrib (h.hasLaw 0)).integral_eq
  simpa only [h.integral_eq_zero] using heq

/-- Every coordinate `X n` in `IsStandardIIDMaxDomain` has second moment `1`. -/
theorem IsStandardIIDMaxDomain.integral_sq_eq_one_of_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) (n : ℕ) : ∫ ω, X n ω ^ 2 ∂P = 1 := by
  have hid : IdentDistrib (fun ω ↦ X n ω ^ 2) (fun ω ↦ X 0 ω ^ 2) P P :=
    ((h.hasLaw n).identDistrib (h.hasLaw 0)).comp (measurable_id.pow_const 2)
  have heq := hid.integral_eq
  simpa only [h.integral_sq_eq_one] using heq

/-! ### 2. Partial Sums, `k`-th Maxima, and Interval Maxima -/

/-- The partial sum `S_n = ∑_{i=0}^{n-1} X_i` of the first `n` variables. -/
def partialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ i ∈ Finset.range n, X i ω := rfl

/-- The block partial sum `S_{m,n} = ∑_{i=m}^{n-1} X_i` over indices `m ≤ i < n`. -/
def partialSumRange {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Ico m n, X i ω

/-- Definitional unfolding of `partialSumRange`. -/
theorem partialSumRange_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    partialSumRange X m n ω = ∑ i ∈ Finset.Ico m n, X i ω := rfl

/-- Splitting `S_n = S_m + S_{m,n}` for `m ≤ n`. -/
theorem partialSum_eq_add_partialSumRange {Ω : Type*} (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (ω : Ω) : partialSum X n ω = partialSum X m ω + partialSumRange X m n ω := by
  rw [partialSum_def, partialSum_def, partialSumRange_def,
    ← Finset.sum_range_add_sum_Ico _ hmn]

/-- The `k`-th largest order statistic `M_n^{(k)}` of `(X_0, ..., X_{n-1})` for `1 ≤ k ≤ n`
(returning `0` outside `1 ≤ k ∧ k ≤ n`). Since `TauCeti.orderStatistic` sorts in ascending order,
the `k`-th largest value is at index `n - k`. -/
def kthMax {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n then
    TauCeti.orderStatistic ⟨n - k, by omega⟩ (fun i : Fin n ↦ X i.1 ω)
  else 0

/-- Definitional unfolding of `kthMax`. -/
theorem kthMax_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    kthMax X n k ω = if hk : 1 ≤ k ∧ k ≤ n then
      TauCeti.orderStatistic ⟨n - k, by omega⟩ (fun i : Fin n ↦ X i.1 ω) else 0 := rfl

/-- For `1 ≤ k ≤ n`, `M_n^{(k)} ≤ u` if and only if at most `k - 1` variables among
`X_0, ..., X_{n-1}` strictly exceed `u`. -/
theorem kthMax_le_iff_card_gt_le {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (u : ℝ) (ω : Ω) :
    kthMax X n k ω ≤ u ↔ (Finset.univ.filter (fun i : Fin n ↦ u < X i.1 ω)).card ≤ k - 1 := by
  classical
  rw [kthMax_def, dite_eq_left ⟨hk1, hkn⟩, TauCeti.orderStatistic_le_iff]
  have hpart : (Finset.univ.filter (fun i : Fin n ↦ X i.1 ω ≤ u)).card +
      (Finset.univ.filter (fun i : Fin n ↦ u < X i.1 ω)).card = n := by
    have hcomp : Finset.univ.filter (fun i : Fin n ↦ u < X i.1 ω) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ X i.1 ω ≤ u) := by
      ext i; simp [not_le]
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  dsimp only
  omega

/-- Monotonicity of `kthMax` in the rank `k`: `M_n^{(l)} ≤ M_n^{(k)}` for `1 ≤ k ≤ l ≤ n`. -/
theorem kthMax_anti_rank {Ω : Type*} (X : ℕ → Ω → ℝ) {n k l : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l)
    (hln : l ≤ n) (ω : Ω) : kthMax X n l ω ≤ kthMax X n k ω := by
  rw [kthMax_le_iff_card_gt_le X (by omega) hln]
  exact ((kthMax_le_iff_card_gt_le X hk1 (by omega) _ ω).mp le_rfl).trans (by omega)

/-- The `k`-th largest order statistic `M_{m,n}^{(k)}` of the delayed block `(X_m, ..., X_{n-1})`
for `1 ≤ k ≤ n - m` (returning `0` otherwise). -/
def kthMaxRange {Ω : Type*} (X : ℕ → Ω → ℝ) (m n k : ℕ) (ω : Ω) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n - m then
    TauCeti.orderStatistic ⟨(n - m) - k, by omega⟩ (fun i : Fin (n - m) ↦ X (m + i.1) ω)
  else 0

/-- Definitional unfolding of `kthMaxRange`. -/
theorem kthMaxRange_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m n k : ℕ) (ω : Ω) :
    kthMaxRange X m n k ω = if hk : 1 ≤ k ∧ k ≤ n - m then
      TauCeti.orderStatistic ⟨(n - m) - k, by omega⟩ (fun i : Fin (n - m) ↦ X (m + i.1) ω)
    else 0 := rfl

/-- For `1 ≤ k ≤ n - m`, `M_{m,n}^{(k)} ≤ u` if and only if at most `k - 1` variables among
`X_m, ..., X_{n-1}` strictly exceed `u`. -/
theorem kthMaxRange_le_iff_card_gt_le {Ω : Type*} (X : ℕ → Ω → ℝ) {m n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n - m) (u : ℝ) (ω : Ω) :
    kthMaxRange X m n k ω ≤ u ↔
      (Finset.univ.filter (fun i : Fin (n - m) ↦ u < X (m + i.1) ω)).card ≤ k - 1 := by
  classical
  rw [kthMaxRange_def, dite_eq_left ⟨hk1, hkn⟩, TauCeti.orderStatistic_le_iff]
  have hpart : (Finset.univ.filter (fun i : Fin (n - m) ↦ X (m + i.1) ω ≤ u)).card +
      (Finset.univ.filter (fun i : Fin (n - m) ↦ u < X (m + i.1) ω)).card = n - m := by
    have hcomp : Finset.univ.filter (fun i : Fin (n - m) ↦ u < X (m + i.1) ω) =
        Finset.univ.filter (fun i : Fin (n - m) ↦ ¬ X (m + i.1) ω ≤ u) := by
      ext i; simp [not_le]
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  dsimp only
  omega

/-- Block maximum `M_n^X(a, b]` over indices `i < n` with `(i + 1) / n ∈ (a, b]`. -/
def intervalMax {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (a b : ℝ) (ω : Ω) : ℝ :=
  let S := (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a b)
  if hS : S.Nonempty then S.sup' hS (fun i ↦ X i ω) else 0

/-- Definitional unfolding of `intervalMax`. -/
theorem intervalMax_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (a b : ℝ) (ω : Ω) :
    intervalMax X n a b ω =
      let S := (Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a b)
      if hS : S.Nonempty then S.sup' hS (fun i ↦ X i ω) else 0 := rfl

/-- When the index set `{i < n | (i + 1) / n ∈ (a, b]}` is nonempty, `intervalMax X n a b ω ≤ u`
is equivalent to `X i ω ≤ u` for every matching index `i`. -/
theorem intervalMax_le_iff {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} {a b u : ℝ}
    (hne : ((Finset.range n).filter (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a b)).Nonempty)
    (ω : Ω) :
    intervalMax X n a b ω ≤ u ↔
      ∀ i ∈ Finset.range n, (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a b → X i ω ≤ u := by
  rw [intervalMax_def]
  dsimp only
  rw [dite_eq_left hne, Finset.sup'_le_iff]
  simp only [Finset.mem_filter, and_imp]

/-! ### 3. Thresholds, Exceedance Point Processes, and Poisson Laws -/

/-- Extreme-value threshold `u_n(x) = a_n⁻¹ * x + b_n`. -/
def threshold (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (a n)⁻¹ * x + b n

/-- Definitional unfolding of `threshold`. -/
theorem threshold_def (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    threshold a b n x = (a n)⁻¹ * x + b n := rfl

/-- When `0 < a n`, `a n * (z - b n) ≤ x` is equivalent to `z ≤ threshold a b n x`. -/
theorem mul_sub_le_iff_le_threshold {a b : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) (z x : ℝ) :
    a n * (z - b n) ≤ x ↔ z ≤ threshold a b n x := by
  rw [threshold_def, mul_sub, sub_le_iff_le_add', ← le_div_iff₀' ha, div_eq_inv_mul, mul_add,
    inv_mul_cancel_left₀ ha.ne', add_comm]

/-- The point process of exceedances `N_n^X = ∑_{i=0}^{n-1} 1_{X_i > u_n(x)} δ_{(i+1)/n}` as a
`Measure ℝ` supported on `(0, 1]`. -/
def exceedanceMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    Measure ℝ :=
  ∑ i ∈ Finset.range n,
    Set.indicator {z : ℝ | threshold a b n x < z} (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
      Measure.dirac (((i : ℝ) + 1) / (n : ℝ))

/-- Definitional unfolding of `exceedanceMeasure`. -/
theorem exceedanceMeasure_def {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    exceedanceMeasure X a b n x ω = ∑ i ∈ Finset.range n,
      Set.indicator {z : ℝ | threshold a b n x < z} (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
        Measure.dirac (((i : ℝ) + 1) / (n : ℝ)) := rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (B : Set α) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Evaluation of `exceedanceMeasure` on any set `B : Set ℝ` as a natural-number count. -/
theorem exceedanceMeasure_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (ω : Ω) (B : Set ℝ)
    [DecidablePred fun i : ℕ ↦ threshold a b n x < X i ω ∧ (((i : ℝ) + 1) / (n : ℝ)) ∈ B] :
    exceedanceMeasure X a b n x ω B =
      (((Finset.range n).filter (fun i : ℕ ↦
        threshold a b n x < X i ω ∧ (((i : ℝ) + 1) / (n : ℝ)) ∈ B)).card : ℝ≥0∞) := by
  classical
  rw [exceedanceMeasure_def, measure_finset_sum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hX : threshold a b n x < X i ω <;> by_cases hB : (((i : ℝ) + 1) / (n : ℝ)) ∈ B <;>
    simp [hX, hB]

/-- `exceedanceMeasure X a b n x ω` is a finite (hence locally finite) measure on `ℝ`. -/
instance instIsFiniteMeasureExceedanceMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ)
    (n : ℕ) (x : ℝ) (ω : Ω) : IsFiniteMeasure (exceedanceMeasure X a b n x ω) := by
  classical
  constructor
  rw [exceedanceMeasure_apply]
  exact ENNReal.natCast_lt_top _

/-- `exceedanceMeasure` bundled as a `LocallyFiniteMeasure ℝ`. -/
def exceedanceProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    LocallyFiniteMeasure ℝ :=
  Measure.toLocallyFiniteMeasure ℝ (exceedanceMeasure X a b n x ω)

/-- Definitional unfolding of `exceedanceProcess`. -/
theorem exceedanceProcess_def {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    exceedanceProcess X a b n x ω =
      Measure.toLocallyFiniteMeasure ℝ (exceedanceMeasure X a b n x ω) := rfl

/-- Coercing `exceedanceProcess` back to `Measure ℝ` recovers `exceedanceMeasure`. -/
@[simp]
theorem coe_exceedanceProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    (exceedanceProcess X a b n x ω : Measure ℝ) = exceedanceMeasure X a b n x ω :=
  Measure.toMeasure_toLocallyFiniteMeasure ℝ _

/-- Measurability of `exceedanceProcess` when each `X i` is measurable. -/
theorem measurable_exceedanceProcess {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    Measurable (exceedanceProcess X a b n x) := by
  refine (Measure.measurable_toLocallyFiniteMeasure (X := ℝ)).comp ?_
  change Measurable fun ω ↦ ∑ i ∈ Finset.range n,
    Set.indicator {z : ℝ | threshold a b n x < z} (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
      Measure.dirac (((i : ℝ) + 1) / (n : ℝ))
  refine Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ ?_
  exact ((measurable_const.indicator measurableSet_Ioi).comp (hX i)).smul_measure _

/-- Homogeneous intensity measure `lam • volume.restrict (Set.Ioc 0 1)` on `ℝ` for `lam ≥ 0`. -/
def poissonIntervalMeasure (lam : ℝ) : Measure ℝ :=
  ENNReal.ofReal lam • volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `poissonIntervalMeasure`. -/
theorem poissonIntervalMeasure_def (lam : ℝ) :
    poissonIntervalMeasure lam = ENNReal.ofReal lam • volume.restrict (Set.Ioc (0 : ℝ) 1) := rfl

/-- `poissonIntervalMeasure lam` is a finite (hence locally finite) Borel measure on `ℝ`. -/
instance instIsFiniteMeasurePoissonIntervalMeasure (lam : ℝ) :
    IsFiniteMeasure (poissonIntervalMeasure lam) := by
  constructor
  rw [poissonIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The law of a homogeneous Poisson point process on `(0, 1]` with intensity `lam` in
`ProbabilityMeasure (LocallyFiniteMeasure ℝ)`. -/
def poissonIntervalLaw (lam : ℝ) : ProbabilityMeasure (LocallyFiniteMeasure ℝ) :=
  (poissonIntervalMeasure lam).poissonLocallyFiniteLaw

/-- Definitional unfolding of `poissonIntervalLaw`. -/
theorem poissonIntervalLaw_def (lam : ℝ) :
    poissonIntervalLaw lam = (poissonIntervalMeasure lam).poissonLocallyFiniteLaw := rfl

/-! ### 4. Multilevel Exceedance Process and Thinned Poisson Process -/

/-- The multilevel exceedance point process `\widetilde{N}_n^X` on `(0, 1] × ℝ` for `s` levels
`x 0, ..., x (s - 1)`. -/
def multilevelExceedanceMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ)
    (x : Fin s → ℝ) (n : ℕ) (ω : Ω) : Measure (ℝ × ℝ) :=
  ∑ j : Fin s, ∑ i ∈ Finset.range n,
    Set.indicator {z : ℝ | threshold a b n (x j) < z} (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
      Measure.dirac ((((i : ℝ) + 1) / (n : ℝ)), ((j.1 : ℝ) + 1))

/-- Definitional unfolding of `multilevelExceedanceMeasure`. -/
theorem multilevelExceedanceMeasure_def {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ)
    (x : Fin s → ℝ) (n : ℕ) (ω : Ω) :
    multilevelExceedanceMeasure X a b s x n ω =
      ∑ j : Fin s, ∑ i ∈ Finset.range n,
        Set.indicator {z : ℝ | threshold a b n (x j) < z} (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
          Measure.dirac ((((i : ℝ) + 1) / (n : ℝ)), ((j.1 : ℝ) + 1)) := rfl

/-- `multilevelExceedanceMeasure` is a finite measure on `ℝ × ℝ`. -/
instance instIsFiniteMeasureMultilevelExceedanceMeasure {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ) (n : ℕ) (ω : Ω) :
    IsFiniteMeasure (multilevelExceedanceMeasure X a b s x n ω) := by
  constructor
  rw [multilevelExceedanceMeasure_def, measure_finset_sum_apply]
  refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
  rw [measure_finset_sum_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  by_cases hX : threshold a b n (x j) < X i ω <;> simp [hX]

/-- `multilevelExceedanceMeasure` bundled as a `LocallyFiniteMeasure (ℝ × ℝ)`. -/
def multilevelExceedanceProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ)
    (x : Fin s → ℝ) (n : ℕ) (ω : Ω) : LocallyFiniteMeasure (ℝ × ℝ) :=
  Measure.toLocallyFiniteMeasure (ℝ × ℝ) (multilevelExceedanceMeasure X a b s x n ω)

/-- Definitional unfolding of `multilevelExceedanceProcess`. -/
theorem multilevelExceedanceProcess_def {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ)
    (x : Fin s → ℝ) (n : ℕ) (ω : Ω) :
    multilevelExceedanceProcess X a b s x n ω =
      Measure.toLocallyFiniteMeasure (ℝ × ℝ) (multilevelExceedanceMeasure X a b s x n ω) := rfl

/-- Coercing `multilevelExceedanceProcess` back to `Measure (ℝ × ℝ)`. -/
@[simp]
theorem coe_multilevelExceedanceProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ)
    (x : Fin s → ℝ) (n : ℕ) (ω : Ω) :
    (multilevelExceedanceProcess X a b s x n ω : Measure (ℝ × ℝ)) =
      multilevelExceedanceMeasure X a b s x n ω :=
  Measure.toMeasure_toLocallyFiniteMeasure (ℝ × ℝ) _

/-- Measurability of `multilevelExceedanceProcess` when each `X i` is measurable. -/
theorem measurable_multilevelExceedanceProcess {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ) (n : ℕ) :
    Measurable (multilevelExceedanceProcess X a b s x n) := by
  refine (Measure.measurable_toLocallyFiniteMeasure (X := ℝ × ℝ)).comp ?_
  change Measurable fun ω ↦ ∑ j : Fin s, ∑ i ∈ Finset.range n,
    Set.indicator {z : ℝ | threshold a b n (x j) < z} (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
      Measure.dirac ((((i : ℝ) + 1) / (n : ℝ)), ((j.1 : ℝ) + 1))
  refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
  refine Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ ?_
  exact ((measurable_const.indicator measurableSet_Ioi).comp (hX i)).smul_measure _

/-- Increment intensities `Δλ_r = -log (cdf G (x r)) - (-log (cdf G (x (r - 1))))` for nested
levels `x 0 ≥ x 1 ≥ ... ≥ x (s - 1)`. -/
def levelIncrementIntensity (G : Measure ℝ) {s : ℕ} (x : Fin s → ℝ) (r : Fin s) : ℝ :=
  if r.1 = 0 then -Real.log (cdf G (x r))
  else -Real.log (cdf G (x r)) - (-Real.log (cdf G (x ⟨r.1 - 1, by omega⟩)))

/-- Definitional unfolding of `levelIncrementIntensity`. -/
theorem levelIncrementIntensity_def (G : Measure ℝ) {s : ℕ} (x : Fin s → ℝ) (r : Fin s) :
    levelIncrementIntensity G x r =
      if r.1 = 0 then -Real.log (cdf G (x r))
      else -Real.log (cdf G (x r)) - (-Real.log (cdf G (x ⟨r.1 - 1, by omega⟩))) := rfl

/-- Deterministic lifting map taking `s` independent Poisson point processes `(Δ^{(0)}, ...,
Δ^{(s-1)})` on `(0, 1]` to the thinned multilevel point process `\widetilde{N} = ∑_{j=0}^{s-1}
N^{(j)} ⊗ δ_{j+1}` where `N^{(j)} = ∑_{r ≤ j} Δ^{(r)}`. -/
def multilevelThinningLift {s : ℕ} (Δ : Fin s → LocallyFiniteMeasure ℝ) :
    LocallyFiniteMeasure (ℝ × ℝ) :=
  ∑ r : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
    Measure.toLocallyFiniteMeasure (ℝ × ℝ)
      ((Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1))))

/-- Definitional unfolding of `multilevelThinningLift`. -/
theorem multilevelThinningLift_def {s : ℕ} (Δ : Fin s → LocallyFiniteMeasure ℝ) :
    multilevelThinningLift Δ =
      ∑ r : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
        Measure.toLocallyFiniteMeasure (ℝ × ℝ)
          ((Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1)))) := rfl

/-- The law of the thinned multilevel Poisson process `\widetilde{N}` on `(0, 1] × ℝ` in
`ProbabilityMeasure (LocallyFiniteMeasure (ℝ × ℝ))`, constructed as the pushforward of `s`
independent Poisson point processes on `(0, 1]` with increment intensities
`levelIncrementIntensity G x r`. -/
def thinnedMultilevelPoissonLaw (G : Measure ℝ) {s : ℕ} (x : Fin s → ℝ) :
    ProbabilityMeasure (LocallyFiniteMeasure (ℝ × ℝ)) :=
  ProbabilityMeasure.map
    ⟨Measure.pi (fun r : Fin s ↦ (poissonIntervalLaw (levelIncrementIntensity G x r) :
      Measure (LocallyFiniteMeasure ℝ))), inferInstance⟩
    multilevelThinningLift

/-- Definitional unfolding of `thinnedMultilevelPoissonLaw`. -/
theorem thinnedMultilevelPoissonLaw_def (G : Measure ℝ) {s : ℕ} (x : Fin s → ℝ) :
    thinnedMultilevelPoissonLaw G x =
      ProbabilityMeasure.map
        ⟨Measure.pi (fun r : Fin s ↦ (poissonIntervalLaw (levelIncrementIntensity G x r) :
          Measure (LocallyFiniteMeasure ℝ))), inferInstance⟩
        multilevelThinningLift := rfl

/-- The joint limit probability `H(x_1, ..., x_k)` of `(a_n(M_n^{(1)} - b_n), ...,
a_n(M_n^{(k)} - b_n))` in Theorem 2.5 and Theorem 3.1, expressed via the thinned Poisson
point processes `N^{(r)}((0, 1]) ≤ r` (`0 ≤ r < k`). -/
def jointOrderStatLimit (G : Measure ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (Measure.pi (fun r : Fin k ↦ (poissonIntervalLaw (levelIncrementIntensity G x r) :
    Measure (LocallyFiniteMeasure ℝ)))).real
    {Δ : Fin k → LocallyFiniteMeasure ℝ |
      ∀ j : Fin k, (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ j.1),
        (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)) ≤ (j.1 : ℝ≥0∞)}

/-- Definitional unfolding of `jointOrderStatLimit`. -/
theorem jointOrderStatLimit_def (G : Measure ℝ) {k : ℕ} (x : Fin k → ℝ) :
    jointOrderStatLimit G x =
      (Measure.pi (fun r : Fin k ↦ (poissonIntervalLaw (levelIncrementIntensity G x r) :
        Measure (LocallyFiniteMeasure ℝ)))).real
        {Δ : Fin k → LocallyFiniteMeasure ℝ |
          ∀ j : Fin k, (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ j.1),
            (Δ r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)) ≤ (j.1 : ℝ≥0∞)} := rfl

/-! ### 5. Coupling Sequence `Z_i` in Lemma 2.9 -/

/-- The conditional coupling sequence `Z_i = X_i 1_{S_n / √n ≤ y} + Y_i 1_{S_n / √n > y}`
introduced in Lemma 2.9 (`\label{eq2.9.1}`). -/
def coupledSeq {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (y : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if partialSum X n ω / Real.sqrt (n : ℝ) ≤ y then X i ω else Y i ω

/-- Definitional unfolding of `coupledSeq`. -/
theorem coupledSeq_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (y : ℝ) (i : ℕ) (ω : Ω) :
    coupledSeq X Y n y i ω =
      if partialSum X n ω / Real.sqrt (n : ℝ) ≤ y then X i ω else Y i ω := rfl

/-- Measurability of `coupledSeq X Y n y i` when `X` and `Y` are measurable. -/
theorem measurable_coupledSeq {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ m : ℕ, Measurable (X m)) (hY : ∀ m : ℕ, Measurable (Y m)) (n : ℕ) (y : ℝ) (i : ℕ) :
    Measurable (coupledSeq X Y n y i) := by
  have hS : Measurable (fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) :=
    (Finset.measurable_fun_sum (Finset.range n) fun m _ ↦ hX m).div_const _
  exact (hX i).ite (hS measurableSet_Iic) (hY i)

/-- Exceedance point process `N_n^Z` of the coupled sequence `Z` in Lemma 2.9. -/
def coupledExceedanceMeasure {Ω : Type*} (X Y : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ)
    (x y : ℝ) (ω : Ω) : Measure ℝ :=
  exceedanceMeasure (coupledSeq X Y n y) a b n x ω

/-- Definitional unfolding of `coupledExceedanceMeasure`. -/
theorem coupledExceedanceMeasure_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ)
    (x y : ℝ) (ω : Ω) :
    coupledExceedanceMeasure X Y a b n x y ω =
      exceedanceMeasure (coupledSeq X Y n y) a b n x ω := rfl

/-- `coupledExceedanceMeasure` bundled as a `LocallyFiniteMeasure ℝ`. -/
def coupledExceedanceProcess {Ω : Type*} (X Y : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ)
    (x y : ℝ) (ω : Ω) : LocallyFiniteMeasure ℝ :=
  exceedanceProcess (coupledSeq X Y n y) a b n x ω

/-- Definitional unfolding of `coupledExceedanceProcess`. -/
theorem coupledExceedanceProcess_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (n : ℕ)
    (x y : ℝ) (ω : Ω) :
    coupledExceedanceProcess X Y a b n x y ω =
      exceedanceProcess (coupledSeq X Y n y) a b n x ω := rfl

end Papers.arxiv_2312_09499
