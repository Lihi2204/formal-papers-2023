module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.DivergenceAmbiguity
public import Papers.arxiv_2303_09196.StatisticalBound
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

/-!
# Weighted Empirical CDF and Stochastic Order Lower Bounds

Weighted empirical cumulative distribution functions (`arXiv:2303.09196`, Section
`\label{sec:statistics}`, `\label{eq:weighted-cdf}` and Figure 1 `\label{fig:cdf-bounds}`):

- `weightedEmpiricalCdf`, `weightedEmpiricalCdf_def`, `weightedEmpiricalCdf_eq_sum_filter`:
  the weighted empirical CDF $F_w^n(x) = \sum_{i=1}^n w_i \mathbf{1}_{[z_{(i)}, +\infty)}(x)$.
- `weightedEmpiricalCdf_at_orderStatistic`: evaluation $F_w^n(z_{(k)}) = \sum_{i \le k} w_i$ at
  distinct order statistics.
- `mem_singleton_add_majorizationCone_iff`, `weightedEmpiricalCdf_le_of_mem_majorizationCone`,
  and `mem_majorizationCone_iff_weightedEmpiricalCdf_le`: equivalence between majorization-cone
  dominance $w \in \{\mu\} + \mathcal{M}^n$ and pointwise empirical CDF domination
  $F_\mu^n(x) \le F_w^n(x)$ for all $x \in \mathbb{R}$.
- `weightedEmpiricalCdf_le_cdf_of_mem`: pointwise lower bound $F_\mu^n(x) \le F(x)$ against the
  true cumulative distribution function $F = \mathrm{cdf}(\mu_{\mathrm{law}})$ when
  $W - \mu \in \mathcal{M}^{m+1}$.
- `weightedEmpiricalCdf_figure1_witness`: concrete Figure 1
  (`assets/onesided/onesideddominated.tex`) numerical witness with $z = (0.4, 0.55, 1.0)$,
  $w = (0.26, 0.39, 0.35)$, and $\mu = (0.12, 0.38, 0.50)$.

## Source correspondence

- `content/statistics.tex`, `\label{eq:weighted-cdf}` and discussion (lines 165–180):
  `weightedEmpiricalCdf`, `weightedEmpiricalCdf_def`, `weightedEmpiricalCdf_eq_sum_filter`,
  `weightedEmpiricalCdf_at_orderStatistic`, `mem_singleton_add_majorizationCone_iff`,
  `weightedEmpiricalCdf_le_of_mem_majorizationCone`,
  `mem_majorizationCone_iff_weightedEmpiricalCdf_le`, `weightedEmpiricalCdf_le_cdf_of_mem`.
- `content/statistics.tex`, Figure 1 `\label{fig:cdf-bounds}` (lines 158–163) and
  `assets/onesided/onesideddominated.tex` (lines 16–22): `weightedEmpiricalCdf_figure1_witness`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped Pointwise

namespace Papers.arxiv_2303_09196

private lemma monotone_orderStatistic {n : ℕ} (z : Fin n → ℝ) :
    Monotone (fun i : Fin n ↦ TauCeti.orderStatistic i z) := by
  intro i j hij
  simp only [TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort z hij

private lemma strictMono_orderStatistic_of_injective {n : ℕ} {z : Fin n → ℝ}
    (hz_inj : Function.Injective z) :
    StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i z) := by
  refine (monotone_orderStatistic z).strictMono_of_injective ?_
  intro i j hij
  simp only [TauCeti.orderStatistic_def] at hij
  exact (Tuple.sort z).injective (hz_inj hij)

private lemma filter_orderStatistic_le_eq_Iic {m : ℕ} (z : Fin (m + 1) → ℝ) (x : ℝ)
    (hne : (Finset.univ.filter (fun i : Fin (m + 1) ↦ TauCeti.orderStatistic i z ≤ x)).Nonempty) :
    Finset.univ.filter (fun i : Fin (m + 1) ↦ TauCeti.orderStatistic i z ≤ x) =
      Finset.Iic ((Finset.univ.filter
        (fun i : Fin (m + 1) ↦ TauCeti.orderStatistic i z ≤ x)).max' hne) := by
  set S := Finset.univ.filter (fun i : Fin (m + 1) ↦ TauCeti.orderStatistic i z ≤ x)
  set k := S.max' hne
  have hk_mem : k ∈ S := Finset.max'_mem S hne
  have hkx : TauCeti.orderStatistic k z ≤ x := (Finset.mem_filter.mp hk_mem).2
  ext i
  simp only [Finset.mem_Iic]
  refine ⟨fun hi ↦ Finset.le_max' S i hi, fun hik ↦ ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (monotone_orderStatistic z hik).trans hkx⟩

/-- **Weighted empirical CDF (`eq:weighted-cdf`)**: for weights `w : Fin n → ℝ` and sample tuple
`z : Fin n → ℝ`, $F_w^n(x) = \sum_{i=1}^n w_i \mathbf{1}_{[z_{(i)}, +\infty)}(x)$. -/
def weightedEmpiricalCdf {n : ℕ} (w z : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, w i * if TauCeti.orderStatistic i z ≤ x then (1 : ℝ) else 0

/-- Definitional unfolding of `weightedEmpiricalCdf`. -/
lemma weightedEmpiricalCdf_def {n : ℕ} (w z : Fin n → ℝ) (x : ℝ) :
    weightedEmpiricalCdf w z x =
      ∑ i : Fin n, w i * if TauCeti.orderStatistic i z ≤ x then (1 : ℝ) else 0 :=
  rfl

/-- Representation of `weightedEmpiricalCdf w z x` as the sum of weights `w i` over sorted indices
`i` with `TauCeti.orderStatistic i z ≤ x`. -/
theorem weightedEmpiricalCdf_eq_sum_filter {n : ℕ} (w z : Fin n → ℝ) (x : ℝ) :
    weightedEmpiricalCdf w z x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ TauCeti.orderStatistic i z ≤ x), w i := by
  rw [weightedEmpiricalCdf_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- For `m ≠ 0`, `weightedEmpiricalCdf (barycenter m) z x` coincides with the canonical empirical
CDF `ProbabilityTheory.empiricalCdfOfFintype z x`
(`PaperLib.Statistics.Nonparametric.EmpiricalCdf`). -/
theorem weightedEmpiricalCdf_barycenter_eq_empiricalCdf {m : ℕ} [NeZero m]
    (z : Fin m → ℝ) (x : ℝ) :
    weightedEmpiricalCdf (barycenter m) z x = ProbabilityTheory.empiricalCdfOfFintype z x := by
  rw [weightedEmpiricalCdf_def, ProbabilityTheory.empiricalCdfOfFintype_apply,
    Fintype.card_fin, Finset.mul_sum]
  refine Fintype.sum_equiv (Tuple.sort z) _ _ fun i ↦ ?_
  rw [barycenter_apply, TauCeti.orderStatistic_def]
  by_cases hi : z (Tuple.sort z i) ≤ x <;> simp [hi]

/-- When `z` has pairwise distinct coordinates, evaluating `weightedEmpiricalCdf w z` at the
`k`-th order statistic `TauCeti.orderStatistic k z` yields the `k`-th prefix sum of `w`. -/
theorem weightedEmpiricalCdf_at_orderStatistic {m : ℕ} (w : Fin (m + 1) → ℝ)
    {z : Fin (m + 1) → ℝ} (hz_inj : Function.Injective z) (k : Fin (m + 1)) :
    weightedEmpiricalCdf w z (TauCeti.orderStatistic k z) = ∑ i ∈ Finset.Iic k, w i := by
  rw [weightedEmpiricalCdf_eq_sum_filter]
  have hfilter :
      Finset.univ.filter (fun i : Fin (m + 1) ↦
        TauCeti.orderStatistic i z ≤ TauCeti.orderStatistic k z) = Finset.Iic k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact (strictMono_orderStatistic_of_injective hz_inj).le_iff_le
  rw [hfilter]

/-- Membership in `{μ} + majorizationCone n` is equivalent to `w - μ ∈ majorizationCone n`. -/
theorem mem_singleton_add_majorizationCone_iff {n : ℕ} (w μ : Fin n → ℝ) :
    w ∈ ({μ} : Set (Fin n → ℝ)) + majorizationCone n ↔ w - μ ∈ majorizationCone n := by
  constructor
  · rintro ⟨_, rfl, s, hs, rfl⟩
    simpa [add_sub_cancel_left] using hs
  · intro hdiff
    exact ⟨μ, rfl, w - μ, hdiff, add_sub_cancel μ w⟩

/-- If `w - μ ∈ majorizationCone (m + 1)`, then `weightedEmpiricalCdf μ z x ≤
weightedEmpiricalCdf w z x` for every sample vector `z` and threshold `x : ℝ`. -/
theorem weightedEmpiricalCdf_le_of_mem_majorizationCone {m : ℕ} {w μ : Fin (m + 1) → ℝ}
    (hdiff : w - μ ∈ majorizationCone (m + 1)) (z : Fin (m + 1) → ℝ) (x : ℝ) :
    weightedEmpiricalCdf μ z x ≤ weightedEmpiricalCdf w z x := by
  rw [weightedEmpiricalCdf_eq_sum_filter, weightedEmpiricalCdf_eq_sum_filter]
  set S := Finset.univ.filter (fun i : Fin (m + 1) ↦ TauCeti.orderStatistic i z ≤ x)
  by_cases hSne : S.Nonempty
  · have hS : S = Finset.Iic (S.max' hSne) := filter_orderStatistic_le_eq_Iic z x hSne
    rw [hS]
    have hk := hdiff.1 (S.max' hSne)
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_nonneg] at hk
    exact hk
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simp [hSne]

/-- When `∑ i, w i = ∑ i, μ i` and `z` has pairwise distinct coordinates,
`w - μ ∈ majorizationCone (m + 1)` holds if and only if `weightedEmpiricalCdf μ z x ≤
weightedEmpiricalCdf w z x` for all `x : ℝ`. -/
theorem mem_majorizationCone_iff_weightedEmpiricalCdf_le {m : ℕ} {w μ : Fin (m + 1) → ℝ}
    (hsum : ∑ i : Fin (m + 1), w i = ∑ i : Fin (m + 1), μ i)
    {z : Fin (m + 1) → ℝ} (hz_inj : Function.Injective z) :
    w - μ ∈ majorizationCone (m + 1) ↔
      ∀ x : ℝ, weightedEmpiricalCdf μ z x ≤ weightedEmpiricalCdf w z x := by
  constructor
  · intro hdiff x
    exact weightedEmpiricalCdf_le_of_mem_majorizationCone hdiff z x
  · intro hle
    rw [mem_majorizationCone_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk := hle (TauCeti.orderStatistic k z)
      rw [weightedEmpiricalCdf_at_orderStatistic μ hz_inj k,
        weightedEmpiricalCdf_at_orderStatistic w hz_inj k] at hk
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_nonneg]
      exact hk
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, sub_self]

/-- **Stochastic order CDF lower bound (`fig:cdf-bounds`)**: whenever the coverage vector
`coverages (cdf μ_law) z` satisfies `coverages (cdf μ_law) z - μ ∈ majorizationCone (m + 1)`,
the weighted empirical CDF `weightedEmpiricalCdf μ z` lower bounds `cdf μ_law` everywhere on `ℝ`. -/
theorem weightedEmpiricalCdf_le_cdf_of_mem {m : ℕ} {μ_law : Measure ℝ} (z : Fin (m + 1) → ℝ)
    {μ : Fin (m + 1) → ℝ} (hdiff : coverages (cdf μ_law) z - μ ∈ majorizationCone (m + 1))
    (x : ℝ) :
    weightedEmpiricalCdf μ z x ≤ cdf μ_law x := by
  refine (weightedEmpiricalCdf_le_of_mem_majorizationCone hdiff z x).trans ?_
  rw [weightedEmpiricalCdf_eq_sum_filter]
  set S := Finset.univ.filter (fun i : Fin (m + 1) ↦ TauCeti.orderStatistic i z ≤ x)
  by_cases hSne : S.Nonempty
  · set k := S.max' hSne
    have hkx : TauCeti.orderStatistic k z ≤ x :=
      (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hS : S = Finset.Iic k := filter_orderStatistic_le_eq_Iic z x hSne
    rw [hS, sum_Iic_coverages]
    exact monotone_cdf μ_law hkx
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simp only [hSne, Finset.sum_empty]
    exact cdf_nonneg μ_law x

/-- Concrete Figure 1 (`assets/onesided/onesideddominated.tex`) numerical witness with
`z = ![0.4, 0.55, 1.0]`, `w = ![0.26, 0.39, 0.35]`, and `μ = ![0.12, 0.38, 0.50]`, verifying
`w ∈ simplex 3`, `μ ∈ simplex 3`, `w - μ ∈ majorizationCone 3`, and
`weightedEmpiricalCdf μ z x ≤ weightedEmpiricalCdf w z x` for all `x : ℝ`. -/
theorem weightedEmpiricalCdf_figure1_witness :
    let z : Fin 3 → ℝ := ![0.4, 0.55, 1.0]
    let w : Fin 3 → ℝ := ![0.26, 0.39, 0.35]
    let μ : Fin 3 → ℝ := ![0.12, 0.38, 0.50]
    w ∈ simplex 3 ∧ μ ∈ simplex 3 ∧ w - μ ∈ majorizationCone 3 ∧
      ∀ x : ℝ, weightedEmpiricalCdf μ z x ≤ weightedEmpiricalCdf w z x := by
  dsimp only
  have hw : (![0.26, 0.39, 0.35] : Fin 3 → ℝ) ∈ simplex 3 := by
    rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
    fin_cases i <;> simp <;> norm_num
  have hμ : (![0.12, 0.38, 0.50] : Fin 3 → ℝ) ∈ simplex 3 := by
    rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
    fin_cases i <;> simp <;> norm_num
  have hdiff : (![0.26, 0.39, 0.35] : Fin 3 → ℝ) - ![0.12, 0.38, 0.50] ∈ majorizationCone 3 := by
    rw [mem_majorizationCone_iff]
    refine ⟨fun k ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
    fin_cases k
    · change 0 ≤ ∑ j ∈ Finset.Iic (0 : Fin 3), _
      have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
      rw [h0, Finset.sum_singleton]
      simp only [Pi.sub_apply, Matrix.cons_val_zero]
      norm_num
    · change 0 ≤ ∑ j ∈ Finset.Iic (1 : Fin 3), _
      have h1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
      rw [h1, Finset.sum_pair (by decide)]
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · change 0 ≤ ∑ j ∈ Finset.Iic (2 : Fin 3), _
      have h2 : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
      rw [h2]
      simp only [Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  exact ⟨hw, hμ, hdiff, fun x ↦ weightedEmpiricalCdf_le_of_mem_majorizationCone hdiff _ x⟩

end Papers.arxiv_2303_09196
