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

public import Papers.arxiv_2303_09196.Cones
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Probability.Distributions.Dirichlet.Spacing
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.Cdf

/-!
# Coverages, Stochastic Order, and Main Mean Bound

Statistical framework for ordered risk minimization (`arXiv:2303.09196`, Section
`\label{sec:statistics}`), built on `TauCeti.orderStatistic`, `TauCeti.tupleSpacings`,
`TauCeti.Probability.dirichletMeasure`, `MeasureTheory.Measure.quantile`, and
`ProbabilityTheory.cdf`:

- `uniformSimplexMeasure`: the uniform probability distribution on `simplex n` obtained by pushing
  `TauCeti.Probability.dirichletMeasure (fun _ ↦ 1)` to `Fin n → ℝ`.
- `coverages`, `coverages_mem_simplex`, `ae_mem_simplex_coverages`: the probability coverages
  $W_i = F(Z_{(i)}) - F(Z_{(i-1)})$ with $F(Z_{(0)}) = 0$, lying in `simplex (m + 1)`.
- `mean_bound_main`, `mean_bound_main_essSup`, `mean_bound_main_real` (`prop:mean-bound-main`):
  finite-sample ordered-risk bound in terms of $P[W \in \mathcal{A} + \mathcal{M}^n]$.
- `coverages_stochastic_order`, `coverages_stochastic_order_essSup`,
  `coverages_eq_uniformSimplex_of_continuous_cdf`, and
  `coverages_eq_uniformSimplex_of_continuous_cdf_essSup` (`cor:coverages-stochastic-order`):
  stochastic domination $W \in \mathcal{A} + \mathcal{M}^n$ versus $\nu \sim \mathrm{U}[\Delta^n]$
  via quantile coupling, and exact distributional identity when $F$ is continuous.
- `mean_bound_uniformSimplex`, `mean_bound_uniformSimplex_essSup`, and
  `mean_bound_uniformSimplex_real` (`cor:mean-bound-main`): distribution-free calibration lower
  bound $\mathbb{P}[\sup_{\mu \in \mathcal{A}} \sum \mu_i Z_i \ge \mathbb{E}[Z]] \ge
  \mathbb{P}[\nu \in \mathcal{A} + \mathcal{M}^n]$, plus `exists_mean_bound_uniformSimplex_witness`.

## Source correspondence

- `content/statistics.tex`, `\label{eq:coverages}` (lines 9–14): `coverages`,
  `coverages_mem_simplex`, `ae_mem_simplex_coverages`.
- `content/statistics.tex`, Proposition `\label{prop:mean-bound-main}` (lines 57–96):
  `mean_bound_main`, `mean_bound_main_essSup`, `mean_bound_main_real`.
- `content/statistics.tex`, Lemma `\label{cor:coverages-stochastic-order}` (lines 101–150):
  `coverages_stochastic_order`, `coverages_stochastic_order_essSup`,
  `coverages_eq_uniformSimplex_of_continuous_cdf`,
  `coverages_eq_uniformSimplex_of_continuous_cdf_essSup`.
- `content/statistics.tex`, Theorem `\label{cor:mean-bound-main}` (lines 185–190):
  `mean_bound_uniformSimplex`, `mean_bound_uniformSimplex_essSup`,
  `mean_bound_uniformSimplex_real`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Uniform simplex measure, topological closure of Minkowski sum, and coverages -/

section Setup

/-- The uniform distribution $\mathrm{U}[\Delta^n]$ on `simplex n ⊆ (Fin n → ℝ)`, obtained by
pushing forward `TauCeti.Probability.dirichletMeasure (fun _ ↦ 1)` from `EuclideanSpace ℝ (Fin n)`
to `Fin n → ℝ`. -/
def uniformSimplexMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))).map
    (EuclideanSpace.equiv (Fin n) ℝ)

/-- Definitional unfolding of `uniformSimplexMeasure`. -/
lemma uniformSimplexMeasure_def (n : ℕ) :
    uniformSimplexMeasure n =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))).map
        (EuclideanSpace.equiv (Fin n) ℝ) :=
  rfl

/-- For `n = m + 1`, `uniformSimplexMeasure (m + 1)` is a probability measure. -/
instance instIsProbabilityMeasure_uniformSimplexMeasure (m : ℕ) :
    IsProbabilityMeasure (uniformSimplexMeasure (m + 1)) := by
  have : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  exact (Measure.isProbabilityMeasure_map_iff
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.measurable.aemeasurable).mpr this

/-- `uniformSimplexMeasure (m + 1)` is supported almost everywhere on `simplex (m + 1)`. -/
theorem ae_mem_simplex_uniformSimplexMeasure (m : ℕ) :
    ∀ᵐ ν ∂uniformSimplexMeasure (m + 1), ν ∈ simplex (m + 1) := by
  have hmem : ∀ᵐ x ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ)),
      EuclideanSpace.equiv (Fin (m + 1)) ℝ x ∈ simplex (m + 1) := by
    filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure] with x hx
    rwa [simplex_eq_range_stdSimplex]
  exact ae_map_iff (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.measurable.aemeasurable
    (isClosed_simplex (m + 1)).measurableSet |>.mpr hmem

/-- `uniformSimplexMeasure (m + 1)` equals the pushforward of `m` iid unit-uniform coordinates
under `TauCeti.tupleSpacings 0 1` of their order statistics. -/
theorem uniformSimplexMeasure_eq_map_tupleSpacings (m : ℕ) :
    uniformSimplexMeasure (m + 1) =
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x)) := by
  have heq : (fun x : Fin m → ℝ ↦
      TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x)) =
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ) ∘
        (fun x : Fin m → ℝ ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x))) := by
    ext x i
    simp
  have hmeas : Measurable (fun x : Fin m → ℝ ↦
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x))) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.measurable.comp
      ((TauCeti.measurable_tupleSpacings 0 1).comp (by fun_prop))
  rw [uniformSimplexMeasure_def,
    ← TauCeti.Probability.map_tupleSpacings_orderStatistics_pi_uniformMeasure m,
    Measure.map_map (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.measurable hmeas, ← heq]

/-- The Minkowski sum `K + C` of a compact set `K` and a closed set `C` in `Fin n → ℝ` is closed
(and hence Borel measurable). -/
theorem isClosed_add_of_isCompact_of_isClosed {n : ℕ} {K C : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hC : IsClosed C) : IsClosed (K + C) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  choose k hk c hc hkc using hu
  obtain ⟨k₀, hk₀, φ, hφ, hlim⟩ := hK.isSeqCompact hk
  have hclim : Tendsto (fun j ↦ c (φ j)) atTop (𝓝 (x - k₀)) := by
    have heq : (fun j ↦ c (φ j)) = fun j ↦ u (φ j) - k (φ j) := by
      ext j i
      have h := congrFun (hkc (φ j)) i
      simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
      linarith
    rw [heq]
    exact (hux.comp hφ.tendsto_atTop).sub hlim
  have hc₀ : x - k₀ ∈ C := hC.mem_of_tendsto hclim (Eventually.of_forall fun j ↦ hc (φ j))
  exact ⟨k₀, hk₀, x - k₀, hc₀, by ext i; simp⟩

/-- When `A : Set (Fin n → ℝ)` is compact, `A + majorizationCone n` is Borel measurable. -/
theorem measurableSet_add_majorizationCone_of_isCompact {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsCompact A) : MeasurableSet (A + majorizationCone n) :=
  (isClosed_add_of_isCompact_of_isClosed hA (isClosed_majorizationCone n)).measurableSet

/-- **Coverages (`eq:coverages`)**: given a cumulative distribution function `F : ℝ → ℝ` and a
tuple `z : Fin (m + 1) → ℝ`, the coverage `coverages F z i` is $F(z_{(i)}) - F(z_{(i-1)})$ for
`0 < i` and $F(z_{(0)})$ for `i = 0` (modeling $Z_{(0)} = -\infty$ with $F(-\infty) = 0$). -/
def coverages {m : ℕ} (F : ℝ → ℝ) (z : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if h : 0 < i.1 then
    F (TauCeti.orderStatistic i z) - F (TauCeti.orderStatistic ⟨i.1 - 1, by omega⟩ z)
  else F (TauCeti.orderStatistic 0 z)

/-- Definitional unfolding of `coverages`. -/
lemma coverages_def {m : ℕ} (F : ℝ → ℝ) (z : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    coverages F z i =
      if h : 0 < i.1 then
        F (TauCeti.orderStatistic i z) - F (TauCeti.orderStatistic ⟨i.1 - 1, by omega⟩ z)
      else F (TauCeti.orderStatistic 0 z) :=
  rfl

/-- Prefix sums of `coverages F z` telescope to $F(z_{(k)})$. -/
theorem sum_Iic_coverages {m : ℕ} (F : ℝ → ℝ) (z : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    ∑ i ∈ Finset.Iic k, coverages F z i = F (TauCeti.orderStatistic k z) := by
  induction k using Fin.induction with
  | zero =>
    have hIic : Finset.Iic (0 : Fin (m + 1)) = {0} := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_singleton]; exact Fin.le_zero_iff
    rw [hIic, Finset.sum_singleton, coverages_def]; simp
  | succ r ih =>
    have hset : Finset.Iic r.succ = insert r.succ (Finset.Iic r.castSucc) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.val_succ,
        Fin.val_castSucc, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]), ih, coverages_def]
    have hpos : 0 < r.succ.1 := by simp
    have hprev : (⟨r.succ.1 - 1, by simp⟩ : Fin (m + 1)) = r.castSucc := by ext; simp
    simp only [hpos, ↓reduceDIte, hprev]; ring

/-- Measurability of `z ↦ coverages F z` for any monotone `F : ℝ → ℝ`. -/
theorem measurable_coverages {m : ℕ} {F : ℝ → ℝ} (hF : Monotone F) :
    Measurable (coverages F (m := m)) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hpos : 0 < i.1
  · convert (hF.measurable.comp (TauCeti.measurable_orderStatistic i)).sub
      (hF.measurable.comp (TauCeti.measurable_orderStatistic ⟨i.1 - 1, by omega⟩)) using 1
    ext z; simp [coverages_def, hpos]
  · convert hF.measurable.comp (TauCeti.measurable_orderStatistic (0 : Fin (m + 1))) using 1
    ext z; simp [coverages_def, hpos]

/-- When `∀ j : Fin m, z j ≤ zMax`, adjoining `zMax` as the `(m + 1)`-st coordinate appends
`zMax` at the top of the sorted tuple. -/
theorem orderStatistic_snoc_eq {m : ℕ} {z : Fin m → ℝ} {zMax : ℝ} (hz : ∀ j : Fin m, z j ≤ zMax)
    (k : Fin (m + 1)) :
    TauCeti.orderStatistic k (Fin.snoc z zMax) =
      (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i z) zMax : Fin (m + 1) → ℝ) k := by
  let τ : Equiv.Perm (Fin m) := Tuple.sort z
  let mapSnoc (σ : Equiv.Perm (Fin m)) (i : Fin (m + 1)) : Fin (m + 1) :=
    if h : i.1 < m then (σ ⟨i.1, h⟩).castSucc else Fin.last m
  have hmap_inv (σ : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
      mapSnoc σ.symm (mapSnoc σ i) = i := by
    by_cases h : i.1 < m
    · have hlt : (σ ⟨i.1, h⟩).castSucc.1 < m := (σ ⟨i.1, h⟩).2
      simp only [mapSnoc, h, hlt, ↓reduceDIte]
      ext
      simp [Fin.eta]
    · have hilast : i = Fin.last m := by rw [Fin.ext_iff, Fin.val_last]; omega
      subst hilast
      simp [mapSnoc]
  let τ' : Equiv.Perm (Fin (m + 1)) :=
    { toFun := mapSnoc τ
      invFun := mapSnoc τ.symm
      left_inv := hmap_inv τ
      right_inv := hmap_inv τ.symm }
  have hcomp : Fin.snoc z zMax ∘ τ' =
      (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i z) zMax : Fin (m + 1) → ℝ) := by
    ext i
    simp only [Function.comp_apply, τ', mapSnoc]
    induction i using Fin.lastCases with
    | last =>
      simp
    | cast r =>
      simp only [Equiv.coe_fn_mk, Fin.val_castSucc, r.2, ↓reduceDIte, Fin.eta, Fin.snoc_castSucc,
        TauCeti.orderStatistic_def, τ]
  have hmono : Monotone (Fin.snoc z zMax ∘ τ') := by
    rw [hcomp]
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_rfl
      | cast r =>
        simpa only [Fin.snoc_castSucc, Fin.snoc_last, TauCeti.orderStatistic_def] using hz (τ r)
    | cast rb =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last rb))
      | cast ra =>
        have hrab : ra ≤ rb := by
          simpa only [Fin.castSucc_le_castSucc_iff] using hab
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, TauCeti.orderStatistic_def,
          TauCeti.orderStatistic_def]
        exact Tuple.monotone_sort z hrab
  have huniq := Tuple.unique_monotone (Tuple.monotone_sort (Fin.snoc z zMax)) hmono
  rw [TauCeti.orderStatistic_def]
  exact congrFun (huniq.trans hcomp) k

/-- When `∀ j : Fin m, z j ≤ zMax` and `F zMax = 1`, `coverages F (Fin.snoc z zMax)` coincides
with `TauCeti.tupleSpacings 0 1` of the sorted `F`-values. -/
theorem coverages_snoc_eq_tupleSpacings {m : ℕ} {F : ℝ → ℝ} {z : Fin m → ℝ} {zMax : ℝ}
    (hz : ∀ j : Fin m, z j ≤ zMax) (hFmax : F zMax = 1) :
    coverages F (Fin.snoc z zMax) =
      TauCeti.tupleSpacings 0 1 (fun i : Fin m ↦ F (TauCeti.orderStatistic i z)) := by
  ext i
  rw [coverages_def, TauCeti.tupleSpacings_apply]
  have hos (k : Fin (m + 1)) :
      F (TauCeti.orderStatistic k (Fin.snoc z zMax)) =
        (Fin.snoc (fun r : Fin m ↦ F (TauCeti.orderStatistic r z)) 1 : Fin (m + 1) → ℝ) k := by
    rw [orderStatistic_snoc_eq hz k]
    induction k using Fin.lastCases with
    | last => simp [hFmax]
    | cast r => simp [Fin.snoc_castSucc]
  induction i using Fin.induction with
  | zero =>
    have hnot : ¬ (0 < (0 : Fin (m + 1)).1) := by simp
    simp only [hnot, ↓reduceDIte, hos 0, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
      sub_zero]
  | succ r _ =>
    have hpos : 0 < r.succ.1 := by simp
    have hprev : (⟨r.succ.1 - 1, by simp⟩ : Fin (m + 1)) = r.castSucc := by ext; simp
    simp only [hpos, ↓reduceDIte, hprev, hos r.succ, hos r.castSucc, Fin.castSucc_succ,
      Fin.cons_succ]

/-- When `F` is monotone and nonnegative with `F zMax = 1` and `z j ≤ zMax` for all `j`, the
coverage vector `coverages F (Fin.snoc z zMax)` belongs to `simplex (m + 1)`. -/
theorem coverages_mem_simplex {m : ℕ} {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_nonneg : ∀ x, 0 ≤ F x) {z : Fin m → ℝ} {zMax : ℝ} (hz : ∀ j : Fin m, z j ≤ zMax)
    (hFmax : F zMax = 1) :
    coverages F (Fin.snoc z zMax) ∈ simplex (m + 1) := by
  rw [mem_simplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [coverages_def]
    by_cases h : 0 < i.1
    · simp only [h, ↓reduceDIte, sub_nonneg]
      apply hF_mono
      simp only [TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort (Fin.snoc z zMax) (Fin.mk_le_mk.mpr (Nat.sub_le _ _))
    · simp only [h, ↓reduceDIte]
      exact hF_nonneg _
  · rw [coverages_snoc_eq_tupleSpacings hz hFmax, TauCeti.sum_tupleSpacings, sub_zero]

/-- Almost surely under `P`, the CDF coverages of `m` samples with marginal law `μ` bounded above
almost surely by `zMax` lie in `simplex (m + 1)`. -/
theorem ae_mem_simplex_coverages {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax)
    {Z : Fin m → Ω → ℝ} (hlaw : ∀ i, HasLaw (Z i) μ P) :
    ∀ᵐ ω ∂P, coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) zMax) ∈ simplex (m + 1) := by
  have hae_Z : ∀ᵐ ω ∂P, ∀ i : Fin m, Z i ω ≤ zMax :=
    ae_all_iff.mpr fun i ↦ ((hlaw i).ae_iff (measurable_id.le' measurable_const)).mpr hZmax
  have hFmax : cdf μ zMax = 1 := Measure.cdf_eq_one_of_ae_le μ hZmax
  filter_upwards [hae_Z] with ω hZ
  exact coverages_mem_simplex (monotone_cdf μ) (cdf_nonneg μ) hZ hFmax

end Setup

/-! ### Main finite-sample mean bound (`prop:mean-bound-main`) -/

section MeanBound

/-- **CDF-expectation upper bound**: for any real probability law `μ` with `Integrable id μ` and
any nondecreasing tuple `zSorted : Fin (m + 1) → ℝ` bounding `μ` almost surely (`∀ᵐ x ∂μ, x ≤
zSorted (Fin.last m)`), $\int x \, d\mu \le \sum_{i} z_{(i)} w_i$ where `w` are the CDF increments
of `zSorted`. -/
theorem integral_le_sum_mul_cdf_increments {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {zSorted : Fin (m + 1) → ℝ} (hz_mono : Monotone zSorted)
    (hz_top : ∀ᵐ x ∂μ, x ≤ zSorted (Fin.last m)) :
    ∫ x, x ∂μ ≤
      ∑ i : Fin (m + 1),
        zSorted i * (if h : 0 < i.1 then cdf μ (zSorted i) - cdf μ (zSorted ⟨i.1 - 1, by omega⟩)
          else cdf μ (zSorted 0)) := by
  let B : Fin (m + 1) → Set ℝ := fun i ↦
    if h : 0 < i.1 then Set.Ioc (zSorted ⟨i.1 - 1, by omega⟩) (zSorted i)
    else Set.Iic (zSorted 0)
  have hB_meas (i : Fin (m + 1)) : MeasurableSet (B i) := by
    by_cases h : 0 < i.1
    · simp only [B, h, ↓reduceDIte]; exact measurableSet_Ioc
    · simp only [B, h, ↓reduceDIte]; exact measurableSet_Iic
  have hB_le {i : Fin (m + 1)} {x : ℝ} (hxi : x ∈ B i) : x ≤ zSorted i := by
    by_cases hi : 0 < i.1
    · simp only [B, hi, ↓reduceDIte, Set.mem_Ioc] at hxi; exact hxi.2
    · simp only [B, hi, ↓reduceDIte, Set.mem_Iic] at hxi
      have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
      subst hi0; exact hxi
  have hB_disj : Pairwise (Disjoint on B) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hj_pos : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hi_le : i ≤ ⟨j.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    simp only [B, hj_pos, ↓reduceDIte, Set.mem_Ioc] at hxj
    exact absurd ((hB_le hxi).trans (hz_mono hi_le)) (not_le_of_gt hxj.1)
  have hB_union : (⋃ i : Fin (m + 1), B i) = Set.Iic (zSorted (Fin.last m)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic]
    constructor
    · rintro ⟨i, hxi⟩
      exact (hB_le hxi).trans (hz_mono (Fin.le_last i))
    · intro hx
      by_cases h0 : x ≤ zSorted 0
      · exact ⟨0, by simp [B, h0]⟩
      · let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ x ≤ zSorted i
        have hSne : S.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        let j := S.min' hSne
        have hj_mem : x ≤ zSorted j := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hj_ne0 : j ≠ 0 := by
          intro h; rw [h] at hj_mem; exact h0 hj_mem
        have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj_ne0 (Fin.ext h)
        let prev : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
        have hprev_lt : prev < j := Fin.mk_lt_mk.mpr (Nat.sub_lt hj_pos zero_lt_one)
        have hprev_not : ¬ (x ≤ zSorted prev) := fun h ↦
          absurd (Finset.min'_le S prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            (not_le_of_gt hprev_lt)
        refine ⟨j, ?_⟩
        simp only [B, hj_pos, ↓reduceDIte, Set.mem_Ioc]
        exact ⟨lt_of_not_ge hprev_not, hj_mem⟩
  have hrestrict : μ.restrict (Set.Iic (zSorted (Fin.last m))) = μ :=
    Measure.restrict_eq_self_of_ae_mem hz_top
  have hsplit : ∫ x, x ∂μ = ∑ i : Fin (m + 1), ∫ x in B i, x ∂μ := by
    calc ∫ x, x ∂μ = ∫ x in Set.Iic (zSorted (Fin.last m)), x ∂μ := by rw [hrestrict]
      _ = ∫ x in ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), B i, x ∂μ := by
          congr 1; simp [hB_union]
      _ = ∑ i : Fin (m + 1), ∫ x in B i, x ∂μ :=
          integral_biUnion_finset Finset.univ (fun i _ ↦ hB_meas i)
            (fun i _ j _ hij ↦ hB_disj hij) (fun i _ ↦ hInt.integrableOn)
  rw [hsplit]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hterm : ∫ x in B i, x ∂μ ≤ ∫ _ in B i, zSorted i ∂μ :=
    setIntegral_mono_on hInt.integrableOn
      ((integrableOn_const_iff).mpr (Or.inr (measure_lt_top μ (B i)))) (hB_meas i) fun _ hxi ↦
      hB_le hxi
  have hconst : ∫ _ in B i, zSorted i ∂μ =
      zSorted i * (if h : 0 < i.1 then cdf μ (zSorted i) - cdf μ (zSorted ⟨i.1 - 1, by omega⟩)
        else cdf μ (zSorted 0)) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    by_cases hi : 0 < i.1
    · simp only [B, hi, ↓reduceDIte]
      exact Measure.measureReal_Ioc_eq_cdf_sub μ
        (hz_mono (Fin.mk_le_mk.mpr (Nat.sub_le _ _)))
    · simp only [B, hi, ↓reduceDIte]
      have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
      subst hi0
      rw [← cdf_eq_real]
  exact hterm.trans_eq hconst

/-- **Proposition 1 (`prop:mean-bound-main`)**: for any permutation-invariant ambiguity set
`A ⊆ simplex (m + 1)` and any bounded-above integrable random variable with law `μ` and `m` iid
samples `Z : Fin m → Ω → ℝ` plus `zMax` bounding `μ` almost surely (`∀ᵐ x ∂μ, x ≤ zMax`),
$\mathbb{P}[\mathrm{orderedRisk}\, A\, (Z_1, \dots, Z_m, z_{\max}) \ge \mathbb{E}[Z]] \ge
\mathbb{P}[W \in A + \mathcal{M}^{m+1}]$. -/
theorem mean_bound_main {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax)
    {Z : Fin m → Ω → ℝ} (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hAperm : Convex.IsPermInvariant A) :
    P.real {ω | coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) zMax) ∈
        A + majorizationCone (m + 1)} ≤
      P.real {ω | ((∫ x, x ∂μ : ℝ) : EReal) ≤
        orderedRisk A (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
  let W_fn : Ω → Fin (m + 1) → ℝ := fun ω ↦ coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) zMax)
  let Z_full : Ω → Fin (m + 1) → ℝ := fun ω ↦ Fin.snoc (fun i ↦ Z i ω) zMax
  have hae_Z : ∀ᵐ ω ∂P, ∀ i : Fin m, Z i ω ≤ zMax :=
    ae_all_iff.mpr fun i ↦ ((hlaw i).ae_iff (measurable_id.le' measurable_const)).mpr hZmax
  have hae_impl : ∀ᵐ ω ∂P, W_fn ω ∈ A + majorizationCone (m + 1) →
      ((∫ x, x ∂μ : ℝ) : EReal) ≤ orderedRisk A (Z_full ω) := by
    filter_upwards [hae_Z] with ω hZ hW
    let zSorted : Fin (m + 1) → ℝ := fun k ↦ TauCeti.orderStatistic k (Z_full ω)
    have hz_mono : Monotone zSorted := fun a b hab ↦ by
      simp only [zSorted, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort (Z_full ω) hab
    have hz_last : zSorted (Fin.last m) = zMax := by
      dsimp [zSorted, Z_full]
      rw [orderStatistic_snoc_eq hZ (Fin.last m), Fin.snoc_last]
    have hz_top : ∀ᵐ x ∂μ, x ≤ zSorted (Fin.last m) := hz_last ▸ hZmax
    have hE_le : ∫ x, x ∂μ ≤ W_fn ω ⬝ᵥ zSorted := by
      simpa [dotProduct, mul_comm, W_fn, coverages_def, zSorted] using
        integral_le_sum_mul_cdf_increments hInt hz_mono hz_top
    have hE_ereal :
        ((∫ x, x ∂μ : ℝ) : EReal) ≤ orderedRisk (A + majorizationCone (m + 1)) zSorted :=
      (EReal.coe_le_coe_iff.mpr hE_le).trans (le_iSup₂_of_le (W_fn ω) hW le_rfl)
    have hcone : orderedRisk (A + majorizationCone (m + 1)) zSorted = orderedRisk A zSorted :=
      orderedRisk_add_majorizationCone A hz_mono
    have hperm : orderedRisk A zSorted = orderedRisk A (Z_full ω) := by
      have hz_eq : zSorted = Z_full ω ∘ Tuple.sort (Z_full ω) := by
        ext k; simp [zSorted, TauCeti.orderStatistic_def]
      rw [hz_eq]
      exact orderedRisk_comp_perm hAperm (Z_full ω) (Tuple.sort (Z_full ω))
    rwa [hcone, hperm] at hE_ereal
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_impl)

/-- **Proposition 1 (`prop:mean-bound-main`, essential-supremum specialization)**: setting
$z_{\max} = \mathrm{ess\,sup}[Z]$ whenever `μ` is essentially bounded above. -/
theorem mean_bound_main_essSup {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) (hbdd : Filter.IsBoundedUnder (· ≤ ·) (ae μ) id)
    {Z : Fin m → Ω → ℝ} (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hAperm : Convex.IsPermInvariant A) :
    P.real {ω | coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) (essSup id μ)) ∈
        A + majorizationCone (m + 1)} ≤
      P.real {ω | ((∫ x, x ∂μ : ℝ) : EReal) ≤
        orderedRisk A (Fin.snoc (fun i ↦ Z i ω) (essSup id μ))} :=
  mean_bound_main hInt (ae_le_essSup hbdd) hlaw hAperm

/-- **Proposition 1 (`prop:mean-bound-main`, real-valued ordered risk)**: for any nonempty
permutation-invariant ambiguity set `A ⊆ simplex (m + 1)`, the finite-sample bound holds in terms
of `orderedRiskReal`. -/
theorem mean_bound_main_real {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax)
    {Z : Fin m → Ω → ℝ} (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hAne : A.Nonempty) (hAsub : A ⊆ simplex (m + 1))
    (hAperm : Convex.IsPermInvariant A) :
    P.real {ω | coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) zMax) ∈
        A + majorizationCone (m + 1)} ≤
      P.real {ω | ∫ x, x ∂μ ≤ orderedRiskReal A (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
  have hmain := mean_bound_main hInt hZmax hlaw hAperm
  have hset : {ω | ((∫ x, x ∂μ : ℝ) : EReal) ≤
        orderedRisk A (Fin.snoc (fun i ↦ Z i ω) zMax)} =
      {ω | ∫ x, x ∂μ ≤ orderedRiskReal A (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
    ext ω
    simp only [Set.mem_ofPred_eq,
      orderedRisk_eq_coe_orderedRiskReal hAne (bddAbove_dotProduct_of_subset_simplex hAsub _),
      EReal.coe_le_coe_iff]
  rwa [hset] at hmain

end MeanBound

/-! ### Stochastic order for coverages and main distribution-free theorem -/

section StochasticOrder

private lemma aemeasurable_snoc_const {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin m → Ω → ℝ} (hZ : ∀ i, AEMeasurable (Z i) P) (zMax : ℝ) :
    AEMeasurable (fun ω ↦ (Fin.snoc (fun i ↦ Z i ω) zMax : Fin (m + 1) → ℝ)) P := by
  refine Measurable.comp_aemeasurable
    (g := fun z : Fin m → ℝ ↦ (Fin.snoc z zMax : Fin (m + 1) → ℝ)) ?_ (AEMeasurable.of_eval hZ)
  refine Measurable.of_eval fun k ↦ ?_
  induction k using Fin.lastCases with
  | last => simp [measurable_const]
  | cast r => simpa [Fin.snoc_castSucc] using measurable_pi_apply r

private lemma uniformMeasure_eq_volume_Ioo :
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num
  exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm

private lemma uniformMeasure_map_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map μ.quantile = μ := by
  rw [uniformMeasure_eq_volume_Ioo]
  exact μ.map_quantile_volume_Ioo

private lemma map_pi_eq_map_quantile {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {Z : Fin m → Ω → ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P) :
    P.map (fun ω i ↦ Z i ω) =
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map
        (fun u i ↦ μ.quantile (u i)) := by
  rw [(hindep.hasLaw_pi hlaw).map_eq,
    Measure.pi_map_pi fun _ ↦ μ.measurable_quantile.aemeasurable]
  simp_rw [uniformMeasure_map_quantile μ]

private lemma measurable_coverages_snoc {m : ℕ} {F : ℝ → ℝ} (hF : Monotone F) (zMax : ℝ) :
    Measurable (fun z : Fin m → ℝ ↦ coverages F (Fin.snoc z zMax)) :=
  (measurable_coverages hF).comp (Measurable.of_eval fun k ↦ by
    induction k using Fin.lastCases with
    | last => simp [measurable_const]
    | cast r => simpa [Fin.snoc_castSucc] using measurable_pi_apply r)

private lemma ae_quantile_Ioo_and_le {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax) :
    (∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1),
      ∀ i : Fin m, u i ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1),
      ∀ i : Fin m, μ.quantile (u i) ≤ zMax) := by
  let U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let P' : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ U
  have hU_prob : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hU_mem : ∀ᵐ u ∂U, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [show U = volume.restrict (Set.Ioo (0 : ℝ) 1) from uniformMeasure_eq_volume_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  refine ⟨ae_all_iff.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually hU_mem, ?_⟩
  rw [ae_all_iff]
  intro i
  have hlaw_i : HasLaw (fun u : Fin m → ℝ ↦ μ.quantile (u i)) μ P' := by
    refine ⟨(μ.measurable_quantile.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have heval : P'.map (fun u : Fin m → ℝ ↦ u i) = U :=
      (measurePreserving_eval (fun _ : Fin m ↦ U) i).map_eq
    rw [show (fun u : Fin m → ℝ ↦ μ.quantile (u i)) = μ.quantile ∘ (fun u ↦ u i) from rfl,
      ← Measure.map_map μ.measurable_quantile (measurable_pi_apply i), heval,
      uniformMeasure_map_quantile μ]
  exact (hlaw_i.ae_iff (measurable_id.le' measurable_const)).mpr hZmax

/-- **Lemma 1 (`cor:coverages-stochastic-order`, general CDF)**: for `m` iid samples with law `μ`
bounded above by `zMax` (`∀ᵐ x ∂μ, x ≤ zMax`), the coverages `W` stochastically dominate
`uniformSimplexMeasure (m + 1)` with respect to the majorization cone: for any measurable set
`E` of the form `A + majorizationCone (m + 1)`,
$\mathbb{P}[\nu \in A + \mathcal{M}^{m+1}] \le \mathbb{P}[W \in A + \mathcal{M}^{m+1}]$. -/
theorem coverages_stochastic_order {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax)
    {Z : Fin m → Ω → ℝ} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hE_meas : MeasurableSet (A + majorizationCone (m + 1))) :
    (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) ≤
      P.real {ω | coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) zMax) ∈
        A + majorizationCone (m + 1)} := by
  let F : ℝ → ℝ := cdf μ
  let P' : Measure (Fin m → ℝ) :=
    Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hU_prob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hP'_prob : IsProbabilityMeasure P' := Measure.pi.instIsProbabilityMeasure _
  have hFmax : F zMax = 1 := Measure.cdf_eq_one_of_ae_le μ hZmax
  have hW_meas := measurable_coverages_snoc (m := m) (monotone_cdf μ) zMax
  have hpi_eq := map_pi_eq_map_quantile hindep hlaw
  let W'_fn : (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
    fun u ↦ coverages F (Fin.snoc (fun i ↦ μ.quantile (u i)) zMax)
  let ν'_fn : (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
    fun u ↦ TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u)
  have hW_law : P.real {ω | coverages F (Fin.snoc (fun i ↦ Z i ω) zMax) ∈
      A + majorizationCone (m + 1)} =
      P'.real {u | W'_fn u ∈ A + majorizationCone (m + 1)} := by
    have hmeas_Z : AEMeasurable (fun ω i ↦ Z i ω) P :=
      AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
    have hmeas_q : Measurable (fun u : Fin m → ℝ ↦ fun i : Fin m ↦ μ.quantile (u i)) :=
      Measurable.of_eval fun i ↦ μ.measurable_quantile.comp (measurable_pi_apply i)
    have hset_meas : MeasurableSet ((fun z : Fin m → ℝ ↦ coverages F (Fin.snoc z zMax)) ⁻¹'
        (A + majorizationCone (m + 1))) := hW_meas hE_meas
    change P.real ((fun ω i ↦ Z i ω) ⁻¹' ((fun z ↦ coverages F (Fin.snoc z zMax)) ⁻¹'
        (A + majorizationCone (m + 1)))) =
      P'.real ((fun u i ↦ μ.quantile (u i)) ⁻¹' ((fun z ↦ coverages F (Fin.snoc z zMax)) ⁻¹'
        (A + majorizationCone (m + 1))))
    rw [← map_measureReal_apply_of_aemeasurable hmeas_Z hset_meas,
      ← map_measureReal_apply hmeas_q hset_meas, hpi_eq]
  have hν_law : (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) =
      P'.real {u | ν'_fn u ∈ A + majorizationCone (m + 1)} := by
    rw [uniformSimplexMeasure_eq_map_tupleSpacings m]
    have hν_meas : Measurable ν'_fn :=
      (TauCeti.measurable_tupleSpacings 0 1).comp (by fun_prop)
    change (P'.map ν'_fn).real (A + majorizationCone (m + 1)) =
      P'.real (ν'_fn ⁻¹' (A + majorizationCone (m + 1)))
    exact map_measureReal_apply hν_meas hE_meas
  rw [hW_law, hν_law]
  obtain ⟨hu_Ioo, hZ'_le⟩ := ae_quantile_Ioo_and_le (m := m) μ hZmax
  have hae_impl : ∀ᵐ u ∂P', ν'_fn u ∈ A + majorizationCone (m + 1) →
      W'_fn u ∈ A + majorizationCone (m + 1) := by
    filter_upwards [hu_Ioo, hZ'_le] with u hu hZ' hν
    rcases hν with ⟨μ₀, hμ₀, s, hs, hν_eq⟩
    have hW'_eq : W'_fn u =
        TauCeti.tupleSpacings 0 1
          (fun i : Fin m ↦ F (TauCeti.orderStatistic i (fun j ↦ μ.quantile (u j)))) :=
      coverages_snoc_eq_tupleSpacings hZ' hFmax
    have hdom : W'_fn u - ν'_fn u ∈ majorizationCone (m + 1) := by
      rw [mem_majorizationCone_succ_iff]
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hsumW : ∑ j ∈ Finset.Iic k.castSucc, W'_fn u j =
            F (TauCeti.orderStatistic k (fun j ↦ μ.quantile (u j))) := by
          rw [hW'_eq, TauCeti.sum_Iic_tupleSpacings]
          simp [Fin.snoc_castSucc]
        have hsumν : ∑ j ∈ Finset.Iic k.castSucc, ν'_fn u j = TauCeti.orderStatistic k u := by
          dsimp only [ν'_fn]
          rw [TauCeti.sum_Iic_tupleSpacings]
          simp [Fin.snoc_castSucc]
        rw [Finset.sum_congr rfl (fun j _ ↦ Pi.sub_apply _ _ j), Finset.sum_sub_distrib,
          hsumW, hsumν, sub_nonneg]
        change TauCeti.orderStatistic k u ≤ F (TauCeti.orderStatistic k (μ.quantile ∘ u))
        rw [TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu k]
        exact μ.le_cdf_quantile (by rw [TauCeti.orderStatistic_def]; exact (hu _).2)
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hW'_eq, ν'_fn,
          TauCeti.sum_tupleSpacings, sub_self]
    have hW'_s : W'_fn u - μ₀ ∈ majorizationCone (m + 1) := by
      have heq : W'_fn u - μ₀ = (W'_fn u - ν'_fn u) + s := by
        ext j
        have hs_j := congrFun hν_eq j
        simp only [Pi.add_apply, Pi.sub_apply] at hs_j ⊢
        linarith
      rw [heq]
      exact add_mem_majorizationCone hdom hs
    exact ⟨μ₀, hμ₀, W'_fn u - μ₀, hW'_s, by ext j; simp⟩
  exact ENNReal.toReal_mono (measure_ne_top P' _) (measure_mono_ae hae_impl)

/-- **Lemma 1 (`cor:coverages-stochastic-order`, essential-supremum specialization)**:
stochastic domination with $z_{\max} = \mathrm{ess\,sup}[\mu]$ whenever `μ` is essentially bounded
above. -/
theorem coverages_stochastic_order_essSup {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) (ae μ) id)
    {Z : Fin m → Ω → ℝ} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hE_meas : MeasurableSet (A + majorizationCone (m + 1))) :
    (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) ≤
      P.real {ω | coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) (essSup id μ)) ∈
        A + majorizationCone (m + 1)} :=
  coverages_stochastic_order (ae_le_essSup hbdd) hindep hlaw hE_meas

/-- **Lemma 1 (`cor:coverages-stochastic-order`, continuous CDF)**: when `cdf μ` is continuous,
the coverages `W` have the exact uniform simplex distribution `uniformSimplexMeasure (m + 1)`, so
$\mathbb{P}[W \in A] = \mathbb{P}[\nu \in A]$ for every Borel set `A`. -/
theorem coverages_eq_uniformSimplex_of_continuous_cdf {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax)
    {Z : Fin m → Ω → ℝ} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hA_meas : MeasurableSet A) :
    P.real {ω | coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) zMax) ∈ A} =
      (uniformSimplexMeasure (m + 1)).real A := by
  let F : ℝ → ℝ := cdf μ
  let P' : Measure (Fin m → ℝ) :=
    Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hFmax : F zMax = 1 := Measure.cdf_eq_one_of_ae_le μ hZmax
  have hW_meas := measurable_coverages_snoc (m := m) (monotone_cdf μ) zMax
  have hW_map : P.map (fun ω ↦ coverages F (Fin.snoc (fun i ↦ Z i ω) zMax)) =
      uniformSimplexMeasure (m + 1) := by
    have hZ_meas : AEMeasurable (fun ω i ↦ Z i ω) P :=
      AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
    have hq_meas : Measurable (fun u : Fin m → ℝ ↦ fun i : Fin m ↦ μ.quantile (u i)) :=
      Measurable.of_eval fun i ↦ μ.measurable_quantile.comp (measurable_pi_apply i)
    have hpi_eq := map_pi_eq_map_quantile hindep hlaw
    obtain ⟨hu_Ioo, hZ'_le⟩ := ae_quantile_Ioo_and_le (m := m) μ hZmax
    calc P.map (fun ω ↦ coverages F (Fin.snoc (fun i ↦ Z i ω) zMax))
        = (P.map (fun ω i ↦ Z i ω)).map (fun z ↦ coverages F (Fin.snoc z zMax)) :=
          (AEMeasurable.map_map_of_aemeasurable hW_meas.aemeasurable hZ_meas).symm
      _ = (P'.map (fun u i ↦ μ.quantile (u i))).map (fun z ↦ coverages F (Fin.snoc z zMax)) := by
          rw [hpi_eq]
      _ = P'.map (fun u ↦ coverages F (Fin.snoc (fun i ↦ μ.quantile (u i)) zMax)) := by
          rw [Measure.map_map hW_meas hq_meas]; rfl
      _ = P'.map (fun u ↦ TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u)) := by
          refine Measure.map_congr ?_
          filter_upwards [hu_Ioo, hZ'_le] with u hu hZ'
          rw [coverages_snoc_eq_tupleSpacings hZ' hFmax]
          congr 1
          ext k
          change F (TauCeti.orderStatistic k (μ.quantile ∘ u)) = TauCeti.orderStatistic k u
          rw [TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu k]
          simp only [TauCeti.orderStatistic_def]
          exact Measure.cdf_quantile μ hcont (hu _).1 (hu _).2
      _ = uniformSimplexMeasure (m + 1) := (uniformSimplexMeasure_eq_map_tupleSpacings m).symm
  have hmeas_W : AEMeasurable (fun ω ↦ coverages F (Fin.snoc (fun i ↦ Z i ω) zMax)) P :=
    (measurable_coverages (monotone_cdf μ)).comp_aemeasurable
      (aemeasurable_snoc_const (fun i ↦ (hlaw i).aemeasurable) zMax)
  change P.real ((fun ω ↦ coverages F (Fin.snoc (fun i ↦ Z i ω) zMax)) ⁻¹' A) =
    (uniformSimplexMeasure (m + 1)).real A
  rw [← map_measureReal_apply_of_aemeasurable hmeas_W hA_meas, hW_map]

/-- **Lemma 1 (`cor:coverages-stochastic-order`, continuous CDF, essential-supremum
specialization)**: exact distributional identity with $z_{\max} = \mathrm{ess\,sup}[\mu]$. -/
theorem coverages_eq_uniformSimplex_of_continuous_cdf_essSup {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hbdd : Filter.IsBoundedUnder (· ≤ ·) (ae μ) id)
    {Z : Fin m → Ω → ℝ} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hA_meas : MeasurableSet A) :
    P.real {ω | coverages (cdf μ) (Fin.snoc (fun i ↦ Z i ω) (essSup id μ)) ∈ A} =
      (uniformSimplexMeasure (m + 1)).real A :=
  coverages_eq_uniformSimplex_of_continuous_cdf hcont (ae_le_essSup hbdd) hindep hlaw hA_meas

/-- **Theorem 1 (`cor:mean-bound-main`)**: main finite-sample mean bound for any
permutation-invariant ambiguity set `A ⊆ simplex (m + 1)` with measurable
`A + majorizationCone (m + 1)`:
$\mathbb{P}[\mathrm{orderedRisk}\, A\, (Z_1, \dots, Z_m, z_{\max}) \ge \mathbb{E}[Z]] \ge
\mathbb{P}_{\nu \sim \mathrm{U}[\Delta^{m+1}]}[\nu \in A + \mathcal{M}^{m+1}]$. -/
theorem mean_bound_uniformSimplex {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax)
    {Z : Fin m → Ω → ℝ} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hAperm : Convex.IsPermInvariant A)
    (hE_meas : MeasurableSet (A + majorizationCone (m + 1))) :
    (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) ≤
      P.real {ω | ((∫ x, x ∂μ : ℝ) : EReal) ≤
        orderedRisk A (Fin.snoc (fun i ↦ Z i ω) zMax)} :=
  (coverages_stochastic_order hZmax hindep hlaw hE_meas).trans
    (mean_bound_main hInt hZmax hlaw hAperm)

/-- **Theorem 1 (`cor:mean-bound-main`, essential-supremum specialization)**: setting
$z_{\max} = \mathrm{ess\,sup}[Z]$ whenever $Z$ is essentially bounded above. -/
theorem mean_bound_uniformSimplex_essSup {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) (hbdd : Filter.IsBoundedUnder (· ≤ ·) (ae μ) id)
    {Z : Fin m → Ω → ℝ} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hAperm : Convex.IsPermInvariant A)
    (hE_meas : MeasurableSet (A + majorizationCone (m + 1))) :
    (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) ≤
      P.real {ω | ((∫ x, x ∂μ : ℝ) : EReal) ≤
        orderedRisk A (Fin.snoc (fun i ↦ Z i ω) (essSup id μ))} :=
  mean_bound_uniformSimplex hInt (ae_le_essSup hbdd) hindep hlaw hAperm hE_meas

/-- **Theorem 1 (`cor:mean-bound-main`, real-valued ordered risk)**: for any nonempty
permutation-invariant ambiguity set `A ⊆ simplex (m + 1)` with measurable
`A + majorizationCone (m + 1)`, the distribution-free calibration bound holds in terms of
`orderedRiskReal`. -/
theorem mean_bound_uniformSimplex_real {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {zMax : ℝ} (hZmax : ∀ᵐ x ∂μ, x ≤ zMax)
    {Z : Fin m → Ω → ℝ} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) μ P)
    {A : Set (Fin (m + 1) → ℝ)} (hAne : A.Nonempty) (hAsub : A ⊆ simplex (m + 1))
    (hAperm : Convex.IsPermInvariant A)
    (hE_meas : MeasurableSet (A + majorizationCone (m + 1))) :
    (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) ≤
      P.real {ω | ∫ x, x ∂μ ≤ orderedRiskReal A (Fin.snoc (fun i ↦ Z i ω) zMax)} :=
  (coverages_stochastic_order hZmax hindep hlaw hE_meas).trans
    (mean_bound_main_real hInt hZmax hlaw hAne hAsub hAperm)

/-- Unconditional non-degenerate joint-hypothesis witness for `mean_bound_uniformSimplex_real`
(`m = 1`, iid `U[0, 1]` samples, `zMax = 1`, and `A = simplex 2`). -/
theorem exists_mean_bound_uniformSimplex_witness :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (μ : Measure ℝ)
      (zMax : ℝ) (Z : Fin m → Ω → ℝ) (A : Set (Fin (m + 1) → ℝ)),
      0 < m ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ Integrable id μ ∧
        (∀ᵐ x ∂μ, x ≤ zMax) ∧ iIndepFun Z P ∧ (∀ i, HasLaw (Z i) μ P) ∧
        A.Nonempty ∧ A ⊆ simplex (m + 1) ∧ Convex.IsPermInvariant A ∧
        MeasurableSet (A + majorizationCone (m + 1)) := by
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hU_prob : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ U
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hU_vol : U = volume.restrict (Set.Ioo (0 : ℝ) 1) := uniformMeasure_eq_volume_Ioo
  have hInt : Integrable id U := by
    rw [hU_vol]
    exact (continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable
  have hZmax : ∀ᵐ x ∂U, x ≤ (1 : ℝ) := by
    rw [hU_vol]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ hx.2.le
  refine ⟨1, Fin 1 → ℝ, inferInstance, P, U, 1, fun i ω ↦ ω i, simplex 2,
    Nat.zero_lt_one, hP_prob, hU_prob, hInt, hZmax,
    ProbabilityTheory.iIndepFun_pi fun _ : Fin 1 ↦ aemeasurable_id,
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 1 ↦ U) i).map_eq⟩,
    ⟨fun _ ↦ (2 : ℝ)⁻¹, barycenter_mem_simplex (by omega : 0 < 2)⟩,
    Subset.rfl, isPermInvariant_simplex 2,
    measurableSet_add_majorizationCone_of_isCompact (isCompact_simplex 2)⟩

end StochasticOrder

end Papers.arxiv_2303_09196
