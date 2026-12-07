module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Quantile

/-!
# Fermat Measure, $q$-Continuous Random Variables, and the $q$-Uniform Distribution

Formalization of the Fermat measure, univariate and multivariate $q$-continuous random variables,
marginal and conditional $q$-densities, the $q$-uniform distribution, its moments and variance,
linear rescaling, and the probability integral transform from Sections 2.1, 2.3, and 2.4 of
Malvina Vamvakari, *On $q$-Order Statistics* (`arXiv:2311.12634`).

## Main declarations

* `Papers.arxiv_2311_12634.fermatMeasure`, `Papers.arxiv_2311_12634.fermatMeasureIoi`: Fermat
  measures on $[0, \beta]$ and $(0, \infty)$, with singleton grid mass, total mass, finiteness,
  Lebesgue integration, and Bochner-to-Jackson bridge `integral_fermatMeasure_eq_jacksonIntegral`.
* `Papers.arxiv_2311_12634.IsQContinuousOn`: univariate $q$-continuous random variable predicate
  with unit total Jackson integral, grid-point singleton and cumulative/interval probabilities,
  Jackson $q$-derivative identity `qDeriv_cdf_grid`, ratio characterization
  `density_eq_prob_Ioc_div`, and expectation formula `integral_eq_jacksonIntegral`.
* `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn`,
  `Papers.arxiv_2311_12634.bivariateMarginalQDensity`,
  `Papers.arxiv_2311_12634.bivariateCondQDensity`: multivariate $q$-continuity, joint $q$-density
  as a probabilistic ratio, bivariate marginal $q$-continuity, and conditional $q$-density
  identities.
* `Papers.arxiv_2311_12634.qUniformDensity`, `Papers.arxiv_2311_12634.qUniformMeasure`:
  $q$-uniform density and law on $[0, \beta]$, equivalence with a pushed-forward
  `ProbabilityTheory.geometricMeasure`, moments (`qUniform_moment`), mean (`qUniform_mean`),
  variance (`qUniform_variance`), and linear rescaling (`hasLaw_div_qUniformMeasure`).
* `Papers.arxiv_2311_12634.jacksonIntegral_qUniformDensity_three_halves`,
  `Papers.arxiv_2311_12634.cdf_comp_uniform_of_noAtoms`,
  `Papers.arxiv_2311_12634.generalcomposition_discrete_counterexample`: off-grid interval
  subtlety, atomless probability integral transform, and discrete Fermat-measure counterexample.

## Source correspondence

* `Vamvakari.tex` (Sections 2.1, 2.3, 2.4, lines 167--396):
  - Eq, Eq: `Papers.arxiv_2311_12634.fermatMeasure`,
    `Papers.arxiv_2311_12634.fermatMeasureIoi`,
    `Papers.arxiv_2311_12634.integral_fermatMeasure_eq_jacksonIntegral`.
  - Definition: `Papers.arxiv_2311_12634.IsQContinuousOn` and its grid CDF,
    $q$-derivative, ratio, and integral formulas.
  - Definition, Eq:
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn`.
  - Eq, Definition:
    `Papers.arxiv_2311_12634.bivariateMarginalQDensity`,
    `Papers.arxiv_2311_12634.bivariateCondQDensity`.
  - Eq: `Papers.arxiv_2311_12634.qUniformDensity`,
    `Papers.arxiv_2311_12634.qUniformMeasure`.
  - Proposition, Eqs:
    `Papers.arxiv_2311_12634.qUniform_moment`, `Papers.arxiv_2311_12634.qUniform_mean`,
    `Papers.arxiv_2311_12634.qUniform_variance`.
  - Remark, Eq:
    `Papers.arxiv_2311_12634.hasLaw_div_qUniformMeasure`.
  - Proposition:
    `Papers.arxiv_2311_12634.cdf_comp_uniform_of_noAtoms`,
    `Papers.arxiv_2311_12634.generalcomposition_discrete_counterexample`.

## Formalization Notes

* Line 292 and line 301: the middle numerator and text write
  $q y < Y < y$ instead of $q y < Y \le y$. Since a $q$-continuous coordinate puts all mass on
  the discrete Fermat grid, $P(q y < Y < y) = 0$ at $y = \beta q^m$; the identity holds with
  $q y < Y \le y$.
* Line 363: the integral lower limit prints $\alpha$ instead of $0$
  and claims $F_Y(y) = y$ for all $y \in [0, 1]$, whereas $F_Y(y) = P(Y \le y)$ equals $y$ on
  grid points $y = q^m$ ($m \in \mathbb{N}$). Off-grid, the Jackson integral $\int_0^x f_q\,d_q t$
  need not match $F_X(x)$ (witnessed by `jacksonIntegral_qUniformDensity_three_halves`).
* Lines 378--396: claims $Y = F_X(X)$ is $q$-uniform on $[0, 1]$
  for every $q$-continuous $X$, using $F_X(F_X^{-1}(y)) = y$. That identity holds for atomless
  laws (`cdf_comp_uniform_of_noAtoms`), whereas purely atomic Fermat-grid laws have step-function
  CDFs (`generalcomposition_discrete_counterexample`).
-/

public section

namespace Papers.arxiv_2311_12634

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Grid helpers and countable-support measurability -/

section Helpers

private lemma grid_strictAnti {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    StrictAnti fun n : ℕ ↦ β * q ^ n :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_left (pow_right_strictAnti₀ hq0 hq1 hmn) hβ

private lemma grid_injective {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    Function.Injective fun n : ℕ ↦ β * q ^ n :=
  (grid_strictAnti hq0 hq1 hβ).injective

private lemma zpow_grid_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAnti fun n : ℤ ↦ q ^ n :=
  zpow_right_strictAnti₀ hq0 hq1

private lemma aestronglyMeasurable_of_ae_mem_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} {S : Set α} (hSc : S.Countable)
    (hS0 : μ Sᶜ = 0) (g : α → ℝ) :
    AEStronglyMeasurable g μ := by
  classical
  let g' : α → ℝ := S.indicator g
  have hg'_meas : Measurable g' := by
    intro U _
    have hpre : g' ⁻¹' U = if (0 : ℝ) ∈ U then Sᶜ ∪ (g' ⁻¹' U ∩ S) else g' ⁻¹' U ∩ S := by
      ext x
      by_cases hx : x ∈ S
      · split_ifs with h0 <;> simp [g', hx]
      · split_ifs with h0 <;> simp [g', hx, h0]
    rw [hpre]
    have hsub : MeasurableSet (g' ⁻¹' U ∩ S) := (hSc.mono inter_subset_right).measurableSet
    split_ifs
    · exact hSc.measurableSet.compl.union hsub
    · exact hsub
  refine ⟨g', hg'_meas.stronglyMeasurable, ?_⟩
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hS0
  intro hxS
  exact hx (Set.indicator_of_mem hxS g).symm

private lemma measure_eq_of_compl_range_eq_zero {ι : Type*} [Countable ι]
    {c : ι → ℝ} (hc : Function.Injective c) {μ₁ μ₂ : Measure ℝ}
    (h₁ : μ₁ (Set.range c)ᶜ = 0) (h₂ : μ₂ (Set.range c)ᶜ = 0)
    (hsing : ∀ i : ι, μ₁ {c i} = μ₂ {c i}) : μ₁ = μ₂ := by
  ext s hs
  have hdisj : Pairwise fun i j : ι ↦ Disjoint ({c i} : Set ℝ) {c j} :=
    fun i j hij ↦ Set.disjoint_singleton.2 fun h ↦ hij (hc h)
  have hcov : s ∩ Set.range c = ⋃ i : {i : ι // c i ∈ s}, {c i.1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨hxs, i, hi⟩ ↦ ⟨i, hi ▸ hxs, hi.symm⟩,
      fun ⟨i, his, hi⟩ ↦ ⟨hi ▸ his, i, hi.symm⟩⟩
  have hmeas_union : ∀ μ : Measure ℝ, μ (Set.range c)ᶜ = 0 →
      μ s = ∑' i : {i : ι // c i ∈ s}, μ {c i.1} := fun μ hμ ↦ by
    have hs_eq : μ s = μ (s ∩ Set.range c) := by
      have hu : s ⊆ (s ∩ Set.range c) ∪ (Set.range c)ᶜ := fun x hx ↦ by
        by_cases hxr : x ∈ Set.range c
        · exact Or.inl ⟨hx, hxr⟩
        · exact Or.inr hxr
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      exact (measure_mono hu).trans ((measure_union_le _ _).trans (by simp [hμ]))
    rw [hs_eq, hcov, measure_iUnion (fun i j hij ↦ hdisj (Subtype.coe_ne_coe.mpr hij))
      fun _ ↦ MeasurableSet.singleton _]
  rw [hmeas_union μ₁ h₁, hmeas_union μ₂ h₂]
  exact tsum_congr fun i ↦ hsing i.1

private lemma tsum_ennreal_shift (f : ℕ → ℝ≥0∞) (m : ℕ) (hf : ∀ n < m, f n = 0) :
    ∑' n : ℕ, f n = ∑' k : ℕ, f (k + m) := by
  let e : ℕ ≃ ↥(Finset.range m : Set ℕ)ᶜ :=
    { toFun := fun k ↦ ⟨k + m, by simp⟩
      invFun := fun i ↦ i.1 - m
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun i ↦ Subtype.ext (by
        have hi : ¬ i.1 < m := by simpa using i.2
        dsimp; omega) }
  have he : ∑' i : ↥(Finset.range m : Set ℕ)ᶜ, f i.1 = ∑' k : ℕ, f (k + m) :=
    (e.tsum_eq fun i : ↥(Finset.range m : Set ℕ)ᶜ ↦ f i.1).symm
  rw [← sum_add_tsum_compl (Finset.range m) f,
    Finset.sum_eq_zero (fun n hn ↦ hf n (Finset.mem_range.mp hn)), zero_add, he]

end Helpers

/-! ### Fermat measure on `[0, β]` and `(0, ∞)` -/

section FermatMeasure

/-- The Fermat measure on `[0, β]` associated to step parameter `q` and upper endpoint `β`:
`∑_{n=0}^\infty ((1 - q) * β * q^n) δ_{β q^n}`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fermatMeasure (q β : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 - q) * β * q ^ n) • Measure.dirac (β * q ^ n)

/-- Definition unfolding for `ProbabilityTheory.fermatMeasure`. -/
theorem fermatMeasure_def (q β : ℝ) :
    fermatMeasure q β =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 - q) * β * q ^ n) • Measure.dirac (β * q ^ n) :=
  rfl

/-- The Fermat measure on `(0, ∞)` associated to parameter `q`:
`∑_{n ∈ ℤ} ((1 - q) * q^n) δ_{q^n}`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fermatMeasureIoi (q : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℤ ↦ ENNReal.ofReal ((1 - q) * q ^ n) • Measure.dirac (q ^ n)

/-- Definition unfolding for `ProbabilityTheory.fermatMeasureIoi`. -/
theorem fermatMeasureIoi_def (q : ℝ) :
    fermatMeasureIoi q =
      Measure.sum fun n : ℤ ↦ ENNReal.ofReal ((1 - q) * q ^ n) • Measure.dirac (q ^ n) :=
  rfl

/-- On `[0, β]` with `0 < q < 1` and `0 < β`, `fermatMeasure q β` assigns mass `(1 - q) * β * q^n`
to the singleton `{β * q^n}`. -/
theorem fermatMeasure_singleton_grid {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (n : ℕ) :
    fermatMeasure q β {β * q ^ n} = ENNReal.ofReal ((1 - q) * β * q ^ n) := by
  rw [fermatMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    have hne : β * q ^ k ≠ β * q ^ n := fun h ↦ hk (grid_injective hq0 hq1 hβ h)
    simp [hne]

/-- On `(0, ∞)` with `0 < q < 1`, `fermatMeasureIoi q` assigns mass `(1 - q) * q^n` to the
singleton `{q^n}` for `n : ℤ`. -/
theorem fermatMeasureIoi_singleton_grid {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ) :
    fermatMeasureIoi q {q ^ n} = ENNReal.ofReal ((1 - q) * q ^ n) := by
  rw [fermatMeasureIoi_def, Measure.sum_apply _ (MeasurableSet.singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    have hne : q ^ k ≠ q ^ n := fun h ↦ hk ((zpow_grid_strictAnti hq0 hq1).injective h)
    simp [hne]

/-- Total mass of `fermatMeasure q β` when `0 ≤ q < 1` and `0 ≤ β`. -/
theorem fermatMeasure_univ {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 ≤ β) :
    fermatMeasure q β Set.univ = ENNReal.ofReal β := by
  rw [fermatMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hsum : HasSum (fun n : ℕ ↦ (1 - q) * β * q ^ n) β := by
    have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((1 - q) * β)
    have heq : (1 - q) * β * (1 - q)⁻¹ = β := by field_simp
    simpa only [mul_assoc, heq] using hg
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ) (pow_nonneg hq0 n))
    hsum.summable, hsum.tsum_eq]

/-- `fermatMeasure q β` is a finite measure for `0 ≤ q < 1` and `0 ≤ β`. -/
theorem isFiniteMeasure_fermatMeasure {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 ≤ β) :
    IsFiniteMeasure (fermatMeasure q β) :=
  ⟨by rw [fermatMeasure_univ hq0 hq1 hβ]; exact ENNReal.ofReal_lt_top⟩

/-- Each half-open grid shell `(q * (β * q^n), β * q^n]` contains only the grid point `β * q^n`,
so its Fermat measure is `(1 - q) * β * q^n`. -/
theorem fermatMeasure_Ioc_grid_singleton {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (n : ℕ) :
    fermatMeasure q β (Set.Ioc (q * (β * q ^ n)) (β * q ^ n)) =
      ENNReal.ofReal ((1 - q) * β * q ^ n) := by
  rw [fermatMeasure_def, Measure.sum_apply _ measurableSet_Ioc]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc]
  rw [tsum_eq_single n]
  · have hlt : q * (β * q ^ n) < β * q ^ n :=
      mul_lt_of_lt_one_left (mul_pos hβ (pow_pos hq0 n)) hq1
    simp [hlt]
  · intro k hk
    have hnot : β * q ^ k ∉ Set.Ioc (q * (β * q ^ n)) (β * q ^ n) := by
      rintro ⟨h1, h2⟩
      rw [show q * (β * q ^ n) = β * q ^ (n + 1) by rw [pow_succ']; ring] at h1
      have hkn1 : k < n + 1 :=
        (pow_right_strictAnti₀ hq0 hq1).lt_iff_gt.mp (lt_of_mul_lt_mul_left h1 hβ.le)
      have hnk : n ≤ k :=
        (pow_right_strictAnti₀ hq0 hq1).le_iff_ge.mp (le_of_mul_le_mul_left h2 hβ)
      exact hk (by omega)
    simp [hnot]

/-- Lebesgue integral against `fermatMeasure q β`. -/
theorem lintegral_fermatMeasure (q β : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(fermatMeasure q β) =
      ∑' n : ℕ, ENNReal.ofReal ((1 - q) * β * q ^ n) * f (β * q ^ n) := by
  rw [fermatMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Lebesgue integral against `fermatMeasureIoi q`. -/
theorem lintegral_fermatMeasureIoi (q : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(fermatMeasureIoi q) =
      ∑' n : ℤ, ENNReal.ofReal ((1 - q) * q ^ n) * f (q ^ n) := by
  rw [fermatMeasureIoi_def, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Integrability with respect to `fermatMeasure q β` is equivalent to summability of the
weighted grid values for `0 ≤ q ≤ 1` and `0 ≤ β`. -/
theorem integrable_fermatMeasure_iff {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hβ : 0 ≤ β)
    {f : ℝ → ℝ} :
    Integrable f (fermatMeasure q β) ↔
      Summable fun n : ℕ ↦ (1 - q) * β * q ^ n * ‖f (β * q ^ n)‖ := by
  rw [fermatMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine iff_of_eq (congrArg Summable (funext fun n ↦ ?_))
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hβ) (pow_nonneg hq0 n))]

/-- For `0 ≤ q ≤ 1`, `0 ≤ β`, and `f` integrable against `fermatMeasure q β`, the Bochner
integral against `fermatMeasure q β` equals Jackson's definite $q$-integral `jacksonIntegral q f β`.
-/
theorem integral_fermatMeasure_eq_jacksonIntegral {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hβ : 0 ≤ β) {f : ℝ → ℝ} (hf : Integrable f (fermatMeasure q β)) :
    ∫ x, f x ∂(fermatMeasure q β) = QCalculus.jacksonIntegral q f β := by
  have hs : Summable fun n : ℕ ↦
      (ENNReal.ofReal ((1 - q) * β * q ^ n)).toReal * ‖f (β * q ^ n)‖ := by
    rw [fermatMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)] at hf
    exact hf
  rw [fermatMeasure_def, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) hs,
    QCalculus.jacksonIntegral_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hβ) (pow_nonneg hq0 n))]
  ring

private lemma fermatMeasure_withDensity_ofReal {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hβ : 0 ≤ β) (f : ℝ → ℝ) :
    (fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal ((1 - q) * β * q ^ n * f (β * q ^ n)) • Measure.dirac (β * q ^ n) := by
  rw [fermatMeasure_def, withDensity_sum]
  congr 1
  ext1 n
  rw [withDensity_smul_measure, dirac_withDensity, smul_smul,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hβ) (pow_nonneg hq0 n))]

private lemma fermatMeasure_compl_range_eq_zero (q β : ℝ) :
    fermatMeasure q β (Set.range fun n : ℕ ↦ β * q ^ n)ᶜ = 0 := by
  have hS : MeasurableSet (Set.range fun n : ℕ ↦ β * q ^ n) :=
    (Set.countable_range _).measurableSet
  rw [fermatMeasure_def, Measure.sum_apply _ hS.compl]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS.compl]
  rw [tsum_eq_zero_iff]
  intro n
  have hmem : β * q ^ n ∈ Set.range fun k : ℕ ↦ β * q ^ k := ⟨n, rfl⟩
  simp [hmem]

private lemma aestronglyMeasurable_fermatMeasure_withDensity (q β : ℝ) (h : ℝ → ℝ≥0∞)
    (g : ℝ → ℝ) :
    AEStronglyMeasurable g ((fermatMeasure q β).withDensity h) :=
  aestronglyMeasurable_of_ae_mem_countable (Set.countable_range fun n : ℕ ↦ β * q ^ n)
    (withDensity_absolutelyContinuous _ _ (fermatMeasure_compl_range_eq_zero q β)) g

private lemma fermatMeasure_restrict_Ioc_grid {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (n : ℕ) :
    (fermatMeasure q β).restrict (Set.Ioc (q * (β * q ^ n)) (β * q ^ n)) =
      (fermatMeasure q β).restrict {β * q ^ n} := by
  have hlt : q * (β * q ^ n) < β * q ^ n :=
    mul_lt_of_lt_one_left (mul_pos hβ (pow_pos hq0 n)) hq1
  have hsub : {β * q ^ n} ⊆ Set.Ioc (q * (β * q ^ n)) (β * q ^ n) :=
    Set.singleton_subset_iff.2 ⟨hlt, le_rfl⟩
  have hnull : fermatMeasure q β (Set.Ioc (q * (β * q ^ n)) (β * q ^ n) \ {β * q ^ n}) = 0 := by
    have hm_eq := fermatMeasure_Ioc_grid_singleton hq0 hq1 hβ n
    rw [← Set.union_sdiff_cancel hsub,
      measure_union disjoint_sdiff_self_right
        (measurableSet_Ioc.diff (MeasurableSet.singleton _)),
      fermatMeasure_singleton_grid hq0 hq1 hβ n] at hm_eq
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hm_eq.trans (add_zero _).symm)
  rw [← Set.union_sdiff_cancel hsub,
    Measure.restrict_union disjoint_sdiff_self_right
      (measurableSet_Ioc.diff (MeasurableSet.singleton _)),
    Measure.restrict_eq_zero.mpr hnull, add_zero]

end FermatMeasure

/-! ### Univariate and multivariate $q$-continuous random variables -/

section QContinuous

/-- A random variable `X : Ω → ℝ` is $q$-continuous on `[0, β]` with $q$-density `f` under `P`
when `X` is `P`-a.e. measurable, its law is `(fermatMeasure q β).withDensity (ENNReal.ofReal ∘ f)`,
and `f` is nonnegative on every grid point `β * q ^ n`. -/
@[expose, nolint defsWithUnderscore]
def IsQContinuousOn (q β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  AEMeasurable X P ∧
    P.map X = (fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    ∀ n : ℕ, 0 ≤ f (β * q ^ n)

/-- Definition unfolding for `ProbabilityTheory.IsQContinuousOn`. -/
theorem isQContinuousOn_def (q β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (f : ℝ → ℝ) :
    IsQContinuousOn q β P X f ↔
      AEMeasurable X P ∧
        P.map X = (fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        ∀ n : ℕ, 0 ≤ f (β * q ^ n) :=
  Iff.rfl

@[simp, grind =]
theorem isQContinuousOn_iff (q β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (f : ℝ → ℝ) :
    IsQContinuousOn q β P X f ↔
      AEMeasurable X P ∧
        P.map X = (fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        ∀ n : ℕ, 0 ≤ f (β * q ^ n) :=
  Iff.rfl

namespace IsQContinuousOn

/-- The Jackson integral of the $q$-density of a $q$-continuous random variable over `[0, β]`
equals `1` under a probability measure `P` with `0 < q < 1` and `0 < β`. -/
theorem jacksonIntegral_eq_one {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    QCalculus.jacksonIntegral q f β = 1 := by
  have huniv :
      ((fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ = 1 := by
    rw [← h.2.1, Measure.map_apply_of_aemeasurable h.1 MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [fermatMeasure_withDensity_ofReal hq0.le hq1.le hβ.le f,
    Measure.sum_apply _ MeasurableSet.univ] at huniv
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at huniv
  have hsum_ne :
      (∑' n : ℕ, ENNReal.ofReal ((1 - q) * β * q ^ n * f (β * q ^ n))) ≠ ∞ := by
    rw [huniv]
    exact ENNReal.one_ne_top
  have hnn : ∀ n : ℕ, 0 ≤ (1 - q) * β * q ^ n * f (β * q ^ n) := fun n ↦
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le n))
      (h.2.2 n)
  have hsumm : Summable fun n : ℕ ↦ (1 - q) * β * q ^ n * f (β * q ^ n) := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hsum_ne
  have hreal := congrArg ENNReal.toReal huniv
  rw [ENNReal.toReal_one, ← ENNReal.ofReal_tsum_of_nonneg hnn hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)] at hreal
  rw [QCalculus.jacksonIntegral_def, ← tsum_mul_left]
  simpa only [mul_assoc] using hreal

/-- At grid point `β * q ^ n`, the probability `P {ω | X ω = β * q ^ n}` equals
`(1 - q) * β * q ^ n * f (β * q ^ n)`. -/
theorem measureReal_singleton_grid {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (n : ℕ) :
    P.real {ω | X ω = β * q ^ n} = (1 - q) * β * q ^ n * f (β * q ^ n) := by
  have hpre : {ω | X ω = β * q ^ n} = X ⁻¹' {β * q ^ n} := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 (MeasurableSet.singleton _), h.2.1,
    measureReal_def, fermatMeasure_withDensity_ofReal hq0.le hq1.le hβ.le f,
    Measure.sum_apply _ (MeasurableSet.singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single n]
  · simp [ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le n))
        (h.2.2 n))]
  · intro k hk
    have hne : β * q ^ k ≠ β * q ^ n := fun h' ↦ hk (grid_injective hq0 hq1 hβ h')
    simp [hne]

/-- At grid point `β * q ^ m`, the cumulative probability `P.real {ω | X ω ≤ β * q ^ m}` equals
the Jackson integral `QCalculus.jacksonIntegral q f (β * q ^ m)`. -/
theorem measureReal_Iic_grid {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (m : ℕ) :
    P.real {ω | X ω ≤ β * q ^ m} = QCalculus.jacksonIntegral q f (β * q ^ m) := by
  have hpre : {ω | X ω ≤ β * q ^ m} = X ⁻¹' Set.Iic (β * q ^ m) := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 measurableSet_Iic, h.2.1, measureReal_def,
    fermatMeasure_withDensity_ofReal hq0.le hq1.le hβ.le f, Measure.sum_apply _ measurableSet_Iic]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic]
  let term : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((1 - q) * β * q ^ n * f (β * q ^ n)) *
      (Set.Iic (β * q ^ m)).indicator 1 (β * q ^ n)
  have hhead : ∀ n < m, term n = 0 := fun n hn ↦ by
    have hgt : β * q ^ m < β * q ^ n := grid_strictAnti hq0 hq1 hβ hn
    simp [term, hgt.not_ge]
  have htail : ∀ k : ℕ, term (k + m) =
      ENNReal.ofReal ((1 - q) * (β * q ^ m) * (q ^ k * f ((β * q ^ m) * q ^ k))) := fun k ↦ by
    have hle : β * q ^ (k + m) ≤ β * q ^ m :=
      (grid_strictAnti hq0 hq1 hβ).antitone (Nat.le_add_left m k)
    have hid : (Set.Iic (β * q ^ m)).indicator (1 : ℝ → ℝ≥0∞) (β * q ^ (k + m)) = 1 :=
      Set.indicator_of_mem hle 1
    simp only [term, hid, mul_one]
    have harg : β * q ^ (k + m) = (β * q ^ m) * q ^ k := by rw [pow_add]; ring
    rw [harg]
    congr 1
    rw [← harg, pow_add]
    ring
  have hsum_eq : ∑' n : ℕ, term n =
      ∑' k : ℕ, ENNReal.ofReal ((1 - q) * (β * q ^ m) * (q ^ k * f ((β * q ^ m) * q ^ k))) := by
    rw [tsum_ennreal_shift term m hhead]
    exact tsum_congr htail
  have hne_top : ∑' n : ℕ, term n ≠ ∞ := by
    have hm_eq : (P.map X) (Set.Iic (β * q ^ m)) = ∑' n : ℕ, term n := by
      rw [h.2.1, fermatMeasure_withDensity_ofReal hq0.le hq1.le hβ.le f,
        Measure.sum_apply _ measurableSet_Iic]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic, term]
    rw [← hm_eq]
    have _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
    exact measure_ne_top _ _
  change (∑' n : ℕ, term n).toReal = _
  rw [hsum_eq] at hne_top ⊢
  have hnn : ∀ k : ℕ, 0 ≤ (1 - q) * (β * q ^ m) * (q ^ k * f ((β * q ^ m) * q ^ k)) := fun k ↦ by
    have hfnn : 0 ≤ f ((β * q ^ m) * q ^ k) := by
      rw [show (β * q ^ m) * q ^ k = β * q ^ (m + k) by rw [pow_add]; ring]
      exact h.2.2 (m + k)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (mul_nonneg hβ.le (pow_nonneg hq0.le m)))
      (mul_nonneg (pow_nonneg hq0.le k) hfnn)
  have hsumm : Summable fun k : ℕ ↦
      (1 - q) * (β * q ^ m) * (q ^ k * f ((β * q ^ m) * q ^ k)) := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hne_top
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, ENNReal.toReal_ofReal (tsum_nonneg hnn),
    QCalculus.jacksonIntegral_def, ← tsum_mul_left]

/-- For grid indices `m₂ ≤ m₁`, the half-open interval probability equals the difference of
Jackson integrals at `β * q ^ m₂` and `β * q ^ m₁`. -/
theorem measureReal_Ioc_grid {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) :
    P.real {ω | β * q ^ m₁ < X ω ∧ X ω ≤ β * q ^ m₂} =
      QCalculus.jacksonIntegral q f (β * q ^ m₂) - QCalculus.jacksonIntegral q f (β * q ^ m₁) := by
  have hsub : Set.Iic (β * q ^ m₁) ⊆ Set.Iic (β * q ^ m₂) :=
    Set.Iic_subset_Iic.2 ((grid_strictAnti hq0 hq1 hβ).antitone hm)
  have hpre : {ω | β * q ^ m₁ < X ω ∧ X ω ≤ β * q ^ m₂} =
      X ⁻¹' (Set.Iic (β * q ^ m₂) \ Set.Iic (β * q ^ m₁)) := by
    ext ω
    simp [and_comm]
  have _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 (measurableSet_Iic.diff measurableSet_Iic),
    measureReal_sdiff hsub measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable h.1 measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable h.1 measurableSet_Iic]
  exact congrArg₂ (· - ·) (h.measureReal_Iic_grid hq0 hq1 hβ m₂)
    (h.measureReal_Iic_grid hq0 hq1 hβ m₁)

/-- Probability of a single grid shell `(q * (β * q ^ m), β * q ^ m]`. -/
theorem measureReal_Ioc_q_mul_grid {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (m : ℕ) :
    P.real {ω | q * (β * q ^ m) < X ω ∧ X ω ≤ β * q ^ m} =
      (1 - q) * (β * q ^ m) * f (β * q ^ m) := by
  have hpre : {ω | q * (β * q ^ m) < X ω ∧ X ω ≤ β * q ^ m} =
      X ⁻¹' Set.Ioc (q * (β * q ^ m)) (β * q ^ m) := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 measurableSet_Ioc, h.2.1, measureReal_def,
    withDensity_apply _ measurableSet_Ioc, fermatMeasure_restrict_Ioc_grid hq0 hq1 hβ m,
    ← withDensity_apply _ (MeasurableSet.singleton _), ← h.2.1, ← measureReal_def,
    map_measureReal_apply_of_aemeasurable h.1 (MeasurableSet.singleton _)]
  have hpre0 : X ⁻¹' {β * q ^ m} = {ω | X ω = β * q ^ m} := rfl
  rw [hpre0, h.measureReal_singleton_grid hq0 hq1 hβ m]
  ring

/-- The Jackson $q$-derivative of the distribution function `x ↦ P.real {ω | X ω ≤ x}` at grid
point `β * q ^ m` recovers `f (β * q ^ m)`. -/
theorem qDeriv_cdf_grid {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (m : ℕ) :
    QCalculus.qDeriv q (fun x ↦ P.real {ω | X ω ≤ x}) (β * q ^ m) = f (β * q ^ m) := by
  have hx0 : β * q ^ m ≠ 0 := (mul_pos hβ (pow_pos hq0 m)).ne'
  have h1q : (1 - q) * (β * q ^ m) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq1.ne') hx0
  rw [QCalculus.qDeriv_of_ne_zero hx0]
  have hdiff : P.real {ω | X ω ≤ β * q ^ m} - P.real {ω | X ω ≤ q * (β * q ^ m)} =
      P.real {ω | q * (β * q ^ m) < X ω ∧ X ω ≤ β * q ^ m} := by
    have hq_eq : q * (β * q ^ m) = β * q ^ (m + 1) := by rw [pow_succ']; ring
    have hsub : Set.Iic (q * (β * q ^ m)) ⊆ Set.Iic (β * q ^ m) := by
      rw [hq_eq]
      exact Set.Iic_subset_Iic.2 ((grid_strictAnti hq0 hq1 hβ).antitone (Nat.le_succ m))
    have hpre1 : {ω | X ω ≤ β * q ^ m} = X ⁻¹' Set.Iic (β * q ^ m) := rfl
    have hpre2 : {ω | X ω ≤ q * (β * q ^ m)} = X ⁻¹' Set.Iic (q * (β * q ^ m)) := rfl
    have hpre3 : {ω | q * (β * q ^ m) < X ω ∧ X ω ≤ β * q ^ m} =
        X ⁻¹' (Set.Iic (β * q ^ m) \ Set.Iic (q * (β * q ^ m))) := by
      ext ω
      simp [and_comm]
    have _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
    rw [hpre1, hpre2, hpre3, ← map_measureReal_apply_of_aemeasurable h.1 measurableSet_Iic,
      ← map_measureReal_apply_of_aemeasurable h.1 measurableSet_Iic,
      ← map_measureReal_apply_of_aemeasurable h.1 (measurableSet_Iic.diff measurableSet_Iic),
      measureReal_sdiff hsub measurableSet_Iic]
  rw [hdiff, h.measureReal_Ioc_q_mul_grid hq0 hq1 hβ m]
  exact mul_div_cancel_left₀ _ h1q

/-- Probabilistic ratio characterization of a $q$-density at grid point `β * q ^ m`:
`f (β * q ^ m) = P.real {ω | q * (β * q ^ m) < X ω ∧ X ω ≤ β * q ^ m} / ((1 - q) * (β * q ^ m))`.
-/
theorem density_eq_prob_Ioc_div {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (m : ℕ) :
    f (β * q ^ m) =
      P.real {ω | q * (β * q ^ m) < X ω ∧ X ω ≤ β * q ^ m} / ((1 - q) * (β * q ^ m)) := by
  have h1q : (1 - q) * (β * q ^ m) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hq1.ne') (mul_pos hβ (pow_pos hq0 m)).ne'
  rw [h.measureReal_Ioc_q_mul_grid hq0 hq1 hβ m, mul_div_cancel_left₀ _ h1q]

/-- Expectation of a composition `g ∘ X` for a $q$-continuous random variable `X` expressed as a
Jackson $q$-integral. -/
theorem integral_eq_jacksonIntegral {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (h : IsQContinuousOn q β P X f)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : Integrable (fun ω ↦ g (X ω)) P) :
    ∫ ω, g (X ω) ∂P = QCalculus.jacksonIntegral q (fun x ↦ g x * f x) β := by
  have hmeas_g : AEStronglyMeasurable g (P.map X) := by
    rw [h.2.1]
    exact aestronglyMeasurable_fermatMeasure_withDensity q β _ g
  have hg_map : Integrable g ((fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
    rw [← h.2.1]
    exact (integrable_map_measure hmeas_g h.1).mpr hg
  rw [fermatMeasure_withDensity_ofReal hq0.le hq1.le hβ.le f] at hg_map
  have hs : Summable fun n : ℕ ↦
      (ENNReal.ofReal ((1 - q) * β * q ^ n * f (β * q ^ n))).toReal * ‖g (β * q ^ n)‖ := by
    rwa [integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)] at hg_map
  rw [← integral_map h.1 hmeas_g, h.2.1, fermatMeasure_withDensity_ofReal hq0.le hq1.le hβ.le f,
    integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) hs,
    QCalculus.jacksonIntegral_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le n))
      (h.2.2 n))]
  ring

end IsQContinuousOn

/-- Characterization of `IsQContinuousOn` from grid-point CDF evaluations and $q$-derivative
matching: if `X` is a.e. supported on `{β * q ^ m | m : ℕ}`, has nonnegative grid values
`0 ≤ f (β * q ^ m)`, matches `F` on grid CDFs `P {ω | X ω ≤ β * q ^ m} = F (β * q ^ m)`, and
satisfies `qDeriv q F (β * q ^ m) = f (β * q ^ m)`, then `IsQContinuousOn q β P X f`. -/
theorem isQContinuousOn_of_cdf_grid {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {f F : ℝ → ℝ} (hXm : AEMeasurable X P)
    (hsupp : (P.map X) (Set.range fun m : ℕ ↦ β * q ^ m)ᶜ = 0)
    (hf_nn : ∀ m : ℕ, 0 ≤ f (β * q ^ m))
    (hF : ∀ m : ℕ, P.real {ω | X ω ≤ β * q ^ m} = F (β * q ^ m))
    (hd : ∀ m : ℕ, QCalculus.qDeriv q F (β * q ^ m) = f (β * q ^ m)) :
    IsQContinuousOn q β P X f := by
  refine ⟨hXm, ?_, hf_nn⟩
  refine measure_eq_of_compl_range_eq_zero (grid_injective hq0 hq1 hβ) hsupp
    (withDensity_absolutelyContinuous _ _ (fermatMeasure_compl_range_eq_zero q β)) fun m ↦ ?_
  have _ : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hlt : β * q ^ (m + 1) < β * q ^ m := (grid_strictAnti hq0 hq1 hβ) (Nat.lt_succ_self m)
  have hsub_set : Set.Iic (β * q ^ (m + 1)) ⊆ Set.Iic (β * q ^ m) := Set.Iic_subset_Iic.2 hlt.le
  have hsing_sub : {β * q ^ m} ⊆ Set.Iic (β * q ^ m) \ Set.Iic (β * q ^ (m + 1)) :=
    Set.singleton_subset_iff.2 ⟨le_rfl, not_le.mpr hlt⟩
  have hdiff_null :
      (P.map X) ((Set.Iic (β * q ^ m) \ Set.Iic (β * q ^ (m + 1))) \ {β * q ^ m}) = 0 := by
    refine measure_mono_null ?_ hsupp
    rintro x ⟨⟨hx1, hx2⟩, hxne⟩
    rintro ⟨n, rfl⟩
    have hmn : m ≤ n := (grid_strictAnti hq0 hq1 hβ).le_iff_ge.mp hx1
    have hnm1 : ¬ (m + 1 ≤ n) := fun h ↦ hx2 ((grid_strictAnti hq0 hq1 hβ).antitone h)
    have hmeq : n = m := by omega
    exact hxne (by simp [hmeq])
  have hmeas_eq : (P.map X) {β * q ^ m} =
      (P.map X) (Set.Iic (β * q ^ m) \ Set.Iic (β * q ^ (m + 1))) := by
    have hdiff_meas : MeasurableSet
        ((Set.Iic (β * q ^ m) \ Set.Iic (β * q ^ (m + 1))) \ {β * q ^ m}) :=
      ((measurableSet_Iic (a := β * q ^ m)).diff
        (measurableSet_Iic (a := β * q ^ (m + 1)))).diff (MeasurableSet.singleton _)
    have hu := measure_union (μ := P.map X) disjoint_sdiff_self_right hdiff_meas
    rw [Set.union_sdiff_cancel hsing_sub] at hu
    rw [hu, hdiff_null, add_zero]
  have hreal_sing : (P.map X).real {β * q ^ m} = (1 - q) * β * q ^ m * f (β * q ^ m) := by
    rw [measureReal_def, hmeas_eq, ← measureReal_def, measureReal_sdiff hsub_set measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hXm measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hXm measurableSet_Iic]
    change P.real {ω | X ω ≤ β * q ^ m} - P.real {ω | X ω ≤ β * q ^ (m + 1)} = _
    have hq_eq : β * q ^ (m + 1) = q * (β * q ^ m) := by rw [pow_succ']; ring
    rw [hF m, hF (m + 1), hq_eq, QCalculus.apply_mul_eq_sub_qDeriv q F (β * q ^ m), hd m]
    ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map X) _), ← measureReal_def, hreal_sing,
    withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton,
    fermatMeasure_singleton_grid hq0 hq1 hβ m,
    mul_comm ((1 - q) * β * q ^ m) (f (β * q ^ m)), ENNReal.ofReal_mul (hf_nn m)]

/-- A $k$-variate random vector `X : Fin k → Ω → ℝ` is $q$-continuous on `[0, β]^k` with joint
$q$-density `f` under `P`. -/
@[expose, nolint defsWithUnderscore]
def IsMultivariateQContinuousOn (q β : ℝ) {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin k → Ω → ℝ) (f : (Fin k → ℝ) → ℝ) : Prop :=
  AEMeasurable (fun ω i ↦ X i ω) P ∧
    P.map (fun ω i ↦ X i ω) =
      (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    ∀ n : Fin k → ℕ, 0 ≤ f (fun i ↦ β * q ^ (n i))

/-- Definition unfolding for `ProbabilityTheory.IsMultivariateQContinuousOn`. -/
theorem isMultivariateQContinuousOn_def (q β : ℝ) {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin k → Ω → ℝ) (f : (Fin k → ℝ) → ℝ) :
    IsMultivariateQContinuousOn q β P X f ↔
      AEMeasurable (fun ω i ↦ X i ω) P ∧
        P.map (fun ω i ↦ X i ω) =
          (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).withDensity
            (fun x ↦ ENNReal.ofReal (f x)) ∧
        ∀ n : Fin k → ℕ, 0 ≤ f (fun i ↦ β * q ^ (n i)) :=
  Iff.rfl

@[simp, grind =]
theorem isMultivariateQContinuousOn_iff (q β : ℝ) {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin k → Ω → ℝ) (f : (Fin k → ℝ) → ℝ) :
    IsMultivariateQContinuousOn q β P X f ↔
      AEMeasurable (fun ω i ↦ X i ω) P ∧
        P.map (fun ω i ↦ X i ω) =
          (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).withDensity
            (fun x ↦ ENNReal.ofReal (f x)) ∧
        ∀ n : Fin k → ℕ, 0 ≤ f (fun i ↦ β * q ^ (n i)) :=
  Iff.rfl

namespace IsMultivariateQContinuousOn

/-- Probability of a single grid point `fun i ↦ β * q ^ (n i)` under a multivariate
$q$-continuous distribution. -/
theorem measureReal_singleton_grid {q β : ℝ} {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin k → Ω → ℝ} {f : (Fin k → ℝ) → ℝ}
    (h : IsMultivariateQContinuousOn q β P X f) (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (n : Fin k → ℕ) :
    P.real {ω | ∀ i, X i ω = β * q ^ (n i)} =
      (∏ i : Fin k, (1 - q) * β * q ^ (n i)) * f (fun i ↦ β * q ^ (n i)) := by
  let x₀ : Fin k → ℝ := fun i ↦ β * q ^ (n i)
  have hpre : {ω | ∀ i, X i ω = x₀ i} = (fun ω i ↦ X i ω) ⁻¹' {x₀} := by
    ext ω
    simp [funext_iff]
  have _ : IsFiniteMeasure (fermatMeasure q β) :=
    isFiniteMeasure_fermatMeasure hq0.le hq1 hβ.le
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 (MeasurableSet.singleton _), h.2.1,
    measureReal_def, withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton,
    Measure.pi_singleton]
  have hprod : (∏ i : Fin k, fermatMeasure q β {x₀ i}) =
      ENNReal.ofReal (∏ i : Fin k, (1 - q) * β * q ^ (n i)) := by
    have hnn : ∀ i : Fin k, 0 ≤ (1 - q) * β * q ^ (n i) := fun i ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le (n i))
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hnn i)]
    exact Finset.prod_congr rfl fun i _ ↦ fermatMeasure_singleton_grid hq0 hq1 hβ (n i)
  rw [hprod, ← ENNReal.ofReal_mul (h.2.2 n), ENNReal.toReal_ofReal
    (mul_nonneg (h.2.2 n) (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le (n i)))),
    mul_comm]

/-- Probability of a multivariate grid box `∏ i, (q * (β * q ^ (n i)), β * q ^ (n i)]`. -/
theorem measureReal_Ioc_q_mul_grid {q β : ℝ} {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin k → Ω → ℝ} {f : (Fin k → ℝ) → ℝ}
    (h : IsMultivariateQContinuousOn q β P X f) (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (n : Fin k → ℕ) :
    P.real {ω | ∀ i, q * (β * q ^ (n i)) < X i ω ∧ X i ω ≤ β * q ^ (n i)} =
      (∏ i : Fin k, (1 - q) * (β * q ^ (n i))) * f (fun i ↦ β * q ^ (n i)) := by
  let S : Fin k → Set ℝ := fun i ↦ Set.Ioc (q * (β * q ^ (n i))) (β * q ^ (n i))
  let x₀ : Fin k → ℝ := fun i ↦ β * q ^ (n i)
  have hS_meas : MeasurableSet (Set.univ.pi S) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hpre : {ω | ∀ i, q * (β * q ^ (n i)) < X i ω ∧ X i ω ≤ β * q ^ (n i)} =
      (fun ω i ↦ X i ω) ⁻¹' (Set.univ.pi S) := by
    ext ω
    simp [S]
  have _ : IsFiniteMeasure (fermatMeasure q β) :=
    isFiniteMeasure_fermatMeasure hq0.le hq1 hβ.le
  have hrestrict : (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).restrict (Set.univ.pi S) =
      (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).restrict {x₀} := by
    have hres_i : ∀ i : Fin k,
        (fermatMeasure q β).restrict (S i) = (fermatMeasure q β).restrict {x₀ i} := fun i ↦
      fermatMeasure_restrict_Ioc_grid hq0 hq1 hβ (n i)
    rw [Measure.restrict_pi_pi]
    have hpi : (Measure.pi fun i : Fin k ↦ (fermatMeasure q β).restrict (S i)) =
        Measure.pi fun i : Fin k ↦ (fermatMeasure q β).restrict {x₀ i} := by
      congr 1; funext i; exact hres_i i
    rw [hpi, ← Measure.restrict_pi_pi, Set.univ_pi_singleton]
  rw [hpre, ← map_measureReal_apply_of_aemeasurable h.1 hS_meas, h.2.1, measureReal_def,
    withDensity_apply _ hS_meas, hrestrict, ← withDensity_apply _ (MeasurableSet.singleton _),
    ← h.2.1, ← measureReal_def,
    map_measureReal_apply_of_aemeasurable h.1 (MeasurableSet.singleton _)]
  have hpre0 : (fun ω i ↦ X i ω) ⁻¹' {x₀} = {ω | ∀ i, X i ω = x₀ i} := by
    ext ω
    simp [funext_iff]
  rw [hpre0, h.measureReal_singleton_grid hq0 hq1 hβ n]
  simp_rw [mul_assoc]

/-- Joint $q$-density ratio formula at grid point `fun i ↦ β * q ^ (n i)`:
`f (fun i ↦ β * q ^ (n i)) = P(∀ i, q x_i < X_i ≤ x_i) / ∏ i, ((1 - q) * x_i)`. -/
theorem density_eq_prob_Ioc_div {q β : ℝ} {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin k → Ω → ℝ} {f : (Fin k → ℝ) → ℝ}
    (h : IsMultivariateQContinuousOn q β P X f) (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (n : Fin k → ℕ) :
    f (fun i ↦ β * q ^ (n i)) =
      P.real {ω | ∀ i, q * (β * q ^ (n i)) < X i ω ∧ X i ω ≤ β * q ^ (n i)} /
        ∏ i : Fin k, ((1 - q) * (β * q ^ (n i))) := by
  have hprod_ne : ∏ i : Fin k, ((1 - q) * (β * q ^ (n i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦
      mul_ne_zero (sub_ne_zero.mpr hq1.ne') (mul_pos hβ (pow_pos hq0 (n i))).ne'
  rw [h.measureReal_Ioc_q_mul_grid hq0 hq1 hβ n, mul_div_cancel_left₀ _ hprod_ne]

end IsMultivariateQContinuousOn

/-- Marginal $q$-density of the second coordinate `Y` for a bivariate $q$-density `fXY` on
`[0, β]^2`: `f_Y(y) = ∫_0^β f_{X,Y}(x, y) d_q x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bivariateMarginalQDensity (q β : ℝ) (fXY : (Fin 2 → ℝ) → ℝ) (y : ℝ) : ℝ :=
  QCalculus.jacksonIntegral q (fun x ↦ fXY ![x, y]) β

/-- Definition unfolding for `ProbabilityTheory.bivariateMarginalQDensity`. -/
theorem bivariateMarginalQDensity_def (q β : ℝ) (fXY : (Fin 2 → ℝ) → ℝ) :
    bivariateMarginalQDensity q β fXY =
      fun y ↦ QCalculus.jacksonIntegral q (fun x ↦ fXY ![x, y]) β :=
  rfl

@[simp, grind =]
theorem bivariateMarginalQDensity_apply (q β : ℝ) (fXY : (Fin 2 → ℝ) → ℝ) (y : ℝ) :
    bivariateMarginalQDensity q β fXY y = QCalculus.jacksonIntegral q (fun x ↦ fXY ![x, y]) β :=
  rfl

/-- Conditional $q$-density of `X` given `Y = y`: `f_{X|Y}(x|y) = f_{X,Y}(x, y) / f_Y(y)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bivariateCondQDensity (fXY : (Fin 2 → ℝ) → ℝ) (fY : ℝ → ℝ) (x y : ℝ) : ℝ :=
  fXY ![x, y] / fY y

/-- Definition unfolding for `ProbabilityTheory.bivariateCondQDensity`. -/
theorem bivariateCondQDensity_def (fXY : (Fin 2 → ℝ) → ℝ) (fY : ℝ → ℝ) :
    bivariateCondQDensity fXY fY = fun x y ↦ fXY ![x, y] / fY y :=
  rfl

@[simp, grind =]
theorem bivariateCondQDensity_apply (fXY : (Fin 2 → ℝ) → ℝ) (fY : ℝ → ℝ) (x y : ℝ) :
    bivariateCondQDensity fXY fY x y = fXY ![x, y] / fY y :=
  rfl

private lemma lintegral_pi_two_eval_one {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (fXY : (Fin 2 → ℝ) → ℝ) (y₀ : ℝ) :
    ∫⁻ z in (fun z : Fin 2 → ℝ ↦ z 1) ⁻¹' {y₀},
        ENNReal.ofReal (fXY z) ∂(Measure.pi fun _ : Fin 2 ↦ fermatMeasure q β) =
      fermatMeasure q β {y₀} *
        ∫⁻ x, ENNReal.ofReal (fXY ![x, y₀]) ∂(fermatMeasure q β) := by
  have _ : IsFiniteMeasure (fermatMeasure q β) :=
    isFiniteMeasure_fermatMeasure hq0.le hq1 hβ.le
  let S : Set (Fin 2 → ℝ) := (fun z : Fin 2 → ℝ ↦ z 1) ⁻¹' {y₀}
  let T : Set (ℝ × ℝ) := Set.univ ×ˢ {y₀}
  have hS : MeasurableSet S := (measurable_pi_apply 1) (MeasurableSet.singleton _)
  have hT : MeasurableSet T := MeasurableSet.univ.prod (MeasurableSet.singleton _)
  have hind : S.indicator (fun z ↦ ENNReal.ofReal (fXY z)) =
      fun z ↦ T.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY ![p.1, p.2]))
        (MeasurableEquiv.finTwoArrow z) := by
    ext z
    have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    have hmem : (z 0, z 1) ∈ T ↔ z ∈ S := by simp [S, T]
    change S.indicator (fun z ↦ ENNReal.ofReal (fXY z)) z =
      T.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY ![p.1, p.2])) (z 0, z 1)
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz), hz_eq]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mp hz)]
  rw [← lintegral_indicator hS, hind]
  have hmp := measurePreserving_finTwoArrow (fermatMeasure q β)
  rw [hmp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
    (T.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY ![p.1, p.2]))]
  rw [lintegral_indicator hT]
  have hR_count : ((Set.range fun n : ℕ ↦ β * q ^ n) ×ˢ
      (Set.range fun n : ℕ ↦ β * q ^ n)).Countable :=
    (Set.countable_range _).prod (Set.countable_range _)
  have hR0 : ((fermatMeasure q β).prod (fermatMeasure q β))
      ((Set.range fun n : ℕ ↦ β * q ^ n) ×ˢ
        (Set.range fun n : ℕ ↦ β * q ^ n))ᶜ = 0 := by
    have hsub : ((Set.range fun n : ℕ ↦ β * q ^ n) ×ˢ
        (Set.range fun n : ℕ ↦ β * q ^ n))ᶜ ⊆
        (Set.range fun n : ℕ ↦ β * q ^ n)ᶜ ×ˢ Set.univ ∪
          Set.univ ×ˢ (Set.range fun n : ℕ ↦ β * q ^ n)ᶜ := by
      rintro ⟨a, b⟩ hab
      by_cases ha : a ∈ Set.range fun n : ℕ ↦ β * q ^ n
      · exact Or.inr ⟨trivial, fun hb ↦ hab ⟨ha, hb⟩⟩
      · exact Or.inl ⟨ha, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, fermatMeasure_compl_range_eq_zero, zero_mul]
    · rw [Measure.prod_prod, fermatMeasure_compl_range_eq_zero, mul_zero]
  have hR0_res : (((fermatMeasure q β).prod (fermatMeasure q β)).restrict T)
      ((Set.range fun n : ℕ ↦ β * q ^ n) ×ˢ
        (Set.range fun n : ℕ ↦ β * q ^ n))ᶜ = 0 :=
    le_zero_iff.mp ((Measure.restrict_le_self _).trans_eq hR0)
  have hf_meas : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY ![p.1, p.2]))
      (((fermatMeasure q β).prod (fermatMeasure q β)).restrict T) :=
    (aestronglyMeasurable_of_ae_mem_countable hR_count hR0_res
      (fun p ↦ fXY ![p.1, p.2])).aemeasurable.ennreal_ofReal
  rw [setLIntegral_prod_symm _ hf_meas]
  simp only [setLIntegral_univ, lintegral_singleton, mul_comm]

/-- If `(X, Y)` is bivariate $q$-continuous with joint $q$-density `fXY` under a finite measure `P`,
then the second coordinate `Y` is $q$-continuous with marginal $q$-density
`bivariateMarginalQDensity q β fXY`. -/
theorem IsMultivariateQContinuousOn.isQContinuousOn_snd {q β : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    {fXY : (Fin 2 → ℝ) → ℝ} (hXY : IsMultivariateQContinuousOn q β P ![X, Y] fXY)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) :
    IsQContinuousOn q β P Y (bivariateMarginalQDensity q β fXY) := by
  have hY_meas : AEMeasurable Y P := (measurable_pi_apply 1).comp_aemeasurable hXY.1
  have hmapY : P.map Y = (P.map (fun ω i ↦ ![X, Y] i ω)).map (fun z : Fin 2 → ℝ ↦ z 1) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 1).aemeasurable hXY.1]
    rfl
  have hfY_nn : ∀ m : ℕ, 0 ≤ bivariateMarginalQDensity q β fXY (β * q ^ m) := by
    intro m
    rw [bivariateMarginalQDensity_apply, QCalculus.jacksonIntegral_def]
    refine mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (tsum_nonneg fun n ↦ ?_)
    have hvec : ![β * q ^ n, β * q ^ m] = fun i : Fin 2 ↦ β * q ^ (![n, m] i) := by
      ext i; fin_cases i <;> rfl
    exact mul_nonneg (pow_nonneg hq0.le n) (hvec ▸ hXY.2.2 ![n, m])
  have hcompl1 : (P.map Y) (Set.range fun m : ℕ ↦ β * q ^ m)ᶜ = 0 := by
    rw [hmapY, Measure.map_apply (measurable_pi_apply 1)
      (Set.countable_range _).measurableSet.compl, hXY.2.1]
    refine withDensity_absolutelyContinuous _ _ ?_
    have _ : IsFiniteMeasure (fermatMeasure q β) :=
      isFiniteMeasure_fermatMeasure hq0.le hq1 hβ.le
    exact Measure.pi_eval_preimage_null _ (fermatMeasure_compl_range_eq_zero q β)
  have hcompl2 :
      ((fermatMeasure q β).withDensity
          (fun y ↦ ENNReal.ofReal (bivariateMarginalQDensity q β fXY y)))
        (Set.range fun m : ℕ ↦ β * q ^ m)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (fermatMeasure_compl_range_eq_zero q β)
  refine ⟨hY_meas, measure_eq_of_compl_range_eq_zero (grid_injective hq0 hq1 hβ) hcompl1 hcompl2
    fun m ↦ ?_, hfY_nn⟩
  have h_eval_lhs : (P.map Y) {β * q ^ m} =
      ENNReal.ofReal ((1 - q) * β * q ^ m) *
        ∑' n : ℕ, ENNReal.ofReal ((1 - q) * β * q ^ n * fXY ![β * q ^ n, β * q ^ m]) := by
    rw [hmapY, Measure.map_apply (measurable_pi_apply 1) (MeasurableSet.singleton _), hXY.2.1,
      withDensity_apply _ ((measurable_pi_apply 1) (MeasurableSet.singleton _)),
      lintegral_pi_two_eval_one hq0 hq1 hβ fXY (β * q ^ m),
      fermatMeasure_singleton_grid hq0 hq1 hβ m, lintegral_fermatMeasure]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le)
      (pow_nonneg hq0.le n))]
  have _ : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map P Y
  have hlt_top : (P.map Y) {β * q ^ m} ≠ ∞ := measure_ne_top _ _
  have hpos_m : 0 < ENNReal.ofReal ((1 - q) * β * q ^ m) :=
    ENNReal.ofReal_pos.2 (mul_pos (mul_pos (sub_pos.mpr hq1) hβ) (pow_pos hq0 m))
  have hsum_ne_top :
      (∑' n : ℕ, ENNReal.ofReal ((1 - q) * β * q ^ n * fXY ![β * q ^ n, β * q ^ m])) ≠ ∞ := by
    rw [h_eval_lhs] at hlt_top
    intro htop
    rw [htop, ENNReal.mul_top hpos_m.ne'] at hlt_top
    exact hlt_top rfl
  have hnn : ∀ n : ℕ, 0 ≤ (1 - q) * β * q ^ n * fXY ![β * q ^ n, β * q ^ m] := fun n ↦ by
    have hvec : ![β * q ^ n, β * q ^ m] = fun i : Fin 2 ↦ β * q ^ (![n, m] i) := by
      ext i; fin_cases i <;> rfl
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le n))
      (hvec ▸ hXY.2.2 ![n, m])
  have hsumm : Summable fun n : ℕ ↦ (1 - q) * β * q ^ n * fXY ![β * q ^ n, β * q ^ m] := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hsum_ne_top
  have htsum_eq :
      (∑' n : ℕ, ENNReal.ofReal ((1 - q) * β * q ^ n * fXY ![β * q ^ n, β * q ^ m])) =
        ENNReal.ofReal (bivariateMarginalQDensity q β fXY (β * q ^ m)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, bivariateMarginalQDensity_apply,
      QCalculus.jacksonIntegral_def, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun n ↦ by ring
  rw [h_eval_lhs, htsum_eq,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le)
      (pow_nonneg hq0.le m)),
    fermatMeasure_withDensity_ofReal hq0.le hq1.le hβ.le (bivariateMarginalQDensity q β fXY),
    Measure.sum_apply _ (MeasurableSet.singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single m]
  · simp
  · intro k hk
    have hne : β * q ^ k ≠ β * q ^ m := fun h' ↦ hk (grid_injective hq0 hq1 hβ h')
    simp [hne]

/-- The Jackson integral of the conditional $q$-density `bivariateCondQDensity fXY fY x y` over
`x ∈ [0, β]` equals `1` whenever `fY y` matches the marginal Jackson integral and is nonzero. -/
theorem jacksonIntegral_bivariateCondQDensity {q β : ℝ} {fXY : (Fin 2 → ℝ) → ℝ}
    {fY : ℝ → ℝ} {y : ℝ} (hfY : fY y = bivariateMarginalQDensity q β fXY y) (hpos : fY y ≠ 0) :
    QCalculus.jacksonIntegral q (fun x ↦ bivariateCondQDensity fXY fY x y) β = 1 := by
  rw [QCalculus.jacksonIntegral_def]
  simp_rw [bivariateCondQDensity_apply, div_eq_mul_inv, ← mul_assoc _ _ (fY y)⁻¹,
    tsum_mul_right, ← mul_assoc]
  change QCalculus.jacksonIntegral q (fun x ↦ fXY ![x, y]) β * (fY y)⁻¹ = 1
  rw [← bivariateMarginalQDensity_apply, ← hfY]
  exact mul_inv_cancel₀ hpos

/-- Conditional $q$-density identity: at grid points `(x, y) = (β * q ^ n, β * q ^ m)` with
positive marginal $q$-density, `bivariateCondQDensity fXY fY x y` equals the conditional
shell probability ratio `P(qx < X ≤ x | qy < Y ≤ y) / ((1 - q) * x)` and the ratio of joint to
marginal shell probabilities. -/
theorem IsMultivariateQContinuousOn.bivariateCondQDensity_eq_cond_prob {q β : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    {fXY : (Fin 2 → ℝ) → ℝ} (hXY : IsMultivariateQContinuousOn q β P ![X, Y] fXY)
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) (n m : ℕ)
    (hpos : bivariateMarginalQDensity q β fXY (β * q ^ m) ≠ 0) :
    let x := β * q ^ n
    let y := β * q ^ m
    let fY := bivariateMarginalQDensity q β fXY
    let Ax := {ω | q * x < X ω ∧ X ω ≤ x}
    let By := {ω | q * y < Y ω ∧ Y ω ≤ y}
    bivariateCondQDensity fXY fY x y = (ProbabilityTheory.cond P By).real Ax / ((1 - q) * x) ∧
      (ProbabilityTheory.cond P By).real Ax / ((1 - q) * x) =
        (P.real (Ax ∩ By) / ((1 - q) * x * ((1 - q) * y))) / (P.real By / ((1 - q) * y)) ∧
      IsProbabilityMeasure (ProbabilityTheory.cond P By) := by
  intro x y fY Ax By
  have hY : IsQContinuousOn q β P Y fY := hXY.isQContinuousOn_snd hq0 hq1 hβ
  have hBy_null : NullMeasurableSet By P := hY.1.nullMeasurableSet_preimage measurableSet_Ioc
  have hBy_real : P.real By = (1 - q) * y * fY y :=
    hY.measureReal_Ioc_q_mul_grid hq0 hq1 hβ m
  have hAxBy_eq : Ax ∩ By =
      {ω | ∀ i : Fin 2, q * (β * q ^ (![n, m] i)) < ![X, Y] i ω ∧
        ![X, Y] i ω ≤ β * q ^ (![n, m] i)} := by
    ext ω
    simp [Ax, By, x, y, Fin.forall_fin_two]
  have hAxBy_real : P.real (Ax ∩ By) = ((1 - q) * x) * ((1 - q) * y) * fXY ![x, y] := by
    rw [hAxBy_eq, hXY.measureReal_Ioc_q_mul_grid hq0 hq1 hβ ![n, m], Fin.prod_univ_two]
    have hvec : (fun i : Fin 2 ↦ β * q ^ (![n, m] i)) = ![x, y] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, x, y]
  have hcond_real : (ProbabilityTheory.cond P By).real Ax = P.real (Ax ∩ By) / P.real By := by
    rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hBy_null, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, div_eq_mul_inv, mul_comm]
  have hx0 : x ≠ 0 := (mul_pos hβ (pow_pos hq0 n)).ne'
  have hy0 : y ≠ 0 := (mul_pos hβ (pow_pos hq0 m)).ne'
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hPBy_ne : P By ≠ 0 := by
    intro h0
    have h0' : P.real By = 0 := by simp [measureReal_def, h0]
    rw [hBy_real] at h0'
    exact hpos ((mul_eq_zero.mp h0').resolve_left (mul_ne_zero h1q hy0))
  have h1 := hcond_real
  rw [hAxBy_real, hBy_real] at h1
  refine ⟨?_, ?_, cond_isProbabilityMeasure hPBy_ne⟩
  · rw [bivariateCondQDensity_apply, h1]
    field_simp
  · rw [h1, hAxBy_real, hBy_real]
    field_simp

end QContinuous

/-! ### $q$-Uniform distribution, moments, scaling, and probability integral transform -/

section QUniform

/-- The $q$-uniform density on `[0, β]`: `1 / β` on `[0, β]` and `0` elsewhere. -/
@[expose, nolint defsWithUnderscore] noncomputable def qUniformDensity (β x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ β then β⁻¹ else 0

/-- Definition unfolding for `ProbabilityTheory.qUniformDensity`. -/
theorem qUniformDensity_def (β : ℝ) :
    qUniformDensity β = fun x ↦ if 0 ≤ x ∧ x ≤ β then β⁻¹ else 0 :=
  rfl

@[simp, grind =]
theorem qUniformDensity_apply (β x : ℝ) :
    qUniformDensity β x = if 0 ≤ x ∧ x ≤ β then β⁻¹ else 0 :=
  rfl

/-- Evaluation of `qUniformDensity` inside `[0, β]`. -/
theorem qUniformDensity_of_mem {β x : ℝ} (hx0 : 0 ≤ x) (hxβ : x ≤ β) :
    qUniformDensity β x = β⁻¹ := by
  simp [qUniformDensity_apply, hx0, hxβ]

/-- Nonnegativity of `qUniformDensity` everywhere on `ℝ`. -/
theorem qUniformDensity_nonneg (β x : ℝ) : 0 ≤ qUniformDensity β x := by
  by_cases hx : 0 ≤ x ∧ x ≤ β
  · simp [qUniformDensity_apply, hx, inv_nonneg.mpr (hx.1.trans hx.2)]
  · simp [qUniformDensity_apply, hx]

/-- The $q$-uniform probability measure on `[0, β]` with parameter `0 ≤ q < 1` and `0 < β`. -/
@[expose, nolint defsWithUnderscore] noncomputable def qUniformMeasure (q β : ℝ) : Measure ℝ :=
  (fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (qUniformDensity β x))

/-- Definition unfolding for `ProbabilityTheory.qUniformMeasure`. -/
theorem qUniformMeasure_def (q β : ℝ) :
    qUniformMeasure q β =
      (fermatMeasure q β).withDensity (fun x ↦ ENNReal.ofReal (qUniformDensity β x)) :=
  rfl

/-- For `0 ≤ q < 1`, `0 < β`, and `0 ≤ x ≤ β`, the Jackson integral of `qUniformDensity β` on
`[0, x]` equals `x / β`. -/
theorem jacksonIntegral_qUniformDensity_of_mem_Icc {q β x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hβ : 0 < β) (hx0 : 0 ≤ x) (hxβ : x ≤ β) :
    QCalculus.jacksonIntegral q (qUniformDensity β) x = x / β := by
  rw [QCalculus.jacksonIntegral_def]
  have hd : ∀ n : ℕ, qUniformDensity β (x * q ^ n) = β⁻¹ := fun n ↦
    qUniformDensity_of_mem (mul_nonneg hx0 (pow_nonneg hq0 n))
      (mul_le_of_le_one_right hx0 (pow_le_one₀ hq0 hq1.le) |>.trans hxβ)
  simp_rw [hd, tsum_mul_right, (hasSum_geometric_of_lt_one hq0 hq1).tsum_eq]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  field_simp

/-- The Jackson integral of `qUniformDensity β` over `[0, β]` equals `1`. -/
theorem jacksonIntegral_qUniformDensity {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 < β) :
    QCalculus.jacksonIntegral q (qUniformDensity β) β = 1 := by
  rw [jacksonIntegral_qUniformDensity_of_mem_Icc hq0 hq1 hβ hβ.le le_rfl, div_self hβ.ne']

/-- Off-grid subtlety: at `q = 1 / 2` and `β = 1`, the Jackson integral of `qUniformDensity 1`
up to `3 / 2` evaluates to `3 / 4` rather than `1`. -/
theorem jacksonIntegral_qUniformDensity_three_halves :
    QCalculus.jacksonIntegral (1 / 2 : ℝ) (qUniformDensity 1) (3 / 2) = 3 / 4 := by
  rw [QCalculus.jacksonIntegral_def]
  have hsumm :
      Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * qUniformDensity 1 ((3 / 2) * (1 / 2) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) n)]
    have hb : |qUniformDensity 1 ((3 / 2) * (1 / 2) ^ n)| ≤ 1 := by
      simp only [qUniformDensity_apply]
      split_ifs <;> norm_num
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) n) hb
  rw [hsumm.tsum_eq_zero_add]
  have h0 : (1 / 2 : ℝ) ^ 0 * qUniformDensity 1 ((3 / 2) * (1 / 2) ^ 0) = 0 := by
    norm_num [qUniformDensity_apply]
  have htail : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ (n + 1) * qUniformDensity 1 ((3 / 2) * (1 / 2) ^ (n + 1)) =
        (1 / 2 : ℝ) * (1 / 2) ^ n := fun n ↦ by
    have hx0 : 0 ≤ (3 / 2 : ℝ) * (1 / 2) ^ (n + 1) := by positivity
    have hx1 : (3 / 2 : ℝ) * (1 / 2) ^ (n + 1) ≤ 1 := by
      rw [pow_succ']
      have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [qUniformDensity_of_mem hx0 hx1, inv_one, mul_one, pow_succ']
  simp_rw [h0, htail, zero_add, tsum_mul_left]
  rw [(hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).tsum_eq]
  norm_num

/-- Bridge to Mathlib's geometric distribution: for `0 ≤ q < 1` and `0 < β`, `qUniformMeasure q β`
is the pushforward of `geometricMeasure ⟨1 - q, ...⟩` along `n ↦ β * q ^ n`. -/
theorem qUniformMeasure_eq_map_geometricMeasure {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hβ : 0 < β) :
    qUniformMeasure q β =
      (geometricMeasure ⟨1 - q, sub_nonneg.mpr hq1.le, sub_le_self 1 hq0⟩).map
        (fun n : ℕ ↦ β * q ^ n) := by
  let p : unitInterval := ⟨1 - q, sub_nonneg.mpr hq1.le, sub_le_self 1 hq0⟩
  have hp : p ≠ 0 := by
    intro h
    have hval : (1 - q : ℝ) = 0 := congrArg Subtype.val h
    linarith
  have hm : Measurable fun n : ℕ ↦ β * q ^ n := Measurable.of_discrete
  rw [qUniformMeasure_def, fermatMeasure_withDensity_ofReal hq0 hq1.le hβ.le (qUniformDensity β),
    geometricMeasure_eq hp, Measure.map_sum hm.aemeasurable]
  congr 1
  ext1 n
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]
  have hmem : qUniformDensity β (β * q ^ n) = β⁻¹ :=
    qUniformDensity_of_mem (mul_nonneg hβ.le (pow_nonneg hq0 n))
      (mul_le_of_le_one_right hβ.le (pow_le_one₀ hq0 hq1.le))
  rw [hmem]
  congr 2
  have hp_val : (p : ℝ) = 1 - q := rfl
  rw [hp_val]
  have hβne : β ≠ 0 := hβ.ne'
  field_simp
  ring

/-- `qUniformMeasure q β` is a probability measure for `0 ≤ q < 1` and `0 < β`. -/
theorem isProbabilityMeasure_qUniformMeasure {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hβ : 0 < β) : IsProbabilityMeasure (qUniformMeasure q β) := by
  rw [qUniformMeasure_eq_map_geometricMeasure hq0 hq1 hβ]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := fun n : ℕ ↦ β * q ^ n)).aemeasurable).mpr inferInstance

/-- Every random variable with law `qUniformMeasure q β` is $q$-continuous on `[0, β]` with
$q$-density `qUniformDensity β`. -/
theorem isQContinuousOn_qUniform {q β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (qUniformMeasure q β) P) :
    IsQContinuousOn q β P X (qUniformDensity β) :=
  ⟨hX.aemeasurable, hX.map_eq, fun _ ↦ qUniformDensity_nonneg _ _⟩

/-- Cumulative distribution function of a $q$-uniform random variable at grid points:
`P.real {ω | X ω ≤ β * q ^ m} = q ^ m`. -/
theorem qUniform_cdf_grid {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X (qUniformMeasure q β) P) (m : ℕ) :
    P.real {ω | X ω ≤ β * q ^ m} = q ^ m := by
  rw [(isQContinuousOn_qUniform hX).measureReal_Iic_grid hq0 hq1 hβ m]
  have hle : β * q ^ m ≤ β := mul_le_of_le_one_right hβ.le (pow_le_one₀ hq0.le hq1.le)
  rw [jacksonIntegral_qUniformDensity_of_mem_Icc hq0.le hq1 hβ
    (mul_nonneg hβ.le (pow_nonneg hq0.le m)) hle]
  exact mul_div_cancel_left₀ _ hβ.ne'

private lemma qUniform_ae_mem_Icc {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (qUniformMeasure q β) P) :
    ∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ β := by
  have hmeas : MeasurableSet (Set.Icc (0 : ℝ) β) := measurableSet_Icc
  rw [ae_iff]
  have hpre : {ω | ¬ (0 ≤ X ω ∧ X ω ≤ β)} = X ⁻¹' (Set.Icc (0 : ℝ) β)ᶜ := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas.compl, hX.map_eq,
    qUniformMeasure_eq_map_geometricMeasure hq0.le hq1 hβ,
    Measure.map_apply (Measurable.of_discrete (f := fun n : ℕ ↦ β * q ^ n)) hmeas.compl]
  have hempty : (fun n : ℕ ↦ β * q ^ n) ⁻¹' (Set.Icc (0 : ℝ) β)ᶜ = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not]
    exact ⟨mul_nonneg hβ.le (pow_nonneg hq0.le n),
      mul_le_of_le_one_right hβ.le (pow_le_one₀ hq0.le hq1.le)⟩
  rw [hempty, measure_empty]

/-- The $r$-th moment of a $q$-uniform random variable on `[0, β]` is `β ^ r / [r + 1]_q`. -/
theorem qUniform_moment {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X (qUniformMeasure q β) P) (r : ℕ) :
    ∫ ω, X ω ^ r ∂P = β ^ r / QAnalogue.qInt q (r + 1) := by
  have hae := qUniform_ae_mem_Icc hq0 hq1 hβ hX
  have hint : Integrable (fun ω ↦ X ω ^ r) P := by
    refine Integrable.of_bound ((hX.aemeasurable.pow_const r).aestronglyMeasurable) (β ^ r) ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω.1 r)]
    exact pow_le_pow_left₀ hω.1 hω.2 r
  rw [(isQContinuousOn_qUniform hX).integral_eq_jacksonIntegral hq0 hq1 hβ
    (g := fun x ↦ x ^ r) hint, QCalculus.jacksonIntegral_def]
  have hterm : ∀ n : ℕ,
      q ^ n * ((β * q ^ n) ^ r * qUniformDensity β (β * q ^ n)) =
        (β ^ r * β⁻¹) * (q ^ (r + 1)) ^ n := fun n ↦ by
    have hd : qUniformDensity β (β * q ^ n) = β⁻¹ :=
      qUniformDensity_of_mem (mul_nonneg hβ.le (pow_nonneg hq0.le n))
        (mul_le_of_le_one_right hβ.le (pow_le_one₀ hq0.le hq1.le))
    rw [hd]
    calc q ^ n * ((β * q ^ n) ^ r * β⁻¹)
        = (β ^ r * β⁻¹) * (q ^ n * (q ^ r) ^ n) := by
          rw [mul_pow, ← pow_mul, mul_comm n r, pow_mul]; ring
      _ = (β ^ r * β⁻¹) * (q ^ (r + 1)) ^ n := by rw [← mul_pow, ← pow_succ']
  simp_rw [hterm, tsum_mul_left]
  have hqr : q ^ (r + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero r)
  rw [(hasSum_geometric_of_lt_one (pow_nonneg hq0.le (r + 1)) hqr).tsum_eq,
    QCalculus.qInt_eq_one_sub_pow_div hq1.ne]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have h1qr : 1 - q ^ (r + 1) ≠ 0 := sub_ne_zero.mpr hqr.ne'
  have hβne : β ≠ 0 := hβ.ne'
  field_simp

/-- The mean of a $q$-uniform random variable on `[0, β]` is `β / [2]_q`. -/
theorem qUniform_mean {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X (qUniformMeasure q β) P) :
    ∫ ω, X ω ∂P = β / QAnalogue.qInt q 2 := by
  simpa using qUniform_moment hq0 hq1 hβ hX 1

/-- The variance of a $q$-uniform random variable on `[0, β]` is
`β ^ 2 * q / ((1 + q + q ^ 2) * (1 + 2 * q + q ^ 2))`. -/
theorem qUniform_variance {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X (qUniformMeasure q β) P) :
    variance X P = β ^ 2 * q / ((1 + q + q ^ 2) * (1 + 2 * q + q ^ 2)) := by
  have hae := qUniform_ae_mem_Icc hq0 hq1 hβ hX
  have hLp : MemLp X 2 P := by
    refine MemLp.of_bound hX.aemeasurable.aestronglyMeasurable β ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  rw [variance_eq_sub hLp]
  change (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 = _
  rw [qUniform_moment hq0 hq1 hβ hX 2, qUniform_mean hq0 hq1 hβ hX]
  have hq2 : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  have hq3 : QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by
    rw [QAnalogue.qInt_succ, hq2]
  rw [hq2, hq3]
  have h1q : 1 + q ≠ 0 := by positivity
  have h1q2 : 1 + q + q ^ 2 ≠ 0 := by positivity
  have h12q : 1 + 2 * q + q ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Linear rescaling of a $q$-uniform random variable: if `X` is $q$-uniform on `[0, β]`, then
`X / β` is $q$-uniform on `[0, 1]`. -/
theorem hasLaw_div_qUniformMeasure {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (qUniformMeasure q β) P) :
    HasLaw (fun ω ↦ X ω / β) (qUniformMeasure q 1) P := by
  have hm_div : Measurable fun x : ℝ ↦ x / β := measurable_id'.div_const β
  have hmap : (qUniformMeasure q β).map (fun x : ℝ ↦ x / β) = qUniformMeasure q 1 := by
    rw [qUniformMeasure_eq_map_geometricMeasure hq0 hq1 hβ,
      qUniformMeasure_eq_map_geometricMeasure hq0 hq1 zero_lt_one,
      Measure.map_map hm_div (Measurable.of_discrete (f := fun n : ℕ ↦ β * q ^ n))]
    congr 1
    ext n
    simp [mul_div_cancel_left₀ _ hβ.ne']
  have hdiv : HasLaw (fun x : ℝ ↦ x / β) (qUniformMeasure q 1) (qUniformMeasure q β) :=
    ⟨hm_div.aemeasurable, hmap⟩
  exact hdiv.fun_comp hX

/-- Atomless probability integral transform: if the law `P.map X` has no atoms, then
`Y = cdf (P.map X) ∘ X` is uniformly distributed on `[0, 1]`, satisfies
`P(a < Y ≤ b) = ∫_a^b f_1(x) d_q x`, and satisfies `D_q F_Y(y) = 1` on `(0, 1]`. -/
theorem cdf_comp_uniform_of_noAtoms {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) [IsProbabilityMeasure (P.map X)] [NullSingletonClass (P.map X)] :
    (∀ y, 0 ≤ y → y ≤ 1 → P.real {ω | cdf (P.map X) (X ω) ≤ y} = y) ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        P.real {ω | a < cdf (P.map X) (X ω) ∧ cdf (P.map X) (X ω) ≤ b} =
          QCalculus.jacksonIntegral q (qUniformDensity 1) b -
            QCalculus.jacksonIntegral q (qUniformDensity 1) a) ∧
      (∀ y, 0 < y → y ≤ 1 →
        QCalculus.qDeriv q (fun z ↦ P.real {ω | cdf (P.map X) (X ω) ≤ z}) y = 1) := by
  have hmeas_cdf : Measurable (cdf (P.map X)) := (cdf (P.map X)).mono.measurable
  have hY_meas : AEMeasurable (fun ω ↦ cdf (P.map X) (X ω)) P := hmeas_cdf.comp_aemeasurable hX
  have hmapY : P.map (fun ω ↦ cdf (P.map X) (X ω)) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    change P.map (cdf (P.map X) ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas_cdf.aemeasurable hX,
      Measure.cdf_map_eq_volume_restrict]
  have hcdf_eq : ∀ y, 0 ≤ y → y ≤ 1 → P.real {ω | cdf (P.map X) (X ω) ≤ y} = y := by
    intro y hy0 hy1
    have hpre : {ω | cdf (P.map X) (X ω) ≤ y} = (fun ω ↦ cdf (P.map X) (X ω)) ⁻¹' Set.Iic y := rfl
    have hinter : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 y := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hzy, hz0, _⟩ ↦ ⟨hz0, hzy⟩, fun ⟨hz0, hzy⟩ ↦ ⟨hzy, hz0, hzy.trans hy1⟩⟩
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hY_meas measurableSet_Iic, hmapY,
      measureReal_restrict_apply measurableSet_Iic, hinter, Real.volume_real_Icc, sub_zero,
      max_eq_left hy0]
  refine ⟨hcdf_eq, fun a b ha0 hab hb1 ↦ ?_, fun y hy0 hy1 ↦ ?_⟩
  · have hpre : {ω | a < cdf (P.map X) (X ω) ∧ cdf (P.map X) (X ω) ≤ b} =
        (fun ω ↦ cdf (P.map X) (X ω)) ⁻¹' Set.Ioc a b := rfl
    have hinter : Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a b :=
      Set.inter_eq_left.2 fun z hz ↦ ⟨ha0.trans hz.1.le, hz.2.trans hb1⟩
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hY_meas measurableSet_Ioc, hmapY,
      measureReal_restrict_apply measurableSet_Ioc, hinter, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hab),
      jacksonIntegral_qUniformDensity_of_mem_Icc hq0 hq1 zero_lt_one (ha0.trans hab) hb1,
      jacksonIntegral_qUniformDensity_of_mem_Icc hq0 hq1 zero_lt_one ha0 (hab.trans hb1),
      div_one, div_one]
  · have hqy0 : 0 ≤ q * y := mul_nonneg hq0 hy0.le
    have hqy1 : q * y ≤ 1 := (mul_le_of_le_one_left hy0.le hq1.le).trans hy1
    rw [QCalculus.qDeriv_of_ne_zero hy0.ne', hcdf_eq y hy0.le hy1, hcdf_eq (q * y) hqy0 hqy1]
    have h1qy : (1 - q) * y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq1.ne') hy0.ne'
    rw [show y - q * y = (1 - q) * y by ring, div_self h1qy]

/-- Discrete Fermat-measure counterexample to the unrestricted claim that `cdf μ` pushes every
$q$-continuous law to `qUniformMeasure q 1`: with $q$-density `[2]_q x` on `fermatMeasure q 1`,
`μ.real {x | cdf μ x ≤ q} = q ^ 2 ≠ q`. -/
theorem generalcomposition_discrete_counterexample {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let μ : Measure ℝ :=
      (fermatMeasure q 1).withDensity (fun x ↦ ENNReal.ofReal (QAnalogue.qInt q 2 * x))
    IsProbabilityMeasure μ ∧
      IsQContinuousOn q 1 μ id (fun x ↦ QAnalogue.qInt q 2 * x) ∧
      μ.real {x | cdf μ x ≤ q} = q ^ 2 ∧
      q ^ 2 ≠ q ∧
      μ.map (cdf μ) ≠ qUniformMeasure q 1 := by
  intro μ
  have hq2_eq : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
  have hsum_q2 : HasSum (fun n : ℕ ↦ (1 - q ^ 2) * (q ^ 2) ^ n) 1 := by
    have hg := (hasSum_geometric_of_lt_one (pow_nonneg hq0.le 2) hq2_lt).mul_left (1 - q ^ 2)
    have h1q2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hq2_lt.ne'
    simpa [mul_assoc, h1q2] using hg
  have hμ_sum : μ =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal ((1 - q ^ 2) * (q ^ 2) ^ n) • Measure.dirac (q ^ n) := by
    dsimp [μ]
    rw [fermatMeasure_withDensity_ofReal hq0.le hq1.le zero_le_one
      (fun x ↦ QAnalogue.qInt q 2 * x)]
    congr 1
    ext1 n
    rw [hq2_eq, mul_one, one_mul]
    have hterm : (1 - q) * q ^ n * ((1 + q) * q ^ n) = (1 - q ^ 2) * (q ^ 2) ^ n := by
      calc (1 - q) * q ^ n * ((1 + q) * q ^ n)
          = (1 - q ^ 2) * (q ^ n) ^ 2 := by ring
        _ = (1 - q ^ 2) * (q ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
    rw [hterm]
  have hμ_univ : μ Set.univ = 1 := by
    rw [hμ_sum, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (sub_nonneg.mpr hq2_lt.le) (pow_nonneg (pow_nonneg hq0.le 2) n))
      hsum_q2.summable, hsum_q2.tsum_eq, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hqc : IsQContinuousOn q 1 μ id (fun x ↦ QAnalogue.qInt q 2 * x) := by
    refine ⟨measurable_id.aemeasurable, by rw [Measure.map_id], fun n ↦ ?_⟩
    rw [hq2_eq]
    exact mul_nonneg (by positivity) (mul_nonneg zero_le_one (pow_nonneg hq0.le n))
  have hcdf_grid : ∀ m : ℕ, cdf μ (q ^ m) = q ^ (2 * m) := by
    intro m
    rw [cdf_eq_real]
    have hpre : Set.Iic (q ^ m) = {x | id x ≤ 1 * q ^ m} := by ext x; simp
    rw [hpre, hqc.measureReal_Iic_grid hq0 hq1 zero_lt_one m, QCalculus.jacksonIntegral_def]
    have hterm : ∀ k : ℕ,
        q ^ k * (QAnalogue.qInt q 2 * (1 * q ^ m * q ^ k)) =
          ((1 + q) * q ^ m) * (q ^ 2) ^ k := fun k ↦ by
      rw [hq2_eq]
      calc q ^ k * ((1 + q) * (1 * q ^ m * q ^ k))
          = (1 + q) * q ^ m * (q ^ k) ^ 2 := by ring
        _ = ((1 + q) * q ^ m) * (q ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
    simp_rw [hterm, tsum_mul_left,
      (hasSum_geometric_of_lt_one (pow_nonneg hq0.le 2) hq2_lt).tsum_eq]
    have h1q2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hq2_lt.ne'
    rw [two_mul, pow_add]
    field_simp
    ring
  have hset_meas : MeasurableSet {x : ℝ | cdf μ x ≤ q} :=
    (cdf μ).mono.measurable measurableSet_Iic
  have hsub_meas : μ {x | cdf μ x ≤ q} = ENNReal.ofReal (q ^ 2) := by
    have hμ_eval : μ {x | cdf μ x ≤ q} =
        (Measure.sum fun n : ℕ ↦
          ENNReal.ofReal ((1 - q ^ 2) * (q ^ 2) ^ n) • Measure.dirac (q ^ n))
            {x | cdf μ x ≤ q} := by
      congr 1
    rw [hμ_eval, Measure.sum_apply _ hset_meas]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hset_meas]
    let t : ℕ → ℝ≥0∞ := fun n ↦
      ENNReal.ofReal ((1 - q ^ 2) * (q ^ 2) ^ n) * ({x | cdf μ x ≤ q}).indicator 1 (q ^ n)
    have ht0 : ∀ n < 1, t n = 0 := fun n hn ↦ by
      obtain rfl : n = 0 := by omega
      have h0 : ¬ cdf μ 1 ≤ q := by
        rw [← pow_zero q, hcdf_grid 0, pow_zero]
        linarith
      simp [t, h0]
    have htail : ∀ k : ℕ, t (k + 1) = ENNReal.ofReal ((1 - q ^ 2) * (q ^ 2) ^ (k + 1)) := fun k ↦ by
      have hk : cdf μ (q ^ (k + 1)) ≤ q := by
        rw [hcdf_grid (k + 1)]
        have hle : q ^ (2 * (k + 1)) ≤ q ^ 2 :=
          (pow_right_strictAnti₀ hq0 hq1).antitone (by omega)
        have hq2_lt_q : q ^ 2 ≤ q := by nlinarith
        exact hle.trans hq2_lt_q
      simp [t, hk]
    change ∑' n : ℕ, t n = ENNReal.ofReal (q ^ 2)
    rw [tsum_ennreal_shift t 1 ht0]
    simp_rw [htail]
    have hsum_shift :
        HasSum (fun k : ℕ ↦ (1 - q ^ 2) * (q ^ 2) ^ (k + 1)) (q ^ 2) := by
      have h := hsum_q2.mul_left (q ^ 2)
      simpa [pow_succ', mul_left_comm] using h
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (sub_nonneg.mpr hq2_lt.le) (pow_nonneg (pow_nonneg hq0.le 2) (k + 1)))
      hsum_shift.summable, hsum_shift.tsum_eq]
  have hreal_sub : μ.real {x | cdf μ x ≤ q} = q ^ 2 := by
    rw [measureReal_def, hsub_meas, ENNReal.toReal_ofReal (sq_nonneg q)]
  have hne : q ^ 2 ≠ q := by
    intro h
    have : q * (q - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact hq0.ne' h0
    · exact hq1.ne (sub_eq_zero.mp h1)
  refine ⟨hprob, hqc, hreal_sub, hne, fun hmap_eq ↦ hne ?_⟩
  have hlhs : (μ.map (cdf μ)).real (Set.Iic q) = q ^ 2 := by
    rw [map_measureReal_apply (cdf μ).mono.measurable measurableSet_Iic]
    exact hreal_sub
  have hrhs : (qUniformMeasure q 1).real (Set.Iic q) = q := by
    have _ : IsProbabilityMeasure (qUniformMeasure q 1) :=
      isProbabilityMeasure_qUniformMeasure hq0.le hq1 zero_lt_one
    have hq_grid :=
      qUniform_cdf_grid hq0 hq1 zero_lt_one (HasLaw.id (μ := qUniformMeasure q 1)) 1
    have hpre : Set.Iic q = {ω : ℝ | id ω ≤ 1 * q ^ 1} := by ext ω; simp
    rw [hpre]
    simpa [pow_one] using hq_grid
  rw [← hlhs, hmap_eq, hrhs]

end QUniform

end Papers.arxiv_2311_12634
