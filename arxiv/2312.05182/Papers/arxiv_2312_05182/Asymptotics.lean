module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Asymptotics of First-Success and Exponential Distributions

This module formalizes Appendix A of Lukas Schoug, *Scaling properties of a random Yule tree
embedded in $\mathbb{R}^{\mathfrak{D}}$* (`arXiv:2312.05182`, `random_tree_mprf_revised.tex`,
revised 2024-06-24), developing the first-success distribution $\mathrm{Fs}(y)$ on $\mathbb{N}$,
its rescaled exponential scaling limit and lower-tail power-series inequality as $y \to 0^+$, and
the upper-tail concentration bound for the running maximum of independent and identically
distributed exponential random variables.

## Main declarations

* `Papers.arxiv_2312_05182.firstSuccessMeasure`: the first-success probability measure
$\mathrm{Fs}(y)$
  on $\mathbb{N}$, defined as the `(· + 1)` pushforward of `geometricMeasure` at the clamped
  parameter `min (max y 0) 1 ∈ [0, 1]`, together with `firstSuccessMeasure_def`,
  `firstSuccessMeasure_zero_singleton`, `firstSuccessMeasure_real_singleton_of_one_le`,
  `firstSuccessMeasure_real_Ioi`, `firstSuccessMeasure_real_Iic`,
  `integral_cast_firstSuccessMeasure`, and `hasLaw_firstSuccessMeasure_of_pmf`.
* `Papers.arxiv_2312_05182.firstSuccessMeasure_real_mul_le_sandwich`,
  `Papers.arxiv_2312_05182.tendsto_firstSuccessMeasure_real_mul_le`,
  `Papers.arxiv_2312_05182.tendsto_hasLaw_firstSuccessMeasure_real_mul_le`, and
  `Papers.arxiv_2312_05182.tendsto_probabilityMeasure_map_mul_firstSuccessMeasure`: pointwise
  cumulative
  distribution convergence and weak convergence in `MeasureTheory.ProbabilityMeasure ℝ` of
  $y N_y$ to $\mathrm{Exp}(1)$ as $y \to 0^+$.
* `Papers.arxiv_2312_05182.summable_rpow_sub_div_succ`,
  `Papers.arxiv_2312_05182.firstSuccessMeasure_real_le_mul_tsum`,
  `Papers.arxiv_2312_05182.hasLaw_firstSuccessMeasure_real_le_mul_tsum`, and
  `Papers.arxiv_2312_05182.firstSuccess_tail_series_tendsto_zero`: summability and the lower-tail
  bound
  $\mathbb{P}(N_y \le b y^{-a}) \le b \sum_{n=1}^\infty y^{n - a} / n$, together with the
  large-intensity tail-series decay limit used in radius and connection bounds.
* `Papers.arxiv_2312_05182.expMaxConst`, `Papers.arxiv_2312_05182.expMaxConst_def`,
  `Papers.arxiv_2312_05182.expMaxConst_pos`,
  `Papers.arxiv_2312_05182.expMaxConst_le_inv_one_sub`,
  `Papers.arxiv_2312_05182.tendsto_expMaxConst_atTop`,
  `Papers.arxiv_2312_05182.prob_forall_le_expMaxConst_mul_exp_of_one_le`, and
  `Papers.arxiv_2312_05182.prob_forall_le_expMaxConst_mul_exp`: the prefactor $C_{a,b,c,x}$, its
  positivity, upper bound, and $\lim_{x \to \infty} C_{a,b,c,x} = 1$ for $a < 2 c$, and the
  maximum bound for independent $\mathrm{Exp}(x)$ random variables.

## Source correspondence

* Section 2.1 (`\label{prop:number_of_leaves}`, lines 200–208) and Appendix A (line 593):
  first-success law $\mathrm{Fs}(y)$ on $\{1, 2, \dots\}$ with expectation $1 / y$ —
  `firstSuccessMeasure`, `firstSuccessMeasure_real_singleton_of_one_le`,
  `integral_cast_firstSuccessMeasure`, `hasLaw_firstSuccessMeasure_of_pmf`.
* Lemma A.1 (`\label{lem:asymptotics_Fs}`, lines 594–616) and Equation `(A.1)` (line 598):
  distributional convergence $y N_y \to \mathrm{Exp}(1)$ as $y \to 0^+$ and lower-tail estimate
  $\mathbb{P}(N_y \le b y^{-a}) \le b \sum_{n=1}^\infty y^{n - a} / n$ —
  `firstSuccessMeasure_real_mul_le_sandwich`, `tendsto_firstSuccessMeasure_real_mul_le`,
  `tendsto_hasLaw_firstSuccessMeasure_real_mul_le`,
  `tendsto_probabilityMeasure_map_mul_firstSuccessMeasure`,
  `firstSuccessMeasure_real_le_mul_tsum`, `hasLaw_firstSuccessMeasure_real_le_mul_tsum`,
  `firstSuccess_tail_series_tendsto_zero`.
* Lemma A.2 (`\label{lem:asymptotics_exponential_maximum}`, lines 620–637): maximum concentration
  bound $\mathbb{P}(\max_{1 \le j \le b e^{a x}} T_x^j \le c) \le C_{a,b,c,x} \exp(-b e^{(a-c)x})$
  — `expMaxConst`, `tendsto_expMaxConst_atTop`,
  `prob_forall_le_expMaxConst_mul_exp_of_indep_succ`,
  `prob_forall_le_expMaxConst_mul_exp_of_one_le`, `prob_forall_le_expMaxConst_mul_exp`.

## Formalization notes

* In the proof of Lemma A.1 (`arXiv:2312.05182`, `random_tree_mprf_revised.tex`, Appendix A,
  line 610), the displayed upper
  bound writes $\mathbb{P}(y N_y \le b) \le 1 - e^{-b}$ by dropping the nonnegative $n \ge 2$
  summands of $\sum_{n=1}^\infty y^{n-1} / n$ inside $1 - \exp(-b \sum_{n=1}^\infty y^{n-1} / n)$.
  Because of the outer subtraction, dropping positive terms inside $1 - \exp(-b \cdot (\dots))$
  decreases rather than increases the expression: for every $y \in (0, 1)$, setting $b = y > 0$
  gives $\mathbb{P}(y N_y \le y) = y > 1 - e^{-y}$
  (`lt_firstSuccessMeasure_real_mul_le_self`). Retaining the series from line 606 yields the exact
  two-sided sandwich
  $1 - (1 - y)^{-1} \exp(-b \sum_{n=1}^\infty y^{n-1} / n) \le \mathbb{P}(y N_y \le b)
  \le 1 - \exp(-b \sum_{n=1}^\infty y^{n-1} / n)$
  (`firstSuccessMeasure_real_mul_le_sandwich`), whose upper and lower bounds both converge to
  $1 - e^{-b}$ as $y \to 0^+$, leaving the statement of Lemma A.1 completely unaffected.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_05182

/-! ### First-success distribution `Fs(y)` -/

section FirstSuccess

/-- The first-success probability distribution on `ℕ` with parameter `y : ℝ`, defined as the
pushforward along `(· + 1)` of `geometricMeasure` at the `[0, 1]`-clamped parameter
`min (max y 0) 1`. For `y ∈ (0, 1]`, it is supported on `{1, 2, ...}` with point masses
`y * (1 - y) ^ (k - 1)` for `1 ≤ k`. -/
noncomputable def firstSuccessMeasure (y : ℝ) : Measure ℕ :=
  (geometricMeasure ⟨min (max y 0) 1,
    ⟨le_min (le_max_right y 0) zero_le_one, min_le_right (max y 0) 1⟩⟩).map (· + 1)

/-- Definitional unfolding of `firstSuccessMeasure` as the `(· + 1)` pushforward of the
`[0, 1]`-clamped `geometricMeasure`. -/
theorem firstSuccessMeasure_def (y : ℝ) :
    firstSuccessMeasure y =
      (geometricMeasure ⟨min (max y 0) 1,
        ⟨le_min (le_max_right y 0) zero_le_one, min_le_right (max y 0) 1⟩⟩).map (· + 1) :=
  rfl

/-- For `y ∈ [0, 1]`, `firstSuccessMeasure y` agrees with the `(· + 1)` pushforward of
`geometricMeasure ⟨y, hy⟩`. -/
theorem firstSuccessMeasure_eq_map_geometricMeasure {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    firstSuccessMeasure y = (geometricMeasure ⟨y, hy⟩).map (· + 1) := by
  rw [firstSuccessMeasure_def]
  congr 2
  ext
  simp [max_eq_left hy.1, min_eq_left hy.2]

/-- `firstSuccessMeasure y` is a probability measure for every real parameter `y`. -/
instance instIsProbabilityMeasureFirstSuccessMeasure (y : ℝ) :
    IsProbabilityMeasure (firstSuccessMeasure y) := by
  rw [firstSuccessMeasure_def]
  infer_instance

/-- The first-success measure assigns zero mass to `{0}`. -/
@[simp, grind =]
theorem firstSuccessMeasure_zero_singleton (y : ℝ) :
    firstSuccessMeasure y {0} = 0 := by
  rw [firstSuccessMeasure_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (· + 1 : ℕ → ℕ) ⁻¹' ({0} : Set ℕ) = ∅ := by
    ext n
    simp
  rw [hpre, measure_empty]

/-- The real-valued mass of `{0}` under `firstSuccessMeasure y` is `0`. -/
@[simp, grind =]
theorem firstSuccessMeasure_real_zero_singleton (y : ℝ) :
    (firstSuccessMeasure y).real {0} = 0 := by
  simp [measureReal_def]

/-- For `y ∈ (0, 1]` and `1 ≤ k`, `firstSuccessMeasure y` assigns mass
`ENNReal.ofReal (y * (1 - y) ^ (k - 1))` to `{k}`. -/
theorem firstSuccessMeasure_singleton_of_one_le {y : ℝ} (hy : y ∈ Set.Ioc 0 1)
    {k : ℕ} (hk : 1 ≤ k) :
    firstSuccessMeasure y {k} = ENNReal.ofReal (y * (1 - y) ^ (k - 1)) := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hy
  have hp : (⟨y, hyIcc⟩ : unitInterval) ≠ 0 := fun h ↦ hy.1.ne' (congrArg Subtype.val h)
  rw [firstSuccessMeasure_eq_map_geometricMeasure hyIcc,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (· + 1 : ℕ → ℕ) ⁻¹' ({k} : Set ℕ) = {k - 1} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hpre, geometricMeasure_singleton hp (k - 1)]
  congr 1
  exact mul_comm _ _

/-- For `y ∈ (0, 1]` and `1 ≤ k`, the real-valued point mass of `firstSuccessMeasure y` at `k` is
`y * (1 - y) ^ (k - 1)`. -/
@[simp, grind =]
theorem firstSuccessMeasure_real_singleton_of_one_le {y : ℝ} (hy : y ∈ Set.Ioc 0 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (firstSuccessMeasure y).real {k} = y * (1 - y) ^ (k - 1) := by
  rw [measureReal_def, firstSuccessMeasure_singleton_of_one_le hy hk,
    ENNReal.toReal_ofReal (mul_nonneg hy.1.le (pow_nonneg (sub_nonneg.mpr hy.2) _))]

/-- For `y ∈ (0, 1]` and `m : ℕ`, the strict upper tail `{k | m < k}` under
`firstSuccessMeasure y` has probability `(1 - y) ^ m`. -/
theorem firstSuccessMeasure_real_Ioi {y : ℝ} (hy : y ∈ Set.Ioc 0 1) (m : ℕ) :
    (firstSuccessMeasure y).real {k : ℕ | m < k} = (1 - y) ^ m := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hy
  have hp : (⟨y, hyIcc⟩ : unitInterval) ≠ 0 := fun h ↦ hy.1.ne' (congrArg Subtype.val h)
  rw [firstSuccessMeasure_eq_map_geometricMeasure hyIcc,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {k : ℕ | m < k} = {n : ℕ | m ≤ n} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    omega
  rw [hpre]
  exact TauCeti.Probability.geometricMeasure_real_Ici hp m

/-- For `y ∈ (0, 1]` and `1 ≤ m`, the weak upper tail `{k | m ≤ k}` under
`firstSuccessMeasure y` has probability `(1 - y) ^ (m - 1)`. -/
theorem firstSuccessMeasure_real_Ici_of_one_le {y : ℝ} (hy : y ∈ Set.Ioc 0 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (firstSuccessMeasure y).real {k : ℕ | m ≤ k} = (1 - y) ^ (m - 1) := by
  have hset : {k : ℕ | m ≤ k} = {k : ℕ | m - 1 < k} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hset, firstSuccessMeasure_real_Ioi hy (m - 1)]

/-- For `y ∈ (0, 1]` and `m : ℕ`, the cumulative mass `{k | k ≤ m}` under
`firstSuccessMeasure y` is `1 - (1 - y) ^ m`. -/
theorem firstSuccessMeasure_real_Iic {y : ℝ} (hy : y ∈ Set.Ioc 0 1) (m : ℕ) :
    (firstSuccessMeasure y).real {k : ℕ | k ≤ m} = 1 - (1 - y) ^ m := by
  have hcompl : {k : ℕ | k ≤ m} = {k : ℕ | m < k}ᶜ := by
    ext k
    simp
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    firstSuccessMeasure_real_Ioi hy m]

/-- The real cast `k ↦ (k : ℝ)` is integrable against `firstSuccessMeasure y` for every `y : ℝ`. -/
theorem integrable_cast_firstSuccessMeasure (y : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (firstSuccessMeasure y) := by
  rw [firstSuccessMeasure_def,
    integrable_map_measure (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
  have hcast :
      ((fun k : ℕ ↦ (k : ℝ)) ∘ (· + 1)) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n
    simp
  rw [hcast]
  exact TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)

/-- For `y ∈ (0, 1]`, the expectation of `firstSuccessMeasure y` is `1 / y`. -/
theorem integral_cast_firstSuccessMeasure {y : ℝ} (hy : y ∈ Set.Ioc 0 1) :
    ∫ k, (k : ℝ) ∂(firstSuccessMeasure y) = 1 / y := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hy
  let p : unitInterval := ⟨y, hyIcc⟩
  rw [firstSuccessMeasure_eq_map_geometricMeasure hyIcc,
    integral_map Measurable.of_discrete.aemeasurable
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable]
  simp_rw [Nat.cast_add_one]
  rw [integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hid :
      ∫ n : ℕ, (n : ℝ) ∂geometricMeasure p = (1 - y) / y :=
    (integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      aestronglyMeasurable_id).symm.trans
      (TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p))
  rw [hid]
  have hy0 : y ≠ 0 := hy.1.ne'
  field_simp
  ring

/-- A `ℕ`-valued random variable `N` on a probability space `(Ω, P)` whose point masses at all
`k ≥ 1` equal `y * (1 - y) ^ (k - 1)` for `y ∈ (0, 1]` has law `firstSuccessMeasure y`
(in particular, `P {ω | N ω = 0} = 0` follows automatically from total mass `1`). -/
theorem hasLaw_firstSuccessMeasure_of_pmf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {y : ℝ}
    (hN : AEMeasurable N P) (hy : y ∈ Set.Ioc 0 1)
    (hpmf : ∀ k : ℕ, 1 ≤ k → P.real {ω | N ω = k} = y * (1 - y) ^ (k - 1)) :
    HasLaw N (firstSuccessMeasure y) P where
  aemeasurable := hN
  map_eq := by
    let μ : Measure ℕ := P.map N
    have hμ_prob : IsProbabilityMeasure μ := inferInstance
    have hpos : ∀ k : ℕ, 1 ≤ k → μ.real {k} = (firstSuccessMeasure y).real {k} := by
      intro k hk
      rw [firstSuccessMeasure_real_singleton_of_one_le hy hk,
        map_measureReal_apply_of_aemeasurable hN MeasurableSet.of_discrete]
      exact hpmf k hk
    have hzero_le : ∀ m : ℕ, μ.real {0} ≤ (1 - y) ^ m := by
      intro m
      have hdisj : Disjoint ({0} : Set ℕ) {k : ℕ | 1 ≤ k ∧ k ≤ m} := by
        simp [Set.disjoint_singleton_left]
      have hunion : ({0} : Set ℕ) ∪ {k : ℕ | 1 ≤ k ∧ k ≤ m} = {k : ℕ | k ≤ m} := by
        ext k
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        omega
      have hfin : {k : ℕ | 1 ≤ k ∧ k ≤ m} = (Finset.Icc 1 m : Set ℕ) := by
        ext k
        simp
      have hsum_eq :
          μ.real {k : ℕ | 1 ≤ k ∧ k ≤ m} = (firstSuccessMeasure y).real {k : ℕ | k ≤ m} := by
        have hfs_zero :
            (firstSuccessMeasure y).real {k : ℕ | 1 ≤ k ∧ k ≤ m} =
              (firstSuccessMeasure y).real {k : ℕ | k ≤ m} := by
          rw [← hunion, measureReal_union hdisj MeasurableSet.of_discrete,
            firstSuccessMeasure_real_zero_singleton, zero_add]
        rw [← hfs_zero, hfin, ← sum_measureReal_singleton, ← sum_measureReal_singleton]
        refine Finset.sum_congr rfl fun k hk ↦ hpos k (Finset.mem_Icc.mp hk).1
      have hle_one : μ.real {k : ℕ | k ≤ m} ≤ 1 := by simp
      rw [← hunion, measureReal_union hdisj MeasurableSet.of_discrete, hsum_eq,
        firstSuccessMeasure_real_Iic hy m] at hle_one
      linarith
    have hzero : μ.real {0} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      exact ge_of_tendsto
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hy.2) (sub_lt_self 1 hy.1))
        (Eventually.of_forall hzero_le)
    refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hzero, firstSuccessMeasure_real_zero_singleton]
    · exact hpos k hk

end FirstSuccess

/-! ### Logarithmic power-series and exponential limit asymptotics for `Fs(y)` -/

section FirstSuccessAsymptotics

/-- Power-series identity $\sum_{n=0}^\infty y^{(n + 1) - a} / (n + 1) = -y^{-a} \log(1 - y)$ for
$y \in (0, 1)$ and $a \in \mathbb{R}$. -/
theorem hasSum_rpow_sub_div_succ {y : ℝ} (hy : y ∈ Set.Ioo 0 1) (a : ℝ) :
    HasSum (fun n : ℕ ↦ y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ))
      (-y ^ (-a) * Real.log (1 - y)) := by
  have habs : |y| < 1 := by
    rw [abs_of_pos hy.1]
    exact hy.2
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (y ^ (-a))
  convert hlog using 1
  · ext n
    have hexp : (n + 1 : ℝ) - a = -a + ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add_one]
      ring
    rw [hexp, Real.rpow_add hy.1, Real.rpow_natCast, Nat.cast_add_one, mul_div_assoc]
  · ring

/-- For `y ∈ (0, 1)` and `a : ℝ`, the series `∑_{n=0}^∞ y ^ ((n + 1) - a) / (n + 1)` is
summable. -/
theorem summable_rpow_sub_div_succ {y : ℝ} (hy : y ∈ Set.Ioo 0 1) (a : ℝ) :
    Summable (fun n : ℕ ↦ y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)) :=
  (hasSum_rpow_sub_div_succ hy a).summable

/-- Evaluation of `∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)` as
`-y ^ (-a) * Real.log (1 - y)` for `y ∈ (0, 1)` and `a : ℝ`. -/
theorem tsum_rpow_sub_div_succ {y : ℝ} (hy : y ∈ Set.Ioo 0 1) (a : ℝ) :
    (∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)) = -y ^ (-a) * Real.log (1 - y) :=
  (hasSum_rpow_sub_div_succ hy a).tsum_eq

private lemma hasSum_pow_div_succ_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    HasSum (fun n : ℕ ↦ y ^ n / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - y) / y) := by
  simpa [Real.rpow_natCast, Real.rpow_neg_one, div_eq_inv_mul, neg_mul] using
    hasSum_rpow_sub_div_succ hy 1

private lemma tendsto_neg_log_one_sub_div_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ -Real.log (1 - y) / y) (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1) 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    simpa using h1.log (by norm_num)
  have hslope := hderiv.tendsto_slope_zero_right.neg
  simpa [smul_eq_mul, div_eq_inv_mul, mul_comm, neg_div] using hslope

/-- Explicit two-sided sandwich for the rescaled first-success lower-tail probability
`(firstSuccessMeasure y).real {k : ℕ | y * (k : ℝ) ≤ b}` when `y ∈ (0, 1)` and `0 < b`. -/
theorem firstSuccessMeasure_real_mul_le_sandwich {y b : ℝ}
    (hy : y ∈ Set.Ioo 0 1) (hb : 0 < b) :
    1 - (1 - y)⁻¹ * Real.exp (-b * ∑' n : ℕ, y ^ n / ((n + 1 : ℕ) : ℝ)) ≤
        (firstSuccessMeasure y).real {k : ℕ | y * (k : ℝ) ≤ b} ∧
      (firstSuccessMeasure y).real {k : ℕ | y * (k : ℝ) ≤ b} ≤
        1 - Real.exp (-b * ∑' n : ℕ, y ^ n / ((n + 1 : ℕ) : ℝ)) := by
  set m : ℕ := ⌊b / y⌋₊
  have hby_nonneg : 0 ≤ b / y := div_nonneg hb.le hy.1.le
  have hset : {k : ℕ | y * (k : ℝ) ≤ b} = {k : ℕ | k ≤ m} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← le_div_iff₀' hy.1, ← Nat.le_floor_iff hby_nonneg]
    rfl
  rw [hset, firstSuccessMeasure_real_Iic ⟨hy.1, hy.2.le⟩ m,
    (hasSum_pow_div_succ_of_mem_Ioo hy).tsum_eq]
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg h1y_pos (sub_lt_self 1 hy.1)
  have hexp_arg : -b * (-Real.log (1 - y) / y) = (b / y) * Real.log (1 - y) := by ring
  rw [hexp_arg]
  have hpow_eq : (1 - y) ^ m = Real.exp ((m : ℝ) * Real.log (1 - y)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1y_pos, mul_comm]
  rw [hpow_eq]
  constructor
  · have hm_gt : b / y - 1 < (m : ℝ) := Nat.sub_one_lt_floor (b / y)
    have hmul : (m : ℝ) * Real.log (1 - y) ≤ (b / y - 1) * Real.log (1 - y) :=
      mul_le_mul_of_nonpos_right hm_gt.le hlog_neg.le
    have hexp_le :
        Real.exp ((m : ℝ) * Real.log (1 - y)) ≤
          (1 - y)⁻¹ * Real.exp ((b / y) * Real.log (1 - y)) := by
      calc
        Real.exp ((m : ℝ) * Real.log (1 - y))
            ≤ Real.exp ((b / y - 1) * Real.log (1 - y)) := Real.exp_le_exp.mpr hmul
        _ = Real.exp (-Real.log (1 - y)) * Real.exp ((b / y) * Real.log (1 - y)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ = (1 - y)⁻¹ * Real.exp ((b / y) * Real.log (1 - y)) := by
            rw [Real.exp_neg, Real.exp_log h1y_pos]
    linarith
  · have hm_le : (m : ℝ) ≤ b / y := Nat.floor_le hby_nonneg
    have hmul : (b / y) * Real.log (1 - y) ≤ (m : ℝ) * Real.log (1 - y) :=
      mul_le_mul_of_nonpos_right hm_le hlog_neg.le
    have hexp_le :
        Real.exp ((b / y) * Real.log (1 - y)) ≤ Real.exp ((m : ℝ) * Real.log (1 - y)) :=
      Real.exp_le_exp.mpr hmul
    linarith

/-- For every `y ∈ (0, 1)`, at `b = y > 0` the rescaled first-success cumulative probability
`(firstSuccessMeasure y).real {k : ℕ | y * (k : ℝ) ≤ y}` equals `y`, which is strictly greater
than the limiting value `1 - Real.exp (-y)`. -/
theorem lt_firstSuccessMeasure_real_mul_le_self {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    1 - Real.exp (-y) < (firstSuccessMeasure y).real {k : ℕ | y * (k : ℝ) ≤ y} := by
  have hset : {k : ℕ | y * (k : ℝ) ≤ y} = {k : ℕ | k ≤ 1} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hk : (k : ℝ) ≤ 1 := by
        nlinarith [hy.1]
      exact_mod_cast hk
    · intro hk
      have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      nlinarith [hy.1]
  rw [hset, firstSuccessMeasure_real_Iic ⟨hy.1, hy.2.le⟩ 1]
  have hexp : 1 - y < Real.exp (-y) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hy.1.ne')
  linarith

/-- Pointwise cumulative distribution convergence of `y * N_y` under `firstSuccessMeasure y` to
`expMeasure 1` as `y → 0⁺`, for every threshold `b : ℝ`. -/
theorem tendsto_firstSuccessMeasure_real_mul_le (b : ℝ) :
    Tendsto (fun y : ℝ ↦ (firstSuccessMeasure y).real {k : ℕ | y * (k : ℝ) ≤ b})
      (𝓝[>] 0) (𝓝 ((expMeasure 1).real (Set.Iic b))) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← cdf_eq_real, cdf_expMeasure_eq one_pos b, one_mul]
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [ite_eq_right (not_le.mpr hb)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hempty : {k : ℕ | y * (k : ℝ) ≤ b} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hb.trans_le (mul_nonneg hy.le (Nat.cast_nonneg k))
    simp [hempty]
  · simp only [le_refl, ↓reduceIte, neg_zero, Real.exp_zero, sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hzero : {k : ℕ | y * (k : ℝ) ≤ 0} = {0} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp only [hk, iff_false, not_le]
        exact mul_pos hy (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    simp [hzero]
  · rw [ite_eq_left hb.le]
    have htsum_tendsto :
        Tendsto (fun y : ℝ ↦ ∑' n : ℕ, y ^ n / ((n + 1 : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_neg_log_one_sub_div_nhdsGT_zero.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      exact (hasSum_pow_div_succ_of_mem_Ioo hy).tsum_eq.symm
    have hexp_tendsto :
        Tendsto (fun y : ℝ ↦ Real.exp (-b * ∑' n : ℕ, y ^ n / ((n + 1 : ℕ) : ℝ)))
          (𝓝[>] 0) (𝓝 (Real.exp (-b))) := by
      have harg :
          Tendsto (fun y : ℝ ↦ -b * ∑' n : ℕ, y ^ n / ((n + 1 : ℕ) : ℝ))
            (𝓝[>] 0) (𝓝 (-b * 1)) :=
        tendsto_const_nhds.mul htsum_tendsto
      rw [mul_one] at harg
      exact (Real.continuous_exp.tendsto (-b)).comp harg
    have hinv_tendsto : Tendsto (fun y : ℝ ↦ (1 - y)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ (1 - y)⁻¹) 0 := by
        fun_prop (disch := norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlow :
        Tendsto
          (fun y : ℝ ↦ 1 - (1 - y)⁻¹ * Real.exp (-b * ∑' n : ℕ, y ^ n / ((n + 1 : ℕ) : ℝ)))
          (𝓝[>] 0) (𝓝 (1 - Real.exp (-b))) := by
      have hmul := hinv_tendsto.mul hexp_tendsto
      rw [one_mul] at hmul
      exact tendsto_const_nhds.sub hmul
    have hhigh :
        Tendsto
          (fun y : ℝ ↦ 1 - Real.exp (-b * ∑' n : ℕ, y ^ n / ((n + 1 : ℕ) : ℝ)))
          (𝓝[>] 0) (𝓝 (1 - Real.exp (-b))) :=
      tendsto_const_nhds.sub hexp_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      exact (firstSuccessMeasure_real_mul_le_sandwich hy hb).1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      exact (firstSuccessMeasure_real_mul_le_sandwich hy hb).2

/-- Random-variable form of rescaled cumulative distribution convergence: if `N y` has law
`firstSuccessMeasure y` under `P y` for every `y ∈ (0, 1)`, then `(P y).real {ω | y * N y ω ≤ b}`
converges to `(expMeasure 1).real (Set.Iic b)` as `y → 0⁺`. -/
theorem tendsto_hasLaw_firstSuccessMeasure_real_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : ℝ → Measure Ω} {N : ℝ → Ω → ℕ}
    (hN : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasLaw (N y) (firstSuccessMeasure y) (P y)) (b : ℝ) :
    Tendsto (fun y : ℝ ↦ (P y).real {ω | y * (N y ω : ℝ) ≤ b})
      (𝓝[>] 0) (𝓝 ((expMeasure 1).real (Set.Iic b))) := by
  refine (tendsto_firstSuccessMeasure_real_mul_le b).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  exact ((hN y hy).measureReal_eq (p := fun k : ℕ ↦ y * (k : ℝ) ≤ b) MeasurableSet.of_discrete).symm

/-- Weak convergence in `MeasureTheory.ProbabilityMeasure ℝ` of the rescaled first-success law
`(firstSuccessMeasure y).map (fun k : ℕ ↦ y * (k : ℝ))` to `expMeasure 1` as `y → 0⁺`. -/
theorem tendsto_probabilityMeasure_map_mul_firstSuccessMeasure :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun y : ℝ ↦ ⟨(firstSuccessMeasure y).map (fun k : ℕ ↦ y * (k : ℝ)), inferInstance⟩)
      (𝓝[>] 0)
      (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μs : ℝ → ProbabilityMeasure ℝ :=
    fun y ↦ ⟨(firstSuccessMeasure y).map (fun k : ℕ ↦ y * (k : ℝ)), inferInstance⟩
  let μ₁ : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have _ : NullSingletonClass (μ₁ : Measure ℝ) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  refine (ProbabilityMeasure.tendsto_iff_tendsto_cdf (μs := μs) (μ := μ₁)).mpr fun b ↦ ?_
  have hcdf_exp : cdf (μ₁ : Measure ℝ) b = (expMeasure 1).real (Set.Iic b) :=
    cdf_eq_real (expMeasure 1) b
  rw [hcdf_exp]
  refine (tendsto_firstSuccessMeasure_real_mul_le b).congr fun y ↦ ?_
  exact (Measure.cdf_map (firstSuccessMeasure y) (fun k : ℕ ↦ y * (k : ℝ))
    Measurable.of_discrete.aemeasurable b).symm

/-- General lower-tail bound for `firstSuccessMeasure y` (`y ∈ (0, 1)`), valid for every real
exponent `a` and nonnegative prefactor `b`:
`(firstSuccessMeasure y).real {k : ℕ | (k : ℝ) ≤ b * y ^ (-a)} ≤
b * ∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)`. -/
theorem firstSuccessMeasure_real_le_mul_tsum_of_nonneg {y : ℝ} (hy : y ∈ Set.Ioo 0 1)
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (firstSuccessMeasure y).real {k : ℕ | (k : ℝ) ≤ b * y ^ (-a)} ≤
      b * ∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ) := by
  set m : ℕ := ⌊b * y ^ (-a)⌋₊
  have hby_nonneg : 0 ≤ b * y ^ (-a) := mul_nonneg hb (Real.rpow_nonneg hy.1.le (-a))
  have hset : {k : ℕ | (k : ℝ) ≤ b * y ^ (-a)} = {k : ℕ | k ≤ m} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← Nat.le_floor_iff hby_nonneg]
    rfl
  rw [hset, firstSuccessMeasure_real_Iic ⟨hy.1, hy.2.le⟩ m]
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg h1y_pos (sub_lt_self 1 hy.1)
  have hm_le : (m : ℝ) ≤ b * y ^ (-a) := Nat.floor_le hby_nonneg
  have hmul : (b * y ^ (-a)) * Real.log (1 - y) ≤ (m : ℝ) * Real.log (1 - y) :=
    mul_le_mul_of_nonpos_right hm_le hlog_neg.le
  set S : ℝ := ∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)
  have hS_eq : -(b * S) = (b * y ^ (-a)) * Real.log (1 - y) := by
    rw [show S = -y ^ (-a) * Real.log (1 - y) from tsum_rpow_sub_div_succ hy a]
    ring
  have hpow_ge : Real.exp (-(b * S)) ≤ (1 - y) ^ m := by
    rw [hS_eq, ← Real.rpow_natCast, Real.rpow_def_of_pos h1y_pos, mul_comm (Real.log (1 - y))]
    exact Real.exp_le_exp.mpr hmul
  have hexp_ge : 1 - b * S ≤ Real.exp (-(b * S)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(b * S))
  linarith

/-- Lower-tail power-series inequality for `firstSuccessMeasure y` when `y ∈ (0, 1)`,
`0 < a < 1`, and `0 < b`. -/
theorem firstSuccessMeasure_real_le_mul_tsum {y a b : ℝ} (hy : y ∈ Set.Ioo 0 1)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 < b) :
    (firstSuccessMeasure y).real {k : ℕ | (k : ℝ) ≤ b * y ^ (-a)} ≤
      b * ∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ) := by
  have hby_pos : 0 < b * y ^ (-a) :=
    hb.trans (lt_mul_of_one_lt_right hb
      (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hy.1 hy.2 (neg_lt_zero.mpr ha₀)))
  set m : ℕ := ⌊b * y ^ (-a)⌋₊
  have hset : {k : ℕ | (k : ℝ) ≤ b * y ^ (-a)} = {k : ℕ | k ≤ m} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← Nat.le_floor_iff hby_pos.le]
    rfl
  rw [hset, firstSuccessMeasure_real_Iic ⟨hy.1, hy.2.le⟩ m]
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg h1y_pos (sub_lt_self 1 hy.1)
  have hm_le : (m : ℝ) ≤ b * y ^ (-a) := Nat.floor_le hby_pos.le
  have hmul : (b * y ^ (-a)) * Real.log (1 - y) ≤ (m : ℝ) * Real.log (1 - y) :=
    mul_le_mul_of_nonpos_right hm_le hlog_neg.le
  have hsum : Summable (fun n : ℕ ↦ y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hy.1.le hy.2)
    · exact div_nonneg (Real.rpow_nonneg hy.1.le _) (Nat.cast_nonneg _)
    · have h1a : y ^ (1 - a) ≤ 1 :=
        (Real.rpow_lt_one hy.1.le hy.2 (sub_pos.mpr ha₁)).le
      have hnum : y ^ ((n + 1 : ℝ) - a) ≤ y ^ n := by
        rw [show (n + 1 : ℝ) - a = (n : ℝ) + (1 - a) by ring,
          Real.rpow_add hy.1, Real.rpow_natCast]
        exact mul_le_of_le_one_right (pow_nonneg hy.1.le n) h1a
      exact (div_le_self (Real.rpow_nonneg hy.1.le _)
        (by exact_mod_cast Nat.succ_pos n)).trans hnum
  set S : ℝ := ∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)
  have hS_pos : 0 < S := by
    refine lt_of_lt_of_le ?_ (hsum.le_tsum 0 fun j _ ↦
      div_nonneg (Real.rpow_nonneg hy.1.le _) (Nat.cast_nonneg _))
    exact div_pos (Real.rpow_pos_of_pos hy.1 _) (by positivity)
  have ht_pos : 0 < b * S := mul_pos hb hS_pos
  have hS_eq : -(b * S) = (b * y ^ (-a)) * Real.log (1 - y) := by
    rw [show S = -y ^ (-a) * Real.log (1 - y) from tsum_rpow_sub_div_succ hy a]
    ring
  have hpow_ge : Real.exp (-(b * S)) ≤ (1 - y) ^ m := by
    rw [hS_eq, ← Real.rpow_natCast, Real.rpow_def_of_pos h1y_pos, mul_comm (Real.log (1 - y))]
    exact Real.exp_le_exp.mpr hmul
  have hexp_gt : 1 - b * S < Real.exp (-(b * S)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne')
  linarith

/-- Random-variable version of the first-success lower-tail power-series inequality: if `N` has
law `firstSuccessMeasure y` under `P` with `y ∈ (0, 1)`, `0 < a < 1`, and `0 < b`, then
`P.real {ω | (N ω : ℝ) ≤ b * y ^ (-a)} ≤ b * ∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ)`.
-/
theorem hasLaw_firstSuccessMeasure_real_le_mul_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : Ω → ℕ} {y a b : ℝ}
    (hN : HasLaw N (firstSuccessMeasure y) P) (hy : y ∈ Set.Ioo 0 1)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 < b) :
    P.real {ω | (N ω : ℝ) ≤ b * y ^ (-a)} ≤
      b * ∑' n : ℕ, y ^ ((n + 1 : ℝ) - a) / ((n + 1 : ℕ) : ℝ) := by
  rw [hN.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ b * y ^ (-a)) MeasurableSet.of_discrete]
  exact firstSuccessMeasure_real_le_mul_tsum hy ha₀ ha₁ hb

private lemma exp_neg_succ_mul_div_le (c lam : ℝ) (n : ℕ) :
    Real.exp (-(n + 1 : ℝ) * c * lam) / ((n + 2 : ℕ) : ℝ) ≤
      Real.exp (-c * lam) * Real.exp (-c * lam) ^ n := by
  have hu0 : 0 ≤ Real.exp (-c * lam) := (Real.exp_pos _).le
  have hexp : Real.exp (-(n + 1 : ℝ) * c * lam) =
      Real.exp (-c * lam) * Real.exp (-c * lam) ^ n := by
    rw [← pow_succ', ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp]
  exact div_le_self (mul_nonneg hu0 (pow_nonneg hu0 n)) (by exact_mod_cast (by omega : 1 ≤ n + 2))

/-- For `0 < c` and `0 < lam`, the series
`∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * c * lam) / ((n + 2 : ℕ) : ℝ)` is summable. -/
theorem summable_exp_neg_mul_div_add_two {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Summable (fun n : ℕ ↦ Real.exp (-(n + 1 : ℝ) * c * lam) / ((n + 2 : ℕ) : ℝ)) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    (exp_neg_succ_mul_div_le c lam)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left _)

private lemma tsum_exp_neg_mul_div_add_two_le {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    (∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * c * lam) / ((n + 2 : ℕ) : ℝ)) ≤
      Real.exp (-c * lam) / (1 - Real.exp (-c * lam)) := by
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-c * lam) * Real.exp (-c * lam) ^ n)
      (Real.exp (-c * lam) / (1 - Real.exp (-c * lam))) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left (Real.exp (-c * lam))
  rw [← hgeom.tsum_eq]
  exact Summable.tsum_le_tsum (exp_neg_succ_mul_div_le c lam)
    (summable_exp_neg_mul_div_add_two hc hlam) hgeom.summable

/-- For `0 < c`, the tail series
`∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * c * lam) / ((n + 2 : ℕ) : ℝ)` converges to `0` as
`lam → ∞`. -/
theorem firstSuccess_tail_series_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * c * lam) / ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hu_zero : Tendsto (fun lam : ℝ ↦ Real.exp (-c * lam)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr fun lam ↦ by
      simp [neg_mul]
  have hupper_zero :
      Tendsto (fun lam : ℝ ↦ Real.exp (-c * lam) / (1 - Real.exp (-c * lam))) atTop (𝓝 0) := by
    have hdiv := hu_zero.div (tendsto_const_nhds.sub hu_zero) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rwa [zero_div] at hdiv
  refine squeeze_zero' ?_ ?_ hupper_zero
  · exact Eventually.of_forall fun lam ↦
      tsum_nonneg fun n ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact tsum_exp_neg_mul_div_add_two_le hc hlam

end FirstSuccessAsymptotics

/-! ### Running maximum of independent exponential random variables -/

section ExponentialMaximum

/-- The prefactor
`exp (-b * exp (a * x) * ∑_{n=0}^∞ exp (-(n + 2) * c * x) / (n + 2)) / (1 - exp (-c * x))`
appearing in the upper bound for the maximum of `⌊b * exp (a * x)⌋₊` independent `Exp(x)`
random variables. -/
noncomputable def expMaxConst (a b c x : ℝ) : ℝ :=
  Real.exp (-b * Real.exp (a * x) *
    ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) /
    (1 - Real.exp (-c * x))

/-- Definitional unfolding of `expMaxConst`. -/
theorem expMaxConst_def (a b c x : ℝ) :
    expMaxConst a b c x =
      Real.exp (-b * Real.exp (a * x) *
        ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) /
        (1 - Real.exp (-c * x)) :=
  rfl

private lemma exp_neg_add_two_mul_div_le (c x : ℝ) (n : ℕ) :
    Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ) ≤
      Real.exp (-c * x) ^ 2 * Real.exp (-c * x) ^ n := by
  have hu0 : 0 ≤ Real.exp (-c * x) := (Real.exp_pos _).le
  have hexp : Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) =
      Real.exp (-c * x) ^ 2 * Real.exp (-c * x) ^ n := by
    rw [← pow_add, add_comm 2 n, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp]
  exact div_le_self (mul_nonneg (pow_nonneg hu0 2) (pow_nonneg hu0 n))
    (by exact_mod_cast (by omega : 1 ≤ n + 2))

/-- For `0 < c` and `0 < x`, the series
`∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)` inside `expMaxConst` is
summable. -/
theorem summable_exp_neg_add_two_mul_div {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Summable (fun n : ℕ ↦ Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    (exp_neg_add_two_mul_div_le c x)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left _)

private lemma tsum_exp_neg_add_two_mul_div_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) ≤
      Real.exp (-2 * c * x) / (1 - Real.exp (-c * x)) := by
  set u : ℝ := Real.exp (-c * x)
  have hgeom : HasSum (fun n : ℕ ↦ u ^ 2 * u ^ n) (u ^ 2 / (1 - u)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left (u ^ 2)
  refine (Summable.tsum_le_tsum (exp_neg_add_two_mul_div_le c x)
    (summable_exp_neg_add_two_mul_div hc hx) hgeom.summable).trans_eq ?_
  rw [hgeom.tsum_eq]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1; ring

/-- For `0 < c` and `0 < x`, `expMaxConst a b c x` is strictly positive. -/
theorem expMaxConst_pos (a b : ℝ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < expMaxConst a b c x := by
  rw [expMaxConst_def]
  refine div_pos (Real.exp_pos _) ?_
  have hexp_lt : Real.exp (-c * x) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  linarith

/-- For `0 ≤ b`, `0 < c`, and `0 < x`, `expMaxConst a b c x` is bounded above by
`(1 - Real.exp (-c * x))⁻¹`. -/
theorem expMaxConst_le_inv_one_sub (a : ℝ) {b c x : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hx : 0 < x) :
    expMaxConst a b c x ≤ (1 - Real.exp (-c * x))⁻¹ := by
  rw [expMaxConst_def, ← one_div]
  have hden_pos : 0 < 1 - Real.exp (-c * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [Real.exp_le_one_iff]
  have htsum_nonneg :
      0 ≤ ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ) :=
    tsum_nonneg fun n ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hprod_nonneg :
      0 ≤ b * Real.exp (a * x) *
        ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) htsum_nonneg
  linarith

/-- When `0 < c` and `a < 2 * c`, `expMaxConst a b c x` converges to `1` as `x → ∞`. -/
theorem tendsto_expMaxConst_atTop {a : ℝ} (b : ℝ) {c : ℝ} (hc : 0 < c) (ha : a < 2 * c) :
    Tendsto (fun x : ℝ ↦ expMaxConst a b c x) atTop (𝓝 1) := by
  have hu_zero : Tendsto (fun x : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr fun x ↦ by
      simp [neg_mul]
  have hden_one : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-c * x)) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero
    rwa [sub_zero] at hsub
  have hdecay_zero : Tendsto (fun x : ℝ ↦ Real.exp ((a - 2 * c) * x)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h2ca : 0 < 2 * c - a := sub_pos.mpr ha
    refine (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h2ca)).congr fun x ↦ ?_
    simp only [Function.comp_apply, id_eq]
    ring
  have hprod_zero :
      Tendsto
        (fun x : ℝ ↦ Real.exp (a * x) *
          ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
    have hbound_zero :
        Tendsto (fun x : ℝ ↦ Real.exp ((a - 2 * c) * x) / (1 - Real.exp (-c * x)))
          atTop (𝓝 0) := by
      have hdiv := hdecay_zero.div hden_one one_ne_zero
      rwa [zero_div] at hdiv
    refine squeeze_zero' ?_ ?_ hbound_zero
    · exact Eventually.of_forall fun x ↦
        mul_nonneg (Real.exp_pos _).le
          (tsum_nonneg fun n ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc
        Real.exp (a * x) *
            ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)
            ≤ Real.exp (a * x) * (Real.exp (-2 * c * x) / (1 - Real.exp (-c * x))) :=
          mul_le_mul_of_nonneg_left (tsum_exp_neg_add_two_mul_div_le hc hx) (Real.exp_pos _).le
        _ = Real.exp ((a - 2 * c) * x) / (1 - Real.exp (-c * x)) := by
          rw [← mul_div_assoc, ← Real.exp_add]
          congr 2
          ring
  have hnum_one :
      Tendsto
        (fun x : ℝ ↦ Real.exp (-b * Real.exp (a * x) *
          ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)))
        atTop (𝓝 1) := by
    have harg_zero :
        Tendsto
          (fun x : ℝ ↦ -b * (Real.exp (a * x) *
            ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
      have hmul :
          Tendsto
            (fun x : ℝ ↦ -b * (Real.exp (a * x) *
              ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)))
            atTop (𝓝 (-b * 0)) :=
        tendsto_const_nhds.mul hprod_zero
      rwa [mul_zero] at hmul
    have hexp_one := (Real.continuous_exp.tendsto 0).comp harg_zero
    rw [Real.exp_zero] at hexp_one
    exact hexp_one.congr fun x ↦ by simp only [Function.comp_apply, mul_assoc]
  have hdiv := hnum_one.div hden_one one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun x ↦ (expMaxConst_def a b c x).symm

private lemma one_sub_exp_pow_floor_le_expMaxConst_mul_exp (a b : ℝ) {c x : ℝ}
    (hc : 0 < c) (hx : 0 < x) :
    (1 - Real.exp (-c * x)) ^ ⌊b * Real.exp (a * x)⌋₊ ≤
      expMaxConst a b c x * Real.exp (-b * Real.exp ((a - c) * x)) := by
  set u : ℝ := Real.exp (-c * x)
  set m : ℕ := ⌊b * Real.exp (a * x)⌋₊
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have hlog_neg : Real.log (1 - u) < 0 := Real.log_neg h1u_pos (sub_lt_self 1 hu_pos)
  have hm_gt : b * Real.exp (a * x) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have hmul : (m : ℝ) * Real.log (1 - u) ≤ (b * Real.exp (a * x) - 1) * Real.log (1 - u) :=
    mul_le_mul_of_nonpos_right hm_gt.le hlog_neg.le
  have hpow_le :
      (1 - u) ^ m ≤ Real.exp (b * Real.exp (a * x) * Real.log (1 - u)) / (1 - u) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1u_pos, mul_comm]
    calc
      Real.exp ((m : ℝ) * Real.log (1 - u))
          ≤ Real.exp ((b * Real.exp (a * x) - 1) * Real.log (1 - u)) :=
        Real.exp_le_exp.mpr hmul
      _ = Real.exp (b * Real.exp (a * x) * Real.log (1 - u)) *
            Real.exp (-Real.log (1 - u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (b * Real.exp (a * x) * Real.log (1 - u)) / (1 - u) := by
        rw [Real.exp_neg, Real.exp_log h1u_pos, div_eq_mul_inv]
  have habs_u : |u| < 1 := by
    rw [abs_of_pos hu_pos]
    exact hu_lt
  have hlog_sum := Real.hasSum_pow_div_log_of_abs_lt_one habs_u
  have hsplit :
      -Real.log (1 - u) =
        u + ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ) := by
    rw [← hlog_sum.tsum_eq, hlog_sum.summable.tsum_eq_zero_add]
    simp only [zero_add, pow_one, CharP.cast_eq_zero, div_one]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hexp : u ^ (n + 1 + 1) = Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp]
    congr 1
    push_cast
    ring
  have hlog_eq :
      b * Real.exp (a * x) * Real.log (1 - u) =
        (-b * Real.exp (a * x) *
          ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) +
          (-b * Real.exp ((a - c) * x)) := by
    have hlog' :
        Real.log (1 - u) =
          -(u + ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) := by
      linarith
    have hau : Real.exp (a * x) * u = Real.exp ((a - c) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hlog']
    calc
      b * Real.exp (a * x) *
          -(u + ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ))
          = -b * (Real.exp (a * x) * u) +
              (-b * Real.exp (a * x) *
                ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) := by
        ring
      _ = (-b * Real.exp (a * x) *
            ∑' n : ℕ, Real.exp (-((n + 2 : ℕ) : ℝ) * c * x) / ((n + 2 : ℕ) : ℝ)) +
            (-b * Real.exp ((a - c) * x)) := by
        rw [hau, add_comm]
  refine hpow_le.trans_eq ?_
  rw [hlog_eq, Real.exp_add, expMaxConst_def]
  ring

private lemma prob_forall_le_eq_one_sub_exp_pow_floor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ}
    {M c x : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hx : 0 < x)
    (hindep : iIndepFun (fun k : ℕ ↦ T (k + 1)) P)
    (hT : ∀ j : ℕ, 1 ≤ j → HasLaw (T j) (expMeasure x) P) :
    P.real {ω | ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ M → T j ω ≤ c} =
      (1 - Real.exp (-c * x)) ^ ⌊M⌋₊ := by
  have _ : IsProbabilityMeasure (expMeasure x) := isProbabilityMeasure_expMeasure hx
  have _ : IsProbabilityMeasure P := (hT 1 le_rfl).isProbabilityMeasure
  set m : ℕ := ⌊M⌋₊
  have hevent :
      {ω | ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ M → T j ω ≤ c} =
        ⋂ k ∈ Finset.range m, (fun n ↦ T (n + 1)) k ⁻¹' Set.Iic c := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Nat.le_floor_iff hM, Set.mem_iInter,
      Finset.mem_range, Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro h k hk
      exact h (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk)
    · intro h j hj1 hjm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      exact h k (Nat.lt_of_succ_le hjm)
  have hmeas :
      P {ω | ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ M → T j ω ≤ c} =
        (expMeasure x (Set.Iic c)) ^ m := by
    rw [hevent,
      hindep.measure_inter_preimage_eq_mul (Finset.range m) (sets := fun _ ↦ Set.Iic c)
        (fun _ _ ↦ measurableSet_Iic)]
    have hprod :
        (∏ k ∈ Finset.range m, P ((fun n ↦ T (n + 1)) k ⁻¹' Set.Iic c)) =
          ∏ _k ∈ Finset.range m, expMeasure x (Set.Iic c) :=
      Finset.prod_congr rfl fun k _ ↦
        (hT (k + 1) (Nat.succ_pos k)).measure_eq (p := fun z ↦ z ≤ c) measurableSet_Iic
    rw [hprod, Finset.prod_const, Finset.card_range]
  rw [measureReal_def, hmeas, ENNReal.toReal_pow, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq hx c, ite_eq_left hc.le]
  congr 3
  ring

/-- Upper bound on the probability that `T j ≤ c` for all `1 ≤ j ≤ b * exp (a * x)` when
`(T (k + 1))_{k : ℕ}` are independent `expMeasure x`-distributed random variables and `a : ℝ` is
unconstrained (`0 < c`, `0 ≤ b`, `0 < x`). -/
theorem prob_forall_le_expMaxConst_mul_exp_of_indep_succ_of_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (a : ℝ) {b c x : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hx : 0 < x)
    (hindep : iIndepFun (fun k : ℕ ↦ T (k + 1)) P)
    (hT : ∀ j : ℕ, 1 ≤ j → HasLaw (T j) (expMeasure x) P) :
    P.real {ω | ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ b * Real.exp (a * x) → T j ω ≤ c} ≤
      expMaxConst a b c x * Real.exp (-b * Real.exp ((a - c) * x)) := by
  rw [prob_forall_le_eq_one_sub_exp_pow_floor (mul_nonneg hb (Real.exp_pos _).le) hc hx hindep hT]
  exact one_sub_exp_pow_floor_le_expMaxConst_mul_exp a b hc hx

/-- Upper bound on the probability that `T j ≤ c` for all `1 ≤ j ≤ b * exp (a * x)` when
`0 < c < a`, `0 < b`, `0 < x`, and `(T (k + 1))_{k : ℕ}` are independent `expMeasure x`-distributed
random variables. -/
theorem prob_forall_le_expMaxConst_mul_exp_of_indep_succ
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ}
    {a b c x : ℝ} (hc : 0 < c) (hca : c < a) (hb : 0 < b) (hx : 0 < x)
    (hindep : iIndepFun (fun k : ℕ ↦ T (k + 1)) P)
    (hT : ∀ j : ℕ, 1 ≤ j → HasLaw (T j) (expMeasure x) P) :
    P.real {ω | ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ b * Real.exp (a * x) → T j ω ≤ c} ≤
      expMaxConst a b c x * Real.exp (-b * Real.exp ((a - c) * x)) := by
  have hbexp_pos : 0 < b * Real.exp (a * x) :=
    hb.trans (lt_mul_of_one_lt_right hb (Real.one_lt_exp_iff.mpr (mul_pos (hc.trans hca) hx)))
  rw [prob_forall_le_eq_one_sub_exp_pow_floor hbexp_pos.le hc hx hindep hT]
  exact one_sub_exp_pow_floor_le_expMaxConst_mul_exp a b hc hx

/-- Upper bound on the probability that `T j ≤ c` for all `1 ≤ j ≤ b * exp (a * x)` when
`0 < c < a`, `0 < b`, `0 < x`, `iIndepFun T P`, and `HasLaw (T j) (expMeasure x) P` holds for all
`j ≥ 1`. -/
theorem prob_forall_le_expMaxConst_mul_exp_of_one_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ}
    {a b c x : ℝ} (hc : 0 < c) (hca : c < a) (hb : 0 < b) (hx : 0 < x)
    (hindep : iIndepFun T P)
    (hT : ∀ j : ℕ, 1 ≤ j → HasLaw (T j) (expMeasure x) P) :
    P.real {ω | ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ b * Real.exp (a * x) → T j ω ≤ c} ≤
      expMaxConst a b c x * Real.exp (-b * Real.exp ((a - c) * x)) :=
  prob_forall_le_expMaxConst_mul_exp_of_indep_succ hc hca hb hx
    (hindep.precomp (add_left_injective 1)) hT

/-- Upper bound on the probability that `T j ≤ c` for all `1 ≤ j ≤ b * exp (a * x)` when
`0 < c < a`, `0 < b`, `0 < x`, `iIndepFun T P`, and `HasLaw (T j) (expMeasure x) P` holds for all
`j : ℕ`. -/
theorem prob_forall_le_expMaxConst_mul_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ}
    {a b c x : ℝ} (hc : 0 < c) (hca : c < a) (hb : 0 < b) (hx : 0 < x)
    (hindep : iIndepFun T P)
    (hT : ∀ j : ℕ, HasLaw (T j) (expMeasure x) P) :
    P.real {ω | ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ b * Real.exp (a * x) → T j ω ≤ c} ≤
      expMaxConst a b c x * Real.exp (-b * Real.exp ((a - c) * x)) :=
  prob_forall_le_expMaxConst_mul_exp_of_one_le hc hca hb hx hindep fun j _ ↦ hT j

/-- Canonical product-measure inhabitation: for every positive rate `x > 0`, there exist a
probability space `(Ω, P)` and an independent sequence `T : ℕ → Ω → ℝ` of `expMeasure x`-distributed
random variables. -/
theorem exists_iid_expMeasure_seq {x : ℝ} (hx : 0 < x) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (T : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun T P ∧ ∀ j : ℕ, HasLaw (T j) (expMeasure x) P := by
  let _ : IsProbabilityMeasure (expMeasure x) := isProbabilityMeasure_expMeasure hx
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi fun _ : ℕ ↦ expMeasure x,
    fun j ω ↦ ω j, inferInstance,
    iIndepFun_infinitePi (X := fun (_ : ℕ) (z : ℝ) ↦ z) fun _ ↦ measurable_id, fun j ↦ ?_⟩
  exact ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

end ExponentialMaximum

end Papers.arxiv_2312_05182
