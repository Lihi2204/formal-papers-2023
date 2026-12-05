module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Coloured and Dependent Planar Matchings of Random Bipartite Graphs",
arXiv:2301.04798 (v1), https://arxiv.org/abs/2301.04798. Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2301_04798.PlanarMatching
public import Papers.arxiv_2301_04798.SamplingBounds

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mean and Variance Estimates for Segmented Planar Matchings

Probabilistic analysis of the segmented planar matching count $X_t$ under
`uniformInjectionMeasure k n` on `Fin n ↪ Fin k`, corresponding to the subsection *Segmented
Planar Matchings* (Lemma 3.2) and the Paley--Zygmund / Chebyshev concentration steps in Section 3
of Ghurumuruhan Ganesan, *Coloured and Dependent Planar Matchings of Random Bipartite Graphs*
(`arXiv:2301.04798v1`).

## Main declarations

* `paley_zygmund_measureReal` and `paley_zygmund_one_sub_measureReal`: second-moment lower-tail
  inequality of Paley and Zygmund on probability spaces.
* `chebyshev_lower_tail_measureReal`: one-sided Chebyshev lower-tail bound.
* `segmentedHitCountRV`, `integral_segmentedHitCountRV_eq`, and
  `variance_segmentedHitCountRV_le_of_bounds`: random variable $X_t$ counting hit diagonal segment
  pairs, its exact expectation, and its pairwise-covariance variance bound.
* `segmentedHitCountRV_mean_bounds_exact` and `segmentedHitCountRV_mean_lower_bound_floor`:
  two-sided mean bounds on $\mathbb{E} X_t$ (Lemma 3.2, first display) in both exact-divisibility
  and general floor regimes, with the sharp $O(t^2 / n)$ error term.
* `variance_segmentedHitCountRV_le` and `exists_variance_segmentedHitCountRV_le`: variance upper
  bound $\mathrm{Var}(X_t) \le D (\sqrt{n} + n^2 / k)$ for $\theta_1 \sqrt{n} \le t \le \theta_2
  \sqrt{n}$ (Lemma 3.2, second display).
* `not_unconditional_32n_div_k_sq_segmentedHitCountRV_upper`: concrete counterexample at
  $(k, n, t, s) = (1000, 10, 1, 100)$ showing that Lemma 3.2's mean upper bound has error term
  $(32 t^2 / n) e^{-t^2 / n}$ rather than $(32 n / k^2) e^{-t^2 / n}$.
* `exists_nontrivial_segmentedHitCountRV_witness`: non-vacuity witness confirming that both
  `segmentedHitCountRV_mean_bounds_exact` and `variance_segmentedHitCountRV_le` apply on genuine
  small-segment and large-segment instances.

## Source correspondence

* `icrtam_234_fin.tex`, Section 3:
  - Segmented planar matching size $X_t$ (`\eqref{x_def}`, lines 298--301): `segmentedHitCountRV`.
  - Lemma 3.2 (`\label{thm_seg}`, `\eqref{mean_xt}` and `\eqref{var_xt}`, lines 303--370):
    `segmentedHitCountRV_mean_bounds_exact`, `variance_segmentedHitCountRV_le`,
    `exists_variance_segmentedHitCountRV_le`.
  - Paley--Zygmund and Chebyshev inequalities (lines 398--403): `paley_zygmund_measureReal`,
    `paley_zygmund_one_sub_measureReal`, `chebyshev_lower_tail_measureReal`.

## Formalization notes

* In `arXiv:2301.04798v1` (`icrtam_234_fin.tex`, Lemma 3.2 `\label{thm_seg}`, line 337), expanding
  $(s + t)^2 t / k^2 = (k + n)^2 t^3 / (k^2 n^2) \le 4 t^3 / n^2$ omits a factor of $t^2$,
  leading to the upper-bound error term $(32 n / k^2) e^{-t^2 / n}$ instead of
  $(32 t^2 / n) e^{-t^2 / n}$. At $(k, n, t, s) = (1000, 10, 1, 100)$, $(s + t) / k \le 1 / 8$
  holds and $\mathbb{E} X_1 = 1$, whereas $\mu_1 + \frac{32 n}{k^2} e^{-1 / 10} < 1$
  (`not_unconditional_32n_div_k_sq_segmentedHitCountRV_upper`).
-/

@[expose] public section

namespace Papers.arxiv_2301_04798

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Paley--Zygmund and Chebyshev lower-tail inequalities -/

section SecondMomentTails

/-- **Paley--Zygmund inequality**: for a nonnegative `L²` random variable `X` with positive mean
`m = ∫ ω, X ω ∂μ` on a probability space `(Ω, μ)`, and any `θ ∈ [0, 1]`,
`μ.real {ω | θ * m ≤ X ω} ≥ ((1 - θ) * m) ^ 2 / ∫ ω, X ω ^ 2 ∂μ`. -/
theorem paley_zygmund_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_lp : MemLp X 2 μ) (hm_pos : 0 < ∫ ω, X ω ∂μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * ∫ ω, X ω ∂μ) ^ 2 / (∫ ω, X ω ^ 2 ∂μ) ≤
      μ.real {ω | θ * ∫ ω', X ω' ∂μ ≤ X ω} := by
  have hpz := ProbabilityTheory.paley_zygmund_ge hX_lp (Filter.Eventually.of_forall hX_nonneg)
    hm_pos hθ0 hθ1
  simpa only [mul_pow] using hpz

/-- **Paley--Zygmund inequality in `(1 - ε)` deviation form**: for `0 < ε ≤ 1`,
`μ.real {ω | (1 - ε) * m ≤ X ω} ≥ (ε * m) ^ 2 / ∫ ω, X ω ^ 2 ∂μ`. -/
theorem paley_zygmund_one_sub_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_lp : MemLp X 2 μ) (hm_pos : 0 < ∫ ω, X ω ∂μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (ε * ∫ ω, X ω ∂μ) ^ 2 / (∫ ω, X ω ^ 2 ∂μ) ≤
      μ.real {ω | (1 - ε) * ∫ ω', X ω' ∂μ ≤ X ω} := by
  have h := paley_zygmund_measureReal hX_nonneg hX_lp hm_pos
    (θ := 1 - ε) (by linarith) (by linarith)
  simpa only [sub_sub_cancel] using h

/-- **One-sided Chebyshev lower-tail inequality**: for a `MemLp X 2 μ` random variable on a
probability space `(Ω, μ)` and any `c > 0`,
`1 - variance X μ / c ^ 2 ≤ μ.real {ω | ∫ ω', X ω' ∂μ - c ≤ X ω}`. -/
theorem chebyshev_lower_tail_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_lp : MemLp X 2 μ) {c : ℝ} (hc : 0 < c) :
    1 - variance X μ / c ^ 2 ≤ μ.real {ω | ∫ ω', X ω' ∂μ - c ≤ X ω} := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  set E : Set Ω := {ω | m - c ≤ X ω}
  have hE_meas : NullMeasurableSet E μ :=
    hX_lp.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ici
  have hcompl_sub : Eᶜ ⊆ {ω | c ≤ |X ω - m|} := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    exact le_abs.mpr (Or.inr (show c ≤ -(X ω - m) by linarith))
  have hcheb := meas_ge_le_variance_div_sq hX_lp hc
  have htail_le : μ.real Eᶜ ≤ variance X μ / c ^ 2 := by
    calc
      μ.real Eᶜ ≤ μ.real {ω | c ≤ |X ω - m|} := measureReal_mono hcompl_sub
      _ = (μ {ω | c ≤ |X ω - m|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (variance X μ / c ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance X μ / c ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg c))
  have hcompl_eq : μ.real Eᶜ = 1 - μ.real E := probReal_compl_eq_one_sub₀ hE_meas
  linarith

end SecondMomentTails

/-! ### Segmented planar matching count random variable `X_t` -/

section SegmentedHitCountRV

/-- Real-valued random variable `X_t = segmentedHitCount (subgraphOfEmbedding π) t s` on
`Fin n ↪ Fin k`, counting how many of the `min (n / t) (k / s)` diagonal segment pairs contain at
least one edge of `subgraphOfEmbedding π`. -/
noncomputable def segmentedHitCountRV (k n t s : ℕ) (π : Fin n ↪ Fin k) : ℝ :=
  (segmentedHitCount (subgraphOfEmbedding π) t s : ℝ)

theorem segmentedHitCountRV_def (k n t s : ℕ) (π : Fin n ↪ Fin k) :
    segmentedHitCountRV k n t s π = (segmentedHitCount (subgraphOfEmbedding π) t s : ℝ) := rfl

@[simp, grind =]
theorem segmentedHitCountRV_apply (k n t s : ℕ) (π : Fin n ↪ Fin k) :
    segmentedHitCountRV k n t s π = (segmentedHitCount (subgraphOfEmbedding π) t s : ℝ) := rfl

theorem segmentedHitCountRV_nonneg {k n t s : ℕ} (π : Fin n ↪ Fin k) :
    0 ≤ segmentedHitCountRV k n t s π :=
  Nat.cast_nonneg _

theorem segmentedHitCountRV_le_min {k n t s : ℕ} (π : Fin n ↪ Fin k) :
    segmentedHitCountRV k n t s π ≤ ((min (n / t) (k / s) : ℕ) : ℝ) := by
  classical
  rw [segmentedHitCountRV_apply, segmentedHitCount_def]
  calc
    ((∑ i ∈ Finset.range (min (n / t) (k / s)),
        if HasSegmentHit (subgraphOfEmbedding π) t s i then 1 else 0 : ℕ) : ℝ)
      ≤ ((∑ _i ∈ Finset.range (min (n / t) (k / s)), 1 : ℕ) : ℝ) := by
          exact_mod_cast Finset.sum_le_sum fun i _ ↦ by split_ifs <;> decide
    _ = ((min (n / t) (k / s) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma hasSegmentHit_subgraphOfEmbedding_iff_not_mem_segmentMissEvent
    {k n t s i : ℕ} (π : Fin n ↪ Fin k) :
    HasSegmentHit (subgraphOfEmbedding π) t s i ↔ π ∉ segmentMissEvent k n t s i := by
  simp only [hasSegmentHit_subgraphOfEmbedding, mem_segmentMissEvent_iff]
  push Not
  rfl

/-- Indicator-sum decomposition `X_t = ∑_{i=0}^{min(n/t, k/s) - 1} 1_{A_{i+1}}`. -/
theorem segmentedHitCountRV_eq_sum (k n t s : ℕ) (π : Fin n ↪ Fin k) :
    segmentedHitCountRV k n t s π =
      ∑ i ∈ Finset.range (min (n / t) (k / s)),
        (segmentMissEvent k n t s i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) π := by
  classical
  rw [segmentedHitCountRV_apply, segmentedHitCount_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmem : π ∈ segmentMissEvent k n t s i
  · have hnot : ¬ HasSegmentHit (subgraphOfEmbedding π) t s i :=
      fun h ↦ (hasSegmentHit_subgraphOfEmbedding_iff_not_mem_segmentMissEvent π).mp h hmem
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, Set.indicator_of_notMem (not_not.mpr hmem)]
  · have hhit : HasSegmentHit (subgraphOfEmbedding π) t s i :=
      (hasSegmentHit_subgraphOfEmbedding_iff_not_mem_segmentMissEvent π).mpr hmem
    rw [ite_eq_left_iff.mpr fun h ↦ (h hhit).elim, Set.indicator_of_mem hmem]

theorem measurable_segmentedHitCountRV (k n t s : ℕ) :
    Measurable (segmentedHitCountRV k n t s) :=
  Measurable.of_discrete

theorem memLp_segmentedHitCountRV (k n t s : ℕ) :
    MemLp (segmentedHitCountRV k n t s) 2 (uniformInjectionMeasure k n) := by
  let _ : IsFiniteMeasure (uniformInjectionMeasure k n) := by
    let _ : Finite (Fin n ↪ Fin k) := Finite.of_fintype _
    rw [uniformInjectionMeasure_def]
    infer_instance
  refine memLp_of_bounded (a := 0) (b := ((min (n / t) (k / s) : ℕ) : ℝ))
    (Filter.Eventually.of_forall fun π ↦
      ⟨segmentedHitCountRV_nonneg π, segmentedHitCountRV_le_min π⟩)
    (measurable_segmentedHitCountRV k n t s).aestronglyMeasurable 2

theorem integrable_segmentedHitCountRV (k n t s : ℕ) :
    Integrable (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) := by
  let _ : IsFiniteMeasure (uniformInjectionMeasure k n) := by
    let _ : Finite (Fin n ↪ Fin k) := Finite.of_fintype _
    rw [uniformInjectionMeasure_def]
    infer_instance
  exact (memLp_segmentedHitCountRV k n t s).integrable one_le_two

private lemma integral_indicator_one_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) (E : Set α) :
    ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real E := by
  rw [integral_indicator (Set.toFinite E).measurableSet, integral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply_univ]
  rfl

/-- **Exact expectation of `X_t`**: for `n ≤ k`,
`∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) =
  ((min (n / t) (k / s) : ℕ) : ℝ) *
    (1 - (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0))`.
-/
theorem integral_segmentedHitCountRV_eq {k n : ℕ} (hnk : n ≤ k) (t s : ℕ) :
    ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) =
      ((min (n / t) (k / s) : ℕ) : ℝ) *
        (1 - (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0)) := by
  have : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  simp_rw [segmentedHitCountRV_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (Set.toFinite _).measurableSet]
  have hterm : ∀ i ∈ Finset.range (min (n / t) (k / s)),
      ∫ π, (segmentMissEvent k n t s i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) π
          ∂(uniformInjectionMeasure k n) =
        1 - (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) := by
    intro i hi
    have hi_lt : i < min (n / t) (k / s) := Finset.mem_range.mp hi
    have hit : (i + 1) * t ≤ n :=
      (Nat.mul_le_mul_right t (Nat.succ_le_of_lt (lt_of_lt_of_le hi_lt (min_le_left _ _)))).trans
        (Nat.div_mul_le_self n t)
    have his : (i + 1) * s ≤ k :=
      (Nat.mul_le_mul_right s (Nat.succ_le_of_lt (lt_of_lt_of_le hi_lt (min_le_right _ _)))).trans
        (Nat.div_mul_le_self k s)
    rw [integral_indicator_one_finite,
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      uniformInjectionMeasure_real_segmentMissEvent_eq hit his]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Pairwise-covariance variance bound for `X_t`**: for `n ≤ k` and `m = min (n / t) (k / s)`,
`variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
  m * p₀ + m ^ 2 * (p₀₁ - p₀ ^ 2)` where `p₀ = P(A_1^c)` and `p₀₁ = P(A_1^c ∩ A_2^c)`. -/
theorem variance_segmentedHitCountRV_le_of_bounds {k n : ℕ} (hnk : n ≤ k) (t s : ℕ) :
    variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
      ((min (n / t) (k / s) : ℕ) : ℝ) *
          (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) +
        ((min (n / t) (k / s) : ℕ) : ℝ) ^ 2 *
          ((uniformInjectionMeasure k n).real
              (segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1) -
            ((uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0)) ^ 2) := by
  have : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  set m : ℕ := min (n / t) (k / s)
  let indMiss : ℕ → (Fin n ↪ Fin k) → ℝ := fun i ↦
    (segmentMissEvent k n t s i).indicator (fun _ ↦ (1 : ℝ))
  have hindMiss_lp : ∀ i, MemLp (indMiss i) 2 (uniformInjectionMeasure k n) := fun i ↦
    memLp_of_bounded (a := 0) (b := 1)
      (Filter.Eventually.of_forall fun π ↦ by
        by_cases hπ : π ∈ segmentMissEvent k n t s i <;> simp [indMiss, hπ])
      (Measurable.of_discrete).aestronglyMeasurable 2
  have hY_eq : (fun π ↦ (m : ℝ) - segmentedHitCountRV k n t s π) =
      fun π ↦ ∑ i ∈ Finset.range m, indMiss i π := by
    ext π
    rw [segmentedHitCountRV_eq_sum]
    have hsum1 : (m : ℝ) = ∑ _i ∈ Finset.range m, (1 : ℝ) := by simp
    rw [hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hπ : π ∈ segmentMissEvent k n t s i <;> simp [indMiss, hπ]
  have hvar_eq : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        cov[indMiss i, indMiss j; uniformInjectionMeasure k n] := by
    rw [← variance_const_sub (measurable_segmentedHitCountRV k n t s).aestronglyMeasurable (m : ℝ),
      hY_eq, variance_fun_sum' (fun i _ ↦ hindMiss_lp i)]
  set p₀ : ℝ := (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0)
  set p₀₁ : ℝ := (uniformInjectionMeasure k n).real
    (segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1)
  have hcov_diag : ∀ i ∈ Finset.range m,
      cov[indMiss i, indMiss i; uniformInjectionMeasure k n] = p₀ - p₀ ^ 2 := by
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hit : (i + 1) * t ≤ n :=
      (Nat.mul_le_mul_right t (Nat.succ_le_of_lt (lt_of_lt_of_le hi_lt (min_le_left _ _)))).trans
        (Nat.div_mul_le_self n t)
    have his : (i + 1) * s ≤ k :=
      (Nat.mul_le_mul_right s (Nat.succ_le_of_lt (lt_of_lt_of_le hi_lt (min_le_right _ _)))).trans
        (Nat.div_mul_le_self k s)
    rw [covariance_eq_sub (hindMiss_lp i) (hindMiss_lp i)]
    have hmul_eq : (indMiss i * indMiss i) = indMiss i := by
      ext π
      by_cases hπ : π ∈ segmentMissEvent k n t s i <;> simp [indMiss, hπ]
    have hint_eq : ∫ π, indMiss i π ∂(uniformInjectionMeasure k n) = p₀ := by
      rw [integral_indicator_one_finite,
        uniformInjectionMeasure_real_segmentMissEvent_eq hit his]
    rw [hmul_eq, hint_eq, sq]
  have hcov_off : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
      cov[indMiss i, indMiss j; uniformInjectionMeasure k n] = p₀₁ - p₀ ^ 2 := by
    intro i hi j hj hij
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hit : (i + 1) * t ≤ n :=
      (Nat.mul_le_mul_right t (Nat.succ_le_of_lt (lt_of_lt_of_le hi_lt (min_le_left _ _)))).trans
        (Nat.div_mul_le_self n t)
    have hjt : (j + 1) * t ≤ n :=
      (Nat.mul_le_mul_right t (Nat.succ_le_of_lt (lt_of_lt_of_le hj_lt (min_le_left _ _)))).trans
        (Nat.div_mul_le_self n t)
    have his : (i + 1) * s ≤ k :=
      (Nat.mul_le_mul_right s (Nat.succ_le_of_lt (lt_of_lt_of_le hi_lt (min_le_right _ _)))).trans
        (Nat.div_mul_le_self k s)
    have hjs : (j + 1) * s ≤ k :=
      (Nat.mul_le_mul_right s (Nat.succ_le_of_lt (lt_of_lt_of_le hj_lt (min_le_right _ _)))).trans
        (Nat.div_mul_le_self k s)
    rw [covariance_eq_sub (hindMiss_lp i) (hindMiss_lp j)]
    have hmul_eq : (indMiss i * indMiss j) =
        (segmentMissEvent k n t s i ∩ segmentMissEvent k n t s j).indicator (fun _ ↦ (1 : ℝ)) := by
      ext π
      by_cases hiπ : π ∈ segmentMissEvent k n t s i <;>
        by_cases hjπ : π ∈ segmentMissEvent k n t s j <;>
        simp [indMiss, hiπ, hjπ]
    have hint_i : ∫ π, indMiss i π ∂(uniformInjectionMeasure k n) = p₀ := by
      rw [integral_indicator_one_finite,
        uniformInjectionMeasure_real_segmentMissEvent_eq hit his]
    have hint_j : ∫ π, indMiss j π ∂(uniformInjectionMeasure k n) = p₀ := by
      rw [integral_indicator_one_finite,
        uniformInjectionMeasure_real_segmentMissEvent_eq hjt hjs]
    have hint_ij : ∫ π, (indMiss i * indMiss j) π ∂(uniformInjectionMeasure k n) = p₀₁ := by
      rw [hmul_eq, integral_indicator_one_finite,
        uniformInjectionMeasure_real_segmentMissEvent_inter_eq hij hit hjt his hjs]
    rw [hint_ij, hint_i, hint_j, sq]
  have hinner : ∀ i ∈ Finset.range m,
      (∑ j ∈ Finset.range m, cov[indMiss i, indMiss j; uniformInjectionMeasure k n]) ≤
        p₀ + (m : ℝ) * (p₀₁ - p₀ ^ 2) := by
    intro i hi
    have hsplit : ∑ j ∈ Finset.range m, cov[indMiss i, indMiss j; uniformInjectionMeasure k n] =
        cov[indMiss i, indMiss i; uniformInjectionMeasure k n] +
          ∑ j ∈ (Finset.range m).erase i, cov[indMiss i, indMiss j; uniformInjectionMeasure k n] :=
      (Finset.add_sum_erase _ _ hi).symm
    have hsum_erase :
        (∑ j ∈ (Finset.range m).erase i, cov[indMiss i, indMiss j; uniformInjectionMeasure k n]) =
          ((m - 1 : ℕ) : ℝ) * (p₀₁ - p₀ ^ 2) := by
      have hcongr : ∀ j ∈ (Finset.range m).erase i,
          cov[indMiss i, indMiss j; uniformInjectionMeasure k n] = p₀₁ - p₀ ^ 2 := by
        intro j hj
        obtain ⟨hne, hj_mem⟩ := Finset.mem_erase.mp hj
        exact hcov_off i hi j hj_mem hne.symm
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem hi,
        Finset.card_range, nsmul_eq_mul]
    rw [hsplit, hsum_erase, hcov_diag i hi]
    rcases eq_or_ne m 0 with hm0 | hm0
    · simp [hm0] at hi
    · have hp₀₁_nn : 0 ≤ p₀₁ := measureReal_nonneg
      have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        exact (Nat.cast_sub (R := ℝ) hm1).trans (by norm_num)
      rw [hm1_eq]
      linarith
  rw [hvar_eq]
  calc
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        cov[indMiss i, indMiss j; uniformInjectionMeasure k n]
      ≤ ∑ _i ∈ Finset.range m, (p₀ + (m : ℝ) * (p₀₁ - p₀ ^ 2)) :=
        Finset.sum_le_sum fun i hi ↦ hinner i hi
    _ = (m : ℝ) * (p₀ + (m : ℝ) * (p₀₁ - p₀ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (m : ℝ) * p₀ + (m : ℝ) ^ 2 * (p₀₁ - p₀ ^ 2) := by ring

end SegmentedHitCountRV

/-! ### Lemma 3.2: Mean and variance bounds for `X_t` -/

section Lemma32

private lemma exp_sub_one_le_exp_mul_of_le {M x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ Real.exp M * x := by
  have hx_le_ex : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hex_le_eM : Real.exp x ≤ Real.exp M := Real.exp_le_exp.mpr hxM
  have hneg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : 1 - Real.exp (-x) ≤ x := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have h2 : Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h2]
  exact mul_le_mul hex_le_eM h1 (by linarith) (Real.exp_pos M).le

/-- **Lemma 3.2(a) (`\eqref{mean_xt}`, exact divisibility `s = k * t / n` with `t ∣ n`)**:
under `1 ≤ t`, `t ∣ n`, `1 ≤ n`, `n ≤ k`, `1 ≤ s`, and `s * n = k * t`, letting
`μ_t = (n / t) * (1 - exp (-t^2 / n))`,
`μ_t - (17 / t) * exp (-t^2 / n) ≤ E[X_t] ≤ μ_t + (32 * t^2 / n) * exp (-t^2 / n)`. -/
theorem segmentedHitCountRV_mean_bounds_exact {k n t s : ℕ}
    (ht1 : 1 ≤ t) (ht_dvd : t ∣ n) (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsn : s * n = k * t) :
    ((n / t : ℕ) : ℝ) * (1 - Real.exp (-(t : ℝ) ^ 2 / (n : ℝ))) -
        (17 / (t : ℝ)) * Real.exp (-(t : ℝ) ^ 2 / (n : ℝ)) ≤
      ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) ∧
    ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) ≤
      ((n / t : ℕ) : ℝ) * (1 - Real.exp (-(t : ℝ) ^ 2 / (n : ℝ))) +
        (32 * (t : ℝ) ^ 2 / (n : ℝ)) * Real.exp (-(t : ℝ) ^ 2 / (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := ht_dvd
  have hm_pos_nat : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp at hn1
  have hn_pos_nat : 1 ≤ t * m := hn1
  have hk_pos_nat : 1 ≤ k := hn_pos_nat.trans hnk
  have htn : t ≤ t * m := Nat.le_mul_of_pos_right t hm_pos_nat
  have hsk : s ≤ k := by
    have hmul : s * (t * m) ≤ k * (t * m) := hsn ▸ Nat.mul_le_mul_left k htn
    exact Nat.le_of_mul_le_mul_right hmul hn_pos_nat
  have hks_eq : k / s = m := by
    have hkt_eq : k * t = (s * m) * t := by
      calc
        k * t = s * (t * m) := hsn.symm
        _ = (s * m) * t := by ring
    have hk_eq : k = s * m := Nat.eq_of_mul_eq_mul_right ht1 hkt_eq
    rw [hk_eq, Nat.mul_div_cancel_left m hs1]
  have hnt_eq : (t * m) / t = m := Nat.mul_div_cancel_left m ht1
  have hmin_eq : min ((t * m) / t) (k / s) = m := by rw [hnt_eq, hks_eq, min_self]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hn_pos : (0 : ℝ) < (t * m : ℕ) := Nat.cast_pos.mpr hn_pos_nat
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hst_eq : ((s : ℝ) * t) / (k : ℝ) = (t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ) := by
    have hsn_real : (s : ℝ) * ((t * m : ℕ) : ℝ) = (k : ℝ) * t := by exact_mod_cast hsn
    field_simp [hk_pos.ne', hn_pos.ne']
    nlinarith
  have hst_prod_le : ((s : ℝ) + t) * ((t * m : ℕ) : ℝ) ≤ 2 * (k : ℝ) * t := by
    have hsn_real : (s : ℝ) * ((t * m : ℕ) : ℝ) = (k : ℝ) * t := by exact_mod_cast hsn
    have hnk_real : ((t * m : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
    nlinarith
  have hrem_lb : 8 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2 ≤
      32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2 := by
    have hsq : (((s : ℝ) + t) * ((t * m : ℕ) : ℝ)) ^ 2 ≤ (2 * (k : ℝ) * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hst_prod_le 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (sq_pos_of_pos hn_pos)]
    have hid : 8 * ((s + t : ℝ) ^ 2 * t) * ((t * m : ℕ) : ℝ) ^ 2 =
        8 * (((s : ℝ) + t) * ((t * m : ℕ) : ℝ)) ^ 2 * t := by ring
    have hrhs : 32 * (t : ℝ) ^ 3 * (k : ℝ) ^ 2 = 8 * (2 * (k : ℝ) * t) ^ 2 * t := by ring
    rw [hid, hrhs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) ht_pos.le
  have hp₀_ub : (uniformInjectionMeasure k (t * m)).real (segmentMissEvent k (t * m) t s 0) ≤
      Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) := by
    calc
      (uniformInjectionMeasure k (t * m)).real (segmentMissEvent k (t * m) t s 0)
        ≤ Real.exp (-(s * t : ℝ) / (k : ℝ)) :=
          uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp htn hnk hsk hk_pos_nat
      _ = Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) := by
          rw [neg_div, hst_eq, ← neg_div]
  have hp₀_lb :
      Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
          (1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2) ≤
        (uniformInjectionMeasure k (t * m)).real (segmentMissEvent k (t * m) t s 0) := by
    by_cases hrem_ge : 1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2 ≤ 0
    · have hmul_nonpos : Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
          (1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hrem_ge
      exact hmul_nonpos.trans measureReal_nonneg
    · have hrem_pos : 0 < 1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2 := not_le.mp hrem_ge
      have h32_lt : 32 * (t : ℝ) ^ 3 < ((t * m : ℕ) : ℝ) ^ 2 := by
        rwa [sub_pos, div_lt_one (sq_pos_of_pos hn_pos)] at hrem_pos
      rcases eq_or_lt_of_le ht1 with rfl | ht2
      · have hm_eq : ((1 * m : ℕ) : ℝ) = (m : ℝ) := by simp
        have hm_pos : (0 : ℝ) < m := by simpa only [hm_eq] using hn_pos
        rw [hm_eq] at h32_lt hrem_pos ⊢
        simp only [Nat.cast_one, one_pow, mul_one] at h32_lt hrem_pos ⊢
        have hm_gt5 : (5 : ℝ) < m := by nlinarith
        have hk_eq_sm : k = s * m := by simpa using hsn.symm
        have hp₀_eq : (uniformInjectionMeasure k (1 * m)).real
            (segmentMissEvent k (1 * m) 1 s 0) = 1 - 1 / (m : ℝ) := by
          rw [uniformInjectionMeasure_real_segmentMissEvent_zero htn hnk hsk, hk_eq_sm]
          have hssm : s ≤ s * m := Nat.le_mul_of_pos_right s hm_pos_nat
          simp only [Nat.descFactorial_one, Nat.cast_sub hssm, Nat.cast_mul]
          have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
          field_simp [hs_pos.ne', hm_pos.ne']
        have hexp_le : Real.exp (-1 / (m : ℝ)) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (m : ℝ))]
          have h1_eq : 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by
            field_simp [hm_pos.ne']
          have hpos_m1 : 0 < ((m : ℝ) + 1) / (m : ℝ) := by positivity
          rw [show (-1 : ℝ) / (m : ℝ) = -(1 / (m : ℝ)) by ring, Real.exp_neg, ← one_div]
          have hle := one_div_le_one_div_of_le hpos_m1 (h1_eq ▸ h1)
          simpa only [one_div_div] using hle
        have hpoly : ((m : ℝ) / ((m : ℝ) + 1)) * (1 - 32 / (m : ℝ) ^ 2) ≤
            1 - 1 / (m : ℝ) := by
          have hle1 : 1 - 32 / (m : ℝ) ^ 2 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
            have : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 32 / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
            linarith
          have heq1 : ((m : ℝ) / ((m : ℝ) + 1)) * (1 - 1 / (m : ℝ) ^ 2) = 1 - 1 / (m : ℝ) := by
            field_simp [hm_pos.ne']
            ring
          calc
            ((m : ℝ) / ((m : ℝ) + 1)) * (1 - 32 / (m : ℝ) ^ 2)
              ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (1 - 1 / (m : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = 1 - 1 / (m : ℝ) := heq1
        rw [hp₀_eq]
        calc
          Real.exp (-1 / (m : ℝ)) * (1 - 32 / (m : ℝ) ^ 2)
            ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (1 - 32 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hexp_le hrem_pos.le
          _ ≤ 1 - 1 / (m : ℝ) := hpoly
      · have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
        have h8t_lt : 8 * (t : ℝ) < ((t * m : ℕ) : ℝ) := by nlinarith
        have hstk_quarter : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 4 := by
          rw [div_le_iff₀ hk_pos]
          have hst_2kt : ((s : ℝ) + t) * ((t * m : ℕ) : ℝ) ≤
              (1 / 4 * (k : ℝ)) * ((t * m : ℕ) : ℝ) := by nlinarith
          exact le_of_mul_le_mul_right hst_2kt hn_pos
        have hpa_low := exp_le_uniformInjectionMeasure_real_segmentMissEvent_zero_of_le_quarter
          ht1 htn hnk hs1 hsk hstk_quarter
        have hlin : 1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2 ≤
            Real.exp (-(32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2)) := by
          have h := Real.add_one_le_exp (-(32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2))
          linarith
        calc
          Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
              (1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2)
            ≤ Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
                Real.exp (-(32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
          _ ≤ Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
                Real.exp (-(8 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hrem_lb))
                (Real.exp_pos _).le
          _ = Real.exp (-(s * t : ℝ) / (k : ℝ) - 8 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) := by
              rw [← Real.exp_add]
              congr 1
              have h1 : -(s * t : ℝ) / (k : ℝ) = -(((s : ℝ) * t) / (k : ℝ)) := by ring
              rw [h1, hst_eq]
              ring
          _ ≤ (uniformInjectionMeasure k (t * m)).real (segmentMissEvent k (t * m) t s 0) :=
              hpa_low
  rw [integral_segmentedHitCountRV_eq hnk t s, hmin_eq, hnt_eq]
  have hm_eq_div : (m : ℝ) = ((t * m : ℕ) : ℝ) / (t : ℝ) := by
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ ht_pos.ne']
  constructor
  · have hstep : (m : ℝ) * (1 - Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ))) ≤
        (m : ℝ) * (1 - (uniformInjectionMeasure k (t * m)).real
          (segmentMissEvent k (t * m) t s 0)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    have hrem_nn : 0 ≤ (17 / (t : ℝ)) * Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) := by
      positivity
    linarith
  · have hstep : (m : ℝ) * (1 - (uniformInjectionMeasure k (t * m)).real
        (segmentMissEvent k (t * m) t s 0)) ≤
        (m : ℝ) * (1 - Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
          (1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    have halg : (m : ℝ) * (1 - Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
        (1 - 32 * (t : ℝ) ^ 3 / ((t * m : ℕ) : ℝ) ^ 2)) =
        (m : ℝ) * (1 - Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ))) +
          (32 * (t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) *
            Real.exp (-(t : ℝ) ^ 2 / ((t * m : ℕ) : ℝ)) := by
      rw [hm_eq_div]
      field_simp [ht_pos.ne', hn_pos.ne']
      ring
    linarith

/-- **General floor-regime expectation lower bound for `X_t`**: without assuming `t ∣ n` or
`n ∣ k`, for any `1 ≤ t ≤ n ≤ k` and `s = (k * t) / n`,
`((n / t : ℕ) : ℝ) * (1 - exp (-(s * t : ℝ) / k + 4 * ((s + t : ℝ) ^ 2 * t) / k ^ 2)) ≤
  ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n)`. -/
theorem segmentedHitCountRV_mean_lower_bound_floor {k n t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hnk : n ≤ k) :
    let s : ℕ := (k * t) / n
    ((n / t : ℕ) : ℝ) *
        (1 - Real.exp (-((s : ℝ) * t) / (k : ℝ) +
          4 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2)) ≤
      ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
  intro s
  have hn1 : 1 ≤ n := ht1.trans htn
  have hk1 : 1 ≤ k := hn1.trans hnk
  have hsn_le : s * n ≤ k * t := Nat.div_mul_le_self (k * t) n
  have hsk : s ≤ k := by
    have : s * n ≤ k * n := hsn_le.trans (Nat.mul_le_mul_left k htn)
    exact Nat.le_of_mul_le_mul_right this hn1
  have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le hn1).mpr (by nlinarith)
  have hnt_le_ks : n / t ≤ k / s := by
    rw [Nat.le_div_iff_mul_le hs1]
    have h2 : s * (n / t) * t ≤ s * n := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left s (Nat.div_mul_le_self n t)
    have h3 : (n / t) * s * t ≤ k * t := by nlinarith
    exact Nat.le_of_mul_le_mul_right h3 ht1
  have hp_ub := uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp_add htn hnk hsk hk1
  rw [integral_segmentedHitCountRV_eq hnk t s, Nat.min_eq_left hnt_le_ks]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have heq : Real.exp (-(s * t : ℝ) / (k : ℝ) + 4 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) =
      Real.exp (-((s : ℝ) * t) / (k : ℝ) + 4 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) := by
    congr 1
  exact sub_le_sub_left (heq ▸ hp_ub) 1

private theorem variance_segmentedHitCountRV_le_of_small_segment {k n t s : ℕ} {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁)
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) (hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8)
    (ht_lo : θ₁ * Real.sqrt n ≤ (t : ℝ)) (ht_hi : (t : ℝ) ≤ θ₂ * Real.sqrt n) :
    variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
      max (1 / θ₁) (5 * Real.exp (5 * θ₂ ^ 2)) * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ)) := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hn1 : 1 ≤ n := ht1.trans htn
  have hk1 : 1 ≤ k := hn1.trans hnk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set D : ℝ := max (1 / θ₁) (5 * Real.exp (5 * θ₂ ^ 2))
  have hD1 : 1 / θ₁ ≤ D := le_max_left _ _
  have hD2 : 5 * Real.exp (5 * θ₂ ^ 2) ≤ D := le_max_right _ _
  have hvar := variance_segmentedHitCountRV_le_of_bounds hnk t s
  set m : ℕ := min (n / t) (k / s)
  set p₀ : ℝ := (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0)
  set p₀₁ : ℝ := (uniformInjectionMeasure k n).real
    (segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1)
  have hp₀_nn : 0 ≤ p₀ := measureReal_nonneg
  have hp₀_le1 : p₀ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  by_cases hm2 : 2 ≤ m
  · have h2t : 2 * t ≤ n :=
      (Nat.mul_le_mul_right t (hm2.trans (min_le_left _ _))).trans (Nat.div_mul_le_self n t)
    have h2s : 2 * s ≤ k :=
      (Nat.mul_le_mul_right s (hm2.trans (min_le_right _ _))).trans (Nat.div_mul_le_self k s)
    have hp₁_eq : (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 1) = p₀ :=
      uniformInjectionMeasure_real_segmentMissEvent_eq h2t h2s
    have hm_le_nt : (m : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
      have h1 : m ≤ n / t := min_le_left _ _
      have h2 : (m * t : ℕ) ≤ n := (Nat.mul_le_mul_right t h1).trans (Nat.div_mul_le_self n t)
      have h3 : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      exact (le_div_iff₀ ht_pos).mpr h3
    have hpa2 := uniformInjectionMeasure_real_segmentMissEvent_zero_inter_one_le
      ht1 htn hnk hs1 hsk hstk
    have hcov_ub : p₀₁ - p₀ ^ 2 ≤ 5 * Real.exp (5 * θ₂ ^ 2) * ((t : ℝ) ^ 2 / (k : ℝ)) := by
      have hpa2' : p₀₁ ≤ p₀ * p₀ * Real.exp (5 * (t : ℝ) ^ 2 / (k : ℝ)) := by
        simpa only [p₀₁, p₀, hp₁_eq] using hpa2
      have hdiff : p₀₁ - p₀ ^ 2 ≤ p₀ ^ 2 * (Real.exp (5 * (t : ℝ) ^ 2 / (k : ℝ)) - 1) := by
        have hmul : p₀ * p₀ = p₀ ^ 2 := (sq p₀).symm
        nlinarith
      have hx_nn : 0 ≤ 5 * (t : ℝ) ^ 2 / (k : ℝ) := by positivity
      have hx_le : 5 * (t : ℝ) ^ 2 / (k : ℝ) ≤ 5 * θ₂ ^ 2 := by
        have htsq : (t : ℝ) ^ 2 ≤ θ₂ ^ 2 * (n : ℝ) := by
          calc
            (t : ℝ) ^ 2 ≤ (θ₂ * Real.sqrt n) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_hi 2
            _ = θ₂ ^ 2 * (Real.sqrt n) ^ 2 := by ring
            _ = θ₂ ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
        have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
        rw [div_le_iff₀ hk_pos]
        nlinarith [sq_nonneg θ₂]
      have hexp_diff := exp_sub_one_le_exp_mul_of_le hx_nn hx_le
      have hp₀_sq_le1 : p₀ ^ 2 ≤ 1 := by nlinarith
      calc
        p₀₁ - p₀ ^ 2 ≤ p₀ ^ 2 * (Real.exp (5 * (t : ℝ) ^ 2 / (k : ℝ)) - 1) := hdiff
        _ ≤ 1 * (Real.exp (5 * θ₂ ^ 2) * (5 * (t : ℝ) ^ 2 / (k : ℝ))) :=
            mul_le_mul hp₀_sq_le1 hexp_diff (sub_nonneg.mpr (Real.one_le_exp hx_nn)) zero_le_one
        _ = 5 * Real.exp (5 * θ₂ ^ 2) * ((t : ℝ) ^ 2 / (k : ℝ)) := by ring
    have hterm1 : (m : ℝ) * p₀ ≤ (1 / θ₁) * Real.sqrt n := by
      have hm_le_sqrt : (m : ℝ) ≤ (1 / θ₁) * Real.sqrt n := by
        calc
          (m : ℝ) ≤ (n : ℝ) / (t : ℝ) := hm_le_nt
          _ ≤ (n : ℝ) / (θ₁ * Real.sqrt n) :=
              div_le_div_of_nonneg_left hn_pos.le (mul_pos hθ₁ hsqrt_pos) ht_lo
          _ = (1 / θ₁) * Real.sqrt n := by
              rw [div_eq_iff (mul_ne_zero hθ₁.ne' hsqrt_pos.ne')]
              have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
              have hmul : (1 / θ₁) * Real.sqrt n * (θ₁ * Real.sqrt n) =
                  ((1 / θ₁) * θ₁) * (Real.sqrt n * Real.sqrt n) := by ring
              rw [hmul, one_div_mul_cancel hθ₁.ne', one_mul, hsq]
      calc
        (m : ℝ) * p₀ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hp₀_le1 (Nat.cast_nonneg m)
        _ = (m : ℝ) := mul_one _
        _ ≤ (1 / θ₁) * Real.sqrt n := hm_le_sqrt
    have hterm2 : (m : ℝ) ^ 2 * (p₀₁ - p₀ ^ 2) ≤
        5 * Real.exp (5 * θ₂ ^ 2) * ((n : ℝ) ^ 2 / (k : ℝ)) := by
      have hmsq : (m : ℝ) ^ 2 * ((t : ℝ) ^ 2 / (k : ℝ)) ≤ (n : ℝ) ^ 2 / (k : ℝ) := by
        have hmt : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := (le_div_iff₀ ht_pos).mp hm_le_nt
        have hmtsq : ((m : ℝ) * (t : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmt 2
        have halg : (m : ℝ) ^ 2 * ((t : ℝ) ^ 2 / (k : ℝ)) =
            ((m : ℝ) * (t : ℝ)) ^ 2 / (k : ℝ) := by ring
        rw [halg]
        exact div_le_div_of_nonneg_right hmtsq hk_pos.le
      calc
        (m : ℝ) ^ 2 * (p₀₁ - p₀ ^ 2)
          ≤ (m : ℝ) ^ 2 * (5 * Real.exp (5 * θ₂ ^ 2) * ((t : ℝ) ^ 2 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hcov_ub (sq_nonneg _)
        _ = 5 * Real.exp (5 * θ₂ ^ 2) * ((m : ℝ) ^ 2 * ((t : ℝ) ^ 2 / (k : ℝ))) := by ring
        _ ≤ 5 * Real.exp (5 * θ₂ ^ 2) * ((n : ℝ) ^ 2 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hmsq (by positivity)
    calc
      variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n)
        ≤ (m : ℝ) * p₀ + (m : ℝ) ^ 2 * (p₀₁ - p₀ ^ 2) := hvar
      _ ≤ (1 / θ₁) * Real.sqrt n + 5 * Real.exp (5 * θ₂ ^ 2) * ((n : ℝ) ^ 2 / (k : ℝ)) :=
          add_le_add hterm1 hterm2
      _ ≤ D * Real.sqrt n + D * ((n : ℝ) ^ 2 / (k : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hD1 hsqrt_pos.le)
            (mul_le_mul_of_nonneg_right hD2 (by positivity))
      _ = D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ)) := by ring
  · have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm_le1 : (m : ℝ) ≤ 1 := by
      have : m ≤ 1 := by omega
      exact_mod_cast this
    have hp₀₁_le : p₀₁ ≤ p₀ := measureReal_mono Set.inter_subset_left
    have hD_ge5 : (5 : ℝ) ≤ D := by
      have : (1 : ℝ) ≤ Real.exp (5 * θ₂ ^ 2) := Real.one_le_exp (by positivity)
      linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn1)
    have hm_sq_le : (m : ℝ) ^ 2 ≤ (m : ℝ) := by nlinarith
    have hp_diff : p₀₁ - p₀ ^ 2 ≤ 1 - p₀ := by nlinarith
    have hsmall : (m : ℝ) * p₀ + (m : ℝ) ^ 2 * (p₀₁ - p₀ ^ 2) ≤ 1 := by
      have h1 : (m : ℝ) ^ 2 * (p₀₁ - p₀ ^ 2) ≤ (m : ℝ) * (1 - p₀) := by
        by_cases hp_neg : p₀₁ - p₀ ^ 2 ≤ 0
        · nlinarith
        · exact mul_le_mul hm_sq_le hp_diff (not_le.mp hp_neg).le hm_nn
      linarith [show (m : ℝ) * p₀ + (m : ℝ) * (1 - p₀) = (m : ℝ) by ring]
    calc
      variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n)
        ≤ (m : ℝ) * p₀ + (m : ℝ) ^ 2 * (p₀₁ - p₀ ^ 2) := hvar
      _ ≤ 1 := hsmall
      _ ≤ D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 / (k : ℝ) by positivity]

/-- **Lemma 3.2(b) (`\eqref{var_xt}`)**: if `θ₁ * √n ≤ t ≤ θ₂ * √n` for `0 < θ₁` and
`1 ≤ t ≤ n ≤ k`, `1 ≤ s`, `s * n ≤ k * t`, then
`variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
  max (max (1 / θ₁) (5 * exp (5 * θ₂ ^ 2))) (16 * θ₂ / θ₁ ^ 2) * (√n + n ^ 2 / k)`. -/
theorem variance_segmentedHitCountRV_le {k n t s : ℕ} {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁)
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsn_le : s * n ≤ k * t)
    (ht_lo : θ₁ * Real.sqrt n ≤ (t : ℝ)) (ht_hi : (t : ℝ) ≤ θ₂ * Real.sqrt n) :
    variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
      max (max (1 / θ₁) (5 * Real.exp (5 * θ₂ ^ 2))) (16 * θ₂ / θ₁ ^ 2) *
        (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ)) := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hn1 : 1 ≤ n := ht1.trans htn
  have hk1 : 1 ≤ k := hn1.trans hnk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsk : s ≤ k := by
    have hmul : s * n ≤ k * n := hsn_le.trans (Nat.mul_le_mul_left k htn)
    exact Nat.le_of_mul_le_mul_right hmul hn1
  have hθ₂ : 0 < θ₂ := by
    by_contra hle
    have hnonpos : θ₂ * Real.sqrt n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hsqrt_pos.le
    linarith
  set D : ℝ := max (max (1 / θ₁) (5 * Real.exp (5 * θ₂ ^ 2))) (16 * θ₂ / θ₁ ^ 2)
  have hD_nonneg : 0 ≤ D := le_trans (by positivity) (le_max_right _ _)
  by_cases hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8
  · have hsmall := variance_segmentedHitCountRV_le_of_small_segment hθ₁ ht1 htn hnk hs1 hsk hstk
      ht_lo ht_hi
    have hsum_nn : 0 ≤ Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ) := by positivity
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn)
  · have hstk_gt : (1 / 8 : ℝ) < ((s + t : ℝ) / (k : ℝ)) := not_le.mp hstk
    have hsqrt_lt : Real.sqrt n < 16 * θ₂ := by
      have hsn_real : (s : ℝ) * (n : ℝ) ≤ (k : ℝ) * (t : ℝ) := by exact_mod_cast hsn_le
      have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
      have hst_2kt : ((s : ℝ) + t) * (n : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) := by nlinarith
      have hkn_lt : (k : ℝ) * (n : ℝ) < 8 * ((s : ℝ) + t) * (n : ℝ) := by
        have hk_lt : (k : ℝ) < 8 * ((s : ℝ) + t) := by
          have hmul : (1 / 8 : ℝ) * (k : ℝ) < (s : ℝ) + t := (lt_div_iff₀ hk_pos).mp hstk_gt
          linarith
        exact mul_lt_mul_of_pos_right hk_lt hn_pos
      have hnt_lt : (n : ℝ) < 16 * (t : ℝ) := by
        have hkn_lt2 : (k : ℝ) * (n : ℝ) < (k : ℝ) * (16 * (t : ℝ)) := by linarith
        exact lt_of_mul_lt_mul_left hkn_lt2 hk_pos.le
      have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    have hX_bnd : ∀ π, ‖segmentedHitCountRV k n t s π‖ ≤ (1 / θ₁) * Real.sqrt n := fun π ↦ by
      rw [Real.norm_of_nonneg (segmentedHitCountRV_nonneg π)]
      have h1 := segmentedHitCountRV_le_min (k := k) (n := n) (t := t) (s := s) π
      have h2 : ((min (n / t) (k / s) : ℕ) : ℝ) ≤ (n / t : ℕ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      have h3 : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos]
        exact_mod_cast Nat.div_mul_le_self n t
      have h4 : (n : ℝ) / (t : ℝ) ≤ (1 / θ₁) * Real.sqrt n := by
        calc
          (n : ℝ) / (t : ℝ) ≤ (n : ℝ) / (θ₁ * Real.sqrt n) :=
              div_le_div_of_nonneg_left hn_pos.le (mul_pos hθ₁ hsqrt_pos) ht_lo
          _ = (1 / θ₁) * Real.sqrt n := by
              rw [div_eq_iff (mul_ne_zero hθ₁.ne' hsqrt_pos.ne')]
              have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
              have hmul : (1 / θ₁) * Real.sqrt n * (θ₁ * Real.sqrt n) =
                  ((1 / θ₁) * θ₁) * (Real.sqrt n * Real.sqrt n) := by ring
              rw [hmul, one_div_mul_cancel hθ₁.ne', one_mul, hsq]
      linarith
    have hvar_le_sq : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
        ((1 / θ₁) * Real.sqrt n) ^ 2 := by
      have hlp := memLp_segmentedHitCountRV k n t s
      have hvar_sub : variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
          ∫ π, segmentedHitCountRV k n t s π ^ 2 ∂(uniformInjectionMeasure k n) := by
        rw [variance_eq_sub hlp]
        dsimp only [Pi.pow_apply]
        linarith [sq_nonneg (∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n))]
      have hpt_sq : ∀ π, segmentedHitCountRV k n t s π ^ 2 ≤ ((1 / θ₁) * Real.sqrt n) ^ 2 :=
        fun π ↦ by
          have hnorm := hX_bnd π
          rw [Real.norm_of_nonneg (segmentedHitCountRV_nonneg π)] at hnorm
          exact pow_le_pow_left₀ (segmentedHitCountRV_nonneg π) hnorm 2
      calc
        variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n)
          ≤ ∫ π, segmentedHitCountRV k n t s π ^ 2 ∂(uniformInjectionMeasure k n) := hvar_sub
        _ ≤ ∫ _π, ((1 / θ₁) * Real.sqrt n) ^ 2 ∂(uniformInjectionMeasure k n) :=
            integral_mono hlp.integrable_sq (integrable_const _) hpt_sq
        _ = ((1 / θ₁) * Real.sqrt n) ^ 2 := by simp
    have hsq_le : ((1 / θ₁) * Real.sqrt n) ^ 2 ≤ (16 * θ₂ / θ₁ ^ 2) * Real.sqrt n := by
      have hid1 : ((1 / θ₁) * Real.sqrt n) ^ 2 = (Real.sqrt n / θ₁ ^ 2) * Real.sqrt n := by ring
      have hmul : (Real.sqrt n / θ₁ ^ 2) * Real.sqrt n ≤ (16 * θ₂ / θ₁ ^ 2) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_lt.le (sq_nonneg θ₁))
          hsqrt_pos.le
      linarith
    have hD_term : (16 * θ₂ / θ₁ ^ 2) * Real.sqrt n ≤
        D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ)) := by
      have h1 : (16 * θ₂ / θ₁ ^ 2) * Real.sqrt n ≤ D * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hsqrt_pos.le
      have h2 : 0 ≤ D * ((n : ℝ) ^ 2 / (k : ℝ)) := by positivity
      linarith
    exact (hvar_le_sq.trans hsq_le).trans hD_term

/-- **Lemma 3.2(b) (`\eqref{var_xt}`, existential constant form)**: for any `0 < θ₁` and `0 < θ₂`,
there exists `D > 0` such that for all `1 ≤ t ≤ n ≤ k`, `1 ≤ s` with `s * n ≤ k * t` and
`θ₁ * √n ≤ t ≤ θ₂ * √n`, `Var(X_t) ≤ D * (√n + n^2 / k)`. -/
theorem exists_variance_segmentedHitCountRV_le {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ D > 0, ∀ {k n t s : ℕ}, 1 ≤ t → t ≤ n → n ≤ k → 1 ≤ s → s * n ≤ k * t →
      θ₁ * Real.sqrt n ≤ (t : ℝ) → (t : ℝ) ≤ θ₂ * Real.sqrt n →
      variance (segmentedHitCountRV k n t s) (uniformInjectionMeasure k n) ≤
        D * (Real.sqrt n + (n : ℝ) ^ 2 / (k : ℝ)) := by
  refine ⟨max (max (1 / θ₁) (5 * Real.exp (5 * θ₂ ^ 2))) (16 * θ₂ / θ₁ ^ 2), ?_,
    fun ht1 htn hnk hs1 hsn_le ht_lo ht_hi ↦
      variance_segmentedHitCountRV_le hθ₁ ht1 htn hnk hs1 hsn_le ht_lo ht_hi⟩
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- **Counterexample to the literal `32 * n / k^2` upper-bound error term in Lemma 3.2
(`\eqref{mean_xt}`)**: even under `(s + t) / k ≤ 1 / 8`, at `(k, n, t, s) = (1000, 10, 1, 100)`,
`E[X_1] = 1`, whereas `μ_1 + (32 * n / k^2) * exp (-1 / 10) < 1`. -/
theorem not_unconditional_32n_div_k_sq_segmentedHitCountRV_upper :
    ∃ k n t s : ℕ, 1 ≤ t ∧ t ∣ n ∧ n ≤ k ∧ 1 ≤ s ∧ s * n = k * t ∧
      ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8 ∧
      ((n / t : ℕ) : ℝ) * (1 - Real.exp (-(t : ℝ) ^ 2 / (n : ℝ))) +
        (32 * (n : ℝ) / (k : ℝ) ^ 2) * Real.exp (-(t : ℝ) ^ 2 / (n : ℝ)) <
      ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
  refine ⟨1000, 10, 1, 100, le_rfl, one_dvd 10, by decide, by decide, rfl, by norm_num, ?_⟩
  let _ : IsProbabilityMeasure (uniformInjectionMeasure 1000 10) :=
    isProbabilityMeasure_uniformInjectionMeasure (by decide)
  have hmiss :
      (uniformInjectionMeasure 1000 10).real (segmentMissEvent 1000 10 1 100 0) = 9 / 10 := by
    rw [uniformInjectionMeasure_real_segmentMissEvent_zero (by decide) (by decide) (by decide)]
    simp [Nat.descFactorial_succ]
    norm_num
  have hint_eq :
      ∫ π, segmentedHitCountRV 1000 10 1 100 π ∂(uniformInjectionMeasure 1000 10) = 1 := by
    rw [integral_segmentedHitCountRV_eq (by decide) 1 100, hmiss]
    norm_num
  rw [hint_eq]
  have hexp_gt : (904 / 1000 : ℝ) < Real.exp (-(1 : ℝ) / 10) := by
    have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    rw [abs_sub_le_iff] at hb
    norm_num at hb
    have hdiv : (1 : ℝ) / (995 / 900 : ℝ) < (1 : ℝ) / Real.exp (1 / 10 : ℝ) :=
      one_div_lt_one_div_of_lt (Real.exp_pos _) (lt_of_le_of_lt hb.1 (by norm_num))
    rw [show -(1 : ℝ) / 10 = -(1 / 10 : ℝ) by ring, Real.exp_neg, ← one_div]
    linarith
  have hcast : ((10 / 1 : ℕ) : ℝ) = 10 := by norm_num
  rw [hcast]
  norm_num
  linarith

/-- **Non-vacuity witness for Lemma 3.2**: both `segmentedHitCountRV_mean_bounds_exact` and
`variance_segmentedHitCountRV_le` are inhabited on genuine small-segment `(64, 16, 4, 16)` and
large-segment `(40, 40, 40, 40)` instances. -/
theorem exists_nontrivial_segmentedHitCountRV_witness :
    ∃ (k₁ n₁ t₁ s₁ k₂ n₂ t₂ s₂ : ℕ),
      (1 ≤ t₁ ∧ t₁ ∣ n₁ ∧ 1 ≤ n₁ ∧ n₁ ≤ k₁ ∧ 1 ≤ s₁ ∧ s₁ * n₁ = k₁ * t₁ ∧
        (1 : ℝ) * Real.sqrt n₁ ≤ (t₁ : ℝ) ∧ (t₁ : ℝ) ≤ (1 : ℝ) * Real.sqrt n₁) ∧
      (1 ≤ t₂ ∧ t₂ ∣ n₂ ∧ 1 ≤ n₂ ∧ n₂ ≤ k₂ ∧ 1 ≤ s₂ ∧ s₂ * n₂ = k₂ * t₂ ∧
        (1 : ℝ) * Real.sqrt n₂ ≤ (t₂ : ℝ) ∧ (t₂ : ℝ) ≤ Real.sqrt 40 * Real.sqrt n₂ ∧
        (1 / 8 : ℝ) < ((s₂ + t₂ : ℝ) / (k₂ : ℝ))) := by
  refine ⟨64, 16, 4, 16, 40, 40, 40, 40, ?_, ?_⟩
  · have hsq16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨by decide, ⟨4, rfl⟩, by decide, by decide, by decide, rfl, ?_, ?_⟩ <;>
    · norm_num [hsq16]
  · refine ⟨by decide, dvd_rfl, by decide, le_rfl, by decide, rfl, ?_, ?_, by norm_num⟩
    · have hle : Real.sqrt (40 : ℝ) ≤ 40 := by
        calc
          Real.sqrt (40 : ℝ) ≤ Real.sqrt (40 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 40 := Real.sqrt_sq (by norm_num)
      norm_num [hle]
    · have hsq40 : Real.sqrt 40 * Real.sqrt (40 : ℝ) = 40 :=
        Real.mul_self_sqrt (by norm_num)
      norm_num [hsq40]

end Lemma32

end Papers.arxiv_2301_04798
