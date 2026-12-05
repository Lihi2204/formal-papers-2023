module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Gonz\'alez-De La Fuente, Alicia
   Nieto-Reyes, Pedro Ter\'an, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import PaperLib.Probability.Distributions.UniformSphere
public import Papers.arxiv_2310_13478.FuzzyData

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# The $\rho_r$ Metric on Compact Convex Fuzzy Sets

This module formalizes Section 2.2 (Eq. (1)) and Lemma 5.4 of Luis González-De La Fuente, Alicia
Nieto-Reyes, and Pedro Terán (*Statistical depth and support medians for fuzzy data*,
`arXiv:2310.13478v1`, 2023-10-20):

- **Product reference measure (`rhoMeasure`)**: the product of the normalized unit-sphere
  measure `TauCeti.Probability.uniformSphereMeasure E` on `Metric.sphere (0 : E) 1` and Lebesgue
  measure restricted to `Set.Icc (0 : ℝ) 1`, via `MeasureTheory.integral_subtype_comap`.
- **Joint measurability (`measurable_supportFun_pair`)** and $L^r$ integrability of
  support-function differences (`integrable_abs_supportFun_sub_rpow`).
- **The $\rho_r$ metric (`FuzzyConvexBody.rhoMetric`)** on `FuzzyConvexBody E` for
  $r \in [1, \infty)$, including nonnegativity, symmetry, the triangle inequality
  (`FuzzyConvexBody.rhoMetric_triangle`), positive-measure support separation
  (`FuzzyConvexBody.measure_supportFun_ne_pos`, Lemma 5.4),
  metric definiteness (`FuzzyConvexBody.rhoMetric_eq_zero_iff`), and the 1D endpoint
  formula (`FuzzyConvexBody.rhoMetric_one_real_eq`).

## Main declarations

- `rhoMeasure`, `integral_comap_Icc_eq_setIntegral`: underlying product measure
  $\mathcal{V}_p \otimes \nu$ on $\mathbb{S}^{p-1} \times [0, 1]$.
- `measurable_supportFun_pair`, `integrable_abs_supportFun_sub_rpow`: joint
  measurability and $L^r$ integrability of support functions.
- `FuzzyConvexBody.rhoMetric`, `FuzzyConvexBody.rhoMetric_triangle`,
  `FuzzyConvexBody.measure_supportFun_ne_pos`,
  `FuzzyConvexBody.rhoMetric_eq_zero_iff`,
  `FuzzyConvexBody.rhoMetric_one_real_eq`: $\rho_r$ metric axioms, support separation, and
  1D endpoint integral representation.

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 2.2 (Eq. (1), lines 199–209): `rhoMeasure`,
    `FuzzyConvexBody.rhoMetric`, `FuzzyConvexBody.rhoMetric_triangle`,
    `FuzzyConvexBody.rhoMetric_eq_zero_iff`.
  - Lemma 5.4 (lines 938–957):
    `FuzzyConvexBody.measure_supportFun_ne_pos`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

section SupportMeasurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `u ↦ A.supportFun u α` on `Metric.sphere (0 : E) 1` for fixed `α`. -/
lemma continuous_supportFun_sphere (A : FuzzyConvexBody E) (α : Set.Icc (0 : ℝ) 1) :
    Continuous (fun u : Metric.sphere (0 : E) 1 ↦ A.supportFun u α) := by
  have hlip : LipschitzWith ⟨A.zeroRadius, A.zeroRadius_nonneg⟩
      (fun u : Metric.sphere (0 : E) 1 ↦ A.supportFun u α) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      exact A.abs_supportFun_sub_le u v α
  exact hlip.continuous

private def dyadicLeftCut (n k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  if k = 0 then ⟨0, le_rfl, zero_le_one⟩
  else
    let γ : ℝ := ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    ⟨min 1 (max 0 γ), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma dyadicLeftCut_le (n : ℕ) (α : Set.Icc (0 : ℝ) 1) :
    dyadicLeftCut n (Nat.floor (α.1 * (2 : ℝ) ^ n)) ≤ α := by
  change (dyadicLeftCut n (Nat.floor (α.1 * (2 : ℝ) ^ n))).1 ≤ α.1
  by_cases hk0 : Nat.floor (α.1 * (2 : ℝ) ^ n) = 0
  · simp [dyadicLeftCut, hk0, α.2.1]
  · simp only [dyadicLeftCut, hk0, ↓reduceIte]
    refine (min_le_right _ _).trans (max_le α.2.1 ?_)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h2pos]
    have hfl : (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) ≤ α.1 * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg α.2.1 h2pos.le)
    have hsub : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) ≤
        (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 1
    exact hsub.trans hfl

private lemma tendsto_dyadicLeftCut (α : Set.Icc (0 : ℝ) 1) (hα : 0 < α.1) :
    Tendsto (fun n : ℕ ↦ dyadicLeftCut n (Nat.floor (α.1 * (2 : ℝ) ^ n))) atTop (nhds α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / ε) (1 / α.1))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2n : (N : ℝ) < (2 : ℝ) ^ n := by
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    exact hN_lt.trans_le hpow
  have hN_gt1 : 1 / α.1 < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have h1_lt : 1 < α.1 * (2 : ℝ) ^ n := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have := (div_lt_iff₀ hα).mp (hN_gt1.trans h2n)
    linarith
  have hk_ne : Nat.floor (α.1 * (2 : ℝ) ^ n) ≠ 0 := by
    intro h0
    have hlt := Nat.lt_floor_add_one (α.1 * (2 : ℝ) ^ n)
    rw [h0, Nat.cast_zero, zero_add] at hlt
    linarith
  have hsub : (dyadicLeftCut n (Nat.floor (α.1 * (2 : ℝ) ^ n))).1 ≤ α.1 := dyadicLeftCut_le n α
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsub), neg_sub]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h_num : α.1 * (2 : ℝ) ^ n - 2 < ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) := by
    have h1 : (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) + 1 > α.1 * (2 : ℝ) ^ n :=
      Nat.lt_floor_add_one _
    have hk1 : 1 ≤ Nat.floor (α.1 * (2 : ℝ) ^ n) := Nat.pos_of_ne_zero hk_ne
    have hcast : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) =
        (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  have hγ_le1 : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one h2pos]
    have hfl : (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) ≤ α.1 * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg α.2.1 h2pos.le)
    have hcast : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) ≤
        (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    nlinarith [α.2.2]
  have hγ_nonneg : 0 ≤ ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    positivity
  have hval : (dyadicLeftCut n (Nat.floor (α.1 * (2 : ℝ) ^ n))).1 =
      ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    simp only [dyadicLeftCut, hk_ne, ↓reduceIte, max_eq_right hγ_nonneg, min_eq_right hγ_le1]
  rw [hval]
  have hdiff : α.1 - ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n <
      2 / (2 : ℝ) ^ n := by
    rw [lt_div_iff₀ h2pos, sub_mul, div_mul_cancel₀ _ h2pos.ne']
    linarith
  have h2_div : 2 / (2 : ℝ) ^ n < ε := by
    have hN_gt2 : 2 / ε < (N : ℝ) := (le_max_left _ _).trans_lt hN
    rw [div_lt_iff₀ hε] at hN_gt2
    rw [div_lt_iff₀ h2pos]
    nlinarith [hN_gt2, h2n]
  exact hdiff.trans h2_div

omit [BorelSpace E] in
/-- Joint measurability of `(u, α) ↦ A.supportFun u α` on
`Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1`. -/
lemma measurable_supportFun_pair [OpensMeasurableSpace E] (A : FuzzyConvexBody E) :
    Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦ A.supportFun p.1 p.2) := by
  let approx : ℕ → Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun n p ↦
    A.supportFun p.1 (dyadicLeftCut n (Nat.floor (p.2.1 * (2 : ℝ) ^ n)))
  have hmeas_approx : ∀ n, Measurable (approx n) := by
    intro n
    let kFn : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 → ℕ :=
      fun p ↦ Nat.floor (p.2.1 * (2 : ℝ) ^ n)
    have hk_meas : Measurable kFn :=
      Measurable.nat_floor ((measurable_subtype_coe.comp measurable_snd).mul_const _)
    have hk_bound : ∀ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1, kFn p ≤ 2 ^ n := by
      intro p
      refine Nat.floor_le_of_le ?_
      have : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      calc p.2.1 * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right p.2.2.2 this
        _ = ((2 ^ n : ℕ) : ℝ) := by simp
    have h_eq : approx n = fun p ↦
        ∑ j ∈ Finset.range (2 ^ n + 1),
          if kFn p = j then A.supportFun p.1 (dyadicLeftCut n j) else 0 := by
      ext p
      have hmem : kFn p ∈ Finset.range (2 ^ n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_bound p))
      rw [Finset.sum_eq_single (kFn p)
        (fun j _ hne ↦ by simp [Ne.symm hne])
        (fun hnot ↦ (hnot hmem).elim)]
      simp only [↓reduceIte, approx, kFn]
    rw [h_eq]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    refine Measurable.ite (hk_meas (measurableSet_singleton j)) ?_ measurable_const
    exact (continuous_supportFun_sphere A _).measurable.comp measurable_fst
  refine measurable_of_tendsto_metrizable hmeas_approx ?_
  rw [tendsto_pi_nhds]
  rintro ⟨u, α⟩
  rcases eq_or_lt_of_le α.2.1 with hα0 | hα_pos
  · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hα0.symm
    have hconst : ∀ n, approx n (u, α) = A.supportFun u α := fun n ↦ by
      simp [approx, hα_eq, dyadicLeftCut]
    simpa only [hconst] using tendsto_const_nhds
  · exact A.tendsto_supportFun_seq_of_le u hα_pos (fun n ↦ dyadicLeftCut_le n α)
      (tendsto_dyadicLeftCut α hα_pos)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Uniform bound on `(u, α) ↦ |A.supportFun u α - B.supportFun u α|`. -/
lemma abs_supportFun_sub_supportFun_le (A B : FuzzyConvexBody E)
    (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1) :
    |A.supportFun u α - B.supportFun u α| ≤ A.zeroRadius + B.zeroRadius := by
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hA := A.abs_supportFun_le (u : E) α
  have hB := B.abs_supportFun_le (u : E) α
  rw [hu, mul_one] at hA hB
  exact (abs_sub _ _).trans (add_le_add hA hB)

end SupportMeasurability

/-- Product measure `(uniformSphereMeasure E).prod ((volume : Measure ℝ).comap Subtype.val)` on
`Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1` underlying the $\rho_r$ metric. -/
def rhoMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measure (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) :=
  (TauCeti.Probability.uniformSphereMeasure E).prod
    ((volume : Measure ℝ).comap Subtype.val)

section RhoMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional unfolding of `rhoMeasure`. -/
lemma rhoMeasure_def :
    rhoMeasure E =
      (TauCeti.Probability.uniformSphereMeasure E).prod
        ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) :=
  rfl

/-- `((volume : Measure ℝ).comap Subtype.val)` on `Set.Icc (0 : ℝ) 1` is a probability measure. -/
scoped instance instIsProbabilityMeasureComapIcc :
    IsProbabilityMeasure ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := by
  refine ⟨?_⟩
  rw [MeasurableEmbedding.subtype_coe measurableSet_Icc |>.comap_apply, Set.image_univ,
    Subtype.range_coe, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- `rhoMeasure E` is a probability measure whenever `[Nontrivial E]`. -/
instance instIsProbabilityMeasureRhoMeasure [Nontrivial E] :
    IsProbabilityMeasure (rhoMeasure E) := by
  rw [rhoMeasure_def]
  infer_instance

/-- `rhoMeasure E` is a finite measure in all dimensions. -/
instance instIsFiniteMeasureRhoMeasure : IsFiniteMeasure (rhoMeasure E) := by
  rw [rhoMeasure_def]
  infer_instance

/-- The $\alpha$-level integral over `((volume : Measure ℝ).comap Subtype.val)` equals the set
integral over `Set.Icc 0 1`. -/
lemma integral_comap_Icc_eq_setIntegral {F : Set.Icc (0 : ℝ) 1 → ℝ} :
    ∫ α, F α ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) =
      ∫ α in Set.Icc (0 : ℝ) 1,
        (if h : α ∈ Set.Icc (0 : ℝ) 1 then F ⟨α, h⟩ else 0) := by
  let g : ℝ → ℝ := fun α ↦ if h : α ∈ Set.Icc (0 : ℝ) 1 then F ⟨α, h⟩ else 0
  have hFg : ∫ α, F α ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) =
      ∫ α : Set.Icc (0 : ℝ) 1, g (α : ℝ)
        ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only [g]
    split_ifs with h
    · rfl
    · exact absurd α.2 h
  rw [hFg]
  exact MeasureTheory.integral_subtype_comap measurableSet_Icc g

/-- Integrability of `p ↦ |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r` on `rhoMeasure E`
for `0 ≤ r`. -/
lemma integrable_abs_supportFun_sub_rpow (A B : FuzzyConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦
      |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r) (rhoMeasure E) := by
  have hmeas : Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦
      |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r) :=
    (continuous_abs.measurable.comp
      ((measurable_supportFun_pair A).sub (measurable_supportFun_pair B))).pow_const r
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((A.zeroRadius + B.zeroRadius) ^ r) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_supportFun_sub_supportFun_le A B p.1 p.2) hr

/-- The $\rho_r$ distance $\rho_r(A, B)$ between `A, B : FuzzyConvexBody E` for $r \in [1, \infty)$:
`((∫_{(u, α)} |s_A(u, α) - s_B(u, α)|^r d(V_p ⊗ ν))) ^ (1 / r)`. -/
def FuzzyConvexBody.rhoMetric (r : ℝ) (A B : FuzzyConvexBody E) : ℝ :=
  (∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
      |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r ∂rhoMeasure E) ^ (1 / r)

/-- Definitional unfolding of `FuzzyConvexBody.rhoMetric`. -/
lemma FuzzyConvexBody.rhoMetric_def (r : ℝ) (A B : FuzzyConvexBody E) :
    FuzzyConvexBody.rhoMetric r A B =
      (∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
          |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r ∂rhoMeasure E) ^ (1 / r) :=
  rfl

/-- Nonnegativity of `FuzzyConvexBody.rhoMetric`. -/
lemma FuzzyConvexBody.rhoMetric_nonneg (r : ℝ) (A B : FuzzyConvexBody E) :
    0 ≤ FuzzyConvexBody.rhoMetric r A B :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Symmetry of `FuzzyConvexBody.rhoMetric`. -/
lemma FuzzyConvexBody.rhoMetric_symm (r : ℝ) (A B : FuzzyConvexBody E) :
    FuzzyConvexBody.rhoMetric r A B = FuzzyConvexBody.rhoMetric r B A := by
  simp only [FuzzyConvexBody.rhoMetric_def, abs_sub_comm]

/-- Self-distance vanishes for `0 < r`. -/
@[simp, grind =]
lemma FuzzyConvexBody.rhoMetric_self {r : ℝ} (hr : 0 < r) (A : FuzzyConvexBody E) :
    FuzzyConvexBody.rhoMetric r A A = 0 := by
  simp [FuzzyConvexBody.rhoMetric_def, Real.zero_rpow hr.ne',
    Real.zero_rpow (inv_ne_zero hr.ne')]

private lemma rhoMetric_eq_toReal_eLpNorm {r : ℝ} (hr : 1 ≤ r) (A B : FuzzyConvexBody E) :
    FuzzyConvexBody.rhoMetric r A B =
      (eLpNorm (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦
        A.supportFun p.1 p.2 - B.supportFun p.1 p.2) (ENNReal.ofReal r) (rhoMeasure E)).toReal := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  let f : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
    fun p ↦ A.supportFun p.1 p.2 - B.supportFun p.1 p.2
  have hf_meas : AEStronglyMeasurable f (rhoMeasure E) :=
    ((measurable_supportFun_pair A).sub (measurable_supportFun_pair B)).aestronglyMeasurable
  rw [FuzzyConvexBody.rhoMetric_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_meas,
    ENNReal.toReal_ofReal hr0.le, ← ENNReal.toReal_rpow]
  have hint : Integrable (fun p ↦ |f p| ^ r) (rhoMeasure E) :=
    integrable_abs_supportFun_sub_rpow A B hr0.le
  have hnonneg : 0 ≤ᵐ[rhoMeasure E] (fun p ↦ |f p| ^ r) :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  have heq : (∫⁻ p, ‖f p‖ₑ ^ r ∂rhoMeasure E) =
      ∫⁻ p, ENNReal.ofReal (|f p| ^ r) ∂rhoMeasure E := by
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  rw [heq, ← hofReal,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

/-- Triangle inequality for `FuzzyConvexBody.rhoMetric r` when `1 ≤ r`. -/
theorem FuzzyConvexBody.rhoMetric_triangle {r : ℝ} (hr : 1 ≤ r) (A B C : FuzzyConvexBody E) :
    FuzzyConvexBody.rhoMetric r A C ≤
      FuzzyConvexBody.rhoMetric r A B + FuzzyConvexBody.rhoMetric r B C := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  let f₁ : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
    fun p ↦ A.supportFun p.1 p.2 - B.supportFun p.1 p.2
  let f₂ : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
    fun p ↦ B.supportFun p.1 p.2 - C.supportFun p.1 p.2
  let f₃ : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
    fun p ↦ A.supportFun p.1 p.2 - C.supportFun p.1 p.2
  have hf_sum : f₃ = f₁ + f₂ := by
    ext p; simp [f₁, f₂, f₃]
  have hL : eLpNorm f₃ (ENNReal.ofReal r) (rhoMeasure E) ≤
      eLpNorm f₁ (ENNReal.ofReal r) (rhoMeasure E) +
        eLpNorm f₂ (ENNReal.ofReal r) (rhoMeasure E) := by
    rw [hf_sum]
    exact eLpNorm_add_le hp1
  have hfin : ∀ U V : FuzzyConvexBody E,
      eLpNorm (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦
        U.supportFun p.1 p.2 - V.supportFun p.1 p.2) (ENNReal.ofReal r) (rhoMeasure E) ≠ ∞ := by
    intro U V
    have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
    have hp_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
    have hf_m : AEStronglyMeasurable (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦
        U.supportFun p.1 p.2 - V.supportFun p.1 p.2) (rhoMeasure E) :=
      ((measurable_supportFun_pair U).sub (measurable_supportFun_pair V)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_m, ENNReal.toReal_ofReal hr0.le]
    have hofReal := ofReal_integral_eq_lintegral_ofReal
      (integrable_abs_supportFun_sub_rpow U V hr0.le)
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have heq : (∫⁻ p, ‖U.supportFun p.1 p.2 - V.supportFun p.1 p.2‖ₑ ^ r ∂rhoMeasure E) =
        ∫⁻ p, ENNReal.ofReal (|U.supportFun p.1 p.2 - V.supportFun p.1 p.2| ^ r) ∂rhoMeasure E := by
      refine lintegral_congr fun p ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
    rw [heq, ← hofReal]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [rhoMetric_eq_toReal_eLpNorm hr A C, rhoMetric_eq_toReal_eLpNorm hr A B,
    rhoMetric_eq_toReal_eLpNorm hr B C]
  exact ENNReal.toReal_le_add hL (hfin A B) (hfin B C)

private lemma tendsto_supportFun_approx_of_zero {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {A : FuzzyConvexBody E'}
    {un : ℕ → Metric.sphere (0 : E') 1} {αn : ℕ → Set.Icc (0 : ℝ) 1}
    {u₀ : Metric.sphere (0 : E') 1}
    (hlim_u : Tendsto un atTop (nhds u₀))
    (hlim_α : Tendsto αn atTop (nhds ⟨0, le_rfl, zero_le_one⟩)) :
    Tendsto (fun n ↦ A.supportFun (un n) (αn n)) atTop
      (nhds (A.supportFun u₀ ⟨0, le_rfl, zero_le_one⟩)) := by
  have h1 := A.tendsto_supportFun_seq_zero (u₀ : E') hlim_α
  have h2 : Tendsto (fun n ↦ A.supportFun (un n) (αn n) - A.supportFun u₀ (αn n)) atTop
      (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdist : Tendsto (fun n ↦ A.zeroRadius * dist (un n) u₀) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := A.zeroRadius)).mul
        (Tendsto.dist hlim_u (tendsto_const_nhds (x := u₀)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    simpa [Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using
      A.abs_supportFun_sub_le (un n) u₀ (αn n)
  simpa using h2.add h1

private lemma tendsto_supportFun_approx_of_pos {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {A : FuzzyConvexBody E'}
    {un : ℕ → Metric.sphere (0 : E') 1} {αn : ℕ → Set.Icc (0 : ℝ) 1}
    {u₀ : Metric.sphere (0 : E') 1} {α₀ : Set.Icc (0 : ℝ) 1} (hα : 0 < α₀.1)
    (hle : ∀ n, αn n ≤ α₀) (hlim_u : Tendsto un atTop (nhds u₀))
    (hlim_α : Tendsto αn atTop (nhds α₀)) :
    Tendsto (fun n ↦ A.supportFun (un n) (αn n)) atTop (nhds (A.supportFun u₀ α₀)) := by
  have h1 := A.tendsto_supportFun_seq_of_le (u₀ : E') hα hle hlim_α
  have h2 : Tendsto (fun n ↦ A.supportFun (un n) (αn n) - A.supportFun u₀ (αn n)) atTop
      (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdist : Tendsto (fun n ↦ A.zeroRadius * dist (un n) u₀) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := A.zeroRadius)).mul
        (Tendsto.dist hlim_u (tendsto_const_nhds (x := u₀)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    simpa [Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using
      A.abs_supportFun_sub_le (un n) u₀ (αn n)
  simpa using h2.add h1

/-- Positive-measure separation (Lemma 5.4, generalized to any finite-dim `E`):
if `A ≠ B`, then `{ (u, α) | A.supportFun u α ≠ B.supportFun u α }` has
strictly positive measure under `rhoMeasure E`. -/
theorem FuzzyConvexBody.measure_supportFun_ne_pos {A B : FuzzyConvexBody E}
    (hne : A ≠ B) :
    0 < rhoMeasure E {p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 |
      A.supportFun p.1 p.2 ≠ B.supportFun p.1 p.2} := by
  have : Nontrivial E := by
    by_contra! hsub
    apply hne
    rw [FuzzyConvexBody.eq_iff_forall_alphaCutBody_eq]
    intro α
    ext x
    obtain ⟨y, hy⟩ := (A.alphaCutBody α).nonempty
    obtain ⟨z, hz⟩ := (B.alphaCutBody α).nonempty
    have hxy : x = y := Subsingleton.elim x y
    have hxz : x = z := Subsingleton.elim x z
    exact ⟨fun _ ↦ hxz ▸ hz, fun _ ↦ hxy ▸ hy⟩
  have hnot : ∃ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
      A.supportFun p.1 p.2 ≠ B.supportFun p.1 p.2 := by
    by_contra! heq
    exact hne (FuzzyConvexBody.eq_iff_supportFun_eq_sphere.mpr fun u α ↦ heq (u, α))
  by_contra! hzero
  have hle0 : rhoMeasure E {p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 |
      A.supportFun p.1 p.2 ≠ B.supportFun p.1 p.2} = 0 := le_antisymm hzero bot_le
  let S : Set (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) :=
    {p | A.supportFun p.1 p.2 = B.supportFun p.1 p.2}
  have hS_full : rhoMeasure E Sᶜ = 0 := by
    simpa [S, Set.compl_def, Set.mem_ofPred_eq] using hle0
  have hS_dense : ∀ (u₀ : Metric.sphere (0 : E) 1) (α₀ : Set.Icc (0 : ℝ) 1),
      ∀ r₁ > 0, ∀ r₂ > 0,
        ∃ u ∈ Metric.ball u₀ r₁, ∃ α ∈ Metric.ball α₀ r₂,
          A.supportFun u α = B.supportFun u α := by
    intro u₀ α₀ r₁ hr₁ r₂ hr₂
    have hu_supp : u₀ ∈ (TauCeti.Probability.uniformSphereMeasure E).support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]
      trivial
    have hu_pos : 0 < TauCeti.Probability.uniformSphereMeasure E (Metric.ball u₀ r₁) :=
      (Measure.mem_support_iff_forall u₀).mp hu_supp (Metric.ball u₀ r₁)
        (Metric.ball_mem_nhds u₀ hr₁)
    let V := Metric.ball α₀ r₂
    have hV_pos : 0 < ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) V := by
      let a := max (0 : ℝ) (α₀.1 - r₂ / 2)
      let b := min (1 : ℝ) (α₀.1 + r₂ / 2)
      have hab : a < b := by
        dsimp [a, b]
        rcases le_or_gt α₀.1 0 with h0 | h0
        · have hα0 : α₀.1 = 0 := le_antisymm h0 α₀.2.1
          rw [hα0, max_eq_left (by linarith)]
          exact lt_min zero_lt_one (by linarith)
        · rcases le_or_gt 1 α₀.1 with h1 | h1
          · have hα1 : α₀.1 = 1 := le_antisymm α₀.2.2 h1
            rw [hα1, min_eq_left (by linarith)]
            exact max_lt zero_lt_one (by linarith)
          · exact max_lt_iff.mpr ⟨lt_min zero_lt_one (by linarith),
              lt_min (by linarith) (by linarith)⟩
      let J : Set (Set.Icc (0 : ℝ) 1) := {α | α.1 ∈ Set.Ioo a b}
      have hJ_sub : J ⊆ V := by
        intro α hα
        simp only [J, Set.mem_ofPred_eq, Set.mem_Ioo] at hα
        change dist α α₀ < r₂
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have ha1 : α₀.1 - r₂ / 2 ≤ a := le_max_right _ _
        have hb1 : b ≤ α₀.1 + r₂ / 2 := min_le_right _ _
        constructor <;> linarith [hα.1, hα.2]
      have hJ_val : ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) J =
          volume (Set.Ioo a b) := by
        have hemb := MeasurableEmbedding.subtype_coe
          (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
        rw [hemb.comap_apply]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, J, Set.mem_Ioo]
        refine ⟨fun ⟨α, hα, hEq⟩ ↦ hEq ▸ hα, fun hx ↦ ?_⟩
        have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(le_max_left 0 _).trans hx.1.le, hx.2.le.trans (min_le_left 1 _)⟩
        exact ⟨⟨x, hxIcc⟩, hx, rfl⟩
      refine lt_of_lt_of_le ?_ (measure_mono hJ_sub)
      rw [hJ_val, Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr hab
    have hprod_pos : 0 < rhoMeasure E (Metric.ball u₀ r₁ ×ˢ V) := by
      rw [rhoMeasure_def, Measure.prod_prod]
      exact ENNReal.mul_pos hu_pos.ne' hV_pos.ne'
    have hnonempty : ((Metric.ball u₀ r₁ ×ˢ V) ∩ S).Nonempty := by
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty] at h_emp
      have hsub : Metric.ball u₀ r₁ ×ˢ V ⊆ Sᶜ := Set.subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr h_emp)
      have hle_zero : rhoMeasure E (Metric.ball u₀ r₁ ×ˢ V) ≤ 0 :=
        (measure_mono hsub).trans_eq hS_full
      exact hprod_pos.not_ge hle_zero
    obtain ⟨⟨u, α⟩, ⟨hu, hα⟩, hS⟩ := hnonempty
    exact ⟨u, hu, α, hα, hS⟩
  obtain ⟨⟨u₀, α₀⟩, hne_pt⟩ := hnot
  apply hne_pt
  rcases eq_or_lt_of_le α₀.2.1 with hα0 | hα_pos
  · have hα_eq : α₀ = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hα0.symm
    subst hα_eq
    have hex : ∀ n : ℕ, ∃ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        dist u u₀ < 1 / (n + 1 : ℝ) ∧ dist α ⟨0, le_rfl, zero_le_one⟩ < 1 / (n + 1 : ℝ) ∧
          A.supportFun u α = B.supportFun u α := fun n ↦ by
      obtain ⟨u, hu, α, hα, heq⟩ :=
        hS_dense u₀ ⟨0, le_rfl, zero_le_one⟩ (1 / (n + 1 : ℝ)) (by positivity)
          (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨u, α, hu, hα, heq⟩
    choose un αn hun hαn heqn using hex
    have hlim_u : Tendsto un atTop (nhds u₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (hun n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
    have hlim_α : Tendsto αn atTop (nhds ⟨0, le_rfl, zero_le_one⟩) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun n hn ↦ (hαn n).trans_le ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
    exact tendsto_nhds_unique
      ((tendsto_supportFun_approx_of_zero hlim_u hlim_α).congr heqn)
      (tendsto_supportFun_approx_of_zero hlim_u hlim_α)
  · have hex : ∀ n : ℕ, ∃ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
        dist u u₀ < 1 / (n + 1 : ℝ) ∧
          α.1 ∈ Set.Ioo (α₀.1 - min (α₀.1 / 2) (1 / (n + 1 : ℝ))) α₀.1 ∧
          A.supportFun u α = B.supportFun u α := fun n ↦ by
      let δ : ℝ := min (α₀.1 / 2) (1 / (n + 1 : ℝ))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hc0 : 0 ≤ α₀.1 - δ / 2 := by linarith [min_le_left (α₀.1 / 2) (1 / (n + 1 : ℝ))]
      have hc1 : α₀.1 - δ / 2 ≤ 1 := by linarith [α₀.2.2]
      let c : Set.Icc (0 : ℝ) 1 := ⟨α₀.1 - δ / 2, hc0, hc1⟩
      obtain ⟨u, hu, α, hα, heq⟩ :=
        hS_dense u₀ c (1 / (n + 1 : ℝ)) (by positivity) (δ / 2) (by positivity)
      refine ⟨u, α, hu, ?_, heq⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hα
      change -(δ / 2) < α.1 - (α₀.1 - δ / 2) ∧ α.1 - (α₀.1 - δ / 2) < δ / 2 at hα
      exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    choose un αn hun hαn heqn using hex
    have hlim_u : Tendsto un atTop (nhds u₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (hun n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
    have hlim_α : Tendsto αn atTop (nhds α₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hαn n).2.le), neg_sub]
      have hδ_le : min (α₀.1 / 2) (1 / (n + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) := min_le_right _ _
      have h1_lt : 1 / (n + 1 : ℝ) < ε :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
      linarith [(hαn n).1]
    exact tendsto_nhds_unique
      ((tendsto_supportFun_approx_of_pos hα_pos (fun n ↦ (hαn n).2.le) hlim_u hlim_α).congr heqn)
      (tendsto_supportFun_approx_of_pos hα_pos (fun n ↦ (hαn n).2.le) hlim_u hlim_α)

/-- Separation: for `1 ≤ r`, `FuzzyConvexBody.rhoMetric r A B = 0 ↔ A = B`. -/
theorem FuzzyConvexBody.rhoMetric_eq_zero_iff {r : ℝ} (hr : 1 ≤ r)
    {A B : FuzzyConvexBody E} :
    FuzzyConvexBody.rhoMetric r A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ FuzzyConvexBody.rhoMetric_self (zero_lt_one.trans_le hr) A⟩
  by_contra hne
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hint : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦
      |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r) (rhoMeasure E) :=
    integrable_abs_supportFun_sub_rpow A B hr0.le
  have hnonneg : 0 ≤ᵐ[rhoMeasure E] (fun p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ↦
      |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r) :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hint_zero : ∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
      |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| ^ r ∂rhoMeasure E = 0 := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ r) h
    rw [FuzzyConvexBody.rhoMetric_def, one_div, Real.rpow_inv_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hr0.ne',
      Real.zero_rpow hr0.ne'] at h1
    exact h1
  rw [integral_eq_zero_iff_of_nonneg_ae hnonneg hint] at hint_zero
  have hae : ∀ᵐ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 ∂rhoMeasure E,
      A.supportFun p.1 p.2 = B.supportFun p.1 p.2 := by
    filter_upwards [hint_zero] with p hp
    have hpow0 : |A.supportFun p.1 p.2 - B.supportFun p.1 p.2| = 0 :=
      (Real.rpow_eq_zero (abs_nonneg _) hr0.ne').mp hp
    exact sub_eq_zero.mp (abs_eq_zero.mp hpow0)
  have hpos := FuzzyConvexBody.measure_supportFun_ne_pos hne
  have h0 : rhoMeasure E {p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 |
      A.supportFun p.1 p.2 ≠ B.supportFun p.1 p.2} = 0 := by
    rw [← ae_iff]; exact hae
  exact hpos.ne' h0

/-- In dimension one (`E = ℝ`), `FuzzyConvexBody.rhoMetric 1 A B` equals the 1/2-average of the
upper and lower endpoint $L^1$-integrals over `[0, 1]`. -/
theorem FuzzyConvexBody.rhoMetric_one_real_eq (A B : FuzzyConvexBody ℝ) :
    FuzzyConvexBody.rhoMetric 1 A B =
      (1 / 2 : ℝ) * ((∫ α : Set.Icc (0 : ℝ) 1, |A.supportFun 1 α - B.supportFun 1 α|
          ∂((volume : Measure ℝ).comap Subtype.val)) +
        (∫ α : Set.Icc (0 : ℝ) 1, |A.supportFun (-1) α - B.supportFun (-1) α|
          ∂((volume : Measure ℝ).comap Subtype.val))) := by
  let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  let f : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
    fun p ↦ |A.supportFun p.1 p.2 - B.supportFun p.1 p.2|
  have hint : Integrable f (rhoMeasure ℝ) := by
    simpa [f] using integrable_abs_supportFun_sub_rpow A B zero_le_one
  simp only [FuzzyConvexBody.rhoMetric_def, div_one, Real.rpow_one]
  change ∫ p, f p ∂rhoMeasure ℝ = _
  rw [rhoMeasure_def, integral_prod _ hint]
  let e : Metric.sphere (0 : ℝ) 1 := ⟨(1 : ℝ), by simp⟩
  have hneg_e : (-e : Metric.sphere (0 : ℝ) 1) = ⟨(-1 : ℝ), by simp⟩ := by
    ext; simp [e]
  rw [TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one (E := ℝ) (by simp) e]
  have hf_meas : Measurable f :=
    continuous_abs.measurable.comp
      ((measurable_supportFun_pair A).sub (measurable_supportFun_pair B))
  have h_outer_meas : StronglyMeasurable (fun u : Metric.sphere (0 : ℝ) 1 ↦
      ∫ α : Set.Icc (0 : ℝ) 1, f (u, α) ∂νIcc) :=
    hf_meas.stronglyMeasurable.integral_prod_right'
  have hdirac_int : ∀ x : Metric.sphere (0 : ℝ) 1,
      Integrable (fun u : Metric.sphere (0 : ℝ) 1 ↦ ∫ α : Set.Icc (0 : ℝ) 1, f (u, α) ∂νIcc)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x) := fun x ↦ by
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x) := ⟨by simp⟩
    refine Integrable.of_bound h_outer_meas.aestronglyMeasurable (A.zeroRadius + B.zeroRadius)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hb : ∀ α : Set.Icc (0 : ℝ) 1, f (u, α) ≤ A.zeroRadius + B.zeroRadius :=
      fun α ↦ abs_supportFun_sub_supportFun_le A B u α
    have hnonneg : 0 ≤ ∫ α : Set.Icc (0 : ℝ) 1, f (u, α) ∂νIcc :=
      integral_nonneg fun α ↦ abs_nonneg _
    have hle : ∫ α : Set.Icc (0 : ℝ) 1, f (u, α) ∂νIcc ≤ A.zeroRadius + B.zeroRadius := by
      have hint_u : Integrable (fun α : Set.Icc (0 : ℝ) 1 ↦ f (u, α)) νIcc := by
        have hmeas : Measurable (fun α : Set.Icc (0 : ℝ) 1 ↦ f (u, α)) :=
          (continuous_abs.measurable.comp
            ((measurable_supportFun_pair A).sub (measurable_supportFun_pair B))).comp
              (measurable_const.prodMk measurable_id)
        exact Integrable.of_bound hmeas.aestronglyMeasurable (A.zeroRadius + B.zeroRadius)
          (Filter.Eventually.of_forall fun α ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hb α)
      calc ∫ α : Set.Icc (0 : ℝ) 1, f (u, α) ∂νIcc
          ≤ ∫ α : Set.Icc (0 : ℝ) 1, (A.zeroRadius + B.zeroRadius) ∂νIcc :=
            integral_mono hint_u (integrable_const _) hb
        _ = A.zeroRadius + B.zeroRadius := by simp
    exact ⟨by linarith [A.zeroRadius_nonneg, B.zeroRadius_nonneg], hle⟩
  rw [integral_add_measure (hdirac_int e) (hdirac_int (-e)), integral_smul_measure,
    integral_smul_measure, integral_dirac' _ e h_outer_meas, integral_dirac' _ (-e) h_outer_meas]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, f, e,
    hneg_e, ← mul_add]
  rfl

end RhoMetric

end Papers.arxiv_2310_13478
