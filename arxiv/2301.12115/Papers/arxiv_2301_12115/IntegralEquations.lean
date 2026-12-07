module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2301_12115.Features

import PaperLib.Probability.PointProcess.EuclideanPointConfig
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Delayed Volterra Integral Equations for Expected Rényi Moments

Derives the delayed Volterra integral equations satisfied by the expected moments
`u₁(x) = 𝔼[K(0, x)]`, `u₂(x) = 𝔼[F(0, x)]`, and `u₃(x) = 𝔼[E₂(0, x)]` of the Rényi parking
process on `[0, x]`, proves the mirror-symmetry vanishing `(Q(1) u₂(5))₁ = 0`, and evaluates
closed-form analytic expressions on `[0, 1)`, `[1, 2]`, and `[2, 3]`.

## Main declarations

- `Papers.arxiv_2301_12115.expectedRenyiCount`,
  `Papers.arxiv_2301_12115.expectedRenyiVectorSum`,
  `Papers.arxiv_2301_12115.expectedRenyiPairCosSum`,
  `Papers.arxiv_2301_12115.pairCosSourceTerm`: expectations `u₁(x)`, `u₂(x)`, `u₃(x)` and the
  inhomogeneous forcing term `g₃(x)`.
- `Papers.arxiv_2301_12115.integral_renyiCount_eq_expectedRenyiCount`,
  `Papers.arxiv_2301_12115.integral_renyiVectorSum_eq_circleRot_expected`,
  `Papers.arxiv_2301_12115.integral_renyiPairCosSum_eq_expected`: translation and rotation
  reduction of general-interval expectations `𝔼[K(a, b)]`, `𝔼[F(a, b)]`, and `𝔼[E₂(a, b)]`.
- `Papers.arxiv_2301_12115.expectedRenyiCount_integral_eq`: **Proposition 3**,
  the integral equation `u₁(x) = (2 / (x - 1)) ∫_0^{x - 1} u₁(y) dy + 1` for `x > 1`.
- `Papers.arxiv_2301_12115.expectedRenyiVectorSum_integral_eq`: **Proposition 4**, the vector
  integral equation for `u₂(x)` on `x > 1`.
- `Papers.arxiv_2301_12115.expectedRenyiPairCosSum_integral_eq`: **Proposition 5**, the scalar
  integral equation for `u₃(x)` on `x > 1`.
- `Papers.arxiv_2301_12115.circleRot_one_expectedRenyiVectorSum_five_one`: vanishing of the
  second component of `Q(1) u₂(5)` by reflection symmetry of the Rényi process.
- `Papers.arxiv_2301_12115.expectedRenyiCount_eq_one_of_mem_Icc`,
  `Papers.arxiv_2301_12115.expectedRenyiCount_eq_of_mem_Icc_two_three`,
  `Papers.arxiv_2301_12115.expectedRenyiPairCosSum_eq_zero_of_le_two`,
  `Papers.arxiv_2301_12115.expectedRenyiVectorSum_eq_of_mem_Ioc_one_two`: exact closed-form
  analytic evaluations on `[1, 2]` and `[2, 3]`.

## Source correspondence

- `main.tex` (arXiv:2301.12115v2, Section 3, lines 240–322):
  - Section 3.1, Proposition 3 (Equation (11), lines 250–269): `expectedRenyiCount`,
    `expectedRenyiCount_integral_eq`, `integral_renyiCount_eq_expectedRenyiCount`.
  - Section 3.2, Proposition 4 (Equation (12), lines 276–291): `expectedRenyiVectorSum`,
    `expectedRenyiVectorSum_integral_eq`.
  - Section 3.3, Proposition 5 (Equation (13), lines 298–321): `expectedRenyiPairCosSum`,
    `pairCosSourceTerm`, `expectedRenyiPairCosSum_integral_eq`.
- Section 4 (line 357) and Section 5 (line 383): closed-form analytic evaluations on `[0, 3]` and
  mirror symmetry `(Q(1) u₂(5))₁ = 0`.

## Formalization notes

None. (The domain condition `x > 1` for the integral equations in Section 3 is stated explicitly in
Section 4, line 337; `expectedRenyiCount_zero_ne_rhs` records the boundary value at `x = 0`.)
-/

public section

namespace Papers.arxiv_2301_12115

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Expected Moments `u₁`, `u₂`, `u₃` and Basic Bounds -/

/-- Expected number of parked unit cars `u₁(x) = 𝔼[K(0, x)]` in `[0, x]`. -/
@[expose] noncomputable def expectedRenyiCount (x : ℝ) : ℝ :=
  ∫ ω, (renyiCount 0 x ω : ℝ) ∂renyiSampleMeasure

/-- Definitional unfolding of `expectedRenyiCount`. -/
theorem expectedRenyiCount_def (x : ℝ) :
    expectedRenyiCount x = ∫ ω, (renyiCount 0 x ω : ℝ) ∂renyiSampleMeasure := rfl

/-- Expected vector sum `u₂(x) = 𝔼[F(0, x)]` of unit-circle disk centres in `[0, x]`. -/
@[expose] noncomputable def expectedRenyiVectorSum (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ ω, renyiVectorSum 0 x ω ∂renyiSampleMeasure

/-- Definitional unfolding of `expectedRenyiVectorSum`. -/
theorem expectedRenyiVectorSum_def (x : ℝ) :
    expectedRenyiVectorSum x = ∫ ω, renyiVectorSum 0 x ω ∂renyiSampleMeasure := rfl

/-- Expected pairwise inner-product sum `u₃(x) = 𝔼[E₂(0, x)]` on `[0, x]`. -/
@[expose] noncomputable def expectedRenyiPairCosSum (x : ℝ) : ℝ :=
  ∫ ω, renyiPairCosSum 0 x ω ∂renyiSampleMeasure

/-- Definitional unfolding of `expectedRenyiPairCosSum`. -/
theorem expectedRenyiPairCosSum_def (x : ℝ) :
    expectedRenyiPairCosSum x = ∫ ω, renyiPairCosSum 0 x ω ∂renyiSampleMeasure := rfl

/-- Inhomogeneous forcing term `g₃(x)` appearing in the integral equation for `u₃(x)`
(Section 3.3 lines 304–306). -/
@[expose] noncomputable def pairCosSourceTerm (x : ℝ) : ℝ :=
  (1 / (x - 1)) * ∫ y in (0 : ℝ)..(x - 1),
    (inner ℝ (expectedRenyiVectorSum y)
        (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) +
      inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
      inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y))

/-- Definitional unfolding of `pairCosSourceTerm`. -/
theorem pairCosSourceTerm_def (x : ℝ) :
    pairCosSourceTerm x =
      (1 / (x - 1)) * ∫ y in (0 : ℝ)..(x - 1),
        (inner ℝ (expectedRenyiVectorSum y)
            (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) +
          inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
          inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)) := rfl

/-- Bochner integrability of `(renyiCount a b · : ℝ)` under `renyiSampleMeasure`. -/
theorem integrable_renyiCount_real (a b : ℝ) :
    Integrable (fun ω ↦ (renyiCount a b ω : ℝ)) renyiSampleMeasure := by
  have hmeas : Measurable fun ω : ℕ → ℝ ↦ (renyiCount a b ω : ℝ) :=
    measurable_from_top.comp (measurable_renyiCount a b)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Nat.floor (b - a) : ℝ) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast renyiCount_le_floor a b ω

/-- On any interval `[0, x]` of length `x < 1`, `u₁(x) = 0`. -/
@[simp]
theorem expectedRenyiCount_of_lt_one {x : ℝ} (hx : x < 1) :
    expectedRenyiCount x = 0 := by
  simp [expectedRenyiCount_def, renyiCount_of_lt (by linarith : x - 0 < 1)]

/-- At unit length `x = 1`, `u₁(1) = 1`. -/
@[simp]
theorem expectedRenyiCount_one : expectedRenyiCount 1 = 1 := by
  have h1 : renyiCount 0 1 = fun _ ↦ 1 := funext fun ω ↦ by
    simpa using renyiCount_self_add_one 0 ω
  simp [expectedRenyiCount_def, h1]

/-- Nonnegativity `0 ≤ u₁(x)` for all `x : ℝ`. -/
theorem expectedRenyiCount_nonneg (x : ℝ) : 0 ≤ expectedRenyiCount x := by
  rw [expectedRenyiCount_def]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Floor upper bound `u₁(x) ≤ ⌊x⌋₊` for all `x : ℝ`. -/
theorem expectedRenyiCount_le_floor (x : ℝ) : expectedRenyiCount x ≤ (Nat.floor x : ℝ) := by
  rw [expectedRenyiCount_def]
  calc
    ∫ ω, (renyiCount 0 x ω : ℝ) ∂renyiSampleMeasure ≤
        ∫ _ : ℕ → ℝ, (Nat.floor x : ℝ) ∂renyiSampleMeasure := by
      refine integral_mono (integrable_renyiCount_real 0 x) (integrable_const _) fun ω ↦ ?_
      have hle : (renyiCount 0 x ω : ℝ) ≤ (Nat.floor (x - 0) : ℝ) := by
        exact_mod_cast renyiCount_le_floor 0 x ω
      simpa using hle
    _ = (Nat.floor x : ℝ) := by simp

/-- On any interval `[0, x]` of length `x < 1`, `u₂(x) = 0`. -/
@[simp]
theorem expectedRenyiVectorSum_of_lt_one {x : ℝ} (hx : x < 1) :
    expectedRenyiVectorSum x = 0 := by
  simp [expectedRenyiVectorSum_def, renyiVectorSum_of_lt (by linarith : x - 0 < 1)]

/-- At unit length `x = 1`, `u₂(1) = v(0) = (1, 0)ᵀ`. -/
@[simp]
theorem expectedRenyiVectorSum_one : expectedRenyiVectorSum 1 = circleBaseVec := by
  have h1 : renyiVectorSum 0 1 = fun _ ↦ circleBaseVec := funext fun ω ↦ by
    simpa using renyiVectorSum_self_add_one 0 ω
  simp [expectedRenyiVectorSum_def, h1]

/-- Norm bound `‖u₂(x)‖ ≤ ⌊x⌋₊` for all `x : ℝ`. -/
theorem norm_expectedRenyiVectorSum_le_floor (x : ℝ) :
    ‖expectedRenyiVectorSum x‖ ≤ (Nat.floor x : ℝ) := by
  rw [expectedRenyiVectorSum_def]
  calc
    ‖∫ ω, renyiVectorSum 0 x ω ∂renyiSampleMeasure‖ ≤
        ∫ ω, ‖renyiVectorSum 0 x ω‖ ∂renyiSampleMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℕ → ℝ, (Nat.floor x : ℝ) ∂renyiSampleMeasure := by
      refine integral_mono (integrable_renyiVectorSum 0 x).norm (integrable_const _) fun ω ↦ ?_
      simpa using norm_renyiVectorSum_le_floor 0 x ω
    _ = (Nat.floor x : ℝ) := by simp

/-- On any interval `[0, x]` of length `x < 1`, `u₃(x) = 0`. -/
@[simp]
theorem expectedRenyiPairCosSum_of_lt_one {x : ℝ} (hx : x < 1) :
    expectedRenyiPairCosSum x = 0 := by
  simp [expectedRenyiPairCosSum_def, renyiPairCosSum_of_lt (by linarith : x - 0 < 1)]

/-- At unit length `x = 1`, `u₃(1) = 0`. -/
@[simp]
theorem expectedRenyiPairCosSum_one : expectedRenyiPairCosSum 1 = 0 := by
  have h1 : renyiPairCosSum 0 1 = fun _ ↦ 0 := funext fun ω ↦ by
    simpa using renyiPairCosSum_self_add_one 0 ω
  simp [expectedRenyiPairCosSum_def, h1]

/-- Absolute bound `|u₃(x)| ≤ ⌊x⌋₊²` for all `x : ℝ`. -/
theorem abs_expectedRenyiPairCosSum_le (x : ℝ) :
    |expectedRenyiPairCosSum x| ≤ (Nat.floor x : ℝ) ^ 2 := by
  rw [expectedRenyiPairCosSum_def, ← Real.norm_eq_abs]
  calc
    ‖∫ ω, renyiPairCosSum 0 x ω ∂renyiSampleMeasure‖ ≤
        ∫ ω, ‖renyiPairCosSum 0 x ω‖ ∂renyiSampleMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℕ → ℝ, (Nat.floor x : ℝ) ^ 2 ∂renyiSampleMeasure := by
      refine integral_mono (integrable_renyiPairCosSum 0 x).norm (integrable_const _) fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      simpa using abs_renyiPairCosSum_le 0 x ω
    _ = (Nat.floor x : ℝ) ^ 2 := by simp

/-! ### 2. Interval Integrability and General-Interval Expectations -/

private lemma measurable_expectedRenyiCount : Measurable expectedRenyiCount := by
  have hmeas : Measurable fun p : ℝ × (ℕ → ℝ) ↦ (renyiCount 0 p.1 p.2 : ℝ) :=
    measurable_from_top.comp (measurable_renyiCount_uncurry.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  exact hmeas.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_expectedRenyiVectorSum : Measurable expectedRenyiVectorSum := by
  have hmeas : Measurable fun p : ℝ × (ℕ → ℝ) ↦ renyiVectorSum 0 p.1 p.2 :=
    measurable_renyiVectorSum_uncurry.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact hmeas.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_expectedRenyiPairCosSum : Measurable expectedRenyiPairCosSum := by
  have hmeas : Measurable fun p : ℝ × (ℕ → ℝ) ↦ renyiPairCosSum 0 p.1 p.2 :=
    measurable_renyiPairCosSum_uncurry.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact hmeas.stronglyMeasurable.integral_prod_right.measurable

/-- `expectedRenyiCount` (`u₁`) is interval-integrable on `0..T` for every `T : ℝ`. -/
theorem intervalIntegrable_expectedRenyiCount (T : ℝ) :
    IntervalIntegrable expectedRenyiCount volume 0 T := by
  by_cases hT : 0 ≤ T
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound measurable_expectedRenyiCount.aestronglyMeasurable
      (Nat.floor T : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (expectedRenyiCount_nonneg x)]
    exact (expectedRenyiCount_le_floor x).trans (Nat.cast_le.mpr (Nat.floor_mono hx.2))
  · push Not at hT
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ?_ |>.symm
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc T 0)) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound measurable_expectedRenyiCount.aestronglyMeasurable 0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [expectedRenyiCount_of_lt_one (by linarith [hx.2]), norm_zero]

/-- `expectedRenyiVectorSum` (`u₂`) is interval-integrable on `0..T` for every `T : ℝ`. -/
theorem intervalIntegrable_expectedRenyiVectorSum (T : ℝ) :
    IntervalIntegrable expectedRenyiVectorSum volume 0 T := by
  by_cases hT : 0 ≤ T
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound measurable_expectedRenyiVectorSum.aestronglyMeasurable
      (Nat.floor T : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (norm_expectedRenyiVectorSum_le_floor x).trans (Nat.cast_le.mpr (Nat.floor_mono hx.2))
  · push Not at hT
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ?_ |>.symm
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc T 0)) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound measurable_expectedRenyiVectorSum.aestronglyMeasurable 0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [expectedRenyiVectorSum_of_lt_one (by linarith [hx.2]), norm_zero]

/-- `expectedRenyiPairCosSum` (`u₃`) is interval-integrable on `0..T` for every `T : ℝ`. -/
theorem intervalIntegrable_expectedRenyiPairCosSum (T : ℝ) :
    IntervalIntegrable expectedRenyiPairCosSum volume 0 T := by
  by_cases hT : 0 ≤ T
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound measurable_expectedRenyiPairCosSum.aestronglyMeasurable
      ((Nat.floor T : ℝ) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_expectedRenyiPairCosSum_le x).trans ?_
    have hfl : (Nat.floor x : ℝ) ≤ (Nat.floor T : ℝ) := Nat.cast_le.mpr (Nat.floor_mono hx.2)
    nlinarith [show (0 : ℝ) ≤ (Nat.floor x : ℝ) by positivity]
  · push Not at hT
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ?_ |>.symm
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc T 0)) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound measurable_expectedRenyiPairCosSum.aestronglyMeasurable 0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [expectedRenyiPairCosSum_of_lt_one (by linarith [hx.2]), norm_zero]

/-- Expected car count on a general interval `[a, b]` satisfies `𝔼[K(a, b)] = u₁(b - a)`
(Section 3.1 line 269). -/
theorem integral_renyiCount_eq_expectedRenyiCount (a b : ℝ) :
    ∫ ω, (renyiCount a b ω : ℝ) ∂renyiSampleMeasure = expectedRenyiCount (b - a) := by
  have hb : b = a + (b - a) := by ring
  conv_lhs => rw [hb]
  rw [expectedRenyiCount_def]
  simp_rw [renyiCount_add_right]

/-- Expected vector sum on a general interval `[a, b]` satisfies `𝔼[F(a, b)] = Q(a) u₂(b - a)`. -/
theorem integral_renyiVectorSum_eq_circleRot_expected (a b : ℝ) :
    ∫ ω, renyiVectorSum a b ω ∂renyiSampleMeasure =
      circleRot a (expectedRenyiVectorSum (b - a)) := by
  have hb : b = a + (b - a) := by ring
  conv_lhs => rw [hb]
  rw [expectedRenyiVectorSum_def]
  simp_rw [renyiVectorSum_add_right]
  exact (circleRot a).integral_comp_comm (integrable_renyiVectorSum 0 (b - a))

/-- Expected pairwise inner-product sum on a general interval `[a, b]` satisfies
`𝔼[E₂(a, b)] = u₃(b - a)`. -/
theorem integral_renyiPairCosSum_eq_expected (a b : ℝ) :
    ∫ ω, renyiPairCosSum a b ω ∂renyiSampleMeasure = expectedRenyiPairCosSum (b - a) := by
  have hb : b = a + (b - a) := by ring
  conv_lhs => rw [hb]
  rw [expectedRenyiPairCosSum_def]
  simp_rw [renyiPairCosSum_add_right]

/-! ### 3. Integral Equations (Section 3, Propositions 3–5) -/

private lemma integrable_condLeft {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) {Φ : PointConfig ℝ → E} (hΦ : Measurable Φ)
    {C : ℝ} (hbdd : ∀ S : Finset ℝ, IsValidCarSet a y S → ‖Φ (PointConfig.ofFinset S)‖ ≤ C) :
    Integrable (fun ω ↦ Φ (renyiPointConfigCondLeft a b y ω)) renyiSampleMeasure :=
  Integrable.of_bound
    (hΦ.comp (measurable_renyiPointConfigCondLeft a b y)).aestronglyMeasurable (max C 0)
    (.of_forall fun ω ↦ by
      rw [renyiPointConfigCondLeft_def]
      exact (hbdd _ (isValidCarSet_renyiFinsetCondLeft hy ω)).trans (le_max_left _ _))

private lemma integrable_condRight {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) {Φ : PointConfig ℝ → E} (hΦ : Measurable Φ)
    {C : ℝ} (hbdd : ∀ S : Finset ℝ, IsValidCarSet (y + 1) b S → ‖Φ (PointConfig.ofFinset S)‖ ≤ C) :
    Integrable (fun ω ↦ Φ (renyiPointConfigCondRight a b y ω)) renyiSampleMeasure :=
  Integrable.of_bound
    (hΦ.comp (measurable_renyiPointConfigCondRight a b y)).aestronglyMeasurable (max C 0)
    (.of_forall fun ω ↦ by
      rw [renyiPointConfigCondRight_def]
      exact (hbdd _ (isValidCarSet_renyiFinsetCondRight hy ω)).trans (le_max_left _ _))

private lemma integral_condLeft_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) {Φ : PointConfig ℝ → E} (hΦ : Measurable Φ) :
    ∫ ω, Φ (renyiPointConfigCondLeft a b y ω) ∂renyiSampleMeasure =
      ∫ ω, Φ (renyiPointConfig a y ω) ∂renyiSampleMeasure := by
  calc
    ∫ ω, Φ (renyiPointConfigCondLeft a b y ω) ∂renyiSampleMeasure =
        ∫ ξ, Φ ξ ∂(renyiSampleMeasure.map (renyiPointConfigCondLeft a b y)) :=
      (integral_map (measurable_renyiPointConfigCondLeft a b y).aemeasurable
        hΦ.aestronglyMeasurable).symm
    _ = ∫ ξ, Φ ξ ∂(renyiSampleMeasure.map (renyiPointConfig a y)) := by
      rw [(hasLaw_renyiPointConfig_left hy).map_eq]
    _ = ∫ ω, Φ (renyiPointConfig a y ω) ∂renyiSampleMeasure :=
      integral_map (measurable_renyiPointConfig a y).aemeasurable hΦ.aestronglyMeasurable

private lemma integral_condRight_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) {Φ : PointConfig ℝ → E} (hΦ : Measurable Φ) :
    ∫ ω, Φ (renyiPointConfigCondRight a b y ω) ∂renyiSampleMeasure =
      ∫ ω, Φ (renyiPointConfig (y + 1) b ω) ∂renyiSampleMeasure := by
  calc
    ∫ ω, Φ (renyiPointConfigCondRight a b y ω) ∂renyiSampleMeasure =
        ∫ ξ, Φ ξ ∂(renyiSampleMeasure.map (renyiPointConfigCondRight a b y)) :=
      (integral_map (measurable_renyiPointConfigCondRight a b y).aemeasurable
        hΦ.aestronglyMeasurable).symm
    _ = ∫ ξ, Φ ξ ∂(renyiSampleMeasure.map (renyiPointConfig (y + 1) b)) := by
      rw [(hasLaw_renyiPointConfig_right hy).map_eq]
    _ = ∫ ω, Φ (renyiPointConfig (y + 1) b ω) ∂renyiSampleMeasure :=
      integral_map (measurable_renyiPointConfig (y + 1) b).aemeasurable hΦ.aestronglyMeasurable

private lemma integral_renyiCountCond_zero (x y : ℝ) (hy : y ∈ Set.Icc 0 (x - 1)) :
    ∫ ω, (renyiCountCond 0 x y ω : ℝ) ∂renyiSampleMeasure =
      expectedRenyiCount y + expectedRenyiCount (x - 1 - y) + 1 := by
  let Φ_L : PointConfig ℝ → ℝ := fun ξ ↦ (pointConfigCount 0 y ξ : ℝ)
  let Φ_R : PointConfig ℝ → ℝ := fun ξ ↦ (pointConfigCount (y + 1) x ξ : ℝ)
  have hmL : Measurable Φ_L := measurable_from_top.comp (measurable_pointConfigCount 0 y)
  have hmR : Measurable Φ_R := measurable_from_top.comp (measurable_pointConfigCount (y + 1) x)
  have heq : (fun ω ↦ (renyiCountCond 0 x y ω : ℝ)) =
      fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω) +
        Φ_R (renyiPointConfigCondRight 0 x y ω) + 1 := by
    funext ω
    dsimp only [Φ_L, Φ_R]
    rw [renyiCountCond_splitting hy, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      renyiPointConfigCondLeft_def, renyiPointConfigCondRight_def,
      pointConfigCount_ofFinset_subset ((isValidCarSet_def _ _ _).mp
        (isValidCarSet_renyiFinsetCondLeft hy ω)).1,
      pointConfigCount_ofFinset_subset ((isValidCarSet_def _ _ _).mp
        (isValidCarSet_renyiFinsetCondRight hy ω)).1]
  have hL : Integrable (fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω)) renyiSampleMeasure :=
    integrable_condLeft hy hmL (C := (Nat.floor (y - 0) : ℝ)) fun S hS ↦ by
      dsimp only [Φ_L]
      rw [pointConfigCount_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast card_le_floor_of_isValidCarSet hS
  have hR : Integrable (fun ω ↦ Φ_R (renyiPointConfigCondRight 0 x y ω)) renyiSampleMeasure :=
    integrable_condRight hy hmR (C := (Nat.floor (x - (y + 1)) : ℝ)) fun S hS ↦ by
      dsimp only [Φ_R]
      rw [pointConfigCount_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast card_le_floor_of_isValidCarSet hS
  rw [heq,
    integral_add (f := fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω) +
        Φ_R (renyiPointConfigCondRight 0 x y ω)) (g := fun _ ↦ (1 : ℝ)) (hL.add hR)
      (integrable_const _),
    integral_add (f := fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω))
      (g := fun ω ↦ Φ_R (renyiPointConfigCondRight 0 x y ω)) hL hR,
    integral_condLeft_eq hy hmL, integral_condRight_eq hy hmR, integral_const]
  have h1 : (fun ω ↦ Φ_L (renyiPointConfig 0 y ω)) = fun ω ↦ (renyiCount 0 y ω : ℝ) := by
    funext ω; dsimp only [Φ_L]
    rw [renyiPointConfig_def, pointConfigCount_ofFinset_subset (renyiFinset_subset_Icc 0 y ω),
      renyiCount_def]
  have h2 : (fun ω ↦ Φ_R (renyiPointConfig (y + 1) x ω)) =
      fun ω ↦ (renyiCount (y + 1) x ω : ℝ) := by
    funext ω; dsimp only [Φ_R]
    rw [renyiPointConfig_def,
      pointConfigCount_ofFinset_subset (renyiFinset_subset_Icc (y + 1) x ω), renyiCount_def]
  rw [h1, h2, integral_renyiCount_eq_expectedRenyiCount (y + 1) x, ← expectedRenyiCount_def]
  have hsub : x - (y + 1) = x - 1 - y := by ring
  rw [hsub]
  simp

/-- **Proposition 3** (Equation (11), Section 3.1 lines 250–255): for `x > 1`, the expected
number of parked vehicles `u₁(x) = 𝔼[K(0, x)]` satisfies
`u₁(x) = (2 / (x - 1)) ∫_0^{x - 1} u₁(y) dy + 1`. -/
theorem expectedRenyiCount_integral_eq {x : ℝ} (hx : 1 < x) :
    expectedRenyiCount x =
      ((2 / (x - 1)) * ∫ y in (0 : ℝ)..(x - 1), expectedRenyiCount y) + 1 := by
  let Φ : PointConfig ℝ → ℝ := fun ξ ↦ (pointConfigCount 0 x ξ : ℝ)
  have hΦ : Measurable Φ := measurable_from_top.comp (measurable_pointConfigCount 0 x)
  have hdis := integral_renyiPointConfig_eq_intervalIntegral (Φ := Φ) (a := 0) (b := x)
    (C := (Nat.floor x : ℝ)) (by linarith) hΦ fun S hS ↦ by
      dsimp only [Φ]
      rw [pointConfigCount_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_floor_of_isValidCarSet hS)
  have heq_lhs : (fun ω ↦ Φ (renyiPointConfig 0 x ω)) = fun ω ↦ (renyiCount 0 x ω : ℝ) := by
    funext ω; dsimp only [Φ]
    rw [renyiPointConfig_def, pointConfigCount_ofFinset_subset (renyiFinset_subset_Icc 0 x ω),
      renyiCount_def]
  have heq_rhs : ∀ y, (fun ω ↦ Φ (renyiPointConfigCond 0 x y ω)) =
      fun ω ↦ (renyiCountCond 0 x y ω : ℝ) := fun y ↦ by
    funext ω; dsimp only [Φ]
    rw [renyiPointConfigCond_def, renyiPointConfig_def,
      pointConfigCount_ofFinset_subset (renyiFinset_subset_Icc 0 x _), renyiCountCond_def,
      renyiCount_def]
  simp_rw [heq_lhs, heq_rhs] at hdis
  simp only [← expectedRenyiCount_def, sub_zero, smul_eq_mul] at hdis
  have hcongr :
      ∫ y in (0 : ℝ)..(x - 1), ∫ ω, (renyiCountCond 0 x y ω : ℝ) ∂renyiSampleMeasure =
        ∫ y in (0 : ℝ)..(x - 1),
          (expectedRenyiCount y + expectedRenyiCount (x - 1 - y) + 1) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact integral_renyiCountCond_zero x y hy
  rw [hdis, hcongr]
  have hi1 : IntervalIntegrable expectedRenyiCount volume 0 (x - 1) :=
    intervalIntegrable_expectedRenyiCount (x - 1)
  have hi2 : IntervalIntegrable (fun y ↦ expectedRenyiCount (x - 1 - y)) volume 0 (x - 1) := by
    simpa [sub_zero] using (hi1.comp_sub_left (x - 1)).symm
  rw [intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_comp_sub_left expectedRenyiCount (x - 1),
    sub_self, sub_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hne : x - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Boundary counterexample for Proposition 3 at `x = 0`: `u₁(0) = 0`, whereas the
unguarded integral formula `(2 / (x - 1)) ∫_0^{x - 1} u₁(y) dy + 1` evaluates to `1`. -/
theorem expectedRenyiCount_zero_ne_rhs :
    expectedRenyiCount 0 ≠
      ((2 / ((0 : ℝ) - 1)) * ∫ y in (0 : ℝ)..((0 : ℝ) - 1), expectedRenyiCount y) + 1 := by
  have h0 : expectedRenyiCount 0 = 0 := expectedRenyiCount_of_lt_one (by norm_num)
  have hcongr : ∫ y in (-1 : ℝ)..0, expectedRenyiCount y = 0 := by
    have h : ∫ y in (-1 : ℝ)..0, expectedRenyiCount y = ∫ _ in (-1 : ℝ)..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy
      exact expectedRenyiCount_of_lt_one (by linarith [hy.2])
    rw [h, intervalIntegral.integral_zero]
  have hrhs :
      ((2 / ((0 : ℝ) - 1)) * ∫ y in (0 : ℝ)..((0 : ℝ) - 1), expectedRenyiCount y) + 1 = 1 := by
    have hsub : (0 : ℝ) - 1 = -1 := by norm_num
    rw [hsub, intervalIntegral.integral_symm, hcongr]
    norm_num
  rw [h0, hrhs]
  norm_num

private lemma integral_renyiVectorSumCond_zero (x y : ℝ) (hy : y ∈ Set.Icc 0 (x - 1)) :
    ∫ ω, renyiVectorSumCond 0 x y ω ∂renyiSampleMeasure =
      expectedRenyiVectorSum y +
        circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y)) + circleVec y := by
  let Φ_L := pointConfigCircleVecSum 0 y
  let Φ_R := pointConfigCircleVecSum (y + 1) x
  have hmL : Measurable Φ_L := measurable_pointConfigCircleVecSum 0 y
  have hmR : Measurable Φ_R := measurable_pointConfigCircleVecSum (y + 1) x
  have heq : renyiVectorSumCond 0 x y =
      fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω) +
        Φ_R (renyiPointConfigCondRight 0 x y ω) + circleVec y := by
    funext ω
    dsimp only [Φ_L, Φ_R]
    rw [renyiVectorSumCond_splitting hy, renyiPointConfigCondLeft_def,
      renyiPointConfigCondRight_def,
      pointConfigCircleVecSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp
        (isValidCarSet_renyiFinsetCondLeft hy ω)).1,
      pointConfigCircleVecSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp
        (isValidCarSet_renyiFinsetCondRight hy ω)).1]
  have hL : Integrable (fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω)) renyiSampleMeasure :=
    integrable_condLeft hy hmL (C := (Nat.floor (y - 0) : ℝ)) fun S hS ↦ by
      dsimp only [Φ_L]
      rw [pointConfigCircleVecSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1]
      exact (norm_finsetCircleVecSum_le S).trans
        (Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS))
  have hR : Integrable (fun ω ↦ Φ_R (renyiPointConfigCondRight 0 x y ω)) renyiSampleMeasure :=
    integrable_condRight hy hmR (C := (Nat.floor (x - (y + 1)) : ℝ)) fun S hS ↦ by
      dsimp only [Φ_R]
      rw [pointConfigCircleVecSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1]
      exact (norm_finsetCircleVecSum_le S).trans
        (Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS))
  rw [heq,
    integral_add (f := fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω) +
        Φ_R (renyiPointConfigCondRight 0 x y ω)) (g := fun _ ↦ circleVec y) (hL.add hR)
      (integrable_const _),
    integral_add (f := fun ω ↦ Φ_L (renyiPointConfigCondLeft 0 x y ω))
      (g := fun ω ↦ Φ_R (renyiPointConfigCondRight 0 x y ω)) hL hR,
    integral_condLeft_eq hy hmL, integral_condRight_eq hy hmR, integral_const]
  dsimp only [Φ_L, Φ_R]
  simp_rw [← renyiVectorSum_eq_pointConfigCircleVecSum]
  rw [integral_renyiVectorSum_eq_circleRot_expected (y + 1) x, ← expectedRenyiVectorSum_def]
  have hsub : x - (y + 1) = x - 1 - y := by ring
  rw [hsub]
  simp

/-- **Proposition 4** (Equation (12), Section 3.2 lines 276–282): for `x > 1`, the expected
centre vector sum `u₂(x) = 𝔼[F(0, x)]` satisfies
`u₂(x) = (1 / (x - 1)) ∫_0^{x - 1} (u₂(y) + Q(x - y) u₂(y) + v(y)) dy`. -/
theorem expectedRenyiVectorSum_integral_eq {x : ℝ} (hx : 1 < x) :
    expectedRenyiVectorSum x =
      (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1),
        (expectedRenyiVectorSum y + circleRot (x - y) (expectedRenyiVectorSum y) +
          circleVec y) := by
  have hdis := integral_renyiVectorSum_eq_intervalIntegral (a := 0) (b := x) (by linarith)
  simp only [← expectedRenyiVectorSum_def, sub_zero] at hdis
  have hcongr :
      ∫ y in (0 : ℝ)..(x - 1), ∫ ω, renyiVectorSumCond 0 x y ω ∂renyiSampleMeasure =
        ∫ y in (0 : ℝ)..(x - 1),
          (expectedRenyiVectorSum y +
            circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y)) + circleVec y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact integral_renyiVectorSumCond_zero x y hy
  rw [hdis, hcongr]
  congr 1
  have hi1 : IntervalIntegrable expectedRenyiVectorSum volume 0 (x - 1) :=
    intervalIntegrable_expectedRenyiVectorSum (x - 1)
  have hrot_meas : Measurable fun y : ℝ ↦
      circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y)) := by
    have hpair : Measurable fun y : ℝ ↦
        (y + 1, expectedRenyiVectorSum (x - 1 - y)) :=
      (measurable_id.add measurable_const).prodMk
        (measurable_expectedRenyiVectorSum.comp (measurable_const.sub measurable_id))
    exact contDiff_circleRot_uncurry.continuous.measurable.comp hpair
  have hi2 : IntervalIntegrable
      (fun y ↦ circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) volume 0 (x - 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (x - 1))) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound hrot_meas.aestronglyMeasurable (Nat.floor (x - 1) : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_circleRot]
    exact (norm_expectedRenyiVectorSum_le_floor _).trans
      (Nat.cast_le.mpr (Nat.floor_mono (by linarith [hy.1])))
  have hi2' : IntervalIntegrable
      (fun y ↦ circleRot (x - y) (expectedRenyiVectorSum y)) volume 0 (x - 1) := by
    have heq : (fun y ↦ circleRot (x - y) (expectedRenyiVectorSum y)) =
        fun y ↦ circleRot ((x - 1 - y) + 1) (expectedRenyiVectorSum (x - 1 - (x - 1 - y))) := by
      funext y
      have h1 : x - y = (x - 1 - y) + 1 := by ring
      have h2 : x - 1 - (x - 1 - y) = y := by ring
      rw [h1, h2]
    rw [heq]
    simpa [sub_zero] using (hi2.comp_sub_left (x - 1)).symm
  have hi3 : IntervalIntegrable circleVec volume 0 (x - 1) :=
    continuous_circleVec.intervalIntegrable 0 (x - 1)
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_add (hi1.add hi2') hi3, intervalIntegral.integral_add hi1 hi2']
  congr 2
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := x - 1)
    (fun y ↦ circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) (x - 1)
  simp only [sub_self, sub_zero] at hrev
  rw [← hrev]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have h1 : x - 1 - y + 1 = x - y := by ring
  have h2 : x - 1 - (x - 1 - y) = y := by ring
  rw [h1, h2]

private lemma integral_inner_renyiVectorSum_left_right {a b y : ℝ}
    (hy : y ∈ Set.Icc a (b - 1)) :
    ∫ ω, inner ℝ (pointConfigCircleVecSum a y (renyiPointConfigCondLeft a b y ω))
        (pointConfigCircleVecSum (y + 1) b (renyiPointConfigCondRight a b y ω))
        ∂renyiSampleMeasure =
      inner ℝ (∫ ω, renyiVectorSum a y ω ∂renyiSampleMeasure)
        (∫ ω, renyiVectorSum (y + 1) b ω ∂renyiSampleMeasure) := by
  let Φ : PointConfig ℝ × PointConfig ℝ → ℝ := fun q ↦
    inner ℝ (pointConfigCircleVecSum a y q.1) (pointConfigCircleVecSum (y + 1) b q.2)
  have hΦ_meas : Measurable Φ :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((measurable_pointConfigCircleVecSum a y).prodMap
        (measurable_pointConfigCircleVecSum (y + 1) b))
  have hm_pair : Measurable fun ω : ℕ → ℝ ↦
      (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω) :=
    (measurable_renyiPointConfigCondLeft a b y).prodMk (measurable_renyiPointConfigCondRight a b y)
  have hm_prod_map : Measurable (Prod.map (renyiPointConfig a y) (renyiPointConfig (y + 1) b)) :=
    (measurable_renyiPointConfig a y).prodMap (measurable_renyiPointConfig (y + 1) b)
  have hint_prod : Integrable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        inner ℝ (renyiVectorSum a y p.1) (renyiVectorSum (y + 1) b p.2))
      (renyiSampleMeasure.prod renyiSampleMeasure) := by
    have hm : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        inner ℝ (renyiVectorSum a y p.1) (renyiVectorSum (y + 1) b p.2) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        ((measurable_renyiVectorSum a y).prodMap (measurable_renyiVectorSum (y + 1) b))
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((Nat.floor (y - a) : ℝ) * (Nat.floor (b - (y + 1)) : ℝ)) (.of_forall fun p ↦ ?_)
    calc
      ‖inner ℝ (renyiVectorSum a y p.1) (renyiVectorSum (y + 1) b p.2)‖ ≤
          ‖renyiVectorSum a y p.1‖ * ‖renyiVectorSum (y + 1) b p.2‖ := norm_inner_le_norm _ _
      _ ≤ (Nat.floor (y - a) : ℝ) * (Nat.floor (b - (y + 1)) : ℝ) :=
        mul_le_mul (norm_renyiVectorSum_le_floor a y p.1)
          (norm_renyiVectorSum_le_floor (y + 1) b p.2) (norm_nonneg _) (Nat.cast_nonneg _)
  have h1 : ∫ ω, Φ (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω)
        ∂renyiSampleMeasure =
      ∫ q, Φ q ∂(renyiSampleMeasure.map fun ω ↦
        (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω)) :=
    (integral_map hm_pair.aemeasurable hΦ_meas.aestronglyMeasurable).symm
  have hm_pm :
      (renyiSampleMeasure.map (renyiPointConfig a y)).prod
          (renyiSampleMeasure.map (renyiPointConfig (y + 1) b)) =
        (renyiSampleMeasure.prod renyiSampleMeasure).map
          (Prod.map (renyiPointConfig a y) (renyiPointConfig (y + 1) b)) :=
    Measure.map_prod_map renyiSampleMeasure renyiSampleMeasure
      (measurable_renyiPointConfig a y) (measurable_renyiPointConfig (y + 1) b)
  rw [h1, map_renyiPointConfigCond_left_right hy, hm_pm,
    integral_map hm_prod_map.aemeasurable hΦ_meas.aestronglyMeasurable]
  have heq_f : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        Φ (Prod.map (renyiPointConfig a y) (renyiPointConfig (y + 1) b) p)) =
      fun p ↦ inner ℝ (renyiVectorSum a y p.1) (renyiVectorSum (y + 1) b p.2) := by
    funext p; dsimp only [Φ, Prod.map]
    rw [← renyiVectorSum_eq_pointConfigCircleVecSum, ← renyiVectorSum_eq_pointConfigCircleVecSum]
  rw [heq_f, integral_prod _ hint_prod]
  have h_inner_right : ∀ ω₁ : ℕ → ℝ,
      ∫ ω₂, inner ℝ (renyiVectorSum a y ω₁) (renyiVectorSum (y + 1) b ω₂) ∂renyiSampleMeasure =
        inner ℝ (renyiVectorSum a y ω₁) (∫ ω₂, renyiVectorSum (y + 1) b ω₂ ∂renyiSampleMeasure) :=
    fun ω₁ ↦ (innerSL ℝ (renyiVectorSum a y ω₁)).integral_comp_comm
      (integrable_renyiVectorSum (y + 1) b)
  simp_rw [h_inner_right]
  have hflip :
      (∫ ω₁, inner ℝ (renyiVectorSum a y ω₁)
          (∫ ω₂, renyiVectorSum (y + 1) b ω₂ ∂renyiSampleMeasure) ∂renyiSampleMeasure) =
        ∫ ω₁, innerSL ℝ (∫ ω₂, renyiVectorSum (y + 1) b ω₂ ∂renyiSampleMeasure)
          (renyiVectorSum a y ω₁) ∂renyiSampleMeasure := by
    refine integral_congr_ae (.of_forall fun ω₁ ↦ ?_)
    dsimp only; rw [real_inner_comm]; rfl
  rw [hflip, (innerSL ℝ _).integral_comp_comm (integrable_renyiVectorSum a y)]
  exact (real_inner_comm (∫ ω, renyiVectorSum (y + 1) b ω ∂renyiSampleMeasure)
    (∫ ω, renyiVectorSum a y ω ∂renyiSampleMeasure)).symm

private lemma integral_renyiPairCosSumCond_zero (x y : ℝ) (hy : y ∈ Set.Icc 0 (x - 1)) :
    ∫ ω, renyiPairCosSumCond 0 x y ω ∂renyiSampleMeasure =
      expectedRenyiPairCosSum y + expectedRenyiPairCosSum (x - 1 - y) +
        inner ℝ (expectedRenyiVectorSum y)
          (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) +
        inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
        inner ℝ (circleVec (-1)) (expectedRenyiVectorSum (x - 1 - y)) := by
  let ΦE_L := pointConfigPairCosSum 0 y
  let ΦE_R := pointConfigPairCosSum (y + 1) x
  let ΦF_L := pointConfigCircleVecSum 0 y
  let ΦF_R := pointConfigCircleVecSum (y + 1) x
  have hmEL : Measurable ΦE_L := measurable_pointConfigPairCosSum 0 y
  have hmER : Measurable ΦE_R := measurable_pointConfigPairCosSum (y + 1) x
  have hmFL : Measurable ΦF_L := measurable_pointConfigCircleVecSum 0 y
  have hmFR : Measurable ΦF_R := measurable_pointConfigCircleVecSum (y + 1) x
  have hEL_sub (ω : ℕ → ℝ) :
      finsetCirclePairCosSum (renyiFinsetCondLeft 0 x y ω) =
        ΦE_L (renyiPointConfigCondLeft 0 x y ω) := by
    dsimp only [ΦE_L]
    rw [renyiPointConfigCondLeft_def, pointConfigPairCosSum_ofFinset_subset
      ((isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondLeft hy ω)).1]
  have hER_sub (ω : ℕ → ℝ) :
      finsetCirclePairCosSum (renyiFinsetCondRight 0 x y ω) =
        ΦE_R (renyiPointConfigCondRight 0 x y ω) := by
    dsimp only [ΦE_R]
    rw [renyiPointConfigCondRight_def, pointConfigPairCosSum_ofFinset_subset
      ((isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondRight hy ω)).1]
  have hFL_sub (ω : ℕ → ℝ) :
      finsetCircleVecSum (renyiFinsetCondLeft 0 x y ω) =
        ΦF_L (renyiPointConfigCondLeft 0 x y ω) := by
    dsimp only [ΦF_L]
    rw [renyiPointConfigCondLeft_def, pointConfigCircleVecSum_ofFinset_subset
      ((isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondLeft hy ω)).1]
  have hFR_sub (ω : ℕ → ℝ) :
      finsetCircleVecSum (renyiFinsetCondRight 0 x y ω) =
        ΦF_R (renyiPointConfigCondRight 0 x y ω) := by
    dsimp only [ΦF_R]
    rw [renyiPointConfigCondRight_def, pointConfigCircleVecSum_ofFinset_subset
      ((isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondRight hy ω)).1]
  have heq : renyiPairCosSumCond 0 x y = fun ω ↦
      ΦE_L (renyiPointConfigCondLeft 0 x y ω) + ΦE_R (renyiPointConfigCondRight 0 x y ω) +
        inner ℝ (ΦF_L (renyiPointConfigCondLeft 0 x y ω))
          (ΦF_R (renyiPointConfigCondRight 0 x y ω)) +
        inner ℝ (circleVec y)
          (ΦF_L (renyiPointConfigCondLeft 0 x y ω) + ΦF_R (renyiPointConfigCondRight 0 x y ω)) := by
    funext ω
    rw [renyiPairCosSumCond_splitting hy, hEL_sub, hER_sub, hFL_sub, hFR_sub]
  have hE_L : Integrable (fun ω ↦ ΦE_L (renyiPointConfigCondLeft 0 x y ω)) renyiSampleMeasure :=
    integrable_condLeft hy hmEL (C := (Nat.floor (y - 0) : ℝ) ^ 2) fun S hS ↦ by
      dsimp only [ΦE_L]
      rw [pointConfigPairCosSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1,
        Real.norm_eq_abs]
      refine (abs_finsetCirclePairCosSum_le S).trans ?_
      have hle : (S.card : ℝ) ≤ (Nat.floor (y - 0) : ℝ) :=
        Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS)
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]; exact hle)
  have hE_R :
      Integrable (fun ω ↦ ΦE_R (renyiPointConfigCondRight 0 x y ω)) renyiSampleMeasure :=
    integrable_condRight hy hmER (C := (Nat.floor (x - (y + 1)) : ℝ) ^ 2) fun S hS ↦ by
      dsimp only [ΦE_R]
      rw [pointConfigPairCosSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1,
        Real.norm_eq_abs]
      refine (abs_finsetCirclePairCosSum_le S).trans ?_
      have hle : (S.card : ℝ) ≤ (Nat.floor (x - (y + 1)) : ℝ) :=
        Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS)
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]; exact hle)
  have hF_L : Integrable (fun ω ↦ ΦF_L (renyiPointConfigCondLeft 0 x y ω)) renyiSampleMeasure :=
    integrable_condLeft hy hmFL (C := (Nat.floor (y - 0) : ℝ)) fun S hS ↦ by
      dsimp only [ΦF_L]
      rw [pointConfigCircleVecSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1]
      exact (norm_finsetCircleVecSum_le S).trans
        (Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS))
  have hF_R :
      Integrable (fun ω ↦ ΦF_R (renyiPointConfigCondRight 0 x y ω)) renyiSampleMeasure :=
    integrable_condRight hy hmFR (C := (Nat.floor (x - (y + 1)) : ℝ)) fun S hS ↦ by
      dsimp only [ΦF_R]
      rw [pointConfigCircleVecSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1]
      exact (norm_finsetCircleVecSum_le S).trans
        (Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS))
  have hcross : Integrable (fun ω ↦ inner ℝ (ΦF_L (renyiPointConfigCondLeft 0 x y ω))
      (ΦF_R (renyiPointConfigCondRight 0 x y ω))) renyiSampleMeasure := by
    have hm_cross : Measurable fun ω : ℕ → ℝ ↦
        inner ℝ (ΦF_L (renyiPointConfigCondLeft 0 x y ω))
          (ΦF_R (renyiPointConfigCondRight 0 x y ω)) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        ((hmFL.comp (measurable_renyiPointConfigCondLeft 0 x y)).prodMk
          (hmFR.comp (measurable_renyiPointConfigCondRight 0 x y)))
    refine Integrable.of_bound hm_cross.aestronglyMeasurable
      ((Nat.floor (y - 0) : ℝ) * (Nat.floor (x - (y + 1)) : ℝ)) (.of_forall fun ω ↦ ?_)
    have hL_bnd : ‖ΦF_L (renyiPointConfigCondLeft 0 x y ω)‖ ≤ (Nat.floor (y - 0) : ℝ) := by
      rw [← hFL_sub ω]
      exact (norm_finsetCircleVecSum_le _).trans
        (Nat.cast_le.mpr (card_le_floor_of_isValidCarSet (isValidCarSet_renyiFinsetCondLeft hy ω)))
    have hR_bnd : ‖ΦF_R (renyiPointConfigCondRight 0 x y ω)‖ ≤ (Nat.floor (x - (y + 1)) : ℝ) := by
      rw [← hFR_sub ω]
      exact (norm_finsetCircleVecSum_le _).trans
        (Nat.cast_le.mpr (card_le_floor_of_isValidCarSet (isValidCarSet_renyiFinsetCondRight hy ω)))
    calc
      ‖inner ℝ (ΦF_L (renyiPointConfigCondLeft 0 x y ω))
          (ΦF_R (renyiPointConfigCondRight 0 x y ω))‖ ≤
        ‖ΦF_L (renyiPointConfigCondLeft 0 x y ω)‖ *
          ‖ΦF_R (renyiPointConfigCondRight 0 x y ω)‖ := norm_inner_le_norm _ _
      _ ≤ (Nat.floor (y - 0) : ℝ) * (Nat.floor (x - (y + 1)) : ℝ) :=
        mul_le_mul hL_bnd hR_bnd (norm_nonneg _) (Nat.cast_nonneg _)
  have hlin : Integrable (fun ω ↦ inner ℝ (circleVec y)
      (ΦF_L (renyiPointConfigCondLeft 0 x y ω) + ΦF_R (renyiPointConfigCondRight 0 x y ω)))
      renyiSampleMeasure :=
    (innerSL ℝ (circleVec y)).integrable_comp (hF_L.add hF_R)
  have hlin_eq :
      ∫ ω, inner ℝ (circleVec y)
          (ΦF_L (renyiPointConfigCondLeft 0 x y ω) + ΦF_R (renyiPointConfigCondRight 0 x y ω))
          ∂renyiSampleMeasure =
        inner ℝ (circleVec y)
          (∫ ω, (ΦF_L (renyiPointConfigCondLeft 0 x y ω) +
            ΦF_R (renyiPointConfigCondRight 0 x y ω)) ∂renyiSampleMeasure) :=
    (innerSL ℝ (circleVec y)).integral_comp_comm (hF_L.add hF_R)
  rw [heq,
    integral_add (f := fun ω ↦ ΦE_L (renyiPointConfigCondLeft 0 x y ω) +
        ΦE_R (renyiPointConfigCondRight 0 x y ω) +
        inner ℝ (ΦF_L (renyiPointConfigCondLeft 0 x y ω))
          (ΦF_R (renyiPointConfigCondRight 0 x y ω)))
      (g := fun ω ↦ inner ℝ (circleVec y)
        (ΦF_L (renyiPointConfigCondLeft 0 x y ω) + ΦF_R (renyiPointConfigCondRight 0 x y ω)))
      ((hE_L.add hE_R).add hcross) hlin,
    integral_add (f := fun ω ↦ ΦE_L (renyiPointConfigCondLeft 0 x y ω) +
        ΦE_R (renyiPointConfigCondRight 0 x y ω))
      (g := fun ω ↦ inner ℝ (ΦF_L (renyiPointConfigCondLeft 0 x y ω))
        (ΦF_R (renyiPointConfigCondRight 0 x y ω))) (hE_L.add hE_R) hcross,
    integral_add hE_L hE_R, integral_condLeft_eq hy hmEL, integral_condRight_eq hy hmER,
    integral_inner_renyiVectorSum_left_right hy, hlin_eq, integral_add hF_L hF_R,
    integral_condLeft_eq hy hmFL, integral_condRight_eq hy hmFR]
  dsimp only [ΦE_L, ΦE_R, ΦF_L, ΦF_R]
  simp_rw [← renyiPairCosSum_eq_pointConfigPairCosSum, ← renyiVectorSum_eq_pointConfigCircleVecSum]
  rw [integral_renyiPairCosSum_eq_expected (y + 1) x,
    integral_renyiVectorSum_eq_circleRot_expected (y + 1) x,
    ← expectedRenyiPairCosSum_def, ← expectedRenyiVectorSum_def]
  have hsub : x - (y + 1) = x - 1 - y := by ring
  rw [hsub, inner_add_right, inner_circleVec_circleRot_add_one]
  ring

/-- **Proposition 5** (Equation (13), Section 3.3 lines 298–307): for `x > 1`, the expected
pairwise inner-product sum `u₃(x) = 𝔼[E₂(0, x)]` satisfies
`u₃(x) = (2 / (x - 1)) ∫_0^{x - 1} u₃(y) dy + g₃(x)`. -/
theorem expectedRenyiPairCosSum_integral_eq {x : ℝ} (hx : 1 < x) :
    expectedRenyiPairCosSum x =
      ((2 / (x - 1)) * ∫ y in (0 : ℝ)..(x - 1), expectedRenyiPairCosSum y) +
        pairCosSourceTerm x := by
  have hdis := integral_renyiPairCosSum_eq_intervalIntegral (a := 0) (b := x) (by linarith)
  simp only [← expectedRenyiPairCosSum_def, sub_zero, smul_eq_mul] at hdis
  have hcongr :
      ∫ y in (0 : ℝ)..(x - 1), ∫ ω, renyiPairCosSumCond 0 x y ω ∂renyiSampleMeasure =
        ∫ y in (0 : ℝ)..(x - 1),
          ((expectedRenyiPairCosSum y + expectedRenyiPairCosSum (x - 1 - y)) +
            (inner ℝ (expectedRenyiVectorSum y)
                (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) +
              inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
              inner ℝ (circleVec (-1)) (expectedRenyiVectorSum (x - 1 - y)))) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    rw [integral_renyiPairCosSumCond_zero x y hy]
    ring
  rw [hdis, hcongr]
  have hi3 : IntervalIntegrable expectedRenyiPairCosSum volume 0 (x - 1) :=
    intervalIntegrable_expectedRenyiPairCosSum (x - 1)
  have hi3_rev :
      IntervalIntegrable (fun y ↦ expectedRenyiPairCosSum (x - 1 - y)) volume 0 (x - 1) := by
    simpa [sub_zero] using (hi3.comp_sub_left (x - 1)).symm
  have hi_cross : IntervalIntegrable (fun y ↦ inner ℝ (expectedRenyiVectorSum y)
      (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y)))) volume 0 (x - 1) := by
    have hmeas : Measurable fun y : ℝ ↦ inner ℝ (expectedRenyiVectorSum y)
        (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        (measurable_expectedRenyiVectorSum.prodMk
          (contDiff_circleRot_uncurry.continuous.measurable.comp
            ((measurable_id.add measurable_const).prodMk
              (measurable_expectedRenyiVectorSum.comp (measurable_const.sub measurable_id)))))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (x - 1))) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((Nat.floor (x - 1) : ℝ) * (Nat.floor (x - 1) : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    calc
      ‖inner ℝ (expectedRenyiVectorSum y)
          (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y)))‖ ≤
        ‖expectedRenyiVectorSum y‖ * ‖circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))‖ :=
        norm_inner_le_norm _ _
      _ ≤ (Nat.floor (x - 1) : ℝ) * (Nat.floor (x - 1) : ℝ) := by
        rw [norm_circleRot]
        exact mul_le_mul
          ((norm_expectedRenyiVectorSum_le_floor y).trans (Nat.cast_le.mpr (Nat.floor_mono hy.2)))
          ((norm_expectedRenyiVectorSum_le_floor _).trans
            (Nat.cast_le.mpr (Nat.floor_mono (by linarith [hy.1]))))
          (norm_nonneg _) (Nat.cast_nonneg _)
  have hi_vy : IntervalIntegrable
      (fun y ↦ inner ℝ (circleVec y) (expectedRenyiVectorSum y)) volume 0 (x - 1) := by
    have hmeas : Measurable fun y : ℝ ↦ inner ℝ (circleVec y) (expectedRenyiVectorSum y) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        (measurable_circleVec.prodMk measurable_expectedRenyiVectorSum)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (x - 1))) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Nat.floor (x - 1) : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    calc
      ‖inner ℝ (circleVec y) (expectedRenyiVectorSum y)‖ ≤
          ‖circleVec y‖ * ‖expectedRenyiVectorSum y‖ := norm_inner_le_norm _ _
      _ ≤ (Nat.floor (x - 1) : ℝ) := by
        rw [norm_circleVec, one_mul]
        exact (norm_expectedRenyiVectorSum_le_floor y).trans (Nat.cast_le.mpr (Nat.floor_mono hy.2))
  have hi_vm1 : IntervalIntegrable
      (fun y ↦ inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)) volume 0 (x - 1) := by
    have hmeas : Measurable fun y : ℝ ↦ inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y) :=
      (innerSL ℝ (circleVec (-1))).continuous.measurable.comp measurable_expectedRenyiVectorSum
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (x - 1))) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Nat.floor (x - 1) : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    calc
      ‖inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)‖ ≤
          ‖circleVec (-1)‖ * ‖expectedRenyiVectorSum y‖ := norm_inner_le_norm _ _
      _ ≤ (Nat.floor (x - 1) : ℝ) := by
        rw [norm_circleVec, one_mul]
        exact (norm_expectedRenyiVectorSum_le_floor y).trans (Nat.cast_le.mpr (Nat.floor_mono hy.2))
  have hi_vm1_rev : IntervalIntegrable
      (fun y ↦ inner ℝ (circleVec (-1)) (expectedRenyiVectorSum (x - 1 - y))) volume 0 (x - 1) := by
    simpa [sub_zero] using (hi_vm1.comp_sub_left (x - 1)).symm
  rw [intervalIntegral.integral_add (hi3.add hi3_rev) ((hi_cross.add hi_vy).add hi_vm1_rev),
    intervalIntegral.integral_add hi3 hi3_rev,
    intervalIntegral.integral_comp_sub_left expectedRenyiPairCosSum (x - 1),
    intervalIntegral.integral_add (hi_cross.add hi_vy) hi_vm1_rev,
    intervalIntegral.integral_comp_sub_left
      (fun y ↦ inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)) (x - 1)]
  simp only [sub_self, sub_zero]
  rw [← intervalIntegral.integral_add (hi_cross.add hi_vy) hi_vm1, pairCosSourceTerm_def]
  have hne : x - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-! ### 4. Mirror Symmetry of `Q(1) u₂(5)` and Closed-Form Analytic Evaluations -/

/-- Mirror reflection symmetry implies `(Q(1) u₂(5))₁ = 0` (Section 5 line 383). -/
theorem circleRot_one_expectedRenyiVectorSum_five_one :
    (circleRot 1 (expectedRenyiVectorSum 5)) 1 = 0 := by
  have heq : (circleRot 1 (expectedRenyiVectorSum 5)) 1 =
      ∫ ω, (circleRot 1 (renyiVectorSum 0 5 ω)) 1 ∂renyiSampleMeasure := by
    rw [expectedRenyiVectorSum_def]
    have hrot := (circleRot 1).integral_comp_comm (integrable_renyiVectorSum 0 5)
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).integral_comp_comm
      ((circleRot 1).integrable_comp (integrable_renyiVectorSum 0 5))
    exact (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hrot.symm).trans hproj.symm
  have hm_mir : Measurable fun ω : ℕ → ℝ ↦ (circleRot 1 (renyiVectorSum 0 5 ω)) 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable.comp
      ((circleRot 1).continuous.measurable.comp (measurable_renyiVectorSum 0 5))
  have hmir : (circleRot 1 (expectedRenyiVectorSum 5)) 1 =
      -(circleRot 1 (expectedRenyiVectorSum 5)) 1 := by
    rw [heq]
    have h1 : ∫ ω, (circleRot 1 (renyiVectorSum 0 5 ω)) 1 ∂renyiSampleMeasure =
        ∫ ω, (circleRot 1 (renyiVectorSum 0 5 (renyiMirrorSample ω))) 1 ∂renyiSampleMeasure := by
      conv_lhs => rw [← measurePreserving_renyiMirrorSample.map_eq]
      exact integral_map measurable_renyiMirrorSample.aemeasurable hm_mir.aestronglyMeasurable
    have hae : (fun ω ↦ (circleRot 1 (renyiVectorSum 0 5 (renyiMirrorSample ω))) 1)
        =ᵐ[renyiSampleMeasure] fun ω ↦ -(circleRot 1 (renyiVectorSum 0 5 ω)) 1 :=
      circleRot_one_renyiVectorSum_zero_five_mirrorSample_one
    conv_lhs => rw [h1, integral_congr_ae hae]
    exact integral_neg (fun ω ↦ (circleRot 1 (renyiVectorSum 0 5 ω)) 1)
  linarith

private lemma integral_expectedRenyiCount_eq_zero_of_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ y in (0 : ℝ)..b, expectedRenyiCount y = 0 := by
  rw [intervalIntegral.integral_of_le hb0, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ y in Set.Ioo (0 : ℝ) b, expectedRenyiCount y =
      ∫ _ in Set.Ioo (0 : ℝ) b, (0 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    exact expectedRenyiCount_of_lt_one (lt_of_lt_of_le hy.2 hb1)
  rw [hcongr, integral_zero]

/-- On `[1, 2]`, `u₁(x) = 1` identically (Section 4 lines 344–357). -/
theorem expectedRenyiCount_eq_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    expectedRenyiCount x = 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact expectedRenyiCount_one
  · rw [expectedRenyiCount_integral_eq hgt,
      integral_expectedRenyiCount_eq_zero_of_le_one (by linarith) (by linarith [hx.2])]
    ring

/-- On `[2, 3]`, `u₁(x) = (3 x - 5) / (x - 1)` (Section 4 line 357). -/
theorem expectedRenyiCount_eq_of_mem_Icc_two_three {x : ℝ} (hx : x ∈ Set.Icc 2 3) :
    expectedRenyiCount x = (3 * x - 5) / (x - 1) := by
  rw [expectedRenyiCount_integral_eq (by linarith [hx.1])]
  have hsplit : ∫ y in (0 : ℝ)..(x - 1), expectedRenyiCount y =
      (∫ y in (0 : ℝ)..1, expectedRenyiCount y) +
        (∫ y in (1 : ℝ)..(x - 1), expectedRenyiCount y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_expectedRenyiCount 1)
      ((intervalIntegrable_expectedRenyiCount (x - 1)).mono_set
        (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, by linarith [hx.1]⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hx.1], le_rfl⟩))))).symm
  have h12 : ∫ y in (1 : ℝ)..(x - 1), expectedRenyiCount y = x - 2 := by
    have h : ∫ y in (1 : ℝ)..(x - 1), expectedRenyiCount y =
        ∫ _ in (1 : ℝ)..(x - 1), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hx.1])] at hy
      exact expectedRenyiCount_eq_one_of_mem_Icc ⟨hy.1, by linarith [hy.2, hx.2]⟩
    rw [h, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [hsplit, integral_expectedRenyiCount_eq_zero_of_le_one zero_le_one le_rfl, h12]
  have hne : x - 1 ≠ 0 := by linarith [hx.1]
  field_simp [hne]
  ring

/-- At `x = 3`, `u₁(3) = 2`. -/
theorem expectedRenyiCount_three : expectedRenyiCount 3 = 2 := by
  rw [expectedRenyiCount_eq_of_mem_Icc_two_three ⟨by norm_num, le_rfl⟩]
  norm_num

/-- On `(1, 2]`, `u₂(x) = (1 / (x - 1)) ∫_0^{x - 1} v(y) dy` (Section 4 lines 344–357). -/
theorem expectedRenyiVectorSum_eq_of_mem_Ioc_one_two {x : ℝ} (hx : x ∈ Set.Ioc 1 2) :
    expectedRenyiVectorSum x =
      (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), circleVec y := by
  rw [expectedRenyiVectorSum_integral_eq hx.1]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith [hx.1]), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith [hx.1]), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy1 : y < 1 := lt_of_lt_of_le hy.2 (by linarith [hx.2])
  rw [expectedRenyiVectorSum_of_lt_one hy1, map_zero, add_zero, zero_add]

/-- For all `x ≤ 2`, `u₃(x) = 0` identically (Section 4 lines 344–357). -/
theorem expectedRenyiPairCosSum_eq_zero_of_le_two {x : ℝ} (hx : x ≤ 2) :
    expectedRenyiPairCosSum x = 0 := by
  by_cases hlt : x < 1
  · exact expectedRenyiPairCosSum_of_lt_one hlt
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with rfl | hgt
    · exact expectedRenyiPairCosSum_one
    · rw [expectedRenyiPairCosSum_integral_eq hgt]
      have h0 : ∫ y in (0 : ℝ)..(x - 1), expectedRenyiPairCosSum y = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        have h : ∫ y in Set.Ioo (0 : ℝ) (x - 1), expectedRenyiPairCosSum y =
            ∫ _ in Set.Ioo (0 : ℝ) (x - 1), (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          exact expectedRenyiPairCosSum_of_lt_one (lt_of_lt_of_le hy.2 (by linarith))
        rw [h, integral_zero]
      have hg3 : pairCosSourceTerm x = 0 := by
        rw [pairCosSourceTerm_def, intervalIntegral.integral_of_le (by linarith),
          integral_Ioc_eq_integral_Ioo]
        have h : ∫ y in Set.Ioo (0 : ℝ) (x - 1),
            (inner ℝ (expectedRenyiVectorSum y)
                (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) +
              inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
              inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)) =
            ∫ _ in Set.Ioo (0 : ℝ) (x - 1), (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          rw [expectedRenyiVectorSum_of_lt_one (lt_of_lt_of_le hy.2 (by linarith)),
            expectedRenyiVectorSum_of_lt_one (by linarith [hy.1])]
          simp
        rw [h, integral_zero, mul_zero]
      rw [h0, hg3]
      ring

end Papers.arxiv_2301_12115
