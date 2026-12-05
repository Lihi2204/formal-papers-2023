module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ConvergenceRates
public import Papers.arxiv_2311_17623.PolynomialBounds
public import Papers.arxiv_2311_17623.ShiftCriterion
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Counterexamples to Section 5 and Section 6 Source Discrepancies (`arXiv:2311.17623v1`)

This module formalizes compiling genuine-carrier counterexamples under all standing and local
assumptions for the Section 5 and Section 6 statement discrepancies noted in the formalization
notes, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Section 5 strict-convexity and uniqueness remark (`supremal.tex`, lines 631–632 and
   655–656)**: `counterexample_strictConvex_of_sign_cond` shows via the sign-step score
   `φ(u) = (1 / 2) 1_{[0, ∞)}(u) - (1 / 2) 1_{(-∞, 0)}(u)` and the symmetric Rademacher law
   `Q = TauCeti.Probability.rademacherMeasure` that `φ(u) < 0` for `u < 0` and `φ(u) > 0` for
   `u > 0` (even when `Q` is symmetric at `0` and `φ` is odd on `ℝ \ {0}`) does not imply that
   `v_φ(u) = (1 / 2) |u|` is strictly convex or that the population or empirical minimizer is
   unique (`0` and `1` are both minimizers; repaired under `StrictMono φ` in
   `PrimitiveLossConvolution.lean`).
2. **Section 5 symmetric-case right-derivative identity (`Remark`,
   `supremal.tex`, lines 655–660)**: `counterexample_symm_rightDeriv_nonzero_at_zero` shows via
   `φ(u) = u + (1 / 2) 1_{[0, ∞)}(u) - (1 / 2) 1_{(-∞, 0)}(u)` and
   `Q = TauCeti.Probability.rademacherMeasure` (`m = 0`, `x = 1`) that `φ(-u) = -φ(u)` for
   `u ≠ 0` and symmetry of `Q` around `m` do not imply `D^+ M(m - x) = -D^+ M(m + x)` when
   `φ(0) ≠ 0` and `Q {m - x} > 0` (repaired under either `φ(0) = 0` or `Q {m - x} = 0`).
3. **Theorem 2, Equation `(59)` (`\label{in2}`, `supremal.tex`, lines 818–824 and 852)**:
   `counterexample_equation_59` shows that the compiled factor `R_s(x)` in `(59)` fails with
   the proof's Bienaymé/Marcinkiewicz–Zygmund constant `B_2 = 1` (`supremal.tex:852`) for the
   asymmetric two-point distribution `Q = (1 / 2) δ_0 + (1 / 2) δ_1` and loss
   `h(y, t) = max(-(t - y), 0) + (1 / 10) max(t - y, 0)` (repaired to `R_s(-x)` in
   `inf_smallestConvexMEstimator_sub_poly_bound`).
4. **Corollary 7, Equation `(68)` (`supremal.tex`, line 901)**:
   `counterexample_corollary_7_equation_68` shows via `TauCeti.Probability.rademacherMeasure`
   and Paley–Zygmund that the compiled exponent `2` in `2 K_s Δ(x)^2` fails for both `K_2 = 8`
   at `x = 1 / 10` and for every real constant `K` as `x ↓ 0` (repaired to `-s` in
   `limsup_poly_tail_bounds_of_scaled_rightDeriv`).
5. **Section 5, Example 5 (`c ↓ 0` limit, `supremal.tex`, line 780)**:
   `counterexample_smoothedMedian_limit_discontinuous` shows via the symmetric Rademacher law
   `Q = TauCeti.Probability.rademacherMeasure` at `x = 1` that
   `(1 / (2 c)) ∫_{1 - c}^{1 + c} F(s) ds - 1 / 2 = 1 / 4` for all `c ∈ (0, 2)`, whereas
   `F(1) - 1 / 2 = 1 / 2`, refuting the unconditioned `c ↓ 0` limit without
   `ContinuousAt (cdf Q) x` (repaired in `tendsto_smoothedMedian_rightDeriv_nhdsGT_zero`).

## Main declarations

* `Papers.arxiv_2311_17623.counterexample_strictConvex_of_sign_cond`
* `Papers.arxiv_2311_17623.counterexample_symm_rightDeriv_nonzero_at_zero`
* `Papers.arxiv_2311_17623.counterexample_smoothedMedian_limit_discontinuous`
* `Papers.arxiv_2311_17623.counterexample_equation_59`
* `Papers.arxiv_2311_17623.counterexample_corollary_7_equation_68`

## Source correspondence

* `supremal.tex`, Section 5, lines 631–632, 655–660, and line 780 (`Example 5`); Section 6,
  lines 818–824 and 852 (`(59)`), and line 901 (`(68)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Shared two-point, product-space, and quadratic-loss helpers -/

section Helpers

private lemma isProbabilityMeasure_twoPoint (a b : ℝ) :
    IsProbabilityMeasure
      ((ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac a +
        (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integrable_twoPoint (a b : ℝ) (f : ℝ → ℝ) :
    Integrable f
      ((ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac a +
        (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac b) := by
  refine Integrable.add_measure ?_ ?_ <;>
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_twoPoint (a b : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂((ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac a +
        (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac b) =
      (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
  have ha : Integrable f ((ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hb : Integrable f ((ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  simp [smul_eq_mul]

private lemma iIndepFun_eval_infinitePi (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (∀ i : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω i)) ∧
      iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ ↦ Q) ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω i) Q (Measure.infinitePi fun _ ↦ Q)) :=
  ⟨measurable_pi_apply,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ (id : ℝ → ℝ))
      (fun _ ↦ measurable_id),
    fun i ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ Q) i).hasLaw⟩

private lemma sqHalf_hasDerivAt (y t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u - y) ^ 2) (t - y) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - y) ^ 2) (2 * (t - y) ^ 1 * 1) t :=
    ((hasDerivAt_id' t).sub_const y).pow 2
  convert h1.const_mul (1 / 2 : ℝ) using 1
  ring

private lemma sqHalf_setup {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hint_id : Integrable id Q) (hmean : ∫ y, y ∂Q = 0) :
    let h : ℝ → ℝ → ℝ := fun y t ↦ (1 / 2 : ℝ) * (t - y) ^ 2
    (∀ t, Measurable (fun y ↦ h y t)) ∧
      (∀ y, ConvexOn ℝ univ (h y)) ∧
      HasIntegrableOneSidedDerivs Q h ∧
      (∀ y t, rightDeriv (h y) t = t - y ∧ leftDeriv (h y) t = t - y) ∧
      (∀ t, rightDeriv (criterionFun Q h 0) t = t) ∧
      argminSet (criterionFun Q h 0) = {0} ∧
      (∀ {Ω : Type*} (X : ℕ → Ω → ℝ) {k : ℕ}, 1 ≤ k → ∀ ω : Ω,
        (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
          BddBelow (argminSet (empiricalCriterion h 0 X k ω)) ∧
          smallestConvexMEstimator h 0 X k ω =
            (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω) := by
  intro h
  have hmeas : ∀ t, Measurable (fun y ↦ h y t) := fun t ↦
    measurable_const.mul (((measurable_const.sub measurable_id)).pow_const 2)
  have hcvx : ∀ y, ConvexOn ℝ univ (h y) := fun y ↦ by
    have hsq : ConvexOn ℝ univ (fun t : ℝ ↦ (t - y) ^ 2) := by
      refine ⟨convex_univ, fun t _ u _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      have hid : a * t + b * u - y = a * (t - y) + b * (u - y) := by rw [hb_eq]; ring
      have hid2 : a * (t - y) ^ 2 + b * (u - y) ^ 2 - (a * (t - y) + b * (u - y)) ^ 2 =
          a * b * (t - u) ^ 2 := by rw [hb_eq]; ring
      rw [hid]
      nlinarith [mul_nonneg ha hb, sq_nonneg (t - u)]
    exact hsq.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hderiv : ∀ y t, rightDeriv (h y) t = t - y ∧ leftDeriv (h y) t = t - y := fun y t ↦
    have hd := sqHalf_hasDerivAt y t
    ⟨(rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv,
      (leftDeriv_eq_deriv hd.differentiableAt).trans hd.deriv⟩
  have hint_id' : Integrable (fun y : ℝ ↦ y) Q := hint_id
  have hint : HasIntegrableOneSidedDerivs Q h := fun t ↦ by
    have hint_sub : Integrable (fun y : ℝ ↦ t - y) Q := (integrable_const t).sub hint_id'
    have hr : (fun y ↦ rightDeriv (h y) t) = fun y ↦ t - y := funext fun y ↦ (hderiv y t).1
    have hl : (fun y ↦ leftDeriv (h y) t) = fun y ↦ t - y := funext fun y ↦ (hderiv y t).2
    rw [hr, hl]
    exact ⟨hint_sub, hint_sub⟩
  have hrd_M : ∀ t, rightDeriv (criterionFun Q h 0) t = t := fun t ↦ by
    rw [rightDeriv_criterionFun Q h hmeas hcvx hint 0 t]
    simp_rw [fun y ↦ (hderiv y t).1]
    rw [integral_sub (integrable_const t) hint_id', integral_const, probReal_univ, one_smul,
      hmean, sub_zero]
  have hld_M : ∀ t, leftDeriv (criterionFun Q h 0) t = t := fun t ↦ by
    rw [leftDeriv_criterionFun Q h hmeas hcvx hint 0 t]
    simp_rw [fun y ↦ (hderiv y t).2]
    rw [integral_sub (integrable_const t) hint_id', integral_const, probReal_univ, one_smul,
      hmean, sub_zero]
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint 0
  have huniq : argminSet (criterionFun Q h 0) = {0} := by
    ext t
    rw [mem_argminSet_iff_deriv hM_cvx t, hld_M t, hrd_M t, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h0 ↦ h0 ▸ ⟨le_rfl, le_rfl⟩⟩
  refine ⟨hmeas, hcvx, hint, hderiv, hrd_M, huniq, ?_⟩
  intro Ω X k hk ω
  have hMk_cvx := convexOn_empiricalCriterion h 0 X hcvx k ω
  have hMk_rd : ∀ t, rightDeriv (empiricalCriterion h 0 X k ω) t =
      t - (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω := fun t ↦ by
    rw [rightDeriv_empiricalCriterion h 0 X hcvx k ω t]
    simp_rw [fun i ↦ (hderiv (X i ω) t).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hk_ne, one_mul]
  have hMk_ld : ∀ t, leftDeriv (empiricalCriterion h 0 X k ω) t =
      t - (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω := fun t ↦ by
    rw [leftDeriv_empiricalCriterion h 0 X hcvx k ω t]
    simp_rw [fun i ↦ (hderiv (X i ω) t).2]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hk_ne, one_mul]
  have harg : argminSet (empiricalCriterion h 0 X k ω) =
      {(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω} := by
    ext t
    rw [mem_argminSet_iff_deriv hMk_cvx t, hMk_ld t, hMk_rd t, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h0 ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨harg ▸ singleton_nonempty _, harg ▸ bddBelow_singleton, ?_⟩
  rw [smallestConvexMEstimator_def, smallestArgmin_def, harg, csInf_singleton]

end Helpers

/-! ### 2. Counterexample 1: Theorem 2, equation `(59)` (`\label{in2}`, `supremal.tex:822, 852`) -/

section CounterexampleEq59

private def asymAbsLoss (y t : ℝ) : ℝ :=
  max (-(t - y)) 0 + (1 / 10 : ℝ) * max (t - y) 0

private lemma measurable_asymAbsLoss (t : ℝ) : Measurable (fun y ↦ asymAbsLoss y t) :=
  ((continuous_const.sub continuous_id).neg.max continuous_const).measurable.add
    (measurable_const.mul
      ((continuous_const.sub continuous_id).max continuous_const).measurable)

private lemma convexOn_asymAbsLoss (y : ℝ) : ConvexOn ℝ univ (asymAbsLoss y) := by
  have hlin : ∀ c : ℝ, ConvexOn ℝ univ (fun t : ℝ ↦ c * (t - y)) := fun c ↦
    ⟨convex_univ, fun t _ u _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      have hid : c * (a * t + b * u - y) = a * (c * (t - y)) + b * (c * (u - y)) := by
        rw [hb_eq]; ring
      exact hid.le⟩
  have hneg_eq : (fun t : ℝ ↦ max (-(t - y)) 0) = fun t ↦ max ((-1 : ℝ) * (t - y)) 0 :=
    funext fun t ↦ by ring_nf
  have hone_eq : (fun t : ℝ ↦ max (t - y) 0) = fun t ↦ max ((1 : ℝ) * (t - y)) 0 :=
    funext fun t ↦ by ring_nf
  have h1 : ConvexOn ℝ univ (fun t : ℝ ↦ max (-(t - y)) 0) := by
    rw [hneg_eq]
    exact (hlin (-1)).sup (convexOn_const 0 convex_univ)
  have h2_base : ConvexOn ℝ univ (fun t : ℝ ↦ max (t - y) 0) := by
    rw [hone_eq]
    exact (hlin 1).sup (convexOn_const 0 convex_univ)
  have h2 : ConvexOn ℝ univ (fun t : ℝ ↦ (1 / 10 : ℝ) * max (t - y) 0) :=
    h2_base.smul (by norm_num : (0 : ℝ) ≤ 1 / 10)
  exact h1.add h2

private lemma rightDeriv_asymAbsLoss (y t : ℝ) :
    rightDeriv (asymAbsLoss y) t = if t < y then -1 else (1 / 10 : ℝ) := by
  by_cases hty : t < y
  · simp only [hty, ↓reduceIte]
    have hd : HasDerivWithinAt (asymAbsLoss y) (-1) (Ioi t) t := by
      have h_eq : Set.EqOn (asymAbsLoss y) (fun u ↦ y - u) (Set.Ioo t y) := fun u hu ↦ by
        dsimp [asymAbsLoss]
        rw [max_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.2])]
        ring
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ y - u) (-1) (Ioi t) t := by
        simpa using ((hasDerivAt_id' t).const_sub y).hasDerivWithinAt
      have hnhds : Ioo t y ∈ 𝓝[Ioi t] t := Ioo_mem_nhdsGT hty
      exact hlin.congr_of_eventuallyEq (Eventually.mono hnhds fun u hu ↦ h_eq hu) (by
        dsimp [asymAbsLoss]
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring)
    exact hd.derivWithin (uniqueDiffWithinAt_Ioi t)
  · simp only [hty, ↓reduceIte]
    have hyt : y ≤ t := not_lt.mp hty
    have hd : HasDerivWithinAt (asymAbsLoss y) (1 / 10 : ℝ) (Ioi t) t := by
      have h_eq : Set.EqOn (asymAbsLoss y) (fun u ↦ (1 / 10 : ℝ) * (u - y)) (Set.Ici t) :=
        fun u hu ↦ by
          dsimp [asymAbsLoss]
          rw [max_eq_right (by linarith [mem_Ici.mp hu]),
            max_eq_left (by linarith [mem_Ici.mp hu])]
          ring
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ (1 / 10 : ℝ) * (u - y)) (1 / 10 : ℝ) (Ioi t) t := by
        simpa using (((hasDerivAt_id' t).sub_const y).const_mul (1 / 10 : ℝ)).hasDerivWithinAt
      exact hlin.congr (fun u hu ↦ h_eq (mem_Ioi.mp hu).le) (h_eq le_rfl)
    exact hd.derivWithin (uniqueDiffWithinAt_Ioi t)

private lemma leftDeriv_asymAbsLoss (y t : ℝ) :
    leftDeriv (asymAbsLoss y) t = if t ≤ y then -1 else (1 / 10 : ℝ) := by
  by_cases hty : t ≤ y
  · simp only [hty, ↓reduceIte]
    have hd : HasDerivWithinAt (asymAbsLoss y) (-1) (Iio t) t := by
      have h_eq : Set.EqOn (asymAbsLoss y) (fun u ↦ y - u) (Set.Iic t) := fun u hu ↦ by
        dsimp [asymAbsLoss]
        rw [max_eq_left (by linarith [mem_Iic.mp hu]),
          max_eq_right (by linarith [mem_Iic.mp hu])]
        ring
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ y - u) (-1) (Iio t) t := by
        simpa using ((hasDerivAt_id' t).const_sub y).hasDerivWithinAt
      exact hlin.congr (fun u hu ↦ h_eq (mem_Iio.mp hu).le) (h_eq le_rfl)
    exact hd.derivWithin (uniqueDiffWithinAt_Iio t)
  · simp only [hty, ↓reduceIte]
    have hyt : y < t := not_le.mp hty
    have hd : HasDerivWithinAt (asymAbsLoss y) (1 / 10 : ℝ) (Iio t) t := by
      have h_eq : Set.EqOn (asymAbsLoss y) (fun u ↦ (1 / 10 : ℝ) * (u - y)) (Set.Ioo y t) :=
        fun u hu ↦ by
          dsimp [asymAbsLoss]
          rw [max_eq_right (by linarith [hu.1]), max_eq_left (by linarith [hu.1])]
          ring
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ (1 / 10 : ℝ) * (u - y)) (1 / 10 : ℝ) (Iio t) t := by
        simpa using (((hasDerivAt_id' t).sub_const y).const_mul (1 / 10 : ℝ)).hasDerivWithinAt
      have hnhds : Ioo y t ∈ 𝓝[Iio t] t := Ioo_mem_nhdsLT hyt
      exact hlin.congr_of_eventuallyEq (Eventually.mono hnhds fun u hu ↦ h_eq hu) (by
        dsimp [asymAbsLoss]
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring)
    exact hd.derivWithin (uniqueDiffWithinAt_Iio t)

/-- **Counterexample to compiled equation `(59)`** (`\label{in2}`, `supremal.tex`, Section 6,
lines 818–824 and 852): Theorem 2 (`\label{poly}`, line 818) asserts under `(57)`
the existence of positive constants `B_s` for `(58)`–`(60)`, and its proof (line 852)
explicitly sets `B_2 = 1` via Bienaymé's equality in `(63)`. With
`Q = (1 / 2) δ_0 + (1 / 2) δ_1`, `h(y, t) = max(-(t - y), 0) + (1 / 10) max(t - y, 0)`, `t₀ = 0`,
`m = 1`, `s = 2`, `x₀ = 1`, `n = 1`, and `x = 1 / 2`, all hypotheses of Theorem 2 hold, yet in
`(59)` (`\label{in2}`, line 822) with `B_2 = marcinkiewiczZygmundConst 2 = 1`, the compiled RHS
with `R_2(1 / 2)` equals `16 / 81 < 1 / 2 ≤ P(∃ k ≥ 1, m̂_k - 1 < -1 / 2)` (repaired by
replacing `R_2(1 / 2)` with `R_2(-1 / 2) = 1`; varying the slope `1 / 10` to `ε ↓ 0` also
refutes any universal constant `B_2` independent of `(Q, h)`). -/
theorem counterexample_equation_59 :
    let Q : Measure ℝ :=
      (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac 0 +
        (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let h : ℝ → ℝ → ℝ := fun y t ↦ max (-(t - y)) 0 + (1 / 10 : ℝ) * max (t - y) 0
    IsProbabilityMeasure Q ∧
      (∀ t, Measurable (fun s ↦ h s t)) ∧
      (∀ s, ConvexOn ℝ univ (h s)) ∧
      HasIntegrableOneSidedDerivs Q h ∧
      argminSet (criterionFun Q h 0) = {1} ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) Q P) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂P,
        (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
          BddBelow (argminSet (empiricalCriterion h 0 X k ω))) ∧
      HasLocalRightDerivMoment Q h 1 2 1 ∧
      (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      (2 : ℝ) ^ (2 : ℝ) * marcinkiewiczZygmundConst 2 * rightDerivMoment Q h 1 2 (1 / 2) *
          ((-rightDeriv (criterionFun Q h 0) (1 - 1 / 2)) ^ (-(2 : ℝ))) *
          ((1 : ℝ) ^ (-(2 : ℝ) / 2)) <
        P.real {ω | ∃ k ≥ 1, smallestConvexMEstimator h 0 X k ω - 1 < -(1 / 2)} := by
  intro Q P X h
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_twoPoint 0 1
  have h_eq : h = asymAbsLoss := rfl
  have hmeas : ∀ t, Measurable (fun s ↦ h s t) := measurable_asymAbsLoss
  have hcvx : ∀ s, ConvexOn ℝ univ (h s) := convexOn_asymAbsLoss
  have hint : HasIntegrableOneSidedDerivs Q h := fun t ↦
    ⟨integrable_twoPoint 0 1 _, integrable_twoPoint 0 1 _⟩
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint 0
  have hrd_M : ∀ t, rightDeriv (criterionFun Q h 0) t =
      (1 / 2 : ℝ) * (if t < 0 then -1 else 1 / 10) +
        (1 / 2 : ℝ) * (if t < 1 then -1 else 1 / 10) := fun t ↦ by
    rw [rightDeriv_criterionFun Q h hmeas hcvx hint 0 t, integral_twoPoint]
    simp_rw [h_eq, rightDeriv_asymAbsLoss]
  have hld_M : ∀ t, leftDeriv (criterionFun Q h 0) t =
      (1 / 2 : ℝ) * (if t ≤ 0 then -1 else 1 / 10) +
        (1 / 2 : ℝ) * (if t ≤ 1 then -1 else 1 / 10) := fun t ↦ by
    rw [leftDeriv_criterionFun Q h hmeas hcvx hint 0 t, integral_twoPoint]
    simp_rw [h_eq, leftDeriv_asymAbsLoss]
  have huniq : argminSet (criterionFun Q h 0) = {1} := by
    ext t
    rw [mem_argminSet_iff_deriv hM_cvx t, hld_M t, hrd_M t, mem_singleton_iff]
    constructor
    · rintro ⟨hld, hrd⟩
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · split_ifs at hrd <;> linarith
      · rfl
      · split_ifs at hld <;> linarith
    · rintro rfl
      norm_num
  obtain ⟨hX, hindep, hlaw⟩ := iIndepFun_eval_infinitePi Q
  have hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h 0 X k ω)) := by
    intro k hk
    refine Eventually.of_forall fun ω ↦ ?_
    let C : ℝ := (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, h (X i ω) 0
    let D : ℝ := (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlow_top : ∀ t : ℝ, (1 / 10 : ℝ) * (t - D) - C ≤ empiricalCriterion h 0 X k ω t := by
      intro t
      rw [empiricalCriterion_def]
      have hterm : ∀ i ∈ Finset.range k,
          (1 / 10 : ℝ) * (t - X i ω) - h (X i ω) 0 ≤ h (X i ω) t - h (X i ω) 0 := fun i _ ↦ by
        dsimp [h]; linarith [le_max_left (t - X i ω) 0, le_max_right (-(t - X i ω)) 0]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (k : ℝ))
      refine hmul.trans_eq' ?_
      dsimp [C, D]
      field_simp [hk_pos.ne']
    have hlow_bot : ∀ t : ℝ, (D - t) - C ≤ empiricalCriterion h 0 X k ω t := by
      intro t
      rw [empiricalCriterion_def]
      have hterm : ∀ i ∈ Finset.range k,
          (X i ω - t) - h (X i ω) 0 ≤ h (X i ω) t - h (X i ω) 0 := fun i _ ↦ by
        dsimp [h]
        have h1 : -(t - X i ω) ≤ max (-(t - X i ω)) 0 := le_max_left _ _
        have h2 : (0 : ℝ) ≤ (1 / 10 : ℝ) * max (t - X i ω) 0 :=
          mul_nonneg (by norm_num) (le_max_right _ _)
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (k : ℝ))
      refine hmul.trans_eq' ?_
      dsimp [C, D]
      field_simp [hk_pos.ne']
    have htop : Tendsto (empiricalCriterion h 0 X k ω) atTop atTop :=
      tendsto_atTop_mono hlow_top
        ((((Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10)
          ((tendsto_id : Tendsto id atTop atTop).atTop_add
            (tendsto_const_nhds (x := -D)))).atTop_add
            (tendsto_const_nhds (x := -C)))).congr fun t ↦ by dsimp [id]; ring)
    have hbot : Tendsto (empiricalCriterion h 0 X k ω) atBot atTop :=
      tendsto_atTop_mono hlow_bot
        (((tendsto_neg_atBot_atTop (G := ℝ)).atTop_add
          (tendsto_const_nhds (x := D - C))).congr fun t ↦ by ring)
    have hcomp := isCompact_nonempty_argminSet_of_coercive
      (convexOn_empiricalCriterion h 0 X hcvx k ω) htop hbot
    exact ⟨hcomp.2, hcomp.1.bddBelow⟩
  have hmom : HasLocalRightDerivMoment Q h 1 2 1 := by
    rw [hasLocalRightDerivMoment_def]
    exact ⟨zero_lt_one, fun x _ ↦ integrable_twoPoint 0 1 _⟩
  have hrhs_val :
      (2 : ℝ) ^ (2 : ℝ) * marcinkiewiczZygmundConst 2 * rightDerivMoment Q h 1 2 (1 / 2) *
          ((-rightDeriv (criterionFun Q h 0) (1 - 1 / 2)) ^ (-(2 : ℝ))) *
          ((1 : ℝ) ^ (-(2 : ℝ) / 2)) = (16 / 81 : ℝ) := by
    have hR : rightDerivMoment Q h 1 2 (1 / 2) = (1 / 100 : ℝ) := by
      rw [rightDerivMoment_def, integral_twoPoint]
      simp_rw [h_eq, rightDeriv_asymAbsLoss]
      norm_num
    have hrd_half : -rightDeriv (criterionFun Q h 0) (1 - 1 / 2) = (9 / 20 : ℝ) := by
      rw [hrd_M]
      norm_num
    rw [marcinkiewiczZygmundConst_two, hR, hrd_half]
    norm_num
  have hlhs_ge : (1 / 2 : ℝ) ≤
      P.real {ω | ∃ k ≥ 1, smallestConvexMEstimator h 0 X k ω - 1 < -(1 / 2)} := by
    have hsub : {ω : ℕ → ℝ | X 0 ω = 0} ⊆
        {ω | ∃ k ≥ 1, smallestConvexMEstimator h 0 X k ω - 1 < -(1 / 2)} := by
      intro ω hω0
      rw [Set.mem_ofPred_eq] at hω0
      refine ⟨1, le_rfl, ?_⟩
      have hemp1 := convexOn_empiricalCriterion h 0 X hcvx 1 ω
      have h0_mem : (0 : ℝ) ∈ argminSet (empiricalCriterion h 0 X 1 ω) := by
        rw [mem_argminSet_iff_deriv hemp1 0, leftDeriv_empiricalCriterion h 0 X hcvx 1 ω 0,
          rightDeriv_empiricalCriterion h 0 X hcvx 1 ω 0]
        simp only [Nat.cast_one, one_div, inv_one, Finset.range_one, Finset.sum_singleton,
          one_mul, X, hω0, h_eq, leftDeriv_asymAbsLoss, rightDeriv_asymAbsLoss]
        norm_num
      have hle_zero : smallestConvexMEstimator h 0 X 1 ω ≤ 0 := by
        rw [smallestConvexMEstimator_def,
          smallestArgmin_le_iff_rightDeriv_nonneg hemp1 ⟨0, h0_mem⟩ ?_ 0]
        · rw [rightDeriv_empiricalCriterion h 0 X hcvx 1 ω 0]
          simp only [Nat.cast_one, one_div, inv_one, Finset.range_one, Finset.sum_singleton,
            one_mul, X, hω0, h_eq, rightDeriv_asymAbsLoss]
          norm_num
        · refine ⟨-1, fun t ht ↦ ?_⟩
          by_contra hlt
          push Not at hlt
          have hrd_t := ((mem_argminSet_iff_deriv hemp1 t).mp ht).2
          rw [rightDeriv_empiricalCriterion h 0 X hcvx 1 ω t] at hrd_t
          simp only [Nat.cast_one, one_div, inv_one, Finset.range_one, Finset.sum_singleton,
            one_mul, X, hω0, h_eq, rightDeriv_asymAbsLoss] at hrd_t
          split_ifs at hrd_t <;> linarith
      linarith
    have hp0 : P.real {ω : ℕ → ℝ | X 0 ω = 0} = (1 / 2 : ℝ) := by
      have hev : {ω : ℕ → ℝ | X 0 ω = 0} = X 0 ⁻¹' {(0 : ℝ)} := rfl
      rw [hev, Measure.real, ← Measure.map_apply (hX 0) (measurableSet_singleton 0),
        (hlaw 0).map_eq]
      simp only [Q, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), Set.indicator_singleton,
        Pi.single_eq_same]
      norm_num
    exact hp0.symm.trans_le (measureReal_mono hsub)
  refine ⟨hQ_prob, hmeas, hcvx, hint, huniq, hX, hindep, hlaw, hemp, hmom,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hrhs_val]
  linarith

end CounterexampleEq59

/-! ### 3. Counterexample 2: Corollary 7, equation `(68)` (`supremal.tex:901`) -/

section CounterexampleCor7

private lemma rademacher_sq_and_fourth_moment (n : ℕ) :
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    (∫ ω, (∑ i ∈ Finset.range n, X i ω) ∂P = 0) ∧
      (∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 2 ∂P = (n : ℝ)) ∧
      (∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 4 ∂P ≤ 3 * (n : ℝ) ^ 2) := by
  intro Q P X
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  obtain ⟨hX, hindep, hlaw⟩ := iIndepFun_eval_infinitePi Q
  have hX_ae_sq : ∀ i : ℕ, ∀ᵐ ω ∂P, X i ω ^ 2 = 1 := fun i ↦ by
    have hQ_ae : ∀ᵐ y ∂Q, y ^ 2 = 1 := by
      rw [ae_iff]
      have hsub : {y : ℝ | ¬ y ^ 2 = 1} ⊆ ({(-1 : ℝ), 1} : Set ℝ)ᶜ := fun y hy ↦ by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun h1 ↦ hy (by rw [h1]; norm_num), fun h2 ↦ hy (by rw [h2]; norm_num)⟩
      refine measure_mono_null hsub ?_
      dsimp only [Q]
      rw [TauCeti.Probability.rademacherMeasure_eq]
      simp
    exact ((hlaw i).ae_iff (((measurable_id.pow_const 2) (measurableSet_singleton 1)).mem)).mpr
      hQ_ae
  have hX_ae_abs : ∀ i : ℕ, ∀ᵐ ω ∂P, |X i ω| ≤ 1 := fun i ↦ by
    filter_upwards [hX_ae_sq i] with ω hω
    have h1 : |X i ω| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, hω]; norm_num
    nlinarith [abs_nonneg (X i ω)]
  have hS_int : ∀ m (p : ℕ), Integrable (fun ω ↦ (∑ i ∈ Finset.range m, X i ω) ^ p) P := by
    intro m p
    refine (integrable_const ((m : ℝ) ^ p)).mono'
      ((Finset.measurable_fun_sum _ fun i _ ↦ hX i).pow_const p).aestronglyMeasurable ?_
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range m, |X i ω| ≤ 1 :=
      (ae_ball_iff (Finset.range m).countable_toSet).mpr fun i _ ↦ hX_ae_abs i
    filter_upwards [hall] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    have htri : |∑ i ∈ Finset.range m, X i ω| ≤ (m : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range m, |X i ω|
          ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ hω i hi
        _ = (m : ℝ) := by simp
    exact pow_le_pow_left₀ (abs_nonneg _) htri p
  have hX_mean : ∀ i : ℕ, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    rw [(hlaw i).integral_eq]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hX_sq : ∀ i : ℕ, ∫ ω, X i ω ^ 2 ∂P = 1 := fun i ↦ by
    have h1 : (fun ω ↦ X i ω ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := hX_ae_sq i
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hX_fourth : ∀ i : ℕ, ∫ ω, X i ω ^ 4 ∂P = 1 := fun i ↦ by
    have h1 : (fun ω ↦ X i ω ^ 4) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hX_ae_sq i] with ω hω
      calc X i ω ^ 4 = (X i ω ^ 2) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hω]
        _ = 1 := one_pow 2
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hX_int_pow : ∀ i (p : ℕ), Integrable (fun ω ↦ X i ω ^ p) P := fun i p ↦ by
    refine (integrable_const (1 : ℝ)).mono' ((hX i).pow_const p).aestronglyMeasurable ?_
    filter_upwards [hX_ae_abs i] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hω
  have hS_mean : ∀ m : ℕ, ∫ ω, ∑ i ∈ Finset.range m, X i ω ∂P = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h_eq : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω) =
          fun ω ↦ (∑ i ∈ Finset.range k, X i ω) + X k ω :=
        funext fun ω ↦ Finset.sum_range_succ _ k
      have hSk : Integrable (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) P := by
        simpa using hS_int k 1
      have hXk : Integrable (X k) P := by simpa using hX_int_pow k 1
      rw [h_eq, integral_add hSk hXk, ih, hX_mean k, add_zero]
  have hind_Sn : ∀ m : ℕ,
      IndepFun (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) (X m) P := fun m ↦ by
    have hdisj : Disjoint (Finset.range m) {m} := by simp
    have hfin := hindep.indepFun_finset (Finset.range m) {m} hdisj hX
    let f₁ : (↥(Finset.range m) → ℝ) → ℝ := fun g ↦ ∑ i : ↥(Finset.range m), g i
    let f₂ : (({m} : Finset ℕ) → ℝ) → ℝ := fun g ↦ g ⟨m, Finset.mem_singleton_self m⟩
    have hcomp :
        IndepFun (f₁ ∘ fun a (i : ↥(Finset.range m)) ↦ a i.1)
          (f₂ ∘ fun a (i : ({m} : Finset ℕ)) ↦ a i.1) P :=
      hfin.comp (Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
    have hlhs : f₁ ∘ (fun a (i : ↥(Finset.range m)) ↦ a i.1) =
        fun ω ↦ ∑ i ∈ Finset.range m, X i ω := by
      ext ω; dsimp [f₁]; exact Finset.sum_coe_sort (Finset.range m) (fun i ↦ X i ω)
    have hrhs : f₂ ∘ (fun a (i : ({m} : Finset ℕ)) ↦ a i.1) = X m := rfl
    rwa [hlhs, hrhs] at hcomp
  induction n with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih1, ih2, ih4⟩ := ih
    let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ i ∈ Finset.range m, X i ω
    have hS_meas : Measurable S := Finset.measurable_fun_sum _ fun i _ ↦ hX i
    have hind : IndepFun S (X m) P := hind_Sn m
    have hS_int1 : Integrable S P := by simpa [S] using hS_int m 1
    have hS_int2 : Integrable (fun ω ↦ S ω ^ 2) P := hS_int m 2
    have hS_int3 : Integrable (fun ω ↦ S ω ^ 3) P := hS_int m 3
    have hS_int4 : Integrable (fun ω ↦ S ω ^ 4) P := hS_int m 4
    have hX1 : Integrable (X m) P := by simpa using hX_int_pow m 1
    have h2 : ∫ ω, (S ω + X m ω) ^ 2 ∂P = ((m + 1 : ℕ) : ℝ) := by
      have hexp : (fun ω ↦ (S ω + X m ω) ^ 2) =
          fun ω ↦ (S ω ^ 2 + 2 * (S ω * X m ω)) + X m ω ^ 2 := by
        ext ω; ring
      have hSX : ∫ ω, S ω * X m ω ∂P = 0 := by
        rw [hind.integral_fun_mul_eq_mul_integral hS_meas.aestronglyMeasurable
          (hX m).aestronglyMeasurable, ih1, zero_mul]
      have hint_SX : Integrable (fun ω ↦ S ω * X m ω) P := hind.integrable_mul hS_int1 hX1
      have h12 : Integrable (fun ω ↦ S ω ^ 2 + 2 * (S ω * X m ω)) P :=
        hS_int2.add (hint_SX.const_mul 2)
      have h2m : Integrable (fun ω ↦ 2 * (S ω * X m ω)) P := hint_SX.const_mul 2
      rw [hexp, integral_add h12 (hX_int_pow m 2), integral_add hS_int2 h2m, integral_const_mul,
        hSX, ih2, hX_sq m]
      push_cast; ring
    have h4 : ∫ ω, (S ω + X m ω) ^ 4 ∂P ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hexp : (fun ω ↦ (S ω + X m ω) ^ 4) = fun ω ↦
          (((S ω ^ 4 + 4 * (S ω ^ 3 * X m ω)) + 6 * (S ω ^ 2 * X m ω ^ 2)) +
            4 * (S ω * X m ω ^ 3)) + X m ω ^ 4 := by
        ext ω; ring
      have hcomp31 : IndepFun (fun ω ↦ S ω ^ 3) (X m) P :=
        hind.comp (measurable_id.pow_const 3) measurable_id
      have hcomp22 : IndepFun (fun ω ↦ S ω ^ 2) (fun ω ↦ X m ω ^ 2) P :=
        hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have hcomp13 : IndepFun S (fun ω ↦ X m ω ^ 3) P :=
        hind.comp measurable_id (measurable_id.pow_const 3)
      have h31 : ∫ ω, S ω ^ 3 * X m ω ∂P = 0 := by
        rw [hcomp31.integral_fun_mul_eq_mul_integral
          (hS_meas.pow_const 3).aestronglyMeasurable (hX m).aestronglyMeasurable,
          hX_mean m, mul_zero]
      have h22 : ∫ ω, S ω ^ 2 * X m ω ^ 2 ∂P = (m : ℝ) := by
        rw [hcomp22.integral_fun_mul_eq_mul_integral
          (hS_meas.pow_const 2).aestronglyMeasurable ((hX m).pow_const 2).aestronglyMeasurable,
          ih2, hX_sq m, mul_one]
      have h13 : ∫ ω, S ω * X m ω ^ 3 ∂P = 0 := by
        rw [hcomp13.integral_fun_mul_eq_mul_integral
          hS_meas.aestronglyMeasurable ((hX m).pow_const 3).aestronglyMeasurable, ih1, zero_mul]
      have hint31 : Integrable (fun ω ↦ 4 * (S ω ^ 3 * X m ω)) P :=
        (hcomp31.integrable_mul hS_int3 hX1).const_mul 4
      have hint22 : Integrable (fun ω ↦ 6 * (S ω ^ 2 * X m ω ^ 2)) P :=
        (hcomp22.integrable_mul hS_int2 (hX_int_pow m 2)).const_mul 6
      have hint13 : Integrable (fun ω ↦ 4 * (S ω * X m ω ^ 3)) P :=
        (hcomp13.integrable_mul hS_int1 (hX_int_pow m 3)).const_mul 4
      have hs1 : Integrable (fun ω ↦ S ω ^ 4 + 4 * (S ω ^ 3 * X m ω)) P := hS_int4.add hint31
      have hs2 :
          Integrable (fun ω ↦ (S ω ^ 4 + 4 * (S ω ^ 3 * X m ω)) + 6 * (S ω ^ 2 * X m ω ^ 2)) P :=
        hs1.add hint22
      have hs3 :
          Integrable
            (fun ω ↦
              ((S ω ^ 4 + 4 * (S ω ^ 3 * X m ω)) + 6 * (S ω ^ 2 * X m ω ^ 2)) +
                4 * (S ω * X m ω ^ 3))
            P :=
        hs2.add hint13
      rw [hexp, integral_add hs3 (hX_int_pow m 4), integral_add hs2 hint13,
        integral_add hs1 hint22, integral_add hS_int4 hint31,
        integral_const_mul, integral_const_mul, integral_const_mul,
        h31, h22, h13, hX_fourth m]
      push_cast
      linarith
    have hsum_eq : ∀ ω, ∑ i ∈ Finset.range (m + 1), X i ω = S ω + X m ω :=
      fun ω ↦ Finset.sum_range_succ _ m
    simp_rw [← hsum_eq] at h2 h4
    exact ⟨hS_mean (m + 1), h2, h4⟩

/-- **Counterexample to compiled Corollary 7, equation `(68)`** (`supremal.tex`, Section 6,
line 901): for the symmetric Rademacher law `Q = TauCeti.Probability.rademacherMeasure`, quadratic
loss `h(y, t) = (1 / 2) (t - y)^2`, `s = 2`, `x₀ = 1`, `a_n = √(n + 1)`, and `δ(x) = x`, all
hypotheses of Corollary 7 hold with `K_2 = 8`, yet Paley–Zygmund yields
`P(a_n sup_{k ≥ n} |m̂_k| > x) ≥ 3 / 16` for all `n ≥ 1` and `x ∈ (0, 1 / 2]`, refuting both
`2 K_2 Δ(1 / 10)^2 = 4 / 25 < 3 / 16` and the existence of any constant `K` satisfying
`(68)` for all `x > 0`. -/
theorem counterexample_corollary_7_equation_68 :
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let h : ℝ → ℝ → ℝ := fun y t ↦ (1 / 2 : ℝ) * (t - y) ^ 2
    let a_seq : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) + 1)
    let δ : ℝ → ℝ := fun x ↦ x
    let K_2 : ℝ :=
      (2 : ℝ) ^ (2 : ℝ) * marcinkiewiczZygmundConst 2 * supRightDerivMoment Q h 0 2 1
    IsProbabilityMeasure Q ∧
      (∀ t, Measurable (fun s ↦ h s t)) ∧
      (∀ s, ConvexOn ℝ univ (h s)) ∧
      HasIntegrableOneSidedDerivs Q h ∧
      argminSet (criterionFun Q h 0) = {0} ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) Q P) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂P,
        (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
          BddBelow (argminSet (empiricalCriterion h 0 X k ω))) ∧
      HasUniformRightDerivMoment Q h 0 2 1 ∧
      (∀ n, 0 < a_seq n) ∧
      Tendsto a_seq atTop atTop ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h 0) (0 + x / a_seq n)) atTop (𝓝 (δ x))) ∧
      (∀ x > 0, 0 < δ x) ∧
      (∀ x < 0, 0 < -δ x) ∧
      K_2 = 8 ∧
      (∀ n ≥ 1, ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (3 / 16 : ℝ) ≤
          P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h 0 X k ω - 0|}) ∧
      2 * K_2 * (min (δ (1 / 10)) (-δ (-(1 / 10)))) ^ (2 : ℝ) <
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, (1 / 10 : ℝ) < a_seq n * |smallestConvexMEstimator h 0 X k ω - 0|})
          atTop ∧
      ¬ ∃ K : ℝ, ∀ x > 0,
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h 0 X k ω - 0|})
          atTop ≤ 2 * K * (min (δ x) (-δ (-x))) ^ (2 : ℝ) := by
  intro Q P X h a_seq δ K_2
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hint_id : Integrable id Q := TauCeti.Probability.integrable_rademacherMeasure id
  have hmean : ∫ y, y ∂Q = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  obtain ⟨hmeas, hcvx, hint, hderiv, hrd_M, huniq, hemp_est⟩ := sqHalf_setup hint_id hmean
  obtain ⟨hX, hindep, hlaw⟩ := iIndepFun_eval_infinitePi Q
  have hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h 0 X k ω)) := fun k hk ↦
    Eventually.of_forall fun ω ↦ ⟨(hemp_est X hk ω).1, (hemp_est X hk ω).2.1⟩
  have hmom_val : ∀ x : ℝ, rightDerivMoment Q h 0 2 x = x ^ 2 + 1 := fun x ↦ by
    rw [rightDerivMoment_def]
    dsimp only [Q]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    dsimp only [h]
    rw [(hderiv (-1) (0 + x)).1, (hderiv 1 (0 + x)).1]
    simp only [smul_eq_mul]
    norm_num; ring
  have hsup_val : supRightDerivMoment Q h 0 2 1 = 2 := by
    rw [supRightDerivMoment_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hmom_val, mem_Icc] at *
      nlinarith [sq_nonneg x]
    · refine le_csSup ⟨2, ?_⟩
        ⟨1, ⟨by norm_num, by norm_num⟩, by dsimp only; rw [hmom_val]; norm_num⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hmom_val, mem_Icc] at *
      nlinarith
  have hunif : HasUniformRightDerivMoment Q h 0 2 1 := by
    rw [hasUniformRightDerivMoment_def, hasLocalRightDerivMoment_def]
    refine ⟨⟨zero_lt_one, fun _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _⟩, ⟨2, ?_⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hmom_val, mem_Icc] at *
    nlinarith
  have hK2 : K_2 = 8 := by dsimp [K_2]; rw [marcinkiewiczZygmundConst_two, hsup_val]; norm_num
  have ha_pos : ∀ n, 0 < a_seq n := fun n ↦ Real.sqrt_pos.mpr (by positivity)
  have ha_top : Tendsto a_seq atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h 0) (0 + x / a_seq n)) atTop (𝓝 (δ x)) := by
    intro x
    simp_rw [zero_add]
    dsimp only [h]
    simp_rw [hrd_M]
    have hsqrt_ratio :
        Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) / a_seq n) * x) atTop (𝓝 (1 * x)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have heq :
            (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
          ext n; have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hp.ne']; ring
        rw [heq]
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / a_seq n) atTop (𝓝 1) := by
        have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
          have ht := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto
          rw [Real.sqrt_one] at ht
          exact ht.comp h1
        refine hsqrt.congr fun n ↦ ?_
        dsimp [a_seq]
        exact Real.sqrt_div (Nat.cast_nonneg n) ((n : ℝ) + 1)
      exact h2.mul_const x
    rw [one_mul] at hsqrt_ratio
    exact hsqrt_ratio.congr fun n ↦ by ring
  have hlower : ∀ n ≥ 1, ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (3 / 16 : ℝ) ≤
        P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h 0 X k ω - 0|} := by
    intro n hn x hx
    obtain ⟨_, hS2, hS4⟩ := rademacher_sq_and_fourth_moment n
    let Y : (ℕ → ℝ) → ℝ := fun ω ↦ (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, X i ω) ^ 2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hY_meas : Measurable Y :=
      measurable_const.mul ((Finset.measurable_fun_sum _ fun i _ ↦ hX i).pow_const 2)
    have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have hY_mean : ∫ ω, Y ω ∂P = 1 := by
      dsimp [Y]
      rw [integral_const_mul, hS2, one_div, inv_mul_cancel₀ hn_pos.ne']
    have hY_sq : ∫ ω, Y ω ^ 2 ∂P ≤ 3 := by
      have hY2_eq : (fun ω ↦ Y ω ^ 2) =
          fun ω ↦ (1 / ((n : ℝ) ^ 2)) * (∑ i ∈ Finset.range n, X i ω) ^ 4 := by
        ext ω; dsimp [Y]; ring
      rw [hY2_eq, integral_const_mul]
      calc (1 / (n : ℝ) ^ 2) * ∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 4 ∂P
          ≤ (1 / (n : ℝ) ^ 2) * (3 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hS4 (by positivity)
        _ = 3 := by field_simp [hn_pos.ne']
    have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
      have hY2_eq : (fun ω ↦ Y ω ^ 2) =
          fun ω ↦ (1 / ((n : ℝ) ^ 2)) * (∑ i ∈ Finset.range n, X i ω) ^ 4 := by
        ext ω; dsimp [Y]; ring
      rw [hY2_eq]
      refine (integrable_const ((n : ℝ) ^ 2)).mono'
        ((measurable_const.mul
          ((Finset.measurable_fun_sum _ fun i _ ↦ hX i).pow_const 4)).aestronglyMeasurable) ?_
      have hQ_ae : ∀ᵐ y ∂Q, |y| ≤ 1 := by
        rw [ae_iff]
        refine measure_mono_null (s := {y : ℝ | ¬ |y| ≤ 1}) (t := ({(-1 : ℝ), 1} : Set ℝ)ᶜ)
          (fun y hy ↦ ?_) ?_
        · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨fun h1 ↦ hy (by rw [h1]; norm_num), fun h2 ↦ hy (by rw [h2]; norm_num)⟩
        · dsimp only [Q]
          rw [TauCeti.Probability.rademacherMeasure_eq]
          simp
      have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, |X i ω| ≤ 1 :=
        (ae_ball_iff (Finset.range n).countable_toSet).mpr fun i _ ↦
          ((hlaw i).ae_iff ((continuous_abs.measurable measurableSet_Iic).mem)).mpr hQ_ae
      filter_upwards [hall] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      have htri : |∑ i ∈ Finset.range n, X i ω| ≤ (n : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans_eq (by simp))
      have hpow4 : |∑ i ∈ Finset.range n, X i ω| ^ 4 ≤ (n : ℝ) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) htri 4
      calc (1 / (n : ℝ) ^ 2) * |∑ i ∈ Finset.range n, X i ω| ^ 4
          ≤ (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    have hY_memLp : MemLp Y 2 P :=
      (memLp_two_iff_integrable_sq hY_meas.aestronglyMeasurable).mpr hY_sq_int
    have hY_int : Integrable Y P := hY_memLp.integrable (by norm_num)
    let A : Set (ℕ → ℝ) := {ω | (1 / 4 : ℝ) < Y ω}
    have hA_meas : MeasurableSet A := hY_meas measurableSet_Ioi
    have hsplit := integral_add_compl hA_meas hY_int
    have hcompl_le : ∫ ω in Aᶜ, Y ω ∂P ≤ (1 / 4 : ℝ) := by
      have h1 : ∫ ω in Aᶜ, Y ω ∂P ≤ ∫ _ in Aᶜ, (1 / 4 : ℝ) ∂P :=
        setIntegral_mono_on hY_int.integrableOn integrableOn_const hA_meas.compl fun ω hω ↦
          not_lt.mp hω
      rw [setIntegral_const, smul_eq_mul] at h1
      exact h1.trans (mul_le_of_le_one_left (by norm_num)
        ((measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))))
    have hA_ge : (3 / 4 : ℝ) ≤ ∫ ω in A, Y ω ∂P := by linarith
    have hind_memLp : MemLp (A.indicator fun _ : ℕ → ℝ ↦ (1 : ℝ)) 2 P :=
      MemLp.indicator hA_meas.nullMeasurableSet (memLp_const 1)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hY_memLp hind_memLp
    have hmul_eq : ∫ ω, Y ω * A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = ∫ ω in A, Y ω ∂P := by
      have heq : (fun ω ↦ Y ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) =
          A.indicator Y := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]
      rw [heq, integral_indicator hA_meas]
    have hind_sq : ∫ ω, (A.indicator (fun _ : ℕ → ℝ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real A := by
      have heq : (fun ω ↦ (A.indicator (fun _ : ℕ → ℝ ↦ (1 : ℝ)) ω) ^ 2) =
          A.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]
      rw [heq, integral_indicator_const 1 hA_meas, smul_eq_mul, mul_one]
    rw [hmul_eq, hind_sq] at hcs
    have hPA_ge : (3 / 16 : ℝ) ≤ P.real A := by
      have h9 : (9 / 16 : ℝ) ≤ (∫ ω in A, Y ω ∂P) ^ 2 := by nlinarith
      nlinarith [measureReal_nonneg (μ := P) (s := A)]
    refine hPA_ge.trans (measureReal_mono ?_)
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    refine ⟨n, le_rfl, ?_⟩
    rw [(hemp_est X hn ω).2.2, sub_zero]
    have hx_sq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hlt_sq : x ^ 2 < (a_seq n * |(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω|) ^ 2 := by
      have hS_sq : Y ω < (a_seq n * |(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω|) ^ 2 := by
        have hstep : (a_seq n * |(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω|) ^ 2 =
            (((n : ℝ) + 1) / (n : ℝ)) * Y ω := by
          dsimp [a_seq, Y]
          rw [mul_pow, Real.sq_sqrt (by positivity), abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)), mul_pow, sq_abs]
          field_simp [hn_pos.ne']
        rw [hstep]
        have hratio : 1 < ((n : ℝ) + 1) / (n : ℝ) := (one_lt_div hn_pos).mpr (by linarith)
        nlinarith [hω]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (ha_pos n).le (abs_nonneg _)) hlt_sq
  have hlim_ge : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), (3 / 16 : ℝ) ≤
      limsup (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h 0 X k ω - 0|}) atTop := by
    intro x hx
    have hbdd_u : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h 0 X k ω - 0|}) :=
      ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦
        (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))⟩⟩
    exact le_limsup_of_frequently_le
      (frequently_atTop.mpr fun N ↦
        ⟨max N 1, le_max_left N 1, hlower (max N 1) (le_max_right N 1) x hx⟩)
      hbdd_u
  refine ⟨hQ_prob, hmeas, hcvx, hint, huniq, hX, hindep, hlaw, hemp, hunif, ha_pos, ha_top,
    hδ, fun _ hx ↦ hx, fun _ hx ↦ neg_pos.mpr hx, hK2, hlower, ?_, ?_⟩
  · rw [hK2]
    have hmin_eq : min (δ (1 / 10)) (-δ (-(1 / 10))) = (1 / 10 : ℝ) := by dsimp [δ]; norm_num
    rw [hmin_eq]
    exact lt_of_lt_of_le (by norm_num) (hlim_ge (1 / 10) ⟨by norm_num, by norm_num⟩)
  · rintro ⟨K, hK⟩
    by_cases hK_le : K ≤ 0
    · have h0 := hK (1 / 2) (by norm_num)
      have hmin_eq : min (δ (1 / 2)) (-δ (-(1 / 2))) = (1 / 2 : ℝ) := by dsimp [δ]; norm_num
      rw [hmin_eq] at h0
      have h3 : (3 / 16 : ℝ) ≤ 2 * K * (1 / 2 : ℝ) ^ (2 : ℝ) :=
        (hlim_ge (1 / 2) ⟨by norm_num, by norm_num⟩).trans h0
      nlinarith [show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num]
    · push Not at hK_le
      set x : ℝ := min (1 / 2 : ℝ) (1 / (4 * Real.sqrt K))
      have hx_pos : 0 < x := lt_min (by norm_num) (by positivity)
      have h0 := hK x hx_pos
      have hmin_eq : min (δ x) (-δ (-x)) = x := by dsimp [δ]; simp
      rw [hmin_eq] at h0
      have hsq_le : x ^ (2 : ℝ) ≤ 1 / (16 * K) := by
        have hx_le : x ≤ 1 / (4 * Real.sqrt K) := min_le_right _ _
        have h1 : x ^ 2 ≤ (1 / (4 * Real.sqrt K)) ^ 2 :=
          pow_le_pow_left₀ hx_pos.le hx_le 2
        have h2 : (1 / (4 * Real.sqrt K)) ^ 2 = 1 / (16 * K) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hK_le.le]; norm_num
        simpa using h1.trans_eq h2
      have h3 : (3 / 16 : ℝ) ≤ 2 * K * x ^ (2 : ℝ) :=
        (hlim_ge x ⟨hx_pos, min_le_left _ _⟩).trans h0
      have h4 : 2 * K * x ^ (2 : ℝ) ≤ 1 / 8 := by
        calc 2 * K * x ^ (2 : ℝ) ≤ 2 * K * (1 / (16 * K)) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = 1 / 8 := by field_simp [hK_le.ne']; norm_num
      linarith

end CounterexampleCor7

/-! ### 4. Counterexample 3: Strict convexity and uniqueness from `φ <> 0` (`supremal.tex:631,
  655`) -/

section CounterexampleStrictConvexSign

private def signHalfScore (u : ℝ) : ℝ :=
  if 0 ≤ u then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private lemma primitiveLoss_signHalfScore (u : ℝ) :
    primitiveLoss signHalfScore u = (1 / 2 : ℝ) * |u| := by
  rw [primitiveLoss_def]
  rcases le_or_gt 0 u with hu | hu
  · rw [intervalIntegral.integral_of_le hu, abs_of_nonneg hu]
    have hcongr : ∫ s in Set.Ioc (0 : ℝ) u, signHalfScore s =
        ∫ _ in Set.Ioc (0 : ℝ) u, (1 / 2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [signHalfScore, (mem_Ioc.mp hs).1.le, ↓reduceIte]
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu.le, abs_of_neg hu,
      integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Set.Ioo u (0 : ℝ), signHalfScore s =
        ∫ _ in Set.Ioo u (0 : ℝ), -(1 / 2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        have hlt : ¬ (0 ≤ s) := not_le.mpr (mem_Ioo.mp hs).2
        simp only [signHalfScore, hlt, ↓reduceIte]
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

/-- **Counterexample to strict convexity and uniqueness under `φ <> 0`** (`supremal.tex`,
Section 5, lines 631–632 and 655–656): for `φ(u) = 1 / 2` (`u ≥ 0`) and `-1 / 2` (`u < 0`),
and `Q = TauCeti.Probability.rademacherMeasure`, `φ` is monotone, right-continuous, odd on
`ℝ \ {0}`, and satisfies `φ(u) < 0` for `u < 0` and `φ(u) > 0` for `u > 0`, while `Q` is
symmetric at `0`, yet `v_φ(u) = (1 / 2) |u|` is not strictly convex and both `0` and `1` minimize
`shiftCriterion Q (primitiveLoss φ)` (as well as the `n = 2` empirical criterion when
`{X_0, X_1} = {-1, 1}`). -/
theorem counterexample_strictConvex_of_sign_cond :
    let φ : ℝ → ℝ := fun u ↦ if 0 ≤ u then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    (Monotone φ ∧ ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u) ∧
      ((∀ u < 0, φ u < 0) ∧ ∀ u > 0, 0 < φ u) ∧
      (∀ u ≠ 0, φ (-u) = -φ u) ∧
      (IsProbabilityMeasure Q ∧ (Q.map (fun s : ℝ ↦ s - 0)).IsNegInvariant) ∧
      ((∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ ∀ i, HasLaw (X i) Q P) ∧
      HasIntegrableOneSidedDerivs Q (fun s u ↦ primitiveLoss φ (u - s)) ∧
      (0 : ℝ) ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) ∧
      ¬ StrictConvexOn ℝ univ (primitiveLoss φ) ∧
      (¬ ∃! m : ℝ, m ∈ argminSet (shiftCriterion Q (primitiveLoss φ))) ∧
      ¬ ∀ᵐ ω ∂P, ∃! m : ℝ,
        m ∈ argminSet (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X 2 ω) := by
  intro φ Q P X
  have hφ_eq : φ = signHalfScore := rfl
  have hφ_mono : Monotone φ := by
    intro u v huv
    dsimp only [φ]
    split_ifs with h1 h2
    · norm_num
    · exact absurd (h1.trans huv) h2
    · norm_num
    · norm_num
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u := by
    intro u
    by_cases hu : 0 ≤ u
    · refine continuousWithinAt_const.congr ?_ rfl
      intro v hv
      have hv0 : 0 ≤ v := hu.trans (mem_Ici.mp hv)
      simp only [φ, hu, hv0, ↓reduceIte]
    · push Not at hu
      have hev : ∀ᶠ v in 𝓝[Set.Ici u] u, φ v = φ u :=
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu)).mono fun v hv ↦ by
          simp only [φ, not_le.mpr hu, not_le.mpr hv, ↓reduceIte]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have hφ_neg : ∀ u < 0, φ u < 0 := fun u hu ↦ by
    simp only [φ, not_le.mpr hu, ↓reduceIte]
    norm_num
  have hφ_pos : ∀ u > 0, 0 < φ u := fun u hu ↦ by
    simp only [φ, hu.le, ↓reduceIte]
    norm_num
  have hφ_odd : ∀ u ≠ 0, φ (-u) = -φ u := by
    intro u hu
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · have hneg : 0 ≤ -u := by linarith
      simp only [φ, hneg, not_le.mpr hlt, ↓reduceIte]
      norm_num
    · exact absurd rfl hu
    · have hneg : ¬ (0 ≤ -u) := by linarith
      simp only [φ, hneg, hgt.le, ↓reduceIte]
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hQ_symm : (Q.map (fun s : ℝ ↦ s - 0)).IsNegInvariant := by
    have hsub0 : (fun s : ℝ ↦ s - 0) = id := funext sub_zero
    rw [hsub0, Measure.map_id]
    exact inferInstance
  obtain ⟨hX, hindep, hlaw⟩ := iIndepFun_eval_infinitePi Q
  have hint : HasIntegrableOneSidedDerivs Q (fun s u ↦ primitiveLoss φ (u - s)) := fun _ ↦
    ⟨TauCeti.Probability.integrable_rademacherMeasure _,
      TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hcrit_val : ∀ t : ℝ, shiftCriterion Q (primitiveLoss φ) t =
      (1 / 4 : ℝ) * (|t + 1| + |t - 1| - 2) := fun t ↦ by
    rw [shiftCriterion_def]
    dsimp only [Q]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [hφ_eq, primitiveLoss_signHalfScore, smul_eq_mul,
      sub_neg_eq_add, neg_neg, abs_neg, abs_one]
    ring
  have hcrit_nonneg : ∀ t : ℝ, 0 ≤ shiftCriterion Q (primitiveLoss φ) t := fun t ↦ by
    rw [hcrit_val]
    have htri : (2 : ℝ) ≤ |t + 1| + |t - 1| := by
      calc (2 : ℝ) = |(t + 1) - (t - 1)| := by ring_nf; norm_num
        _ ≤ |t + 1| + |t - 1| := abs_sub _ _
    linarith
  have h0_mem : (0 : ℝ) ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) := by
    rw [mem_argminSet_iff]
    intro t
    have h0 : shiftCriterion Q (primitiveLoss φ) 0 = 0 := by rw [hcrit_val]; norm_num
    linarith [hcrit_nonneg t]
  have h1_mem : (1 : ℝ) ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) := by
    rw [mem_argminSet_iff]
    intro t
    have h1 : shiftCriterion Q (primitiveLoss φ) 1 = 0 := by rw [hcrit_val]; norm_num
    linarith [hcrit_nonneg t]
  have hnot_sc : ¬ StrictConvexOn ℝ univ (primitiveLoss φ) := by
    intro hsc
    have hlt := hsc.2 (mem_univ (1 : ℝ)) (mem_univ (3 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [hφ_eq, primitiveLoss_signHalfScore, smul_eq_mul] at hlt
    norm_num at hlt
  have hnot_uniq : ¬ ∃! m : ℝ, m ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) := by
    rintro ⟨m, _, hm⟩
    have h0 := hm 0 h0_mem
    have h1 := hm 1 h1_mem
    linarith
  have hnot_emp_uniq :
      ¬ ∀ᵐ ω ∂P, ∃! m : ℝ,
        m ∈ argminSet (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X 2 ω) := by
    intro hae
    let E : Set (ℕ → ℝ) := (X 0 ⁻¹' {(-1 : ℝ)}) ∩ (X 1 ⁻¹' {(1 : ℝ)})
    have hind01 : IndepFun (X 0) (X 1) P := hindep.indepFun (by decide : (0 : ℕ) ≠ 1)
    have hPE : P E = (1 / 4 : ℝ≥0∞) := by
      rw [hind01.measure_inter_preimage_eq_mul (s := {(-1 : ℝ)}) (t := {(1 : ℝ)})
        (measurableSet_singleton (-1)) (measurableSet_singleton 1),
        ← Measure.map_apply (hX 0) (measurableSet_singleton (-1)),
        ← Measure.map_apply (hX 1) (measurableSet_singleton 1),
        (hlaw 0).map_eq, (hlaw 1).map_eq]
      dsimp only [Q]
      rw [TauCeti.Probability.rademacherMeasure_singleton (-1),
        TauCeti.Probability.rademacherMeasure_singleton 1]
      simp only [true_or, or_true, ↓reduceIte, one_div]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hsub : E ⊆ {ω | ¬ ∃! m : ℝ,
        m ∈ argminSet (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X 2 ω)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq]
      rcases hω with ⟨hω0, hω1⟩
      rw [mem_preimage, mem_singleton_iff] at hω0 hω1
      have hemp_eq : empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X 2 ω =
          shiftCriterion Q (primitiveLoss φ) := by
        ext t
        rw [empiricalCriterion_def, hcrit_val]
        simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add, hω0, hω1, hφ_eq, primitiveLoss_signHalfScore, zero_sub,
          sub_neg_eq_add, abs_neg, abs_one]
        ring
      rw [hemp_eq]
      exact hnot_uniq
    have hnull : P {ω | ¬ ∃! m : ℝ,
        m ∈ argminSet (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X 2 ω)} = 0 :=
      ae_iff.mp hae
    have hPE0 : P E = 0 := measure_mono_null hsub hnull
    rw [hPE] at hPE0
    norm_num at hPE0
  exact ⟨⟨hφ_mono, hφ_rc⟩, ⟨hφ_neg, hφ_pos⟩, hφ_odd, ⟨hQ_prob, hQ_symm⟩,
    ⟨hX, hindep, hlaw⟩, hint, h0_mem, hnot_sc, hnot_uniq, hnot_emp_uniq⟩

end CounterexampleStrictConvexSign

/-! ### 5. Counterexample 4: Remark `\label{symcase}` when `φ(0) ≠ 0` (`supremal.tex:655–660`) -/

section CounterexampleSymmRightDeriv

private def linearSignHalfScore (u : ℝ) : ℝ :=
  u + signHalfScore u

private lemma strictMono_linearSignHalfScore : StrictMono linearSignHalfScore := by
  intro u v huv
  dsimp [linearSignHalfScore, signHalfScore]
  split_ifs with h1 h2 h2
  · linarith
  · exact absurd (h1.trans huv.le) h2
  · linarith
  · linarith

private lemma continuousWithinAt_signHalfScore (u : ℝ) :
    ContinuousWithinAt signHalfScore (Set.Ici u) u := by
  by_cases hu : 0 ≤ u
  · refine continuousWithinAt_const.congr ?_ rfl
    intro v hv
    have hv0 : 0 ≤ v := hu.trans (mem_Ici.mp hv)
    simp only [signHalfScore, hu, hv0, ↓reduceIte]
  · push Not at hu
    have hev : ∀ᶠ v in 𝓝[Set.Ici u] u, signHalfScore v = signHalfScore u :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu)).mono fun v hv ↦ by
        simp only [signHalfScore, not_le.mpr hu, not_le.mpr hv, ↓reduceIte]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

private lemma primitiveLoss_linearSignHalfScore (u : ℝ) :
    primitiveLoss linearSignHalfScore u = u ^ 2 / 2 + (1 / 2 : ℝ) * |u| := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 u := continuous_id.intervalIntegrable 0 u
  have h2 : IntervalIntegrable signHalfScore volume 0 u := by
    refine Monotone.intervalIntegrable ?_
    intro x y hxy
    dsimp [signHalfScore]
    split_ifs <;> linarith
  rw [primitiveLoss_def]
  have hadd : (∫ s in (0 : ℝ)..u, linearSignHalfScore s) =
      (∫ s in (0 : ℝ)..u, s) + ∫ s in (0 : ℝ)..u, signHalfScore s :=
    intervalIntegral.integral_add h1 h2
  rw [hadd, integral_id, ← primitiveLoss_def, primitiveLoss_signHalfScore]
  ring

/-- **Counterexample to Remark `\label{symcase}` when `φ(0) ≠ 0`** (`supremal.tex`, Section 5,
lines 655–660): for `φ(u) = u + (1 / 2) 1_{[0, ∞)}(u) - (1 / 2) 1_{(-∞, 0)}(u)` and
`Q = TauCeti.Probability.rademacherMeasure`, `φ` is strictly monotone, right-continuous, satisfies
`φ <> 0`, and is odd on `ℝ \ {0}`, `Q` is symmetric at `m = 0`, `v_φ` is even and strictly
convex, and `0` is the unique minimizer of `M`, yet at `x = 1` (where `Q {0 - 1} = 1 / 2 > 0`)
we have `D^+ M(0 - 1) = -1 ≠ -(3 / 2) = -D^+ M(0 + 1)`. -/
theorem counterexample_symm_rightDeriv_nonzero_at_zero :
    let φ : ℝ → ℝ := fun u ↦ u + (if 0 ≤ u then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let m : ℝ := 0
    let x : ℝ := 1
    (StrictMono φ ∧ Monotone φ ∧ ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u) ∧
      ((∀ u < 0, φ u < 0) ∧ ∀ u > 0, 0 < φ u) ∧
      (∀ u ≠ 0, φ (-u) = -φ u) ∧
      (IsProbabilityMeasure Q ∧ (Q.map (fun s : ℝ ↦ s - m)).IsNegInvariant) ∧
      HasIntegrableOneSidedDerivs Q (fun s u ↦ primitiveLoss φ (u - s)) ∧
      (∀ u : ℝ, primitiveLoss φ (-u) = primitiveLoss φ u) ∧
      StrictConvexOn ℝ univ (primitiveLoss φ) ∧
      argminSet (shiftCriterion Q (primitiveLoss φ)) = {m} ∧
      rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m - x) ≠
        -rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) := by
  intro φ Q m x
  have hφ_eq : φ = linearSignHalfScore := rfl
  have hφ_smono : StrictMono φ := strictMono_linearSignHalfScore
  have hφ_mono : Monotone φ := hφ_smono.monotone
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u := fun u ↦
    continuousAt_id.continuousWithinAt.add (continuousWithinAt_signHalfScore u)
  have hφ_neg : ∀ u < 0, φ u < 0 := fun u hu ↦ by
    simp only [φ, not_le.mpr hu, ↓reduceIte]; linarith
  have hφ_pos : ∀ u > 0, 0 < φ u := fun u hu ↦ by
    simp only [φ, hu.le, ↓reduceIte]; linarith
  have hφ_odd : ∀ u ≠ 0, φ (-u) = -φ u := by
    intro u hu
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · have hneg : 0 ≤ -u := by linarith
      simp only [φ, hneg, not_le.mpr hlt, ↓reduceIte]; ring
    · exact absurd rfl hu
    · have hneg : ¬ (0 ≤ -u) := by linarith
      simp only [φ, hneg, hgt.le, ↓reduceIte]; ring
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hQ_symm : (Q.map (fun s : ℝ ↦ s - m)).IsNegInvariant := by
    have hsub0 : (fun s : ℝ ↦ s - m) = id := funext sub_zero
    rw [hsub0, Measure.map_id]
    exact inferInstance
  have hint : HasIntegrableOneSidedDerivs Q (fun s u ↦ primitiveLoss φ (u - s)) := fun _ ↦
    ⟨TauCeti.Probability.integrable_rademacherMeasure _,
      TauCeti.Probability.integrable_rademacherMeasure _⟩
  have heven : ∀ u : ℝ, primitiveLoss φ (-u) = primitiveLoss φ u := fun u ↦ by
    simp only [hφ_eq, primitiveLoss_linearSignHalfScore, neg_sq, abs_neg]
  have hsc : StrictConvexOn ℝ univ (primitiveLoss φ) := by
    have hsq_sc : StrictConvexOn ℝ univ (fun u : ℝ ↦ u ^ 2 / 2) := by
      refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      have hid : a * (u ^ 2 / 2) + b * (v ^ 2 / 2) - (a * u + b * v) ^ 2 / 2 =
          a * b * (u - v) ^ 2 / 2 := by
        rw [hb_eq]; ring
      have hpos : 0 < a * b * (u - v) ^ 2 / 2 :=
        div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))) two_pos
      linarith
    have hsign_mono : Monotone signHalfScore := by
      intro u v huv
      dsimp [signHalfScore]
      split_ifs <;> linarith
    have hfn : primitiveLoss φ = fun u ↦ u ^ 2 / 2 + primitiveLoss signHalfScore u :=
      funext fun u ↦ by
        rw [hφ_eq, primitiveLoss_linearSignHalfScore, primitiveLoss_signHalfScore]
    rw [hfn]
    exact hsq_sc.add_convexOn (convexOn_primitiveLoss hsign_mono)
  have hcrit_val : ∀ t : ℝ, shiftCriterion Q (primitiveLoss φ) t =
      (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * (|t + 1| + |t - 1| - 2) := fun t ↦ by
    rw [shiftCriterion_def]
    dsimp only [Q]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [hφ_eq, primitiveLoss_linearSignHalfScore, smul_eq_mul, sub_neg_eq_add, neg_neg,
      abs_neg, abs_one]
    ring
  have huniq : argminSet (shiftCriterion Q (primitiveLoss φ)) = {m} := by
    ext t
    rw [mem_argminSet_iff, mem_singleton_iff]
    constructor
    · intro ht
      have h0 := ht 0
      rw [hcrit_val t, hcrit_val 0] at h0
      have htri : (2 : ℝ) ≤ |t + 1| + |t - 1| := by
        calc (2 : ℝ) = |(t + 1) - (t - 1)| := by ring_nf; norm_num
          _ ≤ |t + 1| + |t - 1| := abs_sub _ _
      have hsq : t ^ 2 ≤ 0 := by nlinarith
      have hsq0 : t ^ 2 = 0 := le_antisymm hsq (sq_nonneg t)
      exact sq_eq_zero_iff.mp hsq0
    · rintro rfl
      intro t
      rw [hcrit_val, hcrit_val]
      have htri : (2 : ℝ) ≤ |t + 1| + |t - 1| := by
        calc (2 : ℝ) = |(t + 1) - (t - 1)| := by ring_nf; norm_num
          _ ≤ |t + 1| + |t - 1| := abs_sub _ _
      nlinarith [sq_nonneg t]
  have hrd_val : ∀ t : ℝ, rightDeriv (shiftCriterion Q (primitiveLoss φ)) t =
      (1 / 2 : ℝ) * φ (t - 1) + (1 / 2 : ℝ) * φ (t + 1) := fun t ↦ by
    have hcrit_eq : shiftCriterion Q (primitiveLoss φ) =
        criterionFun Q (fun s u ↦ primitiveLoss φ (u - s)) 0 :=
      funext fun u ↦ by rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
    have hv_cont : Continuous (primitiveLoss φ) :=
      continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ (convexOn_primitiveLoss hφ_mono))
    have hmeas : ∀ u : ℝ, Measurable (fun s ↦ primitiveLoss φ (u - s)) := fun u ↦
      hv_cont.measurable.comp (measurable_const.sub measurable_id)
    have hcvx : ∀ s : ℝ, ConvexOn ℝ univ (fun u ↦ primitiveLoss φ (u - s)) := fun s ↦
      (convexOn_primitiveLoss hφ_mono).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ s)
    rw [hcrit_eq, rightDeriv_criterionFun Q _ hmeas hcvx hint 0 t]
    have hpt : ∀ s : ℝ, rightDeriv (fun u ↦ primitiveLoss φ (u - s)) t = φ (t - s) := fun s ↦
      rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono (hφ_rc (t - s))
    simp_rw [hpt]
    dsimp only [Q]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, sub_neg_eq_add]
    ring
  have hneq : rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m - x) ≠
      -rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) := by
    rw [hrd_val (m - x), hrd_val (m + x)]
    dsimp only [m, x, φ]
    norm_num
  exact ⟨⟨hφ_smono, hφ_mono, hφ_rc⟩, ⟨hφ_neg, hφ_pos⟩, hφ_odd, ⟨hQ_prob, hQ_symm⟩,
    hint, heven, hsc, huniq, hneq⟩

end CounterexampleSymmRightDeriv

/-! ### 6. Counterexample 5: Example 5 `c ↓ 0` limit at discontinuity (`supremal.tex:780`) -/

section CounterexampleSmoothedMedianLimit

/-- **Counterexample to the unconditioned `c ↓ 0` limit in Example 5** (`supremal.tex`,
Section 5, line 780): for the symmetric Rademacher law
`Q = TauCeti.Probability.rademacherMeasure` and `x = 1`, we have
`(1 / (2 c)) ∫_{1 - c}^{1 + c} F(s) ds - 1 / 2 = 1 / 4` for all `c ∈ (0, 2)`, whereas
`F(1) - 1 / 2 = 1 / 2`, so the `c ↓ 0` limit does not equal `F(1) - 1 / 2` without continuity
of `F = cdf Q` at `x`. -/
theorem counterexample_smoothedMedian_limit_discontinuous :
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    IsProbabilityMeasure Q ∧
      Q.IsNegInvariant ∧
      (∀ c ∈ Set.Ioo (0 : ℝ) 2,
        (1 / (2 * c)) * (∫ s in (1 - c)..(1 + c), cdf Q s) - 1 / 2 = 1 / 4) ∧
      cdf Q 1 - 1 / 2 = 1 / 2 ∧
      ¬ Tendsto (fun c : ℝ ↦
          (1 / (2 * c)) * (∫ s in (1 - c)..(1 + c), cdf Q s) - 1 / 2)
        (𝓝[>] 0) (𝓝 (cdf Q 1 - 1 / 2)) := by
  intro Q
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hQ_symm : Q.IsNegInvariant := inferInstance
  have hcdf1 : cdf Q 1 - 1 / 2 = 1 / 2 := by
    dsimp only [Q]
    rw [TauCeti.Probability.cdf_rademacherMeasure]
    norm_num
  have hval : ∀ c ∈ Set.Ioo (0 : ℝ) 2,
      (1 / (2 * c)) * (∫ s in (1 - c)..(1 + c), cdf Q s) - 1 / 2 = 1 / 4 := by
    intro c hc
    have hc_pos : 0 < c := hc.1
    have hc_lt : c < 2 := hc.2
    have hint_left : IntervalIntegrable (cdf Q) volume (1 - c) 1 :=
      (monotone_cdf Q).intervalIntegrable
    have hint_right : IntervalIntegrable (cdf Q) volume 1 (1 + c) :=
      (monotone_cdf Q).intervalIntegrable
    have hsplit : (∫ s in (1 - c)..(1 + c), cdf Q s) =
        (∫ s in (1 - c)..1, cdf Q s) + ∫ s in (1 : ℝ)..(1 + c), cdf Q s :=
      (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
    have hleft : ∫ s in (1 - c)..1, cdf Q s = c * (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ s in Set.Ioo (1 - c) 1, cdf Q s =
          ∫ _ in Set.Ioo (1 - c) 1, (1 / 2 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs_gt : (-1 : ℝ) < s := by linarith [hs.1]
        have hs_lt : s < 1 := hs.2
        dsimp only [Q]
        rw [TauCeti.Probability.cdf_rademacherMeasure]
        split_ifs <;> first | rfl | linarith
      rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    have hright : ∫ s in (1 : ℝ)..(1 + c), cdf Q s = c := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hcongr : ∫ s in Set.Ioc (1 : ℝ) (1 + c), cdf Q s =
          ∫ _ in Set.Ioc (1 : ℝ) (1 + c), (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_gt1 : (-1 : ℝ) < s := by linarith [hs.1]
        have hs_gt2 : (1 : ℝ) < s := hs.1
        dsimp only [Q]
        rw [TauCeti.Probability.cdf_rademacherMeasure]
        split_ifs <;> first | rfl | linarith
      rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [hsplit, hleft, hright]
    field_simp [hc_pos.ne']
    ring
  refine ⟨hQ_prob, hQ_symm, hval, hcdf1, ?_⟩
  intro ht
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : (fun c : ℝ ↦
        (1 / (2 * c)) * (∫ s in (1 - c)..(1 + c), cdf Q s) - 1 / 2) =ᶠ[𝓝[>] 0]
      fun _ : ℝ ↦ (1 / 4 : ℝ) :=
    Eventually.mono (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨2, zero_lt_two, Subset.rfl⟩) hval
  have heq := tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds hev
  rw [hcdf1] at heq
  norm_num at heq

end CounterexampleSmoothedMedianLimit

end Papers.arxiv_2311_17623
