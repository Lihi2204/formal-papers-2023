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

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Heavy-Tail Counterexamples for Source Moment and Rate Notes (`arXiv:2311.17623v1`)

This module formalizes compiling genuine-carrier counterexamples under all standing and local
assumptions for the two heavy-tail discrepancy cases documented in the formalization notes
(see `Papers/arxiv_2311_17623/README.md`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Corollary 5, Equation `(65)` (`\label{gamma}`, lines 863–864, `γ < 0`)**:
   `counterexample_corollary_5_neg_gamma` shows that for `γ < 0` (`γ = -2`, `s = 3`, `r = 7`),
   the compiled upper range `r < (1 / 2 - γ) * s` fails under a local linear lower bound and
   uniform `3`-rd right-derivative moment `(64)` on `[-1, 1]` (repaired to
   `(1 / 2 - max γ 0) * s` in `convergesRCompletely_of_uniformMoment`).
2. **Remark `\label{moment}`, Equation `(22)` (lines 341–342, 346)**:
   `counterexample_remark_moment_one_sided` constructs a centered distribution `Q` whose
   right-derivative MGF `E[exp(θ D^+ h(X_1, m + x))]` is finite for all `θ ∈ (0, 1)` and
   `x ∈ [-1, 1]`, yet `D^+ h(X_1, m)` has infinite second moment and the exponential tail
   conclusion `(24)`–`(26)` fails (repaired to `θ ∈ (-θ₀, θ₀)` in `sup_abs_tail_bound_of_mgf`).

## Main declarations

* `Papers.arxiv_2311_17623.counterexample_corollary_5_neg_gamma`
* `Papers.arxiv_2311_17623.counterexample_remark_moment_one_sided`

## Source correspondence

* `supremal.tex`, lines 341–368 (`\label{moment}`, `(22)`, `(24)`–`(26)`) and lines 857–865
  (`\label{grm}`, `(64)`, `(65)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Shared atomic-sum, product-space, and quadratic-loss helpers -/

section Helpers

private lemma isProbabilityMeasure_sum_dirac {w : ℕ → ℝ} {pt : ℕ → ℝ}
    (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : HasSum w 1) :
    IsProbabilityMeasure
      (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (pt n)) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum.summable, hw_sum.tsum_eq, ENNReal.ofReal_one]

private lemma iIndepFun_eval_infinitePi_ht (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (∀ i : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω i)) ∧
      iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ ↦ Q) ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω i) Q (Measure.infinitePi fun _ ↦ Q)) :=
  ⟨measurable_pi_apply,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ (id : ℝ → ℝ))
      (fun _ ↦ measurable_id),
    fun i ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ Q) i).hasLaw⟩

private lemma indepFun_eval_zero_sum_Ico {P : Measure (ℕ → ℝ)}
    (hindep : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) P) (n : ℕ) :
    IndepFun (fun ω : ℕ → ℝ ↦ ω 0) (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.Ico 1 (n + 1), ω i) P := by
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (n + 1)) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_singleton] at hi1
      simp only [Finset.mem_Ico] at hi2
      omega
  have hfin := hindep.indepFun_finset ({0} : Finset ℕ) (Finset.Ico 1 (n + 1)) hdisj
    measurable_pi_apply
  let f₁ : (({0} : Finset ℕ) → ℝ) → ℝ := fun g ↦ g ⟨0, Finset.mem_singleton_self 0⟩
  let f₂ : (↥(Finset.Ico 1 (n + 1)) → ℝ) → ℝ := fun g ↦ ∑ i : ↥(Finset.Ico 1 (n + 1)), g i
  have hf₁ : Measurable f₁ := measurable_pi_apply _
  have hf₂ : Measurable f₂ := Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have hcomp := hfin.comp hf₁ hf₂
  have hlhs : f₁ ∘ (fun a (i : ({0} : Finset ℕ)) ↦ a i.1) = fun ω : ℕ → ℝ ↦ ω 0 := rfl
  have hrhs : f₂ ∘ (fun a (i : ↥(Finset.Ico 1 (n + 1))) ↦ a i.1) =
      fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.Ico 1 (n + 1), ω i := by
    ext ω
    exact Finset.sum_coe_sort (Finset.Ico 1 (n + 1)) (fun i ↦ ω i)
  rwa [hlhs, hrhs] at hcomp

private def sqHalf (y t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t - y) ^ 2

private lemma sqHalf_measurable (t : ℝ) : Measurable (fun y ↦ sqHalf y t) :=
  measurable_const.mul ((measurable_const.sub measurable_id).pow_const 2)

private lemma sqHalf_convexOn (y : ℝ) : ConvexOn ℝ univ (sqHalf y) := by
  have hsq : ConvexOn ℝ univ (fun t : ℝ ↦ (t - y) ^ 2) := by
    refine ⟨convex_univ, fun t _ u _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : a * (t - y) ^ 2 + b * (u - y) ^ 2 - (a * t + b * u - y) ^ 2 =
        a * b * (t - u) ^ 2 := by
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      rw [hb_eq]; ring
    have hnn : 0 ≤ a * b * (t - u) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith only [hdiff, hnn]
  exact hsq.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma sqHalf_hasDerivAt_ht (y t : ℝ) :
    HasDerivAt (sqHalf y) (t - y) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - y) ^ 2) (2 * (t - y) ^ 1 * 1) t :=
    ((hasDerivAt_id' t).sub_const y).pow 2
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (2 * (t - y) ^ 1 * 1) = t - y := by ring
  rwa [hval] at h2

private lemma sqHalf_derivs (y t : ℝ) :
    rightDeriv (sqHalf y) t = t - y ∧ leftDeriv (sqHalf y) t = t - y :=
  have hd := sqHalf_hasDerivAt_ht y t
  ⟨(rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv,
    (leftDeriv_eq_deriv hd.differentiableAt).trans hd.deriv⟩

private lemma sqHalf_hasIntegrableOneSidedDerivs {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hint_id : Integrable id Q) :
    HasIntegrableOneSidedDerivs Q sqHalf := by
  intro t
  have hint_id' : Integrable (fun y : ℝ ↦ y) Q := hint_id
  have hint_sub : Integrable (fun y : ℝ ↦ t - y) Q := (integrable_const t).sub hint_id'
  have hr : (fun y ↦ rightDeriv (sqHalf y) t) = fun y ↦ t - y :=
    funext fun y ↦ (sqHalf_derivs y t).1
  have hl : (fun y ↦ leftDeriv (sqHalf y) t) = fun y ↦ t - y :=
    funext fun y ↦ (sqHalf_derivs y t).2
  rw [hr, hl]
  exact ⟨hint_sub, hint_sub⟩

private lemma sqHalf_rightDeriv_criterion {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hint_id : Integrable id Q) (hmean : ∫ y, y ∂Q = 0) (t : ℝ) :
    rightDeriv (criterionFun Q sqHalf 0) t = t := by
  rw [rightDeriv_criterionFun Q sqHalf sqHalf_measurable sqHalf_convexOn
    (sqHalf_hasIntegrableOneSidedDerivs hint_id) 0 t]
  have hint_id' : Integrable (fun y : ℝ ↦ y) Q := hint_id
  have hr : (fun y ↦ rightDeriv (sqHalf y) t) = fun y ↦ t - y :=
    funext fun y ↦ (sqHalf_derivs y t).1
  rw [hr, integral_sub (integrable_const t) hint_id', integral_const, probReal_univ, one_smul,
    hmean, sub_zero]

private lemma sqHalf_leftDeriv_criterion {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hint_id : Integrable id Q) (hmean : ∫ y, y ∂Q = 0) (t : ℝ) :
    leftDeriv (criterionFun Q sqHalf 0) t = t := by
  rw [leftDeriv_criterionFun Q sqHalf sqHalf_measurable sqHalf_convexOn
    (sqHalf_hasIntegrableOneSidedDerivs hint_id) 0 t]
  have hint_id' : Integrable (fun y : ℝ ↦ y) Q := hint_id
  have hl : (fun y ↦ leftDeriv (sqHalf y) t) = fun y ↦ t - y :=
    funext fun y ↦ (sqHalf_derivs y t).2
  rw [hl, integral_sub (integrable_const t) hint_id', integral_const, probReal_univ, one_smul,
    hmean, sub_zero]

private lemma sqHalf_argminSet_eq_zero {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hint_id : Integrable id Q) (hmean : ∫ y, y ∂Q = 0) :
    argminSet (criterionFun Q sqHalf 0) = {0} := by
  have hM_cvx := convexOn_criterionFun Q sqHalf sqHalf_measurable sqHalf_convexOn
    (sqHalf_hasIntegrableOneSidedDerivs hint_id) 0
  ext t
  rw [mem_argminSet_iff_deriv hM_cvx t, sqHalf_leftDeriv_criterion hint_id hmean t,
    sqHalf_rightDeriv_criterion hint_id hmean t, mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h0 ↦ h0 ▸ ⟨le_rfl, le_rfl⟩⟩

private lemma sqHalf_empirical_argmin {Ω : Type*} (X : ℕ → Ω → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ω : Ω) :
    (argminSet (empiricalCriterion sqHalf 0 X k ω)).Nonempty ∧
      BddBelow (argminSet (empiricalCriterion sqHalf 0 X k ω)) ∧
      smallestConvexMEstimator sqHalf 0 X k ω =
        (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω := by
  have hMk_cvx := convexOn_empiricalCriterion sqHalf 0 X sqHalf_convexOn k ω
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hsum_simp : ∀ t : ℝ,
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (t - X i ω) =
        t - (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω := fun t ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, one_div, inv_mul_cancel₀ hk_ne, one_mul]
  have hMk_rd : ∀ t, rightDeriv (empiricalCriterion sqHalf 0 X k ω) t =
      t - (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω := fun t ↦ by
    rw [rightDeriv_empiricalCriterion sqHalf 0 X sqHalf_convexOn k ω t]
    have hfun : (fun i ↦ rightDeriv (sqHalf (X i ω)) t) = fun i ↦ t - X i ω :=
      funext fun i ↦ (sqHalf_derivs (X i ω) t).1
    rw [hfun, hsum_simp t]
  have hMk_ld : ∀ t, leftDeriv (empiricalCriterion sqHalf 0 X k ω) t =
      t - (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω := fun t ↦ by
    rw [leftDeriv_empiricalCriterion sqHalf 0 X sqHalf_convexOn k ω t]
    have hfun : (fun i ↦ leftDeriv (sqHalf (X i ω)) t) = fun i ↦ t - X i ω :=
      funext fun i ↦ (sqHalf_derivs (X i ω) t).2
    rw [hfun, hsum_simp t]
  have harg : argminSet (empiricalCriterion sqHalf 0 X k ω) =
      {(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω} := by
    ext t
    rw [mem_argminSet_iff_deriv hMk_cvx t, hMk_ld t, hMk_rd t, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith only [h1, h2],
      fun h0 ↦ by rw [h0, sub_self]; exact ⟨le_rfl, le_rfl⟩⟩
  refine ⟨harg ▸ singleton_nonempty _, harg ▸ bddBelow_singleton, ?_⟩
  rw [smallestConvexMEstimator_def, smallestArgmin_def, harg, csInf_singleton]

end Helpers

/-! ### 2. Counterexample 3: Corollary 5, equation `(65)` with `γ < 0` (`supremal.tex:863–864`) -/

section CounterexampleCor5

private def sqrtScore (u : ℝ) : ℝ :=
  if u ≤ -1 then -Real.sqrt (-u) else if u ≤ 1 then u else Real.sqrt u

private lemma sqrtScore_zero : sqrtScore 0 = 0 := by
  dsimp only [sqrtScore]
  have h1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
  have h2 : (0 : ℝ) ≤ 1 := by norm_num
  simp only [h1, h2, ↓reduceIte]

private lemma sqrtScore_mono : Monotone sqrtScore := by
  intro u₁ u₂ hu
  dsimp only [sqrtScore]
  rcases le_or_gt u₁ (-1) with h1 | h1 <;> rcases le_or_gt u₂ (-1) with h2 | h2
  · simp only [h1, h2, ↓reduceIte]
    exact neg_le_neg (Real.sqrt_le_sqrt (by linarith only [hu]))
  · rcases le_or_gt u₂ 1 with h3 | h3
    · simp only [h1, not_le.mpr h2, h3, ↓reduceIte]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (-u₁) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [h1])
      linarith only [h2, hsq1]
    · simp only [h1, not_le.mpr h2, not_le.mpr h3, ↓reduceIte]
      have hsq1 : (0 : ℝ) ≤ Real.sqrt (-u₁) := Real.sqrt_nonneg _
      have hsq2 : (0 : ℝ) ≤ Real.sqrt u₂ := Real.sqrt_nonneg _
      linarith only [hsq1, hsq2]
  · exact absurd (hu.trans h2) (not_le.mpr h1)
  · rcases le_or_gt u₁ 1 with h3 | h3 <;> rcases le_or_gt u₂ 1 with h4 | h4
    · simp only [not_le.mpr h1, not_le.mpr h2, h3, h4, ↓reduceIte]; exact hu
    · simp only [not_le.mpr h1, not_le.mpr h2, h3, not_le.mpr h4, ↓reduceIte]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt u₂ := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [h4])
      linarith only [h3, hsq2]
    · exact absurd (hu.trans h4) (not_le.mpr h3)
    · simp only [not_le.mpr h1, not_le.mpr h2, not_le.mpr h3, not_le.mpr h4, ↓reduceIte]
      exact Real.sqrt_le_sqrt hu

private lemma sqrtScore_continuous : Continuous sqrtScore := by
  have h1 : Continuous (fun u : ℝ ↦ -Real.sqrt (-u)) :=
    (Real.continuous_sqrt.comp continuous_neg).neg
  have h2 : Continuous (fun u : ℝ ↦ if u ≤ 1 then u else Real.sqrt u) :=
    continuous_id.if_le Real.continuous_sqrt continuous_id continuous_const fun x hx ↦ by
      change x = Real.sqrt x
      rw [hx, Real.sqrt_one]
  refine h1.if_le h2 continuous_id continuous_const fun x hx ↦ ?_
  rw [hx]
  norm_num

private lemma sqrtScore_eq_id_of_abs_le_one {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    sqrtScore u = u := by
  rw [mem_Icc] at hu
  dsimp only [sqrtScore]
  split_ifs with h1 h2
  · have hu1 : u = -1 := le_antisymm h1 hu.1
    rw [hu1]; norm_num
  · rfl
  · exact absurd hu.2 h2

private lemma sqrtScore_sq {x : ℝ} (hx : 1 ≤ x) : sqrtScore (x ^ 2) = x := by
  have hsq1 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  dsimp only [sqrtScore]
  split_ifs with h1 h2
  · linarith only [h1, hsq1]
  · have hsq_eq : x ^ 2 = 1 := le_antisymm h2 hsq1
    have hx_eq : x = 1 := (sq_eq_one_iff.mp hsq_eq).resolve_right (by linarith only [hx])
    rw [hsq_eq, hx_eq]
  · exact Real.sqrt_sq (by linarith only [hx])

private def cor5W (n : ℕ) : ℝ :=
  (4 / 9 : ℝ) * (1 / 9 : ℝ) ^ (n / 2)

private def cor5Pt (n : ℕ) : ℝ :=
  if Even n then (2 : ℝ) ^ (n / 2) else -((2 : ℝ) ^ (n / 2))

private def cor5Q : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (cor5W n) • Measure.dirac (cor5Pt n)

private def cor5P : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ cor5Q

private def cor5X (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω i

private def cor5H (y t : ℝ) : ℝ :=
  primitiveLoss sqrtScore t - y * t

private lemma cor5W_nonneg (n : ℕ) : 0 ≤ cor5W n := by
  dsimp only [cor5W]; positivity

private lemma cor5W_two_mul (k : ℕ) : cor5W (2 * k) = (4 / 9 : ℝ) * (1 / 9 : ℝ) ^ k := by
  dsimp only [cor5W]; rw [show (2 * k) / 2 = k by omega]

private lemma cor5W_two_mul_add_one (k : ℕ) :
    cor5W (2 * k + 1) = (4 / 9 : ℝ) * (1 / 9 : ℝ) ^ k := by
  dsimp only [cor5W]; rw [show (2 * k + 1) / 2 = k by omega]

private lemma cor5Pt_two_mul (k : ℕ) : cor5Pt (2 * k) = (2 : ℝ) ^ k := by
  dsimp only [cor5Pt]
  have hev : Even (2 * k) := ⟨k, two_mul k⟩
  simp only [hev, ↓reduceIte]
  rw [show (2 * k) / 2 = k by omega]

private lemma cor5Pt_two_mul_add_one (k : ℕ) : cor5Pt (2 * k + 1) = -((2 : ℝ) ^ k) := by
  dsimp only [cor5Pt]
  simp only [Nat.not_even_bit1 k, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]

private lemma cor5Pt_abs (n : ℕ) : |cor5Pt n| = (2 : ℝ) ^ (n / 2) := by
  dsimp only [cor5Pt]
  split_ifs
  · exact abs_of_pos (pow_pos (by norm_num) _)
  · rw [abs_neg]; exact abs_of_pos (pow_pos (by norm_num) _)

private lemma cor5W_hasSum : HasSum cor5W 1 := by
  have hg_base := (hasSum_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 9 : ℝ) < 1)).mul_left (4 / 9 : ℝ)
  have hval : (4 / 9 : ℝ) * (1 - (1 / 9 : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [hval] at hg_base
  have hev : (fun k : ℕ ↦ cor5W (2 * k)) = fun k ↦ (4 / 9 : ℝ) * (1 / 9 : ℝ) ^ k :=
    funext cor5W_two_mul
  have hodd : (fun k : ℕ ↦ cor5W (2 * k + 1)) = fun k ↦ (4 / 9 : ℝ) * (1 / 9 : ℝ) ^ k :=
    funext cor5W_two_mul_add_one
  have hsum := HasSum.even_add_odd (hev ▸ hg_base) (hodd ▸ hg_base)
  have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  rwa [hhalf] at hsum

private lemma cor5Q_isProbabilityMeasure : IsProbabilityMeasure cor5Q :=
  isProbabilityMeasure_sum_dirac cor5W_nonneg cor5W_hasSum

private lemma cor5P_isProbabilityMeasure : IsProbabilityMeasure cor5P := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  dsimp only [cor5P]
  infer_instance

private lemma cor5Q_integrable_abs_cube : Integrable (fun y : ℝ ↦ |y| ^ (3 : ℝ)) cor5Q := by
  have hpt : (fun n : ℕ ↦ (ENNReal.ofReal (cor5W n)).toReal * ‖|cor5Pt n| ^ (3 : ℝ)‖) =
      fun n ↦ (4 / 9 : ℝ) * (8 / 9 : ℝ) ^ (n / 2) := by
    ext n
    rw [ENNReal.toReal_ofReal (cor5W_nonneg n),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), cor5Pt_abs,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
      mul_comm (n / 2) 3, pow_mul, show ((2 : ℝ) ^ 3) = 8 by norm_num]
    dsimp only [cor5W]
    rw [mul_assoc, ← mul_pow, show (1 / 9 : ℝ) * 8 = 8 / 9 by norm_num]
  have hs : Summable fun n : ℕ ↦
      (ENNReal.ofReal (cor5W n)).toReal * ‖|cor5Pt n| ^ (3 : ℝ)‖ := by
    rw [hpt]
    refine Summable.even_add_odd ?_ ?_
    · have hev : (fun k : ℕ ↦ (4 / 9 : ℝ) * (8 / 9 : ℝ) ^ ((2 * k) / 2)) =
          fun k ↦ (4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k :=
        funext fun k ↦ by rw [show (2 * k) / 2 = k by omega]
      rw [hev]
      exact (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (8 / 9 : ℝ) < 1)).mul_left (4 / 9 : ℝ)
    · have hodd : (fun k : ℕ ↦ (4 / 9 : ℝ) * (8 / 9 : ℝ) ^ ((2 * k + 1) / 2)) =
          fun k ↦ (4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k :=
        funext fun k ↦ by rw [show (2 * k + 1) / 2 = k by omega]
      rw [hodd]
      exact (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (8 / 9 : ℝ) < 1)).mul_left (4 / 9 : ℝ)
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) hs

private lemma cor5Q_integrable_id : Integrable id cor5Q := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  refine ((integrable_const (1 : ℝ)).add cor5Q_integrable_abs_cube).mono'
    aestronglyMeasurable_id (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, id_eq]
  by_cases hy : |y| ≤ 1
  · linarith only [hy, Real.rpow_nonneg (abs_nonneg y) (3 : ℝ)]
  · have h1 : 1 < |y| := not_le.mp hy
    have h3 : |y| ≤ |y| ^ (3 : ℝ) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1 : ℝ) ≤ 3)
      rwa [Real.rpow_one] at hpow
    linarith only [h3]

private lemma cor5Q_integral_id : ∫ y, y ∂cor5Q = 0 := by
  have hc_ne : ∀ n : ℕ, ENNReal.ofReal (cor5W n) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have hs_norm : Summable fun n : ℕ ↦ (ENNReal.ofReal (cor5W n)).toReal * ‖cor5Pt n‖ :=
    cor5Q_integrable_id.summable_of_dirac
  change ∫ y, id y ∂(Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (cor5W n) • Measure.dirac (cor5Pt n)) = 0
  rw [integral_sum_dirac_eq_tsum (x := cor5Pt) (f := id) hc_ne hs_norm]
  simp only [id_eq]
  have hsum : Summable fun n : ℕ ↦ (ENNReal.ofReal (cor5W n)).toReal • cor5Pt n :=
    hs_norm.of_norm_bounded fun n ↦ by
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_eq_abs]
  have hev_sum : Summable fun k ↦ (ENNReal.ofReal (cor5W (2 * k))).toReal • cor5Pt (2 * k) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have hodd_eq : (fun k ↦ (ENNReal.ofReal (cor5W (2 * k + 1))).toReal • cor5Pt (2 * k + 1)) =
      fun k ↦ -((ENNReal.ofReal (cor5W (2 * k))).toReal • cor5Pt (2 * k)) := by
    ext k
    rw [smul_eq_mul, smul_eq_mul, cor5W_two_mul_add_one, cor5W_two_mul,
      cor5Pt_two_mul_add_one, cor5Pt_two_mul]
    ring
  have htotal : HasSum (fun n ↦ (ENNReal.ofReal (cor5W n)).toReal • cor5Pt n)
      ((∑' k, (ENNReal.ofReal (cor5W (2 * k))).toReal • cor5Pt (2 * k)) +
        -(∑' k, (ENNReal.ofReal (cor5W (2 * k))).toReal • cor5Pt (2 * k))) :=
    HasSum.even_add_odd hev_sum.hasSum (hodd_eq ▸ hev_sum.hasSum.neg)
  rw [htotal.tsum_eq, add_neg_cancel]

private def cor5Swap (n : ℕ) : ℕ :=
  if Even n then n + 1 else n - 1

private lemma cor5Swap_involutive : Function.Involutive cor5Swap := by
  intro n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have hodd : ¬ Even (k + k + 1) := by
      rw [← two_mul]
      exact Nat.not_even_bit1 k
    simp only [cor5Swap, hev, ↓reduceIte, hodd]
    omega
  · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
    have hev : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
    simp only [cor5Swap, hodd, ↓reduceIte, hev]
    omega

private lemma cor5W_swap (n : ℕ) : cor5W (cor5Swap n) = cor5W n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [cor5Swap, hev, ↓reduceIte, cor5W]
    congr 2; omega
  · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
    simp only [cor5Swap, hodd, ↓reduceIte, cor5W]
    congr 2; omega

private lemma cor5Pt_swap (n : ℕ) : cor5Pt (cor5Swap n) = -cor5Pt n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have hodd : ¬ Even (k + k + 1) := by
      rw [← two_mul]
      exact Nat.not_even_bit1 k
    simp only [cor5Swap, hev, hodd, ↓reduceIte, cor5Pt]
    rw [show (k + k + 1) / 2 = k by omega, show (k + k) / 2 = k by omega]
  · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
    have hev : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
    simp only [cor5Swap, hodd, hev, ↓reduceIte, cor5Pt, neg_neg]
    rw [show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]

private def cor5SwapEquiv : ℕ ≃ ℕ where
  toFun := cor5Swap
  invFun := cor5Swap
  left_inv := cor5Swap_involutive
  right_inv := cor5Swap_involutive

private lemma cor5Q_isNegInvariant : cor5Q.IsNegInvariant := by
  classical
  refine ⟨Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.neg_apply]
  change (Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (cor5W n) • Measure.dirac (cor5Pt n)) (-s) =
    (Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (cor5W n) • Measure.dirac (cor5Pt n)) s
  rw [Measure.sum_apply _ hs.neg, Measure.sum_apply _ hs, ← cor5SwapEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  change (ENNReal.ofReal (cor5W (cor5Swap n)) • Measure.dirac (cor5Pt (cor5Swap n))) (-s) =
    (ENNReal.ofReal (cor5W n) • Measure.dirac (cor5Pt n)) s
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' (cor5Pt (cor5Swap n)) hs.neg,
    Measure.dirac_apply' (cor5Pt n) hs, cor5W_swap, cor5Pt_swap]
  congr 1
  rw [Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_neg, neg_neg, Pi.one_apply]

private lemma cor5H_measurable (t : ℝ) : Measurable (fun y ↦ cor5H y t) :=
  measurable_const.sub (measurable_id.mul measurable_const)

private lemma cor5H_convexOn (y : ℝ) : ConvexOn ℝ univ (cor5H y) := by
  have hneg_lin : ConvexOn ℝ univ (fun t : ℝ ↦ -y * t) :=
    ⟨convex_univ, fun t _ u _ a b _ _ _ ↦ by
      simp only [smul_eq_mul]
      exact (by ring : -y * (a * t + b * u) = a * (-y * t) + b * (-y * u)).le⟩
  have hadd := (convexOn_primitiveLoss sqrtScore_mono).add hneg_lin
  have heq : primitiveLoss sqrtScore + (fun t : ℝ ↦ -y * t) = cor5H y := funext fun t ↦ by
    dsimp only [cor5H, Pi.add_apply]; ring
  rwa [heq] at hadd

private lemma cor5H_derivs (y t : ℝ) :
    rightDeriv (cor5H y) t = sqrtScore t - y ∧ leftDeriv (cor5H y) t = sqrtScore t - y := by
  have hd1 := (rightDeriv_primitiveLoss_eq_of_continuousAt sqrtScore_mono
    (sqrtScore_continuous.continuousAt (x := t))).1
  have hlin : HasDerivAt (fun u : ℝ ↦ y * u) y t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id' t).const_mul y
  have hd2 : HasDerivAt (cor5H y) (sqrtScore t - y) t := by
    have hsub := hd1.sub hlin
    have heq : primitiveLoss sqrtScore - (fun u : ℝ ↦ y * u) = cor5H y := funext fun u ↦ by
      dsimp only [cor5H, Pi.sub_apply]
    rwa [heq] at hsub
  exact ⟨(rightDeriv_eq_deriv hd2.differentiableAt).trans hd2.deriv,
    (leftDeriv_eq_deriv hd2.differentiableAt).trans hd2.deriv⟩

private lemma cor5H_hasIntegrableOneSidedDerivs :
    HasIntegrableOneSidedDerivs cor5Q cor5H := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  intro t
  have hid : Integrable (fun y : ℝ ↦ y) cor5Q := cor5Q_integrable_id
  have hint_sub : Integrable (fun y ↦ sqrtScore t - y) cor5Q :=
    (integrable_const _).sub hid
  rw [show (fun y ↦ rightDeriv (cor5H y) t) = fun y ↦ sqrtScore t - y from
      funext fun y ↦ (cor5H_derivs y t).1,
    show (fun y ↦ leftDeriv (cor5H y) t) = fun y ↦ sqrtScore t - y from
      funext fun y ↦ (cor5H_derivs y t).2]
  exact ⟨hint_sub, hint_sub⟩

private lemma cor5H_rightDeriv_criterion (t : ℝ) :
    rightDeriv (criterionFun cor5Q cor5H 0) t = sqrtScore t := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  have hid : Integrable (fun y : ℝ ↦ y) cor5Q := cor5Q_integrable_id
  rw [rightDeriv_criterionFun cor5Q cor5H cor5H_measurable cor5H_convexOn
    cor5H_hasIntegrableOneSidedDerivs 0 t]
  have hr : (fun y ↦ rightDeriv (cor5H y) t) = fun y ↦ sqrtScore t - y :=
    funext fun y ↦ (cor5H_derivs y t).1
  rw [hr, integral_sub (integrable_const _) hid, integral_const,
    probReal_univ, one_smul, cor5Q_integral_id, sub_zero]

private lemma cor5H_leftDeriv_criterion (t : ℝ) :
    leftDeriv (criterionFun cor5Q cor5H 0) t = sqrtScore t := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  have hid : Integrable (fun y : ℝ ↦ y) cor5Q := cor5Q_integrable_id
  rw [leftDeriv_criterionFun cor5Q cor5H cor5H_measurable cor5H_convexOn
    cor5H_hasIntegrableOneSidedDerivs 0 t]
  have hl : (fun y ↦ leftDeriv (cor5H y) t) = fun y ↦ sqrtScore t - y :=
    funext fun y ↦ (cor5H_derivs y t).2
  rw [hl, integral_sub (integrable_const _) hid, integral_const,
    probReal_univ, one_smul, cor5Q_integral_id, sub_zero]

private lemma cor5H_zero_mem_argminSet : (0 : ℝ) ∈ argminSet (criterionFun cor5Q cor5H 0) := by
  have hM_cvx := convexOn_criterionFun cor5Q cor5H cor5H_measurable cor5H_convexOn
    cor5H_hasIntegrableOneSidedDerivs 0
  rw [mem_argminSet_iff_deriv hM_cvx 0, cor5H_leftDeriv_criterion 0,
    cor5H_rightDeriv_criterion 0, sqrtScore_zero]
  exact ⟨le_rfl, le_rfl⟩

private lemma cor5_hasLinearRightDerivLowerBound :
    HasLinearRightDerivLowerBound (criterionFun cor5Q cor5H 0) 0 1 1 := by
  rw [hasLinearRightDerivLowerBound_def]
  refine ⟨zero_lt_one, zero_lt_one, fun x hx ↦ ?_⟩
  rw [zero_add, cor5H_rightDeriv_criterion x, sqrtScore_eq_id_of_abs_le_one hx, one_mul]

private lemma cor5_cube_dom (y : ℝ) :
    (1 + |y|) ^ (3 : ℝ) ≤ 8 + 8 * |y| ^ (3 : ℝ) := by
  by_cases hy : |y| ≤ 1
  · have h1 : 1 + |y| ≤ 2 := by linarith only [hy]
    have h3 : (1 + |y|) ^ (3 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    linarith only [h3, h8, Real.rpow_nonneg (abs_nonneg y) (3 : ℝ)]
  · have h1 : 1 ≤ |y| := (not_le.mp hy).le
    have h2 : 1 + |y| ≤ 2 * |y| := by linarith only [h1]
    have h3 : (1 + |y|) ^ (3 : ℝ) ≤ (2 * |y|) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (abs_nonneg y),
      show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] at h3
    linarith only [h3]

private lemma cor5_rightDeriv_moment_integrable {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Integrable (fun y ↦ |rightDeriv (cor5H y) (0 + x)| ^ (3 : ℝ)) cor5Q ∧
      (∀ y : ℝ, |rightDeriv (cor5H y) (0 + x)| ^ (3 : ℝ) ≤ 8 + 8 * |y| ^ (3 : ℝ)) := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  have hrd_eq : (fun y ↦ |rightDeriv (cor5H y) (0 + x)| ^ (3 : ℝ)) =
      fun y ↦ |x - y| ^ (3 : ℝ) := by
    ext y; rw [zero_add, (cor5H_derivs y x).1, sqrtScore_eq_id_of_abs_le_one hx]
  have hmeas_fn : Measurable (fun y : ℝ ↦ |x - y| ^ (3 : ℝ)) := by
    have h3 : (fun y : ℝ ↦ |x - y| ^ (3 : ℝ)) = fun y ↦ |x - y| ^ (3 : ℕ) := by
      ext y; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h3]
    exact (continuous_const.sub continuous_id).abs.measurable.pow_const 3
  have hdom_int : Integrable (fun y : ℝ ↦ 8 + 8 * |y| ^ (3 : ℝ)) cor5Q :=
    (integrable_const 8).add (cor5Q_integrable_abs_cube.const_mul 8)
  have hpt : ∀ y : ℝ, |x - y| ^ (3 : ℝ) ≤ 8 + 8 * |y| ^ (3 : ℝ) := fun y ↦ by
    rw [mem_Icc] at hx
    have hax : |x| ≤ 1 := abs_le.mpr hx
    have htri : |x - y| ≤ 1 + |y| := by linarith only [hax, abs_sub x y]
    exact (Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)).trans (cor5_cube_dom y)
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [hrd_eq]
    refine hdom_int.mono' hmeas_fn.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpt y
  · rw [zero_add, (cor5H_derivs y x).1, sqrtScore_eq_id_of_abs_le_one hx]
    exact hpt y

private lemma cor5_hasUniformRightDerivMoment :
    HasUniformRightDerivMoment cor5Q cor5H 0 3 1 := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  rw [hasUniformRightDerivMoment_def, hasLocalRightDerivMoment_def]
  have hdom_int : Integrable (fun y : ℝ ↦ 8 + 8 * |y| ^ (3 : ℝ)) cor5Q :=
    (integrable_const 8).add (cor5Q_integrable_abs_cube.const_mul 8)
  refine ⟨⟨zero_lt_one, fun x hx ↦ (cor5_rightDeriv_moment_integrable hx).1⟩,
    ⟨∫ y, (8 + 8 * |y| ^ (3 : ℝ)) ∂cor5Q, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [rightDerivMoment_def]
  exact integral_mono (cor5_rightDeriv_moment_integrable hx).1 hdom_int
    (cor5_rightDeriv_moment_integrable hx).2

private lemma cor5_empirical_rd {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → ℝ) (t : ℝ) :
    rightDeriv (empiricalCriterion cor5H 0 cor5X k ω) t =
      sqrtScore t - (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ω i := by
  rw [rightDeriv_empiricalCriterion cor5H 0 cor5X cor5H_convexOn k ω t]
  have hfun : (fun i ↦ rightDeriv (cor5H (cor5X i ω)) t) =
      fun i ↦ sqrtScore t - ω i := funext fun i ↦ (cor5H_derivs (cor5X i ω) t).1
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  rw [hfun, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_sub, ← mul_assoc, one_div, inv_mul_cancel₀ hk_ne, one_mul]

private lemma cor5_empirical_argmin_nonempty_bddBelow {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → ℝ) :
    (argminSet (empiricalCriterion cor5H 0 cor5X k ω)).Nonempty ∧
      BddBelow (argminSet (empiricalCriterion cor5H 0 cor5X k ω)) := by
  have hMk_cvx := convexOn_empiricalCriterion cor5H 0 cor5X cor5H_convexOn k ω
  let c : ℝ := (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, ω i
  let s₁ : ℝ := (1 + |c|) ^ 2 + 1
  have hpos : 0 < (1 + |c|) ^ 2 := sq_pos_of_pos (by positivity)
  have hs₁_gt : 1 < s₁ := by dsimp only [s₁]; linarith only [hpos]
  have hs₁_rd : 1 ≤ rightDeriv (empiricalCriterion cor5H 0 cor5X k ω) s₁ := by
    rw [cor5_empirical_rd hk ω s₁]
    dsimp only [sqrtScore]
    have hn1 : ¬ s₁ ≤ -1 := not_le.mpr (by linarith only [hs₁_gt])
    have hn2 : ¬ s₁ ≤ 1 := not_le.mpr hs₁_gt
    simp only [hn1, hn2, ↓reduceIte]
    have hsq : 1 + |c| ≤ Real.sqrt s₁ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |c|)]
      exact Real.sqrt_le_sqrt (by dsimp only [s₁]; exact le_add_of_le_of_nonneg le_rfl zero_le_one)
    linarith only [hsq, le_abs_self c]
  let s₂ : ℝ := -((1 + |c|) ^ 2 + 1)
  have hs₂_lt : s₂ < -1 := by dsimp only [s₂]; linarith only [hpos]
  have hs₂_rd : rightDeriv (empiricalCriterion cor5H 0 cor5X k ω) s₂ ≤ -1 := by
    rw [cor5_empirical_rd hk ω s₂]
    dsimp only [sqrtScore]
    simp only [hs₂_lt.le, ↓reduceIte]
    have hsq : 1 + |c| ≤ Real.sqrt (-s₂) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |c|)]
      exact Real.sqrt_le_sqrt
        (by dsimp only [s₂]; rw [neg_neg]; exact le_add_of_le_of_nonneg le_rfl zero_le_one)
    linarith only [hsq, neg_abs_le c]
  have htop : Tendsto (empiricalCriterion cor5H 0 cor5X k ω) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ t + (-s₁ + empiricalCriterion cor5H 0 cor5X k ω s₁))
        atTop atTop :=
      (tendsto_id : Tendsto id atTop atTop).atTop_add
        (tendsto_const_nhds (x := -s₁ + empiricalCriterion cor5H 0 cor5X k ω s₁))
    refine tendsto_atTop_mono' atTop ?_ hlin
    refine eventually_atTop.mpr ⟨s₁, fun t ht ↦ ?_⟩
    have hsup := add_rightDeriv_mul_le hMk_cvx s₁ t
    have hmul : 1 * (t - s₁) ≤ rightDeriv (empiricalCriterion cor5H 0 cor5X k ω) s₁ * (t - s₁) :=
      mul_le_mul_of_nonneg_right hs₁_rd (sub_nonneg.mpr ht)
    linarith only [hsup, hmul]
  have hbot : Tendsto (empiricalCriterion cor5H 0 cor5X k ω) atBot atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ -(t - s₂) + empiricalCriterion cor5H 0 cor5X k ω s₂)
        atBot atTop :=
      ((tendsto_neg_atBot_atTop (G := ℝ)).atTop_add
        (tendsto_const_nhds (x := s₂ + empiricalCriterion cor5H 0 cor5X k ω s₂))).congr
        fun t ↦ by change -t + (s₂ + empiricalCriterion cor5H 0 cor5X k ω s₂) = -(t - s₂) + _; ring
    refine tendsto_atTop_mono' atBot ?_ hlin
    refine eventually_atBot.mpr ⟨s₂, fun t ht ↦ ?_⟩
    have hsup := add_rightDeriv_mul_le hMk_cvx s₂ t
    have hmul : -1 * (t - s₂) ≤ rightDeriv (empiricalCriterion cor5H 0 cor5X k ω) s₂ * (t - s₂) :=
      mul_le_mul_of_nonpos_right hs₂_rd (sub_nonpos.mpr ht)
    linarith only [hsup, hmul]
  have hcomp := isCompact_nonempty_argminSet_of_coercive hMk_cvx htop hbot
  exact ⟨hcomp.2, hcomp.1.bddBelow⟩

private def cor5K0 (n : ℕ) : ℕ :=
  Nat.log 2 ((n + 1) ^ 2) + 1

private lemma cor5K0_gt (n : ℕ) : (n + 1) ^ 2 < 2 ^ cor5K0 n :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((n + 1) ^ 2)

private lemma cor5K0_le (n : ℕ) : 2 ^ cor5K0 n ≤ 2 * (n + 1) ^ 2 := by
  have hle := Nat.pow_log_le_self 2 (by positivity : (n + 1) ^ 2 ≠ 0)
  dsimp only [cor5K0]
  rw [pow_succ]
  omega

private lemma cor5_event_subset (n : ℕ) :
    {ω : ℕ → ℝ | ω 0 = (2 : ℝ) ^ cor5K0 n} ∩
        {ω : ℕ → ℝ | 0 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), ω i} ⊆
      {ω | ∃ k ≥ n, (1 : ℝ) < ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        |smallestConvexMEstimator cor5H 0 cor5X k ω - 0|} := by
  intro ω ⟨hω0, hωB⟩
  rw [Set.mem_ofPred_eq] at hω0 hωB ⊢
  refine ⟨n + 1, Nat.le_succ n, ?_⟩
  have hsum_split : ∑ i ∈ Finset.range (n + 1), ω i =
      ω 0 + ∑ i ∈ Finset.Ico 1 (n + 1), ω i := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n)]
  have hpow_real : ((n + 1 : ℝ) ^ 2 + 1 : ℝ) ≤ (2 : ℝ) ^ cor5K0 n := by
    exact_mod_cast (cor5K0_gt n)
  have hsum_ge : ((n + 1 : ℝ) ^ 2 + 1 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), ω i := by
    linarith only [hω0, hωB, hsum_split, hpow_real]
  have hk1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hMk_cvx := convexOn_empiricalCriterion cor5H 0 cor5X cor5H_convexOn (n + 1) ω
  have hrd_neg : rightDeriv (empiricalCriterion cor5H 0 cor5X (n + 1) ω) ((n + 1 : ℝ) ^ 2) < 0 := by
    rw [cor5_empirical_rd hk1 ω ((n + 1 : ℝ) ^ 2),
      sqrtScore_sq (le_add_of_nonneg_left (Nat.cast_nonneg n))]
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
    rw [hcast]
    have havg_gt : (n + 1 : ℝ) < (1 / (n + 1 : ℝ)) * ∑ i ∈ Finset.range (n + 1), ω i := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn1_pos]
      linarith only [hsum_ge]
    linarith only [havg_gt]
  have hemp := cor5_empirical_argmin_nonempty_bddBelow hk1 ω
  have hlt_est : (n + 1 : ℝ) ^ 2 < smallestConvexMEstimator cor5H 0 cor5X (n + 1) ω := by
    rw [smallestConvexMEstimator_def,
      lt_smallestArgmin_iff_rightDeriv_neg hMk_cvx hemp.1 hemp.2]
    exact hrd_neg
  rw [sub_zero, abs_of_pos ((by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2).trans hlt_est)]
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn1_pos.le, Real.rpow_natCast]
  have hmul := mul_lt_mul_of_pos_left hlt_est (by positivity : (0 : ℝ) < ((n + 1 : ℝ) ^ 2)⁻¹)
  rwa [inv_mul_cancel₀ (by positivity)] at hmul

private lemma cor5_prob_A_ge (n : ℕ) :
    (1 / 27 : ℝ) / ((n + 1 : ℝ) ^ 7) ≤
      cor5P.real {ω : ℕ → ℝ | ω 0 = (2 : ℝ) ^ cor5K0 n} := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  have hev : {ω : ℕ → ℝ | ω 0 = (2 : ℝ) ^ cor5K0 n} =
      (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {(2 : ℝ) ^ cor5K0 n} := rfl
  have hlaw0 := (iIndepFun_eval_infinitePi_ht cor5Q).2.2 0
  have hP_eq : cor5P = Measure.infinitePi fun _ ↦ cor5Q := rfl
  rw [hev, Measure.real, hP_eq,
    ← Measure.map_apply (measurable_pi_apply (a := 0)) (measurableSet_singleton _),
    hlaw0.map_eq]
  have hle_sum : ENNReal.ofReal (cor5W (2 * cor5K0 n)) ≤ cor5Q {(2 : ℝ) ^ cor5K0 n} := by
    have hdir :
        (ENNReal.ofReal (cor5W (2 * cor5K0 n)) •
          Measure.dirac (cor5Pt (2 * cor5K0 n))) {(2 : ℝ) ^ cor5K0 n} =
          ENNReal.ofReal (cor5W (2 * cor5K0 n)) := by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), cor5Pt_two_mul,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
    dsimp only [cor5Q]
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    exact (le_of_eq hdir.symm).trans
      (le_tsum (fun i ↦ (ENNReal.ofReal (cor5W i) • Measure.dirac (cor5Pt i))
        {(2 : ℝ) ^ cor5K0 n}) (2 * cor5K0 n))
  have htoReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top cor5Q _)).mpr
    hle_sum
  rw [ENNReal.toReal_ofReal (cor5W_nonneg _)] at htoReal
  have hw_val : cor5W (2 * cor5K0 n) = (4 / 9 : ℝ) * (1 / (9 : ℝ) ^ cor5K0 n) := by
    rw [cor5W_two_mul, one_div_pow]
  have h9_le : (9 : ℝ) ^ cor5K0 n ≤ 12 * (n + 1 : ℝ) ^ 7 := by
    have hpow_nat : 9 ^ (2 * cor5K0 n) ≤ (12 * (n + 1) ^ 7) ^ 2 := by
      have h81 : 9 ^ (2 * cor5K0 n) = 81 ^ cor5K0 n := by rw [pow_mul]; norm_num
      have h128 : 81 ^ cor5K0 n ≤ 128 ^ cor5K0 n := Nat.pow_le_pow_left (by decide) (cor5K0 n)
      have h2k : 128 ^ cor5K0 n = (2 ^ cor5K0 n) ^ 7 := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul, mul_comm 7 (cor5K0 n), pow_mul]
      have hle7 : (2 ^ cor5K0 n) ^ 7 ≤ (2 * (n + 1) ^ 2) ^ 7 :=
        Nat.pow_le_pow_left (cor5K0_le n) 7
      have h144_coef : (2 : ℕ) ^ 7 ≤ 12 ^ 2 := by decide
      have h144 : (2 * (n + 1) ^ 2) ^ 7 ≤ (12 * (n + 1) ^ 7) ^ 2 := by
        calc (2 * (n + 1) ^ 2) ^ 7 = 2 ^ 7 * (n + 1) ^ 14 := by ring
          _ ≤ 12 ^ 2 * (n + 1) ^ 14 := Nat.mul_le_mul_right _ h144_coef
          _ = (12 * (n + 1) ^ 7) ^ 2 := by ring
      exact h81.trans_le (h128.trans (h2k ▸ (hle7.trans h144)))
    have hpow_real : ((9 : ℝ) ^ cor5K0 n) ^ 2 ≤ (12 * (n + 1 : ℝ) ^ 7) ^ 2 := by
      exact_mod_cast
        (by rwa [← pow_mul, mul_comm (cor5K0 n) 2] :
          (9 ^ cor5K0 n) ^ 2 ≤ (12 * (n + 1) ^ 7) ^ 2)
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hpow_real
  have hinv_ge : 1 / (12 * (n + 1 : ℝ) ^ 7) ≤ 1 / (9 : ℝ) ^ cor5K0 n :=
    one_div_le_one_div_of_le (by positivity) h9_le
  have hcoef : (1 / 27 : ℝ) = (4 / 9 : ℝ) * (12 : ℝ)⁻¹ := by norm_num
  calc (1 / 27 : ℝ) / (n + 1 : ℝ) ^ 7
      = (4 / 9 : ℝ) * (1 / (12 * (n + 1 : ℝ) ^ 7)) := by
        rw [one_div (12 * (n + 1 : ℝ) ^ 7), mul_inv, div_eq_mul_inv (1 / 27 : ℝ),
          ← mul_assoc, hcoef]
    _ ≤ (4 / 9 : ℝ) * (1 / (9 : ℝ) ^ cor5K0 n) := mul_le_mul_of_nonneg_left hinv_ge (by norm_num)
    _ = cor5W (2 * cor5K0 n) := hw_val.symm
    _ ≤ (cor5Q {(2 : ℝ) ^ cor5K0 n}).toReal := htoReal

private lemma cor5_prob_B_ge (n : ℕ) :
    (1 / 2 : ℝ) ≤ cor5P.real {ω : ℕ → ℝ | 0 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), ω i} := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  have : IsProbabilityMeasure cor5P := cor5P_isProbabilityMeasure
  let B : Set (ℕ → ℝ) := {ω | 0 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), ω i}
  let T : (ℕ → ℝ) → (ℕ → ℝ) := fun ω i ↦ -ω i
  have hP_map : cor5P.map T = cor5P := by
    dsimp only [cor5P, T]
    rw [Measure.infinitePi_map_pi (fun _ ↦ cor5Q) (fun _ ↦ measurable_neg)]
    congr 1; funext _; exact cor5Q_isNegInvariant.neg_eq_self
  have hB_eq : T ⁻¹' B = {ω : ℕ → ℝ | ∑ i ∈ Finset.Ico 1 (n + 1), ω i ≤ 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, T, Finset.sum_neg_distrib, neg_nonneg]
  have hPB_symm : cor5P.real B =
      cor5P.real {ω : ℕ → ℝ | ∑ i ∈ Finset.Ico 1 (n + 1), ω i ≤ 0} := by
    have hB_meas' : MeasurableSet B :=
      (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i) measurableSet_Ici
    have hT_meas : Measurable T :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
    rw [← hB_eq, Measure.real, Measure.real, ← Measure.map_apply hT_meas hB_meas', hP_map]
  have huniv_sub : (univ : Set (ℕ → ℝ)) ⊆
      B ∪ {ω : ℕ → ℝ | ∑ i ∈ Finset.Ico 1 (n + 1), ω i ≤ 0} := fun ω _ ↦ by
    rcases le_total 0 (∑ i ∈ Finset.Ico 1 (n + 1), ω i) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have h1 : (1 : ℝ) ≤
      cor5P.real B + cor5P.real {ω : ℕ → ℝ | ∑ i ∈ Finset.Ico 1 (n + 1), ω i ≤ 0} := by
    calc (1 : ℝ) = cor5P.real univ := (probReal_univ (μ := cor5P)).symm
      _ ≤ cor5P.real (B ∪ {ω : ℕ → ℝ | ∑ i ∈ Finset.Ico 1 (n + 1), ω i ≤ 0}) :=
          measureReal_mono huniv_sub
      _ ≤ cor5P.real B + cor5P.real {ω : ℕ → ℝ | ∑ i ∈ Finset.Ico 1 (n + 1), ω i ≤ 0} :=
          measureReal_union_le _ _
  linarith only [h1, hPB_symm]

private lemma cor5_tail_ge (n : ℕ) :
    (1 / 54 : ℝ) * ((n + 1 : ℝ)⁻¹) ≤
      ((n + 1 : ℝ) ^ ((7 : ℝ) - 1)) *
        cor5P.real {ω | ∃ k ≥ n, (1 : ℝ) < ((n + 1 : ℝ) ^ (-2 : ℝ)) *
          |smallestConvexMEstimator cor5H 0 cor5X k ω - 0|} := by
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  have : IsProbabilityMeasure cor5P := cor5P_isProbabilityMeasure
  let A : Set (ℕ → ℝ) := {ω | ω 0 = (2 : ℝ) ^ cor5K0 n}
  let B : Set (ℕ → ℝ) := {ω | 0 ≤ ∑ i ∈ Finset.Ico 1 (n + 1), ω i}
  have hind_split := indepFun_eval_zero_sum_Ico (iIndepFun_eval_infinitePi_ht cor5Q).2.1 n
  have hA_meas :
      MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap fun ω : ℕ → ℝ ↦ ω 0] A :=
    ⟨{(2 : ℝ) ^ cor5K0 n}, measurableSet_singleton _, rfl⟩
  have hB_meas : MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap
      fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.Ico 1 (n + 1), ω i] B :=
    ⟨Set.Ici 0, measurableSet_Ici, rfl⟩
  have hP_inter : cor5P.real (A ∩ B) = cor5P.real A * cor5P.real B := by
    have hP_eq : cor5P = Measure.infinitePi fun _ ↦ cor5Q := rfl
    rw [hP_eq, Measure.real, Measure.real, Measure.real, hind_split.meas_inter hA_meas hB_meas,
      ENNReal.toReal_mul]
  have hP_AB : (1 / 54 : ℝ) / ((n + 1 : ℝ) ^ 7) ≤ cor5P.real (A ∩ B) := by
    rw [hP_inter]
    calc (1 / 54 : ℝ) / (n + 1 : ℝ) ^ 7
        = ((1 / 27 : ℝ) / (n + 1 : ℝ) ^ 7) * (1 / 2 : ℝ) := by ring
      _ ≤ cor5P.real A * cor5P.real B :=
          mul_le_mul (cor5_prob_A_ge n) (cor5_prob_B_ge n) (by norm_num) (by positivity)
  have htail := hP_AB.trans (measureReal_mono (cor5_event_subset n))
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpow : (n + 1 : ℝ) ^ 6 * ((n + 1 : ℝ) ^ 7)⁻¹ = (n + 1 : ℝ)⁻¹ := by
    rw [pow_succ _ 6, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero 6 hn1_pos.ne'), mul_one]
  calc (1 / 54 : ℝ) * (n + 1 : ℝ)⁻¹
      = (n + 1 : ℝ) ^ 6 * ((1 / 54 : ℝ) / (n + 1 : ℝ) ^ 7) := by
        rw [← hpow, div_eq_mul_inv]; ring
    _ ≤ ((n + 1 : ℝ) ^ ((7 : ℝ) - 1)) *
          cor5P.real {ω | ∃ k ≥ n, (1 : ℝ) < ((n + 1 : ℝ) ^ (-2 : ℝ)) *
            |smallestConvexMEstimator cor5H 0 cor5X k ω - 0|} := by
        rw [show ((7 : ℝ) - 1) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left htail (pow_nonneg hn1_pos.le 6)

private lemma cor5_not_summable :
    ¬ Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ ((7 : ℝ) - 1)) *
      cor5P.real {ω | ∃ k ≥ n, (1 : ℝ) < ((n + 1 : ℝ) ^ (-2 : ℝ)) *
        |smallestConvexMEstimator cor5H 0 cor5X k ω - 0|} := by
  intro hsum
  have hinv_sum : Summable fun n : ℕ ↦ (1 / 54 : ℝ) * ((n + 1 : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) cor5_tail_ge hsum
  have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) =
      fun n : ℕ ↦ 54 * ((1 / 54 : ℝ) * ((n + 1 : ℝ)⁻¹)) := by
    ext n; push_cast; ring
  have hnat_sum : Summable fun n : ℕ ↦ ((n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1, hshift]
    exact hinv_sum.mul_left 54
  exact Real.not_summable_natCast_inv hnat_sum

/-- **Counterexample to compiled Corollary 5 (`(65)`, `γ < 0`)** (`supremal.tex`, Section 6,
lines 863–864): for the symmetric heavy-tailed distribution
`Q = ∑'_{k≥0} (4/9) 9^{-k} (δ_{2^k} + δ_{-2^k})`, `h(y, t) = ∫_0^t ψ(u) du - y t`, `s = 3`,
`x₀ = 1`, `c = 1`, `δ = 1`, `γ = -2`, `r = 7`, and `ε = 1`, all assumptions of Corollary 5 hold
with `7 < (1 / 2 - (-2)) * 3`, yet
`(n + 1)^6 P(∃ k ≥ n, 1 < (n + 1)^{-2} |m̂_k|) ≥ (1 / 54) / (n + 1)` diverges. -/
theorem counterexample_corollary_5_neg_gamma :
    let w : ℕ → ℝ := fun n ↦ (4 / 9 : ℝ) * (1 / 9 : ℝ) ^ (n / 2)
    let pt : ℕ → ℝ := fun n ↦ if Even n then (2 : ℝ) ^ (n / 2) else -((2 : ℝ) ^ (n / 2))
    let Q : Measure ℝ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (pt n)
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let ψ : ℝ → ℝ := fun u ↦ if u ≤ -1 then -Real.sqrt (-u) else if u ≤ 1 then u else Real.sqrt u
    let h : ℝ → ℝ → ℝ := fun y t ↦ primitiveLoss ψ t - y * t
    IsProbabilityMeasure Q ∧
      (∀ t, Measurable (fun s ↦ h s t)) ∧
      (∀ s, ConvexOn ℝ univ (h s)) ∧
      HasIntegrableOneSidedDerivs Q h ∧
      (0 : ℝ) ∈ argminSet (criterionFun Q h 0) ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) Q P) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂P,
        (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
          BddBelow (argminSet (empiricalCriterion h 0 X k ω))) ∧
      HasLinearRightDerivLowerBound (criterionFun Q h 0) 0 1 1 ∧
      (2 : ℝ) < 3 ∧
      HasUniformRightDerivMoment Q h 0 3 1 ∧
      ((-2 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 7 ∧ (7 : ℝ) < (1 / 2 - (-2 : ℝ)) * 3 ∧
        ¬ (7 : ℝ) < (1 / 2 - max (-2 : ℝ) 0) * 3) ∧
      ¬ Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ ((7 : ℝ) - 1)) *
        P.real {ω | ∃ k ≥ n, (1 : ℝ) < ((n + 1 : ℝ) ^ (-2 : ℝ)) *
          |smallestConvexMEstimator h 0 X k ω - 0|} := by
  intro w pt Q P X ψ h
  have : IsProbabilityMeasure cor5Q := cor5Q_isProbabilityMeasure
  have hpi := iIndepFun_eval_infinitePi_ht cor5Q
  exact ⟨cor5Q_isProbabilityMeasure, cor5H_measurable, cor5H_convexOn,
    cor5H_hasIntegrableOneSidedDerivs, cor5H_zero_mem_argminSet, hpi.1, hpi.2.1, hpi.2.2,
    fun k hk ↦ Eventually.of_forall (cor5_empirical_argmin_nonempty_bddBelow hk),
    cor5_hasLinearRightDerivLowerBound, by norm_num, cor5_hasUniformRightDerivMoment,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, cor5_not_summable⟩

end CounterexampleCor5

/-! ### 3. Counterexample 4: Remark `\label{moment}`, `(22)` (`supremal.tex:341–342, 346`) -/

section CounterexampleRemark22

private def remW (n : ℕ) : ℝ :=
  if n = 0 then (3 / 5 : ℝ) else (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)

private def remPt (n : ℕ) : ℝ :=
  if n = 0 then (-1 : ℝ) else (2 : ℝ) ^ (n - 1)

private def remQ : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (remW n) • Measure.dirac (remPt n)

private def remP : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ remQ

private def remX (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω i

private lemma remW_nonneg (n : ℕ) : 0 ≤ remW n := by
  dsimp only [remW]; split_ifs <;> positivity

private lemma remW_zero : remW 0 = 3 / 5 := by
  dsimp only [remW]; simp only [↓reduceIte]

private lemma remW_succ (k : ℕ) : remW (k + 1) = (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ k := by
  dsimp only [remW]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

private lemma remPt_zero : remPt 0 = -1 := by
  dsimp only [remPt]; simp only [↓reduceIte]

private lemma remPt_succ (k : ℕ) : remPt (k + 1) = (2 : ℝ) ^ k := by
  dsimp only [remPt]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

private lemma remW_tail_hasSum :
    HasSum (fun k : ℕ ↦ (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ k) (2 / 5 : ℝ) := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (3 / 10 : ℝ)
  have hval : (3 / 10 : ℝ) * (1 - (1 / 4 : ℝ))⁻¹ = (2 / 5 : ℝ) := by norm_num
  rwa [hval] at hg

private lemma remW_hasSum : HasSum remW 1 := by
  rw [← hasSum_nat_add_iff' 1]
  have hshift : (fun k : ℕ ↦ remW (k + 1)) = fun k ↦ (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ k :=
    funext remW_succ
  rw [hshift, Finset.sum_range_one, remW_zero, show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num]
  exact remW_tail_hasSum

private lemma remQ_isProbabilityMeasure : IsProbabilityMeasure remQ :=
  isProbabilityMeasure_sum_dirac remW_nonneg remW_hasSum

private lemma remP_isProbabilityMeasure : IsProbabilityMeasure remP := by
  have : IsProbabilityMeasure remQ := remQ_isProbabilityMeasure
  dsimp only [remP]
  infer_instance

private lemma remQ_summable_abs :
    Summable fun n : ℕ ↦ (ENNReal.ofReal (remW n)).toReal * ‖remPt n‖ := by
  rw [← summable_nat_add_iff 1]
  have hshift : (fun k : ℕ ↦ (ENNReal.ofReal (remW (k + 1))).toReal * ‖remPt (k + 1)‖) =
      fun k ↦ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [ENNReal.toReal_ofReal (remW_nonneg _), remW_succ, remPt_succ,
      Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
    calc (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ k * (2 : ℝ) ^ k
        = (3 / 10 : ℝ) * ((1 / 4 : ℝ) * 2) ^ k := by rw [mul_pow]; ring
      _ = (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by norm_num
  rw [hshift]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _

private lemma remQ_integrable_id : Integrable id remQ :=
  integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) remQ_summable_abs

private lemma remQ_integral_id : ∫ y, y ∂remQ = 0 := by
  have hc_ne : ∀ n : ℕ, ENNReal.ofReal (remW n) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  change ∫ y, id y ∂(Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (remW n) • Measure.dirac (remPt n)) = 0
  rw [integral_sum_dirac_eq_tsum (x := remPt) (f := id) hc_ne remQ_summable_abs]
  simp only [id_eq]
  have hsum_pt : Summable fun n : ℕ ↦ (ENNReal.ofReal (remW n)).toReal • remPt n :=
    remQ_summable_abs.of_norm_bounded fun n ↦ by
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_eq_abs]
  rw [hsum_pt.tsum_eq_zero_add]
  have hzero : (ENNReal.ofReal (remW 0)).toReal • remPt 0 = -(3 / 5 : ℝ) := by
    rw [ENNReal.toReal_ofReal (remW_nonneg 0), smul_eq_mul, remW_zero, remPt_zero]
    norm_num
  have htail : (fun k : ℕ ↦ (ENNReal.ofReal (remW (k + 1))).toReal • remPt (k + 1)) =
      fun k ↦ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [ENNReal.toReal_ofReal (remW_nonneg _), smul_eq_mul, remW_succ, remPt_succ]
    calc (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ k * (2 : ℝ) ^ k
        = (3 / 10 : ℝ) * ((1 / 4 : ℝ) * 2) ^ k := by rw [mul_pow]; ring
      _ = (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by norm_num
  have hgeom : HasSum (fun k ↦ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ k) (3 / 5 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (3 / 10 : ℝ)
    have hval : (3 / 10 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = (3 / 5 : ℝ) := by norm_num
    rwa [hval] at hg
  rw [hzero, htail, hgeom.tsum_eq]
  norm_num

private lemma rem_mgf_integrable :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun y ↦ Real.exp (θ * rightDeriv (sqHalf y) (0 + x))) remQ := by
  intro x hx θ hθ
  have hr : (fun y ↦ Real.exp (θ * rightDeriv (sqHalf y) (0 + x))) =
      fun y ↦ Real.exp (θ * (x - y)) := funext fun y ↦ by rw [zero_add, (sqHalf_derivs y x).1]
  rw [hr]
  refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
  rw [← summable_nat_add_iff 1]
  have hbd : ∀ k : ℕ,
      (ENNReal.ofReal (remW (k + 1))).toReal * ‖Real.exp (θ * (x - remPt (k + 1)))‖ ≤
        (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k
    rw [ENNReal.toReal_ofReal (remW_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpt_ge1 : (1 : ℝ) ≤ remPt (k + 1) := by
      rw [remPt_succ]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hexp_le1 : Real.exp (θ * (x - remPt (k + 1))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      rw [mem_Icc] at hx
      exact mul_nonpos_of_nonneg_of_nonpos hθ.1.le (by linarith only [hx.2, hpt_ge1])
    rw [remW_succ]
    exact mul_le_of_le_one_right (by positivity) hexp_le1
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd remW_tail_hasSum.summable

private lemma rem_not_integrable_sq :
    ¬ Integrable (fun y ↦ |rightDeriv (sqHalf y) 0| ^ (2 : ℝ)) remQ := by
  intro hint2
  have hpt : (fun y ↦ |rightDeriv (sqHalf y) 0| ^ (2 : ℝ)) = fun y ↦ y ^ 2 := by
    ext y
    rw [(sqHalf_derivs y 0).1, zero_sub, abs_neg,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hpt] at hint2
  have hsum := hint2.summable_of_dirac
  rw [← summable_nat_add_iff 1] at hsum
  have hconst : (fun k : ℕ ↦ (ENNReal.ofReal (remW (k + 1))).toReal * ‖remPt (k + 1) ^ 2‖) =
      fun _ ↦ (3 / 10 : ℝ) := by
    ext k
    rw [ENNReal.toReal_ofReal (remW_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
      remW_succ, remPt_succ, mul_assoc, ← pow_mul, mul_comm k 2, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
      one_pow, mul_one]
  rw [hconst] at hsum
  have htend := hsum.tendsto_atTop_zero
  linarith only [tendsto_nhds_unique htend tendsto_const_nhds]

private lemma remQ_ae_ge_neg_one : ∀ᵐ y ∂remQ, (-1 : ℝ) ≤ y := by
  have hset : MeasurableSet {y : ℝ | ¬ (-1 : ℝ) ≤ y} :=
    (continuous_id.measurable measurableSet_Ici).compl
  dsimp only [remQ]
  rw [ae_iff, Measure.sum_apply _ hset]
  have h0 : ∀ n : ℕ,
      (ENNReal.ofReal (remW n) • Measure.dirac (remPt n)) {y : ℝ | ¬ (-1 : ℝ) ≤ y} = 0 := by
    intro n
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hset]
    have hge : (-1 : ℝ) ≤ remPt n := by
      rcases n with _ | k
      · rw [remPt_zero]
      · rw [remPt_succ]
        linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    have hnot : remPt n ∉ {y : ℝ | ¬ (-1 : ℝ) ≤ y} := fun hmem ↦ hmem hge
    rw [Set.indicator_of_notMem hnot, mul_zero]
  simp only [h0, tsum_zero]

private lemma rem_tail_ge {n : ℕ} (hn : 1 ≤ n) :
    (3 / 160 : ℝ) / ((n : ℝ) ^ 2) ≤
      remP.real {ω | ∃ k ≥ n, (1 : ℝ) < |smallestConvexMEstimator sqHalf 0 remX k ω - 0|} := by
  have : IsProbabilityMeasure remQ := remQ_isProbabilityMeasure
  have : IsProbabilityMeasure remP := remP_isProbabilityMeasure
  let k₀ : ℕ := Nat.log 2 (2 * n) + 1
  have hk₀_gt : 2 * n < 2 ^ k₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * n)
  have hk₀_le : 2 ^ k₀ ≤ 4 * n := by
    have hle := Nat.pow_log_le_self 2 (by positivity : 2 * n ≠ 0)
    dsimp only [k₀]; rw [pow_succ]; omega
  let A : Set (ℕ → ℝ) := {ω | ω 0 = (2 : ℝ) ^ k₀}
  have hlaw := (iIndepFun_eval_infinitePi_ht remQ).2.2
  have hall_ge : ∀ᵐ ω ∂remP, ∀ i : ℕ, (-1 : ℝ) ≤ remX i ω :=
    ae_all_iff.mpr fun i ↦
      ((hlaw i).ae_iff ((continuous_id.measurable measurableSet_Ici).mem)).mpr remQ_ae_ge_neg_one
  have h_ae_sub : A ≤ᵐ[remP]
      {ω | ∃ k ≥ n, (1 : ℝ) < |smallestConvexMEstimator sqHalf 0 remX k ω - 0|} := by
    filter_upwards [hall_ge] with ω hω hω0
    rw [Set.mem_ofPred_eq] at hω0
    refine ⟨n, le_rfl, ?_⟩
    rw [(sqHalf_empirical_argmin remX hn ω).2.2, sub_zero]
    have hsum_split : ∑ i ∈ Finset.range n, remX i ω =
        ω 0 + ∑ i ∈ Finset.Ico 1 n, remX i ω := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
      rfl
    have htail_sum : -((n : ℝ) - 1) ≤ ∑ i ∈ Finset.Ico 1 n, remX i ω := by
      have h1 : ∑ _i ∈ Finset.Ico 1 n, (-1 : ℝ) ≤ ∑ i ∈ Finset.Ico 1 n, remX i ω :=
        Finset.sum_le_sum fun i _ ↦ hω i
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn] at h1
      push_cast at h1
      linarith only [h1]
    have h2k_real : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hk₀_gt
    push_cast at h2k_real
    have hgt_n : (n : ℝ) < ∑ i ∈ Finset.range n, remX i ω := by
      have hx0 : remX 0 ω = ω 0 := rfl
      linarith only [hsum_split, hω0, htail_sum, h2k_real, hx0]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have havg_gt : (1 : ℝ) < (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, remX i ω := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn_pos, one_mul]; exact hgt_n
    exact havg_gt.trans_le (le_abs_self _)
  have hPA : (3 / 160 : ℝ) / ((n : ℝ) ^ 2) ≤ remP.real A := by
    have hev : A = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {(2 : ℝ) ^ k₀} := rfl
    have hP_eq : remP = Measure.infinitePi fun _ ↦ remQ := rfl
    rw [hev, Measure.real, hP_eq,
      ← Measure.map_apply (measurable_pi_apply (a := 0)) (measurableSet_singleton _),
      (hlaw 0).map_eq]
    have hle_sum : ENNReal.ofReal (remW (k₀ + 1)) ≤ remQ {(2 : ℝ) ^ k₀} := by
      have hdir :
          (ENNReal.ofReal (remW (k₀ + 1)) • Measure.dirac (remPt (k₀ + 1))) {(2 : ℝ) ^ k₀} =
            ENNReal.ofReal (remW (k₀ + 1)) := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _), remPt_succ,
          Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
      dsimp only [remQ]
      rw [Measure.sum_apply _ (measurableSet_singleton _)]
      exact (le_of_eq hdir.symm).trans
        (le_tsum (fun i ↦ (ENNReal.ofReal (remW i) • Measure.dirac (remPt i)) {(2 : ℝ) ^ k₀})
          (k₀ + 1))
    have htoReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top remQ _)).mpr
      hle_sum
    rw [ENNReal.toReal_ofReal (remW_nonneg _)] at htoReal
    have hw_val : remW (k₀ + 1) = (3 / 10 : ℝ) * (1 / (4 : ℝ) ^ k₀) := by
      rw [remW_succ, one_div_pow]
    have h4_le : (4 : ℝ) ^ k₀ ≤ 16 * (n : ℝ) ^ 2 := by
      have hnat : 4 ^ k₀ ≤ 16 * n ^ 2 := by
        calc 4 ^ k₀ = (2 * 2) ^ k₀ := rfl
          _ = 2 ^ k₀ * 2 ^ k₀ := mul_pow 2 2 k₀
          _ = (2 ^ k₀) ^ 2 := (sq _).symm
          _ ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hk₀_le 2
          _ = 16 * n ^ 2 := by ring
      exact_mod_cast hnat
    have hinv : 1 / (16 * (n : ℝ) ^ 2) ≤ 1 / (4 : ℝ) ^ k₀ :=
      one_div_le_one_div_of_le (by positivity) h4_le
    have hcoef : (3 / 160 : ℝ) = (3 / 10 : ℝ) * (16 : ℝ)⁻¹ := by norm_num
    calc (3 / 160 : ℝ) / (n : ℝ) ^ 2
        = (3 / 10 : ℝ) * (1 / (16 * (n : ℝ) ^ 2)) := by
          rw [one_div (16 * (n : ℝ) ^ 2), mul_inv, div_eq_mul_inv (3 / 160 : ℝ),
            ← mul_assoc, hcoef]
      _ ≤ (3 / 10 : ℝ) * (1 / (4 : ℝ) ^ k₀) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = remW (k₀ + 1) := hw_val.symm
      _ ≤ (remQ {(2 : ℝ) ^ k₀}).toReal := htoReal
  exact hPA.trans (ENNReal.toReal_mono (measure_ne_top remP _) (measure_mono_ae h_ae_sub))

private lemma rem_not_exp_rate :
    ¬ ∃ β : ℝ, 0 < β ∧ ∀ n ≥ 1,
      remP.real {ω | ∃ k ≥ n, (1 : ℝ) < |smallestConvexMEstimator sqHalf 0 remX k ω - 0|} ≤
        2 * Real.exp (-β * (n : ℝ)) := by
  rintro ⟨β, hβ_pos, hβ⟩
  have htend0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2) * Real.exp (-β * (n : ℝ))) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hβ_pos)).div_const (β ^ 2)
    rw [zero_div] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    dsimp only [Function.comp_def]
    have hne : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ_pos.ne'
    rw [mul_pow, mul_assoc (β ^ 2), mul_div_cancel_left₀ _ hne, neg_mul]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 3 / 320)))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt := hN n (le_max_left N 1)
  have hupper := hβ n hn1
  have hlower := rem_tail_ge hn1
  have hcontra : 2 * Real.exp (-β * (n : ℝ)) < (3 / 160 : ℝ) / (n : ℝ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hlt (inv_pos.mpr (sq_pos_of_pos hn_pos))
    rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 2 hn_pos.ne'), one_mul] at hmul
    rw [div_eq_mul_inv]
    linarith only [hmul]
  exact absurd (hlower.trans hupper) hcontra.not_ge

/-- **Counterexample to one-sided MGF condition `(22)`** (`\label{moment}`, `supremal.tex`,
Section 2, lines 341–368): with `Q = (3 / 5) δ_{-1} + ∑'_{k≥0} (3 / 10) 4^{-k} δ_{2^k}`,
`h(y, t) = (1 / 2) (t - y)^2`, `t₀ = 0`, `m = 0`, `x₀ = 1`, and `θ₀ = 1`, the MGF
`E[exp(θ D^+ h(X_1, m + x))]` is finite for all `x ∈ [-1, 1]` and `θ ∈ (0, 1)`, yet
`D^+ h(X_1, 0)` has infinite second moment and no exponential tail rate `(24)`–`(26)` holds at
`x = 1`. -/
theorem counterexample_remark_moment_one_sided :
    let w : ℕ → ℝ := fun n ↦
      if n = 0 then (3 / 5 : ℝ) else (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (n - 1)
    let pt : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) else (2 : ℝ) ^ (n - 1)
    let Q : Measure ℝ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (pt n)
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let h : ℝ → ℝ → ℝ := fun y t ↦ (1 / 2 : ℝ) * (t - y) ^ 2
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
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        Integrable (fun y ↦ Real.exp (θ * rightDeriv (h y) (0 + x))) Q) ∧
      ¬ Integrable (fun y ↦ |rightDeriv (h y) 0| ^ (2 : ℝ)) Q ∧
      ¬ ∃ β : ℝ, 0 < β ∧ ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, (1 : ℝ) < |smallestConvexMEstimator h 0 X k ω - 0|} ≤
          2 * Real.exp (-β * (n : ℝ)) := by
  intro w pt Q P X h
  have : IsProbabilityMeasure remQ := remQ_isProbabilityMeasure
  have : IsProbabilityMeasure Q := remQ_isProbabilityMeasure
  have hpi := iIndepFun_eval_infinitePi_ht remQ
  exact ⟨remQ_isProbabilityMeasure, sqHalf_measurable, sqHalf_convexOn,
    sqHalf_hasIntegrableOneSidedDerivs remQ_integrable_id,
    sqHalf_argminSet_eq_zero remQ_integrable_id remQ_integral_id,
    hpi.1, hpi.2.1, hpi.2.2,
    fun k hk ↦ Eventually.of_forall fun ω ↦
      ⟨(sqHalf_empirical_argmin remX hk ω).1, (sqHalf_empirical_argmin remX hk ω).2.1⟩,
    rem_mgf_integrable, rem_not_integrable_sq, rem_not_exp_rate⟩

end CounterexampleRemark22

end Papers.arxiv_2311_17623
