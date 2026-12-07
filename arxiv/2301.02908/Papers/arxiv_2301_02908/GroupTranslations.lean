module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2301_02908.Porosity

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Weighted Translation Operators on $L^p(G, \mu)$ and Non-$\sigma$-Porosity

This module formalizes Definition 3.2, Theorem 3.3, Example 3.4, Corollary 3.5, and
Theorem 3.6 from Section 3 of Ivković, Öztop, and Tabatabaie,
*Dynamical Properties and Some Classes of Non-porous Subsets of Lebesgue Spaces*
(`arXiv:2301.02908v1`).

## Main declarations

* `Papers.arxiv_2301_02908.leftTranslateFn`: pointwise left translation $(L_a f)(x) = f(a^{-1}x)$.
* `Papers.arxiv_2301_02908.leftTranslationLp`: bounded linear left translation operator
  $L_a : L^p(G, \mu) \to L^p(G, \mu)$ on a group $G$ with left-invariant measure $\mu$.
* `Papers.arxiv_2301_02908.not_isHypercyclic_leftTranslationLp`: $L_a$ is not hypercyclic on any
  nontrivial $L^p(G, \mu)$ because $\|L_a\| \le 1$ (line 350).
* `Papers.arxiv_2301_02908.weightedTranslationLp`: Definition 3.2, the weighted
  translation operator $T_{a, w, p}(f) = w \, L_a f$ on $L^p(G, \mu)$.
* `Papers.arxiv_2301_02908.iterWeightProduct`: the iterate weight product
  $\varphi_n = w \, L_a w \cdots L_{a^{n-1}} w$ (line 359), with power formula
  `coeFn_weightedTranslationLp_pow`.
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_weightedTranslationLp_sub_indicator`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_weightedTranslationLp_sub_indicator`: Theorem 3.3.
* `Papers.arxiv_2301_02908.example_3_4_disjoint`,
  `Papers.arxiv_2301_02908.example_3_4_exists_lower_bound`: Example 3.4 on $\mathbb{Z}$.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_weightedTranslationLp_singleton_count`:
  Corollary 3.5.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_eval_one_weightedTranslationLp`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclicVectors_weightedTranslationLp`:
  Theorem 3.6.

## Source correspondence

* `main.tex`:
  * Left translation $L_a$ and Definition 3.2 (lines 349–360)
  * Theorem 3.3 (lines 389–411)
  * Example 3.4 (lines 413–415)
  * Corollary 3.5 (lines 419–425)
  * Theorem 3.6 (lines 427–452)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02908

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Definition 3.2: Left Translation and Weighted Translation Operators -/

section WeightedTranslation

variable {G : Type*} [Group G]

/-- Pointwise left translation `(L_a f)(x) := f(a⁻¹ * x)` of a complex-valued function on a group
`G` by `a : G` (line 349). -/
@[expose] def leftTranslateFn (a : G) (f : G → ℂ) (x : G) : ℂ :=
  f (a⁻¹ * x)

/-- Defining formula for `leftTranslateFn`. -/
theorem leftTranslateFn_def (a : G) (f : G → ℂ) (x : G) :
    leftTranslateFn a f x = f (a⁻¹ * x) :=
  rfl

/-- Pointwise evaluation of `leftTranslateFn`. -/
@[simp, grind =]
theorem leftTranslateFn_apply (a : G) (f : G → ℂ) (x : G) :
    leftTranslateFn a f x = f (a⁻¹ * x) :=
  rfl

/-- Left translation by the identity element `1 : G` is the identity map. -/
@[simp]
theorem leftTranslateFn_one (f : G → ℂ) :
    leftTranslateFn (1 : G) f = f := by
  ext x
  simp [leftTranslateFn]

/-- Composition law `L_{a * b} f = L_a (L_b f)` for pointwise left translation. -/
theorem leftTranslateFn_mul (a b : G) (f : G → ℂ) :
    leftTranslateFn (a * b) f = leftTranslateFn a (leftTranslateFn b f) := by
  ext x
  simp [leftTranslateFn, mul_assoc]

/-- Pointwise weighted left translation `(T_{a, w} f)(x) := w(x) f(a⁻¹ * x)` from Definition 3.2. -/
@[expose] def weightedTranslateFn (a : G) (w : G → ℝ) (f : G → ℂ) (x : G) : ℂ :=
  (w x : ℂ) * f (a⁻¹ * x)

/-- Defining formula for `weightedTranslateFn`. -/
theorem weightedTranslateFn_def (a : G) (w : G → ℝ) (f : G → ℂ) (x : G) :
    weightedTranslateFn a w f x = (w x : ℂ) * f (a⁻¹ * x) :=
  rfl

/-- Pointwise evaluation of `weightedTranslateFn`. -/
@[simp, grind =]
theorem weightedTranslateFn_apply (a : G) (w : G → ℝ) (f : G → ℂ) (x : G) :
    weightedTranslateFn a w f x = (w x : ℂ) * f (a⁻¹ * x) :=
  rfl

/-- The iterate weight product `φ_n(x) := ∏_{k=0}^{n-1} w((a^k)⁻¹ * x)` from line 359:
`φ_n := w · L_a w · ... · L_{a^{n-1}} w`. -/
@[expose] def iterWeightProduct (a : G) (w : G → ℝ) (n : ℕ) (x : G) : ℝ :=
  ∏ k ∈ Finset.range n, w ((a ^ k)⁻¹ * x)

/-- Defining formula for `iterWeightProduct`. -/
theorem iterWeightProduct_def (a : G) (w : G → ℝ) (n : ℕ) (x : G) :
    iterWeightProduct a w n x = ∏ k ∈ Finset.range n, w ((a ^ k)⁻¹ * x) :=
  rfl

/-- At `n = 0`, `iterWeightProduct a w 0 x = 1`. -/
@[simp]
theorem iterWeightProduct_zero (a : G) (w : G → ℝ) (x : G) :
    iterWeightProduct a w 0 x = 1 := by
  simp [iterWeightProduct]

/-- At `n = 1`, `iterWeightProduct a w 1 x = w x`. -/
@[simp]
theorem iterWeightProduct_one (a : G) (w : G → ℝ) (x : G) :
    iterWeightProduct a w 1 x = w x := by
  simp [iterWeightProduct]

/-- One-step recursion `φ_{n+1}(x) = w(x) · φ_n(a⁻¹ * x)` for `iterWeightProduct`. -/
theorem iterWeightProduct_succ (a : G) (w : G → ℝ) (n : ℕ) (x : G) :
    iterWeightProduct a w (n + 1) x = w x * iterWeightProduct a w n (a⁻¹ * x) := by
  rw [iterWeightProduct_def, Finset.prod_range_succ', pow_zero, inv_one, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ', mul_inv_rev, mul_assoc]

/-- Positivity of `iterWeightProduct` when `w` is positive. -/
theorem iterWeightProduct_pos (a : G) {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (n : ℕ) (x : G) :
    0 < iterWeightProduct a w n x :=
  Finset.prod_pos fun k _ ↦ hw_pos ((a ^ k)⁻¹ * x)

/-- Evaluation of `iterWeightProduct a w n` at `a ^ n * x`:
`φ_n(a^n x) = ∏_{k=1}^n w(a^k x)` (lines 402–403). -/
theorem iterWeightProduct_pow_mul (a : G) (w : G → ℝ) (n : ℕ) (x : G) :
    iterWeightProduct a w n (a ^ n * x) = ∏ k ∈ Finset.Icc 1 n, w (a ^ k * x) := by
  rw [iterWeightProduct_def]
  refine Finset.prod_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ hk₁ k₂ hk₂ hEq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨n - m, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsplit : n = k + (n - k) := (Nat.add_sub_of_le hk.le).symm
    conv_lhs => rw [hsplit, pow_add, mul_assoc, inv_mul_cancel_left]

/-- Evaluation of `iterWeightProduct a w n` at `a ^ n`:
`φ_n(a^n) = ∏_{k=1}^n w(a^k)` (lines 447–448). -/
theorem iterWeightProduct_pow (a : G) (w : G → ℝ) (n : ℕ) :
    iterWeightProduct a w n (a ^ n) = ∏ k ∈ Finset.Icc 1 n, w (a ^ k) := by
  simpa using iterWeightProduct_pow_mul a w n 1

variable [MeasurableSpace G] [MeasurableMul G]

/-- The bounded linear left translation operator `L_a : L^p(G, μ) →L[ℂ] L^p(G, μ)` sending `f`
to `x ↦ f(a⁻¹ * x)` (line 349). -/
noncomputable def leftTranslationLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (a⁻¹ * ·) (measurePreserving_mul_left μ a⁻¹)).toContinuousLinearMap

/-- Almost-everywhere evaluation formula for `leftTranslationLp`. -/
theorem coeFn_leftTranslationLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) (f : Lp ℂ p μ) :
    leftTranslationLp p μ a f =ᵐ[μ] leftTranslateFn a f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

/-- `leftTranslationLp p μ a` is an isometry on `L^p(G, μ)`. -/
@[simp]
theorem norm_leftTranslationLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) (f : Lp ℂ p μ) :
    ‖leftTranslationLp p μ a f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

/-- The operator norm of `leftTranslationLp p μ a` is at most `1` (`‖L_a‖ ≤ 1`, line 350). -/
theorem norm_leftTranslationLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) :
    ‖leftTranslationLp p μ a‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

/-- Every iterate `L_a^n` preserves the `L^p` norm. -/
@[simp]
theorem norm_leftTranslationLp_pow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) (n : ℕ) (f : Lp ℂ p μ) :
    ‖(leftTranslationLp p μ a ^ n) f‖ = ‖f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change ‖leftTranslationLp p μ a ((leftTranslationLp p μ a ^ n) f)‖ = ‖f‖
    rw [norm_leftTranslationLp_apply, ih]

/-- Line 350: The left translation operator `L_a : L^p(G, μ) →L[ℂ] L^p(G, μ)` is not hypercyclic on
any nontrivial `L^p(G, μ)` because `‖L_a‖ ≤ 1`. -/
theorem not_isHypercyclic_leftTranslationLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] [Nontrivial (Lp ℂ p μ)] (a : G) :
    ¬ Dynamics.IsHypercyclic (leftTranslationLp p μ a) := by
  rw [← isHypercyclicSeq_pow_iff, isHypercyclicSeq_iff]
  rintro ⟨f, hf⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : Lp ℂ p μ)
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let y : Lp ℂ p μ := (((‖f‖ + 1) / ‖v‖ : ℝ) : ℂ) • v
  have hy_norm : ‖y‖ = ‖f‖ + 1 := by
    have hpos : 0 ≤ (‖f‖ + 1) / ‖v‖ :=
      div_nonneg (by positivity) (norm_nonneg v)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos,
      div_mul_cancel₀ _ hv_norm]
  have hmem : f ∈ nonHypercyclicVectors (fun n : ℕ ↦ leftTranslationLp p μ a ^ n) := by
    refine mem_nonHypercyclicVectors_of_dist_ge y zero_lt_one fun n ↦ ?_
    have h1 : ‖y‖ - ‖(leftTranslationLp p μ a ^ n) f‖ ≤
        ‖(leftTranslationLp p μ a ^ n) f - y‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le y ((leftTranslationLp p μ a ^ n) f)
    rw [norm_leftTranslationLp_pow_apply, hy_norm] at h1
    linarith
  exact hmem hf

/-- Pointwise weighted translation of `f : Lp ℂ p μ` by a bounded positive measurable weight
`w : G → ℝ` belongs to `ℒp ℂ p μ`. -/
theorem weightedTranslateFn_memLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) (w : G → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (f : Lp ℂ p μ) :
    MemLp (weightedTranslateFn a w f) p μ := by
  rcases hw_bdd with ⟨M, hM⟩
  have hL_coe : leftTranslationLp p μ a f =ᵐ[μ] fun x ↦ f (a⁻¹ * x) :=
    coeFn_leftTranslationLp p μ a f
  have hL_meas : AEStronglyMeasurable (fun x ↦ f (a⁻¹ * x)) μ :=
    (Lp.aestronglyMeasurable (leftTranslationLp p μ a f)).congr hL_coe
  have hw_c_meas : AEStronglyMeasurable (fun x ↦ (w x : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp hw_meas).aestronglyMeasurable
  refine MemLp.of_le_mul (c := M) (Lp.memLp (leftTranslationLp p μ a f))
    (hw_c_meas.mul hL_meas) ?_
  filter_upwards [hL_coe] with x hx
  rw [weightedTranslateFn_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hw_pos x).le, hx]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- **Definition 3.2**: Given a left-invariant measure `μ` on a group `G`,
`p ≥ 1`, an element `a : G`, and a bounded positive measurable weight `w : G → (0, ∞)`, the
*weighted translation operator* `T_{a, w, p} : L^p(G, μ) →L[ℂ] L^p(G, μ)` is defined by
`T_{a, w, p}(f) := w · L_a f`. -/
noncomputable def weightedTranslationLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) (w : G → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (weightedTranslateFn_memLp p μ a w hw_meas hw_pos hw_bdd f).toLp
          (weightedTranslateFn a w f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g,
          (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_add f g)] with x _ hx_shift
        dsimp only [weightedTranslateFn, Pi.add_apply]
        rw [Function.comp_apply, Function.comp_apply, Pi.add_apply] at hx_shift
        rw [hx_shift, mul_add]
      map_smul' := fun c f ↦ by
        dsimp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [
          (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_smul c f)] with x hx_shift
        dsimp only [weightedTranslateFn, Pi.smul_apply, smul_eq_mul]
        rw [Function.comp_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx_shift
        rw [hx_shift]
        ring }
    (max 0 hw_bdd.choose)
    (fun f ↦ by
      have hM : ∀ x : G, w x ≤ max 0 hw_bdd.choose :=
        fun x ↦ (hw_bdd.choose_spec x).trans (le_max_right 0 _)
      have hle : ‖(weightedTranslateFn_memLp p μ a w hw_meas hw_pos hw_bdd f).toLp
          (weightedTranslateFn a w f)‖ ≤
          max 0 hw_bdd.choose * ‖leftTranslationLp p μ a f‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [
          (weightedTranslateFn_memLp p μ a w hw_meas hw_pos hw_bdd f).coeFn_toLp,
          coeFn_leftTranslationLp p μ a f] with x hx1 hx2
        rw [hx1, weightedTranslateFn_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hw_pos x).le, hx2, leftTranslateFn_apply]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
      simpa [norm_leftTranslationLp_apply] using hle)

/-- Almost-everywhere evaluation formula for `weightedTranslationLp`:
`(T_{a, w, p} f)(x) = w(x) f(a⁻¹ * x)` for `μ`-a.e. `x : G`. -/
theorem coeFn_weightedTranslationLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) (w : G → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (f : Lp ℂ p μ) :
    weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd f =ᵐ[μ]
      fun x : G ↦ (w x : ℂ) * f (a⁻¹ * x) := by
  rw [weightedTranslationLp, LinearMap.mkContinuous_apply]
  exact (weightedTranslateFn_memLp p μ a w hw_meas hw_pos hw_bdd f).coeFn_toLp

/-- Almost-everywhere evaluation formula for the `n`-th power `T_{a, w, p}^n f`:
`(T_{a, w, p}^n f)(x) = φ_n(x) f((a^n)⁻¹ * x)` for `μ`-a.e. `x : G` (lines 359, 402, 443). -/
theorem coeFn_weightedTranslationLp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (a : G) (w : G → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (n : ℕ) (f : Lp ℂ p μ) :
    (weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ n) f =ᵐ[μ]
      fun x : G ↦ (iterWeightProduct a w n x : ℂ) * f ((a ^ n)⁻¹ * x) := by
  induction n with
  | zero =>
    filter_upwards with x
    simp
  | succ n ih =>
    rw [pow_succ']
    change weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd
      ((weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ n) f) =ᵐ[μ] _
    have hshift :=
      (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [
      coeFn_weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd
        ((weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ n) f),
      hshift] with x hx1 hx2
    rw [Function.comp_apply, Function.comp_apply] at hx2
    rw [hx1, hx2, iterWeightProduct_succ, Complex.ofReal_mul, pow_succ', mul_inv_rev,
      mul_assoc, mul_assoc]

end WeightedTranslation

/-! ### Discrete Groups with Left-Invariant Measure and Theorem 3.3 -/

section DiscreteGroupTranslations

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- On a discrete group `G` with left-invariant measure `μ`, every singleton `{x}` has the same
measure as `{1}`. -/
@[simp]
theorem measure_singleton_eq_one (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) :
    μ ({x} : Set G) = μ ({1} : Set G) := by
  have hpre : (fun h : G ↦ x⁻¹ * h) ⁻¹' ({1} : Set G) = ({x} : Set G) := by
    ext h
    simp [eq_comm]
  rw [← hpre, measure_preimage_mul]

/-- On a discrete group `G` with left-invariant measure `μ`, the measure of any finite set
`F : Finset G` is `F.card * μ {1}`. -/
theorem measure_coe_finset_eq (μ : Measure G) [μ.IsMulLeftInvariant] (F : Finset G) :
    μ (F : Set G) = F.card * μ ({1} : Set G) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hdisj : Disjoint ({x} : Set G) (s : Set G) :=
      Set.disjoint_singleton_left.mpr (by simpa using hxs)
    have hunion : (insert x s : Set G) = ({x} : Set G) ∪ (s : Set G) := by
      ext y
      simp
    rw [Finset.coe_insert, hunion,
      measure_union hdisj (isOpen_discrete (s : Set G)).measurableSet,
      measure_singleton_eq_one, ih, Finset.card_insert_of_notMem hxs]
    push_cast
    rw [add_mul, one_mul, add_comm]

/-- On a discrete group `G` with left-invariant measure `μ` satisfying `μ {1} ≠ ⊤`, every finite
subset `F : Finset G` has finite measure. -/
theorem measure_coe_finset_ne_top (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ_top : μ ({1} : Set G) ≠ ⊤) (F : Finset G) :
    μ (F : Set G) ≠ ⊤ := by
  rw [measure_coe_finset_eq]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top F.card) hμ_top

/-- On a discrete group `G` with left-invariant measure `μ` satisfying `1 ≤ μ {1}`, a property
holds `μ`-almost everywhere if and only if it holds for every `x : G`. -/
theorem ae_iff_forall_of_one_le_measure_singleton_one (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) {P : G → Prop} :
    (∀ᵐ x ∂μ, P x) ↔ ∀ x : G, P x := by
  refine ⟨fun h x ↦ ?_, Eventually.of_forall⟩
  by_contra hx
  have hsub : ({x} : Set G) ⊆ {y : G | ¬ P y} := by
    intro y hy
    rw [mem_singleton_iff.mp hy]
    exact hx
  have hle : μ ({x} : Set G) ≤ μ {y : G | ¬ P y} := measure_mono hsub
  rw [ae_iff.mp h, measure_singleton_eq_one] at hle
  exact not_lt_of_ge hle (zero_lt_one.trans_le hμ1)

/-- On a discrete group `G` with left-invariant measure `μ` satisfying `1 ≤ μ {1}`, any subset
`s : Set G` of finite measure `μ s ≠ ⊤` is finite. -/
theorem finite_of_measure_ne_top_of_discrete_leftInvariant (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) {s : Set G} (hs : μ s ≠ ⊤) :
    s.Finite := by
  by_contra hinf
  change s.Infinite at hinf
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hs
  obtain ⟨F, hFs, hcard⟩ := hinf.exists_subset_card_eq n
  have hle : (n : ℝ≥0∞) ≤ μ s := by
    calc
      (n : ℝ≥0∞) = (F.card : ℝ≥0∞) * 1 := by simp [hcard]
      _ ≤ (F.card : ℝ≥0∞) * μ ({1} : Set G) := by gcongr
      _ = μ (F : Set G) := (measure_coe_finset_eq μ F).symm
      _ ≤ μ s := measure_mono hFs
  exact not_lt_of_ge hle hn

/-- On a discrete group `G` with left-invariant measure `μ` satisfying `μ {1} ≠ ⊤`, `μ` is finite
on compact sets. -/
theorem isFiniteMeasureOnCompacts_of_discrete_leftInvariant (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ_top : μ ({1} : Set G) ≠ ⊤) :
    IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  have hfin : K.Finite := hK.finite_of_discrete
  rw [← hfin.coe_toFinset]
  exact (measure_coe_finset_ne_top μ hμ_top hfin.toFinset).lt_top

/-- On a discrete group `G` with left-invariant measure `μ` satisfying `1 ≤ μ {1}`, `μ` is inner
regular on sets of finite measure with respect to compact sets (since every finite-measure subset
of `G` is finite and hence compact). -/
theorem innerRegularCompactLTTop_of_discrete_leftInvariant (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) :
    μ.InnerRegularCompactLTTop := by
  refine ⟨fun s ⟨_, hs_top⟩ r hr ↦ ?_⟩
  have hfin : s.Finite := finite_of_measure_ne_top_of_discrete_leftInvariant μ hμ1 hs_top
  exact ⟨s, Subset.rfl, hfin.isCompact, hr⟩

/-- Pointwise evaluation bound `‖f x‖ ≤ ‖f‖` for every `f : Lp ℂ p μ` and `x : G` on a discrete
group `G` with left-invariant measure `μ` satisfying `1 ≤ μ {1}` (`1 ≤ p < ∞`, line 443). -/
theorem norm_eval_le_norm_lp (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : Lp ℂ p μ) (x : G) :
    ‖f x‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.norm_def]
  have hle_enn : ‖f x‖ₑ ^ p.toReal ≤ ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μ := by
    have h1 : (‖f x‖ₑ ^ p.toReal) * μ ({x} : Set G) =
        ∫⁻ y, ({x} : Set G).indicator (fun _ ↦ ‖f x‖ₑ ^ p.toReal) y ∂μ :=
      (lintegral_indicator_const (isOpen_discrete ({x} : Set G)).measurableSet _).symm
    have h2 : ∫⁻ y, ({x} : Set G).indicator (fun _ ↦ ‖f x‖ₑ ^ p.toReal) y ∂μ ≤
        ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μ := by
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ ({x} : Set G)
      · rw [Set.indicator_of_mem hy, mem_singleton_iff.mp hy]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    have h3 : 1 ≤ μ ({x} : Set G) := by
      rw [measure_singleton_eq_one]
      exact hμ1
    calc
      ‖f x‖ₑ ^ p.toReal = (‖f x‖ₑ ^ p.toReal) * 1 := (mul_one _).symm
      _ ≤ (‖f x‖ₑ ^ p.toReal) * μ ({x} : Set G) := by gcongr
      _ ≤ ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μ := h1.trans_le h2
  have hrpow := ENNReal.rpow_le_rpow hle_enn (one_div_nonneg.mpr hp_pos.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable f),
    ← ofReal_norm] at hrpow
  exact (ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top f)).mp hrpow

/-- The `L^p(G, μ)` indicator function `χ_F` of a finite subset `F : Finset G` on a discrete group
`G` with left-invariant measure `μ` satisfying `μ {1} ≠ ⊤`. -/
noncomputable def finsetIndicatorLp (p : ℝ≥0∞) (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ_top : μ ({1} : Set G) ≠ ⊤) (F : Finset G) : Lp ℂ p μ :=
  indicatorConstLp p (isOpen_discrete (F : Set G)).measurableSet
    (measure_coe_finset_ne_top μ hμ_top F) (1 : ℂ)

/-- Pointwise evaluation of `finsetIndicatorLp` on a discrete group `G` with `1 ≤ μ {1} < ⊤`. -/
theorem finsetIndicatorLp_apply (p : ℝ≥0∞) (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤) (F : Finset G) (x : G) :
    finsetIndicatorLp p μ hμ_top F x = (F : Set G).indicator (fun _ ↦ (1 : ℂ)) x := by
  have hae : ⇑(finsetIndicatorLp p μ hμ_top F) =ᵐ[μ] (F : Set G).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  exact (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp hae x

/-- Pointwise evaluation of `(weightedTranslationLp ^ n) f` on a discrete group `G` with
`1 ≤ μ {1}`. -/
theorem weightedTranslationLp_pow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure G)
    [μ.IsMulLeftInvariant] (hμ1 : 1 ≤ μ ({1} : Set G)) (a : G) (w : G → ℝ)
    (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (n : ℕ) (f : Lp ℂ p μ) (x : G) :
    ((weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ n) f) x =
      (iterWeightProduct a w n x : ℂ) * f ((a ^ n)⁻¹ * x) :=
  (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp
    (coeFn_weightedTranslationLp_pow p μ a w hw_meas hw_pos hw_bdd n f) x

/-- The finite-support lower-envelope subset
`{f ∈ L^p(G, μ) | ∀ t ∈ F, c ≤ ‖f t‖}` used in the proofs of Theorem 3.3 (line 400) and
Theorem 3.6 (line 437). -/
@[expose] def finsetLowerBoundLp (p : ℝ≥0∞) (μ : Measure G) (F : Finset G) (c : ℝ) :
    Set (Lp ℂ p μ) :=
  {f : Lp ℂ p μ | ∀ t ∈ F, c ≤ ‖f t‖}

private noncomputable def discretePhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma norm_discretePhase (z : ℂ) : ‖discretePhase z‖ = 1 := by
  dsimp only [discretePhase]
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

private lemma self_add_mul_discretePhase (z : ℂ) (δ : ℝ) :
    z + (δ : ℂ) * discretePhase z = ((‖z‖ + δ : ℝ) : ℂ) * discretePhase z := by
  dsimp only [discretePhase]
  split_ifs with hz
  · simp [hz]
  · have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    push_cast
    rw [add_mul, mul_div_cancel₀ z hne]

/-- Internal combined non-$\sigma$-$\lambda$-porosity and non-$\sigma$-porosity of
`finsetLowerBoundLp p μ F c₀`. -/
private theorem not_isSigmaPorous_and_lambda_finsetLowerBoundLp
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (F : Finset G) (c₀ : ℝ) :
    (∀ lam : ℝ, 0 < lam → ¬ IsSigmaLambdaPorous lam (finsetLowerBoundLp p μ F c₀)) ∧
      ¬ IsSigmaPorous (finsetLowerBoundLp p μ F c₀) := by
  let ℱ : Set (Set (Lp ℂ p μ)) := Set.range (finsetLowerBoundLp p μ F)
  let χ_F : Lp ℂ p μ := finsetIndicatorLp p μ hμ_top F
  have hne : ∀ A ∈ ℱ, A.Nonempty := by
    rintro _ ⟨c, rfl⟩
    let f₀ : Lp ℂ p μ := ((max c 0 : ℝ) : ℂ) • χ_F
    refine ⟨f₀, fun t ht ↦ ?_⟩
    have hsmul : f₀ t = ((max c 0 : ℝ) : ℂ) * χ_F t :=
      (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp (Lp.coeFn_smul _ χ_F) t
    rw [hsmul, finsetIndicatorLp_apply p μ hμ1 hμ_top F t,
      Set.indicator_of_mem (Finset.mem_coe.mpr ht), mul_one, Complex.norm_real,
      Real.norm_of_nonneg (le_max_right c 0)]
    exact le_max_left c 0
  have hcl : ∀ A ∈ ℱ, IsClosed A := by
    rintro _ ⟨c, rfl⟩
    have hcont : ∀ t : G, Continuous (fun f : Lp ℂ p μ ↦ ‖f t‖) := fun t ↦ by
      refine continuous_norm.comp (LipschitzWith.continuous (K := 1) ?_)
      intro f₁ f₂
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (f₁ - f₂) t = f₁ t - f₂ t :=
        (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp (Lp.coeFn_sub f₁ f₂) t
      rw [← hsub]
      exact norm_eval_le_norm_lp μ hμ1 hp (f₁ - f₂) t
    have hEq : finsetLowerBoundLp p μ F c = ⋂ t ∈ F, {f : Lp ℂ p μ | c ≤ ‖f t‖} := by
      ext f
      simp [finsetLowerBoundLp]
    rw [hEq]
    exact isClosed_biInter fun t _ ↦ isClosed_le continuous_const (hcont t)
  have hstep : ∀ lam' : ℝ, 0 < lam' → lam' ≤ 1 / 2 →
      ∀ A ∈ ℱ, ∀ f : Lp ℂ p μ, ∀ r > 0, (ball f r ∩ A).Nonempty →
        ∃ J ∈ ℱ, (J ∩ ball f r).Nonempty ∧ J ∩ ball f r ⊆ A ∩ ball f r ∧
          ∀ u ∈ J ∩ ball f r, ¬ IsLambdaPorousAt lam' (A ∩ ball f r) u := by
    rintro lam' hlam'0 _ _ ⟨c, rfl⟩ f r hr ⟨k, hk_ball, hk_mem⟩
    have hkf : ‖k - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hk_ball
    let δ : ℝ := (r - ‖k - f‖) / (2 * (‖χ_F‖ + 1))
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hkf) (by positivity)
    let d_fn : G → ℂ := (F : Set G).indicator (fun x ↦ (δ : ℂ) * discretePhase (k x))
    have hd_meas : AEStronglyMeasurable d_fn μ :=
      continuous_of_discreteTopology.measurable.aestronglyMeasurable
    have hd_le : ∀ x : G, ‖d_fn x‖ ≤ δ * ‖χ_F x‖ := fun x ↦ by
      rw [finsetIndicatorLp_apply p μ hμ1 hμ_top F x]
      by_cases hx : x ∈ (F : Set G)
      · simp [d_fn, hx, norm_discretePhase, Real.norm_of_nonneg hδ_pos.le]
      · simp [d_fn, hx]
    have hd_mem : MemLp d_fn p μ :=
      MemLp.of_le_mul (c := δ) (Lp.memLp χ_F) hd_meas (Eventually.of_forall hd_le)
    let d : Lp ℂ p μ := hd_mem.toLp d_fn
    have hd_norm : ‖d‖ ≤ δ * ‖χ_F‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hd_mem.coeFn_toLp] with x hx
      rw [hx]
      exact hd_le x
    let ξ : Lp ℂ p μ := k + d
    have hξ_ball : ξ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖ξ - f‖ ≤ ‖k - f‖ + ‖d‖ := by
        simpa [ξ, add_sub_right_comm] using norm_add_le (k - f) d
      have h2 : δ * ‖χ_F‖ < (r - ‖k - f‖) / 2 := by
        have hlt : ‖χ_F‖ < ‖χ_F‖ + 1 := lt_add_one ‖χ_F‖
        calc
          δ * ‖χ_F‖ < δ * (‖χ_F‖ + 1) := mul_lt_mul_of_pos_left hlt hδ_pos
          _ = (r - ‖k - f‖) / 2 := by
            dsimp only [δ]
            have hne : ‖χ_F‖ + 1 ≠ 0 := by positivity
            field_simp
      linarith
    have hξ_mem : ξ ∈ finsetLowerBoundLp p μ F (c + δ) := by
      intro t ht
      have hadd : ξ t = k t + d t :=
        (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp (Lp.coeFn_add k d) t
      have hd_t : d t = d_fn t :=
        (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp hd_mem.coeFn_toLp t
      rw [hadd, hd_t]
      dsimp only [d_fn]
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr ht), self_add_mul_discretePhase,
        norm_mul, Complex.norm_real, norm_discretePhase, mul_one,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)]
      linarith [hk_mem t ht]
    refine ⟨finsetLowerBoundLp p μ F (c + δ), ⟨c + δ, rfl⟩, ⟨ξ, hξ_mem, hξ_ball⟩,
      fun u ⟨hu_mem, hu_ball⟩ ↦ ⟨fun t ht ↦ by linarith [hu_mem t ht], hu_ball⟩,
      fun u ⟨hu_mem, hu_ball⟩ ↦ ?_⟩
    have huf : ‖u - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hu_ball
    let r' : ℝ := min δ (r - ‖u - f‖)
    have hr'_pos : 0 < r' := lt_min hδ_pos (sub_pos.mpr huf)
    refine not_isLambdaPorousAt_of_exists_pos ⟨r', hr'_pos, fun v hv_ball hvu ↦ ?_⟩
    have hvu_lt : ‖v - u‖ < r' := by simpa [dist_eq_norm] using mem_ball.mp hv_ball
    have hvu_lt_δ : ‖v - u‖ < δ := hvu_lt.trans_le (min_le_left _ _)
    have hvu_lt_r : ‖v - u‖ < r - ‖u - f‖ := hvu_lt.trans_le (min_le_right _ _)
    have hv_ball_f : v ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖v - f‖ ≤ ‖v - u‖ + ‖u - f‖ := by
        simpa [dist_eq_norm] using dist_triangle v u f
      linarith
    have hv_mem : v ∈ finsetLowerBoundLp p μ F c := by
      intro t ht
      have hsub : (v - u) t = v t - u t :=
        (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp (Lp.coeFn_sub v u) t
      have hpt : ‖v t - u t‖ ≤ ‖v - u‖ := by
        rw [← hsub]
        exact norm_eval_le_norm_lp μ hμ1 hp (v - u) t
      have htri : ‖u t‖ - ‖v t‖ ≤ ‖v t - u t‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le (u t) (v t)
      linarith [hu_mem t ht]
    have hrad_pos : 0 < lam' * dist u v :=
      mul_pos hlam'0 (dist_pos.mpr (Ne.symm hvu))
    exact ⟨v, mem_ball_self hrad_pos, hv_mem, hv_ball_f⟩
  exact not_isSigmaPorous_of_family_le_half hne hcl hstep ⟨c₀, rfl⟩

/-- By Theorem 2.3 / Corollary 2.5 (proved via the Zajíček–Bayart criterion Lemma 2.2), on a
discrete group `G` with left-invariant measure `μ` satisfying `1 ≤ μ {1} < ⊤`, for any finite set
`F : Finset G` and `c₀ : ℝ`, `finsetLowerBoundLp p μ F c₀` is not `σ`-`λ`-porous for any
`λ > 0`. -/
theorem not_isSigmaLambdaPorous_finsetLowerBoundLp
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (F : Finset G) (c₀ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (finsetLowerBoundLp p μ F c₀) :=
  (not_isSigmaPorous_and_lambda_finsetLowerBoundLp μ hμ1 hμ_top p hp F c₀).1 lam hlam

/-- By Theorem 2.3 / Corollary 2.5, on a discrete group `G` with left-invariant measure `μ`
satisfying `1 ≤ μ {1} < ⊤`, `finsetLowerBoundLp p μ F c₀` is not `σ`-porous. -/
theorem not_isSigmaPorous_finsetLowerBoundLp
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (F : Finset G) (c₀ : ℝ) :
    ¬ IsSigmaPorous (finsetLowerBoundLp p μ F c₀) :=
  (not_isSigmaPorous_and_lambda_finsetLowerBoundLp μ hμ1 hμ_top p hp F c₀).2

private lemma finsetLowerBoundLp_subset_weightedTranslationLp_sub_indicator
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (F : Finset G) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (hdisj : ∀ n ≥ N, Disjoint ((F : Set G).image (fun t ↦ a ^ (γ n) * t)) (F : Set G))
    (hprod : ∀ n ≥ N, ∀ t ∈ F, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t)) :
    finsetLowerBoundLp p μ F β⁻¹ ⊆
      {f : Lp ℂ p μ | ∀ n ≥ N, (μ (F : Set G)).toReal ^ (1 / p.toReal) ≤
        ‖(weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f -
          finsetIndicatorLp p μ hμ_top F‖} := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let χ_F : Lp ℂ p μ := finsetIndicatorLp p μ hμ_top F
  intro f hf n hn
  let u : Lp ℂ p μ := (weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f - χ_F
  have hu_sub : ∀ x : G,
      u x = ((weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f) x - χ_F x :=
    (ae_iff_forall_of_one_le_measure_singleton_one μ hμ1).mp (Lp.coeFn_sub _ _)
  let E : Set G := (F : Set G).image (fun t ↦ a ^ (γ n) * t)
  have hE_pre : (fun x : G ↦ (a ^ (γ n))⁻¹ * x) ⁻¹' (F : Set G) = E := by
    ext x
    simp only [mem_preimage, E, mem_image, Finset.mem_coe]
    constructor
    · intro hx
      exact ⟨(a ^ (γ n))⁻¹ * x, hx, mul_inv_cancel_left (a ^ (γ n)) x⟩
    · rintro ⟨t, ht, rfl⟩
      rwa [inv_mul_cancel_left]
  have hμE : μ E = μ (F : Set G) := by
    rw [← hE_pre, measure_preimage_mul]
  have hu_ge_one : ∀ x ∈ E, (1 : ℝ≥0∞) ≤ ‖u x‖ₑ ^ p.toReal := by
    rintro x ⟨t, ht, rfl⟩
    have hx_notMem_F : a ^ (γ n) * t ∉ (F : Set G) :=
      Disjoint.notMem_of_mem_left (hdisj n hn) ⟨t, ht, rfl⟩
    have hχ_zero : χ_F (a ^ (γ n) * t) = 0 := by
      rw [finsetIndicatorLp_apply p μ hμ1 hμ_top F, Set.indicator_of_notMem hx_notMem_F]
    have hu_val : u (a ^ (γ n) * t) =
        ((∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t) : ℝ) : ℂ) * f t := by
      rw [hu_sub, hχ_zero, sub_zero,
        weightedTranslationLp_pow_apply p μ hμ1 a w hw_meas hw_pos hw_bdd (γ n) f,
        iterWeightProduct_pow_mul, inv_mul_cancel_left]
    have hprod_t : β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t) :=
      hprod n hn t (Finset.mem_coe.mp ht)
    have hft : β⁻¹ ≤ ‖f t‖ := hf t (Finset.mem_coe.mp ht)
    have hnorm_ge : 1 ≤ ‖u (a ^ (γ n) * t)‖ := by
      rw [hu_val, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hβ.le.trans hprod_t)]
      calc
        (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ.ne').symm
        _ ≤ (∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t)) * ‖f t‖ :=
          mul_le_mul hprod_t hft (inv_nonneg.mpr hβ.le) (hβ.le.trans hprod_t)
    have henorm_ge : (1 : ℝ≥0∞) ≤ ‖u (a ^ (γ n) * t)‖ₑ := by
      rw [← ofReal_norm, ENNReal.one_le_ofReal]
      exact hnorm_ge
    calc
      (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p.toReal := (ENNReal.one_rpow p.toReal).symm
      _ ≤ ‖u (a ^ (γ n) * t)‖ₑ ^ p.toReal := ENNReal.rpow_le_rpow henorm_ge hp_pos.le
  have hlintegral : μ (F : Set G) ≤ ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ := by
    calc
      μ (F : Set G) = 1 * μ E := by rw [one_mul, hμE]
      _ = ∫⁻ x, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_indicator_const (isOpen_discrete E).measurableSet (1 : ℝ≥0∞)).symm
      _ ≤ ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE]
          exact hu_ge_one x hxE
        · rw [Set.indicator_of_notMem hxE]
          exact zero_le
  have hrpow := ENNReal.rpow_le_rpow hlintegral (one_div_nonneg.mpr hp_pos.le)
  rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable u)] at hrpow
  have htoReal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hrpow
  rwa [← ENNReal.toReal_rpow, ← Lp.norm_def] at htoReal

/-- **Theorem 3.3** ($\sigma$-$\lambda$-porosity form, lines 389–411): Let $1 \le p < \infty$, $G$
be a discrete group with left-invariant measure $\mu$ satisfying $1 \le \mu(\{1\}) < \infty$,
$a \in G$, $(\gamma_n)$ be a sequence of non-negative integers, and $w : G \to (0, \infty)$ be a
bounded weight such that for some finite nonempty set $F \subseteq G$, threshold $N \in \mathbb{N}$,
and $\beta > 0$ we have $a^{\gamma_n} F \cap F = \varnothing$ for all $n \ge N$ and
$\prod_{k=1}^{\gamma_n} w(a^k t) \ge \beta$ for all $n \ge N$ and $t \in F$. Then the set
$\Lambda := \{f \in L^p(G, \mu) : \|T_{a, w, p}^{\gamma_n} f - \chi_F\|_p \ge \mu(F)^{1/p}
\text{ for all } n \ge N\}$ is not $\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_weightedTranslationLp_sub_indicator
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (F : Finset G) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (hdisj : ∀ n ≥ N, Disjoint ((F : Set G).image (fun t ↦ a ^ (γ n) * t)) (F : Set G))
    (hprod : ∀ n ≥ N, ∀ t ∈ F, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      {f : Lp ℂ p μ | ∀ n ≥ N, (μ (F : Set G)).toReal ^ (1 / p.toReal) ≤
        ‖(weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f -
          finsetIndicatorLp p μ hμ_top F‖} :=
  not_isSigmaLambdaPorous_of_subset
    (finsetLowerBoundLp_subset_weightedTranslationLp_sub_indicator μ hμ1 hμ_top p hp a γ w
      hw_meas hw_pos hw_bdd F N hβ hdisj hprod)
    (not_isSigmaLambdaPorous_finsetLowerBoundLp μ hμ1 hμ_top p hp F β⁻¹ hlam)

/-- **Theorem 3.3** (non-$\sigma$-porosity form, lines 389–411): Under the hypotheses of
Theorem 3.3, the set
$\Lambda := \{f \in L^p(G, \mu) : \|T_{a, w, p}^{\gamma_n} f - \chi_F\|_p \ge \mu(F)^{1/p}
\text{ for all } n \ge N\}$ is not $\sigma$-porous in $L^p(G, \mu)$. -/
theorem not_isSigmaPorous_weightedTranslationLp_sub_indicator
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (F : Finset G) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (hdisj : ∀ n ≥ N, Disjoint ((F : Set G).image (fun t ↦ a ^ (γ n) * t)) (F : Set G))
    (hprod : ∀ n ≥ N, ∀ t ∈ F, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t)) :
    ¬ IsSigmaPorous
      {f : Lp ℂ p μ | ∀ n ≥ N, (μ (F : Set G)).toReal ^ (1 / p.toReal) ≤
        ‖(weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f -
          finsetIndicatorLp p μ hμ_top F‖} :=
  not_isSigmaPorous_of_subset
    (finsetLowerBoundLp_subset_weightedTranslationLp_sub_indicator μ hμ1 hμ_top p hp a γ w
      hw_meas hw_pos hw_bdd F N hβ hdisj hprod)
    (not_isSigmaPorous_finsetLowerBoundLp μ hμ1 hμ_top p hp F β⁻¹)

end DiscreteGroupTranslations

/-! ### Example 3.4: Weighted Translations on $\mathbb{Z}$ -/

section Example34

/-- **Example 3.4** (disjointness verification, lines 413–415): For any finite nonempty subset
$F \subseteq \mathbb{Z}$, putting $N := \max \{|j| : j \in F\}$, for every $n \ge 2 N + 1$ the
translate $(n + F)$ is disjoint from $F$. -/
theorem example_3_4_disjoint (F : Finset ℤ) (hF : F.Nonempty) :
    ∀ n ≥ 2 * F.sup' hF Int.natAbs + 1,
      Disjoint ((F : Set ℤ).image (fun t : ℤ ↦ (n : ℤ) + t)) (F : Set ℤ) := by
  let N : ℕ := F.sup' hF Int.natAbs
  intro n hn
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ hxF
  rw [Finset.mem_coe] at ht hxF
  have ht_abs : t.natAbs ≤ N := Finset.le_sup' Int.natAbs ht
  have hx_abs : ((n : ℤ) + t).natAbs ≤ N := Finset.le_sup' Int.natAbs hxF
  omega

/-- **Example 3.4** (positive product lower bound, lines 413–415): For any finite nonempty subset
$F \subseteq \mathbb{Z}$ with $N := \max \{|j| : j \in F\}$ and any weight
$w : \mathbb{Z} \to (0, \infty)$ satisfying $w_m \ge 1$ for all $m \ge N$, there exists $\beta > 0$
such that $\prod_{k=1}^n w_{k + t} \ge \beta$ for all $n \ge 2 N + 1$ and $t \in F$. -/
theorem example_3_4_exists_lower_bound (F : Finset ℤ) (hF : F.Nonempty)
    {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m)
    (hw_ge_one : ∀ m : ℤ, ((F.sup' hF Int.natAbs : ℕ) : ℤ) ≤ m → 1 ≤ w m) :
    ∃ β > 0, ∀ n ≥ 2 * F.sup' hF Int.natAbs + 1, ∀ t ∈ F,
      β ≤ ∏ k ∈ Finset.Icc 1 n, w ((k : ℤ) + t) := by
  let N : ℕ := F.sup' hF Int.natAbs
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let w₀ : ℝ := min 1 (S.inf' hS_ne w)
  have hw₀_pos : 0 < w₀ := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    exact fun m _ ↦ hw_pos m
  have hw₀_le_one : w₀ ≤ 1 := min_le_left 1 _
  refine ⟨w₀ ^ (2 * N), pow_pos hw₀_pos (2 * N), fun n hn t ht ↦ ?_⟩
  have ht_abs : t.natAbs ≤ N := Finset.le_sup' Int.natAbs ht
  have hterm_ge : ∀ k ∈ Finset.Icc 1 n,
      (if k ∈ Finset.Icc 1 (2 * N) then w₀ else 1) ≤ w ((k : ℤ) + t) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    split_ifs with hk2
    · by_cases hge : (N : ℤ) ≤ (k : ℤ) + t
      · exact hw₀_le_one.trans (hw_ge_one ((k : ℤ) + t) hge)
      · have hmemS : (k : ℤ) + t ∈ S := by
          rw [Finset.mem_Icc]
          omega
        exact (min_le_right 1 _).trans (Finset.inf'_le w hmemS)
    · rw [Finset.mem_Icc] at hk2
      have hge : (N : ℤ) ≤ (k : ℤ) + t := by omega
      exact hw_ge_one ((k : ℤ) + t) hge
  have hprod_ite : (∏ k ∈ Finset.Icc 1 n, (if k ∈ Finset.Icc 1 (2 * N) then w₀ else 1)) =
      w₀ ^ (2 * N) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr
      (Finset.Icc_subset_Icc_right (by omega)), Finset.prod_const, Nat.card_Icc]
    simp
  rw [← hprod_ite]
  gcongr with k hk
  exact hterm_ge k hk

end Example34

/-! ### Corollary 3.5 and Theorem 3.6 -/

section Corollary35AndTheorem36

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- On any group `G` with measurable multiplication, counting measure `Measure.count` is
left-invariant. -/
theorem isMulLeftInvariant_count : (Measure.count : Measure G).IsMulLeftInvariant := by
  rw [← forall_measure_preimage_mul_iff]
  intro g A hA
  rw [Measure.count_apply (hA.preimage (measurable_const_mul g)), Measure.count_apply hA]
  have hpre : (fun h : G ↦ g * h) ⁻¹' A = (fun h : G ↦ g⁻¹ * h) '' A := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · intro hx
      exact ⟨g * x, hx, inv_mul_cancel_left g x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [mul_inv_cancel_left]
  rw [hpre, (mul_right_injective g⁻¹).encard_image]

local instance instIsMulLeftInvariantCount : (Measure.count : Measure G).IsMulLeftInvariant :=
  isMulLeftInvariant_count

private lemma finsetLowerBoundLp_subset_singleton_count
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a : G} (ha : ¬ IsOfFinOrder a)
    (γ : ℕ → ℕ) (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (t : G) {β : ℝ} (hβ : 0 < β)
    (hprod : ∀ n : ℕ, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t)) :
    finsetLowerBoundLp p (Measure.count : Measure G) {t} (max 2 β⁻¹) ⊆
      {f : Lp ℂ p (Measure.count : Measure G) | ∀ n : ℕ,
        1 ≤ ‖(weightedTranslationLp p (Measure.count : Measure G) a w hw_meas hw_pos hw_bdd ^
          (γ n)) f - finsetIndicatorLp p (Measure.count : Measure G) (by simp) {t}‖} := by
  have hμ1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure G) {1} := by simp
  have hμ_top : (Measure.count : Measure G) {1} ≠ ⊤ := by simp
  let χ_t : Lp ℂ p (Measure.count : Measure G) :=
    finsetIndicatorLp p (Measure.count : Measure G) hμ_top {t}
  intro f hf n
  have hft_max : max 2 β⁻¹ ≤ ‖f t‖ := hf t (Finset.mem_singleton_self t)
  let u : Lp ℂ p (Measure.count : Measure G) :=
    (weightedTranslationLp p (Measure.count : Measure G) a w hw_meas hw_pos hw_bdd ^ (γ n)) f - χ_t
  have hu_sub : ∀ x : G,
      u x = ((weightedTranslationLp p (Measure.count : Measure G) a w hw_meas hw_pos hw_bdd ^
        (γ n)) f) x - χ_t x :=
    (ae_iff_forall_of_one_le_measure_singleton_one (Measure.count : Measure G) hμ1).mp
      (Lp.coeFn_sub _ _)
  by_cases hγ0 : γ n = 0
  · have hpt : ‖u t‖ ≤ ‖u‖ :=
      norm_eval_le_norm_lp (Measure.count : Measure G) hμ1 hp u t
    have hut : u t = f t - 1 := by
      rw [hu_sub t, hγ0, pow_zero, one_apply_eq_self,
        finsetIndicatorLp_apply p (Measure.count : Measure G) hμ1 hμ_top {t} t,
        Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_singleton_self t))]
    have htri : ‖f t‖ - 1 ≤ ‖f t - 1‖ := by
      simpa using norm_sub_norm_le (f t) (1 : ℂ)
    have hge2 : 2 ≤ ‖f t‖ := (le_max_left 2 β⁻¹).trans hft_max
    rw [hut] at hpt
    linarith
  · have hγ_pos : 0 < γ n := Nat.pos_of_ne_zero hγ0
    have hne : a ^ (γ n) * t ≠ t := by
      intro hEq
      have hpow : a ^ (γ n) = 1 := mul_right_cancel (hEq.trans (one_mul t).symm)
      exact ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨γ n, hγ_pos, hpow⟩)
    have hpt : ‖u (a ^ (γ n) * t)‖ ≤ ‖u‖ :=
      norm_eval_le_norm_lp (Measure.count : Measure G) hμ1 hp u (a ^ (γ n) * t)
    have hχ_zero : χ_t (a ^ (γ n) * t) = 0 := by
      rw [finsetIndicatorLp_apply p (Measure.count : Measure G) hμ1 hμ_top {t},
        Set.indicator_of_notMem (by simpa using hne)]
    have hu_val : u (a ^ (γ n) * t) =
        ((∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t) : ℝ) : ℂ) * f t := by
      rw [hu_sub, hχ_zero, sub_zero,
        weightedTranslationLp_pow_apply p (Measure.count : Measure G) hμ1 a w hw_meas hw_pos
          hw_bdd (γ n) f,
        iterWeightProduct_pow_mul, inv_mul_cancel_left]
    have hprod_t : β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t) := hprod n
    have hft : β⁻¹ ≤ ‖f t‖ := (le_max_right 2 β⁻¹).trans hft_max
    have hnorm_ge : 1 ≤ ‖u (a ^ (γ n) * t)‖ := by
      rw [hu_val, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ.le.trans hprod_t)]
      calc
        (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ.ne').symm
        _ ≤ (∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t)) * ‖f t‖ :=
          mul_le_mul hprod_t hft (inv_nonneg.mpr hβ.le) (hβ.le.trans hprod_t)
    exact hnorm_ge.trans hpt

/-- **Corollary 3.5** ($\sigma$-$\lambda$-porosity form, lines 419–425): Let $1 \le p < \infty$,
$G$ be a discrete group with counting measure, $a \in G$ be an element of infinite order,
$(\gamma_n)$ be a sequence of non-negative integers, and $w : G \to (0, \infty)$ be
a bounded weight such that for some $t \in G$ and $\beta > 0$ we have
$\prod_{k=1}^{\gamma_n} w(a^k t) \ge \beta$ for all $n \in \mathbb{N}$. Then
$\{f \in L^p(G, \text{count}) : \|T_{a, w, p}^{\gamma_n} f - \chi_{\{t\}}\|_p \ge 1
\text{ for all } n \in \mathbb{N}\}$ is not $\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_weightedTranslationLp_singleton_count
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a : G} (ha : ¬ IsOfFinOrder a)
    (γ : ℕ → ℕ) (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (t : G) {β : ℝ} (hβ : 0 < β)
    (hprod : ∀ n : ℕ, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      {f : Lp ℂ p (Measure.count : Measure G) | ∀ n : ℕ,
        1 ≤ ‖(weightedTranslationLp p (Measure.count : Measure G) a w hw_meas hw_pos hw_bdd ^
          (γ n)) f - finsetIndicatorLp p (Measure.count : Measure G) (by simp) {t}‖} :=
  not_isSigmaLambdaPorous_of_subset
    (finsetLowerBoundLp_subset_singleton_count p hp ha γ w hw_meas hw_pos hw_bdd t hβ hprod)
    (not_isSigmaLambdaPorous_finsetLowerBoundLp (Measure.count : Measure G) (by simp) (by simp)
      p hp {t} (max 2 β⁻¹) hlam)

/-- **Corollary 3.5** (non-$\sigma$-porosity form, lines 419–425): Under the hypotheses of
Corollary 3.5, the set
$\{f \in L^p(G, \text{count}) : \|T_{a, w, p}^{\gamma_n} f - \chi_{\{t\}}\|_p \ge 1
\text{ for all } n \in \mathbb{N}\}$ is not $\sigma$-porous in $L^p(G, \text{count})$. -/
theorem not_isSigmaPorous_weightedTranslationLp_singleton_count
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a : G} (ha : ¬ IsOfFinOrder a)
    (γ : ℕ → ℕ) (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (t : G) {β : ℝ} (hβ : 0 < β)
    (hprod : ∀ n : ℕ, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k * t)) :
    ¬ IsSigmaPorous
      {f : Lp ℂ p (Measure.count : Measure G) | ∀ n : ℕ,
        1 ≤ ‖(weightedTranslationLp p (Measure.count : Measure G) a w hw_meas hw_pos hw_bdd ^
          (γ n)) f - finsetIndicatorLp p (Measure.count : Measure G) (by simp) {t}‖} :=
  not_isSigmaPorous_of_subset
    (finsetLowerBoundLp_subset_singleton_count p hp ha γ w hw_meas hw_pos hw_bdd t hβ hprod)
    (not_isSigmaPorous_finsetLowerBoundLp (Measure.count : Measure G) (by simp) (by simp)
      p hp {t} (max 2 β⁻¹))

/-- **Theorem 3.6(a)** ($\sigma$-$\lambda$-porosity form, lines 427–441): On a discrete group $G$
with left-invariant measure $\mu$ satisfying $1 \le \mu(\{1\}) < \infty$, for $1 \le p < \infty$
and $\beta > 0$, the set $\Gamma := \{f \in L^p(G, \mu) : |f(1)| \, \beta \ge 1\}$ is not
$\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_eval_one_weightedTranslationLp
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {β : ℝ} (hβ : 0 < β)
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam {f : Lp ℂ p μ | 1 ≤ ‖f (1 : G)‖ * β} := by
  refine not_isSigmaLambdaPorous_of_subset ?_
    (not_isSigmaLambdaPorous_finsetLowerBoundLp μ hμ1 hμ_top p hp ({1} : Finset G) β⁻¹ hlam)
  intro f hf
  have hf1 : β⁻¹ ≤ ‖f (1 : G)‖ := hf 1 (Finset.mem_singleton_self 1)
  calc
    (1 : ℝ) = β⁻¹ * β := (inv_mul_cancel₀ hβ.ne').symm
    _ ≤ ‖f (1 : G)‖ * β := mul_le_mul_of_nonneg_right hf1 hβ.le

/-- **Theorem 3.6(a)** (non-$\sigma$-porosity form, lines 427–441): The set
$\Gamma := \{f \in L^p(G, \mu) : |f(1)| \, \beta \ge 1\}$ is not $\sigma$-porous in
$L^p(G, \mu)$. -/
theorem not_isSigmaPorous_eval_one_weightedTranslationLp
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {β : ℝ} (hβ : 0 < β) :
    ¬ IsSigmaPorous {f : Lp ℂ p μ | 1 ≤ ‖f (1 : G)‖ * β} := by
  refine not_isSigmaPorous_of_subset ?_
    (not_isSigmaPorous_finsetLowerBoundLp μ hμ1 hμ_top p hp ({1} : Finset G) β⁻¹)
  intro f hf
  have hf1 : β⁻¹ ≤ ‖f (1 : G)‖ := hf 1 (Finset.mem_singleton_self 1)
  calc
    (1 : ℝ) = β⁻¹ * β := (inv_mul_cancel₀ hβ.ne').symm
    _ ≤ ‖f (1 : G)‖ * β := mul_le_mul_of_nonneg_right hf1 hβ.le

/-- **Theorem 3.6** orbit lower bound (lines 442–450): If $1 \le \mu(\{1\})$,
$\prod_{k=1}^{\gamma_n} w(a^k) \ge \beta > 0$ for all $n \in \mathbb{N}$, and
$|f(1)| \, \beta \ge 1$, then $\|T_{a, w, p}^{\gamma_n} f\|_p \ge 1$ for every
$n \in \mathbb{N}$. -/
theorem one_le_norm_weightedTranslationLp_pow_of_eval_one
    (μ : Measure G) [μ.IsMulLeftInvariant] (hμ1 : 1 ≤ μ ({1} : Set G))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) {β : ℝ} (hβ : 0 < β)
    (hprod : ∀ n : ℕ, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k))
    {f : Lp ℂ p μ} (hf : 1 ≤ ‖f (1 : G)‖ * β) (n : ℕ) :
    1 ≤ ‖(weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f‖ := by
  let u : Lp ℂ p μ := (weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f
  have hpt : ‖u (a ^ (γ n))‖ ≤ ‖u‖ := norm_eval_le_norm_lp μ hμ1 hp u (a ^ (γ n))
  have hval : u (a ^ (γ n)) =
      ((∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) : ℝ) : ℂ) * f (1 : G) := by
    dsimp only [u]
    rw [weightedTranslationLp_pow_apply p μ hμ1 a w hw_meas hw_pos hw_bdd (γ n) f (a ^ (γ n)),
      iterWeightProduct_pow, inv_mul_cancel]
  have hprod_n : β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) := hprod n
  rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ.le.trans hprod_n)] at hpt
  have hge : 1 ≤ (∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k)) * ‖f (1 : G)‖ := by
    calc
      (1 : ℝ) ≤ ‖f (1 : G)‖ * β := hf
      _ = β * ‖f (1 : G)‖ := mul_comm _ _
      _ ≤ (∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k)) * ‖f (1 : G)‖ :=
        mul_le_mul_of_nonneg_right hprod_n (norm_nonneg _)
  exact hge.trans hpt

/-- **Theorem 3.6(b)** ($\sigma$-$\lambda$-porosity form, lines 432–452): Under the hypotheses of
Theorem 3.6, the set of all non-hypercyclic vectors of the sequence
$(T_{a, w, p}^{\gamma_n})_{n \in \mathbb{N}}$ is not $\sigma$-$\lambda$-porous in $L^p(G, \mu)$
for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_nonHypercyclicVectors_weightedTranslationLp
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) {β : ℝ} (hβ : 0 < β)
    (hprod : ∀ n : ℕ, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      (nonHypercyclicVectors
        (fun n : ℕ ↦ weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n))) := by
  refine not_isSigmaLambdaPorous_of_subset ?_
    (not_isSigmaLambdaPorous_eval_one_weightedTranslationLp μ hμ1 hμ_top p hp hβ hlam)
  intro f hf
  refine mem_nonHypercyclicVectors_of_norm_ge zero_lt_one fun n ↦ ?_
  exact one_le_norm_weightedTranslationLp_pow_of_eval_one μ hμ1 p hp a γ w hw_meas hw_pos hw_bdd
    hβ hprod hf n

/-- **Theorem 3.6(b)** (non-$\sigma$-porosity form, lines 432–452): Under the hypotheses of
Theorem 3.6, the set of all non-hypercyclic vectors of the sequence
$(T_{a, w, p}^{\gamma_n})_{n \in \mathbb{N}}$ is not $\sigma$-porous in $L^p(G, \mu)$. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_weightedTranslationLp
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ1 : 1 ≤ μ ({1} : Set G)) (hμ_top : μ ({1} : Set G) ≠ ⊤)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) {β : ℝ} (hβ : 0 < β)
    (hprod : ∀ n : ℕ, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k)) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors
        (fun n : ℕ ↦ weightedTranslationLp p μ a w hw_meas hw_pos hw_bdd ^ (γ n))) := by
  refine not_isSigmaPorous_of_subset ?_
    (not_isSigmaPorous_eval_one_weightedTranslationLp μ hμ1 hμ_top p hp hβ)
  intro f hf
  refine mem_nonHypercyclicVectors_of_norm_ge zero_lt_one fun n ↦ ?_
  exact one_le_norm_weightedTranslationLp_pow_of_eval_one μ hμ1 p hp a γ w hw_meas hw_pos hw_bdd
    hβ hprod hf n

end Corollary35AndTheorem36

end Papers.arxiv_2301_02908
