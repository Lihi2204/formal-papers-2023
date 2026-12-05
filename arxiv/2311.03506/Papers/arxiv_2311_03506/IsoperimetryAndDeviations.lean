module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2311_03506.CauchyPoincare

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2311_03506.GammaBounds
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# `L¹` Poincaré Inequalities, Outer Perimeter, and Gaussian Mollification for Cauchy Measures

This module formalizes Section 8 of Bobkov and Volzone (`arXiv:2311.03506`):

* `poincare_cauchy_abs` and `poincare_cauchy_abs_le_sqrt` (**Corollary 8.1**,
  Eqs. `\eqref{PoincareCauchyineqp=1}`, `\eqref{PoincareCauchyineqp=1partform}`,
  `\eqref{Cauchyp=1}`): `L¹` Poincaré-type inequalities for Cauchy measures;
* `outerPerimeter` and `outerPerimeter_coarea_le` (**Section 8**, Eq. `\eqref{perimeter}`):
  the outer Minkowski content `ν⁺(A)` and its coarea inequality;
* `isoperimetric_productMeasure_eq` (**Lemma 8.3**): product-measure perimeter identity;
* `gaussianMollify`, `contDiff_one_gaussianMollify`, and `norm_gradient_gaussianMollify_le`:
  smooth Gaussian mollification and gradient bounds for Lipschitz functions on `ℝⁿ`.

## Main declarations

* `Papers.arxiv_2311_03506.poincare_cauchy_abs`
* `Papers.arxiv_2311_03506.poincare_cauchy_abs_le_sqrt`
* `Papers.arxiv_2311_03506.outerPerimeter`
* `Papers.arxiv_2311_03506.outerPerimeter_coarea_le`
* `Papers.arxiv_2311_03506.isoperimetric_productMeasure_eq`
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03506

/-! ### `L¹` Poincaré-type inequalities for Cauchy measures (Corollary 8.1) -/

/-- **Corollary 8.1 (`\label{PoincareCauchyp=1}`, Eq. `\eqref{PoincareCauchyineqp=1}`)**:
For `n ≥ 1`, `α > n + 1 / 2`, and `β = α - (n + 1) / 2`, every `C¹` function `f : ℝⁿ → ℝ`
with `∫ ‖∇f‖ d𝔪_{n,β} < ∞` satisfies `|f(x) - f(y)| ∈ L¹(𝔪_{2n,α})` and
`∬ |f(x) - f(y)| d𝔪_{2n,α}(x, y) ≤ (√π / 2) (Γ(α - n - 1/2) / Γ(α - n)) ∫ ‖∇f(x)‖ d𝔪_{n,β}(x)`. -/
theorem poincare_cauchy_abs {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 / 2 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f x‖) (cauchyMeasure n (α - ((n : ℝ) + 1) / 2))) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) (cauchyProdMeasure n α) ∧
      ∫ q, |f q.1 - f q.2| ∂(cauchyProdMeasure n α) ≤
        (Real.sqrt Real.pi / 2) *
          (Real.Gamma (α - (n : ℝ) - 1 / 2) / Real.Gamma (α - (n : ℝ))) *
            ∫ x, ‖gradient f x‖ ∂(cauchyMeasure n (α - ((n : ℝ) + 1) / 2)) := by
  obtain ⟨hint_lhs, h1⟩ := poincare_cauchy hn (p := 1) hα le_rfl (by linarith) hf
    (by simpa using hint_rhs)
  simp only [Real.rpow_one] at hint_lhs h1
  refine ⟨hint_lhs, h1.trans (le_of_eq ?_)⟩
  congr 1
  rw [cauchyPoincareConst_def]
  have h11 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h11, Real.Gamma_one, one_mul]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsqrt_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc
    1 / Real.sqrt Real.pi * (Real.Gamma (α - ↑n - 1 / 2) / Real.Gamma (α - ↑n)) *
        (Real.pi / 2)
      = ((Real.sqrt Real.pi * Real.sqrt Real.pi) / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma (α - ↑n - 1 / 2) / Real.Gamma (α - ↑n)) := by
        rw [hsqrt_sq]; ring
    _ = Real.sqrt Real.pi / 2 * (Real.Gamma (α - ↑n - 1 / 2) / Real.Gamma (α - ↑n)) := by
        field_simp [hsqrt]

/-- **Corollary 8.1 (`\label{PoincareCauchyp=1}`, Eqs. `\eqref{PoincareCauchyineqp=1partform}`,
`\eqref{Cauchyp=1}`)**: For `n ≥ 1`, `α ≥ n + 1`, and `β = α - (n + 1) / 2`, every `C¹` function
`f : ℝⁿ → ℝ` with `∫ ‖∇f‖ d𝔪_{n,β} < ∞` satisfies `|f(x) - f(y)| ∈ L¹(𝔪_{2n,α})` and
`∬ |f(x) - f(y)| d𝔪_{2n,α}(x, y) ≤ (√π / √(α - n)) ∫ ‖∇f(x)‖ d𝔪_{n,β}(x)`. -/
theorem poincare_cauchy_abs_le_sqrt {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 ≤ α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f x‖) (cauchyMeasure n (α - ((n : ℝ) + 1) / 2))) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) (cauchyProdMeasure n α) ∧
      ∫ q, |f q.1 - f q.2| ∂(cauchyProdMeasure n α) ≤
        (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) *
          ∫ x, ‖gradient f x‖ ∂(cauchyMeasure n (α - ((n : ℝ) + 1) / 2)) := by
  obtain ⟨hint_lhs, h1⟩ := poincare_cauchy_abs hn (by linarith) hf hint_rhs
  refine ⟨hint_lhs, h1.trans ?_⟩
  have hw := wendel_gamma_sub_half_le (x := α - (n : ℝ)) (by linarith)
  have hαn_pos : 0 < α - (n : ℝ) := by linarith
  have hgam_pos : 0 < Real.Gamma (α - (n : ℝ)) := Real.Gamma_pos_of_pos hαn_pos
  have hratio : Real.Gamma (α - (n : ℝ) - 1 / 2) / Real.Gamma (α - (n : ℝ)) ≤
      2 / Real.sqrt (α - (n : ℝ)) :=
    (div_le_iff₀ hgam_pos).mpr hw
  have hconst : (Real.sqrt Real.pi / 2) *
      (Real.Gamma (α - (n : ℝ) - 1 / 2) / Real.Gamma (α - (n : ℝ))) ≤
      Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ)) := by
    calc
      (Real.sqrt Real.pi / 2) *
          (Real.Gamma (α - (n : ℝ) - 1 / 2) / Real.Gamma (α - (n : ℝ)))
        ≤ (Real.sqrt Real.pi / 2) * (2 / Real.sqrt (α - (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ)) := by ring
  exact mul_le_mul_of_nonneg_right hconst (integral_nonneg fun _ ↦ norm_nonneg _)

/-! ### Outer Minkowski content, generalized gradient modulus, and coarea equivalence (Section 8) -/

/-- **Eq. `\eqref{perimeter}`**: The outer `ν`-perimeter (outer Minkowski content)
`ν⁺(A) = liminf_{ε → 0⁺} (ν(A_ε) - ν(A)) / ε` of a set `A ⊂ ℝⁿ` with respect to a Borel
measure `ν`, where `A_ε = Metric.thickening ε A` is the open `ε`-neighborhood of `A`. -/
@[expose] noncomputable def outerPerimeter {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  Filter.liminf
    (fun ε : ℝ ↦ (ν (Metric.thickening ε A) - ν A) / ENNReal.ofReal ε)
    (𝓝[>] (0 : ℝ))

/-- Unfolding lemma for `outerPerimeter` across module boundaries. -/
theorem outerPerimeter_def {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (A : Set (EuclideanSpace ℝ (Fin n))) :
    outerPerimeter ν A =
      Filter.liminf
        (fun ε : ℝ ↦ (ν (Metric.thickening ε A) - ν A) / ENNReal.ofReal ε)
        (𝓝[>] (0 : ℝ)) := rfl

private noncomputable def supClosedBall {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (g '' Metric.closedBall x ε)

private lemma le_supClosedBall_of_mem {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.closedBall x ε) :
    g y ≤ supClosedBall g ε x :=
  le_csSup ((isCompact_closedBall x ε).image hg).bddAbove ⟨y, hy, rfl⟩

private lemma self_le_supClosedBall {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    g x ≤ supClosedBall g ε x :=
  le_supClosedBall_of_mem hg (Metric.mem_closedBall_self hε)

private lemma supClosedBall_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε B : ℝ} (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ y ∈ Metric.closedBall x ε, g y ≤ B) :
    supClosedBall g ε x ≤ B :=
  csSup_le ⟨g x, x, Metric.mem_closedBall_self hε, rfl⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact hB y hy)

private lemma supClosedBall_mono_radius {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    supClosedBall g ε₁ x ≤ supClosedBall g ε₂ x :=
  supClosedBall_le hε₁ fun _ hy ↦
    le_supClosedBall_of_mem hg (Metric.closedBall_subset_closedBall hle hy)

private lemma continuous_supClosedBall {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 ≤ ε) :
    Continuous (supClosedBall g ε) := by
  rw [Metric.continuous_iff]
  intro x₀ δ hδ
  have huc :=
    (isCompact_closedBall x₀ (1 + ε)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 2) (half_pos hδ)
  refine ⟨min 1 η₀, lt_min zero_lt_one hη₀_pos, fun x hx ↦ ?_⟩
  have hx1 : dist x x₀ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hxη : dist x x₀ < η₀ := lt_of_lt_of_le hx (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hle : supClosedBall g ε x₀ ≤ supClosedBall g ε x + δ / 2 := by
      refine supClosedBall_le hε fun y hy ↦ ?_
      let y' := x + (y - x₀)
      have hy'_sub : y' - x = y - x₀ := by dsimp only [y']; abel
      have hy'_ball : y' ∈ Metric.closedBall x ε := by
        rw [Metric.mem_closedBall, dist_eq_norm, hy'_sub, ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hy
      have hy_K : y ∈ Metric.closedBall x₀ (1 + ε) :=
        Metric.closedBall_subset_closedBall (by linarith) hy
      have hy'_K : y' ∈ Metric.closedBall x₀ (1 + ε) := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show y' - x₀ = (x - x₀) + (y - x₀) by dsimp only [y']; abel]
        have hd := norm_add_le (x - x₀) (y - x₀)
        rw [← dist_eq_norm, ← dist_eq_norm] at hd
        linarith [Metric.mem_closedBall.mp hy]
      have hdist_yy' : dist y y' < η₀ := by
        rw [dist_eq_norm, show y - y' = x₀ - x by dsimp only [y']; abel, ← dist_eq_norm,
          dist_comm]
        exact hxη
      have hg_diff := Real.dist_eq (g y) (g y') ▸ hη₀ y hy_K y' hy'_K hdist_yy'
      linarith [(abs_lt.mp hg_diff).2, le_supClosedBall_of_mem hg hy'_ball]
    linarith
  · have hle : supClosedBall g ε x ≤ supClosedBall g ε x₀ + δ / 2 := by
      refine supClosedBall_le hε fun y hy ↦ ?_
      let y' := x₀ + (y - x)
      have hy'_sub : y' - x₀ = y - x := by dsimp only [y']; abel
      have hy'_ball : y' ∈ Metric.closedBall x₀ ε := by
        rw [Metric.mem_closedBall, dist_eq_norm, hy'_sub, ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hy
      have hy'_K : y' ∈ Metric.closedBall x₀ (1 + ε) :=
        Metric.closedBall_subset_closedBall (by linarith) hy'_ball
      have hy_K : y ∈ Metric.closedBall x₀ (1 + ε) := by
        rw [Metric.mem_closedBall]
        have hd : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        linarith [Metric.mem_closedBall.mp hy]
      have hdist_yy' : dist y y' < η₀ := by
        rw [dist_eq_norm, show y - y' = x - x₀ by dsimp only [y']; abel, ← dist_eq_norm]
        exact hxη
      have hg_diff := Real.dist_eq (g y) (g y') ▸ hη₀ y hy_K y' hy'_K hdist_yy'
      linarith [(abs_lt.mp hg_diff).2, le_supClosedBall_of_mem hg hy'_ball]
    linarith

private lemma tendsto_supClosedBall {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu_lim : Tendsto u atTop (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ supClosedBall g (u k) x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim r hr_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  have huk_lt : u k < r := by
    have h1 := hN k hk
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (hu_nn k)] at h1
  rw [Real.dist_eq, abs_lt]
  have hge := self_le_supClosedBall hg (hu_nn k) x
  have hle : supClosedBall g (u k) x ≤ g x + δ / 2 := by
    refine supClosedBall_le (hu_nn k) fun y hy ↦ ?_
    have hy_lt : dist y x < r := lt_of_le_of_lt (Metric.mem_closedBall.mp hy) huk_lt
    have hg_lt := Real.dist_eq (g y) (g x) ▸ hr hy_lt
    linarith [(abs_lt.mp hg_lt).2]
  constructor <;> linarith

/-- **Outer-Minkowski coarea inequality** (Section 8, cf. Proposition 5.2.2 in `[B-C-G]`):
for any finite Borel measure `ν` on `ℝⁿ` and any `C¹` function `f : ℝⁿ → ℝ` with uniformly bounded
gradient, `∫⁻ t : ℝ, ν⁺({x | t ≤ f x}) ≤ ∫⁻ x, ENNReal.ofReal ‖∇f(x)‖ dν(x)`. -/
theorem outerPerimeter_coarea_le {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hgrad_bdd : ∃ L : ℝ, ∀ x, ‖gradient f x‖ ≤ L) :
    ∫⁻ t : ℝ, outerPerimeter ν {x | t ≤ f x} ≤
      ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf_cont : Continuous f := hf.continuous
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgrad_vec_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hgrad_cont : Continuous (fun w : E ↦ ‖gradient f w‖) := hgrad_vec_cont.norm
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hu_pos : ∀ k, 0 < u k := fun k ↦ by dsimp [u]; positivity
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ (hu_pos k).le
  have hu_anti : Antitone u := fun a b hab ↦ by
    dsimp [u]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hu_nhds0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_nhdsGT : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_nhds0
      (Eventually.of_forall hu_pos)
  let q : ℕ → ℝ → ℝ≥0∞ := fun k t ↦
    (ν (Metric.thickening (u k) {x : E | t ≤ f x}) - ν {x : E | t ≤ f x}) /
      ENNReal.ofReal (u k)
  have hperim_le_seq : ∀ t : ℝ, outerPerimeter ν {x : E | t ≤ f x} ≤
      Filter.liminf (fun k ↦ q k t) atTop := by
    intro t
    rw [outerPerimeter_def]
    let g_t : ℝ → ℝ≥0∞ := fun ε ↦
      (ν (Metric.thickening ε {x : E | t ≤ f x}) - ν {x : E | t ≤ f x}) / ENNReal.ofReal ε
    have h1 : Filter.liminf g_t (𝓝[>] (0 : ℝ)) ≤ Filter.liminf g_t (Filter.map u atTop) :=
      Filter.liminf_le_liminf_of_le hu_nhdsGT
    exact h1.trans_eq (Filter.liminf_comp g_t u atTop).symm
  have hq_meas : ∀ k : ℕ, Measurable (q k) := by
    intro k
    have hm1 : Antitone (fun t : ℝ ↦ ν (Metric.thickening (u k) {x : E | t ≤ f x})) :=
      fun t₁ t₂ ht ↦
        measure_mono (Metric.thickening_subset_of_subset (u k) fun x hx ↦ ht.trans hx)
    have hm2 : Antitone (fun t : ℝ ↦ ν {x : E | t ≤ f x}) :=
      fun t₁ t₂ ht ↦ measure_mono fun x hx ↦ ht.trans hx
    exact (hm1.measurable.sub hm2.measurable).div_const _
  have hstep_k : ∀ k : ℕ, ∫⁻ t : ℝ, q k t ≤
      ∫⁻ x : E, ENNReal.ofReal (supClosedBall (fun w ↦ ‖gradient f w‖) (u k) x) ∂ν := by
    intro k
    set ε := u k
    have hε : 0 < ε := hu_pos k
    let W : Set (ℝ × E) := {p | f p.2 < p.1 ∧ p.1 ≤ supClosedBall f ε p.2}
    have hW_meas : MeasurableSet W :=
      (measurableSet_lt (hf_cont.measurable.comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst
          ((continuous_supClosedBall hf_cont hε.le).measurable.comp measurable_snd))
    have hslice_le : ∀ t : ℝ,
        ν (Metric.thickening ε {x : E | t ≤ f x}) - ν {x : E | t ≤ f x} ≤
          ∫⁻ x : E, W.indicator (1 : ℝ × E → ℝ≥0∞) (t, x) ∂ν := by
      intro t
      have hA_meas : MeasurableSet {x : E | t ≤ f x} :=
        (isClosed_le continuous_const hf_cont).measurableSet
      rw [← measure_sdiff (Metric.self_subset_thickening hε {x : E | t ≤ f x})
        hA_meas.nullMeasurableSet (measure_ne_top _ _)]
      have hW_slice : (fun x : E ↦ W.indicator (1 : ℝ × E → ℝ≥0∞) (t, x)) =
          {x : E | f x < t ∧ t ≤ supClosedBall f ε x}.indicator (1 : E → ℝ≥0∞) := by
        ext x; by_cases hx : f x < t ∧ t ≤ supClosedBall f ε x <;> simp [W, hx]
      have hsub_meas : MeasurableSet {x : E | f x < t ∧ t ≤ supClosedBall f ε x} :=
        (measurableSet_lt hf_cont.measurable measurable_const).inter
          (measurableSet_le measurable_const (continuous_supClosedBall hf_cont hε.le).measurable)
      rw [hW_slice, lintegral_indicator_one hsub_meas]
      refine measure_mono fun x hx ↦ ?_
      refine ⟨not_le.mp hx.2, ?_⟩
      obtain ⟨y, hyA, hdist⟩ := Metric.mem_thickening_iff.mp hx.1
      have hy_ball : y ∈ Metric.closedBall x ε := by
        rw [Metric.mem_closedBall, dist_comm]; exact hdist.le
      exact le_trans hyA (le_supClosedBall_of_mem hf_cont hy_ball)
    have htonelli : ∫⁻ t : ℝ, q k t ≤
        ∫⁻ x : E, ENNReal.ofReal ((supClosedBall f ε x - f x) / ε) ∂ν := by
      have hW_ind_meas : Measurable (Function.uncurry
          (fun (t : ℝ) (x : E) ↦ W.indicator (1 : ℝ × E → ℝ≥0∞) (t, x))) :=
        measurable_const.indicator hW_meas
      calc
        ∫⁻ t : ℝ, q k t
          ≤ ∫⁻ t : ℝ, (∫⁻ x : E, W.indicator (1 : ℝ × E → ℝ≥0∞) (t, x) ∂ν) /
              ENNReal.ofReal ε :=
            lintegral_mono fun t ↦ ENNReal.div_le_div_right (hslice_le t) _
        _ = (∫⁻ t : ℝ, ∫⁻ x : E, W.indicator (1 : ℝ × E → ℝ≥0∞) (t, x) ∂ν) /
              ENNReal.ofReal ε := by
            simp_rw [div_eq_mul_inv]
            exact lintegral_mul_const _ hW_ind_meas.lintegral_prod_right'
        _ = (∫⁻ x : E, ∫⁻ t : ℝ, W.indicator (1 : ℝ × E → ℝ≥0∞) (t, x) ∂volume ∂ν) /
              ENNReal.ofReal ε := by
            rw [lintegral_lintegral_swap hW_ind_meas.aemeasurable]
        _ = (∫⁻ x : E, ENNReal.ofReal (supClosedBall f ε x - f x) ∂ν) / ENNReal.ofReal ε := by
            congr 1
            refine lintegral_congr fun x ↦ ?_
            have h1 : (fun t : ℝ ↦ W.indicator (1 : ℝ × E → ℝ≥0∞) (t, x)) =
                (Set.Ioc (f x) (supClosedBall f ε x)).indicator (1 : ℝ → ℝ≥0∞) := by
              ext t; by_cases ht : f x < t ∧ t ≤ supClosedBall f ε x <;> simp [W, Set.Ioc, ht]
            rw [h1, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
        _ = ∫⁻ x : E, ENNReal.ofReal ((supClosedBall f ε x - f x) / ε) ∂ν := by
            rw [div_eq_mul_inv, ← lintegral_mul_const (ENNReal.ofReal ε)⁻¹
              (f := fun x : E ↦ ENNReal.ofReal (supClosedBall f ε x - f x))
              (((continuous_supClosedBall hf_cont hε.le).sub hf_cont).measurable.ennreal_ofReal)]
            refine lintegral_congr fun x ↦ ?_
            rw [ENNReal.ofReal_div_of_pos hε, div_eq_mul_inv]
    refine htonelli.trans (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_)
    have hmvt : supClosedBall f ε x ≤
        f x + supClosedBall (fun w ↦ ‖gradient f w‖) ε x * ε := by
      refine supClosedBall_le hε.le fun y hy ↦ ?_
      let G := supClosedBall (fun w ↦ ‖gradient f w‖) ε x
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ f (x + r • (y - x)))
            (inner ℝ (gradient f (x + s • (y - x))) (y - x)) s := by
        intro s _
        have hpath : HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) s := by
          simpa using (hasDerivAt_id s).smul_const (y - x) |>.const_add x
        exact (hf_diff (x + s • (y - x))).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hpath
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ inner ℝ (gradient f (x + s • (y - x))) (y - x)) volume 0 1 := by
        refine Continuous.intervalIntegrable ?_ 0 1
        exact Continuous.inner
          (hgrad_vec_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
          continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
      have hbound : ∫ s in (0 : ℝ)..1, inner ℝ (gradient f (x + s • (y - x))) (y - x) ≤
          ∫ _ in (0 : ℝ)..1, G * ε := by
        refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
          fun s hs ↦ ?_
        have hs_ball : x + s • (y - x) ∈ Metric.closedBall x ε := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hs.1]
          have hy_norm : ‖y - x‖ ≤ ε := Metric.mem_closedBall.mp hy
          nlinarith [hs.2, norm_nonneg (y - x)]
        have hg_le : ‖gradient f (x + s • (y - x))‖ ≤ G :=
          le_supClosedBall_of_mem hgrad_cont hs_ball
        have hy_norm : ‖y - x‖ ≤ ε := Metric.mem_closedBall.mp hy
        calc
          inner ℝ (gradient f (x + s • (y - x))) (y - x)
            ≤ ‖gradient f (x + s • (y - x))‖ * ‖y - x‖ := real_inner_le_norm _ _
          _ ≤ G * ε := mul_le_mul hg_le hy_norm (norm_nonneg _)
            (le_trans (norm_nonneg (gradient f x)) (self_le_supClosedBall hgrad_cont hε.le x))
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hbound
      linarith
    rwa [div_le_iff₀ hε, sub_le_iff_le_add']
  obtain ⟨L, hL⟩ := hgrad_bdd
  have hlim_rhs : Tendsto
      (fun k : ℕ ↦
        ∫⁻ x : E, ENNReal.ofReal (supClosedBall (fun w ↦ ‖gradient f w‖) (u k) x) ∂ν)
      atTop (𝓝 (∫⁻ x : E, ENNReal.ofReal ‖gradient f x‖ ∂ν)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun k ↦
        (continuous_supClosedBall hgrad_cont (hu_nn k)).measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun x a b hab ↦ ENNReal.ofReal_le_ofReal
        (supClosedBall_mono_radius hgrad_cont (hu_nn b) (hu_anti hab) x))
      ?_
      (Eventually.of_forall fun x ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_supClosedBall hgrad_cont hu_nn hu_nhds0 x))
    have hle_L :
        (∫⁻ x : E, ENNReal.ofReal (supClosedBall (fun w ↦ ‖gradient f w‖) (u 0) x) ∂ν) ≤
          ∫⁻ _ : E, ENNReal.ofReal (max L 0) ∂ν := by
      refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
      exact supClosedBall_le (hu_nn 0) fun y _ ↦ (hL y).trans (le_max_left L 0)
    refine ne_top_of_le_ne_top ?_ hle_L
    rw [lintegral_const]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)).ne
  calc
    ∫⁻ t : ℝ, outerPerimeter ν {x : E | t ≤ f x}
      ≤ ∫⁻ t : ℝ, Filter.liminf (fun k ↦ q k t) atTop := lintegral_mono hperim_le_seq
    _ ≤ Filter.liminf (fun k ↦ ∫⁻ t : ℝ, q k t) atTop := lintegral_liminf_le hq_meas
    _ ≤ Filter.liminf
          (fun k ↦
            ∫⁻ x : E, ENNReal.ofReal (supClosedBall (fun w ↦ ‖gradient f w‖) (u k) x) ∂ν)
          atTop := Filter.liminf_le_liminf (Eventually.of_forall hstep_k)
    _ = ∫⁻ x : E, ENNReal.ofReal ‖gradient f x‖ ∂ν := hlim_rhs.liminf_eq


/-- **Lemma 8.3 (`\label{geometricmeaningSobineqproductmeas}`,
Eq. `\eqref{isoperimetricmunuproductmeas}`)**:
For any probability measure `ν` on `ℝⁿ` and any measurable set `A ⊂ ℝⁿ`,
`2 (ν ⊗ ν)(A × Aᶜ) = 2 ν(A) (1 - ν(A))`. -/
theorem isoperimetric_productMeasure_eq {n : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν]
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    2 * ((ν.prod ν) (A ×ˢ Aᶜ)).toReal = 2 * (ν A).toReal * (1 - (ν A).toReal) := by
  rw [Measure.prod_prod, prob_compl_eq_one_sub hA, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  ring

/-! ### Gaussian mollification and distance-cutoff gradient estimate -/

/-- Isotropic Gaussian smoothing kernel `ρ_δ(w) = (2π δ²)^{-n/2} exp(-‖w‖² / (2δ²))` on `ℝⁿ`. -/
@[expose] noncomputable def gaussianDensity (n : ℕ) (δ : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (2 * δ ^ 2))

/-- Gaussian mollification `(g * ρ_δ)(x) = ∫ g(x + δ z) dγₙ(z)` on `ℝⁿ`. -/
@[expose] noncomputable def gaussianMollify {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n), g (x + δ • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- Unfolding lemma for `gaussianMollify` across module boundaries. -/
theorem gaussianMollify_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianMollify g δ x =
      ∫ z : EuclideanSpace ℝ (Fin n), g (x + δ • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  rfl

private lemma gaussianDensity_pos (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (w : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianDensity n δ w := by
  dsimp [gaussianDensity]
  positivity

private lemma integrable_gaussianDensity_shift {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ gaussianDensity n δ (y - x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := by simp [E, finrank_euclideanSpace]
  have hstd : Integrable (fun _ : E ↦ (1 : ℝ)) (stdGaussian E) := integrable_const 1
  rw [TauCeti.Probability.stdGaussian_eq_withDensity,
    integrable_withDensity_iff (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hstd
  simp only [Fintype.card_fin] at hstd
  have hscale : (volume : Measure E).map (fun z : E ↦ x + δ • z) =
      ENNReal.ofReal (δ ^ (-(n : ℝ))) • (volume : Measure E) := by
    have h1 : (fun z : E ↦ x + δ • z) = (fun w : E ↦ x + w) ∘ (fun z : E ↦ δ • z) := rfl
    rw [h1, ← Measure.map_map (measurable_const_add x) (measurable_const_smul δ),
      Measure.map_addHaar_smul volume hδ.ne', hdim, map_add_left_eq_self]
    congr 2
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg hδ.le]
  have hmeas_aff : Measurable (fun z : E ↦ x + δ • z) :=
    (measurable_const_add x).comp (measurable_const_smul δ)
  have hmap_int : Integrable (fun y : E ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖δ⁻¹ • (y - x)‖ ^ 2 / 2))
      ((volume : Measure E).map (fun z : E ↦ x + δ • z)) := by
    rw [integrable_map_measure (by fun_prop) hmeas_aff.aemeasurable]
    refine hstd.congr (Eventually.of_forall fun z ↦ ?_)
    have hsub : δ⁻¹ • ((x + δ • z) - x) = z := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    dsimp only [Function.comp_apply]
    simp only [one_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)), hsub]
  rw [hscale, integrable_smul_measure
    (pos_iff_ne_zero.mp (ENNReal.ofReal_pos.2 (by positivity)))
    ENNReal.ofReal_ne_top] at hmap_int
  have hres := hmap_int.const_mul (δ ^ (-(n : ℝ)))
  refine hres.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp [gaussianDensity]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  have hpow : (2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2) =
      δ ^ (-(n : ℝ)) * (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), mul_comm]
    congr 1
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
    congr 1; ring
  have hsq : -(δ⁻¹ * ‖y - x‖) ^ 2 / 2 = -‖y - x‖ ^ 2 / (2 * δ ^ 2) := by
    field_simp [hδ.ne']
  rw [hpow, hsq]
  ring

private lemma gaussianMollify_eq_integral_density {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bound : ∀ y, |g y| ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianMollify g δ x = ∫ y : EuclideanSpace ℝ (Fin n), g y * gaussianDensity n δ (y - x) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := by simp [E, finrank_euclideanSpace]
  rw [gaussianMollify, TauCeti.Probability.stdGaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Fintype.card_fin, smul_eq_mul]
  have htoReal : ∀ z : E,
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))).toReal =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) :=
    fun z ↦ ENNReal.toReal_ofReal (by positivity)
  simp_rw [htoReal]
  have h1 : (fun z : E ↦ x + δ • z) = (fun w : E ↦ x + w) ∘ (fun z : E ↦ δ • z) := rfl
  have hscale : (volume : Measure E).map (fun z : E ↦ x + δ • z) =
      ENNReal.ofReal (δ ^ (-(n : ℝ))) • (volume : Measure E) := by
    rw [h1, ← Measure.map_map (measurable_const_add x) (measurable_const_smul δ),
      Measure.map_addHaar_smul volume hδ.ne', hdim, map_add_left_eq_self]
    congr 2
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg hδ.le]
  have hint_prod : Integrable (fun y : E ↦ g y * gaussianDensity n δ (y - x)) := by
    refine ((integrable_gaussianDensity_shift hδ x).const_mul (max C 0)).mono'
      ((hg_meas.mul ((measurable_const.mul ((measurable_norm.comp
        (measurable_id.sub measurable_const)).pow_const 2 |>.neg.div_const
        (2 * δ ^ 2) |>.exp)))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (gaussianDensity_pos n hδ (y - x)).le]
    exact mul_le_mul_of_nonneg_right ((hg_bound y).trans (le_max_left C 0))
      (gaussianDensity_pos n hδ (y - x)).le
  have hmap_int : Integrable (fun y : E ↦ g y * gaussianDensity n δ (y - x))
      ((volume : Measure E).map (fun z : E ↦ x + δ • z)) := by
    rw [hscale]
    exact hint_prod.smul_measure ENNReal.ofReal_ne_top
  have heq_map := integral_map
    ((measurable_const_add x).comp (measurable_const_smul δ)).aemeasurable
    hmap_int.aestronglyMeasurable
  rw [← h1, hscale, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at heq_map
  have hrew : (∫ z : E, g (x + δ • z) * gaussianDensity n δ ((x + δ • z) - x)) =
      δ ^ (-(n : ℝ)) * ∫ z : E,
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) * g (x + δ • z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hsub : (x + δ • z) - x = δ • z := add_sub_cancel_left x (δ • z)
    rw [hsub]
    dsimp [gaussianDensity]
    rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_pow,
      Real.mul_rpow (by positivity) (by positivity)]
    have hpow : (δ ^ 2) ^ (-(n : ℝ) / 2) = δ ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
      congr 1; ring
    have hsq : -(δ ^ 2 * ‖z‖ ^ 2) / (2 * δ ^ 2) = -‖z‖ ^ 2 / 2 := by
      field_simp [hδ.ne']
    rw [hpow, hsq]
    ring
  rw [hrew] at heq_map
  exact mul_left_cancel₀ (by positivity : δ ^ (-(n : ℝ)) ≠ 0) heq_map.symm

private lemma integrable_norm_add_one_mul_gaussianDensity {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖y - x₀‖ + 1) * Real.exp (-‖y - x₀‖ ^ 2 / (4 * δ ^ 2))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let c₂ : ℝ := (2 * Real.pi * (2 * δ) ^ 2) ^ (-(n : ℝ) / 2)
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hbase := integrable_gaussianDensity_shift (mul_pos two_pos hδ) x₀
  refine (hbase.const_mul ((2 * δ + 1) / c₂)).mono' (by fun_prop)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖y - x₀‖ / (2 * δ) ≤ Real.exp (‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) := by
    have ha := Real.add_one_le_exp (‖y - x₀‖ ^ 2 / (8 * δ ^ 2))
    set u : ℝ := ‖y - x₀‖ / (2 * δ)
    have hu_sq : u ^ 2 / 2 = ‖y - x₀‖ ^ 2 / (8 * δ ^ 2) := by
      dsimp [u]; rw [div_pow]; field_simp [hδ.ne']; ring
    rw [← hu_sq] at ha
    have hsq_nn : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
    have hu_le : u ≤ u ^ 2 / 2 + 1 := by linarith
    rw [← hu_sq]
    exact hu_le.trans ha
  have h2 : ‖y - x₀‖ + 1 ≤ (2 * δ + 1) * Real.exp (‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * δ)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    have hexp_ge1 : 1 ≤ Real.exp (‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) :=
      Real.one_le_exp (by positivity)
    linarith
  have hsplit : Real.exp (-‖y - x₀‖ ^ 2 / (4 * δ ^ 2)) =
      Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) * Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcancel : Real.exp (‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) *
      Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) = 1 := by
    rw [← Real.exp_add]
    have hzero : ‖y - x₀‖ ^ 2 / (8 * δ ^ 2) + -‖y - x₀‖ ^ 2 / (8 * δ ^ 2) = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc
    (‖y - x₀‖ + 1) * Real.exp (-‖y - x₀‖ ^ 2 / (4 * δ ^ 2))
      ≤ ((2 * δ + 1) * Real.exp (‖y - x₀‖ ^ 2 / (8 * δ ^ 2))) *
          (Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) *
            Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2))) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * δ + 1) * Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) := by
        rw [← mul_assoc, mul_assoc (2 * δ + 1), hcancel, mul_one]
    _ = (2 * δ + 1) / c₂ * gaussianDensity n (2 * δ) (y - x₀) := by
        dsimp [gaussianDensity]
        have h8 : 2 * (2 * δ) ^ 2 = 8 * δ ^ 2 := by ring
        rw [h8]
        change (2 * δ + 1) * Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2)) =
          (2 * δ + 1) / c₂ * (c₂ * Real.exp (-‖y - x₀‖ ^ 2 / (8 * δ ^ 2)))
        field_simp [hc₂.ne']

/-- The Euclidean norm `z ↦ ‖z‖` is integrable with respect to the standard Gaussian measure
`γₙ` on `ℝⁿ`. -/
theorem integrable_norm_stdGaussian (n : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [TauCeti.Probability.stdGaussian_eq_withDensity,
    integrable_withDensity_iff (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Fintype.card_fin]
  refine ((integrable_norm_add_one_mul_gaussianDensity zero_lt_one (0 : E)).const_mul
    ((2 * Real.pi) ^ (-(n : ℝ) / 2))).mono'
    ((continuous_norm.measurable.mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (by positivity), sub_zero, one_pow, mul_one]
  have hexp_le : Real.exp (-‖z‖ ^ 2 / 2) ≤ Real.exp (-‖z‖ ^ 2 / 4) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg ‖z‖]
  have hnorm_le : ‖z‖ ≤ ‖z‖ + 1 := le_add_of_nonneg_right zero_le_one
  calc
    ‖z‖ * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))
      = (2 * Real.pi) ^ (-(n : ℝ) / 2) * (‖z‖ * Real.exp (-‖z‖ ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((‖z‖ + 1) * Real.exp (-‖z‖ ^ 2 / 4)) := by
      gcongr

private lemma norm_toDual_toContinuousLinearMap {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w).toContinuousLinearMap‖ = ‖w‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦ ?_
    simpa using abs_real_inner_le_norm w v
  · by_cases hw : w = 0
    · simp [hw]
    · have h1 :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w).toContinuousLinearMap.le_opNorm w
      have h1' : ‖w‖ * ‖w‖ ≤
          ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w).toContinuousLinearMap‖ *
            ‖w‖ := by
        simpa [sq] using h1
      exact le_of_mul_le_mul_right h1' (norm_pos_iff.mpr hw)

/-- Continuous differentiability (`C¹`) of the Gaussian mollification `g * ρ_δ` for bounded
measurable functions `g : ℝⁿ → ℝ` and `δ > 0`. -/
theorem contDiff_one_gaussianMollify {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bound : ∀ y, |g y| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (gaussianMollify g δ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let c₀ : ℝ := (2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2)
  let K : E → E → E →L[ℝ] ℝ := fun y x ↦
    (g y * gaussianDensity n δ (y - x) / δ ^ 2) •
      (InnerProductSpace.toDual ℝ E (y - x)).toContinuousLinearMap
  have hdom : ∀ x₀ : E, ∃ (bound : E → ℝ), Integrable bound ∧
      ∀ y : E, ∀ x ∈ Metric.ball x₀ 1, ‖K y x‖ ≤ bound y := by
    intro x₀
    let M : ℝ := max C 0
    let c₁ : ℝ := M * c₀ * Real.exp (1 / (2 * δ ^ 2)) / δ ^ 2
    refine ⟨fun y : E ↦ c₁ * ((‖y - x₀‖ + 1) *
      Real.exp (-‖y - x₀‖ ^ 2 / (4 * δ ^ 2))),
      (integrable_norm_add_one_mul_gaussianDensity hδ x₀).const_mul c₁,
      fun y x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have htri : ‖y - x‖ ≤ ‖y - x₀‖ + 1 := by
      calc ‖y - x‖ = ‖(y - x₀) + (x₀ - x)‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + ‖x₀ - x‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖x - x₀‖ := by rw [norm_sub_rev x₀ x]
        _ ≤ ‖y - x₀‖ + 1 := by linarith
    have hquad_tri : ‖y - x₀‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 := by
      have htri2 : ‖y - x₀‖ ≤ ‖y - x‖ + 1 := by
        calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ ‖y - x‖ + 1 := by linarith
      have hsq1 : ‖y - x₀‖ ^ 2 ≤ (‖y - x‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri2 2
      have hsq2 : 0 ≤ (‖y - x‖ - 1) ^ 2 := sq_nonneg (‖y - x‖ - 1)
      linarith
    have hexp_le : Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ≤
        Real.exp (1 / (2 * δ ^ 2)) * Real.exp (-‖y - x₀‖ ^ 2 / (4 * δ ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [div_add_div _ _ (by positivity : (2 * δ ^ 2) ≠ 0) (by positivity : (4 * δ ^ 2) ≠ 0),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul1 := mul_le_mul_of_nonneg_left hquad_tri (by positivity : 0 ≤ 2 * δ ^ 2)
      have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by positivity : 0 ≤ 2 * δ ^ 2)
      linarith
    dsimp [K]
    rw [norm_smul, norm_toDual_toContinuousLinearMap,
      Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (sq_pos_of_pos hδ),
      abs_of_pos (gaussianDensity_pos n hδ (y - x))]
    dsimp [gaussianDensity, c₁, c₀]
    have hgM : |g y| ≤ M := (hg_bound y).trans (le_max_left C 0)
    have hprod1 : |g y| * ((2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2))) / δ ^ 2 * ‖y - x‖ ≤
        M * ((2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2) *
          (Real.exp (1 / (2 * δ ^ 2)) * Real.exp (-‖y - x₀‖ ^ 2 / (4 * δ ^ 2)))) / δ ^ 2 *
          (‖y - x₀‖ + 1) := by
      gcongr
    refine hprod1.trans_eq ?_
    ring
  have hmeas_gd_y : ∀ x : E,
      AEStronglyMeasurable (fun y : E ↦ gaussianDensity n δ (y - x)) volume := by
    intro x; dsimp [gaussianDensity]; fun_prop
  have haes_dual_y : ∀ x : E,
      AEStronglyMeasurable
        (fun y : E ↦ (InnerProductSpace.toDual ℝ E (y - x)).toContinuousLinearMap) volume :=
    fun x ↦ ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hcont_gd_x : ∀ y : E,
      Continuous (fun x : E ↦ gaussianDensity n δ (y - x)) := by
    intro y; dsimp [gaussianDensity]; fun_prop
  have hfderiv : ∀ x : E,
      HasFDerivAt (gaussianMollify g δ) (∫ y : E, K y x) x := by
    intro x₀
    obtain ⟨bound, hbound_int, hbound_le⟩ := hdom x₀
    have heq_fn : gaussianMollify g δ =
        fun x : E ↦ ∫ y : E, g y * gaussianDensity n δ (y - x) :=
      funext (gaussianMollify_eq_integral_density hg_meas hg_bound hδ)
    rw [heq_fn]
    have hint_x₀ : Integrable (fun y : E ↦ g y * gaussianDensity n δ (y - x₀)) := by
      refine ((integrable_gaussianDensity_shift hδ x₀).const_mul (max C 0)).mono'
        (hg_meas.aestronglyMeasurable.mul (hmeas_gd_y x₀))
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianDensity_pos n hδ (y - x₀))]
      exact mul_le_mul_of_nonneg_right ((hg_bound y).trans (le_max_left C 0))
        (gaussianDensity_pos n hδ (y - x₀)).le
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun x y ↦ K y x)
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Filter.Eventually.of_forall fun x ↦
        hg_meas.aestronglyMeasurable.mul (hmeas_gd_y x))
      hint_x₀
      (((hg_meas.aestronglyMeasurable.mul (hmeas_gd_y x₀)).mul_const (δ ^ 2)⁻¹).smul
        (haes_dual_y x₀))
      (Filter.Eventually.of_forall fun y x hx ↦ hbound_le y x hx)
      hbound_int
      (Filter.Eventually.of_forall fun y x _ ↦ ?_)
    dsimp [K, gaussianDensity]
    have hinner : HasFDerivAt (fun x' : E ↦ ‖y - x'‖ ^ 2)
        ((-2 : ℝ) • (InnerProductSpace.toDual ℝ E (y - x)).toContinuousLinearMap) x := by
      have h1 := TauCeti.hasFDerivAt_norm_sq_sub y x
      have heq_fn : (fun x' : E ↦ ‖x' - y‖ ^ 2) = fun x' : E ↦ ‖y - x'‖ ^ 2 := by
        ext x'; rw [norm_sub_rev]
      rw [heq_fn] at h1
      convert h1 using 1
      ext v
      simp [innerSL_apply_apply, neg_smul]
      ring
    have hexp : HasFDerivAt (fun x' : E ↦
        Real.exp (-‖y - x'‖ ^ 2 / (2 * δ ^ 2)))
        ((Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) / δ ^ 2) •
          (InnerProductSpace.toDual ℝ E (y - x)).toContinuousLinearMap) x := by
      have harg : HasFDerivAt (fun x' : E ↦ -‖y - x'‖ ^ 2 / (2 * δ ^ 2))
          ((1 / δ ^ 2) • (InnerProductSpace.toDual ℝ E (y - x)).toContinuousLinearMap) x := by
        convert hinner.neg.mul_const (2 * δ ^ 2)⁻¹ using 1
        · ext x'; simp only [Pi.neg_apply]; ring
        · ext v
          simp
          field_simp [hδ.ne']
      convert harg.exp using 1
      ext v
      simp
      ring
    convert (hexp.const_mul ((2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2))).const_mul (g y) using 1
    ext v
    simp
    ring
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hfderiv x).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (gaussianMollify g δ) = fun x ↦ ∫ y : E, K y x :=
    funext fun x ↦ (hfderiv x).fderiv
  rw [hfderiv_eq]
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨bound, hbound_int, hbound_le⟩ := hdom x₀
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun x ↦
      (((hg_meas.aestronglyMeasurable.mul (hmeas_gd_y x)).mul_const (δ ^ 2)⁻¹).smul
        (haes_dual_y x)))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one)
      fun x hx ↦ Filter.Eventually.of_forall fun y ↦ hbound_le y x hx)
    hbound_int
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp [K]
  exact ((continuous_const.mul (hcont_gd_x y)).div_const _).continuousAt.smul
    (((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.continuous.comp
      (continuous_const.sub continuous_id)).continuousAt)

/-- Pointwise gradient bound for the Gaussian mollification of a bounded `K`-Lipschitz
function whose directional derivative is supported on a measurable set `S`. -/
theorem norm_gradient_gaussianMollify_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} (hg_lip : LipschitzWith K g)
    {C : ℝ} (hg_bound : ∀ y, |g y| ≤ C) {δ : ℝ} (hδ : 0 < δ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hderiv_le : ∀ (y v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
      DifferentiableAt ℝ (fun s : ℝ ↦ g (y + s • v)) 0 →
      |deriv (fun s : ℝ ↦ g (y + s • v)) 0| ≤
        (K : ℝ) * S.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) y)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (gaussianMollify g δ) x‖ ≤
      (K : ℝ) * ∫ z : EuclideanSpace ℝ (Fin n),
        S.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) (x + δ • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let G := gaussianMollify g δ
  have hG_diff : DifferentiableAt ℝ G x :=
    ((contDiff_one_gaussianMollify hg_lip.continuous.measurable hg_bound hδ).differentiable
      one_ne_zero) x
  by_cases hg0 : gradient G x = 0
  · rw [hg0, norm_zero]
    exact mul_nonneg K.coe_nonneg
      (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  let v : E := ‖gradient G x‖⁻¹ • gradient G x
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
  have hgrad_inner : ‖gradient G x‖ = inner ℝ (gradient G x) v := by
    dsimp [v]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0), one_mul]
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ G (x + t • v)) (inner ℝ (gradient G x) v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hG_diff0 : DifferentiableAt ℝ G (x + (0 : ℝ) • v) := by simpa using hG_diff
    have hcomp : HasDerivAt (G ∘ fun t : ℝ ↦ x + t • v)
        (fderiv ℝ G (x + (0 : ℝ) • v) v) 0 :=
      hG_diff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have h0 : x + (0 : ℝ) • v = x := by simp
    rw [h0] at hcomp
    simpa [Function.comp_def, gradient, InnerProductSpace.toDual_symm_apply] using hcomp
  have hslopes : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (x + t • v) - G x)) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (gradient G x) v)) := by
    have ht := hline_deriv.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using ht
  let Φ : ℝ → ℝ := fun s ↦ (K : ℝ) * ∫ z : E,
    S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z) ∂(stdGaussian E)
  have hΦ_cont : Continuous Φ := by
    have hΦ_eq : Φ = fun s : ℝ ↦ (K : ℝ) *
        ∫ y : E, S.indicator (fun _ : E ↦ (1 : ℝ)) y *
          gaussianDensity n δ (y - (x + s • v)) := by
      ext s
      dsimp [Φ]
      congr 1
      exact gaussianMollify_eq_integral_density (C := 1) (measurable_const.indicator hS_meas)
        (fun y ↦ by by_cases hy : y ∈ S <;> simp [hy]) hδ (x + s • v)
    rw [hΦ_eq]
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun s₀ ↦ ?_)
    obtain ⟨bound, hbound_int, hbound_le⟩ :=
      (by
        let c₀ : ℝ := (2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2)
        refine ⟨fun y : E ↦ c₀ * Real.exp (1 / (2 * δ ^ 2)) *
          Real.exp (-‖y - (x + s₀ • v)‖ ^ 2 / (4 * δ ^ 2)), ?_, ?_⟩
        · exact ((integrable_norm_add_one_mul_gaussianDensity hδ (x + s₀ • v)).mono'
            (by fun_prop)
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              nlinarith [norm_nonneg (y - (x + s₀ • v)),
                Real.exp_pos (-‖y - (x + s₀ • v)‖ ^ 2 / (4 * δ ^ 2))])).const_mul _
        · intro s hs y
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hdist : ‖(x + s • v) - (x + s₀ • v)‖ < 1 := by
            have heq : (x + s • v) - (x + s₀ • v) = (s - s₀) • v := by
              rw [sub_smul]; abel
            rw [heq, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
            exact hs
          have hquad_tri : ‖y - (x + s₀ • v)‖ ^ 2 ≤ 2 * ‖y - (x + s • v)‖ ^ 2 + 2 := by
            have htri2 : ‖y - (x + s₀ • v)‖ ≤ ‖y - (x + s • v)‖ + 1 := by
              calc ‖y - (x + s₀ • v)‖ =
                    ‖(y - (x + s • v)) + ((x + s • v) - (x + s₀ • v))‖ := by abel_nf
                _ ≤ ‖y - (x + s • v)‖ + ‖(x + s • v) - (x + s₀ • v)‖ := norm_add_le _ _
                _ ≤ ‖y - (x + s • v)‖ + 1 := by linarith
            have hsq1 : ‖y - (x + s₀ • v)‖ ^ 2 ≤ (‖y - (x + s • v)‖ + 1) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri2 2
            have hsq2 : 0 ≤ (‖y - (x + s • v)‖ - 1) ^ 2 := sq_nonneg (‖y - (x + s • v)‖ - 1)
            linarith
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
            abs_of_pos (gaussianDensity_pos n hδ _)]
          have hind1 : S.indicator (fun _ : E ↦ (1 : ℝ)) y ≤ 1 := by
            by_cases hy : y ∈ S <;> simp [hy]
          dsimp [gaussianDensity, c₀]
          have hexp_le : Real.exp (-‖y - (x + s • v)‖ ^ 2 / (2 * δ ^ 2)) ≤
              Real.exp (1 / (2 * δ ^ 2)) *
                Real.exp (-‖y - (x + s₀ • v)‖ ^ 2 / (4 * δ ^ 2)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [div_add_div _ _ (by positivity : (2 * δ ^ 2) ≠ 0) (by positivity : (4 * δ ^ 2) ≠ 0),
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul1 := mul_le_mul_of_nonneg_left hquad_tri (by positivity : 0 ≤ 2 * δ ^ 2)
            have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by positivity : 0 ≤ 2 * δ ^ 2)
            linarith
          calc
            S.indicator (fun _ : E ↦ (1 : ℝ)) y *
                ((2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2) *
                  Real.exp (-‖y - (x + s • v)‖ ^ 2 / (2 * δ ^ 2)))
              ≤ 1 * ((2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2) *
                  (Real.exp (1 / (2 * δ ^ 2)) *
                    Real.exp (-‖y - (x + s₀ • v)‖ ^ 2 / (4 * δ ^ 2)))) := by gcongr
            _ = (2 * Real.pi * δ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (1 / (2 * δ ^ 2)) *
                  Real.exp (-‖y - (x + s₀ • v)‖ ^ 2 / (4 * δ ^ 2)) := by ring :
        ∃ (bound : E → ℝ), Integrable bound ∧
          ∀ s ∈ Metric.ball s₀ 1, ∀ y : E,
            ‖S.indicator (fun _ : E ↦ (1 : ℝ)) y *
              gaussianDensity n δ (y - (x + s • v))‖ ≤ bound y)
    refine continuousAt_of_dominated
      (Filter.Eventually.of_forall fun s ↦
        (measurable_const.indicator hS_meas).aestronglyMeasurable.mul
          (by dsimp [gaussianDensity]; fun_prop))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ zero_lt_one)
        fun s hs ↦ Filter.Eventually.of_forall fun y ↦ hbound_le s hs y)
      hbound_int
      (Filter.Eventually.of_forall fun y ↦ by dsimp [gaussianDensity]; fun_prop)
  have havg : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, Φ s) (𝓝[>] (0 : ℝ)) (𝓝 (Φ 0)) := by
    have hftc := hΦ_cont.integral_hasStrictDerivAt (0 : ℝ) (0 : ℝ)
    simpa [slope_def_field, div_eq_inv_mul] using hftc.hasDerivAt.tendsto_slope_zero_right
  have hle_slopes : ∀ t ∈ Ioi (0 : ℝ),
      t⁻¹ * (G (x + t • v) - G x) ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, Φ s := by
    intro t (ht : 0 < t)
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
    have hint_g1 : Integrable (fun z : E ↦ g ((x + t • v) + δ • z)) (stdGaussian E) :=
      Integrable.of_bound
        (hg_lip.continuous.measurable.comp
          (measurable_const.add (measurable_const_smul δ))).aestronglyMeasurable
        (max C 0) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact (hg_bound _).trans (le_max_left C 0))
    have hint_g0 : Integrable (fun z : E ↦ g (x + δ • z)) (stdGaussian E) :=
      Integrable.of_bound
        (hg_lip.continuous.measurable.comp
          (measurable_const.add (measurable_const_smul δ))).aestronglyMeasurable
        (max C 0) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact (hg_bound _).trans (le_max_left C 0))
    dsimp [G, gaussianMollify]
    rw [← integral_sub hint_g1 hint_g0]
    have h1d_diff : ∀ z : E,
        g ((x + t • v) + δ • z) - g (x + δ • z) ≤
          ∫ s in (0 : ℝ)..t,
            (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z) := by
      intro z
      let ψ : ℝ → ℝ := fun s ↦ g (x + s • v + δ • z)
      have hψ_lip : LipschitzWith K ψ := by
        refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
        rw [Real.dist_eq, Real.dist_eq]
        refine (hg_lip.dist_le_mul _ _).trans ?_
        rw [dist_eq_norm]
        have hsub : (x + s₁ • v + δ • z) - (x + s₂ • v + δ • z) = (s₁ - s₂) • v := by
          rw [sub_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 t :=
        (hψ_lip.lipschitzOnWith (s := uIcc 0 t)).absolutelyContinuousOnInterval
      have hψ_bv : BoundedVariationOn ψ (uIcc 0 t) :=
        AbsolutelyContinuousOnInterval.boundedVariationOn hψ_ac
      have hftc_ψ := hψ_ac.integral_deriv_eq_sub
      have h0_eq : ψ 0 = g (x + δ • z) := by simp [ψ]
      have ht_eq : ψ t = g ((x + t • v) + δ • z) := by
        dsimp [ψ]
      rw [← ht_eq, ← h0_eq, ← hftc_ψ]
      have hint_ind : IntervalIntegrable
          (fun s : ℝ ↦ (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z))
          volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
        have hmeas_s : Measurable (fun s : ℝ ↦
            (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z)) :=
          measurable_const.mul ((measurable_const.indicator hS_meas).comp
            ((measurable_const.add (measurable_id.smul_const v)).add measurable_const))
        refine Integrable.of_bound hmeas_s.aestronglyMeasurable K (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg K.coe_nonneg,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        have hind1 : S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z) ≤ 1 := by
          by_cases hy : (x + s • v + δ • z) ∈ S <;> simp [hy]
        nlinarith [K.coe_nonneg]
      refine intervalIntegral.integral_mono_ae_restrict ht.le
        hψ_bv.intervalIntegrable_deriv hint_ind ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hψ_bv.ae_differentiableAt_of_mem_uIcc] with
        s hs_mem hs_diff_imp
      have hs_diff : DifferentiableAt ℝ ψ s :=
        hs_diff_imp (Set.Icc_subset_uIcc hs_mem)
      have hshift : (fun r : ℝ ↦ g ((x + s • v + δ • z) + r • v)) =
          fun r : ℝ ↦ ψ (s + r) := by
        ext r; dsimp [ψ]; congr 1; rw [add_smul]; abel
      have hlin : HasDerivAt (fun r : ℝ ↦ s + r) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add s
      have hs0 : s + 0 = s := add_zero s
      have hs_diff0 : DifferentiableAt ℝ ψ (s + 0) := hs0.symm ▸ hs_diff
      have hcomp : HasDerivAt (ψ ∘ fun r : ℝ ↦ s + r)
          (deriv ψ (s + 0) * 1) 0 :=
        hs_diff0.hasDerivAt.comp (0 : ℝ) hlin
      have hdiff0 : DifferentiableAt ℝ (fun r : ℝ ↦ g ((x + s • v + δ • z) + r • v)) 0 := by
        rw [hshift]
        simpa [Function.comp_def] using hcomp.differentiableAt
      have hderiv_eq : deriv ψ s = deriv (fun r : ℝ ↦ g ((x + s • v + δ • z) + r • v)) 0 := by
        rw [hshift]
        have hd := hcomp.deriv
        simp only [Function.comp_def, hs0, mul_one] at hd
        exact hd.symm
      rw [hderiv_eq]
      exact (le_abs_self _).trans (hderiv_le (x + s • v + δ • z) v hv_norm hdiff0)
    let μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
    have hfin_t : IsFiniteMeasure μt := by
      refine ⟨?_⟩
      simp only [μt, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hmeas_p : Measurable (fun p : E × ℝ ↦
        (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + p.2 • v + δ • p.1)) := by
      refine measurable_const.mul ((measurable_const.indicator hS_meas).comp ?_)
      exact (measurable_const.add (measurable_snd.smul_const v)).add
        (measurable_const_smul δ |>.comp measurable_fst)
    have hint_p : Integrable (fun p : E × ℝ ↦
        (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + p.2 • v + δ • p.1))
        ((stdGaussian E).prod μt) := by
      refine Integrable.of_bound hmeas_p.aestronglyMeasurable K (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg K.coe_nonneg,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      have hind1 : S.indicator (fun _ : E ↦ (1 : ℝ)) (x + p.2 • v + δ • p.1) ≤ 1 := by
        by_cases hy : (x + p.2 • v + δ • p.1) ∈ S <;> simp [hy]
      nlinarith [K.coe_nonneg]
    have h_fub_int :
        (∫ z : E,
          (∫ s in (0 : ℝ)..t,
            (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z))
          ∂(stdGaussian E)) =
        ∫ s in (0 : ℝ)..t, Φ s := by
      simp_rw [intervalIntegral.integral_of_le ht.le]
      rw [← integral_prod _ hint_p, integral_prod_symm _ hint_p]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [Φ]
      rw [integral_const_mul]
    rw [← h_fub_int]
    refine integral_mono_ae (hint_g1.sub hint_g0)
      (Integrable.of_bound
        (by
          have hmeas_z : AEStronglyMeasurable (fun z : E ↦
              ∫ s in (0 : ℝ)..t,
                (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z))
              (stdGaussian E) := by
            simp_rw [intervalIntegral.integral_of_le ht.le]
            exact hint_p.aestronglyMeasurable.integral_prod_right'
          exact hmeas_z)
        ((K : ℝ) * t)
        (Eventually.of_forall fun z ↦ ?_))
      (Eventually.of_forall h1d_diff)
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg ht.le fun _ _ ↦
      mul_nonneg K.coe_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    calc
      ∫ s in (0 : ℝ)..t,
          (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z)
        ≤ ∫ _ in (0 : ℝ)..t, (K : ℝ) := by
          refine intervalIntegral.integral_mono_on ht.le
            ?_ intervalIntegrable_const fun s _ ↦ ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
            have hmeas_s : Measurable (fun s : ℝ ↦
                (K : ℝ) * S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z)) :=
              measurable_const.mul ((measurable_const.indicator hS_meas).comp
                ((measurable_const.add (measurable_id.smul_const v)).add measurable_const))
            refine Integrable.of_bound hmeas_s.aestronglyMeasurable K
              (Eventually.of_forall fun s ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg K.coe_nonneg,
              abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
            have hind1 : S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z) ≤ 1 := by
              by_cases hy : (x + s • v + δ • z) ∈ S <;> simp [hy]
            nlinarith [K.coe_nonneg]
          · have hind1 : S.indicator (fun _ : E ↦ (1 : ℝ)) (x + s • v + δ • z) ≤ 1 := by
              by_cases hy : (x + s • v + δ • z) ∈ S <;> simp [hy]
            nlinarith [K.coe_nonneg]
      _ = (K : ℝ) * t := by simp [mul_comm]
  rw [hgrad_inner]
  have hlim := le_of_tendsto_of_tendsto hslopes havg
    (eventually_mem_nhdsWithin.mono fun t ht ↦ hle_slopes t ht)
  simpa [Φ] using hlim

end Papers.arxiv_2311_03506
