module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2304_04380.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Probabilistic Convergence Tools and Non-Vacuity Witnesses (`arXiv:2304.04380v1`)

Conditional expectation inequalities, Bochner integral finite-sum helpers, Robbins–Siegmund
convergence (`lem:super-martingale-thm`), and upper-$C^2$ non-vacuity witnesses:
`Papers.«arxiv-2304.04380».condExp_sq_ge_sq_condExp`,
`Papers.«arxiv-2304.04380».ae_condExp_norm_le_sqrt`,
`Papers.«arxiv-2304.04380».ae_tendsto_zero_of_summable_integral_sq`,
`Papers.«arxiv-2304.04380».supermartingale_convergence_lemma`,
`Papers.«arxiv-2304.04380».ae_condExp_inner_sub_eq_zero`,
`Papers.«arxiv-2304.04380».integral_finset_sum_real`,
`Papers.«arxiv-2304.04380».integral_range_sum_real`,
`Papers.«arxiv-2304.04380».exists_nontrivial_upperC2_clarke_witness`.
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Gradient Pointwise

section ProbabilityTools

variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Conditional Jensen inequality for the square function on real-valued random variables in `L²`:
`(μ[X | m₀] ω)^2 ≤ μ[X^2 | m₀] ω` almost everywhere. -/
theorem condExp_sq_ge_sq_condExp (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ) :
    (fun ω ↦ (μ[X | m₀] ω) ^ 2) ≤ᵐ[μ] μ[fun ω ↦ (X ω) ^ 2 | m₀] := by
  have hY_meas : StronglyMeasurable[m₀] (μ[X | m₀]) := stronglyMeasurable_condExp
  have hcutoff : ∀ N : ℕ,
      (fun ω ↦ (max (-(N : ℝ)) (min (N : ℝ) (μ[X | m₀] ω))) * (2 * μ[X | m₀] ω -
        max (-(N : ℝ)) (min (N : ℝ) (μ[X | m₀] ω)))) ≤ᵐ[μ]
      μ[fun ω ↦ (X ω) ^ 2 | m₀] := fun N ↦ by
    let YN : Ω → ℝ := fun ω ↦ max (-(N : ℝ)) (min (N : ℝ) (μ[X | m₀] ω))
    have hYN_meas : StronglyMeasurable[m₀] YN :=
      @StronglyMeasurable.sup _ _ _ _ m₀ _ _ _ stronglyMeasurable_const
        (@StronglyMeasurable.inf _ _ _ _ m₀ _ _ _ stronglyMeasurable_const hY_meas)
    have hYN_bdd : ∀ ω, ‖YN ω‖ ≤ (N : ℝ) := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hYN2_int : Integrable (fun ω ↦ (YN ω) ^ 2) μ := by
      refine (integrable_const ((N : ℝ) ^ 2)).mono'
        ((hYN_meas.mono hm).pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have h : |YN ω| ≤ (N : ℝ) := by simpa [Real.norm_eq_abs] using hYN_bdd ω
      simpa [Real.norm_of_nonneg (sq_nonneg _), sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) h 2
    have hYNX_int : Integrable (fun ω ↦ YN ω * X ω) μ :=
      hX.bdd_mul (hYN_meas.mono hm).aestronglyMeasurable (ae_of_all _ hYN_bdd)
    have hexpand : (fun ω ↦ (X ω - YN ω) ^ 2) =
        (fun ω ↦ (X ω) ^ 2) - (fun ω ↦ 2 * (YN ω * X ω)) + (fun ω ↦ (YN ω) ^ 2) := by
      ext ω; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have h1 : μ[fun ω ↦ (X ω) ^ 2 - 2 * (YN ω * X ω) + (YN ω) ^ 2 | m₀] =ᵐ[μ]
        μ[fun ω ↦ (X ω) ^ 2 - 2 * (YN ω * X ω) | m₀] + μ[fun ω ↦ (YN ω) ^ 2 | m₀] :=
      condExp_add (hX2.sub (hYNX_int.const_mul 2)) hYN2_int m₀
    have h2 : μ[fun ω ↦ (X ω) ^ 2 - 2 * (YN ω * X ω) | m₀] =ᵐ[μ]
        μ[fun ω ↦ (X ω) ^ 2 | m₀] - μ[fun ω ↦ 2 * (YN ω * X ω) | m₀] :=
      condExp_sub hX2 (hYNX_int.const_mul 2) m₀
    have h3 : μ[fun ω ↦ 2 * (YN ω * X ω) | m₀] =ᵐ[μ]
        (2 : ℝ) • μ[fun ω ↦ YN ω * X ω | m₀] :=
      condExp_smul (2 : ℝ) (fun ω ↦ YN ω * X ω) m₀
    have h4 : μ[fun ω ↦ YN ω * X ω | m₀] =ᵐ[μ] fun ω ↦ YN ω * μ[X | m₀] ω :=
      condExp_mul_of_stronglyMeasurable_left hYN_meas hYNX_int hX
    have h5 : μ[fun ω ↦ (YN ω) ^ 2 | m₀] = fun ω ↦ (YN ω) ^ 2 :=
      condExp_of_stronglyMeasurable hm (hYN_meas.pow 2) hYN2_int
    filter_upwards [condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (X ω - YN ω)),
      h1, h2, h3, h4] with ω h0 he1 he2 he3 he4
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at h0 he1 he2 he3 he4 ⊢
    rw [hexpand] at h0
    change 0 ≤ μ[(fun ω' ↦ (X ω') ^ 2 - 2 * (YN ω' * X ω') + (YN ω') ^ 2) | m₀] ω at h0
    rw [he1, he2, he3, he4, h5] at h0
    dsimp only [YN] at h0 ⊢
    linarith
  filter_upwards [ae_all_iff.mpr hcutoff] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge |μ[X | m₀] ω|
  have hspec := hω N
  rw [min_eq_right (abs_le.mp hN).2, max_eq_right (abs_le.mp hN).1] at hspec
  linarith

/-- Conditional `L¹`–`L²` bound: if `μ[‖X‖^2 | m₀] ≤ᵐ[μ] M` with `0 ≤ M`, then
`μ[‖X‖ | m₀] ≤ᵐ[μ] √M`. -/
theorem ae_condExp_norm_le_sqrt {E : Type*} [NormedAddCommGroup E]
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {X : Ω → E} (hX : Integrable (fun ω ↦ ‖X ω‖) μ)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    {M : Ω → ℝ} (hM_le : μ[fun ω ↦ ‖X ω‖ ^ 2 | m₀] ≤ᵐ[μ] M) :
    μ[fun ω ↦ ‖X ω‖ | m₀] ≤ᵐ[μ] fun ω ↦ Real.sqrt (M ω) := by
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ ‖X ω‖ | m₀] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ norm_nonneg (X ω))
  filter_upwards [condExp_sq_ge_sq_condExp hm hX hX2, hM_le, hnn] with ω hsq hM h0
  exact Real.le_sqrt_of_sq_le (hsq.trans hM)

/-- Summable expected squared norms imply almost-sure convergence to `0`, matching the Chebyshev
contradiction argument in Theorems 3.6 and 4.9 (`thm:sto-convex-convg-KKT`,
`thm:sto-eqcons-convg-2`). -/
theorem ae_tendsto_zero_of_summable_integral_sq {E : Type*} [NormedAddCommGroup E]
    {X : ℕ → Ω → E}
    (hX2_int : ∀ k, Integrable (fun ω ↦ ‖X k ω‖ ^ 2) μ)
    (hsum : Summable (fun k ↦ ∫ ω, ‖X k ω‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 0) := by
  filter_upwards [MeasureTheory.ae_summable_of_nonneg_of_summable_integral hX2_int
    (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) hsum] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hω.tendsto_atTop_zero

/-- **Robbins–Siegmund supermartingale convergence lemma** (Lemma 3.7, `lem:super-martingale-thm`):
for adapted nonnegative processes `(y, a, u, b)` with `y_k` integrable,
`μ[y (k + 1) | ℱ k] ≤ (1 + a k) y k - u k + b k` a.e., and almost surely summable `a` and `b`,
`{y k}` converges to a finite nonnegative limit and `∑ k, u k < ∞` with probability 1. -/
theorem supermartingale_convergence_lemma [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {y a u b : ℕ → Ω → ℝ}
    (hy_adp : StronglyAdapted ℱ y) (ha_adp : StronglyAdapted ℱ a)
    (hu_adp : StronglyAdapted ℱ u) (hb_adp : StronglyAdapted ℱ b)
    (hy_int : ∀ k, Integrable (y k) μ)
    (hy_nn : ∀ k, 0 ≤ᵐ[μ] y k) (ha_nn : ∀ k, 0 ≤ᵐ[μ] a k)
    (hu_nn : ∀ k, 0 ≤ᵐ[μ] u k) (hb_nn : ∀ k, 0 ≤ᵐ[μ] b k)
    (hstep : ∀ k, μ[y (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + a k ω) * y k ω - u k ω + b k ω)
    (ha_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω))
    (hb_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ b k ω)) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ u k ω)) ∧
      ∀ᵐ ω ∂μ, ∃ l ≥ 0, Tendsto (fun k ↦ y k ω) atTop (𝓝 l) :=
  (MeasureTheory.isAlmostSupermartingale_iff.mpr
    ⟨hy_adp, ha_adp, hu_adp, hb_adp, hy_int, hy_nn, ha_nn, hu_nn, hb_nn,
      hstep⟩).ae_summable_and_exists_tendsto ha_sum hb_sum

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of the Bochner integral over finite sums of integrable real-valued functions. -/
theorem integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ht_int := integrable_finset_sum_real t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a t)) ht_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Linearity of the Bochner integral over `Finset.range k` for integrable real-valued functions. -/
theorem integral_range_sum_real (k : ℕ) {f : ℕ → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ range k, f i ω) ∂μ = ∑ i ∈ range k, ∫ ω, f i ω ∂μ :=
  integral_finset_sum_real (range k) fun i _ ↦ hf i

private lemma condExp_finset_sum_ae {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m₀] =ᵐ[μ] ∑ i ∈ s, μ[f i | m₀] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact EventuallyEq.of_eq condExp_zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have ht_int : Integrable (∑ i ∈ t, f i) μ :=
      (by ext ω; simp : (∑ i ∈ t, f i) = fun ω ↦ ∑ i ∈ t, f i ω) ▸
        integrable_finset_sum_real t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (condExp_add (hf a (Finset.mem_insert_self a t)) ht_int m₀).trans
      (EventuallyEq.rfl.add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- If `μ[gBar | m₀] =ᵐ[μ] g` and `d` is `m₀`-measurable with `⟪gBar - g, d⟫` integrable,
then `μ[⟪gBar - g, d⟫ | m₀] =ᵐ[μ] 0`. -/
theorem ae_condExp_inner_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {gBar g d : Ω → E}
    (hd_meas : StronglyMeasurable[m₀] d) (hg_meas : StronglyMeasurable[m₀] g)
    (hg_int : Integrable g μ) (hgBar_int : Integrable gBar μ)
    (hinner_int : Integrable (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ) μ) (hunbiased : μ[gBar | m₀] =ᵐ[μ] g) :
    μ[fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ | m₀] =ᵐ[μ] 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hexpand : ∀ ω, ⟪gBar ω - g ω, d ω⟫_ℝ =
      ∑ i, ⟪d ω, b i⟫_ℝ * ⟪gBar ω - g ω, b i⟫_ℝ := fun ω ↦ by
    rw [← b.sum_inner_mul_inner (gBar ω - g ω) (d ω)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (d ω), mul_comm]
  have hcoord_int : ∀ i, Integrable (fun ω ↦ ⟪gBar ω - g ω, b i⟫_ℝ) μ := fun i ↦
    ((innerSL ℝ (b i)).integrable_comp (hgBar_int.sub hg_int)).congr
      (ae_of_all _ fun ω ↦ by simp [real_inner_comm])
  have hcoord_ce : ∀ i, μ[fun ω ↦ ⟪gBar ω - g ω, b i⟫_ℝ | m₀] =ᵐ[μ] 0 := fun i ↦ by
    let L : E →L[ℝ] ℝ := innerSL ℝ (b i)
    have hcomp := (L.comp_condExp_comm (m := m₀) (hgBar_int.sub hg_int)).symm
    have hzero : μ[gBar - g | m₀] =ᵐ[μ] 0 := by
      filter_upwards [condExp_sub hgBar_int hg_int m₀, hunbiased] with ω hs hu
      simp only [Pi.sub_apply, Pi.zero_apply] at hs ⊢
      rw [hs, condExp_of_stronglyMeasurable hm hg_meas hg_int, hu, sub_self]
    filter_upwards [hcomp, hzero] with ω hc hz
    simp only [Function.comp_apply, Pi.zero_apply] at hc hz ⊢
    rw [show (fun ω' ↦ ⟪gBar ω' - g ω', b i⟫_ℝ) = L ∘ (gBar - g) from
      funext fun ω' ↦ by simp [L, real_inner_comm], hc, hz, map_zero]
  have hcut : ∀ N : ℕ,
      Set.indicator {ω | ‖d ω‖ ≤ (N : ℝ)} (μ[fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ | m₀]) =ᵐ[μ] 0 := by
    intro N
    let S : Set Ω := {ω | ‖d ω‖ ≤ (N : ℝ)}
    have hS : MeasurableSet[m₀] S := hd_meas.norm.measurable measurableSet_Iic
    have hmeas : ∀ i, StronglyMeasurable[m₀] (S.indicator fun ω' ↦ ⟪d ω', b i⟫_ℝ) :=
      fun i ↦ (hd_meas.inner stronglyMeasurable_const).indicator hS
    have hterm_int : ∀ i, Integrable
        ((S.indicator fun ω' ↦ ⟪d ω', b i⟫_ℝ) * (fun ω ↦ ⟪gBar ω - g ω, b i⟫_ℝ)) μ := by
      intro i
      refine (hcoord_int i).bdd_mul (c := (N : ℝ)) ((hmeas i).mono hm).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
        have hcs := abs_real_inner_le_norm (d ω) (b i)
        rw [b.orthonormal.1 i, mul_one] at hcs; exact hcs.trans hω
      · simp [Set.indicator_of_notMem hω]
    have hsum_eq : S.indicator (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ) =
        ∑ i, (S.indicator fun ω' ↦ ⟪d ω', b i⟫_ℝ) * (fun ω ↦ ⟪gBar ω - g ω, b i⟫_ℝ) := by
      ext ω; by_cases hω : ω ∈ S <;> simp [Set.indicator, hω, hexpand]
    have hterm_zero : ∀ i, μ[(S.indicator fun ω' ↦ ⟪d ω', b i⟫_ℝ) *
        (fun ω ↦ ⟪gBar ω - g ω, b i⟫_ℝ) | m₀] =ᵐ[μ] 0 := fun i ↦ by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hmeas i) (hterm_int i)
        (hcoord_int i), hcoord_ce i] with ω hp hc
      simp only [Pi.mul_apply, Pi.zero_apply] at hp hc ⊢; rw [hp, hc, mul_zero]
    filter_upwards [condExp_indicator hinner_int hS,
      condExp_finset_sum_ae (m₀ := m₀) Finset.univ (fun i _ ↦ hterm_int i),
      ae_all_iff.mpr hterm_zero] with ω hi hs ha
    rw [← hi, hsum_eq, hs]; simp only [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ ha i
  filter_upwards [ae_all_iff.mpr hcut] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge ‖d ω‖
  simpa [Set.indicator_of_mem (show ω ∈ {ω' | ‖d ω'‖ ≤ (N : ℝ)} from hN)] using hω N

end ProbabilityTools

section Witnesses

/-- Concrete nonsmooth upper-$C^2$ objective witness on `EuclideanSpace ℝ (Fin 2)`:
`r(x) = -|x 0|` is continuous, `1`-weakly concave (in fact concave, hence upper-$C^2$ for every
`ρ ≥ 0`), nondifferentiable at `0`, and both `(1, 0)` and `(-1, 0)` lie in its Clarke
subdifferential at `0`. -/
theorem exists_nontrivial_upperC2_clarke_witness :
    ∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ),
      NonsmoothOptimization.IsWeaklyConcave 1 r ∧
      Continuous r ∧
      ¬ DifferentiableAt ℝ r 0 ∧
      (EuclideanSpace.single 0 (1 : ℝ)) ∈ VariationalAnalysis.clarkeGradSubdiff r 0 ∧
      (EuclideanSpace.single 0 (-1 : ℝ)) ∈ VariationalAnalysis.clarkeGradSubdiff r 0 := by
  let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -|x 0|
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x 0) (b * y 0)
  have hwc : NonsmoothOptimization.IsWeaklyConcave 1 r :=
    (NonsmoothOptimization.isWeaklyConvex_iff.mpr (by simpa [r] using hconv)).mono zero_le_one
  have hcont : Continuous r := ((EuclideanSpace.proj (0 : Fin 2)).continuous.abs).neg
  have hnot_diff : ¬ DifferentiableAt ℝ r 0 := by
    intro hdiff
    have h1d : DifferentiableAt ℝ (fun t : ℝ ↦ -|t|) 0 := by
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ)
      have hcomp := ((show γ 0 = 0 from zero_smul ℝ _).symm ▸ hdiff).comp 0
        (differentiableAt_id.smul_const _)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [r, γ, PiLp.smul_apply, EuclideanSpace.single]
    have habs : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by simpa using h1d.neg
    have hdp : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Ici (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr (fun _ ht ↦ abs_of_nonneg ht) abs_zero
    have hdn : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Iic (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg.congr (fun _ ht ↦ abs_of_nonpos ht) (by simp)
    linarith [hdp.derivWithin (uniqueDiffWithinAt_Ici 0),
      hdn.derivWithin (uniqueDiffWithinAt_Iic 0),
      habs.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
      habs.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
  have hsub : ∀ s : ℝ, |s| ≤ 1 →
      EuclideanSpace.single (0 : Fin 2) s ∈ VariationalAnalysis.clarkeGradSubdiff r 0 := by
    intro s hs
    have hneg_eq : (-r) = fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| := by ext x; simp [r]
    have hneg_mem : EuclideanSpace.single (0 : Fin 2) (-s) ∈
        VariationalAnalysis.clarkeGradSubdiff (-r) 0 := by
      rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
        (hneg_eq ▸ hconv) hcont.neg.continuousAt]
      intro y
      simp only [Pi.neg_apply, r, neg_neg, PiLp.zero_apply, abs_zero, zero_add, sub_zero,
        EuclideanSpace.inner_single_left, conj_trivial]
      have hle : |(-s) * y 0| ≤ |y 0| := by
        simpa [abs_mul, abs_neg] using mul_le_of_le_one_left (abs_nonneg (y 0)) hs
      linarith [le_abs_self ((-s) * y 0)]
    rw [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg] at hneg_mem
    have heq : -(EuclideanSpace.single (0 : Fin 2) (-s)) = EuclideanSpace.single 0 s := by
      ext i; simp [EuclideanSpace.single]; split_ifs <;> simp
    rwa [heq] at hneg_mem
  exact ⟨r, hwc, hcont, hnot_diff, hsub 1 (by norm_num), hsub (-1) (by norm_num)⟩

end Witnesses

end Papers.arxiv_2304_04380
