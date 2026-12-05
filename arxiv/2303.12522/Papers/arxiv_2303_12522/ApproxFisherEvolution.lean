module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.AprioriEstimates

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Sobolev Fisher Functional, Convexity, and Steklov Evolution (`arXiv:2303.12522`)

This module develops the Sobolev Fisher information functional `fisherFun`, its Euler--Lagrange
first variation `fisherEL`, convexity subgradient inequality, and Steklov-averaged inner product
convergence used in Section 4.2 (`\label{twosz}`) of Bies and Cieślak (`arXiv:2303.12522`).

## Main declarations

* `Papers.«arxiv-2303.12522».rep_ge_of_value_ae_ge`: pointwise lower bound on the continuous
  interval representative from an a.e. lower bound.
* `Papers.«arxiv-2303.12522».fisherFun`: Sobolev Fisher information `∫_a^b (ψ_x)² / ψ dx`.
* `Papers.«arxiv-2303.12522».fisherFun_init_le`: initial Fisher information bound by `1 / θ_tilde`.
* `Papers.«arxiv-2303.12522».fisherFun_eq_four_mul_sqrt_grad_sq`: identity
  `4 ∫_a^b ((√U)_x)² dx = fisherFun hab U`.
* `Papers.«arxiv-2303.12522».continuousOn_fisherFun`: time continuity of `fisherFun`.
* `Papers.«arxiv-2303.12522».fisherEL`: Euler--Lagrange first variation in `L²(a, b)`.
* `Papers.«arxiv-2303.12522».fisherFun_sub_ge_inner_fisherEL`: convexity subgradient inequality.
* `Papers.«arxiv-2303.12522».inner_fisherEL_heat_rhs`: pairing with the strong Neumann heat
  equation.
* `Papers.«arxiv-2303.12522».steklov_l2_contraction` and
  `Papers.«arxiv-2303.12522».steklov_inner_tendsto`: Steklov averaging contraction and convergence
  in `L²(0, T; L²(a, b))`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.3 (`\label{twosz}`, inequality `\label{minin1}` and
    initial data bound on `‖θ₀^{1/2}‖_{H¹(a,b)}`): supporting Sobolev Fisher evolution lemmas.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Section 1: Sobolev Fisher Functional, Convexity, and Steklov Evolution -/

private lemma isFiniteMeasure_Ioo_ub (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_two_Ioo_of_continuous_ub {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_ub a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound ((hf.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_eq_setIntegral_Ioo_ub {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_ub {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) : ⟪f, g⟫_ℝ = ∫ x in a..b, f x * g x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_ub hab]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])


section FisherEvolution

private lemma sq_div_sub_sq_div_ge {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (p₁ p₂ : ℝ) :
    2 * (p₁ / y₁) * (p₂ - p₁) - (p₁ ^ 2 / y₁ ^ 2) * (y₂ - y₁) ≤ p₂ ^ 2 / y₂ - p₁ ^ 2 / y₁ := by
  have hrem : 0 ≤ (y₁ * p₂ - y₂ * p₁) ^ 2 / (y₂ * y₁ ^ 2) := by positivity
  have hid : (p₂ ^ 2 / y₂ - p₁ ^ 2 / y₁) -
      (2 * (p₁ / y₁) * (p₂ - p₁) - (p₁ ^ 2 / y₁ ^ 2) * (y₂ - y₁)) =
      (y₁ * p₂ - y₂ * p₁) ^ 2 / (y₂ * y₁ ^ 2) := by
    field_simp
    ring
  linarith

private lemma memLp_iteratedGradient_one_ub {a b : ℝ}
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    MemLp (fun x ↦ Wkp.iteratedGradient 1 U x 1) 2 (volume.restrict (Ioo a b)) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 U))

private lemma integrable_sq_div_rep_ub {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (r : C(Icc a b, ℝ)) (hpos : ∀ x : Icc a b, θ_hat ≤ r x) :
    Integrable (fun x ↦ (g : ℝ → ℝ) x ^ 2 / r (projIcc a b hab.le x))
      (volume.restrict (Ioo a b)) := by
  have hinv_cont : Continuous (fun x ↦ (r (projIcc a b hab.le x))⁻¹) :=
    (r.continuous.comp continuous_projIcc).inv₀ fun x ↦
      (hθ.trans_le (hpos (projIcc a b hab.le x))).ne'
  have hmeas : AEStronglyMeasurable (fun x ↦ (g : ℝ → ℝ) x ^ 2 / r (projIcc a b hab.le x))
      (volume.restrict (Ioo a b)) := by
    simp_rw [div_eq_mul_inv]
    exact ((Lp.memLp g).aestronglyMeasurable.pow 2).mul hinv_cont.aestronglyMeasurable
  refine ((Lp.memLp g).integrable_sq.const_mul (1 / θ_hat)).mono' hmeas ?_
  filter_upwards with x
  have hx := hpos (projIcc a b hab.le x)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hθ.trans_le hx).le),
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le hθ hx) (sq_nonneg _)

/-- Pointwise lower bound on the continuous interval representative of `u ∈ H¹(a, b)`
from an `a.e.` lower bound on `(a, b)`. -/
lemma rep_ge_of_value_ae_ge {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (m : ℝ)
    (hae : ∀ᵐ x ∂volume.restrict (Ioo a b), m ≤ (W1p.value u : ℝ → ℝ) x) :
    ∀ x : Icc a b, m ≤ W1p.intervalRepresentativeL hab u x := by
  intro x
  by_contra hlt
  push Not at hlt
  let r := W1p.intervalRepresentativeL hab u
  have hopen : IsOpen {y : Icc a b | r y < m} := isOpen_lt r.continuous continuous_const
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
  have hxU : x.1 ∈ U := by
    change x ∈ Subtype.val ⁻¹' U
    rw [hU_eq]
    exact hlt
  have hne : (U ∩ Ioo a b).Nonempty := by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x.1 hxU
    let d := min (δ / 2) ((b - a) / 2)
    have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
    have hd_le_ba : d ≤ (b - a) / 2 := min_le_right _ _
    have hd_lt_δ : d < δ := (min_le_left _ _).trans_lt (by linarith)
    by_cases hxa : x.1 ≤ a + d
    · refine ⟨a + d, hball (Metric.mem_ball.mpr ?_), by linarith, by linarith⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := x.2.1
      constructor <;> linarith
    · by_cases hxb : b - d ≤ x.1
      · refine ⟨b - d, hball (Metric.mem_ball.mpr ?_), by linarith, by linarith⟩
        rw [Real.dist_eq, abs_lt]
        have h2 := x.2.2
        constructor <;> linarith
      · push Not at hxa hxb
        exact ⟨x.1, hxU, by linarith, by linarith⟩
  have hpos_m : 0 < volume (U ∩ Ioo a b) := (hU_open.inter isOpen_Ioo).measure_pos volume hne
  let ν := volume.restrict (Ioo a b)
  let N : Set ℝ :=
    {y | ¬ m ≤ (W1p.value u : ℝ → ℝ) y} ∪
      {y | (W1p.value u : ℝ → ℝ) y ≠ r (projIcc a b hab.le y)}
  have hnull_tot : volume ((U ∩ Ioo a b) ∩ N) = 0 := by
    have h1 : volume ({y | ¬ m ≤ (W1p.value u : ℝ → ℝ) y} ∩ Ioo a b) = 0 := by
      rwa [← Measure.restrict_apply' measurableSet_Ioo, ← ae_iff]
    have h2 : volume ({y | (W1p.value u : ℝ → ℝ) y ≠ r (projIcc a b hab.le y)} ∩ Ioo a b) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioo, ← ae_iff]
      exact W1p.value_ae_eq_intervalRepresentativeL hab u
    refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null h1 h2)
    simp only [N, mem_inter_iff, mem_union, mem_ofPred_eq] at hy ⊢
    exact hy.2.imp (fun h ↦ ⟨h, hy.1.2⟩) (fun h ↦ ⟨h, hy.1.2⟩)
  have hdiff_ne : ((U ∩ Ioo a b) \ N).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) fun h0 ↦ hpos_m.ne' ?_
    have hle : volume (U ∩ Ioo a b) ≤ volume (((U ∩ Ioo a b) ∩ N) ∪ ((U ∩ Ioo a b) \ N)) :=
      measure_mono (inter_union_sdiff (U ∩ Ioo a b) N).ge
    have hun := measure_union_le (μ := volume) ((U ∩ Ioo a b) ∩ N) ((U ∩ Ioo a b) \ N)
    rw [hnull_tot, h0, add_zero] at hun
    exact le_antisymm (hle.trans hun) zero_le
  obtain ⟨y, ⟨hyU, hyI⟩, hyN⟩ := hdiff_ne
  simp only [N, mem_union, mem_ofPred_eq, not_or, not_not] at hyN
  have hy_lt : r ⟨y, Ioo_subset_Icc_self hyI⟩ < m := by
    have h1 : (⟨y, Ioo_subset_Icc_self hyI⟩ : Icc a b) ∈ Subtype.val ⁻¹' U := hyU
    rwa [hU_eq] at h1
  have hy_eq : (W1p.value u : ℝ → ℝ) y = r ⟨y, Ioo_subset_Icc_self hyI⟩ := by
    rw [hyN.2, projIcc_of_mem hab.le (Ioo_subset_Icc_self hyI)]
  linarith [hyN.1, hy_lt, hy_eq]

/-- Sobolev Fisher information functional `∫_a^b (ψ_x)² / ψ dx` for `ψ ∈ H¹(a, b)`
evaluated against the continuous interval representative of `ψ`. -/
@[expose] def fisherFun {a b : ℝ} (hab : a < b)
    (ψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ :=
  ∫ x in Ioo a b,
    (W1p.gradient ψ : ℝ → ℝ) x ^ 2 /
      W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x)

/-- Unfolding lemma for `fisherFun`. -/
theorem fisherFun_def {a b : ℝ} (hab : a < b)
    (ψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    fisherFun hab ψ =
      ∫ x in Ioo a b,
        (W1p.gradient ψ : ℝ → ℝ) x ^ 2 /
          W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x) :=
  rfl

/-- Initial Fisher information bound `∫_a^b (θ₀_x)² / θ₀ dx ≤ (1 / θ̃) ‖θ₀_x‖_{L²}²` when
`θ₀ ≥ θ̃ > 0` on `[a, b]` (Section 4.2, end of proof of Theorem 4.3 `\label{twosz}`). -/
theorem fisherFun_init_le {a b θ_tilde : ℝ} (hab : a < b) (hθ : 0 < θ_tilde)
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hpos : ∀ x : Icc a b, θ_tilde ≤ W1p.intervalRepresentativeL hab θ₀ x) :
    fisherFun hab θ₀ ≤ (1 / θ_tilde) * ‖W1p.gradient θ₀‖ ^ 2 := by
  have := isFiniteMeasure_Ioo_ub a b
  dsimp only [fisherFun]
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul]
  simp only [Real.norm_eq_abs, sq_abs]
  refine MeasureTheory.integral_mono_ae
    (integrable_sq_div_rep_ub hab hθ (W1p.gradient θ₀) (W1p.intervalRepresentativeL hab θ₀) hpos)
    ((Lp.memLp (W1p.gradient θ₀)).integrable_sq.const_mul (1 / θ_tilde)) ?_
  filter_upwards with x
  have hx_pos := hpos (projIcc a b hab.le x)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le hθ hx_pos) (sq_nonneg _)

/-- For `U ∈ H²(a, b)` with `U ≥ θ_hat > 0` on `[a, b]` and `w ∈ H²(a, b)` representing `√U`,
`4 ∫_a^b (w_x)² dx = fisherFun hab U`. -/
theorem fisherFun_eq_four_mul_sqrt_grad_sq {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U) x)
    {w_wkp : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw : Wkp.value 2 w_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U)
        (projIcc a b hab.le x)))) :
    4 * ∫ x in Ioo a b, (W1p.gradient (Wkp.lowerOrder 1 w_wkp) : ℝ → ℝ) x ^ 2 =
      fisherFun hab (Wkp.lowerOrder 1 U) := by
  let u₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 U
  let w₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 w_wkp
  have hpos' : ∀ x : Icc a b, 0 < W1p.intervalRepresentativeL hab u₁ x :=
    fun x ↦ hθ.trans_le (hpos x)
  have hrep_w : W1p.intervalRepresentativeL hab w₁ =
      ⟨fun x : Icc a b ↦ Real.sqrt (W1p.intervalRepresentativeL hab u₁ x),
        (W1p.intervalRepresentativeL hab u₁).continuous.sqrt⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, Wkp.value_lowerOrder_one]
    filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    dsimp only [ContinuousMap.coe_mk]
    rw [hx, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI)]
  have hw_grad_ae : (W1p.gradient w₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (W1p.gradient u₁ : ℝ → ℝ) x /
        (2 * Real.sqrt (W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le x))) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab w₁,
      W1p.ae_hasDerivAt_intervalRepresentativeL hab u₁] with x hdw hdu hxI
    have hx_mem : x ∈ Ι a b := uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxI
    have hd1 : HasDerivAt (fun t ↦ Real.sqrt
        (W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le t)))
        ((W1p.gradient w₁ : ℝ → ℝ) x) x := by
      simpa only [hrep_w, ContinuousMap.coe_mk] using hdw hx_mem
    have hcomp := (Real.hasDerivAt_sqrt
      (hpos' (projIcc a b hab.le x)).ne').comp x (hdu hx_mem)
    rw [hd1.unique hcomp]
    ring
  change 4 * ∫ x in Ioo a b, (W1p.gradient w₁ : ℝ → ℝ) x ^ 2 = fisherFun hab u₁
  dsimp only [fisherFun]
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (hw_grad_ae.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]
  have hp := hpos' (projIcc a b hab.le x)
  have hsq : Real.sqrt (W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le x)) ^ 2 =
      W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le x) :=
    Real.sq_sqrt hp.le
  have hne : Real.sqrt (W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le x)) ≠ 0 :=
    (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [hsq]
  ring

/-- Continuity of `s ↦ fisherFun hab (θ_n s)` on `[0, T]` when `θ_n ∈ C([0, T]; H¹(a, b))`
is uniformly bounded below by `θ_hat > 0`. -/
lemma continuousOn_fisherFun {a b T θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hcont : ContinuousOn θ_n (Icc 0 T))
    (hpos : ∀ s ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n s) x) :
    ContinuousOn (fun s ↦ fisherFun hab (θ_n s)) (Icc 0 T) := by
  have := isFiniteMeasure_Ioo_ub a b
  intro s₀ hs₀
  rw [ContinuousWithinAt]
  let g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦ W1p.gradient (θ_n s)
  let r : ℝ → C(Icc a b, ℝ) := fun s ↦ W1p.intervalRepresentativeL hab (θ_n s)
  have hg_cont : ContinuousWithinAt g (Icc 0 T) s₀ := by
    simpa only [g, Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.continuousAt.comp_continuousWithinAt (hcont s₀ hs₀)
  have hr_cont : ContinuousWithinAt r (Icc 0 T) s₀ :=
    (W1p.intervalRepresentativeL hab).continuous.continuousAt.comp_continuousWithinAt (hcont s₀ hs₀)
  have hdiff_le : ∀ s ∈ Icc 0 T,
      |fisherFun hab (θ_n s) - fisherFun hab (θ_n s₀)| ≤
        (1 / θ_hat) * (‖g s - g s₀‖ * (‖g s - g s₀‖ + 2 * ‖g s₀‖)) +
          (‖r s - r s₀‖ / θ_hat ^ 2) * ‖g s₀‖ ^ 2 := by
    intro s hs
    have hi_s := integrable_sq_div_rep_ub hab hθ (g s) (r s) (hpos s hs)
    have hi_s0 := integrable_sq_div_rep_ub hab hθ (g s₀) (r s₀) (hpos s₀ hs₀)
    have hpt_le : ∀ᵐ x ∂volume.restrict (Ioo a b),
        |(g s : ℝ → ℝ) x ^ 2 / r s (projIcc a b hab.le x) -
          (g s₀ : ℝ → ℝ) x ^ 2 / r s₀ (projIcc a b hab.le x)| ≤
        (1 / θ_hat) * (|((g s - g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| *
          |((g s + g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x|) +
          (‖r s - r s₀‖ / θ_hat ^ 2) * (g s₀ : ℝ → ℝ) x ^ 2 := by
      filter_upwards [Lp.coeFn_sub (g s) (g s₀), Lp.coeFn_add (g s) (g s₀)] with x hsub hadd
      set p := projIcc a b hab.le x
      have hs_pos : 0 < r s p := hθ.trans_le (hpos s hs p)
      have hs0_pos : 0 < r s₀ p := hθ.trans_le (hpos s₀ hs₀ p)
      have hid : (g s : ℝ → ℝ) x ^ 2 / r s p - (g s₀ : ℝ → ℝ) x ^ 2 / r s₀ p =
          ((g s : ℝ → ℝ) x - (g s₀ : ℝ → ℝ) x) * ((g s : ℝ → ℝ) x + (g s₀ : ℝ → ℝ) x) / r s p +
            (g s₀ : ℝ → ℝ) x ^ 2 * ((r s₀ p - r s p) / (r s p * r s₀ p)) := by
        field_simp; ring
      rw [hid, hsub, hadd, Pi.sub_apply, Pi.add_apply]
      dsimp only [r]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_mul, abs_of_pos hs_pos, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [one_div] using one_div_le_one_div_of_le hθ (hpos s hs p)) (by positivity)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos (mul_pos hs_pos hs0_pos),
          mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hnum : |W1p.intervalRepresentativeL hab (θ_n s₀) p -
            W1p.intervalRepresentativeL hab (θ_n s) p| ≤
            ‖W1p.intervalRepresentativeL hab (θ_n s) -
              W1p.intervalRepresentativeL hab (θ_n s₀)‖ := by
          rw [abs_sub_comm]
          exact ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab (θ_n s) -
            W1p.intervalRepresentativeL hab (θ_n s₀)) p
        exact div_le_div₀ (norm_nonneg _) hnum (by positivity)
          (by nlinarith [hpos s hs p, hpos s₀ hs₀ p])
    have hcs1 : ∫ x in Ioo a b,
        |((g s - g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| * |((g s + g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| ≤
        ‖g s - g s₀‖ * ‖g s + g s₀‖ := by
      have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (Lp.memLp (g s - g s₀)).abs (Lp.memLp (g s + g s₀)).abs
      simp only [Pi.abs_apply] at hsq
      have h1 : ∫ x in Ioo a b, |((g s - g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| ^ 2 = ‖g s - g s₀‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq_abs])
      have h2 : ∫ x in Ioo a b, |((g s + g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| ^ 2 = ‖g s + g s₀‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq_abs])
      rw [h1, h2] at hsq
      have hsq' : (∫ x in Ioo a b, |((g s - g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| *
          |((g s + g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x|) ^ 2 ≤ (‖g s - g s₀‖ * ‖g s + g s₀‖) ^ 2 := by
        simpa [mul_pow] using hsq
      exact (abs_le_of_sq_le_sq' hsq' (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    have hcs2 : ‖g s + g s₀‖ ≤ ‖g s - g s₀‖ + 2 * ‖g s₀‖ := by
      have hrew : g s + g s₀ = (g s - g s₀) + (2 : ℝ) • g s₀ := by rw [two_smul]; abel
      rw [hrew]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    have hi_b1 : Integrable (fun x ↦ (1 / θ_hat) *
        (|((g s - g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| * |((g s + g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x|))
        (volume.restrict (Ioo a b)) :=
      ((Lp.memLp (g s - g s₀)).abs.integrable_mul (Lp.memLp (g s + g s₀)).abs).const_mul _
    have hi_b2 : Integrable
        (fun x ↦ (‖r s - r s₀‖ / θ_hat ^ 2) * (g s₀ : ℝ → ℝ) x ^ 2)
        (volume.restrict (Ioo a b)) :=
      (Lp.memLp (g s₀)).integrable_sq.const_mul _
    calc |fisherFun hab (θ_n s) - fisherFun hab (θ_n s₀)|
        ≤ ∫ x in Ioo a b,
            |(g s : ℝ → ℝ) x ^ 2 / r s (projIcc a b hab.le x) -
              (g s₀ : ℝ → ℝ) x ^ 2 / r s₀ (projIcc a b hab.le x)| := by
          dsimp only [fisherFun]; rw [← integral_sub hi_s hi_s0]; exact abs_integral_le_integral_abs
      _ ≤ ∫ x in Ioo a b,
            ((1 / θ_hat) * (|((g s - g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| *
              |((g s + g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x|) +
              (‖r s - r s₀‖ / θ_hat ^ 2) * (g s₀ : ℝ → ℝ) x ^ 2) :=
          integral_mono_ae (hi_s.sub hi_s0).norm (hi_b1.add hi_b2) hpt_le
      _ = (1 / θ_hat) * (∫ x in Ioo a b,
            |((g s - g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x| * |((g s + g s₀ : Lp ℝ 2 _) : ℝ → ℝ) x|) +
            (‖r s - r s₀‖ / θ_hat ^ 2) * ‖g s₀‖ ^ 2 := by
          rw [integral_add hi_b1 hi_b2, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, ← Lp.integral_norm_sq_eq_norm_sq]
          simp [Real.norm_eq_abs, sq_abs]
      _ ≤ (1 / θ_hat) * (‖g s - g s₀‖ * (‖g s - g s₀‖ + 2 * ‖g s₀‖)) +
            (‖r s - r s₀‖ / θ_hat ^ 2) * ‖g s₀‖ ^ 2 := by
          gcongr
          exact hcs1.trans (mul_le_mul_of_nonneg_left hcs2 (norm_nonneg _))
  have h_tend0 : Tendsto
      (fun s ↦ (1 / θ_hat) * (‖g s - g s₀‖ * (‖g s - g s₀‖ + 2 * ‖g s₀‖)) +
        (‖r s - r s₀‖ / θ_hat ^ 2) * ‖g s₀‖ ^ 2)
      (𝓝[Icc 0 T] s₀) (𝓝 0) := by
    have hg0 := tendsto_iff_norm_sub_tendsto_zero.mp hg_cont
    have hr0 := tendsto_iff_norm_sub_tendsto_zero.mp hr_cont
    convert (tendsto_const_nhds.mul (hg0.mul (hg0.add tendsto_const_nhds))).add
      ((hr0.div_const (θ_hat ^ 2)).mul tendsto_const_nhds) using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h_tend0
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hdiff_le s hs

private lemma memLp_div_rep_ub {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (r : C(Icc a b, ℝ)) (hpos : ∀ x : Icc a b, θ_hat ≤ r x) :
    MemLp (fun x ↦ g x / r (projIcc a b hab.le x)) 2 (volume.restrict (Ioo a b)) := by
  have hinv_cont : Continuous (fun x ↦ (r (projIcc a b hab.le x))⁻¹) :=
    (r.continuous.comp continuous_projIcc).inv₀ fun x ↦
      (hθ.trans_le (hpos (projIcc a b hab.le x))).ne'
  have hmeas : AEStronglyMeasurable (fun x ↦ g x / r (projIcc a b hab.le x))
      (volume.restrict (Ioo a b)) := by
    simp_rw [div_eq_mul_inv]
    exact hg.aestronglyMeasurable.mul hinv_cont.aestronglyMeasurable
  refine (hg.norm.const_mul (1 / θ_hat)).mono' hmeas ?_
  filter_upwards with x
  have hx := hpos (projIcc a b hab.le x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (hθ.trans_le hx),
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le hθ hx) (abs_nonneg _)

/-- Euler–Lagrange first variation `-2 (U_{xx} / U - U_x² / (2 U²))` of `fisherFun`
in `L²(a, b)` for `U ∈ H²(a, b)` bounded below by `θ_hat > 0`. -/
def fisherEL {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U) x) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  let F : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U) (projIcc a b hab.le x)
  let G : ℝ → ℝ :=
    fun x ↦ Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x)
  let H : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 U x 1
  have hF_cont : Continuous F :=
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U)).continuous.comp continuous_projIcc
  have hG_cont : Continuous G :=
    (Wkp.derivIntervalRepresentativeL hab U).continuous.comp continuous_projIcc
  have h1 : MemLp (fun x ↦ H x / F x) 2 (volume.restrict (Ioo a b)) :=
    memLp_div_rep_ub hab hθ (memLp_iteratedGradient_one_ub U)
      (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U)) hpos
  have h2 : MemLp (fun x ↦ G x ^ 2 / (2 * F x ^ 2)) 2 (volume.restrict (Ioo a b)) :=
    memLp_two_Ioo_of_continuous_ub ((hG_cont.pow 2).div (continuous_const.mul (hF_cont.pow 2))
      fun x ↦ by have := hθ.trans_le (hpos (projIcc a b hab.le x)); positivity)
  ((h1.sub h2).const_mul (-2 : ℝ)).toLp
    (fun x ↦ -2 * (H x / F x - G x ^ 2 / (2 * F x ^ 2)))

/-- Pointwise a.e. representation of `fisherEL`. -/
lemma fisherEL_ae {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U) x) :
    (fisherEL hab hθ U hpos : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ -2 * (Wkp.iteratedGradient 1 U x 1 /
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U) (projIcc a b hab.le x) -
        Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x) ^ 2 /
          (2 * W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 U)
            (projIcc a b hab.le x) ^ 2)) := by
  dsimp only [fisherEL]
  exact MemLp.coeFn_toLp _

/-- Convexity subgradient inequality for `fisherFun` at `U ∈ H²(a, b)` with homogeneous
Neumann boundary conditions `U_x(a) = U_x(b) = 0`. -/
lemma fisherFun_sub_ge_inner_fisherEL {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    {ψ ψ₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hlo : Wkp.lowerOrder 1 U = ψ)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab ψ x)
    (hpos₂ : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab ψ₂ x)
    (ha : Wkp.derivIntervalRepresentativeL hab U ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab U ⟨b, right_mem_Icc.mpr hab.le⟩ = 0) :
    ⟪fisherEL hab hθ U (hlo ▸ hpos), W1p.value ψ₂ - W1p.value ψ⟫_ℝ ≤
      fisherFun hab ψ₂ - fisherFun hab ψ := by
  have := isFiniteMeasure_Ioo_ub a b
  let F : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x)
  let F₂ : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab ψ₂ (projIcc a b hab.le x)
  let G : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U) (projIcc a b hab.le x)
  let H : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 U x 1
  have hF_pos : ∀ x, 0 < F x := fun x ↦ hθ.trans_le (hpos (projIcc a b hab.le x))
  have hF₂_pos : ∀ x, 0 < F₂ x := fun x ↦ hθ.trans_le (hpos₂ (projIcc a b hab.le x))
  have hF_cont : Continuous F :=
    (W1p.intervalRepresentativeL hab ψ).continuous.comp continuous_projIcc
  have hF₂_cont : Continuous F₂ :=
    (W1p.intervalRepresentativeL hab ψ₂).continuous.comp continuous_projIcc
  have hG_cont : Continuous G := by
    dsimp only [G]; rw [← Wkp.derivIntervalRepresentativeL_def]
    exact (Wkp.derivIntervalRepresentativeL hab U).continuous.comp continuous_projIcc
  have hG_ae : (W1p.gradient ψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G := by
    rw [← hlo, ← Wkp.value_derivW1pL U]
    exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U)
  have hH_mem := memLp_iteratedGradient_one_ub U
  have hGF_ac : AbsolutelyContinuousOnInterval (G / F) a b :=
    (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U)).fun_div
      (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab ψ)
      fun x _ ↦ (hF_pos x).ne'
  have hGF_der : (deriv (G / F)) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ H x / F x - G x ^ 2 / F x ^ 2 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U),
      (ae_restrict_iff' measurableSet_Ioo).mp (Wkp.gradient_derivW1pL_ae U),
      W1p.ae_hasDerivAt_intervalRepresentativeL hab ψ,
      (ae_restrict_iff' measurableSet_Ioo).mp hG_ae] with x hdG hGH hdF hFG hxI
    have hx_mem : x ∈ Ι a b := uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxI
    have hdG' : HasDerivAt G (H x) x := by
      have h1 := hdG hx_mem; rw [hGH hxI] at h1; exact h1
    have hdF' : HasDerivAt F (G x) x := by
      have h1 := hdF hx_mem; rw [hFG hxI] at h1; exact h1
    rw [(hdG'.div hdF' (hF_pos x).ne').deriv]
    have hF0 : F x ≠ 0 := (hF_pos x).ne'; field_simp
  have hq_der_mem : MemLp (fun x ↦ H x / F x - G x ^ 2 / F x ^ 2) 2 (volume.restrict (Ioo a b)) :=
    (memLp_div_rep_ub hab hθ hH_mem (W1p.intervalRepresentativeL hab ψ) hpos).sub
      (memLp_two_Ioo_of_continuous_ub ((hG_cont.pow 2).div (hF_cont.pow 2)
        fun x ↦ (pow_pos (hF_pos x) 2).ne'))
  obtain ⟨q_div, hq_rep, _⟩ :=
    W1p.existsUnique_intervalRepresentativeL_eq hab hGF_ac (hq_der_mem.ae_eq hGF_der.symm)
  have hq_rep_proj : ∀ t : ℝ,
      W1p.intervalRepresentativeL hab q_div (projIcc a b hab.le t) = (G / F) t := fun t ↦ by
    rw [hq_rep]; dsimp only [Pi.div_apply, F, G]
    rw [projIcc_of_mem hab.le (projIcc a b hab.le t).2]
  have hq_grad_ae : (W1p.gradient q_div : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ H x / F x - G x ^ 2 / F x ^ 2 := by
    refine EventuallyEq.trans ?_ hGF_der
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab q_div] with x hq hxI
    have h1 := hq (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxI)
    rw [funext hq_rep_proj] at h1; exact h1.deriv.symm
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab q_div (ψ₂ - ψ)
  have htrace_a : (W1p.intervalTraceL hab q_div).1 = 0 := by
    rw [W1p.intervalTraceL_apply]
    exact (hq_rep _).trans (by
      dsimp only [Pi.div_apply, G]
      rw [projIcc_left hab.le, ← Wkp.derivIntervalRepresentativeL_def, ha, zero_div])
  have htrace_b : (W1p.intervalTraceL hab q_div).2 = 0 := by
    rw [W1p.intervalTraceL_apply]
    exact (hq_rep _).trans (by
      dsimp only [Pi.div_apply, G]
      rw [projIcc_right hab.le, ← Wkp.derivIntervalRepresentativeL_def, hb, zero_div])
  rw [htrace_a, htrace_b, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hibp_ioo : (∫ x in Ioo a b, (G x / F x) * ((W1p.gradient ψ₂ : ℝ → ℝ) x - G x)) =
      -∫ x in Ioo a b, (H x / F x - G x ^ 2 / F x ^ 2) * (F₂ x - F x) := by
    have hL : (∫ x in a..b, W1p.intervalRepresentativeL hab q_div (projIcc a b hab.le x) *
        (W1p.gradient (ψ₂ - ψ) : ℝ → ℝ) x) =
        ∫ x in Ioo a b, (G x / F x) * ((W1p.gradient ψ₂ : ℝ → ℝ) x - G x) := by
      rw [intervalIntegral_eq_setIntegral_Ioo_ub hab.le, W1p.gradient_sub]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient ψ₂) (W1p.gradient ψ), hG_ae] with x hg2 hGx
      rw [hq_rep_proj, hg2, Pi.sub_apply, hGx]; rfl
    have hR : (∫ x in a..b, (W1p.gradient q_div : ℝ → ℝ) x *
        W1p.intervalRepresentativeL hab (ψ₂ - ψ) (projIcc a b hab.le x)) =
        ∫ x in Ioo a b, (H x / F x - G x ^ 2 / F x ^ 2) * (F₂ x - F x) := by
      rw [intervalIntegral_eq_setIntegral_Ioo_ub hab.le]
      refine integral_congr_ae ?_
      filter_upwards [hq_grad_ae] with x hqx
      rw [hqx, map_sub, ContinuousMap.sub_apply]
    rw [hL, hR] at hibp; exact hibp
  have hi_f2 := integrable_sq_div_rep_ub hab hθ (W1p.gradient ψ₂)
    (W1p.intervalRepresentativeL hab ψ₂) hpos₂
  have hi_f1 := integrable_sq_div_rep_ub hab hθ (W1p.gradient ψ)
    (W1p.intervalRepresentativeL hab ψ) hpos
  have hi_t1 : Integrable (fun x ↦ 2 * (G x / F x) * ((W1p.gradient ψ₂ : ℝ → ℝ) x - G x))
      (volume.restrict (Ioo a b)) := by
    have hGF_lp : MemLp (fun x ↦ 2 * (G x / F x)) 2 (volume.restrict (Ioo a b)) :=
      memLp_two_Ioo_of_continuous_ub (a := a) (b := b)
        ((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).mul
          (hG_cont.div hF_cont fun x ↦ (hF_pos x).ne'))
    have hdiff_lp : MemLp (fun x ↦ (W1p.gradient ψ₂ : ℝ → ℝ) x - G x) 2
        (volume.restrict (Ioo a b)) :=
      (Lp.memLp (W1p.gradient ψ₂)).sub (memLp_two_Ioo_of_continuous_ub hG_cont)
    exact (hGF_lp.integrable_mul hdiff_lp).congr (.of_forall fun _ ↦ rfl)
  have hi_t2 : Integrable (fun x ↦ (G x ^ 2 / F x ^ 2) * (F₂ x - F x))
      (volume.restrict (Ioo a b)) :=
    (memLp_two_Ioo_of_continuous_ub (((hG_cont.pow 2).div (hF_cont.pow 2)
      fun x ↦ (pow_pos (hF_pos x) 2).ne').mul (hF₂_cont.sub hF_cont))).integrable (by norm_num)
  have hinner_eq : ⟪fisherEL hab hθ U (hlo ▸ hpos), W1p.value ψ₂ - W1p.value ψ⟫_ℝ =
      ∫ x in Ioo a b, -2 * (H x / F x - G x ^ 2 / (2 * F x ^ 2)) * (F₂ x - F x) := by
    rw [inner_lp_eq_intervalIntegral_ub hab.le, intervalIntegral_eq_setIntegral_Ioo_ub hab.le]
    refine integral_congr_ae ?_
    filter_upwards [fisherEL_ae hab hθ U (hlo ▸ hpos), Lp.coeFn_sub (W1p.value ψ₂) (W1p.value ψ),
      W1p.value_ae_eq_intervalRepresentativeL hab ψ₂,
      W1p.value_ae_eq_intervalRepresentativeL hab ψ] with x hel hsub hv2 hv1
    rw [hel, hsub, Pi.sub_apply, hv2, hv1, Wkp.derivIntervalRepresentativeL_def]
    dsimp only [F, F₂, G, H]; rw [hlo]
  have hconv_int : (∫ x in Ioo a b,
      (2 * (G x / F x) * ((W1p.gradient ψ₂ : ℝ → ℝ) x - G x) -
        (G x ^ 2 / F x ^ 2) * (F₂ x - F x))) ≤
      fisherFun hab ψ₂ - fisherFun hab ψ := by
    dsimp only [fisherFun]; rw [← integral_sub hi_f2 hi_f1]
    refine integral_mono_ae (hi_t1.sub hi_t2) (hi_f2.sub hi_f1) ?_
    filter_upwards [hG_ae] with x hGx
    rw [hGx]
    exact sq_div_sub_sq_div_ge (hF_pos x) (hF₂_pos x) (G x) ((W1p.gradient ψ₂ : ℝ → ℝ) x)
  have hlin_comb : (∫ x in Ioo a b,
      (2 * (G x / F x) * ((W1p.gradient ψ₂ : ℝ → ℝ) x - G x) -
        (G x ^ 2 / F x ^ 2) * (F₂ x - F x))) =
      ∫ x in Ioo a b, -2 * (H x / F x - G x ^ 2 / (2 * F x ^ 2)) * (F₂ x - F x) := by
    rw [integral_sub hi_t1 hi_t2]
    have hmul2 : (∫ x in Ioo a b, 2 * (G x / F x) * ((W1p.gradient ψ₂ : ℝ → ℝ) x - G x)) =
        2 * ∫ x in Ioo a b, (G x / F x) * ((W1p.gradient ψ₂ : ℝ → ℝ) x - G x) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hmul2, hibp_ioo]
    have h1 : 2 * (-∫ x in Ioo a b, (H x / F x - G x ^ 2 / F x ^ 2) * (F₂ x - F x)) =
        ∫ x in Ioo a b, -2 * (H x / F x - G x ^ 2 / F x ^ 2) * (F₂ x - F x) := by
      rw [mul_neg, ← neg_mul, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hq_mul : Integrable (fun x ↦ -2 * (H x / F x - G x ^ 2 / F x ^ 2) * (F₂ x - F x))
        (volume.restrict (Ioo a b)) :=
      ((hq_der_mem.integrable_mul (memLp_two_Ioo_of_continuous_ub
        (hF₂_cont.sub hF_cont))).const_mul (-2 : ℝ)).congr (.of_forall fun _ ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]; ring)
    rw [h1, ← integral_sub hq_mul hi_t2]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    simp only [div_eq_mul_inv]; ring
  rw [hinner_eq, ← hlin_comb]; exact hconv_int

/-- Evaluation of `⟪fisherEL hab hθ U _, θ_t⟫` along the strong heat equation
`θ_t = U_{xx} + μ v_x U` with homogeneous Neumann boundary conditions `U_x(a) = U_x(b) = 0`. -/
lemma inner_fisherEL_heat_rhs {a b θ_hat μ : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    {ψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hlo : Wkp.lowerOrder 1 U = ψ)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab ψ x)
    (ha : Wkp.derivIntervalRepresentativeL hab U ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab U ⟨b, right_mem_Icc.mpr hab.le⟩ = 0)
    {v_x : ℝ → ℝ} (hv_cont : Continuous v_x)
    (θ_t : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hθt : (θ_t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 U x 1 +
        μ * v_x x * W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x)) :
    ⟪fisherEL hab hθ U (hlo ▸ hpos), θ_t⟫_ℝ =
      -2 * (∫ x in Ioo a b,
        W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x) *
          (Wkp.iteratedGradient 1 U x 1 /
            W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x) -
            (Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x) /
              W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x)) ^ 2) ^ 2) -
        2 * μ * (∫ x in a..b, Wkp.iteratedGradient 1 U x 1 * v_x x) +
        μ * ∫ x in a..b,
          (Wkp.derivIntervalRepresentativeL hab U (projIcc a b hab.le x) ^ 2 /
            W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x)) * v_x x := by
  have := isFiniteMeasure_Ioo_ub a b
  let F : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x)
  let G : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U) (projIcc a b hab.le x)
  let H : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 U x 1
  have hF_pos : ∀ x, 0 < F x := fun x ↦ hθ.trans_le (hpos (projIcc a b hab.le x))
  have hF_cont : Continuous F :=
    (W1p.intervalRepresentativeL hab ψ).continuous.comp continuous_projIcc
  have hG_cont : Continuous G :=
    (W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U)).continuous.comp continuous_projIcc
  have hG_ae : (W1p.gradient ψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G := by
    rw [← hlo, ← Wkp.value_derivW1pL U]
    exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U)
  have hH_mem := memLp_iteratedGradient_one_ub U
  have hG_ac : AbsolutelyContinuousOnInterval G a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U)
  have hF_ac : AbsolutelyContinuousOnInterval F a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab ψ
  have hflux_ac : AbsolutelyContinuousOnInterval (fun x ↦ G x ^ 3 / F x ^ 2) a b :=
    ((hG_ac.mul (hG_ac.mul hG_ac)).congr fun x _ ↦ by simp only [Pi.mul_apply]; ring).fun_div
      ((hF_ac.mul hF_ac).congr fun x _ ↦ by simp only [Pi.mul_apply]; ring)
      fun x _ ↦ (pow_pos (hF_pos x) 2).ne'
  have hflux_der : ∀ᵐ x, x ∈ Ι a b →
      HasDerivAt (fun t ↦ G t ^ 3 / F t ^ 2)
        (3 * H x * (G x / F x) ^ 2 - 2 * F x * (G x / F x) ^ 4) x := by
    have hG_ae' := (ae_restrict_iff' measurableSet_Ioo).mp hG_ae
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 U),
      (ae_restrict_iff' measurableSet_Ioo).mp (Wkp.gradient_derivW1pL_ae U),
      W1p.ae_hasDerivAt_intervalRepresentativeL hab ψ, hG_ae', volume.ae_ne b] with
      x hdG hGH hdF hFG hxb hxI
    have hx_ioo : x ∈ Ioo a b := ⟨(uIoc_of_le hab.le ▸ hxI).1,
      lt_of_le_of_ne (uIoc_of_le hab.le ▸ hxI).2 hxb⟩
    have hdG' : HasDerivAt G (H x) x := by
      have h1 := hdG hxI; rw [hGH hx_ioo] at h1; exact h1
    have hdF' : HasDerivAt F (G x) x := by
      have h1 := hdF hxI; rw [hFG hx_ioo] at h1; exact h1
    refine ((hdG'.pow 3).div (hdF'.pow 2) (pow_pos (hF_pos x) 2).ne').congr_deriv ?_
    have hF0 : F x ≠ 0 := (hF_pos x).ne'
    simp only [Nat.add_one_sub_one, pow_one, Pi.pow_apply]; field_simp; ring
  have hflux_zero :
      ∫ x in Ioo a b, (3 * H x * (G x / F x) ^ 2 - 2 * F x * (G x / F x) ^ 4) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt hflux_ac hflux_der]
    have hGa : G a = 0 := by
      dsimp only [G]
      rw [projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le),
        ← Wkp.derivIntervalRepresentativeL_def, ha]
    have hGb : G b = 0 := by
      dsimp only [G]
      rw [projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le),
        ← Wkp.derivIntervalRepresentativeL_def, hb]
    rw [hGa, hGb]; ring
  have hi_diss : Integrable (fun x ↦ -2 * (F x * (H x / F x - (G x / F x) ^ 2) ^ 2))
      (volume.restrict (Ioo a b)) := by
    have hq_mem : MemLp (fun x ↦ H x / F x - (G x / F x) ^ 2) 2 (volume.restrict (Ioo a b)) :=
      (memLp_div_rep_ub hab hθ hH_mem (W1p.intervalRepresentativeL hab ψ) hpos).sub
        (memLp_two_Ioo_of_continuous_ub ((hG_cont.div hF_cont fun x ↦ (hF_pos x).ne').pow 2))
    obtain ⟨M_F, hM_F⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont.continuousOn
    refine (hq_mem.integrable_sq.const_mul (2 * max M_F 0)).mono'
      (((continuous_const : Continuous fun _ : ℝ ↦ (-2 : ℝ)).aestronglyMeasurable).mul
        (hF_cont.aestronglyMeasurable.mul (hq_mem.aestronglyMeasurable.pow 2))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (hF_pos x),
      abs_of_nonneg (sq_nonneg (H x / F x - (G x / F x) ^ 2)), show |(-2 : ℝ)| = 2 by norm_num]
    have hFx_le : F x ≤ max M_F 0 :=
      (le_abs_self (F x)).trans ((hM_F x (Ioo_subset_Icc_self hxI)).trans (le_max_left _ _))
    have h2_le : 2 * (F x * (H x / F x - (G x / F x) ^ 2) ^ 2) ≤
        2 * max M_F 0 * (H x / F x - (G x / F x) ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hFx_le (sq_nonneg (H x / F x - (G x / F x) ^ 2))
      linarith
    exact h2_le
  have hi_flx : Integrable (fun x ↦ 3 * H x * (G x / F x) ^ 2 - 2 * F x * (G x / F x) ^ 4)
      (volume.restrict (Ioo a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hflux_ac.intervalIntegrable_of_ae_hasDerivAt hflux_der)
  have hi_hv : Integrable (fun x ↦ 2 * μ * (H x * v_x x)) (volume.restrict (Ioo a b)) :=
    ((hH_mem.integrable_mul (memLp_two_Ioo_of_continuous_ub hv_cont)).const_mul (2 * μ)).congr
      (.of_forall fun _ ↦ rfl)
  have hi_gv : Integrable (fun x ↦ μ * ((G x ^ 2 / F x) * v_x x)) (volume.restrict (Ioo a b)) :=
    (memLp_two_Ioo_of_continuous_ub ((continuous_const : Continuous fun _ : ℝ ↦ μ).mul
      (((hG_cont.pow 2).div hF_cont fun x ↦ (hF_pos x).ne').mul hv_cont))).integrable (by norm_num)
  have hinner_pt : ⟪fisherEL hab hθ U (hlo ▸ hpos), θ_t⟫_ℝ =
      ∫ x in Ioo a b,
        (-2 * (F x * (H x / F x - (G x / F x) ^ 2) ^ 2) -
          (3 * H x * (G x / F x) ^ 2 - 2 * F x * (G x / F x) ^ 4) -
          2 * μ * (H x * v_x x) + μ * ((G x ^ 2 / F x) * v_x x)) := by
    rw [inner_lp_eq_intervalIntegral_ub hab.le, intervalIntegral_eq_setIntegral_Ioo_ub hab.le]
    refine integral_congr_ae ?_
    filter_upwards [fisherEL_ae hab hθ U (hlo ▸ hpos), hθt] with x hel htx
    rw [hel, htx, Wkp.derivIntervalRepresentativeL_def]
    dsimp only [F, G, H]; rw [hlo]
    have hF0 : W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x) ≠ 0 := (hF_pos x).ne'
    field_simp; ring
  have h12 : Integrable (fun x ↦ -2 * (F x * (H x / F x - (G x / F x) ^ 2) ^ 2) -
      (3 * H x * (G x / F x) ^ 2 - 2 * F x * (G x / F x) ^ 4)) (volume.restrict (Ioo a b)) :=
    hi_diss.sub hi_flx
  have h123 : Integrable (fun x ↦ -2 * (F x * (H x / F x - (G x / F x) ^ 2) ^ 2) -
      (3 * H x * (G x / F x) ^ 2 - 2 * F x * (G x / F x) ^ 4) - 2 * μ * (H x * v_x x))
      (volume.restrict (Ioo a b)) := h12.sub hi_hv
  rw [hinner_pt, integral_add h123 hi_gv, integral_sub h12 hi_hv, integral_sub hi_diss hi_flx,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hflux_zero, sub_zero,
    intervalIntegral_eq_setIntegral_Ioo_ub hab.le, intervalIntegral_eq_setIntegral_Ioo_ub hab.le]
  dsimp only [F, G, H]; rw [Wkp.derivIntervalRepresentativeL_def]

/-- `L²` contraction bound for forward Steklov averages on `(0, τ - h)`. -/
lemma steklov_l2_contraction {a b T h τ : ℝ} (hh : 0 < h) (_hhτ : h < τ) (_hτT : τ ≤ T)
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∫ s in Ioo 0 (τ - h), ‖(1 / h) • ∫ r in s..(s + h), g r‖ ^ 2 ≤
      ∫ r in Ioo 0 T, ‖g r‖ ^ 2 := by
  have := isFiniteMeasure_Ioo_ub 0 T
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable one_le_two
  have hg_sq : IntegrableOn (fun r ↦ ‖g r‖ ^ 2) (Ioo 0 T) volume := hg.norm.integrable_sq
  have hpt : ∀ s ∈ Ioo 0 (τ - h), ‖(1 / h) • ∫ r in s..(s + h), g r‖ ^ 2 ≤
      (1 / h) * ∫ r in Ioo 0 T, (Ioc s (s + h)).indicator (fun r ↦ ‖g r‖ ^ 2) r := by
    intro s hs
    have hsub : Ioc s (s + h) ⊆ Ioo 0 T :=
      fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.trans_lt (by linarith [hs.2])⟩
    have hsq_s : IntegrableOn (fun r ↦ ‖g r‖ ^ 2) (Ioc s (s + h)) volume := hg_sq.mono_set hsub
    have hnorm_s : IntegrableOn (fun r ↦ ‖g r‖) (Ioc s (s + h)) volume :=
      (hg_int.mono_set hsub).norm
    let M : ℝ := ∫ r in Ioc s (s + h), ‖g r‖
    have hcs : M ^ 2 ≤ h * ∫ r in Ioc s (s + h), ‖g r‖ ^ 2 := by
      have hnn : 0 ≤ ∫ r in Ioc s (s + h), (‖g r‖ - M / h) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hi1 : IntegrableOn (fun r ↦ 2 * (M / h) * ‖g r‖) (Ioc s (s + h)) volume :=
        hnorm_s.const_mul _
      have h12 : IntegrableOn (fun r ↦ ‖g r‖ ^ 2 - 2 * (M / h) * ‖g r‖) (Ioc s (s + h)) volume :=
        hsq_s.sub hi1
      have hi2 : IntegrableOn (fun _ : ℝ ↦ (M / h) ^ 2) (Ioc s (s + h)) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      simp_rw [show ∀ r, (‖g r‖ - M / h) ^ 2 =
        ‖g r‖ ^ 2 - 2 * (M / h) * ‖g r‖ + (M / h) ^ 2 from fun _ ↦ by ring] at hnn
      rw [MeasureTheory.integral_add h12 hi2, MeasureTheory.integral_sub hsq_s hi1,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
        MeasureTheory.measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hnn
      have hh0 : h ≠ 0 := hh.ne'
      have hmul := mul_nonneg hh.le hnn
      have hsimp : h * ((∫ r in Ioc s (s + h), ‖g r‖ ^ 2) - 2 * (M / h) * M +
          (M / h) ^ 2 * (s + h - s)) = h * (∫ r in Ioc s (s + h), ‖g r‖ ^ 2) - M ^ 2 := by
        field_simp; ring
      linarith
    have hle1 : ‖∫ r in Ioc s (s + h), g r‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _) 2
    have h_eq2 : (∫ r in Ioo 0 T, (Ioc s (s + h)).indicator (fun r ↦ ‖g r‖ ^ 2) r) =
        ∫ r in Ioc s (s + h), ‖g r‖ ^ 2 := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
    rw [intervalIntegral.integral_of_le (by linarith), norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow, h_eq2]
    calc (1 / h) ^ 2 * ‖∫ r in Ioc s (s + h), g r‖ ^ 2
        ≤ (1 / h) ^ 2 * (h * ∫ r in Ioc s (s + h), ‖g r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hle1.trans hcs) (sq_nonneg _)
      _ = (1 / h) * ∫ r in Ioc s (s + h), ‖g r‖ ^ 2 := by field_simp
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (Ioc p.1 (p.1 + h)).indicator (fun r ↦ ‖g r‖ ^ 2) p.2
  have hS_meas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + h} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd (continuous_fst.add continuous_const)).measurableSet
  have hΦ_eq : Φ = {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + h}.indicator (fun p ↦ ‖g p.2‖ ^ 2) := by
    ext ⟨s, r⟩; simp [Φ, Set.indicator_apply]
  have hΦ_int : Integrable Φ
      ((volume.restrict (Ioo 0 (τ - h))).prod (volume.restrict (Ioo 0 T))) := by
    have := isFiniteMeasure_Ioo_ub 0 (τ - h)
    rw [hΦ_eq]; exact (hg_sq.comp_snd (μ := volume.restrict (Ioo 0 (τ - h)))).indicator hS_meas
  have hbound_r : ∀ r ∈ Ioo 0 T, (∫ s in Ioo 0 (τ - h), Φ (s, r)) ≤ h * ‖g r‖ ^ 2 := by
    intro r _
    have hle_ind : ∀ s : ℝ, Φ (s, r) ≤ (Ico (r - h) r).indicator (fun _ ↦ ‖g r‖ ^ 2) s := by
      intro s; simp only [Φ, Set.indicator_apply, mem_Ioc, mem_Ico]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨by linarith, h1.1⟩
      · exact sq_nonneg _
      · exact le_rfl
    have hi_ico : Integrable ((Ico (r - h) r).indicator fun _ : ℝ ↦ ‖g r‖ ^ 2) volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
    calc (∫ s in Ioo 0 (τ - h), Φ (s, r))
        ≤ ∫ s in Ioo 0 (τ - h), (Ico (r - h) r).indicator (fun _ ↦ ‖g r‖ ^ 2) s :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
            hi_ico.integrableOn (.of_forall hle_ind)
      _ ≤ ∫ s, (Ico (r - h) r).indicator (fun _ ↦ ‖g r‖ ^ 2) s :=
          setIntegral_le_integral hi_ico
            (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      _ = h * ‖g r‖ ^ 2 := by
          rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.integral_const,
            MeasureTheory.measureReal_def, Measure.restrict_apply_univ, Real.volume_Ico,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  calc (∫ s in Ioo 0 (τ - h), ‖(1 / h) • ∫ r in s..(s + h), g r‖ ^ 2)
      ≤ ∫ s in Ioo 0 (τ - h), (1 / h) * ∫ r in Ioo 0 T, Φ (s, r) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (hΦ_int.integral_prod_left.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono hpt)
    _ = (1 / h) * ∫ r in Ioo 0 T, ∫ s in Ioo 0 (τ - h), Φ (s, r) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hΦ_int]
    _ ≤ (1 / h) * ∫ r in Ioo 0 T, h * ‖g r‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (.of_forall fun _ ↦ integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
          (hg_sq.const_mul h) ((ae_restrict_mem measurableSet_Ioo).mono hbound_r)) (by positivity)
    _ = ∫ r in Ioo 0 T, ‖g r‖ ^ 2 := by rw [MeasureTheory.integral_const_mul]; field_simp

private lemma memLp_two_Ioo_of_continuousOn {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_ub a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma steklov_back_continuousOn {a b T h τ : ℝ} (hh : 0 < h) (hhτ : h < τ) (hτT : τ ≤ T)
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (fun s ↦ (1 / h) • ∫ r in (s - h)..s, g r) (Icc h τ) := by
  have hprim := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    (hg.integrable one_le_two) ⟨le_rfl, (hh.trans hhτ).trans_le hτT |>.le⟩
  have hsub_eq : EqOn (fun s ↦ (1 / h) • ∫ r in (s - h)..s, g r)
      (fun s ↦ (1 / h) • ((∫ r in (0 : ℝ)..s, g r) - ∫ r in (0 : ℝ)..(s - h), g r)) (Icc h τ) := by
    intro s hs
    have h1 : IntervalIntegrable g volume 0 (s - h) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := s - h)
        (by linarith [hs.1])).mpr
        (IntegrableOn.mono_set (hg.integrable one_le_two) fun r hr ↦
          ⟨hr.1, by linarith [hr.2, hs.2, hτT]⟩)
    have h2 : IntervalIntegrable g volume (s - h) s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := s - h) (b := s)
        (sub_le_self s hh.le)).mpr
        (IntegrableOn.mono_set (hg.integrable one_le_two) fun r hr ↦
          ⟨by linarith [hs.1, hr.1], by linarith [hr.2, hs.2, hτT]⟩)
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  have hcont_diff : ContinuousOn
      (fun s ↦ (1 / h) • ((∫ r in (0 : ℝ)..s, g r) - ∫ r in (0 : ℝ)..(s - h), g r)) (Icc h τ) :=
    (continuousOn_const (c := 1 / h)).smul ((hprim.mono (Icc_subset_Icc hh.le hτT)).sub
      (hprim.comp (continuous_sub_right h).continuousOn fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2, hτT]⟩))
  exact hcont_diff.congr hsub_eq

private lemma steklov_back_tendsto_of_continuous {a b T τ : ℝ} (_hτ : 0 < τ) (hτT : τ ≤ T)
    {E φ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hE : MemLp E 2 (volume.restrict (Ioo 0 T)))
    (hφ_cs : HasCompactSupport φ) (hφ_cont : Continuous φ) (hφ_lp : MemLp φ 2 volume) :
    Tendsto (fun h ↦ ∫ s in Ioo h τ, ⟪E s, (1 / h) • ∫ r in (s - h)..s, φ r⟫_ℝ)
      (𝓝[>] 0) (𝓝 (∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ)) := by
  have := isFiniteMeasure_Ioo_ub 0 T
  have hφ_uc : UniformContinuous φ := hφ_cs.uniformContinuous_of_continuous hφ_cont
  obtain ⟨M0, hM0⟩ := hφ_cs.exists_bound_of_continuous hφ_cont
  let M_φ : ℝ := max M0 0
  have hM_φ : ∀ r, ‖φ r‖ ≤ M_φ := fun r ↦ (hM0 r).trans (le_max_left _ _)
  let F_dom : ℝ → ℝ := (Ioo 0 τ).indicator (fun s ↦ ‖E s‖ * M_φ)
  have hdom_int : Integrable F_dom volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (Integrable.mul_const
        (IntegrableOn.mono_set (hE.norm.integrable one_le_two) (Ioo_subset_Ioo_right hτT)) M_φ)
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence F_dom ?_ ?_ hdom_int ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr ?_).aestronglyMeasurable
    by_cases hhτ : h < τ
    · have hsub : Ioo h τ ⊆ Ioo 0 T := fun s hs ↦ ⟨hh.trans hs.1, hs.2.trans_le hτT⟩
      have hAm : MemLp (fun s ↦ (1 / h) • ∫ r in (s - h)..s, φ r) 2
          (volume.restrict (Ioo h τ)) :=
        memLp_two_Ioo_of_continuousOn
          (steklov_back_continuousOn hh hhτ hτT (hφ_lp.restrict (Ioo 0 T)))
      have hEm : MemLp E 2 (volume.restrict (Ioo h τ)) :=
        MemLp.mono_measure (Measure.restrict_mono hsub le_rfl) hE
      exact (hEm.norm.integrable_mul hAm.norm).mono'
        (hEm.aestronglyMeasurable.inner hAm.aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    · push Not at hhτ; rw [Ioo_eq_empty_of_le hhτ]; exact integrableOn_empty
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    filter_upwards with s
    by_cases hs1 : s ∈ Ioo h τ
    · have hs2 : s ∈ Ioo 0 τ := ⟨hh.trans hs1.1, hs1.2⟩
      dsimp only [F_dom]
      rw [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        intervalIntegral.integral_of_le (by linarith)]
      calc (1 / h) * ‖∫ r in Ioc (s - h) s, φ r‖
          ≤ (1 / h) * ∫ r in Ioc (s - h) s, M_φ :=
            mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans
              (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
                (.of_forall hM_φ))) (by positivity)
        _ = M_φ := by
            rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
              Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
              smul_eq_mul]
            have hh0 : h ≠ 0 := hh.ne'; field_simp; ring
    · rw [Set.indicator_of_notMem hs1, norm_zero]
      dsimp only [F_dom]
      by_cases hs2 : s ∈ Ioo 0 τ
      · rw [Set.indicator_of_mem hs2]; positivity
      · rw [Set.indicator_of_notMem hs2]
  · filter_upwards with s
    by_cases hs : s ∈ Ioo 0 τ
    · rw [Metric.tendsto_nhds]; intro ε hε
      let η : ℝ := ε / (‖E s‖ + 1)
      have hη : 0 < η := by positivity
      obtain ⟨γ, hγ, hγ_uc⟩ := Metric.uniformContinuous_iff.mp hφ_uc η hη
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hs.1 hγ)))
        self_mem_nhdsWithin] with h ⟨hh_min, (hh : 0 < h)⟩
      have hh_s : h < s := lt_of_lt_of_le hh_min (min_le_left _ _)
      have hh_γ : h < γ := lt_of_lt_of_le hh_min (min_le_right _ _)
      have hs_mem : s ∈ Ioo h τ := ⟨hh_s, hs.2⟩
      rw [Set.indicator_of_mem hs_mem, Set.indicator_of_mem hs, Real.dist_eq, ← inner_sub_right]
      have hsub_eq : ((1 / h) • ∫ r in (s - h)..s, φ r) - φ s =
          (1 / h) • ∫ r in Ioc (s - h) s, (φ r - φ s) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_sub
            (hφ_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)),
          MeasureTheory.integral_const, MeasureTheory.measureReal_def, Measure.restrict_apply_univ,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_sub_cancel, smul_sub, smul_smul,
          one_div, inv_mul_cancel₀ hh.ne', one_smul]
      have hle_norm : ‖((1 / h) • ∫ r in (s - h)..s, φ r) - φ s‖ ≤ η := by
        rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hi_diff : IntegrableOn (fun r ↦ ‖φ r - φ s‖) (Ioc (s - h) s) volume :=
          ((hφ_cont.sub continuous_const).norm.continuousOn
            (s := Icc (s - h) s)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hle_int : ‖∫ r in Ioc (s - h) s, (φ r - φ s)‖ ≤ h * η := by
          calc ‖∫ r in Ioc (s - h) s, (φ r - φ s)‖
              ≤ ∫ r in Ioc (s - h) s, η :=
                (MeasureTheory.norm_integral_le_integral_norm _).trans
                  (integral_mono_ae hi_diff
                    (integrableOn_const
                      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
                    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
                      dsimp only; rw [← dist_eq_norm]
                      exact (hγ_uc (by
                        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])).le))
            _ = h * η := by
                rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
                  Measure.restrict_apply_univ, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
        calc (1 / h) * ‖∫ r in Ioc (s - h) s, (φ r - φ s)‖
            ≤ (1 / h) * (h * η) := mul_le_mul_of_nonneg_left hle_int (by positivity)
          _ = η := by field_simp
      calc |⟪E s, ((1 / h) • ∫ r in (s - h)..s, φ r) - φ s⟫_ℝ|
          ≤ ‖E s‖ * ‖((1 / h) • ∫ r in (s - h)..s, φ r) - φ s‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖E s‖ * η := mul_le_mul_of_nonneg_left hle_norm (norm_nonneg _)
        _ < ε := by
            dsimp only [η]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (E s)]
    · exact tendsto_const_nhds.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
          have hns : s ∉ Ioo h τ := fun h1 ↦ hs ⟨hh.trans h1.1, h1.2⟩
          dsimp only; rw [Set.indicator_of_notMem hns, Set.indicator_of_notMem hs])

/-- Convergence as `h → 0⁺` of Steklov-averaged inner products
`(1/h) ∫_0^{τ-h} ⟪E(s+h), ∫_s^{s+h} u'(r) dr⟫ ds → ∫_0^τ ⟪E(s), u'(s)⟫ ds`
for `E, u' ∈ L²(0, T; L²(a, b))`. -/
lemma steklov_inner_tendsto {a b T τ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    {E u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hE : MemLp E 2 (volume.restrict (Ioo 0 T)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo 0 (τ - h), ⟪E (s + h), ∫ r in s..(s + h), u' r⟫_ℝ)
      (𝓝[>] 0) (𝓝 (∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ)) := by
  have := isFiniteMeasure_Ioo_ub 0 T
  let H := Lp ℝ 2 (volume.restrict (Ioo a b))
  let A : ℝ → (ℝ → H) → ℝ → H := fun h g s ↦ (1 / h) • ∫ r in (s - h)..s, g r
  have hshift : ∀ h : ℝ,
      (1 / h) * ∫ s in Ioo 0 (τ - h), ⟪E (s + h), ∫ r in s..(s + h), u' r⟫_ℝ =
      ∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ := fun h ↦ by
    let F : ℝ → ℝ :=
      (Ioo 0 (τ - h)).indicator (fun s ↦ ⟪E (s + h), (1 / h) • ∫ r in s..(s + h), u' r⟫_ℝ)
    have hF_sub : (fun s ↦ F (s - h)) = (Ioo h τ).indicator (fun s ↦ ⟪E s, A h u' s⟫_ℝ) := by
      ext s; simp only [F, A, Set.indicator_apply, mem_Ioo, sub_add_cancel]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rfl
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← hF_sub, integral_sub_right_eq_self F h, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [F, Set.indicator_apply]; split_ifs <;> simp [inner_smul_right]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_E : ℝ := Real.sqrt (∫ s in Ioo 0 T, ‖E s‖ ^ 2)
  have hCE_nn : 0 ≤ C_E := Real.sqrt_nonneg _
  let δ : ℝ := (ε / 2) / (2 * C_E + 1)
  have hδ : 0 < δ := by positivity
  have hu'_ind : MemLp ((Ioo 0 T).indicator u') 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hu'
  obtain ⟨φ, hφ_cs, hφ_err, hφ_cont, hφ_lp⟩ :=
    MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hu'_ind (ENNReal.ofReal_pos.mpr hδ).ne'
  have hφ_mem : MemLp φ 2 (volume.restrict (Ioo 0 T)) := hφ_lp.restrict (Ioo 0 T)
  have hφ_l2 : ∫ r in Ioo 0 T, ‖u' r - φ r‖ ^ 2 ≤ δ ^ 2 := by
    have hmem_diff : MemLp (u' - φ) 2 (volume.restrict (Ioo 0 T)) := hu'.sub hφ_mem
    have hle : eLpNorm (u' - φ) 2 (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal δ := by
      calc eLpNorm (u' - φ) 2 (volume.restrict (Ioo 0 T))
          = eLpNorm ((Ioo 0 T).indicator u' - φ) 2 (volume.restrict (Ioo 0 T)) :=
            eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by simp [hr])
        _ ≤ eLpNorm ((Ioo 0 T).indicator u' - φ) 2 volume := eLpNorm_restrict_le _ _ _ _
        _ ≤ ENNReal.ofReal δ := hφ_err
    have heq_sub : (∫ r in Ioo 0 T, ‖u' r - φ r‖ ^ 2) = ∫ r in Ioo 0 T, ‖(u' - φ) r‖ ^ 2 := rfl
    rw [heq_sub, ← hmem_diff.norm_toLp_sq]
    have hle_real : ‖hmem_diff.toLp (u' - φ)‖ ≤ δ := by
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hδ.le)
    nlinarith [norm_nonneg (hmem_diff.toLp (u' - φ))]
  have hφ_tend := steklov_back_tendsto_of_continuous hτ hτT hE hφ_cs hφ_cont hφ_lp
  have hcs_err : ∀ {S : Set ℝ} (hST : S ⊆ Ioo 0 T)
      (g : ℝ → H) (hg : MemLp g 2 (volume.restrict (Ioo 0 T))),
      |∫ s in S, ⟪E s, g s⟫_ℝ| ≤ C_E * Real.sqrt (∫ s in S, ‖g s‖ ^ 2) := by
    intro S hST g hg
    have hES := MemLp.mono_measure (Measure.restrict_mono hST le_rfl) hE
    have hgS := MemLp.mono_measure (Measure.restrict_mono hST le_rfl) hg
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hES.norm hgS.norm
    have hE_le : ∫ s in S, ‖E s‖ ^ 2 ≤ C_E ^ 2 := by
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set hE.norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ h ↦ hST h)
    have habs : |∫ s in S, ⟪E s, g s⟫_ℝ| ≤ ∫ s in S, ‖E s‖ * ‖g s‖ :=
      abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          (hES.norm.integrable_mul hgS.norm) (.of_forall fun s ↦ abs_real_inner_le_norm _ _))
    have hsq_bound : (∫ s in S, ‖E s‖ * ‖g s‖) ^ 2 ≤
        (C_E * Real.sqrt (∫ s in S, ‖g s‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg (μ := volume.restrict S) fun _ ↦ sq_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_right hE_le
        (integral_nonneg (μ := volume.restrict S) fun _ ↦ sq_nonneg _))
    exact habs.trans (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2
  have herr_lim : |∫ s in Ioo 0 τ, ⟪E s, u' s - φ s⟫_ℝ| ≤ C_E * δ := by
    calc |∫ s in Ioo 0 τ, ⟪E s, u' s - φ s⟫_ℝ|
        ≤ C_E * Real.sqrt (∫ s in Ioo 0 τ, ‖u' s - φ s‖ ^ 2) :=
          hcs_err (Ioo_subset_Ioo_right hτT) (u' - φ) (hu'.sub hφ_mem)
      _ ≤ C_E * Real.sqrt (δ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((setIntegral_mono_set
            (hu'.sub hφ_mem).norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right hτT h)).trans hφ_l2)) hCE_nn
      _ = C_E * δ := by rw [Real.sqrt_sq hδ.le]
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hτ)) (inter_mem
    (Metric.tendsto_nhds.mp hφ_tend (ε / 2) (half_pos hε)) self_mem_nhdsWithin)] with
    h ⟨hhτ, hφ_close, (hh : 0 < h)⟩
  change dist (∫ s in Ioo h τ, ⟪E s, (1 / h) • ∫ r in (s - h)..s, φ r⟫_ℝ)
    (∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) < ε / 2 at hφ_close
  rw [hshift h, Real.dist_eq]
  have hsub_s : Ioo h τ ⊆ Ioo 0 T := fun s hs ↦ ⟨hh.trans hs.1, hs.2.trans_le hτT⟩
  have hsub1 : (∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ) - ∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ =
      ∫ s in Ioo h τ, ⟪E s, A h (u' - φ) s⟫_ℝ := by
    have hiA : ∀ g : ℝ → H, MemLp g 2 (volume.restrict (Ioo 0 T)) →
        IntegrableOn (fun s ↦ ⟪E s, A h g s⟫_ℝ) (Ioo h τ) volume := fun g hg ↦ by
      have hAm : MemLp (A h g) 2 (volume.restrict (Ioo h τ)) :=
        memLp_two_Ioo_of_continuousOn (steklov_back_continuousOn hh hhτ hτT hg)
      have hEm : MemLp E 2 (volume.restrict (Ioo h τ)) :=
        MemLp.mono_measure (Measure.restrict_mono hsub_s le_rfl) hE
      exact (hEm.norm.integrable_mul hAm.norm).mono'
        (hEm.aestronglyMeasurable.inner hAm.aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    rw [← MeasureTheory.integral_sub (hiA u' hu') (hiA φ hφ_mem)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [A, Pi.sub_apply]
    have hi1 : IntervalIntegrable u' volume (s - h) s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := s - h) (b := s)
        (sub_le_self s hh.le)).mpr
        (IntegrableOn.mono_set (hu'.integrable one_le_two) fun r hr ↦
          ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hτT, hr.2]⟩)
    have hi2 : IntervalIntegrable φ volume (s - h) s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := s - h) (b := s)
        (sub_le_self s hh.le)).mpr
        (IntegrableOn.mono_set (hφ_mem.integrable one_le_two) fun r hr ↦
          ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hτT, hr.2]⟩)
    rw [intervalIntegral.integral_sub hi1 hi2, smul_sub, inner_sub_right]
  have hsub2 : (∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ =
      -∫ s in Ioo 0 τ, ⟪E s, u' s - φ s⟫_ℝ := by
    have hiE : ∀ g : ℝ → H, MemLp g 2 (volume.restrict (Ioo 0 T)) →
        IntegrableOn (fun s ↦ ⟪E s, g s⟫_ℝ) (Ioo 0 τ) volume := fun g hg ↦ by
      have hEs := MemLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hτT) le_rfl) hE
      have hgs := MemLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hτT) le_rfl) hg
      exact (hEs.norm.integrable_mul hgs.norm).mono'
        (hEs.aestronglyMeasurable.inner hgs.aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    rw [← neg_sub, ← MeasureTheory.integral_sub (hiE u' hu') (hiE φ hφ_mem)]
    congr 1; exact integral_congr_ae (.of_forall fun s ↦ by simp [inner_sub_right])
  have hst_sq : ∫ s in Ioo h τ, ‖A h (u' - φ) s‖ ^ 2 ≤ δ ^ 2 := by
    let F : ℝ → ℝ :=
      (Ioo 0 (τ - h)).indicator (fun s ↦ ‖(1 / h) • ∫ r in s..(s + h), (u' - φ) r‖ ^ 2)
    have hF_sub : (fun s ↦ F (s - h)) = (Ioo h τ).indicator (fun s ↦ ‖A h (u' - φ) s‖ ^ 2) := by
      ext s; simp only [F, A, Set.indicator_apply, mem_Ioo, sub_add_cancel]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rfl
    have heq_shift : (∫ s in Ioo h τ, ‖A h (u' - φ) s‖ ^ 2) =
        ∫ s in Ioo 0 (τ - h), ‖(1 / h) • ∫ r in s..(s + h), (u' - φ) r‖ ^ 2 := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← hF_sub, integral_sub_right_eq_self F h]
    rw [heq_shift]
    exact (steklov_l2_contraction hh hhτ hτT (hu'.sub hφ_mem)).trans hφ_l2
  have herr_h : |∫ s in Ioo h τ, ⟪E s, A h (u' - φ) s⟫_ℝ| ≤ C_E * δ := by
    let g_ext : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) :=
      (Ioo h τ).indicator (fun s ↦ (1 / h) • ∫ r in (s - h)..s, (u' - φ) r)
    have hg_mem : MemLp g_ext 2 (volume.restrict (Ioo 0 T)) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict_of_subset hsub_s]
      exact memLp_two_Ioo_of_continuousOn (steklov_back_continuousOn hh hhτ hτT (hu'.sub hφ_mem))
    have heq_g : (∫ s in Ioo h τ, ⟪E s, A h (u' - φ) s⟫_ℝ) = ∫ s in Ioo h τ, ⟪E s, g_ext s⟫_ℝ :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [g_ext, A, hs]
    have hsq_g : (∫ s in Ioo h τ, ‖g_ext s‖ ^ 2) = ∫ s in Ioo h τ, ‖A h (u' - φ) s‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [g_ext, A, hs]
    rw [heq_g]
    calc |∫ s in Ioo h τ, ⟪E s, g_ext s⟫_ℝ|
        ≤ C_E * Real.sqrt (∫ s in Ioo h τ, ‖g_ext s‖ ^ 2) := hcs_err hsub_s g_ext hg_mem
      _ ≤ C_E * Real.sqrt (δ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsq_g ▸ hst_sq)) hCE_nn
      _ = C_E * δ := by rw [Real.sqrt_sq hδ.le]
  have htri : |(∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ| ≤
      |∫ s in Ioo h τ, ⟪E s, A h (u' - φ) s⟫_ℝ| +
        dist (∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) (∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) +
      |∫ s in Ioo 0 τ, ⟪E s, u' s - φ s⟫_ℝ| := by
    have hsplit : (∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ =
        ((∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ) - ∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) +
          ((∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) +
          ((∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ) := by ring
    rw [hsplit, Real.dist_eq]
    calc |((∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ) - ∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) +
            ((∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) +
            ((∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ)|
        ≤ |((∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ) - ∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) +
            ((∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ)| +
          |(∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ| := abs_add_le _ _
      _ ≤ |(∫ s in Ioo h τ, ⟪E s, A h u' s⟫_ℝ) - ∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ| +
          |(∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ| +
          |(∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) - ∫ s in Ioo 0 τ, ⟪E s, u' s⟫_ℝ| := by
            gcongr; exact abs_add_le _ _
      _ = _ := by rw [hsub1, hsub2, abs_neg]
  have h2C : 2 * C_E * δ < ε / 2 := by
    dsimp only [δ]
    have hpos_den : 0 < 2 * C_E + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos_den]
    nlinarith
  change dist (∫ s in Ioo h τ, ⟪E s, A h φ s⟫_ℝ) (∫ s in Ioo 0 τ, ⟪E s, φ s⟫_ℝ) < ε / 2
    at hφ_close
  linarith

end FisherEvolution

end Papers.arxiv_2303_12522
