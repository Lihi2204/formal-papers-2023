module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v1),
   https://arxiv.org/abs/2301.04935v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.Appendix
public import Papers.arxiv_2301_04935.Model
public import Papers.arxiv_2301_04935.Stochastic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Convex Convergence Rates for `ProxSPS`

Expected-value recursion and convergence rates for stochastic proximal Polyak step-size iterations
on composite objectives `TauCeti.compositeObj f φ` with convex sample losses `fLoss · s`, `L`-smooth
mean objective `f`, and `lam`-strongly convex regularizer `φ` on separable real Hilbert spaces:

* Variance decomposition `integral_norm_sub_sq_eq_sub_norm_sq` and characterization
  `hasGradNoise_iff_integral_norm_sq_le` of `HasGradNoise` via the second-moment bound
  `∫ s, ‖gLoss x s‖ ^ 2 ∂P ≤ ‖g x‖ ^ 2 + β` under unbiasedness.
* Inductive iterate second-moment and composite-suboptimality integrability together with the
  one-step expectation recursion (`convexSmooth_integrable_and_recursion`,
  `convexSmooth_recursion`).
* `O((1 + log K) / (lam * K))` uniform-average suboptimality rate for `lam > 0` and decaying step
  sizes `α k = (lam * (k + k₀))⁻¹` (`convexSmooth_stronglyConvex_decay_rate`).
* `O((1 + log K) / √K)` step-weighted average suboptimality rate for `lam = 0` and decaying step
  sizes `α k = α₀ / √(k + 1)` (`convexSmooth_convex_decay_rate`).
* Linear convergence of expected squared distance to a noise neighborhood of radius
  `θ * β * α₀ / (μ_f + 2 * lam)` under `μ_f`-strong convexity of `f` with `0 < μ_f + 2 * lam` and
  constant step size `α₀` (`convexSmooth_stronglyConvex_const_rate`).

## Main declarations

* `Papers.arxiv_2301_04935.integral_norm_sub_sq_eq_sub_norm_sq`,
  `Papers.arxiv_2301_04935.hasGradNoise_iff_integral_norm_sq_le`
* `Papers.arxiv_2301_04935.convexSmooth_integrable_and_recursion`,
  `Papers.arxiv_2301_04935.convexSmooth_recursion`
* `Papers.arxiv_2301_04935.convexSmooth_stronglyConvex_decay_rate`,
  `Papers.arxiv_2301_04935.convexSmooth_convex_decay_rate`,
  `Papers.arxiv_2301_04935.convexSmooth_stronglyConvex_const_rate`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v1`: Section 4.3.2 (`asum:gradient-noise` second-moment remark and
`thm:convex-smooth-reg` with `eqn:main-recursion-reg`, `item-a:convex-smooth-reg`,
`eqn:strong-conv-decay-reg`, `item-b:convex-smooth-reg`, `eqn:conv-decay-reg`,
`item-c:convex-smooth-reg`, `eqn:strong-conv-cst-reg`) and Appendix A.2 (proof of
`thm:convex-smooth-reg`). Composite objectives reuse `TauCeti.compositeObj`.

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Bounded gradient noise and second-moment equivalence -/

section GradientNoiseRemark

/-- Variance identity for unbiased stochastic gradient estimators: if `∫ s, gLoss x s ∂P = g x`
and `s ↦ ‖gLoss x s‖ ^ 2` is `P`-integrable, then `s ↦ ‖gLoss x s - g x‖ ^ 2` is `P`-integrable
with integral `(∫ s, ‖gLoss x s‖ ^ 2 ∂P) - ‖g x‖ ^ 2`. -/
theorem integral_norm_sub_sq_eq_sub_norm_sq {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {gLoss : E → 𝒮 → E} {g : E → E} {x : E}
    (hmean : ∫ s, gLoss x s ∂P = g x) (hsq : Integrable (fun s ↦ ‖gLoss x s‖ ^ 2) P) :
    Integrable (fun s ↦ ‖gLoss x s - g x‖ ^ 2) P ∧
      ∫ s, ‖gLoss x s - g x‖ ^ 2 ∂P = (∫ s, ‖gLoss x s‖ ^ 2 ∂P) - ‖g x‖ ^ 2 := by
  by_cases hE : CompleteSpace E
  · by_cases hint : Integrable (gLoss x) P
    · have hinner_int : Integrable (fun s ↦ ⟪gLoss x s, g x⟫) P := by
        simpa only [real_inner_comm (g x), innerSL_apply_apply] using
          (innerSL ℝ (g x)).integrable_comp hint
      have hinner_eq : ∫ s, ⟪gLoss x s, g x⟫ ∂P = ‖g x‖ ^ 2 := by
        have hc := (innerSL ℝ (g x)).integral_comp_comm hint
        simp only [innerSL_apply_apply, hmean, real_inner_self_eq_norm_sq] at hc
        simpa only [real_inner_comm (g x)] using hc
      have hexp : (fun s ↦ ‖gLoss x s - g x‖ ^ 2) =
          fun s ↦ ‖gLoss x s‖ ^ 2 - 2 * ⟪gLoss x s, g x⟫ + ‖g x‖ ^ 2 := by
        ext s
        exact norm_sub_sq_real (gLoss x s) (g x)
      have hsub_int : Integrable (fun s ↦ ‖gLoss x s‖ ^ 2 - 2 * ⟪gLoss x s, g x⟫) P :=
        hsq.sub (hinner_int.const_mul 2)
      have hc_int : Integrable (fun _ : 𝒮 ↦ ‖g x‖ ^ 2) P := integrable_const (‖g x‖ ^ 2)
      refine ⟨by rw [hexp]; exact hsub_int.add hc_int, ?_⟩
      rw [hexp, integral_add hsub_int hc_int, integral_sub hsq (hinner_int.const_mul 2),
        integral_const_mul, hinner_eq]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul]
      ring
    · have hg0 : g x = 0 := by rw [← hmean, integral_undef hint]
      simp [hg0, hsq]
  · have hg0 : g x = 0 := by
      rw [← hmean, integral_of_not_completeSpace hE]
    simp [hg0, hsq]

/-- Equivalence of `HasGradNoise P gLoss g β` with nonnegativity `0 ≤ β` and the second-moment
bound `∫ s, ‖gLoss x s‖ ^ 2 ∂P ≤ ‖g x‖ ^ 2 + β` when `gLoss x` has mean `g x` and integrable
squared norm under `P` for every `x`. -/
theorem hasGradNoise_iff_integral_norm_sq_le {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {gLoss : E → 𝒮 → E} {g : E → E} {β : ℝ}
    (hmean : ∀ x : E, ∫ s, gLoss x s ∂P = g x)
    (hsq : ∀ x : E, Integrable (fun s ↦ ‖gLoss x s‖ ^ 2) P) :
    HasGradNoise P gLoss g β ↔
      0 ≤ β ∧ ∀ x : E, ∫ s, ‖gLoss x s‖ ^ 2 ∂P ≤ ‖g x‖ ^ 2 + β := by
  rw [hasGradNoise_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  obtain ⟨hint, heq⟩ := integral_norm_sub_sq_eq_sub_norm_sq (hmean x) (hsq x)
  rw [heq]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hint, by linarith⟩⟩

end GradientNoiseRemark

/-! ### Subdomain convexity, measurability, and Fubini integrability helpers -/

section Helpers

private lemma half_mul_norm_sub_sq_le_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {τ : ℝ} {h : E → ℝ} (hh : StrongConvexOn D τ h)
    {xStar : E} (hxStar : xStar ∈ D) (hmin : IsMinOn h D xStar) {x : E} (hx : x ∈ D) :
    (τ / 2) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * ((τ / 2) * ‖x - xStar‖ ^ 2) ≤ h x - h xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • xStar + t • x ∈ D :=
      hh.1 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hconv := hh.2 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_y : h xStar ≤ h ((1 - t) • xStar + t • x) := hmin hmem
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hconv
    have hmul : t * ((1 - t) * ((τ / 2) * ‖x - xStar‖ ^ 2)) ≤ t * (h x - h xStar) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((τ / 2) * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * ((τ / 2) * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

private lemma strongConvexOn_compositeReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ_f lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : StrongConvexOn univ μ_f f) (hφ : IsPhiAssum lam φ) :
    StrongConvexOn {y : E | φ y ≠ ⊤} (μ_f + lam) (TauCeti.compositeObj f φ) := by
  have hφ_sc : StrongConvexOn {y : E | φ y ≠ ⊤} lam (fun y ↦ (φ y).toReal) :=
    (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hφ.isProper.ne_bot).1
      hφ.isStronglyConvex
  refine ⟨hφ_sc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hφ_sc.2 hx hy ha hb hab
  simp only [TauCeti.compositeObj_def, smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma convexOn_compositeReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : ConvexOn ℝ univ f) (hφ : IsPhiAssum lam φ) :
    ConvexOn ℝ {y : E | φ y ≠ ⊤} (TauCeti.compositeObj f φ) := by
  have hsc := strongConvexOn_compositeReal (strongConvexOn_zero.2 hf) hφ
  refine ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := hsc.2 hx hy ha hb hab
  have hnn : 0 ≤ ((0 + lam) / 2) * (a * b) * ‖x - y‖ ^ 2 := by
    have hlam := hφ.nonneg
    positivity
  simp only [smul_eq_mul] at h2 ⊢
  linarith

private lemma measurable_compositeReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {lam L : ℝ} {f : E → ℝ} {gradF : E → E} {φ : E → EReal}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hφ : IsPhiAssum lam φ) :
    Measurable (TauCeti.compositeObj f φ) := by
  have heq : TauCeti.compositeObj f φ = fun z ↦ f z + (φ z).toReal :=
    funext (TauCeti.compositeObj_def f φ)
  rw [heq]
  exact hf.continuous.measurable.add hφ.lsc.measurable.ereal_toReal

private lemma integrable_comp_of_indepFun_of_norm_le_add_mul_sq
    {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [BorelSpace E]
    {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} (hhm : Measurable h) (hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P)
    {x₀ : E} {A B : ℝ}
    (hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤ A + B * ‖x - x₀‖ ^ 2)
    (hX2 : Integrable (fun ω ↦ ‖X ω - x₀‖ ^ 2) μ) :
    Integrable (fun ω ↦ h (X ω, Y ω)) μ := by
  have hφ : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod P := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY.map_eq]
  have h_aesm_norm : AEStronglyMeasurable (fun x : E ↦ ∫ s, ‖h (x, s)‖ ∂P) (μ.map X) :=
    hhm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have h_cont : Continuous (fun x : E ↦ A + B * ‖x - x₀‖ ^ 2) := by fun_prop
  have h_dom : Integrable (fun x : E ↦ A + B * ‖x - x₀‖ ^ 2) (μ.map X) :=
    (integrable_map_measure h_cont.measurable.aestronglyMeasurable hX.aemeasurable).2
      ((integrable_const A).add (hX2.const_mul B))
  have h_prod : Integrable h ((μ.map X).prod P) := by
    refine (integrable_prod_iff hhm.aestronglyMeasurable).2 ⟨Eventually.of_forall hh_int, ?_⟩
    exact h_dom.mono' h_aesm_norm (Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ ∫ s, ‖h (x, s)‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      exact hh_le x)
  rw [← hmap] at h_prod
  exact (integrable_map_measure hhm.aestronglyMeasurable hφ).1 h_prod

private lemma integral_abs_fLoss_le {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒮]
    {P : Measure 𝒮} [IsProbabilityMeasure P] {L β : ℝ} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E}
    {f : E → ℝ} {gradF : E → E}
    (hnoise : HasGradNoise P gLoss gradF β)
    (hgLoss_meas : Measurable (Function.uncurry gLoss))
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (xStar : E) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : E, ∫ s, |fLoss x s| ∂P ≤ A + B * ‖x - xStar‖ ^ 2 := by
  have hg_meas : Measurable (fun s ↦ gLoss xStar s) :=
    hgLoss_meas.comp (measurable_const.prodMk measurable_id)
  have hg_sq_int : Integrable (fun s ↦ ‖gLoss xStar s‖ ^ 2) P := by
    have hdom : Integrable (fun s ↦ 2 * ‖gLoss xStar s - gradF xStar‖ ^ 2 +
        2 * ‖gradF xStar‖ ^ 2) P :=
      ((hnoise.2 xStar).1.const_mul 2).add (integrable_const _)
    refine hdom.mono' (hg_meas.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri := norm_add_le (gLoss xStar s - gradF xStar) (gradF xStar)
    rw [sub_add_cancel] at htri
    nlinarith [sq_nonneg (‖gLoss xStar s - gradF xStar‖ - ‖gradF xStar‖),
      norm_nonneg (gLoss xStar s)]
  let A₀ : ℝ := f xStar + (1 / 2) * ‖gradF xStar‖ ^ 2 +
    2 * (∫ s, |fLoss xStar s| ∂P) + ∫ s, ‖gLoss xStar s‖ ^ 2 ∂P
  refine ⟨max A₀ 0, 3 / 2 + L / 2, le_max_right _ _, by linarith [hf.nonneg], fun x ↦ ?_⟩
  have habs_split : ∀ z : ℝ, |z| = z + 2 * max (-z) 0 := fun z ↦ by
    rcases le_total z 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.2 h)]; ring
  have hpos_int : Integrable (fun s ↦ max (-fLoss x s) 0) P := by
    have heq : (fun s ↦ max (-fLoss x s) 0) = fun s ↦ (|fLoss x s| - fLoss x s) / 2 := by
      ext s
      linarith [habs_split (fLoss x s)]
    rw [heq]
    exact ((hfLoss_int x).abs.sub (hfLoss_int x)).div_const 2
  have h12_int : Integrable (fun s ↦ |fLoss xStar s| + (1 / 2) * ‖gLoss xStar s‖ ^ 2) P :=
    (hfLoss_int xStar).abs.add (hg_sq_int.const_mul (1 / 2))
  have hrhs_int : Integrable (fun s ↦ |fLoss xStar s| + (1 / 2) * ‖gLoss xStar s‖ ^ 2 +
      (1 / 2) * ‖x - xStar‖ ^ 2) P :=
    h12_int.add (integrable_const _)
  have hpt : ∀ s : 𝒮, max (-fLoss x s) 0 ≤
      |fLoss xStar s| + (1 / 2) * ‖gLoss xStar s‖ ^ 2 + (1 / 2) * ‖x - xStar‖ ^ 2 := by
    intro s
    have hcv := (hfLoss_conv s).add_inner_le_of_hasFDerivAt (g := fun _ ↦ gLoss xStar s)
      (hfLoss_diff s xStar) x
    have hcs : -⟪gLoss xStar s, x - xStar⟫ ≤ ‖gLoss xStar s‖ * ‖x - xStar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hy : ‖gLoss xStar s‖ * ‖x - xStar‖ ≤
        (1 / 2) * ‖gLoss xStar s‖ ^ 2 + (1 / 2) * ‖x - xStar‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gLoss xStar s‖ - ‖x - xStar‖)]
    have hnn : 0 ≤ |fLoss xStar s| + (1 / 2) * ‖gLoss xStar s‖ ^ 2 +
        (1 / 2) * ‖x - xStar‖ ^ 2 := by positivity
    exact max_le (by linarith [neg_le_abs (fLoss xStar s)]) hnn
  have hmax_int : ∫ s, max (-fLoss x s) 0 ∂P ≤
      (∫ s, |fLoss xStar s| ∂P) + (1 / 2) * (∫ s, ‖gLoss xStar s‖ ^ 2 ∂P) +
        (1 / 2) * ‖x - xStar‖ ^ 2 := by
    have hm := integral_mono hpos_int hrhs_int hpt
    have hsum1 : ∫ s, (|fLoss xStar s| + (1 / 2) * ‖gLoss xStar s‖ ^ 2) ∂P =
        (∫ s, |fLoss xStar s| ∂P) + (1 / 2) * (∫ s, ‖gLoss xStar s‖ ^ 2 ∂P) := by
      rw [integral_add (hfLoss_int xStar).abs (hg_sq_int.const_mul (1 / 2)),
        integral_const_mul (1 / 2) (fun s ↦ ‖gLoss xStar s‖ ^ 2)]
    have hsum2 : ∫ s, (|fLoss xStar s| + (1 / 2) * ‖gLoss xStar s‖ ^ 2 +
          (1 / 2) * ‖x - xStar‖ ^ 2) ∂P =
        (∫ s, (|fLoss xStar s| + (1 / 2) * ‖gLoss xStar s‖ ^ 2) ∂P) +
          (1 / 2) * ‖x - xStar‖ ^ 2 := by
      rw [integral_add h12_int (integrable_const _)]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul]
    linarith
  have habs_eq : (fun s ↦ |fLoss x s|) = fun s ↦ fLoss x s + 2 * max (-fLoss x s) 0 :=
    funext fun s ↦ habs_split (fLoss x s)
  have hfx_ub : f x ≤ f xStar + (1 / 2) * ‖gradF xStar‖ ^ 2 +
      (1 / 2 + L / 2) * ‖x - xStar‖ ^ 2 := by
    have hsl := hf.apply_le_add_inner_add_div_norm_sq xStar x
    have hcs : ⟪gradF xStar, x - xStar⟫ ≤ (1 / 2) * ‖gradF xStar‖ ^ 2 +
        (1 / 2) * ‖x - xStar‖ ^ 2 := by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (gradF xStar) (x - xStar))
      nlinarith [sq_nonneg (‖gradF xStar‖ - ‖x - xStar‖)]
    linarith
  rw [habs_eq, integral_add (hfLoss_int x) (hpos_int.const_mul 2), integral_const_mul, ← hf_eq x]
  have hA0 : A₀ ≤ max A₀ 0 := le_max_left _ _
  dsimp only [A₀] at hA0
  linarith

end Helpers

/-! ### One-step expectation recursion and inductive integrability -/

section ConvexSmoothCore

private lemma proxSPSNext_smooth_descent_ineq {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam L θ α : ℝ} {φ : E → EReal}
    {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E}
    (hφ : IsPhiAssum lam φ) (hC_lb : HasLowerBound fLoss C)
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hf : TauCeti.HasLipschitzGrad L f gradF) {xStar : E} (hxStar_dom : φ xStar ≠ ⊤)
    (hθ : 1 < θ) (hα : 0 < α) (hαL : α * L ≤ 1 - θ⁻¹) (x : E) (s : 𝒮) :
    let xNext := proxSPSNext fLoss gLoss C φ α x s
    (1 + α * lam) * ‖xNext - xStar‖ ^ 2 +
        2 * α * (TauCeti.compositeObj f φ xNext - TauCeti.compositeObj f φ xStar) ≤
      ‖x - xStar‖ ^ 2 +
        2 * α * (fLoss xStar s - fLoss x s + f x - f xStar) +
        θ * α ^ 2 * ‖gradF x - gLoss x s‖ ^ 2 := by
  intro xNext
  have hbase := proxSPSNext_sub_sq_le_of_convexOn fLoss gLoss C hφ hα x s hxStar_dom
    (hC_lb s xStar) (hfLoss_conv s) (hfLoss_diff s x)
  have hsl := hf.apply_le_add_inner_add_div_norm_sq x xNext
  have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
  have hyoung : ⟪gradF x - gLoss x s, xNext - x⟫ ≤
      (θ * α / 2) * ‖gradF x - gLoss x s‖ ^ 2 + (2 * θ * α)⁻¹ * ‖xNext - x‖ ^ 2 := by
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (gradF x - gLoss x s) (xNext - x))
    have hsq : 0 ≤ (θ * α * ‖gradF x - gLoss x s‖ - ‖xNext - x‖) ^ 2 := sq_nonneg _
    have h2 : 2 * θ * α * ⟪gradF x - gLoss x s, xNext - x⟫ ≤
        2 * θ * α * ((θ * α / 2) * ‖gradF x - gLoss x s‖ ^ 2 +
          (2 * θ * α)⁻¹ * ‖xNext - x‖ ^ 2) := by
      have hdiv : 2 * θ * α * (2 * θ * α)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      calc 2 * θ * α * ⟪gradF x - gLoss x s, xNext - x⟫
          ≤ 2 * θ * α * (‖gradF x - gLoss x s‖ * ‖xNext - x‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ θ ^ 2 * α ^ 2 * ‖gradF x - gLoss x s‖ ^ 2 + ‖xNext - x‖ ^ 2 := by linarith
        _ = 2 * θ * α * ((θ * α / 2) * ‖gradF x - gLoss x s‖ ^ 2) +
              (2 * θ * α * (2 * θ * α)⁻¹) * ‖xNext - x‖ ^ 2 := by rw [hdiv]; ring
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hinner : -⟪gLoss x s, xNext - x⟫ ≤
      f x - f xNext + (θ * α / 2) * ‖gradF x - gLoss x s‖ ^ 2 +
        ((2 * θ * α)⁻¹ + L / 2) * ‖xNext - x‖ ^ 2 := by
    have heq : ⟪gradF x, xNext - x⟫ - ⟪gLoss x s, xNext - x⟫ =
        ⟪gradF x - gLoss x s, xNext - x⟫ := (inner_sub_left _ _ _).symm
    linarith
  have hstep : 2 * α * (-⟪gLoss x s, xNext - x⟫) ≤
      2 * α * (f x - f xNext) + θ * α ^ 2 * ‖gradF x - gLoss x s‖ ^ 2 +
        (θ⁻¹ + α * L) * ‖xNext - x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2 * α by positivity)
    have hsimp1 : 2 * α * ((θ * α / 2) * ‖gradF x - gLoss x s‖ ^ 2) =
        θ * α ^ 2 * ‖gradF x - gLoss x s‖ ^ 2 := by ring
    have hsimp2 : 2 * α * (((2 * θ * α)⁻¹ + L / 2) * ‖xNext - x‖ ^ 2) =
        (θ⁻¹ + α * L) * ‖xNext - x‖ ^ 2 := by
      have ha_ne : α ≠ 0 := hα.ne'
      have ht_ne : θ ≠ 0 := hθ_pos.ne'
      field_simp
    linarith
  have hdrop : (α * L + θ⁻¹ - 1) * ‖xNext - x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  simp only [TauCeti.compositeObj_def]
  change (1 + α * lam) * ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - ‖xNext - x‖ ^ 2 +
        2 * α * ((φ xStar).toReal - (φ xNext).toReal +
          (fLoss xStar s - fLoss x s - ⟪gLoss x s, xNext - x⟫)) at hbase
  linarith

/-- Inductive `μ`-integrability of squared iterate error `‖x^k - xStar‖ ^ 2` and composite
suboptimality `TauCeti.compositeObj f φ (x^{k+1}) - TauCeti.compositeObj f φ xStar`, together with
the one-step expectation recursion for `proxSPSIter` on convex sample losses `fLoss · s`,
`L`-smooth expectation `f`, `lam`-strongly convex regularizer `φ`, and step sizes satisfying
`0 < α k` and `α k * L ≤ 1 - θ⁻¹` (`1 < θ`). -/
theorem convexSmooth_integrable_and_recursion {Ω E 𝒮 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {lam L β θ : ℝ} {φ : E → EReal} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E}
    {C : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ} (x₀ : E) {xStar : E}
    {S : ℕ → Ω → 𝒮}
    (hφ : IsPhiAssum lam φ) (hnoise : HasGradNoise P gLoss gradF β)
    (hC_lb : HasLowerBound fLoss C)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss))
    (hC_meas : Measurable C)
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    (hθ : 1 < θ) (hα : ∀ k : ℕ, 0 < α k) (hαL : ∀ k : ℕ, α k * L ≤ 1 - θ⁻¹)
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ) :
    (∀ k : ℕ, Integrable
        (fun ω ↦ ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k - xStar‖ ^ 2) μ) ∧
      (∀ k : ℕ, Integrable (fun ω ↦
        TauCeti.compositeObj f φ (proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)) -
          TauCeti.compositeObj f φ xStar) μ) ∧
      ∀ k : ℕ,
        (1 + α k * lam) *
            ∫ ω, ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1) - xStar‖ ^ 2 ∂μ ≤
          ∫ ω, ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k - xStar‖ ^ 2 ∂μ +
            2 * α k * ∫ ω, (TauCeti.compositeObj f φ xStar -
              TauCeti.compositeObj f φ
                (proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1))) ∂μ +
            θ * β * α k ^ 2 := by
  let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
  obtain ⟨A, B, _, _, hAbs⟩ := integral_abs_fLoss_le hnoise hgLoss_meas
    hfLoss_conv hfLoss_diff hfLoss_int hf_eq hf xStar
  have hx_meas : ∀ k : ℕ, Measurable (xSeq k) := fun k ↦
    measurable_proxSPSIter hφ hα hfLoss_meas hgLoss_meas hC_meas x₀ hS_meas k
  have hcomp_meas : Measurable (TauCeti.compositeObj f φ) := measurable_compositeReal hf hφ
  have hstep_all : ∀ k : ℕ, Integrable (fun ω ↦ ‖xSeq k ω - xStar‖ ^ 2) μ →
      Integrable (fun ω ↦ ‖xSeq (k + 1) ω - xStar‖ ^ 2) μ ∧
      Integrable (fun ω ↦
        TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) μ ∧
      (1 + α k * lam) * ∫ ω, ‖xSeq (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
        ∫ ω, ‖xSeq k ω - xStar‖ ^ 2 ∂μ +
          2 * α k * ∫ ω, (TauCeti.compositeObj f φ xStar -
            TauCeti.compositeObj f φ (xSeq (k + 1) ω)) ∂μ +
          θ * β * α k ^ 2 := by
    intro k hxk_int
    have hind : ProbabilityTheory.IndepFun (xSeq k) (S k) μ :=
      indepFun_proxSPSIter_sample hφ hα hfLoss_meas hgLoss_meas hC_meas x₀ hS_meas hS_indep k
    have hfxStar_meas : Measurable (fun s : 𝒮 ↦ fLoss xStar s) :=
      hfLoss_meas.comp (measurable_const.prodMk measurable_id)
    have hfStar_S_int : Integrable (fun ω ↦ fLoss xStar (S k ω)) μ :=
      (hS_law k).integrable_fun_comp (hfLoss_int xStar)
    have hfStar_S_eq : ∫ ω, fLoss xStar (S k ω) ∂μ = f xStar := by
      rw [hf_eq xStar]
      exact (hS_law k).integral_comp hfxStar_meas.aestronglyMeasurable
    have hfx_S_int : Integrable (fun ω ↦ fLoss (xSeq k ω) (S k ω)) μ :=
      integrable_comp_of_indepFun_of_norm_le_add_mul_sq (hx_meas k) (hS_law k) hind
        hfLoss_meas hfLoss_int (fun x ↦ by simpa [Real.norm_eq_abs] using hAbs x)
        hxk_int
    have hfx_S_eq : ∫ ω, fLoss (xSeq k ω) (S k ω) ∂μ = ∫ ω, f (xSeq k ω) ∂μ :=
      integral_eq_of_indepFun_eq_const (hx_meas k) (hS_law k) hind hfLoss_meas hfx_S_int
        (fun x ↦ (hf_eq x).symm)
    have hfx_int : Integrable (fun ω ↦ f (xSeq k ω)) μ := by
      have hdom : Integrable (fun ω ↦ A + B * ‖xSeq k ω - xStar‖ ^ 2) μ :=
        (integrable_const A).add (hxk_int.const_mul B)
      refine hdom.mono' (hf.continuous.measurable.comp (hx_meas k)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, hf_eq (xSeq k ω)]
      exact (abs_integral_le_integral_abs (f := fun s ↦ fLoss (xSeq k ω) s)).trans
        (hAbs (xSeq k ω))
    obtain ⟨hnoise_int, hnoise_le⟩ := integrable_and_integral_gradNoise_le_of_indepFun (hx_meas k)
      (hS_law k) hind hgLoss_meas hf.continuous_grad.measurable hnoise
    have hnoise_rev_int : Integrable
        (fun ω ↦ ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2) μ := by
      simpa only [norm_sub_rev] using hnoise_int
    have hnoise_rev_le :
        ∫ ω, ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 ∂μ ≤ β := by
      simpa only [norm_sub_rev] using hnoise_le
    let rhs : Ω → ℝ := fun ω ↦
      ‖xSeq k ω - xStar‖ ^ 2 +
        2 * α k * (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω) - f xStar) +
        θ * α k ^ 2 * ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2
    have hmid_int : Integrable
        (fun ω ↦ fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω) - f xStar) μ :=
      ((hfStar_S_int.sub hfx_S_int).add hfx_int).sub (integrable_const (f xStar))
    have hrhs_int : Integrable rhs μ :=
      (hxk_int.add (hmid_int.const_mul (2 * α k))).add
        (hnoise_rev_int.const_mul (θ * α k ^ 2))
    have hpt : ∀ ω : Ω,
        (1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2 +
          2 * α k *
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) ≤
          rhs ω :=
      fun ω ↦ proxSPSNext_smooth_descent_ineq hφ hC_lb hfLoss_conv hfLoss_diff hf hxStar_dom
        hθ (hα k) (hαL k) (xSeq k ω) (S k ω)
    have hcomp_nn : ∀ ω : Ω,
        0 ≤ TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar :=
      fun ω ↦ sub_nonneg.2 (hxStar_min
        (apply_proxSPSNext_ne_top fLoss gLoss C hφ (hα k) (xSeq k ω) (S k ω)))
    have hc1 : 0 < 1 + α k * lam := by nlinarith [hα k, hφ.nonneg]
    have hc2 : 0 < 2 * α k := by linarith [hα k]
    have hnext_sq_int : Integrable (fun ω ↦ ‖xSeq (k + 1) ω - xStar‖ ^ 2) μ := by
      have hm : Measurable (fun ω ↦ (1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2) :=
        (measurable_const (a := 1 + α k * lam)).mul
          (((hx_meas (k + 1)).sub measurable_const).norm.pow_const 2)
      have hscaled : Integrable (fun ω ↦ (1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2) μ := by
        refine hrhs_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ (1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2 := by positivity
        rw [Real.norm_of_nonneg hnn]
        have h2nn : 0 ≤ 2 * α k *
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) :=
          mul_nonneg hc2.le (hcomp_nn ω)
        linarith [hpt ω]
      have hfun : (fun ω ↦ ‖xSeq (k + 1) ω - xStar‖ ^ 2) =
          fun ω ↦ (1 + α k * lam)⁻¹ * ((1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2) :=
        funext fun ω ↦ (inv_mul_cancel_left₀ hc1.ne' _).symm
      rw [hfun]
      exact hscaled.const_mul (1 + α k * lam)⁻¹
    have hnext_comp_int :
        Integrable (fun ω ↦
          TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) μ := by
      have hm : Measurable
          (fun ω ↦ 2 * α k *
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar)) :=
        (measurable_const (a := 2 * α k)).mul
          ((hcomp_meas.comp (hx_meas (k + 1))).sub measurable_const)
      have hscaled : Integrable
          (fun ω ↦ 2 * α k *
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar)) μ := by
        refine hrhs_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ 2 * α k *
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) :=
          mul_nonneg hc2.le (hcomp_nn ω)
        rw [Real.norm_of_nonneg hnn]
        have h1nn : 0 ≤ (1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2 := by positivity
        linarith [hpt ω]
      have hfun : (fun ω ↦
            TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) =
          fun ω ↦ (2 * α k)⁻¹ *
            (2 * α k *
              (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar)) :=
        funext fun ω ↦ (inv_mul_cancel_left₀ hc2.ne' _).symm
      rw [hfun]
      exact hscaled.const_mul (2 * α k)⁻¹
    have hlhs_int : Integrable (fun ω ↦
        (1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2 +
          2 * α k *
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar)) μ :=
      (hnext_sq_int.const_mul (1 + α k * lam)).add (hnext_comp_int.const_mul (2 * α k))
    have hint_mono := integral_mono hlhs_int hrhs_int hpt
    have hlhs_eq : ∫ ω, ((1 + α k * lam) * ‖xSeq (k + 1) ω - xStar‖ ^ 2 +
          2 * α k *
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar)) ∂μ =
        (1 + α k * lam) * ∫ ω, ‖xSeq (k + 1) ω - xStar‖ ^ 2 ∂μ +
          2 * α k * ∫ ω,
            (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) ∂μ := by
      rw [integral_add (hnext_sq_int.const_mul _) (hnext_comp_int.const_mul _),
        integral_const_mul, integral_const_mul]
    have hmid_zero : ∫ ω,
        (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω) - f xStar) ∂μ = 0 := by
      have h1 : ∫ ω, (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω)) ∂μ =
          f xStar - ∫ ω, f (xSeq k ω) ∂μ := by
        rw [integral_sub hfStar_S_int hfx_S_int, hfStar_S_eq, hfx_S_eq]
      have h2 : ∫ ω, (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω)) ∂μ =
          f xStar := by
        have hadd := integral_add (hfStar_S_int.sub hfx_S_int) hfx_int
        change ∫ ω, (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω)) ∂μ =
            ∫ ω, (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω)) ∂μ +
              ∫ ω, f (xSeq k ω) ∂μ at hadd
        linarith
      have h3 := integral_sub ((hfStar_S_int.sub hfx_S_int).add hfx_int)
        (integrable_const (f xStar))
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul] at h3
      change ∫ ω, (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω) - f xStar) ∂μ =
          ∫ ω, (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω)) ∂μ - f xStar at h3
      linarith
    have hrhs_eq : ∫ ω, rhs ω ∂μ =
        ∫ ω, ‖xSeq k ω - xStar‖ ^ 2 ∂μ +
          θ * α k ^ 2 * ∫ ω, ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 ∂μ := by
      have h1 := integral_add hxk_int (hmid_int.const_mul (2 * α k))
      have h2 := integral_add (hxk_int.add (hmid_int.const_mul (2 * α k)))
        (hnoise_rev_int.const_mul (θ * α k ^ 2))
      rw [integral_const_mul (2 * α k) _, hmid_zero, mul_zero, add_zero] at h1
      rw [integral_const_mul (θ * α k ^ 2) _] at h2
      dsimp only [rhs]
      change ∫ ω, (‖xSeq k ω - xStar‖ ^ 2 +
            2 * α k * (fLoss xStar (S k ω) - fLoss (xSeq k ω) (S k ω) + f (xSeq k ω) - f xStar) +
            θ * α k ^ 2 * ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2) ∂μ =
          ∫ ω, (‖xSeq k ω - xStar‖ ^ 2 + 2 * α k * (fLoss xStar (S k ω) -
            fLoss (xSeq k ω) (S k ω) + f (xSeq k ω) - f xStar)) ∂μ +
          θ * α k ^ 2 * ∫ ω, ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 ∂μ at h2
      linarith
    have hneg_eq :
        ∫ ω, (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) ∂μ =
        -∫ ω, (TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω)) ∂μ := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    have hnoise_term : θ * α k ^ 2 * ∫ ω, ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 ∂μ ≤
        θ * β * α k ^ 2 := by
      have hθa_nn : 0 ≤ θ * α k ^ 2 := by positivity
      calc θ * α k ^ 2 * ∫ ω, ‖gradF (xSeq k ω) - gLoss (xSeq k ω) (S k ω)‖ ^ 2 ∂μ
          ≤ (θ * α k ^ 2) * β := mul_le_mul_of_nonneg_left hnoise_rev_le hθa_nn
        _ = θ * β * α k ^ 2 := by ring
    refine ⟨hnext_sq_int, hnext_comp_int, ?_⟩
    rw [hlhs_eq, hrhs_eq, hneg_eq] at hint_mono
    linarith
  have hsq_all : ∀ k : ℕ, Integrable (fun ω ↦ ‖xSeq k ω - xStar‖ ^ 2) μ := by
    intro k
    induction k with
    | zero =>
      simp only [xSeq, proxSPSIter_zero]
      exact integrable_const _
    | succ k ih => exact (hstep_all k ih).1
  exact ⟨hsq_all, fun k ↦ (hstep_all k (hsq_all k)).2.1, fun k ↦ (hstep_all k (hsq_all k)).2.2⟩

/-- One-step expectation recursion for `proxSPSIter` on convex differentiable sample losses
`fLoss · s`, `L`-smooth expectation `f`, `lam`-strongly convex regularizer `φ`, and step sizes
`0 < α k` satisfying `α k * L ≤ 1 - θ⁻¹` (`1 < θ`) with bounded gradient noise `β`. -/
theorem convexSmooth_recursion {Ω E 𝒮 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {lam L β θ : ℝ} {φ : E → EReal} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E}
    {C : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ} (x₀ : E) {xStar : E}
    {S : ℕ → Ω → 𝒮}
    (hφ : IsPhiAssum lam φ) (hnoise : HasGradNoise P gLoss gradF β)
    (hC_lb : HasLowerBound fLoss C)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss))
    (hC_meas : Measurable C)
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    (hθ : 1 < θ) (hα : ∀ k : ℕ, 0 < α k) (hαL : ∀ k : ℕ, α k * L ≤ 1 - θ⁻¹)
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ) (k : ℕ) :
    (1 + α k * lam) *
        ∫ ω, ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1) - xStar‖ ^ 2 ∂μ ≤
      ∫ ω, ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k - xStar‖ ^ 2 ∂μ +
        2 * α k * ∫ ω, (TauCeti.compositeObj f φ xStar -
          TauCeti.compositeObj f φ
            (proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1))) ∂μ +
        θ * β * α k ^ 2 :=
  (convexSmooth_integrable_and_recursion x₀ hφ hnoise hC_lb hfLoss_meas hgLoss_meas hC_meas
    hfLoss_conv hfLoss_diff hfLoss_int hf_eq hf hxStar_dom hxStar_min hθ hα hαL hS_meas hS_law
    hS_indep).2.2 k

end ConvexSmoothCore

/-! ### Smooth convex and strongly convex convergence rates -/

section ConvergenceRates

private lemma convexSmooth_weightedAvg_integrable_and_le {Ω E 𝒮 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮}
    {lam L : ℝ} {φ : E → EReal} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E}
    {C : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ} (x₀ : E) {xStar : E}
    {S : ℕ → Ω → 𝒮} (K : ℕ) (w : ℕ → ℝ) (hφ : IsPhiAssum lam φ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C)
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P) (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    (hα : ∀ k : ℕ, 0 < α k) (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hcomp_int : ∀ k : ℕ, Integrable (fun ω ↦
      TauCeti.compositeObj f φ (proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)) -
        TauCeti.compositeObj f φ xStar) μ)
    (hw_nn : ∀ k ∈ Finset.range K, 0 ≤ w k) (hw_sum : ∑ k ∈ Finset.range K, w k = 1) :
    let xBar : Ω → E := fun ω ↦
      ∑ k ∈ Finset.range K, w k • proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)
    Integrable (fun ω ↦ TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) μ ∧
      ∫ ω, (TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) ∂μ ≤
        ∑ k ∈ Finset.range K, w k * ∫ ω, (TauCeti.compositeObj f φ
          (proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)) -
            TauCeti.compositeObj f φ xStar) ∂μ := by
  intro xBar
  let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have heq : f = fun z ↦ ∫ s, fLoss z s ∂P := funext hf_eq
    rw [heq]
    exact convexOn_integral_of_convexOn P convex_univ hfLoss_conv (fun z _ ↦ hfLoss_int z)
  have hψ_conv : ConvexOn ℝ {y : E | φ y ≠ ⊤} (TauCeti.compositeObj f φ) :=
    convexOn_compositeReal hf_conv hφ
  have hxBar_mem : ∀ ω : Ω, xBar ω ∈ {y : E | φ y ≠ ⊤} := fun ω ↦
    hψ_conv.1.sum_mem hw_nn hw_sum fun k _ ↦
      apply_proxSPSNext_ne_top fLoss gLoss C hφ (hα k) (xSeq k ω) (S k ω)
  have hjensen : ∀ ω : Ω,
      TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar ≤
      ∑ k ∈ Finset.range K, w k * (TauCeti.compositeObj f φ (xSeq (k + 1) ω) -
        TauCeti.compositeObj f φ xStar) := fun ω ↦ by
    have hj := hψ_conv.map_sum_le (t := Finset.range K) (w := w) (p := fun k ↦ xSeq (k + 1) ω)
      hw_nn hw_sum fun k _ ↦ apply_proxSPSNext_ne_top fLoss gLoss C hφ (hα k) (xSeq k ω) (S k ω)
    simp only [smul_eq_mul] at hj
    have hsum_c : ∑ k ∈ Finset.range K, w k * TauCeti.compositeObj f φ xStar =
        TauCeti.compositeObj f φ xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    calc TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar
        ≤ (∑ k ∈ Finset.range K, w k * TauCeti.compositeObj f φ (xSeq (k + 1) ω)) -
            ∑ k ∈ Finset.range K, w k * TauCeti.compositeObj f φ xStar :=
          sub_le_sub hj hsum_c.le
      _ = _ := by rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  have hxBar_meas : Measurable xBar :=
    Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_proxSPSIter hφ hα hfLoss_meas hgLoss_meas hC_meas x₀ hS_meas (k + 1)).const_smul
        (w k)
  have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, w k *
      (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar)) μ :=
    integrable_finsetSum _ fun k _ ↦ (hcomp_int k).const_mul (w k)
  have hxBar_int : Integrable
      (fun ω ↦ TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar) μ := by
    refine hsum_int.mono'
      (((measurable_compositeReal hf hφ).comp hxBar_meas).sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ TauCeti.compositeObj f φ (xBar ω) - TauCeti.compositeObj f φ xStar :=
      sub_nonneg.2 (hxStar_min (hxBar_mem ω))
    rw [Real.norm_of_nonneg hnn]
    exact hjensen ω
  refine ⟨hxBar_int, ?_⟩
  have hm := integral_mono hxBar_int hsum_int hjensen
  rw [integral_finsetSum _ fun k _ ↦ (hcomp_int k).const_mul (w k)] at hm
  simpa only [integral_const_mul] using hm

/-- Decaying-stepsize suboptimality rate for strongly convex regularizer `φ` (`0 < lam`),
`1 ≤ k₀`, `α k = (lam * (k + k₀))⁻¹` with `α 0 * L ≤ 1 - θ⁻¹`, and `1 ≤ K`: the uniform average
of `x^{1}, ..., x^{K}` has integrable composite suboptimality bounded in expectation by
`(lam * k₀ / (2 * K)) * ‖x₀ - xStar‖ ^ 2 + θ * β * (1 + Real.log K) / (2 * lam * K)`. -/
theorem convexSmooth_stronglyConvex_decay_rate {Ω E 𝒮 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {lam L β θ k₀ : ℝ} {φ : E → EReal} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E}
    {C : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ} (x₀ : E) {xStar : E}
    {S : ℕ → Ω → 𝒮} {K : ℕ}
    (hφ : IsPhiAssum lam φ) (hlam : 0 < lam) (hk₀ : 1 ≤ k₀)
    (hnoise : HasGradNoise P gLoss gradF β) (hC_lb : HasLowerBound fLoss C)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss))
    (hC_meas : Measurable C)
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    (hθ : 1 < θ) (hα_eq : ∀ k : ℕ, α k = (lam * ((k : ℝ) + k₀))⁻¹)
    (hα₀ : α 0 * L ≤ 1 - θ⁻¹) (hK : 1 ≤ K)
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ) :
    Integrable (fun ω ↦
      TauCeti.compositeObj f φ ((K : ℝ)⁻¹ •
        ∑ k ∈ Finset.range K, proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)) -
        TauCeti.compositeObj f φ xStar) μ ∧
      ∫ ω, (TauCeti.compositeObj f φ ((K : ℝ)⁻¹ •
        ∑ k ∈ Finset.range K, proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)) -
          TauCeti.compositeObj f φ xStar) ∂μ ≤
        (lam * k₀ / (2 * (K : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
          θ * β * (1 + Real.log (K : ℝ)) / (2 * lam * (K : ℝ)) := by
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le zero_lt_one hk₀
  have hα : ∀ k : ℕ, 0 < α k := fun k ↦ by rw [hα_eq k]; positivity
  have hαL : ∀ k : ℕ, α k * L ≤ 1 - θ⁻¹ := fun k ↦ by
    have hle : α k ≤ α 0 := by
      rw [hα_eq k, hα_eq 0, Nat.cast_zero, zero_add]
      exact inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    exact (mul_le_mul_of_nonneg_right hle hf.nonneg).trans hα₀
  obtain ⟨_, hcomp_int, hrec⟩ := convexSmooth_integrable_and_recursion x₀ hφ hnoise hC_lb
    hfLoss_meas hgLoss_meas hC_meas hfLoss_conv hfLoss_diff hfLoss_int hf_eq hf hxStar_dom
    hxStar_min hθ hα hαL hS_meas hS_law hS_indep
  let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
  have hK_pos : (0 : ℝ) < K := by positivity
  have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
  obtain ⟨hxBar_int, hint_xBar⟩ := convexSmooth_weightedAvg_integrable_and_le x₀ K
    (fun _ ↦ (K : ℝ)⁻¹) hφ hfLoss_meas hgLoss_meas hC_meas hfLoss_conv hfLoss_int hf_eq hf
    hxStar_min hα hS_meas hcomp_int (fun _ _ ↦ by positivity) hw_sum
  have hxBar_eq : (fun ω ↦ ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ • xSeq (k + 1) ω) =
      fun ω ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, xSeq (k + 1) ω :=
    funext fun ω ↦ Finset.smul_sum.symm
  rw [hxBar_eq] at hxBar_int hint_xBar
  refine ⟨hxBar_int, ?_⟩
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, ‖xSeq k ω - xStar‖ ^ 2 ∂μ
  let ψ : ℕ → ℝ := fun k ↦
    ∫ ω, (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) ∂μ
  let T : ℕ → ℝ := fun k ↦ (lam * ((k : ℝ) + k₀)) / 2 * Δ k
  have hstep_ψ : ∀ k : ℕ, ψ k ≤ T k - T (k + 1) + (θ * β / 2) * α k := by
    intro k
    have hrk := hrec k
    have hneg :
        ∫ ω, (TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω)) ∂μ =
          -ψ k := by
      dsimp only [ψ]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    have hrk' : (1 + α k * lam) * Δ (k + 1) ≤ Δ k + 2 * α k * (-ψ k) + θ * β * α k ^ 2 := by
      dsimp only [Δ]
      rw [← hneg]
      exact hrk
    have h2α : 0 < 2 * α k := by linarith [hα k]
    have hmul : 2 * α k * ψ k ≤ 2 * α k * (T k - T (k + 1) + (θ * β / 2) * α k) := by
      have h1 : 2 * α k * T k = (lam * ((k : ℝ) + k₀) * α k) * Δ k := by dsimp only [T]; ring
      have h2 : 2 * α k * T (k + 1) = (lam * (((k + 1 : ℕ) : ℝ) + k₀) * α k) * Δ (k + 1) := by
        dsimp only [T]; ring
      have hc1 : lam * ((k : ℝ) + k₀) * α k = 1 := by
        rw [hα_eq k, mul_inv_cancel₀ (by positivity)]
      have hc2 : lam * (((k + 1 : ℕ) : ℝ) + k₀) * α k = 1 + α k * lam := by
        rw [hα_eq k]
        push_cast
        have hne : lam * ((k : ℝ) + k₀) ≠ 0 := by positivity
        field_simp
        ring
      rw [mul_add, mul_sub, h1, h2, hc1, hc2, one_mul]
      linarith
    exact le_of_mul_le_mul_left hmul h2α
  have hsum_ψ : ∑ k ∈ Finset.range K, ψ k ≤
      (lam * k₀ / 2) * ‖x₀ - xStar‖ ^ 2 + θ * β * (1 + Real.log (K : ℝ)) / (2 * lam) := by
    have hs1 := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hstep_ψ k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs1
    rw [Finset.sum_range_sub' T K] at hs1
    have hTK_nn : 0 ≤ T K :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hT0 : T 0 = (lam * k₀ / 2) * ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [T, Δ, xSeq]
      simp [proxSPSIter_zero]
    have hα_sum : ∑ k ∈ Finset.range K, α k ≤ lam⁻¹ * (1 + Real.log (K : ℝ)) := by
      have hle : ∑ k ∈ Finset.range K, α k ≤ ∑ k ∈ Finset.range K, lam⁻¹ * ((k : ℝ) + 1)⁻¹ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hα_eq k, mul_inv]
        have hinv : ((k : ℝ) + k₀)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      rw [← Finset.mul_sum] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hK) (by positivity))
    have hθβ_nn : 0 ≤ θ * β / 2 := mul_nonneg (mul_nonneg (by linarith) hnoise.1) (by norm_num)
    have hmul_sum := mul_le_mul_of_nonneg_left hα_sum hθβ_nn
    have hrew : θ * β / 2 * (lam⁻¹ * (1 + Real.log (K : ℝ))) =
        θ * β * (1 + Real.log (K : ℝ)) / (2 * lam) := by
      field_simp
    linarith
  rw [← Finset.mul_sum] at hint_xBar
  have hdiv := mul_le_mul_of_nonneg_left hsum_ψ (inv_nonneg.2 hK_pos.le)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hsimp : (K : ℝ)⁻¹ * ((lam * k₀ / 2) * ‖x₀ - xStar‖ ^ 2 +
        θ * β * (1 + Real.log (K : ℝ)) / (2 * lam)) =
      (lam * k₀ / (2 * (K : ℝ))) * ‖x₀ - xStar‖ ^ 2 +
        θ * β * (1 + Real.log (K : ℝ)) / (2 * lam * (K : ℝ)) := by
    field_simp
  exact hint_xBar.trans (hdiv.trans_eq hsimp)

/-- Decaying-stepsize suboptimality rate for convex regularizer `φ` (`lam = 0`), `0 < α₀` with
`α₀ * L ≤ 1 - θ⁻¹`, `α k = α₀ / Real.sqrt (k + 1)`, and `1 ≤ K`: the step-weighted iterate
average has integrable composite suboptimality bounded in expectation by
`‖x₀ - xStar‖ ^ 2 / (4 * α₀ * (Real.sqrt (K + 1) - 1)) +`
`θ * β * α₀ * (1 + Real.log K) / (4 * (Real.sqrt (K + 1) - 1))`. -/
theorem convexSmooth_convex_decay_rate {Ω E 𝒮 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {lam L β θ α₀ : ℝ} {φ : E → EReal} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E}
    {C : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ} (x₀ : E) {xStar : E}
    {S : ℕ → Ω → 𝒮} {K : ℕ}
    (hφ : IsPhiAssum lam φ) (hlam : lam = 0) (hα₀ : 0 < α₀) (hαL : α₀ * L ≤ 1 - θ⁻¹)
    (hα_eq : ∀ k : ℕ, α k = α₀ / Real.sqrt ((k : ℝ) + 1)) (hK : 1 ≤ K)
    (hnoise : HasGradNoise P gLoss gradF β) (hC_lb : HasLowerBound fLoss C)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss))
    (hC_meas : Measurable C)
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    (hθ : 1 < θ)
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ) :
    Integrable (fun ω ↦
      TauCeti.compositeObj f φ ((∑ k ∈ Finset.range K, α k)⁻¹ •
        ∑ k ∈ Finset.range K, α k •
          proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)) -
        TauCeti.compositeObj f φ xStar) μ ∧
      ∫ ω, (TauCeti.compositeObj f φ ((∑ k ∈ Finset.range K, α k)⁻¹ •
        ∑ k ∈ Finset.range K, α k •
          proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) (k + 1)) -
          TauCeti.compositeObj f φ xStar) ∂μ ≤
        ‖x₀ - xStar‖ ^ 2 / (4 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1)) +
          θ * β * α₀ * (1 + Real.log (K : ℝ)) / (4 * (Real.sqrt ((K : ℝ) + 1) - 1)) := by
  subst hlam
  have hα : ∀ k : ℕ, 0 < α k := fun k ↦ by
    rw [hα_eq k]
    exact div_pos hα₀ (Real.sqrt_pos.2 (by positivity))
  have hα_le : ∀ k : ℕ, α k ≤ α₀ := fun k ↦ by
    rw [hα_eq k]
    have hsqrt : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact div_le_self hα₀.le hsqrt
  have hα_lip : ∀ k : ℕ, α k * L ≤ 1 - θ⁻¹ := fun k ↦
    (mul_le_mul_of_nonneg_right (hα_le k) hf.nonneg).trans hαL
  obtain ⟨_, hcomp_int, hrec⟩ := convexSmooth_integrable_and_recursion x₀ hφ hnoise hC_lb
    hfLoss_meas hgLoss_meas hC_meas hfLoss_conv hfLoss_diff hfLoss_int hf_eq hf hxStar_dom
    hxStar_min hθ hα hα_lip hS_meas hS_law hS_indep
  let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
  let W : ℝ := ∑ k ∈ Finset.range K, α k
  have hW_lb : 2 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1) ≤ W := by
    have hs := two_mul_sqrt_add_one_sub_two_le_sum_inv_sqrt K
    have hm := mul_le_mul_of_nonneg_left hs hα₀.le
    have hWeq : α₀ * ∑ k ∈ Finset.range K, 1 / Real.sqrt ((k : ℝ) + 1) = W := by
      dsimp only [W]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hα_eq k]
      ring
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((K : ℝ) + 1) - 1 := by
    have h1 : (1 : ℝ) < (K : ℝ) + 1 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have h2 : (1 : ℝ) < Real.sqrt ((K : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_lt_sqrt zero_le_one h1
    linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lb
  have hw_sum : ∑ k ∈ Finset.range K, W⁻¹ * α k = 1 := by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hW_pos.ne'
  obtain ⟨hxBar_int, hint_xBar⟩ := convexSmooth_weightedAvg_integrable_and_le x₀ K
    (fun k ↦ W⁻¹ * α k) hφ hfLoss_meas hgLoss_meas hC_meas hfLoss_conv hfLoss_int hf_eq hf
    hxStar_min hα hS_meas hcomp_int
    (fun k _ ↦ mul_nonneg (inv_nonneg.2 hW_pos.le) (hα k).le) hw_sum
  have hxBar_eq :
      (fun ω ↦ ∑ k ∈ Finset.range K, (W⁻¹ * α k) • xSeq (k + 1) ω) =
        fun ω ↦ W⁻¹ • ∑ k ∈ Finset.range K, α k • xSeq (k + 1) ω :=
    funext fun ω ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ (smul_smul _ _ _).symm
  rw [hxBar_eq] at hxBar_int hint_xBar
  refine ⟨hxBar_int, ?_⟩
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, ‖xSeq k ω - xStar‖ ^ 2 ∂μ
  let ψ : ℕ → ℝ := fun k ↦
    ∫ ω, (TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) ∂μ
  have hstep_ψ : ∀ k : ℕ, 2 * α k * ψ k ≤ Δ k - Δ (k + 1) + θ * β * α k ^ 2 := by
    intro k
    have hrk := hrec k
    have hneg :
        ∫ ω, (TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω)) ∂μ =
          -ψ k := by
      dsimp only [ψ]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    have hrk' : (1 + α k * 0) * Δ (k + 1) ≤ Δ k + 2 * α k * (-ψ k) + θ * β * α k ^ 2 := by
      dsimp only [Δ]
      rw [← hneg]
      exact hrk
    rw [mul_zero, add_zero, one_mul] at hrk'
    linarith
  have hsum_ψ : 2 * ∑ k ∈ Finset.range K, α k * ψ k ≤
      ‖x₀ - xStar‖ ^ 2 + θ * β * α₀ ^ 2 * (1 + Real.log (K : ℝ)) := by
    have hs := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hstep_ψ k
    simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hs
    rw [Finset.sum_range_sub' Δ K] at hs
    have hΔK_nn : 0 ≤ Δ K := integral_nonneg fun _ ↦ sq_nonneg _
    have hΔ0 : Δ 0 = ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [Δ, xSeq]
      simp [proxSPSIter_zero]
    have hα_sq_sum : ∑ k ∈ Finset.range K, α k ^ 2 ≤ α₀ ^ 2 * (1 + Real.log (K : ℝ)) := by
      have heq :
          ∑ k ∈ Finset.range K, α k ^ 2 = α₀ ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hα_eq k, div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hK) (sq_nonneg α₀)
    have hθβ_nn : 0 ≤ θ * β := mul_nonneg (by linarith) hnoise.1
    have hm := mul_le_mul_of_nonneg_left hα_sq_sum hθβ_nn
    linarith
  have hlog_nn : 0 ≤ 1 + Real.log (K : ℝ) := by
    have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith [Real.log_nonneg h1K]
  have hnum_nn : 0 ≤ ‖x₀ - xStar‖ ^ 2 + θ * β * α₀ ^ 2 * (1 + Real.log (K : ℝ)) := by
    have h1 : 0 ≤ θ * β := mul_nonneg (by linarith) hnoise.1
    positivity
  have hW_div : W⁻¹ * ∑ k ∈ Finset.range K, α k * ψ k ≤
      (‖x₀ - xStar‖ ^ 2 + θ * β * α₀ ^ 2 * (1 + Real.log (K : ℝ))) / (2 * W) := by
    have hdiv : (2 * W)⁻¹ * (2 * ∑ k ∈ Finset.range K, α k * ψ k) ≤
        (2 * W)⁻¹ * (‖x₀ - xStar‖ ^ 2 + θ * β * α₀ ^ 2 * (1 + Real.log (K : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum_ψ (by positivity)
    have hlhs : (2 * W)⁻¹ * (2 * ∑ k ∈ Finset.range K, α k * ψ k) =
        W⁻¹ * ∑ k ∈ Finset.range K, α k * ψ k := by
      have hW_ne : W ≠ 0 := hW_pos.ne'
      field_simp
    rw [hlhs] at hdiv
    rwa [inv_mul_eq_div (2 * W) _] at hdiv
  have hden_le : 4 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1) ≤ 2 * W := by linarith
  have hden_pos : 0 < 4 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1) := by positivity
  have hcomp_div := div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  have hα₀_ne : α₀ ≠ 0 := hα₀.ne'
  have hs_ne : Real.sqrt ((K : ℝ) + 1) - 1 ≠ 0 := hsqrt_pos.ne'
  have hsplit : (‖x₀ - xStar‖ ^ 2 + θ * β * α₀ ^ 2 * (1 + Real.log (K : ℝ))) /
        (4 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1)) =
      ‖x₀ - xStar‖ ^ 2 / (4 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1)) +
        θ * β * α₀ * (1 + Real.log (K : ℝ)) / (4 * (Real.sqrt ((K : ℝ) + 1) - 1)) := by
    field_simp
  simp_rw [mul_assoc] at hint_xBar
  rw [← Finset.mul_sum] at hint_xBar
  exact hint_xBar.trans (hW_div.trans (hcomp_div.trans_eq hsplit))

/-- Constant-stepsize linear convergence to a noise neighborhood under `μ_f`-strong convexity of
`f` and `lam`-strong convexity of `φ` with `0 < μ_f + 2 * lam`: for constant step size `α₀ > 0`
satisfying `α₀ * L ≤ 1 - θ⁻¹`, every iterate `K : ℕ` satisfies
`∫ ω, ‖x^K ω - xStar‖ ^ 2 ∂μ ≤ (1 + α₀ * (μ_f + 2 * lam)) ^ (-K) * ‖x₀ - xStar‖ ^ 2 +`
`θ * β * α₀ / (μ_f + 2 * lam)`. -/
theorem convexSmooth_stronglyConvex_const_rate {Ω E 𝒮 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    {lam μ_f L β θ α₀ : ℝ} {φ : E → EReal} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E}
    {C : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ} (x₀ : E) {xStar : E}
    {S : ℕ → Ω → 𝒮}
    (hφ : IsPhiAssum lam φ) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hμ_lam : 0 < μ_f + 2 * lam) (hα₀ : 0 < α₀) (hαL : α₀ * L ≤ 1 - θ⁻¹)
    (hα_eq : ∀ k : ℕ, α k = α₀)
    (hnoise : HasGradNoise P gLoss gradF β) (hC_lb : HasLowerBound fLoss C)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss))
    (hC_meas : Measurable C)
    (hfLoss_conv : ∀ s : 𝒮, ConvexOn ℝ Set.univ (fun z ↦ fLoss z s))
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hxStar_dom : φ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj f φ) {y : E | φ y ≠ ⊤} xStar)
    (hθ : 1 < θ)
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ) (K : ℕ) :
    ∫ ω, ‖proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) K - xStar‖ ^ 2 ∂μ ≤
      (1 + α₀ * (μ_f + 2 * lam)) ^ (-(K : ℤ)) * ‖x₀ - xStar‖ ^ 2 +
        (θ * β * α₀) / (μ_f + 2 * lam) := by
  have hα : ∀ k : ℕ, 0 < α k := fun k ↦ by rw [hα_eq k]; exact hα₀
  have hα_lip : ∀ k : ℕ, α k * L ≤ 1 - θ⁻¹ := fun k ↦ by rw [hα_eq k]; exact hαL
  obtain ⟨hsq_int, hcomp_int, hrec⟩ := convexSmooth_integrable_and_recursion x₀ hφ hnoise hC_lb
    hfLoss_meas hgLoss_meas hC_meas hfLoss_conv hfLoss_diff hfLoss_int hf_eq hf hxStar_dom
    hxStar_min hθ hα hα_lip hS_meas hS_law hS_indep
  let xSeq : ℕ → Ω → E := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, ‖xSeq k ω - xStar‖ ^ 2 ∂μ
  let q : ℝ := 1 + α₀ * (μ_f + 2 * lam)
  let c : ℝ := (θ * β * α₀) / (μ_f + 2 * lam)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hc_nn : 0 ≤ c := by
    have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
    have hβ_nn : 0 ≤ β := hnoise.1
    dsimp only [c]
    positivity
  have hψ_sc : StrongConvexOn {y : E | φ y ≠ ⊤} (μ_f + lam) (TauCeti.compositeObj f φ) :=
    strongConvexOn_compositeReal hf_sc hφ
  have hstep : ∀ k : ℕ, q * Δ (k + 1) ≤ Δ k + θ * β * α₀ ^ 2 := by
    intro k
    have hpt : ∀ ω : Ω,
        TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω) ≤
        -((μ_f + lam) / 2) * ‖xSeq (k + 1) ω - xStar‖ ^ 2 := fun ω ↦ by
      have hgrowth := half_mul_norm_sub_sq_le_of_isMinOn hψ_sc hxStar_dom hxStar_min
        (apply_proxSPSNext_ne_top fLoss gLoss C hφ (hα k) (xSeq k ω) (S k ω))
      change ((μ_f + lam) / 2) * ‖xSeq (k + 1) ω - xStar‖ ^ 2 ≤
        TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar at hgrowth
      linarith
    have hint :
        ∫ ω, (TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω)) ∂μ ≤
        -((μ_f + lam) / 2) * Δ (k + 1) := by
      have hneg_int : Integrable (fun ω ↦
          TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω)) μ := by
        have h1 := (hcomp_int k).neg
        have heq : (-fun ω ↦
              TauCeti.compositeObj f φ (xSeq (k + 1) ω) - TauCeti.compositeObj f φ xStar) =
            fun ω ↦ TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω) :=
          funext fun ω ↦ by simp [Pi.neg_apply]
        rwa [heq] at h1
      have hrhs_int : Integrable (fun ω ↦ -((μ_f + lam) / 2) * ‖xSeq (k + 1) ω - xStar‖ ^ 2) μ :=
        (hsq_int (k + 1)).const_mul _
      have hm := integral_mono hneg_int hrhs_int hpt
      rwa [integral_const_mul] at hm
    have hrk := hrec k
    rw [hα_eq k] at hrk
    have h2α :
        2 * α₀ * ∫ ω,
            (TauCeti.compositeObj f φ xStar - TauCeti.compositeObj f φ (xSeq (k + 1) ω)) ∂μ ≤
        -(α₀ * (μ_f + lam)) * Δ (k + 1) := by
      have hm := mul_le_mul_of_nonneg_left hint (show 0 ≤ 2 * α₀ by positivity)
      linarith
    have hrew : q * Δ (k + 1) = (1 + α₀ * lam) * Δ (k + 1) + α₀ * (μ_f + lam) * Δ (k + 1) := by
      dsimp only [q]; ring
    linarith
  have hind : ∀ k : ℕ, Δ k ≤ q ^ (-(k : ℤ)) * ‖x₀ - xStar‖ ^ 2 + c := by
    intro k
    induction k with
    | zero =>
      have hΔ0 : Δ 0 = ‖x₀ - xStar‖ ^ 2 := by
        dsimp only [Δ, xSeq]
        simp [proxSPSIter_zero]
      rw [hΔ0, Nat.cast_zero, neg_zero, zpow_zero, one_mul]
      linarith
    | succ k ih =>
      have hk_step := hstep k
      have hinv := mul_le_mul_of_nonneg_left hk_step (inv_nonneg.2 hq_pos.le)
      rw [inv_mul_cancel_left₀ hq_pos.ne'] at hinv
      have h1 : q⁻¹ * (Δ k + θ * β * α₀ ^ 2) ≤
          q⁻¹ * (q ^ (-(k : ℤ)) * ‖x₀ - xStar‖ ^ 2 + (c + θ * β * α₀ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hq_pos.le)
        linarith
      have hz : q⁻¹ * q ^ (-(k : ℤ)) = q ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hq_pos.ne']
        congr 1
        omega
      have hc_fixed : q⁻¹ * (c + θ * β * α₀ ^ 2) = c := by
        dsimp only [q, c]
        have h1ne : μ_f + 2 * lam ≠ 0 := hμ_lam.ne'
        have hqne : 1 + α₀ * (μ_f + 2 * lam) ≠ 0 := hq_pos.ne'
        field_simp
      have hsplit : q⁻¹ * (q ^ (-(k : ℤ)) * ‖x₀ - xStar‖ ^ 2 + (c + θ * β * α₀ ^ 2)) =
          q ^ (-((k + 1 : ℕ) : ℤ)) * ‖x₀ - xStar‖ ^ 2 + c := by
        rw [mul_add, ← mul_assoc, hz, hc_fixed]
      exact hinv.trans (h1.trans_eq hsplit)
  exact hind K

end ConvergenceRates

end

end Papers.arxiv_2301_04935

end
