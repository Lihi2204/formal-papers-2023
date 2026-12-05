module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.HolderMollifier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2311_14528.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Mollifiers, Regularized Entropies, and Cone Cutoffs (`arXiv:2311.14528`)

This module provides the basic mollifier, entropy, and spacetime cutoff tools used in the
linear transport uniqueness argument:

* `ltBump`: compactly supported smooth spatial mollifier and its scaling/IBP identities.
* `etaAlpha`: smooth regularized entropy `r ↦ √(r² + α²) - α` and derivative estimates.
* `coneCutoff`: finite-speed-of-propagation backward cone cutoff from `Real.smoothTransition`.
* `exists_init_test_func`: smooth initial-time test function equal to `1` at `t = 0`.
* `ltConv`, `ltFluxConv`, `ltCommutator`, and `hasDerivAt_ltConv`: spatial mollifications of
  density/flux and differentiation under the integral sign.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section TransportMollifiersAndCutoffs

/-- Rescaled compactly supported smooth mollifier used in the Friedrichs commutator proof. -/
def ltBump (δ x : ℝ) : ℝ :=
  rescaledMollifier (normalizedRadialBump : ℝ → ℝ) δ x

theorem ltBump_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ ltBump δ x :=
  rescaledMollifier_nonneg hδ normalizedRadialBump_nonneg x

theorem ltBump_eq_zero_of_le_abs {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ |x|) :
    ltBump δ x = 0 :=
  rescaledMollifier_eq_zero_of_le_norm hδ
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) (by simpa [Real.norm_eq_abs] using hx)

theorem contDiff_ltBump (δ : ℝ) : ContDiff ℝ ∞ (ltBump δ) :=
  contDiff_rescaledMollifier δ contDiff_normalizedRadialBump

theorem hasCompactSupport_ltBump {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (ltBump δ) :=
  hasCompactSupport_rescaledMollifier hδ fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm

theorem integrable_ltBump {δ : ℝ} (hδ : 0 < δ) : Integrable (ltBump δ) volume :=
  integrable_rescaledMollifier hδ integrable_normalizedRadialBump

theorem integral_ltBump {δ : ℝ} (hδ : 0 < δ) : ∫ x : ℝ, ltBump δ x = 1 :=
  (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump

theorem deriv_ltBump_eq_zero_of_le_abs {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ |x|) :
    deriv (ltBump δ) x = 0 := by
  have hsub : tsupport (ltBump δ) ⊆ Icc (-δ) δ := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_Icc
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hge : δ ≤ |y| := by
      rcases hnot with h1 | h2
      · exact le_trans (by linarith) (neg_le_abs y)
      · exact le_trans h2.le (le_abs_self y)
    exact hy (ltBump_eq_zero_of_le_abs hδ hge)
  by_cases hgt : δ < |x|
  · have hx_not : x ∉ tsupport (ltBump δ) := fun hm ↦ by linarith [abs_le.mpr (hsub hm)]
    exact Function.notMem_support.mp fun hm ↦ hx_not (support_deriv_subset hm)
  · have heq : |x| = δ := le_antisymm (not_lt.mp hgt) hx
    have hcont : Continuous (deriv (ltBump δ)) := (contDiff_ltBump δ).continuous_deriv (by simp)
    rcases le_total 0 x with h0 | h0
    · have htend : Tendsto (fun n : ℕ ↦ deriv (ltBump δ) (x + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (deriv (ltBump δ) x)) := by
        refine hcont.continuousAt.tendsto.comp ?_
        have h0' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0'
      have h0seq : ∀ n : ℕ, deriv (ltBump δ) (x + 1 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
        have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hnot : x + 1 / ((n : ℝ) + 1) ∉ tsupport (ltBump δ) := fun hm ↦ by
          have := (hsub hm).2
          rw [abs_of_nonneg h0] at heq
          linarith
        exact Function.notMem_support.mp fun hm ↦ hnot (support_deriv_subset hm)
      have hfn : (fun n : ℕ ↦ deriv (ltBump δ) (x + 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 :=
        funext h0seq
      rw [hfn] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    · have htend : Tendsto (fun n : ℕ ↦ deriv (ltBump δ) (x - 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (deriv (ltBump δ) x)) := by
        refine hcont.continuousAt.tendsto.comp ?_
        have h0' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h0'
      have h0seq : ∀ n : ℕ, deriv (ltBump δ) (x - 1 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
        have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hnot : x - 1 / ((n : ℝ) + 1) ∉ tsupport (ltBump δ) := fun hm ↦ by
          have := (hsub hm).1
          rw [abs_of_nonpos h0] at heq
          linarith
        exact Function.notMem_support.mp fun hm ↦ hnot (support_deriv_subset hm)
      have hfn : (fun n : ℕ ↦ deriv (ltBump δ) (x - 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 :=
        funext h0seq
      rw [hfn] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds

theorem deriv_ltBump_scaling {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    δ * |deriv (ltBump δ) (δ * u)| * |δ * u| =
      |deriv (normalizedRadialBump : ℝ → ℝ) u| * |u| := by
  have hrew : ltBump δ = fun z : ℝ ↦ δ⁻¹ * normalizedRadialBump (δ⁻¹ * z) := by
    ext z
    rw [ltBump, rescaledMollifier_apply, Module.finrank_self, Nat.cast_one, Real.rpow_neg_one,
      smul_eq_mul]
  have hderiv : ∀ z : ℝ,
      deriv (ltBump δ) z = δ⁻¹ * (deriv (normalizedRadialBump : ℝ → ℝ) (δ⁻¹ * z) * δ⁻¹) := by
    intro z
    rw [hrew]
    have hdφ : HasDerivAt (normalizedRadialBump : ℝ → ℝ)
        (deriv (normalizedRadialBump : ℝ → ℝ) (δ⁻¹ * z)) (δ⁻¹ * z) :=
      ((contDiff_normalizedRadialBump (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ ↦ δ⁻¹ * x) δ⁻¹ z := by
      simpa using (hasDerivAt_id z).const_mul δ⁻¹
    exact ((hdφ.comp z hlin).const_mul δ⁻¹).deriv
  have hd_u : deriv (ltBump δ) (δ * u) = δ⁻¹ * (deriv (normalizedRadialBump : ℝ → ℝ) u * δ⁻¹) := by
    rw [hderiv (δ * u)]
    have heq : δ⁻¹ * (δ * u) = u := by field_simp
    rw [heq]
  rw [hd_u, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hδ]
  field_simp

theorem ltBump_scaling {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    δ * ltBump δ (δ * u) = normalizedRadialBump u := by
  rw [ltBump, rescaledMollifier_apply, Module.finrank_self, Nat.cast_one, Real.rpow_neg_one,
    smul_eq_mul]
  have heq : δ⁻¹ * (δ * u) = u := by field_simp
  rw [heq, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]

theorem exists_lipschitzOnWith_mul {f g : ℝ → ℝ} {s : Set ℝ} {Kf Kg Mf Mg : ℝ}
    (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_lip : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ Kf * |x - y|)
    (hg_lip : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ Kg * |x - y|)
    (hf_bd : ∀ x ∈ s, |f x| ≤ Mf) (hg_bd : ∀ x ∈ s, |g x| ≤ Mg) :
    ∃ K : NNReal, LipschitzOnWith K (fun x ↦ f x * g x) s := by
  let K : ℝ := Kf * Mg + Mf * Kg
  have hK : 0 ≤ K := by positivity
  let Knn : NNReal := ⟨K, hK⟩
  refine ⟨Knn, fun x hx y hy ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul Knn.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |f x * g x - f y * g y|
      = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Kf * |x - y|) * Mg + Mf * (Kg * |x - y|) := by
        gcongr <;> [exact hf_lip x hx y hy; exact hg_bd x hx; exact hf_bd y hy;
          exact hg_lip x hx y hy]
    _ = (Knn : ℝ) * |x - y| := by change _ = K * |x - y|; dsimp [K]; ring

theorem exists_lipschitzOnWith_of_contDiff {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧
      (∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |f x - f y| ≤ K * |x - y|) ∧
      (∀ x ∈ uIcc a b, |f x| ≤ M) := by
  obtain ⟨Cd, hCd⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (f := deriv f) (hf.continuous_deriv le_rfl).continuousOn
  obtain ⟨Cf, hCf⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (f := f) hf.continuous.continuousOn
  refine ⟨max Cd 0, max Cf 0, le_max_right _ _, le_max_right _ _, fun x hx y hy ↦ ?_,
    fun x hx ↦ ((Real.norm_eq_abs _).symm.trans_le (hCf x hx)).trans (le_max_left _ _)⟩
  have hconv : Convex ℝ (uIcc a b) := convex_uIcc a b
  have hbound : ∀ z ∈ uIcc a b, ‖deriv f z‖ ≤ max Cd 0 := fun z hz ↦
    (hCd z hz).trans (le_max_left _ _)
  simpa only [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hf.differentiable one_ne_zero z) hbound hy hx

/-- Smooth regularized absolute-value entropy `η_α(r) = √(r² + α²) - α`. -/
def etaAlpha (α r : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + α ^ 2) - α

theorem etaAlpha_nonneg {α : ℝ} (hα : 0 ≤ α) (r : ℝ) : 0 ≤ etaAlpha α r := by
  dsimp [etaAlpha]
  have hle : α ^ 2 ≤ r ^ 2 + α ^ 2 := by linarith [sq_nonneg r]
  have hsq : α ≤ Real.sqrt (r ^ 2 + α ^ 2) := calc
    α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα).symm
    _ ≤ Real.sqrt (r ^ 2 + α ^ 2) := Real.sqrt_le_sqrt hle
  linarith

theorem abs_sub_le_etaAlpha (α r : ℝ) : |r| - α ≤ etaAlpha α r := by
  dsimp [etaAlpha]
  have hle : r ^ 2 ≤ r ^ 2 + α ^ 2 := by linarith [sq_nonneg α]
  have hsq : |r| ≤ Real.sqrt (r ^ 2 + α ^ 2) := calc
    |r| = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
    _ ≤ Real.sqrt (r ^ 2 + α ^ 2) := Real.sqrt_le_sqrt hle
  linarith

theorem contDiff_etaAlpha {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (etaAlpha α) := by
  have hpos : ∀ r : ℝ, r ^ 2 + α ^ 2 ≠ 0 := fun r ↦ by positivity
  exact (((contDiff_id.pow 2).add contDiff_const).sqrt hpos).sub contDiff_const

theorem hasDerivAt_etaAlpha {α : ℝ} (hα : 0 < α) (r : ℝ) :
    HasDerivAt (etaAlpha α) (r / Real.sqrt (r ^ 2 + α ^ 2)) r := by
  have hpos : r ^ 2 + α ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + α ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const (α ^ 2))
  have hsqrt := (hinner.sqrt hpos).sub_const α
  refine hsqrt.congr_deriv ?_
  have hsq : Real.sqrt (r ^ 2 + α ^ 2) ≠ 0 := by positivity
  field_simp

theorem abs_deriv_etaAlpha_le_one {α : ℝ} (hα : 0 < α) (r : ℝ) :
    |deriv (etaAlpha α) r| ≤ 1 := by
  rw [(hasDerivAt_etaAlpha hα r).deriv, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  refine (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_
  calc |r| = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
    _ ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg α] : r ^ 2 ≤ r ^ 2 + α ^ 2)

theorem abs_etaAlpha_sub_mul_deriv_le {α : ℝ} (hα : 0 < α) (r : ℝ) :
    |etaAlpha α r - r * deriv (etaAlpha α) r| ≤ α := by
  rw [(hasDerivAt_etaAlpha hα r).deriv]
  dsimp [etaAlpha]
  set S : ℝ := Real.sqrt (r ^ 2 + α ^ 2)
  have hS_pos : 0 < S := by positivity
  have hS_sq : S ^ 2 = r ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hS_ge : α ≤ S := calc
    α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
    _ ≤ Real.sqrt (r ^ 2 + α ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg r] : α ^ 2 ≤ r ^ 2 + α ^ 2)
  have heq : S - α - r * (r / S) = α ^ 2 / S - α := by
    field_simp
    nlinarith [hS_sq]
  rw [heq, abs_le]
  have h1 : α ^ 2 / S ≤ α := (div_le_iff₀ hS_pos).mpr (by nlinarith)
  have h2 : 0 ≤ α ^ 2 / S := by positivity
  constructor <;> linarith

theorem etaAlpha_zero {α : ℝ} (hα : 0 ≤ α) : etaAlpha α 0 = 0 := by
  dsimp [etaAlpha]
  rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hα, sub_self]

theorem abs_etaAlpha_sub_le {α : ℝ} (hα : 0 < α) (r₁ r₂ : ℝ) :
    |etaAlpha α r₁ - etaAlpha α r₂| ≤ |r₁ - r₂| := by
  have hdiff : ∀ r : ℝ, DifferentiableAt ℝ (etaAlpha α) r := fun r ↦
    ((contDiff_etaAlpha hα).differentiable (by simp) r)
  have hbd : ∀ r ∈ (univ : Set ℝ), ‖deriv (etaAlpha α) r‖ ≤ (1 : ℝ) := fun r _ ↦ by
    rw [Real.norm_eq_abs]; exact abs_deriv_etaAlpha_le_one hα r
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun r _ ↦ hdiff r) hbd (mem_univ r₂)
      (mem_univ r₁)

theorem abs_etaAlpha_le {α : ℝ} (hα : 0 < α) (r : ℝ) : |etaAlpha α r| ≤ |r| := by
  simpa only [etaAlpha_zero hα.le, sub_zero] using abs_etaAlpha_sub_le hα r 0

/-- Linear cone profile `R₀ + M_b (T - t) + 2 - √(x² + 1)` inside `coneCutoff`. -/
def coneTheta (R₀ M_b T t x : ℝ) : ℝ :=
  R₀ + M_b * (T - t) + 2 - Real.sqrt (x ^ 2 + 1)

/-- Smooth finite-speed-of-propagation backward cone cutoff equal to `1` on `[0, T] × [-R₀, R₀]`
and supported inside `[-R₀ - M_b T - 2, R₀ + M_b T + 2]`. -/
def coneCutoff (R₀ M_b T t x : ℝ) : ℝ :=
  Real.smoothTransition (coneTheta R₀ M_b T t x)

theorem coneCutoff_bounds (R₀ M_b T t x : ℝ) :
    0 ≤ coneCutoff R₀ M_b T t x ∧ coneCutoff R₀ M_b T t x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_coneCutoff (R₀ M_b T : ℝ) :
    ContDiff ℝ ∞ (uncurry (coneCutoff R₀ M_b T)) := by
  have hpos : ∀ p : ℝ × ℝ, p.2 ^ 2 + 1 ≠ 0 := fun p ↦ by positivity
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ coneTheta R₀ M_b T p.1 p.2) :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst))).add
      contDiff_const).sub (((contDiff_snd.pow 2).add contDiff_const).sqrt hpos)
  exact Real.smoothTransition.contDiff.comp hθ

theorem coneCutoff_eq_one {R₀ M_b T : ℝ} (hMb : 0 ≤ M_b) {t x : ℝ}
    (ht : t ≤ T) (hx : |x| ≤ R₀) : coneCutoff R₀ M_b T t x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  dsimp [coneTheta]
  have hsq : Real.sqrt (x ^ 2 + 1) ≤ |x| + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  have hmt : 0 ≤ M_b * (T - t) := mul_nonneg hMb (sub_nonneg.mpr ht)
  linarith

theorem coneCutoff_eq_zero {R₀ M_b T : ℝ} (hMb : 0 ≤ M_b) {t x : ℝ}
    (ht : 0 ≤ t) (hx : R₀ + M_b * T + 2 ≤ |x|) : coneCutoff R₀ M_b T t x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  dsimp [coneTheta]
  have hsq : |x| ≤ Real.sqrt (x ^ 2 + 1) := calc
    |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith : x ^ 2 ≤ x ^ 2 + 1)
  have hmt : M_b * (T - t) ≤ M_b * T := mul_le_mul_of_nonneg_left (by linarith) hMb
  linarith

theorem coneCutoff_hasDerivAt_time (R₀ M_b T t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coneCutoff R₀ M_b T s x)
      (deriv Real.smoothTransition (coneTheta R₀ M_b T t x) * (-M_b)) t := by
  have hθ : HasDerivAt (fun s : ℝ ↦ coneTheta R₀ M_b T s x) (-M_b) t := by
    have hs := ((hasDerivAt_id t).const_sub T).const_mul M_b
    have ha := ((hs.const_add R₀).add_const 2).sub_const (Real.sqrt (x ^ 2 + 1))
    exact ha.congr_deriv (by ring)
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (coneTheta R₀ M_b T t x) |>.hasDerivAt
  exact hs.comp t hθ

theorem coneCutoff_hasDerivAt_space (R₀ M_b T t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ coneCutoff R₀ M_b T t y)
      (deriv Real.smoothTransition (coneTheta R₀ M_b T t x) *
        (-(x / Real.sqrt (x ^ 2 + 1)))) x := by
  have hpos : x ^ 2 + 1 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + 1)) (x / Real.sqrt (x ^ 2 + 1)) x := by
    refine (hinner.sqrt hpos).congr_deriv ?_
    have hne : Real.sqrt (x ^ 2 + 1) ≠ 0 := by positivity
    field_simp
  have hθ := hsqrt.const_sub (R₀ + M_b * (T - t) + 2)
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (coneTheta R₀ M_b T t x) |>.hasDerivAt
  exact hs.comp x hθ

theorem coneCutoff_deriv_transport_nonpos {R₀ M_b T : ℝ} {bval : ℝ} (hbd : |bval| ≤ M_b)
    (t x : ℝ) :
    deriv (fun s : ℝ ↦ coneCutoff R₀ M_b T s x) t +
      bval * deriv (fun y : ℝ ↦ coneCutoff R₀ M_b T t y) x ≤ 0 := by
  rw [(coneCutoff_hasDerivAt_time R₀ M_b T t x).deriv,
    (coneCutoff_hasDerivAt_space R₀ M_b T t x).deriv]
  have hd_nn : 0 ≤ deriv Real.smoothTransition (coneTheta R₀ M_b T t x) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hfrac : |x / Real.sqrt (x ^ 2 + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    refine (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_
    calc |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith : x ^ 2 ≤ x ^ 2 + 1)
  have hmul : bval * (-(x / Real.sqrt (x ^ 2 + 1))) ≤ M_b := by
    calc bval * (-(x / Real.sqrt (x ^ 2 + 1)))
        ≤ |bval * (-(x / Real.sqrt (x ^ 2 + 1)))| := le_abs_self _
      _ = |bval| * |x / Real.sqrt (x ^ 2 + 1)| := by rw [abs_mul, abs_neg]
      _ ≤ M_b * 1 := mul_le_mul hbd hfrac (abs_nonneg _) ((abs_nonneg _).trans hbd)
      _ = M_b := mul_one _
  calc deriv Real.smoothTransition (coneTheta R₀ M_b T t x) * (-M_b) +
        bval * (deriv Real.smoothTransition (coneTheta R₀ M_b T t x) *
          (-(x / Real.sqrt (x ^ 2 + 1))))
      = deriv Real.smoothTransition (coneTheta R₀ M_b T t x) *
          (-M_b + bval * (-(x / Real.sqrt (x ^ 2 + 1)))) := by ring
    _ ≤ deriv Real.smoothTransition (coneTheta R₀ M_b T t x) * 0 :=
        mul_le_mul_of_nonneg_left (by linarith) hd_nn
    _ = 0 := mul_zero _

theorem exists_init_test_func {T : ℝ} (hT : 0 < T) :
    ∃ ψ₀ : ℝ → ℝ, ContDiff ℝ ∞ ψ₀ ∧ HasCompactSupport ψ₀ ∧
      tsupport ψ₀ ⊆ Ioo (-1 : ℝ) T ∧ ψ₀ 0 = 1 := by
  let r : ℝ := min (1 / 2) (T / 2)
  have hr : 0 < r := lt_min (by norm_num) (div_pos hT (by norm_num))
  let ψ₀ : ℝ → ℝ := fun t ↦
    Real.smoothTransition (2 * (t + r) / r) * Real.smoothTransition (2 * (r - t) / r)
  have hdiff : ContDiff ℝ ∞ ψ₀ :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const r)).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const r))
  have hsupp_sub : tsupport ψ₀ ⊆ Icc (-r) r := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · have hle : 2 * (t + r) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
      exact ht (by dsimp [ψ₀]; rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul])
    · have hle : 2 * (r - t) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
      exact ht (by dsimp [ψ₀]; rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero])
  have hsub_Ioo : Icc (-r) r ⊆ Ioo (-1 : ℝ) T := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (1 / 2 : ℝ) (T / 2)],
     by linarith [ht.2, min_le_right (1 / 2 : ℝ) (T / 2)]⟩
  have h0 : ψ₀ 0 = 1 := by
    dsimp [ψ₀]
    have hge : 1 ≤ 2 * (0 + r) / r := by
      have : 2 * (0 + r) / r = 2 := by field_simp; ring
      linarith
    have hge2 : 1 ≤ 2 * (r - 0) / r := by
      have : 2 * (r - 0) / r = 2 := by field_simp; ring
      linarith
    rw [Real.smoothTransition.one_of_one_le hge, Real.smoothTransition.one_of_one_le hge2, mul_one]
  exact ⟨ψ₀, hdiff, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_tsupport ψ₀ |>.trans hsupp_sub), hsupp_sub.trans hsub_Ioo, h0⟩

theorem linearTransport_ibp_kernel {δ : ℝ} (hδ : 0 < δ) {bs : ℝ → ℝ} {L_b : ℝ}
    (hLb : 0 ≤ L_b) (hbs_lip : ∀ x₁ x₂ : ℝ, |bs x₁ - bs x₂| ≤ L_b * |x₁ - x₂|) (x : ℝ) :
    ∫ z : ℝ, deriv (ltBump δ) z * (bs x - bs (x - z)) =
      - ∫ z : ℝ, ltBump δ z * deriv bs (x - z) := by
  let R : ℝ := δ + 1
  have hbs_lw : LipschitzWith ⟨L_b, hLb⟩ bs := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact hbs_lip x₁ x₂
  have hg_lip : ∀ a ∈ uIcc (-R) R, ∀ b ∈ uIcc (-R) R,
      |(bs x - bs (x - a)) - (bs x - bs (x - b))| ≤ L_b * |a - b| := fun a _ b _ ↦ by
    rw [show (bs x - bs (x - a)) - (bs x - bs (x - b)) = bs (x - b) - bs (x - a) by ring]
    calc |bs (x - b) - bs (x - a)| ≤ L_b * |(x - b) - (x - a)| := hbs_lip _ _
      _ = L_b * |a - b| := by
        rw [show (x - b) - (x - a) = a - b by ring]
  have hg_bd : ∀ a ∈ uIcc (-R) R, |bs x - bs (x - a)| ≤ L_b * R + 1 := fun a ha ↦ by
    rw [uIcc_of_le (by dsimp [R]; linarith)] at ha
    calc |bs x - bs (x - a)| ≤ L_b * |x - (x - a)| := hbs_lip _ _
      _ = L_b * |a| := by ring_nf
      _ ≤ L_b * R := by gcongr; exact abs_le.mpr ha
      _ ≤ L_b * R + 1 := by linarith
  obtain ⟨Kf, Mf, hKf, hMf, hf_lip, hf_bd⟩ :=
    exists_lipschitzOnWith_of_contDiff (contDiff_ltBump δ |>.of_le (by simp)) (-R) R
  obtain ⟨KF, hKF⟩ :=
    exists_lipschitzOnWith_mul hKf hLb hMf (by positivity) hf_lip hg_lip hf_bd hg_bd
  have hAC :
      AbsolutelyContinuousOnInterval (fun z ↦ ltBump δ z * (bs x - bs (x - z))) (-R) R :=
    hKF.absolutelyContinuousOnInterval
  have hFTC := hAC.integral_deriv_eq_sub
  have hR_le : δ ≤ |R| := by dsimp [R]; rw [abs_of_pos (by positivity)]; linarith
  have hmR_le : δ ≤ |-R| := by rwa [abs_neg]
  have hdiff_ae : ∀ᵐ z : ℝ ∂volume,
      deriv (fun z ↦ ltBump δ z * (bs x - bs (x - z))) z =
        deriv (ltBump δ) z * (bs x - bs (x - z)) + ltBump δ z * deriv bs (x - z) := by
    have hdiff_bs : ∀ᵐ z : ℝ ∂volume, DifferentiableAt ℝ bs (x - z) := by
      have hmp : MeasurePreserving (fun z : ℝ ↦ x + -z) volume volume :=
        (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      simpa only [← sub_eq_add_neg] using
        hmp.quasiMeasurePreserving.ae hbs_lw.ae_differentiableAt_real
    filter_upwards [hdiff_bs] with z hz
    have h1 : HasDerivAt (ltBump δ) (deriv (ltBump δ) z) z :=
      ((contDiff_ltBump δ).differentiable (by simp) z).hasDerivAt
    have hsub : HasDerivAt (fun w : ℝ ↦ x - w) (-1) z := (hasDerivAt_id z).const_sub x
    have hcomp : HasDerivAt (fun w : ℝ ↦ bs (x - w)) (deriv bs (x - z) * (-1)) z :=
      hz.hasDerivAt.comp z hsub
    have h2 : HasDerivAt (fun w : ℝ ↦ bs x - bs (x - w)) (deriv bs (x - z)) z := by
      have hc := (hasDerivAt_const z (bs x)).sub hcomp
      exact hc.congr_deriv (by ring)
    exact (h1.mul h2).deriv
  have hcongr : ∫ z in (-R)..R, deriv (fun z ↦ ltBump δ z * (bs x - bs (x - z))) z =
      ∫ z in (-R)..R, (deriv (ltBump δ) z * (bs x - bs (x - z)) +
        ltBump δ z * deriv bs (x - z)) :=
    intervalIntegral.integral_congr_ae (hdiff_ae.mono fun z hz _ ↦ hz)
  rw [ltBump_eq_zero_of_le_abs hδ hR_le, ltBump_eq_zero_of_le_abs hδ hmR_le,
    zero_mul, zero_mul, sub_zero] at hFTC
  rw [hFTC] at hcongr
  have hint1 : IntervalIntegrable (fun z ↦ deriv (ltBump δ) z * (bs x - bs (x - z)))
      volume (-R) R := by
    have hcont : Continuous (fun z ↦ deriv (ltBump δ) z * (bs x - bs (x - z))) :=
      ((contDiff_ltBump δ).continuous_deriv (by simp)).mul
        (continuous_const.sub (hbs_lw.continuous.comp (continuous_const.sub continuous_id)))
    exact hcont.intervalIntegrable (-R) R
  have hint2 : IntervalIntegrable (fun z ↦ ltBump δ z * deriv bs (x - z)) volume (-R) R := by
    have hm : AEStronglyMeasurable (fun z ↦ ltBump δ z * deriv bs (x - z)) volume :=
      ((contDiff_ltBump δ).continuous.measurable.mul
        ((measurable_deriv bs).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    refine (intervalIntegrable_const (c := Mf * L_b) (a := -R) (b := R)).mono_fun' hm.restrict
      (Eventually.of_forall fun z ↦ ?_)
    have hb_le : |deriv bs (x - z)| ≤ L_b := by
      have hn := norm_deriv_le_of_lipschitz hbs_lw (x₀ := x - z)
      rw [Real.norm_eq_abs] at hn
      exact hn
    dsimp only
    by_cases hz : δ ≤ |z|
    · rw [ltBump_eq_zero_of_le_abs hδ hz, zero_mul, norm_zero]
      positivity
    · push Not at hz
      have hmem : z ∈ uIcc (-R) R := by
        rw [uIcc_of_le (by dsimp [R]; linarith)]
        exact ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf_bd z hmem) hb_le (abs_nonneg _) hMf
  rw [intervalIntegral.integral_add hint1 hint2] at hcongr
  have hfull1 : ∫ z in (-R)..R, deriv (ltBump δ) z * (bs x - bs (x - z)) =
      ∫ z : ℝ, deriv (ltBump δ) z * (bs x - bs (x - z)) := by
    rw [intervalIntegral.integral_of_le (by dsimp [R]; linarith),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ioc (-R) R
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hge : δ ≤ |z| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
        rcases hz with h1 | h2
        · dsimp [R] at h1; exact le_trans (by linarith) (neg_le_abs z)
        · dsimp [R] at h2; exact le_trans (by linarith) (le_abs_self z)
      dsimp only
      rw [deriv_ltBump_eq_zero_of_le_abs hδ hge, zero_mul]
  have hfull2 : ∫ z in (-R)..R, ltBump δ z * deriv bs (x - z) =
      ∫ z : ℝ, ltBump δ z * deriv bs (x - z) := by
    rw [intervalIntegral.integral_of_le (by dsimp [R]; linarith),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ioc (-R) R
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hge : δ ≤ |z| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
        rcases hz with h1 | h2
        · dsimp [R] at h1; exact le_trans (by linarith) (neg_le_abs z)
        · dsimp [R] at h2; exact le_trans (by linarith) (le_abs_self z)
      dsimp only
      rw [ltBump_eq_zero_of_le_abs hδ hge, zero_mul]
  rw [hfull1, hfull2] at hcongr
  linarith

end TransportMollifiersAndCutoffs

section ConvolutionDefs

/-- Spatial mollification `j_δ * g(t, ·)` of a bounded measurable density `g`. -/
def ltConv (δ : ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y : ℝ, ltBump δ (x - y) * g t y

theorem ltConv_def (δ : ℝ) (g : ℝ → ℝ → ℝ) :
    ltConv δ g = fun t x ↦ ∫ y : ℝ, ltBump δ (x - y) * g t y := by rfl

@[simp]
theorem ltConv_apply (δ : ℝ) (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    ltConv δ g t x = ∫ y : ℝ, ltBump δ (x - y) * g t y := by rfl

/-- Mollified flux derivative `(j_δ' * (b g))(t, x)`. -/
def ltFluxConv (δ : ℝ) (b g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y : ℝ, deriv (ltBump δ) (x - y) * b t y * g t y

theorem ltFluxConv_def (δ : ℝ) (b g : ℝ → ℝ → ℝ) :
    ltFluxConv δ b g = fun t x ↦ ∫ y : ℝ, deriv (ltBump δ) (x - y) * b t y * g t y := by rfl

@[simp]
theorem ltFluxConv_apply (δ : ℝ) (b g : ℝ → ℝ → ℝ) (t x : ℝ) :
    ltFluxConv δ b g t x = ∫ y : ℝ, deriv (ltBump δ) (x - y) * b t y * g t y := by rfl

/-- Friedrichs commutator error `b ∂_x(j_δ * g) + (∂_x b)(j_δ * g) - j_δ' * (b g)`. -/
def ltCommutator (δ : ℝ) (b g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  b t x * deriv (ltConv δ g t) x + deriv (b t) x * ltConv δ g t x - ltFluxConv δ b g t x

theorem ltCommutator_def (δ : ℝ) (b g : ℝ → ℝ → ℝ) :
    ltCommutator δ b g = fun t x ↦
      b t x * deriv (ltConv δ g t) x + deriv (b t) x * ltConv δ g t x -
        ltFluxConv δ b g t x := by rfl

@[simp]
theorem ltCommutator_apply (δ : ℝ) (b g : ℝ → ℝ → ℝ) (t x : ℝ) :
    ltCommutator δ b g t x =
      b t x * deriv (ltConv δ g t) x + deriv (b t) x * ltConv δ g t x -
        ltFluxConv δ b g t x := by rfl

theorem hasDerivAt_ltConv {δ M : ℝ} (hδ : 0 < δ) (_hM : 0 ≤ M)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (uncurry g)) (hg_bd : ∀ t y : ℝ, |g t y| ≤ M)
    (t x₀ : ℝ) :
    HasDerivAt (ltConv δ g t) (∫ y : ℝ, deriv (ltBump δ) (x₀ - y) * g t y) x₀ := by
  obtain ⟨Cd, hCd⟩ :=
    ((contDiff_ltBump δ).continuous_deriv (by simp)).bounded_above_of_compact_support
      (hasCompactSupport_ltBump hδ).deriv
  let C : ℝ := max Cd 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCd_le : ∀ z : ℝ, |deriv (ltBump δ) z| ≤ C := fun z ↦
    ((Real.norm_eq_abs _).symm.trans_le (hCd z)).trans (le_max_left _ _)
  let F : ℝ → ℝ → ℝ := fun x y ↦ ltBump δ (x - y) * g t y
  let F' : ℝ → ℝ → ℝ := fun x y ↦ deriv (ltBump δ) (x - y) * g t y
  let bound : ℝ → ℝ := (Icc (x₀ - δ - 1) (x₀ + δ + 1)).indicator (fun _ ↦ C * M)
  have hg_t : Measurable (g t) := hg_meas.comp (measurable_const.prodMk measurable_id)
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) volume := fun x ↦
    (((contDiff_ltBump δ).continuous.comp
      (continuous_const.sub continuous_id)).measurable.mul hg_t).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have hj : Integrable (fun y : ℝ ↦ ltBump δ (x₀ - y)) volume := by
      simpa [sub_eq_add_neg] using (integrable_ltBump hδ).comp_sub_left x₀
    refine (hj.const_mul M).mono' (hF_meas x₀) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg hδ.le _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_bd t y) (ltBump_nonneg hδ.le _)
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    ((((contDiff_ltBump δ).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id)).measurable.mul hg_t).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have hdom : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1, ‖F' x y‖ ≤ bound y := by
    refine Eventually.of_forall fun y x hx ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    by_cases hy : y ∈ Icc (x₀ - δ - 1) (x₀ + δ + 1)
    · dsimp only [bound]
      rw [Set.indicator_of_mem hy]
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCd_le _) (hg_bd t y) (abs_nonneg _) hC
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hy]
      have hge : δ ≤ |x - y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h1 | h2
        · exact le_trans (by linarith [(abs_lt.mp hx).1]) (le_abs_self _)
        · exact le_trans (by linarith [(abs_lt.mp hx).2]) (neg_le_abs _)
      dsimp only [F']
      rw [deriv_ltBump_eq_zero_of_le_abs hδ hge, zero_mul, norm_zero]
  have hderiv : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (fun x ↦ F x y) (F' x y) x := by
    refine Eventually.of_forall fun y x _ ↦ ?_
    have h1 : HasDerivAt (ltBump δ) (deriv (ltBump δ) (x - y)) (x - y) :=
      ((contDiff_ltBump δ).differentiable (by simp) (x - y)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℝ ↦ z - y) 1 x := (hasDerivAt_id x).sub_const y
    simpa [F, F'] using (h1.comp x h2).mul_const (g t y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hdom hbound_int hderiv).2

theorem abs_ltConv_le {δ M : ℝ} (hδ : 0 < δ) (_hM : 0 ≤ M)
    {g : ℝ → ℝ → ℝ} (_hg_meas : Measurable (uncurry g)) (hg_bd : ∀ t y : ℝ, |g t y| ≤ M)
    (t x : ℝ) : |ltConv δ g t x| ≤ M := by
  rw [ltConv_apply, ← Real.norm_eq_abs]
  have hj : Integrable (fun y : ℝ ↦ ltBump δ (x - y)) volume := by
    simpa [sub_eq_add_neg] using (integrable_ltBump hδ).comp_sub_left x
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ y : ℝ, ‖ltBump δ (x - y) * g t y‖ ≤ ∫ y : ℝ, M * ltBump δ (x - y) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hj.const_mul M) (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ltBump_nonneg hδ.le _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_bd t y) (ltBump_nonneg hδ.le _)
  refine hle.trans_eq ?_
  rw [integral_const_mul,
    show ∫ y : ℝ, ltBump δ (x - y) = 1 from by
      simpa [sub_eq_add_neg] using
        (integral_sub_left_eq_self (ltBump δ) volume x).trans (integral_ltBump hδ),
    mul_one]

end ConvolutionDefs

end Papers.arxiv_2311_14528
