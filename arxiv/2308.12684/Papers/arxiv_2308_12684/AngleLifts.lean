module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Topology.Covering.Convex

/-!
# Angle Lifts for Unit-Circle Functions

This module provides continuous and smooth lifting results modulo $2\pi\mathbb{Z}$ for unit-circle
functions `(c, s)` with `c^2 + s^2 = 1`:

* `cos_eq_and_sin_eq_iff`: two reals have identical cosine and sine iff they differ by an
  integer multiple of `2π`.
* `exists_smooth_angle_lift_of_sq_add_sq_eq_one`: any $C^\infty$ map `ℝ → S^1` lifts to a
  $C^\infty$ angle function `θ : ℝ → ℝ`.
* `exists_continuousOn_Icc_angle_lift_of_sq_add_sq_eq_one`: any continuous map `[a, b] → S^1`
  lifts to a continuous angle function on `[a, b]`.
* `exists_int_sub_eq_two_mul_int_mul_pi_of_continuousOn`: two continuous lifts on a
  preconnected subset of `ℝ` differ by a constant integer multiple of `2π`.
* `eq_of_continuousOn_Icc_cos_ne_zero_of_sub_eq_two_mul_int_mul_pi`: if a continuous angle
  on `[a, b]` satisfies `cos (θ t) ≠ 0` everywhere on `[a, b]` and `θ b - θ a ∈ 2πℤ`, then
  `θ b = θ a`.
-/

public section

open Filter Function Set TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section AngleLifts

/-- Two angles satisfy `cos θ₁ = cos θ₂` and `sin θ₁ = sin θ₂` if and only if
`θ₁ - θ₂ = 2 k π` for some `k : ℤ`. -/
theorem cos_eq_and_sin_eq_iff {θ₁ θ₂ : ℝ} :
    (Real.cos θ₁ = Real.cos θ₂ ∧ Real.sin θ₁ = Real.sin θ₂) ↔
      ∃ k : ℤ, θ₁ - θ₂ = 2 * (k : ℝ) * Real.pi := by
  constructor
  · rintro ⟨hc, hs⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have heq : θ₁ = θ₂ + k * (2 * Real.pi) := by linarith
    rw [heq]
    exact ⟨Real.cos_periodic.int_mul k θ₂, Real.sin_periodic.int_mul k θ₂⟩

/-- Helper: an integer-valued continuous function on a preconnected domain is constant. -/
private theorem eq_of_continuousOn_int_div {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (hint : ∀ t ∈ s, ∃ k : ℤ, f t = k)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  let g : s → ℤ := fun t ↦ Classical.choose (hint t.1 t.2)
  have hg_eq (t : s) : (g t : ℝ) = f t.1 := (Classical.choose_spec (hint t.1 t.2)).symm
  have hpre : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hg_cont : Continuous g := by
    rw [Int.isClosedEmbedding_coe_real.toIsInducing.continuous_iff]
    have hcomp : ((↑) : ℤ → ℝ) ∘ g = f ∘ Subtype.val := funext hg_eq
    rw [hcomp]
    exact hf.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hconst : g ⟨t₁, ht₁⟩ = g ⟨t₂, ht₂⟩ := by
    by_contra hne
    have hs₁ : IsOpen (g ⁻¹' {g ⟨t₁, ht₁⟩}) := (isOpen_discrete _).preimage hg_cont
    have hs₂ : IsOpen (g ⁻¹' {g ⟨t₁, ht₁⟩}ᶜ) := (isOpen_discrete _).preimage hg_cont
    have hcov : (univ : Set s) ⊆ g ⁻¹' {g ⟨t₁, ht₁⟩} ∪ g ⁻¹' {g ⟨t₁, ht₁⟩}ᶜ := fun _ _ ↦ by
      simp
    have hdisj := hpre.isPreconnected_univ _ _ hs₁ hs₂ hcov
      ⟨⟨t₁, ht₁⟩, mem_univ _, rfl⟩ ⟨⟨t₂, ht₂⟩, mem_univ _, fun h ↦ hne h.symm⟩
    rcases hdisj with ⟨_, _, h1, h2⟩
    exact h2 h1
  calc f t₁ = (g ⟨t₁, ht₁⟩ : ℝ) := (hg_eq ⟨t₁, ht₁⟩).symm
    _ = (g ⟨t₂, ht₂⟩ : ℝ) := congrArg Int.cast hconst
    _ = f t₂ := hg_eq ⟨t₂, ht₂⟩

/-- **Smooth angle lift of a `C^∞` unit-circle map**: if `c, s : ℝ → ℝ` are `C^∞` with
`c t ^ 2 + s t ^ 2 = 1` for all `t`, then there exists `θ : ℝ → ℝ` of class `C^∞` such that
`cos (θ t) = c t` and `sin (θ t) = s t` for all `t : ℝ`. -/
theorem exists_smooth_angle_lift_of_sq_add_sq_eq_one {c s : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hunit : ∀ t, c t ^ 2 + s t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ t, Real.cos (θ t) = c t ∧ Real.sin (θ t) = s t := by
  let Φ : ℝ → Circle := fun t ↦ ⟨(c t : ℂ) + (s t : ℂ) * Complex.I,
    mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_add_mul_I]
      calc √(c t ^ 2 + s t ^ 2) = √1 := by rw [hunit t]
        _ = 1 := Real.sqrt_one)⟩
  have hΦ_cont : Continuous Φ :=
    Continuous.subtype_mk (by fun_prop) _
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (Φ 0)
  have hcov : IsCoveringMap Circle.exp := Circle.isCoveringMap_exp
  let Φ_u : C((univ : Set ℝ), Circle) := ⟨fun x ↦ Φ x.1, hΦ_cont.comp continuous_subtype_val⟩
  obtain ⟨⟨θ_u, hθc_u⟩, ⟨_, hθ_lift_u⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts_of_convex convex_univ Φ_u ⟨0, mem_univ 0⟩ θ₀ hθ₀
  let θ : ℝ → ℝ := fun t ↦ θ_u ⟨t, mem_univ t⟩
  have hθc : Continuous θ := hθc_u.comp (continuous_id.subtype_mk mem_univ)
  have hcs (t : ℝ) : Real.cos (θ t) = c t ∧ Real.sin (θ t) = s t := by
    have ht : Circle.exp (θ t) = Φ t := congrFun hθ_lift_u ⟨t, mem_univ t⟩
    have hval := congrArg Subtype.val ht
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hval
    have hre := congrArg Complex.re hval
    have him := congrArg Complex.im hval
    simp only [Φ, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add] at hre him
    exact ⟨hre, him⟩
  have hθ_smooth : ContDiff ℝ ∞ θ := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    have hunit₀ := hunit t₀
    have hne : c t₀ ≠ 0 ∨ s t₀ ≠ 0 := by
      by_contra h
      push Not at h
      simp [h.1, h.2] at hunit₀
    rcases hne with hc0 | hs0
    · have hopen : IsOpen {t : ℝ | c t ≠ 0} := isOpen_ne.preimage hc.continuous
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hc0
      let ψ : ℝ → ℝ := fun t ↦ Real.arctan (s t / c t)
      have hψ_at : ContDiffAt ℝ ∞ ψ t₀ :=
        (hs.contDiffAt.div hc.contDiffAt hc0).arctan
      have hconst : ∀ t ∈ Metric.ball t₀ δ, θ t - ψ t = θ t₀ - ψ t₀ := by
        have hsin0 : ∀ t ∈ Metric.ball t₀ δ, Real.sin (θ t - ψ t) = 0 := by
          intro t ht
          have hct : c t ≠ 0 := hball ht
          rw [Real.sin_sub, (hcs t).1, (hcs t).2, Real.sin_arctan, Real.cos_arctan]
          have hsq : 1 + (s t / c t) ^ 2 = (1 / c t) ^ 2 := by
            field_simp [hct]
            linarith [hunit t]
          rw [hsq, Real.sqrt_sq_eq_abs]
          rcases lt_or_gt_of_ne hct with hneg | hpos
          · rw [abs_div, abs_one, abs_of_neg hneg]
            field_simp [hct]
            ring
          · rw [abs_div, abs_one, abs_of_pos hpos]
            field_simp [hct]
            ring
        have hcont : ContinuousOn (fun t ↦ (θ t - ψ t) / Real.pi) (Metric.ball t₀ δ) := by
          refine ContinuousOn.div_const (ContinuousOn.sub hθc.continuousOn ?_) Real.pi
          exact Real.continuous_arctan.comp_continuousOn
            (hs.continuous.continuousOn.div hc.continuous.continuousOn fun t ht ↦ hball ht)
        have hint : ∀ t ∈ Metric.ball t₀ δ, ∃ k : ℤ, (θ t - ψ t) / Real.pi = k := fun t ht ↦ by
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsin0 t ht)
          exact ⟨k, by rw [← hk, mul_div_cancel_right₀ _ Real.pi_ne_zero]⟩
        intro t ht
        have h := congrArg (· * Real.pi) (eq_of_continuousOn_int_div
          (convex_ball t₀ δ).isPreconnected hcont hint ht (Metric.mem_ball_self hδ))
        rwa [div_mul_cancel₀ _ Real.pi_ne_zero, div_mul_cancel₀ _ Real.pi_ne_zero] at h
      have hθ_eq : θ =ᶠ[𝓝 t₀] fun t ↦ ψ t + (θ t₀ - ψ t₀) := by
        filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
        linarith [hconst t ht]
      exact (hψ_at.add contDiffAt_const).congr_of_eventuallyEq hθ_eq
    · have hopen : IsOpen {t : ℝ | s t ≠ 0} := isOpen_ne.preimage hs.continuous
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hs0
      let ψ : ℝ → ℝ := fun t ↦ Real.pi / 2 - Real.arctan (c t / s t)
      have hψ_at : ContDiffAt ℝ ∞ ψ t₀ :=
        contDiffAt_const.sub (hc.contDiffAt.div hs.contDiffAt hs0).arctan
      have hconst : ∀ t ∈ Metric.ball t₀ δ, θ t - ψ t = θ t₀ - ψ t₀ := by
        have hsin0 : ∀ t ∈ Metric.ball t₀ δ, Real.sin (θ t - ψ t) = 0 := by
          intro t ht
          have hst : s t ≠ 0 := hball ht
          rw [Real.sin_sub, (hcs t).1, (hcs t).2]
          simp only [ψ, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
            Real.cos_arctan, Real.sin_arctan]
          have hsq : 1 + (c t / s t) ^ 2 = (1 / s t) ^ 2 := by
            field_simp [hst]
            linarith [hunit t]
          rw [hsq, Real.sqrt_sq_eq_abs]
          rcases lt_or_gt_of_ne hst with hneg | hpos
          · rw [abs_div, abs_one, abs_of_neg hneg]
            field_simp [hst]
            ring
          · rw [abs_div, abs_one, abs_of_pos hpos]
            field_simp [hst]
            ring
        have hcont : ContinuousOn (fun t ↦ (θ t - ψ t) / Real.pi) (Metric.ball t₀ δ) := by
          refine ContinuousOn.div_const (ContinuousOn.sub hθc.continuousOn ?_) Real.pi
          refine continuousOn_const.sub (Real.continuous_arctan.comp_continuousOn ?_)
          exact hc.continuous.continuousOn.div hs.continuous.continuousOn fun t ht ↦ hball ht
        have hint : ∀ t ∈ Metric.ball t₀ δ, ∃ k : ℤ, (θ t - ψ t) / Real.pi = k := fun t ht ↦ by
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsin0 t ht)
          exact ⟨k, by rw [← hk, mul_div_cancel_right₀ _ Real.pi_ne_zero]⟩
        intro t ht
        have h := congrArg (· * Real.pi) (eq_of_continuousOn_int_div
          (convex_ball t₀ δ).isPreconnected hcont hint ht (Metric.mem_ball_self hδ))
        rwa [div_mul_cancel₀ _ Real.pi_ne_zero, div_mul_cancel₀ _ Real.pi_ne_zero] at h
      have hθ_eq : θ =ᶠ[𝓝 t₀] fun t ↦ ψ t + (θ t₀ - ψ t₀) := by
        filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
        linarith [hconst t ht]
      exact (hψ_at.add contDiffAt_const).congr_of_eventuallyEq hθ_eq
  exact ⟨θ, hθ_smooth, hcs⟩

/-- **Continuous angle lift on a closed interval `[a, b]`**: if `c, s : ℝ → ℝ` are continuous on
`[a, b]` with `c t ^ 2 + s t ^ 2 = 1` for all `t ∈ [a, b]`, then there exists `θ : ℝ → ℝ`
continuous on `[a, b]` with `cos (θ t) = c t` and `sin (θ t) = s t` on `[a, b]`. -/
theorem exists_continuousOn_Icc_angle_lift_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ≤ b)
    {c s : ℝ → ℝ} (hc : ContinuousOn c (Icc a b)) (hs : ContinuousOn s (Icc a b))
    (hunit : ∀ t ∈ Icc a b, c t ^ 2 + s t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
      ∀ t ∈ Icc a b, Real.cos (θ t) = c t ∧ Real.sin (θ t) = s t := by
  let c' : ℝ → ℝ := fun t ↦ c (Set.projIcc a b hab t)
  let s' : ℝ → ℝ := fun t ↦ s (Set.projIcc a b hab t)
  have hc' : Continuous c' :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t ↦ (Set.projIcc a b hab t).2)
  have hs' : Continuous s' :=
    hs.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t ↦ (Set.projIcc a b hab t).2)
  have hunit' (t : ℝ) : c' t ^ 2 + s' t ^ 2 = 1 :=
    hunit _ (Set.projIcc a b hab t).2
  let Φ : ℝ → Circle := fun t ↦ ⟨(c' t : ℂ) + (s' t : ℂ) * Complex.I,
    mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_add_mul_I]
      calc √(c' t ^ 2 + s' t ^ 2) = √1 := by rw [hunit' t]
        _ = 1 := Real.sqrt_one)⟩
  have hΦ_cont : Continuous Φ :=
    Continuous.subtype_mk (by fun_prop) _
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (Φ a)
  let Φ_u : C((univ : Set ℝ), Circle) := ⟨fun x ↦ Φ x.1, hΦ_cont.comp continuous_subtype_val⟩
  obtain ⟨⟨θ_u, hθc_u⟩, ⟨_, hθ_lift_u⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_convex
      convex_univ Φ_u ⟨a, mem_univ a⟩ θ₀ hθ₀
  let θ : ℝ → ℝ := fun t ↦ θ_u ⟨t, mem_univ t⟩
  have hθc : Continuous θ := hθc_u.comp (continuous_id.subtype_mk mem_univ)
  refine ⟨θ, hθc.continuousOn, fun t ht ↦ ?_⟩
  have hproj : (Set.projIcc a b hab t : ℝ) = t := congrArg Subtype.val (Set.projIcc_of_mem hab ht)
  have ht_eq : Circle.exp (θ t) = Φ t := congrFun hθ_lift_u ⟨t, mem_univ t⟩
  have hval := congrArg Subtype.val ht_eq
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hval
  have hre := congrArg Complex.re hval
  have him := congrArg Complex.im hval
  simp only [Φ, c', s', hproj, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add] at hre him
  exact ⟨hre, him⟩

/-- **Two continuous angle lifts of the same unit-circle map on a preconnected set differ by a
constant integer multiple of `2π`**: if `θ₁, θ₂` are continuous on a preconnected set `s` and
`(cos (θ₁ t), sin (θ₁ t)) = (cos (θ₂ t), sin (θ₂ t))` for all `t ∈ s`, then there exists
`k : ℤ` such that `θ₁ t - θ₂ t = 2 * k * π` for all `t ∈ s`. -/
theorem exists_int_sub_eq_two_mul_int_mul_pi_of_continuousOn {s : Set ℝ} (hs : IsPreconnected s)
    {θ₁ θ₂ : ℝ → ℝ} (h₁ : ContinuousOn θ₁ s) (h₂ : ContinuousOn θ₂ s)
    (heq : ∀ t ∈ s, Real.cos (θ₁ t) = Real.cos (θ₂ t) ∧ Real.sin (θ₁ t) = Real.sin (θ₂ t)) :
    ∃ k : ℤ, ∀ t ∈ s, θ₁ t - θ₂ t = 2 * (k : ℝ) * Real.pi := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  have hint (t : ℝ) (ht : t ∈ s) : ∃ k : ℤ, (θ₁ t - θ₂ t) / (2 * Real.pi) = k := by
    obtain ⟨k, hk⟩ := cos_eq_and_sin_eq_iff.mp (heq t ht)
    refine ⟨k, ?_⟩
    rw [hk]
    field_simp [Real.pi_ne_zero]
  have hcont : ContinuousOn (fun t ↦ (θ₁ t - θ₂ t) / (2 * Real.pi)) s :=
    (h₁.sub h₂).div_const (2 * Real.pi)
  let g : s → ℤ := fun t ↦ Classical.choose (hint t.1 t.2)
  have hg_eq (t : s) : (g t : ℝ) = (θ₁ t.1 - θ₂ t.1) / (2 * Real.pi) :=
    (Classical.choose_spec (hint t.1 t.2)).symm
  refine ⟨g ⟨t₀, ht₀⟩, fun t ht ↦ ?_⟩
  have heq_div := eq_of_continuousOn_int_div hs hcont hint ht ht₀
  have hdiv : (θ₁ t - θ₂ t) / (2 * Real.pi) = (g ⟨t₀, ht₀⟩ : ℝ) := by
    rw [heq_div, ← hg_eq ⟨t₀, ht₀⟩]
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  calc θ₁ t - θ₂ t = (θ₁ t - θ₂ t) / (2 * Real.pi) * (2 * Real.pi) := (div_mul_cancel₀ _ h2pi).symm
    _ = 2 * (g ⟨t₀, ht₀⟩ : ℝ) * Real.pi := by rw [hdiv]; ring

/-- **Convex angle rigidity**: if `θ : ℝ → ℝ` is continuous on `[a, b]` with `cos (θ t) ≠ 0` for
all `t ∈ [a, b]` and `θ b - θ a = 2 k π` for some `k : ℤ`, then `θ b = θ a` (so `k = 0`).
Indeed `cos (θ t) ≠ 0` prevents `θ` from crossing `(m + 1/2) π`, trapping `θ [a, b]` inside an
open interval of length `π < 2π`. -/
theorem eq_of_continuousOn_Icc_cos_ne_zero_of_sub_eq_two_mul_int_mul_pi {a b : ℝ} (hab : a ≤ b)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hcos : ∀ t ∈ Icc a b, Real.cos (θ t) ≠ 0)
    {k : ℤ} (hdiff : θ b - θ a = 2 * (k : ℝ) * Real.pi) :
    θ b = θ a := by
  by_cases hk : k = 0
  · rw [hk, Int.cast_zero, mul_zero, zero_mul, sub_eq_zero] at hdiff
    exact hdiff
  · exfalso
    have habs : Real.pi ≤ |θ b - θ a| := by
      rw [hdiff, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      nlinarith [Real.pi_pos]
    have himg : IsConnected (θ '' Icc a b) :=
      ⟨⟨θ a, a, ⟨le_rfl, hab⟩, rfl⟩, isPreconnected_Icc.image θ hθ⟩
    have hsub : segment ℝ (θ a) (θ b) ⊆ θ '' Icc a b :=
      himg.isPreconnected.convex.segment_subset ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    set lo := min (θ a) (θ b)
    set hi := max (θ a) (θ b)
    have hlohi : Real.pi ≤ hi - lo := by
      simpa [lo, hi] using habs.trans_eq (by
        rcases le_total (θ a) (θ b) with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        · rw [min_eq_right h, max_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)])
    let m : ℤ := ⌊(lo - Real.pi / 2) / Real.pi⌋ + 1
    let x₀ : ℝ := (2 * (m : ℝ) + 1) * Real.pi / 2
    have hx₀_eq : x₀ = (m : ℝ) * Real.pi + Real.pi / 2 := by ring
    have hlo_lt : lo < x₀ := by
      rw [hx₀_eq]
      have h1 : (lo - Real.pi / 2) / Real.pi < (m : ℝ) := by
        simp [m]
      have h2 := (div_lt_iff₀ Real.pi_pos).mp h1
      linarith
    have hx₀_le_hi : x₀ ≤ hi := by
      rw [hx₀_eq]
      have h1 : ((m - 1 : ℤ) : ℝ) ≤ (lo - Real.pi / 2) / Real.pi := by
        simpa [m] using Int.floor_le ((lo - Real.pi / 2) / Real.pi)
      have h2 := (le_div_iff₀ Real.pi_pos).mp h1
      simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul] at h2
      linarith
    have hx₀_mem_seg : x₀ ∈ segment ℝ (θ a) (θ b) := by
      rw [segment_eq_image]
      rcases le_total (θ a) (θ b) with h | h
      · have h1 : lo = θ a := min_eq_left h
        have h2 : hi = θ b := max_eq_right h
        have hlt : θ a < x₀ := by linarith [hlo_lt]
        have hle : x₀ ≤ θ b := by linarith [hx₀_le_hi]
        have hsub_pos : 0 < θ b - θ a := by linarith
        refine ⟨(x₀ - θ a) / (θ b - θ a), ⟨div_nonneg (by linarith) hsub_pos.le,
          div_le_one_of_le₀ (by linarith) hsub_pos.le⟩, ?_⟩
        dsimp only
        rw [smul_eq_mul, smul_eq_mul]
        field_simp [hsub_pos.ne']
        ring
      · have h1 : lo = θ b := min_eq_right h
        have h2 : hi = θ a := max_eq_left h
        have hlt : θ b < x₀ := by linarith [hlo_lt]
        have hle : x₀ ≤ θ a := by linarith [hx₀_le_hi]
        have hsub_pos : 0 < θ a - θ b := by linarith
        refine ⟨(θ a - x₀) / (θ a - θ b), ⟨div_nonneg (by linarith) hsub_pos.le,
          div_le_one_of_le₀ (by linarith) hsub_pos.le⟩, ?_⟩
        dsimp only
        rw [smul_eq_mul, smul_eq_mul]
        field_simp [hsub_pos.ne']
        ring
    obtain ⟨t, ht, hθt⟩ := hsub hx₀_mem_seg
    have hcos0 : Real.cos (θ t) = 0 := by
      rw [hθt, show x₀ = (m : ℝ) * Real.pi + Real.pi / 2 from hx₀_eq]
      simp [Real.cos_add_pi_div_two]
    exact hcos t ht hcos0

end AngleLifts

end Papers.arxiv_2308_12684
