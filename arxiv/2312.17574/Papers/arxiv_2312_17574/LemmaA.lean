module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17574.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Lemma A: Rotation Cone and Distance Estimates for Alternating Projections (Section 3)

This module formalizes Lemma A (`\label{lemmaA}`, `main.tex:699-725`) from Borodin and Kopecká
(*Convergence of remote projections onto convex sets*, `arXiv:2312.17574`), including the smooth
exponential-cone construction rotating `a` arbitrarily close to `b` via alternating projections
with `D = span{a, b}` and the resulting distance bounds `(\ref{dist(a,C)})` and
`(\ref{dist(b,C)})`.

## Main declarations

* `Papers.«arxiv-2312.17574».lemmaA_dist_a_le`, `Papers.«arxiv-2312.17574».lemmaA_dist_b_le`:
  distance estimates `(\ref{dist(a,C)})` and `(\ref{dist(b,C)})` for closed convex cones.
* `Papers.«arxiv-2312.17574».lemmaA_rotation_cone`: self-contained smooth exponential cone
  construction establishing Lemma A (`\label{lemmaA}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Calculus Helpers for Lemma A -/

section CalculusHelpers

/-- Key exponential-trigonometric inequality: `cos t + k * sin t ≤ exp (k * t)` for all
`t ∈ [-π, π]` and all `k : ℝ`. -/
private lemma cos_add_mul_sin_le_exp (k t : ℝ) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.cos t + k * Real.sin t ≤ Real.exp (k * t) := by
  let q : ℝ → ℝ := fun x ↦ Real.exp (-k * x) * (Real.cos x + k * Real.sin x)
  have hderiv : ∀ x : ℝ, HasDerivAt q (-(k ^ 2 + 1) * Real.exp (-k * x) * Real.sin x) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-k * y)) (Real.exp (-k * x) * (-k)) x :=
        (by simpa using (hasDerivAt_id x).const_mul (-k) :
          HasDerivAt (fun y : ℝ ↦ -k * y) (-k) x).exp
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.cos y + k * Real.sin y)
          (-Real.sin x + k * Real.cos x) x :=
        (Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul k)
      convert h1.mul h2 using 1; ring
  have hq_cont : Continuous q := by fun_prop
  have hq0 : q 0 = 1 := by simp [q]
  have hq_le : q t ≤ 1 := by
    rcases le_total 0 t with ht0 | ht0
    · have hanti : AntitoneOn q (Set.Icc 0 Real.pi) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _) hq_cont.continuousOn
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hderiv x).deriv]
            have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
            have hfac : 0 ≤ (k ^ 2 + 1) * Real.exp (-k * x) * Real.sin x := by positivity
            linarith
      rw [← hq0]; exact hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, ht.2⟩ ht0
    · have hmono : MonotoneOn q (Set.Icc (-Real.pi) 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) hq_cont.continuousOn
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hderiv x).deriv]
            have hsin_neg : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi
              (by linarith [hx.2]) (by linarith [hx.1])
            rw [Real.sin_neg] at hsin_neg
            have hfac : 0 ≤ (k ^ 2 + 1) * Real.exp (-k * x) * (-Real.sin x) :=
              mul_nonneg (by positivity) hsin_neg
            linarith
      rw [← hq0]; exact hmono ⟨ht.1, ht0⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht0
  have hmul := mul_le_mul_of_nonneg_left hq_le (Real.exp_pos (k * t)).le
  have hcancel : Real.exp (k * t) * q t = Real.cos t + k * Real.sin t := by
    dsimp only [q]
    rw [← mul_assoc, ← Real.exp_add, show k * t + -k * t = 0 by ring, Real.exp_zero, one_mul]
  linarith

/-- For `x ∈ [0, 1]`, `x / 2 ≤ arctan x`. -/
private lemma half_mul_le_arctan {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun y ↦ Real.arctan y - y / 2
  have hderiv : ∀ y : ℝ, HasDerivAt f (1 / (1 + y ^ 2) - 1 / 2) y := fun y ↦
    (Real.hasDerivAt_arctan y).sub (by simpa using (hasDerivAt_id y).div_const 2)
  have hmono : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop : Continuous f).continuousOn
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
        rw [interior_Icc] at hy; rw [(hderiv y).deriv]
        linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 + y ^ 2)
          (by nlinarith [hy.1, hy.2] : 1 + y ^ 2 ≤ 2)]
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [f, Real.arctan_zero, zero_div, sub_self] at h0; linarith

/-- For `x ≥ 0`, `arctan x ≤ x`. -/
private lemma arctan_le_self {x : ℝ} (hx0 : 0 ≤ x) : Real.arctan x ≤ x := by
  let f : ℝ → ℝ := fun y ↦ y - Real.arctan y
  have hderiv : ∀ y : ℝ, HasDerivAt f (1 - 1 / (1 + y ^ 2)) y := fun y ↦
    (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous f).continuousOn
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y _ ↦ by
        rw [(hderiv y).deriv]
        have hle : 1 / (1 + y ^ 2) ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < 1 + y ^ 2)).mpr (by linarith [sq_nonneg y])
        linarith
  have h0 : f 0 ≤ f x := hmono le_rfl hx0 hx0
  simp only [f, Real.arctan_zero, sub_self] at h0; linarith

/-- Exact cosine and sine of `arctan (B / A)` for `A > 0`. -/
private lemma cos_sin_arctan_div {A B : ℝ} (hA : 0 < A) :
    Real.cos (Real.arctan (B / A)) = A / Real.sqrt (A ^ 2 + B ^ 2) ∧
    Real.sin (Real.arctan (B / A)) = B / Real.sqrt (A ^ 2 + B ^ 2) := by
  have h1 : 1 + (B / A) ^ 2 = (A ^ 2 + B ^ 2) / A ^ 2 := by field_simp [hA.ne']
  have hpos : 0 < Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨by rw [Real.cos_arctan, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hA.le,
      one_div_div],
    by rw [Real.sin_arctan, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hA.le]
       field_simp [hA.ne', hpos.ne']⟩

end CalculusHelpers

/-! ### 2. Lemma A (`\label{lemmaA}`, `main.tex:699-725`) -/

section LemmaASection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pythagorean identity for metric projection onto a closed convex cone. -/
private lemma norm_sq_eq_convexProjection_cone {K : Set H}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : H) ∈ K)
    (hKcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) (x : H) :
    ‖x‖ ^ 2 = ‖convexProjection K x‖ ^ 2 + ‖x - convexProjection K x‖ ^ 2 := by
  have hKne : K.Nonempty := ⟨0, hK0⟩
  set p := convexProjection K x
  have hle0 := convexProjection_inner_le_zero hKne hKcl hKconv x hK0
  have hle2 := convexProjection_inner_le_zero hKne hKcl hKconv x
    (hKcone 2 (by norm_num) p (convexProjection_mem hKne hKcl hKconv x))
  rw [show (2 : ℝ) • p - p = p by module] at hle2
  rw [zero_sub, inner_neg_right] at hle0
  have horth : ⟪x - p, p⟫_ℝ = 0 := by linarith
  conv_lhs => rw [show x = (x - p) + p by abel]
  rw [norm_add_sq_real, horth]; ring

/-- Iterated alternating projections onto two closed convex sets containing `0` never increase
the norm. -/
private lemma norm_iterate_altProj_le {K D : Set H}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : H) ∈ K)
    (hDcl : IsClosed D) (hDconv : Convex ℝ D) (hD0 : (0 : H) ∈ D)
    (m : ℕ) (x : H) :
    ‖(convexProjection D ∘ convexProjection K)^[m] x‖ ≤ ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ‖convexProjection D (convexProjection K
        ((convexProjection D ∘ convexProjection K)^[m] x))‖ ≤
        ‖convexProjection K ((convexProjection D ∘ convexProjection K)^[m] x)‖ := by
      simpa only [sub_zero] using norm_convexProjection_sub_le ⟨0, hD0⟩ hDcl hDconv _ hD0
    have h2 : ‖convexProjection K ((convexProjection D ∘ convexProjection K)^[m] x)‖ ≤
        ‖(convexProjection D ∘ convexProjection K)^[m] x‖ := by
      simpa only [sub_zero] using norm_convexProjection_sub_le ⟨0, hK0⟩ hKcl hKconv _ hK0
    exact h1.trans (h2.trans ih)

/-- Equation `(\ref{dist(a,C)})` (`main.tex:709`): any closed convex cone `K` whose `m`-fold
(`m ≥ 1`) alternating projection with `D = span{a, b}` moves `a` within `ε` of `b` (with
`‖a‖ = ‖b‖`) satisfies `dist(a, K) ≤ √(2 ‖a‖ ε)`. -/
theorem lemmaA_dist_a_le {a b : H} (hnorm : ‖a‖ = ‖b‖) {K : Set H}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : H) ∈ K)
    (hKcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hclose : ‖(convexProjection (Submodule.span ℝ ({a, b} : Set H) : Set H) ∘
      convexProjection K)^[m] a - b‖ < ε) :
    Metric.infDist a K ≤ Real.sqrt (2 * ‖a‖ * ε) := by
  let Dsub : Submodule ℝ H := Submodule.span ℝ ({a, b} : Set H)
  have : FiniteDimensional ℝ Dsub := FiniteDimensional.span_of_finite ℝ (by simp)
  let D : Set H := (Dsub : Set H)
  have hDcl : IsClosed D := Submodule.isClosed_of_finiteDimensional Dsub
  have hdist_eq := infDist_eq_norm_sub_convexProjection ⟨0, hK0⟩ hKcl hKconv a
  have hpyth := norm_sq_eq_convexProjection_cone hKcl hKconv hK0 hKcone a
  have hnorm_le_PK :
      ‖(convexProjection D ∘ convexProjection K)^[m] a‖ ≤ ‖convexProjection K a‖ := by
    rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply]
    have h1 := norm_iterate_altProj_le hKcl hKconv hK0 hDcl Dsub.convex Dsub.zero_mem (m - 1)
      (convexProjection D (convexProjection K a))
    have h2 : ‖convexProjection D (convexProjection K a)‖ ≤ ‖convexProjection K a‖ := by
      simpa only [sub_zero] using norm_convexProjection_sub_le ⟨0, Dsub.zero_mem⟩ hDcl Dsub.convex
        (convexProjection K a) Dsub.zero_mem
    exact h1.trans h2
  have hnorm_ge : ‖a‖ - ε < ‖(convexProjection D ∘ convexProjection K)^[m] a‖ := by
    have htri : ‖b‖ - ‖(convexProjection D ∘ convexProjection K)^[m] a‖ ≤
        ‖(convexProjection D ∘ convexProjection K)^[m] a - b‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le b _
    linarith [hnorm, hclose]
  have hsq_le : Metric.infDist a K ^ 2 ≤ 2 * ‖a‖ * ε := by
    rw [hdist_eq]
    rcases le_or_gt ‖a‖ ε with ha_le | ha_gt
    · nlinarith [norm_nonneg a, sq_nonneg ‖convexProjection K a‖]
    · have hPK_gt : ‖a‖ - ε < ‖convexProjection K a‖ := hnorm_ge.trans_le hnorm_le_PK
      nlinarith [sq_nonneg ε]
  calc Metric.infDist a K = Real.sqrt (Metric.infDist a K ^ 2) :=
        (Real.sqrt_sq Metric.infDist_nonneg).symm
    _ ≤ Real.sqrt (2 * ‖a‖ * ε) := Real.sqrt_le_sqrt hsq_le

/-- Equation `(\ref{dist(b,C)})` (`main.tex:721-724`): under the hypotheses of `lemmaA_dist_a_le`,
`dist(b, K) ≤ ε + √(2 ‖a‖ ε)`. -/
theorem lemmaA_dist_b_le {a b : H} (hnorm : ‖a‖ = ‖b‖) {K : Set H}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : H) ∈ K)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hclose : ‖(convexProjection (Submodule.span ℝ ({a, b} : Set H) : Set H) ∘
      convexProjection K)^[m] a - b‖ < ε) :
    Metric.infDist b K ≤ ε + Real.sqrt (2 * ‖a‖ * ε) := by
  let Dsub : Submodule ℝ H := Submodule.span ℝ ({a, b} : Set H)
  have : FiniteDimensional ℝ Dsub := FiniteDimensional.span_of_finite ℝ (by simp)
  let D : Set H := (Dsub : Set H)
  have hDcl : IsClosed D := Submodule.isClosed_of_finiteDimensional Dsub
  have hKne : K.Nonempty := ⟨0, hK0⟩
  set y := convexProjection K ((convexProjection D ∘ convexProjection K)^[m - 1] a)
  set z := convexProjection D y
  have hz_eq : z = (convexProjection D ∘ convexProjection K)^[m] a := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply']
    rfl
  have hy_norm : ‖y‖ ≤ ‖a‖ := by
    have h1 : ‖y‖ ≤ ‖(convexProjection D ∘ convexProjection K)^[m - 1] a‖ := by
      simpa only [sub_zero] using norm_convexProjection_sub_le hKne hKcl hKconv _ hK0
    exact h1.trans (norm_iterate_altProj_le hKcl hKconv hK0 hDcl Dsub.convex Dsub.zero_mem
      (m - 1) a)
  have hz_norm : ‖a‖ - ε < ‖z‖ := by
    rw [hz_eq]
    have htri : ‖b‖ - ‖(convexProjection D ∘ convexProjection K)^[m] a‖ ≤
        ‖(convexProjection D ∘ convexProjection K)^[m] a - b‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le b _
    linarith [hnorm, hclose]
  have hpyth := norm_sq_eq_convexProjection_cone hDcl Dsub.convex Dsub.zero_mem
    (fun t _ x hx ↦ Dsub.smul_mem t hx) y
  have hyz_sq : ‖y - z‖ ^ 2 ≤ 2 * ‖a‖ * ε := by
    have hy2 : ‖y‖ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg a]
    rcases le_or_gt ‖a‖ ε with ha_le | ha_gt
    · nlinarith [norm_nonneg a, sq_nonneg ‖z‖]
    · nlinarith [sq_nonneg ε]
  have hyz : ‖y - z‖ ≤ Real.sqrt (2 * ‖a‖ * ε) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hyz_sq)
  have hdist_le : Metric.infDist b K ≤ ‖b - y‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (convexProjection_mem hKne hKcl hKconv _)
  have htri : ‖b - y‖ ≤ ‖z - b‖ + ‖y - z‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub b z y
    rw [norm_sub_rev b z, norm_sub_rev z y] at h1; exact h1
  rw [← hz_eq] at hclose; linarith

/-- Smooth exponential cone in `span{e₁, e₂, e₃}` used to rotate `e(α)` toward `e₁`. -/
private def expCone (e₁ e₂ e₃ : H) (α k δ : ℝ) : Set H :=
  {x : H | x ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set H) ∧ 0 ≤ ⟪x, e₃⟫_ℝ ∧
    ∀ θ ∈ Set.Icc 0 α,
      (δ * Real.exp (k * θ)) * ⟪x, Real.cos θ • e₁ + Real.sin θ • e₂⟫_ℝ +
      (k * (δ * Real.exp (k * θ))) * ⟪x, (-Real.sin θ) • e₁ + Real.cos θ • e₂⟫_ℝ ≤ ⟪x, e₃⟫_ℝ}

omit [CompleteSpace H] in
/-- Basic geometric properties of `expCone`: closed, convex, contains `0`, and positively
homogeneous. -/
private lemma expCone_basic (e₁ e₂ e₃ : H) (α k δ : ℝ) :
    IsClosed (expCone e₁ e₂ e₃ α k δ) ∧ Convex ℝ (expCone e₁ e₂ e₃ α k δ) ∧
      (0 : H) ∈ expCone e₁ e₂ e₃ α k δ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ expCone e₁ e₂ e₃ α k δ, t • x ∈ expCone e₁ e₂ e₃ α k δ) := by
  let Msub : Submodule ℝ H := Submodule.span ℝ ({e₁, e₂, e₃} : Set H)
  have : FiniteDimensional ℝ Msub := FiniteDimensional.span_of_finite ℝ (by simp)
  have hcl : IsClosed (expCone e₁ e₂ e₃ α k δ) := by
    have hset : expCone e₁ e₂ e₃ α k δ =
        (Msub : Set H) ∩ ({x : H | 0 ≤ ⟪x, e₃⟫_ℝ} ∩ {x : H | ∀ θ ∈ Set.Icc 0 α,
          (δ * Real.exp (k * θ)) * ⟪x, Real.cos θ • e₁ + Real.sin θ • e₂⟫_ℝ +
          (k * (δ * Real.exp (k * θ))) * ⟪x, (-Real.sin θ) • e₁ + Real.cos θ • e₂⟫_ℝ ≤
          ⟪x, e₃⟫_ℝ}) := rfl
    rw [hset]
    refine (Submodule.isClosed_of_finiteDimensional Msub).inter
      ((isClosed_le (f := fun _ : H ↦ (0 : ℝ)) (g := fun x : H ↦ ⟪x, e₃⟫_ℝ)
        continuous_const (continuous_id.inner continuous_const)).inter ?_)
    have heq : {x : H | ∀ θ ∈ Set.Icc 0 α,
        (δ * Real.exp (k * θ)) * ⟪x, Real.cos θ • e₁ + Real.sin θ • e₂⟫_ℝ +
        (k * (δ * Real.exp (k * θ))) * ⟪x, (-Real.sin θ) • e₁ + Real.cos θ • e₂⟫_ℝ ≤
        ⟪x, e₃⟫_ℝ} = ⋂ θ : Set.Icc 0 α, {x : H |
          (δ * Real.exp (k * θ.1)) * ⟪x, Real.cos θ.1 • e₁ + Real.sin θ.1 • e₂⟫_ℝ +
          (k * (δ * Real.exp (k * θ.1))) * ⟪x, (-Real.sin θ.1) • e₁ + Real.cos θ.1 • e₂⟫_ℝ ≤
          ⟪x, e₃⟫_ℝ} := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun θ ↦ isClosed_le
      ((continuous_const.mul (continuous_id.inner continuous_const)).add
        (continuous_const.mul (continuous_id.inner continuous_const)))
      (continuous_id.inner continuous_const)
  have hconv : Convex ℝ (expCone e₁ e₂ e₃ α k δ) := fun x hx y hy t₁ t₂ ht₁ ht₂ _ ↦ by
    refine ⟨Msub.add_mem (Msub.smul_mem t₁ hx.1) (Msub.smul_mem t₂ hy.1), ?_, fun θ hθ ↦ ?_⟩
    · simp only [inner_add_left, inner_smul_left, conj_trivial]
      exact add_nonneg (mul_nonneg ht₁ hx.2.1) (mul_nonneg ht₂ hy.2.1)
    · simp only [inner_add_left, inner_smul_left, conj_trivial]
      linarith [mul_le_mul_of_nonneg_left (hx.2.2 θ hθ) ht₁,
        mul_le_mul_of_nonneg_left (hy.2.2 θ hθ) ht₂]
  have hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ expCone e₁ e₂ e₃ α k δ, t • x ∈ expCone e₁ e₂ e₃ α k δ :=
    fun t ht x hx ↦ ⟨Msub.smul_mem t hx.1,
      by simp only [inner_smul_left, conj_trivial]; exact mul_nonneg ht hx.2.1,
      fun θ hθ ↦ by
        simp only [inner_smul_left, conj_trivial]
        linarith [mul_le_mul_of_nonneg_left (hx.2.2 θ hθ) ht]⟩
  exact ⟨hcl, hconv, ⟨Msub.zero_mem, by simp, fun _ _ ↦ by simp⟩, hcone⟩

/-- Single exact alternating-projection step on `expCone` in an orthonormal triple
`(e₁, e₂, e₃)`. -/
private lemma expCone_step_proj {e₁ e₂ e₃ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (h13 : ⟪e₁, e₃⟫_ℝ = 0) (h23 : ⟪e₂, e₃⟫_ℝ = 0)
    {α k δ r θ θ' : ℝ} (hα_lt : α < Real.pi) (hk10 : 10 < k) (hδ : 0 < δ)
    (hg_max : δ * Real.exp (k * α) = 1 / (2 * k))
    (hr : 0 < r) (hθ' : θ' ∈ Set.Icc 0 α)
    (hΨ : θ' + Real.arctan (k * (δ * Real.exp (k * θ')) ^ 2 /
      (1 + (δ * Real.exp (k * θ')) ^ 2)) = θ) :
    let g' := δ * Real.exp (k * θ')
    let r' := r / Real.sqrt ((1 + g' ^ 2) ^ 2 + (k * g' ^ 2) ^ 2)
    convexProjection (Submodule.span ℝ ({e₁, e₂} : Set H) : Set H)
        (convexProjection (expCone e₁ e₂ e₃ α k δ) (r • (Real.cos θ • e₁ + Real.sin θ • e₂))) =
      r' • (Real.cos θ' • e₁ + Real.sin θ' • e₂) ∧
    0 < r' ∧ r' ≤ r ∧ (k / 4) * g' ^ 2 ≤ θ - θ' ∧ r * Real.exp (-(8 / k) * (θ - θ')) ≤ r' := by
  intro g' r'
  have hk_pos : 0 < k := by linarith only [hk10]
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he33 : ⟪e₃, e₃⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₃, one_pow]
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  let e : ℝ → H := fun φ ↦ Real.cos φ • e₁ + Real.sin φ • e₂
  let e' : ℝ → H := fun φ ↦ (-Real.sin φ) • e₁ + Real.cos φ • e₂
  have he_ee : ∀ φ₁ φ₂, ⟪e φ₁, e φ₂⟫_ℝ = Real.cos (φ₁ - φ₂) := fun φ₁ φ₂ ↦ by
    simp only [e, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      he11, he22, h12, h21, Real.cos_sub]; ring
  have he_ee' : ∀ φ₁ φ₂, ⟪e φ₁, e' φ₂⟫_ℝ = Real.sin (φ₁ - φ₂) := fun φ₁ φ₂ ↦ by
    simp only [e, e', inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, he11, he22, h12, h21, Real.sin_sub]; ring
  have he_e3 : ∀ φ, ⟪e φ, e₃⟫_ℝ = 0 := fun φ ↦ by
    simp [e, inner_add_left, inner_smul_left, h13, h23]
  have he'_e3 : ∀ φ, ⟪e' φ, e₃⟫_ℝ = 0 := fun φ ↦ by
    simp [e', inner_add_left, inner_smul_left, h13, h23]
  have hg'_pos : 0 < g' := mul_pos hδ (Real.exp_pos _)
  have hg'_le : g' ≤ 1 / (2 * k) := by
    rw [← hg_max]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ'.2 hk_pos.le)) hδ.le
  set A : ℝ := 1 + g' ^ 2
  set B : ℝ := k * g' ^ 2
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := mul_pos hk_pos (sq_pos_of_pos hg'_pos)
  have hAB_pos : 0 < Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr'_pos : 0 < r' := div_pos hr hAB_pos
  have hr'_le : r' ≤ r := div_le_self hr.le <|
    Real.sqrt_one.symm.trans_le <| Real.sqrt_le_sqrt <| by
      have hA1 : 1 ≤ A := by dsimp only [A]; linarith only [sq_nonneg g']
      have hA2 : 1 ≤ A ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hA1 hA1
      linarith only [hA2, sq_nonneg B]
  set t := θ - θ'
  have ht_eq : t = Real.arctan (B / A) := by dsimp only [t, A, B]; linarith only [hΨ]
  have ⟨hcos_t, hsin_t⟩ := ht_eq ▸ cos_sin_arctan_div (B := B) hA_pos
  have hrcos : r * Real.cos t = r' * A := by rw [hcos_t]; dsimp only [r']; ring
  have hrsin : r * Real.sin t = r' * B := by rw [hsin_t]; dsimp only [r']; ring
  set p : H := r' • e θ' + (r' * g') • e₃
  -- 1. Show `p ∈ expCone`
  have hp_mem : p ∈ expCone e₁ e₂ e₃ α k δ := by
    let Msub : Submodule ℝ H := Submodule.span ℝ ({e₁, e₂, e₃} : Set H)
    have heθ'_M : e θ' ∈ Msub := Msub.add_mem (Msub.smul_mem _ (Submodule.subset_span (by simp)))
      (Msub.smul_mem _ (Submodule.subset_span (by simp)))
    refine ⟨Msub.add_mem (Msub.smul_mem _ heθ'_M)
      (Msub.smul_mem _ (Submodule.subset_span (by simp))), ?_, fun φ hφ ↦ ?_⟩
    · simp only [p, inner_add_left, inner_smul_left, conj_trivial, he_e3, he33, mul_zero, mul_one,
        zero_add]; positivity
    · have hp3 : ⟪p, e₃⟫_ℝ = r' * g' := by
        simp [p, inner_add_left, inner_smul_left, he_e3, he₃]
      have hpe : ⟪p, e φ⟫_ℝ = r' * Real.cos (θ' - φ) := by
        simp [p, inner_add_left, inner_smul_left, he_ee, real_inner_comm (e φ) e₃, he_e3]
      have hpe' : ⟪p, e' φ⟫_ℝ = r' * Real.sin (θ' - φ) := by
        simp [p, inner_add_left, inner_smul_left, he_ee', real_inner_comm (e' φ) e₃, he'_e3]
      change (δ * Real.exp (k * φ)) * ⟪p, e φ⟫_ℝ + (k * (δ * Real.exp (k * φ))) * ⟪p, e' φ⟫_ℝ ≤
        ⟪p, e₃⟫_ℝ
      rw [hp3, hpe, hpe']
      have hexp := cos_add_mul_sin_le_exp k (θ' - φ)
        ⟨by linarith only [hθ'.1, hφ.2, hα_lt], by linarith only [hθ'.2, hφ.1, hα_lt]⟩
      have hmul := mul_le_mul_of_nonneg_left hexp
        (mul_pos hr'_pos (mul_pos hδ (Real.exp_pos (k * φ)))).le
      have hrhs : r' * (δ * Real.exp (k * φ)) * Real.exp (k * (θ' - φ)) = r' * g' := by
        dsimp only [g']
        rw [show r' * (δ * Real.exp (k * φ)) * Real.exp (k * (θ' - φ)) =
          r' * δ * (Real.exp (k * φ) * Real.exp (k * (θ' - φ))) by ring, ← Real.exp_add,
          show k * φ + k * (θ' - φ) = k * θ' by ring]; ring
      linarith only [hmul, hrhs]
  -- 2. Show `P_K (r • e θ) = p` via variational inequality
  have hbasic := expCone_basic e₁ e₂ e₃ α k δ
  have hdiff_p : r • e θ - p = (r' * g') • (g' • e θ' + (k * g') • e' θ' - e₃) := by
    have hrot : e θ = Real.cos t • e θ' + Real.sin t • e' θ' := by
      rw [show θ = θ' + t by dsimp only [t]; ring]
      dsimp only [e, e']; rw [Real.cos_add, Real.sin_add]; module
    rw [hrot, smul_add, smul_smul, smul_smul, hrcos, hrsin]; dsimp only [p, A, B]; module
  have hPK : convexProjection (expCone e₁ e₂ e₃ α k δ) (r • e θ) = p := by
    rw [convexProjection_eq_iff_inner_le_zero ⟨0, hbasic.2.2.1⟩ hbasic.1 hbasic.2.1]
    refine ⟨hp_mem, fun w hw ↦ ?_⟩
    rw [hdiff_p, inner_smul_left, inner_sub_right]; simp only [conj_trivial]
    have hin_w : ⟪g' • e θ' + (k * g') • e' θ' - e₃, w⟫_ℝ =
        g' * ⟪w, e θ'⟫_ℝ + (k * g') * ⟪w, e' θ'⟫_ℝ - ⟪w, e₃⟫_ℝ := by
      simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_comm w (e θ'), real_inner_comm w (e' θ'), real_inner_comm w e₃]
    have hin_p : ⟪g' • e θ' + (k * g') • e' θ' - e₃, p⟫_ℝ = 0 := by
      simp only [p, inner_sub_left, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial, he_ee, sub_self, Real.cos_zero, he_e3,
        real_inner_comm (e θ') (e' θ'), he_ee', Real.sin_zero, he'_e3,
        real_inner_comm (e θ') e₃, he33]; ring
    rw [hin_w, hin_p, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr'_pos.le hg'_pos.le)
      (by linarith only [hw.2.2 θ' hθ'])
  -- 3. Show `P_{span{e₁, e₂}} p = r' • e θ'`
  have hPDp : convexProjection (Submodule.span ℝ ({e₁, e₂} : Set H) : Set H) p = r' • e θ' := by
    let Dsub : Submodule ℝ H := Submodule.span ℝ ({e₁, e₂} : Set H)
    have : FiniteDimensional ℝ Dsub := FiniteDimensional.span_of_finite ℝ (by simp)
    rw [convexProjection_eq_iff_inner_le_zero ⟨0, Dsub.zero_mem⟩
      (Submodule.isClosed_of_finiteDimensional Dsub) Dsub.convex]
    have hmem : r' • e θ' ∈ Dsub := Dsub.smul_mem _ (Dsub.add_mem
      (Dsub.smul_mem _ (Submodule.subset_span (by simp)))
      (Dsub.smul_mem _ (Submodule.subset_span (by simp))))
    refine ⟨hmem, fun w hw ↦ ?_⟩
    rw [show p - r' • e θ' = (r' * g') • e₃ by dsimp only [p]; abel, inner_smul_left,
      inner_sub_right]
    have he3_D : ∀ u ∈ Dsub, ⟪e₃, u⟫_ℝ = 0 := fun u hu ↦
      Submodule.span_induction (p := fun u _ ↦ ⟪e₃, u⟫_ℝ = 0)
        (fun u hu ↦ by
          rcases hu with rfl | rfl
          · rw [real_inner_comm, h13]
          · rw [real_inner_comm, h23])
        (inner_zero_right _)
        (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
        (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hu
    rw [he3_D w hw, he3_D _ hmem, sub_self, mul_zero]
  -- 4. Quantitative angle drop and radius retention bounds
  have hkg : k * g' ≤ 1 / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hg'_le hk_pos.le,
      show k * (1 / (2 * k)) = 1 / 2 by field_simp [hk_pos.ne']]
  have hg_half : g' ≤ 1 / 2 :=
    hg'_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hk10]))
  have hg_sq_le : g' ^ 2 ≤ 1 / 4 := by
    rw [sq]; exact (mul_le_mul hg_half hg_half hg'_pos.le (by norm_num)).trans (by norm_num)
  have hA_le2 : A ≤ 2 := by dsimp only [A]; linarith only [hg_sq_le]
  have ht_lower : (k / 4) * g' ^ 2 ≤ t := by
    rw [ht_eq]
    have hBA_le1 : B / A ≤ 1 := (div_le_one hA_pos).mpr <| by
      have hB_le : B ≤ (1 / 2) * g' := by
        dsimp only [B]; rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hkg hg'_pos.le
      dsimp only [A]; linarith only [hB_le, hg_half, sq_nonneg g']
    have h1 := half_mul_le_arctan (div_nonneg hB_pos.le hA_pos.le) hBA_le1
    have h2 : B / 2 ≤ B / A := div_le_div_of_nonneg_left hB_pos.le hA_pos hA_le2
    dsimp only [B] at h2; linarith only [h1, h2]
  have hrad_lower : r * Real.exp (-(8 / k) * t) ≤ r' := by
    have hAB_le : A ^ 2 + B ^ 2 ≤ 1 + 3 * g' ^ 2 := by
      have h1 : g' ^ 4 ≤ (1 / 4 : ℝ) * g' ^ 2 := by
        rw [show g' ^ 4 = g' ^ 2 * g' ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hg_sq_le (sq_nonneg g')
      have hkg_sq : (k * g') ^ 2 ≤ 1 / 4 := by
        rw [sq]; exact (mul_le_mul hkg hkg (mul_nonneg hk_pos.le hg'_pos.le)
          (by norm_num)).trans (by norm_num)
      have h2 : (k * g' ^ 2) ^ 2 ≤ (1 / 4 : ℝ) * g' ^ 2 := by
        rw [show (k * g' ^ 2) ^ 2 = (k * g') ^ 2 * g' ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hkg_sq (sq_nonneg g')
      have hexp : (1 + g' ^ 2) ^ 2 + (k * g' ^ 2) ^ 2 =
          1 + 2 * g' ^ 2 + g' ^ 4 + (k * g' ^ 2) ^ 2 := by ring
      dsimp only [A, B]; linarith only [hexp, h1, h2, sq_nonneg g']
    have hsqrt_le : Real.sqrt (A ^ 2 + B ^ 2) ≤ Real.exp (2 * g' ^ 2) := calc
      Real.sqrt (A ^ 2 + B ^ 2) ≤ Real.sqrt (Real.exp (4 * g' ^ 2)) :=
        Real.sqrt_le_sqrt (hAB_le.trans
          (by linarith only [Real.add_one_le_exp (4 * g' ^ 2), sq_nonneg g']))
      _ = Real.exp (2 * g' ^ 2) := by
        rw [show (4 : ℝ) * g' ^ 2 = 2 * g' ^ 2 + 2 * g' ^ 2 by ring, Real.exp_add,
          Real.sqrt_mul_self (Real.exp_pos _).le]
    have hexp_le : Real.exp (2 * g' ^ 2) ≤ Real.exp ((8 / k) * t) := Real.exp_le_exp.mpr <| by
      linarith only [mul_le_mul_of_nonneg_left ht_lower (by positivity : (0 : ℝ) ≤ 8 / k),
        show (8 / k) * ((k / 4) * g' ^ 2) = 2 * g' ^ 2 by field_simp [hk_pos.ne']; ring]
    have hinv : Real.exp (-(8 / k) * t) ≤ (Real.sqrt (A ^ 2 + B ^ 2))⁻¹ := by
      rw [show -(8 / k) * t = -((8 / k) * t) by ring, Real.exp_neg]
      exact inv_anti₀ hAB_pos (hsqrt_le.trans hexp_le)
    dsimp only [r']; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hr.le
  exact ⟨by rw [hPK, hPDp], hr'_pos, hr'_le, ht_lower, hrad_lower⟩

/-- Orthonormal-frame version of Lemma A using `expCone`. -/
private lemma lemmaA_orthonormal_frame {e₁ e₂ e₃ : H}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (h13 : ⟪e₁, e₃⟫_ℝ = 0) (h23 : ⟪e₂, e₃⟫_ℝ = 0)
    {r₀ α ε : ℝ} (hr₀ : 0 < r₀) (hα0 : 0 < α) (hα_lt : α < Real.pi) (hε : 0 < ε) :
    ∃ (K : Set H) (m : ℕ), 1 ≤ m ∧ IsClosed K ∧ Convex ℝ K ∧ (0 : H) ∈ K ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) ∧
      K ⊆ (Submodule.span ℝ ({e₁, e₂, e₃} : Set H) : Set H) ∧
      ‖(convexProjection (Submodule.span ℝ ({e₁, e₂} : Set H) : Set H) ∘
        convexProjection K)^[m] (r₀ • (Real.cos α • e₁ + Real.sin α • e₂)) - r₀ • e₁‖ < ε := by
  let k : ℝ := max 10 (max (1 / α) (30 * r₀ / ε)) + 1
  have hk10 : 10 < k := by linarith [le_max_left (10 : ℝ) (max (1 / α) (30 * r₀ / ε))]
  have hk_pos : 0 < k := by linarith only [hk10]
  have hk_invα : 1 / α < k := by
    linarith [(le_max_left (1 / α) (30 * r₀ / ε)).trans (le_max_right 10 _)]
  have hk_eps : 30 * r₀ / ε < k := by
    linarith [(le_max_right (1 / α) (30 * r₀ / ε)).trans (le_max_right 10 _)]
  let δ : ℝ := 1 / (2 * k * Real.exp (k * α))
  have hδ : 0 < δ := by positivity
  have hg_max : δ * Real.exp (k * α) = 1 / (2 * k) := by
    dsimp only [δ]; field_simp [hk_pos.ne', (Real.exp_pos _).ne']
  let g : ℝ → ℝ := fun θ ↦ δ * Real.exp (k * θ)
  let Ψ : ℝ → ℝ := fun φ ↦ φ + Real.arctan (k * g φ ^ 2 / (1 + g φ ^ 2))
  have hΨ_cont : Continuous Ψ :=
    continuous_id.add (Real.continuous_arctan.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity))
  have hΨ_gt : ∀ φ, φ < Ψ φ := fun φ ↦ by
    have hgφ : 0 < g φ := mul_pos hδ (Real.exp_pos (k * φ))
    linarith only [Real.arctan_pos.mpr
      (div_pos (mul_pos hk_pos (sq_pos_of_pos hgφ)) (by positivity) :
        0 < k * g φ ^ 2 / (1 + g φ ^ 2))]
  have hΨ0_le : Ψ 0 ≤ 1 / (4 * k) := by
    have h1 := arctan_le_self (by positivity : 0 ≤ k * g 0 ^ 2 / (1 + g 0 ^ 2))
    have hg0 : g 0 ≤ 1 / (2 * k) := by
      rw [← hg_max]; exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hα0.le hk_pos.le)) hδ.le
    have hg0_sq : g 0 ^ 2 ≤ 1 / (4 * k ^ 2) := by
      rw [sq]
      exact (mul_le_mul hg0 hg0 (mul_pos hδ (Real.exp_pos _)).le (by positivity)).trans
        (by field_simp [hk_pos.ne']; ring_nf; exact le_rfl)
    have harg : k * g 0 ^ 2 / (1 + g 0 ^ 2) ≤ 1 / (4 * k) := calc
      k * g 0 ^ 2 / (1 + g 0 ^ 2) ≤ k * g 0 ^ 2 :=
        div_le_self (by positivity) (by linarith only [sq_nonneg (g 0)])
      _ ≤ k * (1 / (4 * k ^ 2)) := mul_le_mul_of_nonneg_left hg0_sq hk_pos.le
      _ = 1 / (4 * k) := by field_simp [hk_pos.ne']
    dsimp only [Ψ]; linarith only [h1, harg]
  have hΨ0_lt_α : Ψ 0 < α := by
    have hinv : 1 / k < α :=
      (div_lt_iff₀ hk_pos).mpr (by linarith only [(div_lt_iff₀ hα0).mp hk_invα])
    have h14 : 1 / (4 * k) < 1 / k := one_div_lt_one_div_of_lt hk_pos (by linarith only [hk_pos])
    linarith only [hΨ0_le, h14, hinv]
  have hstep_ex : ∀ θ : ℝ, Ψ 0 < θ → θ ≤ α → ∃ θ' ∈ Set.Icc 0 θ, Ψ θ' = θ := fun θ hgt _ ↦
    intermediate_value_Icc ((hΨ_gt 0).le.trans hgt.le) hΨ_cont.continuousOn ⟨hgt.le, (hΨ_gt θ).le⟩
  let stepAngle : ℝ → ℝ := fun θ ↦
    if h : Ψ 0 < θ ∧ θ ≤ α then (hstep_ex θ h.1 h.2).choose else θ
  let θ_seq : ℕ → ℝ := Nat.rec α fun _ prev ↦ stepAngle prev
  have hθ_bounds : ∀ n, θ_seq n ∈ Set.Icc 0 α := fun n ↦ by
    induction n with
    | zero => exact ⟨hα0.le, le_rfl⟩
    | succ n ih =>
      change stepAngle (θ_seq n) ∈ Set.Icc 0 α; dsimp only [stepAngle]
      split_ifs with h
      · have hm := (hstep_ex (θ_seq n) h.1 h.2).choose_spec.1; exact ⟨hm.1, hm.2.trans ih.2⟩
      · exact ih
  have hθ_drop : ∀ n, Ψ 0 < θ_seq n →
      Ψ (θ_seq (n + 1)) = θ_seq n ∧ (k / 4) * δ ^ 2 ≤ θ_seq n - θ_seq (n + 1) := by
    intro n hgt
    have hcond : Ψ 0 < θ_seq n ∧ θ_seq n ≤ α := ⟨hgt, (hθ_bounds n).2⟩
    have hspec := (hstep_ex (θ_seq n) hcond.1 hcond.2).choose_spec
    have heq : θ_seq (n + 1) = (hstep_ex (θ_seq n) hcond.1 hcond.2).choose := by
      change stepAngle (θ_seq n) = _; simp only [stepAngle, hcond, and_self, ↓reduceDIte]
    rw [heq]
    have hstep := expCone_step_proj he₁ he₂ he₃ h12 h13 h23 hα_lt hk10 hδ hg_max one_pos
      ⟨hspec.1.1, hspec.1.2.trans (hθ_bounds n).2⟩ hspec.2
    have hg_ge : δ ≤ g (hstep_ex (θ_seq n) hcond.1 hcond.2).choose := by
      simpa using mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg hk_pos.le hspec.1.1)) hδ.le
    have hsq : δ ^ 2 ≤ g (hstep_ex (θ_seq n) hcond.1 hcond.2).choose ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hg_ge hg_ge hδ.le (hδ.le.trans hg_ge)
    exact ⟨hspec.2, (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hstep.2.2.2.1⟩
  have hex_stop : ∃ n : ℕ, θ_seq n ≤ Ψ 0 := by
    by_contra hnever; push Not at hnever
    have hlin : ∀ n : ℕ, θ_seq n ≤ α - (n : ℝ) * ((k / 4) * δ ^ 2) := fun n ↦ by
      induction n with
      | zero => simp [θ_seq]
      | succ n ih => have := (hθ_drop n (hnever n)).2; push_cast; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (α / ((k / 4) * δ ^ 2))
    linarith [hlin N, (hθ_bounds N).1, (div_lt_iff₀ (by positivity)).mp hN]
  let m : ℕ := @Nat.find (fun n ↦ θ_seq n ≤ Ψ 0) (Classical.decPred _) hex_stop
  have hm_stop : θ_seq m ≤ Ψ 0 := @Nat.find_spec (fun n ↦ θ_seq n ≤ Ψ 0) (Classical.decPred _) _
  have hm_min : ∀ n < m, Ψ 0 < θ_seq n := fun n hn ↦
    not_le.mp (@Nat.find_min (fun n ↦ θ_seq n ≤ Ψ 0) (Classical.decPred _) hex_stop n hn)
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    have : θ_seq 0 ≤ Ψ 0 := hm0 ▸ hm_stop
    change α ≤ Ψ 0 at this; linarith only [this, hΨ0_lt_α]
  let K := expCone e₁ e₂ e₃ α k δ
  let D : Set H := (Submodule.span ℝ ({e₁, e₂} : Set H) : Set H)
  have hiter_track : ∀ n ≤ m,
      ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r₀ * Real.exp (-(8 / k) * (α - θ_seq n)) ≤ r ∧
        (convexProjection D ∘ convexProjection K)^[n]
          (r₀ • (Real.cos α • e₁ + Real.sin α • e₂)) =
          r • (Real.cos (θ_seq n) • e₁ + Real.sin (θ_seq n) • e₂) := by
    intro n hn
    induction n with
    | zero => exact ⟨r₀, hr₀, le_rfl, by simp [θ_seq], rfl⟩
    | succ n ih =>
      have hn_lt : n < m := Nat.lt_of_succ_le hn
      obtain ⟨r, hr, hr_le, hr_exp, hiter⟩ := ih hn_lt.le
      have hst := expCone_step_proj he₁ he₂ he₃ h12 h13 h23 hα_lt hk10 hδ hg_max hr
        (hθ_bounds (n + 1)) (hθ_drop n (hm_min n hn_lt)).1
      let r' := r / Real.sqrt ((1 + g (θ_seq (n + 1)) ^ 2) ^ 2 + (k * g (θ_seq (n + 1)) ^ 2) ^ 2)
      have hr'_exp : r₀ * Real.exp (-(8 / k) * (α - θ_seq (n + 1))) ≤ r' := by
        have h1 := (mul_le_mul_of_nonneg_right hr_exp (Real.exp_pos _).le).trans hst.2.2.2.2
        have hcomb : r₀ * Real.exp (-(8 / k) * (α - θ_seq n)) *
            Real.exp (-(8 / k) * (θ_seq n - θ_seq (n + 1))) =
            r₀ * Real.exp (-(8 / k) * (α - θ_seq (n + 1))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith only [h1, hcomb]
      refine ⟨r', hst.2.1, hst.2.2.1.trans hr_le, hr'_exp, ?_⟩
      rw [Function.iterate_succ_apply', hiter]; exact hst.1
  obtain ⟨r_m, _, hr_m_le, hr_m_exp, hiter_m⟩ := hiter_track m le_rfl
  have hbasic := expCone_basic e₁ e₂ e₃ α k δ
  refine ⟨K, m, hm_pos, hbasic.1, hbasic.2.1, hbasic.2.2.1, hbasic.2.2.2, fun _ hx ↦ hx.1, ?_⟩
  rw [hiter_m]
  let em : H := Real.cos (θ_seq m) • e₁ + Real.sin (θ_seq m) • e₂
  have hem_norm : ‖em‖ = 1 := by
    have hsq : ‖em‖ ^ 2 = 1 := by
      simp only [em, norm_add_sq_real, norm_smul, he₁, he₂, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_left, inner_smul_right, h12, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq (θ_seq m)
    nlinarith [norm_nonneg em]
  have hterm1 : ‖r_m • em - r₀ • em‖ ≤ r₀ * (8 * α / k) := by
    rw [← sub_smul, norm_smul, hem_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith only [hr_m_le])]
    have h1 := Real.add_one_le_exp (-(8 / k) * (α - θ_seq m))
    have h2 : (8 / k) * (α - θ_seq m) ≤ 8 * α / k := by
      have hα_sub : α - θ_seq m ≤ α := by linarith only [(hθ_bounds m).1]
      linarith only [mul_le_mul_of_nonneg_left hα_sub (by positivity : (0 : ℝ) ≤ 8 / k),
        show (8 / k) * α = 8 * α / k by ring]
    have h3 : r₀ * (1 - 8 * α / k) ≤ r_m :=
      (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hr₀.le).trans hr_m_exp
    linarith only [h3, show r₀ * (1 - 8 * α / k) = r₀ - r₀ * (8 * α / k) by ring]
  have hterm2 : ‖r₀ • em - r₀ • e₁‖ ≤ r₀ * (1 / (2 * k)) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr₀.le]
    refine mul_le_mul_of_nonneg_left ?_ hr₀.le
    rw [show em - e₁ = (Real.cos (θ_seq m) - 1) • e₁ + Real.sin (θ_seq m) • e₂ by
      dsimp only [em]; module]
    have htri := norm_add_le ((Real.cos (θ_seq m) - 1) • e₁) (Real.sin (θ_seq m) • e₂)
    simp only [norm_smul, he₁, he₂, mul_one, Real.norm_eq_abs] at htri
    have hθm_nn : 0 ≤ θ_seq m := (hθ_bounds m).1
    have hθm_le : θ_seq m ≤ 1 / (4 * k) := hm_stop.trans hΨ0_le
    have hsin_le : |Real.sin (θ_seq m)| ≤ θ_seq m := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθm_nn
        ((hθ_bounds m).2.trans hα_lt.le))]
      exact Real.sin_le hθm_nn
    have hcos_le : |Real.cos (θ_seq m) - 1| ≤ θ_seq m := by
      rw [abs_of_nonpos (by linarith only [Real.cos_le_one (θ_seq m)])]
      have hθm_le1 : θ_seq m ≤ 1 := hθm_le.trans (by rw [div_le_one (by positivity)]; linarith)
      have hsq_le : θ_seq m ^ 2 ≤ θ_seq m := by
        rw [sq]; exact mul_le_of_le_one_right hθm_nn hθm_le1
      linarith only [Real.one_sub_sq_div_two_le_cos (x := θ_seq m), hsq_le, hθm_nn]
    linarith only [htri, hsin_le, hcos_le, hθm_le,
      show 2 * (1 / (4 * k)) = 1 / (2 * k) by field_simp [hk_pos.ne']; ring]
  have htri_final := norm_sub_le_norm_sub_add_norm_sub (r_m • em) (r₀ • em) (r₀ • e₁)
  have h30 : r₀ * (8 * α / k) + r₀ * (1 / (2 * k)) < ε := by
    rw [show r₀ * (8 * α / k) + r₀ * (1 / (2 * k)) = r₀ * (8 * α + 1 / 2) / k by ring,
      div_lt_iff₀ hk_pos]
    linarith only [mul_lt_mul_of_pos_left (by linarith only [hα_lt, Real.pi_lt_d2] :
      8 * α + 1 / 2 < 30) hr₀, (div_lt_iff₀ hε).mp hk_eps]
  linarith only [htri_final, hterm1, hterm2, h30]

/-- **Lemma A (`\label{lemmaA}`, `main.tex:699-705`)**: Given `a, b, c ∈ H` such that
`‖a‖ = ‖b‖ ≠ 0`, `span{a, b}` is a 2D plane (`LinearIndependent ℝ ![a, b]`), `c ≠ 0`, and
`c ⊥ {a, b}`, for every `ε > 0` there exist a closed convex cone `K ⊆ span{a, b, c}` with vertex
`0` and `m ≥ 1` such that `‖(P_D ∘ P_K)^[m] a - b‖ < ε`, where `D = span{a, b}`. -/
theorem lemmaA_rotation_cone {a b c : H} (hnorm : ‖a‖ = ‖b‖) (ha0 : ‖a‖ ≠ 0)
    (hplane : LinearIndependent ℝ ![a, b]) (hc0 : c ≠ 0)
    (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set H) (m : ℕ), 1 ≤ m ∧ IsClosed K ∧ Convex ℝ K ∧ (0 : H) ∈ K ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) ∧
      K ⊆ (Submodule.span ℝ ({a, b, c} : Set H) : Set H) ∧
      ‖(convexProjection (Submodule.span ℝ ({a, b} : Set H) : Set H) ∘
        convexProjection K)^[m] a - b‖ < ε := by
  set r₀ : ℝ := ‖a‖ with hr₀_def
  have hr₀ : 0 < r₀ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
  let e₁ : H := r₀⁻¹ • b
  let e₃ : H := ‖c‖⁻¹ • c
  let a₁ : H := r₀⁻¹ • a
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁, norm_smul, hnorm.symm, abs_of_pos hr₀, inv_mul_cancel₀ hr₀.ne']
  have he₃_norm : ‖e₃‖ = 1 := by
    simp [e₃, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hc0).ne']
  have ha₁_norm : ‖a₁‖ = 1 := by
    simp [a₁, norm_smul, ← hr₀_def, abs_of_pos hr₀, inv_mul_cancel₀ hr₀.ne']
  have he₁₃ : ⟪e₁, e₃⟫_ℝ = 0 := by simp [e₁, e₃, inner_smul_left, inner_smul_right, hbc]
  have ha₁₃ : ⟪a₁, e₃⟫_ℝ = 0 := by simp [a₁, e₃, inner_smul_left, inner_smul_right, hac]
  let v₂ : H := a₁ - ⟪a₁, e₁⟫_ℝ • e₁
  have hv₂_ne : v₂ ≠ 0 := fun hv0 ↦ by
    have hab : a = ⟪a₁, e₁⟫_ℝ • b := by
      have h1 := congrArg (r₀ • ·) (sub_eq_zero.mp hv0)
      have hlhs : r₀ • a₁ = a := by simp [a₁, smul_smul, mul_inv_cancel₀ hr₀.ne']
      have hrhs : r₀ • (⟪a₁, e₁⟫_ℝ • e₁) = ⟪a₁, e₁⟫_ℝ • b := by
        dsimp only [e₁]; rw [smul_smul, smul_smul]; congr 1; field_simp [hr₀.ne']
      exact hlhs.symm.trans (h1.trans hrhs)
    have hli := (Fintype.linearIndependent_iff.mp hplane) ![1, -⟪a₁, e₁⟫_ℝ]
    have h10 := hli (by rw [Fin.sum_univ_two]; simp [hab, neg_smul]) 0
    simp at h10
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
  have hv₂_e₁ : ⟪v₂, e₁⟫_ℝ = 0 := by
    simp [v₂, inner_sub_left, inner_smul_left, he₁_norm]
  have hv₂_e₃ : ⟪v₂, e₃⟫_ℝ = 0 := by
    simp [v₂, inner_sub_left, inner_smul_left, ha₁₃, he₁₃]
  let e₂ : H := ‖v₂‖⁻¹ • v₂
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ hv₂_pos.ne']
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by rw [real_inner_comm]; simp [e₂, inner_smul_left, hv₂_e₁]
  have he₂₃ : ⟪e₂, e₃⟫_ℝ = 0 := by simp [e₂, inner_smul_left, hv₂_e₃]
  have hv₂_sq : ⟪a₁, e₁⟫_ℝ ^ 2 + ‖v₂‖ ^ 2 = 1 := by
    have h1 : ‖⟪a₁, e₁⟫_ℝ • e₁ + v₂‖ ^ 2 = 1 := by
      rw [show ⟪a₁, e₁⟫_ℝ • e₁ + v₂ = a₁ by dsimp only [v₂]; abel, ha₁_norm, one_pow]
    simp only [norm_add_sq_real, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_left, conj_trivial, real_inner_comm v₂ e₁, hv₂_e₁, mul_zero, add_zero] at h1
    exact h1
  let α : ℝ := Real.arccos ⟪a₁, e₁⟫_ℝ
  have hcos_α : Real.cos α = ⟪a₁, e₁⟫_ℝ :=
    Real.cos_arccos (by nlinarith [sq_nonneg ‖v₂‖]) (by nlinarith [sq_nonneg ‖v₂‖])
  have hsin_α : Real.sin α = ‖v₂‖ := by
    rw [Real.sin_arccos, show 1 - ⟪a₁, e₁⟫_ℝ ^ 2 = ‖v₂‖ ^ 2 by linarith, Real.sqrt_sq hv₂_pos.le]
  have ha_eq : a = r₀ • (Real.cos α • e₁ + Real.sin α • e₂) := by
    rw [hcos_α, hsin_α, show ‖v₂‖ • e₂ = v₂ by simp [e₂, smul_smul, mul_inv_cancel₀ hv₂_pos.ne'],
      show ⟪a₁, e₁⟫_ℝ • e₁ + v₂ = a₁ by dsimp only [v₂]; abel]
    simp [a₁, smul_smul, mul_inv_cancel₀ hr₀.ne']
  have hb_eq : b = r₀ • e₁ := by simp [e₁, smul_smul, mul_inv_cancel₀ hr₀.ne']
  have hspan_ab : Submodule.span ℝ ({a, b} : Set H) = Submodule.span ℝ ({e₁, e₂} : Set H) := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) (Submodule.span_le.mpr fun x hx ↦ ?_)
    · rcases hx with rfl | rfl
      · rw [ha_eq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      · rw [hb_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rcases hx with rfl | rfl
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
  have hM_le : Submodule.span ℝ ({e₁, e₂, e₃} : Set H) ≤ Submodule.span ℝ ({a, b, c} : Set H) := by
    have hD_le : Submodule.span ℝ ({e₁, e₂} : Set H) ≤ Submodule.span ℝ ({a, b, c} : Set H) :=
      hspan_ab ▸ Submodule.span_mono (fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    rcases hx with rfl | rfl | rfl
    · exact hD_le (Submodule.subset_span (by simp))
    · exact hD_le (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hα0 : 0 < α := Real.arccos_pos.mpr (by nlinarith [hv₂_pos, hv₂_sq])
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr (by nlinarith [hv₂_pos, hv₂_sq])
  obtain ⟨K, m, hm, hKcl, hKconv, hK0, hKcone, hKM, hclose⟩ :=
    lemmaA_orthonormal_frame (α := α) he₁_norm he₂_norm he₃_norm he₁₂ he₁₃ he₂₃ hr₀ hα0 hα_lt hε
  refine ⟨K, m, hm, hKcl, hKconv, hK0, hKcone, fun x hx ↦ hM_le (hKM hx), ?_⟩
  rw [hspan_ab, ha_eq, hb_eq]; exact hclose

end LemmaASection

end Papers.arxiv_2312_17574
end
end
