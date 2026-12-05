module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.Transformations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Transformation Class Examples, Cone Closure, and Characterization of $\mathcal{S}_0^+$

Formalization of examples ($x^\alpha$, Huber, pseudo-Huber, $\log \cosh$), cone closure under
addition and nonnegative scaling, and the $\mathcal{S}_0^+$ characterization (Section 2) from
C. Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v1`.
-/

public section

namespace Papers.arxiv_2310_13668

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-! ### Examples, cone closure, and $\mathcal{S}_0^+$ -/

section ExamplesAndCone

/-- Power functions `x ↦ x ^ α` (`α > 0`) belong to `S` if and only if `1 ≤ α ≤ 2`. -/
theorem isClassS_rpow_iff {α : ℝ} (hα : 0 < α) :
    IsClassS (fun x : ℝ ↦ x ^ α) ↔ α ∈ Icc (1 : ℝ) 2 := by
  constructor
  · intro hS
    have h1 : deriv (fun x : ℝ ↦ x ^ α) 1 = α := by
      rw [Real.deriv_rpow_const, Real.one_rpow, mul_one]
    have h2 : deriv (fun x : ℝ ↦ x ^ α) 2 = α * (2 : ℝ) ^ (α - 1) := by
      rw [Real.deriv_rpow_const]
    have hmono := tauDeriv_monotoneOn hS (by norm_num : (1 : ℝ) ∈ Ici 0)
      (by norm_num : (2 : ℝ) ∈ Ici 0) (by norm_num)
    rw [tauDeriv_of_pos zero_lt_one, tauDeriv_of_pos zero_lt_two, h1, h2] at hmono
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (α - 1) := by nlinarith
    have hge1 : 1 ≤ α := by
      by_contra! hlt
      linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hlt)]
    have hbal := mul_tauDeriv_le_of_le hS zero_le_one one_le_two
    rw [tauDeriv_of_pos zero_lt_one, tauDeriv_of_pos zero_lt_two, h1, h2, one_mul] at hbal
    have hpow2 : (2 : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith
    exact ⟨hge1, by linarith [(Real.rpow_le_rpow_left_iff one_lt_two).1 hpow2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx y hy hxy ↦ Real.rpow_le_rpow hx hxy hα.le, convexOn_rpow h1,
      fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt, ?_⟩
    rw [Real.deriv_rpow_const' α]
    exact ((Real.concaveOn_rpow (sub_nonneg.2 h1) (by linarith)).smul hα.le).subset
      Ioi_subset_Ici_self (convex_Ioi 0)

/-- Power functions `x ↦ x ^ α` with `1 ≤ α ≤ 2` belong to `S₀⁺`. -/
theorem isClassS0Plus_rpow {α : ℝ} (hα : α ∈ Icc (1 : ℝ) 2) :
    IsClassS0Plus (fun x : ℝ ↦ x ^ α) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  refine ⟨(isClassS_rpow_iff hα_pos).2 hα, Real.zero_rpow hα_pos.ne', fun x hx ↦ ?_⟩
  rw [tauDeriv_of_pos hx, Real.deriv_rpow_const]
  exact mul_pos hα_pos (Real.rpow_pos_of_pos hx _)

/-- For `α > 0`, `x ↦ x ^ α` belongs to `S₀⁺` if and only if `1 ≤ α ≤ 2`. -/
theorem isClassS0Plus_rpow_iff {α : ℝ} (hα : 0 < α) :
    IsClassS0Plus (fun x : ℝ ↦ x ^ α) ↔ α ∈ Icc (1 : ℝ) 2 :=
  ⟨fun h ↦ (isClassS_rpow_iff hα).1 h.toIsClassS, isClassS0Plus_rpow⟩

/-- Nonnegative scalar multiples preserve `IsClassS`. -/
theorem isClassS_const_mul {b : ℝ} {τ : ℝ → ℝ} (hb : 0 ≤ b) (hτ : IsClassS τ) :
    IsClassS (fun x ↦ b * τ x) := by
  refine ⟨fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hτ.mono hx hy hxy) hb,
    hτ.convex.smul hb, fun x hx ↦ (hτ.diff x hx).const_mul b, ?_⟩
  have heq : deriv (fun x ↦ b * τ x) = fun x ↦ b * deriv τ x := by
    ext x; exact deriv_const_mul_field b
  rw [heq]; exact hτ.concaveDeriv.smul hb

/-- Addition preserves `IsClassS`. -/
theorem isClassS_add {τ₁ τ₂ : ℝ → ℝ} (h₁ : IsClassS τ₁) (h₂ : IsClassS τ₂) :
    IsClassS (fun x ↦ τ₁ x + τ₂ x) :=
  ⟨h₁.mono.add h₂.mono, h₁.convex.add h₂.convex, fun x hx ↦ (h₁.diff x hx).add (h₂.diff x hx),
    (h₁.concaveDeriv.add h₂.concaveDeriv).congr
      fun x hx ↦ (deriv_add (h₁.diff x hx) (h₂.diff x hx)).symm⟩

/-- Nonnegative linear combinations preserve `IsClassS` (convex cone closure). -/
theorem isClassS_conic {b₁ b₂ : ℝ} {τ₁ τ₂ : ℝ → ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (h₁ : IsClassS τ₁) (h₂ : IsClassS τ₂) :
    IsClassS (fun x ↦ b₁ * τ₁ x + b₂ * τ₂ x) :=
  isClassS_add (isClassS_const_mul hb₁ h₁) (isClassS_const_mul hb₂ h₂)

private lemma hasDerivAt_huberLoss {δ : ℝ} (x : ℝ) :
    HasDerivAt (huberLoss δ) (min x δ) x := by
  have hd_left : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
    convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring
  have hd_right : HasDerivAt (fun y : ℝ ↦ δ * (y - (1 / 2 : ℝ) * δ)) δ x :=
    (((hasDerivAt_id x).sub_const ((1 / 2 : ℝ) * δ)).const_mul δ).congr_deriv (by ring)
  rcases lt_trichotomy x δ with hlt | heq | hgt
  · rw [min_eq_left hlt.le]
    exact hd_left.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ huberLoss_le (mem_Iio.1 hy).le)
  · subst heq; rw [min_self]
    have hL : HasDerivWithinAt (huberLoss x) x (Iic x) x :=
      hd_left.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ huberLoss_le hy) (huberLoss_le le_rfl)
    have hR : HasDerivWithinAt (huberLoss x) x (Ici x) x := by
      refine hd_right.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [huberLoss_le le_rfl]; ring)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hxy
      · rw [huberLoss_le le_rfl]; ring
      · exact huberLoss_gt hxy
    have hU := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU
  · rw [min_eq_right hgt.le]
    exact hd_right.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ huberLoss_gt hy)

/-- The Huber loss `huberLoss δ` (`eq:huber`) belongs to `S₀⁺` for every `δ > 0`. -/
theorem huberLoss_mem_isClassS0Plus {δ : ℝ} (hδ : 0 < δ) :
    IsClassS0Plus (huberLoss δ) := by
  have hd : ∀ x : ℝ, deriv (huberLoss δ) x = min x δ := fun x ↦ (hasDerivAt_huberLoss x).deriv
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (huberLoss δ) x :=
    fun x ↦ (hasDerivAt_huberLoss x).differentiableAt
  have hcont : Continuous (huberLoss δ) :=
    continuous_iff_continuousAt.2 fun x ↦ (hdiff x).continuousAt
  have hmono_d : Monotone (deriv (huberLoss δ)) := fun x y hxy ↦ by
    rw [hd x, hd y]; exact min_le_min hxy le_rfl
  have hconc_d : ConcaveOn ℝ univ (deriv (huberLoss δ)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, hd]
    refine le_min ?_ ?_
    · linarith [mul_le_mul_of_nonneg_left (min_le_left x δ) ha,
        mul_le_mul_of_nonneg_left (min_le_left y δ) hb]
    · have hsum : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left (min_le_right x δ) ha,
        mul_le_mul_of_nonneg_left (min_le_right y δ) hb]
  refine ⟨⟨?_, ?_, fun x _ ↦ hdiff x, hconc_d.subset (subset_univ _) (convex_Ioi 0)⟩, ?_,
    fun x hx ↦ ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun x _ ↦ (hdiff x).differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx; rw [hd x]; exact le_min hx.le hδ.le
  · exact (hmono_d.monotoneOn (interior (Ici 0))).convexOn_of_deriv (convex_Ici 0)
      hcont.continuousOn fun x _ ↦ (hdiff x).differentiableWithinAt
  · rw [huberLoss_le hδ.le]; ring
  · rw [tauDeriv_of_pos hx, hd x]; exact lt_min hx hδ

private lemma isClassS0Plus_of_smooth {f g g' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf : ∀ x : ℝ, HasDerivAt f (g x) x) (hg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hg_pos : ∀ x : ℝ, 0 < x → 0 < g x) (hg'_nonneg : ∀ x : ℝ, 0 ≤ g' x)
    (hg'_anti : AntitoneOn g' (Ioi 0)) :
    IsClassS0Plus f := by
  have hd : deriv f = g := funext fun x ↦ (hf x).deriv
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ f x := fun x ↦ (hf x).differentiableAt
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hdiff x).continuousAt
  have hg_diff : ∀ x : ℝ, DifferentiableAt ℝ g x := fun x ↦ (hg x).differentiableAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg_diff x).continuousAt
  have hg_deriv : deriv g = g' := funext fun x ↦ (hg x).deriv
  have hg_mono : Monotone g :=
    monotone_of_deriv_nonneg hg_diff fun x ↦ by rw [hg_deriv]; exact hg'_nonneg x
  have hconc : ConcaveOn ℝ (Ioi 0) (deriv f) := by
    rw [hd]
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) hg_cont.continuousOn
      (fun x _ ↦ (hg_diff x).differentiableWithinAt) ?_
    simpa [interior_Ioi, hg_deriv] using hg'_anti
  refine ⟨⟨?_, ?_, fun x _ ↦ hdiff x, hconc⟩, hf0, fun x hx ↦ ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun x _ ↦ (hdiff x).differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx; rw [hd]; exact (hg_pos x hx).le
  · refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont.continuousOn
      (fun x _ ↦ (hdiff x).differentiableWithinAt) ?_
    rw [hd]; exact hg_mono.monotoneOn _
  · rw [tauDeriv_of_pos hx, hd]; exact hg_pos x hx

/-- The pseudo-Huber loss `pseudoHuberLoss δ` (`eq:pseudohuber`) belongs to `S₀⁺` for every
`δ > 0`. -/
theorem pseudoHuberLoss_mem_isClassS0Plus {δ : ℝ} (hδ : 0 < δ) :
    IsClassS0Plus (pseudoHuberLoss δ) := by
  let g : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2 / δ ^ 2)
  let g' : ℝ → ℝ := fun x ↦ 1 / Real.sqrt (1 + x ^ 2 / δ ^ 2) ^ 3
  have hq : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2 / δ ^ 2) (2 * x / δ ^ 2) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const (δ ^ 2))).congr_deriv
      (by ring)
  refine isClassS0Plus_of_smooth (g := g) (g' := g')
    (by rw [pseudoHuberLoss_def]; norm_num) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x hx ↦ div_pos hx (Real.sqrt_pos.2 (by positivity))) (fun x ↦ by positivity) ?_
  · have hq_pos : 0 < 1 + x ^ 2 / δ ^ 2 := by positivity
    have hsqrt_ne : Real.sqrt (1 + x ^ 2 / δ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq_pos).ne'
    have hsub := (((hq x).sqrt hq_pos.ne').sub_const 1).const_mul (δ ^ 2)
    rw [show (fun y : ℝ ↦ δ ^ 2 * (Real.sqrt (1 + y ^ 2 / δ ^ 2) - 1)) = pseudoHuberLoss δ from
      funext fun y ↦ (pseudoHuberLoss_def δ y).symm] at hsub
    exact hsub.congr_deriv (by dsimp [g]; field_simp [hδ.ne', hsqrt_ne])
  · have hq_pos : 0 < 1 + x ^ 2 / δ ^ 2 := by positivity
    have hsqrt_ne : Real.sqrt (1 + x ^ 2 / δ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq_pos).ne'
    refine ((hasDerivAt_id x).div ((hq x).sqrt hq_pos.ne') hsqrt_ne).congr_deriv ?_
    dsimp [g']
    set s : ℝ := Real.sqrt (1 + x ^ 2 / δ ^ 2)
    have hsq : s ^ 2 = 1 + x ^ 2 / δ ^ 2 := Real.sq_sqrt hq_pos.le
    field_simp [hδ.ne', hsqrt_ne]
    rw [hsq, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')]; ring
  · intro x hx y hy hxy
    have hsqrt_le : Real.sqrt (1 + x ^ 2 / δ ^ 2) ≤ Real.sqrt (1 + y ^ 2 / δ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hx2 : x ^ 2 ≤ y ^ 2 := by nlinarith [mem_Ioi.1 hx, mem_Ioi.1 hy]
      gcongr
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3)

/-- The `logCosh` loss `x ↦ Real.log (Real.cosh x)` belongs to `S₀⁺`. -/
theorem logCosh_mem_isClassS0Plus :
    IsClassS0Plus logCosh := by
  let g : ℝ → ℝ := fun x ↦ Real.sinh x / Real.cosh x
  let g' : ℝ → ℝ := fun x ↦ 1 / Real.cosh x ^ 2
  refine isClassS0Plus_of_smooth (g := g) (g' := g')
    (by rw [logCosh_def, Real.cosh_zero, Real.log_one]) ?_ ?_
    (fun x hx ↦ div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x))
    (fun x ↦ by positivity) ?_
  · intro x
    have heq : (fun y : ℝ ↦ Real.log (Real.cosh y)) = logCosh := funext fun y ↦ (logCosh_def y).symm
    have hd := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
    rwa [heq] at hd
  · intro x
    have hc := (Real.cosh_pos x).ne'
    convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc using 1
    have hsq := Real.cosh_sq_sub_sinh_sq x
    dsimp [g']; field_simp [hc]; linarith [hsq]
  · intro x hx y hy hxy
    have hc_le : Real.cosh x ≤ Real.cosh y :=
      Real.cosh_strictMonoOn.monotoneOn (mem_Ioi.1 hx).le (mem_Ioi.1 hy).le hxy
    exact one_div_le_one_div_of_le (pow_pos (Real.cosh_pos x) 2)
      (pow_le_pow_left₀ (Real.cosh_pos x).le hc_le 2)

/-- Any nonconstant `τ ∈ S` has strictly positive derivative `tauDeriv τ x > 0` for all
`x > 0`. -/
theorem tauDeriv_pos_of_nonconstant {τ : ℝ → ℝ} (hτ : IsClassS τ)
    (hnc : ∃ x ∈ Ici (0 : ℝ), τ x ≠ τ 0) :
    ∀ x ∈ Ioi 0, 0 < tauDeriv τ x := by
  intro x hx
  by_contra! hle
  have hx0 : tauDeriv τ x = 0 := le_antisymm hle (tauDeriv_nonneg hτ x (mem_Ioi.1 hx).le)
  have hzero : ∀ y ∈ Ici (0 : ℝ), tauDeriv τ y = 0 := by
    intro y hy
    rcases le_total y x with hyx | hxy
    · exact le_antisymm ((tauDeriv_monotoneOn hτ hy (mem_Ioi.1 hx).le hyx).trans_eq hx0)
        (tauDeriv_nonneg hτ y hy)
    · have hmul := mul_tauDeriv_le_of_le hτ (mem_Ioi.1 hx).le hxy
      rw [hx0, mul_zero] at hmul
      exact le_antisymm (nonpos_of_mul_nonpos_right hmul hx) (tauDeriv_nonneg hτ y hy)
  obtain ⟨z, hz, hne⟩ := hnc
  have hsub := integral_tauDeriv_eq_sub hτ le_rfl hz
  have hcon : EqOn (tauDeriv τ) (fun _ ↦ 0) (uIcc 0 z) := fun u hu ↦ by
    rw [uIcc_of_le hz] at hu; exact hzero u hu.1
  rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero] at hsub
  exact hne (by linarith)

/-- Characterization of `IsClassS0Plus`: `τ ∈ S₀⁺` if and only if on `[0, ∞)` it agrees with
`x ↦ τ₀ x - τ₀ 0` for some `τ₀ ∈ S` and is not identically zero on `(0, ∞)`. -/
theorem isClassS0Plus_iff_exists_isClassS {τ : ℝ → ℝ} :
    IsClassS0Plus τ ↔
      ∃ τ₀ : ℝ → ℝ, IsClassS τ₀ ∧ (∀ x ∈ Ici (0 : ℝ), τ x = τ₀ x - τ₀ 0) ∧
        ∃ x ∈ Ioi (0 : ℝ), τ x ≠ 0 := by
  constructor
  · intro hτ
    refine ⟨τ, hτ.toIsClassS, fun x _ ↦ by rw [hτ.map_zero, sub_zero], 1, zero_lt_one, ?_⟩
    intro h1
    have hsub := integral_tauDeriv_eq_sub hτ.toIsClassS le_rfl zero_le_one
    rw [h1, hτ.map_zero, sub_zero] at hsub
    have hint1 := intervalIntegrable_tauDeriv hτ.toIsClassS le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hint2 := intervalIntegrable_tauDeriv hτ.toIsClassS
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hge1 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), tauDeriv τ u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ tauDeriv_nonneg hτ.toIsClassS u hu.1
    have hge2 : (1 / 2 : ℝ) * tauDeriv τ (1 / 2) ≤ ∫ u in (1 / 2 : ℝ)..1, tauDeriv τ u := by
      have hc : ∫ _ in (1 / 2 : ℝ)..1, tauDeriv τ (1 / 2) = (1 / 2 : ℝ) * tauDeriv τ (1 / 2) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint2
        fun u hu ↦ tauDeriv_monotoneOn hτ.toIsClassS
          (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith [hu.1])) hu.1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2] at hsub
    have hpos := hτ.deriv_pos (1 / 2) (by norm_num)
    linarith
  · rintro ⟨τ₀, h0, heq, x₀, hx₀, hx₀_ne⟩
    have hmono : MonotoneOn τ (Ici 0) := fun x hx y hy hxy ↦ by
      rw [heq x hx, heq y hy]; exact sub_le_sub_right (h0.mono hx hy hxy) _
    have hconv : ConvexOn ℝ (Ici 0) τ := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      rw [heq x hx, heq y hy, heq (a • x + b • y) (convex_Ici 0 hx hy ha hb hab)]
      have hconv0 := h0.convex.2 hx hy ha hb hab
      have h0sum : a * τ₀ 0 + b * τ₀ 0 = τ₀ 0 := by rw [← add_mul, hab, one_mul]
      simp only [smul_eq_mul] at hconv0 ⊢; linarith
    have hdiff : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ τ x := fun x hx ↦
      ((h0.diff x hx).sub_const (τ₀ 0)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ heq y (mem_Ioi.1 hy).le)
    have hderiv_eq : ∀ x ∈ Ioi (0 : ℝ), deriv τ x = deriv τ₀ x := fun x hx ↦ by
      have h_ev : τ =ᶠ[𝓝 x] fun y ↦ τ₀ y - τ₀ 0 :=
        eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ heq y (mem_Ioi.1 hy).le
      rw [h_ev.deriv_eq, deriv_sub_const]
    have hnc : ∃ x ∈ Ici (0 : ℝ), τ₀ x ≠ τ₀ 0 := ⟨x₀, (mem_Ioi.1 hx₀).le, fun hxeq ↦ by
      apply hx₀_ne; rw [heq x₀ (mem_Ioi.1 hx₀).le, hxeq, sub_self]⟩
    refine ⟨⟨hmono, hconv, hdiff, h0.concaveDeriv.congr fun x hx ↦ (hderiv_eq x hx).symm⟩,
      by rw [heq 0 (mem_Ici.2 le_rfl), sub_self], fun x hx ↦ ?_⟩
    rw [tauDeriv_of_pos hx, hderiv_eq x hx, ← tauDeriv_of_pos hx]
    exact tauDeriv_pos_of_nonconstant h0 hnc x hx

end ExamplesAndCone

end

end Papers.arxiv_2310_13668
