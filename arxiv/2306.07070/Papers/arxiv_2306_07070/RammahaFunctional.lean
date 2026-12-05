module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.IntegralSystem

import PaperLib.Analysis.ODE.KatoBlowUp
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rammaha Characteristic-Weighted Functional and Quadratic Seed Bound (Section 4)

Rammaha's characteristic-weighted spatial integral functional $H(t)$, its first and second time
derivatives $H'(t)$ and $H''(t)$, the Duhamel decomposition of $H''(t)$, and the linear-data
quadratic lower bound $H(t) \ge C_f \varepsilon t^2$ (eqs. 4.1–4.4), following the first half of
Section 4 of `arXiv:2306.07070v1`.

## Main declarations

- `rammahaFunctional`, `rammahaFunctionalDeriv`, `rammahaFunctionalSecondDeriv`,
  `rammahaNonlinearIntegral`, `rammahaSeedConst`, `rammahaMidpoint` (with `_def` and `_apply`
  lemmas): Rammaha's weighted functional $H(t)$ and auxiliary constants (eqs. 4.1–4.4).
- `rammahaFunctional_zero`, `rammahaFunctionalDeriv_zero`,
  `continuousOn_rammahaFunctionalSecondDeriv`, `hasDerivWithinAt_rammahaFunctional`,
  `hasDerivWithinAt_rammahaFunctionalDeriv`: initial values and derivatives of $H(t)$ on $[0, T]$.
- `rammahaFunctionalSecondDeriv_eq`, `rammahaFunctionalSecondDeriv_ge_seed`,
  `rammahaFunctional_ge_seed`: Duhamel decomposition of $H''(t)$ and quadratic seed bound
  $H(t) \ge C_f \varepsilon t^2$ (eqs. 4.2–4.3).

## Source correspondence

- `\label{H''}`, `\label{R_1}` (eqs. 4.1–4.4): `rammahaFunctional`,
  `rammahaFunctionalSecondDeriv_eq`, `rammahaFunctional_ge_seed`, `rammahaMidpoint`.

## Formalization Notes

In `arXiv:2306.07070v1`, the displayed formula for $H''(t)$ in eq. (4.2) writes
$\int_{t + R_0}^{t + R} u(x, s)\,dx$ with a typographical dummy variable $s$ in place of $t$;
`rammahaFunctionalSecondDeriv` uses the exact spatial slice $\int_{t + R_0}^{t + R} u(x, t)\,dx$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### 1. Rammaha characteristic-weighted functional and time derivatives -/

section RammahaFunctional

/-- Rammaha's characteristic-weighted integral functional
$H(t) := \int_0^t (t - s) \int_{s + R_0}^{s + R} u(x, s)\,\mathrm{d}x\,\mathrm{d}s$ (eq. 4.1). -/
def rammahaFunctional (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (t - s) * ∫ x in (s + R₀)..(s + R), u x s

/-- Definitional formula for `rammahaFunctional`. -/
theorem rammahaFunctional_def (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaFunctional R₀ R u t =
      ∫ s in (0 : ℝ)..t, (t - s) * ∫ x in (s + R₀)..(s + R), u x s :=
  rfl

/-- Pointwise evaluation formula for `rammahaFunctional`. -/
@[simp, grind =]
theorem rammahaFunctional_apply (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaFunctional R₀ R u t =
      ∫ s in (0 : ℝ)..t, (t - s) * ∫ x in (s + R₀)..(s + R), u x s :=
  rfl

/-- First derivative $H'(t) = \int_0^t \int_{s + R_0}^{s + R} u(x, s)\,\mathrm{d}x\,\mathrm{d}s$. -/
def rammahaFunctionalDeriv (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ x in (s + R₀)..(s + R), u x s

/-- Definitional formula for `rammahaFunctionalDeriv`. -/
theorem rammahaFunctionalDeriv_def (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaFunctionalDeriv R₀ R u t =
      ∫ s in (0 : ℝ)..t, ∫ x in (s + R₀)..(s + R), u x s :=
  rfl

/-- Pointwise evaluation formula for `rammahaFunctionalDeriv`. -/
@[simp, grind =]
theorem rammahaFunctionalDeriv_apply (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaFunctionalDeriv R₀ R u t =
      ∫ s in (0 : ℝ)..t, ∫ x in (s + R₀)..(s + R), u x s :=
  rfl

/-- Second derivative $H''(t) = \int_{t + R_0}^{t + R} u(x, t)\,\mathrm{d}x$ (eq. 4.2). -/
def rammahaFunctionalSecondDeriv (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (t + R₀)..(t + R), u x t

/-- Definitional formula for `rammahaFunctionalSecondDeriv`. -/
theorem rammahaFunctionalSecondDeriv_def (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaFunctionalSecondDeriv R₀ R u t = ∫ x in (t + R₀)..(t + R), u x t :=
  rfl

/-- Pointwise evaluation formula for `rammahaFunctionalSecondDeriv`. -/
@[simp, grind =]
theorem rammahaFunctionalSecondDeriv_apply (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaFunctionalSecondDeriv R₀ R u t = ∫ x in (t + R₀)..(t + R), u x t :=
  rfl

/-- Nonlinear triple integral
$F(t) := \int_{t + R_0}^{t + R} \int_0^t \int_{x - t + s}^{x + t - s} |u_x(y, s)|^p\,
\mathrm{d}y\,\mathrm{d}s\,\mathrm{d}x$ appearing in $H''(t)$ (line 590). -/
def rammahaNonlinearIntegral (R₀ R p : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (t + R₀)..(t + R), ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s),
    |deriv (fun z ↦ u z s) y| ^ p

/-- Definitional formula for `rammahaNonlinearIntegral`. -/
theorem rammahaNonlinearIntegral_def (R₀ R p : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaNonlinearIntegral R₀ R p u t =
      ∫ x in (t + R₀)..(t + R), ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s),
        |deriv (fun z ↦ u z s) y| ^ p :=
  rfl

/-- Pointwise evaluation formula for `rammahaNonlinearIntegral`. -/
@[simp, grind =]
theorem rammahaNonlinearIntegral_apply (R₀ R p : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rammahaNonlinearIntegral R₀ R p u t =
      ∫ x in (t + R₀)..(t + R), ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s),
        |deriv (fun z ↦ u z s) y| ^ p :=
  rfl

/-- Initial-data seed constant $C_f := \frac{1}{4} \int_{R_0}^R f(y)\,\mathrm{d}y$ (line 598). -/
def rammahaSeedConst (R₀ R : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ y in R₀..R, f y

/-- Definitional formula for `rammahaSeedConst`. -/
theorem rammahaSeedConst_def (R₀ R : ℝ) (f : ℝ → ℝ) :
    rammahaSeedConst R₀ R f = (1 / 4 : ℝ) * ∫ y in R₀..R, f y :=
  rfl

/-- Pointwise evaluation formula for `rammahaSeedConst`. -/
@[simp, grind =]
theorem rammahaSeedConst_apply (R₀ R : ℝ) (f : ℝ → ℝ) :
    rammahaSeedConst R₀ R f = (1 / 4 : ℝ) * ∫ y in R₀..R, f y :=
  rfl

/-- Characteristic half-width $R_1 := (R - R_0) / 2$ (eq. 4.4). -/
def rammahaMidpoint (R₀ R : ℝ) : ℝ :=
  (R - R₀) / 2

/-- Definitional formula for `rammahaMidpoint`. -/
theorem rammahaMidpoint_def (R₀ R : ℝ) : rammahaMidpoint R₀ R = (R - R₀) / 2 :=
  rfl

/-- Pointwise evaluation formula for `rammahaMidpoint`. -/
@[simp, grind =]
theorem rammahaMidpoint_apply (R₀ R : ℝ) : rammahaMidpoint R₀ R = (R - R₀) / 2 :=
  rfl

/-- Initial value `rammahaFunctional R₀ R u 0 = 0`. -/
theorem rammahaFunctional_zero (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) :
    rammahaFunctional R₀ R u 0 = 0 := by
  simp [rammahaFunctional_apply]

/-- Initial value `rammahaFunctionalDeriv R₀ R u 0 = 0`. -/
theorem rammahaFunctionalDeriv_zero (R₀ R : ℝ) (u : ℝ → ℝ → ℝ) :
    rammahaFunctionalDeriv R₀ R u 0 = 0 := by
  simp [rammahaFunctionalDeriv_apply]

/-- Continuity of `rammahaFunctionalSecondDeriv R₀ R u` on `[0, T]` when $u$ is continuous on
`slab T` ($T > 0$). -/
theorem continuousOn_rammahaFunctionalSecondDeriv {R₀ R T : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hu : ContinuousOn (Function.uncurry u) (slab T)) :
    ContinuousOn (rammahaFunctionalSecondDeriv R₀ R u) (Set.Icc 0 T) := by
  let A : ℝ := min R₀ R - 1
  let B : ℝ := T + max R₀ R + 1
  have hK : IsCompact (Set.Icc A B ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hu_K : ContinuousOn (Function.uncurry u) (Set.Icc A B ×ˢ Set.Icc 0 T) :=
    hu.mono fun _ h ↦ mem_slab.mpr h.2
  obtain ⟨w₀, _, hw₀⟩ := hK.exists_isMaxOn
    ⟨(A, 0), ⟨⟨le_rfl, by dsimp [A, B]; linarith [min_le_left R₀ R, le_max_left R₀ R]⟩,
      ⟨le_rfl, hT.le⟩⟩⟩
    (continuous_norm.comp_continuousOn hu_K)
  set M : ℝ := |Function.uncurry u w₀|
  have hu_le : ∀ x ∈ Set.Icc A B, ∀ s ∈ Set.Icc 0 T, |u x s| ≤ M :=
    fun x hx s hs ↦ isMaxOn_iff.mp hw₀ (x, s) ⟨hx, hs⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hu_K)
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlen_nn : 0 ≤ |R - R₀| := abs_nonneg _
  have hlen1 : 0 < |R - R₀| + 1 := by positivity
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hunif_ball⟩ := hunif (ε / (3 * (|R - R₀| + 1))) (div_pos hε (by positivity))
  set δ : ℝ := min (1 / 2 : ℝ) (min δ₁ (ε / (3 * (M + 1))))
  refine ⟨δ, lt_min (by norm_num) (lt_min hδ₁ (div_pos hε (by positivity))), fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hmem_s₀ : ∀ x ∈ uIcc (s₀ + R₀) (s₀ + R), x ∈ Set.Icc A B := by
    intro x hx
    rcases le_total R₀ R with hR | hR
    · rw [uIcc_of_le (by linarith)] at hx
      exact ⟨by dsimp [A]; linarith [hx.1, hs₀.1, min_le_left R₀ R],
        by dsimp [B]; linarith [hx.2, hs₀.2, le_max_right R₀ R]⟩
    · rw [uIcc_comm, uIcc_of_le (by linarith)] at hx
      exact ⟨by dsimp [A]; linarith [hx.1, hs₀.1, min_le_right R₀ R],
        by dsimp [B]; linarith [hx.2, hs₀.2, le_max_left R₀ R]⟩
  have hmem_s : ∀ x ∈ uIcc (s + R₀) (s + R), x ∈ Set.Icc A B := by
    intro x hx
    rcases le_total R₀ R with hR | hR
    · rw [uIcc_of_le (by linarith)] at hx
      exact ⟨by dsimp [A]; linarith [hx.1, hs.1, min_le_left R₀ R],
        by dsimp [B]; linarith [hx.2, hs.2, le_max_right R₀ R]⟩
    · rw [uIcc_comm, uIcc_of_le (by linarith)] at hx
      exact ⟨by dsimp [A]; linarith [hx.1, hs.1, min_le_right R₀ R],
        by dsimp [B]; linarith [hx.2, hs.2, le_max_left R₀ R]⟩
  have hmem_mix : ∀ x ∈ uIcc (s₀ + R₀) (s₀ + R), x + (s - s₀) ∈ Set.Icc A B := by
    intro x hx
    rcases le_total R₀ R with hR | hR
    · rw [uIcc_of_le (by linarith)] at hx
      exact ⟨by dsimp [A]; linarith [hx.1, hs.1, min_le_left R₀ R],
        by dsimp [B]; linarith [hx.2, hs.2, le_max_right R₀ R]⟩
    · rw [uIcc_comm, uIcc_of_le (by linarith)] at hx
      exact ⟨by dsimp [A]; linarith [hx.1, hs.1, min_le_right R₀ R],
        by dsimp [B]; linarith [hx.2, hs.2, le_max_left R₀ R]⟩
  have hi_s : IntervalIntegrable (fun x ↦ u x s) volume (s + R₀) (s + R) :=
    (hu_K.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hmem_s x hx, hs⟩).intervalIntegrable
  have hi_s₀ : IntervalIntegrable (fun x ↦ u x s₀) volume (s₀ + R₀) (s₀ + R) :=
    (hu_K.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hmem_s₀ x hx, hs₀⟩).intervalIntegrable
  have hi_shift : IntervalIntegrable (fun x ↦ u (x + (s - s₀)) s) volume (s₀ + R₀) (s₀ + R) :=
    (hu_K.comp ((continuous_id.add continuous_const).prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hmem_mix x hx, hs⟩).intervalIntegrable
  have hshift_eq : ∫ x in (s + R₀)..(s + R), u x s =
      ∫ x in (s₀ + R₀)..(s₀ + R), u (x + (s - s₀)) s := by
    have h1 := intervalIntegral.integral_comp_add_right (a := s₀ + R₀) (b := s₀ + R)
      (fun x ↦ u x s) (s - s₀)
    have ha : s₀ + R₀ + (s - s₀) = s + R₀ := by ring
    have hb : s₀ + R + (s - s₀) = s + R := by ring
    rw [ha, hb] at h1
    exact h1.symm
  rw [rammahaFunctionalSecondDeriv_apply, rammahaFunctionalSecondDeriv_apply, hshift_eq,
    ← intervalIntegral.integral_sub hi_shift hi_s₀]
  have hnorm : |∫ x in (s₀ + R₀)..(s₀ + R), (u (x + (s - s₀)) s - u x s₀)| ≤
      (2 * (ε / (3 * (|R - R₀| + 1)))) * |(s₀ + R) - (s₀ + R₀)| := by
    change ‖∫ x in (s₀ + R₀)..(s₀ + R), (u (x + (s - s₀)) s - u x s₀)‖ ≤ _
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    have hx' := uIoc_subset_uIcc hx
    have h1 : |u (x + (s - s₀)) s - u (x + (s - s₀)) s₀| ≤ ε / (3 * (|R - R₀| + 1)) := by
      have hd : dist (x + (s - s₀), s) (x + (s - s₀), s₀) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [← Real.dist_eq]
      exact (hunif_ball _ ⟨hmem_mix x hx', hs⟩ _ ⟨hmem_mix x hx', hs₀⟩ hd).le
    have h2 : |u (x + (s - s₀)) s₀ - u x s₀| ≤ ε / (3 * (|R - R₀| + 1)) := by
      have hd : dist (x + (s - s₀), s₀) (x, s₀) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, add_sub_cancel_left]
        exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [← Real.dist_eq]
      exact (hunif_ball _ ⟨hmem_mix x hx', hs₀⟩ _ ⟨hmem_s₀ x hx', hs₀⟩ hd).le
    rw [Real.norm_eq_abs]
    have heq : u (x + (s - s₀)) s - u x s₀ =
        (u (x + (s - s₀)) s - u (x + (s - s₀)) s₀) + (u (x + (s - s₀)) s₀ - u x s₀) := by ring
    rw [heq]
    linarith [abs_add_le (u (x + (s - s₀)) s - u (x + (s - s₀)) s₀)
      (u (x + (s - s₀)) s₀ - u x s₀)]
  have heq_len : |(s₀ + R) - (s₀ + R₀)| = |R - R₀| := by ring_nf
  rw [heq_len] at hnorm
  have hpos_c : 0 < 2 * (ε / (3 * (|R - R₀| + 1))) := by positivity
  calc |∫ x in (s₀ + R₀)..(s₀ + R), (u (x + (s - s₀)) s - u x s₀)|
      ≤ (2 * (ε / (3 * (|R - R₀| + 1)))) * |R - R₀| := hnorm
    _ < (2 * (ε / (3 * (|R - R₀| + 1)))) * (|R - R₀| + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hpos_c
    _ = (2 / 3 : ℝ) * ε := by
        have hne : |R - R₀| + 1 ≠ 0 := hlen1.ne'
        field_simp [hne]
    _ < ε := by linarith

/-- Relative derivative of `rammahaFunctionalDeriv` within `[0, T]`. -/
theorem hasDerivWithinAt_rammahaFunctionalDeriv {R₀ R T : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hu : ContinuousOn (Function.uncurry u) (slab T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (rammahaFunctionalDeriv R₀ R u)
      (rammahaFunctionalSecondDeriv R₀ R u t) (Set.Icc 0 T) t := by
  have hcont := continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R) hT hu
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun s _ ↦ rammahaFunctionalSecondDeriv R₀ R u s) (Ft := fun _ _ ↦ 0)
    (hcont.comp continuousOn_fst fun _ h ↦ h.1) continuousOn_const
    (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _) ⟨le_rfl, hT.le⟩ ht
    eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Set.Icc 0 T))
  change HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, rammahaFunctionalSecondDeriv R₀ R u s)
    (rammahaFunctionalSecondDeriv R₀ R u t) (Set.Icc 0 T) t
  simpa using hleib

/-- Relative derivative of `rammahaFunctional` within `[0, T]`. -/
theorem hasDerivWithinAt_rammahaFunctional {R₀ R T : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hu : ContinuousOn (Function.uncurry u) (slab T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (rammahaFunctional R₀ R u)
      (rammahaFunctionalDeriv R₀ R u t) (Set.Icc 0 T) t := by
  have hG_cont := continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R) hT hu
  have hint_G : IntervalIntegrable (rammahaFunctionalSecondDeriv R₀ R u) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    exact hG_cont.integrableOn_Icc
  have hSG_cont : ContinuousOn (fun s ↦ s * rammahaFunctionalSecondDeriv R₀ R u s) (Set.Icc 0 T) :=
    continuousOn_id.mul hG_cont
  have hint_SG :
      IntervalIntegrable (fun s ↦ s * rammahaFunctionalSecondDeriv R₀ R u s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    exact hSG_cont.integrableOn_Icc
  have hd1 := hasDerivWithinAt_rammahaFunctionalDeriv (R₀ := R₀) (R := R) hT hu ht
  have hd2_raw := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun s _ ↦ s * rammahaFunctionalSecondDeriv R₀ R u s) (Ft := fun _ _ ↦ 0)
    (hSG_cont.comp continuousOn_fst fun _ h ↦ h.1) continuousOn_const
    (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _) ⟨le_rfl, hT.le⟩ ht
    eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Set.Icc 0 T))
  have hd2 : HasDerivWithinAt
      (fun r ↦ ∫ s in (0 : ℝ)..r, s * rammahaFunctionalSecondDeriv R₀ R u s)
      (t * rammahaFunctionalSecondDeriv R₀ R u t) (Set.Icc 0 T) t := by
    simpa using hd2_raw
  have hprod := ((hasDerivWithinAt_id t (Set.Icc 0 T)).mul hd1).sub hd2
  have hcongr : ∀ r ∈ Set.Icc 0 T,
      rammahaFunctional R₀ R u r =
        r * rammahaFunctionalDeriv R₀ R u r -
          ∫ s in (0 : ℝ)..r, s * rammahaFunctionalSecondDeriv R₀ R u s := by
    intro r hr
    rw [rammahaFunctional_apply, rammahaFunctionalDeriv_apply]
    have hsub_r : uIcc 0 r ⊆ uIcc 0 T := by
      rw [uIcc_of_le hr.1, uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_right hr.2
    have hi1 := hint_G.mono_set hsub_r
    have hi2 := hint_SG.mono_set hsub_r
    have heq : (fun s ↦ (r - s) * rammahaFunctionalSecondDeriv R₀ R u s) =
        fun s ↦ r * rammahaFunctionalSecondDeriv R₀ R u s -
          s * rammahaFunctionalSecondDeriv R₀ R u s := by ext s; ring
    change ∫ s in (0 : ℝ)..r, (r - s) * rammahaFunctionalSecondDeriv R₀ R u s = _
    rw [heq, intervalIntegral.integral_sub (hi1.const_mul r) hi2,
      intervalIntegral.integral_const_mul]
    rfl
  refine (hprod.congr hcongr (hcongr t ht)).congr_deriv ?_
  simp only [id_eq, one_mul]
  ring

end RammahaFunctional

/-! ### 2. Quadratic linear-data lower bound (eq. 4.3) -/

section QuadraticSeed

/-- Duhamel decomposition of $H''(t)$ (eq. 4.2):
$H''(t) = \varepsilon \int_{t + R_0}^{t + R} u^0(x, t)\,\mathrm{d}x + \frac{1}{2} F(t)$. -/
theorem rammahaFunctionalSecondDeriv_eq {f g : ℝ → ℝ} {p ε T R₀ R : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hu : IsClassicalSolution f g p ε T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    rammahaFunctionalSecondDeriv R₀ R u t =
      (ε * ∫ x in (t + R₀)..(t + R), freeWave f g x t) +
        (1 / 2 : ℝ) * rammahaNonlinearIntegral R₀ R p u t := by
  let nl : ℝ → ℝ → ℝ := fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p
  have hnl_cont : ContinuousOn (Function.uncurry nl) (slab T) :=
    (Real.continuous_rpow_const (zero_le_one.trans hp.le)).comp_continuousOn
      (continuous_abs.comp_continuousOn
        (continuousOn_deriv_space_of_contDiffOn_one_slab hT (hu.contDiffOn.of_le one_le_two)))
  have h0_cont : Continuous (fun x ↦ ε * freeWave f g x t) :=
    continuous_const.mul ((contDiff_freeWave hf hg).continuous.comp
      (continuous_id.prodMk continuous_const))
  have hL_cont : Continuous (fun x ↦ duhamelWaveOp nl x t) :=
    continuousOn_univ.mp ((continuousOn_duhamelWaveOp hnl_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr ht)
  rw [rammahaFunctionalSecondDeriv_apply, rammahaNonlinearIntegral_apply]
  have hcongr : EqOn (fun x ↦ u x t) (fun x ↦ ε * freeWave f g x t + duhamelWaveOp nl x t)
      (uIcc (t + R₀) (t + R)) := fun x _ ↦ hu.eq_freeWave_add_duhamelWaveOp hp hT hf hg ht
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (h0_cont.intervalIntegrable _ _) (hL_cont.intervalIntegrable _ _)]
  congr 1
  · rw [intervalIntegral.integral_const_mul]
  · simp only [duhamelWaveOp_apply, nl]
    rw [intervalIntegral.integral_const_mul]

/-- Lower bound $H''(t) \ge 2 C_f \varepsilon$ and nonnegativity $H''(t) \ge 0$ for nonnegative
initial data ($R_0 \le R$, $0 \le \varepsilon$, $t \in [0, T]$). -/
theorem rammahaFunctionalSecondDeriv_ge_seed {f g : ℝ → ℝ} {p ε T R₀ R : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T) (hε : 0 ≤ ε) (hR : R₀ ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hu : IsClassicalSolution f g p ε T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    2 * rammahaSeedConst R₀ R f * ε ≤ rammahaFunctionalSecondDeriv R₀ R u t ∧
      0 ≤ rammahaFunctionalSecondDeriv R₀ R u t := by
  have hF_nn : 0 ≤ rammahaNonlinearIntegral R₀ R p u t := by
    rw [rammahaNonlinearIntegral_apply]
    refine intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ ?_
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
    refine intervalIntegral.integral_nonneg (by linarith [hs.2]) fun y _ ↦ ?_
    positivity
  have h0_ge : (1 / 2 : ℝ) * ∫ y in R₀..R, f y ≤
      ∫ x in (t + R₀)..(t + R), freeWave f g x t := by
    have hshift : ∫ y in R₀..R, f y = ∫ x in (t + R₀)..(t + R), f (x - t) := by
      have h1 := intervalIntegral.integral_comp_sub_right (a := t + R₀) (b := t + R) f t
      have ha : t + R₀ - t = R₀ := by ring
      have hb : t + R - t = R := by ring
      rw [ha, hb] at h1
      exact h1.symm
    rw [hshift, ← intervalIntegral.integral_const_mul]
    have hcont_lhs : Continuous (fun x ↦ (1 / 2 : ℝ) * f (x - t)) :=
      continuous_const.mul (hf.continuous.comp (continuous_id.sub continuous_const))
    have hcont_rhs : Continuous (fun x ↦ freeWave f g x t) :=
      (contDiff_freeWave hf hg).continuous.comp (continuous_id.prodMk continuous_const)
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun x _ ↦ ?_
    rw [freeWave_apply]
    have hg_int : 0 ≤ ∫ y in (x - t)..(x + t), g y :=
      intervalIntegral.integral_nonneg (by linarith [ht.1]) fun y _ ↦ hg_nn y
    have hf_plus : 0 ≤ f (x + t) := hf_nn (x + t)
    linarith
  have hseed_nn : 0 ≤ rammahaSeedConst R₀ R f := by
    rw [rammahaSeedConst_apply]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hR fun y _ ↦ hf_nn y)
  have heq := rammahaFunctionalSecondDeriv_eq (R₀ := R₀) (R := R) hp hT hf hg hu ht
  have h_main : 2 * rammahaSeedConst R₀ R f * ε ≤ rammahaFunctionalSecondDeriv R₀ R u t := by
    rw [heq, rammahaSeedConst_apply]
    calc 2 * ((1 / 4 : ℝ) * ∫ y in R₀..R, f y) * ε
        = ε * ((1 / 2 : ℝ) * ∫ y in R₀..R, f y) := by ring
      _ ≤ ε * ∫ x in (t + R₀)..(t + R), freeWave f g x t :=
          mul_le_mul_of_nonneg_left h0_ge hε
      _ ≤ (ε * ∫ x in (t + R₀)..(t + R), freeWave f g x t) +
            (1 / 2 : ℝ) * rammahaNonlinearIntegral R₀ R p u t :=
          le_add_of_nonneg_right (mul_nonneg (by norm_num) hF_nn)
  exact ⟨h_main, (mul_nonneg (mul_nonneg zero_le_two hseed_nn) hε).trans h_main⟩

/-- Quadratic linear-data lower bound $H(t) \ge C_f \varepsilon t^2$ for all $t \in [0, T]$
(eq. 4.3). -/
theorem rammahaFunctional_ge_seed {f g : ℝ → ℝ} {p ε T R₀ R : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T) (hε : 0 ≤ ε) (hR : R₀ ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hu : IsClassicalSolution f g p ε T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    rammahaSeedConst R₀ R f * ε * t ^ 2 ≤ rammahaFunctional R₀ R u t := by
  set Cf := rammahaSeedConst R₀ R f
  have hu_cont := hu.contDiffOn.continuousOn
  have hstep1 : ∀ s ∈ Set.Icc 0 T, 2 * Cf * ε * s ≤ rammahaFunctionalDeriv R₀ R u s := by
    intro s hs
    let φ₁ : ℝ → ℝ := fun r ↦ rammahaFunctionalDeriv R₀ R u r - 2 * Cf * ε * r
    have hmono : MonotoneOn φ₁ (Set.Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun r hr ↦ ((hasDerivWithinAt_rammahaFunctionalDeriv hT hu_cont hr).sub
          (((hasDerivWithinAt_id r (Set.Icc 0 T)).const_mul (2 * Cf * ε)).congr_deriv
            (mul_one _))).continuousWithinAt)
        (fun r hr ↦ ((hasDerivWithinAt_rammahaFunctionalDeriv hT hu_cont (interior_subset hr)).sub
          (((hasDerivWithinAt_id r (Set.Icc 0 T)).const_mul (2 * Cf * ε)).congr_deriv
            (mul_one _))).mono interior_subset)
        (fun r hr ↦ ?_)
      have hge := (rammahaFunctionalSecondDeriv_ge_seed (R₀ := R₀) (R := R) hp hT hε hR
        hf hg hf_nn hg_nn hu (interior_subset hr)).1
      change 2 * Cf * ε ≤ rammahaFunctionalSecondDeriv R₀ R u r at hge
      linarith
    have h0 := hmono ⟨le_rfl, hT.le⟩ hs hs.1
    change rammahaFunctionalDeriv R₀ R u 0 - 2 * Cf * ε * 0 ≤
      rammahaFunctionalDeriv R₀ R u s - 2 * Cf * ε * s at h0
    rw [rammahaFunctionalDeriv_zero, mul_zero, sub_zero] at h0
    linarith
  let φ₂ : ℝ → ℝ := fun r ↦ rammahaFunctional R₀ R u r - Cf * ε * r ^ 2
  have hsq_deriv : ∀ r : ℝ,
      HasDerivWithinAt (fun z : ℝ ↦ z ^ 2) (2 * r) (Set.Icc 0 T) r := fun r ↦
    (((hasDerivWithinAt_id r (Set.Icc 0 T)).mul (hasDerivWithinAt_id r (Set.Icc 0 T))).congr
      (fun z _ ↦ sq z) (sq r)).congr_deriv (by simp only [id_eq]; ring)
  have hsub_deriv : ∀ r : ℝ,
      HasDerivWithinAt (fun z : ℝ ↦ Cf * ε * z ^ 2) (2 * Cf * ε * r) (Set.Icc 0 T) r := fun r ↦
    ((hsq_deriv r).const_mul (Cf * ε)).congr_deriv (by ring)
  have hmono2 : MonotoneOn φ₂ (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun r hr ↦ ((hasDerivWithinAt_rammahaFunctional hT hu_cont hr).sub
        (hsub_deriv r)).continuousWithinAt)
      (fun r hr ↦ ((hasDerivWithinAt_rammahaFunctional hT hu_cont (interior_subset hr)).sub
        (hsub_deriv r)).mono interior_subset)
      (fun r hr ↦ ?_)
    have hge := hstep1 r (interior_subset hr)
    linarith
  have h0 := hmono2 ⟨le_rfl, hT.le⟩ ht ht.1
  change rammahaFunctional R₀ R u 0 - Cf * ε * 0 ^ 2 ≤
    rammahaFunctional R₀ R u t - Cf * ε * t ^ 2 at h0
  rw [rammahaFunctional_zero] at h0
  linarith

end QuadraticSeed

end Papers.arxiv_2306_07070
