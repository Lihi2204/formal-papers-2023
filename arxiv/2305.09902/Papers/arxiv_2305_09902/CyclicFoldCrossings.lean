module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.CyclicFoldBifurcation
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical Sign-Changing Periodic Orbits and Algebraic Crossing System

Formalization of Section 3.2 (`final1D.tex`, `\label{7}`–`\label{10}`, lines 359–426)
of Budd and Kuske (`arXiv:2305.09902v1`) for the periodically forced non-smooth scalar ODE
`dx/dt = 2|x| - μ + A cos(ω t)`.

## Main results

* `IsPhysicalSignChangingOrbit`: canonical predicate for a `(2π / ω)`-periodic solution with
  single positive excursion `(a / ω, b / ω)` and single negative excursion
  `(b / ω, a / ω + 2π / ω)` matching `piecePos` and `pieceNeg`.
* `isPhysicalSignChangingOrbit_algebraic_system`: every `IsPhysicalSignChangingOrbit` solves
  `\label{4}` and `\label{7}`–`\label{10}`, satisfies the crossing-slope bounds
  `μ ≤ A cos(a)` and `A cos(b) ≤ μ`, and has `Cp < 0`, `0 < Cm`, and `0 < μ`.
* `cyclicFoldMu_le_and_lt_grazingMu_of_isPhysicalSignChangingOrbit`: for `0 < A`, every
  `IsPhysicalSignChangingOrbit` lies in `μ ∈ [cyclicFoldMu A ω, grazingMu A ω)`.
* `isPhysicalSignChangingOrbit_symmetric_at_cf`: explicit symmetric crossing orbit at `a = 0`,
  `b = π` when `μ = cyclicFoldMu A ω`.
* `exists_physicalSignChangingOrbit_of_mem_Ico` & `physicalSignChangingOrbit_unique_on_Ico`:
  for `0 < A`, `0 < ω`, and every `μ ∈ [cyclicFoldMu A ω, grazingMu A ω)`, the stable periodic
  orbit is a physical sign-changing orbit with `0 ≤ a < b ≤ π` (strict `0 < a` and `b < π` when
  `cyclicFoldMu A ω < μ`), uniquely parameterized on `0 ≤ a < b < 2π`.
* `grazing_limit_Cm_eq_zero`: at `μ = grazingMu A ω`, `negPeriodicOrbit` matches `pieceNeg` with
  `b = arctan(ω / 2)` and `Cm = 0` (`final1D.tex:426`).

## Source correspondence

* `final1D.tex`, Section 3.2 (lines 359–426): `\label{4}`, `\label{7}`–`\label{10}`.

## Formalization notes

None in this module (see `CyclicFolds.lean` for `\label{v1}`).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

private lemma hasDerivAt_mul_sin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
  ((Real.hasDerivAt_sin (ω * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)

private lemma hasDerivAt_mul_exp (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

/-- Predicate asserting that `x` is a physical `(2π / ω)`-periodic sign-changing solution of
`dx/dt = 2|x| - μ + A cos(ω t)` spending `(a / ω, b / ω)` in `S⁺` (`x > 0`) and
`(b / ω, a / ω + 2π / ω)` in `S⁻` (`x < 0`), matching `piecePos` and `pieceNeg`. -/
def IsPhysicalSignChangingOrbit (μ A ω a b Cp Cm : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < ω ∧ a < b ∧ b < a + 2 * Real.pi ∧
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x ∧
    x (a / ω) = 0 ∧ x (b / ω) = 0 ∧
    (∀ t ∈ Ioo (a / ω) (b / ω), 0 < x t) ∧
    (∀ t ∈ Ioo (b / ω) (a / ω + 2 * Real.pi / ω), x t < 0) ∧
    (∀ t ∈ Icc (a / ω) (b / ω), x t = piecePos μ A ω a Cp t) ∧
    (∀ t ∈ Icc (b / ω) (a / ω + 2 * Real.pi / ω), x t = pieceNeg μ A ω b Cm t)

theorem isPhysicalSignChangingOrbit_def (μ A ω a b Cp Cm : ℝ) (x : ℝ → ℝ) :
    IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x =
      (0 < ω ∧ a < b ∧ b < a + 2 * Real.pi ∧
        ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
          (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x ∧
        x (a / ω) = 0 ∧ x (b / ω) = 0 ∧
        (∀ t ∈ Ioo (a / ω) (b / ω), 0 < x t) ∧
        (∀ t ∈ Ioo (b / ω) (a / ω + 2 * Real.pi / ω), x t < 0) ∧
        (∀ t ∈ Icc (a / ω) (b / ω), x t = piecePos μ A ω a Cp t) ∧
        (∀ t ∈ Icc (b / ω) (a / ω + 2 * Real.pi / ω), x t = pieceNeg μ A ω b Cm t)) := by
  rfl

@[simp, grind =]
theorem isPhysicalSignChangingOrbit_iff {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ} :
    IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x ↔
      0 < ω ∧ a < b ∧ b < a + 2 * Real.pi ∧
        ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
          (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x ∧
        x (a / ω) = 0 ∧ x (b / ω) = 0 ∧
        (∀ t ∈ Ioo (a / ω) (b / ω), 0 < x t) ∧
        (∀ t ∈ Ioo (b / ω) (a / ω + 2 * Real.pi / ω), x t < 0) ∧
        (∀ t ∈ Icc (a / ω) (b / ω), x t = piecePos μ A ω a Cp t) ∧
        (∀ t ∈ Icc (b / ω) (a / ω + 2 * Real.pi / ω), x t = pieceNeg μ A ω b Cm t) := by
  rfl

private lemma deriv_nonneg_at_right_pos {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hf0 : f t₀ = 0) (hf_pos : ∀ s ∈ Ioo t₀ t₁, 0 < f s)
    (hd : DifferentiableAt ℝ f t₀) : 0 ≤ deriv f t₀ := by
  by_contra! hneg
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono (s := Ioi t₀) t₀ fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs))
  obtain ⟨s, hs_slope, hs_mem⟩ :=
    ((hslope.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsGT ht)).frequently.exists
  rw [slope_def_field, hf0, sub_zero] at hs_slope
  have hnum := hf_pos s hs_mem
  have hden : 0 < s - t₀ := sub_pos.mpr hs_mem.1
  linarith [div_pos hnum hden]

private lemma deriv_nonpos_at_left_pos {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hf1 : f t₁ = 0) (hf_pos : ∀ s ∈ Ioo t₀ t₁, 0 < f s)
    (hd : DifferentiableAt ℝ f t₁) : deriv f t₁ ≤ 0 := by
  by_contra! hpos
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono (s := Iio t₁) t₁ fun _ hs ↦ ne_of_lt (mem_Iio.mp hs))
  obtain ⟨s, hs_slope, hs_mem⟩ :=
    ((hslope.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT ht)).frequently.exists
  rw [slope_def_field, hf1, sub_zero] at hs_slope
  have hnum := hf_pos s hs_mem
  have hden : s - t₁ < 0 := sub_neg.mpr hs_mem.2
  linarith [div_neg_of_pos_of_neg hnum hden]

/-- Every `IsPhysicalSignChangingOrbit` satisfies the compatibility equations,
algebraic system (`\label{7}`–`\label{10}`), crossing-slope inequalities `μ ≤ A cos(a)` and
`A cos(b) ≤ μ`, sign conditions `Cp < 0` and `0 < Cm`, and `0 < μ`. -/
theorem isPhysicalSignChangingOrbit_algebraic_system {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    (piecePos μ A ω a Cp (a / ω) = 0 ∧
      piecePos μ A ω a Cp (b / ω) = 0 ∧
      pieceNeg μ A ω b Cm (b / ω) = 0 ∧
      pieceNeg μ A ω b Cm (a / ω + 2 * Real.pi / ω) = 0) ∧
    (μ / 2 + Cp + Qplus A ω (a / ω) = 0 ∧
      μ / 2 + Cp * Real.exp (2 * (b - a) / ω) + Qplus A ω (b / ω) = 0 ∧
      -μ / 2 + Cm + Qminus A ω (b / ω) = 0 ∧
      -μ / 2 + Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) + Qminus A ω (a / ω) = 0) ∧
    (μ ≤ A * Real.cos a ∧ A * Real.cos b ≤ μ) ∧
    (Cp < 0 ∧ 0 < Cm ∧ 0 < μ) := by
  rcases hOrb with ⟨hω, hab, hba, hx_per, hxa, hxb, hx_pos, hx_neg, hx_pieceP, hx_pieceN⟩
  have hta_lt_tb : a / ω < b / ω := div_lt_div_of_pos_right hab hω
  have htb_lt_ta2 : b / ω < a / ω + 2 * Real.pi / ω := by
    rw [← add_div]; exact div_lt_div_of_pos_right hba hω
  have hper_ode := ODE.isNonautPeriodicODESol_iff.mp hx_per
  have hx_end : x (a / ω + 2 * Real.pi / ω) = 0 := by
    rw [hper_ode.1 (a / ω), hxa]
  have hcompat : piecePos μ A ω a Cp (a / ω) = 0 ∧
      piecePos μ A ω a Cp (b / ω) = 0 ∧
      pieceNeg μ A ω b Cm (b / ω) = 0 ∧
      pieceNeg μ A ω b Cm (a / ω + 2 * Real.pi / ω) = 0 :=
    ⟨(hx_pieceP (a / ω) ⟨le_rfl, hta_lt_tb.le⟩).symm.trans hxa,
     (hx_pieceP (b / ω) ⟨hta_lt_tb.le, le_rfl⟩).symm.trans hxb,
     (hx_pieceN (b / ω) ⟨le_rfl, htb_lt_ta2.le⟩).symm.trans hxb,
     (hx_pieceN (a / ω + 2 * Real.pi / ω) ⟨htb_lt_ta2.le, le_rfl⟩).symm.trans hx_end⟩
  have halg := (compatibility_iff_algebraic_system (μ := μ) (A := A) hω.ne'
    (a := a) (b := b) (Cp := Cp) (Cm := Cm)).mp hcompat
  have hda : deriv x (a / ω) = -μ + A * Real.cos a := by
    rw [(hper_ode.2 (a / ω)).deriv, nonSmoothVF_apply, hxa, abs_zero, mul_zero, zero_sub,
      oscForcing_apply, mul_div_cancel₀ _ hω.ne']
  have hdb : deriv x (b / ω) = -μ + A * Real.cos b := by
    rw [(hper_ode.2 (b / ω)).deriv, nonSmoothVF_apply, hxb, abs_zero, mul_zero, zero_sub,
      oscForcing_apply, mul_div_cancel₀ _ hω.ne']
  have hslopes : μ ≤ A * Real.cos a ∧ A * Real.cos b ≤ μ := by
    have h1 := deriv_nonneg_at_right_pos hta_lt_tb hxa hx_pos (hper_ode.2 (a / ω)).differentiableAt
    have h2 := deriv_nonpos_at_left_pos hta_lt_tb hxb hx_pos (hper_ode.2 (b / ω)).differentiableAt
    rw [hda] at h1; rw [hdb] at h2
    exact ⟨by linarith, by linarith⟩
  have hCp_neg : Cp < 0 := by
    let g : ℝ → ℝ := fun t ↦ (x t - (μ / 2 + Qplus A ω t)) * Real.exp (-2 * t)
    have hg_d : ∀ t : ℝ,
        HasDerivAt g (2 * (|x t| - x t) * Real.exp (-2 * t)) t := fun t ↦ by
      have hx_d : HasDerivAt x (2 * |x t| - μ + oscForcing A ω t) t := by
        simpa only [nonSmoothVF_apply] using hper_ode.2 t
      have hsub : HasDerivAt (fun s ↦ x s - (μ / 2 + Qplus A ω s))
          ((2 * |x t| - μ + oscForcing A ω t) -
            (2 * Qplus A ω t + oscForcing A ω t)) t :=
        (hx_d.sub ((hasDerivAt_Qplus A ω t).const_add (μ / 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      refine ((hsub.mul (hasDerivAt_mul_exp (-2) t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun t ↦ (hg_d t).continuousAt
    have hg_mono : StrictMonoOn g (Icc (b / ω) (a / ω + 2 * Real.pi / ω)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn fun t ht ↦ by
        rw [(hg_d t).deriv, interior_Icc] at *
        have hxt : x t < 0 := hx_neg t (by simpa [interior_Icc] using ht)
        rw [abs_of_neg hxt]
        exact mul_pos (by linarith) (Real.exp_pos _)
    have hlt := hg_mono ⟨le_rfl, htb_lt_ta2.le⟩ ⟨htb_lt_ta2.le, le_rfl⟩ htb_lt_ta2
    have hgb : g (b / ω) = Cp * Real.exp (-2 * (a / ω)) := by
      dsimp only [g]
      rw [hx_pieceP (b / ω) ⟨hta_lt_tb.le, le_rfl⟩, piecePos_apply]
      rw [show μ / 2 + Cp * Real.exp (2 * (b / ω - a / ω)) + Qplus A ω (b / ω) -
            (μ / 2 + Qplus A ω (b / ω)) = Cp * Real.exp (2 * (b / ω - a / ω)) by ring,
        mul_assoc, ← Real.exp_add, show 2 * (b / ω - a / ω) + -2 * (b / ω) = -2 * (a / ω) by ring]
    have hga : g (a / ω + 2 * Real.pi / ω) =
        Cp * Real.exp (-2 * (a / ω)) * Real.exp (-4 * Real.pi / ω) := by
      dsimp only [g]
      rw [hx_end, periodic_Qplus A hω.ne' (a / ω)]
      have h0 : 0 - (μ / 2 + Qplus A ω (a / ω)) = Cp := by linarith [halg.1]
      rw [h0, mul_assoc, ← Real.exp_add,
        show -2 * (a / ω + 2 * Real.pi / ω) = -2 * (a / ω) + -4 * Real.pi / ω by ring,
        Real.exp_add, ← mul_assoc]
    rw [hgb, hga] at hlt
    have hexp1 : Real.exp (-4 * Real.pi / ω) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hω)
    have hpos_e : 0 < Real.exp (-2 * (a / ω)) := Real.exp_pos _
    by_contra! hCp_nn
    have hle : Cp * Real.exp (-2 * (a / ω)) * Real.exp (-4 * Real.pi / ω) ≤
        Cp * Real.exp (-2 * (a / ω)) :=
      mul_le_of_le_one_right (mul_nonneg hCp_nn hpos_e.le) hexp1.le
    linarith
  have hCm_pos : 0 < Cm := by
    let g : ℝ → ℝ := fun t ↦ (x t - (-μ / 2 + Qminus A ω t)) * Real.exp (2 * t)
    have hg_d : ∀ t : ℝ,
        HasDerivAt g (2 * (|x t| + x t) * Real.exp (2 * t)) t := fun t ↦ by
      have hx_d : HasDerivAt x (2 * |x t| - μ + oscForcing A ω t) t := by
        simpa only [nonSmoothVF_apply] using hper_ode.2 t
      have hsub : HasDerivAt (fun s ↦ x s - (-μ / 2 + Qminus A ω s))
          ((2 * |x t| - μ + oscForcing A ω t) -
            (-2 * Qminus A ω t + oscForcing A ω t)) t :=
        (hx_d.sub ((hasDerivAt_Qminus A ω t).const_add (-μ / 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      refine ((hsub.mul (hasDerivAt_mul_exp 2 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun t ↦ (hg_d t).continuousAt
    have hg_mono : StrictMonoOn g (Icc (a / ω) (b / ω)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn fun t ht ↦ by
        rw [(hg_d t).deriv]
        have hxt : 0 < x t := hx_pos t (by simpa [interior_Icc] using ht)
        rw [abs_of_pos hxt]
        exact mul_pos (by linarith) (Real.exp_pos _)
    have hlt := hg_mono ⟨le_rfl, hta_lt_tb.le⟩ ⟨hta_lt_tb.le, le_rfl⟩ hta_lt_tb
    have hga : g (a / ω) = Cm * Real.exp (2 * (b / ω)) * Real.exp (-4 * Real.pi / ω) := by
      dsimp only [g]
      have h0 : 0 - (-μ / 2 + Qminus A ω (a / ω)) =
          Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) := by
        linarith [halg.2.2.2]
      rw [hxa, h0, mul_assoc, ← Real.exp_add,
        show -2 * (2 * Real.pi + a - b) / ω + 2 * (a / ω) =
          2 * (b / ω) + -4 * Real.pi / ω by field_simp [hω.ne']; ring,
        Real.exp_add, ← mul_assoc]
    have hgb : g (b / ω) = Cm * Real.exp (2 * (b / ω)) := by
      dsimp only [g]
      rw [hx_pieceN (b / ω) ⟨le_rfl, htb_lt_ta2.le⟩, pieceNeg_apply]
      have h0 : -μ / 2 + Cm * Real.exp (-2 * (b / ω - b / ω)) + Qminus A ω (b / ω) -
          (-μ / 2 + Qminus A ω (b / ω)) = Cm := by
        rw [sub_self, mul_zero, Real.exp_zero, mul_one]; ring
      rw [h0]
    rw [hga, hgb] at hlt
    have hexp1 : Real.exp (-4 * Real.pi / ω) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hω)
    have hpos_e : 0 < Real.exp (2 * (b / ω)) := Real.exp_pos _
    by_contra! hCm_np
    have hle : Cm * Real.exp (2 * (b / ω)) ≤
        Cm * Real.exp (2 * (b / ω)) * Real.exp (-4 * Real.pi / ω) := by
      rw [← neg_le_neg_iff, ← neg_mul, ← neg_mul]
      exact mul_le_of_le_one_right (mul_nonneg (neg_nonneg.mpr hCm_np) hpos_e.le) hexp1.le
    linarith
  have hμ_pos : 0 < μ := by
    let T : ℝ := 2 * Real.pi / ω
    have hT_pos : 0 < T := div_pos (by positivity) hω
    have hcont_abs : Continuous (fun t ↦ 2 * |x t|) := continuous_const.mul hx_per.continuous.abs
    have hcont_sub : Continuous (fun t ↦ 2 * |x t| - μ) := hcont_abs.sub continuous_const
    have hcont_cos : Continuous (fun t ↦ A * Real.cos (ω * t)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a / ω) (b := a / ω + T)
      (f := x) (f' := fun t ↦ 2 * |x t| - μ + A * Real.cos (ω * t))
      (fun t _ ↦ by
        simpa only [nonSmoothVF_apply, oscForcing_apply] using hper_ode.2 t)
      ((hcont_sub.add hcont_cos).intervalIntegrable (a / ω) (a / ω + T))
    have hcos_int : (∫ t in a / ω..a / ω + T, A * Real.cos (ω * t)) = 0 := by
      have hftc_c := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a / ω) (b := a / ω + T)
        (f := fun t ↦ (A / ω) * Real.sin (ω * t)) (f' := fun t ↦ A * Real.cos (ω * t))
        (fun t _ ↦ ((hasDerivAt_mul_sin ω t).const_mul (A / ω)).congr_deriv
          (by field_simp [hω.ne']))
        (hcont_cos.intervalIntegrable (a / ω) (a / ω + T))
      rw [hftc_c, show ω * (a / ω + T) = ω * (a / ω) + 2 * Real.pi by
        dsimp only [T]; field_simp [hω.ne'], Real.sin_add_two_pi, sub_self]
    have hper_end : x (a / ω + T) - x (a / ω) = 0 := by
      dsimp only [T]; rw [hper_ode.1 (a / ω), sub_self]
    have hsplit : (∫ t in a / ω..a / ω + T, 2 * |x t| - μ + A * Real.cos (ω * t)) =
        (∫ t in a / ω..a / ω + T, 2 * |x t| - μ) +
          (∫ t in a / ω..a / ω + T, A * Real.cos (ω * t)) :=
      intervalIntegral.integral_add
        (hcont_sub.intervalIntegrable (a / ω) (a / ω + T))
        (hcont_cos.intervalIntegrable (a / ω) (a / ω + T))
    have hsplit2 : (∫ t in a / ω..a / ω + T, 2 * |x t| - μ) =
        (∫ t in a / ω..a / ω + T, 2 * |x t|) - ∫ _ in a / ω..a / ω + T, μ :=
      intervalIntegral.integral_sub
        (hcont_abs.intervalIntegrable (a / ω) (a / ω + T))
        (continuous_const.intervalIntegrable (a / ω) (a / ω + T))
    rw [hper_end, hsplit, hcos_int, add_zero, hsplit2, intervalIntegral.integral_const,
      add_sub_cancel_left, smul_eq_mul, intervalIntegral.integral_const_mul] at hftc
    have hmid_mem : (a / ω + b / ω) / 2 ∈ Ioo (a / ω) (b / ω) :=
      ⟨by linarith, by linarith⟩
    have hmid_Ioc : (a / ω + b / ω) / 2 ∈ Ioc (a / ω) (a / ω + T) :=
      ⟨by linarith [hmid_mem.1], by linarith [hmid_mem.2, htb_lt_ta2]⟩
    have hint_pos : 0 < ∫ t in a / ω..a / ω + T, |x t| :=
      intervalIntegral.integral_pos (by linarith)
        hx_per.continuous.abs.continuousOn (fun t _ ↦ abs_nonneg _)
        ⟨(a / ω + b / ω) / 2, Ioc_subset_Icc_self hmid_Ioc,
          abs_pos.mpr (hx_pos _ hmid_mem).ne'⟩
    have hmuT : μ * T = 2 * ∫ t in a / ω..a / ω + T, |x t| := by linarith
    exact pos_of_mul_pos_left (hmuT ▸ mul_pos two_pos hint_pos) hT_pos.le
  exact ⟨hcompat, halg, hslopes, hCp_neg, hCm_pos, hμ_pos⟩

/-- For `0 < A`, every `IsPhysicalSignChangingOrbit` has parameter `μ` strictly below grazing and
at or above the cyclic fold: `cyclicFoldMu A ω ≤ μ ∧ μ < grazingMu A ω`. -/
theorem cyclicFoldMu_le_and_lt_grazingMu_of_isPhysicalSignChangingOrbit
    {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ} (hA : 0 < A)
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    cyclicFoldMu A ω ≤ μ ∧ μ < grazingMu A ω := by
  have hω := hOrb.1
  have hab := hOrb.2.1
  have hba := hOrb.2.2.1
  have hx_per := hOrb.2.2.2.1
  have hx_pos := hOrb.2.2.2.2.2.2.1
  have hx_neg := hOrb.2.2.2.2.2.2.2.1
  have hcf_le : cyclicFoldMu A ω ≤ μ := by
    rw [cyclicFoldMu_def]
    refine csInf_le ⟨-|A|, fun ν ⟨_, hν⟩ ↦ ?_⟩ ⟨x, hx_per⟩
    by_contra! hlt
    exact not_periodic_of_lt_neg_abs hω.ne' hlt hν
  refine ⟨hcf_le, ?_⟩
  by_contra! hge
  have hgt : cyclicFoldMu A ω < μ := (cyclicFoldMu_lt_grazingMu hA hω.ne').trans_le hge
  obtain ⟨z_s, hz_s_neg, _, _, huniq, _, _, _⟩ :=
    exists_stable_periodic_orbit_of_gt_cyclicFoldMu hA hω hgt
  have hneg_per := isNonautPeriodicODESol_negPeriodicOrbit hA hω.ne' hge
  have hneg_eq : ∀ t : ℝ, negPeriodicOrbit μ A ω t =
      nonSmoothSol μ 0 A ω (negPeriodicOrbit μ A ω 0) t := fun t ↦
    eq_nonSmoothSol_of_hasDerivAt rfl (fun s ↦ by
      rw [driftParam_def]; simpa only [zero_mul, sub_zero] using
        (ODE.isNonautPeriodicODESol_iff.mp hneg_per).2 s) t
  have hneg_fix : poincareMap μ A ω (negPeriodicOrbit μ A ω 0) =
      negPeriodicOrbit μ A ω 0 := by
    rw [poincareMap_apply, ← hneg_eq]
    simpa only [zero_add] using periodic_negPeriodicOrbit μ A hω.ne' 0
  have hz_eq_neg : negPeriodicOrbit μ A ω 0 = z_s :=
    (huniq _ hneg_fix).elim id fun h2 ↦
      absurd (negPeriodicOrbit_nonpos hA ω hge 0) (by linarith [neg_pos.mpr hz_s_neg])
  have hx_sol : ∀ t : ℝ, x t = nonSmoothSol μ 0 A ω (x 0) t := fun t ↦
    eq_nonSmoothSol_of_hasDerivAt rfl (fun s ↦ by
      rw [driftParam_def]; simpa only [zero_mul, sub_zero] using
        (ODE.isNonautPeriodicODESol_iff.mp hx_per).2 s) t
  have hx_fix : poincareMap μ A ω (x 0) = x 0 := by
    rw [poincareMap_apply, ← hx_sol]
    simpa only [zero_add] using (ODE.isNonautPeriodicODESol_iff.mp hx_per).1 0
  have ht_pos : (a / ω + b / ω) / 2 ∈ Ioo (a / ω) (b / ω) :=
    ⟨by linarith [div_lt_div_of_pos_right hab hω], by linarith [div_lt_div_of_pos_right hab hω]⟩
  have htb_lt_ta2 : b / ω < a / ω + 2 * Real.pi / ω := by
    rw [← add_div]; exact div_lt_div_of_pos_right hba hω
  have ht_neg : (b / ω + (a / ω + 2 * Real.pi / ω)) / 2 ∈
      Ioo (b / ω) (a / ω + 2 * Real.pi / ω) :=
    ⟨by linarith, by linarith⟩
  rcases huniq (x 0) hx_fix with hx0 | hx0
  · have hxe : x = negPeriodicOrbit μ A ω :=
      funext fun t ↦ by rw [hx_sol t, hx0, ← hz_eq_neg, ← hneg_eq t]
    have hp := hx_pos _ ht_pos
    rw [hxe] at hp
    linarith [negPeriodicOrbit_nonpos hA ω hge ((a / ω + b / ω) / 2)]
  · let y : ℝ → ℝ := fun t ↦ -negPeriodicOrbit μ A ω (2 * Real.pi / ω - t)
    have hy_d : ∀ t : ℝ,
        HasDerivAt y (nonSmoothVF (driftParam μ 0) (oscForcing A ω) t (y t)) t := fun t ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi / ω - s) (-1) t :=
        ((hasDerivAt_const t (2 * Real.pi / ω)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have hd := (hasDerivAt_negPeriodicOrbit μ A ω (2 * Real.pi / ω - t)).comp t hm
      refine (hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hy_nn : 0 ≤ y t :=
        neg_nonneg.mpr (negPeriodicOrbit_nonpos hA ω hge (2 * Real.pi / ω - t))
      have hcos : oscForcing A ω (2 * Real.pi / ω - t) = oscForcing A ω t := by
        simp only [oscForcing_apply]
        rw [show ω * (2 * Real.pi / ω - t) = 2 * Real.pi - ω * t by field_simp [hω.ne'],
          Real.cos_two_pi_sub]
      simp only [nonSmoothVF_apply, driftParam_apply, zero_mul, sub_zero, y, abs_of_nonneg hy_nn]
      linarith [hcos]
    have hy0 : y 0 = -z_s := by
      dsimp only [y]; rw [sub_zero, ← hz_eq_neg]
      simpa only [zero_add] using congrArg Neg.neg (periodic_negPeriodicOrbit μ A hω.ne' 0)
    have hxy : x = y := funext fun t ↦ by
      rw [hx_sol t, hx0, ← hy0, eq_nonSmoothSol_of_hasDerivAt rfl hy_d t]
    have hn := hx_neg _ ht_neg
    rw [hxy] at hn
    have hy_nn : 0 ≤ y ((b / ω + (a / ω + 2 * Real.pi / ω)) / 2) :=
      neg_nonneg.mpr (negPeriodicOrbit_nonpos hA ω hge _)
    linarith

/-- Explicit symmetric `IsPhysicalSignChangingOrbit` at `μ = cyclicFoldMu A ω` with
`a = 0`, `b = π`, `Cp = 2 A / (4 + ω²) - μ / 2`, and `Cm = μ / 2 + 2 A / (4 + ω²)`
(`final1D.tex`, `\label{7}`–`\label{10}`). -/
theorem isPhysicalSignChangingOrbit_symmetric_at_cf {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    let μ := cyclicFoldMu A ω
    let Cp := 2 * A / (4 + ω ^ 2) - μ / 2
    let Cm := μ / 2 + 2 * A / (4 + ω ^ 2)
    IsPhysicalSignChangingOrbit μ A ω 0 Real.pi Cp Cm (nonSmoothSol μ 0 A ω 0) := by
  intro μ Cp Cm
  have hμ : μ = (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω) :=
    cyclicFoldMu_eq hA hω
  have hsym := symmetric_periodic_sol_at_cf hA hω
  have hsys := symmetric_algebraic_system_sol (A := A) hω
  rw [← hμ] at hsym hsys
  change _ at hsym hsys
  rcases hsym with ⟨hsolT, hx_per, hx_pos, hx_neg⟩
  rcases hsys with ⟨hp0, hppi, hnpi, hn2pi⟩
  have hpos_piece : ∀ t ∈ Icc 0 (Real.pi / ω),
      nonSmoothSol μ 0 A ω 0 t = piecePos μ A ω 0 Cp t := by
    intro t ht
    have heq := eqOn_nonSmoothSol_of_hasDerivWithinAt (μ₀ := μ) (ε := 0) (A := A) (ω := ω)
      (x₀ := 0) (T := Real.pi / ω) (div_pos Real.pi_pos hω).le
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_piecePos μ A ω 0 Cp s).continuousAt).continuousOn hp0
      (fun s hs ↦ by
        have hsol := isNonautODESolOn_piecePos (μ := μ) (A := A) (ω := ω) (a := 0) (Cp := Cp)
          (S := Icc 0 (Real.pi / ω)) (fun r hr ↦ by
            rcases hr.1.eq_or_lt with rfl | hr0
            · exact hp0.ge
            · rcases hr.2.eq_or_lt with rfl | hrpi
              · exact hppi.ge
              · have hpos := (symmetric_piecePos_pos hA hω r ⟨hr0, hrpi⟩).le
                rw [← hμ] at hpos
                exact hpos) s hs
        simpa only [nonSmoothVF_apply, driftParam_apply, zero_mul, sub_zero] using hsol)
    rw [heq ht]
  have hneg_piece : ∀ t ∈ Icc (Real.pi / ω) (2 * Real.pi / ω),
      nonSmoothSol μ 0 A ω 0 t = pieceNeg μ A ω Real.pi Cm t := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦
      (nonSmoothSol μ 0 A ω 0 s - pieceNeg μ A ω Real.pi Cm s) * Real.exp (2 * s)
    have hg_d : ∀ s ∈ Ioo (Real.pi / ω) (2 * Real.pi / ω), HasDerivAt g 0 s := fun s hs ↦ by
      have hx_d : HasDerivAt (nonSmoothSol μ 0 A ω 0)
          (-2 * nonSmoothSol μ 0 A ω 0 s - μ + oscForcing A ω s) s := by
        refine (hasDerivAt_nonSmoothSol_constMu μ A ω 0 s).congr_deriv ?_
        rw [nonSmoothVF_apply, abs_of_neg (hx_neg s hs)]; ring
      exact ((hx_d.sub (hasDerivAt_pieceNeg μ A ω Real.pi Cm s)).mul
        (hasDerivAt_mul_exp 2 s)).congr_deriv (by simp only [Pi.sub_apply]; ring)
    have hg_cont : ContinuousOn g (Icc (Real.pi / ω) (2 * Real.pi / ω)) :=
      (((continuous_nonSmoothSol μ 0 A ω 0).sub
        (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_pieceNeg μ A ω Real.pi Cm s).continuousAt)).mul
        (by fun_prop)).continuousOn
    have hg_const : g t = g (Real.pi / ω) := by
      rcases ht.1.eq_or_lt with hEq | hlt
      · rw [hEq]
      · by_contra hne
        obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope g hlt
          (hg_cont.mono (Icc_subset_Icc_right ht.2))
          (fun s hs ↦ (hg_d s (Ioo_subset_Ioo (le_refl _) ht.2 hs)).differentiableAt
            |>.differentiableWithinAt)
        rw [(hg_d c (Ioo_subset_Ioo (le_refl _) ht.2 hc)).deriv,
          eq_comm, div_eq_zero_iff] at hmvc
        rcases hmvc with hnum | hden
        · exact hne (sub_eq_zero.mp hnum)
        · linarith
    have hpi_sol : nonSmoothSol μ 0 A ω 0 (Real.pi / ω) = 0 := by
      rw [hpos_piece (Real.pi / ω) ⟨(div_pos Real.pi_pos hω).le, le_rfl⟩, hppi]
    have hgpi : g (Real.pi / ω) = 0 := by dsimp only [g]; rw [hpi_sol, hnpi]; ring
    rw [hgpi] at hg_const
    linarith [(mul_eq_zero.mp hg_const).resolve_right (Real.exp_ne_zero _)]
  rw [isPhysicalSignChangingOrbit_iff]
  refine ⟨hω, Real.pi_pos, by linarith [Real.pi_pos], hx_per, by simp,
    by rw [hpos_piece (Real.pi / ω) ⟨(div_pos Real.pi_pos hω).le, le_rfl⟩, hppi],
    fun t ht ↦ hx_pos t (by simpa [zero_div] using ht),
    fun t ht ↦ hx_neg t (by simpa [zero_div, zero_add] using ht),
    fun t ht ↦ hpos_piece t (by simpa [zero_div] using ht),
    fun t ht ↦ hneg_piece t (by simpa [zero_div, zero_add] using ht)⟩

private lemma exists_first_upcrossing_Ico {x : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hx_cont : ContinuousOn x (Icc t₀ t₁)) (hx0 : x t₀ < 0) (hx1 : 0 ≤ x t₁) :
    ∃ a ∈ Ioc t₀ t₁, x a = 0 ∧ ∀ t ∈ Ico t₀ a, x t < 0 := by
  let S : Set ℝ := {t ∈ Icc t₀ t₁ | 0 ≤ x t}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ht.le, le_rfl⟩, hx1⟩
  have hS_closed : IsClosed S := hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ htS ↦ htS.1
  let a : ℝ := sInf S
  have ha_mem : a ∈ S := hS_compact.sInf_mem hS_ne
  have ha_gt : t₀ < a := lt_of_le_of_ne ha_mem.1.1 fun h ↦ by linarith [ha_mem.2, h ▸ hx0]
  have hlt_a : ∀ t ∈ Ico t₀ a, x t < 0 := fun t ht_mem ↦ by
    by_contra! hge
    have htS : t ∈ S := ⟨⟨ht_mem.1, ht_mem.2.le.trans ha_mem.1.2⟩, hge⟩
    exact ht_mem.2.not_ge (csInf_le (isCompact_Icc.bddBelow.mono fun _ hs ↦ hs.1) htS)
  have hxa : x a = 0 := by
    refine le_antisymm ?_ ha_mem.2
    by_contra! hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hx_cont a ha_mem.1) (x a / 2) (by linarith)
    let s : ℝ := max t₀ (a - δ / 2)
    have hs_lt : s < a := max_lt ha_gt (by linarith)
    have hs_mem : s ∈ Icc t₀ t₁ := ⟨le_max_left _ _, hs_lt.le.trans ha_mem.1.2⟩
    have hdist : dist s a < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right t₀ (a - δ / 2)]
    have hxs_pos : 0 < x s := by
      have habs := abs_lt.mp (hball hs_mem hdist)
      linarith [habs.1]
    linarith [hlt_a s ⟨le_max_left _ _, hs_lt⟩]
  exact ⟨a, ⟨ha_gt, ha_mem.1.2⟩, hxa, hlt_a⟩

private lemma exists_first_downcrossing_Ioo {x : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hx_cont : ContinuousOn x (Icc t₀ t₁)) (hx0 : 0 < x t₀) (hx1 : x t₁ < 0) :
    ∃ b ∈ Ioo t₀ t₁, x b = 0 ∧ ∀ t ∈ Ico t₀ b, 0 < x t := by
  obtain ⟨b, hb_Ioc, hxb, hlt_b⟩ := exists_first_upcrossing_Ico (x := fun t ↦ -x t) ht
    hx_cont.neg (by linarith) (by linarith)
  have hb_lt : b < t₁ := lt_of_le_of_ne hb_Ioc.2 fun h ↦ by linarith [h ▸ hxb]
  exact ⟨b, ⟨hb_Ioc.1, hb_lt⟩, by linarith, fun t ht_mem ↦ by linarith [hlt_b t ht_mem]⟩

private lemma deriv_nonneg_of_neg_left {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hf1 : f t₁ = 0) (hf_neg : ∀ s ∈ Ico t₀ t₁, f s < 0) (hd : DifferentiableAt ℝ f t₁) :
    0 ≤ deriv f t₁ := by
  by_contra! hneg
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsWithin_mono (s := Iio t₁) t₁ fun _ hs ↦ ne_of_lt (mem_Iio.mp hs))
  obtain ⟨s, hs_slope, hs_mem⟩ :=
    ((hslope.eventually (gt_mem_nhds hneg)).and (Ico_mem_nhdsLT ht)).frequently.exists
  rw [slope_def_field, hf1, sub_zero] at hs_slope
  have hnum := hf_neg s hs_mem
  have hden : s - t₁ < 0 := sub_neg.mpr hs_mem.2
  linarith [div_pos_of_neg_of_neg hnum hden]

private lemma eq_piecePos_on_Icc {μ A ω a b : ℝ} {x : ℝ → ℝ} (_hω : 0 < ω) (_hab : a < b)
    (hx_ode : ∀ t : ℝ,
      HasDerivAt x (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (x t)) t)
    (hxa : x (a / ω) = 0) (hx_pos : ∀ t ∈ Ioo (a / ω) (b / ω), 0 < x t) :
    let Cp := -μ / 2 - Qplus A ω (a / ω)
    ∀ t ∈ Icc (a / ω) (b / ω), x t = piecePos μ A ω a Cp t := by
  intro Cp t ht
  let g : ℝ → ℝ := fun s ↦ (x s - piecePos μ A ω a Cp s) * Real.exp (-2 * s)
  have hg_d : ∀ s ∈ Ioo (a / ω) (b / ω), HasDerivAt g 0 s := fun s hs ↦ by
    have hx_d : HasDerivAt x (2 * x s - μ + oscForcing A ω s) s := by
      refine (hx_ode s).congr_deriv ?_
      rw [nonSmoothVF_apply, abs_of_pos (hx_pos s hs)]
    exact ((hx_d.sub (hasDerivAt_piecePos μ A ω a Cp s)).mul
      (hasDerivAt_mul_exp (-2) s)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hg_cont : Continuous g :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hx_ode s).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_piecePos μ A ω a Cp s).continuousAt)
      |>.mul (by fun_prop)
  have hg_const : g t = g (a / ω) := by
    rcases ht.1.eq_or_lt with hEq | hlt
    · rw [hEq]
    · by_contra hne
      obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope g hlt
        (hg_cont.continuousOn.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hg_d s (Ioo_subset_Ioo (le_refl _) ht.2 hs)).differentiableAt
          |>.differentiableWithinAt)
      rw [(hg_d c (Ioo_subset_Ioo (le_refl _) ht.2 hc)).deriv, eq_comm, div_eq_zero_iff] at hmvc
      rcases hmvc with hnum | hden
      · exact hne (sub_eq_zero.mp hnum)
      · linarith
  have hga : g (a / ω) = 0 := by
    dsimp only [g, Cp]
    simp only [hxa, piecePos_apply, sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  rw [hga] at hg_const
  linarith [(mul_eq_zero.mp hg_const).resolve_right (Real.exp_ne_zero _)]

private lemma eq_pieceNeg_on_Icc {μ A ω a b : ℝ} {x : ℝ → ℝ} (_hω : 0 < ω)
    (_hba : b < a + 2 * Real.pi)
    (hx_ode : ∀ t : ℝ,
      HasDerivAt x (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) t (x t)) t)
    (hxb : x (b / ω) = 0)
    (hx_neg : ∀ t ∈ Ioo (b / ω) (a / ω + 2 * Real.pi / ω), x t < 0) :
    let Cm := μ / 2 - Qminus A ω (b / ω)
    ∀ t ∈ Icc (b / ω) (a / ω + 2 * Real.pi / ω), x t = pieceNeg μ A ω b Cm t := by
  intro Cm t ht
  let g : ℝ → ℝ := fun s ↦ (x s - pieceNeg μ A ω b Cm s) * Real.exp (2 * s)
  have hg_d : ∀ s ∈ Ioo (b / ω) (a / ω + 2 * Real.pi / ω), HasDerivAt g 0 s := fun s hs ↦ by
    have hx_d : HasDerivAt x (-2 * x s - μ + oscForcing A ω s) s := by
      refine (hx_ode s).congr_deriv ?_
      rw [nonSmoothVF_apply, abs_of_neg (hx_neg s hs)]; ring
    exact ((hx_d.sub (hasDerivAt_pieceNeg μ A ω b Cm s)).mul
      (hasDerivAt_mul_exp 2 s)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hg_cont : Continuous g :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hx_ode s).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_pieceNeg μ A ω b Cm s).continuousAt)
      |>.mul (by fun_prop)
  have hg_const : g t = g (b / ω) := by
    rcases ht.1.eq_or_lt with hEq | hlt
    · rw [hEq]
    · by_contra hne
      obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope g hlt
        (hg_cont.continuousOn.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hg_d s (Ioo_subset_Ioo (le_refl _) ht.2 hs)).differentiableAt
          |>.differentiableWithinAt)
      rw [(hg_d c (Ioo_subset_Ioo (le_refl _) ht.2 hc)).deriv, eq_comm, div_eq_zero_iff] at hmvc
      rcases hmvc with hnum | hden
      · exact hne (sub_eq_zero.mp hnum)
      · linarith
  have hgb : g (b / ω) = 0 := by
    dsimp only [g, Cm]
    simp only [hxb, pieceNeg_apply, sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  rw [hgb] at hg_const
  linarith [(mul_eq_zero.mp hg_const).resolve_right (Real.exp_ne_zero _)]

/-- Existence of a physical sign-changing periodic orbit (`0 ≤ a < b ≤ π`, with strict
`0 < a` and `b < π` when `cyclicFoldMu A ω < μ`) for every `0 < A`, `0 < ω`, and
`μ ∈ Ico (cyclicFoldMu A ω) (grazingMu A ω)` (`final1D.tex`, Section 3.2). -/
theorem exists_physicalSignChangingOrbit_of_mem_Ico {A ω μ : ℝ} (hA : 0 < A) (hω : 0 < ω)
    (hμ : μ ∈ Ico (cyclicFoldMu A ω) (grazingMu A ω)) :
    ∃ a b Cp Cm : ℝ, ∃ x : ℝ → ℝ,
      0 ≤ a ∧ a < b ∧ b ≤ Real.pi ∧
      (cyclicFoldMu A ω < μ → 0 < a ∧ b < Real.pi) ∧
      IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x := by
  rcases hμ.1.eq_or_lt with rfl | hgt
  · refine ⟨0, Real.pi, 2 * A / (4 + ω ^ 2) - cyclicFoldMu A ω / 2,
      cyclicFoldMu A ω / 2 + 2 * A / (4 + ω ^ 2), nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0,
      le_rfl, Real.pi_pos, le_rfl, fun h ↦ absurd h (lt_irrefl _),
      isPhysicalSignChangingOrbit_symmetric_at_cf hA hω⟩
  · obtain ⟨z_s, hz_s_neg, hz_fix, _, _, _, _, _⟩ :=
      exists_stable_periodic_orbit_of_gt_cyclicFoldMu hA hω hgt
    let x_s := nonSmoothSol μ 0 A ω z_s
    let x_cf := nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0
    have hx_per : ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x_s :=
      isNonautPeriodicODESol_of_poincareMap_fixed hω.ne' hz_fix
    have hx_ode := (ODE.isNonautPeriodicODESol_iff.mp hx_per).2
    have hT_pos : 0 < 2 * Real.pi / ω := div_pos (by positivity) hω
    have hT2_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω
    have hxs_lt_cf : ∀ t ∈ Icc 0 (2 * Real.pi / ω), x_s t < x_cf t := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa only [x_s, x_cf, nonSmoothSol_zero_time] using hz_s_neg
      · exact ODE.ode_comparison_lt_of_le_of_strict (a := 0) (b := t) (K := 2)
          (F := nonSmoothVF (fun _ ↦ cyclicFoldMu A ω) (oscForcing A ω)) (by norm_num)
          (continuous_nonSmoothSol μ 0 A ω z_s).continuousOn
          (continuous_nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0).continuousOn
          (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω z_s s)
          (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu (cyclicFoldMu A ω) A ω 0 s)
          (fun s _ y₁ y₂ ↦ by
            simpa only [Real.norm_eq_abs] using
              norm_nonSmoothVF_sub_le (fun _ ↦ cyclicFoldMu A ω) (oscForcing A ω) s y₁ y₂)
          (fun s _ ↦ by simp only [nonSmoothVF_apply]; linarith) (fun _ _ ↦ le_rfl)
          (by simpa only [nonSmoothSol_zero_time] using hz_s_neg.le) t ⟨ht_pos, le_rfl⟩
    have hcf_sym := symmetric_periodic_sol_at_cf hA hω
    rw [← cyclicFoldMu_eq hA hω] at hcf_sym
    have hxs_neg_pi : ∀ t ∈ Icc (Real.pi / ω) (2 * Real.pi / ω), x_s t < 0 := fun t ht ↦ by
      have hlt := hxs_lt_cf t ⟨hT2_pos.le.trans ht.1, ht.2⟩
      rcases ht.1.eq_or_lt with rfl | ht1
      · have hpi0 : x_cf (Real.pi / ω) = 0 :=
          (isPhysicalSignChangingOrbit_symmetric_at_cf hA hω).2.2.2.2.2.1
        linarith
      · rcases ht.2.eq_or_lt with hEq | ht2
        · rw [hEq] at hlt
          have hT0 : x_cf (2 * Real.pi / ω) = 0 := hcf_sym.1
          dsimp only [x_cf] at hlt hT0
          rw [hEq]
          linarith
        · linarith [hcf_sym.2.2.2 t ⟨ht1, ht2⟩]
    have hxs_pos_ex : ∃ t₁ ∈ Ioo 0 (Real.pi / ω), 0 < x_s t₁ := by
      obtain ⟨t_raw, ht_raw⟩ := (periodic_orbit_sign_changing hA hω.ne' hgt.le hμ.2 hx_per).1
      let k : ℤ := ⌊t_raw / (2 * Real.pi / ω)⌋
      let t₁ : ℝ := t_raw - (k : ℝ) * (2 * Real.pi / ω)
      have ht₁_Ico : t₁ ∈ Ico 0 (2 * Real.pi / ω) := by
        have hfl := mul_le_mul_of_nonneg_right
          (Int.floor_le (t_raw / (2 * Real.pi / ω))) hT_pos.le
        have hlt := mul_lt_mul_of_pos_right
          (Int.lt_floor_add_one (t_raw / (2 * Real.pi / ω))) hT_pos
        rw [div_mul_cancel₀ t_raw hT_pos.ne'] at hfl hlt
        dsimp only [t₁, k]
        exact ⟨by linarith, by linarith⟩
      have hper_t : x_s t₁ = x_s t_raw := by
        dsimp only [t₁]
        simpa only [zsmul_eq_mul] using
          ((ODE.isNonautPeriodicODESol_iff.mp hx_per).1.sub_zsmul_eq (x := t_raw) k)
      have ht₁_pos : 0 < x_s t₁ := hper_t ▸ ht_raw
      refine ⟨t₁, ⟨?_, ?_⟩, ht₁_pos⟩
      · refine lt_of_le_of_ne ht₁_Ico.1 fun h ↦ ?_
        have h0 : x_s 0 = z_s := nonSmoothSol_zero_time μ 0 A ω z_s
        dsimp only [x_s] at h0 ht₁_pos
        rw [← h] at ht₁_pos
        linarith
      · by_contra! hge
        linarith [hxs_neg_pi t₁ ⟨hge, ht₁_Ico.2.le⟩]
    obtain ⟨t₁, ht₁_Ioo, hxt₁⟩ := hxs_pos_ex
    have hxs0 : x_s 0 < 0 := by simpa only [x_s, nonSmoothSol_zero_time] using hz_s_neg
    obtain ⟨ta, hta_Ioc, hxta, hxs_before⟩ := exists_first_upcrossing_Ico ht₁_Ioo.1
      hx_per.continuous.continuousOn hxs0 hxt₁.le
    have hta_lt_t₁ : ta < t₁ := lt_of_le_of_ne hta_Ioc.2 fun h ↦ by linarith [h ▸ hxta]
    have hta_lt_pi : ta < Real.pi / ω := hta_lt_t₁.trans ht₁_Ioo.2
    have hμ_pos : 0 < μ := (cyclicFoldMu_pos hA hω.ne').trans hgt
    have hμ_lt_A : μ < A := hμ.2.trans (grazingMu_lt_self hA hω.ne')
    have hdiv_mem : -1 ≤ μ / A ∧ μ / A ≤ 1 :=
      ⟨by linarith [div_nonneg hμ_pos.le hA.le], (div_le_one hA).mpr hμ_lt_A.le⟩
    let θ₀ : ℝ := Real.arccos (μ / A)
    have hθ₀_pos : 0 < θ₀ :=
      Real.arccos_pos.mpr ((div_lt_one hA).mpr hμ_lt_A)
    have hθ₀_lt_pi2 : θ₀ < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (div_pos hμ_pos hA)
    have hθ₀_lt_pi : θ₀ < Real.pi := by linarith [Real.pi_pos]
    have hda_nn : 0 ≤ deriv x_s ta :=
      deriv_nonneg_of_neg_left hta_Ioc.1 hxta hxs_before (hx_ode ta).differentiableAt
    have hcos_a : μ / A ≤ Real.cos (ω * ta) := by
      have hda_eq : deriv x_s ta = -μ + A * Real.cos (ω * ta) := by
        rw [(hx_ode ta).deriv, nonSmoothVF_apply, hxta, abs_zero, mul_zero, zero_sub,
          oscForcing_apply]
      rw [div_le_iff₀ hA]; linarith
    have hωta_le : ω * ta ≤ θ₀ := by
      rw [← Real.cos_arccos hdiv_mem.1 hdiv_mem.2] at hcos_a
      by_contra! hlt_c
      have hsc := Real.strictAntiOn_cos ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
        ⟨(mul_pos hω hta_Ioc.1).le,
          (mul_lt_mul_of_pos_left hta_lt_pi hω).le.trans_eq (mul_div_cancel₀ _ hω.ne')⟩ hlt_c
      linarith
    have hta_le_θ : ta ≤ θ₀ / ω := (le_div_iff₀ hω).mpr (by linarith)
    have hmono_θ : StrictMonoOn x_s (Icc ta (θ₀ / ω)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hx_per.continuous.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs
        have hcos_gt : μ / A < Real.cos (ω * s) := by
          rw [← Real.cos_arccos hdiv_mem.1 hdiv_mem.2]
          refine Real.strictAntiOn_cos
            ⟨(mul_pos hω (hta_Ioc.1.trans hs.1)).le,
              (mul_lt_mul_of_pos_left hs.2 hω).le.trans_eq
                (mul_div_cancel₀ _ hω.ne') |>.trans hθ₀_lt_pi.le⟩
            ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩ ((lt_div_iff₀ hω).mp hs.2 |> fun h ↦ by linarith)
        rw [(hx_ode s).deriv, nonSmoothVF_apply, oscForcing_apply]
        have hAcos : μ < A * Real.cos (ω * s) := by
          linarith [(div_lt_iff₀ hA).mp hcos_gt]
        linarith [abs_nonneg (x_s s)]
    have hxs_pos_left : ∀ t ∈ Ioc ta (θ₀ / ω), 0 < x_s t := fun t ht ↦ by
      simpa only [hxta] using hmono_θ ⟨le_rfl, hta_le_θ⟩ ⟨ht.1.le, ht.2⟩ ht.1
    have hθ_lt_pi : θ₀ / ω < Real.pi / ω := div_lt_div_of_pos_right hθ₀_lt_pi hω
    have hxs_θ : 0 < x_s (θ₀ / ω) := by
      rcases hta_le_θ.eq_or_lt with hEq | hlt
      · exfalso
        let v : ℝ → ℝ := fun s ↦ 2 * x_s s - μ + oscForcing A ω s
        have hv_0 : v (θ₀ / ω) = 0 := by
          dsimp only [v]
          rw [← hEq, hxta, mul_zero, zero_sub, oscForcing_apply, hEq,
            mul_div_cancel₀ _ hω.ne', Real.cos_arccos hdiv_mem.1 hdiv_mem.2]
          field_simp [hA.ne']; ring
        have hderiv_v : HasDerivAt v (-A * ω * Real.sin θ₀) (θ₀ / ω) := by
          have hcos_d : HasDerivAt (oscForcing A ω) (-A * ω * Real.sin θ₀) (θ₀ / ω) := by
            have hm : HasDerivAt (fun s : ℝ ↦ ω * s) ω (θ₀ / ω) := by
              simpa using (hasDerivAt_id (θ₀ / ω)).const_mul ω
            have h1 := ((Real.hasDerivAt_cos (ω * (θ₀ / ω))).comp (θ₀ / ω) hm).const_mul A
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
            · simp [oscForcing_apply]
            · rw [mul_div_cancel₀ _ hω.ne']; ring
          have hx_0 : HasDerivAt x_s 0 (θ₀ / ω) := by
            refine (hx_ode (θ₀ / ω)).congr_deriv ?_
            have hx_th : x_s (θ₀ / ω) = 0 := hEq ▸ hxta
            dsimp only [v] at hv_0
            rw [hx_th, mul_zero, zero_sub] at hv_0
            rw [nonSmoothVF_apply, hx_th, abs_zero, mul_zero, zero_sub]
            exact hv_0
          exact (((hx_0.const_mul 2).sub_const μ).add hcos_d).congr_deriv (by ring)
        have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_lt_pi
        have hdv_neg : -A * ω * Real.sin θ₀ < 0 := by nlinarith [mul_pos hA hω]
        have hev := ((hasDerivAt_iff_tendsto_slope.mp hderiv_v).mono_left
          (nhdsWithin_mono (s := Ioi (θ₀ / ω)) (θ₀ / ω) fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs)))
          |>.eventually (gt_mem_nhds hdv_neg)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
        have hta_lt_t₁' : θ₀ / ω < t₁ := hEq ▸ hta_lt_t₁
        let s_r : ℝ := min (θ₀ / ω + δ / 2) t₁
        have hsr_gt : θ₀ / ω < s_r := lt_min (by linarith) hta_lt_t₁'
        have hv_neg_sr : ∀ c ∈ Ioc (θ₀ / ω) s_r, v c < 0 := fun c hc ↦ by
          have hd_c : dist c (θ₀ / ω) < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
            linarith [hc.2, min_le_left (θ₀ / ω + δ / 2) t₁]
          have hsl : slope v (θ₀ / ω) c < 0 := hball ⟨hd_c, mem_Ioi.mpr hc.1⟩
          rw [slope_def_field, hv_0, sub_zero, div_lt_iff₀ (sub_pos.mpr hc.1), zero_mul] at hsl
          exact hsl
        have hex_neg : ∃ r ∈ Ioc (θ₀ / ω) s_r, x_s r < 0 := by
          by_contra! hnonneg
          have hdecr : ∀ c ∈ Ioo (θ₀ / ω) s_r, deriv x_s c < 0 := fun c hc ↦ by
            rw [(hx_ode c).deriv, nonSmoothVF_apply, abs_of_nonneg (hnonneg c ⟨hc.1, hc.2.le⟩)]
            exact hv_neg_sr c ⟨hc.1, hc.2.le⟩
          obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope x_s hsr_gt hx_per.continuous.continuousOn
            (fun s _ ↦ (hx_ode s).differentiableAt.differentiableWithinAt)
          have h1 := hdecr c hc
          have hxθ : x_s (θ₀ / ω) = 0 := hEq ▸ hxta
          rw [hmvc, hxθ, sub_zero, div_lt_iff₀ (sub_pos.mpr hsr_gt), zero_mul] at h1
          linarith [hnonneg s_r ⟨hsr_gt, le_rfl⟩]
        obtain ⟨r, hr_mem, hxr_neg⟩ := hex_neg
        have hr_lt_t₁ : r < t₁ := by
          rcases (hr_mem.2.trans (min_le_right _ _)).eq_or_lt with hEqr | hlt
          · linarith [hEqr ▸ hxr_neg]
          · exact hlt
        obtain ⟨s₂, hs₂_Ioc, hxs₂, hs₂_neg⟩ := exists_first_upcrossing_Ico hr_lt_t₁
          hx_per.continuous.continuousOn hxr_neg hxt₁.le
        have hds₂_nn : 0 ≤ deriv x_s s₂ :=
          deriv_nonneg_of_neg_left hs₂_Ioc.1 hxs₂ hs₂_neg (hx_ode s₂).differentiableAt
        have hs₂_Ioo : s₂ ∈ Ioo (θ₀ / ω) (Real.pi / ω) :=
          ⟨hr_mem.1.trans hs₂_Ioc.1, hs₂_Ioc.2.trans_lt ht₁_Ioo.2⟩
        have hcos_s₂ : Real.cos (ω * s₂) < μ / A := by
          rw [← Real.cos_arccos hdiv_mem.1 hdiv_mem.2]
          refine Real.strictAntiOn_cos ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
            ⟨(mul_pos hω ((div_pos hθ₀_pos hω).trans hs₂_Ioo.1)).le,
              (mul_lt_mul_of_pos_left hs₂_Ioo.2 hω).le.trans_eq
                (mul_div_cancel₀ _ hω.ne')⟩
            ((div_lt_iff₀ hω).mp hs₂_Ioo.1 |> fun h ↦ by linarith)
        rw [(hx_ode s₂).deriv, nonSmoothVF_apply, hxs₂, abs_zero, mul_zero, zero_sub,
          oscForcing_apply] at hds₂_nn
        have : A * Real.cos (ω * s₂) < μ := by linarith [(lt_div_iff₀ hA).mp hcos_s₂]
        linarith
      · exact hxs_pos_left (θ₀ / ω) ⟨hlt, le_rfl⟩
    have hxs_pi : x_s (Real.pi / ω) < 0 :=
      hxs_neg_pi (Real.pi / ω)
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hω.le⟩
    obtain ⟨tb, htb_Ioo, hxtb, hxs_right⟩ := exists_first_downcrossing_Ioo hθ_lt_pi
      hx_per.continuous.continuousOn hxs_θ hxs_pi
    have hxs_pos_all : ∀ t ∈ Ioo ta tb, 0 < x_s t := fun t ht ↦ by
      rcases le_or_gt t (θ₀ / ω) with hle | hgt_θ
      · exact hxs_pos_left t ⟨ht.1, hle⟩
      · exact hxs_right t ⟨hgt_θ.le, ht.2⟩
    have hxs_neg_post : ∀ t ∈ Ioc tb (Real.pi / ω), x_s t < 0 := fun t ht ↦ by
      rcases ht.2.eq_or_lt with rfl | ht_lt_pi
      · exact hxs_pi
      · by_contra! hnonneg
        have htb_d : deriv x_s tb < 0 := by
          rw [(hx_ode tb).deriv, nonSmoothVF_apply, hxtb, abs_zero, mul_zero, zero_sub,
            oscForcing_apply]
          have hcos_b : Real.cos (ω * tb) < μ / A := by
            rw [← Real.cos_arccos hdiv_mem.1 hdiv_mem.2]
            refine Real.strictAntiOn_cos ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
              ⟨(mul_pos hω ((div_pos hθ₀_pos hω).trans htb_Ioo.1)).le,
                (mul_lt_mul_of_pos_left htb_Ioo.2 hω).le.trans_eq
                  (mul_div_cancel₀ _ hω.ne')⟩
              ((div_lt_iff₀ hω).mp htb_Ioo.1 |> fun h ↦ by linarith)
          have := (lt_div_iff₀ hA).mp hcos_b
          linarith
        have hev := ((hasDerivAt_iff_tendsto_slope.mp (hx_ode tb)).mono_left
          (nhdsWithin_mono (s := Ioi tb) tb fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs)))
          |>.eventually (gt_mem_nhds ((hx_ode tb).deriv ▸ htb_d))
        obtain ⟨s₁, hs₁_slope, hs₁_mem⟩ :=
          (hev.and (Ioo_mem_nhdsGT ht.1)).frequently.exists
        rw [slope_def_field, hxtb, sub_zero, div_lt_iff₀ (sub_pos.mpr hs₁_mem.1), zero_mul]
          at hs₁_slope
        obtain ⟨s₂, hs₂_Ioc, hxs₂, hs₂_neg⟩ := exists_first_upcrossing_Ico hs₁_mem.2
          hx_per.continuous.continuousOn hs₁_slope hnonneg
        have hds₂_nn : 0 ≤ deriv x_s s₂ :=
          deriv_nonneg_of_neg_left hs₂_Ioc.1 hxs₂ hs₂_neg (hx_ode s₂).differentiableAt
        have hs₂_Ioo : s₂ ∈ Ioo (θ₀ / ω) (Real.pi / ω) :=
          ⟨htb_Ioo.1.trans (hs₁_mem.1.trans hs₂_Ioc.1), hs₂_Ioc.2.trans_lt ht_lt_pi⟩
        have hcos_s₂ : Real.cos (ω * s₂) < μ / A := by
          rw [← Real.cos_arccos hdiv_mem.1 hdiv_mem.2]
          refine Real.strictAntiOn_cos ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
            ⟨(mul_pos hω ((div_pos hθ₀_pos hω).trans hs₂_Ioo.1)).le,
              (mul_lt_mul_of_pos_left hs₂_Ioo.2 hω).le.trans_eq
                (mul_div_cancel₀ _ hω.ne')⟩
            ((div_lt_iff₀ hω).mp hs₂_Ioo.1 |> fun h ↦ by linarith)
        rw [(hx_ode s₂).deriv, nonSmoothVF_apply, hxs₂, abs_zero, mul_zero, zero_sub,
          oscForcing_apply] at hds₂_nn
        have : A * Real.cos (ω * s₂) < μ := by linarith [(lt_div_iff₀ hA).mp hcos_s₂]
        linarith
    have hxs_neg_all : ∀ t ∈ Ioo tb (ta + 2 * Real.pi / ω), x_s t < 0 := fun t ht ↦ by
      rcases le_or_gt t (Real.pi / ω) with hle | hgt_pi
      · exact hxs_neg_post t ⟨ht.1, hle⟩
      · rcases le_or_gt t (2 * Real.pi / ω) with hle2 | hgt2
        · exact hxs_neg_pi t ⟨hgt_pi.le, hle2⟩
        · have hper_t : x_s t = x_s (t - 2 * Real.pi / ω) := by
            have h1 := (ODE.isNonautPeriodicODESol_iff.mp hx_per).1 (t - 2 * Real.pi / ω)
            simpa only [sub_add_cancel] using h1
          rw [hper_t]
          have hsub_mem : t - 2 * Real.pi / ω ∈ Ico 0 ta := ⟨by linarith, by linarith [ht.2]⟩
          rcases hsub_mem.1.eq_or_lt with h0 | hpos0
          · rw [← h0]; exact hxs0
          · exact hxs_before _ ⟨hsub_mem.1, hsub_mem.2⟩
    let a : ℝ := ω * ta
    let b : ℝ := ω * tb
    have hta_eq : a / ω = ta := mul_div_cancel_left₀ ta hω.ne'
    have htb_eq : b / ω = tb := mul_div_cancel_left₀ tb hω.ne'
    have ha_pos : 0 < a := mul_pos hω hta_Ioc.1
    have hab : a < b := mul_lt_mul_of_pos_left (hta_le_θ.trans_lt htb_Ioo.1) hω
    have hb_lt_pi : b < Real.pi := by
      simpa only [b, mul_div_cancel₀ _ hω.ne'] using mul_lt_mul_of_pos_left htb_Ioo.2 hω
    let Cp := -μ / 2 - Qplus A ω (a / ω)
    let Cm := μ / 2 - Qminus A ω (b / ω)
    refine ⟨a, b, Cp, Cm, x_s, ha_pos.le, hab, hb_lt_pi.le, fun _ ↦ ⟨ha_pos, hb_lt_pi⟩, ?_⟩
    rw [isPhysicalSignChangingOrbit_iff]
    refine ⟨hω, hab, by linarith [Real.pi_pos], hx_per, by rwa [hta_eq], by rwa [htb_eq],
      by simpa only [hta_eq, htb_eq] using hxs_pos_all,
      by simpa only [hta_eq, htb_eq] using hxs_neg_all,
      ?_, ?_⟩
    · intro t ht
      rw [hta_eq, htb_eq] at ht
      exact eq_piecePos_on_Icc hω hab hx_ode (hta_eq.symm ▸ hxta)
        (by simpa only [hta_eq, htb_eq] using hxs_pos_all) t
        ⟨hta_eq ▸ ht.1, htb_eq ▸ ht.2⟩
    · intro t ht
      rw [hta_eq, htb_eq] at ht
      exact eq_pieceNeg_on_Icc hω (by linarith [Real.pi_pos]) hx_ode (htb_eq.symm ▸ hxtb)
        (by simpa only [hta_eq, htb_eq] using hxs_neg_all) t
        ⟨htb_eq ▸ ht.1, hta_eq ▸ ht.2⟩

/-- Uniqueness of the crossing-angle and amplitude parameterization `(a, b, Cp, Cm)` for a given
`IsPhysicalSignChangingOrbit` normalized by `0 ≤ a < b < 2π`. -/
theorem physicalSignChangingOrbit_unique_on_Ico {μ A ω a₁ b₁ Cp₁ Cm₁ a₂ b₂ Cp₂ Cm₂ : ℝ}
    {x : ℝ → ℝ} (h₁ : IsPhysicalSignChangingOrbit μ A ω a₁ b₁ Cp₁ Cm₁ x)
    (h₂ : IsPhysicalSignChangingOrbit μ A ω a₂ b₂ Cp₂ Cm₂ x)
    (ha₁ : 0 ≤ a₁) (hb₁ : b₁ < 2 * Real.pi) (ha₂ : 0 ≤ a₂) (hb₂ : b₂ < 2 * Real.pi) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ Cp₁ = Cp₂ ∧ Cm₁ = Cm₂ := by
  have hω := h₁.1
  have ha_eq : a₁ = a₂ := by
    suffices hle : ∀ {p₁ q₁ p₂ q₂ c₁ d₁ c₂ d₂ : ℝ},
        IsPhysicalSignChangingOrbit μ A ω p₁ q₁ c₁ d₁ x →
        IsPhysicalSignChangingOrbit μ A ω p₂ q₂ c₂ d₂ x →
        0 ≤ p₁ → q₁ < 2 * Real.pi → 0 ≤ p₂ → q₂ < 2 * Real.pi → p₁ ≤ p₂ by
      exact le_antisymm (hle h₁ h₂ ha₁ hb₁ ha₂ hb₂) (hle h₂ h₁ ha₂ hb₂ ha₁ hb₁)
    intro p₁ q₁ p₂ q₂ c₁ d₁ c₂ d₂ hp₁ hp₂ _ hq₁ hp₂_nn hq₂
    by_contra! hlt
    rcases lt_or_ge p₁ q₂ with h1 | h1
    · have hx0 : x (p₁ / ω) = 0 := hp₁.2.2.2.2.1
      have hxp : 0 < x (p₁ / ω) := hp₂.2.2.2.2.2.2.1 (p₁ / ω)
        ⟨div_lt_div_of_pos_right hlt hω, div_lt_div_of_pos_right h1 hω⟩
      linarith
    · rcases h1.eq_or_lt with rfl | h2
      · let m : ℝ := (q₂ + min q₁ (p₂ + 2 * Real.pi)) / 2
        have hqm : q₂ < m := by
          dsimp only [m]
          linarith [lt_min hp₁.2.1 (by linarith : q₂ < p₂ + 2 * Real.pi)]
        have hm1 : m < q₁ := by
          dsimp only [m]; linarith [hp₁.2.1, min_le_left q₁ (p₂ + 2 * Real.pi)]
        have hm2 : m < p₂ + 2 * Real.pi := by
          dsimp only [m]; linarith [min_le_right q₁ (p₂ + 2 * Real.pi)]
        have hp := hp₁.2.2.2.2.2.2.1 (m / ω)
          ⟨div_lt_div_of_pos_right hqm hω, div_lt_div_of_pos_right hm1 hω⟩
        have hn := hp₂.2.2.2.2.2.2.2.1 (m / ω)
          ⟨div_lt_div_of_pos_right hqm hω, by
            rw [← add_div]; exact div_lt_div_of_pos_right hm2 hω⟩
        linarith
      · have hx0 : x (p₁ / ω) = 0 := hp₁.2.2.2.2.1
        have hxn : x (p₁ / ω) < 0 := hp₂.2.2.2.2.2.2.2.1 (p₁ / ω)
          ⟨div_lt_div_of_pos_right h2 hω, by
            rw [← add_div]; exact div_lt_div_of_pos_right (by linarith [hp₁.2.1, hq₁, hp₂_nn]) hω⟩
        linarith
  have hb_eq : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hx0 : x (b₁ / ω) = 0 := h₁.2.2.2.2.2.1
      have hxp : 0 < x (b₁ / ω) := h₂.2.2.2.2.2.2.1 (b₁ / ω)
        ⟨div_lt_div_of_pos_right (ha_eq ▸ h₁.2.1) hω, div_lt_div_of_pos_right hlt hω⟩
      linarith
    · have hx0 : x (b₂ / ω) = 0 := h₂.2.2.2.2.2.1
      have hxp : 0 < x (b₂ / ω) := h₁.2.2.2.2.2.2.1 (b₂ / ω)
        ⟨div_lt_div_of_pos_right (ha_eq.symm ▸ h₂.2.1) hω, div_lt_div_of_pos_right hgt hω⟩
      linarith
  have halg₁ := (isPhysicalSignChangingOrbit_algebraic_system h₁).2.1
  have halg₂ := (isPhysicalSignChangingOrbit_algebraic_system h₂).2.1
  have hCp : Cp₁ = Cp₂ := by rw [ha_eq] at halg₁; linarith [halg₁.1, halg₂.1]
  have hCm : Cm₁ = Cm₂ := by rw [hb_eq] at halg₁; linarith [halg₁.2.2.1, halg₂.2.2.1]
  exact ⟨ha_eq, hb_eq, hCp, hCm⟩

/-- At the grazing threshold `μ = grazingMu A ω` (`0 < A, 0 < ω`), `negPeriodicOrbit` coincides
with `pieceNeg μ A ω (Real.arctan (ω / 2)) 0`, so `Cm = 0` (`final1D.tex:426`). -/
theorem grazing_limit_Cm_eq_zero {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    let μ := grazingMu A ω
    let b := Real.arctan (ω / 2)
    negPeriodicOrbit μ A ω = pieceNeg μ A ω b 0 ∧
      -μ / 2 + 0 + Qminus A ω (b / ω) = 0 := by
  intro μ b
  refine ⟨funext fun t ↦ by simp [negPeriodicOrbit_apply, pieceNeg_apply], ?_⟩
  have htg := grazing_tangency (A := A) (ω := ω) hA hω.ne'
  have h0 : negPeriodicOrbit μ A ω (b / ω) = 0 := htg.1
  simp only [negPeriodicOrbit_apply] at h0
  linarith

end Papers.arxiv_2305_09902

