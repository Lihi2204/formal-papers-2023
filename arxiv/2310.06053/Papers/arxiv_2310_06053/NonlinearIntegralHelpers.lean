module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagesh Kale, "New Retarded Nonlinear
   Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications",
   arXiv:2310.06053 (v1), https://arxiv.org/abs/2310.06053. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06053.ClassicalAndRetardedHelpers

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Continuity, Monotonicity, and Change-of-Variables Helpers for `arxiv-2310.06053`

Provides shared continuity, monotonicity, differentiation, and retarded change-of-variables
lemmas on `[0, ∞)` used across the proofs of Theorems 2.5, 2.6, and 2.7 of Nagesh Kale,
*New Retarded Nonlinear Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their
Applications* (`arXiv:2310.06053v1`).

## Main declarations
- `Papers.«arxiv-2310.06053».continuousOn_integral_Ici`,
  `Papers.«arxiv-2310.06053».continuousOn_integral_right_Icc`: regularity of interval primitives
  on `[0, ∞)` and `[0, b]`.
- `Papers.«arxiv-2310.06053».integral_exp_retardedInv_eq`,
  `Papers.«arxiv-2310.06053».integral_forcing_exp_retardedInv_eq`: change-of-variables identities
  for Grönwall exponential integrating factors along `retardedInv f`.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 2 (shared analytical lemmas for Theorems 2.5–2.7).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-- Nonnegative real power of a function continuous on `[0, ∞)` is continuous on `[0, ∞)`. -/
lemma continuousOn_rpow_const_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {p : ℝ} (hp : 0 ≤ p) : ContinuousOn (fun δ ↦ (g δ) ^ p) (Ici 0) :=
  hg.rpow_const fun _ _ ↦ Or.inr hp

/-- Composition `h ∘ f` of functions continuous on `[0, ∞)` with `f([0, ∞)) ⊆ [0, ∞)` is
continuous on `[0, ∞)`. -/
lemma continuousOn_comp_f_Ici {h f : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    (hf : ContinuousOn f (Ici 0)) (hf₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t) :
    ContinuousOn (fun δ ↦ h (f δ)) (Ici 0) :=
  hh.comp hf fun t ht ↦ hf₀ t ht

/-- The primitive `x ↦ ∫ θ in 0..x, h θ` of a function continuous on `[0, ∞)` is continuous on
`[0, ∞)`. -/
lemma continuousOn_integral_Ici {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    ContinuousOn (fun x ↦ ∫ θ in (0 : ℝ)..x, h θ) (Ici 0) := by
  let hExt : ℝ → ℝ := fun y ↦ h (max y 0)
  have hhExt : Continuous hExt :=
    hh.comp_continuous (continuous_id.max continuous_const) fun y ↦ le_max_right y 0
  have hprim : ContinuousOn (fun x ↦ ∫ θ in (0 : ℝ)..x, hExt θ) (Ici 0) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hhExt.intervalIntegrable a b)
      0).continuousOn
  refine hprim.congr fun x hx ↦ intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hx] at hθ; simp [hExt, max_eq_left hθ.1]

/-- The upper-endpoint primitive `ξ ↦ ∫ θ in ξ..b, h θ` of a function continuous on `[0, b]` is
continuous on `[0, b]`. -/
lemma continuousOn_integral_right_Icc {h : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hh : ContinuousOn h (Icc 0 b)) : ContinuousOn (fun ξ ↦ ∫ θ in ξ..b, h θ) (Icc 0 b) := by
  let hExt : ℝ → ℝ := fun y ↦ h (max (min y b) 0)
  have hhExt : Continuous hExt :=
    hh.comp_continuous ((continuous_id.min continuous_const).max continuous_const)
      fun y ↦ ⟨le_max_right _ 0, max_le (min_le_right y b) hb⟩
  have h1 : ContinuousOn (fun ξ ↦ ∫ θ in ξ..b, hExt θ) (Icc 0 b) :=
    ((intervalIntegral.continuous_primitive (fun x y ↦ hhExt.intervalIntegrable x y)
      b).neg.congr fun ξ ↦ by
      dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm b ξ]).continuousOn
  refine h1.congr fun ξ hξ ↦ intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hξ.2] at hθ; simp [hExt, min_eq_left hθ.2, max_eq_left (hξ.1.trans hθ.1)]

/-- Nonnegativity of `∫ θ in 0..f δ, h θ` when `h ≥ 0` on `[0, ∞)` and `0 ≤ f δ`. -/
lemma integral_comp_nonneg {h f : ℝ → ℝ} (hh₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h θ)
    (hf₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ ∫ θ in (0 : ℝ)..f δ, h θ :=
  intervalIntegral.integral_nonneg (hf₀ δ hδ) fun θ hθ ↦ hh₀ θ hθ.1

/-- Continuity of `θ ↦ (u θ ^ p + ∫ ξ in 0..θ, g ξ) ^ r` on `[0, ∞)` for `p, r ≥ 0`. -/
lemma continuousOn_inner_rpow_Ici {u g : ℝ → ℝ} {p r : ℝ}
    (hu : ContinuousOn u (Ici 0)) (hg : ContinuousOn g (Ici 0)) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ContinuousOn (fun θ ↦ (u θ ^ p + ∫ ξ in (0 : ℝ)..θ, g ξ) ^ r) (Ici 0) :=
  continuousOn_rpow_const_Ici
    ((continuousOn_rpow_const_Ici hu hp).add (continuousOn_integral_Ici hg)) hr

/-- Nonnegativity of `θ ↦ (u θ ^ p + ∫ ξ in 0..θ, g ξ) ^ r` on `[0, ∞)` for `u, g ≥ 0`. -/
lemma inner_rpow_nonneg_Ici {u g : ℝ → ℝ} {p r : ℝ}
    (hu₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ u t) (hg₀ : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ g ξ) :
    ∀ θ ∈ Ici (0 : ℝ), 0 ≤ (u θ ^ p + ∫ ξ in (0 : ℝ)..θ, g ξ) ^ r := fun θ hθ ↦
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (hu₀ θ hθ) p)
    (intervalIntegral.integral_nonneg hθ fun ξ hξ ↦ hg₀ ξ hξ.1)) _

/-- Lower bound `a δ ≤ a δ + ∫₀^{f δ} h₁ + ∫₀^{f δ} h₂` for nonnegative integrands `h₁, h₂`. -/
lemma retarded_sum_ge_a {a f h₁ h₂ : ℝ → ℝ}
    (hh₁₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₁ θ) (hh₂₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₂ θ)
    (hf₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t) :
    ∀ δ ∈ Ici (0 : ℝ), a δ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, h₁ θ) + ∫ θ in (0 : ℝ)..f δ, h₂ θ :=
  fun _ hδ ↦ (le_add_of_nonneg_right (integral_comp_nonneg hh₁₀ hf₀ hδ)).trans
    (le_add_of_nonneg_right (integral_comp_nonneg hh₂₀ hf₀ hδ))

/-- Monotonicity on `[0, ∞)` of `δ ↦ a δ + ∫₀^{f δ} h₁ + ∫₀^{f δ} h₂`. -/
lemma monotoneOn_retarded_sum_Ici {a f h₁ h₂ : ℝ → ℝ}
    (ha_mono : MonotoneOn a (Ici 0)) (hf_mono : MonotoneOn f (Ici 0))
    (hf₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hh₁_cont : ContinuousOn h₁ (Ici 0)) (hh₁₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₁ θ)
    (hh₂_cont : ContinuousOn h₂ (Ici 0)) (hh₂₀ : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ h₂ θ) :
    MonotoneOn (fun δ ↦ a δ + (∫ θ in (0 : ℝ)..f δ, h₁ θ) + ∫ θ in (0 : ℝ)..f δ, h₂ θ)
      (Ici 0) :=
  fun _ hδ₁ _ hδ₂ h₁₂ ↦ add_le_add (add_le_add (ha_mono hδ₁ hδ₂ h₁₂)
    (monotoneOn_integral_comp_Ici hh₁_cont hh₁₀ hf_mono hf₀ hδ₁ hδ₂ h₁₂))
    (monotoneOn_integral_comp_Ici hh₂_cont hh₂₀ hf_mono hf₀ hδ₁ hδ₂ h₁₂)

/-- Continuity on `[0, ∞)` of `δ ↦ a δ + ∫₀^{f δ} h₁ + ∫₀^{f δ} h₂`. -/
lemma continuousOn_retarded_sum_Ici {a f h₁ h₂ : ℝ → ℝ}
    (ha : ContinuousOn a (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hf₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hh₁ : ContinuousOn h₁ (Ici 0)) (hh₂ : ContinuousOn h₂ (Ici 0)) :
    ContinuousOn (fun δ ↦ a δ + (∫ θ in (0 : ℝ)..f δ, h₁ θ) + ∫ θ in (0 : ℝ)..f δ, h₂ θ)
      (Ici 0) :=
  (ha.add (continuousOn_integral_comp_Ici hh₁ hf hf₀)).add
    (continuousOn_integral_comp_Ici hh₂ hf hf₀)

/-- Derivative within `[0, ∞)` of `δ ↦ a δ + ∫₀^{f δ} h₁ + ∫₀^{f δ} h₂`. -/
lemma hasDerivWithinAt_retarded_sum_Ici {a f h₁ h₂ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf₀ : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hh₁ : ContinuousOn h₁ (Ici 0)) (hh₂ : ContinuousOn h₂ (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun δ ↦ a δ + (∫ θ in (0 : ℝ)..f δ, h₁ θ) + ∫ θ in (0 : ℝ)..f δ, h₂ θ)
      (derivWithin a (Ici 0) s + derivWithin f (Ici 0) s * h₁ (f s) +
        derivWithin f (Ici 0) s * h₂ (f s)) (Ici 0) s := by
  have h1 := ((hasDerivWithinAt_Ici_of_contDiffOn ha hs).add
    (hasDerivWithinAt_integral_comp_Ici hh₁ hf hf₀ hs)).add
    (hasDerivWithinAt_integral_comp_Ici hh₂ hf hf₀ hs)
  convert h1 using 1; ring

/-- Extracting `u ≤ R ^ (1 / γ)` from `u ^ γ ≤ R` for `u ≥ 0` and `γ > 0`. -/
lemma rpow_le_rpow_inv_of_rpow_le {u R γ : ℝ} (hu : 0 ≤ u) (hγ : 0 < γ)
    (h : u ^ γ ≤ R) : u ≤ R ^ (1 / γ) := by
  rw [one_div]
  calc u = (u ^ γ) ^ γ⁻¹ := (Real.rpow_rpow_inv hu hγ.ne').symm
    _ ≤ R ^ γ⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg hu γ) h (inv_nonneg.mpr hγ.le)

/-- Continuity on `[0, f δ]` of `θ ↦ derivWithin a (Ici 0) (retardedInv f θ) /
derivWithin f (Ici 0) (retardedInv f θ)`. -/
lemma continuousOn_div_derivWithin_retardedInv {a f : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (Ici 0)) (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    (hf_deriv_pos : ∀ s ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) s) {δ : ℝ} (hδ : 0 ≤ δ) :
    ContinuousOn (fun θ ↦ derivWithin a (Ici 0) (retardedInv f θ) /
      derivWithin f (Ici 0) (retardedInv f θ)) (Icc 0 (f δ)) := by
  have hinv_cont := continuousOn_retardedInv hf.continuousOn hf_strict hf0 hδ
  have hinv_mem : ∀ θ ∈ Icc 0 (f δ), retardedInv f θ ∈ Ici 0 := fun θ hθ ↦
    (retardedInv_mem_Icc hf.continuousOn hf_strict hf0 hδ hθ).1
  exact ((continuousOn_derivWithin_Ici ha).comp hinv_cont hinv_mem).div
    ((continuousOn_derivWithin_Ici hf).comp hinv_cont hinv_mem)
    fun θ hθ ↦ (hf_deriv_pos _ (hinv_mem θ hθ)).ne'

/-- Change-of-variables identity `∫ τ in s..δ, b τ = ∫ θ in f s..f δ, bInv θ` along
`retardedInv f`. -/
lemma integral_exp_retardedInv_eq {b bInv f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ s : ℝ} (hs : s ∈ Icc 0 δ) (hbInv_cont : ContinuousOn bInv (Icc 0 (f δ)))
    (hmatch : ∀ t ∈ Icc 0 δ, bInv (f t) * derivWithin f (Ici 0) t = b t) :
    (∫ τ in s..δ, b τ) = ∫ θ in f s..f δ, bInv θ := by
  have hδ : 0 ≤ δ := hs.1.trans hs.2
  have hf_mono : MonotoneOn f (Ici 0) := hf_strict.monotoneOn
  have hfs0 : 0 ≤ f s := hf0 ▸ hf_mono self_mem_Ici hs.1 hs.1
  have hfsδ : f s ≤ f δ := hf_mono hs.1 (mem_Ici.mpr hδ) hs.2
  have hint0δ : (∫ τ in (0 : ℝ)..δ, b τ) = ∫ θ in (0 : ℝ)..f δ, bInv θ := by
    have h1 := integral_mul_comp_f_deriv_eq_integral_retardedInv hf hf_strict hf0 hδ
      (g := fun _ ↦ (1 : ℝ)) (h := bInv) continuousOn_const hbInv_cont
    simp only [one_mul] at h1; rw [← h1]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hδ] at ht; exact (hmatch t ht).symm
  have hint0s : (∫ τ in (0 : ℝ)..s, b τ) = ∫ θ in (0 : ℝ)..f s, bInv θ := by
    have h1 := integral_mul_comp_f_deriv_eq_integral_retardedInv hf hf_strict hf0 hs.1
      (g := fun _ ↦ (1 : ℝ)) (h := bInv) continuousOn_const
      (hbInv_cont.mono (Icc_subset_Icc_right hfsδ))
    simp only [one_mul] at h1; rw [← h1]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hs.1] at ht; exact (hmatch t (Icc_subset_Icc_right hs.2 ht)).symm
  have hb_int : IntervalIntegrable b volume 0 δ :=
    (((hbInv_cont.comp (hf.continuousOn.mono Icc_subset_Ici_self) fun t ht ↦
      ⟨hf0 ▸ hf_mono self_mem_Ici ht.1 ht.1, hf_mono ht.1 (mem_Ici.mpr hδ) ht.2⟩).mul
      ((continuousOn_derivWithin_Ici hf).mono Icc_subset_Ici_self)).congr
      fun t ht ↦ (hmatch t ht).symm).intervalIntegrable_of_Icc hδ
  have hbInv_int : IntervalIntegrable bInv volume 0 (f δ) :=
    hbInv_cont.intervalIntegrable_of_Icc (hfs0.trans hfsδ)
  have hfs_mem : f s ∈ uIcc 0 (f δ) := by
    rw [uIcc_of_le (hfs0.trans hfsδ)]; exact ⟨hfs0, hfsδ⟩
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    (hb_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hδ]; exact hs)))
    (hb_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hδ]; exact hs)))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (hbInv_int.mono_set (uIcc_subset_uIcc_left hfs_mem))
    (hbInv_int.mono_set (uIcc_subset_uIcc_right hfs_mem))
  linarith

/-- Change-of-variables identity for Grönwall forcing integrals with exponential integrating
factors along `retardedInv f`. -/
lemma integral_forcing_exp_retardedInv_eq {b bInv g gInv f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbInv_cont : ContinuousOn bInv (Icc 0 (f δ)))
    (hgInv_cont : ContinuousOn gInv (Icc 0 (f δ)))
    (hb_match : ∀ t ∈ Icc 0 δ, bInv (f t) * derivWithin f (Ici 0) t = b t)
    (hg_match : ∀ s ∈ Icc 0 δ, gInv (f s) * derivWithin f (Ici 0) s = g s) :
    (∫ s in (0 : ℝ)..δ, g s * Real.exp (∫ τ in s..δ, b τ)) =
      ∫ ξ in (0 : ℝ)..f δ, gInv ξ * Real.exp (∫ θ in ξ..f δ, bInv θ) := by
  have hfδ0 : 0 ≤ f δ := hf0 ▸ hf_strict.monotoneOn self_mem_Ici hδ hδ
  let H : ℝ → ℝ := fun ξ ↦ gInv ξ * Real.exp (∫ θ in ξ..f δ, bInv θ)
  have hH_cont : ContinuousOn H (Icc 0 (f δ)) :=
    hgInv_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_integral_right_Icc hfδ0 hbInv_cont))
  have hcov := integral_mul_comp_f_deriv_eq_integral_retardedInv hf hf_strict hf0 hδ
    (g := fun _ ↦ (1 : ℝ)) (h := H) continuousOn_const hH_cont
  simp only [one_mul] at hcov; rw [← hcov]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hδ] at hs
  calc g s * Real.exp (∫ τ in s..δ, b τ)
      = gInv (f s) * derivWithin f (Ici 0) s * Real.exp (∫ θ in f s..f δ, bInv θ) := by
        rw [hg_match s hs, integral_exp_retardedInv_eq hf hf_strict hf0 hs hbInv_cont hb_match]
    _ = H (f s) * derivWithin f (Ici 0) s := by simp only [H]; ring

/-- Derivative within `[0, ∞)` of a constant function is `0`. -/
lemma derivWithin_const_Ici (c x : ℝ) : derivWithin (fun _ : ℝ ↦ c) (Ici 0) x = 0 :=
  congrFun (derivWithin_const (Ici (0 : ℝ)) c) x

/-- Derivative within `[0, ∞)` of the identity function is `1` at `x ≥ 0`. -/
lemma derivWithin_id_Ici {x : ℝ} (hx : 0 ≤ x) : derivWithin id (Ici 0) x = 1 :=
  (hasDerivWithinAt_id x (Ici 0)).derivWithin ((uniqueDiffOn_Ici 0) x hx)

/-- Derivative within `[0, ∞)` of `s ↦ 1 + s` is `1` at `x ≥ 0`. -/
lemma derivWithin_one_add_Ici {x : ℝ} (hx : 0 ≤ x) :
    derivWithin (fun s : ℝ ↦ 1 + s) (Ici 0) x = 1 := by
  have hd : HasDerivWithinAt (fun s : ℝ ↦ 1 + s) (0 + 1) (Ici 0) x :=
    (hasDerivWithinAt_const x (Ici 0) (1 : ℝ)).add (hasDerivWithinAt_id x (Ici 0))
  simpa using hd.derivWithin ((uniqueDiffOn_Ici 0) x hx)

/-- Derivative within `[0, ∞)` of `s ↦ s / 2` is `1 / 2` at `x ≥ 0`. -/
lemma derivWithin_half_Ici {x : ℝ} (hx : 0 ≤ x) :
    derivWithin (fun s : ℝ ↦ s / 2) (Ici 0) x = 1 / 2 := by
  have hd : HasDerivWithinAt (fun s : ℝ ↦ s * (1 / 2 : ℝ)) (1 * (1 / 2)) (Ici 0) x :=
    (hasDerivWithinAt_id x (Ici 0)).mul_const (1 / 2 : ℝ)
  have heq : (fun s : ℝ ↦ s * (1 / 2 : ℝ)) = (fun s : ℝ ↦ s / 2) := by ext s; ring
  rw [heq] at hd; simpa using hd.derivWithin ((uniqueDiffOn_Ici 0) x hx)

/-- Simplifies `derivWithin id (Ici 0) s` to `1` inside an interval integral on `[a, b]` for
`0 ≤ a ≤ b`. -/
lemma integral_id_deriv_congr {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (F : ℝ → ℝ → ℝ) :
    (∫ s in a..b, F (derivWithin id (Ici 0) s) s) = ∫ s in a..b, F 1 s :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hab] at hs; rw [derivWithin_id_Ici (ha.trans hs.1)]

end

end Papers.arxiv_2310_06053
