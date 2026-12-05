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

public import Papers.arxiv_2310_06053.Defs

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Classical Integral Inequalities and Retarded Potential Helpers (`arXiv:2310.06053`)

Formalizes Section 1 (classical background inequalities of Gronwall 1919, Bellman 1943,
Pachpatte 1973, and Shakoor et al. 2023, together with sharpness counterexamples) and the shared
retarded-potential and change-of-variables helpers for Section 2 of Nagesh Kale, *New Retarded
Nonlinear Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications*
(`arXiv:2310.06053v1`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2310.06053».gronwall_theorem_1_1`: Theorem 1.1 (`\label{i4}`, Gronwall 1919).
- `Papers.«arxiv-2310.06053».bellman_theorem_1_2`,
  `Papers.«arxiv-2310.06053».bellman_theorem_1_2_neg_weight_counterexample`: Theorem 1.2
  (`\label{i5}`, Bellman 1943) and signed-weight counterexample.
- `Papers.«arxiv-2310.06053».pachpatte_theorem_1_3`: Theorem 1.3 (`\label{i6}`, Pachpatte 1973).
- `Papers.«arxiv-2310.06053».shakoor_theorem_1_4_counterexample`: counterexample to the literal
  quoted bound in Theorem 1.4 (`\label{i1}`, Shakoor et al. 2023) when `g₃ = 0`.
- `Papers.«arxiv-2310.06053».retardedPotential`,
  `Papers.«arxiv-2310.06053».retardedPotential_props`,
  `Papers.«arxiv-2310.06053».retarded_inv_sum_transfer`,
  `Papers.«arxiv-2310.06053».rpow_sub_sub_one_le_linear`: shared retarded-potential and
  change-of-variables lemmas for Theorems 2.3 and 2.4.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 1 (`\label{i4}`, `\label{i5}`, `\label{i6}`, `\label{i1}`) and Section 2 (`\label{t2}`,
  `\label{t3}`).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-! ### 1. Classical Integral Inequalities (Section 1, Theorems 1.1–1.4) -/

section ClassicalInequalities

/-- **Theorem 1.1 (`\label{i4}`, Gronwall 1919)**: If `x` is continuous and nonnegative on
`[c, c + h]` (`h, h₁, h₂ ≥ 0`) and `x δ ≤ ∫ s in c..δ, (h₁ * x s + h₂)` for all `δ ∈ [c, c + h]`,
then `x δ ≤ h₂ * h * Real.exp (h₁ * h)` on `[c, c + h]`. -/
theorem gronwall_theorem_1_1 {c h h₁ h₂ : ℝ} (hh : 0 ≤ h) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc c (c + h)))
    (hx_nonneg : ∀ δ ∈ Icc c (c + h), 0 ≤ x δ)
    (hle : ∀ δ ∈ Icc c (c + h), x δ ≤ ∫ s in c..δ, (h₁ * x s + h₂)) :
    ∀ δ ∈ Icc c (c + h), x δ ≤ h₂ * h * Real.exp (h₁ * h) := by
  have hgron : ∀ δ ∈ Icc c (c + h), x δ ≤ (h₂ * h) * Real.exp (h₁ * (δ - c)) := by
    refine TauCeti.le_mul_exp_of_le_add_mul_integral hx_cont hh₁ fun δ hδ ↦ ?_
    have hxi : IntervalIntegrable x volume c δ :=
      (hx_cont.mono (Icc_subset_Icc_right hδ.2)).intervalIntegrable_of_Icc hδ.1
    have hadd := intervalIntegral.integral_add (hxi.const_mul h₁)
      (intervalIntegrable_const (c := h₂) (a := c) (b := δ) (μ := volume))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (δ - c) h₂] at hadd
    have hstep : h₂ * (δ - c) ≤ h₂ * h := mul_le_mul_of_nonneg_left (by linarith [hδ.2]) hh₂
    linarith [hle δ hδ]
  intro δ hδ
  have _ := hx_nonneg δ hδ
  have hexp : Real.exp (h₁ * (δ - c)) ≤ Real.exp (h₁ * h) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hδ.2]) hh₁)
  exact (hgron δ hδ).trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hh₂ hh))

/-- **Theorem 1.2 (`\label{i5}`, Bellman 1943)**: If `x, w` are continuous on `[h₁, h₂]`
(`h₁ ≤ h₂`), `0 ≤ w` on `[h₁, h₂]`, and `x δ ≤ h + ∫ s in h₁..δ, w s * x s` for all
`δ ∈ [h₁, h₂]`, then `x δ ≤ h * Real.exp (∫ s in h₁..δ, w s)` on `[h₁, h₂]`. -/
theorem bellman_theorem_1_2 {h₁ h₂ h : ℝ} (hh₁₂ : h₁ ≤ h₂) {x w : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc h₁ h₂)) (hw_cont : ContinuousOn w (Icc h₁ h₂))
    (hw_nonneg : ∀ δ ∈ Icc h₁ h₂, 0 ≤ w δ)
    (hle : ∀ δ ∈ Icc h₁ h₂, x δ ≤ h + ∫ s in h₁..δ, w s * x s) :
    ∀ δ ∈ Icc h₁ h₂, x δ ≤ h * Real.exp (∫ s in h₁..δ, w s) := fun δ hδ ↦ by
  have _ := hh₁₂
  simpa using ODE.le_mul_exp_add_integral_hasDerivAt_mul_exp hx_cont
    (continuousOn_const (c := h)) hw_cont hw_nonneg (fun s _ ↦ hasDerivAt_const s h)
    (intervalIntegrable_const (c := (0 : ℝ)) (a := h₁) (b := h₂) (μ := volume)) hle δ hδ

/-- **Sharpness counterexample for Theorem 1.2**: Omitting nonnegativity of the weight `w`
breaks Bellman's inequality (`w ≡ -2`, `x ≡ 1`, `h = 3` on `[0, 1]` satisfies
`x δ ≤ 3 + ∫ s in 0..δ, w s * x s`, yet `x 1 = 1 > 3 * Real.exp (-2)`). -/
theorem bellman_theorem_1_2_neg_weight_counterexample :
    let x : ℝ → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ := fun _ ↦ -2
    let h : ℝ := 3
    ContinuousOn x (Icc 0 1) ∧ ContinuousOn w (Icc 0 1) ∧
      (∀ δ ∈ Icc (0 : ℝ) 1, x δ ≤ h + ∫ s in (0 : ℝ)..δ, w s * x s) ∧
      ¬ (x 1 ≤ h * Real.exp (∫ s in (0 : ℝ)..1, w s)) := by
  refine ⟨continuousOn_const, continuousOn_const, fun δ hδ ↦ ?_, ?_⟩
  · simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linarith [hδ.2]
  · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_neg, not_le]
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.exp_neg, one_mul, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos 2)).mpr hexp2

/-- **Theorem 1.3 (`\label{i6}`, Pachpatte 1973)**: For `h ≥ 0` and continuous nonnegative
functions `x, w, wt` on `[0, ∞)`, if
`x δ ≤ h + (∫ s in 0..δ, w s * x s) + ∫ s in 0..δ, w s * (∫ σ in 0..s, wt σ * x σ)`
for all `δ ∈ [0, ∞)`, then
`x δ ≤ h * (1 + ∫ s in 0..δ, w s * Real.exp (∫ σ in 0..s, (w σ + wt σ)))` for all `δ ∈ [0, ∞)`. -/
theorem pachpatte_theorem_1_3 {h : ℝ} (hh : 0 ≤ h) {x w wt : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0)) (hw_cont : ContinuousOn w (Ici 0))
    (hwt_cont : ContinuousOn wt (Ici 0))
    (hx_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ x δ) (hw_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ w δ)
    (hwt_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ wt δ)
    (hle : ∀ δ ∈ Ici (0 : ℝ),
      x δ ≤ h + (∫ s in (0 : ℝ)..δ, w s * x s) +
        ∫ s in (0 : ℝ)..δ, w s * (∫ σ in (0 : ℝ)..s, wt σ * x σ)) :
    ∀ δ ∈ Ici (0 : ℝ),
      x δ ≤ h * (1 + ∫ s in (0 : ℝ)..δ, w s * Real.exp (∫ σ in (0 : ℝ)..s, (w σ + wt σ))) := by
  intro δ hδ
  have hδ0 : 0 ≤ δ := hδ
  let g₁ : ℝ → ℝ := fun s ↦ w s * x s
  let g₂ : ℝ → ℝ := fun s ↦ wt s * x s
  let I₂ : ℝ → ℝ := fun s ↦ ∫ σ in (0 : ℝ)..s, g₂ σ
  let z : ℝ → ℝ := fun s ↦ h + (∫ r in (0 : ℝ)..s, g₁ r) + ∫ r in (0 : ℝ)..s, w r * I₂ r
  let m : ℝ → ℝ := fun s ↦ z s + I₂ s
  have hg₁_cont : ContinuousOn g₁ (Ici 0) := hw_cont.mul hx_cont
  have hg₂_cont : ContinuousOn g₂ (Ici 0) := hwt_cont.mul hx_cont
  have hI₂_cont : ContinuousOn I₂ (Icc 0 δ) :=
    uIcc_of_le hδ0 ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hδ0 ▸ (hg₂_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
  have hg₃_cont : ContinuousOn (fun r ↦ w r * I₂ r) (Icc 0 δ) :=
    (hw_cont.mono Icc_subset_Ici_self).mul hI₂_cont
  have hz_cont : ContinuousOn z (Icc 0 δ) :=
    (continuousOn_const.add
      (uIcc_of_le hδ0 ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hδ0 ▸ (hg₁_cont.mono Icc_subset_Ici_self).integrableOn_Icc))).add
      (uIcc_of_le hδ0 ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hδ0 ▸ hg₃_cont.integrableOn_Icc))
  have hm_cont : ContinuousOn m (Icc 0 δ) := hz_cont.add hI₂_cont
  have hI₂_nonneg : ∀ s ∈ Icc 0 δ, 0 ≤ I₂ s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun σ hσ ↦
      mul_nonneg (hwt_nonneg σ hσ.1) (hx_nonneg σ hσ.1)
  have hprim_deriv : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 δ) →
      ∀ s ∈ Ioo 0 δ, HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, g τ) (g s) s :=
    fun hg s hs ↦ intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (uIcc_subset_Icc
        (left_mem_Icc.mpr hδ0) (Ioo_subset_Icc_self hs))).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) s hs)
      ((hg.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs.1 hs.2))
  have hdI₂ : ∀ s ∈ Ioo 0 δ, HasDerivAt I₂ (g₂ s) s :=
    hprim_deriv (hg₂_cont.mono Icc_subset_Ici_self)
  have hdz : ∀ s ∈ Ioo 0 δ, HasDerivAt z (g₁ s + w s * I₂ s) s := fun s hs ↦
    (((hprim_deriv (hg₁_cont.mono Icc_subset_Ici_self) s hs).const_add h).add
      (hprim_deriv hg₃_cont s hs)).congr_deriv (by ring)
  have hm_bound : ∀ s ∈ Icc 0 δ,
      m s ≤ h * Real.exp (∫ σ in (0 : ℝ)..s, (w σ + wt σ)) := by
    have hbg := le_mul_exp_add_integral_of_hasDerivAt_le hm_cont
      (((hg₁_cont.mono Icc_subset_Ici_self).add hg₃_cont).add (hg₂_cont.mono Icc_subset_Ici_self))
      ((hw_cont.mono Icc_subset_Ici_self).add (hwt_cont.mono Icc_subset_Ici_self))
      (continuousOn_const (c := (0 : ℝ)))
      (fun s hs ↦ add_nonneg (hw_nonneg s hs.1) (hwt_nonneg s hs.1))
      (fun s hs ↦ (hdz s hs).add (hdI₂ s hs))
      (fun s hs ↦ by
        have hxs : x s ≤ m s := by
          have := hle s hs.1; dsimp only [m, z, g₁, I₂, g₂]; linarith [hI₂_nonneg s hs]
        have h1 : g₁ s + w s * I₂ s ≤ w s * m s := by
          dsimp only [g₁]; nlinarith [hw_nonneg s hs.1, hle s hs.1]
        have h2 : g₂ s ≤ wt s * m s := mul_le_mul_of_nonneg_left hxs (hwt_nonneg s hs.1)
        dsimp only [Pi.add_apply]; linarith)
    intro s hs
    have hm0 : m 0 = h := by simp [m, z, I₂]
    simpa [hm0] using hbg s hs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ0 hz_cont hdz
    (((hg₁_cont.mono Icc_subset_Ici_self).add hg₃_cont).intervalIntegrable_of_Icc hδ0)
  have hz0 : z 0 = h := by simp [z]
  have hint_le : (∫ s in (0 : ℝ)..δ, (g₁ s + w s * I₂ s)) ≤
      ∫ s in (0 : ℝ)..δ, h * (w s * Real.exp (∫ σ in (0 : ℝ)..s, (w σ + wt σ))) := by
    refine intervalIntegral.integral_mono_on hδ0
      (((hg₁_cont.mono Icc_subset_Ici_self).add hg₃_cont).intervalIntegrable_of_Icc hδ0) ?_ ?_
    · refine (continuousOn_const.mul
        ((hw_cont.mono Icc_subset_Ici_self).mul ?_)).intervalIntegrable_of_Icc hδ0
      exact Real.continuous_exp.comp_continuousOn
        (uIcc_of_le hδ0 ▸ intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le hδ0 ▸ (((hw_cont.mono Icc_subset_Ici_self).add
            (hwt_cont.mono Icc_subset_Ici_self)).integrableOn_Icc)))
    · intro s hs
      have hxs : x s ≤ z s := hle s hs.1
      have hstep1 : g₁ s + w s * I₂ s ≤ w s * m s := by
        dsimp only [g₁, m]; nlinarith [hw_nonneg s hs.1]
      have hstep2 : w s * m s ≤ h * (w s * Real.exp (∫ σ in (0 : ℝ)..s, (w σ + wt σ))) := by
        have := mul_le_mul_of_nonneg_left (hm_bound s hs) (hw_nonneg s hs.1)
        linarith
      exact hstep1.trans hstep2
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hxδ : x δ ≤ z δ := hle δ hδ
  have _ := hh
  linarith

/-- **Counterexample to the literal bound in Theorem 1.4 (`\label{i1}`, Shakoor et al. 2023)**:
For `x δ = δ`, `l δ = 1`, `α δ = δ`, `g₁ = g₂ = g₃ = 0`, `λ₁ = 2`, `λ₂ = 1`, all hypotheses hold,
yet the literal RHS of `\label{i1}` collapses to `0` at `δ = 1`, violating `x 1 ≤ 0`. -/
theorem shakoor_theorem_1_4_counterexample :
    let x : ℝ → ℝ := fun δ ↦ δ
    let x' : ℝ → ℝ := fun _ ↦ 1
    let l : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ → ℝ := fun δ ↦ δ
    let g₁ : ℝ → ℝ := fun _ ↦ 0
    let g₂ : ℝ → ℝ := fun _ ↦ 0
    let g₃ : ℝ → ℝ := fun _ ↦ 0
    let l₁ : ℝ := 2
    let l₂ : ℝ := 1
    (∀ δ ∈ Ici (0 : ℝ), HasDerivAt x (x' δ) δ) ∧
      (∀ δ ∈ Ici (0 : ℝ),
        x' δ ≤ l δ + (∫ s in (0 : ℝ)..α δ, g₁ s * x s) +
          ∫ s in (0 : ℝ)..α δ, g₂ s *
            (x s ^ l₁ + ∫ μ in (0 : ℝ)..s, g₃ μ * x μ ^ l₂) ^ (1 / l₁)) ∧
      ¬ (x 1 ≤ (((l₁ - l₂) / l₁) *
        ∫ s in (0 : ℝ)..α 1, g₃ s * Real.exp ((l₁ - l₂) *
          ∫ σ in s..α 1, (σ * (0 + g₁ σ + g₂ σ) + 1 / σ))) ^ (1 / (l₁ - l₂))) := by
  refine ⟨fun δ _ ↦ hasDerivAt_id δ, fun δ _ ↦ by simp, ?_⟩
  simp; norm_num

end ClassicalInequalities

/-! ### 2. Shared Retarded Integro-Differential Helpers -/

section RetardedHelpers

/-- Retarded potential `v δ = a δ + ∫_0^{f δ} Ψ₁ u + ∫_0^{f δ} Ψ₂ Φ` on `[0, ∞)`. -/
@[expose] noncomputable def retardedPotential (u a f Ψ₁ Ψ₂ Φ : ℝ → ℝ) (δ : ℝ) : ℝ :=
  a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) + ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ * Φ θ

/-- A delay function satisfying `0 ≤ f δ ≤ δ` on `[0, ∞)` vanishes at `0`. -/
lemma f_zero_eq_zero {f : ℝ → ℝ} (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hfle : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) : f 0 = 0 :=
  le_antisymm (hfle 0 self_mem_Ici) (hf0 0 self_mem_Ici)

/-- Composition `s ↦ g (f s)` is continuous on `[0, ∞)` when `g` is continuous and `f` is `C¹`
mapping `[0, ∞)` into `[0, ∞)`. -/
lemma continuousOn_comp_f {g f : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) :
    ContinuousOn (fun s ↦ g (f s)) (Ici 0) :=
  hg.comp hf.continuousOn hf0

/-- The retarded integral `δ ↦ ∫_0^{f δ} g θ dθ` is continuous on `[0, ∞)`. -/
lemma continuousOn_integral_comp_Ici {g f : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hf : ContinuousOn f (Ici 0)) (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) :
    ContinuousOn (fun δ ↦ ∫ θ in (0 : ℝ)..f δ, g θ) (Ici 0) := by
  let gExt : ℝ → ℝ := fun y ↦ g (max y 0)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_id.max continuous_const) fun y ↦ le_max_right y 0
  have hprim : Continuous (fun y : ℝ ↦ ∫ θ in (0 : ℝ)..y, gExt θ) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hgExt.intervalIntegrable a b) 0
  refine (hprim.comp_continuousOn hf).congr fun δ hδ ↦ ?_
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (hf0 δ hδ)] at hθ
  simp [max_eq_left hθ.1]

/-- The retarded integral `δ ↦ ∫_0^{f δ} g θ dθ` is monotone on `[0, ∞)` when `g ≥ 0` and
`f` is monotone on `[0, ∞)`. -/
lemma monotoneOn_integral_comp_Ici {g f : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_nonneg : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ g θ) (hf_mono : MonotoneOn f (Ici 0))
    (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) :
    MonotoneOn (fun δ ↦ ∫ θ in (0 : ℝ)..f δ, g θ) (Ici 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ h₁₂
  have hf1 : 0 ≤ f δ₁ := hf0 δ₁ hδ₁
  have hf12 : f δ₁ ≤ f δ₂ := hf_mono hδ₁ hδ₂ h₁₂
  have hint1 : IntervalIntegrable g volume 0 (f δ₁) :=
    (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hf1
  have hint2 : IntervalIntegrable g volume (f δ₁) (f δ₂) :=
    (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hf1))).intervalIntegrable_of_Icc
      hf12
  have hnonneg : 0 ≤ ∫ θ in f δ₁..f δ₂, g θ :=
    intervalIntegral.integral_nonneg hf12 fun θ hθ ↦ hg_nonneg θ (hf1.trans hθ.1)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

private lemma continuousOn_retardedPotential {u a f Ψ₁ Ψ₂ Φ : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (ha_cont : ContinuousOn a (Ici 0))
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0))
    (hΦ_cont : ContinuousOn Φ (Ici 0)) :
    ContinuousOn (retardedPotential u a f Ψ₁ Ψ₂ Φ) (Ici 0) :=
  (ha_cont.add (continuousOn_integral_comp_Ici (hΨ₁_cont.mul hu_cont) hf_cont hf0)).add
    (continuousOn_integral_comp_Ici (hΨ₂_cont.mul hΦ_cont) hf_cont hf0)

private lemma retardedPotential_zero {u a f Ψ₁ Ψ₂ Φ : ℝ → ℝ}
    (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) (hfle : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) :
    retardedPotential u a f Ψ₁ Ψ₂ Φ 0 = a 0 := by
  simp [retardedPotential, f_zero_eq_zero hf0 hfle]

private lemma monotoneOn_retardedPotential {u a f Ψ₁ Ψ₂ Φ : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (ha_mono : MonotoneOn a (Ici 0)) (hf_mono : MonotoneOn f (Ici 0))
    (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΦ_cont : ContinuousOn Φ (Ici 0)) (hΦ_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Φ δ) :
    MonotoneOn (retardedPotential u a f Ψ₁ Ψ₂ Φ) (Ici 0) :=
  (ha_mono.add (monotoneOn_integral_comp_Ici (hΨ₁_cont.mul hu_cont)
    (fun θ hθ ↦ mul_nonneg (hΨ₁_nonneg θ hθ) (hu_nonneg θ hθ)) hf_mono hf0)).add
    (monotoneOn_integral_comp_Ici (hΨ₂_cont.mul hΦ_cont)
      (fun θ hθ ↦ mul_nonneg (hΨ₂_nonneg θ hθ) (hΦ_nonneg θ hθ)) hf_mono hf0)

private lemma one_le_retardedPotential {u a f Ψ₁ Ψ₂ Φ : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (ha_mono : MonotoneOn a (Ici 0)) (ha1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf_mono : MonotoneOn f (Ici 0)) (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hfle : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΦ_cont : ContinuousOn Φ (Ici 0)) (hΦ_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Φ δ)
    {δ : ℝ} (hδ : δ ∈ Ici (0 : ℝ)) :
    1 ≤ retardedPotential u a f Ψ₁ Ψ₂ Φ δ := by
  have hmono := monotoneOn_retardedPotential hu_cont hu_nonneg ha_mono hf_mono hf0
    hΨ₁_cont hΨ₁_nonneg hΨ₂_cont hΨ₂_nonneg hΦ_cont hΦ_nonneg
  calc
    (1 : ℝ) ≤ a 0 := ha1 0 self_mem_Ici
    _ = retardedPotential u a f Ψ₁ Ψ₂ Φ 0 := (retardedPotential_zero hf0 hfle).symm
    _ ≤ retardedPotential u a f Ψ₁ Ψ₂ Φ δ := hmono self_mem_Ici hδ hδ

private lemma hasDerivWithinAt_retardedPotential {u a f Ψ₁ Ψ₂ Φ : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (ha_diff : ContDiffOn ℝ 1 a (Ici 0))
    (hf_diff : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0))
    (hΦ_cont : ContinuousOn Φ (Ici 0)) {δ : ℝ} (hδ : δ ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (retardedPotential u a f Ψ₁ Ψ₂ Φ)
      (derivWithin a (Ici 0) δ + derivWithin f (Ici 0) δ * Ψ₁ (f δ) * u (f δ) +
        derivWithin f (Ici 0) δ * Ψ₂ (f δ) * Φ (f δ)) (Ici 0) δ := by
  have hda := hasDerivWithinAt_Ici_of_contDiffOn ha_diff hδ
  have hd1 := hasDerivWithinAt_integral_comp_Ici (hΨ₁_cont.mul hu_cont) hf_diff hf0 hδ
  have hd2 := hasDerivWithinAt_integral_comp_Ici (hΨ₂_cont.mul hΦ_cont) hf_diff hf0 hδ
  exact ((hda.add hd1).add hd2).congr_deriv (by simp only [Pi.mul_apply]; ring)

private lemma u_le_mul_zeta_retardedPotential {u u' a f Ψ₁ Ψ₂ Φ : ℝ → ℝ} {γ₁ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu'_cont : ContinuousOn u' (Ici 0))
    (hu'_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u' δ) (hu0 : u 0 = 0)
    (hu_deriv : ∀ δ ∈ Ioi (0 : ℝ), HasDerivAt u (u' δ) δ)
    (hv_mono : MonotoneOn (retardedPotential u a f Ψ₁ Ψ₂ Φ) (Ici 0))
    (hv_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ retardedPotential u a f Ψ₁ Ψ₂ Φ δ)
    (hγ₁ : 1 ≤ γ₁) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), (u' δ) ^ γ₁ ≤ retardedPotential u a f Ψ₁ Ψ₂ Φ δ)
    {δ : ℝ} (hδ : δ ∈ Ici (0 : ℝ)) :
    u δ ≤ δ * (zeta1 γ₁ κ * retardedPotential u a f Ψ₁ Ψ₂ Φ δ + zeta2 γ₁ κ) := by
  have hδ0 : 0 ≤ δ := hδ
  have hγ₁_pos : 0 < γ₁ := zero_lt_one.trans_le hγ₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ0
    (hu_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hu_deriv s hs.1)
    ((hu'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hδ0)
  have hint_le : (∫ s in (0 : ℝ)..δ, u' s) ≤
      ∫ s in (0 : ℝ)..δ, (zeta1 γ₁ κ * retardedPotential u a f Ψ₁ Ψ₂ Φ δ + zeta2 γ₁ κ) := by
    refine intervalIntegral.integral_mono_on hδ0
      ((hu'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hδ0)
      intervalIntegrable_const fun s hs ↦ ?_
    have hrp1 : ((u' s) ^ γ₁) ^ (1 / γ₁) ≤ (retardedPotential u a f Ψ₁ Ψ₂ Φ s) ^ (1 / γ₁) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (hu'_nonneg s hs.1) γ₁)
        (hineq s hs.1) (one_div_nonneg.mpr hγ₁_pos.le)
    rw [one_div, Real.rpow_rpow_inv (hu'_nonneg s hs.1) hγ₁_pos.ne'] at hrp1
    have hrp2 := rpow_inv_le_zeta1_zeta2 (hv_nonneg s hs.1) hγ₁ hκ
    rw [one_div] at hrp2
    have hvm := mul_le_mul_of_nonneg_left (hv_mono hs.1 hδ hs.2) (zeta1_nonneg hγ₁_pos hκ)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  rw [hu0, sub_zero] at hftc
  linarith

private lemma f_retardedInv_eq {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ ξ : ℝ} (hδ : 0 ≤ δ) (hξ : ξ ∈ Icc 0 (f δ)) :
    f (retardedInv f ξ) = ξ := by
  have hivt : Icc (f 0) (f δ) ⊆ f '' Icc 0 δ :=
    intermediate_value_Icc hδ (hf_cont.mono Icc_subset_Ici_self)
  rw [hf0] at hivt
  rcases hivt hξ with ⟨s, hs, rfl⟩
  rw [retardedInv_apply_eq hf_strict hs.1]

private lemma integral_comp_f_deriv_eq_retardedInv {f H : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hH : ContinuousOn H (Icc 0 (f δ))) :
    (∫ s in (0 : ℝ)..δ, H (f s) * derivWithin f (Ici 0) s) = ∫ θ in (0 : ℝ)..f δ, H θ := by
  simpa using integral_mul_comp_f_deriv_eq_integral_retardedInv hf hf_strict hf0 hδ
    (continuousOn_const (c := (1 : ℝ))) hH

private lemma integral_tail_comp_f_deriv_eq_retardedInv {f H : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ s : ℝ} (hs : s ∈ Icc 0 δ) (hH : ContinuousOn H (Icc 0 (f δ))) :
    (∫ τ in s..δ, H (f τ) * derivWithin f (Ici 0) τ) = ∫ θ in f s..f δ, H θ := by
  have hδ : 0 ≤ δ := hs.1.trans hs.2
  have hfs0 : 0 ≤ f s := hf0 ▸ hf_strict.monotoneOn self_mem_Ici hs.1 hs.1
  have hfsδ : f s ≤ f δ := hf_strict.monotoneOn hs.1 hδ hs.2
  have hH_cont : ContinuousOn (fun τ ↦ H (f τ) * derivWithin f (Ici 0) τ) (Icc 0 δ) := by
    refine (hH.comp (hf.continuousOn.mono Icc_subset_Ici_self) fun τ hτ ↦ ?_).mul
      ((continuousOn_derivWithin_Ici hf).mono Icc_subset_Ici_self)
    exact ⟨hf0 ▸ hf_strict.monotoneOn self_mem_Ici hτ.1 hτ.1, hf_strict.monotoneOn hτ.1 hδ hτ.2⟩
  have hsub1 : (∫ τ in s..δ, H (f τ) * derivWithin f (Ici 0) τ) =
      (∫ τ in (0 : ℝ)..δ, H (f τ) * derivWithin f (Ici 0) τ) -
        ∫ τ in (0 : ℝ)..s, H (f τ) * derivWithin f (Ici 0) τ :=
    (intervalIntegral.integral_interval_sub_left
      (hH_cont.intervalIntegrable_of_Icc (μ := volume) hδ)
      ((hH_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc
        (μ := volume) hs.1)).symm
  have hsub2 : (∫ θ in f s..f δ, H θ) =
      (∫ θ in (0 : ℝ)..f δ, H θ) - ∫ θ in (0 : ℝ)..f s, H θ :=
    (intervalIntegral.integral_interval_sub_left
      (hH.intervalIntegrable_of_Icc (μ := volume) (hfs0.trans hfsδ))
      ((hH.mono (Icc_subset_Icc_right hfsδ)).intervalIntegrable_of_Icc
        (μ := volume) hfs0)).symm
  rw [hsub1, hsub2, integral_comp_f_deriv_eq_retardedInv hf hf_strict hf0 hδ hH,
    integral_comp_f_deriv_eq_retardedInv hf hf_strict hf0 hs.1
      (hH.mono (Icc_subset_Icc_right hfsδ))]

private lemma continuousOn_tail_integral_Icc {A : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ContinuousOn A (Icc 0 δ)) :
    ContinuousOn (fun s ↦ ∫ τ in s..δ, A τ) (Icc 0 δ) := by
  have hpA : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, A τ) (Icc 0 δ) :=
    uIcc_of_le hδ ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hδ ▸ hA.integrableOn_Icc)
  refine ((continuousOn_const (c := ∫ τ in (0 : ℝ)..δ, A τ)).sub hpA).congr fun s hs ↦ ?_
  exact (intervalIntegral.integral_interval_sub_left
    (hA.intervalIntegrable_of_Icc (μ := volume) hδ)
    ((hA.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)).symm

private lemma continuousOn_tail_comp_integral_Icc {f H : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hH : ContinuousOn H (Icc 0 (f δ))) :
    ContinuousOn (fun s ↦ ∫ θ in f s..f δ, H θ) (Icc 0 δ) := by
  have hfδ0 : 0 ≤ f δ := hf0 ▸ hf_strict.monotoneOn self_mem_Ici hδ hδ
  have hf_map : MapsTo f (Icc 0 δ) (Icc 0 (f δ)) := fun s hs ↦
    ⟨hf0 ▸ hf_strict.monotoneOn self_mem_Ici hs.1 hs.1, hf_strict.monotoneOn hs.1 hδ hs.2⟩
  exact (continuousOn_tail_integral_Icc hfδ0 hH).comp
    (hf.continuousOn.mono Icc_subset_Ici_self) hf_map

/-- Change-of-variables transfer for exponential integrating factors splitting into direct `[0, δ]`
and delayed `[0, f δ]` parts. -/
lemma retarded_inv_sum_transfer {f B G Ba Ga Bf Gf : ℝ → ℝ}
    (hf_diff : ContDiffOn ℝ 1 f (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hBa : ContinuousOn Ba (Icc 0 δ)) (hGa : ContinuousOn Ga (Icc 0 δ))
    (hBf : ContinuousOn Bf (Icc 0 (f δ))) (hGf : ContinuousOn Gf (Icc 0 (f δ)))
    (hB_eq : ∀ s ∈ Icc 0 δ, B s = Ba s + Bf (f s) * derivWithin f (Ici 0) s)
    (hG_eq : ∀ s ∈ Icc 0 δ, G s = Ga s + Gf (f s) * derivWithin f (Ici 0) s) :
    (∫ s in (0 : ℝ)..δ, B s) =
      ((∫ s in (0 : ℝ)..δ, Ba s) + ∫ θ in (0 : ℝ)..f δ, Bf θ) ∧
    (∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ)) =
      ((∫ s in (0 : ℝ)..δ, Ga s * Real.exp ((∫ τ in s..δ, Ba τ) + ∫ θ in f s..f δ, Bf θ)) +
      ∫ ξ in (0 : ℝ)..f δ, Gf ξ *
        Real.exp ((∫ τ in retardedInv f ξ..δ, Ba τ) + ∫ θ in ξ..f δ, Bf θ)) := by
  let f' := derivWithin f (Ici 0)
  have hf_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ f s :=
    fun s hs ↦ hf0 ▸ hf_strict.monotoneOn self_mem_Ici hs hs
  have hf_map : MapsTo f (Icc 0 δ) (Icc 0 (f δ)) := fun s hs ↦
    ⟨hf_nonneg s hs.1, hf_strict.monotoneOn hs.1 hδ hs.2⟩
  have hBf_comp : ContinuousOn (fun s ↦ Bf (f s) * f' s) (Icc 0 δ) :=
    (hBf.comp (hf_diff.continuousOn.mono Icc_subset_Ici_self) hf_map).mul
      ((continuousOn_derivWithin_Ici hf_diff).mono Icc_subset_Ici_self)
  have hGf_comp : ContinuousOn (fun s ↦ Gf (f s) * f' s) (Icc 0 δ) :=
    (hGf.comp (hf_diff.continuousOn.mono Icc_subset_Ici_self) hf_map).mul
      ((continuousOn_derivWithin_Ici hf_diff).mono Icc_subset_Ici_self)
  have hB_split : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc 0 δ → t₂ ∈ Icc 0 δ →
      (∫ τ in t₁..t₂, B τ) = (∫ τ in t₁..t₂, Ba τ) + ∫ τ in t₁..t₂, Bf (f τ) * f' τ := by
    intro t₁ t₂ ht₁ ht₂
    have hcongr : (∫ τ in t₁..t₂, B τ) = ∫ τ in t₁..t₂, (Ba τ + Bf (f τ) * f' τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ hB_eq τ (uIcc_subset_Icc ht₁ ht₂ hτ)
    rw [hcongr, intervalIntegral.integral_add
      ((hBa.mono (uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable)
      ((hBf_comp.mono (uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable)]
  refine ⟨?_, ?_⟩
  · rw [hB_split 0 δ ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩,
      integral_comp_f_deriv_eq_retardedInv hf_diff hf_strict hf0 hδ hBf]
  let E : ℝ → ℝ := fun s ↦ Real.exp ((∫ τ in s..δ, Ba τ) + ∫ θ in f s..f δ, Bf θ)
  have hE_cont : ContinuousOn E (Icc 0 δ) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_tail_integral_Icc hδ hBa).add
        (continuousOn_tail_comp_integral_Icc hf_diff hf_strict hf0 hδ hBf))
  have hsplit : (∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ)) =
      ∫ s in (0 : ℝ)..δ, (Ga s * E s + E s * (Gf (f s) * f' s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hδ] at hs
    rw [hG_eq s hs, hB_split s δ hs ⟨hδ, le_rfl⟩,
      integral_tail_comp_f_deriv_eq_retardedInv hf_diff hf_strict hf0 hs hBf]
    dsimp only [E]; ring
  have hadd_int := intervalIntegral.integral_add
    ((hGa.mul hE_cont).intervalIntegrable_of_Icc (μ := volume) hδ)
    ((hE_cont.mul hGf_comp).intervalIntegrable_of_Icc (μ := volume) hδ)
  have hmul_eq : (∫ s in (0 : ℝ)..δ, E s * (Gf (f s) * f' s)) =
      ∫ s in (0 : ℝ)..δ, E s * Gf (f s) * f' s :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  dsimp only [Pi.mul_apply] at hadd_int
  rw [hsplit, hadd_int, hmul_eq, integral_mul_comp_f_deriv_eq_integral_retardedInv
    hf_diff hf_strict hf0 hδ hE_cont hGf]
  congr 1
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le (hf_nonneg δ hδ)] at hξ
  dsimp only [E]
  rw [f_retardedInv_eq hf_diff.continuousOn hf_strict hf0 hδ hξ]
  ring

/-- Linear upper bound on `y ^ (q - 1)` in terms of `y ^ q` for `0 < w₀ ≤ y` and `q > 0`. -/
lemma rpow_sub_sub_one_le_linear {y w₀ q : ℝ} (hw₀ : 0 < w₀) (hy : w₀ ≤ y) (hq : 0 < q) :
    y ^ (q - 1) ≤ max 0 ((q - 1) / q) * y ^ q +
      (if q ≤ 1 then w₀ ^ (q - 1) else 1 / q) := by
  have hy_pos : 0 < y := hw₀.trans_le hy
  by_cases hq1 : q ≤ 1
  · have hnonpos : q - 1 ≤ 0 := sub_nonpos.mpr hq1
    have hmax : max (0 : ℝ) ((q - 1) / q) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg hnonpos hq.le)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h), hmax, zero_mul, zero_add]
    exact Real.rpow_le_rpow_of_nonpos hw₀ hy hnonpos
  · push Not at hq1
    have hr_pos : 0 < q - 1 := sub_pos.mpr hq1
    have hmax : max (0 : ℝ) ((q - 1) / q) = (q - 1) / q :=
      max_eq_right (div_nonneg hr_pos.le hq.le)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hq1)), hmax]
    have hz := zhao_rpow_le
      (Real.rpow_nonneg hy_pos.le q) hr_pos.le (by linarith) hq.ne' zero_lt_one
    rw [← Real.rpow_mul hy_pos.le, mul_div_cancel₀ (q - 1) hq.ne'] at hz
    simp only [Real.one_rpow, mul_one] at hz
    have hcoeff : (q - (q - 1)) / q = 1 / q := by ring
    rwa [hcoeff] at hz

/-- Combined regularity, monotonicity, derivative, and linear-growth properties of
`retardedPotential u a f Ψ₁ Ψ₂ Φ`. -/
lemma retardedPotential_props {u u' a f Ψ₁ Ψ₂ Φ : ℝ → ℝ} {γ₁ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hu'_cont : ContinuousOn u' (Ici 0)) (hu'_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u' δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (ha_diff : ContDiffOn ℝ 1 a (Ici 0)) (hf_diff : ContDiffOn ℝ 1 f (Ici 0))
    (ha_mono : MonotoneOn a (Ici 0)) (hf_mono : MonotoneOn f (Ici 0))
    (ha1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) (hfle : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hu0 : u 0 = 0) (hu_deriv : ∀ δ ∈ Ioi (0 : ℝ), HasDerivAt u (u' δ) δ)
    (hΦ_cont : ContinuousOn Φ (Ici 0)) (hΦ_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Φ δ)
    (hγ₁ : 1 ≤ γ₁) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ), (u' δ) ^ γ₁ ≤ retardedPotential u a f Ψ₁ Ψ₂ Φ δ) :
    let v := retardedPotential u a f Ψ₁ Ψ₂ Φ
    let a' := derivWithin a (Ici 0)
    let f' := derivWithin f (Ici 0)
    let v' := fun s ↦ a' s + f' s * Ψ₁ (f s) * u (f s) + f' s * Ψ₂ (f s) * Φ (f s)
    ContinuousOn v (Ici 0) ∧ MonotoneOn v (Ici 0) ∧
      (∀ s ∈ Ici (0 : ℝ), 1 ≤ v s) ∧ (∀ s ∈ Ici (0 : ℝ), 0 ≤ v s) ∧ v 0 = a 0 ∧
      (∀ s ∈ Ici (0 : ℝ), u s ≤ s * (zeta1 γ₁ κ * v s + zeta2 γ₁ κ)) ∧
      ContinuousOn a' (Ici 0) ∧ ContinuousOn f' (Ici 0) ∧
      (∀ s ∈ Ici (0 : ℝ), 0 ≤ a' s) ∧ (∀ s ∈ Ici (0 : ℝ), 0 ≤ f' s) ∧
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' s) (Ici 0) s) := by
  have hv_mono := monotoneOn_retardedPotential hu_cont hu_nonneg ha_mono hf_mono hf0
    hΨ₁_cont hΨ₁_nonneg hΨ₂_cont hΨ₂_nonneg hΦ_cont hΦ_nonneg
  have hv_ge_one : ∀ s ∈ Ici (0 : ℝ), 1 ≤ retardedPotential u a f Ψ₁ Ψ₂ Φ s := fun s hs ↦
    one_le_retardedPotential hu_cont hu_nonneg ha_mono ha1 hf_mono hf0 hfle
      hΨ₁_cont hΨ₁_nonneg hΨ₂_cont hΨ₂_nonneg hΦ_cont hΦ_nonneg hs
  have hv_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ retardedPotential u a f Ψ₁ Ψ₂ Φ s :=
    fun s hs ↦ zero_le_one.trans (hv_ge_one s hs)
  exact ⟨continuousOn_retardedPotential hu_cont ha_diff.continuousOn hf_diff.continuousOn hf0
      hΨ₁_cont hΨ₂_cont hΦ_cont,
    hv_mono, hv_ge_one, hv_nonneg, retardedPotential_zero hf0 hfle,
    fun s hs ↦ u_le_mul_zeta_retardedPotential hu_cont hu'_cont hu'_nonneg hu0 hu_deriv
      hv_mono hv_nonneg hγ₁ hκ hineq hs,
    continuousOn_derivWithin_Ici ha_diff, continuousOn_derivWithin_Ici hf_diff,
    fun s hs ↦ derivWithin_Ici_nonneg_of_monotoneOn ha_diff ha_mono hs,
    fun s hs ↦ derivWithin_Ici_nonneg_of_monotoneOn hf_diff hf_mono hs,
    fun s hs ↦ hasDerivWithinAt_retardedPotential hu_cont ha_diff hf_diff hf0
      hΨ₁_cont hΨ₂_cont hΦ_cont hs⟩

end RetardedHelpers

end

end Papers.arxiv_2310_06053
