/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Glendinning, S. John Hogan, Martin
   Homer, Mike R. Jeffrey, Robert Szalai, "Uncountably many cases of Filippov's sewed focus",
   arXiv:2306.09743v1, https://arxiv.org/abs/2306.09743v1, DOI:
   https://doi.org/10.1007/s00332-023-09910-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2306_09743.ArcUniqueness
public import Papers.arxiv_2306_09743.SewedFocus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_09743.ForwardUniqueness
import Papers.arxiv_2306_09743.ZeroSetRealization

/-!
# Prescribed Periodic-Orbit Sets (`thm:remarkable`)

Formalizes Theorem `thm:remarkable` (`sewedfocusv6.tex:512-566`): for any symmetric compact subset
`E ⊆ ℝ` (`-E = E`) not containing `0` and any regularity order `k : ℕ∞` with `1 ≤ k`, there exists
a `C^k_*` Filippov system with an isolated type 3 singularity (in fact a strong forward sewed
focus) such that `(x₀, 0)` lies on a periodic crossing orbit if and only if `x₀ ∈ E`.

The proof builds `V(x) = -x² + ε x² f_E(x)` using the global-bound odd realization `f_E` from
`exists_odd_contDiff_zero_iff` with `ε = (2 C₀ + C₁ + 1)⁻¹` so `x V'(x) ≤ -x²` globally on `ℝ`.
Sufficiency constructs explicit `4|x₀|`-periodic crossing orbits for `x₀ ∈ E`, while necessity
uses a global piecewise-analytic Lyapunov functional `potLyap V` that is globally antitone along
every piecewise crossing solution and drops strictly across every crossing `(x, 0)` with
`x ∉ E ∪ {0}`.

Also derives uncountable realization and pairwise non-homeomorphic finite realizations, and
documents why the unscaled formula Eq. (23) (`sewedfocusv6.tex:517`) fails without `ε`.

## Main declarations

* `thm_remarkable`: prescribed periodic-orbit set realization for any symmetric compact
  `E ⊆ ℝ \ {0}` and `1 ≤ k ≤ ∞`.
* `thm_remarkable_uncountably_many`: uncountably many distinct periodic-orbit sets realized
  among `C^k_*` isolated sewed-focus systems.
* `thm_remarkable_infinitely_many_nonhomeomorphic`: infinitely many pairwise non-homeomorphic
  periodic-orbit intersection sets (`Nat.card = 2n`) realized by `C^k_*` isolated sewed focuses.
* `unscaledCounterexampleF`, `unscaledAbovenewField`,
  `unscaledAbovenew_qPlus_changes_sign`, `unscaledAbovenew_not_upperArcConnects`: disproofs showing
  why unscaled Eq. (23) fails sign preservation on complementary intervals `J_i` and
  fails `UpperArcConnects` at `E = {-1, 1}` when `f_E` is not scaled small.

## Source correspondence

* Section 4, Theorem `thm:remarkable` and Eq. (23) of
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

* Equation (23) (`sewedfocusv6.tex:517`) omits a small amplitude factor `ε > 0` in
  `Q⁺(x, y) = -2x + x² f_E'(x) + 2x f_E(x)`. Because Lemma `fc` only fixes the zero set and
  smoothness of `f_E` without bounding `2|f_E(x)| + |x f_E'(x)|`, unscaled `Q⁺(x, 0)` can change
  sign on bounded complementary intervals `J_i` (`unscaledAbovenew_qPlus_changes_sign`),
  invalidating the no-sign-change argument (`sewedfocusv6.tex:542`) and breaking periodic-orbit
  existence at `x₀ ∈ E` (`unscaledAbovenew_not_upperArcConnects`). Rescaling `f_E` by
  `ε = (2 C₀ + C₁ + 1)⁻¹` restores global sign preservation `x Q⁺(x, 0) ≤ -x² < 0`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Pointwise

namespace Papers.arxiv_2306_09743

/-! ### 1. Potential Fields and Global Lyapunov Function -/

private noncomputable def fieldOfPot (V : ℝ → ℝ) : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := deriv V z.1
  pMinus _ := -1
  qMinus z := -2 * z.1

private noncomputable def potLyap (V : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.2 then z.2 - V z.1
  else if z.2 < 0 then z.1 ^ 2 - z.2
  else if z.1 ≤ 0 then -V z.1
  else z.1 ^ 2

private lemma potLyap_nonneg {V : ℝ → ℝ} (hV_nonpos : ∀ x : ℝ, V x ≤ 0) (z : ℝ × ℝ) :
    0 ≤ potLyap V z := by
  dsimp [potLyap]
  split_ifs
  · linarith [hV_nonpos z.1]
  · nlinarith [sq_nonneg z.1]
  · linarith [hV_nonpos z.1]
  · positivity

private lemma potLyap_eq_zero_iff {V : ℝ → ℝ} (hV0 : V 0 = 0)
    (hV_neg : ∀ x : ℝ, x ≠ 0 → V x < 0) (z : ℝ × ℝ) :
    potLyap V z = 0 ↔ z = (0, 0) := by
  constructor
  · intro hz
    dsimp [potLyap] at hz
    split_ifs at hz with h1 h2 h3
    · have hle : V z.1 ≤ 0 := by
        by_cases hx : z.1 = 0
        · rw [hx, hV0]
        · exact (hV_neg z.1 hx).le
      linarith
    · nlinarith [sq_nonneg z.1]
    · have hx : z.1 = 0 := by
        by_contra hne
        have := hV_neg z.1 hne
        linarith
      have hy : z.2 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      exact Prod.ext hx hy
    · have hx0 : z.1 = 0 := sq_eq_zero_iff.mp hz
      linarith [not_le.mp h3]
  · rintro rfl
    simp [potLyap, hV0]

private lemma tendsto_potLyap_zero {V : ℝ → ℝ} (hV_cont : Continuous V) (hV0 : V 0 = 0)
    (hV_nonpos : ∀ x : ℝ, V x ≤ 0) :
    Tendsto (potLyap V) (𝓝 (0, 0)) (𝓝 0) := by
  let g : ℝ × ℝ → ℝ := fun z ↦ |z.2| + (-V z.1 + z.1 ^ 2)
  have hg : Tendsto g (𝓝 (0, 0)) (𝓝 0) := by
    have hc : Continuous g :=
      continuous_snd.abs.add ((hV_cont.comp continuous_fst).neg.add (continuous_fst.pow 2))
    simpa [g, hV0] using (hc.continuousAt (x := (0, 0))).tendsto
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun z ↦ norm_nonneg _) (fun z ↦ ?_) hg
  rw [Real.norm_of_nonneg (potLyap_nonneg hV_nonpos z)]
  have hVn : 0 ≤ -V z.1 := by linarith [hV_nonpos z.1]
  have hx2 : 0 ≤ z.1 ^ 2 := sq_nonneg z.1
  dsimp [potLyap, g]
  split_ifs with h1 h2
  · rw [abs_of_pos h1]; linarith
  · rw [abs_of_neg h2]; linarith
  · linarith [abs_nonneg z.2]
  · linarith [abs_nonneg z.2]

private lemma antitoneOn_of_locally_antitone {g : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hloc : ∀ t ∈ Icc a b, ∃ δ > 0, AntitoneOn g (Ioo (t - δ) (t + δ))) :
    AntitoneOn g (Icc a b) := by
  intro x hx y hy hxy
  let S : Set ℝ := {s ∈ Icc x b | AntitoneOn g (Icc x s)}
  have hxS : x ∈ S := ⟨⟨le_rfl, hx.2⟩, fun u hu v hv _ ↦ by
    have : u = v := le_antisymm (hu.2.trans hv.1) (hv.2.trans hu.1)
    rw [this]⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2⟩
  let s₁ := sSup S
  have hs₁_ge : x ≤ s₁ := le_csSup hS_bdd hxS
  have hs₁_le : s₁ ≤ b := csSup_le ⟨x, hxS⟩ fun _ hs ↦ hs.1.2
  have hs₁_mem : s₁ ∈ Icc a b := ⟨hx.1.trans hs₁_ge, hs₁_le⟩
  obtain ⟨δ, hδ, hanti_loc⟩ := hloc s₁ hs₁_mem
  have hs₁_in : AntitoneOn g (Icc x s₁) := by
    rcases eq_or_lt_of_le hs₁_ge with heq | hlt
    · exact fun u hu v hv _ ↦ by
        have : u = v := le_antisymm (hu.2.trans (heq ▸ hv.1)) (hv.2.trans (heq ▸ hu.1))
        rw [this]
    · obtain ⟨s₀, hs₀S, hs₀_gt⟩ := exists_lt_of_lt_csSup ⟨x, hxS⟩ (by linarith : s₁ - δ / 2 < s₁)
      have hs₀_le : s₀ ≤ s₁ := le_csSup hS_bdd hs₀S
      have hs₀_oo : s₀ ∈ Ioo (s₁ - δ) (s₁ + δ) := ⟨by linarith, by linarith⟩
      intro u hu v hv huv
      rcases le_total v s₀ with hvs | hsv
      · exact hs₀S.2 ⟨hu.1, huv.trans hvs⟩ ⟨hv.1, hvs⟩ huv
      · rcases le_or_gt s₀ u with hus | hus
        · exact hanti_loc ⟨by linarith [hus, hs₀_oo.1], by linarith [hv.2]⟩
            ⟨by linarith [hv.1, hs₀_oo.1], by linarith [hv.2]⟩ huv
        · have h1 : g s₀ ≤ g u := hs₀S.2 ⟨hu.1, hus.le⟩ ⟨hs₀S.1.1, le_rfl⟩ hus.le
          have h2 : g v ≤ g s₀ := hanti_loc hs₀_oo
            ⟨by linarith [hsv, hs₀_oo.1], by linarith [hv.2]⟩ hsv
          exact h2.trans h1
  have hs₁_eq : s₁ = b := by
    by_contra hne
    have hs₁_lt : s₁ < b := lt_of_le_of_ne hs₁_le hne
    let s₂ := min b (s₁ + δ / 2)
    have hs₁_lt_s₂ : s₁ < s₂ := lt_min hs₁_lt (by linarith)
    have hs₂_sub : s₂ ≤ s₁ + δ / 2 := min_le_right _ _
    have hs₂_S : s₂ ∈ S := by
      refine ⟨⟨hs₁_ge.trans hs₁_lt_s₂.le, min_le_left _ _⟩, fun u hu v hv huv ↦ ?_⟩
      rcases le_total v s₁ with hvs | hsv
      · exact hs₁_in ⟨hu.1, huv.trans hvs⟩ ⟨hv.1, hvs⟩ huv
      · rcases le_or_gt s₁ u with hus | hus
        · exact hanti_loc ⟨by linarith, by linarith [hv.2, hs₂_sub]⟩
            ⟨by linarith, by linarith [hv.2, hs₂_sub]⟩ huv
        · have h1 : g s₁ ≤ g u := hs₁_in ⟨hu.1, hus.le⟩ ⟨hs₁_ge, le_rfl⟩ hus.le
          have h2 : g v ≤ g s₁ := hanti_loc ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith [hv.2, hs₂_sub]⟩ hsv
          exact h2.trans h1
    exact absurd (le_csSup hS_bdd hs₂_S) (not_le_of_gt hs₁_lt_s₂)
  rw [hs₁_eq] at hs₁_in
  exact hs₁_in ⟨le_rfl, hx.2⟩ ⟨hxy, hy.2⟩ hxy

private lemma eq_of_Ioo_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Ioo a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, g u = g v := by
  intro u hu v hv
  wlog hle : u ≤ v generalizing u v
  · exact (this v hv u hu (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hsub : Icc u v ⊆ Ioo a b := fun s hs ↦ ⟨hu.1.trans_le hs.1, hs.2.trans_lt hv.2⟩
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt (hcont.mono hsub)
      fun s hs ↦ hd s (hsub (Ioo_subset_Icc_self hs))
    rcases div_eq_zero_iff.mp hslope.symm with h0 | h0
    · linarith
    · exfalso; linarith

private lemma const_sign_of_Ioo_ne_zero {h : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn h (Ioo a b))
    (hne : ∀ s ∈ Ioo a b, h s ≠ 0) :
    (∀ s ∈ Ioo a b, 0 < h s) ∨ (∀ s ∈ Ioo a b, h s < 0) := by
  by_cases hemp : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hemp
    rcases lt_or_gt_of_ne (hne s₀ hs₀) with hlt | hgt
    · right
      intro s hs
      by_contra hge
      have hge' : 0 ≤ h s := not_lt.mp hge
      rcases le_total s₀ s with hle | hle
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hle
          (hcont.mono (Icc_subset_Ioo hs₀.1 hs.2)) ⟨hlt.le, hge'⟩
        exact hne w ⟨hs₀.1.trans_le hw.1, hw.2.trans_lt hs.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hle
          (hcont.mono (Icc_subset_Ioo hs.1 hs₀.2)) ⟨hlt.le, hge'⟩
        exact hne w ⟨hs.1.trans_le hw.1, hw.2.trans_lt hs₀.2⟩ hw0
    · left
      intro s hs
      by_contra hle
      have hle' : h s ≤ 0 := not_lt.mp hle
      rcases le_total s s₀ with hle'' | hle''
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hle''
          (hcont.mono (Icc_subset_Ioo hs.1 hs₀.2)) ⟨hle', hgt.le⟩
        exact hne w ⟨hs.1.trans_le hw.1, hw.2.trans_lt hs₀.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hle''
          (hcont.mono (Icc_subset_Ioo hs₀.1 hs.2)) ⟨hle', hgt.le⟩
        exact hne w ⟨hs₀.1.trans_le hw.1, hw.2.trans_lt hs.2⟩ hw0
  · left
    intro s hs
    exact False.elim (hemp ⟨s, hs⟩)

private lemma hasDerivAt_fst_comp {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun τ ↦ (γ τ).1) v.1 s := by
  convert (hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s h <;> rfl

private lemma hasDerivAt_snd_comp {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun τ ↦ (γ τ).2) v.2 s := by
  convert (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s h <;> rfl

private lemma locally_antitone_potLyap_off_zero {V : ℝ → ℝ} {E : Set ℝ}
    (hV_cd : ContDiff ℝ 2 V)
    (hV_deriv_sign : ∀ x : ℝ, x ≠ 0 → x * deriv V x < 0)
    (hV_neg_le : ∀ x < 0, -V x ≤ x ^ 2 ∧ (x ∉ E → -V x < x ^ 2))
    (hV_pos_ge : ∀ x > 0, x ^ 2 ≤ -V x ∧ (x ∉ E → x ^ 2 < -V x))
    {γ : ℝ → ℝ × ℝ} (hγ : IsPiecewiseCrossingSol (fieldOfPot V) univ γ) :
    (∀ t : ℝ, γ t ≠ (0, 0) → ∃ δ > 0, AntitoneOn (potLyap V ∘ γ) (Ioo (t - δ) (t + δ))) ∧
    (∀ t : ℝ, (γ t).2 = 0 → (γ t).1 ≠ 0 → (γ t).1 ∉ E →
      ∃ δ > 0, potLyap V (γ (t + δ / 2)) < potLyap V (γ (t - δ / 2))) := by
  have hcont : Continuous γ := continuousOn_univ.mp hγ.1
  have hy_cont : Continuous (fun s ↦ (γ s).2) := continuous_snd.comp hcont
  have hdiffV : Differentiable ℝ V := hV_cd.differentiable (by norm_num)
  have hu : ∀ s, 0 < (γ s).2 → HasDerivAt γ ((fieldOfPot V).upperVec (γ s)) s := fun s hs ↦
    hasDerivWithinAt_univ.mp (hγ.2.1 s (mem_univ s) hs)
  have hl : ∀ s, (γ s).2 < 0 → HasDerivAt γ ((fieldOfPot V).lowerVec (γ s)) s := fun s hs ↦
    hasDerivWithinAt_univ.mp (hγ.2.2.1 s (mem_univ s) hs)
  have hconst_up : ∀ {a b : ℝ}, (∀ s ∈ Ioo a b, 0 < (γ s).2) →
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, potLyap V (γ u) = potLyap V (γ v) := by
    intro a b hpos u hu_mem v hv_mem
    let g : ℝ → ℝ := fun s ↦ (γ s).2 - V (γ s).1
    have hcont_g : ContinuousOn g (Ioo a b) :=
      ((continuous_snd.comp hcont).sub
        (hdiffV.continuous.comp (continuous_fst.comp hcont))).continuousOn
    have hdg : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
      have hds := hu s (hpos s hs)
      have hd1 : HasDerivAt (fun τ ↦ (γ τ).1) 1 s := hasDerivAt_fst_comp hds
      have hd2 : HasDerivAt (fun τ ↦ (γ τ).2) (deriv V (γ s).1) s := hasDerivAt_snd_comp hds
      have hdV := (hdiffV (γ s).1).hasDerivAt.comp s hd1
      simpa [g] using (hd2.fun_sub hdV).congr_deriv (by ring)
    have hguv := eq_of_Ioo_hasDerivAt_zero hcont_g hdg u hu_mem v hv_mem
    have hpu : potLyap V (γ u) = g u := by simp [potLyap, hpos u hu_mem, g]
    have hpv : potLyap V (γ v) = g v := by simp [potLyap, hpos v hv_mem, g]
    rw [hpu, hpv, hguv]
  have hconst_lo : ∀ {a b : ℝ}, (∀ s ∈ Ioo a b, (γ s).2 < 0) →
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, potLyap V (γ u) = potLyap V (γ v) := by
    intro a b hneg u hu_mem v hv_mem
    let g : ℝ → ℝ := fun s ↦ (γ s).1 ^ 2 - (γ s).2
    have hcont_g : ContinuousOn g (Ioo a b) :=
      (((continuous_fst.comp hcont).pow 2).sub (continuous_snd.comp hcont)).continuousOn
    have hdg : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
      have hds := hl s (hneg s hs)
      have hd1 : HasDerivAt (fun τ ↦ (γ τ).1) (-1) s := hasDerivAt_fst_comp hds
      have hd2 : HasDerivAt (fun τ ↦ (γ τ).2) (-2 * (γ s).1) s := hasDerivAt_snd_comp hds
      exact ((hd1.pow 2).fun_sub hd2).congr_deriv (by ring)
    have hguv := eq_of_Ioo_hasDerivAt_zero hcont_g hdg u hu_mem v hv_mem
    have hpu : potLyap V (γ u) = g u := by
      simp [potLyap, (hneg u hu_mem).not_gt, hneg u hu_mem, g]
    have hpv : potLyap V (γ v) = g v := by
      simp [potLyap, (hneg v hv_mem).not_gt, hneg v hv_mem, g]
    rw [hpu, hpv, hguv]
  have hcross_data : ∀ t : ℝ, (γ t).2 = 0 → (γ t).1 ≠ 0 →
      ∃ δ > 0, (∀ s ∈ Ioo (t - δ) (t + δ), s ≠ t → (γ s).2 ≠ 0) ∧
        (((γ t).1 < 0 →
          (∀ s ∈ Ioo (t - δ) t, potLyap V (γ s) = (γ t).1 ^ 2) ∧
          potLyap V (γ t) = -V (γ t).1 ∧
          (∀ s ∈ Ioo t (t + δ), potLyap V (γ s) = -V (γ t).1)) ∧
         (0 < (γ t).1 →
          (∀ s ∈ Ioo (t - δ) t, potLyap V (γ s) = -V (γ t).1) ∧
          potLyap V (γ t) = (γ t).1 ^ 2 ∧
          (∀ s ∈ Ioo t (t + δ), potLyap V (γ s) = (γ t).1 ^ 2))) := by
    intro t hy0 hx0
    have hne0 : γ t ≠ (0, 0) := fun h ↦ hx0 (congrArg Prod.fst h)
    obtain ⟨ε₁, hε₁, hloc⟩ := hγ.2.2.2 t (mem_univ t) hy0 hne0
    have hcont_x : ContinuousAt (fun s ↦ (γ s).1) t := (continuous_fst.comp hcont).continuousAt
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · obtain ⟨ε₂, hε₂, hsub_x⟩ := Metric.mem_nhds_iff.mp (hcont_x.eventually (Iio_mem_nhds hxn))
      let δ := min ε₁ ε₂
      have hδ : 0 < δ := lt_min hε₁ hε₂
      have hnz : ∀ s ∈ Ioo (t - δ) (t + δ), s ≠ t → (γ s).2 ≠ 0 := fun s hs hst ↦
        hloc s (mem_univ s) hst (lt_of_lt_of_le (abs_lt.mpr ⟨by linarith [hs.1],
          by linarith [hs.2]⟩) (min_le_left _ _))
      have hx_neg : ∀ s ∈ Ioo (t - δ) (t + δ), (γ s).1 < 0 := fun s hs ↦
        hsub_x (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1, min_le_right ε₁ ε₂], by linarith [hs.2, min_le_right ε₁ ε₂]⟩)
      have hlo_left : ∀ s ∈ Ioo (t - δ) t, (γ s).2 < 0 := by
        rcases const_sign_of_Ioo_ne_zero hy_cont.continuousOn (fun s hs ↦
            hnz s ⟨hs.1, hs.2.trans (by linarith)⟩ hs.2.ne) with hpos | hneg
        · exfalso
          let s₀ := t - δ / 2
          have hs₀ : s₀ ∈ Ioo (t - δ) t := by dsimp [s₀]; constructor <;> linarith
          have hderiv_pos : ∀ s ∈ interior (Icc s₀ t),
              0 ≤ deriv (fun τ ↦ (γ τ).2) s := fun s hs ↦ by
            have hs' : s ∈ Ioo (t - δ) t :=
              ⟨hs₀.1.trans (interior_Icc.subset hs).1, (interior_Icc.subset hs).2⟩
            have hs_in : s ∈ Ioo (t - δ) (t + δ) := ⟨hs'.1, hs'.2.trans (by linarith)⟩
            have hd2 := hasDerivAt_snd_comp (hu s (hpos s hs'))
            rw [hd2.deriv, PlanarSwitchedField.upperVec_apply]
            have hxn' := hx_neg s hs_in
            have hprod := hV_deriv_sign (γ s).1 hxn'.ne
            dsimp [fieldOfPot]
            nlinarith
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s₀ t) hy_cont.continuousOn
            (fun s hs ↦ by
              have hs' : s ∈ Ioo (t - δ) t :=
                ⟨hs₀.1.trans (interior_Icc.subset hs).1, (interior_Icc.subset hs).2⟩
              exact (hasDerivAt_snd_comp
                (hu s (hpos s hs'))).differentiableAt.differentiableWithinAt)
            hderiv_pos
          have hle := hmono ⟨le_rfl, hs₀.2.le⟩ ⟨hs₀.2.le, le_rfl⟩ hs₀.2.le
          linarith [hpos s₀ hs₀, hy0]
        · exact hneg
      have hup_right : ∀ s ∈ Ioo t (t + δ), 0 < (γ s).2 := by
        rcases const_sign_of_Ioo_ne_zero hy_cont.continuousOn (fun s hs ↦
            hnz s ⟨(by linarith : t - δ < t).trans hs.1, hs.2⟩ hs.1.ne') with hpos | hneg
        · exact hpos
        · exfalso
          let s₀ := t + δ / 2
          have hs₀ : s₀ ∈ Ioo t (t + δ) := by dsimp [s₀]; constructor <;> linarith
          have hderiv_pos : ∀ s ∈ interior (Icc t s₀),
              0 ≤ deriv (fun τ ↦ (γ τ).2) s := fun s hs ↦ by
            have hs' : s ∈ Ioo t (t + δ) :=
              ⟨(interior_Icc.subset hs).1, (interior_Icc.subset hs).2.trans hs₀.2⟩
            have hs_in : s ∈ Ioo (t - δ) (t + δ) := ⟨(by linarith : t - δ < t).trans hs'.1, hs'.2⟩
            have hd2 := hasDerivAt_snd_comp (hl s (hneg s hs'))
            rw [hd2.deriv, PlanarSwitchedField.lowerVec_apply]
            dsimp [fieldOfPot]
            linarith [hx_neg s hs_in]
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t s₀) hy_cont.continuousOn
            (fun s hs ↦ by
              have hs' : s ∈ Ioo t (t + δ) :=
                ⟨(interior_Icc.subset hs).1, (interior_Icc.subset hs).2.trans hs₀.2⟩
              exact (hasDerivAt_snd_comp
                (hl s (hneg s hs'))).differentiableAt.differentiableWithinAt)
            hderiv_pos
          have hle := hmono ⟨le_rfl, hs₀.1.le⟩ ⟨hs₀.1.le, le_rfl⟩ hs₀.1.le
          linarith [hneg s₀ hs₀, hy0]
      refine ⟨δ, hδ, hnz, ⟨fun _ ↦ ⟨fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩, fun h ↦ by linarith⟩⟩
      · have hlim : Tendsto (fun τ ↦ (γ τ).1 ^ 2 - (γ τ).2) (𝓝[<] t) (𝓝 ((γ t).1 ^ 2)) := by
          have hc : Continuous (fun τ ↦ (γ τ).1 ^ 2 - (γ τ).2) :=
            ((continuous_fst.comp hcont).pow 2).sub hy_cont
          simpa [hy0] using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
        have heq_left : ∀ᶠ τ in 𝓝[<] t, (fun τ ↦ (γ τ).1 ^ 2 - (γ τ).2) τ = potLyap V (γ s) := by
          filter_upwards [Ioo_mem_nhdsLT (by linarith : t - δ < t)] with τ hτ
          have h1 := hconst_lo hlo_left τ hτ s hs
          simpa [potLyap, (hlo_left τ hτ).not_gt, hlo_left τ hτ] using h1
        exact (tendsto_nhds_unique (hlim.congr' heq_left) tendsto_const_nhds).symm
      · simp [potLyap, hy0, hxn.le]
      · have hlim : Tendsto (fun τ ↦ (γ τ).2 - V (γ τ).1) (𝓝[>] t) (𝓝 (-V (γ t).1)) := by
          have hc : Continuous (fun τ ↦ (γ τ).2 - V (γ τ).1) :=
            hy_cont.sub (hdiffV.continuous.comp (continuous_fst.comp hcont))
          simpa [hy0] using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
        have heq_right : ∀ᶠ τ in 𝓝[>] t, (fun τ ↦ (γ τ).2 - V (γ τ).1) τ = potLyap V (γ s) := by
          filter_upwards [Ioo_mem_nhdsGT (by linarith : t < t + δ)] with τ hτ
          have h1 := hconst_up hup_right τ hτ s hs
          simpa [potLyap, hup_right τ hτ] using h1
        exact (tendsto_nhds_unique (hlim.congr' heq_right) tendsto_const_nhds).symm
    · obtain ⟨ε₂, hε₂, hsub_x⟩ := Metric.mem_nhds_iff.mp (hcont_x.eventually (Ioi_mem_nhds hxp))
      let δ := min ε₁ ε₂
      have hδ : 0 < δ := lt_min hε₁ hε₂
      have hnz : ∀ s ∈ Ioo (t - δ) (t + δ), s ≠ t → (γ s).2 ≠ 0 := fun s hs hst ↦
        hloc s (mem_univ s) hst (lt_of_lt_of_le (abs_lt.mpr ⟨by linarith [hs.1],
          by linarith [hs.2]⟩) (min_le_left _ _))
      have hx_pos : ∀ s ∈ Ioo (t - δ) (t + δ), 0 < (γ s).1 := fun s hs ↦
        hsub_x (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1, min_le_right ε₁ ε₂], by linarith [hs.2, min_le_right ε₁ ε₂]⟩)
      have hup_left : ∀ s ∈ Ioo (t - δ) t, 0 < (γ s).2 := by
        rcases const_sign_of_Ioo_ne_zero hy_cont.continuousOn (fun s hs ↦
            hnz s ⟨hs.1, hs.2.trans (by linarith)⟩ hs.2.ne) with hpos | hneg
        · exact hpos
        · exfalso
          let s₀ := t - δ / 2
          have hs₀ : s₀ ∈ Ioo (t - δ) t := by dsimp [s₀]; constructor <;> linarith
          have hderiv_neg : ∀ s ∈ interior (Icc s₀ t),
              deriv (fun τ ↦ (γ τ).2) s ≤ 0 := fun s hs ↦ by
            have hs' : s ∈ Ioo (t - δ) t :=
              ⟨hs₀.1.trans (interior_Icc.subset hs).1, (interior_Icc.subset hs).2⟩
            have hs_in : s ∈ Ioo (t - δ) (t + δ) := ⟨hs'.1, hs'.2.trans (by linarith)⟩
            have hd2 := hasDerivAt_snd_comp (hl s (hneg s hs'))
            rw [hd2.deriv, PlanarSwitchedField.lowerVec_apply]
            dsimp [fieldOfPot]
            linarith [hx_pos s hs_in]
          have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s₀ t) hy_cont.continuousOn
            (fun s hs ↦ by
              have hs' : s ∈ Ioo (t - δ) t :=
                ⟨hs₀.1.trans (interior_Icc.subset hs).1, (interior_Icc.subset hs).2⟩
              exact (hasDerivAt_snd_comp
                (hl s (hneg s hs'))).differentiableAt.differentiableWithinAt)
            hderiv_neg
          have hle := hanti ⟨le_rfl, hs₀.2.le⟩ ⟨hs₀.2.le, le_rfl⟩ hs₀.2.le
          linarith [hneg s₀ hs₀, hy0]
      have hlo_right : ∀ s ∈ Ioo t (t + δ), (γ s).2 < 0 := by
        rcases const_sign_of_Ioo_ne_zero hy_cont.continuousOn (fun s hs ↦
            hnz s ⟨(by linarith : t - δ < t).trans hs.1, hs.2⟩ hs.1.ne') with hpos | hneg
        · exfalso
          let s₀ := t + δ / 2
          have hs₀ : s₀ ∈ Ioo t (t + δ) := by dsimp [s₀]; constructor <;> linarith
          have hderiv_neg : ∀ s ∈ interior (Icc t s₀),
              deriv (fun τ ↦ (γ τ).2) s ≤ 0 := fun s hs ↦ by
            have hs' : s ∈ Ioo t (t + δ) :=
              ⟨(interior_Icc.subset hs).1, (interior_Icc.subset hs).2.trans hs₀.2⟩
            have hs_in : s ∈ Ioo (t - δ) (t + δ) := ⟨(by linarith : t - δ < t).trans hs'.1, hs'.2⟩
            have hd2 := hasDerivAt_snd_comp (hu s (hpos s hs'))
            rw [hd2.deriv, PlanarSwitchedField.upperVec_apply]
            have hxp' := hx_pos s hs_in
            have hprod := hV_deriv_sign (γ s).1 hxp'.ne'
            dsimp [fieldOfPot]
            nlinarith
          have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t s₀) hy_cont.continuousOn
            (fun s hs ↦ by
              have hs' : s ∈ Ioo t (t + δ) :=
                ⟨(interior_Icc.subset hs).1, (interior_Icc.subset hs).2.trans hs₀.2⟩
              exact (hasDerivAt_snd_comp
                (hu s (hpos s hs'))).differentiableAt.differentiableWithinAt)
            hderiv_neg
          have hle := hanti ⟨le_rfl, hs₀.1.le⟩ ⟨hs₀.1.le, le_rfl⟩ hs₀.1.le
          linarith [hpos s₀ hs₀, hy0]
        · exact hneg
      refine ⟨δ, hδ, hnz, ⟨fun h ↦ by linarith, fun _ ↦ ⟨fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩⟩⟩
      · have hlim : Tendsto (fun τ ↦ (γ τ).2 - V (γ τ).1) (𝓝[<] t) (𝓝 (-V (γ t).1)) := by
          have hc : Continuous (fun τ ↦ (γ τ).2 - V (γ τ).1) :=
            hy_cont.sub (hdiffV.continuous.comp (continuous_fst.comp hcont))
          simpa [hy0] using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
        have heq_left : ∀ᶠ τ in 𝓝[<] t, (fun τ ↦ (γ τ).2 - V (γ τ).1) τ = potLyap V (γ s) := by
          filter_upwards [Ioo_mem_nhdsLT (by linarith : t - δ < t)] with τ hτ
          have h1 := hconst_up hup_left τ hτ s hs
          simpa [potLyap, hup_left τ hτ] using h1
        exact (tendsto_nhds_unique (hlim.congr' heq_left) tendsto_const_nhds).symm
      · simp [potLyap, hy0, hxp.not_ge]
      · have hlim : Tendsto (fun τ ↦ (γ τ).1 ^ 2 - (γ τ).2) (𝓝[>] t) (𝓝 ((γ t).1 ^ 2)) := by
          have hc : Continuous (fun τ ↦ (γ τ).1 ^ 2 - (γ τ).2) :=
            ((continuous_fst.comp hcont).pow 2).sub hy_cont
          simpa [hy0] using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
        have heq_right : ∀ᶠ τ in 𝓝[>] t, (fun τ ↦ (γ τ).1 ^ 2 - (γ τ).2) τ = potLyap V (γ s) := by
          filter_upwards [Ioo_mem_nhdsGT (by linarith : t < t + δ)] with τ hτ
          have h1 := hconst_lo hlo_right τ hτ s hs
          simpa [potLyap, (hlo_right τ hτ).not_gt, hlo_right τ hτ] using h1
        exact (tendsto_nhds_unique (hlim.congr' heq_right) tendsto_const_nhds).symm
  refine ⟨fun t hne ↦ ?_, fun t hy0 hx0 hxE ↦ ?_⟩
  · rcases lt_trichotomy (γ t).2 0 with hyneg | hy0 | hypos
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
        (hy_cont.continuousAt.eventually (Iio_mem_nhds hyneg))
      refine ⟨δ, hδ, fun u hu v hv _ ↦ ?_⟩
      have hneg' : ∀ s ∈ Ioo (t - δ) (t + δ), (γ s).2 < 0 := fun s hs ↦
        hsub (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact (hconst_lo hneg' v hv u hu).le
    · have hx0 : (γ t).1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 hy0)
      obtain ⟨δ, hδ, _, hneg_c, hpos_c⟩ := hcross_data t hy0 hx0
      refine ⟨δ, hδ, fun u hu v hv huv ↦ ?_⟩
      change potLyap V (γ v) ≤ potLyap V (γ u)
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · obtain ⟨hlf, hmid, hrg⟩ := hneg_c hxn
        have hineq : -V (γ t).1 ≤ (γ t).1 ^ 2 := (hV_neg_le _ hxn).1
        rcases lt_trichotomy u t with hut | heq_u | hut
        · rcases lt_trichotomy v t with hvt | heq_v | hvt
          · rw [hlf u ⟨hu.1, hut⟩, hlf v ⟨hv.1, hvt⟩]
          · rw [heq_v, hlf u ⟨hu.1, hut⟩, hmid]; exact hineq
          · rw [hlf u ⟨hu.1, hut⟩, hrg v ⟨hvt, hv.2⟩]; exact hineq
        · rcases lt_trichotomy v t with hvt | heq_v | hvt
          · exfalso; linarith
          · rw [heq_u, heq_v]
          · rw [heq_u, hmid, hrg v ⟨hvt, hv.2⟩]
        · rw [hrg u ⟨hut, hu.2⟩, hrg v ⟨hut.trans_le huv, hv.2⟩]
      · obtain ⟨hlf, hmid, hrg⟩ := hpos_c hxp
        have hineq : (γ t).1 ^ 2 ≤ -V (γ t).1 := (hV_pos_ge _ hxp).1
        rcases lt_trichotomy u t with hut | heq_u | hut
        · rcases lt_trichotomy v t with hvt | heq_v | hvt
          · rw [hlf u ⟨hu.1, hut⟩, hlf v ⟨hv.1, hvt⟩]
          · rw [heq_v, hlf u ⟨hu.1, hut⟩, hmid]; exact hineq
          · rw [hlf u ⟨hu.1, hut⟩, hrg v ⟨hvt, hv.2⟩]; exact hineq
        · rcases lt_trichotomy v t with hvt | heq_v | hvt
          · exfalso; linarith
          · rw [heq_u, heq_v]
          · rw [heq_u, hmid, hrg v ⟨hvt, hv.2⟩]
        · rw [hrg u ⟨hut, hu.2⟩, hrg v ⟨hut.trans_le huv, hv.2⟩]
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
        (hy_cont.continuousAt.eventually (Ioi_mem_nhds hypos))
      refine ⟨δ, hδ, fun u hu v hv _ ↦ ?_⟩
      have hpos' : ∀ s ∈ Ioo (t - δ) (t + δ), 0 < (γ s).2 := fun s hs ↦
        hsub (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact (hconst_up hpos' v hv u hu).le
  · obtain ⟨δ, hδ, _, hneg_c, hpos_c⟩ := hcross_data t hy0 hx0
    refine ⟨δ, hδ, ?_⟩
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · obtain ⟨hlf, _, hrg⟩ := hneg_c hxn
      rw [hlf (t - δ / 2) ⟨by linarith, by linarith⟩, hrg (t + δ / 2) ⟨by linarith, by linarith⟩]
      exact (hV_neg_le _ hxn).2 hxE
    · obtain ⟨hlf, _, hrg⟩ := hpos_c hxp
      rw [hlf (t - δ / 2) ⟨by linarith, by linarith⟩, hrg (t + δ / 2) ⟨by linarith, by linarith⟩]
      exact (hV_pos_ge _ hxp).2 hxE

private lemma antitone_potLyap_univ {V : ℝ → ℝ} {E : Set ℝ}
    (hV_cd : ContDiff ℝ 2 V) (hV0 : V 0 = 0)
    (hV_deriv_sign : ∀ x : ℝ, x ≠ 0 → x * deriv V x < 0)
    (hV_nonpos : ∀ x : ℝ, V x ≤ 0) (hV_neg : ∀ x : ℝ, x ≠ 0 → V x < 0)
    (hV_neg_le : ∀ x < 0, -V x ≤ x ^ 2 ∧ (x ∉ E → -V x < x ^ 2))
    (hV_pos_ge : ∀ x > 0, x ^ 2 ≤ -V x ∧ (x ∉ E → x ^ 2 < -V x))
    {γ : ℝ → ℝ × ℝ} (hγ : IsPiecewiseCrossingSol (fieldOfPot V) univ γ) :
    Antitone (potLyap V ∘ γ) := by
  have hcont : Continuous γ := continuousOn_univ.mp hγ.1
  have hloc := (locally_antitone_potLyap_off_zero hV_cd hV_deriv_sign hV_neg_le hV_pos_ge hγ).1
  have hinterval : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, γ t ≠ (0, 0)) →
      AntitoneOn (potLyap V ∘ γ) (Icc a b) := fun a b hab hnz ↦
    antitoneOn_of_locally_antitone hab fun t ht ↦ hloc t (hnz t ht)
  have hzero_inv : ∀ t₀ t : ℝ, γ t₀ = (0, 0) → t₀ ≤ t → γ t = (0, 0) := by
    intro t₀ t h0 hle
    by_contra hne
    have hlt : t₀ < t := lt_of_le_of_ne hle fun hEq ↦ hne (hEq ▸ h0)
    let Z : Set ℝ := {s ∈ Icc t₀ t | γ s = (0, 0)}
    have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hcont)
    have hZ_ne : Z.Nonempty := ⟨t₀, ⟨le_rfl, hlt.le⟩, h0⟩
    have hZ_bdd : BddAbove Z := ⟨t, fun _ hs ↦ hs.1.2⟩
    let t_star := sSup Z
    have ht_star_mem : t_star ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
    have ht_star_lt : t_star < t :=
      lt_of_le_of_ne ht_star_mem.1.2 fun hEq ↦ hne (hEq ▸ ht_star_mem.2)
    have h_nz_ioc : ∀ s ∈ Ioc t_star t, γ s ≠ (0, 0) := fun s hs hs0 ↦
      not_lt_of_ge (le_csSup hZ_bdd ⟨⟨ht_star_mem.1.1.trans hs.1.le, hs.2⟩, hs0⟩) hs.1
    have htend : Tendsto (potLyap V ∘ γ) (𝓝[>] t_star) (𝓝 0) := by
      have h1 : Tendsto γ (𝓝[>] t_star) (𝓝 (0, 0)) := by
        simpa [ht_star_mem.2] using
          (hcont.continuousAt (x := t_star)).tendsto.mono_left nhdsWithin_le_nhds
      exact (tendsto_potLyap_zero (hV_cd.continuous) hV0 hV_nonpos).comp h1
    have hle_pt : ∀ s ∈ Ioo t_star t, potLyap V (γ t) ≤ potLyap V (γ s) := fun s hs ↦
      hinterval s t hs.2.le (fun u hu ↦ h_nz_ioc u ⟨hs.1.trans_le hu.1, hu.2⟩)
        ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2.le
    have hev : ∀ᶠ s in 𝓝[>] t_star, potLyap V (γ t) ≤ (potLyap V ∘ γ) s :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_star_lt) hle_pt
    have h0_le : potLyap V (γ t) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
    have h0_eq : potLyap V (γ t) = 0 := le_antisymm h0_le (potLyap_nonneg hV_nonpos (γ t))
    exact hne ((potLyap_eq_zero_iff hV0 hV_neg (γ t)).mp h0_eq)
  intro a b hab
  by_cases hex : ∃ t₀ ∈ Icc a b, γ t₀ = (0, 0)
  · obtain ⟨t₀, ht₀, h0⟩ := hex
    have hb0 : γ b = (0, 0) := hzero_inv t₀ b h0 ht₀.2
    change potLyap V (γ b) ≤ potLyap V (γ a)
    rw [hb0, show potLyap V (0, 0) = 0 from by simp [potLyap, hV0]]
    exact potLyap_nonneg hV_nonpos (γ a)
  · push Not at hex
    exact hinterval a b hab hex ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-! ### 2. Prescribed Periodic-Orbit Realization (`thm:remarkable`) -/

private lemma periodic_orbit_of_pot_symm {V : ℝ → ℝ} (hV_cd : ContDiff ℝ 2 V)
    (hV_mono : StrictMonoOn V (Iic 0)) (hV_anti : StrictAntiOn V (Ici 0))
    {a : ℝ} (ha : 0 < a) (hV_eq : V a = V (-a)) :
    IsPeriodicCrossingOrbit (fieldOfPot V) a ∧ IsPeriodicCrossingOrbit (fieldOfPot V) (-a) := by
  let T : ℝ := 4 * a
  let γ₀ : ℝ → ℝ × ℝ := fun u ↦
    if u ≤ 2 * a then (a - u, (a - u) ^ 2 - a ^ 2)
    else (-a + (u - 2 * a), V (-a + (u - 2 * a)) - V (-a))
  let phase : ℝ → ℝ := fun t ↦ t - T * (⌊t / T⌋ : ℝ)
  let γ : ℝ → ℝ × ℝ := fun t ↦ γ₀ (phase t)
  have hT : 0 < T := by positivity
  have hdiffV : Differentiable ℝ V := hV_cd.differentiable (by norm_num)
  have hphase_mem : ∀ t, phase t ∈ Ico 0 T := fun t ↦ by
    have h1 : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have h2 : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    exact ⟨by dsimp [phase]; linarith, by dsimp [phase]; linarith⟩
  have hphase_add : ∀ t, phase (t + T) = phase t := fun t ↦ by
    dsimp [phase]
    rw [show (t + T) / T = t / T + 1 by field_simp [hT.ne'], Int.floor_add_one]
    push_cast; ring
  have hphase_m : ∀ (m : ℤ) (s : ℝ), s ∈ Ico ((m : ℝ) * T) (((m : ℝ) + 1) * T) →
      phase s = s - T * (m : ℝ) := fun m s hs ↦ by
    have h0 : (m : ℝ) ≤ s / T := (le_div_iff₀ hT).mpr hs.1
    have h1 : s / T < (m : ℝ) + 1 := (div_lt_iff₀ hT).mpr hs.2
    simp [phase, Int.floor_eq_iff.mpr ⟨h0, h1⟩]
  have hγ₀_left : ∀ u ≤ 2 * a, γ₀ u = (a - u, (a - u) ^ 2 - a ^ 2) := fun u hu ↦ by
    dsimp [γ₀]; simp [hu]
  have hγ₀_right : ∀ u, 2 * a < u →
      γ₀ u = (-a + (u - 2 * a), V (-a + (u - 2 * a)) - V (-a)) := fun u hu ↦ by
    dsimp [γ₀]; simp [hu.not_ge]
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 T) := by
    have h1 : ContinuousOn γ₀ (Icc 0 (2 * a)) := by
      have hc : Continuous (fun u : ℝ ↦ (a - u, (a - u) ^ 2 - a ^ 2)) := by fun_prop
      exact hc.continuousOn.congr fun u hu ↦ hγ₀_left u hu.2
    have h2 : ContinuousOn γ₀ (Icc (2 * a) T) := by
      have hc : Continuous (fun u : ℝ ↦
          (-a + (u - 2 * a), V (-a + (u - 2 * a)) - V (-a))) :=
        (continuous_const.add (continuous_id.sub continuous_const)).prodMk
          ((hV_cd.continuous.comp
            (continuous_const.add (continuous_id.sub continuous_const))).sub continuous_const)
      refine hc.continuousOn.congr fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · rw [hγ₀_left (2 * a) le_rfl]; ext <;> simp <;> ring
      · exact hγ₀_right u hgt
    have hun : Icc 0 (2 * a) ∪ Icc (2 * a) T = Icc 0 T :=
      Icc_union_Icc_eq_Icc (by linarith) (by dsimp [T]; linarith)
    exact hun ▸ h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hγ₀_T : γ₀ T = γ₀ 0 := by
    rw [hγ₀_right T (by dsimp [T]; linarith), hγ₀_left 0 (by linarith)]
    ext
    · dsimp [T]; ring
    · rw [show -a + (T - 2 * a) = a by dsimp [T]; ring, hV_eq]
      ring
  have hγ_Icc : ∀ m : ℤ, ContinuousOn γ (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) := fun m ↦ by
    have hsub : ContinuousOn (fun s ↦ γ₀ (s - T * (m : ℝ)))
        (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) :=
      hγ₀_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine hsub.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · have hp : phase (((m : ℝ) + 1) * T) = 0 := by
        have h := hphase_m (m + 1) (((m : ℝ) + 1) * T)
          ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [h]; push_cast; ring
      dsimp [γ]; rw [hp, show ((m : ℝ) + 1) * T - T * (m : ℝ) = T by ring, hγ₀_T]
    · dsimp [γ]; rw [hphase_m m s ⟨hs.1, hslt⟩]
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t
    let m : ℤ := ⌊t / T⌋
    have hm_le : (m : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have hm_lt : t < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    have hjoin : ContinuousOn γ (Icc (((m - 1 : ℤ) : ℝ) * T) (((m : ℝ) + 1) * T)) := by
      have hun : Icc (((m - 1 : ℤ) : ℝ) * T) ((m : ℝ) * T) ∪
          Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T) =
          Icc (((m - 1 : ℤ) : ℝ) * T) (((m : ℝ) + 1) * T) :=
        Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)
      have hp1 : ContinuousOn γ (Icc (((m - 1 : ℤ) : ℝ) * T) ((m : ℝ) * T)) := by
        simpa [show ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by push_cast; ring] using hγ_Icc (m - 1)
      exact hun ▸ hp1.union_of_isClosed (hγ_Icc m) isClosed_Icc isClosed_Icc
    exact hjoin.continuousAt (mem_of_superset
      (Ioo_mem_nhds (by push_cast; linarith) hm_lt) Ioo_subset_Icc_self)
  have hup_pos : ∀ u ∈ Ioo (2 * a) T, 0 < (γ₀ u).2 := fun u hu ↦ by
    rw [hγ₀_right u hu.1]
    have hx1 : -a < -a + (u - 2 * a) := by linarith [hu.1]
    have hx2 : -a + (u - 2 * a) < a := by dsimp [T] at hu; linarith [hu.2]
    rcases le_or_gt (-a + (u - 2 * a)) 0 with hle | hgt
    · exact sub_pos.mpr (hV_mono (neg_nonpos.mpr ha.le) hle hx1)
    · rw [← hV_eq]
      exact sub_pos.mpr (hV_anti hgt.le ha.le hx2)
  have hlo_neg : ∀ u ∈ Ioo 0 (2 * a), (γ₀ u).2 < 0 := fun u hu ↦ by
    rw [hγ₀_left u hu.2.le]
    nlinarith [hu.1, hu.2]
  have hγ_sol : IsPiecewiseCrossingSol (fieldOfPot V) univ γ := by
    refine ⟨hγ_cont.continuousOn, ?_, ?_, ?_⟩
    · intro t _ hy
      let m : ℤ := ⌊t / T⌋
      have hpm := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hgt2a : 2 * a < phase t := by
        by_contra hle
        rw [show γ t = γ₀ (phase t) from rfl, hγ₀_left _ (not_lt.mp hle)] at hy
        rcases eq_or_lt_of_le hpm.1 with h0 | hp0
        · rw [← h0] at hy; nlinarith
        · rcases eq_or_lt_of_le (not_lt.mp hle) with h2 | hp2
          · rw [h2] at hy; nlinarith
          · have hlt := hlo_neg (phase t) ⟨hp0, hp2⟩
            rw [hγ₀_left _ (not_lt.mp hle)] at hlt
            linarith
      have hev : γ =ᶠ[𝓝 t] fun s : ℝ ↦ (-a + ((s - T * (m : ℝ)) - 2 * a),
          V (-a + ((s - T * (m : ℝ)) - 2 * a)) - V (-a)) := by
        filter_upwards [Ioo_mem_nhds (by linarith [hp_eq] : (m : ℝ) * T + 2 * a < t)
          (by linarith [hp_eq, hpm.2] : t < ((m : ℝ) + 1) * T)] with s hs
        have hps := hphase_m m s ⟨by linarith [hs.1], hs.2⟩
        dsimp [γ]; rw [hps, hγ₀_right _ (by linarith [hs.1])]
      have hd1 : HasDerivAt (fun s : ℝ ↦ -a + ((s - T * (m : ℝ)) - 2 * a)) 1 t := by
        simpa using (((hasDerivAt_id t).sub_const (T * (m : ℝ))).sub_const (2 * a)).const_add (-a)
      have hd2 : HasDerivAt (fun s : ℝ ↦
          V (-a + ((s - T * (m : ℝ)) - 2 * a)) - V (-a))
          (deriv V (-a + ((t - T * (m : ℝ)) - 2 * a))) t := by
        simpa using ((hdiffV _).hasDerivAt.comp t hd1).sub_const (V (-a))
      have hγt_eq : γ t = (-a + ((t - T * (m : ℝ)) - 2 * a),
          V (-a + ((t - T * (m : ℝ)) - 2 * a)) - V (-a)) := by
        dsimp [γ]; rw [hγ₀_right _ hgt2a, hp_eq]
      rw [hasDerivWithinAt_univ, hγt_eq]
      exact ((hd1.prodMk hd2).congr_of_eventuallyEq hev).congr_deriv (by simp [fieldOfPot])
    · intro t _ hy
      let m : ℤ := ⌊t / T⌋
      have hpm := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hlt2a : phase t < 2 * a := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with h2 | hgt
        · have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_left _ h2.symm.le, ← h2]; ring_nf
          linarith
        · have := hup_pos (phase t) ⟨hgt, hpm.2⟩
          change 0 < (γ t).2 at this
          linarith
      have hp0 : 0 < phase t := lt_of_le_of_ne hpm.1 fun h0 ↦ by
        have hy0 : (γ t).2 = 0 := by dsimp [γ]; rw [hγ₀_left _ hlt2a.le, ← h0]; ring_nf
        linarith
      have hev : γ =ᶠ[𝓝 t] fun s : ℝ ↦ (a - (s - T * (m : ℝ)),
          (a - (s - T * (m : ℝ))) ^ 2 - a ^ 2) := by
        filter_upwards [Ioo_mem_nhds (by linarith [hp_eq] : (m : ℝ) * T < t)
          (by linarith [hp_eq] : t < (m : ℝ) * T + 2 * a)] with s hs
        have hps := hphase_m m s ⟨hs.1.le, by linarith [hs.2]⟩
        dsimp [γ]; rw [hps, hγ₀_left _ (by linarith [hs.2])]
      have hd1 : HasDerivAt (fun s : ℝ ↦ a - (s - T * (m : ℝ))) (-1) t := by
        simpa using ((hasDerivAt_id t).sub_const (T * (m : ℝ))).const_sub a
      have hd2 : HasDerivAt (fun s : ℝ ↦ (a - (s - T * (m : ℝ))) ^ 2 - a ^ 2)
          (-2 * (a - (t - T * (m : ℝ)))) t :=
        ((hd1.pow 2).sub_const (a ^ 2)).congr_deriv (by ring)
      have hγt_eq : γ t = (a - (t - T * (m : ℝ)), (a - (t - T * (m : ℝ))) ^ 2 - a ^ 2) := by
        dsimp [γ]; rw [hγ₀_left _ hlt2a.le, hp_eq]
      rw [hasDerivWithinAt_univ, hγt_eq]
      exact ((hd1.prodMk hd2).congr_of_eventuallyEq hev).congr_deriv (by simp [fieldOfPot])
    · intro t _ _ _
      let m : ℤ := ⌊t / T⌋
      have hpm := hphase_mem t
      have hp_eq : phase t = t - T * (m : ℝ) := rfl
      have hpt : phase t = 0 ∨ phase t = 2 * a := by
        by_contra hne
        push Not at hne
        rcases lt_or_gt_of_ne hne.2 with hlt | hgt
        · have h1 := hlo_neg (phase t) ⟨lt_of_le_of_ne hpm.1 (Ne.symm hne.1), hlt⟩
          change (γ t).2 < 0 at h1; linarith
        · have h1 := hup_pos (phase t) ⟨hgt, hpm.2⟩
          change 0 < (γ t).2 at h1; linarith
      refine ⟨a, ha, fun s _ hst hd ↦ ?_⟩
      rw [abs_lt] at hd
      rcases hpt with hp0 | hp2
      · have htm : t = (m : ℝ) * T := by linarith [hp_eq]
        rcases lt_or_gt_of_ne hst with hslt | hsgt
        · have hps := hphase_m (m - 1) s
            ⟨by push_cast; linarith [hd.1, htm], by push_cast; linarith [hslt, htm]⟩
          have hu : phase s ∈ Ioo (2 * a) T :=
            ⟨by rw [hps]; push_cast; linarith [hd.1, htm],
              by rw [hps]; push_cast; linarith [hslt, htm]⟩
          exact (hup_pos (phase s) hu).ne'
        · have hps := hphase_m m s
            ⟨by linarith [hsgt, htm], by linarith [hd.2, htm]⟩
          have hu : phase s ∈ Ioo 0 (2 * a) :=
            ⟨by rw [hps]; linarith [hsgt, htm], by rw [hps]; linarith [hd.2, htm]⟩
          exact (hlo_neg (phase s) hu).ne
      · have htm : t = (m : ℝ) * T + 2 * a := by linarith [hp_eq]
        have hps := hphase_m m s ⟨by linarith [hd.1, htm], by linarith [hd.2, htm]⟩
        rcases lt_or_gt_of_ne hst with hslt | hsgt
        · have hu : phase s ∈ Ioo 0 (2 * a) :=
            ⟨by rw [hps]; linarith [hd.1, htm], by rw [hps]; linarith [hslt, htm]⟩
          exact (hlo_neg (phase s) hu).ne
        · have hu : phase s ∈ Ioo (2 * a) T :=
            ⟨by rw [hps]; linarith [hsgt, htm], by rw [hps]; linarith [hd.2, htm]⟩
          exact (hup_pos (phase s) hu).ne'
  have hp0 : phase 0 = 0 := by simpa using hphase_m 0 0 ⟨by simp, by simpa using hT⟩
  have hγ0 : γ 0 = (a, 0) := by
    dsimp [γ]; rw [hp0, hγ₀_left 0 (by linarith)]; simp
  have hγ2a : γ (2 * a) = (-a, 0) := by
    have hp2 : phase (2 * a) = 2 * a := by
      simpa using hphase_m 0 (2 * a) ⟨by simp; linarith, by simp [T]; linarith⟩
    dsimp [γ]; rw [hp2, hγ₀_left (2 * a) le_rfl]; ext <;> ring
  have hnc : (γ a).1 ≠ (γ 0).1 := by
    have hpa : phase a = a := by simpa using hphase_m 0 a ⟨by simp; linarith, by simp [T]; linarith⟩
    dsimp [γ]; rw [hpa, hp0, hγ₀_left a (by linarith), hγ₀_left 0 (by linarith)]; simp; linarith
  refine ⟨⟨T, hT, γ, hγ_sol, hγ0, fun t ↦ by simp only [γ, hphase_add], fun hc ↦ hnc ?_⟩, ?_⟩
  · have h1 := congrArg Prod.fst (hc a)
    simpa [hγ0] using h1
  · refine ⟨T, hT, fun t ↦ γ (t + 2 * a), ?_, by simp [hγ2a], fun t ↦ ?_, fun hc ↦ hnc ?_⟩
    · simpa [preimage_univ] using isPiecewiseCrossingSol_comp_add_const hγ_sol (t₀ := 2 * a)
    · dsimp only
      rw [show t + T + 2 * a = (t + 2 * a) + T by ring]
      simp only [γ, hphase_add]
    · have h1 := congrArg Prod.fst (hc (-a))
      have h2 := congrArg Prod.fst (hc (-2 * a))
      simp only [show -a + 2 * a = a by ring, show -2 * a + 2 * a = 0 by ring] at h1 h2
      linarith

/-- **Theorem `thm:remarkable`** (`sewedfocusv6.tex:512-566`): for any symmetric compact subset
`E ⊆ ℝ` (`-E = E`) not containing `0` and any regularity order `k : ℕ∞` with `1 ≤ k`, there exists
a `C^k_*` planar piecewise system `F` with an isolated type 3 singularity (in fact a strong
forward sewed focus) such that `(x₀, 0)` lies on a nonconstant periodic crossing orbit of `F` if
and only if `x₀ ∈ E`. -/
theorem thm_remarkable {E : Set ℝ} (hE_sym : -E = E) (hE_comp : IsCompact E) (hE0 : (0 : ℝ) ∉ E)
    {k : ℕ∞} (hk : 1 ≤ k) :
    ∃ F : PlanarSwitchedField,
      IsCkStarNearSigma (k : ℕ∞ω) F ∧
      IsCkStarNearOrigin (k : ℕ∞ω) F ∧
      IsIsolatedType3Origin F ∧
      IsSewedFocusStrong F ∧
      ∀ x₀ : ℝ, IsPeriodicCrossingOrbit F x₀ ↔ x₀ ∈ E := by
  obtain ⟨f, hf_odd, hf_cd, _, hf_zero, hf_neg_sign, C₀, hC₀, C₁, hC₁, hf_bd⟩ :=
    exists_odd_contDiff_zero_iff hE_sym hE_comp (k := k)
  let ε : ℝ := 1 / (2 * C₀ + C₁ + 1)
  have hε : 0 < ε := by positivity
  let V : ℝ → ℝ := fun x ↦ -x ^ 2 + ε * x ^ 2 * f x
  let F : PlanarSwitchedField := fieldOfPot V
  have hk2_cd : (2 : ℕ∞ω) ≤ (k : ℕ∞ω) + 1 := by
    have hk' : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
    calc (2 : ℕ∞ω) = 1 + 1 := by norm_num
      _ ≤ (k : ℕ∞ω) + 1 := add_le_add hk' le_rfl
  have hf_cd2 : ContDiff ℝ 2 f := hf_cd.of_le hk2_cd
  have hf_c1 : ContDiff ℝ 1 f := hf_cd2.of_le (by simp)
  have hf_diff : Differentiable ℝ f := hf_c1.differentiable (by simp)
  have hV_cd : ContDiff ℝ ((k : ℕ∞ω) + 1) V :=
    (contDiff_id.pow 2).neg.add ((contDiff_const.mul (contDiff_id.pow 2)).mul hf_cd)
  have hV_cd2 : ContDiff ℝ 2 V := hV_cd.of_le hk2_cd
  have hV_c1 : ContDiff ℝ 1 V := hV_cd2.of_le (by simp)
  have hV0 : V 0 = 0 := by simp [V]
  have hf0 : f 0 = 0 := (hf_zero 0).mpr (Or.inr rfl)
  have hV_deriv : ∀ x : ℝ,
      deriv V x = -2 * x + ε * (2 * x * f x + x ^ 2 * deriv f x) := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x :=
      ((hasDerivAt_pow 2 x).fun_neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ ε * t ^ 2 * f t)
        (ε * (2 * x * f x + x ^ 2 * deriv f x)) x := by
      have hm := ((hasDerivAt_pow 2 x).const_mul ε).fun_mul (hf_diff x).hasDerivAt
      refine hm.congr_deriv ?_; ring
    exact (h1.fun_add h2).deriv
  have hV_mul_deriv : ∀ x : ℝ, x * deriv V x ≤ -x ^ 2 := fun x ↦ by
    rw [hV_deriv]
    have hbd := hf_bd x
    have h1 : |2 * f x + x * deriv f x| ≤ 2 * C₀ + C₁ := by
      calc
        |2 * f x + x * deriv f x| ≤ |2 * f x| + |x * deriv f x| := abs_add_le _ _
        _ = 2 * |f x| + |x * deriv f x| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * C₀ + C₁ := add_le_add (by linarith [hbd.1]) hbd.2
    have h2 : ε * |2 * f x + x * deriv f x| ≤ 1 := by
      calc
        ε * |2 * f x + x * deriv f x| ≤ ε * (2 * C₀ + C₁) :=
          mul_le_mul_of_nonneg_left h1 hε.le
        _ ≤ ε * (2 * C₀ + C₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = 1 := by dsimp [ε]; field_simp
    have h3 : |ε * (2 * f x + x * deriv f x)| ≤ 1 := by
      simpa [abs_mul, abs_of_pos hε] using h2
    have h4 := (abs_le.mp h3).2
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    have hid : x * (-2 * x + ε * (2 * x * f x + x ^ 2 * deriv f x)) =
        x ^ 2 * (-2 + ε * (2 * f x + x * deriv f x)) := by ring
    rw [hid]
    nlinarith
  have hV_deriv_sign : ∀ x : ℝ, x ≠ 0 → x * deriv V x < 0 := fun x hx ↦
    (hV_mul_deriv x).trans_lt (neg_lt_zero.mpr (sq_pos_of_ne_zero hx))
  have hV_mono : StrictMonoOn V (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hV_cd2.continuous.continuousOn fun x hx ↦ by
      have hx_neg : x < 0 := interior_Iic.subset hx
      nlinarith [hV_mul_deriv x, sq_pos_of_ne_zero hx_neg.ne]
  have hV_anti : StrictAntiOn V (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hV_cd2.continuous.continuousOn fun x hx ↦ by
      have hx_pos : 0 < x := interior_Ici.subset hx
      nlinarith [hV_mul_deriv x, sq_pos_of_ne_zero hx_pos.ne']
  have hV_neg : ∀ x : ℝ, x ≠ 0 → V x < 0 := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hxn | hxp
    · simpa [hV0] using hV_mono hxn.le le_rfl hxn
    · simpa [hV0] using hV_anti le_rfl hxp.le hxp
  have hV_nonpos : ∀ x : ℝ, V x ≤ 0 := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx, hV0]
    · exact (hV_neg x hx).le
  have hV_neg_le : ∀ x < 0, -V x ≤ x ^ 2 ∧ (x ∉ E → -V x < x ^ 2) := fun x hxn ↦ by
    have hx_nonneg : 0 ≤ f x := by
      by_cases hxE : x ∈ E
      · rw [(hf_zero x).mpr (Or.inl hxE)]
      · have hmul := hf_neg_sign x fun h ↦ h.elim hxE hxn.ne
        nlinarith
    refine ⟨by dsimp [V]; nlinarith [mul_nonneg hε.le (sq_nonneg x)], fun hxE ↦ ?_⟩
    have hmul := hf_neg_sign x fun h ↦ h.elim hxE hxn.ne
    have hf_pos : 0 < f x := by nlinarith
    have hterm : 0 < ε * x ^ 2 * f x :=
      mul_pos (mul_pos hε (sq_pos_of_ne_zero hxn.ne)) hf_pos
    dsimp [V]; linarith
  have hV_pos_ge : ∀ x > 0, x ^ 2 ≤ -V x ∧ (x ∉ E → x ^ 2 < -V x) := fun x hxp ↦ by
    have hx_nonpos : f x ≤ 0 := by
      by_cases hxE : x ∈ E
      · rw [(hf_zero x).mpr (Or.inl hxE)]
      · have hmul := hf_neg_sign x fun h ↦ h.elim hxE hxp.ne'
        nlinarith
    refine ⟨by dsimp [V]; nlinarith [mul_nonneg hε.le (sq_nonneg x)], fun hxE ↦ ?_⟩
    have hmul := hf_neg_sign x fun h ↦ h.elim hxE hxp.ne'
    have hf_neg : f x < 0 := by nlinarith
    have hterm : ε * x ^ 2 * f x < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hε (sq_pos_of_ne_zero hxp.ne')) hf_neg
    dsimp [V]; linarith
  have hF_ck : IsCkStarNearSigma (k : ℕ∞ω) F := by
    have hd_cd : ContDiff ℝ (k : ℕ∞ω) (deriv V) := hV_cd.deriv'
    refine ⟨univ, subset_univ _, isOpen_univ, ?_, ?_⟩
    · exact (contDiff_const.prodMk (hd_cd.comp contDiff_fst)).contDiffOn
    · exact (contDiff_const.prodMk (contDiff_const.mul contDiff_fst)).contDiffOn
  have hF_sf : IsForwardSewedFocusStrong F := by
    have hqp0 : deriv V 0 = 0 := by rw [hV_deriv]; simp [hf0]
    have hdiff_df : DifferentiableAt ℝ (deriv f) 0 :=
      hf_cd2.differentiable_deriv_two 0
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * f x) 0 0 := by
      simpa [hf0] using (hasDerivAt_id (0 : ℝ)).fun_mul (hf_diff 0).hasDerivAt
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * deriv f x) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_mul hdiff_df.hasDerivAt
    have hd_dV : HasDerivAt (deriv V) (-2) 0 := by
      have heq : deriv V = fun x : ℝ ↦ -2 * x + ε * (2 * (x * f x) + x ^ 2 * deriv f x) := by
        ext x; rw [hV_deriv]; ring
      rw [heq]
      have hlin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      simpa using hlin.fun_add (((hd1.const_mul 2).fun_add hd2).const_mul ε)
    refine ⟨by simp [F, fieldOfPot], by simp [F, fieldOfPot], by simp [F, fieldOfPot, hqp0],
      by simp [F, fieldOfPot], ?_, ?_⟩
    · change deriv (deriv V) 0 < 0
      rw [hd_dV.deriv]; norm_num
    · change deriv (fun x : ℝ ↦ -2 * x) 0 < 0
      simp
  have hF_iso : IsIsolatedType3Origin F := hF_sf.isForwardSewedFocus.isIsolatedType3Origin
  refine ⟨F, hF_ck, hF_ck.isCkStarNearOrigin, hF_iso, Or.inl hF_sf, fun x₀ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨T, hT, γ, hγ_sol, hγ0, hγ_per, hγ_nc⟩
    have hanti := antitone_potLyap_univ hV_cd2 hV0 hV_deriv_sign hV_nonpos hV_neg hV_neg_le
      hV_pos_ge hγ_sol
    have hconst : ∀ t : ℝ, potLyap V (γ t) = potLyap V (γ 0) := fun t ↦ by
      let m : ℤ := ⌊t / T⌋
      have h0 : 0 ≤ t - (m : ℝ) * T := by
        have := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
        linarith
      have h1 : t - (m : ℝ) * T < T := by
        have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
        linarith
      have hper_z : ∀ k : ℤ, ∀ s : ℝ, γ (s + (k : ℝ) * T) = γ s := fun k ↦ by
        induction k using Int.induction_on with
        | zero => intro s; simp
        | succ k ih =>
          intro s
          have hstep : s + (((k : ℤ) + 1 : ℤ) : ℝ) * T = (s + ((k : ℤ) : ℝ) * T) + T := by
            push_cast; ring
          rw [hstep, hγ_per]
          exact ih s
        | pred k ih =>
          intro s
          have hstep : γ (s + ((-k - 1 : ℤ) : ℝ) * T) =
              γ (s + ((-k - 1 : ℤ) : ℝ) * T + T) := (hγ_per _).symm
          rw [hstep, show s + ((-k - 1 : ℤ) : ℝ) * T + T = s + ((-k : ℤ) : ℝ) * T by
            push_cast; ring]
          exact ih s
      have heq_shift : γ t = γ (t - (m : ℝ) * T) := by
        have h := hper_z m (t - (m : ℝ) * T)
        simpa [sub_add_cancel] using h
      rw [heq_shift]
      have hle1 : potLyap V (γ T) ≤ potLyap V (γ (t - (m : ℝ) * T)) := hanti h1.le
      have hle2 : potLyap V (γ (t - (m : ℝ) * T)) ≤ potLyap V (γ 0) := hanti h0
      have hγT : γ T = γ 0 := by simpa [zero_add] using hγ_per 0
      rw [hγT] at hle1
      exact le_antisymm hle2 hle1
    have hx₀_ne : x₀ ≠ 0 := by
      rintro rfl
      refine hγ_nc fun t ↦ ?_
      have h1 := hconst t
      rw [hγ0, show potLyap V (0, 0) = 0 from by simp [potLyap, hV0]] at h1
      rw [hγ0]
      exact (potLyap_eq_zero_iff hV0 hV_neg (γ t)).mp h1
    by_contra hxE
    obtain ⟨δ, _, hdrop⟩ :=
      (locally_antitone_potLyap_off_zero hV_cd2 hV_deriv_sign hV_neg_le hV_pos_ge hγ_sol).2
        0 (by rw [hγ0]) (by rw [hγ0]; exact hx₀_ne) (by rw [hγ0]; exact hxE)
    rw [hconst (0 + δ / 2), hconst (0 - δ / 2)] at hdrop
    exact lt_irrefl _ hdrop
  · intro hx₀E
    have hmem_neg : -x₀ ∈ E := by
      have h : -x₀ ∈ -E := neg_mem_neg.mpr hx₀E
      rwa [hE_sym] at h
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hE0 (h0 ▸ hx₀E)
    let a := |x₀|
    have ha : 0 < a := abs_pos.mpr hx₀_ne
    have hV_eq : V a = V (-a) := by
      have hfa : f a = 0 := by
        rcases le_or_gt 0 x₀ with h | h
        · dsimp [a]; rw [abs_of_nonneg h]; exact (hf_zero x₀).mpr (Or.inl hx₀E)
        · dsimp [a]; rw [abs_of_neg h]; exact (hf_zero (-x₀)).mpr (Or.inl hmem_neg)
      have hfna : f (-a) = 0 := by rw [hf_odd, hfa, neg_zero]
      dsimp [V]
      rw [hfa, hfna]
      ring
    obtain ⟨hpos_orb, hneg_orb⟩ := periodic_orbit_of_pot_symm hV_cd2 hV_mono hV_anti ha hV_eq
    rcases lt_or_gt_of_ne hx₀_ne with hxn | hxp
    · simpa [a, abs_of_neg hxn] using hneg_orb
    · simpa [a, abs_of_pos hxp] using hpos_orb

/-! ### 3. Uncountable and Pairwise Non-Homeomorphic Periodic-Orbit Families -/

/-- The family of admissible symmetric compact subsets `E ⊆ ℝ \ {0}` (`-E = E`, `0 ∉ E`) is
uncountable (embedding `[1, 2]` via `r ↦ {-r, r}`). -/
theorem uncountable_symmetric_compact_avoiding_zero :
    Uncountable {E : Set ℝ // -E = E ∧ IsCompact E ∧ (0 : ℝ) ∉ E} := by
  let ι := Icc (1 : ℝ) 2
  have hunc : Uncountable ι := by
    refine Cardinal.aleph0_lt_mk_iff.mp ?_
    rw [Cardinal.mk_Icc_real (by norm_num)]
    exact Cardinal.aleph0_lt_continuum
  let embed : ι → {E : Set ℝ // -E = E ∧ IsCompact E ∧ (0 : ℝ) ∉ E} := fun r ↦
    ⟨({-r.1, r.1} : Set ℝ), by
      ext x; simp only [Set.mem_neg, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (h | h)
        · right; linarith
        · left; linarith
      · rintro (h | h)
        · right; linarith
        · left; linarith,
      (isCompact_singleton.insert (-r.1)), by
        simp only [mem_insert_iff, mem_singleton_iff]
        rintro (h | h) <;> linarith [r.2.1]⟩
  have hinj : Function.Injective embed := fun r s hrs ↦ by
    have hset : ({-r.1, r.1} : Set ℝ) = {-s.1, s.1} := congrArg Subtype.val hrs
    have hr_mem : r.1 ∈ ({-s.1, s.1} : Set ℝ) := hset ▸ (Or.inr rfl)
    rcases hr_mem with hr_eq | hr_eq
    · exfalso; linarith [r.2.1, s.2.1]
    · exact Subtype.ext hr_eq
  exact hinj.uncountable

/-- **Uncountable realization corollary**: for every `k : ℕ∞` with `1 ≤ k`, there are uncountably
many `C^k_*` isolated sewed-focus systems realizing pairwise distinct periodic-orbit intersection
sets `{x₀ | IsPeriodicCrossingOrbit F x₀}` (`{-r, r}` for `r ∈ [1, 2]`, and indeed every
symmetric compact `E ⊆ ℝ \ {0}`). -/
theorem thm_remarkable_uncountably_many {k : ℕ∞} (hk : 1 ≤ k) :
    ∃ F : {E : Set ℝ // -E = E ∧ IsCompact E ∧ (0 : ℝ) ∉ E} → PlanarSwitchedField,
      (∀ E, IsCkStarNearSigma (k : ℕ∞ω) (F E) ∧ IsIsolatedType3Origin (F E) ∧
        IsSewedFocusStrong (F E) ∧
        {x₀ : ℝ | IsPeriodicCrossingOrbit (F E) x₀} = E.1) ∧
      (∀ E₁ E₂, E₁ ≠ E₂ →
        {x₀ : ℝ | IsPeriodicCrossingOrbit (F E₁) x₀} ≠
          {x₀ : ℝ | IsPeriodicCrossingOrbit (F E₂) x₀}) := by
  choose F hF using fun E : {E : Set ℝ // -E = E ∧ IsCompact E ∧ (0 : ℝ) ∉ E} ↦
    thm_remarkable E.2.1 E.2.2.1 E.2.2.2 hk
  refine ⟨F, fun E ↦ ⟨(hF E).1, (hF E).2.2.1, (hF E).2.2.2.1, Set.ext (hF E).2.2.2.2⟩,
    fun E₁ E₂ hne heq ↦ hne (Subtype.ext ?_)⟩
  have hs1 : {x₀ : ℝ | IsPeriodicCrossingOrbit (F E₁) x₀} = E₁.1 := Set.ext (hF E₁).2.2.2.2
  have hs2 : {x₀ : ℝ | IsPeriodicCrossingOrbit (F E₂) x₀} = E₂.1 := Set.ext (hF E₂).2.2.2.2
  rw [hs1, hs2] at heq
  exact heq

/-- Symmetric finite `2n`-point compact set `{±(j + 1) | j ∈ Fin n}` avoiding `0`. -/
def symmFinSet (n : ℕ) : Set ℝ :=
  (fun j : Fin n ↦ ((j : ℝ) + 1)) '' univ ∪ (fun j : Fin n ↦ -((j : ℝ) + 1)) '' univ

/-- **Infinitely many pairwise non-homeomorphic realizations**: for every `k : ℕ∞` with `1 ≤ k`,
the family `symmFinSet n` (`n : ℕ`) yields infinitely many `C^k_*` isolated sewed-focus systems
whose periodic-orbit sets `{x₀ | IsPeriodicCrossingOrbit (F n) x₀} = symmFinSet n` have
cardinality `2 * n` and are therefore pairwise non-homeomorphic. -/
theorem thm_remarkable_infinitely_many_nonhomeomorphic {k : ℕ∞} (hk : 1 ≤ k) :
    ∃ F : ℕ → PlanarSwitchedField,
      (∀ n : ℕ, IsCkStarNearSigma (k : ℕ∞ω) (F n) ∧ IsIsolatedType3Origin (F n) ∧
        IsSewedFocusStrong (F n) ∧
        {x₀ : ℝ | IsPeriodicCrossingOrbit (F n) x₀} = symmFinSet n) ∧
      (∀ m n : ℕ, m ≠ n →
        ¬ Nonempty ({x₀ : ℝ | IsPeriodicCrossingOrbit (F m) x₀} ≃ₜ
          {x₀ : ℝ | IsPeriodicCrossingOrbit (F n) x₀})) := by
  let fpos : ℕ → Finset ℝ := fun n ↦ Finset.image (fun j : Fin n ↦ ((j : ℝ) + 1)) Finset.univ
  let fneg : ℕ → Finset ℝ := fun n ↦ Finset.image (fun j : Fin n ↦ -((j : ℝ) + 1)) Finset.univ
  have hfin_eq : ∀ n : ℕ, symmFinSet n = (fpos n ∪ fneg n : Finset ℝ) := fun n ↦ by
    ext x
    simp [symmFinSet, fpos, fneg]
  have hcard : ∀ n : ℕ, Nat.card (symmFinSet n) = 2 * n := fun n ↦ by
    have hdisj : Disjoint (fpos n) (fneg n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [fpos, Finset.mem_image, Finset.mem_univ, true_and] at hx1
      simp only [fneg, Finset.mem_image, Finset.mem_univ, true_and] at hx2
      rcases hx1 with ⟨j₁, rfl⟩
      rcases hx2 with ⟨j₂, hj₂⟩
      linarith
    have hc1 : (fpos n).card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        exact Fin.ext (by exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ)))),
        Finset.card_fin]
    have hc2 : (fneg n).card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        exact Fin.ext (by exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ)))),
        Finset.card_fin]
    rw [hfin_eq n, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
      hc1, hc2]
    ring
  have hspec : ∀ n : ℕ, -symmFinSet n = symmFinSet n ∧ IsCompact (symmFinSet n) ∧
      (0 : ℝ) ∉ symmFinSet n := fun n ↦ by
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_neg, symmFinSet, mem_union, mem_image, mem_univ, true_and]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · right; exact ⟨j, by linarith⟩
        · left; exact ⟨j, by linarith⟩
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · right; exact ⟨j, by linarith⟩
        · left; exact ⟨j, by linarith⟩
    · rw [hfin_eq n]; exact (fpos n ∪ fneg n).finite_toSet.isCompact
    · rintro (⟨j, _, hj⟩ | ⟨j, _, hj⟩) <;>
        · dsimp at hj
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
          linarith
  choose F hF using fun n : ℕ ↦
    thm_remarkable (hspec n).1 (hspec n).2.1 (hspec n).2.2 hk
  refine ⟨F, fun n ↦ ⟨(hF n).1, (hF n).2.2.1, (hF n).2.2.2.1, Set.ext (hF n).2.2.2.2⟩,
    fun m n hmn ⟨hhomeo⟩ ↦ ?_⟩
  have h1 : {x₀ : ℝ | IsPeriodicCrossingOrbit (F m) x₀} = symmFinSet m :=
    Set.ext (hF m).2.2.2.2
  have h2 : {x₀ : ℝ | IsPeriodicCrossingOrbit (F n) x₀} = symmFinSet n :=
    Set.ext (hF n).2.2.2.2
  have heq_card : Nat.card {x₀ : ℝ | IsPeriodicCrossingOrbit (F m) x₀} =
      Nat.card {x₀ : ℝ | IsPeriodicCrossingOrbit (F n) x₀} :=
    Nat.card_congr hhomeo.toEquiv
  rw [h1, h2, hcard m, hcard n] at heq_card
  exact hmn (by omega)

/-! ### 4. Formalization-Note Witness for Unscaled Eq. (23) (`sewedfocusv6.tex:517`) -/

/-- Explicit odd `C^∞` zero-set realization for `E = {-1, 1}` satisfying every hypothesis of
Lemma `fc`: `f(x) = -100 x (x² - 1)² exp(-x²)`. -/
noncomputable def unscaledCounterexampleF (x : ℝ) : ℝ :=
  -100 * x * (x ^ 2 - 1) ^ 2 * Real.exp (-x ^ 2)

/-- Explicit defining formula for `unscaledCounterexampleF`. -/
theorem unscaledCounterexampleF_def (x : ℝ) :
    unscaledCounterexampleF x = -100 * x * (x ^ 2 - 1) ^ 2 * Real.exp (-x ^ 2) := by rfl

/-- `unscaledCounterexampleF` satisfies all conclusions of Lemma `fc` for `E = {-1, 1}` (`k = ∞`):
odd, `C^∞`, vanishing iff `x ∈ {-1, 1} ∪ {0}`, and `x f(x) < 0` outside `{-1, 1} ∪ {0}`. -/
theorem unscaledCounterexampleF_spec :
    (∀ x, unscaledCounterexampleF (-x) = -unscaledCounterexampleF x) ∧
    ContDiff ℝ ∞ unscaledCounterexampleF ∧
    (∀ x, unscaledCounterexampleF x = 0 ↔ x ∈ ({-1, 1} : Set ℝ) ∪ {0}) ∧
    (∀ x, x ∉ ({-1, 1} : Set ℝ) ∪ {0} → x * unscaledCounterexampleF x < 0) := by
  refine ⟨fun x ↦ by simp [unscaledCounterexampleF], ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact (((contDiff_const.mul contDiff_id).mul
      (((contDiff_id.pow 2).sub contDiff_const).pow 2)).mul
      (contDiff_id.pow 2).neg.exp)
  · rw [unscaledCounterexampleF_def, mul_eq_zero, or_iff_left (Real.exp_pos _).ne', mul_eq_zero,
      mul_eq_zero, or_iff_right (by norm_num : (-100 : ℝ) ≠ 0), pow_eq_zero_iff (by norm_num),
      sub_eq_zero, sq_eq_one_iff]
    simp [or_comm]
  · have hx0 : x ≠ 0 := fun h ↦ hx (Or.inr h)
    have hx1 : x ^ 2 - 1 ≠ 0 := fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl <;> simp at hx
    have hmul : x * unscaledCounterexampleF x =
        -100 * x ^ 2 * (x ^ 2 - 1) ^ 2 * Real.exp (-x ^ 2) := by
      rw [unscaledCounterexampleF_def]; ring
    rw [hmul]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hsq : 0 < (x ^ 2 - 1) ^ 2 := sq_pos_of_ne_zero hx1
    have hexp : 0 < Real.exp (-x ^ 2) := Real.exp_pos _
    nlinarith [mul_pos (mul_pos hx2 hsq) hexp]

/-- Unscaled potential `V(x) = -x² + x² f(x)` and vector field Eq. (23)
(`sewedfocusv6.tex:517`) with `f = unscaledCounterexampleF`. -/
noncomputable def unscaledAbovenewPot (x : ℝ) : ℝ :=
  -x ^ 2 + x ^ 2 * unscaledCounterexampleF x

/-- Unscaled Filippov system Eq. (23) (`sewedfocusv6.tex:517`) for
`f = unscaledCounterexampleF`. -/
noncomputable def unscaledAbovenewField : PlanarSwitchedField :=
  fieldOfPot unscaledAbovenewPot

/-- Disproof of the no-sign-change claim on complementary intervals `J_i` at `sewedfocusv6.tex:542`:
for `unscaledAbovenewField` (built from `unscaledCounterexampleF` for `E = {-1, 1}` without an
amplitude factor `ε`), `Q⁺(x, 0)` changes sign on `(-1, 0)`. -/
theorem unscaledAbovenew_qPlus_changes_sign :
    (∃ x₁ ∈ Ioo (-1 : ℝ) 0, 0 < unscaledAbovenewField.qPlus (x₁, 0)) ∧
    (∃ x₂ ∈ Ioo (-1 : ℝ) 0, unscaledAbovenewField.qPlus (x₂, 0) < 0) := by
  have hcd : ContDiff ℝ 1 unscaledAbovenewPot := by
    have h1 : ContDiff ℝ 1 unscaledCounterexampleF :=
      unscaledCounterexampleF_spec.2.1.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    exact (contDiff_id.pow 2).neg.add ((contDiff_id.pow 2).mul h1)
  have hdiff : Differentiable ℝ unscaledAbovenewPot := hcd.differentiable (by simp)
  have hexp_lb : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hV_m1 : unscaledAbovenewPot (-1) = -1 := by
    simp [unscaledAbovenewPot, unscaledCounterexampleF]
  have hV_0 : unscaledAbovenewPot 0 = 0 := by
    simp [unscaledAbovenewPot]
  have hV_mhalf : 0 < unscaledAbovenewPot (-(1 / 2)) := by
    have hval : unscaledAbovenewPot (-(1 / 2)) =
        -1 / 4 + (225 / 32 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
      dsimp [unscaledAbovenewPot, unscaledCounterexampleF]
      ring_nf
    rw [hval]
    nlinarith
  have hV_half : unscaledAbovenewPot (1 / 2) < -1 := by
    have hval : unscaledAbovenewPot (1 / 2) =
        -1 / 4 - (225 / 32 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
      dsimp [unscaledAbovenewPot, unscaledCounterexampleF]
      ring_nf
    rw [hval]
    nlinarith
  obtain ⟨x₁, hx₁, hx₁_slope⟩ := exists_hasDerivAt_eq_slope unscaledAbovenewPot
    (deriv unscaledAbovenewPot) (by norm_num : (-1 : ℝ) < -(1 / 2)) hcd.continuous.continuousOn
    fun x _ ↦ (hdiff x).hasDerivAt
  obtain ⟨x₂, hx₂, hx₂_slope⟩ := exists_hasDerivAt_eq_slope unscaledAbovenewPot
    (deriv unscaledAbovenewPot) (by norm_num : -(1 / 2 : ℝ) < 0) hcd.continuous.continuousOn
    fun x _ ↦ (hdiff x).hasDerivAt
  have hx₁_pos : 0 < deriv unscaledAbovenewPot x₁ := by
    rw [hx₁_slope, hV_m1]
    exact div_pos (by linarith) (by norm_num)
  have hx₂_neg : deriv unscaledAbovenewPot x₂ < 0 := by
    rw [hx₂_slope, hV_0]
    exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
  exact ⟨⟨x₁, ⟨hx₁.1, hx₁.2.trans (by norm_num)⟩, hx₁_pos⟩,
    ⟨x₂, ⟨(by norm_num : (-1 : ℝ) < -(1 / 2)).trans hx₂.1, hx₂.2⟩, hx₂_neg⟩⟩

/-- Without amplitude scaling `ε`, the upper trajectory starting at `(-1, 0)` cannot connect to
`(1, 0)` (`¬ UpperArcConnects unscaledAbovenewField (-1) 1`), because `V(1/2) < V(-1)` forces
any upper solution `y(x) = V(x) - V(-1)` negative at `x = 1/2`. -/
theorem unscaledAbovenew_not_upperArcConnects :
    ¬ UpperArcConnects unscaledAbovenewField (-1) 1 := by
  rintro ⟨a, b, γ, hγ, _, hga, hgb⟩
  have hcd : ContDiff ℝ 1 unscaledAbovenewPot := by
    have h1 : ContDiff ℝ 1 unscaledCounterexampleF :=
      unscaledCounterexampleF_spec.2.1.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    exact (contDiff_id.pow 2).neg.add ((contDiff_id.pow 2).mul h1)
  have hdiff : Differentiable ℝ unscaledAbovenewPot := hcd.differentiable (by simp)
  let Φ : ℝ → ℝ := fun t ↦ (γ t).2 - unscaledAbovenewPot (γ t).1
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    (continuous_snd.comp_continuousOn hγ.2.1).sub
      (hcd.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hγ.2.1))
  have hΦ_deriv : ∀ t ∈ Ioo a b, HasDerivAt Φ 0 t := fun t ht ↦ by
    have hd := (hγ.2.2.1 t ht).2
    have hd1 : HasDerivAt (fun τ ↦ (γ τ).1) 1 t := hasDerivAt_fst_comp hd
    have hd2 : HasDerivAt (fun τ ↦ (γ τ).2) (deriv unscaledAbovenewPot (γ t).1) t :=
      hasDerivAt_snd_comp hd
    have hdV := (hdiff (γ t).1).hasDerivAt.comp t hd1
    simpa [Φ] using (hd2.fun_sub hdV).congr_deriv (by ring)
  have hΦ_const : ∀ t ∈ Icc a b, Φ t = Φ a := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rfl
    · have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) hlt (hΦ_cont.mono hsub)
        fun s hs ↦ hΦ_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩
      have h0 : (Φ t - Φ a) / (t - a) = 0 := hc.symm
      rcases div_eq_zero_iff.mp h0 with h | h
      · linarith
      · exfalso; linarith
  have hx_cont : ContinuousOn (fun t ↦ (γ t).1) (Icc a b) :=
    continuous_fst.comp_continuousOn hγ.2.1
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hγ.1.le hx_cont
    (show (1 / 2 : ℝ) ∈ Icc ((fun t ↦ (γ t).1) a) ((fun t ↦ (γ t).1) b) from
      ⟨by dsimp only; rw [hga]; norm_num, by dsimp only; rw [hgb]; norm_num⟩)
  dsimp only at ht₀_eq
  have ht₀_oo : t₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht₀_mem.1 fun h ↦ by rw [← h, hga] at ht₀_eq; norm_num at ht₀_eq,
     lt_of_le_of_ne ht₀_mem.2 fun h ↦ by rw [h, hgb] at ht₀_eq; norm_num at ht₀_eq⟩
  have hΦ_t₀ := hΦ_const t₀ ht₀_mem
  have hΦ_a : Φ a = -unscaledAbovenewPot (-1) := by simp [Φ, hga]
  rw [hΦ_a] at hΦ_t₀
  have hV_m1 : unscaledAbovenewPot (-1) = -1 := by
    simp [unscaledAbovenewPot, unscaledCounterexampleF]
  have hexp_lb : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hV_half : unscaledAbovenewPot (1 / 2) < -1 := by
    have hval : unscaledAbovenewPot (1 / 2) =
        -1 / 4 - (225 / 32 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
      dsimp [unscaledAbovenewPot, unscaledCounterexampleF]
      ring_nf
    rw [hval]
    nlinarith
  have hy_pos : 0 < (γ t₀).2 := (hγ.2.2.1 t₀ ht₀_oo).1
  dsimp [Φ] at hΦ_t₀
  rw [ht₀_eq, hV_m1] at hΦ_t₀
  linarith

end Papers.arxiv_2306_09743
