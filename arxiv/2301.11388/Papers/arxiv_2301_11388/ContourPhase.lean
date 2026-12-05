module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2301_11388.Defs
public import Papers.arxiv_2301_11388.HalfLineJost
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.LogDerivFTC

/-!
# Continuous Phase Lifts and Log-Derivative Fundamental Theorem

This module develops the topological and complex-analytic machinery supporting the contour argument
principle (`\eqref{arg_prin}`) and Levinson's formula in Section 3 of
`arXiv:2301.11388v2`:

* Holomorphicity of `charNumN` on the open upper half-plane for `halfLineJost` and `freeDenom`.
* Existence, uniqueness up to `2\pi\mathbb{Z}`, uniform-perturbation stability, closed-loop and
  fixed-endpoint homotopy invariance of continuous phase lifts `HasContinuousPhaseOn`.
* Identification of the logarithmic-derivative contour integral and winding number along a closed
  piecewise-`C^1` loop with total phase variation `(\Phi(b) - \Phi(a)) / (2\pi)`.

All proofs use standard Lean axioms only.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_2301_11388

/-! ### Section 1: Upper Half-Plane Holomorphicity of Characteristic Numerator and Denominator -/

/-- The free denominator `freeDenom a b c d` is entire (holomorphic on `\mathbb{C}`). -/
theorem differentiable_freeDenom (a b c d : ℝ) : Differentiable ℂ (freeDenom a b c d) := by
  rw [show freeDenom a b c d = fun ζ : ℂ ↦
      ((a : ℂ) - (d : ℂ)) * I * ζ - ((b : ℂ) * ζ ^ 2 + (c : ℂ)) from
    funext fun ζ ↦ freeDenom_def a b c d ζ]
  exact ((differentiable_const _).mul differentiable_id).sub
    (((differentiable_const _).mul (differentiable_id.pow 2)).add (differentiable_const _))

/-- The cleared-denominator characteristic numerator built from `halfLineJost` and
`halfLineJostDeriv` for `L^1` potentials is holomorphic on the open upper half-plane. -/
theorem differentiableOn_charNumN_halfLineJost_uhp (a b c d : ℝ)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    DifferentiableOn ℂ
      (fun ζ ↦ charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0))
      {ζ : ℂ | 0 < ζ.im} := by
  have hw₁ := differentiableOn_halfLineJost hV₁ le_rfl
  have hw₁' := differentiableOn_halfLineJostDeriv hV₁ le_rfl
  have hw₂ := differentiableOn_halfLineJost hV₂ le_rfl
  have hw₂' := differentiableOn_halfLineJostDeriv hV₂ le_rfl
  rw [show (fun ζ ↦ charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0)) =
      fun ζ ↦ (a : ℂ) * halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 -
        (d : ℂ) * halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 +
        (b : ℂ) * halfLineJostDeriv V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 -
        (c : ℂ) * halfLineJost V₁ ζ 0 * halfLineJost V₂ ζ 0 from
    funext fun _ ↦ charNumN_def ..]
  exact (((((differentiableOn_const _).mul hw₁').mul hw₂).sub
      (((differentiableOn_const _).mul hw₁).mul hw₂')).add
    (((differentiableOn_const _).mul hw₁').mul hw₂')).sub
    (((differentiableOn_const _).mul hw₁).mul hw₂)

/-- Transport of upper half-plane holomorphicity of `charNumN` along pointwise equality on
`\{\zeta \in \mathbb{C} \mid \mathrm{Im}\,\zeta > 0\}`. -/
theorem differentiableOn_charNumN_of_eq_halfLineJost_uhp (a b c d : ℝ)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂)
    {w₁ w₁' w₂ w₂' : ℂ → ℂ}
    (hw₁ : ∀ ζ : ℂ, 0 < ζ.im → w₁ ζ = halfLineJost V₁ ζ 0)
    (hw₁' : ∀ ζ : ℂ, 0 < ζ.im → w₁' ζ = halfLineJostDeriv V₁ ζ 0)
    (hw₂ : ∀ ζ : ℂ, 0 < ζ.im → w₂ ζ = halfLineJost V₂ ζ 0)
    (hw₂' : ∀ ζ : ℂ, 0 < ζ.im → w₂' ζ = halfLineJostDeriv V₂ ζ 0) :
    DifferentiableOn ℂ
      (fun ζ ↦ charNumN a b c d (w₁ ζ) (w₁' ζ) (w₂ ζ) (w₂' ζ))
      {ζ : ℂ | 0 < ζ.im} :=
  (differentiableOn_charNumN_halfLineJost_uhp a b c d hV₁ hV₂).congr fun ζ hζ ↦ by
    rw [hw₁ ζ hζ, hw₁' ζ hζ, hw₂ ζ hζ, hw₂' ζ hζ]

/-! ### Section 2: Continuous Phase Lifts, Homotopy Invariance, and Log-Derivative FTC -/

/-- A real-valued function `\Phi` is a continuous phase lift of `\gamma : \mathbb{R} \to \mathbb{C}`
on `[a, b]` if `\Phi` is continuous on `[a, b]` and `\gamma(t) = \|\gamma(t)\| e^{i \Phi(t)}`. -/
def HasContinuousPhaseOn (γ : ℝ → ℂ) (Φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn Φ (Icc a b) ∧
    ∀ t ∈ Icc a b, γ t = (‖γ t‖ : ℂ) * Complex.exp (I * (Φ t : ℂ))

/-- Definitional unfolding of `HasContinuousPhaseOn`. -/
theorem hasContinuousPhaseOn_def (γ : ℝ → ℂ) (Φ : ℝ → ℝ) (a b : ℝ) :
    HasContinuousPhaseOn γ Φ a b =
      (ContinuousOn Φ (Icc a b) ∧
        ∀ t ∈ Icc a b, γ t = (‖γ t‖ : ℂ) * Complex.exp (I * (Φ t : ℂ))) := by
  rw [HasContinuousPhaseOn]

/-- Characterization of `HasContinuousPhaseOn`. -/
@[grind =]
theorem hasContinuousPhaseOn_iff {γ : ℝ → ℂ} {Φ : ℝ → ℝ} {a b : ℝ} :
    HasContinuousPhaseOn γ Φ a b ↔
      ContinuousOn Φ (Icc a b) ∧
        ∀ t ∈ Icc a b, γ t = (‖γ t‖ : ℂ) * Complex.exp (I * (Φ t : ℂ)) := by
  rw [HasContinuousPhaseOn]

/-- A continuous real-valued function on a preconnected set taking integer-multiple values is
constant. -/
theorem eq_of_isPreconnected_int_valued {s : Set ℝ} (hs : IsPreconnected s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s) (hint : ∀ x ∈ s, ∃ n : ℤ, g x = n)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : g x = g y := by
  obtain ⟨m, hm⟩ := hint y hy
  let U : Set ℝ := Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)
  let V : Set ℝ := Iio ((m : ℝ) - 1 / 2) ∪ Ioi ((m : ℝ) + 1 / 2)
  obtain ⟨u, hu_open, hu_eq⟩ := continuousOn_iff'.mp hg U isOpen_Ioo
  obtain ⟨v, hv_open, hv_eq⟩ := continuousOn_iff'.mp hg V (isOpen_Iio.union isOpen_Ioi)
  have hsep : ∀ {k : ℤ}, k ≠ m → (k : ℝ) ∉ U ∧ (k : ℝ) ∈ V := fun {k} hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      exact ⟨fun h ↦ by linarith [h.1], Or.inl (show (k : ℝ) < (m : ℝ) - 1 / 2 by linarith)⟩
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      exact ⟨fun h ↦ by linarith [h.2], Or.inr (show (m : ℝ) + 1 / 2 < (k : ℝ) by linarith)⟩
  have hcov : s ⊆ u ∪ v := fun z hz ↦ by
    obtain ⟨n, hn⟩ := hint z hz
    by_cases hnm : n = m
    · have hzU : z ∈ g ⁻¹' U ∩ s := ⟨by
        simp only [mem_preimage, U, mem_Ioo, hn, hnm]; exact ⟨by linarith, by linarith⟩, hz⟩
      exact Or.inl ((hu_eq ▸ hzU : z ∈ u ∩ s).1)
    · have hzV : z ∈ g ⁻¹' V ∩ s := ⟨by simp only [mem_preimage, hn]; exact (hsep hnm).2, hz⟩
      exact Or.inr ((hv_eq ▸ hzV : z ∈ v ∩ s).1)
  have hdisj : s ∩ (u ∩ v) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzs hzu hzv
    have hzU := (hu_eq.symm ▸ (⟨hzu, hzs⟩ : z ∈ u ∩ s) : z ∈ g ⁻¹' U ∩ s).1
    have hzV := (hv_eq.symm ▸ (⟨hzv, hzs⟩ : z ∈ v ∩ s) : z ∈ g ⁻¹' V ∩ s).1
    simp only [mem_preimage, U, mem_Ioo] at hzU
    simp only [mem_preimage, V, mem_union, mem_Iio, mem_Ioi] at hzV
    rcases hzV with hlt | hgt <;> linarith
  have hyU : y ∈ g ⁻¹' U ∩ s := ⟨by
    simp only [mem_preimage, U, mem_Ioo, hm]; exact ⟨by linarith, by linarith⟩, hy⟩
  have hx_u : x ∈ u := by
    by_contra hxu
    have hxv : x ∈ v := (hcov hx).resolve_left hxu
    obtain ⟨z, hz⟩ := hs u v hu_open hv_open hcov ⟨y, hy, (hu_eq ▸ hyU : y ∈ u ∩ s).1⟩ ⟨x, hx, hxv⟩
    rw [hdisj] at hz; exact hz
  have hxU : g x ∈ U := (hu_eq.symm ▸ (⟨hx_u, hx⟩ : x ∈ u ∩ s) : x ∈ g ⁻¹' U ∩ s).1
  obtain ⟨k, hk⟩ := hint x hx
  have hkm : k = m := by_contra fun hne ↦ (hsep hne).1 (hk ▸ hxU)
  rw [hk, hm, hkm]

/-- Equality of unit complex exponentials yields an integer multiple of `2\pi`. -/
theorem exists_int_sub_eq_mul_two_pi_of_exp_eq {θ₁ θ₂ : ℝ}
    (h : Complex.exp (I * (θ₁ : ℂ)) = Complex.exp (I * (θ₂ : ℂ))) :
    ∃ n : ℤ, θ₁ - θ₂ = (n : ℝ) * (2 * Real.pi) := by
  have hexp_one : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) = 1 := by
    rw [ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, mul_comm _ I, h,
      mul_comm (θ₂ : ℂ) I, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have him := congr_arg Complex.im hn
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, zero_add,
    intCast_im, re_ofNat, mul_re, sub_zero, intCast_re] at him
  exact ⟨n, by linarith⟩

/-- Existence of a continuous phase lift for any continuous non-vanishing complex curve on
`[a, b]`. -/
theorem exists_hasContinuousPhaseOn_of_continuousOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hne : ∀ t ∈ Icc a b, γ t ≠ 0) :
    ∃ Φ : ℝ → ℝ, HasContinuousPhaseOn γ Φ a b := by
  obtain ⟨N, s, _, _, _, _, _, _, _, hcont, hpolar⟩ :=
    TauCeti.Contour.exists_continuousOn_arg_lift_with_partition (w := 0) hab hγ hne
  exact ⟨fun t ↦ Complex.arg (γ a - 0) +
      ∑ j ∈ Finset.range N, (Complex.log (TauCeti.Contour.segRatio γ 0 (s j) (s (j + 1)) t)).im,
    hcont, fun t ht ↦ by simpa only [sub_zero] using hpolar t ht⟩

/-- Any two continuous phase lifts of a non-vanishing curve on `[a, b]` differ by a constant
integer multiple of `2\pi`. -/
theorem hasContinuousPhaseOn_sub_eq_const_mul_two_pi {γ : ℝ → ℂ} {Φ₁ Φ₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, γ t ≠ 0)
    (h₁ : HasContinuousPhaseOn γ Φ₁ a b) (h₂ : HasContinuousPhaseOn γ Φ₂ a b) :
    ∃ n : ℤ, ∀ t ∈ Icc a b, Φ₁ t - Φ₂ t = (n : ℝ) * (2 * Real.pi) := by
  rw [hasContinuousPhaseOn_iff] at h₁ h₂
  let g : ℝ → ℝ := fun t ↦ (Φ₁ t - Φ₂ t) / (2 * Real.pi)
  have hg_int : ∀ t ∈ Icc a b, ∃ n : ℤ, g t = n := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_int_sub_eq_mul_two_pi_of_exp_eq
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht)))
        ((h₁.2 t ht).symm.trans (h₂.2 t ht)))
    exact ⟨n, by dsimp [g]; rw [hn, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  obtain ⟨n, hn⟩ := hg_int a (left_mem_Icc.mpr hab)
  refine ⟨n, fun t ht ↦ ?_⟩
  have heq := (eq_of_isPreconnected_int_valued isPreconnected_Icc
    ((h₁.1.sub h₂.1).div_const (2 * Real.pi)) hg_int ht (left_mem_Icc.mpr hab)).trans hn
  simpa [g, div_mul_cancel₀ _ Real.two_pi_pos.ne'] using congr_arg (· * (2 * Real.pi)) heq

/-- Any two continuous phase lifts of a non-vanishing curve on `[a, b]` have the same total
variation `\Phi(b) - \Phi(a)`. -/
theorem phase_variation_eq_of_hasContinuousPhaseOn {γ : ℝ → ℂ} {Φ₁ Φ₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, γ t ≠ 0)
    (h₁ : HasContinuousPhaseOn γ Φ₁ a b) (h₂ : HasContinuousPhaseOn γ Φ₂ a b) :
    Φ₁ b - Φ₁ a = Φ₂ b - Φ₂ a := by
  obtain ⟨n, hn⟩ := hasContinuousPhaseOn_sub_eq_const_mul_two_pi hab hne h₁ h₂
  linarith [hn b (right_mem_Icc.mpr hab), hn a (left_mem_Icc.mpr hab)]

/-- Existence of a continuous phase lift anchored at `t_0 \in [a, b]` with value `\theta_0`. -/
theorem exists_hasContinuousPhaseOn_with_val {γ : ℝ → ℂ} {a b t₀ θ₀ : ℝ}
    (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hγ : ContinuousOn γ (Icc a b))
    (hne : ∀ t ∈ Icc a b, γ t ≠ 0)
    (hθ₀ : γ t₀ = (‖γ t₀‖ : ℂ) * Complex.exp (I * (θ₀ : ℂ))) :
    ∃ Φ : ℝ → ℝ, HasContinuousPhaseOn γ Φ a b ∧ Φ t₀ = θ₀ := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_hasContinuousPhaseOn_of_continuousOn hab hγ hne
  rw [hasContinuousPhaseOn_iff] at hΦ₀
  obtain ⟨n, hn⟩ := exists_int_sub_eq_mul_two_pi_of_exp_eq
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t₀ ht₀)))
      (hθ₀.symm.trans (hΦ₀.2 t₀ ht₀)))
  refine ⟨fun t ↦ Φ₀ t + (n : ℝ) * (2 * Real.pi), ?_, by linarith⟩
  rw [hasContinuousPhaseOn_iff]
  refine ⟨hΦ₀.1.add continuousOn_const, fun t ht ↦ ?_⟩
  conv_lhs => rw [hΦ₀.2 t ht]
  congr 1; push_cast
  rw [mul_add, Complex.exp_add, show I * ((n : ℂ) * (2 * (Real.pi : ℂ))) =
    (n : ℂ) * (2 * (Real.pi : ℂ) * I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Restriction of a continuous phase lift to a subinterval `[c, d] \subseteq [a, b]`. -/
theorem HasContinuousPhaseOn.mono {γ : ℝ → ℂ} {Φ : ℝ → ℝ} {a b c d : ℝ}
    (hΦ : HasContinuousPhaseOn γ Φ a b) (hcd : Icc c d ⊆ Icc a b) :
    HasContinuousPhaseOn γ Φ c d :=
  hasContinuousPhaseOn_iff.mpr ⟨(hasContinuousPhaseOn_iff.mp hΦ).1.mono hcd,
    fun t ht ↦ (hasContinuousPhaseOn_iff.mp hΦ).2 t (hcd ht)⟩

/-- Reparameterization of a continuous phase lift along a continuous map `\varphi`. -/
theorem HasContinuousPhaseOn.comp {γ : ℝ → ℂ} {Φ φ : ℝ → ℝ} {a b c d : ℝ}
    (hΦ : HasContinuousPhaseOn γ Φ a b) (hφ : ContinuousOn φ (Icc c d))
    (hmaps : MapsTo φ (Icc c d) (Icc a b)) : HasContinuousPhaseOn (γ ∘ φ) (Φ ∘ φ) c d :=
  hasContinuousPhaseOn_iff.mpr ⟨(hasContinuousPhaseOn_iff.mp hΦ).1.comp hφ hmaps,
    fun t ht ↦ (hasContinuousPhaseOn_iff.mp hΦ).2 (φ t) (hmaps ht)⟩

/-- Congruence of `HasContinuousPhaseOn` for curves agreeing on `[a, b]`. -/
theorem HasContinuousPhaseOn.congr_curve {γ₁ γ₂ : ℝ → ℂ} {Φ : ℝ → ℝ} {a b : ℝ}
    (hΦ : HasContinuousPhaseOn γ₁ Φ a b) (heq : ∀ t ∈ Icc a b, γ₂ t = γ₁ t) :
    HasContinuousPhaseOn γ₂ Φ a b :=
  hasContinuousPhaseOn_iff.mpr ⟨(hasContinuousPhaseOn_iff.mp hΦ).1,
    fun t ht ↦ by rw [heq t ht]; exact (hasContinuousPhaseOn_iff.mp hΦ).2 t ht⟩

/-- For a closed non-vanishing curve `\gamma(a) = \gamma(b)`, any continuous phase variation is an
integer multiple of `2\pi`. -/
theorem exists_int_phase_variation_of_closed {γ : ℝ → ℂ} {Φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hclosed : γ a = γ b) (hne : γ a ≠ 0) (hΦ : HasContinuousPhaseOn γ Φ a b) :
    ∃ n : ℤ, Φ b - Φ a = (n : ℝ) * (2 * Real.pi) := by
  have h := hasContinuousPhaseOn_iff.mp hΦ
  have hb := h.2 b (right_mem_Icc.mpr hab); rw [← hclosed] at hb
  exact exists_int_sub_eq_mul_two_pi_of_exp_eq (mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
    (hb.symm.trans (h.2 a (left_mem_Icc.mpr hab))))

/-- Endpoint-argument difference formula under a uniform perturbation
`\|\gamma_2(t) - \gamma_1(t)\| < \|\gamma_1(t)\|`: the change in total phase variation equals
`\arg(\gamma_2(b) / \gamma_1(b)) - \arg(\gamma_2(a) / \gamma_1(a))`. -/
theorem phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt {γ₁ γ₂ : ℝ → ℂ} {Φ₁ Φ₂ : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hpert : ∀ t ∈ Icc a b, ‖γ₂ t - γ₁ t‖ < ‖γ₁ t‖)
    (h₁ : HasContinuousPhaseOn γ₁ Φ₁ a b) (h₂ : HasContinuousPhaseOn γ₂ Φ₂ a b) :
    (Φ₂ b - Φ₂ a) - (Φ₁ b - Φ₁ a) =
      Complex.arg (γ₂ b / γ₁ b) - Complex.arg (γ₂ a / γ₁ a) := by
  have hne₁ : ∀ t ∈ Icc a b, γ₁ t ≠ 0 := fun t ht ↦
    norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hpert t ht))
  have hslit : ∀ t ∈ Icc a b, γ₂ t / γ₁ t ∈ Complex.slitPlane := fun t ht ↦ by
    have hlt1 : ‖γ₂ t / γ₁ t - 1‖ < 1 := by
      rw [show γ₂ t / γ₁ t - 1 = (γ₂ t - γ₁ t) / γ₁ t by field_simp [hne₁ t ht], norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (hne₁ t ht))).mpr (hpert t ht)
    rw [Complex.mem_slitPlane_iff]; left
    have hre := neg_le_of_abs_le (Complex.abs_re_le_norm (γ₂ t / γ₁ t - 1))
    simp only [sub_re, one_re] at hre; linarith
  have hne₂ : ∀ t ∈ Icc a b, γ₂ t ≠ 0 := fun t ht h0 ↦ by
    have hs := hslit t ht; rw [h0, zero_div] at hs; exact Complex.zero_notMem_slitPlane hs
  let ψ : ℝ → ℝ := fun t ↦ Φ₁ t + Complex.arg (γ₂ t / γ₁ t)
  have hψ : HasContinuousPhaseOn γ₂ ψ a b := by
    rw [hasContinuousPhaseOn_iff] at h₁ ⊢
    refine ⟨h₁.1.add fun t ht ↦ (Complex.continuousAt_arg (hslit t ht)).tendsto.comp
        ((hγ₂.div hγ₁ hne₁) t ht), fun t ht ↦ ?_⟩
    have hratio : γ₂ t / γ₁ t =
        (‖γ₂ t / γ₁ t‖ : ℂ) * Complex.exp (I * (Complex.arg (γ₂ t / γ₁ t) : ℂ)) := by
      rw [mul_comm I, Complex.norm_mul_exp_arg_mul_I]
    have hnorm : (‖γ₂ t‖ : ℂ) = (‖γ₁ t‖ : ℂ) * (‖γ₂ t / γ₁ t‖ : ℂ) := by
      rw [norm_div]; push_cast; field_simp [norm_ne_zero_iff.mpr (hne₁ t ht)]
    dsimp [ψ]; push_cast; rw [mul_add, Complex.exp_add, hnorm]
    calc γ₂ t = γ₁ t * (γ₂ t / γ₁ t) := by field_simp [hne₁ t ht]
      _ = ((‖γ₁ t‖ : ℂ) * Complex.exp (I * (Φ₁ t : ℂ))) *
            ((‖γ₂ t / γ₁ t‖ : ℂ) * Complex.exp (I * (Complex.arg (γ₂ t / γ₁ t) : ℂ))) := by
          rw [← h₁.2 t ht, ← hratio]
      _ = _ := by ring
  have huniq := phase_variation_eq_of_hasContinuousPhaseOn hab hne₂ h₂ hψ
  dsimp [ψ] at huniq; linarith

/-- Uniform perturbation invariance of phase variation when `\|\gamma_2 - \gamma_1\| < \|\gamma_1\|`
and `\gamma_2(b) / \gamma_1(b) = \gamma_2(a) / \gamma_1(a)`. -/
theorem phase_variation_eq_of_norm_sub_lt {γ₁ γ₂ : ℝ → ℂ} {Φ₁ Φ₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hpert : ∀ t ∈ Icc a b, ‖γ₂ t - γ₁ t‖ < ‖γ₁ t‖)
    (hend : γ₂ b / γ₁ b = γ₂ a / γ₁ a)
    (h₁ : HasContinuousPhaseOn γ₁ Φ₁ a b) (h₂ : HasContinuousPhaseOn γ₂ Φ₂ a b) :
    Φ₂ b - Φ₂ a = Φ₁ b - Φ₁ a := by
  have h := phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt hab hγ₁ hγ₂ hpert h₁ h₂
  rw [hend, sub_self] at h; linarith

private lemma phase_variation_homotopy_general {H : ℝ → ℝ → ℂ} {Φ₀ Φ₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hH : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, H s t ≠ 0)
    (hend : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, H s₂ b / H s₁ b = H s₂ a / H s₁ a)
    (hΦ₀ : HasContinuousPhaseOn (H 0) Φ₀ a b) (hΦ₁ : HasContinuousPhaseOn (H 1) Φ₁ a b) :
    Φ₁ b - Φ₁ a = Φ₀ b - Φ₀ a := by
  have hslice : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (H s) (Icc a b) := fun s hs ↦
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hs, ht⟩
  have hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Φ : ℝ → ℝ, HasContinuousPhaseOn (H s) Φ a b :=
    fun s hs ↦ exists_hasContinuousPhaseOn_of_continuousOn hab (hslice s hs) (hne s hs)
  classical
  let v : ℝ → ℝ := fun s ↦
    if hs : s ∈ Icc (0 : ℝ) 1 then
      Classical.choose (hex s hs) b - Classical.choose (hex s hs) a
    else 0
  have hv_eq : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {Φ : ℝ → ℝ},
      HasContinuousPhaseOn (H s) Φ a b → v s = Φ b - Φ a := by
    intro s hs Φ hΦ; dsimp [v]; split_ifs
    exact phase_variation_eq_of_hasContinuousPhaseOn hab (hne s hs)
      (Classical.choose_spec (hex s hs)) hΦ
  have hv_cont : ContinuousOn v (Icc (0 : ℝ) 1) := fun s₀ hs₀ ↦ by
    obtain ⟨t₀, ht₀, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) (hslice s₀ hs₀).norm
    have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp hunif ‖H s₀ t₀‖ (norm_pos_iff.mpr (hne s₀ hs₀ t₀ ht₀))
    rw [Metric.continuousWithinAt_iff]
    refine fun ε hε ↦ ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
    have hpert : ∀ t ∈ Icc a b, ‖H s t - H s₀ t‖ < ‖H s₀ t‖ := fun t ht ↦ by
      have hp : dist (s, t) (s₀, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      exact lt_of_lt_of_le
        (dist_eq_norm (H s t) (H s₀ t) ▸ hδ (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hp) (ht₀_min ht)
    have hveq : v s = v s₀ := by
      rw [hv_eq hs (Classical.choose_spec (hex s hs)),
        hv_eq hs₀ (Classical.choose_spec (hex s₀ hs₀))]
      exact phase_variation_eq_of_norm_sub_lt hab (hslice s₀ hs₀) (hslice s hs) hpert
        (hend s₀ hs₀ s hs) (Classical.choose_spec (hex s₀ hs₀)) (Classical.choose_spec (hex s hs))
    rw [hveq, dist_self]; exact hε
  let g : ℝ → ℝ := fun s ↦ (v s - v 0) / (2 * Real.pi)
  have hg_int : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, g s = n := fun s hs ↦ by
    obtain ⟨Φs, hΦs⟩ := hex s hs
    have hvs := hv_eq hs hΦs; have hv0 := hv_eq (left_mem_Icc.mpr zero_le_one) hΦ₀
    rw [hasContinuousPhaseOn_iff] at hΦs hΦ₀
    have hne_0a := hne 0 (left_mem_Icc.mpr zero_le_one) a (left_mem_Icc.mpr hab)
    have hne_0b := hne 0 (left_mem_Icc.mpr zero_le_one) b (right_mem_Icc.mpr hab)
    have hrat : H s b / H s a = H 0 b / H 0 a := by
      have h1 := congr_arg (· * (H 0 b * H 0 a)) (hend 0 (left_mem_Icc.mpr zero_le_one) s hs)
      field_simp [hne_0a, hne_0b] at h1
      field_simp [hne s hs a (left_mem_Icc.mpr hab), hne_0a]; linear_combination h1
    have hdiv_s : H s b / H s a =
        ((‖H s b‖ / ‖H s a‖ : ℝ) : ℂ) * Complex.exp (I * ((Φs b - Φs a : ℝ) : ℂ)) := by
      conv_lhs => rw [hΦs.2 b (right_mem_Icc.mpr hab), hΦs.2 a (left_mem_Icc.mpr hab)]
      rw [ofReal_sub, mul_sub, Complex.exp_sub, ofReal_div]; ring
    have hdiv_0 : H 0 b / H 0 a =
        ((‖H 0 b‖ / ‖H 0 a‖ : ℝ) : ℂ) * Complex.exp (I * ((Φ₀ b - Φ₀ a : ℝ) : ℂ)) := by
      conv_lhs => rw [hΦ₀.2 b (right_mem_Icc.mpr hab), hΦ₀.2 a (left_mem_Icc.mpr hab)]
      rw [ofReal_sub, mul_sub, Complex.exp_sub, ofReal_div]; ring
    have hpos : ((‖H 0 b‖ / ‖H 0 a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (div_ne_zero (norm_ne_zero_iff.mpr hne_0b) (norm_ne_zero_iff.mpr hne_0a))
    have hnorm : ‖H s b‖ / ‖H s a‖ = ‖H 0 b‖ / ‖H 0 a‖ := by
      simpa [norm_div] using congr_arg norm hrat
    have hexp_eq : Complex.exp (I * ((Φs b - Φs a : ℝ) : ℂ)) =
        Complex.exp (I * ((Φ₀ b - Φ₀ a : ℝ) : ℂ)) :=
      mul_left_cancel₀ hpos (by rw [← hdiv_0, ← hrat, hdiv_s, hnorm])
    obtain ⟨n, hn⟩ := exists_int_sub_eq_mul_two_pi_of_exp_eq hexp_eq
    exact ⟨n, by dsimp [g]; rw [hvs, hv0, hn, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  have h := eq_of_isPreconnected_int_valued isPreconnected_Icc
    ((hv_cont.sub continuousOn_const).div_const (2 * Real.pi)) hg_int
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have hv10 : v 1 = v 0 := by simpa [g, Real.two_pi_pos.ne'] using h
  rw [hv_eq (right_mem_Icc.mpr zero_le_one) hΦ₁, hv_eq (left_mem_Icc.mpr zero_le_one) hΦ₀] at hv10
  exact hv10

/-- **Closed-loop homotopy invariance of phase variation**. -/
theorem phase_variation_homotopy_invariant {H : ℝ → ℝ → ℂ} {Φ₀ Φ₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hH : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H s a = H s b)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, H s t ≠ 0)
    (hΦ₀ : HasContinuousPhaseOn (H 0) Φ₀ a b) (hΦ₁ : HasContinuousPhaseOn (H 1) Φ₁ a b) :
    Φ₁ b - Φ₁ a = Φ₀ b - Φ₀ a :=
  phase_variation_homotopy_general hab hH hne
    (fun s₁ hs₁ s₂ hs₂ ↦ by rw [← hclosed s₁ hs₁, ← hclosed s₂ hs₂]) hΦ₀ hΦ₁

/-- **Fixed-endpoint path homotopy invariance of phase variation**. -/
theorem phase_variation_fixed_endpoint_homotopy {H : ℝ → ℝ → ℂ} {Φ₀ Φ₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hH : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (ha_fix : ∀ s ∈ Icc (0 : ℝ) 1, H s a = H 0 a)
    (hb_fix : ∀ s ∈ Icc (0 : ℝ) 1, H s b = H 0 b)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, H s t ≠ 0)
    (hΦ₀ : HasContinuousPhaseOn (H 0) Φ₀ a b) (hΦ₁ : HasContinuousPhaseOn (H 1) Φ₁ a b) :
    Φ₁ b - Φ₁ a = Φ₀ b - Φ₀ a :=
  phase_variation_homotopy_general hab hH hne
    (fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [hb_fix s₁ hs₁, hb_fix s₂ hs₂, ha_fix s₁ hs₁, ha_fix s₂ hs₂,
        div_self (hne 0 (left_mem_Icc.mpr zero_le_one) b (right_mem_Icc.mpr hab)),
        div_self (hne 0 (left_mem_Icc.mpr zero_le_one) a (left_mem_Icc.mpr hab))])
    hΦ₀ hΦ₁

/-- **Logarithmic-derivative contour integral equals `i` times phase variation** along a closed
piecewise-`C^1` loop `\gamma` on which `D` is analytic and non-vanishing. -/
theorem integral_deriv_smul_logDeriv_eq_phase_variation {γ : ℝ → ℂ} {D : ℂ → ℂ} {Φ : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hD : ∀ t ∈ Icc a b, AnalyticAt ℂ D (γ t)) (hne : ∀ t ∈ Icc a b, D (γ t) ≠ 0)
    (hΦ : HasContinuousPhaseOn (D ∘ γ) Φ a b) :
    ∫ t in a..b, deriv γ t • logDeriv D (γ t) = ((Φ b - Φ a : ℝ) : ℂ) * I := by
  have hγ_uIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hγ_cont : ContinuousOn γ (Icc a b) := hγ_uIcc ▸ hγ.continuousOn
  have hDγ_cont : ContinuousOn (D ∘ γ) (Icc a b) := fun t ht ↦
    (hD t ht).continuousAt.comp_continuousWithinAt (hγ_cont t ht)
  obtain ⟨N, s, _, hs0, hsN, hs_mono, hs_in, hs_ne, hslit, hθ_cont, hθ_polar⟩ :=
    TauCeti.Contour.exists_continuousOn_arg_lift_with_partition (w := 0) hab hDγ_cont hne
  let θ : ℝ → ℝ := fun t ↦ Complex.arg ((D ∘ γ) a - 0) +
    ∑ j ∈ Finset.range N, (Complex.log (TauCeti.Contour.segRatio (D ∘ γ) 0 (s j) (s (j + 1)) t)).im
  have hΦ_eq_θ : Φ b - Φ a = θ b - θ a :=
    phase_variation_eq_of_hasContinuousPhaseOn (γ := D ∘ γ) hab hne hΦ
      ⟨hθ_cont, fun t ht ↦ by simpa only [θ, sub_zero] using hθ_polar t ht⟩
  have hθ_var : θ b - θ a =
      ∑ j ∈ Finset.range N, (Complex.log ((D ∘ γ) (s (j + 1)) / (D ∘ γ) (s j))).im := by
    dsimp [θ]
    rw [TauCeti.Contour.sum_im_log_segRatio_eq_zero_of_le hs_mono (fun j hj ↦ hs_ne j hj.le) hs0.ge,
      TauCeti.Contour.sum_im_log_segRatio_eq_sum_of_le hs_mono hsN.le]
    simp only [sub_zero, add_zero, add_sub_cancel_left]
    rfl
  have hint_all := TauCeti.Contour.intervalIntegrable_deriv_smul_logDeriv hγ
    (fun t ht ↦ hD t (by rwa [← hγ_uIcc])) (fun t ht ↦ hne t (by rwa [← hγ_uIcc]))
  obtain ⟨P, hP_count, hγ_diff⟩ := hγ.exists_countable_differentiableAt
  have hseg : ∀ j < N, ∫ t in s j..s (j + 1), deriv γ t • logDeriv D (γ t) =
      Complex.log ((D ∘ γ) (s (j + 1)) / (D ∘ γ) (s j)) := fun j hj ↦ by
    have hsle : s j ≤ s (j + 1) := hs_mono (Nat.le_succ j)
    have hsub : Icc (s j) (s (j + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (hs_in j hj.le).1 (hs_in (j + 1) hj).2
    have hftc := TauCeti.Contour.integral_deriv_div_sub_eq_log (γ := D ∘ γ)
      (γ' := fun t ↦ deriv D (γ t) * deriv γ t) (w := 0) (a := s j) (b := s (j + 1))
      hP_count (hDγ_cont.mono (by rwa [uIcc_of_le hsle]))
      (fun t ht ↦ by
        rw [min_eq_left hsle, max_eq_right hsle] at ht
        have ht_oo : t ∈ Ioo (min a b) (max a b) \ P := by
          rw [min_eq_left hab, max_eq_right hab]
          exact ⟨⟨lt_of_le_of_lt (hs_in j hj.le).1 ht.1.1,
            lt_of_lt_of_le ht.1.2 (hs_in (j + 1) hj).2⟩, ht.2⟩
        exact ((hD t (hsub (Ioo_subset_Icc_self ht.1))).differentiableAt.hasDerivAt).comp t
          (hγ_diff t ht_oo).hasDerivAt)
      (fun t ht ↦ by rw [uIcc_of_le hsle] at ht; simpa only [sub_zero] using hslit j hj t ht)
      ((hint_all.mono_set (by rw [uIcc_of_le hsle, hγ_uIcc]; exact hsub)).congr fun t _ ↦ by
        simp only [sub_zero, Function.comp_apply, smul_eq_mul, logDeriv_apply]; ring)
    rw [intervalIntegral.integral_congr
      (g := fun t ↦ (deriv D (γ t) * deriv γ t) / ((D ∘ γ) t - 0)) fun t _ ↦ by
      simp only [sub_zero, Function.comp_apply, smul_eq_mul, logDeriv_apply]; ring, hftc]
    simp only [sub_zero]
  have hsum_int : ∫ t in a..b, deriv γ t • logDeriv D (γ t) =
      ∑ j ∈ Finset.range N, Complex.log ((D ∘ γ) (s (j + 1)) / (D ∘ γ) (s j)) := by
    rw [← hs0, ← hsN, ← intervalIntegral.sum_integral_adjacent_intervals (a := s) (n := N)
      (fun j hj ↦ hint_all.mono_set (by
        rw [uIcc_of_le (hs_mono (Nat.le_succ j)), hγ_uIcc]
        exact Icc_subset_Icc (hs_in j hj.le).1 (hs_in (j + 1) hj).2))]
    exact Finset.sum_congr rfl fun j hj ↦ hseg j (Finset.mem_range.mp hj)
  have hre : (∑ j ∈ Finset.range N,
      Complex.log ((D ∘ γ) (s (j + 1)) / (D ∘ γ) (s j))).re = 0 := by
    rw [Complex.re_sum]
    have hterm : ∀ j ∈ Finset.range N,
        (Complex.log ((D ∘ γ) (s (j + 1)) / (D ∘ γ) (s j))).re =
          Real.log ‖(D ∘ γ) (s (j + 1))‖ - Real.log ‖(D ∘ γ) (s j)‖ := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      rw [Complex.log_re, norm_div]
      exact Real.log_div (norm_ne_zero_iff.mpr (hne (s (j + 1)) (hs_in (j + 1) hj')))
        (norm_ne_zero_iff.mpr (hne (s j) (hs_in j hj'.le)))
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j ↦ Real.log ‖(D ∘ γ) (s j)‖),
      hsN, hs0]
    simp only [Function.comp_apply, hclosed, sub_self]
  rw [hsum_int]
  exact Complex.ext (by rw [hre]; simp) (by rw [Complex.im_sum, ← hθ_var, ← hΦ_eq_θ]; simp)

/-- **Winding-number form of the log-derivative / phase-variation identity**. -/
theorem windingNumber_comp_eq_phase_variation_div_two_pi {γ : ℝ → ℂ} {D : ℂ → ℂ} {Φ : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hD : ∀ t ∈ Icc a b, AnalyticAt ℂ D (γ t)) (hne : ∀ t ∈ Icc a b, D (γ t) ≠ 0)
    (hΦ : HasContinuousPhaseOn (D ∘ γ) Φ a b) :
    TauCeti.Contour.windingNumber (D ∘ γ) a b 0 = (((Φ b - Φ a) / (2 * Real.pi) : ℝ) : ℂ) := by
  have hγ_uIcc : uIcc a b = Icc a b := uIcc_of_le hab
  rw [TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv hγ
    (fun t ht ↦ hD t (by rwa [← hγ_uIcc])) (fun t ht ↦ hne t (by rwa [← hγ_uIcc])),
    integral_deriv_smul_logDeriv_eq_phase_variation hab hγ hclosed hD hne hΦ]
  push_cast
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [h2pi, Complex.I_ne_zero]


end Papers.arxiv_2301_11388
