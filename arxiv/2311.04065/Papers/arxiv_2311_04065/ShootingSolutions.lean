module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_04065.ExactSolutions

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Backward Shooting IVP Solutions for the Radiative Heat-Conduction ODE

Construction and ODE properties of the backward shooting initial-value solutions
`heatShootPos B T δ` (`y_{RK-}`, `y_{RK}` for `δ > 0`) and `heatShootZero B T` (`y_{RK+}` for
`δ = 0`) solving `y' = √2 B √(y⁵ - 5y + 4 + δ)` with terminal condition `y(1) = T`.

## Main declarations

* `Papers.arxiv_2311_04065.heatShootPos`, `Papers.arxiv_2311_04065.heatShootPos_at_one`,
  `Papers.arxiv_2311_04065.heatShootPos_integral_eq`,
  `Papers.arxiv_2311_04065.heatShootPos_hasDerivAt`,
  `Papers.arxiv_2311_04065.heatShootPos_hasDerivWithinAt`,
  `Papers.arxiv_2311_04065.heatShootPos_hasDerivAt_second` — backward shooting solutions with
  `δ > 0`.
* `Papers.arxiv_2311_04065.heatShootZero`, `Papers.arxiv_2311_04065.heatShootZero_mem_Ioc`,
  `Papers.arxiv_2311_04065.heatShootZero_at_one`,
  `Papers.arxiv_2311_04065.heatShootZero_integral_eq`,
  `Papers.arxiv_2311_04065.heatShootZero_hasDerivAt`,
  `Papers.arxiv_2311_04065.heatShootZero_hasDerivWithinAt`,
  `Papers.arxiv_2311_04065.heatShootZero_hasDerivAt_second` — zero-shift backward shooting
  upper envelope `y_{RK+}`.

## Source correspondence

- `heat-arxiv.tex`: `\label{ssct:shoot}` (items 1–3, lines
  772–776).

## Formalization Notes

None in the IVP definitions or differential equations formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2311_04065

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Separation-of-Variables Inverse-Function Helpers -/

private lemma shoot_inv_strictMono_continuousOn {a b : ℝ} {Φ : ℝ → ℝ}
    (hab : a ≤ b) (hΦ_strict : StrictMono Φ) (hΦ_cont : Continuous Φ) :
    ContinuousOn (Function.invFunOn Φ (Icc a b)) (Icc (Φ a) (Φ b)) := by
  have hsurj := isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hΦ_cont.continuousOn
  let g := Function.invFunOn Φ (Icc a b)
  have hg_spec : ∀ x ∈ Icc (Φ a) (Φ b), g x ∈ Icc a b ∧ Φ (g x) = x := fun x hx ↦
    Function.invFunOn_pos (hsurj hx)
  have hg_strict : StrictMonoOn g (Icc (Φ a) (Φ b)) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    by_contra hge; push Not at hge; have := hΦ_strict.monotone hge
    rw [(hg_spec x₁ hx₁).2, (hg_spec x₂ hx₂).2] at this; linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact continuousOn_const.congr fun x hx ↦ by
      have := (hg_spec x hx).1; linarith [this.1, this.2]
  have hΦlt : Φ a < Φ b := hΦ_strict hlt
  have hinj : InjOn Φ (Icc a b) := hΦ_strict.injective.injOn
  have hg_surj : SurjOn g (Icc (Φ a) (Φ b)) (Icc a b) := fun y hy ↦
    ⟨Φ y, ⟨hΦ_strict.monotone hy.1, hΦ_strict.monotone hy.2⟩, hinj.leftInvOn_invFunOn hy⟩
  have hga : g (Φ a) = a := hinj.leftInvOn_invFunOn (left_mem_Icc.mpr hab)
  have hgb : g (Φ b) = b := hinj.leftInvOn_invFunOn (right_mem_Icc.mpr hab)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxa
  · refine (hg_strict.continuousWithinAt_right_of_exists_between
      (Icc_mem_nhdsGE hΦlt) fun c hc ↦ ?_).mono Icc_subset_Ici_self
    rw [hga] at hc ⊢
    obtain ⟨w, hw, hgw⟩ := hg_surj ⟨(lt_min hlt hc).le, min_le_left b c⟩
    exact ⟨w, hw, hgw ▸ lt_min hlt hc, hgw ▸ min_le_right b c⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · refine (hg_strict.continuousWithinAt_left_of_exists_between
        (Icc_mem_nhdsLE hΦlt) fun c hc ↦ ?_).mono Icc_subset_Iic_self
      rw [hgb] at hc ⊢
      obtain ⟨w, hw, hgw⟩ := hg_surj ⟨le_max_left a c, (max_lt hlt hc).le⟩
      exact ⟨w, hw, hgw ▸ le_max_right a c, hgw ▸ max_lt hlt hc⟩
    · have hgxa : a < g x := hga ▸ hg_strict (left_mem_Icc.mpr hΦlt.le) hx hxa
      have hgxb : g x < b := hgb ▸ hg_strict hx (right_mem_Icc.mpr hΦlt.le) hxb
      refine (hg_strict.continuousAt_of_exists_between (Icc_mem_nhds hxa hxb)
        (fun c hc ↦ ?_) (fun c hc ↦ ?_)).continuousWithinAt
      · obtain ⟨w, hw, hgw⟩ :=
          hg_surj ⟨le_max_left a c, (max_lt hgxa hc).le.trans (hg_spec x hx).1.2⟩
        exact ⟨w, hw, hgw ▸ le_max_right a c, hgw ▸ max_lt hgxa hc⟩
      · obtain ⟨w, hw, hgw⟩ :=
          hg_surj ⟨(hg_spec x hx).1.1.trans (lt_min hgxb hc).le, min_le_left b c⟩
        exact ⟨w, hw, hgw ▸ lt_min hgxb hc, hgw ▸ min_le_right b c⟩

private lemma shoot_inv_strictMono_hasDerivWithinAt {a b : ℝ} {Φ ψ : ℝ → ℝ}
    (hab : a < b) (hψ_pos : ∀ z, 0 < ψ z) (hΦ : ∀ z, HasDerivAt Φ (ψ z) z) :
    let g := Function.invFunOn Φ (Icc a b)
    (∀ x ∈ Icc (Φ a) (Φ b), g x ∈ Icc a b ∧ Φ (g x) = x) ∧
    StrictMonoOn g (Icc (Φ a) (Φ b)) ∧ ContinuousOn g (Icc (Φ a) (Φ b)) ∧
    (∀ x ∈ Ioo (Φ a) (Φ b), HasDerivAt g (ψ (g x))⁻¹ x) ∧
    (∀ x ∈ Icc (Φ a) (Φ b), HasDerivWithinAt g (ψ (g x))⁻¹ (Icc (Φ a) (Φ b)) x) := by
  intro g
  have hΦ_strict : StrictMono Φ := strictMono_of_hasDerivAt_pos hΦ hψ_pos
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun z ↦ (hΦ z).continuousAt
  have hsurj := isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hΦ_cont.continuousOn
  have hg_spec : ∀ x ∈ Icc (Φ a) (Φ b), g x ∈ Icc a b ∧ Φ (g x) = x := fun x hx ↦
    Function.invFunOn_pos (hsurj hx)
  have hg_strict : StrictMonoOn g (Icc (Φ a) (Φ b)) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    by_contra hge; push Not at hge
    have := hΦ_strict.monotone hge; rw [(hg_spec x₁ hx₁).2, (hg_spec x₂ hx₂).2] at this; linarith
  have hg_cont := shoot_inv_strictMono_continuousOn hab.le hΦ_strict hΦ_cont
  have hg_dw : ∀ x ∈ Icc (Φ a) (Φ b), HasDerivWithinAt g (ψ (g x))⁻¹ (Icc (Φ a) (Φ b)) x := by
    intro x hx; have hne : ψ (g x) ≠ 0 := (hψ_pos (g x)).ne'
    have hfderiv : HasFDerivWithinAt Φ
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (ψ (g x)) hne) : ℝ →L[ℝ] ℝ)
        (Icc a b) (g x) := ((hΦ (g x)).hasFDerivAt_equiv hne).hasFDerivWithinAt
    have htend : Tendsto g (𝓝[Icc (Φ a) (Φ b)] x) (𝓝[Icc a b] (g x)) :=
      (hg_cont x hx).tendsto_nhdsWithin fun w hw ↦ (hg_spec w hw).1
    have hinv := hfderiv.of_local_left_inverse htend hx
      (eventually_mem_nhdsWithin.mono fun w hw ↦ (hg_spec w hw).2)
    simpa [ContinuousLinearEquiv.unitsEquivAut] using hinv.hasDerivWithinAt
  exact ⟨hg_spec, hg_strict, hg_cont,
    fun x hx ↦ (hg_dw x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2), hg_dw⟩

private lemma shoot_inv_integral_affine_core {a b L : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hL_eq : (∫ z in a..b, ψ z) = L) (hL_ge : 1 ≤ L)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ z, 0 < ψ z) :
    let g : ℝ → ℝ := fun x ↦ Function.invFunOn (fun y ↦ ∫ z in a..y, ψ z) (Icc a b) (L - (1 - x))
    (∀ x ∈ Icc 0 1, g x ∈ Icc a b ∧ ∫ z in g x..b, ψ z = 1 - x) ∧
    ContinuousOn g (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, HasDerivWithinAt g (ψ (g x))⁻¹ (Icc 0 1) x) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt g (ψ (g x))⁻¹ x) := by
  intro g; let Φ : ℝ → ℝ := fun y ↦ ∫ z in a..y, ψ z
  let u : ℝ → ℝ := fun w ↦ L - (1 - w)
  have hΦ0 : Φ a = 0 := intervalIntegral.integral_same
  have hΦb : Φ b = L := hL_eq
  obtain ⟨hspec, _, hcont, _, hd_Icc⟩ := shoot_inv_strictMono_hasDerivWithinAt (Φ := Φ) hab hψ_pos
    fun z ↦ (hψ_cont.integral_hasStrictDerivAt a z).hasDerivAt
  rw [hΦ0, hΦb] at hspec hcont hd_Icc
  have hmap : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → u x ∈ Icc 0 L := fun hx ↦
    ⟨by dsimp [u]; linarith [hx.1, hx.2], by dsimp [u]; linarith [hx.1, hx.2]⟩
  have hu_deriv : ∀ x, HasDerivWithinAt u 1 (Icc 0 1) x := fun x ↦ by
    simpa [u] using ((hasDerivWithinAt_id x (Icc 0 1)).const_sub 1).const_sub L
  have hd_within : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (ψ (g x))⁻¹ (Icc 0 1) x :=
    fun x hx ↦
      ((hd_Icc (u x) (hmap hx)).comp x (hu_deriv x) fun _ ↦ hmap).congr_deriv (mul_one _)
  refine ⟨?_, hcont.comp (fun x _ ↦ (hu_deriv x).continuousWithinAt) fun _ ↦ hmap, hd_within,
    fun x hx ↦ (hd_within x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)⟩
  intro x hx; obtain ⟨hmem, hΦeq⟩ := hspec (L - (1 - x)) (hmap hx)
  change g x ∈ Icc a b at hmem; change Φ (g x) = L - (1 - x) at hΦeq; refine ⟨hmem, ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hψ_cont.continuousOn.intervalIntegrable_of_Icc (μ := volume) hmem.1)
    (hψ_cont.continuousOn.intervalIntegrable_of_Icc (μ := volume) hmem.2)
  change Φ (g x) + ∫ z in g x..b, ψ z = Φ b at hsplit
  rw [hΦeq, hΦb] at hsplit; linarith

private lemma shoot_second_deriv_of_sqrt_potential {P y : ℝ → ℝ} {p' c x : ℝ}
    (hp_pos : 0 < P (y x)) (hP : HasDerivAt P p' (y x))
    (hy_nhds : ∀ᶠ w in 𝓝 x, HasDerivAt y (c * Real.sqrt (P (y w))) w) :
    HasDerivAt (deriv y) (c ^ 2 * p' / 2) x := by
  have hd1 : HasDerivAt y (c * Real.sqrt (P (y x))) x := hy_nhds.self_of_nhds
  have hsqrt := ((HasDerivAt.scomp x hP hd1).sqrt hp_pos.ne').const_mul c
  refine (hsqrt.congr_of_eventuallyEq (hy_nhds.mono fun _ hw ↦ hw.deriv)).congr_deriv ?_
  have hrt_ne : Real.sqrt (P (y x)) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  dsimp [Function.comp_def]; field_simp [hrt_ne]

/-! ### 2. Backward Shooting Solutions (`δ > 0` and `δ = 0`) -/

/-- Backward shooting IVP solution `heatShootPos B T δ` for `δ > 0`: solves
`y' = √2 B √(heatPoly y + δ)` with `y(1) = T` on `[0, 1]`. -/
noncomputable def heatShootPos (B T δ x : ℝ) : ℝ :=
  Function.invFunOn
    (fun y ↦ ∫ z in (-1 : ℝ)..y,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (max (-1) z) + δ))⁻¹) (Icc (-1) T)
    ((∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) - (1 - x))

private lemma shoot_integrand_pos {B z δ : ℝ} (hB : 0 < B) (hz : -1 ≤ z) (hδ : 0 < δ) :
    0 < (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹ := by
  have hp : 0 < heatPoly z + δ := add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz) hδ
  positivity

private lemma shoot_integrand_contOn {B a b δ : ℝ} (hB : 0 < B) (ha : -1 ≤ a) (hδ : 0 < δ) :
    ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) (Icc a b) :=
  (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn).inv₀
    fun _ hz ↦ (inv_pos.mp (shoot_integrand_pos hB (le_trans ha hz.1) hδ)).ne'

private lemma heatShootPos_core {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) :
    (∀ x ∈ Icc 0 1, heatShootPos B T δ x ∈ Icc (-1) T ∧
      ∫ z in heatShootPos B T δ x..T,
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹ = 1 - x) ∧
    ContinuousOn (heatShootPos B T δ) (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, HasDerivWithinAt (heatShootPos B T δ)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootPos B T δ x) + δ)) (Icc 0 1) x) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt (heatShootPos B T δ)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootPos B T δ x) + δ)) x) := by
  let ψ : ℝ → ℝ := fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly (max (-1) z) + δ))⁻¹
  have hψ_pos : ∀ z, 0 < ψ z := fun z ↦ shoot_integrand_pos hB (le_max_left (-1) z) hδ
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul ((continuous_heatPoly.comp
      (continuous_const.max continuous_id)).add continuous_const).sqrt).inv₀
      fun z ↦ (inv_pos.mp (hψ_pos z)).ne'
  let L := ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹
  have hL_eq : (∫ z in (-1 : ℝ)..T, ψ z) = L := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (by linarith : (-1 : ℝ) ≤ T)]; intro z hz; dsimp [ψ]; rw [max_eq_right hz.1]
  obtain ⟨hspec, hcont, hdw, hd⟩ := shoot_inv_integral_affine_core (a := -1) (b := T) (L := L)
    (ψ := ψ) (by linarith) hL_eq hI hψ_cont hψ_pos
  have hfun_eq : (fun x ↦ Function.invFunOn (fun y ↦ ∫ z in (-1 : ℝ)..y, ψ z) (Icc (-1) T)
      (L - (1 - x))) = heatShootPos B T δ := rfl
  rw [hfun_eq] at hspec hcont hdw hd
  have hval : ∀ x ∈ Icc (0 : ℝ) 1, (ψ (heatShootPos B T δ x))⁻¹ =
      Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootPos B T δ x) + δ) := by
    intro x hx; dsimp [ψ]; rw [inv_inv, max_eq_right (hspec x hx).1.1]
  refine ⟨fun x hx ↦ ⟨(hspec x hx).1, ?_⟩, hcont, fun x hx ↦ hval x hx ▸ hdw x hx,
    fun x hx ↦ hval x (Ioo_subset_Icc_self hx) ▸ hd x hx⟩
  refine (intervalIntegral.integral_congr ?_).trans (hspec x hx).2
  rw [uIcc_of_le (hspec x hx).1.2]
  intro z hz; dsimp [ψ]; rw [max_eq_right (le_trans (hspec x hx).1.1 hz.1)]

/-- Terminal value `heatShootPos B T δ 1 = T`. -/
theorem heatShootPos_at_one {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) :
    heatShootPos B T δ 1 = T := by
  obtain ⟨hmem, hint1⟩ := (heatShootPos_core hB hT hδ hI).1 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_self] at hint1; by_contra hne
  have hlt : heatShootPos B T δ 1 < T := lt_of_le_of_ne hmem.2 hne
  have hpos := intervalIntegral.integral_pos hlt (shoot_integrand_contOn hB hmem.1 hδ)
    (fun z hz ↦ (shoot_integrand_pos hB (le_trans hmem.1 hz.1.le) hδ).le)
    ⟨T, ⟨hlt.le, le_rfl⟩, shoot_integrand_pos hB (by linarith) hδ⟩
  linarith

/-- Transit-time integral identity for `heatShootPos B T δ` on `[0, 1]`. -/
theorem heatShootPos_integral_eq {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∫ z in heatShootPos B T δ x..T,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹ = 1 - x :=
  ((heatShootPos_core hB hT hδ hI).1 x hx).2

/-- First-order derivative of `heatShootPos B T δ` on `(0, 1)`. -/
theorem heatShootPos_hasDerivAt {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (heatShootPos B T δ)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootPos B T δ x) + δ)) x :=
  (heatShootPos_core hB hT hδ hI).2.2.2 x hx

/-- First-order derivative of `heatShootPos B T δ` within `[0, 1]`. -/
theorem heatShootPos_hasDerivWithinAt {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (heatShootPos B T δ)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootPos B T δ x) + δ)) (Icc 0 1) x :=
  (heatShootPos_core hB hT hδ hI).2.2.1 x hx

/-- Second-order ODE `y'' = 5 B² (y⁴ - 1)` satisfied by `heatShootPos B T δ` on `(0, 1)`. -/
theorem heatShootPos_hasDerivAt_second {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (deriv (heatShootPos B T δ))
      (5 * B ^ 2 * (heatShootPos B T δ x ^ 4 - 1)) x := by
  have hmem := ((heatShootPos_core hB hT hδ hI).1 x (Ioo_subset_Icc_self hx)).1
  have hp_pos : 0 < heatPoly (heatShootPos B T δ x) + δ :=
    add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hmem.1) hδ
  have hev : ∀ᶠ w in 𝓝 x, HasDerivAt (heatShootPos B T δ)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootPos B T δ w) + δ)) w := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw using heatShootPos_hasDerivAt hB hT hδ hI hw
  refine (shoot_second_deriv_of_sqrt_potential (P := fun z ↦ heatPoly z + δ) hp_pos
    ((hasDerivAt_heatPoly (heatShootPos B T δ x)).add_const δ) hev).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]; ring

/-- Backward shooting IVP solution `heatShootZero B T` (`y_{RK+}` for `δ = 0`): solves
`y' = √2 B √(heatPoly y)` with `y(1) = T`, taking values strictly in `(1, T]` on `[0, 1]`. -/
noncomputable def heatShootZero (B T x : ℝ) : ℝ :=
  Function.invFunOn
    (fun y ↦ ∫ z in y..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹) (Ioi 1) (1 - x)

private lemma heat_zero_integrand_pos {B z : ℝ} (hB : 0 < B) (hz : 1 < z) :
    0 < (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹ :=
  inv_pos.mpr (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hB)
    (Real.sqrt_pos.mpr (heatPoly_pos_of_one_lt hz)))

private lemma shoot_log_inv_integral_eq {B M y₀ T : ℝ} (hB : 0 < B) (hM : 0 < M)
    (hy₀_gt1 : 1 < y₀) (hy₀_leT : y₀ ≤ T) :
    ∫ z in y₀..T, (Real.sqrt 2 * B * Real.sqrt (M * (z - 1) ^ 2))⁻¹ =
      (Real.sqrt 2 * B * Real.sqrt M)⁻¹ * Real.log ((T - 1) / (y₀ - 1)) := by
  let K := Real.sqrt 2 * B * Real.sqrt M
  have hK_pos : 0 < K := by positivity
  have hlog_deriv : ∀ z ∈ Icc y₀ T, HasDerivAt (fun u ↦ K⁻¹ * Real.log (u - 1))
      ((Real.sqrt 2 * B * Real.sqrt (M * (z - 1) ^ 2))⁻¹) z := by
    intro z hz; have hz1 : 0 < z - 1 := by linarith [hz.1]
    refine ((((hasDerivAt_id z).sub_const 1).log hz1.ne').const_mul K⁻¹).congr_deriv ?_
    rw [Real.sqrt_mul hM.le, Real.sqrt_sq hz1.le]; dsimp [K]; field_simp [hz1.ne', hK_pos.ne']
  have hcont : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (M * (z - 1) ^ 2))⁻¹)
      (Icc y₀ T) := by
    refine (continuousOn_const.mul ((continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).pow 2)).sqrt)).inv₀ fun z hz ↦ ?_
    have hz1 : 0 < z - 1 := by linarith [hz.1]
    have hsq : 0 < M * (z - 1) ^ 2 := by positivity
    exact (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hB) (Real.sqrt_pos.mpr hsq)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy₀_leT
    (fun z hz ↦ (hlog_deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hlog_deriv z (Ioo_subset_Icc_self hz)) (hcont.intervalIntegrable_of_Icc hy₀_leT),
    ← mul_sub, Real.log_div (by linarith) (sub_pos.mpr hy₀_gt1).ne']

private lemma heatShootZero_core {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    (∀ x ∈ Icc 0 1, heatShootZero B T x ∈ Ioc 1 T ∧
      ∫ z in heatShootZero B T x..T,
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹ = 1 - x) ∧
    ContinuousOn (heatShootZero B T) (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, HasDerivWithinAt (heatShootZero B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootZero B T x))) (Icc 0 1) x) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt (heatShootZero B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootZero B T x))) x) := by
  let M : ℝ := T ^ 3 + 2 * T ^ 2 + 3 * T + 4
  have hM_pos : 0 < M := by positivity
  let K : ℝ := Real.sqrt 2 * B * Real.sqrt M
  have hK_pos : 0 < K := by positivity
  let y_min : ℝ := 1 + (T - 1) / Real.exp (K + 1)
  have hy_min_gt1 : 1 < y_min := by
    dsimp [y_min]; linarith [div_pos (sub_pos.mpr hT) (Real.exp_pos (K + 1))]
  have hy_min_ltT : y_min < T := by
    dsimp [y_min]; linarith [div_lt_self (sub_pos.mpr hT)
      (Real.one_lt_exp_iff.mpr (by positivity : 0 < K + 1))]
  let ψ : ℝ → ℝ := fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly (max y_min z)))⁻¹
  have hψ_pos : ∀ z, 0 < ψ z := fun z ↦
    heat_zero_integrand_pos hB (lt_of_lt_of_le hy_min_gt1 (le_max_left y_min z))
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (continuous_heatPoly.comp
      (continuous_const.max continuous_id)).sqrt).inv₀ fun z ↦ (inv_pos.mp (hψ_pos z)).ne'
  let L := ∫ z in y_min..T, ψ z
  have hL_gt_one : 1 < L := by
    have hcont_lhs : ContinuousOn
        (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (M * (z - 1) ^ 2))⁻¹) (Icc y_min T) := by
      refine (continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2)).sqrt)).inv₀ fun z hz ↦ ?_
      have hz1 : 0 < z - 1 := by linarith [hz.1]
      have hsq : 0 < M * (z - 1) ^ 2 := by positivity
      exact (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hB) (Real.sqrt_pos.mpr hsq)).ne'
    have hlog := shoot_log_inv_integral_eq hB hM_pos hy_min_gt1 hy_min_ltT.le
    have hdiv : (T - 1) / (y_min - 1) = Real.exp (K + 1) := by
      have hy_sub : y_min - 1 = (T - 1) / Real.exp (K + 1) := by dsimp [y_min]; ring
      rw [hy_sub]; field_simp [(sub_pos.mpr hT).ne']
    rw [hdiv, Real.log_exp] at hlog
    have hmono : ∫ z in y_min..T, (Real.sqrt 2 * B * Real.sqrt (M * (z - 1) ^ 2))⁻¹ ≤ L := by
      refine intervalIntegral.integral_mono_on hy_min_ltT.le
        (hcont_lhs.intervalIntegrable_of_Icc hy_min_ltT.le)
        (hψ_cont.continuousOn.intervalIntegrable_of_Icc hy_min_ltT.le) fun z hz ↦ ?_
      dsimp [ψ]; rw [max_eq_right hz.1]
      have hcub : z ^ 3 + 2 * z ^ 2 + 3 * z + 4 ≤ M := by
        dsimp [M]; linarith [pow_le_pow_left₀ (by linarith [hz.1] : 0 ≤ z) hz.2 3,
          pow_le_pow_left₀ (by linarith [hz.1] : 0 ≤ z) hz.2 2, hz.2]
      have hpoly_le : heatPoly z ≤ M * (z - 1) ^ 2 := by
        rw [heatPoly_eq_mul]; nlinarith [sq_nonneg (z - 1)]
      have hp_pos := heatPoly_pos_of_one_lt (lt_of_lt_of_le hy_min_gt1 hz.1)
      exact inv_anti₀ (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hB)
          (Real.sqrt_pos.mpr hp_pos))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpoly_le) (by positivity))
    have hgt1 : 1 < K⁻¹ * (K + 1) := by rw [inv_mul_eq_div, one_lt_div hK_pos]; linarith
    linarith
  let H : ℝ → ℝ := fun y ↦ ∫ z in y..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹
  have hH_strictAnti : StrictAntiOn H (Ioi 1) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hc_raw : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹)
        (Icc (min y₁ T) (max y₂ T)) :=
      (continuousOn_const.mul continuous_heatPoly.sqrt.continuousOn).inv₀ fun z hz ↦
        (inv_pos.mp (heat_zero_integrand_pos hB (lt_of_lt_of_le (lt_min hy₁ hT) hz.1))).ne'
    have hint1 : IntervalIntegrable (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹)
        volume y₁ y₂ :=
      (hc_raw.mono (Icc_subset_Icc (min_le_left _ _)
        (le_max_left _ _))).intervalIntegrable_of_Icc hlt.le
    have hint2 : IntervalIntegrable (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹)
        volume y₂ T := by
      rw [intervalIntegrable_iff]
      refine (hc_raw.mono ?_).integrableOn_compact isCompact_uIcc |>.mono_set uIoc_subset_uIcc
      rw [uIcc_eq_union]; rintro z (hz | hz)
      · exact ⟨le_trans (min_le_left _ _) (le_trans hlt.le hz.1),
          le_trans hz.2 (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) hz.1, le_trans hz.2 (le_max_left _ _)⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hpos := intervalIntegral.integral_pos hlt
      (hc_raw.mono (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
      (fun z hz ↦ (heat_zero_integrand_pos hB (lt_of_lt_of_le hy₁ hz.1.le)).le)
      ⟨y₁, ⟨le_rfl, hlt.le⟩, heat_zero_integrand_pos hB hy₁⟩
    dsimp [H]; linarith
  obtain ⟨hspec, hcont0, hdw0, _⟩ := shoot_inv_integral_affine_core (a := y_min) (b := T) (L := L)
    (ψ := ψ) hy_min_ltT rfl hL_gt_one.le hψ_cont hψ_pos
  let g0 : ℝ → ℝ := fun x ↦ Function.invFunOn (fun y ↦ ∫ z in y_min..y, ψ z) (Icc y_min T)
    (L - (1 - x))
  have hg0_eq : ∀ x ∈ Icc (0 : ℝ) 1, heatShootZero B T x = g0 x ∧
      g0 x ∈ Ioc 1 T ∧ H (g0 x) = 1 - x := by
    intro x hx; obtain ⟨hmem, hint_eq⟩ := hspec x hx
    change g0 x ∈ Icc y_min T at hmem; change ∫ z in g0 x..T, ψ z = 1 - x at hint_eq
    have hg0_Ioc : g0 x ∈ Ioc 1 T := ⟨lt_of_lt_of_le hy_min_gt1 hmem.1, hmem.2⟩
    have hHg0 : H (g0 x) = 1 - x := by
      dsimp [H]; refine (intervalIntegral.integral_congr ?_).trans hint_eq
      rw [uIcc_of_le hmem.2]; intro z hz; dsimp [ψ]; rw [max_eq_right (le_trans hmem.1 hz.1)]
    obtain ⟨hinv_mem, hinv_eq⟩ := Function.invFunOn_pos (f := H) (s := Ioi 1)
      ⟨g0 x, hg0_Ioc.1, hHg0⟩
    exact ⟨hH_strictAnti.injOn hinv_mem hg0_Ioc.1 (hinv_eq.trans hHg0.symm), hg0_Ioc, hHg0⟩
  have hd_within : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (heatShootZero B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootZero B T x))) (Icc 0 1) x := by
    intro x hx; have hmem : g0 x ∈ Icc y_min T := (hspec x hx).1
    have hg0_d : HasDerivWithinAt g0
        (Real.sqrt 2 * B * Real.sqrt (heatPoly (g0 x))) (Icc 0 1) x := by
      refine (hdw0 x hx).congr_deriv ?_
      change (ψ (g0 x))⁻¹ = _; dsimp [ψ]; rw [inv_inv, max_eq_right hmem.1]
    rw [(hg0_eq x hx).1]; exact hg0_d.congr (fun w hw ↦ (hg0_eq w hw).1) (hg0_eq x hx).1
  exact ⟨fun x hx ↦ ⟨(hg0_eq x hx).1 ▸ (hg0_eq x hx).2.1, (hg0_eq x hx).1 ▸ (hg0_eq x hx).2.2⟩,
    hcont0.congr (fun x hx ↦ (hg0_eq x hx).1), hd_within,
    fun x hx ↦ (hd_within x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)⟩

/-- Range bound `heatShootZero B T x ∈ (1, T]` on `[0, 1]` for `0 < B` and `1 < T`. -/
theorem heatShootZero_mem_Ioc {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ} (hx : x ∈ Icc 0 1) :
    heatShootZero B T x ∈ Ioc 1 T := ((heatShootZero_core hB hT).1 x hx).1

/-- Terminal value `heatShootZero B T 1 = T` for `0 < B` and `1 < T`. -/
theorem heatShootZero_at_one {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    heatShootZero B T 1 = T := by
  obtain ⟨hIoc, hint1⟩ := (heatShootZero_core hB hT).1 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_self] at hint1; by_contra hne
  have hlt : heatShootZero B T 1 < T := lt_of_le_of_ne hIoc.2 hne
  have hc : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹)
      (Icc (heatShootZero B T 1) T) :=
    (continuousOn_const.mul continuous_heatPoly.sqrt.continuousOn).inv₀ fun z hz ↦
      (inv_pos.mp (heat_zero_integrand_pos hB (lt_of_lt_of_le hIoc.1 hz.1))).ne'
  have hpos := intervalIntegral.integral_pos hlt hc
    (fun z hz ↦ (heat_zero_integrand_pos hB (lt_of_lt_of_le hIoc.1 hz.1.le)).le)
    ⟨T, ⟨hlt.le, le_rfl⟩, heat_zero_integrand_pos hB hT⟩
  linarith

/-- Transit-time integral identity for `heatShootZero B T` on `[0, 1]`. -/
theorem heatShootZero_integral_eq {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    ∫ z in heatShootZero B T x..T,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z))⁻¹ = 1 - x :=
  ((heatShootZero_core hB hT).1 x hx).2

/-- First-order derivative of `heatShootZero B T` on `(0, 1)`. -/
theorem heatShootZero_hasDerivAt {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (heatShootZero B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootZero B T x))) x :=
  (heatShootZero_core hB hT).2.2.2 x hx

/-- First-order derivative of `heatShootZero B T` within `[0, 1]`. -/
theorem heatShootZero_hasDerivWithinAt {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (heatShootZero B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootZero B T x))) (Icc 0 1) x :=
  (heatShootZero_core hB hT).2.2.1 x hx

/-- Second-order ODE `y'' = 5 B² (y⁴ - 1)` satisfied by `heatShootZero B T` on `(0, 1)`. -/
theorem heatShootZero_hasDerivAt_second {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (deriv (heatShootZero B T))
      (5 * B ^ 2 * (heatShootZero B T x ^ 4 - 1)) x := by
  have hIoc := heatShootZero_mem_Ioc hB hT (Ioo_subset_Icc_self hx)
  have hev : ∀ᶠ w in 𝓝 x, HasDerivAt (heatShootZero B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (heatShootZero B T w))) w := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw using heatShootZero_hasDerivAt hB hT hw
  refine (shoot_second_deriv_of_sqrt_potential (P := heatPoly) (heatPoly_pos_of_one_lt hIoc.1)
    (hasDerivAt_heatPoly _) hev).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]; ring

end Papers.arxiv_2311_04065
