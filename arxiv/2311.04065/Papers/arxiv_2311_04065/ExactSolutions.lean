module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_04065.Comparison

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Exact Solutions of the Radiative Heat-Conduction BVPs

Existence, uniqueness, regularity, convexity, and monotonicity of the exact solutions `yHeat`,
`uHeat`, and `uZero` (and the forward shooting family `zeroShootPos`) constructed via separation
of variables for the one-dimensional steady radiative heat-conduction boundary-value problems.

## Main declarations

* Potential & transit-time integral: `Papers.arxiv_2311_04065.heatPoly`,
  `Papers.arxiv_2311_04065.heatTimeIntegral`, `Papers.arxiv_2311_04065.existsUnique_heatDelta`,
  `Papers.arxiv_2311_04065.heatDelta`.
* Rescaled & physical BVP solutions: `Papers.arxiv_2311_04065.yHeat`,
  `Papers.arxiv_2311_04065.yHeat_isHeatBVP`, `Papers.arxiv_2311_04065.yHeat_convexOn`,
  `Papers.arxiv_2311_04065.yHeat_unique`, `Papers.arxiv_2311_04065.uHeat`,
  `Papers.arxiv_2311_04065.uHeat_isHeatSolution`, `Papers.arxiv_2311_04065.uHeat_unique`.
* Zero-ambient (`t = 0`) solution & forward shooting family:
  `Papers.arxiv_2311_04065.zeroTimeIntegral`,
  `Papers.arxiv_2311_04065.existsUnique_uZeroGamma`, `Papers.arxiv_2311_04065.uZeroGamma`,
  `Papers.arxiv_2311_04065.zeroShootPos`, `Papers.arxiv_2311_04065.uZero`,
  `Papers.arxiv_2311_04065.uZero_isZeroAmbientHeatBVP`, `Papers.arxiv_2311_04065.uZero_unique`.

## Source correspondence

- `heat-arxiv.tex`: Equation (3.1), Equation (6.2).

## Formalization Notes

None in the existence, uniqueness, or separation-of-variables equations formalized here.
-/

public section

namespace Papers.arxiv_2311_04065

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Separation-of-Variables Inverse-Function Helpers -/

private lemma inv_strictMono_continuousOn {a b : ℝ} {Φ : ℝ → ℝ}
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

private lemma inv_strictMono_hasDerivWithinAt {a b : ℝ} {Φ ψ : ℝ → ℝ}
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
  have hg_cont := inv_strictMono_continuousOn hab.le hΦ_strict hΦ_cont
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

private lemma inv_integral_affine_core {a b L s : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hs : s = 1 ∨ s = -1) (hL_eq : (∫ z in a..b, ψ z) = L) (hL_ge : 1 ≤ L)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ z, 0 < ψ z) :
    let u : ℝ → ℝ := fun x ↦ if s = 1 then L - (1 - x) else L - x
    let g : ℝ → ℝ := fun x ↦ Function.invFunOn (fun y ↦ ∫ z in a..y, ψ z) (Icc a b) (u x)
    (∀ x ∈ Icc 0 1, g x ∈ Icc a b ∧ ∫ z in g x..b, ψ z = (if s = 1 then 1 - x else x)) ∧
    ContinuousOn g (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, HasDerivWithinAt g (s * (ψ (g x))⁻¹) (Icc 0 1) x) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt g (s * (ψ (g x))⁻¹) x) := by
  intro u g; let Φ : ℝ → ℝ := fun y ↦ ∫ z in a..y, ψ z
  have hΦ0 : Φ a = 0 := intervalIntegral.integral_same
  have hΦb : Φ b = L := hL_eq
  obtain ⟨hspec, _, hcont, _, hd_Icc⟩ := inv_strictMono_hasDerivWithinAt (Φ := Φ) hab hψ_pos
    fun z ↦ (hψ_cont.integral_hasStrictDerivAt a z).hasDerivAt
  rw [hΦ0, hΦb] at hspec hcont hd_Icc
  have hmap : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → u x ∈ Icc 0 L := by
    intro x hx; dsimp [u]; split_ifs <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hu_deriv : ∀ x, HasDerivWithinAt u s (Icc 0 1) x := by
    intro x; dsimp [u]; rcases hs with rfl | rfl
    · simp only [↓reduceIte]
      simpa using ((hasDerivWithinAt_id x (Icc 0 1)).const_sub 1).const_sub L
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte]; simpa using (hasDerivWithinAt_id x (Icc 0 1)).const_sub L
  have hd_within : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (s * (ψ (g x))⁻¹) (Icc 0 1) x :=
    fun x hx ↦
      ((hd_Icc (u x) (hmap hx)).comp x (hu_deriv x) fun _ ↦ hmap).congr_deriv (mul_comm _ _)
  refine ⟨?_, hcont.comp (fun x _ ↦ (hu_deriv x).continuousWithinAt) fun _ ↦ hmap, hd_within,
    fun x hx ↦ (hd_within x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)⟩
  intro x hx; obtain ⟨hmem, hΦeq⟩ := hspec (u x) (hmap hx)
  change g x ∈ Icc a b at hmem; change Φ (g x) = u x at hΦeq; refine ⟨hmem, ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hψ_cont.continuousOn.intervalIntegrable_of_Icc (μ := volume) hmem.1)
    (hψ_cont.continuousOn.intervalIntegrable_of_Icc (μ := volume) hmem.2)
  change Φ (g x) + ∫ z in g x..b, ψ z = Φ b at hsplit
  rw [hΦeq, hΦb] at hsplit; dsimp [u] at hsplit; split_ifs at hsplit ⊢ <;> linarith

private lemma second_deriv_of_sqrt_potential {P y : ℝ → ℝ} {p' c x : ℝ}
    (hp_pos : 0 < P (y x)) (hP : HasDerivAt P p' (y x))
    (hy_nhds : ∀ᶠ w in 𝓝 x, HasDerivAt y (c * Real.sqrt (P (y w))) w) :
    HasDerivAt (deriv y) (c ^ 2 * p' / 2) x := by
  have hd1 : HasDerivAt y (c * Real.sqrt (P (y x))) x := hy_nhds.self_of_nhds
  have hsqrt := ((HasDerivAt.scomp x hP hd1).sqrt hp_pos.ne').const_mul c
  refine (hsqrt.congr_of_eventuallyEq (hy_nhds.mono fun _ hw ↦ hw.deriv)).congr_deriv ?_
  have hrt_ne : Real.sqrt (P (y x)) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  dsimp [Function.comp_def]; field_simp [hrt_ne]

private lemma strictAntiOn_and_contOn_param_integral {a b c₀ : ℝ} {P : ℝ → ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hP_cont : Continuous P)
    (hP_nonneg : ∀ z ∈ Icc a b, 0 ≤ P z) :
    let I : ℝ → ℝ := fun δ ↦ ∫ z in a..b, (c₀ * Real.sqrt (P z + δ))⁻¹
    StrictAntiOn I (Ioi 0) ∧ ContinuousOn I (Ioi 0) ∧
    ∃ δ_hi > 0, I δ_hi < 1 := by
  intro I
  have hint_pos : ∀ {z δ}, z ∈ Icc a b → 0 < δ → 0 < (c₀ * Real.sqrt (P z + δ))⁻¹ :=
    fun hz hδ ↦ inv_pos.mpr (mul_pos hc₀ (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (hP_nonneg _ hz) hδ)))
  have hint_cont : ∀ {δ}, 0 < δ → ContinuousOn (fun z ↦ (c₀ * Real.sqrt (P z + δ))⁻¹) (Icc a b) :=
    fun hδ ↦ (continuousOn_const.mul (hP_cont.add continuous_const).sqrt.continuousOn).inv₀
      fun _ hz ↦ (inv_pos.mp (hint_pos hz hδ)).ne'
  have hanti : StrictAntiOn I (Ioi 0) := by
    intro δ₁ hδ₁ δ₂ hδ₂ hlt
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (hint_cont hδ₂) (hint_cont hδ₁) (fun z hz ↦ ?_) ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    · have hp1 : 0 < P z + δ₁ :=
        add_pos_of_nonneg_of_pos (hP_nonneg z (Ioc_subset_Icc_self hz)) hδ₁
      exact inv_anti₀ (mul_pos hc₀ (Real.sqrt_pos.mpr hp1))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hc₀.le)
    · have hp1 : 0 < P a + δ₁ := add_pos_of_nonneg_of_pos (hP_nonneg a ⟨le_rfl, hab.le⟩) hδ₁
      exact inv_strictAnti₀ (mul_pos hc₀ (Real.sqrt_pos.mpr hp1))
        (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp1.le (by linarith)) hc₀)
  have hcont : ContinuousOn I (Ioi 0) := by
    intro δ₀ hδ₀; refine ContinuousAt.continuousWithinAt ?_
    have hhalf : 0 < δ₀ / 2 := half_pos hδ₀
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ (c₀ * Real.sqrt (δ₀ / 2))⁻¹) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [lt_mem_nhds (half_lt_self hδ₀)] with δ hδ
      rw [uIoc_of_le hab.le]
      exact (hint_cont (lt_trans hhalf hδ)).aestronglyMeasurable measurableSet_Icc |>.mono_set
        Ioc_subset_Icc_self
    · filter_upwards [lt_mem_nhds (half_lt_self hδ₀)] with δ hδ
      refine Eventually.of_forall fun z hz ↦ ?_
      rw [uIoc_of_le hab.le] at hz
      have hz_c := Ioc_subset_Icc_self hz
      rw [Real.norm_of_nonneg (hint_pos hz_c (lt_trans hhalf hδ)).le]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith [hP_nonneg z hz_c])) hc₀.le)
    · refine Eventually.of_forall fun z hz ↦ ?_
      rw [uIoc_of_le hab.le] at hz
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id).sqrt).inv₀
        (inv_pos.mp (hint_pos (Ioc_subset_Icc_self hz) hδ₀)).ne'
  let δ_hi : ℝ := ((b - a) / c₀) ^ 2 + 1
  have hδ_hi : 0 < δ_hi := by positivity
  have hlt1 : I δ_hi < 1 := by
    have hgt : b - a < c₀ * Real.sqrt δ_hi := by
      have hrt : (b - a) / c₀ < Real.sqrt δ_hi := by
        rw [← Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hab.le) hc₀.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_one _)
      rwa [div_lt_iff₀ hc₀, mul_comm] at hrt
    have hle : I δ_hi ≤ ∫ _ in a..b, (c₀ * Real.sqrt δ_hi)⁻¹ :=
      intervalIntegral.integral_mono_on hab.le ((hint_cont hδ_hi).intervalIntegrable_of_Icc hab.le)
        intervalIntegrable_const fun z hz ↦ inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left (hP_nonneg z hz)))
            hc₀.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hcv : (b - a) * (c₀ * Real.sqrt δ_hi)⁻¹ < 1 := by
      rwa [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  exact ⟨hanti, hcont, δ_hi, hδ_hi, hlt1⟩

private lemma existsUnique_of_strictAntiOn_Ioi {I : ℝ → ℝ}
    (hanti : StrictAntiOn I (Ioi 0)) (hcont : ContinuousOn I (Ioi 0))
    {δ_lo δ_hi : ℝ} (hlo : 0 < δ_lo) (hhi : 0 < δ_hi) (hgt : 1 < I δ_lo) (hlt : I δ_hi < 1) :
    ∃! δ : ℝ, 0 < δ ∧ I δ = 1 := by
  have hlo_lt_hi : δ_lo < δ_hi := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | h; · linarith
    · linarith [hanti hhi hlo h]
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.mpr hlo_lt_hi.le) (right_mem_Icc.mpr hlo_lt_hi.le)
    continuousOn_const (hcont.mono fun z hz ↦ lt_of_lt_of_le hlo hz.1) hgt.le hlt.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le hlo hδ_mem.1
  exact ⟨δ, ⟨hδ_pos, hδ_eq.symm⟩, fun δ' ⟨hδ'_pos, hδ'_eq⟩ ↦
    hanti.injOn hδ'_pos hδ_pos (hδ'_eq.trans hδ_eq)⟩

/-! ### 2. Potential Polynomial, `yHeat`, and `uHeat` -/

/-- Potential polynomial `heatPoly y = y ^ 5 - 5 * y + 4` arising from integrating `5(y⁴ - 1)`. -/
@[expose] def heatPoly (y : ℝ) : ℝ := y ^ 5 - 5 * y + 4

lemma heatPoly_def (y : ℝ) : heatPoly y = y ^ 5 - 5 * y + 4 := rfl

/-- Factorization `y ^ 5 - 5 * y + 4 = (y - 1) ^ 2 * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4)`. -/
theorem heatPoly_eq_mul (y : ℝ) :
    heatPoly y = (y - 1) ^ 2 * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) := by rw [heatPoly]; ring

@[simp] lemma heatPoly_one : heatPoly 1 = 0 := by rw [heatPoly]; norm_num

@[simp] lemma heatPoly_zero : heatPoly 0 = 4 := by rw [heatPoly]; norm_num

/-- Nonnegativity of `heatPoly y` for all `-1 ≤ y`. -/
theorem heatPoly_nonneg_of_neg_one_le {y : ℝ} (hy : -1 ≤ y) : 0 ≤ heatPoly y := by
  rw [heatPoly_eq_mul]
  have hcubic : 0 < y ^ 3 + 2 * y ^ 2 + 3 * y + 4 := by
    have : y ^ 3 + 2 * y ^ 2 + 3 * y + 4 = (y + 1) * (y ^ 2 + y + 2) + 2 := by ring
    nlinarith [sq_nonneg (y + 1 / 2)]
  exact mul_nonneg (sq_nonneg _) hcubic.le

/-- Strict positivity of `heatPoly y` for `1 < y`. -/
theorem heatPoly_pos_of_one_lt {y : ℝ} (hy : 1 < y) : 0 < heatPoly y := by
  rw [heatPoly_eq_mul]; exact mul_pos (sq_pos_of_pos (sub_pos.mpr hy)) (by positivity)

lemma hasDerivAt_heatPoly (y : ℝ) : HasDerivAt heatPoly (5 * (y ^ 4 - 1)) y := by
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 5 - 5 * z + 4) (5 * y ^ (5 - 1) - 5 * 1) y :=
    (((hasDerivAt_pow 5 y).sub ((hasDerivAt_id y).const_mul 5)).add_const 4)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall heatPoly_def)).congr_deriv (by ring)

theorem continuous_heatPoly : Continuous heatPoly := by unfold heatPoly; fun_prop

/-- Separation-of-variables transit-time integral
`∫ z in 1..T, (√2 * B * √(heatPoly z + δ))⁻¹`. -/
@[expose] noncomputable def heatTimeIntegral (B T δ : ℝ) : ℝ :=
  ∫ z in (1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹

lemma heatTimeIntegral_def (B T δ : ℝ) :
    heatTimeIntegral B T δ =
      ∫ z in (1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹ := rfl

private lemma heat_integrand_pos {B z δ : ℝ} (hB : 0 < B) (hz : -1 ≤ z) (hδ : 0 < δ) :
    0 < (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹ := by
  have hp : 0 < heatPoly z + δ := add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz) hδ
  positivity

private lemma heat_integrand_contOn {B a b δ : ℝ} (hB : 0 < B) (ha : -1 ≤ a) (hδ : 0 < δ) :
    ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) (Icc a b) := by
  have hpoly_cont : Continuous heatPoly := by unfold heatPoly; fun_prop
  exact (continuousOn_const.mul (hpoly_cont.add continuous_const).sqrt.continuousOn).inv₀ fun z hz ↦
    (inv_pos.mp (heat_integrand_pos hB (le_trans ha hz.1) hδ)).ne'

private lemma log_inv_integral_eq {B M y₀ T : ℝ} (hB : 0 < B) (hM : 0 < M)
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

/-- Existence and uniqueness of the integration constant `δ > 0` solving
`heatTimeIntegral B T δ = 1` for `0 < B` and `1 < T`. -/
theorem existsUnique_heatDelta {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    ∃! δ : ℝ, 0 < δ ∧ heatTimeIntegral B T δ = 1 := by
  have hpoly_cont : Continuous heatPoly := by unfold heatPoly; fun_prop
  obtain ⟨hanti, hcont, δ_hi, hδ_hi, h_lt_one⟩ := strictAntiOn_and_contOn_param_integral hT
    (c₀ := Real.sqrt 2 * B) (by positivity) hpoly_cont
    fun z hz ↦ heatPoly_nonneg_of_neg_one_le (by linarith [hz.1])
  let M : ℝ := T ^ 3 + 2 * T ^ 2 + 3 * T + 4
  have hM_pos : 0 < M := by positivity
  let K : ℝ := Real.sqrt 2 * B * Real.sqrt (2 * M)
  have hK_pos : 0 < K := by positivity
  let c : ℝ := (T - 1) / Real.exp (K + 1)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hT) (Real.exp_pos _)
  let δ_lo : ℝ := M * c ^ 2
  have hδ_lo_pos : 0 < δ_lo := by positivity
  have h_gt_one : 1 < heatTimeIntegral B T δ_lo := by
    have h1pc_le : 1 + c ≤ T := by
      linarith [div_lt_self (sub_pos.mpr hT) (Real.one_lt_exp_iff.mpr (by positivity : 0 < K + 1))]
    have h1pc_ge : -1 ≤ 1 + c := by linarith
    have hcont_lhs : ContinuousOn
        (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (2 * M * (z - 1) ^ 2))⁻¹) (Icc (1 + c) T) := by
      refine (continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2)).sqrt)).inv₀ fun z hz ↦ ?_
      have hz1 : 0 < z - 1 := by linarith [hz.1]
      have hsq : 0 < 2 * M * (z - 1) ^ 2 := by positivity
      exact (mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hB) (Real.sqrt_pos.mpr hsq)).ne'
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((heat_integrand_contOn hB (a := 1) (b := 1 + c) (by norm_num)
        hδ_lo_pos).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((heat_integrand_contOn hB (a := 1 + c) (b := T) h1pc_ge
        hδ_lo_pos).intervalIntegrable_of_Icc (μ := volume) h1pc_le)
    have hnonneg_left : 0 ≤ ∫ z in (1 : ℝ)..(1 + c),
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ_lo))⁻¹ :=
      intervalIntegral.integral_nonneg (by linarith) fun z hz ↦
        (heat_integrand_pos hB (z := z) (by linarith [hz.1]) hδ_lo_pos).le
    have hmono_right : ∫ z in (1 + c)..T,
        (Real.sqrt 2 * B * Real.sqrt (2 * M * (z - 1) ^ 2))⁻¹ ≤
        ∫ z in (1 + c)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ_lo))⁻¹ := by
      refine intervalIntegral.integral_mono_on h1pc_le
        (hcont_lhs.intervalIntegrable_of_Icc h1pc_le)
        ((heat_integrand_contOn hB h1pc_ge hδ_lo_pos).intervalIntegrable_of_Icc
          (μ := volume) (b := T) h1pc_le) fun z hz ↦ ?_
      have hcub : z ^ 3 + 2 * z ^ 2 + 3 * z + 4 ≤ M := by
        dsimp [M]; linarith [pow_le_pow_left₀ (by linarith [hz.1] : 0 ≤ z) hz.2 3,
          pow_le_pow_left₀ (by linarith [hz.1] : 0 ≤ z) hz.2 2, hz.2]
      have hpoly_le : heatPoly z + δ_lo ≤ 2 * M * (z - 1) ^ 2 := by
        rw [heatPoly_eq_mul]
        have hδ_le : δ_lo ≤ M * (z - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le (by linarith [hz.1]) 2) hM_pos.le
        nlinarith [sq_nonneg (z - 1)]
      have hp_pos : 0 < heatPoly z + δ_lo :=
        add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith [hz.1])) hδ_lo_pos
      exact inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpoly_le) (by positivity))
    have hlog := log_inv_integral_eq hB (by positivity : 0 < 2 * M) (by linarith) h1pc_le
    have hdiv : (T - 1) / ((1 + c) - 1) = Real.exp (K + 1) := by
      rw [add_sub_cancel_left]; dsimp [c]; field_simp [(sub_pos.mpr hT).ne']
    rw [hdiv, Real.log_exp] at hlog
    have hgt1 : 1 < K⁻¹ * (K + 1) := by rw [inv_mul_eq_div, one_lt_div hK_pos]; linarith
    rw [heatTimeIntegral_def, ← hsplit]; linarith
  exact existsUnique_of_strictAntiOn_Ioi hanti hcont hδ_lo_pos hδ_hi h_gt_one h_lt_one

/-- Unique integration constant `δ > 0` such that `heatTimeIntegral B T δ = 1` when
`0 < B` and `1 < T` (and `0` outside this domain). -/
@[expose] noncomputable def heatDelta (B T : ℝ) : ℝ :=
  if h : 0 < B ∧ 1 < T then (existsUnique_heatDelta h.1 h.2).choose else 0

/-- Positivity of `heatDelta B T` for `0 < B` and `1 < T`. -/
theorem heatDelta_pos {B T : ℝ} (hB : 0 < B) (hT : 1 < T) : 0 < heatDelta B T := by
  have h : 0 < B ∧ 1 < T := ⟨hB, hT⟩
  simpa [heatDelta, h] using (existsUnique_heatDelta hB hT).choose_spec.1.1

/-- Evaluation `heatTimeIntegral B T (heatDelta B T) = 1` for `0 < B` and `1 < T`. -/
theorem heatTimeIntegral_heatDelta {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    heatTimeIntegral B T (heatDelta B T) = 1 := by
  have h : 0 < B ∧ 1 < T := ⟨hB, hT⟩
  simpa [heatDelta, h] using (existsUnique_heatDelta hB hT).choose_spec.1.2

/-- Uniqueness characterization of `heatDelta B T` for `0 < B` and `1 < T`. -/
theorem eq_heatDelta_of_heatTimeIntegral_eq_one {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T)
    (hδ : 0 < δ) (heq : heatTimeIntegral B T δ = 1) : δ = heatDelta B T := by
  have h : 0 < B ∧ 1 < T := ⟨hB, hT⟩
  simpa [heatDelta, h] using (existsUnique_heatDelta hB hT).choose_spec.2 δ ⟨hδ, heq⟩

private lemma clamped_heat_integrand_props {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    let ψ : ℝ → ℝ := fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly (max (-1) z) + δ))⁻¹
    Continuous ψ ∧ (∀ z, 0 < ψ z) := by
  intro ψ
  have hpoly_cont : Continuous (fun z : ℝ ↦ heatPoly (max (-1) z) + δ) := by
    unfold heatPoly
    exact (((continuous_const.max continuous_id).pow 5).sub
      (continuous_const.mul (continuous_const.max continuous_id))).add continuous_const |>.add
        continuous_const
  have hpos : ∀ z, 0 < ψ z := fun z ↦ heat_integrand_pos hB (le_max_left (-1) z) hδ
  exact ⟨(continuous_const.mul hpoly_cont.sqrt).inv₀ fun z ↦ (inv_pos.mp (hpos z)).ne', hpos⟩

/-- Exact solution `yHeat B T` of the rescaled radiative heat BVP on `[0, 1]`, defined by
inverting the separation-of-variables integral on `[1, T]`. -/
@[expose] noncomputable def yHeat (B T : ℝ) : ℝ → ℝ :=
  Function.invFunOn
    (fun y ↦ ∫ z in (1 : ℝ)..y,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (max (-1) z) + heatDelta B T))⁻¹) (Icc 1 T)

private lemma yHeat_core {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    let δ := heatDelta B T
    let ψ := fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly (max (-1) z) + δ))⁻¹
    let Φ := fun y ↦ ∫ z in (1 : ℝ)..y, ψ z
    Φ 1 = 0 ∧ Φ T = 1 ∧ (∀ x ∈ Icc 0 1, yHeat B T x ∈ Icc 1 T ∧ Φ (yHeat B T x) = x) ∧
    StrictMonoOn (yHeat B T) (Icc 0 1) ∧ ContinuousOn (yHeat B T) (Icc 0 1) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt (yHeat B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (yHeat B T x) + δ)) x) ∧
    (∀ x ∈ Icc 0 1, HasDerivWithinAt (yHeat B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (yHeat B T x) + δ)) (Icc 0 1) x) := by
  intro δ ψ Φ
  obtain ⟨hψ_cont, hψ_pos⟩ := clamped_heat_integrand_props hB (heatDelta_pos hB hT)
  have hΦ1 : Φ 1 = 0 := intervalIntegral.integral_same
  have hΦT : Φ T = 1 := by
    rw [← heatTimeIntegral_heatDelta hB hT, heatTimeIntegral_def]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hT.le]; intro z hz; dsimp [ψ]; rw [max_eq_right (by linarith [hz.1])]
  obtain ⟨hspec, hstrict, hcont, hd_Ioo, hd_Icc⟩ :=
    inv_strictMono_hasDerivWithinAt (Φ := Φ) (ψ := ψ) hT hψ_pos
      fun z ↦ (hψ_cont.integral_hasStrictDerivAt 1 z).hasDerivAt
  rw [hΦ1, hΦT] at hspec hstrict hcont hd_Ioo hd_Icc
  change (∀ x ∈ Icc 0 1, yHeat B T x ∈ Icc 1 T ∧ Φ (yHeat B T x) = x) at hspec
  change StrictMonoOn (yHeat B T) (Icc 0 1) at hstrict
  change ContinuousOn (yHeat B T) (Icc 0 1) at hcont
  change ∀ x ∈ Ioo 0 1, HasDerivAt (yHeat B T) (ψ (yHeat B T x))⁻¹ x at hd_Ioo
  change ∀ x ∈ Icc 0 1, HasDerivWithinAt (yHeat B T) (ψ (yHeat B T x))⁻¹ (Icc 0 1) x at hd_Icc
  have hval : ∀ x ∈ Icc (0 : ℝ) 1,
      (ψ (yHeat B T x))⁻¹ = Real.sqrt 2 * B * Real.sqrt (heatPoly (yHeat B T x) + δ) := by
    intro x hx; dsimp [ψ]; rw [inv_inv, max_eq_right (by linarith [(hspec x hx).1.1])]
  exact ⟨hΦ1, hΦT, hspec, hstrict, hcont,
    fun x hx ↦ (hval x (Ioo_subset_Icc_self hx)) ▸ hd_Ioo x hx,
    fun x hx ↦ (hval x hx) ▸ hd_Icc x hx⟩

/-- Left boundary value `yHeat B T 0 = 1` for `0 < B` and `1 < T`. -/
theorem yHeat_zero {B T : ℝ} (hB : 0 < B) (hT : 1 < T) : yHeat B T 0 = 1 := by
  obtain ⟨hΦ1, _, hspec, _, _, _, _⟩ := yHeat_core hB hT
  obtain ⟨hc, hp⟩ := clamped_heat_integrand_props hB (heatDelta_pos hB hT)
  exact (strictMono_of_hasDerivAt_pos (fun z ↦ (hc.integral_hasStrictDerivAt 1 z).hasDerivAt)
    hp).injective ((hspec 0 ⟨le_rfl, zero_le_one⟩).2.trans hΦ1.symm)

/-- Right boundary value `yHeat B T 1 = T` for `0 < B` and `1 < T`. -/
theorem yHeat_one {B T : ℝ} (hB : 0 < B) (hT : 1 < T) : yHeat B T 1 = T := by
  obtain ⟨_, hΦT, hspec, _, _, _, _⟩ := yHeat_core hB hT
  obtain ⟨hc, hp⟩ := clamped_heat_integrand_props hB (heatDelta_pos hB hT)
  exact (strictMono_of_hasDerivAt_pos (fun z ↦ (hc.integral_hasStrictDerivAt 1 z).hasDerivAt)
    hp).injective ((hspec 1 ⟨zero_le_one, le_rfl⟩).2.trans hΦT.symm)

/-- Strict monotonicity of `yHeat B T` on `[0, 1]` for `0 < B` and `1 < T`. -/
theorem yHeat_strictMonoOn {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    StrictMonoOn (yHeat B T) (Icc 0 1) := (yHeat_core hB hT).2.2.2.1

/-- First-order derivative of `yHeat B T` on `(0, 1)`. -/
theorem yHeat_hasDerivAt {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (yHeat B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (yHeat B T x) + heatDelta B T)) x :=
  (yHeat_core hB hT).2.2.2.2.2.1 x hx

/-- First-order derivative of `yHeat B T` within `[0, 1]` (including endpoints `0` and `1`). -/
theorem yHeat_hasDerivWithinAt {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (yHeat B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (yHeat B T x) + heatDelta B T)) (Icc 0 1) x :=
  (yHeat_core hB hT).2.2.2.2.2.2 x hx

/-- Second-order derivative `yHeat'' = 5 B² (yHeat⁴ - 1)` on `(0, 1)`. -/
theorem yHeat_hasDerivAt_second {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (deriv (yHeat B T)) (5 * B ^ 2 * (yHeat B T x ^ 4 - 1)) x := by
  have hy_mem := ((yHeat_core hB hT).2.2.1 x (Ioo_subset_Icc_self hx)).1
  have hp_pos : 0 < heatPoly (yHeat B T x) + heatDelta B T :=
    add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith [hy_mem.1]))
      (heatDelta_pos hB hT)
  have hev : ∀ᶠ w in 𝓝 x, HasDerivAt (yHeat B T)
      (Real.sqrt 2 * B * Real.sqrt (heatPoly (yHeat B T w) + heatDelta B T)) w := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw using yHeat_hasDerivAt hB hT hw
  refine (second_deriv_of_sqrt_potential (P := fun z ↦ heatPoly z + heatDelta B T)
    hp_pos ((hasDerivAt_heatPoly (yHeat B T x)).add_const _) hev).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]; ring

/-- `yHeat B T` solves `IsHeatBVP B T` for `0 < B` and `1 < T`. -/
theorem yHeat_isHeatBVP {B T : ℝ} (hB : 0 < B) (hT : 1 < T) : IsHeatBVP B T (yHeat B T) := by
  obtain ⟨_, _, hspec, _, hcont, _, _⟩ := yHeat_core hB hT
  refine ⟨hcont, fun x hx ↦ (hspec x hx).1, fun x hx ↦ ?_, yHeat_zero hB hT, yHeat_one hB hT⟩
  have hd1 := yHeat_hasDerivAt hB hT hx
  exact ⟨hd1.deriv ▸ hd1, yHeat_hasDerivAt_second hB hT hx⟩

/-- Convexity of `yHeat B T` on `[0, 1]` for `0 < B` and `1 < T`. -/
theorem yHeat_convexOn {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    ConvexOn ℝ (Icc 0 1) (yHeat B T) := by
  have hbvp := yHeat_isHeatBVP hB hT
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (f' := deriv (yHeat B T))
    (f'' := fun x ↦ 5 * B ^ 2 * (yHeat B T x ^ 4 - 1)) hbvp.1
    (by rw [interior_Icc]; exact fun x hx ↦ (hbvp.2.2.1 x hx).1.hasDerivWithinAt)
    (by rw [interior_Icc]; exact fun x hx ↦ (hbvp.2.2.1 x hx).2.hasDerivWithinAt) ?_
  rw [interior_Icc]; intro x hx
  have hp : 1 ≤ yHeat B T x ^ 4 := one_le_pow₀ (hbvp.2.1 x (Ioo_subset_Icc_self hx)).1
  nlinarith [sq_nonneg B]

/-- Uniqueness of the rescaled radiative heat BVP solution on `[0, 1]`. -/
theorem yHeat_unique {B T : ℝ} (hB : 0 < B) (hT : 1 < T) {y : ℝ → ℝ}
    (hy : IsHeatBVP B T y) : EqOn y (yHeat B T) (Icc 0 1) := by
  have hy0 := yHeat_isHeatBVP hB hT
  have hstrict : StrictMonoOn (fun z : ℝ ↦ 5 * B ^ 2 * (z ^ 4 - 1)) (Icc 1 T) :=
    (pow_four_strictMonoOn hB).mono fun z hz ↦ le_trans zero_le_one hz.1
  exact fun x hx ↦ le_antisymm
    (secondOrderBVP_comparison_le zero_lt_one hT.le hy0.1 hy.1 hy0.2.1 hy.2.1 hy0.2.2.1 hy.2.2.1
      (Or.inl hstrict) (fun _ _ ↦ le_rfl) (by rw [hy.2.2.2.1, hy0.2.2.2.1])
      (by rw [hy.2.2.2.2, hy0.2.2.2.2]) x hx)
    (secondOrderBVP_comparison_le zero_lt_one hT.le hy.1 hy0.1 hy.2.1 hy0.2.1 hy.2.2.1 hy0.2.2.1
      (Or.inl hstrict) (fun _ _ ↦ le_rfl) (by rw [hy0.2.2.2.1, hy.2.2.2.1])
      (by rw [hy0.2.2.2.2, hy.2.2.2.2]) x hx)

/-- Exact solution `uHeat b t x = t * yHeat (scaledParam b t) t⁻¹ (1 - x)` of the physical
radiative heat-conduction BVP on `[0, 1]`. -/
@[expose] noncomputable def uHeat (b t x : ℝ) : ℝ := t * yHeat (scaledParam b t) t⁻¹ (1 - x)

lemma uHeat_def (b t x : ℝ) : uHeat b t x = t * yHeat (scaledParam b t) t⁻¹ (1 - x) := rfl

/-- `uHeat b t` solves `IsHeatSolution b t` for `0 < b` and `0 < t < 1`. -/
theorem uHeat_isHeatSolution {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (ht1 : t < 1) :
    IsHeatSolution b t (uHeat b t) := by
  rw [isHeatSolution_iff_isHeatBVP ht]
  have heq : (fun x ↦ uHeat b t (1 - x) / t) = yHeat (scaledParam b t) t⁻¹ := by
    ext x; rw [uHeat_def, sub_sub_cancel, mul_div_cancel_left₀ _ ht.ne']
  rw [heq]; exact yHeat_isHeatBVP (scaledParam_pos hb ht) (one_lt_inv₀ ht |>.mpr ht1)

/-- Uniqueness of the physical radiative heat-conduction BVP solution on `[0, 1]`. -/
theorem uHeat_unique {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (ht1 : t < 1) {u : ℝ → ℝ}
    (hu : IsHeatSolution b t u) : EqOn u (uHeat b t) (Icc 0 1) := by
  have huniq := yHeat_unique (scaledParam_pos hb ht) (one_lt_inv₀ ht |>.mpr ht1)
    ((isHeatSolution_iff_isHeatBVP ht).mp hu)
  intro x hx
  have hx_eq := huniq (x := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  dsimp at hx_eq; rw [sub_sub_cancel] at hx_eq
  rw [uHeat_def, ← hx_eq, mul_div_cancel₀ _ ht.ne']

/-! ### 3. Zero-Ambient (`t = 0`) Exact Solution and Shooting Family -/

/-- Separation-of-variables transit-time integral for `t = 0`:
`∫ u in 0..1, (√2 * b / √5 * √(u ^ 5 + γ))⁻¹`. -/
@[expose] noncomputable def zeroTimeIntegral (b γ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (u ^ 5 + γ))⁻¹

lemma zeroTimeIntegral_def (b γ : ℝ) :
    zeroTimeIntegral b γ =
      ∫ u in (0 : ℝ)..1, (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (u ^ 5 + γ))⁻¹ := rfl

private lemma zero_integrand_pos {b z γ : ℝ} (hb : 0 < b) (hz : 0 ≤ z) (hγ : 0 < γ) :
    0 < (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (z ^ 5 + γ))⁻¹ :=
  inv_pos.mpr (mul_pos (by positivity)
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (pow_nonneg hz 5) hγ)))

private lemma zero_integrand_contOn {b a c γ : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hγ : 0 < γ) :
    ContinuousOn (fun u ↦ (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (u ^ 5 + γ))⁻¹) (Icc a c) :=
  (continuousOn_const.mul ((continuousOn_id.pow 5).add continuousOn_const).sqrt).inv₀ fun _ hu ↦
    (inv_pos.mp (zero_integrand_pos hb (le_trans ha hu.1) hγ)).ne'

private lemma zeroTimeIntegral_strictAntiOn {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (zeroTimeIntegral b) (Ioi 0) :=
  (strictAntiOn_and_contOn_param_integral (P := fun u : ℝ ↦ u ^ 5) zero_lt_one
    (c₀ := Real.sqrt 2 * b / Real.sqrt 5) (by positivity) (continuous_pow 5)
    fun _ hu ↦ pow_nonneg hu.1 5).1

/-- Existence and uniqueness of the integration constant `γ > 0` solving
`zeroTimeIntegral b γ = 1` for `0 < b`. -/
theorem existsUnique_uZeroGamma {b : ℝ} (hb : 0 < b) :
    ∃! γ : ℝ, 0 < γ ∧ zeroTimeIntegral b γ = 1 := by
  let α : ℝ := Real.sqrt 2 * b / Real.sqrt 5
  have hα : 0 < α := by positivity
  obtain ⟨hanti, hcont, γ_hi, hγ_hi, h_lt_one⟩ := strictAntiOn_and_contOn_param_integral
    (P := fun u : ℝ ↦ u ^ 5) zero_lt_one hα (continuous_pow 5) fun _ hu ↦ pow_nonneg hu.1 5
  let q : ℝ := (2 * (α + 1))⁻¹
  have hq_pos : 0 < q := by positivity
  let c : ℝ := min 1 (q ^ 2)
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := min_le_left _ _
  let γ_lo : ℝ := c ^ 5
  have hγ_lo : 0 < γ_lo := by positivity
  have h_gt_one : 1 < zeroTimeIntegral b γ_lo := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((zero_integrand_contOn hb le_rfl hγ_lo).intervalIntegrable_of_Icc (μ := volume) hc_pos.le)
      ((zero_integrand_contOn hb hc_pos.le hγ_lo).intervalIntegrable_of_Icc (μ := volume) hc_le1)
    have hnonneg_right : 0 ≤ ∫ u in c..1, (α * Real.sqrt (u ^ 5 + γ_lo))⁻¹ :=
      intervalIntegral.integral_nonneg hc_le1 fun u hu ↦
        (zero_integrand_pos hb (le_trans hc_pos.le hu.1) hγ_lo).le
    have hmono_left : ∫ _ in (0 : ℝ)..c, (α * Real.sqrt (2 * γ_lo))⁻¹ ≤
        ∫ u in (0 : ℝ)..c, (α * Real.sqrt (u ^ 5 + γ_lo))⁻¹ := by
      refine intervalIntegral.integral_mono_on hc_pos.le intervalIntegrable_const
        ((zero_integrand_contOn hb le_rfl hγ_lo).intervalIntegrable_of_Icc hc_pos.le) fun u hu ↦ ?_
      have hp : 0 < u ^ 5 + γ_lo := add_pos_of_nonneg_of_pos (pow_nonneg hu.1 5) hγ_lo
      exact inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ hu.1 hu.2 5])) hα.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono_left
    have hc_val : 1 < c * (α * Real.sqrt (2 * γ_lo))⁻¹ := by
      have hrt : Real.sqrt (2 * γ_lo) ≤ 2 * (c ^ 2 * Real.sqrt c) := by
        have hc5 : 2 * γ_lo = 2 * ((c ^ 2) ^ 2 * c) := by dsimp [γ_lo]; ring
        rw [hc5, Real.sqrt_mul zero_le_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
        have hrt2 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
        exact mul_le_mul_of_nonneg_right hrt2 (by positivity)
      rw [← div_eq_mul_inv, one_lt_div (by positivity : 0 < α * Real.sqrt (2 * γ_lo))]
      have hrtc_le : Real.sqrt c ≤ q := by
        rw [← Real.sqrt_sq hq_pos.le]; exact Real.sqrt_le_sqrt (min_le_right 1 (q ^ 2))
      have h1 : α * Real.sqrt (2 * γ_lo) ≤ 2 * α * c ^ 2 * Real.sqrt c := by
        linarith [mul_le_mul_of_nonneg_left hrt hα.le]
      have h2 : 2 * α * c ^ 2 * Real.sqrt c ≤ 2 * α * c * Real.sqrt c :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith [hc_pos, hc_le1]) (by positivity))
          (Real.sqrt_nonneg c)
      have h3 : 2 * α * c * Real.sqrt c ≤ 2 * α * c * q :=
        mul_le_mul_of_nonneg_left hrtc_le (by positivity)
      have hfrac : 2 * α * q < 1 := by
        dsimp [q]; rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
      nlinarith
    rw [zeroTimeIntegral_def]
    change 1 < ∫ u in (0 : ℝ)..1, (α * Real.sqrt (u ^ 5 + γ_lo))⁻¹; linarith
  exact existsUnique_of_strictAntiOn_Ioi hanti hcont hγ_lo hγ_hi h_gt_one h_lt_one

/-- Unique integration constant `γ > 0` solving `zeroTimeIntegral b γ = 1` for `0 < b`
(and `0` for `b ≤ 0`). -/
@[expose] noncomputable def uZeroGamma (b : ℝ) : ℝ :=
  if hb : 0 < b then (existsUnique_uZeroGamma hb).choose else 0

/-- Positivity of `uZeroGamma b` for `0 < b`. -/
theorem uZeroGamma_pos {b : ℝ} (hb : 0 < b) : 0 < uZeroGamma b := by
  simpa [uZeroGamma, hb] using (existsUnique_uZeroGamma hb).choose_spec.1.1

/-- Evaluation `zeroTimeIntegral b (uZeroGamma b) = 1` for `0 < b`. -/
theorem zeroTimeIntegral_uZeroGamma {b : ℝ} (hb : 0 < b) :
    zeroTimeIntegral b (uZeroGamma b) = 1 := by
  simpa [uZeroGamma, hb] using (existsUnique_uZeroGamma hb).choose_spec.1.2

/-- Forward shooting IVP solution `zeroShootPos b γ` for `t = 0`: solves
`w' = -(√2 b / √5) √(w ^ 5 + γ)` with `w(0) = 1` on `[0, 1]`. -/
@[expose] noncomputable def zeroShootPos (b γ x : ℝ) : ℝ :=
  Function.invFunOn
    (fun u ↦ ∫ z in (0 : ℝ)..u,
      (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt ((max 0 z) ^ 5 + γ))⁻¹)
    (Icc 0 1) (zeroTimeIntegral b γ - x)

private lemma zeroShootPos_core {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hI : 1 ≤ zeroTimeIntegral b γ) :
    (∀ x ∈ Icc 0 1, zeroShootPos b γ x ∈ Icc 0 1 ∧
      ∫ z in zeroShootPos b γ x..1,
        (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (z ^ 5 + γ))⁻¹ = x) ∧
    ContinuousOn (zeroShootPos b γ) (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, HasDerivWithinAt (zeroShootPos b γ)
      (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (zeroShootPos b γ x ^ 5 + γ))) (Icc 0 1) x) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt (zeroShootPos b γ)
      (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (zeroShootPos b γ x ^ 5 + γ))) x) := by
  let ψ : ℝ → ℝ := fun z ↦ (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt ((max 0 z) ^ 5 + γ))⁻¹
  have hψ_pos : ∀ z, 0 < ψ z := fun z ↦ zero_integrand_pos hb (le_max_left 0 z) hγ
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (((continuous_const.max continuous_id).pow 5).add
      continuous_const).sqrt).inv₀ fun z ↦ (inv_pos.mp (hψ_pos z)).ne'
  have hL_eq : (∫ z in (0 : ℝ)..1, ψ z) = zeroTimeIntegral b γ := by
    rw [zeroTimeIntegral_def]; refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]; intro z hz; dsimp [ψ]; rw [max_eq_right hz.1]
  obtain ⟨hspec, hcont, hdw, hd⟩ := inv_integral_affine_core (a := 0) (b := 1)
    (L := zeroTimeIntegral b γ) (s := -1) (ψ := ψ) zero_lt_one (Or.inr rfl) hL_eq hI
    hψ_cont hψ_pos
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  have hfun_eq : (fun x ↦ Function.invFunOn (fun y ↦ ∫ z in (0 : ℝ)..y, ψ z) (Icc 0 1)
      (if (-1 : ℝ) = 1 then zeroTimeIntegral b γ - (1 - x) else zeroTimeIntegral b γ - x)) =
      zeroShootPos b γ := by ext x; simp only [hne, ↓reduceIte]; rfl
  rw [hfun_eq] at hspec hcont hdw hd
  have hval : ∀ x ∈ Icc (0 : ℝ) 1, (-1 : ℝ) * (ψ (zeroShootPos b γ x))⁻¹ =
      -(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (zeroShootPos b γ x ^ 5 + γ)) := by
    intro x hx; dsimp [ψ]; rw [inv_inv, max_eq_right (hspec x hx).1.1]; ring
  refine ⟨fun x hx ↦ ⟨(hspec x hx).1, ?_⟩, hcont, fun x hx ↦ hval x hx ▸ hdw x hx,
    fun x hx ↦ hval x (Ioo_subset_Icc_self hx) ▸ hd x hx⟩
  have hint_eq := (hspec x hx).2; simp only [hne, ↓reduceIte] at hint_eq
  refine (intervalIntegral.integral_congr ?_).trans hint_eq
  rw [uIcc_of_le (hspec x hx).1.2]
  intro z hz; dsimp [ψ]; rw [max_eq_right (le_trans (hspec x hx).1.1 hz.1)]

/-- Initial condition `zeroShootPos b γ 0 = 1` when `0 < b`, `0 < γ`, and
`1 ≤ zeroTimeIntegral b γ`. -/
theorem zeroShootPos_at_zero {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hI : 1 ≤ zeroTimeIntegral b γ) : zeroShootPos b γ 0 = 1 := by
  obtain ⟨hmem, hint0⟩ := (zeroShootPos_core hb hγ hI).1 0 ⟨le_rfl, zero_le_one⟩
  by_contra hne; have hlt : zeroShootPos b γ 0 < 1 := lt_of_le_of_ne hmem.2 hne
  have hpos := intervalIntegral.integral_pos hlt (zero_integrand_contOn hb hmem.1 hγ)
    (fun z hz ↦ (zero_integrand_pos hb (le_trans hmem.1 hz.1.le) hγ).le)
    ⟨1, ⟨hlt.le, le_rfl⟩, zero_integrand_pos hb zero_le_one hγ⟩
  linarith

/-- Range bound `zeroShootPos b γ x ∈ [0, 1]` on `[0, 1]` when `0 < γ ≤ uZeroGamma b`. -/
theorem zeroShootPos_mem_Icc {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hγ_le : γ ≤ uZeroGamma b)
    {x : ℝ} (hx : x ∈ Icc 0 1) : zeroShootPos b γ x ∈ Icc 0 1 := by
  have hI : 1 ≤ zeroTimeIntegral b γ := by
    rw [← zeroTimeIntegral_uZeroGamma hb]
    exact (zeroTimeIntegral_strictAntiOn hb).antitoneOn hγ (uZeroGamma_pos hb) hγ_le
  exact ((zeroShootPos_core hb hγ hI).1 x hx).1

/-- First-order derivative of `zeroShootPos b γ` on `(0, 1)` when `0 < γ ≤ uZeroGamma b`. -/
theorem zeroShootPos_hasDerivAt {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hγ_le : γ ≤ uZeroGamma b)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (zeroShootPos b γ)
      (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (zeroShootPos b γ x ^ 5 + γ))) x := by
  have hI : 1 ≤ zeroTimeIntegral b γ := by
    rw [← zeroTimeIntegral_uZeroGamma hb]
    exact (zeroTimeIntegral_strictAntiOn hb).antitoneOn hγ (uZeroGamma_pos hb) hγ_le
  exact (zeroShootPos_core hb hγ hI).2.2.2 x hx

/-- First-order derivative of `zeroShootPos b γ` within `[0, 1]` when `0 < γ ≤ uZeroGamma b`. -/
theorem zeroShootPos_hasDerivWithinAt {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hγ_le : γ ≤ uZeroGamma b) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (zeroShootPos b γ)
      (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (zeroShootPos b γ x ^ 5 + γ))) (Icc 0 1) x := by
  have hI : 1 ≤ zeroTimeIntegral b γ := by
    rw [← zeroTimeIntegral_uZeroGamma hb]
    exact (zeroTimeIntegral_strictAntiOn hb).antitoneOn hγ (uZeroGamma_pos hb) hγ_le
  exact (zeroShootPos_core hb hγ hI).2.2.1 x hx

/-- Second-order ODE `w'' = b² w⁴` satisfied by `zeroShootPos b γ` on `(0, 1)`. -/
theorem zeroShootPos_hasDerivAt_second {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hγ_le : γ ≤ uZeroGamma b) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (deriv (zeroShootPos b γ)) (b ^ 2 * zeroShootPos b γ x ^ 4) x := by
  have hmem := zeroShootPos_mem_Icc hb hγ hγ_le (Ioo_subset_Icc_self hx)
  have hp_pos : 0 < zeroShootPos b γ x ^ 5 + γ := add_pos_of_nonneg_of_pos (pow_nonneg hmem.1 5) hγ
  have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 5 + γ) (5 * zeroShootPos b γ x ^ 4)
      (zeroShootPos b γ x) := by
    simpa using (hasDerivAt_pow 5 (zeroShootPos b γ x)).add_const γ
  have hev : ∀ᶠ w in 𝓝 x, HasDerivAt (zeroShootPos b γ)
      (-(Real.sqrt 2 * b / Real.sqrt 5) * Real.sqrt (zeroShootPos b γ w ^ 5 + γ)) w := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw
    simpa [neg_mul] using zeroShootPos_hasDerivAt hb hγ hγ_le hw
  refine (second_deriv_of_sqrt_potential (P := fun z ↦ z ^ 5 + γ) hp_pos hpow hev).congr_deriv ?_
  rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]; ring

/-- Exact zero-ambient radiative heat BVP solution `uZero b = zeroShootPos b (uZeroGamma b)`. -/
@[expose] noncomputable def uZero (b : ℝ) : ℝ → ℝ := zeroShootPos b (uZeroGamma b)

lemma uZero_def (b x : ℝ) : uZero b x = zeroShootPos b (uZeroGamma b) x := rfl

/-- First-order derivative of `uZero b` within `[0, 1]` for `0 < b`. -/
theorem uZero_hasDerivWithinAt {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (uZero b)
      (-(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (uZero b x ^ 5 + uZeroGamma b)))
      (Icc 0 1) x :=
  zeroShootPos_hasDerivWithinAt hb (uZeroGamma_pos hb) le_rfl hx

/-- Strict antitonicity of `uZero b` on `[0, 1]` for `0 < b`. -/
theorem uZero_strictAntiOn {b : ℝ} (hb : 0 < b) : StrictAntiOn (uZero b) (Icc 0 1) := by
  have hγ := uZeroGamma_pos hb
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
    (zeroShootPos_core hb hγ (zeroTimeIntegral_uZeroGamma hb).ge).2.1
    (f' := fun x ↦ -(Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (uZero b x ^ 5 + uZeroGamma b)))
    (by rw [interior_Icc]
        exact fun x hx ↦ (zeroShootPos_hasDerivAt hb hγ le_rfl hx).hasDerivWithinAt) ?_
  rw [interior_Icc]; intro x hx
  have hmem := zeroShootPos_mem_Icc hb hγ le_rfl (Ioo_subset_Icc_self hx)
  have hp : 0 < uZero b x ^ 5 + uZeroGamma b := add_pos_of_nonneg_of_pos (pow_nonneg hmem.1 5) hγ
  exact neg_lt_zero.mpr (by positivity)

/-- `uZero b` solves `IsZeroAmbientHeatBVP b` for `0 < b`. -/
theorem uZero_isZeroAmbientHeatBVP {b : ℝ} (hb : 0 < b) : IsZeroAmbientHeatBVP b (uZero b) := by
  have hγ := uZeroGamma_pos hb; have hI := zeroTimeIntegral_uZeroGamma hb
  obtain ⟨hspec, hcont, _, _⟩ := zeroShootPos_core hb hγ hI.ge
  refine ⟨hcont, fun x hx ↦ (hspec x hx).1, fun x hx ↦ ?_, zeroShootPos_at_zero hb hγ hI.ge, ?_⟩
  · have hd1 := zeroShootPos_hasDerivAt hb hγ le_rfl hx
    exact ⟨hd1.deriv ▸ hd1, zeroShootPos_hasDerivAt_second hb hγ le_rfl hx⟩
  · obtain ⟨hmem1, hint1⟩ := hspec 1 ⟨zero_le_one, le_rfl⟩
    change uZero b 1 ∈ Icc 0 1 at hmem1
    change ∫ z in uZero b 1..1,
      (Real.sqrt 2 * b / Real.sqrt 5 * Real.sqrt (z ^ 5 + uZeroGamma b))⁻¹ = 1 at hint1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((zero_integrand_contOn hb le_rfl hγ).intervalIntegrable_of_Icc (μ := volume) hmem1.1)
      ((zero_integrand_contOn hb hmem1.1 hγ).intervalIntegrable_of_Icc (μ := volume) hmem1.2)
    rw [hint1, ← zeroTimeIntegral_def, hI] at hsplit; by_contra hne
    have hgt : 0 < uZero b 1 := lt_of_le_of_ne hmem1.1 (Ne.symm hne)
    have hpos := intervalIntegral.integral_pos hgt (zero_integrand_contOn hb le_rfl hγ)
      (fun z hz ↦ (zero_integrand_pos hb hz.1.le hγ).le)
      ⟨0, ⟨le_rfl, hgt.le⟩, zero_integrand_pos hb le_rfl hγ⟩
    linarith

/-- Uniqueness of the zero-ambient radiative heat BVP solution on `[0, 1]`. -/
theorem uZero_unique {b : ℝ} (hb : 0 < b) {u : ℝ → ℝ}
    (hu : IsZeroAmbientHeatBVP b u) : EqOn u (uZero b) (Icc 0 1) := by
  have hu0 := uZero_isZeroAmbientHeatBVP hb
  have hstrict : StrictMonoOn (fun z : ℝ ↦ b ^ 2 * z ^ 4) (Icc 0 1) := fun z₁ hz₁ z₂ _ hlt ↦
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hz₁.1 (by decide)) (sq_pos_of_pos hb)
  exact fun x hx ↦ le_antisymm
    (secondOrderBVP_comparison_le zero_lt_one zero_le_one hu0.1 hu.1 hu0.2.1 hu.2.1 hu0.2.2.1
      hu.2.2.1 (Or.inl hstrict) (fun _ _ ↦ le_rfl) (by rw [hu.2.2.2.1, hu0.2.2.2.1])
      (by rw [hu.2.2.2.2, hu0.2.2.2.2]) x hx)
    (secondOrderBVP_comparison_le zero_lt_one zero_le_one hu.1 hu0.1 hu.2.1 hu0.2.1 hu.2.2.1
      hu0.2.2.1 (Or.inl hstrict) (fun _ _ ↦ le_rfl) (by rw [hu0.2.2.2.1, hu.2.2.2.1])
      (by rw [hu0.2.2.2.2, hu.2.2.2.2]) x hx)

end Papers.arxiv_2311_04065
