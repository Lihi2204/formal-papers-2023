module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Papers.arxiv_2304_04847.CharacteristicRoots
public import Papers.arxiv_2304_04847.BridgeClaim

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quasi-Upper Solutions (`Claim 6` and `etaNu1`) and Claim 7 Refutation

Formalization of the piecewise exponential quasi-upper profile `quasiUpperPhi` (`φ₁`),
Claim 6, the generalized quasi-upper solution along the full delayed
characteristic branch `etaNu1` (for Corollary 3.11 down to `c > 2√(p - δ)`), and the
complete Claim 7 refutation theorems consuming `CharacteristicRoots` and
`BridgeClaim` (`arXiv:2304.04847`).

## Main declarations

- `quasiUpperPhi`, `quasiUpperPhiDD`: piecewise $C^1$ exponential quasi-upper profile
  `φ₁(t)` and its weak second derivative `φ₁''(t)`.
- `quasiUpperPhi_continuous`, `quasiUpperPhi_contDiff_one`, `deriv_quasiUpperPhi_apply`,
  `quasiUpperPhi_hasWeakSecondDeriv`, `quasiUpperPhi_bounds`, `quasiUpperPhi_monotone`,
  `quasiUpperPhi_mem_gammaProfile`, `quasiUpperPhi_le_exp_tail`: regularity, bounds,
  monotonicity, profile membership, and exponential tail bound.
- `quasiUpperPhi_isWaveQuasiUpper_of_eta2`, `claim_6`: Claim 6 using `eta2` near `μ₂`
  for `c > 2√p`, small `r₁ = cτ₁ > 0`, and arbitrary `τ₂ > 0`.
- `one_sub_w_mul_exp_le`, `quasiUpperPhi_isWaveQuasiUpper_of_etaNu1`: generalized
  quasi-upper solution using `etaNu1` for `c > 2√(p - δ)` and small `τ₁, τ₂ > 0`.
- `claim_7_disproof_repaired`, `claim_7_disproof_literal`,
  `claim_7_disproof_literal_small_delay`, `claim_7_disproof_sampleParams_all_T`,
  `claim_7_standing_nonvacuity`: Claim 7 refutation theorems and non-vacuity witness.

## Source correspondence

- Claim 6: `main.tex` lines 255–329.
- Claim 7: `main.tex` lines 352–387.
-/

namespace Papers.arxiv_2304_04847

open Filter MeasureTheory Set
open scoped Topology

public section

/-! ## Section 1: Quasi-Upper Profile `quasiUpperPhi` and Regularity API -/

/-- Piecewise exponential quasi-upper profile `φ₁` (`t₀ = 0`):
`(Uₑ / 2) * exp (η * t)` for `t ≤ 0` and `Uₑ * (1 - (1 / 2) * exp (-η * t))` for `t > 0`. -/
noncomputable def quasiUpperPhi (Uₑ η t : ℝ) : ℝ :=
  if t ≤ 0 then (Uₑ / 2) * Real.exp (η * t) else Uₑ * (1 - (1 / 2) * Real.exp (-η * t))

theorem quasiUpperPhi_def (Uₑ η : ℝ) : quasiUpperPhi Uₑ η = fun t ↦
    if t ≤ 0 then (Uₑ / 2) * Real.exp (η * t) else Uₑ * (1 - (1 / 2) * Real.exp (-η * t)) := by
  unfold quasiUpperPhi; rfl

@[simp]
theorem quasiUpperPhi_apply (Uₑ η t : ℝ) : quasiUpperPhi Uₑ η t =
    if t ≤ 0 then (Uₑ / 2) * Real.exp (η * t) else Uₑ * (1 - (1 / 2) * Real.exp (-η * t)) := by
  unfold quasiUpperPhi; rfl

/-- Piecewise weak second derivative `φ₁''` of `quasiUpperPhi Uₑ η`:
`(Uₑ * η ^ 2 / 2) * exp (η * t)` for `t ≤ 0` and `-(Uₑ * η ^ 2 / 2) * exp (-η * t)` for
`t > 0`. -/
noncomputable def quasiUpperPhiDD (Uₑ η t : ℝ) : ℝ :=
  if t ≤ 0 then (Uₑ * η ^ 2 / 2) * Real.exp (η * t)
  else -(Uₑ * η ^ 2 / 2) * Real.exp (-η * t)

theorem quasiUpperPhiDD_def (Uₑ η : ℝ) : quasiUpperPhiDD Uₑ η = fun t ↦
    if t ≤ 0 then (Uₑ * η ^ 2 / 2) * Real.exp (η * t)
    else -(Uₑ * η ^ 2 / 2) * Real.exp (-η * t) := by
  unfold quasiUpperPhiDD; rfl

@[simp]
theorem quasiUpperPhiDD_apply (Uₑ η t : ℝ) : quasiUpperPhiDD Uₑ η t =
    if t ≤ 0 then (Uₑ * η ^ 2 / 2) * Real.exp (η * t)
    else -(Uₑ * η ^ 2 / 2) * Real.exp (-η * t) := by
  unfold quasiUpperPhiDD; rfl

private noncomputable def quasiUpperPhiD (Uₑ η t : ℝ) : ℝ :=
  if t ≤ 0 then (Uₑ * η / 2) * Real.exp (η * t) else (Uₑ * η / 2) * Real.exp (-η * t)

private theorem quasiUpperPhi_of_le {Uₑ η t : ℝ} (ht : t ≤ 0) :
    quasiUpperPhi Uₑ η t = (Uₑ / 2) * Real.exp (η * t) := by
  rw [quasiUpperPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem quasiUpperPhi_of_gt {Uₑ η t : ℝ} (ht : 0 < t) :
    quasiUpperPhi Uₑ η t = Uₑ * (1 - (1 / 2) * Real.exp (-η * t)) := by
  rw [quasiUpperPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

private theorem quasiUpperPhiD_of_le {Uₑ η t : ℝ} (ht : t ≤ 0) :
    quasiUpperPhiD Uₑ η t = (Uₑ * η / 2) * Real.exp (η * t) := by
  rw [quasiUpperPhiD, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem quasiUpperPhiD_of_gt {Uₑ η t : ℝ} (ht : 0 < t) :
    quasiUpperPhiD Uₑ η t = (Uₑ * η / 2) * Real.exp (-η * t) := by
  rw [quasiUpperPhiD, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

private theorem quasiUpperPhiDD_of_le {Uₑ η t : ℝ} (ht : t ≤ 0) :
    quasiUpperPhiDD Uₑ η t = (Uₑ * η ^ 2 / 2) * Real.exp (η * t) := by
  rw [quasiUpperPhiDD_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem quasiUpperPhiDD_of_gt {Uₑ η t : ℝ} (ht : 0 < t) :
    quasiUpperPhiDD Uₑ η t = -(Uₑ * η ^ 2 / 2) * Real.exp (-η * t) := by
  rw [quasiUpperPhiDD_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

private theorem hasDerivAt_of_left_right_zero {f g₁ g₂ : ℝ → ℝ} {d : ℝ}
    (h_left : f =ᶠ[𝓝[<] 0] g₁) (h_val1 : f 0 = g₁ 0) (hg₁ : HasDerivAt g₁ d 0)
    (h_right : f =ᶠ[𝓝[>] 0] g₂) (h_val2 : f 0 = g₂ 0) (hg₂ : HasDerivAt g₂ d 0) :
    HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_tendsto_slope,
    show ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 from by ext x; exact ne_iff_lt_or_gt,
    nhdsWithin_union]
  refine Tendsto.sup
    (((hasDerivAt_iff_tendsto_slope.mp hg₁).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)).congr' (by
      filter_upwards [h_left] with x hx; simp [slope, hx, h_val1]))
    (((hasDerivAt_iff_tendsto_slope.mp hg₂).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)).congr' (by
      filter_upwards [h_right] with x hx; simp [slope, hx, h_val2]))

private theorem hasDerivAt_exp_left (Uₑ η t : ℝ) :
    HasDerivAt (fun x ↦ (Uₑ / 2) * Real.exp (η * x)) ((Uₑ * η / 2) * Real.exp (η * t)) t := by
  have h1 : HasDerivAt (fun x ↦ η * x) η t := by simpa using (hasDerivAt_id t).const_mul η
  convert h1.exp.const_mul (Uₑ / 2) using 1; ring

private theorem hasDerivAt_exp_right (Uₑ η t : ℝ) :
    HasDerivAt (fun x ↦ Uₑ * (1 - (1 / 2) * Real.exp (-η * x)))
      ((Uₑ * η / 2) * Real.exp (-η * t)) t := by
  have h1 : HasDerivAt (fun x ↦ -η * x) (-η) t := by simpa using (hasDerivAt_id t).const_mul (-η)
  have h2 := ((hasDerivAt_const t (1 : ℝ)).sub (h1.exp.const_mul (1 / 2))).const_mul Uₑ
  convert h2 using 1; ring

private theorem hasDerivAt_quasiUpperPhi (Uₑ η t : ℝ) :
    HasDerivAt (quasiUpperPhi Uₑ η) (quasiUpperPhiD Uₑ η t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [quasiUpperPhiD_of_le ht.le]
    exact (hasDerivAt_exp_left Uₑ η t).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds ht] with x (hx : x < 0); exact quasiUpperPhi_of_le hx.le
  · rw [quasiUpperPhiD_of_le le_rfl, mul_zero, Real.exp_zero, mul_one]
    have hv1 : quasiUpperPhi Uₑ η 0 = (Uₑ / 2) * Real.exp (η * 0) :=
      quasiUpperPhi_of_le le_rfl
    have hv2 : quasiUpperPhi Uₑ η 0 = Uₑ * (1 - (1 / 2) * Real.exp (-η * 0)) := by
      rw [quasiUpperPhi_of_le le_rfl, mul_zero, show (-η : ℝ) * 0 = 0 by ring, Real.exp_zero]
      ring
    have hg1 : HasDerivAt (fun x ↦ (Uₑ / 2) * Real.exp (η * x)) (Uₑ * η / 2) 0 := by
      convert hasDerivAt_exp_left Uₑ η 0 using 1; simp
    have hg2 : HasDerivAt (fun x ↦ Uₑ * (1 - (1 / 2) * Real.exp (-η * x)))
        (Uₑ * η / 2) 0 := by
      convert hasDerivAt_exp_right Uₑ η 0 using 1
      rw [show (-η : ℝ) * 0 = 0 by ring, Real.exp_zero, mul_one]
    refine hasDerivAt_of_left_right_zero ?_ hv1 hg1 ?_ hv2 hg2
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0); exact quasiUpperPhi_of_le hx.le
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); exact quasiUpperPhi_of_gt hx
  · rw [quasiUpperPhiD_of_gt ht]
    exact (hasDerivAt_exp_right Uₑ η t).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x); exact quasiUpperPhi_of_gt hx

private theorem continuous_quasiUpperPhiD (Uₑ η : ℝ) : Continuous (quasiUpperPhiD Uₑ η) := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  have h1 : ContinuousOn (quasiUpperPhiD Uₑ η) (Iic 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (Uₑ * η / 2) * Real.exp (η * t)).continuousOn.congr fun _ ht ↦
      quasiUpperPhiD_of_le ht
  have h2 : ContinuousOn (quasiUpperPhiD Uₑ η) (Ici 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (Uₑ * η / 2) * Real.exp (-η * t)).continuousOn.congr fun _ ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · rw [quasiUpperPhiD_of_le le_rfl]; simp
      · exact quasiUpperPhiD_of_gt hgt
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- `quasiUpperPhi Uₑ η` is continuous on `ℝ` for all `Uₑ, η : ℝ`. -/
theorem quasiUpperPhi_continuous (Uₑ η : ℝ) : Continuous (quasiUpperPhi Uₑ η) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_quasiUpperPhi Uₑ η t).continuousAt

/-- `quasiUpperPhi Uₑ η` belongs to `C¹(ℝ, ℝ)` for all `Uₑ, η : ℝ`. -/
theorem quasiUpperPhi_contDiff_one (Uₑ η : ℝ) : ContDiff ℝ 1 (quasiUpperPhi Uₑ η) := by
  rw [contDiff_one_iff_deriv]
  have hd := hasDerivAt_quasiUpperPhi Uₑ η
  refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
  rw [show deriv (quasiUpperPhi Uₑ η) = quasiUpperPhiD Uₑ η from
    funext fun t ↦ (hd t).deriv]
  exact continuous_quasiUpperPhiD Uₑ η

/-- Exact piecewise formula for `deriv (quasiUpperPhi Uₑ η) t`. -/
theorem deriv_quasiUpperPhi_apply (Uₑ η t : ℝ) : deriv (quasiUpperPhi Uₑ η) t =
    if t ≤ 0 then (Uₑ * η / 2) * Real.exp (η * t) else (Uₑ * η / 2) * Real.exp (-η * t) :=
  (hasDerivAt_quasiUpperPhi Uₑ η t).deriv

private theorem deriv_quasiUpperPhi_of_nonneg (Uₑ η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (quasiUpperPhi Uₑ η) t = (Uₑ * η / 2) * Real.exp (-η * t) := by
  rw [deriv_quasiUpperPhi_apply]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

private theorem hasDerivAt_deriv_quasiUpperPhi_ne (Uₑ η : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (deriv (quasiUpperPhi Uₑ η)) (quasiUpperPhiDD Uₑ η t) t := by
  rw [show deriv (quasiUpperPhi Uₑ η) = quasiUpperPhiD Uₑ η from
    funext fun x ↦ (hasDerivAt_quasiUpperPhi Uₑ η x).deriv]
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [quasiUpperPhiDD_of_le hlt.le]
    have h1 : HasDerivAt (fun x ↦ η * x) η t := by simpa using (hasDerivAt_id t).const_mul η
    exact (by convert h1.exp.const_mul (Uₑ * η / 2) using 1; ring :
        HasDerivAt (fun x ↦ (Uₑ * η / 2) * Real.exp (η * x)) _ t).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0); exact quasiUpperPhiD_of_le hx.le
  · rw [quasiUpperPhiDD_of_gt hgt]
    have h1 : HasDerivAt (fun x ↦ -η * x) (-η) t := by
      simpa using (hasDerivAt_id t).const_mul (-η)
    exact (by convert h1.exp.const_mul (Uₑ * η / 2) using 1; ring :
        HasDerivAt (fun x ↦ (Uₑ * η / 2) * Real.exp (-η * x)) _ t).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x); exact quasiUpperPhiD_of_gt hx

/-- For `η ≥ 0`, `quasiUpperPhi Uₑ η` has weak second derivative `quasiUpperPhiDD Uₑ η`. -/
theorem quasiUpperPhi_hasWeakSecondDeriv (Uₑ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    HasWeakSecondDeriv (quasiUpperPhi Uₑ η) (quasiUpperPhiDD Uₑ η) := by
  have hexp_le : ∀ {t : ℝ}, t ≤ 0 → Real.exp (η * t) ≤ 1 := fun ht ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη ht)
  have hexp_neg_le : ∀ {t : ℝ}, 0 < t → Real.exp (-η * t) ≤ 1 := fun ht ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) ht.le)
  have hb0 : ∃ C₀ : ℝ, ∀ t : ℝ, |quasiUpperPhi Uₑ η t| ≤ C₀ := ⟨|Uₑ|, fun t ↦ by
    by_cases ht : t ≤ 0
    · rw [quasiUpperPhi_of_le ht, abs_mul, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
      nlinarith [abs_nonneg Uₑ, hexp_le ht]
    · have hgt : 0 < t := not_le.mp ht
      rw [quasiUpperPhi_of_gt hgt, abs_mul]
      have h1 : 1 - (1 / 2) * Real.exp (-η * t) ∈ Icc 0 1 :=
        ⟨by linarith [hexp_neg_le hgt], by linarith [Real.exp_pos (-η * t)]⟩
      rw [abs_of_nonneg h1.1]
      exact mul_le_of_le_one_right (abs_nonneg Uₑ) h1.2⟩
  have hb1 : ∃ C₁ : ℝ, ∀ t : ℝ, |deriv (quasiUpperPhi Uₑ η) t| ≤ C₁ :=
    ⟨|Uₑ * η / 2|, fun t ↦ by
      rw [deriv_quasiUpperPhi_apply]
      split_ifs with ht
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hexp_le ht)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hexp_neg_le (not_le.mp ht))⟩
  have hb2 : ∀ t : ℝ, |quasiUpperPhiDD Uₑ η t| ≤ |Uₑ * η ^ 2 / 2| := fun t ↦ by
    by_cases ht : t ≤ 0
    · rw [quasiUpperPhiDD_of_le ht, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hexp_le ht)
    · rw [quasiUpperPhiDD_of_gt (not_le.mp ht), abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hexp_neg_le (not_le.mp ht))
  have hc1 := quasiUpperPhi_contDiff_one Uₑ η
  let g₁ : ℝ → ℝ := fun t ↦ (Uₑ * η ^ 2 / 2) * Real.exp (η * t)
  let g₂ : ℝ → ℝ := fun t ↦ -(Uₑ * η ^ 2 / 2) * Real.exp (-η * t)
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hint_iv : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (quasiUpperPhiDD Uₑ η) volume a b := by
    intro a b hab
    have hsub : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Ioo u v, t ≠ 0) →
        IntervalIntegrable (quasiUpperPhiDD Uₑ η) volume u v := fun u v huv hne ↦ by
      rcases eq_or_lt_of_le huv with rfl | _
      · exact IntervalIntegrable.refl
      · by_cases hv : v ≤ 0
        · exact (hg₁.intervalIntegrable u v).congr_uIoo fun t ht ↦
            (quasiUpperPhiDD_of_le (lt_of_lt_of_le (uIoo_of_le huv ▸ ht).2 hv).le).symm
        · have hu : 0 ≤ u := by
            by_contra h
            exact hne 0 ⟨not_le.mp h, not_le.mp hv⟩ rfl
          exact (hg₂.intervalIntegrable u v).congr_uIoo fun t ht ↦
            (quasiUpperPhiDD_of_gt (lt_of_le_of_lt hu (uIoo_of_le huv ▸ ht).1)).symm
    by_cases h0 : (0 : ℝ) ∈ Ioo a b
    · exact (hsub a 0 h0.1.le fun t ht ↦ ne_of_lt ht.2).trans
        (hsub 0 b h0.2.le fun t ht ↦ ne_of_gt ht.1)
    · exact hsub a b hab fun t ht he ↦ h0 (he ▸ ht)
  have hloc : LocallyIntegrable (quasiUpperPhiDD Uₑ η) volume := fun x ↦
    ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (hint_iv (x - 1) (x + 1) (by linarith)).1.mono_set Ioo_subset_Ioc_self⟩
  have hftc : ∀ a b : ℝ, a ≤ b →
      deriv (quasiUpperPhi Uₑ η) b - deriv (quasiUpperPhi Uₑ η) a =
        ∫ t in a..b, quasiUpperPhiDD Uₑ η t := by
    intro a b hab
    have hno : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Ioo u v, t ≠ 0) →
        deriv (quasiUpperPhi Uₑ η) v - deriv (quasiUpperPhi Uₑ η) u =
          ∫ t in u..v, quasiUpperPhiDD Uₑ η t := fun u v huv hne ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
        (hc1.continuous_deriv le_rfl).continuousOn
        (fun t ht ↦ hasDerivAt_deriv_quasiUpperPhi_ne Uₑ η (hne t ht))
        (hint_iv u v huv)).symm
    by_cases h0 : (0 : ℝ) ∈ Ioo a b
    · have h1 := hno a 0 h0.1.le fun t ht ↦ ne_of_lt ht.2
      have h2 := hno 0 b h0.2.le fun t ht ↦ ne_of_gt ht.1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_iv a 0 h0.1.le) (hint_iv 0 b h0.2.le), ← h1, ← h2]
      ring
    · exact hno a b hab fun t ht he ↦ h0 (he ▸ ht)
  exact ⟨hc1, hb0, hb1, hloc, ⟨|Uₑ * η ^ 2 / 2|, Eventually.of_forall hb2⟩, hftc⟩

/-- Pointwise strict bounds `0 < quasiUpperPhi Uₑ η t < Uₑ` for `0 < Uₑ` and `0 ≤ η`. -/
theorem quasiUpperPhi_bounds {Uₑ η : ℝ} (hU : 0 < Uₑ) (hη : 0 ≤ η) (t : ℝ) :
    0 < quasiUpperPhi Uₑ η t ∧ quasiUpperPhi Uₑ η t < Uₑ := by
  by_cases ht : t ≤ 0
  · rw [quasiUpperPhi_of_le ht]
    have hexp_pos : 0 < Real.exp (η * t) := Real.exp_pos _
    have hexp_le : Real.exp (η * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη ht)
    exact ⟨by positivity, by nlinarith⟩
  · have hgt : 0 < t := not_le.mp ht
    rw [quasiUpperPhi_of_gt hgt]
    have hexp_pos : 0 < Real.exp (-η * t) := Real.exp_pos _
    have hexp_le : Real.exp (-η * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) hgt.le)
    exact ⟨by nlinarith, by nlinarith⟩

/-- `quasiUpperPhi Uₑ η` is nondecreasing for `0 ≤ Uₑ` and `0 ≤ η`. -/
theorem quasiUpperPhi_monotone {Uₑ η : ℝ} (hU : 0 ≤ Uₑ) (hη : 0 ≤ η) :
    Monotone (quasiUpperPhi Uₑ η) := by
  refine monotone_of_deriv_nonneg ((quasiUpperPhi_contDiff_one Uₑ η).differentiable one_ne_zero)
    fun t ↦ ?_
  rw [deriv_quasiUpperPhi_apply]
  split_ifs
  · exact mul_nonneg (div_nonneg (mul_nonneg hU hη) (by norm_num)) (Real.exp_pos _).le
  · exact mul_nonneg (div_nonneg (mul_nonneg hU hη) (by norm_num)) (Real.exp_pos _).le

/-- For `η > 0`, `quasiUpperPhi P.Uₑ η` belongs to the monotone profile set `GammaProfile P`. -/
theorem quasiUpperPhi_mem_gammaProfile (P : Params) {η : ℝ} (hη : 0 < η) :
    quasiUpperPhi P.Uₑ η ∈ GammaProfile P := by
  rw [mem_gammaProfile_iff]
  refine ⟨quasiUpperPhi_continuous P.Uₑ η, quasiUpperPhi_monotone P.Uₑ_pos.le hη.le,
    fun t ↦ let hb := quasiUpperPhi_bounds P.Uₑ_pos hη.le t; ⟨hb.1.le, hb.2.le⟩, ?_, ?_⟩
  · have hbot : Tendsto (fun t : ℝ ↦ (P.Uₑ / 2) * Real.exp (η * t)) atBot (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ ↦ η * t) atBot atBot := tendsto_id.const_mul_atBot hη
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (P.Uₑ / 2)
    refine hbot.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (quasiUpperPhi_of_le ht).symm
  · have htop : Tendsto (fun t : ℝ ↦ P.Uₑ * (1 - (1 / 2) * Real.exp (-η * t))) atTop
        (𝓝 P.Uₑ) := by
      have hmul : Tendsto (fun t : ℝ ↦ -η * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη)
      have hexp := Real.tendsto_exp_atBot.comp hmul
      have hlim :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.const_mul (1 / 2))).const_mul P.Uₑ
      rw [mul_zero, sub_zero, mul_one] at hlim
      exact hlim
    refine htop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (quasiUpperPhi_of_gt ht).symm

/-- Universal exponential upper tail bound `quasiUpperPhi Uₑ η t ≤ (Uₑ / 2) * exp (η * t)` for
all `Uₑ ≥ 0`, `η : ℝ`, and `t : ℝ`, using `1 - (1/2) e^{-x} ≤ (1/2) e^x`. -/
theorem quasiUpperPhi_le_exp_tail {Uₑ : ℝ} (hU : 0 ≤ Uₑ) (η t : ℝ) :
    quasiUpperPhi Uₑ η t ≤ (Uₑ / 2) * Real.exp (η * t) := by
  by_cases ht : t ≤ 0
  · rw [quasiUpperPhi_of_le ht]
  · rw [quasiUpperPhi_of_gt (not_le.mp ht)]
    set x := η * t
    have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
    have hexp_sq1 : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp_sq2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp_prod : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmid : 2 ≤ Real.exp x + Real.exp (-x) := by nlinarith
    have h1 : 1 - (1 / 2) * Real.exp (-x) ≤ (1 / 2) * Real.exp x := by linarith
    have h2 : Uₑ * (1 - (1 / 2) * Real.exp (-x)) ≤ Uₑ * ((1 / 2) * Real.exp x) :=
      mul_le_mul_of_nonneg_left h1 hU
    simpa [x, neg_mul] using h2.trans_eq (by ring)

/-! ## Section 2: Claim 6 with `eta2` -/

/-- Explicit parameter-level sufficiency for `quasiUpperPhi P.Uₑ η₂` to be a quasi-upper
solution in `GammaProfile P` when `η₂` solves `(CE1)`. -/
theorem quasiUpperPhi_isWaveQuasiUpper_of_eta2_root (P : Params)
    {η₂ : ℝ} (hη₂_pos : 0 < η₂) (hη₂_2p : 2 * P.p < P.c * η₂)
    (hCE1 : charPolyCE1Real P.c P.p P.r₁ η₂ = 0)
    (h_small : P.c * η₂ * Real.sinh (η₂ * P.r₁) ≤ P.δ / 2) :
    IsWaveQuasiUpperSolution P (quasiUpperPhi P.Uₑ η₂) ∧
      quasiUpperPhi P.Uₑ η₂ ∈ GammaProfile P := by
  refine ⟨?_, quasiUpperPhi_mem_gammaProfile P hη₂_pos⟩
  rw [isWaveQuasiUpperSolution_iff]
  refine ⟨quasiUpperPhiDD P.Uₑ η₂, quasiUpperPhi_hasWeakSecondDeriv P.Uₑ hη₂_pos.le, ?_⟩
  have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht0
  have hCE1_eq : η₂ ^ 2 - P.c * η₂ * Real.exp (P.r₁ * η₂) + P.p * Real.exp (P.r₁ * η₂) = 0 := by
    rwa [charPolyCE1Real_apply] at hCE1
  have h_birth_pos : 0 < quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) :=
    (quasiUpperPhi_bounds P.Uₑ_pos hη₂_pos.le _).1
  have hexp_birth_le_one : Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.ha.le)
      h_birth_pos.le)
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · by_cases ht_r1 : t < -P.r₁
    · have ht1_neg : t + P.r₁ < 0 := by linarith
      have ht2_le : η₂ * (t + (P.r₁ - P.r₂)) ≤ η₂ * (t + P.r₁) :=
        mul_le_mul_of_nonneg_left (by linarith [P.r₂_pos]) hη₂_pos.le
      have hphi_tail : quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) ≤
          (P.Uₑ / 2) * Real.exp (η₂ * (t + P.r₁)) :=
        (quasiUpperPhi_le_exp_tail P.Uₑ_pos.le η₂ _).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht2_le) (by positivity [P.Uₑ_pos]))
      have hbirth : P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) *
          Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂))) ≤
          (P.Uₑ * P.p / 2) * Real.exp (η₂ * (t + P.r₁)) := by
        calc P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) *
              Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)))
            ≤ P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) :=
              mul_le_of_le_one_right (mul_nonneg P.hp.le h_birth_pos.le) hexp_birth_le_one
          _ ≤ P.p * ((P.Uₑ / 2) * Real.exp (η₂ * (t + P.r₁))) :=
              mul_le_mul_of_nonneg_left hphi_tail P.hp.le
          _ = (P.Uₑ * P.p / 2) * Real.exp (η₂ * (t + P.r₁)) := by ring
      have hdd : quasiUpperPhiDD P.Uₑ η₂ t = (P.Uₑ * η₂ ^ 2 / 2) * Real.exp (η₂ * t) :=
        quasiUpperPhiDD_of_le ht_neg.le
      have hd : deriv (quasiUpperPhi P.Uₑ η₂) (t + P.r₁) =
          (P.Uₑ * η₂ / 2) * Real.exp (η₂ * (t + P.r₁)) := by
        rw [deriv_quasiUpperPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht1_neg.le h]
      have hval : quasiUpperPhi P.Uₑ η₂ (t + P.r₁) = (P.Uₑ / 2) * Real.exp (η₂ * (t + P.r₁)) :=
        quasiUpperPhi_of_le ht1_neg.le
      have hexp_split :
          Real.exp (η₂ * (t + P.r₁)) = Real.exp (η₂ * t) * Real.exp (P.r₁ * η₂) := by
        rw [← Real.exp_add]; ring_nf
      rw [nicholsonWaveEval_apply, hdd, hd, hval]
      have hcomb : (P.Uₑ * η₂ ^ 2 / 2) * Real.exp (η₂ * t) -
          P.c * ((P.Uₑ * η₂ / 2) * Real.exp (η₂ * (t + P.r₁))) -
          P.δ * ((P.Uₑ / 2) * Real.exp (η₂ * (t + P.r₁))) +
          (P.Uₑ * P.p / 2) * Real.exp (η₂ * (t + P.r₁)) =
          (P.Uₑ / 2) * Real.exp (η₂ * t) *
            (η₂ ^ 2 - P.c * η₂ * Real.exp (P.r₁ * η₂) + P.p * Real.exp (P.r₁ * η₂)) -
          (P.Uₑ * P.δ / 2) * Real.exp (η₂ * (t + P.r₁)) := by
        rw [hexp_split]; ring
      rw [hCE1_eq, mul_zero, zero_sub] at hcomb
      have hneg_δ : -(P.Uₑ * P.δ / 2) * Real.exp (η₂ * (t + P.r₁)) ≤ 0 := by
        nlinarith [P.Uₑ_pos, P.hδ, Real.exp_pos (η₂ * (t + P.r₁))]
      linarith [hbirth, hcomb, hneg_δ]
    · have ht1_nn : 0 ≤ t + P.r₁ := by linarith [not_lt.mp ht_r1]
      have hle_r1 : t + P.r₁ ≤ P.r₁ := by linarith
      have ht2_le : η₂ * (t + (P.r₁ - P.r₂)) ≤ η₂ * (t + P.r₁) :=
        mul_le_mul_of_nonneg_left (by linarith [P.r₂_pos]) hη₂_pos.le
      have hphi_tail : quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) ≤
          (P.Uₑ / 2) * Real.exp (η₂ * (t + P.r₁)) :=
        (quasiUpperPhi_le_exp_tail P.Uₑ_pos.le η₂ _).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht2_le) (by positivity [P.Uₑ_pos]))
      have hbirth : P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) *
          Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂))) ≤
          (P.Uₑ * P.p / 2) * Real.exp (η₂ * (t + P.r₁)) := by
        calc P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) *
              Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)))
            ≤ P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) :=
              mul_le_of_le_one_right (mul_nonneg P.hp.le h_birth_pos.le) hexp_birth_le_one
          _ ≤ P.p * ((P.Uₑ / 2) * Real.exp (η₂ * (t + P.r₁))) :=
              mul_le_mul_of_nonneg_left hphi_tail P.hp.le
          _ = (P.Uₑ * P.p / 2) * Real.exp (η₂ * (t + P.r₁)) := by ring
      have hphi_ge : P.Uₑ / 2 ≤ quasiUpperPhi P.Uₑ η₂ (t + P.r₁) := by
        have h0 : quasiUpperPhi P.Uₑ η₂ 0 = P.Uₑ / 2 := by
          rw [quasiUpperPhi_of_le le_rfl, mul_zero, Real.exp_zero, mul_one]
        rw [← h0]
        exact quasiUpperPhi_monotone P.Uₑ_pos.le hη₂_pos.le ht1_nn
      have hdd : quasiUpperPhiDD P.Uₑ η₂ t = (P.Uₑ * η₂ ^ 2 / 2) * Real.exp (η₂ * t) :=
        quasiUpperPhiDD_of_le ht_neg.le
      have hd : deriv (quasiUpperPhi P.Uₑ η₂) (t + P.r₁) =
          (P.Uₑ * η₂ / 2) * Real.exp (-η₂ * (t + P.r₁)) :=
        deriv_quasiUpperPhi_of_nonneg P.Uₑ η₂ ht1_nn
      have hexp_split :
          Real.exp (η₂ * (t + P.r₁)) = Real.exp (η₂ * t) * Real.exp (P.r₁ * η₂) := by
        rw [← Real.exp_add]; ring_nf
      have hce1_exp : (P.Uₑ * η₂ ^ 2 / 2) * Real.exp (η₂ * t) =
          (P.Uₑ * (P.c * η₂ - P.p) / 2) * Real.exp (η₂ * (t + P.r₁)) := by
        have h1 : η₂ ^ 2 = (P.c * η₂ - P.p) * Real.exp (P.r₁ * η₂) := by linarith
        calc (P.Uₑ * η₂ ^ 2 / 2) * Real.exp (η₂ * t)
            = (P.Uₑ * ((P.c * η₂ - P.p) * Real.exp (P.r₁ * η₂)) / 2) * Real.exp (η₂ * t) := by
              rw [h1]
          _ = (P.Uₑ * (P.c * η₂ - P.p) / 2) * Real.exp (η₂ * (t + P.r₁)) := by
              rw [hexp_split]; ring
      have hsinh_eq : Real.exp (η₂ * (t + P.r₁)) - Real.exp (-η₂ * (t + P.r₁)) =
          2 * Real.sinh (η₂ * (t + P.r₁)) := by
        rw [Real.sinh_eq]; ring_nf
      have hsinh_le : Real.sinh (η₂ * (t + P.r₁)) ≤ Real.sinh (η₂ * P.r₁) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hle_r1 hη₂_pos.le)
      rw [nicholsonWaveEval_apply]
      have hsub_le : quasiUpperPhiDD P.Uₑ η₂ t -
          P.c * deriv (quasiUpperPhi P.Uₑ η₂) (t + P.r₁) -
          P.δ * quasiUpperPhi P.Uₑ η₂ (t + P.r₁) +
          P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) *
            Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂))) ≤
          P.Uₑ * (P.c * η₂ * Real.sinh (η₂ * (t + P.r₁)) - P.δ / 2) := by
        rw [hdd, hd]
        calc (P.Uₑ * η₂ ^ 2 / 2) * Real.exp (η₂ * t) -
              P.c * ((P.Uₑ * η₂ / 2) * Real.exp (-η₂ * (t + P.r₁))) -
              P.δ * quasiUpperPhi P.Uₑ η₂ (t + P.r₁) +
              P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) *
                Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)))
            ≤ (P.Uₑ * (P.c * η₂ - P.p) / 2) * Real.exp (η₂ * (t + P.r₁)) -
                P.c * ((P.Uₑ * η₂ / 2) * Real.exp (-η₂ * (t + P.r₁))) -
                P.δ * (P.Uₑ / 2) + (P.Uₑ * P.p / 2) * Real.exp (η₂ * (t + P.r₁)) := by
              nlinarith [P.hδ, hce1_exp, hphi_ge, hbirth]
          _ = P.Uₑ * (P.c * η₂ * ((Real.exp (η₂ * (t + P.r₁)) -
                Real.exp (-η₂ * (t + P.r₁))) / 2) - P.δ / 2) := by ring
          _ = P.Uₑ * (P.c * η₂ * Real.sinh (η₂ * (t + P.r₁)) - P.δ / 2) := by
              rw [hsinh_eq]; ring
      have hrhs_le : P.Uₑ * (P.c * η₂ * Real.sinh (η₂ * (t + P.r₁)) - P.δ / 2) ≤ 0 := by
        have h1 : P.c * η₂ * Real.sinh (η₂ * (t + P.r₁)) ≤ P.c * η₂ * Real.sinh (η₂ * P.r₁) :=
          mul_le_mul_of_nonneg_left hsinh_le (mul_nonneg P.hc.le hη₂_pos.le)
        exact mul_nonpos_of_nonneg_of_nonpos P.Uₑ_pos.le (by linarith)
      exact hsub_le.trans hrhs_le
  · have ht1_pos : 0 < t + P.r₁ := by linarith [P.r₁_pos]
    have hbirth_mem : quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) ∈ Icc 0 (1 / P.a) :=
      ⟨h_birth_pos.le, (quasiUpperPhi_bounds P.Uₑ_pos hη₂_pos.le _).2.le.trans P.Uₑ_le_inv_a⟩
    have hUe_mem : P.Uₑ ∈ Icc 0 (1 / P.a) := ⟨P.Uₑ_pos.le, P.Uₑ_le_inv_a⟩
    have hbirth_le_Ue : P.p * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂)) *
        Real.exp (-P.a * quasiUpperPhi P.Uₑ η₂ (t + (P.r₁ - P.r₂))) ≤ P.δ * P.Uₑ := by
      have hm := birth_monotoneOn P.p P.a P.hp.le P.ha hbirth_mem hUe_mem
        (quasiUpperPhi_bounds P.Uₑ_pos hη₂_pos.le _).2.le
      linarith [P.reaction_at_Uₑ]
    have hdd : quasiUpperPhiDD P.Uₑ η₂ t = -(P.Uₑ * η₂ ^ 2 / 2) * Real.exp (-η₂ * t) :=
      quasiUpperPhiDD_of_gt ht_pos
    have hd : deriv (quasiUpperPhi P.Uₑ η₂) (t + P.r₁) =
        (P.Uₑ * η₂ / 2) * Real.exp (-η₂ * (t + P.r₁)) :=
      deriv_quasiUpperPhi_of_nonneg P.Uₑ η₂ ht1_pos.le
    have hval : quasiUpperPhi P.Uₑ η₂ (t + P.r₁) =
        P.Uₑ * (1 - (1 / 2) * Real.exp (-η₂ * (t + P.r₁))) :=
      quasiUpperPhi_of_gt ht1_pos
    have hexp_split :
        Real.exp (-η₂ * (t + P.r₁)) = Real.exp (-η₂ * t) * Real.exp (-η₂ * P.r₁) := by
      rw [← Real.exp_add]; ring_nf
    rw [nicholsonWaveEval_apply, hdd, hd, hval]
    have hcoeff : -(η₂ ^ 2) - P.c * η₂ * Real.exp (-η₂ * P.r₁) +
        P.δ * Real.exp (-η₂ * P.r₁) ≤ 0 := by
      have hδ_lt_cη : P.δ < P.c * η₂ := by linarith [P.δ_lt_p, P.hp, hη₂_2p]
      have hneg1 : -(η₂ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hη₂_pos)
      have hneg2 : (P.δ - P.c * η₂) * Real.exp (-η₂ * P.r₁) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hδ_lt_cη) (Real.exp_pos _)
      linarith
    have hprod_le : (P.Uₑ / 2) * Real.exp (-η₂ * t) *
        (-(η₂ ^ 2) - P.c * η₂ * Real.exp (-η₂ * P.r₁) + P.δ * Real.exp (-η₂ * P.r₁)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity [P.Uₑ_pos]) hcoeff
    have hid : -(P.Uₑ * η₂ ^ 2 / 2) * Real.exp (-η₂ * t) -
        P.c * ((P.Uₑ * η₂ / 2) * Real.exp (-η₂ * (t + P.r₁))) -
        P.δ * (P.Uₑ * (1 - (1 / 2) * Real.exp (-η₂ * (t + P.r₁)))) + P.δ * P.Uₑ =
        (P.Uₑ / 2) * Real.exp (-η₂ * t) *
          (-(η₂ ^ 2) - P.c * η₂ * Real.exp (-η₂ * P.r₁) + P.δ * Real.exp (-η₂ * P.r₁)) := by
      rw [hexp_split]; ring
    linarith [hbirth_le_Ue, hid, hprod_le]

/-- Claim 6: for `c > 2√p` (`1 < p / δ ≤ exp 1`, `a > 0`), there is a
delay threshold `R₀ > 0` such that for all `τ₁, τ₂ > 0` with `c * τ₁ < R₀`, `quasiUpperPhi`
with decay rate `eta2 P.c P.p P.r₁` is a `GammaProfile` quasi-upper solution. -/
theorem quasiUpperPhi_isWaveQuasiUpper_of_eta2 (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ)
    (ha : 0 < a) (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1) (hc : 2 * Real.sqrt p < c) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), c * τ₁ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      IsWaveQuasiUpperSolution P (quasiUpperPhi P.Uₑ (eta2 P.c P.p P.r₁)) ∧
        quasiUpperPhi P.Uₑ (eta2 P.c P.p P.r₁) ∈ GammaProfile P := by
  obtain ⟨R₁, hR₁_pos, _, htend, hroot⟩ := eta2_exists_pos_root hp hc
  have hsinh_tend : Tendsto (fun r₁ : ℝ ↦ c * eta2 c p r₁ * Real.sinh (eta2 c p r₁ * r₁))
      (𝓝[>] 0) (𝓝 0) := by
    have hr₁_tend : Tendsto (fun r₁ : ℝ ↦ r₁) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := htend.mul hr₁_tend
    have hsinh := Real.continuous_sinh.continuousAt.tendsto.comp hmul
    have h := ((tendsto_const_nhds (x := c)).mul htend).mul hsinh
    simpa [Real.sinh_zero] using h
  rcases Metric.tendsto_nhdsWithin_nhds.mp hsinh_tend (δ / 2) (half_pos hδ) with
    ⟨R₂, hR₂_pos, hR₂_ball⟩
  refine ⟨min R₁ R₂, lt_min hR₁_pos hR₂_pos, fun τ₁ τ₂ hτ₁ hτ₂ hlt ↦ ?_⟩
  intro P
  have hr₁_pos : 0 < P.r₁ := P.r₁_pos
  have hr₁_lt1 : P.r₁ < R₁ :=
    lt_of_lt_of_le (by simpa [Params.r₁_def] using hlt) (min_le_left _ _)
  have hr₁_lt2 : P.r₁ < R₂ :=
    lt_of_lt_of_le (by simpa [Params.r₁_def] using hlt) (min_le_right _ _)
  rcases hroot P.r₁ ⟨hr₁_pos.le, hr₁_lt1⟩ with ⟨hη_pos, _, h2p, hCE1⟩
  have hsinh_le : P.c * eta2 P.c P.p P.r₁ * Real.sinh (eta2 P.c P.p P.r₁ * P.r₁) ≤ P.δ / 2 := by
    have hd := hR₂_ball hr₁_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos])
    rw [Real.dist_eq, sub_zero] at hd
    exact ((le_abs_self _).trans hd.le : _)
  exact quasiUpperPhi_isWaveQuasiUpper_of_eta2_root P hη_pos h2p hCE1 hsinh_le

/-- Claim 6: alias matching the numbered paper claim. -/
theorem claim_6 (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a) (hgt : 1 < p / δ)
    (hle : p / δ ≤ Real.exp 1) (hc : 2 * Real.sqrt p < c) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), c * τ₁ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      IsWaveQuasiUpperSolution P (quasiUpperPhi P.Uₑ (eta2 P.c P.p P.r₁)) ∧
        quasiUpperPhi P.Uₑ (eta2 P.c P.p P.r₁) ∈ GammaProfile P :=
  quasiUpperPhi_isWaveQuasiUpper_of_eta2 p δ a c hp hδ ha hgt hle hc

/-! ## Section 3: Generalized Quasi-Upper Solution with `etaNu1` -/

/-- Elementary inequality `(1 - w) * exp (k * w) - (1 - w) ≤ k * w` for `k ∈ [0, 1]` and
`w ≥ 0`, proved via monotonicity of `w ↦ k * w - (1 - w) * (exp (k * w) - 1)`. -/
theorem one_sub_w_mul_exp_le {k w : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hw : 0 ≤ w) :
    (1 - w) * Real.exp (k * w) - (1 - w) ≤ k * w := by
  let g : ℝ → ℝ := fun u ↦ k * u - (1 - u) * (Real.exp (k * u) - 1)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (Real.exp (k * u) * (1 - k + k * u) - (1 - k)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x ↦ k * x) k u := by simpa using (hasDerivAt_id u).const_mul k
    have h2 : HasDerivAt (fun x ↦ 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by norm_num)
    have h3 : HasDerivAt (fun x ↦ Real.exp (k * x) - 1) (k * Real.exp (k * u)) u := by
      convert h1.exp.sub_const (1 : ℝ) using 1; ring
    convert h1.sub (h2.mul h3) using 1; ring
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · dsimp [g]; fun_prop
    · intro u _; exact (hg_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := (interior_Ici (a := (0 : ℝ)) ▸ hu).le
      rw [(hg_deriv u).deriv]
      have h1e : 1 ≤ Real.exp (k * u) := Real.one_le_exp (mul_nonneg hk0 hu0)
      have h1k : 0 ≤ 1 - k := sub_nonneg.mpr hk1
      have hku : 0 ≤ k * u := mul_nonneg hk0 hu0
      nlinarith
  have hg0 : g 0 ≤ g w := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw
  dsimp [g] at hg0
  simp only [mul_zero, Real.exp_zero, sub_self, sub_zero] at hg0
  linarith

private theorem birth_at_half_Ue (P : Params) :
    P.p * (P.Uₑ / 2) * Real.exp (-P.a * (P.Uₑ / 2)) =
      (P.Uₑ / 2) * Real.sqrt (P.p * P.δ) := by
  set e : ℝ := Real.exp (-P.a * (P.Uₑ / 2))
  have he_sq : e ^ 2 = P.δ / P.p := by
    dsimp [e]
    rw [sq, ← Real.exp_add, show -P.a * (P.Uₑ / 2) + -P.a * (P.Uₑ / 2) = -P.a * P.Uₑ by ring]
    exact P.exp_neg_a_mul_Uₑ
  have hpe_sq : (P.p * e) ^ 2 = P.p * P.δ := by
    rw [mul_pow, he_sq]
    have hp0 : P.p ≠ 0 := P.hp.ne'
    field_simp [hp0]
  have hpe_nn : 0 ≤ P.p * e := mul_nonneg P.hp.le (Real.exp_pos _).le
  have hpe : P.p * e = Real.sqrt (P.p * P.δ) := by
    rw [← hpe_sq, Real.sqrt_sq hpe_nn]
  calc P.p * (P.Uₑ / 2) * e = (P.Uₑ / 2) * (P.p * e) := by ring
    _ = (P.Uₑ / 2) * Real.sqrt (P.p * P.δ) := by rw [hpe]

/-- Explicit parameter-level sufficiency for `quasiUpperPhi P.Uₑ η` to be a quasi-upper
solution in `GammaProfile P` when `η` solves `charPolyFullReal`. -/
private theorem quasiUpperPhi_isWaveQuasiUpper_of_etaNu1_root (P : Params) {η : ℝ}
    (hη_pos : 0 < η) (hFull : charPolyFullReal P.c P.δ P.p P.r₁ P.r₂ η = 0)
    (hηr2 : η * P.r₂ ≤ Real.log 2)
    (h_case2 : 2 * P.c * η * Real.sinh (η * P.r₁) + P.δ * (Real.exp (η * P.r₁) - 1) -
      P.p * (1 - Real.exp (-P.a * P.Uₑ / 4)) * Real.exp (-η * P.r₂) ≤ 0)
    (h_case3a : -(η ^ 2) - P.c * η * Real.exp (-η * P.r₁) +
      P.δ * (Real.exp (-η * P.r₁) -
        (1 - Real.log (P.p / P.δ)) * Real.exp (η * (P.r₂ - P.r₁))) ≤ 0)
    (h_case3b : -(η ^ 2 + P.c * η * Real.exp (-η * P.r₁)) * Real.exp (-η * P.r₂) +
      (Real.sqrt (P.p * P.δ) - P.δ) ≤ 0) :
    IsWaveQuasiUpperSolution P (quasiUpperPhi P.Uₑ η) ∧
      quasiUpperPhi P.Uₑ η ∈ GammaProfile P := by
  refine ⟨?_, quasiUpperPhi_mem_gammaProfile P hη_pos⟩
  rw [isWaveQuasiUpperSolution_iff]
  refine ⟨quasiUpperPhiDD P.Uₑ η, quasiUpperPhi_hasWeakSecondDeriv P.Uₑ hη_pos.le, ?_⟩
  have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht0
  have hFull_eq : η ^ 2 - P.c * η * Real.exp (P.r₁ * η) - P.δ * Real.exp (P.r₁ * η) +
      P.p * Real.exp ((P.r₁ - P.r₂) * η) = 0 := by
    rwa [charPolyFullReal_apply] at hFull
  have h_birth_pos : 0 < quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) :=
    (quasiUpperPhi_bounds P.Uₑ_pos hη_pos.le _).1
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · by_cases ht_r1 : t < -P.r₁
    · have ht1_neg : t + P.r₁ < 0 := by linarith
      have ht2_neg : t + (P.r₁ - P.r₂) < 0 := by linarith [P.r₂_pos]
      have hexp_birth : Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.ha.le)
          h_birth_pos.le)
      have hdd : quasiUpperPhiDD P.Uₑ η t = (P.Uₑ * η ^ 2 / 2) * Real.exp (η * t) :=
        quasiUpperPhiDD_of_le ht_neg.le
      have hd : deriv (quasiUpperPhi P.Uₑ η) (t + P.r₁) =
          (P.Uₑ * η / 2) * Real.exp (η * (t + P.r₁)) := by
        rw [deriv_quasiUpperPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht1_neg.le h]
      have hval1 : quasiUpperPhi P.Uₑ η (t + P.r₁) = (P.Uₑ / 2) * Real.exp (η * (t + P.r₁)) :=
        quasiUpperPhi_of_le ht1_neg.le
      have hval2 : quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) =
          (P.Uₑ / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) :=
        quasiUpperPhi_of_le ht2_neg.le
      have hexp1 : Real.exp (η * (t + P.r₁)) = Real.exp (η * t) * Real.exp (P.r₁ * η) := by
        rw [← Real.exp_add]; ring_nf
      have hexp2 : Real.exp (η * (t + (P.r₁ - P.r₂))) =
          Real.exp (η * t) * Real.exp ((P.r₁ - P.r₂) * η) := by
        rw [← Real.exp_add]; ring_nf
      rw [nicholsonWaveEval_apply, hdd, hd, hval1]
      have hbirth : P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
          Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂))) ≤
          (P.Uₑ * P.p / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) := by
        calc P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
              Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)))
            ≤ P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) :=
              mul_le_of_le_one_right (mul_nonneg P.hp.le h_birth_pos.le) hexp_birth
          _ = (P.Uₑ * P.p / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) := by rw [hval2]; ring
      have hcomb : (P.Uₑ * η ^ 2 / 2) * Real.exp (η * t) -
          P.c * ((P.Uₑ * η / 2) * Real.exp (η * (t + P.r₁))) -
          P.δ * ((P.Uₑ / 2) * Real.exp (η * (t + P.r₁))) +
          (P.Uₑ * P.p / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) =
          (P.Uₑ / 2) * Real.exp (η * t) *
            (η ^ 2 - P.c * η * Real.exp (P.r₁ * η) - P.δ * Real.exp (P.r₁ * η) +
              P.p * Real.exp ((P.r₁ - P.r₂) * η)) := by
        rw [hexp1, hexp2]; ring
      rw [hFull_eq, mul_zero] at hcomb
      linarith [hbirth, hcomb]
    · have ht1_nn : 0 ≤ t + P.r₁ := by linarith [not_lt.mp ht_r1]
      have hle_r1 : t + P.r₁ ≤ P.r₁ := by linarith
      have hphi_ge : P.Uₑ / 2 ≤ quasiUpperPhi P.Uₑ η (t + P.r₁) := by
        have h0 : quasiUpperPhi P.Uₑ η 0 = P.Uₑ / 2 := by
          rw [quasiUpperPhi_of_le le_rfl, mul_zero, Real.exp_zero, mul_one]
        rw [← h0]; exact quasiUpperPhi_monotone P.Uₑ_pos.le hη_pos.le ht1_nn
      have hphi_delay_ge : P.Uₑ / 4 ≤ quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) := by
        have hmono := quasiUpperPhi_monotone P.Uₑ_pos.le hη_pos.le
          (by linarith [ht1_nn] : -P.r₂ ≤ t + (P.r₁ - P.r₂))
        have hneg_r2 : quasiUpperPhi P.Uₑ η (-P.r₂) = (P.Uₑ / 2) * Real.exp (-η * P.r₂) := by
          rw [quasiUpperPhi_of_le (neg_nonpos.mpr P.r₂_pos.le), mul_neg, neg_mul]
        have hexp_ge : 1 / 2 ≤ Real.exp (-η * P.r₂) := by
          have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-η * P.r₂) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_neg, Real.exp_log two_pos, ← one_div] at h1
          exact h1
        have hval_ge : P.Uₑ / 4 ≤ quasiUpperPhi P.Uₑ η (-P.r₂) := by
          rw [hneg_r2]; nlinarith [P.Uₑ_pos]
        exact hval_ge.trans hmono
      have hexp_θ : Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂))) ≤
          Real.exp (-P.a * P.Uₑ / 4) :=
        Real.exp_le_exp.mpr (by nlinarith [P.ha, hphi_delay_ge])
      have hphi_tail : quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) ≤
          (P.Uₑ / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) :=
        quasiUpperPhi_le_exp_tail P.Uₑ_pos.le η _
      have hθ_lt : Real.exp (-P.a * P.Uₑ / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [P.ha, P.Uₑ_pos])
      have hdd : quasiUpperPhiDD P.Uₑ η t = (P.Uₑ * η ^ 2 / 2) * Real.exp (η * t) :=
        quasiUpperPhiDD_of_le ht_neg.le
      have hd : deriv (quasiUpperPhi P.Uₑ η) (t + P.r₁) =
          (P.Uₑ * η / 2) * Real.exp (-η * (t + P.r₁)) :=
        deriv_quasiUpperPhi_of_nonneg P.Uₑ η ht1_nn
      have hexp1 : Real.exp (η * (t + P.r₁)) = Real.exp (η * t) * Real.exp (P.r₁ * η) := by
        rw [← Real.exp_add]; ring_nf
      have hexp2 : Real.exp (η * (t + (P.r₁ - P.r₂))) =
          Real.exp (η * t) * Real.exp ((P.r₁ - P.r₂) * η) := by
        rw [← Real.exp_add]; ring_nf
      have hdd_eq : (P.Uₑ * η ^ 2 / 2) * Real.exp (η * t) =
          (P.Uₑ * (P.c * η + P.δ) / 2) * Real.exp (η * (t + P.r₁)) -
            (P.Uₑ * P.p / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) := by
        have h1 : η ^ 2 = (P.c * η + P.δ) * Real.exp (P.r₁ * η) -
            P.p * Real.exp ((P.r₁ - P.r₂) * η) := by linarith
        calc (P.Uₑ * η ^ 2 / 2) * Real.exp (η * t)
            = (P.Uₑ * ((P.c * η + P.δ) * Real.exp (P.r₁ * η) -
                P.p * Real.exp ((P.r₁ - P.r₂) * η)) / 2) * Real.exp (η * t) := by rw [h1]
          _ = (P.Uₑ * (P.c * η + P.δ) / 2) * Real.exp (η * (t + P.r₁)) -
                (P.Uₑ * P.p / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) := by
              rw [hexp1, hexp2]; ring
      have hbirth : P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
          Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂))) ≤
          (P.Uₑ * P.p / 2) * Real.exp (-P.a * P.Uₑ / 4) *
            Real.exp (η * (t + (P.r₁ - P.r₂))) := by
        calc P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
              Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)))
            ≤ P.p * ((P.Uₑ / 2) * Real.exp (η * (t + (P.r₁ - P.r₂)))) *
                Real.exp (-P.a * P.Uₑ / 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hphi_tail P.hp.le) hexp_θ
                (Real.exp_pos _).le (by positivity [P.hp, P.Uₑ_pos])
          _ = (P.Uₑ * P.p / 2) * Real.exp (-P.a * P.Uₑ / 4) *
                Real.exp (η * (t + (P.r₁ - P.r₂))) := by ring
      have hsinh_eq : Real.exp (η * (t + P.r₁)) - Real.exp (-η * (t + P.r₁)) =
          2 * Real.sinh (η * (t + P.r₁)) := by rw [Real.sinh_eq]; ring_nf
      have hsinh_le : Real.sinh (η * (t + P.r₁)) ≤ Real.sinh (η * P.r₁) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hle_r1 hη_pos.le)
      have hexp_r1_le : Real.exp (η * (t + P.r₁)) ≤ Real.exp (η * P.r₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_r1 hη_pos.le)
      have hexp_r2_le : Real.exp (-η * P.r₂) ≤ Real.exp (η * (t + (P.r₁ - P.r₂))) :=
        Real.exp_le_exp.mpr (by nlinarith [hη_pos, ht1_nn])
      rw [nicholsonWaveEval_apply]
      have hmid : quasiUpperPhiDD P.Uₑ η t -
          P.c * deriv (quasiUpperPhi P.Uₑ η) (t + P.r₁) -
          P.δ * quasiUpperPhi P.Uₑ η (t + P.r₁) +
          P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
            Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂))) ≤
          (P.Uₑ / 2) * (2 * P.c * η * Real.sinh (η * (t + P.r₁)) +
            P.δ * (Real.exp (η * (t + P.r₁)) - 1) -
            P.p * (1 - Real.exp (-P.a * P.Uₑ / 4)) * Real.exp (η * (t + (P.r₁ - P.r₂)))) := by
        rw [hdd, hd]
        calc (P.Uₑ * η ^ 2 / 2) * Real.exp (η * t) -
              P.c * ((P.Uₑ * η / 2) * Real.exp (-η * (t + P.r₁))) -
              P.δ * quasiUpperPhi P.Uₑ η (t + P.r₁) +
              P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
                Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)))
            ≤ (P.Uₑ * (P.c * η + P.δ) / 2) * Real.exp (η * (t + P.r₁)) -
                (P.Uₑ * P.p / 2) * Real.exp (η * (t + (P.r₁ - P.r₂))) -
                P.c * ((P.Uₑ * η / 2) * Real.exp (-η * (t + P.r₁))) -
                P.δ * (P.Uₑ / 2) +
                (P.Uₑ * P.p / 2) * Real.exp (-P.a * P.Uₑ / 4) *
                  Real.exp (η * (t + (P.r₁ - P.r₂))) := by
              rw [hdd_eq]; nlinarith [P.hδ, hphi_ge, hbirth]
          _ = (P.Uₑ / 2) * (P.c * η * (Real.exp (η * (t + P.r₁)) -
                Real.exp (-η * (t + P.r₁))) + P.δ * (Real.exp (η * (t + P.r₁)) - 1) -
                P.p * (1 - Real.exp (-P.a * P.Uₑ / 4)) *
                  Real.exp (η * (t + (P.r₁ - P.r₂)))) := by ring
          _ = _ := by rw [hsinh_eq]; ring
      have hterm1 : 2 * P.c * η * Real.sinh (η * (t + P.r₁)) ≤
          2 * P.c * η * Real.sinh (η * P.r₁) :=
        mul_le_mul_of_nonneg_left hsinh_le (by positivity [P.hc, hη_pos])
      have hterm2 : P.δ * (Real.exp (η * (t + P.r₁)) - 1) ≤ P.δ * (Real.exp (η * P.r₁) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_r1_le 1) P.hδ.le
      have hterm3 : P.p * (1 - Real.exp (-P.a * P.Uₑ / 4)) * Real.exp (-η * P.r₂) ≤
          P.p * (1 - Real.exp (-P.a * P.Uₑ / 4)) * Real.exp (η * (t + (P.r₁ - P.r₂))) :=
        mul_le_mul_of_nonneg_left hexp_r2_le (mul_nonneg P.hp.le (sub_nonneg.mpr hθ_lt))
      have hrhs_le : (P.Uₑ / 2) * (2 * P.c * η * Real.sinh (η * (t + P.r₁)) +
          P.δ * (Real.exp (η * (t + P.r₁)) - 1) -
          P.p * (1 - Real.exp (-P.a * P.Uₑ / 4)) * Real.exp (η * (t + (P.r₁ - P.r₂)))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (half_pos P.Uₑ_pos).le (by linarith)
      exact hmid.trans hrhs_le
  · have ht1_pos : 0 < t + P.r₁ := by linarith [P.r₁_pos]
    have hdd : quasiUpperPhiDD P.Uₑ η t = -(P.Uₑ * η ^ 2 / 2) * Real.exp (-η * t) :=
      quasiUpperPhiDD_of_gt ht_pos
    have hd : deriv (quasiUpperPhi P.Uₑ η) (t + P.r₁) =
        (P.Uₑ * η / 2) * Real.exp (-η * (t + P.r₁)) :=
      deriv_quasiUpperPhi_of_nonneg P.Uₑ η ht1_pos.le
    have hval1 : quasiUpperPhi P.Uₑ η (t + P.r₁) =
        P.Uₑ * (1 - (1 / 2) * Real.exp (-η * (t + P.r₁))) :=
      quasiUpperPhi_of_gt ht1_pos
    have hexp1 : Real.exp (-η * (t + P.r₁)) = Real.exp (-η * t) * Real.exp (-η * P.r₁) := by
      rw [← Real.exp_add]; ring_nf
    rw [nicholsonWaveEval_apply, hdd, hd]
    by_cases ht2_pos : 0 < t + (P.r₁ - P.r₂)
    · have hval2 : quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) =
          P.Uₑ * (1 - (1 / 2) * Real.exp (-η * (t + (P.r₁ - P.r₂)))) :=
        quasiUpperPhi_of_gt ht2_pos
      set k : ℝ := Real.log (P.p / P.δ)
      set w₁ : ℝ := (1 / 2) * Real.exp (-η * (t + P.r₁))
      set w₂ : ℝ := (1 / 2) * Real.exp (-η * (t + (P.r₁ - P.r₂)))
      have hk0 : 0 ≤ k := (Real.log_pos P.h_ratio_gt).le
      have hk1 : k ≤ 1 := by
        calc k = Real.log (P.p / P.δ) := rfl
          _ ≤ Real.log (Real.exp 1) :=
              Real.log_le_log (lt_trans zero_lt_one P.h_ratio_gt) P.h_ratio_le
          _ = 1 := Real.log_exp 1
      have hw2 : 0 ≤ w₂ := by positivity
      have hineq := one_sub_w_mul_exp_le hk0 hk1 hw2
      have hk_eq : k = P.a * P.Uₑ := P.a_mul_Uₑ_eq.symm
      have hp_exp_k : P.p * Real.exp (-k) = P.δ := by
        rw [hk_eq, show -(P.a * P.Uₑ) = -P.a * P.Uₑ by ring, P.exp_neg_a_mul_Uₑ]
        have hp0 : P.p ≠ 0 := P.hp.ne'
        field_simp [hp0]
      have hbirth_sub : P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
          Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂))) -
          P.δ * quasiUpperPhi P.Uₑ η (t + P.r₁) ≤
          P.δ * P.Uₑ * (w₁ - (1 - k) * w₂) := by
        have harg : -P.a * (P.Uₑ * (1 - w₂)) = -k + k * w₂ := by rw [hk_eq]; ring
        have hrew : P.p * (P.Uₑ * (1 - w₂)) * Real.exp (-P.a * (P.Uₑ * (1 - w₂))) -
            P.δ * (P.Uₑ * (1 - w₁)) =
            P.δ * P.Uₑ * ((1 - w₂) * Real.exp (k * w₂) - (1 - w₁)) := by
          rw [harg, Real.exp_add]
          calc P.p * (P.Uₑ * (1 - w₂)) * (Real.exp (-k) * Real.exp (k * w₂)) -
                P.δ * (P.Uₑ * (1 - w₁))
              = (P.p * Real.exp (-k)) * P.Uₑ * ((1 - w₂) * Real.exp (k * w₂)) -
                  P.δ * P.Uₑ * (1 - w₁) := by ring
            _ = P.δ * P.Uₑ * ((1 - w₂) * Real.exp (k * w₂) - (1 - w₁)) := by
                rw [hp_exp_k]; ring
        rw [hval2, hval1]
        change P.p * (P.Uₑ * (1 - w₂)) * Real.exp (-P.a * (P.Uₑ * (1 - w₂))) -
            P.δ * (P.Uₑ * (1 - w₁)) ≤ P.δ * P.Uₑ * (w₁ - (1 - k) * w₂)
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg P.hδ.le P.Uₑ_pos.le)
      have hw1_eq : w₁ = (1 / 2) * Real.exp (-η * t) * Real.exp (-η * P.r₁) := by
        dsimp [w₁]; rw [hexp1]; ring
      have hw2_eq : w₂ = (1 / 2) * Real.exp (-η * t) * Real.exp (η * (P.r₂ - P.r₁)) := by
        dsimp [w₂]
        have he2 : Real.exp (-η * (t + (P.r₁ - P.r₂))) =
            Real.exp (-η * t) * Real.exp (η * (P.r₂ - P.r₁)) := by
          rw [← Real.exp_add]; ring_nf
        rw [he2]; ring
      have hcomb : -(P.Uₑ * η ^ 2 / 2) * Real.exp (-η * t) -
          P.c * ((P.Uₑ * η / 2) * Real.exp (-η * (t + P.r₁))) +
          P.δ * P.Uₑ * (w₁ - (1 - k) * w₂) =
          (P.Uₑ / 2) * Real.exp (-η * t) *
            (-(η ^ 2) - P.c * η * Real.exp (-η * P.r₁) +
              P.δ * (Real.exp (-η * P.r₁) -
                (1 - Real.log (P.p / P.δ)) * Real.exp (η * (P.r₂ - P.r₁)))) := by
        rw [hexp1, hw1_eq, hw2_eq]; dsimp [k]; ring
      have hprod_le : (P.Uₑ / 2) * Real.exp (-η * t) *
          (-(η ^ 2) - P.c * η * Real.exp (-η * P.r₁) +
            P.δ * (Real.exp (-η * P.r₁) -
              (1 - Real.log (P.p / P.δ)) * Real.exp (η * (P.r₂ - P.r₁)))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity [P.Uₑ_pos]) h_case3a
      linarith [hbirth_sub, hcomb, hprod_le]
    · have ht2_le : t + (P.r₁ - P.r₂) ≤ 0 := not_lt.mp ht2_pos
      have hphi1_ge : P.Uₑ / 2 ≤ quasiUpperPhi P.Uₑ η (t + P.r₁) := by
        have h0 : quasiUpperPhi P.Uₑ η 0 = P.Uₑ / 2 := by
          rw [quasiUpperPhi_of_le le_rfl, mul_zero, Real.exp_zero, mul_one]
        rw [← h0]; exact quasiUpperPhi_monotone P.Uₑ_pos.le hη_pos.le ht1_pos.le
      have hphi2_le : quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) ≤ P.Uₑ / 2 := by
        have h0 : quasiUpperPhi P.Uₑ η 0 = P.Uₑ / 2 := by
          rw [quasiUpperPhi_of_le le_rfl, mul_zero, Real.exp_zero, mul_one]
        rw [← h0]; exact quasiUpperPhi_monotone P.Uₑ_pos.le hη_pos.le ht2_le
      have hbirth_mem : quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) ∈ Icc 0 (1 / P.a) :=
        ⟨h_birth_pos.le, (quasiUpperPhi_bounds P.Uₑ_pos hη_pos.le _).2.le.trans P.Uₑ_le_inv_a⟩
      have hhalf_mem : P.Uₑ / 2 ∈ Icc 0 (1 / P.a) :=
        ⟨(half_pos P.Uₑ_pos).le, (by linarith [P.Uₑ_pos] : P.Uₑ / 2 ≤ P.Uₑ).trans P.Uₑ_le_inv_a⟩
      have hbirth_le : P.p * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂)) *
          Real.exp (-P.a * quasiUpperPhi P.Uₑ η (t + (P.r₁ - P.r₂))) ≤
          (P.Uₑ / 2) * Real.sqrt (P.p * P.δ) := by
        have hm := birth_monotoneOn P.p P.a P.hp.le P.ha hbirth_mem hhalf_mem hphi2_le
        exact hm.trans_eq (birth_at_half_Ue P)
      have hexp_t_ge : Real.exp (-η * P.r₂) ≤ Real.exp (-η * t) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (by linarith [P.r₁_pos]) (neg_nonpos.mpr hη_pos.le))
      have hc_nn : 0 ≤ η ^ 2 + P.c * η * Real.exp (-η * P.r₁) := by positivity [P.hc, hη_pos]
      have hderiv_term : -(η ^ 2 + P.c * η * Real.exp (-η * P.r₁)) * Real.exp (-η * t) ≤
          -(η ^ 2 + P.c * η * Real.exp (-η * P.r₁)) * Real.exp (-η * P.r₂) := by
        have h1 := neg_le_neg (mul_le_mul_of_nonneg_left hexp_t_ge hc_nn)
        linarith only [h1]
      have hsum_le : -(η ^ 2 + P.c * η * Real.exp (-η * P.r₁)) * Real.exp (-η * t) +
          (Real.sqrt (P.p * P.δ) - P.δ) ≤ 0 := by linarith only [hderiv_term, h_case3b]
      have hprod_le : (P.Uₑ / 2) *
          (-(η ^ 2 + P.c * η * Real.exp (-η * P.r₁)) * Real.exp (-η * t) +
            (Real.sqrt (P.p * P.δ) - P.δ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (half_pos P.Uₑ_pos).le hsum_le
      have hcomb : -(P.Uₑ * η ^ 2 / 2) * Real.exp (-η * t) -
          P.c * ((P.Uₑ * η / 2) * Real.exp (-η * (t + P.r₁))) -
          P.δ * (P.Uₑ / 2) + (P.Uₑ / 2) * Real.sqrt (P.p * P.δ) =
          (P.Uₑ / 2) * (-(η ^ 2 + P.c * η * Real.exp (-η * P.r₁)) * Real.exp (-η * t) +
            (Real.sqrt (P.p * P.δ) - P.δ)) := by
        rw [hexp1]; ring
      have hδ_phi1 : P.δ * (P.Uₑ / 2) ≤ P.δ * quasiUpperPhi P.Uₑ η (t + P.r₁) :=
        mul_le_mul_of_nonneg_left hphi1_ge P.hδ.le
      linarith only [hδ_phi1, hbirth_le, hcomb, hprod_le]

/-- Generalized quasi-upper solution with full delayed characteristic root `etaNu1`: for
`c > 2√(p - δ)` (`1 < p / δ ≤ exp 1`, `a > 0`), there is `R₀ > 0` such that for all
`τ₁, τ₂ > 0` with `c * τ₁ < R₀` and `c * τ₂ < R₀`, `quasiUpperPhi P.Uₑ (etaNu1 ...)` is a
`GammaProfile` quasi-upper solution. -/
theorem quasiUpperPhi_isWaveQuasiUpper_of_etaNu1 (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ)
    (ha : 0 < a) (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1)
    (hc : 2 * Real.sqrt (p - δ) < c) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂),
      c * τ₁ < R₀ → c * τ₂ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      let η := etaNu1 P.c P.δ P.p P.r₁ P.r₂
      IsWaveQuasiUpperSolution P (quasiUpperPhi P.Uₑ η) ∧
        quasiUpperPhi P.Uₑ η ∈ GammaProfile P := by
  have hδp : δ < p := (one_lt_div hδ).mp hgt
  obtain ⟨⟨R₁, hR₁_pos, hex⟩, htend⟩ := etaNu1_exists_and_tendsto hδ hδp hc
  set ν₁ : ℝ := nu1Zero c δ p
  set k : ℝ := Real.log (p / δ)
  have hk_pos : 0 < k := Real.log_pos hgt
  set θ : ℝ := Real.exp (-k / 4)
  have hθ_lt : θ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hν₁_pos : 0 < ν₁ := nu1Zero_pos hδp hc
  have hcν₁ : p - δ < c * ν₁ := p_sub_δ_lt_c_mul_nu1Zero hδp hc
  have hk_lt : δ * k < p - δ := by
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hp hδ) hgt.ne'
    have h1 := mul_lt_mul_of_pos_left hlog hδ
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hδ.ne'] at h1
    exact h1
  have hsqrt_lt : Real.sqrt (p * δ) < p := by
    have h1 : p * δ < p ^ 2 := by nlinarith [hp, hδp]
    calc Real.sqrt (p * δ) < Real.sqrt (p ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
      _ = p := Real.sqrt_sq hp.le
  have hL0 : ν₁ * 0 < Real.log 2 := by rw [mul_zero]; exact Real.log_pos one_lt_two
  have hL2 : 2 * c * ν₁ * Real.sinh (ν₁ * 0) + δ * (Real.exp (ν₁ * 0) - 1) -
      p * (1 - θ) * Real.exp (-ν₁ * 0) < 0 := by
    simp only [mul_zero, Real.sinh_zero, Real.exp_zero, sub_self, mul_one, add_zero, zero_sub]
    nlinarith [hp, hθ_lt]
  have hL3a : -(ν₁ ^ 2) - c * ν₁ * Real.exp (-ν₁ * 0) +
      δ * (Real.exp (-ν₁ * 0) - (1 - k) * Real.exp (ν₁ * (0 - 0))) < 0 := by
    simp only [mul_zero, Real.exp_zero, mul_one, sub_zero]
    nlinarith [sq_pos_of_pos hν₁_pos, hcν₁, hk_lt]
  have hL3b : -(ν₁ ^ 2 + c * ν₁ * Real.exp (-ν₁ * 0)) * Real.exp (-ν₁ * 0) +
      (Real.sqrt (p * δ) - δ) < 0 := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    nlinarith [sq_pos_of_pos hν₁_pos, hcν₁, hsqrt_lt]
  have hfst : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hsnd : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.continuousAt.tendsto
  have ht0 : Tendsto (fun q : ℝ × ℝ ↦ etaNu1 c δ p q.1 q.2 * q.2)
      (𝓝 (0, 0)) (𝓝 (ν₁ * 0)) := htend.mul hsnd
  have ht2 : Tendsto (fun q : ℝ × ℝ ↦
      2 * c * etaNu1 c δ p q.1 q.2 * Real.sinh (etaNu1 c δ p q.1 q.2 * q.1) +
        δ * (Real.exp (etaNu1 c δ p q.1 q.2 * q.1) - 1) -
        p * (1 - θ) * Real.exp (-etaNu1 c δ p q.1 q.2 * q.2)) (𝓝 (0, 0))
      (𝓝 (2 * c * ν₁ * Real.sinh (ν₁ * 0) + δ * (Real.exp (ν₁ * 0) - 1) -
        p * (1 - θ) * Real.exp (-ν₁ * 0))) := by
    have h1 := ((tendsto_const_nhds (x := 2 * c)).mul htend).mul
      (Real.continuous_sinh.continuousAt.tendsto.comp (htend.mul hfst))
    have h2 := (tendsto_const_nhds (x := δ)).mul
      ((Real.continuous_exp.continuousAt.tendsto.comp (htend.mul hfst)).sub
        (tendsto_const_nhds (x := (1 : ℝ))))
    have h3 := (tendsto_const_nhds (x := p * (1 - θ))).mul
      (Real.continuous_exp.continuousAt.tendsto.comp ((htend.neg).mul hsnd))
    exact (h1.add h2).sub h3
  have ht3a : Tendsto (fun q : ℝ × ℝ ↦
      -(etaNu1 c δ p q.1 q.2 ^ 2) -
        c * etaNu1 c δ p q.1 q.2 * Real.exp (-etaNu1 c δ p q.1 q.2 * q.1) +
        δ * (Real.exp (-etaNu1 c δ p q.1 q.2 * q.1) -
          (1 - k) * Real.exp (etaNu1 c δ p q.1 q.2 * (q.2 - q.1)))) (𝓝 (0, 0))
      (𝓝 (-(ν₁ ^ 2) - c * ν₁ * Real.exp (-ν₁ * 0) +
        δ * (Real.exp (-ν₁ * 0) - (1 - k) * Real.exp (ν₁ * (0 - 0))))) := by
    have he1 := Real.continuous_exp.continuousAt.tendsto.comp ((htend.neg).mul hfst)
    have he2 := Real.continuous_exp.continuousAt.tendsto.comp (htend.mul (hsnd.sub hfst))
    have h1 := (htend.pow 2).neg.sub (((tendsto_const_nhds (x := c)).mul htend).mul he1)
    have h2 := (tendsto_const_nhds (x := δ)).mul
      (he1.sub ((tendsto_const_nhds (x := 1 - k)).mul he2))
    exact h1.add h2
  have ht3b : Tendsto (fun q : ℝ × ℝ ↦
      -(etaNu1 c δ p q.1 q.2 ^ 2 +
        c * etaNu1 c δ p q.1 q.2 * Real.exp (-etaNu1 c δ p q.1 q.2 * q.1)) *
        Real.exp (-etaNu1 c δ p q.1 q.2 * q.2) + (Real.sqrt (p * δ) - δ)) (𝓝 (0, 0))
      (𝓝 (-(ν₁ ^ 2 + c * ν₁ * Real.exp (-ν₁ * 0)) * Real.exp (-ν₁ * 0) +
        (Real.sqrt (p * δ) - δ))) := by
    have he1 := Real.continuous_exp.continuousAt.tendsto.comp ((htend.neg).mul hfst)
    have he2 := Real.continuous_exp.continuousAt.tendsto.comp ((htend.neg).mul hsnd)
    have h1 := (htend.pow 2).add (((tendsto_const_nhds (x := c)).mul htend).mul he1)
    exact (h1.neg.mul he2).add (tendsto_const_nhds (x := Real.sqrt (p * δ) - δ))
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      etaNu1 c δ p q.1 q.2 * q.2 ≤ Real.log 2 ∧
      2 * c * etaNu1 c δ p q.1 q.2 * Real.sinh (etaNu1 c δ p q.1 q.2 * q.1) +
        δ * (Real.exp (etaNu1 c δ p q.1 q.2 * q.1) - 1) -
        p * (1 - θ) * Real.exp (-etaNu1 c δ p q.1 q.2 * q.2) ≤ 0 ∧
      -(etaNu1 c δ p q.1 q.2 ^ 2) -
        c * etaNu1 c δ p q.1 q.2 * Real.exp (-etaNu1 c δ p q.1 q.2 * q.1) +
        δ * (Real.exp (-etaNu1 c δ p q.1 q.2 * q.1) -
          (1 - k) * Real.exp (etaNu1 c δ p q.1 q.2 * (q.2 - q.1))) ≤ 0 ∧
      -(etaNu1 c δ p q.1 q.2 ^ 2 +
        c * etaNu1 c δ p q.1 q.2 * Real.exp (-etaNu1 c δ p q.1 q.2 * q.1)) *
        Real.exp (-etaNu1 c δ p q.1 q.2 * q.2) + (Real.sqrt (p * δ) - δ) ≤ 0 := by
    have h0 := ht0.eventually (Iio_mem_nhds hL0)
    have h2 := ht2.eventually (Iio_mem_nhds hL2)
    have h3a := ht3a.eventually (Iio_mem_nhds hL3a)
    have h3b := ht3b.eventually (Iio_mem_nhds hL3b)
    filter_upwards [h0, h2, h3a, h3b] with q hq0 hq2 hq3a hq3b
    exact ⟨hq0.le, hq2.le, hq3a.le, hq3b.le⟩
  rcases Metric.mem_nhds_iff.mp hev with ⟨R₂, hR₂_pos, hR₂_ball⟩
  refine ⟨min R₁ R₂, lt_min hR₁_pos hR₂_pos, fun τ₁ τ₂ hτ₁ hτ₂ hr₁_lt hr₂_lt ↦ ?_⟩
  intro P η
  have hr₁_Ico : P.r₁ ∈ Ico 0 R₁ :=
    ⟨P.r₁_pos.le, lt_of_lt_of_le (by simpa [Params.r₁_def] using hr₁_lt) (min_le_left _ _)⟩
  have hr₂_Ico : P.r₂ ∈ Ico 0 R₁ :=
    ⟨P.r₂_pos.le, lt_of_lt_of_le (by simpa [Params.r₂_def] using hr₂_lt) (min_le_left _ _)⟩
  rcases hex P.r₁ hr₁_Ico P.r₂ hr₂_Ico with ⟨hη_pos, hFull⟩
  have hdist : dist (P.r₁, P.r₂) (0, 0) < R₂ := by
    simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos P.r₁_pos, abs_of_pos P.r₂_pos]
    exact max_lt
      (lt_of_lt_of_le (by simpa [Params.r₁_def] using hr₁_lt) (min_le_right _ _))
      (lt_of_lt_of_le (by simpa [Params.r₂_def] using hr₂_lt) (min_le_right _ _))
  rcases hR₂_ball hdist with ⟨hq0, hq2, hq3a, hq3b⟩
  have hθ_eq : Real.exp (-P.a * P.Uₑ / 4) = θ := by
    have heq : -P.a * P.Uₑ / 4 = -k / 4 := by
      have haU : P.a * P.Uₑ = k := P.a_mul_Uₑ_eq
      linarith
    rw [heq]
  rw [← hθ_eq] at hq2
  exact quasiUpperPhi_isWaveQuasiUpper_of_etaNu1_root P hη_pos hFull hq0 hq2 hq3a hq3b

/-! ## Section 4: Claim 7 Refutation Theorems and Non-Vacuity -/

/-- Repaired-`C¹` refutation of Claim 7: for `c > 2√δ` (`1 < p / δ ≤ exp 1`, `a > 0`), there is
`R₀ > 0` such that for all `τ₁, τ₂ > 0` with `c * τ₁ < R₀`, letting `η₁ := eta1Pos P.c P.δ P.r₁`,
`η₁` is a positive real root of `(CE)` and `underlinePhiCorr P η₁ T` fails to be a quasi-lower
solution for all sufficiently large `T`. -/
theorem claim_7_disproof_repaired (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a)
    (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1) (hc : 2 * Real.sqrt δ < c) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), c * τ₁ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      let η₁ := eta1Pos P.c P.δ P.r₁
      charPolyCEReal P.c P.δ P.r₁ η₁ = 0 ∧ 0 < η₁ ∧
        (∃ T₀ > 0, ∀ T ≥ T₀, ¬ IsWaveQuasiLowerSolution P (underlinePhiCorr P η₁ T)) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hδp : δ < p := (one_lt_div hδ).mp hgt
  obtain ⟨R₁, hR₁_pos, _, _, _, _, hroots⟩ := ce_strip_roots c δ hc_pos hδ
  have hc_div : 0 < c / (p - δ) := div_pos hc_pos (sub_pos.mpr hδp)
  refine ⟨min R₁ (c / (p - δ)), lt_min hR₁_pos hc_div, fun τ₁ τ₂ hτ₁ hτ₂ hr₁_lt ↦ ?_⟩
  intro P η₁
  have hr₁_Ico : P.r₁ ∈ Ico 0 R₁ :=
    ⟨P.r₁_pos.le, lt_of_lt_of_le (by simpa [Params.r₁_def] using hr₁_lt) (min_le_left _ _)⟩
  have hrc : P.r₁ < P.c / (P.p - P.δ) :=
    lt_of_lt_of_le (by simpa [Params.r₁_def] using hr₁_lt) (min_le_right _ _)
  have hr := hroots P.r₁ hr₁_Ico
  have hη₁_root : charPolyCEReal P.c P.δ P.r₁ η₁ = 0 := hr.2.2.2.2.2.1
  have hη₁_pos : 0 < η₁ := by
    have hqp := quadRootPlus_pos (c := P.c) P.hδ
    linarith [hr.2.2.2.2.2.2.1]
  exact ⟨hη₁_root, hη₁_pos, claim_7_repaired_not_quasiLower_eventually P hc hrc hη₁_pos⟩

/-- Refutation of the literal Claim 7 (`underlinePhiLit` and `underlinePhiLitScaled`) for any
`P : Params` and any nonzero `η₁ : ℝ`, for all `T : ℝ`. -/
theorem claim_7_disproof_literal_of_ne_zero (P : Params) {η₁ : ℝ} (hη : η₁ ≠ 0) (T : ℝ) :
    ¬ IsWaveQuasiUpperSolution P (underlinePhiLit η₁ T) ∧
      ¬ IsWaveQuasiUpperSolution P (underlinePhiLitScaled P η₁ T) :=
  ⟨claim_7_literal_not_quasiUpper P hη T, claim_7_literalScaled_not_quasiUpper P η₁ T⟩

/-- Refutation of the literal Claim 7 (`underlinePhiLit` and `underlinePhiLitScaled`) for any
`P : Params` and any root `η₁` of `(CE)` (which is automatically nonzero since `δ > 0`). -/
theorem claim_7_disproof_literal_of_root (P : Params) {η₁ : ℝ}
    (hCE : charPolyCEReal P.c P.δ P.r₁ η₁ = 0) (T : ℝ) :
    ¬ IsWaveQuasiUpperSolution P (underlinePhiLit η₁ T) ∧
      ¬ IsWaveQuasiUpperSolution P (underlinePhiLitScaled P η₁ T) := by
  have hη : η₁ ≠ 0 := by
    intro h0
    rw [h0, charPolyCEReal_apply] at hCE
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, zero_sub] at hCE
    linarith [P.hδ]
  exact claim_7_disproof_literal_of_ne_zero P hη T

/-- Refutation of the literal Claim 7 (`underlinePhiLit` and `underlinePhiLitScaled`) along
`η₁ := eta1Pos P.c P.δ P.r₁` whenever `η₁ ≠ 0` (which holds for all small `P.r₁` and for
`sampleParams`). Note that for arbitrarily large `P.r₁` the local `sInf` defining `eta1Pos`
can degenerate to `sInf ∅ = 0`; `claim_7_disproof_literalScaled` holds unconditionally for all
`P : Params` and `T : ℝ`, and `claim_7_disproof_literal_small_delay` covers all small delays.
-/
theorem claim_7_disproof_literal (P : Params) (hη : eta1Pos P.c P.δ P.r₁ ≠ 0) (T : ℝ) :
    ¬ IsWaveQuasiUpperSolution P (underlinePhiLit (eta1Pos P.c P.δ P.r₁) T) ∧
      ¬ IsWaveQuasiUpperSolution P (underlinePhiLitScaled P (eta1Pos P.c P.δ P.r₁) T) :=
  claim_7_disproof_literal_of_ne_zero P hη T

/-- Unconditional refutation of the `Uₑ`-scaled literal Claim 7 for every `P : Params` and
every `T : ℝ`. -/
theorem claim_7_disproof_literalScaled (P : Params) (T : ℝ) :
    ¬ IsWaveQuasiUpperSolution P (underlinePhiLitScaled P (eta1Pos P.c P.δ P.r₁) T) :=
  claim_7_literalScaled_not_quasiUpper P (eta1Pos P.c P.δ P.r₁) T

/-- Small-delay refutation of the literal Claim 7 (`underlinePhiLit` and
`underlinePhiLitScaled`) matching the hypotheses of `main.tex:353`: for `c > 2√δ` and small
`r₁ = c * τ₁ > 0`, `η₁ := eta1Pos P.c P.δ P.r₁` is a positive root of `(CE)` and both
literal constructions fail to be quasi-upper solutions for every `T : ℝ`. -/
theorem claim_7_disproof_literal_small_delay (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ)
    (ha : 0 < a) (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1) (hc : 2 * Real.sqrt δ < c) :
    ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), c * τ₁ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      let η₁ := eta1Pos P.c P.δ P.r₁
      charPolyCEReal P.c P.δ P.r₁ η₁ = 0 ∧ 0 < η₁ ∧
        ∀ T : ℝ, ¬ IsWaveQuasiUpperSolution P (underlinePhiLit η₁ T) ∧
          ¬ IsWaveQuasiUpperSolution P (underlinePhiLitScaled P η₁ T) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
  obtain ⟨R₁, hR₁_pos, _, _, _, _, hroots⟩ := ce_strip_roots c δ hc_pos hδ
  refine ⟨R₁, hR₁_pos, fun τ₁ τ₂ hτ₁ hτ₂ hr₁_lt ↦ ?_⟩
  intro P η₁
  have hr₁_Ico : P.r₁ ∈ Ico 0 R₁ :=
    ⟨P.r₁_pos.le, by simpa [Params.r₁_def] using hr₁_lt⟩
  have hr := hroots P.r₁ hr₁_Ico
  have hη₁_root : charPolyCEReal P.c P.δ P.r₁ η₁ = 0 := hr.2.2.2.2.2.1
  have hη₁_pos : 0 < η₁ := by
    have hqp := quadRootPlus_pos (c := P.c) P.hδ
    linarith [hr.2.2.2.2.2.2.1]
  exact ⟨hη₁_root, hη₁_pos, fun T ↦ claim_7_disproof_literal_of_ne_zero P hη₁_pos.ne' T⟩

private theorem sampleParams_r1_eq : sampleParams.r₁ = 1 / 100 := by
  rw [Params.r₁_def]
  change (3 : ℝ) * (1 / 300) = 1 / 100
  norm_num

private theorem sampleParams_eta1Pos_spec :
    charPolyCEReal sampleParams.c sampleParams.δ sampleParams.r₁
      (eta1Pos sampleParams.c sampleParams.δ sampleParams.r₁) = 0 ∧
      3 ≤ eta1Pos sampleParams.c sampleParams.δ sampleParams.r₁ := by
  have hc_eq : sampleParams.c = 3 := rfl
  have hδ_eq : sampleParams.δ = 1 := rfl
  have hr₁_eq : sampleParams.r₁ = 1 / 100 := sampleParams_r1_eq
  rw [hc_eq, hδ_eq, hr₁_eq]
  set lam1 : ℝ := quadRootMinus 3 1
  set lam2 : ℝ := quadRootPlus 3 1
  set ρ : ℝ := min (lam2 / 4) (Real.sqrt (3 ^ 2 + 4 * 1) / 8)
  have hρ_eq : ρ = Real.sqrt 13 / 8 := by
    have hnum : (3 : ℝ) ^ 2 + 4 * 1 = 13 := by norm_num
    have hlam2 : lam2 / 4 = (3 + Real.sqrt 13) / 8 := by
      dsimp [lam2]; rw [quadRootPlus_def, hnum]; ring
    dsimp [ρ]; rw [hlam2, hnum]
    exact min_eq_right (by linarith [Real.sqrt_nonneg 13])
  have hsqrt_lo : (36 / 10 : ℝ) < Real.sqrt 13 := by
    have h1 : ((36 / 10 : ℝ) ^ 2) < 13 := by norm_num
    calc (36 / 10 : ℝ) = Real.sqrt ((36 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 13 := Real.sqrt_lt_sqrt (by norm_num) h1
  have hsqrt_hi : Real.sqrt 13 < 4 := by
    have h1 : (13 : ℝ) < 4 ^ 2 := by norm_num
    calc Real.sqrt 13 < Real.sqrt ((4 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hL_pos : 0 < lam2 - ρ := by
    dsimp [lam2]; rw [quadRootPlus_def, hρ_eq, show (3 : ℝ) ^ 2 + 4 * 1 = 13 by norm_num]
    linarith [Real.sqrt_nonneg 13]
  have hL_lt_three : lam2 - ρ < 3 := by
    dsimp [lam2]; rw [quadRootPlus_def, hρ_eq, show (3 : ℝ) ^ 2 + 4 * 1 = 13 by norm_num]
    linarith
  have h_neg_on : ∀ x ∈ Icc (lam2 - ρ) 3, charPolyCEReal 3 1 (1 / 100) x < 0 := fun x hx ↦ by
    have hx0 : 0 ≤ x := le_trans hL_pos.le hx.1
    have hx3 : x ≤ 3 := hx.2
    have hexp : 1 ≤ Real.exp ((1 / 100) * x) := Real.one_le_exp (by positivity)
    have hlin : x ^ 2 - 3 * x - 1 ≤ -1 := by nlinarith
    rw [charPolyCEReal_apply]
    nlinarith
  have hR_gt_three : 3 < lam2 + ρ := by
    dsimp [lam2]; rw [quadRootPlus_def, hρ_eq, show (3 : ℝ) ^ 2 + 4 * 1 = 13 by norm_num]
    linarith
  have hR_lt_four : lam2 + ρ < 4 := by
    dsimp [lam2]; rw [quadRootPlus_def, hρ_eq, show (3 : ℝ) ^ 2 + 4 * 1 = 13 by norm_num]
    linarith
  have hR_pos : 0 < lam2 + ρ := by linarith
  have hR_quad : (lam2 + ρ) ^ 2 - 3 * (lam2 + ρ) - 1 = 117 / 64 := by
    have hfac := quad_factorization_real (c := (3 : ℝ)) (d := (1 : ℝ)) (by norm_num) (lam2 + ρ)
    have hdiff1 : lam2 + ρ - lam1 = 9 * Real.sqrt 13 / 8 := by
      dsimp [lam1, lam2]
      rw [quadRootMinus_def, quadRootPlus_def, hρ_eq, show (3 : ℝ) ^ 2 + 4 * 1 = 13 by norm_num]
      ring
    have hdiff2 : lam2 + ρ - lam2 = Real.sqrt 13 / 8 := by rw [hρ_eq]; ring
    have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hexp_R : Real.exp ((1 / 100) * (lam2 + ρ)) ≤ 25 / 24 := by
    have hu0 : 0 ≤ (1 / 100 : ℝ) * (lam2 + ρ) := by positivity
    have hu1 : (1 / 100 : ℝ) * (lam2 + ρ) < 1 := by linarith
    have hbd := Real.exp_bound_div_one_sub_of_interval hu0 hu1
    have hdiv : (1 : ℝ) / (1 - (1 / 100 : ℝ) * (lam2 + ρ)) ≤ 25 / 24 :=
      (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    exact hbd.trans hdiv
  have hR_val : 0 < charPolyCEReal 3 1 (1 / 100) (lam2 + ρ) := by
    rw [charPolyCEReal_apply]
    have h3x : 0 ≤ 3 * (lam2 + ρ) + 1 := by linarith
    have h3x_lt : 3 * (lam2 + ρ) + 1 < 13 := by linarith
    have hprod : (3 * (lam2 + ρ) + 1) * (Real.exp ((1 / 100) * (lam2 + ρ)) - 1) ≤ 13 * (1 / 24) :=
      mul_le_mul h3x_lt.le (by linarith) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
        (by norm_num)
    nlinarith
  have hroot_ex : ∃ x ∈ Icc 3 (lam2 + ρ), charPolyCEReal 3 1 (1 / 100) x = 0 :=
    intermediate_value_Icc hR_gt_three.le (by rw [charPolyCEReal_def]; fun_prop)
      ⟨(h_neg_on 3 ⟨hL_lt_three.le, le_rfl⟩).le, hR_val.le⟩
  set S : Set ℝ := {x ∈ Icc (lam2 - ρ) (lam2 + ρ) | charPolyCEReal 3 1 (1 / 100) x = 0}
  have hS_ne : S.Nonempty := by
    rcases hroot_ex with ⟨x, hx, hx0⟩
    exact ⟨x, ⟨hL_lt_three.le.trans hx.1, hx.2⟩, hx0⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (by rw [charPolyCEReal_def]; fun_prop) continuous_const)
  have hmem : eta1Pos 3 1 (1 / 100) ∈ S := by
    rw [eta1Pos_def]
    exact hS_closed.csInf_mem hS_ne (bddBelow_Icc.mono (sep_subset _ _))
  have hge3 : 3 ≤ eta1Pos 3 1 (1 / 100) := by
    rw [eta1Pos_def]
    refine le_csInf hS_ne fun x hx ↦ ?_
    by_contra hlt
    push Not at hlt
    exact (h_neg_on x ⟨hx.1.1, hlt.le⟩).ne hx.2
  exact ⟨hmem.2, hge3⟩

/-- Concrete `sampleParams` refutation of the `C¹`-repaired Claim 7 for EVERY `T > 0`,
showing `eta1Pos sampleParams.c sampleParams.δ sampleParams.r₁` solves `(CE)`, satisfies
`3 ≤ η₁`, and fails to yield a quasi-lower solution for all `T > 0`. -/
theorem claim_7_disproof_sampleParams_all_T :
    let η₁ := eta1Pos sampleParams.c sampleParams.δ sampleParams.r₁
    charPolyCEReal sampleParams.c sampleParams.δ sampleParams.r₁ η₁ = 0 ∧ 3 ≤ η₁ ∧
      ∀ T : ℝ, 0 < T →
        ¬ IsWaveQuasiLowerSolution sampleParams (underlinePhiCorr sampleParams η₁ T) :=
  ⟨sampleParams_eta1Pos_spec.1, sampleParams_eta1Pos_spec.2, fun _ hT ↦
    claim_7_sampleParams_not_quasiLower_forall_pos sampleParams_eta1Pos_spec.2 hT⟩

/-- Non-vacuity witness for Claim 6, generalized `etaNu1`, and Claim 7 standing hypotheses
inhabited by `sampleParams` together with the positive `(CE)` root
`eta1Pos sampleParams.c sampleParams.δ sampleParams.r₁`. -/
theorem claim_7_standing_nonvacuity :
    0 < sampleParams.p ∧ 0 < sampleParams.δ ∧ 0 < sampleParams.a ∧
      1 < sampleParams.p / sampleParams.δ ∧ sampleParams.p / sampleParams.δ ≤ Real.exp 1 ∧
      2 * Real.sqrt sampleParams.δ < sampleParams.c ∧
      2 * Real.sqrt sampleParams.p < sampleParams.c ∧
      2 * Real.sqrt (sampleParams.p - sampleParams.δ) < sampleParams.c ∧
      sampleParams.r₁ < sampleParams.c / (sampleParams.p - sampleParams.δ) ∧
      0 < eta1Pos sampleParams.c sampleParams.δ sampleParams.r₁ ∧
      charPolyCEReal sampleParams.c sampleParams.δ sampleParams.r₁
        (eta1Pos sampleParams.c sampleParams.δ sampleParams.r₁) = 0 := by
  have h2δ : 2 * Real.sqrt sampleParams.δ < sampleParams.c := by
    change 2 * Real.sqrt 1 < (3 : ℝ)
    norm_num
  have h2p : 2 * Real.sqrt sampleParams.p < sampleParams.c := by
    change 2 * Real.sqrt 2 < (3 : ℝ)
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2pd : 2 * Real.sqrt (sampleParams.p - sampleParams.δ) < sampleParams.c := by
    change 2 * Real.sqrt (2 - 1) < (3 : ℝ)
    norm_num
  have hr₁ : sampleParams.r₁ < sampleParams.c / (sampleParams.p - sampleParams.δ) := by
    rw [sampleParams_r1_eq]
    change (1 / 100 : ℝ) < 3 / (2 - 1)
    norm_num
  exact ⟨sampleParams.hp, sampleParams.hδ, sampleParams.ha, sampleParams.h_ratio_gt,
    sampleParams.h_ratio_le, h2δ, h2p, h2pd, hr₁,
    by linarith [sampleParams_eta1Pos_spec.2], sampleParams_eta1Pos_spec.1⟩

end

end Papers.arxiv_2304_04847
