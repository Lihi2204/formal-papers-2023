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
public import Papers.arxiv_2304_04847.QuasiUpperAndClaim7
public import Papers.arxiv_2304_04847.MonotoneIteration

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence of Traveling Waves and PDE Verification (`Corollary 3.11`)

Constructs a valid $C^1$ monotone exponential quasi-lower solution `altQuasiLower` replacing the
refuted cubic-bridge construction of Claim 7, pairs it with the `etaNu1` quasi-upper solution
`quasiUpperPhi P.Uₑ (etaNu1 ...)` via `theorem_3_5_quasi`, proves **Corollary 3.11** (for
`c > 2√p` as well as the sharper threshold `c > 2√(p - δ)`) for sufficiently small delays
`τ₁, τ₂ > 0`, and verifies that `u(t, x) = φ(x + c * t)` solves the original delayed-diffusion
Nicholson blowflies PDE Eq. `(NDE1)` (`arXiv:2304.04847`).

## Main declarations

- `altQuasiLower`, `altQuasiLowerDD`: valid $C^1$ monotone quasi-lower profile and weak second
  derivative.
- `altQuasiLower_contDiff_one`, `altQuasiLower_hasWeakSecondDeriv`, `altQuasiLower_monotone`,
  `altQuasiLower_pos`, `altQuasiLower_le_quasiUpperPhi`: regularity, monotonicity, positivity, and
  pointwise ordering below `quasiUpperPhi`.
- `altQuasiLower_isWaveQuasiLower_of_etaNu1`: existence of `ε > 0` and delay threshold `R₀ > 0`
  making `altQuasiLower` a valid quasi-lower solution below `quasiUpperPhi` for `c > 2√(p - δ)`.
- `SolvesNDE1`, `isTravelingWave_solvesNDE1`: PDE `(NDE1)` solution predicate and verification
  for `u(t, x) = φ(x + P.c * t)`.
- `travelingWave_existence_above_threshold`, `corollary_3_11`: existence of a strictly positive
  monotone `BC²` traveling wave solving `(Wave1)` and `(NDE1)` for small delays `τ₁, τ₂ > 0`.

## Source correspondence

- Delayed-diffusion Nicholson PDE Eq. `(NDE1)` and traveling-wave reduction:
  `main.tex` lines 144–167.
- Corollary 3.11: `main.tex` lines 388–390.
-/

namespace Papers.arxiv_2304_04847

open Filter MeasureTheory Set
open scoped Topology

public section

/-! ## Section 1: Valid $C^1$ Monotone Quasi-Lower Profile `altQuasiLower` -/

/-- Valid $C^1$ monotone exponential quasi-lower profile:
`ε * (exp (η * t) - (η / γ) * exp (γ * t))` for `t ≤ 0` and constant `ε * (1 - η / γ)` for
`t > 0`. -/
noncomputable def altQuasiLower (ε η γ t : ℝ) : ℝ :=
  if t ≤ 0 then ε * (Real.exp (η * t) - (η / γ) * Real.exp (γ * t)) else ε * (1 - η / γ)

theorem altQuasiLower_def (ε η γ : ℝ) : altQuasiLower ε η γ = fun t ↦
    if t ≤ 0 then ε * (Real.exp (η * t) - (η / γ) * Real.exp (γ * t)) else ε * (1 - η / γ) := by
  unfold altQuasiLower; rfl

@[simp]
theorem altQuasiLower_apply (ε η γ t : ℝ) : altQuasiLower ε η γ t =
    if t ≤ 0 then ε * (Real.exp (η * t) - (η / γ) * Real.exp (γ * t)) else ε * (1 - η / γ) := by
  unfold altQuasiLower; rfl

/-- Piecewise weak second derivative of `altQuasiLower ε η γ`. -/
noncomputable def altQuasiLowerDD (ε η γ t : ℝ) : ℝ :=
  if t ≤ 0 then ε * (η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t)) else 0

theorem altQuasiLowerDD_def (ε η γ : ℝ) : altQuasiLowerDD ε η γ = fun t ↦
    if t ≤ 0 then ε * (η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t)) else 0 := by
  unfold altQuasiLowerDD; rfl

@[simp]
theorem altQuasiLowerDD_apply (ε η γ t : ℝ) : altQuasiLowerDD ε η γ t =
    if t ≤ 0 then ε * (η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t)) else 0 := by
  unfold altQuasiLowerDD; rfl

private noncomputable def altQuasiLowerD (ε η γ t : ℝ) : ℝ :=
  if t ≤ 0 then ε * (η * Real.exp (η * t) - η * Real.exp (γ * t)) else 0

private theorem altQuasiLower_of_le {ε η γ t : ℝ} (ht : t ≤ 0) :
    altQuasiLower ε η γ t = ε * (Real.exp (η * t) - (η / γ) * Real.exp (γ * t)) := by
  rw [altQuasiLower_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem altQuasiLower_of_gt {ε η γ t : ℝ} (ht : 0 < t) :
    altQuasiLower ε η γ t = ε * (1 - η / γ) := by
  rw [altQuasiLower_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

private theorem altQuasiLowerD_of_le {ε η γ t : ℝ} (ht : t ≤ 0) :
    altQuasiLowerD ε η γ t = ε * (η * Real.exp (η * t) - η * Real.exp (γ * t)) := by
  rw [altQuasiLowerD, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem altQuasiLowerD_of_gt {ε η γ t : ℝ} (ht : 0 < t) :
    altQuasiLowerD ε η γ t = 0 := by
  rw [altQuasiLowerD, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

private theorem altQuasiLowerDD_of_le {ε η γ t : ℝ} (ht : t ≤ 0) :
    altQuasiLowerDD ε η γ t = ε * (η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t)) := by
  rw [altQuasiLowerDD_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem altQuasiLowerDD_of_gt {ε η γ t : ℝ} (ht : 0 < t) :
    altQuasiLowerDD ε η γ t = 0 := by
  rw [altQuasiLowerDD_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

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

private theorem hasDerivAt_alt_left (ε η : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    HasDerivAt (fun x ↦ ε * (Real.exp (η * x) - (η / γ) * Real.exp (γ * x)))
      (ε * (η * Real.exp (η * t) - η * Real.exp (γ * t))) t := by
  have h1 : HasDerivAt (fun x ↦ η * x) η t := by simpa using (hasDerivAt_id t).const_mul η
  have h2 : HasDerivAt (fun x ↦ γ * x) γ t := by simpa using (hasDerivAt_id t).const_mul γ
  have hsub := h1.exp.sub (h2.exp.const_mul (η / γ))
  convert hsub.const_mul ε using 1
  field_simp [hγ]

private theorem hasDerivAt_altQuasiLower (ε η : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    HasDerivAt (altQuasiLower ε η γ) (altQuasiLowerD ε η γ t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [altQuasiLowerD_of_le ht.le]
    exact (hasDerivAt_alt_left ε η hγ t).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds ht] with x (hx : x < 0); exact altQuasiLower_of_le hx.le
  · rw [altQuasiLowerD_of_le le_rfl, mul_zero, mul_zero, Real.exp_zero, sub_self, mul_zero]
    have hv1 : altQuasiLower ε η γ 0 =
        ε * (Real.exp (η * 0) - (η / γ) * Real.exp (γ * 0)) := altQuasiLower_of_le le_rfl
    have hv2 : altQuasiLower ε η γ 0 = ε * (1 - η / γ) := by simp
    have hg1 : HasDerivAt (fun x ↦ ε * (Real.exp (η * x) - (η / γ) * Real.exp (γ * x))) 0 0 := by
      convert hasDerivAt_alt_left ε η hγ 0 using 1; simp
    refine hasDerivAt_of_left_right_zero ?_ hv1 hg1 ?_ hv2 (hasDerivAt_const 0 _)
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0); exact altQuasiLower_of_le hx.le
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); exact altQuasiLower_of_gt hx
  · rw [altQuasiLowerD_of_gt ht]
    exact (hasDerivAt_const t (ε * (1 - η / γ))).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x); exact altQuasiLower_of_gt hx

private theorem continuous_altQuasiLowerD (ε η γ : ℝ) : Continuous (altQuasiLowerD ε η γ) := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  have h1 : ContinuousOn (altQuasiLowerD ε η γ) (Iic 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      ε * (η * Real.exp (η * t) - η * Real.exp (γ * t))).continuousOn.congr fun _ ht ↦
      altQuasiLowerD_of_le ht
  have h2 : ContinuousOn (altQuasiLowerD ε η γ) (Ici 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · rw [altQuasiLowerD_of_le le_rfl]; simp
      · exact altQuasiLowerD_of_gt hgt
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- `altQuasiLower ε η γ` belongs to `C¹(ℝ, ℝ)` whenever `γ ≠ 0`. -/
theorem altQuasiLower_contDiff_one (ε η : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    ContDiff ℝ 1 (altQuasiLower ε η γ) := by
  rw [contDiff_one_iff_deriv]
  have hd := hasDerivAt_altQuasiLower ε η hγ
  refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
  rw [show deriv (altQuasiLower ε η γ) = altQuasiLowerD ε η γ from
    funext fun t ↦ (hd t).deriv]
  exact continuous_altQuasiLowerD ε η γ

/-- Exact piecewise formula for `deriv (altQuasiLower ε η γ) t`. -/
theorem deriv_altQuasiLower_apply (ε η : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    deriv (altQuasiLower ε η γ) t =
      if t ≤ 0 then ε * (η * Real.exp (η * t) - η * Real.exp (γ * t)) else 0 :=
  (hasDerivAt_altQuasiLower ε η hγ t).deriv

private theorem deriv_altQuasiLower_of_nonneg (ε η : ℝ) {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 ≤ t) :
    deriv (altQuasiLower ε η γ) t = 0 := by
  rw [deriv_altQuasiLower_apply ε η hγ]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

private theorem hasDerivAt_deriv_altQuasiLower_ne (ε η : ℝ) {γ t : ℝ} (hγ : γ ≠ 0)
    (ht : t ≠ 0) : HasDerivAt (deriv (altQuasiLower ε η γ)) (altQuasiLowerDD ε η γ t) t := by
  rw [show deriv (altQuasiLower ε η γ) = altQuasiLowerD ε η γ from
    funext fun x ↦ (hasDerivAt_altQuasiLower ε η hγ x).deriv]
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [altQuasiLowerDD_of_le hlt.le]
    have h1 : HasDerivAt (fun x ↦ η * x) η t := by simpa using (hasDerivAt_id t).const_mul η
    have h2 : HasDerivAt (fun x ↦ γ * x) γ t := by simpa using (hasDerivAt_id t).const_mul γ
    have hsub := ((h1.exp.const_mul η).sub (h2.exp.const_mul η)).const_mul ε
    have hder : HasDerivAt (fun x ↦ ε * (η * Real.exp (η * x) - η * Real.exp (γ * x)))
        (ε * (η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t))) t := by
      convert hsub using 1; ring
    exact hder.congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0); exact altQuasiLowerD_of_le hx.le
  · rw [altQuasiLowerDD_of_gt hgt]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x); exact altQuasiLowerD_of_gt hx

/-- For `0 ≤ η` and `0 < γ`, `altQuasiLower ε η γ` has weak second derivative
`altQuasiLowerDD ε η γ`. -/
theorem altQuasiLower_hasWeakSecondDeriv (ε : ℝ) {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) :
    HasWeakSecondDeriv (altQuasiLower ε η γ) (altQuasiLowerDD ε η γ) := by
  have hexp_η : ∀ {t : ℝ}, t ≤ 0 → Real.exp (η * t) ≤ 1 := fun ht ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη ht)
  have hexp_γ : ∀ {t : ℝ}, t ≤ 0 → Real.exp (γ * t) ≤ 1 := fun ht ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le ht)
  have hb0 : ∃ C₀ : ℝ, ∀ t : ℝ, |altQuasiLower ε η γ t| ≤ C₀ :=
    ⟨|ε| * (1 + |η / γ|) + |ε * (1 - η / γ)|, fun t ↦ by
      by_cases ht : t ≤ 0
      · rw [altQuasiLower_of_le ht, abs_mul]
        have htri : |Real.exp (η * t) - (η / γ) * Real.exp (γ * t)| ≤ 1 + |η / γ| := by
          calc |Real.exp (η * t) - (η / γ) * Real.exp (γ * t)|
              ≤ |Real.exp (η * t)| + |(η / γ) * Real.exp (γ * t)| := abs_sub _ _
            _ = Real.exp (η * t) + |η / γ| * Real.exp (γ * t) := by
                rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ 1 + |η / γ| * 1 := add_le_add (hexp_η ht)
                (mul_le_mul_of_nonneg_left (hexp_γ ht) (abs_nonneg _))
            _ = 1 + |η / γ| := by ring
        have h1 : |ε| * |Real.exp (η * t) - (η / γ) * Real.exp (γ * t)| ≤ |ε| * (1 + |η / γ|) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg ε)
        linarith [abs_nonneg (ε * (1 - η / γ))]
      · rw [altQuasiLower_of_gt (not_le.mp ht)]
        have hnn : 0 ≤ |ε| * (1 + |η / γ|) := by positivity
        linarith⟩
  have hb1 : ∃ C₁ : ℝ, ∀ t : ℝ, |deriv (altQuasiLower ε η γ) t| ≤ C₁ :=
    ⟨|ε| * (η + η), fun t ↦ by
      rw [deriv_altQuasiLower_apply ε η hγ.ne']
      split_ifs with ht
      · rw [abs_mul]
        have htri : |η * Real.exp (η * t) - η * Real.exp (γ * t)| ≤ η + η := by
          calc |η * Real.exp (η * t) - η * Real.exp (γ * t)|
              ≤ |η * Real.exp (η * t)| + |η * Real.exp (γ * t)| := abs_sub _ _
            _ = η * Real.exp (η * t) + η * Real.exp (γ * t) := by
                rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_pos (Real.exp_pos _),
                  abs_of_pos (Real.exp_pos _)]
            _ ≤ η * 1 + η * 1 := add_le_add
                (mul_le_mul_of_nonneg_left (hexp_η ht) hη)
                (mul_le_mul_of_nonneg_left (hexp_γ ht) hη)
            _ = η + η := by ring
        exact mul_le_mul_of_nonneg_left htri (abs_nonneg ε)
      · rw [abs_zero]; positivity⟩
  have hb2 : ∀ t : ℝ, |altQuasiLowerDD ε η γ t| ≤ |ε| * (η ^ 2 + η * γ) := fun t ↦ by
    by_cases ht : t ≤ 0
    · rw [altQuasiLowerDD_of_le ht, abs_mul]
      have htri : |η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t)| ≤ η ^ 2 + η * γ := by
        calc |η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t)|
            ≤ |η ^ 2 * Real.exp (η * t)| + |η * γ * Real.exp (γ * t)| := abs_sub _ _
          _ = η ^ 2 * Real.exp (η * t) + η * γ * Real.exp (γ * t) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η),
                abs_of_nonneg (mul_nonneg hη hγ.le), abs_of_pos (Real.exp_pos _),
                abs_of_pos (Real.exp_pos _)]
          _ ≤ η ^ 2 * 1 + η * γ * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (hexp_η ht) (sq_nonneg η))
              (mul_le_mul_of_nonneg_left (hexp_γ ht) (mul_nonneg hη hγ.le))
          _ = η ^ 2 + η * γ := by ring
      exact mul_le_mul_of_nonneg_left htri (abs_nonneg ε)
    · rw [altQuasiLowerDD_of_gt (not_le.mp ht), abs_zero]; positivity
  have hc1 := altQuasiLower_contDiff_one ε η hγ.ne'
  let g₁ : ℝ → ℝ := fun t ↦ ε * (η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t))
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
  have hint_iv : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (altQuasiLowerDD ε η γ) volume a b := by
    intro a b hab
    have hsub : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Ioo u v, t ≠ 0) →
        IntervalIntegrable (altQuasiLowerDD ε η γ) volume u v := fun u v huv hne ↦ by
      rcases eq_or_lt_of_le huv with rfl | _
      · exact IntervalIntegrable.refl
      · by_cases hv : v ≤ 0
        · exact (hg₁.intervalIntegrable u v).congr_uIoo fun t ht ↦
            (altQuasiLowerDD_of_le (lt_of_lt_of_le (uIoo_of_le huv ▸ ht).2 hv).le).symm
        · have hu : 0 ≤ u := by
            by_contra h
            exact hne 0 ⟨not_le.mp h, not_le.mp hv⟩ rfl
          exact (hg₂.intervalIntegrable u v).congr_uIoo fun t ht ↦
            (altQuasiLowerDD_of_gt (lt_of_le_of_lt hu (uIoo_of_le huv ▸ ht).1)).symm
    by_cases h0 : (0 : ℝ) ∈ Ioo a b
    · exact (hsub a 0 h0.1.le fun t ht ↦ ne_of_lt ht.2).trans
        (hsub 0 b h0.2.le fun t ht ↦ ne_of_gt ht.1)
    · exact hsub a b hab fun t ht he ↦ h0 (he ▸ ht)
  have hloc : LocallyIntegrable (altQuasiLowerDD ε η γ) volume := fun x ↦
    ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (hint_iv (x - 1) (x + 1) (by linarith)).1.mono_set Ioo_subset_Ioc_self⟩
  have hftc : ∀ a b : ℝ, a ≤ b →
      deriv (altQuasiLower ε η γ) b - deriv (altQuasiLower ε η γ) a =
        ∫ t in a..b, altQuasiLowerDD ε η γ t := by
    intro a b hab
    have hno : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Ioo u v, t ≠ 0) →
        deriv (altQuasiLower ε η γ) v - deriv (altQuasiLower ε η γ) u =
          ∫ t in u..v, altQuasiLowerDD ε η γ t := fun u v huv hne ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
        (hc1.continuous_deriv le_rfl).continuousOn
        (fun t ht ↦ hasDerivAt_deriv_altQuasiLower_ne ε η hγ.ne' (hne t ht))
        (hint_iv u v huv)).symm
    by_cases h0 : (0 : ℝ) ∈ Ioo a b
    · have h1 := hno a 0 h0.1.le fun t ht ↦ ne_of_lt ht.2
      have h2 := hno 0 b h0.2.le fun t ht ↦ ne_of_gt ht.1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_iv a 0 h0.1.le) (hint_iv 0 b h0.2.le), ← h1, ← h2]
      ring
    · exact hno a b hab fun t ht he ↦ h0 (he ▸ ht)
  exact ⟨hc1, hb0, hb1, hloc, ⟨|ε| * (η ^ 2 + η * γ), Eventually.of_forall hb2⟩, hftc⟩

/-- `altQuasiLower ε η γ` is nondecreasing when `0 ≤ ε`, `0 ≤ η`, and `η ≤ γ`. -/
theorem altQuasiLower_monotone {ε η γ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hγ : 0 < γ) (hηγ : η ≤ γ) :
    Monotone (altQuasiLower ε η γ) := by
  refine monotone_of_deriv_nonneg
    ((altQuasiLower_contDiff_one ε η hγ.ne').differentiable one_ne_zero) fun t ↦ ?_
  rw [deriv_altQuasiLower_apply ε η hγ.ne']
  split_ifs with ht
  · have hexp : Real.exp (γ * t) ≤ Real.exp (η * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hηγ ht)
    exact mul_nonneg hε (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hexp hη))
  · exact le_rfl

/-- Strict positivity `0 < altQuasiLower ε η γ t` for all `t : ℝ` when `0 < ε` and `0 < η < γ`.
-/
theorem altQuasiLower_pos {ε η γ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hηγ : η < γ) (t : ℝ) :
    0 < altQuasiLower ε η γ t := by
  have hγ : 0 < γ := hη.trans hηγ
  have hq : η / γ < 1 := (div_lt_one hγ).mpr hηγ
  by_cases ht : t ≤ 0
  · rw [altQuasiLower_of_le ht]
    have hexp : Real.exp (γ * t) ≤ Real.exp (η * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hηγ.le ht)
    have hexp_pos : 0 < Real.exp (η * t) := Real.exp_pos _
    have hmul : (η / γ) * Real.exp (γ * t) < Real.exp (η * t) := by
      calc (η / γ) * Real.exp (γ * t) ≤ (η / γ) * Real.exp (η * t) :=
            mul_le_mul_of_nonneg_left hexp (div_nonneg hη.le hγ.le)
        _ < 1 * Real.exp (η * t) := mul_lt_mul_of_pos_right hq hexp_pos
        _ = Real.exp (η * t) := one_mul _
    exact mul_pos hε (sub_pos.mpr hmul)
  · rw [altQuasiLower_of_gt (not_le.mp ht)]
    exact mul_pos hε (sub_pos.mpr hq)

/-- Uniform upper bound `altQuasiLower ε η γ t ≤ ε * (1 - η / γ)` and `≤ ε` for all `t : ℝ`. -/
theorem altQuasiLower_le {ε η γ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hγ : 0 < γ) (hηγ : η ≤ γ)
    (t : ℝ) : altQuasiLower ε η γ t ≤ ε * (1 - η / γ) ∧ altQuasiLower ε η γ t ≤ ε := by
  have hmono := altQuasiLower_monotone hε hη hγ hηγ
  have hle0 : altQuasiLower ε η γ t ≤ ε * (1 - η / γ) := by
    by_cases ht : t ≤ 0
    · have h0 := hmono ht
      rw [altQuasiLower_of_le le_rfl, mul_zero, mul_zero, Real.exp_zero, mul_one] at h0
      exact h0
    · rw [altQuasiLower_of_gt (not_le.mp ht)]
  have hle_eps : ε * (1 - η / γ) ≤ ε := by
    have hq : 0 ≤ η / γ := div_nonneg hη hγ.le
    nlinarith
  exact ⟨hle0, hle0.trans hle_eps⟩

/-- Exponential tail upper bound `altQuasiLower ε η γ t ≤ ε * exp (η * t)` for all `t ≤ 0`. -/
theorem altQuasiLower_le_exp_of_nonpos {ε η γ t : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (ht : t ≤ 0) : altQuasiLower ε η γ t ≤ ε * Real.exp (η * t) := by
  rw [altQuasiLower_of_le ht]
  have hnn : 0 ≤ (η / γ) * Real.exp (γ * t) := mul_nonneg (div_nonneg hη hγ) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (by linarith) hε

/-- Pointwise sandwich `altQuasiLower ε η γ t ≤ quasiUpperPhi Uₑ η t` for all `t : ℝ` whenever
`ε ≤ Uₑ / 2`. -/
theorem altQuasiLower_le_quasiUpperPhi {ε Uₑ η γ : ℝ} (hε : 0 ≤ ε) (hε_U : ε ≤ Uₑ / 2)
    (hη : 0 ≤ η) (hγ : 0 < γ) (hηγ : η ≤ γ) (t : ℝ) :
    altQuasiLower ε η γ t ≤ quasiUpperPhi Uₑ η t := by
  have hU : 0 ≤ Uₑ := by linarith
  by_cases ht : t ≤ 0
  · calc altQuasiLower ε η γ t ≤ ε * Real.exp (η * t) :=
          altQuasiLower_le_exp_of_nonpos hε hη hγ.le ht
      _ ≤ (Uₑ / 2) * Real.exp (η * t) := mul_le_mul_of_nonneg_right hε_U (Real.exp_pos _).le
      _ = quasiUpperPhi Uₑ η t := by
          rw [quasiUpperPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  · have hgt : 0 < t := not_le.mp ht
    have h0 : quasiUpperPhi Uₑ η 0 = Uₑ / 2 := by simp [quasiUpperPhi_apply]
    calc altQuasiLower ε η γ t ≤ ε := (altQuasiLower_le hε hη hγ hηγ t).2
      _ ≤ Uₑ / 2 := hε_U
      _ = quasiUpperPhi Uₑ η 0 := h0.symm
      _ ≤ quasiUpperPhi Uₑ η t := quasiUpperPhi_monotone hU hη hgt.le

/-! ## Section 2: Quasi-Lower Solution Verification along `etaNu1` -/

/-- Explicit parameter-level sufficiency for `altQuasiLower ε η γ` to be a quasi-lower
solution of Eq. `(Wave1)` when `η` solves `charPolyFullReal`. -/
private theorem altQuasiLower_isWaveQuasiLower_root (P : Params) {ε η γ : ℝ}
    (hε : 0 < ε) (hε_U : ε ≤ P.Uₑ / 2) (hη : 0 < η) (hηγ : η < γ) (hγ2 : γ ≤ 2 * η)
    (hFull : charPolyFullReal P.c P.δ P.p P.r₁ P.r₂ η = 0)
    (h_case1 : P.p * P.a * ε * Real.exp (γ * (P.r₁ - P.r₂)) ≤
      -(η / γ) * charPolyFullReal P.c P.δ P.p P.r₁ P.r₂ γ)
    (h_case2 : 0 ≤ (η ^ 2 * Real.exp (-η * P.r₁) - η * γ) - P.δ * (1 - η / γ) +
      P.p * (Real.exp (-η * P.r₂) - (η / γ) * Real.exp (-γ * P.r₂)) * Real.exp (-P.a * ε))
    (h_case3 : 0 ≤ -P.δ * (1 - η / γ) +
      P.p * (Real.exp (-η * P.r₂) - (η / γ) * Real.exp (-γ * P.r₂)) * Real.exp (-P.a * ε)) :
    IsWaveQuasiLowerSolution P (altQuasiLower ε η γ) := by
  have hγ : 0 < γ := hη.trans hηγ
  rw [isWaveQuasiLowerSolution_iff]
  refine ⟨altQuasiLowerDD ε η γ, altQuasiLower_hasWeakSecondDeriv ε hη.le hγ, ?_⟩
  have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht0
  have hbirth_mon : ∀ s : ℝ, -P.r₂ ≤ s →
      P.p * ε * (Real.exp (-η * P.r₂) - (η / γ) * Real.exp (-γ * P.r₂)) * Real.exp (-P.a * ε) ≤
        P.p * altQuasiLower ε η γ s * Real.exp (-P.a * altQuasiLower ε η γ s) := by
    intro s hs
    have h_lo_pos : 0 < altQuasiLower ε η γ (-P.r₂) := altQuasiLower_pos hε hη hηγ (-P.r₂)
    have h_lo_le_eps : altQuasiLower ε η γ (-P.r₂) ≤ ε :=
      (altQuasiLower_le hε.le hη.le hγ hηγ.le (-P.r₂)).2
    have h_s_le : altQuasiLower ε η γ s ≤ 1 / P.a :=
      ((altQuasiLower_le hε.le hη.le hγ hηγ.le s).2.trans hε_U).trans
        ((by linarith [P.Uₑ_pos] : P.Uₑ / 2 ≤ P.Uₑ).trans P.Uₑ_le_inv_a)
    have hm1 := birth_monotoneOn P.p P.a P.hp.le P.ha
      ⟨h_lo_pos.le, (h_lo_le_eps.trans hε_U).trans
        ((by linarith [P.Uₑ_pos] : P.Uₑ / 2 ≤ P.Uₑ).trans P.Uₑ_le_inv_a)⟩
      ⟨(altQuasiLower_pos hε hη hηγ s).le, h_s_le⟩
      (altQuasiLower_monotone hε.le hη.le hγ hηγ.le hs)
    have hexp : Real.exp (-P.a * ε) ≤ Real.exp (-P.a * altQuasiLower ε η γ (-P.r₂)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h_lo_le_eps (neg_nonpos.mpr P.ha.le))
    have h_eq : altQuasiLower ε η γ (-P.r₂) =
        ε * (Real.exp (-η * P.r₂) - (η / γ) * Real.exp (-γ * P.r₂)) := by
      rw [altQuasiLower_of_le (neg_nonpos.mpr P.r₂_pos.le)]
      simp only [mul_neg, neg_mul]
    calc P.p * ε * (Real.exp (-η * P.r₂) - (η / γ) * Real.exp (-γ * P.r₂)) * Real.exp (-P.a * ε)
        = P.p * altQuasiLower ε η γ (-P.r₂) * Real.exp (-P.a * ε) := by rw [h_eq]; ring
      _ ≤ P.p * altQuasiLower ε η γ (-P.r₂) * Real.exp (-P.a * altQuasiLower ε η γ (-P.r₂)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg P.hp.le h_lo_pos.le)
      _ ≤ P.p * altQuasiLower ε η γ s * Real.exp (-P.a * altQuasiLower ε η γ s) := hm1
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · by_cases ht_r1 : t ≤ -P.r₁
    · have ht1_le : t + P.r₁ ≤ 0 := by linarith
      set s : ℝ := t + (P.r₁ - P.r₂)
      have hs_lt : s < 0 := by dsimp [s]; linarith [P.r₂_pos]
      set u : ℝ := altQuasiLower ε η γ s
      have hu_pos : 0 < u := altQuasiLower_pos hε hη hηγ s
      have hu_le : u ≤ ε * Real.exp (η * s) :=
        altQuasiLower_le_exp_of_nonpos hε.le hη.le hγ.le hs_lt.le
      have hu2_le : u ^ 2 ≤ ε ^ 2 * Real.exp (γ * (P.r₁ - P.r₂)) * Real.exp (γ * t) := by
        have hsq : u ^ 2 ≤ (ε * Real.exp (η * s)) ^ 2 :=
          sq_le_sq' (by linarith) hu_le
        have h2η : (Real.exp (η * s)) ^ 2 = Real.exp (2 * η * s) := by
          rw [sq, ← Real.exp_add]; ring_nf
        have h2γ : Real.exp (2 * η * s) ≤ Real.exp (γ * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hγ2 hs_lt.le)
        have hsplit : Real.exp (γ * s) = Real.exp (γ * (P.r₁ - P.r₂)) * Real.exp (γ * t) := by
          dsimp [s]; rw [← Real.exp_add]; ring_nf
        calc u ^ 2 ≤ (ε * Real.exp (η * s)) ^ 2 := hsq
          _ = ε ^ 2 * (Real.exp (η * s)) ^ 2 := by ring
          _ = ε ^ 2 * Real.exp (2 * η * s) := by rw [h2η]
          _ ≤ ε ^ 2 * Real.exp (γ * s) := mul_le_mul_of_nonneg_left h2γ (sq_nonneg ε)
          _ = ε ^ 2 * Real.exp (γ * (P.r₁ - P.r₂)) * Real.exp (γ * t) := by rw [hsplit]; ring
      have hbirth_lb : P.p * u - P.p * P.a * u ^ 2 ≤ P.p * u * Real.exp (-P.a * u) := by
        have h1 : 1 - P.a * u ≤ Real.exp (-P.a * u) := by linarith [Real.add_one_le_exp (-P.a * u)]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg P.hp.le hu_pos.le)
        linarith
      have hdd : altQuasiLowerDD ε η γ t =
          ε * (η ^ 2 * Real.exp (η * t) - η * γ * Real.exp (γ * t)) :=
        altQuasiLowerDD_of_le ht_neg.le
      have hd : deriv (altQuasiLower ε η γ) (t + P.r₁) =
          ε * (η * Real.exp (η * (t + P.r₁)) - η * Real.exp (γ * (t + P.r₁))) := by
        rw [deriv_altQuasiLower_apply ε η hγ.ne', ite_eq_left_iff.mpr fun h ↦ absurd ht1_le h]
      have hval1 : altQuasiLower ε η γ (t + P.r₁) =
          ε * (Real.exp (η * (t + P.r₁)) - (η / γ) * Real.exp (γ * (t + P.r₁))) :=
        altQuasiLower_of_le ht1_le
      have hval2 : u = ε * (Real.exp (η * s) - (η / γ) * Real.exp (γ * s)) :=
        altQuasiLower_of_le hs_lt.le
      have hexp1 : Real.exp (η * (t + P.r₁)) = Real.exp (η * t) * Real.exp (P.r₁ * η) := by
        rw [← Real.exp_add]; ring_nf
      have hexp2 : Real.exp (η * s) = Real.exp (η * t) * Real.exp ((P.r₁ - P.r₂) * η) := by
        dsimp [s]; rw [← Real.exp_add]; ring_nf
      have hexp3 : Real.exp (γ * (t + P.r₁)) = Real.exp (γ * t) * Real.exp (P.r₁ * γ) := by
        rw [← Real.exp_add]; ring_nf
      have hexp4 : Real.exp (γ * s) = Real.exp (γ * t) * Real.exp ((P.r₁ - P.r₂) * γ) := by
        dsimp [s]; rw [← Real.exp_add]; ring_nf
      have hlin_id : altQuasiLowerDD ε η γ t - P.c * deriv (altQuasiLower ε η γ) (t + P.r₁) -
          P.δ * altQuasiLower ε η γ (t + P.r₁) + P.p * u -
          P.p * P.a * (ε ^ 2 * Real.exp (γ * (P.r₁ - P.r₂)) * Real.exp (γ * t)) =
          ε * Real.exp (η * t) * charPolyFullReal P.c P.δ P.p P.r₁ P.r₂ η +
          ε * Real.exp (γ * t) *
            (-(η / γ) * charPolyFullReal P.c P.δ P.p P.r₁ P.r₂ γ -
              P.p * P.a * ε * Real.exp (γ * (P.r₁ - P.r₂))) := by
        rw [hdd, hd, hval1, hval2, charPolyFullReal_apply, charPolyFullReal_apply,
          hexp1, hexp2, hexp3, hexp4]
        field_simp [hγ.ne']
        ring
      have hquad_le : P.p * P.a * u ^ 2 ≤
          P.p * P.a * (ε ^ 2 * Real.exp (γ * (P.r₁ - P.r₂)) * Real.exp (γ * t)) :=
        mul_le_mul_of_nonneg_left hu2_le (mul_nonneg P.hp.le P.ha.le)
      have hterm2 : 0 ≤ ε * Real.exp (γ * t) *
          (-(η / γ) * charPolyFullReal P.c P.δ P.p P.r₁ P.r₂ γ -
            P.p * P.a * ε * Real.exp (γ * (P.r₁ - P.r₂))) :=
        mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (by linarith)
      rw [nicholsonWaveEval_apply]
      change 0 ≤ altQuasiLowerDD ε η γ t - P.c * deriv (altQuasiLower ε η γ) (t + P.r₁) -
          P.δ * altQuasiLower ε η γ (t + P.r₁) + P.p * u * Real.exp (-P.a * u)
      rw [hFull, mul_zero, zero_add] at hlin_id
      linarith [hbirth_lb, hquad_le, hlin_id, hterm2]
    · have ht1_pos : 0 < t + P.r₁ := by linarith [not_le.mp ht_r1]
      have hs_ge : -P.r₂ ≤ t + (P.r₁ - P.r₂) := by linarith
      have hdd : ε * (η ^ 2 * Real.exp (-η * P.r₁) - η * γ) ≤ altQuasiLowerDD ε η γ t := by
        rw [altQuasiLowerDD_of_le ht_neg.le]
        have he1 : Real.exp (-η * P.r₁) ≤ Real.exp (η * t) :=
          Real.exp_le_exp.mpr (by nlinarith [not_le.mp ht_r1])
        have he2 : Real.exp (γ * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le ht_neg.le)
        have hm1 : η ^ 2 * Real.exp (-η * P.r₁) ≤ η ^ 2 * Real.exp (η * t) :=
          mul_le_mul_of_nonneg_left he1 (sq_nonneg η)
        have hm2 : η * γ * Real.exp (γ * t) ≤ η * γ :=
          mul_le_of_le_one_right (mul_nonneg hη.le hγ.le) he2
        exact mul_le_mul_of_nonneg_left (by linarith) hε.le
      have hd : deriv (altQuasiLower ε η γ) (t + P.r₁) = 0 :=
        deriv_altQuasiLower_of_nonneg ε η hγ.ne' ht1_pos.le
      have hval1 : altQuasiLower ε η γ (t + P.r₁) = ε * (1 - η / γ) :=
        altQuasiLower_of_gt ht1_pos
      have hbirth := hbirth_mon (t + (P.r₁ - P.r₂)) hs_ge
      have hscaled := mul_le_mul_of_nonneg_left h_case2 hε.le
      rw [nicholsonWaveEval_apply, hd, hval1]
      nlinarith
  · have ht1_pos : 0 < t + P.r₁ := by linarith [P.r₁_pos]
    have hs_ge : -P.r₂ ≤ t + (P.r₁ - P.r₂) := by linarith [P.r₁_pos]
    have hdd : altQuasiLowerDD ε η γ t = 0 := altQuasiLowerDD_of_gt ht_pos
    have hd : deriv (altQuasiLower ε η γ) (t + P.r₁) = 0 :=
      deriv_altQuasiLower_of_nonneg ε η hγ.ne' ht1_pos.le
    have hval1 : altQuasiLower ε η γ (t + P.r₁) = ε * (1 - η / γ) :=
      altQuasiLower_of_gt ht1_pos
    have hbirth := hbirth_mon (t + (P.r₁ - P.r₂)) hs_ge
    have hscaled := mul_le_mul_of_nonneg_left h_case3 hε.le
    rw [nicholsonWaveEval_apply, hdd, hd, hval1]
    nlinarith

/-- For `c > 2√(p - δ)` (`1 < p / δ ≤ exp 1`, `a > 0`), there exist `ε > 0`, `γ > 0`, and
`R₀ > 0` such that for all `τ₁, τ₂ > 0` with `c * τ₁ < R₀` and `c * τ₂ < R₀`, letting
`η := etaNu1 P.c P.δ P.p P.r₁ P.r₂`, `altQuasiLower ε η γ` is a strictly positive monotone
quasi-lower solution lying pointwise below `quasiUpperPhi P.Uₑ η`. -/
theorem altQuasiLower_isWaveQuasiLower_of_etaNu1 (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ)
    (ha : 0 < a) (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1)
    (hc : 2 * Real.sqrt (p - δ) < c) :
    ∃ ε > 0, ∃ γ > 0, ∃ R₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂),
      c * τ₁ < R₀ → c * τ₂ < R₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      let η := etaNu1 P.c P.δ P.p P.r₁ P.r₂
      IsWaveQuasiLowerSolution P (altQuasiLower ε η γ) ∧
        Monotone (altQuasiLower ε η γ) ∧
        (∀ t : ℝ, 0 < altQuasiLower ε η γ t ∧
          altQuasiLower ε η γ t ≤ quasiUpperPhi P.Uₑ η t) := by
  have hδp : δ < p := (one_lt_div hδ).mp hgt
  obtain ⟨⟨R₁, hR₁_pos, hex⟩, htend⟩ := etaNu1_exists_and_tendsto hδ hδp hc
  set ν₁ : ℝ := nu1Zero c δ p
  set ν₂ : ℝ := nu2Zero c δ p
  have hν₁_pos : 0 < ν₁ := nu1Zero_pos hδp hc
  have hν₁_lt_ν₂ : ν₁ < ν₂ := nu1Zero_lt_nu2Zero hδp hc
  set γ : ℝ := min (3 / 2 * ν₁) ((ν₁ + ν₂) / 2)
  have hν₁_lt_γ : ν₁ < γ := lt_min (by linarith) (by linarith)
  have hγ_lt_ν₂ : γ < ν₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hγ_pos : 0 < γ := hν₁_pos.trans hν₁_lt_γ
  have hγ_le_32 : γ ≤ 3 / 2 * ν₁ := min_le_left _ _
  have hdisc : 4 * (p - δ) ≤ c ^ 2 := by
    have h4 : (2 * Real.sqrt (p - δ)) ^ 2 = 4 * (p - δ) := by
      rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hδp).le]; ring
    nlinarith [show 0 ≤ 2 * Real.sqrt (p - δ) by positivity]
  have hν₁_mul_ν₂ : ν₁ * ν₂ = p - δ := by
    dsimp [ν₁, ν₂]
    rw [nu1Zero_def, nu2Zero_def]
    have hsq : Real.sqrt (c ^ 2 - 4 * (p - δ)) ^ 2 = c ^ 2 - 4 * (p - δ) :=
      Real.sq_sqrt (sub_nonneg.mpr hdisc)
    nlinarith
  have hQγ0 : charPolyFullReal c δ p 0 0 γ < 0 :=
    charPolyFullReal_zero_neg_between hdisc hν₁_lt_γ hγ_lt_ν₂
  set L₁ : ℝ := -(ν₁ / γ) * charPolyFullReal c δ p 0 0 γ
  have hL₁_pos : 0 < L₁ := by
    have hneg : 0 < (ν₁ / γ) * (-charPolyFullReal c δ p 0 0 γ) :=
      mul_pos (div_pos hν₁_pos hγ_pos) (neg_pos.mpr hQγ0)
    dsimp [L₁]
    linarith
  set L₂ : ℝ := (ν₁ ^ 2 - ν₁ * γ) - δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ)
  have hL₂_eq : L₂ = (1 - ν₁ / γ) * ν₁ * (ν₂ - γ) := by
    dsimp [L₂]
    field_simp [hγ_pos.ne']
    linear_combination (γ - ν₁) * hν₁_mul_ν₂.symm
  have h1_sub_pos : 0 < 1 - ν₁ / γ := sub_pos.mpr ((div_lt_one hγ_pos).mpr hν₁_lt_γ)
  have hL₂_pos : 0 < L₂ := by
    rw [hL₂_eq]
    exact mul_pos (mul_pos h1_sub_pos hν₁_pos) (sub_pos.mpr hγ_lt_ν₂)
  set L₃ : ℝ := -δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ)
  have hL₃_pos : 0 < L₃ := by
    have h : L₃ = (p - δ) * (1 - ν₁ / γ) := by dsimp [L₃]; ring
    rw [h]
    exact mul_pos (sub_pos.mpr hδp) h1_sub_pos
  have heps_ev : ∀ᶠ e : ℝ in 𝓝 0,
      0 < (ν₁ ^ 2 - ν₁ * γ) - δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * e) ∧
      0 < -δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * e) := by
    have hc2 : Continuous fun e : ℝ ↦
        (ν₁ ^ 2 - ν₁ * γ) - δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * e) := by
      fun_prop
    have hc3 : Continuous fun e : ℝ ↦
        -δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * e) := by fun_prop
    have h2 : Tendsto (fun e : ℝ ↦
        (ν₁ ^ 2 - ν₁ * γ) - δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * e))
        (𝓝 0) (𝓝 L₂) := by
      simpa [L₂] using (hc2.continuousAt (x := 0)).tendsto
    have h3 : Tendsto (fun e : ℝ ↦
        -δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * e))
        (𝓝 0) (𝓝 L₃) := by
      simpa [L₃] using (hc3.continuousAt (x := 0)).tendsto
    exact (h2.eventually (Ioi_mem_nhds hL₂_pos)).and (h3.eventually (Ioi_mem_nhds hL₃_pos))
  rcases Metric.mem_nhds_iff.mp heps_ev with ⟨ε₁, hε₁_pos, hε₁_ball⟩
  set Uₑ : ℝ := (1 / a) * Real.log (p / δ)
  have hUₑ_pos : 0 < Uₑ := mul_pos (one_div_pos.mpr ha) (Real.log_pos hgt)
  set ε : ℝ := min (Uₑ / 2) (min (L₁ / (4 * (p * a + 1))) (ε₁ / 2))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min (half_pos hUₑ_pos) (lt_min (div_pos hL₁_pos (by positivity)) (half_pos hε₁_pos))
  have hε_U : ε ≤ Uₑ / 2 := min_le_left _ _
  have hε_ball := hε₁_ball (show ε ∈ Metric.ball 0 ε₁ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₁_pos))
  set L₂_eps : ℝ :=
    (ν₁ ^ 2 - ν₁ * γ) - δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * ε)
  set L₃_eps : ℝ := -δ * (1 - ν₁ / γ) + p * (1 - ν₁ / γ) * Real.exp (-a * ε)
  have hL₂_eps_pos : 0 < L₂_eps := hε_ball.1
  have hL₃_eps_pos : 0 < L₃_eps := hε_ball.2
  have hpaε : p * a * ε * 1 < L₁ / 2 := by
    have hε_L : ε ≤ L₁ / (4 * (p * a + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : p * a * ε ≤ p * a * (L₁ / (4 * (p * a + 1))) :=
      mul_le_mul_of_nonneg_left hε_L (by positivity)
    have h2 : p * a * (L₁ / (4 * (p * a + 1))) < L₁ / 2 := by
      have hden : (0 : ℝ) < 4 * (p * a + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hden two_pos]
      nlinarith [hL₁_pos, mul_pos hp ha]
    linarith
  have hfst : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hsnd : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.continuousAt.tendsto
  have hchar_tend : Tendsto (fun q : ℝ × ℝ ↦ charPolyFullReal c δ p q.1 q.2 γ)
      (𝓝 (0, 0)) (𝓝 (charPolyFullReal c δ p 0 0 γ)) := by
    have he1 := Real.continuous_exp.continuousAt.tendsto.comp (hfst.mul_const γ)
    have he2 := Real.continuous_exp.continuousAt.tendsto.comp ((hfst.sub hsnd).mul_const γ)
    have hlim :=
      ((tendsto_const_nhds (x := γ ^ 2)).sub ((tendsto_const_nhds (x := c * γ)).mul he1)).sub
        ((tendsto_const_nhds (x := δ)).mul he1) |>.add ((tendsto_const_nhds (x := p)).mul he2)
    simpa [charPolyFullReal_apply, charPolyFullReal_zero_delay, mul_comm, mul_assoc] using hlim
  have ht1 : Tendsto (fun q : ℝ × ℝ ↦
      -(etaNu1 c δ p q.1 q.2 / γ) * charPolyFullReal c δ p q.1 q.2 γ -
        p * a * ε * Real.exp (γ * (q.1 - q.2)))
      (𝓝 (0, 0)) (𝓝 (L₁ - p * a * ε * 1)) := by
    have hq_exp := Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := γ)).mul (hfst.sub hsnd))
    have h1 := ((htend.div_const γ).neg).mul hchar_tend
    have h2 := (tendsto_const_nhds (x := p * a * ε)).mul hq_exp
    simpa [L₁] using h1.sub h2
  have ht2 : Tendsto (fun q : ℝ × ℝ ↦
      (etaNu1 c δ p q.1 q.2 ^ 2 * Real.exp (-etaNu1 c δ p q.1 q.2 * q.1) -
          etaNu1 c δ p q.1 q.2 * γ) -
        δ * (1 - etaNu1 c δ p q.1 q.2 / γ) +
        p * (Real.exp (-etaNu1 c δ p q.1 q.2 * q.2) -
          (etaNu1 c δ p q.1 q.2 / γ) * Real.exp (-γ * q.2)) * Real.exp (-a * ε))
      (𝓝 (0, 0)) (𝓝 L₂_eps) := by
    have he1 := Real.continuous_exp.continuousAt.tendsto.comp (htend.neg.mul hfst)
    have he2 := Real.continuous_exp.continuousAt.tendsto.comp (htend.neg.mul hsnd)
    have he3 := Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := -γ)).mul hsnd)
    have ha1 := ((htend.pow 2).mul he1).sub (htend.mul_const γ)
    have ha2 := (tendsto_const_nhds (x := δ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (htend.div_const γ))
    have ha3 := ((tendsto_const_nhds (x := p)).mul
      (he2.sub ((htend.div_const γ).mul he3))).mul_const (Real.exp (-a * ε))
    simpa [L₂_eps] using (ha1.sub ha2).add ha3
  have ht3 : Tendsto (fun q : ℝ × ℝ ↦
      -δ * (1 - etaNu1 c δ p q.1 q.2 / γ) +
        p * (Real.exp (-etaNu1 c δ p q.1 q.2 * q.2) -
          (etaNu1 c δ p q.1 q.2 / γ) * Real.exp (-γ * q.2)) * Real.exp (-a * ε))
      (𝓝 (0, 0)) (𝓝 L₃_eps) := by
    have he2 := Real.continuous_exp.continuousAt.tendsto.comp (htend.neg.mul hsnd)
    have he3 := Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := -γ)).mul hsnd)
    have ha2 := (tendsto_const_nhds (x := -δ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (htend.div_const γ))
    have ha3 := ((tendsto_const_nhds (x := p)).mul
      (he2.sub ((htend.div_const γ).mul he3))).mul_const (Real.exp (-a * ε))
    simpa [L₃_eps] using ha2.add ha3
  have hγ_half : γ / 2 < ν₁ := by linarith [hγ_le_32]
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      etaNu1 c δ p q.1 q.2 < γ ∧ γ ≤ 2 * etaNu1 c δ p q.1 q.2 ∧
      p * a * ε * Real.exp (γ * (q.1 - q.2)) ≤
        -(etaNu1 c δ p q.1 q.2 / γ) * charPolyFullReal c δ p q.1 q.2 γ ∧
      0 ≤ (etaNu1 c δ p q.1 q.2 ^ 2 * Real.exp (-etaNu1 c δ p q.1 q.2 * q.1) -
          etaNu1 c δ p q.1 q.2 * γ) -
        δ * (1 - etaNu1 c δ p q.1 q.2 / γ) +
        p * (Real.exp (-etaNu1 c δ p q.1 q.2 * q.2) -
          (etaNu1 c δ p q.1 q.2 / γ) * Real.exp (-γ * q.2)) * Real.exp (-a * ε) ∧
      0 ≤ -δ * (1 - etaNu1 c δ p q.1 q.2 / γ) +
        p * (Real.exp (-etaNu1 c δ p q.1 q.2 * q.2) -
          (etaNu1 c δ p q.1 q.2 / γ) * Real.exp (-γ * q.2)) * Real.exp (-a * ε) := by
    have ha_lt : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), etaNu1 c δ p q.1 q.2 < γ :=
      htend.eventually (Iio_mem_nhds hν₁_lt_γ)
    have ha_gt : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), γ / 2 < etaNu1 c δ p q.1 q.2 :=
      htend.eventually (Ioi_mem_nhds hγ_half)
    have h1 := ht1.eventually (Ioi_mem_nhds (by linarith : 0 < L₁ - p * a * ε * 1))
    have h2 := ht2.eventually (Ioi_mem_nhds hL₂_eps_pos)
    have h3 := ht3.eventually (Ioi_mem_nhds hL₃_eps_pos)
    filter_upwards [ha_lt, ha_gt, h1, h2, h3] with q hqa hqb hq1 hq2 hq3
    exact ⟨hqa, by linarith, by linarith, hq2.le, hq3.le⟩
  rcases Metric.mem_nhds_iff.mp hev with ⟨R₂, hR₂_pos, hR₂_ball⟩
  refine ⟨ε, hε_pos, γ, hγ_pos, min R₁ R₂, lt_min hR₁_pos hR₂_pos,
    fun τ₁ τ₂ hτ₁ hτ₂ hr₁_lt hr₂_lt ↦ ?_⟩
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
  rcases hR₂_ball hdist with ⟨hηγ, hγ2, hc1, hc2, hc3⟩
  have hU_eq : P.Uₑ = Uₑ := by rw [Params.Uₑ_def]
  have hε_PU : ε ≤ P.Uₑ / 2 := hU_eq ▸ hε_U
  refine ⟨altQuasiLower_isWaveQuasiLower_root P hε_pos hε_PU hη_pos hηγ hγ2 hFull hc1 hc2 hc3,
    altQuasiLower_monotone hε_pos.le hη_pos.le hγ_pos hηγ.le, fun t ↦
      ⟨altQuasiLower_pos hε_pos hη_pos hηγ t,
        altQuasiLower_le_quasiUpperPhi hε_pos.le hε_PU hη_pos.le hγ_pos hηγ.le t⟩⟩

/-! ## Section 3: PDE `(NDE1)` Verification and Corollary 3.11 -/

/-- Classical solution predicate for the original delayed-diffusion Nicholson blowflies PDE
Eq. `(NDE1)` (`main.tex:145`):
`∂_t u(t, x) = ∂_x² u(t - τ₁, x) - δ u(t, x) + p u(t - τ₂, x) exp (-a u(t - τ₂, x))`
for all `(t, x) : ℝ × ℝ`. -/
def SolvesNDE1 (p δ a τ₁ τ₂ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ContDiff ℝ 1 (fun t : ℝ ↦ u t x)) ∧
    (∀ t : ℝ, ContDiff ℝ 2 (fun x : ℝ ↦ u t x)) ∧
    ∀ t x : ℝ,
      deriv (fun s : ℝ ↦ u s x) t =
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u (t - τ₁) z) y) x -
          δ * u t x + p * u (t - τ₂) x * Real.exp (-a * u (t - τ₂) x)

theorem solvesNDE1_def (p δ a τ₁ τ₂ : ℝ) (u : ℝ → ℝ → ℝ) :
    SolvesNDE1 p δ a τ₁ τ₂ u =
      ((∀ x : ℝ, ContDiff ℝ 1 (fun t : ℝ ↦ u t x)) ∧
        (∀ t : ℝ, ContDiff ℝ 2 (fun x : ℝ ↦ u t x)) ∧
        ∀ t x : ℝ,
          deriv (fun s : ℝ ↦ u s x) t =
            deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u (t - τ₁) z) y) x -
              δ * u t x + p * u (t - τ₂) x * Real.exp (-a * u (t - τ₂) x)) := by
  unfold SolvesNDE1
  rfl

@[simp]
theorem solvesNDE1_iff {p δ a τ₁ τ₂ : ℝ} {u : ℝ → ℝ → ℝ} :
    SolvesNDE1 p δ a τ₁ τ₂ u ↔
      (∀ x : ℝ, ContDiff ℝ 1 (fun t : ℝ ↦ u t x)) ∧
        (∀ t : ℝ, ContDiff ℝ 2 (fun x : ℝ ↦ u t x)) ∧
        ∀ t x : ℝ,
          deriv (fun s : ℝ ↦ u s x) t =
            deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u (t - τ₁) z) y) x -
              δ * u t x + p * u (t - τ₂) x * Real.exp (-a * u (t - τ₂) x) := by
  unfold SolvesNDE1
  exact Iff.rfl

/-- Any traveling-wave solution `IsTravelingWave P φ` of Eq. `(Wave1)` produces a classical
solution `u(t, x) = φ(x + P.c * t)` of the delayed-diffusion Nicholson PDE Eq. `(NDE1)`. -/
theorem isTravelingWave_solvesNDE1 (P : Params) {φ : ℝ → ℝ} (hφ : IsTravelingWave P φ) :
    SolvesNDE1 P.p P.δ P.a P.τ₁ P.τ₂ (fun t x ↦ φ (x + P.c * t)) := by
  rcases (isTravelingWave_iff.mp hφ) with ⟨hbc2, hwave, _, _, _, _⟩
  have hc2 : ContDiff ℝ 2 φ := hbc2.1
  have hc1 : ContDiff ℝ 1 φ := hc2.of_le (by norm_num)
  have hd_c1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hc2).2.2
  have hdiff1 : Differentiable ℝ φ := hc1.differentiable one_ne_zero
  have hdiff2 : Differentiable ℝ (deriv φ) := hd_c1.differentiable one_ne_zero
  refine ⟨fun x ↦ hc1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)),
    fun t ↦ hc2.comp (contDiff_id.add contDiff_const), fun t x ↦ ?_⟩
  have ht_deriv : deriv (fun s : ℝ ↦ φ (x + P.c * s)) t = P.c * deriv φ (x + P.c * t) := by
    have h_lin : HasDerivAt (fun s : ℝ ↦ x + P.c * s) P.c t := by
      simpa using ((hasDerivAt_id t).const_mul P.c).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x + P.c * s)) (deriv φ (x + P.c * t) * P.c) t :=
      (hdiff1 (x + P.c * t)).hasDerivAt.comp t h_lin
    rw [hcomp.deriv, mul_comm]
  have hx1_deriv : ∀ τ y : ℝ, deriv (fun z : ℝ ↦ φ (z + P.c * (t - τ))) y =
      deriv φ (y + P.c * (t - τ)) := fun τ y ↦ by
    have h_lin : HasDerivAt (fun z : ℝ ↦ z + P.c * (t - τ)) 1 y :=
      (hasDerivAt_id y).add_const _
    have hcomp : HasDerivAt (fun z : ℝ ↦ φ (z + P.c * (t - τ)))
        (deriv φ (y + P.c * (t - τ)) * 1) y :=
      (hdiff1 (y + P.c * (t - τ))).hasDerivAt.comp y h_lin
    simpa using hcomp.deriv
  have hx2_deriv : deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ φ (z + P.c * (t - P.τ₁))) y) x =
      deriv (deriv φ) (x + P.c * (t - P.τ₁)) := by
    rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ φ (z + P.c * (t - P.τ₁))) y) =
        fun y : ℝ ↦ deriv φ (y + P.c * (t - P.τ₁)) from funext (hx1_deriv P.τ₁)]
    have h_lin : HasDerivAt (fun y : ℝ ↦ y + P.c * (t - P.τ₁)) 1 x :=
      (hasDerivAt_id x).add_const _
    have hcomp := (hdiff2 (x + P.c * (t - P.τ₁))).hasDerivAt.comp x h_lin
    simpa [Function.comp_def] using hcomp.deriv
  set s : ℝ := x + P.c * t - P.r₁
  have hs1 : s + P.r₁ = x + P.c * t := by dsimp [s]; ring
  have hs2 : s + (P.r₁ - P.r₂) = x + P.c * (t - P.τ₂) := by
    dsimp [s]; rw [Params.r₂_def]; ring
  have hs_xx : s = x + P.c * (t - P.τ₁) := by
    dsimp [s]; rw [Params.r₁_def]; ring
  have hw := hwave s
  rw [nicholsonWaveEval_apply, hs1, hs2] at hw
  rw [ht_deriv, hx2_deriv, ← hs_xx]
  linarith

/-- Generalized traveling-wave existence down to the sharp threshold `c > 2√(p - δ)` (`1 < p / δ ≤
exp 1`, `a > 0`): for sufficiently small delays `τ₁, τ₂ > 0`, there exists a strictly positive
monotone $BC^2$ traveling wave `φ` solving Eq. `(Wave1)` and giving a classical solution
`u(t, x) = φ(x + c * t)` of Eq. `(NDE1)`. -/
theorem travelingWave_existence_above_threshold (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ)
    (ha : 0 < a) (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1)
    (hc : 2 * Real.sqrt (p - δ) < c) :
    ∃ T₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), τ₁ < T₀ → τ₂ < T₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      ∃ φ : ℝ → ℝ, IsTravelingWave P φ ∧ (∀ t : ℝ, 0 < φ t ∧ φ t ≤ P.Uₑ) ∧
        SolvesNDE1 P.p P.δ P.a P.τ₁ P.τ₂ (fun t x ↦ φ (x + P.c * t)) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
  obtain ⟨R₁, hR₁_pos, h_perron⟩ := theorem_3_5_quasi p δ a c hp hδ ha hgt hle hc_pos
  obtain ⟨R₂, hR₂_pos, h_upper⟩ := quasiUpperPhi_isWaveQuasiUpper_of_etaNu1 p δ a c hp hδ ha hgt
    hle hc
  obtain ⟨ε, hε_pos, γ, hγ_pos, R₃, hR₃_pos, h_lower⟩ :=
    altQuasiLower_isWaveQuasiLower_of_etaNu1 p δ a c hp hδ ha hgt hle hc
  set R₀ : ℝ := min R₁ (min R₂ R₃)
  have hR₀_pos : 0 < R₀ := lt_min hR₁_pos (lt_min hR₂_pos hR₃_pos)
  refine ⟨R₀ / c, div_pos hR₀_pos hc_pos, fun τ₁ τ₂ hτ₁ hτ₂ hτ₁_lt hτ₂_lt ↦ ?_⟩
  intro P
  have hr₁_lt : c * τ₁ < R₀ := (mul_lt_mul_of_pos_left hτ₁_lt hc_pos).trans_eq
    (mul_div_cancel₀ R₀ hc_pos.ne')
  have hr₂_lt : c * τ₂ < R₀ := (mul_lt_mul_of_pos_left hτ₂_lt hc_pos).trans_eq
    (mul_div_cancel₀ R₀ hc_pos.ne')
  have hr₁_1 : c * τ₁ < R₁ := lt_of_lt_of_le hr₁_lt (min_le_left _ _)
  have hr₁_2 : c * τ₁ < R₂ := lt_of_lt_of_le hr₁_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hr₂_2 : c * τ₂ < R₂ := lt_of_lt_of_le hr₂_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁_3 : c * τ₁ < R₃ := lt_of_lt_of_le hr₁_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hr₂_3 : c * τ₂ < R₃ := lt_of_lt_of_le hr₂_lt ((min_le_right _ _).trans (min_le_right _ _))
  rcases h_upper τ₁ τ₂ hτ₁ hτ₂ hr₁_2 hr₂_2 with ⟨hqu_hi, hΓ_hi⟩
  rcases h_lower τ₁ τ₂ hτ₁ hτ₂ hr₁_3 hr₂_3 with ⟨hql_lo, hmono_lo, hbd_lo⟩
  set η := etaNu1 P.c P.δ P.p P.r₁ P.r₂
  set φ_lo : ℝ → ℝ := altQuasiLower ε η γ
  set φ_hi : ℝ → ℝ := quasiUpperPhi P.Uₑ η
  have hΓ_hi' := mem_gammaProfile_iff.mp hΓ_hi
  have hpos_lo : ∃ t₀ : ℝ, 0 < φ_lo t₀ := ⟨0, (hbd_lo 0).1⟩
  have hsw : ∀ t : ℝ, 0 ≤ φ_lo t ∧ φ_lo t ≤ φ_hi t ∧ φ_hi t ≤ P.Uₑ := fun t ↦
    ⟨(hbd_lo t).1.le, (hbd_lo t).2, (hΓ_hi'.2.2.1 t).2⟩
  rcases h_perron τ₁ τ₂ hτ₁ hτ₂ hr₁_1 φ_lo φ_hi hql_lo hqu_hi hmono_lo hpos_lo
      hΓ_hi'.2.2.2.1 hsw with ⟨φ, hwave, hsand⟩
  exact ⟨φ, hwave, fun t ↦ ⟨lt_of_lt_of_le (hbd_lo t).1 (hsand t).1, (isTravelingWave_iff.mp
    hwave |>.2.2.2.1 t).2⟩, isTravelingWave_solvesNDE1 P hwave⟩

/-- Corollary 3.11 (`main.tex:388–390`): given `c > 2√p` (`1 < p / δ ≤ exp 1`, `a > 0`), for
sufficiently small delays `τ₁, τ₂ > 0`, Eq. `(Wave1)` and Eq. `(NDE1)` admit a strictly positive
monotone $BC^2$ traveling-wave solution `u(t, x) = φ(x + c * t)`. -/
theorem corollary_3_11 (p δ a c : ℝ) (hp : 0 < p) (hδ : 0 < δ) (ha : 0 < a)
    (hgt : 1 < p / δ) (hle : p / δ ≤ Real.exp 1) (hc : 2 * Real.sqrt p < c) :
    ∃ T₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), τ₁ < T₀ → τ₂ < T₀ →
      let P : Params :=
        { p := p, δ := δ, a := a, c := c, τ₁ := τ₁, τ₂ := τ₂, hp := hp, hδ := hδ, ha := ha,
          hc := lt_of_le_of_lt (by positivity) hc, hτ₁ := hτ₁, hτ₂ := hτ₂, h_ratio_gt := hgt,
          h_ratio_le := hle }
      ∃ φ : ℝ → ℝ, IsTravelingWave P φ ∧ (∀ t : ℝ, 0 < φ t ∧ φ t ≤ P.Uₑ) ∧
        SolvesNDE1 P.p P.δ P.a P.τ₁ P.τ₂ (fun t x ↦ φ (x + P.c * t)) := by
  have hc_sharp : 2 * Real.sqrt (p - δ) < c := by
    have hsq : Real.sqrt (p - δ) < Real.sqrt p :=
      Real.sqrt_lt_sqrt (sub_pos.mpr ((one_lt_div hδ).mp hgt)).le (by linarith)
    linarith
  exact travelingWave_existence_above_threshold p δ a c hp hδ ha hgt hle hc_sharp

/-- Joint intended-domain non-vacuity check for `corollary_3_11` on `sampleParams` parameters
(`p = 2, δ = 1, a = log 2, c = 3 > 2√2`). -/
theorem corollary_3_11_nonvacuity :
    ∃ T₀ > 0, ∀ (τ₁ τ₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂), τ₁ < T₀ → τ₂ < T₀ →
      let P : Params :=
        { p := sampleParams.p, δ := sampleParams.δ, a := sampleParams.a, c := sampleParams.c,
          τ₁ := τ₁, τ₂ := τ₂, hp := sampleParams.hp, hδ := sampleParams.hδ,
          ha := sampleParams.ha, hc := sampleParams.hc, hτ₁ := hτ₁, hτ₂ := hτ₂,
          h_ratio_gt := sampleParams.h_ratio_gt, h_ratio_le := sampleParams.h_ratio_le }
      ∃ φ : ℝ → ℝ, IsTravelingWave P φ ∧ (∀ t : ℝ, 0 < φ t ∧ φ t ≤ P.Uₑ) ∧
        SolvesNDE1 P.p P.δ P.a P.τ₁ P.τ₂ (fun t x ↦ φ (x + P.c * t)) := by
  have hc : 2 * Real.sqrt sampleParams.p < sampleParams.c := by
    change 2 * Real.sqrt 2 < (3 : ℝ)
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact corollary_3_11 sampleParams.p sampleParams.δ sampleParams.a sampleParams.c
    sampleParams.hp sampleParams.hδ sampleParams.ha sampleParams.h_ratio_gt
    sampleParams.h_ratio_le hc

end

end Papers.arxiv_2304_04847
