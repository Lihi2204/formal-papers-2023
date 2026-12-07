module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v2), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2304_00437.SemiDiscreteTVD
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Infinite-Lattice Semi-Discrete MUSCL–van Albada TVD Stability

Formalization of the infinite-lattice $\ell^1(\mathbb{Z})$ semi-discrete non-staggered MUSCL TVD
theory and central-upwind / Rusanov specializations from Section 3.2.2 of Lu and Tadmor
(arXiv:2304.00437v2):

1. **Infinite-lattice $\ell^1(\mathbb{Z})$ semi-discrete TVD stability and global ODE existence**:
   unconditional summability `summable_musclVanAlbada_tv_deriv`, exact summation-by-parts
   dissipation identity `tsum_musclVanAlbada_tv_deriv_eq`, nonpositivity
   `tsum_musclVanAlbada_tv_deriv_le_zero`, canonical $\ell^1(\mathbb{Z})$ forward-difference
   carrier `discreteDiffLp` and spatial difference operator `musclVanAlbadaRHSDiffLp`,
   dominated-convergence right-hand derivative of the $\ell^1(\mathbb{Z})$ norm, genuine
   infinite-lattice TVD stability `discreteTotalVariation_musclVanAlbada_antitone` (with no
   compact-support assumption), global $\ell^1(\mathbb{Z})$ ODE existence and TVD flow
   `exists_global_solution_musclVanAlbada`, and a non-constant nonlinear witness on `ℤ`.
2. **Central-upwind (KNP), Rusanov, and Section 2.2 `centralSemiDiscreteRHS` bridge**:
   periodic consistency `musclVanAlbadaRHSPeriodic_consistent`,
   semi-discrete TVD stability on both `ZMod N` and `ℤ` for `centralUpwindFlux` and `rusanovFlux`
   under wave-speed bounds $a^- \le f' \le a^+$ and $|f'| \le a$, and the explicit bridge from
   Section 2.2 `centralSemiDiscreteRHS` with constant speeds to `musclVanAlbadaRHS`
   (`centralSemiDiscreteRHS_const_speeds_muscl`, `centralSemiDiscreteRHS_const_speeds_rusanov`,
   `memℓp_one_centralSemiDiscreteRHS`,
   `discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone`,
   `discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone_of_add`,
   `exists_global_solution_centralSemiDiscrete_lp`,
   `exists_nonconstant_centralSemiDiscrete_tvd_witness`).

## Main declarations

- `Papers.arxiv_2304_00437`: `summable_musclVanAlbada_tv_deriv`,
  `tsum_musclVanAlbada_tv_deriv_eq`, `tsum_musclVanAlbada_tv_deriv_le_zero`,
  `tsum_musclVanAlbada_tv_deriv_le_zero_of_hasDerivAt`, `discreteDiffLp`, `discreteDiffLp_def`,
  `discreteDiffLp_apply`, `norm_discreteDiffLp`, `memℓp_one_musclVanAlbadaRHS`,
  `musclVanAlbadaRHSLp`, `musclVanAlbadaRHSLp_def`,
  `musclVanAlbadaRHSLp_apply`, `musclVanAlbadaRHSDiffLp`, `musclVanAlbadaRHSDiffLp_def`,
  `musclVanAlbadaRHSDiffLp_apply`, `discreteTotalVariation_musclVanAlbada_antitone`,
  `discreteTotalVariation_musclVanAlbada_antitone_of_hasDerivAt`, `hasBoundedDiscreteTV_add`,
  `discreteTotalVariation_musclVanAlbada_antitone_of_lpDeriv`,
  `exists_global_solution_musclVanAlbada`, `exists_nonconstant_musclVanAlbada_tvd_witness`,
  `musclVanAlbadaRHSPeriodic_consistent`,
  `periodicTotalVariation_centralUpwind_vanAlbada_antitone`,
  `periodicTotalVariation_rusanov_vanAlbada_antitone`,
  `tsum_centralUpwind_vanAlbada_tv_deriv_le_zero`, `tsum_rusanov_vanAlbada_tv_deriv_le_zero`,
  `discreteTotalVariation_centralUpwind_vanAlbada_antitone`,
  `discreteTotalVariation_rusanov_vanAlbada_antitone`,
  `centralSemiDiscreteRHS_const_speeds_muscl`, `centralSemiDiscreteRHS_const_speeds_rusanov`,
  `memℓp_one_centralSemiDiscreteRHS`,
  `discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone_of_add`,
  `discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone`,
  `exists_global_solution_centralSemiDiscrete_lp`,
  `exists_nonconstant_centralSemiDiscrete_tvd_witness`.

## Source correspondence

Corresponds to `Lu+Tadmor-VA_limiter-r.tex` (arXiv:2304.00437v2),
Section 2.2 and Section 3.2.2:
- Infinite-lattice semi-discrete TVD on `ℤ`: `summable_musclVanAlbada_tv_deriv`,
  `tsum_musclVanAlbada_tv_deriv_eq`, `tsum_musclVanAlbada_tv_deriv_le_zero`,
  `tsum_musclVanAlbada_tv_deriv_le_zero_of_hasDerivAt`,
  `discreteTotalVariation_musclVanAlbada_antitone`,
  `discreteTotalVariation_musclVanAlbada_antitone_of_hasDerivAt`, `hasBoundedDiscreteTV_add`,
  `discreteTotalVariation_musclVanAlbada_antitone_of_lpDeriv`,
  `exists_global_solution_musclVanAlbada`.
- Periodic flux consistency and central-upwind / Rusanov corollaries:
  `musclVanAlbadaRHSPeriodic_consistent`,
  `periodicTotalVariation_centralUpwind_vanAlbada_antitone`,
  `periodicTotalVariation_rusanov_vanAlbada_antitone`,
  `tsum_centralUpwind_vanAlbada_tv_deriv_le_zero`, `tsum_rusanov_vanAlbada_tv_deriv_le_zero`,
  `discreteTotalVariation_centralUpwind_vanAlbada_antitone`,
  `discreteTotalVariation_rusanov_vanAlbada_antitone`.
- Bridge from Section 2.2 `centralSemiDiscreteRHS` to Section 3.2.2 `musclVanAlbadaRHS` and
  `ℓ¹(ℤ)` TVD stability: `centralSemiDiscreteRHS_const_speeds_muscl`,
  `centralSemiDiscreteRHS_const_speeds_rusanov`, `memℓp_one_centralSemiDiscreteRHS`,
  `discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone_of_add`,
  `discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone`,
  `exists_global_solution_centralSemiDiscrete_lp`,
  `exists_nonconstant_centralSemiDiscrete_tvd_witness`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis (periodicTotalVariation)
open NumericalAnalysis.FiniteVolume

/-! ### 3. Infinite-Lattice `ℓ¹(ℤ)` Semi-Discrete TVD Stability and Global ODE Existence -/

section IntSemiDiscrete

private lemma summable_incC_mul_diff {F : ℝ → ℝ → ℝ} {L₁ : ℝ}
    (hLip : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    Summable (fun j : ℤ ↦ musclIncC F u j * (u (j + 1) - u j)) := by
  have hL₁ : 0 ≤ L₁ := by simpa using (abs_nonneg (F 1 0 - F 0 0)).trans (hLip 1 0 0)
  refine (hu.mul_left ((1 + Real.sqrt 2 / 2) * L₁)).of_norm_bounded fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_musclIncC_le hLip u j) (abs_nonneg _)

private lemma summable_incD_mul_diff {F : ℝ → ℝ → ℝ} {L₂ : ℝ}
    (hLip : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    Summable (fun j : ℤ ↦ musclIncD F u j * (u (j + 1) - u j)) := by
  have hL₂ : 0 ≤ L₂ := by simpa using (abs_nonneg (F 0 1 - F 0 0)).trans (hLip 0 1 0)
  refine (hu.mul_left ((1 + Real.sqrt 2 / 2) * L₂)).of_norm_bounded fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_musclIncD_le hLip u j) (abs_nonneg _)

private lemma summable_signed_of_summable {f : ℤ → ℝ} (hf : Summable f) {s : ℤ → ℝ}
    (hs : ∀ j, s j = 1 ∨ s j = -1) : Summable (fun j : ℤ ↦ s j * f j) := by
  refine hf.abs.of_norm_bounded fun j ↦ ?_
  rcases hs j with h | h <;> simp [h]

private lemma tsum_int_ibp_core {F : ℝ → ℝ → ℝ} (dx : ℝ) {u : ℤ → ℝ}
    (hC_sum : Summable (fun j : ℤ ↦ musclIncC F u j * (u (j + 1) - u j)))
    (hD_sum : Summable (fun j : ℤ ↦ musclIncD F u j * (u (j + 1) - u j)))
    {s : ℤ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hs_mul : ∀ j, s j * (u (j + 1) - u j) = |u (j + 1) - u j|) :
    Summable (fun j : ℤ ↦ s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j)) ∧
      (∑' j : ℤ, s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j)) =
        -(1 / dx) * ∑' j : ℤ, (1 - s (j - 1) * s j) *
          (musclIncC F u (j - 1) * |u j - u (j - 1)| +
            musclIncD F u j * |u (j + 1) - u j|) := by
  have hs_sq : ∀ j : ℤ, s j ^ 2 = 1 := fun j ↦ by rcases hs j with h | h <;> simp [h]
  have hC_pred_sum : Summable (fun j : ℤ ↦ musclIncC F u (j - 1) * (u j - u (j - 1))) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hC_sum).congr fun j ↦ by
      change musclIncC F u (j - 1) * (u (j - 1 + 1) - u (j - 1)) = _; rw [sub_add_cancel]
  have hD_succ_sum : Summable (fun j : ℤ ↦ musclIncD F u (j + 1) * (u (j + 1 + 1) - u (j + 1))) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hD_sum
  have h1 := (summable_signed_of_summable hD_succ_sum hs).mul_left (1 / dx)
  have h2 := (summable_signed_of_summable hC_sum hs).mul_left (1 / dx)
  have h3 := (summable_signed_of_summable hD_sum hs).mul_left (1 / dx)
  have h4 := (summable_signed_of_summable hC_pred_sum hs).mul_left (1 / dx)
  have hterm : ∀ j : ℤ,
      s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j) =
        (1 / dx) * (s j * (musclIncD F u (j + 1) * (u (j + 1 + 1) - u (j + 1)))) -
        (1 / dx) * (s j * (musclIncC F u j * (u (j + 1) - u j))) -
        (1 / dx) * (s j * (musclIncD F u j * (u (j + 1) - u j))) +
        (1 / dx) * (s j * (musclIncC F u (j - 1) * (u j - u (j - 1)))) := fun j ↦ by
    rw [musclVanAlbadaRHS_eq_incremental, musclVanAlbadaRHS_eq_incremental, add_sub_cancel_right]
    ring
  have hsum_lhs : Summable (fun j : ℤ ↦
      s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j)) := by
    simp_rw [hterm]; exact ((h1.sub h2).sub h3).add h4
  have h1' : Summable (fun j : ℤ ↦ s (j - 1) * (musclIncD F u j * (u (j + 1) - u j))) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.mpr
      (summable_signed_of_summable hD_succ_sum hs)).congr fun j ↦ by
        change s (j - 1) * (musclIncD F u (j - 1 + 1) * (u (j - 1 + 1 + 1) - u (j - 1 + 1))) = _
        rw [sub_add_cancel]
  have h2' : Summable (fun j : ℤ ↦ s (j - 1) * (musclIncC F u (j - 1) * (u j - u (j - 1)))) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.mpr
      (summable_signed_of_summable hC_sum hs)).congr fun j ↦ by
        change s (j - 1) * (musclIncC F u (j - 1) * (u (j - 1 + 1) - u (j - 1))) = _
        rw [sub_add_cancel]
  have h3' := summable_signed_of_summable hD_sum hs
  have h4' := summable_signed_of_summable hC_pred_sum hs
  have hshiftD : (∑' j : ℤ, s j * (musclIncD F u (j + 1) * (u (j + 1 + 1) - u (j + 1)))) =
      ∑' j : ℤ, s (j - 1) * (musclIncD F u j * (u (j + 1) - u j)) := by
    let gD : ℤ → ℝ := fun j ↦ s (j - 1) * (musclIncD F u j * (u (j + 1) - u j))
    refine (tsum_congr fun j ↦ ?_).trans ((Equiv.addRight (1 : ℤ)).tsum_eq gD)
    change _ = s (j + 1 - 1) * (musclIncD F u (j + 1) * (u (j + 1 + 1) - u (j + 1)))
    rw [add_sub_cancel_right]
  have hshiftC : (∑' j : ℤ, s j * (musclIncC F u j * (u (j + 1) - u j))) =
      ∑' j : ℤ, s (j - 1) * (musclIncC F u (j - 1) * (u j - u (j - 1))) := by
    let gC : ℤ → ℝ := fun j ↦ s (j - 1) * (musclIncC F u (j - 1) * (u j - u (j - 1)))
    refine (tsum_congr fun j ↦ ?_).trans ((Equiv.addRight (1 : ℤ)).tsum_eq gC)
    change _ = s (j + 1 - 1) * (musclIncC F u (j + 1 - 1) * (u (j + 1) - u (j + 1 - 1)))
    rw [add_sub_cancel_right]
  refine ⟨hsum_lhs, ?_⟩
  simp_rw [hterm]
  rw [((h1.sub h2).sub h3).tsum_add h4, (h1.sub h2).tsum_sub h3, h1.tsum_sub h2]
  simp_rw [tsum_mul_left]
  rw [hshiftD, hshiftC,
    show (1 / dx) * ∑' j : ℤ, s (j - 1) * (musclIncD F u j * (u (j + 1) - u j)) -
        (1 / dx) * ∑' j : ℤ, s (j - 1) * (musclIncC F u (j - 1) * (u j - u (j - 1))) -
        (1 / dx) * ∑' j : ℤ, s j * (musclIncD F u j * (u (j + 1) - u j)) +
        (1 / dx) * ∑' j : ℤ, s j * (musclIncC F u (j - 1) * (u j - u (j - 1))) =
      -(1 / dx) * (-((∑' j : ℤ, s (j - 1) * (musclIncD F u j * (u (j + 1) - u j))) -
        (∑' j : ℤ, s (j - 1) * (musclIncC F u (j - 1) * (u j - u (j - 1)))) -
        (∑' j : ℤ, s j * (musclIncD F u j * (u (j + 1) - u j))) +
        (∑' j : ℤ, s j * (musclIncC F u (j - 1) * (u j - u (j - 1)))))) by ring,
    ← h1'.tsum_sub h2', ← (h1'.sub h2').tsum_sub h3', ← ((h1'.sub h2').sub h3').tsum_add h4',
    ← tsum_neg]
  congr 1
  exact tsum_congr fun j ↦ (arxiv_2304_00437.ibp_pointwise_identity (hs_sq (j - 1)) (hs_sq j)
    (by simpa [sub_add_cancel] using hs_mul (j - 1)) (hs_mul j)).symm

/-- Summability of the signed forward-difference time derivative series on `ℤ` for any profile
`u` of bounded discrete total variation and Lipschitz numerical flux `F`. -/
theorem summable_musclVanAlbada_tv_deriv {F : ℝ → ℝ → ℝ} {dx L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) {s : ℤ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hs_mul : ∀ j, s j * (u (j + 1) - u j) = |u (j + 1) - u j|) :
    Summable (fun j : ℤ ↦ s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j)) :=
  (tsum_int_ibp_core dx (summable_incC_mul_diff hLip₁ hu) (summable_incD_mul_diff hLip₂ hu)
    hs hs_mul).1

/-- Exact infinite-lattice summation-by-parts identity for the semi-discrete MUSCL–van Albada
total-variation derivative on `ℤ`. -/
theorem tsum_musclVanAlbada_tv_deriv_eq {F : ℝ → ℝ → ℝ} {dx L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) {s : ℤ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hs_mul : ∀ j, s j * (u (j + 1) - u j) = |u (j + 1) - u j|) :
    (∑' j : ℤ, s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j)) =
      -(1 / dx) * ∑' j : ℤ, (1 - s (j - 1) * s j) *
        (musclIncC F u (j - 1) * |u j - u (j - 1)| + musclIncD F u j * |u (j + 1) - u j|) :=
  (tsum_int_ibp_core dx (summable_incC_mul_diff hLip₁ hu) (summable_incD_mul_diff hLip₂ hu)
    hs hs_mul).2

/-- Infinite-lattice semi-discrete TV dissipation on `ℤ` for `0 < dx`, bounded-TV data `u`, and
a Lipschitz monotone-antitone numerical flux `F`. -/
theorem tsum_musclVanAlbada_tv_deriv_le_zero {F : ℝ → ℝ → ℝ} {dx L₁ L₂ : ℝ} (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) {s : ℤ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hs_mul : ∀ j, s j * (u (j + 1) - u j) = |u (j + 1) - u j|) :
    (∑' j : ℤ, s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j)) ≤ 0 := by
  rw [tsum_musclVanAlbada_tv_deriv_eq hLip₁ hLip₂ hu hs hs_mul]
  have hsum_nn : 0 ≤ ∑' j : ℤ, (1 - s (j - 1) * s j) *
      (musclIncC F u (j - 1) * |u j - u (j - 1)| + musclIncD F u j * |u (j + 1) - u j|) := by
    refine tsum_nonneg fun j ↦ mul_nonneg ?_ (add_nonneg
      (mul_nonneg (musclIncC_nonneg hF_mono _ _) (abs_nonneg _))
      (mul_nonneg (musclIncD_nonneg hF_anti _ _) (abs_nonneg _)))
    rcases hs (j - 1) with h1 | h1 <;> rcases hs j with h2 | h2 <;> norm_num [h1, h2]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hsum_nn

/-- Partial-derivative form of `tsum_musclVanAlbada_tv_deriv_le_zero` matching
$\partial_u F \ge 0$ and $\partial_v F \le 0$. -/
theorem tsum_musclVanAlbada_tv_deriv_le_zero_of_hasDerivAt {F Fu Fv : ℝ → ℝ → ℝ}
    {dx L₁ L₂ : ℝ} (hdx : 0 < dx)
    (hFu : ∀ w v, HasDerivAt (fun x ↦ F x v) (Fu w v) w ∧ 0 ≤ Fu w v)
    (hFv : ∀ x w, HasDerivAt (fun y ↦ F x y) (Fv x w) w ∧ Fv x w ≤ 0)
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) {s : ℤ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hs_mul : ∀ j, s j * (u (j + 1) - u j) = |u (j + 1) - u j|) :
    (∑' j : ℤ, s j * (musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j)) ≤ 0 :=
  tsum_musclVanAlbada_tv_deriv_le_zero hdx
    (fun v ↦ monotone_of_hasDerivAt_nonneg (fun w ↦ (hFu w v).1) (fun w ↦ (hFu w v).2))
    (fun x ↦ antitone_of_hasDerivAt_nonpos (fun w ↦ (hFv x w).1) (fun w ↦ (hFv x w).2))
    hLip₁ hLip₂ hu hs hs_mul

/-- The forward-difference sequence `j ↦ u (j + 1) - u j` viewed as an element of `ℓ¹(ℤ)` for any
profile `u : ℤ → ℝ` with `HasBoundedDiscreteTV u`. -/
noncomputable def discreteDiffLp (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) :
    lp (fun _ : ℤ ↦ ℝ) 1 :=
  ⟨fun j ↦ u (j + 1) - u j, memℓp_gen (by simpa [Real.norm_eq_abs] using hu)⟩

theorem discreteDiffLp_def (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) :
    (discreteDiffLp u hu : ℤ → ℝ) = fun j ↦ u (j + 1) - u j := rfl

@[simp, grind =] theorem discreteDiffLp_apply (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) (j : ℤ) :
    discreteDiffLp u hu j = u (j + 1) - u j := rfl

/-- The `ℓ¹(ℤ)` norm of `discreteDiffLp u hu` equals `discreteTotalVariation u`. -/
theorem norm_discreteDiffLp (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) :
    ‖discreteDiffLp u hu‖ = discreteTotalVariation u := by
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  rw [lp.norm_eq_tsum_rpow h1, discreteTotalVariation_def]
  simp [discreteDiffLp_apply, Real.norm_eq_abs]

/-- Membership in `ℓ¹(ℤ)` of `musclVanAlbadaRHS F dx u` whenever `F` is Lipschitz in both
arguments and `HasBoundedDiscreteTV u`. -/
theorem memℓp_one_musclVanAlbadaRHS {F : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (dx : ℝ) {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    Memℓp (musclVanAlbadaRHS F dx u) 1 := by
  have hC : Summable (fun j : ℤ ↦ |musclIncC F u (j - 1) * (u j - u (j - 1))|) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.mpr (summable_incC_mul_diff hLip₁ hu).abs).congr
      fun j ↦ by
        change |musclIncC F u (j - 1) * (u (j - 1 + 1) - u (j - 1))| = _
        rw [sub_add_cancel]
  have hD : Summable (fun j : ℤ ↦ |musclIncD F u j * (u (j + 1) - u j)|) :=
    (summable_incD_mul_diff hLip₂ hu).abs
  have hdom : Summable (fun j : ℤ ↦ |1 / dx| *
      (|musclIncC F u (j - 1) * (u j - u (j - 1))| + |musclIncD F u j * (u (j + 1) - u j)|)) :=
    (hC.add hD).mul_left |1 / dx|
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  refine hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ ?_
  rw [musclVanAlbadaRHS_eq_incremental,
    show -(1 / dx) * musclIncC F u (j - 1) * (u j - u (j - 1)) +
        (1 / dx) * musclIncD F u j * (u (j + 1) - u j) =
      (1 / dx) * (-(musclIncC F u (j - 1) * (u j - u (j - 1))) +
        musclIncD F u j * (u (j + 1) - u j)) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa [abs_neg] using
    abs_add_le (-(musclIncC F u (j - 1) * (u j - u (j - 1)))) (musclIncD F u j * (u (j + 1) - u j))

/-- The semi-discrete MUSCL–van Albada operator `musclVanAlbadaRHS F dx u` viewed as an element
of `ℓ¹(ℤ)` whenever `F` is Lipschitz in both arguments and `HasBoundedDiscreteTV u`. -/
noncomputable def musclVanAlbadaRHSLp {F : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (dx : ℝ) (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) : lp (fun _ : ℤ ↦ ℝ) 1 :=
  ⟨musclVanAlbadaRHS F dx u, memℓp_one_musclVanAlbadaRHS hLip₁ hLip₂ dx hu⟩

theorem musclVanAlbadaRHSLp_def {F : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (dx : ℝ) (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) :
    (musclVanAlbadaRHSLp hLip₁ hLip₂ dx u hu : ℤ → ℝ) = musclVanAlbadaRHS F dx u := rfl

@[simp, grind =] theorem musclVanAlbadaRHSLp_apply {F : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (dx : ℝ) (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) (j : ℤ) :
    musclVanAlbadaRHSLp hLip₁ hLip₂ dx u hu j = musclVanAlbadaRHS F dx u j := rfl

/-- The spatial forward difference of the MUSCL–van Albada operator,
`j ↦ musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j`, viewed as an element of
`ℓ¹(ℤ)`. -/
noncomputable def musclVanAlbadaRHSDiffLp {F : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (dx : ℝ) (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) : lp (fun _ : ℤ ↦ ℝ) 1 :=
  discreteDiffLp (musclVanAlbadaRHS F dx u)
    (lp.hasBoundedDiscreteTV (musclVanAlbadaRHSLp hLip₁ hLip₂ dx u hu))

theorem musclVanAlbadaRHSDiffLp_def {F : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (dx : ℝ) (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) :
    (musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx u hu : ℤ → ℝ) =
      fun j ↦ musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j := rfl

@[simp, grind =] theorem musclVanAlbadaRHSDiffLp_apply {F : ℝ → ℝ → ℝ} {L₁ L₂ : ℝ}
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (dx : ℝ) (u : ℤ → ℝ) (hu : HasBoundedDiscreteTV u) (j : ℤ) :
    musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx u hu j =
      musclVanAlbadaRHS F dx u (j + 1) - musclVanAlbadaRHS F dx u j := rfl

private lemma norm_lp_one_eq_tsum (x : lp (fun _ : ℤ ↦ ℝ) 1) : ‖x‖ = ∑' j : ℤ, |x j| := by
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  rw [lp.norm_eq_tsum_rpow h1]; simp [Real.norm_eq_abs]

private lemma summable_abs_lp_one (x : lp (fun _ : ℤ ↦ ℝ) 1) : Summable (fun j : ℤ ↦ |x j|) := by
  simpa [Real.norm_eq_abs] using (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ENNReal).toReal)

private lemma hasDerivWithinAt_norm_lp_one {g : ℝ → lp (fun _ : ℤ ↦ ℝ) 1}
    {g' : lp (fun _ : ℤ ↦ ℝ) 1} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivWithinAt (fun τ ↦ ‖g τ‖)
      (∑' j : ℤ, arxiv_2304_00437.tvRightSign (g t j) (g' j) * g' j) (Set.Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hray_pt : ∀ j : ℤ,
      Filter.Tendsto (fun τ : ℝ ↦ (|g t j + (τ - t) * g' j| - |g t j|) / (τ - t))
        (nhdsWithin t (Set.Ici t \ {t}))
        (nhds (arxiv_2304_00437.tvRightSign (g t j) (g' j) * g' j)) := by
    intro j
    have hlin : HasDerivWithinAt (fun τ : ℝ ↦ g t j + (τ - t) * g' j) (g' j) (Set.Ici t) t := by
      have h1 := ((hasDerivAt_id t).sub_const t).mul_const (g' j)
      simpa using (h1.const_add (g t j)).hasDerivWithinAt
    have habs : Filter.Tendsto (slope (fun τ ↦ |g t j + (τ - t) * g' j|) t)
        (nhdsWithin t (Set.Ici t \ {t}))
        (nhds (arxiv_2304_00437.tvRightSign (g t j) (g' j) * g' j)) := by
      simpa using hasDerivWithinAt_iff_tendsto_slope.mp
        (arxiv_2304_00437.hasDerivWithinAt_abs_of_hasDerivWithinAt_Ici hlin)
    exact habs.congr fun τ ↦ by simp [slope_def_field]
  have hray_dom : ∀ᶠ τ in nhdsWithin t (Set.Ici t \ {t}), ∀ j : ℤ,
      ‖(|g t j + (τ - t) * g' j| - |g t j|) / (τ - t)‖ ≤ |g' j| := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ j
    have hpos : 0 < τ - t := sub_pos.mpr (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have htri : |(|g t j + (τ - t) * g' j| - |g t j|)| ≤ |(τ - t) * g' j| := by
      simpa [add_sub_cancel_left] using abs_abs_sub_abs_le (g t j + (τ - t) * g' j) (g t j)
    simpa [abs_mul, abs_of_pos hpos, mul_comm] using htri
  have hray_sum : Filter.Tendsto
      (fun τ : ℝ ↦ ∑' j : ℤ, (|g t j + (τ - t) * g' j| - |g t j|) / (τ - t))
      (nhdsWithin t (Set.Ici t \ {t}))
      (nhds (∑' j : ℤ, arxiv_2304_00437.tvRightSign (g t j) (g' j) * g' j)) :=
    tendsto_tsum_of_dominated_convergence (summable_abs_lp_one g') hray_pt hray_dom
  have hray_eq : ∀ᶠ τ in nhdsWithin t (Set.Ici t \ {t}),
      (‖g t + (τ - t) • g'‖ - ‖g t‖) / (τ - t) =
        ∑' j : ℤ, (|g t j + (τ - t) * g' j| - |g t j|) / (τ - t) := by
    filter_upwards [self_mem_nhdsWithin] with τ _
    rw [norm_lp_one_eq_tsum, norm_lp_one_eq_tsum,
      ← (summable_abs_lp_one (g t + (τ - t) • g')).tsum_sub (summable_abs_lp_one (g t)),
      ← tsum_div_const]
    exact tsum_congr fun j ↦ rfl
  have hray : Filter.Tendsto (fun τ : ℝ ↦ (‖g t + (τ - t) • g'‖ - ‖g t‖) / (τ - t))
      (nhdsWithin t (Set.Ici t \ {t}))
      (nhds (∑' j : ℤ, arxiv_2304_00437.tvRightSign (g t j) (g' j) * g' j)) :=
    hray_sum.congr' (hray_eq.mono fun _ h ↦ h.symm)
  have hrem_slope : Filter.Tendsto (fun τ : ℝ ↦ ‖slope g t τ - g'‖)
      (nhdsWithin t (Set.Ici t \ {t})) (nhds 0) := by
    have h1 := ((hasDerivWithinAt_iff_tendsto_slope.mp
      (hg.hasDerivWithinAt (s := Set.Ici t))).sub_const g').norm
    simpa [sub_self, norm_zero] using h1
  have hdiff_zero : Filter.Tendsto
      (fun τ : ℝ ↦ slope (fun s ↦ ‖g s‖) t τ - (‖g t + (τ - t) • g'‖ - ‖g t‖) / (τ - t))
      (nhdsWithin t (Set.Ici t \ {t})) (nhds 0) := by
    refine squeeze_zero_norm' ?_ hrem_slope
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hpos : 0 < τ - t := sub_pos.mpr (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
    rw [Real.norm_eq_abs, slope_def_field, ← sub_div,
      show (‖g τ‖ - ‖g t‖) - (‖g t + (τ - t) • g'‖ - ‖g t‖) = ‖g τ‖ - ‖g t + (τ - t) • g'‖ by
        ring, abs_div, abs_of_pos hpos, slope_def_module]
    calc |‖g τ‖ - ‖g t + (τ - t) • g'‖| / (τ - t)
        ≤ ‖g τ - (g t + (τ - t) • g')‖ / (τ - t) :=
          div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hpos.le
      _ = ‖(τ - t)⁻¹ • (g τ - g t) - g'‖ := by
          have heq : (τ - t)⁻¹ • (g τ - (g t + (τ - t) • g')) =
              (τ - t)⁻¹ • (g τ - g t) - g' := by
            rw [sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ hpos.ne']
          rw [← heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div]
      _ = ‖(τ - t)⁻¹ • (g τ -ᵥ g t) - g'‖ := rfl
  have hadd := hdiff_zero.add hray
  simpa [zero_add, sub_add_cancel] using hadd

/-- Semi-discrete TVD stability on `ℤ` for any `ℓ¹(ℤ)`-differentiable solution of the
MUSCL–van Albada forward-difference ODE with a Lipschitz, monotone-antitone numerical flux `F`. -/
theorem discreteTotalVariation_musclVanAlbada_antitone {F : ℝ → ℝ → ℝ} {dx L₁ L₂ t₀ t₁ : ℝ}
    (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u : ℝ → ℤ → ℝ} (hu : ∀ t, HasBoundedDiscreteTV (u t))
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ discreteDiffLp (u τ) (hu τ))
        (musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx (u t) (hu t)) t)
    (ht : t₀ ≤ t₁) :
    discreteTotalVariation (u t₁) ≤ discreteTotalVariation (u t₀) := by
  have htv_eq : (fun τ ↦ discreteTotalVariation (u τ)) = fun τ ↦ ‖discreteDiffLp (u τ) (hu τ)‖ :=
    funext fun τ ↦ (norm_discreteDiffLp (u τ) (hu τ)).symm
  rw [show discreteTotalVariation (u t₁) = ‖discreteDiffLp (u t₁) (hu t₁)‖ from
      (norm_discreteDiffLp (u t₁) (hu t₁)).symm,
    show discreteTotalVariation (u t₀) = ‖discreteDiffLp (u t₀) (hu t₀)‖ from
      (norm_discreteDiffLp (u t₀) (hu t₀)).symm]
  have hcont : ContinuousOn (fun τ ↦ ‖discreteDiffLp (u τ) (hu τ)‖) (Set.Icc t₀ t₁) :=
    fun t ht_mem ↦ ((hode t ht_mem).continuousAt.norm).continuousWithinAt
  refine arxiv_2304_00437.antitone_of_nonpos_right_deriv ht hcont fun t ht_mem ↦ ?_
  have ht_icc : t ∈ Set.Icc t₀ t₁ := Set.Ico_subset_Icc_self ht_mem
  have hderiv := hasDerivWithinAt_norm_lp_one (hode t ht_icc)
  refine ⟨_, ?_, hderiv⟩
  have hle := tsum_musclVanAlbada_tv_deriv_le_zero hdx hF_mono hF_anti hLip₁ hLip₂ (hu t)
    (s := fun j ↦ arxiv_2304_00437.tvRightSign (u t (j + 1) - u t j)
      (musclVanAlbadaRHS F dx (u t) (j + 1) - musclVanAlbadaRHS F dx (u t) j))
    (fun j ↦ arxiv_2304_00437.tvRightSign_eq_one_or_neg_one _ _)
    (fun j ↦ arxiv_2304_00437.tvRightSign_mul_self _ _)
  simpa [discreteDiffLp_apply, musclVanAlbadaRHSDiffLp_apply] using hle

/-- Partial-derivative form of `discreteTotalVariation_musclVanAlbada_antitone` matching
$\partial_u F \ge 0$ and $\partial_v F \le 0$. -/
theorem discreteTotalVariation_musclVanAlbada_antitone_of_hasDerivAt {F Fu Fv : ℝ → ℝ → ℝ}
    {dx L₁ L₂ t₀ t₁ : ℝ} (hdx : 0 < dx)
    (hFu : ∀ w v, HasDerivAt (fun x ↦ F x v) (Fu w v) w ∧ 0 ≤ Fu w v)
    (hFv : ∀ x w, HasDerivAt (fun y ↦ F x y) (Fv x w) w ∧ Fv x w ≤ 0)
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u : ℝ → ℤ → ℝ} (hu : ∀ t, HasBoundedDiscreteTV (u t))
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ discreteDiffLp (u τ) (hu τ))
        (musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx (u t) (hu t)) t)
    (ht : t₀ ≤ t₁) :
    discreteTotalVariation (u t₁) ≤ discreteTotalVariation (u t₀) :=
  discreteTotalVariation_musclVanAlbada_antitone hdx
    (fun v ↦ monotone_of_hasDerivAt_nonneg (fun w ↦ (hFu w v).1) (fun w ↦ (hFu w v).2))
    (fun x ↦ antitone_of_hasDerivAt_nonpos (fun w ↦ (hFv x w).1) (fun w ↦ (hFv x w).2))
    hLip₁ hLip₂ hu hode ht

/-- Sum of two profiles of bounded discrete total variation has bounded discrete total variation. -/
theorem hasBoundedDiscreteTV_add {u v : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) (hv : HasBoundedDiscreteTV v) :
    HasBoundedDiscreteTV (fun j ↦ u j + v j) :=
  (hu.add hv).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ by
    rw [show u (j + 1) + v (j + 1) - (u j + v j) = (u (j + 1) - u j) + (v (j + 1) - v j) by ring]
    exact abs_add_le _ _

private lemma lp_one_tsum_shift_eq (x : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    (∑' j : ℤ, |x (j + k)|) = ‖x‖ := by
  rw [norm_lp_one_eq_tsum]; exact (Equiv.addRight k).tsum_eq (fun j ↦ |x j|)

private lemma lp_one_summable_shift (x : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    Summable (fun j : ℤ ↦ |x (j + k)|) :=
  (Equiv.addRight k).summable_iff.mpr (summable_abs_lp_one x)

private noncomputable def lpOneEvalCLM (j : ℤ) : lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul]; exact lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0) x j

private noncomputable def lpOneDiffCLM : lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ discreteDiffLp x (lp.hasBoundedDiscreteTV x)
      map_add' := fun x y ↦ lp.ext <| funext fun j ↦ by
        simp only [discreteDiffLp_apply, lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c x ↦ lp.ext <| funext fun j ↦ by
        simp only [discreteDiffLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
    2 fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_discreteDiffLp]
      exact lp.discreteTotalVariation_le_two_mul_norm x

private lemma lipschitzWith_musclVanAlbadaRHSLp_add {F : ℝ → ℝ → ℝ} {dx L₁ L₂ : ℝ}
    (hdx : dx ≠ 0)
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀) :
    LipschitzWith ((2 / |dx|) * (L₁ + L₂) * (1 + 2 * Real.sqrt 2)).toNNReal
      (fun w : lp (fun _ : ℤ ↦ ℝ) 1 ↦
        musclVanAlbadaRHSLp hLip₁ hLip₂ dx (fun j ↦ u₀ j + w j)
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV w))) := by
  have hL₁ : 0 ≤ L₁ := by simpa using (abs_nonneg (F 1 0 - F 0 0)).trans (hLip₁ 1 0 0)
  have hL₂ : 0 ≤ L₂ := by simpa using (abs_nonneg (F 0 1 - F 0 0)).trans (hLip₂ 0 1 0)
  have hK_nn : 0 ≤ (2 / |dx|) * (L₁ + L₂) * (1 + 2 * Real.sqrt 2) := by positivity
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK_nn, norm_lp_one_eq_tsum]
  set d : lp (fun _ : ℤ ↦ ℝ) 1 := w₁ - w₂
  let u₁ : ℤ → ℝ := fun j ↦ u₀ j + w₁ j
  let u₂ : ℤ → ℝ := fun j ↦ u₀ j + w₂ j
  have hd_eq : ∀ k : ℤ, u₁ k - u₂ k = d k := fun k ↦ by
    change (u₀ k + w₁ k) - (u₀ k + w₂ k) = w₁ k - w₂ k
    ring
  have hslope : ∀ k : ℤ, |vanAlbadaSlope u₁ k - vanAlbadaSlope u₂ k| ≤
      Real.sqrt 2 * (|d (k + (-1))| + 2 * |d k| + |d (k + 1)|) := fun k ↦ by
    rw [vanAlbadaSlope_def, vanAlbadaSlope_def]
    have h1 : |(u₁ k - u₁ (k - 1)) - (u₂ k - u₂ (k - 1))| ≤ |d k| + |d (k + (-1))| := by
      rw [show (u₁ k - u₁ (k - 1)) - (u₂ k - u₂ (k - 1)) =
        (u₁ k - u₂ k) - (u₁ (k - 1) - u₂ (k - 1)) by ring, hd_eq, hd_eq, sub_eq_add_neg]
      exact abs_sub (d k) (d (k + (-1)))
    have h2 : |(u₁ (k + 1) - u₁ k) - (u₂ (k + 1) - u₂ k)| ≤ |d (k + 1)| + |d k| := by
      rw [show (u₁ (k + 1) - u₁ k) - (u₂ (k + 1) - u₂ k) =
        (u₁ (k + 1) - u₂ (k + 1)) - (u₁ k - u₂ k) by ring, hd_eq, hd_eq]
      exact abs_sub (d (k + 1)) (d k)
    calc |vanAlbada (u₁ k - u₁ (k - 1)) (u₁ (k + 1) - u₁ k) -
            vanAlbada (u₂ k - u₂ (k - 1)) (u₂ (k + 1) - u₂ k)|
        ≤ Real.sqrt 2 * (|(u₁ k - u₁ (k - 1)) - (u₂ k - u₂ (k - 1))| +
            |(u₁ (k + 1) - u₁ k) - (u₂ (k + 1) - u₂ k)|) := abs_vanAlbada_sub_le _ _ _ _
      _ ≤ Real.sqrt 2 * ((|d k| + |d (k + (-1))|) + (|d (k + 1)| + |d k|)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * (|d (k + (-1))| + 2 * |d k| + |d (k + 1)|) := by ring
  have hhalf : ∀ x : ℝ, |(1 / 2 : ℝ) * x| = (1 / 2 : ℝ) * |x| := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hL : ∀ k : ℤ, |musclReconLeftState u₁ (vanAlbadaSlope u₁) k -
      musclReconLeftState u₂ (vanAlbadaSlope u₂) k| ≤
      |d k| + (Real.sqrt 2 / 2) * (|d (k + (-1))| + 2 * |d k| + |d (k + 1)|) := fun k ↦ by
    rw [musclReconLeftState_def, musclReconLeftState_def,
      show (u₁ k + (1 / 2 : ℝ) * vanAlbadaSlope u₁ k) -
        (u₂ k + (1 / 2 : ℝ) * vanAlbadaSlope u₂ k) =
        (u₁ k - u₂ k) + (1 / 2 : ℝ) * (vanAlbadaSlope u₁ k - vanAlbadaSlope u₂ k) by ring, hd_eq]
    have htri := (abs_add_le (d k)
      ((1 / 2 : ℝ) * (vanAlbadaSlope u₁ k - vanAlbadaSlope u₂ k))).trans_eq (by rw [hhalf])
    linarith [hslope k]
  have hR : ∀ k : ℤ, |musclReconRightState u₁ (vanAlbadaSlope u₁) k -
      musclReconRightState u₂ (vanAlbadaSlope u₂) k| ≤
      |d (k + 1)| + (Real.sqrt 2 / 2) * (|d k| + 2 * |d (k + 1)| + |d (k + 2)|) := fun k ↦ by
    rw [musclReconRightState_def, musclReconRightState_def,
      show (u₁ (k + 1) - (1 / 2 : ℝ) * vanAlbadaSlope u₁ (k + 1)) -
        (u₂ (k + 1) - (1 / 2 : ℝ) * vanAlbadaSlope u₂ (k + 1)) =
        (u₁ (k + 1) - u₂ (k + 1)) -
          (1 / 2 : ℝ) * (vanAlbadaSlope u₁ (k + 1) - vanAlbadaSlope u₂ (k + 1)) by ring, hd_eq]
    have htri := (abs_sub (d (k + 1))
      ((1 / 2 : ℝ) * (vanAlbadaSlope u₁ (k + 1) - vanAlbadaSlope u₂ (k + 1)))).trans_eq
      (by rw [hhalf])
    have hs := hslope (k + 1)
    rw [show k + 1 + (-1 : ℤ) = k by omega, show k + 1 + 1 = k + 2 by omega] at hs
    linarith
  let gF : ℤ → ℝ := fun k ↦
    L₁ * (|d k| + (Real.sqrt 2 / 2) * (|d (k + (-1))| + 2 * |d k| + |d (k + 1)|)) +
    L₂ * (|d (k + 1)| + (Real.sqrt 2 / 2) * (|d k| + 2 * |d (k + 1)| + |d (k + 2)|))
  have hF : ∀ k : ℤ,
      |F (musclReconLeftState u₁ (vanAlbadaSlope u₁) k)
          (musclReconRightState u₁ (vanAlbadaSlope u₁) k) -
        F (musclReconLeftState u₂ (vanAlbadaSlope u₂) k)
          (musclReconRightState u₂ (vanAlbadaSlope u₂) k)| ≤ gF k := fun k ↦ by
    set a₁ := musclReconLeftState u₁ (vanAlbadaSlope u₁) k
    set b₁ := musclReconRightState u₁ (vanAlbadaSlope u₁) k
    set a₂ := musclReconLeftState u₂ (vanAlbadaSlope u₂) k
    set b₂ := musclReconRightState u₂ (vanAlbadaSlope u₂) k
    have htri : |F a₁ b₁ - F a₂ b₂| ≤ |F a₁ b₁ - F a₂ b₁| + |F a₂ b₁ - F a₂ b₂| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (F a₁ b₁ - F a₂ b₁) (F a₂ b₁ - F a₂ b₂)
    exact htri.trans (add_le_add ((hLip₁ a₁ a₂ b₁).trans (mul_le_mul_of_nonneg_left (hL k) hL₁))
      ((hLip₂ a₂ b₁ b₂).trans (mul_le_mul_of_nonneg_left (hR k) hL₂)))
  have hgF_sum : Summable gF := by
    have s0 : Summable (fun k : ℤ ↦ |d k|) := summable_abs_lp_one d
    have sm1 := lp_one_summable_shift d (-1)
    have s1 := lp_one_summable_shift d 1
    have s2 := lp_one_summable_shift d 2
    exact ((s0.add (((sm1.add (s0.mul_left 2)).add s1).mul_left (Real.sqrt 2 / 2))).mul_left L₁).add
      ((s1.add (((s0.add (s1.mul_left 2)).add s2).mul_left (Real.sqrt 2 / 2))).mul_left L₂)
  have hgF_tsum : (∑' k : ℤ, gF k) = (L₁ + L₂) * (1 + 2 * Real.sqrt 2) * ‖d‖ := by
    have s0 : Summable (fun k : ℤ ↦ |d k|) := summable_abs_lp_one d
    have sm1 := lp_one_summable_shift d (-1)
    have s1 := lp_one_summable_shift d 1
    have s2 := lp_one_summable_shift d 2
    have hL1_sum : (∑' k : ℤ, (|d k| + (Real.sqrt 2 / 2) *
        (|d (k + (-1))| + 2 * |d k| + |d (k + 1)|))) = (1 + 2 * Real.sqrt 2) * ‖d‖ := by
      rw [s0.tsum_add (((sm1.add (s0.mul_left 2)).add s1).mul_left _), tsum_mul_left,
        (sm1.add (s0.mul_left 2)).tsum_add s1, sm1.tsum_add (s0.mul_left 2), tsum_mul_left,
        ← norm_lp_one_eq_tsum d, lp_one_tsum_shift_eq d (-1), lp_one_tsum_shift_eq d 1]
      ring
    have hL2_sum : (∑' k : ℤ, (|d (k + 1)| + (Real.sqrt 2 / 2) *
        (|d k| + 2 * |d (k + 1)| + |d (k + 2)|))) = (1 + 2 * Real.sqrt 2) * ‖d‖ := by
      rw [s1.tsum_add (((s0.add (s1.mul_left 2)).add s2).mul_left _), tsum_mul_left,
        (s0.add (s1.mul_left 2)).tsum_add s2, s0.tsum_add (s1.mul_left 2), tsum_mul_left,
        ← norm_lp_one_eq_tsum d, lp_one_tsum_shift_eq d 1, lp_one_tsum_shift_eq d 2]
      ring
    rw [((s0.add (((sm1.add (s0.mul_left 2)).add s1).mul_left _)).mul_left L₁).tsum_add
        ((s1.add (((s0.add (s1.mul_left 2)).add s2).mul_left _)).mul_left L₂),
      tsum_mul_left, tsum_mul_left, hL1_sum, hL2_sum]
    ring
  have hgF_pred : Summable (fun j : ℤ ↦ gF (j - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hgF_sum
  have hmaj_sum : Summable (fun j : ℤ ↦ (1 / |dx|) * (gF j + gF (j - 1))) :=
    (hgF_sum.add hgF_pred).mul_left (1 / |dx|)
  have hpt : ∀ j : ℤ,
      |(musclVanAlbadaRHSLp hLip₁ hLip₂ dx u₁
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV w₁)) -
        musclVanAlbadaRHSLp hLip₁ hLip₂ dx u₂
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV w₂))) j| ≤
        (1 / |dx|) * (gF j + gF (j - 1)) := fun j ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, musclVanAlbadaRHSLp_apply, musclVanAlbadaRHSLp_apply,
      musclVanAlbadaRHS_apply, musclVanAlbadaRHS_apply, ← mul_sub, abs_mul, abs_neg, abs_div,
      abs_one, show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intro a b c d; ring]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hF j) (hF (j - 1))))
      (by positivity)
  have hshift_gF : (∑' j : ℤ, gF (j - 1)) = ∑' j : ℤ, gF j :=
    (Equiv.subRight (1 : ℤ)).tsum_eq gF
  calc (∑' j : ℤ, |(musclVanAlbadaRHSLp hLip₁ hLip₂ dx u₁
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV w₁)) -
        musclVanAlbadaRHSLp hLip₁ hLip₂ dx u₂
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV w₂))) j|)
      ≤ ∑' j : ℤ, (1 / |dx|) * (gF j + gF (j - 1)) :=
        Summable.tsum_le_tsum hpt (summable_abs_lp_one _) hmaj_sum
    _ = (1 / |dx|) * ((∑' j : ℤ, gF j) + ∑' j : ℤ, gF (j - 1)) := by
        rw [tsum_mul_left, hgF_sum.tsum_add hgF_pred]
    _ = (1 / |dx|) * ((∑' j : ℤ, gF j) + ∑' j : ℤ, gF j) := by
        rw [hshift_gF]
    _ = (2 / |dx|) * (L₁ + L₂) * (1 + 2 * Real.sqrt 2) * ‖d‖ := by rw [hgF_tsum]; ring

/-- Semi-discrete TVD stability on `ℤ` for any trajectory `t ↦ fun j ↦ u₀ j + w t j` whose
`ℓ¹(ℤ)` perturbation `w : ℝ → lp (fun _ : ℤ ↦ ℝ) 1` is differentiable on `[t₀, t₁]` with
derivative `musclVanAlbadaRHSLp`. -/
theorem discreteTotalVariation_musclVanAlbada_antitone_of_lpDeriv
    {F : ℝ → ℝ → ℝ} {dx L₁ L₂ t₀ t₁ : ℝ} (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀)
    {w : ℝ → lp (fun _ : ℤ ↦ ℝ) 1}
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt w
        (musclVanAlbadaRHSLp hLip₁ hLip₂ dx (fun j ↦ u₀ j + w t j)
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV (w t)))) t)
    (ht : t₀ ≤ t₁) :
    discreteTotalVariation (fun j ↦ u₀ j + w t₁ j) ≤
      discreteTotalVariation (fun j ↦ u₀ j + w t₀ j) := by
  let u : ℝ → ℤ → ℝ := fun t j ↦ u₀ j + w t j
  have hu : ∀ t : ℝ, HasBoundedDiscreteTV (u t) :=
    fun t ↦ hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV (w t))
  have hdiff_eq : (fun τ ↦ discreteDiffLp (u τ) (hu τ)) =
      fun τ ↦ discreteDiffLp u₀ hu₀ + lpOneDiffCLM (w τ) :=
    funext fun τ ↦ lp.ext <| funext fun j ↦ by
      change (u₀ (j + 1) + w τ (j + 1)) - (u₀ j + w τ j) =
        (u₀ (j + 1) - u₀ j) + (w τ (j + 1) - w τ j)
      ring
  have hdiff_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ discreteDiffLp (u τ) (hu τ))
        (musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx (u t) (hu t)) t := fun t ht_mem ↦ by
    rw [hdiff_eq]
    have h1 := (lpOneDiffCLM.hasFDerivAt.comp_hasDerivAt t (hode t ht_mem)).const_add
      (discreteDiffLp u₀ hu₀)
    have hrhs : lpOneDiffCLM (musclVanAlbadaRHSLp hLip₁ hLip₂ dx (u t) (hu t)) =
        musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx (u t) (hu t) :=
      lp.ext <| funext fun j ↦ rfl
    rwa [hrhs] at h1
  exact discreteTotalVariation_musclVanAlbada_antitone hdx hF_mono hF_anti hLip₁ hLip₂ hu
    hdiff_deriv ht

/-- Global ODE existence and semi-discrete TVD stability on `ℤ` for any Lipschitz,
monotone-antitone numerical flux `F`, `0 < dx`, and initial datum `u₀ : ℤ → ℝ` of bounded
discrete total variation: the Banach-space flow on `ℓ¹(ℤ)` produces a global trajectory
`u : ℝ → ℤ → ℝ` satisfying the pointwise ODE at every cell `j : ℤ`, `ℓ¹(ℤ)`-differentiability of
the forward differences, and antitone discrete total variation for all `t₁ ≤ t₂`. -/
theorem exists_global_solution_musclVanAlbada {F : ℝ → ℝ → ℝ} {dx L₁ L₂ : ℝ} (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀) :
    ∃ u : ℝ → ℤ → ℝ, u 0 = u₀ ∧ (∀ t : ℝ, HasBoundedDiscreteTV (u t)) ∧
      (∀ t : ℝ, ∀ j : ℤ, HasDerivAt (fun τ ↦ u τ j) (musclVanAlbadaRHS F dx (u t) j) t) ∧
      (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → discreteTotalVariation (u t₂) ≤ discreteTotalVariation (u t₁)) := by
  let V : lp (fun _ : ℤ ↦ ℝ) 1 → lp (fun _ : ℤ ↦ ℝ) 1 := fun w ↦
    musclVanAlbadaRHSLp hLip₁ hLip₂ dx (fun j ↦ u₀ j + w j)
      (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV w))
  have hLip := lipschitzWith_musclVanAlbadaRHSLp_add hdx.ne' hLip₁ hLip₂ hu₀
  let φ := TauCeti.flowOfLipschitz V hLip
  let u : ℝ → ℤ → ℝ := fun t j ↦ u₀ j + φ t 0 j
  have hu_tv : ∀ t : ℝ, HasBoundedDiscreteTV (u t) :=
    fun t ↦ hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV (φ t 0))
  have hflow_deriv : ∀ t : ℝ, HasDerivAt (fun τ ↦ φ τ 0) (V (φ t 0)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hLip 0 t
  have hdiff_eq : (fun τ ↦ discreteDiffLp (u τ) (hu_tv τ)) =
      fun τ ↦ discreteDiffLp u₀ hu₀ + lpOneDiffCLM (φ τ 0) :=
    funext fun τ ↦ lp.ext <| funext fun j ↦ by
      change (u₀ (j + 1) + φ τ 0 (j + 1)) - (u₀ j + φ τ 0 j) =
        (u₀ (j + 1) - u₀ j) + (φ τ 0 (j + 1) - φ τ 0 j)
      ring
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun τ ↦ discreteDiffLp (u τ) (hu_tv τ))
      (musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx (u t) (hu_tv t)) t := fun t ↦ by
    rw [hdiff_eq]
    have h1 := (lpOneDiffCLM.hasFDerivAt.comp_hasDerivAt t (hflow_deriv t)).const_add
      (discreteDiffLp u₀ hu₀)
    have hrhs : lpOneDiffCLM (V (φ t 0)) =
        musclVanAlbadaRHSDiffLp hLip₁ hLip₂ dx (u t) (hu_tv t) :=
      lp.ext <| funext fun j ↦ rfl
    rwa [hrhs] at h1
  refine ⟨u, ?_, hu_tv, fun t j ↦ ?_, fun t₁ t₂ ht ↦ ?_⟩
  · funext j; simp [u, Flow.map_zero_apply φ 0]
  · have h1 := ((lpOneEvalCLM j).hasFDerivAt.comp_hasDerivAt t (hflow_deriv t)).const_add (u₀ j)
    exact h1
  · exact discreteTotalVariation_musclVanAlbada_antitone hdx hF_mono hF_anti hLip₁ hLip₂ hu_tv
      (fun t _ ↦ hdiff_deriv t) ht

/-- Non-degenerate intended-domain witness on `ℤ`: with `dx = 1`, nonlinear flux `Real.sin`, and
central-upwind flux `centralUpwindFlux Real.sin (-1) 1`, the discrete Heaviside step
`j ↦ if 0 ≤ j then 1 else 0` (which has `discreteTotalVariation = 1`) admits a global ODE
solution on `ℤ` whose discrete total variation remains bounded by `1` for all `t ≥ 0`. -/
theorem exists_nonconstant_musclVanAlbada_tvd_witness :
    let u₀ : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    discreteTotalVariation u₀ = 1 ∧
      ∃ u : ℝ → ℤ → ℝ, u 0 = u₀ ∧ (∀ t : ℝ, HasBoundedDiscreteTV (u t)) ∧
        (∀ t : ℝ, ∀ j : ℤ, HasDerivAt (fun τ ↦ u τ j)
          (musclVanAlbadaRHS (centralUpwindFlux Real.sin (-1) 1) 1 (u t) j) t) ∧
        (∀ t : ℝ, 0 ≤ t → discreteTotalVariation (u t) ≤ 1) := by
  intro u₀
  have hderiv : ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  have hbound : ∀ x : ℝ, -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 :=
    fun x ↦ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  obtain ⟨u, hu0, hu_tv, hode, htv⟩ := exists_global_solution_musclVanAlbada one_pos
    (centralUpwindFlux_monotone_left (by norm_num) (by norm_num) hderiv hbound)
    (centralUpwindFlux_antitone_right (by norm_num) (by norm_num) hderiv hbound)
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le (by norm_num) (by norm_num) hderiv hbound
      w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le (by norm_num) (by norm_num) hderiv hbound
      x w₁ w₂)
    hasBoundedDiscreteTV_unitStep
  refine ⟨discreteTotalVariation_unitStep, u, hu0, hu_tv, hode, fun t ht ↦ ?_⟩
  simpa [hu0, discreteTotalVariation_unitStep] using htv 0 t ht

end IntSemiDiscrete

/-! ### 4. Central-Upwind (KNP), Rusanov, and `centralSemiDiscreteRHS` Specializations -/

section CentralUpwindAndRusanovSemiDiscrete

/-- Consistency of `musclVanAlbadaRHSPeriodic` under flux consistency $F(u, u) = f(u)$: at a
spatially constant state $u \equiv c$, both reconstructed
interface fluxes reduce to $f(c)$ and the periodic semi-discrete right-hand side vanishes. -/
theorem musclVanAlbadaRHSPeriodic_consistent {N : ℕ} [NeZero N] {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ u : ℝ, F u u = f u) (dx c : ℝ) (j : Fin N) :
    musclVanAlbadaRHSPeriodic F dx (fun _ ↦ c) j = 0 := by
  simp only [musclVanAlbadaRHSPeriodic_apply, musclReconLeftStatePeriodic_apply,
    musclReconRightStatePeriodic_apply, vanAlbadaSlopePeriodic_const, mul_zero, add_zero, sub_zero]
  rw [hF c, sub_self, mul_zero]

/-- Periodic semi-discrete central-upwind (KNP) TVD theorem with van Albada slope limiter under
$a^- \le f' \le a^+$ ($a^- \le 0 \le a^+$, $a^- < a^+$). -/
theorem periodicTotalVariation_centralUpwind_vanAlbada_antitone {N : ℕ} [NeZero N]
    {f df : ℝ → ℝ} {aNeg aPos dx t₀ t₁ : ℝ}
    (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    {u : ℝ → Fin N → ℝ} (hode : ∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin N,
      HasDerivAt (fun τ ↦ u τ j)
        (musclVanAlbadaRHSPeriodic (centralUpwindFlux f aNeg aPos) dx (u t) j) t)
    (ht : t₀ ≤ t₁) : periodicTotalVariation (u t₁) ≤ periodicTotalVariation (u t₀) :=
  periodicTotalVariation_musclVanAlbada_antitone hdx
    (centralUpwindFlux_monotone_left haPos hlt hf hbound)
    (centralUpwindFlux_antitone_right haNeg hlt hf hbound) hode ht

/-- Periodic semi-discrete Rusanov TVD theorem with van Albada slope limiter under $|f'| \le a$. -/
theorem periodicTotalVariation_rusanov_vanAlbada_antitone {N : ℕ} [NeZero N]
    {f df : ℝ → ℝ} {a dx t₀ t₁ : ℝ} (hdx : 0 < dx)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    {u : ℝ → Fin N → ℝ} (hode : ∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin N,
      HasDerivAt (fun τ ↦ u τ j) (musclVanAlbadaRHSPeriodic (rusanovFlux f a) dx (u t) j) t)
    (ht : t₀ ≤ t₁) : periodicTotalVariation (u t₁) ≤ periodicTotalVariation (u t₀) :=
  periodicTotalVariation_musclVanAlbada_antitone hdx
    (rusanovFlux_monotone_left hf hbound) (rusanovFlux_antitone_right hf hbound) hode ht

/-- Infinite-lattice semi-discrete TV dissipation for the central-upwind (KNP) scheme with van
Albada slope limiter on `ℤ`. -/
theorem tsum_centralUpwind_vanAlbada_tv_deriv_le_zero {f df : ℝ → ℝ} {aNeg aPos dx : ℝ}
    (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) {s : ℤ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hs_mul : ∀ j, s j * (u (j + 1) - u j) = |u (j + 1) - u j|) :
    (∑' j : ℤ, s j * (musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx u (j + 1) -
      musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx u j)) ≤ 0 :=
  tsum_musclVanAlbada_tv_deriv_le_zero hdx
    (centralUpwindFlux_monotone_left haPos hlt hf hbound)
    (centralUpwindFlux_antitone_right haNeg hlt hf hbound)
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂) hu hs hs_mul

/-- Infinite-lattice semi-discrete TV dissipation for the Rusanov scheme with van Albada slope
limiter on `ℤ`. -/
theorem tsum_rusanov_vanAlbada_tv_deriv_le_zero {f df : ℝ → ℝ} {a dx : ℝ}
    (hdx : 0 < dx) (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) {s : ℤ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hs_mul : ∀ j, s j * (u (j + 1) - u j) = |u (j + 1) - u j|) :
    (∑' j : ℤ, s j * (musclVanAlbadaRHS (rusanovFlux f a) dx u (j + 1) -
      musclVanAlbadaRHS (rusanovFlux f a) dx u j)) ≤ 0 :=
  tsum_musclVanAlbada_tv_deriv_le_zero hdx
    (rusanovFlux_monotone_left hf hbound) (rusanovFlux_antitone_right hf hbound)
    (fun w₁ w₂ v ↦ abs_rusanovFlux_sub_left_le hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_rusanovFlux_sub_right_le hf hbound x w₁ w₂) hu hs hs_mul

/-- Semi-discrete TVD stability of the central-upwind (KNP) scheme with van Albada slope limiter
on `ℤ` for `ℓ¹(ℤ)`-differentiable forward-difference trajectories. -/
theorem discreteTotalVariation_centralUpwind_vanAlbada_antitone {f df : ℝ → ℝ}
    {aNeg aPos dx t₀ t₁ : ℝ}
    (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    {u : ℝ → ℤ → ℝ} (hu : ∀ t, HasBoundedDiscreteTV (u t))
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ discreteDiffLp (u τ) (hu τ))
        (musclVanAlbadaRHSDiffLp
          (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
          (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
          dx (u t) (hu t)) t)
    (ht : t₀ ≤ t₁) : discreteTotalVariation (u t₁) ≤ discreteTotalVariation (u t₀) :=
  discreteTotalVariation_musclVanAlbada_antitone hdx
    (centralUpwindFlux_monotone_left haPos hlt hf hbound)
    (centralUpwindFlux_antitone_right haNeg hlt hf hbound)
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
    hu hode ht

/-- Semi-discrete TVD stability of the Rusanov scheme with van Albada slope limiter on `ℤ` for
`ℓ¹(ℤ)`-differentiable forward-difference trajectories. -/
theorem discreteTotalVariation_rusanov_vanAlbada_antitone {f df : ℝ → ℝ} {a dx t₀ t₁ : ℝ}
    (hdx : 0 < dx) (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    {u : ℝ → ℤ → ℝ} (hu : ∀ t, HasBoundedDiscreteTV (u t))
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ discreteDiffLp (u τ) (hu τ))
        (musclVanAlbadaRHSDiffLp
          (fun w₁ w₂ v ↦ abs_rusanovFlux_sub_left_le hf hbound w₁ w₂ v)
          (fun x w₁ w₂ ↦ abs_rusanovFlux_sub_right_le hf hbound x w₁ w₂)
          dx (u t) (hu t)) t)
    (ht : t₀ ≤ t₁) : discreteTotalVariation (u t₁) ≤ discreteTotalVariation (u t₀) :=
  discreteTotalVariation_musclVanAlbada_antitone hdx
    (rusanovFlux_monotone_left hf hbound) (rusanovFlux_antitone_right hf hbound)
    (fun w₁ w₂ v ↦ abs_rusanovFlux_sub_left_le hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_rusanovFlux_sub_right_le hf hbound x w₁ w₂)
    hu hode ht

/-- Identification of the Section 2.2 semi-discrete central-upwind operator
`centralSemiDiscreteRHS` with constant wave speeds $a^-, a^+$ and van Albada MUSCL
reconstruction as the Section 3.2.2 operator
`musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx u`. -/
theorem centralSemiDiscreteRHS_const_speeds_muscl (f : ℝ → ℝ) (dx aNeg aPos : ℝ) (u : ℤ → ℝ) :
    centralSemiDiscreteRHS f dx (fun _ ↦ aNeg) (fun _ ↦ aPos)
      (musclReconLeftState u (vanAlbadaSlope u))
      (musclReconRightState u (vanAlbadaSlope u)) =
      musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx u := by
  funext j
  simp [centralSemiDiscreteRHS_def, centralSemiDiscreteFlux_const_speeds,
    musclVanAlbadaRHS_apply]

/-- Symmetric-speed reduction (`aNeg = -a`, `aPos = a`, `a ≠ 0`) identifying
`centralSemiDiscreteRHS` with van Albada MUSCL reconstruction as
`musclVanAlbadaRHS (rusanovFlux f a) dx u`. -/
theorem centralSemiDiscreteRHS_const_speeds_rusanov {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ) (dx : ℝ)
    (u : ℤ → ℝ) :
    centralSemiDiscreteRHS f dx (fun _ ↦ -a) (fun _ ↦ a)
      (musclReconLeftState u (vanAlbadaSlope u))
      (musclReconRightState u (vanAlbadaSlope u)) =
      musclVanAlbadaRHS (rusanovFlux f a) dx u := by
  rw [centralSemiDiscreteRHS_const_speeds_muscl]
  funext j
  simp [musclVanAlbadaRHS_apply, centralUpwindFlux_symm_eq_rusanovFlux ha]

/-- Membership in `ℓ¹(ℤ)` of `centralSemiDiscreteRHS` with constant wave speeds
$a^- \le 0 \le a^+$, $a^- < a^+$ and van Albada MUSCL reconstruction whenever
$a^- \le f' \le a^+$ and `HasBoundedDiscreteTV u`. -/
theorem memℓp_one_centralSemiDiscreteRHS {f df : ℝ → ℝ} {aNeg aPos : ℝ}
    (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    (dx : ℝ) {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    Memℓp (centralSemiDiscreteRHS f dx (fun _ ↦ aNeg) (fun _ ↦ aPos)
      (musclReconLeftState u (vanAlbadaSlope u))
      (musclReconRightState u (vanAlbadaSlope u))) 1 := by
  rw [centralSemiDiscreteRHS_const_speeds_muscl]
  exact memℓp_one_musclVanAlbadaRHS
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂) dx hu

/-- Semi-discrete TVD stability on `ℤ` for trajectories `t ↦ fun j ↦ u₀ j + w t j` with
bounded-TV background `u₀` and `ℓ¹(ℤ)` perturbation `w` driven by the Section 2.2 operator
`centralSemiDiscreteRHS` with constant wave speeds $a^- \le 0 \le a^+$, $a^- < a^+$,
$a^- \le f' \le a^+$, and van Albada MUSCL reconstruction. -/
theorem discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone_of_add
    {f df : ℝ → ℝ} {aNeg aPos dx t₀ t₁ : ℝ}
    (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀)
    {w rhs : ℝ → lp (fun _ : ℤ ↦ ℝ) 1}
    (hode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt w (rhs t) t)
    (hrhs : ∀ t ∈ Set.Icc t₀ t₁,
      (rhs t : ℤ → ℝ) = centralSemiDiscreteRHS f dx (fun _ ↦ aNeg) (fun _ ↦ aPos)
        (musclReconLeftState (fun j ↦ u₀ j + w t j)
          (vanAlbadaSlope (fun j ↦ u₀ j + w t j)))
        (musclReconRightState (fun j ↦ u₀ j + w t j)
          (vanAlbadaSlope (fun j ↦ u₀ j + w t j))))
    (ht : t₀ ≤ t₁) :
    discreteTotalVariation (fun j ↦ u₀ j + w t₁ j) ≤
      discreteTotalVariation (fun j ↦ u₀ j + w t₀ j) := by
  have hode' : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt w
        (musclVanAlbadaRHSLp
          (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
          (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
          dx (fun j ↦ u₀ j + w t j)
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV (w t)))) t := by
    intro t ht_mem
    have hrhs_eq :
        rhs t = musclVanAlbadaRHSLp
          (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
          (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
          dx (fun j ↦ u₀ j + w t j)
          (hasBoundedDiscreteTV_add hu₀ (lp.hasBoundedDiscreteTV (w t))) := by
      refine lp.ext ?_
      rw [hrhs t ht_mem, centralSemiDiscreteRHS_const_speeds_muscl, musclVanAlbadaRHSLp_def]
    exact hrhs_eq ▸ hode t ht_mem
  exact discreteTotalVariation_musclVanAlbada_antitone_of_lpDeriv hdx
    (centralUpwindFlux_monotone_left haPos hlt hf hbound)
    (centralUpwindFlux_antitone_right haNeg hlt hf hbound)
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
    hu₀ hode' ht

/-- Semi-discrete TVD stability on `ℤ` directly for an `ℓ¹(ℤ)` solution
`u : ℝ → lp (fun _ : ℤ ↦ ℝ) 1` driven by the Section 2.2 central-upwind operator
`centralSemiDiscreteRHS` with constant wave speeds $a^- \le 0 \le a^+$, $a^- < a^+$,
$a^- \le f' \le a^+$, and van Albada MUSCL reconstruction. -/
theorem discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone
    {f df : ℝ → ℝ} {aNeg aPos dx t₀ t₁ : ℝ}
    (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    {u rhs : ℝ → lp (fun _ : ℤ ↦ ℝ) 1}
    (hode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt u (rhs t) t)
    (hrhs : ∀ t ∈ Set.Icc t₀ t₁,
      (rhs t : ℤ → ℝ) = centralSemiDiscreteRHS f dx (fun _ ↦ aNeg) (fun _ ↦ aPos)
        (musclReconLeftState (u t) (vanAlbadaSlope (u t)))
        (musclReconRightState (u t) (vanAlbadaSlope (u t))))
    (ht : t₀ ≤ t₁) :
    discreteTotalVariation (u t₁) ≤ discreteTotalVariation (u t₀) := by
  have hzero : HasBoundedDiscreteTV (0 : ℤ → ℝ) := by simp [hasBoundedDiscreteTV_iff]
  simpa only [Pi.zero_apply, zero_add] using
    discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone_of_add
      hdx haNeg haPos hlt hf hbound hzero hode (fun t ht_mem ↦ by
        simpa only [Pi.zero_apply, zero_add] using hrhs t ht_mem) ht

/-- Global `ℓ¹(ℤ)` ODE existence and TVD stability for `centralSemiDiscreteRHS` with constant
wave speeds $a^- \le 0 \le a^+$, $a^- < a^+$, $a^- \le f' \le a^+$, and van Albada MUSCL
reconstruction from any initial datum `u₀ : lp (fun _ : ℤ ↦ ℝ) 1`. -/
theorem exists_global_solution_centralSemiDiscrete_lp
    {f df : ℝ → ℝ} {aNeg aPos dx : ℝ}
    (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    (u₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    ∃ u rhs : ℝ → lp (fun _ : ℤ ↦ ℝ) 1, u 0 = u₀ ∧
      (∀ t : ℝ, HasDerivAt u (rhs t) t) ∧
      (∀ t : ℝ,
        (rhs t : ℤ → ℝ) = centralSemiDiscreteRHS f dx (fun _ ↦ aNeg) (fun _ ↦ aPos)
          (musclReconLeftState (u t) (vanAlbadaSlope (u t)))
          (musclReconRightState (u t) (vanAlbadaSlope (u t)))) ∧
      (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → discreteTotalVariation (u t₂) ≤ discreteTotalVariation (u t₁)) := by
  have hzero : HasBoundedDiscreteTV (0 : ℤ → ℝ) := by simp [hasBoundedDiscreteTV_iff]
  let V : lp (fun _ : ℤ ↦ ℝ) 1 → lp (fun _ : ℤ ↦ ℝ) 1 := fun w ↦
    musclVanAlbadaRHSLp
      (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
      (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
      dx (fun j ↦ (0 : ℝ) + w j) (hasBoundedDiscreteTV_add hzero (lp.hasBoundedDiscreteTV w))
  have hLip := lipschitzWith_musclVanAlbadaRHSLp_add hdx.ne'
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂) hzero
  let φ := TauCeti.flowOfLipschitz V hLip
  let u : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := fun t ↦ φ t u₀
  let rhs : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := fun t ↦ V (u t)
  have hu0 : u 0 = u₀ := Flow.map_zero_apply φ u₀
  have hode : ∀ t : ℝ, HasDerivAt u (rhs t) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hLip u₀ t
  have hrhs : ∀ t : ℝ,
      (rhs t : ℤ → ℝ) = centralSemiDiscreteRHS f dx (fun _ ↦ aNeg) (fun _ ↦ aPos)
        (musclReconLeftState (u t) (vanAlbadaSlope (u t)))
        (musclReconRightState (u t) (vanAlbadaSlope (u t))) := fun t ↦ by
    have hadd : (fun j : ℤ ↦ (0 : ℝ) + u t j) = (u t : ℤ → ℝ) := by funext j; simp
    change (V (u t) : ℤ → ℝ) = _
    rw [show (V (u t) : ℤ → ℝ) = musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx
        (fun j ↦ (0 : ℝ) + u t j) from rfl, hadd, centralSemiDiscreteRHS_const_speeds_muscl]
  refine ⟨u, rhs, hu0, hode, hrhs, fun t₁ t₂ ht ↦ ?_⟩
  exact discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone hdx haNeg haPos hlt hf hbound
    (fun t _ ↦ hode t) (fun t _ ↦ hrhs t) ht

/-- Non-degenerate `ℓ¹(ℤ)` witness for
`discreteTotalVariation_centralSemiDiscrete_vanAlbada_antitone`:
with `dx = 1`, nonlinear flux `Real.sin`, and constant wave speeds `aNeg = -1`, `aPos = 1`, the
unit impulse `u₀ j = if j = 0 then 1 else 0` in `ℓ¹(ℤ)` (of discrete total variation `2`) admits a
global `ℓ¹(ℤ)` solution driven by `centralSemiDiscreteRHS` with `discreteTotalVariation (u t) ≤ 2`
for all `t ≥ 0`. -/
theorem exists_nonconstant_centralSemiDiscrete_tvd_witness :
    let u₀_fn : ℤ → ℝ := fun j ↦ if j = 0 then 1 else 0
    ∃ u₀ : lp (fun _ : ℤ ↦ ℝ) 1, (u₀ : ℤ → ℝ) = u₀_fn ∧
      discreteTotalVariation u₀ = 2 ∧
      ∃ u rhs : ℝ → lp (fun _ : ℤ ↦ ℝ) 1, u 0 = u₀ ∧
        (∀ t : ℝ, HasDerivAt u (rhs t) t) ∧
        (∀ t : ℝ,
          (rhs t : ℤ → ℝ) = centralSemiDiscreteRHS Real.sin 1 (fun _ ↦ -1) (fun _ ↦ 1)
            (musclReconLeftState (u t) (vanAlbadaSlope (u t)))
            (musclReconRightState (u t) (vanAlbadaSlope (u t)))) ∧
        (∀ t : ℝ, 0 ≤ t → discreteTotalVariation (u t) ≤ 2) := by
  intro u₀_fn
  have hu₀_mem : Memℓp u₀_fn 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    exact summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun j hj ↦ by
      have hne : j ≠ 0 := by simpa using hj
      simp [u₀_fn, hne]
  let u₀ : lp (fun _ : ℤ ↦ ℝ) 1 := ⟨u₀_fn, hu₀_mem⟩
  have htv0 : discreteTotalVariation u₀ = 2 := by
    simpa [u₀] using discreteTotalVariation_indicator_zero
  obtain ⟨u, rhs, hu0, hode, hrhs, htv⟩ := exists_global_solution_centralSemiDiscrete_lp
    one_pos (by norm_num) (by norm_num) (by norm_num)
    Real.hasDerivAt_sin (fun x ↦ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩) u₀
  refine ⟨u₀, rfl, htv0, u, rhs, hu0, hode, hrhs, fun t ht ↦ ?_⟩
  simpa [hu0, htv0] using htv 0 t ht

end CentralUpwindAndRusanovSemiDiscrete

end Papers.arxiv_2304_00437
