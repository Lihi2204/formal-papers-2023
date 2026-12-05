/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.SingleBreatherPDE
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Breather Degeneration Limits and Coupling Asymptotics

This module formalizes the third-order asymptotic expansion of the 2-periodic coupling parameter
$\alpha$ and the breather degeneration limit from 2-periodic solutions (`twoPeriodicFC`,
`twoPeriodicF'C`, `twoPeriodicWave`) to single breathers (`singleBreatherFC`, `singleBreatherF'C`,
`singleBreather`) as $\psi \to 0^+$ with $\kappa = c \tanh \psi \to 0^+$ and
$\eta \mapsto \eta + \pi / \kappa$ from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark
breathers of the Benjamin–Ono equation on the traveling periodic background*
(`arXiv:2312.10268v1`), under standard Lean axioms. Background decay of `singleBreather` as
$|\eta| \to \infty$ and 2-soliton degeneration as $\phi \to 0^+$ live in
`Papers.arxiv_2312_10268.TwoSolitonDegeneration`, while the double-limit remainder discrepancy
lives in `Papers.arxiv_2312_10268.TwoSolitonDoubleLimit`.

## Main declarations

- `Papers.arxiv_2312_10268.twoPeriodicAlpha_isBigO_kappa` and
  `Papers.arxiv_2312_10268.twoPeriodicAlpha_tanh_isBigO_psi`: third-order asymptotic expansions
  of the 2-periodic coupling coefficient $\alpha$ as $\kappa \to 0$ and $\psi \to 0^+$.
- `Papers.arxiv_2312_10268.tendsto_twoPeriodicFC_div_psi`,
  `Papers.arxiv_2312_10268.tendsto_twoPeriodicF'C_div_psi`, and
  `Papers.arxiv_2312_10268.tendsto_twoPeriodicWave_singleBreather`: breather degeneration limit
  from `twoPeriodicWave` to `singleBreather` as $\psi \to 0^+$ (Eqs. (14a)–(14b)).

## Source correspondence

- `BObreathersRev.tex`, lines 282–296 (Section 2, breather
  degeneration limit from 2-periodic solutions).

## Formalization Notes

None in this module (the $\mathcal{O}(\phi^2 \psi^2)$ double-limit remainder on lines 316, 318 is
treated in `TwoSolitonDoubleLimit.lean`).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Asymptotics
open scoped ComplexConjugate

/-! ### 1. Asymptotics of the Coupling Parameter `α` -/

private lemma k_sq_lt_sub_sq {c₀ c k : ℝ} (hk : 0 < k) (hreg : k < |c - c₀|) :
    k ^ 2 < (c - c₀) ^ 2 := by
  have h1 : k ^ 2 < |c - c₀| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hk, abs_abs])
  rwa [sq_abs] at h1

private lemma hasDerivAt_tanh_zero : HasDerivAt Real.tanh 1 0 := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne' using 1
  simp

private lemma continuous_tanh_real : Continuous Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'

private lemma tendsto_tanh_zero : Tendsto Real.tanh (𝓝 (0 : ℝ)) (𝓝 0) := by
  have h := (continuous_tanh_real.continuousAt (x := (0 : ℝ))).tendsto
  rwa [Real.tanh_zero] at h

private lemma tendsto_tanh_div_zero :
    Tendsto (fun ψ : ℝ ↦ Real.tanh ψ / ψ) (𝓝[≠] 0) (𝓝 1) := by
  simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_tanh_zero.tendsto_slope_zero

private lemma abs_tanh_sub_le_cube {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ 1) :
    |Real.tanh ψ - ψ| ≤ ψ ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.sinh t - t * Real.cosh t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t * Real.sinh t) t := fun t ↦ by
    have h := (Real.hasDerivAt_sinh t).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t))
    refine h.congr_deriv ?_
    simp only [id_eq]; ring
  have hg_nonpos : g ψ ≤ 0 := by
    have hmono : AntitoneOn g (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · exact (Real.continuous_sinh.sub (continuous_id.mul Real.continuous_cosh)).continuousOn
      · exact fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg_deriv t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have hsh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht0
        nlinarith
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
    simpa [g] using hle
  have hcosh_le3 : ∀ t ∈ Icc (0 : ℝ) 1, Real.cosh t ≤ 3 := fun t ht ↦ by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
    have he2 : Real.exp (-t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [ht.1])
    rw [Real.exp_zero] at he2
    rw [Real.cosh_eq]
    linarith
  have hsinh_le : ∀ t ∈ Icc (0 : ℝ) 1, Real.sinh t ≤ 3 * t := fun t ht ↦ by
    let s : ℝ → ℝ := fun u ↦ 3 * u - Real.sinh u
    have hs_deriv : ∀ u : ℝ, HasDerivAt s (3 - Real.cosh u) u := fun u ↦ by
      have hd := ((hasDerivAt_id u).const_mul 3).sub (Real.hasDerivAt_sinh u)
      refine hd.congr_deriv ?_
      simp only [mul_one]
    have hmono : MonotoneOn s (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
      · exact fun u _ ↦ (hs_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hs_deriv u).deriv]
        linarith [hcosh_le3 u (interior_subset hu)]
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [s, mul_zero, Real.sinh_zero, sub_zero] at hle
    linarith
  let h : ℝ → ℝ := fun t ↦ g t + t ^ 3
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * (3 * t - Real.sinh t)) t := fun t ↦ by
    have hd := (hg_deriv t).add ((hasDerivAt_id t).pow 3)
    refine hd.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]; ring
  have hh_nonneg : 0 ≤ h ψ := by
    have hmono : MonotoneOn h (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact ((Real.continuous_sinh.sub (continuous_id.mul Real.continuous_cosh)).add
          (continuous_pow 3)).continuousOn
      · exact fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hh_deriv t).deriv]
        have ht' := interior_subset ht
        have hle := hsinh_le t ht'
        have ht0 : 0 ≤ t := ht'.1
        nlinarith
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
    simpa [h, g] using hle
  have hdiff : Real.tanh ψ - ψ = g ψ / Real.cosh ψ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh ψ ≠ 0 := (Real.cosh_pos ψ).ne'
    dsimp only [g]; field_simp [hch]
  have hch_ge : 1 ≤ Real.cosh ψ := Real.one_le_cosh ψ
  have hg_abs : |g ψ| ≤ ψ ^ 3 := abs_le.mpr ⟨by dsimp only [h] at hh_nonneg; linarith, by linarith⟩
  rw [hdiff, abs_div, abs_of_pos (Real.cosh_pos ψ)]
  exact (div_le_self (abs_nonneg _) hch_ge).trans hg_abs

private lemma tanh_sub_id_isBigO :
    (fun ψ : ℝ ↦ Real.tanh ψ - ψ) =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) := by
  refine IsBigO.of_bound 1 ?_
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hIoo] with ψ hψ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (pow_nonneg hψ.1.le 3)]
  exact abs_tanh_sub_le_cube hψ.1.le hψ.2.le

private lemma tanh_isBigO_id :
    Real.tanh =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ) := by
  refine IsBigO.of_bound 2 ?_
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hIoo] with ψ hψ
  have h1 := abs_tanh_sub_le_cube hψ.1.le hψ.2.le
  have hsq : ψ ^ 2 ≤ 1 := by nlinarith [hψ.1, hψ.2]
  have hcube : ψ ^ 3 ≤ ψ := by nlinarith [hψ.1]
  have hth_pos : 0 ≤ Real.tanh ψ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hψ.1.le) (Real.cosh_pos ψ).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg hth_pos, abs_of_pos hψ.1]
  linarith [abs_le.mp h1]

private lemma alpha_poly_diff_eq (D k κ : ℝ) (hD : D ≠ 0) :
    (1 - 2 * k * κ / D + 2 * k ^ 2 * κ ^ 2 / D ^ 2) ^ 2 * (D + 2 * k * κ - κ ^ 2) -
      (D - 2 * k * κ - κ ^ 2) =
    κ ^ 3 * (8 * k ^ 3 / D ^ 2 - 12 * k ^ 4 * κ / D ^ 3 + 8 * k ^ 5 * κ ^ 2 / D ^ 4 +
      4 * k / D - 8 * k ^ 2 * κ / D ^ 2 + 8 * k ^ 3 * κ ^ 2 / D ^ 3 -
      4 * k ^ 4 * κ ^ 3 / D ^ 4) := by
  field_simp [hD]
  ring

private lemma alpha_rem_bound {D k κ : ℝ} (hD : 0 < D) (hk : 0 < k) (hκ : |κ| ≤ 1) :
    |8 * k ^ 3 / D ^ 2 - 12 * k ^ 4 * κ / D ^ 3 + 8 * k ^ 5 * κ ^ 2 / D ^ 4 +
      4 * k / D - 8 * k ^ 2 * κ / D ^ 2 + 8 * k ^ 3 * κ ^ 2 / D ^ 3 -
      4 * k ^ 4 * κ ^ 3 / D ^ 4| ≤
    8 * k ^ 3 / D ^ 2 + 12 * k ^ 4 / D ^ 3 + 8 * k ^ 5 / D ^ 4 +
      4 * k / D + 8 * k ^ 2 / D ^ 2 + 8 * k ^ 3 / D ^ 3 + 4 * k ^ 4 / D ^ 4 := by
  have hκ2 : |κ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg κ]
  have hκ3 : |κ| ^ 3 ≤ 1 := by nlinarith [abs_nonneg κ]
  have b1 : |8 * k ^ 3 / D ^ 2| = 8 * k ^ 3 / D ^ 2 := abs_of_nonneg (by positivity)
  have b2 : |12 * k ^ 4 * κ / D ^ 3| ≤ 12 * k ^ 4 / D ^ 3 := by
    rw [show 12 * k ^ 4 * κ / D ^ 3 = (12 * k ^ 4 / D ^ 3) * κ by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hκ
  have b3 : |8 * k ^ 5 * κ ^ 2 / D ^ 4| ≤ 8 * k ^ 5 / D ^ 4 := by
    rw [show 8 * k ^ 5 * κ ^ 2 / D ^ 4 = (8 * k ^ 5 / D ^ 4) * κ ^ 2 by ring,
      abs_mul, abs_of_nonneg (by positivity), abs_pow]
    exact mul_le_of_le_one_right (by positivity) hκ2
  have b4 : |4 * k / D| = 4 * k / D := abs_of_nonneg (by positivity)
  have b5 : |8 * k ^ 2 * κ / D ^ 2| ≤ 8 * k ^ 2 / D ^ 2 := by
    rw [show 8 * k ^ 2 * κ / D ^ 2 = (8 * k ^ 2 / D ^ 2) * κ by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hκ
  have b6 : |8 * k ^ 3 * κ ^ 2 / D ^ 3| ≤ 8 * k ^ 3 / D ^ 3 := by
    rw [show 8 * k ^ 3 * κ ^ 2 / D ^ 3 = (8 * k ^ 3 / D ^ 3) * κ ^ 2 by ring,
      abs_mul, abs_of_nonneg (by positivity), abs_pow]
    exact mul_le_of_le_one_right (by positivity) hκ2
  have b7 : |4 * k ^ 4 * κ ^ 3 / D ^ 4| ≤ 4 * k ^ 4 / D ^ 4 := by
    rw [show 4 * k ^ 4 * κ ^ 3 / D ^ 4 = (4 * k ^ 4 / D ^ 4) * κ ^ 3 by ring,
      abs_mul, abs_of_nonneg (by positivity), abs_pow]
    exact mul_le_of_le_one_right (by positivity) hκ3
  have t1 := (abs_sub _ _).trans (add_le_add b1.le b2)
  have t2 := (abs_add_le _ _).trans (add_le_add t1 b3)
  have t3 := (abs_add_le _ _).trans (add_le_add t2 b4.le)
  have t4 := (abs_sub _ _).trans (add_le_add t3 b5)
  have t5 := (abs_add_le _ _).trans (add_le_add t4 b6)
  exact (abs_sub _ _).trans (add_le_add t5 b7)

private lemma twoPeriodicAlpha_isBigO_kappa_aux {c₀ c k : ℝ}
    (hk : 0 < k) (hreg : k < |c - c₀|) :
    (fun κ : ℝ ↦ twoPeriodicAlpha c₀ c k κ -
      (1 - 2 * k * κ / ((c - c₀) ^ 2 - k ^ 2) +
        2 * k ^ 2 * κ ^ 2 / ((c - c₀) ^ 2 - k ^ 2) ^ 2)) =O[𝓝 (0 : ℝ)]
      (fun κ ↦ κ ^ 3) := by
  have hD : 0 < (c - c₀) ^ 2 - k ^ 2 := sub_pos.mpr (k_sq_lt_sub_sq hk hreg)
  generalize hD_eq : (c - c₀) ^ 2 - k ^ 2 = D at hD ⊢
  have hP0 : ContinuousAt (fun κ : ℝ ↦ 1 - 2 * k * κ / D + 2 * k ^ 2 * κ ^ 2 / D ^ 2) 0 := by
    fun_prop
  have hden0 : ContinuousAt (fun κ : ℝ ↦ D + 2 * k * κ - κ ^ 2) 0 := by fun_prop
  have hnum0 : ContinuousAt (fun κ : ℝ ↦ D - 2 * k * κ - κ ^ 2) 0 := by fun_prop
  have hP_ev : ∀ᶠ κ in 𝓝 (0 : ℝ),
      1 / 2 < 1 - 2 * k * κ / D + 2 * k ^ 2 * κ ^ 2 / D ^ 2 :=
    hP0.tendsto.eventually (lt_mem_nhds (by norm_num))
  have hden_ev : ∀ᶠ κ in 𝓝 (0 : ℝ), D / 2 < D + 2 * k * κ - κ ^ 2 :=
    hden0.tendsto.eventually (lt_mem_nhds (by simp [hD]))
  have hnum_ev : ∀ᶠ κ in 𝓝 (0 : ℝ), 0 < D - 2 * k * κ - κ ^ 2 :=
    hnum0.tendsto.eventually (lt_mem_nhds (by simp [hD]))
  have hκ_ev : ∀ᶠ κ in 𝓝 (0 : ℝ), |κ| ≤ 1 := by
    have h := (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.eventually
      (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))
    exact h.mono fun _ hx ↦ hx.le
  set M : ℝ := 8 * k ^ 3 / D ^ 2 + 12 * k ^ 4 / D ^ 3 + 8 * k ^ 5 / D ^ 4 +
    4 * k / D + 8 * k ^ 2 / D ^ 2 + 8 * k ^ 3 / D ^ 3 + 4 * k ^ 4 / D ^ 4
  have hM_nn : 0 ≤ M := by positivity
  refine IsBigO.of_bound (M / (D / 4)) ?_
  filter_upwards [hP_ev, hden_ev, hnum_ev, hκ_ev] with κ hP hden hnum hκ1
  have hden_pos : 0 < D + 2 * k * κ - κ ^ 2 := by linarith
  have hrad_num : (c - c₀) ^ 2 - (κ + k) ^ 2 = D - 2 * k * κ - κ ^ 2 := by
    rw [← hD_eq]; ring
  have hrad_den : (c - c₀) ^ 2 - (κ - k) ^ 2 = D + 2 * k * κ - κ ^ 2 := by
    rw [← hD_eq]; ring
  have hα_pos : 0 < twoPeriodicAlpha c₀ c k κ := by
    rw [twoPeriodicAlpha_def, hrad_num, hrad_den]
    exact Real.sqrt_pos_of_pos (div_pos hnum hden_pos)
  have hα_sq : twoPeriodicAlpha c₀ c k κ ^ 2 =
      (D - 2 * k * κ - κ ^ 2) / (D + 2 * k * κ - κ ^ 2) := by
    rw [twoPeriodicAlpha_def, hrad_num, hrad_den, Real.sq_sqrt (div_pos hnum hden_pos).le]
  set P : ℝ := 1 - 2 * k * κ / D + 2 * k ^ 2 * κ ^ 2 / D ^ 2
  set Q : ℝ := 8 * k ^ 3 / D ^ 2 - 12 * k ^ 4 * κ / D ^ 3 + 8 * k ^ 5 * κ ^ 2 / D ^ 4 +
    4 * k / D - 8 * k ^ 2 * κ / D ^ 2 + 8 * k ^ 3 * κ ^ 2 / D ^ 3 - 4 * k ^ 4 * κ ^ 3 / D ^ 4
  have hpoly : P ^ 2 * (D + 2 * k * κ - κ ^ 2) - (D - 2 * k * κ - κ ^ 2) = κ ^ 3 * Q :=
    alpha_poly_diff_eq D k κ hD.ne'
  have hsum_ne : twoPeriodicAlpha c₀ c k κ + P ≠ 0 := by linarith
  have hdiff_eq : twoPeriodicAlpha c₀ c k κ - P =
      -(κ ^ 3 * Q) / ((twoPeriodicAlpha c₀ c k κ + P) * (D + 2 * k * κ - κ ^ 2)) := by
    have hmul : (twoPeriodicAlpha c₀ c k κ - P) * (twoPeriodicAlpha c₀ c k κ + P) =
        -(κ ^ 3 * Q) / (D + 2 * k * κ - κ ^ 2) := by
      calc (twoPeriodicAlpha c₀ c k κ - P) * (twoPeriodicAlpha c₀ c k κ + P)
          = twoPeriodicAlpha c₀ c k κ ^ 2 - P ^ 2 := by ring
        _ = (D - 2 * k * κ - κ ^ 2) / (D + 2 * k * κ - κ ^ 2) - P ^ 2 := by rw [hα_sq]
        _ = -(P ^ 2 * (D + 2 * k * κ - κ ^ 2) - (D - 2 * k * κ - κ ^ 2)) /
              (D + 2 * k * κ - κ ^ 2) := by field_simp [hden_pos.ne']; ring
        _ = -(κ ^ 3 * Q) / (D + 2 * k * κ - κ ^ 2) := by rw [hpoly]
    rw [eq_div_iff (mul_ne_zero hsum_ne hden_pos.ne')]
    calc (twoPeriodicAlpha c₀ c k κ - P) *
          ((twoPeriodicAlpha c₀ c k κ + P) * (D + 2 * k * κ - κ ^ 2))
        = ((twoPeriodicAlpha c₀ c k κ - P) * (twoPeriodicAlpha c₀ c k κ + P)) *
            (D + 2 * k * κ - κ ^ 2) := by ring
      _ = -(κ ^ 3 * Q) := by rw [hmul, div_mul_cancel₀ _ hden_pos.ne']
  have hQ_le : |Q| ≤ M := alpha_rem_bound hD hk hκ1
  have hnum_le : |-(κ ^ 3 * Q)| ≤ M * |κ ^ 3| := by
    rw [abs_neg, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left hQ_le (abs_nonneg _)
  have hden_ge : D / 4 ≤ |(twoPeriodicAlpha c₀ c k κ + P) * (D + 2 * k * κ - κ ^ 2)| := by
    have hprod_le : (1 / 2) * (D / 2) ≤
        (twoPeriodicAlpha c₀ c k κ + P) * (D + 2 * k * κ - κ ^ 2) :=
      mul_le_mul (by linarith) hden.le (by positivity) (by linarith)
    have hpos : 0 < (twoPeriodicAlpha c₀ c k κ + P) * (D + 2 * k * κ - κ ^ 2) :=
      lt_of_lt_of_le (by positivity) hprod_le
    rw [abs_of_pos hpos]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_eq, abs_div]
  calc |-(κ ^ 3 * Q)| / |(twoPeriodicAlpha c₀ c k κ + P) * (D + 2 * k * κ - κ ^ 2)|
      ≤ (M * |κ ^ 3|) / (D / 4) := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = (M / (D / 4)) * |κ ^ 3| := by ring

/-- Third-order expansion of `twoPeriodicAlpha (c0 k φ) c k κ` as `κ → 0`:
`α(κ) = 1 - 2 k κ / D + 2 k^2 κ^2 / D^2 + O(κ^3)` where `D = (c - c₀)^2 - k^2`. -/
theorem twoPeriodicAlpha_isBigO_kappa {k φ c : ℝ}
    (hk : 0 < k) (_hφ : 0 < φ) (_hc : 0 < c) (hreg : k < |c - c0 k φ|) :
    (fun κ : ℝ ↦ twoPeriodicAlpha (c0 k φ) c k κ -
      (1 - 2 * k * κ / ((c - c0 k φ) ^ 2 - k ^ 2) +
        2 * k ^ 2 * κ ^ 2 / ((c - c0 k φ) ^ 2 - k ^ 2) ^ 2)) =O[𝓝 (0 : ℝ)]
      (fun κ ↦ κ ^ 3) :=
  twoPeriodicAlpha_isBigO_kappa_aux hk hreg

/-- Third-order expansion of `α` along `κ(ψ) = c * tanh ψ`, `c₀(κ(ψ), ψ) = c` as `ψ → 0⁺`:
`α(ψ) = 1 - β ψ + (1 / 2) β^2 ψ^2 + O(ψ^3)`. -/
theorem twoPeriodicAlpha_tanh_isBigO_psi {k φ c : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) :
    let β : ℝ := breatherBeta (c0 k φ) c k
    (fun ψ : ℝ ↦
      twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) -
        (1 - β * ψ + (1 / 2 : ℝ) * β ^ 2 * ψ ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) := by
  intro β
  let D : ℝ := (c - c0 k φ) ^ 2 - k ^ 2
  have hD : 0 < D := sub_pos.mpr (k_sq_lt_sub_sq hk hreg)
  have hβ_eq : β = 2 * k * c / D := by
    rw [show β = breatherBeta (c0 k φ) c k from rfl, breatherBeta_def]
    dsimp only [D]; ring
  have hκ_lim : Tendsto (fun ψ : ℝ ↦ c * Real.tanh ψ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ψ : ℝ ↦ c * Real.tanh ψ) (𝓝 0) (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul tendsto_tanh_zero
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h1 : (fun ψ : ℝ ↦ twoPeriodicAlpha (c0 k φ) c k (c * Real.tanh ψ) -
      (1 - 2 * k * (c * Real.tanh ψ) / D + 2 * k ^ 2 * (c * Real.tanh ψ) ^ 2 / D ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ (c * Real.tanh ψ) ^ 3) :=
    (twoPeriodicAlpha_isBigO_kappa hk hφ hc hreg).comp_tendsto hκ_lim
  have hκ_cube : (fun ψ : ℝ ↦ (c * Real.tanh ψ) ^ 3) =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) := by
    have hmul : (fun ψ : ℝ ↦ c * Real.tanh ψ) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ) :=
      tanh_isBigO_id.const_mul_left c
    simpa [pow_three] using (hmul.mul (hmul.mul hmul))
  have h1' := h1.trans hκ_cube
  have h1'' : (fun ψ : ℝ ↦
      twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) -
        (1 - 2 * k * (c * Real.tanh ψ) / D + 2 * k ^ 2 * (c * Real.tanh ψ) ^ 2 / D ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) := by
    refine h1'.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
    rw [c0_tanh_eq hψ]
  have h_lin : (fun ψ : ℝ ↦ -β * (Real.tanh ψ - ψ)) =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) :=
    tanh_sub_id_isBigO.const_mul_left (-β)
  have h_quad : (fun ψ : ℝ ↦ (1 / 2 : ℝ) * β ^ 2 * (Real.tanh ψ ^ 2 - ψ ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) := by
    have hsum : (fun ψ : ℝ ↦ Real.tanh ψ + ψ) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ) :=
      tanh_isBigO_id.add (isBigO_refl id _)
    have hprod : (fun ψ : ℝ ↦ (Real.tanh ψ - ψ) * (Real.tanh ψ + ψ))
        =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3 * ψ) :=
      tanh_sub_id_isBigO.mul hsum
    have h4 : (fun ψ : ℝ ↦ ψ ^ 3 * ψ) =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) := by
      refine IsBigO.of_bound 1 ?_
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with ψ hψ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hψ.1.le 3) hψ.1.le),
        abs_of_nonneg (pow_nonneg hψ.1.le 3)]
      nlinarith [pow_pos hψ.1 3, hψ.2]
    have hsub_sq : (fun ψ : ℝ ↦ Real.tanh ψ ^ 2 - ψ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ψ ↦ ψ ^ 3) := by
      refine (hprod.trans h4).congr' ?_ EventuallyEq.rfl
      exact Eventually.of_forall fun ψ ↦ by ring
    exact hsub_sq.const_mul_left ((1 / 2 : ℝ) * β ^ 2)
  have hcomb := (h1''.add h_lin).add h_quad
  refine hcomb.congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun ψ ↦ by
    rw [hβ_eq]
    field_simp [hD.ne']
    ring

/-! ### 2. Breather Degeneration Limit from 2-Periodic Solutions (Eqs. (14a)–(14b)) -/

private noncomputable def twoPerCoshShift (c η₀ : ℝ) (z : ℂ) (t : ℝ) (σ ψ : ℝ) : ℂ :=
  Complex.exp (I * ((c * Real.tanh ψ : ℝ) : ℂ) * twCoordC c η₀ z t + (σ : ℂ) * (ψ : ℂ))

private lemma tendsto_twoPerCoshShift (c η₀ : ℝ) (z : ℂ) (t : ℝ) (σ : ℝ) :
    Tendsto (twoPerCoshShift c η₀ z t σ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hth : Tendsto (fun ψ : ℝ ↦ ((c * Real.tanh ψ : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ψ : ℝ ↦ c * Real.tanh ψ) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul tendsto_tanh_zero
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp h0
  have hψ : Tendsto (fun ψ : ℝ ↦ (ψ : ℂ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto
  have harg : Tendsto (fun ψ : ℝ ↦ I * ((c * Real.tanh ψ : ℝ) : ℂ) * twCoordC c η₀ z t +
      (σ : ℂ) * (ψ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htot := (((tendsto_const_nhds (x := I)).mul hth).mul
      (tendsto_const_nhds (x := twCoordC c η₀ z t))).add
      ((tendsto_const_nhds (x := (σ : ℂ))).mul hψ)
    simpa only [mul_zero, zero_mul, add_zero] using htot.mono_left nhdsWithin_le_nhds
  change Tendsto (fun ψ : ℝ ↦ Complex.exp (I * ((c * Real.tanh ψ : ℝ) : ℂ) *
      twCoordC c η₀ z t + (σ : ℂ) * (ψ : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1)
  rw [← Complex.exp_zero]
  exact Complex.continuous_exp.continuousAt.tendsto.comp harg

private lemma tendsto_one_sub_twoPerCoshShift_div (c η₀ : ℝ) (z : ℂ) (t : ℝ) (σ : ℝ) :
    Tendsto (fun ψ : ℝ ↦ (1 - twoPerCoshShift c η₀ z t σ ψ) / (ψ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(σ : ℂ) - I * (c : ℂ) * twCoordC c η₀ z t)) := by
  let g : ℝ → ℂ := fun ψ ↦
    I * ((c * Real.tanh ψ : ℝ) : ℂ) * twCoordC c η₀ z t + (σ : ℂ) * (ψ : ℂ)
  have hg_tanh : HasDerivAt (fun ψ : ℝ ↦ ((c * Real.tanh ψ : ℝ) : ℂ)) (c : ℂ) 0 := by
    have h1 : HasDerivAt (fun ψ : ℝ ↦ c * Real.tanh ψ) c 0 := by
      simpa only [mul_one] using hasDerivAt_tanh_zero.const_mul c
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1
  have hg_deriv : HasDerivAt g (I * (c : ℂ) * twCoordC c η₀ z t + (σ : ℂ)) 0 := by
    have hψ : HasDerivAt (fun ψ : ℝ ↦ (ψ : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
    have htot := ((hg_tanh.const_mul I).mul_const (twCoordC c η₀ z t)).add
      (hψ.const_mul (σ : ℂ))
    refine htot.congr_deriv ?_
    ring
  have hcexp_deriv : HasDerivAt (fun ψ : ℝ ↦ 1 - Complex.exp (g ψ))
      (-(I * (c : ℂ) * twCoordC c η₀ z t + (σ : ℂ))) 0 := by
    have h1 := (hg_deriv.cexp).const_sub 1
    refine h1.congr_deriv ?_
    simp [g]
  have hslope : Tendsto (fun ψ : ℝ ↦ (1 - Complex.exp (g ψ)) / (ψ : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(σ : ℂ) - I * (c : ℂ) * twCoordC c η₀ z t)) := by
    have h0 : Tendsto (slope (fun ψ : ℝ ↦ 1 - Complex.exp (g ψ)) 0) (𝓝[≠] (0 : ℝ))
        (𝓝 (-(I * (c : ℂ) * twCoordC c η₀ z t + (σ : ℂ)))) := hcexp_deriv.tendsto_slope
    have hg0 : 1 - Complex.exp (g 0) = 0 := by simp [g]
    rw [show -(I * (c : ℂ) * twCoordC c η₀ z t + (σ : ℂ)) =
        -(σ : ℂ) - I * (c : ℂ) * twCoordC c η₀ z t by ring] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ψ (hψ : ψ ≠ 0)
    simp [slope, sub_zero, hg0, Complex.real_smul, div_eq_inv_mul]
  exact hslope.mono_left (nhdsWithin_mono 0 fun _ hy ↦ ne_of_gt hy)

private lemma tendsto_one_sub_alpha_div_psi {k φ c : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) :
    Tendsto
      (fun ψ : ℝ ↦ ((1 - twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ)
        k (c * Real.tanh ψ) : ℝ) : ℂ) / (ψ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (breatherBeta (c0 k φ) c k : ℂ)) := by
  let β : ℝ := breatherBeta (c0 k φ) c k
  have hBig := twoPeriodicAlpha_tanh_isBigO_psi hk hφ hc hreg
  have hrem_tendsto : Tendsto (fun ψ : ℝ ↦
      (twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) -
        (1 - β * ψ + (1 / 2 : ℝ) * β ^ 2 * ψ ^ 2)) / ψ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨C, _, hbound⟩ := hBig.exists_pos
    have hC0 : Tendsto (fun ψ : ℝ ↦ C * ψ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun ψ : ℝ ↦ C * ψ ^ 2) (𝓝 (0 : ℝ)) (𝓝 (C * (0 : ℝ) ^ 2)) :=
        (tendsto_const_nhds (x := C)).mul (continuousAt_id.tendsto.pow 2)
      rw [zero_pow two_ne_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC0
      (Eventually.of_forall fun ψ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, hbound.bound] with ψ (hψ : 0 < ψ) hψb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hψ]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hψ 3)] at hψb
    calc |twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) -
          (1 - β * ψ + 1 / 2 * β ^ 2 * ψ ^ 2)| / ψ
        ≤ (C * ψ ^ 3) / ψ := div_le_div_of_nonneg_right hψb hψ.le
      _ = C * ψ ^ 2 := by field_simp [hψ.ne']
  have hreal : Tendsto (fun ψ : ℝ ↦
      (1 - twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ)) / ψ)
      (𝓝[>] (0 : ℝ)) (𝓝 β) := by
    have hpoly : Tendsto (fun ψ : ℝ ↦ β - (1 / 2 : ℝ) * β ^ 2 * ψ) (𝓝[>] (0 : ℝ)) (𝓝 β) := by
      have h1 : Tendsto (fun ψ : ℝ ↦ (1 / 2 : ℝ) * β ^ 2 * ψ) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [id_eq, mul_zero] using
          (tendsto_const_nhds (x := (1 / 2 : ℝ) * β ^ 2)).mul
            (continuousAt_id (x := (0 : ℝ))).tendsto
      have h0 : Tendsto (fun ψ : ℝ ↦ β - (1 / 2 : ℝ) * β ^ 2 * ψ) (𝓝 (0 : ℝ)) (𝓝 (β - 0)) :=
        (tendsto_const_nhds (x := β)).sub h1
      simpa only [sub_zero] using h0.mono_left nhdsWithin_le_nhds
    have hsub := hpoly.sub hrem_tendsto
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
    field_simp [hψ.ne']
    ring
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hC.congr' ?_
  exact Eventually.of_forall fun ψ ↦ by
    simp only [Function.comp_def, Complex.ofReal_div]

private lemma exp_tw_shift_pi {c η₀ ψ σ : ℝ} (hc : 0 < c) (hψ : 0 < ψ) (z : ℂ) (t : ℝ) :
    Complex.exp (I * ((c * Real.tanh ψ : ℝ) : ℂ) *
        twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
        (σ : ℂ) * (ψ : ℂ)) =
      -twoPerCoshShift c η₀ z t σ ψ := by
  let κ : ℝ := c * Real.tanh ψ
  have hth : 0 < Real.tanh ψ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hψ) (Real.cosh_pos ψ)
  have hκ_pos : 0 < κ := mul_pos hc hth
  have hc0_eq : c0 κ ψ = c := c0_tanh_eq hψ
  have hκ_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
  have htw : twCoordC (c0 κ ψ) (η₀ - Real.pi / κ) z t =
      twCoordC c η₀ z t + (Real.pi : ℂ) / (κ : ℂ) := by
    rw [hc0_eq, twCoordC_def, twCoordC_def, Complex.ofReal_sub, Complex.ofReal_div]
    ring
  have harg : I * (κ : ℂ) * twCoordC (c0 κ ψ) (η₀ - Real.pi / κ) z t + (σ : ℂ) * (ψ : ℂ) =
      (I * (κ : ℂ) * twCoordC c η₀ z t + (σ : ℂ) * (ψ : ℂ)) + (Real.pi : ℂ) * I := by
    rw [htw]
    field_simp [hκ_ne]
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  dsimp only [twoPerCoshShift, κ]
  ring

private lemma tendsto_twoPerGen_div_psi {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|)
    (z : ℂ) (t : ℝ) (σ : ℝ) :
    let W₁ : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (σ : ℂ) * (φ : ℂ))
    Tendsto
      (fun ψ : ℝ ↦
        (1 + (twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℂ) * W₁ +
          (twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℂ) *
            Complex.exp (I * ((c * Real.tanh ψ : ℝ) : ℂ) *
              twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
              (σ : ℂ) * (ψ : ℂ)) +
          Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t +
            I * ((c * Real.tanh ψ : ℝ) : ℂ) *
              twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
            (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))) / (ψ : ℂ))
      (𝓝[>] 0)
      (𝓝 ((breatherBeta (c0 k φ) c k : ℂ) * (1 - W₁) -
        ((σ : ℂ) + I * (c : ℂ) * twCoordC c η₀ z t) * (1 + W₁))) := by
  intro W₁
  have h_eq : ∀ᶠ ψ : ℝ in 𝓝[>] (0 : ℝ),
      (1 + (twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℂ) * W₁ +
        (twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℂ) *
          Complex.exp (I * ((c * Real.tanh ψ : ℝ) : ℂ) *
            twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
            (σ : ℂ) * (ψ : ℂ)) +
        Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t +
          I * ((c * Real.tanh ψ : ℝ) : ℂ) *
            twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
          (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))) / (ψ : ℂ) =
      ((1 - twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℝ) : ℂ) /
        (ψ : ℂ) * (twoPerCoshShift c η₀ z t σ ψ - W₁) +
      (1 - twoPerCoshShift c η₀ z t σ ψ) / (ψ : ℂ) * (1 + W₁) := by
    filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
    have hexp2 := exp_tw_shift_pi (η₀ := η₀) (σ := σ) hc hψ z t
    have hexp12 : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t +
        I * ((c * Real.tanh ψ : ℝ) : ℂ) *
          twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
        (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ)) =
        W₁ * (-twoPerCoshShift c η₀ z t σ ψ) := by
      have hsum : I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t +
          I * ((c * Real.tanh ψ : ℝ) : ℂ) *
            twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
          (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ) =
          (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (σ : ℂ) * (φ : ℂ)) +
          (I * ((c * Real.tanh ψ : ℝ) : ℂ) *
            twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
            (σ : ℂ) * (ψ : ℂ)) := by ring
      rw [hsum, Complex.exp_add, hexp2]
    rw [hexp2, hexp12]
    have hψ_ne : (ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ.ne'
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hψ_ne]
    ring
  rw [tendsto_congr' h_eq]
  have hα := tendsto_one_sub_alpha_div_psi hk hφ hc hreg
  have hE := tendsto_twoPerCoshShift c η₀ z t σ
  have hE_div := tendsto_one_sub_twoPerCoshShift_div c η₀ z t σ
  have hlim : Tendsto (fun ψ : ℝ ↦
      ((1 - twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℝ) : ℂ) /
        (ψ : ℂ) * (twoPerCoshShift c η₀ z t σ ψ - W₁) +
      (1 - twoPerCoshShift c η₀ z t σ ψ) / (ψ : ℂ) * (1 + W₁))
      (𝓝[>] 0)
      (𝓝 ((breatherBeta (c0 k φ) c k : ℂ) * (1 - W₁) +
        (-(σ : ℂ) - I * (c : ℂ) * twCoordC c η₀ z t) * (1 + W₁))) :=
    (hα.mul (hE.sub (tendsto_const_nhds (x := W₁)))).add
      (hE_div.mul (tendsto_const_nhds (x := 1 + W₁)))
  convert hlim using 2
  ring

/-- Limit of `twoPeriodicFC / ψ` as `ψ → 0⁺` to `singleBreatherFC` (Eq. (14a)). -/
theorem tendsto_twoPeriodicFC_div_psi {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (z : ℂ) (t : ℝ) :
    Tendsto
      (fun ψ : ℝ ↦
        twoPeriodicFC k φ ξ₀ (c * Real.tanh ψ) ψ (η₀ - Real.pi / (c * Real.tanh ψ)) z t /
          (ψ : ℂ))
      (𝓝[>] 0) (𝓝 (singleBreatherFC k φ ξ₀ c η₀ z t)) := by
  have h := tendsto_twoPerGen_div_psi (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg z t 1
  simpa only [twoPeriodicFC_def, singleBreatherFC_def, Complex.ofReal_one, one_mul] using h

/-- Limit of `twoPeriodicF'C / ψ` as `ψ → 0⁺` to `singleBreatherF'C` (Eq. (14b)). -/
theorem tendsto_twoPeriodicF'C_div_psi {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (z : ℂ) (t : ℝ) :
    Tendsto
      (fun ψ : ℝ ↦
        twoPeriodicF'C k φ ξ₀ (c * Real.tanh ψ) ψ (η₀ - Real.pi / (c * Real.tanh ψ)) z t /
          (ψ : ℂ))
      (𝓝[>] 0) (𝓝 (singleBreatherF'C k φ ξ₀ c η₀ z t)) := by
  have h := tendsto_twoPerGen_div_psi (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg z t (-1)
  convert h using 2
  · simp only [twoPeriodicF'C_def, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    ring_nf
  · rw [singleBreatherF'C_def]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    ring_nf

private lemma singleBreather_eq_logDeriv_im {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    singleBreather k φ ξ₀ c η₀ x t =
      -k + 2 * (deriv (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x /
        singleBreatherF k φ ξ₀ c η₀ x t).im := by
  have h1 := singleBreather_eq_hirotaWave_real (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
  have hdiff : DifferentiableAt ℝ (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x := by
    have hfun : (fun y : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ y t) = fun y : ℝ ↦
        (breatherBeta (c0 k φ) c k : ℂ) *
            (1 - Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ))) -
          (1 + I * (c : ℂ) * twCoordC c η₀ (y : ℂ) t) *
            (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ))) :=
      funext fun y ↦ by rw [singleBreatherF_def, singleBreatherFC_def]
    rw [hfun]
    have hw := (((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const
      (φ : ℂ)).cexp.differentiableAt
    have hlin := ((hasDerivAt_twCoordC_x c η₀ x t).const_mul
      (I * (c : ℂ))).const_add 1 |>.differentiableAt
    exact ((hw.const_sub 1).const_mul _).sub (hlin.mul (hw.const_add 1))
  let cfac : ℝ → ℂ := fun τ ↦
    -Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * τ + ξ₀ : ℝ) : ℂ))
  have h2 := hirotaWave_eq_of_conj_factor (c := cfac) (k := k) hdiff
    (singleBreatherF_ne_zero hk hφ hc hreg x t) (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (fun y ↦ singleBreatherF'_eq_conj k φ ξ₀ c η₀ y t)
  rw [← h1, h2]

private lemma deriv_singleBreatherF_x (k φ ξ₀ c η₀ x t : ℝ) :
    deriv (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x =
      -I * (c : ℂ) -
        I * ((c : ℂ) + (k : ℂ) * ((breatherBeta (c0 k φ) c k : ℂ) + 1 +
          I * (c : ℂ) * twCoordC c η₀ (x : ℂ) t)) *
          Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t + (φ : ℂ)) := by
  have hfun : (fun y : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ y t) = fun y : ℝ ↦
      (breatherBeta (c0 k φ) c k : ℂ) *
          (1 - Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ))) -
        (1 + I * (c : ℂ) * twCoordC c η₀ (y : ℂ) t) *
          (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ))) :=
    funext fun y ↦ by rw [singleBreatherF_def, singleBreatherFC_def]
  rw [hfun]
  have hw := (((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const
    (φ : ℂ)).cexp
  have hlin := ((hasDerivAt_twCoordC_x c η₀ x t).const_mul (I * (c : ℂ))).const_add 1
  have hd := ((hw.const_sub 1).const_mul (breatherBeta (c0 k φ) c k : ℂ)).sub
    (hlin.mul (hw.const_add 1))
  convert hd.deriv using 1
  ring

/-- Pointwise convergence of `twoPeriodicWave` to `singleBreather` as `ψ → 0⁺`. -/
theorem tendsto_twoPeriodicWave_singleBreather {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    Tendsto
      (fun ψ : ℝ ↦
        twoPeriodicWave k φ ξ₀ (c * Real.tanh ψ) ψ (η₀ - Real.pi / (c * Real.tanh ψ)) x t)
      (𝓝[>] 0) (𝓝 (singleBreather k φ ξ₀ c η₀ x t)) := by
  have hκ_lim : Tendsto (fun ψ : ℝ ↦ c * Real.tanh ψ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ψ : ℝ ↦ c * Real.tanh ψ) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_tanh_zero
    exact h0.mono_left nhdsWithin_le_nhds
  have hreg_ev : ∀ᶠ ψ : ℝ in 𝓝[>] (0 : ℝ),
      (|k| + |c * Real.tanh ψ|) ^ 2 < (c0 (c * Real.tanh ψ) ψ - c0 k φ) ^ 2 := by
    have hk2 : k ^ 2 < (c - c0 k φ) ^ 2 := k_sq_lt_sub_sq hk hreg
    have hlt : (|k| + |0|) ^ 2 < (c - c0 k φ) ^ 2 := by simpa [abs_of_pos hk] using hk2
    have hcont : ContinuousAt (fun u : ℝ ↦ (|k| + |u|) ^ 2) 0 := by fun_prop
    have hev := hcont.tendsto.eventually (gt_mem_nhds hlt)
    filter_upwards [self_mem_nhdsWithin, hκ_lim.eventually hev] with ψ (hψ : 0 < ψ) hψlt
    rwa [c0_tanh_eq hψ]
  let W₁ : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t + (φ : ℂ))
  have hderiv_lim : Tendsto (fun ψ : ℝ ↦
      deriv (fun y ↦ twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ
        (η₀ - Real.pi / (c * Real.tanh ψ)) y t) x / (ψ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x)) := by
    have h_eq : ∀ᶠ ψ : ℝ in 𝓝[>] (0 : ℝ),
        deriv (fun y ↦ twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ
          (η₀ - Real.pi / (c * Real.tanh ψ)) y t) x / (ψ : ℂ) =
          I * (k : ℂ) * W₁ *
            (((twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) - 1 : ℝ) :
                ℂ) / (ψ : ℂ) +
              (1 - twoPerCoshShift c η₀ (x : ℂ) t 1 ψ) / (ψ : ℂ)) -
          I * ((c * Real.tanh ψ / ψ : ℝ) : ℂ) *
            ((twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℂ) + W₁) *
            twoPerCoshShift c η₀ (x : ℂ) t 1 ψ := by
      filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
      let κ : ℝ := c * Real.tanh ψ
      have hfx : HasDerivAt (fun y : ℝ ↦ twoPeriodicF k φ ξ₀ κ ψ (η₀ - Real.pi / κ) y t)
          (I * (k : ℂ) * (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) * W₁ +
            I * (κ : ℂ) * (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
              Complex.exp (I * (κ : ℂ) * twCoordC (c0 κ ψ) (η₀ - Real.pi / κ) (x : ℂ) t +
                (ψ : ℂ)) +
            I * ((k + κ : ℝ) : ℂ) *
              Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t +
                I * (κ : ℂ) * twCoordC (c0 κ ψ) (η₀ - Real.pi / κ) (x : ℂ) t +
                (φ : ℂ) + (ψ : ℂ))) x := by
        have hfun : (fun y : ℝ ↦ twoPeriodicF k φ ξ₀ κ ψ (η₀ - Real.pi / κ) y t) = fun y : ℝ ↦
            1 + (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
                  Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ)) +
              (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
                  Complex.exp (I * (κ : ℂ) * twCoordC (c0 κ ψ) (η₀ - Real.pi / κ) (y : ℂ) t +
                    (ψ : ℂ)) +
              Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t +
                I * (κ : ℂ) * twCoordC (c0 κ ψ) (η₀ - Real.pi / κ) (y : ℂ) t +
                (φ : ℂ) + (ψ : ℂ)) :=
          funext fun y ↦ twoPeriodicF_def k φ ξ₀ κ ψ (η₀ - Real.pi / κ) y t |>.trans
            (by simp [twCoordC_ofReal])
        rw [hfun]
        have h1 := (((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const
          (φ : ℂ)).cexp
        have h2 := (((hasDerivAt_twCoordC_x (c0 κ ψ) (η₀ - Real.pi / κ) x t).const_mul
          (I * (κ : ℂ))).add_const (ψ : ℂ)).cexp
        have h12 := (((((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add
          ((hasDerivAt_twCoordC_x (c0 κ ψ) (η₀ - Real.pi / κ) x t).const_mul
            (I * (κ : ℂ)))).add_const (φ : ℂ)).add_const (ψ : ℂ)).cexp
        refine ((((h1.const_mul _).const_add 1).add (h2.const_mul _)).add h12).congr_deriv ?_
        simp only [Pi.add_apply]
        dsimp only [W₁]
        push_cast
        ring
      rw [hfx.deriv]
      have hexp2 : Complex.exp (I * ((c * Real.tanh ψ : ℝ) : ℂ) *
          twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) (x : ℂ) t +
          (ψ : ℂ)) = -twoPerCoshShift c η₀ (x : ℂ) t 1 ψ := by
        simpa using exp_tw_shift_pi (η₀ := η₀) (σ := 1) hc hψ (x : ℂ) t
      have hexp12 : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t +
          I * ((c * Real.tanh ψ : ℝ) : ℂ) * twCoordC (c0 (c * Real.tanh ψ) ψ)
            (η₀ - Real.pi / (c * Real.tanh ψ)) (x : ℂ) t + (φ : ℂ) + (ψ : ℂ)) =
          W₁ * (-twoPerCoshShift c η₀ (x : ℂ) t 1 ψ) := by
        have hsum : I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t +
            I * ((c * Real.tanh ψ : ℝ) : ℂ) * twCoordC (c0 (c * Real.tanh ψ) ψ)
              (η₀ - Real.pi / (c * Real.tanh ψ)) (x : ℂ) t + (φ : ℂ) + (ψ : ℂ) =
            (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t + (φ : ℂ)) +
            (I * ((c * Real.tanh ψ : ℝ) : ℂ) * twCoordC (c0 (c * Real.tanh ψ) ψ)
              (η₀ - Real.pi / (c * Real.tanh ψ)) (x : ℂ) t + (ψ : ℂ)) := by ring
        rw [hsum, Complex.exp_add, hexp2]
      dsimp only [κ]
      rw [hexp2, hexp12]
      have hψ_ne : (ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ.ne'
      push_cast
      field_simp [hψ_ne]
      ring
    rw [tendsto_congr' h_eq]
    have hα_m1 : Tendsto (fun ψ : ℝ ↦
        ((twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) - 1 : ℝ) : ℂ) /
          (ψ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (-(breatherBeta (c0 k φ) c k : ℂ))) := by
      have h1 := (tendsto_one_sub_alpha_div_psi hk hφ hc hreg).neg
      refine h1.congr' ?_
      exact Eventually.of_forall fun ψ ↦ by push_cast; ring
    have hα_lim : Tendsto (fun ψ : ℝ ↦
        (twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h0 : Tendsto (fun ψ : ℝ ↦
          ((twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) - 1 : ℝ) :
            ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hψ_C : Tendsto (fun ψ : ℝ ↦ (ψ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
          simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        have hmul := hα_m1.mul hψ_C
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
        have hψ_ne : (ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ.ne'
        field_simp [hψ_ne]
      have h0' : Tendsto (fun ψ : ℝ ↦
          (twoPeriodicAlpha (c0 k φ) (c0 (c * Real.tanh ψ) ψ) k (c * Real.tanh ψ) : ℂ) - 1)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine h0.congr' ?_
        exact Eventually.of_forall fun ψ ↦ by push_cast; rfl
      simpa only [sub_add_cancel, zero_add] using h0'.add (tendsto_const_nhds (x := (1 : ℂ)))
    have hκ_div : Tendsto (fun ψ : ℝ ↦ ((c * Real.tanh ψ / ψ : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (c : ℂ)) := by
      have hth : Tendsto (fun ψ : ℝ ↦ c * (Real.tanh ψ / ψ)) (𝓝[>] (0 : ℝ)) (𝓝 (c * 1)) :=
        tendsto_const_nhds.mul (tendsto_tanh_div_zero.mono_left
          (nhdsWithin_mono 0 fun _ hy ↦ ne_of_gt hy))
      rw [mul_one] at hth
      have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hth
      refine hC.congr' ?_
      exact Eventually.of_forall fun ψ ↦ by simp only [Function.comp_def]; congr 1; ring
    have hE := tendsto_twoPerCoshShift c η₀ (x : ℂ) t 1
    have hE_div := tendsto_one_sub_twoPerCoshShift_div c η₀ (x : ℂ) t 1
    have hlim :=
      ((tendsto_const_nhds (x := I * (k : ℂ) * W₁)).mul (hα_m1.add hE_div)).sub
        ((((tendsto_const_nhds (x := I)).mul hκ_div).mul
          (hα_lim.add (tendsto_const_nhds (x := W₁)))).mul hE)
    convert hlim using 1
    rw [deriv_singleBreatherF_x]
    dsimp only [W₁]
    simp only [Complex.ofReal_one]
    ring
  have hf_lim : Tendsto (fun ψ : ℝ ↦
      twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ (η₀ - Real.pi / (c * Real.tanh ψ)) x t / (ψ : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (singleBreatherF k φ ξ₀ c η₀ x t)) :=
    tendsto_twoPeriodicFC_div_psi (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg (x : ℂ) t
  have hquot_lim : Tendsto (fun ψ : ℝ ↦
      deriv (fun y ↦ twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ
        (η₀ - Real.pi / (c * Real.tanh ψ)) y t) x /
      twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ (η₀ - Real.pi / (c * Real.tanh ψ)) x t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x /
        singleBreatherF k φ ξ₀ c η₀ x t)) := by
    have hdiv := hderiv_lim.div hf_lim (singleBreatherF_ne_zero hk hφ hc hreg x t)
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
    have hψ_ne : (ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ.ne'
    simp only [Pi.div_apply]
    field_simp [hψ_ne]
  have him_lim : Tendsto (fun ψ : ℝ ↦
      -(k + c * Real.tanh ψ) + 2 * (deriv (fun y ↦ twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ
        (η₀ - Real.pi / (c * Real.tanh ψ)) y t) x /
        twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ (η₀ - Real.pi / (c * Real.tanh ψ)) x t).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-k + 2 * (deriv (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x /
        singleBreatherF k φ ξ₀ c η₀ x t).im)) := by
    have h1 : Tendsto (fun ψ : ℝ ↦ -(k + c * Real.tanh ψ)) (𝓝[>] (0 : ℝ)) (𝓝 (-k)) := by
      have h0 : Tendsto (fun ψ : ℝ ↦ -(k + c * Real.tanh ψ)) (𝓝[>] (0 : ℝ)) (𝓝 (-(k + 0))) :=
        (tendsto_const_nhds.add hκ_lim).neg
      simpa using h0
    have h2 : Tendsto (fun ψ : ℝ ↦ (deriv (fun y ↦ twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ
        (η₀ - Real.pi / (c * Real.tanh ψ)) y t) x /
        twoPeriodicF k φ ξ₀ (c * Real.tanh ψ) ψ (η₀ - Real.pi / (c * Real.tanh ψ)) x t).im)
        (𝓝[>] (0 : ℝ))
        (𝓝 (deriv (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) x /
          singleBreatherF k φ ξ₀ c η₀ x t).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hquot_lim
    exact h1.add (tendsto_const_nhds.mul h2)
  rw [← singleBreather_eq_logDeriv_im hk hφ hc hreg x t] at him_lim
  refine him_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hreg_ev] with ψ (hψ : 0 < ψ) hψreg
  have hth : 0 < Real.tanh ψ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hψ) (Real.cosh_pos ψ)
  have hf0 := twoPeriodicF_ne_zero (ξ₀ := ξ₀) (η₀ := η₀ - Real.pi / (c * Real.tanh ψ))
    (mul_pos hk hφ) (mul_pos (mul_pos hc hth) hψ) hψreg x t
  rw [twoPeriodicWave_def, hirotaWave_def, twoPeriodic_hirotaWaveC_eq_real hf0, ofReal_re]

end Papers.arxiv_2312_10268

end
