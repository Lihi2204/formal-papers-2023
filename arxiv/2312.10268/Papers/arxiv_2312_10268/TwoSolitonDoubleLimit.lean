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

public import Papers.arxiv_2312_10268.TwoSolitonDegeneration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# 2-Soliton Double-Limit Expansion and Remainder Discrepancy

This module formalizes the double-limit asymptotic analysis sending the 2-periodic Hirota pair
`twoPeriodicFC` and `twoPeriodicF'C` (with `k = c₀ tanh φ`, `κ = c tanh ψ`, and π-shifted phases)
to the 2-soliton Hirota pair `(twoSolitonFC, twoSolitonF'C)` as `(φ, ψ) → (0⁺, 0⁺)` from Jinbing
Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the
traveling periodic background* (`arXiv:2312.10268v1`), under standard Lean axioms. In particular, it
disproves the claimed $\mathcal{O}(\phi^2 \psi^2)$ remainder along the diagonal
$\phi = \psi \to 0^+$ (cubic remainder slopes $\pm 9$) and establishes the sharp
$\mathcal{O}(\phi \psi (\phi + \psi))$ remainder bound.

## Main declarations

- `Papers.arxiv_2312_10268.tendsto_twoPeriodicFC_sub_twoSoliton_div_cube` and
  `Papers.arxiv_2312_10268.tendsto_twoPeriodicF'C_sub_twoSoliton_div_cube`: exact cubic
  remainder slopes $\pm 9$ along $\phi = \psi \to 0^+$ at $c_0 = 1$, $c = 2$,
  $\xi_0 = \eta_0 = z = t = 0$.
- `Papers.arxiv_2312_10268.twoPeriodicFC_not_isBigO_sq_mul_sq` and
  `Papers.arxiv_2312_10268.twoPeriodicF'C_not_isBigO_sq_mul_sq`: disproofs of the claimed
  $\mathcal{O}(\phi^2 \psi^2)$ double-limit remainder.
- `Papers.arxiv_2312_10268.twoPeriodicFC_double_limit_isBigO` and
  `Papers.arxiv_2312_10268.twoPeriodicF'C_double_limit_isBigO`: sharp
  $\mathcal{O}(\phi \psi (\phi + \psi))$ double-limit remainder bounds for all $c_0, c > 0$ with
  $c \neq c_0$.

## Source correspondence

- `BObreathersRev.tex`, lines 311–320 (Section 2, 2-soliton
  double limit).

## Formalization Notes

- `BObreathersRev.tex`, lines 316, 318 (`arXiv:2312.10268v1`):
  the displayed expansions of `f(x, t)` and `f'(x, t)` claim remainder
  $\mathcal{O}(\phi^2 \psi^2)$, which is falsified along $\phi = \psi \to 0^+$ at $c_0 = 1$,
  $c = 2$, $\xi_0 = \eta_0 = z = t = 0$ where the cubic slopes are $\pm 9$; the sharp remainder
  is $\mathcal{O}(\phi \psi (\phi + \psi))$.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Asymptotics

/-! ### 1. Local Exponential and Coupling Helpers -/

private lemma hasDerivAt_tanh_real_dl (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  have hch := (Real.cosh_pos t).ne'
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch).congr_deriv ?_
  have hsc := Real.cosh_sq_sub_sinh_sq t; field_simp [hch]

private lemma tanh_pos_of_pos_dl {φ : ℝ} (hφ : 0 < φ) : 0 < Real.tanh φ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hφ) (Real.cosh_pos φ)

private noncomputable def sbCoshShiftDL (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) (σ φ : ℝ) : ℂ :=
  Complex.exp (I * ((c₀ * Real.tanh φ : ℝ) : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ) * (φ : ℂ))

private lemma exp_sb_shift_pi_dl {c₀ ξ₀ φ σ : ℝ} (hc₀ : 0 < c₀) (hφ : 0 < φ) (z : ℂ)
    (t : ℝ) :
    Complex.exp (I * ((c₀ * Real.tanh φ : ℝ) : ℂ) *
        twCoordC (c0 (c₀ * Real.tanh φ) φ) (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) z t +
        (σ : ℂ) * (φ : ℂ)) =
      -sbCoshShiftDL c₀ ξ₀ z t σ φ := by
  let k : ℝ := c₀ * Real.tanh φ
  have hk_ne : (k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hc₀ (tanh_pos_of_pos_dl hφ)).ne'
  have htw : twCoordC (c0 k φ) (ξ₀ - Real.pi / k) z t =
      twCoordC c₀ ξ₀ z t + (Real.pi : ℂ) / (k : ℂ) := by
    rw [c0_tanh_eq hφ, twCoordC_def, twCoordC_def, Complex.ofReal_sub, Complex.ofReal_div]; ring
  have harg : I * (k : ℂ) * twCoordC (c0 k φ) (ξ₀ - Real.pi / k) z t + (σ : ℂ) * (φ : ℂ) =
      (I * (k : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ) * (φ : ℂ)) + (Real.pi : ℂ) * I := by
    rw [htw]; field_simp [hk_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; dsimp only [sbCoshShiftDL, k]; ring

private noncomputable def twoSolGenDL (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (1 + (σ : ℂ) * I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t) *
    (1 + (σ : ℂ) * I * (c : ℂ) * twCoordC c η₀ z t) +
    ((4 * c * c₀ / (c - c₀) ^ 2 : ℝ) : ℂ)

private lemma twoSolGenDL_one (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoSolGenDL c₀ ξ₀ c η₀ 1 z t = twoSolitonFC c₀ ξ₀ c η₀ z t := by
  simp only [twoSolGenDL, twoSolitonFC_def, Complex.ofReal_one, one_mul]

private lemma twoSolGenDL_neg_one (c₀ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoSolGenDL c₀ ξ₀ c η₀ (-1) z t = twoSolitonF'C c₀ ξ₀ c η₀ z t := by
  simp only [twoSolGenDL, twoSolitonF'C_def, Complex.ofReal_neg, Complex.ofReal_one]
  ring_nf

private lemma tanh_bounds {φ : ℝ} (hφ : 0 ≤ φ) :
    0 ≤ Real.tanh φ ∧ Real.tanh φ ≤ φ ∧ φ - Real.tanh φ ≤ φ ^ 3 := by
  have hth_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.tanh t := fun t ht ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le
  have hcont : Continuous Real.tanh :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_tanh_real_dl t).continuousAt
  have hg_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x - Real.tanh x) (Real.tanh t ^ 2) t :=
    fun t ↦ ((hasDerivAt_id t).sub (hasDerivAt_tanh_real_dl t)).congr_deriv (by ring)
  have hg : MonotoneOn (fun t : ℝ ↦ t - Real.tanh t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_id.sub hcont).continuousOn
      (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by rw [(hg_d t).deriv]; exact sq_nonneg _
  have hle1 : ∀ t : ℝ, 0 ≤ t → Real.tanh t ≤ t := fun t ht ↦ by
    have h0 := hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    simp only [sub_zero, Real.tanh_zero] at h0; linarith
  have hh_d : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 - (x - Real.tanh x)) (t ^ 2 - Real.tanh t ^ 2) t :=
    fun t ↦ ((((hasDerivAt_id t).pow 3).div_const 3).sub (hg_d t)).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hh : MonotoneOn (fun t : ℝ ↦ t ^ 3 / 3 - (t - Real.tanh t)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_pow 3).div_const 3).sub (continuous_id.sub hcont)).continuousOn
      (fun t _ ↦ (hh_d t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht0 : 0 ≤ t := mem_Ici.mp (interior_subset ht)
        rw [(hh_d t).deriv]; nlinarith [hth_nn t ht0, hle1 t ht0]
  have hle2 := hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr hφ) hφ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Real.tanh_zero] at hle2
  exact ⟨hth_nn φ hφ, hle1 φ hφ, by linarith [pow_nonneg hφ 3]⟩

/-! ### 2. Cubic Counterexample and Disproof of `O(φ^2 ψ^2)` Remainder -/

private noncomputable def twoPerShiftGen (c₀ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t φ ψ : ℝ) : ℂ :=
  let k : ℝ := c₀ * Real.tanh φ
  let κ : ℝ := c * Real.tanh ψ
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ' : ℂ := twCoordC (c0 k φ) (ξ₀ - Real.pi / k) z t
  let η' : ℂ := twCoordC (c0 κ ψ) (η₀ - Real.pi / κ) z t
  1 + α * Complex.exp (I * (k : ℂ) * ξ' + (σ : ℂ) * (φ : ℂ)) +
    α * Complex.exp (I * (κ : ℂ) * η' + (σ : ℂ) * (ψ : ℂ)) +
    Complex.exp (I * (k : ℂ) * ξ' + I * (κ : ℂ) * η' + (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))

private lemma twoPerShiftGen_eq {c₀ ξ₀ c η₀ σ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) (z : ℂ) (t : ℝ) :
    let u : ℂ := I * ((c₀ * Real.tanh φ : ℝ) : ℂ) * twCoordC c₀ ξ₀ z t + (σ : ℂ) * (φ : ℂ)
    let v : ℂ := I * ((c * Real.tanh ψ : ℝ) : ℂ) * twCoordC c η₀ z t + (σ : ℂ) * (ψ : ℂ)
    twoPerShiftGen c₀ ξ₀ c η₀ σ z t φ ψ = (1 - Complex.exp u) * (1 - Complex.exp v) +
      ((1 - twoPeriodicAlpha c₀ c (c₀ * Real.tanh φ) (c * Real.tanh ψ) : ℝ) : ℂ) *
        (Complex.exp u + Complex.exp v) := by
  intro u v
  have h1 := exp_sb_shift_pi_dl (ξ₀ := ξ₀) (σ := σ) hc₀ hφ z t
  have h2 := exp_sb_shift_pi_dl (ξ₀ := η₀) (σ := σ) hc hψ z t
  have h12 : Complex.exp (I * ((c₀ * Real.tanh φ : ℝ) : ℂ) *
      twCoordC (c0 (c₀ * Real.tanh φ) φ) (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) z t +
      I * ((c * Real.tanh ψ : ℝ) : ℂ) *
        twCoordC (c0 (c * Real.tanh ψ) ψ) (η₀ - Real.pi / (c * Real.tanh ψ)) z t +
      (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ)) =
      (-sbCoshShiftDL c₀ ξ₀ z t σ φ) * (-sbCoshShiftDL c η₀ z t σ ψ) := by
    rw [show ∀ a b c d : ℂ, a + b + c + d = (a + c) + (b + d) from fun _ _ _ _ ↦ by ring,
      Complex.exp_add, h1, h2]
  dsimp only [twoPerShiftGen]
  rw [h1, h2, h12, c0_tanh_eq hφ, c0_tanh_eq hψ]
  change 1 + (_ : ℂ) * (-sbCoshShiftDL c₀ ξ₀ z t σ φ) +
      (_ : ℂ) * (-sbCoshShiftDL c η₀ z t σ ψ) +
      (-sbCoshShiftDL c₀ ξ₀ z t σ φ) * (-sbCoshShiftDL c η₀ z t σ ψ) = _
  dsimp only [sbCoshShiftDL, u, v]; push_cast; ring

private lemma alpha_alg_bound {D k κ α : ℝ} (hD : 0 < D) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hkk : (k + κ) ^ 2 ≤ D / 16) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsq : α ^ 2 * (D - (κ - k) ^ 2) = D - (κ + k) ^ 2) :
    |1 - α - 2 * k * κ / D| ≤ 4 * k * κ * (8 * k * κ + 2 * (k - κ) ^ 2) / D ^ 2 := by
  have hksub : (k - κ) ^ 2 ≤ (k + κ) ^ 2 := by nlinarith
  have hDsub_pos : 0 < D - (k - κ) ^ 2 := by linarith
  have hα_sq_ge : 1 / 2 ≤ α ^ 2 := by
    have h1 : 1 / 2 * (D - (κ - k) ^ 2) ≤ α ^ 2 * (D - (κ - k) ^ 2) := by
      rw [hsq]
      linarith [sq_nonneg (κ - k), show (κ - k) ^ 2 = (k - κ) ^ 2 by ring,
        show (κ + k) ^ 2 = (k + κ) ^ 2 by ring]
    nlinarith [show 0 < D - (κ - k) ^ 2 by linarith [show (κ - k) ^ 2 = (k - κ) ^ 2 by ring]]
  have hα_ge : 1 / 2 ≤ α := by nlinarith
  have hden_pos : 0 < (D - (k - κ) ^ 2) * (1 + α) := by positivity
  have h1mα : 1 - α = 4 * k * κ / ((D - (k - κ) ^ 2) * (1 + α)) := by
    rw [eq_div_iff hden_pos.ne']
    calc (1 - α) * ((D - (k - κ) ^ 2) * (1 + α))
        = (D - (κ - k) ^ 2) - α ^ 2 * (D - (κ - k) ^ 2) := by ring
      _ = (D - (κ - k) ^ 2) - (D - (κ + k) ^ 2) := by rw [hsq]
      _ = 4 * k * κ := by ring
  have h1mα_le : D * (1 - α) ≤ 8 * k * κ := by
    rw [h1mα, mul_div_assoc', div_le_iff₀ hden_pos]
    have hden : D / 2 ≤ (D - (k - κ) ^ 2) * (1 + α) := by nlinarith
    nlinarith [mul_nonneg hk hκ]
  have hdiff : 1 - α - 2 * k * κ / D =
      4 * k * κ * (D * (1 - α) + (k - κ) ^ 2 * (1 + α)) /
        (2 * D * ((D - (k - κ) ^ 2) * (1 + α))) := by
    conv_lhs => rw [h1mα]
    field_simp [hD.ne', hden_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  have hnum : D * (1 - α) + (k - κ) ^ 2 * (1 + α) ≤ 8 * k * κ + 2 * (k - κ) ^ 2 := by
    nlinarith [sq_nonneg (k - κ)]
  exact div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos hD) (by nlinarith)

private lemma alpha_sub_half_r_bound {c₀ c φ ψ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) (hφ0 : 0 < φ) (hψ0 : 0 < ψ)
    (hφ_d : φ ≤ |c - c₀| / (4 * (c₀ + c))) (hψ_d : ψ ≤ |c - c₀| / (4 * (c₀ + c))) :
    |1 - twoPeriodicAlpha c₀ c (c₀ * Real.tanh φ) (c * Real.tanh ψ) -
        (2 * c * c₀ / (c - c₀) ^ 2) * (φ * ψ)| ≤
      (4 * c₀ * c / ((c - c₀) ^ 2) ^ 2 * (4 * c₀ * c + 4 * max (c₀ ^ 2) (c ^ 2)) +
        2 * c * c₀ / (c - c₀) ^ 2) * (φ * ψ * (φ ^ 2 + ψ ^ 2)) := by
  obtain ⟨h_thφ_nn, h_thφ_le, _⟩ := tanh_bounds hφ0.le
  obtain ⟨_, h_thψ_le, _⟩ := tanh_bounds hψ0.le
  set D : ℝ := (c - c₀) ^ 2
  set k : ℝ := c₀ * Real.tanh φ
  set κ : ℝ := c * Real.tanh ψ
  set α : ℝ := twoPeriodicAlpha c₀ c k κ
  have hk_nn : 0 ≤ k := by positivity
  have hκ_nn : 0 ≤ κ := by positivity
  have hk_le : k ≤ c₀ * φ := mul_le_mul_of_nonneg_left h_thφ_le hc₀.le
  have hκ_le : κ ≤ c * ψ := mul_le_mul_of_nonneg_left h_thψ_le hc.le
  have hD : 0 < D := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hkk_sq : (k + κ) ^ 2 ≤ D / 16 := by
    have hkk : k + κ ≤ |c - c₀| / 4 :=
      (add_le_add hk_le hκ_le).trans ((add_le_add (mul_le_mul_of_nonneg_left hφ_d hc₀.le)
        (mul_le_mul_of_nonneg_left hψ_d hc.le)).trans_eq (by
          field_simp [(by positivity : c₀ + c ≠ 0)]))
    exact (pow_le_pow_left₀ (by positivity) hkk 2).trans_eq
      (by dsimp only [D]; rw [div_pow, sq_abs]; norm_num)
  have hreg : (|k| + |κ|) ^ 2 < D := by rw [abs_of_nonneg hk_nn, abs_of_nonneg hκ_nn]; linarith
  have h1 := alpha_alg_bound hD hk_nn hκ_nn hkk_sq (twoPeriodicAlpha_pos hreg).le
    (twoPeriodicAlpha_lt_one (mul_pos (mul_pos hc₀ (tanh_pos_of_pos_dl hφ0))
      (mul_pos hc (tanh_pos_of_pos_dl hψ0))) hreg).le (twoPeriodicAlpha_sq_mul hreg)
  have hbound1 : |1 - α - 2 * k * κ / D| ≤
      4 * c₀ * c / D ^ 2 * (4 * c₀ * c + 4 * max (c₀ ^ 2) (c ^ 2)) *
        (φ * ψ * (φ ^ 2 + ψ ^ 2)) := by
    have hpp : 2 * (φ * ψ) ≤ φ ^ 2 + ψ ^ 2 := by nlinarith [sq_nonneg (φ - ψ)]
    have hkk2 : (k - κ) ^ 2 ≤ 2 * (k ^ 2 + κ ^ 2) := by nlinarith [sq_nonneg (k + κ)]
    have hk2 : k ^ 2 ≤ c₀ ^ 2 * φ ^ 2 := (pow_le_pow_left₀ hk_nn hk_le 2).trans_eq (by ring)
    have hκ2 : κ ^ 2 ≤ c ^ 2 * ψ ^ 2 := (pow_le_pow_left₀ hκ_nn hκ_le 2).trans_eq (by ring)
    have hkκ : k * κ ≤ c₀ * c * (φ * ψ) :=
      (mul_le_mul hk_le hκ_le hκ_nn (by positivity)).trans_eq (by ring)
    have h3 : c₀ ^ 2 * φ ^ 2 ≤ max (c₀ ^ 2) (c ^ 2) * φ ^ 2 := by gcongr; exact le_max_left _ _
    have h4 : c ^ 2 * ψ ^ 2 ≤ max (c₀ ^ 2) (c ^ 2) * ψ ^ 2 := by gcongr; exact le_max_right _ _
    have h8 : 8 * k * κ ≤ 4 * c₀ * c * (φ ^ 2 + ψ ^ 2) := by
      calc 8 * k * κ = 8 * (k * κ) := by ring
        _ ≤ 8 * (c₀ * c * (φ * ψ)) := mul_le_mul_of_nonneg_left hkκ (by norm_num)
        _ = 4 * c₀ * c * (2 * (φ * ψ)) := by ring
        _ ≤ 4 * c₀ * c * (φ ^ 2 + ψ ^ 2) := mul_le_mul_of_nonneg_left hpp (by positivity)
    have hkk_ub : 8 * k * κ + 2 * (k - κ) ^ 2 ≤
        (4 * c₀ * c + 4 * max (c₀ ^ 2) (c ^ 2)) * (φ ^ 2 + ψ ^ 2) := by linarith
    have h4kκ : 4 * k * κ ≤ 4 * (c₀ * c * (φ * ψ)) := by
      calc 4 * k * κ = 4 * (k * κ) := by ring
        _ ≤ 4 * (c₀ * c * (φ * ψ)) := mul_le_mul_of_nonneg_left hkκ (by norm_num)
    calc |1 - α - 2 * k * κ / D|
        ≤ 4 * k * κ * (8 * k * κ + 2 * (k - κ) ^ 2) / D ^ 2 := h1
      _ ≤ 4 * (c₀ * c * (φ * ψ)) *
            ((4 * c₀ * c + 4 * max (c₀ ^ 2) (c ^ 2)) * (φ ^ 2 + ψ ^ 2)) / D ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul h4kκ hkk_ub (by positivity) (by positivity))
            (sq_nonneg D)
      _ = 4 * c₀ * c / D ^ 2 * (4 * c₀ * c + 4 * max (c₀ ^ 2) (c ^ 2)) *
            (φ * ψ * (φ ^ 2 + ψ ^ 2)) := by ring
  have hbound2 : |2 * k * κ / D - (2 * c * c₀ / D) * (φ * ψ)| ≤
      (2 * c * c₀ / D) * (φ * ψ * (φ ^ 2 + ψ ^ 2)) := by
    rw [show 2 * k * κ / D - (2 * c * c₀ / D) * (φ * ψ) =
        (2 * c * c₀ / D) * (Real.tanh φ * Real.tanh ψ - φ * ψ) by ring,
      abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show Real.tanh φ * Real.tanh ψ - φ * ψ =
        Real.tanh φ * (Real.tanh ψ - ψ) + (Real.tanh φ - φ) * ψ by ring]
    calc |Real.tanh φ * (Real.tanh ψ - ψ) + (Real.tanh φ - φ) * ψ|
        ≤ |Real.tanh φ * (Real.tanh ψ - ψ)| + |(Real.tanh φ - φ) * ψ| := abs_add_le _ _
      _ = Real.tanh φ * (ψ - Real.tanh ψ) + (φ - Real.tanh φ) * ψ := by
          rw [abs_mul, abs_mul, abs_of_nonneg h_thφ_nn, abs_of_pos hψ0,
            abs_sub_comm (Real.tanh ψ) ψ, abs_sub_comm (Real.tanh φ) φ,
            abs_of_nonneg (sub_nonneg.mpr h_thψ_le), abs_of_nonneg (sub_nonneg.mpr h_thφ_le)]
      _ ≤ φ * ψ ^ 3 + φ ^ 3 * ψ := by gcongr
      _ = φ * ψ * (φ ^ 2 + ψ ^ 2) := by ring
  rw [show 1 - α - (2 * c * c₀ / D) * (φ * ψ) =
      (1 - α - 2 * k * κ / D) + (2 * k * κ / D - (2 * c * c₀ / D) * (φ * ψ)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hbound1 hbound2).trans_eq (by ring))

private lemma tendsto_twoPerShiftGen_diag_cube {σ : ℝ} (hσ : σ ^ 2 = 1) :
    Tendsto (fun φ : ℝ ↦
      (twoPerShiftGen 1 0 2 0 σ 0 0 φ φ - 9 * (φ : ℂ) * (φ : ℂ)) / (φ : ℂ) ^ 3)
      (𝓝[>] 0) (𝓝 ((9 * σ : ℝ) : ℂ)) := by
  have hσ_abs : |σ| = 1 := by rw [← sq_abs] at hσ; nlinarith [abs_nonneg σ]
  have hlin0 : ∀ c : ℝ, Tendsto (fun φ : ℝ ↦ c * φ) (𝓝[>] 0) (𝓝 0) := fun c ↦ by
    have h : Tendsto (fun φ : ℝ ↦ c * φ) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul (continuousAt_id (x := (0 : ℝ))).tendsto
    exact h.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun φ : ℝ ↦ (Real.exp (σ * φ) - 1 - σ * φ) / φ ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hlin0 (4 / 18)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with φ hφ
    have hbd_r := Real.exp_bound (x := σ * φ)
      (by rw [abs_mul, hσ_abs, one_mul, abs_of_pos hφ.1]; exact hφ.2.le) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat, Nat.succ_eq_add_one] at hbd_r
    rw [show (Real.exp (σ * φ) - 1 - σ * φ) / φ ^ 2 - 1 / 2 =
        (Real.exp (σ * φ) - (1 + σ * φ + (σ * φ) ^ 2 / 2)) / φ ^ 2 by
      rw [mul_pow, hσ, one_mul]; field_simp [hφ.1.ne']; ring,
      Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hφ.1 2)]
    refine (div_le_div_of_nonneg_right hbd_r (pow_pos hφ.1 2).le).trans ?_
    rw [show |σ * φ| ^ 3 = φ ^ 3 by rw [abs_mul, hσ_abs, one_mul, abs_of_pos hφ.1]]
    norm_num; field_simp [hφ.1.ne']; linarith
  have hslope_exp : Tendsto (fun φ : ℝ ↦ (Real.exp (σ * φ) - 1) / φ) (𝓝[>] 0) (𝓝 σ) := by
    have hd : HasDerivAt (fun φ : ℝ ↦ Real.exp (σ * φ)) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).exp
    simpa [slope_def_field, div_eq_inv_mul] using
      hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hy ↦ ne_of_gt hy)
  have hterm2 : Tendsto (fun φ : ℝ ↦
      (1 - twoPeriodicAlpha 1 2 (1 * Real.tanh φ) (2 * Real.tanh φ) - 4 * φ ^ 2) / φ ^ 3)
      (𝓝[>] 0) (𝓝 0) := by
    let C_α : ℝ := 4 * 1 * 2 / ((2 - 1 : ℝ) ^ 2) ^ 2 * (4 * 1 * 2 + 4 * max (1 ^ 2) (2 ^ 2)) +
      2 * 2 * 1 / (2 - 1 : ℝ) ^ 2
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hlin0 (2 * C_α)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 12)] with φ hφ
    have hab := alpha_sub_half_r_bound zero_lt_one zero_lt_two (by norm_num) hφ.1 hφ.1
      (by norm_num at hφ ⊢; linarith) (by norm_num at hφ ⊢; linarith)
    rw [show (2 * 2 * 1 / (2 - 1 : ℝ) ^ 2) * (φ * φ) = 4 * φ ^ 2 by ring] at hab
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hφ.1 3)]
    refine (div_le_div_of_nonneg_right hab (pow_pos hφ.1 3).le).trans_eq ?_
    dsimp only [C_α]; norm_num; field_simp [hφ.1.ne']; ring
  have hexp_lim : Tendsto (fun φ : ℝ ↦ Complex.exp ((σ : ℂ) * (φ : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun φ : ℝ ↦ Complex.exp ((σ : ℂ) * (φ : ℂ))) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have hc_exp : Continuous (fun φ : ℝ ↦ Complex.exp ((σ : ℂ) * (φ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
        (hc_exp.continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hC1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hterm1
  have hC2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hslope_exp
  have hC3 := Complex.continuous_ofReal.continuousAt.tendsto.comp hterm2
  have htot := (((hC1.neg).mul ((hC2.neg).sub (tendsto_const_nhds (x := (σ : ℂ))))).add
    (((tendsto_const_nhds (x := (2 : ℂ))).mul hC3).mul hexp_lim)).add
    ((tendsto_const_nhds (x := (8 : ℂ))).mul hC2)
  rw [show -((1 / 2 : ℝ) : ℂ) * (-(σ : ℂ) - (σ : ℂ)) + 2 * ((0 : ℝ) : ℂ) * 1 + 8 * (σ : ℂ) =
      ((9 * σ : ℝ) : ℂ) by push_cast; ring |>.symm]
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
  rw [twoPerShiftGen_eq (ξ₀ := 0) (η₀ := 0) zero_lt_one zero_lt_two hφ hφ 0 0]
  have htw1 : twCoordC 1 0 0 0 = 0 := by rw [twCoordC_def]; simp
  have htw2 : twCoordC 2 0 0 0 = 0 := by rw [twCoordC_def]; simp
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  simp only [htw1, htw2, mul_zero, zero_add, one_mul, Function.comp_def]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hφ.ne']; ring_nf; simp only [hσc]; ring

/-- Along `φ = ψ → 0⁺` at `c₀ = 1, c = 2, ξ₀ = η₀ = z = t = 0`, the cubic remainder slope of
`twoPeriodicFC` equals `9`. -/
theorem tendsto_twoPeriodicFC_sub_twoSoliton_div_cube :
    Tendsto (fun φ : ℝ ↦
      (twoPeriodicFC (1 * Real.tanh φ) φ (0 - Real.pi / (1 * Real.tanh φ))
        (2 * Real.tanh φ) φ (0 - Real.pi / (2 * Real.tanh φ)) 0 0 -
        twoSolitonFC 1 0 2 0 0 0 * (φ : ℂ) * (φ : ℂ)) / (φ : ℂ) ^ 3)
      (𝓝[>] 0) (𝓝 (9 : ℂ)) := by
  have h := tendsto_twoPerShiftGen_diag_cube (σ := 1) (by norm_num)
  rw [show ((9 * 1 : ℝ) : ℂ) = 9 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun φ ↦ ?_)
  have htw1 : twCoordC 1 0 0 0 = 0 := by rw [twCoordC_def]; simp
  have htw2 : twCoordC 2 0 0 0 = 0 := by rw [twCoordC_def]; simp
  have h8 : ((4 * 2 * 1 / (2 - 1) ^ 2 : ℝ) : ℂ) = 8 := by norm_num
  dsimp only [twoPerShiftGen]; rw [twoPeriodicFC_def, twoSolitonFC_def, htw1, htw2, h8]
  simp only [Complex.ofReal_one, one_mul, mul_zero, add_zero]; ring_nf

/-- Along `φ = ψ → 0⁺` at `c₀ = 1, c = 2, ξ₀ = η₀ = z = t = 0`, the cubic remainder slope of
`twoPeriodicF'C` equals `-9`. -/
theorem tendsto_twoPeriodicF'C_sub_twoSoliton_div_cube :
    Tendsto (fun φ : ℝ ↦
      (twoPeriodicF'C (1 * Real.tanh φ) φ (0 - Real.pi / (1 * Real.tanh φ))
        (2 * Real.tanh φ) φ (0 - Real.pi / (2 * Real.tanh φ)) 0 0 -
        twoSolitonF'C 1 0 2 0 0 0 * (φ : ℂ) * (φ : ℂ)) / (φ : ℂ) ^ 3)
      (𝓝[>] 0) (𝓝 (-9 : ℂ)) := by
  have h := tendsto_twoPerShiftGen_diag_cube (σ := -1) (by norm_num)
  rw [show ((9 * (-1 : ℝ) : ℝ) : ℂ) = -9 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun φ ↦ ?_)
  have htw1 : twCoordC 1 0 0 0 = 0 := by rw [twCoordC_def]; simp
  have htw2 : twCoordC 2 0 0 0 = 0 := by rw [twCoordC_def]; simp
  have h8 : ((4 * 2 * 1 / (2 - 1) ^ 2 : ℝ) : ℂ) = 8 := by norm_num
  dsimp only [twoPerShiftGen]; rw [twoPeriodicF'C_def, twoSolitonF'C_def, htw1, htw2, h8]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_zero]; ring_nf

private lemma not_isBigO_sq_mul_sq_of_tendsto_cube {f : ℝ × ℝ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (htend : Tendsto (fun φ : ℝ ↦ f (φ, φ) / (φ : ℂ) ^ 3) (𝓝[>] 0) (𝓝 L)) :
    ¬ (f =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2)) := by
  intro hO
  have hdiag : (fun φ : ℝ ↦ f (φ, φ)) =O[𝓝[>] (0 : ℝ)] (fun φ : ℝ ↦ φ ^ 4) :=
    (hO.comp_tendsto (tendsto_id.prodMk tendsto_id)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun φ ↦ by dsimp only [Function.comp_def, id_eq]; ring)
  obtain ⟨C, _, hbd⟩ := hdiag.exists_pos
  have hC0 : Tendsto (fun φ : ℝ ↦ C * φ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun φ : ℝ ↦ C * φ) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (continuousAt_id (x := (0 : ℝ))).tendsto
    exact h.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun φ : ℝ ↦ f (φ, φ) / (φ : ℂ) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hC0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin, hbd.bound] with φ (hφ : 0 < φ) hφb
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hφ 4)] at hφb
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hφ.le]
    exact (div_le_div_of_nonneg_right hφb (by positivity)).trans_eq (by field_simp [hφ.ne'])
  exact hL (tendsto_nhds_unique htend hlim0)

/-- Disproof of the claimed `O(φ^2 ψ^2)` double-limit remainder in `twoPeriodicFC`
(`BObreathersRev.tex`, line 316). -/
theorem twoPeriodicFC_not_isBigO_sq_mul_sq :
    ¬ ((fun p : ℝ × ℝ ↦
      twoPeriodicFC (1 * Real.tanh p.1) p.1 (0 - Real.pi / (1 * Real.tanh p.1))
        (2 * Real.tanh p.2) p.2 (0 - Real.pi / (2 * Real.tanh p.2)) 0 0 -
      twoSolitonFC 1 0 2 0 0 0 * (p.1 : ℂ) * (p.2 : ℂ))
      =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2)) :=
  not_isBigO_sq_mul_sq_of_tendsto_cube (by norm_num) tendsto_twoPeriodicFC_sub_twoSoliton_div_cube

/-- Disproof of the claimed `O(φ^2 ψ^2)` double-limit remainder in `twoPeriodicF'C`
(`BObreathersRev.tex`, line 318). -/
theorem twoPeriodicF'C_not_isBigO_sq_mul_sq :
    ¬ ((fun p : ℝ × ℝ ↦
      twoPeriodicF'C (1 * Real.tanh p.1) p.1 (0 - Real.pi / (1 * Real.tanh p.1))
        (2 * Real.tanh p.2) p.2 (0 - Real.pi / (2 * Real.tanh p.2)) 0 0 -
      twoSolitonF'C 1 0 2 0 0 0 * (p.1 : ℂ) * (p.2 : ℂ))
      =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2)) :=
  not_isBigO_sq_mul_sq_of_tendsto_cube (by norm_num) tendsto_twoPeriodicF'C_sub_twoSoliton_div_cube

/-! ### 3. Sharp `O(φ ψ (φ + ψ))` Double-Limit Remainder Bounds -/

private lemma exp_shift_decomp {c σ φ : ℝ} (ξ : ℂ) (hc : 0 < c) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    (hφ_M : φ ≤ 1 / (1 + (‖1 + (σ : ℂ) * I * (c : ℂ) * ξ‖ + c * ‖ξ‖))) (hσ : σ ^ 2 = 1) :
    let A : ℂ := 1 + (σ : ℂ) * I * (c : ℂ) * ξ
    let M : ℝ := ‖A‖ + c * ‖ξ‖
    let u : ℂ := I * ((c * Real.tanh φ : ℝ) : ℂ) * ξ + (σ : ℂ) * (φ : ℂ)
    let R : ℂ := 1 - Complex.exp u + (σ : ℂ) * A * (φ : ℂ)
    ‖Complex.exp u - 1‖ ≤ 2 * M * φ ∧ ‖Complex.exp u‖ ≤ 3 ∧ ‖R‖ ≤ (M ^ 2 + c * ‖ξ‖) * φ ^ 2 := by
  intro A M u R
  have hσ_abs : |σ| = 1 := by rw [← sq_abs] at hσ; nlinarith [abs_nonneg σ]
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  obtain ⟨_, h_th_le, h_th_sub⟩ := tanh_bounds hφ0.le
  have hu_sub : u - (σ : ℂ) * A * (φ : ℂ) = I * (c : ℂ) * ξ * ((Real.tanh φ - φ : ℝ) : ℂ) := by
    rw [show (σ : ℂ) * A * (φ : ℂ) = (σ : ℂ) * (φ : ℂ) + (σ : ℂ) ^ 2 * I * (c : ℂ) * ξ * (φ : ℂ)
      by dsimp only [A]; ring, hσc, one_mul]
    dsimp only [u]; push_cast; ring
  have hu_sub_le : ‖u - (σ : ℂ) * A * (φ : ℂ)‖ ≤ c * ‖ξ‖ * φ ^ 2 := by
    rw [hu_sub, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm (Real.tanh φ) φ, abs_of_nonneg (sub_nonneg.mpr h_th_le)]
    exact (mul_le_mul_of_nonneg_left h_th_sub (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg φ]) (by positivity))
  have hu_le : ‖u‖ ≤ M * φ := by
    have hu1 : ‖(σ : ℂ) * A * (φ : ℂ)‖ = ‖A‖ * φ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ_abs, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hφ0.le]
    have htri := norm_add_le ((σ : ℂ) * A * (φ : ℂ)) (u - (σ : ℂ) * A * (φ : ℂ))
    simp only [add_sub_cancel] at htri
    calc ‖u‖ ≤ ‖(σ : ℂ) * A * (φ : ℂ)‖ + ‖u - (σ : ℂ) * A * (φ : ℂ)‖ := htri
      _ ≤ ‖A‖ * φ + c * ‖ξ‖ * φ ^ 2 := add_le_add hu1.le hu_sub_le
      _ ≤ ‖A‖ * φ + c * ‖ξ‖ * φ := by
          have hφ_sq : φ ^ 2 ≤ φ := by nlinarith
          gcongr
      _ = M * φ := by dsimp only [M]; ring
  have hu1 : ‖u‖ ≤ 1 := by
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    calc ‖u‖ ≤ M * φ := hu_le
      _ ≤ M * (1 / (1 + M)) := mul_le_mul_of_nonneg_left hφ_M hM_nn
      _ = M / (1 + M) := mul_one_div M (1 + M)
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  refine ⟨(Complex.norm_exp_sub_one_le hu1).trans (by linarith), ?_, ?_⟩
  · have h := norm_sub_le (Complex.exp u - 1) (-1)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h
    linarith [Complex.norm_exp_sub_one_le hu1]
  · have hR_eq : R = -(Complex.exp u - 1 - u) - (u - (σ : ℂ) * A * (φ : ℂ)) := by
      dsimp only [R]; ring
    have h1 : ‖Complex.exp u - 1 - u‖ ≤ M ^ 2 * φ ^ 2 :=
      ((Complex.norm_exp_sub_one_sub_id_le hu1).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu_le 2)).trans_eq (by ring)
    calc ‖R‖ = ‖-(Complex.exp u - 1 - u) - (u - (σ : ℂ) * A * (φ : ℂ))‖ := by rw [hR_eq]
      _ ≤ ‖-(Complex.exp u - 1 - u)‖ + ‖u - (σ : ℂ) * A * (φ : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.exp u - 1 - u‖ + ‖u - (σ : ℂ) * A * (φ : ℂ)‖ := by rw [norm_neg]
      _ ≤ M ^ 2 * φ ^ 2 + c * ‖ξ‖ * φ ^ 2 := add_le_add h1 hu_sub_le
      _ = (M ^ 2 + c * ‖ξ‖) * φ ^ 2 := by ring

private lemma twoPerShiftGen_double_limit_isBigO {c₀ ξ₀ c η₀ σ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) (hσ : σ ^ 2 = 1) (z : ℂ) (t : ℝ) :
    (fun p : ℝ × ℝ ↦
      twoPerShiftGen c₀ ξ₀ c η₀ σ z t p.1 p.2 -
        twoSolGenDL c₀ ξ₀ c η₀ σ z t * (p.1 : ℂ) * (p.2 : ℂ))
      =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 * p.2 * (p.1 + p.2)) := by
  have hσ_abs : |σ| = 1 := by rw [← sq_abs] at hσ; nlinarith [abs_nonneg σ]
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  let ξ := twCoordC c₀ ξ₀ z t; let η := twCoordC c η₀ z t
  let D : ℝ := (c - c₀) ^ 2; have hD : 0 < D := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  let r : ℝ := 4 * c * c₀ / D
  let A : ℂ := 1 + (σ : ℂ) * I * (c₀ : ℂ) * ξ; let B : ℂ := 1 + (σ : ℂ) * I * (c : ℂ) * η
  let M_u := ‖A‖ + c₀ * ‖ξ‖; let M_v := ‖B‖ + c * ‖η‖
  let C_u := M_u ^ 2 + c₀ * ‖ξ‖; let C_v := M_v ^ 2 + c * ‖η‖
  let C_α : ℝ := 4 * c₀ * c / D ^ 2 * (4 * c₀ * c + 4 * max (c₀ ^ 2) (c ^ 2)) + 2 * c * c₀ / D
  let C_tot : ℝ := ‖A‖ * C_v + ‖B‖ * C_u + C_u * C_v + 12 * C_α + r * max M_u M_v
  let δ : ℝ := min 1 (min (|c - c₀| / (4 * (c₀ + c))) (min (1 / (1 + M_u)) (1 / (1 + M_v))))
  have hδ : 0 < δ := by have := abs_sub_pos.mpr hne; positivity
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hδ) (Ioo_mem_nhdsGT hδ)] with ⟨φ, ψ⟩ hp
  rcases hp with ⟨⟨hφ0, hφδ⟩, ⟨hψ0, hψδ⟩⟩
  have hφ1 := (hφδ.trans_le (min_le_left _ _)).le
  have hψ1 := (hψδ.trans_le (min_le_left _ _)).le
  have hφ_d := (hφδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hψ_d := (hψδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hφ_Mu := (hφδ.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hψ_Mv := (hψδ.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hα_rem : |1 - twoPeriodicAlpha c₀ c (c₀ * Real.tanh φ) (c * Real.tanh ψ) -
      (r / 2) * (φ * ψ)| ≤ 2 * C_α * (φ * ψ * (φ + ψ)) := by
    have hab := alpha_sub_half_r_bound hc₀ hc hne hφ0 hψ0 hφ_d hψ_d
    rw [show (2 * c * c₀ / (c - c₀) ^ 2) * (φ * ψ) = (r / 2) * (φ * ψ) by dsimp only [r, D]; ring]
      at hab
    exact hab.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by nlinarith : φ ^ 2 + ψ ^ 2 ≤ 2 * (φ + ψ)) (by positivity))
      (by positivity)).trans_eq (by dsimp only [C_α]; ring))
  obtain ⟨heu_m1, heu_bd, hR₁_le⟩ := exp_shift_decomp ξ hc₀ hφ0 hφ1 hφ_Mu hσ
  obtain ⟨hev_m1, hev_bd, hR₂_le⟩ := exp_shift_decomp η hc hψ0 hψ1 hψ_Mv hσ
  let u := I * ((c₀ * Real.tanh φ : ℝ) : ℂ) * ξ + (σ : ℂ) * (φ : ℂ)
  let v := I * ((c * Real.tanh ψ : ℝ) : ℂ) * η + (σ : ℂ) * (ψ : ℂ)
  let α := twoPeriodicAlpha c₀ c (c₀ * Real.tanh φ) (c * Real.tanh ψ)
  let R₁ := 1 - Complex.exp u + (σ : ℂ) * A * (φ : ℂ)
  let R₂ := 1 - Complex.exp v + (σ : ℂ) * B * (ψ : ℂ)
  have hdiff_eq : twoPerShiftGen c₀ ξ₀ c η₀ σ z t φ ψ -
      twoSolGenDL c₀ ξ₀ c η₀ σ z t * (φ : ℂ) * (ψ : ℂ) =
      (-(σ : ℂ) * A * (φ : ℂ) * R₂ + -(σ : ℂ) * B * (ψ : ℂ) * R₁ + R₁ * R₂) +
        (((1 - α - (r / 2) * (φ * ψ) : ℝ) : ℂ) * (Complex.exp u + Complex.exp v) +
          ((r / 2 * (φ * ψ) : ℝ) : ℂ) * ((Complex.exp u - 1) + (Complex.exp v - 1))) := by
    rw [twoPerShiftGen_eq hc₀ hc hφ0 hψ0 z t]
    change (1 - Complex.exp u) * (1 - Complex.exp v) +
        ((1 - α : ℝ) : ℂ) * (Complex.exp u + Complex.exp v) -
        (A * B + (r : ℂ)) * (φ : ℂ) * (ψ : ℂ) = _
    rw [show 1 - Complex.exp u = -(σ : ℂ) * A * (φ : ℂ) + R₁ by dsimp only [R₁]; ring,
      show 1 - Complex.exp v = -(σ : ℂ) * B * (ψ : ℂ) + R₂ by dsimp only [R₂]; ring]
    dsimp only [A, B]; push_cast; ring_nf
    simp only [show (σ : ℂ) ^ 4 = ((σ : ℂ) ^ 2) ^ 2 by ring,
      show (σ : ℂ) ^ 3 = (σ : ℂ) ^ 2 * (σ : ℂ) by ring, hσc]
    ring
  have htermA : ‖-(σ : ℂ) * A * (φ : ℂ) * R₂‖ ≤ ‖A‖ * C_v * (φ * ψ * (φ + ψ)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hσ_abs,
      one_mul, Complex.norm_real, Real.norm_of_nonneg hφ0.le]
    have hC_v : 0 ≤ C_v := by dsimp only [C_v]; positivity
    calc ‖A‖ * φ * ‖R₂‖ ≤ ‖A‖ * φ * (C_v * ψ ^ 2) :=
          mul_le_mul_of_nonneg_left hR₂_le (by positivity)
      _ = ‖A‖ * C_v * (φ * ψ * ψ) := by ring
      _ ≤ ‖A‖ * C_v * (φ * ψ * (φ + ψ)) := by gcongr; linarith
  have htermB : ‖-(σ : ℂ) * B * (ψ : ℂ) * R₁‖ ≤ ‖B‖ * C_u * (φ * ψ * (φ + ψ)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hσ_abs,
      one_mul, Complex.norm_real, Real.norm_of_nonneg hψ0.le]
    have hC_u : 0 ≤ C_u := by dsimp only [C_u]; positivity
    calc ‖B‖ * ψ * ‖R₁‖ ≤ ‖B‖ * ψ * (C_u * φ ^ 2) :=
          mul_le_mul_of_nonneg_left hR₁_le (by positivity)
      _ = ‖B‖ * C_u * (φ * ψ * φ) := by ring
      _ ≤ ‖B‖ * C_u * (φ * ψ * (φ + ψ)) := by gcongr; linarith
  have htermR : ‖R₁ * R₂‖ ≤ C_u * C_v * (φ * ψ * (φ + ψ)) := by
    rw [norm_mul]
    have hC_u : 0 ≤ C_u := by dsimp only [C_u]; positivity
    have hC_v : 0 ≤ C_v := by dsimp only [C_v]; positivity
    have hprod : φ * ψ ≤ φ + ψ := by nlinarith
    calc ‖R₁‖ * ‖R₂‖ ≤ (C_u * φ ^ 2) * (C_v * ψ ^ 2) :=
          mul_le_mul hR₁_le hR₂_le (norm_nonneg _) (by positivity)
      _ = C_u * C_v * (φ * ψ * (φ * ψ)) := by ring
      _ ≤ C_u * C_v * (φ * ψ * (φ + ψ)) := by gcongr
  have htermAlpha : ‖((1 - α - (r / 2) * (φ * ψ) : ℝ) : ℂ) * (Complex.exp u + Complex.exp v)‖ ≤
      12 * C_α * (φ * ψ * (φ + ψ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hC_α : 0 ≤ C_α := by dsimp only [C_α]; positivity
    have heu_bd' : ‖Complex.exp u‖ ≤ 3 := heu_bd
    have hev_bd' : ‖Complex.exp v‖ ≤ 3 := hev_bd
    have hsum : ‖Complex.exp u + Complex.exp v‖ ≤ 6 :=
      (norm_add_le _ _).trans (by linarith)
    calc |1 - α - (r / 2) * (φ * ψ)| * ‖Complex.exp u + Complex.exp v‖
        ≤ (2 * C_α * (φ * ψ * (φ + ψ))) * 6 :=
          mul_le_mul hα_rem hsum (norm_nonneg _) (by positivity)
      _ = 12 * C_α * (φ * ψ * (φ + ψ)) := by ring
  have htermExp : ‖((r / 2 * (φ * ψ) : ℝ) : ℂ) * ((Complex.exp u - 1) + (Complex.exp v - 1))‖ ≤
      r * max M_u M_v * (φ * ψ * (φ + ψ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have heu_m1' : ‖Complex.exp u - 1‖ ≤ 2 * M_u * φ := heu_m1
    have hev_m1' : ‖Complex.exp v - 1‖ ≤ 2 * M_v * ψ := hev_m1
    have hm1 : 2 * M_u * φ ≤ 2 * max M_u M_v * φ := by gcongr; exact le_max_left _ _
    have hm2 : 2 * M_v * ψ ≤ 2 * max M_u M_v * ψ := by gcongr; exact le_max_right _ _
    have hsum : ‖(Complex.exp u - 1) + (Complex.exp v - 1)‖ ≤ 2 * max M_u M_v * (φ + ψ) :=
      (norm_add_le _ _).trans (by linarith)
    calc (r / 2 * (φ * ψ)) * ‖(Complex.exp u - 1) + (Complex.exp v - 1)‖
        ≤ (r / 2 * (φ * ψ)) * (2 * max M_u M_v * (φ + ψ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = r * max M_u M_v * (φ * ψ * (φ + ψ)) := by ring
  rw [hdiff_eq, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add htermA htermB)) htermR)
  have htri2 := (norm_add_le _ _).trans (add_le_add htermAlpha htermExp)
  exact ((norm_add_le _ _).trans (add_le_add htri1 htri2)).trans_eq (by dsimp only [C_tot]; ring)

/-- Sharp double-limit expansion of `twoPeriodicFC`: the true remainder is `O(φ ψ (φ + ψ))`. -/
theorem twoPeriodicFC_double_limit_isBigO {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) (z : ℂ) (t : ℝ) :
    (fun p : ℝ × ℝ ↦
      twoPeriodicFC (c₀ * Real.tanh p.1) p.1 (ξ₀ - Real.pi / (c₀ * Real.tanh p.1))
        (c * Real.tanh p.2) p.2 (η₀ - Real.pi / (c * Real.tanh p.2)) z t -
      twoSolitonFC c₀ ξ₀ c η₀ z t * (p.1 : ℂ) * (p.2 : ℂ))
      =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 * p.2 * (p.1 + p.2)) := by
  have h := twoPerShiftGen_double_limit_isBigO (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne
    (by norm_num : (1 : ℝ) ^ 2 = 1) z t
  refine h.congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  dsimp only [twoPerShiftGen]; rw [twoPeriodicFC_def, twoSolGenDL_one]
  simp only [Complex.ofReal_one, one_mul]

/-- Sharp double-limit expansion of `twoPeriodicF'C`: the true remainder is `O(φ ψ (φ + ψ))`. -/
theorem twoPeriodicF'C_double_limit_isBigO {c₀ ξ₀ c η₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c) (hne : c ≠ c₀) (z : ℂ) (t : ℝ) :
    (fun p : ℝ × ℝ ↦
      twoPeriodicF'C (c₀ * Real.tanh p.1) p.1 (ξ₀ - Real.pi / (c₀ * Real.tanh p.1))
        (c * Real.tanh p.2) p.2 (η₀ - Real.pi / (c * Real.tanh p.2)) z t -
      twoSolitonF'C c₀ ξ₀ c η₀ z t * (p.1 : ℂ) * (p.2 : ℂ))
      =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 * p.2 * (p.1 + p.2)) := by
  have h := twoPerShiftGen_double_limit_isBigO (ξ₀ := ξ₀) (η₀ := η₀) hc₀ hc hne
    (by norm_num : (-1 : ℝ) ^ 2 = 1) z t
  refine h.congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  dsimp only [twoPerShiftGen]; rw [twoPeriodicF'C_def, twoSolGenDL_neg_one]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring_nf

end Papers.arxiv_2312_10268

end
