module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_02015/README.md.
-/

public import Papers.arxiv_2310_02015.Lyapunov.Weights

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Complete NAG Lyapunov Identities, Monotonicity, and `O(1/T^2)` / `O(1/T^3)` Rates

Formalization of the exact three-constraint PEP Lyapunov identities, global monotonicity, and the
resulting $O(1 / T^2)$ suboptimality and $O(1 / T^3)$ minimum squared-gradient-norm convergence
rates from Section 6 of Goujaud, Dieuleveut, and Taylor,
*On Fundamental Proof Structures in First-Order Optimization* (`arXiv:2310.02015`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2310_02015.naiveLyapunov_one_sub_zero_eq`,
  `Papers.arxiv_2310_02015.completeLyapunov_succ_sub_eq`:
  exact step-0 and step-`s` (`s ≥ 1`) three-constraint PEP identities for `completeLyapunov`.
* `Papers.arxiv_2310_02015.completeLyapunov_antitone`,
  `Papers.arxiv_2310_02015.completeLyapunov_le_init`:
  global monotonicity of `completeLyapunov` on `F_{0,L}`.
* `Papers.arxiv_2310_02015.nag_suboptimality_rate`:
  `O(1 / T^2)` function-value convergence rate.
* `Papers.arxiv_2310_02015.sum_nagLambda_succ_sq_ge`,
  `Papers.arxiv_2310_02015.nag_min_grad_norm_sq_rate`,
  `Papers.arxiv_2310_02015.nag_inf_grad_norm_sq_rate`:
  `O(1 / T^3)` minimum squared-gradient-norm convergence rate (line 715).

## Source correspondence

Read against `arxiv_version.tex`, Section 6:

* `\label{eq:naive_lyap}` (lines 693–696): `nag_suboptimality_rate`.
* Complete NAG Lyapunov potential and `O(1 / T^3)` rate (lines 706–716):
  `naiveLyapunov_one_sub_zero_eq`, `completeLyapunov_succ_sub_eq`, `completeLyapunov_antitone`,
  `completeLyapunov_le_init`, `sum_nagLambda_succ_sq_ge`, `nag_min_grad_norm_sq_rate`,
  `nag_inf_grad_norm_sq_rate`.

## Formalization Notes

See `Papers/arxiv_2310_02015/Lyapunov/Witnesses.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_02015

section LyapunovRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Exact three-constraint PEP identities and monotonicity -/

/-- Exact step-0 PEP identity relating `naiveLyapunov ... 1 - naiveLyapunov ... 0` plus the step-0
gradient penalty to two `F_{0,L}` interpolation constraints. -/
theorem naiveLyapunov_one_sub_zero_eq {L : ℝ} {f : E → ℝ} {g : E → E} {x y : ℕ → E} {xStar : E}
    (hL : 0 < L) (hnag : IsNagSeq L g x y) (hgStar : g xStar = 0) :
    naiveLyapunov f L x xStar 1 - naiveLyapunov f L x xStar 0 + nagGradPenalty g L x y 0 =
      ic0L f g L (x 0) (x 1) + ic0L f g L xStar (x 0) := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hy0 : y 0 = x 0 := hnag.y_zero
  have hx1 : x 1 = x 0 - (1 / L) • g (x 0) := by rw [hnag.x_succ 0, hy0]
  have hdiff1 : x 0 - x 1 = (1 / L) • g (x 0) := by
    rw [hx1]
    abel
  have hdiff_star : x 1 - xStar = (x 0 - xStar) - (1 / L) • g (x 0) := by
    rw [hx1]
    abel
  have hnorm_x1 : ‖x 1 - xStar‖ ^ 2 =
      ‖x 0 - xStar‖ ^ 2 - (2 / L) * ⟪g (x 0), x 0 - xStar⟫_ℝ +
        (1 / L ^ 2) * ‖g (x 0)‖ ^ 2 := by
    rw [hdiff_star, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le),
      mul_pow, real_inner_smul_right, real_inner_comm (x 0 - xStar) (g (x 0))]
    ring
  have hnorm_gdiff : ‖g (x 0) - g (x 1)‖ ^ 2 =
      ‖g (x 0)‖ ^ 2 - 2 * ⟪g (x 1), g (x 0)⟫_ℝ + ‖g (x 1)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (g (x 0)) (g (x 1))]
  have hinner_x1 : ⟪g (x 1), x 0 - x 1⟫_ℝ = (1 / L) * ⟪g (x 1), g (x 0)⟫_ℝ := by
    rw [hdiff1, real_inner_smul_right]
  have hinner_star : ⟪g (x 0), xStar - x 0⟫_ℝ = -⟪g (x 0), x 0 - xStar⟫_ℝ := by
    rw [show xStar - x 0 = -(x 0 - xStar) by abel, inner_neg_right]
  simp only [naiveLyapunov_succ, naiveLyapunov_zero, nagGradPenalty_def, ic0L_def, Nat.zero_add,
    nagLambda_one, nagLambda_zero, hy0, hgStar, zero_sub, norm_neg, zero_pow two_ne_zero,
    zero_mul, add_zero, sub_self, one_pow, one_mul, one_smul, zero_smul]
  rw [hnorm_x1, hnorm_gdiff, hinner_x1, hinner_star]
  field_simp
  ring

/-- Exact step-`s` (`s ≥ 1`) three-constraint PEP identity for `completeLyapunov`:
the one-step difference `completeLyapunov ... (s + 1) - completeLyapunov ... s` equals the
weighted sum of three `F_{0,L}` interpolation constraints at `(y_s, x_{s+1})`,
`(x_s, y_s)`, and `(xStar, y_s)`. -/
theorem completeLyapunov_succ_sub_eq {L : ℝ} {f : E → ℝ} {g : E → E} {x y : ℕ → E} {xStar : E}
    (hL : 0 < L) (hnag : IsNagSeq L g x y) (hgStar : g xStar = 0) {s : ℕ} (hs : 1 ≤ s) :
    completeLyapunov f g L x y xStar (s + 1) - completeLyapunov f g L x y xStar s =
      nagLambda (s + 1) ^ 2 * ic0L f g L (y s) (x (s + 1)) +
        nagLambda s ^ 2 * ic0L f g L (x s) (y s) +
        nagLambda (s + 1) * ic0L f g L xStar (y s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hL_ne : L ≠ 0 := hL.ne'
  set l₁ : ℝ := nagLambda (k + 1)
  set l₂ : ℝ := nagLambda (k + 2)
  have hl₂_ne : l₂ ≠ 0 := nagLambda_ne_zero (k + 2) (by omega)
  have hsq : l₂ ^ 2 - l₂ = l₁ ^ 2 := nagLambda_sq_sub (k + 1)
  have hico : ∑ i ∈ Finset.Ico 1 (k + 2), nagGradPenalty g L x y i -
      ∑ i ∈ Finset.Ico 1 (k + 1), nagGradPenalty g L x y i =
      nagGradPenalty g L x y (k + 1) := by
    have hsplit : Finset.Ico 1 (k + 2) =
        insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  set u : E := l₁ • (x (k + 1) - xStar) + (1 - l₁) • (x k - xStar)
  have hy_step : y (k + 1) = x (k + 1) + ((l₁ - 1) / l₂) • (x (k + 1) - x k) := hnag.y_succ k
  have hx_step : x (k + 2) = y (k + 1) - (1 / L) • g (y (k + 1)) := hnag.x_succ (k + 1)
  have hu_eq : l₂ • (y (k + 1) - xStar) + (1 - l₂) • (x (k + 1) - xStar) = u := by
    rw [hy_step, show x (k + 1) + ((l₁ - 1) / l₂) • (x (k + 1) - x k) - xStar =
      (x (k + 1) - xStar) + ((l₁ - 1) / l₂) • ((x (k + 1) - xStar) - (x k - xStar)) by
        abel_nf]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hl₂_ne]
    simp only [u]
    module
  set v : E := l₂ • (x (k + 2) - xStar) + (1 - l₂) • (x (k + 1) - xStar)
  have hv_eq : v = u - (l₂ / L) • g (y (k + 1)) := by
    have hv1 : v = l₂ • (y (k + 1) - xStar) + (1 - l₂) • (x (k + 1) - xStar) -
        (l₂ / L) • g (y (k + 1)) := by
      simp only [v, hx_step]
      rw [show y (k + 1) - (1 / L) • g (y (k + 1)) - xStar =
        (y (k + 1) - xStar) - (1 / L) • g (y (k + 1)) by abel,
        smul_sub, smul_smul, mul_one_div]
      abel
    rw [hv1, hu_eq]
  have hvec_comb :
      l₁ ^ 2 • (x (k + 1) - y (k + 1)) + l₂ • (xStar - y (k + 1)) = -(l₂ • u) := by
    have hxy : l₂ • (x (k + 1) - y (k + 1)) = (1 - l₁) • (x (k + 1) - x k) := by
      rw [hy_step, show x (k + 1) - (x (k + 1) + ((l₁ - 1) / l₂) • (x (k + 1) - x k)) =
        -((l₁ - 1) / l₂) • (x (k + 1) - x k) by
          rw [neg_smul]; abel]
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ hl₂_ne]
      have hneg : -(l₁ - 1) = 1 - l₁ := by ring
      rw [hneg]
    have hl₁_xy : l₁ ^ 2 • (x (k + 1) - y (k + 1)) =
        (l₂ - 1) • (l₂ • (x (k + 1) - y (k + 1))) := by
      rw [smul_smul, show (l₂ - 1) * l₂ = l₂ ^ 2 - l₂ by ring, hsq]
    have hsub : x (k + 1) - y (k + 1) = (x (k + 1) - xStar) - (y (k + 1) - xStar) := by abel
    have hstar : xStar - y (k + 1) = -(y (k + 1) - xStar) := by abel
    rw [hl₁_xy, hsub, hstar, ← hu_eq]
    module
  have hnorm_vu : ‖v‖ ^ 2 - ‖u‖ ^ 2 =
      -2 * (l₂ / L) * ⟪g (y (k + 1)), u⟫_ℝ + (l₂ / L) ^ 2 * ‖g (y (k + 1))‖ ^ 2 := by
    rw [hv_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm u (g (y (k + 1)))]
    ring
  have hinner_comb :
      l₁ ^ 2 * ⟪g (y (k + 1)), x (k + 1) - y (k + 1)⟫_ℝ +
        l₂ * ⟪g (y (k + 1)), xStar - y (k + 1)⟫_ℝ =
      -l₂ * ⟪g (y (k + 1)), u⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hvec_comb,
      inner_neg_right, real_inner_smul_right]
    ring
  have hinner_step :
      ⟪g (x (k + 2)), y (k + 1) - x (k + 2)⟫_ℝ =
        (1 / L) * ⟪g (x (k + 2)), g (y (k + 1))⟫_ℝ := by
    have hd : y (k + 1) - x (k + 2) = (1 / L) • g (y (k + 1)) := by
      rw [hx_step]
      abel
    rw [hd, real_inner_smul_right]
  have hnorm_gstep : ‖g (y (k + 1)) - g (x (k + 2))‖ ^ 2 =
      ‖g (y (k + 1))‖ ^ 2 - 2 * ⟪g (x (k + 2)), g (y (k + 1))⟫_ℝ + ‖g (x (k + 2))‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (g (y (k + 1))) (g (x (k + 2)))]
  have hlhs : completeLyapunov f g L x y xStar (k + 2) - completeLyapunov f g L x y xStar (k + 1) =
      (l₂ ^ 2 * (f (x (k + 2)) - f xStar) - l₁ ^ 2 * (f (x (k + 1)) - f xStar)) +
        (L / 2) * (‖v‖ ^ 2 - ‖u‖ ^ 2) + nagGradPenalty g L x y (k + 1) := by
    simp only [completeLyapunov_def, naiveLyapunov_succ]
    change (l₂ ^ 2 * (f (x (k + 2)) - f xStar) + L / 2 * ‖v‖ ^ 2 +
        ∑ i ∈ Finset.Ico 1 (k + 2), nagGradPenalty g L x y i) -
      (l₁ ^ 2 * (f (x (k + 1)) - f xStar) + L / 2 * ‖u‖ ^ 2 +
        ∑ i ∈ Finset.Ico 1 (k + 1), nagGradPenalty g L x y i) = _
    linarith [hico]
  rw [hlhs, hnorm_vu]
  simp only [nagGradPenalty_def, ic0L_def, hgStar, zero_sub, norm_neg]
  change (l₂ ^ 2 * (f (x (k + 2)) - f xStar) - l₁ ^ 2 * (f (x (k + 1)) - f xStar)) +
      L / 2 * (-2 * (l₂ / L) * ⟪g (y (k + 1)), u⟫_ℝ + (l₂ / L) ^ 2 * ‖g (y (k + 1))‖ ^ 2) +
      1 / (2 * L) * (l₂ ^ 2 * ‖g (x (k + 2))‖ ^ 2 + l₂ * ‖g (y (k + 1))‖ ^ 2 +
        l₁ ^ 2 * ‖g (y (k + 1)) - g (x (k + 1))‖ ^ 2) =
    l₂ ^ 2 * (f (x (k + 2)) - f (y (k + 1)) + ⟪g (x (k + 2)), y (k + 1) - x (k + 2)⟫_ℝ +
        1 / (2 * L) * ‖g (y (k + 1)) - g (x (k + 2))‖ ^ 2) +
      l₁ ^ 2 * (f (y (k + 1)) - f (x (k + 1)) + ⟪g (y (k + 1)), x (k + 1) - y (k + 1)⟫_ℝ +
        1 / (2 * L) * ‖g (x (k + 1)) - g (y (k + 1))‖ ^ 2) +
      l₂ * (f (y (k + 1)) - f xStar + ⟪g (y (k + 1)), xStar - y (k + 1)⟫_ℝ +
        1 / (2 * L) * ‖g (y (k + 1))‖ ^ 2)
  rw [hinner_step, hnorm_gstep, norm_sub_rev (g (x (k + 1))) (g (y (k + 1)))]
  have hcomb_lin :
      l₁ ^ 2 * ⟪g (y (k + 1)), x (k + 1) - y (k + 1)⟫_ℝ =
        -l₂ * ⟪g (y (k + 1)), u⟫_ℝ - l₂ * ⟪g (y (k + 1)), xStar - y (k + 1)⟫_ℝ := by
    linarith [hinner_comb]
  have hf_cancel : l₂ ^ 2 * (f (x (k + 2)) - f (y (k + 1))) +
      l₁ ^ 2 * (f (y (k + 1)) - f (x (k + 1))) + l₂ * (f (y (k + 1)) - f xStar) =
      l₂ ^ 2 * (f (x (k + 2)) - f xStar) - l₁ ^ 2 * (f (x (k + 1)) - f xStar) := by
    linear_combination -(f (y (k + 1)) - f xStar) * hsq
  have hnorm_cancel :
      L / 2 * ((l₂ / L) ^ 2 * ‖g (y (k + 1))‖ ^ 2) +
        1 / (2 * L) * (l₂ ^ 2 * ‖g (x (k + 2))‖ ^ 2 + l₂ * ‖g (y (k + 1))‖ ^ 2) =
      l₂ ^ 2 * ((1 / L) * ⟪g (x (k + 2)), g (y (k + 1))⟫_ℝ +
        1 / (2 * L) * (‖g (y (k + 1))‖ ^ 2 - 2 * ⟪g (x (k + 2)), g (y (k + 1))⟫_ℝ +
          ‖g (x (k + 2))‖ ^ 2)) +
      l₂ * (1 / (2 * L) * ‖g (y (k + 1))‖ ^ 2) := by
    field_simp
    ring
  have hinner_L : L / 2 * (-2 * (l₂ / L) * ⟪g (y (k + 1)), u⟫_ℝ) =
      -l₂ * ⟪g (y (k + 1)), u⟫_ℝ := by
    field_simp
  linarith

private lemma grad_eq_zero_of_isMin_of_hasFDerivAt {f : E → ℝ} {g : E → E} {xStar : E}
    (hd : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) (hmin : IsMinOn f univ xStar) :
    g xStar = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • g xStar)
  have hloc : IsLocalMin φ 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (xStar + t • g xStar))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • g xStar) (g xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g xStar)).const_add xStar
  have hderiv : HasDerivAt φ (‖g xStar‖ ^ 2) 0 := by
    have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • g xStar) := by
      simpa only [zero_smul, add_zero] using hd
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hsq : ‖g xStar‖ ^ 2 = 0 := hloc.hasDerivAt_eq_zero hderiv
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- **Global monotonicity of the complete NAG Lyapunov potential on `F_{0,L}`.**
For `0 < L`, convex `f` with Fréchet gradient `g`, `L`-quadratic upper bound, global minimizer
`xStar`, and any NAG trajectory `(x, y)`, `completeLyapunov f g L x y xStar` is antitone on `ℕ`. -/
theorem completeLyapunov_antitone {L : ℝ} {f : E → ℝ} {g : E → E} {x y : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hmin : IsMinOn f univ xStar) (hnag : IsNagSeq L g x y) :
    Antitone (completeLyapunov f g L x y xStar) := by
  have hgStar : g xStar = 0 := grad_eq_zero_of_isMin_of_hasFDerivAt (hd xStar) hmin
  have hic : ∀ u v : E, ic0L f g L u v ≤ 0 := ic0L_nonpos hL hf hd hub
  refine antitone_nat_of_succ_le fun t ↦ ?_
  cases t with
  | zero =>
    rw [completeLyapunov_one, completeLyapunov_zero]
    have h0 := naiveLyapunov_one_sub_zero_eq (f := f) hL hnag hgStar
    have hpen : 0 ≤ nagGradPenalty g L x y 0 := nagGradPenalty_nonneg hL g x y 0
    have h1 := hic (x 0) (x 1)
    have h2 := hic xStar (x 0)
    rw [naiveLyapunov_zero] at h0
    linarith
  | succ k =>
    have hstep := completeLyapunov_succ_sub_eq (f := f) hL hnag hgStar (Nat.succ_pos k)
    have h1 : nagLambda (k + 2) ^ 2 * ic0L f g L (y (k + 1)) (x (k + 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hic (y (k + 1)) (x (k + 2)))
    have h2 : nagLambda (k + 1) ^ 2 * ic0L f g L (x (k + 1)) (y (k + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hic (x (k + 1)) (y (k + 1)))
    have h3 : nagLambda (k + 2) * ic0L f g L xStar (y (k + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (nagLambda_pos (k + 2) (by omega)).le
        (hic xStar (y (k + 1)))
    linarith

/-- For every `t : ℕ`, `completeLyapunov f g L x y xStar t ≤ (L / 2) * ‖x 0 - xStar‖ ^ 2`. -/
theorem completeLyapunov_le_init {L : ℝ} {f : E → ℝ} {g : E → E} {x y : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hmin : IsMinOn f univ xStar) (hnag : IsNagSeq L g x y) (t : ℕ) :
    completeLyapunov f g L x y xStar t ≤ (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
  simpa only [completeLyapunov_zero] using
    completeLyapunov_antitone hL hf hd hub hmin hnag (Nat.zero_le t)

/-! ### Convergence rates: `O(1 / T^2)` suboptimality and `O(1 / T^3)` gradient norm -/

/-- **`O(1 / T^2)` function-value convergence rate (`eq:naive_lyap`, line 696).**
For every `T ≥ 1`, `f (x T) - f xStar ≤ 2 * L * ‖x 0 - xStar‖ ^ 2 / ((T : ℝ) + 1) ^ 2`. -/
theorem nag_suboptimality_rate {L : ℝ} {f : E → ℝ} {g : E → E} {x y : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hmin : IsMinOn f univ xStar) (hnag : IsNagSeq L g x y) {T : ℕ} (hT : 1 ≤ T) :
    f (x T) - f xStar ≤ 2 * L * ‖x 0 - xStar‖ ^ 2 / ((T : ℝ) + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  have hlyap := completeLyapunov_le_init hL hf hd hub hmin hnag (k + 1)
  rw [completeLyapunov_def, naiveLyapunov_succ] at hlyap
  have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.Ico 1 (k + 1), nagGradPenalty g L x y s :=
    Finset.sum_nonneg fun s _ ↦ nagGradPenalty_nonneg hL g x y s
  have hanchor_nonneg : 0 ≤ (L / 2) *
      ‖nagLambda (k + 1) • (x (k + 1) - xStar) + (1 - nagLambda (k + 1)) • (x k - xStar)‖ ^ 2 := by
    positivity
  have hdrop : nagLambda (k + 1) ^ 2 * (f (x (k + 1)) - f xStar) ≤
      (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
    linarith
  have hsub_nonneg : 0 ≤ f (x (k + 1)) - f xStar := sub_nonneg.2 (hmin (mem_univ _))
  have hlam : (((k + 1 : ℕ) : ℝ) + 1) / 2 ≤ nagLambda (k + 1) :=
    nagLambda_ge (k + 1) (Nat.succ_pos k)
  have hlam_sq : ((((k + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 ≤ nagLambda (k + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlam 2
  have hlow : ((((k + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * (f (x (k + 1)) - f xStar) ≤
      (L / 2) * ‖x 0 - xStar‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hlam_sq hsub_nonneg).trans hdrop
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) + 1) ^ 2)]
  linarith

/-- Cubic lower bound `(T : ℝ) ^ 3 / 12 ≤ ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2` for every
`T ≥ 2`. -/
theorem sum_nagLambda_succ_sq_ge {T : ℕ} (hT : 2 ≤ T) :
    (T : ℝ) ^ 3 / 12 ≤ ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 := by
  have hpoly : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ 3 / 12 ≤ ∑ s ∈ Finset.Ico 1 n, (((s : ℝ) + 2) / 2) ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hico2 : Finset.Ico 1 2 = {1} := by decide
      rw [hico2, Finset.sum_singleton]
      norm_num
    | succ m hm ih =>
      have hsplit : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
      have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
  refine (hpoly T hT).trans ?_
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hlam : (((s + 1 : ℕ) : ℝ) + 1) / 2 ≤ nagLambda (s + 1) :=
    nagLambda_ge (s + 1) (Nat.succ_pos s)
  have hcast : (((s + 1 : ℕ) : ℝ) + 1) / 2 = ((s : ℝ) + 2) / 2 := by
    push_cast
    ring
  rw [hcast] at hlam
  exact pow_le_pow_left₀ (by positivity) hlam 2

/-- **`O(1 / T^3)` minimum squared-gradient-norm convergence rate (line 715, existential form).**
For every `T ≥ 2`, there exists `t ∈ Finset.Icc 2 T` such that
`‖g (x t)‖ ^ 2 ≤ 12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3`. -/
theorem nag_min_grad_norm_sq_rate {L : ℝ} {f : E → ℝ} {g : E → E} {x y : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hmin : IsMinOn f univ xStar) (hnag : IsNagSeq L g x y) {T : ℕ} (hT : 2 ≤ T) :
    ∃ t ∈ Finset.Icc 2 T,
      ‖g (x t)‖ ^ 2 ≤ 12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3 := by
  have hlyap := completeLyapunov_le_init hL hf hd hub hmin hnag T
  rw [completeLyapunov_def] at hlyap
  have hnaive_nonneg : 0 ≤ naiveLyapunov f L x xStar T := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ T)
    rw [naiveLyapunov_succ]
    have hf_nn : 0 ≤ f (x (m + 1)) - f xStar := sub_nonneg.2 (hmin (mem_univ _))
    positivity
  have hpen_le : ∑ s ∈ Finset.Ico 1 T, nagGradPenalty g L x y s ≤
      (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
    linarith
  have hgrad_sum :
      (1 / (2 * L)) * ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 ≤
        (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun s _ ↦ ?_).trans hpen_le
    rw [nagGradPenalty_def]
    have hlam : 0 < nagLambda (s + 1) := nagLambda_pos (s + 1) (Nat.succ_pos s)
    have hextra : 0 ≤ nagLambda (s + 1) * ‖g (y s)‖ ^ 2 +
        nagLambda s ^ 2 * ‖g (y s) - g (x s)‖ ^ 2 := by positivity
    have hcoeff : 0 ≤ 1 / (2 * L) := by positivity
    nlinarith
  have hweighted : ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 ≤
      L ^ 2 * ‖x 0 - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_sum (by positivity : (0 : ℝ) ≤ 2 * L)
    have hlhs : 2 * L * (1 / (2 * L) *
        ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2) =
        ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 := by
      have hL_ne : L ≠ 0 := hL.ne'
      field_simp
    have hrhs : 2 * L * (L / 2 * ‖x 0 - xStar‖ ^ 2) = L ^ 2 * ‖x 0 - xStar‖ ^ 2 := by ring
    rwa [hlhs, hrhs] at hmul
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsum_lam : (T : ℝ) ^ 3 / 12 ≤ ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 :=
    sum_nagLambda_succ_sq_ge hT
  have hsum_lam_pos : 0 < ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 :=
    lt_of_lt_of_le (by positivity) hsum_lam
  by_contra! hgt
  have hstrict :
      (∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2) *
          (12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3) <
        ∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩ fun s hs ↦ ?_
    have hs_mem : s + 1 ∈ Finset.Icc 2 T := by
      simp only [Finset.mem_Ico] at hs
      simp only [Finset.mem_Icc]
      omega
    have hlam_sq_pos : 0 < nagLambda (s + 1) ^ 2 :=
      sq_pos_of_pos (nagLambda_pos (s + 1) (Nat.succ_pos s))
    exact mul_lt_mul_of_pos_left (hgt (s + 1) hs_mem) hlam_sq_pos
  have hge_bound : L ^ 2 * ‖x 0 - xStar‖ ^ 2 ≤
      (∑ s ∈ Finset.Ico 1 T, nagLambda (s + 1) ^ 2) *
        (12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3) := by
    have hmul := mul_le_mul_of_nonneg_right hsum_lam
      (by positivity : (0 : ℝ) ≤ 12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3)
    have hid : (T : ℝ) ^ 3 / 12 * (12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3) =
        L ^ 2 * ‖x 0 - xStar‖ ^ 2 := by
      have hT3 : (T : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hT_pos.ne'
      field_simp
    rwa [hid] at hmul
  linarith

/-- **`O(1 / T^3)` minimum squared-gradient-norm convergence rate (`Finset.inf'` form).**
For every `T ≥ 2`,
`((Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos T)⟩ (fun t ↦ ‖g (x t)‖ ^ 2)) ≤
  12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3`. -/
theorem nag_inf_grad_norm_sq_rate {L : ℝ} {f : E → ℝ} {g : E → E} {x y : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hmin : IsMinOn f univ xStar) (hnag : IsNagSeq L g x y) {T : ℕ} (hT : 2 ≤ T) :
    (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos T)⟩
        (fun t ↦ ‖g (x t)‖ ^ 2) ≤
      12 * L ^ 2 * ‖x 0 - xStar‖ ^ 2 / (T : ℝ) ^ 3 := by
  obtain ⟨t, ht_mem, ht_le⟩ := nag_min_grad_norm_sq_rate hL hf hd hub hmin hnag hT
  have ht_range : t ∈ Finset.range (T + 1) := by
    simp only [Finset.mem_Icc] at ht_mem
    simp only [Finset.mem_range]
    omega
  exact (Finset.inf'_le (fun s ↦ ‖g (x s)‖ ^ 2) ht_range).trans ht_le

end LyapunovRates

end Papers.arxiv_2310_02015
