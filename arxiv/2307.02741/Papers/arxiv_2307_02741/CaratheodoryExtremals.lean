module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of Logarithmic coefficients for Starlike and Convex functions associated
   with lune", arXiv:2307.02741 (v1), https://arxiv.org/abs/2307.02741. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Third-Order Rational Extremal Carathéodory Function and Uniqueness

Formalizes under standard Lean axioms the third-order rational extremal Carathéodory function and
uniqueness clause of Section 2 (Lemma 2.1) in Mandal and Ahamed (`arXiv:2307.02741v1`):

* The third-order rational Carathéodory extremal function `caratheodoryExtremalThree τ₁ τ₂ τ₃`,
  its membership in $\mathcal{P}$ (`isNormalizedCaratheodory_caratheodoryExtremalThree`), and its
  first three Taylor coefficients at `0`
  (`taylorCoeffZero_caratheodoryExtremalThree_one_two_three`).
* Uniqueness on `Metric.ball (0 : ℂ) 1` when `‖τ₁‖ < 1`, `‖τ₂‖ < 1`, and `‖τ₃‖ = 1`
  (`caratheodory_unique_of_norm_tau3_eq_one`), together with its real-$\tau_1 \in [0, 1)$
  specialization (`caratheodory_unique_of_real_tau1_of_norm_tau3_eq_one`).

## Main declarations

* `Papers.arxiv_2307_02741.caratheodoryExtremalThree`: third-order rational Carathéodory extremal
  function.
* `Papers.arxiv_2307_02741.isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `Papers.arxiv_2307_02741.taylorCoeffZero_caratheodoryExtremalThree_one_two_three`:
  Carathéodory membership and Taylor coefficients $c_1, c_2, c_3$.
* `Papers.arxiv_2307_02741.caratheodory_unique_of_norm_tau3_eq_one`,
  `Papers.arxiv_2307_02741.caratheodory_unique_of_real_tau1_of_norm_tau3_eq_one`:
  uniqueness on the open unit disc.

## Source correspondence

In `main.tex` (Section 2):

* Lemma 2.1 (third extremal uniqueness clause, p. 4):
  `caratheodoryExtremalThree`, `isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `taylorCoeffZero_caratheodoryExtremalThree_one_two_three`,
  `caratheodory_unique_of_norm_tau3_eq_one`, `caratheodory_unique_of_real_tau1_of_norm_tau3_eq_one`.

## Formalization notes

In Lemma 2.1 (`main.tex` line 371), the third uniqueness clause cites Eqs. (2.2)–(2.3) in place of
Eqs. (2.2)–(2.4) and quantifies over complex $\tau_1 \in \mathbb{D}$ while referencing
Eqs. (2.2)–(2.4) written for real $\tau_1 \in [0, 1]$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_02741

open Complex Filter Metric Set Topology

/-- Third-order rational Carathéodory extremal function $p_3(\tau_1, \tau_2, \tau_3; z)$. -/
noncomputable def caratheodoryExtremalThree (τ₁ τ₂ τ₃ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁) * z +
    (starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z ^ 2 + τ₃ * z ^ 3) /
  (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
    (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3)

/-- Definitional formula for `caratheodoryExtremalThree`. -/
theorem caratheodoryExtremalThree_def (τ₁ τ₂ τ₃ : ℂ) :
    caratheodoryExtremalThree τ₁ τ₂ τ₃ = fun z ↦
      (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁) * z +
        (starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z ^ 2 + τ₃ * z ^ 3) /
      (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
        (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3) := by
  ext z
  dsimp only [caratheodoryExtremalThree]

private noncomputable def schurThree (τ₁ τ₂ τ₃ z : ℂ) : ℂ :=
  let g₂ := (τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)
  z * ((τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂)))

private lemma norm_schurThree_lt_one {τ₁ τ₂ τ₃ z : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖schurThree τ₁ τ₂ τ₃ z‖ < 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hτ₃z : ‖τ₃ * z‖ < 1 := by
    rw [norm_mul]
    calc ‖τ₃‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hτ₃ (norm_nonneg z)
      _ < 1 := by simpa using hz1
  let g₂ : ℂ := (τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)
  have hg₂_eq : g₂ = (τ₃ * z - (-τ₂)) / (1 - starRingEnd ℂ (-τ₂) * (τ₃ * z)) := by
    dsimp only [g₂]
    simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (τ₃ * z) τ₂, mul_assoc]
  have hg₂_lt : ‖g₂‖ < 1 := by
    rw [hg₂_eq, ← mem_ball_zero_iff]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hτ₂)
      (mem_ball_zero_iff.mpr hτ₃z)
  have hzg₂ : ‖z * g₂‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg g₂]
  let g₁ : ℂ := (τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂))
  have hg₁_eq : g₁ = (z * g₂ - (-τ₁)) / (1 - starRingEnd ℂ (-τ₁) * (z * g₂)) := by
    dsimp only [g₁]
    simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (z * g₂) τ₁]
  have hg₁_lt : ‖g₁‖ < 1 := by
    rw [hg₁_eq, ← mem_ball_zero_iff]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hτ₁)
      (mem_ball_zero_iff.mpr hzg₂)
  change ‖z * g₁‖ < 1
  rw [norm_mul]
  nlinarith [norm_nonneg z, norm_nonneg g₁]

private lemma differentiableOn_schurThree {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ ≤ 1) :
    DifferentiableOn ℂ (schurThree τ₁ τ₂ τ₃) (Metric.ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hτ₃z : ‖τ₃ * z‖ < 1 := by
    rw [norm_mul]
    calc ‖τ₃‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hτ₃ (norm_nonneg z)
      _ < 1 := by simpa using hz1
  let g₂ : ℂ → ℂ := fun w ↦ (τ₂ + τ₃ * w) / (1 + starRingEnd ℂ τ₂ * τ₃ * w)
  have hg₂_eq : g₂ = fun w ↦ (τ₃ * w - (-τ₂)) / (1 - starRingEnd ℂ (-τ₂) * (τ₃ * w)) := by
    ext w
    dsimp only [g₂]
    simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (τ₃ * w) τ₂, mul_assoc]
  have hg₂_diff : DifferentiableAt ℂ g₂ z := by
    rw [hg₂_eq]
    have hM := (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -τ₂)
      (by simpa using hτ₂)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hτ₃z))
    exact hM.comp z ((differentiableAt_const τ₃).mul differentiableAt_id)
  have hg₂_lt : ‖g₂ z‖ < 1 := by
    rw [hg₂_eq, ← mem_ball_zero_iff]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hτ₂)
      (mem_ball_zero_iff.mpr hτ₃z)
  have hzg₂ : ‖z * g₂ z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg (g₂ z)]
  let M₁ : ℂ → ℂ := fun u ↦ (u - (-τ₁)) / (1 - starRingEnd ℂ (-τ₁) * u)
  have hM₁_diff : DifferentiableAt ℂ M₁ (z * g₂ z) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (by simpa using hτ₁)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzg₂))
  have hmul_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w * g₂ w) z :=
    differentiableAt_id.fun_mul hg₂_diff
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ w * (M₁ ∘ fun u : ℂ ↦ u * g₂ u) w) z :=
    differentiableAt_id.fun_mul (hM₁_diff.comp z hmul_diff)
  refine hcomp.differentiableWithinAt.congr (fun w _ ↦ ?_) ?_
  · dsimp only [schurThree, g₂, M₁, Function.comp_apply]
    simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (w * _) τ₁]
  · dsimp only [schurThree, g₂, M₁, Function.comp_apply]
    simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (z * _) τ₁]

private lemma one_add_div_one_sub_schurThree_eq {τ₁ τ₂ τ₃ z : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + schurThree τ₁ τ₂ τ₃ z) / (1 - schurThree τ₁ τ₂ τ₃ z) =
      caratheodoryExtremalThree τ₁ τ₂ τ₃ z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hd₂ : 1 + starRingEnd ℂ τ₂ * τ₃ * z ≠ 0 := by
    intro h0
    have h1 : ‖starRingEnd ℂ τ₂ * τ₃ * z‖ = 1 := by
      have : -(starRingEnd ℂ τ₂ * τ₃ * z) = 1 := by linear_combination -h0
      simpa [norm_neg] using congrArg norm this
    rw [norm_mul, norm_mul, Complex.norm_conj] at h1
    have h23 : ‖τ₂‖ * ‖τ₃‖ ≤ 1 := by nlinarith [norm_nonneg τ₂, norm_nonneg τ₃]
    nlinarith [norm_nonneg τ₂, norm_nonneg τ₃, norm_nonneg z]
  let g₂ : ℂ := (τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)
  have hg₂_lt : ‖g₂‖ < 1 := by
    have hτ₃z : ‖τ₃ * z‖ < 1 := by
      rw [norm_mul]
      calc ‖τ₃‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hτ₃ (norm_nonneg z)
        _ < 1 := by simpa using hz1
    have hg₂_eq : g₂ = (τ₃ * z - (-τ₂)) / (1 - starRingEnd ℂ (-τ₂) * (τ₃ * z)) := by
      dsimp only [g₂]
      simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (τ₃ * z) τ₂, mul_assoc]
    rw [hg₂_eq, ← mem_ball_zero_iff]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hτ₂)
      (mem_ball_zero_iff.mpr hτ₃z)
  have hd₁ : 1 + starRingEnd ℂ τ₁ * (z * g₂) ≠ 0 := by
    intro h0
    have h1 : ‖starRingEnd ℂ τ₁ * (z * g₂)‖ = 1 := by
      have : -(starRingEnd ℂ τ₁ * (z * g₂)) = 1 := by linear_combination -h0
      simpa [norm_neg] using congrArg norm this
    rw [norm_mul, norm_mul, Complex.norm_conj] at h1
    have hzg : ‖z‖ * ‖g₂‖ ≤ 1 := by nlinarith [norm_nonneg z, norm_nonneg g₂]
    nlinarith [norm_nonneg τ₁, norm_nonneg z, norm_nonneg g₂]
  have hw_lt : ‖schurThree τ₁ τ₂ τ₃ z‖ < 1 := norm_schurThree_lt_one hτ₁ hτ₂ hτ₃ hz
  have h1w : 1 - schurThree τ₁ τ₂ τ₃ z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one hw_lt).ne_zero
  have hd_prod : (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (1 + starRingEnd ℂ τ₁ * (z * g₂)) =
      1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂) * z +
        starRingEnd ℂ τ₁ * τ₃ * z ^ 2 := by
    dsimp only [g₂]
    calc (1 + starRingEnd ℂ τ₂ * τ₃ * z) *
          (1 + starRingEnd ℂ τ₁ * (z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z))))
        = (1 + starRingEnd ℂ τ₂ * τ₃ * z) +
          starRingEnd ℂ τ₁ * z * ((1 + starRingEnd ℂ τ₂ * τ₃ * z) *
          ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z))) := by ring
      _ = (1 + starRingEnd ℂ τ₂ * τ₃ * z) + starRingEnd ℂ τ₁ * z * (τ₂ + τ₃ * z) := by
          rw [mul_div_cancel₀ _ hd₂]
      _ = 1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂) * z +
          starRingEnd ℂ τ₁ * τ₃ * z ^ 2 := by ring
  have hd_sub : (1 + starRingEnd ℂ τ₁ * (z * g₂)) * (1 - schurThree τ₁ τ₂ τ₃ z) =
      (1 + starRingEnd ℂ τ₁ * (z * g₂)) - z * (τ₁ + z * g₂) := by
    change (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
      (1 - z * ((τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂)))) = _
    calc (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
          (1 - z * ((τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂))))
        = (1 + starRingEnd ℂ τ₁ * (z * g₂)) -
          z * ((1 + starRingEnd ℂ τ₁ * (z * g₂)) *
          ((τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂)))) := by ring
      _ = (1 + starRingEnd ℂ τ₁ * (z * g₂)) - z * (τ₁ + z * g₂) := by
          rw [mul_div_cancel₀ _ hd₁]
  have hd_add : (1 + starRingEnd ℂ τ₁ * (z * g₂)) * (1 + schurThree τ₁ τ₂ τ₃ z) =
      (1 + starRingEnd ℂ τ₁ * (z * g₂)) + z * (τ₁ + z * g₂) := by
    change (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
      (1 + z * ((τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂)))) = _
    calc (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
          (1 + z * ((τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂))))
        = (1 + starRingEnd ℂ τ₁ * (z * g₂)) +
          z * ((1 + starRingEnd ℂ τ₁ * (z * g₂)) *
          ((τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂)))) := by ring
      _ = (1 + starRingEnd ℂ τ₁ * (z * g₂)) + z * (τ₁ + z * g₂) := by
          rw [mul_div_cancel₀ _ hd₁]
  have hd_zg₂ : (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (z * (τ₁ + z * g₂)) =
      (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (z * τ₁) + z ^ 2 * (τ₂ + τ₃ * z) := by
    dsimp only [g₂]
    calc (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (z * (τ₁ + z * ((τ₂ + τ₃ * z) /
          (1 + starRingEnd ℂ τ₂ * τ₃ * z))))
        = (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (z * τ₁) +
          z ^ 2 * ((1 + starRingEnd ℂ τ₂ * τ₃ * z) * ((τ₂ + τ₃ * z) /
          (1 + starRingEnd ℂ τ₂ * τ₃ * z))) := by ring
      _ = (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (z * τ₁) + z ^ 2 * (τ₂ + τ₃ * z) := by
          rw [mul_div_cancel₀ _ hd₂]
  have hd_tot : (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
      (1 - schurThree τ₁ τ₂ τ₃ z) =
      1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
        (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3 := by
    rw [mul_assoc, hd_sub, mul_sub, hd_prod, hd_zg₂]
    ring
  have hnum_tot : (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
      (1 + schurThree τ₁ τ₂ τ₃ z) =
      1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁) * z +
        (starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z ^ 2 + τ₃ * z ^ 3 := by
    rw [mul_assoc, hd_add, mul_add, hd_prod, hd_zg₂]
    ring
  have hd_den : 1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
      (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3 ≠ 0 := by
    rw [← hd_tot]
    exact mul_ne_zero (mul_ne_zero hd₂ hd₁) h1w
  dsimp only [caratheodoryExtremalThree]
  rw [div_eq_div_iff h1w hd_den]
  calc (1 + schurThree τ₁ τ₂ τ₃ z) *
        (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
          (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3)
      = (1 + schurThree τ₁ τ₂ τ₃ z) *
          ((1 + starRingEnd ℂ τ₂ * τ₃ * z) * (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
            (1 - schurThree τ₁ τ₂ τ₃ z)) := by rw [hd_tot]
    _ = ((1 + starRingEnd ℂ τ₂ * τ₃ * z) * (1 + starRingEnd ℂ τ₁ * (z * g₂)) *
          (1 + schurThree τ₁ τ₂ τ₃ z)) * (1 - schurThree τ₁ τ₂ τ₃ z) := by ring
    _ = (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁) * z +
          (starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z ^ 2 + τ₃ * z ^ 3) *
          (1 - schurThree τ₁ τ₂ τ₃ z) := by rw [hnum_tot]

/-- For `‖τ₁‖ < 1`, `‖τ₂‖ < 1`, and `‖τ₃‖ ≤ 1`, `caratheodoryExtremalThree τ₁ τ₂ τ₃` belongs
to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ ≤ 1) :
    IsNormalizedCaratheodory (caratheodoryExtremalThree τ₁ τ₂ τ₃) := by
  have hschwarz : IsSchwarzMap (schurThree τ₁ τ₂ τ₃) := isSchwarzMap_iff.mpr
    ⟨differentiableOn_schurThree hτ₁ hτ₂ hτ₃,
      fun _ hz ↦ mem_ball_zero_iff.mpr (norm_schurThree_lt_one hτ₁ hτ₂ hτ₃ hz),
      by simp [schurThree]⟩
  have hp_schwarz : IsNormalizedCaratheodory
      (fun z ↦ (1 + schurThree τ₁ τ₂ τ₃ z) / (1 - schurThree τ₁ τ₂ τ₃ z)) :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨schurThree τ₁ τ₂ τ₃, hschwarz.differentiableOn, hschwarz.map_zero,
        fun _ hz ↦ hschwarz.norm_le_norm hz, fun _ _ ↦ rfl⟩
  obtain ⟨hp_disc, hp0⟩ := isNormalizedCaratheodory_iff.mp hp_schwarz
  obtain ⟨hp_diff, hp_re⟩ := isCaratheodoryOnDisc_iff.mp hp_disc
  have heq : Set.EqOn (fun z ↦ (1 + schurThree τ₁ τ₂ τ₃ z) / (1 - schurThree τ₁ τ₂ τ₃ z))
      (caratheodoryExtremalThree τ₁ τ₂ τ₃) (Metric.ball 0 1) := fun z hz ↦
    one_add_div_one_sub_schurThree_eq hτ₁ hτ₂ hτ₃ hz
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨hp_diff.congr heq.symm, fun z hz ↦ ?_⟩, ?_⟩
  · rw [← heq hz]
    exact hp_re z hz
  · rw [← heq (mem_ball_self one_pos)]
    exact hp0

private lemma cubic_derivs_zero (c₁ c₂ c₃ : ℂ) :
    let P : ℂ → ℂ := fun z ↦ 1 + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3
    P 0 = 1 ∧ deriv P 0 = c₁ ∧ iteratedDeriv 2 P 0 = 2 * c₂ ∧ iteratedDeriv 3 P 0 = 6 * c₃ := by
  intro P
  have hd1 : deriv P = fun z ↦ c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2 := funext fun z ↦ by
    have h1 := ((hasDerivAt_id' z).const_mul c₁).const_add (1 : ℂ)
    have h2 := ((hasDerivAt_id' z).pow 2).const_mul c₂
    have h3 := ((hasDerivAt_id' z).pow 3).const_mul c₃
    exact (((h1.add h2).add h3).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv P) = fun z ↦ 2 * c₂ + 6 * c₃ * z := funext fun z ↦ by
    rw [hd1]
    have h1 := ((hasDerivAt_id' z).const_mul (2 * c₂)).const_add c₁
    have h2 := ((hasDerivAt_id' z).pow 2).const_mul (3 * c₃)
    exact ((h1.add h2).congr_deriv (by ring)).deriv
  have hd3 : deriv (deriv (deriv P)) 0 = 6 * c₃ := by
    rw [hd2]
    exact ((((hasDerivAt_id' (0 : ℂ)).const_mul (6 * c₃)).const_add (2 * c₂)).congr_deriv
      (by ring)).deriv
  refine ⟨by simp [P], by rw [hd1]; ring, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; ring
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3]

private lemma leibniz_one_two_three_zero {f g h : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hev : (f * g) =ᶠ[𝓝 (0 : ℂ)] h) :
    (deriv f 0 * g 0 + f 0 * deriv g 0 = deriv h 0) ∧
      (iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * iteratedDeriv 2 g 0 =
        iteratedDeriv 2 h 0) ∧
      (iteratedDeriv 3 f 0 * g 0 + 3 * iteratedDeriv 2 f 0 * deriv g 0 +
        3 * deriv f 0 * iteratedDeriv 2 g 0 + f 0 * iteratedDeriv 3 g 0 = iteratedDeriv 3 h 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hev.deriv_eq
    rwa [(hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv] at h1
  · have h2 := hev.iteratedDeriv_eq 2
    rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h2
    norm_num [Nat.choose] at h2; linear_combination h2
  · have h3 := hev.iteratedDeriv_eq 3
    rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h3
    norm_num [Nat.choose] at h3; linear_combination h3

/-- First three Taylor coefficients at `0` of `caratheodoryExtremalThree τ₁ τ₂ τ₃` when
`‖τ₁‖ < 1`, `‖τ₂‖ < 1`, and `‖τ₃‖ ≤ 1`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_one_two_three {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ ≤ 1) :
    taylorCoeffZero (caratheodoryExtremalThree τ₁ τ₂ τ₃) 1 = 2 * τ₁ ∧
      taylorCoeffZero (caratheodoryExtremalThree τ₁ τ₂ τ₃) 2 =
        2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      taylorCoeffZero (caratheodoryExtremalThree τ₁ τ₂ τ₃) 3 =
        2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  let p := caratheodoryExtremalThree τ₁ τ₂ τ₃
  have hp := isNormalizedCaratheodory_caratheodoryExtremalThree hτ₁ hτ₂ hτ₃
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  let A₁ : ℂ := starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁
  let A₂ : ℂ := starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂
  let B₁ : ℂ := starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁
  let B₂ : ℂ := starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂
  let N : ℂ → ℂ := fun z ↦ 1 + A₁ * z + A₂ * z ^ 2 + τ₃ * z ^ 3
  let D : ℂ → ℂ := fun z ↦ 1 + B₁ * z + B₂ * z ^ 2 + (-τ₃) * z ^ 3
  have hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, D z ≠ 0 := by
    intro z hz h0'
    have h1 : 1 - schurThree τ₁ τ₂ τ₃ z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (norm_schurThree_lt_one hτ₁ hτ₂ hτ₃ hz)).ne_zero
    have heq := one_add_div_one_sub_schurThree_eq hτ₁ hτ₂ hτ₃ hz
    have hD_eq : caratheodoryExtremalThree τ₁ τ₂ τ₃ z = N z / D z := by
      dsimp only [caratheodoryExtremalThree, N, D, A₁, A₂, B₁, B₂]
      ring_nf
    rw [hD_eq, h0', div_zero] at heq
    have hnum : 1 + schurThree τ₁ τ₂ τ₃ z = 0 := (div_eq_zero_iff.mp heq).resolve_right h1
    have hnorm : ‖schurThree τ₁ τ₂ τ₃ z‖ = 1 := by
      have : -schurThree τ₁ τ₂ τ₃ z = 1 := by linear_combination -hnum
      simpa [norm_neg] using congrArg norm this
    linarith [norm_schurThree_lt_one hτ₁ hτ₂ hτ₃ hz]
  have hND : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z * D z = N z := fun z hz ↦ by
    have hD_eq : p z = N z / D z := by
      dsimp only [p, caratheodoryExtremalThree, N, D, A₁, A₂, B₁, B₂]
      ring_nf
    rw [hD_eq, div_mul_cancel₀ _ (hD_ne z hz)]
  have hD_an : AnalyticAt ℂ D 0 := by unfold D; fun_prop
  have hp_an : AnalyticAt ℂ p 0 := hp_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hev : (p * D) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz; exact hND z hz
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  obtain ⟨hD0, hD1, hD2, hD3⟩ := cubic_derivs_zero B₁ B₂ (-τ₃)
  obtain ⟨_, hN1, hN2, hN3⟩ := cubic_derivs_zero A₁ A₂ τ₃
  obtain ⟨hleib1, hleib2, hleib3⟩ := leibniz_one_two_three_zero hp_an hD_an hev
  change D 0 = 1 at hD0; change deriv D 0 = B₁ at hD1
  change iteratedDeriv 2 D 0 = 2 * B₂ at hD2; change iteratedDeriv 3 D 0 = 6 * (-τ₃) at hD3
  change deriv N 0 = A₁ at hN1; change iteratedDeriv 2 N 0 = 2 * A₂ at hN2
  change iteratedDeriv 3 N 0 = 6 * τ₃ at hN3
  rw [hp0, hD0, hD1, hN1] at hleib1
  have hc1 : deriv p 0 = 2 * τ₁ := by dsimp only [A₁, B₁] at hleib1; linear_combination hleib1
  rw [hp0, hD0, hD1, hD2, hN2, hc1] at hleib2
  have hnorm1 : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ τ₁ * τ₁ := by
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hc2 : iteratedDeriv 2 p 0 = 4 * τ₁ ^ 2 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ := by
    rw [hnorm1]; dsimp only [A₂, B₁, B₂] at hleib2 ⊢; linear_combination hleib2
  rw [hp0, hD0, hD1, hD2, hD3, hN3, hc1, hc2, hnorm1] at hleib3
  have hnorm2 : ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ τ₂ * τ₂ := by
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hc3 : iteratedDeriv 3 p 0 =
      6 * (2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
    rw [hnorm1, hnorm2]; dsimp only [B₁, B₂] at hleib3; linear_combination hleib3
  refine ⟨by rw [Complex.taylorCoeffZero_one, hc1],
    by rw [Complex.taylorCoeffZero_two, hc2]; ring,
    by rw [Complex.taylorCoeffZero_three, hc3]; ring⟩

/-- Third-order extremal Carathéodory uniqueness: if `‖τ₁‖ < 1`, `‖τ₂‖ < 1`, `‖τ₃‖ = 1`, and
$p \in \mathcal{P}$ has $c_1, c_2, c_3$ given by the third-order Schur–Libera–Złotkiewicz formulas,
then $p$ agrees on $\mathbb{D}$ with `caratheodoryExtremalThree τ₁ τ₂ τ₃`. -/
theorem caratheodory_unique_of_norm_tau3_eq_one {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {τ₁ τ₂ τ₃ : ℂ} (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ = 1)
    (hc₁ : taylorCoeffZero p 1 = 2 * τ₁)
    (hc₂ : taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂)
    (hc₃ : taylorCoeffZero p 3 =
      2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) :
    Set.EqOn p (caratheodoryExtremalThree τ₁ τ₂ τ₃) (Metric.ball 0 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hω_diff, hω0, hω_norm, hp_rep⟩ := hp.cayleySchwarzMap_spec
  set ω : ℂ → ℂ := cayleySchwarzMap p
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun _ hz ↦ mem_ball_zero_iff.mpr ((hω_norm _ hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω_diff
  have hω_mul : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z; rw [sub_zero, smul_eq_mul, hω0, sub_zero] at h; exact h.symm
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt
      (isOpen_ball.mem_nhds h0)
  have hψ_an : AnalyticAt ℂ ψ 0 := hψ_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hω_an : AnalyticAt ℂ ω 0 := hω_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hp1 : deriv p 0 = 2 * τ₁ := by rwa [Complex.taylorCoeffZero_one] at hc₁
  have hp2 : iteratedDeriv 2 p 0 = 4 * τ₁ ^ 2 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ := by
    rw [Complex.taylorCoeffZero_two] at hc₂; linear_combination 2 * hc₂
  have hp3 : iteratedDeriv 3 p 0 =
      6 * (2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
    rw [Complex.taylorCoeffZero_three] at hc₃; linear_combination 6 * hc₃
  have hrel_p : (p * (fun z ↦ 1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    change p z * (1 - ω z) = 1 + ω z
    rw [hp_rep z hz, div_mul_cancel₀ _ h1ω]
  obtain ⟨hlp1, hlp2, hlp3⟩ :=
    leibniz_one_two_three_zero hp_an (analyticAt_const.sub hω_an) hrel_p
  have hd_sub : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun z ↦ 1 - ω z) 0 = -iteratedDeriv k ω 0 := by
    intro k hk
    rcases k with _ | k
    · omega
    · rw [iteratedDeriv_succ', iteratedDeriv_succ',
        show deriv (fun z ↦ 1 - ω z) = -deriv ω from funext fun z ↦ by simp]
      exact iteratedDeriv_neg k (deriv ω) 0
  have hd_add : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun z ↦ 1 + ω z) 0 = iteratedDeriv k ω 0 := by
    intro k hk
    rcases k with _ | k
    · omega
    · rw [iteratedDeriv_succ', iteratedDeriv_succ',
        show deriv (fun z ↦ 1 + ω z) = deriv ω from funext fun z ↦ by simp]
  have hd1_sub := hd_sub 1 le_rfl; rw [iteratedDeriv_one, iteratedDeriv_one] at hd1_sub
  have hd1_add := hd_add 1 le_rfl; rw [iteratedDeriv_one, iteratedDeriv_one] at hd1_add
  have hd2_sub := hd_sub 2 (by omega); have hd2_add := hd_add 2 (by omega)
  have hd3_sub := hd_sub 3 (by omega); have hd3_add := hd_add 3 (by omega)
  change deriv p 0 * (1 - ω 0) + p 0 * deriv (fun z ↦ 1 - ω z) 0 = deriv (fun z ↦ 1 + ω z) 0
    at hlp1
  rw [hp0, hω0, hd1_sub, hd1_add, hp1] at hlp1
  have hω1 : deriv ω 0 = τ₁ := by linear_combination -hlp1 / 2
  change iteratedDeriv 2 p 0 * (1 - ω 0) + 2 * deriv p 0 * deriv (fun z ↦ 1 - ω z) 0 +
      p 0 * iteratedDeriv 2 (fun z ↦ 1 - ω z) 0 = iteratedDeriv 2 (fun z ↦ 1 + ω z) 0 at hlp2
  rw [hp0, hω0, hd1_sub, hd2_sub, hd2_add, hp1, hp2, hω1] at hlp2
  have hω2 : iteratedDeriv 2 ω 0 = 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ := by
    linear_combination -hlp2 / 2
  change iteratedDeriv 3 p 0 * (1 - ω 0) + 3 * iteratedDeriv 2 p 0 * deriv (fun z ↦ 1 - ω z) 0 +
      3 * deriv p 0 * iteratedDeriv 2 (fun z ↦ 1 - ω z) 0 +
      p 0 * iteratedDeriv 3 (fun z ↦ 1 - ω z) 0 = iteratedDeriv 3 (fun z ↦ 1 + ω z) 0 at hlp3
  rw [hp0, hω0, hd1_sub, hd2_sub, hd3_sub, hd3_add, hp1, hp2, hp3, hω1, hω2] at hlp3
  have hω3 : iteratedDeriv 3 ω 0 =
      6 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) *
        (-starRingEnd ℂ τ₁ * τ₂ ^ 2 + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
    linear_combination -hlp3 / 2
  obtain ⟨hlω1, hlω2, hlω3⟩ := leibniz_one_two_three_zero analyticAt_id hψ_an
    (Filter.EventuallyEq.of_eq (funext fun z ↦ (hω_mul z).symm))
  have hid2 : iteratedDeriv 2 (id : ℂ → ℂ) 0 = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
      funext deriv_id, deriv_const]
  have hid3 : iteratedDeriv 3 (id : ℂ → ℂ) 0 = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one,
      show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext deriv_id,
      show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 from funext fun z ↦ deriv_const z _,
      deriv_const]
  simp only [id_eq, zero_mul, add_zero, hid2, hid3] at hlω1 hlω2 hlω3
  have hψ0 : ψ 0 = τ₁ := by simpa [deriv_id] using hlω1.trans hω1
  have hψ1 : deriv ψ 0 = ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ := by
    rw [deriv_id] at hlω2; linear_combination (hlω2.trans hω2) / 2
  have hψ2 : iteratedDeriv 2 ψ 0 =
      2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) *
        (-starRingEnd ℂ τ₁ * τ₂ ^ 2 + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
    rw [deriv_id] at hlω3; linear_combination (hlω3.trans hω3) / 3
  have hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]; exact hω.norm_dslope_le_one hw
    have hconst := eq_const_of_exists_max hψ_diff hz hismax (mem_ball_self one_pos)
    have hnorm0 : ‖ψ 0‖ = 1 := by rw [hconst]; exact hmax
    rw [hψ0] at hnorm0; linarith
  let M : ℂ → ℂ := fun w ↦ (w - τ₁) / (1 - starRingEnd ℂ τ₁ * w)
  let g : ℂ → ℂ := M ∘ ψ
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hτ₁).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hτ₁).comp hψ_maps,
      by simp [g, M, hψ0]⟩
  have hg_an : AnalyticAt ℂ g 0 := hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have h1t₁_ne : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by nlinarith [norm_nonneg τ₁])
  have h1t₁_eq : 1 - starRingEnd ℂ τ₁ * τ₁ = ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hrel_g : (g * (fun z ↦ 1 - starRingEnd ℂ τ₁ * ψ z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z - τ₁ := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ψ : 1 - starRingEnd ℂ τ₁ * ψ z ≠ 0 := by
      have hprod : ‖starRingEnd ℂ τ₁ * ψ z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        have hψz : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
        nlinarith [norm_nonneg τ₁, norm_nonneg (ψ z)]
      exact (isUnit_one_sub_of_norm_lt_one hprod).ne_zero
    change ((ψ z - τ₁) / (1 - starRingEnd ℂ τ₁ * ψ z)) * (1 - starRingEnd ℂ τ₁ * ψ z) = ψ z - τ₁
    exact div_mul_cancel₀ _ h1ψ
  obtain ⟨hlg1, hlg2, _⟩ := leibniz_one_two_three_zero hg_an
    (analyticAt_const.sub (analyticAt_const.mul hψ_an)) hrel_g
  have hd_g1 : deriv (fun z ↦ 1 - starRingEnd ℂ τ₁ * ψ z) 0 = -starRingEnd ℂ τ₁ * deriv ψ 0 :=
    ((((hψ_an.differentiableAt.hasDerivAt.const_mul
      (starRingEnd ℂ τ₁)).const_sub 1).congr_deriv (by ring))).deriv
  have hd_g2 : iteratedDeriv 2 (fun z ↦ 1 - starRingEnd ℂ τ₁ * ψ z) 0 =
      -starRingEnd ℂ τ₁ * iteratedDeriv 2 ψ 0 := by
    have hd1 : deriv (fun z ↦ 1 - starRingEnd ℂ τ₁ * ψ z) =
        fun z ↦ -(starRingEnd ℂ τ₁ * deriv ψ z) := funext fun z ↦ by simp
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, iteratedDeriv_succ', iteratedDeriv_one]
    simp [neg_mul]
  have hd_rhs1 : deriv (fun z ↦ ψ z - τ₁) 0 = deriv ψ 0 := deriv_sub_const _
  have hd_rhs2 : iteratedDeriv 2 (fun z ↦ ψ z - τ₁) 0 = iteratedDeriv 2 ψ 0 := by
    conv_lhs =>
      rw [iteratedDeriv_succ',
        show deriv (fun z ↦ ψ z - τ₁) = deriv ψ from funext fun _ ↦ deriv_sub_const _]
    rw [← iteratedDeriv_succ']
  have hg0 : g 0 = 0 := hg.map_zero
  change deriv g 0 * (1 - starRingEnd ℂ τ₁ * ψ 0) +
      g 0 * deriv (fun z ↦ 1 - starRingEnd ℂ τ₁ * ψ z) 0 = deriv (fun z ↦ ψ z - τ₁) 0 at hlg1
  rw [hψ0, hg0, h1t₁_eq, hd_rhs1, hψ1] at hlg1
  have hg1 : deriv g 0 = τ₂ := by
    have hmul : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * (deriv g 0 - τ₂) = 0 := by linear_combination hlg1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1t₁_ne)
  change iteratedDeriv 2 g 0 * (1 - starRingEnd ℂ τ₁ * ψ 0) +
      2 * deriv g 0 * deriv (fun z ↦ 1 - starRingEnd ℂ τ₁ * ψ z) 0 +
      g 0 * iteratedDeriv 2 (fun z ↦ 1 - starRingEnd ℂ τ₁ * ψ z) 0 =
      iteratedDeriv 2 (fun z ↦ ψ z - τ₁) 0 at hlg2
  rw [hψ0, hg0, h1t₁_eq, hd_g1, hd_g2, hd_rhs2, hg1, hψ1, hψ2] at hlg2
  have hg2 : iteratedDeriv 2 g 0 = 2 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    have hmul : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) *
        (iteratedDeriv 2 g 0 - 2 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) = 0 := by
      linear_combination hlg2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1t₁_ne)
  let q : ℂ → ℂ := fun z ↦ (1 + g z) / (1 - g z)
  have hq : IsNormalizedCaratheodory q := isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨g, hg.differentiableOn, hg.map_zero, fun _ hz ↦ hg.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hq_an : AnalyticAt ℂ q 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hq).1).1.analyticAt
      (isOpen_ball.mem_nhds h0)
  have hq0 : q 0 = 1 := (isNormalizedCaratheodory_iff.mp hq).2
  have hrel_q : (q * (fun z ↦ 1 - g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + g z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1g : 1 - g z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hg.mapsTo hz))).ne_zero
    change ((1 + g z) / (1 - g z)) * (1 - g z) = 1 + g z
    exact div_mul_cancel₀ _ h1g
  obtain ⟨hlq1, hlq2, _⟩ :=
    leibniz_one_two_three_zero hq_an (analyticAt_const.sub hg_an) hrel_q
  have hdg1_sub : deriv (fun z ↦ 1 - g z) 0 = -deriv g 0 := by simp
  have hdg1_add : deriv (fun z ↦ 1 + g z) 0 = deriv g 0 := by simp
  have hdg2_sub : iteratedDeriv 2 (fun z ↦ 1 - g z) 0 = -iteratedDeriv 2 g 0 := by
    conv_lhs =>
      rw [iteratedDeriv_succ',
        show deriv (fun z ↦ 1 - g z) = -deriv g from funext fun _ ↦ by simp]
    rw [iteratedDeriv_neg 1 (deriv g) 0, ← iteratedDeriv_succ']
  have hdg2_add : iteratedDeriv 2 (fun z ↦ 1 + g z) 0 = iteratedDeriv 2 g 0 := by
    conv_lhs =>
      rw [iteratedDeriv_succ',
        show deriv (fun z ↦ 1 + g z) = deriv g from funext fun _ ↦ by simp]
    rw [← iteratedDeriv_succ']
  change deriv q 0 * (1 - g 0) + q 0 * deriv (fun z ↦ 1 - g z) 0 = deriv (fun z ↦ 1 + g z) 0
    at hlq1
  rw [hq0, hg0, hdg1_sub, hdg1_add, hg1] at hlq1
  have hq1 : deriv q 0 = 2 * τ₂ := by linear_combination hlq1
  change iteratedDeriv 2 q 0 * (1 - g 0) + 2 * deriv q 0 * deriv (fun z ↦ 1 - g z) 0 +
      q 0 * iteratedDeriv 2 (fun z ↦ 1 - g z) 0 = iteratedDeriv 2 (fun z ↦ 1 + g z) 0 at hlq2
  rw [hq0, hg0, hdg1_sub, hdg2_sub, hdg2_add, hq1, hg1, hg2] at hlq2
  have hq2 : iteratedDeriv 2 q 0 / 2 =
      2 * τ₂ ^ 2 + 2 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by linear_combination hlq2 / 2
  have hq_eq : Set.EqOn q (caratheodoryExtremalTwo τ₂ τ₃) (Metric.ball 0 1) :=
    hq.eqOn_caratheodoryExtremalTwo_of_coeff hτ₂ hτ₃ hq1 hq2
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let g₂ : ℂ := (τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)
  have hd₂ : 1 + starRingEnd ℂ τ₂ * τ₃ * z ≠ 0 := by
    have hprod : ‖starRingEnd ℂ τ₂ * τ₃ * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, hτ₃, mul_one]
      nlinarith [norm_nonneg τ₂, norm_nonneg z]
    intro h0'
    have heq : -(starRingEnd ℂ τ₂ * τ₃ * z) = 1 := by linear_combination -h0'
    have hnorm : ‖starRingEnd ℂ τ₂ * τ₃ * z‖ = 1 := by simpa [norm_neg] using congrArg norm heq
    linarith
  have hg₂_lt : ‖g₂‖ < 1 := by
    have hτ₃z : ‖τ₃ * z‖ < 1 := by rw [norm_mul, hτ₃, one_mul]; exact hz1
    have hg₂_eq : g₂ = (τ₃ * z - (-τ₂)) / (1 - starRingEnd ℂ (-τ₂) * (τ₃ * z)) := by
      dsimp only [g₂]; simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (τ₃ * z) τ₂, mul_assoc]
    rw [hg₂_eq, ← mem_ball_zero_iff]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hτ₂)
      (mem_ball_zero_iff.mpr hτ₃z)
  have h1zg₂ : 1 - z * g₂ ≠ 0 := by
    have hprod : ‖z * g₂‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg g₂]
    exact (isUnit_one_sub_of_norm_lt_one hprod).ne_zero
  have h1g : 1 - g z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hg.mapsTo hz))).ne_zero
  have hq_zg₂ : (1 + z * g₂) / (1 - z * g₂) = caratheodoryExtremalTwo τ₂ τ₃ z := by
    have hnum : (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (1 + z * g₂) =
        1 + (starRingEnd ℂ τ₂ * τ₃ + τ₂) * z + τ₃ * z ^ 2 := by
      dsimp only [g₂]
      calc (1 + starRingEnd ℂ τ₂ * τ₃ * z) *
            (1 + z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)))
          = (1 + starRingEnd ℂ τ₂ * τ₃ * z) +
              z * ((1 + starRingEnd ℂ τ₂ * τ₃ * z) *
                ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z))) := by ring
        _ = (1 + starRingEnd ℂ τ₂ * τ₃ * z) + z * (τ₂ + τ₃ * z) := by rw [mul_div_cancel₀ _ hd₂]
        _ = 1 + (starRingEnd ℂ τ₂ * τ₃ + τ₂) * z + τ₃ * z ^ 2 := by ring
    have hden : (1 + starRingEnd ℂ τ₂ * τ₃ * z) * (1 - z * g₂) =
        1 + (starRingEnd ℂ τ₂ * τ₃ - τ₂) * z - τ₃ * z ^ 2 := by
      dsimp only [g₂]
      calc (1 + starRingEnd ℂ τ₂ * τ₃ * z) *
            (1 - z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)))
          = (1 + starRingEnd ℂ τ₂ * τ₃ * z) -
              z * ((1 + starRingEnd ℂ τ₂ * τ₃ * z) *
                ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z))) := by ring
        _ = (1 + starRingEnd ℂ τ₂ * τ₃ * z) - z * (τ₂ + τ₃ * z) := by rw [mul_div_cancel₀ _ hd₂]
        _ = 1 + (starRingEnd ℂ τ₂ * τ₃ - τ₂) * z - τ₃ * z ^ 2 := by ring
    have hden_ne : 1 + (starRingEnd ℂ τ₂ * τ₃ - τ₂) * z - τ₃ * z ^ 2 ≠ 0 := by
      rw [← hden]; exact mul_ne_zero hd₂ h1zg₂
    rw [caratheodoryExtremalTwo_apply, div_eq_div_iff h1zg₂ hden_ne, ← hden, ← mul_assoc,
      mul_comm (1 + z * g₂), hnum]
  have hgz_eq : g z = z * g₂ := by
    have hqq : (1 + g z) / (1 - g z) = (1 + z * g₂) / (1 - z * g₂) :=
      (hq_eq hz).trans hq_zg₂.symm
    rw [div_eq_div_iff h1g h1zg₂] at hqq
    linear_combination hqq / 2
  have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hτ₁ (hψ_maps hz)
  have hψ_eq : ψ z = (τ₁ + z * g₂) / (1 + starRingEnd ℂ τ₁ * (z * g₂)) := by
    have hgz' : (ψ z - τ₁) / (1 - starRingEnd ℂ τ₁ * ψ z) = z * g₂ := hgz_eq
    dsimp only at hinv
    rw [hgz'] at hinv
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (z * g₂) τ₁] using hinv.symm
  have hω_eq : ω z = schurThree τ₁ τ₂ τ₃ z := by
    rw [hω_mul z, hψ_eq]; rfl
  rw [hp_rep z hz, hω_eq]
  exact one_add_div_one_sub_schurThree_eq hτ₁ hτ₂ hτ₃.le hz

/-- Real-$\tau_1 \in [0, 1)$ specialization of third-order extremal Carathéodory uniqueness. -/
theorem caratheodory_unique_of_real_tau1_of_norm_tau3_eq_one {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Ico (0 : ℝ) 1)
    {τ₂ τ₃ : ℂ} (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ = 1)
    (hc₁ : taylorCoeffZero p 1 = 2 * (τ₁ : ℂ))
    (hc₂ : taylorCoeffZero p 2 = 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂)
    (hc₃ : taylorCoeffZero p 3 =
      2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) :
    Set.EqOn p (caratheodoryExtremalThree (τ₁ : ℂ) τ₂ τ₃) (Metric.ball 0 1) := by
  have hnorm : ‖(τ₁ : ℂ)‖ = τ₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hτ₁.1]
  exact caratheodory_unique_of_norm_tau3_eq_one hp (by rw [hnorm]; exact hτ₁.2) hτ₂ hτ₃ hc₁
    (by rwa [hnorm]) (by rwa [hnorm, Complex.conj_ofReal])

end Papers.arxiv_2307_02741
