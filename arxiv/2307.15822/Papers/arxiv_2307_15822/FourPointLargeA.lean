module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.FourPointHessian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Large-Parameter Analysis and `A₂`-Universal Optimality of Four-Point Configurations

Completes the large-parameter (`a ≥ 21`) four-point magic interpolant inequality and proves full
`A₂`-universal optimality (`0 < a`) for `omega4Star` and every coset configuration of
`((1 / 2) A₂) ⧸ A₂` from Section 4 and Appendix D.3 of Hardin and Tenpas, *Universally Optimal
Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), under standard Lean axioms:

* Corner derivative comparison `deriv_tildeFA2_snd_lt_fst_neg_one_one` (`\eqref{derivcomp}` for
  all `0 < a`), midpoint strict inequality `g4Large_neg_one_half_lt_tildeFA2` (`21 ≤ a`) together
  with the genuine-carrier counterexample `g4Large_neg_one_half_printed_bound_counterexample` to
  the un-halved denominator typo in Appendix D.3, and Lemma `four_pt_boundary_sections`.
* Lemma `four_pt_linearization`, Lemma `large_a_four_pt_t1_growth`, global magic-interpolant
  dominance `g4Magic_le_tildeFA2`, and
  Section 4 headline theorems `isLatticeUniversallyOptimal_fourPoint` and
  `isLatticeUniversallyOptimal_omega4Star`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 4.1.2 (`\label{4ptboundarysections}`, `\eqref{derivcomp}`):
  `four_pt_boundary_sections`, `four_pt_linearization`,
  `large_a_four_pt_t1_growth`, `g4Magic_le_tildeFA2`, `isLatticeUniversallyOptimal_fourPoint`,
  `isLatticeUniversallyOptimal_omega4Star`.
* Appendix D.3: `deriv_tildeFA2_snd_lt_fst_neg_one_one_of_ge_twentyOne`,
  `g4Large_neg_one_half_printed_bound_counterexample`, `g4Large_neg_one_half_lt_tildeFA2`.
-/

public section

namespace Papers.arxiv_2307_15822

open Set
open scoped Pointwise

/-! ### 1. Boundary Derivative Comparison, Counterexample, and Lemma `four_pt_boundary_sections` -/

/-- Corner partial-derivative inequality `∂₂ F̃_a(-1, 1) < ∂₁ F̃_a(-1, 1)` (`\eqref{derivcomp}`)
in the large-parameter regime `21 ≤ a`. -/
theorem deriv_tildeFA2_snd_lt_fst_neg_one_one_of_ge_twentyOne {a : ℝ} (ha : 21 ≤ a) :
    deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 < deriv (fun s₁ ↦ tildeFA2 a (s₁, 1)) (-1) := by
  have ha0 : 0 < a := by linarith
  have ha96 : 96 / 10 ≤ a := by linarith
  have hb1_lt := (b1FourLarge_bounds ha).2.2
  rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha0 (s₁, 1),
    deriv_potA2Large_fst ha0 (-1) 1, neg_neg]
  have hd_neg1 := (deriv_f1Large_neg_one_bounds ha96).1
  have hf2_1 := (f2Large_one_bounds ha96).1
  have hd_1 := (deriv_f1Large_one_bounds ha96).2
  have hf2_neg1 := (f2Large_neg_one_bounds ha96).2
  have hprod1 : a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4) <
      deriv (f1Large a) (-1) * f2Large a 1 := by
    have hpos : 0 < a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _)
    exact lt_of_le_of_lt (le_of_eq (mul_one _).symm)
      (lt_trans (mul_lt_mul_of_pos_right hd_neg1 zero_lt_one)
        (mul_lt_mul_of_pos_left hf2_1 (lt_trans hpos hd_neg1)))
  have hprod2 : deriv (f1Large a) 1 * f2Large a (-1) <
      (a / (2 * Real.pi ^ 2)) * (2 * (1 + epsLarge) * Real.exp (-a / 4)) := by
    have hexp : Real.exp (-3 * a / 4) < Real.exp (-a / 4) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hf2_lt : f2Large a (-1) < 2 * (1 + epsLarge) * Real.exp (-a / 4) :=
      lt_trans hf2_neg1 (mul_lt_mul_of_pos_left hexp (by rw [epsLarge_def]; positivity))
    exact lt_trans (mul_lt_mul_of_pos_right hd_1 (f2Large_pos ha0 le_rfl))
      (mul_lt_mul_of_pos_left hf2_lt (by positivity))
  rw [b1FourLargeUpper_def] at hb1_lt
  have hcmp : 3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2 <
      a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4) -
        (a / (2 * Real.pi ^ 2)) * (2 * (1 + epsLarge) * Real.exp (-a / 4)) := by
    rw [show 3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2 =
        (a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)) * (6 * (1 + epsLarge)) by ring,
      show a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4) -
          (a / (2 * Real.pi ^ 2)) * (2 * (1 + epsLarge) * Real.exp (-a / 4)) =
        (a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)) * (a - 2 - 2 * (1 + epsLarge)) by ring]
    exact mul_lt_mul_of_pos_left (by rw [epsLarge_def]; linarith) (by positivity)
  linarith

/-- Corner partial-derivative inequality `∂₂ F̃_a(-1, 1) < ∂₁ F̃_a(-1, 1)` (`\eqref{derivcomp}`)
for every `0 < a`. -/
theorem deriv_tildeFA2_snd_lt_fst_neg_one_one {a : ℝ} (ha : 0 < a) :
    deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 < deriv (fun s₁ ↦ tildeFA2 a (s₁, 1)) (-1) := by
  by_cases ha21 : 21 ≤ a
  · exact deriv_tildeFA2_snd_lt_fst_neg_one_one_of_ge_twentyOne ha21
  · have ha_le : a ≤ 21 := le_of_not_ge ha21
    obtain ⟨hi1, -, hi3⟩ := inequalitystring ha ha_le
    let φ : ℝ → ℝ := fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) (-1)
    have hφ_eq : φ = fun s₂ ↦
        deriv (f1Large a) (-1) * f2Large a s₂ - deriv (f1Large a) 1 * f2Large a (-s₂) :=
      funext fun s₂ ↦ by
        dsimp only [φ]
        rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha (s₁, s₂), deriv_potA2Large_fst ha, neg_neg]
    have hφ_cd : ContDiff ℝ ⊤ φ := by
      rw [hφ_eq]
      exact (contDiff_const.mul (contDiff_f2Large ha)).sub
        (contDiff_const.mul ((contDiff_f2Large ha).comp contDiff_neg))
    have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
    have hdφ_diff : Differentiable ℝ (deriv φ) :=
      ((hφ_cd.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable
        (by simp)
    have hdφ_mono : StrictMonoOn (deriv φ) (Icc (1 / 2) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hdφ_diff.continuous.continuousOn fun s₂ hs₂ ↦ by
        rw [show deriv (deriv φ) s₂ = iteratedDeriv 2 φ s₂ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact (third_order_partial ha ⟨le_rfl, by norm_num⟩ (interior_subset hs₂)).2
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (by norm_num : (1 / 2 : ℝ) < 1)
      (fun t _ ↦ (hφ_diff t).continuousAt.continuousWithinAt) (fun t _ ↦ (hφ_diff t).hasDerivAt)
    have hd_ξ : deriv φ (1 / 2) < deriv φ ξ :=
      hdφ_mono ⟨le_rfl, by norm_num⟩ ⟨hξ.1.le, hξ.2.le⟩ hξ.1
    have hslope : φ 1 - φ (1 / 2) = deriv φ ξ / 2 := by
      have h1 := hmvt
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, eq_div_iff (by norm_num)] at h1
      linarith
    dsimp only [φ] at hi3 hslope
    linarith

/-- **Errata Counterexample to the Printed Lower Bound for `(F̃ - g̃)(-1, 1 / 2)`**:
in Appendix D.3, substituting `b₁ ≥ b₁^l` into `(F̃ - g̃)(-1, 1 / 2) =
F̃(-1, 1 / 2) - F̃(-1, 1) + b₁ / 4` omits the factor `1 / 4` and prints `3(2 - 4ε)a / (2π²)` in
place of `3(2 - 4ε)a / (8π²)`; at `a = 21`, the printed lower bound strictly exceeds the true
value `tildeFA2 21 (-1, 1 / 2) - g4Large 21 (-1, 1 / 2)`. -/
theorem g4Large_neg_one_half_printed_bound_counterexample :
    tildeFA2 21 (-1, 1 / 2) - g4Large 21 (-1, 1 / 2) <
      Real.exp (-21 / 4 : ℝ) *
        (3 * Real.exp (-21 / 12 : ℝ) - 2 * (1 + epsLarge) ^ 3 +
          3 * (2 - 4 * epsLarge) * 21 / (2 * Real.pi ^ 2)) := by
  have ha0 : (0 : ℝ) < 21 := by norm_num
  have ha96 : (96 / 10 : ℝ) ≤ 21 := by norm_num
  have hdiff : tildeFA2 21 (-1, 1 / 2) - g4Large 21 (-1, 1 / 2) =
      tildeFA2 21 (-1, 1 / 2) - tildeFA2 21 (-1, 1) +
        deriv (fun s₂ ↦ tildeFA2 21 (-1, s₂)) 1 / 4 := by
    rw [g4Large_def]; dsimp only; ring
  have hf_half : tildeFA2 21 (-1, 1 / 2) < 3 * (1 + epsLarge) ^ 2 * Real.exp (-7 : ℝ) := by
    rw [tildeFA2_eq_potA2Large ha0, potA2Large_def, neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    have hp1 : f1Large 21 (-1) * f2Large 21 (1 / 2) <
        (2 * (1 + epsLarge) * Real.exp (-21 / 4)) * ((1 + epsLarge) * Real.exp (-21 / 12)) :=
      lt_trans (mul_lt_mul_of_pos_right (f1Large_neg_one_bounds ha96).2
          (f2Large_pos ha0 (by norm_num)))
        (mul_lt_mul_of_pos_left (f2Large_half_bounds ha96).2 (by rw [epsLarge_def]; positivity))
    have hp2 : f1Large 21 1 * f2Large 21 (-1 / 2) <
        (1 + epsLarge) * ((1 + epsLarge) * Real.exp (-21 / 3)) :=
      lt_trans (mul_lt_mul_of_pos_right (f1Large_one_bounds ha96).2
          (f2Large_pos ha0 (by norm_num)))
        (mul_lt_mul_of_pos_left (f2Large_neg_half_bounds ha96).2
          (by rw [epsLarge_def]; positivity))
    have hexp1 : Real.exp (-21 / 4 : ℝ) * Real.exp (-21 / 12 : ℝ) = Real.exp (-7 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [show (-21 / 3 : ℝ) = -7 by norm_num] at hp2
    calc f1Large 21 (-1) * f2Large 21 (1 / 2) + f1Large 21 1 * f2Large 21 (-1 / 2)
        < 2 * (1 + epsLarge) ^ 2 * (Real.exp (-21 / 4) * Real.exp (-21 / 12)) +
            (1 + epsLarge) ^ 2 * Real.exp (-7) := by linarith
      _ = 3 * (1 + epsLarge) ^ 2 * Real.exp (-7) := by rw [hexp1]; ring
  have hf_one : 2 * Real.exp (-21 / 4 : ℝ) < tildeFA2 21 (-1, 1) := by
    rw [tildeFA2_eq_potA2Large ha0, potA2Large_def, neg_neg]
    have hp1 : 2 * Real.exp (-21 / 4 : ℝ) < f1Large 21 (-1) * f2Large 21 1 :=
      lt_of_le_of_lt (le_of_eq (mul_one _).symm)
        (lt_trans (mul_lt_mul_of_pos_right (f1Large_neg_one_bounds ha96).1 zero_lt_one)
          (mul_lt_mul_of_pos_left (f2Large_one_bounds ha96).1
            (lt_trans (by positivity) (f1Large_neg_one_bounds ha96).1)))
    have hp2 : 0 < f1Large 21 1 * f2Large 21 (-1) :=
      mul_pos (f1Large_pos ha0 (by norm_num)) (f2Large_pos ha0 le_rfl)
    linarith
  have hb1_ub := (b1FourLarge_bounds (le_rfl : (21 : ℝ) ≤ 21)).2.2
  rw [b1FourLargeUpper_def] at hb1_ub
  obtain ⟨-, -, hpi2_lo, hpi2_hi⟩ := pi_rat_enclosure
  have hexp74_lt1 : Real.exp (-21 / 12 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp74_pos : 0 < Real.exp (-21 / 12 : ℝ) := Real.exp_pos _
  have hexp7_eq : Real.exp (-7 : ℝ) = Real.exp (-21 / 4 : ℝ) * Real.exp (-21 / 12 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hdiv_ub : 3 * (1 + epsLarge) * 21 / (4 * Real.pi ^ 2) <
      3 * (1 + epsLarge) * 21 / (4 * (9869 / 1000 : ℝ)) :=
    div_lt_div_of_pos_left (by rw [epsLarge_def]; positivity) (by positivity) (by linarith)
  have hdiv_lb : 3 * (2 - 4 * epsLarge) * 21 / (2 * (9870 / 1000 : ℝ)) <
      3 * (2 - 4 * epsLarge) * 21 / (2 * Real.pi ^ 2) :=
    div_lt_div_of_pos_left (by rw [epsLarge_def]; positivity) (by positivity) (by linarith)
  have hbr_lt : 3 * (1 + epsLarge) ^ 2 * Real.exp (-21 / 12 : ℝ) - 2 +
        3 * (1 + epsLarge) * 21 / (4 * Real.pi ^ 2) <
      3 * Real.exp (-21 / 12 : ℝ) - 2 * (1 + epsLarge) ^ 3 +
        3 * (2 - 4 * epsLarge) * 21 / (2 * Real.pi ^ 2) := by
    rw [epsLarge_def] at hdiv_ub hdiv_lb ⊢
    linarith
  rw [hdiff]
  have hlhs_ub : tildeFA2 21 (-1, 1 / 2) - tildeFA2 21 (-1, 1) +
        deriv (fun s₂ ↦ tildeFA2 21 (-1, s₂)) 1 / 4 <
      Real.exp (-21 / 4 : ℝ) * (3 * (1 + epsLarge) ^ 2 * Real.exp (-21 / 12 : ℝ) - 2 +
        3 * (1 + epsLarge) * 21 / (4 * Real.pi ^ 2)) := by
    rw [hexp7_eq] at hf_half
    have hb4 : deriv (fun s₂ ↦ tildeFA2 21 (-1, s₂)) 1 / 4 <
        Real.exp (-21 / 4 : ℝ) * (3 * (1 + epsLarge) * 21 / (4 * Real.pi ^ 2)) := by
      have : 3 * (1 + epsLarge) * 21 * Real.exp (-21 / 4 : ℝ) / Real.pi ^ 2 / 4 =
          Real.exp (-21 / 4 : ℝ) * (3 * (1 + epsLarge) * 21 / (4 * Real.pi ^ 2)) := by ring
      linarith
    linarith
  exact lt_trans hlhs_ub (mul_lt_mul_of_pos_left hbr_lt (Real.exp_pos _))

/-- Sharp repaired midpoint inequality `g4Large a (-1, 1 / 2) < tildeFA2 a (-1, 1 / 2)` for all
`21 ≤ a` (with the corrected coefficient `3(2 - 4ε)a / (8π²)`). -/
theorem g4Large_neg_one_half_lt_tildeFA2 {a : ℝ} (ha : 21 ≤ a) :
    g4Large a (-1, 1 / 2) < tildeFA2 a (-1, 1 / 2) := by
  have ha0 : 0 < a := by linarith
  have ha96 : 96 / 10 ≤ a := by linarith
  have hf_half : 3 * Real.exp (-a / 3) < tildeFA2 a (-1, 1 / 2) := by
    rw [tildeFA2_eq_potA2Large ha0, potA2Large_def, neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    have hp1 : 2 * Real.exp (-a / 4) * Real.exp (-a / 12) < f1Large a (-1) * f2Large a (1 / 2) :=
      lt_trans (mul_lt_mul_of_pos_right (f1Large_neg_one_bounds ha96).1 (Real.exp_pos _))
        (mul_lt_mul_of_pos_left (f2Large_half_bounds ha96).1
          (lt_trans (by positivity) (f1Large_neg_one_bounds ha96).1))
    have hp2 : Real.exp (-a / 3) < f1Large a 1 * f2Large a (-1 / 2) :=
      lt_of_le_of_lt (le_of_eq (one_mul _).symm)
        (lt_trans (mul_lt_mul_of_pos_right (f1Large_one_bounds ha96).1 (Real.exp_pos _))
          (mul_lt_mul_of_pos_left (f2Large_neg_half_bounds ha96).1
            (lt_trans zero_lt_one (f1Large_one_bounds ha96).1)))
    have hexp : Real.exp (-a / 4) * Real.exp (-a / 12) = Real.exp (-a / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hexp] at hp1
    linarith
  have hf_one : tildeFA2 a (-1, 1) < 2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) := by
    rw [tildeFA2_eq_potA2Large ha0, potA2Large_def, neg_neg]
    have hp1 : f1Large a (-1) * f2Large a 1 <
        (2 * (1 + epsLarge) * Real.exp (-a / 4)) * (1 + epsLarge) :=
      lt_trans (mul_lt_mul_of_pos_right (f1Large_neg_one_bounds ha96).2
          (f2Large_pos ha0 (by norm_num)))
        (mul_lt_mul_of_pos_left (f2Large_one_bounds ha96).2 (by rw [epsLarge_def]; positivity))
    have hp2 : f1Large a 1 * f2Large a (-1) <
        (1 + epsLarge) * (2 * (1 + epsLarge) * (Real.exp (-a / 4) * Real.exp (-a / 2))) := by
      rw [show Real.exp (-a / 4) * Real.exp (-a / 2) = Real.exp (-3 * a / 4) by
        rw [← Real.exp_add]; congr 1; ring]
      exact lt_trans (mul_lt_mul_of_pos_right (f1Large_one_bounds ha96).2 (f2Large_pos ha0 le_rfl))
        (mul_lt_mul_of_pos_left (f2Large_neg_one_bounds ha96).2
          (by rw [epsLarge_def]; positivity))
    have hexp_eps : Real.exp (-a / 2) < epsLarge :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_21_div_2_lt_eps
    calc f1Large a (-1) * f2Large a 1 + f1Large a 1 * f2Large a (-1)
        < 2 * (1 + epsLarge) ^ 2 * Real.exp (-a / 4) * (1 + Real.exp (-a / 2)) := by linarith
      _ < 2 * (1 + epsLarge) ^ 2 * Real.exp (-a / 4) * (1 + epsLarge) :=
          mul_lt_mul_of_pos_left (by linarith) (by rw [epsLarge_def]; positivity)
      _ = 2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) := by ring
  have hb1_lb := (b1FourLarge_bounds ha).2.1
  rw [b1FourLargeLower_def] at hb1_lb
  set φ : ℝ → ℝ := fun s ↦ 3 * Real.exp (-(1 / 12 : ℝ) * s) +
    (-2 * (1 + epsLarge) ^ 3 + (3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) * s)
  have hφ_conv : ConvexOn ℝ (Ici 21) φ := by
    have hc1 : ConvexOn ℝ (Ici 21) (fun s : ℝ ↦ 3 * Real.exp (-(1 / 12 : ℝ) * s)) :=
      convexOn_Ici_const_mul_exp (by norm_num) (-(1 / 12 : ℝ)) 21
    have hc2 : ConvexOn ℝ (Ici 21)
        (fun s : ℝ ↦ -2 * (1 + epsLarge) ^ 3 +
          (3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) * s) :=
      ⟨convex_Ici 21, fun x _ y _ α β _ _ hαβ ↦ by
        simp only [smul_eq_mul]
        exact le_of_eq (by linear_combination 2 * (1 + epsLarge) ^ 3 * hαβ)⟩
    exact hc1.add hc2
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_neg_seven_fourths_enclosure
  obtain ⟨-, -, -, hpi2_hi⟩ := pi_rat_enclosure
  have hslope_lo : (3 / 40 : ℝ) < 3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2) := by
    rw [epsLarge_def]
    have hlt : 3 * (2 - 4 * (1 / 1000 : ℝ)) / (8 * (9870 / 1000 : ℝ)) <
        3 * (2 - 4 * (1 / 1000 : ℝ)) / (8 * Real.pi ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    exact lt_trans (by norm_num) hlt
  have hφ21_nn : 0 ≤ φ 21 := by
    dsimp only [φ]
    rw [show -(1 / 12 : ℝ) * 21 = -(7 / 4 : ℝ) by norm_num]
    have heps : (1 + epsLarge) ^ 3 ≤ (10031 / 10000 : ℝ) := by
      rw [epsLarge_def]; norm_num
    linarith [hslope_lo, hexp_lo, heps]
  have hdφ21 : HasDerivAt φ
      (-(1 / 4 : ℝ) * Real.exp (-(7 / 4 : ℝ)) +
        3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) 21 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 3 * Real.exp (-(1 / 12 : ℝ) * s))
        (-(1 / 4 : ℝ) * Real.exp (-(7 / 4 : ℝ))) 21 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 12 : ℝ) * s) (-(1 / 12 : ℝ)) 21 :=
        ((hasDerivAt_id (21 : ℝ)).const_mul (-(1 / 12 : ℝ))).congr_deriv (by ring)
      exact (hlin.exp.const_mul 3).congr_deriv
        (by rw [show -(1 / 12 : ℝ) * 21 = -(7 / 4 : ℝ) by norm_num]; ring)
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ -2 * (1 + epsLarge) ^ 3 +
          (3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) * s)
        (3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) 21 :=
      ((hasDerivAt_const (21 : ℝ) (-2 * (1 + epsLarge) ^ 3)).add
        ((hasDerivAt_id (21 : ℝ)).const_mul _)).congr_deriv (by ring)
    exact hd1.add hd2
  have hφ_a_nn : 0 ≤ φ a :=
    nonneg_of_convexOn_Ici_hasDerivAt hφ_conv hdφ21 hφ21_nn (by linarith [hslope_lo, hexp_hi]) ha
  have hexp_split : 3 * Real.exp (-a / 3) =
      Real.exp (-a / 4) * (3 * Real.exp (-(1 / 12 : ℝ) * a)) := by
    rw [show Real.exp (-a / 4) * (3 * Real.exp (-(1 / 12 : ℝ) * a)) =
      3 * (Real.exp (-a / 4) * Real.exp (-(1 / 12 : ℝ) * a)) by ring, ← Real.exp_add]
    congr 2; ring
  have hgt : Real.exp (-a / 4) * φ a < tildeFA2 a (-1, 1 / 2) - g4Large a (-1, 1 / 2) := by
    have hdiff : tildeFA2 a (-1, 1 / 2) - g4Large a (-1, 1 / 2) =
        tildeFA2 a (-1, 1 / 2) - tildeFA2 a (-1, 1) +
          deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 / 4 := by
      rw [g4Large_def]; dsimp only; ring
    have hb4 : Real.exp (-a / 4) * ((3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) * a) <
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 / 4 := by
      have hid : 3 * (2 - 4 * epsLarge) * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2) / 4 =
          Real.exp (-a / 4) * ((3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) * a) := by ring
      linarith
    rw [hdiff]; rw [hexp_split] at hf_half
    have hmul : Real.exp (-a / 4) * φ a =
        Real.exp (-a / 4) * (3 * Real.exp (-(1 / 12 : ℝ) * a)) -
          2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) +
          Real.exp (-a / 4) * ((3 * (2 - 4 * epsLarge) / (8 * Real.pi ^ 2)) * a) := by
      dsimp only [φ]; ring
    linarith
  have hnn : 0 ≤ Real.exp (-a / 4) * φ a := mul_nonneg (Real.exp_pos _).le hφ_a_nn
  linarith

/-- **Lemma `four_pt_boundary_sections`**: for `21 ≤ a` and every
`p ∈ ({-1} × [1 / 2, 1]) ∪ ([-1, 1] × {1})`, `g4Large a p ≤ tildeFA2 a p` with equality if and
only if `p = (-1, 1)`. -/
theorem four_pt_boundary_sections {a : ℝ} (ha : 21 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ {q : ℝ × ℝ | q.1 = -1 ∧ q.2 ∈ Set.Icc (1 / 2) 1} ∪
      {q : ℝ × ℝ | q.1 ∈ Set.Icc (-1) 1 ∧ q.2 = 1}) :
    g4Large a p ≤ tildeFA2 a p ∧ (g4Large a p = tildeFA2 a p ↔ p = (-1, 1)) := by
  have ha0 : 0 < a := by linarith
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · have hderiv1 : deriv (fun s₂ ↦ tildeFA2 a (-1, s₂) - g4Large a (-1, s₂)) 1 ≤ 0 := by
      have hdF : DifferentiableAt ℝ (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 :=
        ((contDiff_tildeFA2 ha0).comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) 1
      have hsub := (hdF.hasDerivAt.sub (hasDerivAt_g4Large_snd a (-1) 1)).deriv
      change deriv (fun s₂ ↦ tildeFA2 a (-1, s₂) - g4Large a (-1, s₂)) 1 = _ at hsub
      rw [hsub]; linarith
    obtain ⟨hv_le, hv_eq⟩ := vertbdry ha0 (g4Large_def a) (g4Large_neg_one_half_lt_tildeFA2 ha)
      hderiv1 hp2
    have hp_eta : p = (-1, p.2) := Prod.ext hp1 rfl
    rw [hp_eta]
    exact ⟨hv_le, ⟨fun heq ↦ Prod.ext rfl (hv_eq.mp heq),
      fun heq ↦ by rw [(Prod.mk.inj heq).2, g4Large_neg_one_one]⟩⟩
  · let h : ℝ → ℝ := fun s₁ ↦ tildeFA2 a (s₁, 1) - g4Large a (s₁, 1)
    have hh_cd : ContDiff ℝ ⊤ h := by
      have h1 : ContDiff ℝ ⊤ (fun s₁ ↦ tildeFA2 a (s₁, 1)) :=
        (contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)
      have h2 : ContDiff ℝ ⊤ (fun s₁ ↦ g4Large a (s₁, 1)) := by
        simp only [g4Large_def]; fun_prop
      exact h1.sub h2
    have hh_diff : Differentiable ℝ h := hh_cd.differentiable (by simp)
    have hdh_diff : Differentiable ℝ (deriv h) :=
      ((hh_cd.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable
        (by simp)
    have hdh_eq : ∀ s₁, deriv h s₁ =
        deriv (fun u₁ ↦ tildeFA2 a (u₁, 1)) s₁ - deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 :=
      fun s₁ ↦ by simpa only [mul_one] using deriv_tildeFA2_sub_g4Large_fst ha0 s₁ 1
    have hdh_mono : StrictMonoOn (deriv h) (Icc (-1) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hdh_diff.continuous.continuousOn fun s₁ hs₁ ↦ by
        have hd2 : deriv (deriv h) s₁ = iteratedDeriv 2 (fun u₁ ↦ tildeFA2 a (u₁, 1)) s₁ := by
          rw [funext hdh_eq, deriv_sub_const, iteratedDeriv_succ, iteratedDeriv_one]
        rw [hd2]
        simpa only [iteratedDeriv_zero] using
          evenpartials ha0 (l₁ := 2) (l₂ := 0) (by decide) (interior_subset hs₁)
            ⟨by norm_num, le_rfl⟩
    have hdh_neg1 : 0 < deriv h (-1) := by
      rw [hdh_eq (-1)]
      exact sub_pos.mpr (deriv_tildeFA2_snd_lt_fst_neg_one_one_of_ge_twentyOne ha)
    have hh_mono : StrictMonoOn h (Icc (-1) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hh_diff.continuous.continuousOn fun s₁ hs₁ ↦ by
        rw [interior_Icc] at hs₁
        have hm := hdh_mono ⟨le_rfl, by norm_num⟩ ⟨hs₁.1.le, hs₁.2.le⟩ hs₁.1
        linarith
    have hh_neg1 : h (-1) = 0 := by dsimp only [h]; rw [g4Large_neg_one_one, sub_self]
    have hp_eta : p = (p.1, 1) := Prod.ext rfl hp2
    rw [hp_eta]
    have hle : g4Large a (p.1, 1) ≤ tildeFA2 a (p.1, 1) := by
      have hnn : 0 ≤ h p.1 := by
        rw [← hh_neg1]; exact hh_mono.monotoneOn ⟨le_rfl, by norm_num⟩ hp1 hp1.1
      dsimp only [h] at hnn; linarith
    refine ⟨hle, ⟨fun heq ↦ ?_, fun heq ↦ by rw [(Prod.mk.inj heq).1, g4Large_neg_one_one]⟩⟩
    have hp1_eq : p.1 = -1 := by
      by_contra hne
      have hlt := hh_mono ⟨le_rfl, by norm_num⟩ hp1 (lt_of_le_of_ne hp1.1 (Ne.symm hne))
      dsimp only [h] at hlt; linarith
    exact Prod.ext hp1_eq rfl

/-! ### 2. Lemma `four_pt_linearization` on `[-1, cos(2π√3 / 4)] × [1 / 2, 1]` -/

private lemma cos_two_pi_sqrt3_div_4_enclosure :
    -1 < Real.cos (2 * Real.pi * Real.sqrt 3 / 4) ∧
      Real.cos (2 * Real.pi * Real.sqrt 3 / 4) < 0 := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_rat_enclosure
  have hang_gt : Real.pi / 2 < 2 * Real.pi * Real.sqrt 3 / 4 := by
    have h := mul_lt_mul_of_pos_left (by linarith : (1 : ℝ) < Real.sqrt 3) Real.pi_pos
    linarith
  have hang_lt : 2 * Real.pi * Real.sqrt 3 / 4 < Real.pi := by
    have h := mul_lt_mul_of_pos_left (by linarith : Real.sqrt 3 < 2) Real.pi_pos
    linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by positivity, hang_lt.le⟩ ⟨by positivity, le_rfl⟩ hang_lt
  · rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, hang_lt.le⟩ hang_gt

private lemma four_pt_subrect_step {d' d : ℝ} (hd'_half : 1 / 2 ≤ d') (hdd : d' ≤ d)
    (hd1 : d ≤ 1)
    (has4 :
      let c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
      let R' := {p ∈ rectBdry (-1) c' d' d | p.1 = -1 ∨ p.2 = d}
      ∀ p ∈ rectBdry (-1) c' d' d \ R',
        ConvexOn ℝ (Ici 21) (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) d p)) ∧
          0 ≤ tildeFT4 21 p - g4Star 21 (-1) d p ∧
          ∃ d₀ ≥ 0,
            HasDerivAt (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) d p)) d₀ 21)
    (hR'_le : ∀ b ≥ 21,
      ∀ p ∈ {q ∈ rectBdry (-1) (Real.cos (2 * Real.pi * Real.sqrt 3 / 4)) d' d |
        q.1 = -1 ∨ q.2 = d}, g4Large b p ≤ tildeFA2 b p) :
    let c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
    (∀ b ≥ 21, ∀ p ∈ rectSet (-1) c' d' d, g4Large b p ≤ tildeFA2 b p) ∧
      ∀ b ≥ 21, ∀ p ∈ rectSet (-1) c' d' d, g4Large b p = tildeFA2 b p →
        p ∈ {q ∈ rectBdry (-1) c' d' d | q.1 = -1 ∨ q.2 = d} := by
  dsimp only at has4 ⊢
  set c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
  obtain ⟨hc'_gt, hc'_lt0⟩ := cos_two_pi_sqrt3_div_4_enclosure
  have hrect_sub : ∀ {q : ℝ × ℝ}, q ∈ rectSet (-1) c' d' d → q ∈ rectSet (-1) 1 (-1) 1 :=
    fun ⟨hq1, hq2⟩ ↦ ⟨⟨hq1.1, by linarith [hq1.2]⟩, ⟨by linarith [hq2.1], le_trans hq2.2 hd1⟩⟩
  have hll := linearizationlemma (c := -1) (c' := c') (d' := d') (d := d) (a' := 21) (m₁ := 4)
    hc'_gt.le hdd (g := g4Large) (g_cd := fun b ↦ g4Linearized b (-1) d)
    (g_cd_star := fun b ↦ g4Star b (-1) d) (FT := tildeFT4) (F := tildeFA2)
    (R' := {q ∈ rectBdry (-1) c' d' d | q.1 = -1 ∨ q.2 = d}) Subset.rfl
    (fun b hb q hq ↦ g4Large_le_g4Linearized_and_g4Star hc'_lt0.le (by linarith) hdd hd1 hb hq)
    (fun b hb q hq ↦ (tildeFT4_lt_tildeFA2 (by linarith) (hrect_sub hq)).le)
    (fun b hb ↦ by
      have hb0 : 0 < b := by linarith
      have hcF : ContDiff ℝ ⊤ (tildeFA2 b) := contDiff_tildeFA2 hb0
      have hcg : ContDiff ℝ ⊤ (fun q ↦ g4Linearized b (-1) d q) := by
        simp only [g4Linearized_def, g4Large_def]; fun_prop
      exact (hcF.sub hcg).of_le (by simp))
    (fun b hb q hq ↦ hessianDet_tildeFA2_sub_g4Linearized_neg hb (-1) d
      ⟨hq.1.1.le, le_trans hq.1.2.le hc'_lt0.le⟩ (lt_trans hq.1.2 hc'_lt0)
      ⟨le_trans hd'_half hq.2.1.le, le_trans hq.2.2.le hd1⟩)
    has4 hR'_le
  exact ⟨hll.1, fun b hb p hp heq ↦
    hll.2.2 b hb (fun q hq ↦ tildeFT4_lt_tildeFA2 (by linarith) (hrect_sub hq.1.1)) p hp heq⟩

/-- **Lemma `four_pt_linearization`**: for `21 ≤ a` and every
`p ∈ [-1, cos(2π√3 / 4)] × [1 / 2, 1]`, `g4Large a p ≤ tildeFA2 a p` with equality if and only if
`p = (-1, 1)`. -/
theorem four_pt_linearization {a : ℝ} (ha : 21 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet (-1) (Real.cos (2 * Real.pi * Real.sqrt 3 / 4)) (1 / 2) 1) :
    g4Large a p ≤ tildeFA2 a p ∧ (g4Large a p = tildeFA2 a p ↔ p = (-1, 1)) := by
  set c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
  have hR1 := four_pt_subrect_step (d' := 7 / 10) (d := 1) (by norm_num) (by norm_num) le_rfl
    four_pt_partialaCond_R1 fun b hb q ⟨hq_bd, hq_or⟩ ↦ by
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      have hc'_lt0 := cos_two_pi_sqrt3_div_4_enclosure.2
      rcases hq_or with h1 | h2
      · exact (four_pt_boundary_sections hb (Or.inl ⟨h1, ⟨by linarith [hq2.1], hq2.2⟩⟩)).1
      · exact (four_pt_boundary_sections hb (Or.inr ⟨⟨hq1.1, by linarith [hq1.2]⟩, h2⟩)).1
  have hR1_full : ∀ b ≥ 21, ∀ q ∈ rectSet (-1) c' (7 / 10) 1,
      g4Large b q ≤ tildeFA2 b q ∧ (g4Large b q = tildeFA2 b q ↔ q = (-1, 1)) :=
    fun b hb q hq ↦ ⟨hR1.1 b hb q hq, ⟨fun heq ↦ by
      obtain ⟨hq_bd, hq_or⟩ := hR1.2 b hb q hq heq
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      have hc'_lt0 := cos_two_pi_sqrt3_div_4_enclosure.2
      rcases hq_or with h1 | h2
      · exact (four_pt_boundary_sections hb (Or.inl ⟨h1, ⟨by linarith [hq2.1], hq2.2⟩⟩)).2.mp heq
      · exact (four_pt_boundary_sections hb (Or.inr ⟨⟨hq1.1, by linarith [hq1.2]⟩, h2⟩)).2.mp heq,
      fun hq_eq ↦ by rw [hq_eq, g4Large_neg_one_one]⟩⟩
  have hR2 := four_pt_subrect_step (d' := 3 / 5) (d := 7 / 10) (by norm_num) (by norm_num)
    (by norm_num) four_pt_partialaCond_R2 fun b hb q ⟨hq_bd, hq_or⟩ ↦ by
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      rcases hq_or with h1 | h2
      · exact (four_pt_boundary_sections hb
          (Or.inl ⟨h1, ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩)).1
      · exact (hR1_full b hb q ⟨hq1, ⟨h2.symm.le, by linarith [h2]⟩⟩).1
  have hR2_strict : ∀ b ≥ 21, ∀ q ∈ rectSet (-1) c' (3 / 5) (7 / 10),
      g4Large b q < tildeFA2 b q := fun b hb q hq ↦
    lt_of_le_of_ne (hR2.1 b hb q hq) fun heq ↦ by
      obtain ⟨hq_bd, hq_or⟩ := hR2.2 b hb q hq heq
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      rcases hq_or with h1 | h2
      · have hq_eq := (four_pt_boundary_sections hb
          (Or.inl ⟨h1, ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩)).2.mp heq
        have : q.2 = 1 := (Prod.mk.inj hq_eq).2; linarith [hq2.2]
      · have hq_eq := (hR1_full b hb q ⟨hq1, ⟨h2.symm.le, by linarith [h2]⟩⟩).2.mp heq
        have : q.2 = 1 := (Prod.mk.inj hq_eq).2; linarith [h2]
  have hR3 := four_pt_subrect_step (d' := 1 / 2) (d := 3 / 5) le_rfl (by norm_num) (by norm_num)
    four_pt_partialaCond_R3 fun b hb q ⟨hq_bd, hq_or⟩ ↦ by
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      rcases hq_or with h1 | h2
      · exact (four_pt_boundary_sections hb
          (Or.inl ⟨h1, ⟨hq2.1, by linarith [hq2.2]⟩⟩)).1
      · exact (hR2_strict b hb q ⟨hq1, ⟨h2.symm.le, by linarith [h2]⟩⟩).le
  have hR3_strict : ∀ b ≥ 21, ∀ q ∈ rectSet (-1) c' (1 / 2) (3 / 5),
      g4Large b q < tildeFA2 b q := fun b hb q hq ↦
    lt_of_le_of_ne (hR3.1 b hb q hq) fun heq ↦ by
      obtain ⟨hq_bd, hq_or⟩ := hR3.2 b hb q hq heq
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      rcases hq_or with h1 | h2
      · have hq_eq := (four_pt_boundary_sections hb
          (Or.inl ⟨h1, ⟨hq2.1, by linarith [hq2.2]⟩⟩)).2.mp heq
        have : q.2 = 1 := (Prod.mk.inj hq_eq).2; linarith [hq2.2]
      · exact (hR2_strict b hb q ⟨hq1, ⟨h2.symm.le, by linarith [h2]⟩⟩).ne heq
  obtain ⟨hp1, hp2⟩ := mem_rectSet_iff.mp hp
  by_cases hp7 : 7 / 10 ≤ p.2
  · exact hR1_full a ha p ⟨hp1, ⟨hp7, hp2.2⟩⟩
  · by_cases hp6 : 3 / 5 ≤ p.2
    · have hlt := hR2_strict a ha p ⟨hp1, ⟨hp6, le_of_not_ge hp7⟩⟩
      exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun hp_eq ↦ by
        have : p.2 = 1 := (Prod.mk.inj hp_eq).2; linarith⟩⟩
    · have hlt := hR3_strict a ha p ⟨hp1, ⟨hp2.1, le_of_not_ge hp6⟩⟩
      exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun hp_eq ↦ by
        have : p.2 = 1 := (Prod.mk.inj hp_eq).2; linarith⟩⟩

/-! ### 3. Lemma `large_a_four_pt_t1_growth` and Full Four-Point `A₂`-Universal Optimality -/

private lemma cos_quartic_upper {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
  have hm : ∀ {f f' : ℝ → ℝ}, f 0 = 0 → (∀ s, HasDerivAt f (f' s) s) →
      (∀ s ≥ 0, 0 ≤ f' s) → ∀ t ≥ 0, 0 ≤ f t := fun h0 hdf hnn t ht ↦ by
    have hmo := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hdf s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdf s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hdf s).deriv]; exact hnn s (interior_subset hs)
    have hle := hmo le_rfl ht ht; rwa [h0] at hle
  have h0 : ∀ t ≥ 0, 0 ≤ t - Real.sin t := hm (by simp)
    (fun s ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
    fun s _ ↦ by linarith [Real.cos_le_one s]
  have h1 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := hm (by norm_num)
    (fun s ↦ ((Real.hasDerivAt_cos s).sub
      ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv
      (by ring)) h0
  have h2 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := hm (by norm_num)
    (fun s ↦ ((Real.hasDerivAt_sin s).sub
      ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring)) h1
  have h3 : ∀ t ≥ 0, 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := hm (by norm_num)
    (fun s ↦ ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).congr_deriv
      (by ring)) h2
  linarith [h3 θ hθ]

private lemma four_pt_t1_growth_anchor {a : ℝ} (ha : 21 ≤ a) :
    let t₁' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
    let t₂' := Real.cos (2 * Real.pi * Real.sqrt 3 / 12)
    0 < deriv (fun s₁ ↦ tildeFA2 a (s₁, t₂') - g4Large a (s₁, t₂')) t₁' ∧
      0 < deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂) - g4Large a (s₁, s₂)) t₁') t₂' := by
  dsimp only
  have ha0 : 0 < a := by linarith only [ha]
  have ha96 : 96 / 10 ≤ a := by linarith only [ha]
  have h3a96 : 96 / 10 ≤ 3 * a := by linarith only [ha]
  obtain ⟨hpi_lo, hpi_hi, -, -⟩ := pi_rat_enclosure
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_rat_enclosure
  obtain ⟨ht₁'_gt, ht₁'_lt0⟩ := cos_two_pi_sqrt3_div_4_enclosure
  set xP := Real.sqrt 3 / 4
  set uP := Real.sqrt 3 / 12
  have hxP_rew : 2 * Real.pi * Real.sqrt 3 / 4 = 2 * Real.pi * xP := by dsimp [xP]; ring
  have huP_rew : 2 * Real.pi * Real.sqrt 3 / 12 = 2 * Real.pi * uP := by dsimp [uP]; ring
  rw [hxP_rew] at ht₁'_gt ht₁'_lt0 ⊢
  rw [huP_rew]
  set t₁' := Real.cos (2 * Real.pi * xP)
  set t₂' := Real.cos (2 * Real.pi * uP)
  have hxP_sq : xP ^ 2 = 3 / 16 := by
    dsimp [xP]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have huP_sq : uP ^ 2 = 1 / 48 := by
    dsimp [uP]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ht₁'_oo : t₁' ∈ Ioo (-1 : ℝ) 1 := ⟨ht₁'_gt, by linarith only [ht₁'_lt0]⟩
  have hnt₁'_mem : -t₁' ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith only [ht₁'_lt0], by linarith only [ht₁'_gt]⟩
  have hang_uP_lt : 2 * Real.pi * uP < Real.pi / 3 := by
    dsimp [uP]
    have h := mul_lt_mul_of_pos_left (by linarith only [hs3_hi] : Real.sqrt 3 < 2) Real.pi_pos
    linarith only [h]
  have ht₂'_gt_half : 1 / 2 < t₂' := by
    dsimp [t₂']; rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith only [hang_uP_lt, Real.pi_pos]⟩
      ⟨by positivity, by linarith only [Real.pi_pos]⟩ hang_uP_lt
  have ht₂'_lt1 : t₂' < 1 := by
    dsimp [t₂']; rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith only [hang_uP_lt, Real.pi_pos]⟩
      (by dsimp [uP]; positivity)
  have ht₂'_oo : t₂' ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [ht₂'_gt_half], ht₂'_lt1⟩
  have hnt₂'_mem : -t₂' ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith only [ht₂'_lt1], by linarith only [ht₂'_gt_half]⟩
  have hx_eq : Real.arccos t₁' / (2 * Real.pi) = xP := by
    dsimp [t₁', xP]
    have hle : 2 * Real.pi * (Real.sqrt 3 / 4) ≤ Real.pi := by
      have h := mul_le_mul_of_nonneg_left (by linarith only [hs3_hi] : Real.sqrt 3 / 4 ≤ 1 / 2)
        (by positivity : 0 ≤ 2 * Real.pi)
      linarith only [h]
    rw [Real.arccos_cos (by positivity) hle]; field_simp [Real.pi_ne_zero]
  have hnx_eq : Real.arccos (-t₁') / (2 * Real.pi) = 1 / 2 - xP := by
    rw [Real.arccos_neg, ← hx_eq]; field_simp [Real.pi_ne_zero]
  have hu_eq : Real.arccos t₂' / (2 * Real.pi) = uP := by
    dsimp [t₂']
    rw [Real.arccos_cos (by positivity) (by linarith only [hang_uP_lt, Real.pi_pos])]
    field_simp [Real.pi_ne_zero]
  have hnu_eq : Real.arccos (-t₂') / (2 * Real.pi) = 1 / 2 - uP := by
    rw [Real.arccos_neg, ← hu_eq]; field_simp [Real.pi_ne_zero]
  have hsin_xP_pos : 0 < Real.sin (2 * Real.pi * xP) := by
    rw [← hx_eq, mul_div_cancel₀ _ (by positivity), Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith only [ht₁'_oo.1, ht₁'_oo.2])
  have hsin_xP_ub : Real.sin (2 * Real.pi * xP) ≤ 43 / 100 := by
    have hsub : 2 * Real.pi * xP = Real.pi - Real.pi * (1 - Real.sqrt 3 / 2) := by
      dsimp [xP]; ring
    rw [hsub, Real.sin_pi_sub]
    have h1 := Real.sin_le
      (by nlinarith only [Real.pi_pos, hs3_hi] : 0 ≤ Real.pi * (1 - Real.sqrt 3 / 2))
    have hm1 : Real.pi * (1 - Real.sqrt 3 / 2) ≤ (31416 / 10000 : ℝ) * (1 - 173205 / 200000) :=
      mul_le_mul hpi_hi.le (by linarith only [hs3_lo]) (by linarith only [hs3_hi]) (by positivity)
    linarith only [h1, hm1]
  have hsin_uP_pos : 0 < Real.sin (2 * Real.pi * uP) := by
    rw [← hu_eq, mul_div_cancel₀ _ (by positivity), Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith only [ht₂'_oo.1, ht₂'_oo.2])
  have ht₂'_ub : t₂' < 62 / 100 := by
    set β_lo : ℝ := (31415 / 10000 : ℝ) * (173205 / 100000 : ℝ) / 6
    have hβ_le : β_lo ≤ 2 * Real.pi * uP := by
      dsimp [β_lo, uP]; nlinarith only [hpi_lo, hs3_lo]
    have hc1 := Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [β_lo]; positivity)
      (by linarith only [hang_uP_lt, Real.pi_pos]) hβ_le
    have hc2 := cos_quartic_upper (θ := β_lo) (by dsimp [β_lo]; positivity)
    exact lt_of_le_of_lt (le_trans hc1 hc2) (by dsimp [β_lo]; norm_num)
  have hexp_27_10 : Real.exp (-a * (1 - Real.sqrt 3 / 2)) < 1 / 10 := by
    have hexp_le : Real.exp (-a * (1 - Real.sqrt 3 / 2)) ≤ Real.exp (-(27 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [ha, hs3_hi])
    have h10 : (10 : ℝ) < Real.exp (27 / 10) := by
      have h := Real.sum_le_exp_of_nonneg (x := (27 / 10 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith only [h]
    exact lt_of_le_of_lt hexp_le
      (by rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]; exact h10)
  have hnum_xP : (37 / 100 : ℝ) < xP - (1 - xP) * Real.exp (-a * (1 - 2 * xP)) := by
    rw [show 1 - 2 * xP = 1 - Real.sqrt 3 / 2 by dsimp [xP]; ring]
    have hmul : (1 - xP) * Real.exp (-a * (1 - Real.sqrt 3 / 2)) < (1 - xP) * (1 / 10) :=
      mul_lt_mul_of_pos_left hexp_27_10 (by dsimp [xP]; linarith only [hs3_hi])
    dsimp only [xP] at hmul ⊢; linarith only [hs3_lo, hs3_hi, hmul]
  have hdf1_t₁' : (37 / 43 : ℝ) * a * Real.exp (-a * xP ^ 2) / Real.pi ≤
      deriv (f1Large a) t₁' := by
    have hbd := (basicderivs ha96 ht₁'_oo).1
    rw [hx_eq] at hbd
    refine le_trans ?_ hbd
    rw [div_le_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos hsin_xP_pos)]
    have h1 : (37 / 43 : ℝ) * Real.sin (2 * Real.pi * xP) ≤ 37 / 100 := by
      linarith only [hsin_xP_ub]
    have h2 : (37 / 43 : ℝ) * a * Real.exp (-a * xP ^ 2) *
          (Real.pi * Real.sin (2 * Real.pi * xP)) ≤
        a * Real.exp (-a * xP ^ 2) * (37 / 100) * Real.pi := by
      calc (37 / 43 : ℝ) * a * Real.exp (-a * xP ^ 2) * (Real.pi * Real.sin (2 * Real.pi * xP))
          = (a * Real.exp (-a * xP ^ 2) * Real.pi) *
              ((37 / 43 : ℝ) * Real.sin (2 * Real.pi * xP)) := by ring
        _ ≤ (a * Real.exp (-a * xP ^ 2) * Real.pi) * (37 / 100) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = a * Real.exp (-a * xP ^ 2) * (37 / 100) * Real.pi := by ring
    exact le_trans h2
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum_xP.le (by positivity)) Real.pi_pos.le)
  have hf2_t₂' : Real.exp (-3 * a * uP ^ 2) < f2Large a t₂' := by
    have h := (basicvalues h3a96 ⟨ht₂'_oo.1.le, ht₂'_oo.2.le⟩).2.2.2.1
    rw [hu_eq, ← f2Large_eq_f1Large] at h
    rwa [show -(3 * a) * uP ^ 2 = -3 * a * uP ^ 2 by ring] at h
  have hdf1_nt₁' : deriv (f1Large a) (-t₁') ≤
      a * (1 / 2 - xP) * Real.exp (-a * (1 / 2 - xP) ^ 2) /
        (Real.pi * Real.sin (2 * Real.pi * xP)) := by
    have hnt₁'_oo : -t₁' ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith only [ht₁'_lt0], by linarith only [ht₁'_gt]⟩
    have h := (basicderivs ha96 hnt₁'_oo).2
    rw [hnx_eq, show 2 * Real.pi * (1 / 2 - xP) = Real.pi - 2 * Real.pi * xP by ring,
      Real.sin_pi_sub] at h
    exact h
  have hf2_nt₂' : f2Large a (-t₂') ≤
      2 * (1 + epsLarge) * Real.exp (-3 * a * (1 / 2 - uP) ^ 2) := by
    have hb := basicvalues h3a96 hnt₂'_mem
    dsimp only at hb; rw [hnu_eq, ← f2Large_eq_f1Large] at hb
    exact le_trans hb.2.1.le
      (by simpa [show -(3 * a) * (1 / 2 - uP) ^ 2 = -3 * a * (1 / 2 - uP) ^ 2 by ring]
        using hb.2.2.1)
  have hexp_sum1 : Real.exp (-a * xP ^ 2) * Real.exp (-3 * a * uP ^ 2) = Real.exp (-a / 4) := by
    rw [← Real.exp_add, hxP_sq, huP_sq]; congr 1; ring
  have hexp_sum2 : Real.exp (-a * (1 / 2 - xP) ^ 2) * Real.exp (-3 * a * (1 / 2 - uP) ^ 2) =
      Real.exp (-a / 4) * Real.exp (-a * (1 - Real.sqrt 3 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hq : (1 / 2 - xP) ^ 2 + 3 * (1 / 2 - uP) ^ 2 = 1 / 4 + (1 - Real.sqrt 3 / 2) := by
      have : (1 / 2 - xP) ^ 2 + 3 * (1 / 2 - uP) ^ 2 - (1 / 4 + (1 - Real.sqrt 3 / 2)) =
          (xP ^ 2 - 3 / 16) + 3 * (uP ^ 2 - 1 / 48) - (xP + 3 * uP - Real.sqrt 3 / 2) := by ring
      rw [hxP_sq, huP_sq, show xP + 3 * uP = Real.sqrt 3 / 2 by dsimp [xP, uP]; ring] at this
      linarith only [this]
    linear_combination -a * hq
  set b₁ := deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1
  have hb₁_ub : b₁ < 3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2 := by
    have h := (b1FourLarge_bounds ha).2.2; rwa [b1FourLargeUpper_def] at h
  have hb₁_pos : 0 < b₁ := lt_trans (b1FourLarge_bounds ha).1 (b1FourLarge_bounds ha).2.1
  refine ⟨?_, ?_⟩
  · rw [deriv_tildeFA2_sub_g4Large_fst_large ha0]
    have hbd1 := (basicderivs ha96 ht₁'_oo).1
    rw [hx_eq] at hbd1
    have h1 : a * Real.exp (-a / 4) * (37 / 100 : ℝ) /
          (Real.pi * Real.sin (2 * Real.pi * xP)) <
        deriv (f1Large a) t₁' * f2Large a t₂' := by
      have hstep1 : a * Real.exp (-a * xP ^ 2) * (37 / 100 : ℝ) /
            (Real.pi * Real.sin (2 * Real.pi * xP)) < deriv (f1Large a) t₁' :=
        lt_of_lt_of_le
          (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum_xP (by positivity))
            (mul_pos Real.pi_pos hsin_xP_pos)) hbd1
      have hstep2 := lt_trans
        (mul_lt_mul_of_pos_right hstep1 (Real.exp_pos (-3 * a * uP ^ 2)))
        (mul_lt_mul_of_pos_left hf2_t₂' (deriv_f1Large_pos ha0 ⟨ht₁'_oo.1.le, ht₁'_oo.2.le⟩))
      refine lt_of_eq_of_lt ?_ hstep2
      rw [div_mul_eq_mul_div,
        show a * Real.exp (-a * xP ^ 2) * (37 / 100 : ℝ) * Real.exp (-3 * a * uP ^ 2) =
          a * (Real.exp (-a * xP ^ 2) * Real.exp (-3 * a * uP ^ 2)) * (37 / 100) by ring,
        hexp_sum1]
    have h2 : deriv (f1Large a) (-t₁') * f2Large a (-t₂') ≤
        a * Real.exp (-a / 4) * (2 / 100 : ℝ) / (Real.pi * Real.sin (2 * Real.pi * xP)) := by
      have hnn12 : 0 ≤ a * (1 / 2 - xP) * Real.exp (-a * (1 / 2 - xP) ^ 2) /
          (Real.pi * Real.sin (2 * Real.pi * xP)) := by
        have hxP_le : xP ≤ 1 / 2 := by dsimp [xP]; linarith only [hs3_hi]
        exact div_nonneg (mul_nonneg (mul_nonneg ha0.le (sub_nonneg.mpr hxP_le))
          (Real.exp_pos _).le) (mul_pos Real.pi_pos hsin_xP_pos).le
      have hm := mul_le_mul hdf1_nt₁' hf2_nt₂' (f2Large_pos ha0 hnt₂'_mem.1).le hnn12
      refine le_trans hm ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (mul_pos Real.pi_pos hsin_xP_pos).le
      rw [show a * (1 / 2 - xP) * Real.exp (-a * (1 / 2 - xP) ^ 2) *
            (2 * (1 + epsLarge) * Real.exp (-3 * a * (1 / 2 - uP) ^ 2)) =
          a * (Real.exp (-a * (1 / 2 - xP) ^ 2) * Real.exp (-3 * a * (1 / 2 - uP) ^ 2)) *
            ((1 / 2 - xP) * 2 * (1 + epsLarge)) by ring, hexp_sum2,
        show a * (Real.exp (-a / 4) * Real.exp (-a * (1 - Real.sqrt 3 / 2))) *
            ((1 / 2 - xP) * 2 * (1 + epsLarge)) =
          a * Real.exp (-a / 4) *
            ((1 / 2 - xP) * 2 * (1 + epsLarge) * Real.exp (-a * (1 - Real.sqrt 3 / 2))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsmall : (1 / 2 - xP) * 2 * (1 + epsLarge) * Real.exp (-a * (1 - Real.sqrt 3 / 2)) ≤
          (1 / 2 - xP) * 2 * (1 + epsLarge) * (1 / 10) :=
        mul_le_mul_of_nonneg_left hexp_27_10.le
          (by dsimp only [xP]; rw [epsLarge_def]; linarith only [hs3_hi])
      dsimp only [xP] at hsmall ⊢; rw [epsLarge_def] at hsmall ⊢; linarith only [hs3_lo, hsmall]
    have hdiff_lb : a * Real.exp (-a / 4) * (35 / 43 : ℝ) / Real.pi ≤
        a * Real.exp (-a / 4) * (35 / 100 : ℝ) / (Real.pi * Real.sin (2 * Real.pi * xP)) := by
      rw [div_le_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos hsin_xP_pos)]
      have hsin_m : (35 / 43 : ℝ) * Real.sin (2 * Real.pi * xP) ≤ 35 / 100 := by
        linarith only [hsin_xP_ub]
      calc a * Real.exp (-a / 4) * (35 / 43 : ℝ) * (Real.pi * Real.sin (2 * Real.pi * xP))
          = (a * Real.exp (-a / 4) * Real.pi) *
              ((35 / 43 : ℝ) * Real.sin (2 * Real.pi * xP)) := by ring
        _ ≤ (a * Real.exp (-a / 4) * Real.pi) * (35 / 100) :=
            mul_le_mul_of_nonneg_left hsin_m (by positivity)
        _ = a * Real.exp (-a / 4) * (35 / 100 : ℝ) * Real.pi := by ring
    have hb₁_t₂'_ub : b₁ * t₂' < a * Real.exp (-a / 4) * (35 / 43 : ℝ) / Real.pi := by
      have hm : b₁ * t₂' <
          (3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2) * (62 / 100 : ℝ) :=
        mul_lt_mul'' hb₁_ub ht₂'_ub hb₁_pos.le (by linarith only [ht₂'_gt_half])
      refine lt_trans hm ?_
      rw [show (3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2) * (62 / 100 : ℝ) =
          (a * Real.exp (-a / 4) / Real.pi) * (3 * (1 + epsLarge) * (62 / 100) / Real.pi) by
          field_simp [Real.pi_ne_zero],
        show a * Real.exp (-a / 4) * (35 / 43 : ℝ) / Real.pi =
          (a * Real.exp (-a / 4) / Real.pi) * (35 / 43) by ring]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      rw [div_lt_iff₀ Real.pi_pos, epsLarge_def]; linarith only [hpi_lo]
    have hdiff_sub : a * Real.exp (-a / 4) * (35 / 100 : ℝ) /
          (Real.pi * Real.sin (2 * Real.pi * xP)) <
        deriv (f1Large a) t₁' * f2Large a t₂' - deriv (f1Large a) (-t₁') * f2Large a (-t₂') := by
      have hsub_id : a * Real.exp (-a / 4) * (37 / 100 : ℝ) /
            (Real.pi * Real.sin (2 * Real.pi * xP)) -
          a * Real.exp (-a / 4) * (2 / 100 : ℝ) / (Real.pi * Real.sin (2 * Real.pi * xP)) =
        a * Real.exp (-a / 4) * (35 / 100 : ℝ) / (Real.pi * Real.sin (2 * Real.pi * xP)) := by ring
      linarith only [h1, h2, hsub_id]
    linarith only [hdiff_lb, hb₁_t₂'_ub, hdiff_sub]
  · rw [mixed_deriv_tildeFA2_sub_g4Large ha0,
      (tildeFA2_second_partials ha0 (t₁', t₂')).2.2]
    have hexp_uP : Real.exp (-(3 * a) * (1 - 2 * uP)) < 1 / 40 := by
      have hle : Real.exp (-(3 * a) * (1 - 2 * uP)) ≤ Real.exp (-40 : ℝ) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (7 / 10 : ℝ) ≤ 1 - 2 * uP := by dsimp [uP]; linarith only [hs3_hi]
        nlinarith only [ha, h1]
      have h40 : (40 : ℝ) < Real.exp 40 := lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp 40)
      exact lt_of_le_of_lt hle
        (by rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]; exact h40)
    have hnum_uP : (1 / 10 : ℝ) ≤ uP - (1 - uP) * Real.exp (-(3 * a) * (1 - 2 * uP)) := by
      have hm : (1 - uP) * Real.exp (-(3 * a) * (1 - 2 * uP)) ≤ (1 - uP) * (1 / 40) :=
        mul_le_mul_of_nonneg_left hexp_uP.le (by dsimp only [uP]; linarith only [hs3_hi])
      dsimp only [uP] at hm ⊢; linarith only [hs3_lo, hm]
    have hdf2_t₂' : (3 / 10 : ℝ) * a * Real.exp (-3 * a * uP ^ 2) / Real.pi ≤
        deriv (f2Large a) t₂' := by
      have hbd := (basicderivs h3a96 ht₂'_oo).1
      rw [hu_eq, ← f2Large_eq_f1Large_fun] at hbd
      refine le_trans ?_ hbd
      rw [div_le_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos hsin_uP_pos),
        show -(3 * a) * uP ^ 2 = -3 * a * uP ^ 2 by ring]
      have hsin1 := Real.sin_le_one (2 * Real.pi * uP)
      have hstep1 : (3 / 10 : ℝ) * a * Real.exp (-3 * a * uP ^ 2) *
            (Real.pi * Real.sin (2 * Real.pi * uP)) ≤
          3 * a * Real.exp (-3 * a * uP ^ 2) * (1 / 10) * Real.pi := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsin1 Real.pi_pos.le)
          (show (0 : ℝ) ≤ (3 / 10 : ℝ) * a * Real.exp (-3 * a * uP ^ 2) by positivity)
        linarith only [hmul]
      have hstep2 : 3 * a * Real.exp (-3 * a * uP ^ 2) * (1 / 10) * Real.pi ≤
          3 * a * Real.exp (-3 * a * uP ^ 2) *
            (uP - (1 - uP) * Real.exp (-(3 * a) * (1 - 2 * uP))) * Real.pi :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum_uP
            (mul_nonneg (mul_nonneg (by norm_num) ha0.le) (Real.exp_pos _).le))
          Real.pi_pos.le
      exact le_trans hstep1 hstep2
    have hprod1 : (111 / 430 : ℝ) * a ^ 2 * Real.exp (-a / 4) / Real.pi ^ 2 ≤
        deriv (f1Large a) t₁' * deriv (f2Large a) t₂' := by
      have hm := mul_le_mul hdf1_t₁' hdf2_t₂' (by positivity)
        (deriv_f1Large_pos ha0 ⟨ht₁'_oo.1.le, ht₁'_oo.2.le⟩).le
      refine le_trans (le_of_eq ?_) hm
      rw [div_mul_div_comm, show (37 / 43 : ℝ) * a * Real.exp (-a * xP ^ 2) *
          ((3 / 10 : ℝ) * a * Real.exp (-3 * a * uP ^ 2)) =
          (111 / 430 : ℝ) * a ^ 2 * (Real.exp (-a * xP ^ 2) * Real.exp (-3 * a * uP ^ 2)) by ring,
        hexp_sum1]
      ring
    have hprod2_nn : 0 ≤ deriv (f1Large a) (-t₁') * deriv (f2Large a) (-t₂') :=
      mul_nonneg (deriv_f1Large_pos ha0 hnt₁'_mem).le
        (by rw [f2Large_eq_f1Large_fun]; exact (deriv_f1Large_pos (by positivity) hnt₂'_mem).le)
    have hb₁_lt : b₁ < (111 / 430 : ℝ) * a ^ 2 * Real.exp (-a / 4) / Real.pi ^ 2 := by
      refine lt_trans hb₁_ub ?_
      rw [show 3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2 =
          (a * Real.exp (-a / 4) / Real.pi ^ 2) * (3 * (1 + epsLarge)) by ring,
        show (111 / 430 : ℝ) * a ^ 2 * Real.exp (-a / 4) / Real.pi ^ 2 =
          (a * Real.exp (-a / 4) / Real.pi ^ 2) * ((111 / 430 : ℝ) * a) by ring]
      exact mul_lt_mul_of_pos_left (by rw [epsLarge_def]; linarith only [ha]) (by positivity)
    linarith only [hprod1, hprod2_nn, hb₁_lt]

/-- **Lemma `large_a_four_pt_t1_growth`**: for `21 ≤ a` and every
`p ∈ tildeDeltaA2` with `cos(2π√3 / 4) ≤ p.1`,
`0 < deriv (fun s₁ ↦ tildeFA2 a (s₁, p.2) - g4Large a (s₁, p.2)) p.1`. -/
theorem large_a_four_pt_t1_growth {a : ℝ} (ha : 21 ≤ a) {p : ℝ × ℝ} (hp : p ∈ tildeDeltaA2)
    (ht₁ : Real.cos (2 * Real.pi * Real.sqrt 3 / 4) ≤ p.1) :
    0 < deriv (fun s₁ ↦ tildeFA2 a (s₁, p.2) - g4Large a (s₁, p.2)) p.1 := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hp1, hp2, hcub⟩ := (mem_tildeDeltaA2_iff p).mp hp
  set t₁' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
  set t₂' := Real.cos (2 * Real.pi * Real.sqrt 3 / 12)
  obtain ⟨hanchor1, hanchor2⟩ := four_pt_t1_growth_anchor ha
  have ht₂'_gt_half : 1 / 2 < t₂' := by
    dsimp [t₂']; rw [← Real.cos_pi_div_three]
    have hlt : 2 * Real.pi * Real.sqrt 3 / 12 < Real.pi / 3 := by
      have h := mul_lt_mul_of_pos_left
        (by linarith [sqrt3_rat_enclosure.2] : Real.sqrt 3 < 2) Real.pi_pos
      linarith
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
  have ht₂'_mem : t₂' ∈ Icc (1 / 2 : ℝ) 1 := ⟨ht₂'_gt_half.le, Real.cos_le_one _⟩
  have ht₂'_le_p2 : t₂' ≤ p.2 := by
    have hcos3 : t₁' = 4 * t₂' ^ 3 - 3 * t₂' := by
      dsimp [t₁', t₂']
      rw [show 2 * Real.pi * Real.sqrt 3 / 4 = 3 * (2 * Real.pi * Real.sqrt 3 / 12) by ring,
        Real.cos_three_mul]
    have hdiff_nn : 0 ≤ (p.2 - t₂') * (4 * p.2 ^ 2 + 4 * p.2 * t₂' + 4 * t₂' ^ 2 - 3) := by
      linarith [show (p.2 - t₂') * (4 * p.2 ^ 2 + 4 * p.2 * t₂' + 4 * t₂' ^ 2 - 3) =
        (4 * p.2 ^ 3 - 3 * p.2) - (4 * t₂' ^ 3 - 3 * t₂') by ring]
    have hfac_pos : 0 < 4 * p.2 ^ 2 + 4 * p.2 * t₂' + 4 * t₂' ^ 2 - 3 := by
      nlinarith [hp2.1, ht₂'_gt_half]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiff_nn hfac_pos)
  let ψ : ℝ → ℝ := fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂) - g4Large a (s₁, s₂)) t₁'
  have hψ_cd : ContDiff ℝ ⊤ ψ := by
    rw [show ψ = fun s₂ ↦ deriv (f1Large a) t₁' * f2Large a s₂ -
        deriv (f1Large a) (-t₁') * f2Large a (-s₂) -
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * s₂ from
      funext (deriv_tildeFA2_sub_g4Large_fst_large ha0 t₁')]
    exact ((contDiff_const.mul (contDiff_f2Large ha0)).sub
      (contDiff_const.mul ((contDiff_f2Large ha0).comp contDiff_neg))).sub
      (contDiff_const.mul contDiff_id)
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hdψ_diff : Differentiable ℝ (deriv ψ) :=
    ((hψ_cd.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable
      (by simp)
  have ht₁'_mem : t₁' ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hdψ_mono : MonotoneOn (deriv ψ) (Icc (1 / 2) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdψ_diff.continuous.continuousOn
      hdψ_diff.differentiableOn fun s₂ hs₂ ↦ by
        have hit : deriv (deriv ψ) s₂ =
            iteratedDeriv 2 (fun u₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, u₂)) t₁') s₂ := by
          rw [show deriv ψ = fun u₂ ↦
              deriv (fun v₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, v₂)) t₁') u₂ -
                deriv (fun v ↦ tildeFA2 a (-1, v)) 1 from
            funext (mixed_deriv_tildeFA2_sub_g4Large ha0 t₁'),
            deriv_sub_const, iteratedDeriv_succ, iteratedDeriv_one]
        rw [hit]
        exact (third_order_partial ha0 ht₁'_mem (interior_subset hs₂)).2.le
  have hψ_mono : MonotoneOn ψ (Icc t₂' 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hψ_diff.continuous.continuousOn
      hψ_diff.differentiableOn fun s₂ hs₂ ↦ by
        rw [interior_Icc] at hs₂
        have hd_t₂' : 0 < deriv ψ t₂' := hanchor2
        exact le_trans hd_t₂'.le
          (hdψ_mono ht₂'_mem ⟨le_trans ht₂'_mem.1 hs₂.1.le, hs₂.2.le⟩ hs₂.1.le)
  have hψ_p2_pos : 0 < ψ p.2 :=
    lt_of_lt_of_le hanchor1 (hψ_mono ⟨le_rfl, ht₂'_mem.2⟩ ⟨ht₂'_le_p2, hp2.2⟩ ht₂'_le_p2)
  let Φ : ℝ → ℝ := fun s₁ ↦ deriv (fun u₁ ↦ tildeFA2 a (u₁, p.2) - g4Large a (u₁, p.2)) s₁
  have hΦ_eq : ∀ s₁, Φ s₁ =
      deriv (fun u₁ ↦ tildeFA2 a (u₁, p.2)) s₁ -
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * p.2 :=
    fun s₁ ↦ deriv_tildeFA2_sub_g4Large_fst ha0 s₁ p.2
  have hΦ_diff : Differentiable ℝ Φ := by
    rw [show Φ = fun s₁ ↦ deriv (f1Large a) s₁ * f2Large a p.2 -
        deriv (f1Large a) (-s₁) * f2Large a (-p.2) -
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * p.2 from
      funext fun s₁ ↦ deriv_tildeFA2_sub_g4Large_fst_large ha0 s₁ p.2]
    have hd1 : Differentiable ℝ (deriv (f1Large a)) :=
      (((contDiff_f1Large ha0).of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1
        |>.differentiable (by simp))
    exact ((hd1.mul_const _).sub ((hd1.comp differentiable_neg).mul_const _)).sub_const _
  have hΦ_mono : MonotoneOn Φ (Icc (-1) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hΦ_diff.continuous.continuousOn
      hΦ_diff.differentiableOn fun s₁ hs₁ ↦ by
        have hd : deriv Φ s₁ = iteratedDeriv 2 (fun u₁ ↦ tildeFA2 a (u₁, p.2)) s₁ := by
          rw [funext hΦ_eq, deriv_sub_const, iteratedDeriv_succ, iteratedDeriv_one]
        rw [hd]
        have hev := evenpartials ha0 (l₁ := 2) (l₂ := 0) (by decide) (interior_subset hs₁)
          ⟨by linarith [hp2.1], hp2.2⟩
        simpa only [iteratedDeriv_zero] using hev.le
  exact lt_of_lt_of_le hψ_p2_pos (hΦ_mono ht₁'_mem hp1 ht₁)

/-- **Large-`a` Four-Point Magic Interpolant Dominance** (`21 ≤ a`):
on `tildeDeltaA2`, `g4Large a p ≤ tildeFA2 a p` with equality if and only if `p = (-1, 1)`. -/
theorem g4Large_le_tildeFA2_of_ge_twentyOne {a : ℝ} (ha : 21 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ tildeDeltaA2) :
    g4Large a p ≤ tildeFA2 a p ∧ (g4Large a p = tildeFA2 a p ↔ p = (-1, 1)) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hp1, hp2, _⟩ := (mem_tildeDeltaA2_iff p).mp hp
  set c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
  by_cases hp_left : p.1 ≤ c'
  · exact four_pt_linearization ha ⟨⟨hp1.1, hp_left⟩, hp2⟩
  · have hc'_lt_p1 : c' < p.1 := lt_of_not_ge hp_left
    obtain ⟨hc'_gt, _⟩ := cos_two_pi_sqrt3_div_4_enclosure
    have hc'_rect : (c', p.2) ∈ rectSet (-1) c' (1 / 2) 1 := ⟨⟨hc'_gt.le, le_rfl⟩, hp2⟩
    have hleft_lt : g4Large a (c', p.2) < tildeFA2 a (c', p.2) :=
      lt_of_le_of_ne (four_pt_linearization ha hc'_rect).1 fun heq ↦ by
        have h1 := (Prod.mk.inj ((four_pt_linearization ha hc'_rect).2.mp heq)).1
        linarith
    let δ : ℝ → ℝ := fun s₁ ↦ tildeFA2 a (s₁, p.2) - g4Large a (s₁, p.2)
    have hδ_diff : Differentiable ℝ δ := by
      have h1 : ContDiff ℝ ⊤ (fun s₁ ↦ tildeFA2 a (s₁, p.2)) :=
        (contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)
      have h2 : ContDiff ℝ ⊤ (fun s₁ ↦ g4Large a (s₁, p.2)) := by
        simp only [g4Large_def]; fun_prop
      exact (h1.sub h2).differentiable (by simp)
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope δ (deriv δ) hc'_lt_p1
      (fun s _ ↦ (hδ_diff s).continuousAt.continuousWithinAt) (fun s _ ↦ (hδ_diff s).hasDerivAt)
    have hξ_mem : (ξ, p.2) ∈ tildeDeltaA2 := by
      rw [mem_tildeDeltaA2_iff]
      exact ⟨⟨by linarith [hc'_gt, hξ.1], le_trans hξ.2.le hp1.2⟩, hp2,
        le_trans hξ.2.le ((mem_tildeDeltaA2_iff p).mp hp).2.2⟩
    have hd_pos : 0 < deriv δ ξ := large_a_four_pt_t1_growth ha hξ_mem hξ.1.le
    have hinc : 0 < δ p.1 - δ c' := by
      have hm := mul_pos hd_pos (sub_pos.mpr hc'_lt_p1)
      rwa [hmvt, div_mul_cancel₀ _ (sub_pos.mpr hc'_lt_p1).ne'] at hm
    have hp_lt : g4Large a p < tildeFA2 a p := by
      dsimp only [δ] at hinc; rw [← Prod.mk.eta (p := p)]; linarith
    exact ⟨hp_lt.le, ⟨fun heq ↦ absurd heq hp_lt.ne, fun hp_eq ↦ by
      have : p.1 = -1 := (Prod.mk.inj hp_eq).1
      linarith⟩⟩

/-- **Global Four-Point Magic Interpolant Dominance** (`0 < a`):
for every `0 < a` and `p ∈ tildeDeltaA2`, `g4Magic a p ≤ tildeFA2 a p` with equality if and only
if `p = (-1, 1)`. -/
theorem g4Magic_le_tildeFA2 {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ tildeDeltaA2) :
    g4Magic a p ≤ tildeFA2 a p ∧ (g4Magic a p = tildeFA2 a p ↔ p = (-1, 1)) := by
  by_cases ha21 : a ≤ 21
  · exact g4Magic_le_tildeFA2_of_le_twentyOne ha ha21 hp
  · have ha_gt : 21 < a := not_le.mp ha21
    rw [g4Magic_eq_g4Large_of_gt_twentyOne ha_gt]
    exact g4Large_le_tildeFA2_of_ge_twentyOne ha_gt.le hp

/-- **`A₂`-Universal Optimality of Every Four-Point `((1 / 2) A₂) ⧸ A₂` Coset Configuration**:
every complete system of coset representatives `ω : Fin 4 → ℝ²` for `((1 / 2) A₂) ⧸ A₂` minimizes
the `A₂`-periodic Gaussian energy `gaussianPeriodicPotential a hexLatticeA2` for every `0 < a`. -/
theorem isLatticeUniversallyOptimal_fourPoint {ω : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hω : IsCosetReps hexLatticeA2 ((2 : ℝ)⁻¹ • hexLatticeA2) ω) :
    IsLatticeUniversallyOptimal hexLatticeA2 ω := by
  rw [isLatticeUniversallyOptimal_iff]
  intro a ha
  exact isOptimalConfig_fourPoint_of_interpolant ha (b1FourPoint_pos ha).le
    (fun p hp ↦ by
      have h := (g4Magic_le_tildeFA2 ha hp).1
      rwa [g4Magic_def] at h)
    hω

/-- **`A₂`-Universal Optimality of `omega4Star` (`(1 / 2) A₂`)**:
the canonical four-point configuration `omega4Star` is `hexLatticeA2`-universally optimal. -/
theorem isLatticeUniversallyOptimal_omega4Star :
    IsLatticeUniversallyOptimal hexLatticeA2 omega4Star :=
  isLatticeUniversallyOptimal_fourPoint isCosetReps_omega4Star

end Papers.arxiv_2307_15822
