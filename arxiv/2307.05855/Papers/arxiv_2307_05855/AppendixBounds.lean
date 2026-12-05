module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.RowSumOptimization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Appendix A Bounds and `O(n_x √d)` Nugget Scaling

This module completes the Appendix A analysis of André L. Marchildon and David W. Zingg,
*A Solution to the Ill-Conditioning of Gradient-Enhanced Covariance Matrices for Gaussian Processes*
(`arXiv:2307.05855v1`), building on `RowSumOptimization.lean` under standard Lean axioms:

1. **Lemma `Lem_g3_geq_g2`** (`g2_lt_uGFactor_of_Ioc`, `mul_g2_lt_uG_of_Ioc`,
   `mul_g2_le_uG_of_Ioc`, `g3_at_opt_eq_uGFactor`, `optRadius_sqrt_mem_Ioo`):
   for `0 < ν ≤ 1` and `d ≥ 2`, `g₂(ν; d) < g₃(ν; d) ≤ g₃(ν₃*; d) = uGFactor d`.
2. **Lemma `Lem_g4_geq_g2`** (`optRadius_lt_one`, `g2_lt_uGFactor_of_ge_one`,
   `mul_g2_lt_uG_of_ge_one`, `mul_g2_le_uG_of_ge_one`):
   for `ν ≥ 1` and `d ≥ 2`, `g₂(ν; d) ≤ g₄(ν; d) ≤ g₄(1; d) = g₃(1; d) < uGFactor d`.
3. **Combined `g₁` bounds and exact gradient-row per-point inequality (`Prop_urb` core)**:
   - `g1_lt_uGFactor_of_two_le`, `g1_le_uGFactor`, `exists_urb_max_le_g1`.
   - `grad_row_term_lt_uGFactor`: for all `d ≥ 1`, `p : Fin d`, and `w ≥ 0`,
     `(w p + |1 - (w p)²| + w p * ∑ j ≠ p, w j) * exp (-(1/2) * ∑ j, (w j)²) < uGFactor d`,
     covering both `w p ≤ √2` and `w p > √2`.
4. **Asymptotic `O(n_x √d)` scaling (`Lem_trend_etaKgtil`)**:
   `strictAntiOn_uGExponent`, `exponent_le_d1`, `uGFactor_lt_sqrt_bound`,
   `etaKgtil_lt_sqrt_bound`, `etaKgtil_le_sqrt_bound`.

## Main declarations

- `Papers.arxiv_2307_05855.optRadius_lt_one`,
  `Papers.arxiv_2307_05855.optRadius_sqrt_mem_Ioo`,
  `Papers.arxiv_2307_05855.g3_at_opt_eq_uGFactor`,
  `Papers.arxiv_2307_05855.g2_lt_g3_of_Ioc`,
  `Papers.arxiv_2307_05855.g3_le_uGFactor`,
  `Papers.arxiv_2307_05855.g2_lt_uGFactor_of_Ioc`,
  `Papers.arxiv_2307_05855.mul_g2_lt_uG_of_Ioc`,
  `Papers.arxiv_2307_05855.mul_g2_le_uG_of_Ioc`.
- `Papers.arxiv_2307_05855.g2_lt_uGFactor_of_ge_one`,
  `Papers.arxiv_2307_05855.mul_g2_lt_uG_of_ge_one`,
  `Papers.arxiv_2307_05855.mul_g2_le_uG_of_ge_one`.
- `Papers.arxiv_2307_05855.g1_lt_uGFactor_of_two_le`,
  `Papers.arxiv_2307_05855.g1_le_uGFactor`,
  `Papers.arxiv_2307_05855.exists_urb_max_le_g1`,
  `Papers.arxiv_2307_05855.grad_row_term_lt_uGFactor`.
- `Papers.arxiv_2307_05855.strictAntiOn_uGExponent`,
  `Papers.arxiv_2307_05855.exponent_le_d1`,
  `Papers.arxiv_2307_05855.uGFactor_lt_sqrt_bound`,
  `Papers.arxiv_2307_05855.etaKgtil_lt_sqrt_bound`,
  `Papers.arxiv_2307_05855.etaKgtil_le_sqrt_bound`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - `Lem_g3_geq_g2` / `Eq_nu_star_3` (l. 922–952), `Lem_g4_geq_g2` (l. 954–992).
  - `Eq_urb_max` and `Prop_urb` reduction (l. 745–765, 994).
  - `Lem_trend_etaKgtil` statement (l. 457–463) and proof (l. 1000–1020).

## Formalization Notes

- At `n_x = 1`, `n_x - 1 = 0`, so the scaled inequalities in `Lem_g3_geq_g2`, `Lem_g4_geq_g2`,
  and `Lem_trend_etaKgtil` hold with equality (`≤`), while strict `<` holds for all `n_x ≥ 2`.
- In `Prop_urb`, `|1 - ν²| ≤ 1` fails for `ν > √2` and `max g₁ = uGFactor 1` for `d = 1`;
  `grad_row_term_lt_uGFactor` handles both `ν ≤ √2` and `ν > √2` across all `d ≥ 1`.
- See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_05855

/-! ### Lemmas `Lem_g3_geq_g2` and `Lem_g4_geq_g2` -/

section G3G4Bounds

/-- Strict upper bound `optRadius c < 1` for every `c > 0`, giving both `ν₃* = optRadius (√d) < 1`
and `ν₄* = optRadius (2 √d + 1) < 1`. -/
theorem optRadius_lt_one {c : ℝ} (hc : 0 < c) : optRadius c < 1 := by
  rw [optRadius_def, div_lt_one (by positivity)]
  have hsq : Real.sqrt (1 + 4 * c ^ 2) < 1 + 2 * c := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

/-- The maximizer `ν₃* = optRadius (√d)` lies strictly in `(0, 1)` for every `d ≥ 1`. -/
theorem optRadius_sqrt_mem_Ioo {d : ℕ} (hd : 1 ≤ d) :
    0 < optRadius (Real.sqrt (d : ℝ)) ∧ optRadius (Real.sqrt (d : ℝ)) < 1 := by
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  exact ⟨optRadius_pos hsd, optRadius_lt_one hsd⟩

/-- Evaluating `g₃(·; d)` at `ν₃* = optRadius (√d)` recovers `uGFactor d`. -/
theorem g3_at_opt_eq_uGFactor {d : ℕ} (hd : 1 ≤ d) :
    g3 (optRadius (Real.sqrt (d : ℝ))) d = uGFactor d := by
  rw [g3_def, add_comm]
  exact one_add_sqrt_mul_optRadius_exp hd

/-- Strict bound `g₂(ν; d) < g₃(ν; d)` for `0 < ν ≤ 1` and `d ≥ 2`. -/
theorem g2_lt_g3_of_Ioc {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    g2 ν d < g3 ν d := by
  have hsq : Real.sqrt (h1 ν d) ≤ (2 * Real.sqrt (d : ℝ) - 1) * ν + 1 := by
    have h := sqrt_h1_le_h3 hν0.le hd
    simpa [h3_def, hν1] using h
  have hh2 : h2 ν d < 0 := h2_neg_of_pos hν0 hd
  rw [g2_def, g3_def]
  have hpref_pos : 0 < (ν + 1 + Real.sqrt (h1 ν d)) / 2 := by
    have : 0 ≤ Real.sqrt (h1 ν d) := Real.sqrt_nonneg _
    linarith
  have hpref_le : (ν + 1 + Real.sqrt (h1 ν d)) / 2 ≤ Real.sqrt (d : ℝ) * ν + 1 := by linarith
  have hexp_lt : Real.exp (-(ν ^ 2 / 2) + h2 ν d) < Real.exp (-(ν ^ 2 / 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  calc
    ((ν + 1 + Real.sqrt (h1 ν d)) / 2) * Real.exp (-(ν ^ 2 / 2) + h2 ν d)
      < ((ν + 1 + Real.sqrt (h1 ν d)) / 2) * Real.exp (-(ν ^ 2 / 2)) :=
        mul_lt_mul_of_pos_left hexp_lt hpref_pos
    _ ≤ (Real.sqrt (d : ℝ) * ν + 1) * Real.exp (-(ν ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le

/-- Global upper bound `g₃(ν; d) ≤ uGFactor d` for `ν ≥ 0` and `d ≥ 1`. -/
theorem g3_le_uGFactor {ν : ℝ} (hν : 0 ≤ ν) {d : ℕ} (hd : 1 ≤ d) :
    g3 ν d ≤ uGFactor d := by
  have hsqpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have h := one_add_mul_exp_le hsqpos hν
  rw [one_add_sqrt_mul_optRadius_exp hd] at h
  simpa [g3_def, add_comm] using h

/-- **Lemma `Lem_g3_geq_g2` (per-point form)**: for `0 < ν ≤ 1` and `d ≥ 2`,
`g₂(ν; d) < g₃(ν; d) ≤ uGFactor d`. -/
theorem g2_lt_uGFactor_of_Ioc {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    g2 ν d < uGFactor d :=
  lt_of_lt_of_le (g2_lt_g3_of_Ioc hν0 hν1 hd) (g3_le_uGFactor hν0.le (by omega))

/-- **Lemma `Lem_g3_geq_g2` (scaled strict form)**: for `n_x ≥ 2`, `d ≥ 2`, and `0 < ν ≤ 1`,
`(n_x - 1) * g₂(ν; d) < u_G(n_x, d)`. -/
theorem mul_g2_lt_uG_of_Ioc {n_x d : ℕ} (hn : 2 ≤ n_x) (hd : 2 ≤ d) {ν : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ((n_x : ℝ) - 1) * g2 ν d < uG n_x d := by
  rw [uG_def]
  have hpos : (0 : ℝ) < (n_x : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n_x : ℝ) := by exact_mod_cast hn
    linarith
  exact mul_lt_mul_of_pos_left (g2_lt_uGFactor_of_Ioc hν0 hν1 hd) hpos

/-- **Lemma `Lem_g3_geq_g2` (scaled non-strict form)**: for `n_x ≥ 1`, `d ≥ 2`, and `0 < ν ≤ 1`,
`(n_x - 1) * g₂(ν; d) ≤ u_G(n_x, d)`, with equality at `n_x = 1`. -/
theorem mul_g2_le_uG_of_Ioc {n_x d : ℕ} (hn : 1 ≤ n_x) (hd : 2 ≤ d) {ν : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ((n_x : ℝ) - 1) * g2 ν d ≤ uG n_x d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [uG_def]
  · exact (mul_g2_lt_uG_of_Ioc hn2 hd hν0 hν1).le

/-- **Lemma `Lem_g4_geq_g2` (per-point form)**: for `ν ≥ 1` and `d ≥ 2`,
`g₂(ν; d) ≤ g₄(ν; d) ≤ g₄(1; d) = g₃(1; d) < uGFactor d`. -/
theorem g2_lt_uGFactor_of_ge_one {ν : ℝ} (hν1 : 1 ≤ ν) {d : ℕ} (hd : 2 ≤ d) :
    g2 ν d < uGFactor d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hν0 : 0 < ν := by linarith
  have hsq : Real.sqrt (h1 ν d) ≤ 2 * Real.sqrt (d : ℝ) * ν := by
    rcases eq_or_lt_of_le hν1 with rfl | hgt
    · have h := sqrt_h1_le_h3 zero_le_one hd
      simp only [h3_def, le_refl, ↓reduceIte] at h
      linarith
    · have h := sqrt_h1_le_h3 hν0.le hd
      simp only [h3_def, not_le.mpr hgt, ↓reduceIte] at h
      exact h
  have hh2 : h2 ν d < 0 := h2_neg_of_pos hν0 hd
  have hg2_le_g4 : g2 ν d ≤ g4 ν d := by
    rw [g2_def, g4_def]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  set c := 2 * Real.sqrt (d : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  have _hopt4_lt : optRadius c < 1 := optRadius_lt_one hc_pos
  have hg4_eq : ∀ t : ℝ, g4 t d = (1 / 2 : ℝ) * ((1 + c * t) * Real.exp (-(t ^ 2 / 2))) :=
    fun t ↦ by rw [g4_def]; dsimp only [c]; ring
  have hg4_le_one : g4 ν d ≤ g4 1 d := by
    rw [hg4_eq ν, hg4_eq 1]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hderiv : ∀ t ∈ Set.Ici (1 : ℝ),
        HasDerivAt (fun x ↦ (1 + c * x) * Real.exp (-(x ^ 2 / 2)))
          ((c - t * (1 + c * t)) * Real.exp (-(t ^ 2 / 2))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x ↦ 1 + c * x) c t :=
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x ↦ -(x ^ 2 / 2)) (-t) t := by
        have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact (hp.div_const 2).neg.congr_deriv (by ring)
      exact (h1.mul h2.exp).congr_deriv (by ring)
    have hanti : AntitoneOn (fun x ↦ (1 + c * x) * Real.exp (-(x ^ 2 / 2))) (Set.Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx1 : 1 ≤ x := interior_subset hx
        rw [(hderiv x hx1).deriv]
        have hx2 : 1 ≤ x ^ 2 := by nlinarith
        have hneg : c - x * (1 + c * x) ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    exact hanti Set.self_mem_Ici hν1 hν1
  have hg4_one_eq_g3 : g4 1 d = g3 1 d := by
    rw [g4_def, g3_def]; ring
  have hg3_one_lt : g3 1 d < uGFactor d := by
    have h := one_add_mul_exp_lt_of_ne hsd_pos zero_le_one (optRadius_lt_one hsd_pos).ne.symm
    rw [one_add_sqrt_mul_optRadius_exp (by omega)] at h
    simpa [g3_def, add_comm] using h
  exact lt_of_le_of_lt (hg2_le_g4.trans hg4_le_one) (hg4_one_eq_g3 ▸ hg3_one_lt)

/-- **Lemma `Lem_g4_geq_g2` (scaled strict form)**: for `n_x ≥ 2`, `d ≥ 2`, and `ν ≥ 1`,
`(n_x - 1) * g₂(ν; d) < u_G(n_x, d)`. -/
theorem mul_g2_lt_uG_of_ge_one {n_x d : ℕ} (hn : 2 ≤ n_x) (hd : 2 ≤ d) {ν : ℝ} (hν1 : 1 ≤ ν) :
    ((n_x : ℝ) - 1) * g2 ν d < uG n_x d := by
  rw [uG_def]
  have hpos : (0 : ℝ) < (n_x : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n_x : ℝ) := by exact_mod_cast hn
    linarith
  exact mul_lt_mul_of_pos_left (g2_lt_uGFactor_of_ge_one hν1 hd) hpos

/-- **Lemma `Lem_g4_geq_g2` (scaled non-strict form)**: for `n_x ≥ 1`, `d ≥ 2`, and `ν ≥ 1`,
`(n_x - 1) * g₂(ν; d) ≤ u_G(n_x, d)`, with equality at `n_x = 1`. -/
theorem mul_g2_le_uG_of_ge_one {n_x d : ℕ} (hn : 1 ≤ n_x) (hd : 2 ≤ d) {ν : ℝ} (hν1 : 1 ≤ ν) :
    ((n_x : ℝ) - 1) * g2 ν d ≤ uG n_x d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [uG_def]
  · exact (mul_g2_lt_uG_of_ge_one hn2 hd hν1).le

end G3G4Bounds

/-! ### Combined `g₁` bounds, `Eq_urb_max` reduction, and `Prop_urb` summand inequality -/

section PropUrbCore

/-- Combined strict inequality for `g₁(ν, α; d)` when `d ≥ 2`: for all `ν ≥ 0` and `α ≥ 0`,
`g₁(ν, α; d) < uGFactor d`. -/
theorem g1_lt_uGFactor_of_two_le {d : ℕ} (hd : 2 ≤ d) {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) :
    g1 ν α d < uGFactor d := by
  rcases eq_or_lt_of_le hν with rfl | hνpos
  · exact lt_of_le_of_lt (g1_zero_le_one hd) (one_lt_uGFactor (by omega))
  · rcases le_or_gt ν 1 with hle | hgt
    · exact lt_of_le_of_lt (g1_le_g2 hνpos hα hd) (g2_lt_uGFactor_of_Ioc hνpos hle hd)
    · exact lt_of_le_of_lt (g1_le_g2 hνpos hα hd) (g2_lt_uGFactor_of_ge_one hgt.le hd)

/-- Unified non-strict inequality `g₁(ν, α; d) ≤ uGFactor d` for all `d ≥ 1`, `ν ≥ 0`, `α ≥ 0`. -/
theorem g1_le_uGFactor {d : ℕ} (hd : 1 ≤ d) {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) :
    g1 ν α d ≤ uGFactor d := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · exact g1_d1_le_uGFactor hν α
  · exact (g1_lt_uGFactor_of_two_le hgt hν hα).le

/-- **Multivariate-to-`g₁` reduction (`Eq_urb_max`)**: for `d ≥ 1`, `p : Fin d`, `ν ≥ 0`, and
nonnegative `w : Fin d → ℝ`, there exists `α ≥ 0` whose uniform vector upper-bounds the
multivariate `Eq_urb_max` objective by `g₁(ν, α; d)`. -/
theorem exists_urb_max_le_g1 {d : ℕ} (hd : 1 ≤ d) (p : Fin d) {ν : ℝ} (hν : 0 ≤ ν)
    {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∃ α : ℝ, 0 ≤ α ∧
      (1 + ν * (1 + ∑ j ∈ Finset.univ.erase p, w j)) *
        Real.exp (-(1 / 2 : ℝ) * (ν ^ 2 + ∑ j ∈ Finset.univ.erase p, (w j) ^ 2)) ≤
        g1 ν α d := by
  set S := ∑ j ∈ Finset.univ.erase p, w j
  set R2 := ∑ j ∈ Finset.univ.erase p, (w j) ^ 2
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨0, le_rfl, ?_⟩
    have hempty : (Finset.univ.erase p : Finset (Fin 1)) = ∅ := by
      ext q; fin_cases p; fin_cases q; simp
    have hS0 : S = 0 := by simp only [S, hempty, Finset.sum_empty]
    have hR20 : R2 = 0 := by simp only [R2, hempty, Finset.sum_empty]
    rw [hS0, hR20, g1_def]
    norm_num
    apply le_of_eq
    congr 1
    · ring
    · congr 1; ring
  · have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hR2 : 0 ≤ R2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hcard : (Finset.univ.erase p : Finset (Fin d)).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
    have hcs_sq : S ^ 2 ≤ ((d : ℝ) - 1) * R2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase p) (f := w)
      rw [hcard, Nat.cast_sub hd, Nat.cast_one] at h
      exact h
    have hcs : S ≤ Real.sqrt ((d : ℝ) - 1) * Real.sqrt R2 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt hd1_pos.le, Real.sq_sqrt hR2]
      exact hcs_sq
    set α := Real.sqrt R2 / Real.sqrt ((d : ℝ) - 1)
    have hα : 0 ≤ α := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine ⟨α, hα, ?_⟩
    have hsd : (Real.sqrt ((d : ℝ) - 1)) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1_pos.le
    have hsd_ne : Real.sqrt ((d : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hd1_pos).ne'
    have hmul1 : ((d : ℝ) - 1) * α = Real.sqrt ((d : ℝ) - 1) * Real.sqrt R2 := by
      dsimp only [α]
      have hd_sqrt : ((d : ℝ) - 1) / Real.sqrt ((d : ℝ) - 1) = Real.sqrt ((d : ℝ) - 1) := by
        rw [div_eq_iff hsd_ne, ← sq, hsd]
      calc
        ((d : ℝ) - 1) * (Real.sqrt R2 / Real.sqrt ((d : ℝ) - 1))
          = (((d : ℝ) - 1) / Real.sqrt ((d : ℝ) - 1)) * Real.sqrt R2 := by ring
        _ = Real.sqrt ((d : ℝ) - 1) * Real.sqrt R2 := by rw [hd_sqrt]
    have hmul2 : ((d : ℝ) - 1) * α ^ 2 = R2 := by
      dsimp only [α]
      rw [div_pow, Real.sq_sqrt hR2, hsd]
      exact mul_div_cancel₀ R2 hd1_pos.ne'
    rw [g1_def, hmul1, hmul2]
    have hexp : -(1 / 2 : ℝ) * (ν ^ 2 + R2) = -((ν ^ 2 + R2) / 2) := by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hcs hν]

/-- Elementary bound: for `r ≥ 0`, `r * exp (-r² / 2) ≤ exp (-1 / 2)`. -/
private lemma mul_exp_neg_sq_div_two_le {r : ℝ} (_hr : 0 ≤ r) :
    r * Real.exp (-(r ^ 2 / 2)) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have h1 : r ≤ (r ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (r - 1)]
  have h2 : (r ^ 2 + 1) / 2 = (r ^ 2 - 1) / 2 + 1 := by ring
  have h3 : (r ^ 2 - 1) / 2 + 1 ≤ Real.exp ((r ^ 2 - 1) / 2) := Real.add_one_le_exp _
  calc
    r * Real.exp (-(r ^ 2 / 2))
      ≤ Real.exp ((r ^ 2 - 1) / 2) * Real.exp (-(r ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (h1.trans (h2 ▸ h3)) (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Elementary bound for `ν ≥ √2`: `ν * exp (-ν² / 2) ≤ √2 * exp (-1)`. -/
private lemma mul_exp_neg_sq_div_two_le_of_sqrt_two_le {ν : ℝ} (hν : Real.sqrt 2 ≤ ν) :
    ν * Real.exp (-(ν ^ 2 / 2)) ≤ Real.sqrt 2 * Real.exp (-1) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : 0 ≤ Real.sqrt 2 * ν - 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h1 : ν ≤ Real.sqrt 2 * (ν ^ 2 / 2) := by
    have hmul : ν * (Real.sqrt 2 * ν - 2) ≥ 0 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  have h2 : Real.sqrt 2 * (ν ^ 2 / 2) = Real.sqrt 2 * ((ν ^ 2 - 2) / 2 + 1) := by ring
  have h3 : (ν ^ 2 - 2) / 2 + 1 ≤ Real.exp ((ν ^ 2 - 2) / 2) := Real.add_one_le_exp _
  calc
    ν * Real.exp (-(ν ^ 2 / 2))
      ≤ (Real.sqrt 2 * Real.exp ((ν ^ 2 - 2) / 2)) * Real.exp (-(ν ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right
          (h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 2)))
          (Real.exp_pos _).le
    _ = Real.sqrt 2 * (Real.exp ((ν ^ 2 - 2) / 2) * Real.exp (-(ν ^ 2 / 2))) := by ring
    _ = Real.sqrt 2 * Real.exp (-1) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Elementary bound for `ν ≥ √2`: `(ν² - 1) * exp (-ν² / 2) ≤ (5 / 4) * exp (-1)`. -/
private lemma sq_sub_one_mul_exp_le_of_sqrt_two_le {ν : ℝ} (hν : Real.sqrt 2 ≤ ν) :
    (ν ^ 2 - 1) * Real.exp (-(ν ^ 2 / 2)) ≤ (5 / 4 : ℝ) * Real.exp (-1) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set u := (ν ^ 2 - 2) / 2
  have hu : 0 ≤ u := by
    have hν2 : 2 ≤ ν ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    dsimp only [u]; linarith
  have hpoly : ν ^ 2 - 1 ≤ (5 / 4 : ℝ) * (1 + u + u ^ 2 / 2) := by
    have hquad : 0 ≤ (5 : ℝ) * u ^ 2 - 6 * u + 2 := by
      have : (5 : ℝ) * u ^ 2 - 6 * u + 2 = 5 * (u - 3 / 5) ^ 2 + 1 / 5 := by ring
      linarith [sq_nonneg (u - 3 / 5)]
    have hνeq : ν ^ 2 - 1 = 1 + 2 * u := by dsimp only [u]; ring
    linarith
  have hexp_u : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hu 3
  have hexp_eq : Real.exp u * Real.exp (-(ν ^ 2 / 2)) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  calc
    (ν ^ 2 - 1) * Real.exp (-(ν ^ 2 / 2))
      ≤ ((5 / 4 : ℝ) * Real.exp u) * Real.exp (-(ν ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right
          (hpoly.trans (mul_le_mul_of_nonneg_left hexp_u (by norm_num)))
          (Real.exp_pos _).le
    _ = (5 / 4 : ℝ) * (Real.exp u * Real.exp (-(ν ^ 2 / 2))) := by ring
    _ = (5 / 4 : ℝ) * Real.exp (-1) := by rw [hexp_eq]

private lemma exp_neg_one_lt : Real.exp (-1) < 1 / 2.7 := by
  rw [Real.exp_neg, one_div, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  have h : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  linarith

private lemma exp_neg_half_gt : (0.606 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hupper : Real.exp (1 / 2 : ℝ) < 1.65 := by
    have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < (1.65 : ℝ) ^ 2 := by
      have : Real.exp 1 < 2.7225 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [hsq]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  norm_num at *
  linarith

/-- Sharp per-point inequality for the last `n_x d` rows of `K̃_∇` (exact `Prop_urb` summand):
for `d ≥ 1`, `p : Fin d`, and `w : Fin d → ℝ` with `w ≥ 0`,
`(w p + |1 - (w p)²| + w p * ∑ j ≠ p, w j) * exp (-(1/2) * ∑ j, (w j)²) < uGFactor d`. -/
theorem grad_row_term_lt_uGFactor {d : ℕ} (hd : 1 ≤ d) (p : Fin d) {w : Fin d → ℝ}
    (hw : ∀ j, 0 ≤ w j) :
    (w p + |1 - (w p) ^ 2| + w p * ∑ j ∈ Finset.univ.erase p, w j) *
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) < uGFactor d := by
  set ν := w p
  have hν : 0 ≤ ν := hw p
  have hsplit : ∑ j : Fin d, (w j) ^ 2 = ν ^ 2 + ∑ j ∈ Finset.univ.erase p, (w j) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  set S := ∑ j ∈ Finset.univ.erase p, w j
  set R2 := ∑ j ∈ Finset.univ.erase p, (w j) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hw j
  have hR2 : 0 ≤ R2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hcard : (Finset.univ.erase p : Finset (Fin d)).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
  have hcs_sq : S ^ 2 ≤ ((d : ℝ) - 1) * R2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase p) (f := w)
    rw [hcard, Nat.cast_sub hd, Nat.cast_one] at h
    exact h
  have hcs : S ≤ Real.sqrt ((d : ℝ) - 1) * Real.sqrt R2 := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith), Real.sq_sqrt hR2]
    exact hcs_sq
  have hexp_split : Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) =
      Real.exp (-(ν ^ 2 / 2)) * Real.exp (-(R2 / 2)) := by
    rw [hsplit, ← Real.exp_add]; congr 2; ring
  rcases le_or_gt ν (Real.sqrt 2) with hle | hgt
  · have habs_le : |1 - ν ^ 2| ≤ 1 := by
      rw [abs_le]
      have hsq2 : ν ^ 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      constructor <;> nlinarith [sq_nonneg ν]
    rcases eq_or_lt_of_le hν with hν0 | hνpos
    · have hLHS : (ν + |1 - ν ^ 2| + ν * S) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) =
          Real.exp (-(R2 / 2)) := by
        rw [hexp_split, ← hν0]; norm_num
      rw [hLHS]
      have hexp1 : Real.exp (-(R2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact lt_of_le_of_lt hexp1 (one_lt_uGFactor hd)
    · rcases eq_or_lt_of_le hd with rfl | hd2
      · have hempty : (Finset.univ.erase p : Finset (Fin 1)) = ∅ := by
          ext q; fin_cases p; fin_cases q; simp
        have hS0 : S = 0 := by simp only [S, hempty, Finset.sum_empty]
        have hR20 : R2 = 0 := by simp only [R2, hempty, Finset.sum_empty]
        have hexp_eq : Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin 1, (w j) ^ 2) =
            Real.exp (-(ν ^ 2 / 2)) := by
          rw [hexp_split, hR20]; norm_num
        rw [hS0, mul_zero, add_zero, hexp_eq]
        rcases eq_or_lt_of_le hle with hνeq | hν_lt
        · have hopt_lt : optRadius 1 < Real.sqrt 2 :=
            lt_trans (optRadius_lt_one one_pos) (by rw [Real.lt_sqrt zero_le_one]; norm_num)
          have h1 : (ν + |1 - ν ^ 2|) * Real.exp (-(ν ^ 2 / 2)) =
              (1 + 1 * ν) * Real.exp (-(ν ^ 2 / 2)) := by
            have hsq2 : ν ^ 2 = 2 := by rw [hνeq, Real.sq_sqrt (by norm_num)]
            rw [hsq2]; norm_num; ring
          have hne_opt : ν ≠ optRadius 1 := by rw [hνeq]; exact hopt_lt.ne.symm
          have h2 := one_add_mul_exp_lt_of_ne (c := 1) one_pos hν hne_opt
          have heq : (1 + 1 * optRadius 1) * Real.exp (-((optRadius 1) ^ 2 / 2)) = uGFactor 1 := by
            simpa using one_add_sqrt_mul_optRadius_exp (d := 1) le_rfl
          exact h1 ▸ (h2.trans_eq heq)
        · have habs_lt : |1 - ν ^ 2| < 1 := by
            rw [abs_lt]
            have hsq2 : ν ^ 2 < 2 := by
              have hsq_r : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              nlinarith [Real.sqrt_nonneg 2]
            exact ⟨by linarith, by nlinarith [sq_pos_of_pos hνpos]⟩
          have hstep : (ν + |1 - ν ^ 2|) * Real.exp (-(ν ^ 2 / 2)) <
              (1 + 1 * ν) * Real.exp (-(ν ^ 2 / 2)) :=
            mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
          have hle1 : (1 + 1 * ν) * Real.exp (-(ν ^ 2 / 2)) ≤ uGFactor 1 := by
            simpa [g1_def, add_comm] using g1_d1_le_uGFactor hν 0
          exact lt_of_lt_of_le hstep hle1
      · obtain ⟨α, hα, hle_g1⟩ := exists_urb_max_le_g1 hd p hν hw
        have hle_urb : (ν + |1 - ν ^ 2| + ν * S) *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) ≤
            (1 + ν * (1 + S)) * Real.exp (-(1 / 2 : ℝ) * (ν ^ 2 + R2)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        exact lt_of_le_of_lt (hle_urb.trans hle_g1) (g1_lt_uGFactor_of_two_le hd2 hν hα)
  · have hν2 : 2 < ν ^ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have habs_eq : |1 - ν ^ 2| = ν ^ 2 - 1 := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hnu_bound : ν * Real.exp (-(ν ^ 2 / 2)) ≤ Real.sqrt 2 * Real.exp (-1) :=
      mul_exp_neg_sq_div_two_le_of_sqrt_two_le hgt.le
    have hsq_bound : (ν ^ 2 - 1) * Real.exp (-(ν ^ 2 / 2)) ≤ (5 / 4 : ℝ) * Real.exp (-1) :=
      sq_sub_one_mul_exp_le_of_sqrt_two_le hgt.le
    have hR_bound : Real.sqrt R2 * Real.exp (-(R2 / 2)) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      simpa [Real.sq_sqrt hR2] using mul_exp_neg_sq_div_two_le (Real.sqrt_nonneg R2)
    have hexpR_le : Real.exp (-(R2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsqrt2_lt : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hLHS_ub :
        (ν + |1 - ν ^ 2| + ν * S) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) ≤
          (Real.sqrt 2 + 5 / 4) * Real.exp (-1) +
            Real.sqrt 2 * Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) * Real.sqrt ((d : ℝ) - 1) := by
      rw [habs_eq, hexp_split]
      have h1 : (ν + (ν ^ 2 - 1)) * (Real.exp (-(ν ^ 2 / 2)) * Real.exp (-(R2 / 2))) ≤
          (Real.sqrt 2 + 5 / 4) * Real.exp (-1) := by
        have hsum_nu : (ν + (ν ^ 2 - 1)) * Real.exp (-(ν ^ 2 / 2)) ≤
            (Real.sqrt 2 + 5 / 4) * Real.exp (-1) := by linarith
        have hsum_nn : 0 ≤ (ν + (ν ^ 2 - 1)) * Real.exp (-(ν ^ 2 / 2)) :=
          mul_nonneg (by linarith) (Real.exp_pos _).le
        calc
          (ν + (ν ^ 2 - 1)) * (Real.exp (-(ν ^ 2 / 2)) * Real.exp (-(R2 / 2)))
            = ((ν + (ν ^ 2 - 1)) * Real.exp (-(ν ^ 2 / 2))) * Real.exp (-(R2 / 2)) := by ring
          _ ≤ ((ν + (ν ^ 2 - 1)) * Real.exp (-(ν ^ 2 / 2))) * 1 :=
              mul_le_mul_of_nonneg_left hexpR_le hsum_nn
          _ ≤ (Real.sqrt 2 + 5 / 4) * Real.exp (-1) := by linarith
      have h2 : (ν * S) * (Real.exp (-(ν ^ 2 / 2)) * Real.exp (-(R2 / 2))) ≤
          Real.sqrt 2 * Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) * Real.sqrt ((d : ℝ) - 1) := by
        have hS1 : S * Real.exp (-(R2 / 2)) ≤
            Real.sqrt ((d : ℝ) - 1) * Real.exp (-(1 / 2 : ℝ)) := by
          calc
            S * Real.exp (-(R2 / 2))
              ≤ (Real.sqrt ((d : ℝ) - 1) * Real.sqrt R2) * Real.exp (-(R2 / 2)) :=
                mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
            _ = Real.sqrt ((d : ℝ) - 1) * (Real.sqrt R2 * Real.exp (-(R2 / 2))) := by ring
            _ ≤ Real.sqrt ((d : ℝ) - 1) * Real.exp (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hR_bound (Real.sqrt_nonneg _)
        calc
          (ν * S) * (Real.exp (-(ν ^ 2 / 2)) * Real.exp (-(R2 / 2)))
            = (ν * Real.exp (-(ν ^ 2 / 2))) * (S * Real.exp (-(R2 / 2))) := by ring
          _ ≤ (Real.sqrt 2 * Real.exp (-1)) *
                (Real.sqrt ((d : ℝ) - 1) * Real.exp (-(1 / 2 : ℝ))) :=
              mul_le_mul hnu_bound hS1 (mul_nonneg hS (Real.exp_pos _).le) (by positivity)
          _ = Real.sqrt 2 * Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) *
                Real.sqrt ((d : ℝ) - 1) := by ring
      linarith
    rcases eq_or_lt_of_le hd with rfl | hd2
    · have hconst : (Real.sqrt 2 + 5 / 4) * Real.exp (-1) < 1 := by
        have h1 : Real.exp (-1) < 1 / 2.7 := exp_neg_one_lt
        have hepos : 0 < Real.exp (-1) := Real.exp_pos (-1)
        calc
          (Real.sqrt 2 + 5 / 4) * Real.exp (-1) ≤ (1.42 + 5 / 4) * Real.exp (-1) := by gcongr
          _ < (1.42 + 5 / 4) * (1 / 2.7) := by gcongr
          _ < 1 := by norm_num
      have hLHS_lt1 : (ν + |1 - ν ^ 2| + ν * S) *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin 1, (w j) ^ 2) < 1 := by
        have hzero : Real.sqrt (((1 : ℕ) : ℝ) - 1) = 0 := by norm_num
        rw [hzero, mul_zero, add_zero] at hLHS_ub
        exact lt_of_le_of_lt hLHS_ub hconst
      exact lt_trans hLHS_lt1 (one_lt_uGFactor le_rfl)
    · have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
      have hg3_le : (1 + Real.sqrt (d : ℝ)) * Real.exp (-(1 / 2 : ℝ)) ≤ uGFactor d := by
        have h := one_add_mul_exp_le hsd_pos zero_le_one
        rw [one_add_sqrt_mul_optRadius_exp hd] at h
        simpa [add_comm] using h
      have hsd1_le : Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsd_ge2 : Real.sqrt 2 ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hd2)
      have hcoeff : Real.sqrt 2 * Real.exp (-1) < 0.53 := by
        have h1 : Real.exp (-1) < 1 / 2.7 := exp_neg_one_lt
        have hepos : 0 < Real.exp (-1) := Real.exp_pos (-1)
        calc
          Real.sqrt 2 * Real.exp (-1) ≤ 1.42 * Real.exp (-1) := by gcongr
          _ < 1.42 * (1 / 2.7) := by gcongr
          _ < 0.53 := by norm_num
      have hconst : (Real.sqrt 2 + 5 / 4) * Real.exp (-1) < 0.99 := by
        have h1 : Real.exp (-1) < 1 / 2.7 := exp_neg_one_lt
        have hepos : 0 < Real.exp (-1) := Real.exp_pos (-1)
        calc
          (Real.sqrt 2 + 5 / 4) * Real.exp (-1) ≤ (1.42 + 5 / 4) * Real.exp (-1) := by gcongr
          _ < (1.42 + 5 / 4) * (1 / 2.7) := by gcongr
          _ < 0.99 := by norm_num
      have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hgap : (Real.sqrt 2 + 5 / 4) * Real.exp (-1) +
          Real.sqrt 2 * Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) * Real.sqrt ((d : ℝ) - 1) <
          (1 + Real.sqrt (d : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
        have he1 : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
        have hmul1 : Real.sqrt 2 * Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) *
            Real.sqrt ((d : ℝ) - 1) ≤
            0.53 * Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (d : ℝ) := by
          have hA : Real.sqrt 2 * Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) ≤
              0.53 * Real.exp (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hcoeff.le he1.le
          exact mul_le_mul hA hsd1_le (Real.sqrt_nonneg _) (by positivity)
        have hnum : (0.99 : ℝ) < (1 + 0.47 * 1.41) * 0.606 := by norm_num
        have hmul2 : (0.99 : ℝ) < (1 + 0.47 * Real.sqrt (d : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
          have h1 : 1 + 0.47 * (1.41 : ℝ) < 1 + 0.47 * Real.sqrt (d : ℝ) := by
            gcongr; linarith
          calc
            (0.99 : ℝ) < (1 + 0.47 * 1.41) * 0.606 := hnum
            _ ≤ (1 + 0.47 * Real.sqrt (d : ℝ)) * 0.606 := by gcongr
            _ < (1 + 0.47 * Real.sqrt (d : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
              gcongr; exact exp_neg_half_gt
        have hexpand : (1 + Real.sqrt (d : ℝ)) * Real.exp (-(1 / 2 : ℝ)) =
            (1 + 0.47 * Real.sqrt (d : ℝ)) * Real.exp (-(1 / 2 : ℝ)) +
              0.53 * Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (d : ℝ) := by ring
        linarith
      exact lt_of_lt_of_le (hLHS_ub.trans_lt hgap) hg3_le

end PropUrbCore

/-! ### Asymptotic `O(n_x √d)` scaling (`Lem_trend_etaKgtil`) -/

section AsymptoticScaling

/-- Strict antitonicity of the `u_G` exponent `x ↦ -(1 + 2x - √(1 + 4x)) / (4x)` on `[1, ∞)`
(`Lem_trend_etaKgtil`). -/
theorem strictAntiOn_uGExponent :
    StrictAntiOn (fun x : ℝ ↦ -(1 + 2 * x - Real.sqrt (1 + 4 * x)) / (4 * x)) (Set.Ici 1) := by
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 + 2 * t - Real.sqrt (1 + 4 * t)) / (4 * t))
        ((Real.sqrt (1 + 4 * x) - 1 - 2 * x) / (4 * x ^ 2 * Real.sqrt (1 + 4 * x))) x := by
    intro x hx
    rw [Set.mem_Ici] at hx
    have hx_pos : 0 < x := by linarith
    have h4x_ne : 4 * x ≠ 0 := by positivity
    have hrad_pos : 0 < 1 + 4 * x := by linarith
    have hs_pos : 0 < Real.sqrt (1 + 4 * x) := Real.sqrt_pos.mpr hrad_pos
    have hs_sq : (Real.sqrt (1 + 4 * x)) ^ 2 = 1 + 4 * x := Real.sq_sqrt hrad_pos.le
    have hlin4 : HasDerivAt (fun t : ℝ ↦ 1 + 4 * t) 4 x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 4)).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 4 * t))
        (4 / (2 * Real.sqrt (1 + 4 * x))) x :=
      ((Real.hasDerivAt_sqrt hrad_pos.ne').comp x hlin4).congr_deriv (by ring)
    have hlin2 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun t : ℝ ↦ -(1 + 2 * t - Real.sqrt (1 + 4 * t)))
        (-(2 - 4 / (2 * Real.sqrt (1 + 4 * x)))) x := (hlin2.sub hsqrt).neg
    have hden : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x :=
      ((hasDerivAt_id x).const_mul 4).congr_deriv (by ring)
    refine (hnum.div hden h4x_ne).congr_deriv ?_
    have hden1 : 4 * x ^ 2 * Real.sqrt (1 + 4 * x) ≠ 0 := by positivity
    field_simp [h4x_ne, hs_pos.ne', hden1]
    nlinarith [hs_sq]
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
  · refine ContinuousOn.div ?_ (Continuous.continuousOn (by fun_prop)) ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro x hx
      rw [Set.mem_Ici] at hx
      positivity
  · intro x hx
    have hx1 : 1 ≤ x := interior_subset hx
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < Real.sqrt (1 + 4 * x) := Real.sqrt_pos.mpr (by linarith)
    rw [(hderiv x hx1).deriv]
    have hnum_neg : Real.sqrt (1 + 4 * x) - 1 - 2 * x < 0 := by
      have hlt : Real.sqrt (1 + 4 * x) < 1 + 2 * x := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith
      linarith
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)

/-- **Exponent bound (`Lem_trend_etaKgtil` helper)**: for `d ≥ 1`,
`-(1 + 2d - √(1 + 4d)) / (4d) ≤ -(3 - √5) / 4` (with equality at `d = 1`). -/
theorem exponent_le_d1 {d : ℕ} (hd : 1 ≤ d) :
    -(1 + 2 * (d : ℝ) - Real.sqrt (1 + 4 * (d : ℝ))) / (4 * (d : ℝ)) ≤
      -(3 - Real.sqrt 5) / 4 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have h := strictAntiOn_uGExponent.antitoneOn Set.self_mem_Ici hd1 hd1
  have h1 : -(1 + 2 * (1 : ℝ) - Real.sqrt (1 + 4 * 1)) / (4 * 1) = -(3 - Real.sqrt 5) / 4 := by
    norm_num
  exact h.trans_eq h1

/-- Per-point factor upper bound for `Lem_trend_etaKgtil`: for all `d ≥ 1`,
`uGFactor d < (1 + √d) * exp (-(3 - √5) / 4)`. -/
theorem uGFactor_lt_sqrt_bound {d : ℕ} (hd : 1 ≤ d) :
    uGFactor d < (1 + Real.sqrt (d : ℝ)) * Real.exp (-(3 - Real.sqrt 5) / 4) := by
  rw [uGFactor_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpref_lt : (1 + Real.sqrt (1 + 4 * (d : ℝ))) / 2 < 1 + Real.sqrt (d : ℝ) := by
    have hsubadd : Real.sqrt (1 + 4 * (d : ℝ)) < 1 + 2 * Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      nlinarith [hsq]
    linarith
  have hexp_le : Real.exp (-(1 + 2 * (d : ℝ) - Real.sqrt (1 + 4 * (d : ℝ))) / (4 * (d : ℝ))) ≤
      Real.exp (-(3 - Real.sqrt 5) / 4) :=
    Real.exp_le_exp.mpr (exponent_le_d1 hd)
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hpref_lt hexp_le (by positivity) (Real.exp_pos _)

/-- **Lemma `Lem_trend_etaKgtil` (strict form)**: for `n_x ≥ 2`, `d ≥ 1`, and `κ_max > 1`,
`η_{K̃_∇}(n_x, d, κ_max) < (1 + (n_x - 1) (1 + √d) exp (-(3 - √5) / 4)) / (κ_max - 1)`,
establishing `η_{K̃_∇}(n_x, d) = O(n_x √d)`. -/
theorem etaKgtil_lt_sqrt_bound {n_x d : ℕ} (hn : 2 ≤ n_x) (hd : 1 ≤ d) {κ_max : ℝ}
    (hκ : 1 < κ_max) :
    etaKgtil n_x d κ_max <
      (1 + ((n_x : ℝ) - 1) * (1 + Real.sqrt (d : ℝ)) * Real.exp (-(3 - Real.sqrt 5) / 4)) /
        (κ_max - 1) := by
  rw [etaKgtil_def, uG_def]
  have hn_pos : (0 : ℝ) < (n_x : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n_x : ℝ) := by exact_mod_cast hn
    linarith
  refine div_lt_div_of_pos_right ?_ (sub_pos.mpr hκ)
  have hmul := mul_lt_mul_of_pos_left (uGFactor_lt_sqrt_bound hd) hn_pos
  linarith

/-- **Lemma `Lem_trend_etaKgtil` (non-strict form)**: for `n_x ≥ 1`, `d ≥ 1`, and `κ_max > 1`,
`η_{K̃_∇}(n_x, d, κ_max) ≤ (1 + (n_x - 1) (1 + √d) exp (-(3 - √5) / 4)) / (κ_max - 1)`,
with equality at `n_x = 1`. -/
theorem etaKgtil_le_sqrt_bound {n_x d : ℕ} (hn : 1 ≤ n_x) (hd : 1 ≤ d) {κ_max : ℝ}
    (hκ : 1 < κ_max) :
    etaKgtil n_x d κ_max ≤
      (1 + ((n_x : ℝ) - 1) * (1 + Real.sqrt (d : ℝ)) * Real.exp (-(3 - Real.sqrt 5) / 4)) /
        (κ_max - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [etaKgtil_def, uG_def]
  · exact (etaKgtil_lt_sqrt_bound hn2 hd hκ).le

end AsymptoticScaling

end Papers.arxiv_2307_05855
