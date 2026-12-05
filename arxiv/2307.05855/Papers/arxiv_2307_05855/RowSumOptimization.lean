module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Off-Diagonal Row-Sum Optimization and Core Appendix A Lemmas

This module defines the `u_G` / `eta_{K̃_∇}` constants from Equation `Eq_ub_Kgtil_G` and Equation
`Eq_etaKgtil`, proves the multivariate row-sum optimization bound for Proposition `Prop_ura`, and
establishes the Appendix A auxiliary functions and first four lemmas (`Lem_g1_max_d1`,
`Lem_g2_geq_g1`, `Lem_ub_h1`, `Lem_ub_h2`).

## Main declarations

- `Papers.arxiv_2307_05855.uGFactor`, `Papers.arxiv_2307_05855.uG`,
  `Papers.arxiv_2307_05855.etaKgtil`.
- `Papers.arxiv_2307_05855.one_add_sum_mul_exp_le_uGFactor`,
  `Papers.arxiv_2307_05855.one_add_sum_mul_exp_eq_uGFactor_at_opt`,
  `Papers.arxiv_2307_05855.one_lt_uGFactor`.
- `Papers.arxiv_2307_05855.g1`, `Papers.arxiv_2307_05855.h1`,
  `Papers.arxiv_2307_05855.h2`, `Papers.arxiv_2307_05855.g2`,
  `Papers.arxiv_2307_05855.h3`, `Papers.arxiv_2307_05855.g3`,
  `Papers.arxiv_2307_05855.g4`.
- `Papers.arxiv_2307_05855.g1_d1_le_uGFactor`,
  `Papers.arxiv_2307_05855.g1_d1_eq_uGFactor_at_opt`,
  `Papers.arxiv_2307_05855.g1_le_g2`, `Papers.arxiv_2307_05855.sqrt_h1_le_h3`,
  `Papers.arxiv_2307_05855.continuous_h3`, `Papers.arxiv_2307_05855.h2_neg_of_pos`,
  `Papers.arxiv_2307_05855.strictAntiOn_h2`, `Papers.arxiv_2307_05855.tendsto_h2_zero`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - `Eq_ub_Kgtil_G` (l. 402), `Prop_ura` optimization step (l. 415–438), `Eq_etaKgtil` (l. 452).
  - `Eq_urb_g1` (l. 761), `Lem_g1_max_d1` / `Eq_urb_d1` (l. 767–794), `Lem_g2_geq_g1` /
    `Eq_urb_g2`–`Eq_urb_h2` (l. 798–828), `Lem_ub_h1` / `Eq_urb_h3` (l. 832–874),
    `Lem_ub_h2` / `Eq_max_exp_fun` (l. 876–918), `Eq_urb_g3` (l. 932).

## Formalization Notes

- In `Lem_g1_max_d1` (`Eq_urb_d1`, l. 771), the RHS omits the factor `1 / 2`.
- In `Lem_g2_geq_g1` and `Lem_ub_h2`, `h₂(ν; d)` has `4 ν² (d - 1)` in the denominator, so
  `d ≥ 2` and `ν > 0` are required (with right-hand limit `lim_{ν → 0⁺} h₂(ν; d) = 0`).
- See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2307_05855

/-! ### Core scalar definitions: `uGFactor`, `uG`, `etaKgtil` -/

section CoreBounds

/-- Dimension-dependent per-point factor in `Eq_ub_Kgtil_G`:
`uGFactor d = ((1 + √(1 + 4d)) / 2) * exp (-(1 + 2d - √(1 + 4d)) / (4d))`. -/
noncomputable def uGFactor (d : ℕ) : ℝ :=
  ((1 + Real.sqrt (1 + 4 * (d : ℝ))) / 2) *
    Real.exp (-(1 + 2 * (d : ℝ) - Real.sqrt (1 + 4 * (d : ℝ))) / (4 * (d : ℝ)))

/-- Definitional expansion of `uGFactor`. -/
theorem uGFactor_def (d : ℕ) :
    uGFactor d = ((1 + Real.sqrt (1 + 4 * (d : ℝ))) / 2) *
      Real.exp (-(1 + 2 * (d : ℝ) - Real.sqrt (1 + 4 * (d : ℝ))) / (4 * (d : ℝ))) := by
  rfl

/-- Off-diagonal row-sum upper bound `u_G(n_x, d) = (n_x - 1) * uGFactor d` (`Eq_ub_Kgtil_G`). -/
noncomputable def uG (n_x d : ℕ) : ℝ :=
  ((n_x : ℝ) - 1) * uGFactor d

/-- Definitional expansion of `uG`. -/
theorem uG_def (n_x d : ℕ) : uG n_x d = ((n_x : ℝ) - 1) * uGFactor d := by rfl

/-- Optimal `O(n_x √d)` nugget for `K̃_∇` (`Eq_etaKgtil`):
`η_{K̃_∇}(n_x, d, κ_max) = (1 + u_G(n_x, d)) / (κ_max - 1)`. -/
noncomputable def etaKgtil (n_x d : ℕ) (κ_max : ℝ) : ℝ :=
  (1 + uG n_x d) / (κ_max - 1)

/-- Definitional expansion of `etaKgtil`. -/
theorem etaKgtil_def (n_x d : ℕ) (κ_max : ℝ) :
    etaKgtil n_x d κ_max = (1 + uG n_x d) / (κ_max - 1) := by
  rfl

/-- `uGFactor d` is strictly positive for every `d`. -/
theorem uGFactor_pos (d : ℕ) : 0 < uGFactor d := by
  rw [uGFactor_def]
  have hsq : 0 ≤ Real.sqrt (1 + 4 * (d : ℝ)) := Real.sqrt_nonneg _
  exact mul_pos (by linarith) (Real.exp_pos _)

/-- `uG n_x d ≥ 0` for `n_x ≥ 1`. -/
theorem uG_nonneg {n_x : ℕ} (hn : 1 ≤ n_x) (d : ℕ) : 0 ≤ uG n_x d := by
  rw [uG_def]
  have h1 : (1 : ℝ) ≤ (n_x : ℝ) := Nat.one_le_cast.mpr hn
  exact mul_nonneg (by linarith) (uGFactor_pos d).le

/-- `etaKgtil n_x d κ_max > 0` for `n_x ≥ 1` and `κ_max > 1`. -/
theorem etaKgtil_pos {n_x : ℕ} (hn : 1 ≤ n_x) (d : ℕ) {κ_max : ℝ} (hκ : 1 < κ_max) :
    0 < etaKgtil n_x d κ_max := by
  rw [etaKgtil_def]
  exact div_pos (by linarith [uG_nonneg hn d]) (sub_pos.mpr hκ)

/-- Value of `uGFactor 1 = ((1 + √5) / 2) * exp (-(3 - √5) / 4)`. -/
theorem uGFactor_one :
    uGFactor 1 = ((1 + Real.sqrt 5) / 2) * Real.exp (-(3 - Real.sqrt 5) / 4) := by
  rw [uGFactor_def]
  norm_num

/-! ### 1D optimization core: maximizing `(1 + c r) * exp (-r² / 2)` for `c > 0` -/

/-- Optimal point `r*(c) = (-1 + √(1 + 4 c²)) / (2 c)` maximizing `(1 + c r) exp(-r² / 2)`. -/
noncomputable def optRadius (c : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 4 * c ^ 2)) / (2 * c)

/-- Definitional expansion of `optRadius`. -/
theorem optRadius_def (c : ℝ) :
    optRadius c = (-1 + Real.sqrt (1 + 4 * c ^ 2)) / (2 * c) := by
  rfl

theorem optRadius_pos {c : ℝ} (hc : 0 < c) : 0 < optRadius c := by
  rw [optRadius_def]
  have h1 : (1 : ℝ) < Real.sqrt (1 + 4 * c ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith
  exact div_pos (by linarith) (by linarith)

private lemma optRadius_quad {c : ℝ} (hc : 0 < c) :
    c * (optRadius c) ^ 2 + optRadius c - c = 0 := by
  rw [optRadius_def]
  have hsq_p : (Real.sqrt (1 + 4 * c ^ 2)) ^ 2 = 1 + 4 * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hnum : c * (-1 + Real.sqrt (1 + 4 * c ^ 2)) ^ 2 +
      (-1 + Real.sqrt (1 + 4 * c ^ 2)) * (2 * c) - c * (2 * c) ^ 2 = 0 := by
    linear_combination c * hsq_p
  calc
    c * ((-1 + Real.sqrt (1 + 4 * c ^ 2)) / (2 * c)) ^ 2 +
        (-1 + Real.sqrt (1 + 4 * c ^ 2)) / (2 * c) - c
      = (c * (-1 + Real.sqrt (1 + 4 * c ^ 2)) ^ 2 +
          (-1 + Real.sqrt (1 + 4 * c ^ 2)) * (2 * c) - c * (2 * c) ^ 2) / (2 * c) ^ 2 := by
        field_simp [hc.ne']
    _ = 0 / (2 * c) ^ 2 := by rw [hnum]
    _ = 0 := zero_div _

private lemma one_add_mul_optRadius {c : ℝ} (hc : 0 < c) :
    1 + c * optRadius c = (1 + Real.sqrt (1 + 4 * c ^ 2)) / 2 := by
  rw [optRadius_def]
  field_simp [hc.ne']
  ring

private lemma optRadius_sq_div_two {c : ℝ} (hc : 0 < c) :
    (optRadius c) ^ 2 / 2 = (1 + 2 * c ^ 2 - Real.sqrt (1 + 4 * c ^ 2)) / (4 * c ^ 2) := by
  rw [optRadius_def]
  have hsq : (Real.sqrt (1 + 4 * c ^ 2)) ^ 2 = 1 + 4 * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  field_simp [hc.ne']
  nlinarith [hsq]

/-- Exact maximum of `f(r) = (1 + c r) * exp (-r² / 2)` on `r ≥ 0` for `c > 0`, attained uniquely
at `r = optRadius c`. -/
theorem one_add_mul_exp_le {c r : ℝ} (hc : 0 < c) (_hr : 0 ≤ r) :
    (1 + c * r) * Real.exp (-(r ^ 2 / 2)) ≤
      (1 + c * optRadius c) * Real.exp (-((optRadius c) ^ 2 / 2)) := by
  set r₀ := optRadius c
  have hr₀ : 0 < r₀ := optRadius_pos hc
  have hquad : c * r₀ ^ 2 + r₀ - c = 0 := optRadius_quad hc
  have hpos₀ : 0 < 1 + c * r₀ := by positivity
  have hrel : (1 + c * r) / (1 + c * r₀) ≤ Real.exp ((r ^ 2 - r₀ ^ 2) / 2) := by
    have hlin : (1 + c * r) / (1 + c * r₀) = 1 + r₀ * (r - r₀) := by
      have h1 : c = r₀ * (1 + c * r₀) := by nlinarith [hquad]
      have hne : 1 + c * r₀ ≠ 0 := hpos₀.ne'
      field_simp [hne]
      nlinarith [h1]
    rw [hlin]
    have hstep1 : 1 + r₀ * (r - r₀) ≤ Real.exp (r₀ * (r - r₀)) := by
      linarith [Real.add_one_le_exp (r₀ * (r - r₀))]
    have hstep2 : r₀ * (r - r₀) ≤ (r ^ 2 - r₀ ^ 2) / 2 := by
      nlinarith [sq_nonneg (r - r₀)]
    exact hstep1.trans (Real.exp_le_exp.mpr hstep2)
  have hmul := (div_le_iff₀ hpos₀).mp hrel
  calc
    (1 + c * r) * Real.exp (-(r ^ 2 / 2))
      ≤ (Real.exp ((r ^ 2 - r₀ ^ 2) / 2) * (1 + c * r₀)) * Real.exp (-(r ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (1 + c * r₀) * (Real.exp ((r ^ 2 - r₀ ^ 2) / 2) * Real.exp (-(r ^ 2 / 2))) := by ring
    _ = (1 + c * r₀) * Real.exp (-(r₀ ^ 2 / 2)) := by
        rw [← Real.exp_add]
        congr 2; ring

/-- Strict inequality in `one_add_mul_exp_le` whenever `r ≠ optRadius c`. -/
theorem one_add_mul_exp_lt_of_ne {c r : ℝ} (hc : 0 < c) (_hr : 0 ≤ r)
    (hne : r ≠ optRadius c) :
    (1 + c * r) * Real.exp (-(r ^ 2 / 2)) <
      (1 + c * optRadius c) * Real.exp (-((optRadius c) ^ 2 / 2)) := by
  set r₀ := optRadius c
  have hr₀ : 0 < r₀ := optRadius_pos hc
  have hquad : c * r₀ ^ 2 + r₀ - c = 0 := optRadius_quad hc
  have hpos₀ : 0 < 1 + c * r₀ := by positivity
  have hrel : (1 + c * r) / (1 + c * r₀) < Real.exp ((r ^ 2 - r₀ ^ 2) / 2) := by
    have hlin : (1 + c * r) / (1 + c * r₀) = 1 + r₀ * (r - r₀) := by
      have h1 : c = r₀ * (1 + c * r₀) := by nlinarith [hquad]
      have hne0 : 1 + c * r₀ ≠ 0 := hpos₀.ne'
      field_simp [hne0]
      nlinarith [h1]
    rw [hlin]
    have hstep1 : 1 + r₀ * (r - r₀) ≤ Real.exp (r₀ * (r - r₀)) := by
      linarith [Real.add_one_le_exp (r₀ * (r - r₀))]
    have hstep2 : r₀ * (r - r₀) < (r ^ 2 - r₀ ^ 2) / 2 := by
      have hsq : 0 < (r - r₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
    exact lt_of_le_of_lt hstep1 (Real.exp_lt_exp.mpr hstep2)
  have hmul := (div_lt_iff₀ hpos₀).mp hrel
  calc
    (1 + c * r) * Real.exp (-(r ^ 2 / 2))
      < (Real.exp ((r ^ 2 - r₀ ^ 2) / 2) * (1 + c * r₀)) * Real.exp (-(r ^ 2 / 2)) :=
        mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
    _ = (1 + c * r₀) * (Real.exp ((r ^ 2 - r₀ ^ 2) / 2) * Real.exp (-(r ^ 2 / 2))) := by ring
    _ = (1 + c * r₀) * Real.exp (-(r₀ ^ 2 / 2)) := by
        rw [← Real.exp_add]
        congr 2; ring

/-- Evaluating `(1 + √d * r) * exp (-r² / 2)` at `r = optRadius √d` gives `uGFactor d`. -/
theorem one_add_sqrt_mul_optRadius_exp {d : ℕ} (hd : 1 ≤ d) :
    (1 + Real.sqrt (d : ℝ) * optRadius (Real.sqrt (d : ℝ))) *
      Real.exp (-((optRadius (Real.sqrt (d : ℝ))) ^ 2 / 2)) = uGFactor d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hdpos.le
  rw [one_add_mul_optRadius hsqpos, optRadius_sq_div_two hsqpos, hsq, uGFactor_def]
  congr 2
  ring

/-- **Multivariate inequality for `Prop_ura`**: for `d ≥ 1` and any nonnegative vector
`w : Fin d → ℝ`, `(1 + ∑ j, w j) * exp (-(1/2) * ∑ j, (w j)²) ≤ uGFactor d`. -/
theorem one_add_sum_mul_exp_le_uGFactor {d : ℕ} (hd : 1 ≤ d) {w : Fin d → ℝ}
    (hw : ∀ j, 0 ≤ w j) :
    (1 + ∑ j : Fin d, w j) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) ≤ uGFactor d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  set r := Real.sqrt (∑ j : Fin d, (w j) ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsum_nn : 0 ≤ ∑ j : Fin d, (w j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hr_sq : r ^ 2 = ∑ j : Fin d, (w j) ^ 2 := Real.sq_sqrt hsum_nn
  have hsum_w : 0 ≤ ∑ j : Fin d, w j := Finset.sum_nonneg fun j _ ↦ hw j
  have hcs : (∑ j : Fin d, w j) ≤ Real.sqrt (d : ℝ) * r := by
    have hcs_sq : (∑ j : Fin d, w j) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, (w j) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
      simpa using h
    have habs : |∑ j : Fin d, w j| ≤ |Real.sqrt (d : ℝ) * r| := by
      rw [← sq_le_sq, mul_pow, Real.sq_sqrt hdpos.le, hr_sq]
      exact hcs_sq
    rwa [abs_of_nonneg hsum_w, abs_of_nonneg (mul_nonneg hsqpos.le hr)] at habs
  have hexp : -(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2 = -(r ^ 2 / 2) := by
    rw [hr_sq]; ring
  rw [hexp]
  calc
    (1 + ∑ j : Fin d, w j) * Real.exp (-(r ^ 2 / 2))
      ≤ (1 + Real.sqrt (d : ℝ) * r) * Real.exp (-(r ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ (1 + Real.sqrt (d : ℝ) * optRadius (Real.sqrt (d : ℝ))) *
          Real.exp (-((optRadius (Real.sqrt (d : ℝ))) ^ 2 / 2)) :=
        one_add_mul_exp_le hsqpos hr
    _ = uGFactor d := one_add_sqrt_mul_optRadius_exp hd

/-- **Tightness of `Prop_ura`**: at the uniform vector `w_j = (-1 + √(1 + 4d)) / (2d)`,
`(1 + ∑ j, w j) * exp (-(1/2) * ∑ j, (w j)²) = uGFactor d`. -/
theorem one_add_sum_mul_exp_eq_uGFactor_at_opt {d : ℕ} (hd : 1 ≤ d) :
    let α := (-1 + Real.sqrt (1 + 4 * (d : ℝ))) / (2 * (d : ℝ))
    (1 + ∑ _j : Fin d, α) * Real.exp (-(1 / 2 : ℝ) * ∑ _j : Fin d, α ^ 2) = uGFactor d := by
  intro α
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : (Real.sqrt (1 + 4 * (d : ℝ))) ^ 2 = 1 + 4 * (d : ℝ) :=
    Real.sq_sqrt (by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [uGFactor_def]
  congr 1
  · dsimp only [α]
    field_simp [hdpos.ne']
    ring
  · congr 1
    dsimp only [α]
    have hnum : -(1 / 2 : ℝ) *
        ((d : ℝ) * (((-1 + Real.sqrt (1 + 4 * (d : ℝ))) / (2 * (d : ℝ))) ^ 2)) =
        -(1 + 2 * (d : ℝ) - Real.sqrt (1 + 4 * (d : ℝ))) / (4 * (d : ℝ)) := by
      have hdiv : ((-1 + Real.sqrt (1 + 4 * (d : ℝ))) / (2 * (d : ℝ))) ^ 2 =
          (-1 + Real.sqrt (1 + 4 * (d : ℝ))) ^ 2 / (4 * (d : ℝ) ^ 2) := by
        rw [div_pow]; ring
      have hsq_exp : (-1 + Real.sqrt (1 + 4 * (d : ℝ))) ^ 2 =
          2 + 4 * (d : ℝ) - 2 * Real.sqrt (1 + 4 * (d : ℝ)) := by
        nlinarith [hsq]
      rw [hdiv, hsq_exp]
      field_simp [hdpos.ne']
      ring
    linarith [hnum]

/-- Strict lower bound `1 < uGFactor d` for every `d ≥ 1`. -/
theorem one_lt_uGFactor {d : ℕ} (hd : 1 ≤ d) : 1 < uGFactor d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hne : optRadius (Real.sqrt (d : ℝ)) ≠ 0 := (optRadius_pos hsqpos).ne'
  have h := one_add_mul_exp_lt_of_ne hsqpos le_rfl hne.symm
  rw [one_add_sqrt_mul_optRadius_exp hd] at h
  simpa using h

end CoreBounds

/-! ### Appendix A auxiliary functions and Lemmas (`Lem_g1_max_d1`–`Lem_ub_h2`) -/

section AppendixALemmas

/-- The auxiliary function `g₁(ν, α; d)` (`Eq_urb_g1`):
`g₁(ν, α; d) = (ν + 1 + (d - 1) α ν) * exp (-(ν² + (d - 1) α²) / 2)`. -/
noncomputable def g1 (ν α : ℝ) (d : ℕ) : ℝ :=
  (ν + 1 + ((d : ℝ) - 1) * α * ν) *
    Real.exp (-((ν ^ 2 + ((d : ℝ) - 1) * α ^ 2) / 2))

/-- Definitional expansion of `g1`. -/
theorem g1_def (ν α : ℝ) (d : ℕ) :
    g1 ν α d = (ν + 1 + ((d : ℝ) - 1) * α * ν) *
      Real.exp (-((ν ^ 2 + ((d : ℝ) - 1) * α ^ 2) / 2)) := by
  rfl

/-- Auxiliary polynomial `h₁(ν; d) = (ν + 1)² + 4 ν² (d - 1)` (`Eq_urb_h1`). -/
def h1 (ν : ℝ) (d : ℕ) : ℝ :=
  (ν + 1) ^ 2 + 4 * ν ^ 2 * ((d : ℝ) - 1)

/-- Definitional expansion of `h1`. -/
theorem h1_def (ν : ℝ) (d : ℕ) : h1 ν d = (ν + 1) ^ 2 + 4 * ν ^ 2 * ((d : ℝ) - 1) := by rfl

/-- Auxiliary exponent shift `h₂(ν; d)` (`Eq_urb_h2`):
`((ν + 1) √(h₁(ν; d)) - (ν + 1)²) / (4 ν² (d - 1)) - 1/2`. -/
noncomputable def h2 (ν : ℝ) (d : ℕ) : ℝ :=
  ((ν + 1) * Real.sqrt (h1 ν d) - (ν + 1) ^ 2) / (4 * ν ^ 2 * ((d : ℝ) - 1)) - 1 / 2

/-- Definitional expansion of `h2`. -/
theorem h2_def (ν : ℝ) (d : ℕ) :
    h2 ν d =
      ((ν + 1) * Real.sqrt (h1 ν d) - (ν + 1) ^ 2) / (4 * ν ^ 2 * ((d : ℝ) - 1)) - 1 / 2 := by
  rfl

/-- Upper bound function `g₂(ν; d)` (`Eq_urb_g2`):
`((ν + 1 + √(h₁(ν; d))) / 2) * exp (-ν² / 2 + h₂(ν; d))`. -/
noncomputable def g2 (ν : ℝ) (d : ℕ) : ℝ :=
  ((ν + 1 + Real.sqrt (h1 ν d)) / 2) * Real.exp (-(ν ^ 2 / 2) + h2 ν d)

/-- Definitional expansion of `g2`. -/
theorem g2_def (ν : ℝ) (d : ℕ) :
    g2 ν d =
      ((ν + 1 + Real.sqrt (h1 ν d)) / 2) * Real.exp (-(ν ^ 2 / 2) + h2 ν d) := by
  rfl

/-- Piecewise linear upper bound `h₃(ν; d)` (`Eq_urb_h3`). -/
noncomputable def h3 (ν : ℝ) (d : ℕ) : ℝ :=
  if ν ≤ 1 then (2 * Real.sqrt (d : ℝ) - 1) * ν + 1 else 2 * Real.sqrt (d : ℝ) * ν

/-- Definitional expansion of `h3`. -/
theorem h3_def (ν : ℝ) (d : ℕ) :
    h3 ν d = if ν ≤ 1 then (2 * Real.sqrt (d : ℝ) - 1) * ν + 1 else 2 * Real.sqrt (d : ℝ) * ν := by
  rfl

/-- Auxiliary bound `g₃(ν; d) = (√d * ν + 1) * exp (-ν² / 2)` (`Eq_urb_g3`). -/
noncomputable def g3 (ν : ℝ) (d : ℕ) : ℝ :=
  (Real.sqrt (d : ℝ) * ν + 1) * Real.exp (-(ν ^ 2 / 2))

/-- Definitional expansion of `g3`. -/
theorem g3_def (ν : ℝ) (d : ℕ) :
    g3 ν d = (Real.sqrt (d : ℝ) * ν + 1) * Real.exp (-(ν ^ 2 / 2)) := by
  rfl

/-- Auxiliary bound `g₄(ν; d) = ((ν + 1 + 2 √d ν) / 2) * exp (-ν² / 2)` (Sec. A.1). -/
noncomputable def g4 (ν : ℝ) (d : ℕ) : ℝ :=
  ((ν + 1 + 2 * Real.sqrt (d : ℝ) * ν) / 2) * Real.exp (-(ν ^ 2 / 2))

/-- Definitional expansion of `g4`. -/
theorem g4_def (ν : ℝ) (d : ℕ) :
    g4 ν d =
      ((ν + 1 + 2 * Real.sqrt (d : ℝ) * ν) / 2) * Real.exp (-(ν ^ 2 / 2)) := by
  rfl

/-- **Lemma `Lem_g1_max_d1` (repaired constant)**: for `d = 1`, `g₁(ν, α; 1) ≤ uGFactor 1` for
all `ν ≥ 0` and `α ∈ ℝ`, with equality attained at `ν* = (-1 + √5) / 2` where
`uGFactor 1 = ((1 + √5) / 2) * exp (-(3 - √5) / 4)`. -/
theorem g1_d1_le_uGFactor {ν : ℝ} (hν : 0 ≤ ν) (α : ℝ) :
    g1 ν α 1 ≤ uGFactor 1 := by
  have h1 : g1 ν α 1 = (1 + 1 * ν) * Real.exp (-(ν ^ 2 / 2)) := by
    rw [g1_def]; norm_num; ring
  rw [h1]
  have hopt := one_add_mul_exp_le (c := 1) one_pos hν
  have heq : (1 + 1 * optRadius 1) * Real.exp (-((optRadius 1) ^ 2 / 2)) = uGFactor 1 := by
    simpa using one_add_sqrt_mul_optRadius_exp (d := 1) le_rfl
  exact hopt.trans_eq heq

/-- Attainment in `Lem_g1_max_d1`: at `ν* = (-1 + √5) / 2`, `g₁(ν*, α; 1) = uGFactor 1`. -/
theorem g1_d1_eq_uGFactor_at_opt (α : ℝ) :
    g1 ((-1 + Real.sqrt 5) / 2) α 1 = uGFactor 1 := by
  rw [g1_def, uGFactor_one]
  norm_num
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  congr 1
  · ring
  · congr 1
    nlinarith [hsq]

/-- `h₁(ν; d) > 0` for `ν ≥ 0` and `d ≥ 1`. -/
theorem h1_pos {ν : ℝ} (hν : 0 ≤ ν) {d : ℕ} (hd : 1 ≤ d) : 0 < h1 ν d := by
  rw [h1_def]
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have h2 : 0 ≤ 4 * ν ^ 2 * ((d : ℝ) - 1) := by positivity
  nlinarith

/-- Algebraic identity for `h₂(ν; d)`: for `ν > 0` and `d ≥ 2`,
`h₂(ν; d) = -(√(h₁(ν; d)) - (ν + 1))² / (8 ν² (d - 1))`. -/
private lemma h2_eq_neg_sq {ν : ℝ} (hν : 0 < ν) {d : ℕ} (hd : 2 ≤ d) :
    h2 ν d = -((Real.sqrt (h1 ν d) - (ν + 1)) ^ 2) / (8 * ν ^ 2 * ((d : ℝ) - 1)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 4 * ν ^ 2 * ((d : ℝ) - 1) ≠ 0 := by positivity
  have hsq : (Real.sqrt (h1 ν d)) ^ 2 = (ν + 1) ^ 2 + 4 * ν ^ 2 * ((d : ℝ) - 1) := by
    rw [Real.sq_sqrt (h1_pos hν.le (by omega)).le, h1_def]
  rw [h2_def]
  field_simp [hden]
  linarith [hsq]

/-- **Lemma `Lem_ub_h2` (strict negativity for `ν > 0`, `d ≥ 2`)**: `h₂(ν; d) < 0`. -/
theorem h2_neg_of_pos {ν : ℝ} (hν : 0 < ν) {d : ℕ} (hd : 2 ≤ d) : h2 ν d < 0 := by
  rw [h2_eq_neg_sq hν hd]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hgt : ν + 1 < Real.sqrt (h1 ν d) := by
    rw [Real.lt_sqrt (by linarith), h1_def]
    have : 0 < 4 * ν ^ 2 * ((d : ℝ) - 1) := by positivity
    linarith
  have hnum : 0 < (Real.sqrt (h1 ν d) - (ν + 1)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hgt)
  have hden : 0 < 8 * ν ^ 2 * ((d : ℝ) - 1) := by positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- **Lemma `Lem_ub_h2` (upper bound)**: `h₂(ν; d) ≤ 0` for `ν > 0` and `d ≥ 2`. -/
theorem h2_le_zero_of_pos {ν : ℝ} (hν : 0 < ν) {d : ℕ} (hd : 2 ≤ d) : h2 ν d ≤ 0 :=
  (h2_neg_of_pos hν hd).le

/-- **Lemma `Lem_ub_h2` (strict antitonicity on `(0, ∞)`)**: `h₂(ν; d)` is strictly decreasing in
`ν > 0` for `d ≥ 2`. -/
theorem strictAntiOn_h2 {d : ℕ} (hd : 2 ≤ d) :
    StrictAntiOn (fun ν ↦ h2 ν d) (Set.Ioi 0) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrewrite : ∀ ν ∈ Set.Ioi (0 : ℝ),
      h2 ν d = 1 / (Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2) + 1) - 1 / 2 := by
    intro ν hν
    rw [Set.mem_Ioi] at hν
    have hν1 : 0 < ν + 1 := by linarith
    have hq_pos : 0 < 1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2 := by positivity
    have hsq_eq : Real.sqrt (h1 ν d) =
        (ν + 1) * Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2) := by
      have h1eq : h1 ν d = (ν + 1) ^ 2 * (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2) := by
        rw [h1_def]; field_simp [hν1.ne']
      rw [h1eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hν1.le]
    set s := Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2)
    have hs_sq : s ^ 2 = 1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2 := Real.sq_sqrt hq_pos.le
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
    rw [h2_def, hsq_eq]
    have hden1 : 4 * ν ^ 2 * ((d : ℝ) - 1) ≠ 0 := by positivity
    have hden2 : s + 1 ≠ 0 := by positivity
    have hdiff : s ^ 2 - 1 = 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2 := by linarith
    have hmul : (ν + 1) ^ 2 * (s ^ 2 - 1) = 4 * ν ^ 2 * ((d : ℝ) - 1) := by
      rw [hdiff]; field_simp [hν1.ne']
    have hfrac : ((ν + 1) * ((ν + 1) * s) - (ν + 1) ^ 2) / (4 * ν ^ 2 * ((d : ℝ) - 1)) =
        1 / (s + 1) := by
      rw [div_eq_div_iff hden1 hden2]
      nlinarith [hmul]
    rw [hfrac]
  intro a ha b hb hab
  dsimp only
  rw [hrewrite a ha, hrewrite b hb]
  rw [Set.mem_Ioi] at ha hb
  have hratio : a / (a + 1) < b / (b + 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsq_lt : (a / (a + 1)) ^ 2 < (b / (b + 1)) ^ 2 :=
    sq_lt_sq' (by linarith [div_pos ha (show 0 < a + 1 by linarith)]) hratio
  have hrad_lt : 1 + 4 * ((d : ℝ) - 1) * (a / (a + 1)) ^ 2 <
      1 + 4 * ((d : ℝ) - 1) * (b / (b + 1)) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (a / (a + 1)) ^ 2) <
      Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (b / (b + 1)) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hrad_lt
  have hinv_lt : 1 / (Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (b / (b + 1)) ^ 2) + 1) <
      1 / (Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (a / (a + 1)) ^ 2) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- **Lemma `Lem_ub_h2` (limit at `0`)**: `lim_{ν → 0⁺} h₂(ν; d) = 0` for `d ≥ 2`. -/
theorem tendsto_h2_zero {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun ν ↦ h2 ν d) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let g : ℝ → ℝ :=
    fun ν ↦ 1 / (Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2) + 1) - 1 / 2
  have hg_cont : ContinuousAt g 0 := by
    have hden : Real.sqrt (1 + 4 * ((d : ℝ) - 1) * ((0 : ℝ) / (0 + 1)) ^ 2) + 1 ≠ 0 := by norm_num
    have hden1 : (0 : ℝ) + 1 ≠ 0 := by norm_num
    fun_prop (disch := first | exact hden | exact hden1)
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hcont : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht : Filter.Tendsto g (nhds (0 : ℝ)) (nhds (g 0)) := hg_cont.tendsto
    rw [hg0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [Set.mem_Ioi] at hν
  have hν1 : 0 < ν + 1 := by linarith
  have hq_pos : 0 < 1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2 := by positivity
  have hsq_eq : Real.sqrt (h1 ν d) =
      (ν + 1) * Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2) := by
    have h1eq : h1 ν d = (ν + 1) ^ 2 * (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2) := by
      rw [h1_def]; field_simp [hν1.ne']
    rw [h1eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hν1.le]
  set s := Real.sqrt (1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2)
  have hs_sq : s ^ 2 = 1 + 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2 := Real.sq_sqrt hq_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
  dsimp only [g]
  rw [h2_def, hsq_eq]
  have hden1 : 4 * ν ^ 2 * ((d : ℝ) - 1) ≠ 0 := by positivity
  have hden2 : s + 1 ≠ 0 := by positivity
  have hmul : (ν + 1) ^ 2 * (s ^ 2 - 1) = 4 * ν ^ 2 * ((d : ℝ) - 1) := by
    have hdiff : s ^ 2 - 1 = 4 * ((d : ℝ) - 1) * (ν / (ν + 1)) ^ 2 := by linarith
    rw [hdiff]; field_simp [hν1.ne']
  have hfrac : ((ν + 1) * ((ν + 1) * s) - (ν + 1) ^ 2) / (4 * ν ^ 2 * ((d : ℝ) - 1)) =
      1 / (s + 1) := by
    rw [div_eq_div_iff hden1 hden2]
    nlinarith [hmul]
  rw [hfrac]

/-- **Lemma `Lem_g2_geq_g1`**: for `ν > 0`, `α ≥ 0`, and `d ≥ 2`, `g₁(ν, α; d) ≤ g₂(ν; d)`. -/
theorem g1_le_g2 {ν α : ℝ} (hν : 0 < ν) (hα : 0 ≤ α) {d : ℕ} (hd : 2 ≤ d) :
    g1 ν α d ≤ g2 ν d := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hν1 : 0 < ν + 1 := by linarith
  set s := Real.sqrt ((d : ℝ) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd1
  have hs_sq : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1.le
  set c := s * ν / (ν + 1)
  set r := s * α
  have hc_pos : 0 < c := by positivity
  have hr_nn : 0 ≤ r := by positivity
  have hg1_eq : g1 ν α d =
      (ν + 1) * Real.exp (-(ν ^ 2 / 2)) * ((1 + c * r) * Real.exp (-(r ^ 2 / 2))) := by
    rw [g1_def]
    have hfac : ν + 1 + ((d : ℝ) - 1) * α * ν = (ν + 1) * (1 + c * r) := by
      dsimp only [c, r]
      field_simp [hν1.ne']
      rw [← hs_sq]
      ring
    have hexp : Real.exp (-((ν ^ 2 + ((d : ℝ) - 1) * α ^ 2) / 2)) =
        Real.exp (-(ν ^ 2 / 2)) * Real.exp (-(r ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [r]
      nlinarith [hs_sq]
    rw [hfac, hexp]
    ring
  have hg2_eq : g2 ν d =
      (ν + 1) * Real.exp (-(ν ^ 2 / 2)) *
        ((1 + c * optRadius c) * Real.exp (-((optRadius c) ^ 2 / 2))) := by
    rw [g2_def, one_add_mul_optRadius hc_pos, optRadius_sq_div_two hc_pos]
    have hrad : Real.sqrt (1 + 4 * c ^ 2) = Real.sqrt (h1 ν d) / (ν + 1) := by
      have h1eq : 1 + 4 * c ^ 2 = h1 ν d / (ν + 1) ^ 2 := by
        dsimp only [c]; rw [h1_def]; field_simp [hν1.ne']; nlinarith [hs_sq]
      rw [h1eq, Real.sqrt_div (h1_pos hν.le (by omega)).le, Real.sqrt_sq hν1.le]
    have hpref : (ν + 1 + Real.sqrt (h1 ν d)) / 2 =
        (ν + 1) * ((1 + Real.sqrt (1 + 4 * c ^ 2)) / 2) := by
      rw [hrad]; field_simp [hν1.ne']
    have hexp_eq : h2 ν d = -((1 + 2 * c ^ 2 - Real.sqrt (1 + 4 * c ^ 2)) / (4 * c ^ 2)) := by
      rw [h2_def, hrad]
      have hc2 : c ^ 2 = ((d : ℝ) - 1) * ν ^ 2 / (ν + 1) ^ 2 := by
        dsimp only [c]; field_simp [hν1.ne']; nlinarith [hs_sq]
      rw [hc2]
      have hden : 4 * ν ^ 2 * ((d : ℝ) - 1) ≠ 0 := by positivity
      field_simp [hν1.ne', hden]
      ring
    rw [hpref, hexp_eq, Real.exp_add]
    ring
  rw [hg1_eq, hg2_eq]
  exact mul_le_mul_of_nonneg_left (one_add_mul_exp_le hc_pos hr_nn) (by positivity)

/-- At the `ν = 0` right-limit extension `h₂(0⁺; d) = 0`, `g₂` takes the value `1`, which upper
bounds `g₁(0, α; d) = exp(-(d-1) α² / 2)` for all `α ≥ 0, d ≥ 2`. -/
theorem g1_zero_le_one {α : ℝ} {d : ℕ} (hd : 2 ≤ d) : g1 0 α d ≤ 1 := by
  rw [g1_def]
  have h1 : (0 : ℝ) + 1 + ((d : ℝ) - 1) * α * 0 = 1 := by ring
  rw [h1, one_mul, Real.exp_le_one_iff]
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  nlinarith [sq_nonneg α]

/-- **Lemma `Lem_ub_h1`**: for `ν ≥ 0` and `d ≥ 2`, `√(h₁(ν; d)) ≤ h₃(ν; d)`. -/
theorem sqrt_h1_le_h3 {ν : ℝ} (hν : 0 ≤ ν) {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt (h1 ν d) ≤ h3 ν d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt zero_le_one hd_pos.le]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  rw [h3_def]
  split_ifs with hle
  · refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
    rw [h1_def]
    have hdiff : ((2 * Real.sqrt (d : ℝ) - 1) * ν + 1) ^ 2 -
        ((ν + 1) ^ 2 + 4 * ν ^ 2 * ((d : ℝ) - 1)) =
        4 * ν * (1 - ν) * (Real.sqrt (d : ℝ) - 1) := by
      nlinarith [hsd_sq]
    have hnn : 0 ≤ 4 * ν * (1 - ν) * (Real.sqrt (d : ℝ) - 1) := by
      have h1 : 0 ≤ 1 - ν := by linarith
      have h2 : 0 ≤ Real.sqrt (d : ℝ) - 1 := by linarith
      positivity
    linarith
  · push Not at hle
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [h1_def]
    have hdiff : (2 * Real.sqrt (d : ℝ) * ν) ^ 2 - ((ν + 1) ^ 2 + 4 * ν ^ 2 * ((d : ℝ) - 1)) =
        (3 * ν + 1) * (ν - 1) := by
      nlinarith [hsd_sq]
    have hnn : 0 ≤ (3 * ν + 1) * (ν - 1) := by nlinarith
    linarith

/-- Continuity of `h₃(·; d)` on `ℝ` (`Lem_ub_h1`, `C⁰` continuity at `ν = 1`). -/
theorem continuous_h3 (d : ℕ) : Continuous (fun ν ↦ h3 ν d) := by
  have heq : (fun ν : ℝ ↦ h3 ν d) =
      fun ν ↦ max ((2 * Real.sqrt (d : ℝ) - 1) * ν + 1) (2 * Real.sqrt (d : ℝ) * ν) := by
    ext ν
    rw [h3_def]
    split_ifs with hle
    · refine (max_eq_left ?_).symm
      nlinarith
    · push Not at hle
      refine (max_eq_right ?_).symm
      nlinarith
  rw [heq]
  fun_prop

end AppendixALemmas

end Papers.arxiv_2307_05855
