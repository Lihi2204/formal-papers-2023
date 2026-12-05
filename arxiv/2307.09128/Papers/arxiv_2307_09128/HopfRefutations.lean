module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import Papers.arxiv_2307_09128.Bifurcations
public import Papers.arxiv_2307_09128.Defs
public import Papers.arxiv_2307_09128.Equilibria
public import Papers.arxiv_2307_09128.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Papers.arxiv_2307_09128.Responses

/-!
# Refutations of the Section 4.3 Hopf Bifurcation Claims

This module provides explicit standard-Lean-axiom refutations of the three false claims in
Section 4.3 (`\label{TempBif}`, lines 271-275) and the Abstract (line 47) of `arXiv:2307.09128`
using the Holling type II parameter set `(a₁, b₁, a₂, b₂, d₁) = (4, 2, 3, 12, 7/10)`:
- Joint verification (`witness_standing_hypotheses`) that this parameter tuple satisfies all
  standing hypotheses (I)-(IV) and (a)-(d), `0 < d₁ < f₁(1)`, `f̃₁'(0)/f̃₁(0) < -1`, exact
  saddle-node (`xS = 1/4`, `yS = 9/32`, `d₂^S = 27/140`) and transcritical (`x_b^T = 7/26`,
  `y_b^T = 95/338`, `d₂^T = 285/1478 < 27/140`) thresholds, and a full feasible `E_•` interior
  equilibrium branch for every `d ∈ Ioo 0 (285/1478)`.
- `not_hopf_at_most_two_thresholds`: refutes line 275 and Abstract line 47 by constructing three
  strictly ordered Hopf bifurcation thresholds `d₁' < d₂' < d₃'` in `Ioo 0 (285/1478)` satisfying
  all four conditions of Liu's Hopf criterion (`liuCriterion P₂ P₁ P₀ dᵢ'`).
- `not_delta_deriv_formula_and_ne_zero`: refutes line 271 via Rolle's theorem between two Hopf
  roots, yielding `c ∈ Ioo 0 (285/1478)` with `deriv Δ c = 0` while the claimed formula
  `z(c) f₂'(y(c)) (f₁(x(c)) - d₁ - z(c) f₂'(y(c)))` is strictly positive everywhere on
  `Ioo 0 (285/1478)`.
- `not_P1_strictMono_and_P2_strictAnti`: refutes line 273 (`P₁` increasing with
  `dP₁/dd₂ = z f₂'(y)` and `P₂` decreasing with `dP₂/dd₂ = -z/y`) via explicit evaluation pairs and
  the mean value theorem.

## Main declarations

- `Papers.«arxiv-2307.09128».witnessF₁`, `witnessF₁_def`, `witnessF₁_apply`, `witnessF₂`,
  `witnessF₂_def`, `witnessF₂_apply`, `witnessD₁`, `witnessD₁_def`
- `Papers.«arxiv-2307.09128».witness_standing_hypotheses`
- `Papers.«arxiv-2307.09128».not_hopf_at_most_two_thresholds`
- `Papers.«arxiv-2307.09128».not_delta_deriv_formula_and_ne_zero`
- `Papers.«arxiv-2307.09128».not_P1_strictMono_and_P2_strictAnti`

## Source correspondence

- `Arxiv_submission.tex` (Abstract line 47; Section 4.3,
  lines 271-275).

## Formalization notes

- Lines 271, 273, 275 and Abstract line 47 are refuted unconditionally under all standing
  hypotheses by `not_delta_deriv_formula_and_ne_zero`, `not_P1_strictMono_and_P2_strictAnti`, and
  `not_hopf_at_most_two_thresholds`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2307_09128

/-! ### 1. Witness Model Definitions and Exact Branch Formulas -/

/-- Witness prey functional response `hollingII 4 2` (`a₁ = 4, b₁ = 2`). -/
noncomputable def witnessF₁ : ℝ → ℝ := hollingII 4 2

/-- Definitional unfolding of `witnessF₁`. -/
lemma witnessF₁_def : witnessF₁ = hollingII 4 2 := by rfl

/-- Evaluation of `witnessF₁`. -/
lemma witnessF₁_apply (u : ℝ) : witnessF₁ u = hollingII 4 2 u := by rfl

/-- Witness predator functional response `hollingII 3 12` (`a₂ = 3, b₂ = 12`). -/
noncomputable def witnessF₂ : ℝ → ℝ := hollingII 3 12

/-- Definitional unfolding of `witnessF₂`. -/
lemma witnessF₂_def : witnessF₂ = hollingII 3 12 := by rfl

/-- Evaluation of `witnessF₂`. -/
lemma witnessF₂_apply (u : ℝ) : witnessF₂ u = hollingII 3 12 u := by rfl

/-- Witness intermediate-predator mortality rate `d₁ = 7 / 10`. -/
noncomputable def witnessD₁ : ℝ := 7 / 10

/-- Definitional unfolding of `witnessD₁`. -/
lemma witnessD₁_def : witnessD₁ = 7 / 10 := by rfl

private lemma witnessU_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 2 * x + 1 := by linarith

private lemma witnessV_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 4 + 3 * x - 6 * x ^ 2 := by
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  linarith

private lemma witnessF₁_eq (u : ℝ) : witnessF₁ u = 4 * u / (2 * u + 1) := by
  rw [witnessF₁_apply, hollingII_def, add_comm (1 : ℝ) (2 * u)]

private lemma deriv_witnessF₁_eq {u : ℝ} (hu : 0 ≤ u) :
    deriv witnessF₁ u = 4 / (2 * u + 1) ^ 2 := by
  rw [witnessF₁_def, deriv_hollingII (by norm_num) hu, add_comm (1 : ℝ) (2 * u)]

private lemma perCapita_witnessF₁_eq {u : ℝ} (hu : -1 / 2 < u) :
    perCapita witnessF₁ u = 4 / (2 * u + 1) := by
  rw [witnessF₁_def, perCapita_hollingII (by norm_num) (by linarith), add_comm (1 : ℝ) (2 * u)]

private lemma deriv_perCapita_witnessF₁_eq {u : ℝ} (hu : 0 ≤ u) :
    deriv (perCapita witnessF₁) u = -8 / (2 * u + 1) ^ 2 := by
  have hev : perCapita witnessF₁ =ᶠ[𝓝 u] fun t : ℝ ↦ 4 / (2 * t + 1) :=
    eventually_of_mem (Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < u))
      fun _ ht ↦ perCapita_witnessF₁_eq ht
  have hden : 2 * u + 1 ≠ 0 := (witnessU_pos hu).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ 4 / (2 * t + 1)) (-8 / (2 * u + 1) ^ 2) u := by
    have hbot : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).add_const (1 : ℝ)
    exact ((hasDerivAt_const u (4 : ℝ)).fun_div hbot hden).congr_deriv (by simp; ring)
  rw [hev.deriv_eq, hd.deriv]

private lemma witnessF₂_eq (u : ℝ) : witnessF₂ u = 3 * u / (1 + 12 * u) := by
  rw [witnessF₂_apply, hollingII_def]

private lemma deriv_witnessF₂_eq {u : ℝ} (hu : 0 ≤ u) :
    deriv witnessF₂ u = 3 / (1 + 12 * u) ^ 2 := by
  rw [witnessF₂_def, deriv_hollingII (by norm_num) hu]

private lemma perCapita_witnessF₂_eq {u : ℝ} (hu : -1 / 12 < u) :
    perCapita witnessF₂ u = 3 / (1 + 12 * u) := by
  rw [witnessF₂_def, perCapita_hollingII (by norm_num) (by linarith)]

private lemma branchY_witness_eq {x : ℝ} (hx : -1 / 2 < x) :
    branchY witnessF₁ x = (1 - x) * (2 * x + 1) / 4 := by
  rw [branchY_def, perCapita_witnessF₁_eq hx]
  have hU : 2 * x + 1 ≠ 0 := by linarith
  field_simp [hU]

private lemma branchY_witness_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ branchY witnessF₁ x := by
  rw [branchY_witness_eq (by linarith)]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (witnessU_pos hx0).le) (by norm_num)

private lemma one_add_twelve_branchY {x : ℝ} (hx : -1 / 2 < x) :
    1 + 12 * branchY witnessF₁ x = 4 + 3 * x - 6 * x ^ 2 := by
  rw [branchY_witness_eq hx]
  ring

private lemma branchD2_witness_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    branchD2 witnessF₁ witnessF₂ x =
      3 * (1 - x) * (2 * x + 1) / (4 * (4 + 3 * x - 6 * x ^ 2)) := by
  rw [branchD2_def, witnessF₂_eq, one_add_twelve_branchY (by linarith),
    branchY_witness_eq (by linarith)]
  have hV : 4 + 3 * x - 6 * x ^ 2 ≠ 0 := (witnessV_pos hx0 hx1).ne'
  field_simp [hV]

private lemma branchZ_witness_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    branchZ witnessF₁ witnessF₂ witnessD₁ x =
      (26 * x - 7) * (4 + 3 * x - 6 * x ^ 2) / (30 * (2 * x + 1)) := by
  have hy := branchY_witness_nonneg hx0 hx1
  rw [branchZ_def, witnessF₁_eq, witnessD₁_def, perCapita_witnessF₂_eq (by linarith),
    one_add_twelve_branchY (by linarith)]
  have hU : 2 * x + 1 ≠ 0 := (witnessU_pos hx0).ne'
  field_simp [hU]
  ring

private lemma branch_a11_witness_eq {x : ℝ} (hx0 : 0 ≤ x) :
    1 - 2 * x - branchY witnessF₁ x * deriv witnessF₁ x = -x * (4 * x - 1) / (2 * x + 1) := by
  rw [branchY_witness_eq (by linarith), deriv_witnessF₁_eq hx0]
  have hU : 2 * x + 1 ≠ 0 := (witnessU_pos hx0).ne'
  field_simp [hU]
  ring

private lemma branch_a22_witness_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    witnessF₁ x - witnessD₁ -
        branchZ witnessF₁ witnessF₂ witnessD₁ x * deriv witnessF₂ (branchY witnessF₁ x) =
      3 * (1 - x) * (26 * x - 7) / (10 * (4 + 3 * x - 6 * x ^ 2)) := by
  have hy := branchY_witness_nonneg hx0 hx1
  set U : ℝ := 2 * x + 1
  set V : ℝ := 4 + 3 * x - 6 * x ^ 2
  have hU : U ≠ 0 := (witnessU_pos hx0).ne'
  have hV : V ≠ 0 := (witnessV_pos hx0 hx1).ne'
  rw [branchZ_witness_eq hx0 hx1, witnessF₁_eq, witnessD₁_def, deriv_witnessF₂_eq hy,
    one_add_twelve_branchY (by linarith)]
  change 4 * x / U - 7 / 10 - ((26 * x - 7) * V / (30 * U)) * (3 / V ^ 2) =
    3 * (1 - x) * (26 * x - 7) / (10 * V)
  field_simp [hU, hV]
  ring

private lemma branchP₂_witness_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    branchP₂ witnessF₁ witnessF₂ witnessD₁ x =
      -(240 * x ^ 4 - 336 * x ^ 3 - 10 * x ^ 2 + 97 * x - 21) /
        (10 * (2 * x + 1) * (4 + 3 * x - 6 * x ^ 2)) := by
  set U : ℝ := 2 * x + 1
  set V : ℝ := 4 + 3 * x - 6 * x ^ 2
  have hU : U ≠ 0 := (witnessU_pos hx0).ne'
  have hV : V ≠ 0 := (witnessV_pos hx0 hx1).ne'
  have h10V : 10 * V ≠ 0 := by positivity
  have hden : 10 * U * V ≠ 0 := by positivity
  rw [branchP₂_def, interiorP₂_apply]
  have h1 : 1 - 2 * x - branchY witnessF₁ x * deriv witnessF₁ x + witnessF₁ x - witnessD₁ -
      branchZ witnessF₁ witnessF₂ witnessD₁ x * deriv witnessF₂ (branchY witnessF₁ x) =
      (1 - 2 * x - branchY witnessF₁ x * deriv witnessF₁ x) +
        (witnessF₁ x - witnessD₁ -
          branchZ witnessF₁ witnessF₂ witnessD₁ x * deriv witnessF₂ (branchY witnessF₁ x)) := by
    ring
  rw [h1, branch_a11_witness_eq hx0, branch_a22_witness_eq hx0 hx1]
  change -((-x * (4 * x - 1) / U) + 3 * (1 - x) * (26 * x - 7) / (10 * V)) =
    -(240 * x ^ 4 - 336 * x ^ 3 - 10 * x ^ 2 + 97 * x - 21) / (10 * U * V)
  rw [div_add_div _ _ hU h10V, neg_div, neg_inj,
    div_eq_div_iff (mul_ne_zero hU h10V) hden]
  dsimp [U, V]
  ring

private def q1Coeffs : List ℝ :=
  [-21, 2218, 5736, -3792, -18480, -2016, 14976]

private def n1Coeffs : List ℝ :=
  [-441, 48216, -140185, -514810, 1373492, 2257968, -5351184, -4370208,
    10604736, 1608192, -9110016, 3594240]

private def n1pCoeffs : List ℝ :=
  [48216, -280370, -1544430, 5493968, 11289840, -32107104, -30591456,
    84837888, 14473728, -91100160, 39536640]

private def n1ppCoeffs : List ℝ :=
  [-280370, -3088860, 16481904, 45159360, -160535520, -183548736,
    593865216, 115789824, -819901440, 395366400]

private def polyEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

private def polyAdd : List ℝ → List ℝ → List ℝ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

private def polyDeriv : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | _ :: c :: cs => polyAdd (c :: cs) (0 :: polyDeriv (c :: cs))

private lemma polyEval_polyAdd (xs ys : List ℝ) (x : ℝ) :
    polyEval (polyAdd xs ys) x = polyEval xs x + polyEval ys x := by
  induction xs generalizing ys with
  | nil => simp [polyAdd, polyEval]
  | cons a as ih =>
    cases ys with
    | nil => simp [polyAdd, polyEval]
    | cons b bs => simp [polyAdd, polyEval, ih]; ring

private lemma hasDerivAt_polyEval (cs : List ℝ) (x : ℝ) :
    HasDerivAt (polyEval cs) (polyEval (polyDeriv cs) x) x := by
  induction cs with
  | nil => simpa [polyEval, polyDeriv] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    cases cs with
    | nil =>
      have hfun : polyEval [c] = fun _ ↦ c := by ext t; simp [polyEval]
      rw [hfun]
      simpa [polyDeriv, polyEval] using hasDerivAt_const x c
    | cons d ds =>
      have hfun : polyEval (c :: d :: ds) = fun t ↦ c + t * polyEval (d :: ds) t := by
        ext t; rfl
      rw [hfun]
      have hd := (hasDerivAt_const x c).add ((hasDerivAt_id x).mul ih)
      refine hd.congr_deriv ?_
      simp [polyDeriv, polyEval_polyAdd, polyEval]

private lemma n1pCoeffs_eq : polyDeriv n1Coeffs = n1pCoeffs := by
  simp only [n1Coeffs, n1pCoeffs, polyDeriv, polyAdd, List.cons.injEq]
  norm_num

private lemma n1ppCoeffs_eq : polyDeriv n1pCoeffs = n1ppCoeffs := by
  simp only [n1pCoeffs, n1ppCoeffs, polyDeriv, polyAdd, List.cons.injEq]
  norm_num

private lemma branchP₁_witness_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    branchP₁ witnessF₁ witnessF₂ witnessD₁ x =
      (1 - x) * polyEval q1Coeffs x /
        (40 * (2 * x + 1) ^ 2 * (4 + 3 * x - 6 * x ^ 2) ^ 2) := by
  have hy := branchY_witness_nonneg hx0 hx1
  set U : ℝ := 2 * x + 1
  set V : ℝ := 4 + 3 * x - 6 * x ^ 2
  have hU : U ≠ 0 := (witnessU_pos hx0).ne'
  have hV : V ≠ 0 := (witnessV_pos hx0 hx1).ne'
  have hden : 40 * U ^ 2 * V ^ 2 ≠ 0 := by positivity
  rw [branchP₁_def, interiorP₁_apply]
  rw [branch_a11_witness_eq hx0, branch_a22_witness_eq hx0 hx1, deriv_witnessF₂_eq hy,
    one_add_twelve_branchY (by linarith), branchD2_witness_eq hx0 hx1,
    branchZ_witness_eq hx0 hx1, branchY_witness_eq (by linarith), witnessF₁_eq x,
    deriv_witnessF₁_eq hx0]
  change (-x * (4 * x - 1) / U) * (3 * (1 - x) * (26 * x - 7) / (10 * V)) +
      ((1 - x) * U / 4) * (4 * x / U) * (4 / U ^ 2) +
      (3 * (1 - x) * U / (4 * V)) * ((26 * x - 7) * V / (30 * U)) * (3 / V ^ 2) =
    (1 - x) * polyEval q1Coeffs x / (40 * U ^ 2 * V ^ 2)
  have ht1 : (-x * (4 * x - 1) / U) * (3 * (1 - x) * (26 * x - 7) / (10 * V)) =
      (-12 * x * (1 - x) * (4 * x - 1) * (26 * x - 7) * U * V) / (40 * U ^ 2 * V ^ 2) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hU (by positivity)) hden]
    ring
  have ht2 : ((1 - x) * U / 4) * (4 * x / U) * (4 / U ^ 2) =
      (160 * x * (1 - x) * V ^ 2) / (40 * U ^ 2 * V ^ 2) := by
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hU) (pow_ne_zero 2 hU)) hden]
    ring
  have ht3 : (3 * (1 - x) * U / (4 * V)) * ((26 * x - 7) * V / (30 * U)) * (3 / V ^ 2) =
      (3 * (1 - x) * (26 * x - 7) * U ^ 2) / (40 * U ^ 2 * V ^ 2) := by
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
        (pow_ne_zero 2 hV)) hden]
    ring
  rw [ht1, ht2, ht3, ← add_div, ← add_div]
  congr 1
  simp only [U, V, q1Coeffs, polyEval]
  ring

private lemma branchP₀_witness_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    branchP₀ witnessF₁ witnessF₂ witnessD₁ x =
      3 * x * (1 - x) * (4 * x - 1) * (26 * x - 7) /
        (40 * (2 * x + 1) * (4 + 3 * x - 6 * x ^ 2) ^ 2) := by
  have hy := branchY_witness_nonneg hx0 hx1
  rw [branchP₀_def, interiorP₀_apply, branch_a11_witness_eq hx0, deriv_witnessF₂_eq hy,
    one_add_twelve_branchY (by linarith), branchZ_witness_eq hx0 hx1,
    branchD2_witness_eq hx0 hx1]
  have hU : 2 * x + 1 ≠ 0 := (witnessU_pos hx0).ne'
  have hV : 4 + 3 * x - 6 * x ^ 2 ≠ 0 := (witnessV_pos hx0 hx1).ne'
  field_simp [hU, hV]
  ring

private lemma branchDelta_witness_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    branchDelta witnessF₁ witnessF₂ witnessD₁ x =
      polyEval n1Coeffs x /
        (400 * (2 * x + 1) ^ 3 * (4 + 3 * x - 6 * x ^ 2) ^ 3) := by
  set U : ℝ := 2 * x + 1
  set V : ℝ := 4 + 3 * x - 6 * x ^ 2
  have hU : U ≠ 0 := (witnessU_pos hx0).ne'
  have hV : V ≠ 0 := (witnessV_pos hx0 hx1).ne'
  have hD : 400 * U ^ 3 * V ^ 3 ≠ 0 := by positivity
  rw [branchDelta_apply, branchP₁_witness_eq hx0 hx1, branchP₂_witness_eq hx0 hx1,
    branchP₀_witness_eq hx0 hx1]
  change ((1 - x) * polyEval q1Coeffs x / (40 * U ^ 2 * V ^ 2)) *
      (-(240 * x ^ 4 - 336 * x ^ 3 - 10 * x ^ 2 + 97 * x - 21) / (10 * U * V)) -
      3 * x * (1 - x) * (4 * x - 1) * (26 * x - 7) / (40 * U * V ^ 2) =
    polyEval n1Coeffs x / (400 * U ^ 3 * V ^ 3)
  have hprod :
      ((1 - x) * polyEval q1Coeffs x / (40 * U ^ 2 * V ^ 2)) *
        (-(240 * x ^ 4 - 336 * x ^ 3 - 10 * x ^ 2 + 97 * x - 21) / (10 * U * V)) =
      ((1 - x) * polyEval q1Coeffs x *
        (-(240 * x ^ 4 - 336 * x ^ 3 - 10 * x ^ 2 + 97 * x - 21))) / (400 * U ^ 3 * V ^ 3) := by
    rw [div_mul_div_comm]
    congr 1
    ring
  have hsub_term :
      3 * x * (1 - x) * (4 * x - 1) * (26 * x - 7) / (40 * U * V ^ 2) =
      (30 * x * (1 - x) * (4 * x - 1) * (26 * x - 7) * U ^ 2 * V) / (400 * U ^ 3 * V ^ 3) := by
    field_simp [hU, hV]
    ring
  rw [hprod, hsub_term, ← sub_div]
  congr 1
  simp only [U, V, n1Coeffs, q1Coeffs, polyEval]
  ring

/-! ### 2. Witness Standing Hypotheses and Branch Equivalence -/

/-- Joint non-vacuity and standing-hypothesis verification for the Holling type II parameter set
`(a₁, b₁, a₂, b₂, d₁) = (4, 2, 3, 12, 7/10)`: satisfies all hypotheses (I)-(IV) and (a)-(d),
`0 < d₁ < f₁(1)`, `f̃₁'(0)/f̃₁(0) < -1`, exact saddle-node (`xS = 1/4`, `yS = 9/32`,
`d₂^S = 27/140`) and transcritical (`x_b^T = 7/26`, `y_b^T = 95/338`,
`d₂^T = 285/1478 < 27/140`) thresholds, and a genuine feasible interior equilibrium `E_•(d)` for
every `d ∈ Ioo 0 (285/1478)`. -/
theorem witness_standing_hypotheses :
    FunctionalResponseHyp witnessF₁ 2 ∧
      PerCapitaHyp witnessF₁ ∧
      FunctionalResponseHyp witnessF₂ (1 / 4) ∧
      PerCapitaHyp witnessF₂ ∧
      0 < witnessD₁ ∧
      witnessD₁ < witnessF₁ 1 ∧
      deriv (perCapita witnessF₁) 0 / perCapita witnessF₁ 0 < -1 ∧
      (1 / 4 : ℝ) ∈ Ioo 0 1 ∧
      branchY witnessF₁ (1 / 4) = 9 / 32 ∧
      branchY witnessF₁ (1 / 4) * deriv (perCapita witnessF₁) (1 / 4) = -1 ∧
      branchD2 witnessF₁ witnessF₂ (1 / 4) = 27 / 140 ∧
      (7 / 26 : ℝ) ∈ Ioo 0 1 ∧
      witnessF₁ (7 / 26) = witnessD₁ ∧
      branchY witnessF₁ (7 / 26) = 95 / 338 ∧
      branchD2 witnessF₁ witnessF₂ (7 / 26) = 285 / 1478 ∧
      feasibleEquilibrium witnessF₁ witnessF₂ witnessD₁ (285 / 1478) ![7 / 26, 95 / 338, 0] ∧
      (285 / 1478 : ℝ) < 27 / 140 ∧
      ∀ d ∈ Ioo (0 : ℝ) (285 / 1478),
        let x := branchX witnessF₁ witnessF₂ (1 / 4) d
        let y := branchY witnessF₁ x
        let z := branchZ witnessF₁ witnessF₂ witnessD₁ x
        x ∈ Ioo (7 / 26) 1 ∧
          ![x, y, z] ∈ interiorOctant ∧
          feasibleEquilibrium witnessF₁ witnessF₂ witnessD₁ d ![x, y, z] ∧
          1 - 2 * x - y * deriv witnessF₁ x < 0 := by
  have hf1 : FunctionalResponseHyp witnessF₁ 2 := by
    have h := functionalResponseHyp_hollingII (a := 4) (b := 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hp1 : PerCapitaHyp witnessF₁ := perCapitaHyp_hollingII (by norm_num) (by norm_num)
  have hf2 : FunctionalResponseHyp witnessF₂ (1 / 4) := by
    have h := functionalResponseHyp_hollingII (a := 3) (b := 12) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hp2 : PerCapitaHyp witnessF₂ := perCapitaHyp_hollingII (by norm_num) (by norm_num)
  have hd1_pos : 0 < witnessD₁ := by rw [witnessD₁_def]; norm_num
  have hd1_lt : witnessD₁ < witnessF₁ 1 := by
    rw [witnessD₁_def, witnessF₁_eq]; norm_num
  have hslope : deriv (perCapita witnessF₁) 0 / perCapita witnessF₁ 0 < -1 := by
    rw [deriv_perCapita_witnessF₁_eq le_rfl, perCapita_witnessF₁_eq (by norm_num)]; norm_num
  have hyS : branchY witnessF₁ (1 / 4) = 9 / 32 := by
    rw [branchY_witness_eq (by norm_num)]; norm_num
  have htanS : branchY witnessF₁ (1 / 4) * deriv (perCapita witnessF₁) (1 / 4) = -1 := by
    rw [hyS, deriv_perCapita_witnessF₁_eq (by norm_num)]; norm_num
  have hd2S : branchD2 witnessF₁ witnessF₂ (1 / 4) = 27 / 140 := by
    rw [branchD2_witness_eq (by norm_num) (by norm_num)]; norm_num
  have hf1_xb : witnessF₁ (7 / 26) = witnessD₁ := by
    rw [witnessF₁_eq, witnessD₁_def]; norm_num
  have hyb : branchY witnessF₁ (7 / 26) = 95 / 338 := by
    rw [branchY_witness_eq (by norm_num)]; norm_num
  have hd2T : branchD2 witnessF₁ witnessF₂ (7 / 26) = 285 / 1478 := by
    rw [branchD2_witness_eq (by norm_num) (by norm_num)]; norm_num
  have heb :
      feasibleEquilibrium witnessF₁ witnessF₂ witnessD₁ (285 / 1478) ![7 / 26, 95 / 338, 0] := by
    rw [feasibleEquilibrium_iff, mem_feasibleOctant_iff, hpField_eq_zero_iff]
    refine ⟨⟨by norm_num, by norm_num, le_rfl⟩, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, witnessF₁_eq]; norm_num
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hf1_xb,
        witnessD₁_def]; norm_num
    · simp
  refine ⟨hf1, hp1, hf2, hp2, hd1_pos, hd1_lt, hslope, by norm_num, hyS, htanS, hd2S,
    by norm_num, hf1_xb, hyb, hd2T, heb, by norm_num, ?_⟩
  intro d hd x y z
  have hd_S : d ∈ Ioo 0 (branchD2 witnessF₁ witnessF₂ (1 / 4)) := by
    rw [hd2S]; exact ⟨hd.1, hd.2.trans (by norm_num)⟩
  obtain ⟨hx_mem, hx_eq⟩ := branchX_spec hp1 hf2 (by norm_num) htanS hd_S
  have hanti := strictAntiOn_branchD2 hp1 hf2 (by norm_num) htanS
  have hx_lt_x : (1 / 4 : ℝ) < x := hx_mem.1
  have hxb_lt : (7 / 26 : ℝ) < x := by
    by_contra hle
    push Not at hle
    have hle_d2 := hanti.antitoneOn ⟨hx_mem.1.le, hx_mem.2.le⟩ ⟨by norm_num, by norm_num⟩ hle
    rw [hx_eq, hd2T] at hle_d2
    linarith [hd.2]
  have hx_Ioo : x ∈ Ioo (7 / 26) 1 := ⟨hxb_lt, hx_mem.2⟩
  have hx0_nonneg : 0 ≤ x := by linarith
  have hf1_gt : witnessD₁ < witnessF₁ x := by
    rw [← hf1_xb]
    exact hf1.strictMonoOn (by norm_num) hx0_nonneg hxb_lt
  obtain ⟨hint, hfeas⟩ := branch_mem_interiorOctant hf1.zero_at_zero hf2.zero_at_zero hp1 hp2
    ⟨by linarith, hx_mem.2⟩ hf1_gt
  rw [hx_eq] at hfeas
  have ha11 : 1 - 2 * x - y * deriv witnessF₁ x < 0 := by
    dsimp only [y]
    rw [branch_a11_witness_eq hx0_nonneg]
    have h4x : 0 < 4 * x - 1 := by linarith
    have hx_pos : 0 < x := by linarith
    exact div_neg_of_neg_of_pos (by nlinarith) (witnessU_pos hx0_nonneg)
  exact ⟨hx_Ioo, hint, hfeas, ha11⟩

private noncomputable def wX (d : ℝ) : ℝ := branchX witnessF₁ witnessF₂ (1 / 4) d
private noncomputable def wY (d : ℝ) : ℝ := branchY witnessF₁ (wX d)
private noncomputable def wZ (d : ℝ) : ℝ := branchZ witnessF₁ witnessF₂ witnessD₁ (wX d)
private noncomputable def wP₂ (d : ℝ) : ℝ :=
  interiorP₂ witnessF₁ witnessF₂ witnessD₁ (wX d) (wY d) (wZ d)
private noncomputable def wP₁ (d : ℝ) : ℝ :=
  interiorP₁ witnessF₁ witnessF₂ witnessD₁ d (wX d) (wY d) (wZ d)
private noncomputable def wP₀ (d : ℝ) : ℝ :=
  interiorP₀ witnessF₁ witnessF₂ d (wX d) (wY d) (wZ d)
private noncomputable def wDelta (d : ℝ) : ℝ := liuDelta wP₂ wP₁ wP₀ d

private lemma branch_eval_on_Ioo {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (27 / 140)) :
    wX d ∈ Ioo (1 / 4) 1 ∧
      branchD2 witnessF₁ witnessF₂ (wX d) = d ∧
      wP₂ d = branchP₂ witnessF₁ witnessF₂ witnessD₁ (wX d) ∧
      wP₁ d = branchP₁ witnessF₁ witnessF₂ witnessD₁ (wX d) ∧
      wP₀ d = branchP₀ witnessF₁ witnessF₂ witnessD₁ (wX d) ∧
      wDelta d = branchDelta witnessF₁ witnessF₂ witnessD₁ (wX d) := by
  obtain ⟨_, hp1, hf2, _, _, _, _, _, _, htanS, hd2S, _⟩ := witness_standing_hypotheses
  have hd_S : d ∈ Ioo 0 (branchD2 witnessF₁ witnessF₂ (1 / 4)) := by rw [hd2S]; exact hd
  obtain ⟨hx_mem, hx_eq⟩ := branchX_spec hp1 hf2 (by norm_num) htanS hd_S
  refine ⟨hx_mem, hx_eq, ?_, ?_, ?_, ?_⟩
  · rw [wP₂, branchP₂_def]; rfl
  · rw [wP₁, branchP₁_def]; dsimp only [wX, wY, wZ]; rw [hx_eq]
  · rw [wP₀, branchP₀_def]; dsimp only [wX, wY, wZ]; rw [hx_eq]
  · rw [wDelta, liuDelta_apply, branchDelta_apply, wP₂, wP₁, wP₀,
      branchP₂_def, branchP₁_def, branchP₀_def]
    dsimp only [wX, wY, wZ]
    rw [hx_eq]

private lemma differentiableAt_branch_funcs {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (27 / 140)) :
    DifferentiableAt ℝ wP₂ d ∧ DifferentiableAt ℝ wP₁ d ∧ DifferentiableAt ℝ wDelta d := by
  obtain ⟨hf1, hp1, hf2, hp2, _, _, _, _, _, htanS, hd2S, _⟩ := witness_standing_hypotheses
  have hd_S : d ∈ Ioo 0 (branchD2 witnessF₁ witnessF₂ (1 / 4)) := by rw [hd2S]; exact hd
  obtain ⟨hx_mem, _⟩ := branchX_spec hp1 hf2 (by norm_num) htanS hd_S
  have hx_gt : (1 / 4 : ℝ) < wX d := hx_mem.1
  have hx0 : 0 ≤ wX d := by linarith
  have hx1 : wX d ≤ 1 := hx_mem.2.le
  have hnb : Ioo (0 : ℝ) (27 / 140) ∈ 𝓝 d := Ioo_mem_nhds hd.1 hd.2
  have hev2 : wP₂ =ᶠ[𝓝 d] fun t ↦ branchP₂ witnessF₁ witnessF₂ witnessD₁ (wX t) :=
    eventually_of_mem hnb fun _ ht ↦ (branch_eval_on_Ioo ht).2.2.1
  have hev1 : wP₁ =ᶠ[𝓝 d] fun t ↦ branchP₁ witnessF₁ witnessF₂ witnessD₁ (wX t) :=
    eventually_of_mem hnb fun _ ht ↦ (branch_eval_on_Ioo ht).2.2.2.1
  have hevΔ : wDelta =ᶠ[𝓝 d] fun t ↦ branchDelta witnessF₁ witnessF₂ witnessD₁ (wX t) :=
    eventually_of_mem hnb fun _ ht ↦ (branch_eval_on_Ioo ht).2.2.2.2.2
  have hd2 := (hasDerivAt_comp_branchX hp1 hf2 (by norm_num) htanS hd_S
    (differentiableAt_branchP₂ hf1 hp1 hf2 hp2
      (d₁ := witnessD₁) hx0 hx1).hasDerivAt).differentiableAt
  have hd1 := (hasDerivAt_comp_branchX hp1 hf2 (by norm_num) htanS hd_S
    (differentiableAt_branchP₁ hf1 hp1 hf2 hp2
      (d₁ := witnessD₁) hx0 hx1).hasDerivAt).differentiableAt
  have hdΔ := (hasDerivAt_comp_branchX hp1 hf2 (by norm_num) htanS hd_S
    (differentiableAt_branchDelta hf1 hp1 hf2 hp2
      (d₁ := witnessD₁) hx0 hx1).hasDerivAt).differentiableAt
  exact ⟨hd2.congr_of_eventuallyEq hev2, hd1.congr_of_eventuallyEq hev1,
    hdΔ.congr_of_eventuallyEq hevΔ⟩

/-! ### 3. Closed-Interval Helper and Three Hopf Bifurcation Roots -/

private structure RInt where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi

private def RInt.mem (I : RInt) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

private def RInt.absMax (I : RInt) : ℝ := max (-I.lo) I.hi

private lemma RInt.abs_le_absMax {I : RInt} {x : ℝ} (hx : I.mem x) : |x| ≤ I.absMax := by
  rw [RInt.absMax]
  exact abs_le.mpr ⟨by linarith [le_max_left (-I.lo) I.hi, hx.1],
    hx.2.trans (le_max_right (-I.lo) I.hi)⟩

private def polyPos (cs : List ℝ) (x : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: cs => max c 0 + x * polyPos cs x

private def polyNeg (cs : List ℝ) (x : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: cs => max (-c) 0 + x * polyNeg cs x

private lemma polyPos_nonneg (cs : List ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ polyPos cs x := by
  induction cs with
  | nil => simp [polyPos]
  | cons c cs ih =>
    simp only [polyPos]
    exact add_nonneg (le_max_right c 0) (mul_nonneg hx ih)

private lemma polyNeg_nonneg (cs : List ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ polyNeg cs x := by
  induction cs with
  | nil => simp [polyNeg]
  | cons c cs ih =>
    simp only [polyNeg]
    exact add_nonneg (le_max_right (-c) 0) (mul_nonneg hx ih)

private lemma polyPos_mono (cs : List ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    polyPos cs a ≤ polyPos cs b := by
  induction cs with
  | nil => simp [polyPos]
  | cons c cs ih =>
    simp only [polyPos]
    have h1 := mul_le_mul hab ih (polyPos_nonneg cs ha) (ha.trans hab)
    linarith

private lemma polyNeg_mono (cs : List ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    polyNeg cs a ≤ polyNeg cs b := by
  induction cs with
  | nil => simp [polyNeg]
  | cons c cs ih =>
    simp only [polyNeg]
    have h1 := mul_le_mul hab ih (polyNeg_nonneg cs ha) (ha.trans hab)
    linarith

private lemma polyEval_eq_polyPos_sub_polyNeg (cs : List ℝ) (x : ℝ) :
    polyEval cs x = polyPos cs x - polyNeg cs x := by
  induction cs with
  | nil => simp [polyEval, polyPos, polyNeg]
  | cons c cs ih =>
    simp only [polyEval, polyPos, polyNeg, ih]
    have hc : max c 0 - max (-c) 0 = c := by
      rcases le_total c 0 with h | h <;> simp [h]
    rw [mul_sub]
    linarith [hc]

private def RInt.polyBounds (cs : List ℝ) (I : RInt) (hI : 0 ≤ I.lo) : RInt where
  lo := polyPos cs I.lo - polyNeg cs I.hi
  hi := polyPos cs I.hi - polyNeg cs I.lo
  le := by
    have h1 := polyPos_mono cs hI I.le
    have h2 := polyNeg_mono cs hI I.le
    linarith

private lemma RInt.polyEval_mem_polyBounds (cs : List ℝ) {I : RInt} (hI : 0 ≤ I.lo) {x : ℝ}
    (hx : I.mem x) : (I.polyBounds cs hI).mem (polyEval cs x) := by
  rw [polyEval_eq_polyPos_sub_polyNeg]
  have hp_lo := polyPos_mono cs hI hx.1
  have hp_hi := polyPos_mono cs (hI.trans hx.1) hx.2
  have hn_lo := polyNeg_mono cs hI hx.1
  have hn_hi := polyNeg_mono cs (hI.trans hx.1) hx.2
  exact ⟨by simp [RInt.polyBounds]; linarith, by simp [RInt.polyBounds]; linarith⟩

private lemma polyEval_ne_zero_of_mvt (cs cs' : List ℝ) (hcs' : polyDeriv cs = cs')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hmvt : let I : RInt := ⟨a, b, hab.le⟩
      (I.polyBounds cs' ha).absMax * ((b - a) / 2) < |polyEval cs ((a + b) / 2)|)
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) : polyEval cs x ≠ 0 := by
  set c : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  set I : RInt := ⟨a, b, hab.le⟩
  set J : RInt := I.polyBounds cs' ha
  have hc_a : a ≤ c := by dsimp [c]; linarith
  have hc_b : c ≤ b := by dsimp [c]; linarith
  have hcont : ∀ u v : ℝ, ContinuousOn (polyEval cs) (Icc u v) := fun u v _ _ ↦
    (hasDerivAt_polyEval cs _).continuousAt.continuousWithinAt
  have hdiff : ∀ u v : ℝ, DifferentiableOn ℝ (polyEval cs) (Ioo u v) := fun u v _ _ ↦
    (hasDerivAt_polyEval cs _).differentiableAt.differentiableWithinAt
  intro hzx
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (polyEval cs) hlt (hcont x c) (hdiff x c)
    rw [(hasDerivAt_polyEval cs ξ).deriv, hcs', hzx, sub_zero] at hslope
    have hξ_mem : I.mem ξ := ⟨hxa.trans hξ.1.le, hξ.2.le.trans hc_b⟩
    have hbd := RInt.abs_le_absMax (RInt.polyEval_mem_polyBounds cs' ha hξ_mem)
    have hcx_pos : 0 < c - x := sub_pos.mpr hlt
    have hcx_le : c - x ≤ r := by dsimp [c, r]; linarith
    have heq : |polyEval cs c| = |polyEval cs' ξ| * (c - x) := by
      rw [hslope, abs_div, abs_of_pos hcx_pos, div_mul_cancel₀ _ hcx_pos.ne']
    have hle : |polyEval cs c| ≤ J.absMax * r := by
      rw [heq]
      exact mul_le_mul hbd hcx_le hcx_pos.le (le_trans (abs_nonneg _) hbd)
    linarith [hmvt]
  · have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
    have hJ_nonneg : 0 ≤ J.absMax :=
      le_trans (abs_nonneg _)
        (RInt.abs_le_absMax (RInt.polyEval_mem_polyBounds cs' ha ⟨hc_a, hc_b⟩))
    have hprod : 0 ≤ J.absMax * r := mul_nonneg hJ_nonneg hr_nonneg
    rw [hzx, abs_zero] at hmvt
    linarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (polyEval cs) hgt (hcont c x) (hdiff c x)
    rw [(hasDerivAt_polyEval cs ξ).deriv, hcs', hzx, zero_sub] at hslope
    have hξ_mem : I.mem ξ := ⟨hc_a.trans hξ.1.le, hξ.2.le.trans hxb⟩
    have hbd := RInt.abs_le_absMax (RInt.polyEval_mem_polyBounds cs' ha hξ_mem)
    have hxc_pos : 0 < x - c := sub_pos.mpr hgt
    have hxc_le : x - c ≤ r := by dsimp [c, r]; linarith
    have heq : |polyEval cs c| = |polyEval cs' ξ| * (x - c) := by
      rw [← abs_neg (polyEval cs c), hslope, abs_div, abs_of_pos hxc_pos,
        div_mul_cancel₀ _ hxc_pos.ne']
    have hle : |polyEval cs c| ≤ J.absMax * r := by
      rw [heq]
      exact mul_le_mul hbd hxc_le hxc_pos.le (le_trans (abs_nonneg _) hbd)
    linarith [hmvt]

private lemma hopf_root_in_bracket {a b : ℝ} (ha_lo : (7 / 26 : ℝ) < a) (hab : a < b)
    (hb_hi : b < 1)
    (hsign : (0 < polyEval n1Coeffs a ∧ polyEval n1Coeffs b < 0) ∨
      (polyEval n1Coeffs a < 0 ∧ 0 < polyEval n1Coeffs b))
    (hq1 : 0 < (RInt.polyBounds q1Coeffs ⟨a, b, hab.le⟩ (by linarith)).lo)
    (hmvt : let I : RInt := ⟨a, b, hab.le⟩
      (I.polyBounds n1ppCoeffs (by linarith)).absMax * ((b - a) / 2) <
        |polyEval n1pCoeffs ((a + b) / 2)|) :
    ∃ d₀ ∈ Ioo (branchD2 witnessF₁ witnessF₂ b) (branchD2 witnessF₁ witnessF₂ a),
      wX d₀ ∈ Ioo a b ∧ liuCriterion wP₂ wP₁ wP₀ d₀ := by
  obtain ⟨hf1, hp1, hf2, hp2, _, _, _, _, _, htanS, hd2S, _⟩ := witness_standing_hypotheses
  have hcont : ContinuousOn (polyEval n1Coeffs) (Icc a b) := fun t _ ↦
    (hasDerivAt_polyEval n1Coeffs t).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀Icc, hx₀_root⟩ : ∃ x₀ ∈ Icc a b, polyEval n1Coeffs x₀ = 0 := by
    rcases hsign with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha_pos.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨ha_neg.le, hb_pos.le⟩
  have hx₀a : a < x₀ := lt_of_le_of_ne hx₀Icc.1 fun h ↦ by
    rw [← h] at hx₀_root
    rcases hsign with ⟨ha_pos, _⟩ | ⟨ha_neg, _⟩ <;> linarith
  have hx₀b : x₀ < b := lt_of_le_of_ne hx₀Icc.2 fun h ↦ by
    rw [h] at hx₀_root
    rcases hsign with ⟨_, hb_neg⟩ | ⟨_, hb_pos⟩ <;> linarith
  have hx₀_Ioo : x₀ ∈ Ioo a b := ⟨hx₀a, hx₀b⟩
  have hx₀_726 : (7 / 26 : ℝ) < x₀ := ha_lo.trans hx₀a
  have hx₀_1 : x₀ < 1 := hx₀b.trans hb_hi
  have hx₀_nonneg : 0 ≤ x₀ := by linarith
  have hx₀_S : x₀ ∈ Ioo (1 / 4 : ℝ) 1 := ⟨by linarith, hx₀_1⟩
  have ha_S : a ∈ Ioo (1 / 4 : ℝ) 1 := ⟨by linarith, hab.trans hb_hi⟩
  have hb_S : b ∈ Ioo (1 / 4 : ℝ) 1 := ⟨by linarith, hb_hi⟩
  have hanti := strictAntiOn_branchD2 hp1 hf2 (by norm_num) htanS
  set d₀ : ℝ := branchD2 witnessF₁ witnessF₂ x₀
  have hd₀_lo : branchD2 witnessF₁ witnessF₂ b < d₀ :=
    hanti ⟨hx₀_S.1.le, hx₀_S.2.le⟩ ⟨hb_S.1.le, hb_S.2.le⟩ hx₀b
  have hd₀_hi : d₀ < branchD2 witnessF₁ witnessF₂ a :=
    hanti ⟨ha_S.1.le, ha_S.2.le⟩ ⟨hx₀_S.1.le, hx₀_S.2.le⟩ hx₀a
  have hd₀_27 : d₀ ∈ Ioo (0 : ℝ) (27 / 140) := by
    refine ⟨branchD2_pos hp1 hf2 hx₀_nonneg hx₀_1, ?_⟩
    rw [← hd2S]
    exact hanti ⟨le_rfl, by norm_num⟩ ⟨hx₀_S.1.le, hx₀_S.2.le⟩ hx₀_S.1
  have hxd₀ : wX d₀ = x₀ := branchX_eq_of_mem hp1 hf2 (by norm_num) htanS hx₀_S
  have heval := branch_eval_on_Ioo hd₀_27
  rw [hxd₀] at heval
  have hU : 0 < 2 * x₀ + 1 := witnessU_pos hx₀_nonneg
  have hV : 0 < 4 + 3 * x₀ - 6 * x₀ ^ 2 := witnessV_pos hx₀_nonneg hx₀_1.le
  have hP₀_pos : 0 < branchP₀ witnessF₁ witnessF₂ witnessD₁ x₀ := by
    rw [branchP₀_witness_eq hx₀_nonneg hx₀_1.le]
    have hnum : 0 < 3 * x₀ * (1 - x₀) * (4 * x₀ - 1) * (26 * x₀ - 7) := by
      have h1 : 0 < x₀ := by linarith
      have h2 : 0 < 1 - x₀ := by linarith
      have h3 : 0 < 4 * x₀ - 1 := by linarith
      have h4 : 0 < 26 * x₀ - 7 := by linarith
      positivity
    exact div_pos hnum (by positivity)
  have hQ₁_pos : 0 < polyEval q1Coeffs x₀ := by
    have hmem := RInt.polyEval_mem_polyBounds q1Coeffs (I := ⟨a, b, hab.le⟩) (by linarith) hx₀Icc
    linarith [hq1, hmem.1]
  have hP₁_pos : 0 < branchP₁ witnessF₁ witnessF₂ witnessD₁ x₀ := by
    rw [branchP₁_witness_eq hx₀_nonneg hx₀_1.le]
    have h1 : 0 < 1 - x₀ := by linarith
    exact div_pos (mul_pos h1 hQ₁_pos) (by positivity)
  have hΔ_zero : branchDelta witnessF₁ witnessF₂ witnessD₁ x₀ = 0 := by
    rw [branchDelta_witness_eq hx₀_nonneg hx₀_1.le, hx₀_root, zero_div]
  have hP₂_pos : 0 < branchP₂ witnessF₁ witnessF₂ witnessD₁ x₀ := by
    have hΔ' := hΔ_zero
    rw [branchDelta_apply] at hΔ'
    nlinarith
  have hD_pos : 0 < 400 * (2 * x₀ + 1) ^ 3 * (4 + 3 * x₀ - 6 * x₀ ^ 2) ^ 3 := by positivity
  let D : ℝ → ℝ := fun t ↦ 400 * (2 * t + 1) ^ 3 * (4 + 3 * t - 6 * t ^ 2) ^ 3
  have hD_diff : DifferentiableAt ℝ D x₀ := by
    dsimp [D]; fun_prop
  have hquo : HasDerivAt (fun t ↦ polyEval n1Coeffs t / D t)
      ((polyEval (polyDeriv n1Coeffs) x₀ * D x₀ - polyEval n1Coeffs x₀ * deriv D x₀) /
        D x₀ ^ 2) x₀ :=
    (hasDerivAt_polyEval n1Coeffs x₀).div hD_diff.hasDerivAt hD_pos.ne'
  have hquo' : HasDerivAt (fun t ↦ polyEval n1Coeffs t / D t)
      (polyEval n1pCoeffs x₀ / D x₀) x₀ := by
    refine hquo.congr_deriv ?_
    rw [hx₀_root, zero_mul, sub_zero, n1pCoeffs_eq]
    field_simp [hD_pos.ne']
  have hev_br : branchDelta witnessF₁ witnessF₂ witnessD₁ =ᶠ[𝓝 x₀]
      fun t ↦ polyEval n1Coeffs t / D t :=
    eventually_of_mem (Ioo_mem_nhds hx₀_S.1 hx₀_1) fun t ht ↦
      branchDelta_witness_eq (by linarith [ht.1]) ht.2.le
  have hΔ_has : HasDerivAt (branchDelta witnessF₁ witnessF₂ witnessD₁)
      (polyEval n1pCoeffs x₀ / D x₀) x₀ :=
    hquo'.congr_of_eventuallyEq hev_br
  have hn1p_ne : polyEval n1pCoeffs x₀ ≠ 0 :=
    polyEval_ne_zero_of_mvt n1pCoeffs n1ppCoeffs n1ppCoeffs_eq (by linarith) hab hmvt
      hx₀Icc.1 hx₀Icc.2
  have hΔx_ne : polyEval n1pCoeffs x₀ / D x₀ ≠ 0 := div_ne_zero hn1p_ne hD_pos.ne'
  have hnb : Ioo (0 : ℝ) (27 / 140) ∈ 𝓝 d₀ := Ioo_mem_nhds hd₀_27.1 hd₀_27.2
  have hev_d : wDelta =ᶠ[𝓝 d₀] fun t ↦ branchDelta witnessF₁ witnessF₂ witnessD₁ (wX t) :=
    eventually_of_mem hnb fun _ ht ↦ (branch_eval_on_Ioo ht).2.2.2.2.2
  have hderiv_d : deriv wDelta d₀ =
      (polyEval n1pCoeffs x₀ / D x₀) / deriv (branchD2 witnessF₁ witnessF₂) x₀ := by
    rw [hev_d.deriv_eq]
    have hd_S' : d₀ ∈ Ioo 0 (branchD2 witnessF₁ witnessF₂ (1 / 4)) := by rw [hd2S]; exact hd₀_27
    have hΔ_has' : HasDerivAt (branchDelta witnessF₁ witnessF₂ witnessD₁)
        (polyEval n1pCoeffs x₀ / D x₀) (branchX witnessF₁ witnessF₂ (1 / 4) d₀) := by
      change HasDerivAt (branchDelta witnessF₁ witnessF₂ witnessD₁)
        (polyEval n1pCoeffs x₀ / D x₀) (wX d₀)
      rwa [hxd₀]
    dsimp only [wX]
    rw [deriv_comp_branchX hp1 hf2 (by norm_num) htanS hd_S' hΔ_has',
      show branchX witnessF₁ witnessF₂ (1 / 4) d₀ = x₀ from hxd₀]
  have hd2_neg := deriv_branchD2_neg_of_mem_Ioo hp1 hf2 (by norm_num) htanS hx₀_S
  have hderiv_ne : deriv wDelta d₀ ≠ 0 := by
    rw [hderiv_d]
    exact div_ne_zero hΔx_ne hd2_neg.ne
  refine ⟨d₀, ⟨hd₀_lo, hd₀_hi⟩, by rw [hxd₀]; exact hx₀_Ioo, ?_⟩
  rw [liuCriterion_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval.2.2.2.2.1]; exact hP₀_pos
  · rw [heval.2.2.1]; exact hP₂_pos
  · change wDelta d₀ = 0; rw [heval.2.2.2.2.2]; exact hΔ_zero
  · change deriv wDelta d₀ ≠ 0; exact hderiv_ne

/-! ### 4. Public Disproof Theorems -/

/-- Disproof of `Arxiv_submission.tex:275` ("Therefore, we can have at most two Hopf
bifurcation thresholds") and Abstract (line 47): on `(witnessF₁, witnessF₂, witnessD₁)`
satisfying all standing hypotheses, there exist three strictly ordered parameter values
`d₁' < d₂' < d₃'` in the feasible `E_•` regime `(0, 285/1478)` at which the interior equilibrium
`E_•(dᵢ')` satisfies all four conditions of Liu's Hopf criterion (`P₀ > 0`, `P₂ > 0`, `Δ = 0`,
`deriv Δ ≠ 0`). -/
theorem not_hopf_at_most_two_thresholds :
    let x := fun d ↦ branchX witnessF₁ witnessF₂ (1 / 4) d
    let y := fun d ↦ branchY witnessF₁ (x d)
    let z := fun d ↦ branchZ witnessF₁ witnessF₂ witnessD₁ (x d)
    let P₂ := fun d ↦ interiorP₂ witnessF₁ witnessF₂ witnessD₁ (x d) (y d) (z d)
    let P₁ := fun d ↦ interiorP₁ witnessF₁ witnessF₂ witnessD₁ d (x d) (y d) (z d)
    let P₀ := fun d ↦ interiorP₀ witnessF₁ witnessF₂ d (x d) (y d) (z d)
    FunctionalResponseHyp witnessF₁ 2 ∧ PerCapitaHyp witnessF₁ ∧
      FunctionalResponseHyp witnessF₂ (1 / 4) ∧ PerCapitaHyp witnessF₂ ∧
      0 < witnessD₁ ∧ witnessD₁ < witnessF₁ 1 ∧
      ¬ (∃ a b : ℝ, ∀ d ∈ Ioo (0 : ℝ) (285 / 1478), liuCriterion P₂ P₁ P₀ d → d = a ∨ d = b) ∧
      (∃ d₁' d₂' d₃' : ℝ,
        d₁' ∈ Ioo (0 : ℝ) (285 / 1478) ∧
        d₂' ∈ Ioo (0 : ℝ) (285 / 1478) ∧
        d₃' ∈ Ioo (0 : ℝ) (285 / 1478) ∧
        d₁' < d₂' ∧ d₂' < d₃' ∧
        x d₁' ∈ Ioo (127 / 200) (16 / 25) ∧
        x d₂' ∈ Ioo (47 / 100) (19 / 40) ∧
        x d₃' ∈ Ioo (37 / 125) (119 / 400) ∧
        (∀ d, d = d₁' ∨ d = d₂' ∨ d = d₃' →
          x d ∈ Ioo (7 / 26) 1 ∧
          ![x d, y d, z d] ∈ interiorOctant ∧
          feasibleEquilibrium witnessF₁ witnessF₂ witnessD₁ d ![x d, y d, z d] ∧
          1 - 2 * x d - y d * deriv witnessF₁ (x d) < 0 ∧
          liuCriterion P₂ P₁ P₀ d)) := by
  intro x y z P₂ P₁ P₀
  obtain ⟨hf1, hp1, hf2, hp2, hd1_pos, hd1_lt, _, _, _, _, _, _, _, _, _, _, _, hbranch⟩ :=
    witness_standing_hypotheses
  obtain ⟨d₃', hd₃_d2, hx₃_mem, hliu₃⟩ := hopf_root_in_bracket (a := 37 / 125) (b := 119 / 400)
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simp only [n1Coeffs, polyEval]; norm_num,
      by simp only [n1Coeffs, polyEval]; norm_num⟩)
    (by simp only [RInt.polyBounds, q1Coeffs, polyPos, polyNeg]; norm_num)
    (by simp only [RInt.absMax, RInt.polyBounds, n1pCoeffs, n1ppCoeffs, polyPos, polyNeg,
      polyEval]; norm_num)
  obtain ⟨d₂', hd₂_d2, hx₂_mem, hliu₂⟩ := hopf_root_in_bracket (a := 47 / 100) (b := 19 / 40)
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by simp only [n1Coeffs, polyEval]; norm_num,
      by simp only [n1Coeffs, polyEval]; norm_num⟩)
    (by simp only [RInt.polyBounds, q1Coeffs, polyPos, polyNeg]; norm_num)
    (by simp only [RInt.absMax, RInt.polyBounds, n1pCoeffs, n1ppCoeffs, polyPos, polyNeg,
      polyEval]; norm_num)
  obtain ⟨d₁', hd₁_d2, hx₁_mem, hliu₁⟩ := hopf_root_in_bracket (a := 127 / 200) (b := 16 / 25)
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by simp only [n1Coeffs, polyEval]; norm_num,
      by simp only [n1Coeffs, polyEval]; norm_num⟩)
    (by simp only [RInt.polyBounds, q1Coeffs, polyPos, polyNeg]; norm_num)
    (by simp only [RInt.absMax, RInt.polyBounds, n1pCoeffs, n1ppCoeffs, polyPos, polyNeg,
      polyEval]; norm_num)
  have hd2_vals :
      branchD2 witnessF₁ witnessF₂ (16 / 25) = 1539 / 8656 ∧
      branchD2 witnessF₁ witnessF₂ (127 / 200) = 49713 / 278852 ∧
      branchD2 witnessF₁ witnessF₂ (19 / 40) = 2457 / 13028 ∧
      branchD2 witnessF₁ witnessF₂ (47 / 100) = 15423 / 81692 ∧
      branchD2 witnessF₁ witnessF₂ (119 / 400) = 268917 / 1395668 ∧
      branchD2 witnessF₁ witnessF₂ (37 / 125) = 13134 / 68161 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [branchD2_witness_eq (by norm_num) (by norm_num)]; norm_num
  rcases hd2_vals with ⟨h16, h127, h19, h47, h119, h37⟩
  rw [h16, h127] at hd₁_d2
  rw [h19, h47] at hd₂_d2
  rw [h119, h37] at hd₃_d2
  have hd₁_mem : d₁' ∈ Ioo (0 : ℝ) (285 / 1478) := ⟨by linarith [hd₁_d2.1], by linarith [hd₁_d2.2]⟩
  have hd₂_mem : d₂' ∈ Ioo (0 : ℝ) (285 / 1478) := ⟨by linarith [hd₂_d2.1], by linarith [hd₂_d2.2]⟩
  have hd₃_mem : d₃' ∈ Ioo (0 : ℝ) (285 / 1478) := ⟨by linarith [hd₃_d2.1], by linarith [hd₃_d2.2]⟩
  have hd12 : d₁' < d₂' := by linarith [hd₁_d2.2, hd₂_d2.1]
  have hd23 : d₂' < d₃' := by linarith [hd₂_d2.2, hd₃_d2.1]
  have hliu₁' : liuCriterion P₂ P₁ P₀ d₁' := hliu₁
  have hliu₂' : liuCriterion P₂ P₁ P₀ d₂' := hliu₂
  have hliu₃' : liuCriterion P₂ P₁ P₀ d₃' := hliu₃
  refine ⟨hf1, hp1, hf2, hp2, hd1_pos, hd1_lt, ?_, ⟨d₁', d₂', d₃',
    hd₁_mem, hd₂_mem, hd₃_mem, hd12, hd23, hx₁_mem, hx₂_mem, hx₃_mem, ?_⟩⟩
  · rintro ⟨a, b, hab⟩
    rcases hab d₁' hd₁_mem hliu₁' with rfl | rfl <;>
      rcases hab d₂' hd₂_mem hliu₂' with h2 | h2 <;>
      rcases hab d₃' hd₃_mem hliu₃' with h3 | h3 <;>
      linarith
  · intro d hd_eq
    rcases hd_eq with rfl | rfl | rfl
    · obtain ⟨hx, hint, hfeas, ha11⟩ := hbranch d hd₁_mem
      exact ⟨hx, hint, hfeas, ha11, hliu₁'⟩
    · obtain ⟨hx, hint, hfeas, ha11⟩ := hbranch d hd₂_mem
      exact ⟨hx, hint, hfeas, ha11, hliu₂'⟩
    · obtain ⟨hx, hint, hfeas, ha11⟩ := hbranch d hd₃_mem
      exact ⟨hx, hint, hfeas, ha11, hliu₃'⟩

/-- Disproof of `Arxiv_submission.tex:271`
(`dΔ/dd₂ = z_* f₂'(y_*) (f₁(x_*) - d₁ - z_* f₂'(y_*)) ≠ 0` throughout the feasible `E_•` regime):
by Rolle's theorem between two Hopf thresholds of `(witnessF₁, witnessF₂, witnessD₁)`, there exists
`c ∈ Ioo 0 (285/1478)` with `deriv Δ c = 0`, whereas the right-hand side
`z(c) f₂'(y(c)) (f₁(x(c)) - d₁ - z(c) f₂'(y(c)))` is strictly positive everywhere on
`Ioo 0 (285/1478)`. -/
theorem not_delta_deriv_formula_and_ne_zero :
    let x := fun d ↦ branchX witnessF₁ witnessF₂ (1 / 4) d
    let y := fun d ↦ branchY witnessF₁ (x d)
    let z := fun d ↦ branchZ witnessF₁ witnessF₂ witnessD₁ (x d)
    let P₀ := fun d ↦ interiorP₀ witnessF₁ witnessF₂ d (x d) (y d) (z d)
    let P₁ := fun d ↦ interiorP₁ witnessF₁ witnessF₂ witnessD₁ d (x d) (y d) (z d)
    let P₂ := fun d ↦ interiorP₂ witnessF₁ witnessF₂ witnessD₁ (x d) (y d) (z d)
    let Δ := liuDelta P₂ P₁ P₀
    FunctionalResponseHyp witnessF₁ 2 ∧ PerCapitaHyp witnessF₁ ∧
      FunctionalResponseHyp witnessF₂ (1 / 4) ∧ PerCapitaHyp witnessF₂ ∧
      0 < witnessD₁ ∧ witnessD₁ < witnessF₁ 1 ∧
      (∃ c ∈ Ioo (0 : ℝ) (285 / 1478),
        x c ∈ Ioo (7 / 26) 1 ∧
        ![x c, y c, z c] ∈ interiorOctant ∧
        feasibleEquilibrium witnessF₁ witnessF₂ witnessD₁ c ![x c, y c, z c] ∧
        1 - 2 * x c - y c * deriv witnessF₁ (x c) < 0 ∧
        deriv Δ c = 0 ∧
        0 < z c * deriv witnessF₂ (y c) *
          (witnessF₁ (x c) - witnessD₁ - z c * deriv witnessF₂ (y c))) ∧
      ¬ (∀ d ∈ Ioo (0 : ℝ) (285 / 1478),
        deriv Δ d =
          z d * deriv witnessF₂ (y d) *
            (witnessF₁ (x d) - witnessD₁ - z d * deriv witnessF₂ (y d))) ∧
      ¬ (∀ d ∈ Ioo (0 : ℝ) (285 / 1478), deriv Δ d ≠ 0) := by
  intro x y z P₀ P₁ P₂ Δ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbranch⟩ :=
    witness_standing_hypotheses
  obtain ⟨hf1, hp1, hf2, hp2, hd1_pos, hd1_lt, _, ⟨d₁', d₂', _, hd₁_mem, hd₂_mem, _, hd12, _,
    _, _, _, hpts⟩⟩ := not_hopf_at_most_two_thresholds
  have hliu₁ := (hpts d₁' (Or.inl rfl)).2.2.2.2
  have hliu₂ := (hpts d₂' (Or.inr (Or.inl rfl))).2.2.2.2
  rw [liuCriterion_iff] at hliu₁ hliu₂
  have hcont : ContinuousOn Δ (Icc d₁' d₂') := fun t ht ↦ by
    have ht_27 : t ∈ Ioo (0 : ℝ) (27 / 140) :=
      ⟨hd₁_mem.1.trans_le ht.1, (ht.2.trans_lt hd₂_mem.2).trans (by norm_num)⟩
    change ContinuousWithinAt wDelta (Icc d₁' d₂') t
    exact (differentiableAt_branch_funcs ht_27).2.2.continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_deriv⟩ :=
    exists_deriv_eq_zero hd12 hcont (hliu₁.2.2.1.trans hliu₂.2.2.1.symm)
  have hc_Ioo : c ∈ Ioo (0 : ℝ) (285 / 1478) :=
    ⟨hd₁_mem.1.trans hc_mem.1, hc_mem.2.trans hd₂_mem.2⟩
  obtain ⟨hxc, hintc, hfeasc, ha11c⟩ := hbranch c hc_Ioo
  have hintc' := hintc
  rw [mem_interiorOctant_iff] at hintc'
  have hfeasc_eq := (feasibleEquilibrium_iff _ _ _ _ _).mp hfeasc |>.2
  have hre := (interiorEquilibrium_iff hf1.zero_at_zero hf2.zero_at_zero hintc).mp hfeasc_eq
  have ha22_pos := (a22_E_star_eq hf2.zero_at_zero hp2 hintc'.2.1 hintc'.2.2 hre.2.1).2
  have hf2'_pos := hf2.deriv_pos (y c) hintc'.2.1.le
  have hrhs_pos : 0 < z c * deriv witnessF₂ (y c) *
      (witnessF₁ (x c) - witnessD₁ - z c * deriv witnessF₂ (y c)) :=
    mul_pos (mul_pos hintc'.2.2 hf2'_pos) ha22_pos
  refine ⟨hf1, hp1, hf2, hp2, hd1_pos, hd1_lt,
    ⟨c, hc_Ioo, hxc, hintc, hfeasc, ha11c, hc_deriv, hrhs_pos⟩, ?_, ?_⟩
  · intro hform
    have h1 := hform c hc_Ioo
    linarith [hc_deriv, hrhs_pos]
  · intro hne
    exact hne c hc_Ioo hc_deriv

/-- Disproof of `Arxiv_submission.tex:273`: along the feasible `E_•` regime `(0, 285/1478)`
of `(witnessF₁, witnessF₂, witnessD₁)`, `P₁` is neither increasing nor equal in derivative to
`z(d) f₂'(y(d)) > 0` (witnessed at `x = 9/10` vs `x = 49/50`), and `P₂` is neither decreasing nor
equal in derivative to `-z(d)/y(d) < 0` (witnessed at `x = 7/20` vs `x = 27/100`, where `P₂` changes
sign from negative to positive). -/
theorem not_P1_strictMono_and_P2_strictAnti :
    let x := fun d ↦ branchX witnessF₁ witnessF₂ (1 / 4) d
    let y := fun d ↦ branchY witnessF₁ (x d)
    let z := fun d ↦ branchZ witnessF₁ witnessF₂ witnessD₁ (x d)
    let P₁ := fun d ↦ interiorP₁ witnessF₁ witnessF₂ witnessD₁ d (x d) (y d) (z d)
    let P₂ := fun d ↦ interiorP₂ witnessF₁ witnessF₂ witnessD₁ (x d) (y d) (z d)
    FunctionalResponseHyp witnessF₁ 2 ∧ PerCapitaHyp witnessF₁ ∧
      FunctionalResponseHyp witnessF₂ (1 / 4) ∧ PerCapitaHyp witnessF₂ ∧
      0 < witnessD₁ ∧ witnessD₁ < witnessF₁ 1 ∧
      ¬ MonotoneOn P₁ (Ioo (0 : ℝ) (285 / 1478)) ∧
      ¬ StrictMonoOn P₁ (Ioo (0 : ℝ) (285 / 1478)) ∧
      ¬ (∀ d ∈ Ioo (0 : ℝ) (285 / 1478), deriv P₁ d = z d * deriv witnessF₂ (y d)) ∧
      ¬ AntitoneOn P₂ (Ioo (0 : ℝ) (285 / 1478)) ∧
      ¬ StrictAntiOn P₂ (Ioo (0 : ℝ) (285 / 1478)) ∧
      ¬ (∀ d ∈ Ioo (0 : ℝ) (285 / 1478), deriv P₂ d = -z d / y d) := by
  intro x y z P₁ P₂
  obtain ⟨hf1, hp1, hf2, hp2, hd1_pos, hd1_lt, _, _, _, htanS, _, _, _, _, _, _, _, hbranch⟩ :=
    witness_standing_hypotheses
  set da₁ : ℝ := branchD2 witnessF₁ witnessF₂ (49 / 50)
  set db₁ : ℝ := branchD2 witnessF₁ witnessF₂ (9 / 10)
  have hda₁_val : da₁ = 111 / 2944 := by
    dsimp [da₁]; rw [branchD2_witness_eq (by norm_num) (by norm_num)]; norm_num
  have hdb₁_val : db₁ = 21 / 184 := by
    dsimp [db₁]; rw [branchD2_witness_eq (by norm_num) (by norm_num)]; norm_num
  have hda₁_mem : da₁ ∈ Ioo (0 : ℝ) (285 / 1478) := by rw [hda₁_val]; norm_num
  have hdb₁_mem : db₁ ∈ Ioo (0 : ℝ) (285 / 1478) := by rw [hdb₁_val]; norm_num
  have hd1_lt_pair : da₁ < db₁ := by rw [hda₁_val, hdb₁_val]; norm_num
  have hxa₁ : x da₁ = 49 / 50 := branchX_eq_of_mem hp1 hf2 (by norm_num) htanS (by norm_num)
  have hxb₁ : x db₁ = 9 / 10 := branchX_eq_of_mem hp1 hf2 (by norm_num) htanS (by norm_num)
  have hP1a_val : P₁ da₁ = -46044863627 / 741581824000 := by
    have hev : P₁ da₁ = branchP₁ witnessF₁ witnessF₂ witnessD₁ (x da₁) :=
      (branch_eval_on_Ioo ⟨hda₁_mem.1, hda₁_mem.2.trans (by norm_num)⟩).2.2.2.1
    rw [hev, hxa₁, branchP₁_witness_eq (by norm_num) (by norm_num)]
    simp only [q1Coeffs, polyEval]; norm_num
  have hP1b_val : P₁ db₁ = -2928327 / 20736800 := by
    have hev : P₁ db₁ = branchP₁ witnessF₁ witnessF₂ witnessD₁ (x db₁) :=
      (branch_eval_on_Ioo ⟨hdb₁_mem.1, hdb₁_mem.2.trans (by norm_num)⟩).2.2.2.1
    rw [hev, hxb₁, branchP₁_witness_eq (by norm_num) (by norm_num)]
    simp only [q1Coeffs, polyEval]; norm_num
  have hP1_rev : P₁ db₁ < P₁ da₁ := by rw [hP1a_val, hP1b_val]; norm_num
  have hnmono1 : ¬ MonotoneOn P₁ (Ioo (0 : ℝ) (285 / 1478)) := fun hm ↦
    not_le_of_gt hP1_rev (hm hda₁_mem hdb₁_mem hd1_lt_pair.le)
  have hnsmono1 : ¬ StrictMonoOn P₁ (Ioo (0 : ℝ) (285 / 1478)) := fun hm ↦
    not_lt_of_gt hP1_rev (hm hda₁_mem hdb₁_mem hd1_lt_pair)
  have hnderiv1 : ¬ (∀ d ∈ Ioo (0 : ℝ) (285 / 1478), deriv P₁ d = z d * deriv witnessF₂ (y d)) := by
    intro hform
    have hcont : ContinuousOn P₁ (Icc da₁ db₁) := fun t ht ↦ by
      have ht27 : t ∈ Ioo (0 : ℝ) (27 / 140) :=
        ⟨hda₁_mem.1.trans_le ht.1, (ht.2.trans_lt hdb₁_mem.2).trans (by norm_num)⟩
      change ContinuousWithinAt wP₁ (Icc da₁ db₁) t
      exact (differentiableAt_branch_funcs ht27).2.1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ P₁ (Ioo da₁ db₁) := fun t ht ↦ by
      have ht27 : t ∈ Ioo (0 : ℝ) (27 / 140) :=
        ⟨hda₁_mem.1.trans ht.1, (ht.2.trans hdb₁_mem.2).trans (by norm_num)⟩
      change DifferentiableWithinAt ℝ wP₁ (Ioo da₁ db₁) t
      exact (differentiableAt_branch_funcs ht27).2.1.differentiableWithinAt
    obtain ⟨c, hc_mem, hc_slope⟩ := exists_deriv_eq_slope P₁ hd1_lt_pair hcont hdiff
    have hc_Ioo : c ∈ Ioo (0 : ℝ) (285 / 1478) :=
      ⟨hda₁_mem.1.trans hc_mem.1, hc_mem.2.trans hdb₁_mem.2⟩
    have hderiv_neg : deriv P₁ c < 0 := by
      rw [hc_slope]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hP1_rev) (sub_pos.mpr hd1_lt_pair)
    obtain ⟨_, hintc, _, _⟩ := hbranch c hc_Ioo
    rw [mem_interiorOctant_iff] at hintc
    have hrhs_pos : 0 < z c * deriv witnessF₂ (y c) :=
      mul_pos hintc.2.2 (hf2.deriv_pos (y c) hintc.2.1.le)
    linarith [hform c hc_Ioo]
  set da₂ : ℝ := branchD2 witnessF₁ witnessF₂ (7 / 20)
  set db₂ : ℝ := branchD2 witnessF₁ witnessF₂ (27 / 100)
  have hda₂_val : da₂ = 663 / 3452 := by
    dsimp [da₂]; rw [branchD2_witness_eq (by norm_num) (by norm_num)]; norm_num
  have hdb₂_val : db₂ = 16863 / 87452 := by
    dsimp [db₂]; rw [branchD2_witness_eq (by norm_num) (by norm_num)]; norm_num
  have hda₂_mem : da₂ ∈ Ioo (0 : ℝ) (285 / 1478) := by rw [hda₂_val]; norm_num
  have hdb₂_mem : db₂ ∈ Ioo (0 : ℝ) (285 / 1478) := by rw [hdb₂_val]; norm_num
  have hd2_lt_pair : da₂ < db₂ := by rw [hda₂_val, hdb₂_val]; norm_num
  have hxa₂ : x da₂ = 7 / 20 := branchX_eq_of_mem hp1 hf2 (by norm_num) htanS (by norm_num)
  have hxb₂ : x db₂ = 27 / 100 := branchX_eq_of_mem hp1 hf2 (by norm_num) htanS (by norm_num)
  have hP2a_val : P₂ da₂ = -1841 / 146710 := by
    have hev : P₂ da₂ = branchP₂ witnessF₁ witnessF₂ witnessD₁ (x da₂) :=
      (branch_eval_on_Ioo ⟨hda₂_mem.1, hda₂_mem.2.trans (by norm_num)⟩).2.2.1
    rw [hev, hxa₂, branchP₂_witness_eq (by norm_num) (by norm_num)]; norm_num
  have hP2b_val : P₂ db₂ = 1096287 / 84172550 := by
    have hev : P₂ db₂ = branchP₂ witnessF₁ witnessF₂ witnessD₁ (x db₂) :=
      (branch_eval_on_Ioo ⟨hdb₂_mem.1, hdb₂_mem.2.trans (by norm_num)⟩).2.2.1
    rw [hev, hxb₂, branchP₂_witness_eq (by norm_num) (by norm_num)]; norm_num
  have hP2_inc : P₂ da₂ < P₂ db₂ := by rw [hP2a_val, hP2b_val]; norm_num
  have hnanti2 : ¬ AntitoneOn P₂ (Ioo (0 : ℝ) (285 / 1478)) := fun ha ↦
    not_le_of_gt hP2_inc (ha hda₂_mem hdb₂_mem hd2_lt_pair.le)
  have hnsanti2 : ¬ StrictAntiOn P₂ (Ioo (0 : ℝ) (285 / 1478)) := fun ha ↦
    not_lt_of_gt hP2_inc (ha hda₂_mem hdb₂_mem hd2_lt_pair)
  have hnderiv2 : ¬ (∀ d ∈ Ioo (0 : ℝ) (285 / 1478), deriv P₂ d = -z d / y d) := by
    intro hform
    have hcont : ContinuousOn P₂ (Icc da₂ db₂) := fun t ht ↦ by
      have ht27 : t ∈ Ioo (0 : ℝ) (27 / 140) :=
        ⟨hda₂_mem.1.trans_le ht.1, (ht.2.trans_lt hdb₂_mem.2).trans (by norm_num)⟩
      change ContinuousWithinAt wP₂ (Icc da₂ db₂) t
      exact (differentiableAt_branch_funcs ht27).1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ P₂ (Ioo da₂ db₂) := fun t ht ↦ by
      have ht27 : t ∈ Ioo (0 : ℝ) (27 / 140) :=
        ⟨hda₂_mem.1.trans ht.1, (ht.2.trans hdb₂_mem.2).trans (by norm_num)⟩
      change DifferentiableWithinAt ℝ wP₂ (Ioo da₂ db₂) t
      exact (differentiableAt_branch_funcs ht27).1.differentiableWithinAt
    obtain ⟨c, hc_mem, hc_slope⟩ := exists_deriv_eq_slope P₂ hd2_lt_pair hcont hdiff
    have hc_Ioo : c ∈ Ioo (0 : ℝ) (285 / 1478) :=
      ⟨hda₂_mem.1.trans hc_mem.1, hc_mem.2.trans hdb₂_mem.2⟩
    have hderiv_pos : 0 < deriv P₂ c := by
      rw [hc_slope]
      exact div_pos (sub_pos.mpr hP2_inc) (sub_pos.mpr hd2_lt_pair)
    obtain ⟨_, hintc, _, _⟩ := hbranch c hc_Ioo
    rw [mem_interiorOctant_iff] at hintc
    have hrhs_neg : -z c / y c < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hintc.2.2) hintc.2.1
    linarith [hform c hc_Ioo]
  exact ⟨hf1, hp1, hf2, hp2, hd1_pos, hd1_lt, hnmono1, hnsmono1, hnderiv1,
    hnanti2, hnsanti2, hnderiv2⟩

end Papers.arxiv_2307_09128
