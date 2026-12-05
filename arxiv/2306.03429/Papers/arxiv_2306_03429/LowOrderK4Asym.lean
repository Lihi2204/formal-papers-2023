module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2306_03429.BoundaryClassification
public import Papers.arxiv_2306_03429.PeriodicClassification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-Order Asymmetric Alternating Gibbs Measures (`k = 4`, `(m, r) = (1, 0)` and `(0, 1)`)

This module formalizes Section 2.1 of `arXiv:2306.03429v1` (`HC-2-AGM.tex`, line 338, lines
436–519, and line 634) for the asymmetric degree-`4` regime `(m, r) = (1, 0)` and `(0, 1)`:
Statement 3, Remark 5, and Theorem 4(1), together with the parametric reduction `psi410`,
derivative calculus, strict convexity, critical threshold `lamCrit410 ∈ (2.31, 2.32)`, the `n = 3`
root-multiplicity counterexample at `λ = 81 / 32`, and the exact special-parameter collision
erratum under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_03429.psi410`, `Papers.arxiv_2306_03429.psi410_def`,
  `Papers.arxiv_2306_03429.psi410_apply`, `Papers.arxiv_2306_03429.psi410_half`,
  `Papers.arxiv_2306_03429.tiSol_four_81_div_32`,
  `Papers.arxiv_2306_03429.altSol_4_1_0_iff_psi410`: parametric curve governing non-diagonal
  `(4, 1, 0)` solutions and exact equivalence with `AltSol`.
- `Papers.arxiv_2306_03429.psi410Deriv`, `Papers.arxiv_2306_03429.psi410Deriv_def`,
  `Papers.arxiv_2306_03429.psi410Deriv_apply`, `Papers.arxiv_2306_03429.hasDerivAt_psi410`,
  `Papers.arxiv_2306_03429.psi410Deriv_sign_iff`, `Papers.arxiv_2306_03429.h410`,
  `Papers.arxiv_2306_03429.h410_def`, `Papers.arxiv_2306_03429.h410_apply`,
  `Papers.arxiv_2306_03429.h410_pos`, `Papers.arxiv_2306_03429.strictMonoOn_psi410Deriv`,
  `Papers.arxiv_2306_03429.strictConvexOn_psi410`: exact derivative (correcting the missing `u`
  factor at line 465), sign analysis, positive second-derivative numerator `h410`, and strict
  convexity on `(0, ∞)`.
- `Papers.arxiv_2306_03429.uStar410`, `Papers.arxiv_2306_03429.lamCrit410`,
  `Papers.arxiv_2306_03429.strictAntiOn_psi410`,
  `Papers.arxiv_2306_03429.strictMonoOn_psi410`,
  `Papers.arxiv_2306_03429.tendsto_psi410_nhdsGT_zero`,
  `Papers.arxiv_2306_03429.tendsto_psi410_atTop`, `Papers.arxiv_2306_03429.lamCrit410_bounds`:
  unique positive critical point, monotonicity branches, boundary limits, and
  `2.31 < lamCrit410 < 2.32`.
- `Papers.arxiv_2306_03429.not_lines338_four_one_zero`: counterexample at `λ = 81 / 32` to the
  claim in `HC-2-AGM.tex` line 338 that `3 λ^2 x^2 + 2 λ^3 x^3 = 1` rules out non-TI AGMs.
- `Papers.arxiv_2306_03429.statement3_lt`, `Papers.arxiv_2306_03429.statement3_eq`,
  `Papers.arxiv_2306_03429.statement3_gt_ne`,
  `Papers.arxiv_2306_03429.statement3_crit_collision_erratum`,
  `Papers.arxiv_2306_03429.remark5_non_periodic_and_distinct`,
  `Papers.arxiv_2306_03429.theorem4_1_lt`, `Papers.arxiv_2306_03429.theorem4_1_eq`,
  `Papers.arxiv_2306_03429.theorem4_1_gt_ne`,
  `Papers.arxiv_2306_03429.theorem4_1_collision_erratum`: complete solution-level and
  measure-level classification, non-periodicity, and distinctness for `(4, 1, 0)` and `(4, 0, 1)`.

## Formalization Notes

1. In `HC-2-AGM.tex` line 465, the denominator of `ψ'(u)` omits a factor of `u`: the true
   denominator is `2 * u * √(u^2 + 4 * u)` (`hasDerivAt_psi410`).
2. Line 338 claims that `3 λ^2 x^2 + 2 λ^3 x^3 = 1` implies there is no non-TI AGM; at
   `k = 4, m = 1, r = 0, λ = 81 / 32`, `tiSol 4 (81 / 32) = 16 / 81` solves this multiplicity
   equation while a non-diagonal solution still exists (`not_lines338_four_one_zero`).
3. Consequently, at `λ = 81 / 32 > λ_{cr}` in Statement 3 and Theorem 4(1), the branch `u = 1 / 2`
   collapses onto `(16 / 81, 16 / 81)`, leaving `2` rather than `3` distinct solutions and AGMs
   (`statement3_crit_collision_erratum`, `theorem4_1_collision_erratum`).
-/

public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2306_03429

/-! ### Section 1: Parametric Curve `psi410` and Equivalence with `AltSol 4 1 0` -/

/-- Parametric curve `ψ(u)` governing non-diagonal positive solutions of `AltSol 4 1 0 lam x y`
via `u = lam * x`. -/
noncomputable def psi410 (u : ℝ) : ℝ :=
  ((u + 1) ^ 4 / (2 * u)) * (Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) - u ^ 2 - 3 * u)

/-- Unapplied definitional expansion of `psi410`. -/
theorem psi410_def :
    psi410 = fun u ↦
      ((u + 1) ^ 4 / (2 * u)) *
        (Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) - u ^ 2 - 3 * u) := by
  rfl

/-- Pointwise evaluation formula for `psi410`. -/
@[simp, grind =]
theorem psi410_apply (u : ℝ) :
    psi410 u =
      ((u + 1) ^ 4 / (2 * u)) *
        (Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) - u ^ 2 - 3 * u) := by
  rfl

private lemma sqrt_quartic_eq_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) = (u + 1) * Real.sqrt (u ^ 2 + 4 * u) := by
  have hfac : u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u = (u + 1) ^ 2 * (u ^ 2 + 4 * u) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

private lemma psi410_eq_rationalized {u : ℝ} (hu : 0 < u) :
    psi410 u =
      2 * (u + 1) ^ 4 / (Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) + u ^ 2 + 3 * u) := by
  rw [psi410_apply]
  set r : ℝ := Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u)
  have hrad_pos : 0 < u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
  have hr_sq : r ^ 2 = u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u := Real.sq_sqrt hrad_pos.le
  have hden_pos : 0 < r + u ^ 2 + 3 * u := by positivity
  have hdiff : (r - u ^ 2 - 3 * u) * (r + u ^ 2 + 3 * u) = 4 * u := by
    calc
      (r - u ^ 2 - 3 * u) * (r + u ^ 2 + 3 * u) = r ^ 2 - (u ^ 2 + 3 * u) ^ 2 := by ring
      _ = 4 * u := by rw [hr_sq]; ring
  field_simp [hu.ne', hden_pos.ne']; linarith [hdiff]

private lemma psi410_eq_div_sqrt {u : ℝ} (hu : 0 < u) :
    psi410 u =
      2 * (u + 1) ^ 4 / ((u + 1) * Real.sqrt (u ^ 2 + 4 * u) + u ^ 2 + 3 * u) := by
  rw [psi410_eq_rationalized hu, sqrt_quartic_eq_of_nonneg hu.le]

/-- `psi410 u` is strictly positive for all `u > 0`. -/
theorem psi410_pos {u : ℝ} (hu : 0 < u) : 0 < psi410 u := by
  rw [psi410_eq_rationalized hu]; positivity

private lemma lt_psi410_of_pos {u : ℝ} (hu : 0 < u) : u < psi410 u := by
  rw [psi410_eq_rationalized hu]
  set r : ℝ := Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u)
  have hr_lt : r < u ^ 2 + 3 * u + 2 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith [sq_nonneg u]
  have h1 : (u + 1) ^ 2 / 2 < 2 * (u + 1) ^ 4 / (r + u ^ 2 + 3 * u) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg u, sq_nonneg (u + 1)]
  exact lt_trans (by nlinarith [sq_nonneg u]) h1

/-- Value of `psi410` at `u = 1 / 2`: `psi410 (1 / 2) = 81 / 32`. -/
theorem psi410_half : psi410 (1 / 2) = 81 / 32 := by
  rw [psi410_apply]
  have hsq : (1 / 2 : ℝ) ^ 4 + 6 * (1 / 2) ^ 3 + 9 * (1 / 2) ^ 2 + 4 * (1 / 2) = (9 / 4) ^ 2 := by
    norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num

/-- At `lam = 81 / 32` and `k = 4`, the unique translation-invariant solution is `16 / 81`. -/
theorem tiSol_four_81_div_32 : tiSol 4 (81 / 32) = 16 / 81 := by
  symm; refine tiSol_unique (by norm_num) ?_; rw [tiFixedEq_iff]; norm_num

private lemma psi410_quadratic_iff {u lam : ℝ} (hu : 0 < u) (hlam : 0 < lam) :
    u * lam ^ 2 + u * (u + 3) * (u + 1) ^ 4 * lam - (u + 1) ^ 8 = 0 ↔ psi410 u = lam := by
  rw [psi410_apply]
  set r : ℝ := Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u)
  have hrad_pos : 0 < u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
  have hr_sq : r ^ 2 = u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u := Real.sq_sqrt hrad_pos.le
  set p₁ : ℝ := ((u + 1) ^ 4 / (2 * u)) * (r - u ^ 2 - 3 * u)
  set p₂ : ℝ := ((u + 1) ^ 4 / (2 * u)) * (r + u ^ 2 + 3 * u)
  have hp₂_pos : 0 < p₂ := by dsimp [p₂]; positivity
  have hfac : u * lam ^ 2 + u * (u + 3) * (u + 1) ^ 4 * lam - (u + 1) ^ 8 =
      u * (lam - p₁) * (lam + p₂) := by
    rw [← sub_eq_zero]; dsimp [p₁, p₂]; field_simp [hu.ne']; ring_nf; rw [hr_sq]; ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  refine ⟨?_, fun h ↦ Or.inl (Or.inr (sub_eq_zero.mpr h.symm))⟩
  rintro ((rfl | h1) | h2)
  · exact False.elim (hu.ne' rfl)
  · exact (sub_eq_zero.mp h1).symm
  · linarith

/-- Exact parametric equivalence for non-diagonal positive solutions of `AltSol 4 1 0 lam x y`. -/
theorem altSol_4_1_0_iff_psi410 {lam x y : ℝ} (hlam : 0 < lam) :
    (AltSol 4 1 0 lam x y ∧ x ≠ y) ↔
      let u := lam * x
      0 < u ∧ u ≠ 1 / 2 ∧ psi410 u = lam ∧ x = u / lam ∧ y = (1 + u)⁻¹ ^ 4 := by
  constructor
  · rintro ⟨hsol, hne⟩
    have hrat := altSol_ratio_le (by omega : 1 ≤ 4) (by omega : 0 ≤ 4) (by omega : 1 + 0 ≤ 4)
      hlam hsol
    rw [show 4 - 1 - 0 = 3 by decide] at hrat
    have hsub := sub_mul_altRatioPoly 3 lam x y
    rw [altRatioPoly_three, sub_eq_zero.mpr hrat] at hsub
    have hpoly : lam ^ 2 * x * y * (3 + lam * (x + y)) = 1 := by
      linarith [(mul_eq_zero.mp hsub.symm).resolve_left (sub_ne_zero.mpr hne.symm)]
    obtain ⟨hx_pos, _, _, hy_eq⟩ := (altSol_iff 4 1 0 lam x y).mp hsol
    rw [pow_zero, one_mul, show 4 - 0 = 4 by decide] at hy_eq
    dsimp only
    set u : ℝ := lam * x
    have hu_pos : 0 < u := mul_pos hlam hx_pos
    have hu1_pos : 0 < 1 + u := by linarith
    have hx_eq' : x = u / lam := by dsimp [u]; field_simp [hlam.ne']
    have hquad : u * lam ^ 2 + u * (u + 3) * (u + 1) ^ 4 * lam - (u + 1) ^ 8 = 0 := by
      have hsub1 : u * (lam * (1 + u)⁻¹ ^ 4) * (3 + u + lam * (1 + u)⁻¹ ^ 4) = 1 :=
        (by rw [hy_eq]; dsimp [u]; ring :
          _ = lam ^ 2 * x * y * (3 + lam * (x + y))).trans hpoly
      rw [inv_pow] at hsub1; field_simp [pow_ne_zero 4 hu1_pos.ne'] at hsub1; linarith
    have hpsi : psi410 u = lam := (psi410_quadratic_iff hu_pos hlam).mp hquad
    have hu_ne : u ≠ 1 / 2 := by
      rintro hu_half
      have hlam_eq : lam = 81 / 32 := by rw [← hpsi, hu_half, psi410_half]
      have hx_val : x = 16 / 81 := by rw [hx_eq', hu_half, hlam_eq]; norm_num
      have hy_val : y = 16 / 81 := by rw [hy_eq, hu_half]; norm_num
      exact hne (hx_val.trans hy_val.symm)
    exact ⟨hu_pos, hu_ne, hpsi, hx_eq', hy_eq⟩
  · dsimp only
    rintro ⟨hu_pos, hu_ne, hpsi, hx_eq', hy_eq⟩
    set u : ℝ := lam * x
    have hu1_pos : 0 < 1 + u := by linarith
    have hx_pos : 0 < x := by rw [hx_eq']; positivity
    have hy_pos : 0 < y := by rw [hy_eq]; positivity
    have hquad := (psi410_quadratic_iff hu_pos hlam).mpr hpsi
    have hpoly : lam ^ 2 * x * y * (3 + lam * (x + y)) = 1 := by
      have h2 : u * (lam * (1 + u)⁻¹ ^ 4) * (3 + u + lam * (1 + u)⁻¹ ^ 4) = 1 := by
        rw [inv_pow]; field_simp [pow_ne_zero 4 hu1_pos.ne']; linarith
      exact (by rw [hy_eq]; dsimp [u]; ring :
        _ = u * (lam * (1 + u)⁻¹ ^ 4) * (3 + u + lam * (1 + u)⁻¹ ^ 4)).trans h2
    have hrat : x * (1 + lam * y) ^ 3 = y * (1 + lam * x) ^ 3 := by
      have hsub := sub_mul_altRatioPoly 3 lam x y
      rw [altRatioPoly_three, hpoly, sub_self, mul_zero] at hsub
      exact sub_eq_zero.mp hsub
    have hay : 0 < 1 + lam * y := by positivity
    have hx_eq : x = (1 + lam * x)⁻¹ ^ 1 * (1 + lam * y)⁻¹ ^ (4 - 1) := by
      rw [pow_one, show 4 - 1 = 3 by decide, inv_pow]
      have hmul : x * (1 + lam * y) ^ 3 = (1 + lam * x)⁻¹ := by
        rw [hrat, hy_eq, show 1 + lam * x = 1 + u from rfl, inv_pow]; field_simp [hu1_pos.ne']
      have hmul' : x * (1 + lam * y) ^ 3 * (1 + u) = 1 := by
        rw [hmul, show 1 + lam * x = 1 + u from rfl, inv_mul_cancel₀ hu1_pos.ne']
      field_simp [hu1_pos.ne', hay.ne']; linear_combination hmul'
    have hy_eq' : y = (1 + lam * y)⁻¹ ^ 0 * (1 + lam * x)⁻¹ ^ (4 - 0) := by
      rw [pow_zero, one_mul, show 4 - 0 = 4 by decide]; exact hy_eq
    have hne : x ≠ y := by
      intro hxy
      have hu_eq : u ^ 2 * (3 + 2 * u) = 1 :=
        (by dsimp [u]; rw [hxy]; ring : _ = lam ^ 2 * x * y * (3 + lam * (x + y))).trans hpoly
      have hfac : (2 * u - 1) * (u + 1) ^ 2 = 0 := by linarith
      have h2u : 2 * u - 1 = 0 :=
        (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 (by linarith : u + 1 ≠ 0))
      exact hu_ne (by linarith)
    exact ⟨(altSol_iff 4 1 0 lam x y).mpr ⟨hx_pos, hy_pos, hx_eq, hy_eq'⟩, hne⟩

/-! ### Section 2: Derivatives, Line 465 Erratum, and Strict Convexity -/

/-- Exact first derivative `ψ'(u)` of `psi410` on `(0, ∞)`, with denominator
`2 * u * √(u ^ 2 + 4 * u)` retaining the factor `u`. -/
noncomputable def psi410Deriv (u : ℝ) : ℝ :=
  (u + 1) ^ 3 *
    (-(5 * u ^ 2 + 13 * u) * Real.sqrt (u ^ 2 + 4 * u) + 5 * u ^ 3 + 23 * u ^ 2 + 16 * u - 2) /
      (2 * u * Real.sqrt (u ^ 2 + 4 * u))

/-- Unapplied definitional expansion of `psi410Deriv`. -/
theorem psi410Deriv_def :
    psi410Deriv = fun u ↦
      (u + 1) ^ 3 *
        (-(5 * u ^ 2 + 13 * u) * Real.sqrt (u ^ 2 + 4 * u) +
          5 * u ^ 3 + 23 * u ^ 2 + 16 * u - 2) / (2 * u * Real.sqrt (u ^ 2 + 4 * u)) := by
  rfl

/-- Pointwise evaluation formula for `psi410Deriv`. -/
@[simp, grind =]
theorem psi410Deriv_apply (u : ℝ) :
    psi410Deriv u =
      (u + 1) ^ 3 *
        (-(5 * u ^ 2 + 13 * u) * Real.sqrt (u ^ 2 + 4 * u) +
          5 * u ^ 3 + 23 * u ^ 2 + 16 * u - 2) / (2 * u * Real.sqrt (u ^ 2 + 4 * u)) := by
  rfl

/-- Exact derivative of `psi410` at every `u > 0`, retaining the factor `u` in the denominator
`2 * u * √(u ^ 2 + 4 * u)`. -/
theorem hasDerivAt_psi410 {u : ℝ} (hu : 0 < u) : HasDerivAt psi410 (psi410Deriv u) u := by
  let f₁ : ℝ → ℝ := fun t ↦
    (t + 1) ^ 5 * Real.sqrt (t ^ 2 + 4 * t) / (2 * t) - (t + 1) ^ 4 * (t + 3) / 2
  have hev : psi410 =ᶠ[𝓝 u] f₁ := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    have ht_pos : 0 < t := ht
    rw [psi410_apply, sqrt_quartic_eq_of_nonneg ht_pos.le]
    dsimp only [f₁]; field_simp [ht_pos.ne']; ring
  have hrad_pos : 0 < u ^ 2 + 4 * u := by positivity
  set s : ℝ := Real.sqrt (u ^ 2 + 4 * u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = u ^ 2 + 4 * u := Real.sq_sqrt hrad_pos.le
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 u := by
    simpa using (hasDerivAt_id u).add_const (1 : ℝ)
  have hp5 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 5) (5 * (u + 1) ^ 4 * 1) u := h1.pow 5
  have h4t : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 u := by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have hnum := hp5.fun_mul (((hasDerivAt_pow 2 u).fun_add h4t).sqrt hrad_pos.ne')
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hdiv := hnum.fun_div hden (by positivity : 2 * u ≠ 0)
  have hp4 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 4) (4 * (u + 1) ^ 3 * 1) u := h1.pow 4
  have hlin3 : HasDerivAt (fun t : ℝ ↦ t + 3) 1 u := by
    simpa using (hasDerivAt_id u).add_const (3 : ℝ)
  have hpoly := (hp4.fun_mul hlin3).div_const 2
  refine ((hdiv.fun_sub hpoly).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [psi410Deriv_apply, show Real.sqrt (u ^ 2 + 4 * u) = s from rfl, ← sub_eq_zero]
  field_simp [hu.ne', hs_pos.ne']; ring_nf; rw [hs_sq]; ring

private lemma poly_deriv_pos_iff {u : ℝ} (hu : 0 < u) :
    0 < 5 * u ^ 3 + 23 * u ^ 2 + 16 * u - 2 ↔ (Real.sqrt 91 - 9) / 5 < u := by
  have hfac : 5 * u ^ 3 + 23 * u ^ 2 + 16 * u - 2 = (u + 1) * (5 * u ^ 2 + 18 * u - 2) := by ring
  rw [hfac, mul_pos_iff_of_pos_left (by linarith : 0 < u + 1)]
  have h59 : 0 < 5 * u + 9 := by linarith
  have hsq : 5 * (5 * u ^ 2 + 18 * u - 2) = (5 * u + 9) ^ 2 - 91 := by ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [(Real.sqrt_lt' h59).mpr (by nlinarith [hsq] : 91 < (5 * u + 9) ^ 2)]
  · have hlt : 91 < (5 * u + 9) ^ 2 := by
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 91)]
      exact pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg 91) (by decide)
    nlinarith [hsq]

/-- Sign characterization of `psi410Deriv u` for `u > 0`:
for `u ≤ (√91 - 9) / 5`, `psi410Deriv u < 0`; for `(√91 - 9) / 5 < u`, the sign of
`psi410Deriv u` matches the sign of `10 * u ^ 3 + 41 * u ^ 2 - 16 * u + 1`. -/
theorem psi410Deriv_sign_iff {u : ℝ} (hu : 0 < u) :
    (psi410Deriv u = 0 ↔
      (Real.sqrt 91 - 9) / 5 < u ∧ 10 * u ^ 3 + 41 * u ^ 2 - 16 * u + 1 = 0) ∧
    (psi410Deriv u < 0 ↔
      u ≤ (Real.sqrt 91 - 9) / 5 ∨ 10 * u ^ 3 + 41 * u ^ 2 - 16 * u + 1 < 0) ∧
    (0 < psi410Deriv u ↔
      (Real.sqrt 91 - 9) / 5 < u ∧ 0 < 10 * u ^ 3 + 41 * u ^ 2 - 16 * u + 1) := by
  set s : ℝ := Real.sqrt (u ^ 2 + 4 * u)
  set P : ℝ := 5 * u ^ 3 + 23 * u ^ 2 + 16 * u - 2
  set Q : ℝ := (5 * u ^ 2 + 13 * u) * s
  have hrad_pos : 0 < u ^ 2 + 4 * u := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = u ^ 2 + 4 * u := Real.sq_sqrt hrad_pos.le
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hpre_pos : 0 < (u + 1) ^ 3 := by positivity
  have hden_pos : 0 < 2 * u * s := by positivity
  have hderiv_eq : psi410Deriv u = (u + 1) ^ 3 * (P - Q) / (2 * u * s) := by
    rw [psi410Deriv_apply]; dsimp [P, Q, s]; ring_nf
  have hPQ_diff : (P - Q) * (P + Q) = 4 * (10 * u ^ 3 + 41 * u ^ 2 - 16 * u + 1) := by
    calc
      (P - Q) * (P + Q) = P ^ 2 - (5 * u ^ 2 + 13 * u) ^ 2 * s ^ 2 := by dsimp [Q]; ring
      _ = 4 * (10 * u ^ 3 + 41 * u ^ 2 - 16 * u + 1) := by rw [hs_sq]; dsimp [P]; ring
  have hP_pos_iff : 0 < P ↔ (Real.sqrt 91 - 9) / 5 < u := poly_deriv_pos_iff hu
  have hzero_iff : psi410Deriv u = 0 ↔ P - Q = 0 := by
    rw [hderiv_eq, div_eq_zero_iff, mul_eq_zero]; simp [hden_pos.ne', hpre_pos.ne']
  have hneg_iff : psi410Deriv u < 0 ↔ P - Q < 0 := by
    rw [hderiv_eq, div_lt_iff₀ hden_pos, zero_mul]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpre_pos h⟩
  have hpos_iff : 0 < psi410Deriv u ↔ 0 < P - Q := by
    rw [hderiv_eq, lt_div_iff₀ hden_pos, zero_mul]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hpre_pos h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hzero_iff]
    refine ⟨fun hPQ ↦ ⟨hP_pos_iff.mp (by linarith), by nlinarith [hPQ_diff]⟩, fun ⟨hgt, hc⟩ ↦ ?_⟩
    have hP : 0 < P := hP_pos_iff.mpr hgt
    exact (mul_eq_zero.mp (by linarith [hPQ_diff] : (P - Q) * (P + Q) = 0)).resolve_right
      (by linarith)
  · rw [hneg_iff]
    by_cases hgt : (Real.sqrt 91 - 9) / 5 < u
    · have hsum : 0 < P + Q := by linarith [hP_pos_iff.mpr hgt]
      refine ⟨fun hPQ ↦ Or.inr (by nlinarith [hPQ_diff, mul_neg_of_neg_of_pos hPQ hsum]), ?_⟩
      rintro (hle | hcubic)
      · exact False.elim ((not_le.mpr hgt) hle)
      · nlinarith [hPQ_diff, hsum]
    · have hP_le : P ≤ 0 := not_lt.mp fun hP ↦ hgt (hP_pos_iff.mp hP)
      exact ⟨fun _ ↦ Or.inl (not_lt.mp hgt), fun _ ↦ by linarith⟩
  · rw [hpos_iff]
    refine ⟨fun hPQ ↦ ?_, fun ⟨hgt, _⟩ ↦ ?_⟩
    · have hP : 0 < P := by linarith
      exact ⟨hP_pos_iff.mp hP, by nlinarith [hPQ_diff, mul_pos hPQ (by linarith : 0 < P + Q)]⟩
    · nlinarith [hPQ_diff, hP_pos_iff.mpr hgt]

/-- Numerator `h(u)` appearing in the exact second derivative
`ψ''(u) = 2 * h(u) / (u * (u + 1) * √(u ^ 2 + 4 * u) ^ 3)`. -/
noncomputable def h410 (u : ℝ) : ℝ :=
  5 * u ^ 8 + 56 * u ^ 7 + 234 * u ^ 6 + 463 * u ^ 5 + 460 * u ^ 4 +
      210 * u ^ 3 + 26 * u ^ 2 - u + 3 -
    (5 * u ^ 2 + 11 * u) * Real.sqrt ((u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) ^ 3)

/-- Unapplied definitional expansion of `h410`. -/
theorem h410_def :
    h410 = fun u ↦
      5 * u ^ 8 + 56 * u ^ 7 + 234 * u ^ 6 + 463 * u ^ 5 + 460 * u ^ 4 +
          210 * u ^ 3 + 26 * u ^ 2 - u + 3 -
        (5 * u ^ 2 + 11 * u) * Real.sqrt ((u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) ^ 3) := by
  rfl

/-- Pointwise evaluation formula for `h410`. -/
@[simp, grind =]
theorem h410_apply (u : ℝ) :
    h410 u =
      5 * u ^ 8 + 56 * u ^ 7 + 234 * u ^ 6 + 463 * u ^ 5 + 460 * u ^ 4 +
          210 * u ^ 3 + 26 * u ^ 2 - u + 3 -
        (5 * u ^ 2 + 11 * u) * Real.sqrt ((u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) ^ 3) := by
  rfl

/-- Positivity of `h410 u` on `(0, ∞)` via its exact square-difference polynomial identity. -/
theorem h410_pos {u : ℝ} (hu : 0 < u) : 0 < h410 u := by
  rw [h410_apply]
  set A : ℝ :=
    5 * u ^ 8 + 56 * u ^ 7 + 234 * u ^ 6 + 463 * u ^ 5 + 460 * u ^ 4 +
      210 * u ^ 3 + 26 * u ^ 2 - u + 3
  set R : ℝ := u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u
  set B : ℝ := (5 * u ^ 2 + 11 * u) * Real.sqrt (R ^ 3)
  have hA_pos : 0 < A := by
    have hq : 0 < 26 * u ^ 2 - u + 3 := by nlinarith [sq_nonneg (u - 1 / 2)]
    dsimp [A]
    nlinarith [pow_pos hu 8, pow_pos hu 7, pow_pos hu 6, pow_pos hu 5, pow_pos hu 4, pow_pos hu 3]
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hdiff_id : A ^ 2 - B ^ 2 =
      10 * u ^ 13 + 182 * u ^ 12 + 1372 * u ^ 11 + 5505 * u ^ 10 + 12786 * u ^ 9 +
        17913 * u ^ 8 + 15564 * u ^ 7 + 9186 * u ^ 6 + 5034 * u ^ 5 + 3016 * u ^ 4 +
        1208 * u ^ 3 + 156 * u ^ 2 + (u - 3) ^ 2 := by
    dsimp [B]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hR_nonneg 3)]; dsimp [A, R]; ring
  have hdiff_pos : 0 < A ^ 2 - B ^ 2 := by
    rw [hdiff_id]
    have h2 : 0 < 156 * u ^ 2 := by positivity
    have h3 : 0 ≤ 10 * u ^ 13 + 182 * u ^ 12 + 1372 * u ^ 11 + 5505 * u ^ 10 + 12786 * u ^ 9 +
        17913 * u ^ 8 + 15564 * u ^ 7 + 9186 * u ^ 6 + 5034 * u ^ 5 + 3016 * u ^ 4 +
        1208 * u ^ 3 := by positivity
    linarith [sq_nonneg (u - 3)]
  nlinarith

/-- Exact second derivative of `psi410` (derivative of `psi410Deriv`) on `(0, ∞)`. -/
theorem hasDerivAt_psi410Deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt psi410Deriv (2 * h410 u / (u * (u + 1) * Real.sqrt (u ^ 2 + 4 * u) ^ 3)) u := by
  let g₁ : ℝ → ℝ := fun t ↦
    (t + 1) ^ 4 * (5 * t ^ 2 + 18 * t - 2) / (2 * t * Real.sqrt (t ^ 2 + 4 * t)) -
      (t + 1) ^ 3 * (5 * t + 13) / 2
  have hev : psi410Deriv =ᶠ[𝓝 u] g₁ := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    have ht_pos : 0 < t := ht
    have hs_pos : 0 < Real.sqrt (t ^ 2 + 4 * t) := Real.sqrt_pos.mpr (by positivity)
    rw [psi410Deriv_apply]; dsimp only [g₁]; field_simp [ht_pos.ne', hs_pos.ne']; ring
  have hrad_pos : 0 < u ^ 2 + 4 * u := by positivity
  set s : ℝ := Real.sqrt (u ^ 2 + 4 * u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = u ^ 2 + 4 * u := Real.sq_sqrt hrad_pos.le
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 u := by
    simpa using (hasDerivAt_id u).add_const (1 : ℝ)
  have hp4 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 4) (4 * (u + 1) ^ 3 * 1) u := h1.pow 4
  have h18t : HasDerivAt (fun t : ℝ ↦ 18 * t) 18 u := by
    simpa using (hasDerivAt_id u).const_mul (18 : ℝ)
  have hnum := hp4.fun_mul ((((hasDerivAt_pow 2 u).const_mul (5 : ℝ)).fun_add h18t).sub_const 2)
  have h4t : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 u := by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hden := h2t.fun_mul (((hasDerivAt_pow 2 u).fun_add h4t).sqrt hrad_pos.ne')
  have hdiv := hnum.fun_div hden (by positivity : 2 * u * s ≠ 0)
  have hp3 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 3) (3 * (u + 1) ^ 2 * 1) u := h1.pow 3
  have hlin5 : HasDerivAt (fun t : ℝ ↦ 5 * t + 13) 5 u := by
    simpa using ((hasDerivAt_id u).const_mul (5 : ℝ)).add_const (13 : ℝ)
  have hpoly := (hp3.fun_mul hlin5).div_const 2
  refine ((hdiv.fun_sub hpoly).congr_of_eventuallyEq hev).congr_deriv ?_
  have hR_eq : u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u = (u + 1) ^ 2 * s ^ 2 := by rw [hs_sq]; ring
  have hR3 : Real.sqrt ((u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) ^ 3) = (u + 1) ^ 3 * s ^ 3 := by
    rw [hR_eq, show ((u + 1) ^ 2 * s ^ 2) ^ 3 = ((u + 1) ^ 3 * s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg hs_pos.le 3))
  rw [h410_apply, hR3, show Real.sqrt (u ^ 2 + 4 * u) = s from rfl, ← sub_eq_zero]
  field_simp [hu.ne', (by linarith : u + 1 ≠ 0), hs_pos.ne']; ring_nf; rw [hs_sq]; ring

private lemma continuousOn_psi410Deriv : ContinuousOn psi410Deriv (Set.Ioi 0) := fun _ hu ↦
  (hasDerivAt_psi410Deriv hu).continuousAt.continuousWithinAt

private lemma continuousOn_psi410 : ContinuousOn psi410 (Set.Ioi 0) := fun _ hu ↦
  (hasDerivAt_psi410 hu).continuousAt.continuousWithinAt

/-- `psi410Deriv` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_psi410Deriv : StrictMonoOn psi410Deriv (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_psi410Deriv ?_
  rw [interior_Ioi]
  intro u hu
  have hu_pos : 0 < u := hu
  rw [(hasDerivAt_psi410Deriv hu_pos).deriv]
  have hs_pos : 0 < Real.sqrt (u ^ 2 + 4 * u) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (mul_pos zero_lt_two (h410_pos hu_pos))
    (mul_pos (mul_pos hu_pos (by linarith)) (pow_pos hs_pos 3))

/-- `psi410` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_psi410 : StrictConvexOn ℝ (Set.Ioi 0) psi410 := by
  have hmono : StrictMonoOn (deriv psi410) (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]
    exact strictMonoOn_psi410Deriv.congr fun u hu ↦ (hasDerivAt_psi410 hu).deriv.symm
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) continuousOn_psi410

/-! ### Section 3: Critical Point `uStar410`, Monotonicity, Limits, and `lamCrit410` Bounds -/

private lemma sqrt91_lt : (Real.sqrt 91 - 9) / 5 < 28 / 100 := by
  linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (91 : ℝ) < (104 / 10) ^ 2)]

private lemma psi410Deriv_028_neg : psi410Deriv (28 / 100) < 0 := by
  rw [(psi410Deriv_sign_iff (by norm_num)).2.1]; right; norm_num

private lemma psi410Deriv_0285_pos : 0 < psi410Deriv (285 / 1000) := by
  rw [(psi410Deriv_sign_iff (by norm_num)).2.2]
  exact ⟨lt_trans sqrt91_lt (by norm_num), by norm_num⟩

private lemma psi410Deriv_029_pos : 0 < psi410Deriv (29 / 100) := by
  rw [(psi410Deriv_sign_iff (by norm_num)).2.2]
  exact ⟨lt_trans sqrt91_lt (by norm_num), by norm_num⟩

/-- Existence and uniqueness of the positive critical point of `psi410` in `(0.28, 0.29)`. -/
theorem existsUnique_psi410Deriv_eq_zero :
    ∃! u : ℝ, u ∈ Set.Ioo (28 / 100 : ℝ) (29 / 100) ∧ psi410Deriv u = 0 := by
  have hcont : ContinuousOn psi410Deriv (Set.Icc (28 / 100) (29 / 100)) :=
    continuousOn_psi410Deriv.mono fun _ hu ↦ lt_of_lt_of_le (by norm_num) hu.1
  obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc (by norm_num) hcont
    ⟨psi410Deriv_028_neg.le, psi410Deriv_029_pos.le⟩
  have hu_gt : (28 / 100 : ℝ) < u := lt_of_le_of_ne hu_Icc.1 fun h ↦ by
    linarith [h ▸ hu_eq, psi410Deriv_028_neg]
  have hu_lt : u < (29 / 100 : ℝ) := lt_of_le_of_ne hu_Icc.2 fun h ↦ by
    linarith [h ▸ hu_eq, psi410Deriv_029_pos]
  refine ⟨u, ⟨⟨hu_gt, hu_lt⟩, hu_eq⟩, fun v ⟨hv_Ioo, hv_eq⟩ ↦ ?_⟩
  exact strictMonoOn_psi410Deriv.injOn (lt_trans (by norm_num) hv_Ioo.1)
    (lt_trans (by norm_num) hu_gt) (hv_eq.trans hu_eq.symm)

/-- Unique positive root `u_* ∈ (0.28, 0.29)` of `psi410Deriv u = 0`, where `psi410` attains its
global minimum on `(0, ∞)`. -/
noncomputable def uStar410 : ℝ :=
  existsUnique_psi410Deriv_eq_zero.choose

/-- Definitional characterization of `uStar410`. -/
theorem uStar410_def : uStar410 = existsUnique_psi410Deriv_eq_zero.choose := by rfl

/-- `uStar410` lies in the open interval `(0.28, 0.29)`. -/
theorem uStar410_mem_Ioo : uStar410 ∈ Set.Ioo (28 / 100 : ℝ) (29 / 100) :=
  existsUnique_psi410Deriv_eq_zero.choose_spec.1.1

/-- `uStar410` is strictly positive. -/
theorem uStar410_pos : 0 < uStar410 :=
  lt_trans (by norm_num) uStar410_mem_Ioo.1

/-- `psi410Deriv uStar410 = 0`. -/
theorem psi410Deriv_uStar410 : psi410Deriv uStar410 = 0 :=
  existsUnique_psi410Deriv_eq_zero.choose_spec.1.2

/-- Uniqueness of `uStar410` among all positive roots of `psi410Deriv u = 0`. -/
theorem uStar410_unique {u : ℝ} (hu : 0 < u) (hderiv : psi410Deriv u = 0) : u = uStar410 :=
  strictMonoOn_psi410Deriv.injOn hu uStar410_pos (hderiv.trans psi410Deriv_uStar410.symm)

/-- Critical activity threshold `λ_{cr} = ψ(u_*)` for `k = 4`, `(m, r) = (1, 0)` and `(0, 1)`. -/
noncomputable def lamCrit410 : ℝ :=
  psi410 uStar410

/-- Definitional expansion of `lamCrit410`. -/
theorem lamCrit410_def : lamCrit410 = psi410 uStar410 := by rfl

/-- `lamCrit410` is strictly positive. -/
theorem lamCrit410_pos : 0 < lamCrit410 :=
  psi410_pos uStar410_pos

/-- `psi410` is strictly decreasing on `(0, uStar410]`. -/
theorem strictAntiOn_psi410 : StrictAntiOn psi410 (Set.Ioc 0 uStar410) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 uStar410)
    (continuousOn_psi410.mono fun _ hx ↦ hx.1) ?_
  rw [interior_Ioc]
  intro u hu
  rw [(hasDerivAt_psi410 hu.1).deriv, ← psi410Deriv_uStar410]
  exact strictMonoOn_psi410Deriv hu.1 uStar410_pos hu.2

/-- `psi410` is strictly increasing on `[uStar410, ∞)`. -/
theorem strictMonoOn_psi410 : StrictMonoOn psi410 (Set.Ici uStar410) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici uStar410)
    (continuousOn_psi410.mono fun _ hx ↦ lt_of_lt_of_le uStar410_pos hx) ?_
  rw [interior_Ici]
  intro u hu
  have hu_pos : 0 < u := lt_trans uStar410_pos hu
  rw [(hasDerivAt_psi410 hu_pos).deriv, ← psi410Deriv_uStar410]
  exact strictMonoOn_psi410Deriv uStar410_pos hu_pos hu

/-- Global minimum characterization of `psi410` on `(0, ∞)`. -/
theorem lamCrit410_le_psi410 {u : ℝ} (hu : 0 < u) :
    lamCrit410 ≤ psi410 u ∧ (psi410 u = lamCrit410 ↔ u = uStar410) := by
  rw [lamCrit410_def]
  rcases lt_trichotomy u uStar410 with hlt | rfl | hgt
  · have hstrict := strictAntiOn_psi410 ⟨hu, hlt.le⟩ ⟨uStar410_pos, le_rfl⟩ hlt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hlt.ne⟩⟩
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hstrict := strictMonoOn_psi410 le_rfl hgt.le hgt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hgt.ne'⟩⟩

/-- As `u → 0⁺`, `psi410 u → +∞`. -/
theorem tendsto_psi410_nhdsGT_zero : Tendsto psi410 (𝓝[>] 0) atTop := by
  let d : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 4 + 6 * u ^ 3 + 9 * u ^ 2 + 4 * u) + u ^ 2 + 3 * u
  have hd_cont : Continuous d := by dsimp [d]; fun_prop
  have hd_tend : Tendsto d (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d
      ((hd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp [d])) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : 0 < u := hu; change 0 < d u; dsimp [d]; positivity
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_inv_nhdsGT_zero.comp hd_tend)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := hu
  rw [Function.comp_apply, psi410_eq_rationalized hu_pos, inv_eq_one_div]
  have hd_pos : 0 < d u := by dsimp [d]; positivity
  have h1 : (1 : ℝ) ≤ (u + 1) ^ 4 := one_le_pow₀ (by linarith)
  exact div_le_div_of_nonneg_right (by linarith) hd_pos.le

/-- As `u → +∞`, `psi410 u → +∞`. -/
theorem tendsto_psi410_atTop : Tendsto psi410 atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (lt_psi410_of_pos hu).le

/-- Numerical bounds `2.31 < lamCrit410 < 2.32` for the critical threshold `lamCrit410`. -/
theorem lamCrit410_bounds : 2.31 < lamCrit410 ∧ lamCrit410 < 2.32 := by
  set u₁ : ℝ := 285 / 1000
  have hu₁_pos : 0 < u₁ := by norm_num
  have hrad_lo : (1105 / 1000 : ℝ) < Real.sqrt (u₁ ^ 2 + 4 * u₁) := by
    apply Real.lt_sqrt_of_sq_lt; dsimp [u₁]; norm_num
  have hrad_hi : Real.sqrt (u₁ ^ 2 + 4 * u₁) < 1106 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; dsimp [u₁]; norm_num
  have hden_pos : 0 < (u₁ + 1) * Real.sqrt (u₁ ^ 2 + 4 * u₁) + u₁ ^ 2 + 3 * u₁ := by positivity
  have hpsi_lo : (2312 / 1000 : ℝ) < psi410 u₁ := by
    rw [psi410_eq_div_sqrt hu₁_pos, lt_div_iff₀ hden_pos]
    have h1 := mul_lt_mul_of_pos_left hrad_hi (by norm_num : (0 : ℝ) < u₁ + 1)
    have h2 : (2312 / 1000 : ℝ) * ((u₁ + 1) * (1106 / 1000) + u₁ ^ 2 + 3 * u₁) <
        2 * (u₁ + 1) ^ 4 := by dsimp [u₁]; norm_num
    nlinarith
  have hpsi_hi : psi410 u₁ < 2.32 := by
    rw [psi410_eq_div_sqrt hu₁_pos, div_lt_iff₀ hden_pos]
    have h1 := mul_lt_mul_of_pos_left hrad_lo (by norm_num : (0 : ℝ) < u₁ + 1)
    have h2 : 2 * (u₁ + 1) ^ 4 <
        (2.32 : ℝ) * ((u₁ + 1) * (1105 / 1000) + u₁ ^ 2 + 3 * u₁) := by dsimp [u₁]; norm_num
    nlinarith
  have hupper : lamCrit410 < 2.32 := lt_of_le_of_lt (lamCrit410_le_psi410 hu₁_pos).1 hpsi_hi
  have huStar_lt_u₁ : uStar410 < u₁ := by
    by_contra hle
    have hderiv_le := strictMonoOn_psi410Deriv.monotoneOn hu₁_pos uStar410_pos (not_lt.mp hle)
    dsimp [u₁] at hderiv_le
    linarith [psi410Deriv_uStar410, psi410Deriv_0285_pos]
  have hderiv_u₁_lt : psi410Deriv u₁ < 2 / 10 := by
    rw [psi410Deriv_apply]
    have hs_pos : 0 < Real.sqrt (u₁ ^ 2 + 4 * u₁) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ (by positivity : 0 < 2 * u₁ * Real.sqrt (u₁ ^ 2 + 4 * u₁))]
    have hmul := mul_lt_mul_of_pos_left hrad_lo
      (by dsimp [u₁]; norm_num : 0 < 5 * u₁ ^ 2 + 13 * u₁)
    have hnum_lt :
        (u₁ + 1) ^ 3 * (-(5 * u₁ ^ 2 + 13 * u₁) * Real.sqrt (u₁ ^ 2 + 4 * u₁) +
          5 * u₁ ^ 3 + 23 * u₁ ^ 2 + 16 * u₁ - 2) <
        (u₁ + 1) ^ 3 * (-(5 * u₁ ^ 2 + 13 * u₁) * (1105 / 1000) +
          5 * u₁ ^ 3 + 23 * u₁ ^ 2 + 16 * u₁ - 2) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have hnum_bound :
        (u₁ + 1) ^ 3 * (-(5 * u₁ ^ 2 + 13 * u₁) * (1105 / 1000) +
          5 * u₁ ^ 3 + 23 * u₁ ^ 2 + 16 * u₁ - 2) <
        (2 / 10 : ℝ) * (2 * u₁ * (1105 / 1000)) := by dsimp [u₁]; norm_num
    have hden_lo : (2 / 10 : ℝ) * (2 * u₁ * (1105 / 1000)) <
        (2 / 10 : ℝ) * (2 * u₁ * Real.sqrt (u₁ ^ 2 + 4 * u₁)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrad_lo (by norm_num)) (by norm_num)
    linarith
  obtain ⟨c, hc_Ioo, hc_slope⟩ := exists_hasDerivAt_eq_slope psi410 psi410Deriv huStar_lt_u₁
    (continuousOn_psi410.mono fun _ ht ↦ lt_of_lt_of_le uStar410_pos ht.1)
    fun _ ht ↦ hasDerivAt_psi410 (lt_trans uStar410_pos ht.1)
  have hc_lt : psi410Deriv c < 2 / 10 :=
    lt_trans (strictMonoOn_psi410Deriv (lt_trans uStar410_pos hc_Ioo.1) hu₁_pos hc_Ioo.2)
      hderiv_u₁_lt
  have hdiff_pos : 0 < u₁ - uStar410 := sub_pos.mpr huStar_lt_u₁
  have hdiff_lt : u₁ - uStar410 < 5 / 1000 := by dsimp [u₁]; linarith [uStar410_mem_Ioo.1]
  have hgap : psi410 u₁ - lamCrit410 < 1 / 1000 := by
    rw [lamCrit410_def, show psi410 u₁ - psi410 uStar410 = psi410Deriv c * (u₁ - uStar410) by
      rw [hc_slope, div_mul_cancel₀ _ hdiff_pos.ne']]
    exact lt_trans (mul_lt_mul_of_pos_right hc_lt hdiff_pos)
      (by linarith [mul_lt_mul_of_pos_left hdiff_lt (by norm_num : (0 : ℝ) < 2 / 10)])
  exact ⟨by linarith, hupper⟩

private lemma existsUnique_psi410_eq_of_gt_crit {lam : ℝ} (hlam : lamCrit410 < lam) :
    (∃! u₁ : ℝ, u₁ ∈ Set.Ioo 0 uStar410 ∧ psi410 u₁ = lam) ∧
      (∃! u₂ : ℝ, uStar410 < u₂ ∧ psi410 u₂ = lam) := by
  constructor
  · have hmem_nhds : {u : ℝ | u ∈ Set.Ioo 0 uStar410 ∧ lam < psi410 u} ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem (Ioo_mem_nhdsGT uStar410_pos)
        (tendsto_psi410_nhdsGT_zero.eventually (eventually_gt_atTop lam))
    obtain ⟨a, ⟨ha_pos, ha_lt⟩, ha_gt⟩ := Filter.nonempty_of_mem hmem_nhds
    obtain ⟨u₁, hu₁_Icc, hu₁_eq⟩ := intermediate_value_Icc' ha_lt.le
      (continuousOn_psi410.mono fun _ hu ↦ lt_of_lt_of_le ha_pos hu.1)
      ⟨by rw [← lamCrit410_def]; exact hlam.le, ha_gt.le⟩
    have hu₁_lt : u₁ < uStar410 := lt_of_le_of_ne hu₁_Icc.2 fun h ↦ by
      rw [h, ← lamCrit410_def] at hu₁_eq; exact hlam.ne hu₁_eq
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le ha_pos hu₁_Icc.1
    refine ⟨u₁, ⟨⟨hu₁_pos, hu₁_lt⟩, hu₁_eq⟩, fun v ⟨hv_Ioo, hv_eq⟩ ↦ ?_⟩
    exact strictAntiOn_psi410.injOn ⟨hv_Ioo.1, hv_Ioo.2.le⟩ ⟨hu₁_pos, hu₁_lt.le⟩
      (hv_eq.trans hu₁_eq.symm)
  · obtain ⟨b, hb_gt, hb_lam⟩ := ((eventually_gt_atTop uStar410).and
      (tendsto_psi410_atTop.eventually (eventually_gt_atTop lam))).exists
    obtain ⟨u₂, hu₂_Icc, hu₂_eq⟩ := intermediate_value_Icc hb_gt.le
      (continuousOn_psi410.mono fun _ hu ↦ lt_of_lt_of_le uStar410_pos hu.1)
      ⟨by rw [← lamCrit410_def]; exact hlam.le, hb_lam.le⟩
    have hu₂_gt : uStar410 < u₂ := lt_of_le_of_ne hu₂_Icc.1 fun h ↦ by
      rw [← h, ← lamCrit410_def] at hu₂_eq; exact hlam.ne hu₂_eq
    refine ⟨u₂, ⟨hu₂_gt, hu₂_eq⟩, fun v ⟨hv_gt, hv_eq⟩ ↦ ?_⟩
    exact strictMonoOn_psi410.injOn hv_gt.le hu₂_gt.le (hv_eq.trans hu₂_eq.symm)

private lemma psi410_roots_of_gt_crit {lam : ℝ} (hlam : lamCrit410 < lam) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < uStar410 ∧ uStar410 < u₂ ∧ u₁ ≠ u₂ ∧
      {u : ℝ | 0 < u ∧ psi410 u = lam} = {u₁, u₂} := by
  obtain ⟨⟨u₁, ⟨hu₁_Ioo, hu₁_eq⟩, hu₁_uniq⟩, ⟨u₂, ⟨hu₂_gt, hu₂_eq⟩, hu₂_uniq⟩⟩ :=
    existsUnique_psi410_eq_of_gt_crit hlam
  refine ⟨u₁, u₂, hu₁_Ioo.1, hu₁_Ioo.2, hu₂_gt, (lt_trans hu₁_Ioo.2 hu₂_gt).ne, ?_⟩
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hu_pos, hu_eq⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy u uStar410 with hlt | rfl | hgt
    · exact Or.inl (hu₁_uniq u ⟨⟨hu_pos, hlt⟩, hu_eq⟩)
    · exfalso; rw [← lamCrit410_def] at hu_eq; exact hlam.ne hu_eq
    · exact Or.inr (hu₂_uniq u ⟨hgt, hu_eq⟩)
  · rintro (rfl | rfl)
    · exact ⟨hu₁_Ioo.1, hu₁_eq⟩
    · exact ⟨lt_trans uStar410_pos hu₂_gt, hu₂_eq⟩

/-! ### Section 4: Root-Multiplicity Counterexample, Statement 3, and Theorem 4(1) -/

/-- Counterexample in the `m + r = k - 3` (`n = 3`) regime at `k = 4, m = 1, r = 0` and
`lam = 81 / 32`: the translation-invariant root `tiSol 4 (81 / 32) = 16 / 81` satisfies the
root-multiplicity equation `3 * lam ^ 2 * x ^ 2 + 2 * lam ^ 3 * x ^ 3 = 1`, yet a non-diagonal
solution of `AltSol 4 1 0 lam` still exists. -/
theorem not_lines338_four_one_zero :
    let lam : ℝ := 81 / 32
    3 * lam ^ 2 * (tiSol 4 lam) ^ 2 + 2 * lam ^ 3 * (tiSol 4 lam) ^ 3 = 1 ∧
      ∃ x y : ℝ, x ≠ y ∧ AltSol 4 1 0 lam x y := by
  dsimp only
  refine ⟨by rw [tiSol_four_81_div_32]; norm_num, ?_⟩
  have hcrit_lt : lamCrit410 < 81 / 32 := lt_trans lamCrit410_bounds.2 (by norm_num)
  obtain ⟨u₁, ⟨hu₁_pos, hu₁_lt⟩, hu₁_eq⟩ := (existsUnique_psi410_eq_of_gt_crit hcrit_lt).1.exists
  have hu₁_ne : u₁ ≠ 1 / 2 := by
    linarith [lt_trans uStar410_mem_Ioo.2 (by norm_num : (29 / 100 : ℝ) < 1 / 2)]
  let x : ℝ := u₁ / (81 / 32)
  let y : ℝ := (1 + u₁)⁻¹ ^ 4
  have hlx : (81 / 32 : ℝ) * x = u₁ := by dsimp [x]; ring
  have hsol_ne : AltSol 4 1 0 (81 / 32) x y ∧ x ≠ y := by
    rw [altSol_4_1_0_iff_psi410 (by norm_num : (0 : ℝ) < 81 / 32)]
    dsimp only; rw [hlx]; exact ⟨hu₁_pos, hu₁_ne, hu₁_eq, rfl, rfl⟩
  exact ⟨x, y, hsol_ne.2, hsol_ne.1⟩

private noncomputable def psi410Pair (lam u : ℝ) : ℝ × ℝ := (u / lam, (1 + u)⁻¹ ^ 4)

private def psi410RootSet (lam : ℝ) : Set ℝ := {u : ℝ | 0 < u ∧ u ≠ 1 / 2 ∧ psi410 u = lam}

private lemma altSolSet_4_1_0_eq_insert_image {lam : ℝ} (hlam : 0 < lam) :
    AltSolSet 4 1 0 lam =
      insert (tiSol 4 lam, tiSol 4 lam) (psi410Pair lam '' psi410RootSet lam) := by
  ext ⟨x, y⟩
  simp only [mem_altSolSet, Set.mem_insert_iff, Prod.mk.injEq, Set.mem_image, psi410RootSet,
    Set.mem_ofPred_eq]
  constructor
  · intro hsol
    by_cases hxy : x = y
    · subst hxy
      have hti := (altSol_diag_iff_eq_tiSol (by decide) (by decide) hlam).mp hsol
      exact Or.inl ⟨hti, hti⟩
    · obtain ⟨hu0, hu_ne, hpsi, hx, hy⟩ := (altSol_4_1_0_iff_psi410 hlam).mp ⟨hsol, hxy⟩
      exact Or.inr ⟨lam * x, ⟨hu0, hu_ne, hpsi⟩, Prod.ext hx.symm hy.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨u, ⟨hu0, hu_ne, hpsi⟩, hpair⟩)
    · exact (altSol_diag_iff_eq_tiSol (by decide) (by decide) hlam).mpr rfl
    · dsimp [psi410Pair] at hpair
      injection hpair with hx hy
      have hlx : lam * x = u := by rw [← hx]; field_simp [hlam.ne']
      exact ((altSol_4_1_0_iff_psi410 hlam).mpr (by
        dsimp only; rw [hlx]; exact ⟨hu0, hu_ne, hpsi, hx.symm, hy.symm⟩)).1

private lemma altSolSet_4_0_1_eq_swap {lam : ℝ} :
    AltSolSet 4 0 1 lam = Prod.swap '' AltSolSet 4 1 0 lam := by
  ext ⟨x, y⟩
  simp only [mem_altSolSet, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun hsol ↦ ⟨y, x, altSol_swap.mp hsol, rfl, rfl⟩,
    fun ⟨_, _, hsol, h1, h2⟩ ↦ h1 ▸ h2 ▸ altSol_swap.mp hsol⟩

private lemma altSolSet_4_1_0_lt {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam < lamCrit410) :
    AltSolSet 4 1 0 lam = {(tiSol 4 lam, tiSol 4 lam)} := by
  rw [altSolSet_4_1_0_eq_insert_image hlam_pos]
  have hemp : psi410RootSet lam = ∅ := by
    ext u; simp only [psi410RootSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu0, _, hpsi⟩; linarith [(lamCrit410_le_psi410 hu0).1]
  simp [hemp]

/-- Subcritical solution classification (`0 < lam < lamCrit410`) for `k = 4` and `(m, r) = (1, 0)`
or `(0, 1)`: `AltSolSet 4 m r lam` consists solely of `(tiSol 4 lam, tiSol 4 lam)`. -/
theorem statement3_lt {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam < lamCrit410) :
    AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam)} ∧ (AltSolSet 4 m r lam).ncard = 1 := by
  rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hset := altSolSet_4_1_0_lt hlam_pos hlam
    exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩
  · have hset : AltSolSet 4 0 1 lam = {(tiSol 4 lam, tiSol 4 lam)} := by
      rw [altSolSet_4_0_1_eq_swap, altSolSet_4_1_0_lt hlam_pos hlam, Set.image_singleton,
        Prod.swap_prod_mk]
    exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩

private lemma psi410Pair_ne {lam u : ℝ} (hlam : 0 < lam) (hu : u ∈ psi410RootSet lam) :
    (psi410Pair lam u).1 ≠ (psi410Pair lam u).2 := by
  have hlx : lam * (psi410Pair lam u).1 = u := by dsimp [psi410Pair]; field_simp [hlam.ne']
  exact ((altSol_4_1_0_iff_psi410 hlam).mpr
    (by dsimp only; rw [hlx]; exact ⟨hu.1, hu.2.1, hu.2.2, rfl, rfl⟩)).2

private lemma altSolSet_pair_of_4_1_0 {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    {lam x₁ y₁ : ℝ} (hne : x₁ ≠ y₁)
    (hset : AltSolSet 4 1 0 lam = {(tiSol 4 lam, tiSol 4 lam), (x₁, y₁)}) :
    ∃ x' y' : ℝ, x' ≠ y' ∧
      AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (x', y')} ∧
      (AltSolSet 4 m r lam).ncard = 2 := by
  rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hp : (tiSol 4 lam, tiSol 4 lam) ≠ (x₁, y₁) := fun h ↦
      hne ((Prod.mk.injEq ..).mp h |>.1.symm.trans (Prod.mk.injEq .. |>.mp h).2)
    exact ⟨x₁, y₁, hne, hset, by rw [hset, Set.ncard_pair hp]⟩
  · have hset' : AltSolSet 4 0 1 lam = {(tiSol 4 lam, tiSol 4 lam), (y₁, x₁)} := by
      rw [altSolSet_4_0_1_eq_swap, hset, Set.image_insert_eq, Set.image_singleton,
        Prod.swap_prod_mk, Prod.swap_prod_mk]
    have hp : (tiSol 4 lam, tiSol 4 lam) ≠ (y₁, x₁) := fun h ↦
      hne.symm ((Prod.mk.injEq ..).mp h |>.1.symm.trans (Prod.mk.injEq .. |>.mp h).2)
    exact ⟨y₁, x₁, hne.symm, hset', by rw [hset', Set.ncard_pair hp]⟩

/-- Critical solution classification (`lam = lamCrit410`) for `k = 4` and `(m, r) = (1, 0)` or
`(0, 1)`: `AltSolSet 4 m r lam` has cardinality `2` (the diagonal TI pair and one non-diagonal
pair). -/
theorem statement3_eq {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    {lam : ℝ} (hlam : lam = lamCrit410) :
    ∃ x' y' : ℝ, x' ≠ y' ∧
      AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (x', y')} ∧
      (AltSolSet 4 m r lam).ncard = 2 := by
  have hlam_pos : 0 < lam := hlam ▸ lamCrit410_pos
  have hu_ne : uStar410 ≠ 1 / 2 := (lt_trans uStar410_mem_Ioo.2 (by norm_num)).ne
  have hroot_eq : psi410RootSet lam = {uStar410} := by
    ext u; simp only [psi410RootSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu0, _, hpsi⟩ ↦ (lamCrit410_le_psi410 hu0).2.mp (hlam ▸ hpsi), ?_⟩
    rintro rfl; exact ⟨uStar410_pos, hu_ne, hlam ▸ lamCrit410_def.symm⟩
  have hu_mem : uStar410 ∈ psi410RootSet lam := by rw [hroot_eq]; rfl
  refine altSolSet_pair_of_4_1_0 hmr (psi410Pair_ne hlam_pos hu_mem) ?_
  rw [altSolSet_4_1_0_eq_insert_image hlam_pos, hroot_eq, Set.image_singleton]

private lemma altSolSet_4_1_0_gt_ne {lam : ℝ} (hlam : lamCrit410 < lam) (hne : lam ≠ 81 / 32) :
    ∃ x₁ y₁ x₂ y₂ : ℝ, x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ (x₁, y₁) ≠ (x₂, y₂) ∧
      AltSolSet 4 1 0 lam = {(tiSol 4 lam, tiSol 4 lam), (x₁, y₁), (x₂, y₂)} := by
  have hlam_pos : 0 < lam := lt_trans lamCrit410_pos hlam
  obtain ⟨u₁, u₂, _, _, _, hu_ne, hroots⟩ := psi410_roots_of_gt_crit hlam
  have hroot_eq : psi410RootSet lam = {u₁, u₂} := by
    ext u; simp only [psi410RootSet, Set.mem_ofPred_eq, ← hroots]
    refine ⟨fun ⟨hu0, _, hpsi⟩ ↦ ⟨hu0, hpsi⟩, fun ⟨hu0, hpsi⟩ ↦ ⟨hu0, ?_, hpsi⟩⟩
    rintro rfl; exact hne (hpsi.symm.trans psi410_half)
  have hm₁ : u₁ ∈ psi410RootSet lam := by rw [hroot_eq]; exact Or.inl rfl
  have hm₂ : u₂ ∈ psi410RootSet lam := by rw [hroot_eq]; exact Or.inr rfl
  let p₁ := psi410Pair lam u₁
  let p₂ := psi410Pair lam u₂
  have hne₁₂ : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := fun h ↦ by
    have hfst : u₁ / lam = u₂ / lam := congrArg Prod.fst h
    exact hu_ne ((div_left_inj₀ hlam_pos.ne').mp hfst)
  refine ⟨p₁.1, p₁.2, p₂.1, p₂.2, psi410Pair_ne hlam_pos hm₁, psi410Pair_ne hlam_pos hm₂,
    hne₁₂, ?_⟩
  rw [altSolSet_4_1_0_eq_insert_image hlam_pos, hroot_eq, Set.image_insert_eq,
    Set.image_singleton]

/-- Supercritical solution classification (`lamCrit410 < lam`, `lam ≠ 81 / 32`) for `k = 4` and
`(m, r) = (1, 0)` or `(0, 1)`: `AltSolSet 4 m r lam` has cardinality `3` (one diagonal TI solution
and two distinct non-diagonal solutions). -/
theorem statement3_gt_ne {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    {lam : ℝ} (hlam : lamCrit410 < lam) (hne : lam ≠ 81 / 32) :
    ∃ x₁ y₁ x₂ y₂ : ℝ,
      x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ (x₁, y₁) ≠ (x₂, y₂) ∧
      AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (x₁, y₁), (x₂, y₂)} ∧
      (AltSolSet 4 m r lam).ncard = 3 := by
  obtain ⟨x₁, y₁, x₂, y₂, h1, h2, h12, hset⟩ := altSolSet_4_1_0_gt_ne hlam hne
  rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : (tiSol 4 lam, tiSol 4 lam) ≠ (x₁, y₁) := fun h ↦
      h1 ((Prod.mk.injEq ..).mp h |>.1.symm.trans (Prod.mk.injEq .. |>.mp h).2)
    have h02 : (tiSol 4 lam, tiSol 4 lam) ≠ (x₂, y₂) := fun h ↦
      h2 ((Prod.mk.injEq ..).mp h |>.1.symm.trans (Prod.mk.injEq .. |>.mp h).2)
    refine ⟨x₁, y₁, x₂, y₂, h1, h2, h12, hset, ?_⟩
    rw [hset, Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
  · have hset' : AltSolSet 4 0 1 lam = {(tiSol 4 lam, tiSol 4 lam), (y₁, x₁), (y₂, x₂)} := by
      rw [altSolSet_4_0_1_eq_swap, hset, Set.image_insert_eq, Set.image_insert_eq,
        Set.image_singleton, Prod.swap_prod_mk, Prod.swap_prod_mk, Prod.swap_prod_mk]
    have h12' : (y₁, x₁) ≠ (y₂, x₂) := fun h ↦
      h12 (Prod.ext ((Prod.mk.injEq ..).mp h).2 ((Prod.mk.injEq ..).mp h).1)
    have h01 : (tiSol 4 lam, tiSol 4 lam) ≠ (y₁, x₁) := fun h ↦
      h1.symm ((Prod.mk.injEq ..).mp h |>.1.symm.trans (Prod.mk.injEq .. |>.mp h).2)
    have h02 : (tiSol 4 lam, tiSol 4 lam) ≠ (y₂, x₂) := fun h ↦
      h2.symm ((Prod.mk.injEq ..).mp h |>.1.symm.trans (Prod.mk.injEq .. |>.mp h).2)
    refine ⟨y₁, x₁, y₂, x₂, h1.symm, h2.symm, h12', hset', ?_⟩
    rw [hset', Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12']

/-- Special-parameter collision at `lam = 81 / 32 > lamCrit410` for `k = 4` and `(m, r) = (1, 0)`
or `(0, 1)`: the branch `u = 1 / 2` collapses onto
`(tiSol 4 (81 / 32), tiSol 4 (81 / 32)) = (16 / 81, 16 / 81)`, leaving `2` rather than `3`
distinct solutions. -/
theorem statement3_crit_collision_erratum {m r : ℕ}
    (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1)) :
    lamCrit410 < 81 / 32 ∧
      ∃ x₁ y₁ : ℝ, x₁ ≠ y₁ ∧
        AltSolSet 4 m r (81 / 32) = {(tiSol 4 (81 / 32), tiSol 4 (81 / 32)), (x₁, y₁)} ∧
        (AltSolSet 4 m r (81 / 32)).ncard = 2 := by
  have hcrit_lt : lamCrit410 < 81 / 32 := lt_trans lamCrit410_bounds.2 (by norm_num)
  have hlam_pos : (0 : ℝ) < 81 / 32 := by norm_num
  obtain ⟨u₁, u₂, hu₁_pos, hu₁_lt, _, _, hroots⟩ := psi410_roots_of_gt_crit hcrit_lt
  have h1 : u₁ ∈ {u : ℝ | 0 < u ∧ psi410 u = 81 / 32} := by rw [hroots]; exact Or.inl rfl
  have h12_mem : (1 / 2 : ℝ) ∈ ({u₁, u₂} : Set ℝ) := by
    rw [← hroots]; exact ⟨by norm_num, psi410_half⟩
  have huStar_lt_half : uStar410 < 1 / 2 := lt_trans uStar410_mem_Ioo.2 (by norm_num)
  have hu₂_eq : u₂ = 1 / 2 := by
    rcases h12_mem with h_1 | h_2
    · exfalso; linarith [h_1 ▸ hu₁_lt]
    · exact h_2.symm
  have hroot_eq : psi410RootSet (81 / 32) = {u₁} := by
    ext u; simp only [psi410RootSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu0, hne, hpsi⟩ ↦ ?_, fun h ↦ h ▸ ⟨hu₁_pos, by linarith, h1.2⟩⟩
    have hmem : u ∈ ({u₁, u₂} : Set ℝ) := by rw [← hroots]; exact ⟨hu0, hpsi⟩
    rcases hmem with rfl | rfl
    · rfl
    · exact False.elim (hne hu₂_eq)
  have hm₁ : u₁ ∈ psi410RootSet (81 / 32) := by rw [hroot_eq]; rfl
  refine ⟨hcrit_lt, altSolSet_pair_of_4_1_0 hmr (psi410Pair_ne hlam_pos hm₁) ?_⟩
  rw [altSolSet_4_1_0_eq_insert_image hlam_pos, hroot_eq, Set.image_singleton]

private lemma altMeasureSet_singleton_of_altSolSet {k m r : ℕ} (hm : m ≤ k) (hr : r ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (hset : AltSolSet k m r lam = {(tiSol k lam, tiSol k lam)}) :
    AltMeasureSet k m r hm hr hlam = {tiGibbsMeasure k hlam} ∧
      (AltMeasureSet k m r hm hr hlam).ncard = 1 := by
  have hmeas_set : AltMeasureSet k m r hm hr hlam = {tiGibbsMeasure k hlam} := by
    ext μ; rw [mem_altMeasureSet, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ tiGibbsMeasure_mem_altMeasureSet hm hr hlam⟩
    rintro ⟨h, l, hsol, rfl⟩
    have hmem : (h, l) ∈ AltSolSet k m r lam := hsol
    rw [hset, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact altMeasure_tiSol_eq_tiGibbsMeasure hlam hm hr hsol
  exact ⟨hmeas_set, by rw [hmeas_set, Set.ncard_singleton]⟩

private lemma altMeasureSet_pair_of_altSolSet {k m r : ℕ} (hm : m < k) (hr : r ≤ k)
    {lam x₁ y₁ : ℝ} (hlam : 0 < lam) (hne₁ : x₁ ≠ y₁)
    (hset : AltSolSet k m r lam = {(tiSol k lam, tiSol k lam), (x₁, y₁)})
    (hcard : (AltSolSet k m r lam).ncard = 2) :
    ∃ μ₁ : Measure (HalfTree k → Bool),
      μ₁ ≠ tiGibbsMeasure k hlam ∧ IsHCGibbsMeasure k lam μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam μ₁ ∧
      AltMeasureSet k m r hm.le hr hlam = {tiGibbsMeasure k hlam, μ₁} ∧
      (AltMeasureSet k m r hm.le hr hlam).ncard = 2 := by
  have hsol1 : AltSol k m r lam x₁ y₁ := (by rw [hset]; exact Or.inr rfl :
    (x₁, y₁) ∈ AltSolSet k m r lam)
  let μ₁ := altMeasure k m r hlam hm.le hr x₁ y₁ hsol1
  have hnot_ti : ¬ IsTranslationInvariantMeasure hlam μ₁ := by
    rw [isTranslationInvariantMeasure_altMeasure_iff hm hlam]; exact hne₁
  have hne01 : μ₁ ≠ tiGibbsMeasure k hlam := fun heq ↦
    hnot_ti ((isTranslationInvariantMeasure_iff_eq_tiGibbsMeasure hlam μ₁).mpr heq)
  have hmeas_set : AltMeasureSet k m r hm.le hr hlam = {tiGibbsMeasure k hlam, μ₁} := by
    ext μ; rw [mem_altMeasureSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, l, hsol, rfl⟩
      have hmem : (h, l) ∈ AltSolSet k m r lam := hsol
      rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr hsol)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact tiGibbsMeasure_mem_altMeasureSet hm.le hr hlam
      · exact ⟨x₁, y₁, hsol1, rfl⟩
  exact ⟨μ₁, hne01, altMeasure_isHCGibbsMeasure hlam hm.le hr x₁ y₁ hsol1, hnot_ti, hmeas_set,
    (altMeasure_ncard_eq hm hr hlam).trans hcard⟩

private lemma altMeasureSet_triple_of_altSolSet {k m r : ℕ} (hm : m < k) (hr : r ≤ k)
    {lam x₁ y₁ x₂ y₂ : ℝ} (hlam : 0 < lam) (hne₁ : x₁ ≠ y₁) (hne₂ : x₂ ≠ y₂)
    (hne₁₂ : (x₁, y₁) ≠ (x₂, y₂))
    (hset : AltSolSet k m r lam = {(tiSol k lam, tiSol k lam), (x₁, y₁), (x₂, y₂)})
    (hcard : (AltSolSet k m r lam).ncard = 3) :
    ∃ μ₁ μ₂ : Measure (HalfTree k → Bool),
      μ₁ ≠ tiGibbsMeasure k hlam ∧ μ₂ ≠ tiGibbsMeasure k hlam ∧ μ₁ ≠ μ₂ ∧
      IsHCGibbsMeasure k lam μ₁ ∧ IsHCGibbsMeasure k lam μ₂ ∧
      ¬ IsTranslationInvariantMeasure hlam μ₁ ∧ ¬ IsTranslationInvariantMeasure hlam μ₂ ∧
      AltMeasureSet k m r hm.le hr hlam = {tiGibbsMeasure k hlam, μ₁, μ₂} ∧
      (AltMeasureSet k m r hm.le hr hlam).ncard = 3 := by
  have hsol1 : AltSol k m r lam x₁ y₁ := (by rw [hset]; exact Or.inr (Or.inl rfl) :
    (x₁, y₁) ∈ AltSolSet k m r lam)
  have hsol2 : AltSol k m r lam x₂ y₂ := (by rw [hset]; exact Or.inr (Or.inr rfl) :
    (x₂, y₂) ∈ AltSolSet k m r lam)
  let μ₁ := altMeasure k m r hlam hm.le hr x₁ y₁ hsol1
  let μ₂ := altMeasure k m r hlam hm.le hr x₂ y₂ hsol2
  have hnot_ti1 : ¬ IsTranslationInvariantMeasure hlam μ₁ := by
    rw [isTranslationInvariantMeasure_altMeasure_iff hm hlam]; exact hne₁
  have hnot_ti2 : ¬ IsTranslationInvariantMeasure hlam μ₂ := by
    rw [isTranslationInvariantMeasure_altMeasure_iff hm hlam]; exact hne₂
  have hne01 : μ₁ ≠ tiGibbsMeasure k hlam := fun heq ↦
    hnot_ti1 ((isTranslationInvariantMeasure_iff_eq_tiGibbsMeasure hlam μ₁).mpr heq)
  have hne02 : μ₂ ≠ tiGibbsMeasure k hlam := fun heq ↦
    hnot_ti2 ((isTranslationInvariantMeasure_iff_eq_tiGibbsMeasure hlam μ₂).mpr heq)
  have hne12 : μ₁ ≠ μ₂ := fun heq ↦ by
    obtain ⟨rfl, rfl⟩ := altMeasure_injective hm hlam hsol1 hsol2 heq; exact hne₁₂ rfl
  have hmeas_set : AltMeasureSet k m r hm.le hr hlam = {tiGibbsMeasure k hlam, μ₁, μ₂} := by
    ext μ; rw [mem_altMeasureSet, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, l, hsol, rfl⟩
      have hmem : (h, l) ∈ AltSolSet k m r lam := hsol
      rw [hset, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
        Prod.mk.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr hsol)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact tiGibbsMeasure_mem_altMeasureSet hm.le hr hlam
      · exact ⟨x₁, y₁, hsol1, rfl⟩
      · exact ⟨x₂, y₂, hsol2, rfl⟩
  exact ⟨μ₁, μ₂, hne01, hne02, hne12, altMeasure_isHCGibbsMeasure hlam hm.le hr x₁ y₁ hsol1,
    altMeasure_isHCGibbsMeasure hlam hm.le hr x₂ y₂ hsol2, hnot_ti1, hnot_ti2, hmeas_set,
    (altMeasure_ncard_eq hm hr hlam).trans hcard⟩

/-- Subcritical measure classification (`0 < lam < lamCrit410`) for `k = 4` and `(m, r) = (1, 0)`
or `(0, 1)`: there is a unique alternating Splitting Gibbs Measure, coinciding with
`tiGibbsMeasure 4 hlam_pos`. -/
theorem theorem4_1_lt {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam < lamCrit410) :
    AltMeasureSet 4 m r hm hr hlam_pos = {tiGibbsMeasure 4 hlam_pos} ∧
      (AltMeasureSet 4 m r hm hr hlam_pos).ncard = 1 :=
  altMeasureSet_singleton_of_altSolSet hm hr hlam_pos (statement3_lt hmr hlam_pos hlam).1

/-- Critical measure classification (`lam = lamCrit410`) for `k = 4` and `(m, r) = (1, 0)` or
`(0, 1)`: there are two alternating Splitting Gibbs Measures, `tiGibbsMeasure 4 hlam_pos` and one
non-translation-invariant AGM. -/
theorem theorem4_1_eq {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam = lamCrit410) :
    ∃ μ₁ : Measure (HalfTree 4 → Bool),
      μ₁ ≠ tiGibbsMeasure 4 hlam_pos ∧
      IsHCGibbsMeasure 4 lam μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₁ ∧
      AltMeasureSet 4 m r hm hr hlam_pos = {tiGibbsMeasure 4 hlam_pos, μ₁} ∧
      (AltMeasureSet 4 m r hm hr hlam_pos).ncard = 2 := by
  obtain ⟨x', y', hne, hset, hcard⟩ := statement3_eq hmr hlam
  have hm_lt : m < 4 := by rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact altMeasureSet_pair_of_altSolSet hm_lt hr hlam_pos hne hset hcard

/-- Supercritical measure classification (`lamCrit410 < lam`, `lam ≠ 81 / 32`) for `k = 4` and
`(m, r) = (1, 0)` or `(0, 1)`: there are three alternating Splitting Gibbs Measures,
`tiGibbsMeasure 4 hlam_pos` and two distinct non-translation-invariant AGMs. -/
theorem theorem4_1_gt_ne {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : lamCrit410 < lam) (hne : lam ≠ 81 / 32) :
    ∃ μ₁ μ₂ : Measure (HalfTree 4 → Bool),
      μ₁ ≠ tiGibbsMeasure 4 hlam_pos ∧ μ₂ ≠ tiGibbsMeasure 4 hlam_pos ∧ μ₁ ≠ μ₂ ∧
      IsHCGibbsMeasure 4 lam μ₁ ∧ IsHCGibbsMeasure 4 lam μ₂ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₂ ∧
      AltMeasureSet 4 m r hm hr hlam_pos = {tiGibbsMeasure 4 hlam_pos, μ₁, μ₂} ∧
      (AltMeasureSet 4 m r hm hr hlam_pos).ncard = 3 := by
  obtain ⟨x₁, y₁, x₂, y₂, h1, h2, h12, hset, hcard⟩ := statement3_gt_ne hmr hlam hne
  have hm_lt : m < 4 := by rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact altMeasureSet_triple_of_altSolSet hm_lt hr hlam_pos h1 h2 h12 hset hcard

/-- Special-parameter collision for alternating Splitting Gibbs Measures at
`lam = 81 / 32 > lamCrit410` for `k = 4` and `(m, r) = (1, 0)` or `(0, 1)`: `AltMeasureSet` has
cardinality `2` rather than `3`, consisting of `tiGibbsMeasure 4 hlam_pos` and a single
non-translation-invariant AGM. -/
theorem theorem4_1_collision_erratum {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam = 81 / 32) :
    lamCrit410 < lam ∧
      ∃ μ₁ : Measure (HalfTree 4 → Bool),
        μ₁ ≠ tiGibbsMeasure 4 hlam_pos ∧
        IsHCGibbsMeasure 4 lam μ₁ ∧
        ¬ IsTranslationInvariantMeasure hlam_pos μ₁ ∧
        AltMeasureSet 4 m r hm hr hlam_pos = {tiGibbsMeasure 4 hlam_pos, μ₁} ∧
        (AltMeasureSet 4 m r hm hr hlam_pos).ncard = 2 := by
  obtain ⟨hcrit, x₁, y₁, hne, hset, hcard⟩ := statement3_crit_collision_erratum hmr
  have hm_lt : m < 4 := by rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨hlam ▸ hcrit,
    altMeasureSet_pair_of_altSolSet hm_lt hr hlam_pos hne (hlam ▸ hset) (hlam ▸ hcard)⟩

/-- For `k = 4`, `(m, r) ∈ {(1, 0), (0, 1)}`, `lam > 0`, and any non-diagonal solution `x ≠ y` of
`AltSol 4 m r lam x y`, the induced alternating Splitting Gibbs Measure is a
non-translation-invariant Hard-Core Gibbs measure that is not `N`-periodic for any finite-index
subgroup `N ≤ CayleyGroup 4` (in particular not `evenSubgroup 4`-periodic) and is distinct from all
`AltMeasureSet 4 0 0` measures and from the swapped `(r, m)` family. -/
theorem remark5_non_periodic_and_distinct {m r : ℕ} (hmr : (m = 1 ∧ r = 0) ∨ (m = 0 ∧ r = 1))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam x y : ℝ} (hlam : 0 < lam)
    (hsol : AltSol 4 m r lam x y) (hne : x ≠ y) :
    let μ := altMeasure 4 m r hlam hm hr x y hsol
    IsHCGibbsMeasure 4 lam μ ∧
      ¬ IsTranslationInvariantMeasure hlam μ ∧
      (∀ (N : Subgroup (CayleyGroup 4)) [N.FiniteIndex], ¬ IsNormalPeriodicMeasure N hlam μ) ∧
      ¬ IsNormalPeriodicMeasure (evenSubgroup 4) hlam μ ∧
      μ ∉ AltMeasureSet 4 0 0 (by omega) (by omega) hlam ∧
      (m = 1 ∧ r = 0 → μ ∉ AltMeasureSet 4 0 1 (by omega) (by omega) hlam) ∧
      (m = 0 ∧ r = 1 → μ ∉ AltMeasureSet 4 1 0 (by omega) (by omega) hlam) := by
  have hm_lt : m < 4 := by rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hmr_ne00 : (m, r) ≠ (0, 0) := by rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hnot_per : ∀ (N : Subgroup (CayleyGroup 4)) [N.FiniteIndex],
      ¬ IsNormalPeriodicMeasure N hlam (altMeasure 4 m r hlam hm hr x y hsol) :=
    fun N _ ↦ not_isNormalPeriodicMeasure_altMeasure_of_ne_zero_zero (by omega : 2 ≤ 4)
      hm_lt hr hmr_ne00 hlam hne hsol N
  refine ⟨altMeasure_isHCGibbsMeasure hlam hm hr x y hsol,
    mt (isTranslationInvariantMeasure_altMeasure_iff hm_lt hlam x y hsol).mp hne,
    hnot_per, hnot_per (evenSubgroup 4),
    altMeasure_notMem_altMeasureSet_of_ne hm_lt hr (by omega) (by omega) hlam hne hsol hmr_ne00,
    fun ⟨hm1, hr0⟩ ↦ altMeasure_notMem_altMeasureSet_of_ne hm_lt hr (by omega) (by omega)
      hlam hne hsol (by simp [hm1, hr0]),
    fun ⟨hm0, hr1⟩ ↦ altMeasure_notMem_altMeasureSet_of_ne hm_lt hr (by omega) (by omega)
      hlam hne hsol (by simp [hm0, hr1])⟩

end Papers.arxiv_2306_03429
