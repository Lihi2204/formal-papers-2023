module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel López Garza, "Finite Transforms
   with Applications to Bessel Differential Equations of Order Higher than Two",
   arXiv:2303.08853, https://arxiv.org/abs/2303.08853v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2303_08853.BesselTransform
public import Papers.arxiv_2303_08853.CauchyAlgebra
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Fourth-Order Bessel Differential Equations via Finite Transforms

This module formalizes Section 3, Example 1 bis of Gabriel López Garza,
*Finite Transforms with Applications to Bessel Differential Equations of Order Higher than Two*
(`arXiv:2303.08853`), solving the fourth-order Bessel / Plum differential equation
`[L_2^2 - (8/μ) L_2 - (λ^2 + 8/μ) λ^2] y(t) = 0`.

## Main declarations

- `Papers.arxiv_2303_08853.hasSum_besselJ_sqrt_mul`,
  `Papers.arxiv_2303_08853.hasSum_besselI_sqrt_mul`: scaled Bessel function expansions
  (, , sign-repaired).
- `Papers.arxiv_2303_08853.plum_transform_eq`,
  `Papers.arxiv_2303_08853.plum_partial_fractions`: algebraic finite-transform equation and
  partial fraction decomposition.
- `Papers.arxiv_2303_08853.besselOp_two_besselJ_mul`,
  `Papers.arxiv_2303_08853.besselOp_two_besselI_mul`: eigenfunction relations
  `L_2[J_2(λ ·)](t) = -λ^2 J_2(λ t)` and `L_2[I_2(ω ·)](t) = ω^2 I_2(ω t)`.
- `Papers.arxiv_2303_08853.plumBesselSolution`,
  `Papers.arxiv_2303_08853.plumBesselSolution_ode`,
  `Papers.arxiv_2303_08853.plumBesselSolution_ic_zero`,
  `Papers.arxiv_2303_08853.plumBesselSolution_ic_one`: explicit solution to the fourth-order
  Bessel ODE `(\ref{eq1ex1bis})` together with its initial conditions at `t → 0⁺`.
- `Papers.arxiv_2303_08853.besselJ_two_eq`, `Papers.arxiv_2303_08853.besselI_two_eq`: order-two
  recurrence identities used to rewrite the solution in terms of orders `0` and `1`.

## Source correspondence

- Section 3, Example 1 bis, Equations `(\ref{eq1ex1bis})`,
  `(\ref{teq1ex1})`, `(\ref{pfB})`, `(\ref{pfB1})`, `(\ref{13g})`, `(\ref{14g})`, and the
  order-two Bessel identities on line 276.

## Formalization Notes

- Equations `(\ref{13g})` and `(\ref{14g})` swap the signs of `λ`: `J_ν(√λ t)` has alternating
  coefficients `λ^{ν/2} (-λ)^k` (transform `λ^{ν/2} / (1 + λ s)`), whereas `I_ν(√λ t)` has
  positive coefficients `λ^{ν/2} λ^k` (transform `λ^{ν/2} / (1 - λ s)`).
-/

public section

namespace Papers.arxiv_2303_08853

open PowerSeries Filter Topology

section ScaledBesselTransforms

/-- Equation `(\ref{13g})` (sign corrected): for `λ > 0`, `ν ≥ 0`, and `t > 0`,
`J_ν(√λ t) = ∑_{k=0}^∞ (λ^{ν/2} (-λ)^k) f_{k,ν}(t)`, so
`\mathcal{T}_{B_ν}[J_ν(√λ t)] = λ^{ν/2} (1 + λ s)⁻¹`. -/
theorem hasSum_besselJ_sqrt_mul {lam ν t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ (lam ^ (ν / 2) * (-lam) ^ k) * besselMonomial ν k t)
      (Real.besselJ ν (Real.sqrt lam * t)) := by
  refine (hasSum_besselJ_besselMonomial ν (Real.sqrt lam * t)).congr_fun fun k ↦ ?_
  rw [besselMonomial_def, besselMonomial_def]
  have hsplit : ((Real.sqrt lam * t) / 2) ^ (2 * (k : ℝ) + ν) =
      (Real.sqrt lam) ^ (2 * (k : ℝ) + ν) * (t / 2) ^ (2 * (k : ℝ) + ν) := by
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  have hsqrt : (Real.sqrt lam) ^ (2 * (k : ℝ) + ν) = lam ^ k * lam ^ (ν / 2) := by
    rw [Real.rpow_add (Real.sqrt_pos.mpr hlam), Real.rpow_mul (Real.sqrt_nonneg lam),
      Real.rpow_two, Real.sq_sqrt (le_of_lt hlam), Real.rpow_natCast,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hlam)]
    ring_nf
  rw [hsplit, hsqrt, neg_pow]
  ring

/-- Equation `(\ref{14g})` (sign corrected): for `λ > 0`, `ν ≥ 0`, and `t > 0`,
`I_ν(√λ t) = ∑_{k=0}^∞ (λ^{ν/2} λ^k) f_{k,ν}(t)`, so
`\mathcal{T}_{B_ν}[I_ν(√λ t)] = λ^{ν/2} (1 - λ s)⁻¹`. -/
theorem hasSum_besselI_sqrt_mul {lam ν t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ (lam ^ (ν / 2) * lam ^ k) * besselMonomial ν k t)
      (Real.besselI ν (Real.sqrt lam * t)) := by
  refine (hasSum_besselI_besselMonomial ν (Real.sqrt lam * t)).congr_fun fun k ↦ ?_
  rw [besselMonomial_def, besselMonomial_def]
  have hsplit : ((Real.sqrt lam * t) / 2) ^ (2 * (k : ℝ) + ν) =
      (Real.sqrt lam) ^ (2 * (k : ℝ) + ν) * (t / 2) ^ (2 * (k : ℝ) + ν) := by
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  have hsqrt : (Real.sqrt lam) ^ (2 * (k : ℝ) + ν) = lam ^ k * lam ^ (ν / 2) := by
    rw [Real.rpow_add (Real.sqrt_pos.mpr hlam), Real.rpow_mul (Real.sqrt_nonneg lam),
      Real.rpow_two, Real.sq_sqrt (le_of_lt hlam), Real.rpow_natCast,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hlam)]
    ring_nf
  rw [hsplit, hsqrt]
  ring

/-- Specialization of `(\ref{13g})` to `ν = 2` and argument `lam * t` (`lam > 0`):
`J_2(lam * t) = ∑_{k=0}^∞ (lam^2 * (-lam^2)^k) f_{k,2}(t)`. -/
theorem hasSum_besselJ_two_mul {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ (lam ^ 2 * (-lam ^ 2) ^ k) * besselMonomial 2 k t)
      (Real.besselJ 2 (lam * t)) := by
  have h := hasSum_besselJ_sqrt_mul (lam := lam ^ 2) (ν := 2) (by positivity) ht
  rw [Real.sqrt_sq (le_of_lt hlam)] at h
  refine h.congr_fun fun k ↦ ?_
  have hpow : (lam ^ 2) ^ ((2 : ℝ) / 2) = lam ^ 2 := by
    norm_num
  rw [hpow]

/-- Specialization of `(\ref{14g})` to `ν = 2` and `ω = √(8 / μ + lam^2)` (`μ > 0, lam > 0`):
`I_2(ω * t) = ∑_{k=0}^∞ (ω^2 * (ω^2)^k) f_{k,2}(t)`. -/
theorem hasSum_besselI_two_sqrt_mul {lam mu t : ℝ} (hmu : 0 < mu) (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ ((8 / mu + lam ^ 2) * (8 / mu + lam ^ 2) ^ k) * besselMonomial 2 k t)
      (Real.besselI 2 (Real.sqrt (8 / mu + lam ^ 2) * t)) := by
  have hpos : 0 < 8 / mu + lam ^ 2 := by positivity
  have h := hasSum_besselI_sqrt_mul (lam := 8 / mu + lam ^ 2) (ν := 2) hpos ht
  refine h.congr_fun fun k ↦ ?_
  have hpow : (8 / mu + lam ^ 2) ^ ((2 : ℝ) / 2) = 8 / mu + lam ^ 2 := by
    norm_num
  rw [hpow]

end ScaledBesselTransforms

section PlumAlgebraicTransform

/-- Equations `(\ref{teq1ex1})` and `(\ref{pfB})`: if the transformed sequence `Y` satisfies
`l^2 Y - (8 / μ) l Y - (λ^2 + 8 / μ) λ^2 Y = 0`, then
`Y * (1 + λ^2 s) * (1 - (8 / μ + λ^2) s) = Y_0 + (Y_1 - (8 / μ) Y_0) s`. -/
theorem plum_transform_eq (lam mu : ℝ) (Y : PowerSeries ℝ)
    (hrec : leftShift^[2] Y - (8 / mu) • leftShift Y - ((lam ^ 2 + 8 / mu) * lam ^ 2) • Y = 0) :
    Y * ((1 + lam ^ 2 • X) * (1 - (8 / mu + lam ^ 2) • X)) =
      C (coeff 0 Y) + (coeff 1 Y - (8 / mu) * coeff 0 Y) • X := by
  have hmul : X ^ 2 *
      (leftShift^[2] Y - (8 / mu) • leftShift Y - ((lam ^ 2 + 8 / mu) * lam ^ 2) • Y) = 0 := by
    rw [hrec, mul_zero]
  rw [mul_sub, mul_sub, mul_smul_comm, mul_smul_comm,
    X_sq_mul_iterated_leftShift_two, pow_two X, mul_assoc X X (leftShift Y),
    X_mul_leftShift] at hmul
  have hpoly : Y * ((1 + lam ^ 2 • X) * (1 - (8 / mu + lam ^ 2) • X)) =
      Y - (8 / mu) • (X * Y) - ((lam ^ 2 + 8 / mu) * lam ^ 2) • (X * X * Y) := by
    have hstep1 : Y * ((1 : PowerSeries ℝ) + lam ^ 2 • X) = Y + lam ^ 2 • (X * Y) := by
      rw [mul_add, mul_one, mul_smul_comm, mul_comm Y X]
    have hstep2 : ∀ Z : PowerSeries ℝ,
        Z * ((1 : PowerSeries ℝ) - (8 / mu + lam ^ 2) • X) =
          Z - (8 / mu + lam ^ 2) • (X * Z) := by
      intro Z
      rw [mul_sub, mul_one, mul_smul_comm, mul_comm Z X]
    rw [← mul_assoc, hstep1, hstep2, mul_add, mul_smul_comm, add_smul, smul_add, smul_add,
      ← mul_smul, ← mul_smul, ← mul_assoc X X Y]
    have hcoeff : ((8 / mu) * lam ^ 2) • (X * X * Y) + (lam ^ 2 * lam ^ 2) • (X * X * Y) =
        ((lam ^ 2 + 8 / mu) * lam ^ 2) • (X * X * Y) := by
      rw [← add_smul]
      congr 1
      ring
    rw [sub_eq_add_neg, neg_add, neg_add, ← add_assoc, ← add_assoc]
    abel_nf
    rw [← smul_add, hcoeff]
  rw [hpoly]
  have hC1 : X * C (coeff 0 Y) = coeff 0 Y • X := by
    ext n; cases n <;> simp [mul_comm]
  rw [mul_sub, hC1, smul_sub] at hmul
  rw [← sub_eq_zero, ← hmul]
  simp only [sub_smul, mul_smul]
  module

/-- Equation `(\ref{pfB1})`: partial fraction decomposition of the transform sequence `Y` for
`μ ≠ 0` and `4 + λ^2 μ ≠ 0`:
`Y = (1 / (2 (4 + λ^2 μ))) • ((8 Y_0 - μ Y_1 + Y_0 λ^2 μ) • geomSeries (-λ^2) +
  (Y_1 μ + Y_0 λ^2 μ) • geomSeries (8 / μ + λ^2))`. -/
theorem plum_partial_fractions {lam mu : ℝ} (hmu : mu ≠ 0) (hden : 4 + lam ^ 2 * mu ≠ 0)
    (Y : PowerSeries ℝ)
    (hrec : leftShift^[2] Y - (8 / mu) • leftShift Y - ((lam ^ 2 + 8 / mu) * lam ^ 2) • Y = 0) :
    Y = (1 / (2 * (4 + lam ^ 2 * mu))) •
      ((8 * coeff 0 Y - mu * coeff 1 Y + coeff 0 Y * lam ^ 2 * mu) • geomSeries (-lam ^ 2) +
        (coeff 1 Y * mu + coeff 0 Y * lam ^ 2 * mu) • geomSeries (8 / mu + lam ^ 2)) := by
  set Y₀ := coeff 0 Y
  set Y₁ := coeff 1 Y
  set P : PowerSeries ℝ := (1 + lam ^ 2 • X) * (1 - (8 / mu + lam ^ 2) • X)
  have hP0 : constantCoeff P ≠ 0 := by
    dsimp only [P]
    rw [map_mul]
    simp [constantCoeff_one (R := ℝ)]
  have h1 : (1 - (-lam ^ 2) • X) * geomSeries (-lam ^ 2) = 1 :=
    one_sub_smul_X_mul_geom (-lam ^ 2)
  have h2 : (1 - (8 / mu + lam ^ 2) • X) * geomSeries (8 / mu + lam ^ 2) = 1 :=
    one_sub_smul_X_mul_geom (8 / mu + lam ^ 2)
  have h1' : (1 + lam ^ 2 • X) * geomSeries (-lam ^ 2) = 1 := by
    convert h1 using 2
    simp [neg_smul, sub_neg_eq_add]
  have hprod :
      ((1 / (2 * (4 + lam ^ 2 * mu))) •
        ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) • geomSeries (-lam ^ 2) +
          (Y₁ * mu + Y₀ * lam ^ 2 * mu) • geomSeries (8 / mu + lam ^ 2))) * P =
      C Y₀ + (Y₁ - (8 / mu) * Y₀) • X := by
    have hterm1 :
        ((1 + lam ^ 2 • X) * (1 - (8 / mu + lam ^ 2) • X)) * geomSeries (-lam ^ 2) =
          1 - (8 / mu + lam ^ 2) • X := by
      calc
        ((1 + lam ^ 2 • X) * (1 - (8 / mu + lam ^ 2) • X)) * geomSeries (-lam ^ 2)
          = (1 - (8 / mu + lam ^ 2) • X) * ((1 + lam ^ 2 • X) * geomSeries (-lam ^ 2)) := by ring
        _ = 1 - (8 / mu + lam ^ 2) • X := by rw [h1', mul_one]
    have hterm2 :
        ((1 + lam ^ 2 • X) * (1 - (8 / mu + lam ^ 2) • X)) * geomSeries (8 / mu + lam ^ 2) =
          1 + lam ^ 2 • X := by
      calc
        ((1 + lam ^ 2 • X) * (1 - (8 / mu + lam ^ 2) • X)) * geomSeries (8 / mu + lam ^ 2)
          = (1 + lam ^ 2 • X) * ((1 - (8 / mu + lam ^ 2) • X) * geomSeries (8 / mu + lam ^ 2)) := by
            ring
        _ = 1 + lam ^ 2 • X := by rw [h2, mul_one]
    have hexpand :
        ((1 / (2 * (4 + lam ^ 2 * mu))) •
          ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) • geomSeries (-lam ^ 2) +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) • geomSeries (8 / mu + lam ^ 2))) * P =
        (1 / (2 * (4 + lam ^ 2 * mu))) •
          ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) • (P * geomSeries (-lam ^ 2)) +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) • (P * geomSeries (8 / mu + lam ^ 2))) := by
      rw [smul_mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc, mul_comm _ P, mul_comm _ P]
    rw [hexpand]
    dsimp only [P]
    rw [hterm1, hterm2]
    ext n
    rcases n with _ | _ | n <;> simp <;> field_simp [hmu, hden] <;> ring
  have hY : Y * P = C Y₀ + (Y₁ - (8 / mu) * Y₀) • X := plum_transform_eq lam mu Y hrec
  have hcancel : (Y - (1 / (2 * (4 + lam ^ 2 * mu))) •
      ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) • geomSeries (-lam ^ 2) +
        (Y₁ * mu + Y₀ * lam ^ 2 * mu) • geomSeries (8 / mu + lam ^ 2))) * P = 0 := by
    rw [sub_mul, hY, hprod, sub_self]
  have hP_ne : P ≠ 0 := by
    intro hPzero
    apply hP0
    simp [hPzero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right hP_ne)

end PlumAlgebraicTransform

section EigenfunctionsAndFourthOrderODE

private lemma hasDerivAt_besselJ_two_mul (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.besselJ 2 (lam * s))
      (lam * deriv (Real.besselJ 2) (lam * t)) t := by
  have hd := Real.hasDerivAt_besselJ_int 2 (lam * t)
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  rw [show deriv (Real.besselJ 2) (lam * t) =
      (Real.besselJ ((2 : ℝ) - 1) (lam * t) - Real.besselJ ((2 : ℝ) + 1) (lam * t)) / 2 by
    simpa using hd.deriv]
  exact (hd.comp t hlin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_besselJ_two_mul (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (Real.besselJ 2) (lam * s))
      (lam * deriv (deriv (Real.besselJ 2)) (lam * t)) t := by
  have heq : deriv (Real.besselJ 2) =
      fun x : ℝ ↦ (Real.besselJ (1 : ℤ) x - Real.besselJ (3 : ℤ) x) / 2 := by
    ext x
    have hd := Real.hasDerivAt_besselJ_int 2 x
    rw [show deriv (Real.besselJ 2) x =
        (Real.besselJ ((2 : ℝ) - 1) x - Real.besselJ ((2 : ℝ) + 1) x) / 2 by
      simpa using hd.deriv]
    norm_num
  have hd1 := Real.hasDerivAt_besselJ_int 1 (lam * t)
  have hd3 := Real.hasDerivAt_besselJ_int 3 (lam * t)
  have hd_comb : HasDerivAt (deriv (Real.besselJ 2))
      ((((Real.besselJ ((1 : ℝ) - 1) (lam * t) - Real.besselJ ((1 : ℝ) + 1) (lam * t)) / 2) -
        ((Real.besselJ ((3 : ℝ) - 1) (lam * t) - Real.besselJ ((3 : ℝ) + 1) (lam * t)) / 2)) / 2)
      (lam * t) := by
    rw [heq]
    convert (hd1.sub hd3).div_const 2 using 2
    norm_num
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  rw [hd_comb.deriv]
  exact (hd_comb.comp t hlin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_besselI_two_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.besselI 2 (ω * s))
      (ω * deriv (Real.besselI 2) (ω * t)) t := by
  have hd := Real.hasDerivAt_besselI_int 2 (ω * t)
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  rw [show deriv (Real.besselI 2) (ω * t) =
      (Real.besselI ((2 : ℝ) - 1) (ω * t) + Real.besselI ((2 : ℝ) + 1) (ω * t)) / 2 by
    simpa using hd.deriv]
  exact (hd.comp t hlin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_besselI_two_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (Real.besselI 2) (ω * s))
      (ω * deriv (deriv (Real.besselI 2)) (ω * t)) t := by
  have heq : deriv (Real.besselI 2) =
      fun x : ℝ ↦ (Real.besselI (1 : ℤ) x + Real.besselI (3 : ℤ) x) / 2 := by
    ext x
    have hd := Real.hasDerivAt_besselI_int 2 x
    rw [show deriv (Real.besselI 2) x =
        (Real.besselI ((2 : ℝ) - 1) x + Real.besselI ((2 : ℝ) + 1) x) / 2 by
      simpa using hd.deriv]
    norm_num
  have hd1 := Real.hasDerivAt_besselI_int 1 (ω * t)
  have hd3 := Real.hasDerivAt_besselI_int 3 (ω * t)
  have hd_comb : HasDerivAt (deriv (Real.besselI 2))
      ((((Real.besselI ((1 : ℝ) - 1) (ω * t) + Real.besselI ((1 : ℝ) + 1) (ω * t)) / 2) +
        ((Real.besselI ((3 : ℝ) - 1) (ω * t) + Real.besselI ((3 : ℝ) + 1) (ω * t)) / 2)) / 2)
      (ω * t) := by
    rw [heq]
    convert (hd1.add hd3).div_const 2 using 2
    norm_num
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  rw [hd_comb.deriv]
  exact (hd_comb.comp t hlin).congr_deriv (mul_comm _ _)

/-- Eigenfunction relation `L_2 [s ↦ J_2(λ s)](t) = -λ^2 J_2(λ t)` for `λ > 0` and `t > 0`. -/
theorem besselOp_two_besselJ_mul {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    besselOp 2 (fun s : ℝ ↦ Real.besselJ 2 (lam * s)) t = -lam ^ 2 * Real.besselJ 2 (lam * t) := by
  rw [besselOp_def]
  have heq : (fun s : ℝ ↦ s * deriv (fun u : ℝ ↦ Real.besselJ 2 (lam * u)) s) =
      (fun s : ℝ ↦ lam * (s * deriv (Real.besselJ 2) (lam * s))) := by
    ext s
    rw [(hasDerivAt_besselJ_two_mul lam s).deriv]
    ring
  have hprod : HasDerivAt (fun s : ℝ ↦ s * deriv (Real.besselJ 2) (lam * s))
      (1 * deriv (Real.besselJ 2) (lam * t) +
        t * (lam * deriv (deriv (Real.besselJ 2)) (lam * t))) t :=
    (hasDerivAt_id t).mul (hasDerivAt_deriv_besselJ_two_mul lam t)
  rw [heq, deriv_const_mul_field, hprod.deriv]
  have hode := Real.sq_mul_deriv_deriv_besselJ_add 2 (x := lam * t) (by positivity)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hsolve : lam * (1 * deriv (Real.besselJ 2) (lam * t) +
      t * (lam * deriv (deriv (Real.besselJ 2)) (lam * t))) =
      -((lam * t) ^ 2 - (2 : ℝ) ^ 2) * Real.besselJ 2 (lam * t) / t := by
    field_simp [ht0]
    linarith
  rw [hsolve]
  field_simp [ht0]
  ring

/-- Eigenfunction relation `L_2 [s ↦ I_2(ω s)](t) = ω^2 I_2(ω t)` for `ω > 0` and `t > 0`. -/
theorem besselOp_two_besselI_mul {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) :
    besselOp 2 (fun s : ℝ ↦ Real.besselI 2 (ω * s)) t = ω ^ 2 * Real.besselI 2 (ω * t) := by
  rw [besselOp_def]
  have heq : (fun s : ℝ ↦ s * deriv (fun u : ℝ ↦ Real.besselI 2 (ω * u)) s) =
      (fun s : ℝ ↦ ω * (s * deriv (Real.besselI 2) (ω * s))) := by
    ext s
    rw [(hasDerivAt_besselI_two_mul ω s).deriv]
    ring
  have hprod : HasDerivAt (fun s : ℝ ↦ s * deriv (Real.besselI 2) (ω * s))
      (1 * deriv (Real.besselI 2) (ω * t) +
        t * (ω * deriv (deriv (Real.besselI 2)) (ω * t))) t :=
    (hasDerivAt_id t).mul (hasDerivAt_deriv_besselI_two_mul ω t)
  rw [heq, deriv_const_mul_field, hprod.deriv]
  have hode := Real.sq_mul_deriv_deriv_besselI_sub 2 (x := ω * t) (by positivity)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hsolve : ω * (1 * deriv (Real.besselI 2) (ω * t) +
      t * (ω * deriv (deriv (Real.besselI 2)) (ω * t))) =
      ((ω * t) ^ 2 + (2 : ℝ) ^ 2) * Real.besselI 2 (ω * t) / t := by
    field_simp [ht0]
    linarith
  rw [hsolve]
  field_simp [ht0]
  ring

private lemma besselOp_linear_comb (ν a b : ℝ) (f g : ℝ → ℝ)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (hg1 : Differentiable ℝ g) (hg2 : Differentiable ℝ (deriv g)) (t : ℝ) :
    besselOp ν (fun s ↦ a * f s + b * g s) t = a * besselOp ν f t + b * besselOp ν g t := by
  rw [besselOp_def, besselOp_def, besselOp_def]
  have hd1 : (fun s ↦ s * deriv (fun u ↦ a * f u + b * g u) s) =
      (fun s ↦ a * (s * deriv f s) + b * (s * deriv g s)) := by
    ext s
    rw [deriv_fun_add ((hf1 s).const_mul a) ((hg1 s).const_mul b),
      deriv_const_mul_field, deriv_const_mul_field]
    ring
  have hdiff1 : Differentiable ℝ (fun s ↦ s * deriv f s) :=
    differentiable_id.mul hf2
  have hdiff2 : Differentiable ℝ (fun s ↦ s * deriv g s) :=
    differentiable_id.mul hg2
  rw [hd1, deriv_fun_add ((hdiff1 t).const_mul a) ((hdiff2 t).const_mul b),
    deriv_const_mul_field, deriv_const_mul_field]
  ring

/-- Explicit analytical solution `y(t)` to the fourth-order Bessel / Plum differential equation
`(\ref{eq1ex1bis})` obtained by inverting `(\ref{pfB1})` (`arXiv:2303.08853`, Section 3,
Example 1 bis):
`y(t) = (1 / (2(4 + λ^2 μ))) * (((8 Y_0 - μ Y_1 + Y_0 λ^2 μ) / λ^2) J_2(λ t) +
  ((Y_1 μ + Y_0 λ^2 μ) / (8 / μ + λ^2)) I_2(√(8 / μ + λ^2) t))`. -/
noncomputable def plumBesselSolution (lam mu Y₀ Y₁ t : ℝ) : ℝ :=
  (1 / (2 * (4 + lam ^ 2 * mu))) *
    (((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * Real.besselJ 2 (lam * t) +
      ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) *
        Real.besselI 2 (Real.sqrt (8 / mu + lam ^ 2) * t))

private lemma besselOp_two_plumBesselSolution {lam mu Y₀ Y₁ t : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 < t) :
    besselOp 2 (plumBesselSolution lam mu Y₀ Y₁) t =
      (1 / (2 * (4 + lam ^ 2 * mu))) *
        (((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) *
            (-lam ^ 2 * Real.besselJ 2 (lam * t)) +
          ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) *
            ((8 / mu + lam ^ 2) * Real.besselI 2 (Real.sqrt (8 / mu + lam ^ 2) * t))) := by
  set ω := Real.sqrt (8 / mu + lam ^ 2)
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hωsq : ω ^ 2 = 8 / mu + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hf1 : Differentiable ℝ (fun s ↦ Real.besselJ 2 (lam * s)) :=
    fun s ↦ (hasDerivAt_besselJ_two_mul lam s).differentiableAt
  have hf2 : Differentiable ℝ (deriv (fun s ↦ Real.besselJ 2 (lam * s))) := by
    have heq : deriv (fun s ↦ Real.besselJ 2 (lam * s)) =
        fun s ↦ lam * deriv (Real.besselJ 2) (lam * s) := by
      ext s; exact (hasDerivAt_besselJ_two_mul lam s).deriv
    rw [heq]
    exact fun s ↦ ((hasDerivAt_deriv_besselJ_two_mul lam s).const_mul lam).differentiableAt
  have hg1 : Differentiable ℝ (fun s ↦ Real.besselI 2 (ω * s)) :=
    fun s ↦ (hasDerivAt_besselI_two_mul ω s).differentiableAt
  have hg2 : Differentiable ℝ (deriv (fun s ↦ Real.besselI 2 (ω * s))) := by
    have heq : deriv (fun s ↦ Real.besselI 2 (ω * s)) =
        fun s ↦ ω * deriv (Real.besselI 2) (ω * s) := by
      ext s; exact (hasDerivAt_besselI_two_mul ω s).deriv
    rw [heq]
    exact fun s ↦ ((hasDerivAt_deriv_besselI_two_mul ω s).const_mul ω).differentiableAt
  have hcomb : plumBesselSolution lam mu Y₀ Y₁ =
      fun s ↦ ((1 / (2 * (4 + lam ^ 2 * mu))) *
          ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2)) * Real.besselJ 2 (lam * s) +
        ((1 / (2 * (4 + lam ^ 2 * mu))) *
          ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2))) * Real.besselI 2 (ω * s) := by
    ext s
    unfold plumBesselSolution
    ring
  rw [hcomb, besselOp_linear_comb 2 _ _ _ _ hf1 hf2 hg1 hg2 t,
    besselOp_two_besselJ_mul hlam ht, besselOp_two_besselI_mul hω ht, hωsq]
  ring

/-- Equation `(\ref{eq1ex1bis})`: `plumBesselSolution lam mu Y₀ Y₁` solves the fourth-order Bessel
differential equation `[L_2^2 - (8 / μ) L_2 - (λ^2 + 8 / μ) λ^2] y(t) = 0` for all `t > 0`. -/
theorem plumBesselSolution_ode {lam mu Y₀ Y₁ t : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 < t) :
    besselOp 2 (besselOp 2 (plumBesselSolution lam mu Y₀ Y₁)) t -
      (8 / mu) * besselOp 2 (plumBesselSolution lam mu Y₀ Y₁) t -
      ((lam ^ 2 + 8 / mu) * lam ^ 2) * plumBesselSolution lam mu Y₀ Y₁ t = 0 := by
  set ω := Real.sqrt (8 / mu + lam ^ 2)
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hωsq : ω ^ 2 = 8 / mu + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hf1 : Differentiable ℝ (fun s ↦ Real.besselJ 2 (lam * s)) :=
    fun s ↦ (hasDerivAt_besselJ_two_mul lam s).differentiableAt
  have hf2 : Differentiable ℝ (deriv (fun s ↦ Real.besselJ 2 (lam * s))) := by
    have heq : deriv (fun s ↦ Real.besselJ 2 (lam * s)) =
        fun s ↦ lam * deriv (Real.besselJ 2) (lam * s) := by
      ext s; exact (hasDerivAt_besselJ_two_mul lam s).deriv
    rw [heq]
    exact fun s ↦ ((hasDerivAt_deriv_besselJ_two_mul lam s).const_mul lam).differentiableAt
  have hg1 : Differentiable ℝ (fun s ↦ Real.besselI 2 (ω * s)) :=
    fun s ↦ (hasDerivAt_besselI_two_mul ω s).differentiableAt
  have hg2 : Differentiable ℝ (deriv (fun s ↦ Real.besselI 2 (ω * s))) := by
    have heq : deriv (fun s ↦ Real.besselI 2 (ω * s)) =
        fun s ↦ ω * deriv (Real.besselI 2) (ω * s) := by
      ext s; exact (hasDerivAt_besselI_two_mul ω s).deriv
    rw [heq]
    exact fun s ↦ ((hasDerivAt_deriv_besselI_two_mul ω s).const_mul ω).differentiableAt
  have hL_eq : besselOp 2 (plumBesselSolution lam mu Y₀ Y₁) =ᶠ[𝓝 t]
      fun s ↦
        ((1 / (2 * (4 + lam ^ 2 * mu))) *
            ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * (-lam ^ 2)) *
          Real.besselJ 2 (lam * s) +
        ((1 / (2 * (4 + lam ^ 2 * mu))) *
            ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) * (8 / mu + lam ^ 2)) *
          Real.besselI 2 (ω * s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [besselOp_two_plumBesselSolution hlam hmu hs]
    dsimp only [ω]
    ring
  have hL2 : besselOp 2 (besselOp 2 (plumBesselSolution lam mu Y₀ Y₁)) t =
      besselOp 2 (fun s ↦
        ((1 / (2 * (4 + lam ^ 2 * mu))) *
            ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * (-lam ^ 2)) *
          Real.besselJ 2 (lam * s) +
        ((1 / (2 * (4 + lam ^ 2 * mu))) *
            ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) * (8 / mu + lam ^ 2)) *
          Real.besselI 2 (ω * s)) t := by
    conv_lhs => rw [besselOp_def]
    have hderiv_eq : (fun s ↦ s * deriv (besselOp 2 (plumBesselSolution lam mu Y₀ Y₁)) s) =ᶠ[𝓝 t]
        (fun s ↦ s * deriv (fun u ↦
          ((1 / (2 * (4 + lam ^ 2 * mu))) *
              ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * (-lam ^ 2)) *
            Real.besselJ 2 (lam * u) +
          ((1 / (2 * (4 + lam ^ 2 * mu))) *
              ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) * (8 / mu + lam ^ 2)) *
            Real.besselI 2 (ω * u)) s) :=
      hL_eq.deriv.mono fun s hs ↦ congrArg (s * ·) hs
    rw [hderiv_eq.deriv_eq, hL_eq.self_of_nhds, ← besselOp_def]
  rw [hL2, besselOp_linear_comb 2 _ _ _ _ hf1 hf2 hg1 hg2 t,
    besselOp_two_besselJ_mul hlam ht, besselOp_two_besselI_mul hω ht, hωsq,
    besselOp_two_plumBesselSolution hlam hmu ht]
  unfold plumBesselSolution
  dsimp only [ω]
  ring

/-- Bessel series expansion of `plumBesselSolution` matching `(\ref{pfB1})` for `t > 0`. -/
theorem plumBesselSolution_hasSum {lam mu Y₀ Y₁ t : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦
        ((1 / (2 * (4 + lam ^ 2 * mu))) *
          ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n)) *
        besselMonomial 2 n t)
      (plumBesselSolution lam mu Y₀ Y₁ t) := by
  unfold plumBesselSolution
  have hJ := (hasSum_besselJ_two_mul hlam ht).mul_left
    ((1 / (2 * (4 + lam ^ 2 * mu))) * ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2))
  have hI := (hasSum_besselI_two_sqrt_mul (lam := lam) hmu ht).mul_left
    ((1 / (2 * (4 + lam ^ 2 * mu))) * ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)))
  have hlam2 : lam ^ 2 ≠ 0 := by positivity
  have hω2 : 8 / mu + lam ^ 2 ≠ 0 := by positivity
  have hsum_eq :
      (1 / (2 * (4 + lam ^ 2 * mu))) * ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) *
          Real.besselJ 2 (lam * t) +
        (1 / (2 * (4 + lam ^ 2 * mu))) * ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) *
          Real.besselI 2 (√(8 / mu + lam ^ 2) * t) =
      (1 / (2 * (4 + lam ^ 2 * mu))) *
        (((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * Real.besselJ 2 (lam * t) +
          ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) *
            Real.besselI 2 (√(8 / mu + lam ^ 2) * t)) := by ring
  rw [← hsum_eq]
  refine (hJ.add hI).congr_fun fun n ↦ ?_
  have hc1 : ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * (lam ^ 2 * (-lam ^ 2) ^ n) =
      (8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n := by
    rw [← mul_assoc, div_mul_cancel₀ _ hlam2]
  have hc2 : ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) *
      ((8 / mu + lam ^ 2) * (8 / mu + lam ^ 2) ^ n) =
      (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n := by
    rw [← mul_assoc, div_mul_cancel₀ _ hω2]
  calc
    1 / (2 * (4 + lam ^ 2 * mu)) *
        ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n +
          (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n) * besselMonomial 2 n t
      = 1 / (2 * (4 + lam ^ 2 * mu)) *
          (((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * (lam ^ 2 * (-lam ^ 2) ^ n) +
            ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) *
              ((8 / mu + lam ^ 2) * (8 / mu + lam ^ 2) ^ n)) * besselMonomial 2 n t := by
          rw [hc1, hc2]
    _ = _ := by ring

/-- Initial condition `lim_{t → 0⁺} y(t) / f_{0,2}(t) = Y₀` for `plumBesselSolution`. -/
theorem plumBesselSolution_ic_zero {lam mu Y₀ Y₁ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (fun t ↦ plumBesselSolution lam mu Y₀ Y₁ t / besselMonomial 2 0 t)
      (𝓝[>] 0) (𝓝 Y₀) := by
  let a : ℕ → ℝ := fun n ↦ (1 / (2 * (4 + lam ^ 2 * mu))) *
    ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n +
      (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n)
  let R : ℝ := 8 / mu + lam ^ 2
  let C : ℝ := |1 / (2 * (4 + lam ^ 2 * mu))| *
    (|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hle : lam ^ 2 ≤ 8 / mu + lam ^ 2 := le_add_of_nonneg_left (by positivity)
  have ha : ∀ n, |a n| ≤ C * R ^ n := by
    intro n
    have h1 : |(-lam ^ 2) ^ n| ≤ (8 / mu + lam ^ 2) ^ n := by
      rw [abs_pow, abs_neg, abs_of_pos (by positivity)]
      exact pow_le_pow_left₀ (by positivity) hle n
    have h2 : |(8 / mu + lam ^ 2) ^ n| ≤ (8 / mu + lam ^ 2) ^ n := by
      rw [abs_pow, abs_of_pos (by positivity)]
    have hsum_le :
        |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n| ≤
          (|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) *
            (8 / mu + lam ^ 2) ^ n := by
      calc
        |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n|
          ≤ |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n| +
              |(Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n| := abs_add_le _ _
        _ = |8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| * |(-lam ^ 2) ^ n| +
              |Y₁ * mu + Y₀ * lam ^ 2 * mu| * |(8 / mu + lam ^ 2) ^ n| := by rw [abs_mul, abs_mul]
        _ ≤ |8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| * (8 / mu + lam ^ 2) ^ n +
              |Y₁ * mu + Y₀ * lam ^ 2 * mu| * (8 / mu + lam ^ 2) ^ n := by
          gcongr
        _ = (|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) *
              (8 / mu + lam ^ 2) ^ n := by ring
    calc
      |a n| = |1 / (2 * (4 + lam ^ 2 * mu))| *
          |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ n +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ n| := abs_mul _ _
      _ ≤ |1 / (2 * (4 + lam ^ 2 * mu))| *
          ((|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) *
            (8 / mu + lam ^ 2) ^ n) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = C * R ^ n := by dsimp [C, R]; ring
  have ha0 : a 0 = Y₀ := by
    dsimp [a]
    have hden : 4 + lam ^ 2 * mu ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hlim := tendsto_besselSeries_div_zero (by norm_num : (0 : ℝ) ≤ 2) hC hR a ha
  rw [ha0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [(plumBesselSolution_hasSum hlam hmu ht).tsum_eq]

/-- Initial condition `lim_{t → 0⁺} L_2 y(t) / f_{0,2}(t) = Y₁` for `plumBesselSolution`. -/
theorem plumBesselSolution_ic_one {lam mu Y₀ Y₁ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (fun t ↦ besselOp 2 (plumBesselSolution lam mu Y₀ Y₁) t / besselMonomial 2 0 t)
      (𝓝[>] 0) (𝓝 Y₁) := by
  let a : ℕ → ℝ := fun n ↦ (1 / (2 * (4 + lam ^ 2 * mu))) *
    ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ (n + 1) +
      (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ (n + 1))
  let R : ℝ := 8 / mu + lam ^ 2
  let C : ℝ := |1 / (2 * (4 + lam ^ 2 * mu))| *
    (|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) * R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hle : lam ^ 2 ≤ 8 / mu + lam ^ 2 := le_add_of_nonneg_left (by positivity)
  have ha : ∀ n, |a n| ≤ C * R ^ n := by
    intro n
    dsimp [a, C, R]
    rw [abs_mul]
    have h1 : |(-lam ^ 2) ^ (n + 1)| ≤ (8 / mu + lam ^ 2) ^ (n + 1) := by
      rw [abs_pow, abs_neg, abs_of_pos (by positivity)]
      exact pow_le_pow_left₀ (by positivity) hle (n + 1)
    have h2 : |(8 / mu + lam ^ 2) ^ (n + 1)| ≤ (8 / mu + lam ^ 2) ^ (n + 1) := by
      rw [abs_pow, abs_of_pos (by positivity)]
    have hsum_le :
        |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ (n + 1) +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ (n + 1)| ≤
          (|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) *
            (8 / mu + lam ^ 2) ^ (n + 1) := by
      calc
        |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ (n + 1) +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ (n + 1)|
          ≤ |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ (n + 1)| +
              |(Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ (n + 1)| := abs_add_le _ _
        _ = |8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| * |(-lam ^ 2) ^ (n + 1)| +
              |Y₁ * mu + Y₀ * lam ^ 2 * mu| * |(8 / mu + lam ^ 2) ^ (n + 1)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| * (8 / mu + lam ^ 2) ^ (n + 1) +
              |Y₁ * mu + Y₀ * lam ^ 2 * mu| * (8 / mu + lam ^ 2) ^ (n + 1) := by
            gcongr
        _ = (|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) *
              (8 / mu + lam ^ 2) ^ (n + 1) := by ring
    calc
      |1 / (2 * (4 + lam ^ 2 * mu))| *
          |(8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * (-lam ^ 2) ^ (n + 1) +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) * (8 / mu + lam ^ 2) ^ (n + 1)|
        ≤ |1 / (2 * (4 + lam ^ 2 * mu))| *
            ((|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) *
              (8 / mu + lam ^ 2) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = |1 / (2 * (4 + lam ^ 2 * mu))| *
            (|8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu| + |Y₁ * mu + Y₀ * lam ^ 2 * mu|) *
            (8 / mu + lam ^ 2) * (8 / mu + lam ^ 2) ^ n := by
          rw [pow_succ]; ring
  have ha0 : a 0 = Y₁ := by
    dsimp [a]
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hden : 4 + lam ^ 2 * mu ≠ 0 := by positivity
    field_simp [hmu0, hden]
    ring
  have hlim := tendsto_besselSeries_div_zero (by norm_num : (0 : ℝ) ≤ 2) hC hR a ha
  rw [ha0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hL_hasSum : HasSum (fun n : ℕ ↦ a n * besselMonomial 2 n t)
      (besselOp 2 (plumBesselSolution lam mu Y₀ Y₁) t) := by
    have hJ := (hasSum_besselJ_two_mul hlam ht).mul_left
      ((1 / (2 * (4 + lam ^ 2 * mu))) *
        ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * (-lam ^ 2))
    have hI := (hasSum_besselI_two_sqrt_mul (lam := lam) hmu ht).mul_left
      ((1 / (2 * (4 + lam ^ 2 * mu))) *
        ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) * (8 / mu + lam ^ 2))
    have hlam2 : lam ^ 2 ≠ 0 := by positivity
    have hω2 : 8 / mu + lam ^ 2 ≠ 0 := by positivity
    have hsum_eq :
        (1 / (2 * (4 + lam ^ 2 * mu))) *
            ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * (-lam ^ 2) *
            Real.besselJ 2 (lam * t) +
          (1 / (2 * (4 + lam ^ 2 * mu))) *
            ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) * (8 / mu + lam ^ 2) *
            Real.besselI 2 (√(8 / mu + lam ^ 2) * t) =
        (1 / (2 * (4 + lam ^ 2 * mu))) *
          (((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) *
              (-lam ^ 2 * Real.besselJ 2 (lam * t)) +
            ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2)) *
              ((8 / mu + lam ^ 2) * Real.besselI 2 (√(8 / mu + lam ^ 2) * t))) := by ring
    rw [besselOp_two_plumBesselSolution hlam hmu ht, ← hsum_eq]
    refine (hJ.add hI).congr_fun fun n ↦ ?_
    rw [pow_succ, pow_succ]
    have hc1 : ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2 * -lam ^ 2) *
        (lam ^ 2 * (-lam ^ 2) ^ n) =
        (8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * ((-lam ^ 2) ^ n * -lam ^ 2) := by
      calc
        ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2 * -lam ^ 2) *
            (lam ^ 2 * (-lam ^ 2) ^ n)
          = (((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2) * lam ^ 2) *
              ((-lam ^ 2) ^ n * -lam ^ 2) := by ring
        _ = (8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * ((-lam ^ 2) ^ n * -lam ^ 2) := by
              rw [div_mul_cancel₀ _ hlam2]
    have hc2 : ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2) * (8 / mu + lam ^ 2)) *
        ((8 / mu + lam ^ 2) * (8 / mu + lam ^ 2) ^ n) =
        (Y₁ * mu + Y₀ * lam ^ 2 * mu) * ((8 / mu + lam ^ 2) ^ n * (8 / mu + lam ^ 2)) := by
      rw [div_mul_cancel₀ _ hω2]
      ring
    calc
      1 / (2 * (4 + lam ^ 2 * mu)) *
          ((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) * ((-lam ^ 2) ^ n * -lam ^ 2) +
            (Y₁ * mu + Y₀ * lam ^ 2 * mu) *
              ((8 / mu + lam ^ 2) ^ n * (8 / mu + lam ^ 2))) * besselMonomial 2 n t
        = 1 / (2 * (4 + lam ^ 2 * mu)) *
            (((8 * Y₀ - mu * Y₁ + Y₀ * lam ^ 2 * mu) / lam ^ 2 * -lam ^ 2) *
                (lam ^ 2 * (-lam ^ 2) ^ n) +
              ((Y₁ * mu + Y₀ * lam ^ 2 * mu) / (8 / mu + lam ^ 2) * (8 / mu + lam ^ 2)) *
                ((8 / mu + lam ^ 2) * (8 / mu + lam ^ 2) ^ n)) * besselMonomial 2 n t := by
            rw [hc1, hc2]
      _ = _ := by ring
  rw [hL_hasSum.tsum_eq]

/-- Order-two Bessel recurrence identity `J_2(u) = -J_0(u) + (2 / u) J_1(u)` for `u > 0`
(`arXiv:2303.08853`, Section 3, Example 1 bis). -/
theorem besselJ_two_eq {u : ℝ} (hu : u ≠ 0) :
    Real.besselJ 2 u = -Real.besselJ 0 u + (2 / u) * Real.besselJ 1 u := by
  have h := Real.two_mul_self_mul_besselJ 1 u
  norm_num at h
  field_simp [hu]
  linarith

/-- Order-two modified Bessel recurrence identity `I_2(u) = I_0(u) - (2 / u) I_1(u)` for `u ≠ 0`
(`arXiv:2303.08853`, Section 3, Example 1 bis). -/
theorem besselI_two_eq {u : ℝ} (hu : u ≠ 0) :
    Real.besselI 2 u = Real.besselI 0 u - (2 / u) * Real.besselI 1 u := by
  have h := Real.two_mul_self_mul_besselI 1 u
  norm_num at h
  field_simp [hu]
  linarith

end EigenfunctionsAndFourthOrderODE

end Papers.arxiv_2303_08853
