module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_12931.OmegaHolomorphic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Poisson Fourier Modes on $\Omega$

Formalization of the Poisson Fourier modes $P_n^{-m} \in \mathcal{H}(\Omega)$ (`m : ℕ`, `n : ℤ`),
their holomorphic extension across all four canonical coordinate charts of $\Omega$, their Gauss
hypergeometric and explicit rational representations, their generalized Poisson-kernel Fourier
integral representation on $\mathbb{D} \times \mathbb{D}$, their involutive and scaling symmetries,
their Jacobi polynomial representation, and their affine Laplace eigenfunction differential
equation from Annika Moucha, *Spectral synthesis of the invariant Laplacian and complexified
spherical harmonics* (`arXiv:2312.12931`).

## Main declarations

* `Papers.arxiv_2312_12931.pfmChart00`, `pfmChart11`, `pfmChart01`, `pfmChart10`,
  `pfmChart00_eq_hypergeometric`.
* `Papers.arxiv_2312_12931.pfmFun`, `isHolomorphicOmega_pfmFun`, `pfmOmega`,
  `pfmOmega_eq_zero_of_lt`, `pfmOmega_coeProd_eq_hypergeometric`,
  `pfmOmega_coeProd_nonneg`, `pfmOmega_coeProd_nonpos`.
* `Papers.arxiv_2312_12931.pfmFun_coeProd_eq_fourierIntegral`,
  `pfmFun_omegaSwap`, `pfmFun_omegaFlip`, `pfmFun_zero_zero`, `pfmFun_ellHatC_neg`.
* `Papers.arxiv_2312_12931.scaleOnePoint`, `omegaScale`, `pfmFun_omegaScale`,
  `pfmFun_coeProd_scale_unitCircle`.
* `Papers.arxiv_2312_12931.pfmFun_coeProd_eq_jacobiPoly`,
  `pfmOmega_coeProd_eq_jacobiPoly`, `affineLaplacian_pfmFun`.

## Source correspondence

* `\label{eq:PoissonFourier}` & `\label{rem:PFMIntro}` (`l.474–515`): `pfmChart00`, `pfmFun`,
  `pfmOmega`, `pfmOmega_eq_zero_of_lt`, `pfmOmega_coeProd_eq_hypergeometric`,
  `pfmOmega_coeProd_nonneg`, `pfmOmega_coeProd_nonpos`, `pfmFun_coeProd_eq_fourierIntegral`,
  `pfmFun_omegaSwap`.
* `\label{eq:nhomogeniety}` (`l.525–533`) & affine eigenfunction identity (`l.539`):
  `omegaScale`, `pfmFun_omegaScale`, `pfmFun_coeProd_scale_unitCircle`, `affineLaplacian_pfmFun`.
* `\label{lem:Jacobipolynomials}` & `\label{eq:PoissonisJacobi}` (`l.585–610`):
  `pfmFun_coeProd_eq_jacobiPoly`, `pfmOmega_coeProd_eq_jacobiPoly`.
* Inversion and rotated-diagonal symmetries (`l.915`, `l.1457–1458`):
  `pfmFun_omegaFlip`, `pfmFun_zero_zero`, `pfmFun_ellHatC_neg`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric OnePoint Polynomial Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Nat Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Explicit rational formulas in the four coordinate charts and `₂F₁` equivalence -/

private lemma neg_one_zpow_eq_pow_natAbs (n : ℤ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨d, rfl | rfl⟩
  · simp
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]; norm_num

private lemma succ_mul_choose_sub {m k : ℕ} (hk : k < m) :
    (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hk)
  have h2 := Nat.choose_mul_factorial_mul_factorial hk.le
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  rw [Nat.factorial_succ] at h1
  rw [hsub, Nat.factorial_succ] at h2
  refine Nat.eq_of_mul_eq_mul_right (mul_pos k.factorial_pos (m - (k + 1)).factorial_pos) ?_
  calc (k + 1) * m.choose (k + 1) * (k ! * (m - (k + 1))!)
      = m.choose (k + 1) * ((k + 1) * k !) * (m - (k + 1))! := by ring
    _ = m ! := h1
    _ = m.choose k * k ! * ((m - (k + 1) + 1) * (m - (k + 1))!) := h2.symm
    _ = (m - k) * m.choose k * (k ! * (m - (k + 1))!) := by rw [← hsub]; ring

/-- Rational expression for the Poisson Fourier mode $P_n^{-m}$ in the affine `(0, 0)`-chart
`(z, w) ∈ ℂ × ℂ` (`z * w ≠ 1`). -/
def pfmChart00 (m : ℕ) (n : ℤ) (p : ℂ × ℂ) : ℂ :=
  if n.natAbs ≤ m then
    (-1 : ℂ) ^ n.natAbs * ∑ k ∈ range (m - n.natAbs + 1),
      (m.choose (k + n.natAbs) : ℂ) * (m.choose k : ℂ) *
        ((if 0 ≤ n then p.1 ^ k * p.2 ^ (k + n.natAbs)
          else p.1 ^ (k + n.natAbs) * p.2 ^ k) / (1 - p.1 * p.2) ^ m)
  else 0

theorem pfmChart00_def (m : ℕ) (n : ℤ) (p : ℂ × ℂ) :
    pfmChart00 m n p =
      if n.natAbs ≤ m then
        (-1 : ℂ) ^ n.natAbs * ∑ k ∈ range (m - n.natAbs + 1),
          (m.choose (k + n.natAbs) : ℂ) * (m.choose k : ℂ) *
            ((if 0 ≤ n then p.1 ^ k * p.2 ^ (k + n.natAbs)
              else p.1 ^ (k + n.natAbs) * p.2 ^ k) / (1 - p.1 * p.2) ^ m)
      else 0 := by rw [pfmChart00]

/-- Expression for $P_n^{-m}$ in the inverted `(1, 1)`-chart `(u, v) ↦ (1/u, 1/v)`. -/
def pfmChart11 (m : ℕ) (n : ℤ) (p : ℂ × ℂ) : ℂ := (-1 : ℂ) ^ m * pfmChart00 m n (p.2, p.1)

theorem pfmChart11_def (m : ℕ) (n : ℤ) (p : ℂ × ℂ) :
    pfmChart11 m n p = (-1 : ℂ) ^ m * pfmChart00 m n (p.2, p.1) := by rw [pfmChart11]

/-- Expression for $P_n^{-m}$ in the mixed `(0, 1)`-chart `(z, v) ↦ (z, 1/v)` (`z ≠ v`). -/
def pfmChart01 (m : ℕ) (n : ℤ) (p : ℂ × ℂ) : ℂ :=
  if n.natAbs ≤ m then
    (-1 : ℂ) ^ n.natAbs * ∑ k ∈ range (m - n.natAbs + 1),
      (m.choose (k + n.natAbs) : ℂ) * (m.choose k : ℂ) *
        ((if 0 ≤ n then p.1 ^ k * p.2 ^ (m - n.natAbs - k)
          else p.1 ^ (k + n.natAbs) * p.2 ^ (m - k)) / (p.2 - p.1) ^ m)
  else 0

theorem pfmChart01_def (m : ℕ) (n : ℤ) (p : ℂ × ℂ) :
    pfmChart01 m n p =
      if n.natAbs ≤ m then
        (-1 : ℂ) ^ n.natAbs * ∑ k ∈ range (m - n.natAbs + 1),
          (m.choose (k + n.natAbs) : ℂ) * (m.choose k : ℂ) *
            ((if 0 ≤ n then p.1 ^ k * p.2 ^ (m - n.natAbs - k)
              else p.1 ^ (k + n.natAbs) * p.2 ^ (m - k)) / (p.2 - p.1) ^ m)
      else 0 := by rw [pfmChart01]

/-- Expression for $P_n^{-m}$ in the mixed `(1, 0)`-chart `(u, w) ↦ (1/u, w)` (`u ≠ w`). -/
def pfmChart10 (m : ℕ) (n : ℤ) (p : ℂ × ℂ) : ℂ := pfmChart01 m (-n) (p.2, p.1)

theorem pfmChart10_def (m : ℕ) (n : ℤ) (p : ℂ × ℂ) :
    pfmChart10 m n p = pfmChart01 m (-n) (p.2, p.1) := by rw [pfmChart10]

@[simp] theorem pfmChart00_eq_zero_of_lt {m : ℕ} {n : ℤ} (h : m < n.natAbs) (p : ℂ × ℂ) :
    pfmChart00 m n p = 0 := by
  rw [pfmChart00_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)]

@[simp] theorem pfmChart01_eq_zero_of_lt {m : ℕ} {n : ℤ} (h : m < n.natAbs) (p : ℂ × ℂ) :
    pfmChart01 m n p = 0 := by
  rw [pfmChart01_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)]

/-- Explicit rational sum for `pfmChart00` when `n = (d : ℤ) ≥ 0` and `d ≤ m`. -/
theorem pfmChart00_of_nonneg (m d : ℕ) (hd : d ≤ m) (z w : ℂ) :
    pfmChart00 m (d : ℤ) (z, w) =
      (-1 : ℂ) ^ d * ∑ k ∈ range (m - d + 1),
        (m.choose (k + d) : ℂ) * (m.choose k : ℂ) * (z ^ k * w ^ (k + d) / (1 - z * w) ^ m) := by
  simp [pfmChart00_def, hd]

/-- Explicit rational sum for `pfmChart00` when `n = -(d : ℤ) ≤ 0` and `d ≤ m`. -/
theorem pfmChart00_of_nonpos (m d : ℕ) (hd : d ≤ m) (z w : ℂ) :
    pfmChart00 m (-(d : ℤ)) (z, w) =
      (-1 : ℂ) ^ d * ∑ k ∈ range (m - d + 1),
        (m.choose (k + d) : ℂ) * (m.choose k : ℂ) * (z ^ (k + d) * w ^ k / (1 - z * w) ^ m) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [pfmChart00_def]
  · simp [pfmChart00_def, hd, hd0]

/-- Swapping `(z, w)` in `pfmChart00` negates the mode index `n`. -/
theorem pfmChart00_swap (m : ℕ) (n : ℤ) (z w : ℂ) :
    pfmChart00 m n (w, z) = pfmChart00 m (-n) (z, w) := by
  by_cases hle : n.natAbs ≤ m
  · rw [pfmChart00_def, pfmChart00_def, Int.natAbs_neg]
    simp only [hle, ↓reduceIte]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h1 : ¬ (0 ≤ n) := not_le.mpr hn
      have h2 : 0 ≤ -n := by omega
      simp only [h1, h2, ↓reduceIte, mul_comm]
    · simp [mul_comm]
    · have h1 : 0 ≤ n := hn.le
      have h2 : ¬ (0 ≤ -n) := by omega
      simp only [h1, h2, ↓reduceIte, mul_comm]
  · rw [pfmChart00_eq_zero_of_lt (not_le.mp hle),
      pfmChart00_eq_zero_of_lt (by simpa using not_le.mp hle)]

private lemma ascPochhammer_eval_neg_natCast (N k : ℕ) :
    (ascPochhammer ℂ k).eval (-(N : ℂ)) = (-1 : ℂ) ^ k * (k ! : ℂ) * (N.choose k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih]
    by_cases hk : k < N
    · have hchC : ((k : ℂ) + 1) * (N.choose (k + 1) : ℂ) =
          ((N : ℂ) - (k : ℂ)) * (N.choose k : ℂ) := by
        have hc := congrArg (Nat.cast (R := ℂ)) (succ_mul_choose_sub hk)
        push_cast at hc; rwa [Nat.cast_sub hk.le] at hc
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      calc ((-1 : ℂ) ^ k * (k ! : ℂ) * (N.choose k : ℂ)) * (-(N : ℂ) + (k : ℂ))
          = (-1 : ℂ) ^ k * (-1 : ℂ) * (k ! : ℂ) * (((N : ℂ) - (k : ℂ)) * (N.choose k : ℂ)) := by
            ring
        _ = (-1 : ℂ) ^ k * (-1 : ℂ) * (k ! : ℂ) * (((k : ℂ) + 1) * (N.choose (k + 1) : ℂ)) := by
            rw [← hchC]
        _ = (-1 : ℂ) ^ k * (-1 : ℂ) * (((k + 1 : ℕ) : ℂ) * (k ! : ℂ)) *
              (N.choose (k + 1) : ℂ) := by push_cast; ring
    · rcases eq_or_lt_of_le (not_lt.mp hk) with rfl | hlt
      · simp
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]; simp

private lemma ascPochhammer_eval_natCast_add_one (d k : ℕ) :
    (ascPochhammer ℂ k).eval ((d : ℂ) + 1) = (k ! : ℂ) * ((k + d).choose d : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih, Nat.factorial_succ]
    have hch : (k + 1 + d).choose (k + 1) * (k + 1) = (k + 1 + d) * (k + d).choose k := by
      simpa [Nat.add_right_comm, Nat.add_assoc] using
        (Nat.add_one_mul_choose_eq (k + d) k).symm
    have hsym1 : (k + 1 + d).choose d = (k + 1 + d).choose (k + 1) :=
      (Nat.choose_symm_add (a := k + 1) (b := d)).symm
    have hsym2 : (k + d).choose d = (k + d).choose k :=
      (Nat.choose_symm_add (a := k) (b := d)).symm
    have hchC : ((k + 1 + d).choose d : ℂ) * ((k : ℂ) + 1) =
        ((d : ℂ) + 1 + (k : ℂ)) * ((k + d).choose d : ℂ) := by
      rw [hsym1, hsym2]
      have hc := congrArg (Nat.cast (R := ℂ)) hch
      push_cast at hc; linear_combination hc
    push_cast
    calc (k ! : ℂ) * ((k + d).choose d : ℂ) * ((d : ℂ) + 1 + (k : ℂ))
        = (k ! : ℂ) * (((d : ℂ) + 1 + (k : ℂ)) * ((k + d).choose d : ℂ)) := by ring
      _ = (k ! : ℂ) * (((k + 1 + d).choose d : ℂ) * ((k : ℂ) + 1)) := by rw [← hchC]
      _ = ((k : ℂ) + 1) * (k ! : ℂ) * ((k + 1 + d).choose d : ℂ) := by ring

/-- Equivalence between the rational sum `pfmChart00` and the Gauss hypergeometric definition
of $P_n^{-m}(z, w)$ on `z * w ≠ 1`. -/
theorem pfmChart00_eq_hypergeometric (m : ℕ) (n : ℤ) {z w : ℂ} (_hzw : z * w ≠ 1) :
    pfmChart00 m n (z, w) =
      (-1 : ℂ) ^ n * (m.choose n.natAbs : ℂ) * (1 - z * w) ^ (-(m : ℤ)) *
        ordinaryHypergeometric (-(m : ℂ)) ((n.natAbs : ℂ) - (m : ℂ)) ((n.natAbs : ℂ) + 1)
          (z * w) *
        (if 0 ≤ n then w ^ n.natAbs else z ^ n.natAbs) := by
  rw [neg_one_zpow_eq_pow_natAbs]
  by_cases hd : n.natAbs ≤ m
  · let d := n.natAbs
    rw [pfmChart00_def]; simp only [hd, ↓reduceIte]
    have hparam : ((d : ℂ) - (m : ℂ)) = -((m - d : ℕ) : ℂ) := by rw [Nat.cast_sub hd]; ring
    rw [show (n.natAbs : ℂ) - (m : ℂ) = -((m - d : ℕ) : ℂ) from hparam,
      ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
      tsum_eq_sum (s := range (m - d + 1))]
    · rw [zpow_neg, zpow_natCast, mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m - d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hkfact : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hkch : ((k + d).choose d : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left d k)).ne'
      have htri : (m.choose d : ℂ) * ((m - d).choose k : ℂ) =
          (m.choose (k + d) : ℂ) * ((k + d).choose d : ℂ) := by
        have hnat := Nat.choose_mul (n := m) (k := k + d) (s := d) (by omega)
        rw [Nat.add_sub_cancel] at hnat; exact_mod_cast hnat.symm
      rw [ascPochhammer_eval_neg_natCast m k, ascPochhammer_eval_neg_natCast (m - d) k,
        ascPochhammer_eval_natCast_add_one d k, smul_eq_mul]
      have hcoef :
          (m.choose d : ℂ) * ((k ! : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (k ! : ℂ) * (m.choose k : ℂ)) *
            ((-1 : ℂ) ^ k * (k ! : ℂ) * ((m - d).choose k : ℂ)) *
            ((k ! : ℂ) * ((k + d).choose d : ℂ))⁻¹) =
          (m.choose (k + d) : ℂ) * (m.choose k : ℂ) := by
        have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
        calc (m.choose d : ℂ) * ((k ! : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (k ! : ℂ) * (m.choose k : ℂ)) *
                ((-1 : ℂ) ^ k * (k ! : ℂ) * ((m - d).choose k : ℂ)) *
                ((k ! : ℂ) * ((k + d).choose d : ℂ))⁻¹)
            = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (m.choose k : ℂ) *
                ((m.choose d : ℂ) * ((m - d).choose k : ℂ)) *
                ((k ! : ℂ) * (k ! : ℂ)⁻¹) * ((k ! : ℂ) * (k ! : ℂ)⁻¹) *
                ((k + d).choose d : ℂ)⁻¹ := by rw [mul_inv_rev]; ring
          _ = (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
                (((k + d).choose d : ℂ) * ((k + d).choose d : ℂ)⁻¹) := by
                rw [hneg1, htri, mul_inv_cancel₀ hkfact]; ring
          _ = (m.choose (k + d) : ℂ) * (m.choose k : ℂ) := by rw [mul_inv_cancel₀ hkch, mul_one]
      have hpow :
          ((1 - z * w) ^ m)⁻¹ * (z * w) ^ k * (if 0 ≤ n then w ^ d else z ^ d) =
            (if 0 ≤ n then z ^ k * w ^ (k + d) else z ^ (k + d) * w ^ k) / (1 - z * w) ^ m := by
        rw [mul_pow]; split_ifs <;> (rw [pow_add, div_eq_mul_inv]; ring)
      change (-1 : ℂ) ^ d * ((m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
        ((if 0 ≤ n then z ^ k * w ^ (k + d) else z ^ (k + d) * w ^ k) / (1 - z * w) ^ m)) = _
      rw [← hpow, ← hcoef]; ring
    · intro k hk
      have hgt : m - d < k := by
        by_contra hle; exact hk (mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
      rw [ascPochhammer_eval_neg_natCast (m - d) k, Nat.choose_eq_zero_of_lt hgt]; simp
  · have hlt : m < n.natAbs := not_le.mp hd
    rw [pfmChart00_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt]; simp

/-! ### 2. Chart overlaps, global extension `pfmFun`, and holomorphicity on `OmegaDomain` -/

private lemma pfmChart00_inv_right (m : ℕ) (n : ℤ) {z v : ℂ} (hv : v ≠ 0) (hzv : z ≠ v) :
    pfmChart00 m n (z, v⁻¹) = pfmChart01 m n (z, v) := by
  by_cases hd : n.natAbs ≤ m
  · rw [pfmChart00_def, pfmChart01_def]; simp only [hd, ↓reduceIte]
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m - n.natAbs := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hvz : v - z ≠ 0 := sub_ne_zero.mpr hzv.symm
    have hden : 1 - z * v⁻¹ = (v - z) / v := by field_simp [hv]
    congr 1; rw [hden, div_pow]
    split_ifs with hn
    · rw [inv_pow]
      have hexp : v ^ m = v ^ (k + n.natAbs) * v ^ (m - n.natAbs - k) := by
        rw [← pow_add]; congr 1; omega
      have hvp : v ^ (k + n.natAbs) ≠ 0 := pow_ne_zero _ hv
      have hvmp : v ^ m ≠ 0 := pow_ne_zero _ hv
      field_simp [hvz, hvp, hvmp]; rw [hexp]; ring
    · rw [inv_pow]
      have hexp : v ^ m = v ^ k * v ^ (m - k) := by rw [← pow_add]; congr 1; omega
      have hvp : v ^ k ≠ 0 := pow_ne_zero _ hv
      have hvmp : v ^ m ≠ 0 := pow_ne_zero _ hv
      field_simp [hvz, hvp, hvmp]; rw [hexp]; ring
  · rw [pfmChart00_eq_zero_of_lt (not_le.mp hd), pfmChart01_eq_zero_of_lt (not_le.mp hd)]

private lemma pfmChart00_inv_inv (m : ℕ) (n : ℤ) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u * v ≠ 1) :
    pfmChart00 m n (u⁻¹, v⁻¹) = (-1 : ℂ) ^ m * pfmChart00 m n (v, u) := by
  by_cases hd : n.natAbs ≤ m
  · let d := n.natAbs
    rw [pfmChart00_def, pfmChart00_def]; simp only [hd, ↓reduceIte]
    have h1uv : 1 - v * u ≠ 0 := by rw [mul_comm]; exact sub_ne_zero.mpr huv.symm
    have hden : (1 - u⁻¹ * v⁻¹) ^ m = (-1 : ℂ) ^ m * (1 - v * u) ^ m / (u ^ m * v ^ m) := by
      have h1 : 1 - u⁻¹ * v⁻¹ = (-1 : ℂ) * (1 - v * u) / (u * v) := by field_simp [hu, hv]; ring
      rw [h1, div_pow, mul_pow, mul_pow]
    have hsum :
        ∑ k ∈ range (m - d + 1),
          (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
            ((if 0 ≤ n then (u⁻¹) ^ k * (v⁻¹) ^ (k + d)
              else (u⁻¹) ^ (k + d) * (v⁻¹) ^ k) / (1 - u⁻¹ * v⁻¹) ^ m) =
        (-1 : ℂ) ^ m * ∑ j ∈ range (m - d + 1),
          (m.choose (j + d) : ℂ) * (m.choose j : ℂ) *
            ((if 0 ≤ n then v ^ j * u ^ (j + d)
              else v ^ (j + d) * u ^ j) / (1 - v * u) ^ m) := by
      rw [← sum_range_reflect (fun k ↦
        (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
          ((if 0 ≤ n then (u⁻¹) ^ k * (v⁻¹) ^ (k + d)
            else (u⁻¹) ^ (k + d) * (v⁻¹) ^ k) / (1 - u⁻¹ * v⁻¹) ^ m)) (m - d + 1), mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m - d := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show m - d + 1 - 1 - j = m - d - j by omega]
      have hch1 : m.choose (m - d - j + d) = m.choose j := by
        rw [show m - d - j + d = m - j by omega]; exact Nat.choose_symm (by omega)
      have hch2 : m.choose (m - d - j) = m.choose (j + d) := by
        rw [show m - d - j = m - (j + d) by omega]; exact Nat.choose_symm (by omega)
      rw [hch1, hch2, hden]
      have hnegm_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have h1uv_m : (1 - v * u) ^ m ≠ 0 := pow_ne_zero m h1uv
      have hneg_sq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      split_ifs with hn
      · rw [inv_pow, inv_pow, div_div_eq_mul_div,
          show u ^ m = u ^ (m - d - j) * u ^ (j + d) by rw [← pow_add]; congr 1; omega,
          show v ^ m = v ^ (m - d - j + d) * v ^ j by rw [← pow_add]; congr 1; omega]
        have hu1 : u ^ (m - d - j) ≠ 0 := pow_ne_zero _ hu
        have hv1 : v ^ (m - d - j + d) ≠ 0 := pow_ne_zero _ hv
        field_simp [hnegm_ne, h1uv_m, hu1, hv1]; rw [hneg_sq]; ring
      · rw [inv_pow, inv_pow, div_div_eq_mul_div,
          show u ^ m = u ^ (m - d - j + d) * u ^ j by rw [← pow_add]; congr 1; omega,
          show v ^ m = v ^ (m - d - j) * v ^ (j + d) by rw [← pow_add]; congr 1; omega]
        have hu1 : u ^ (m - d - j + d) ≠ 0 := pow_ne_zero _ hu
        have hv1 : v ^ (m - d - j) ≠ 0 := pow_ne_zero _ hv
        field_simp [hnegm_ne, h1uv_m, hu1, hv1]; rw [hneg_sq]; ring
    change (-1 : ℂ) ^ d * _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ d * _)
    rw [hsum]; ring
  · rw [pfmChart00_eq_zero_of_lt (not_le.mp hd), pfmChart00_eq_zero_of_lt (not_le.mp hd), mul_zero]

private lemma pfmChart01_zero_right_eq_chart11 {u : ℂ} (hu : u ≠ 0) (m : ℕ) (n : ℤ) :
    pfmChart01 m n (u⁻¹, 0) = pfmChart11 m n (u, 0) := by
  rw [pfmChart11_def]
  by_cases hd : n.natAbs ≤ m
  · let d := n.natAbs
    rw [pfmChart01_def, pfmChart00_def]; simp only [hd, ↓reduceIte]
    change (-1 : ℂ) ^ d * _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ d * _)
    by_cases hn : 0 ≤ n
    · have hsum01 :
          ∑ k ∈ range (m - d + 1),
            (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
              ((if 0 ≤ n then (u⁻¹) ^ k * (0 : ℂ) ^ (m - d - k)
                else (u⁻¹) ^ (k + d) * (0 : ℂ) ^ (m - k)) / ((0 : ℂ) - u⁻¹) ^ m) =
          (m.choose d : ℂ) * ((-1 : ℂ) ^ m * u ^ d) := by
        rw [sum_eq_single (m - d)]
        · simp only [hn, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, zero_sub]
          have hmd : m - d + d = m := Nat.sub_add_cancel hd
          have hsym : m.choose (m - d) = m.choose d := Nat.choose_symm hd
          rw [hmd, Nat.choose_self, Nat.cast_one, one_mul, hsym]
          have hneg : (-u⁻¹) ^ m = (-1 : ℂ) ^ m * (u ^ m)⁻¹ := by
            rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
          have hexp : u ^ m = u ^ (m - d) * u ^ d := by rw [← pow_add, hmd]
          have hneg_sq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          rw [hneg, inv_pow]
          have hu1 : u ^ (m - d) ≠ 0 := pow_ne_zero _ hu
          have hum : u ^ m ≠ 0 := pow_ne_zero _ hu
          have hnm : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [hu1, hum, hnm]; rw [hexp, hneg_sq]; ring
        · intro k hk hkne
          have hlt : k < m - d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkne
          simp [hn, zero_pow (by omega : m - d - k ≠ 0)]
        · intro hmem; exact absurd (mem_range.mpr (Nat.lt_succ_self (m - d))) hmem
      have hsum00 :
          ∑ k ∈ range (m - d + 1),
            (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
              ((if 0 ≤ n then (0 : ℂ) ^ k * u ^ (k + d)
                else (0 : ℂ) ^ (k + d) * u ^ k) / (1 - (0 : ℂ) * u) ^ m) =
          (m.choose d : ℂ) * u ^ d := by
        rw [sum_eq_single 0]
        · simp [hn]
        · intro k _ hk0; simp [hn, zero_pow hk0]
        · intro hmem; exact absurd (mem_range.mpr (Nat.succ_pos _)) hmem
      rw [hsum01, hsum00]; ring
    · have hd0 : d ≠ 0 := fun h0 ↦ hn (by have := Int.natAbs_eq_zero.mp h0; omega)
      have hsum01 :
          ∑ k ∈ range (m - d + 1),
            (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
              ((if 0 ≤ n then (u⁻¹) ^ k * (0 : ℂ) ^ (m - d - k)
                else (u⁻¹) ^ (k + d) * (0 : ℂ) ^ (m - k)) / ((0 : ℂ) - u⁻¹) ^ m) = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        have hkm : k ≤ m - d := Nat.lt_succ_iff.mp (mem_range.mp hk)
        simp [hn, zero_pow (by omega : m - k ≠ 0)]
      have hsum00 :
          ∑ k ∈ range (m - d + 1),
            (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
              ((if 0 ≤ n then (0 : ℂ) ^ k * u ^ (k + d)
                else (0 : ℂ) ^ (k + d) * u ^ k) / (1 - (0 : ℂ) * u) ^ m) = 0 :=
        sum_eq_zero fun k _ ↦ by simp [hn, zero_pow (by omega : k + d ≠ 0)]
      rw [hsum01, hsum00]; simp
  · rw [pfmChart01_eq_zero_of_lt (not_le.mp hd), pfmChart00_eq_zero_of_lt (not_le.mp hd), mul_zero]

/-- Global Poisson Fourier mode $P_n^{-m} : \Omega \to \mathbb{C}$ (`m : ℕ`, `n : ℤ`). -/
def pfmFun (m : ℕ) (n : ℤ) (p : OmegaDomain) : ℂ :=
  p.fst.elim
    (p.snd.elim (pfmChart11 m n (0, 0)) fun w ↦ pfmChart10 m n (0, w))
    (fun z ↦ p.snd.elim (pfmChart01 m n (z, 0)) fun w ↦ pfmChart00 m n (z, w))

theorem pfmFun_def (m : ℕ) (n : ℤ) (p : OmegaDomain) :
    pfmFun m n p =
      p.fst.elim
        (p.snd.elim (pfmChart11 m n (0, 0)) fun w ↦ pfmChart10 m n (0, w))
        (fun z ↦ p.snd.elim (pfmChart01 m n (z, 0)) fun w ↦ pfmChart00 m n (z, w)) := by
  rw [pfmFun]

private lemma onePoint_elim_infty {α : Type*} (a : α) (f : ℂ → α) :
    (∞ : OnePoint ℂ).elim a f = a := rfl

private lemma onePoint_elim_coe {α : Type*} (a : α) (f : ℂ → α) (z : ℂ) :
    (z : OnePoint ℂ).elim a f = f z := rfl

@[simp] theorem pfmFun_coeProd (m : ℕ) (n : ℤ) (z w : ℂ) (hzw : z * w ≠ 1) :
    pfmFun m n (coeProdOmega z w hzw) = pfmChart00 m n (z, w) := by
  rw [pfmFun_def, fst_coeProdOmega, snd_coeProdOmega, onePoint_elim_coe, onePoint_elim_coe]

/-- Symmetry of $P_n^{-m}$ under coordinate swap $\mathcal{S}(z, w) = (w, z)$:
$P_n^{-m}(w, z) = P_{-n}^{-m}(z, w)$ on all of $\Omega$. -/
theorem pfmFun_omegaSwap (m : ℕ) (n : ℤ) (p : OmegaDomain) :
    pfmFun m n (omegaSwap p) = pfmFun m (-n) p := by
  rw [pfmFun_def, pfmFun_def, fst_omegaSwap, snd_omegaSwap]
  generalize p.fst = a; generalize p.snd = b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · simp only [onePoint_elim_infty, pfmChart11_def]; rw [pfmChart00_swap]
  · simp [pfmChart10_def]
  · simp [pfmChart10_def]
  · exact pfmChart00_swap m n _ _

/-- Chart `(0, 0)` pullback of `pfmFun m n` on `affineOmegaSet`. -/
theorem pfmFun_chart00 (m : ℕ) (n : ℤ) {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    pfmFun m n (chart00Fun p) = pfmChart00 m n p := by
  rw [chart00Fun_apply hp, pfmFun_coeProd]

/-- Chart `(0, 1)` pullback of `pfmFun m n` on `coeInvOmegaSet`. -/
theorem pfmFun_chart01 (m : ℕ) (n : ℤ) {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    pfmFun m n (chart01Fun p) = pfmChart01 m n p := by
  rcases p with ⟨z, v⟩
  have hzv : z ≠ v := mem_coeInvOmegaSet_iff.mp hp
  rw [chart01Fun_apply hp, pfmFun_def, fst_coeInvProdOmega, snd_coeInvProdOmega]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [OnePoint.invChart_symm_of_ne_zero hv]
    exact pfmChart00_inv_right m n hv hzv

/-- Chart `(1, 0)` pullback of `pfmFun m n` on `coeInvOmegaSet`. -/
theorem pfmFun_chart10 (m : ℕ) (n : ℤ) {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    pfmFun m n (chart10Fun p) = pfmChart10 m n p := by
  rcases p with ⟨u, w⟩
  have huw : u ≠ w := mem_coeInvOmegaSet_iff.mp hp
  have hswap : chart10Fun (u, w) = omegaSwap (chart01Fun (w, u)) := by
    rw [chart10Fun_apply hp, chart01Fun_apply (mem_coeInvOmegaSet_iff.mpr huw.symm)]; ext1; simp
  rw [hswap, pfmFun_omegaSwap, pfmFun_chart01 m (-n) (mem_coeInvOmegaSet_iff.mpr huw.symm),
    pfmChart10_def]

/-- Chart `(1, 1)` pullback of `pfmFun m n` on `affineOmegaSet`. -/
theorem pfmFun_chart11 (m : ℕ) (n : ℤ) {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    pfmFun m n (chart11Fun p) = pfmChart11 m n p := by
  rcases p with ⟨u, v⟩
  have huv : u * v ≠ 1 := mem_affineOmegaSet_iff.mp hp
  rw [chart11Fun_apply hp, pfmFun_def]
  change (OnePoint.invChart.symm u).elim
    ((OnePoint.invChart.symm v).elim (pfmChart11 m n (0, 0)) fun w ↦ pfmChart10 m n (0, w))
    (fun z ↦ (OnePoint.invChart.symm v).elim (pfmChart01 m n (z, 0))
      fun w ↦ pfmChart00 m n (z, w)) = pfmChart11 m n (u, v)
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst hu; subst hv; simp
  · subst hu
    rw [OnePoint.invChart_symm_zero, OnePoint.invChart_symm_of_ne_zero hv, onePoint_elim_infty,
      onePoint_elim_coe, pfmChart10_def, pfmChart01_zero_right_eq_chart11 hv m (-n),
      pfmChart11_def, pfmChart11_def, pfmChart00_swap, neg_neg]
  · subst hv
    rw [OnePoint.invChart_symm_of_ne_zero hu, OnePoint.invChart_symm_zero]
    exact pfmChart01_zero_right_eq_chart11 hu m n
  · rw [OnePoint.invChart_symm_of_ne_zero hu, OnePoint.invChart_symm_of_ne_zero hv]
    exact pfmChart00_inv_inv m n hu hv huv

private lemma differentiableOn_pfmChart00 (m : ℕ) (n : ℤ) :
    DifferentiableOn ℂ (pfmChart00 m n) affineOmegaSet := by
  rw [show pfmChart00 m n = fun p ↦ pfmChart00 m n p from rfl]; simp only [pfmChart00_def]
  by_cases hle : n.natAbs ≤ m
  · simp only [hle, ↓reduceIte, div_eq_mul_inv]
    refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun k _ ↦ ?_) _
    refine DifferentiableOn.const_mul (DifferentiableOn.mul ?_ (DifferentiableOn.inv ?_ ?_)) _
    · by_cases hn : 0 ≤ n <;> simp only [hn, ↓reduceIte] <;> fun_prop
    · fun_prop
    · intro p hp; exact pow_ne_zero m (sub_ne_zero.mpr (mem_affineOmegaSet_iff.mp hp).symm)
  · simp only [hle, ↓reduceIte]; exact differentiableOn_const (0 : ℂ)

private lemma differentiableOn_pfmChart01 (m : ℕ) (n : ℤ) :
    DifferentiableOn ℂ (pfmChart01 m n) coeInvOmegaSet := by
  rw [show pfmChart01 m n = fun p ↦ pfmChart01 m n p from rfl]; simp only [pfmChart01_def]
  by_cases hle : n.natAbs ≤ m
  · simp only [hle, ↓reduceIte, div_eq_mul_inv]
    refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun k _ ↦ ?_) _
    refine DifferentiableOn.const_mul (DifferentiableOn.mul ?_ (DifferentiableOn.inv ?_ ?_)) _
    · by_cases hn : 0 ≤ n <;> simp only [hn, ↓reduceIte] <;> fun_prop
    · fun_prop
    · intro p hp; exact pow_ne_zero m (sub_ne_zero.mpr (mem_coeInvOmegaSet_iff.mp hp).symm)
  · simp only [hle, ↓reduceIte]; exact differentiableOn_const (0 : ℂ)

/-- Every Poisson Fourier mode `pfmFun m n` is holomorphic on `OmegaDomain`. -/
theorem isHolomorphicOmega_pfmFun (m : ℕ) (n : ℤ) : IsHolomorphicOmega (pfmFun m n) := by
  rw [isHolomorphicOmega_iff_charts]
  refine ⟨(differentiableOn_pfmChart00 m n).congr fun p hp ↦ pfmFun_chart00 m n hp, ?_,
    (differentiableOn_pfmChart01 m n).congr fun p hp ↦ pfmFun_chart01 m n hp, ?_⟩
  · have hd : DifferentiableOn ℂ (pfmChart11 m n) affineOmegaSet := by
      rw [show pfmChart11 m n = fun p ↦ (-1 : ℂ) ^ m * pfmChart00 m n (p.2, p.1) from
        funext (pfmChart11_def m n)]
      exact DifferentiableOn.const_mul ((differentiableOn_pfmChart00 m n).comp
        (differentiable_snd.prodMk differentiable_fst).differentiableOn fun p hp ↦
          mem_affineOmegaSet_iff.mpr (by rw [mul_comm]; exact mem_affineOmegaSet_iff.mp hp)) _
    exact hd.congr fun p hp ↦ pfmFun_chart11 m n hp
  · have hd : DifferentiableOn ℂ (pfmChart10 m n) coeInvOmegaSet := by
      rw [show pfmChart10 m n = fun p ↦ pfmChart01 m (-n) (p.2, p.1) from
        funext (pfmChart10_def m n)]
      exact (differentiableOn_pfmChart01 m (-n)).comp
        (differentiable_snd.prodMk differentiable_fst).differentiableOn
        fun p hp ↦ mem_coeInvOmegaSet_iff.mpr (mem_coeInvOmegaSet_iff.mp hp).symm
    exact hd.congr fun p hp ↦ pfmFun_chart10 m n hp

/-- Bundled Poisson Fourier mode $P_n^{-m} \in \mathcal{H}(\Omega)$. -/
def pfmOmega (m : ℕ) (n : ℤ) : holomorphicFunctionsOmega :=
  mkHolomorphicOmega (isHolomorphicOmega_pfmFun m n)

theorem pfmOmega_def (m : ℕ) (n : ℤ) :
    pfmOmega m n = mkHolomorphicOmega (isHolomorphicOmega_pfmFun m n) := by rw [pfmOmega]

@[simp] theorem coe_pfmOmega_apply (m : ℕ) (n : ℤ) (p : OmegaDomain) :
    ((pfmOmega m n : C(OmegaDomain, ℂ)) p) = pfmFun m n p := by
  rw [pfmOmega_def, coe_mkHolomorphicOmega]

@[simp] theorem pfmFun_eq_zero_of_lt {m : ℕ} {n : ℤ} (h : m < n.natAbs) (p : OmegaDomain) :
    pfmFun m n p = 0 := by
  have hzero : pfmOmega m n = 0 := eq_zero_of_eqOn_affine (pfmOmega m n) fun z w hzw ↦ by
    rw [coe_pfmOmega_apply, pfmFun_coeProd, pfmChart00_eq_zero_of_lt h]
  simpa [coe_pfmOmega_apply] using congrArg (fun F : holomorphicFunctionsOmega ↦
    (F : C(OmegaDomain, ℂ)) p) hzero

@[simp] theorem pfmOmega_eq_zero_of_lt {m : ℕ} {n : ℤ} (h : m < n.natAbs) :
    pfmOmega m n = 0 := by ext1; ext1 p; simp [pfmFun_eq_zero_of_lt h]

/-- Hypergeometric formula for `pfmFun m n` on `affineOmegaSet`. -/
theorem pfmFun_coeProd_eq_hypergeometric (m : ℕ) (n : ℤ) {z w : ℂ} (hzw : z * w ≠ 1) :
    pfmFun m n (coeProdOmega z w hzw) =
      (-1 : ℂ) ^ n * (m.choose n.natAbs : ℂ) * (1 - z * w) ^ (-(m : ℤ)) *
        ordinaryHypergeometric (-(m : ℂ)) ((n.natAbs : ℂ) - (m : ℂ)) ((n.natAbs : ℂ) + 1)
          (z * w) *
        (if 0 ≤ n then w ^ n.natAbs else z ^ n.natAbs) := by
  rw [pfmFun_coeProd]; exact pfmChart00_eq_hypergeometric m n hzw

/-- Hypergeometric formula for `pfmOmega m n` on `affineOmegaSet`. -/
theorem pfmOmega_coeProd_eq_hypergeometric (m : ℕ) (n : ℤ) {z w : ℂ} (hzw : z * w ≠ 1) :
    ((pfmOmega m n : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) =
      (-1 : ℂ) ^ n * (m.choose n.natAbs : ℂ) * (1 - z * w) ^ (-(m : ℤ)) *
        ordinaryHypergeometric (-(m : ℂ)) ((n.natAbs : ℂ) - (m : ℂ)) ((n.natAbs : ℂ) + 1)
          (z * w) *
        (if 0 ≤ n then w ^ n.natAbs else z ^ n.natAbs) := by
  rw [coe_pfmOmega_apply]; exact pfmFun_coeProd_eq_hypergeometric m n hzw

/-- Explicit rational sum for `pfmOmega m (d : ℤ)` (`d ≤ m`) on `affineOmegaSet`. -/
theorem pfmOmega_coeProd_nonneg {m d : ℕ} (hd : d ≤ m) {z w : ℂ} (hzw : z * w ≠ 1) :
    ((pfmOmega m (d : ℤ) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) =
      (-1 : ℂ) ^ d * ∑ k ∈ range (m - d + 1),
        (m.choose (k + d) : ℂ) * (m.choose k : ℂ) * (z ^ k * w ^ (k + d) / (1 - z * w) ^ m) := by
  rw [coe_pfmOmega_apply, pfmFun_coeProd, pfmChart00_of_nonneg m d hd]

/-- Explicit rational sum for `pfmOmega m (-(d : ℤ))` (`d ≤ m`) on `affineOmegaSet`. -/
theorem pfmOmega_coeProd_nonpos {m d : ℕ} (hd : d ≤ m) {z w : ℂ} (hzw : z * w ≠ 1) :
    ((pfmOmega m (-(d : ℤ)) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) =
      (-1 : ℂ) ^ d * ∑ k ∈ range (m - d + 1),
        (m.choose (k + d) : ℂ) * (m.choose k : ℂ) * (z ^ (k + d) * w ^ k / (1 - z * w) ^ m) := by
  rw [coe_pfmOmega_apply, pfmFun_coeProd, pfmChart00_of_nonpos m d hd]

@[simp] theorem pfmOmega_zero_zero : pfmOmega 0 0 = 1 := by
  ext1; ext1 p
  have h : pfmOmega 0 0 - 1 = 0 := eq_zero_of_eqOn_affine (pfmOmega 0 0 - 1) fun z w _ ↦ by
    simp [pfmChart00_def]
  simpa [sub_eq_zero] using congrArg (fun F : holomorphicFunctionsOmega ↦
    (F : C(OmegaDomain, ℂ)) p) h

/-! ### 3. Generalized Poisson-kernel Fourier integral representation on $\mathbb{D}^2$ -/

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b :=
  (IntervalIntegrable.sum s hf).congr fun _ _ ↦ by simp

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have h1 := hf i₀ (mem_insert_self i₀ s)
    have h2 := intervalIntegrable_finset_sum s f fun i hi ↦ hf i (mem_insert_of_mem hi)
    simp_rw [sum_insert hi₀]
    rw [intervalIntegral.integral_add h1 h2, ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma integral_exp_I_int_mul_zero_two_pi (N : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) =
      if N = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hN]
    have hc : Complex.I * (N : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hN)
    let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) / (Complex.I * (N : ℂ))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (N : ℂ) * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (N : ℂ) * (t : ℂ))
          (Complex.I * (N : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (N : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hc] using (hlin.cexp).div_const (Complex.I * (N : ℂ))
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (Complex.I * (N : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show Complex.I * (N : ℂ) * (2 * (Real.pi : ℂ)) =
        (N : ℂ) * (2 * ↑Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [F]; push_cast
    rw [hper, mul_zero, Complex.exp_zero, sub_self]

/-- Generalized Poisson-kernel Fourier integral representation of $P_n^{-m}(z, w)$ for
`z, w ∈ 𝔻` (`‖z‖ < 1`, `‖w‖ < 1`). -/
theorem pfmFun_coeProd_eq_fourierIntegral {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (m : ℕ) (n : ℤ) :
    pfmFun m n (coeProdOmega z w
      (mem_omegaSet_coe_coe_iff.mp (mem_omegaSet_of_norm_lt_one hz hw))) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (((1 - z * w) / ((1 - z * Complex.exp (-Complex.I * (t : ℂ))) *
          (1 - w * Complex.exp (Complex.I * (t : ℂ))))) ^ (-(m : ℤ))) *
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) := by
  rw [pfmFun_coeProd]
  have hbinom : ∀ (u θ : ℂ), (1 - u * Complex.exp θ) ^ m =
      ∑ j ∈ range (m + 1), (m.choose j : ℂ) * (-u) ^ j * Complex.exp ((j : ℂ) * θ) := fun u θ ↦ by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_mul_eq_neg_mul, mul_pow, ← Complex.exp_nat_mul]; ring
  have hcongr : ∀ t : ℝ,
      (((1 - z * w) / ((1 - z * Complex.exp (-Complex.I * (t : ℂ))) *
        (1 - w * Complex.exp (Complex.I * (t : ℂ))))) ^ (-(m : ℤ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
      (1 - z * w)⁻¹ ^ m * ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
        (m.choose j : ℂ) * (m.choose k : ℂ) * (-z) ^ j * (-w) ^ k *
          Complex.exp (Complex.I * (((k : ℤ) - (j : ℤ) - n : ℤ) : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [zpow_neg, zpow_natCast, div_pow, inv_div, mul_pow, div_eq_mul_inv, ← inv_pow,
      mul_comm _ ((1 - z * w)⁻¹ ^ m), mul_assoc, hbinom z (-Complex.I * (t : ℂ)),
      hbinom w (Complex.I * (t : ℂ)), sum_mul_sum, sum_mul]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_; rw [sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp ((j : ℂ) * (-Complex.I * (t : ℂ))) *
        Complex.exp ((k : ℂ) * (Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (((k : ℤ) - (j : ℤ) - n : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc (m.choose j : ℂ) * (-z) ^ j * Complex.exp ((j : ℂ) * (-Complex.I * (t : ℂ))) *
          ((m.choose k : ℂ) * (-w) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (t : ℂ)))) *
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
        = (m.choose j : ℂ) * (m.choose k : ℂ) * (-z) ^ j * (-w) ^ k *
            (Complex.exp ((j : ℂ) * (-Complex.I * (t : ℂ))) *
              Complex.exp ((k : ℂ) * (Complex.I * (t : ℂ))) *
              Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) := by ring
      _ = _ := by rw [hexp]
  have hint_term : ∀ (c a : ℂ),
      IntervalIntegrable (fun t : ℝ ↦ c * Complex.exp (a * (t : ℂ))) volume 0 (2 * Real.pi) :=
    fun c a ↦ (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum _ _ fun j _ ↦
      intervalIntegrable_finset_sum _ _ fun k _ ↦ hint_term _ _]
  have hinter : ∀ j ∈ range (m + 1),
      (∫ t in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ range (m + 1),
        (m.choose j : ℂ) * (m.choose k : ℂ) * (-z) ^ j * (-w) ^ k *
          Complex.exp (Complex.I * (((k : ℤ) - (j : ℤ) - n : ℤ) : ℂ) * (t : ℂ))) =
      ∑ k ∈ range (m + 1), (m.choose j : ℂ) * (m.choose k : ℂ) * (-z) ^ j * (-w) ^ k *
        (if (k : ℤ) - (j : ℤ) - n = 0 then (2 * Real.pi : ℂ) else 0) := fun j _ ↦ by
    rw [intervalIntegral_finset_sum _ _ fun k _ ↦ hint_term _ _]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul_zero_two_pi]
  rw [sum_congr rfl hinter]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  by_cases hd : n.natAbs ≤ m
  · let d := n.natAbs
    rw [pfmChart00_def]; simp only [hd, ↓reduceIte]
    have hdouble_nonneg : ∀ (u v : ℂ),
        (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
          (m.choose j : ℂ) * (m.choose k : ℂ) * (-u) ^ j * (-v) ^ k *
            (if (k : ℤ) - (j : ℤ) - (d : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
        (2 * (Real.pi : ℂ)) * ((-1 : ℂ) ^ d * ∑ j ∈ range (m - d + 1),
          (m.choose (j + d) : ℂ) * (m.choose j : ℂ) * (u ^ j * v ^ (j + d))) := fun u v ↦ by
      rw [← sum_subset (range_mono (Nat.succ_le_succ (Nat.sub_le m d)))]
      · rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m - d := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [sum_eq_single (j + d)]
        · simp only [show ((j + d : ℕ) : ℤ) - (j : ℤ) - (d : ℤ) = 0 by omega, ↓reduceIte]
          have hsq : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          rw [neg_pow u j, neg_pow v (j + d), pow_add (-1 : ℂ) j d]
          linear_combination (2 * (Real.pi : ℂ)) * (-1 : ℂ) ^ d *
            (m.choose (j + d) : ℂ) * (m.choose j : ℂ) * u ^ j * v ^ (j + d) * hsq
        · intro k _ hkne; simp [show (k : ℤ) - (j : ℤ) - (d : ℤ) ≠ 0 by omega]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · intro j _ hjnot
        have hgt : m - d < j := by
          by_contra hle; exact hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
        refine sum_eq_zero fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [show (k : ℤ) - (j : ℤ) - (d : ℤ) ≠ 0 by omega]
    by_cases hn : 0 ≤ n
    · rw [show n = (d : ℤ) from (Int.natAbs_of_nonneg hn).symm, hdouble_nonneg z w]
      simp only [Int.natCast_nonneg, Int.natAbs_natCast, ↓reduceIte, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_ofNat, inv_pow, div_eq_mul_inv]
      rw [show (2 * (Real.pi : ℂ))⁻¹ *
          (((1 - z * w) ^ m)⁻¹ * ((2 * (Real.pi : ℂ)) *
            ((-1 : ℂ) ^ d * ∑ j ∈ range (m - d + 1),
              (m.choose (j + d) : ℂ) * (m.choose j : ℂ) * (z ^ j * w ^ (j + d))))) =
        ((2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))) *
          ((-1 : ℂ) ^ d * (((1 - z * w) ^ m)⁻¹ * ∑ j ∈ range (m - d + 1),
            (m.choose (j + d) : ℂ) * (m.choose j : ℂ) * (z ^ j * w ^ (j + d)))) by ring,
        inv_mul_cancel₀ hpi, one_mul, mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    · have hnd : n = -(d : ℤ) := by omega
      have hswap_sum :
          (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
            (m.choose j : ℂ) * (m.choose k : ℂ) * (-z) ^ j * (-w) ^ k *
              (if (k : ℤ) - (j : ℤ) - n = 0 then (2 * Real.pi : ℂ) else 0)) =
          ∑ k ∈ range (m + 1), ∑ j ∈ range (m + 1),
            (m.choose k : ℂ) * (m.choose j : ℂ) * (-w) ^ k * (-z) ^ j *
              (if (j : ℤ) - (k : ℤ) - (d : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
        rw [sum_comm]; refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
        have hiff : ((k : ℤ) - (j : ℤ) - n = 0) ↔ ((j : ℤ) - (k : ℤ) - (d : ℤ) = 0) := by omega
        simp only [hiff]; ring
      rw [hswap_sum, hdouble_nonneg w z]
      simp only [hn, ↓reduceIte, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
        inv_pow, div_eq_mul_inv]
      rw [show (2 * (Real.pi : ℂ))⁻¹ *
          (((1 - z * w) ^ m)⁻¹ * ((2 * (Real.pi : ℂ)) *
            ((-1 : ℂ) ^ d * ∑ j ∈ range (m - d + 1),
              (m.choose (j + d) : ℂ) * (m.choose j : ℂ) * (w ^ j * z ^ (j + d))))) =
        ((2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))) *
          ((-1 : ℂ) ^ d * (((1 - z * w) ^ m)⁻¹ * ∑ j ∈ range (m - d + 1),
            (m.choose (j + d) : ℂ) * (m.choose j : ℂ) * (w ^ j * z ^ (j + d)))) by ring,
        inv_mul_cancel₀ hpi, one_mul, mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
  · rw [pfmChart00_eq_zero_of_lt (not_le.mp hd)]
    have hlt : m < n.natAbs := not_le.mp hd
    have hzero : (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
        (m.choose j : ℂ) * (m.choose k : ℂ) * (-z) ^ j * (-w) ^ k *
          (if (k : ℤ) - (j : ℤ) - n = 0 then (2 * Real.pi : ℂ) else 0)) = 0 := by
      refine sum_eq_zero fun j hj ↦ sum_eq_zero fun k hk ↦ ?_
      have hjm := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hkm := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simp [show (k : ℤ) - (j : ℤ) - n ≠ 0 by omega]
    rw [hzero]; simp

/-! ### 4. Inversion symmetry, origin evaluation, rotated-diagonal conjugation, and scaling -/

/-- Symmetry of $P_n^{-m}$ under the flip involution $\mathcal{F}(z, w) = (1/w, 1/z)$:
$P_n^{-m}(1/w, 1/z) = (-1)^m P_n^{-m}(z, w)$ on all of $\Omega$. -/
theorem pfmFun_omegaFlip (m : ℕ) (n : ℤ) (p : OmegaDomain) :
    pfmFun m n (omegaFlip p) = (-1 : ℂ) ^ m * pfmFun m n p := by
  let G : holomorphicFunctionsOmega :=
    mkHolomorphicOmega ((isHolomorphicOmega_pfmFun m n).comp_omegaFlip) -
      ((-1 : ℂ) ^ m) • pfmOmega m n
  have hG : G = 0 := eq_zero_of_eqOn_affine G fun z w hzw ↦ by
    have hwz : (w, z) ∈ affineOmegaSet := by rw [mem_affineOmegaSet_iff, mul_comm]; exact hzw
    have hflip : omegaFlip (coeProdOmega z w hzw) = chart11Fun (w, z) := by
      rw [chart11Fun_apply hwz]
      exact OmegaDomain.ext (Prod.ext (invOnePoint_coe_eq_invChart_symm w)
        (invOnePoint_coe_eq_invChart_symm z))
    simp only [G, Subalgebra.coe_sub, Subalgebra.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, coe_mkHolomorphicOmega, Function.comp_apply, coe_pfmOmega_apply,
      smul_eq_mul, hflip, pfmFun_chart11 m n hwz, pfmChart11_def, pfmFun_coeProd, sub_self]
  simpa [G, sub_eq_zero] using congrArg (fun F : holomorphicFunctionsOmega ↦
    (F : C(OmegaDomain, ℂ)) p) hG

/-- Value of $P_n^{-m}$ at the origin `(0, 0) ∈ Ω`. -/
theorem pfmFun_zero_zero (m : ℕ) (n : ℤ) :
    pfmFun m n (coeProdOmega 0 0 (by simp)) = if n = 0 then 1 else 0 := by
  rw [pfmFun_coeProd_eq_hypergeometric m n (by simp)]
  by_cases hn : n = 0
  · subst hn; simp [ordinaryHypergeometric_zero]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn]
    have hd : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    split_ifs <;> simp [zero_pow hd]

private lemma pfmFun_ellHatC_neg_nat (m d : ℕ) (z : OnePoint ℂ) :
    pfmFun m (-(d : ℤ)) (ellHatC z) = (-1 : ℂ) ^ d * conj (pfmFun m (d : ℤ) (ellHatC z)) := by
  by_cases hd : d ≤ m
  · induction z using OnePoint.rec with
    | infty =>
      have hinf : ellHatC (∞ : OnePoint ℂ) = chart11Fun (0, 0) := by
        rw [chart11Fun_apply (by simp)]; exact OmegaDomain.ext (by simp)
      have hc00 : ∀ k : ℤ, pfmChart00 m k (0, 0) = if k = 0 then 1 else 0 := fun k ↦ by
        rw [← pfmFun_coeProd m k 0 0 (by simp), pfmFun_zero_zero]
      rw [hinf, pfmFun_chart11 m (-(d : ℤ)) (by simp), pfmFun_chart11 m (d : ℤ) (by simp),
        pfmChart11_def, pfmChart11_def, hc00 (-(d : ℤ)), hc00 (d : ℤ)]
      rcases eq_or_ne d 0 with rfl | hd0 <;> simp [*]
    | coe u =>
      have hu_mem : u * (-conj u) ≠ 1 := by
        have hm := (ellHatC (u : OnePoint ℂ)).mem_omegaSet
        rw [val_ellHatC, negConjOnePoint_coe] at hm
        exact mem_omegaSet_coe_coe_iff.mp hm
      have hpt : ellHatC (u : OnePoint ℂ) = coeProdOmega u (-conj u) hu_mem :=
        OmegaDomain.ext (by simp)
      rw [hpt, pfmFun_coeProd, pfmFun_coeProd, pfmChart00_of_nonpos m d hd,
        pfmChart00_of_nonneg m d hd, map_mul, map_pow, map_neg, map_one, map_sum]
      have hden_real : conj ((1 - u * (-conj u)) ^ m) = (1 - u * (-conj u)) ^ m := by
        rw [map_pow]; congr 1; simp [mul_comm]
      have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
        rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
      have hsum :
          (∑ k ∈ range (m - d + 1),
            (conj : ℂ →+* ℂ)
              ((m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
                (u ^ k * (-conj u) ^ (k + d) / (1 - u * (-conj u)) ^ m))) =
          (-1 : ℂ) ^ d * ∑ k ∈ range (m - d + 1),
            (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
              (u ^ (k + d) * (-conj u) ^ k / (1 - u * (-conj u)) ^ m) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, map_mul, map_natCast, map_natCast, map_div₀, hden_real, map_mul, map_pow,
          map_pow, map_neg, Complex.conj_conj,
          show (conj u) ^ k * (-u) ^ (k + d) = (-1 : ℂ) ^ d * (u ^ (k + d) * (-conj u) ^ k) by
            rw [neg_pow u (k + d), neg_pow (conj u) k, pow_add (-1 : ℂ) k d, pow_add u k d]; ring]
        ring
      rw [hsum]
      linear_combination
        (∑ k ∈ range (m - d + 1),
          (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
            (u ^ (k + d) * (-conj u) ^ k / (1 - u * (-conj u)) ^ m)) * (-1 : ℂ) ^ d * (-hsq)
  · have hlt : m < d := not_le.mp hd
    rw [pfmFun_eq_zero_of_lt (by simpa using hlt), pfmFun_eq_zero_of_lt (by simpa using hlt)]
    simp

/-- Conjugation symmetry of $P_n^{-m}$ along the rotated diagonal $\ell_{\widehat{\mathbb{C}}}$:
$P_{-n}^{-m}(z, -\bar{z}) = (-1)^n \overline{P_n^{-m}(z, -\bar{z})}$. -/
theorem pfmFun_ellHatC_neg (m : ℕ) (n : ℤ) (z : OnePoint ℂ) :
    pfmFun m (-n) (ellHatC z) = (-1 : ℂ) ^ n * conj (pfmFun m n (ellHatC z)) := by
  rw [neg_one_zpow_eq_pow_natAbs]
  rcases Int.eq_nat_or_neg n with ⟨d, rfl | rfl⟩
  · simpa using pfmFun_ellHatC_neg_nat m d z
  · rw [neg_neg, Int.natAbs_neg, Int.natAbs_natCast, pfmFun_ellHatC_neg_nat m d z,
      map_mul, map_pow, map_neg, map_one, Complex.conj_conj, ← mul_assoc]
    have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    rw [hsq, one_mul]

private def scaleOnePointGL (c : ℂˣ) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![(c : ℂ), 0], ![0, 1]]) (by simp [c.ne_zero])

/-- Scaling `z ↦ c * z` on `OnePoint ℂ` (fixing `0` and `∞`) for `c : ℂˣ`. -/
def scaleOnePoint (c : ℂˣ) (x : OnePoint ℂ) : OnePoint ℂ := OnePoint.map ((c : ℂ) * ·) x

theorem scaleOnePoint_def (c : ℂˣ) (x : OnePoint ℂ) :
    scaleOnePoint c x = OnePoint.map ((c : ℂ) * ·) x := by rw [scaleOnePoint]

@[simp] theorem scaleOnePoint_infty (c : ℂˣ) :
    scaleOnePoint c (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by rw [scaleOnePoint_def]; rfl

@[simp] theorem scaleOnePoint_coe (c : ℂˣ) (z : ℂ) :
    scaleOnePoint c (z : OnePoint ℂ) = (((c : ℂ) * z : ℂ) : OnePoint ℂ) := by
  rw [scaleOnePoint_def]; rfl

@[simp] theorem scaleOnePoint_mul (c₁ c₂ : ℂˣ) (x : OnePoint ℂ) :
    scaleOnePoint c₁ (scaleOnePoint c₂ x) = scaleOnePoint (c₁ * c₂) x := by
  induction x using OnePoint.rec <;> simp [Units.val_mul, mul_assoc]

@[simp] theorem scaleOnePoint_one (x : OnePoint ℂ) : scaleOnePoint 1 x = x := by
  induction x using OnePoint.rec <;> simp

private lemma scaleOnePoint_eq_smul (c : ℂˣ) (x : OnePoint ℂ) :
    scaleOnePoint c x = scaleOnePointGL c • x := by
  induction x using OnePoint.rec <;> simp [scaleOnePointGL, smul_infty_eq_ite, smul_some_eq_ite]

/-- `scaleOnePoint c` is complex-analytic (`ω`) on `OnePoint ℂ`. -/
theorem contMDiff_scaleOnePoint (c : ℂˣ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (scaleOnePoint c) := by
  rw [show scaleOnePoint c = (scaleOnePointGL c • ·) from funext (scaleOnePoint_eq_smul c)]
  exact contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) (scaleOnePointGL c)

private lemma scaleOnePoint_mem_omegaSet (γ : ℂˣ) {p : OnePoint ℂ × OnePoint ℂ}
    (hp : p ∈ omegaSet) : (scaleOnePoint γ p.1, scaleOnePoint γ⁻¹ p.2) ∈ omegaSet := by
  rcases p with ⟨a, b⟩
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · simp
  · rename_i w; simp [Units.ne_zero, mem_omegaSet_infty_coe_iff.mp hp]
  · rename_i z; simp [Units.ne_zero, mem_omegaSet_coe_infty_iff.mp hp]
  · rename_i z w
    have hzw : z * w ≠ 1 := mem_omegaSet_coe_coe_iff.mp hp
    simp only [scaleOnePoint_coe, mem_omegaSet_coe_coe_iff]
    rwa [show ((γ : ℂ) * z) * (((γ⁻¹ : ℂˣ) : ℂ) * w) = z * w by
      calc ((γ : ℂ) * z) * (((γ⁻¹ : ℂˣ) : ℂ) * w)
          = ((γ : ℂ) * ((γ⁻¹ : ℂˣ) : ℂ)) * (z * w) := by ring
        _ = z * w := by rw [Units.mul_inv, one_mul]]

/-- Biholomorphic scaling automorphism $\varrho_\gamma(z, w) = (\gamma z, \gamma^{-1} w)$ on
`OmegaDomain` for `γ : ℂˣ`. -/
def omegaScale (γ : ℂˣ) : OmegaDomain ≃ₘ^ω⟮𝓘(ℂ).prod 𝓘(ℂ), 𝓘(ℂ).prod 𝓘(ℂ)⟯ OmegaDomain where
  toFun p := OmegaDomain.mk (scaleOnePoint γ p.fst, scaleOnePoint γ⁻¹ p.snd)
    (scaleOnePoint_mem_omegaSet γ p.mem_omegaSet)
  invFun p := OmegaDomain.mk (scaleOnePoint γ⁻¹ p.fst, scaleOnePoint γ p.snd)
    (by have h := scaleOnePoint_mem_omegaSet γ⁻¹ p.mem_omegaSet; rwa [inv_inv] at h)
  left_inv p := OmegaDomain.ext (Prod.ext
    (show scaleOnePoint γ⁻¹ (scaleOnePoint γ p.fst) = p.fst by simp)
    (show scaleOnePoint γ (scaleOnePoint γ⁻¹ p.snd) = p.snd by simp))
  right_inv p := OmegaDomain.ext (Prod.ext
    (show scaleOnePoint γ (scaleOnePoint γ⁻¹ p.fst) = p.fst by simp)
    (show scaleOnePoint γ⁻¹ (scaleOnePoint γ p.snd) = p.snd by simp))
  contMDiff_toFun := OmegaDomain.contMDiff_val_comp_iff.mp
    (((contMDiff_scaleOnePoint γ).comp OmegaDomain.contMDiff_fst).prodMk
      ((contMDiff_scaleOnePoint γ⁻¹).comp OmegaDomain.contMDiff_snd))
  contMDiff_invFun := OmegaDomain.contMDiff_val_comp_iff.mp
    (((contMDiff_scaleOnePoint γ⁻¹).comp OmegaDomain.contMDiff_fst).prodMk
      ((contMDiff_scaleOnePoint γ).comp OmegaDomain.contMDiff_snd))

@[simp] theorem omegaScale_apply (γ : ℂˣ) (p : OmegaDomain) :
    (omegaScale γ p : OnePoint ℂ × OnePoint ℂ) =
      (scaleOnePoint γ p.fst, scaleOnePoint γ⁻¹ p.snd) := by rw [omegaScale]; rfl

@[simp] theorem fst_omegaScale (γ : ℂˣ) (p : OmegaDomain) :
    (omegaScale γ p).fst = scaleOnePoint γ p.fst := by rw [omegaScale]; rfl

@[simp] theorem snd_omegaScale (γ : ℂˣ) (p : OmegaDomain) :
    (omegaScale γ p).snd = scaleOnePoint γ⁻¹ p.snd := by rw [omegaScale]; rfl

@[simp] theorem omegaScale_symm_eq (γ : ℂˣ) : (omegaScale γ).symm = omegaScale γ⁻¹ := by
  ext1 p; ext1
  change (scaleOnePoint γ⁻¹ p.fst, scaleOnePoint γ p.snd) = (omegaScale γ⁻¹ p : OnePoint ℂ × _)
  rw [omegaScale_apply, inv_inv]

/-- Global $(-n)$-homogeneity of $P_n^{-m}$ under `omegaScale`:
$P_n^{-m}(\gamma z, \gamma^{-1} w) = \gamma^{-n} P_n^{-m}(z, w)$ for all $\gamma \in \mathbb{C}^*$
and $(z, w) \in \Omega$. -/
theorem pfmFun_omegaScale (m : ℕ) (n : ℤ) (γ : ℂˣ) (p : OmegaDomain) :
    pfmFun m n (omegaScale γ p) = (γ : ℂ) ^ (-n) * pfmFun m n p := by
  have hhol : IsHolomorphicOmega (pfmFun m n ∘ omegaScale γ) := by
    rw [isHolomorphicOmega_def]
    have hm : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) (pfmFun m n) :=
      (isHolomorphicOmega_def _).mp (isHolomorphicOmega_pfmFun m n)
    exact fun q ↦ (hm (omegaScale γ q)).comp q
      ((omegaScale γ).contMDiff.mdifferentiable (by simp) q)
  let G : holomorphicFunctionsOmega :=
    mkHolomorphicOmega hhol - ((γ : ℂ) ^ (-n)) • pfmOmega m n
  have hG : G = 0 := eq_zero_of_eqOn_affine G fun z w hzw ↦ by
    have hprod : ((γ : ℂ) * z) * (((γ⁻¹ : ℂˣ) : ℂ) * w) = z * w := by
      calc ((γ : ℂ) * z) * (((γ⁻¹ : ℂˣ) : ℂ) * w)
          = ((γ : ℂ) * ((γ⁻¹ : ℂˣ) : ℂ)) * (z * w) := by ring
        _ = z * w := by rw [Units.mul_inv, one_mul]
    have hzw' : ((γ : ℂ) * z) * (((γ⁻¹ : ℂˣ) : ℂ) * w) ≠ 1 := by rwa [hprod]
    have hsc : omegaScale γ (coeProdOmega z w hzw) =
        coeProdOmega ((γ : ℂ) * z) (((γ⁻¹ : ℂˣ) : ℂ) * w) hzw' := OmegaDomain.ext (by simp)
    simp only [G, Subalgebra.coe_sub, Subalgebra.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, coe_mkHolomorphicOmega, Function.comp_apply, coe_pfmOmega_apply,
      smul_eq_mul, hsc, pfmFun_coeProd_eq_hypergeometric m n hzw',
      pfmFun_coeProd_eq_hypergeometric m n hzw, hprod]
    have hpow :
        (if 0 ≤ n then (((γ⁻¹ : ℂˣ) : ℂ) * w) ^ n.natAbs else ((γ : ℂ) * z) ^ n.natAbs) =
        (γ : ℂ) ^ (-n) * (if 0 ≤ n then w ^ n.natAbs else z ^ n.natAbs) := by
      rcases le_or_gt 0 n with hn | hn
      · have hnd : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hn).symm
        simp only [hn, ↓reduceIte, mul_pow, Units.val_inv_eq_inv_val]
        rw [hnd, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      · have hnd : -n = (n.natAbs : ℤ) := by omega
        have hn' : ¬ 0 ≤ n := not_le.mpr hn
        simp only [hn', ↓reduceIte, mul_pow, hnd, zpow_natCast]
    rw [hpow]; ring
  simpa [G, sub_eq_zero] using congrArg (fun F : holomorphicFunctionsOmega ↦
    (F : C(OmegaDomain, ℂ)) p) hG

/-- Unit-circle $(-n)$-homogeneity on $\mathbb{D} \times \mathbb{D}$: for `‖z‖ < 1`, `‖w‖ < 1`, and
`‖ξ‖ = 1`, $P_n^{-m}(\xi z, w / \xi) = \xi^{-n} P_n^{-m}(z, w)$. -/
theorem pfmFun_coeProd_scale_unitCircle (m : ℕ) (n : ℤ) {z w ξ : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hξ : ‖ξ‖ = 1) :
    pfmFun m n (coeProdOmega (ξ * z) (w / ξ)
      (mem_omegaSet_coe_coe_iff.mp (mem_omegaSet_of_norm_lt_one
        (by rw [norm_mul, hξ, one_mul]; exact hz)
        (by rw [norm_div, hξ, div_one]; exact hw)))) =
      ξ ^ (-n) * pfmFun m n (coeProdOmega z w
        (mem_omegaSet_coe_coe_iff.mp (mem_omegaSet_of_norm_lt_one hz hw))) := by
  let γ : ℂˣ := Units.mk0 ξ (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))
  have heq : coeProdOmega (ξ * z) (w / ξ)
      (mem_omegaSet_coe_coe_iff.mp (mem_omegaSet_of_norm_lt_one
        (by rw [norm_mul, hξ, one_mul]; exact hz)
        (by rw [norm_div, hξ, div_one]; exact hw))) =
      omegaScale γ (coeProdOmega z w
        (mem_omegaSet_coe_coe_iff.mp (mem_omegaSet_of_norm_lt_one hz hw))) :=
    OmegaDomain.ext (by simp [γ, div_eq_inv_mul])
  rw [heq]; exact pfmFun_omegaScale m n γ _

/-! ### 5. Jacobi polynomial representation of $P_n^{-m}$ -/

/-- Representation of the Poisson Fourier mode $P_n^{-m}(z, w)$ (`|n| ≤ m`, `z * w ≠ 1`) in terms
of the symmetric Jacobi polynomial $P_{m - |n|}^{(|n|, |n|)}$. -/
theorem pfmFun_coeProd_eq_jacobiPoly {m : ℕ} {n : ℤ} (hnm : n.natAbs ≤ m) {z w : ℂ}
    (hzw : z * w ≠ 1) :
    pfmFun m n (coeProdOmega z w hzw) =
      (-1 : ℂ) ^ m / (1 - z * w) ^ n.natAbs *
        (Polynomial.jacobiPoly ℂ (n.natAbs : ℂ) (n.natAbs : ℂ) (m - n.natAbs)).eval
          ((z * w + 1) / (z * w - 1)) *
        (if 0 ≤ n then w ^ n.natAbs else z ^ n.natAbs) := by
  let d := n.natAbs
  let r := m - d
  let t := z * w
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr hzw
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr hzw.symm
  rw [pfmFun_coeProd, pfmChart00_def]; simp only [hnm, ↓reduceIte]
  rw [Polynomial.jacobiPoly_def, eval_finsetSum]
  have hadd : (d : ℂ) + (r : ℂ) = (m : ℂ) := by rw [← Nat.cast_add, show d + r = m by omega]
  have hx_sub : (2 : ℂ)⁻¹ * ((t + 1) / (t - 1) - 1) = (-1 : ℂ) / (1 - t) := by
    field_simp [ht1, h1t]; ring
  have hx_add : (2 : ℂ)⁻¹ * ((t + 1) / (t - 1) + 1) = -t / (1 - t) := by
    field_simp [ht1, h1t]; ring
  have hsum :
      ∑ k ∈ range (r + 1),
        (C (Ring.choose ((d : ℂ) + (r : ℂ)) k * Ring.choose ((d : ℂ) + (r : ℂ)) (r - k)) *
          (C (2 : ℂ)⁻¹ * (X - 1)) ^ (r - k) * (C (2 : ℂ)⁻¹ * (X + 1)) ^ k).eval
          ((t + 1) / (t - 1)) =
      (-1 : ℂ) ^ r / (1 - t) ^ r * ∑ k ∈ range (r + 1),
        (m.choose (k + d) : ℂ) * (m.choose k : ℂ) * t ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [eval_mul, eval_pow, eval_C, eval_sub, eval_add, eval_X, eval_one, hx_sub, hx_add,
      hadd, Ring.choose_natCast]
    rw [show m.choose (r - k) = m.choose (k + d) by
        rw [show r - k = m - (k + d) by omega]; exact Nat.choose_symm (by omega),
      div_pow, div_pow, show -t = (-1 : ℂ) * t by ring, mul_pow]
    have hpow_neg : (-1 : ℂ) ^ (r - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    have hpow_den : (1 - t) ^ (r - k) * (1 - t) ^ k = (1 - t) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    have hden_r : (1 - t) ^ r ≠ 0 := pow_ne_zero r h1t
    have hden_rk : (1 - t) ^ (r - k) ≠ 0 := pow_ne_zero _ h1t
    have hden_k : (1 - t) ^ k ≠ 0 := pow_ne_zero _ h1t
    field_simp [hden_r, hden_rk, hden_k]; rw [← hpow_neg, ← hpow_den]; ring
  rw [show m - d = r from rfl, hsum]
  have hneg_mr : (-1 : ℂ) ^ m * (-1 : ℂ) ^ r = (-1 : ℂ) ^ d := by
    rw [show m = r + d by omega, pow_add]
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    linear_combination (-1 : ℂ) ^ d * hsq
  have hfront : (-1 : ℂ) ^ m / (1 - t) ^ d * ((-1 : ℂ) ^ r / (1 - t) ^ r) =
      (-1 : ℂ) ^ d / (1 - t) ^ m := by
    rw [div_mul_div_comm, hneg_mr, ← pow_add, show d + r = m by omega]
  calc (-1 : ℂ) ^ d * ∑ k ∈ range (r + 1),
        (m.choose (k + d) : ℂ) * (m.choose k : ℂ) *
          ((if 0 ≤ n then z ^ k * w ^ (k + d) else z ^ (k + d) * w ^ k) / (1 - t) ^ m)
      = ((-1 : ℂ) ^ d / (1 - t) ^ m) *
          (∑ k ∈ range (r + 1), (m.choose (k + d) : ℂ) * (m.choose k : ℂ) * t ^ k) *
          (if 0 ≤ n then w ^ d else z ^ d) := by
          rw [div_eq_mul_inv, mul_assoc, mul_sum, sum_mul, mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          simp only [t, mul_pow]; split_ifs <;> (rw [pow_add, div_eq_mul_inv]; ring)
    _ = (-1 : ℂ) ^ m / (1 - t) ^ d *
          ((-1 : ℂ) ^ r / (1 - t) ^ r *
            ∑ k ∈ range (r + 1), (m.choose (k + d) : ℂ) * (m.choose k : ℂ) * t ^ k) *
          (if 0 ≤ n then w ^ d else z ^ d) := by rw [← mul_assoc, hfront]

/-- Jacobi polynomial representation of `pfmOmega m n` (`|n| ≤ m`) on `affineOmegaSet`. -/
theorem pfmOmega_coeProd_eq_jacobiPoly {m : ℕ} {n : ℤ} (hnm : n.natAbs ≤ m) {z w : ℂ}
    (hzw : z * w ≠ 1) :
    ((pfmOmega m n : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) =
      (-1 : ℂ) ^ m / (1 - z * w) ^ n.natAbs *
        (Polynomial.jacobiPoly ℂ (n.natAbs : ℂ) (n.natAbs : ℂ) (m - n.natAbs)).eval
          ((z * w + 1) / (z * w - 1)) *
        (if 0 ≤ n then w ^ n.natAbs else z ^ n.natAbs) := by
  rw [coe_pfmOmega_apply]; exact pfmFun_coeProd_eq_jacobiPoly hnm hzw

/-! ### 6. Affine Laplace eigenfunction differential equation for $P_n^{-m}$ -/

private def pfmPoly (m d : ℕ) : ℂ[X] :=
  ∑ k ∈ range (m - d + 1), C ((m.choose (k + d) : ℂ) * (m.choose k : ℂ)) * X ^ k

private def ratStepPoly (r : ℕ) (Q : ℂ[X]) : ℂ[X] :=
  (1 - X) * Q.derivative + C (r : ℂ) * Q

private def ratEval (Q : ℂ[X]) (r : ℕ) (t : ℂ) : ℂ :=
  Q.eval t * ((1 - t) ^ r)⁻¹

private lemma hasDerivAt_ratEval (Q : ℂ[X]) (r : ℕ) {t : ℂ} (ht : 1 - t ≠ 0) :
    HasDerivAt (ratEval Q r) (ratEval (ratStepPoly r Q) (r + 1) t) t := by
  have h1t : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1 : ℂ) t :=
    ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_id t)).congr_deriv (zero_sub 1)
  have hpow : HasDerivAt (fun s : ℂ ↦ (1 - s) ^ r) ((r : ℂ) * (1 - t) ^ (r - 1) * (-1)) t :=
    h1t.pow r
  have hinv : HasDerivAt (fun s : ℂ ↦ ((1 - s) ^ r)⁻¹)
      (-((r : ℂ) * (1 - t) ^ (r - 1) * (-1)) / ((1 - t) ^ r) ^ 2) t :=
    hpow.inv (pow_ne_zero r ht)
  have hmul : HasDerivAt (ratEval Q r)
      (Q.derivative.eval t * ((1 - t) ^ r)⁻¹ +
        Q.eval t * (-((r : ℂ) * (1 - t) ^ (r - 1) * (-1)) / ((1 - t) ^ r) ^ 2)) t :=
    (Q.hasDerivAt t).mul hinv
  refine hmul.congr_deriv ?_
  simp only [ratEval, ratStepPoly, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Nat.cast_zero, zero_mul, mul_zero, neg_zero, zero_div, add_zero, pow_zero, inv_one,
      mul_one, zero_add, pow_one]
    rw [mul_comm (1 - t), mul_assoc, mul_inv_cancel₀ ht, mul_one]
  · have hr1 : (1 - t) ^ r = (1 - t) ^ (r - 1) * (1 - t) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)]
    have hr2 : (1 - t) ^ (r + 1) = (1 - t) ^ (r - 1) * (1 - t) ^ 2 := by rw [pow_succ, hr1]; ring
    have hpr1 : (1 - t) ^ (r - 1) ≠ 0 := pow_ne_zero _ ht
    rw [hr2, hr1]; field_simp [ht, hpr1]

private lemma pfmPoly_hypergeom_ode {m d : ℕ} (hd : d ≤ m) :
    X * (1 - X) * (pfmPoly m d).derivative.derivative +
      (C ((d : ℂ) + 1) + C (2 * (m : ℂ) - (d : ℂ) - 1) * X) * (pfmPoly m d).derivative -
      C ((m : ℂ) * ((m : ℂ) - (d : ℂ))) * pfmPoly m d = 0 := by
  let a : ℕ → ℂ := fun k ↦ (m.choose (k + d) : ℂ) * (m.choose k : ℂ)
  let U : ℕ → ℂ[X] := fun k ↦
    if k = 0 then 0 else C (a k * (k : ℂ) * ((k : ℂ) + (d : ℂ))) * X ^ (k - 1)
  have ha_rec : ∀ k ≤ m - d,
      a (k + 1) * ((k : ℂ) + 1) * ((k : ℂ) + 1 + (d : ℂ)) =
        a k * ((m : ℂ) - (k : ℂ)) * ((m : ℂ) - (d : ℂ) - (k : ℂ)) := fun k hk ↦ by
    by_cases hlt : k < m - d
    · have h1C : ((k : ℂ) + 1) * (m.choose (k + 1) : ℂ) =
          ((m : ℂ) - (k : ℂ)) * (m.choose k : ℂ) := by
        have hc := congrArg (Nat.cast (R := ℂ)) (succ_mul_choose_sub (by omega : k < m))
        push_cast at hc; rwa [Nat.cast_sub (by omega : k ≤ m)] at hc
      have h2C : ((k : ℂ) + (d : ℂ) + 1) * (m.choose (k + 1 + d) : ℂ) =
          ((m : ℂ) - (d : ℂ) - (k : ℂ)) * (m.choose (k + d) : ℂ) := by
        have hc := congrArg (Nat.cast (R := ℂ)) (succ_mul_choose_sub (by omega : k + d < m))
        push_cast at hc; rw [Nat.cast_sub (by omega : k + d ≤ m)] at hc; push_cast at hc
        rw [show k + 1 + d = k + d + 1 by omega]; linear_combination hc
      calc a (k + 1) * ((k : ℂ) + 1) * ((k : ℂ) + 1 + (d : ℂ))
          = (((k : ℂ) + (d : ℂ) + 1) * (m.choose (k + 1 + d) : ℂ)) *
              (((k : ℂ) + 1) * (m.choose (k + 1) : ℂ)) := by simp only [a]; ring
        _ = (((m : ℂ) - (d : ℂ) - (k : ℂ)) * (m.choose (k + d) : ℂ)) *
              (((m : ℂ) - (k : ℂ)) * (m.choose k : ℂ)) := by rw [h1C, h2C]
        _ = a k * ((m : ℂ) - (k : ℂ)) * ((m : ℂ) - (d : ℂ) - (k : ℂ)) := by simp only [a]; ring
    · have hkeq : k = m - d := by omega
      subst hkeq
      have hch : m.choose (m - d + 1 + d) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega : m < m - d + 1 + d)
      have hsub : (m : ℂ) - (d : ℂ) - ((m - d : ℕ) : ℂ) = 0 := by rw [Nat.cast_sub hd]; ring
      simp [a, hch, hsub]
  have hterm : ∀ k ∈ range (m - d + 1),
      X * (1 - X) * (C (a k) * X ^ k).derivative.derivative +
        (C ((d : ℂ) + 1) + C (2 * (m : ℂ) - (d : ℂ) - 1) * X) * (C (a k) * X ^ k).derivative -
        C ((m : ℂ) * ((m : ℂ) - (d : ℂ))) * (C (a k) * X ^ k) =
      U k - U (k + 1) := fun k hk ↦ by
    have hkm : k ≤ m - d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hUk1 : U (k + 1) =
        C (a k * ((m : ℂ) - (k : ℂ)) * ((m : ℂ) - (d : ℂ) - (k : ℂ))) * X ^ k := by
      simp only [U, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [ha_rec k hkm]
    rcases k with _ | j
    · rw [hUk1]
      simp only [U, ↓reduceIte, pow_zero, mul_one, derivative_C, derivative_zero, mul_zero,
        add_zero, zero_sub, Nat.cast_zero, sub_zero, ← C_mul]
      congr 2; ring
    · rw [hUk1]
      simp only [U, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hd1 : (C (a (j + 1)) * X ^ (j + 1)).derivative =
          C (a (j + 1) * ((j : ℂ) + 1)) * X ^ j := by
        rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
        push_cast; rfl
      have hd2 : X * (C (a (j + 1)) * X ^ (j + 1)).derivative.derivative =
          C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) * X ^ j := by
        rw [hd1, derivative_C_mul]
        rcases j with _ | i
        · simp
        · rw [derivative_X_pow, Nat.add_sub_cancel]
          calc X * (C (a (i + 1 + 1) * (((i + 1 : ℕ) : ℂ) + 1)) * (C ((i + 1 : ℕ) : ℂ) * X ^ i))
              = (C (a (i + 1 + 1) * (((i + 1 : ℕ) : ℂ) + 1)) * C ((i + 1 : ℕ) : ℂ)) *
                  (X ^ i * X) := by ring
            _ = C (a (i + 1 + 1) * (((i + 1 : ℕ) : ℂ) + 1) * ((i + 1 : ℕ) : ℂ)) *
                  X ^ (i + 1) := by rw [← C_mul, ← pow_succ]
      have hx1x : X * (1 - X) * (C (a (j + 1)) * X ^ (j + 1)).derivative.derivative =
          C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) * X ^ j -
            C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) * X ^ (j + 1) := by
        calc X * (1 - X) * (C (a (j + 1)) * X ^ (j + 1)).derivative.derivative
            = (1 - X) * (X * (C (a (j + 1)) * X ^ (j + 1)).derivative.derivative) := by ring
          _ = (1 - X) * (C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) * X ^ j) := by rw [hd2]
          _ = C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) * X ^ j -
                C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) * (X ^ j * X) := by ring
          _ = _ := by rw [← pow_succ]
      have hmid : (C ((d : ℂ) + 1) + C (2 * (m : ℂ) - (d : ℂ) - 1) * X) *
            (C (a (j + 1)) * X ^ (j + 1)).derivative =
          C (((d : ℂ) + 1) * (a (j + 1) * ((j : ℂ) + 1))) * X ^ j +
            C ((2 * (m : ℂ) - (d : ℂ) - 1) * (a (j + 1) * ((j : ℂ) + 1))) * X ^ (j + 1) := by
        rw [hd1]
        calc (C ((d : ℂ) + 1) + C (2 * (m : ℂ) - (d : ℂ) - 1) * X) *
              (C (a (j + 1) * ((j : ℂ) + 1)) * X ^ j)
            = (C ((d : ℂ) + 1) * C (a (j + 1) * ((j : ℂ) + 1))) * X ^ j +
                (C (2 * (m : ℂ) - (d : ℂ) - 1) * C (a (j + 1) * ((j : ℂ) + 1))) *
                  (X ^ j * X) := by ring
          _ = _ := by rw [← C_mul, ← C_mul, ← pow_succ]
      rw [hx1x, hmid]
      have hc1 : C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) +
            C (((d : ℂ) + 1) * (a (j + 1) * ((j : ℂ) + 1))) =
          C (a (j + 1) * ((j + 1 : ℕ) : ℂ) * (((j + 1 : ℕ) : ℂ) + (d : ℂ))) := by
        rw [← C_add]; congr 1; push_cast; ring
      have hc2 : -C (a (j + 1) * ((j : ℂ) + 1) * (j : ℂ)) +
            C ((2 * (m : ℂ) - (d : ℂ) - 1) * (a (j + 1) * ((j : ℂ) + 1))) -
            C ((m : ℂ) * ((m : ℂ) - (d : ℂ))) * C (a (j + 1)) =
          -C (a (j + 1) * ((m : ℂ) - ((j + 1 : ℕ) : ℂ)) *
            ((m : ℂ) - (d : ℂ) - ((j + 1 : ℕ) : ℂ))) := by
        rw [← C_mul, ← C_neg, ← C_add, ← C_sub, ← C_neg]; congr 1; push_cast; ring
      linear_combination X ^ j * hc1 + X ^ (j + 1) * hc2
  have hsum : X * (1 - X) * (pfmPoly m d).derivative.derivative +
        (C ((d : ℂ) + 1) + C (2 * (m : ℂ) - (d : ℂ) - 1) * X) * (pfmPoly m d).derivative -
        C ((m : ℂ) * ((m : ℂ) - (d : ℂ))) * pfmPoly m d =
      ∑ k ∈ range (m - d + 1), (U k - U (k + 1)) := by
    simp only [pfmPoly, derivative_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl hterm
  rw [hsum, sum_range_sub' U (m - d + 1)]
  have hU0 : U 0 = 0 := by simp [U]
  have hUtop : U (m - d + 1) = 0 := by
    simp [U, a, Nat.choose_eq_zero_of_lt (by omega : m < m - d + 1 + d)]
  rw [hU0, hUtop, sub_self]

private lemma pfmPoly_step_identity {m d : ℕ} (hd : d ≤ m) :
    C ((d : ℂ) + 1) * (1 - X) * ratStepPoly m (pfmPoly m d) +
      X * ratStepPoly (m + 1) (ratStepPoly m (pfmPoly m d)) =
      C ((m : ℂ) * ((m : ℂ) + 1)) * pfmPoly m d := by
  let P := pfmPoly m d
  have hode := pfmPoly_hypergeom_ode hd
  have hexp : ratStepPoly (m + 1) (ratStepPoly m P) =
      (1 - X) * (ratStepPoly m P).derivative + C ((m + 1 : ℕ) : ℂ) * ratStepPoly m P := rfl
  have hder : (ratStepPoly m P).derivative =
      (1 - X) * P.derivative.derivative + (C (m : ℂ) - 1) * P.derivative := by
    simp only [ratStepPoly, derivative_add, derivative_mul, derivative_sub, derivative_one,
      derivative_X, derivative_C, zero_sub, zero_mul, zero_add]; ring
  have hdiff : C ((d : ℂ) + 1) * (1 - X) * ratStepPoly m P +
        X * ratStepPoly (m + 1) (ratStepPoly m P) - C ((m : ℂ) * ((m : ℂ) + 1)) * P =
      (1 - X) * (X * (1 - X) * P.derivative.derivative +
        (C ((d : ℂ) + 1) + C (2 * (m : ℂ) - (d : ℂ) - 1) * X) * P.derivative -
        C ((m : ℂ) * ((m : ℂ) - (d : ℂ))) * P) := by
    rw [hexp, hder]
    simp only [ratStepPoly, Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_one,
      map_ofNat]; ring
  exact sub_eq_zero.mp (by rw [hdiff, hode, mul_zero])

private lemma fderiv_apply_zero_one {H : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hH : DifferentiableAt ℂ H q) :
    fderiv ℂ H q (0, 1) = deriv (fun w' : ℂ ↦ H (q.1, w')) q.2 := by
  have h := (hH.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).hasDerivAt.deriv
  exact h.symm

private lemma fderiv_apply_one_zero {K : ℂ × ℂ → ℂ} {z w : ℂ}
    (hK : DifferentiableAt ℂ K (z, w)) :
    fderiv ℂ K (z, w) (1, 0) = deriv (fun z' : ℂ ↦ K (z', w)) z := by
  have h := (hK.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z w)).hasDerivAt.deriv
  exact h.symm

private lemma differentiableOn_ratEval (Q : ℂ[X]) (r : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ratEval Q r (p.1 * p.2)) affineOmegaSet := by
  refine DifferentiableOn.mul ?_ (DifferentiableOn.inv ?_ ?_)
  · exact (Q.differentiable.comp (differentiable_fst.mul differentiable_snd)).differentiableOn
  · fun_prop
  · intro p hp; exact pow_ne_zero r (sub_ne_zero.mpr (mem_affineOmegaSet_iff.mp hp).symm)

private lemma mixedPartial_fst_pow_ratEval (Q : ℂ[X]) (m d : ℕ) {z w : ℂ}
    (hzw : (z, w) ∈ affineOmegaSet) :
    (1 - z * w) ^ 2 *
        fderiv ℂ
          (fun q : ℂ × ℂ ↦ fderiv ℂ (fun p : ℂ × ℂ ↦ p.1 ^ d * ratEval Q m (p.1 * p.2)) q (0, 1))
          (z, w) (1, 0) =
      z ^ d * ratEval
        (C ((d : ℂ) + 1) * (1 - X) * ratStepPoly m Q +
          X * ratStepPoly (m + 1) (ratStepPoly m Q)) m (z * w) := by
  let H : ℂ × ℂ → ℂ := fun p ↦ p.1 ^ d * ratEval Q m (p.1 * p.2)
  let K : ℂ × ℂ → ℂ := fun q ↦ q.1 ^ (d + 1) * ratEval (ratStepPoly m Q) (m + 1) (q.1 * q.2)
  have hH_diff : DifferentiableOn ℂ H affineOmegaSet :=
    (differentiable_fst.pow d).differentiableOn.mul (differentiableOn_ratEval Q m)
  have hK_diff : DifferentiableOn ℂ K affineOmegaSet :=
    (differentiable_fst.pow (d + 1)).differentiableOn.mul
      (differentiableOn_ratEval (ratStepPoly m Q) (m + 1))
  have hHK : ∀ q ∈ affineOmegaSet, fderiv ℂ H q (0, 1) = K q := fun q hq ↦ by
    have hq_ne : 1 - q.1 * q.2 ≠ 0 := sub_ne_zero.mpr (mem_affineOmegaSet_iff.mp hq).symm
    rw [fderiv_apply_zero_one (hH_diff.differentiableAt (isOpen_affineOmegaSet.mem_nhds hq))]
    have hmul : HasDerivAt (fun w' : ℂ ↦ q.1 * w') q.1 q.2 :=
      ((hasDerivAt_id q.2).const_mul q.1).congr_deriv (mul_one q.1)
    have hc := (hasDerivAt_ratEval Q m hq_ne).comp q.2 hmul
    have hd : HasDerivAt (fun w' : ℂ ↦ H (q.1, w'))
        (q.1 ^ d * (ratEval (ratStepPoly m Q) (m + 1) (q.1 * q.2) * q.1)) q.2 :=
      hc.const_mul (q.1 ^ d)
    rw [hd.deriv]; simp only [K, pow_succ]; ring
  have hev : (fun q : ℂ × ℂ ↦ fderiv ℂ H q (0, 1)) =ᶠ[𝓝 (z, w)] K := by
    filter_upwards [isOpen_affineOmegaSet.mem_nhds hzw] with q hq using hHK q hq
  rw [hev.fderiv_eq,
    fderiv_apply_one_zero (hK_diff.differentiableAt (isOpen_affineOmegaSet.mem_nhds hzw))]
  have h1zw : 1 - z * w ≠ 0 := sub_ne_zero.mpr (mem_affineOmegaSet_iff.mp hzw).symm
  have hmul_z : HasDerivAt (fun z' : ℂ ↦ z' * w) w z :=
    ((hasDerivAt_id z).mul_const w).congr_deriv (one_mul w)
  have hc_z := (hasDerivAt_ratEval (ratStepPoly m Q) (m + 1) h1zw).comp z hmul_z
  have hcomp_z : HasDerivAt (fun z' : ℂ ↦ ratEval (ratStepPoly m Q) (m + 1) (z' * w)) _ z := hc_z
  have hd_K : HasDerivAt (fun z' : ℂ ↦ K (z', w)) _ z :=
    (hasDerivAt_pow (d + 1) z).mul hcomp_z
  rw [hd_K.deriv]
  simp only [Nat.add_sub_cancel, ratEval, eval_add, eval_mul, eval_sub, eval_C, eval_one,
    eval_X, Nat.cast_add, Nat.cast_one]
  have hp_m : (1 - z * w) ^ m ≠ 0 := pow_ne_zero m h1zw
  have hp_m1 : (1 - z * w) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) h1zw
  have hp_m2 : (1 - z * w) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) h1zw
  field_simp [h1zw, hp_m, hp_m1, hp_m2]; simp only [pow_succ]; ring

private lemma mixedPartial_snd_pow_ratEval (Q : ℂ[X]) (m d : ℕ) {z w : ℂ}
    (hzw : (z, w) ∈ affineOmegaSet) :
    (1 - z * w) ^ 2 *
        fderiv ℂ
          (fun q : ℂ × ℂ ↦ fderiv ℂ (fun p : ℂ × ℂ ↦ p.2 ^ d * ratEval Q m (p.1 * p.2)) q (0, 1))
          (z, w) (1, 0) =
      w ^ d * ratEval
        (C ((d : ℂ) + 1) * (1 - X) * ratStepPoly m Q +
          X * ratStepPoly (m + 1) (ratStepPoly m Q)) m (z * w) := by
  let H : ℂ × ℂ → ℂ := fun p ↦ p.2 ^ d * ratEval Q m (p.1 * p.2)
  have hH_diff : DifferentiableOn ℂ H affineOmegaSet :=
    (differentiable_snd.pow d).differentiableOn.mul (differentiableOn_ratEval Q m)
  have h1zw : 1 - z * w ≠ 0 := sub_ne_zero.mpr (mem_affineOmegaSet_iff.mp hzw).symm
  have hp_m : (1 - z * w) ^ m ≠ 0 := pow_ne_zero m h1zw
  have hp_m1 : (1 - z * w) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) h1zw
  have hp_m2 : (1 - z * w) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) h1zw
  rcases d with _ | d'
  · have hEq : H = fun p : ℂ × ℂ ↦ p.1 ^ 0 * ratEval Q m (p.1 * p.2) := by ext p; simp [H]
    simpa [hEq] using mixedPartial_fst_pow_ratEval Q m 0 hzw
  · let K : ℂ × ℂ → ℂ := fun q ↦
      ((d' + 1 : ℕ) : ℂ) * q.2 ^ d' * ratEval Q m (q.1 * q.2) +
        q.1 * q.2 ^ (d' + 1) * ratEval (ratStepPoly m Q) (m + 1) (q.1 * q.2)
    have hK_diff : DifferentiableOn ℂ K affineOmegaSet :=
      (((differentiable_snd.pow d').const_mul _).differentiableOn.mul
        (differentiableOn_ratEval Q m)).add
        ((differentiable_fst.mul (differentiable_snd.pow (d' + 1))).differentiableOn.mul
          (differentiableOn_ratEval (ratStepPoly m Q) (m + 1)))
    have hHK : ∀ q ∈ affineOmegaSet, fderiv ℂ H q (0, 1) = K q := fun q hq ↦ by
      have hq_ne : 1 - q.1 * q.2 ≠ 0 := sub_ne_zero.mpr (mem_affineOmegaSet_iff.mp hq).symm
      rw [fderiv_apply_zero_one (hH_diff.differentiableAt (isOpen_affineOmegaSet.mem_nhds hq))]
      have hmul : HasDerivAt (fun w' : ℂ ↦ q.1 * w') q.1 q.2 :=
        ((hasDerivAt_id q.2).const_mul q.1).congr_deriv (mul_one q.1)
      have hc := (hasDerivAt_ratEval Q m hq_ne).comp q.2 hmul
      have hcomp : HasDerivAt (fun w' : ℂ ↦ ratEval Q m (q.1 * w')) _ q.2 := hc
      have hd_H : HasDerivAt (fun w' : ℂ ↦ H (q.1, w')) _ q.2 :=
        (hasDerivAt_pow (d' + 1) q.2).mul hcomp
      rw [hd_H.deriv]; simp only [Nat.add_sub_cancel, K, pow_succ]; ring
    have hev : (fun q : ℂ × ℂ ↦ fderiv ℂ H q (0, 1)) =ᶠ[𝓝 (z, w)] K := by
      filter_upwards [isOpen_affineOmegaSet.mem_nhds hzw] with q hq using hHK q hq
    rw [hev.fderiv_eq,
      fderiv_apply_one_zero (hK_diff.differentiableAt (isOpen_affineOmegaSet.mem_nhds hzw))]
    have hmul_z : HasDerivAt (fun z' : ℂ ↦ z' * w) w z :=
      ((hasDerivAt_id z).mul_const w).congr_deriv (one_mul w)
    have hc1 := (hasDerivAt_ratEval Q m h1zw).comp z hmul_z
    have hc2 := (hasDerivAt_ratEval (ratStepPoly m Q) (m + 1) h1zw).comp z hmul_z
    have hcomp2 : HasDerivAt (fun z' : ℂ ↦ ratEval (ratStepPoly m Q) (m + 1) (z' * w)) _ z := hc2
    have hterm1 : HasDerivAt
        (fun z' : ℂ ↦ ((d' + 1 : ℕ) : ℂ) * w ^ d' * ratEval Q m (z' * w)) _ z :=
      hc1.const_mul (((d' + 1 : ℕ) : ℂ) * w ^ d')
    have hlin_z : HasDerivAt (fun z' : ℂ ↦ z' * w ^ (d' + 1)) (1 * w ^ (d' + 1)) z :=
      (hasDerivAt_id z).mul_const (w ^ (d' + 1))
    have hterm2 : HasDerivAt
        (fun z' : ℂ ↦ z' * w ^ (d' + 1) * ratEval (ratStepPoly m Q) (m + 1) (z' * w)) _ z :=
      hlin_z.mul hcomp2
    have hd_K : HasDerivAt (fun z' : ℂ ↦ K (z', w)) _ z := hterm1.add hterm2
    rw [hd_K.deriv]
    simp only [one_mul, ratEval, eval_add, eval_mul, eval_sub, eval_C, eval_one, eval_X,
      Nat.cast_add, Nat.cast_one]
    field_simp [h1zw, hp_m, hp_m1, hp_m2]; simp only [pow_succ]; ring

/-- **Affine Laplace eigenfunction equation for $P_n^{-m}$**: on `affineOmegaSet` (`z * w ≠ 1`),
$4 (1 - z w)^2 \partial_z \partial_w P_n^{-m}(z, w) = 4 m (m + 1) P_n^{-m}(z, w)$. -/
theorem affineLaplacian_pfmFun (m : ℕ) (n : ℤ) {z w : ℂ} (hzw : (z, w) ∈ affineOmegaSet) :
    4 * (1 - z * w) ^ 2 *
        fderiv ℂ (fun q : ℂ × ℂ ↦ fderiv ℂ (pfmFun m n ∘ chart00Fun) q (0, 1)) (z, w) (1, 0) =
      4 * (m : ℂ) * ((m : ℂ) + 1) * pfmFun m n (chart00Fun (z, w)) := by
  have hev_chart :
      (fun q : ℂ × ℂ ↦ fderiv ℂ (pfmFun m n ∘ chart00Fun) q (0, 1)) =ᶠ[𝓝 (z, w)]
        (fun q : ℂ × ℂ ↦ fderiv ℂ (pfmChart00 m n) q (0, 1)) := by
    filter_upwards [isOpen_affineOmegaSet.mem_nhds hzw] with q hq
    have hloc : (pfmFun m n ∘ chart00Fun) =ᶠ[𝓝 q] pfmChart00 m n := by
      filter_upwards [isOpen_affineOmegaSet.mem_nhds hq] with p hp using pfmFun_chart00 m n hp
    rw [hloc.fderiv_eq]
  rw [hev_chart.fderiv_eq, pfmFun_chart00 m n hzw]
  by_cases hd : n.natAbs ≤ m
  · let d := n.natAbs
    let Q : ℂ[X] := C ((-1 : ℂ) ^ d) * pfmPoly m d
    have hstepQ : C ((d : ℂ) + 1) * (1 - X) * ratStepPoly m Q +
        X * ratStepPoly (m + 1) (ratStepPoly m Q) = C ((m : ℂ) * ((m : ℂ) + 1)) * Q := by
      have h1 : ratStepPoly m Q = C ((-1 : ℂ) ^ d) * ratStepPoly m (pfmPoly m d) := by
        simp only [Q, ratStepPoly, derivative_C_mul]; ring
      have h2 : ratStepPoly (m + 1) (ratStepPoly m Q) =
          C ((-1 : ℂ) ^ d) * ratStepPoly (m + 1) (ratStepPoly m (pfmPoly m d)) := by
        rw [h1]; simp only [ratStepPoly, derivative_C_mul]; ring
      calc C ((d : ℂ) + 1) * (1 - X) * ratStepPoly m Q +
            X * ratStepPoly (m + 1) (ratStepPoly m Q)
          = C ((-1 : ℂ) ^ d) * (C ((d : ℂ) + 1) * (1 - X) * ratStepPoly m (pfmPoly m d) +
              X * ratStepPoly (m + 1) (ratStepPoly m (pfmPoly m d))) := by rw [h2, h1]; ring
        _ = C ((-1 : ℂ) ^ d) * (C ((m : ℂ) * ((m : ℂ) + 1)) * pfmPoly m d) := by
              rw [pfmPoly_step_identity hd]
        _ = C ((m : ℂ) * ((m : ℂ) + 1)) * Q := by simp only [Q]; ring
    by_cases hn : 0 ≤ n
    · have hfn : pfmChart00 m n = fun p : ℂ × ℂ ↦ p.2 ^ d * ratEval Q m (p.1 * p.2) := by
        ext ⟨u, v⟩; rw [pfmChart00_def]
        simp only [hd, hn, ↓reduceIte, Q, pfmPoly, ratEval, eval_mul, eval_C, eval_finsetSum,
          eval_pow, eval_X, mul_pow, pow_add, div_eq_mul_inv, mul_sum, sum_mul]
        exact sum_congr rfl fun k _ ↦ by ring
      have hmp := mixedPartial_snd_pow_ratEval Q m d hzw
      rw [hfn]; rw [hstepQ] at hmp
      simp only [ratEval, eval_mul, eval_C] at hmp ⊢; linear_combination 4 * hmp
    · have hfn : pfmChart00 m n = fun p : ℂ × ℂ ↦ p.1 ^ d * ratEval Q m (p.1 * p.2) := by
        ext ⟨u, v⟩; rw [pfmChart00_def]
        simp only [hd, hn, ↓reduceIte, Q, pfmPoly, ratEval, eval_mul, eval_C, eval_finsetSum,
          eval_pow, eval_X, mul_pow, pow_add, div_eq_mul_inv, mul_sum, sum_mul]
        exact sum_congr rfl fun k _ ↦ by ring
      have hmp := mixedPartial_fst_pow_ratEval Q m d hzw
      rw [hfn]; rw [hstepQ] at hmp
      simp only [ratEval, eval_mul, eval_C] at hmp ⊢; linear_combination 4 * hmp
  · rw [show pfmChart00 m n = 0 from funext (pfmChart00_eq_zero_of_lt (not_le.mp hd))]; simp

end

end Papers.arxiv_2312_12931

end
