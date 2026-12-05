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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Cauchy Product Algebra and Shift Operators for Finite Transforms

This module formalizes Section 2 and Subsection 2.1 of
Gabriel López Garza, *Finite Transforms with Applications to Bessel Differential Equations of Order
Higher than Two* (`arXiv:2303.08853`).

## Main declarations

- `Papers.arxiv_2303_08853.cauchyProduct_coeff`: Cauchy product formula.
- `Papers.arxiv_2303_08853.cauchyProduct_eq_zero_iff`: zero-product property on domains.
- `Papers.arxiv_2303_08853.cauchyProduct_isUnit_iff`,
  `Papers.arxiv_2303_08853.cauchyProduct_isUnit_iff_ne_zero`: invertibility iff constant term is
  a unit (or nonzero over a field, defining `\mathcal{A}`).
- `Papers.arxiv_2303_08853.cauchyInv`: explicit recursive multiplicative inverse.
- `Papers.arxiv_2303_08853.rightShift`, `Papers.arxiv_2303_08853.leftShift`:
  right and left shift operators on formal sequences.
- `Papers.arxiv_2303_08853.pow_X_mul_iterated_leftShift`: fundamental shift-inversion formula
  `s^m (l^m {y_n}) = {y_n} - ∑_{k=0}^{m-1} y_k s^k`.
- `Papers.arxiv_2303_08853.one_sub_X_mul_ones`,
  `Papers.arxiv_2303_08853.one_sub_smul_X_mul_geom`,
  `Papers.arxiv_2303_08853.one_add_X_sq_mul_cos_pi_div_two`,
  `Papers.arxiv_2303_08853.one_add_X_sq_mul_sin_pi_div_two`: explicit rational sequence identities.
- `Papers.arxiv_2303_08853.abstractFiniteTransform_iterated_shift`: abstract finite transform
  shift law.

## Source correspondence

- Section 2, Equations `(\ref{Cp})`, `(\ref{sum})`, `(\ref{tf14})`,
  `(\ref{tf22})`, `(\ref{tf25})`, `(\ref{tf26})`, `(\ref{leftsm})`, `(\ref{fun})`.
- Subsection 2.1, Equations `(\ref{ftdef})`, `(\ref{ftdef2})`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2303_08853

open PowerSeries Finset

section CauchyProduct

variable {R : Type*} [CommRing R]

/-- The Cauchy product of two formal sequences `f, g : PowerSeries R` has `n`-th coefficient
`∑ τ ∈ range (n + 1), coeff τ f * coeff (n - τ) g`. -/
theorem cauchyProduct_coeff (f g : PowerSeries R) (n : ℕ) :
    coeff n (f * g) = ∑ τ ∈ range (n + 1), coeff τ f * coeff (n - τ) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]

/-- Over an integral domain, the Cauchy product of two sequences is zero if and only if at least
one of the sequences is zero (`arXiv:2303.08853`, Section 2). -/
theorem cauchyProduct_eq_zero_iff {D : Type*} [CommRing D] [IsDomain D]
    (f g : PowerSeries D) : f * g = 0 ↔ f = 0 ∨ g = 0 :=
  mul_eq_zero

/-- A formal sequence `f : PowerSeries R` is invertible with respect to the Cauchy product if and
only if its initial term `coeff 0 f` is a unit in `R` (`arXiv:2303.08853`, Section 2). -/
theorem cauchyProduct_isUnit_iff (f : PowerSeries R) :
    IsUnit f ↔ IsUnit (coeff 0 f) := by
  simpa using PowerSeries.isUnit_iff_constantCoeff (φ := f)

/-- Over a field `K`, a sequence `f : PowerSeries K` is invertible for the Cauchy product if and
only if `coeff 0 f ≠ 0`. -/
theorem cauchyProduct_isUnit_iff_ne_zero {K : Type*} [Field K] (f : PowerSeries K) :
    IsUnit f ↔ coeff 0 f ≠ 0 := by
  rw [cauchyProduct_isUnit_iff, isUnit_iff_ne_zero]

/-- Explicit recursive sequence `b_n` for the multiplicative inverse of `f` with `coeff 0 f ≠ 0`
over a field `K`: `b_0 = (coeff 0 f)⁻¹` and `b_n = -(coeff 0 f)⁻¹ * ∑_{k=1}^n a_k b_{n-k}`
(`arXiv:2303.08853`, Section 2). -/
noncomputable def cauchyInvCoeff {K : Type*} [Field K] (f : PowerSeries K) : ℕ → K
  | 0 => (coeff 0 f)⁻¹
  | n + 1 => -(coeff 0 f)⁻¹ *
      ∑ k ∈ (Icc 1 (n + 1)).attach, coeff k.1 f * cauchyInvCoeff f (n + 1 - k.1)
termination_by n => n
decreasing_by
  have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  omega

/-- Power series assembled from `cauchyInvCoeff`. -/
noncomputable def cauchyInv {K : Type*} [Field K] (f : PowerSeries K) : PowerSeries K :=
  mk (cauchyInvCoeff f)

@[simp]
theorem coeff_cauchyInv_zero {K : Type*} [Field K] (f : PowerSeries K) :
    coeff 0 (cauchyInv f) = (coeff 0 f)⁻¹ := by
  simp [cauchyInv, cauchyInvCoeff]

theorem coeff_cauchyInv_succ {K : Type*} [Field K] (f : PowerSeries K) (n : ℕ) :
    coeff (n + 1) (cauchyInv f) =
      -(coeff 0 f)⁻¹ * ∑ k ∈ Icc 1 (n + 1), coeff k f * coeff (n + 1 - k) (cauchyInv f) := by
  rw [cauchyInv, coeff_mk, cauchyInvCoeff]
  simp only [coeff_mk]
  congr 1
  exact Finset.sum_attach (Icc 1 (n + 1)) (fun k ↦ coeff k f * cauchyInvCoeff f (n + 1 - k))

/-- First three explicit inverse coefficients `b_0 = 1/a_0`, `b_1 = -a_1/a_0^2`, and
`b_2 = a_1^2/a_0^3 - a_2/a_0^2` (`arXiv:2303.08853`, Section 2). -/
theorem coeff_cauchyInv_one {K : Type*} [Field K] (f : PowerSeries K) :
    coeff 1 (cauchyInv f) = -coeff 1 f / (coeff 0 f) ^ 2 := by
  rw [coeff_cauchyInv_succ, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, coeff_cauchyInv_zero]
  ring

theorem coeff_cauchyInv_two {K : Type*} [Field K] (f : PowerSeries K) :
    coeff 2 (cauchyInv f) =
      (coeff 1 f) ^ 2 / (coeff 0 f) ^ 3 - coeff 2 f / (coeff 0 f) ^ 2 := by
  rw [coeff_cauchyInv_succ]
  have hsum : ∑ k ∈ Icc 1 2, coeff k f * coeff (2 - k) (cauchyInv f) =
      coeff 1 f * coeff 1 (cauchyInv f) + coeff 2 f * coeff 0 (cauchyInv f) := by
    have h12 : (Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [h12, Finset.sum_pair (by decide)]
  rw [hsum, coeff_cauchyInv_one, coeff_cauchyInv_zero]
  ring

/-- `cauchyInv f` is the exact multiplicative inverse of `f` whenever `coeff 0 f ≠ 0`. -/
theorem mul_cauchyInv {K : Type*} [Field K] {f : PowerSeries K} (hf : coeff 0 f ≠ 0) :
    f * cauchyInv f = 1 := by
  ext n
  cases n with
  | zero =>
    rw [cauchyProduct_coeff, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      coeff_cauchyInv_zero, coeff_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact mul_inv_cancel₀ hf
  | succ m =>
    rw [cauchyProduct_coeff, coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      Finset.sum_range_succ', Nat.sub_zero, coeff_cauchyInv_succ]
    have hshift : ∑ x ∈ range (m + 1), coeff (x + 1) f * coeff (m + 1 - (x + 1)) (cauchyInv f) =
        ∑ k ∈ Icc 1 (m + 1), coeff k f * coeff (m + 1 - k) (cauchyInv f) := by
      rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
        ← Finset.sum_Ico_add' (fun k ↦ coeff k f * coeff (m + 1 - k) (cauchyInv f)) 0 (m + 1) 1]
    rw [hshift]
    have hcancel : coeff 0 f * -(coeff 0 f)⁻¹ = -1 := by
      rw [mul_neg, mul_inv_cancel₀ hf]
    calc
      ∑ k ∈ Icc 1 (m + 1), coeff k f * coeff (m + 1 - k) (cauchyInv f) +
          coeff 0 f * (-(coeff 0 f)⁻¹ *
            ∑ k ∈ Icc 1 (m + 1), coeff k f * coeff (m + 1 - k) (cauchyInv f))
        = (1 + coeff 0 f * -(coeff 0 f)⁻¹) *
            ∑ k ∈ Icc 1 (m + 1), coeff k f * coeff (m + 1 - k) (cauchyInv f) := by ring
      _ = 0 := by rw [hcancel]; ring

theorem cauchyInv_mul {K : Type*} [Field K] {f : PowerSeries K} (hf : coeff 0 f ≠ 0) :
    cauchyInv f * f = 1 := by
  rw [mul_comm, mul_cauchyInv hf]

end CauchyProduct

section Shifts

variable {R : Type*} [CommRing R]

/-- The right shift operator `S[{a_n}] = s * {a_n} = {0, a_0, a_1, ...}`. -/
noncomputable def rightShift : PowerSeries R →ₗ[R] PowerSeries R :=
  LinearMap.mulLeft R X

@[simp]
theorem rightShift_apply (f : PowerSeries R) : rightShift f = X * f :=
  LinearMap.mulLeft_apply R X f

theorem coeff_rightShift_zero (f : PowerSeries R) : coeff 0 (rightShift f) = 0 := by
  simp

theorem coeff_rightShift_succ (f : PowerSeries R) (n : ℕ) :
    coeff (n + 1) (rightShift f) = coeff n f := by
  rw [rightShift_apply, coeff_succ_X_mul]

/-- Multiplying by `s^m` shifts a sequence right by `m` places, padding with `0`s. -/
theorem coeff_pow_X_mul (f : PowerSeries R) (m n : ℕ) :
    coeff n (X ^ m * f) = if n < m then 0 else coeff (n - m) f := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero =>
      simp [pow_succ']
    | succ n =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, ih]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rw [Nat.succ_sub_succ_eq_sub]

/-- The left shift operator `l{y_n} = {y_{n+1}}`. -/
noncomputable def leftShift : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := mk fun n ↦ coeff (n + 1) f
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

@[simp]
theorem coeff_leftShift (f : PowerSeries R) (n : ℕ) :
    coeff n (leftShift f) = coeff (n + 1) f := by
  simp [leftShift]

/-- Iterated left shift `l^m {y_n} = {y_{n+m}}`. -/
theorem coeff_iterated_leftShift (f : PowerSeries R) (m n : ℕ) :
    coeff n (leftShift^[m] f) = coeff (n + m) f := by
  induction m generalizing f n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_leftShift, ih, Nat.add_assoc, Nat.add_comm 1 m]

/-- Fundamental shift-inversion identity `s^m (l^m {y_n}) = {y_n} - ∑_{k=0}^{m-1} y_k s^k`. -/
theorem pow_X_mul_iterated_leftShift (f : PowerSeries R) (m : ℕ) :
    X ^ m * leftShift^[m] f = f - ∑ k ∈ range m, coeff k f • X ^ k := by
  ext n
  rw [coeff_pow_X_mul, coeff_iterated_leftShift, map_sub, map_sum]
  simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hn : n < m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkn)
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hn))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
      Nat.sub_add_cancel (Nat.le_of_not_lt hn), Finset.sum_eq_zero]
    · simp
    · intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Special case `m = 1`: `s (l {y_n}) = {y_n} - y_0`. -/
theorem X_mul_leftShift (f : PowerSeries R) :
    X * leftShift f = f - C (coeff 0 f) := by
  have h := pow_X_mul_iterated_leftShift f 1
  rw [pow_one, Function.iterate_one, Finset.sum_range_one, pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- Special case `m = 2`: `s^2 (l^2 {y_n}) = {y_n} - y_0 - s y_1`. -/
theorem X_sq_mul_iterated_leftShift_two (f : PowerSeries R) :
    X ^ 2 * leftShift^[2] f = f - C (coeff 0 f) - coeff 1 f • X := by
  have h := pow_X_mul_iterated_leftShift f 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    ← Algebra.algebraMap_eq_smul_one, ← sub_sub] at h
  exact h

end Shifts

section RationalSequences

variable {R : Type*} [CommRing R]

/-- Constant-`1` sequence `{1, 1, 1, ...}` as a formal power series. -/
noncomputable def onesSeries : PowerSeries R :=
  mk fun _ ↦ 1

@[simp]
theorem coeff_onesSeries (n : ℕ) : coeff n (onesSeries (R := R)) = 1 := by
  simp [onesSeries]

/-- Geometric sequence `{1, r, r^2, ...}` as a formal power series. -/
noncomputable def geomSeries (r : R) : PowerSeries R :=
  mk fun n ↦ r ^ n

@[simp]
theorem coeff_geomSeries (r : R) (n : ℕ) : coeff n (geomSeries r) = r ^ n := by
  simp [geomSeries]

/-- Equation `(\ref{tf14})`: `(1 - s) * {1, 1, 1, ...} = 1`. -/
theorem one_sub_X_mul_ones : (1 - X) * (onesSeries (R := R)) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, coeff_onesSeries, coeff_one]
    simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_onesSeries, coeff_onesSeries,
      coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega), sub_self]

/-- Over a field, `{1, 1, 1, ...} = (1 - s)⁻¹`. -/
theorem onesSeries_eq_inv {K : Type*} [Field K] :
    (onesSeries (R := K)) = (1 - X)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  rw [mul_comm]
  exact one_sub_X_mul_ones

/-- Equation `(\ref{tf22})`: `(1 - r s) * {r^n} = 1`. -/
theorem one_sub_smul_X_mul_geom (r : R) : (1 - r • X) * geomSeries r = 1 := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, coeff_smul, coeff_zero_X_mul,
      coeff_geomSeries, coeff_one]
    simp
  | succ n =>
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, coeff_smul, coeff_succ_X_mul,
      coeff_geomSeries, coeff_geomSeries, smul_eq_mul, coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ by omega), pow_succ']
    ring

/-- Over a field, `{r^n} = (1 - r s)⁻¹`. -/
theorem geomSeries_eq_inv {K : Type*} [Field K] (r : K) :
    geomSeries r = (1 - r • X)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  rw [mul_comm]
  exact one_sub_smul_X_mul_geom r

/-- Real sequence `{cos(π n / 2)} = {1, 0, -1, 0, ...}` as a formal power series. -/
noncomputable def cosHalfPiSeries : PowerSeries ℝ :=
  mk fun n ↦ Real.cos (Real.pi / 2 * n)

@[simp]
theorem coeff_cosHalfPiSeries (n : ℕ) :
    coeff n cosHalfPiSeries = Real.cos (Real.pi / 2 * n) := by
  simp [cosHalfPiSeries]

/-- Real sequence `{sin(π n / 2)} = {0, 1, 0, -1, ...}` as a formal power series. -/
noncomputable def sinHalfPiSeries : PowerSeries ℝ :=
  mk fun n ↦ Real.sin (Real.pi / 2 * n)

@[simp]
theorem coeff_sinHalfPiSeries (n : ℕ) :
    coeff n sinHalfPiSeries = Real.sin (Real.pi / 2 * n) := by
  simp [sinHalfPiSeries]

private lemma cos_half_pi_mul_add_two (n : ℕ) :
    Real.cos (Real.pi / 2 * (n + 2 : ℕ)) = -Real.cos (Real.pi / 2 * n) := by
  have h : Real.pi / 2 * (n + 2 : ℕ) = Real.pi / 2 * n + Real.pi := by
    push_cast; ring
  rw [h, Real.cos_add_pi]

private lemma sin_half_pi_mul_add_two (n : ℕ) :
    Real.sin (Real.pi / 2 * (n + 2 : ℕ)) = -Real.sin (Real.pi / 2 * n) := by
  have h : Real.pi / 2 * (n + 2 : ℕ) = Real.pi / 2 * n + Real.pi := by
    push_cast; ring
  rw [h, Real.sin_add_pi]

/-- Equation `(\ref{tf25})`: `(1 + s^2) * {cos(π n / 2)} = 1`. -/
theorem one_add_X_sq_mul_cos_pi_div_two :
    (1 + X ^ 2) * cosHalfPiSeries = 1 := by
  ext n
  rcases n with _ | _ | n
  · rw [add_mul, one_mul, pow_two, mul_assoc, map_add, coeff_zero_X_mul, coeff_cosHalfPiSeries,
      coeff_one]
    simp
  · rw [add_mul, one_mul, pow_two, mul_assoc, map_add, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_cosHalfPiSeries, coeff_one]
    simp
  · rw [add_mul, one_mul, pow_two, mul_assoc, map_add, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_cosHalfPiSeries, coeff_cosHalfPiSeries, coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ by omega), cos_half_pi_mul_add_two, neg_add_cancel]

/-- Equation `(\ref{tf25})` in inverse form: `{cos(π n / 2)} = (1 + s^2)⁻¹`. -/
theorem cosHalfPiSeries_eq_inv :
    cosHalfPiSeries = (1 + X ^ 2)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  rw [mul_comm]
  exact one_add_X_sq_mul_cos_pi_div_two

/-- Equation `(\ref{tf26})`: `(1 + s^2) * {sin(π n / 2)} = s`. -/
theorem one_add_X_sq_mul_sin_pi_div_two :
    (1 + X ^ 2) * sinHalfPiSeries = X := by
  ext n
  rcases n with _ | _ | n
  · rw [add_mul, one_mul, pow_two, mul_assoc, map_add, coeff_zero_X_mul, coeff_sinHalfPiSeries,
      coeff_X]
    simp
  · rw [add_mul, one_mul, pow_two, mul_assoc, map_add, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_sinHalfPiSeries, coeff_X]
    simp
  · rw [add_mul, one_mul, pow_two, mul_assoc, map_add, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_sinHalfPiSeries, coeff_sinHalfPiSeries, coeff_X,
      ite_eq_right_iff.mpr (fun h ↦ by omega), sin_half_pi_mul_add_two, neg_add_cancel]

/-- Equation `(\ref{tf26})` in inverse form: `{sin(π n / 2)} = s * (1 + s^2)⁻¹`. -/
theorem sinHalfPiSeries_eq_inv :
    sinHalfPiSeries = X * (1 + X ^ 2)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact one_add_X_sq_mul_sin_pi_div_two

end RationalSequences

section AbstractTransform

/-- Abstract finite transform (, Equations `(\ref{ftdef})`–`(\ref{ftdef2})`):
given a family of basis functions `f : ℕ → T → K` and an operator `L : (T → K) → (T → K)`
acting as a concrete shift (`L (f 0) = 0` and `L (f (n + 1)) = f n`), if `g` has expansion
coefficients `a : ℕ → K` and `L g` has shifted expansion coefficients `fun n ↦ a (n + 1)`, then
the formal transform `mk (fun n ↦ a (n + 1))` of `L g` equals `leftShift (mk a)`. -/
theorem abstractFiniteTransform_shift {K : Type*} [CommRing K] (a : ℕ → K) :
    mk (fun n ↦ a (n + 1)) = leftShift (mk a) := by
  ext n
  simp

/-- Iterated concrete shift correspondence: applying `L` `m` times shifts the transform sequence
left by `m` places. -/
theorem abstractFiniteTransform_iterated_shift {K : Type*} [CommRing K] (a : ℕ → K) (m : ℕ) :
    mk (fun n ↦ a (n + m)) = leftShift^[m] (mk a) := by
  ext n
  rw [coeff_mk, coeff_iterated_leftShift, coeff_mk]

/-- Termwise shift compatibility for pointwise-convergent basis expansions:
if `L (f 0) = 0`, `L (f (n + 1)) = f n`, and `L g t = ∑' n, a n * L (f n) t` with summable
shifted series, then `L g t = ∑' n, a (n + 1) * f n t`, realizing `leftShift` on the
transform sequence `mk a`. -/
theorem hasSum_concrete_shift_realization {T K : Type*} [TopologicalSpace K] [CommRing K]
    [IsTopologicalAddGroup K]
    (f : ℕ → T → K) (L : (T → K) → (T → K))
    (hL0 : ∀ t, L (f 0) t = 0)
    (hLsucc : ∀ n t, L (f (n + 1)) t = f n t)
    (a : ℕ → K) (g : T → K) (t : T)
    (hLg : HasSum (fun n ↦ a n * L (f n) t) (L g t)) :
    HasSum (fun n ↦ a (n + 1) * f n t) (L g t) := by
  rw [← hasSum_nat_add_iff' 1] at hLg
  simp only [Finset.sum_range_one, hL0, mul_zero] at hLg
  simpa [hLsucc] using hLg

end AbstractTransform

end Papers.arxiv_2303_08853
