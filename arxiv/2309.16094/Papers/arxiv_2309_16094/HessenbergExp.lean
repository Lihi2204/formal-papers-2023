module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Cast.Field
import TauCeti.Analysis.Analytic.InfiniteSum
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Lower-Hessenberg Determinant Formula for Exponential Generating Functions

This module formalizes Campbell's lower-Hessenberg determinant representation for the Taylor
coefficients of `exp (∑_{k ≥ 1} g k z^k / k)`, together with small-matrix evaluations and the
two-dimensional coefficient recurrence, in Lean with standard Lean axioms.

## Main declarations

* `campbellExpMatrix`: the `n × n` lower-Hessenberg coefficient matrix associated to `g : ℕ → R`,
  whose transpose is `Matrix.hessenbergColMatrix (fun j i ↦ g (j - i + 1)) (fun j ↦ (j : R) + 1) n`.
* `det_campbellExpMatrix_eq_of_rec_one`: over any commutative ring `R`, any sequence `c` with
  `c 0 = 1` and `(m + 1) * c (m + 1) = ∑ i ≤ m, g (m - i + 1) * c i` satisfies
  `(campbellExpMatrix g n).det = n! * c n`.
* `campbellLogSeries`, `campbellExpSeries`, `derivative_campbellExpSeries`,
  `factorial_mul_coeff_campbellExpSeries`, `coeff_campbellExpSeries`: formal power series identity
  in `PowerSeries R` over any commutative `ℚ`-algebra `R`.
* `campbellLogFn`, `hasFPowerSeriesOnBall_campbellLogFn`, `differentiableOn_campbellLogFn`,
  `iteratedDeriv_exp_campbellLogFn_zero`, `hasSum_campbellExp`, `tsum_campbellExp`: complex
  analytic disk convergence for `Complex.exp (∑' k, g (k + 1) * z ^ (k + 1) / (k + 1))`, with
  concrete geometric and polynomial growth corollaries.
* `det_campbellExpMatrix_two` .. `det_campbellExpMatrix_five`, `campbell2DKernel`,
  `det_campbellExpMatrix_2D_one` .. `det_campbellExpMatrix_2D_five`, `campbell2D_coeff_recurrence`,
  `campbell2D_complex_recurrence`: explicit low-degree evaluations and the 2D coefficient
  recurrence.

## Source correspondence

* Section 1 (`\eqref{21.17i}`–`\eqref{21.19i}`), Section 5 (`\eqref{21.17}`–`\eqref{21.20}`), and
  Section 8 (`\eqref{21.11r1}`): `campbellExpMatrix`, `hasSum_campbellExp`, `tsum_campbellExp`,
  `tsum_campbellExp_of_poly_bound`, `tsum_campbellExp_of_geom_bound`.
* Section 5 (2D Taylor expansion and recurrence): `campbell2DKernel`,
  `det_campbellExpMatrix_2D_one` .. `det_campbellExpMatrix_2D_five`, `campbell2D_coeff_recurrence`,
  `campbell2D_complex_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset
open scoped BigOperators Matrix Nat NNReal PowerSeries Topology

/-! ### 1. Campbell's lower-Hessenberg matrix and recurrence -/

section CampbellMatrix

variable {R : Type*} [Ring R]

/-- Campbell's `n × n` lower-Hessenberg coefficient matrix associated to `g : ℕ → R`, with
entries `g (i - j + 1)` on and below the main diagonal (`j ≤ i`), superdiagonal entries
`-(i + 1)` at `(i, i + 1)`, and `0` elsewhere. -/
def campbellExpMatrix (g : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (j : ℕ) ≤ i then g (i - j + 1)
    else if (j : ℕ) = (i : ℕ) + 1 then -((i : R) + 1)
    else 0

/-- Definitional equation for `campbellExpMatrix`. -/
theorem campbellExpMatrix_def (g : ℕ → R) (n : ℕ) :
    campbellExpMatrix g n =
      Matrix.of fun i j : Fin n ↦
        if (j : ℕ) ≤ i then g (i - j + 1)
        else if (j : ℕ) = (i : ℕ) + 1 then -((i : R) + 1)
        else 0 := rfl

/-- Entrywise evaluation of `campbellExpMatrix`. -/
@[simp, grind =]
theorem campbellExpMatrix_apply (g : ℕ → R) {n : ℕ} (i j : Fin n) :
    campbellExpMatrix g n i j =
      if (j : ℕ) ≤ i then g (i - j + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then -((i : R) + 1)
      else 0 := rfl

/-- Transposing `campbellExpMatrix g n` yields `Matrix.hessenbergColMatrix` with upper-triangular
columns `g (j - i + 1)` and subdiagonal `-((j : R) + 1)`. -/
@[simp, grind =]
theorem campbellExpMatrix_transpose (g : ℕ → R) (n : ℕ) :
    (campbellExpMatrix g n)ᵀ =
      Matrix.hessenbergColMatrix (fun j i ↦ g (j - i + 1)) (fun j ↦ (j : R) + 1) n := by
  ext i j
  rw [Matrix.transpose_apply, campbellExpMatrix_apply, Matrix.hessenbergColMatrix_apply]

/-- Leading `k × k` principal submatrix stability for `campbellExpMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_campbellExpMatrix (g : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (campbellExpMatrix g n).submatrix (Fin.castLE h) (Fin.castLE h) = campbellExpMatrix g k := by
  ext i j
  simp

/-- Ring-homomorphism naturality of `campbellExpMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_campbellExpMatrix {S : Type*} [Ring S] (f : R →+* S) (g : ℕ → R) (n : ℕ) :
    (campbellExpMatrix g n).map f = campbellExpMatrix (fun k ↦ f (g k)) n := by
  ext i j
  rw [Matrix.map_apply, campbellExpMatrix_apply, campbellExpMatrix_apply]
  split_ifs <;> simp

/-- Variant of `map_campbellExpMatrix` expressed via `RingHom.mapMatrix`. -/
theorem mapMatrix_campbellExpMatrix {S : Type*} [Ring S] (f : R →+* S) (g : ℕ → R) (n : ℕ) :
    f.mapMatrix (campbellExpMatrix g n) = campbellExpMatrix (fun k ↦ f (g k)) n :=
  map_campbellExpMatrix f g n

end CampbellMatrix

section CampbellMatrixDet

variable {R : Type*} [CommRing R]

/-- Determinant of the `0 × 0` Campbell matrix. -/
theorem det_campbellExpMatrix_zero (g : ℕ → R) : (campbellExpMatrix g 0).det = 1 :=
  Matrix.det_isEmpty

/-- Determinant of the `1 × 1` Campbell matrix. -/
theorem det_campbellExpMatrix_one (g : ℕ → R) : (campbellExpMatrix g 1).det = g 1 := by
  rw [Matrix.det_fin_one, campbellExpMatrix_apply]
  simp

/-- Last-row / transposed-column expansion of `(campbellExpMatrix g (k + 1)).det`. -/
theorem det_campbellExpMatrix_succ (g : ℕ → R) (k : ℕ) :
    (campbellExpMatrix g (k + 1)).det =
      ∑ i ∈ range (k + 1),
        (∏ r ∈ Ico i k, ((r : R) + 1)) * g (k - i + 1) * (campbellExpMatrix g i).det := by
  have hconv : ∀ m, (campbellExpMatrix g m).det =
      (Matrix.hessenbergColMatrix (fun j i ↦ g (j - i + 1)) (fun j ↦ (j : R) + 1) m).det :=
    fun m ↦ by rw [← Matrix.det_transpose, campbellExpMatrix_transpose]
  rw [hconv (k + 1), Matrix.det_hessenbergColMatrix_succ]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hconv i]

private lemma prod_Ico_add_one_mul_factorial {i j : ℕ} (hij : i ≤ j) :
    (∏ r ∈ Ico i j, (r + 1)) * i ! = j ! := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · simp
    · rw [prod_Ico_succ_top (Nat.le_of_lt_succ hij'), mul_right_comm,
        ih (Nat.lt_succ_iff.mp hij'), mul_comm, Nat.factorial_succ]

/-- **Recurrence recovery for `campbellExpMatrix` (unnormalized).** Over any commutative ring `R`,
if `c : ℕ → R` satisfies `(m + 1) * c (m + 1) = ∑ i ∈ range (m + 1), g (m - i + 1) * c i` for all
`m < n`, then `(campbellExpMatrix g n).det * c 0 = n! * c n`. -/
theorem det_campbellExpMatrix_mul_eq_of_rec {g c : ℕ → R} {n : ℕ}
    (hrec : ∀ m < n, (m + 1 : R) * c (m + 1) = ∑ i ∈ range (m + 1), g (m - i + 1) * c i) :
    (campbellExpMatrix g n).det * c 0 = (n ! : R) * c n := by
  let u : ℕ → R := fun k ↦ (k ! : R) * c k
  have hu0 : u 0 = c 0 := by simp [u]
  rw [← hu0, ← Matrix.det_transpose, campbellExpMatrix_transpose]
  refine Matrix.det_hessenbergColMatrix_eq_of_rec fun j hj ↦ ?_
  have hcast : ∀ i ∈ range (j + 1),
      (∏ r ∈ Ico i j, ((r : R) + 1)) * (i ! : R) = (j ! : R) := by
    intro i hi
    have hnat := congrArg (Nat.cast (R := R))
      (prod_Ico_add_one_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    simpa [Nat.cast_prod] using hnat
  calc
    u (j + 1) = ((j + 1)! : R) * c (j + 1) := rfl
    _ = (j ! : R) * ((j + 1 : R) * c (j + 1)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring
    _ = (j ! : R) * ∑ i ∈ range (j + 1), g (j - i + 1) * c i := by rw [hrec j hj]
    _ = ∑ i ∈ range (j + 1), (j ! : R) * (g (j - i + 1) * c i) := mul_sum _ _ _
    _ = ∑ i ∈ range (j + 1), (∏ r ∈ Ico i j, ((r : R) + 1)) * g (j - i + 1) * u i := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← hcast i hi]
      simp only [u]
      ring

/-- **Recurrence recovery for `campbellExpMatrix` (normalized `c 0 = 1`).** Over any commutative
ring `R`, if `c 0 = 1` and `(m + 1) * c (m + 1) = ∑ i ∈ range (m + 1), g (m - i + 1) * c i` for
all `m < n`, then `(campbellExpMatrix g n).det = n! * c n`. -/
theorem det_campbellExpMatrix_eq_of_rec_one {g c : ℕ → R} {n : ℕ} (h0 : c 0 = 1)
    (hrec : ∀ m < n, (m + 1 : R) * c (m + 1) = ∑ i ∈ range (m + 1), g (m - i + 1) * c i) :
    (campbellExpMatrix g n).det = (n ! : R) * c n := by
  simpa [h0] using det_campbellExpMatrix_mul_eq_of_rec hrec

end CampbellMatrixDet

/-! ### 2. Formal power series identity -/

section PowerSeriesGeneric

variable {R : Type*} [CommRing R]

/-- Any formal power series `F` over a commutative ring `R` satisfying `constantCoeff F = 1` and
`d⁄dX F = (∑ n, g (n + 1) X^n) * F` has coefficients obeying `n! * coeff n F = det M_n(g)`. -/
theorem det_campbellExpMatrix_eq_factorial_mul_coeff_of_derivative_eq {g : ℕ → R}
    {F : PowerSeries R} (h0 : PowerSeries.constantCoeff F = 1)
    (hderiv : d⁄dX F = (PowerSeries.mk fun n ↦ g (n + 1)) * F) (n : ℕ) :
    (campbellExpMatrix g n).det = (n ! : R) * PowerSeries.coeff n F := by
  refine det_campbellExpMatrix_eq_of_rec_one (c := fun k ↦ PowerSeries.coeff k F)
    (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0) fun m _ ↦ ?_
  have hm := congrArg (PowerSeries.coeff m) hderiv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hm
  simp only [PowerSeries.coeff_mk] at hm
  rw [mul_comm ((m : R) + 1), hm, ← Finset.sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hsub : m + 1 - 1 - i = m - i := by omega
  have hsub' : m - (m - i) = i := Nat.sub_sub_self him
  simp only [hsub, hsub']

end PowerSeriesGeneric

section PowerSeriesRational

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal logarithmic series `∑_{k ≥ 1} g k * X^k / k` in `PowerSeries R`. -/
noncomputable def campbellLogSeries (g : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else (n : ℚ)⁻¹ • g n

/-- Definitional equation for `campbellLogSeries`. -/
theorem campbellLogSeries_def (g : ℕ → R) :
    campbellLogSeries g = PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else (n : ℚ)⁻¹ • g n :=
  rfl

/-- Coefficient formula for `campbellLogSeries`. -/
@[simp]
theorem coeff_campbellLogSeries (g : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (campbellLogSeries g) = if n = 0 then (0 : R) else (n : ℚ)⁻¹ • g n :=
  PowerSeries.coeff_mk _ _

/-- `campbellLogSeries` has zero constant term. -/
@[simp]
theorem constantCoeff_campbellLogSeries (g : ℕ → R) :
    PowerSeries.constantCoeff (campbellLogSeries g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_campbellLogSeries]
  simp

/-- Equivalence between `campbellLogSeries` and `PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • g n`. -/
theorem campbellLogSeries_eq_mk (g : ℕ → R) :
    campbellLogSeries g = PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • g n := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- The formal exponential series `(PowerSeries.exp R).subst (campbellLogSeries g)`. -/
noncomputable def campbellExpSeries (g : ℕ → R) : PowerSeries R :=
  (PowerSeries.exp R).subst (campbellLogSeries g)

/-- Definitional equation for `campbellExpSeries`. -/
theorem campbellExpSeries_def (g : ℕ → R) :
    campbellExpSeries g = (PowerSeries.exp R).subst (campbellLogSeries g) := rfl

/-- `campbellExpSeries` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_campbellExpSeries (g : ℕ → R) :
    PowerSeries.constantCoeff (campbellExpSeries g) = 1 :=
  PowerSeries.constantCoeff_subst_exp (constantCoeff_campbellLogSeries g)

/-- Logarithmic differential equation `d⁄dX F = (∑ n, g (n + 1) X^n) * F` for
`F = campbellExpSeries g`. -/
theorem derivative_campbellExpSeries (g : ℕ → R) :
    d⁄dX (campbellExpSeries g) =
      (PowerSeries.mk fun n ↦ g (n + 1)) * campbellExpSeries g := by
  have hlog : PowerSeries.logOf (campbellExpSeries g) = campbellLogSeries g :=
    PowerSeries.logOf_subst_exp (constantCoeff_campbellLogSeries g)
  have hderiv : PowerSeries.logDeriv (campbellExpSeries g) = PowerSeries.mk fun n ↦ g (n + 1) := by
    rw [PowerSeries.logDeriv_def, hlog, campbellLogSeries_eq_mk, PowerSeries.derivative_mk_inv_smul]
  rw [← PowerSeries.logDeriv_mul (campbellExpSeries g) (constantCoeff_campbellExpSeries g), hderiv]

/-- Factorial-scaled coefficient identity `n! * coeff n (campbellExpSeries g) = det M_n(g)`. -/
theorem factorial_mul_coeff_campbellExpSeries (g : ℕ → R) (n : ℕ) :
    (n ! : R) * PowerSeries.coeff n (campbellExpSeries g) = (campbellExpMatrix g n).det :=
  (det_campbellExpMatrix_eq_factorial_mul_coeff_of_derivative_eq
    (constantCoeff_campbellExpSeries g) (derivative_campbellExpSeries g) n).symm

/-- Exact Taylor coefficient identity
`coeff n (campbellExpSeries g) = (n! : ℚ)⁻¹ • (campbellExpMatrix g n).det`. -/
@[simp]
theorem coeff_campbellExpSeries (g : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (campbellExpSeries g) = (n ! : ℚ)⁻¹ • (campbellExpMatrix g n).det := by
  have h := congrArg (fun x : R ↦ (n ! : ℚ)⁻¹ • x) (factorial_mul_coeff_campbellExpSeries g n)
  have hfac : (n ! : ℚ)⁻¹ • ((n ! : R) * PowerSeries.coeff n (campbellExpSeries g)) =
      PowerSeries.coeff n (campbellExpSeries g) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
  rw [hfac] at h
  exact h

/-- Explicit `PowerSeries.mk` presentation of `campbellExpSeries g`. -/
theorem campbellExpSeries_eq_mk (g : ℕ → R) :
    campbellExpSeries g =
      PowerSeries.mk fun n ↦ (n ! : ℚ)⁻¹ • (campbellExpMatrix g n).det := by
  ext n
  simp

end PowerSeriesRational

/-! ### 3. Analytic complex disk identity -/

section AnalyticComplex

/-- The complex logarithmic power series function `∑_{k ≥ 0} g (k + 1) z^{k+1} / (k + 1)`. -/
noncomputable def campbellLogFn (g : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)

/-- Definitional equation for `campbellLogFn`. -/
theorem campbellLogFn_def (g : ℕ → ℂ) (z : ℂ) :
    campbellLogFn g z = ∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ) := rfl

/-- Evaluation of `campbellLogFn g` at `0`. -/
@[simp]
theorem campbellLogFn_zero (g : ℕ → ℂ) : campbellLogFn g 0 = 0 := by
  simp [campbellLogFn]

/-- Norm-comparison summability of the terms defining `campbellLogFn g z`. -/
theorem summable_campbellLogFn_term {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1)))
    {z : ℂ} (hz : ‖z‖ < r) :
    Summable (fun k : ℕ ↦ g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) := by
  refine Summable.of_norm_bounded (hsum ‖z‖ (norm_nonneg z) hz) fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    ‖g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)‖
        = ‖g (k + 1)‖ * ‖z‖ ^ (k + 1) / ((k : ℝ) + 1) := by
          rw [norm_div, norm_mul, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_succ]
    _ ≤ ‖g (k + 1)‖ * ‖z‖ ^ (k + 1) := div_le_self (by positivity) hk1

private noncomputable def campbellTermSeries (g : ℕ → ℂ) (k : ℕ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun m ↦
    if m = k + 1 then g (k + 1) / (k + 1 : ℂ) else 0

private lemma campbellTermSeries_hasFPowerSeriesOnBall (g : ℕ → ℂ) (k : ℕ) {R : ℝ≥0}
    (hR : 0 < R) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))
      (campbellTermSeries g k) 0 R := by
  refine ⟨?_, ENNReal.coe_pos.mpr hR, fun {y} _ ↦ ?_⟩
  · refine (campbellTermSeries g k).le_radius_of_summable (r := R) ?_
    refine summable_of_ne_finset_zero (s := {k + 1}) fun m hm ↦ ?_
    have hmk : m ≠ k + 1 := by simpa using hm
    simp [campbellTermSeries, hmk]
  · simp only [zero_add]
    have hs := hasSum_single (k + 1) (f := fun m ↦ campbellTermSeries g k m fun _ ↦ y)
      fun m hm ↦ by simp [campbellTermSeries, hm]
    convert hs using 1
    simp only [campbellTermSeries, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      smul_eq_mul]
    ring

private lemma complex_hasSum_congr {a₁ a₂ : AddCommMonoid ℂ}
    (hzero : @Zero.zero ℂ a₁.toZero = @Zero.zero ℂ a₂.toZero)
    (hadd : ∀ x y : ℂ, @HAdd.hAdd ℂ ℂ ℂ (@instHAdd ℂ a₁.toAdd) x y =
      @HAdd.hAdd ℂ ℂ ℂ (@instHAdd ℂ a₂.toAdd) x y)
    {f : ℕ → ℂ} {s : ℂ} {L : SummationFilter ℕ}
    (h : @HasSum ℂ ℕ a₁ inferInstance f s L) :
    @HasSum ℂ ℕ a₂ inferInstance f s L := by
  have hsum : (fun t : Finset ℕ ↦ @Finset.sum ℕ ℂ a₁ t f) =
      (fun t : Finset ℕ ↦ @Finset.sum ℕ ℂ a₂ t f) := by
    ext t
    exact @Finset.sum_hom_rel ℕ ℂ ℂ a₁ a₂ Eq f f t hzero fun _ _ _ hbc ↦ by rw [hbc, hadd]
  have h' : Filter.Tendsto (fun t : Finset ℕ ↦ @Finset.sum ℕ ℂ a₁ t f) L.filter (𝓝 s) := h
  rw [hsum] at h'
  exact h'

/-- `campbellLogFn g` admits its explicit scalar Taylor power series on every subdisk `R < r`. -/
theorem hasFPowerSeriesOnBall_campbellLogFn {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1)))
    {R : ℝ≥0} (hR₀ : 0 < R) (hRr : (R : ℝ) < r) :
    HasFPowerSeriesOnBall (campbellLogFn g)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ if m = 0 then 0 else g m / (m : ℂ))
      0 R := by
  let emb : ℕ → ℕ × ℕ := fun k ↦ (k + 1, k)
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ by simpa [emb] using h
  have hdouble : Summable fun ki : ℕ × ℕ ↦ ‖campbellTermSeries g ki.2 ki.1‖ * (R : ℝ) ^ ki.1 := by
    rw [← hemb_inj.summable_iff fun mn hmn ↦ ?_]
    · refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg R.2 _))
        (fun k ↦ ?_) (hsum R R.2 hRr)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [Function.comp_apply, emb, campbellTermSeries,
        FormalMultilinearSeries.ofScalars_norm, ↓reduceIte, norm_div]
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hk1) (pow_nonneg R.2 _)
    · have hne : mn.1 ≠ mn.2 + 1 := fun heq ↦ hmn ⟨mn.2, Prod.ext heq.symm rfl⟩
      simp [campbellTermSeries, hne]
  have htsum := @TauCeti.hasFPowerSeriesOnBall_tsum ℂ _ ℂ _ NormedField.toNormedSpace ℂ _
    NormedField.toNormedSpace _ ℕ (fun k z ↦ g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))
    (campbellTermSeries g) 0 R hR₀ (fun k ↦ by
      convert campbellTermSeries_hasFPowerSeriesOnBall g k hR₀) hdouble
  have hp_eq : (fun m : ℕ ↦ ∑' k : ℕ, campbellTermSeries g k m) =
      FormalMultilinearSeries.ofScalars ℂ
        fun m ↦ if m = 0 then 0 else g m / (m : ℂ) := by
    funext m
    cases m with
    | zero => simp [campbellTermSeries]
    | succ m =>
      rw [tsum_eq_single m fun k hk ↦ by simp [campbellTermSeries, hk.symm]]
      simp [campbellTermSeries, FormalMultilinearSeries.ofScalars]
  rw [hp_eq] at htsum
  refine ⟨htsum.r_le, htsum.r_pos, fun {y} hy ↦ ?_⟩
  have hy_norm : ‖0 + y‖ < r := by
    have hy' : ‖y‖₊ < R := by
      simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
        ENNReal.coe_lt_coe] using hy
    have hlt : (‖y‖₊ : ℝ) < (R : ℝ) := by exact_mod_cast hy'
    simpa only [zero_add, coe_nnNorm] using hlt.trans hRr
  have hysum : HasSum (fun k : ℕ ↦ g (k + 1) * (0 + y) ^ (k + 1) / (k + 1 : ℂ))
      (campbellLogFn g (0 + y)) :=
    (summable_campbellLogFn_term hsum hy_norm).hasSum
  have hysum' : @HasSum ℂ ℕ
      (@AddCommGroup.toAddCommMonoid ℂ Complex.instNormedAddCommGroup.toAddCommGroup)
      inferInstance (fun k : ℕ ↦ g (k + 1) * (0 + y) ^ (k + 1) / (k + 1 : ℂ))
      (campbellLogFn g (0 + y)) (SummationFilter.unconditional ℕ) :=
    complex_hasSum_congr rfl (fun _ _ ↦ rfl) hysum
  have htsum_y := htsum.hasSum hy
  rw [← hysum'.tsum_eq]
  exact complex_hasSum_congr rfl (fun _ _ ↦ rfl) htsum_y

/-- `campbellLogFn g` is complex analytic on `Metric.ball 0 r`. -/
theorem analyticOnNhd_campbellLogFn {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    AnalyticOnNhd ℂ (campbellLogFn g) (Metric.ball 0 r) := by
  intro z hz
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨R, hR₀, hRlt⟩ := exists_between hzr
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hR₀
  lift R to NNReal using hRpos.le
  have hfps := hasFPowerSeriesOnBall_campbellLogFn hsum hRpos hRlt
  refine hfps.analyticAt_of_mem ?_
  simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hR₀

/-- `campbellLogFn g` is complex differentiable on `Metric.ball 0 r`. -/
theorem differentiableOn_campbellLogFn {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    DifferentiableOn ℂ (campbellLogFn g) (Metric.ball 0 r) :=
  (analyticOnNhd_campbellLogFn hsum).differentiableOn

/-- `fun z ↦ Complex.exp (campbellLogFn g z)` is complex analytic on `Metric.ball 0 r`. -/
theorem analyticOnNhd_exp_campbellLogFn {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    AnalyticOnNhd ℂ (fun z ↦ Complex.exp (campbellLogFn g z)) (Metric.ball 0 r) :=
  (analyticOnNhd_campbellLogFn hsum).cexp

/-- `fun z ↦ Complex.exp (campbellLogFn g z)` is complex differentiable on `Metric.ball 0 r`. -/
theorem differentiableOn_exp_campbellLogFn {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    DifferentiableOn ℂ (fun z ↦ Complex.exp (campbellLogFn g z)) (Metric.ball 0 r) :=
  (analyticOnNhd_exp_campbellLogFn hsum).differentiableOn

private lemma coeff_taylorSeries_eq_iteratedDeriv_div_factorial {h : ℂ → ℂ} {a : ℂ}
    (hh : AnalyticAt ℂ h a) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries h a) = iteratedDeriv n h a / (n ! : ℂ) := by
  rw [hh.hasFPowerSeriesAt.coeff_taylorSeries n, FormalMultilinearSeries.coeff_ofScalars]

private lemma taylorSeries_deriv_eq_derivative_taylorSeries {h : ℂ → ℂ} {a : ℂ}
    (hh : AnalyticAt ℂ h a) :
    TauCeti.taylorSeries (deriv h) a = d⁄dX (TauCeti.taylorSeries h a) := by
  ext n
  rw [coeff_taylorSeries_eq_iteratedDeriv_div_factorial hh.deriv n, PowerSeries.coeff_derivative,
    coeff_taylorSeries_eq_iteratedDeriv_div_factorial hh (n + 1), iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hfac : ((n ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hfac, hn1]

/-- The formal Taylor series of `campbellLogFn g` at `0` coincides with `campbellLogSeries g`. -/
theorem taylorSeries_campbellLogFn_zero {g : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    TauCeti.taylorSeries (campbellLogFn g) 0 = campbellLogSeries g := by
  obtain ⟨R, hR₀, hRr⟩ := exists_between hr
  lift R to NNReal using hR₀.le
  have hfps := (hasFPowerSeriesOnBall_campbellLogFn hsum hR₀ hRr).hasFPowerSeriesAt
  ext n
  rw [hfps.coeff_taylorSeries n, FormalMultilinearSeries.coeff_ofScalars, coeff_campbellLogSeries]
  cases n with
  | zero => simp
  | succ n =>
    simp [Algebra.smul_def, div_eq_inv_mul]

/-- The formal Taylor series of `fun z ↦ Complex.exp (campbellLogFn g z)` at `0` coincides with
`campbellExpSeries g`. -/
theorem taylorSeries_exp_campbellLogFn_zero {g : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    TauCeti.taylorSeries (fun z ↦ Complex.exp (campbellLogFn g z)) 0 = campbellExpSeries g := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (campbellLogFn g z)
  have hL0 : AnalyticAt ℂ (campbellLogFn g) 0 :=
    analyticOnNhd_campbellLogFn hsum 0 (Metric.mem_ball_self hr)
  have hf0 : AnalyticAt ℂ f 0 := hL0.cexp
  have hderiv_eq : deriv f =ᶠ[𝓝 (0 : ℂ)] (deriv (campbellLogFn g) * f) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    have hLz : DifferentiableAt ℂ (campbellLogFn g) z :=
      (analyticOnNhd_campbellLogFn hsum z hz).differentiableAt
    simp only [f, Pi.mul_apply, deriv_cexp hLz, mul_comm]
  have hode : d⁄dX (TauCeti.taylorSeries f 0) =
      (PowerSeries.mk fun n ↦ g (n + 1)) * TauCeti.taylorSeries f 0 := by
    rw [← taylorSeries_deriv_eq_derivative_taylorSeries hf0, TauCeti.taylorSeries_congr hderiv_eq,
      TauCeti.taylorSeries_mul hL0.deriv hf0, taylorSeries_deriv_eq_derivative_taylorSeries hL0,
      taylorSeries_campbellLogFn_zero hr hsum, campbellLogSeries_eq_mk,
      PowerSeries.derivative_mk_inv_smul]
  have hc1 : PowerSeries.constantCoeff (TauCeti.taylorSeries f 0) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_taylorSeries_eq_iteratedDeriv_div_factorial hf0 0]
    simp [f]
  have hlog : PowerSeries.logOf (TauCeti.taylorSeries f 0) = campbellLogSeries g := by
    rw [campbellLogSeries_eq_mk, PowerSeries.logOf_eq_mk_iff hc1]
    exact hode.symm
  rw [campbellExpSeries_def, ← hlog, PowerSeries.subst_exp_logOf hc1]

/-- The `n`-th iterated derivative at `0` of `fun z ↦ Complex.exp (campbellLogFn g z)` equals
`(campbellExpMatrix g n).det`. -/
theorem iteratedDeriv_exp_campbellLogFn_zero {g : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1)))
    (n : ℕ) :
    iteratedDeriv n (fun z ↦ Complex.exp (campbellLogFn g z)) 0 = (campbellExpMatrix g n).det := by
  have hf0 : AnalyticAt ℂ (fun z ↦ Complex.exp (campbellLogFn g z)) 0 :=
    analyticOnNhd_exp_campbellLogFn hsum 0 (Metric.mem_ball_self hr)
  have hcoeff := coeff_taylorSeries_eq_iteratedDeriv_div_factorial hf0 n
  rw [taylorSeries_exp_campbellLogFn_zero hr hsum, coeff_campbellExpSeries] at hcoeff
  have hfac : ((n ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (fun x : ℂ ↦ (n ! : ℂ) * x) hcoeff
  rw [mul_div_cancel₀ _ hfac, Algebra.smul_def, map_inv₀, map_natCast, ← mul_assoc,
    mul_inv_cancel₀ hfac, one_mul] at hmul
  exact hmul.symm

/-- Analyticity of `fun z ↦ Complex.exp (∑' k, g (k + 1) * z ^ (k + 1) / (k + 1))` on
`Metric.ball 0 r`. -/
theorem analyticOnNhd_exp_tsum_campbell {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    AnalyticOnNhd ℂ
      (fun z ↦ Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)))
      (Metric.ball 0 r) :=
  analyticOnNhd_exp_campbellLogFn hsum

/-- Complex differentiability of `fun z ↦ Complex.exp (∑' k, g (k + 1) * z ^ (k + 1) / (k + 1))`
on `Metric.ball 0 r`. -/
theorem differentiableOn_exp_tsum_campbell {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1))) :
    DifferentiableOn ℂ
      (fun z ↦ Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)))
      (Metric.ball 0 r) :=
  differentiableOn_exp_campbellLogFn hsum

/-- Iterated derivative at `0` of `fun z ↦ Complex.exp (∑' k, g (k + 1) * z ^ (k + 1) / (k + 1))`
equals `(campbellExpMatrix g n).det`. -/
theorem iteratedDeriv_exp_tsum_campbell_zero {g : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1)))
    (n : ℕ) :
    iteratedDeriv n (fun z ↦ Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))) 0 =
      (campbellExpMatrix g n).det :=
  iteratedDeriv_exp_campbellLogFn_zero hr hsum n

/-- **Campbell's determinant Taylor-series formula (`HasSum` form).** Under normal convergence of
`∑ ‖g (k + 1)‖ * ρ ^ (k + 1)` on `[0, r)`, for every `z : ℂ` with `‖z‖ < r`,
`∑_{n=0}^∞ (campbellExpMatrix g n).det / n! * z^n` converges to
`Complex.exp (∑' k, g (k + 1) * z ^ (k + 1) / (k + 1))`. -/
theorem hasSum_campbellExp {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1)))
    {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n)
      (Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))) := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz
  have hdiff := differentiableOn_exp_campbellLogFn hsum
  have hzball : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hs := Complex.hasSum_taylorSeries_on_ball hdiff hzball
  refine hs.congr_fun fun n ↦ ?_
  rw [iteratedDeriv_exp_campbellLogFn_zero hr hsum n, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- **Campbell's determinant Taylor-series formula (`tsum` form).** Under normal convergence on
`[0, r)`, for every `z : ℂ` with `‖z‖ < r`, `∑' n, (campbellExpMatrix g n).det / n! * z^n`
equals `Complex.exp (∑' k, g (k + 1) * z ^ (k + 1) / (k + 1))`. -/
theorem tsum_campbellExp {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1)))
    {z : ℂ} (hz : ‖z‖ < r) :
    ∑' n : ℕ, (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n =
      Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) :=
  (hasSum_campbellExp hsum hz).tsum_eq

/-- Variant of `hasSum_campbellExp` assuming norm-summability on `{z : ℂ | ‖z‖ < r}`. -/
theorem hasSum_campbellExp_of_norm {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ w : ℂ, ‖w‖ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ‖w‖ ^ (k + 1)))
    {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n)
      (Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))) :=
  hasSum_campbellExp (fun ρ hρ0 hρr ↦ by
    simpa [Complex.norm_real, abs_of_nonneg hρ0] using
      hsum (ρ : ℂ) (by simpa [Complex.norm_real, abs_of_nonneg hρ0] using hρr)) hz

/-- Variant of `tsum_campbellExp` assuming norm-summability on `{z : ℂ | ‖z‖ < r}`. -/
theorem tsum_campbellExp_of_norm {g : ℕ → ℂ} {r : ℝ}
    (hsum : ∀ w : ℂ, ‖w‖ < r → Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ‖w‖ ^ (k + 1)))
    {z : ℂ} (hz : ‖z‖ < r) :
    ∑' n : ℕ, (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n =
      Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) :=
  (hasSum_campbellExp_of_norm hsum hz).tsum_eq

private lemma summable_of_norm_le_poly_mul_pow {g : ℕ → ℂ} {C B : ℝ} {d : ℕ} (hB : 0 < B)
    (hg : ∀ k : ℕ, ‖g (k + 1)‖ ≤ C * ((k : ℝ) + 1) ^ d * B ^ (k + 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < B⁻¹) :
    Summable (fun k : ℕ ↦ ‖g (k + 1)‖ * ρ ^ (k + 1)) := by
  have hBρ0 : 0 ≤ B * ρ := mul_nonneg hB.le hρ0
  have hBρ1 : B * ρ < 1 := by
    calc
      B * ρ < B * B⁻¹ := mul_lt_mul_of_pos_left hρ hB
      _ = 1 := mul_inv_cancel₀ hB.ne'
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * (B * ρ) ^ n) := by
    have hs := summable_norm_pow_mul_geometric_of_norm_lt_one d
      (r := B * ρ) (by rw [Real.norm_of_nonneg hBρ0]; exact hBρ1)
    refine hs.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) d) (pow_nonneg hBρ0 n))]
  have hshift : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ d * (B * ρ) ^ (k + 1)) := by
    simpa [Function.comp_def, Nat.cast_succ] using hbase.comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hshift.mul_left C)
  calc
    ‖g (k + 1)‖ * ρ ^ (k + 1) ≤ (C * ((k : ℝ) + 1) ^ d * B ^ (k + 1)) * ρ ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (hg k) (by positivity)
    _ = C * (((k : ℝ) + 1) ^ d * (B * ρ) ^ (k + 1)) := by
      rw [mul_pow]; ring

/-- Easy-to-apply `HasSum` corollary for coefficients satisfying a polynomial-times-geometric bound
`‖g (k + 1)‖ ≤ C * (k + 1)^d * B^(k + 1)` on the disk `‖z‖ < B⁻¹`. -/
theorem hasSum_campbellExp_of_poly_mul_pow_bound {g : ℕ → ℂ} {C B : ℝ} {d : ℕ} (hB : 0 < B)
    (hg : ∀ k : ℕ, ‖g (k + 1)‖ ≤ C * ((k : ℝ) + 1) ^ d * B ^ (k + 1))
    {z : ℂ} (hz : ‖z‖ < B⁻¹) :
    HasSum (fun n : ℕ ↦ (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n)
      (Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))) :=
  hasSum_campbellExp (fun _ hρ0 hρ ↦ summable_of_norm_le_poly_mul_pow hB hg hρ0 hρ) hz

/-- Easy-to-apply `tsum` corollary for coefficients satisfying
`‖g (k + 1)‖ ≤ C * (k + 1)^d * B^(k + 1)` on the disk `‖z‖ < B⁻¹`. -/
theorem tsum_campbellExp_of_poly_mul_pow_bound {g : ℕ → ℂ} {C B : ℝ} {d : ℕ} (hB : 0 < B)
    (hg : ∀ k : ℕ, ‖g (k + 1)‖ ≤ C * ((k : ℝ) + 1) ^ d * B ^ (k + 1))
    {z : ℂ} (hz : ‖z‖ < B⁻¹) :
    ∑' n : ℕ, (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n =
      Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) :=
  (hasSum_campbellExp_of_poly_mul_pow_bound hB hg hz).tsum_eq

/-- Easy-to-apply `HasSum` corollary for coefficients satisfying a geometric bound
`‖g (k + 1)‖ ≤ C * B^(k + 1)` on the disk `‖z‖ < B⁻¹`. -/
theorem hasSum_campbellExp_of_geom_bound {g : ℕ → ℂ} {C B : ℝ} (hB : 0 < B)
    (hg : ∀ k : ℕ, ‖g (k + 1)‖ ≤ C * B ^ (k + 1)) {z : ℂ} (hz : ‖z‖ < B⁻¹) :
    HasSum (fun n : ℕ ↦ (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n)
      (Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))) :=
  hasSum_campbellExp_of_poly_mul_pow_bound hB (d := 0) (fun k ↦ by simpa using hg k) hz

/-- Easy-to-apply `tsum` corollary for coefficients satisfying a geometric bound
`‖g (k + 1)‖ ≤ C * B^(k + 1)` on the disk `‖z‖ < B⁻¹`. -/
theorem tsum_campbellExp_of_geom_bound {g : ℕ → ℂ} {C B : ℝ} (hB : 0 < B)
    (hg : ∀ k : ℕ, ‖g (k + 1)‖ ≤ C * B ^ (k + 1)) {z : ℂ} (hz : ‖z‖ < B⁻¹) :
    ∑' n : ℕ, (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n =
      Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) :=
  (hasSum_campbellExp_of_geom_bound hB hg hz).tsum_eq

/-- Easy-to-apply `HasSum` corollary for coefficients satisfying a polynomial growth bound
`‖g (k + 1)‖ ≤ C * (k + 1)^d` on the unit disk `‖z‖ < 1`. -/
theorem hasSum_campbellExp_of_poly_bound {g : ℕ → ℂ} {C : ℝ} {d : ℕ}
    (hg : ∀ k : ℕ, ‖g (k + 1)‖ ≤ C * ((k : ℝ) + 1) ^ d) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n)
      (Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ))) :=
  hasSum_campbellExp_of_poly_mul_pow_bound one_pos (fun k ↦ by simpa using hg k) (by simpa using hz)

/-- Easy-to-apply `tsum` corollary for coefficients satisfying a polynomial growth bound
`‖g (k + 1)‖ ≤ C * (k + 1)^d` on the unit disk `‖z‖ < 1`. -/
theorem tsum_campbellExp_of_poly_bound {g : ℕ → ℂ} {C : ℝ} {d : ℕ}
    (hg : ∀ k : ℕ, ‖g (k + 1)‖ ≤ C * ((k : ℝ) + 1) ^ d) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (campbellExpMatrix g n).det / (n ! : ℂ) * z ^ n =
      Complex.exp (∑' k : ℕ, g (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) :=
  (hasSum_campbellExp_of_poly_bound hg hz).tsum_eq

end AnalyticComplex

/-! ### 4. Small matrix evaluations and Campbell's 2D kernel recurrence -/

section SmallEvaluations

variable {R : Type*} [CommRing R]

/-- Explicit determinant of the `2 × 2` Campbell matrix. -/
theorem det_campbellExpMatrix_two (g : ℕ → R) :
    (campbellExpMatrix g 2).det = g 1 ^ 2 + g 2 := by
  rw [det_campbellExpMatrix_succ g 1, sum_range_succ, sum_range_one]
  simp
  ring

/-- Explicit determinant of the `3 × 3` Campbell matrix. -/
theorem det_campbellExpMatrix_three (g : ℕ → R) :
    (campbellExpMatrix g 3).det = g 1 ^ 3 + 3 * g 1 * g 2 + 2 * g 3 := by
  rw [det_campbellExpMatrix_succ g 2, sum_range_succ, sum_range_succ, sum_range_one]
  simp [det_campbellExpMatrix_two, Nat.Ico_succ_singleton]
  ring

/-- Explicit determinant of the `4 × 4` Campbell matrix. -/
theorem det_campbellExpMatrix_four (g : ℕ → R) :
    (campbellExpMatrix g 4).det =
      g 1 ^ 4 + 6 * g 1 ^ 2 * g 2 + 3 * g 2 ^ 2 + 8 * g 1 * g 3 + 6 * g 4 := by
  rw [det_campbellExpMatrix_succ g 3, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  simp [det_campbellExpMatrix_two, det_campbellExpMatrix_three, Finset.prod_Ico_succ_top]
  ring

/-- Explicit determinant of the `5 × 5` Campbell matrix. -/
theorem det_campbellExpMatrix_five (g : ℕ → R) :
    (campbellExpMatrix g 5).det =
      g 1 ^ 5 + 10 * g 1 ^ 3 * g 2 + 15 * g 1 * g 2 ^ 2 + 20 * g 1 ^ 2 * g 3 +
        20 * g 2 * g 3 + 30 * g 1 * g 4 + 24 * g 5 := by
  rw [det_campbellExpMatrix_succ g 4, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_one]
  simp [det_campbellExpMatrix_two, det_campbellExpMatrix_three, det_campbellExpMatrix_four,
    Finset.prod_Ico_succ_top]
  ring

end SmallEvaluations

section Kernel2D

variable {R : Type*} [Ring R]

/-- Campbell's 2D kernel `∑_{j < k} y^j`, agreeing everywhere (including at `y = 1`) with the
analytic continuation of `(1 - y^k) / (1 - y)` for `k ≥ 1`, and equal to `0` at `k = 0`. -/
def campbell2DKernel (y : R) (k : ℕ) : R :=
  if k = 0 then 0 else ∑ j ∈ range k, y ^ j

/-- Definitional equation for `campbell2DKernel`. -/
theorem campbell2DKernel_def (y : R) (k : ℕ) :
    campbell2DKernel y k = if k = 0 then 0 else ∑ j ∈ range k, y ^ j := rfl

/-- Evaluation of `campbell2DKernel` at `0`. -/
@[simp, grind =]
theorem campbell2DKernel_zero (y : R) : campbell2DKernel y 0 = 0 := by simp [campbell2DKernel]

/-- Evaluation of `campbell2DKernel` at `k + 1`. -/
@[simp, grind =]
theorem campbell2DKernel_succ (y : R) (k : ℕ) :
    campbell2DKernel y (k + 1) = ∑ j ∈ range (k + 1), y ^ j := rfl

/-- For every `k : ℕ`, `campbell2DKernel y k` equals `∑ j ∈ range k, y ^ j`. -/
theorem campbell2DKernel_eq_sum (y : R) (k : ℕ) :
    campbell2DKernel y k = ∑ j ∈ range k, y ^ j := by
  cases k <;> simp

/-- Specialization of `campbell2DKernel` at `y = 1`. -/
@[simp]
theorem campbell2DKernel_one (k : ℕ) : campbell2DKernel (1 : R) k = (k : R) := by
  simp [campbell2DKernel_eq_sum]

/-- Geometric-sum identity `(1 - y) * campbell2DKernel y k = 1 - y^k`, valid over any ring. -/
theorem one_sub_mul_campbell2DKernel (y : R) (k : ℕ) :
    (1 - y) * campbell2DKernel y k = 1 - y ^ k := by
  rw [campbell2DKernel_eq_sum]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

/-- Right-multiplication geometric-sum identity `campbell2DKernel y k * (1 - y) = 1 - y^k`. -/
theorem campbell2DKernel_mul_one_sub (y : R) (k : ℕ) :
    campbell2DKernel y k * (1 - y) = 1 - y ^ k := by
  rw [campbell2DKernel_eq_sum]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]
    noncomm_ring

/-- Quotient representation `campbell2DKernel y k = (1 - y^k) / (1 - y)` for `y ≠ 1` over any
division ring. -/
theorem campbell2DKernel_eq_div {K : Type*} [DivisionRing K] {y : K} (hy : y ≠ 1) (k : ℕ) :
    campbell2DKernel y k = (1 - y ^ k) / (1 - y) := by
  rw [eq_div_iff (sub_ne_zero.mpr hy.symm), campbell2DKernel_mul_one_sub]

end Kernel2D

section Kernel2DEval

variable {R : Type*} [CommRing R]

/-- Determinant of the `0 × 0` Campbell 2D matrix. -/
theorem det_campbellExpMatrix_2D_zero (y : R) :
    (campbellExpMatrix (campbell2DKernel y) 0).det = 1 :=
  det_campbellExpMatrix_zero _

/-- Determinant of the `1 × 1` Campbell 2D matrix. -/
theorem det_campbellExpMatrix_2D_one (y : R) :
    (campbellExpMatrix (campbell2DKernel y) 1).det = 1 := by
  simp

/-- Determinant of the `2 × 2` Campbell 2D matrix (`y + 2`). -/
theorem det_campbellExpMatrix_2D_two (y : R) :
    (campbellExpMatrix (campbell2DKernel y) 2).det = y + 2 := by
  rw [det_campbellExpMatrix_two]
  simp [sum_range_succ]
  ring

/-- Determinant of the `3 × 3` Campbell 2D matrix (`2 y^2 + 5 y + 6`). -/
theorem det_campbellExpMatrix_2D_three (y : R) :
    (campbellExpMatrix (campbell2DKernel y) 3).det = 2 * y ^ 2 + 5 * y + 6 := by
  rw [det_campbellExpMatrix_three]
  simp [sum_range_succ]
  ring

/-- Determinant of the `4 × 4` Campbell 2D matrix (`6 y^3 + 17 y^2 + 26 y + 24`). -/
theorem det_campbellExpMatrix_2D_four (y : R) :
    (campbellExpMatrix (campbell2DKernel y) 4).det = 6 * y ^ 3 + 17 * y ^ 2 + 26 * y + 24 := by
  rw [det_campbellExpMatrix_four]
  simp [sum_range_succ]
  ring

/-- Determinant of the `5 × 5` Campbell 2D matrix
(`24 y^4 + 74 y^3 + 129 y^2 + 154 y + 120`). -/
theorem det_campbellExpMatrix_2D_five (y : R) :
    (campbellExpMatrix (campbell2DKernel y) 5).det =
      24 * y ^ 4 + 74 * y ^ 3 + 129 * y ^ 2 + 154 * y + 120 := by
  rw [det_campbellExpMatrix_five]
  simp [sum_range_succ]
  ring

private lemma one_sub_C_mul_X_mul_mk_pow {S : Type*} [CommRing S] (a : S) :
    (1 - PowerSeries.C a * PowerSeries.X) * (PowerSeries.mk fun n ↦ a ^ n) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), pow_succ', sub_self]

/-- Formal rational identity `(1 - X)(1 - y X) ∑_{n ≥ 0} campbell2DKernel y (n + 1) X^n = 1` over
any commutative ring `R` (without assuming `y ≠ 1`). -/
theorem one_sub_X_mul_one_sub_C_mul_X_mul_mk_campbell2DKernel (y : R) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C y * PowerSeries.X) *
        (PowerSeries.mk fun n ↦ campbell2DKernel y (n + 1)) = 1 := by
  have hfact : (PowerSeries.mk fun n ↦ campbell2DKernel y (n + 1)) =
      (PowerSeries.mk fun _ : ℕ ↦ (1 : R)) * (PowerSeries.mk fun n ↦ y ^ n) := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk, one_mul, campbell2DKernel_succ]
    rw [← Finset.sum_range_reflect (fun j ↦ y ^ (n - j)) (n + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub : n + 1 - 1 - j = n - j := by omega
    rw [hsub, Nat.sub_sub_self hjn]
  have h1 : (1 - PowerSeries.X) * (PowerSeries.mk fun _ : ℕ ↦ (1 : R)) = 1 := by
    simpa [one_pow] using one_sub_C_mul_X_mul_mk_pow (1 : R)
  rw [hfact]
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.C y * PowerSeries.X) *
        ((PowerSeries.mk fun _ : ℕ ↦ (1 : R)) * (PowerSeries.mk fun n ↦ y ^ n))
        = ((1 - PowerSeries.X) * (PowerSeries.mk fun _ : ℕ ↦ (1 : R))) *
            ((1 - PowerSeries.C y * PowerSeries.X) * (PowerSeries.mk fun n ↦ y ^ n)) := by ring
    _ = 1 * 1 := by rw [h1, one_sub_C_mul_X_mul_mk_pow y]
    _ = 1 := one_mul 1

end Kernel2DEval

section Kernel2DRecurrence

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Second-order linear differential equation `(1 - X)(1 - y X) F' = F` satisfied by
`F = campbellExpSeries (campbell2DKernel y)` over any commutative `ℚ`-algebra `R`. -/
theorem one_sub_X_mul_one_sub_C_mul_X_mul_derivative_campbellExpSeries_2D (y : R) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C y * PowerSeries.X) *
        d⁄dX (campbellExpSeries (campbell2DKernel y)) =
      campbellExpSeries (campbell2DKernel y) := by
  rw [derivative_campbellExpSeries, ← mul_assoc,
    one_sub_X_mul_one_sub_C_mul_X_mul_mk_campbell2DKernel y, one_mul]

/-- **Campbell's 2D coefficient recurrence (general `ℚ`-algebra form).** For
`c n := (n! : ℚ)⁻¹ • (campbellExpMatrix (campbell2DKernel y) n).det`,
`n * y * c n + (n + 2) * c (n + 2) = (2 + n + y + n * y) * c (n + 1)` for all `n : ℕ` (including
`y = 1`). -/
theorem campbell2D_coeff_recurrence (y : R) (n : ℕ) :
    let c : ℕ → R := fun k ↦ (k ! : ℚ)⁻¹ • (campbellExpMatrix (campbell2DKernel y) k).det
    (n : R) * y * c n + ((n : R) + 2) * c (n + 2) =
      (2 + (n : R) + y + (n : R) * y) * c (n + 1) := by
  intro c
  set F : PowerSeries R := campbellExpSeries (campbell2DKernel y)
  have hc : ∀ k, PowerSeries.coeff k F = c k := fun k ↦ coeff_campbellExpSeries _ k
  have hpoly : (1 - PowerSeries.X) * (1 - PowerSeries.C y * PowerSeries.X) =
      1 - PowerSeries.C (1 + y) * PowerSeries.X + PowerSeries.C y * PowerSeries.X ^ 2 := by
    rw [map_add, map_one]; ring
  have hode : (1 - PowerSeries.C (1 + y) * PowerSeries.X + PowerSeries.C y * PowerSeries.X ^ 2) *
      d⁄dX F = F := by
    rw [← hpoly]
    exact one_sub_X_mul_one_sub_C_mul_X_mul_derivative_campbellExpSeries_2D y
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hode
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hcoeff
  have hx2 : PowerSeries.coeff (n + 1) (PowerSeries.X ^ 2 * d⁄dX F) =
      (n : R) * PowerSeries.coeff n F := by
    cases n with
    | zero =>
      rw [PowerSeries.coeff_X_pow_mul']
      simp
    | succ m =>
      rw [PowerSeries.coeff_X_pow_mul']
      simp [PowerSeries.coeff_derivative, mul_comm]
  rw [hx2, show n + 1 + 1 = n + 2 from rfl, Nat.cast_add_one] at hcoeff
  simp only [hc] at hcoeff
  linear_combination hcoeff

/-- **Campbell's 2D coefficient recurrence over `ℂ`.** If
`c n = (campbellExpMatrix (campbell2DKernel y) n).det / (n! : ℂ)`, then
`n * y * c n + (n + 2) * c (n + 2) = (2 + n + y + n * y) * c (n + 1)` for all `n : ℕ`. -/
theorem campbell2D_complex_recurrence (y : ℂ) (n : ℕ) :
    let c : ℕ → ℂ := fun k ↦ (campbellExpMatrix (campbell2DKernel y) k).det / (k ! : ℂ)
    (n : ℂ) * y * c n + ((n : ℂ) + 2) * c (n + 2) =
      (2 + (n : ℂ) + y + (n : ℂ) * y) * c (n + 1) := by
  have hc : ∀ k, (campbellExpMatrix (campbell2DKernel y) k).det / (k ! : ℂ) =
      (k ! : ℚ)⁻¹ • (campbellExpMatrix (campbell2DKernel y) k).det := by
    intro k
    simp [Algebra.smul_def, div_eq_inv_mul]
  simpa only [hc] using campbell2D_coeff_recurrence y n

/-- Hypothesis-form of `campbell2D_complex_recurrence` for any sequence `c : ℕ → ℂ` equal to
`(campbellExpMatrix (campbell2DKernel y) k).det / k!`. -/
theorem campbell2D_complex_recurrence_of_eq (y : ℂ) {c : ℕ → ℂ}
    (hc : ∀ k, c k = (campbellExpMatrix (campbell2DKernel y) k).det / (k ! : ℂ)) (n : ℕ) :
    (n : ℂ) * y * c n + ((n : ℂ) + 2) * c (n + 2) =
      (2 + (n : ℂ) + y + (n : ℂ) * y) * c (n + 1) := by
  simp only [hc]
  exact campbell2D_complex_recurrence y n

/-- Analytic disk identity for Campbell's 2D kernel on `‖z‖ < 1` whenever `‖y‖ ≤ 1`. -/
theorem tsum_campbellExp_2D_of_norm_le_one {y z : ℂ} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (campbellExpMatrix (campbell2DKernel y) n).det / (n ! : ℂ) * z ^ n =
      Complex.exp (∑' k : ℕ, campbell2DKernel y (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) := by
  refine tsum_campbellExp_of_poly_bound (C := 1) (d := 1) (fun k ↦ ?_) hz
  rw [campbell2DKernel_succ, one_mul, pow_one]
  calc
    ‖∑ j ∈ range (k + 1), y ^ j‖ ≤ ∑ j ∈ range (k + 1), ‖y ^ j‖ := norm_sum_le _ _
    _ = ∑ j ∈ range (k + 1), ‖y‖ ^ j := by simp only [norm_pow]
    _ ≤ ∑ _j ∈ range (k + 1), (1 : ℝ) := sum_le_sum fun _ _ ↦ pow_le_one₀ (norm_nonneg y) hy
    _ = (k : ℝ) + 1 := by simp [Nat.cast_add_one]

/-- Analytic disk identity for Campbell's 2D kernel with explicit `(1 - y^{k+1}) / (1 - y)` terms
for `y ≠ 1`, `‖y‖ ≤ 1`, `‖z‖ < 1`. -/
theorem tsum_campbellExp_2D_div {y z : ℂ} (hy1 : y ≠ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (campbellExpMatrix (campbell2DKernel y) n).det / (n ! : ℂ) * z ^ n =
      Complex.exp
        (∑' k : ℕ, ((1 - y ^ (k + 1)) / (1 - y)) * z ^ (k + 1) / (k + 1 : ℂ)) := by
  simpa only [campbell2DKernel_eq_div hy1] using tsum_campbellExp_2D_of_norm_le_one hy hz

end Kernel2DRecurrence

end Papers.arxiv_2309_16094
