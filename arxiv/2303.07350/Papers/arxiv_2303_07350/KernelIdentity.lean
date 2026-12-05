module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Analysis.EllipticGamma.OddTheta
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Kajihara–Noumi Kernel Function Identity and Frobenius Determinant Formula

This module establishes the Kajihara–Noumi kernel function identity for any odd
function `s` satisfying Riemann's three-term addition relation, together with the
Frobenius determinant evaluation (`det_frobeniusMatrix`) and specializations to the rational (`id`),
trigonometric (`Complex.sin (β * ·)`), and elliptic (`EllipticGamma.oddTheta r τ`) kernels.

## Main declarations

* `Papers.arxiv_2303_07350.IsRiemannOdd`: predicate packaging oddness `s (-z) = -s z` and
  Riemann's three-term addition identity over a commutative ring `K`, together with
  `IsRiemannOdd.map_zero`, `isRiemannOdd_id`, `isRiemannOdd_sin_mul`, and `isRiemannOdd_oddTheta`.
* `Papers.arxiv_2303_07350.frobeniusMatrix`: the `n × n` Frobenius matrix with `(i, a)`-entry
  `s (z i - y a + lam) / s (z i - y a)`, with evaluation `frobeniusMatrix_def`,
  `frobeniusMatrix_apply`, and closed-form determinant `det_frobeniusMatrix`.
* `Papers.arxiv_2303_07350.kernelSumLHS`, `Papers.arxiv_2303_07350.kernelSumRHS`: left- and
  right-hand sides of the Kajihara–Noumi kernel function identity, with defining equations
  `kernelSumLHS_def`, `kernelSumRHS_def`, the algebraic finite-shift theorem
  `kajihara_noumi_kernel_identity_of_ne_zero`, and the general entire-function theorem
  `kajihara_noumi_kernel_identity` on `ℂ`.
* `Papers.arxiv_2303_07350.kajihara_noumi_kernel_identity_rational`,
  `Papers.arxiv_2303_07350.kajihara_noumi_kernel_identity_trig`,
  `Papers.arxiv_2303_07350.kajihara_noumi_kernel_identity_elliptic`: rational,
  trigonometric, and elliptic specializations without auxiliary shift parameters.

## Source correspondence

* `main.tex`:
  * `\label{I0}`: `Papers.arxiv_2303_07350.IsRiemannOdd`
  * `\label{I1}`: `Papers.arxiv_2303_07350.kernelSumLHS`,
    `Papers.arxiv_2303_07350.kernelSumRHS`,
    `Papers.arxiv_2303_07350.kajihara_noumi_kernel_identity`,
    `Papers.arxiv_2303_07350.kajihara_noumi_kernel_identity_trig`,
    `Papers.arxiv_2303_07350.kajihara_noumi_kernel_identity_elliptic`
  * `\label{A2}`: `Papers.arxiv_2303_07350.kajihara_noumi_kernel_identity_rational`

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Polynomial Topology

namespace Papers.arxiv_2303_07350

/-! ### Odd functions satisfying Riemann's three-term addition relation -/

section IsRiemannOdd

/-- Predicate expressing that `s : K → K` is odd (`s (-z) = -s z`) and satisfies Riemann's
three-term addition relation. -/
structure IsRiemannOdd {K : Type*} [CommRing K] (s : K → K) : Prop where
  /-- Oddness: `s (-z) = -s z`. -/
  odd : ∀ z, s (-z) = -s z
  /-- Riemann's three-term addition identity. -/
  riemann : ∀ x y u v,
    s (x + y) * s (x - y) * s (u + v) * s (u - v) =
      s (x + u) * s (x - u) * s (y + v) * s (y - v) -
        s (x + v) * s (x - v) * s (y + u) * s (y - u)

/-- Any `IsRiemannOdd` function over a ring with `NoZeroDivisors` and `2 ≠ 0` vanishes at `0`. -/
theorem IsRiemannOdd.map_zero {K : Type*} [CommRing K] [NoZeroDivisors K] [NeZero (2 : K)]
    {s : K → K} (hs : IsRiemannOdd s) : s 0 = 0 := by
  have h0 : s (-0 : K) = -s 0 := hs.odd 0
  rw [neg_zero] at h0
  have h2 : (2 : K) * s 0 = 0 := by
    calc (2 : K) * s 0 = s 0 + s 0 := two_mul (s 0)
      _ = s 0 + -s 0 := by rw [← h0]
      _ = 0 := add_neg_cancel (s 0)
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

/-- The identity function `id : K → K` satisfies `IsRiemannOdd` over any commutative ring. -/
theorem isRiemannOdd_id {K : Type*} [CommRing K] : IsRiemannOdd (id : K → K) where
  odd z := rfl
  riemann x y u v := by
    simp only [id_eq]
    ring

private lemma sin_mul_add_mul_sin_mul_sub (β a b : ℂ) :
    Complex.sin (β * (a + b)) * Complex.sin (β * (a - b)) =
      Complex.sin (β * a) ^ 2 - Complex.sin (β * b) ^ 2 := by
  rw [mul_add, mul_sub, Complex.sin_add, Complex.sin_sub]
  have h₁ : Complex.cos (β * a) ^ 2 = 1 - Complex.sin (β * a) ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (β * a)
  have h₂ : Complex.cos (β * b) ^ 2 = 1 - Complex.sin (β * b) ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (β * b)
  calc (Complex.sin (β * a) * Complex.cos (β * b) + Complex.cos (β * a) * Complex.sin (β * b)) *
        (Complex.sin (β * a) * Complex.cos (β * b) - Complex.cos (β * a) * Complex.sin (β * b))
      = Complex.sin (β * a) ^ 2 * Complex.cos (β * b) ^ 2 -
          Complex.cos (β * a) ^ 2 * Complex.sin (β * b) ^ 2 := by ring
    _ = Complex.sin (β * a) ^ 2 * (1 - Complex.sin (β * b) ^ 2) -
          (1 - Complex.sin (β * a) ^ 2) * Complex.sin (β * b) ^ 2 := by rw [h₁, h₂]
    _ = Complex.sin (β * a) ^ 2 - Complex.sin (β * b) ^ 2 := by ring

/-- The trigonometric function `z ↦ Complex.sin (β * z)` satisfies `IsRiemannOdd`. -/
theorem isRiemannOdd_sin_mul (β : ℂ) : IsRiemannOdd (fun z : ℂ ↦ Complex.sin (β * z)) where
  odd z := by rw [mul_neg, Complex.sin_neg]
  riemann x y u v := by
    have hxy : Complex.sin (β * (x + y)) * Complex.sin (β * (x - y)) =
        Complex.sin (β * x) ^ 2 - Complex.sin (β * y) ^ 2 := sin_mul_add_mul_sin_mul_sub β x y
    have huv : Complex.sin (β * (u + v)) * Complex.sin (β * (u - v)) =
        Complex.sin (β * u) ^ 2 - Complex.sin (β * v) ^ 2 := sin_mul_add_mul_sin_mul_sub β u v
    have hxu : Complex.sin (β * (x + u)) * Complex.sin (β * (x - u)) =
        Complex.sin (β * x) ^ 2 - Complex.sin (β * u) ^ 2 := sin_mul_add_mul_sin_mul_sub β x u
    have hyv : Complex.sin (β * (y + v)) * Complex.sin (β * (y - v)) =
        Complex.sin (β * y) ^ 2 - Complex.sin (β * v) ^ 2 := sin_mul_add_mul_sin_mul_sub β y v
    have hxv : Complex.sin (β * (x + v)) * Complex.sin (β * (x - v)) =
        Complex.sin (β * x) ^ 2 - Complex.sin (β * v) ^ 2 := sin_mul_add_mul_sin_mul_sub β x v
    have hyu : Complex.sin (β * (y + u)) * Complex.sin (β * (y - u)) =
        Complex.sin (β * y) ^ 2 - Complex.sin (β * u) ^ 2 := sin_mul_add_mul_sin_mul_sub β y u
    calc Complex.sin (β * (x + y)) * Complex.sin (β * (x - y)) *
          Complex.sin (β * (u + v)) * Complex.sin (β * (u - v))
        = (Complex.sin (β * (x + y)) * Complex.sin (β * (x - y))) *
            (Complex.sin (β * (u + v)) * Complex.sin (β * (u - v))) := by ring
      _ = (Complex.sin (β * x) ^ 2 - Complex.sin (β * y) ^ 2) *
            (Complex.sin (β * u) ^ 2 - Complex.sin (β * v) ^ 2) := by rw [hxy, huv]
      _ = (Complex.sin (β * x) ^ 2 - Complex.sin (β * u) ^ 2) *
            (Complex.sin (β * y) ^ 2 - Complex.sin (β * v) ^ 2) -
            (Complex.sin (β * x) ^ 2 - Complex.sin (β * v) ^ 2) *
            (Complex.sin (β * y) ^ 2 - Complex.sin (β * u) ^ 2) := by ring
      _ = (Complex.sin (β * (x + u)) * Complex.sin (β * (x - u))) *
            (Complex.sin (β * (y + v)) * Complex.sin (β * (y - v))) -
            (Complex.sin (β * (x + v)) * Complex.sin (β * (x - v))) *
            (Complex.sin (β * (y + u)) * Complex.sin (β * (y - u))) := by rw [hxu, hyv, hxv, hyu]
      _ = Complex.sin (β * (x + u)) * Complex.sin (β * (x - u)) *
            Complex.sin (β * (y + v)) * Complex.sin (β * (y - v)) -
            Complex.sin (β * (x + v)) * Complex.sin (β * (x - v)) *
            Complex.sin (β * (y + u)) * Complex.sin (β * (y - u)) := by ring

/-- The additive odd Jacobi theta function `EllipticGamma.oddTheta r τ` satisfies `IsRiemannOdd`
whenever `r ≠ 0` and `0 < τ.im`. -/
theorem isRiemannOdd_oddTheta {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    IsRiemannOdd (EllipticGamma.oddTheta r τ) where
  odd := EllipticGamma.oddTheta_neg r τ
  riemann := EllipticGamma.oddTheta_riemann_addition hr hτ

end IsRiemannOdd

/-! ### Frobenius determinant formula -/

section Frobenius

/-- The `n × n` Frobenius matrix associated to `s : K → K`, node vectors `z y : Fin n → K`, and
shift `lam : K`, with `(i, a)`-entry `s (z i - y a + lam) / s (z i - y a)`. -/
def frobeniusMatrix {K : Type*} [Field K] (s : K → K) {n : ℕ} (z y : Fin n → K) (lam : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i a ↦ s (z i - y a + lam) / s (z i - y a)

/-- Defining formula for `frobeniusMatrix`. -/
theorem frobeniusMatrix_def {K : Type*} [Field K] (s : K → K) {n : ℕ} (z y : Fin n → K)
    (lam : K) :
    frobeniusMatrix s z y lam = Matrix.of fun i a ↦ s (z i - y a + lam) / s (z i - y a) :=
  rfl

/-- Entrywise evaluation of `frobeniusMatrix`. -/
@[simp, grind =]
theorem frobeniusMatrix_apply {K : Type*} [Field K] (s : K → K) {n : ℕ} (z y : Fin n → K)
    (lam : K) (i a : Fin n) :
    frobeniusMatrix s z y lam i a = s (z i - y a + lam) / s (z i - y a) :=
  rfl

private lemma riemann_frobenius_step {K : Type*} [Field K] [NeZero (2 : K)] {s : K → K}
    (hs : IsRiemannOdd s) (zi zl ya yl lam : K) :
    s (zi - ya + lam) * s (zl - yl + lam) * s (zl - ya) * s (zi - yl) -
        s (zl - ya + lam) * s (zi - yl + lam) * s (zi - ya) * s (zl - yl) =
      s (zi - ya + (lam + (zl - yl))) * s lam * s (yl - ya) * s (zi - zl) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  let x : K := (zi + zl - ya - yl + 2 * lam) / 2
  let y : K := (zi + zl - ya - yl) / 2
  let u : K := (zi - zl - ya + yl) / 2
  let v : K := (-zi + zl - ya + yl) / 2
  have hxy₁ : x + y = zi - ya + (lam + (zl - yl)) := by dsimp [x, y]; field_simp; ring
  have hxy₂ : x - y = lam := by dsimp [x, y]; field_simp; ring
  have huv₁ : u + v = yl - ya := by dsimp [u, v]; field_simp; ring
  have huv₂ : u - v = zi - zl := by dsimp [u, v]; field_simp; ring
  have hxu₁ : x + u = zi - ya + lam := by dsimp [x, u]; field_simp; ring
  have hxu₂ : x - u = zl - yl + lam := by dsimp [x, u]; field_simp; ring
  have hyv₁ : y + v = zl - ya := by dsimp [y, v]; field_simp; ring
  have hyv₂ : y - v = zi - yl := by dsimp [y, v]; field_simp; ring
  have hxv₁ : x + v = zl - ya + lam := by dsimp [x, v]; field_simp; ring
  have hxv₂ : x - v = zi - yl + lam := by dsimp [x, v]; field_simp; ring
  have hyu₁ : y + u = zi - ya := by dsimp [y, u]; field_simp; ring
  have hyu₂ : y - u = zl - yl := by dsimp [y, u]; field_simp; ring
  have hr := (hs.riemann x y u v).symm
  rw [hxy₁, hxy₂, huv₁, huv₂, hxu₁, hxu₂, hyv₁, hyv₂, hxv₁, hxv₂, hyu₁, hyu₂] at hr
  exact hr

private lemma sum_filter_le_castSucc {K : Type*} [AddCommMonoid K] {m : ℕ}
    (f : Fin (m + 1) → K) (k : Fin m) :
    (∑ j ∈ Finset.univ.filter (k.castSucc ≤ ·), f j) =
      f (Fin.last m) + ∑ j ∈ Finset.univ.filter (k ≤ ·), f j.castSucc := by
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_le_castSucc_iff,
    Fin.le_last, ↓reduceIte]
  rw [add_comm]

private lemma prod_Ioi_castSucc {K : Type*} [CommMonoid K] {m : ℕ}
    (f : Fin (m + 1) → Fin (m + 1) → K) :
    (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ i : Fin m, f i.castSucc (Fin.last m)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i.castSucc j.castSucc) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (Finset.Ioi (Fin.last m) : Finset (Fin (m + 1))) = ∅ := by
    ext j
    simp [Fin.le_last]
  rw [hlast, Finset.prod_empty, mul_one]
  have hrow : ∀ i : Fin m,
      (∏ j ∈ Finset.Ioi i.castSucc, f i.castSucc j) =
        f i.castSucc (Fin.last m) * ∏ j ∈ Finset.Ioi i, f i.castSucc j.castSucc := by
    intro i
    have hIoi₁ : Finset.Ioi i.castSucc = Finset.univ.filter (i.castSucc < ·) := by
      ext j
      simp
    have hIoi₂ : Finset.Ioi i = Finset.univ.filter (i < ·) := by
      ext j
      simp
    rw [hIoi₁, hIoi₂, Finset.prod_filter, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte]
    rw [← Finset.prod_filter, mul_comm]
  simp_rw [hrow, Finset.prod_mul_distrib]

private lemma det_frobeniusMatrix_succ_step {K : Type*} [Field K] [NeZero (2 : K)] {s : K → K}
    (hs : IsRiemannOdd s) {m : ℕ} (z y : Fin (m + 2) → K) (lam : K)
    (hzy : ∀ i a, s (z i - y a) ≠ 0)
    (hlam_last : s (z (Fin.last (m + 1)) - y (Fin.last (m + 1)) + lam) ≠ 0) :
    (frobeniusMatrix s z y lam).det =
      (s (z (Fin.last (m + 1)) - y (Fin.last (m + 1)) + lam) /
          s (z (Fin.last (m + 1)) - y (Fin.last (m + 1)))) *
        (∏ i : Fin (m + 1),
          s lam * s (z i.castSucc - z (Fin.last (m + 1))) /
            (s (z i.castSucc - y (Fin.last (m + 1))) *
              s (z (Fin.last (m + 1)) - y (Fin.last (m + 1)) + lam))) *
        (∏ a : Fin (m + 1),
          s (y (Fin.last (m + 1)) - y a.castSucc) /
            s (z (Fin.last (m + 1)) - y a.castSucc)) *
        (frobeniusMatrix s (z ∘ Fin.castSucc) (y ∘ Fin.castSucc)
          (lam + (z (Fin.last (m + 1)) - y (Fin.last (m + 1))))).det := by
  let l : Fin (m + 2) := Fin.last (m + 1)
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) K := frobeniusMatrix s z y lam
  have hMll_ne : M l l ≠ 0 := by
    dsimp only [M]
    rw [frobeniusMatrix_apply]
    exact div_ne_zero hlam_last (hzy l l)
  let U : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
    Matrix.of fun p q ↦ if p = q then 1 else if p = l ∧ q ≠ l then -(M l q / M l l) else 0
  have hU_tri : U.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hil : i ≠ l := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j))
    simp [U, hne, hil]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    simp [U]
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) K := M * U
  have hB_det : B.det = M.det := by
    simp [B, Matrix.det_mul, hU_det]
  have hB_col_last : ∀ r : Fin (m + 2), B r l = M r l := by
    intro r
    dsimp only [B]
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · simp [U]
    · intro p _ hp
      simp [U, hp]
    · simp
  have hB_col_cast : ∀ (r : Fin (m + 2)) (a : Fin (m + 1)),
      B r a.castSucc = M r a.castSucc - M r l * (M l a.castSucc / M l l) := by
    intro r a
    have ha_ne : a.castSucc ≠ l := (Fin.castSucc_lt_last a).ne
    have hla : l ≠ a.castSucc := ha_ne.symm
    have hll : Fin.last (m + 1) = l := rfl
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      Finset.sum_eq_single a (fun p _ hp ↦ by
        have h1 : p.castSucc ≠ a.castSucc := fun h ↦ hp (Fin.castSucc_injective _ h)
        have h2 : p.castSucc ≠ l := (Fin.castSucc_lt_last p).ne
        simp [U, h1, h2]) (by simp)]
    rw [hll]
    simp only [U, Matrix.of_apply, hla, ↓reduceIte, ne_eq, ha_ne, not_false_eq_true, and_self]
    ring
  have hB_last_cast : ∀ a : Fin (m + 1), B l a.castSucc = 0 := by
    intro a
    rw [hB_col_cast]
    field_simp [hMll_ne]
    ring
  have hB_sub_det : B.det = M l l * (B.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_row B l, Finset.sum_eq_single l]
    · have hsign : (-1 : K) ^ ((l : ℕ) + (l : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [hsign, one_mul, hB_col_last l, Fin.succAbove_last]
    · intro j _ hj
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp [hB_last_cast a]
    · simp
  let z' : Fin (m + 1) → K := z ∘ Fin.castSucc
  let y' : Fin (m + 1) → K := y ∘ Fin.castSucc
  let lam' : K := lam + (z l - y l)
  let rowMul : Fin (m + 1) → K :=
    fun i ↦ s lam * s (z i.castSucc - z l) / (s (z i.castSucc - y l) * s (z l - y l + lam))
  let colMul : Fin (m + 1) → K :=
    fun a ↦ s (y l - y a.castSucc) / s (z l - y a.castSucc)
  have hB_entry : ∀ i a : Fin (m + 1),
      B.submatrix Fin.castSucc Fin.castSucc i a =
        rowMul i * (colMul a * frobeniusMatrix s z' y' lam' i a) := by
    intro i a
    rw [Matrix.submatrix_apply, hB_col_cast]
    dsimp only [M, rowMul, colMul]
    rw [frobeniusMatrix_apply, frobeniusMatrix_apply, frobeniusMatrix_apply,
      frobeniusMatrix_apply, frobeniusMatrix_apply]
    dsimp only [z', y', Function.comp_apply]
    have h1 : s (z i.castSucc - y a.castSucc) ≠ 0 := hzy i.castSucc a.castSucc
    have h2 : s (z i.castSucc - y l) ≠ 0 := hzy i.castSucc l
    have h3 : s (z l - y a.castSucc) ≠ 0 := hzy l a.castSucc
    have h4 : s (z l - y l) ≠ 0 := hzy l l
    have h5 : s (z l - y l + lam) ≠ 0 := hlam_last
    have hstep := riemann_frobenius_step hs (z i.castSucc) (z l) (y a.castSucc) (y l) lam
    have hlam'_arg : z i.castSucc - y a.castSucc + lam' =
        z i.castSucc - y a.castSucc + (lam + (z l - y l)) := rfl
    rw [hlam'_arg]
    field_simp
    linear_combination hstep
  have hsub_eq : B.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i a ↦ rowMul i * (Matrix.of fun i a ↦
        colMul a * frobeniusMatrix s z' y' lam' i a) i a := by
    ext i a
    exact hB_entry i a
  rw [← hB_det, hB_sub_det, hsub_eq, Matrix.det_mul_column, Matrix.det_mul_row]
  dsimp only [M, rowMul, colMul, z', y', lam', l]
  rw [frobeniusMatrix_apply]
  ring

private lemma det_frobeniusMatrix_succ {K : Type*} [Field K] [NeZero (2 : K)] {s : K → K}
    (hs : IsRiemannOdd s) :
    ∀ (m : ℕ) (z y : Fin (m + 1) → K) (lam : K),
      (∀ i a, s (z i - y a) ≠ 0) →
      (∀ k : Fin (m + 1), s (lam + ∑ j ∈ Finset.univ.filter (k ≤ ·), (z j - y j)) ≠ 0) →
      (frobeniusMatrix s z y lam).det =
        s lam ^ m * s (lam + ∑ i, (z i - y i)) *
          (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (s (z i - z j) * s (y j - y i))) /
            ∏ i : Fin (m + 1), ∏ a : Fin (m + 1), s (z i - y a) := by
  intro m
  induction m with
  | zero =>
    intro z y lam hzy _
    rw [Matrix.det_fin_one, frobeniusMatrix_apply]
    simp [add_comm]
  | succ m ih =>
    intro z y lam hzy hlam
    let l : Fin (m + 2) := Fin.last (m + 1)
    have hlam_last : s (z l - y l + lam) ≠ 0 := by
      have hk := hlam l
      have hfilt : Finset.univ.filter (l ≤ ·) = {l} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ le_antisymm (Fin.le_last j) h, fun h ↦ h ▸ le_rfl⟩
      rw [hfilt, Finset.sum_singleton] at hk
      rwa [show z l - y l + lam = lam + (z l - y l) by ring]
    let z' : Fin (m + 1) → K := z ∘ Fin.castSucc
    let y' : Fin (m + 1) → K := y ∘ Fin.castSucc
    let lam' : K := lam + (z l - y l)
    have hzy' : ∀ i a : Fin (m + 1), s (z' i - y' a) ≠ 0 :=
      fun i a ↦ hzy i.castSucc a.castSucc
    have hlam' : ∀ k : Fin (m + 1),
        s (lam' + ∑ j ∈ Finset.univ.filter (k ≤ ·), (z' j - y' j)) ≠ 0 := by
      intro k
      have hk := hlam k.castSucc
      rw [sum_filter_le_castSucc (fun j ↦ z j - y j) k] at hk
      simpa [lam', z', y', add_assoc] using hk
    have hih := ih z' y' lam' hzy' hlam'
    have hsum_split : lam' + ∑ i : Fin (m + 1), (z' i - y' i) = lam + ∑ i, (z i - y i) := by
      rw [Fin.sum_univ_castSucc (n := m + 1)]
      dsimp only [lam', z', y', Function.comp_apply, l]
      ring
    have hnum_z : (∏ i : Fin (m + 2), ∏ j ∈ Finset.Ioi i, s (z i - z j)) =
        (∏ i : Fin (m + 1), s (z i.castSucc - z l)) *
          (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, s (z' i - z' j)) :=
      prod_Ioi_castSucc (fun i j ↦ s (z i - z j))
    have hnum_y : (∏ i : Fin (m + 2), ∏ j ∈ Finset.Ioi i, s (y j - y i)) =
        (∏ a : Fin (m + 1), s (y l - y a.castSucc)) *
          (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, s (y' j - y' i)) :=
      prod_Ioi_castSucc (fun i j ↦ s (y j - y i))
    have hIoi_full :
        (∏ i : Fin (m + 2), ∏ j ∈ Finset.Ioi i, (s (z i - z j) * s (y j - y i))) =
          (∏ i : Fin (m + 1), s (z i.castSucc - z l)) *
            (∏ a : Fin (m + 1), s (y l - y a.castSucc)) *
            (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (s (z' i - z' j) * s (y' j - y' i))) := by
      simp_rw [Finset.prod_mul_distrib]
      rw [hnum_z, hnum_y]
      ring
    have hden_full :
        (∏ i : Fin (m + 2), ∏ a : Fin (m + 2), s (z i - y a)) =
          s (z l - y l) * (∏ i : Fin (m + 1), s (z i.castSucc - y l)) *
            (∏ a : Fin (m + 1), s (z l - y a.castSucc)) *
            (∏ i : Fin (m + 1), ∏ a : Fin (m + 1), s (z' i - y' a)) := by
      rw [Fin.prod_univ_castSucc]
      simp_rw [Fin.prod_univ_castSucc]
      rw [Finset.prod_mul_distrib]
      simp only [z', y', Function.comp_apply, l]
      ring
    have hrow_prod :
        (∏ i : Fin (m + 1),
            s lam * s (z i.castSucc - z l) / (s (z i.castSucc - y l) * s (z l - y l + lam))) =
          (s lam ^ (m + 1) * ∏ i : Fin (m + 1), s (z i.castSucc - z l)) /
            ((∏ i : Fin (m + 1), s (z i.castSucc - y l)) * s (z l - y l + lam) ^ (m + 1)) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcol_prod :
        (∏ a : Fin (m + 1), s (y l - y a.castSucc) / s (z l - y a.castSucc)) =
          (∏ a : Fin (m + 1), s (y l - y a.castSucc)) /
            (∏ a : Fin (m + 1), s (z l - y a.castSucc)) := by
      rw [Finset.prod_div_distrib]
    have hlam'_eq : lam' = z l - y l + lam := by simp only [lam']; ring
    have hden_zy' : (∏ i : Fin (m + 1), ∏ a : Fin (m + 1), s (z' i - y' a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzy' i a
    have hden_il : (∏ i : Fin (m + 1), s (z i.castSucc - y l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hzy i.castSucc l
    have hden_la : (∏ a : Fin (m + 1), s (z l - y a.castSucc)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzy l a.castSucc
    have hden_ll : s (z l - y l) ≠ 0 := hzy l l
    have hpow_ne : s (z l - y l + lam) ^ (m + 1) ≠ 0 := pow_ne_zero _ hlam_last
    rw [det_frobeniusMatrix_succ_step hs z y lam hzy hlam_last]
    change (s (z l - y l + lam) / s (z l - y l)) *
        (∏ i : Fin (m + 1),
          s lam * s (z i.castSucc - z l) / (s (z i.castSucc - y l) * s (z l - y l + lam))) *
        (∏ a : Fin (m + 1), s (y l - y a.castSucc) / s (z l - y a.castSucc)) *
        (frobeniusMatrix s z' y' lam').det = _
    rw [hih, hrow_prod, hcol_prod, hIoi_full, hden_full, hsum_split, hlam'_eq, pow_succ]
    field_simp
    ring

/-- **Frobenius determinant formula**: for `0 < n`, `IsRiemannOdd s`, and nonvanishing
denominators and tail-shift values, the determinant of `frobeniusMatrix s z y lam` factors as an
explicit ratio of products of `s`. -/
theorem det_frobeniusMatrix {K : Type*} [Field K] [NeZero (2 : K)] {s : K → K}
    (hs : IsRiemannOdd s) {n : ℕ} (hn : 0 < n) (z y : Fin n → K) (lam : K)
    (hzy : ∀ i a, s (z i - y a) ≠ 0)
    (hlam : ∀ k : Fin n, s (lam + ∑ j ∈ Finset.univ.filter (k ≤ ·), (z j - y j)) ≠ 0) :
    (frobeniusMatrix s z y lam).det =
      s lam ^ (n - 1) * s (lam + ∑ i, (z i - y i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (s (z i - z j) * s (y j - y i))) /
          ∏ i : Fin n, ∏ a : Fin n, s (z i - y a) := by
  cases n with
  | zero => exact absurd rfl hn.ne'
  | succ m => simpa [Nat.succ_sub_one] using det_frobeniusMatrix_succ hs m z y lam hzy hlam

end Frobenius

/-! ### Kajihara–Noumi kernel function identity -/

section KernelIdentity

/-- Left-hand side of the Kajihara–Noumi kernel function identity. -/
def kernelSumLHS {K : Type*} [Field K] (s : K → K) (n r : ℕ) (z y : Fin n → K) (α : K) : K :=
  ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
    ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, s (z i - z j - α) / s (z i - z j)) *
      ∏ a : Fin n, s (z i - y a + α) / s (z i - y a))

/-- Right-hand side of the Kajihara–Noumi kernel function identity. -/
def kernelSumRHS {K : Type*} [Field K] (s : K → K) (n r : ℕ) (z y : Fin n → K) (α : K) : K :=
  ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
    ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A, s (y a - y b + α) / s (y a - y b)) *
      ∏ i : Fin n, s (z i - y a + α) / s (z i - y a))

/-- Defining formula for `kernelSumLHS`. -/
theorem kernelSumLHS_def {K : Type*} [Field K] (s : K → K) (n r : ℕ) (z y : Fin n → K)
    (α : K) :
    kernelSumLHS s n r z y α =
      ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, s (z i - z j - α) / s (z i - z j)) *
          ∏ a : Fin n, s (z i - y a + α) / s (z i - y a)) :=
  rfl

/-- Defining formula for `kernelSumRHS`. -/
theorem kernelSumRHS_def {K : Type*} [Field K] (s : K → K) (n r : ℕ) (z y : Fin n → K)
    (α : K) :
    kernelSumRHS s n r z y α =
      ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A, s (y a - y b + α) / s (y a - y b)) *
          ∏ i : Fin n, s (z i - y a + α) / s (z i - y a)) :=
  rfl

private lemma coeff_det_add_X_smul_col {R : Type*} [CommRing R] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (M₁.map Polynomial.C + (Polynomial.X : R[X]) • M₂.map Polynomial.C).det.coeff r =
      ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        (Matrix.of fun i a ↦ if a ∈ A then M₂ i a else M₁ i a).det := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : R[X]) *
        ∏ a : Fin n,
          (M₁.map Polynomial.C + (Polynomial.X : R[X]) • M₂.map Polynomial.C) (σ a) a).coeff r =
      ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ a : Fin n, (if a ∈ A then M₂ (σ a) a else M₁ (σ a) a) := by
    intro σ
    have hprod :
        (∏ a : Fin n,
            (M₁.map Polynomial.C +
              (Polynomial.X : R[X]) • M₂.map Polynomial.C) (σ a) a) =
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
            Polynomial.C (∏ a : Fin n, (if a ∈ A then M₂ (σ a) a else M₁ (σ a) a)) *
              Polynomial.X ^ A.card := by
      have hadd : ∀ a : Fin n,
          (M₁.map Polynomial.C + (Polynomial.X : R[X]) • M₂.map Polynomial.C) (σ a) a =
            Polynomial.X * Polynomial.C (M₂ (σ a) a) + Polynomial.C (M₁ (σ a) a) := by
        intro a
        simp [add_comm]
      simp_rw [hadd, Finset.prod_add]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod Polynomial.C,
        ← map_prod Polynomial.C]
      have hsplit : (∏ a : Fin n, (if a ∈ A then M₂ (σ a) a else M₁ (σ a) a)) =
          (∏ a ∈ A, M₂ (σ a) a) * ∏ a ∈ Finset.univ \ A, M₁ (σ a) a := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
        have h1 :
            (∏ a ∈ Finset.univ.filter (· ∈ A),
                if a ∈ A then M₂ (σ a) a else M₁ (σ a) a) =
              ∏ a ∈ A, M₂ (σ a) a := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.prod_congr rfl fun a ha ↦ by simp [ha]
        have h2 :
            (∏ a ∈ Finset.univ.filter (· ∉ A),
                if a ∈ A then M₂ (σ a) a else M₁ (σ a) a) =
              ∏ a ∈ Finset.univ \ A, M₁ (σ a) a := by
          have hfilt : Finset.univ.filter (· ∉ A) = Finset.univ \ A := by
            ext a
            simp
          rw [hfilt]
          exact Finset.prod_congr rfl fun a ha ↦ by simp [(Finset.mem_sdiff.mp ha).2]
        rw [h1, h2]
      rw [hsplit, map_mul]
      ring
    rw [hprod, Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hcoeff : ∀ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        (((Equiv.Perm.sign σ : ℤ) : R[X]) *
          (Polynomial.C (∏ a : Fin n, (if a ∈ A then M₂ (σ a) a else M₁ (σ a) a)) *
            Polynomial.X ^ A.card)).coeff r =
          if A.card = r then
            ((Equiv.Perm.sign σ : ℤ) : R) *
              ∏ a : Fin n, (if a ∈ A then M₂ (σ a) a else M₁ (σ a) a)
          else 0 := by
      intro A _
      rw [show ((Equiv.Perm.sign σ : ℤ) : R[X]) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R) by
          simp, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hcard : A.card = r
      · simp [hcard]
      · simp [hcard, Ne.symm hcard]
    rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun A _ ↦ rfl
    ext A
    simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Matrix.det_apply']
  rfl

private lemma coeff_det_add_X_smul_row {R : Type*} [CommRing R] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (M₁.map Polynomial.C + (Polynomial.X : R[X]) • M₂.map Polynomial.C).det.coeff r =
      ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        (Matrix.of fun i a ↦ if i ∈ I then M₂ i a else M₁ i a).det := by
  have hT :
      (M₁.map Polynomial.C + (Polynomial.X : R[X]) • M₂.map Polynomial.C).det =
        (M₁.transpose.map Polynomial.C +
          (Polynomial.X : R[X]) • M₂.transpose.map Polynomial.C).det := by
    rw [← Matrix.det_transpose]
    congr 1
  rw [hT, coeff_det_add_X_smul_col]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Matrix.det_transpose]
  congr 1

private lemma prod_Ioi_mul_eq_prod_univ {K : Type*} [CommMonoid K] {n : ℕ}
    (g : Fin n → Fin n → K) (hdiag : ∀ i, g i i = 1) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (g i j * g j i)) = ∏ i : Fin n, ∏ j : Fin n, g i j := by
  have hIoi : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (i < ·) := fun i ↦ by
    ext j
    simp
  simp_rw [Finset.prod_mul_distrib, hIoi, Finset.prod_filter]
  nth_rw 2 [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp [hdiag i]
  · simp [hji, not_lt_of_gt hji]

private lemma prod_ite_mem_notMem {K : Type*} [CommMonoid K] {n : ℕ}
    (I : Finset (Fin n)) (f : Fin n → Fin n → K) :
    (∏ i : Fin n, ∏ j : Fin n, if i ∈ I ∧ j ∉ I then f i j else 1) =
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f i j := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
  have hnot : (∏ i ∈ Finset.univ.filter (· ∉ I),
      ∏ j : Fin n, if i ∈ I ∧ j ∉ I then f i j else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ Finset.prod_eq_one fun j _ ↦ by
      simp [(Finset.mem_filter.mp hi).2]
  rw [hnot, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [hi, true_and]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∉ I)]
  have hmem : (∏ j ∈ Finset.univ.filter (fun x ↦ ¬ x ∉ I), if j ∉ I then f i j else 1) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp only [Finset.mem_filter, not_not] at hj
      simp [hj.2]
  have hfilt : Finset.univ.filter (· ∉ I) = Finset.univ \ I := by
    ext j
    simp
  rw [hmem, mul_one, hfilt]
  exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]

private lemma prod_Ioi_zShift {K : Type*} [Field K] {s : K → K} (hs : IsRiemannOdd s) {n : ℕ}
    (z : Fin n → K) (α : K) (I : Finset (Fin n))
    (hz : ∀ i j, i ≠ j → s (z i - z j) ≠ 0) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        s ((if i ∈ I then z i else z i + α) - (if j ∈ I then z j else z j + α))) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) *
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, s (z i - z j - α) / s (z i - z j) := by
  let zI : Fin n → K := fun i ↦ if i ∈ I then z i else z i + α
  let g : Fin n → Fin n → K :=
    fun i j ↦ if i ∈ I ∧ j ∉ I then s (z i - z j - α) / s (z i - z j) else 1
  have hbase_ne : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hz i j (ne_of_lt (Finset.mem_Ioi.mp hj))
  have hpair : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      s (zI i - zI j) / s (z i - z j) = g i j * g j i := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hij)
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp only [zI, g, hi, hj, ↓reduceIte]
    · simp [div_self (hz i j hne)]
    · simp [sub_sub]
    · have h1 : (z i + α) - z j = -(z j - z i - α) := by ring
      have h2 : z i - z j = -(z j - z i) := by ring
      rw [h1, h2, hs.odd, hs.odd, neg_div_neg_eq]
      simp
    · have hsub : (z i + α) - (z j + α) = z i - z j := by ring
      rw [hsub, div_self (hz i j hne)]
      simp
  have hratio :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (zI i - zI j)) /
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) =
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, s (z i - z j - α) / s (z i - z j) := by
    simp_rw [← Finset.prod_div_distrib]
    rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hpair i j hj]
    rw [prod_Ioi_mul_eq_prod_univ g (fun i ↦ by simp [g])]
    exact prod_ite_mem_notMem I _
  rw [← hratio, mul_div_cancel₀ _ hbase_ne]

private lemma prod_Ioi_yShift {K : Type*} [Field K] {s : K → K} (hs : IsRiemannOdd s) {n : ℕ}
    (y : Fin n → K) (α : K) (A : Finset (Fin n))
    (hy : ∀ a b, a ≠ b → s (y a - y b) ≠ 0) :
    (∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
        s ((if b ∈ A then y b else y b - α) - (if a ∈ A then y a else y a - α))) =
      (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, s (y b - y a)) *
        ∏ a ∈ A, ∏ b ∈ Finset.univ \ A, s (y a - y b + α) / s (y a - y b) := by
  let yA : Fin n → K := fun a ↦ if a ∈ A then y a else y a - α
  let h : Fin n → Fin n → K :=
    fun a b ↦ if a ∈ A ∧ b ∉ A then s (y a - y b + α) / s (y a - y b) else 1
  have hbase_ne : (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, s (y b - y a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun b hb ↦
      hy b a (ne_of_gt (Finset.mem_Ioi.mp hb))
  have hpair : ∀ a : Fin n, ∀ b ∈ Finset.Ioi a,
      s (yA b - yA a) / s (y b - y a) = h a b * h b a := by
    intro a b hab
    have hne : b ≠ a := ne_of_gt (Finset.mem_Ioi.mp hab)
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp only [yA, h, ha, hb, ↓reduceIte]
    · simp [div_self (hy b a hne)]
    · have h1 : (y b - α) - y a = -(y a - y b + α) := by ring
      have h2 : y b - y a = -(y a - y b) := by ring
      rw [h1, h2, hs.odd, hs.odd, neg_div_neg_eq]
      simp
    · have h1 : y b - (y a - α) = y b - y a + α := by ring
      rw [h1]
      simp
    · have hsub : (y b - α) - (y a - α) = y b - y a := by ring
      rw [hsub, div_self (hy b a hne)]
      simp
  have hratio :
      (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, s (yA b - yA a)) /
          (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, s (y b - y a)) =
        ∏ a ∈ A, ∏ b ∈ Finset.univ \ A, s (y a - y b + α) / s (y a - y b) := by
    simp_rw [← Finset.prod_div_distrib]
    rw [Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b hb ↦ hpair a b hb]
    rw [prod_Ioi_mul_eq_prod_univ h (fun a ↦ by simp [h])]
    exact prod_ite_mem_notMem A _
  rw [← hratio, mul_div_cancel₀ _ hbase_ne]

private lemma sum_add_ite_eq {K : Type*} [Ring K] {n r : ℕ}
    (base : Fin n → K) (α : K) (I : Finset (Fin n)) (hI : I.card = r) :
    (∑ j : Fin n, (base j + if j ∈ I then 0 else α)) =
      (∑ j : Fin n, base j) + ((n - r : ℕ) : K) * α := by
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
  have hmem : (∑ j ∈ Finset.univ.filter (· ∈ I), (if j ∈ I then (0 : K) else α)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  have hnot : (∑ j ∈ Finset.univ.filter (· ∉ I), (if j ∈ I then (0 : K) else α)) =
      ((Finset.univ \ I).card : K) * α := by
    have hfilt : Finset.univ.filter (· ∉ I) = Finset.univ \ I := by
      ext j
      simp
    rw [hfilt]
    have hcongr : (∑ j ∈ Finset.univ \ I, (if j ∈ I then (0 : K) else α)) =
        ∑ _ ∈ Finset.univ \ I, α :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hmem, zero_add, hnot, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin, hI]

private lemma prod_denom_zShift {K : Type*} [Field K] {s : K → K} {n : ℕ}
    (z y : Fin n → K) (α : K) (I : Finset (Fin n))
    (hzyα : ∀ i a, s (z i - y a + α) ≠ 0) :
    (∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) /
        (∏ i : Fin n, ∏ a : Fin n, s ((if i ∈ I then z i else z i + α) - y a)) =
      ∏ i ∈ I, ∏ a : Fin n, s (z i - y a + α) / s (z i - y a) := by
  have hnum_split :
      (∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) =
        (∏ i ∈ I, ∏ a : Fin n, s (z i - y a + α)) *
          (∏ i ∈ Finset.univ \ I, ∏ a : Fin n, s (z i - y a + α)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
  have hden_split :
      (∏ i : Fin n, ∏ a : Fin n, s ((if i ∈ I then z i else z i + α) - y a)) =
        (∏ i ∈ I, ∏ a : Fin n, s (z i - y a)) *
          (∏ i ∈ Finset.univ \ I, ∏ a : Fin n, s (z i - y a + α)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun a _ ↦ ?_
      simp [hi]
    · refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun a _ ↦ ?_
      simp [(Finset.mem_sdiff.mp hi).2, add_sub_right_comm]
  have hcompl_ne : (∏ i ∈ Finset.univ \ I, ∏ a : Fin n, s (z i - y a + α)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzyα i a
  rw [hnum_split, hden_split, mul_div_mul_right _ _ hcompl_ne]
  simp_rw [Finset.prod_div_distrib]

private lemma prod_denom_yShift {K : Type*} [Field K] {s : K → K} {n : ℕ}
    (z y : Fin n → K) (α : K) (A : Finset (Fin n))
    (hzyα : ∀ i a, s (z i - y a + α) ≠ 0) :
    (∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) /
        (∏ i : Fin n, ∏ a : Fin n, s (z i - (if a ∈ A then y a else y a - α))) =
      ∏ a ∈ A, ∏ i : Fin n, s (z i - y a + α) / s (z i - y a) := by
  rw [Finset.prod_comm, Finset.prod_comm (f := fun i a ↦ s (z i - _))]
  have hnum_split :
      (∏ a : Fin n, ∏ i : Fin n, s (z i - y a + α)) =
        (∏ a ∈ A, ∏ i : Fin n, s (z i - y a + α)) *
          (∏ a ∈ Finset.univ \ A, ∏ i : Fin n, s (z i - y a + α)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
  have hden_split :
      (∏ a : Fin n, ∏ i : Fin n, s (z i - (if a ∈ A then y a else y a - α))) =
        (∏ a ∈ A, ∏ i : Fin n, s (z i - y a)) *
          (∏ a ∈ Finset.univ \ A, ∏ i : Fin n, s (z i - y a + α)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      simp [ha]
    · refine Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      simp [(Finset.mem_sdiff.mp ha).2, sub_sub_eq_add_sub, add_sub_right_comm]
  have hcompl_ne : (∏ a ∈ Finset.univ \ A, ∏ i : Fin n, s (z i - y a + α)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hzyα i a
  rw [hnum_split, hden_split, mul_div_mul_right _ _ hcompl_ne]
  simp_rw [Finset.prod_div_distrib]

private lemma det_rowSwitch_frobenius {K : Type*} [Field K] [NeZero (2 : K)]
    {s : K → K} (hs : IsRiemannOdd s) {n r : ℕ} (hn : 0 < n) (z y : Fin n → K) (α lam : K)
    (hz : ∀ i j, i ≠ j → s (z i - z j) ≠ 0)
    (hzy : ∀ i a, s (z i - y a) ≠ 0) (hzyα : ∀ i a, s (z i - y a + α) ≠ 0)
    (I : Finset (Fin n)) (hIcard : I.card = r)
    (hlamI : ∀ k : Fin n, s (lam + ∑ j ∈ Finset.univ.filter (k ≤ ·),
      ((if j ∈ I then z j else z j + α) - y j)) ≠ 0) :
    (Matrix.of fun i a ↦
        if i ∈ I then s (z i - y a + lam) / s (z i - y a)
        else s (z i - y a + α + lam) / s (z i - y a + α)).det =
      (s lam ^ (n - 1) * s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (s (z i - z j) * s (y j - y i))) /
            ∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) *
        ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, s (z i - z j - α) / s (z i - z j)) *
          ∏ a : Fin n, s (z i - y a + α) / s (z i - y a)) := by
  let zI : Fin n → K := fun i ↦ if i ∈ I then z i else z i + α
  have hmat : (Matrix.of fun i a ↦
        if i ∈ I then s (z i - y a + lam) / s (z i - y a)
        else s (z i - y a + α + lam) / s (z i - y a + α)) = frobeniusMatrix s zI y lam := by
    ext i a
    by_cases hi : i ∈ I
    · simp [zI, hi]
    · simp only [zI, hi, ↓reduceIte, Matrix.of_apply, frobeniusMatrix_apply]
      rw [show z i + α - y a + lam = z i - y a + α + lam by ring,
        show z i + α - y a = z i - y a + α by ring]
  have hzIy : ∀ i a : Fin n, s (zI i - y a) ≠ 0 := fun i a ↦ by
    by_cases hi : i ∈ I
    · simpa [zI, hi] using hzy i a
    · simpa [zI, hi, add_sub_right_comm] using hzyα i a
  have hsum_z : (∑ j : Fin n, (zI j - y j)) =
      (∑ j : Fin n, (z j - y j)) + ((n - r : ℕ) : K) * α := by
    have hterm : ∀ j : Fin n, zI j - y j = (z j - y j) + (if j ∈ I then 0 else α) := fun j ↦ by
      by_cases hj : j ∈ I
      · simp [zI, hj]
      · simp only [zI, hj, ↓reduceIte]
        abel
    simp_rw [hterm]
    exact sum_add_ite_eq (fun j ↦ z j - y j) α I hIcard
  rw [hmat, det_frobeniusMatrix hs hn zI y lam hzIy hlamI, hsum_z, ← add_assoc]
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_Ioi_zShift hs z α I hz]
  have hden := prod_denom_zShift z y α I hzyα
  have hden_I_ne : (∏ i : Fin n, ∏ a : Fin n, s (zI i - y a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzIy i a
  have hden_α_ne : (∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzyα i a
  set pref : K :=
    s lam ^ (n - 1) * s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) *
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (y j - y i))
  set PZ : K := ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, s (z i - z j - α) / s (z i - z j)
  set DI : K := ∏ i : Fin n, ∏ a : Fin n, s (zI i - y a)
  set Dα : K := ∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)
  have hLHS_eq :
      s lam ^ (n - 1) * s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) *
          (((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) * PZ) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (y j - y i)) / DI =
        (pref * PZ) / DI := by
    dsimp only [pref]
    ring
  have hRHS_eq :
      (pref / Dα) * (PZ * ∏ i ∈ I, ∏ a : Fin n, s (z i - y a + α) / s (z i - y a)) =
        (pref / Dα) * (PZ * (Dα / DI)) := by
    rw [← hden]
  change (s lam ^ (n - 1) * s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) *
      (((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) * PZ) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (y j - y i)) / DI) =
    (pref / Dα) * (PZ * ∏ i ∈ I, ∏ a : Fin n, s (z i - y a + α) / s (z i - y a))
  rw [hLHS_eq, hRHS_eq]
  field_simp [hden_I_ne, hden_α_ne]

private lemma det_colSwitch_frobenius {K : Type*} [Field K] [NeZero (2 : K)]
    {s : K → K} (hs : IsRiemannOdd s) {n r : ℕ} (hn : 0 < n) (z y : Fin n → K) (α lam : K)
    (hy : ∀ a b, a ≠ b → s (y a - y b) ≠ 0)
    (hzy : ∀ i a, s (z i - y a) ≠ 0) (hzyα : ∀ i a, s (z i - y a + α) ≠ 0)
    (A : Finset (Fin n)) (hAcard : A.card = r)
    (hlamA : ∀ k : Fin n, s (lam + ∑ a ∈ Finset.univ.filter (k ≤ ·),
      (z a - (if a ∈ A then y a else y a - α))) ≠ 0) :
    (Matrix.of fun i a ↦
        if a ∈ A then s (z i - y a + lam) / s (z i - y a)
        else s (z i - y a + α + lam) / s (z i - y a + α)).det =
      (s lam ^ (n - 1) * s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (s (z i - z j) * s (y j - y i))) /
            ∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) *
        ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A, s (y a - y b + α) / s (y a - y b)) *
          ∏ i : Fin n, s (z i - y a + α) / s (z i - y a)) := by
  let yA : Fin n → K := fun a ↦ if a ∈ A then y a else y a - α
  have hmat : (Matrix.of fun i a ↦
        if a ∈ A then s (z i - y a + lam) / s (z i - y a)
        else s (z i - y a + α + lam) / s (z i - y a + α)) = frobeniusMatrix s z yA lam := by
    ext i a
    by_cases ha : a ∈ A
    · simp [yA, ha]
    · simp [yA, ha, sub_sub_eq_add_sub, add_sub_right_comm, add_assoc]
  have hzyA : ∀ i a : Fin n, s (z i - yA a) ≠ 0 := fun i a ↦ by
    by_cases ha : a ∈ A
    · simpa [yA, ha] using hzy i a
    · simpa [yA, ha, sub_sub_eq_add_sub, add_sub_right_comm] using hzyα i a
  have hsum_y : (∑ a : Fin n, (z a - yA a)) =
      (∑ a : Fin n, (z a - y a)) + ((n - r : ℕ) : K) * α := by
    have hterm : ∀ a : Fin n, z a - yA a = (z a - y a) + (if a ∈ A then 0 else α) := fun a ↦ by
      by_cases ha : a ∈ A
      · simp [yA, ha]
      · simp only [yA, ha, ↓reduceIte]
        abel
    simp_rw [hterm]
    exact sum_add_ite_eq (fun a ↦ z a - y a) α A hAcard
  rw [hmat, det_frobeniusMatrix hs hn z yA lam hzyA hlamA, hsum_y, ← add_assoc]
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_Ioi_yShift hs y α A hy]
  have hden := prod_denom_yShift z y α A hzyα
  have hden_A_ne : (∏ i : Fin n, ∏ a : Fin n, s (z i - yA a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzyA i a
  have hden_α_ne : (∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzyα i a
  set pref : K :=
    s lam ^ (n - 1) * s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) *
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (y j - y i))
  set PA : K := ∏ a ∈ A, ∏ b ∈ Finset.univ \ A, s (y a - y b + α) / s (y a - y b)
  set DA : K := ∏ i : Fin n, ∏ a : Fin n, s (z i - yA a)
  set Dα : K := ∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)
  have hLHS_eq :
      s lam ^ (n - 1) * s (lam + ∑ a, (z a - y a) + ((n - r : ℕ) : K) * α) *
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) *
            ((∏ a : Fin n, ∏ b ∈ Finset.Ioi a, s (y b - y a)) * PA)) / DA =
        (pref * PA) / DA := by
    dsimp only [pref]
    ring
  have hRHS_eq :
      (pref / Dα) * (PA * ∏ a ∈ A, ∏ i : Fin n, s (z i - y a + α) / s (z i - y a)) =
        (pref / Dα) * (PA * (Dα / DA)) := by
    rw [← hden]
  change (s lam ^ (n - 1) * s (lam + ∑ a, (z a - y a) + ((n - r : ℕ) : K) * α) *
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, s (z i - z j)) *
        ((∏ a : Fin n, ∏ b ∈ Finset.Ioi a, s (y b - y a)) * PA)) / DA) =
    (pref / Dα) * (PA * ∏ a ∈ A, ∏ i : Fin n, s (z i - y a + α) / s (z i - y a))
  rw [hLHS_eq, hRHS_eq]
  field_simp [hden_A_ne, hden_α_ne]

/-- Algebraic Kajihara–Noumi kernel function identity over any field `K` with `2 ≠ 0`, given an
auxiliary shift `lam : K` keeping all Frobenius determinant denominators and tail shifts nonzero. -/
theorem kajihara_noumi_kernel_identity_of_ne_zero {K : Type*} [Field K] [NeZero (2 : K)]
    {s : K → K} (hs : IsRiemannOdd s) {n r : ℕ} (z y : Fin n → K) (α lam : K)
    (hz : ∀ i j, i ≠ j → s (z i - z j) ≠ 0)
    (hy : ∀ a b, a ≠ b → s (y a - y b) ≠ 0)
    (hzy : ∀ i a, s (z i - y a) ≠ 0)
    (hzyα : ∀ i a, s (z i - y a + α) ≠ 0)
    (hlam₀ : s lam ≠ 0)
    (hlam_sum : s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) ≠ 0)
    (hlamI : ∀ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      ∀ k : Fin n, s (lam + ∑ j ∈ Finset.univ.filter (k ≤ ·),
        ((if j ∈ I then z j else z j + α) - y j)) ≠ 0)
    (hlamA : ∀ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      ∀ k : Fin n, s (lam + ∑ a ∈ Finset.univ.filter (k ≤ ·),
        (z a - (if a ∈ A then y a else y a - α))) ≠ 0) :
    kernelSumLHS s n r z y α = kernelSumRHS s n r z y α := by
  by_cases hn : n = 0
  · subst hn
    simp only [kernelSumLHS, kernelSumRHS]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hI0 : I = ∅ := by
      ext x
      exact Fin.elim0 x
    simp [hI0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let U : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i a ↦ s (z i - y a + α + lam) / s (z i - y a + α)
  let V : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i a ↦ s (z i - y a + lam) / s (z i - y a)
  have hpoly :
      (∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          (Matrix.of fun i a ↦ if i ∈ I then V i a else U i a).det) =
        ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          (Matrix.of fun i a ↦ if a ∈ A then V i a else U i a).det := by
    rw [← coeff_det_add_X_smul_row U V r, coeff_det_add_X_smul_col U V r]
  let cCommon : K :=
    s lam ^ (n - 1) * s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (s (z i - z j) * s (y j - y i))) /
        ∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)
  have hcCommon_ne : cCommon ≠ 0 := by
    have hpow : s lam ^ (n - 1) ≠ 0 := pow_ne_zero _ hlam₀
    have hIoi_ne : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (s (z i - z j) * s (y j - y i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        mul_ne_zero (hz i j (ne_of_lt (Finset.mem_Ioi.mp hj)))
          (hy j i (ne_of_gt (Finset.mem_Ioi.mp hj)))
    have hden_ne : (∏ i : Fin n, ∏ a : Fin n, s (z i - y a + α)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun a _ ↦ hzyα i a
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hpow hlam_sum) hIoi_ne) hden_ne
  have hLHS_det : ∀ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      (Matrix.of fun i a ↦ if i ∈ I then V i a else U i a).det =
        cCommon * ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, s (z i - z j - α) / s (z i - z j)) *
          ∏ a : Fin n, s (z i - y a + α) / s (z i - y a)) := fun I hI ↦
    det_rowSwitch_frobenius hs hn_pos z y α lam hz hzy hzyα I
      (Finset.mem_powersetCard.mp hI).2 (hlamI I hI)
  have hRHS_det : ∀ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      (Matrix.of fun i a ↦ if a ∈ A then V i a else U i a).det =
        cCommon * ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A, s (y a - y b + α) / s (y a - y b)) *
          ∏ i : Fin n, s (z i - y a + α) / s (z i - y a)) := fun A hA ↦
    det_colSwitch_frobenius hs hn_pos z y α lam hy hzy hzyα A
      (Finset.mem_powersetCard.mp hA).2 (hlamA A hA)
  rw [Finset.sum_congr rfl hLHS_det, Finset.sum_congr rfl hRHS_det, ← Finset.mul_sum,
    ← Finset.mul_sum] at hpoly
  exact mul_left_cancel₀ hcCommon_ne hpoly

private lemma eventually_codiscrete_forall_add_ne_zero {s : ℂ → ℂ}
    (hs_diff : Differentiable ℂ s) {w₀ : ℂ} (hw₀ : s w₀ ≠ 0) (S : Finset ℂ) :
    ∀ᶠ z in Filter.codiscrete ℂ, ∀ c ∈ S, s (z + c) ≠ 0 := by
  rw [Finset.eventually_all]
  intro c _
  have hana : AnalyticOnNhd ℂ (fun z : ℂ ↦ s (z + c)) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (hs_diff.comp (differentiable_id.add_const c))
  have hne : ¬ Set.EqOn (fun z : ℂ ↦ s (z + c)) 0 Set.univ := by
    intro heq
    have hw := heq (Set.mem_univ (w₀ - c))
    simp only [Pi.zero_apply, sub_add_cancel] at hw
    exact hw₀ hw
  simpa [Filter.codiscrete] using
    (hana.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left hne

private lemma exists_add_ne_zero_of_differentiable {s : ℂ → ℂ}
    (hs_diff : Differentiable ℂ s) {w₀ : ℂ} (hw₀ : s w₀ ≠ 0) (S : Finset ℂ) :
    ∃ lam : ℂ, ∀ c ∈ S, s (lam + c) ≠ 0 := by
  have hev : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), ∀ c ∈ S, s (lam + c) ≠ 0 :=
    (eventually_codiscrete_forall_add_ne_zero hs_diff hw₀ S).filter_mono
      (nhdsNE_le_codiscrete 0)
  exact hev.exists

/-- **Kajihara–Noumi kernel function identity**: for any entire function `s : ℂ → ℂ`
satisfying `IsRiemannOdd s`, any `n r : ℕ`, `z y : Fin n → ℂ`, and `α : ℂ`, assuming only that
all fixed denominators `s (z i - z j)` (`i ≠ j`), `s (y a - y b)` (`a ≠ b`), and `s (z i - y a)`
are nonzero, we have `kernelSumLHS s n r z y α = kernelSumRHS s n r z y α`. -/
theorem kajihara_noumi_kernel_identity {s : ℂ → ℂ} (hs : IsRiemannOdd s)
    (hs_diff : Differentiable ℂ s) (n r : ℕ) (z y : Fin n → ℂ) (α : ℂ)
    (hz : ∀ i j, i ≠ j → s (z i - z j) ≠ 0)
    (hy : ∀ a b, a ≠ b → s (y a - y b) ≠ 0)
    (hzy : ∀ i a, s (z i - y a) ≠ 0) :
    kernelSumLHS s n r z y α = kernelSumRHS s n r z y α := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp only [kernelSumLHS, kernelSumRHS]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hI0 : I = ∅ := by
      ext x
      exact Fin.elim0 x
    simp [hI0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hw₀ : s (z i₀ - y i₀) ≠ 0 := hzy i₀ i₀
  let G : Set ℂ := {α' : ℂ | ∀ i a : Fin n, s (z i - y a + α') ≠ 0}
  have hG_cod : ∀ᶠ α' in Filter.codiscrete ℂ, α' ∈ G := by
    let Sα : Finset ℂ := (Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ z p.1 - y p.2)
    filter_upwards [eventually_codiscrete_forall_add_ne_zero hs_diff hw₀ Sα] with α' hα' i a
    have hmem : z i - y a ∈ Sα := Finset.mem_image.mpr ⟨(i, a), Finset.mem_univ _, rfl⟩
    simpa [add_comm] using hα' (z i - y a) hmem
  have hG_dense : Dense G := fun α₀ ↦ by
    have hev : ∀ᶠ α' in 𝓝[≠] α₀, α' ∈ G := hG_cod.filter_mono (nhdsNE_le_codiscrete α₀)
    exact closure_mono Set.sdiff_subset (mem_closure_ne_iff_frequently_within.mpr hev.frequently)
  have hG_eq : Set.EqOn (kernelSumLHS s n r z y) (kernelSumRHS s n r z y) G := by
    intro α' hα'
    let P := Finset.powersetCard r (Finset.univ : Finset (Fin n))
    let S₁ : Finset ℂ := {0, (∑ j, (z j - y j)) + ((n - r : ℕ) : ℂ) * α'}
    let S₂ : Finset ℂ :=
      (P ×ˢ (Finset.univ : Finset (Fin n))).image fun p ↦
        ∑ j ∈ Finset.univ.filter (p.2 ≤ ·), ((if j ∈ p.1 then z j else z j + α') - y j)
    let S₃ : Finset ℂ :=
      (P ×ˢ (Finset.univ : Finset (Fin n))).image fun p ↦
        ∑ a ∈ Finset.univ.filter (p.2 ≤ ·), (z a - (if a ∈ p.1 then y a else y a - α'))
    obtain ⟨lam, hlam⟩ := exists_add_ne_zero_of_differentiable hs_diff hw₀ (S₁ ∪ S₂ ∪ S₃)
    have hlam₀ : s lam ≠ 0 := by
      simpa using hlam 0 (by simp [S₁])
    have hlam_sum : s (lam + ∑ j, (z j - y j) + ((n - r : ℕ) : ℂ) * α') ≠ 0 := by
      have hm : (∑ j, (z j - y j)) + ((n - r : ℕ) : ℂ) * α' ∈ S₁ ∪ S₂ ∪ S₃ := by simp [S₁]
      simpa [add_assoc] using hlam _ hm
    have hlamI : ∀ I ∈ P, ∀ k : Fin n,
        s (lam + ∑ j ∈ Finset.univ.filter (k ≤ ·),
          ((if j ∈ I then z j else z j + α') - y j)) ≠ 0 := by
      intro I hI k
      have hm :
          (∑ j ∈ Finset.univ.filter (k ≤ ·), ((if j ∈ I then z j else z j + α') - y j)) ∈
            S₁ ∪ S₂ ∪ S₃ :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(I, k), Finset.mem_product.mpr ⟨hI, Finset.mem_univ _⟩, rfl⟩))
      exact hlam _ hm
    have hlamA : ∀ A ∈ P, ∀ k : Fin n,
        s (lam + ∑ a ∈ Finset.univ.filter (k ≤ ·),
          (z a - (if a ∈ A then y a else y a - α'))) ≠ 0 := by
      intro A hA k
      have hm :
          (∑ a ∈ Finset.univ.filter (k ≤ ·), (z a - (if a ∈ A then y a else y a - α'))) ∈
            S₁ ∪ S₂ ∪ S₃ :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(A, k), Finset.mem_product.mpr ⟨hA, Finset.mem_univ _⟩, rfl⟩)
      exact hlam _ hm
    exact kajihara_noumi_kernel_identity_of_ne_zero hs z y α' lam hz hy hzy hα' hlam₀ hlam_sum
      hlamI hlamA
  have hs_cont : Continuous s := hs_diff.continuous
  have hcontL : Continuous (kernelSumLHS s n r z y) := by
    unfold kernelSumLHS
    refine continuous_finsetSum _ fun I _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetProd _ fun j _ ↦ ?_
      exact (hs_cont.comp (continuous_const.sub continuous_id)).div_const _
    · refine continuous_finsetProd _ fun a _ ↦ ?_
      exact (hs_cont.comp (continuous_const.add continuous_id)).div_const _
  have hcontR : Continuous (kernelSumRHS s n r z y) := by
    unfold kernelSumRHS
    refine continuous_finsetSum _ fun A _ ↦ continuous_finsetProd _ fun a _ ↦ ?_
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetProd _ fun b _ ↦ ?_
      exact (hs_cont.comp (continuous_const.add continuous_id)).div_const _
    · refine continuous_finsetProd _ fun i _ ↦ ?_
      exact (hs_cont.comp (continuous_const.add continuous_id)).div_const _
  exact congrFun (hcontL.ext_on hG_dense hcontR hG_eq) α

/-! ### Rational, trigonometric, and elliptic specializations -/

/-- **Rational Kajihara–Noumi kernel function identity**: specialization of
`kernelSumLHS = kernelSumRHS` to `s = id` over any field `K` of characteristic `0`. -/
theorem kajihara_noumi_kernel_identity_rational {K : Type*} [Field K] [CharZero K]
    (n r : ℕ) (z y : Fin n → K) (α : K)
    (hz : ∀ i j, i ≠ j → z i - z j ≠ 0)
    (hy : ∀ a b, a ≠ b → y a - y b ≠ 0)
    (hzy : ∀ i a, z i - y a ≠ 0) :
    kernelSumLHS (id : K → K) n r z y α = kernelSumRHS (id : K → K) n r z y α := by
  classical
  let lhsPoly : K[X] :=
    ∑ I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I,
          Polynomial.C (z i - z j)⁻¹ * (Polynomial.C (z i - z j) - Polynomial.X)) *
        ∏ a : Fin n, Polynomial.C (z i - y a)⁻¹ * (Polynomial.C (z i - y a) + Polynomial.X))
  let rhsPoly : K[X] :=
    ∑ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A,
          Polynomial.C (y a - y b)⁻¹ * (Polynomial.C (y a - y b) + Polynomial.X)) *
        ∏ i : Fin n, Polynomial.C (z i - y a)⁻¹ * (Polynomial.C (z i - y a) + Polynomial.X))
  have hlhs_eval : ∀ α' : K, lhsPoly.eval α' = kernelSumLHS (id : K → K) n r z y α' := by
    intro α'
    change (Polynomial.evalRingHom α') lhsPoly = kernelSumLHS (id : K → K) n r z y α'
    simp only [lhsPoly, map_sum, map_prod, map_mul, map_sub, map_add]
    simp [kernelSumLHS, div_eq_inv_mul]
  have hrhs_eval : ∀ α' : K, rhsPoly.eval α' = kernelSumRHS (id : K → K) n r z y α' := by
    intro α'
    change (Polynomial.evalRingHom α') rhsPoly = kernelSumRHS (id : K → K) n r z y α'
    simp only [rhsPoly, map_sum, map_prod, map_mul, map_add]
    simp [kernelSumRHS, div_eq_inv_mul]
  let badα : Finset K :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ -(z p.1 - y p.2)
  have hinf : Set.Infinite {α' : K | lhsPoly.eval α' = rhsPoly.eval α'} := by
    refine (Set.infinite_univ.sdiff badα.finite_toSet).mono ?_
    rintro α' ⟨_, hnot⟩
    have hzyα' : ∀ i a : Fin n, z i - y a + α' ≠ 0 := by
      intro i a h0
      apply hnot
      refine Finset.mem_image.mpr ⟨(i, a), Finset.mem_univ _, ?_⟩
      exact (eq_neg_of_add_eq_zero_right h0).symm
    let P := Finset.powersetCard r (Finset.univ : Finset (Fin n))
    let S₁ : Finset K := {0, -((∑ j, (z j - y j)) + ((n - r : ℕ) : K) * α')}
    let S₂ : Finset K :=
      (P ×ˢ (Finset.univ : Finset (Fin n))).image fun p ↦
        -∑ j ∈ Finset.univ.filter (p.2 ≤ ·), ((if j ∈ p.1 then z j else z j + α') - y j)
    let S₃ : Finset K :=
      (P ×ˢ (Finset.univ : Finset (Fin n))).image fun p ↦
        -∑ a ∈ Finset.univ.filter (p.2 ≤ ·), (z a - (if a ∈ p.1 then y a else y a - α'))
    obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset (S₁ ∪ S₂ ∪ S₃)
    have hlam₀ : (lam : K) ≠ 0 := by
      intro h0
      apply hlam
      simp [S₁, h0]
    have hlam_sum : lam + ∑ j, (z j - y j) + ((n - r : ℕ) : K) * α' ≠ 0 := by
      intro h0
      apply hlam
      have heq : lam = -((∑ j, (z j - y j)) + ((n - r : ℕ) : K) * α') := by
        linear_combination h0
      simp [S₁, heq]
    have hlamI : ∀ I ∈ P, ∀ k : Fin n,
        lam + ∑ j ∈ Finset.univ.filter (k ≤ ·),
          ((if j ∈ I then z j else z j + α') - y j) ≠ 0 := by
      intro I hI k h0
      apply hlam
      refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(I, k), Finset.mem_product.mpr ⟨hI, Finset.mem_univ _⟩, ?_⟩))
      exact (eq_neg_of_add_eq_zero_left h0).symm
    have hlamA : ∀ A ∈ P, ∀ k : Fin n,
        lam + ∑ a ∈ Finset.univ.filter (k ≤ ·),
          (z a - (if a ∈ A then y a else y a - α')) ≠ 0 := by
      intro A hA k h0
      apply hlam
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(A, k), Finset.mem_product.mpr ⟨hA, Finset.mem_univ _⟩, ?_⟩)
      exact (eq_neg_of_add_eq_zero_left h0).symm
    change lhsPoly.eval α' = rhsPoly.eval α'
    rw [hlhs_eval, hrhs_eval]
    exact kajihara_noumi_kernel_identity_of_ne_zero isRiemannOdd_id z y α' lam hz hy hzy hzyα'
      hlam₀ hlam_sum hlamI hlamA
  have hpoly_eq : lhsPoly = rhsPoly := Polynomial.eq_of_infinite_eval_eq lhsPoly rhsPoly hinf
  rw [← hlhs_eval, ← hrhs_eval, hpoly_eq]

/-- **Trigonometric Kajihara–Noumi kernel function identity**: specialization to
`s z = Complex.sin (β * z)`. -/
theorem kajihara_noumi_kernel_identity_trig (β : ℂ) (n r : ℕ) (z y : Fin n → ℂ) (α : ℂ)
    (hz : ∀ i j, i ≠ j → Complex.sin (β * (z i - z j)) ≠ 0)
    (hy : ∀ a b, a ≠ b → Complex.sin (β * (y a - y b)) ≠ 0)
    (hzy : ∀ i a, Complex.sin (β * (z i - y a)) ≠ 0) :
    kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r z y α =
      kernelSumRHS (fun w ↦ Complex.sin (β * w)) n r z y α :=
  kajihara_noumi_kernel_identity (isRiemannOdd_sin_mul β)
    (Complex.differentiable_sin.comp (differentiable_id.const_mul β)) n r z y α hz hy hzy

/-- **Elliptic Kajihara–Noumi kernel function identity**: specialization to
`s = EllipticGamma.oddTheta r τ` for `r ≠ 0` and `0 < τ.im`. -/
theorem kajihara_noumi_kernel_identity_elliptic {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im)
    (n k : ℕ) (z y : Fin n → ℂ) (α : ℂ)
    (hz : ∀ i j, i ≠ j → EllipticGamma.oddTheta r τ (z i - z j) ≠ 0)
    (hy : ∀ a b, a ≠ b → EllipticGamma.oddTheta r τ (y a - y b) ≠ 0)
    (hzy : ∀ i a, EllipticGamma.oddTheta r τ (z i - y a) ≠ 0) :
    kernelSumLHS (EllipticGamma.oddTheta r τ) n k z y α =
      kernelSumRHS (EllipticGamma.oddTheta r τ) n k z y α :=
  kajihara_noumi_kernel_identity (isRiemannOdd_oddTheta hr hτ)
    (EllipticGamma.differentiable_oddTheta hr hτ) n k z y α hz hy hzy

end KernelIdentity

end Papers.arxiv_2303_07350
