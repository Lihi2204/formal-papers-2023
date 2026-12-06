module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Vandermonde–Accumulation Determinant System and Last-Row Minors

For integers $m = n + 1$ ($n \in \mathbb{N}$), a commutative ring $R$ (or field $K$), step
probabilities $f, F : \mathbb{Z} \to R$, and root parameters $\alpha : \mathrm{Fin}\,n \to R$,
this module formalizes the $m \times m$ linear system matrix $A$, its factorization $A = V U$,
its determinant formula, and the last-row minor recurrences.

## Main declarations

* **System matrix & determinant**: `survivalSystemMatrix`, `extendedVandermonde`,
  `stepAccumMatrix`, `survivalSystemMatrix_eq_vandermonde_mul`,
  `isLowerTriangular_stepAccumMatrix`, `det_stepAccumMatrix_self`, `det_stepAccumMatrix`,
  `det_extendedVandermonde`, `det_survivalSystemMatrix`, `det_survivalSystemMatrix_ne_zero`.
* **Last-row minors & recurrences**: `lastRowMinor`,
  `adjugate_last_eq_neg_one_pow_mul_lastRowMinor`, `lastRowMinor_rec_self`,
  `lastRowMinor_rec_ring`, `lastRowMinor_rec`, `lastRowMinor_zero`, `lastRowMinor_one`,
  `lastRowMinor_two`, `lastRowMinor_last`.

## Source correspondence

* `sn-article.tex` (compiled text before `\end{document}`):
  - Eq. `(22)` (lines 326–352): `survivalSystemMatrix`, `extendedVandermonde`,
    `stepAccumMatrix`, `survivalSystemMatrix_eq_vandermonde_mul`, `det_survivalSystemMatrix`.
  - Lemma 2 (lines 431–458): `lastRowMinor`, `det_survivalSystemMatrix`,
    `lastRowMinor_rec_ring`, `lastRowMinor_rec`, `lastRowMinor_zero`, `lastRowMinor_one`,
    `lastRowMinor_two`, `lastRowMinor_last`.

## Formalization Notes

* In Lemma 2 (lines 443, 447, 448, 455), $\kappa$ in $M_{\kappa, 1}$, $M_{\kappa, 2}$, and
  $M_{\kappa, \kappa-2}$ is a typographical slip for $m$.
-/

public section

namespace Papers.arxiv_2306_16897

open scoped BigOperators Matrix


open Matrix Polynomial

/-! ### 1. System Matrix, Factorization, and Determinant -/

section SystemMatrix

variable {R : Type*} [CommRing R]

/-- The $(n + 1) \times (n + 1)$ linear system matrix for survival probabilities:
row $i < n$, column $c$ is $\sum_{j=0}^{n-c} \alpha_i^{j+c} F(-(n+1) + j)$, and the last
row `Fin.last n`, column $c$ is $\sum_{j=c+1}^{n+1} (j - c) f(-j)$. -/
@[expose, nolint defsWithUnderscore]
def survivalSystemMatrix {n : ℕ} (f F : ℤ → R) (α : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i c : Fin (n + 1)) ↦ if hi : (i : ℕ) < n then
    ∑ j ∈ Finset.range (n - (c : ℕ) + 1), α ⟨i, hi⟩ ^ (j + (c : ℕ)) * F (-(n + 1 : ℤ) + j) else
    ∑ j ∈ Finset.Icc ((c : ℕ) + 1) (n + 1), ((j - (c : ℕ) : ℕ) : R) * f (-(j : ℤ))

/-- Definitional unfolding of `survivalSystemMatrix`. -/
theorem survivalSystemMatrix_def {n : ℕ} (f F : ℤ → R) (α : Fin n → R) :
    survivalSystemMatrix f F α = Matrix.of fun (i c : Fin (n + 1)) ↦ if hi : (i : ℕ) < n then
      ∑ j ∈ Finset.range (n - (c : ℕ) + 1), α ⟨i, hi⟩ ^ (j + (c : ℕ)) * F (-(n + 1 : ℤ) + j) else
      ∑ j ∈ Finset.Icc ((c : ℕ) + 1) (n + 1), ((j - (c : ℕ) : ℕ) : R) * f (-(j : ℤ)) := rfl

/-- Entry of `survivalSystemMatrix` on a non-last row `i.castSucc`. -/
@[simp, grind =]
theorem survivalSystemMatrix_castSucc {n : ℕ} (f F : ℤ → R) (α : Fin n → R)
    (i : Fin n) (c : Fin (n + 1)) : survivalSystemMatrix f F α i.castSucc c = ∑ j ∈ Finset.range
      (n - (c : ℕ) + 1), α i ^ (j + (c : ℕ)) * F (-(n + 1 : ℤ) + j) := by
  simp [survivalSystemMatrix, i.isLt]

/-- Entry of `survivalSystemMatrix` on the last row `Fin.last n`. -/
@[simp, grind =]
theorem survivalSystemMatrix_last {n : ℕ} (f F : ℤ → R) (α : Fin n → R) (c : Fin (n + 1)) :
    survivalSystemMatrix f F α (Fin.last n) c = ∑ j ∈ Finset.Icc ((c : ℕ) + 1) (n + 1),
      ((j - (c : ℕ) : ℕ) : R) * f (-(j : ℤ)) := by simp [survivalSystemMatrix]

/-- Entry of `survivalSystemMatrix` on a row `i` with `(i : ℕ) < n`. -/
theorem survivalSystemMatrix_apply_of_lt {n : ℕ} (f F : ℤ → R) (α : Fin n → R)
    {i : Fin (n + 1)} (hi : (i : ℕ) < n) (c : Fin (n + 1)) : survivalSystemMatrix f F α i c =
      ∑ j ∈ Finset.range (n - (c : ℕ) + 1), α ⟨i, hi⟩ ^ (j + (c : ℕ)) * F (-(n + 1 : ℤ) + j) := by
  simp [survivalSystemMatrix, hi]

/-- Extended $(n + 1) \times (n + 1)$ Vandermonde matrix with nodes `Fin.snoc α 1`. -/
@[expose, nolint defsWithUnderscore]
def extendedVandermonde {n : ℕ} (α : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.vandermonde (Fin.snoc α 1)

/-- Definitional unfolding of `extendedVandermonde`. -/
theorem extendedVandermonde_def {n : ℕ} (α : Fin n → R) :
    extendedVandermonde α = Matrix.vandermonde (Fin.snoc α 1) := rfl

/-- Entry of `extendedVandermonde` on a non-last row `i.castSucc`. -/
@[simp, grind =]
theorem extendedVandermonde_castSucc {n : ℕ} (α : Fin n → R) (i : Fin n) (k : Fin (n + 1)) :
    extendedVandermonde α i.castSucc k = α i ^ (k : ℕ) := by simp [extendedVandermonde]

/-- Entry of `extendedVandermonde` on the last row `Fin.last n`. -/
@[simp, grind =]
theorem extendedVandermonde_last {n : ℕ} (α : Fin n → R) (k : Fin (n + 1)) :
    extendedVandermonde α (Fin.last n) k = 1 := by simp [extendedVandermonde]

/-- Lower-triangular step-accumulation matrix whose $(k, c)$ entry for $c \le k$ is
$F(-(n+1) + (k - c))$ and $0$ for $k < c$. -/
@[expose, nolint defsWithUnderscore]
def stepAccumMatrix {n : ℕ} (F : ℤ → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (k c : Fin (n + 1)) ↦
    if c ≤ k then F (-(n + 1 : ℤ) + ((k : ℕ) - (c : ℕ) : ℕ)) else 0

/-- Definitional unfolding of `stepAccumMatrix`. -/
theorem stepAccumMatrix_def {n : ℕ} (F : ℤ → R) : stepAccumMatrix F = Matrix.of
    fun (k c : Fin (n + 1)) ↦ if c ≤ k then F (-(n + 1 : ℤ) + ((k : ℕ) - (c : ℕ) : ℕ)) else 0 := rfl

/-- Entry of `stepAccumMatrix` when `c ≤ k`. -/
@[simp, grind =]
theorem stepAccumMatrix_apply_of_le {n : ℕ} (F : ℤ → R) {k c : Fin (n + 1)} (h : c ≤ k) :
    stepAccumMatrix F k c = F (-(n + 1 : ℤ) + ((k : ℕ) - (c : ℕ) : ℕ)) := by
  simp [stepAccumMatrix, h]

/-- Entry of `stepAccumMatrix` when `k < c`. -/
@[simp, grind =]
theorem stepAccumMatrix_apply_of_lt {n : ℕ} (F : ℤ → R) {k c : Fin (n + 1)} (h : k < c) :
    stepAccumMatrix F k c = 0 := by simp [stepAccumMatrix, h.not_ge]

/-- Double sum index swap for cumulative step probabilities. -/
theorem sum_range_double_eq_sum_Icc {n c : ℕ} (hc : c ≤ n) (f : ℤ → R) :
    ∑ j ∈ Finset.range (n - c + 1), ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t) =
      ∑ k ∈ Finset.Icc (c + 1) (n + 1), ((k - c : ℕ) : R) * f (-(k : ℤ)) := by
  have h1 : ∀ d : ℕ, ∀ g : ℕ → R,
      ∑ j ∈ Finset.range (d + 1), ∑ t ∈ Finset.range (j + 1), g t =
        ∑ t ∈ Finset.range (d + 1), ((d + 1 - t : ℕ) : R) * g t := by
    intro d g; induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun t ↦ ((d + 2 - t : ℕ) : R) * g t),
        show d + 2 - (d + 1) = 1 by omega, Nat.cast_one, one_mul,
        Finset.sum_range_succ (fun t ↦ g t), ← add_assoc]
      congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_range] at ht
      rw [show d + 2 - t = (d + 1 - t) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [h1 (n - c) (fun t ↦ f (-(n + 1 : ℤ) + t))]
  exact Finset.sum_bij (fun t _ ↦ n + 1 - t)
    (fun t ht ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at ht; omega))
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by rw [Finset.mem_range] at ht₁ ht₂; omega)
    (fun k hk ↦ ⟨n + 1 - k, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun t ht ↦ by rw [Finset.mem_range] at ht; rw [show n - c + 1 - t = (n + 1 - t) - c by omega,
      show -(n + 1 : ℤ) + (t : ℤ) = -((n + 1 - t : ℕ) : ℤ) by omega])

/-- Row-wise expansion against `stepAccumMatrix`. -/
theorem sum_mul_stepAccum {n : ℕ} (F : ℤ → R) (u : Fin (n + 1) → R) (c : Fin (n + 1)) :
    ∑ k : Fin (n + 1), u k * stepAccumMatrix F k c = ∑ j ∈ Finset.range (n - (c : ℕ) + 1),
      (if h : j + (c : ℕ) < n + 1 then u ⟨j + (c : ℕ), h⟩ else 0) * F (-(n + 1 : ℤ) + j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + 1) ↦ c ≤ k)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ c ≤ k),
      u k * stepAccumMatrix F k c = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [stepAccumMatrix_apply_of_lt F (not_le.mp (Finset.mem_filter.mp hk).2), mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (k : Fin (n + 1)) _ ↦ (k : ℕ) - (c : ℕ))
    (fun k hk ↦ Finset.mem_range.mpr (by have := Fin.le_def.mp (Finset.mem_filter.mp hk).2; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := Fin.le_def.mp (Finset.mem_filter.mp hk₁).2
      have := Fin.le_def.mp (Finset.mem_filter.mp hk₂).2; ext; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; exact ⟨⟨j + (c : ℕ), by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by simp)⟩, by simp⟩)
    (fun k hk ↦ by
      have hck := (Finset.mem_filter.mp hk).2; have hle := Fin.le_def.mp hck
      rw [stepAccumMatrix_apply_of_le F hck]; split_ifs with h
      · rw [show (⟨(k : ℕ) - (c : ℕ) + (c : ℕ), h⟩ : Fin (n + 1)) = k from by ext; simp; omega]
      · omega)

/-- Factorization of `survivalSystemMatrix` as `extendedVandermonde α * stepAccumMatrix F`
under the cumulative increment relation `hF`. -/
theorem survivalSystemMatrix_eq_vandermonde_mul {n : ℕ} {f F : ℤ → R} (α : Fin n → R)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t)) :
    survivalSystemMatrix f F α = extendedVandermonde α * stepAccumMatrix F := by
  ext i c; rw [Matrix.mul_apply]
  have hrow := sum_mul_stepAccum F (fun k ↦ extendedVandermonde α i k) c
  cases i using Fin.lastCases with
  | last =>
    rw [survivalSystemMatrix_last]
    have hrow' : ∑ k : Fin (n + 1), extendedVandermonde α (Fin.last n) k *
        stepAccumMatrix F k c = ∑ j ∈ Finset.range (n - (c : ℕ) + 1), F (-(n + 1 : ℤ) + j) := by
      rw [show (∑ k : Fin (n + 1), extendedVandermonde α (Fin.last n) k *
        stepAccumMatrix F k c) = _ from hrow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
      split_ifs with h <;> [rw [extendedVandermonde_last, one_mul]; omega]
    rw [hrow', show ∑ j ∈ Finset.range (n - (c : ℕ) + 1), F (-(n + 1 : ℤ) + j) =
      ∑ j ∈ Finset.range (n - (c : ℕ) + 1), ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t) from
        Finset.sum_congr rfl fun j hj ↦ hF j (by rw [Finset.mem_range] at hj; omega),
      sum_range_double_eq_sum_Icc (Nat.le_of_lt_succ c.isLt) f]
  | cast i =>
    rw [survivalSystemMatrix_castSucc, show (∑ k : Fin (n + 1),
      extendedVandermonde α i.castSucc k * stepAccumMatrix F k c) = _ from hrow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    split_ifs with h <;> [rw [extendedVandermonde_castSucc]; omega]

/-- `stepAccumMatrix F` is lower triangular. -/
theorem isLowerTriangular_stepAccumMatrix {n : ℕ} (F : ℤ → R) :
    (stepAccumMatrix (n := n) F).IsLowerTriangular := fun _ _ hij ↦
  stepAccumMatrix_apply_of_lt F hij

/-- Determinant of `stepAccumMatrix F` in terms of `F (-(n + 1 : ℤ))`. -/
theorem det_stepAccumMatrix_self {n : ℕ} (F : ℤ → R) :
    (stepAccumMatrix (n := n) F).det = F (-(n + 1 : ℤ)) ^ (n + 1) := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_stepAccumMatrix F)]; simp

/-- Determinant of `stepAccumMatrix F` in terms of `f (-(n + 1 : ℤ))` when
`F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))`. -/
theorem det_stepAccumMatrix {n : ℕ} {f F : ℤ → R}
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) :
    (stepAccumMatrix (n := n) F).det = f (-(n + 1 : ℤ)) ^ (n + 1) := by
  rw [det_stepAccumMatrix_self, hF0]

/-- Exact determinant formula for `extendedVandermonde α`. -/
theorem det_extendedVandermonde {n : ℕ} (α : Fin n → R) :
    (extendedVandermonde α).det =
      (-1 : R) ^ n * (∏ j : Fin n, (α j - 1)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i) := by
  rw [extendedVandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc,
    show Finset.Ioi (Fin.last n) = ∅ from Finset.Ioi_top, Finset.prod_empty, mul_one]
  let v : Fin (n + 1) → R := Fin.snoc α 1
  have hinner : ∀ i : Fin n, (∏ j ∈ Finset.Ioi i.castSucc, (v j - v i.castSucc)) =
      (1 - α i) * ∏ j ∈ Finset.Ioi i, (α j - α i) := fun i ↦ by
    have hsplit : Finset.Ioi i.castSucc =
        insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
      ext j; cases j using Fin.lastCases with
      | last => simp [Fin.castSucc_lt_last]
      | cast j => simp [Fin.castSucc_lt_castSucc_iff, Fin.le_last]
    rw [hsplit, Finset.prod_insert (by simp)]
    simp only [Finset.prod_map, Fin.coe_castSuccEmb, v, Fin.snoc_last, Fin.snoc_castSucc]
  change (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.castSucc, (v j - v i.castSucc)) = _
  simp_rw [hinner, Finset.prod_mul_distrib,
    show ∀ i : Fin n, (1 - α i : R) = -(α i - 1) from fun i ↦ by ring,
    Finset.prod_neg, Finset.card_fin]

/-- Exact determinant formula for `survivalSystemMatrix f F α` over any commutative ring `R`
assuming the cumulative increment relation `hF`. -/
theorem det_survivalSystemMatrix {n : ℕ} {f F : ℤ → R} (α : Fin n → R)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t)) :
    (survivalSystemMatrix f F α).det = (-1 : R) ^ n * f (-(n + 1 : ℤ)) ^ (n + 1) *
      (∏ j : Fin n, (α j - 1)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i) := by
  have hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)) := by simpa using hF 0 (Nat.zero_le n)
  rw [survivalSystemMatrix_eq_vandermonde_mul α hF, Matrix.det_mul,
    det_extendedVandermonde α, det_stepAccumMatrix hF0]; ring

end SystemMatrix

/-! ### 2. Last-Row Minors and General Minor Recurrence -/

section Minors

section CommRing

variable {R : Type*} [CommRing R]

/-- The $(n + 1, c + 1)$-minor $M_{m, c + 1}$ of an $(n + 1) \times (n + 1)$ matrix,
obtained by deleting the last row `Fin.last n` and column `c`. -/
@[expose, nolint defsWithUnderscore]
def lastRowMinor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : Fin (n + 1)) :
    R :=
  (A.submatrix Fin.castSucc c.succAbove).det

/-- Definitional unfolding of `lastRowMinor`. -/
theorem lastRowMinor_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : Fin (n + 1)) :
    lastRowMinor A c = (A.submatrix Fin.castSucc c.succAbove).det := rfl

/-- Adjugate entry in the last column equals `(-1)^(n + c)` times `lastRowMinor`. -/
theorem adjugate_last_eq_neg_one_pow_mul_lastRowMinor {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : Fin (n + 1)) :
    A.adjugate c (Fin.last n) = (-1 : R) ^ (n + (c : ℕ)) * lastRowMinor A c := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last, lastRowMinor]

/-- Top elementary symmetric polynomial equals the full product. -/
theorem esymm_map_univ_eq_prod {n : ℕ} (α : Fin n → R) :
    (Finset.univ.val.map α).esymm n = ∏ i : Fin n, α i := by
  have hcard : (Finset.univ.val.map α).card = n := by simp
  have hpc : (Finset.univ.val.map α).powersetCard (Finset.univ.val.map α).card =
      {Finset.univ.val.map α} := Multiset.powersetCard_self _
  rw [hcard] at hpc
  rw [Multiset.esymm, hpc, Multiset.map_singleton, Multiset.sum_singleton]
  simp [Finset.prod_eq_multiset_prod]

private lemma sum_pow_mul_neg_one_pow_esymm {n : ℕ} (α : Fin n → R) (z : R) :
    ∑ k : Fin (n + 1), z ^ (k : ℕ) * ((-1 : R) ^ (k : ℕ) *
      (Finset.univ.val.map α).esymm (n - (k : ℕ))) = ∏ j : Fin n, (α j - z) := by
  have hvieta := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map α)
  have heval := congr_arg (Polynomial.evalRingHom z) hvieta
  rw [show (Finset.univ.val.map α).card = n by simp] at heval
  have hlhs : Polynomial.evalRingHom z (((Finset.univ.val.map α).map
      fun t ↦ Polynomial.X - Polynomial.C t).prod) = ∏ j : Fin n, (z - α j) := by
    rw [map_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1; exact Multiset.map_congr rfl fun j _ ↦ by simp
  rw [hlhs, map_sum] at heval
  have hneg_prod : (-1 : R) ^ n * ∏ j : Fin n, (z - α j) = ∏ j : Fin n, (α j - z) := by
    simp_rw [show ∀ j : Fin n, (α j - z : R) = -(z - α j) from fun j ↦ by ring,
      Finset.prod_neg, Finset.card_fin]
  rw [← hneg_prod, heval, Finset.mul_sum]
  have hreflect : ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ n * (Polynomial.evalRingHom z
      ((-1 : R[X]) ^ r * (Polynomial.C ((Finset.univ.val.map α).esymm r) *
        Polynomial.X ^ (n - r)))) = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ n *
      ((-1 : R) ^ (n - k) * (Finset.univ.val.map α).esymm (n - k) * z ^ k) := by
    rw [← Finset.sum_range_reflect (fun r ↦ (-1 : R) ^ n * (Polynomial.evalRingHom z
      ((-1 : R[X]) ^ r * (Polynomial.C ((Finset.univ.val.map α).esymm r) *
        Polynomial.X ^ (n - r))))) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]; simp [mul_assoc]
  rw [hreflect, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  have hsign : (-1 : R) ^ n * (-1 : R) ^ (n - (k : ℕ)) = (-1 : R) ^ (k : ℕ) := by
    rw [← pow_add, show n + (n - (k : ℕ)) = 2 * (n - (k : ℕ)) + (k : ℕ) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  calc z ^ (k : ℕ) * ((-1 : R) ^ (k : ℕ) * (Finset.univ.val.map α).esymm (n - (k : ℕ)))
      = z ^ (k : ℕ) * (((-1 : R) ^ n * (-1 : R) ^ (n - (k : ℕ))) *
          (Finset.univ.val.map α).esymm (n - (k : ℕ))) := by rw [hsign]
    _ = _ := by ring

private lemma esymm_map_ringHom {S : Type*} [CommRing S] (φ : R →+* S) (s : Multiset R) (k : ℕ) :
    φ (s.esymm k) = (s.map φ).esymm k := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun t _ ↦ by simp [map_multiset_prod]

/-- Lower-triangular matrix-vector product expansion for `stepAccumMatrix`. -/
theorem stepAccumMatrix_mulVec_apply {n : ℕ} (F : ℤ → R) (x : Fin (n + 1) → R)
    (c : Fin (n + 1)) :
    (stepAccumMatrix F *ᵥ x) c = F (-(n + 1 : ℤ)) * x c +
      ∑ k : {k : Fin (n + 1) // k < c}, F (-(n + 1 : ℤ) + ((c : ℕ) - (k.1 : ℕ) : ℕ)) * x k.1 := by
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + 1) ↦ k ≤ c)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k ≤ c),
      stepAccumMatrix F c k * x k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [stepAccumMatrix_apply_of_lt F (not_le.mp (Finset.mem_filter.mp hk).2), zero_mul]
  rw [hzero, add_zero]
  have hIic : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≤ c), stepAccumMatrix F c k * x k =
      ∑ k ∈ Finset.Iic c, F (-(n + 1 : ℤ) + ((c : ℕ) - (k : ℕ) : ℕ)) * x k :=
    Finset.sum_bij (fun k _ ↦ k)
      (fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ h)
      (fun k hk ↦ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iic.mp hk⟩, rfl⟩)
      (fun k hk ↦ by rw [stepAccumMatrix_apply_of_le F (Finset.mem_filter.mp hk).2])
  rw [hIic, ← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr le_rfl)]; congr 1
  · simp
  · rw [show (Finset.Iic c).erase c = Finset.Iio c by ext k; simp [lt_iff_le_and_ne]]
    exact Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_Iio.mp hk⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h) (fun k _ ↦ ⟨k.1, Finset.mem_Iio.mpr k.2, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Matrix-vector multiplication is injective when determinant is nonzero. -/
private lemma mulVec_inj_of_det_ne_zero {K : Type*} [Field K] {m : Type*}
    [Fintype m] [DecidableEq m] {A : Matrix m m K} (hdet : A.det ≠ 0) :
    Function.Injective A.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hdet.isUnit)

/-- Vieta solution vector for `extendedVandermonde`. -/
theorem extendedVandermonde_mulVec_vieta {K : Type*} [Field K] {n : ℕ} (α : Fin n → K)
    (h1 : ∀ j : Fin n, α j ≠ 1) :
    extendedVandermonde α *ᵥ (fun k : Fin (n + 1) ↦ (-1 : K) ^ (k : ℕ) *
      (Finset.univ.val.map α).esymm (n - (k : ℕ)) / ∏ j : Fin n, (α j - 1)) =
      Pi.single (Fin.last n) 1 := by
  ext i; rw [Matrix.mulVec, dotProduct]
  have hprod_ne : (∏ j : Fin n, (α j - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (h1 j)
  cases i using Fin.lastCases with
  | last =>
    simp only [extendedVandermonde_last, one_mul, Pi.single_eq_same, div_eq_mul_inv,
      ← Finset.sum_mul]
    have hsum := sum_pow_mul_neg_one_pow_esymm α (1 : K)
    simp only [one_pow, one_mul] at hsum; rw [hsum, mul_inv_cancel₀ hprod_ne]
  | cast i =>
    simp only [extendedVandermonde_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
      div_eq_mul_inv]
    have hfact : (∑ k : Fin (n + 1), α i ^ (k : ℕ) * ((-1 : K) ^ (k : ℕ) *
        (Finset.univ.val.map α).esymm (n - (k : ℕ)) * (∏ j : Fin n, (α j - 1))⁻¹)) =
        (∑ k : Fin (n + 1), α i ^ (k : ℕ) * ((-1 : K) ^ (k : ℕ) *
          (Finset.univ.val.map α).esymm (n - (k : ℕ)))) * (∏ j : Fin n, (α j - 1))⁻¹ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfact, sum_pow_mul_neg_one_pow_esymm α (α i),
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (α i)), zero_mul]

private lemma det_extendedVandermonde_ne_zero {K : Type*} [Field K] {n : ℕ} (α : Fin n → K)
    (h1 : ∀ j : Fin n, α j ≠ 1) (hpair : Pairwise fun i j ↦ α i ≠ α j) :
    (extendedVandermonde α).det ≠ 0 := by
  rw [det_extendedVandermonde]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (h1 j))) ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (hpair (Finset.mem_Ioi.mp hj).ne')

private lemma ringHom_mapMatrix_survivalSystemMatrix {S : Type*} [CommRing S] (φ : R →+* S)
    {n : ℕ} (f F : ℤ → R) (α : Fin n → R) :
    φ.mapMatrix (survivalSystemMatrix f F α) =
      survivalSystemMatrix (fun k ↦ φ (f k)) (fun k ↦ φ (F k)) (fun i ↦ φ (α i)) := by
  ext i c; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  cases i using Fin.lastCases with
  | last => simp only [survivalSystemMatrix_last, map_sum, map_mul, map_natCast]
  | cast i => simp only [survivalSystemMatrix_castSucc, map_sum, map_mul, map_pow]

private lemma ringHom_map_lastRowMinor {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : Fin (n + 1)) :
    φ (lastRowMinor A c) = lastRowMinor (φ.mapMatrix A) c := by
  rw [lastRowMinor, RingHom.map_det, lastRowMinor]; congr 1

private lemma lastRowMinor_rec_of_field {K : Type*} [Field K] {n : ℕ} {f F : ℤ → K}
    (α : Fin n → K) (r : Fin (n + 1))
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (h1 : ∀ j : Fin n, α j ≠ 1) (hpair : Pairwise fun i j ↦ α i ≠ α j) :
    F (-(n + 1 : ℤ)) * lastRowMinor (survivalSystemMatrix f F α) r =
      F (-(n + 1 : ℤ)) ^ (n + 1) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          ((Finset.univ.val.map α).esymm (n - (r : ℕ))) -
        ∑ c : {c : Fin (n + 1) // c < r}, (-1 : K) ^ ((r : ℕ) + (c.1 : ℕ)) *
          F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) *
          lastRowMinor (survivalSystemMatrix f F α) c.1 := by
  set A := survivalSystemMatrix f F α
  let y : Fin (n + 1) → K := fun k ↦ (-1 : K) ^ (k : ℕ) *
    (Finset.univ.val.map α).esymm (n - (k : ℕ)) / ∏ j : Fin n, (α j - 1)
  let x : Fin (n + 1) → K := A.cramer (Pi.single (Fin.last n) 1)
  have hV_mul : extendedVandermonde α *ᵥ (stepAccumMatrix F *ᵥ x) =
      extendedVandermonde α *ᵥ (A.det • y) := by
    rw [Matrix.mulVec_mulVec, ← survivalSystemMatrix_eq_vandermonde_mul α hF,
      Matrix.mulVec_cramer A _, Matrix.mulVec_smul, extendedVandermonde_mulVec_vieta α h1]
  have hUx := mulVec_inj_of_det_ne_zero (det_extendedVandermonde_ne_zero α h1 hpair) hV_mul
  have hx_eq : ∀ c : Fin (n + 1), x c = (-1 : K) ^ (n + (c : ℕ)) * lastRowMinor A c := fun c ↦ by
    rw [← adjugate_last_eq_neg_one_pow_mul_lastRowMinor]; simp [x, Matrix.cramer_eq_adjugate_mulVec]
  have hrow := congr_fun hUx r
  have hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ)) := by simpa using hF 0 (Nat.zero_le n)
  have hAdet : A.det = (-1 : K) ^ n * F (-(n + 1 : ℤ)) ^ (n + 1) * (∏ j : Fin n, (α j - 1)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i) := by
    have h := det_survivalSystemMatrix α hF; rwa [← hF0] at h
  have hprod_ne : (∏ j : Fin n, (α j - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (h1 j)
  have hrhs_val : (A.det • y) r = (-1 : K) ^ (n + (r : ℕ)) * F (-(n + 1 : ℤ)) ^ (n + 1) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
      ((Finset.univ.val.map α).esymm (n - (r : ℕ))) := by
    simp only [Pi.smul_apply, smul_eq_mul, y]; rw [hAdet]; field_simp [hprod_ne]; rw [pow_add]; ring
  rw [stepAccumMatrix_mulVec_apply, hrhs_val] at hrow
  have hmul_sign := congr_arg (fun t ↦ (-1 : K) ^ (n + (r : ℕ)) * t) hrow
  have hsq : (-1 : K) ^ (n + (r : ℕ)) * (-1 : K) ^ (n + (r : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign_c : ∀ c : Fin (n + 1), (-1 : K) ^ (n + (r : ℕ)) * (-1 : K) ^ (n + (c : ℕ)) =
      (-1 : K) ^ ((r : ℕ) + (c : ℕ)) := fun c ↦ by
    rw [← pow_add, show n + (r : ℕ) + (n + (c : ℕ)) = 2 * n + ((r : ℕ) + (c : ℕ)) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [mul_add, Finset.mul_sum] at hmul_sign; simp_rw [hx_eq] at hmul_sign
  have hlhs : (-1 : K) ^ (n + (r : ℕ)) * (F (-(n + 1 : ℤ)) * ((-1 : K) ^ (n + (r : ℕ)) *
      lastRowMinor A r)) + ∑ c : {c : Fin (n + 1) // c < r}, (-1 : K) ^ (n + (r : ℕ)) *
        (F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) * ((-1 : K) ^ (n + (c.1 : ℕ)) *
          lastRowMinor A c.1)) = F (-(n + 1 : ℤ)) * lastRowMinor A r +
      ∑ c : {c : Fin (n + 1) // c < r}, (-1 : K) ^ ((r : ℕ) + (c.1 : ℕ)) *
        F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) * lastRowMinor A c.1 := by
    congr 1
    · calc _ = ((-1 : K) ^ (n + (r : ℕ)) * (-1 : K) ^ (n + (r : ℕ))) *
          (F (-(n + 1 : ℤ)) * lastRowMinor A r) := by ring
        _ = _ := by rw [hsq, one_mul]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      calc _ = ((-1 : K) ^ (n + (r : ℕ)) * (-1 : K) ^ (n + (c.1 : ℕ))) *
          F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) * lastRowMinor A c.1 := by ring
        _ = _ := by rw [hsign_c c.1]
  rw [hlhs, show (-1 : K) ^ (n + (r : ℕ)) * ((-1 : K) ^ (n + (r : ℕ)) *
      F (-(n + 1 : ℤ)) ^ (n + 1) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
      ((Finset.univ.val.map α).esymm (n - (r : ℕ)))) = F (-(n + 1 : ℤ)) ^ (n + 1) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
      ((Finset.univ.val.map α).esymm (n - (r : ℕ))) from by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hsq, one_mul]] at hmul_sign
  exact eq_sub_of_add_eq hmul_sign

private noncomputable def univFS (n : ℕ) : ℤ → MvPolynomial (Fin n ⊕ Fin (n + 1)) ℤ := fun k ↦
  ∑ j : Fin (n + 1), if k = -(n + 1 : ℤ) + (j : ℕ) then MvPolynomial.X (Sum.inr j) else 0

private lemma univFS_apply {n : ℕ} (j : Fin (n + 1)) :
    univFS n (-(n + 1 : ℤ) + (j : ℕ)) = MvPolynomial.X (Sum.inr j) := by
  dsimp [univFS]; rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; rw [ite_eq_right_iff]; intro h; exact False.elim (hj' (Fin.ext (by omega)))
  · simp

private lemma lastRowMinor_universal_eq {n : ℕ} (α : Fin n → R) (f F : ℤ → R)
    (fS : ℤ → MvPolynomial (Fin n ⊕ Fin (n + 1)) ℤ) (c : Fin (n + 1)) :
    MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Sum.elim α (fun (j : Fin (n + 1)) ↦ F (-(n + 1 : ℤ) + (j : ℕ))))
        (lastRowMinor (survivalSystemMatrix (n := n) fS (univFS n)
          (fun i : Fin n ↦ MvPolynomial.X (Sum.inl i))) c) =
      lastRowMinor (survivalSystemMatrix f F α) c := by
  let φ : MvPolynomial (Fin n ⊕ Fin (n + 1)) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim α (fun (j : Fin (n + 1)) ↦ F (-(n + 1 : ℤ) + (j : ℕ))))
  change φ _ = _; rw [ringHom_map_lastRowMinor, lastRowMinor, lastRowMinor]; congr 1; ext i k
  simp only [submatrix_apply, ringHom_mapMatrix_survivalSystemMatrix, survivalSystemMatrix_castSucc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  have hF_eval : φ (univFS n (-(n + 1 : ℤ) + (j : ℕ))) = F (-(n + 1 : ℤ) + (j : ℕ)) := by
    rw [univFS_apply (n := n) ⟨j, by omega⟩, MvPolynomial.eval₂Hom_X']; rfl
  have hα_eval : φ (MvPolynomial.X (Sum.inl i)) = α i := by rw [MvPolynomial.eval₂Hom_X']; rfl
  rw [hF_eval, hα_eval]

/-- General minor recurrence over any commutative ring `R`, expressed in terms of `F (-(n + 1 : ℤ))`
without assuming invertibility or the cumulative relation on `f`. -/
theorem lastRowMinor_rec_self {n : ℕ} {f F : ℤ → R} (α : Fin n → R) (r : Fin (n + 1)) :
    F (-(n + 1 : ℤ)) * lastRowMinor (survivalSystemMatrix f F α) r =
      F (-(n + 1 : ℤ)) ^ (n + 1) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          ((Finset.univ.val.map α).esymm (n - (r : ℕ))) -
        ∑ c : {c : Fin (n + 1) // c < r}, (-1 : R) ^ ((r : ℕ) + (c.1 : ℕ)) *
          F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) *
          lastRowMinor (survivalSystemMatrix f F α) c.1 := by
  classical
  let S := MvPolynomial (Fin n ⊕ Fin (n + 1)) ℤ
  let αS : Fin n → S := fun i ↦ MvPolynomial.X (Sum.inl i)
  let fS : ℤ → S := fun k ↦ if k = -(n + 1 : ℤ) then MvPolynomial.X (Sum.inr 0) else
    ∑ j : Fin n, if k = -(n + 1 : ℤ) + ((j : ℕ) + 1) then
      MvPolynomial.X (Sum.inr j.succ) - MvPolynomial.X (Sum.inr j.castSucc) else 0
  have hfS_zero : fS (-(n + 1 : ℤ)) = MvPolynomial.X (Sum.inr 0) := by simp [fS]
  have hfS_succ : ∀ j : Fin n, fS (-(n + 1 : ℤ) + ((j : ℕ) + 1)) =
      MvPolynomial.X (Sum.inr j.succ) - MvPolynomial.X (Sum.inr j.castSucc) := fun j ↦ by
    simp only [fS, show (-(n + 1 : ℤ) + ((j : ℕ) + 1)) ≠ -(n + 1 : ℤ) by omega, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; rw [ite_eq_right_iff]; intro h; exact False.elim (hj' (Fin.ext (by omega)))
    · simp
  have hFS_rel : ∀ j ≤ n,
      univFS n (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), fS (-(n + 1 : ℤ) + t) := by
    intro j hj; induction j with
    | zero =>
      have h0 : univFS n (-(n + 1 : ℤ)) = MvPolynomial.X (Sum.inr 0) := by
        simpa using univFS_apply (n := n) 0
      rw [Finset.sum_range_one, Nat.cast_zero, add_zero, hfS_zero, h0]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj)]
      have hFj := univFS_apply (n := n) ⟨j, by omega⟩
      have hFjs := univFS_apply (n := n) ⟨j + 1, by omega⟩
      have hfj := hfS_succ ⟨j, by omega⟩
      change fS (-(n + 1 : ℤ) + ((j : ℕ) + 1)) =
        MvPolynomial.X (Sum.inr ⟨j + 1, by omega⟩) - MvPolynomial.X (Sum.inr ⟨j, by omega⟩) at hfj
      simp only [Nat.cast_add, Nat.cast_one] at hFjs hfj ⊢; rw [hFj, hFjs, hfj]; ring
  let K := FractionRing S; let ι : S →+* K := algebraMap S K
  have hι_inj : Function.Injective ι := IsFractionRing.injective S K
  have hK_rel : ∀ j ≤ n,
      ι (univFS n (-(n + 1 : ℤ) + j)) = ∑ t ∈ Finset.range (j + 1), ι (fS (-(n + 1 : ℤ) + t)) :=
    fun j hj ↦ by rw [← map_sum, hFS_rel j hj]
  have h1K : ∀ j : Fin n, ι (αS j) ≠ 1 := fun j h ↦ by
    have hev := congr_arg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) (hι_inj (h.trans (map_one ι).symm))
    simp [αS] at hev
  have hpairK : Pairwise fun i j ↦ ι (αS i) ≠ ι (αS j) := fun i j hij h ↦ by
    have hev := congr_arg (MvPolynomial.eval (Pi.single (Sum.inl i) (1 : ℤ))) (hι_inj h)
    have hne : (Sum.inl j : Fin n ⊕ Fin (n + 1)) ≠ Sum.inl i := fun h' ↦ hij (Sum.inl.inj h').symm
    simp [αS, Pi.single_eq_of_ne hne] at hev
  have hrecK := lastRowMinor_rec_of_field (f := fun k ↦ ι (fS k)) (F := fun k ↦ ι (univFS n k))
    (fun i ↦ ι (αS i)) r hK_rel h1K hpairK
  have hS_eq : univFS n (-(n + 1 : ℤ)) * lastRowMinor (survivalSystemMatrix fS (univFS n) αS) r =
      univFS n (-(n + 1 : ℤ)) ^ (n + 1) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (αS j - αS i)) *
          ((Finset.univ.val.map αS).esymm (n - (r : ℕ))) -
        ∑ c : {c : Fin (n + 1) // c < r}, (-1 : S) ^ ((r : ℕ) + (c.1 : ℕ)) *
          univFS n (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) *
          lastRowMinor (survivalSystemMatrix fS (univFS n) αS) c.1 := by
    apply hι_inj; rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_sum]; simp_rw [map_prod]
    simp only [map_sub, map_neg, map_one, map_pow, map_mul, esymm_map_ringHom, Multiset.map_map,
      Function.comp_def, ringHom_map_lastRowMinor, ringHom_mapMatrix_survivalSystemMatrix]
    exact hrecK
  let φ : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim α (fun (j : Fin (n + 1)) ↦ F (-(n + 1 : ℤ) + (j : ℕ))))
  have hφ_F : ∀ j : Fin (n + 1), φ (univFS n (-(n + 1 : ℤ) + (j : ℕ))) =
      F (-(n + 1 : ℤ) + (j : ℕ)) := fun j ↦ by
    rw [univFS_apply (n := n) j, MvPolynomial.eval₂Hom_X']; rfl
  have hφ_F0 : φ (univFS n (-(n + 1 : ℤ))) = F (-(n + 1 : ℤ)) := by simpa using hφ_F 0
  have hφ_α : ∀ i : Fin n, φ (αS i) = α i := fun i ↦ by
    dsimp [φ, αS]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hφ_minor : ∀ c : Fin (n + 1), φ (lastRowMinor (survivalSystemMatrix fS (univFS n) αS) c) =
      lastRowMinor (survivalSystemMatrix f F α) c := fun c ↦ lastRowMinor_universal_eq α f F fS c
  have hrecR := congr_arg φ hS_eq
  rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_sum, esymm_map_ringHom, Multiset.map_map,
    hφ_F0, hφ_minor r] at hrecR; simp_rw [map_prod] at hrecR
  simp only [map_sub, map_neg, map_one, map_pow, map_mul, Function.comp_def, hφ_α] at hrecR
  rw [hrecR]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show φ (univFS n (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ))) =
    F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) from by
      simpa using hφ_F ⟨(r : ℕ) - (c.1 : ℕ), by omega⟩, hφ_minor c.1]

/-- General minor recurrence over any commutative ring `R` assuming
`F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))`. -/
theorem lastRowMinor_rec_ring {n : ℕ} {f F : ℤ → R} (α : Fin n → R) (r : Fin (n + 1))
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) :
    f (-(n + 1 : ℤ)) * lastRowMinor (survivalSystemMatrix f F α) r =
      f (-(n + 1 : ℤ)) ^ (n + 1) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          ((Finset.univ.val.map α).esymm (n - (r : ℕ))) -
        ∑ c : {c : Fin (n + 1) // c < r}, (-1 : R) ^ ((r : ℕ) + (c.1 : ℕ)) *
          F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) *
          lastRowMinor (survivalSystemMatrix f F α) c.1 := by
  have h := lastRowMinor_rec_self (f := f) (F := F) α r; rwa [hF0] at h

/-- Explicit formula for the first minor `lastRowMinor (survivalSystemMatrix f F α) 0` ($M_{m, 1}$)
over any commutative ring `R` assuming `F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))`. -/
theorem lastRowMinor_zero {n : ℕ} {f F : ℤ → R} (α : Fin n → R)
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) :
    lastRowMinor (survivalSystemMatrix f F α) 0 = f (-(n + 1 : ℤ)) ^ n * (∏ i : Fin n, α i) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i) := by
  classical
  let S := MvPolynomial (Fin n ⊕ Fin (n + 1)) ℤ
  let αS : Fin n → S := fun i ↦ MvPolynomial.X (Sum.inl i)
  let fS : ℤ → S := fun k ↦ if k = -(n + 1 : ℤ) then MvPolynomial.X (Sum.inr 0) else 0
  have hrecS := lastRowMinor_rec_self (f := fS) (F := univFS n) αS 0
  have hzero_sum : (∑ c : {c : Fin (n + 1) // c < (0 : Fin (n + 1))},
      (-1 : S) ^ (((0 : Fin (n + 1)) : ℕ) + (c.1 : ℕ)) *
        univFS n (-(n + 1 : ℤ) + (((0 : Fin (n + 1)) : ℕ) - (c.1 : ℕ) : ℕ)) *
        lastRowMinor (survivalSystemMatrix fS (univFS n) αS) c.1) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ False.elim (Fin.not_lt_zero c.1 c.2)
  rw [hzero_sum, sub_zero, Fin.val_zero, Nat.sub_zero, esymm_map_univ_eq_prod] at hrecS
  have hFS0 : univFS n (-(n + 1 : ℤ)) = MvPolynomial.X (Sum.inr 0) := by
    simpa using univFS_apply (n := n) 0
  have hFS0_ne : univFS n (-(n + 1 : ℤ)) ≠ 0 := by rw [hFS0]; exact MvPolynomial.X_ne_zero _
  have hcancel : lastRowMinor (survivalSystemMatrix fS (univFS n) αS) 0 =
      univFS n (-(n + 1 : ℤ)) ^ n * (∏ i : Fin n, αS i) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (αS j - αS i) := by
    apply mul_left_cancel₀ hFS0_ne; rw [hrecS, pow_succ']; ring
  let φ : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim α (fun (j : Fin (n + 1)) ↦ F (-(n + 1 : ℤ) + (j : ℕ))))
  have hres := congr_arg φ hcancel
  have hφ_minor := lastRowMinor_universal_eq α f F fS 0
  have hφ_F0 : φ (univFS n (-(n + 1 : ℤ))) = F (-(n + 1 : ℤ)) := by
    rw [hFS0]; dsimp [φ]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hφ_α : ∀ i : Fin n, φ (αS i) = α i := fun i ↦ by
    dsimp [φ, αS]; rw [MvPolynomial.eval₂Hom_X']; rfl
  change φ (lastRowMinor (survivalSystemMatrix fS (univFS n) αS) 0) = _ at hφ_minor
  simp_rw [map_mul, map_pow, map_prod, map_sub, hφ_minor, hφ_F0, hF0, hφ_α] at hres; exact hres

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Sum over subtype indices strictly below `1`. -/
theorem sum_subtype_lt_one {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommMonoid M]
    (g : Fin (n + 1) → M) : ∑ c : {c : Fin (n + 1) // c < (1 : Fin (n + 1))}, g c.1 = g 0 := by
  have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  have h0_lt : (0 : Fin (n + 1)) < (1 : Fin (n + 1)) := by rw [Fin.lt_def, h1]; simp
  rw [Finset.sum_eq_single ⟨0, h0_lt⟩]
  · intro c _ hc; exfalso; apply hc; ext
    have hc_lt := Fin.lt_def.mp c.2; rw [h1] at hc_lt; rw [Fin.val_zero]; omega
  · simp

/-- Sum over subtype indices strictly below `2`. -/
theorem sum_subtype_lt_two {n : ℕ} (hn : 2 ≤ n) {M : Type*} [AddCommMonoid M]
    (g : Fin (n + 1) → M) :
    ∑ c : {c : Fin (n + 1) // c < (2 : Fin (n + 1))}, g c.1 = g 0 + g (1 : Fin (n + 1)) := by
  have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  have h2 : ((2 : Fin (n + 1)) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1)]
  have h0_lt : (0 : Fin (n + 1)) < (2 : Fin (n + 1)) := by rw [Fin.lt_def, h2]; simp
  have h1_lt : (1 : Fin (n + 1)) < (2 : Fin (n + 1)) := by rw [Fin.lt_def, h2, h1]; omega
  have heq : (Finset.univ : Finset {c : Fin (n + 1) // c < (2 : Fin (n + 1))}) =
      {⟨0, h0_lt⟩, ⟨1, h1_lt⟩} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Fin.ext_iff, Fin.val_zero, h1, true_iff]
    have hc_lt := Fin.lt_def.mp c.2; rw [h2] at hc_lt; omega
  have hne : (⟨0, h0_lt⟩ : {c : Fin (n + 1) // c < (2 : Fin (n + 1))}) ≠ ⟨1, h1_lt⟩ := by
    intro h; have hv := congr_arg (fun x : {c : Fin (n + 1) // c < (2 : Fin (n + 1))} ↦
      (x.1 : ℕ)) h
    dsimp only at hv; rw [Fin.val_zero, h1] at hv; omega
  rw [heq, Finset.sum_pair hne]

/-- General minor recurrence over a field `K` with `f (-(n + 1 : ℤ)) ≠ 0` and
`F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))`. -/
theorem lastRowMinor_rec {n : ℕ} {f F : ℤ → K} (α : Fin n → K) (r : Fin (n + 1))
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    lastRowMinor (survivalSystemMatrix f F α) r =
      f (-(n + 1 : ℤ)) ^ n * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          ((Finset.univ.val.map α).esymm (n - (r : ℕ))) +
        ∑ c : {c : Fin (n + 1) // c < r}, (-1 : K) ^ ((r : ℕ) + (c.1 : ℕ) + 1) *
          (F (-(n + 1 : ℤ) + ((r : ℕ) - (c.1 : ℕ) : ℕ)) / f (-(n + 1 : ℤ))) *
          lastRowMinor (survivalSystemMatrix f F α) c.1 := by
  have hdiv := congr_arg (· / f (-(n + 1 : ℤ))) (lastRowMinor_rec_ring (f := f) (F := F) α r hF0)
  rw [mul_comm (f (-(n + 1 : ℤ))), mul_div_cancel_right₀ _ hf] at hdiv
  rw [hdiv, sub_div, pow_succ', mul_assoc (f (-(n + 1 : ℤ))), mul_assoc (f (-(n + 1 : ℤ))),
    mul_div_cancel_left₀ _ hf, div_eq_mul_inv (∑ _, _), Finset.sum_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [pow_add _ _ 1, pow_one, div_eq_mul_inv]; ring

/-- Explicit formula for the second minor `lastRowMinor (survivalSystemMatrix f F α) 1` ($M_{m, 2}$)
when `1 ≤ n`. -/
theorem lastRowMinor_one {n : ℕ} (hn : 1 ≤ n) {f F : ℤ → K} (α : Fin n → K)
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    lastRowMinor (survivalSystemMatrix f F α) (1 : Fin (n + 1)) =
      f (-(n + 1 : ℤ)) ^ n * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          ((Finset.univ.val.map α).esymm (n - 1)) +
        (F (-(n + 1 : ℤ) + 1) / f (-(n + 1 : ℤ))) *
          lastRowMinor (survivalSystemMatrix f F α) 0 := by
  have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  rw [lastRowMinor_rec α (1 : Fin (n + 1)) hF0 hf, h1,
    sum_subtype_lt_one hn (fun x ↦ (-1 : K) ^ (1 + (x : ℕ) + 1) *
      (F (-(n + 1 : ℤ) + ((1 - (x : ℕ) : ℕ) : ℤ)) / f (-(n + 1 : ℤ))) *
      lastRowMinor (survivalSystemMatrix f F α) x)]
  simp

/-- Explicit formula for the third minor `lastRowMinor (survivalSystemMatrix f F α) 2` ($M_{m, 3}$)
when `2 ≤ n`. -/
theorem lastRowMinor_two {n : ℕ} (hn : 2 ≤ n) {f F : ℤ → K} (α : Fin n → K)
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    lastRowMinor (survivalSystemMatrix f F α) (2 : Fin (n + 1)) =
      f (-(n + 1 : ℤ)) ^ n * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          ((Finset.univ.val.map α).esymm (n - 2)) -
        (F (-(n + 1 : ℤ) + 2) / f (-(n + 1 : ℤ))) * lastRowMinor (survivalSystemMatrix f F α) 0 +
        (F (-(n + 1 : ℤ) + 1) / f (-(n + 1 : ℤ))) *
          lastRowMinor (survivalSystemMatrix f F α) (1 : Fin (n + 1)) := by
  have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  have h2 : ((2 : Fin (n + 1)) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1)]
  rw [lastRowMinor_rec α (2 : Fin (n + 1)) hF0 hf, h2,
    sum_subtype_lt_two hn (fun x ↦ (-1 : K) ^ (2 + (x : ℕ) + 1) *
      (F (-(n + 1 : ℤ) + ((2 - (x : ℕ) : ℕ) : ℤ)) / f (-(n + 1 : ℤ))) *
      lastRowMinor (survivalSystemMatrix f F α) x)]
  simp only [Fin.val_zero, Nat.sub_zero, h1, show (2 : ℕ) - 1 = 1 from rfl]; norm_num; ring

/-- Explicit formula for the final minor `lastRowMinor (survivalSystemMatrix f F α) (Fin.last n)`
($M_{m, m}$). -/
theorem lastRowMinor_last {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF0 : F (-(n + 1 : ℤ)) = f (-(n + 1 : ℤ))) (hf : f (-(n + 1 : ℤ)) ≠ 0) :
    lastRowMinor (survivalSystemMatrix f F α) (Fin.last n) =
      f (-(n + 1 : ℤ)) ^ n * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) +
        ∑ c : Fin n, (-1 : K) ^ (n + 1 + (c : ℕ)) * (F (-1 - (c : ℤ)) / f (-(n + 1 : ℤ))) *
          lastRowMinor (survivalSystemMatrix f F α) c.castSucc := by
  rw [lastRowMinor_rec α (Fin.last n) hF0 hf, Fin.val_last, Nat.sub_self, Multiset.esymm_zero,
    mul_one]; congr 1
  refine Finset.sum_bij (fun (c : {c : Fin (n + 1) // c < Fin.last n}) _ ↦
      c.1.castLT (Fin.lt_def.mp c.2)) (fun _ _ ↦ Finset.mem_univ _)
    (fun c₁ _ c₂ _ h ↦ Subtype.ext (Fin.ext (by simpa using congr_arg Fin.val h)))
    (fun c _ ↦ ⟨⟨c.castSucc, Fin.castSucc_lt_last c⟩, Finset.mem_univ _, by ext; simp⟩)
    (fun c _ ↦ ?_)
  have hc_le : (c.1 : ℕ) ≤ n := Nat.le_of_lt_succ c.1.isLt
  have hcast : (c.1.castLT (Fin.lt_def.mp c.2)).castSucc = c.1 := by ext; simp
  rw [show n + (c.1 : ℕ) + 1 = n + 1 + (c.1 : ℕ) by omega,
    show -(n + 1 : ℤ) + ((n - (c.1 : ℕ) : ℕ) : ℤ) = -1 - (c.1 : ℤ) by omega,
    Fin.val_castLT, hcast]

end Field

end Minors


section FieldExtra

variable {K : Type*} [Field K]

/-- Nonsingularity of `survivalSystemMatrix f F α` under simple distinct roots `α` away from `1`
and `f (-(n + 1 : ℤ)) ≠ 0`. -/
theorem det_survivalSystemMatrix_ne_zero {n : ℕ} {f F : ℤ → K} (α : Fin n → K)
    (hF : ∀ j ≤ n, F (-(n + 1 : ℤ) + j) = ∑ t ∈ Finset.range (j + 1), f (-(n + 1 : ℤ) + t))
    (hf : f (-(n + 1 : ℤ)) ≠ 0) (h1 : ∀ j : Fin n, α j ≠ 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) : (survivalSystemMatrix f F α).det ≠ 0 := by
  rw [det_survivalSystemMatrix α hF]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ hf)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (h1 j))) ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (hpair (Finset.mem_Ioi.mp hj).ne')

end FieldExtra

end Papers.arxiv_2306_16897
