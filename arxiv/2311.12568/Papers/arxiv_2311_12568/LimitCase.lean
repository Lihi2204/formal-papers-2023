module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2311_12568.Defs
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Limit Case $\beta = 1$ and Power Method Iterates

This module formalizes under standard Lean axioms the Section 5 spectral analysis of the
$\beta = 1$ limit matrix sequence, power method convergence, and Table 1 symbolic iterates from
*The $\beta$ Maps: Strong Clustering and Distribution Results on the Complex Unit Circle*:

- **$\beta = 1$ block structure and zero eigenvalue**: `limitCoreMatrix` ($X_{n-1} =
  T_{n-1}(e^{\mathrm{i}\theta}) + e e^T$) and `realLimitCoreMatrix`, the block form of
  $B_n(1)$, `charpoly_betaMatrix_one`, `charpoly_realLimitCoreMatrix`
  ($X^m - \sum_{k=0}^{m-1}(k + 1)X^k$), invertibility of $X_{n-1}$, simplicity of $0$, and
  the kernel characterization `mulVec_betaMatrix_one_eq_zero_iff`.
- **Perron–Frobenius dominant root $\lambda_M(n)$ and asymptotics**: `perronEigvalLimit`,
  `perronEigvecLimit`, identification with `spectralRadius`, simplicity and strict modulus
  dominance, `(t - 1)^2 \chi(t) = t^{n-1}((t - 1)(t - n) + 1) - 1`, $n - 2/n \le \lambda_M(n) < n$
  for $n \ge 4$, and $\lambda_M(n) - n \to 0$, $n(\lambda_M(n) - n) \to -1$,
  $\lambda_M(n) \to \infty$.
- **Power method convergence and Table 1**: `powerIterVec`, `powerIterRatio`, convergence
  `tendsto_powerIterRatio`, symbolic formulas for $(v_k)_1$ ($1 \le k \le 6$) and $r_k$
  ($1 \le k \le 5$), and refutations of the source typos in Table 1 for $r_4$ and $r_5$.

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex` (Section 5,
lines 490–542): `\label{asympt:exp}` and `\label{table-david}`.

## Formalization Notes

In Table 1:
1. Row $k = 4$ states $r_4 = n - \frac{n^3 + 2n + 1}{n^4 - n^3 - 3n^2 + 1}$, whereas
   $r_4 = n - \frac{n^3 - 2n - 1}{n^4 - n^3 - 3n^2 + 1}$ (at $n = 5$: $336/71 \ne 997/213$;
   `powerIterRatio_four_ne_source`).
2. Row $k = 5$ states $r_5 = n - \frac{n^3 + n^2 + 2n}{n^4 - 4n^2 - 4n - 1}$, whereas
   $r_5 = \frac{n^6 - n^5 - 5n^4 + 6n^2 + 3n}{n^5 - n^4 - 4n^3 + 3n + 1}
   = n - \frac{n^3 - n^2 - 2n}{n^4 - 2n^3 - 2n^2 + 2n + 1}$ (at $n = 6$: $666/115 \ne 6498/1127$;
   `powerIterRatio_five_ne_source`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_12568

open Filter
open scoped Topology Matrix

/-! ### 1. Block Structure, Characteristic Polynomial, and Zero Eigenvalue at $\beta = 1$ -/

section LimitCoreMatrix

/-- The `(n - 1) × (n - 1)` core block `X_m = T_m(e^{i θ}) + e eᵀ` appearing in the $\beta = 1$
limit matrix `B_{m+1}(1)`. -/
def limitCoreMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  toeplitzGen expPosSymbol m + Matrix.vecMulVec (allOnes ℂ m) (allOnes ℂ m)

/-- Definitional unfolding of `limitCoreMatrix`. -/
theorem limitCoreMatrix_def (m : ℕ) :
    limitCoreMatrix m =
      toeplitzGen expPosSymbol m + Matrix.vecMulVec (allOnes ℂ m) (allOnes ℂ m) :=
  rfl

/-- Explicit entry formula for `limitCoreMatrix`. -/
@[simp, grind =] theorem limitCoreMatrix_apply (m : ℕ) (i j : Fin m) :
    limitCoreMatrix m i j = (1 : ℂ) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rw [limitCoreMatrix_def, Matrix.add_apply, toeplitzGen_expPosSymbol_apply,
    Matrix.vecMulVec_apply, allOnes_apply, allOnes_apply, mul_one, add_comm]

/-- Real form of the core block `X_m` with entries `1 + δ_{i, j+1}`. -/
def realLimitCoreMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (1 : ℝ) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `realLimitCoreMatrix`. -/
theorem realLimitCoreMatrix_def (m : ℕ) :
    realLimitCoreMatrix m =
      Matrix.of (fun i j : Fin m ↦ (1 : ℝ) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) :=
  rfl

/-- Explicit entry formula for `realLimitCoreMatrix`. -/
@[simp, grind =] theorem realLimitCoreMatrix_apply (m : ℕ) (i j : Fin m) :
    realLimitCoreMatrix m i j = (1 : ℝ) + if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 :=
  rfl

/-- Complexifying `realLimitCoreMatrix m` yields `limitCoreMatrix m`. -/
theorem map_realLimitCoreMatrix (m : ℕ) :
    (realLimitCoreMatrix m).map Complex.ofReal = limitCoreMatrix m := by
  ext i j
  rw [Matrix.map_apply, realLimitCoreMatrix_apply, limitCoreMatrix_apply]
  split_ifs <;> push_cast <;> rfl

/-- The characteristic polynomial of `limitCoreMatrix m` is the complex base change of that of
`realLimitCoreMatrix m`. -/
theorem charpoly_realLimitCoreMatrix_map (m : ℕ) :
    (realLimitCoreMatrix m).charpoly.map (algebraMap ℝ ℂ) = (limitCoreMatrix m).charpoly := by
  rw [← Matrix.charpoly_map]
  congr 1
  exact map_realLimitCoreMatrix m

/-- Row `0` of `betaMatrix 1 n` is identically zero. -/
theorem betaMatrix_one_apply_zero_row {n : ℕ} {i j : Fin n} (hi : (i : ℕ) = 0) :
    betaMatrix 1 n i j = 0 := by
  rw [betaMatrix_apply_zero_row hi]
  simp

/-- Bottom-right `m × m` block of `betaMatrix 1 (m + 1)` equals `limitCoreMatrix m`. -/
theorem betaMatrix_one_apply_succ_succ (m : ℕ) (i j : Fin m) :
    betaMatrix 1 (m + 1) i.succ j.succ = limitCoreMatrix m i j := by
  rw [betaMatrix_apply, limitCoreMatrix_apply]
  simp

/-- Extracting the bottom-right `m × m` submatrix of `betaMatrix 1 (m + 1)` gives
`limitCoreMatrix m`. -/
theorem betaMatrix_one_submatrix_succ (m : ℕ) :
    (betaMatrix 1 (m + 1)).submatrix Fin.succ Fin.succ = limitCoreMatrix m := by
  ext i j
  exact betaMatrix_one_apply_succ_succ m i j

/-- Subdiagonal column `0` entries `(1..m, 0)` of `betaMatrix 1 (m + 1)` equal `e + e_1`. -/
theorem betaMatrix_one_apply_succ_zero (m : ℕ) (i : Fin m) :
    betaMatrix 1 (m + 1) i.succ 0 = (allOnes ℂ m + stdBasisVec ℂ m 0) i := by
  rw [betaMatrix_apply, Pi.add_apply, allOnes_apply, stdBasisVec_apply]
  simp

/-- Characteristic polynomial of `betaMatrix 1 (m + 1)` factors as
`X * (limitCoreMatrix m).charpoly` via Laplace expansion along the zero first row. -/
theorem charpoly_betaMatrix_one (m : ℕ) :
    (betaMatrix 1 (m + 1)).charpoly = Polynomial.X * (limitCoreMatrix m).charpoly := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : betaMatrix 1 (m + 1) 0 0 = 0 := betaMatrix_one_apply_zero_row (by simp)
  have hzero_col : ∀ j : Fin m,
      (-1 : Polynomial ℂ) ^ (j.succ : ℕ) *
        (betaMatrix 1 (m + 1)).charmatrix 0 j.succ *
        ((betaMatrix 1 (m + 1)).charmatrix.submatrix Fin.succ j.succ.succAbove).det = 0 := by
    intro j
    rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm,
      betaMatrix_one_apply_zero_row (by simp)]
    simp
  simp only [hzero_col, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
    Matrix.charmatrix_apply_eq, h00, map_zero, sub_zero, Fin.succAbove_zero]
  congr 1
  rw [Matrix.charpoly]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, betaMatrix_one_apply_succ_succ]
  · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ hij,
      betaMatrix_one_apply_succ_succ]

private lemma sum_triangular_poly_pow (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1),
        (Polynomial.X : Polynomial ℝ) ^ (k - j)) =
      ∑ s ∈ Finset.range (k + 1), Polynomial.C ((s + 1 : ℝ)) * Polynomial.X ^ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (i + 1), (Polynomial.X : Polynomial ℝ) ^ (k + 1 - j)) =
          Polynomial.X * ∑ j ∈ Finset.range (i + 1), Polynomial.X ^ (k - j) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show k + 1 - j = k - j + 1 by omega, pow_succ']
    have hlast : (∑ j ∈ Finset.range (k + 2), (Polynomial.X : Polynomial ℝ) ^ (k + 1 - j)) =
        ∑ s ∈ Finset.range (k + 2), Polynomial.X ^ s := by
      refine Finset.sum_bij (fun j _ ↦ k + 1 - j) (fun _ hj ↦ ?_) (fun _ ha _ hb hab ↦ ?_)
        (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hj ⊢; omega
      · rw [Finset.mem_range] at ha hb; omega
      · rw [Finset.mem_range] at hs
        exact ⟨k + 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
    have hshift :
        (∑ s ∈ Finset.range (k + 1),
            Polynomial.X * (Polynomial.C ((s + 1 : ℝ)) * Polynomial.X ^ s)) =
          ∑ s ∈ Finset.range (k + 1), Polynomial.C ((s + 1 : ℝ)) * Polynomial.X ^ (s + 1) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, mul_comm Polynomial.X (Polynomial.C _), mul_assoc, ← pow_succ']
    have hcomb :
        (∑ s ∈ Finset.range (k + 1), Polynomial.C ((s + 1 : ℝ)) * Polynomial.X ^ (s + 1)) +
          ∑ s ∈ Finset.range (k + 1), Polynomial.X ^ (s + 1) =
        ∑ s ∈ Finset.range (k + 1), Polynomial.C ((s + 1 + 1 : ℝ)) * Polynomial.X ^ (s + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hC : Polynomial.C ((s + 1 + 1 : ℝ)) = Polynomial.C ((s + 1 : ℝ)) + 1 := by
        rw [← Polynomial.C_1, ← Polynomial.C_add]
      rw [hC, add_mul, one_mul]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih, Finset.mul_sum,
      hshift, hlast,
      Finset.sum_range_succ' (fun s ↦ (Polynomial.X : Polynomial ℝ) ^ s) (k + 1),
      Finset.sum_range_succ' (fun s ↦ Polynomial.C ((s + 1 : ℝ)) * Polynomial.X ^ s) (k + 1)]
    simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add, pow_zero, Polynomial.C_1,
      one_mul, ← add_assoc, hcomb]

private def addColZeroUnipotent (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℝ) :=
  Matrix.of fun a b ↦ (if a = b then 1 else 0) + if a = 0 ∧ b ≠ 0 then 1 else 0

private lemma det_addColZeroUnipotent (n : ℕ) : (addColZeroUnipotent n).det = 1 := by
  have htri : (addColZeroUnipotent n).IsUpperTriangular := by
    intro i j hij
    have hlt : (j : ℕ) < (i : ℕ) := hij
    have hij_ne : i ≠ j := fun h ↦ by subst h; omega
    have hi0 : i ≠ 0 := fun h ↦ by simp [h] at hlt
    simp [addColZeroUnipotent, hij_ne, hi0]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [addColZeroUnipotent]

/-- Exact characteristic polynomial of `realLimitCoreMatrix m` for all `m : ℕ`:
`X^m - ∑_{k=0}^{m-1} (k + 1) X^k`. -/
theorem charpoly_realLimitCoreMatrix (m : ℕ) :
    (realLimitCoreMatrix m).charpoly =
      Polynomial.X ^ m - ∑ k ∈ Finset.range m, Polynomial.C ((k + 1 : ℝ)) * Polynomial.X ^ k := by
  cases m with
  | zero => simp
  | succ k =>
    let C := (realLimitCoreMatrix (k + 1)).charmatrix
    let p : Polynomial ℝ := Polynomial.X ^ (k + 1) -
      ∑ s ∈ Finset.range (k + 1), Polynomial.C ((s + 1 : ℝ)) * Polynomial.X ^ s
    change C.det = p
    let u : Fin (k + 1) → Polynomial ℝ := fun i ↦
      ∑ j ∈ Finset.range ((i : ℕ) + 1), Polynomial.X ^ (k - j)
    have hu0 : u 0 = Polynomial.X ^ k := by simp [u]
    have hsum_u : ∑ j : Fin (k + 1), u j =
        ∑ s ∈ Finset.range (k + 1), Polynomial.C ((s + 1 : ℝ)) * Polynomial.X ^ s := by
      change (∑ j : Fin (k + 1), ∑ t ∈ Finset.range ((j : ℕ) + 1),
          (Polynomial.X : Polynomial ℝ) ^ (k - t)) = _
      rw [Fin.sum_univ_eq_sum_range fun j ↦
        ∑ t ∈ Finset.range (j + 1), (Polynomial.X : Polynomial ℝ) ^ (k - t)]
      exact sum_triangular_poly_pow k
    have hCu : ∀ i : Fin (k + 1), (∑ j : Fin (k + 1), u j • C i j) = p := by
      intro i
      have hterm : ∀ j : Fin (k + 1), u j • C i j =
          ((if i = j then Polynomial.X * u i else 0) -
            if (i : ℕ) = (j : ℕ) + 1 then u j else 0) - u j := by
        intro j
        rw [smul_eq_mul]
        dsimp only [C]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.charmatrix_apply_eq, realLimitCoreMatrix_apply]
          simp; ring
        · rw [Matrix.charmatrix_apply_ne _ _ _ hij, realLimitCoreMatrix_apply]
          simp only [hij, ↓reduceIte, map_add, map_one, neg_add_rev]
          by_cases h1 : (i : ℕ) = (j : ℕ) + 1
          · simp [h1]; ring
          · simp [h1]
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_u]
      have hsub :
          Polynomial.X * u i - (∑ j : Fin (k + 1), if (i : ℕ) = (j : ℕ) + 1 then u j else 0) =
            Polynomial.X ^ (k + 1) := by
        rcases eq_or_ne (i : ℕ) 0 with hi0 | hi_ne
        · have hi' : i = 0 := Fin.ext hi0
          subst hi'
          have hzero : (∑ j : Fin (k + 1), if (0 : ℕ) = (j : ℕ) + 1 then u j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ by omega
          rw [Fin.val_zero, hzero, sub_zero, hu0, ← pow_succ' Polynomial.X k]
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
          have hr_lt : r < k + 1 := by omega
          have hsum_single :
              (∑ j : Fin (k + 1), if (i : ℕ) = (j : ℕ) + 1 then u j else 0) = u ⟨r, hr_lt⟩ := by
            rw [Finset.sum_eq_single ⟨r, hr_lt⟩
              (fun j _ hj ↦ ite_eq_right fun h ↦ by
                have hne : (j : ℕ) ≠ r := Fin.val_ne_of_ne hj
                omega)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp [hr]
          rw [hsum_single]
          dsimp only [u]
          rw [hr, Finset.sum_range_succ' (fun j ↦ Polynomial.X ^ (k - j)) (r + 1)]
          simp only [Nat.sub_zero, mul_add]
          have hshift :
              (Polynomial.X : Polynomial ℝ) * ∑ j ∈ Finset.range (r + 1),
                  (Polynomial.X : Polynomial ℝ) ^ (k - (j + 1)) =
                ∑ j ∈ Finset.range (r + 1), (Polynomial.X : Polynomial ℝ) ^ (k - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [← pow_succ' (Polynomial.X : Polynomial ℝ) (k - (j + 1)),
              show k - (j + 1) + 1 = k - j by omega]
          rw [hshift, ← pow_succ' (Polynomial.X : Polynomial ℝ) k]
          ring
      rw [hsub]
    have hdet1 : (C.updateCol 0 (fun _ ↦ p)).det = Polynomial.X ^ k * C.det := by
      have heq : C.updateCol 0 (fun _ ↦ p) =
          C.updateCol 0 (fun i ↦ ∑ j : Fin (k + 1), u j • C i j) := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hj : j = 0
        · subst hj; simp only [Matrix.updateCol_self, ← hCu i, smul_eq_mul]
        · simp [hj]
      rw [heq, Matrix.det_updateCol_sum, smul_eq_mul, hu0]
    have hdet2 : (C.updateCol 0 (fun _ ↦ p)).det = p * (C.updateCol 0 (fun _ ↦ 1)).det := by
      have hp : (fun _ : Fin (k + 1) ↦ p) = p • fun _ : Fin (k + 1) ↦ (1 : Polynomial ℝ) := by
        ext i; simp
      rw [hp, Matrix.det_updateCol_smul]
    let B := C.updateCol 0 (fun _ ↦ 1) * addColZeroUnipotent k
    have hdet3 : (C.updateCol 0 (fun _ ↦ 1)).det = B.det := by
      dsimp only [B]; rw [Matrix.det_mul, det_addColZeroUnipotent, mul_one]
    have hB_entry : ∀ i j : Fin (k + 1), B i j =
        if j = 0 then 1
        else (if i = j then Polynomial.X else 0) - if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
      intro i j
      dsimp only [B]
      rw [Matrix.mul_apply]
      by_cases hj : j = 0
      · subst hj
        have hcol0 : ∀ a : Fin (k + 1), addColZeroUnipotent k a 0 = if a = 0 then 1 else 0 := by
          intro a; simp [addColZeroUnipotent]
        simp [hcol0, Matrix.updateCol_self]
      · have hcolj : ∀ a : Fin (k + 1), addColZeroUnipotent k a j =
            (if a = j then 1 else 0) + if a = 0 then 1 else 0 := fun a ↦ by
          simp [addColZeroUnipotent, hj]
        simp only [hcolj, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.updateCol_ne hj,
          Matrix.updateCol_self]
        dsimp only [C]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.charmatrix_apply_eq, realLimitCoreMatrix_apply]
          simp [hj]
        · rw [Matrix.charmatrix_apply_ne _ _ _ hij, realLimitCoreMatrix_apply]
          simp [hj, hij]
    have hB_tri : B.IsLowerTriangular := by
      intro i j hij
      rw [hB_entry]
      have hlt : (i : ℕ) < (j : ℕ) := hij
      have hne : i ≠ j := fun h ↦ by subst h; omega
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hlt
      simp [hj0, hne, show (i : ℕ) ≠ (j : ℕ) + 1 by omega]
    have hB_det : B.det = Polynomial.X ^ k := by
      rw [Matrix.det_of_isLowerTriangular _ hB_tri, Fin.prod_univ_succ]
      have hB0 : B 0 0 = 1 := by rw [hB_entry]; simp
      have hBsucc : ∀ i : Fin k, B i.succ i.succ = Polynomial.X := fun i ↦ by
        rw [hB_entry]
        simp [Fin.succ_ne_zero i]
      simp [hB0, hBsucc]
    have hmul : Polynomial.X ^ k * C.det = Polynomial.X ^ k * p := by
      calc
        Polynomial.X ^ k * C.det = (C.updateCol 0 (fun _ ↦ p)).det := hdet1.symm
        _ = p * (C.updateCol 0 (fun _ ↦ 1)).det := hdet2
        _ = p * B.det := by rw [hdet3]
        _ = Polynomial.X ^ k * p := by rw [hB_det, mul_comm]
    exact mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero) hmul

/-- For `m = 0`, the characteristic polynomial of `realLimitCoreMatrix 0` is `1`. -/
theorem charpoly_realLimitCoreMatrix_zero : (realLimitCoreMatrix 0).charpoly = 1 := by
  simp

/-- Exact characteristic polynomial of `limitCoreMatrix m` over `ℂ`. -/
theorem charpoly_limitCoreMatrix (m : ℕ) :
    (limitCoreMatrix m).charpoly =
      Polynomial.X ^ m - ∑ k ∈ Finset.range m, Polynomial.C ((k + 1 : ℂ)) * Polynomial.X ^ k := by
  rw [← charpoly_realLimitCoreMatrix_map, charpoly_realLimitCoreMatrix]
  simp [Polynomial.map_sub, Polynomial.map_sum]

/-- For `m ≥ 1`, `det (realLimitCoreMatrix m) = (-1)^(m + 1)`. -/
theorem det_realLimitCoreMatrix {m : ℕ} (hm : 1 ≤ m) :
    (realLimitCoreMatrix m).det = (-1 : ℝ) ^ (m + 1) := by
  have heval0 :
      (realLimitCoreMatrix m).charpoly.eval 0 = (-1 : ℝ) ^ m * (realLimitCoreMatrix m).det := by
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin m) (0 : ℝ) - realLimitCoreMatrix m = -realLimitCoreMatrix m := by
      ext i j; simp
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
  have hpoly0 : (realLimitCoreMatrix m).charpoly.eval 0 = -1 := by
    rw [charpoly_realLimitCoreMatrix]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero k), ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_range_succ']
    simp
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (realLimitCoreMatrix m).det = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (realLimitCoreMatrix m).det) := by
      rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℝ) ^ m * (realLimitCoreMatrix m).charpoly.eval 0 := by rw [heval0]
    _ = (-1 : ℝ) ^ m * (-1) := by rw [hpoly0]
    _ = (-1 : ℝ) ^ (m + 1) := by rw [pow_succ]

/-- For `m ≥ 1`, `det (limitCoreMatrix m) = (-1)^(m + 1)`. -/
theorem det_limitCoreMatrix {m : ℕ} (hm : 1 ≤ m) :
    (limitCoreMatrix m).det = (-1 : ℂ) ^ (m + 1) := by
  have hmap : Complex.ofRealHom.mapMatrix (realLimitCoreMatrix m) = limitCoreMatrix m :=
    map_realLimitCoreMatrix m
  rw [← hmap, ← RingHom.map_det, det_realLimitCoreMatrix hm]
  simp

/-- For `m ≥ 1`, `realLimitCoreMatrix m` has unit determinant (hence is invertible). -/
theorem isUnit_det_realLimitCoreMatrix {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (realLimitCoreMatrix m).det := by
  rw [det_realLimitCoreMatrix hm]
  exact IsUnit.pow _ isUnit_one.neg

/-- For `m ≥ 1`, `limitCoreMatrix m` has unit determinant (hence is invertible). -/
theorem isUnit_det_limitCoreMatrix {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (limitCoreMatrix m).det := by
  rw [det_limitCoreMatrix hm]
  exact IsUnit.pow _ isUnit_one.neg

/-- At `β = 1`, `0` is a simple root of the characteristic polynomial of `B_{m+1}(1)` for
`m ≥ 1`. -/
theorem rootMultiplicity_zero_charpoly_betaMatrix_one {m : ℕ} (hm : 1 ≤ m) :
    (betaMatrix 1 (m + 1)).charpoly.rootMultiplicity 0 = 1 := by
  rw [charpoly_betaMatrix_one]
  have hne0 : (limitCoreMatrix m).charpoly.eval 0 ≠ 0 := by
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin m) (0 : ℂ) - limitCoreMatrix m = -limitCoreMatrix m := by
      ext i j; simp
    rw [hmat, Matrix.det_neg, Fintype.card_fin, det_limitCoreMatrix hm]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hpoly_ne : (limitCoreMatrix m).charpoly ≠ 0 := fun h ↦ by simp [h] at hne0
  have hmul_ne : Polynomial.X * (limitCoreMatrix m).charpoly ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero hpoly_ne
  rw [Polynomial.rootMultiplicity_mul hmul_ne, ← sub_zero (Polynomial.X : Polynomial ℂ),
    ← map_zero (Polynomial.C (R := ℂ)), Polynomial.rootMultiplicity_X_sub_C_self]
  have hrm0 : (limitCoreMatrix m).charpoly.rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hne0)
  rw [hrm0, add_zero]

/-- Characterization of the zero eigenspace of `B_{m+1}(1)` for `m ≥ 1`:
`B_{m+1}(1) w = 0` iff `w = w_0 [1; -X_m⁻¹ (e + e_1)]`. -/
theorem mulVec_betaMatrix_one_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (w : Fin (m + 1) → ℂ) :
    betaMatrix 1 (m + 1) *ᵥ w = 0 ↔
      w = w 0 • Fin.cons 1 (-(limitCoreMatrix m)⁻¹ *ᵥ (allOnes ℂ m + stdBasisVec ℂ m 0)) := by
  let r : Fin m → ℂ := allOnes ℂ m + stdBasisVec ℂ m 0
  let s : Fin m → ℂ := -(limitCoreMatrix m)⁻¹ *ᵥ r
  have htail_eq : ∀ (u : Fin (m + 1) → ℂ) (i : Fin m),
      (betaMatrix 1 (m + 1) *ᵥ u) i.succ = u 0 * r i + (limitCoreMatrix m *ᵥ Fin.tail u) i := by
    intro u i
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_succ]
    simp only [Fin.tail, betaMatrix_one_apply_succ_zero, betaMatrix_one_apply_succ_succ]
    change r i * u 0 + ∑ x : Fin m, limitCoreMatrix m i x * u x.succ =
      u 0 * r i + ∑ x : Fin m, limitCoreMatrix m i x * u x.succ
    ring
  have hu : IsUnit (limitCoreMatrix m).det := isUnit_det_limitCoreMatrix hm
  constructor
  · intro hw
    have hsys : limitCoreMatrix m *ᵥ Fin.tail w = -(w 0 • r) := by
      ext i
      have hi := congrFun hw i.succ
      rw [htail_eq w i, Pi.zero_apply] at hi
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      exact eq_neg_of_add_eq_zero_right hi
    have htail_val : Fin.tail w = w 0 • s := by
      calc
        Fin.tail w = (1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ Fin.tail w := by rw [Matrix.one_mulVec]
        _ = ((limitCoreMatrix m)⁻¹ * limitCoreMatrix m) *ᵥ Fin.tail w := by
            rw [Matrix.nonsing_inv_mul _ hu]
        _ = (limitCoreMatrix m)⁻¹ *ᵥ (limitCoreMatrix m *ᵥ Fin.tail w) := by
            rw [Matrix.mulVec_mulVec]
        _ = (limitCoreMatrix m)⁻¹ *ᵥ -(w 0 • r) := by rw [hsys]
        _ = w 0 • s := by
            simp [s, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg]
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp
    · simpa [Fin.cons_succ, Fin.tail, s, r, Pi.smul_apply, smul_eq_mul] using congrFun htail_val i
  · intro hw
    rw [hw]
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp [Matrix.mulVec, dotProduct]
    · have hw0 : (w 0 • Fin.cons 1 s) 0 = w 0 := by simp
      have hwtail : Fin.tail (w 0 • Fin.cons 1 s) = w 0 • s := by
        ext j; simp [Fin.tail]
      have hmul : limitCoreMatrix m *ᵥ (w 0 • s) = -(w 0 • r) := by
        calc
          limitCoreMatrix m *ᵥ (w 0 • s)
              = w 0 • (limitCoreMatrix m *ᵥ s) := Matrix.mulVec_smul _ _ _
          _ = w 0 • (-((limitCoreMatrix m * (limitCoreMatrix m)⁻¹) *ᵥ r)) := by
              simp [s, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
          _ = -(w 0 • r) := by
              rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, smul_neg]
      have hi := htail_eq (w 0 • Fin.cons 1 s) i
      rw [hw0, hwtail, hmul] at hi
      rw [hi]
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, r]
      ring

/-- Every nonzero null vector `w` of `B_{m+1}(1)` (`m ≥ 1`) has nonzero first coordinate `w 0`. -/
theorem apply_zero_ne_zero_of_mulVec_betaMatrix_one_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {w : Fin (m + 1) → ℂ} (hw0 : w ≠ 0) (hw : betaMatrix 1 (m + 1) *ᵥ w = 0) :
    w 0 ≠ 0 := by
  intro h0
  rw [mulVec_betaMatrix_one_eq_zero_iff hm, h0, zero_smul] at hw
  exact hw0 hw

end LimitCoreMatrix

/-! ### 2. Perron–Frobenius Dominant Eigenvalue $\lambda_M(n)$ and Asymptotics -/

section PerronFrobeniusLimit

/-- Every entry of `realLimitCoreMatrix m` is strictly positive (`≥ 1`). -/
theorem realLimitCoreMatrix_pos (m : ℕ) (i j : Fin m) : 0 < realLimitCoreMatrix m i j := by
  rw [realLimitCoreMatrix_apply]
  split_ifs <;> norm_num

/-- `realLimitCoreMatrix m` is irreducible for `m ≥ 1`. -/
theorem isIrreducible_realLimitCoreMatrix {m : ℕ} (_hm : 1 ≤ m) :
    (realLimitCoreMatrix m).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ (realLimitCoreMatrix_pos m i j).le)]
  intro i j
  exact ⟨1, one_pos, by simpa using realLimitCoreMatrix_pos m i j⟩

/-- The Perron–Frobenius dominant real eigenvalue `λ_M(n)` of `X_{n-1}` (`n ≥ 2`), defined as the
strictly positive eigenvalue corresponding to a strictly positive eigenvector. -/
def perronEigvalLimit (n : ℕ) : ℝ :=
  Classical.choose (Matrix.exists_mulVec_eq_smul_of_pos (realLimitCoreMatrix_pos (n - 1)))

/-- Strictly positive Perron eigenvector `v ∈ ℝ^{n-1}` of `X_{n-1}` associated with
`perronEigvalLimit n`. -/
def perronEigvecLimit (n : ℕ) : Fin (n - 1) → ℝ :=
  Classical.choose
    (Classical.choose_spec
      (Matrix.exists_mulVec_eq_smul_of_pos (realLimitCoreMatrix_pos (n - 1)))).2

/-- `perronEigvalLimit n` is strictly positive. -/
theorem perronEigvalLimit_pos (n : ℕ) : 0 < perronEigvalLimit n :=
  (Classical.choose_spec
    (Matrix.exists_mulVec_eq_smul_of_pos (realLimitCoreMatrix_pos (n - 1)))).1

/-- Every entry of `perronEigvecLimit n` is strictly positive. -/
theorem perronEigvecLimit_pos (n : ℕ) (i : Fin (n - 1)) : 0 < perronEigvecLimit n i :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Matrix.exists_mulVec_eq_smul_of_pos (realLimitCoreMatrix_pos (n - 1)))).2).1 i

/-- Eigenvector equation `X_{n-1} *ᵥ v = λ_M(n) • v`. -/
theorem realLimitCoreMatrix_mulVec_perronEigvecLimit (n : ℕ) :
    realLimitCoreMatrix (n - 1) *ᵥ perronEigvecLimit n =
      perronEigvalLimit n • perronEigvecLimit n :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Matrix.exists_mulVec_eq_smul_of_pos (realLimitCoreMatrix_pos (n - 1)))).2).2

/-- For `n ≥ 2`, `perronEigvalLimit n` equals the spectral radius of `limitCoreMatrix (n - 1)`. -/
theorem spectralRadius_limitCoreMatrix {n : ℕ} (hn : 2 ≤ n) :
    spectralRadius ℂ (limitCoreMatrix (n - 1)) = ENNReal.ofReal (perronEigvalLimit n) := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  rw [← map_realLimitCoreMatrix]
  exact Matrix.spectralRadius_eq_of_mulVec_eq_smul
    (fun i j ↦ (realLimitCoreMatrix_pos (n - 1) i j).le)
    (perronEigvecLimit_pos n) (realLimitCoreMatrix_mulVec_perronEigvecLimit n)

/-- For `n ≥ 2`, `perronEigvalLimit n` is a root of `(realLimitCoreMatrix (n - 1)).charpoly`. -/
theorem isRoot_charpoly_realLimitCoreMatrix_perronEigvalLimit {n : ℕ} (hn : 2 ≤ n) :
    (realLimitCoreMatrix (n - 1)).charpoly.IsRoot (perronEigvalLimit n) := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨perronEigvecLimit n, ?_, realLimitCoreMatrix_mulVec_perronEigvecLimit n⟩
  intro h0
  have hp := perronEigvecLimit_pos n ⟨0, by omega⟩
  rw [h0] at hp
  exact lt_irrefl 0 hp

/-- For `n ≥ 2`, `perronEigvalLimit n` is a simple root of `(realLimitCoreMatrix (n - 1)).charpoly`.
-/
theorem rootMultiplicity_charpoly_perronEigvalLimit {n : ℕ} (hn : 2 ≤ n) :
    (realLimitCoreMatrix (n - 1)).charpoly.rootMultiplicity (perronEigvalLimit n) = 1 := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  exact (isIrreducible_realLimitCoreMatrix (m := n - 1) (by omega)).rootMultiplicity_charpoly_eq_one
    (perronEigvecLimit_pos n) (realLimitCoreMatrix_mulVec_perronEigvecLimit n)

/-- For `n ≥ 2`, `(perronEigvalLimit n : ℂ)` is a simple root of
`(limitCoreMatrix (n - 1)).charpoly`. -/
theorem rootMultiplicity_charpoly_limitCoreMatrix_perronEigvalLimit {n : ℕ} (hn : 2 ≤ n) :
    (limitCoreMatrix (n - 1)).charpoly.rootMultiplicity (perronEigvalLimit n : ℂ) = 1 := by
  have hcast : (perronEigvalLimit n : ℂ) = algebraMap ℝ ℂ (perronEigvalLimit n) := rfl
  rw [← charpoly_realLimitCoreMatrix_map, hcast,
    ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective]
  exact rootMultiplicity_charpoly_perronEigvalLimit hn

/-- Every complex eigenvalue of `limitCoreMatrix (n - 1)` has modulus `≤ perronEigvalLimit n`. -/
theorem norm_le_perronEigvalLimit_of_mem_roots {n : ℕ} (_hn : 2 ≤ n) {μ : ℂ}
    (hμ : μ ∈ (limitCoreMatrix (n - 1)).charpoly.roots) :
    ‖μ‖ ≤ perronEigvalLimit n := by
  have hspec : μ ∈ spectrum ℂ (limitCoreMatrix (n - 1)) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
  obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec
  rw [← map_realLimitCoreMatrix] at hAz
  exact Matrix.norm_le_of_mulVec_le_smul
    (fun i j ↦ (realLimitCoreMatrix_pos (n - 1) i j).le)
    (perronEigvecLimit_pos n) (realLimitCoreMatrix_mulVec_perronEigvecLimit n).le hz hAz

/-- Every complex eigenvalue `μ ≠ perronEigvalLimit n` of `limitCoreMatrix (n - 1)` has modulus
strictly less than `perronEigvalLimit n`. -/
theorem norm_lt_perronEigvalLimit_of_mem_roots {n : ℕ} (hn : 2 ≤ n) {μ : ℂ}
    (hμ : μ ∈ (limitCoreMatrix (n - 1)).charpoly.roots)
    (hne : μ ≠ (perronEigvalLimit n : ℂ)) :
    ‖μ‖ < perronEigvalLimit n := by
  refine lt_of_le_of_ne (norm_le_perronEigvalLimit_of_mem_roots hn hμ) ?_
  intro heq
  have hspec : μ ∈ spectrum ℂ (limitCoreMatrix (n - 1)) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
  obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec
  rw [← map_realLimitCoreMatrix] at hAz
  exact hne (Matrix.eq_of_norm_eq_of_mulVec_eq_smul (realLimitCoreMatrix_pos (n - 1))
    (perronEigvecLimit_pos n) (realLimitCoreMatrix_mulVec_perronEigvecLimit n) hz hAz heq)

/-- At `n = 2`, `X_1 = [[1]]`, so `perronEigvalLimit 2 = 1`. -/
theorem perronEigvalLimit_two : perronEigvalLimit 2 = 1 := by
  have h := congrFun (realLimitCoreMatrix_mulVec_perronEigvecLimit 2) 0
  have hv : 0 < perronEigvecLimit 2 0 := perronEigvecLimit_pos 2 0
  simp [Matrix.mulVec, dotProduct, realLimitCoreMatrix_apply] at h
  exact mul_right_cancel₀ hv.ne' (by linarith)

private lemma mul_sum_succ_mul_pow (m : ℕ) (t : ℝ) :
    (t - 1) * ∑ k ∈ Finset.range m, ((k + 1 : ℝ)) * t ^ k =
      (m : ℝ) * t ^ m - ∑ j ∈ Finset.range m, t ^ j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast; ring

private lemma mul_sum_pow (m : ℕ) (t : ℝ) :
    (t - 1) * ∑ j ∈ Finset.range m, t ^ j = t ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Exact algebraic identity satisfied by the characteristic polynomial of
`realLimitCoreMatrix (n - 1)` for `n ≥ 2`:
`(t - 1)^2 \chi(t) = t^{n-1}((t - 1)(t - n) + 1) - 1`. -/
theorem charpoly_realLimitCoreMatrix_mul_sub_one_sq {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (t - 1) ^ 2 * (realLimitCoreMatrix (n - 1)).charpoly.eval t =
      t ^ (n - 1) * ((t - 1) * (t - (n : ℝ)) + 1) - 1 := by
  rw [charpoly_realLimitCoreMatrix, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have h1 : (t - 1) ^ 2 * ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℝ)) * t ^ k =
      ((n - 1 : ℕ) : ℝ) * (t - 1) * t ^ (n - 1) - (t ^ (n - 1) - 1) := by
    calc
      (t - 1) ^ 2 * ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℝ)) * t ^ k
          = (t - 1) * ((t - 1) * ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℝ)) * t ^ k) := by ring
      _ = (t - 1) * (((n - 1 : ℕ) : ℝ) * t ^ (n - 1) - ∑ j ∈ Finset.range (n - 1), t ^ j) := by
          rw [mul_sum_succ_mul_pow]
      _ = ((n - 1 : ℕ) : ℝ) * (t - 1) * t ^ (n - 1) - (t ^ (n - 1) - 1) := by
          rw [mul_sub, mul_sum_pow]; ring
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [mul_sub, h1, hcast]
  ring

/-- Upper bound `perronEigvalLimit n < n` for all `n ≥ 2`. -/
theorem perronEigvalLimit_lt {n : ℕ} (hn : 2 ≤ n) : perronEigvalLimit n < (n : ℝ) := by
  by_contra! hge
  set lam := perronEigvalLimit n
  have hroot : (realLimitCoreMatrix (n - 1)).charpoly.eval lam = 0 :=
    isRoot_charpoly_realLimitCoreMatrix_perronEigvalLimit hn
  have hid := charpoly_realLimitCoreMatrix_mul_sub_one_sq hn lam
  rw [hroot, mul_zero] at hid
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlam2 : (2 : ℝ) ≤ lam := hn2.trans hge
  have hpow : (2 : ℝ) ≤ lam ^ (n - 1) :=
    le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n - 1))
      (pow_le_pow_left₀ (by norm_num) hlam2 (n - 1))
  have hquad : 1 ≤ (lam - 1) * (lam - (n : ℝ)) + 1 := by nlinarith
  have hprod : 2 ≤ lam ^ (n - 1) * ((lam - 1) * (lam - (n : ℝ)) + 1) := by nlinarith
  linarith

/-- Lower bound `n - 2 / n ≤ perronEigvalLimit n` for `n ≥ 4` via the Intermediate Value Theorem. -/
theorem sub_two_div_le_perronEigvalLimit {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) - 2 / (n : ℝ) ≤ perronEigvalLimit n := by
  let p := (realLimitCoreMatrix (n - 1)).charpoly
  let a : ℝ := (n : ℝ) - 2 / (n : ℝ)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_gt : (3 : ℝ) < a := by
    have : 2 / (n : ℝ) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_real
    dsimp only [a]; linarith
  have hab : a ≤ (n : ℝ) := by
    dsimp only [a]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn_pos.le]
  have hpa : p.eval a < 0 := by
    have hid := charpoly_realLimitCoreMatrix_mul_sub_one_sq (by omega : 2 ≤ n) a
    have ha1 : 0 < (a - 1) ^ 2 := by nlinarith
    have hquad : (a - 1) * (a - (n : ℝ)) + 1 < 0 := by
      have h1 : (a - 1) * (a - (n : ℝ)) + 1 = -1 + 2 / (n : ℝ) + 4 / (n : ℝ) ^ 2 := by
        dsimp only [a]; field_simp [hn_pos.ne']; ring
      have h2 : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
      have h3 : 4 / (n : ℝ) ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]; nlinarith
      linarith
    have hpow : 0 < a ^ (n - 1) := pow_pos (by linarith) _
    have hrhs : a ^ (n - 1) * ((a - 1) * (a - (n : ℝ)) + 1) - 1 < 0 := by nlinarith
    nlinarith
  have hpn : 0 < p.eval (n : ℝ) := by
    have hid := charpoly_realLimitCoreMatrix_mul_sub_one_sq (by omega : 2 ≤ n) (n : ℝ)
    have hn1 : 0 < ((n : ℝ) - 1) ^ 2 := by nlinarith
    have hpow : (1 : ℝ) < (n : ℝ) ^ (n - 1) :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) <|
        le_trans
          (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ n - 1))
          (pow_le_pow_left₀ (by norm_num) hn_real (n - 1))
    have hrhs : 0 < (n : ℝ) ^ (n - 1) * (((n : ℝ) - 1) * ((n : ℝ) - (n : ℝ)) + 1) - 1 := by
      nlinarith
    nlinarith
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hab p.continuous.continuousOn ⟨hpa.le, hpn.le⟩
  have hr_root : (r : ℂ) ∈ (limitCoreMatrix (n - 1)).charpoly.roots := by
    rw [Polynomial.mem_roots]
    · rw [Polynomial.IsRoot, ← charpoly_realLimitCoreMatrix_map]
      change (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ r) = 0
      rw [Polynomial.eval_map]
      have h := Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) r
      simp only [RingHom.comp_id] at h
      have hr0' : p.eval r = 0 := hr0
      rw [← h]
      change algebraMap ℝ ℂ (p.eval r) = 0
      rw [hr0', map_zero]
    · rw [← charpoly_realLimitCoreMatrix_map]
      exact (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr
        (Matrix.charpoly_monic _).ne_zero
  have hnorm := norm_le_perronEigvalLimit_of_mem_roots (by omega : 2 ≤ n) hr_root
  rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by linarith) hrIcc.1)] at hnorm
  exact hrIcc.1.trans hnorm

/-- Leading asymptotic `λ_M(n) - n → 0` (`c_0 = 0`). -/
theorem tendsto_perronEigvalLimit_sub_atTop :
    Tendsto (fun n : ℕ ↦ perronEigvalLimit n - (n : ℝ)) atTop (nhds 0) := by
  have hlow : Tendsto (fun n : ℕ ↦ -(2 / (n : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn; linarith [sub_two_div_le_perronEigvalLimit hn]
  · filter_upwards [eventually_ge_atTop 2] with n hn; linarith [perronEigvalLimit_lt hn]

/-- `perronEigvalLimit n → +∞` as `n → +∞`. -/
theorem tendsto_perronEigvalLimit_atTop :
    Tendsto perronEigvalLimit atTop atTop := by
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 2 / (n : ℝ)) atTop atTop := by
    have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [sub_eq_add_neg] using tendsto_natCast_atTop_atTop.atTop_add hdiv.neg
  refine tendsto_atTop_mono' atTop ?_ hsub
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact sub_two_div_le_perronEigvalLimit hn

/-- Second-order asymptotic `n * (λ_M(n) - n) → -1` (`c_1 = -1`). -/
theorem tendsto_mul_perronEigvalLimit_sub_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (perronEigvalLimit n - (n : ℝ))) atTop (nhds (-1)) := by
  have hden_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (perronEigvalLimit n - 1)) atTop (nhds 1) := by
    have hinv_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hq : Tendsto (fun n : ℕ ↦
        (1 : ℝ) + (perronEigvalLimit n - (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) - (1 : ℝ) / (n : ℝ))
        atTop (nhds (1 + 0 * 0 - 0)) :=
      (tendsto_const_nhds.add (tendsto_perronEigvalLimit_sub_atTop.mul hinv_nat)).sub hinv_nat
    have hq1 : Tendsto (fun n : ℕ ↦
        (1 + (perronEigvalLimit n - (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) - (1 : ℝ) / (n : ℝ))⁻¹)
        atTop (nhds 1) := by
      convert hq.inv₀ (by norm_num) using 2
      norm_num
    refine hq1.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam : (3 : ℝ) < perronEigvalLimit n := by
      have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith [sub_two_div_le_perronEigvalLimit hn]
    have hlam1 : perronEigvalLimit n - 1 ≠ 0 := by linarith
    field_simp [hn0, hlam1]
    ring
  have hpow_lim :
      Tendsto (fun n : ℕ ↦ (perronEigvalLimit n ^ (n - 1))⁻¹ - 1) atTop (nhds (-1)) := by
    have hhalf : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n - 1))⁻¹) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact (h0.comp (tendsto_sub_atTop_nat 1)).congr fun n ↦ by simp [inv_pow]
    have hinv : Tendsto (fun n : ℕ ↦ (perronEigvalLimit n ^ (n - 1))⁻¹) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
        (Eventually.of_forall fun n ↦ inv_nonneg.mpr (pow_nonneg (perronEigvalLimit_pos n).le _)) ?_
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hlam2 : (2 : ℝ) ≤ perronEigvalLimit n := by
        linarith [sub_two_div_le_perronEigvalLimit hn]
      exact inv_anti₀ (pow_pos (by norm_num) _) (pow_le_pow_left₀ (by norm_num) hlam2 _)
    simpa using hinv.sub tendsto_const_nhds
  have hprod := hden_lim.mul hpow_lim
  simp only [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hroot : (realLimitCoreMatrix (n - 1)).charpoly.eval (perronEigvalLimit n) = 0 :=
    isRoot_charpoly_realLimitCoreMatrix_perronEigvalLimit (by omega : 2 ≤ n)
  have hid := charpoly_realLimitCoreMatrix_mul_sub_one_sq (by omega : 2 ≤ n) (perronEigvalLimit n)
  rw [hroot, mul_zero] at hid
  have hpow0 : perronEigvalLimit n ^ (n - 1) ≠ 0 := pow_ne_zero _ (perronEigvalLimit_pos n).ne'
  have hlam : (3 : ℝ) < perronEigvalLimit n := by
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith [sub_two_div_le_perronEigvalLimit hn]
  have hlam1 : perronEigvalLimit n - 1 ≠ 0 := by linarith
  have heq : (perronEigvalLimit n - 1) * (perronEigvalLimit n - (n : ℝ)) =
      (perronEigvalLimit n ^ (n - 1))⁻¹ - 1 := by
    apply eq_sub_of_add_eq
    apply mul_right_cancel₀ hpow0
    calc
      ((perronEigvalLimit n - 1) * (perronEigvalLimit n - (n : ℝ)) + 1) *
          perronEigvalLimit n ^ (n - 1)
          = perronEigvalLimit n ^ (n - 1) *
              ((perronEigvalLimit n - 1) * (perronEigvalLimit n - (n : ℝ)) + 1) := by ring
      _ = 1 := by linarith
      _ = (perronEigvalLimit n ^ (n - 1))⁻¹ * perronEigvalLimit n ^ (n - 1) :=
          (inv_mul_cancel₀ hpow0).symm
  rw [← heq]
  field_simp [hlam1]

end PerronFrobeniusLimit

/-! ### 3. Power Method Convergence and Table 1 Symbolic Iterates -/

section PowerMethod

/-- The `k`-th power-method iterate `v_k = X_m^k e` starting from the all-ones vector `e` of length
`m`. -/
def powerIterVec (m k : ℕ) : Fin m → ℝ :=
  ((realLimitCoreMatrix m) ^ k) *ᵥ allOnes ℝ m

/-- Definitional unfolding of `powerIterVec`. -/
theorem powerIterVec_def (m k : ℕ) :
    powerIterVec m k = ((realLimitCoreMatrix m) ^ k) *ᵥ allOnes ℝ m :=
  rfl

/-- Initial power-method vector `v_0 = e`. -/
@[simp] theorem powerIterVec_zero (m : ℕ) : powerIterVec m 0 = allOnes ℝ m := by
  simp [powerIterVec_def]

/-- Recurrence `v_{k+1} = X_m v_k`. -/
theorem powerIterVec_succ (m k : ℕ) :
    powerIterVec m (k + 1) = realLimitCoreMatrix m *ᵥ powerIterVec m k := by
  rw [powerIterVec_def, powerIterVec_def, pow_succ', Matrix.mulVec_mulVec]

/-- Every entry of every power-method iterate `v_k` (`m ≥ 1`) is strictly positive. -/
theorem powerIterVec_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (i : Fin m) :
    0 < powerIterVec m k i := by
  induction k generalizing i with
  | zero => simp [allOnes_apply]
  | succ k ih =>
    rw [powerIterVec_succ, Matrix.mulVec, dotProduct]
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos
      (fun j _ ↦ mul_pos (realLimitCoreMatrix_pos m i j) (ih j)) Finset.univ_nonempty

/-- Scalar power-method ratio `r_k = (v_{k+1})_0 / (v_k)_0` on `X_{n-1}` (defined as `0` for
`n < 2`). -/
def powerIterRatio (n k : ℕ) : ℝ :=
  if h : 2 ≤ n then
    powerIterVec (n - 1) (k + 1) ⟨0, by omega⟩ / powerIterVec (n - 1) k ⟨0, by omega⟩
  else 0

/-- Definitional unfolding of `powerIterRatio`. -/
theorem powerIterRatio_def (n k : ℕ) :
    powerIterRatio n k =
      if h : 2 ≤ n then
        powerIterVec (n - 1) (k + 1) ⟨0, by omega⟩ / powerIterVec (n - 1) k ⟨0, by omega⟩
      else 0 :=
  rfl

/-- Evaluation of `powerIterRatio` for `n ≥ 2`. -/
theorem powerIterRatio_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    powerIterRatio n k =
      powerIterVec (n - 1) (k + 1) ⟨0, by omega⟩ / powerIterVec (n - 1) k ⟨0, by omega⟩ := by
  simp [powerIterRatio_def, hn]

/-- Power-method convergence: for every `n ≥ 2`, the ratio sequence `r_k` converges to the Perron
root `λ_M(n)`. -/
theorem tendsto_powerIterRatio {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (powerIterRatio n) atTop (nhds (perronEigvalLimit n)) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [perronEigvalLimit_two]
    have hconst : ∀ k : ℕ, powerIterVec 1 k 0 = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [powerIterVec_succ, Matrix.mulVec, dotProduct]
        simp [realLimitCoreMatrix_apply, ih]
    have hr : powerIterRatio 2 = fun _ ↦ 1 := by
      ext k
      rw [powerIterRatio_eq le_rfl]
      change powerIterVec 1 (k + 1) 0 / powerIterVec 1 k 0 = 1
      rw [hconst (k + 1), hconst k, div_one]
    rw [hr]
    exact tendsto_const_nhds
  · let m := n - 1
    have hm1 : 1 ≤ m := by omega
    let lam := perronEigvalLimit n
    let v := perronEigvecLimit n
    have hlam : 0 < lam := perronEigvalLimit_pos n
    have hv : ∀ i : Fin m, 0 < v i := perronEigvecLimit_pos n
    have hAv : realLimitCoreMatrix m *ᵥ v = lam • v :=
      realLimitCoreMatrix_mulVec_perronEigvecLimit n
    let q : ℕ → Fin m → ℝ := fun k i ↦ powerIterVec m k i / (lam ^ k * v i)
    let P : Fin m → Fin m → ℝ := fun i j ↦ realLimitCoreMatrix m i j * v j / (lam * v i)
    have hP_pos : ∀ i j : Fin m, 0 < P i j := fun i j ↦
      div_pos (mul_pos (realLimitCoreMatrix_pos m i j) (hv j)) (mul_pos hlam (hv i))
    have hP_row : ∀ i : Fin m, ∑ j : Fin m, P i j = 1 := by
      intro i
      have hi := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      dsimp only [P]
      rw [← Finset.sum_div, hi, div_self (mul_pos hlam (hv i)).ne']
    have hq_succ : ∀ k (i : Fin m), q (k + 1) i = ∑ j : Fin m, P i j * q k j := by
      intro k i
      have hrec : powerIterVec m (k + 1) i =
          ∑ j : Fin m, realLimitCoreMatrix m i j * powerIterVec m k j := by
        rw [powerIterVec_succ, Matrix.mulVec, dotProduct]
      dsimp only [q, P]
      rw [hrec, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvj : v j ≠ 0 := (hv j).ne'
      have hvi : v i ≠ 0 := (hv i).ne'
      rw [pow_succ']
      field_simp [hlam.ne', hvj, hvi]
    have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
    have hne_pairs : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := Finset.univ_nonempty
    let c : ℝ := Finset.univ.inf' hne_pairs fun p ↦ P p.1 p.2
    have hc_pos : 0 < c := (Finset.lt_inf'_iff hne_pairs).mpr fun p _ ↦ hP_pos p.1 p.2
    have hc_le : ∀ i j : Fin m, c ≤ P i j := fun i j ↦
      Finset.inf'_le (fun p : Fin m × Fin m ↦ P p.1 p.2) (Finset.mem_univ (i, j))
    have hc_half : c ≤ 1 / 2 := by
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hsum := hP_row i0
      have h2 : P i0 i0 + P i0 i1 ≤ ∑ j : Fin m, P i0 j := by
        have hs := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i0, i1} : Finset (Fin m))) fun j _ _ ↦ (hP_pos i0 j).le
        rwa [Finset.sum_pair hne01] at hs
      linarith [hc_le i0 i0, hc_le i0 i1]
    let mseq : ℕ → ℝ := fun k ↦ Finset.univ.inf' Finset.univ_nonempty (q k)
    let Mseq : ℕ → ℝ := fun k ↦ Finset.univ.sup' Finset.univ_nonempty (q k)
    have hm_le_q : ∀ k (i : Fin m), mseq k ≤ q k i := fun k i ↦
      Finset.inf'_le (q k) (Finset.mem_univ i)
    have hq_le_M : ∀ k (i : Fin m), q k i ≤ Mseq k := fun k i ↦
      Finset.le_sup' (q k) (Finset.mem_univ i)
    have hm_le_M : ∀ k : ℕ, mseq k ≤ Mseq k := fun k ↦
      (hm_le_q k ⟨0, hm1⟩).trans (hq_le_M k ⟨0, hm1⟩)
    have hm_succ : ∀ k : ℕ, mseq k + c * (Mseq k - mseq k) ≤ mseq (k + 1) := by
      intro k
      obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (q k)
      rw [Finset.le_inf'_iff Finset.univ_nonempty]
      intro i _
      have hdiff : q (k + 1) i - mseq k = ∑ j : Fin m, P i j * (q k j - mseq k) := by
        calc
          q (k + 1) i - mseq k = ∑ j : Fin m, P i j * q k j - (∑ j : Fin m, P i j) * mseq k := by
            rw [hq_succ, hP_row i, one_mul]
          _ = ∑ j : Fin m, P i j * (q k j - mseq k) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      have hsingle := Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hP_pos i j).le (sub_nonneg.mpr (hm_le_q k j)))
        (Finset.mem_univ jmax)
      have hlow : c * (Mseq k - mseq k) ≤ P i jmax * (q k jmax - mseq k) := by
        rw [← hjmax]
        exact mul_le_mul_of_nonneg_right (hc_le i jmax) (sub_nonneg.mpr (hm_le_M k))
      linarith
    have hM_succ : ∀ k : ℕ, Mseq (k + 1) ≤ Mseq k - c * (Mseq k - mseq k) := by
      intro k
      obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (q k)
      rw [Finset.sup'_le_iff Finset.univ_nonempty]
      intro i _
      have hdiff : Mseq k - q (k + 1) i = ∑ j : Fin m, P i j * (Mseq k - q k j) := by
        calc
          Mseq k - q (k + 1) i = (∑ j : Fin m, P i j) * Mseq k - ∑ j : Fin m, P i j * q k j := by
            rw [hq_succ, hP_row i, one_mul]
          _ = ∑ j : Fin m, P i j * (Mseq k - q k j) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      have hsingle := Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hP_pos i j).le (sub_nonneg.mpr (hq_le_M k j)))
        (Finset.mem_univ jmin)
      have hlow : c * (Mseq k - mseq k) ≤ P i jmin * (Mseq k - q k jmin) := by
        rw [← hjmin]
        exact mul_le_mul_of_nonneg_right (hc_le i jmin) (sub_nonneg.mpr (hm_le_M k))
      linarith
    have hm_mono : Monotone mseq := monotone_nat_of_le_succ fun k ↦ by
      linarith [hm_succ k, mul_nonneg hc_pos.le (sub_nonneg.mpr (hm_le_M k))]
    have hM_anti : Antitone Mseq := antitone_nat_of_succ_le fun k ↦ by
      linarith [hM_succ k, mul_nonneg hc_pos.le (sub_nonneg.mpr (hm_le_M k))]
    have hosc_bound : ∀ k : ℕ, Mseq k - mseq k ≤ (1 - 2 * c) ^ k * (Mseq 0 - mseq 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          Mseq (k + 1) - mseq (k + 1) ≤ (1 - 2 * c) * (Mseq k - mseq k) := by
            linarith [hm_succ k, hM_succ k]
          _ ≤ (1 - 2 * c) * ((1 - 2 * c) ^ k * (Mseq 0 - mseq 0)) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - 2 * c) ^ (k + 1) * (Mseq 0 - mseq 0) := by rw [pow_succ']; ring
    have hm_bdd : BddAbove (Set.range mseq) :=
      ⟨Mseq 0, by rintro _ ⟨k, rfl⟩; exact (hm_le_M k).trans (hM_anti (Nat.zero_le k))⟩
    let L : ℝ := ⨆ k, mseq k
    have hm_tend : Tendsto mseq atTop (nhds L) := tendsto_atTop_ciSup hm_mono hm_bdd
    have hosc_tend : Tendsto (fun k ↦ Mseq k - mseq k) atTop (nhds 0) := by
      have hpow_tend :
          Tendsto (fun k : ℕ ↦ (1 - 2 * c) ^ k * (Mseq 0 - mseq 0)) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
          (Mseq 0 - mseq 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend
        (fun k ↦ sub_nonneg.mpr (hm_le_M k)) hosc_bound
    have hM_tend : Tendsto Mseq atTop (nhds L) := by
      simpa using (hm_tend.add hosc_tend).congr fun k ↦ by ring
    let i0 : Fin m := ⟨0, hm1⟩
    have hq_tend : Tendsto (fun k ↦ q k i0) atTop (nhds L) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hm_tend hM_tend
        (fun k ↦ hm_le_q k i0) (fun k ↦ hq_le_M k i0)
    have hL_pos : 0 < L := lt_of_lt_of_le
      ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ by
        dsimp only [q]; exact div_pos (powerIterVec_pos hm1 0 i) (by simpa using hv i))
      (le_ciSup hm_bdd 0)
    have hdiv_tend : Tendsto (fun k ↦ lam * (q (k + 1) i0 / q k i0)) atTop (nhds lam) := by
      have hq_ratio : Tendsto (fun k ↦ q (k + 1) i0 / q k i0) atTop (nhds (L / L)) :=
        (hq_tend.comp (tendsto_add_atTop_nat 1)).div hq_tend hL_pos.ne'
      rw [div_self hL_pos.ne'] at hq_ratio
      simpa using tendsto_const_nhds.mul hq_ratio
    refine hdiv_tend.congr fun k ↦ ?_
    rw [powerIterRatio_eq hn]
    dsimp only [q, m, lam, v, i0]
    have hvk : powerIterVec (n - 1) k ⟨0, hm1⟩ ≠ 0 := (powerIterVec_pos hm1 k ⟨0, hm1⟩).ne'
    have hvi0 : perronEigvecLimit n ⟨0, hm1⟩ ≠ 0 := (hv i0).ne'
    have hpow : perronEigvalLimit n ^ k ≠ 0 := pow_ne_zero k hlam.ne'
    rw [pow_succ']
    field_simp [hlam.ne', hvi0, hpow, hvk]
    rw [mul_div_cancel_left₀ _ hlam.ne']

private lemma powerIterVec_succ_apply_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    powerIterVec m (k + 1) ⟨0, hm⟩ = ∑ j : Fin m, powerIterVec m k j := by
  rw [powerIterVec_succ, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [realLimitCoreMatrix_apply]; simp

private lemma powerIterVec_succ_apply_succ {m : ℕ} (k : ℕ) (r : ℕ) (hr : r + 1 < m) :
    powerIterVec m (k + 1) ⟨r + 1, hr⟩ =
      powerIterVec m (k + 1) ⟨0, Nat.zero_lt_of_lt hr⟩ + powerIterVec m k ⟨r, by omega⟩ := by
  rw [powerIterVec_succ_apply_zero (Nat.zero_lt_of_lt hr), powerIterVec_succ, Matrix.mulVec,
    dotProduct]
  have hsplit : ∀ j : Fin m,
      realLimitCoreMatrix m ⟨r + 1, hr⟩ j * powerIterVec m k j =
        powerIterVec m k j + if (j : ℕ) = r then powerIterVec m k j else 0 := by
    intro j
    rw [realLimitCoreMatrix_apply]
    simp only [show ((r + 1 : ℕ) = (j : ℕ) + 1) ↔ ((j : ℕ) = r) by omega]
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨r, by omega⟩
    (fun j _ hj ↦ ite_eq_right fun h ↦ by
      have hne : (j : ℕ) ≠ r := Fin.val_ne_of_ne hj
      omega)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma powerIterVec_formula_of_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ m) (i : Fin m) :
    powerIterVec m k i =
      (if (i : ℕ) < k then 0 else 1) +
        ∑ t ∈ Finset.range (min ((i : ℕ) + 1) k), powerIterVec m (k - t) ⟨0, hm⟩ := by
  induction k generalizing i with
  | zero => simp [allOnes_apply]
  | succ k ih =>
    by_cases hi : (i : ℕ) = 0
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext hi
      subst hi0; simp
    · obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hr_lt : r + 1 < m := by omega
      rw [show i = ⟨r + 1, hr_lt⟩ from Fin.ext hr_eq, powerIterVec_succ_apply_succ k r hr_lt,
        ih (by omega) ⟨r, by omega⟩]
      have hmin : min (r + 1 + 1) (k + 1) = min (r + 1) k + 1 := by omega
      have hlt : (r + 1 < k + 1) ↔ (r < k) := by omega
      simp only [hmin, hlt, Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_add_right]
      ring

private lemma sum_ite_le_fin {m : ℕ} (t : ℕ) (ht : t ≤ m) (c : ℝ) :
    (∑ i : Fin m, if t ≤ (i : ℕ) then c else 0) = ((m : ℝ) - (t : ℝ)) * c := by
  let s := Finset.univ.filter fun i : Fin m ↦ t ≤ (i : ℕ)
  have hcard : s.card = m - t := by
    let e : Fin (m - t) ≃ s :=
      { toFun := fun u ↦ ⟨⟨t + u, by omega⟩, by simp [s]⟩
        invFun := fun i ↦ ⟨(i.1 : ℕ) - t, by have hi := (Finset.mem_filter.mp i.2).2; omega⟩
        left_inv := fun u ↦ Fin.ext (by dsimp; omega)
        right_inv := fun i ↦ Subtype.ext (Fin.ext (by
          dsimp; have hi := (Finset.mem_filter.mp i.2).2; omega)) }
    rw [← Fintype.card_coe s, ← Fintype.card_congr e, Fintype.card_fin]
  have hsum : (∑ i : Fin m, if t ≤ (i : ℕ) then c else 0) = ∑ _i ∈ s, c := by
    rw [Finset.sum_filter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub ht]

private lemma powerIterVec_recurrence_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ m) :
    powerIterVec m (k + 1) ⟨0, hm⟩ =
      ((m : ℝ) - (k : ℝ)) +
        ∑ t ∈ Finset.range k, ((m : ℝ) - (t : ℝ)) * powerIterVec m (k - t) ⟨0, hm⟩ := by
  rw [powerIterVec_succ_apply_zero hm]
  have hterm : ∀ i : Fin m,
      powerIterVec m k i =
        (if k ≤ (i : ℕ) then (1 : ℝ) else 0) +
          ∑ t ∈ Finset.range k, if t ≤ (i : ℕ) then powerIterVec m (k - t) ⟨0, hm⟩ else 0 := by
    intro i
    rw [powerIterVec_formula_of_le hm k hk i,
      show (if (i : ℕ) < k then (0 : ℝ) else 1) = if k ≤ (i : ℕ) then (1 : ℝ) else 0 by
        split_ifs <;> first | rfl | omega]
    congr 1
    by_cases hik : (i : ℕ) + 1 ≤ k
    · rw [Nat.min_eq_left hik, ← Finset.sum_filter]
      congr 1
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · rw [Nat.min_eq_right (by omega)]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      simp [show t ≤ (i : ℕ) by omega]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have h1 := sum_ite_le_fin (m := m) k hk 1
  simp only [mul_one] at h1
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  exact sum_ite_le_fin (m := m) t (by omega) (powerIterVec m (k - t) ⟨0, hm⟩)

/-- Table 1 (`k = 1`): `(v_1)_0 = n - 1` for `n ≥ 2`. -/
theorem powerIterVec_one_zero {n : ℕ} (hn : 2 ≤ n) :
    powerIterVec (n - 1) 1 ⟨0, by omega⟩ = (n : ℝ) - 1 := by
  rw [powerIterVec_recurrence_zero (by omega) 0 (by omega)]
  simp [Nat.cast_sub (by omega : 1 ≤ n)]

/-- Table 1 (`k = 2`): `(v_2)_0 = n^2 - n - 1` for `n ≥ 2`. -/
theorem powerIterVec_two_zero {n : ℕ} (hn : 2 ≤ n) :
    powerIterVec (n - 1) 2 ⟨0, by omega⟩ = (n : ℝ) ^ 2 - (n : ℝ) - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · change powerIterVec 1 2 0 = (2 : ℝ) ^ 2 - 2 - 1
    have hv1 : powerIterVec 1 1 0 = 1 := by
      have h := powerIterVec_one_zero (n := 2) le_rfl
      change powerIterVec 1 1 0 = (2 : ℝ) - 1 at h
      linarith
    rw [powerIterVec_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_one, realLimitCoreMatrix_apply,
      hv1]
    norm_num
  · rw [powerIterVec_recurrence_zero (by omega) 1 (by omega), Finset.sum_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero,
      powerIterVec_one_zero (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring

/-- Table 1 (`k = 3`): `(v_3)_0 = n^3 - n^2 - 2n` for `n ≥ 3`. -/
theorem powerIterVec_three_zero {n : ℕ} (hn : 3 ≤ n) :
    powerIterVec (n - 1) 3 ⟨0, by omega⟩ = (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 2 * (n : ℝ) := by
  rw [powerIterVec_recurrence_zero (by omega) 2 (by omega), Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, Nat.cast_one, Nat.reduceSub,
    powerIterVec_two_zero (by omega : 2 ≤ n), powerIterVec_one_zero (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_ofNat]
  ring

/-- Table 1 (`k = 4`): `(v_4)_0 = n^4 - n^3 - 3n^2 + 1` for `n ≥ 4`. -/
theorem powerIterVec_four_zero {n : ℕ} (hn : 4 ≤ n) :
    powerIterVec (n - 1) 4 ⟨0, by omega⟩ =
      (n : ℝ) ^ 4 - (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 1 := by
  rw [powerIterVec_recurrence_zero (by omega) 3 (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, Nat.cast_one, Nat.reduceSub, Nat.cast_ofNat,
    powerIterVec_three_zero (by omega : 3 ≤ n), powerIterVec_two_zero (by omega : 2 ≤ n),
    powerIterVec_one_zero (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
  ring

/-- Table 1 (`k = 5`): `(v_5)_0 = n^5 - n^4 - 4n^3 + 3n + 1` for `n ≥ 5`. -/
theorem powerIterVec_five_zero {n : ℕ} (hn : 5 ≤ n) :
    powerIterVec (n - 1) 5 ⟨0, by omega⟩ =
      (n : ℝ) ^ 5 - (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) + 1 := by
  rw [powerIterVec_recurrence_zero (by omega) 4 (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, Nat.cast_one, Nat.reduceSub, Nat.cast_ofNat,
    powerIterVec_four_zero (by omega : 4 ≤ n), powerIterVec_three_zero (by omega : 3 ≤ n),
    powerIterVec_two_zero (by omega : 2 ≤ n), powerIterVec_one_zero (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n)]
  ring

/-- Table 1 (`k = 6`): `(v_6)_0 = n^6 - n^5 - 5n^4 + 6n^2 + 3n` for `n ≥ 6`. -/
theorem powerIterVec_six_zero {n : ℕ} (hn : 6 ≤ n) :
    powerIterVec (n - 1) 6 ⟨0, by omega⟩ =
      (n : ℝ) ^ 6 - (n : ℝ) ^ 5 - 5 * (n : ℝ) ^ 4 + 6 * (n : ℝ) ^ 2 + 3 * (n : ℝ) := by
  rw [powerIterVec_recurrence_zero (by omega) 5 (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, Nat.cast_one, Nat.reduceSub, Nat.cast_ofNat,
    powerIterVec_five_zero (by omega : 5 ≤ n), powerIterVec_four_zero (by omega : 4 ≤ n),
    powerIterVec_three_zero (by omega : 3 ≤ n), powerIterVec_two_zero (by omega : 2 ≤ n),
    powerIterVec_one_zero (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
  ring

/-- Table 1 (`r_1`): `r_1 = n - 1 / (n - 1)` for `n ≥ 2`. -/
theorem powerIterRatio_one {n : ℕ} (hn : 2 ≤ n) :
    powerIterRatio n 1 = (n : ℝ) - 1 / ((n : ℝ) - 1) := by
  rw [powerIterRatio_eq hn, powerIterVec_two_zero hn, powerIterVec_one_zero hn]
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hne]
  ring

/-- Table 1 (`r_2`): `r_2 = n - n / (n^2 - n - 1)` for `n ≥ 3`. -/
theorem powerIterRatio_two {n : ℕ} (hn : 3 ≤ n) :
    powerIterRatio n 2 = (n : ℝ) - (n : ℝ) / ((n : ℝ) ^ 2 - (n : ℝ) - 1) := by
  rw [powerIterRatio_eq (by omega : 2 ≤ n), powerIterVec_three_zero hn,
    powerIterVec_two_zero (by omega : 2 ≤ n)]
  have hne : (n : ℝ) ^ 2 - (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hne]
  ring

/-- Table 1 (`r_3`): `r_3 = n - (n - 1) / (n * (n - 2))` for `n ≥ 4`. -/
theorem powerIterRatio_three {n : ℕ} (hn : 4 ≤ n) :
    powerIterRatio n 3 = (n : ℝ) - ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) := by
  rw [powerIterRatio_eq (by omega : 2 ≤ n), powerIterVec_four_zero hn,
    powerIterVec_three_zero (by omega : 3 ≤ n)]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) - 2 := by nlinarith
  have hden1 : (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 2 * (n : ℝ) ≠ 0 := by
    have : (n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 2 * (n : ℝ) = (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) - 2) := by
      ring
    nlinarith
  have hden2 : (n : ℝ) * ((n : ℝ) - 2) ≠ 0 := by nlinarith
  rw [eq_sub_iff_add_eq, div_add_div _ _ hden1 hden2, div_eq_iff (mul_ne_zero hden1 hden2)]
  ring

/-- Repaired Table 1 (`r_4`): `r_4 = n - (n^3 - 2n - 1) / (n^4 - n^3 - 3n^2 + 1)` for `n ≥ 5`. -/
theorem powerIterRatio_four {n : ℕ} (hn : 5 ≤ n) :
    powerIterRatio n 4 =
      (n : ℝ) - ((n : ℝ) ^ 3 - 2 * (n : ℝ) - 1) /
        ((n : ℝ) ^ 4 - (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 1) := by
  rw [powerIterRatio_eq (by omega : 2 ≤ n), powerIterVec_five_zero hn,
    powerIterVec_four_zero (by omega : 4 ≤ n)]
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) - 3 := by nlinarith
  have hden : (n : ℝ) ^ 4 - (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 1 ≠ 0 := by
    have h2 : (n : ℝ) ^ 4 - (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 1 =
        (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) - 3) + 1 := by ring
    have h3 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) - 3) + 1 := by nlinarith
    linarith
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hden]
  ring

/-- Repaired Table 1 (`r_5`):
`r_5 = (n^6 - n^5 - 5n^4 + 6n^2 + 3n) / (n^5 - n^4 - 4n^3 + 3n + 1)` for `n ≥ 6`. -/
theorem powerIterRatio_five {n : ℕ} (hn : 6 ≤ n) :
    powerIterRatio n 5 =
      ((n : ℝ) ^ 6 - (n : ℝ) ^ 5 - 5 * (n : ℝ) ^ 4 + 6 * (n : ℝ) ^ 2 + 3 * (n : ℝ)) /
        ((n : ℝ) ^ 5 - (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) + 1) := by
  rw [powerIterRatio_eq (by omega : 2 ≤ n), powerIterVec_six_zero hn,
    powerIterVec_five_zero (by omega : 5 ≤ n)]

/-- Reduced form of the repaired `r_5` for `n ≥ 6`:
`r_5 = n - (n^3 - n^2 - 2n) / (n^4 - 2n^3 - 2n^2 + 2n + 1)`. -/
theorem powerIterRatio_five_reduced {n : ℕ} (hn : 6 ≤ n) :
    powerIterRatio n 5 =
      (n : ℝ) - ((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 2 * (n : ℝ)) /
        ((n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) := by
  rw [powerIterRatio_five hn]
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) - 4 := by nlinarith
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) - 4) := by nlinarith
  have hden1 : (n : ℝ) ^ 5 - (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) + 1 ≠ 0 := by
    have hf : (n : ℝ) ^ 5 - (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) + 1 =
        (n : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) - 4)) + 3 * (n : ℝ) + 1 := by ring
    have hp : (0 : ℝ) < (n : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) - 4)) +
        3 * (n : ℝ) + 1 := by nlinarith
    linarith
  have hc : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 2) - 2 := by nlinarith
  have hden2 : (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 ≠ 0 := by
    have hf : (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 =
        (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 2) - 2) + 2 * (n : ℝ) + 1 := by ring
    have hp : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 2) - 2) + 2 * (n : ℝ) + 1 := by
      nlinarith
    linarith
  rw [eq_sub_iff_add_eq, div_add_div _ _ hden1 hden2, div_eq_iff (mul_ne_zero hden1 hden2)]
  ring

/-- Concrete value `powerIterRatio 5 4 = 336 / 71`. -/
theorem powerIterRatio_four_five_eq : powerIterRatio 5 4 = 336 / 71 := by
  rw [powerIterRatio_four (n := 5) le_rfl]; norm_num

/-- Concrete refutation of Table 1 row `k = 4` at `n = 5`: true value is `336 / 71` whereas the
reported formula gives `997 / 213`. -/
theorem powerIterRatio_four_five_ne_source :
    powerIterRatio 5 4 ≠
      (5 : ℝ) - ((5 : ℝ) ^ 3 + 2 * (5 : ℝ) + 1) /
        ((5 : ℝ) ^ 4 - (5 : ℝ) ^ 3 - 3 * (5 : ℝ) ^ 2 + 1) := by
  rw [powerIterRatio_four_five_eq]; norm_num

/-- General refutation of Table 1 row `k = 4` for all `n ≥ 5`. -/
theorem powerIterRatio_four_ne_source {n : ℕ} (hn : 5 ≤ n) :
    powerIterRatio n 4 ≠
      (n : ℝ) - ((n : ℝ) ^ 3 + 2 * (n : ℝ) + 1) /
        ((n : ℝ) ^ 4 - (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 1) := by
  rw [powerIterRatio_four hn]
  intro heq
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) - 3 := by nlinarith
  have hden : (n : ℝ) ^ 4 - (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 1 ≠ 0 := by
    have h2 : (n : ℝ) ^ 4 - (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 1 =
        (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) - 3) + 1 := by ring
    have h3 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) - 3) + 1 := by nlinarith
    linarith
  have hnum : (n : ℝ) ^ 3 - 2 * (n : ℝ) - 1 = (n : ℝ) ^ 3 + 2 * (n : ℝ) + 1 :=
    (div_left_inj₀ hden).mp (by linarith)
  linarith

/-- Concrete value `powerIterRatio 6 5 = 666 / 115`. -/
theorem powerIterRatio_five_six_eq : powerIterRatio 6 5 = 666 / 115 := by
  rw [powerIterRatio_five (n := 6) le_rfl]; norm_num

/-- Concrete refutation of Table 1 row `k = 5` at `n = 6`: true value is `666 / 115` whereas the
reported formula gives `6498 / 1127`. -/
theorem powerIterRatio_five_six_ne_source :
    powerIterRatio 6 5 ≠
      (6 : ℝ) - ((6 : ℝ) ^ 3 + (6 : ℝ) ^ 2 + 2 * (6 : ℝ)) /
        ((6 : ℝ) ^ 4 - 4 * (6 : ℝ) ^ 2 - 4 * (6 : ℝ) - 1) := by
  rw [powerIterRatio_five_six_eq]; norm_num

/-- General refutation of Table 1 row `k = 5` for all `n ≥ 6`. -/
theorem powerIterRatio_five_ne_source {n : ℕ} (hn : 6 ≤ n) :
    powerIterRatio n 5 ≠
      (n : ℝ) - ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 + 2 * (n : ℝ)) /
        ((n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 1) := by
  rw [powerIterRatio_five_reduced hn]
  intro heq
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 2) - 2 := by nlinarith
  have hden1 : 0 < (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by
    have hf : (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 =
        (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 2) - 2) + 2 * (n : ℝ) + 1 := by ring
    have hp : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 2) - 2) + 2 * (n : ℝ) + 1 := by
      nlinarith
    linarith
  have h2 : (0 : ℝ) < (n : ℝ) ^ 2 - 4 := by nlinarith
  have hden2 : 0 < (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 1 := by
    have hf : (n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 1 =
        (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 4) - 4 * (n : ℝ) - 1 := by ring
    have hq : (0 : ℝ) < (n : ℝ) ^ 2 * 32 - 4 * (n : ℝ) - 1 := by nlinarith
    have h32 : (32 : ℝ) ≤ (n : ℝ) ^ 2 - 4 := by nlinarith
    have hr : (n : ℝ) ^ 2 * 32 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 4) :=
      mul_le_mul_of_nonneg_left h32 (sq_nonneg _)
    linarith
  have hsub : ((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 2 * (n : ℝ)) /
        ((n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) =
      ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 + 2 * (n : ℝ)) /
        ((n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 1) := by linarith
  rw [div_eq_div_iff hden1.ne' hden2.ne'] at hsub
  have hpoly :
      ((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 2 * (n : ℝ)) *
          ((n : ℝ) ^ 4 - 4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 1) -
        ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 + 2 * (n : ℝ)) *
          ((n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) =
        -4 * (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) - 3) - 1) := by ring
  have ha : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) - 3 := by nlinarith
  have hb : (0 : ℝ) < (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) - 3) - 1 := by nlinarith
  have hc : (0 : ℝ) < 4 * (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) - 3) - 1) := by
    nlinarith
  linarith

end PowerMethod

end Papers.arxiv_2311_12568
