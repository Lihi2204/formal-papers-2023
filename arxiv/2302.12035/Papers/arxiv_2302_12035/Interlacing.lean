module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Inverse Eigenvalue Problem for Bordered Diagonal (Arrowhead) Matrices

This module formalizes the real symmetric arrowhead matrix inverse eigenvalue theorem:
given strictly interlacing real sequences `x : Fin (n + 1) → ℝ` and `l : Fin n → ℝ`, there
exist a real scalar `b` and a real vector `y : Fin n → ℝ` such that the real symmetric
bordered diagonal matrix `arrowheadMatrix l y b` has characteristic polynomial
`∏ k : Fin (n + 1), (X - C (x k))` and real eigenvalue set precisely `{x 0, ..., x n}`.

## Main declarations

- `OrthogonalPolynomial.arrowheadMatrix`: real `(n + 1) × (n + 1)` bordered diagonal
  ("arrowhead") matrix with top-left `Matrix.diagonal l`, border vector `y`, and
  bottom-right entry `b`.
- `OrthogonalPolynomial.isSymm_arrowheadMatrix`,
  `OrthogonalPolynomial.isHermitian_arrowheadMatrix`,
  `OrthogonalPolynomial.trace_arrowheadMatrix`: symmetry, Hermiticity, and trace formula
  for `arrowheadMatrix l y b`.
- `OrthogonalPolynomial.charpoly_arrowheadMatrix`: exact characteristic polynomial identity
  for an arrowhead matrix via the Schur complement over `RatFunc ℝ`.
- `OrthogonalPolynomial.exists_arrowheadMatrix_eigenvalues_eq`: existence of `b` and `y`
  realizing any strictly interlacing spectrum `x` as the characteristic polynomial roots,
  eigenvector eigenvalues, and `Matrix.IsHermitian.eigenvalues` range of
  `arrowheadMatrix l y b`.
- `OrthogonalPolynomial.exists_arrowheadMatrix_fin_three`: concrete `n = 2` witness on
  `x = ![0, 2, 4]` and `l = ![1, 3]`.

## Source correspondence

- Introduction, inverse eigenvalue theorem for bordered diagonal matrices
  (`main.tex`, lines 100–110; citing Horn and Johnson,
  p. 185): `OrthogonalPolynomial.arrowheadMatrix`,
  `OrthogonalPolynomial.isSymm_arrowheadMatrix`,
  `OrthogonalPolynomial.isHermitian_arrowheadMatrix`,
  `OrthogonalPolynomial.trace_arrowheadMatrix`,
  `OrthogonalPolynomial.charpoly_arrowheadMatrix`,
  `OrthogonalPolynomial.exists_arrowheadMatrix_eigenvalues_eq`,
  `OrthogonalPolynomial.exists_arrowheadMatrix_fin_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12035

open Matrix Polynomial
open scoped BigOperators Matrix

namespace OrthogonalPolynomial

/-! ### Arrowhead matrices -/

/-- The `(n + 1) × (n + 1)` real bordered diagonal ("arrowhead") matrix with top-left
diagonal entries `l : Fin n → ℝ`, top-right column and bottom-left row `y : Fin n → ℝ`,
and bottom-right entry `b : ℝ`. -/
def arrowheadMatrix {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases b (fun j' ↦ y j') j)
      (fun i' ↦ Fin.lastCases (y i') (fun j' ↦ Matrix.diagonal l i' j') j)
      i

/-- Definitional expansion of `arrowheadMatrix`. -/
theorem arrowheadMatrix_def {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) :
    arrowheadMatrix l y b =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases b (fun j' ↦ y j') j)
          (fun i' ↦ Fin.lastCases (y i') (fun j' ↦ Matrix.diagonal l i' j') j)
          i :=
  rfl

@[simp, grind =]
theorem arrowheadMatrix_castSucc_castSucc {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) (i j : Fin n) :
    arrowheadMatrix l y b i.castSucc j.castSucc = Matrix.diagonal l i j := by
  simp [arrowheadMatrix_def]

@[simp, grind =]
theorem arrowheadMatrix_castSucc_last {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    arrowheadMatrix l y b i.castSucc (Fin.last n) = y i := by
  simp [arrowheadMatrix_def]

@[simp, grind =]
theorem arrowheadMatrix_last_castSucc {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) (j : Fin n) :
    arrowheadMatrix l y b (Fin.last n) j.castSucc = y j := by
  simp [arrowheadMatrix_def]

@[simp, grind =]
theorem arrowheadMatrix_last_last {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) :
    arrowheadMatrix l y b (Fin.last n) (Fin.last n) = b := by
  simp [arrowheadMatrix_def]

/-- Every real arrowhead matrix is symmetric. -/
theorem isSymm_arrowheadMatrix {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) :
    (arrowheadMatrix l y b).IsSymm := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · by_cases h : i' = j'
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- Every real arrowhead matrix is Hermitian. -/
theorem isHermitian_arrowheadMatrix {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) :
    (arrowheadMatrix l y b).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_arrowheadMatrix l y b)

/-- The trace of `arrowheadMatrix l y b` equals `b + ∑ i, l i`. -/
theorem trace_arrowheadMatrix {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) :
    (arrowheadMatrix l y b).trace = b + ∑ i : Fin n, l i := by
  rw [Matrix.trace, Fin.sum_univ_castSucc]
  simp only [Matrix.diag_apply, arrowheadMatrix_castSucc_castSucc, Matrix.diagonal_apply_eq,
    arrowheadMatrix_last_last, add_comm]

/-! ### Characteristic polynomial of an arrowhead matrix -/

private def finSuccEquivSumPUnit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} :=
  finSuccEquivLast.trans (Equiv.optionEquivSumPUnit (Fin n))

private lemma finSuccEquivSumPUnit_symm_inl {n : ℕ} (i : Fin n) :
    (finSuccEquivSumPUnit n).symm (Sum.inl i) = i.castSucc := by
  simp [finSuccEquivSumPUnit]

private lemma finSuccEquivSumPUnit_symm_inr {n : ℕ} (u : PUnit.{1}) :
    (finSuccEquivSumPUnit n).symm (Sum.inr u) = Fin.last n := by
  cases u
  simp [finSuccEquivSumPUnit]

private lemma arrowheadMatrix_reindex {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) :
    Matrix.reindex (finSuccEquivSumPUnit n) (finSuccEquivSumPUnit n) (arrowheadMatrix l y b) =
      Matrix.fromBlocks (Matrix.diagonal l)
        (Matrix.of fun i (_ : PUnit.{1}) ↦ y i)
        (Matrix.of fun (_ : PUnit.{1}) j ↦ y j)
        (Matrix.of fun (_ _ : PUnit.{1}) ↦ b) := by
  ext i j
  cases i with
  | inl i' =>
    cases j with
    | inl j' =>
      simp [Matrix.reindex_apply, finSuccEquivSumPUnit_symm_inl]
    | inr u =>
      simp [Matrix.reindex_apply, finSuccEquivSumPUnit_symm_inl, finSuccEquivSumPUnit_symm_inr]
  | inr u =>
    cases j with
    | inl j' =>
      simp [Matrix.reindex_apply, finSuccEquivSumPUnit_symm_inl, finSuccEquivSumPUnit_symm_inr]
    | inr v =>
      simp [Matrix.reindex_apply, finSuccEquivSumPUnit_symm_inr]

/-- Characteristic polynomial of the arrowhead matrix `arrowheadMatrix l y b`. -/
theorem charpoly_arrowheadMatrix {n : ℕ} (l y : Fin n → ℝ) (b : ℝ) :
    (arrowheadMatrix l y b).charpoly =
      (X - C b) * (∏ i : Fin n, (X - C (l i))) -
        ∑ i : Fin n, C (y i ^ 2) * ∏ j ∈ Finset.univ.erase i, (X - C (l j)) := by
  let e := finSuccEquivSumPUnit n
  let φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  apply RatFunc.algebraMap_injective ℝ
  change φ (arrowheadMatrix l y b).charpoly = φ _
  rw [← Matrix.charpoly_reindex e (arrowheadMatrix l y b), arrowheadMatrix_reindex]
  rw [Matrix.charpoly, RingHom.map_det]
  change ((Matrix.charmatrix _).map φ).det = _
  have hcm :
      (Matrix.charmatrix
        (Matrix.fromBlocks (Matrix.diagonal l)
          (Matrix.of fun i (_ : PUnit.{1}) ↦ y i)
          (Matrix.of fun (_ : PUnit.{1}) j ↦ y j)
          (Matrix.of fun (_ _ : PUnit.{1}) ↦ b))).map φ =
      Matrix.fromBlocks
        (Matrix.diagonal fun i : Fin n ↦ φ (X - C (l i)))
        (Matrix.of fun i (_ : PUnit.{1}) ↦ -φ (C (y i)))
        (Matrix.of fun (_ : PUnit.{1}) j ↦ -φ (C (y j)))
        (Matrix.of fun (_ _ : PUnit.{1}) ↦ φ (X - C b)) := by
    ext i j
    cases i with
    | inl i' =>
      cases j with
      | inl j' =>
        by_cases h : i' = j'
        · subst h
          simp [Matrix.charmatrix]
        · simp [Matrix.charmatrix, h]
      | inr u =>
        simp [Matrix.charmatrix]
    | inr u =>
      cases j with
      | inl j' =>
        simp [Matrix.charmatrix]
      | inr v =>
        cases u; cases v
        simp [Matrix.charmatrix]
  rw [hcm]
  let d : Fin n → RatFunc ℝ := fun i ↦ φ (X - C (l i))
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i h0 ↦
    Polynomial.X_sub_C_ne_zero (l i)
      (RatFunc.algebraMap_injective ℝ (h0.trans (map_zero φ).symm))
  let : Invertible d :=
    { invOf := fun i ↦ (d i)⁻¹
      invOf_mul_self := funext fun i ↦ inv_mul_cancel₀ (hd_ne i)
      mul_invOf_self := funext fun i ↦ mul_inv_cancel₀ (hd_ne i) }
  let : Invertible (Matrix.diagonal d) := Matrix.diagonalInvertible d
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_diagonal, Matrix.invOf_diagonal_eq, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum :
      ∑ j : Fin n, (-φ (C (y j)) * (⅟d) j) * (-φ (C (y j))) =
        ∑ i : Fin n, φ (C (y i ^ 2)) * (d i)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv : (⅟d) i = (d i)⁻¹ := rfl
    rw [hinv, show φ (C (y i ^ 2)) = φ (C (y i)) * φ (C (y i)) by rw [sq, map_mul, map_mul]]
    ring
  change (∏ i, d i) * (φ (X - C b) - ∑ j, (-φ (C (y j)) * (⅟d) j) * (-φ (C (y j)))) = _
  rw [hsum, mul_sub, Finset.mul_sum]
  conv_rhs => rw [map_sub, map_mul, map_prod, map_sum]
  congr 1
  · exact mul_comm _ _
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_prod]
    have hprod : (∏ j : Fin n, d j) = d i * ∏ j ∈ Finset.univ.erase i, d j :=
      (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
    calc
      (∏ j : Fin n, d j) * (φ (C (y i ^ 2)) * (d i)⁻¹)
          = (d i * ∏ j ∈ Finset.univ.erase i, d j) * (φ (C (y i ^ 2)) * (d i)⁻¹) := by
            rw [hprod]
      _ = φ (C (y i ^ 2)) * (∏ j ∈ Finset.univ.erase i, d j) * (d i * (d i)⁻¹) := by ring
      _ = φ (C (y i ^ 2)) * ∏ j ∈ Finset.univ.erase i, d j := by
            rw [mul_inv_cancel₀ (hd_ne i), mul_one]

/-! ### Strict interlacing sign counting and existence -/

private lemma strictMono_of_interlacing {n : ℕ} {x : Fin (n + 1) → ℝ} {l : Fin n → ℝ}
    (h : ∀ i : Fin n, x i.castSucc < l i ∧ l i < x i.succ) :
    StrictMono x ∧ StrictMono l := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ (h i).1.trans (h i).2, ?_⟩
  cases n with
  | zero => exact fun a ↦ Fin.elim0 a
  | succ m =>
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    have h1 := (h i.castSucc).2
    have h2 := (h i.succ).1
    have hcast : i.castSucc.succ = i.succ.castSucc := rfl
    exact h1.trans (hcast ▸ h2)

private lemma x_lt_l_of_le {n : ℕ} {x : Fin (n + 1) → ℝ} {l : Fin n → ℝ}
    (h : ∀ i : Fin n, x i.castSucc < l i ∧ l i < x i.succ) {i : Fin n} {k : Fin (n + 1)}
    (hk : k ≤ i.castSucc) : x k < l i :=
  ((strictMono_of_interlacing h).1.monotone hk).trans_lt (h i).1

private lemma l_lt_x_of_gt {n : ℕ} {x : Fin (n + 1) → ℝ} {l : Fin n → ℝ}
    (h : ∀ i : Fin n, x i.castSucc < l i ∧ l i < x i.succ) {i : Fin n} {k : Fin (n + 1)}
    (hk : i.castSucc < k) : l i < x k := by
  have hk' : i.succ ≤ k := by
    rw [Fin.le_def, Fin.val_succ]
    exact Nat.succ_le_of_lt hk
  exact (h i).2.trans_le ((strictMono_of_interlacing h).1.monotone hk')

private lemma card_filter_fin_gt {m : ℕ} (a : Fin m) :
    (Finset.univ.filter fun k : Fin m ↦ a < k).card = m - 1 - a.val := by
  have hbij :
      (Finset.univ.filter fun k : Fin m ↦ a < k).card =
        (Finset.Ioo (a.val : ℕ) m).card := by
    refine Finset.card_bij (fun (k : Fin m) _ ↦ (k : ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ioo.mpr ⟨hk, k.isLt⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.ext heq
    · intro r hr
      rcases Finset.mem_Ioo.mp hr with ⟨h1, h2⟩
      exact ⟨⟨r, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [hbij, Nat.card_Ioo]
  omega

private lemma prod_sub_sign_factor {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ι → Prop)
    [DecidablePred p] (hpos : ∀ a ∈ s, p a → 0 < f a) (hneg : ∀ a ∈ s, ¬p a → f a < 0) :
    0 < (-1 : ℝ) ^ (s.filter fun a ↦ ¬p a).card * ∏ a ∈ s, f a := by
  rw [← Finset.prod_filter_mul_prod_filter_not s p f]
  have h1 : 0 < ∏ a ∈ s.filter p, f a :=
    Finset.prod_pos fun a ha ↦ hpos a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have h2 :
      0 < (-1 : ℝ) ^ (s.filter fun a ↦ ¬p a).card * ∏ a ∈ s.filter (fun a ↦ ¬p a), f a := by
    have heq :
        (-1 : ℝ) ^ (s.filter fun a ↦ ¬p a).card * ∏ a ∈ s.filter (fun a ↦ ¬p a), f a =
          ∏ a ∈ s.filter (fun a ↦ ¬p a), (-f a) := by
      rw [Finset.prod_neg]
    rw [heq]
    exact Finset.prod_pos fun a ha ↦
      neg_pos.mpr (hneg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
  calc
    0 < (∏ a ∈ s.filter p, f a) *
        ((-1 : ℝ) ^ (s.filter fun a ↦ ¬p a).card * ∏ a ∈ s.filter (fun a ↦ ¬p a), f a) :=
      mul_pos h1 h2
    _ = (-1 : ℝ) ^ (s.filter fun a ↦ ¬p a).card *
        ((∏ a ∈ s.filter p, f a) * ∏ a ∈ s.filter (fun a ↦ ¬p a), f a) := by ring

private lemma arrowheadWeight_pos {n : ℕ} {x : Fin (n + 1) → ℝ} {l : Fin n → ℝ}
    (h : ∀ i : Fin n, x i.castSucc < l i ∧ l i < x i.succ) (i : Fin n) :
    0 < -(∏ k : Fin (n + 1), (l i - x k)) /
        (∏ j ∈ Finset.univ.erase i, (l i - l j)) := by
  have hl_strict := (strictMono_of_interlacing h).2
  have hnum :=
    prod_sub_sign_factor (Finset.univ : Finset (Fin (n + 1))) (fun k ↦ l i - x k)
      (fun k ↦ k ≤ i.castSucc)
      (fun k _ hk ↦ sub_pos.mpr (x_lt_l_of_le h hk))
      (fun k _ hk ↦ sub_neg.mpr (l_lt_x_of_gt h (not_le.mp hk)))
  have hden :=
    prod_sub_sign_factor (Finset.univ.erase i) (fun j ↦ l i - l j)
      (fun j ↦ j < i)
      (fun j _ hj ↦ sub_pos.mpr (hl_strict hj))
      (fun j hj hnot ↦ by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hgt : i < j := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
        exact sub_neg.mpr (hl_strict hgt))
  have hcard_num :
      (Finset.univ.filter fun k : Fin (n + 1) ↦ ¬k ≤ i.castSucc).card = n - i.val := by
    have hfilt :
        (Finset.univ.filter fun k : Fin (n + 1) ↦ ¬k ≤ i.castSucc) =
          Finset.univ.filter fun k : Fin (n + 1) ↦ i.castSucc < k := by
      ext k
      simp [not_le]
    rw [hfilt, card_filter_fin_gt]
    simp
  have hcard_den :
      ((Finset.univ.erase i).filter fun j : Fin n ↦ ¬j < i).card = n - 1 - i.val := by
    have hfilt :
        ((Finset.univ.erase i).filter fun j : Fin n ↦ ¬j < i) =
          Finset.univ.filter fun j : Fin n ↦ i < j := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne.symm, fun hlt ↦ ⟨hlt.ne', hlt.le⟩⟩
    rw [hfilt, card_filter_fin_gt]
  rw [hcard_num] at hnum
  rw [hcard_den] at hden
  have hpow : (-1 : ℝ) ^ (n - i.val) = -((-1 : ℝ) ^ (n - 1 - i.val)) := by
    have hsucc : n - i.val = (n - 1 - i.val) + 1 := by omega
    rw [hsucc, pow_succ]
    ring
  have hquot := div_pos hnum hden
  have hsign_ne : (-1 : ℝ) ^ (n - 1 - i.val) ≠ 0 := by positivity
  rw [hpow] at hquot
  have heq :
      -((-1 : ℝ) ^ (n - 1 - i.val)) * (∏ k : Fin (n + 1), (l i - x k)) /
          ((-1 : ℝ) ^ (n - 1 - i.val) * ∏ j ∈ Finset.univ.erase i, (l i - l j)) =
        -(∏ k : Fin (n + 1), (l i - x k)) / ∏ j ∈ Finset.univ.erase i, (l i - l j) := by
    have : -((-1 : ℝ) ^ (n - 1 - i.val)) * (∏ k : Fin (n + 1), (l i - x k)) =
        (-1 : ℝ) ^ (n - 1 - i.val) * -(∏ k : Fin (n + 1), (l i - x k)) := by ring
    rw [this, mul_div_mul_left _ _ hsign_ne]
  rwa [heq] at hquot

private lemma prod_erase_l_ne_zero {n : ℕ} {x : Fin (n + 1) → ℝ} {l : Fin n → ℝ}
    (h : ∀ i : Fin n, x i.castSucc < l i ∧ l i < x i.succ) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (l i - l j)) ≠ 0 := by
  have hl_inj := (strictMono_of_interlacing h).2.injective
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 (hl_inj heq.symm)

private lemma natDegree_sub_lt_of_monic_eq_nextCoeff {p q : ℝ[X]} {m : ℕ} (hm : 0 < m)
    (hp_monic : p.Monic) (hq_monic : q.Monic)
    (hp_deg : p.natDegree = m) (hq_deg : q.natDegree = m)
    (hnext : p.nextCoeff = q.nextCoeff) :
    (p - q).natDegree < m - 1 ∨ p - q = 0 := by
  by_cases h0 : p - q = 0
  · exact Or.inr h0
  · left
    have hcoeff : ∀ k : ℕ, m - 1 ≤ k → (p - q).coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_sub]
      by_cases hkm : k = m - 1
      · subst hkm
        have hp_next : p.coeff (m - 1) = p.nextCoeff := by
          rw [Polynomial.nextCoeff, hp_deg, ite_eq_right hm.ne']
        have hq_next : q.coeff (m - 1) = q.nextCoeff := by
          rw [Polynomial.nextCoeff, hq_deg, ite_eq_right hm.ne']
        rw [hp_next, hq_next, hnext, sub_self]
      · by_cases hkm' : k = m
        · subst hkm'
          have hpc : p.coeff k = 1 := hp_deg ▸ hp_monic.coeff_natDegree
          have hqc : q.coeff k = 1 := hq_deg ▸ hq_monic.coeff_natDegree
          rw [hpc, hqc, sub_self]
        · have hgt : m < k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hgt), sub_self]
    have hdeg : (p - q).degree < (m - 1 : ℕ) :=
      (Polynomial.degree_lt_iff_coeff_zero (p - q) (m - 1)).mpr hcoeff
    rwa [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hdeg

private lemma arrowhead_charpoly_eq_prod {n : ℕ} {x : Fin (n + 1) → ℝ} {l : Fin n → ℝ}
    (h : ∀ i : Fin n, x i.castSucc < l i ∧ l i < x i.succ) :
    let b : ℝ := ∑ k : Fin (n + 1), x k - ∑ i : Fin n, l i
    let y : Fin n → ℝ := fun i ↦
      Real.sqrt (-(∏ k : Fin (n + 1), (l i - x k)) /
        (∏ j ∈ Finset.univ.erase i, (l i - l j)))
    (arrowheadMatrix l y b).charpoly = ∏ k : Fin (n + 1), (X - C (x k)) := by
  intro b y
  set p : ℝ[X] := (arrowheadMatrix l y b).charpoly
  set q : ℝ[X] := ∏ k : Fin (n + 1), (X - C (x k))
  cases n with
  | zero =>
    have hb : b = x 0 := by simp [b]
    rw [show p = (arrowheadMatrix l y b).charpoly from rfl, charpoly_arrowheadMatrix]
    simp [q, hb]
  | succ m =>
    have hp_monic : p.Monic := Matrix.charpoly_monic _
    have hq_monic : q.Monic := Polynomial.monic_prod_X_sub_C x Finset.univ
    have hp_deg : p.natDegree = m + 2 := by
      simp [p, Matrix.charpoly_natDegree_eq_dim]
    have hq_deg : q.natDegree = m + 2 := by
      simp [q]
    have hnext : p.nextCoeff = q.nextCoeff := by
      have hp_tr : (arrowheadMatrix l y b).trace = -p.nextCoeff :=
        Matrix.trace_eq_neg_charpoly_nextCoeff _
      have hp_next : p.nextCoeff = -(b + ∑ i : Fin (m + 1), l i) := by
        rw [← neg_neg p.nextCoeff, ← hp_tr, trace_arrowheadMatrix]
      have hq_next : q.nextCoeff = -∑ k : Fin (m + 2), x k :=
        Polynomial.prod_X_sub_C_nextCoeff x
      rw [hp_next, hq_next]
      simp [b]
    have hdeg_or := natDegree_sub_lt_of_monic_eq_nextCoeff (m := m + 2) (by omega)
      hp_monic hq_monic hp_deg hq_deg hnext
    rcases hdeg_or with hdeg | hzero
    · have hsub_zero : p - q = 0 := by
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q)
          (strictMono_of_interlacing h).2.injective (fun i ↦ ?_) ?_
        · rw [Polynomial.eval_sub, sub_eq_zero]
          have hpeval : p.eval (l i) =
              -(y i ^ 2) * ∏ j ∈ Finset.univ.erase i, (l i - l j) := by
            rw [show p = (arrowheadMatrix l y b).charpoly from rfl, charpoly_arrowheadMatrix]
            rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod]
            have hsum_eval :
                Polynomial.eval (l i)
                  (∑ r : Fin (m + 1), C (y r ^ 2) * ∏ j ∈ Finset.univ.erase r, (X - C (l j))) =
                  ∑ r : Fin (m + 1), y r ^ 2 * ∏ j ∈ Finset.univ.erase r, (l i - l j) := by
              rw [← Polynomial.coe_evalRingHom, map_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp [Polynomial.eval_prod]
            rw [hsum_eval]
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            have hprod0 : (∏ j : Fin (m + 1), (l i - l j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (l i))
            rw [hprod0, mul_zero, zero_sub]
            have hsum_eq :
                ∑ r : Fin (m + 1), y r ^ 2 * ∏ j ∈ Finset.univ.erase r, (l i - l j) =
                  y i ^ 2 * ∏ j ∈ Finset.univ.erase i, (l i - l j) := by
              rw [Finset.sum_eq_single i]
              · intro r _ hri
                have hi_mem : i ∈ Finset.univ.erase r :=
                  Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩
                rw [Finset.prod_eq_zero hi_mem (sub_self (l i)), mul_zero]
              · intro hi
                exact absurd (Finset.mem_univ i) hi
            rw [hsum_eq, neg_mul]
          have hysq : y i ^ 2 =
              -(∏ k : Fin (m + 2), (l i - x k)) /
                (∏ j ∈ Finset.univ.erase i, (l i - l j)) :=
            Real.sq_sqrt (arrowheadWeight_pos h i).le
          have hqeval : q.eval (l i) = ∏ k : Fin (m + 2), (l i - x k) := by
            simp [q, Polynomial.eval_prod]
          rw [hpeval, hqeval, hysq]
          have hden_ne := prod_erase_l_ne_zero h i
          field_simp [hden_ne]
        · simpa using hdeg
      exact sub_eq_zero.mp hsub_zero
    · exact sub_eq_zero.mp hzero

/-- **Inverse eigenvalue theorem for real symmetric arrowhead matrices.**
Given strictly interlacing real sequences `x : Fin (n + 1) → ℝ` and `l : Fin n → ℝ`
(`x i.castSucc < l i < x i.succ` for all `i : Fin n`), there exist `b : ℝ` and `y : Fin n → ℝ`
such that the real symmetric bordered diagonal matrix `arrowheadMatrix l y b` has:
1. characteristic polynomial `∏ k : Fin (n + 1), (X - C (x k))`,
2. real eigenvector eigenvalues precisely `{x k | k : Fin (n + 1)}`, and
3. Hermitian eigenvalue range `Set.range (isHermitian_arrowheadMatrix l y b).eigenvalues =
   Set.range x`. -/
theorem exists_arrowheadMatrix_eigenvalues_eq {n : ℕ} {x : Fin (n + 1) → ℝ} {l : Fin n → ℝ}
    (h : ∀ i : Fin n, x i.castSucc < l i ∧ l i < x i.succ) :
    ∃ (b : ℝ) (y : Fin n → ℝ),
      (arrowheadMatrix l y b).charpoly = ∏ k : Fin (n + 1), (X - C (x k)) ∧
      (∀ μ : ℝ, (∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ (arrowheadMatrix l y b) *ᵥ v = μ • v) ↔
        ∃ k : Fin (n + 1), μ = x k) ∧
      Set.range (isHermitian_arrowheadMatrix l y b).eigenvalues = Set.range x := by
  let b : ℝ := ∑ k : Fin (n + 1), x k - ∑ i : Fin n, l i
  let y : Fin n → ℝ := fun i ↦
    Real.sqrt (-(∏ k : Fin (n + 1), (l i - x k)) /
      (∏ j ∈ Finset.univ.erase i, (l i - l j)))
  have hchar : (arrowheadMatrix l y b).charpoly = ∏ k : Fin (n + 1), (X - C (x k)) :=
    arrowhead_charpoly_eq_prod h
  refine ⟨b, y, hchar, ?_, ?_⟩
  · intro μ
    have heig_iff :
        (∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ (arrowheadMatrix l y b) *ᵥ v = μ • v) ↔
          (arrowheadMatrix l y b).charpoly.eval μ = 0 := by
      have hsub :
          ∀ v : Fin (n + 1) → ℝ,
            (arrowheadMatrix l y b) *ᵥ v = μ • v ↔
              (Matrix.scalar (Fin (n + 1)) μ - arrowheadMatrix l y b) *ᵥ v = 0 := by
        intro v
        have hsc : (Matrix.scalar (Fin (n + 1)) μ) *ᵥ v = μ • v := by
          ext i
          simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
        rw [Matrix.sub_mulVec, hsc, sub_eq_zero, eq_comm]
      rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
      exact exists_congr fun v ↦ and_congr_right fun _ ↦ hsub v
    rw [heig_iff, hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  · rw [← Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues]
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]

/-! ### Concrete non-vacuity example -/

/-- Concrete `n = 2` non-vacuity witness for `exists_arrowheadMatrix_eigenvalues_eq` on
`x = ![0, 2, 4]` and `l = ![1, 3]`. -/
theorem exists_arrowheadMatrix_fin_three :
    ∃ (b : ℝ) (y : Fin 2 → ℝ),
      (arrowheadMatrix ![1, 3] y b).charpoly =
        ∏ k : Fin 3, (X - C ((![0, 2, 4] : Fin 3 → ℝ) k)) ∧
      (∀ μ : ℝ, (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (arrowheadMatrix ![1, 3] y b) *ᵥ v = μ • v) ↔
        ∃ k : Fin 3, μ = (![0, 2, 4] : Fin 3 → ℝ) k) ∧
      Set.range (isHermitian_arrowheadMatrix ![1, 3] y b).eigenvalues =
        Set.range (![0, 2, 4] : Fin 3 → ℝ) := by
  refine exists_arrowheadMatrix_eigenvalues_eq (x := ![0, 2, 4]) (l := ![1, 3]) fun i ↦ ?_
  fin_cases i <;> norm_num

end OrthogonalPolynomial

end Papers.arxiv_2302_12035
