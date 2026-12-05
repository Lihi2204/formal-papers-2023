module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Characteristic Matrix and Secular Equation for Multivariate Meixner Polynomials

This module formalizes the characteristic matrix $F(\mathbf{c})$, characteristic polynomial
$\mathcal{F}(\lambda)$, rank-1 determinant expansion, coincident-parameter multiplicity factor,
and secular equation from Sections 5.3 and 5.6 of Ryu Sasaki, *Multivariate Meixner polynomials as
Birth and Death polynomials* (`arXiv:2310.04968v1`). The real root-interlacing theorem, system
parameters $u_{ij}$, and algebraic Iliev constraints are formalized in
`Papers.arxiv_2310_04968.CharSpectrum`.

## Main declarations

- `Papers.arxiv_2310_04968.meixnerCharMatrix`,
  `Papers.arxiv_2310_04968.meixnerCharPoly`: the $n \times n$ matrix
  $F(\mathbf{c})_{ij} = -1 + c_i^{-1} \delta_{ij}$ and its characteristic polynomial
  $\mathcal{F}(\lambda) = \det(\lambda I_n - F(\mathbf{c}))$.
- `Papers.arxiv_2310_04968.meixnerCharPoly_eq`,
  `Papers.arxiv_2310_04968.eval_meixnerCharPoly`: exact rank-1 determinant expansion of
  $\mathcal{F}(\lambda)$ over any field.
- `Papers.arxiv_2310_04968.eval_meixnerCharPoly_inv`,
  `Papers.arxiv_2310_04968.forall_eval_meixnerCharPoly_inv_ne_zero_iff_injective`,
  `Papers.arxiv_2310_04968.pow_X_sub_C_inv_dvd_meixnerCharPoly`: vanishing at coincident
  reciprocals and multiplicity bound $(\lambda - v^{-1})^{k - 1} \mid \mathcal{F}(\lambda)$.
- `Papers.arxiv_2310_04968.eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one`,
  `Papers.arxiv_2310_04968.eval_meixnerCharPoly_eq_zero_iff_sum_mul_div_eq_neg_one`: the
  secular equation $\sum_{i} (\lambda - c_i^{-1})^{-1} = -1$.

## Source correspondence

- `main.tex`, Section 5.3 and Section 5.6:
  - `\label{chareq}`: `meixnerCharMatrix`, `meixnerCharPoly`, `meixnerCharPoly_eq`,
    `meixnerCharPoly_comp_equiv`.
  - `\label{clambrel}`: `eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one`,
    `eval_meixnerCharPoly_eq_zero_iff_sum_mul_div_eq_neg_one`.
  - `\label{theo:sing}`, `\label{theo:distinct}`: `eval_meixnerCharPoly_inv_eq_zero_of_eq`,
    `forall_eval_meixnerCharPoly_inv_ne_zero_iff_injective`,
    `pow_X_sub_C_inv_dvd_meixnerCharPoly`.

## Formalization Notes

None for the characteristic-matrix and secular-equation results formalized here; generic
distinctness (`Function.Injective c`) and nonvanishing (`c i ≠ 0`) hypotheses are stated
explicitly where required.
-/

public section

namespace Papers.arxiv_2310_04968

open Polynomial

/-! ### Characteristic Matrix and Characteristic Polynomial -/

section CharMatrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The $n \times n$ characteristic matrix $F(\mathbf{c})$ with entries
$F(\mathbf{c})_{ij} = -1 + c_i^{-1} \delta_{ij}$. -/
@[expose] noncomputable def meixnerCharMatrix (c : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ -1 + if i = j then (c i)⁻¹ else 0

/-- Defining formula for `meixnerCharMatrix`. -/
theorem meixnerCharMatrix_def (c : Fin n → K) :
    meixnerCharMatrix c = Matrix.of fun i j ↦ -1 + if i = j then (c i)⁻¹ else 0 :=
  rfl

@[simp, grind =]
theorem meixnerCharMatrix_apply (c : Fin n → K) (i j : Fin n) :
    meixnerCharMatrix c i j = -1 + if i = j then (c i)⁻¹ else 0 :=
  rfl

/-- The characteristic polynomial $\mathcal{F}(\lambda) = \det(\lambda I_n - F(\mathbf{c}))$ of
`meixnerCharMatrix`. -/
@[expose] noncomputable def meixnerCharPoly (c : Fin n → K) : K[X] :=
  (meixnerCharMatrix c).charpoly

/-- Defining formula for `meixnerCharPoly`. -/
theorem meixnerCharPoly_def (c : Fin n → K) :
    meixnerCharPoly c = (meixnerCharMatrix c).charpoly :=
  rfl

/-- `meixnerCharPoly c` is a monic polynomial. -/
theorem monic_meixnerCharPoly (c : Fin n → K) : (meixnerCharPoly c).Monic :=
  Matrix.charpoly_monic _

/-- `meixnerCharPoly c` has natural degree `n`. -/
theorem natDegree_meixnerCharPoly (c : Fin n → K) : (meixnerCharPoly c).natDegree = n := by
  simp [meixnerCharPoly_def, Matrix.charpoly_natDegree_eq_dim]

/-- Permuting the parameters leaves `meixnerCharPoly` invariant. -/
theorem meixnerCharPoly_comp_equiv (c : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    meixnerCharPoly (c ∘ σ) = meixnerCharPoly c := by
  have hre : meixnerCharMatrix (c ∘ σ) = Matrix.reindex σ.symm σ.symm (meixnerCharMatrix c) := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [meixnerCharPoly_def, hre, Matrix.charpoly_reindex, ← meixnerCharPoly_def]

end CharMatrix

/-! ### Rank-1 Determinant Expansion, Secular Equation, and Multiplicity Factor -/

section Expansion

private lemma prod_erase_zero_succ {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin (n + 1) → R) :
    ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), f j = ∏ j : Fin n, f j.succ := by
  symm
  refine Finset.prod_bij (fun j _ ↦ j.succ) (fun j _ ↦ ?_) (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp [Fin.succ_ne_zero]
  · refine ⟨j.pred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, ?_⟩
    simp

private lemma prod_erase_succ_eq {n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin (n + 1) → R) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i.succ, f j = f 0 * ∏ j ∈ Finset.univ.erase i, f j.succ := by
  have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.erase i.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ 0⟩
  rw [← Finset.mul_prod_erase _ _ h0]
  congr 1
  symm
  refine Finset.prod_bij (fun j _ ↦ j.succ) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Fin.succ_ne_zero, hji]
  · rcases Finset.mem_erase.mp hj with ⟨hj0, hj'⟩
    rcases Finset.mem_erase.mp hj' with ⟨hji, _⟩
    refine ⟨j.pred hj0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
    intro hpred
    apply hji
    rw [← hpred, Fin.succ_pred]

private lemma det_diagonal_add_ones {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → R) :
    (Matrix.diagonal d + Matrix.of (fun _ _ ↦ (1 : R))).det =
      (∏ i : Fin n, d i) + ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, d j := by
  induction n with
  | zero =>
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.diagonal d + Matrix.of (fun _ _ ↦ (1 : R))
    have hrow0 : A 0 = Pi.single 0 (d 0) + fun _ ↦ (1 : R) := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [A]
      · simp [A, Ne.symm hj, hj]
    have hA_eq : A = A.updateRow 0 (Pi.single 0 (d 0) + fun _ ↦ (1 : R)) := by
      rw [← hrow0, Matrix.updateRow_eq_self]
    have hsplit : A.det =
        (A.updateRow 0 (Pi.single 0 (d 0))).det + (A.updateRow 0 (fun _ ↦ (1 : R))).det := by
      conv_lhs => rw [hA_eq]
      exact Matrix.det_updateRow_add A 0 (Pi.single 0 (d 0)) (fun _ ↦ 1)
    have hM1 : (A.updateRow 0 (Pi.single 0 (d 0))).det =
        d 0 * ((∏ i : Fin n, d i.succ) + ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, d j.succ) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have htail : ∑ i : Fin n, (-1) ^ (i.succ : ℕ) *
          (A.updateRow 0 (Pi.single 0 (d 0))) 0 i.succ *
          ((A.updateRow 0 (Pi.single 0 (d 0))).submatrix Fin.succ i.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Fin.succ_ne_zero]
      rw [htail, add_zero]
      have h00 : (-1 : R) ^ (0 : ℕ) * (A.updateRow 0 (Pi.single 0 (d 0))) 0 0 = d 0 := by
        simp
      have hsub :
          (A.updateRow 0 (Pi.single 0 (d 0))).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
            Matrix.diagonal (d ∘ Fin.succ) + Matrix.of (fun _ _ ↦ (1 : R)) := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.updateRow_ne
          (Fin.succ_ne_zero i), A, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Function.comp_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [Fin.coe_ofNat_eq_mod, Nat.zero_mod, h00, hsub, ih (d ∘ Fin.succ)]
      simp only [Function.comp_apply]
    have hM2 : (A.updateRow 0 (fun _ ↦ (1 : R))).det = ∏ i : Fin n, d i.succ := by
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
        Matrix.of fun i j ↦ if i = j then 1 else if i ≠ 0 ∧ j = 0 then -1 else 0
      have hL_lower : L.IsLowerTriangular := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := fun hj ↦ by subst hj; exact (Fin.not_lt_zero i) hij
        simp [L, hne, hj0]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_lower]
        exact Finset.prod_eq_one fun i _ ↦ by simp [L]
      let M₂ := A.updateRow 0 (fun _ ↦ (1 : R))
      have hLM_entry : ∀ i j : Fin (n + 1), (L * M₂) i j =
          if i = 0 then 1 else if i = j then d i else 0 := by
        intro i j
        rw [Matrix.mul_apply]
        by_cases hi : i = 0
        · subst hi
          rw [Finset.sum_eq_single 0]
          · simp [L, M₂]
          · intro k _ hk; simp [L, hk.symm]
          · intro hk; exact absurd (Finset.mem_univ 0) hk
        · have hi0 : i ≠ 0 := hi
          rw [Fin.sum_univ_succ]
          have hrest : ∑ k : Fin n, L i k.succ * M₂ k.succ j =
              if i = j then d i + 1 else 1 := by
            let k₀ : Fin n := i.pred hi0
            rw [Finset.sum_eq_single k₀]
            · have hk₀ : k₀.succ = i := Fin.succ_pred i hi0
              simp only [L, Matrix.of_apply, hk₀, ↓reduceIte, one_mul, M₂,
                Matrix.updateRow_ne hi0, A, Matrix.add_apply, Matrix.diagonal_apply]
              by_cases hij : i = j <;> simp [hij]
            · intro k _ hk
              have hki : i ≠ k.succ := by
                intro h
                apply hk
                apply Fin.succ_inj.mp
                simp [k₀, h]
              simp [L, hki, Fin.succ_ne_zero]
            · intro hk; exact absurd (Finset.mem_univ k₀) hk
          rw [hrest]
          have hL0 : L i 0 = -1 := by simp [L, hi0]
          have hM0 : M₂ 0 j = 1 := by simp [M₂]
          rw [hL0, hM0]
          split_ifs with hij <;> ring
      have hLM_upper : (L * M₂).IsUpperTriangular := by
        intro i j hij
        have hi0 : i ≠ 0 := fun hi ↦ by subst hi; exact (Fin.not_lt_zero j) hij
        have hne : i ≠ j := ne_of_gt hij
        rw [hLM_entry]
        simp [hi0, hne]
      have hLM_det : (L * M₂).det = ∏ i : Fin n, d i.succ := by
        rw [Matrix.det_of_isUpperTriangular hLM_upper, Fin.prod_univ_succ]
        have h00 : (L * M₂) 0 0 = 1 := by rw [hLM_entry]; simp
        rw [h00, one_mul]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hLM_entry]
        simp [Fin.succ_ne_zero]
      rw [← hLM_det, Matrix.det_mul, hL_det, one_mul]
    rw [hsplit, hM1, hM2, Fin.prod_univ_succ, Fin.sum_univ_succ, prod_erase_zero_succ]
    simp_rw [prod_erase_succ_eq, ← Finset.mul_sum]
    ring

/-- Explicit rank-1 determinant expansion of `meixnerCharPoly`:
$\mathcal{F}(\lambda) =
\prod_i (\lambda - c_i^{-1}) + \sum_i \prod_{j \ne i} (\lambda - c_j^{-1})$. -/
theorem meixnerCharPoly_eq {n : ℕ} {K : Type*} [Field K] (c : Fin n → K) :
    meixnerCharPoly c =
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (c i)⁻¹)) +
        ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (c j)⁻¹) := by
  have hmat : (meixnerCharMatrix c).charmatrix =
      Matrix.diagonal (fun i ↦ Polynomial.X - Polynomial.C (c i)⁻¹) +
        Matrix.of (fun _ _ ↦ (1 : K[X])) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq, meixnerCharMatrix_apply]
      ring
    · simp [meixnerCharMatrix_apply, hij]
  rw [meixnerCharPoly_def, Matrix.charpoly, hmat]
  exact det_diagonal_add_ones (fun i ↦ Polynomial.X - Polynomial.C (c i)⁻¹)

/-- Evaluation formula for `meixnerCharPoly` at any scalar `x : K`. -/
theorem eval_meixnerCharPoly {n : ℕ} {K : Type*} [Field K] (c : Fin n → K) (x : K) :
    (meixnerCharPoly c).eval x =
      (∏ i : Fin n, (x - (c i)⁻¹)) +
        ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (x - (c j)⁻¹) := by
  rw [meixnerCharPoly_eq]
  simp [Polynomial.eval_prod, Polynomial.eval_finsetSum]

/-- Evaluation of `meixnerCharPoly c` at `λ = (c k)⁻¹` equals
$\prod_{j \ne k} (c_k^{-1} - c_j^{-1})$. -/
theorem eval_meixnerCharPoly_inv {n : ℕ} {K : Type*} [Field K] (c : Fin n → K) (k : Fin n) :
    (meixnerCharPoly c).eval (c k)⁻¹ = ∏ j ∈ Finset.univ.erase k, ((c k)⁻¹ - (c j)⁻¹) := by
  rw [eval_meixnerCharPoly]
  have hprod : ∏ i : Fin n, ((c k)⁻¹ - (c i)⁻¹) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  have hsum : ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, ((c k)⁻¹ - (c j)⁻¹) =
      ∏ j ∈ Finset.univ.erase k, ((c k)⁻¹ - (c j)⁻¹) := by
    refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) (sub_self _)
  rw [hprod, zero_add, hsum]

/-- If two parameters `c j` and `c k` coincide for `j ≠ k`, then `(c j)⁻¹` is a root of
`meixnerCharPoly c`. -/
theorem eval_meixnerCharPoly_inv_eq_zero_of_eq {n : ℕ} {K : Type*} [Field K]
    (c : Fin n → K) {j k : Fin n} (hjk : j ≠ k) (hc : c j = c k) :
    (meixnerCharPoly c).eval (c j)⁻¹ = 0 := by
  rw [eval_meixnerCharPoly_inv]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (by simp [hc])

/-- For nonzero parameters `c`, `(c k)⁻¹` is not a root of `meixnerCharPoly c` for every `k` if
and only if `c` is injective. -/
theorem forall_eval_meixnerCharPoly_inv_ne_zero_iff_injective {n : ℕ} {K : Type*} [Field K]
    (c : Fin n → K) (hc0 : ∀ i, c i ≠ 0) :
    (∀ k, (meixnerCharPoly c).eval (c k)⁻¹ ≠ 0) ↔ Function.Injective c := by
  constructor
  · intro hne j k hjk
    by_contra hne_jk
    exact hne j (eval_meixnerCharPoly_inv_eq_zero_of_eq c hne_jk hjk)
  · intro hinj k
    rw [eval_meixnerCharPoly_inv, Finset.prod_ne_zero_iff]
    intro j hj
    have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hck : c k ≠ 0 := hc0 k
    have hcj : c j ≠ 0 := hc0 j
    have hmul : (c k)⁻¹ - (c j)⁻¹ = (c j - c k) / (c k * c j) := by
      calc
        (c k)⁻¹ - (c j)⁻¹ = 1 / c k - 1 / c j := by simp [one_div]
        _ = (1 * c j - c k * 1) / (c k * c j) := div_sub_div 1 1 hck hcj
        _ = (c j - c k) / (c k * c j) := by ring
    rw [hmul]
    exact div_ne_zero (sub_ne_zero.mpr (hinj.ne hjk.symm)) (mul_ne_zero hck hcj)

/-- Coincident-parameter multiplicity factor: if `v : K` occurs `k` times in `c`, then
`(X - C v⁻¹) ^ (k - 1)` divides `meixnerCharPoly c`. -/
theorem pow_X_sub_C_inv_dvd_meixnerCharPoly {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (c : Fin n → K) (v : K) :
    (Polynomial.X - Polynomial.C v⁻¹) ^
        ((Finset.univ.filter (fun i ↦ c i = v)).card - 1) ∣
      meixnerCharPoly c := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ c i = v)
  let P : K[X] := Polynomial.X - Polynomial.C v⁻¹
  have hsub_dvd : ∀ {U T : Finset (Fin n)}, U ⊆ S → U ⊆ T →
      P ^ U.card ∣ ∏ j ∈ T, (Polynomial.X - Polynomial.C (c j)⁻¹) := by
    intro U T hUS hUT
    have hU : P ^ U.card = ∏ j ∈ U, (Polynomial.X - Polynomial.C (c j)⁻¹) := by
      calc
        P ^ U.card = ∏ _j ∈ U, P := (Finset.prod_const P).symm
        _ = ∏ j ∈ U, (Polynomial.X - Polynomial.C (c j)⁻¹) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp (hUS hj)).2]
    rw [hU, ← Finset.prod_sdiff hUT]
    exact dvd_mul_left _ _
  rw [meixnerCharPoly_eq]
  refine dvd_add ?_ (Finset.dvd_sum fun i _ ↦ ?_)
  · exact (pow_dvd_pow P (Nat.sub_le S.card 1)).trans
      (hsub_dvd Finset.Subset.rfl (Finset.subset_univ S))
  · have hcard : S.card - 1 ≤ (S.erase i).card := by
      by_cases hi : i ∈ S
      · rw [Finset.card_erase_of_mem hi]
      · rw [Finset.erase_eq_self.mpr hi]
        exact Nat.sub_le S.card 1
    exact (pow_dvd_pow P hcard).trans
      (hsub_dvd (Finset.erase_subset i S) (Finset.erase_subset_erase i (Finset.subset_univ S)))

/-- Product-times-secular factorization of `meixnerCharPoly`: when `lam ≠ (c i)⁻¹` for all `i`,
$\mathcal{F}(\lambda) =
(\prod_i (\lambda - c_i^{-1}))(1 + \sum_i (\lambda - c_i^{-1})^{-1})$. -/
theorem eval_meixnerCharPoly_eq_prod_mul_one_add_sum_inv {n : ℕ} {K : Type*} [Field K]
    (c : Fin n → K) {lam : K} (hne : ∀ i : Fin n, lam ≠ (c i)⁻¹) :
    (meixnerCharPoly c).eval lam =
      (∏ i : Fin n, (lam - (c i)⁻¹)) * (1 + ∑ i : Fin n, 1 / (lam - (c i)⁻¹)) := by
  rw [eval_meixnerCharPoly, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : lam - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i)
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ lam - (c j)⁻¹) (Finset.mem_univ i),
    mul_one_div, mul_div_cancel_left₀ _ hi]

/-- Secular equation: when `lam ≠ (c i)⁻¹` for all `i`, `λ` is a root of `meixnerCharPoly c` if
and only if $\sum_i (\lambda - c_i^{-1})^{-1} = -1$. -/
theorem eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one {n : ℕ} {K : Type*} [Field K]
    (c : Fin n → K) {lam : K} (hne : ∀ i : Fin n, lam ≠ (c i)⁻¹) :
    (meixnerCharPoly c).eval lam = 0 ↔ ∑ i : Fin n, 1 / (lam - (c i)⁻¹) = -1 := by
  rw [eval_meixnerCharPoly_eq_prod_mul_one_add_sum_inv c hne, mul_eq_zero]
  have hprod : (∏ i : Fin n, (lam - (c i)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne i)
  rw [or_iff_right hprod, add_eq_zero_iff_neg_eq, eq_comm]

/-- Equivalent form of the secular equation for nonzero parameters `c`: when `c i ≠ 0` and
`lam ≠ (c i)⁻¹` for all `i`, `λ` is a root of `meixnerCharPoly c` if and only if
$\sum_i c_i / (c_i \lambda - 1) = -1$. -/
theorem eval_meixnerCharPoly_eq_zero_iff_sum_mul_div_eq_neg_one {n : ℕ} {K : Type*} [Field K]
    (c : Fin n → K) (hc0 : ∀ i : Fin n, c i ≠ 0) {lam : K} (hne : ∀ i : Fin n, lam ≠ (c i)⁻¹) :
    (meixnerCharPoly c).eval lam = 0 ↔ ∑ i : Fin n, c i / (c i * lam - 1) = -1 := by
  rw [eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one c hne]
  have hsum : ∑ i : Fin n, 1 / (lam - (c i)⁻¹) = ∑ i : Fin n, c i / (c i * lam - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci : c i ≠ 0 := hc0 i
    rw [show c i * lam - 1 = c i * (lam - (c i)⁻¹) by rw [mul_sub, mul_inv_cancel₀ hci],
      ← mul_div_mul_left 1 (lam - (c i)⁻¹) hci, mul_one]
  rw [hsum]

end Expansion

end Papers.arxiv_2310_04968
