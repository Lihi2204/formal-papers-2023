module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xiao, Haiye Huo, Xiang-Gen Xia, "Robust
   Multidimentional Chinese Remainder Theorem for Integer Vector Reconstruction",
   arXiv:2311.11804 (v1), https://arxiv.org/abs/2311.11804v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11804/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.IntegerDivisibility
public import Papers.arxiv_2311_11804.Defs

import TauCeti.Data.Int.GCD
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Exact Multidimensional Chinese Remainder Theorem and Cascaded Reconstruction

This module formalizes the exact multidimensional Chinese remainder theorem (MD-CRT), the
Smith-form algorithms for greatest common left divisors and least common right multiples, the
multi-stage cascaded Bezout reconstruction algorithm, and the closed-form reconstruction formula
for pairwise commuting coprime moduli:

1. **Square `Fin D` Smith-form constructions of `gcld`, Bezout matrices, and `lcrm`**:
   full-rank diagonalization of `[M  N]` when `M.det ≠ 0`, scaled-inverse diagonalization and
   coprime positive fraction factorization `M * P = N * Q` when `M.det ≠ 0` and `N.det ≠ 0`, and
   iterative `lcrm` computation across `L + 1` nonsingular matrices.
2. **Exact MD-CRT uniqueness and general solver**: congruence-system uniqueness on
   `intParallelepiped R`, unique recovery of `m ∈ intParallelepiped R` from remainders
   `fun i ↦ intRemainder (M i) m`, and the consistent congruence solver `mdCrtSolve`.
3. **Cascaded MD-CRT reconstruction algorithm**: exact integer lattice division `exactDivVec`,
   two-modulus Bezout-cascade step `cascadePairStep`, and the `L + 1`-modulus recursion
   `cascadedMdCrt` recovering `mdCrtSolve` and any `m ∈ intParallelepiped R`.
4. **Closed-form MD-CRT for pairwise commuting left-coprime moduli**: complementary modulus
   products `prodExcept`, unimodular right-freedom `R = (List.ofFn M).prod * U`, coprimeness
   `(prodExcept M i).IsLeftCoprime (M i)`, and the closed-form Bezout sum modulo `R`.

## Main declarations

* `Papers.arxiv_2311_11804.exists_nonsingular_smith_gcld_bezout`,
  `Papers.arxiv_2311_11804.exists_smith_lcrm_coprime_fraction`,
  `Papers.arxiv_2311_11804.lcrmFamily_fin_succ_iff`: `Fin D` Smith-form `gcld`/Bezout, `lcrm`
  coprime-fraction, and iterative `lcrm` bridges.
* `Papers.arxiv_2311_11804.mdCrt_eq_of_mem_intParallelepiped`,
  `Papers.arxiv_2311_11804.prop1_existsUnique_mem_intParallelepiped`,
  `Papers.arxiv_2311_11804.IsConsistentCongr`, `Papers.arxiv_2311_11804.mdCrtSolve`,
  `Papers.arxiv_2311_11804.mdCrtSolve_intRemainder`: exact MD-CRT uniqueness and reconstruction.
* `Papers.arxiv_2311_11804.exactDivVec`, `Papers.arxiv_2311_11804.cascadePairStep`,
  `Papers.arxiv_2311_11804.cascadePairStep_spec`, `Papers.arxiv_2311_11804.cascadedMdCrt`,
  `Papers.arxiv_2311_11804.cascadedMdCrt_spec`,
  `Papers.arxiv_2311_11804.cascadedMdCrt_intRemainder`: cascaded Bezout MD-CRT algorithm.
* `Papers.arxiv_2311_11804.prodExcept`,
  `Papers.arxiv_2311_11804.isLcrmFamily_prod_mul_of_isUnit_det`,
  `Papers.arxiv_2311_11804.isLeftCoprime_prodExcept`,
  `Papers.arxiv_2311_11804.closedForm_mdCrt_intRemainder`: closed-form commuting coprime MD-CRT.

## Source correspondence

Corresponds to `two-column.tex`:
* Section `\label{sec2}`, item 12 and Remark (Eqs. 1–2): `exists_nonsingular_smith_gcld_bezout`.
* Section `\label{sec2}`, item 13 and Remark (`\label{yuel}`, Eq. 3):
  `exists_smith_lcrm_coprime_fraction`, `lcrmFamily_fin_succ_iff`.
* Section `\label{sec3}`, Subsection A, Proposition `\label{pro1}` (`\label{ddon}`, Eq. 7):
  `mdCrt_eq_of_mem_intParallelepiped`, `prop1_existsUnique_mem_intParallelepiped`,
  `IsConsistentCongr`, `existsUnique_mem_intParallelepiped_of_isConsistentCongr`, `mdCrtSolve`,
  `mdCrtSolve_mem_intParallelepiped`, `mdCrtSolve_modCongr`,
  `mdCrtSolve_eq_of_mem_intParallelepiped`, `mdCrtSolve_intRemainder`.
* Section `\label{sec3}`, Subsection A, cascaded algorithm (`\label{firststage}`, Eqs. 8–10):
  `exactDivVec`, `mulVec_exactDivVec`,
  `intVecToReal_exactDivVec`, `cascadePairStep`, `cascadePairStep_spec`, `cascadedMdCrt`,
  `isLcrmFamily_of_cascade_seq`, `cascadedMdCrt_spec`, `cascadedMdCrt_eq_mdCrtSolve`,
  `cascadedMdCrt_intRemainder`.
* Section `\label{sec3}`, Subsection A, Remark (Eq. 11): `prodExcept`,
  `isLcrmFamily_prod_mul_of_isUnit_det`, `isLeftCoprime_prodExcept`,
  `isLeftDivisor_prodExcept_of_ne`, `closedForm_mdCrt_eq_mdCrtSolve`,
  `closedForm_mdCrt_intRemainder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11804

open Set
open scoped Matrix

/-! ### Section 1: Smith-form constructions of `gcld`, Bezout matrices, and `lcrm` on `Fin D` -/

/-- For nonsingular `M : Matrix (Fin D) (Fin D) ℤ` and arbitrary `N`, the `[M  N]` Smith normal
form has full rank `D` with positive diagonal invariant factors `d : Fin D → ℤ`, producing a
nonsingular `gcld` `L = U⁻¹ * diagonal d`, left factorizations `M = L * K₁₁`, `N = L * K₁₂`, and
Bezout identity `M * V₁₁ + N * V₂₁ = L`. -/
theorem exists_nonsingular_smith_gcld_bezout {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) (N : Matrix (Fin D) (Fin D) ℤ) :
    ∃ (U : GL (Fin D) ℤ) (V : GL (Fin D ⊕ Fin D) ℤ) (d : Fin D → ℤ),
      (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      (U : Matrix (Fin D) (Fin D) ℤ) * Matrix.fromCols M N *
        (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) =
          Matrix.fromCols (Matrix.diagonal d) 0 ∧
      let L := (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal d
      L.det ≠ 0 ∧ M.IsGcld N L ∧
      M = L * (↑V⁻¹ : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ).toBlocks₁₁ ∧
      N = L * (↑V⁻¹ : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ).toBlocks₁₂ ∧
      M * (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ).toBlocks₁₁ +
        N * (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ).toBlocks₂₁ = L := by
  let e : Fin D ⊕ Fin D ≃ Fin (D + D) := finSumFinEquiv
  obtain ⟨r, hrD, _, U, V₀, d, hd_pos, hd_dvd, hSNF⟩ :=
    Matrix.exists_rect_smith_normal_form ((Matrix.fromCols M N).submatrix id e.symm)
  let V : GL (Fin D ⊕ Fin D) ℤ :=
    ⟨(V₀ : Matrix _ _ ℤ).submatrix e e, (↑V₀⁻¹ : Matrix _ _ ℤ).submatrix e e,
      by rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]⟩
  have hUV : (U : Matrix (Fin D) (Fin D) ℤ) * Matrix.fromCols M N *
      (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) =
        Matrix.fromCols (Matrix.rectDiagonal D D d) 0 := by
    have hMN : (U : Matrix (Fin D) (Fin D) ℤ) * Matrix.fromCols M N =
        ((U : Matrix (Fin D) (Fin D) ℤ) * (Matrix.fromCols M N).submatrix id e.symm).submatrix
          id e := by ext i j; simp [Matrix.mul_apply]
    have hsub : (U : Matrix (Fin D) (Fin D) ℤ) * Matrix.fromCols M N *
        (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) =
        ((U : Matrix (Fin D) (Fin D) ℤ) * (Matrix.fromCols M N).submatrix id e.symm *
          (V₀ : Matrix _ _ ℤ)).submatrix id e := by
      change ((U : Matrix (Fin D) (Fin D) ℤ) * Matrix.fromCols M N) *
        (V₀ : Matrix _ _ ℤ).submatrix e e = _
      rw [hMN, Matrix.submatrix_mul_equiv]
    rw [hsub, hSNF]
    ext i (j | j)
    · simp [Matrix.rectDiagonal_def, e]
    · exact Matrix.rectDiagonal_apply_ne D (D + D) d (by simp [e]; omega)
  obtain ⟨hG, hbez⟩ := Matrix.isGcld_and_bezout_of_mul_fromCols_mul_eq hUV
  have hLdet : ((↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Matrix.rectDiagonal D D d).det ≠ 0 :=
    hG.det_ne_zero (.inl hM)
  have hr_eq : r = D := by
    by_contra hne
    have hlt : r < D := lt_of_le_of_ne hrD hne
    have hzero : (Matrix.rectDiagonal D D d).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero ⟨r, hlt⟩ fun j ↦
        Matrix.rectDiagonal_apply_of_ge D D d le_rfl
    exact hLdet (by rw [Matrix.det_mul, hzero, mul_zero])
  subst r
  rw [Matrix.rectDiagonal_eq_diagonal] at hUV hG hbez hLdet
  have hfac : Matrix.fromCols M N =
      Matrix.fromCols ((↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal d) 0 *
        (↑V⁻¹ : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) := by
    calc Matrix.fromCols M N
        = (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * ((U : Matrix (Fin D) (Fin D) ℤ) *
            Matrix.fromCols M N * (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ)) *
            (↑V⁻¹ : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
              Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = Matrix.fromCols ((↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal d) 0 *
            (↑V⁻¹ : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) := by
            rw [hUV]; congr 1; ext i (j | j) <;> simp [Matrix.mul_apply]
  rw [← Matrix.fromBlocks_toBlocks (↑V⁻¹ : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ),
    Matrix.fromCols_mul_fromBlocks, zero_mul, zero_mul, add_zero, add_zero] at hfac
  rcases (Matrix.fromCols_ext_iff _ _ _ _).mp hfac with ⟨hMK, hNK⟩
  exact ⟨U, V, d, hd_pos, hd_dvd, hUV, hLdet, hG, hMK, hNK, hbez⟩

/-- For nonsingular `M, N : Matrix (Fin D) (Fin D) ℤ`, Smith normal form of a positive integer
multiple `d • (M⁻¹ * N)` produces unimodular `U, V : GL (Fin D) ℤ`, positive invariant factors
`δ : Fin D → ℤ`, and entrywise coprime positive integers `α, β : Fin D → ℤ` with
`d * α i = δ i * β i` such that `P = U⁻¹ * diagonal α` and `Q = V * diagonal β` are nonsingular,
right-coprime, and satisfy `M * P = N * Q` with `M.IsLcrm N (M * P)`. -/
theorem exists_smith_lcrm_coprime_fraction {D : ℕ} {M N : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∃ (d : ℕ) (_ : 0 < d) (S : Matrix (Fin D) (Fin D) ℤ) (U V : GL (Fin D) ℤ)
      (δ α β : Fin D → ℤ),
      M * S = (d : ℤ) • N ∧
      (∀ i, 0 < δ i) ∧ (∀ i j, i ≤ j → δ i ∣ δ j) ∧
      (U : Matrix (Fin D) (Fin D) ℤ) * S * (V : Matrix (Fin D) (Fin D) ℤ) = Matrix.diagonal δ ∧
      (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧ (∀ i, IsCoprime (α i) (β i)) ∧
      (∀ i, (d : ℤ) * α i = δ i * β i) ∧
      let P := (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal α
      let Q := (V : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal β
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ P.IsRightCoprime Q ∧ M * P = N * Q ∧ M.IsLcrm N (M * P) := by
  let d : ℕ := M.det.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hM
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
  let sgn : ℤ := if 0 ≤ M.det then 1 else -1
  have hsgn : sgn * M.det = (d : ℤ) := by
    have habs : (d : ℤ) = |M.det| := Int.natCast_natAbs M.det
    rw [habs]
    by_cases h0 : 0 ≤ M.det
    · simp [sgn, h0, abs_of_nonneg h0]
    · simp [sgn, h0, abs_of_neg (lt_of_not_ge h0)]
  let S : Matrix (Fin D) (Fin D) ℤ := sgn • (M.adjugate * N)
  have hMS : M * S = (d : ℤ) • N := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, hsgn]
  have hSdet : S.det ≠ 0 := by
    intro h0
    have hprod : (M * S).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hMS, Matrix.det_smul] at hprod
    exact mul_ne_zero (pow_ne_zero _ hdZ) hN hprod
  obtain ⟨U, V, δ, hδ_pos, hδ_dvd, hSNF⟩ :=
    Matrix.exists_smith_normal_form_of_det_ne_zero S hSdet
  let α : Fin D → ℤ := fun i ↦ δ i / (Int.gcd (δ i) d : ℤ)
  let β : Fin D → ℤ := fun i ↦ ((d / Int.gcd (δ i) d : ℕ) : ℤ)
  have hg_pos : ∀ i, 0 < Int.gcd (δ i) d := fun i ↦
    Nat.gcd_pos_of_pos_right (δ i).natAbs hd_pos
  have hα_pos : ∀ i, 0 < α i := fun i ↦ by
    let gZ : ℤ := (Int.gcd (δ i) (d : ℤ) : ℤ)
    have hgZ : 0 < gZ := Int.natCast_pos.mpr (hg_pos i)
    obtain ⟨k, hk⟩ := Int.gcd_dvd_left (δ i) (d : ℤ)
    have hk_pos : 0 < k := pos_of_mul_pos_right (hk ▸ hδ_pos i) hgZ.le
    have hdiv : α i = k :=
      (congrArg (· / gZ) hk).trans (Int.mul_ediv_cancel_left k hgZ.ne')
    exact hdiv ▸ hk_pos
  have hβ_pos : ∀ i, 0 < β i := fun i ↦ by
    let gN : ℕ := Int.gcd (δ i) d
    have hgN : 0 < gN := hg_pos i
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (δ i).natAbs d
    have hk_pos : 0 < k := pos_of_mul_pos_right (hk ▸ hd_pos) hgN.le
    have hdiv : d / gN = k :=
      (congrArg (· / gN) hk).trans (Nat.mul_div_right k hgN)
    exact Int.natCast_pos.mpr (hdiv ▸ hk_pos)
  have hcop : ∀ i, IsCoprime (α i) (β i) := fun i ↦
    TauCeti.Int.isCoprime_div_gcd_div_gcd hd_pos.ne' (δ i)
  have hfrac : ∀ i, (d : ℤ) * α i = δ i * β i := fun i ↦ by
    let g : ℤ := (Int.gcd (δ i) (d : ℤ) : ℤ)
    have hg_ne : g ≠ 0 := Int.natCast_ne_zero.mpr (hg_pos i).ne'
    have hβZ : β i = (d : ℤ) / g := Int.natCast_div d (Int.gcd (δ i) d)
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left (δ i) (d : ℤ)
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right (δ i) (d : ℤ)
    have hα_eq : α i = a :=
      (congrArg (· / g) ha).trans (Int.mul_ediv_cancel_left a hg_ne)
    have hβ_eq : β i = b :=
      hβZ.trans ((congrArg (· / g) hb).trans (Int.mul_ediv_cancel_left b hg_ne))
    rw [hα_eq, hβ_eq]
    linear_combination a * hb - b * ha
  have hLcrm := Matrix.isLcrm_of_smith_scaled_inv hM hdZ hMS hSNF
    (fun i ↦ (hα_pos i).ne') hcop hfrac
  let P := (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal α
  let Q := (V : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal β
  have hUdet : (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ).det ≠ 0 :=
    right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one])
  have hVdet : (V : Matrix (Fin D) (Fin D) ℤ).det ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one])
  have hPdet : P.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hUdet (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hα_pos i).ne')
  have hQdet : Q.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hVdet (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hβ_pos i).ne')
  choose u v huv using fun i ↦ hcop i
  have hrcop : P.IsRightCoprime Q := by
    refine Matrix.isRightCoprime_iff_bezout.mpr
      ⟨Matrix.diagonal u * (U : Matrix (Fin D) (Fin D) ℤ),
       Matrix.diagonal v * (↑V⁻¹ : Matrix (Fin D) (Fin D) ℤ), ?_⟩
    have hUP : (U : Matrix (Fin D) (Fin D) ℤ) * P = Matrix.diagonal α := by
      simp [P, ← Matrix.mul_assoc]
    have hVQ : (↑V⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Q = Matrix.diagonal β := by
      simp [Q, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc, hUP, Matrix.mul_assoc, hVQ, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [huv i]
    · simp [hij]
  have hSV : S * (V : Matrix (Fin D) (Fin D) ℤ) =
      (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal δ := by
    rw [← hSNF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hEq : M * P = N * Q := by
    have hdiag : (d : ℤ) • Matrix.diagonal α = Matrix.diagonal δ * Matrix.diagonal β := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hfrac i]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hdEq : (d : ℤ) • (M * P) = (d : ℤ) • (N * Q) := by
      calc (d : ℤ) • (M * P)
          = M * ((↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * ((d : ℤ) • Matrix.diagonal α)) := by
              rw [← Matrix.mul_smul, ← Matrix.mul_smul]
        _ = (M * S) * (V : Matrix (Fin D) (Fin D) ℤ) * Matrix.diagonal β := by
              rw [hdiag, ← Matrix.mul_assoc (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ), ← hSV]
              simp only [Matrix.mul_assoc]
        _ = (d : ℤ) • (N * Q) := by rw [hMS, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
    exact Matrix.ext fun i j ↦
      mul_left_cancel₀ hdZ (by simpa [smul_eq_mul] using congr_fun₂ hdEq i j)
  exact ⟨d, hd_pos, S, U, V, δ, α, β, hMS, hδ_pos, fun i j hij ↦ hδ_dvd hij, hSNF,
    hα_pos, hβ_pos, hcop, hfrac, hPdet, hQdet, hrcop, hEq, hLcrm⟩

/-- Iterative `lcrm` step for `L + 1` square `Fin D` integer matrices. -/
theorem lcrmFamily_fin_succ_iff {D L : ℕ} {M : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ}
    {Rprev R : Matrix (Fin D) (Fin D) ℤ}
    (hprev : Matrix.IsLcrmFamily (fun i : Fin L ↦ M i.castSucc) Rprev) :
    Matrix.IsLcrmFamily M R ↔ Rprev.IsLcrm (M (Fin.last L)) R :=
  Matrix.isLcrmFamily_fin_succ_iff hprev

/-! ### Section 2: Exact MD-CRT uniqueness and consistent congruence solver -/

/-- Congruence-system uniqueness on `intParallelepiped R` modulo an `lcrm` `R` of a finite family
of nonsingular integer matrices. -/
theorem mdCrt_eq_of_mem_intParallelepiped {D : ℕ} {κ : Type*} [Finite κ]
    {M : κ → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {m₁ m₂ : Fin D → ℤ} (hm₁ : m₁ ∈ intParallelepiped R)
    (hm₂ : m₂ ∈ intParallelepiped R) (hcong : ∀ i, ModCongr (M i) m₁ m₂) :
    m₁ = m₂ := by
  have hRdet : R.det ≠ 0 := (Matrix.isLcrmFamily_iff.mp hR).1
  have hmem : m₁ - m₂ ∈ R.intLatticeSubgroup := by
    rw [(Matrix.isLcrmFamily_iff_intLatticeSubgroup_eq_iInf hM).mp hR, AddSubgroup.mem_iInf]
    exact fun i ↦ modCongr_iff.mp (hcong i)
  have hrem := (modCongr_iff_intRemainder_eq hRdet).mp (modCongr_iff.mpr hmem)
  rwa [(intRemainder_eq_self_iff hRdet).mpr hm₁, (intRemainder_eq_self_iff hRdet).mpr hm₂]
    at hrem

/-- Exact MD-CRT unique remainder determination: every `m ∈ intParallelepiped R` is the unique
integer vector in `intParallelepiped R` having remainders `fun i ↦ intRemainder (M i) m`. -/
theorem prop1_existsUnique_mem_intParallelepiped {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    (m : Fin D → ℤ) (hm : m ∈ intParallelepiped R) :
    ∃! z : Fin D → ℤ, z ∈ intParallelepiped R ∧
      ∀ i, intRemainder (M i) z = intRemainder (M i) m :=
  ⟨m, ⟨hm, fun _ ↦ rfl⟩, fun _ ⟨hz, hrem⟩ ↦ mdCrt_eq_of_mem_intParallelepiped hM hR hz hm
    fun i ↦ (modCongr_iff_intRemainder_eq (hM i)).mpr (hrem i)⟩

/-- A family of residue targets `b : Fin L → (Fin D → ℤ)` is consistent modulo `M` if some
integer vector `z` satisfies `ModCongr (M i) z (b i)` for all `i`. -/
def IsConsistentCongr {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (b : Fin L → (Fin D → ℤ)) : Prop :=
  ∃ z : Fin D → ℤ, ∀ i, ModCongr (M i) z (b i)

/-- Definitional equation for `IsConsistentCongr`. -/
theorem isConsistentCongr_def {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (b : Fin L → (Fin D → ℤ)) :
    IsConsistentCongr M b = (∃ z : Fin D → ℤ, ∀ i, ModCongr (M i) z (b i)) := propext Iff.rfl

/-- Simp characterization of `IsConsistentCongr`. -/
@[simp, grind =]
theorem isConsistentCongr_iff {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    {b : Fin L → (Fin D → ℤ)} :
    IsConsistentCongr M b ↔ ∃ z : Fin D → ℤ, ∀ i, ModCongr (M i) z (b i) := Iff.rfl

/-- Every consistent system of congruences modulo nonsingular `M` has a unique solution in
`intParallelepiped R` for any `lcrm` `R` of `M`. -/
theorem existsUnique_mem_intParallelepiped_of_isConsistentCongr {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    {b : Fin L → (Fin D → ℤ)} (hM : ∀ i, (M i).det ≠ 0)
    (hR : Matrix.IsLcrmFamily M R) (hcons : IsConsistentCongr M b) :
    ∃! z : Fin D → ℤ, z ∈ intParallelepiped R ∧ ∀ i, ModCongr (M i) z (b i) := by
  rcases hcons with ⟨z₀, hz₀⟩
  rcases Matrix.isLcrmFamily_iff.mp hR with ⟨hRdet, hdiv, _⟩
  refine ⟨intRemainder R z₀, ⟨intRemainder_mem_intParallelepiped hRdet z₀, fun i ↦ ?_⟩,
    fun z ⟨hz, hcong⟩ ↦ ?_⟩
  · have hle := Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp (hdiv i)
    exact ((modCongr_intRemainder_self R z₀).symm.of_intLatticeSubgroup_le hle).trans (hz₀ i)
  · refine mdCrt_eq_of_mem_intParallelepiped hM hR hz
      (intRemainder_mem_intParallelepiped hRdet z₀) fun i ↦ (hcong i).trans ?_
    have hle := Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp (hdiv i)
    exact (hz₀ i).symm.trans (modCongr_intRemainder_self R z₀ |>.of_intLatticeSubgroup_le hle)

/-- Canonical MD-CRT solver returning the unique solution in `intParallelepiped R` when `b` is
consistent modulo `M` (and `0` otherwise). -/
noncomputable def mdCrtSolve {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (b : Fin L → (Fin D → ℤ)) : Fin D → ℤ :=
  let _ := Classical.propDecidable (IsConsistentCongr M b)
  if h : IsConsistentCongr M b then intRemainder R (isConsistentCongr_iff.mp h).choose else 0

/-- Definitional equation for `mdCrtSolve`. -/
theorem mdCrtSolve_def {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (b : Fin L → (Fin D → ℤ)) :
    mdCrtSolve M R b =
      (let _ := Classical.propDecidable (IsConsistentCongr M b)
       if h : IsConsistentCongr M b then
         intRemainder R (isConsistentCongr_iff.mp h).choose else 0) := by rfl

/-- When `R.det ≠ 0`, `mdCrtSolve M R b` always lies in `intParallelepiped R`. -/
theorem mdCrtSolve_mem_intParallelepiped {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    {R : Matrix (Fin D) (Fin D) ℤ} (hR : R.det ≠ 0) (b : Fin L → (Fin D → ℤ)) :
    mdCrtSolve M R b ∈ intParallelepiped R := by
  rw [mdCrtSolve_def]
  split_ifs with h
  · exact intRemainder_mem_intParallelepiped hR (isConsistentCongr_iff.mp h).choose
  · exact zero_mem_intParallelepiped R

/-- When `R` is an `lcrm` of `M` and `b` is consistent, `mdCrtSolve M R b` solves all
congruences. -/
theorem mdCrtSolve_modCongr {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    {R : Matrix (Fin D) (Fin D) ℤ} {b : Fin L → (Fin D → ℤ)}
    (hR : Matrix.IsLcrmFamily M R) (hcons : IsConsistentCongr M b) (i : Fin L) :
    ModCongr (M i) (mdCrtSolve M R b) (b i) := by
  simp only [mdCrtSolve_def, hcons, ↓reduceDIte]
  have hle := Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp
    ((Matrix.isLcrmFamily_iff.mp hR).2.1 i)
  exact ((modCongr_intRemainder_self R
    (isConsistentCongr_iff.mp hcons).choose).symm.of_intLatticeSubgroup_le hle).trans
    ((isConsistentCongr_iff.mp hcons).choose_spec i)

/-- Any vector `z ∈ intParallelepiped R` solving `∀ i, ModCongr (M i) z (b i)` equals
`mdCrtSolve M R b`. -/
theorem mdCrtSolve_eq_of_mem_intParallelepiped {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    {b : Fin L → (Fin D → ℤ)} (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {z : Fin D → ℤ} (hz : z ∈ intParallelepiped R) (hcong : ∀ i, ModCongr (M i) z (b i)) :
    mdCrtSolve M R b = z := by
  have hcons : IsConsistentCongr M b := ⟨z, hcong⟩
  refine mdCrt_eq_of_mem_intParallelepiped hM hR
    (mdCrtSolve_mem_intParallelepiped M (Matrix.isLcrmFamily_iff.mp hR).1 b) hz fun i ↦ ?_
  exact (mdCrtSolve_modCongr hR hcons i).trans (hcong i).symm

/-- Exact MD-CRT reconstruction identity: `mdCrtSolve` recovers any `m ∈ intParallelepiped R` from
its remainders `fun i ↦ intRemainder (M i) m`. -/
theorem mdCrtSolve_intRemainder {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    {R : Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {m : Fin D → ℤ} (hm : m ∈ intParallelepiped R) :
    mdCrtSolve M R (fun i ↦ intRemainder (M i) m) = m :=
  mdCrtSolve_eq_of_mem_intParallelepiped hM hR hm fun i ↦ modCongr_intRemainder_self (M i) m

/-! ### Section 3: Cascaded MD-CRT reconstruction algorithm -/

/-- Exact integer vector division `G⁻¹ v` for `v ∈ G.intLatticeSubgroup` (and `0` outside). -/
noncomputable def exactDivVec {D : ℕ} (G : Matrix (Fin D) (Fin D) ℤ) (v : Fin D → ℤ) :
    Fin D → ℤ :=
  let _ := Classical.propDecidable (v ∈ G.intLatticeSubgroup)
  if h : v ∈ G.intLatticeSubgroup then (Matrix.mem_intLatticeSubgroup_iff.mp h).choose else 0

/-- Definitional equation for `exactDivVec`. -/
theorem exactDivVec_def {D : ℕ} (G : Matrix (Fin D) (Fin D) ℤ) (v : Fin D → ℤ) :
    exactDivVec G v =
      (let _ := Classical.propDecidable (v ∈ G.intLatticeSubgroup)
       if h : v ∈ G.intLatticeSubgroup then
         (Matrix.mem_intLatticeSubgroup_iff.mp h).choose else 0) := by rfl

/-- Fundamental property `G *ᵥ exactDivVec G v = v` whenever `v ∈ G.intLatticeSubgroup`. -/
@[simp]
theorem mulVec_exactDivVec {D : ℕ} {G : Matrix (Fin D) (Fin D) ℤ} {v : Fin D → ℤ}
    (hv : v ∈ G.intLatticeSubgroup) : G *ᵥ exactDivVec G v = v := by
  simp only [exactDivVec_def, hv, ↓reduceDIte]
  exact (Matrix.mem_intLatticeSubgroup_iff.mp hv).choose_spec

/-- Over `ℝ`, `exactDivVec G v` coincides with `(intMatToReal G)⁻¹ *ᵥ intVecToReal v` when
`G.det ≠ 0` and `v ∈ G.intLatticeSubgroup`. -/
theorem intVecToReal_exactDivVec {D : ℕ} {G : Matrix (Fin D) (Fin D) ℤ} (hG : G.det ≠ 0)
    {v : Fin D → ℤ} (hv : v ∈ G.intLatticeSubgroup) :
    intVecToReal (exactDivVec G v) = (intMatToReal G)⁻¹ *ᵥ intVecToReal v := by
  have hreal : (intMatToReal G).det ≠ 0 := intMatToReal_det_ne_zero_iff.mpr hG
  calc intVecToReal (exactDivVec G v)
      = (intMatToReal G)⁻¹ *ᵥ (intMatToReal G *ᵥ intVecToReal (exactDivVec G v)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hreal.isUnit, Matrix.one_mulVec]
    _ = (intMatToReal G)⁻¹ *ᵥ intVecToReal v := by
          rw [intMatToReal_mulVec_intVecToReal, mulVec_exactDivVec hv]

/-- Two-modulus Bezout-cascade step `⟨a + A P G⁻¹(b - a)⟩_{R_next}`. -/
noncomputable def cascadePairStep {D : ℕ} (A R_next P G : Matrix (Fin D) (Fin D) ℤ)
    (a b : Fin D → ℤ) : Fin D → ℤ :=
  intRemainder R_next (a + A *ᵥ (P *ᵥ exactDivVec G (b - a)))

/-- Definitional equation for `cascadePairStep`. -/
theorem cascadePairStep_def {D : ℕ} (A R_next P G : Matrix (Fin D) (Fin D) ℤ)
    (a b : Fin D → ℤ) :
    cascadePairStep A R_next P G a b =
      intRemainder R_next (a + A *ᵥ (P *ᵥ exactDivVec G (b - a))) := by rfl

/-- Two-modulus Bezout-cascade correctness: for any consistent pair `(a, b)` modulo `(A, B)`,
`b - a ∈ G.intLatticeSubgroup` and `cascadePairStep A R_next P G a b` lies in
`intParallelepiped R_next` and solves both congruences modulo `A` and `B`. -/
theorem cascadePairStep_spec {D : ℕ} {A B R_next P Q G : Matrix (Fin D) (Fin D) ℤ}
    (hG : A.IsGcld B G) (hBez : A * P + B * Q = G) (hR : A.IsLcrm B R_next)
    {a b : Fin D → ℤ} (hcons : ∃ z : Fin D → ℤ, ModCongr A z a ∧ ModCongr B z b) :
    b - a ∈ G.intLatticeSubgroup ∧
      cascadePairStep A R_next P G a b ∈ intParallelepiped R_next ∧
      ModCongr A (cascadePairStep A R_next P G a b) a ∧
      ModCongr B (cascadePairStep A R_next P G a b) b := by
  rcases hcons with ⟨z, hza, hzb⟩
  have hba : b - a ∈ G.intLatticeSubgroup := by
    rw [Matrix.isGcld_iff_intLatticeSubgroup_eq_sup.mp hG, show b - a = (z - a) - (z - b) by abel]
    exact (A.intLatticeSubgroup ⊔ B.intLatticeSubgroup).sub_mem
      (AddSubgroup.mem_sup_left (modCongr_iff.mp hza))
      (AddSubgroup.mem_sup_right (modCongr_iff.mp hzb))
  let g := exactDivVec G (b - a)
  let u := a + A *ᵥ (P *ᵥ g)
  have huA : ModCongr A u a :=
    modCongr_iff.mpr
      (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨P *ᵥ g, (add_sub_cancel_left a _).symm⟩)
  have huB : ModCongr B u b := by
    rw [modCongr_iff, Matrix.mem_intLatticeSubgroup_iff]
    refine ⟨-(Q *ᵥ g), ?_⟩
    have hGg : G *ᵥ g = b - a := mulVec_exactDivVec hba
    calc B *ᵥ -(Q *ᵥ g) = -((B * Q) *ᵥ g) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      _ = (A * P) *ᵥ g - G *ᵥ g := by
          rw [← hBez, Matrix.add_mulVec]; abel
      _ = u - b := by rw [← Matrix.mulVec_mulVec, hGg]; dsimp [u]; abel
  rcases Matrix.isLcrm_iff.mp hR with ⟨hRA, hRB, _⟩
  rcases Matrix.isRightMultiple_iff.mp hRA with ⟨hRdet, hdivA⟩
  rcases Matrix.isRightMultiple_iff.mp hRB with ⟨_, hdivB⟩
  have hrem := (modCongr_intRemainder_self R_next u).symm
  refine ⟨hba, ?_, ?_, ?_⟩
  · rw [cascadePairStep_def]; exact intRemainder_mem_intParallelepiped hRdet u
  · rw [cascadePairStep_def]
    exact (hrem.of_intLatticeSubgroup_le
      (Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp hdivA)).trans huA
  · rw [cascadePairStep_def]
    exact (hrem.of_intLatticeSubgroup_le
      (Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp hdivB)).trans huB

/-- Multi-stage cascaded MD-CRT recursion across `L + 1` moduli using precomputed prefix `lcrm`s
`R_seq`, Bezout multipliers `P_seq`, and pairwise `gcld`s `G_seq`. -/
noncomputable def cascadedMdCrt {D : ℕ} :
    (L : ℕ) → (R_seq : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ) →
    (P_seq G_seq : Fin L → Matrix (Fin D) (Fin D) ℤ) →
    (b : Fin (L + 1) → (Fin D → ℤ)) → (Fin D → ℤ)
  | 0, R_seq, _, _, b => intRemainder (R_seq 0) (b 0)
  | n + 1, R_seq, P_seq, G_seq, b =>
      let m_prev := cascadedMdCrt n (fun i ↦ R_seq i.castSucc)
        (fun i ↦ P_seq i.castSucc) (fun i ↦ G_seq i.castSucc) (fun i ↦ b i.castSucc)
      cascadePairStep (R_seq (Fin.castSucc (Fin.last n))) (R_seq (Fin.last (n + 1)))
        (P_seq (Fin.last n)) (G_seq (Fin.last n)) m_prev (b (Fin.last (n + 1)))

/-- Base-stage unfolding of `cascadedMdCrt`. -/
@[simp, grind =]
theorem cascadedMdCrt_zero {D : ℕ} (R_seq : Fin 1 → Matrix (Fin D) (Fin D) ℤ)
    (P_seq G_seq : Fin 0 → Matrix (Fin D) (Fin D) ℤ) (b : Fin 1 → (Fin D → ℤ)) :
    cascadedMdCrt 0 R_seq P_seq G_seq b = intRemainder (R_seq 0) (b 0) := by rfl

/-- Inductive-stage unfolding of `cascadedMdCrt`. -/
@[simp, grind =]
theorem cascadedMdCrt_succ {D n : ℕ} (R_seq : Fin (n + 2) → Matrix (Fin D) (Fin D) ℤ)
    (P_seq G_seq : Fin (n + 1) → Matrix (Fin D) (Fin D) ℤ) (b : Fin (n + 2) → (Fin D → ℤ)) :
    cascadedMdCrt (n + 1) R_seq P_seq G_seq b =
      cascadePairStep (R_seq (Fin.castSucc (Fin.last n))) (R_seq (Fin.last (n + 1)))
        (P_seq (Fin.last n)) (G_seq (Fin.last n))
        (cascadedMdCrt n (fun i ↦ R_seq i.castSucc) (fun i ↦ P_seq i.castSucc)
          (fun i ↦ G_seq i.castSucc) (fun i ↦ b i.castSucc))
        (b (Fin.last (n + 1))) := by rfl

/-- If `R_seq 0` is an `lcrm` of `{M 0}` (e.g. `R_seq 0 = M 0`) and each `R_seq i.succ` is an
`lcrm` of `R_seq i.castSucc` and `M i.succ`, then `R_seq (Fin.last L)` is an `lcrm` of `M`. -/
theorem isLcrmFamily_of_cascade_seq {D L : ℕ} {M R_seq : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ}
    (hR0 : Matrix.IsLcrmFamily (fun _ : Fin 1 ↦ M 0) (R_seq 0))
    (hRstep : ∀ i : Fin L, (R_seq i.castSucc).IsLcrm (M i.succ) (R_seq i.succ)) :
    Matrix.IsLcrmFamily M (R_seq (Fin.last L)) := by
  induction L with
  | zero =>
    have hM_eq : M = fun _ : Fin 1 ↦ M 0 := funext fun i ↦ congrArg M (Fin.eq_zero i)
    exact hM_eq ▸ hR0
  | succ n ih =>
    have hprev := ih (M := fun i ↦ M i.castSucc) (R_seq := fun i ↦ R_seq i.castSucc)
      hR0 (fun i ↦ hRstep i.castSucc)
    exact (Matrix.isLcrmFamily_fin_succ_iff hprev).mpr (hRstep (Fin.last n))

/-- Full correctness of the `L + 1`-modulus cascaded MD-CRT algorithm: for any consistent target
tuple `b`, `cascadedMdCrt` produces a vector in `intParallelepiped (R_seq (Fin.last L))` solving
all `L + 1` congruences. -/
theorem cascadedMdCrt_spec {D L : ℕ} {M R_seq : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ}
    {P_seq Q_seq G_seq : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hR0 : Matrix.IsLcrmFamily (fun _ : Fin 1 ↦ M 0) (R_seq 0))
    (hRstep : ∀ i : Fin L, (R_seq i.castSucc).IsLcrm (M i.succ) (R_seq i.succ))
    (hG : ∀ i : Fin L, (R_seq i.castSucc).IsGcld (M i.succ) (G_seq i))
    (hBez : ∀ i : Fin L, R_seq i.castSucc * P_seq i + M i.succ * Q_seq i = G_seq i)
    {b : Fin (L + 1) → (Fin D → ℤ)} (hcons : IsConsistentCongr M b) :
    cascadedMdCrt L R_seq P_seq G_seq b ∈ intParallelepiped (R_seq (Fin.last L)) ∧
      ∀ i : Fin (L + 1), ModCongr (M i) (cascadedMdCrt L R_seq P_seq G_seq b) (b i) := by
  induction L with
  | zero =>
    rcases Matrix.isLcrmFamily_iff.mp hR0 with ⟨hR0det, hdiv, _⟩
    rw [cascadedMdCrt_zero]
    refine ⟨intRemainder_mem_intParallelepiped hR0det (b 0), fun i ↦ ?_⟩
    fin_cases i
    have hrem := (modCongr_intRemainder_self (R_seq 0) (b 0)).symm
    have hdiv0 := Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp (hdiv 0)
    exact hrem.of_intLatticeSubgroup_le hdiv0
  | succ n ih =>
    let Mprev : Fin (n + 1) → Matrix (Fin D) (Fin D) ℤ := fun i ↦ M i.castSucc
    let Rprev : Fin (n + 1) → Matrix (Fin D) (Fin D) ℤ := fun i ↦ R_seq i.castSucc
    let bprev : Fin (n + 1) → (Fin D → ℤ) := fun i ↦ b i.castSucc
    rcases isConsistentCongr_iff.mp hcons with ⟨z, hz⟩
    obtain ⟨_, hm_cong⟩ := ih (M := Mprev) (R_seq := Rprev)
      (P_seq := fun i ↦ P_seq i.castSucc) (Q_seq := fun i ↦ Q_seq i.castSucc)
      (G_seq := fun i ↦ G_seq i.castSucc) hR0 (fun i ↦ hRstep i.castSucc)
      (fun i ↦ hG i.castSucc) (fun i ↦ hBez i.castSucc) ⟨z, fun i ↦ hz i.castSucc⟩
    have hRlcm : Matrix.IsLcrmFamily Mprev (Rprev (Fin.last n)) :=
      isLcrmFamily_of_cascade_seq hR0 (fun i ↦ hRstep i.castSucc)
    have hMprev_det : ∀ i : Fin (n + 1), (Mprev i).det ≠ 0 := fun i ↦ by
      have hRdet := (Matrix.isLcrmFamily_iff.mp hRlcm).1
      rcases Matrix.isLeftDivisor_iff.mp ((Matrix.isLcrmFamily_iff.mp hRlcm).2.1 i) with ⟨K, hK⟩
      exact fun h0 ↦ hRdet (by rw [hK, Matrix.det_mul, h0, zero_mul])
    have hz_prev : ModCongr (Rprev (Fin.last n)) z
        (cascadedMdCrt n Rprev (fun i ↦ P_seq i.castSucc)
          (fun i ↦ G_seq i.castSucc) bprev) := by
      rw [modCongr_iff,
        (Matrix.isLcrmFamily_iff_intLatticeSubgroup_eq_iInf hMprev_det).mp hRlcm,
        AddSubgroup.mem_iInf]
      exact fun i ↦ modCongr_iff.mp ((hz i.castSucc).trans (hm_cong i).symm)
    obtain ⟨_, hstep_mem, hstepA, hstepB⟩ := cascadePairStep_spec
      (hG (Fin.last n)) (hBez (Fin.last n)) (hRstep (Fin.last n))
      ⟨z, hz_prev, hz (Fin.last (n + 1))⟩
    rw [cascadedMdCrt_succ]
    refine ⟨hstep_mem, fun i ↦ Fin.lastCases hstepB (fun j ↦ ?_) i⟩
    have hle := Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp
      ((Matrix.isLcrmFamily_iff.mp hRlcm).2.1 j)
    exact (hstepA.of_intLatticeSubgroup_le hle).trans (hm_cong j)

/-- For consistent `b`, `cascadedMdCrt` coincides with `mdCrtSolve`. -/
theorem cascadedMdCrt_eq_mdCrtSolve {D L : ℕ}
    {M R_seq : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ}
    {P_seq Q_seq G_seq : Fin L → Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hR0 : Matrix.IsLcrmFamily (fun _ : Fin 1 ↦ M 0) (R_seq 0))
    (hRstep : ∀ i : Fin L, (R_seq i.castSucc).IsLcrm (M i.succ) (R_seq i.succ))
    (hG : ∀ i : Fin L, (R_seq i.castSucc).IsGcld (M i.succ) (G_seq i))
    (hBez : ∀ i : Fin L, R_seq i.castSucc * P_seq i + M i.succ * Q_seq i = G_seq i)
    {b : Fin (L + 1) → (Fin D → ℤ)} (hcons : IsConsistentCongr M b) :
    cascadedMdCrt L R_seq P_seq G_seq b = mdCrtSolve M (R_seq (Fin.last L)) b := by
  have hR := isLcrmFamily_of_cascade_seq hR0 hRstep
  obtain ⟨hmem, hcong⟩ := cascadedMdCrt_spec hR0 hRstep hG hBez hcons
  exact (mdCrtSolve_eq_of_mem_intParallelepiped hM hR hmem hcong).symm

/-- Exact cascaded reconstruction of any `m ∈ intParallelepiped (R_seq (Fin.last L))` from its
remainders `fun i ↦ intRemainder (M i) m`. -/
theorem cascadedMdCrt_intRemainder {D L : ℕ}
    {M R_seq : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ}
    {P_seq Q_seq G_seq : Fin L → Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hR0 : Matrix.IsLcrmFamily (fun _ : Fin 1 ↦ M 0) (R_seq 0))
    (hRstep : ∀ i : Fin L, (R_seq i.castSucc).IsLcrm (M i.succ) (R_seq i.succ))
    (hG : ∀ i : Fin L, (R_seq i.castSucc).IsGcld (M i.succ) (G_seq i))
    (hBez : ∀ i : Fin L, R_seq i.castSucc * P_seq i + M i.succ * Q_seq i = G_seq i)
    {m : Fin D → ℤ} (hm : m ∈ intParallelepiped (R_seq (Fin.last L))) :
    cascadedMdCrt L R_seq P_seq G_seq (fun i ↦ intRemainder (M i) m) = m := by
  rw [cascadedMdCrt_eq_mdCrtSolve hM hR0 hRstep hG hBez
    ⟨m, fun i ↦ modCongr_intRemainder_self (M i) m⟩]
  exact mdCrtSolve_intRemainder hM (isLcrmFamily_of_cascade_seq hR0 hRstep) hm

/-! ### Section 4: Closed-form MD-CRT for pairwise commuting coprime moduli -/

/-- Complementary ordered product `W_i = M_1 ⋯ M_{i-1} M_{i+1} ⋯ M_L` omitting index `i`. -/
def prodExcept {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) :
    Matrix (Fin D) (Fin D) ℤ :=
  (((List.finRange L).erase i).map M).prod

/-- Definitional equation for `prodExcept`. -/
theorem prodExcept_def {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) :
    prodExcept M i = (((List.finRange L).erase i).map M).prod := by rfl

/-- For pairwise commuting, pairwise left-coprime nonsingular moduli `M` and any unimodular
matrix `U`, `(List.ofFn M).prod * U` is an `lcrm` of `M`. -/
theorem isLcrmFamily_prod_mul_of_isUnit_det {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j))
    (hcop : Pairwise fun i j ↦ (M i).IsLeftCoprime (M j))
    {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det) :
    Matrix.IsLcrmFamily M ((List.ofFn M).prod * U) := by
  have h0 := Matrix.isLcrmFamily_prod_of_pairwise_commute_isLeftCoprime hM hcomm hcop
  rw [Matrix.isLcrmFamily_iff_intLatticeSubgroup_eq_iInf hM,
    Matrix.intLatticeSubgroup_mul_of_isUnit_det hU]
  exact (Matrix.isLcrmFamily_iff_intLatticeSubgroup_eq_iInf hM).mp h0

private lemma isLeftCoprime_list_prod_right {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    {l : List (Matrix (Fin D) (Fin D) ℤ)} (hcomm : ∀ B ∈ l, Commute A B)
    (hcop : ∀ B ∈ l, A.IsLeftCoprime B) : A.IsLeftCoprime l.prod := by
  induction l with
  | nil => exact Matrix.isLeftCoprime_iff_bezout.mpr ⟨0, 1, by simp⟩
  | cons B bs ih =>
    rw [List.prod_cons]
    exact Matrix.isLeftCoprime_mul_right_of_commute (hcomm B List.mem_cons_self)
      (hcop B List.mem_cons_self) (ih (fun X hX ↦ hcomm X (List.mem_cons_of_mem B hX))
        (fun X hX ↦ hcop X (List.mem_cons_of_mem B hX)))

/-- Each complementary product `prodExcept M i` is left-coprime to `M i`. -/
theorem isLeftCoprime_prodExcept {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j))
    (hcop : Pairwise fun i j ↦ (M i).IsLeftCoprime (M j)) (i : Fin L) :
    (prodExcept M i).IsLeftCoprime (M i) := by
  rw [prodExcept_def]
  refine (isLeftCoprime_list_prod_right ?_ ?_).symm
  · intro B hB
    rcases List.mem_map.mp hB with ⟨j, hj, rfl⟩
    exact hcomm (((List.Nodup.mem_erase_iff (List.nodup_finRange L)).mp hj).1).symm
  · intro B hB
    rcases List.mem_map.mp hB with ⟨j, hj, rfl⟩
    exact hcop (((List.Nodup.mem_erase_iff (List.nodup_finRange L)).mp hj).1).symm

private lemma isLeftDivisor_map_prod_of_mem {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j)) {j : Fin L} :
    ∀ {l : List (Fin L)}, j ∈ l → (M j).IsLeftDivisor (l.map M).prod
  | _, List.Mem.head as => Matrix.isLeftDivisor_iff.mpr ⟨(as.map M).prod, rfl⟩
  | a :: as, List.Mem.tail _ hj => by
      rcases Matrix.isLeftDivisor_iff.mp (isLeftDivisor_map_prod_of_mem hcomm hj) with ⟨K, hK⟩
      have hcomm_aj : M a * M j = M j * M a :=
        if haj : a = j then haj ▸ rfl else (hcomm haj).eq
      exact Matrix.isLeftDivisor_iff.mpr ⟨M a * K, by
        rw [List.map_cons, List.prod_cons, hK, ← Matrix.mul_assoc, hcomm_aj, Matrix.mul_assoc]⟩

/-- For `j ≠ i`, `M j` is a left divisor of `prodExcept M i`. -/
theorem isLeftDivisor_prodExcept_of_ne {D L : ℕ} {M : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j)) {i j : Fin L} (hne : j ≠ i) :
    (M j).IsLeftDivisor (prodExcept M i) := by
  rw [prodExcept_def]
  exact isLeftDivisor_map_prod_of_mem hcomm
    ((List.mem_erase_of_ne hne).mpr (List.mem_finRange j))

/-- Closed-form Bezout MD-CRT formula solving any congruence system modulo pairwise commuting,
pairwise left-coprime nonsingular moduli. -/
theorem closedForm_mdCrt_eq_mdCrtSolve {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j))
    (hcop : Pairwise fun i j ↦ (M i).IsLeftCoprime (M j))
    {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det)
    {W_hat Q : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hBez : ∀ i, prodExcept M i * W_hat i + M i * Q i = 1)
    (b : Fin L → (Fin D → ℤ)) :
    let R := (List.ofFn M).prod * U
    intRemainder R (∑ i : Fin L, prodExcept M i *ᵥ (W_hat i *ᵥ b i)) = mdCrtSolve M R b := by
  intro R
  have hR := isLcrmFamily_prod_mul_of_isUnit_det hM hcomm hcop hU
  rcases Matrix.isLcrmFamily_iff.mp hR with ⟨hRdet, hdivR, _⟩
  let s : Fin D → ℤ := ∑ i : Fin L, prodExcept M i *ᵥ (W_hat i *ᵥ b i)
  refine (mdCrtSolve_eq_of_mem_intParallelepiped hM hR
    (intRemainder_mem_intParallelepiped hRdet s) fun j ↦ ?_).symm
  have hremR : ModCongr (M j) (intRemainder R s) s :=
    (modCongr_intRemainder_self R s).symm.of_intLatticeSubgroup_le
      (Matrix.isLeftDivisor_iff_intLatticeSubgroup_le.mp (hdivR j))
  refine hremR.trans ?_
  have hsplit : s = prodExcept M j *ᵥ (W_hat j *ᵥ b j) +
      ∑ i ∈ Finset.univ.erase j, prodExcept M i *ᵥ (W_hat i *ᵥ b i) :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ prodExcept M i *ᵥ (W_hat i *ᵥ b i))
      (Finset.mem_univ j)).symm
  have hmain : ModCongr (M j) (prodExcept M j *ᵥ (W_hat j *ᵥ b j)) (b j) := by
    rw [modCongr_iff, Matrix.mem_intLatticeSubgroup_iff]
    refine ⟨-(Q j *ᵥ b j), ?_⟩
    have h1 := congrArg (· *ᵥ b j) (hBez j)
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    rw [Matrix.mulVec_neg]
    ext d
    have hd := congrFun h1 d
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hd ⊢
    omega
  have hrest : ∑ i ∈ Finset.univ.erase j, prodExcept M i *ᵥ (W_hat i *ᵥ b i) ∈
      (M j).intLatticeSubgroup := by
    refine (M j).intLatticeSubgroup.sum_mem fun i hi ↦ ?_
    rcases Matrix.isLeftDivisor_iff.mp
      (isLeftDivisor_prodExcept_of_ne hcomm (Finset.ne_of_mem_erase hi).symm) with ⟨K, hK⟩
    exact Matrix.mem_intLatticeSubgroup_iff.mpr
      ⟨K *ᵥ (W_hat i *ᵥ b i), by rw [hK, ← Matrix.mulVec_mulVec]⟩
  rw [hsplit]
  simpa using hmain.add (modCongr_zero_iff.mpr hrest)

/-- Closed-form MD-CRT reconstruction of any `m ∈ intParallelepiped ((List.ofFn M).prod * U)` from
its remainders `fun i ↦ intRemainder (M i) m`. -/
theorem closedForm_mdCrt_intRemainder {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (M i) (M j))
    (hcop : Pairwise fun i j ↦ (M i).IsLeftCoprime (M j))
    {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det)
    {W_hat Q : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hBez : ∀ i, prodExcept M i * W_hat i + M i * Q i = 1)
    {m : Fin D → ℤ} (hm : m ∈ intParallelepiped ((List.ofFn M).prod * U)) :
    let R := (List.ofFn M).prod * U
    intRemainder R (∑ i : Fin L, prodExcept M i *ᵥ (W_hat i *ᵥ intRemainder (M i) m)) = m := by
  intro R
  rw [closedForm_mdCrt_eq_mdCrtSolve hM hcomm hcop hU hBez (fun i ↦ intRemainder (M i) m)]
  exact mdCrtSolve_intRemainder hM (isLcrmFamily_prod_mul_of_isUnit_det hM hcomm hcop hU) hm

end Papers.arxiv_2311_11804
