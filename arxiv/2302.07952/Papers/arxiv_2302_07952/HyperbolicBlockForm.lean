module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Verbiest, Julian Koellermeier,
   "Capturing vertical information in radially symmetric flow using hyperbolic shallow water
   moment equations", arXiv:2302.07952 (v2), https://arxiv.org/abs/2302.07952v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2302_07952.HyperbolicN0

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Block Form, Characteristic Polynomial, and Spectrum of `(N, N)` HASWME

Formalizes in Lean under standard Lean axioms the block lower-triangular matrix decomposition and
spectral characterization in Section 3.1 and Appendix A of
`axisymmetric/HASWME.tex` and
`axisymmetric/Appendix.tex` (`arXiv:2302.07952v2`):

1. **General coupling block and decomposition**: Defines the `(Nt + 1) × (Nr + 2)` coupling block
   `haswmeBBlock` (with corrected superdiagonal `1 / (2 * i + 3) * γ₁` rather than the misprinted
   `(i + 1) / (2 * i + 3) * γ₁` at `HASWME.tex:361, 363`), proves the general block
   lower-triangular decomposition `haswmeMatrix_eq_fromBlocks` for all `(Nr, Nt)`, specializes to
   `(N, N)` (`haswmeMatrix_NN_eq_fromBlocks`, Theorem `NNOrderTheoremMatrixForm`), and shows that
   `aswmeMatrix 1 1` equals its linearization `haswmeMatrix 1 1`.
2. **Legendre leading coefficients and `(N, N)` characteristic polynomials**: Computes exact leading
   coefficients `leadingCoeff_legendre_eq`, `leadingCoeff_legendre_succ_eq`, and
   `leadingCoeff_derivative_legendre_eq` for `Polynomial.legendre` and its derivative, derives the
   block-factored characteristic polynomial `charpoly_haswmeMatrix_NN` (`1 ≤ N`), proves the
   shifted zero-diagonal submatrix form `charpoly_haswmeMatrix_NN_eq_comp` (`1 ≤ N`, Theorem
   `NNOrderCharPol_Verbiest`), proves the Legendre-polynomial factorization
   `charpoly_haswmeMatrix_NN_legendre` and its pointwise evaluation
   `charpoly_haswmeMatrix_NN_legendre_eval` (`1 ≤ N`, `α₁ ≠ 0`, Theorem `22OrderCharPol`), and
   treats `N = 0` (`charpoly_haswmeMatrix_NN_zero`).
3. **Splitting and real eigenvalue characterization**: Proves `haswmeMatrix_NN_charpoly_splits`,
   characterizes `spectrum ℝ (haswmeMatrix N N ...)` (`spectrum_haswmeMatrix_NN`), and constructs
   strictly monotone Legendre/derivative-Legendre root parameterizations
   (`spectrum_haswmeMatrix_NN_exists_strictMono`).

## Main declarations

* `haswmeBBlock`, `haswmeMatrix_eq_fromBlocks`, `haswmeMatrix_NN_eq_fromBlocks`,
  `aswmeMatrix_one_one_eq_haswme`.
* `leadingCoeff_legendre_eq`, `leadingCoeff_legendre_succ_eq`,
  `leadingCoeff_derivative_legendre_eq`, `charpoly_haswmeMatrix_NN`,
  `charpoly_haswmeMatrix_NN_eq_comp`, `charpoly_haswmeMatrix_NN_legendre`,
  `charpoly_haswmeMatrix_NN_legendre_eval`, `charpoly_haswmeMatrix_NN_zero`.
* `haswmeMatrix_NN_charpoly_splits`, `spectrum_haswmeMatrix_NN`,
  `spectrum_haswmeMatrix_NN_exists_strictMono`.

## Source correspondence

* `axisymmetric/HASWME.tex` (Section 3 and Section 3.1,
  `HASWME.tex:334-518`: Theorem `NNOrderTheoremMatrixForm` at `334-379`, Theorem
  `NNOrderCharPol_Verbiest` at `386-446`, Theorem `theorem:eigenvaluesNN_Verbiest` at
  `450-486`, Theorem `22OrderCharPol` at `490-514`, and Remark `remark:multiplicity_NNHASWME`
  at `516-518`).
* `axisymmetric/Appendix.tex` (Appendix A,
  `ch:hyperbolicityproof(N,N)` at `Appendix.tex:7-418`: `reptheorem{NNOrderTheoremMatrixForm}`
  and proof).

## Formalization Notes

* `HASWME.tex:361, 363` (`\eqref{BNN}` in `NNOrderTheoremMatrixForm`): The superdiagonal of
  `haswmeBBlock` (entries `(γ_i, h α_{i+1})` for `1 ≤ i ≤ N - 1`) is `1 / (2 * i + 3) * γ₁`
  rather than `(i + 1) / (2 * i + 3) * γ₁` (printed as `(2 / 5) * γ₁` at `HASWME.tex:361`
  and `(N / (2 * N + 1)) * γ₁` at `HASWME.tex:363`, whereas subtracting
  `c_i^Q = i / (2 * i + 3) * γ₁` at `Appendix.tex:399` from
  `_{α}c_i^F = (i + 1) / (2 * i + 3) * γ₁` at `Appendix.tex:342` gives `1 / (2 * i + 3) * γ₁`;
  see `erratum_haswme_NN_B_superdiag` in `LowOrderAndErrata.lean`).
* `HASWME.tex:387, 420` (`NNOrderCharPol_Verbiest`): The prose header prints
  `ℝ^{(N+3)×(N+3)}` instead of `ℝ^{(2N+3)×(2N+3)}`, and the proof at `HASWME.tex:420` uses
  `det(A - λ I)` rather than the monic `det(λ I - A)` convention of `HASWME.tex:494` and
  `Matrix.charpoly` (differing by `(-1) ^ (2 * N + 3) = -1`).
* `HASWME.tex:490-510` (`22OrderCharPol`): The characteristic polynomial formula
  `\eqref{NNcharpol_Bauerle}` requires `1 ≤ N` (at `N = 0`, `α₁` is absent and
  `charpoly_haswmeMatrix_NN_zero` holds without `- α₁ ^ 2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open Matrix Polynomial
open scoped BigOperators Matrix

/-! ### 1. Coupling block `haswmeBBlock` and general block decomposition of `haswmeMatrix` -/

section BlockForm

/-- Lower-left `(Nt + 1) × (Nr + 2)` coupling block `B^{(Nr, Nt)}` of `haswmeMatrix Nr Nt`
(`HASWME.tex:358-365`, `Appendix.tex:342, 399`) mapping radial variables
`(h, h v_{r,m}, h α_1, ..., h α_{Nr})` into the angular equations
`(h v_{θ,m}, h γ_1, ..., h γ_{Nt})`. Note the superdiagonal coefficient is
`1 / (2 * i + 3) * γ₁` rather than the misprinted `(i + 1) / (2 * i + 3) * γ₁` at
`HASWME.tex:361, 363`. -/
def haswmeBBlock (Nr Nt : ℕ) (vrm α₁ vθm γ₁ : ℝ) :
    Matrix (Fin (Nt + 1)) (Fin (Nr + 2)) ℝ :=
  Matrix.of fun row col ↦
    if row.1 = 0 then
      if col.1 = 0 then -vrm * vθm - (if 1 ≤ Nr ∧ 1 ≤ Nt then α₁ * γ₁ / 3 else 0)
      else if col.1 = 1 then vθm
      else if col.1 = 2 ∧ 1 ≤ Nt then γ₁ / 3
      else 0
    else if col.1 = 0 then
      if row.1 = 1 then -vrm * γ₁ - (if 1 ≤ Nr then vθm * α₁ else 0)
      else if row.1 = 2 ∧ 1 ≤ Nr then -2 / 3 * α₁ * γ₁
      else 0
    else if col.1 = 1 then if row.1 = 1 then γ₁ else 0
    else if row.1 + 2 = col.1 then 1 / (2 * (row.1 : ℝ) + 3) * γ₁
    else if row.1 = col.1 then -(1 / (2 * (row.1 : ℝ) - 1)) * γ₁
    else 0

/-- Definitional unfolding of `haswmeBBlock`. -/
theorem haswmeBBlock_def (Nr Nt : ℕ) (vrm α₁ vθm γ₁ : ℝ) :
    haswmeBBlock Nr Nt vrm α₁ vθm γ₁ =
      Matrix.of fun row col ↦
        if row.1 = 0 then
          if col.1 = 0 then -vrm * vθm - (if 1 ≤ Nr ∧ 1 ≤ Nt then α₁ * γ₁ / 3 else 0)
          else if col.1 = 1 then vθm
          else if col.1 = 2 ∧ 1 ≤ Nt then γ₁ / 3
          else 0
        else if col.1 = 0 then
          if row.1 = 1 then -vrm * γ₁ - (if 1 ≤ Nr then vθm * α₁ else 0)
          else if row.1 = 2 ∧ 1 ≤ Nr then -2 / 3 * α₁ * γ₁
          else 0
        else if col.1 = 1 then if row.1 = 1 then γ₁ else 0
        else if row.1 + 2 = col.1 then 1 / (2 * (row.1 : ℝ) + 3) * γ₁
        else if row.1 = col.1 then -(1 / (2 * (row.1 : ℝ) - 1)) * γ₁
        else 0 := rfl

/-- Entrywise evaluation of `haswmeBBlock`. -/
@[simp, grind =]
theorem haswmeBBlock_apply (Nr Nt : ℕ) (vrm α₁ vθm γ₁ : ℝ)
    (row : Fin (Nt + 1)) (col : Fin (Nr + 2)) :
    haswmeBBlock Nr Nt vrm α₁ vθm γ₁ row col =
      if row.1 = 0 then
        if col.1 = 0 then -vrm * vθm - (if 1 ≤ Nr ∧ 1 ≤ Nt then α₁ * γ₁ / 3 else 0)
        else if col.1 = 1 then vθm
        else if col.1 = 2 ∧ 1 ≤ Nt then γ₁ / 3
        else 0
      else if col.1 = 0 then
        if row.1 = 1 then -vrm * γ₁ - (if 1 ≤ Nr then vθm * α₁ else 0)
        else if row.1 = 2 ∧ 1 ≤ Nr then -2 / 3 * α₁ * γ₁
        else 0
      else if col.1 = 1 then if row.1 = 1 then γ₁ else 0
      else if row.1 + 2 = col.1 then 1 / (2 * (row.1 : ℝ) + 3) * γ₁
      else if row.1 = col.1 then -(1 / (2 * (row.1 : ℝ) - 1)) * γ₁
      else 0 := rfl

private lemma double_sum_coeffA_alpha1_gamma1 (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nt)
    (α₁ γ₁ : ℝ) :
    (∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt,
        coeffA i j k * (if j = 1 then α₁ else 0) * (if k = 1 then γ₁ else 0)) =
      if i = 2 ∧ 1 ≤ Nr then 2 / 3 * α₁ * γ₁ else 0 := by
  by_cases hNr : 1 ≤ Nr
  · have h1r : 1 ∈ Finset.Icc 1 Nr := Finset.mem_Icc.mpr ⟨le_rfl, hNr⟩
    have h1t : 1 ∈ Finset.Icc 1 Nt := Finset.mem_Icc.mpr ⟨le_rfl, hi1.trans hiN⟩
    rw [Finset.sum_eq_single 1
      (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right hj, mul_zero, zero_mul])
      (fun h ↦ absurd h1r h)]
    rw [Finset.sum_eq_single 1
      (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero])
      (fun h ↦ absurd h1t h)]
    simp only [↓reduceIte, hNr, and_true, coeffA_eq_one_right]
    by_cases hi2 : i = 2
    · subst hi2
      simp only [↓reduceIte]
      norm_num
    · have hi0 : i ≠ 0 := by omega
      have h1b : 1 + 1 ≠ i := by omega
      rw [ite_eq_right (by omega), ite_eq_right h1b, zero_mul, zero_mul, ite_eq_right hi2]
  · rw [ite_eq_right (fun h ↦ hNr h.2)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      omega

private lemma sum_coeffA_add_coeffB_single_one (Nt i j : ℕ) (hNt : 1 ≤ Nt) (hj : 1 ≤ j)
    (γ₁ : ℝ) :
    (∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * (if k = 1 then γ₁ else 0)) +
        (∑ k ∈ Finset.Icc 1 Nt, coeffB i j k * (if k = 1 then γ₁ else 0)) =
      if j = i + 1 then 1 / (2 * (i : ℝ) + 3) * γ₁
      else if j + 1 = i then -(1 / (2 * (i : ℝ) - 1)) * γ₁
      else 0 := by
  have h1 : 1 ∈ Finset.Icc 1 Nt := Finset.mem_Icc.mpr ⟨le_rfl, hNt⟩
  rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (fun h ↦ absurd h1 h),
    Finset.sum_eq_single 1 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (fun h ↦ absurd h1 h)]
  simp only [↓reduceIte]
  rw [← add_mul, coeffA_add_coeffB_eq_one_right i hj]
  split_ifs <;> ring

private lemma sum_Icc_min_single_one_mul (Nr Nt : ℕ) (α₁ γ₁ : ℝ) :
    (∑ j ∈ Finset.Icc 1 (min Nr Nt),
        (if j = 1 then α₁ else 0) * (if j = 1 then γ₁ else 0) / (2 * (j : ℝ) + 1)) =
      if 1 ≤ Nr ∧ 1 ≤ Nt then α₁ * γ₁ / 3 else 0 := by
  by_cases h1 : 1 ≤ Nr ∧ 1 ≤ Nt
  · have h1m : 1 ∈ Finset.Icc 1 (min Nr Nt) := Finset.mem_Icc.mpr ⟨le_rfl, le_min h1.1 h1.2⟩
    rw [ite_eq_left h1, Finset.sum_eq_single 1
      (fun j _ hj ↦ by rw [ite_eq_right hj, zero_mul, zero_div]) (fun h ↦ absurd h1m h)]
    simp; norm_num
  · rw [ite_eq_right h1]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      omega

private lemma sum_Icc_coeffA_alpha_one (Nr i j : ℕ) (α₁ : ℝ) :
    (∑ m ∈ Finset.Icc 1 Nr, coeffA i m j * (if m = 1 then α₁ else 0)) =
      if 1 ≤ Nr then
        if j = i + 1 then ((i : ℝ) + 1) / (2 * (i : ℝ) + 3) * α₁
        else if j + 1 = i then (i : ℝ) / (2 * (i : ℝ) - 1) * α₁
        else 0
      else 0 := by
  by_cases hNr : 1 ≤ Nr
  · have h1 : 1 ∈ Finset.Icc 1 Nr := Finset.mem_Icc.mpr ⟨le_rfl, hNr⟩
    rw [ite_eq_left hNr, Finset.sum_eq_single 1
      (fun m _ hm ↦ by rw [ite_eq_right hm, mul_zero]) (fun h ↦ absurd h1 h)]
    simp only [↓reduceIte]
    rw [coeffA_symm_right i 1 j, coeffA_eq_one_right]
    split_ifs <;> ring
  · rw [ite_eq_right hNr]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp hm
      omega

private lemma haswmeMatrix_submatrix_topLeft (Nr Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr Nt ∘ Sum.inl) (blockSplitEquiv Nr Nt ∘ Sum.inl) =
      hswme1DMatrix Nr h g vrm α₁ := by
  ext i j
  have hi_lt : i.1 < Nr + 2 := i.isLt
  have hj_lt : j.1 < Nr + 2 := j.isLt
  have h1d : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁)
      (blockSplitEquiv Nr 0 (Sum.inl i)) (blockSplitEquiv Nr 0 (Sum.inl j)) =
      hswme1DMatrix Nr h g vrm α₁ i j := by
    have := congr_fun (congr_fun (haswmeMatrix_N0_eq_fromBlocks Nr h g vrm α₁ vθm γ₁)
      (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.submatrix_apply] using this
  rw [← h1d]
  simp only [Matrix.submatrix_apply, Function.comp_apply, haswmeMatrix_apply, aswmeMatrix_apply,
    fluxJacobian_apply, nonconsMatQ_apply, blockSplitEquiv_inl]
  have hiNr : i.1 ≤ Nr + 1 := by omega
  have hjNr : j.1 ≤ Nr + 1 := by omega
  have hiNr0 : i.1 ≠ Nr + 2 := by omega
  rcases eq_or_ne i.1 0 with hiz | hiz
  · simp [hiz]
  · rcases eq_or_ne i.1 1 with hio | hio
    · simp [hio, hjNr]
    · simp [hiz, hio, hiNr, hiNr0, hjNr]

private lemma haswmeMatrix_submatrix_botLeft (Nr Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr Nt ∘ Sum.inr) (blockSplitEquiv Nr Nt ∘ Sum.inl) =
      haswmeBBlock Nr Nt vrm α₁ vθm γ₁ := by
  ext row col
  have hr_lt : row.1 < Nt + 1 := row.isLt
  have hc_lt : col.1 < Nr + 2 := col.isLt
  simp only [Matrix.submatrix_apply, Function.comp_apply, blockSplitEquiv_inr,
    blockSplitEquiv_inl, haswmeMatrix_apply, aswmeMatrix_apply, fluxJacobian_apply,
    nonconsMatQ_apply, haswmeBBlock_apply]
  have hcolNr : col.1 ≤ Nr + 1 := by omega
  rcases eq_or_ne row.1 0 with hr0 | hr0
  · have hor : Nr + 2 + row.1 = 0 ∨ Nr + 2 + row.1 = 1 ∨ Nr + 2 + row.1 = Nr + 2 :=
      Or.inr (Or.inr (by omega))
    have h0 : Nr + 2 + row.1 ≠ 0 := by omega
    have h1 : Nr + 2 + row.1 ≠ 1 := by omega
    have hnr : ¬ Nr + 2 + row.1 ≤ Nr + 1 := by omega
    have hvt : Nr + 2 + row.1 = Nr + 2 := by omega
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hnr, ite_eq_left hvt,
      ite_eq_left hor, sub_zero, ite_eq_left hr0]
    by_cases hc0 : col.1 = 0
    · simp only [hc0, ↓reduceIte]
      rw [sum_Icc_min_single_one_mul]
    · by_cases hc1 : col.1 = 1
      · simp [hc1]
      · simp only [hc0, hc1, hcolNr, ↓reduceIte]
        by_cases hct : col.1 - 1 ≤ Nt
        · rw [ite_eq_left hct]
          by_cases hc2 : col.1 = 2
          · have hNt : 1 ≤ Nt := by omega
            simp [hc2, hNt]; norm_num
          · have hc_ne1 : col.1 - 1 ≠ 1 := by omega
            simp [hc2, hc_ne1]
        · rw [ite_eq_right hct]
          have hnot : ¬ (col.1 = 2 ∧ 1 ≤ Nt) := by omega
          simp [hnot]
  · have hr1 : 1 ≤ row.1 := Nat.pos_of_ne_zero hr0
    have hrN : row.1 ≤ Nt := by omega
    have hNt : 1 ≤ Nt := by omega
    have h0 : Nr + 2 + row.1 ≠ 0 := by omega
    have h1 : Nr + 2 + row.1 ≠ 1 := by omega
    have hnr : ¬ Nr + 2 + row.1 ≤ Nr + 1 := by omega
    have hvt : Nr + 2 + row.1 ≠ Nr + 2 := by omega
    have hsub : Nr + 2 + row.1 - (Nr + 2) = row.1 := by omega
    simp only [hr0, h0, h1, hnr, hvt, hsub, or_self, ↓reduceIte]
    by_cases hc0 : col.1 = 0
    · simp only [hc0, show ¬ (2 : ℕ) ≤ 0 by omega, false_and, ↓reduceIte, sub_zero,
        double_sum_coeffA_alpha1_gamma1 Nr Nt row.1 hr1 hrN α₁ γ₁]
      by_cases hri : row.1 = 1
      · simp only [hri, ↓reduceIte]
        by_cases hNr : 1 ≤ Nr
        · simp [hNr]; ring
        · simp [hNr]
      · by_cases hri2 : row.1 = 2
        · by_cases hNr : 1 ≤ Nr
          · simp [hri2, hNr]; ring
          · simp [hri2, hNr]
        · simp [hri, hri2]
    · by_cases hc1 : col.1 = 1
      · simp [hc1]
      · have h2 : 2 ≤ col.1 := by omega
        simp only [hc0, hc1, hcolNr, h2, and_self, ↓reduceIte]
        have hj1 : 1 ≤ col.1 - 1 := by omega
        have hrew :
            ((if row.1 = col.1 - 1 then vθm else 0) +
                ∑ k ∈ Finset.Icc 1 Nt, coeffA row.1 (col.1 - 1) k * (if k = 1 then γ₁ else 0)) -
              ((if row.1 = col.1 - 1 then vθm else 0) -
                ∑ k ∈ Finset.Icc 1 Nt, coeffB row.1 (col.1 - 1) k * (if k = 1 then γ₁ else 0)) =
              (∑ k ∈ Finset.Icc 1 Nt, coeffA row.1 (col.1 - 1) k * (if k = 1 then γ₁ else 0)) +
                (∑ k ∈ Finset.Icc 1 Nt,
                  coeffB row.1 (col.1 - 1) k * (if k = 1 then γ₁ else 0)) := by
          ring
        rw [hrew, sum_coeffA_add_coeffB_single_one Nt row.1 (col.1 - 1) hNt hj1 γ₁]
        have h1' : (col.1 - 1 = row.1 + 1) ↔ row.1 + 2 = col.1 := by omega
        have h2' : (col.1 - 1 + 1 = row.1) ↔ row.1 = col.1 := by omega
        simp only [h1', h2']

private lemma haswmeMatrix_submatrix_botRight (Nr Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr Nt ∘ Sum.inr) (blockSplitEquiv Nr Nt ∘ Sum.inr) =
      A3Mat Nt vrm (if 1 ≤ Nr then α₁ else 0) := by
  ext row col
  have hr_lt : row.1 < Nt + 1 := row.isLt
  have hc_lt : col.1 < Nt + 1 := col.isLt
  simp only [Matrix.submatrix_apply, Function.comp_apply, blockSplitEquiv_inr, haswmeMatrix_apply,
    aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply, A3Mat_apply]
  have hr0 : Nr + 2 + row.1 ≠ 0 := by omega
  have hr1 : Nr + 2 + row.1 ≠ 1 := by omega
  have hrNr : ¬ Nr + 2 + row.1 ≤ Nr + 1 := by omega
  have hc0 : Nr + 2 + col.1 ≠ 0 := by omega
  have hc1 : Nr + 2 + col.1 ≠ 1 := by omega
  have hcNr : ¬ Nr + 2 + col.1 ≤ Nr + 1 := by omega
  have hc_sub : Nr + 2 + col.1 - (Nr + 2) = col.1 := by omega
  have hr_sub : Nr + 2 + row.1 - (Nr + 2) = row.1 := by omega
  rcases eq_or_ne row.1 0 with hr_z | hr_z
  · have hor : Nr + 2 + row.1 = 0 ∨ Nr + 2 + row.1 = 1 ∨ Nr + 2 + row.1 = Nr + 2 :=
      Or.inr (Or.inr (by omega))
    have hrv : Nr + 2 + row.1 = Nr + 2 := by omega
    rw [ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hrNr, ite_eq_left hrv,
      ite_eq_left hor, sub_zero]
    rcases eq_or_ne col.1 0 with hc_z | hc_z
    · simp [hr_z, hc_z]
    · have hcv : Nr + 2 + col.1 ≠ Nr + 2 := by omega
      have h0c : (0 : ℕ) ≠ col.1 := Ne.symm hc_z
      simp only [hr_z, hc0, hc1, hcNr, hcv, hc_sub, h0c, ↓reduceIte]
      by_cases hc1' : col.1 = 1
      · by_cases hNr : 1 ≤ Nr
        · simp [hc1', hNr]; ring
        · simp [hc1', hNr]
      · have hne1 : 1 ≠ col.1 := Ne.symm hc1'
        by_cases hle : col.1 ≤ Nr <;> simp [hc1', hne1, hle]
  · have hrv : Nr + 2 + row.1 ≠ Nr + 2 := by omega
    simp only [hr0, hr1, hrNr, hrv, hr_sub, hc0, hc1, hcNr, hc_sub, or_self, ↓reduceIte,
      and_false, sub_zero]
    rcases eq_or_ne col.1 0 with hc_z | hc_z
    · have hcv : Nr + 2 + col.1 = Nr + 2 := by omega
      have hne : (row.1 : ℕ) ≠ 0 := hr_z
      have hne1 : (row.1 : ℕ) + 1 ≠ 0 := by omega
      simp only [hc_z, hne, hne1, ↓reduceIte]
      by_cases hr1' : row.1 = 1
      · by_cases hNr : 1 ≤ Nr <;> simp [hr1', hNr]
      · by_cases hle : row.1 ≤ Nr <;> simp [hr1', hle]
    · have hcv : Nr + 2 + col.1 ≠ Nr + 2 := by omega
      simp only [hcv, ↓reduceIte, sum_Icc_coeffA_alpha_one Nr row.1 col.1 α₁]
      by_cases heq : row.1 = col.1
      · rw [ite_eq_left heq, ite_eq_left heq]
        by_cases hNr : 1 ≤ Nr
        · rw [ite_eq_left hNr, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right hNr, add_zero]
      · by_cases h1' : row.1 + 1 = col.1
        · rw [ite_eq_right heq, ite_eq_right heq, ite_eq_left h1', zero_add]
          by_cases hNr : 1 ≤ Nr
          · rw [ite_eq_left hNr, ite_eq_left hNr, ite_eq_left h1'.symm]
          · rw [ite_eq_right hNr, ite_eq_right hNr, mul_zero]
        · by_cases h2' : row.1 = col.1 + 1
          · rw [ite_eq_right heq, ite_eq_right heq, ite_eq_right h1', ite_eq_left h2', zero_add]
            by_cases hNr : 1 ≤ Nr
            · rw [ite_eq_left hNr, ite_eq_left hNr, ite_eq_right (by omega),
                ite_eq_left h2'.symm]
              rw [h2']
              have hnum : ((col.1 + 1 : ℕ) : ℝ) / (2 * ((col.1 + 1 : ℕ) : ℝ) - 1) =
                  ((col.1 : ℝ) + 1) / (2 * (col.1 : ℝ) + 1) := by
                push_cast
                rw [show 2 * ((col.1 : ℝ) + 1) - 1 = 2 * (col.1 : ℝ) + 1 by ring]
              rw [hnum]
            · rw [ite_eq_right hNr, ite_eq_right hNr, mul_zero]
          · rw [ite_eq_right heq, ite_eq_right heq, ite_eq_right h1', ite_eq_right h2', zero_add]
            by_cases hNr : 1 ≤ Nr
            · rw [ite_eq_left hNr, ite_eq_right (by omega), ite_eq_right (by omega)]
            · rw [ite_eq_right hNr]

/-- General block lower-triangular decomposition of `haswmeMatrix Nr Nt` for all `(Nr, Nt) : ℕ × ℕ`
into `hswme1DMatrix Nr`, `0`, `haswmeBBlock Nr Nt`, and `A3Mat Nt vrm (if 1 ≤ Nr then α₁ else 0)`.
-/
theorem haswmeMatrix_eq_fromBlocks (Nr Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr Nt) (blockSplitEquiv Nr Nt) =
      Matrix.fromBlocks
        (hswme1DMatrix Nr h g vrm α₁)
        0
        (haswmeBBlock Nr Nt vrm α₁ vθm γ₁)
        (A3Mat Nt vrm (if 1 ≤ Nr then α₁ else 0)) := by
  ext (i | i) (j | j)
  · simpa [Matrix.submatrix_apply] using
      congr_fun (congr_fun (haswmeMatrix_submatrix_topLeft Nr Nt h g vrm α₁ vθm γ₁) i) j
  · have hi := i.isLt
    have hj := j.isLt
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      haswmeMatrix_apply]
    exact aswmeMatrix_upperRight_zero Nr Nt h g vrm _ vθm _
      (by simp only [blockSplitEquiv_inl]; omega) (by simp only [blockSplitEquiv_inr]; omega)
  · simpa [Matrix.submatrix_apply] using
      congr_fun (congr_fun (haswmeMatrix_submatrix_botLeft Nr Nt h g vrm α₁ vθm γ₁) i) j
  · simpa [Matrix.submatrix_apply] using
      congr_fun (congr_fun (haswmeMatrix_submatrix_botRight Nr Nt h g vrm α₁ vθm γ₁) i) j

/-- Block lower-triangular decomposition of the `(N, N)` HASWME system matrix (`1 ≤ N`,
Theorem `NNOrderTheoremMatrixForm` in `HASWME.tex:334-379` and `Appendix.tex:7-418`) into
`hswme1DMatrix N`, `0`, `haswmeBBlock N N`, and `A3Mat N vrm α₁`. -/
theorem haswmeMatrix_NN_eq_fromBlocks {N : ℕ} (hN : 1 ≤ N) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv N N) (blockSplitEquiv N N) =
      Matrix.fromBlocks
        (hswme1DMatrix N h g vrm α₁)
        0
        (haswmeBBlock N N vrm α₁ vθm γ₁)
        (A3Mat N vrm α₁) := by
  rw [haswmeMatrix_eq_fromBlocks, ite_eq_left hN]

/-- The `(1, 1)` ASWME system matrix already coincides with its linear-deviation regularization
`haswmeMatrix 1 1`. -/
theorem aswmeMatrix_one_one_eq_haswme (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    aswmeMatrix 1 1 h g vrm α vθm γ = haswmeMatrix 1 1 h g vrm (α 1) vθm (γ 1) := by
  ext row col
  simp only [haswmeMatrix_apply, aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]
  have hIcc1 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.Icc 1 1, f j) = f 1 := fun f ↦ by simp
  have hrlt : row.1 < 5 := row.isLt
  have hclt : col.1 < 5 := col.isLt
  rcases eq_or_ne row.1 0 with hr0 | hr0
  · simp [hr0]
  · rcases eq_or_ne row.1 1 with hr1 | hr1
    · simp only [hr1, ↓reduceIte, hIcc1]
      rcases eq_or_ne col.1 0 with hc0 | hc0
      · simp [hc0]
      · rcases eq_or_ne col.1 1 with hc1 | hc1
        · simp [hc1]
        · by_cases hc2 : col.1 ≤ 2
          · have hce : col.1 = 2 := by omega
            simp [hce]
          · simp [hc0, hc1, hc2]
    · by_cases hr2 : row.1 ≤ 2
      · have hre : row.1 = 2 := by omega
        simp only [hre, ↓reduceIte, hIcc1]
        rcases eq_or_ne col.1 0 with hc0 | hc0
        · simp [hc0]
        · rcases eq_or_ne col.1 1 with hc1 | hc1
          · simp [hc1]
          · by_cases hc2 : col.1 ≤ 2
            · have hce : col.1 = 2 := by omega
              simp [hce]
            · simp [hc0, hc1, hc2]
      · rcases eq_or_ne row.1 3 with hr3 | hr3
        · simp only [hr3, show (3 : ℕ) = 1 + 2 by decide, ↓reduceIte, Nat.min_self, hIcc1]
          rcases eq_or_ne col.1 0 with hc0 | hc0
          · simp [hc0]
          · rcases eq_or_ne col.1 1 with hc1 | hc1
            · simp [hc1]
            · by_cases hc2 : col.1 ≤ 2
              · have hce : col.1 = 2 := by omega
                simp [hce]
              · rcases eq_or_ne col.1 3 with hc3 | hc3
                · simp [hc3]
                · have hce : col.1 = 4 := by omega
                  simp [hce]
        · have hr4 : row.1 = 4 := by omega
          simp only [hr4, ↓reduceIte, hIcc1]
          rcases eq_or_ne col.1 0 with hc0 | hc0
          · simp [hc0]
          · rcases eq_or_ne col.1 1 with hc1 | hc1
            · simp [hc1]
            · by_cases hc2 : col.1 ≤ 2
              · have hce : col.1 = 2 := by omega
                simp [hce]
              · rcases eq_or_ne col.1 3 with hc3 | hc3
                · simp [hc3]
                · have hce : col.1 = 4 := by omega
                  simp [hce]

end BlockForm

/-! ### 2. Legendre leading coefficients, characteristic polynomials, and real spectrum -/

section CharpolyAndSpectrumNN

/-- Exact leading coefficient of the classical Legendre polynomial:
`(Polynomial.legendre n).leadingCoeff = ((2 * n).choose n : ℝ) / 2 ^ n` (derived from
`Polynomial.shiftedLegendre n` via `Polynomial.legendre_def`). -/
theorem leadingCoeff_legendre_eq (n : ℕ) :
    (Polynomial.legendre n).leadingCoeff = ((2 * n).choose n : ℝ) / 2 ^ n := by
  have hlin : C (1 / 2 : ℝ) * (1 - X) = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, C_neg]
    ring
  have hq_nat : (C (1 / 2 : ℝ) * (1 - X)).natDegree = 1 := by
    rw [hlin, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  have hlt : (C (1 / 2 : ℝ)).degree < (C (-1 / 2 : ℝ) * X).degree :=
    Polynomial.degree_C_lt_degree_C_mul_X (by norm_num)
  have hq_lc : (C (1 / 2 : ℝ) * (1 - X)).leadingCoeff = -1 / 2 := by
    rw [hlin, Polynomial.leadingCoeff_add_of_degree_lt' hlt, Polynomial.leadingCoeff_C_mul_X]
  have hshift_lc :
      (Polynomial.shiftedLegendre n).leadingCoeff =
        (-1 : ℤ) ^ n * ((2 * n).choose n : ℤ) := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_shiftedLegendre,
      Polynomial.coeff_shiftedLegendre, Nat.choose_self, two_mul]
    simp only [Nat.cast_one, mul_one]
  rw [Polynomial.legendre_def,
    Polynomial.leadingCoeff_comp (by rw [hq_nat]; exact one_ne_zero),
    Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
    Polynomial.natDegree_shiftedLegendre, hshift_lc, hq_lc]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [mul_right_comm, ← mul_pow, show (-1 : ℝ) * (-1 / 2 : ℝ) = 1 / 2 by norm_num,
    one_div, inv_pow, div_eq_mul_inv, mul_comm]

/-- Double-factorial leading coefficient of `Polynomial.legendre (n + 1)`:
`(Polynomial.legendre (n + 1)).leadingCoeff = ((2 * n + 1)!! : ℝ) / ((n + 1)! : ℝ)`. -/
theorem leadingCoeff_legendre_succ_eq (n : ℕ) :
    (Polynomial.legendre (n + 1)).leadingCoeff =
      (Nat.doubleFactorial (2 * n + 1) : ℝ) / ((n + 1).factorial : ℝ) := by
  rw [leadingCoeff_legendre_eq (n + 1)]
  have hnat : (2 * (n + 1)).choose (n + 1) * (n + 1).factorial =
      2 ^ (n + 1) * Nat.doubleFactorial (2 * n + 1) := by
    have hch : (2 * (n + 1)).choose (n + 1) * (n + 1).factorial * (n + 1).factorial =
        (2 * (n + 1)).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
      rwa [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at hc
    have hfac : (2 * (n + 1)).factorial =
        2 ^ (n + 1) * (n + 1).factorial * Nat.doubleFactorial (2 * n + 1) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Nat.factorial_eq_mul_doubleFactorial (2 * n + 1),
        show (2 * n + 1) + 1 = 2 * (n + 1) by omega, Nat.doubleFactorial_two_mul]
    have hmul : (2 * (n + 1)).choose (n + 1) * (n + 1).factorial * (n + 1).factorial =
        (2 ^ (n + 1) * Nat.doubleFactorial (2 * n + 1)) * (n + 1).factorial := by
      rw [hch, hfac]
      ring
    exact Nat.mul_right_cancel (Nat.factorial_pos (n + 1)) hmul
  have hreal : ((2 * (n + 1)).choose (n + 1) : ℝ) * ((n + 1).factorial : ℝ) =
      (2 : ℝ) ^ (n + 1) * (Nat.doubleFactorial (2 * n + 1) : ℝ) := by
    exact_mod_cast hnat
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  rw [div_eq_div_iff h2 hf]
  linear_combination hreal

/-- Double-factorial leading coefficient of `Polynomial.derivative (Polynomial.legendre (n + 1))`:
`(Polynomial.derivative (Polynomial.legendre (n + 1))).leadingCoeff =
  ((2 * n + 1)!! : ℝ) / (n! : ℝ)`. -/
theorem leadingCoeff_derivative_legendre_eq (n : ℕ) :
    (Polynomial.derivative (Polynomial.legendre (n + 1))).leadingCoeff =
      (Nat.doubleFactorial (2 * n + 1) : ℝ) / (n.factorial : ℝ) := by
  rw [Polynomial.leadingCoeff_derivative, Polynomial.natDegree_legendre,
    leadingCoeff_legendre_succ_eq]
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hden : ((n : ℝ) + 1) * (n.factorial : ℝ) ≠ 0 := mul_ne_zero hne1 hne2
  rw [hfac, Nat.cast_add_one, div_mul_eq_mul_div, div_eq_div_iff hden hne2]
  ring

/-- Exact characteristic polynomial of `haswmeMatrix N N` for `1 ≤ N` (`NNOrderCharPol_Verbiest`,
`HASWME.tex:386-444`, expressed with the shifted angular diagonal block
`C^{(N,N)} = A3Mat N vrm α₁`). -/
theorem charpoly_haswmeMatrix_NN {N : ℕ} (hN : 1 ≤ N) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly =
      ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) *
        (A2Mat N α₁).charpoly.comp (X - C vrm) *
        (A3Mat N vrm α₁).charpoly := by
  have hre : (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly =
      ((haswmeMatrix N N h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv N N) (blockSplitEquiv N N)).charpoly := by
    change _ = (Matrix.reindex (blockSplitEquiv N N).symm (blockSplitEquiv N N).symm
      (haswmeMatrix N N h g vrm α₁ vθm γ₁)).charpoly
    exact (Matrix.charpoly_reindex _ _).symm
  rw [hre, haswmeMatrix_NN_eq_fromBlocks hN, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_hswme1DMatrix hN]

/-- Shifted zero-diagonal submatrix form of the `(N, N)` HASWME characteristic polynomial for
`1 ≤ N` (Theorem `NNOrderCharPol_Verbiest`, `HASWME.tex:386-446`, `\eqref{NNcharpol_Verbiest}`):
`((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) * (A2Mat N α₁).charpoly.comp (X - C vrm) *
  (A3Mat N 0 α₁).charpoly.comp (X - C vrm)`. Note that `Matrix.charpoly` uses the monic
`det (X I - A)` convention matching `HASWME.tex:494`, which differs by `(-1) ^ (2 * N + 3) = -1`
from `det (A - λ I)` in `HASWME.tex:420`. -/
theorem charpoly_haswmeMatrix_NN_eq_comp {N : ℕ} (hN : 1 ≤ N) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly =
      ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) *
        (A2Mat N α₁).charpoly.comp (X - C vrm) *
        (A3Mat N 0 α₁).charpoly.comp (X - C vrm) := by
  have h3 : (A3Mat N vrm α₁).charpoly = (A3Mat N 0 α₁).charpoly.comp (X - C vrm) := by
    have heq : A3Mat N vrm α₁ = A3Mat N 0 α₁ - Matrix.scalar (Fin (N + 1)) (-vrm) := by
      rw [A3Mat_eq_add_smul N vrm α₁, A3Mat_eq_add_smul N 0 α₁, zero_smul, zero_add]
      ext i j
      by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
    rw [heq, Matrix.charpoly_sub_scalar, C_neg, ← sub_eq_add_neg]
  rw [charpoly_haswmeMatrix_NN hN, h3]

/-- Legendre-polynomial factorization of the `(N, N)` HASWME characteristic polynomial for
`1 ≤ N` and `α₁ ≠ 0` (Theorem `22OrderCharPol` in `HASWME.tex:490-510`,
`\eqref{NNcharpol_Bauerle}`):
`((N! * (N + 1)!) / ((2 * N + 1)!!) ^ 2) * α₁ ^ (2 * N + 1)` times
`P'_{N+1}((X - C vrm) / α₁) * P_{N+1}((X - C vrm) / α₁) * ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2))`.
At `N = 0`, `α₁` does not appear in `haswmeMatrix 0 0` (`charpoly_haswmeMatrix_NN_zero`). -/
theorem charpoly_haswmeMatrix_NN_legendre {N : ℕ} (hN : 1 ≤ N) (h g vrm : ℝ) {α₁ : ℝ}
    (hα : α₁ ≠ 0) (vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly =
      C ((N.factorial : ℝ) * ((N + 1).factorial : ℝ) /
          ((Nat.doubleFactorial (2 * N + 1) : ℝ) ^ 2) * α₁ ^ (2 * N + 1)) *
        (Polynomial.derivative (Polynomial.legendre (N + 1))).comp (C α₁⁻¹ * (X - C vrm)) *
        (Polynomial.legendre (N + 1)).comp (C α₁⁻¹ * (X - C vrm)) *
        ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) := by
  rw [charpoly_haswmeMatrix_NN hN, charpoly_A2Mat N hα, charpoly_A3Mat N vrm hα]
  have hcomp :
      (C (α₁ ^ N * (Polynomial.derivative (Polynomial.legendre (N + 1))).leadingCoeff⁻¹) *
          (Polynomial.derivative (Polynomial.legendre (N + 1))).comp (C α₁⁻¹ * X)).comp
          (X - C vrm) =
        C (α₁ ^ N * (Polynomial.derivative (Polynomial.legendre (N + 1))).leadingCoeff⁻¹) *
          (Polynomial.derivative (Polynomial.legendre (N + 1))).comp (C α₁⁻¹ * (X - C vrm)) := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.X_comp]
  rw [hcomp, leadingCoeff_derivative_legendre_eq N, leadingCoeff_legendre_succ_eq N]
  have hcoeff :
      (α₁ ^ N * ((Nat.doubleFactorial (2 * N + 1) : ℝ) / (N.factorial : ℝ))⁻¹) *
          (α₁ ^ (N + 1) *
            ((Nat.doubleFactorial (2 * N + 1) : ℝ) / ((N + 1).factorial : ℝ))⁻¹) =
        (N.factorial : ℝ) * ((N + 1).factorial : ℝ) /
            ((Nat.doubleFactorial (2 * N + 1) : ℝ) ^ 2) * α₁ ^ (2 * N + 1) := by
    rw [show 2 * N + 1 = N + (N + 1) by omega, pow_add, inv_div, inv_div]
    simp only [div_eq_mul_inv]
    rw [← inv_pow]
    ring
  have hC :
      C ((N.factorial : ℝ) * ((N + 1).factorial : ℝ) /
          ((Nat.doubleFactorial (2 * N + 1) : ℝ) ^ 2) * α₁ ^ (2 * N + 1)) =
        C (α₁ ^ N * ((Nat.doubleFactorial (2 * N + 1) : ℝ) / (N.factorial : ℝ))⁻¹) *
          C (α₁ ^ (N + 1) *
            ((Nat.doubleFactorial (2 * N + 1) : ℝ) / ((N + 1).factorial : ℝ))⁻¹) := by
    rw [← hcoeff, C_mul]
  rw [hC]
  ring

/-- Pointwise evaluation at `lam : ℝ` of the Legendre-polynomial factorization of
`(haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly` (`1 ≤ N`, `α₁ ≠ 0`), matching
`\eqref{NNcharpol_Bauerle}` in `HASWME.tex:494`. -/
theorem charpoly_haswmeMatrix_NN_legendre_eval {N : ℕ} (hN : 1 ≤ N) (h g vrm : ℝ) {α₁ : ℝ}
    (hα : α₁ ≠ 0) (vθm γ₁ lam : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.eval lam =
      (N.factorial : ℝ) * ((N + 1).factorial : ℝ) /
          ((Nat.doubleFactorial (2 * N + 1) : ℝ) ^ 2) * α₁ ^ (2 * N + 1) *
        (Polynomial.derivative (Polynomial.legendre (N + 1))).eval ((lam - vrm) / α₁) *
        (Polynomial.legendre (N + 1)).eval ((lam - vrm) / α₁) *
        ((lam - vrm) ^ 2 - g * h - α₁ ^ 2) := by
  rw [charpoly_haswmeMatrix_NN_legendre hN h g vrm hα vθm γ₁]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]
  rw [show α₁⁻¹ * (lam - vrm) = (lam - vrm) / α₁ by rw [div_eq_mul_inv, mul_comm]]
  ring

/-- Exact characteristic polynomial of `haswmeMatrix 0 0` (`N = 0`, where `α₁` is absent). -/
theorem charpoly_haswmeMatrix_NN_zero (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix 0 0 h g vrm α₁ vθm γ₁).charpoly =
      (X - C vrm) * ((X - C vrm) ^ 2 - C (g * h)) :=
  charpoly_haswmeMatrix_zero h g vrm α₁ vθm γ₁

private lemma charpoly_sub_sq_eq_prod_of_nonneg' (vrm c : ℝ) (hc : 0 ≤ c) :
    (X - C vrm) ^ 2 - C c =
      (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  calc (X - C vrm) ^ 2 - C c
      = (X - C vrm) ^ 2 - C (Real.sqrt c ^ 2) := by rw [hsq]
    _ = (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
        simp only [map_add, map_sub, map_pow]
        ring

/-- Splitting over `ℝ` of the characteristic polynomial of `haswmeMatrix N N` for `1 ≤ N` whenever
`0 ≤ g * h + α₁ ^ 2` (Theorems `theorem:eigenvaluesNN_Verbiest` and `22OrderCharPol`,
`HASWME.tex:450-505`). -/
theorem haswmeMatrix_NN_charpoly_splits {N : ℕ} (hN : 1 ≤ N) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.Splits := by
  rw [charpoly_haswmeMatrix_NN hN, ← charpoly_hswme1DMatrix hN]
  exact (hswme1DMatrix_charpoly_splits hN hpos vrm).mul (A3Mat_charpoly_splits N vrm α₁)

private lemma derivative_legendre_succ_ne_zero'' (N : ℕ) :
    Polynomial.derivative (Polynomial.legendre (N + 1)) ≠ 0 := by
  intro h0
  have h1 := charpoly_A2Mat_unit N
  rw [h0, mul_zero] at h1
  exact (Matrix.charpoly_monic _).ne_zero h1

/-- Exact real eigenvalue characterization of `haswmeMatrix N N` for `1 ≤ N` and
`0 ≤ g * h + α₁ ^ 2` (`theorem:eigenvaluesNN_Verbiest` at `HASWME.tex:450-459` and
`22OrderCharPol` at `HASWME.tex:496-505`): the eigenvalues are `vrm ± √(g h + α₁²)`,
`vrm + b * α₁` (`P'_{N+1}(b) = 0`), and `vrm + s * α₁` (`P_{N+1}(s) = 0`). -/
theorem spectrum_haswmeMatrix_NN {N : ℕ} (hN : 1 ≤ N) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ μ : ℝ) :
    μ ∈ spectrum ℝ (haswmeMatrix N N h g vrm α₁ vθm γ₁) ↔
      μ = vrm + Real.sqrt (g * h + α₁ ^ 2) ∨
        μ = vrm - Real.sqrt (g * h + α₁ ^ 2) ∨
        (∃ b : ℝ, (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot b ∧
          |b| < 1 ∧ μ = vrm + b * α₁) ∨
        (∃ s : ℝ, (Polynomial.legendre (N + 1)).IsRoot s ∧
          |s| < 1 ∧ μ = vrm + s * α₁) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_haswmeMatrix_NN hN,
    charpoly_sub_sq_eq_prod_of_nonneg' vrm (g * h + α₁ ^ 2) hpos,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [or_assoc]
  have hx1 : (X - C (vrm + Real.sqrt (g * h + α₁ ^ 2))).eval μ = 0 ↔
      μ = vrm + Real.sqrt (g * h + α₁ ^ 2) := by simp [sub_eq_zero]
  have hx2 : (X - C (vrm - Real.sqrt (g * h + α₁ ^ 2))).eval μ = 0 ↔
      μ = vrm - Real.sqrt (g * h + α₁ ^ 2) := by simp [sub_eq_zero]
  have hcomp : ((A2Mat N α₁).charpoly.comp (X - C vrm)).eval μ = 0 ↔
      ∃ b : ℝ, (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot b ∧
        |b| < 1 ∧ μ = vrm + b * α₁ := by
    have hr : ((A2Mat N α₁).charpoly.comp (X - C vrm)).eval μ = 0 ↔
        μ - vrm ∈ (A2Mat N α₁).charpoly.roots := by
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        ← Polynomial.IsRoot,
        ← Polynomial.mem_roots (Matrix.charpoly_monic (A2Mat N α₁)).ne_zero]
    rw [hr, roots_charpoly_A2Mat N α₁, Multiset.mem_map]
    constructor
    · rintro ⟨b, hb, hba⟩
      have hbr : (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot b :=
        (Polynomial.mem_roots (derivative_legendre_succ_ne_zero'' N)).mp hb
      exact ⟨b, hbr, abs_lt_one_of_isRoot_derivative_legendre hbr, by linarith⟩
    · rintro ⟨b, hbr, -, hμ⟩
      exact ⟨b, (Polynomial.mem_roots (derivative_legendre_succ_ne_zero'' N)).mpr hbr,
        by linarith⟩
  have ha3 : (A3Mat N vrm α₁).charpoly.eval μ = 0 ↔
      ∃ s : ℝ, (Polynomial.legendre (N + 1)).IsRoot s ∧ |s| < 1 ∧ μ = vrm + s * α₁ := by
    have hr : (A3Mat N vrm α₁).charpoly.eval μ = 0 ↔
        μ ∈ (A3Mat N vrm α₁).charpoly.roots := by
      rw [← Polynomial.IsRoot,
        ← Polynomial.mem_roots (Matrix.charpoly_monic (A3Mat N vrm α₁)).ne_zero]
    rw [hr, roots_charpoly_A3Mat N vrm α₁, Multiset.mem_map]
    constructor
    · rintro ⟨s, hs, hsa⟩
      have hsr : (Polynomial.legendre (N + 1)).IsRoot s :=
        (Polynomial.mem_roots (Polynomial.legendre_ne_zero (N + 1))).mp hs
      exact ⟨s, hsr, abs_lt_one_of_isRoot_legendre hsr, hsa.symm⟩
    · rintro ⟨s, hsr, -, hμ⟩
      exact ⟨s, (Polynomial.mem_roots (Polynomial.legendre_ne_zero (N + 1))).mpr hsr, hμ.symm⟩
  rw [hx1, hx2, hcomp, ha3]

/-- Strictly monotone parameterization of all `N` Legendre-derivative shift parameters `b` and all
`N + 1` Legendre shift parameters `s` in `(-1, 1)` generating the real spectrum of
`haswmeMatrix N N` (`1 ≤ N`, `0 ≤ g * h + α₁ ^ 2`; Theorems `theorem:eigenvaluesNN_Verbiest` and
`22OrderCharPol`, `HASWME.tex:450-505`), together with Rolle interlacing `s j < b j < s (j + 1)`. -/
theorem spectrum_haswmeMatrix_NN_exists_strictMono {N : ℕ} (hN : 1 ≤ N) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ : ℝ) :
    ∃ (b : Fin N → ℝ) (s : Fin (N + 1) → ℝ),
      StrictMono b ∧ StrictMono s ∧
      (∀ i : Fin N, (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot (b i) ∧
        b i ∈ Set.Ioo (-1) 1) ∧
      (∀ j : Fin (N + 1), (Polynomial.legendre (N + 1)).IsRoot (s j) ∧
        s j ∈ Set.Ioo (-1) 1) ∧
      (∀ i : Fin N, s i.castSucc < b i ∧ b i < s i.succ) ∧
      spectrum ℝ (haswmeMatrix N N h g vrm α₁ vθm γ₁) =
        {vrm + Real.sqrt (g * h + α₁ ^ 2), vrm - Real.sqrt (g * h + α₁ ^ 2)} ∪
          Set.range (fun i ↦ vrm + b i * α₁) ∪
          Set.range (fun j ↦ vrm + s j * α₁) := by
  obtain ⟨s, b, hs_mono, hb_mono, hs_root, hb_root, hinter, hs_range, hb_range⟩ :=
    interlace_roots_legendre_derivative N
  refine ⟨b, s, hb_mono, hs_mono, hb_root, hs_root, hinter, ?_⟩
  ext μ
  rw [spectrum_haswmeMatrix_NN hN hpos]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
  · constructor
    · rintro ⟨x, hx, -, rfl⟩
      have hx_mem : x ∈ Set.range b := by rw [hb_range]; exact hx
      obtain ⟨i, rfl⟩ := hx_mem
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨b i, (hb_root i).1, abs_lt.mpr (hb_root i).2, rfl⟩
  · constructor
    · rintro ⟨y, hy, -, rfl⟩
      have hy_mem : y ∈ Set.range s := by rw [hs_range]; exact hy
      obtain ⟨j, rfl⟩ := hy_mem
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨s j, (hs_root j).1, abs_lt.mpr (hs_root j).2, rfl⟩

end CharpolyAndSpectrumNN

end Papers.arxiv_2302_07952
