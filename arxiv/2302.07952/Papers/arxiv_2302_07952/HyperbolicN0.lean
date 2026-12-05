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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2302_07952.LegendreSpectral
public import Papers.arxiv_2302_07952.SystemMatrices

import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# 1D HSWME Submatrix and `(Nr, 0)` HASWME Spectral Theory

Formalizes in Lean under standard Lean axioms the 1D HSWME upper-left block `hswme1DMatrix`
($\boldsymbol{A}^{(N,N)}$ in Theorem `NNOrderTheoremMatrixForm`,
`axisymmetric/HASWME.tex:345-355` and `434-437`,
`arXiv:2302.07952v2`) and the `(Nr, 0)` angular-mean (`Nt = 0`) specialization of the general
`(Nr, Nt)` HASWME system (`HASWME.tex:520-532`):

1. **1D HSWME block and analytical `(Nr, 0)` matrix form**: Defines the `(Nr + 2) × (Nr + 2)`
   1D HSWME submatrix `hswme1DMatrix` ($\boldsymbol{A}^{(N_r, N_r)}$) and the block index
   equivalence `blockSplitEquiv`, proves the explicit entrywise formula
   `haswmeMatrix_N0_apply_eq` for all `Nr : ℕ`, shows `aswmeMatrix 1 0` equals its linearization
   `haswmeMatrix 1 0`, and decomposes `haswmeMatrix Nr 0` into block lower-triangular form
   `haswmeMatrix_N0_eq_fromBlocks`.
2. **Exact characteristic polynomials**: Derives `charpoly_hswme1DMatrix` (`1 ≤ Nr`),
   `charpoly_hswme1DMatrix_zero` (`Nr = 0`), `charpoly_haswmeMatrix_N0` (`1 ≤ Nr`), and
   `charpoly_haswmeMatrix_zero` (`Nr = 0`), explicitly exhibiting the decoupled angular eigenvalue
   factor `(X - C vrm)` and the 1D HSWME factor.
3. **Real eigenvalues and spectral separation**: Proves characteristic-polynomial splitting over
   `ℝ`, characterizes `spectrum ℝ (haswmeMatrix Nr 0 ...)` as `insert vrm` of the 1D HSWME
   spectrum, and establishes the explicit real eigenvalue list with `Nr` strictly ordered
   Legendre-derivative roots in `(-1, 1)`.
4. **Global hyperbolicity for all orders `Nr` and multiplicity of `vrm`**: Proves
   `hswme1DMatrix_isDiagonalizable` and lifts eigenbases to `haswmeMatrix Nr 0`, establishing
   global hyperbolicity for ALL `1 ≤ Nr` (both even and odd) when `0 ≤ g * h` and `α₁ ≠ 0`, as
   well as for all `Nr` when `0 < g * h` (including `α₁ = 0` and `Nr = 0`), proves
   algebraic and geometric multiplicity `2` of `vrm` when `Odd Nr`, and exhibits the
   Jordan-nilpotent obstruction showing that `g * h = 0 ∧ α₁ = 0` fails diagonalizability.

## Main declarations

* `hswme1DMatrix`, `blockSplitEquiv`, `haswmeMatrix_N0_apply_eq`, `aswmeMatrix_one_zero_eq_haswme`,
  `haswmeMatrix_N0_eq_fromBlocks`.
* `charpoly_hswme1DMatrix`, `charpoly_hswme1DMatrix_zero`, `charpoly_haswmeMatrix_N0`,
  `charpoly_haswmeMatrix_zero`.
* `hswme1DMatrix_charpoly_splits`, `haswmeMatrix_N0_charpoly_splits`,
  `haswmeMatrix_zero_charpoly_splits`, `spectrum_haswmeMatrix_N0_eq_insert`,
  `spectrum_haswmeMatrix_N0`, `spectrum_haswmeMatrix_N0_exists_strictMono`,
  `spectrum_haswmeMatrix_zero`.
* `hswme1DMatrix_isDiagonalizable`, `haswmeMatrix_N0_isDiagonalizable_of_alpha_ne_zero`,
  `haswmeMatrix_N0_isDiagonalizable_of_pos`, `haswmeMatrix_N0_isDiagonalizable`,
  `haswmeMatrix_N0_isDiagonalizable_iff`, `haswmeMatrix_N0_not_isDiagonalizable_alpha_zero`,
  `isRoot_zero_derivative_legendre_of_odd`, `not_isRoot_zero_derivative_legendre_of_even`,
  `rootMultiplicity_vrm_haswmeMatrix_N0_of_odd`,
  `finrank_eigenspace_vrm_haswmeMatrix_N0_of_odd`, `aswmeMatrix_one_zero_isDiagonalizable`.

## Source correspondence

* `axisymmetric/HASWME.tex` (Section 3.1: 1D HSWME upper-left
  block $\boldsymbol{A}^{(N, N)}$ in Theorem `NNOrderTheoremMatrixForm` at lines 345–355 and
  Theorem `NNOrderCharPol_Verbiest` at lines 434–437; `(Nr, 0)` specialization of general
  `(Nr, Nt)` HASWME at lines 520–532).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open Matrix Polynomial
open scoped BigOperators Matrix

/-! ### 1. The 1D HSWME submatrix and block decomposition of `haswmeMatrix Nr 0` -/

section MatrixFormAndBlocks

/-- The `(Nr + 2) × (Nr + 2)` 1D hyperbolic shallow water moment system matrix `A_1^{(Nr, 0)}`
corresponding to the radial variables `(h, h v_{r,m}, h α_1, ..., h α_{Nr})`. -/
def hswme1DMatrix (Nr : ℕ) (h g vrm α₁ : ℝ) :
    Matrix (Fin (Nr + 2)) (Fin (Nr + 2)) ℝ :=
  Matrix.of fun row col ↦
    if row.1 = 0 then if col.1 = 1 then 1 else 0
    else if row.1 = 1 then
      if col.1 = 0 then g * h - vrm ^ 2 - (if 1 ≤ Nr then α₁ ^ 2 / 3 else 0)
      else if col.1 = 1 then 2 * vrm
      else if col.1 = 2 then 2 * α₁ / 3
      else 0
    else if col.1 = 0 then
      if row.1 - 1 = 1 then -2 * vrm * α₁ else if row.1 - 1 = 2 then -2 * α₁ ^ 2 / 3 else 0
    else if col.1 = 1 then if row.1 - 1 = 1 then 2 * α₁ else 0
    else if row.1 = col.1 then vrm
    else if row.1 + 1 = col.1 then
      (((row.1 - 1 : ℕ) : ℝ) + 2) / (2 * ((row.1 - 1 : ℕ) : ℝ) + 3) * α₁
    else if row.1 = col.1 + 1 then
      (((row.1 - 1 : ℕ) : ℝ) - 1) / (2 * ((row.1 - 1 : ℕ) : ℝ) - 1) * α₁
    else 0

/-- Definitional unfolding of `hswme1DMatrix`. -/
theorem hswme1DMatrix_def (Nr : ℕ) (h g vrm α₁ : ℝ) :
    hswme1DMatrix Nr h g vrm α₁ =
      Matrix.of fun row col ↦
        if row.1 = 0 then if col.1 = 1 then 1 else 0
        else if row.1 = 1 then
          if col.1 = 0 then g * h - vrm ^ 2 - (if 1 ≤ Nr then α₁ ^ 2 / 3 else 0)
          else if col.1 = 1 then 2 * vrm
          else if col.1 = 2 then 2 * α₁ / 3
          else 0
        else if col.1 = 0 then
          if row.1 - 1 = 1 then -2 * vrm * α₁ else if row.1 - 1 = 2 then -2 * α₁ ^ 2 / 3 else 0
        else if col.1 = 1 then if row.1 - 1 = 1 then 2 * α₁ else 0
        else if row.1 = col.1 then vrm
        else if row.1 + 1 = col.1 then
          (((row.1 - 1 : ℕ) : ℝ) + 2) / (2 * ((row.1 - 1 : ℕ) : ℝ) + 3) * α₁
        else if row.1 = col.1 + 1 then
          (((row.1 - 1 : ℕ) : ℝ) - 1) / (2 * ((row.1 - 1 : ℕ) : ℝ) - 1) * α₁
        else 0 := rfl

/-- Entrywise evaluation of `hswme1DMatrix`. -/
@[simp, grind =]
theorem hswme1DMatrix_apply (Nr : ℕ) (h g vrm α₁ : ℝ) (row col : Fin (Nr + 2)) :
    hswme1DMatrix Nr h g vrm α₁ row col =
      if row.1 = 0 then if col.1 = 1 then 1 else 0
      else if row.1 = 1 then
        if col.1 = 0 then g * h - vrm ^ 2 - (if 1 ≤ Nr then α₁ ^ 2 / 3 else 0)
        else if col.1 = 1 then 2 * vrm
        else if col.1 = 2 then 2 * α₁ / 3
        else 0
      else if col.1 = 0 then
        if row.1 - 1 = 1 then -2 * vrm * α₁ else if row.1 - 1 = 2 then -2 * α₁ ^ 2 / 3 else 0
      else if col.1 = 1 then if row.1 - 1 = 1 then 2 * α₁ else 0
      else if row.1 = col.1 then vrm
      else if row.1 + 1 = col.1 then
        (((row.1 - 1 : ℕ) : ℝ) + 2) / (2 * ((row.1 - 1 : ℕ) : ℝ) + 3) * α₁
      else if row.1 = col.1 + 1 then
        (((row.1 - 1 : ℕ) : ℝ) - 1) / (2 * ((row.1 - 1 : ℕ) : ℝ) - 1) * α₁
      else 0 := rfl

/-- Block index equivalence splitting `Fin (Nr + Nt + 3)` into the `(Nr + 2)` radial variables
and the `(Nt + 1)` angular variables. -/
def blockSplitEquiv (Nr Nt : ℕ) : Fin (Nr + 2) ⊕ Fin (Nt + 1) ≃ Fin (Nr + Nt + 3) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional unfolding of `blockSplitEquiv`. -/
theorem blockSplitEquiv_def (Nr Nt : ℕ) :
    blockSplitEquiv Nr Nt = finSumFinEquiv.trans (finCongr (by omega)) := rfl

/-- Evaluation of `blockSplitEquiv` on the radial block `Sum.inl`. -/
@[simp, grind =]
theorem blockSplitEquiv_inl (Nr Nt : ℕ) (i : Fin (Nr + 2)) :
    blockSplitEquiv Nr Nt (Sum.inl i) = ⟨i.1, by omega⟩ := rfl

/-- Evaluation of `blockSplitEquiv` on the angular block `Sum.inr`. -/
@[simp, grind =]
theorem blockSplitEquiv_inr (Nr Nt : ℕ) (j : Fin (Nt + 1)) :
    blockSplitEquiv Nr Nt (Sum.inr j) = ⟨Nr + 2 + j.1, by omega⟩ := rfl

private lemma sum_Icc_single_one_mul (N : ℕ) (f : ℕ → ℝ) (α₁ : ℝ) :
    (∑ j ∈ Finset.Icc 1 N, f j * (if j = 1 then α₁ else 0)) = if 1 ≤ N then f 1 * α₁ else 0 := by
  by_cases hN : 1 ≤ N
  · rw [ite_eq_left hN, Finset.sum_eq_single 1
      (fun j _ hj ↦ by rw [ite_eq_right hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h), ite_eq_left rfl]
  · rw [ite_eq_right hN]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      omega

private lemma sum_Icc_single_one_sq_div (N : ℕ) (α₁ : ℝ) :
    (∑ j ∈ Finset.Icc 1 N, (if j = 1 then α₁ else 0) ^ 2 / (2 * (j : ℝ) + 1)) =
      if 1 ≤ N then α₁ ^ 2 / 3 else 0 := by
  by_cases hN : 1 ≤ N
  · rw [ite_eq_left hN, Finset.sum_eq_single 1
      (fun j _ hj ↦ by rw [ite_eq_right hj]; ring)
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h), ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right hN]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      omega

private lemma double_sum_coeffA_single_one (N i : ℕ) (hi : 1 ≤ i) (α₁ : ℝ) :
    (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        coeffA i j k * (if j = 1 then α₁ else 0) * (if k = 1 then α₁ else 0)) =
      if 1 ≤ N ∧ i = 2 then 2 * α₁ ^ 2 / 3 else 0 := by
  by_cases hN : 1 ≤ N
  · have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    rw [Finset.sum_eq_single 1
      (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right hj, mul_zero, zero_mul])
      (fun h ↦ absurd h1 h)]
    rw [Finset.sum_eq_single 1
      (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero])
      (fun h ↦ absurd h1 h)]
    simp only [↓reduceIte, hN, true_and]
    rw [coeffA_eq_one_right, ite_eq_right (by omega)]
    by_cases hi2 : i = 2
    · subst hi2
      simp only [↓reduceIte]
      norm_num
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hi2, zero_mul, zero_mul]
  · rw [ite_eq_right (fun h ↦ hN h.1)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      omega

private lemma sum_coeffA_pair_single_one (N i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (α₁ : ℝ) :
    (∑ k ∈ Finset.Icc 1 N, (coeffA i j k + coeffA i k j) * (if k = 1 then α₁ else 0)) +
        (∑ k ∈ Finset.Icc 1 N, coeffB i j k * (if k = 1 then α₁ else 0)) =
      if 1 ≤ N then
        if j = i + 1 then ((i : ℝ) + 2) / (2 * (i : ℝ) + 3) * α₁
        else if j + 1 = i then ((i : ℝ) - 1) / (2 * (i : ℝ) - 1) * α₁
        else 0
      else 0 := by
  by_cases hN : 1 ≤ N
  · have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    rw [ite_eq_left hN,
      Finset.sum_eq_single 1 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (fun h ↦ absurd h1 h),
      Finset.sum_eq_single 1 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero]) (fun h ↦ absurd h1 h)]
    simp only [↓reduceIte]
    rw [coeffA_symm_right i 1 j, coeffA_eq_one_right, coeffB_eq_one_right i hj]
    by_cases h1j : j = i + 1
    · subst h1j
      simp only [↓reduceIte]
      have hden : 2 * (i : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hden]
      ring
    · by_cases h2j : j + 1 = i
      · have hij : i = j + 1 := h2j.symm
        subst hij
        simp only [h1j, ↓reduceIte]
        have hden : 2 * ((j + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
          have : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
          push_cast; linarith
        field_simp [hden]
        ring
      · simp [h1j, h2j]
  · rw [ite_eq_right hN]
    have hz1 : (∑ k ∈ Finset.Icc 1 N,
        (coeffA i j k + coeffA i k j) * (if k = 1 then α₁ else 0)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega
    have hz2 : (∑ k ∈ Finset.Icc 1 N, coeffB i j k * (if k = 1 then α₁ else 0)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega
    rw [hz1, hz2, add_zero]

/-- Explicit entrywise matrix form of the `(Nr, 0)` HASWME system matrix `haswmeMatrix Nr 0`
for every `Nr : ℕ` (giving the explicit `(Nr + 3) × (Nr + 3)` matrix when `1 ≤ Nr` and the
axisymmetric shallow water system matrix when `Nr = 0`). -/
theorem haswmeMatrix_N0_apply_eq (Nr : ℕ) (h g vrm α₁ vθm γ₁ : ℝ)
    (row col : Fin (Nr + 0 + 3)) :
    haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁ row col =
      if row.1 = 0 then if col.1 = 1 then 1 else 0
      else if row.1 = 1 then
        if col.1 = 0 then g * h - vrm ^ 2 - (if 1 ≤ Nr then α₁ ^ 2 / 3 else 0)
        else if col.1 = 1 then 2 * vrm
        else if col.1 = 2 ∧ 1 ≤ Nr then 2 * α₁ / 3
        else 0
      else if row.1 ≤ Nr + 1 then
        let i := row.1 - 1
        if col.1 = 0 then if i = 1 then -2 * vrm * α₁ else if i = 2 then -2 * α₁ ^ 2 / 3 else 0
        else if col.1 = 1 then if i = 1 then 2 * α₁ else 0
        else if col.1 ≤ Nr + 1 then
          if row.1 = col.1 then vrm
          else if row.1 + 1 = col.1 then ((i : ℝ) + 2) / (2 * (i : ℝ) + 3) * α₁
          else if row.1 = col.1 + 1 then ((i : ℝ) - 1) / (2 * (i : ℝ) - 1) * α₁
          else 0
        else 0
      else
        if col.1 = 0 then -vrm * vθm
        else if col.1 = 1 then vθm
        else if col.1 = Nr + 2 then vrm
        else 0 := by
  simp only [haswmeMatrix_apply, aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]
  by_cases hr0 : row.1 = 0
  · simp [hr0]
  · by_cases hr1 : row.1 = 1
    · have hrnot : row.1 ≠ Nr + 2 := by omega
      simp only [hr1, show ¬ (1 : ℕ) = 0 by omega,
        iff_false_intro (by omega : (1 : ℕ) ≠ Nr + 2), ↓reduceIte]
      by_cases hc0 : col.1 = 0
      · simp only [hc0, ↓reduceIte, sum_Icc_single_one_sq_div]
        by_cases hNr : 1 ≤ Nr
        · simp [hNr]
        · simp [hNr]
      · by_cases hc1 : col.1 = 1
        · simp [hc1]
        · by_cases hcNr : col.1 ≤ Nr + 1
          · by_cases hc2 : col.1 = 2
            · have hNr : 1 ≤ Nr := by omega
              simp [hc2, show 2 ≤ Nr + 1 by omega, hNr]
              ring
            · have hne1 : col.1 - 1 ≠ 1 := by omega
              simp [hc0, hc1, hcNr, hc2, hne1]
          · simp [hc0, hc1, hcNr, show ¬ (col.1 = 2 ∧ 1 ≤ Nr) by omega]
    · by_cases hrNr : row.1 ≤ Nr + 1
      · have hNr : 1 ≤ Nr := by omega
        have hi1 : 1 ≤ row.1 - 1 := by omega
        have hrnot : row.1 ≠ Nr + 2 := by omega
        simp only [hr0, hr1, hrNr, show row.1 = Nr + 2 ↔ False by simp [hrnot], or_self,
          ↓reduceIte]
        by_cases hc0 : col.1 = 0
        · simp only [hc0, show ¬ (2 : ℕ) ≤ 0 by omega, false_and, ↓reduceIte, sub_zero,
            double_sum_coeffA_single_one Nr (row.1 - 1) hi1 α₁, hNr, true_and]
          by_cases h1 : row.1 - 1 = 1
          · simp [h1]
          · by_cases h2 : row.1 - 1 = 2
            · simp [h2]; ring
            · simp [h1, h2]
        · by_cases hc1 : col.1 = 1
          · simp only [hc1, show ¬ (2 : ℕ) ≤ 1 by omega, false_and, ↓reduceIte, sub_zero]
            by_cases h1 : row.1 - 1 = 1 <;> simp [h1]
          · by_cases hcNr : col.1 ≤ Nr + 1
            · have hc2 : 2 ≤ col.1 := by omega
              have hr2 : 2 ≤ row.1 := by omega
              have hj1 : 1 ≤ col.1 - 1 := by omega
              simp only [hc0, hc1, hcNr, hc2, true_and, ↓reduceIte]
              have hsum := sum_coeffA_pair_single_one Nr (row.1 - 1) (col.1 - 1) hi1 hj1 α₁
              rw [ite_eq_left hNr] at hsum
              have hrew :
                  ((if row.1 - 1 = col.1 - 1 then 2 * vrm else 0) +
                    ∑ k ∈ Finset.Icc 1 Nr,
                      (coeffA (row.1 - 1) (col.1 - 1) k + coeffA (row.1 - 1) k (col.1 - 1)) *
                        (if k = 1 then α₁ else 0)) -
                    ((if row.1 - 1 = col.1 - 1 then vrm else 0) -
                      ∑ k ∈ Finset.Icc 1 Nr,
                        coeffB (row.1 - 1) (col.1 - 1) k * (if k = 1 then α₁ else 0)) =
                  (if row.1 = col.1 then vrm else 0) +
                    ((∑ k ∈ Finset.Icc 1 Nr,
                        (coeffA (row.1 - 1) (col.1 - 1) k + coeffA (row.1 - 1) k (col.1 - 1)) *
                          (if k = 1 then α₁ else 0)) +
                      (∑ k ∈ Finset.Icc 1 Nr,
                        coeffB (row.1 - 1) (col.1 - 1) k * (if k = 1 then α₁ else 0))) := by
                have hiff : row.1 - 1 = col.1 - 1 ↔ row.1 = col.1 := by omega
                by_cases hrc : row.1 = col.1
                · simp only [hrc, ↓reduceIte]; ring
                · simp only [hrc, mt hiff.mp hrc, ↓reduceIte]; ring
              rw [hrew, hsum]
              have hiff1 : col.1 - 1 = row.1 - 1 + 1 ↔ row.1 + 1 = col.1 := by omega
              have hiff2 : col.1 - 1 + 1 = row.1 - 1 ↔ row.1 = col.1 + 1 := by omega
              by_cases heq : row.1 = col.1
              · simp only [heq, ↓reduceIte, show ¬ col.1 - 1 = col.1 - 1 + 1 by omega,
                  show ¬ col.1 - 1 + 1 = col.1 - 1 by omega, add_zero]
              · by_cases h1 : row.1 + 1 = col.1
                · simp only [heq, h1, hiff1.mpr h1, ↓reduceIte, zero_add]
                · by_cases h2 : row.1 = col.1 + 1
                  · simp only [heq, h1, hiff2.mpr h2,
                      show ¬ col.1 - 1 = row.1 - 1 + 1 by omega, ↓reduceIte, zero_add]
                    simp only [h2, ↓reduceIte]
                  · simp only [heq, h1, h2, mt hiff1.mp h1, mt hiff2.mp h2, ↓reduceIte, add_zero]
            · simp [hc0, hc1, hcNr]
      · have hrVt : row.1 = Nr + 2 := by have := row.isLt; omega
        simp only [hrVt, ↓reduceIte, or_true, sub_zero, Nat.min_zero,
          Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
        by_cases hc0 : col.1 = 0
        · simp [hc0]
        · by_cases hc1 : col.1 = 1
          · simp [hc1]
          · by_cases hcNr : col.1 ≤ Nr + 1
            · have hnot : ¬ col.1 - 1 ≤ 0 := by omega
              have hcVt : col.1 ≠ Nr + 2 := by omega
              simp [hc0, hc1, hcNr, hnot, hcVt]
            · have hcVt : col.1 = Nr + 2 := by have := col.isLt; omega
              simp [hcVt]

/-- The `(1, 0)` ASWME system matrix already coincides with its linear-deviation regularization
`haswmeMatrix 1 0`. -/
theorem aswmeMatrix_one_zero_eq_haswme (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    aswmeMatrix 1 0 h g vrm α vθm γ = haswmeMatrix 1 0 h g vrm (α 1) vθm (γ 1) := by
  ext row col
  simp only [haswmeMatrix_apply, aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]
  have hrlt : row.1 < 4 := row.isLt
  have hclt : col.1 < 4 := col.isLt
  have hIcc1 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.Icc 1 1, f j) = f 1 := fun f ↦ by simp
  have hIcc0 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.Icc 1 0, f j) = 0 := fun f ↦
    Finset.sum_eq_zero fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega
  rcases eq_or_ne row.1 0 with hr0 | hr0
  · simp [hr0]
  · rcases eq_or_ne row.1 1 with hr1 | hr1
    · simp only [hr1, ↓reduceIte, hIcc1]
      rcases eq_or_ne col.1 0 with hc0 | hc0
      · simp [hc0]
      · rcases eq_or_ne col.1 1 with hc1 | hc1
        · simp [hc1]
        · by_cases hc2 : col.1 ≤ 2
          · have hc_eq : col.1 = 2 := by omega
            simp [hc_eq]
          · simp [hc0, hc1, hc2]
    · by_cases hr2 : row.1 ≤ 2
      · have hr_eq : row.1 = 2 := by omega
        simp only [hr_eq, ↓reduceIte, hIcc1]
        rcases eq_or_ne col.1 0 with hc0 | hc0
        · simp [hc0]
        · rcases eq_or_ne col.1 1 with hc1 | hc1
          · simp [hc1]
          · by_cases hc2 : col.1 ≤ 2
            · have hc_eq : col.1 = 2 := by omega
              simp [hc_eq]
            · simp [hc0, hc1, hc2]
      · have hr3 : row.1 = 3 := by omega
        simp only [hr3, ↓reduceIte, Nat.min_zero, hIcc0]
        rcases eq_or_ne col.1 0 with hc0 | hc0
        · simp [hc0]
        · rcases eq_or_ne col.1 1 with hc1 | hc1
          · simp [hc1]
          · by_cases hc2 : col.1 ≤ 2
            · have hc_eq : col.1 = 2 := by omega
              simp [hc_eq]
            · have hc3 : col.1 = 3 := by omega
              simp [hc3]

/-- Block lower-triangular decomposition of `haswmeMatrix Nr 0` into `hswme1DMatrix Nr` in the
upper-left `(Nr + 2) × (Nr + 2)` block, zero in the upper-right `(Nr + 2) × 1` block, and
`vrm` in the `1 × 1` angular block. -/
theorem haswmeMatrix_N0_eq_fromBlocks (Nr : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr 0) (blockSplitEquiv Nr 0) =
      Matrix.fromBlocks
        (hswme1DMatrix Nr h g vrm α₁)
        0
        (Matrix.of fun (_ : Fin 1) (col : Fin (Nr + 2)) ↦
          if col.1 = 0 then -vrm * vθm else if col.1 = 1 then vθm else 0)
        (Matrix.diagonal fun _ : Fin 1 ↦ vrm) := by
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, blockSplitEquiv_inl, Matrix.fromBlocks_apply₁₁,
      haswmeMatrix_N0_apply_eq, hswme1DMatrix_apply]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · by_cases hi1 : i.1 = 1
      · simp only [hi1, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega]
        by_cases hj2 : j.1 = 2
        · have hNr : 1 ≤ Nr := by omega
          simp [hj2, hNr]
        · simp [hj2]
      · have hiNr : i.1 ≤ Nr + 1 := by omega
        have hjNr : j.1 ≤ Nr + 1 := by omega
        simp [hi0, hi1, hiNr, hjNr]
  · have hj0 : j.1 = 0 := Fin.ext_iff.mp (Fin.eq_zero j)
    simp only [Matrix.submatrix_apply, blockSplitEquiv_inl, blockSplitEquiv_inr, hj0, add_zero,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact aswmeMatrix_upperRight_zero Nr 0 h g vrm _ vθm _ (by dsimp; omega) (by dsimp; omega)
  · have hi0 : i.1 = 0 := Fin.ext_iff.mp (Fin.eq_zero i)
    simp only [Matrix.submatrix_apply, blockSplitEquiv_inr, blockSplitEquiv_inl, hi0, add_zero,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply, haswmeMatrix_N0_apply_eq]
    have h1 : Nr + 2 ≠ 0 := by omega
    have h2 : Nr + 2 ≠ 1 := by omega
    have h3 : ¬ Nr + 2 ≤ Nr + 1 := by omega
    have h4 : j.1 ≠ Nr + 2 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
  · have hi0 : i = 0 := Fin.eq_zero i
    have hj0 : j = 0 := Fin.eq_zero j
    subst hi0; subst hj0
    simp only [Matrix.submatrix_apply, blockSplitEquiv_inr, Fin.val_zero, add_zero,
      Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, haswmeMatrix_N0_apply_eq]
    have h2 : Nr + 2 ≠ 1 := by omega
    have h3 : ¬ Nr + 2 ≤ Nr + 1 := by omega
    simp [h2, h3]

end MatrixFormAndBlocks

/-! ### 2. Characteristic polynomials of `hswme1DMatrix` and `haswmeMatrix Nr 0` -/

section CharacteristicPolynomials

private lemma charpoly_add_smul_one_comp {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (vrm : ℝ) :
    M.charpoly = (M - vrm • (1 : Matrix n n ℝ)).charpoly.comp (X - C vrm) := by
  have hM : M = (M - vrm • (1 : Matrix n n ℝ)) - Matrix.scalar n (-vrm) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  conv_lhs => rw [hM, Matrix.charpoly_sub_scalar]
  rw [C_neg, ← sub_eq_add_neg]

private lemma charpoly_fin_two_upper (c : ℝ) :
    (!![(0 : ℝ), 1; c, 0]).charpoly = X ^ 2 - C c := by
  rw [Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, map_zero, zero_mul, sub_zero,
    zero_sub, one_mul, map_neg]
  ring

private lemma mul_single_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b i j : Fin n) :
    (M * Matrix.single a b (1 : ℝ)) i j = if b = j then M i a else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a
    (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  by_cases hbj : b = j <;> simp [hbj]

private lemma single_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b i j : Fin n) :
    (Matrix.single a b (1 : ℝ) * M) i j = if i = a then M b j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b
    (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ b) h)]
  by_cases hia : i = a
  · simp [hia]
  · simp [hia, Ne.symm hia]

private lemma single_mul_single_zero {n : ℕ} {a b c d : Fin n} (h : b ≠ c) :
    Matrix.single a b (1 : ℝ) * Matrix.single c d (1 : ℝ) = 0 := by
  ext i j
  rw [single_mul_apply, Matrix.zero_apply]
  split_ifs with h1
  · simp [h.symm]
  · rfl

private lemma charpoly_hswme1DMatrix_sub_vrm {Nr : ℕ} (hNr : 1 ≤ Nr) (h g vrm α₁ : ℝ) :
    (hswme1DMatrix Nr h g vrm α₁ - vrm • (1 : Matrix (Fin (Nr + 2)) (Fin (Nr + 2)) ℝ)).charpoly =
      (X ^ 2 - C (g * h + α₁ ^ 2)) * (A2Mat Nr α₁).charpoly := by
  let M : Matrix (Fin (Nr + 2)) (Fin (Nr + 2)) ℝ :=
    hswme1DMatrix Nr h g vrm α₁ - vrm • (1 : Matrix (Fin (Nr + 2)) (Fin (Nr + 2)) ℝ)
  let i₀ : Fin (Nr + 2) := ⟨0, by omega⟩
  let i₁ : Fin (Nr + 2) := ⟨1, by omega⟩
  let i₂ : Fin (Nr + 2) := ⟨2, by omega⟩
  let P : Matrix (Fin (Nr + 2)) (Fin (Nr + 2)) ℝ :=
    1 + vrm • Matrix.single i₁ i₀ 1 + (2 * α₁) • Matrix.single i₂ i₀ 1
  let Pinv : Matrix (Fin (Nr + 2)) (Fin (Nr + 2)) ℝ :=
    1 - vrm • Matrix.single i₁ i₀ 1 - (2 * α₁) • Matrix.single i₂ i₀ 1
  have h10 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h20 : i₀ ≠ i₂ := by simp [i₀, i₂]
  have hPPinv : P * Pinv = 1 := by
    dsimp [P, Pinv]
    simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      single_mul_single_zero h10, single_mul_single_zero h20, smul_zero]
    abel
  have hPinvP : Pinv * P = 1 := by
    dsimp [P, Pinv]
    simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      single_mul_single_zero h10, single_mul_single_zero h20, smul_zero]
    abel
  let u : GL (Fin (Nr + 2)) ℝ := ⟨Pinv, P, hPinvP, hPPinv⟩
  have hconj : (Pinv * M * P).charpoly = M.charpoly := charpoly_gl_conj u M
  let e : Fin 2 ⊕ Fin Nr ≃ Fin (Nr + 2) := finSumFinEquiv.trans (finCongr (by omega))
  let B : Matrix (Fin 2) (Fin Nr) ℝ :=
    Matrix.of fun (a : Fin 2) (b : Fin Nr) ↦
      if a.1 = 1 ∧ b.1 = 0 then 2 * α₁ / 3 else 0
  have hsub : (Pinv * M * P).submatrix e e =
      Matrix.fromBlocks !![(0 : ℝ), 1; g * h + α₁ ^ 2, 0] B 0 (A2Mat Nr α₁) := by
    have hPM : ∀ i j : Fin (Nr + 2), (Pinv * M * P) i j =
        (M i j + (if j.1 = 0 then vrm * M i i₁ + (2 * α₁) * M i i₂ else 0)) -
          (if i.1 = 1 then vrm * (M i₀ j +
            (if j.1 = 0 then vrm * M i₀ i₁ + (2 * α₁) * M i₀ i₂ else 0)) else 0) -
          (if i.1 = 2 then (2 * α₁) * (M i₀ j +
            (if j.1 = 0 then vrm * M i₀ i₁ + (2 * α₁) * M i₀ i₂ else 0)) else 0) := by
      intro i j
      have hMP : ∀ a b, (M * P) a b =
          M a b + (if b.1 = 0 then vrm * M a i₁ + (2 * α₁) * M a i₂ else 0) := by
        intro a b
        dsimp [P]
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          mul_single_apply, mul_single_apply]
        by_cases hb0 : b.1 = 0
        · have heq : i₀ = b := Fin.ext hb0.symm
          simp [hb0, heq, smul_eq_mul]; ring
        · have hne : i₀ ≠ b := fun h ↦ hb0 (congrArg Fin.val h).symm
          simp [hb0, hne]
      rw [Matrix.mul_assoc Pinv M P]
      dsimp [Pinv]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        single_mul_apply, single_mul_apply, hMP i j, hMP i₀ j]
      by_cases hi1 : i.1 = 1
      · have heq1 : i = i₁ := Fin.ext hi1
        subst heq1
        simp [i₁, i₂, smul_eq_mul]
      · by_cases hi2 : i.1 = 2
        · have heq2 : i = i₂ := Fin.ext hi2
          subst heq2
          simp [i₁, i₂, smul_eq_mul]
        · have hne1 : i ≠ i₁ := fun h ↦ hi1 (congrArg Fin.val h)
          have hne2 : i ≠ i₂ := fun h ↦ hi2 (congrArg Fin.val h)
          simp [hi1, hi2, hne1, hne2]
    have he_inl : ∀ a : Fin 2, e (Sum.inl a) = ⟨a.1, by omega⟩ := fun _ ↦ rfl
    have he_inr : ∀ a : Fin Nr, e (Sum.inr a) = ⟨2 + a.1, by omega⟩ := fun _ ↦ rfl
    have hM_i0 : ∀ j : Fin (Nr + 2),
        M i₀ j + (if j.1 = 0 then vrm * M i₀ i₁ + (2 * α₁) * M i₀ i₂ else 0) =
          if j.1 = 1 then 1 else 0 := by
      intro j
      dsimp [M]
      simp only [Matrix.one_apply, i₀, i₁, i₂, h10, h20, ↓reduceIte, mul_zero, sub_zero, mul_one]
      rcases eq_or_ne j.1 0 with hj0 | hj0
      · have hj : (⟨0, by omega⟩ : Fin (Nr + 2)) = j := Fin.ext hj0.symm
        simp [hj0, hj]
      · have hnj : (0 : Fin (Nr + 2)) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
        simp [hj0, hnj]
    ext (a | a) (b | b)
    · rw [Matrix.submatrix_apply, hPM, he_inl, he_inl, hM_i0]
      fin_cases a <;> fin_cases b
      · dsimp [M, i₁, i₂]
        simp
      · dsimp [M, i₁, i₂]
        simp
      · dsimp [M, i₁, i₂]
        simp [hNr]
        ring
      · dsimp [M, i₁, i₂]
        simp
        ring
    · rw [Matrix.submatrix_apply, hPM, he_inl, he_inr, hM_i0]
      have hb0 : 2 + b.1 ≠ 0 := by omega
      have hb1 : 2 + b.1 ≠ 1 := by omega
      simp only [hb0, hb1, ↓reduceIte, add_zero, mul_zero]
      fin_cases a
      · simp [M, B, hb1]
      · dsimp [M, B]
        have h1ne : (1 : Fin (Nr + 2)) ≠ ⟨2 + b.1, by omega⟩ :=
          fun h ↦ hb1 (congrArg Fin.val h).symm
        simp only [Matrix.one_apply, hb1, h1ne, ↓reduceIte, sub_zero]
        by_cases hb0' : b.1 = 0 <;> simp [hb0']
    · rw [Matrix.submatrix_apply, hPM, he_inr, he_inl, hM_i0]
      have ha1 : 2 + a.1 ≠ 1 := by omega
      simp only [ha1, ↓reduceIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rcases eq_or_ne a.1 0 with ha | ha
      · fin_cases b
        · simp [M, ha, i₁, i₂]
          ring
        · simp [M, ha]
      · rcases eq_or_ne a.1 1 with ha2 | ha2
        · fin_cases b
          · simp [M, ha2, i₁, i₂]
            ring
          · simp [M, ha2]
        · have ha3' : 2 + a.1 ≠ 3 := by omega
          have ha_p : 2 + a.1 + 1 ≠ 2 := by omega
          have h1a : 1 + a.1 ≠ 2 := by omega
          have hfin2 : (⟨2 + a.1, by omega⟩ : Fin (Nr + 2)) ≠ ⟨2, by omega⟩ :=
            fun h ↦ ha (by simpa [Fin.ext_iff] using h)
          fin_cases b <;> simp [M, i₁, i₂, ha, ha1, ha3', ha_p, h1a, hfin2]
    · rw [Matrix.submatrix_apply, hPM, he_inr, he_inr, hM_i0]
      have ha1 : 2 + a.1 ≠ 1 := by omega
      have hb0 : 2 + b.1 ≠ 0 := by omega
      have hb1 : 2 + b.1 ≠ 1 := by omega
      simp only [ha1, hb0, hb1, ↓reduceIte, add_zero, mul_zero, sub_zero,
        Matrix.fromBlocks_apply₂₂, A2Mat_apply, ite_self]
      dsimp [M]
      have ha0 : 2 + a.1 ≠ 0 := by omega
      simp only [Matrix.one_apply, ha0, ha1, hb0, hb1, ↓reduceIte]
      have heq_fin : ((⟨2 + a.1, by omega⟩ : Fin (Nr + 2)) = ⟨2 + b.1, by omega⟩) ↔ a.1 = b.1 := by
        simp [Fin.ext_iff]
      have heq_val : (2 + a.1 = 2 + b.1) ↔ a.1 = b.1 := by omega
      have hsucc1 : (2 + a.1 + 1 = 2 + b.1) ↔ a.1 + 1 = b.1 := by omega
      have hsucc2 : (2 + a.1 = 2 + b.1 + 1) ↔ a.1 = b.1 + 1 := by omega
      simp only [heq_fin, heq_val, hsucc1, hsucc2]
      by_cases hab : a.1 = b.1
      · simp [hab]
      · by_cases h1 : a.1 + 1 = b.1
        · simp only [hab, h1, ↓reduceIte, mul_zero, sub_zero]
          have hsub : 2 + a.1 - 1 = a.1 + 1 := by omega
          rw [hsub]
          push_cast
          ring
        · by_cases h2 : a.1 = b.1 + 1
          · have hsub : 2 + (b.1 + 1) - 1 = b.1 + 2 := by omega
            have hne1 : b.1 + 1 ≠ b.1 := by omega
            have hne2 : b.1 + 1 + 1 ≠ b.1 := by omega
            rw [h2, hsub]
            simp only [hne1, hne2, ↓reduceIte, mul_zero, sub_zero]
            push_cast
            ring
          · simp [hab, h1, h2]
  have hre : (Pinv * M * P).charpoly = ((Pinv * M * P).submatrix e e).charpoly := by
    change (Pinv * M * P).charpoly = (Matrix.reindex e.symm e.symm (Pinv * M * P)).charpoly
    exact (Matrix.charpoly_reindex e.symm (Pinv * M * P)).symm
  rw [← hconj, hre, hsub, Matrix.charpoly_fromBlocks_zero₂₁, charpoly_fin_two_upper]

/-- Exact characteristic polynomial of the 1D HSWME submatrix `hswme1DMatrix` for `1 ≤ Nr`. -/
theorem charpoly_hswme1DMatrix {Nr : ℕ} (hNr : 1 ≤ Nr) (h g vrm α₁ : ℝ) :
    (hswme1DMatrix Nr h g vrm α₁).charpoly =
      ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) * (A2Mat Nr α₁).charpoly.comp (X - C vrm) := by
  rw [charpoly_add_smul_one_comp, charpoly_hswme1DMatrix_sub_vrm hNr,
    Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp]

/-- Exact characteristic polynomial of the `2 × 2` 1D shallow-water matrix `hswme1DMatrix 0`. -/
theorem charpoly_hswme1DMatrix_zero (h g vrm α₁ : ℝ) :
    (hswme1DMatrix 0 h g vrm α₁).charpoly = (X - C vrm) ^ 2 - C (g * h) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, hswme1DMatrix_apply,
    Fin.val_zero, Fin.val_one]
  norm_num
  simp only [map_ofNat]
  ring

private lemma charpoly_diagonal_fin_one (vrm : ℝ) :
    (Matrix.diagonal fun _ : Fin 1 ↦ vrm).charpoly = X - C vrm := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp

/-- Exact characteristic polynomial of the `(Nr, 0)` HASWME system matrix for `1 ≤ Nr`. -/
theorem charpoly_haswmeMatrix_N0 {Nr : ℕ} (hNr : 1 ≤ Nr) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
      (X - C vrm) * ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) *
        (A2Mat Nr α₁).charpoly.comp (X - C vrm) := by
  have hre : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
      ((haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr 0) (blockSplitEquiv Nr 0)).charpoly := by
    change _ = (Matrix.reindex (blockSplitEquiv Nr 0).symm (blockSplitEquiv Nr 0).symm
      (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁)).charpoly
    exact (Matrix.charpoly_reindex _ _).symm
  rw [hre, haswmeMatrix_N0_eq_fromBlocks, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_hswme1DMatrix hNr, charpoly_diagonal_fin_one]
  ring

/-- Exact characteristic polynomial of the `(0, 0)` HASWME system matrix (`Nr = 0`). -/
theorem charpoly_haswmeMatrix_zero (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix 0 0 h g vrm α₁ vθm γ₁).charpoly =
      (X - C vrm) * ((X - C vrm) ^ 2 - C (g * h)) := by
  have hre : (haswmeMatrix 0 0 h g vrm α₁ vθm γ₁).charpoly =
      ((haswmeMatrix 0 0 h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv 0 0) (blockSplitEquiv 0 0)).charpoly := by
    change _ = (Matrix.reindex (blockSplitEquiv 0 0).symm (blockSplitEquiv 0 0).symm
      (haswmeMatrix 0 0 h g vrm α₁ vθm γ₁)).charpoly
    exact (Matrix.charpoly_reindex _ _).symm
  rw [hre, haswmeMatrix_N0_eq_fromBlocks, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_hswme1DMatrix_zero, charpoly_diagonal_fin_one, mul_comm]

end CharacteristicPolynomials

/-! ### 3. Splitting and eigenvalue characterization of `haswmeMatrix Nr 0` -/

section EigenvaluesAndSplitting

private lemma charpoly_sub_sq_eq_prod_of_nonneg (vrm c : ℝ) (hc : 0 ≤ c) :
    (X - C vrm) ^ 2 - C c =
      (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  calc (X - C vrm) ^ 2 - C c
      = (X - C vrm) ^ 2 - C (Real.sqrt c ^ 2) := by rw [hsq]
    _ = (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
        simp only [map_add, map_sub, map_pow]
        ring

/-- Splitting over `ℝ` of the characteristic polynomial of `hswme1DMatrix Nr` for `1 ≤ Nr`
whenever `0 ≤ g * h + α₁ ^ 2`. -/
theorem hswme1DMatrix_charpoly_splits {Nr : ℕ} (hNr : 1 ≤ Nr) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm : ℝ) :
    (hswme1DMatrix Nr h g vrm α₁).charpoly.Splits := by
  rw [charpoly_hswme1DMatrix hNr, charpoly_sub_sq_eq_prod_of_nonneg vrm (g * h + α₁ ^ 2) hpos]
  refine ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul ?_
  rw [sub_eq_add_neg, ← C_neg]
  exact (A2Mat_charpoly_splits Nr α₁).comp_X_add_C (-vrm)

/-- Splitting over `ℝ` of the characteristic polynomial of `haswmeMatrix Nr 0` for `1 ≤ Nr`
whenever `0 ≤ g * h + α₁ ^ 2`. -/
theorem haswmeMatrix_N0_charpoly_splits {Nr : ℕ} (hNr : 1 ≤ Nr) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly.Splits := by
  rw [charpoly_haswmeMatrix_N0 hNr, mul_assoc, ← charpoly_hswme1DMatrix hNr]
  exact (Polynomial.Splits.X_sub_C _).mul (hswme1DMatrix_charpoly_splits hNr hpos vrm)

/-- Splitting over `ℝ` of the characteristic polynomial of `haswmeMatrix 0 0` (`Nr = 0`)
whenever `0 ≤ g * h`. -/
theorem haswmeMatrix_zero_charpoly_splits {h g : ℝ} (hpos : 0 ≤ g * h) (vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix 0 0 h g vrm α₁ vθm γ₁).charpoly.Splits := by
  rw [charpoly_haswmeMatrix_zero, charpoly_sub_sq_eq_prod_of_nonneg vrm (g * h) hpos]
  exact (Polynomial.Splits.X_sub_C _).mul
    ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _))

/-- Spectrum relation between the `(Nr, 0)` HASWME system matrix and its 1D HSWME block for
all `Nr : ℕ`: `spectrum ℝ (haswmeMatrix Nr 0 ...) = insert vrm (spectrum ℝ (hswme1DMatrix Nr ...))`.
-/
theorem spectrum_haswmeMatrix_N0_eq_insert (Nr : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    spectrum ℝ (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁) =
      insert vrm (spectrum ℝ (hswme1DMatrix Nr h g vrm α₁)) := by
  have hre : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
      ((haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr 0) (blockSplitEquiv Nr 0)).charpoly := by
    change _ = (Matrix.reindex (blockSplitEquiv Nr 0).symm (blockSplitEquiv Nr 0).symm
      (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁)).charpoly
    exact (Matrix.charpoly_reindex _ _).symm
  have hcp : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
      (hswme1DMatrix Nr h g vrm α₁).charpoly * (X - C vrm) := by
    rw [hre, haswmeMatrix_N0_eq_fromBlocks, Matrix.charpoly_fromBlocks_zero₁₂,
      charpoly_diagonal_fin_one]
  ext μ
  simp only [Set.mem_insert_iff, Matrix.mem_spectrum_iff_isRoot_charpoly, hcp,
    Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero, or_comm]

private lemma derivative_legendre_succ_ne_zero' (N : ℕ) :
    Polynomial.derivative (Polynomial.legendre (N + 1)) ≠ 0 := by
  intro h0
  have h1 := charpoly_A2Mat_unit N
  rw [h0, mul_zero] at h1
  exact (Matrix.charpoly_monic _).ne_zero h1

/-- Exact real eigenvalue characterization of `haswmeMatrix Nr 0` for `1 ≤ Nr` and
`0 ≤ g * h + α₁ ^ 2`: the eigenvalues are `vrm`, `vrm ± √(g h + α₁²)`, and `vrm + b * α₁` as `b`
ranges over the roots of `P'_{Nr + 1}` in `(-1, 1)`. -/
theorem spectrum_haswmeMatrix_N0 {Nr : ℕ} (hNr : 1 ≤ Nr) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ μ : ℝ) :
    μ ∈ spectrum ℝ (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁) ↔
      μ = vrm ∨ μ = vrm + Real.sqrt (g * h + α₁ ^ 2) ∨
        μ = vrm - Real.sqrt (g * h + α₁ ^ 2) ∨
        ∃ b : ℝ, (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot b ∧
          |b| < 1 ∧ μ = vrm + b * α₁ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_haswmeMatrix_N0 hNr,
    charpoly_sub_sq_eq_prod_of_nonneg vrm (g * h + α₁ ^ 2) hpos, mul_assoc]
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, or_assoc]
  have hx1 : (X - C vrm).eval μ = 0 ↔ μ = vrm := by simp [sub_eq_zero]
  have hx2 : (X - C (vrm + Real.sqrt (g * h + α₁ ^ 2))).eval μ = 0 ↔
      μ = vrm + Real.sqrt (g * h + α₁ ^ 2) := by simp [sub_eq_zero]
  have hx3 : (X - C (vrm - Real.sqrt (g * h + α₁ ^ 2))).eval μ = 0 ↔
      μ = vrm - Real.sqrt (g * h + α₁ ^ 2) := by simp [sub_eq_zero]
  rw [hx1, hx2, hx3]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  have hcomp : ((A2Mat Nr α₁).charpoly.comp (X - C vrm)).eval μ = 0 ↔
      μ - vrm ∈ (A2Mat Nr α₁).charpoly.roots := by
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      ← Polynomial.IsRoot,
      ← Polynomial.mem_roots (Matrix.charpoly_monic (A2Mat Nr α₁)).ne_zero]
  rw [hcomp, roots_charpoly_A2Mat Nr α₁, Multiset.mem_map]
  constructor
  · rintro ⟨b, hb, hba⟩
    have hbr : (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot b :=
      (Polynomial.mem_roots (derivative_legendre_succ_ne_zero' Nr)).mp hb
    exact ⟨b, hbr, abs_lt_one_of_isRoot_derivative_legendre hbr, by linarith⟩
  · rintro ⟨b, hbr, -, hμ⟩
    exact ⟨b, (Polynomial.mem_roots (derivative_legendre_succ_ne_zero' Nr)).mpr hbr,
      by linarith⟩

/-- Strictly increasing parameterization of the `Nr` Legendre-derivative shift roots appearing in
the spectrum of `haswmeMatrix Nr 0` (`1 ≤ Nr`, `0 ≤ g * h + α₁ ^ 2`). -/
theorem spectrum_haswmeMatrix_N0_exists_strictMono {Nr : ℕ} (hNr : 1 ≤ Nr) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ : ℝ) :
    ∃ b : Fin Nr → ℝ,
      StrictMono b ∧
      (∀ i : Fin Nr, (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot (b i) ∧
        b i ∈ Set.Ioo (-1) 1) ∧
      spectrum ℝ (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁) =
        {vrm, vrm + Real.sqrt (g * h + α₁ ^ 2), vrm - Real.sqrt (g * h + α₁ ^ 2)} ∪
          Set.range (fun i ↦ vrm + b i * α₁) := by
  obtain ⟨_, b, _, hstrict, _, hb_root, _, _, hrange⟩ := interlace_roots_legendre_derivative Nr
  refine ⟨b, hstrict, hb_root, ?_⟩
  ext μ
  rw [spectrum_haswmeMatrix_N0 hNr hpos]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · rintro ⟨x, hx, -, rfl⟩
    have hx_mem : x ∈ Set.range b := by rw [hrange]; exact hx
    obtain ⟨i, rfl⟩ := hx_mem
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨b i, (hb_root i).1, abs_lt.mpr (hb_root i).2, rfl⟩

/-- Exact real eigenvalue characterization of `haswmeMatrix 0 0` (`Nr = 0`, `0 ≤ g * h`). -/
theorem spectrum_haswmeMatrix_zero {h g : ℝ} (hpos : 0 ≤ g * h) (vrm α₁ vθm γ₁ μ : ℝ) :
    μ ∈ spectrum ℝ (haswmeMatrix 0 0 h g vrm α₁ vθm γ₁) ↔
      μ = vrm ∨ μ = vrm + Real.sqrt (g * h) ∨ μ = vrm - Real.sqrt (g * h) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_haswmeMatrix_zero,
    charpoly_sub_sq_eq_prod_of_nonneg vrm (g * h) hpos]
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero]

end EigenvaluesAndSplitting

/-! ### 4. Global hyperbolicity, odd-order multiplicity, and degeneracy obstructions -/

section GlobalHyperbolicity

private lemma charpoly_hswme1DMatrix_eq_prod_roots {Nr : ℕ} (hNr : 1 ≤ Nr) {h g : ℝ}
    (hpos : 0 ≤ g * h) (vrm α₁ : ℝ) :
    (hswme1DMatrix Nr h g vrm α₁).charpoly =
      (({vrm + Real.sqrt (g * h + α₁ ^ 2), vrm - Real.sqrt (g * h + α₁ ^ 2)} +
          (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map
            (fun b ↦ vrm + b * α₁)).map (fun r ↦ X - C r)).prod := by
  have hnonneg : 0 ≤ g * h + α₁ ^ 2 := add_nonneg hpos (sq_nonneg α₁)
  have hcomp :
      (A2Mat Nr α₁).charpoly.comp (X - C vrm) =
        (((Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map
          (fun b ↦ vrm + b * α₁)).map (fun r ↦ X - C r)).prod := by
    rw [charpoly_A2Mat_eq_prod_roots Nr α₁, ← Polynomial.coe_compRingHom_apply,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  rw [charpoly_hswme1DMatrix hNr, charpoly_sub_sq_eq_prod_of_nonneg vrm (g * h + α₁ ^ 2) hnonneg,
    hcomp, Multiset.map_add, Multiset.prod_add]
  simp [mul_assoc]

/-- Diagonalizability over `ℝ` of the 1D HSWME matrix `hswme1DMatrix Nr` for all `1 ≤ Nr`,
`0 ≤ g * h`, and `α₁ ≠ 0`. -/
theorem hswme1DMatrix_isDiagonalizable {Nr : ℕ} (hNr : 1 ≤ Nr) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm : ℝ) :
    (hswme1DMatrix Nr h g vrm α₁).IsDiagonalizable := by
  let c : ℝ := Real.sqrt (g * h + α₁ ^ 2)
  let rts : Multiset ℝ :=
    {vrm + c, vrm - c} +
      (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map (fun b ↦ vrm + b * α₁)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hpos (sq_pos_of_ne_zero hα))
  have hcp : (hswme1DMatrix Nr h g vrm α₁).charpoly = (rts.map (fun r ↦ X - C r)).prod :=
    charpoly_hswme1DMatrix_eq_prod_roots hNr hpos vrm α₁
  have hsp : (hswme1DMatrix Nr h g vrm α₁).charpoly.Splits := by
    rw [hcp]
    exact Polynomial.Splits.multisetProd fun _ hf ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hf
      exact Polynomial.Splits.X_sub_C r
  have hnodup_rts : rts.Nodup := by
    refine Multiset.nodup_add.mpr ⟨?_, ?_, Multiset.disjoint_left.mpr ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, and_true]
      linarith
    · have hnd := (splits_nodup_and_card_roots_derivative_legendre Nr).2.2.1
      exact hnd.map ((add_right_injective vrm).comp (mul_left_injective₀ hα))
    · intro x hx1 hx2
      rw [Multiset.mem_map] at hx2
      obtain ⟨b, hb, rfl⟩ := hx2
      have hbr : (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot b :=
        (Polynomial.mem_roots (derivative_legendre_succ_ne_zero' Nr)).mp hb
      have habs : |b| < 1 := abs_lt_one_of_isRoot_derivative_legendre hbr
      have hsq_b : b ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b).mpr habs
      have hlt : (b * α₁) ^ 2 < c ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg hpos (sq_nonneg α₁)), mul_pow]
        nlinarith [sq_pos_of_ne_zero hα]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx1
      rcases hx1 with h1 | h2
      · have : b * α₁ = c := by linarith
        rw [this] at hlt
        exact lt_irrefl _ hlt
      · have : b * α₁ = -c := by linarith
        rw [this, neg_sq] at hlt
        exact lt_irrefl _ hlt
  have hroots : (hswme1DMatrix Nr h g vrm α₁).charpoly.roots = rts := by
    rw [hcp]
    exact Polynomial.roots_multiset_prod_X_sub_C rts
  have hsep : (hswme1DMatrix Nr h g vrm α₁).charpoly.Separable :=
    (Polynomial.nodup_roots_iff_of_splits
      (Matrix.charpoly_monic (hswme1DMatrix Nr h g vrm α₁)).ne_zero hsp).mp
      (hroots ▸ hnodup_rts)
  exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsep.squarefree hsp
    (Matrix.aeval_self_charpoly _)

/-- Diagonalizability over `ℝ` of the `2 × 2` shallow-water submatrix `hswme1DMatrix 0` when
`0 < g * h`. -/
theorem hswme1DMatrix_zero_isDiagonalizable {h g : ℝ} (hpos : 0 < g * h) (vrm α₁ : ℝ) :
    (hswme1DMatrix 0 h g vrm α₁).IsDiagonalizable := by
  let c : ℝ := Real.sqrt (g * h)
  have hcpos : 0 < c := Real.sqrt_pos.mpr hpos
  let rts : Multiset ℝ := {vrm + c, vrm - c}
  have hcp : (hswme1DMatrix 0 h g vrm α₁).charpoly = (rts.map (fun r ↦ X - C r)).prod := by
    rw [charpoly_hswme1DMatrix_zero, charpoly_sub_sq_eq_prod_of_nonneg vrm (g * h) hpos.le]
    dsimp [rts, c]
    simp [mul_comm]
  have hsp : (hswme1DMatrix 0 h g vrm α₁).charpoly.Splits := by
    rw [hcp]
    exact Polynomial.Splits.multisetProd fun _ hf ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hf
      exact Polynomial.Splits.X_sub_C r
  have hnodup : rts.Nodup := by
    simp only [rts, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, and_true]
    linarith
  have hroots : (hswme1DMatrix 0 h g vrm α₁).charpoly.roots = rts := by
    rw [hcp]
    exact Polynomial.roots_multiset_prod_X_sub_C rts
  have hsep : (hswme1DMatrix 0 h g vrm α₁).charpoly.Separable :=
    (Polynomial.nodup_roots_iff_of_splits
      (Matrix.charpoly_monic (hswme1DMatrix 0 h g vrm α₁)).ne_zero hsp).mp
      (hroots ▸ hnodup)
  exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsep.squarefree hsp
    (Matrix.aeval_self_charpoly _)

/-- Diagonalizability over `ℝ` of `hswme1DMatrix Nr` at `α₁ = 0` for all `Nr : ℕ` when
`0 < g * h`. -/
theorem hswme1DMatrix_isDiagonalizable_of_pos_alpha_zero (Nr : ℕ) {h g : ℝ} (hpos : 0 < g * h)
    (vrm : ℝ) :
    (hswme1DMatrix Nr h g vrm 0).IsDiagonalizable := by
  rcases eq_or_ne Nr 0 with rfl | hNr0
  · exact hswme1DMatrix_zero_isDiagonalizable hpos vrm 0
  · have hNr : 1 ≤ Nr := Nat.pos_of_ne_zero hNr0
    let e : Fin 2 ⊕ Fin Nr ≃ Fin (Nr + 2) := finSumFinEquiv.trans (finCongr (by omega))
    let M2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; g * h - vrm ^ 2, 2 * vrm]
    have hM2_eq : M2 = hswme1DMatrix 0 h g vrm 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [M2, hswme1DMatrix_apply]
    have hM2_diag : M2.IsDiagonalizable := hM2_eq ▸ hswme1DMatrix_zero_isDiagonalizable hpos vrm 0
    have hD_diag : (vrm • (1 : Matrix (Fin Nr) (Fin Nr) ℝ)).IsDiagonalizable := by
      rw [Matrix.smul_one_eq_diagonal]
      exact Matrix.isDiagonalizable_diagonal _
    have hsub : (hswme1DMatrix Nr h g vrm 0).submatrix e e =
        Matrix.fromBlocks M2 0 0 (vrm • (1 : Matrix (Fin Nr) (Fin Nr) ℝ)) := by
      ext (a | a) (b | b)
      · fin_cases a <;> fin_cases b <;> simp [e, hswme1DMatrix_apply, M2, hNr]
      · fin_cases a <;> simp [e, hswme1DMatrix_apply]
      · fin_cases b <;> simp [e, hswme1DMatrix_apply]
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
          hswme1DMatrix_apply]
        have ha0 : (e (Sum.inr a)).1 ≠ 0 := by change 2 + a.1 ≠ 0; omega
        have ha1 : (e (Sum.inr a)).1 ≠ 1 := by change 2 + a.1 ≠ 1; omega
        have hb0 : (e (Sum.inr b)).1 ≠ 0 := by change 2 + b.1 ≠ 0; omega
        have hb1 : (e (Sum.inr b)).1 ≠ 1 := by change 2 + b.1 ≠ 1; omega
        have he_val : ((e (Sum.inr a)).1 = (e (Sum.inr b)).1) ↔ a = b := by
          change (2 + a.1 = 2 + b.1) ↔ a = b; simp [Fin.ext_iff]
        simp [ha0, ha1, hb0, hb1, he_val]
    rw [← Matrix.isDiagonalizable_submatrix_iff e, hsub]
    exact Matrix.IsDiagonalizable.fromBlocks_zero hM2_diag hD_diag

private lemma isDiagonalizable_haswmeMatrix_N0_of_hswme1DMatrix (Nr : ℕ)
    {h g vrm α₁ vθm γ₁ : ℝ} (h1d : (hswme1DMatrix Nr h g vrm α₁).IsDiagonalizable) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).IsDiagonalizable := by
  rw [← Matrix.isDiagonalizable_submatrix_iff (blockSplitEquiv Nr 0), haswmeMatrix_N0_eq_fromBlocks]
  obtain ⟨b, d, hbd⟩ := Matrix.isDiagonalizable_iff_exists_basis.mp h1d
  let H := hswme1DMatrix Nr h g vrm α₁
  let Rrow : Fin (Nr + 2) → ℝ := fun col ↦
    if col.1 = 0 then -vrm * vθm else if col.1 = 1 then vθm else 0
  let Rmat : Matrix (Fin 1) (Fin (Nr + 2)) ℝ := Matrix.of fun _ col ↦ Rrow col
  let Dmat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ vrm
  let c : Fin (Nr + 2) → ℝ := fun k ↦ if d k = vrm then 0 else (Rrow ⬝ᵥ b k) / (d k - vrm)
  let w : Fin (Nr + 2) ⊕ Fin 1 → (Fin (Nr + 2) ⊕ Fin 1 → ℝ) := fun x ↦
    match x with
    | Sum.inl k => Sum.elim (b k) (fun _ ↦ c k)
    | Sum.inr _ => Sum.elim 0 (fun _ ↦ 1)
  let ev : Fin (Nr + 2) ⊕ Fin 1 → ℝ := Sum.elim d (fun _ ↦ vrm)
  have hR_dot : ∀ k : Fin (Nr + 2),
      Rrow ⬝ᵥ b k = (-vrm * vθm) * b k ⟨0, by omega⟩ + vθm * b k ⟨1, by omega⟩ := by
    intro k
    rw [dotProduct, Finset.sum_eq_add (⟨0, by omega⟩ : Fin (Nr + 2))
      (⟨1, by omega⟩ : Fin (Nr + 2))
      (by simp)
      (fun col _ hne ↦ by
        have hc0 : col.1 ≠ 0 := fun h ↦ hne.1 (Fin.ext h)
        have hc1 : col.1 ≠ 1 := fun h ↦ hne.2 (Fin.ext h)
        simp only [Rrow, hc0, hc1, ↓reduceIte, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Rrow]
  have hH_row0 : ∀ k : Fin (Nr + 2), (H *ᵥ b k) ⟨0, by omega⟩ = b k ⟨1, by omega⟩ := by
    intro k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, by omega⟩
      (fun col _ h1 ↦ by
        have hc1 : col.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
        simp [H, hswme1DMatrix_apply, hc1])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [H, hswme1DMatrix_apply]
  have heig : ∀ x, Matrix.fromBlocks H 0 Rmat Dmat *ᵥ w x = ev x • w x := by
    rintro (k | j)
    · rw [Matrix.fromBlocks_mulVec]
      ext (i | i)
      · simp only [w, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
          Sum.elim_inl, Pi.smul_apply, smul_eq_mul, ev]
        exact congrFun (hbd k) i
      · simp only [w, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, ev]
        have hRm : (Rmat *ᵥ b k) i = Rrow ⬝ᵥ b k := rfl
        have hDm : (Dmat *ᵥ (fun _ : Fin 1 ↦ c k)) i = vrm * c k := by
          simp [Dmat, Matrix.mulVec_diagonal]
        rw [hRm, hDm]
        by_cases hdk : d k = vrm
        · have hrow0 : b k ⟨1, by omega⟩ = vrm * b k ⟨0, by omega⟩ := by
            have := congrFun (hbd k) ⟨0, by omega⟩
            rw [hH_row0 k] at this
            simpa [hdk] using this
          have hdot0 : Rrow ⬝ᵥ b k = 0 := by rw [hR_dot k, hrow0]; ring
          simp [c, hdk, hdot0]
        · simp only [c, hdk, ↓reduceIte, Sum.elim_inl]
          field_simp [sub_ne_zero.mpr hdk]
          ring
    · rw [Matrix.fromBlocks_mulVec]
      ext (i | i)
      · simp [w, ev]
      · simp [w, ev, Rmat, Dmat]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have h_inl_comb : ∑ k : Fin (Nr + 2), g (Sum.inl k) • b k = 0 := by
      ext i
      have hsum := congrFun hg (Sum.inl i)
      simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, w, Sum.elim_inl, mul_zero, Finset.sum_const_zero, add_zero] at hsum
      simpa using hsum
    have hg_inl : ∀ k : Fin (Nr + 2), g (Sum.inl k) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h_inl_comb
    cases x with
    | inl k => exact hg_inl k
    | inr j =>
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have hsum := congrFun hg (Sum.inr 0)
      simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, hg_inl, zero_mul, Finset.sum_const_zero, zero_add, w, Sum.elim_inr] at hsum
      simpa using hsum
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range w) :=
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp))).ge
  let bw : Module.Basis (Fin (Nr + 2) ⊕ Fin 1) ℝ (Fin (Nr + 2) ⊕ Fin 1 → ℝ) :=
    Module.Basis.mk hli hsp
  refine Matrix.isDiagonalizable_iff_exists_basis.mpr ⟨bw, ev, fun x ↦ ?_⟩
  change Matrix.fromBlocks H 0 Rmat Dmat *ᵥ bw x = ev x • bw x
  rw [Module.Basis.coe_mk]
  exact heig x

/-- **Global hyperbolicity for all orders `1 ≤ Nr` (both even and odd) with `0 ≤ g * h` and
`α₁ ≠ 0`**, establishing real diagonalizability of `haswmeMatrix Nr 0` regardless of the parity
of `Nr`. -/
theorem haswmeMatrix_N0_isDiagonalizable_of_alpha_ne_zero {Nr : ℕ} (hNr : 1 ≤ Nr)
    {h g α₁ : ℝ} (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).IsDiagonalizable :=
  isDiagonalizable_haswmeMatrix_N0_of_hswme1DMatrix Nr
    (hswme1DMatrix_isDiagonalizable hNr hpos hα vrm)

/-- **Global hyperbolicity for all orders `Nr : ℕ` (including `Nr = 0` and `α₁ = 0`) when
`0 < g * h`.** -/
theorem haswmeMatrix_N0_isDiagonalizable_of_pos (Nr : ℕ) {h g : ℝ} (hpos : 0 < g * h)
    (vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).IsDiagonalizable := by
  by_cases hα : α₁ = 0
  · subst hα
    exact isDiagonalizable_haswmeMatrix_N0_of_hswme1DMatrix Nr
      (hswme1DMatrix_isDiagonalizable_of_pos_alpha_zero Nr hpos vrm)
  · by_cases hNr : Nr = 0
    · subst hNr
      exact isDiagonalizable_haswmeMatrix_N0_of_hswme1DMatrix 0
        (hswme1DMatrix_zero_isDiagonalizable hpos vrm α₁)
    · exact haswmeMatrix_N0_isDiagonalizable_of_alpha_ne_zero (Nat.pos_of_ne_zero hNr)
        hpos.le hα vrm vθm γ₁

/-- **Unified global hyperbolicity of `haswmeMatrix Nr 0`**: diagonalizable over `ℝ` whenever
`0 ≤ g * h` and either `1 ≤ Nr ∧ α₁ ≠ 0` or `0 < g * h`. -/
theorem haswmeMatrix_N0_isDiagonalizable (Nr : ℕ) {h g : ℝ} (hpos : 0 ≤ g * h)
    (vrm α₁ vθm γ₁ : ℝ) (hnondeg : (1 ≤ Nr ∧ α₁ ≠ 0) ∨ 0 < g * h) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).IsDiagonalizable := by
  rcases hnondeg with ⟨hNr, hα⟩ | hstrict
  · exact haswmeMatrix_N0_isDiagonalizable_of_alpha_ne_zero hNr hpos hα vrm vθm γ₁
  · exact haswmeMatrix_N0_isDiagonalizable_of_pos Nr hstrict vrm α₁ vθm γ₁

private lemma not_isDiagonalizable_of_sub_smul_sq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (vrm : ℝ) (hne : A - vrm • (1 : Matrix n n ℝ) ≠ 0)
    (hsq : (A - vrm • (1 : Matrix n n ℝ)) ^ 2 = 0) :
    ¬ A.IsDiagonalizable := by
  intro hdiag
  let J := A - vrm • (1 : Matrix n n ℝ)
  have hJdiag : J.IsDiagonalizable := by
    simpa [J, sub_eq_add_neg, neg_smul] using hdiag.add_smul_one (-vrm)
  obtain ⟨u, d, hu⟩ := hJdiag
  have hpow : (Matrix.diagonal d) ^ 2 = 0 := by
    rw [← hu]
    have hconj : (u⁻¹ * J * u) ^ 2 = u⁻¹ * J ^ 2 * u := by
      simp only [pow_two]
      calc u⁻¹ * J * u * (u⁻¹ * J * u)
          = u⁻¹ * J * (u * u⁻¹) * J * u := by simp only [Matrix.mul_assoc]
        _ = u⁻¹ * (J * J) * u := by simp [Matrix.mul_assoc]
    rw [hconj, hsq, Matrix.mul_zero, Matrix.zero_mul]
  have hd0 : d = 0 := by
    ext i
    have hdiag_i := congr_fun (congr_fun hpow i) i
    simp only [pow_two, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.zero_apply] at hdiag_i
    exact mul_self_eq_zero.mp hdiag_i
  have hJ0 : J = 0 := by
    calc J = u * (u⁻¹ * J * u) * u⁻¹ := by simp [Matrix.mul_assoc]
      _ = u * Matrix.diagonal d * u⁻¹ := by rw [hu]
      _ = 0 := by simp [hd0]
  exact hne hJ0

/-- **Jordan-block obstruction at `α₁ = 0`, `g * h = 0`**: when `g * h = 0` and `α₁ = 0`,
`haswmeMatrix Nr 0 h g vrm 0 vθm γ₁ - vrm • 1` is nonzero and square-zero, hence
`haswmeMatrix Nr 0` is not diagonalizable for any `Nr : ℕ` (showing `α₁ ≠ 0` cannot be omitted
under `0 ≤ g * h`). -/
theorem haswmeMatrix_N0_not_isDiagonalizable_alpha_zero (Nr : ℕ) {h g : ℝ} (hgh : g * h = 0)
    (vrm vθm γ₁ : ℝ) :
    ¬ (haswmeMatrix Nr 0 h g vrm 0 vθm γ₁).IsDiagonalizable := by
  set H := haswmeMatrix Nr 0 h g vrm 0 vθm γ₁
  set J := H - vrm • (1 : Matrix (Fin (Nr + 0 + 3)) (Fin (Nr + 0 + 3)) ℝ)
  have hJ_apply : ∀ row col : Fin (Nr + 0 + 3),
      J row col =
        if col.1 = 0 then
          if row.1 = 0 then -vrm
          else if row.1 = 1 then -vrm ^ 2
          else if row.1 ≤ Nr + 1 then 0
          else -vrm * vθm
        else if col.1 = 1 then
          if row.1 = 0 then 1
          else if row.1 = 1 then vrm
          else if row.1 ≤ Nr + 1 then 0
          else vθm
        else 0 := by
    intro row col
    simp only [J, H, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      haswmeMatrix_N0_apply_eq, hgh]
    by_cases hc0 : col.1 = 0
    · by_cases hr0 : row.1 = 0
      · have heq : row = col := Fin.ext (by omega)
        simp [hc0, heq]
      · by_cases hr1 : row.1 = 1
        · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
          simp [hc0, hr1, hne]
        · by_cases hrNr : row.1 ≤ Nr + 1
          · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
            simp [hc0, hr0, hr1, hrNr, hne]
          · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
            simp [hc0, hr0, hr1, hrNr, hne]
    · by_cases hc1 : col.1 = 1
      · by_cases hr0 : row.1 = 0
        · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
          simp [hc1, hr0, hne]
        · by_cases hr1 : row.1 = 1
          · have heq : row = col := Fin.ext (by omega)
            simp [hc1, heq]; ring
          · by_cases hrNr : row.1 ≤ Nr + 1
            · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
              simp [hc1, hr0, hr1, hrNr, hne]
            · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
              simp [hc1, hr0, hr1, hrNr, hne]
      · by_cases hr0 : row.1 = 0
        · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
          simp [hc0, hc1, hr0, hne]
        · by_cases hr1 : row.1 = 1
          · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
            by_cases hc2 : col.1 = 2 <;> simp [hc0, hc1, hr1, hne, hc2]
          · by_cases hrNr : row.1 ≤ Nr + 1
            · have hcNr : col.1 ≤ Nr + 1 ∨ ¬ col.1 ≤ Nr + 1 := em _
              rcases hcNr with hcNr | hcNr
              · by_cases hrc : row = col
                · subst hrc; simp [hc0, hc1, hrNr]
                · have hne_val : row.1 ≠ col.1 := fun hv ↦ hrc (Fin.ext hv)
                  simp [hc0, hc1, hr0, hr1, hrNr, hcNr, hrc, hne_val]
              · have hne : row ≠ col := fun h ↦ by have := congrArg Fin.val h; omega
                simp [hc0, hc1, hr0, hr1, hrNr, hcNr, hne]
            · have hrVt : row.1 = Nr + 2 := by have := row.isLt; omega
              by_cases hcVt : col.1 = Nr + 2
              · have heq : row = col := Fin.ext (by omega)
                simp [hcVt, heq]
              · have hne : row ≠ col := fun h ↦ hcVt (by have := congrArg Fin.val h; omega)
                simp [hrVt, hcVt, hc0, hc1, hne]
  refine not_isDiagonalizable_of_sub_smul_sq_zero vrm ?_ ?_
  · intro h0
    have h01 : J ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 :=
      congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
    rw [hJ_apply] at h01
    norm_num at h01
  · ext row col
    change (J ^ 2) row col = 0
    rw [pow_two, Matrix.mul_apply]
    rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (Nr + 0 + 3))
      (⟨1, by omega⟩ : Fin (Nr + 0 + 3)) (by simp)
      (fun k _ hne ↦ by
        have hk0' : k.1 ≠ 0 := fun h ↦ hne.1 (Fin.ext h)
        have hk1' : k.1 ≠ 1 := fun h ↦ hne.2 (Fin.ext h)
        rw [hJ_apply row k]
        simp [hk0', hk1'])
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [hJ_apply row ⟨0, by omega⟩, hJ_apply ⟨0, by omega⟩ col,
      hJ_apply row ⟨1, by omega⟩, hJ_apply ⟨1, by omega⟩ col]
    by_cases hc0 : col.1 = 0
    · by_cases hr0 : row.1 = 0
      · simp [hc0, hr0]; ring
      · by_cases hr1 : row.1 = 1
        · simp [hc0, hr1]; ring
        · by_cases hrNr : row.1 ≤ Nr + 1
          · simp [hc0, hr0, hr1, hrNr]
          · simp [hc0, hr0, hr1, hrNr]; ring
    · by_cases hc1 : col.1 = 1
      · by_cases hr0 : row.1 = 0
        · simp [hc1, hr0]
        · have hr0' : row ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
          by_cases hr1 : row.1 = 1
          · simp [hc1, hr1]; ring
          · by_cases hrNr : row.1 ≤ Nr + 1
            · simp [hc1, hr0', hr1, hrNr]
            · simp [hc1, hr0', hr1, hrNr]; ring
      · simp [hc0, hc1]

/-- At `Nr = 0` (`haswmeMatrix 0 0`), `α₁` does not enter the matrix entries and
diagonalizability fails whenever `g * h = 0`. -/
theorem haswmeMatrix_zero_not_isDiagonalizable_of_mul_eq_zero {h g : ℝ} (hgh : g * h = 0)
    (vrm α₁ vθm γ₁ : ℝ) :
    ¬ (haswmeMatrix 0 0 h g vrm α₁ vθm γ₁).IsDiagonalizable := by
  have heq : haswmeMatrix 0 0 h g vrm α₁ vθm γ₁ = haswmeMatrix 0 0 h g vrm 0 vθm γ₁ := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [haswmeMatrix_N0_apply_eq]
  rw [heq]
  exact haswmeMatrix_N0_not_isDiagonalizable_alpha_zero 0 hgh vrm vθm γ₁

/-- Exact necessary and sufficient condition for global hyperbolicity of `haswmeMatrix Nr 0`
when `0 ≤ g * h`. -/
theorem haswmeMatrix_N0_isDiagonalizable_iff (Nr : ℕ) {h g : ℝ} (hpos : 0 ≤ g * h)
    (vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).IsDiagonalizable ↔
      (1 ≤ Nr ∧ α₁ ≠ 0) ∨ 0 < g * h := by
  refine ⟨fun hdiag ↦ ?_, haswmeMatrix_N0_isDiagonalizable Nr hpos vrm α₁ vθm γ₁⟩
  by_contra hnot
  push Not at hnot
  have hgh : g * h = 0 := le_antisymm hnot.2 hpos
  rcases eq_or_ne Nr 0 with rfl | hNr0
  · exact haswmeMatrix_zero_not_isDiagonalizable_of_mul_eq_zero hgh vrm α₁ vθm γ₁ hdiag
  · have hα0 : α₁ = 0 := hnot.1 (Nat.pos_of_ne_zero hNr0)
    subst hα0
    exact haswmeMatrix_N0_not_isDiagonalizable_alpha_zero Nr hgh vrm vθm γ₁ hdiag

/-- For odd `Nr`, `0` is a root of `P'_{Nr + 1}`. -/
theorem isRoot_zero_derivative_legendre_of_odd {Nr : ℕ} (hodd : Odd Nr) :
    (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot 0 := by
  have hneg := congr_arg (Polynomial.eval (0 : ℝ))
    (Polynomial.iterate_derivative_legendre_comp_neg (Nr + 1) 1)
  have hodd2 : Odd (Nr + 1 + 1) := by
    rw [add_assoc]
    exact hodd.add_even (by decide : Even 2)
  simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    neg_zero, Polynomial.eval_mul, Polynomial.eval_C, hodd2.neg_one_pow, neg_one_mul] at hneg
  rw [Polynomial.IsRoot]
  linarith

/-- For even `Nr`, `0` is not a root of `P'_{Nr + 1}`. -/
theorem not_isRoot_zero_derivative_legendre_of_even {Nr : ℕ} (heven : Even Nr) :
    ¬ (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot 0 := by
  have hneg := Polynomial.legendre_eval_neg (Nr + 1) 0
  rw [neg_zero, (heven.add_odd odd_one).neg_one_pow, neg_one_mul] at hneg
  have hs : (Polynomial.legendre (Nr + 1)).IsRoot 0 := by
    rw [Polynomial.IsRoot]
    linarith
  intro hr
  exact ne_of_isRoot_derivative_legendre_of_isRoot_legendre hr hs rfl

/-- When `1 ≤ Nr` is odd, `0 ≤ g * h`, and `α₁ ≠ 0`, the algebraic multiplicity of `vrm` in
`haswmeMatrix Nr 0` equals `2`. -/
theorem rootMultiplicity_vrm_haswmeMatrix_N0_of_odd {Nr : ℕ} (hNr : 1 ≤ Nr) (hodd : Odd Nr)
    {h g α₁ : ℝ} (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly.rootMultiplicity vrm = 2 := by
  let c : ℝ := Real.sqrt (g * h + α₁ ^ 2)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hpos (sq_pos_of_ne_zero hα))
  let rts : Multiset ℝ :=
    {vrm + c, vrm - c} +
      (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map (fun b ↦ vrm + b * α₁)
  have hcp : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
      ((vrm ::ₘ rts).map (fun r ↦ X - C r)).prod := by
    have hre : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
        (X - C vrm) * (hswme1DMatrix Nr h g vrm α₁).charpoly := by
      rw [charpoly_haswmeMatrix_N0 hNr, charpoly_hswme1DMatrix hNr, mul_assoc]
    rw [hre, charpoly_hswme1DMatrix_eq_prod_roots hNr hpos vrm α₁]
    dsimp [rts, c]
    simp only [Multiset.map_cons, Multiset.map_add, Multiset.prod_cons, Multiset.prod_add,
      mul_assoc]
  have hroots : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly.roots = vrm ::ₘ rts := by
    rw [hcp]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  rw [← Polynomial.count_roots, hroots, Multiset.count_cons_self]
  have hnot1 : vrm ∉ ({vrm + c, vrm - c} : Multiset ℝ) := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro (h1 | h2) <;> linarith
  have hcount_pair : ({vrm + c, vrm - c} : Multiset ℝ).count vrm = 0 :=
    Multiset.count_eq_zero.mpr hnot1
  have hmem0 : (0 : ℝ) ∈ (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots :=
    (Polynomial.mem_roots (derivative_legendre_succ_ne_zero' Nr)).mpr
      (isRoot_zero_derivative_legendre_of_odd hodd)
  have hnd := (splits_nodup_and_card_roots_derivative_legendre Nr).2.2.1
  have hinj : Function.Injective (fun b : ℝ ↦ vrm + b * α₁) :=
    (add_right_injective vrm).comp (mul_left_injective₀ hα)
  have hmem_map : vrm ∈
      (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map (fun b ↦ vrm + b * α₁) :=
    Multiset.mem_map.mpr ⟨0, hmem0, by simp⟩
  have hcount_map :
      ((Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map
        (fun b ↦ vrm + b * α₁)).count vrm = 1 :=
    Multiset.count_eq_one_of_mem (hnd.map hinj) hmem_map
  rw [Multiset.count_add, hcount_pair, hcount_map]

/-- When `1 ≤ Nr` is even, `0 ≤ g * h`, and `α₁ ≠ 0`, the algebraic multiplicity of `vrm` in
`haswmeMatrix Nr 0` equals `1`. -/
theorem rootMultiplicity_vrm_haswmeMatrix_N0_of_even {Nr : ℕ} (hNr : 1 ≤ Nr) (heven : Even Nr)
    {h g α₁ : ℝ} (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly.rootMultiplicity vrm = 1 := by
  let c : ℝ := Real.sqrt (g * h + α₁ ^ 2)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hpos (sq_pos_of_ne_zero hα))
  let rts : Multiset ℝ :=
    {vrm + c, vrm - c} +
      (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map (fun b ↦ vrm + b * α₁)
  have hcp : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
      ((vrm ::ₘ rts).map (fun r ↦ X - C r)).prod := by
    have hre : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly =
        (X - C vrm) * (hswme1DMatrix Nr h g vrm α₁).charpoly := by
      rw [charpoly_haswmeMatrix_N0 hNr, charpoly_hswme1DMatrix hNr, mul_assoc]
    rw [hre, charpoly_hswme1DMatrix_eq_prod_roots hNr hpos vrm α₁]
    dsimp [rts, c]
    simp only [Multiset.map_cons, Multiset.map_add, Multiset.prod_cons, Multiset.prod_add,
      mul_assoc]
  have hroots : (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).charpoly.roots = vrm ::ₘ rts := by
    rw [hcp]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  rw [← Polynomial.count_roots, hroots, Multiset.count_cons_self]
  have hnot1 : vrm ∉ ({vrm + c, vrm - c} : Multiset ℝ) := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro (h1 | h2) <;> linarith
  have hnot2 : vrm ∉
      (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map (fun b ↦ vrm + b * α₁) := by
    rw [Multiset.mem_map]
    rintro ⟨b, hb, hba⟩
    have hb0 : b = 0 := by
      have : b * α₁ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hα
    subst hb0
    exact not_isRoot_zero_derivative_legendre_of_even heven
      ((Polynomial.mem_roots (derivative_legendre_succ_ne_zero' Nr)).mp hb)
  rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot2]

/-- **Resolution of the odd-order multiplicity problem**: for every odd `1 ≤ Nr`, `0 ≤ g * h`,
and `α₁ ≠ 0`, the geometric multiplicity of `vrm` as an eigenvalue of `haswmeMatrix Nr 0` equals
`2` (matching its algebraic multiplicity). -/
theorem finrank_eigenspace_vrm_haswmeMatrix_N0_of_odd {Nr : ℕ} (hNr : 1 ≤ Nr) (hodd : Odd Nr)
    {h g α₁ : ℝ} (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    Module.finrank ℝ
        (Module.End.eigenspace (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).toLin' vrm) = 2 := by
  have hss : Module.End.IsSemisimple (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).toLin' :=
    Module.End.IsDiagonalizable.isSemisimple
      (haswmeMatrix_N0_isDiagonalizable_of_alpha_ne_zero hNr hpos hα vrm vθm γ₁
        ).isDiagonalizable_toLin'
  rw [← hss.isFinitelySemisimple.rootMultiplicity_charpoly vrm, Matrix.charpoly_toLin']
  exact rootMultiplicity_vrm_haswmeMatrix_N0_of_odd hNr hodd hpos hα vrm vθm γ₁

/-- For every even `Nr` with `1 ≤ Nr`, `0 ≤ g * h`, and `α₁ ≠ 0`, the geometric multiplicity of
`vrm` in `haswmeMatrix Nr 0` equals `1`. -/
theorem finrank_eigenspace_vrm_haswmeMatrix_N0_of_even {Nr : ℕ} (hNr : 1 ≤ Nr) (heven : Even Nr)
    {h g α₁ : ℝ} (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    Module.finrank ℝ
        (Module.End.eigenspace (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).toLin' vrm) = 1 := by
  have hss : Module.End.IsSemisimple (haswmeMatrix Nr 0 h g vrm α₁ vθm γ₁).toLin' :=
    Module.End.IsDiagonalizable.isSemisimple
      (haswmeMatrix_N0_isDiagonalizable_of_alpha_ne_zero hNr hpos hα vrm vθm γ₁
        ).isDiagonalizable_toLin'
  rw [← hss.isFinitelySemisimple.rootMultiplicity_charpoly vrm, Matrix.charpoly_toLin']
  exact rootMultiplicity_vrm_haswmeMatrix_N0_of_even hNr heven hpos hα vrm vθm γ₁

/-- Global hyperbolicity of the unregularized `(1, 0)` ASWME system matrix whenever `0 ≤ g * h`
and either `α 1 ≠ 0` or `0 < g * h`. -/
theorem aswmeMatrix_one_zero_isDiagonalizable {h g : ℝ} (hpos : 0 ≤ g * h) (vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (hnondeg : α 1 ≠ 0 ∨ 0 < g * h) :
    (aswmeMatrix 1 0 h g vrm α vθm γ).IsDiagonalizable := by
  rw [aswmeMatrix_one_zero_eq_haswme]
  exact haswmeMatrix_N0_isDiagonalizable 1 hpos vrm (α 1) vθm (γ 1)
    (hnondeg.imp (fun hα ↦ ⟨le_rfl, hα⟩) id)

end GlobalHyperbolicity

end Papers.arxiv_2302_07952
