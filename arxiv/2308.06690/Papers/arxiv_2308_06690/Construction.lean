module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Adrish Banerjee, Udaya
   Parampalli, "Two-Dimensional Z-Complementary Array Quads with Low Column Sequence PMEPRs",
   arXiv:2308.06690 (v1), https://arxiv.org/abs/2308.06690. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06690.Preliminaries

/-!
# New Design Method of Two-Dimensional $Z$-Complementary Array Quads

This module formalizes Section III of Shibsankar Das, Adrish Banerjee, and
Udaya Parampalli, *"Two-Dimensional $Z$-Complementary Array Quads with Low Column Sequence
PMEPRs"* (`arXiv:2308.06690v1`), including the outer-product / $z$-domain construction of four
$L \times N$ arrays from a length-$N$ 1D-GCP and an $(L, Z)$ 1D-ZCP, Theorem 1, Remark 1 on phase
lcm $q = \mathrm{lcm}(q_0, q_1)$ (deriving evenness of $q_0$ directly from the 1D-GCP condition for
$N \ge 2$), and Example 1 (`\label{example:2d:zcaq}`, Fig. 1 `\label{fig:2D-AACF:sum:2d:zcaq}`).

## Main declarations

- `Papers.arxiv_2308_06690.outerProdArray`, `Papers.arxiv_2308_06690.constructedArray1`,
  `Papers.arxiv_2308_06690.constructedArray2`, `Papers.arxiv_2308_06690.constructedArray3`,
  `Papers.arxiv_2308_06690.constructedArray4`: the four $L \times N$ arrays $\mathbf{X}_1,
  \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$ constructed in Theorem 1 (`\label{2D:ZCAQ:arrays}`,
  eq. (11)).
- `Papers.arxiv_2308_06690.genPoly2D_constructedArray1`,
  `Papers.arxiv_2308_06690.genPoly2D_constructedArray2`,
  `Papers.arxiv_2308_06690.genPoly2D_constructedArray3`,
  `Papers.arxiv_2308_06690.genPoly2D_constructedArray4`: $z$-domain generating polynomial
  factorizations eq. (11).
- `Papers.arxiv_2308_06690.sum_aperiodicAutoCorr2D_constructedArrays`,
  `Papers.arxiv_2308_06690.sum_aperiodicAutoCorrPoly2D_constructedArrays`,
  `Papers.arxiv_2308_06690.counterexample_zcaq_genPoly_neg_exp`: 2D-AACF sum factorization,
  repaired $z$-domain identity eq. (14), and counterexample to the
  literal $z_1^{-\tau_1}$ sign in eq. (14).
- `Papers.arxiv_2308_06690.theore_2_2D_ZCAQ`: Theorem 1, proving
  that $\{\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4\}$ is a 2D-ZCAQ of size
  $L \times N$ and 2D-ZCZ width $Z \times N$.
- `Papers.arxiv_2308_06690.even_of_isGolayComplementaryPair_isQarySequence`,
  `Papers.arxiv_2308_06690.isQaryArray_constructedArrays_lcm`: Remark 1 (line 204), proving
  that any $q_0$-phase 1D-GCP of length $N \ge 2$ automatically has even $q_0$ and yields
  $q$-phase 2D-ZCAQ arrays with $q = \mathrm{lcm}(q_0, q_1)$.
- `Papers.arxiv_2308_06690.isGolayComplementaryPair_example1XY`,
  `Papers.arxiv_2308_06690.isZComplementaryPair_example1AB`,
  `Papers.arxiv_2308_06690.is2DZCAQ_example1`,
  `Papers.arxiv_2308_06690.example1_sum_aperiodicAutoCorr2D_outOfZone`: Example 1 and Fig. 1.

## Source correspondence

- `2D-ZCAQ.tex`:
  - Section III (`\label{sec:prop}`, lines 174–269):
    - Theorem 1: `constructedArray1`, `constructedArray2`, `constructedArray3`,
      `constructedArray4`, `sum_aperiodicAutoCorr2D_constructedArrays`,
      `sum_aperiodicAutoCorrPoly2D_constructedArrays`, `theore_2_2D_ZCAQ`.
    - Remark 1 (line 204): `even_of_isGolayComplementaryPair_isQarySequence`,
      `isQaryArray_constructedArrays_lcm`.
    - Example 1 (`\label{example:2d:zcaq}`, Fig. 1 `\label{fig:2D-AACF:sum:2d:zcaq}`):
      `isGolayComplementaryPair_example1XY`, `isZComplementaryPair_example1AB`,
      `is2DZCAQ_example1`, `isQaryArray_example1Arrays`, `example1Arrays_pairwise_ne`,
      `example1_sum_aperiodicAutoCorr2D_outOfZone`.

## Formalization Notes

See `README.md#formalization-notes` for the $z_1^{-\tau_1}$ vs. $z_1^{+\tau_1}$ exponent sign
discrepancy in eq. (14) (`2D-ZCAQ.tex:198`) and its counterexample
`counterexample_zcaq_genPoly_neg_exp`.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_06690

/-! ### Outer-Product 2D Arrays and Constructed Array Quad -/

section ConstructedArrays

/-- Outer-product $L \times N$ 2D array $(\mathbf{u} \otimes \mathbf{v})_{i, j} = u_i v_j$ of a
length-$L$ sequence $\mathbf{u}$ and a length-$N$ sequence $\mathbf{v}$. -/
def outerProdArray {L N : ℕ} (u : Fin L → ℂ) (v : Fin N → ℂ) : Matrix (Fin L) (Fin N) ℂ :=
  Matrix.of fun i j ↦ u i * v j

/-- Entrywise evaluation of `outerProdArray`. -/
@[simp]
theorem outerProdArray_apply {L N : ℕ} (u : Fin L → ℂ) (v : Fin N → ℂ)
    (i : Fin L) (j : Fin N) :
    outerProdArray u v i j = u i * v j := by rfl

/-- Row of an outer-product array `outerProdArray u v` at index $i$ is $u_i \mathbf{v}$. -/
@[simp]
theorem outerProdArray_row {L N : ℕ} (u : Fin L → ℂ) (v : Fin N → ℂ) (i : Fin L) :
    outerProdArray u v i = fun j ↦ u i * v j := by rfl

/-- Column sequence of an outer-product array `outerProdArray u v` at index $j$ is
$v_j \mathbf{u}$. -/
@[simp]
theorem colSeq_outerProdArray {L N : ℕ} (u : Fin L → ℂ) (v : Fin N → ℂ) (j : Fin N) :
    colSeq (outerProdArray u v) j = fun i ↦ v j * u i := by
  ext i
  simp [colSeq_apply, mul_comm]

/-- The outer product of two constant-unit-norm 1D sequences is a unimodular 2D array. -/
theorem isUnimodular2D_outerProdArray {L N : ℕ} {u : Fin L → ℂ} {v : Fin N → ℂ}
    (hu : IsConstantUnitNorm u) (hv : IsConstantUnitNorm v) :
    IsUnimodular2D (outerProdArray u v) := by
  rw [isUnimodular2D_iff]
  intro i j
  rw [outerProdArray_apply, norm_mul, hu i, hv j, mul_one]

/-- The 2D generating polynomial of `outerProdArray u v` factors as $u(z_1) v(z_2)$. -/
theorem genPoly2D_outerProdArray {L N : ℕ} (u : Fin L → ℂ) (v : Fin N → ℂ) (z₁ z₂ : ℂ) :
    genPoly2D (outerProdArray u v) z₁ z₂ = genPoly1D u z₁ * genPoly1D v z₂ := by
  rw [genPoly2D_def, genPoly1D_def, genPoly1D_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [outerProdArray_apply]
  ring

/-- The 2D-ACCF of two outer-product arrays factors as the product of their 1D-ACCFs:
$\rho_{\mathbf{u} \otimes \mathbf{v}, \mathbf{u}' \otimes \mathbf{v}'}(\tau_1, \tau_2) =
\rho_{\mathbf{u}, \mathbf{u}'}(\tau_1) \rho_{\mathbf{v}, \mathbf{v}'}(\tau_2)$. -/
theorem aperiodicCrossCorr2D_outerProdArray {L N : ℕ}
    (u u' : Fin L → ℂ) (v v' : Fin N → ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D (outerProdArray u v) (outerProdArray u' v') τ₁ τ₂ =
      aperiodicCrossCorr u u' τ₁ * aperiodicCrossCorr v v' τ₂ := by
  rw [aperiodicCrossCorr2D_eq_sum_ite, aperiodicCrossCorr_eq_sum_ite, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  split_ifs
  · rw [outerProdArray_row, outerProdArray_row, aperiodicCrossCorr_smul]
  · simp

/-- The 2D-AACF of an outer-product array factors as the product of its 1D-AACFs:
$\rho_{\mathbf{u} \otimes \mathbf{v}}(\tau_1, \tau_2) =
\rho_{\mathbf{u}}(\tau_1) \rho_{\mathbf{v}}(\tau_2)$. -/
@[simp]
theorem aperiodicAutoCorr2D_outerProdArray {L N : ℕ}
    (u : Fin L → ℂ) (v : Fin N → ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D (outerProdArray u v) τ₁ τ₂ =
      aperiodicAutoCorr u τ₁ * aperiodicAutoCorr v τ₂ := by
  rw [aperiodicAutoCorr2D_def, aperiodicAutoCorr_apply, aperiodicAutoCorr_apply]
  exact aperiodicCrossCorr2D_outerProdArray u u v v τ₁ τ₂

/-- The 2D-AACF generating polynomial of `outerProdArray u v` factors as
$\rho_{\mathbf{u}}(z_1) \rho_{\mathbf{v}}(z_2)$. -/
theorem aperiodicAutoCorrPoly2D_outerProdArray {L N : ℕ}
    (u : Fin L → ℂ) (v : Fin N → ℂ) (z₁ z₂ : ℂ) :
    aperiodicAutoCorrPoly2D (outerProdArray u v) z₁ z₂ =
      aperiodicAutoCorrPoly1D u z₁ * aperiodicAutoCorrPoly1D v z₂ := by
  rw [aperiodicAutoCorrPoly2D_def, aperiodicAutoCorrPoly1D_def, aperiodicAutoCorrPoly1D_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  rw [aperiodicAutoCorr2D_outerProdArray]
  ring

/-- First constructed $L \times N$ array $\mathbf{X}_1$ (`\label{2D:ZCAQ:arrays}`, eq. (11)):
$X_1(z_1, z_2) = a(z_1) x(z_2)$, i.e., $(\mathbf{X}_1)_{i, j} = a_i x_j$. -/
def constructedArray1 {L N : ℕ} (a : Fin L → ℂ) (x : Fin N → ℂ) : Matrix (Fin L) (Fin N) ℂ :=
  outerProdArray a x

/-- Second constructed $L \times N$ array $\mathbf{X}_2$ (`\label{2D:ZCAQ:arrays}`, eq. (11)):
$X_2(z_1, z_2) = b(z_1) y(z_2)$, i.e., $(\mathbf{X}_2)_{i, j} = b_i y_j$. -/
def constructedArray2 {L N : ℕ} (b : Fin L → ℂ) (y : Fin N → ℂ) : Matrix (Fin L) (Fin N) ℂ :=
  outerProdArray b y

/-- Third constructed $L \times N$ array $\mathbf{X}_3$ (`\label{2D:ZCAQ:arrays}`, eq. (11)):
$X_3(z_1, z_2) = -a(z_1) \tilde{y}(z_2)$, i.e.,
$(\mathbf{X}_3)_{i, j} = -a_i \overline{y_{N - 1 - j}}$. -/
def constructedArray3 {L N : ℕ} (a : Fin L → ℂ) (y : Fin N → ℂ) : Matrix (Fin L) (Fin N) ℂ :=
  outerProdArray (fun i ↦ -a i) (conjRev y)

/-- Fourth constructed $L \times N$ array $\mathbf{X}_4$ (`\label{2D:ZCAQ:arrays}`, eq. (11)):
$X_4(z_1, z_2) = b(z_1) \tilde{x}(z_2)$, i.e.,
$(\mathbf{X}_4)_{i, j} = b_i \overline{x_{N - 1 - j}}$. -/
def constructedArray4 {L N : ℕ} (b : Fin L → ℂ) (x : Fin N → ℂ) : Matrix (Fin L) (Fin N) ℂ :=
  outerProdArray b (conjRev x)

/-- Entrywise evaluation of `constructedArray1`. -/
@[simp]
theorem constructedArray1_apply {L N : ℕ} (a : Fin L → ℂ) (x : Fin N → ℂ)
    (i : Fin L) (j : Fin N) :
    constructedArray1 a x i j = a i * x j := by rfl

/-- Entrywise evaluation of `constructedArray2`. -/
@[simp]
theorem constructedArray2_apply {L N : ℕ} (b : Fin L → ℂ) (y : Fin N → ℂ)
    (i : Fin L) (j : Fin N) :
    constructedArray2 b y i j = b i * y j := by rfl

/-- Entrywise evaluation of `constructedArray3`. -/
@[simp]
theorem constructedArray3_apply {L N : ℕ} (a : Fin L → ℂ) (y : Fin N → ℂ)
    (i : Fin L) (j : Fin N) :
    constructedArray3 a y i j = -a i * conjRev y j := by rfl

/-- Entrywise evaluation of `constructedArray4`. -/
@[simp]
theorem constructedArray4_apply {L N : ℕ} (b : Fin L → ℂ) (x : Fin N → ℂ)
    (i : Fin L) (j : Fin N) :
    constructedArray4 b x i j = b i * conjRev x j := by rfl

/-- Definitional formula for `constructedArray1`. -/
theorem constructedArray1_def {L N : ℕ} (a : Fin L → ℂ) (x : Fin N → ℂ) :
    constructedArray1 a x = outerProdArray a x := by rfl

/-- Definitional formula for `constructedArray2`. -/
theorem constructedArray2_def {L N : ℕ} (b : Fin L → ℂ) (y : Fin N → ℂ) :
    constructedArray2 b y = outerProdArray b y := by rfl

/-- Definitional formula for `constructedArray3`. -/
theorem constructedArray3_def {L N : ℕ} (a : Fin L → ℂ) (y : Fin N → ℂ) :
    constructedArray3 a y = outerProdArray (fun i ↦ -a i) (conjRev y) := by rfl

/-- Definitional formula for `constructedArray4`. -/
theorem constructedArray4_def {L N : ℕ} (b : Fin L → ℂ) (x : Fin N → ℂ) :
    constructedArray4 b x = outerProdArray b (conjRev x) := by rfl

/-- Generating polynomial identity $X_1(z_1, z_2) = a(z_1) x(z_2)$. -/
theorem genPoly2D_constructedArray1 {L N : ℕ} (a : Fin L → ℂ) (x : Fin N → ℂ) (z₁ z₂ : ℂ) :
    genPoly2D (constructedArray1 a x) z₁ z₂ = genPoly1D a z₁ * genPoly1D x z₂ :=
  genPoly2D_outerProdArray a x z₁ z₂

/-- Generating polynomial identity $X_2(z_1, z_2) = b(z_1) y(z_2)$. -/
theorem genPoly2D_constructedArray2 {L N : ℕ} (b : Fin L → ℂ) (y : Fin N → ℂ) (z₁ z₂ : ℂ) :
    genPoly2D (constructedArray2 b y) z₁ z₂ = genPoly1D b z₁ * genPoly1D y z₂ :=
  genPoly2D_outerProdArray b y z₁ z₂

/-- Generating polynomial identity $X_3(z_1, z_2) = -a(z_1) \tilde{y}(z_2)$. -/
theorem genPoly2D_constructedArray3 {L N : ℕ} (a : Fin L → ℂ) (y : Fin N → ℂ) (z₁ z₂ : ℂ) :
    genPoly2D (constructedArray3 a y) z₁ z₂ = -genPoly1D a z₁ * genPoly1D (conjRev y) z₂ := by
  rw [constructedArray3_def, genPoly2D_outerProdArray]
  congr 1
  simp [genPoly1D_def, ← Finset.sum_neg_distrib]

/-- Generating polynomial identity $X_4(z_1, z_2) = b(z_1) \tilde{x}(z_2)$. -/
theorem genPoly2D_constructedArray4 {L N : ℕ} (b : Fin L → ℂ) (x : Fin N → ℂ) (z₁ z₂ : ℂ) :
    genPoly2D (constructedArray4 b x) z₁ z₂ = genPoly1D b z₁ * genPoly1D (conjRev x) z₂ :=
  genPoly2D_outerProdArray b (conjRev x) z₁ z₂

/-- Unimodularity of `constructedArray1`. -/
theorem isUnimodular2D_constructedArray1 {L N : ℕ} {a : Fin L → ℂ} {x : Fin N → ℂ}
    (ha : IsConstantUnitNorm a) (hx : IsConstantUnitNorm x) :
    IsUnimodular2D (constructedArray1 a x) :=
  isUnimodular2D_outerProdArray ha hx

/-- Unimodularity of `constructedArray2`. -/
theorem isUnimodular2D_constructedArray2 {L N : ℕ} {b : Fin L → ℂ} {y : Fin N → ℂ}
    (hb : IsConstantUnitNorm b) (hy : IsConstantUnitNorm y) :
    IsUnimodular2D (constructedArray2 b y) :=
  isUnimodular2D_outerProdArray hb hy

/-- Unimodularity of `constructedArray3`. -/
theorem isUnimodular2D_constructedArray3 {L N : ℕ} {a : Fin L → ℂ} {y : Fin N → ℂ}
    (ha : IsConstantUnitNorm a) (hy : IsConstantUnitNorm y) :
    IsUnimodular2D (constructedArray3 a y) := by
  have hneg : IsConstantUnitNorm (fun i ↦ -a i) := fun i ↦ by rw [norm_neg, ha i]
  exact isUnimodular2D_outerProdArray hneg (isConstantUnitNorm_conjRev hy)

/-- Unimodularity of `constructedArray4`. -/
theorem isUnimodular2D_constructedArray4 {L N : ℕ} {b : Fin L → ℂ} {x : Fin N → ℂ}
    (hb : IsConstantUnitNorm b) (hx : IsConstantUnitNorm x) :
    IsUnimodular2D (constructedArray4 b x) :=
  isUnimodular2D_outerProdArray hb (isConstantUnitNorm_conjRev hx)

end ConstructedArrays

/-! ### 2D-AACF Factorization and Theorem 1 -/

section Theorem1Construction

/-- 2D-AACF of `constructedArray1`:
$\rho_{\mathbf{X}_1}(\tau_1, \tau_2) = \rho_{\mathbf{a}}(\tau_1) \rho_{\mathbf{x}}(\tau_2)$. -/
@[simp]
theorem aperiodicAutoCorr2D_constructedArray1 {L N : ℕ} (a : Fin L → ℂ) (x : Fin N → ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D (constructedArray1 a x) τ₁ τ₂ =
      aperiodicAutoCorr a τ₁ * aperiodicAutoCorr x τ₂ :=
  aperiodicAutoCorr2D_outerProdArray a x τ₁ τ₂

/-- 2D-AACF of `constructedArray2`:
$\rho_{\mathbf{X}_2}(\tau_1, \tau_2) = \rho_{\mathbf{b}}(\tau_1) \rho_{\mathbf{y}}(\tau_2)$. -/
@[simp]
theorem aperiodicAutoCorr2D_constructedArray2 {L N : ℕ} (b : Fin L → ℂ) (y : Fin N → ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D (constructedArray2 b y) τ₁ τ₂ =
      aperiodicAutoCorr b τ₁ * aperiodicAutoCorr y τ₂ :=
  aperiodicAutoCorr2D_outerProdArray b y τ₁ τ₂

/-- 2D-AACF of `constructedArray3`:
$\rho_{\mathbf{X}_3}(\tau_1, \tau_2) = \rho_{\mathbf{a}}(\tau_1) \rho_{\mathbf{y}}(\tau_2)$. -/
@[simp]
theorem aperiodicAutoCorr2D_constructedArray3 {L N : ℕ} (a : Fin L → ℂ) (y : Fin N → ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D (constructedArray3 a y) τ₁ τ₂ =
      aperiodicAutoCorr a τ₁ * aperiodicAutoCorr y τ₂ := by
  rw [constructedArray3_def, aperiodicAutoCorr2D_outerProdArray,
    aperiodicAutoCorr_neg_seq, aperiodicAutoCorr_conjRev]

/-- 2D-AACF of `constructedArray4`:
$\rho_{\mathbf{X}_4}(\tau_1, \tau_2) = \rho_{\mathbf{b}}(\tau_1) \rho_{\mathbf{x}}(\tau_2)$. -/
@[simp]
theorem aperiodicAutoCorr2D_constructedArray4 {L N : ℕ} (b : Fin L → ℂ) (x : Fin N → ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D (constructedArray4 b x) τ₁ τ₂ =
      aperiodicAutoCorr b τ₁ * aperiodicAutoCorr x τ₂ := by
  rw [constructedArray4_def, aperiodicAutoCorr2D_outerProdArray, aperiodicAutoCorr_conjRev]

/-- Exact factorization of the sum of 2D-AACFs of the four constructed arrays:
$\sum_{m=1}^4 \rho_{\mathbf{X}_m}(\tau_1, \tau_2) =
(\rho_{\mathbf{a}}(\tau_1) + \rho_{\mathbf{b}}(\tau_1))
(\rho_{\mathbf{x}}(\tau_2) + \rho_{\mathbf{y}}(\tau_2))$. -/
theorem sum_aperiodicAutoCorr2D_constructedArrays {L N : ℕ}
    (a b : Fin L → ℂ) (x y : Fin N → ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D (constructedArray1 a x) τ₁ τ₂ +
      aperiodicAutoCorr2D (constructedArray2 b y) τ₁ τ₂ +
      aperiodicAutoCorr2D (constructedArray3 a y) τ₁ τ₂ +
      aperiodicAutoCorr2D (constructedArray4 b x) τ₁ τ₂ =
        (aperiodicAutoCorr a τ₁ + aperiodicAutoCorr b τ₁) *
          (aperiodicAutoCorr x τ₂ + aperiodicAutoCorr y τ₂) := by
  simp only [aperiodicAutoCorr2D_constructedArray1, aperiodicAutoCorr2D_constructedArray2,
    aperiodicAutoCorr2D_constructedArray3, aperiodicAutoCorr2D_constructedArray4]
  ring

/-- Polynomial ($z$-domain) identity (`\label{2D:AACF:sum:Quad}`, repaired positive-exponent form
of eq. (14) in the proof of Theorem 1, `2D-ZCAQ.tex:198`):
$\sum_{m=1}^4 \rho_{\mathbf{X}_m}(z_1, z_2) = 4 N L + \sum_{Z \le \lvert \tau_1 \rvert < L}
2 N (\rho_{\mathbf{a}}(\tau_1) + \rho_{\mathbf{b}}(\tau_1)) z_1^{\tau_1}$. -/
theorem sum_aperiodicAutoCorrPoly2D_constructedArrays {L N Z : ℕ}
    (hN : 1 ≤ N) (hZ : 1 ≤ Z) (hZL : Z ≤ L)
    {x y : Fin N → ℂ} {a b : Fin L → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (ha : IsConstantUnitNorm a) (hb : IsConstantUnitNorm b)
    (hxy : IsGolayComplementaryPair x y)
    (hab : InformationTheory.IsZComplementaryPair L Z a b) (z₁ z₂ : ℂ) :
    aperiodicAutoCorrPoly2D (constructedArray1 a x) z₁ z₂ +
      aperiodicAutoCorrPoly2D (constructedArray2 b y) z₁ z₂ +
      aperiodicAutoCorrPoly2D (constructedArray3 a y) z₁ z₂ +
      aperiodicAutoCorrPoly2D (constructedArray4 b x) z₁ z₂ =
        4 * (N : ℂ) * (L : ℂ) +
          ∑ τ₁ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).filter (fun τ₁ : ℤ ↦ (Z : ℤ) ≤ |τ₁|),
            2 * (N : ℂ) * (aperiodicAutoCorr a τ₁ + aperiodicAutoCorr b τ₁) * z₁ ^ τ₁ := by
  have hX3 : aperiodicAutoCorrPoly2D (constructedArray3 a y) z₁ z₂ =
      aperiodicAutoCorrPoly1D a z₁ * aperiodicAutoCorrPoly1D y z₂ := by
    rw [constructedArray3_def, aperiodicAutoCorrPoly2D_outerProdArray,
      aperiodicAutoCorrPoly1D_conjRev]
    congr 1
    simp only [aperiodicAutoCorrPoly1D_def, aperiodicAutoCorr_neg_seq]
  have hX4 : aperiodicAutoCorrPoly2D (constructedArray4 b x) z₁ z₂ =
      aperiodicAutoCorrPoly1D b z₁ * aperiodicAutoCorrPoly1D x z₂ := by
    rw [constructedArray4_def, aperiodicAutoCorrPoly2D_outerProdArray,
      aperiodicAutoCorrPoly1D_conjRev]
  rw [constructedArray1_def, aperiodicAutoCorrPoly2D_outerProdArray,
    constructedArray2_def, aperiodicAutoCorrPoly2D_outerProdArray, hX3, hX4]
  have hfact :
      aperiodicAutoCorrPoly1D a z₁ * aperiodicAutoCorrPoly1D x z₂ +
        aperiodicAutoCorrPoly1D b z₁ * aperiodicAutoCorrPoly1D y z₂ +
        aperiodicAutoCorrPoly1D a z₁ * aperiodicAutoCorrPoly1D y z₂ +
        aperiodicAutoCorrPoly1D b z₁ * aperiodicAutoCorrPoly1D x z₂ =
      (aperiodicAutoCorrPoly1D x z₂ + aperiodicAutoCorrPoly1D y z₂) *
        (aperiodicAutoCorrPoly1D a z₁ + aperiodicAutoCorrPoly1D b z₁) := by ring
  rw [hfact, aperiodicAutoCorrPoly1D_add_of_isGCP hN hx hy hxy z₂,
    aperiodicAutoCorrPoly1D_add_of_isZCP hZ hZL ha hb hab z₁, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun τ₁ _ ↦ by ring

/-- **Errata counterexample** (`2D-ZCAQ.tex:198`):
Pairing the four-phase $(4, 2)$-ZCP from `counterexample_zcp_genPoly_neg_exp` with the binary
length-$2$ GCP $(\mathbf{x}, \mathbf{y}) = ([1, 1], [1, -1])$ at $z_1 = 2, z_2 = 1$ refutes the
literal $z_1^{-\tau_1}$ sign in eq. (14). -/
theorem counterexample_zcaq_genPoly_neg_exp :
    ∃ (x y : Fin 2 → ℂ) (a b : Fin 4 → ℂ),
      IsQarySequence 2 2 x ∧ IsQarySequence 2 2 y ∧
      IsQarySequence 4 4 a ∧ IsQarySequence 4 4 b ∧
      IsGolayComplementaryPair x y ∧
      InformationTheory.IsZComplementaryPair 4 2 a b ∧
      ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧
        aperiodicAutoCorrPoly2D (constructedArray1 a x) z₁ z₂ +
          aperiodicAutoCorrPoly2D (constructedArray2 b y) z₁ z₂ +
          aperiodicAutoCorrPoly2D (constructedArray3 a y) z₁ z₂ +
          aperiodicAutoCorrPoly2D (constructedArray4 b x) z₁ z₂ ≠
        4 * (2 : ℂ) * (4 : ℂ) +
          ∑ τ₁ ∈ (Finset.Icc (-(4 : ℤ) + 1) ((4 : ℤ) - 1)).filter (fun τ₁ : ℤ ↦ (2 : ℤ) ≤ |τ₁|),
            2 * (2 : ℂ) * (aperiodicAutoCorr a τ₁ + aperiodicAutoCorr b τ₁) * z₁ ^ (-τ₁) := by
  obtain ⟨a, b, haQ, hbQ, haU, hbU, habZCP, z₁, hz₁, hne⟩ := counterexample_zcp_genPoly_neg_exp
  let x : Fin 2 → ℂ := ![1, 1]
  let y : Fin 2 → ℂ := ![1, -1]
  have hxQ : IsQarySequence 2 2 x := by
    rw [isQarySequence_iff_pow_eq_one (by omega)]
    intro j
    fin_cases j <;> norm_num [x]
  have hyQ : IsQarySequence 2 2 y := by
    rw [isQarySequence_iff_pow_eq_one (by omega)]
    intro j
    fin_cases j <;> norm_num [y]
  have hxyGCP : IsGolayComplementaryPair x y := by
    rw [isGolayComplementaryPair_iff_pos]
    intro τ h0 hlt
    have hτ : τ = 1 := by omega
    subst hτ
    rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [x, y]
  refine ⟨x, y, a, b, hxQ, hyQ, haQ, hbQ, hxyGCP, habZCP, z₁, 1, hz₁, one_ne_zero, ?_⟩
  rw [sum_aperiodicAutoCorrPoly2D_constructedArrays (by omega) (by omega) (by omega)
    hxQ.isConstantUnitNorm hyQ.isConstantUnitNorm haU hbU hxyGCP habZCP z₁ 1]
  intro heq
  apply hne
  rw [← aperiodicAutoCorrPoly1D_eq_mul a hz₁, ← aperiodicAutoCorrPoly1D_eq_mul b hz₁,
    aperiodicAutoCorrPoly1D_add_of_isZCP (by omega) (by omega) haU hbU habZCP z₁]
  have hmul :
      2 * (2 : ℂ) * (2 * (4 : ℂ) +
        ∑ τ₁ ∈ (Finset.Icc (-((4 : ℕ) : ℤ) + 1) (((4 : ℕ) : ℤ) - 1)).filter
            (fun τ₁ : ℤ ↦ ((2 : ℕ) : ℤ) ≤ |τ₁|),
          (aperiodicAutoCorr a τ₁ + aperiodicAutoCorr b τ₁) * z₁ ^ τ₁) =
      2 * (2 : ℂ) * (2 * (4 : ℂ) +
        ∑ τ₁ ∈ (Finset.Icc (-(4 : ℤ) + 1) ((4 : ℤ) - 1)).filter (fun τ₁ : ℤ ↦ (2 : ℤ) ≤ |τ₁|),
          (aperiodicAutoCorr a τ₁ + aperiodicAutoCorr b τ₁) * z₁ ^ (-τ₁)) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    convert heq using 1
    · congr 1
      · ring
      · refine Finset.sum_congr rfl fun τ₁ _ ↦ by ring
    · congr 1
      · ring
      · refine Finset.sum_congr rfl fun τ₁ _ ↦ by ring
  exact mul_left_cancel₀ (by norm_num : (2 * (2 : ℂ)) ≠ 0) hmul

/-- Theorem 1: Given a unimodular 1D-GCP $(\mathbf{x}, \mathbf{y})$ of
length $N$ and a unimodular 1D $(L, Z)$-ZCP $(\mathbf{a}, \mathbf{b})$ with $Z \le L$, the four
constructed $L \times N$ arrays $\{\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4\}$ form
a 2D-ZCAQ with array size $L \times N$ and 2D-ZCZ width $Z \times N$. -/
theorem theore_2_2D_ZCAQ {L N Z : ℕ} (hZL : Z ≤ L)
    {x y : Fin N → ℂ} {a b : Fin L → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (ha : IsConstantUnitNorm a) (hb : IsConstantUnitNorm b)
    (hxy : IsGolayComplementaryPair x y)
    (hab : InformationTheory.IsZComplementaryPair L Z a b) :
    Is2DZCAQ L N Z N
      (constructedArray1 a x) (constructedArray2 b y)
      (constructedArray3 a y) (constructedArray4 b x) := by
  have hzcz := (isZComplementaryPair_iff_golay a b).mp hab
  rw [is2DZCAQ_iff]
  refine ⟨isUnimodular2D_constructedArray1 ha hx,
    isUnimodular2D_constructedArray2 hb hy,
    isUnimodular2D_constructedArray3 ha hy,
    isUnimodular2D_constructedArray4 hb hx,
    hZL, le_refl N, ?_, ?_⟩
  · rw [sum_aperiodicAutoCorr2D_constructedArrays, ha.aperiodicAutoCorr_zero,
      hb.aperiodicAutoCorr_zero, hx.aperiodicAutoCorr_zero, hy.aperiodicAutoCorr_zero]
    ring
  · intro τ₁ τ₂ hτ₁ hτ₂ hne
    rw [sum_aperiodicAutoCorr2D_constructedArrays]
    by_cases hτ₂0 : τ₂ = 0
    · subst hτ₂0
      have hτ₁0 : τ₁ ≠ 0 := fun h0 ↦ hne (Prod.ext h0 rfl)
      have hab0 : aperiodicAutoCorr a τ₁ + aperiodicAutoCorr b τ₁ = 0 :=
        hzcz τ₁ (abs_pos.mpr hτ₁0) (by omega)
      rw [hab0, zero_mul]
    · rw [hxy τ₂ hτ₂0, mul_zero]

end Theorem1Construction

/-! ### Remark 1: Phase Count $q = \mathrm{lcm}(q_0, q_1)$ -/

section PhaseCountRemark

/-- Any $q_0$-ary 1D-GCP $(\mathbf{x}, \mathbf{y})$ of length $N \ge 2$ with $q_0 \ge 1$
necessarily has an even number of phases $q_0$: at lag $\tau = N - 1$,
$x_0 \overline{x_{N-1}} + y_0 \overline{y_{N-1}} = 0$ forces $(-1)^{q_0} = 1$. -/
theorem even_of_isGolayComplementaryPair_isQarySequence {q₀ N : ℕ} (hq₀ : 1 ≤ q₀) (hN : 2 ≤ N)
    {x y : Fin N → ℂ} (hx : IsQarySequence q₀ N x) (hy : IsQarySequence q₀ N y)
    (hxy : IsGolayComplementaryPair x y) : Even q₀ := by
  rw [isQarySequence_iff_pow_eq_one hq₀] at hx hy
  have hlag := hxy ((N : ℤ) - 1) (by omega)
  have hpos : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
  have hlt : (N : ℤ) - 1 < (N : ℤ) := by omega
  have hnat : ((N : ℤ) - 1).natAbs = N - 1 := by omega
  have hterm : ∀ u : Fin N → ℂ,
      aperiodicAutoCorr u ((N : ℤ) - 1) = u ⟨0, by omega⟩ * star (u ⟨N - 1, by omega⟩) := by
    intro u
    rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg u u hpos hlt]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N - ((N : ℤ) - 1).natAbs))]
    · simp only [zero_add, hnat]
    · intro i _ hi
      exfalso
      apply hi
      ext
      have hiLt : i.1 < N - ((N : ℤ) - 1).natAbs := i.isLt
      omega
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hterm x, hterm y] at hlag
  have hneg : y ⟨0, by omega⟩ * star (y ⟨N - 1, by omega⟩) =
      -(x ⟨0, by omega⟩ * star (x ⟨N - 1, by omega⟩)) := eq_neg_of_add_eq_zero_right hlag
  have hpow : (y ⟨0, by omega⟩ * star (y ⟨N - 1, by omega⟩)) ^ q₀ = 1 := by
    rw [mul_pow, ← star_pow, hy ⟨0, by omega⟩, hy ⟨N - 1, by omega⟩, star_one, mul_one]
  have hpow' : (x ⟨0, by omega⟩ * star (x ⟨N - 1, by omega⟩)) ^ q₀ = 1 := by
    rw [mul_pow, ← star_pow, hx ⟨0, by omega⟩, hx ⟨N - 1, by omega⟩, star_one, mul_one]
  rw [hneg, neg_pow, hpow', mul_one] at hpow
  rcases Nat.even_or_odd q₀ with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hpow
    norm_num at hpow

/-- Outer product of a $q_1$-ary sequence and a $q_0$-ary sequence is a
$\mathrm{lcm}(q_0, q_1)$-ary 2D array. -/
theorem isQaryArray_outerProdArray_lcm {q₀ q₁ L N : ℕ} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {u : Fin L → ℂ} {v : Fin N → ℂ}
    (hu : IsQarySequence q₁ L u) (hv : IsQarySequence q₀ N v) :
    IsQaryArray (Nat.lcm q₀ q₁) L N (outerProdArray u v) := by
  have hlcmPos : 1 ≤ Nat.lcm q₀ q₁ := Nat.lcm_pos (by omega) (by omega)
  have hu' := (isQarySequence_iff_pow_eq_one hlcmPos u).mp
    (isQarySequence_of_dvd hq₁ hlcmPos (Nat.dvd_lcm_right q₀ q₁) hu)
  have hv' := (isQarySequence_iff_pow_eq_one hlcmPos v).mp
    (isQarySequence_of_dvd hq₀ hlcmPos (Nat.dvd_lcm_left q₀ q₁) hv)
  rw [isQaryArray_iff_pow_eq_one hlcmPos]
  intro i j
  rw [outerProdArray_apply, mul_pow, hu' i, hv' j, mul_one]

/-- Remark 1 (Section III, line 204): If the seed 1D-GCP $(\mathbf{x}, \mathbf{y})$ of length
$N \ge 2$ has $q_0 \ge 1$ phases and the seed 1D-ZCP $(\mathbf{a}, \mathbf{b})$ has $q_1 \ge 1$
phases, then all four constructed arrays $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$
have $q = \mathrm{lcm}(q_0, q_1)$ phases (with evenness of $q$ derived automatically from the
seed 1D-GCP). -/
theorem isQaryArray_constructedArrays_lcm {q₀ q₁ L N : ℕ}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hN : 2 ≤ N)
    {x y : Fin N → ℂ} {a b : Fin L → ℂ}
    (hx : IsQarySequence q₀ N x) (hy : IsQarySequence q₀ N y)
    (ha : IsQarySequence q₁ L a) (hb : IsQarySequence q₁ L b)
    (hxy : IsGolayComplementaryPair x y) :
    IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray1 a x) ∧
      IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray2 b y) ∧
      IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray3 a y) ∧
      IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray4 b x) := by
  have heven0 : Even q₀ := even_of_isGolayComplementaryPair_isQarySequence hq₀ hN hx hy hxy
  have heven : Even (Nat.lcm q₀ q₁) :=
    even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp heven0) (Nat.dvd_lcm_left q₀ q₁))
  have hlcmPos : 1 ≤ Nat.lcm q₀ q₁ := Nat.lcm_pos (by omega) (by omega)
  refine ⟨isQaryArray_outerProdArray_lcm hq₀ hq₁ ha hx,
    isQaryArray_outerProdArray_lcm hq₀ hq₁ hb hy, ?_,
    isQaryArray_outerProdArray_lcm hq₀ hq₁ hb (isQarySequence_conjRev hq₀ hx)⟩
  have ha' := (isQarySequence_iff_pow_eq_one hlcmPos a).mp
    (isQarySequence_of_dvd hq₁ hlcmPos (Nat.dvd_lcm_right q₀ q₁) ha)
  have hy' := (isQarySequence_iff_pow_eq_one hlcmPos (conjRev y)).mp
    (isQarySequence_of_dvd hq₀ hlcmPos (Nat.dvd_lcm_left q₀ q₁) (isQarySequence_conjRev hq₀ hy))
  rw [isQaryArray_iff_pow_eq_one hlcmPos]
  intro i j
  rw [constructedArray3_apply, mul_pow, heven.neg_pow, ha' i, hy' j, mul_one]

end PhaseCountRemark

/-! ### Example 1 (`\label{example:2d:zcaq}`, $7 \times 3$ Four-Phase 2D-ZCAQ) -/

section Example1

/-- Seed length-$3$ four-phase GCP sequence $\mathbf{x} = [+1, +1, -1]$ from Example 1. -/
def example1X : Fin 3 → ℂ := ![1, 1, -1]

/-- Seed length-$3$ four-phase GCP sequence $\mathbf{y} = [+1, i, +1]$ from Example 1. -/
def example1Y : Fin 3 → ℂ := ![1, Complex.I, 1]

/-- Seed binary $(7, 4)$-ZCP sequence $\mathbf{a} = [+1, +1, +1, +1, -1, -1, +1]$ from Example 1. -/
def example1A : Fin 7 → ℂ := ![1, 1, 1, 1, -1, -1, 1]

/-- Seed binary $(7, 4)$-ZCP sequence $\mathbf{b} = [+1, +1, -1, +1, -1, +1, +1]$ from Example 1. -/
def example1B : Fin 7 → ℂ := ![1, 1, -1, 1, -1, 1, 1]

/-- Evaluation of `example1X`. -/
theorem example1X_def : example1X = ![1, 1, -1] := by rfl

/-- Evaluation of `example1Y`. -/
theorem example1Y_def : example1Y = ![1, Complex.I, 1] := by rfl

/-- Evaluation of `example1A`. -/
theorem example1A_def : example1A = ![1, 1, 1, 1, -1, -1, 1] := by rfl

/-- Evaluation of `example1B`. -/
theorem example1B_def : example1B = ![1, 1, -1, 1, -1, 1, 1] := by rfl

/-- $N = 3$ is an admissible four-phase complex Golay sequence length ($a = u = c = d = e = 0,
b = 1$). -/
theorem isComplexGolayLength_three : IsComplexGolayLength 3 := by
  rw [isComplexGolayLength_iff]
  exact ⟨0, 1, 0, 0, 0, 0, by omega, by omega, by norm_num⟩

/-- Example 1 sequence $\mathbf{x}$ is a $4$-ary sequence. -/
theorem isQarySequence_example1X : IsQarySequence 4 3 example1X := by
  rw [isQarySequence_iff_pow_eq_one (by omega)]
  intro j
  fin_cases j <;> norm_num [example1X_def]

/-- Example 1 sequence $\mathbf{y}$ is a $4$-ary sequence. -/
theorem isQarySequence_example1Y : IsQarySequence 4 3 example1Y := by
  rw [isQarySequence_iff_pow_eq_one (by omega)]
  intro j
  fin_cases j
  · norm_num [example1Y_def]
  · rw [example1Y_def]
    change Complex.I ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]
    norm_num
  · norm_num [example1Y_def]

/-- Example 1 sequence $\mathbf{a}$ is a binary ($2$-ary) sequence. -/
theorem isQarySequence_example1A : IsQarySequence 2 7 example1A := by
  rw [isQarySequence_iff_pow_eq_one (by omega)]
  intro j
  fin_cases j <;> norm_num [example1A_def]

/-- Example 1 sequence $\mathbf{b}$ is a binary ($2$-ary) sequence. -/
theorem isQarySequence_example1B : IsQarySequence 2 7 example1B := by
  rw [isQarySequence_iff_pow_eq_one (by omega)]
  intro j
  fin_cases j <;> norm_num [example1B_def]

/-- Verification that $(\mathbf{x}, \mathbf{y}) = ([+1, +1, -1], [+1, i, +1])$ in Example 1 is a
length-$3$ Golay complementary pair. -/
theorem isGolayComplementaryPair_example1XY : IsGolayComplementaryPair example1X example1Y := by
  rw [isGolayComplementaryPair_iff_pos]
  intro τ h0 hlt
  have hτ : τ = 1 ∨ τ = 2 := by omega
  rcases hτ with rfl | rfl
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_two, example1X_def, example1Y_def]
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [example1X_def, example1Y_def]

/-- Out-of-zone 1D-AACF sums of the binary $(7, 4)$-ZCP $(\mathbf{a}, \mathbf{b})$ in Example 1 at
shifts $\tau = 1, 2, 3, 4, 5, 6$. -/
theorem example1AB_aperiodicAutoCorr_add :
    (aperiodicAutoCorr example1A 1 + aperiodicAutoCorr example1B 1 = 0) ∧
      (aperiodicAutoCorr example1A 2 + aperiodicAutoCorr example1B 2 = 0) ∧
      (aperiodicAutoCorr example1A 3 + aperiodicAutoCorr example1B 3 = 0) ∧
      (aperiodicAutoCorr example1A 4 + aperiodicAutoCorr example1B 4 = -2) ∧
      (aperiodicAutoCorr example1A 5 + aperiodicAutoCorr example1B 5 = 2) ∧
      (aperiodicAutoCorr example1A 6 + aperiodicAutoCorr example1B 6 = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_six, example1A_def, example1B_def]
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_five, example1A_def, example1B_def]
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_four, example1A_def, example1B_def]
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_three, example1A_def, example1B_def]
    norm_num
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_two, example1A_def, example1B_def]
    norm_num
  · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [example1A_def, example1B_def]
    norm_num

/-- Verification that $(\mathbf{a}, \mathbf{b})$ in Example 1 is a binary $(7, 4)$-ZCP. -/
theorem isZComplementaryPair_example1AB :
    InformationTheory.IsZComplementaryPair 7 4 example1A example1B := by
  refine isZComplementaryPair_of_pos_golay fun τ h0 hlt ↦ ?_
  have hτ : τ = 1 ∨ τ = 2 ∨ τ = 3 := by omega
  rcases hτ with rfl | rfl | rfl
  · exact example1AB_aperiodicAutoCorr_add.1
  · exact example1AB_aperiodicAutoCorr_add.2.1
  · exact example1AB_aperiodicAutoCorr_add.2.2.1

/-- First $7 \times 3$ array $\mathbf{X}_1$ of Example 1. -/
def example1Array1 : Matrix (Fin 7) (Fin 3) ℂ :=
  constructedArray1 example1A example1X

/-- Second $7 \times 3$ array $\mathbf{X}_2$ of Example 1. -/
def example1Array2 : Matrix (Fin 7) (Fin 3) ℂ :=
  constructedArray2 example1B example1Y

/-- Third $7 \times 3$ array $\mathbf{X}_3$ of Example 1. -/
def example1Array3 : Matrix (Fin 7) (Fin 3) ℂ :=
  constructedArray3 example1A example1Y

/-- Fourth $7 \times 3$ array $\mathbf{X}_4$ of Example 1. -/
def example1Array4 : Matrix (Fin 7) (Fin 3) ℂ :=
  constructedArray4 example1B example1X

/-- Example 1: The four constructed $7 \times 3$ arrays
$\{\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4\}$ form a $4$-ary 2D-ZCAQ with array size
$7 \times 3$ and 2D-ZCZ width $4 \times 3$. -/
theorem is2DZCAQ_example1 :
    Is2DZCAQ 7 3 4 3 example1Array1 example1Array2 example1Array3 example1Array4 :=
  theore_2_2D_ZCAQ (by omega)
    isQarySequence_example1X.isConstantUnitNorm isQarySequence_example1Y.isConstantUnitNorm
    isQarySequence_example1A.isConstantUnitNorm isQarySequence_example1B.isConstantUnitNorm
    isGolayComplementaryPair_example1XY isZComplementaryPair_example1AB

/-- All four $7 \times 3$ arrays in Example 1 have $q = \mathrm{lcm}(4, 2) = 4$ phases. -/
theorem isQaryArray_example1Arrays :
    IsQaryArray 4 7 3 example1Array1 ∧ IsQaryArray 4 7 3 example1Array2 ∧
      IsQaryArray 4 7 3 example1Array3 ∧ IsQaryArray 4 7 3 example1Array4 := by
  have hlcm : Nat.lcm 4 2 = 4 := by decide
  rw [← hlcm]
  exact isQaryArray_constructedArrays_lcm (by omega) (by omega) (by omega)
    isQarySequence_example1X isQarySequence_example1Y
    isQarySequence_example1A isQarySequence_example1B
    isGolayComplementaryPair_example1XY

/-- Exact entrywise certification of the four transposed $3 \times 7$ matrices
$\mathbf{X}_1^T, \mathbf{X}_2^T, \mathbf{X}_3^T, \mathbf{X}_4^T$ displayed in Example 1
(`2D-ZCAQ.tex:210-226`). -/
theorem example1Arrays_transpose_entries :
    example1Array1.transpose =
      !![1, 1, 1, 1, -1, -1, 1;
         1, 1, 1, 1, -1, -1, 1;
         -1, -1, -1, -1, 1, 1, -1] ∧
    example1Array2.transpose =
      !![1, 1, -1, 1, -1, 1, 1;
         Complex.I, Complex.I, -Complex.I, Complex.I, -Complex.I, Complex.I, Complex.I;
         1, 1, -1, 1, -1, 1, 1] ∧
    example1Array3.transpose =
      !![-1, -1, -1, -1, 1, 1, -1;
         Complex.I, Complex.I, Complex.I, Complex.I, -Complex.I, -Complex.I, Complex.I;
         -1, -1, -1, -1, 1, 1, -1] ∧
    example1Array4.transpose =
      !![-1, -1, 1, -1, 1, -1, -1;
         1, 1, -1, 1, -1, 1, 1;
         1, 1, -1, 1, -1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext j i
    fin_cases j <;> fin_cases i <;>
      simp [example1Array1, example1Array2, example1Array3, example1Array4,
        example1A_def, example1B_def, example1X_def, example1Y_def]

/-- The four $7 \times 3$ arrays $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$ in
Example 1 are pairwise distinct. -/
theorem example1Arrays_pairwise_ne :
    example1Array1 ≠ example1Array2 ∧ example1Array1 ≠ example1Array3 ∧
      example1Array1 ≠ example1Array4 ∧ example1Array2 ≠ example1Array3 ∧
      example1Array2 ≠ example1Array4 ∧ example1Array3 ≠ example1Array4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h20 := congrArg (fun M : Matrix (Fin 7) (Fin 3) ℂ ↦ (M 2 0).re) h
    norm_num [example1Array1, example1Array2, example1A_def, example1B_def,
      example1X_def, example1Y_def] at h20
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 7) (Fin 3) ℂ ↦ (M 0 0).re) h
    norm_num [example1Array1, example1Array3, example1A_def,
      example1X_def, example1Y_def] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 7) (Fin 3) ℂ ↦ (M 0 0).re) h
    norm_num [example1Array1, example1Array4, example1A_def, example1B_def,
      example1X_def] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 7) (Fin 3) ℂ ↦ (M 0 0).re) h
    norm_num [example1Array2, example1Array3, example1A_def, example1B_def,
      example1Y_def] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 7) (Fin 3) ℂ ↦ (M 0 0).re) h
    norm_num [example1Array2, example1Array4, example1B_def,
      example1X_def, example1Y_def] at h00
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 7) (Fin 3) ℂ ↦ (M 0 1).im) h
    norm_num [example1Array3, example1Array4, example1A_def, example1B_def,
      example1X_def, example1Y_def] at h01

/-- Exact 2D-AACF sum values for Example 1 (`\label{example:2d:zcaq}`, Fig. 1
`\label{fig:2D-AACF:sum:2d:zcaq}`): peak value $84$ at $(0, 0)$ and sidelobe values $-12, 12, 12$
(magnitude $12$) at $(\tau_1, \tau_2) = (4, 0), (5, 0), (6, 0)$. -/
theorem example1_sum_aperiodicAutoCorr2D_outOfZone :
    (aperiodicAutoCorr2D example1Array1 0 0 + aperiodicAutoCorr2D example1Array2 0 0 +
      aperiodicAutoCorr2D example1Array3 0 0 + aperiodicAutoCorr2D example1Array4 0 0 = 84) ∧
    (aperiodicAutoCorr2D example1Array1 4 0 + aperiodicAutoCorr2D example1Array2 4 0 +
      aperiodicAutoCorr2D example1Array3 4 0 + aperiodicAutoCorr2D example1Array4 4 0 = -12) ∧
    (aperiodicAutoCorr2D example1Array1 5 0 + aperiodicAutoCorr2D example1Array2 5 0 +
      aperiodicAutoCorr2D example1Array3 5 0 + aperiodicAutoCorr2D example1Array4 5 0 = 12) ∧
    (aperiodicAutoCorr2D example1Array1 6 0 + aperiodicAutoCorr2D example1Array2 6 0 +
      aperiodicAutoCorr2D example1Array3 6 0 + aperiodicAutoCorr2D example1Array4 6 0 = 12) := by
  have hxy0 : aperiodicAutoCorr example1X 0 + aperiodicAutoCorr example1Y 0 = 6 := by
    rw [isQarySequence_example1X.isConstantUnitNorm.aperiodicAutoCorr_zero,
      isQarySequence_example1Y.isConstantUnitNorm.aperiodicAutoCorr_zero]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ((is2DZCAQ_iff _ _ _ _ _ _ _ _).mp is2DZCAQ_example1).2.2.2.2.2.2.1
    norm_num at h
    exact h
  · rw [example1Array1, example1Array2, example1Array3, example1Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, hxy0,
      example1AB_aperiodicAutoCorr_add.2.2.2.1]
    norm_num
  · rw [example1Array1, example1Array2, example1Array3, example1Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, hxy0,
      example1AB_aperiodicAutoCorr_add.2.2.2.2.1]
    norm_num
  · rw [example1Array1, example1Array2, example1Array3, example1Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, hxy0,
      example1AB_aperiodicAutoCorr_add.2.2.2.2.2]
    norm_num

end Example1

end Papers.arxiv_2308_06690
