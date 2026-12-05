module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Deanna
   Needell, Mojtaba Soltanalian, "One-Bit Quadratic Compressed Sensing: From Sample Abundance to
   Linear Feasibility", arXiv:2303.09594 (v1), https://arxiv.org/abs/2303.09594. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# SKM and Block SKM Algorithms for Linear Feasibility

This module formalizes Sections IV-A and IV-B of Eamaz, Yeganegi, Needell, and Soltanalian
(`arXiv:2303.09594v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Positive-part residual and single-row SKM (Section IV-A)**: equivalence
   `B *ᵥ x ≤ b ↔ Matrix.posPartVec (B *ᵥ x - b) = 0`, mixed equality/inequality residual
   `skmMixedBeta`, single-row update `skmSingleStep` linked to `Matrix.kaczmarzStep`, Fejér
   monotonicity for `0 ≤ lam ≤ 2`, and Motzkin maximum-residual selection.
2. **Block partition and Frobenius selection probabilities (Section IV-B, Step 1)**: stacked
   block matrix `stackedBlocks`, total squared Frobenius norm `blockFrobSq`, and normalized block
   selection probabilities `blockSelectProb` summing to `1`.
3. **Residual sorting and top-`k'` row selection (Section IV-B, Steps 2–4)**: non-increasing
   residual permutation `sortedRowPerm` via `Tuple.sortDesc` and top-`k'` subproblem extraction
   `selectTopRows` with order-dominance guarantees over unselected rows.
4. **Right Moore–Penrose pseudoinverse and Block SKM update (Section IV-B, Steps 5–6)**: right
   pseudoinverse `rightPinv C = Cᵀ * (C * Cᵀ)⁻¹`, coincidence with `C.pinv` under row
   injectivity (`rightPinv_eq_pinv_of_vecMul_injective`) and with `Matrix.weightedMinNormSol 1 C`,
   Gram invertibility from row-injectivity (and rank deficiency when `n < k'`), and the relaxed
   Block SKM update `blockSkmSubStep` linked to `Matrix.blockKaczmarzStep`.

## Main declarations

- `Papers.arxiv_2303_09594.mulVec_le_iff_posPartVec_eq_zero`,
  `Papers.arxiv_2303_09594.le_mulVec_iff_posPartVec_neg_eq_zero`,
  `Papers.arxiv_2303_09594.skmMixedBeta`, `Papers.arxiv_2303_09594.skmMixedBeta_eq_zero_iff`.
- `Papers.arxiv_2303_09594.skmSingleStep`,
  `Papers.arxiv_2303_09594.skmSingleStep_one_eq_kaczmarzStep`,
  `Papers.arxiv_2303_09594.dotProduct_skmSingleStep_sub_self_le`,
  `Papers.arxiv_2303_09594.motzkinMaxResidual`,
  `Papers.arxiv_2303_09594.exists_motzkinMaxResidual`.
- `Papers.arxiv_2303_09594.stackedBlocks`, `Papers.arxiv_2303_09594.stackedRhs`,
  `Papers.arxiv_2303_09594.stackedBlocks_mulVec_le_iff`,
  `Papers.arxiv_2303_09594.blockFrobSq`, `Papers.arxiv_2303_09594.blockSelectProb`,
  `Papers.arxiv_2303_09594.sum_blockSelectProb_eq_one`.
- `Papers.arxiv_2303_09594.sortedRowPerm`, `Papers.arxiv_2303_09594.selectTopRows`,
  `Papers.arxiv_2303_09594.selectTopRows_residual_ge`,
  `Papers.arxiv_2303_09594.selectTopRows_mulVec_le_of_mulVec_le`.
- `Papers.arxiv_2303_09594.rightPinv`,
  `Papers.arxiv_2303_09594.isUnit_mul_transpose_of_row_injective`,
  `Papers.arxiv_2303_09594.not_isUnit_mul_transpose_of_lt`,
  `Papers.arxiv_2303_09594.mul_rightPinv_eq_one`,
  `Papers.arxiv_2303_09594.rightPinv_eq_pinv_of_vecMul_injective`,
  `Papers.arxiv_2303_09594.rightPinv_mulVec_eq_weightedMinNormSol`,
  `Papers.arxiv_2303_09594.blockSkmSubStep`,
  `Papers.arxiv_2303_09594.blockSkmSubStep_one_eq_blockKaczmarzStep`,
  `Papers.arxiv_2303_09594.blockSkmSubStep_feasible_of_violated`,
  `Papers.arxiv_2303_09594.blockSkmSubStep_sub_self_dotProduct_eq`.

## Source correspondence

Formalizes Section IV-A (eqs. (14)–(16)) and Section IV-B (eq. (18), Steps 1–6) of
`ISIT2023_version.tex` (`arXiv:2303.09594v1`). See `README.md#formalization-notes` for eq. (17)
in Section IV-A.
-/

public section

namespace Papers.arxiv_2303_09594

open Matrix

/-! ### 1. Positive-Part Residual & Single-Row SKM (Section IV-A) -/

section SingleRowSKM

private lemma matrix_posPartVec_eq_zero_iff {m : Type*} (v : m → ℝ) :
    Matrix.posPartVec v = 0 ↔ v ≤ 0 := by
  simp [funext_iff, Pi.le_def]

private lemma matrix_posPartVec_eq_self_of_nonneg {m : Type*} {v : m → ℝ} (hv : 0 ≤ v) :
    Matrix.posPartVec v = v := by
  ext j; exact max_eq_left (hv j)

/-- Linear inequality feasibility `B *ᵥ x ≤ b` is equivalent to the vanishing of the positive-part
residual `(B *ᵥ x - b)⁺ = 0`. -/
theorem mulVec_le_iff_posPartVec_eq_zero {m n : Type*} [Fintype n]
    (B : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    B *ᵥ x ≤ b ↔ Matrix.posPartVec (B *ᵥ x - b) = 0 := by
  rw [matrix_posPartVec_eq_zero_iff]
  simp [Pi.le_def]

/-- One-Bit QCS polyhedron equivalence: `d ≤ P *ᵥ x` holds if and only if `(-P) *ᵥ x ≤ -d`, i.e.,
`Matrix.posPartVec ((-P) *ᵥ x - (-d)) = 0`. -/
theorem le_mulVec_iff_posPartVec_neg_eq_zero {m n : Type*} [Fintype n]
    (P : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) :
    d ≤ P *ᵥ x ↔ Matrix.posPartVec ((-P) *ᵥ x - (-d)) = 0 := by
  rw [← mulVec_le_iff_posPartVec_eq_zero]
  simp [Pi.le_def, neg_mulVec]

/-- Mixed equality/inequality SKM residual coefficient: for `j` in the equality locus `isEq`,
`B j ⬝ᵥ x - b j`; otherwise `max (B j ⬝ᵥ x - b j) 0`. -/
def skmMixedBeta {m n : Type*} [Fintype n] (isEq : m → Prop) [DecidablePred isEq]
    (B : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (j : m) : ℝ :=
  if isEq j then B j ⬝ᵥ x - b j else max (B j ⬝ᵥ x - b j) 0

/-- Definitional formula for `skmMixedBeta`. -/
theorem skmMixedBeta_def {m n : Type*} [Fintype n] (isEq : m → Prop) [DecidablePred isEq]
    (B : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (j : m) :
    skmMixedBeta isEq B b x j = if isEq j then B j ⬝ᵥ x - b j else max (B j ⬝ᵥ x - b j) 0 := by
  simp only [skmMixedBeta]

@[simp, grind =]
theorem skmMixedBeta_apply {m n : Type*} [Fintype n] (isEq : m → Prop) [DecidablePred isEq]
    (B : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (j : m) :
    skmMixedBeta isEq B b x j = if isEq j then B j ⬝ᵥ x - b j else max (B j ⬝ᵥ x - b j) 0 := by
  simp only [skmMixedBeta]

/-- When all constraints are inequalities (`∀ j, ¬ isEq j`), `skmMixedBeta` equals
`Matrix.posPartVec (B *ᵥ x - b)`. -/
theorem skmMixedBeta_pure_ineq {m n : Type*} [Fintype n] (isEq : m → Prop) [DecidablePred isEq]
    (hIneq : ∀ j, ¬ isEq j) (B : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    skmMixedBeta isEq B b x = Matrix.posPartVec (B *ᵥ x - b) := by
  ext j; simp [hIneq j, mulVec]

/-- Vanishing of `skmMixedBeta` characterizes joint satisfaction of the mixed equality/inequality
system `B j ⬝ᵥ x = b j` (`isEq j`) and `B j ⬝ᵥ x ≤ b j` (`¬ isEq j`). -/
theorem skmMixedBeta_eq_zero_iff {m n : Type*} [Fintype n] (isEq : m → Prop) [DecidablePred isEq]
    (B : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    skmMixedBeta isEq B b x = 0 ↔
      (∀ j, isEq j → B j ⬝ᵥ x = b j) ∧ (∀ j, ¬ isEq j → B j ⬝ᵥ x ≤ b j) := by
  rw [funext_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨heq, hineq⟩ j ↦ ?_⟩
  · have h0 : skmMixedBeta isEq B b x j = 0 := h j
    rw [skmMixedBeta_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd hj hne)] at h0
    exact sub_eq_zero.mp h0
  · have h0 : skmMixedBeta isEq B b x j = 0 := h j
    rw [skmMixedBeta_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hj),
      max_eq_right_iff, sub_nonpos] at h0
    exact h0
  · by_cases hj : isEq j
    · simp [hj, heq j hj]
    · simp [hj, hineq j hj]

/-- Relaxed single-row SKM update `x - (lam * (B jStar ⬝ᵥ x - b jStar)⁺ / ‖B jStar‖₂²) • B jStar`
along selected row `jStar` with relaxation parameter `lam`. -/
noncomputable def skmSingleStep {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ)
    (lam : ℝ) (jStar : m) (x : n → ℝ) : n → ℝ :=
  x - (lam * max (B jStar ⬝ᵥ x - b jStar) 0 / (B jStar ⬝ᵥ B jStar)) • B jStar

/-- Definitional formula for `skmSingleStep`. -/
theorem skmSingleStep_def {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ)
    (jStar : m) (x : n → ℝ) :
    skmSingleStep B b lam jStar x =
      x - (lam * max (B jStar ⬝ᵥ x - b jStar) 0 / (B jStar ⬝ᵥ B jStar)) • B jStar := by
  simp only [skmSingleStep]

@[simp, grind =]
theorem skmSingleStep_apply {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ)
    (jStar : m) (x : n → ℝ) :
    skmSingleStep B b lam jStar x =
      x - (lam * max (B jStar ⬝ᵥ x - b jStar) 0 / (B jStar ⬝ᵥ B jStar)) • B jStar := by
  simp only [skmSingleStep]

/-- If row `jStar` is already satisfied (`B jStar ⬝ᵥ x ≤ b jStar`), `skmSingleStep` leaves `x`
unchanged. -/
theorem skmSingleStep_of_le {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ)
    {jStar : m} {x : n → ℝ} (hx : B jStar ⬝ᵥ x ≤ b jStar) :
    skmSingleStep B b lam jStar x = x := by
  have hmax : max (B jStar ⬝ᵥ x - b jStar) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
  simp [hmax]

/-- At unit relaxation `lam = 1` on a violated constraint `b jStar ≤ B jStar ⬝ᵥ x`,
`skmSingleStep` coincides with `Matrix.kaczmarzStep (B jStar) (b jStar) x`. -/
theorem skmSingleStep_one_eq_kaczmarzStep {m n : Type*} [Fintype n]
    (B : Matrix m n ℝ) (b : m → ℝ) {jStar : m} {x : n → ℝ} (hx : b jStar ≤ B jStar ⬝ᵥ x) :
    skmSingleStep B b 1 jStar x = Matrix.kaczmarzStep (B jStar) (b jStar) x := by
  have hmax : max (B jStar ⬝ᵥ x - b jStar) 0 = B jStar ⬝ᵥ x - b jStar :=
    max_eq_left (sub_nonneg.mpr hx)
  rw [skmSingleStep_def, Matrix.kaczmarzStep_def, hmax, one_mul]

/-- Fejér monotonicity of `skmSingleStep` for relaxation `0 ≤ lam ≤ 2` and any feasible point
`xStar` satisfying `B jStar ⬝ᵥ xStar ≤ b jStar`. -/
theorem dotProduct_skmSingleStep_sub_self_le {m n : Type*} [Fintype n]
    (B : Matrix m n ℝ) (b : m → ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    {jStar : m} {x xStar : n → ℝ} (hxStar : B jStar ⬝ᵥ xStar ≤ b jStar) :
    (skmSingleStep B b lam jStar x - xStar) ⬝ᵥ (skmSingleStep B b lam jStar x - xStar) ≤
      (x - xStar) ⬝ᵥ (x - xStar) := by
  by_cases hle : B jStar ⬝ᵥ x ≤ b jStar
  · rw [skmSingleStep_of_le B b lam hle]
  · by_cases ha : B jStar = 0
    · simp [ha]
    · have haa_pos : 0 < B jStar ⬝ᵥ B jStar := by
        simpa using dotProduct_star_self_pos_iff.mpr ha
      have haa_ne : B jStar ⬝ᵥ B jStar ≠ 0 := haa_pos.ne'
      set rPos : ℝ := max (B jStar ⬝ᵥ x - b jStar) 0
      set c : ℝ := lam * rPos / (B jStar ⬝ᵥ B jStar)
      have hdiff : skmSingleStep B b lam jStar x - xStar = (x - xStar) - c • B jStar := by
        simp only [skmSingleStep_def, rPos, c]; abel
      have hnorm :
          (skmSingleStep B b lam jStar x - xStar) ⬝ᵥ (skmSingleStep B b lam jStar x - xStar) =
            (x - xStar) ⬝ᵥ (x - xStar) - 2 * c * (B jStar ⬝ᵥ (x - xStar)) +
              c ^ 2 * (B jStar ⬝ᵥ B jStar) := by
        rw [hdiff, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm (B jStar) (x - xStar)]
        ring
      rw [hnorm]
      have hrPos_nonneg : 0 ≤ rPos := le_max_right _ 0
      have hrPos_le : rPos ≤ B jStar ⬝ᵥ (x - xStar) := by
        rw [dotProduct_sub]
        exact max_le (sub_le_sub_left hxStar _) (by linarith)
      have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg hlam0 hrPos_nonneg) haa_pos.le
      have hsq : c ^ 2 * (B jStar ⬝ᵥ B jStar) = c * (lam * rPos) := by
        simp only [c]; field_simp [haa_ne]
      rw [hsq]
      have h1 : c * (lam * rPos) ≤ c * (2 * rPos) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hlam0 hrPos_nonneg]) hc_nonneg
      have h2 : c * (2 * rPos) ≤ 2 * c * (B jStar ⬝ᵥ (x - xStar)) := by
        rw [show c * (2 * rPos) = 2 * c * rPos by ring]
        exact mul_le_mul_of_nonneg_left hrPos_le (mul_nonneg zero_le_two hc_nonneg)
      linarith

/-- Predicate asserting that `jStar` achieves the Motzkin maximum positive residual among the
sampled row subset `T`. -/
def motzkinMaxResidual {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ)
    (T : Finset m) (x : n → ℝ) (jStar : m) : Prop :=
  jStar ∈ T ∧ ∀ j ∈ T, max (B j ⬝ᵥ x - b j) 0 ≤ max (B jStar ⬝ᵥ x - b jStar) 0

/-- Definitional formula for `motzkinMaxResidual`. -/
theorem motzkinMaxResidual_def {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ)
    (T : Finset m) (x : n → ℝ) (jStar : m) :
    motzkinMaxResidual B b T x jStar =
      (jStar ∈ T ∧ ∀ j ∈ T, max (B j ⬝ᵥ x - b j) 0 ≤ max (B jStar ⬝ᵥ x - b jStar) 0) := by
  rw [motzkinMaxResidual]

/-- Equivalence characterization of `motzkinMaxResidual`. -/
@[simp]
theorem motzkinMaxResidual_iff {m n : Type*} [Fintype n] {B : Matrix m n ℝ} {b : m → ℝ}
    {T : Finset m} {x : n → ℝ} {jStar : m} :
    motzkinMaxResidual B b T x jStar ↔
      jStar ∈ T ∧ ∀ j ∈ T, max (B j ⬝ᵥ x - b j) 0 ≤ max (B jStar ⬝ᵥ x - b jStar) 0 := by
  rw [motzkinMaxResidual_def]

/-- Every nonempty sampled row subset `T` admits a Motzkin maximum-residual index `jStar ∈ T`. -/
theorem exists_motzkinMaxResidual {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ)
    {T : Finset m} (hT : T.Nonempty) (x : n → ℝ) :
    ∃ jStar, motzkinMaxResidual B b T x jStar := by
  obtain ⟨jStar, hjStar, hmax⟩ :=
    Finset.exists_max_image T (fun j ↦ max (B j ⬝ᵥ x - b j) 0) hT
  exact ⟨jStar, hjStar, hmax⟩

end SingleRowSKM

/-! ### 2. Block Partition & Block Selection Probabilities (Section IV-B, Step 1) -/

section BlockProbability

/-- Vertical stacking of `m₁` row blocks `B k : Matrix m n ℝ` into a single `(Fin m₁ × m) × n`
matrix `[B_1ᵀ | ... | B_{m₁}ᵀ]ᵀ`. -/
def stackedBlocks {m₁ : ℕ} {m n : Type*} (B : Fin m₁ → Matrix m n ℝ) :
    Matrix (Fin m₁ × m) n ℝ :=
  Matrix.of fun p j ↦ B p.1 p.2 j

/-- Definitional formula for `stackedBlocks`. -/
theorem stackedBlocks_def {m₁ : ℕ} {m n : Type*} (B : Fin m₁ → Matrix m n ℝ) :
    stackedBlocks B = Matrix.of fun p j ↦ B p.1 p.2 j := by
  simp only [stackedBlocks]

@[simp, grind =]
theorem stackedBlocks_apply {m₁ : ℕ} {m n : Type*} (B : Fin m₁ → Matrix m n ℝ)
    (p : Fin m₁ × m) (j : n) :
    stackedBlocks B p j = B p.1 p.2 j := by
  simp only [stackedBlocks, Matrix.of_apply]

/-- Vertical stacking of `m₁` block right-hand sides `b k : m → ℝ`. -/
def stackedRhs {m₁ : ℕ} {m : Type*} (b : Fin m₁ → (m → ℝ)) : Fin m₁ × m → ℝ :=
  fun p ↦ b p.1 p.2

@[simp, grind =]
theorem stackedRhs_apply {m₁ : ℕ} {m : Type*} (b : Fin m₁ → (m → ℝ)) (p : Fin m₁ × m) :
    stackedRhs b p = b p.1 p.2 := by
  simp only [stackedRhs]

/-- Definitional formula for `stackedRhs`. -/
theorem stackedRhs_def {m₁ : ℕ} {m : Type*} (b : Fin m₁ → (m → ℝ)) :
    stackedRhs b = fun p ↦ b p.1 p.2 := by
  funext p; exact stackedRhs_apply b p

/-- Feasibility of the stacked system `stackedBlocks B *ᵥ x ≤ stackedRhs b` is equivalent to
blockwise feasibility `∀ k, B k *ᵥ x ≤ b k`. -/
theorem stackedBlocks_mulVec_le_iff {m₁ : ℕ} {m n : Type*} [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) (b : Fin m₁ → (m → ℝ)) (x : n → ℝ) :
    stackedBlocks B *ᵥ x ≤ stackedRhs b ↔ ∀ k, B k *ᵥ x ≤ b k := by
  simp [Pi.le_def, mulVec, dotProduct, Prod.forall]

/-- Total squared Frobenius norm `‖B‖_F² = ∑_k ‖B_k‖_F²` across all blocks `B k`. -/
def blockFrobSq {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) : ℝ :=
  ∑ k : Fin m₁, ∑ i : m, ∑ j : n, B k i j ^ 2

/-- Definitional formula for `blockFrobSq`. -/
theorem blockFrobSq_def {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) :
    blockFrobSq B = ∑ k : Fin m₁, ∑ i : m, ∑ j : n, B k i j ^ 2 := by
  simp only [blockFrobSq]

@[simp, grind =]
theorem blockFrobSq_apply {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) :
    blockFrobSq B = ∑ k : Fin m₁, ∑ i : m, ∑ j : n, B k i j ^ 2 := by
  simp only [blockFrobSq]

/-- `blockFrobSq B` equals the sum of squared entries of `stackedBlocks B`. -/
theorem blockFrobSq_eq_stacked_sum_sq {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) :
    blockFrobSq B = ∑ p : Fin m₁ × m, ∑ j : n, stackedBlocks B p j ^ 2 := by
  rw [blockFrobSq_def, Fintype.sum_prod_type]; rfl

open scoped Matrix.Norms.Frobenius in
/-- `blockFrobSq B` expressed via the Frobenius norms `‖B k‖ ^ 2`. -/
theorem blockFrobSq_eq_sum_frobenius_norm_sq {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) :
    blockFrobSq B = ∑ k : Fin m₁, ‖B k‖ ^ 2 := by
  rw [blockFrobSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- `blockFrobSq B` is always nonnegative. -/
theorem blockFrobSq_nonneg {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) : 0 ≤ blockFrobSq B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Block selection probability `Pr{j = k} = ‖B_k‖_F² / ‖B‖_F²` in Step 1 of Block SKM. -/
noncomputable def blockSelectProb {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) (k : Fin m₁) : ℝ :=
  (∑ i : m, ∑ j : n, B k i j ^ 2) / blockFrobSq B

/-- Definitional formula for `blockSelectProb`. -/
theorem blockSelectProb_def {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) (k : Fin m₁) :
    blockSelectProb B k = (∑ i : m, ∑ j : n, B k i j ^ 2) / blockFrobSq B := by
  simp only [blockSelectProb]

@[simp, grind =]
theorem blockSelectProb_apply {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) (k : Fin m₁) :
    blockSelectProb B k = (∑ i : m, ∑ j : n, B k i j ^ 2) / blockFrobSq B := by
  simp only [blockSelectProb]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm form `‖B k‖ ^ 2 / ‖stackedBlocks B‖ ^ 2` of `blockSelectProb B k`. -/
theorem blockSelectProb_eq_frobenius_norm_sq_div {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) (k : Fin m₁) :
    blockSelectProb B k = ‖B k‖ ^ 2 / ‖stackedBlocks B‖ ^ 2 := by
  rw [blockSelectProb_def, blockFrobSq_eq_stacked_sum_sq,
    ← real_inner_self_eq_norm_sq (B k), Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq (stackedBlocks B), Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- Each block selection probability `blockSelectProb B k` is nonnegative. -/
theorem blockSelectProb_nonneg {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) (k : Fin m₁) : 0 ≤ blockSelectProb B k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (blockFrobSq_nonneg B)

/-- Each block selection probability `blockSelectProb B k` is at most `1`. -/
theorem blockSelectProb_le_one {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (B : Fin m₁ → Matrix m n ℝ) (k : Fin m₁) : blockSelectProb B k ≤ 1 := by
  rw [blockSelectProb_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _) (Finset.mem_univ k))
    (blockFrobSq_nonneg B)

/-- Whenever `0 < blockFrobSq B`, the block selection probabilities sum to `1`. -/
theorem sum_blockSelectProb_eq_one {m₁ : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    {B : Fin m₁ → Matrix m n ℝ} (hB : 0 < blockFrobSq B) :
    ∑ k : Fin m₁, blockSelectProb B k = 1 := by
  simp_rw [blockSelectProb_def]
  rw [← Finset.sum_div, ← blockFrobSq_def, div_self hB.ne']

end BlockProbability

/-! ### 3. Residual Sorting & Top-`k'` Row Selection (Section IV-B, Steps 2–4) -/

section TopRowSelection

/-- Permutation sorting a block residual vector `e : Fin m → ℝ` in non-increasing order
`e_max ≥ ⋯ ≥ e_min` (Block SKM Step 3). -/
noncomputable def sortedRowPerm {m : ℕ} (e : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sortDesc e

/-- Definitional formula for `sortedRowPerm`. -/
theorem sortedRowPerm_def {m : ℕ} (e : Fin m → ℝ) :
    sortedRowPerm e = Tuple.sortDesc e := by
  simp only [sortedRowPerm]

@[simp, grind =]
theorem sortedRowPerm_apply {m : ℕ} (e : Fin m → ℝ) (i : Fin m) :
    sortedRowPerm e i = Tuple.sortDesc e i := by
  simp only [sortedRowPerm]

/-- The sorted residual vector `e ∘ sortedRowPerm e` is antitone (non-increasing). -/
theorem antitone_comp_sortedRowPerm {m : ℕ} (e : Fin m → ℝ) :
    Antitone (e ∘ sortedRowPerm e) := by
  rw [sortedRowPerm_def]
  exact Tuple.antitone_sortDesc e

/-- The leading sorted entry `e (sortedRowPerm e ⟨0, hm⟩)` dominates every entry `e i`. -/
theorem le_sortedRowPerm_zero {m : ℕ} (hm : 0 < m) (e : Fin m → ℝ) (i : Fin m) :
    e i ≤ e (sortedRowPerm e ⟨0, hm⟩) := by
  have h0 : (⟨0, hm⟩ : Fin m) ≤ (sortedRowPerm e).symm i := Nat.zero_le _
  simpa using antitone_comp_sortedRowPerm e h0

/-- Extraction of the top `k'` rows of `(Bj, bj)` ordered by non-increasing residual `e`
(Block SKM Step 4). -/
noncomputable def selectTopRows {m k' n : ℕ} (hk : k' ≤ m) (e : Fin m → ℝ)
    (Bj : Matrix (Fin m) (Fin n) ℝ) (bj : Fin m → ℝ) :
    Matrix (Fin k') (Fin n) ℝ × (Fin k' → ℝ) :=
  (Matrix.of fun r c ↦ Bj (sortedRowPerm e (Fin.castLE hk r)) c,
   fun r ↦ bj (sortedRowPerm e (Fin.castLE hk r)))

/-- Definitional formula for `selectTopRows`. -/
theorem selectTopRows_def {m k' n : ℕ} (hk : k' ≤ m) (e : Fin m → ℝ)
    (Bj : Matrix (Fin m) (Fin n) ℝ) (bj : Fin m → ℝ) :
    selectTopRows hk e Bj bj =
      (Matrix.of fun r c ↦ Bj (sortedRowPerm e (Fin.castLE hk r)) c,
       fun r ↦ bj (sortedRowPerm e (Fin.castLE hk r))) := by
  simp only [selectTopRows]

@[simp, grind =]
theorem selectTopRows_fst_apply {m k' n : ℕ} (hk : k' ≤ m) (e : Fin m → ℝ)
    (Bj : Matrix (Fin m) (Fin n) ℝ) (bj : Fin m → ℝ) (r : Fin k') (c : Fin n) :
    (selectTopRows hk e Bj bj).1 r c = Bj (sortedRowPerm e (Fin.castLE hk r)) c := by
  simp only [selectTopRows, Matrix.of_apply]

@[simp, grind =]
theorem selectTopRows_snd_apply {m k' n : ℕ} (hk : k' ≤ m) (e : Fin m → ℝ)
    (Bj : Matrix (Fin m) (Fin n) ℝ) (bj : Fin m → ℝ) (r : Fin k') :
    (selectTopRows hk e Bj bj).2 r = bj (sortedRowPerm e (Fin.castLE hk r)) := by
  simp only [selectTopRows]

/-- The residual vector of the selected `k' × n` subproblem equals the top `k'` entries of
`e = Bj *ᵥ x - bj` in sorted order. -/
theorem selectTopRows_mulVec_sub {m k' n : ℕ} (hk : k' ≤ m)
    (Bj : Matrix (Fin m) (Fin n) ℝ) (bj : Fin m → ℝ) (x : Fin n → ℝ) :
    (selectTopRows hk (Bj *ᵥ x - bj) Bj bj).1 *ᵥ x -
        (selectTopRows hk (Bj *ᵥ x - bj) Bj bj).2 =
      fun r ↦ (Bj *ᵥ x - bj) (sortedRowPerm (Bj *ᵥ x - bj) (Fin.castLE hk r)) := by
  ext r; simp [mulVec, dotProduct]

/-- Every selected row index `r : Fin k'` has residual at least every unselected sorted rank
`s : Fin m` with `k' ≤ s`. -/
theorem selectTopRows_residual_ge {m k' : ℕ} (hk : k' ≤ m) (e : Fin m → ℝ)
    (r : Fin k') {s : Fin m} (hs : k' ≤ (s : ℕ)) :
    e (sortedRowPerm e s) ≤ e (sortedRowPerm e (Fin.castLE hk r)) := by
  have hr : (Fin.castLE hk r : ℕ) ≤ k' := Nat.le_of_lt r.isLt
  exact antitone_comp_sortedRowPerm e (Fin.le_def.mpr (le_trans hr hs))

/-- Every selected row index `r : Fin k'` has residual at least every original row `i : Fin m`
outside the selected index image. -/
theorem selectTopRows_residual_ge_of_not_mem {m k' : ℕ} (hk : k' ≤ m) (e : Fin m → ℝ)
    (r : Fin k') {i : Fin m}
    (hi : i ∉ Finset.univ.image (fun t : Fin k' ↦ sortedRowPerm e (Fin.castLE hk t))) :
    e i ≤ e (sortedRowPerm e (Fin.castLE hk r)) := by
  set s : Fin m := (sortedRowPerm e).symm i
  have hs : k' ≤ (s : ℕ) := by
    by_contra hlt
    push Not at hlt
    apply hi
    refine Finset.mem_image.mpr ⟨⟨s.val, hlt⟩, Finset.mem_univ _, ?_⟩
    have hcast : Fin.castLE hk ⟨s.val, hlt⟩ = s := Fin.ext rfl
    rw [hcast]
    exact (sortedRowPerm e).apply_symm_apply i
  simpa [s] using selectTopRows_residual_ge hk e r hs

/-- Feasibility of a block `Bj *ᵥ x ≤ bj` implies feasibility of the selected top-`k'`
subproblem `(selectTopRows hk e Bj bj).1 *ᵥ x ≤ (selectTopRows hk e Bj bj).2`. -/
theorem selectTopRows_mulVec_le_of_mulVec_le {m k' n : ℕ} (hk : k' ≤ m) (e : Fin m → ℝ)
    {Bj : Matrix (Fin m) (Fin n) ℝ} {bj : Fin m → ℝ} {x : Fin n → ℝ} (hx : Bj *ᵥ x ≤ bj) :
    (selectTopRows hk e Bj bj).1 *ᵥ x ≤ (selectTopRows hk e Bj bj).2 := by
  intro r
  simpa [mulVec, dotProduct] using hx (sortedRowPerm e (Fin.castLE hk r))

end TopRowSelection

/-! ### 4. Right Pseudoinverse & Block SKM Update (Section IV-B, Steps 5–6) -/

section BlockSKMUpdate

/-- Right Moore–Penrose pseudoinverse formula `C† = Cᵀ * (C * Cᵀ)⁻¹` for a full-row-rank matrix
`C : Matrix k' n ℝ` (Block SKM Step 5). -/
noncomputable def rightPinv {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    (C : Matrix k' n ℝ) : Matrix n k' ℝ :=
  Cᵀ * (C * Cᵀ)⁻¹

/-- Definitional formula for `rightPinv`. -/
theorem rightPinv_def {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    (C : Matrix k' n ℝ) :
    rightPinv C = Cᵀ * (C * Cᵀ)⁻¹ := by
  simp only [rightPinv]

@[simp, grind =]
theorem rightPinv_apply {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    (C : Matrix k' n ℝ) (j : n) (r : k') :
    rightPinv C j r = (Cᵀ * (C * Cᵀ)⁻¹) j r := by
  simp only [rightPinv]

/-- If the rows of `C` are linearly independent (`Function.Injective Cᵀ.mulVec`), then the Gram
matrix `C * Cᵀ` is positive definite and therefore invertible (`IsUnit (C * Cᵀ)`). -/
theorem isUnit_mul_transpose_of_row_injective {k' n : Type*} [Fintype k'] [DecidableEq k']
    [Fintype n] {C : Matrix k' n ℝ} (hC : Function.Injective Cᵀ.mulVec) :
    IsUnit (C * Cᵀ) := by
  have hpd : (C * Cᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu ↦ ?_⟩
    · ext i j; simp [Matrix.mul_apply, mul_comm]
    · have hCu_ne : Cᵀ *ᵥ u ≠ 0 := fun hzero ↦
        hu (hC (hzero.trans (mulVec_zero Cᵀ).symm))
      have hpos : 0 < (Cᵀ *ᵥ u) ⬝ᵥ (Cᵀ *ᵥ u) := by
        simpa using dotProduct_star_self_pos_iff.mpr hCu_ne
      have hquad : star u ⬝ᵥ ((C * Cᵀ) *ᵥ u) = (Cᵀ *ᵥ u) ⬝ᵥ (Cᵀ *ᵥ u) := by
        rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
      rwa [hquad]
  exact hpd.isUnit

/-- Rank-deficiency obstruction from Block SKM Step 4: when `n < k'`, a `k' × n` matrix `C` cannot
have linearly independent rows (`¬ Function.Injective Cᵀ.mulVec`). -/
theorem not_injective_transpose_mulVec_of_lt {k' n : ℕ} (h : n < k')
    (C : Matrix (Fin k') (Fin n) ℝ) :
    ¬ Function.Injective Cᵀ.mulVec := by
  intro hinj
  have hle := LinearMap.finrank_le_finrank_of_injective (f := Cᵀ.mulVecLin) hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hle
  omega

/-- For `n < k'`, the `k' × k'` Gram matrix `C * Cᵀ` is singular (`¬ IsUnit (C * Cᵀ)`). -/
theorem not_isUnit_mul_transpose_of_lt {k' n : ℕ} (h : n < k')
    (C : Matrix (Fin k') (Fin n) ℝ) :
    ¬ IsUnit (C * Cᵀ) := by
  intro hunit
  have hinj : Function.Injective Cᵀ.mulVec := by
    intro u₁ u₂ heq
    have hmul : (C * Cᵀ) *ᵥ u₁ = (C * Cᵀ) *ᵥ u₂ := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq]
    have hdet : IsUnit (C * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hunit
    have hleft := congrArg ((C * Cᵀ)⁻¹ *ᵥ ·) hmul
    simpa only [Matrix.mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] using hleft
  exact not_injective_transpose_mulVec_of_lt h C hinj

/-- When `IsUnit (C * Cᵀ)`, `rightPinv C` is a right inverse of `C`: `C * rightPinv C = 1`. -/
theorem mul_rightPinv_eq_one {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    {C : Matrix k' n ℝ} (hC : IsUnit (C * Cᵀ)) :
    C * rightPinv C = 1 := by
  have hdet : IsUnit (C * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hC
  rw [rightPinv_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet]

/-- When `C` has full row rank (`Function.Injective C.vecMul`), `rightPinv C` coincides with the
canonical Moore–Penrose pseudoinverse `C.pinv`. -/
theorem rightPinv_eq_pinv_of_vecMul_injective {k' n : Type*} [Fintype k'] [DecidableEq k']
    [Fintype n] {C : Matrix k' n ℝ} (hC : Function.Injective C.vecMul) :
    rightPinv C = C.pinv := by
  rw [Matrix.pinv_eq_of_vecMul_injective hC, Matrix.conjTranspose_eq_transpose_of_trivial,
    rightPinv_def]

/-- `rightPinv C *ᵥ d` agrees with `Matrix.weightedMinNormSol 1 C d` (unit Euclidean weight). -/
theorem rightPinv_mulVec_eq_weightedMinNormSol {k' n : Type*} [Fintype k'] [DecidableEq k']
    [Fintype n] [DecidableEq n] (C : Matrix k' n ℝ) (d : k' → ℝ) :
    rightPinv C *ᵥ d = Matrix.weightedMinNormSol 1 C d := by
  rw [rightPinv_def, Matrix.weightedMinNormSol_def, Matrix.one_mul, Matrix.mul_one]

/-- Relaxed Block SKM subproblem update `x - lam • (C† *ᵥ (C *ᵥ x - d)⁺)` (Block SKM Step 6). -/
noncomputable def blockSkmSubStep {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    (C : Matrix k' n ℝ) (d : k' → ℝ) (lam : ℝ) (x : n → ℝ) : n → ℝ :=
  x - lam • (rightPinv C *ᵥ Matrix.posPartVec (C *ᵥ x - d))

/-- Definitional formula for `blockSkmSubStep`. -/
theorem blockSkmSubStep_def {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    (C : Matrix k' n ℝ) (d : k' → ℝ) (lam : ℝ) (x : n → ℝ) :
    blockSkmSubStep C d lam x = x - lam • (rightPinv C *ᵥ Matrix.posPartVec (C *ᵥ x - d)) := by
  simp only [blockSkmSubStep]

@[simp, grind =]
theorem blockSkmSubStep_apply {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    (C : Matrix k' n ℝ) (d : k' → ℝ) (lam : ℝ) (x : n → ℝ) (j : n) :
    blockSkmSubStep C d lam x j =
      (x - lam • (rightPinv C *ᵥ Matrix.posPartVec (C *ᵥ x - d))) j := by
  simp only [blockSkmSubStep]

/-- Any iterate satisfying `C *ᵥ x ≤ d` is fixed by `blockSkmSubStep C d lam`. -/
theorem blockSkmSubStep_of_mulVec_le {k' n : Type*} [Fintype k'] [DecidableEq k'] [Fintype n]
    (C : Matrix k' n ℝ) (d : k' → ℝ) (lam : ℝ) {x : n → ℝ} (hx : C *ᵥ x ≤ d) :
    blockSkmSubStep C d lam x = x := by
  rw [blockSkmSubStep_def, (mulVec_le_iff_posPartVec_eq_zero C d x).mp hx, mulVec_zero, smul_zero,
    sub_zero]

/-- When `lam = 1` and all selected subproblem constraints are violated (`d ≤ C *ᵥ x`),
`blockSkmSubStep C d 1 x` coincides with `Matrix.blockKaczmarzStep 1 C d x`. -/
theorem blockSkmSubStep_one_eq_blockKaczmarzStep {k' n : Type*} [Fintype k'] [DecidableEq k']
    [Fintype n] [DecidableEq n] (C : Matrix k' n ℝ) (d : k' → ℝ) {x : n → ℝ} (hx : d ≤ C *ᵥ x) :
    blockSkmSubStep C d 1 x = Matrix.blockKaczmarzStep 1 C d x := by
  have hpos : Matrix.posPartVec (C *ᵥ x - d) = C *ᵥ x - d :=
    matrix_posPartVec_eq_self_of_nonneg (fun r ↦ sub_nonneg.mpr (hx r))
  rw [blockSkmSubStep_def, Matrix.blockKaczmarzStep_def, rightPinv_def, hpos, one_smul,
    Matrix.one_mul, Matrix.mul_one]

/-- When `lam = 1`, `IsUnit (C * Cᵀ)`, and `d ≤ C *ᵥ x`, the updated iterate satisfies
`C *ᵥ blockSkmSubStep C d 1 x = d`. -/
theorem blockSkmSubStep_feasible_of_violated {k' n : Type*} [Fintype k'] [DecidableEq k']
    [Fintype n] {C : Matrix k' n ℝ} (hC : IsUnit (C * Cᵀ)) (d : k' → ℝ) {x : n → ℝ}
    (hx : d ≤ C *ᵥ x) :
    C *ᵥ blockSkmSubStep C d 1 x = d := by
  classical
  rw [blockSkmSubStep_one_eq_blockKaczmarzStep C d hx]
  exact Matrix.mulVec_blockKaczmarzStep (by simpa only [Matrix.mul_one] using hC) d x

/-- Exact Pythagorean error identity for `blockSkmSubStep` on a violated active block
(`d ≤ C *ᵥ x`) relative to a solution `xStar` satisfying `C *ᵥ xStar = d`. -/
theorem blockSkmSubStep_sub_self_dotProduct_eq {k' n : Type*} [Fintype k'] [DecidableEq k']
    [Fintype n] {C : Matrix k' n ℝ} (hC : IsUnit (C * Cᵀ)) {d : k' → ℝ} (lam : ℝ)
    {x xStar : n → ℝ} (hx : d ≤ C *ᵥ x) (hxStar : C *ᵥ xStar = d) :
    let p := rightPinv C *ᵥ (C *ᵥ x - d)
    (blockSkmSubStep C d lam x - xStar) ⬝ᵥ (blockSkmSubStep C d lam x - xStar) =
      (x - xStar) ⬝ᵥ (x - xStar) - lam * (2 - lam) * (p ⬝ᵥ p) := by
  intro p
  have hpos : Matrix.posPartVec (C *ᵥ x - d) = C *ᵥ x - d :=
    matrix_posPartVec_eq_self_of_nonneg (fun r ↦ sub_nonneg.mpr (hx r))
  have hdiff : blockSkmSubStep C d lam x - xStar = (x - xStar) - lam • p := by
    simp only [blockSkmSubStep_def, hpos, p]; abel
  have hCp : C *ᵥ p = C *ᵥ x - d := by
    rw [show p = rightPinv C *ᵥ (C *ᵥ x - d) from rfl, mulVec_mulVec,
      mul_rightPinv_eq_one hC, one_mulVec]
  have horth : (x - xStar) ⬝ᵥ p = p ⬝ᵥ p := by
    calc (x - xStar) ⬝ᵥ p
        = (x - xStar) ⬝ᵥ (Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ x - d))) := by
            simp only [p, rightPinv_def, mulVec_mulVec]
      _ = ((x - xStar) ᵥ* Cᵀ) ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ x - d)) := dotProduct_mulVec _ _ _
      _ = (C *ᵥ (x - xStar)) ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ x - d)) := by
            rw [← mulVec_transpose, transpose_transpose]
      _ = (C *ᵥ p) ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ x - d)) := by rw [mulVec_sub, hxStar, hCp]
      _ = (p ᵥ* Cᵀ) ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ x - d)) := by
            conv_lhs => rw [← transpose_transpose C, mulVec_transpose, transpose_transpose]
      _ = p ⬝ᵥ (Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ x - d))) := (dotProduct_mulVec _ _ _).symm
      _ = p ⬝ᵥ p := by simp only [p, rightPinv_def, mulVec_mulVec]
  conv_lhs => rw [hdiff]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm p (x - xStar), horth]
  ring

end BlockSKMUpdate

end Papers.arxiv_2303_09594
