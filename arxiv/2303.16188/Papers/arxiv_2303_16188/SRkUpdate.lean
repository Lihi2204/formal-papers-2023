module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2303_16188.Defs
public import Papers.arxiv_2303_16188.GaussianProjection

import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Symmetric Rank-$k$ Matrix Updates and Trace Contraction

This module formalizes Section 3 (Definition 3.1, Lemma 3.2, Lemma 3.3, and Theorem 3.6) of
Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*, `arXiv:2303.16188`,
establishing the algebraic, Loewner-order, measurability, and trace contraction properties of the
symmetric rank-$k$ (`SR-k`) quasi-Newton matrix update for both Gaussian random directions and
greedy coordinate directions.

## Main declarations

- **Symmetric rank-$k$ update (Definition 3.1)**:
  - `Papers.arxiv_2303_16188.srkUpdate`, `Papers.arxiv_2303_16188.srkUpdate_def`:
    $G - (G - A) U (U^\top (G - A) U)^\dagger U^\top (G - A)$.
  - `Papers.arxiv_2303_16188.isHermitian_srkUpdate`,
    `Papers.arxiv_2303_16188.isSymm_srkUpdate`,
    `Papers.arxiv_2303_16188.measurable_srkUpdate`,
    `Papers.arxiv_2303_16188.transpose_mul_srkUpdate_mul`,
    `Papers.arxiv_2303_16188.srkUpdate_eq_of_isUnit`:
    symmetry, Borel measurability, congruence identity, and exact full-rank $d \times d$ recovery.
- **Loewner-order sandwich and multi-secant equation (Lemma 3.2)**:
  - `Papers.arxiv_2303_16188.le_srkUpdate`, `Papers.arxiv_2303_16188.srkUpdate_le_self`,
    `Papers.arxiv_2303_16188.srkUpdate_le_smul`, `Papers.arxiv_2303_16188.posDef_srkUpdate`,
    `Papers.arxiv_2303_16188.srkUpdate_mul_eq`:
    $A \preceq \mathrm{SR\text{-}k}(G, A, U) \preceq G \preceq \eta A$ and
    $\mathrm{SR\text{-}k}(G, A, U) U = A U$.
- **Key trace inequality (Lemma 3.3)**:
  - `Papers.arxiv_2303_16188.trace_proj_mul_le_trace_pinv_of_isUnit`,
    `Papers.arxiv_2303_16188.trace_proj_mul_le_trace_pinv_of_mulVec_injective`,
    `Papers.arxiv_2303_16188.trace_proj_mul_le_trace_pinv_of_rank_eq`:
    $\mathrm{tr}(U (U^\top U)^{-1} U^\top R) \le \mathrm{tr}(R U (U^\top R U)^\dagger U^\top R)$.
- **One-step trace contraction (Theorem 3.6)**:
  - `Papers.arxiv_2303_16188.integral_trace_srkUpdate_sub_le`,
    `Papers.arxiv_2303_16188.integral_srkMeasure_srkUpdate_le`:
    $\mathbb{E}[\tau_A(\mathrm{SR\text{-}k}(G, A, U))] \le (1 - k / d) \tau_A(G)$ for
    $U \sim \mathcal{N}(0, I_d \otimes I_k)$ with $k \le d$.
  - `Papers.arxiv_2303_16188.trace_srkUpdate_sub_le_of_orthonormal`,
    `Papers.arxiv_2303_16188.srkMeasure_srkUpdate_greedyCoordMatrix_le`:
    deterministic contraction $\tau_A(\mathrm{SR\text{-}k}(G, A, E_k(G - A))) \le
    (1 - k / d) \tau_A(G)$ for the greedy coordinate direction matrix `greedyCoordMatrix k (G - A)`.

## Source correspondence

- Section 3 (`main.tex`, lines 420–620):
  - Definition 3.1:
    `Papers.arxiv_2303_16188.srkUpdate`, `Papers.arxiv_2303_16188.srkUpdate_def`,
    `Papers.arxiv_2303_16188.srkUpdate_mul_eq`,
    `Papers.arxiv_2303_16188.srkUpdate_eq_of_isUnit`.
  - Lemma 3.2:
    `Papers.arxiv_2303_16188.le_srkUpdate`, `Papers.arxiv_2303_16188.srkUpdate_le_self`,
    `Papers.arxiv_2303_16188.srkUpdate_le_smul`, `Papers.arxiv_2303_16188.posDef_srkUpdate`.
  - Lemma 3.3:
    `Papers.arxiv_2303_16188.trace_proj_mul_le_trace_pinv_of_isUnit`,
    `Papers.arxiv_2303_16188.trace_proj_mul_le_trace_pinv_of_mulVec_injective`,
    `Papers.arxiv_2303_16188.trace_proj_mul_le_trace_pinv_of_rank_eq`.
  - Theorem 3.6:
    `Papers.arxiv_2303_16188.integral_srkMeasure_srkUpdate_le`,
    `Papers.arxiv_2303_16188.srkMeasure_srkUpdate_greedyCoordMatrix_le`,
    `Papers.arxiv_2303_16188.integral_trace_srkUpdate_sub_le`,
    `Papers.arxiv_2303_16188.trace_srkUpdate_sub_le_of_orthonormal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_16188

/-! ### 1. Definition, Symmetry, Measurability, Congruence, and Full-Rank Recovery -/

section BasicProperties

/-- The symmetric rank-`k` (`SR-k`) quasi-Newton matrix update approximating a target `d × d`
matrix `A` from a current `d × d` estimator `G` along a `d × k` direction block `U`
(Definition 3.1), defined by
`G - (G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A)`. -/
def srkUpdate {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  G - (G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A)

/-- Definitional unfolding of `srkUpdate`. -/
theorem srkUpdate_def {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    srkUpdate G A U = G - (G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A) := by
  rw [srkUpdate]

@[simp, grind =] theorem srkUpdate_self {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) : srkUpdate A A U = A := by simp [srkUpdate_def]

@[simp, grind =] theorem srkUpdate_zero_right {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) :
    srkUpdate G A (0 : Matrix (Fin d) (Fin k) ℝ) = G := by simp [srkUpdate_def]

@[simp, grind =] theorem srkUpdate_zero_cols {d : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin 0) ℝ) : srkUpdate G A U = G := by
  rw [Subsingleton.elim U 0, srkUpdate_zero_right]

private lemma pinv_eq_hermitianPseudoInverse_of_isHermitian {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M.pinv = M.hermitianPseudoInverse :=
  Matrix.eq_hermitianPseudoInverse_of_penrose hM
    (Matrix.mul_pinv_mul_self M) (Matrix.pinv_mul_self_mul_pinv M)
    (Matrix.isHermitian_mul_pinv M) (Matrix.isHermitian_pinv_mul M)

/-- If `G` and `A` are Hermitian (symmetric over `ℝ`), then `srkUpdate G A U` is Hermitian. -/
theorem isHermitian_srkUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) (hA : A.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    (srkUpdate G A U).IsHermitian := by
  set R : Matrix (Fin d) (Fin d) ℝ := G - A
  have hR : R.IsHermitian := hG.sub hA
  have hURU : (Uᵀ * R * U).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul U hR
  have hpinv : (Uᵀ * R * U).pinv.IsHermitian := by
    rw [pinv_eq_hermitianPseudoInverse_of_isHermitian hURU]
    exact isHermitian_hermitianPseudoInverse _
  have hterm : (R * U * (Uᵀ * R * U).pinv * Uᵀ * R).IsHermitian := by
    have heq : R * U * (Uᵀ * R * U).pinv * Uᵀ * R =
        (Uᵀ * R)ᴴ * (Uᵀ * R * U).pinv * (Uᵀ * R) := by
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
        hR.isSymm.eq, Matrix.mul_assoc]
    rw [heq]
    exact isHermitian_conjTranspose_mul_mul (Uᵀ * R) hpinv
  exact hG.sub hterm

/-- If `G` and `A` are symmetric real matrices, then `srkUpdate G A U` is symmetric. -/
theorem isSymm_srkUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsSymm) (hA : A.IsSymm) (U : Matrix (Fin d) (Fin k) ℝ) :
    (srkUpdate G A U).IsSymm :=
  (isHermitian_srkUpdate (isHermitian_iff_isSymm.mpr hG)
    (isHermitian_iff_isSymm.mpr hA) U).isSymm

/-- Joint Borel measurability of `ω ↦ srkUpdate (G ω) (A ω) (U ω)` when `G ω - A ω` is Hermitian
everywhere. -/
theorem measurable_srkUpdate {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {U : Ω → Matrix (Fin d) (Fin k) ℝ}
    (hG : Measurable G) (hA : Measurable A) (hU : Measurable U)
    (hHerm : ∀ ω, (G ω - A ω).IsHermitian) :
    Measurable (fun ω ↦ srkUpdate (G ω) (A ω) (U ω)) := by
  have heq : (fun ω ↦ srkUpdate (G ω) (A ω) (U ω)) =
      fun ω ↦ G ω - (G ω - A ω) * U ω *
        ((U ω)ᵀ * (G ω - A ω) * U ω).hermitianPseudoInverse * (U ω)ᵀ * (G ω - A ω) := by
    funext ω
    have hURU : ((U ω)ᵀ * (G ω - A ω) * U ω).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_conjTranspose_mul_mul (U ω) (hHerm ω)
    rw [srkUpdate_def, pinv_eq_hermitianPseudoInverse_of_isHermitian hURU]
  rw [heq]
  have hR : Measurable (fun ω ↦ G ω - A ω) := hG.sub hA
  have hUt : Measurable (fun ω ↦ (U ω)ᵀ) := continuous_id.matrix_transpose.measurable.comp hU
  have hm1 := TauCeti.measurable_matrix_mul.comp (hR.prodMk hU)
  have hm2 := TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp (hUt.prodMk hR)).prodMk hU)
  have hm3 := Matrix.measurable_hermitianPseudoInverse.comp hm2
  have hm4 := TauCeti.measurable_matrix_mul.comp (hm1.prodMk hm3)
  have hm5 := TauCeti.measurable_matrix_mul.comp (hm4.prodMk hUt)
  exact hG.sub (TauCeti.measurable_matrix_mul.comp (hm5.prodMk hR))

/-- When `G - A` is Hermitian, the map `U ↦ srkUpdate G A U` is Borel measurable. -/
theorem measurable_srkUpdate_right {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hGA : (G - A).IsHermitian) :
    Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ srkUpdate G A U) :=
  measurable_srkUpdate measurable_const measurable_const measurable_id fun _ ↦ hGA

/-- Exact congruence compression identity: for any `G, A : Matrix (Fin d) (Fin d) ℝ` and
`U : Matrix (Fin d) (Fin k) ℝ`, `Uᵀ * srkUpdate G A U * U = Uᵀ * A * U`. -/
theorem transpose_mul_srkUpdate_mul {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    Uᵀ * srkUpdate G A U * U = Uᵀ * A * U := by
  set R : Matrix (Fin d) (Fin d) ℝ := G - A
  have hG : G = A + R := (add_sub_cancel A G).symm
  calc Uᵀ * srkUpdate G A U * U
      = Uᵀ * G * U - (Uᵀ * R * U) * (Uᵀ * R * U).pinv * (Uᵀ * R * U) := by
        simp only [srkUpdate_def, R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Uᵀ * (A + R) * U - Uᵀ * R * U := by rw [Matrix.mul_pinv_mul_self, hG]
    _ = Uᵀ * A * U := by simp only [Matrix.mul_add, Matrix.add_mul, add_sub_cancel_right]

/-- Exact full-rank `d × d` recovery: if `U : Matrix (Fin d) (Fin d) ℝ` is nonsingular (`IsUnit U`),
then `srkUpdate G A U = A` for all `d × d` matrices `G` and `A` (with no symmetry or positivity
assumptions needed). -/
theorem srkUpdate_eq_of_isUnit {d : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsUnit U) :
    srkUpdate G A U = A := by
  have hdetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hdetUt : IsUnit Uᵀ.det := by simpa only [det_transpose] using hdetU
  calc srkUpdate G A U
      = (Uᵀ⁻¹ * Uᵀ) * srkUpdate G A U * (U * U⁻¹) := by
        rw [nonsing_inv_mul Uᵀ hdetUt, mul_nonsing_inv U hdetU, Matrix.one_mul, Matrix.mul_one]
    _ = Uᵀ⁻¹ * (Uᵀ * srkUpdate G A U * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Uᵀ⁻¹ * (Uᵀ * A * U) * U⁻¹ := by rw [transpose_mul_srkUpdate_mul]
    _ = (Uᵀ⁻¹ * Uᵀ) * A * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A := by
        rw [nonsing_inv_mul Uᵀ hdetUt, mul_nonsing_inv U hdetU, Matrix.one_mul, Matrix.mul_one]

private lemma fromRows_transpose_mul_conjTranspose {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    (fromRows Uᵀ 1) * R * (fromRows Uᵀ 1)ᴴ =
      fromBlocks (Uᵀ * R * U) (Uᵀ * R) (Uᵀ * R)ᴴ R := by
  have hconj : (fromRows Uᵀ (1 : Matrix (Fin d) (Fin d) ℝ))ᴴ = fromCols U 1 := by
    ext j (a | a)
    · simp
    · simp [Matrix.one_apply, eq_comm]
  rw [hconj, fromRows_mul, Matrix.one_mul, fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one]
  congr 1
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
    hR.isSymm.eq]

end BasicProperties

/-! ### 2. Loewner-Order Preservation and Multi-Secant Equation (Lemma 3.2) -/

section LoewnerOrder

/-- The subtraction term `(G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A)` in `srkUpdate G A U`
is positive semidefinite whenever `A ≤ G`. -/
theorem posSemidef_srkCorrection {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    ((G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A)).PosSemidef := by
  set R : Matrix (Fin d) (Fin d) ℝ := G - A
  have hR : R.PosSemidef := Matrix.le_iff.mp hAG
  have hURU : (Uᵀ * R * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same U
  have hpinv : (Uᵀ * R * U).pinv.PosSemidef := by
    rw [pinv_eq_hermitianPseudoInverse_of_isHermitian hURU.isHermitian]
    exact posSemidef_hermitianPseudoInverse hURU
  have heq : R * U * (Uᵀ * R * U).pinv * Uᵀ * R =
      (Uᵀ * R)ᴴ * (Uᵀ * R * U).pinv * (Uᵀ * R) := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      hR.isHermitian.isSymm.eq, Matrix.mul_assoc]
  exact heq ▸ hpinv.conjTranspose_mul_mul_same (Uᵀ * R)

/-- If `A ≤ G` in the Loewner order, then `srkUpdate G A U ≤ G` for every direction matrix `U`. -/
theorem srkUpdate_le_self {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G)
    (U : Matrix (Fin d) (Fin k) ℝ) : srkUpdate G A U ≤ G := by
  rw [Matrix.le_iff, srkUpdate_def, sub_sub_cancel]; exact posSemidef_srkCorrection hAG U

/-- **Lower Loewner bound for `srkUpdate` (Lemma 3.2).**
If `A ≤ G` in the Loewner order, then `A ≤ srkUpdate G A U` for every `d × k` direction matrix
`U`. -/
theorem le_srkUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    A ≤ srkUpdate G A U := by
  set R : Matrix (Fin d) (Fin d) ℝ := G - A
  have hR : R.PosSemidef := Matrix.le_iff.mp hAG
  have hpsd_block : (fromBlocks (Uᵀ * R * U) (Uᵀ * R) (Uᵀ * R)ᴴ R).PosSemidef := by
    rw [← fromRows_transpose_mul_conjTranspose hR.isHermitian U]
    exact hR.mul_mul_conjTranspose_same (fromRows Uᵀ 1)
  have hURU_herm : (Uᵀ * R * U).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul U hR.isHermitian
  have hP_herm : (Uᵀ * R * U).pinv.IsHermitian := by
    rw [pinv_eq_hermitianPseudoInverse_of_isHermitian hURU_herm]
    exact isHermitian_hermitianPseudoInverse _
  have hschur := hpsd_block.schur_complement₁₁ hP_herm (Matrix.pinv_mul_self_mul_pinv _)
  have heq : srkUpdate G A U - A = R - (Uᵀ * R)ᴴ * (Uᵀ * R * U).pinv * (Uᵀ * R) := by
    simp only [srkUpdate_def, R, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose, hR.isHermitian.isSymm.eq, Matrix.mul_assoc, sub_right_comm]
  rw [Matrix.le_iff, heq]
  exact hschur

/-- **Two-sided Loewner sandwich for `srkUpdate` (Lemma 3.2).**
If `A ≤ G` and `G ≤ η • A`, then `A ≤ srkUpdate G A U ∧ srkUpdate G A U ≤ η • A` for every `d × k`
direction matrix `U`. -/
theorem srkUpdate_le_smul {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hAG : A ≤ G) (hGη : G ≤ η • A) (U : Matrix (Fin d) (Fin k) ℝ) :
    A ≤ srkUpdate G A U ∧ srkUpdate G A U ≤ η • A :=
  ⟨le_srkUpdate hAG U, (srkUpdate_le_self hAG U).trans hGη⟩

/-- If `A` is positive definite and `A ≤ G`, then `srkUpdate G A U` is positive definite for every
direction matrix `U`. -/
theorem posDef_srkUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) (U : Matrix (Fin d) (Fin k) ℝ) :
    (srkUpdate G A U).PosDef := by
  have hpsd : (srkUpdate G A U - A).PosSemidef := Matrix.le_iff.mp (le_srkUpdate hAG U)
  simpa only [add_sub_cancel] using hA.add_posSemidef hpsd

/-- **Multi-secant equation for `srkUpdate`.** If `A ≤ G` in the Loewner order, then
`srkUpdate G A U * U = A * U` for every `d × k` direction matrix `U`. -/
theorem srkUpdate_mul_eq {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    srkUpdate G A U * U = A * U := by
  set D : Matrix (Fin d) (Fin d) ℝ := srkUpdate G A U - A
  have hD : D.PosSemidef := Matrix.le_iff.mp (le_srkUpdate hAG U)
  have hUDU : Uᴴ * D * U = 0 := by
    simp only [D, conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      transpose_mul_srkUpdate_mul, sub_self]
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt D
  have hS_symm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq
  have hSS : S * S = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hSU_sq : (S * U)ᴴ * (S * U) = 0 := by
    calc (S * U)ᴴ * (S * U)
        = Uᴴ * (S * S) * U := by simp only [conjTranspose_mul, hS_symm, Matrix.mul_assoc]
      _ = Uᴴ * D * U := by rw [hSS]
      _ = 0 := hUDU
  have hSU : S * U = 0 := conjTranspose_mul_self_eq_zero.mp hSU_sq
  have hDU : D * U = 0 := by
    rw [← hSS, Matrix.mul_assoc, hSU, Matrix.mul_zero]
  exact sub_eq_zero.mp (by simpa only [D, Matrix.sub_mul] using hDU)

end LoewnerOrder

/-! ### 3. Key Trace Inequality for Full-Column-Rank Directions (Lemma 3.3) -/

section TraceInequality

/-- Positive definiteness of `CFC.sqrt M` for a positive-definite real matrix `M`. -/
private lemma posDef_cfc_sqrt_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hdet : (CFC.sqrt M).det ≠ 0 := by
    intro h0
    have hpos := hM.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet

/-- For column-orthonormal `Q : Matrix (Fin d) (Fin k) ℝ` (`Qᵀ * Q = 1`), the complementary
projector `1 - Q * Qᵀ` is positive semidefinite. -/
theorem posSemidef_one_sub_mul_transpose_of_orthonormal {d k : ℕ}
    {Q : Matrix (Fin d) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    (1 - Q * Qᵀ).PosSemidef := by
  have hsymm : (1 - Q * Qᵀ).IsHermitian := by
    refine isHermitian_one.sub ?_
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self Q
  have hidem : (1 - Q * Qᵀ)ᴴ * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
    rw [hsymm.eq]
    calc (1 - Q * Qᵀ) * (1 - Q * Qᵀ)
        = 1 - Q * Qᵀ - Q * Qᵀ + Q * (Qᵀ * Q) * Qᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc, sub_sub]
          abel
      _ = 1 - Q * Qᵀ := by rw [hQ, Matrix.mul_one, sub_add_cancel]
  rw [← hidem]
  exact posSemidef_conjTranspose_mul_self (1 - Q * Qᵀ)

/-- Trace compression bound: for positive-semidefinite `M : Matrix (Fin d) (Fin d) ℝ` and
column-orthonormal `Q : Matrix (Fin d) (Fin k) ℝ` (`Qᵀ * Q = 1`),
`(Qᵀ * M * Q).trace ≤ M.trace`. -/
theorem trace_transpose_mul_mul_le_of_orthonormal {d k : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {Q : Matrix (Fin d) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * M * Q).trace ≤ M.trace := by
  let P : Matrix (Fin d) (Fin d) ℝ := 1 - Q * Qᵀ
  have hP : P.PosSemidef := posSemidef_one_sub_mul_transpose_of_orthonormal hQ
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt P
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSMP_psd : (S * M * S).PosSemidef := by
    simpa only [hS_herm.eq] using hM.conjTranspose_mul_mul_same S
  have htr_nonneg : 0 ≤ (M * P).trace := by
    rw [← hP.trace_sqrt_mul_mul_sqrt M]
    exact hSMP_psd.trace_nonneg
  have htr_MP : (M * P).trace = M.trace - (Qᵀ * M * Q).trace := by
    calc (M * P).trace
        = (M * 1 - M * (Q * Qᵀ)).trace := by simp only [P, Matrix.mul_sub]
      _ = M.trace - (M * (Q * Qᵀ)).trace := by rw [Matrix.mul_one, trace_sub]
      _ = M.trace - (Qᵀ * M * Q).trace := by
          rw [← Matrix.mul_assoc, trace_mul_comm (M * Q) Qᵀ, Matrix.mul_assoc]
  linarith

/-- **Key trace lower bound for `SR-k` (Lemma 3.3, `IsUnit (Uᵀ * U)` form).**
For any positive-semidefinite matrix `R : Matrix (Fin d) (Fin d) ℝ` and any
`U : Matrix (Fin d) (Fin k) ℝ` with invertible Gram matrix `Uᵀ * U`,
`(U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ≤ (R * U * (Uᵀ * R * U).pinv * Uᵀ * R).trace`. -/
theorem trace_proj_mul_le_trace_pinv_of_isUnit {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : IsUnit (Uᵀ * U)) :
    (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ≤ (R * U * (Uᵀ * R * U).pinv * Uᵀ * R).trace := by
  have hUU_psd : (Uᵀ * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self U
  have hUU_pd : (Uᵀ * U).PosDef :=
    hUU_psd.posDef_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Uᵀ * U)
  have hS_pd : S.PosDef := posDef_cfc_sqrt_real hUU_pd
  have hS_symm : Sᵀ = S := hS_pd.isHermitian.isSymm.eq
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hSS : S * S = Uᵀ * U := CFC.sqrt_mul_sqrt_self (Uᵀ * U) hUU_psd.nonneg
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS_symm]
  have hUU_inv : (Uᵀ * U)⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← hSS, Matrix.mul_inv_rev]
  let Q : Matrix (Fin d) (Fin k) ℝ := U * S⁻¹
  have hQ_ortho : Qᵀ * Q = 1 := by
    calc Qᵀ * Q
        = S⁻¹ᵀ * (Uᵀ * U) * S⁻¹ := by simp only [Q, transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSinv_symm, hSS]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul S hS_det, mul_nonsing_inv S hS_det, Matrix.mul_one]
  have hproj_eq : U * (Uᵀ * U)⁻¹ * Uᵀ = Q * Qᵀ := by
    simp only [Q, hUU_inv, transpose_mul, hSinv_symm, Matrix.mul_assoc]
  have hUQ : U = Q * S := by
    simp only [Q, Matrix.mul_assoc, nonsing_inv_mul S hS_det, Matrix.mul_one]
  let M : Matrix (Fin d) (Fin d) ℝ := R * U * (Uᵀ * R * U).pinv * Uᵀ * R
  have hM_psd : M.PosSemidef := by
    have hURU : (Uᵀ * R * U).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same U
    have hpinv : (Uᵀ * R * U).pinv.PosSemidef := by
      rw [pinv_eq_hermitianPseudoInverse_of_isHermitian hURU.isHermitian]
      exact posSemidef_hermitianPseudoInverse hURU
    have heq : M = (Uᵀ * R)ᴴ * (Uᵀ * R * U).pinv * (Uᵀ * R) := by
      simp only [M, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
        hR.isHermitian.isSymm.eq, Matrix.mul_assoc]
    rw [heq]
    exact hpinv.conjTranspose_mul_mul_same (Uᵀ * R)
  let X : Matrix (Fin k) (Fin k) ℝ := Uᵀ * R * U
  have hX_eq : X = S * (Qᵀ * R * Q) * S := by
    simp only [X, hUQ, transpose_mul, hS_symm, Matrix.mul_assoc]
  have hSQMQS : S * (Qᵀ * M * Q) * S = S * (Qᵀ * R * Q) * S := by
    calc S * (Qᵀ * M * Q) * S
        = (S * Qᵀ) * R * U * X.pinv * Uᵀ * R * (Q * S) := by
          simp only [M, X, Matrix.mul_assoc]
      _ = Uᵀ * R * U * X.pinv * (Uᵀ * R * U) := by
          have hSQ : S * Qᵀ = Uᵀ := by
            simpa only [transpose_mul, hS_symm] using (congrArg transpose hUQ).symm
          rw [hSQ, ← hUQ]
          simp only [Matrix.mul_assoc]
      _ = X * X.pinv * X := by rfl
      _ = X := Matrix.mul_pinv_mul_self X
      _ = S * (Qᵀ * R * Q) * S := hX_eq
  have hQMQ : Qᵀ * M * Q = Qᵀ * R * Q := by
    calc Qᵀ * M * Q
        = (S⁻¹ * S) * (Qᵀ * M * Q) * (S * S⁻¹) := by
          rw [nonsing_inv_mul S hS_det, mul_nonsing_inv S hS_det, Matrix.one_mul, Matrix.mul_one]
      _ = S⁻¹ * (S * (Qᵀ * M * Q) * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * (Qᵀ * R * Q) * S) * S⁻¹ := by rw [hSQMQS]
      _ = (S⁻¹ * S) * (Qᵀ * R * Q) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * R * Q := by
          rw [nonsing_inv_mul S hS_det, mul_nonsing_inv S hS_det, Matrix.one_mul, Matrix.mul_one]
  calc (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace
      = (Q * Qᵀ * R).trace := by rw [hproj_eq]
    _ = (Qᵀ * R * Q).trace := by
        rw [Matrix.mul_assoc Q Qᵀ R, trace_mul_comm Q (Qᵀ * R), Matrix.mul_assoc]
    _ = (Qᵀ * M * Q).trace := by rw [hQMQ]
    _ ≤ M.trace := trace_transpose_mul_mul_le_of_orthonormal hM_psd hQ_ortho

/-- **Key trace lower bound for `SR-k` (`Injective U.mulVec` form).** For positive-semidefinite
`R : Matrix (Fin d) (Fin d) ℝ` and `U : Matrix (Fin d) (Fin k) ℝ` with injective `U.mulVec`,
`(U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ≤ (R * U * (Uᵀ * R * U).pinv * Uᵀ * R).trace`. -/
theorem trace_proj_mul_le_trace_pinv_of_mulVec_injective {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : Function.Injective U.mulVec) :
    (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ≤ (R * U * (Uᵀ * R * U).pinv * Uᵀ * R).trace := by
  have hunit : IsUnit (Uᵀ * U) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mpr hU
  exact trace_proj_mul_le_trace_pinv_of_isUnit hR hunit

/-- **Key trace lower bound for `SR-k` (`U.rank = k` form).** For positive-semidefinite
`R : Matrix (Fin d) (Fin d) ℝ` and full-column-rank `U : Matrix (Fin d) (Fin k) ℝ` (`U.rank = k`),
`(U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ≤ (R * U * (Uᵀ * R * U).pinv * Uᵀ * R).trace`. -/
theorem trace_proj_mul_le_trace_pinv_of_rank_eq {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : U.rank = k) :
    (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ≤ (R * U * (Uᵀ * R * U).pinv * Uᵀ * R).trace := by
  have hunit : IsUnit (Uᵀ * U) := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card U).mpr
        (hU.trans (Fintype.card_fin k).symm)
  exact trace_proj_mul_le_trace_pinv_of_isUnit hR hunit

end TraceInequality

/-! ### 4. One-Step Trace Contraction for Randomized and Greedy `SR-k` Updates (Theorem 3.6) -/

section Contraction

/-- **Orthonormal projected trace lower bound.** For any matrix `R : Matrix (Fin d) (Fin d) ℝ` and
any column-orthonormal `U : Matrix (Fin d) (Fin k) ℝ` (`Uᵀ * U = 1`) satisfying
`((k : ℝ) / (d : ℝ)) * R.trace ≤ (Uᵀ * R * U).trace`, one has
`((k : ℝ) / (d : ℝ)) * R.trace ≤ (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace`. -/
theorem trace_proj_mul_ge_of_orthonormal {d k : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (htr : ((k : ℝ) / (d : ℝ)) * R.trace ≤ (Uᵀ * R * U).trace) :
    ((k : ℝ) / (d : ℝ)) * R.trace ≤ (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace := by
  have heq : (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace = (Uᵀ * R * U).trace := by
    rw [hU, inv_one, Matrix.mul_one, Matrix.mul_assoc U Uᵀ R, trace_mul_comm U (Uᵀ * R),
      Matrix.mul_assoc]
  linarith

/-- Exact trace decomposition of the `SR-k` residual:
`(srkUpdate G A U - A).trace =
  (G - A).trace - ((G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A)).trace`. -/
theorem trace_srkUpdate_sub_eq {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    (srkUpdate G A U - A).trace =
      (G - A).trace - ((G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A)).trace := by
  rw [srkUpdate_def, sub_right_comm, trace_sub]

/-- **Deterministic `SR-k` trace contraction for column-orthonormal directions.**
If `A ≤ G` in the Loewner order and `U : Matrix (Fin d) (Fin k) ℝ` satisfies `Uᵀ * U = 1` and
`((k : ℝ) / (d : ℝ)) * (G - A).trace ≤ (Uᵀ * (G - A) * U).trace`, then
`(srkUpdate G A U - A).trace ≤ (1 - (k : ℝ) / (d : ℝ)) * (G - A).trace`. -/
theorem trace_srkUpdate_sub_le_of_orthonormal {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (htr : ((k : ℝ) / (d : ℝ)) * (G - A).trace ≤ (Uᵀ * (G - A) * U).trace) :
    (srkUpdate G A U - A).trace ≤ (1 - (k : ℝ) / (d : ℝ)) * (G - A).trace := by
  set R : Matrix (Fin d) (Fin d) ℝ := G - A
  have hR : R.PosSemidef := Matrix.le_iff.mp hAG
  have hunit : IsUnit (Uᵀ * U) := by rw [hU]; exact isUnit_one
  have hkey := trace_proj_mul_le_trace_pinv_of_isUnit hR hunit
  have hortho := trace_proj_mul_ge_of_orthonormal hU htr
  rw [trace_srkUpdate_sub_eq]
  linarith

/-- **Greedy `SR-k` one-step trace contraction (Theorem 3.6(b)).**
If `A ≤ G` in the Loewner order on `Matrix (Fin d) (Fin d) ℝ` and `k ≤ d`, then for the greedy
coordinate direction matrix `U = greedyCoordMatrix k (G - A)`,
`srkMeasure A (srkUpdate G A (greedyCoordMatrix k (G - A))) ≤
  (1 - (k : ℝ) / (d : ℝ)) * srkMeasure A G`. -/
theorem srkMeasure_srkUpdate_greedyCoordMatrix_le {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G) (hkd : k ≤ d) :
    srkMeasure A (srkUpdate G A (greedyCoordMatrix k (G - A))) ≤
      (1 - (k : ℝ) / (d : ℝ)) * srkMeasure A G := by
  rw [srkMeasure_def, srkMeasure_def]
  exact trace_srkUpdate_sub_le_of_orthonormal hAG
    (transpose_mul_greedyCoordMatrix hkd (G - A))
    (trace_transpose_mul_greedyCoordMatrix_ge hkd (G - A))

/-- Bochner integrability of the `SR-k` trace residual `U ↦ (srkUpdate G A U - A).trace` under any
finite measure `μ` on `Matrix (Fin d) (Fin k) ℝ` whenever `A ≤ G`. -/
theorem integrable_trace_srkUpdate_sub {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G)
    (μ : Measure (Matrix (Fin d) (Fin k) ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ (srkUpdate G A U - A).trace) μ := by
  have hmeas : Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ (srkUpdate G A U - A).trace) := by
    have hm1 : Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ srkUpdate G A U - A) :=
      (measurable_srkUpdate_right (k := k) (Matrix.le_iff.mp hAG).isHermitian).sub
        (measurable_const (a := A))
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (Matrix.measurable_apply (i := i) (j := i)).comp hm1
  refine (integrable_const |(G - A).trace|).mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all μ fun U ↦ ?_
  have hlow : 0 ≤ (srkUpdate G A U - A).trace :=
    (Matrix.le_iff.mp (le_srkUpdate hAG U)).trace_nonneg
  have hhigh : (srkUpdate G A U - A).trace ≤ (G - A).trace := by
    have hcorr : 0 ≤ ((G - A) * U * (Uᵀ * (G - A) * U).pinv * Uᵀ * (G - A)).trace :=
      (posSemidef_srkCorrection hAG U).trace_nonneg
    rw [trace_srkUpdate_sub_eq]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  exact hhigh.trans (le_abs_self _)

/-- Specialization of `integrable_trace_srkUpdate_sub` to `stdGaussianMatrix d k`. -/
theorem integrable_trace_srkUpdate_sub_stdGaussianMatrix {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} (hAG : A ≤ G) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ (srkUpdate G A U - A).trace)
      (stdGaussianMatrix d k) :=
  integrable_trace_srkUpdate_sub hAG (stdGaussianMatrix d k)

/-- **Randomized `SR-k` expected trace contraction (trace form).**
If `A ≤ G` in the Loewner order on `Matrix (Fin d) (Fin d) ℝ` and `k ≤ d`, then under
`U ~ stdGaussianMatrix d k`,
`∫ U, (srkUpdate G A U - A).trace ∂(stdGaussianMatrix d k) ≤
  (1 - (k : ℝ) / (d : ℝ)) * (G - A).trace`. -/
theorem integral_trace_srkUpdate_sub_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hAG : A ≤ G) (hkd : k ≤ d) :
    ∫ U, (srkUpdate G A U - A).trace ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / (d : ℝ)) * (G - A).trace := by
  set μ : Measure (Matrix (Fin d) (Fin k) ℝ) := stdGaussianMatrix d k
  set R : Matrix (Fin d) (Fin d) ℝ := G - A
  have hR : R.PosSemidef := Matrix.le_iff.mp hAG
  have hInt_res : Integrable (fun U ↦ (srkUpdate G A U - A).trace) μ :=
    integrable_trace_srkUpdate_sub_stdGaussianMatrix hAG
  have hInt_upper : Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦
      R.trace - (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace) μ :=
    (integrable_const R.trace).sub (integrable_trace_proj_mul_stdGaussianMatrix d k R)
  have hae_le : (fun U ↦ (srkUpdate G A U - A).trace) ≤ᵐ[μ]
      fun U ↦ R.trace - (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    have hkey := trace_proj_mul_le_trace_pinv_of_isUnit hR hU
    rw [trace_srkUpdate_sub_eq]
    linarith
  calc ∫ U, (srkUpdate G A U - A).trace ∂μ
      ≤ ∫ U, R.trace - (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ∂μ :=
        integral_mono_ae hInt_res hInt_upper hae_le
    _ = (∫ _U, R.trace ∂μ) - ∫ U, (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ∂μ :=
        integral_sub (integrable_const R.trace)
          (integrable_trace_proj_mul_stdGaussianMatrix d k R)
    _ = R.trace - ((k : ℝ) / (d : ℝ)) * R.trace := by
        rw [integral_const, integral_trace_proj_mul_stdGaussianMatrix hkd R]; simp [μ]
    _ = (1 - (k : ℝ) / (d : ℝ)) * R.trace := by ring

/-- **Randomized `SR-k` expected trace contraction (Theorem 3.6(a)).**
If `A ≤ G` in the Loewner order on `Matrix (Fin d) (Fin d) ℝ` and `k ≤ d`, then under
`U ~ stdGaussianMatrix d k`,
`∫ U, srkMeasure A (srkUpdate G A U) ∂(stdGaussianMatrix d k) ≤
  (1 - (k : ℝ) / (d : ℝ)) * srkMeasure A G`. -/
theorem integral_srkMeasure_srkUpdate_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hAG : A ≤ G) (hkd : k ≤ d) :
    ∫ U, srkMeasure A (srkUpdate G A U) ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / (d : ℝ)) * srkMeasure A G := by
  simp_rw [srkMeasure_def]
  exact integral_trace_srkUpdate_sub_le hAG hkd

end Contraction

end Papers.arxiv_2303_16188
