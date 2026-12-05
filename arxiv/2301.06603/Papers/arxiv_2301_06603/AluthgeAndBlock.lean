module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Bakherad, Monire Hajmohamadi,
   Rahmatollah Lashkaripour, Satyajit Sahoo, "Some extensions of Berezin number inequalities on
   operators", arXiv:2301.06603, https://arxiv.org/abs/2301.06603. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06603.Defs
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Generalized Aluthge Transform and Block Operator Inequalities (`arXiv:2301.06603`, Section 3.1)

This module formalizes Section 3 (Part 1) of Bakherad, Hajmohamadi, Lashkaripour, and Sahoo,
*Some extensions of Berezin number inequalities on operators* (`arXiv:2301.06603v1`), under
standard Lean axioms:

* Block polar decomposition and generalized Aluthge transform for $2 \times 2$ off-diagonal
  operator matrices (`modulus_blockOp_offDiag`, `rpow_blockOp_diag`,
  `polarFactor_blockOp_offDiag`, `aluthgeTransform_blockOp_offDiag`, `opNorm_blockOp_offDiag`,
  `numericalRadius_blockOp_offDiag_le`).
* **Theorem 3.1** (`theorem3_1`): Berezin number upper bound for the generalized Aluthge
  transform of an off-diagonal $2 \times 2$ block operator matrix.
* **Theorem 3.2 and Remark 3.3** (counterexample and sharp repairs): explicit rank-one
  counterexample on `EuclideanSpace ℂ (Fin 2)` refuting the literal Berezin-number statements
  (`theorem3_2_counterexample`, `theorem3_2_not_true`, `remark3_3_counterexample`,
  `remark3_3_not_true`), together with the sharp numerical-radius and Berezin-number repairs
  (`numericalRadius_le_quarter_norm_rpow_add_half_aluthge`, `theorem3_2_repaired`,
  `numericalRadius_le_half_norm_add_half_aluthge`, `remark3_3_repaired`).
* **Corollary 3.4** (`corollary3_4`) and **Corollary 3.5** (`corollary3_5`): off-diagonal block
  Berezin number bound and operator-norm triangle inequality refinement.
* **Theorem 3.6** (`theorem3_6`) and **Theorem 3.7** (`theorem3_7`): parameterized Berezin
  number bounds for general $2 \times 2$ operator matrices.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06603

open scoped ComplexConjugate ENNReal InnerProductSpace Real
open ContinuousLinearMap

/-! ### 1. Block Polar Decomposition and Generalized Aluthge Transform -/

section BlockPolar

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private theorem isPositive_blockOp_diag {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    (blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B).IsPositive := by
  have hsymm : (blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B).IsSymmetric := by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, isSelfAdjoint_blockOp_iff]
    refine ⟨?_, ?_, by simp⟩
    · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA.isSymmetric
    · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hB.isSymmetric
  refine ⟨hsymm, fun z ↦ ?_⟩
  have hinner : ⟪blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B z, z⟫_ℂ =
      ⟪A z.fst, z.fst⟫_ℂ + ⟪B z.snd, z.snd⟫_ℂ := by
    rw [WithLp.prod_inner_apply]
    simp
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hinner, map_add]
  exact add_nonneg
    (by simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hA.2 z.fst)
    (by simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hB.2 z.snd)

/-- The modulus of a $2 \times 2$ off-diagonal operator matrix
$\begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}$ is the diagonal operator matrix
$\begin{bmatrix} |Y| & 0 \\ 0 & |X| \end{bmatrix}$. -/
theorem modulus_blockOp_offDiag (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) :
    (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)).modulus =
      blockOp Y.modulus (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) X.modulus := by
  symm
  rw [ContinuousLinearMap.eq_modulus_iff]
  refine ⟨isPositive_blockOp_diag Y.isPositive_modulus X.isPositive_modulus, ?_⟩
  rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp]
  simp [modulus_comp_modulus]

/-- Real powers of a nonnegative $2 \times 2$ diagonal block operator act entrywise:
$\begin{bmatrix} A & 0 \\ 0 & B \end{bmatrix}^t =
\begin{bmatrix} A^t & 0 \\ 0 & B^t \end{bmatrix}$ for $A, B \ge 0$ and $t \ge 0$. -/
theorem rpow_blockOp_diag {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B) ^ t =
      blockOp (A ^ t) (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) (B ^ t) := by
  have hApos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hBpos : B.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  have hAB : 0 ≤ blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_blockOp_diag hApos hBpos)
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ t) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr ht
  have hspec₁ : spectrum ℝ (blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B) ∪
      spectrum ℝ A ⊆ Set.Ici 0 :=
    Set.union_subset (fun _ hr ↦ spectrum_nonneg_of_nonneg hAB hr)
      (fun _ hr ↦ spectrum_nonneg_of_nonneg hA hr)
  have hspec₂ : spectrum ℝ (blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B) ∪
      spectrum ℝ B ⊆ Set.Ici 0 :=
    Set.union_subset (fun _ hr ↦ spectrum_nonneg_of_nonneg hAB hr)
      (fun _ hr ↦ spectrum_nonneg_of_nonneg hB hr)
  have hfst_comm : WithLp.fstL 2 ℂ H₁ H₂ ∘L blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B =
      A ∘L WithLp.fstL 2 ℂ H₁ H₂ := by
    ext x; simp
  have hsnd_comm : WithLp.sndL 2 ℂ H₁ H₂ ∘L blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B =
      B ∘L WithLp.sndL 2 ℂ H₁ H₂ := by
    ext x; simp
  have hfst : WithLp.fstL 2 ℂ H₁ H₂ ∘L
      (blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B) ^ t =
      (A ^ t) ∘L WithLp.fstL 2 ℂ H₁ H₂ := by
    rw [CFC.rpow_eq_cfc_real hAB, CFC.rpow_eq_cfc_real hA]
    exact cfc_comp_eq_comp_cfc hAB.isSelfAdjoint hA.isSelfAdjoint hfst_comm (hcont.mono hspec₁)
  have hsnd : WithLp.sndL 2 ℂ H₁ H₂ ∘L
      (blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) B) ^ t =
      (B ^ t) ∘L WithLp.sndL 2 ℂ H₁ H₂ := by
    rw [CFC.rpow_eq_cfc_real hAB, CFC.rpow_eq_cfc_real hB]
    exact cfc_comp_eq_comp_cfc hAB.isSelfAdjoint hB.isSelfAdjoint hsnd_comm (hcont.mono hspec₂)
  ext z
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · have h1 := DFunLike.congr_fun hfst z
    simpa [comp_apply, fst_blockOp_apply] using h1
  · have h2 := DFunLike.congr_fun hsnd z
    simpa [comp_apply, snd_blockOp_apply] using h2

/-- The polar factor of a $2 \times 2$ off-diagonal operator matrix
$\begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}$ is $\begin{bmatrix} 0 & U \\ V & 0 \end{bmatrix}$,
where $U$ and $V$ are the polar factors of $X$ and $Y$. -/
theorem polarFactor_blockOp_offDiag (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) :
    (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)).polarFactor =
      blockOp (0 : H₁ →L[ℂ] H₁) X.polarFactor Y.polarFactor (0 : H₂ →L[ℂ] H₂) := by
  symm
  refine ContinuousLinearMap.eq_polarFactor ?_ ?_
  · rw [modulus_blockOp_offDiag, blockOp_comp_blockOp]
    simp [polarFactor_comp_modulus]
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    have hX : z.snd ∈ X.ker := by
      rw [LinearMap.mem_ker]
      have h1 := congrArg (fun w : WithLp 2 (H₁ × H₂) ↦ w.fst) hz
      simpa [fst_blockOp_apply] using h1
    have hY : z.fst ∈ Y.ker := by
      rw [LinearMap.mem_ker]
      have h2 := congrArg (fun w : WithLp 2 (H₁ × H₂) ↦ w.snd) hz
      simpa [snd_blockOp_apply] using h2
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simpa [fst_blockOp_apply] using X.polarFactor_apply_of_mem_ker hX
    · simpa [snd_blockOp_apply] using Y.polarFactor_apply_of_mem_ker hY

/-- Formula for the generalized Aluthge transform of a $2 \times 2$ off-diagonal operator matrix
$T = \begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}$ for $t \in [0, 1]$. -/
theorem aluthgeTransform_blockOp_offDiag (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aluthgeTransform (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)) t =
      blockOp (0 : H₁ →L[ℂ] H₁)
        ((Y.modulus ^ t) ∘L X.polarFactor ∘L (X.modulus ^ (1 - t)))
        ((X.modulus ^ t) ∘L Y.polarFactor ∘L (Y.modulus ^ (1 - t)))
        (0 : H₂ →L[ℂ] H₂) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [aluthgeTransform_def, modulus_blockOp_offDiag, polarFactor_blockOp_offDiag,
    rpow_blockOp_diag Y.modulus_nonneg X.modulus_nonneg ht.1,
    rpow_blockOp_diag Y.modulus_nonneg X.modulus_nonneg h1t,
    blockOp_comp_blockOp, blockOp_comp_blockOp]
  simp

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The operator norm of a $2 \times 2$ off-diagonal block operator matrix is the maximum of the
norms of its off-diagonal entries:
$\left\|\begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}\right\| = \max(\|X\|, \|Y\|)$. -/
theorem opNorm_blockOp_offDiag (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) :
    ‖blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)‖ = max ‖X‖ ‖Y‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (le_max_of_le_left (norm_nonneg X)) fun z ↦ ?_
    set M : ℝ := max ‖X‖ ‖Y‖
    have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg X)
    have hX : ‖X z.snd‖ ≤ M * ‖z.snd‖ :=
      (X.le_opNorm z.snd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hY : ‖Y z.fst‖ ≤ M * ‖z.fst‖ :=
      (Y.le_opNorm z.fst).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hsq : ‖blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂) z‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, fst_blockOp_apply, snd_blockOp_apply]
      simp only [zero_apply, zero_add, add_zero]
      have hzsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
      rw [mul_pow, hzsq]
      nlinarith [sq_le_sq₀ (norm_nonneg (X z.snd)) (mul_nonneg hM (norm_nonneg z.snd)) |>.mpr hX,
        sq_le_sq₀ (norm_nonneg (Y z.fst)) (mul_nonneg hM (norm_nonneg z.fst)) |>.mpr hY]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg z))).mp hsq
  · refine max_le ?_ ?_
    · simpa [blockEntry12_blockOp] using
        opNorm_blockEntry12_le (M := blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂))
    · simpa [blockEntry21_blockOp] using
        opNorm_blockEntry21_le (M := blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂))

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Numerical radius upper bound for a $2 \times 2$ off-diagonal block operator matrix:
$w\left(\begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}\right) \le \frac{1}{2}(\|X\| + \|Y\|)$. -/
theorem numericalRadius_blockOp_offDiag_le (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) :
    (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)).numericalRadius ≤
      (1 / 2 : ℝ) * (‖X‖ + ‖Y‖) := by
  rw [numericalRadius_le_iff (by positivity)]
  intro z hz
  rw [inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, zero_add, add_zero]
  have h1 : ‖⟪z.fst, X z.snd⟫_ℂ‖ ≤ ‖X‖ * (‖z.fst‖ * ‖z.snd‖) := by
    calc ‖⟪z.fst, X z.snd⟫_ℂ‖
        ≤ ‖z.fst‖ * ‖X z.snd‖ := norm_inner_le_norm _ _
      _ ≤ ‖z.fst‖ * (‖X‖ * ‖z.snd‖) :=
          mul_le_mul_of_nonneg_left (X.le_opNorm z.snd) (norm_nonneg _)
      _ = ‖X‖ * (‖z.fst‖ * ‖z.snd‖) := by ring
  have h2 : ‖⟪z.snd, Y z.fst⟫_ℂ‖ ≤ ‖Y‖ * (‖z.fst‖ * ‖z.snd‖) := by
    calc ‖⟪z.snd, Y z.fst⟫_ℂ‖
        ≤ ‖z.snd‖ * ‖Y z.fst‖ := norm_inner_le_norm _ _
      _ ≤ ‖z.snd‖ * (‖Y‖ * ‖z.fst‖) :=
          mul_le_mul_of_nonneg_left (Y.le_opNorm z.fst) (norm_nonneg _)
      _ = ‖Y‖ * (‖z.fst‖ * ‖z.snd‖) := by ring
  have ham : ‖z.fst‖ * ‖z.snd‖ ≤ 1 / 2 := by
    have hzsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
    nlinarith [sq_nonneg (‖z.fst‖ - ‖z.snd‖)]
  calc ‖⟪z.fst, X z.snd⟫_ℂ + ⟪z.snd, Y z.fst⟫_ℂ‖
      ≤ ‖⟪z.fst, X z.snd⟫_ℂ‖ + ‖⟪z.snd, Y z.fst⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (‖X‖ + ‖Y‖) * (‖z.fst‖ * ‖z.snd‖) := by linarith
    _ ≤ (‖X‖ + ‖Y‖) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left ham (add_nonneg (norm_nonneg X) (norm_nonneg Y))
    _ = (1 / 2 : ℝ) * (‖X‖ + ‖Y‖) := by ring

end BlockPolar

/-! ### 2. Theorem 3.1 -/

section Theorem3_1

variable {H₁ H₂ Ω₁ Ω₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Polar-factor norm reduction for the off-diagonal blocks of the generalized Aluthge transform:
$\||Y|^t U |X|^{1-t}\| \le \||Y|^t |X^*|^{1-t}\|$ for $t \in [0, 1]$. -/
theorem norm_rpow_modulus_comp_polarFactor_comp_rpow_le
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(Y.modulus ^ t) ∘L X.polarFactor ∘L (X.modulus ^ (1 - t))‖ ≤
      ‖(Y.modulus ^ t) ∘L (X.adjoint.modulus ^ (1 - t))‖ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [ContinuousLinearMap.polarFactor_comp_rpow_modulus X h1t, ← comp_assoc]
  exact (opNorm_comp_le _ _).trans <|
    mul_le_of_le_one_right (norm_nonneg _) X.norm_polarFactor_le_one

/-- Numerical radius version of Theorem 3.1: for $T = \begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}$
and $t \in [0, 1]$,
$w(\tilde{T}_t) \le \frac{1}{2}(\||Y|^t |X^*|^{1-t}\| + \||X|^t |Y^*|^{1-t}\|)$. -/
theorem numericalRadius_aluthgeTransform_blockOp_offDiag_le
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (aluthgeTransform (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)) t).numericalRadius ≤
      (1 / 2 : ℝ) * (‖(Y.modulus ^ t) ∘L (X.adjoint.modulus ^ (1 - t))‖ +
        ‖(X.modulus ^ t) ∘L (Y.adjoint.modulus ^ (1 - t))‖) := by
  rw [aluthgeTransform_blockOp_offDiag X Y ht]
  refine (numericalRadius_blockOp_offDiag_le _ _).trans ?_
  have h1 := norm_rpow_modulus_comp_polarFactor_comp_rpow_le X Y ht
  have h2 := norm_rpow_modulus_comp_polarFactor_comp_rpow_le Y X ht
  linarith

/-- **Theorem 3.1**: For $T = \begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix} \in
\mathcal{B}(\mathcal{H}_1 \oplus \mathcal{H}_2)$ and $t \in [0, 1]$,
$\mathbf{ber}(\tilde{T}_t) \le \frac{1}{2}(\||Y|^t |X^*|^{1-t}\| + \||X|^t |Y^*|^{1-t}\|)$. -/
theorem theorem3_1 [RKHS ℂ H₁ Ω₁ ℂ] [RKHS ℂ H₂ Ω₂ ℂ]
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (aluthgeTransform (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)) t) ≤
      (1 / 2 : ℝ) * (‖(Y.modulus ^ t) ∘L (X.adjoint.modulus ^ (1 - t))‖ +
        ‖(X.modulus ^ t) ∘L (Y.adjoint.modulus ^ (1 - t))‖) :=
  (blockBerezinNumber_le_numericalRadius _).trans
    (numericalRadius_aluthgeTransform_blockOp_offDiag_le X Y ht)

end Theorem3_1

/-! ### 3. Theorem 3.2 and Remark 3.3: Counterexample and Sharp Repair -/

section Theorem3_2AndRemark3_3

section Counterexample

private abbrev E₂ := EuclideanSpace ℂ (Fin 2)

private def e0 : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

private def e1 : E₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

private def ceVecW : E₂ := e0 + e1

private def ceVecV : E₂ := (√2 : ℝ)⁻¹ • ceVecW

private def ceOp : E₂ →L[ℂ] E₂ := InnerProductSpace.rankOne ℂ e0 ceVecW

private def ceProj : E₂ →L[ℂ] E₂ := InnerProductSpace.rankOne ℂ ceVecV ceVecV

private theorem inner_e0_e0 : ⟪e0, e0⟫_ℂ = 1 := by
  simp [e0]

private theorem inner_e1_e1 : ⟪e1, e1⟫_ℂ = 1 := by
  simp [e1]

private theorem inner_e0_e1 : ⟪e0, e1⟫_ℂ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

private theorem inner_e1_e0 : ⟪e1, e0⟫_ℂ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

private theorem norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private theorem inner_ceVecW_e0 : ⟪ceVecW, e0⟫_ℂ = 1 := by
  rw [ceVecW, inner_add_left, inner_e0_e0, inner_e1_e0, add_zero]

private theorem inner_ceVecW_e1 : ⟪ceVecW, e1⟫_ℂ = 1 := by
  rw [ceVecW, inner_add_left, inner_e0_e1, inner_e1_e1, zero_add]

private theorem inner_ceVecW_ceVecW : ⟪ceVecW, ceVecW⟫_ℂ = (2 : ℂ) := by
  rw [ceVecW, inner_add_left, inner_add_right, inner_add_right, inner_e0_e0, inner_e0_e1,
    inner_e1_e0, inner_e1_e1]
  norm_num

private theorem norm_ceVecW : ‖ceVecW‖ = √2 := by
  have hsq : ‖ceVecW‖ ^ 2 = 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_ceVecW_ceVecW]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg ceVecW), hsq]

private theorem inner_ceVecV_ceVecV : ⟪ceVecV, ceVecV⟫_ℂ = 1 := by
  rw [ceVecV, ← Complex.coe_smul, inner_smul_left, inner_smul_right, inner_ceVecW_ceVecW,
    Complex.conj_ofReal]
  have hreal : (√2 : ℝ)⁻¹ * ((√2 : ℝ)⁻¹ * 2) = 1 := by
    have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]
    linarith
  exact_mod_cast hreal

private theorem inner_ceVecV_e0 : ⟪ceVecV, e0⟫_ℂ = ((√2 : ℝ)⁻¹ : ℂ) := by
  rw [ceVecV, ← Complex.coe_smul, inner_smul_left, inner_ceVecW_e0]
  simp

private theorem inner_ceVecV_e1 : ⟪ceVecV, e1⟫_ℂ = ((√2 : ℝ)⁻¹ : ℂ) := by
  rw [ceVecV, ← Complex.coe_smul, inner_smul_left, inner_ceVecW_e1]
  simp

private theorem norm_ceOp : ‖ceOp‖ = √2 := by
  rw [ceOp, InnerProductSpace.norm_rankOne, norm_e0, norm_ceVecW, one_mul]

private theorem ceProj_comp_ceProj : ceProj ∘L ceProj = ceProj := by
  rw [ceProj, InnerProductSpace.rankOne_comp_rankOne, inner_ceVecV_ceVecV, one_smul]

private theorem isPositive_ceProj : ceProj.IsPositive := by
  have hsa : IsSelfAdjoint ceProj := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ceProj, InnerProductSpace.adjoint_rankOne]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ceProj, InnerProductSpace.rankOne_apply,
    inner_smul_left]
  have hmul : starRingEnd ℂ ⟪ceVecV, x⟫_ℂ * ⟪ceVecV, x⟫_ℂ = ((‖⟪ceVecV, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, RCLike.re_to_complex, Complex.ofReal_re]
  exact sq_nonneg _

private theorem isPositive_smul_ceProj {r : ℝ} (hr : 0 ≤ r) : (r • ceProj).IsPositive := by
  have hsa : IsSelfAdjoint (r • ceProj) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ← Complex.coe_smul, map_smulₛₗ]
    have hce : ceProj.adjoint = ceProj := by
      rw [ceProj, InnerProductSpace.adjoint_rankOne]
    simp [hce]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  exact mul_nonneg hr
    (by simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using isPositive_ceProj.2 x)

private theorem modulus_ceOp : ceOp.modulus = (√2 : ℝ) • ceProj := by
  symm
  rw [ContinuousLinearMap.eq_modulus_iff]
  refine ⟨isPositive_smul_ceProj (Real.sqrt_nonneg 2), ?_⟩
  rw [comp_smul, smul_comp, smul_smul, ceProj_comp_ceProj, Real.mul_self_sqrt (by norm_num)]
  rw [ceOp, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne,
    inner_e0_e0, one_smul]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ceProj, smul_apply, InnerProductSpace.rankOne_apply, ceVecV]
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_smul,
    smul_smul]
  congr 1
  have hreal : (2 : ℝ) * (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 := by
    have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hne]
    linarith
  have hc : ((2 : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast hreal
  linear_combination ⟪ceVecW, x⟫_ℂ * hc

private theorem polarFactor_ceOp : ceOp.polarFactor = InnerProductSpace.rankOne ℂ e0 ceVecV := by
  symm
  refine ContinuousLinearMap.eq_polarFactor ?_ ?_
  · rw [modulus_ceOp, comp_smul, ceProj, InnerProductSpace.rankOne_comp_rankOne,
      inner_ceVecV_ceVecV, one_smul]
    apply ContinuousLinearMap.ext
    intro x
    simp only [ceOp, smul_apply, InnerProductSpace.rankOne_apply, ceVecV]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_smul]
    congr 1
    have hreal : (√2 : ℝ) * (√2 : ℝ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hc : ((√2 : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast hreal
    rw [← mul_assoc, hc, one_mul]
  · intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ceOp, InnerProductSpace.rankOne_apply] at hx
    have hw : ⟪ceVecW, x⟫_ℂ = 0 := by
      have h0 : ‖⟪ceVecW, x⟫_ℂ • e0‖ = 0 := by rw [hx, norm_zero]
      rw [norm_smul, norm_e0, mul_one, norm_eq_zero] at h0
      exact h0
    simp [InnerProductSpace.rankOne_apply, ceVecV, ← Complex.coe_smul, hw]

private theorem rpow_half_modulus_ceOp :
    ceOp.modulus ^ (1 / 2 : ℝ) = ((√2 : ℝ) ^ (1 / 2 : ℝ)) • ceProj := by
  set A : E₂ →L[ℂ] E₂ := ((√2 : ℝ) ^ (1 / 2 : ℝ)) • ceProj
  have hApos : A.IsPositive := isPositive_smul_ceProj (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
  have hAsq : A.adjoint ∘L A = ceOp.modulus := by
    have hAadj : A.adjoint = A :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hApos.isSymmetric)
    rw [hAadj, modulus_ceOp]
    simp only [A, comp_smul, smul_comp, smul_smul, ceProj_comp_ceProj]
    congr 1
    rw [← Real.rpow_add (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    norm_num
  have hB : ceOp.modulus ^ (1 / 2 : ℝ) = A.modulus := by
    rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg, ?_⟩
    rw [hAsq, ← rpow_add_of_nonneg ceOp.modulus_nonneg (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, CFC.rpow_one _ ceOp.modulus_nonneg]
  rw [hB, hApos.modulus_eq]

private theorem aluthgeTransform_ceOp_half : aluthgeTransform ceOp (1 / 2 : ℝ) = ceProj := by
  rw [aluthgeTransform_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, rpow_half_modulus_ceOp,
    polarFactor_ceOp]
  rw [comp_smul, smul_comp, comp_smul, smul_smul,
    ← Real.rpow_add (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  norm_num only
  rw [Real.rpow_one, ceProj, InnerProductSpace.rankOne_comp_rankOne, inner_ceVecV_ceVecV, one_smul,
    InnerProductSpace.rankOne_comp_rankOne, inner_ceVecV_e0, ← Complex.coe_smul, smul_smul]
  have hne : (√2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h1 : (√2 : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hne
  rw [h1, one_smul]

private theorem berezinNumber_ceOp : berezinNumber (Ω := Fin 2) ceOp = 1 := by
  apply le_antisymm
  · rw [berezinNumber_le_iff zero_le_one]
    intro i
    fin_cases i
    · rw [berezinSymbol_apply, normalizedKernel_euclideanSpace]
      change ‖⟪e0, ceOp e0⟫_ℂ‖ ≤ 1
      rw [ceOp, InnerProductSpace.rankOne_apply, inner_ceVecW_e0, one_smul, inner_e0_e0]
      simp
    · rw [berezinSymbol_apply, normalizedKernel_euclideanSpace]
      change ‖⟪e1, ceOp e1⟫_ℂ‖ ≤ 1
      rw [ceOp, InnerProductSpace.rankOne_apply, inner_ceVecW_e1, one_smul, inner_e1_e0]
      simp
  · have h0 := norm_berezinSymbol_le_berezinNumber (Ω := Fin 2) ceOp 0
    have hval : ‖berezinSymbol (Ω := Fin 2) ceOp 0‖ = 1 := by
      rw [berezinSymbol_apply, normalizedKernel_euclideanSpace]
      change ‖⟪e0, ceOp e0⟫_ℂ‖ = 1
      rw [ceOp, InnerProductSpace.rankOne_apply, inner_ceVecW_e0, one_smul, inner_e0_e0, norm_one]
    linarith

private theorem berezinNumber_ceProj : berezinNumber (Ω := Fin 2) ceProj = 1 / 2 := by
  have hval : ∀ i : Fin 2, ‖berezinSymbol (Ω := Fin 2) ceProj i‖ = 1 / 2 := by
    intro i
    fin_cases i
    · rw [berezinSymbol_apply, normalizedKernel_euclideanSpace]
      change ‖⟪e0, ceProj e0⟫_ℂ‖ = 1 / 2
      rw [ceProj, InnerProductSpace.rankOne_apply, inner_smul_right, inner_ceVecV_e0,
        ← inner_conj_symm e0 ceVecV, inner_ceVecV_e0, norm_mul, starRingEnd_apply, norm_star,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · rw [berezinSymbol_apply, normalizedKernel_euclideanSpace]
      change ‖⟪e1, ceProj e1⟫_ℂ‖ = 1 / 2
      rw [ceProj, InnerProductSpace.rankOne_apply, inner_smul_right, inner_ceVecV_e1,
        ← inner_conj_symm e1 ceVecV, inner_ceVecV_e1, norm_mul, starRingEnd_apply, norm_star,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
  apply le_antisymm
  · rw [berezinNumber_le_iff (by norm_num)]
    intro i; exact (hval i).le
  · exact (hval 0).symm.trans_le (norm_berezinSymbol_le_berezinNumber (Ω := Fin 2) ceProj 0)

/-- Counterexample to the literal statement of **Theorem 3.2**: on `EuclideanSpace ℂ (Fin 2)` at
$t = 1/2$, the rank-one operator $T(x_0, x_1) = (x_0 + x_1, 0)$ satisfies
$\frac{1}{4}\||T|^{2t} + |T|^{2(1-t)}\| + \frac{1}{2}\mathbf{ber}(\tilde{T}_t) =
\frac{\sqrt{2}}{2} + \frac{1}{4} < 1 = \mathbf{ber}(T)$. -/
theorem theorem3_2_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 / 4 : ℝ) * ‖T.modulus ^ (2 * t) + T.modulus ^ (2 * (1 - t))‖ +
          (1 / 2 : ℝ) * berezinNumber (Ω := Fin 2) (aluthgeTransform T t) <
        berezinNumber (Ω := Fin 2) T := by
  refine ⟨ceOp, 1 / 2, by norm_num, ?_⟩
  rw [berezinNumber_ceOp, aluthgeTransform_ceOp_half, berezinNumber_ceProj]
  have hrhs : ‖ceOp.modulus ^ (2 * (1 / 2 : ℝ)) + ceOp.modulus ^ (2 * (1 - 1 / 2 : ℝ))‖ =
      2 * √2 := by
    have h1 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    have h2 : (2 : ℝ) * (1 - 1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, h2, CFC.rpow_one _ ceOp.modulus_nonneg, ← two_smul ℝ ceOp.modulus, norm_smul,
      Real.norm_ofNat, norm_modulus, norm_ceOp]
  rw [hrhs]
  have hsqrt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Negation of the universally quantified literal **Theorem 3.2** (under all Section 1 standing
assumptions: nonempty domain $\Omega$ and non-vanishing reproducing kernels $k_\lambda \ne 0$). -/
theorem theorem3_2_not_true :
    ¬ ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [RKHS ℂ H Ω ℂ] [Nonempty Ω],
        (∀ x : Ω, reproducingKernelVec H x ≠ 0) →
        ∀ (T : H →L[ℂ] H) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        berezinNumber (Ω := Ω) T ≤
          (1 / 4 : ℝ) * ‖T.modulus ^ (2 * t) + T.modulus ^ (2 * (1 - t))‖ +
            (1 / 2 : ℝ) * berezinNumber (Ω := Ω) (aluthgeTransform T t) := by
  intro hall
  obtain ⟨T, t, ht, hlt⟩ := theorem3_2_counterexample
  have hker : ∀ i : Fin 2, reproducingKernelVec (EuclideanSpace ℂ (Fin 2)) i ≠ 0 := fun i ↦ by
    intro h0
    have hn := norm_reproducingKernelVec_euclideanSpace i
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact hlt.not_ge (hall (EuclideanSpace ℂ (Fin 2)) (Fin 2) hker T t ht)

/-- Counterexample to the literal statement of **Remark 3.3**: on `EuclideanSpace ℂ (Fin 2)` at
$t = 1/2$, the rank-one operator $T(x_0, x_1) = (x_0 + x_1, 0)$ satisfies
$\frac{1}{2}\|T\| + \frac{1}{2}\mathbf{ber}(\tilde{T}_{1/2}) =
\frac{\sqrt{2}}{2} + \frac{1}{4} < 1 = \mathbf{ber}(T)$. -/
theorem remark3_3_counterexample :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (1 / 2 : ℝ) * ‖T‖ +
        (1 / 2 : ℝ) * berezinNumber (Ω := Fin 2) (aluthgeTransform T (1 / 2 : ℝ)) <
      berezinNumber (Ω := Fin 2) T := by
  refine ⟨ceOp, ?_⟩
  rw [norm_ceOp, aluthgeTransform_ceOp_half, berezinNumber_ceProj, berezinNumber_ceOp]
  have hsqrt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Negation of the universally quantified literal **Remark 3.3** (under all Section 1 standing
assumptions: nonempty domain $\Omega$ and non-vanishing reproducing kernels $k_\lambda \ne 0$). -/
theorem remark3_3_not_true :
    ¬ ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [RKHS ℂ H Ω ℂ] [Nonempty Ω],
        (∀ x : Ω, reproducingKernelVec H x ≠ 0) →
        ∀ (T : H →L[ℂ] H),
        berezinNumber (Ω := Ω) T ≤
          (1 / 2 : ℝ) * ‖T‖ +
            (1 / 2 : ℝ) * berezinNumber (Ω := Ω) (aluthgeTransform T (1 / 2 : ℝ)) := by
  intro hall
  obtain ⟨T, hlt⟩ := remark3_3_counterexample
  have hker : ∀ i : Fin 2, reproducingKernelVec (EuclideanSpace ℂ (Fin 2)) i ≠ 0 := fun i ↦ by
    intro h0
    have hn := norm_reproducingKernelVec_euclideanSpace i
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact hlt.not_ge (hall (EuclideanSpace ℂ (Fin 2)) (Fin 2) hker T)

end Counterexample

section SharpRepair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem spectralRadius_mul_comm (A B : E →L[ℂ] E) :
    spectralRadius ℂ (A * B) = spectralRadius ℂ (B * A) := by
  have hne : ∀ X : E →L[ℂ] E,
      spectralRadius ℂ X = ⨆ k ∈ spectrum ℂ X \ {0}, ‖k‖ₑ := by
    intro X
    rw [spectralRadius]
    apply le_antisymm
    · refine iSup₂_le fun k hk ↦ ?_
      rw [quasispectrum_eq_spectrum_union_zero ℂ X] at hk
      by_cases hk0 : k = 0
      · simp [hk0]
      · exact le_iSup₂_of_le k ⟨hk.resolve_right hk0, hk0⟩ le_rfl
    · refine iSup₂_le fun k hk ↦ ?_
      refine le_iSup₂_of_le k ?_ le_rfl
      rw [quasispectrum_eq_spectrum_union_zero ℂ X]
      exact Or.inl hk.1
  rw [hne (A * B), hne (B * A), spectrum.nonzero_mul_comm A B]

omit [CompleteSpace E] in
private theorem opNorm_blockOp_upper_left (M : E →L[ℂ] E) :
    ‖blockOp M (0 : E →L[ℂ] E) (0 : E →L[ℂ] E) (0 : E →L[ℂ] E)‖ = ‖M‖ := by
  apply le_antisymm
  · simpa using opNorm_blockOp_le (A := M) (B := (0 : E →L[ℂ] E))
      (C := (0 : E →L[ℂ] E)) (D := (0 : E →L[ℂ] E))
  · simpa [blockEntry11_blockOp] using
      opNorm_blockEntry11_le (M := blockOp M (0 : E →L[ℂ] E) (0 : E →L[ℂ] E) (0 : E →L[ℂ] E))

private theorem numericalRadius_le_weighted_aluthge (T : E →L[ℂ] E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    T.numericalRadius ≤
      (1 / 4 : ℝ) * ‖(α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t)) +
          (α ^ 2 : ℝ) • (T.modulus ^ (2 * (1 - t)))‖ +
        (1 / 2 : ℝ) * (aluthgeTransform T t).numericalRadius := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  set M : E →L[ℂ] E :=
    (α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t)) + (α ^ 2 : ℝ) • (T.modulus ^ (2 * (1 - t)))
  rw [numericalRadius_eq_sSup_norm_realPart]
  refine Real.sSup_le ?_
    (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg M))
      (mul_nonneg (by norm_num) (aluthgeTransform T t).numericalRadius_nonneg))
  rintro _ ⟨c, hc, rfl⟩
  have hcc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hα_mul : (α : ℂ) * (α⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hα.ne'
  have hα_mul' : (α⁻¹ : ℂ) * (α : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ hα.ne'
  set A : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
    blockOp ((α : ℂ) • c • (T.polarFactor ∘L (T.modulus ^ (1 - t))))
      ((α⁻¹ : ℂ) • (T.modulus ^ t)) 0 0
  set B : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
    blockOp ((α⁻¹ : ℂ) • (T.modulus ^ t)) 0
      ((α : ℂ) • (star c) • ((T.modulus ^ (1 - t)) ∘L T.polarFactor.adjoint)) 0
  have hAB : A * B = blockOp ((2 : ℝ) • (_root_.realPart (c • T) : E →L[ℂ] E)) 0 0 0 := by
    rw [mul_def, blockOp_comp_blockOp]
    simp only [comp_zero, zero_comp, add_zero]
    congr 1
    have hterm1 :
        ((α : ℂ) • c • (T.polarFactor ∘L (T.modulus ^ (1 - t)))) ∘L
          ((α⁻¹ : ℂ) • (T.modulus ^ t)) = c • T := by
      rw [comp_smul, smul_comp, smul_comp, smul_smul, hα_mul', one_smul,
        comp_assoc, ← rpow_add_of_nonneg T.modulus_nonneg h1t ht.1]
      have hsum : (1 - t) + t = 1 := by ring
      rw [hsum, CFC.rpow_one _ T.modulus_nonneg, polarFactor_comp_modulus]
    have hterm2 :
        ((α⁻¹ : ℂ) • (T.modulus ^ t)) ∘L
          ((α : ℂ) • (star c) • ((T.modulus ^ (1 - t)) ∘L T.polarFactor.adjoint)) =
        (star c) • T.adjoint := by
      rw [comp_smul, comp_smul, smul_comp, smul_smul, smul_smul, mul_right_comm, hα_mul, one_mul,
        ← comp_assoc, ← rpow_add_of_nonneg T.modulus_nonneg ht.1 h1t]
      have hsum : t + (1 - t) = 1 := by ring
      rw [hsum, CFC.rpow_one _ T.modulus_nonneg, modulus_comp_adjoint_polarFactor]
    rw [hterm1, hterm2, realPart_apply_coe, smul_smul]
    norm_num only
    rw [one_smul, star_eq_adjoint, map_smulₛₗ, starRingEnd_apply]
  have hAB_sa : IsSelfAdjoint (A * B) := by
    rw [hAB, isSelfAdjoint_blockOp_iff]
    refine ⟨?_, IsSelfAdjoint.zero _, by simp⟩
    have hre : IsSelfAdjoint (_root_.realPart (c • T) : E →L[ℂ] E) := (_root_.realPart (c • T)).2
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ← Complex.coe_smul, map_smulₛₗ]
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hre
    simp [hre, map_ofNat]
  have hnorm_AB : 2 * ‖(_root_.realPart (c • T) : E →L[ℂ] E)‖ =
      (spectralRadius ℂ (A * B)).toReal := by
    rw [hAB_sa.toReal_spectralRadius_complex_eq_norm, hAB, opNorm_blockOp_upper_left,
      norm_smul, Real.norm_ofNat]
  have hBA : B * A =
      blockOp (c • aluthgeTransform T t)
        ((α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t)))
        ((α ^ 2 : ℝ) • ((T.modulus ^ (1 - t)) ∘L T.polarFactor.adjoint ∘L
          T.polarFactor ∘L (T.modulus ^ (1 - t))))
        ((c • aluthgeTransform T t).adjoint) := by
    rw [mul_def, blockOp_comp_blockOp]
    simp only [comp_zero, add_zero]
    congr 1
    · rw [comp_smul, comp_smul, smul_comp, smul_smul, smul_smul, mul_right_comm, hα_mul, one_mul,
        aluthgeTransform_def]
    · rw [comp_smul, smul_comp, smul_smul, ← sq, ← Complex.coe_smul,
        ← rpow_add_of_nonneg T.modulus_nonneg ht.1 ht.1, two_mul]
      push_cast
      rfl
    · rw [comp_smul, comp_smul, smul_comp, smul_comp, smul_smul, smul_smul, smul_smul]
      have hsc : (α : ℂ) * c * (α : ℂ) * star c = ((α ^ 2 : ℝ) : ℂ) := by
        calc (α : ℂ) * c * (α : ℂ) * star c
            = ((α : ℂ) * (α : ℂ)) * (star c * c) := by ring
          _ = ((α : ℂ) * (α : ℂ)) * 1 := by rw [hcc]
          _ = ((α ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsc, Complex.coe_smul, comp_assoc]
    · rw [comp_smul, smul_comp, smul_comp, smul_smul, hα_mul', one_smul,
        map_smulₛₗ, starRingEnd_apply, aluthgeTransform_def, adjoint_comp, adjoint_comp]
      have h1 : (T.modulus ^ (1 - t)).adjoint = T.modulus ^ (1 - t) :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (CFC.rpow_nonneg (a := T.modulus)).isSelfAdjoint
      have h2 : (T.modulus ^ t).adjoint = T.modulus ^ t :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (CFC.rpow_nonneg (a := T.modulus)).isSelfAdjoint
      rw [h1, h2, comp_assoc]
  have hBA_w : (B * A).numericalRadius ≤
      (aluthgeTransform T t).numericalRadius + (1 / 2 : ℝ) * ‖M‖ := by
    rw [numericalRadius_le_iff
      (add_nonneg (aluthgeTransform T t).numericalRadius_nonneg
        (mul_nonneg (by norm_num) (norm_nonneg M)))]
    intro z hz
    rw [hBA, inner_blockOp_apply]
    set x : E := z.fst
    set y : E := z.snd
    have hzsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
      change ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1
      rw [← WithLp.prod_norm_sq_eq_of_L2 z, hz, one_pow]
    have hdiag1 : ‖⟪x, (c • aluthgeTransform T t) x⟫_ℂ‖ ≤
        (aluthgeTransform T t).numericalRadius * ‖x‖ ^ 2 := by
      calc ‖⟪x, (c • aluthgeTransform T t) x⟫_ℂ‖
          ≤ (c • aluthgeTransform T t).numericalRadius * ‖x‖ ^ 2 :=
            (c • aluthgeTransform T t).norm_inner_apply_self_le_numericalRadius x
        _ = (aluthgeTransform T t).numericalRadius * ‖x‖ ^ 2 := by
            rw [numericalRadius_smul, hc, one_mul]
    have hdiag2 : ‖⟪y, (c • aluthgeTransform T t).adjoint y⟫_ℂ‖ ≤
        (aluthgeTransform T t).numericalRadius * ‖y‖ ^ 2 := by
      calc ‖⟪y, (c • aluthgeTransform T t).adjoint y⟫_ℂ‖
          ≤ (c • aluthgeTransform T t).adjoint.numericalRadius * ‖y‖ ^ 2 :=
            (c • aluthgeTransform T t).adjoint.norm_inner_apply_self_le_numericalRadius y
        _ = (aluthgeTransform T t).numericalRadius * ‖y‖ ^ 2 := by
            rw [numericalRadius_adjoint, numericalRadius_smul, hc, one_mul]
    have hMt_sa : (T.modulus ^ t).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (CFC.rpow_nonneg (a := T.modulus)).isSelfAdjoint
    have hM1t_sa : (T.modulus ^ (1 - t)).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (CFC.rpow_nonneg (a := T.modulus)).isSelfAdjoint
    have hoff1 : ‖⟪x, ((α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t))) y⟫_ℂ‖ ≤
        (1 / 2 : ℝ) * α⁻¹ ^ 2 * (‖(T.modulus ^ t) x‖ ^ 2 + ‖(T.modulus ^ t) y‖ ^ 2) := by
      rw [smul_apply, ← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α⁻¹), two_mul,
        rpow_add_of_nonneg T.modulus_nonneg ht.1 ht.1, comp_apply, ← hMt_sa.apply_clm]
      have hcs : ‖⟪(T.modulus ^ t) x, (T.modulus ^ t) y⟫_ℂ‖ ≤
          ‖(T.modulus ^ t) x‖ * ‖(T.modulus ^ t) y‖ := norm_inner_le_norm _ _
      have ham : ‖(T.modulus ^ t) x‖ * ‖(T.modulus ^ t) y‖ ≤
          (1 / 2 : ℝ) * (‖(T.modulus ^ t) x‖ ^ 2 + ‖(T.modulus ^ t) y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(T.modulus ^ t) x‖ - ‖(T.modulus ^ t) y‖)]
      calc α⁻¹ ^ 2 * ‖⟪(T.modulus ^ t) x, (T.modulus ^ t) y⟫_ℂ‖
          ≤ α⁻¹ ^ 2 * ((1 / 2 : ℝ) * (‖(T.modulus ^ t) x‖ ^ 2 + ‖(T.modulus ^ t) y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs.trans ham) (sq_nonneg α⁻¹)
        _ = (1 / 2 : ℝ) * α⁻¹ ^ 2 * (‖(T.modulus ^ t) x‖ ^ 2 + ‖(T.modulus ^ t) y‖ ^ 2) := by ring
    have hoff2 :
        ‖⟪y, ((α ^ 2 : ℝ) • ((T.modulus ^ (1 - t)) ∘L T.polarFactor.adjoint ∘L
          T.polarFactor ∘L (T.modulus ^ (1 - t)))) x⟫_ℂ‖ ≤
        (1 / 2 : ℝ) * α ^ 2 * (‖(T.modulus ^ (1 - t)) x‖ ^ 2 + ‖(T.modulus ^ (1 - t)) y‖ ^ 2) := by
      rw [smul_apply, ← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α)]
      simp only [comp_apply]
      rw [← hM1t_sa.apply_clm, adjoint_inner_right]
      have hU : ∀ u : E, ‖T.polarFactor u‖ ≤ ‖u‖ := fun u ↦
        (T.polarFactor.le_opNorm u).trans
          (mul_le_of_le_one_left (norm_nonneg u) T.norm_polarFactor_le_one)
      have hcs :
          ‖⟪T.polarFactor ((T.modulus ^ (1 - t)) y), T.polarFactor ((T.modulus ^ (1 - t)) x)⟫_ℂ‖ ≤
            ‖(T.modulus ^ (1 - t)) y‖ * ‖(T.modulus ^ (1 - t)) x‖ :=
        (norm_inner_le_norm _ _).trans <|
          mul_le_mul (hU _) (hU _) (norm_nonneg _) (norm_nonneg _)
      have ham : ‖(T.modulus ^ (1 - t)) y‖ * ‖(T.modulus ^ (1 - t)) x‖ ≤
          (1 / 2 : ℝ) * (‖(T.modulus ^ (1 - t)) x‖ ^ 2 + ‖(T.modulus ^ (1 - t)) y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(T.modulus ^ (1 - t)) x‖ - ‖(T.modulus ^ (1 - t)) y‖)]
      calc α ^ 2 *
            ‖⟪T.polarFactor ((T.modulus ^ (1 - t)) y),
              T.polarFactor ((T.modulus ^ (1 - t)) x)⟫_ℂ‖
          ≤ α ^ 2 * ((1 / 2 : ℝ) *
              (‖(T.modulus ^ (1 - t)) x‖ ^ 2 + ‖(T.modulus ^ (1 - t)) y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs.trans ham) (sq_nonneg α)
        _ = (1 / 2 : ℝ) * α ^ 2 *
              (‖(T.modulus ^ (1 - t)) x‖ ^ 2 + ‖(T.modulus ^ (1 - t)) y‖ ^ 2) := by ring
    have hMquad : ∀ u : E,
        α⁻¹ ^ 2 * ‖(T.modulus ^ t) u‖ ^ 2 + α ^ 2 * ‖(T.modulus ^ (1 - t)) u‖ ^ 2 ≤
          ‖M‖ * ‖u‖ ^ 2 := by
      intro u
      have hre : α⁻¹ ^ 2 * ‖(T.modulus ^ t) u‖ ^ 2 + α ^ 2 * ‖(T.modulus ^ (1 - t)) u‖ ^ 2 =
          RCLike.re ⟪M u, u⟫_ℂ := by
        rw [norm_rpow_apply_sq T.modulus_nonneg ht.1 u,
          norm_rpow_apply_sq T.modulus_nonneg h1t u]
        simp only [M, add_apply, smul_apply, ← Complex.coe_smul, inner_add_left, inner_smul_left,
          map_add, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
      rw [hre]
      calc RCLike.re ⟪M u, u⟫_ℂ
          ≤ ‖⟪M u, u⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖M u‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ (‖M‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (M.le_opNorm u) (norm_nonneg u)
        _ = ‖M‖ * ‖u‖ ^ 2 := by ring
    have hoff : ‖⟪x, ((α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t))) y⟫_ℂ‖ +
        ‖⟪y, ((α ^ 2 : ℝ) • ((T.modulus ^ (1 - t)) ∘L T.polarFactor.adjoint ∘L
          T.polarFactor ∘L (T.modulus ^ (1 - t)))) x⟫_ℂ‖ ≤ (1 / 2 : ℝ) * ‖M‖ := by
      have hsum_le := add_le_add (hMquad x) (hMquad y)
      have hMsum : ‖M‖ * ‖x‖ ^ 2 + ‖M‖ * ‖y‖ ^ 2 = ‖M‖ := by
        rw [← mul_add, hzsq, mul_one]
      linarith [hoff1, hoff2, hsum_le, hMsum]
    have htri :
        ‖⟪x, (c • aluthgeTransform T t) x⟫_ℂ +
          ⟪x, ((α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t))) y⟫_ℂ +
          ⟪y, ((α ^ 2 : ℝ) • ((T.modulus ^ (1 - t)) ∘L T.polarFactor.adjoint ∘L
            T.polarFactor ∘L (T.modulus ^ (1 - t)))) x⟫_ℂ +
          ⟪y, (c • aluthgeTransform T t).adjoint y⟫_ℂ‖ ≤
        ‖⟪x, (c • aluthgeTransform T t) x⟫_ℂ‖ +
          ‖⟪x, ((α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t))) y⟫_ℂ‖ +
          ‖⟪y, ((α ^ 2 : ℝ) • ((T.modulus ^ (1 - t)) ∘L T.polarFactor.adjoint ∘L
            T.polarFactor ∘L (T.modulus ^ (1 - t)))) x⟫_ℂ‖ +
          ‖⟪y, (c • aluthgeTransform T t).adjoint y⟫_ℂ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    have hdiag : ‖⟪x, (c • aluthgeTransform T t) x⟫_ℂ‖ +
        ‖⟪y, (c • aluthgeTransform T t).adjoint y⟫_ℂ‖ ≤
        (aluthgeTransform T t).numericalRadius := by
      have hwsum : (aluthgeTransform T t).numericalRadius * ‖x‖ ^ 2 +
          (aluthgeTransform T t).numericalRadius * ‖y‖ ^ 2 =
          (aluthgeTransform T t).numericalRadius := by
        rw [← mul_add, hzsq, mul_one]
      linarith [hdiag1, hdiag2, hwsum]
    linarith
  have hmain : 2 * ‖(_root_.realPart (c • T) : E →L[ℂ] E)‖ ≤
      (aluthgeTransform T t).numericalRadius + (1 / 2 : ℝ) * ‖M‖ := by
    calc 2 * ‖(_root_.realPart (c • T) : E →L[ℂ] E)‖
        = (spectralRadius ℂ (A * B)).toReal := hnorm_AB
      _ = (spectralRadius ℂ (B * A)).toReal := by rw [spectralRadius_mul_comm A B]
      _ ≤ (B * A).numericalRadius := ContinuousLinearMap.toReal_spectralRadius_le_numericalRadius _
      _ ≤ (aluthgeTransform T t).numericalRadius + (1 / 2 : ℝ) * ‖M‖ := hBA_w
  linarith

/-- Numerical radius version of the sharp repair of **Theorem 3.2**: for every bounded operator
$T \in \mathcal{B}(\mathcal{H})$ and $t \in [0, 1]$,
$w(T) \le \frac{1}{4}\||T|^{2t} + |T|^{2(1-t)}\| + \frac{1}{2}w(\tilde{T}_t)$. -/
theorem numericalRadius_le_quarter_norm_rpow_add_half_aluthge (T : E →L[ℂ] E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤
      (1 / 4 : ℝ) * ‖T.modulus ^ (2 * t) + T.modulus ^ (2 * (1 - t))‖ +
        (1 / 2 : ℝ) * (aluthgeTransform T t).numericalRadius := by
  simpa using numericalRadius_le_weighted_aluthge T ht zero_lt_one

/-- Sharp repair of **Theorem 3.2**: for every bounded operator $T \in \mathcal{B}(\mathcal{H})$
on a functional Hilbert space and $t \in [0, 1]$,
$\mathbf{ber}(T) \le \frac{1}{4}\||T|^{2t} + |T|^{2(1-t)}\| + \frac{1}{2}w(\tilde{T}_t)$. -/
theorem theorem3_2_repaired {Ω : Type*} [RKHS ℂ E Ω ℂ] (T : E →L[ℂ] E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    berezinNumber (Ω := Ω) T ≤
      (1 / 4 : ℝ) * ‖T.modulus ^ (2 * t) + T.modulus ^ (2 * (1 - t))‖ +
        (1 / 2 : ℝ) * (aluthgeTransform T t).numericalRadius :=
  (berezinNumber_le_numericalRadius T).trans
    (numericalRadius_le_quarter_norm_rpow_add_half_aluthge T ht)

/-- Numerical radius version of the sharp repair of **Remark 3.3** (Yamazaki's inequality):
for every bounded operator $T \in \mathcal{B}(\mathcal{H})$ and $t \in [0, 1]$,
$w(T) \le \frac{1}{2}\|T\| + \frac{1}{2}w(\tilde{T}_t)$. -/
theorem numericalRadius_le_half_norm_add_half_aluthge (T : E →L[ℂ] E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤
      (1 / 2 : ℝ) * ‖T‖ + (1 / 2 : ℝ) * (aluthgeTransform T t).numericalRadius := by
  by_cases hT : T = 0
  · subst hT
    simp [numericalRadius_nonneg]
  · have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    set α : ℝ := ‖T‖ ^ (t - 1 / 2 : ℝ)
    have hα : 0 < α := Real.rpow_pos_of_pos hTpos _
    have hstep := numericalRadius_le_weighted_aluthge T ht hα
    have hnorm1 : ‖(α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t))‖ ≤ ‖T‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α⁻¹)]
      have hr : ‖T.modulus ^ (2 * t)‖ ≤ ‖T‖ ^ (2 * t) := by
        simpa [norm_modulus] using norm_rpow_le T.modulus_nonneg (by linarith [ht.1])
      calc α⁻¹ ^ 2 * ‖T.modulus ^ (2 * t)‖
          ≤ α⁻¹ ^ 2 * ‖T‖ ^ (2 * t) := mul_le_mul_of_nonneg_left hr (sq_nonneg α⁻¹)
        _ = ‖T‖ := by
            have h1 : α⁻¹ ^ 2 = ‖T‖ ^ (1 - 2 * t) := by
              rw [show α⁻¹ = ‖T‖ ^ (-(t - 1 / 2 : ℝ)) by rw [Real.rpow_neg hTpos.le],
                ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
              congr 1; ring
            rw [h1, ← Real.rpow_add hTpos]
            have hsum : 1 - 2 * t + 2 * t = 1 := by ring
            rw [hsum, Real.rpow_one]
    have hnorm2 : ‖(α ^ 2 : ℝ) • (T.modulus ^ (2 * (1 - t)))‖ ≤ ‖T‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α)]
      have hr : ‖T.modulus ^ (2 * (1 - t))‖ ≤ ‖T‖ ^ (2 * (1 - t)) := by
        simpa [norm_modulus] using norm_rpow_le T.modulus_nonneg (by linarith [ht.2])
      calc α ^ 2 * ‖T.modulus ^ (2 * (1 - t))‖
          ≤ α ^ 2 * ‖T‖ ^ (2 * (1 - t)) := mul_le_mul_of_nonneg_left hr (sq_nonneg α)
        _ = ‖T‖ := by
            have h1 : α ^ 2 = ‖T‖ ^ (2 * t - 1) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
              congr 1; ring
            rw [h1, ← Real.rpow_add hTpos]
            have hsum : 2 * t - 1 + 2 * (1 - t) = 1 := by ring
            rw [hsum, Real.rpow_one]
    have hsum : ‖(α⁻¹ ^ 2 : ℝ) • (T.modulus ^ (2 * t)) +
        (α ^ 2 : ℝ) • (T.modulus ^ (2 * (1 - t)))‖ ≤ 2 * ‖T‖ :=
      (norm_add_le _ _).trans (by linarith)
    linarith

/-- Sharp repair of **Remark 3.3**: for every bounded operator $T \in \mathcal{B}(\mathcal{H})$
on a functional Hilbert space and $t \in [0, 1]$,
$\mathbf{ber}(T) \le \frac{1}{2}\|T\| + \frac{1}{2}w(\tilde{T}_t)$. -/
theorem remark3_3_repaired {Ω : Type*} [RKHS ℂ E Ω ℂ] (T : E →L[ℂ] E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    berezinNumber (Ω := Ω) T ≤
      (1 / 2 : ℝ) * ‖T‖ + (1 / 2 : ℝ) * (aluthgeTransform T t).numericalRadius :=
  (berezinNumber_le_numericalRadius T).trans
    (numericalRadius_le_half_norm_add_half_aluthge T ht)

end SharpRepair

end Theorem3_2AndRemark3_3

/-! ### 4. Corollaries 3.4 and 3.5 -/

section Corollaries3_4And3_5

variable {H₁ H₂ Ω₁ Ω₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Numerical radius version of **Corollary 3.4**: for
$T = \begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix}$ and $t \in [0, 1]$,
$w(T) \le \frac{1}{2}\max(\|X\|, \|Y\|) +
\frac{1}{4}(\||Y|^t |X^*|^{1-t}\| + \||X|^t |Y^*|^{1-t}\|)$. -/
theorem numericalRadius_blockOp_offDiag_le_aluthge
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)).numericalRadius ≤
      (1 / 2 : ℝ) * max ‖X‖ ‖Y‖ +
        (1 / 4 : ℝ) * (‖(Y.modulus ^ t) ∘L (X.adjoint.modulus ^ (1 - t))‖ +
          ‖(X.modulus ^ t) ∘L (Y.adjoint.modulus ^ (1 - t))‖) := by
  have h1 := numericalRadius_le_half_norm_add_half_aluthge
    (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)) ht
  rw [opNorm_blockOp_offDiag] at h1
  have h2 := numericalRadius_aluthgeTransform_blockOp_offDiag_le X Y ht
  linarith

/-- **Corollary 3.4**: For $T = \begin{bmatrix} 0 & X \\ Y & 0 \end{bmatrix} \in
\mathcal{B}(\mathcal{H}_1 \oplus \mathcal{H}_2)$ and $t \in [0, 1]$,
$\mathbf{ber}(T) \le \frac{1}{2}\max(\|X\|, \|Y\|) +
\frac{1}{4}(\||Y|^t |X^*|^{1-t}\| + \||X|^t |Y^*|^{1-t}\|)$. -/
theorem corollary3_4 [RKHS ℂ H₁ Ω₁ ℂ] [RKHS ℂ H₂ Ω₂ ℂ]
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (blockOp (0 : H₁ →L[ℂ] H₁) X Y (0 : H₂ →L[ℂ] H₂)) ≤
      (1 / 2 : ℝ) * max ‖X‖ ‖Y‖ +
        (1 / 4 : ℝ) * (‖(Y.modulus ^ t) ∘L (X.adjoint.modulus ^ (1 - t))‖ +
          ‖(X.modulus ^ t) ∘L (Y.adjoint.modulus ^ (1 - t))‖) :=
  (blockBerezinNumber_le_numericalRadius _).trans
    (numericalRadius_blockOp_offDiag_le_aluthge X Y ht)

/-- **Corollary 3.5**: For any bounded linear operators $X, Y : \mathcal{H}_2 \to \mathcal{H}_1$,
$\|X + Y\| \le \max(\|X\|, \|Y\|) +
\frac{1}{2}(\||X|^{1/2} |Y|^{1/2}\| + \||X^*|^{1/2} |Y^*|^{1/2}\|)$. -/
theorem corollary3_5 (X Y : H₂ →L[ℂ] H₁) :
    ‖X + Y‖ ≤ max ‖X‖ ‖Y‖ +
      (1 / 2 : ℝ) * (‖(X.modulus ^ (1 / 2 : ℝ)) ∘L (Y.modulus ^ (1 / 2 : ℝ))‖ +
        ‖(X.adjoint.modulus ^ (1 / 2 : ℝ)) ∘L (Y.adjoint.modulus ^ (1 / 2 : ℝ))‖) := by
  set T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp (0 : H₁ →L[ℂ] H₁) X Y.adjoint (0 : H₂ →L[ℂ] H₂)
  have hsum : T + T.adjoint =
      blockOp (0 : H₁ →L[ℂ] H₁) (X + Y) ((X + Y).adjoint) (0 : H₂ →L[ℂ] H₂) := by
    simp only [T, adjoint_blockOp, map_zero, adjoint_adjoint, ← blockOp_add, add_zero, map_add,
      add_comm Y.adjoint X.adjoint]
  have hnorm_sum : ‖T + T.adjoint‖ = ‖X + Y‖ := by
    rw [hsum, opNorm_blockOp_offDiag, LinearIsometryEquiv.norm_map, max_self]
  have hsa : IsSelfAdjoint (T + T.adjoint) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, adjoint_adjoint, add_comm]
  have hle_2w : ‖X + Y‖ ≤ 2 * T.numericalRadius := by
    calc ‖X + Y‖
        = ‖T + T.adjoint‖ := hnorm_sum.symm
      _ = (T + T.adjoint).numericalRadius := hsa.numericalRadius_eq_opNorm.symm
      _ ≤ T.numericalRadius + T.adjoint.numericalRadius := numericalRadius_add_le T T.adjoint
      _ = 2 * T.numericalRadius := by rw [numericalRadius_adjoint]; ring
  have hw := numericalRadius_blockOp_offDiag_le_aluthge X Y.adjoint
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hYnorm : ‖Y.adjoint‖ = ‖Y‖ := LinearIsometryEquiv.norm_map _ _
  have h1half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hcomm_adj :
      ‖(Y.adjoint.modulus ^ (1 / 2 : ℝ)) ∘L (X.adjoint.modulus ^ (1 / 2 : ℝ))‖ =
        ‖(X.adjoint.modulus ^ (1 / 2 : ℝ)) ∘L (Y.adjoint.modulus ^ (1 / 2 : ℝ))‖ := by
    have hA : (Y.adjoint.modulus ^ (1 / 2 : ℝ)).adjoint = Y.adjoint.modulus ^ (1 / 2 : ℝ) :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (CFC.rpow_nonneg (a := Y.adjoint.modulus)).isSelfAdjoint
    have hB : (X.adjoint.modulus ^ (1 / 2 : ℝ)).adjoint = X.adjoint.modulus ^ (1 / 2 : ℝ) :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (CFC.rpow_nonneg (a := X.adjoint.modulus)).isSelfAdjoint
    rw [← LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℂ)), adjoint_comp, hA, hB]
  rw [hYnorm, h1half, adjoint_adjoint, hcomm_adj] at hw
  change T.numericalRadius ≤ _ at hw
  linarith

end Corollaries3_4And3_5

/-! ### 5. Theorems 3.6 and 3.7 -/

section Theorems3_6And3_7

variable {H₁ H₂ Ω₁ Ω₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ Ω₁ ℂ]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ Ω₂ ℂ]

private theorem quad_bound_of_sq_add_sq_le_one {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (huv : u ^ 2 + v ^ 2 ≤ 1) :
    a * u ^ 2 + 2 * b * u * v ≤ (1 / 2 : ℝ) * (a + √(a ^ 2 + 4 * b ^ 2)) := by
  set D : ℝ := a ^ 2 + 4 * b ^ 2
  set lam : ℝ := (1 / 2 : ℝ) * (a + √D)
  have hD : 0 ≤ D := by positivity
  have hsqD : √D ^ 2 = D := Real.sq_sqrt hD
  have hlam_nonneg : 0 ≤ lam := by positivity
  rcases eq_or_lt_of_le hlam_nonneg with hlam0 | hlam_pos
  · have hlam_eq : (1 / 2 : ℝ) * (a + √D) = 0 := hlam0.symm
    have ha0 : a = 0 := by linarith [Real.sqrt_nonneg D]
    have hsqrt0 : √D = 0 := by linarith
    have hD0 : D = 0 := by rw [← hsqD, hsqrt0]; norm_num
    have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    simp [ha0, hb0, ← hlam0]
  · have hprod : lam * (lam - a) = b ^ 2 := by
      have : lam * (lam - a) = (1 / 4 : ℝ) * (√D ^ 2 - a ^ 2) := by ring
      rw [this, hsqD]
      ring
    have hquad : 0 ≤ lam * ((lam - a) * u ^ 2 - 2 * b * u * v + lam * v ^ 2) := by
      have hid : lam * ((lam - a) * u ^ 2 - 2 * b * u * v + lam * v ^ 2) =
          (b * u - lam * v) ^ 2 := by
        linear_combination u ^ 2 * hprod
      rw [hid]
      exact sq_nonneg _
    have hdiff : 0 ≤ (lam - a) * u ^ 2 - 2 * b * u * v + lam * v ^ 2 :=
      nonneg_of_mul_nonneg_right hquad hlam_pos
    have hle : a * u ^ 2 + 2 * b * u * v ≤ lam * (u ^ 2 + v ^ 2) := by linarith
    exact hle.trans (mul_le_of_le_one_right hlam_nonneg huv)

private theorem norm_inner_fst_prodNormalizedKernel_le
    (A : H₁ →L[ℂ] H₁) (p : Ω₁ × Ω₂) :
    ‖⟪(prodNormalizedKernel H₁ H₂ p).fst, A (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ‖ ≤
      berezinNumber (Ω := Ω₁) A * ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ^ 2 := by
  set c : ℝ := ‖(prodNormalizedKernel H₁ H₂ p).fst‖
  have hfst : (prodNormalizedKernel H₁ H₂ p).fst = (c : ℂ) • normalizedKernel H₁ p.1 := by
    rw [fst_prodNormalizedKernel_eq_smul_normalizedKernel, Complex.coe_smul]
  rw [hfst, map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
    Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), ← berezinSymbol_apply]
  have hle := norm_berezinSymbol_le_berezinNumber (Ω := Ω₁) A p.1
  calc c * (c * ‖berezinSymbol (Ω := Ω₁) A p.1‖)
      = ‖berezinSymbol (Ω := Ω₁) A p.1‖ * c ^ 2 := by ring
    _ ≤ berezinNumber (Ω := Ω₁) A * c ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg c)

private theorem norm_inner_snd_prodNormalizedKernel_le
    (D : H₂ →L[ℂ] H₂) (p : Ω₁ × Ω₂) :
    ‖⟪(prodNormalizedKernel H₁ H₂ p).snd, D (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ‖ ≤
      berezinNumber (Ω := Ω₂) D * ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ^ 2 := by
  set c : ℝ := ‖(prodNormalizedKernel H₁ H₂ p).snd‖
  have hsnd : (prodNormalizedKernel H₁ H₂ p).snd = (c : ℂ) • normalizedKernel H₂ p.2 := by
    rw [snd_prodNormalizedKernel_eq_smul_normalizedKernel, Complex.coe_smul]
  rw [hsnd, map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
    Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), ← berezinSymbol_apply]
  have hle := norm_berezinSymbol_le_berezinNumber (Ω := Ω₂) D p.2
  calc c * (c * ‖berezinSymbol (Ω := Ω₂) D p.2‖)
      = ‖berezinSymbol (Ω := Ω₂) D p.2‖ * c ^ 2 := by ring
    _ ≤ berezinNumber (Ω := Ω₂) D * c ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg c)

/-- Block Berezin number bound for an upper-left symmetric-off-diagonal operator matrix
$\begin{bmatrix} A & B \\ B^* & 0 \end{bmatrix}$:
$\mathbf{ber}\left(\begin{bmatrix} A & B \\ B^* & 0 \end{bmatrix}\right) \le
\frac{1}{2}\left(\mathbf{ber}(A) + \sqrt{\mathbf{ber}(A)^2 + 4\|B\|^2}\right)$. -/
theorem blockBerezinNumber_upper_left_le (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₁) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (blockOp A B B.adjoint (0 : H₂ →L[ℂ] H₂)) ≤
      (1 / 2 : ℝ) * (berezinNumber (Ω := Ω₁) A +
        √(berezinNumber (Ω := Ω₁) A ^ 2 + 4 * ‖B‖ ^ 2)) := by
  rw [blockBerezinNumber_le_iff
    (mul_nonneg (by norm_num) (add_nonneg (berezinNumber_nonneg A) (Real.sqrt_nonneg _)))]
  intro p
  rw [blockBerezinSymbol_blockOp]
  simp only [zero_apply, inner_zero_right, add_zero]
  set k₁ : H₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ : H₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have h1 : ‖⟪k₁, A k₁⟫_ℂ‖ ≤ berezinNumber (Ω := Ω₁) A * ‖k₁‖ ^ 2 :=
    norm_inner_fst_prodNormalizedKernel_le A p
  have h2 : ‖⟪k₁, B k₂⟫_ℂ‖ ≤ ‖B‖ * ‖k₁‖ * ‖k₂‖ := by
    calc ‖⟪k₁, B k₂⟫_ℂ‖
        ≤ ‖k₁‖ * ‖B k₂‖ := norm_inner_le_norm _ _
      _ ≤ ‖k₁‖ * (‖B‖ * ‖k₂‖) := mul_le_mul_of_nonneg_left (B.le_opNorm k₂) (norm_nonneg k₁)
      _ = ‖B‖ * ‖k₁‖ * ‖k₂‖ := by ring
  have h3 : ‖⟪k₂, B.adjoint k₁⟫_ℂ‖ ≤ ‖B‖ * ‖k₁‖ * ‖k₂‖ := by
    rw [adjoint_inner_right, norm_inner_symm]
    exact h2
  have htri : ‖⟪k₁, A k₁⟫_ℂ + ⟪k₁, B k₂⟫_ℂ + ⟪k₂, B.adjoint k₁⟫_ℂ‖ ≤
      berezinNumber (Ω := Ω₁) A * ‖k₁‖ ^ 2 + 2 * ‖B‖ * ‖k₁‖ * ‖k₂‖ := by
    calc ‖⟪k₁, A k₁⟫_ℂ + ⟪k₁, B k₂⟫_ℂ + ⟪k₂, B.adjoint k₁⟫_ℂ‖
        ≤ ‖⟪k₁, A k₁⟫_ℂ + ⟪k₁, B k₂⟫_ℂ‖ + ‖⟪k₂, B.adjoint k₁⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪k₁, A k₁⟫_ℂ‖ + ‖⟪k₁, B k₂⟫_ℂ‖ + ‖⟪k₂, B.adjoint k₁⟫_ℂ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ berezinNumber (Ω := Ω₁) A * ‖k₁‖ ^ 2 + 2 * ‖B‖ * ‖k₁‖ * ‖k₂‖ := by linarith
  exact htri.trans <| quad_bound_of_sq_add_sq_le_one (berezinNumber_nonneg A) (norm_nonneg B)
    (norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p)

/-- Block Berezin number bound for a lower-right symmetric-off-diagonal operator matrix
$\begin{bmatrix} 0 & B \\ B^* & D \end{bmatrix}$:
$\mathbf{ber}\left(\begin{bmatrix} 0 & B \\ B^* & D \end{bmatrix}\right) \le
\frac{1}{2}\left(\mathbf{ber}(D) + \sqrt{\mathbf{ber}(D)^2 + 4\|B\|^2}\right)$. -/
theorem blockBerezinNumber_lower_right_le (B : H₂ →L[ℂ] H₁) (D : H₂ →L[ℂ] H₂) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (blockOp (0 : H₁ →L[ℂ] H₁) B B.adjoint D) ≤
      (1 / 2 : ℝ) * (berezinNumber (Ω := Ω₂) D +
        √(berezinNumber (Ω := Ω₂) D ^ 2 + 4 * ‖B‖ ^ 2)) := by
  rw [blockBerezinNumber_le_iff
    (mul_nonneg (by norm_num) (add_nonneg (berezinNumber_nonneg D) (Real.sqrt_nonneg _)))]
  intro p
  rw [blockBerezinSymbol_blockOp]
  simp only [zero_apply, inner_zero_right, zero_add]
  set k₁ : H₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ : H₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have h1 : ‖⟪k₂, D k₂⟫_ℂ‖ ≤ berezinNumber (Ω := Ω₂) D * ‖k₂‖ ^ 2 :=
    norm_inner_snd_prodNormalizedKernel_le D p
  have h2 : ‖⟪k₁, B k₂⟫_ℂ‖ ≤ ‖B‖ * ‖k₂‖ * ‖k₁‖ := by
    calc ‖⟪k₁, B k₂⟫_ℂ‖
        ≤ ‖k₁‖ * ‖B k₂‖ := norm_inner_le_norm _ _
      _ ≤ ‖k₁‖ * (‖B‖ * ‖k₂‖) := mul_le_mul_of_nonneg_left (B.le_opNorm k₂) (norm_nonneg k₁)
      _ = ‖B‖ * ‖k₂‖ * ‖k₁‖ := by ring
  have h3 : ‖⟪k₂, B.adjoint k₁⟫_ℂ‖ ≤ ‖B‖ * ‖k₂‖ * ‖k₁‖ := by
    rw [adjoint_inner_right, norm_inner_symm]
    exact h2
  have htri : ‖⟪k₁, B k₂⟫_ℂ + ⟪k₂, B.adjoint k₁⟫_ℂ + ⟪k₂, D k₂⟫_ℂ‖ ≤
      berezinNumber (Ω := Ω₂) D * ‖k₂‖ ^ 2 + 2 * ‖B‖ * ‖k₂‖ * ‖k₁‖ := by
    calc ‖⟪k₁, B k₂⟫_ℂ + ⟪k₂, B.adjoint k₁⟫_ℂ + ⟪k₂, D k₂⟫_ℂ‖
        ≤ ‖⟪k₁, B k₂⟫_ℂ + ⟪k₂, B.adjoint k₁⟫_ℂ‖ + ‖⟪k₂, D k₂⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪k₁, B k₂⟫_ℂ‖ + ‖⟪k₂, B.adjoint k₁⟫_ℂ‖ + ‖⟪k₂, D k₂⟫_ℂ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ berezinNumber (Ω := Ω₂) D * ‖k₂‖ ^ 2 + 2 * ‖B‖ * ‖k₂‖ * ‖k₁‖ := by linarith
  have hsum : ‖k₂‖ ^ 2 + ‖k₁‖ ^ 2 ≤ 1 := by
    rw [add_comm]
    exact norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  exact htri.trans <| quad_bound_of_sq_add_sq_le_one (berezinNumber_nonneg D) (norm_nonneg B) hsum

private theorem blockBerezinNumber_diag_le_aux (S : H₁ →L[ℂ] H₁) (R : H₂ →L[ℂ] H₂) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (blockOp S (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) R) ≤
      max (berezinNumber (Ω := Ω₁) S) (berezinNumber (Ω := Ω₂) R) := by
  set M : ℝ := max (berezinNumber (Ω := Ω₁) S) (berezinNumber (Ω := Ω₂) R)
  have hM : 0 ≤ M := le_max_of_le_left (berezinNumber_nonneg S)
  rw [blockBerezinNumber_le_iff hM]
  intro p
  rw [blockBerezinSymbol_blockOp]
  simp only [zero_apply, inner_zero_right, add_zero]
  set k₁ : H₁ := (prodNormalizedKernel H₁ H₂ p).fst
  set k₂ : H₂ := (prodNormalizedKernel H₁ H₂ p).snd
  have h1 : ‖⟪k₁, S k₁⟫_ℂ‖ ≤ M * ‖k₁‖ ^ 2 :=
    (norm_inner_fst_prodNormalizedKernel_le S p).trans
      (mul_le_mul_of_nonneg_right
        (le_max_left (berezinNumber (Ω := Ω₁) S) (berezinNumber (Ω := Ω₂) R)) (sq_nonneg ‖k₁‖))
  have h2 : ‖⟪k₂, R k₂⟫_ℂ‖ ≤ M * ‖k₂‖ ^ 2 :=
    (norm_inner_snd_prodNormalizedKernel_le R p).trans
      (mul_le_mul_of_nonneg_right
        (le_max_right (berezinNumber (Ω := Ω₁) S) (berezinNumber (Ω := Ω₂) R)) (sq_nonneg ‖k₂‖))
  have hsq := norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  calc ‖⟪k₁, S k₁⟫_ℂ + ⟪k₂, R k₂⟫_ℂ‖
      ≤ ‖⟪k₁, S k₁⟫_ℂ‖ + ‖⟪k₂, R k₂⟫_ℂ‖ := norm_add_le _ _
    _ ≤ M * (‖k₁‖ ^ 2 + ‖k₂‖ ^ 2) := by linarith
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hsq hM
    _ = M := mul_one M

private theorem berezinNumber_realPart_le {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (A : H →L[ℂ] H) :
    berezinNumber (Ω := Ω) (realPart A) ≤ berezinNumber (Ω := Ω) A := by
  rw [realPart_def, berezinNumber_real_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := berezinNumber_add_le (Ω := Ω) A A.adjoint
  rw [berezinNumber_adjoint] at h
  linarith

private theorem blockBerezinNumber_le_of_forall_realPart
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (realPart (ζ • T)) ≤ c) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T ≤ c := by
  rw [blockBerezinNumber_le_iff hc]
  intro p
  set z : ℂ := blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p
  obtain ⟨ζ, hζ_norm, hζ_mul⟩ := RCLike.exists_norm_eq_mul_self z
  have hsym : blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (realPart (ζ • T)) p = (‖z‖ : ℂ) := by
    rw [blockBerezinSymbol_apply, inner_realPart_self, smul_apply, inner_smul_right,
      ← blockBerezinSymbol_apply, ← hζ_mul, RCLike.ofReal_re]
  have hle : ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (realPart (ζ • T)) p‖ ≤ c :=
    (norm_blockBerezinSymbol_le_blockBerezinNumber (realPart (ζ • T)) p).trans (h ζ hζ_norm)
  rw [hsym, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hle
  exact hle

private theorem two_smul_realPart_smul_blockOp (ζ : ℂ)
    (S : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (R : H₂ →L[ℂ] H₂) :
    (2 : ℝ) • realPart (ζ • blockOp S X Y R) =
      blockOp ((2 : ℝ) • realPart (ζ • S))
        (ζ • X + (star ζ) • Y.adjoint)
        (ζ • Y + (star ζ) • X.adjoint)
        ((2 : ℝ) • realPart (ζ • R)) := by
  simp only [realPart_def, smul_smul]
  norm_num only
  rw [one_smul, one_smul, one_smul, ← blockOp_smul, adjoint_blockOp, ← blockOp_add]
  simp only [map_smulₛₗ, starRingEnd_apply]

/-- **Theorem 3.6**: For $T = \begin{bmatrix} S & X \\ Y & R \end{bmatrix} \in
\mathcal{B}(\mathcal{H}_1 \oplus \mathcal{H}_2)$ and $\alpha \in [0, 1]$,
$\mathbf{ber}(T) \le \frac{1}{2}\mathbf{ber}(S) + \mathbf{ber}(R) +
\frac{1}{2}\sqrt{\alpha^2 \mathbf{ber}(S)^2 + \|X\|^2} +
\frac{1}{2}\sqrt{(1 - \alpha)^2 \mathbf{ber}(S)^2 + \|Y\|^2}$. -/
theorem theorem3_6 (S : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (R : H₂ →L[ℂ] H₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp S X Y R) ≤
      (1 / 2 : ℝ) * berezinNumber (Ω := Ω₁) S + berezinNumber (Ω := Ω₂) R +
        (1 / 2 : ℝ) * √(α ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖X‖ ^ 2) +
        (1 / 2 : ℝ) * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖Y‖ ^ 2) := by
  have hα0 : 0 ≤ α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hS0 : 0 ≤ berezinNumber (Ω := Ω₁) S := berezinNumber_nonneg S
  have hR0 : 0 ≤ berezinNumber (Ω := Ω₂) R := berezinNumber_nonneg R
  refine blockBerezinNumber_le_of_forall_realPart (blockOp S X Y R) (by positivity) fun ζ hζ ↦ ?_
  set M₁ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp ((2 * α : ℝ) • realPart (ζ • S)) (ζ • X) ((ζ • X).adjoint) 0
  set M₂ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp ((2 * (1 - α) : ℝ) • realPart (ζ • S)) ((star ζ) • Y.adjoint)
      (((star ζ) • Y.adjoint).adjoint) 0
  set M₃ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp 0 0 0 ((2 : ℝ) • realPart (ζ • R))
  have hdecomp : (2 : ℝ) • realPart (ζ • blockOp S X Y R) = M₁ + M₂ + M₃ := by
    rw [two_smul_realPart_smul_blockOp]
    simp only [M₁, M₂, M₃, ← blockOp_add, add_zero, zero_add, map_smulₛₗ, starRingEnd_apply,
      star_star, adjoint_adjoint]
    congr 1
    · rw [← add_smul]
      congr 1; ring
    · rw [add_comm]
  have hreS : berezinNumber (Ω := Ω₁) (realPart (ζ • S)) ≤ berezinNumber (Ω := Ω₁) S := by
    refine (berezinNumber_realPart_le (ζ • S)).trans ?_
    rw [berezinNumber_smul, hζ, one_mul]
  have hreR : berezinNumber (Ω := Ω₂) (realPart (ζ • R)) ≤ berezinNumber (Ω := Ω₂) R := by
    refine (berezinNumber_realPart_le (ζ • R)).trans ?_
    rw [berezinNumber_smul, hζ, one_mul]
  have hM1 : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₁ ≤
      α * berezinNumber (Ω := Ω₁) S +
        √(α ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖X‖ ^ 2) := by
    refine (blockBerezinNumber_upper_left_le _ _).trans ?_
    have hb1 : berezinNumber (Ω := Ω₁) ((2 * α : ℝ) • realPart (ζ • S)) ≤
        2 * α * berezinNumber (Ω := Ω₁) S := by
      rw [berezinNumber_real_smul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hreS (by linarith)
    have hXnorm : ‖ζ • X‖ = ‖X‖ := by rw [norm_smul, hζ, one_mul]
    rw [hXnorm]
    have hsq_le : berezinNumber (Ω := Ω₁) ((2 * α : ℝ) • realPart (ζ • S)) ^ 2 + 4 * ‖X‖ ^ 2 ≤
        4 * (α ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖X‖ ^ 2) := by
      have hsq : berezinNumber (Ω := Ω₁) ((2 * α : ℝ) • realPart (ζ • S)) ^ 2 ≤
          (2 * α * berezinNumber (Ω := Ω₁) S) ^ 2 :=
        (sq_le_sq₀ (berezinNumber_nonneg _) (by positivity)).mpr hb1
      nlinarith
    have hsqrt_le :
        √(berezinNumber (Ω := Ω₁) ((2 * α : ℝ) • realPart (ζ • S)) ^ 2 + 4 * ‖X‖ ^ 2) ≤
          2 * √(α ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖X‖ ^ 2) := by
      calc √(berezinNumber (Ω := Ω₁) ((2 * α : ℝ) • realPart (ζ • S)) ^ 2 + 4 * ‖X‖ ^ 2)
          ≤ √(4 * (α ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖X‖ ^ 2)) :=
            Real.sqrt_le_sqrt hsq_le
        _ = √4 * √(α ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖X‖ ^ 2) :=
            Real.sqrt_mul (by norm_num) _
        _ = 2 * √(α ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖X‖ ^ 2) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hM2 : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₂ ≤
      (1 - α) * berezinNumber (Ω := Ω₁) S +
        √((1 - α) ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖Y‖ ^ 2) := by
    refine (blockBerezinNumber_upper_left_le _ _).trans ?_
    have hb2 : berezinNumber (Ω := Ω₁) ((2 * (1 - α) : ℝ) • realPart (ζ • S)) ≤
        2 * (1 - α) * berezinNumber (Ω := Ω₁) S := by
      rw [berezinNumber_real_smul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hreS (by linarith)
    have hYnorm : ‖(star ζ) • Y.adjoint‖ = ‖Y‖ := by
      rw [norm_smul, norm_star, hζ, one_mul, LinearIsometryEquiv.norm_map]
    rw [hYnorm]
    have hsq_le :
        berezinNumber (Ω := Ω₁) ((2 * (1 - α) : ℝ) • realPart (ζ • S)) ^ 2 + 4 * ‖Y‖ ^ 2 ≤
        4 * ((1 - α) ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖Y‖ ^ 2) := by
      have hsq : berezinNumber (Ω := Ω₁) ((2 * (1 - α) : ℝ) • realPart (ζ • S)) ^ 2 ≤
          (2 * (1 - α) * berezinNumber (Ω := Ω₁) S) ^ 2 :=
        (sq_le_sq₀ (berezinNumber_nonneg _) (by positivity)).mpr hb2
      nlinarith
    have hsqrt_le :
        √(berezinNumber (Ω := Ω₁) ((2 * (1 - α) : ℝ) • realPart (ζ • S)) ^ 2 + 4 * ‖Y‖ ^ 2) ≤
          2 * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖Y‖ ^ 2) := by
      calc √(berezinNumber (Ω := Ω₁) ((2 * (1 - α) : ℝ) • realPart (ζ • S)) ^ 2 + 4 * ‖Y‖ ^ 2)
          ≤ √(4 * ((1 - α) ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖Y‖ ^ 2)) :=
            Real.sqrt_le_sqrt hsq_le
        _ = √4 * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖Y‖ ^ 2) :=
            Real.sqrt_mul (by norm_num) _
        _ = 2 * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₁) S ^ 2 + ‖Y‖ ^ 2) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hM3 : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₃ ≤ 2 * berezinNumber (Ω := Ω₂) R := by
    refine (blockBerezinNumber_diag_le_aux _ _).trans ?_
    rw [berezinNumber_zero, berezinNumber_real_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      max_eq_right (mul_nonneg (by norm_num) (berezinNumber_nonneg _))]
    linarith
  have h2ber : 2 * blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (realPart (ζ • blockOp S X Y R)) ≤
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₁ +
        blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₂ +
        blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₃ := by
    calc 2 * blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (realPart (ζ • blockOp S X Y R))
        = blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) ((2 : ℝ) • realPart (ζ • blockOp S X Y R)) := by
          rw [blockBerezinNumber_real_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (M₁ + M₂ + M₃) := by rw [hdecomp]
      _ ≤ blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (M₁ + M₂) +
            blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₃ := blockBerezinNumber_add_le _ _
      _ ≤ blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₁ +
            blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₂ +
            blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) M₃ :=
          add_le_add (blockBerezinNumber_add_le M₁ M₂) le_rfl
  linarith

/-- **Theorem 3.7**: For $T = \begin{bmatrix} S & X \\ Y & R \end{bmatrix} \in
\mathcal{B}(\mathcal{H}_1 \oplus \mathcal{H}_2)$ and $\alpha \in [0, 1]$,
$\mathbf{ber}(T) \le \frac{1}{2}\mathbf{ber}(R) + \mathbf{ber}(S) +
\frac{1}{2}\sqrt{\alpha^2 \mathbf{ber}(R)^2 + \|Y\|^2} +
\frac{1}{2}\sqrt{(1 - \alpha)^2 \mathbf{ber}(R)^2 + \|X\|^2}$. -/
theorem theorem3_7 (S : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (R : H₂ →L[ℂ] H₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp S X Y R) ≤
      (1 / 2 : ℝ) * berezinNumber (Ω := Ω₂) R + berezinNumber (Ω := Ω₁) S +
        (1 / 2 : ℝ) * √(α ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖Y‖ ^ 2) +
        (1 / 2 : ℝ) * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖X‖ ^ 2) := by
  have hα0 : 0 ≤ α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hS0 : 0 ≤ berezinNumber (Ω := Ω₁) S := berezinNumber_nonneg S
  have hR0 : 0 ≤ berezinNumber (Ω := Ω₂) R := berezinNumber_nonneg R
  refine blockBerezinNumber_le_of_forall_realPart (blockOp S X Y R) (by positivity) fun ζ hζ ↦ ?_
  set N₁ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp 0 ((star ζ) • Y.adjoint) (((star ζ) • Y.adjoint).adjoint)
      ((2 * α : ℝ) • realPart (ζ • R))
  set N₂ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp 0 (ζ • X) ((ζ • X).adjoint) ((2 * (1 - α) : ℝ) • realPart (ζ • R))
  set N₃ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp ((2 : ℝ) • realPart (ζ • S)) 0 0 0
  have hdecomp : (2 : ℝ) • realPart (ζ • blockOp S X Y R) = N₁ + N₂ + N₃ := by
    rw [two_smul_realPart_smul_blockOp]
    simp only [N₁, N₂, N₃, ← blockOp_add, add_zero, zero_add, map_smulₛₗ, starRingEnd_apply,
      star_star, adjoint_adjoint]
    congr 1
    · rw [add_comm]
    · rw [← add_smul]
      congr 1; ring
  have hreS : berezinNumber (Ω := Ω₁) (realPart (ζ • S)) ≤ berezinNumber (Ω := Ω₁) S := by
    refine (berezinNumber_realPart_le (ζ • S)).trans ?_
    rw [berezinNumber_smul, hζ, one_mul]
  have hreR : berezinNumber (Ω := Ω₂) (realPart (ζ • R)) ≤ berezinNumber (Ω := Ω₂) R := by
    refine (berezinNumber_realPart_le (ζ • R)).trans ?_
    rw [berezinNumber_smul, hζ, one_mul]
  have hN1 : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₁ ≤
      α * berezinNumber (Ω := Ω₂) R +
        √(α ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖Y‖ ^ 2) := by
    refine (blockBerezinNumber_lower_right_le _ _).trans ?_
    have hb1 : berezinNumber (Ω := Ω₂) ((2 * α : ℝ) • realPart (ζ • R)) ≤
        2 * α * berezinNumber (Ω := Ω₂) R := by
      rw [berezinNumber_real_smul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hreR (by linarith)
    have hYnorm : ‖(star ζ) • Y.adjoint‖ = ‖Y‖ := by
      rw [norm_smul, norm_star, hζ, one_mul, LinearIsometryEquiv.norm_map]
    rw [hYnorm]
    have hsq_le : berezinNumber (Ω := Ω₂) ((2 * α : ℝ) • realPart (ζ • R)) ^ 2 + 4 * ‖Y‖ ^ 2 ≤
        4 * (α ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖Y‖ ^ 2) := by
      have hsq : berezinNumber (Ω := Ω₂) ((2 * α : ℝ) • realPart (ζ • R)) ^ 2 ≤
          (2 * α * berezinNumber (Ω := Ω₂) R) ^ 2 :=
        (sq_le_sq₀ (berezinNumber_nonneg _) (by positivity)).mpr hb1
      nlinarith
    have hsqrt_le :
        √(berezinNumber (Ω := Ω₂) ((2 * α : ℝ) • realPart (ζ • R)) ^ 2 + 4 * ‖Y‖ ^ 2) ≤
          2 * √(α ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖Y‖ ^ 2) := by
      calc √(berezinNumber (Ω := Ω₂) ((2 * α : ℝ) • realPart (ζ • R)) ^ 2 + 4 * ‖Y‖ ^ 2)
          ≤ √(4 * (α ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖Y‖ ^ 2)) :=
            Real.sqrt_le_sqrt hsq_le
        _ = √4 * √(α ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖Y‖ ^ 2) :=
            Real.sqrt_mul (by norm_num) _
        _ = 2 * √(α ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖Y‖ ^ 2) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hN2 : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₂ ≤
      (1 - α) * berezinNumber (Ω := Ω₂) R +
        √((1 - α) ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖X‖ ^ 2) := by
    refine (blockBerezinNumber_lower_right_le _ _).trans ?_
    have hb2 : berezinNumber (Ω := Ω₂) ((2 * (1 - α) : ℝ) • realPart (ζ • R)) ≤
        2 * (1 - α) * berezinNumber (Ω := Ω₂) R := by
      rw [berezinNumber_real_smul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hreR (by linarith)
    have hXnorm : ‖ζ • X‖ = ‖X‖ := by rw [norm_smul, hζ, one_mul]
    rw [hXnorm]
    have hsq_le :
        berezinNumber (Ω := Ω₂) ((2 * (1 - α) : ℝ) • realPart (ζ • R)) ^ 2 + 4 * ‖X‖ ^ 2 ≤
        4 * ((1 - α) ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖X‖ ^ 2) := by
      have hsq : berezinNumber (Ω := Ω₂) ((2 * (1 - α) : ℝ) • realPart (ζ • R)) ^ 2 ≤
          (2 * (1 - α) * berezinNumber (Ω := Ω₂) R) ^ 2 :=
        (sq_le_sq₀ (berezinNumber_nonneg _) (by positivity)).mpr hb2
      nlinarith
    have hsqrt_le :
        √(berezinNumber (Ω := Ω₂) ((2 * (1 - α) : ℝ) • realPart (ζ • R)) ^ 2 + 4 * ‖X‖ ^ 2) ≤
          2 * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖X‖ ^ 2) := by
      calc √(berezinNumber (Ω := Ω₂) ((2 * (1 - α) : ℝ) • realPart (ζ • R)) ^ 2 + 4 * ‖X‖ ^ 2)
          ≤ √(4 * ((1 - α) ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖X‖ ^ 2)) :=
            Real.sqrt_le_sqrt hsq_le
        _ = √4 * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖X‖ ^ 2) :=
            Real.sqrt_mul (by norm_num) _
        _ = 2 * √((1 - α) ^ 2 * berezinNumber (Ω := Ω₂) R ^ 2 + ‖X‖ ^ 2) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hN3 : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₃ ≤ 2 * berezinNumber (Ω := Ω₁) S := by
    refine (blockBerezinNumber_diag_le_aux _ _).trans ?_
    rw [berezinNumber_zero, berezinNumber_real_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      max_eq_left (mul_nonneg (by norm_num) (berezinNumber_nonneg _))]
    linarith
  have h2ber : 2 * blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (realPart (ζ • blockOp S X Y R)) ≤
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₁ +
        blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₂ +
        blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₃ := by
    calc 2 * blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (realPart (ζ • blockOp S X Y R))
        = blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) ((2 : ℝ) • realPart (ζ • blockOp S X Y R)) := by
          rw [blockBerezinNumber_real_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (N₁ + N₂ + N₃) := by rw [hdecomp]
      _ ≤ blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (N₁ + N₂) +
            blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₃ := blockBerezinNumber_add_le _ _
      _ ≤ blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₁ +
            blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₂ +
            blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) N₃ :=
          add_le_add (blockBerezinNumber_add_le N₁ N₂) le_rfl
  linarith

end Theorems3_6And3_7

end Papers.arxiv_2301_06603
