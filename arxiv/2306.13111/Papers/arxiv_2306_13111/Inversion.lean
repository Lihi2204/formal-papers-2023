module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis,
   "Relationships between the Phase Retrieval Problem and Permutation Invariant Embeddings",
   arXiv:2306.13111 (v1), https://arxiv.org/abs/2306.13111. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13111.Defs
public import Papers.arxiv_2306_13111.TwoRowCoupling
public import Papers.arxiv_2306_13111.EquivalenceAndSpark
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

/-!
# Orbit Inversion, Canonical Dual Frame Synthesis, and Reduced-Dimension Encoder

Phase left inverses $\omega_A$, analysis left inverses $T_A^\dagger$, explicit canonical dual
frame synthesis (`canonicalDualAnalysisLeftInverse`) coinciding with the Moore–Penrose
pseudoinverse `(analysisOp A).moorePenroseInverse`, counterexample to the literal displayed formula
in Equation (6), repaired exact orbit left inverse `betaLeftInv`, and the reduced-dimension
encoder $\tilde{\beta}_A : \mathbb{R}^{2 \times d} \to \mathbb{R}^{d + D}$ with its exact orbit
inverse `tildeBetaLeftInv`, formalizing `main.tex`
(`arXiv:2306.13111v1`, §2 Remark 8 Equations (5)–(6) lines 356–395 and Remark 9
Equations (7)–(8) lines 397–417) under standard Lean axioms.

## Main declarations

- Phase and analysis left inverses:
  `IsPhaseLeftInverse`, `isPhaseLeftInverse_def`, `isPhaseLeftInverse_iff`,
  `IsPhaseLeftInverse.eq_or_eq_neg`, `exists_isPhaseLeftInverse_of_isPhaseRetrievableFrame`,
  `isPhaseRetrievableFrame_of_isPhaseLeftInverse`, `IsAnalysisLeftInverse`,
  `isAnalysisLeftInverse_def`, `isAnalysisLeftInverse_iff`,
  `IsAnalysisLeftInverse.apply_analysisOp`,
  `exists_isAnalysisLeftInverse_of_isSpanningFrame`, `isSpanningFrame_of_isAnalysisLeftInverse`.
- Canonical dual frame synthesis and Moore–Penrose pseudoinverse:
  `canonicalDualAnalysisLeftInverse`, `canonicalDualAnalysisLeftInverse_def`,
  `canonicalDualAnalysisLeftInverse_apply_eq_sum`,
  `canonicalDualAnalysisLeftInverse_eq_moorePenrose`,
  `isAnalysisLeftInverse_canonicalDualAnalysisLeftInverse`,
  `isAnalysisLeftInverse_canonicalDual_of_isPhaseRetrievableFrame`.
- Literal Equation (6) counterexample and repaired orbit inverse:
  `paperLiteralBetaInv`, `paperLiteralBetaInv_def`, `paperLiteralBetaInv_stdFullSparkFrame2x3_eq`,
  `permQuotientMk_paperLiteralBetaInv_stdFullSparkFrame2x3_ne`,
  `exists_counterexample_paperLiteralBetaInv`, `betaLeftInv`, `betaLeftInv_def`,
  `permQuotientMk_betaLeftInv_betaRaw`, `permQuotientMk_betaLeftInv_betaMap`,
  `permQuotientMk_betaLeftInv_canonicalDual_betaRaw`,
  `permQuotientMk_betaLeftInv_moorePenrose_betaRaw`.
- Remark 9 reduced-dimension encoder $\tilde{\beta}_A$:
  `tildeBetaRaw`, `tildeBetaRaw_def`, `tildeBetaRaw_apply_castAdd`, `tildeBetaRaw_apply_natAdd`,
  `tildeBetaRaw_swapMatrix_mul`, `tildeBetaRaw_permMatrix_smul`, `tildeBetaMap`, `tildeBetaMap_def`,
  `tildeBetaMap_mk`, `tildeBetaLeftInv`, `tildeBetaLeftInv_def`,
  `permQuotientMk_tildeBetaLeftInv_tildeBetaRaw`, `permQuotientMk_tildeBetaLeftInv_tildeBetaMap`,
  `injective_tildeBetaMap_iff_isPhaseRetrievableFrame`,
  `injective_tildeBetaMap_iff_isUniversalKey_two`,
  `finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one`,
  `finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one_int`,
  `finrank_codomain_tildeBetaRaw_lt_finrank_codomain_betaRaw`,
  `finrank_codomain_tildeBetaRaw_lt_two_mul_finrank`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13111

/-! ### Phase left inverse $\omega_A$ and analysis left inverse $T_A^\dagger$ -/

/-- A map $\omega : \mathbb{R}^D \to \mathbb{R}^d$ is a phase left inverse for $A$ if
$\omega(\alpha_A(x))$ belongs to the $O(1)$-orbit $[x]$ for every $x \in \mathbb{R}^d$. -/
def IsPhaseLeftInverse {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), phaseQuotientMk (ω (alphaRaw A x)) = phaseQuotientMk x

theorem isPhaseLeftInverse_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)) :
    IsPhaseLeftInverse A ω =
      (∀ x : EuclideanSpace ℝ (Fin d),
        phaseQuotientMk (ω (alphaRaw A x)) = phaseQuotientMk x) := rfl

@[simp, grind =]
theorem isPhaseLeftInverse_iff {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)} :
    IsPhaseLeftInverse A ω ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        phaseQuotientMk (ω (alphaRaw A x)) = phaseQuotientMk x := Iff.rfl

/-- Sign-ambiguity form of `IsPhaseLeftInverse`: for every $x \in \mathbb{R}^d$,
$\omega(\alpha_A(x)) = x$ or $\omega(\alpha_A(x)) = -x$. -/
theorem IsPhaseLeftInverse.eq_or_eq_neg {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    (hω : IsPhaseLeftInverse A ω) (x : EuclideanSpace ℝ (Fin d)) :
    ω (alphaRaw A x) = x ∨ ω (alphaRaw A x) = -x :=
  phaseQuotientMk_eq_iff.mp (hω x)

/-- Every phase retrievable frame admits a phase left inverse $\omega : \mathbb{R}^D \to
\mathbb{R}^d$. -/
theorem exists_isPhaseLeftInverse_of_isPhaseRetrievableFrame {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsPhaseRetrievableFrame A) :
    ∃ ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d), IsPhaseLeftInverse A ω := by
  let _ : Nonempty (PhaseQuotient d) := ⟨phaseQuotientMk 0⟩
  let g : EuclideanSpace ℝ (Fin D) → PhaseQuotient d := Function.invFun (alphaMap A)
  have hg : Function.LeftInverse g (alphaMap A) :=
    Function.leftInverse_invFun (isPhaseRetrievableFrame_iff.mp hA)
  refine ⟨fun y ↦ Function.surjInv phaseQuotientMk_surjective (g y), fun x ↦ ?_⟩
  dsimp only
  rw [← alphaMap_mk A x, hg (phaseQuotientMk x),
    Function.surjInv_eq phaseQuotientMk_surjective (phaseQuotientMk x)]

/-- Existence of a phase left inverse implies that $A$ forms a phase retrievable frame. -/
theorem isPhaseRetrievableFrame_of_isPhaseLeftInverse {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)} (hω : IsPhaseLeftInverse A ω) :
    IsPhaseRetrievableFrame A :=
  isPhaseRetrievableFrame_iff_forall.mpr fun x y hxy ↦
    phaseQuotientMk_eq_iff.mp ((hω x).symm.trans (by rw [hxy, hω y]))

/-- A linear map $L : \mathbb{R}^D \to \mathbb{R}^d$ is a left inverse of the analysis operator
$T_A$ if $L \circ T_A = \mathrm{id}_{\mathbb{R}^d}$. -/
def IsAnalysisLeftInverse {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  L.comp (analysisOp A) = LinearMap.id

theorem isAnalysisLeftInverse_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsAnalysisLeftInverse A L = (L.comp (analysisOp A) = LinearMap.id) := rfl

@[simp, grind =]
theorem isAnalysisLeftInverse_iff {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} :
    IsAnalysisLeftInverse A L ↔ L.comp (analysisOp A) = LinearMap.id := Iff.rfl

/-- Pointwise evaluation of an analysis left inverse on `analysisOp A x`. -/
theorem IsAnalysisLeftInverse.apply_analysisOp {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : IsAnalysisLeftInverse A L) (x : EuclideanSpace ℝ (Fin d)) :
    L (analysisOp A x) = x := by simpa using DFunLike.congr_fun hL x

/-- Every spanning frame admits a linear left inverse $L : \mathbb{R}^D \to \mathbb{R}^d$ of its
analysis operator $T_A$. -/
theorem exists_isAnalysisLeftInverse_of_isSpanningFrame {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    (hA : IsSpanningFrame A) :
    ∃ L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d), IsAnalysisLeftInverse A L :=
  LinearMap.exists_leftInverse_of_injective (analysisOp A)
    (LinearMap.ker_eq_bot.mpr (isSpanningFrame_iff_injective_analysisOp.mp hA))

/-- Existence of an analysis left inverse implies that $A$ forms a spanning frame. -/
theorem isSpanningFrame_of_isAnalysisLeftInverse {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : IsAnalysisLeftInverse A L) : IsSpanningFrame A :=
  isSpanningFrame_iff_injective_analysisOp.mpr fun x y hxy ↦ by
    rw [← hL.apply_analysisOp x, hxy, hL.apply_analysisOp y]

/-! ### Canonical dual frame synthesis and Moore–Penrose pseudoinverse -/

/-- Canonical dual frame synthesis operator
$y \mapsto \sum_{k=1}^D y_k \widetilde{a}_k = S_A^{-1} T_A^* y$ associated with the columns of $A$,
where $\widetilde{a}_k = S_A^{-1} a_k$ is `FiniteFrame.canonicalDual ℝ (Matrix.frameCol A) k`. -/
def canonicalDualAnalysisLeftInverse {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  TauCeti.synthesisMap ℝ (FiniteFrame.canonicalDual ℝ (Matrix.frameCol A))

theorem canonicalDualAnalysisLeftInverse_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    canonicalDualAnalysisLeftInverse A =
      TauCeti.synthesisMap ℝ (FiniteFrame.canonicalDual ℝ (Matrix.frameCol A)) := rfl

@[simp, grind =]
theorem canonicalDualAnalysisLeftInverse_apply_eq_sum {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) :
    canonicalDualAnalysisLeftInverse A y =
      ∑ k : Fin D, y k • FiniteFrame.canonicalDual ℝ (Matrix.frameCol A) k := by
  rw [canonicalDualAnalysisLeftInverse_def, TauCeti.synthesisMap_apply]

/-- When $A$ is a spanning frame, the canonical dual frame synthesis operator is an explicit linear
left inverse of $T_A$ (`main.tex`, line 383). -/
theorem isAnalysisLeftInverse_canonicalDualAnalysisLeftInverse {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsSpanningFrame A) :
    IsAnalysisLeftInverse A (canonicalDualAnalysisLeftInverse A) := by
  rw [isAnalysisLeftInverse_iff]
  ext x i
  rw [LinearMap.comp_apply, LinearMap.id_apply, canonicalDualAnalysisLeftInverse_apply_eq_sum]
  have hsum :
      ∑ k : Fin D, analysisOp A x k • FiniteFrame.canonicalDual ℝ (Matrix.frameCol A) k =
        ∑ k : Fin D, ⟪Matrix.frameCol A k, x⟫_ℝ •
          FiniteFrame.canonicalDual ℝ (Matrix.frameCol A) k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [analysisOp_apply, real_inner_comm]
  rw [hsum, hA.isFrame.sum_inner_smul_canonicalDual x]

/-- Every phase retrievable frame admits `canonicalDualAnalysisLeftInverse A` as an explicit linear
left inverse of its analysis operator $T_A$. -/
theorem isAnalysisLeftInverse_canonicalDual_of_isPhaseRetrievableFrame {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsPhaseRetrievableFrame A) :
    IsAnalysisLeftInverse A (canonicalDualAnalysisLeftInverse A) :=
  isAnalysisLeftInverse_canonicalDualAnalysisLeftInverse hA.isSpanningFrame

/-- For every matrix $A$ (without requiring `IsSpanningFrame A`), the canonical dual frame
synthesis operator $S_A^{-1} T_A^*$ coincides with the Moore–Penrose pseudoinverse $T_A^+$
(`(analysisOp A).moorePenroseInverse`). -/
theorem canonicalDualAnalysisLeftInverse_eq_moorePenrose {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) :
    canonicalDualAnalysisLeftInverse A = (analysisOp A).moorePenroseInverse := by
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) := analysisOp A
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    FiniteFrame.frameOp ℝ (Matrix.frameCol A)
  have hST : S.toLinearMap = LinearMap.adjoint T ∘ₗ T := by
    rw [FiniteFrame.toLinearMap_frameOp, TauCeti.frameOperator_eq_adjoint_comp_self]
    dsimp only [T]
    rw [analysisOp_eq_tauCeti_analysisMap]
  have hS_basis (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      S (T.rightSingularBasis i) = (T.singularValues i ^ 2) • T.rightSingularBasis i := by
    change S.toLinearMap (T.rightSingularBasis i) = _
    rw [hST]
    exact T.adjoint_comp_self_rightSingularBasis i
  have hS_invSqrt2 (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      (S.invSqrt ∘L S.invSqrt) (T.rightSingularBasis i) =
        (T.singularValues i ^ 2)⁻¹ • T.rightSingularBasis i := by
    have h1 : S.invSqrt (T.rightSingularBasis i) =
        (Real.sqrt (T.singularValues i ^ 2))⁻¹ • T.rightSingularBasis i :=
      ContinuousLinearMap.invSqrt_apply_of_apply_eq_smul
        (FiniteFrame.isSelfAdjoint_frameOp (Matrix.frameCol A)) (hS_basis i)
    rw [ContinuousLinearMap.comp_apply, h1, map_smul, h1, smul_smul, ← sq, inv_pow,
      Real.sq_sqrt (sq_nonneg _)]
  ext y j
  suffices hvec : canonicalDualAnalysisLeftInverse A y = T.moorePenroseInverse y from
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hvec
  refine T.rightSingularBasis.repr.injective ?_
  ext i
  rw [T.rightSingularBasis.repr_apply_apply, T.rightSingularBasis.repr_apply_apply]
  have hL : canonicalDualAnalysisLeftInverse A y = (S.invSqrt ∘L S.invSqrt) (T.adjoint y) := by
    rw [canonicalDualAnalysisLeftInverse_apply_eq_sum]
    have hsum : ∑ k : Fin D, y k • FiniteFrame.canonicalDual ℝ (Matrix.frameCol A) k =
        (S.invSqrt ∘L S.invSqrt) (∑ k : Fin D, y k • Matrix.frameCol A k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, FiniteFrame.canonicalDual_apply]
    rw [hsum, ← TauCeti.synthesisMap_apply, ← TauCeti.adjoint_analysisMap]
    dsimp only [T]
    rw [analysisOp_eq_tauCeti_analysisMap]
  rw [hL, LinearMap.moorePenroseInverse_apply]
  have hLHS : ⟪T.rightSingularBasis i, (S.invSqrt ∘L S.invSqrt) (T.adjoint y)⟫_ℝ =
      (T.singularValues i ^ 2)⁻¹ * ⟪T (T.rightSingularBasis i), y⟫_ℝ := by
    calc ⟪T.rightSingularBasis i, (S.invSqrt ∘L S.invSqrt) (T.adjoint y)⟫_ℝ
        = ⟪(S.invSqrt ∘L S.invSqrt).adjoint (T.rightSingularBasis i), T.adjoint y⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(S.invSqrt ∘L S.invSqrt) (T.rightSingularBasis i), T.adjoint y⟫_ℝ := by
            rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
      _ = ⟪(T.singularValues i ^ 2)⁻¹ • T.rightSingularBasis i, T.adjoint y⟫_ℝ := by
            rw [hS_invSqrt2]
      _ = (T.singularValues i ^ 2)⁻¹ * ⟪T.rightSingularBasis i, T.adjoint y⟫_ℝ := by
            rw [inner_smul_left, RCLike.conj_to_real]
      _ = (T.singularValues i ^ 2)⁻¹ * ⟪T (T.rightSingularBasis i), y⟫_ℝ := by
            rw [LinearMap.adjoint_inner_right]
  have hRHS : ⟪T.rightSingularBasis i,
      ∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        ((T.singularValues j ^ 2 : ℝ) : ℝ)⁻¹ •
          ⟪T (T.rightSingularBasis j), y⟫_ℝ • T.rightSingularBasis j⟫_ℝ =
      (T.singularValues i ^ 2)⁻¹ * ⟪T (T.rightSingularBasis i), y⟫_ℝ := by
    rw [inner_sum]
    simp only [inner_smul_right]
    have horth := orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal i
    rw [Finset.sum_eq_single i]
    · rw [horth i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    · intro j _ hji
      rw [horth j, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm), mul_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  exact hLHS.trans hRHS.symm

/-! ### Literal Equation (6) counterexample and repaired orbit inverse -/

/-- Literal transcription of the displayed formula $\frac{1}{2} \begin{bmatrix}
T_A^\dagger(y_2) + \omega_A(y_1) \\ T_A^\dagger(y_2) - \omega_A(y_1) \end{bmatrix}$ using the raw
rows $y_1, y_2$ of $Y \in \mathbb{R}^{2 \times D}$ directly rather than $y_1 - y_2$ and
$y_1 + y_2$. -/
def paperLiteralBetaInv {d D : ℕ} (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin 2) (Fin D) ℝ) : Matrix (Fin 2) (Fin d) ℝ :=
  (1 / 2 : ℝ) • twoRowMatrix (L (rowVec Y 1) + ω (rowVec Y 0)) (L (rowVec Y 1) - ω (rowVec Y 0))

theorem paperLiteralBetaInv_def {d D : ℕ} (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin 2) (Fin D) ℝ) :
    paperLiteralBetaInv ω L Y = (1 / 2 : ℝ) • twoRowMatrix
      (L (rowVec Y 1) + ω (rowVec Y 0)) (L (rowVec Y 1) - ω (rowVec Y 0)) := rfl

private lemma rowVec_betaRaw_stdFullSparkFrame2x3_e0 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := twoRowMatrix e₀ e₀
    rowVec (betaRaw stdFullSparkFrame2x3 X) 0 = alphaRaw stdFullSparkFrame2x3 e₀ ∧
      rowVec (betaRaw stdFullSparkFrame2x3 X) 1 = analysisOp stdFullSparkFrame2x3 e₀ := by
  intro e₀ X
  have hnonneg (k : Fin 3) : 0 ≤ ⟪e₀, Matrix.frameCol stdFullSparkFrame2x3 k⟫_ℝ := by
    rw [stdFullSparkFrame2x3_def]
    fin_cases k <;> simp [e₀, PiLp.inner_apply]
  refine ⟨?_, ?_⟩ <;> ext k
  · rw [rowVec_apply, betaRaw_twoRowMatrix_zero_apply, max_self, alphaRaw_apply,
      abs_of_nonneg (hnonneg k)]
  · rw [rowVec_apply, betaRaw_twoRowMatrix_one_apply, min_self, analysisOp_apply]

/-- On `stdFullSparkFrame2x3` at $X = \begin{bmatrix} e_0^T \\ e_0^T \end{bmatrix}$, for every
phase left inverse $\omega$ and every linear analysis left inverse $L$, `paperLiteralBetaInv`
evaluates to either $\begin{bmatrix} e_0^T \\ 0 \end{bmatrix}$ or
$\begin{bmatrix} 0 \\ e_0^T \end{bmatrix}$. -/
theorem paperLiteralBetaInv_stdFullSparkFrame2x3_eq
    {ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hω : IsPhaseLeftInverse stdFullSparkFrame2x3 ω)
    (hL : IsAnalysisLeftInverse stdFullSparkFrame2x3 L) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    paperLiteralBetaInv ω L (betaRaw stdFullSparkFrame2x3 (twoRowMatrix e₀ e₀)) =
        twoRowMatrix e₀ 0 ∨
      paperLiteralBetaInv ω L (betaRaw stdFullSparkFrame2x3 (twoRowMatrix e₀ e₀)) =
        twoRowMatrix 0 e₀ := by
  intro e₀
  obtain ⟨hy0, hy1⟩ := rowVec_betaRaw_stdFullSparkFrame2x3_e0
  rw [paperLiteralBetaInv_def, hy0, hy1, hL.apply_analysisOp]
  rcases hω.eq_or_eq_neg e₀ with hpos | hneg
  · rw [hpos]; exact Or.inl (by ext i j; (fin_cases i <;> fin_cases j <;> simp [e₀]); norm_num)
  · rw [hneg]; exact Or.inr (by ext i j; (fin_cases i <;> fin_cases j <;> simp [e₀]); norm_num)

/-- Counterexample to the literal displayed inversion formula: on the full-spark phase-retrievable
$2 \times 3$ frame `stdFullSparkFrame2x3` at $X = \begin{bmatrix} e_0^T \\ e_0^T \end{bmatrix}$,
`paperLiteralBetaInv` fails to recover the $S_2$-orbit of $X$ for **every** phase left inverse
$\omega$ and **every** linear analysis left inverse $L$. -/
theorem permQuotientMk_paperLiteralBetaInv_stdFullSparkFrame2x3_ne
    {ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hω : IsPhaseLeftInverse stdFullSparkFrame2x3 ω)
    (hL : IsAnalysisLeftInverse stdFullSparkFrame2x3 L) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := twoRowMatrix e₀ e₀
    permQuotientMk (paperLiteralBetaInv ω L (betaRaw stdFullSparkFrame2x3 X)) ≠
      permQuotientMk X := by
  intro e₀ X heq
  rw [permQuotientMk_two_eq_iff, swapMatrix_mul_twoRowMatrix, or_self] at heq
  rcases paperLiteralBetaInv_stdFullSparkFrame2x3_eq hω hL with h1 | h2
  · rw [h1, twoRowMatrix_inj] at heq
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq.2
  · rw [h2, twoRowMatrix_inj] at heq
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq.1

/-- Joint inhabitation and counterexample witness: `stdFullSparkFrame2x3` satisfies all standing
hypotheses (`IsFullSparkFrame`, `IsPhaseRetrievableFrame`, `IsUniversalKey 2`), admits both a
phase left inverse $\omega$ and the explicit canonical dual synthesis operator
`canonicalDualAnalysisLeftInverse stdFullSparkFrame2x3` as an analysis left inverse, and yet
`paperLiteralBetaInv` fails to invert $\beta_A$ on
$X = \begin{bmatrix} e_0^T \\ e_0^T \end{bmatrix}$ for all valid $\omega$ and $L$. -/
theorem exists_counterexample_paperLiteralBetaInv :
    IsFullSparkFrame stdFullSparkFrame2x3 ∧
      IsPhaseRetrievableFrame stdFullSparkFrame2x3 ∧
      IsUniversalKey 2 stdFullSparkFrame2x3 ∧
      (∃ ω, IsPhaseLeftInverse stdFullSparkFrame2x3 ω) ∧
      IsAnalysisLeftInverse stdFullSparkFrame2x3
        (canonicalDualAnalysisLeftInverse stdFullSparkFrame2x3) ∧
      ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
        ∀ (ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
          (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          IsPhaseLeftInverse stdFullSparkFrame2x3 ω →
          IsAnalysisLeftInverse stdFullSparkFrame2x3 L →
          permQuotientMk (paperLiteralBetaInv ω L (betaRaw stdFullSparkFrame2x3 X)) ≠
            permQuotientMk X :=
  ⟨isFullSparkFrame_stdFullSparkFrame2x3, isPhaseRetrievableFrame_stdFullSparkFrame2x3,
    isUniversalKey_two_stdFullSparkFrame2x3,
    exists_isPhaseLeftInverse_of_isPhaseRetrievableFrame
      isPhaseRetrievableFrame_stdFullSparkFrame2x3,
    isAnalysisLeftInverse_canonicalDual_of_isPhaseRetrievableFrame
      isPhaseRetrievableFrame_stdFullSparkFrame2x3,
    twoRowMatrix (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
    fun _ _ hω hL ↦ permQuotientMk_paperLiteralBetaInv_stdFullSparkFrame2x3_ne hω hL⟩

/-- Repaired orbit left inverse for $\beta_A$: given $Y = \begin{bmatrix} y_1^T \\ y_2^T
\end{bmatrix} \in \mathbb{R}^{2 \times D}$, applies $L$ to $y_1 + y_2$ and $\omega$ to $y_1 - y_2$:
$$\beta_A^{-1}(Y) = \frac{1}{2} \begin{bmatrix}
L(y_1 + y_2) + \omega(y_1 - y_2) \\ L(y_1 + y_2) - \omega(y_1 - y_2) \end{bmatrix}.$$ -/
def betaLeftInv {d D : ℕ} (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin 2) (Fin D) ℝ) : Matrix (Fin 2) (Fin d) ℝ :=
  (1 / 2 : ℝ) • twoRowMatrix
    (L (rowVec Y 0 + rowVec Y 1) + ω (rowVec Y 0 - rowVec Y 1))
    (L (rowVec Y 0 + rowVec Y 1) - ω (rowVec Y 0 - rowVec Y 1))

theorem betaLeftInv_def {d D : ℕ} (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin 2) (Fin D) ℝ) :
    betaLeftInv ω L Y = (1 / 2 : ℝ) • twoRowMatrix
      (L (rowVec Y 0 + rowVec Y 1) + ω (rowVec Y 0 - rowVec Y 1))
      (L (rowVec Y 0 + rowVec Y 1) - ω (rowVec Y 0 - rowVec Y 1)) := rfl

private lemma rowVec_betaRaw_add_and_sub {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin d) ℝ) :
    rowVec (betaRaw A X) 0 + rowVec (betaRaw A X) 1 = analysisOp A (rowVec X 0 + rowVec X 1) ∧
      rowVec (betaRaw A X) 0 - rowVec (betaRaw A X) 1 = alphaRaw A (rowVec X 0 - rowVec X 1) := by
  have hX : betaRaw A X = betaRaw A (twoRowMatrix (rowVec X 0) (rowVec X 1)) := by
    rw [twoRowMatrix_rowVec]
  refine ⟨PiLp.ext fun k ↦ ?_, PiLp.ext fun k ↦ ?_⟩
  · simp only [PiLp.add_apply, rowVec_apply, hX, betaRaw_twoRowMatrix_zero_apply,
      betaRaw_twoRowMatrix_one_apply, analysisOp_apply, inner_add_left]
    exact (add_eq_max_add_min _ _).symm
  · simp only [PiLp.sub_apply, rowVec_apply, hX, betaRaw_twoRowMatrix_zero_apply,
      betaRaw_twoRowMatrix_one_apply, alphaRaw_apply, inner_sub_left]
    exact (abs_sub_eq_max_sub_min _ _).symm

/-- Exact orbit inversion for $\beta_A$: for any phase left inverse $\omega$ of $\alpha_A$ and any
linear left inverse $L$ of $T_A$, `betaLeftInv ω L (betaRaw A X)` recovers $X$ up to left
multiplication by a $2 \times 2$ permutation matrix. -/
theorem permQuotientMk_betaLeftInv_betaRaw {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hω : IsPhaseLeftInverse A ω) (hL : IsAnalysisLeftInverse A L)
    (X : Matrix (Fin 2) (Fin d) ℝ) :
    permQuotientMk (betaLeftInv ω L (betaRaw A X)) = permQuotientMk X := by
  obtain ⟨hadd, hsub⟩ := rowVec_betaRaw_add_and_sub A X
  rw [betaLeftInv_def, hadd, hsub, hL.apply_analysisOp, permQuotientMk_two_eq_iff]
  rcases hω.eq_or_eq_neg (rowVec X 0 - rowVec X 1) with hpos | hneg
  · rw [hpos]; exact Or.inl (by ext i j; fin_cases i <;> simp <;> ring)
  · rw [hneg]
    refine Or.inr ?_
    conv_rhs => rw [← twoRowMatrix_rowVec X, swapMatrix_mul_twoRowMatrix]
    ext i j; fin_cases i <;> simp <;> ring

/-- Quotient-level left-inverse property of `permQuotientMk ∘ betaLeftInv ω L` with respect to
`betaMap A`. -/
theorem permQuotientMk_betaLeftInv_betaMap {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hω : IsPhaseLeftInverse A ω) (hL : IsAnalysisLeftInverse A L) (q : PermQuotient 2 d) :
    permQuotientMk (betaLeftInv ω L (betaMap A q)) = q := by
  obtain ⟨X, rfl⟩ := permQuotientMk_surjective q
  rw [betaMap_mk]; exact permQuotientMk_betaLeftInv_betaRaw hω hL X

/-- Specialization of `permQuotientMk_betaLeftInv_betaRaw` using the explicit canonical dual frame
synthesis operator `canonicalDualAnalysisLeftInverse A` as the analysis left inverse. -/
theorem permQuotientMk_betaLeftInv_canonicalDual_betaRaw {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    (hω : IsPhaseLeftInverse A ω) (X : Matrix (Fin 2) (Fin d) ℝ) :
    permQuotientMk (betaLeftInv ω (canonicalDualAnalysisLeftInverse A) (betaRaw A X)) =
      permQuotientMk X :=
  permQuotientMk_betaLeftInv_betaRaw hω
    (isAnalysisLeftInverse_canonicalDual_of_isPhaseRetrievableFrame
      (isPhaseRetrievableFrame_of_isPhaseLeftInverse hω)) X

/-- Specialization of `permQuotientMk_betaLeftInv_betaRaw` using the Moore–Penrose pseudoinverse
`(analysisOp A).moorePenroseInverse` as the analysis left inverse. -/
theorem permQuotientMk_betaLeftInv_moorePenrose_betaRaw {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    (hω : IsPhaseLeftInverse A ω) (X : Matrix (Fin 2) (Fin d) ℝ) :
    permQuotientMk (betaLeftInv ω (analysisOp A).moorePenroseInverse (betaRaw A X)) =
      permQuotientMk X := by
  rw [← canonicalDualAnalysisLeftInverse_eq_moorePenrose A]
  exact permQuotientMk_betaLeftInv_canonicalDual_betaRaw hω X

/-! ### Modified reduced-dimension encoder $\tilde{\beta}_A$ and exact orbit inverse -/

/-- The modified reduced-dimension encoder $\tilde{\beta}_A : \mathbb{R}^{2 \times d} \to
\mathbb{R}^{d + D}$ concatenating the row average $\frac{1}{2}(x_1 + x_2) \in \mathbb{R}^d$ and the
phaseless difference measurement $\alpha_A(x_1 - x_2) \in \mathbb{R}^D$. -/
def tildeBetaRaw {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin d) ℝ) : EuclideanSpace ℝ (Fin (d + D)) :=
  WithLp.toLp 2 (Fin.addCases
    (fun i ↦ ((1 / 2 : ℝ) • (rowVec X 0 + rowVec X 1)) i)
    (fun k ↦ alphaRaw A (rowVec X 0 - rowVec X 1) k))

theorem tildeBetaRaw_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin d) ℝ) :
    tildeBetaRaw A X = WithLp.toLp 2 (Fin.addCases
      (fun i ↦ ((1 / 2 : ℝ) • (rowVec X 0 + rowVec X 1)) i)
      (fun k ↦ alphaRaw A (rowVec X 0 - rowVec X 1) k)) := rfl

/-- First $d$ coordinates of `tildeBetaRaw A X`: the row average $\frac{1}{2}(X_{0, i} +
X_{1, i})$. -/
@[simp, grind =]
theorem tildeBetaRaw_apply_castAdd {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin d) ℝ) (i : Fin d) :
    tildeBetaRaw A X (Fin.castAdd D i) = (1 / 2 : ℝ) * (X 0 i + X 1 i) := by
  rw [tildeBetaRaw_def, PiLp.toLp_apply, Fin.addCases_left]; simp; ring

/-- Last $D$ coordinates of `tildeBetaRaw A X`: the phaseless measurement
$|\langle x_1 - x_2, a_k \rangle|$. -/
@[simp, grind =]
theorem tildeBetaRaw_apply_natAdd {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin d) ℝ) (k : Fin D) :
    tildeBetaRaw A X (Fin.natAdd d k) = |⟪rowVec X 0 - rowVec X 1, Matrix.frameCol A k⟫_ℝ| := by
  rw [tildeBetaRaw_def, PiLp.toLp_apply, Fin.addCases_right, alphaRaw_apply]

/-- `tildeBetaRaw A` is invariant under swapping the two rows of `X`. -/
@[simp]
theorem tildeBetaRaw_swapMatrix_mul {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin d) ℝ) :
    tildeBetaRaw A (swapMatrix * X) = tildeBetaRaw A X := by
  conv_lhs => rw [← twoRowMatrix_rowVec X, swapMatrix_mul_twoRowMatrix]
  have hneg : rowVec X 1 - rowVec X 0 = -(rowVec X 0 - rowVec X 1) := (neg_sub _ _).symm
  ext m
  refine Fin.addCases (fun i ↦ by simp [add_comm]) (fun k ↦ ?_) m
  rw [tildeBetaRaw_apply_natAdd, tildeBetaRaw_apply_natAdd, rowVec_twoRowMatrix_zero,
    rowVec_twoRowMatrix_one, hneg, inner_neg_left, abs_neg]

/-- `tildeBetaRaw A` is invariant under the left action of `permMatrixSubgroup 2`. -/
@[simp]
theorem tildeBetaRaw_permMatrix_smul {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (P : permMatrixSubgroup 2) (X : Matrix (Fin 2) (Fin d) ℝ) :
    tildeBetaRaw A (P • X) = tildeBetaRaw A X := by
  rcases permQuotientMk_two_eq_iff.mp (permQuotientMk_smul P X) with h | h
  · rw [h]
  · rw [h, tildeBetaRaw_swapMatrix_mul]

/-- Quotient reduced-dimension encoder $\tilde{\beta}_A : \widehat{\mathbb{R}^{2 \times d}} \to
\mathbb{R}^{d + D}$ descended from `tildeBetaRaw A`. -/
def tildeBetaMap {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    PermQuotient 2 d → EuclideanSpace ℝ (Fin (d + D)) :=
  TauCeti.MulAction.orbitRelQuotientLift (tildeBetaRaw A) (tildeBetaRaw_permMatrix_smul A) ∘
    PermQuotient.toOrbitQuotient

theorem tildeBetaMap_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    tildeBetaMap A =
      TauCeti.MulAction.orbitRelQuotientLift (tildeBetaRaw A) (tildeBetaRaw_permMatrix_smul A) ∘
        PermQuotient.toOrbitQuotient := rfl

@[simp, grind =]
theorem tildeBetaMap_mk {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X : Matrix (Fin 2) (Fin d) ℝ) :
    tildeBetaMap A (permQuotientMk X) = tildeBetaRaw A X := by
  have hmk : PermQuotient.toOrbitQuotient (permQuotientMk X) =
      (Quotient.mk'' X :
        MulAction.orbitRel.Quotient (permMatrixSubgroup 2) (Matrix (Fin 2) (Fin d) ℝ)) := by
    rw [← permQuotientHomeomorph_apply, ← permQuotientHomeomorph_symm_mk 2 d X,
      Homeomorph.apply_symm_apply]
  rw [tildeBetaMap_def, Function.comp_apply, hmk]
  exact TauCeti.MulAction.orbitRelQuotientLift_mk X

/-- Orbit left inverse for the reduced-dimension encoder $\tilde{\beta}_A$: splits
$Y \in \mathbb{R}^{d + D}$ into $y_1 = Y(1 : d) \in \mathbb{R}^d$ and
$y_2 = Y(d + 1 : d + D) \in \mathbb{R}^D$, and returns
$\begin{bmatrix} y_1 + \frac{1}{2}\omega(y_2) \\ y_1 - \frac{1}{2}\omega(y_2) \end{bmatrix}$. -/
def tildeBetaLeftInv {d D : ℕ} (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (Y : EuclideanSpace ℝ (Fin (d + D))) : Matrix (Fin 2) (Fin d) ℝ :=
  let y₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ Y (Fin.castAdd D i))
  let y₂ : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun k : Fin D ↦ Y (Fin.natAdd d k))
  twoRowMatrix (y₁ + (1 / 2 : ℝ) • ω y₂) (y₁ - (1 / 2 : ℝ) • ω y₂)

theorem tildeBetaLeftInv_def {d D : ℕ} (ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (Y : EuclideanSpace ℝ (Fin (d + D))) :
    tildeBetaLeftInv ω Y =
      let y₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ Y (Fin.castAdd D i))
      let y₂ : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun k : Fin D ↦ Y (Fin.natAdd d k))
      twoRowMatrix (y₁ + (1 / 2 : ℝ) • ω y₂) (y₁ - (1 / 2 : ℝ) • ω y₂) := rfl

/-- Exact orbit inversion for $\tilde{\beta}_A$: for any phase left inverse $\omega$ of $\alpha_A$,
`tildeBetaLeftInv ω (tildeBetaRaw A X)` recovers $X$ up to a $2 \times 2$ row permutation. -/
theorem permQuotientMk_tildeBetaLeftInv_tildeBetaRaw {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    (hω : IsPhaseLeftInverse A ω) (X : Matrix (Fin 2) (Fin d) ℝ) :
    permQuotientMk (tildeBetaLeftInv ω (tildeBetaRaw A X)) = permQuotientMk X := by
  have hy₁ : (WithLp.toLp 2 (fun i : Fin d ↦ tildeBetaRaw A X (Fin.castAdd D i)) :
      EuclideanSpace ℝ (Fin d)) = (1 / 2 : ℝ) • (rowVec X 0 + rowVec X 1) := by ext i; simp; ring
  have hy₂ : (WithLp.toLp 2 (fun k : Fin D ↦ tildeBetaRaw A X (Fin.natAdd d k)) :
      EuclideanSpace ℝ (Fin D)) = alphaRaw A (rowVec X 0 - rowVec X 1) := by ext k; simp
  rw [tildeBetaLeftInv_def]; dsimp only
  rw [hy₁, hy₂, permQuotientMk_two_eq_iff]
  rcases hω.eq_or_eq_neg (rowVec X 0 - rowVec X 1) with hpos | hneg
  · rw [hpos]; exact Or.inl (by ext i j; fin_cases i <;> simp <;> ring)
  · rw [hneg]
    refine Or.inr ?_
    conv_rhs => rw [← twoRowMatrix_rowVec X, swapMatrix_mul_twoRowMatrix]
    ext i j; fin_cases i <;> simp <;> ring

/-- Quotient-level left-inverse property of `permQuotientMk ∘ tildeBetaLeftInv ω` with respect to
`tildeBetaMap A`. -/
theorem permQuotientMk_tildeBetaLeftInv_tildeBetaMap {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {ω : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    (hω : IsPhaseLeftInverse A ω) (q : PermQuotient 2 d) :
    permQuotientMk (tildeBetaLeftInv ω (tildeBetaMap A q)) = q := by
  obtain ⟨X, rfl⟩ := permQuotientMk_surjective q
  rw [tildeBetaMap_mk]; exact permQuotientMk_tildeBetaLeftInv_tildeBetaRaw hω X

/-- The descended reduced-dimension encoder $\tilde{\beta}_A : \widehat{\mathbb{R}^{2 \times d}}
\to \mathbb{R}^{d + D}$ is injective if and only if $A$ forms a phase retrievable frame. -/
theorem injective_tildeBetaMap_iff_isPhaseRetrievableFrame {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) :
    Function.Injective (tildeBetaMap A) ↔ IsPhaseRetrievableFrame A := by
  refine ⟨fun hinj ↦ isPhaseRetrievableFrame_iff_forall.mpr fun x y hxy ↦ ?_, fun hPR ↦ ?_⟩
  · have htilde : tildeBetaRaw A (twoRowMatrix x (-x)) =
        tildeBetaRaw A (twoRowMatrix y (-y)) := by
      have htwo (z : EuclideanSpace ℝ (Fin d)) : z - (-z) = (2 : ℝ) • z := by
        rw [sub_neg_eq_add, two_smul]
      ext m
      refine Fin.addCases (fun i ↦ by simp) (fun k ↦ ?_) m
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v k) hxy
      simp only [alphaRaw_apply] at hk
      rw [tildeBetaRaw_apply_natAdd, tildeBetaRaw_apply_natAdd, rowVec_twoRowMatrix_zero,
        rowVec_twoRowMatrix_one, rowVec_twoRowMatrix_zero, rowVec_twoRowMatrix_one, htwo x,
        htwo y, inner_smul_left, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_mul, hk]
    have hq : permQuotientMk (twoRowMatrix x (-x)) = permQuotientMk (twoRowMatrix y (-y)) :=
      hinj (by rw [tildeBetaMap_mk, tildeBetaMap_mk, htilde])
    rcases permQuotientMk_two_eq_iff.mp hq with heq | hswap
    · exact Or.inl (twoRowMatrix_inj.mp heq).1
    · rw [swapMatrix_mul_twoRowMatrix] at hswap
      exact Or.inr (twoRowMatrix_inj.mp hswap).1
  · obtain ⟨ω, hω⟩ := exists_isPhaseLeftInverse_of_isPhaseRetrievableFrame hPR
    exact Function.LeftInverse.injective
      (g := fun y ↦ permQuotientMk (tildeBetaLeftInv ω y))
      (permQuotientMk_tildeBetaLeftInv_tildeBetaMap hω)

/-- The descended reduced-dimension encoder $\tilde{\beta}_A$ is injective if and only if $A$ is a
universal key for $\mathbb{R}^{2 \times d}$. -/
theorem injective_tildeBetaMap_iff_isUniversalKey_two {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) :
    Function.Injective (tildeBetaMap A) ↔ IsUniversalKey 2 A := by
  rw [injective_tildeBetaMap_iff_isPhaseRetrievableFrame,
    isPhaseRetrievableFrame_iff_isUniversalKey_two]

/-- At the minimal measurement count $D = 2d - 1$ ($1 \le d$), the target space $\mathbb{R}^{d + D}$
of $\tilde{\beta}_A$ has dimension $3d - 1$. -/
theorem finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one {d D : ℕ}
    (hd : 1 ≤ d) (hD : D = 2 * d - 1) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + D))) = 3 * d - 1 := by
  rw [finrank_euclideanSpace_fin]; omega

/-- Integer-arithmetic form of `finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one`: when
$(D : \mathbb{Z}) = 2d - 1$, $\dim(\mathbb{R}^{d + D}) = 3d - 1$. -/
theorem finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one_int {d D : ℕ}
    (hD : (D : ℤ) = 2 * d - 1) :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + D))) : ℤ) = 3 * (d : ℤ) - 1 := by
  have hd : 1 ≤ d := by omega
  have hD' : D = 2 * d - 1 := by omega
  have heq := finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one hd hD'
  omega

/-- For $2 \le d$ and $D = 2d - 1$, the target dimension $3d - 1$ of $\tilde{\beta}_A$ is strictly
smaller than the target dimension $4d - 2$ of $\beta_A$. -/
theorem finrank_codomain_tildeBetaRaw_lt_finrank_codomain_betaRaw {d D : ℕ}
    (hd : 2 ≤ d) (hD : D = 2 * d - 1) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + D))) <
      Module.finrank ℝ (Matrix (Fin 2) (Fin D) ℝ) := by
  rw [finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one (by omega) hD, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  omega

/-- For $1 \le d$ and $D = 2d - 1$, the target dimension $3d - 1$ of $\tilde{\beta}_A$ is strictly
smaller than twice the intrinsic dimension $2 \dim(\mathbb{R}^{2 \times d}) = 4d$. -/
theorem finrank_codomain_tildeBetaRaw_lt_two_mul_finrank {d D : ℕ}
    (hd : 1 ≤ d) (hD : D = 2 * d - 1) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + D))) <
      2 * Module.finrank ℝ (Matrix (Fin 2) (Fin d) ℝ) := by
  rw [finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one hd hD, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  omega

end Papers.arxiv_2306_13111
