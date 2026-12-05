module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev Naram, Tanmay Kumar Sinha, Pawan
   Kumar, "Structured Low-Rank Tensor Learning", arXiv:2305.07967 (v1),
   https://arxiv.org/abs/2305.07967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07967.Defs
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Dual Framework: Variational Nuclear-Norm Characterization and Partial Dual Minimax Theorem

This module formalizes Section 4 (Dual Framework) and Appendix B (Proof of Dual Formulation) of
Jayadev Naram, Tanmay Kumar Sinha, and Pawan Kumar, *Structured Low-Rank Tensor Learning*
(`arXiv:2305.07967v1`):

1. **Lemma 1**: The variational representation of the squared
   nuclear norm of a matrix $X \in \mathbb{R}^{d \times T}$ over the unit-trace positive
   semidefinite spectrahedron $P^d = \{S \in \mathbb{R}^{d \times d} : S \succeq 0,
   \mathrm{tr}(S) = 1\}$,
   $$\|X\|_*^2 = \min_{\Theta \in P^d,\, \mathrm{range}(X) \subseteq \mathrm{range}(\Theta)}
     \langle \Theta^\dagger X, X \rangle_F,$$
   with closed-form minimizer $\bar{\Theta}(X) = \sqrt{X X^T} / \mathrm{tr}(\sqrt{X X^T})$, and
   the resulting `sInf` equivalence between the primal problem (1) (`primalObjective`) and the
   rewritten primal problem (3) (`rewrittenPrimalObjective`, ).
2. **Theorem 2 and Appendix B**: The primal
   Lagrangian (equation (16), ), the stationary conditions for
   $\mathcal{W}^{(k)}$ and $U_k$ (equations (17)–(19), ,
   , ), the term-by-term Lagrangian evaluations
   (equations (20)–(22), , , ), the
   exact completion-of-squares identity for the Lagrangian, weak duality, KKT necessity from dual
   optimality over $\mathcal{C}(\Omega) \times \mathbb{R}_{\ge 0}^m$, strong duality, and full
   minimax-to-primal optimality of the primal-dual reconstruction (5).

## Main declarations

* `Papers.arxiv_2305_07967.nuclearNorm_eq_trace_cfc_sqrt`:
  $\|X\|_* = \mathrm{tr}(\sqrt{X X^T})$.
* `Papers.arxiv_2305_07967.sq_nuclearNorm_le_matInner_hermitianPseudoInverse`:
  $\|X\|_*^2 \le \langle \Theta^\dagger X, X \rangle_F$ for $\Theta \in P^d$ with
  $\mathrm{range}(X) \subseteq \mathrm{range}(\Theta)$.
* `Papers.arxiv_2305_07967.nuclearNormMinimizer`,
  `Papers.arxiv_2305_07967.isUnitTracePSD_nuclearNormMinimizer`,
  `Papers.arxiv_2305_07967.range_le_range_nuclearNormMinimizer`,
  `Papers.arxiv_2305_07967.matInner_hermitianPseudoInverse_nuclearNormMinimizer`:
  the closed-form minimizer $\bar{\Theta}(X) = \sqrt{X X^T} / \mathrm{tr}(\sqrt{X X^T})$ and its
  attainability properties.
* `Papers.arxiv_2305_07967.sq_nuclearNorm_eq_sInf`: Lemma 1.
* `Papers.arxiv_2305_07967.primalObjective_le_rewrittenPrimalObjective`,
  `Papers.arxiv_2305_07967.rewrittenPrimalObjective_nuclearNormMinimizer`,
  `Papers.arxiv_2305_07967.primalObjective_eq_sInf_rewrittenPrimalObjective`: equivalence
  between equations (1) and (3).
* `Papers.arxiv_2305_07967.primalLagrangian`, `Papers.arxiv_2305_07967.stationaryDualZ`,
  `Papers.arxiv_2305_07967.stationaryLambda`, `Papers.arxiv_2305_07967.stationaryAuxU`,
  `Papers.arxiv_2305_07967.modeFold_stationaryLambda`,
  `Papers.arxiv_2305_07967.dualProof_term1`, `Papers.arxiv_2305_07967.dualProof_term2`,
  `Papers.arxiv_2305_07967.dualProof_term3`,
  `Papers.arxiv_2305_07967.primalLagrangian_at_stationary_eq_partialDualObjective`,
  `Papers.arxiv_2305_07967.primalLagrangian_eq_partialDualObjective_add_squares`: Appendix B
  derivation (, equations (15)–(22)).
* `Papers.arxiv_2305_07967.partialDualObjective_le_rewrittenPrimalObjective`,
  `Papers.arxiv_2305_07967.kkt_of_isDualMax`,
  `Papers.arxiv_2305_07967.isPrimalOptimal_of_isDualMax`,
  `Papers.arxiv_2305_07967.minimax_primal_dual_equivalence`: Theorem 2.

## Source correspondence

* `main_arxiv.tex`, Section 4 (,
  , , ,
  , lines 200–243) and Appendix B (,
  , , , ,
  , , , lines 585–653).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07967

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### 1. Lemma 1 and Primal-to-Rewritten-Primal Equivalence -/

section NuclearNormVariational

variable {d T : Type*} [Fintype d] [Fintype T]

omit [Fintype d] in
private lemma posSemidef_mul_transpose_self (X : Matrix d T ℝ) :
    (X * Xᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose X

private lemma cfc_sqrt_mul_cfc_sqrt_hermitianPseudoInverse [DecidableEq d]
    {Θ : Matrix d d ℝ} (hΘ : Θ.PosSemidef) :
    CFC.sqrt Θ * CFC.sqrt Θ.hermitianPseudoInverse = Θ.hermitianRangeProj := by
  have hΘ_inv : Θ.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse hΘ
  rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hΘ, Matrix.cfc_sqrt_eq_cfc_real_sqrt hΘ_inv,
    Matrix.hermitianPseudoInverse_def,
    ← cfc_comp Real.sqrt (fun x : ℝ ↦ x⁻¹) Θ
      (hg := (Θ.finite_real_spectrum.image (fun x : ℝ ↦ x⁻¹)).continuousOn Real.sqrt)
      (hf := Θ.finite_real_spectrum.continuousOn (fun x : ℝ ↦ x⁻¹)),
    ← cfc_mul Real.sqrt (Real.sqrt ∘ fun x : ℝ ↦ x⁻¹) Θ
      (hf := Θ.finite_real_spectrum.continuousOn Real.sqrt)
      (hg := Θ.finite_real_spectrum.continuousOn (Real.sqrt ∘ fun x : ℝ ↦ x⁻¹)),
    Matrix.hermitianRangeProj_eq_cfc_indicator hΘ.isHermitian]
  refine cfc_congr fun x hx ↦ ?_
  have hx_nonneg : 0 ≤ x := spectrum_nonneg_of_nonneg hΘ.nonneg hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  · simp only [Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff, hx0,
      not_false_eq_true, Set.indicator_of_mem, Pi.one_apply, ← Real.sqrt_mul hx_nonneg,
      mul_inv_cancel₀ hx0, Real.sqrt_one]

private lemma hermitianPseudoInverse_smul [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) (c : ℝ) :
    (c • A).hermitianPseudoInverse = c⁻¹ • A.hermitianPseudoInverse := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hca : (c • A).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq]; rfl
    symm
    refine Matrix.eq_hermitianPseudoInverse_of_penrose hca ?_ ?_ ?_ ?_
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_hermitianPseudoInverse_mul hA]
      rw [inv_mul_cancel₀ hc, mul_one]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.hermitianPseudoInverse_mul_self_mul A]
      rw [mul_inv_cancel₀ hc, mul_one]
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul]
      exact Matrix.isHermitian_mul_hermitianPseudoInverse A
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul]
      exact Matrix.isHermitian_hermitianPseudoInverse_mul A

/-- The positive-semidefinite matrix square root $\sqrt{X X^T} \in \mathbb{R}^{d \times d}$
appearing in Lemma 1 (, line 209). -/
def gramSqrt [DecidableEq d] (X : Matrix d T ℝ) : Matrix d d ℝ :=
  CFC.sqrt (X * Xᵀ)

/-- Definitional expansion of `gramSqrt`. -/
theorem gramSqrt_def [DecidableEq d] (X : Matrix d T ℝ) :
    gramSqrt X = CFC.sqrt (X * Xᵀ) := by rfl

/-- The nuclear norm of a real matrix $X \in \mathbb{R}^{d \times T}$ equals the trace of the
positive-semidefinite square root $\sqrt{X X^T}$ (Lemma 1, ). -/
theorem nuclearNorm_eq_trace_cfc_sqrt [DecidableEq d] [DecidableEq T]
    (X : Matrix d T ℝ) :
    Matrix.nuclearNorm X = (gramSqrt X).trace := by
  have hA : (X * Xᵀ).PosSemidef := posSemidef_mul_transpose_self X
  rw [gramSqrt_def, ← Matrix.nuclearNorm_transpose, Matrix.nuclearNorm_def,
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
    Matrix.cfc_sqrt_eq_cfc_real_sqrt hA, hA.isHermitian.trace_cfc Real.sqrt]
  erw [← LinearMap.sum_fin_singularValues Xᵀ.toEuclideanLin id rfl]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hadj : LinearMap.adjoint Xᵀ.toEuclideanLin ∘ₗ Xᵀ.toEuclideanLin =
      (X * Xᵀ).toEuclideanLin := by
    have hXt : Xᵀᴴ = X := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hXt, toEuclideanLin, toLpLin_mul_same]
  let e1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ d)) ≃ Fin (Fintype.card d) :=
    finCongr finrank_euclideanSpace
  let e2 : d ≃ Fin (Fintype.card d) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
  rw [← Equiv.sum_comp (e2.trans e1.symm)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : ((e2.trans e1.symm) i : ℕ) = (e2 i : ℕ) := rfl
  rw [hval, LinearMap.singularValues_fin Xᵀ.toEuclideanLin finrank_euclideanSpace (e2 i),
    Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  have heig : ∀ (L : EuclideanSpace ℝ d →ₗ[ℝ] EuclideanSpace ℝ d)
      (hL : L.IsSymmetric) (_ : L = (X * Xᵀ).toEuclideanLin),
      hL.eigenvalues finrank_euclideanSpace (e2 i) =
        (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalues
          finrank_euclideanSpace (e2 i) := by
    rintro _ _ rfl
    rfl
  exact congrArg Real.sqrt (heig _ _ hadj)

/-- Lower bound in Lemma 1 (, line 208): for any
$X \in \mathbb{R}^{d \times T}$ and $\Theta \in P^d$ with
$\mathrm{range}(X) \subseteq \mathrm{range}(\Theta)$,
$$\|X\|_*^2 \le \langle \Theta^\dagger X, X \rangle_F.$$ -/
theorem sq_nuclearNorm_le_matInner_hermitianPseudoInverse [DecidableEq d] [DecidableEq T]
    (X : Matrix d T ℝ) {Θ : Matrix d d ℝ} (hΘ : IsUnitTracePSD Θ)
    (hrange : LinearMap.range X.toEuclideanLin ≤ LinearMap.range Θ.toEuclideanLin) :
    Matrix.nuclearNorm X ^ 2 ≤ matInner (Θ.hermitianPseudoInverse * X) X := by
  let A : Matrix d d ℝ := X * Xᵀ
  have hA : A.PosSemidef := posSemidef_mul_transpose_self X
  let B : Matrix d d ℝ := gramSqrt X
  let R : Matrix d d ℝ := CFC.sqrt Θ
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Θ)
  let S : Matrix d d ℝ := CFC.sqrt Θ.hermitianPseudoInverse
  have hΘ_inv : Θ.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse hΘ.posSemidef
  have hS : S.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Θ.hermitianPseudoInverse)
  have hrange_B : LinearMap.range B.toEuclideanLin ≤ LinearMap.range Θ.toEuclideanLin := by
    dsimp [B, gramSqrt]
    rw [hA.range_toEuclideanLin_sqrt]
    have hcomp : A.toEuclideanLin = X.toEuclideanLin ∘ₗ Xᵀ.toEuclideanLin := by
      simp [A, toEuclideanLin, toLpLin_mul_same]
    rw [hcomp]
    exact (LinearMap.range_comp_le_range _ _).trans hrange
  have hproj_B : Θ.hermitianRangeProj * B = B :=
    (Matrix.range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self hΘ.isHermitian).mp hrange_B
  have hRS : R * S = Θ.hermitianRangeProj :=
    cfc_sqrt_mul_cfc_sqrt_hermitianPseudoInverse hΘ.posSemidef
  have hRSB : R * (S * B) = B := by
    rw [← Matrix.mul_assoc, hRS, hproj_B]
  have hRt : Rᵀ = R := hR.isHermitian.eq
  have htrace_B : Matrix.nuclearNorm X = matInner R (S * B) := by
    rw [nuclearNorm_eq_trace_cfc_sqrt X, matInner_def, hRt, hRSB]
  have hnorm_R : matNormSq R = 1 := by
    rw [matNormSq_eq_trace_mul_transpose, hΘ.posSemidef.sqrt_mul_transpose_sqrt, hΘ.trace_eq_one]
  have hSt : Sᵀ = S := hS.isHermitian.eq
  have hΘ_inv_symm : Θ.hermitianPseudoInverse.IsSymm :=
    Matrix.isHermitian_hermitianPseudoInverse Θ
  have hnorm_SB : matNormSq (S * B) = matInner (Θ.hermitianPseudoInverse * X) X := by
    have hSS : Sᵀ * S = Θ.hermitianPseudoInverse := by
      calc Sᵀ * S = S * S := by rw [hSt]
        _ = S * Sᵀ := by rw [hSt]
        _ = Θ.hermitianPseudoInverse := hΘ_inv.sqrt_mul_transpose_sqrt
    have hBB : B * Bᵀ = A := hA.sqrt_mul_transpose_sqrt
    rw [matNormSq_eq_trace_mul_transpose, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc B Bᵀ Sᵀ, hBB,
      Matrix.trace_mul_comm S (A * Sᵀ), Matrix.mul_assoc,
      Matrix.trace_mul_comm A (Sᵀ * S), hSS,
      matInner_symm_mul_self hΘ_inv_symm X]
  calc Matrix.nuclearNorm X ^ 2
      = matInner R (S * B) ^ 2 := by rw [htrace_B]
    _ ≤ matNormSq R * matNormSq (S * B) := sq_matInner_le_mul_matNormSq R (S * B)
    _ = matInner (Θ.hermitianPseudoInverse * X) X := by rw [hnorm_R, one_mul, hnorm_SB]

/-- Range identity $\mathrm{range}(X X^T) = \mathrm{range}(X)$ for any real matrix
$X \in \mathbb{R}^{d \times T}$. -/
theorem range_mul_transpose_self_eq [DecidableEq d] [DecidableEq T] (X : Matrix d T ℝ) :
    LinearMap.range (X * Xᵀ).toEuclideanLin = LinearMap.range X.toEuclideanLin := by
  apply le_antisymm
  · rw [toEuclideanLin, toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · have hA : (X * Xᵀ).PosSemidef := posSemidef_mul_transpose_self X
    have hblock : (fromBlocks (X * Xᵀ) X Xᵀ (1 : Matrix T T ℝ)).PosSemidef := by
      rw [Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
      refine ⟨Matrix.PosDef.one.posSemidef, ?_, ?_⟩
      · rw [Matrix.one_sub_mul_hermitianPseudoInverse_of_posDef Matrix.PosDef.one, Matrix.mul_zero]
      · rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one, Matrix.mul_one,
          sub_self]
        exact Matrix.PosSemidef.zero
    have hker : (1 - (X * Xᵀ) * (X * Xᵀ).hermitianPseudoInverse) * X = 0 :=
      (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁.mp hblock).2.1
    exact (Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hA.isHermitian).mpr hker

private theorem nuclearNorm_pos_of_ne_zero [DecidableEq T] {X : Matrix d T ℝ} (hX : X ≠ 0) :
    0 < Matrix.nuclearNorm X :=
  lt_of_le_of_ne (Matrix.nuclearNorm_nonneg X)
    (Ne.symm (Matrix.nuclearNorm_eq_zero_iff.not.mpr hX))

/-- The closed-form minimizer
$\bar{\Theta}(X) = \frac{\sqrt{X X^T}}{\mathrm{tr}(\sqrt{X X^T})}$ from Lemma 1
(, line 209). -/
def nuclearNormMinimizer [DecidableEq d] (X : Matrix d T ℝ) : Matrix d d ℝ :=
  ((gramSqrt X).trace)⁻¹ • gramSqrt X

/-- Definitional expansion of `nuclearNormMinimizer`. -/
theorem nuclearNormMinimizer_def [DecidableEq d] (X : Matrix d T ℝ) :
    nuclearNormMinimizer X =
      ((gramSqrt X).trace)⁻¹ • gramSqrt X := by rfl

/-- When $X \ne 0$, the closed-form minimizer $\bar{\Theta}(X)$ belongs to the unit-trace
positive-semidefinite spectrahedron $P^d$ (Lemma 1, ). -/
theorem isUnitTracePSD_nuclearNormMinimizer [DecidableEq d]
    {X : Matrix d T ℝ} (hX : X ≠ 0) :
    IsUnitTracePSD (nuclearNormMinimizer X) := by
  classical
  have hB : (gramSqrt X).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X * Xᵀ))
  have htr_pos : 0 < (gramSqrt X).trace := by
    rw [← nuclearNorm_eq_trace_cfc_sqrt X]
    exact nuclearNorm_pos_of_ne_zero hX
  rw [isUnitTracePSD_iff]
  refine ⟨hB.smul (inv_nonneg.mpr htr_pos.le), ?_⟩
  rw [nuclearNormMinimizer_def, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_pos.ne']

/-- When $X \ne 0$, the range of $X$ equals (and in particular is contained in) the range of
$\bar{\Theta}(X)$ (Lemma 1, ). -/
theorem range_le_range_nuclearNormMinimizer [DecidableEq d] [DecidableEq T]
    {X : Matrix d T ℝ} (hX : X ≠ 0) :
    LinearMap.range X.toEuclideanLin ≤
      LinearMap.range (nuclearNormMinimizer X).toEuclideanLin := by
  have hA : (X * Xᵀ).PosSemidef := posSemidef_mul_transpose_self X
  have htr_ne : (gramSqrt X).trace ≠ 0 := by
    rw [← nuclearNorm_eq_trace_cfc_sqrt X]
    exact (nuclearNorm_pos_of_ne_zero hX).ne'
  have hrange_smul :
      LinearMap.range (((gramSqrt X).trace)⁻¹ • (gramSqrt X).toEuclideanLin) =
        LinearMap.range (gramSqrt X).toEuclideanLin := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨((gramSqrt X).trace)⁻¹ • x, by rw [map_smul, hx]⟩,
      fun ⟨x, hx⟩ ↦ ⟨(gramSqrt X).trace • x, by
        rw [map_smul, smul_smul, inv_mul_cancel₀ htr_ne, one_smul, hx]⟩⟩
  rw [nuclearNormMinimizer_def, map_smul, hrange_smul, gramSqrt_def,
    hA.range_toEuclideanLin_sqrt, range_mul_transpose_self_eq]

/-- Furthermore, $\bar{\Theta}(X)$ fixes $X$ under its orthogonal range projector:
$\bar{\Theta}(X)\,\bar{\Theta}(X)^\dagger X = X$ when $X \ne 0$. -/
theorem hermitianRangeProj_nuclearNormMinimizer_mul_self [DecidableEq d]
    (X : Matrix d T ℝ) :
    (nuclearNormMinimizer X).hermitianRangeProj * X = if X = 0 then 0 else X := by
  classical
  split_ifs with hX
  · subst hX; simp
  · exact (Matrix.range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self
      (isUnitTracePSD_nuclearNormMinimizer hX).isHermitian).mp
      (range_le_range_nuclearNormMinimizer hX)

/-- Closed-form attainment in Lemma 1 (, line 209): for every
matrix $X \in \mathbb{R}^{d \times T}$,
$$\langle \bar{\Theta}(X)^\dagger X, X \rangle_F = \|X\|_*^2.$$ -/
theorem matInner_hermitianPseudoInverse_nuclearNormMinimizer [DecidableEq d] [DecidableEq T]
    (X : Matrix d T ℝ) :
    matInner ((nuclearNormMinimizer X).hermitianPseudoInverse * X) X =
      Matrix.nuclearNorm X ^ 2 := by
  let A : Matrix d d ℝ := X * Xᵀ
  have hA : A.PosSemidef := posSemidef_mul_transpose_self X
  let B : Matrix d d ℝ := gramSqrt X
  have hB : B.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hinv : (nuclearNormMinimizer X).hermitianPseudoInverse =
      B.trace • B.hermitianPseudoInverse := by
    rw [nuclearNormMinimizer_def, hermitianPseudoInverse_smul hB.isHermitian, inv_inv]
  have hBB : B.hermitianPseudoInverse * A = B := by
    have hA_eq : A = B * B := by
      have h1 : B * Bᵀ = A := hA.sqrt_mul_transpose_sqrt
      have h2 : Bᵀ = B := hB.isHermitian.eq
      rw [← h1, h2]
    rw [hA_eq, ← Matrix.mul_assoc, ← (Matrix.commute_hermitianPseudoInverse B).eq,
      Matrix.mul_hermitianPseudoInverse_mul hB.isHermitian]
  have hB_inv_symm : B.hermitianPseudoInverse.IsSymm :=
    Matrix.isHermitian_hermitianPseudoInverse B
  rw [hinv, Matrix.smul_mul, matInner_smul_left,
    matInner_symm_mul_self hB_inv_symm X,
    hBB, nuclearNorm_eq_trace_cfc_sqrt X, sq]

/-- **Lemma 1** (, Section 4, lines 204–210):
For any matrix $X \in \mathbb{R}^{d \times T}$ (with nonempty row index type $d$),
$$\|X\|_*^2 = \inf \left\{ \langle \Theta^\dagger X, X \rangle_F \;\middle|\;
  \Theta \in P^d,\; \mathrm{range}(X) \subseteq \mathrm{range}(\Theta) \right\}.$$ -/
theorem sq_nuclearNorm_eq_sInf [Nonempty d] [DecidableEq d] [DecidableEq T]
    (X : Matrix d T ℝ) :
    Matrix.nuclearNorm X ^ 2 =
      sInf {r : ℝ | ∃ Θ ∈ unitTraceSpectrahedron,
        LinearMap.range X.toEuclideanLin ≤ LinearMap.range Θ.toEuclideanLin ∧
          r = matInner (Θ.hermitianPseudoInverse * X) X} := by
  let S : Set ℝ := {r : ℝ | ∃ Θ ∈ unitTraceSpectrahedron,
    LinearMap.range X.toEuclideanLin ≤ LinearMap.range Θ.toEuclideanLin ∧
      r = matInner (Θ.hermitianPseudoInverse * X) X}
  have hmem : Matrix.nuclearNorm X ^ 2 ∈ S := by
    by_cases hX : X = 0
    · subst hX
      obtain ⟨Θ₀, hΘ₀⟩ := unitTraceSpectrahedron_nonempty (d := d)
      refine ⟨Θ₀, hΘ₀, ?_, ?_⟩
      · simp
      · simp
    · refine ⟨nuclearNormMinimizer X,
        mem_unitTraceSpectrahedron_iff.mpr (isUnitTracePSD_nuclearNormMinimizer hX),
        range_le_range_nuclearNormMinimizer hX,
        (matInner_hermitianPseudoInverse_nuclearNormMinimizer X).symm⟩
  have hlb : ∀ r ∈ S, Matrix.nuclearNorm X ^ 2 ≤ r := by
    rintro r ⟨Θ, hΘ, hrange, rfl⟩
    exact sq_nuclearNorm_le_matInner_hermitianPseudoInverse X
      (mem_unitTraceSpectrahedron_iff.mp hΘ) hrange
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨Matrix.nuclearNorm X ^ 2, hlb⟩ hmem)

/-- Pointwise dominance of the rewritten primal objective (3)
over the primal objective (1): when $\lambda_k > 0$,
$\Theta_k \in P^{n_k}$, and $\mathrm{range}(W_k^{(k)}) \subseteq \mathrm{range}(\Theta_k)$ for all
$k$,
$$\mathrm{primalObjective}(C, \lambda, \Omega, \mathcal{Y}_\Omega, \mathcal{W}) \le
  \mathrm{rewrittenPrimalObjective}(C, \lambda, \Omega, \mathcal{Y}_\Omega, \Theta,
  \mathcal{W}).$$ -/
theorem primalObjective_le_rewrittenPrimalObjective {K : ℕ} {n : Fin K → ℕ}
    (C : ℝ) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, IsUnitTracePSD (Θ k))
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (hrange : ∀ k : Fin K,
      LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
        LinearMap.range (Θ k).toEuclideanLin) :
    primalObjective C lam Ω Y_Ω W_comp ≤
      rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp := by
  rw [primalObjective_def, rewrittenPrimalObjective_def, squaredNuclearNormReg_def]
  have hsum :
      (∑ k : Fin K, (1 / (2 * lam k)) *
        Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k)) ^ 2) ≤
      ∑ k : Fin K, (1 / (2 * lam k)) *
        matInner ((Θ k).hermitianPseudoInverse * Matrix.modeUnfold k (W_comp k))
          (Matrix.modeUnfold k (W_comp k)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : 0 ≤ 1 / (2 * lam k) := by
      have := hlam k
      positivity
    exact mul_le_mul_of_nonneg_left
      (sq_nuclearNorm_le_matInner_hermitianPseudoInverse
        (Matrix.modeUnfold k (W_comp k)) (hΘ k) (hrange k)) hk
  linarith

/-- Evaluating the rewritten primal objective (3) at the
closed-form Lemma 1 minimizers $\Theta_k = \bar{\Theta}(W_k^{(k)})$ recovers the primal objective
(1) identically. -/
theorem rewrittenPrimalObjective_nuclearNormMinimizer {K : ℕ} {n : Fin K → ℕ}
    (C : ℝ) (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    rewrittenPrimalObjective C lam Ω Y_Ω
      (fun k ↦ nuclearNormMinimizer (Matrix.modeUnfold k (W_comp k))) W_comp =
      primalObjective C lam Ω Y_Ω W_comp := by
  rw [rewrittenPrimalObjective_def, primalObjective_def, squaredNuclearNormReg_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matInner_hermitianPseudoInverse_nuclearNormMinimizer]

/-- For every decomposition $\mathcal{W}^{(k)}$ and positive mode dimensions $n_k > 0$, there
exists a spectrahedron tuple $\Theta \in P^{n_1} \times \cdots \times P^{n_K}$ satisfying the
range constraints $\mathrm{range}(W_k^{(k)}) \subseteq \mathrm{range}(\Theta_k)$ and attaining
$\mathrm{rewrittenPrimalObjective}(C, \lambda, \Omega, \mathcal{Y}_\Omega, \Theta, \mathcal{W}) =
\mathrm{primalObjective}(C, \lambda, \Omega, \mathcal{Y}_\Omega, \mathcal{W})$ (handling
$W_k^{(k)} = 0$ cleanly via `unitTraceSpectrahedron_nonempty`). -/
theorem exists_isUnitTracePSD_rewrittenPrimalObjective_eq_primalObjective {K : ℕ} {n : Fin K → ℕ}
    (hn : ∀ k : Fin K, 0 < n k) (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    ∃ Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ,
      (∀ k : Fin K, IsUnitTracePSD (Θ k)) ∧
      (∀ k : Fin K,
        LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
          LinearMap.range (Θ k).toEuclideanLin) ∧
      rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp =
        primalObjective C lam Ω Y_Ω W_comp := by
  classical
  have hmode : ∀ k : Fin K, ∃ Θ_k : Matrix (Fin (n k)) (Fin (n k)) ℝ,
      IsUnitTracePSD Θ_k ∧
      LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
        LinearMap.range Θ_k.toEuclideanLin ∧
      matInner (Θ_k.hermitianPseudoInverse * Matrix.modeUnfold k (W_comp k))
        (Matrix.modeUnfold k (W_comp k)) =
        Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k)) ^ 2 := by
    intro k
    by_cases hW : Matrix.modeUnfold k (W_comp k) = 0
    · have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
      obtain ⟨Θ₀, hΘ₀⟩ := unitTraceSpectrahedron_nonempty (d := Fin (n k))
      refine ⟨Θ₀, mem_unitTraceSpectrahedron_iff.mp hΘ₀, ?_, ?_⟩
      · rw [hW]; simp
      · rw [hW]; simp
    · refine ⟨nuclearNormMinimizer (Matrix.modeUnfold k (W_comp k)),
        isUnitTracePSD_nuclearNormMinimizer hW,
        range_le_range_nuclearNormMinimizer hW,
        matInner_hermitianPseudoInverse_nuclearNormMinimizer _⟩
  choose Θ hΘ hrange hmat using hmode
  refine ⟨Θ, hΘ, hrange, ?_⟩
  rw [rewrittenPrimalObjective_def, primalObjective_def, squaredNuclearNormReg_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hmat k]

/-- Exact `sInf` equivalence between problems (1) and (3) (,
Section 4, lines 212–218) over $\Theta \in P^{n_1} \times \cdots \times P^{n_K}$, uniform across
all decompositions $\mathcal{W}^{(k)}$ (including zero components). -/
theorem primalObjective_eq_sInf_rewrittenPrimalObjective {K : ℕ} {n : Fin K → ℕ}
    (hn : ∀ k : Fin K, 0 < n k) (C : ℝ) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    primalObjective C lam Ω Y_Ω W_comp =
      sInf {r : ℝ | ∃ Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ,
        (∀ k : Fin K, IsUnitTracePSD (Θ k)) ∧
        (∀ k : Fin K,
          LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
            LinearMap.range (Θ k).toEuclideanLin) ∧
        r = rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp} := by
  obtain ⟨Θ₀, hΘ₀, hrange₀, heq₀⟩ :=
    exists_isUnitTracePSD_rewrittenPrimalObjective_eq_primalObjective hn C lam Ω Y_Ω W_comp
  symm
  refine IsLeast.csInf_eq ⟨⟨Θ₀, hΘ₀, hrange₀, heq₀.symm⟩, ?_⟩
  rintro r ⟨Θ, hΘ, hrange, rfl⟩
  exact primalObjective_le_rewrittenPrimalObjective C hlam Ω Y_Ω hΘ W_comp hrange

end NuclearNormVariational

/-! ### 2. Theorem 2 and Appendix B -/

section DualFormulation

variable {K : ℕ} {n : Fin K → ℕ}

/-- The Lagrangian $\mathcal{L}(\mathcal{W}^{(1)}, \dots, \mathcal{W}^{(K)}, U_1, \dots, U_K,
\Lambda_1, \dots, \Lambda_K, s)$ of the rewritten primal subproblem from Appendix B, equation (16)
(, lines 599–600):
$$C \left\|\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega - \mathcal{Y}_\Omega\right\|^2 +
  \sum_{k=1}^K \frac{1}{2\lambda_k} \langle \Theta_k^\dagger U_k, U_k \rangle_F +
  \sum_{k=1}^K \langle \Lambda_k, W_k^{(k)} - U_k \rangle_F -
  \langle s, A(\mathcal{W}) \rangle.$$ -/
def primalLagrangian {m : Type*} [Fintype m] (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (Λ : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (s : m → ℝ) : ℝ :=
  C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
    ∑ k : Fin K, (1 / (2 * lam k)) *
      matInner ((Θ k).hermitianPseudoInverse * U k) (U k) +
    ∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k) - U k) -
    s ⬝ᵥ A (∑ k : Fin K, W_comp k)

/-- Definitional expansion of `primalLagrangian`. -/
theorem primalLagrangian_def {m : Type*} [Fintype m] (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (Λ : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (s : m → ℝ) :
    primalLagrangian C lam Ω Y_Ω A Θ W_comp U Λ s =
      C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
        ∑ k : Fin K, (1 / (2 * lam k)) *
          matInner ((Θ k).hermitianPseudoInverse * U k) (U k) +
        ∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k) - U k) -
        s ⬝ᵥ A (∑ k : Fin K, W_comp k) := by rfl

/-- The stationary dual observation tensor
$\mathcal{Z}(\mathcal{W}) = 2C \left[\mathcal{Y}_\Omega -
\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega\right]$ from Appendix B, equation (18)
(, line 619). -/
def stationaryDualZ (C : ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    ((k : Fin K) → Fin (n k)) → ℝ :=
  (2 * C) • (Y_Ω - obsProj Ω (∑ k : Fin K, W_comp k))

/-- Definitional expansion of `stationaryDualZ`. -/
theorem stationaryDualZ_def (C : ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    stationaryDualZ C Ω Y_Ω W_comp =
      (2 * C) • (Y_Ω - obsProj Ω (∑ k : Fin K, W_comp k)) := by rfl

/-- When $\mathcal{Y}_\Omega \in \mathcal{C}(\Omega)$, the stationary dual tensor
$\mathcal{Z}(\mathcal{W})$ belongs to $\mathcal{C}(\Omega) = \{\mathcal{Z} :
\mathcal{Z} = \mathcal{Z}_\Omega\}$ (Appendix B, line 645). -/
theorem stationaryDualZ_mem_obsSubspace (C : ℝ) {Ω : Set ((k : Fin K) → Fin (n k))}
    {Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ} (hY : Y_Ω ∈ obsSubspace Ω)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    stationaryDualZ C Ω Y_Ω W_comp ∈ obsSubspace Ω := by
  rw [mem_obsSubspace_iff] at hY ⊢
  rw [stationaryDualZ_def, obsProj_smul, obsProj_sub, ← hY, obsProj_obsProj]

/-- The stationary Lagrange multiplier matrix
$\Lambda_k(\mathcal{Z}, s) = Z_k + (A^*(s))_k$ from Appendix B, equations (17)–(18)
(, , lines 613–619). -/
def stationaryLambda {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) :
    Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ :=
  Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)

/-- Definitional expansion of `stationaryLambda`. -/
theorem stationaryLambda_def {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) :
    stationaryLambda A_adj Z s k =
      Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s) := by rfl

/-- Appendix B, equation (18) (, line 619):
$\mathrm{fold}_k(\Lambda_k(\mathcal{Z}, s)) = \mathcal{Z} + A^*(s)$, independent of mode $k$. -/
@[simp] theorem modeFold_stationaryLambda {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) :
    Matrix.modeFold k (stationaryLambda A_adj Z s k) = Z + A_adj s := by
  rw [stationaryLambda_def, Matrix.modeFold_add, Matrix.modeFold_modeUnfold,
    Matrix.modeFold_modeUnfold]

/-- The stationary auxiliary matrix $U_k(\Theta, \Lambda) = \lambda_k \Theta_k \Lambda_k$ from
Appendix B, equation (19) (, line 624). -/
def stationaryAuxU (lam : Fin K → ℝ)
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Λ : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (k : Fin K) :
    Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ :=
  lam k • (Θ k * Λ k)

/-- Definitional expansion of `stationaryAuxU`. -/
theorem stationaryAuxU_def (lam : Fin K → ℝ)
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Λ : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (k : Fin K) :
    stationaryAuxU lam Θ Λ k = lam k • (Θ k * Λ k) := by rfl

/-- Mode-`k` unfolding of the $k$-th primal-dual component
$\bar{\mathcal{W}}^{(k)} = \lambda_k (\mathcal{Z} + A^*(s)) \times_k \Theta_k$ equals the
stationary auxiliary matrix $U_k = \lambda_k \Theta_k (Z_k + (A^*(s))_k)$ (connecting equations (5)
and (19),  and ). -/
@[simp] theorem modeUnfold_primalDualComponent {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) :
    Matrix.modeUnfold k (primalDualComponent lam A_adj Θ Z s k) =
      stationaryAuxU lam Θ (stationaryLambda A_adj Z s) k := by
  rw [primalDualComponent_def, modeUnfold_smul, modeUnfold_modeEndo, modeUnfold_add,
    stationaryAuxU_def, stationaryLambda_def]

/-- Appendix B, equation (20) (, line 629): for $C \ne 0$ and
$\mathcal{Z} = 2C \left[\mathcal{Y}_\Omega -
\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega\right]$,
$$C \left\|\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega - \mathcal{Y}_\Omega\right\|^2 =
  \frac{1}{4C} \|\mathcal{Z}\|^2.$$ -/
theorem dualProof_term1 {C : ℝ} (hC : C ≠ 0) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 =
      (1 / (4 * C)) * Matrix.frobeniusNorm (stationaryDualZ C Ω Y_Ω W_comp) ^ 2 := by
  set Δ := obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω
  have hZ : stationaryDualZ C Ω Y_Ω W_comp = (-(2 * C)) • Δ := by
    rw [stationaryDualZ_def, ← neg_sub (obsProj Ω (∑ k : Fin K, W_comp k)) Y_Ω, smul_neg,
      neg_smul]
  have hsq : Matrix.frobeniusNorm ((-(2 * C)) • Δ) ^ 2 =
      (2 * C) ^ 2 * Matrix.frobeniusNorm Δ ^ 2 := by
    rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
      Matrix.frobeniusInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hZ, hsq]
  field_simp [hC]
  ring

/-- Appendix B, equation (21) (, lines 633–635): when each $\Theta_k$ is
Hermitian and $\lambda_k \ne 0$, evaluating the $U_k$-terms of the Lagrangian at the stationary
point $U_k = \lambda_k \Theta_k \Lambda_k$ yields
$$\sum_{k=1}^K \left(\frac{1}{2\lambda_k} \langle \Theta_k^\dagger U_k, U_k \rangle_F -
  \langle \Lambda_k, U_k \rangle_F\right) =
  -\sum_{k=1}^K \frac{\lambda_k}{2} \langle \Lambda_k, \Theta_k \Lambda_k \rangle_F.$$ -/
theorem dualProof_term2 {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, lam k ≠ 0)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).IsHermitian)
    (Λ : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ) :
    ∑ k : Fin K,
      ((1 / (2 * lam k)) *
        matInner ((Θ k).hermitianPseudoInverse * stationaryAuxU lam Θ Λ k)
          (stationaryAuxU lam Θ Λ k) -
        matInner (Λ k) (stationaryAuxU lam Θ Λ k)) =
    -∑ k : Fin K, (lam k / 2) * matInner (Λ k) (Θ k * Λ k) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpen : matInner ((Θ k).hermitianPseudoInverse * (Θ k * Λ k)) (Θ k * Λ k) =
      matInner (Λ k) (Θ k * Λ k) := by
    rw [matInner_comm, matInner_mul_left,
      show (Θ k)ᵀ = Θ k from (hΘ k).eq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_hermitianPseudoInverse_mul (hΘ k)]
  rw [stationaryAuxU_def, Matrix.mul_smul, matInner_smul_left, matInner_smul_right,
    matInner_smul_right, hpen]
  have hk := hlam k
  field_simp [hk]
  ring

/-- Appendix B, equation (22) (, lines 639–643): under
`IsStructuralAdjoint A A_adj`, $C \ne 0$, and $\mathcal{Y}_\Omega \in \mathcal{C}(\Omega)$, for
$\mathcal{Z} = 2C \left[\mathcal{Y}_\Omega -
\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega\right]$ and
$\Lambda_k = Z_k + (A^*(s))_k$,
$$\sum_{k=1}^K \langle \Lambda_k, W_k^{(k)} \rangle_F - \langle s, A(\mathcal{W}) \rangle =
  \langle \mathcal{Z}, \mathcal{Y}_\Omega \rangle - \frac{1}{2C} \|\mathcal{Z}\|^2.$$ -/
theorem dualProof_term3 {m : Type*} [Fintype m] {C : ℝ} (hC : C ≠ 0)
    {Ω : Set ((k : Fin K) → Fin (n k))} {Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ}
    (hY : Y_Ω ∈ obsSubspace Ω)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    (∑ k : Fin K,
      matInner (stationaryLambda A_adj (stationaryDualZ C Ω Y_Ω W_comp) s k)
        (Matrix.modeUnfold k (W_comp k))) -
      s ⬝ᵥ A (∑ k : Fin K, W_comp k) =
    Matrix.frobeniusInner (stationaryDualZ C Ω Y_Ω W_comp) Y_Ω -
      (1 / (2 * C)) * Matrix.frobeniusNorm (stationaryDualZ C Ω Y_Ω W_comp) ^ 2 := by
  set Z := stationaryDualZ C Ω Y_Ω W_comp
  set W := ∑ k : Fin K, W_comp k
  have hfold : (∑ k : Fin K,
      matInner (stationaryLambda A_adj Z s k) (Matrix.modeUnfold k (W_comp k))) =
      Matrix.frobeniusInner Z W + Matrix.frobeniusInner (A_adj s) W := by
    have h1 : ∀ k : Fin K,
        matInner (stationaryLambda A_adj Z s k) (Matrix.modeUnfold k (W_comp k)) =
          Matrix.frobeniusInner Z (W_comp k) + Matrix.frobeniusInner (A_adj s) (W_comp k) := by
      intro k
      rw [matInner_modeUnfold_right, modeFold_stationaryLambda]
      simp [Matrix.frobeniusInner_def, add_mul, Finset.sum_add_distrib]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1 <;>
    · simp only [W, Matrix.frobeniusInner_def, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
  have hZ_mem : Z ∈ obsSubspace Ω := stationaryDualZ_mem_obsSubspace C hY W_comp
  have hW_obs : obsProj Ω W = Y_Ω - (1 / (2 * C)) • Z := by
    ext i
    simp only [Z, W, stationaryDualZ_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hC]
    ring
  have hZ_inner : Matrix.frobeniusInner Z (obsProj Ω W) =
      Matrix.frobeniusInner Z Y_Ω - (1 / (2 * C)) * Matrix.frobeniusNorm Z ^ 2 := by
    rw [hW_obs, Matrix.sq_frobeniusNorm]
    simp only [Matrix.frobeniusInner_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfold, (isStructuralAdjoint_def A A_adj).mp hA s W, add_sub_cancel_right,
    frobeniusInner_eq_obsProj_right_of_mem_obsSubspace hZ_mem W, hZ_inner]

/-- Summing Appendix B equations (20), (21), and (22) (, ,
, lines 645–649): evaluating the primal Lagrangian `primalLagrangian` at the
stationary point $(\Lambda(\mathcal{Z}, s), U(\Theta, \Lambda(\mathcal{Z}, s)))$ with
$\mathcal{Z} = 2C (\mathcal{Y}_\Omega - \mathcal{W}_\Omega)$ yields the partial dual objective
`partialDualObjective`. -/
theorem primalLagrangian_at_stationary_eq_partialDualObjective {m : Type*} [Fintype m]
    {C : ℝ} (hC : C ≠ 0) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, lam k ≠ 0)
    {Ω : Set ((k : Fin K) → Fin (n k))} {Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ}
    (hY : Y_Ω ∈ obsSubspace Ω)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).IsHermitian)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    let Z := stationaryDualZ C Ω Y_Ω W_comp
    let Λ := stationaryLambda A_adj Z s
    primalLagrangian C lam Ω Y_Ω A Θ W_comp (stationaryAuxU lam Θ Λ) Λ s =
      partialDualObjective C lam Y_Ω A_adj Θ Z s := by
  intro Z Λ
  have hsplit : primalLagrangian C lam Ω Y_Ω A Θ W_comp (stationaryAuxU lam Θ Λ) Λ s =
      C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
      (∑ k : Fin K,
        ((1 / (2 * lam k)) *
          matInner ((Θ k).hermitianPseudoInverse * stationaryAuxU lam Θ Λ k)
            (stationaryAuxU lam Θ Λ k) -
          matInner (Λ k) (stationaryAuxU lam Θ Λ k))) +
      ((∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k))) -
        s ⬝ᵥ A (∑ k : Fin K, W_comp k)) := by
    rw [primalLagrangian_def]
    have hsub : (∑ k : Fin K,
        matInner (Λ k) (Matrix.modeUnfold k (W_comp k) - stationaryAuxU lam Θ Λ k)) =
        (∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k))) -
        (∑ k : Fin K, matInner (Λ k) (stationaryAuxU lam Θ Λ k)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ matInner_sub_right _ _ _
    rw [hsub, Finset.sum_sub_distrib]
    ring
  rw [hsplit, dualProof_term1 hC Ω Y_Ω W_comp, dualProof_term2 hlam hΘ Λ,
    dualProof_term3 hC hY hA W_comp s, partialDualObjective_def]
  simp only [Z, Λ, stationaryLambda_def]
  ring

/-- Exact completion-of-squares identity for the Lagrangian `primalLagrangian` (Appendix B,
lines 598–651): for any primal components $\mathcal{W}^{(k)}$, any auxiliary matrices $U_k$ in the
range of $\Theta_k$ ($\Theta_k \Theta_k^\dagger U_k = U_k$), any dual tensor
$\mathcal{Z} \in \mathcal{C}(\Omega)$, and $\Lambda_k = Z_k + (A^*(s))_k$,
$$\mathcal{L}(\mathcal{W}, U, \Lambda, s) =
  \mathrm{partialDualObjective}(C, \lambda, \mathcal{Y}_\Omega, A^*, \Theta, \mathcal{Z}, s) +
  C \left\|\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega - \mathcal{Y}_\Omega +
    \frac{1}{2C} \mathcal{Z}\right\|^2 +
  \sum_{k=1}^K \frac{1}{2\lambda_k}
    \langle \Theta_k^\dagger (U_k - \lambda_k \Theta_k \Lambda_k),
      U_k - \lambda_k \Theta_k \Lambda_k \rangle_F.$$ -/
theorem primalLagrangian_eq_partialDualObjective_add_squares {m : Type*} [Fintype m]
    {C : ℝ} (hC : C ≠ 0) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, lam k ≠ 0)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).IsHermitian)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (hU : ∀ k : Fin K, (Θ k).hermitianRangeProj * U k = U k)
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} (hZ : Z ∈ obsSubspace Ω) (s : m → ℝ) :
    let Λ := stationaryLambda A_adj Z s
    primalLagrangian C lam Ω Y_Ω A Θ W_comp U Λ s =
      partialDualObjective C lam Y_Ω A_adj Θ Z s +
        C * Matrix.frobeniusNorm
          (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω + (1 / (2 * C)) • Z) ^ 2 +
        ∑ k : Fin K, (1 / (2 * lam k)) *
          matInner ((Θ k).hermitianPseudoInverse * (U k - stationaryAuxU lam Θ Λ k))
            (U k - stationaryAuxU lam Θ Λ k) := by
  intro Λ
  let W := ∑ k : Fin K, W_comp k
  let Δ := obsProj Ω W - Y_Ω
  have hnorm_sq : C * Matrix.frobeniusNorm (Δ + (1 / (2 * C)) • Z) ^ 2 =
      C * Matrix.frobeniusNorm Δ ^ 2 + Matrix.frobeniusInner Z W -
        Matrix.frobeniusInner Z Y_Ω + (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 := by
    have hexp : Matrix.frobeniusNorm (Δ + (1 / (2 * C)) • Z) ^ 2 =
        Matrix.frobeniusNorm Δ ^ 2 + (1 / C) * Matrix.frobeniusInner Z Δ +
          (1 / (4 * C ^ 2)) * Matrix.frobeniusNorm Z ^ 2 := by
      simp only [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hZΔ : Matrix.frobeniusInner Z Δ =
        Matrix.frobeniusInner Z W - Matrix.frobeniusInner Z Y_Ω := by
      have hsub : Matrix.frobeniusInner Z Δ =
          Matrix.frobeniusInner Z (obsProj Ω W) - Matrix.frobeniusInner Z Y_Ω := by
        simp only [Δ, Matrix.frobeniusInner_def, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [hsub, ← frobeniusInner_eq_obsProj_right_of_mem_obsSubspace hZ W]
    rw [hexp, hZΔ]
    field_simp [hC]
    ring
  have hW_term : (∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k))) -
      s ⬝ᵥ A W = Matrix.frobeniusInner Z W := by
    have h1 : ∀ k : Fin K,
        matInner (Λ k) (Matrix.modeUnfold k (W_comp k)) =
          Matrix.frobeniusInner Z (W_comp k) + Matrix.frobeniusInner (A_adj s) (W_comp k) := by
      intro k
      rw [matInner_modeUnfold_right, modeFold_stationaryLambda]
      simp [Matrix.frobeniusInner_def, add_mul, Finset.sum_add_distrib]
    have hsum : (∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k))) =
        Matrix.frobeniusInner Z W + Matrix.frobeniusInner (A_adj s) W := by
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1 <;>
      · simp only [W, Matrix.frobeniusInner_def, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
    rw [hsum, (isStructuralAdjoint_def A A_adj).mp hA s W, add_sub_cancel_right]
  have hU_term : ∀ k : Fin K,
      (1 / (2 * lam k)) *
        matInner ((Θ k).hermitianPseudoInverse * (U k - stationaryAuxU lam Θ Λ k))
          (U k - stationaryAuxU lam Θ Λ k) =
      (1 / (2 * lam k)) * matInner ((Θ k).hermitianPseudoInverse * U k) (U k) -
        matInner (Λ k) (U k) + (lam k / 2) * matInner (Λ k) (Θ k * Λ k) := by
    intro k
    have hcross1 : matInner ((Θ k).hermitianPseudoInverse * U k) (Θ k * Λ k) =
        matInner (Λ k) (U k) := by
      rw [matInner_comm, matInner_mul_left,
        show (Θ k)ᵀ = Θ k from (hΘ k).eq,
        ← Matrix.mul_assoc, ← Matrix.hermitianRangeProj_def, hU k]
    have hcross2 : matInner ((Θ k).hermitianPseudoInverse * (Θ k * Λ k)) (U k) =
        matInner (Λ k) (U k) := by
      rw [matInner_mul_left,
        show ((Θ k).hermitianPseudoInverse)ᵀ = (Θ k).hermitianPseudoInverse from
          (Matrix.isHermitian_hermitianPseudoInverse (Θ k)).eq,
        matInner_mul_left,
        show (Θ k)ᵀ = Θ k from (hΘ k).eq,
        ← Matrix.mul_assoc, ← Matrix.hermitianRangeProj_def, hU k]
    have hpen : matInner ((Θ k).hermitianPseudoInverse * (Θ k * Λ k)) (Θ k * Λ k) =
        matInner (Λ k) (Θ k * Λ k) := by
      rw [matInner_comm, matInner_mul_left,
        show (Θ k)ᵀ = Θ k from (hΘ k).eq,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_hermitianPseudoInverse_mul (hΘ k)]
    rw [stationaryAuxU_def, Matrix.mul_sub, matInner_sub_left, matInner_sub_right,
      matInner_sub_right, Matrix.mul_smul, matInner_smul_right, matInner_smul_left,
      matInner_smul_left, matInner_smul_right, hcross1, hcross2, hpen]
    have hk := hlam k
    field_simp [hk]
    ring
  simp_rw [hU_term, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [primalLagrangian_def, partialDualObjective_def]
  have hsub : (∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k) - U k)) =
      (∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k))) -
      (∑ k : Fin K, matInner (Λ k) (U k)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ matInner_sub_right _ _ _
  rw [hsub]
  simp only [W, Δ, Λ, stationaryLambda_def] at hnorm_sq hW_term ⊢
  linarith

/-- **Theorem 2, part 1 (Weak Duality)** (, ,
Section 4, lines 220–225): for $C > 0$, $\lambda_k > 0$, $\Theta_k \succeq 0$, any primal-feasible
decomposition $\mathcal{W}^{(k)}$ satisfying $A(\mathcal{W}) \ge 0$ and
$\mathrm{range}(W_k^{(k)}) \subseteq \mathrm{range}(\Theta_k)$, and any dual-feasible
$\mathcal{Z} \in \mathcal{C}(\Omega)$ and $s \ge 0$,
$$\mathrm{partialDualObjective}(C, \lambda, \mathcal{Y}_\Omega, A^*, \Theta, \mathcal{Z}, s) \le
  \mathrm{rewrittenPrimalObjective}(C, \lambda, \Omega, \mathcal{Y}_\Omega, \Theta,
  \mathcal{W}).$$ -/
theorem partialDualObjective_le_rewrittenPrimalObjective {m : Type*} [Fintype m]
    {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).PosSemidef)
    {W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ}
    (hfeas : IsStructurallyFeasible A W_comp)
    (hrange : ∀ k : Fin K,
      LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
        LinearMap.range (Θ k).toEuclideanLin)
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} (hZ : Z ∈ obsSubspace Ω)
    {s : m → ℝ} (hs : 0 ≤ s) :
    partialDualObjective C lam Y_Ω A_adj Θ Z s ≤
      rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp := by
  let U := fun k : Fin K ↦ Matrix.modeUnfold k (W_comp k)
  let Λ := stationaryLambda A_adj Z s
  have hU : ∀ k : Fin K, (Θ k).hermitianRangeProj * U k = U k := fun k ↦
    (Matrix.range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self
      (hΘ k).isHermitian).mp (hrange k)
  have hlag_eq := primalLagrangian_eq_partialDualObjective_add_squares hC.ne'
    (fun k ↦ (hlam k).ne') Ω Y_Ω hA (fun k ↦ (hΘ k).isHermitian) W_comp U hU hZ s
  dsimp only at hlag_eq
  have hlag_le : primalLagrangian C lam Ω Y_Ω A Θ W_comp U Λ s ≤
      rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp := by
    rw [primalLagrangian_def, rewrittenPrimalObjective_def]
    have hzero : (∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k) - U k)) = 0 := by
      simp [U]
    have hdot : 0 ≤ s ⬝ᵥ A (∑ k : Fin K, W_comp k) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i) (isStructurallyFeasible_iff.mp hfeas i)
    linarith
  have hsq1 : 0 ≤ C * Matrix.frobeniusNorm
      (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω + (1 / (2 * C)) • Z) ^ 2 :=
    mul_nonneg hC.le (sq_nonneg _)
  have hsq2 : 0 ≤ ∑ k : Fin K, (1 / (2 * lam k)) *
      matInner ((Θ k).hermitianPseudoInverse * (U k - stationaryAuxU lam Θ Λ k))
        (U k - stationaryAuxU lam Θ Λ k) := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
    · have hk := hlam k; positivity
    · exact matInner_posSemidef_mul_self_nonneg
        (Matrix.posSemidef_hermitianPseudoInverse (hΘ k)) _
  linarith

/-- **Theorem 2, part 2 (Strong Duality / Primal-Dual Objective Equality)**
(, , Section 4, lines 228–232): when
$\bar{\mathcal{W}}^{(k)} = \lambda_k (\bar{\mathcal{Z}} + A^*(\bar{s})) \times_k \bar{\Theta}_k$
(`primalDualComponent`), $\bar{\mathcal{Z}} = 2C (\mathcal{Y}_\Omega - \bar{\mathcal{W}}_\Omega)$,
and complementary slackness $\langle \bar{s}, A(\bar{\mathcal{W}}) \rangle = 0$ holds, each
mode-$k$ unfolding $\bar{W}_k^{(k)}$ lies in $\mathrm{range}(\bar{\Theta}_k)$ and the rewritten
primal objective equals the partial dual objective:
$$\mathrm{rewrittenPrimalObjective}(C, \lambda, \Omega, \mathcal{Y}_\Omega, \bar{\Theta},
  \bar{\mathcal{W}}) =
  \mathrm{partialDualObjective}(C, \lambda, \mathcal{Y}_\Omega, A^*, \bar{\Theta},
  \bar{\mathcal{Z}}, \bar{s}).$$ -/
theorem rewrittenPrimalObjective_primalDualComponent_eq_partialDualObjective
    {m : Type*} [Fintype m] {C : ℝ} (hC : C ≠ 0)
    {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, lam k ≠ 0)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).IsHermitian)
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} (hZ_mem : Z ∈ obsSubspace Ω) (s : m → ℝ)
    (hZ_eq : Z = stationaryDualZ C Ω Y_Ω (primalDualComponent lam A_adj Θ Z s))
    (hcompl : s ⬝ᵥ A (primalDualReconstruction lam A_adj Θ Z s) = 0) :
    rewrittenPrimalObjective C lam Ω Y_Ω Θ (primalDualComponent lam A_adj Θ Z s) =
      partialDualObjective C lam Y_Ω A_adj Θ Z s := by
  let W_comp := primalDualComponent lam A_adj Θ Z s
  let U := fun k : Fin K ↦ Matrix.modeUnfold k (W_comp k)
  let Λ := stationaryLambda A_adj Z s
  have hU_eq : ∀ k : Fin K, U k = stationaryAuxU lam Θ Λ k :=
    modeUnfold_primalDualComponent lam A_adj Θ Z s
  have hU_range : ∀ k : Fin K, (Θ k).hermitianRangeProj * U k = U k := by
    intro k
    rw [hU_eq k, stationaryAuxU_def, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.hermitianRangeProj_mul_eq (hΘ k)]
  have hlag_eq := primalLagrangian_eq_partialDualObjective_add_squares hC hlam Ω Y_Ω hA hΘ
    W_comp U hU_range hZ_mem s
  dsimp only at hlag_eq
  have hlag_primal : primalLagrangian C lam Ω Y_Ω A Θ W_comp U Λ s =
      rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp := by
    rw [primalLagrangian_def, rewrittenPrimalObjective_def]
    have hzero : (∑ k : Fin K, matInner (Λ k) (Matrix.modeUnfold k (W_comp k) - U k)) = 0 := by
      simp [U]
    have hcomp_eq : s ⬝ᵥ A (∑ k : Fin K, W_comp k) = 0 := by
      rwa [primalDualReconstruction_def] at hcompl
    linarith
  have hZ_resid : obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω + (1 / (2 * C)) • Z = 0 := by
    ext i
    have hi := congrFun hZ_eq i
    simp only [W_comp, stationaryDualZ_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [hi]
    field_simp [hC]
    ring
  have hU_resid : ∀ k : Fin K,
      U k - stationaryAuxU lam Θ (stationaryLambda A_adj Z s) k = 0 := fun k ↦
    sub_eq_zero.mpr (hU_eq k)
  rw [hlag_primal, hZ_resid] at hlag_eq
  simp only [hU_resid, Matrix.frobeniusNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Matrix.mul_zero, matInner_zero_left, mul_zero,
    Finset.sum_const_zero, add_zero] at hlag_eq
  exact hlag_eq

private theorem linear_le_zero_of_quad_le_nonneg {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → t * a - t ^ 2 * b ≤ 0) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  have hden : 0 < 2 * (b + 1) := by linarith
  set t := a / (2 * (b + 1))
  have ht : 0 ≤ t := div_nonneg ha.le hden.le
  have hle := h t ht
  have hpos : 0 < t * a - t ^ 2 * b := by
    have hEq : t * a - t ^ 2 * b = a ^ 2 * (b + 2) / (4 * (b + 1) ^ 2) := by
      dsimp [t]; field_simp [hden.ne']; ring
    rw [hEq]
    exact div_pos (mul_pos (sq_pos_of_pos ha) (by linarith)) (by positivity)
  linarith

private theorem linear_eq_zero_of_quad_le_Icc {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → t * a - t ^ 2 * b ≤ 0) : a = 0 := by
  have hle : a ≤ 0 := by
    by_contra ha
    push Not at ha
    set t := min 1 (a / (2 * (b + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos ha (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hta : t * b ≤ a / 2 := by
      have htb : t ≤ a / (2 * (b + 1)) := min_le_right _ _
      have h1 : t * b ≤ (a / (2 * (b + 1))) * b := mul_le_mul_of_nonneg_right htb hb
      have h2 : (a / (2 * (b + 1))) * b ≤ a / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) zero_lt_two]
        nlinarith
      linarith
    have hval := h t (by linarith) ht1
    nlinarith
  have hge : 0 ≤ a := by
    by_contra ha
    push Not at ha
    set t := min 1 ((-a) / (2 * (b + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htb : t * b ≤ (-a) / 2 := by
      have h1 : t ≤ (-a) / (2 * (b + 1)) := min_le_right _ _
      have h2 : t * b ≤ ((-a) / (2 * (b + 1))) * b := mul_le_mul_of_nonneg_right h1 hb
      have h3 : ((-a) / (2 * (b + 1))) * b ≤ (-a) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) zero_lt_two]
        nlinarith
      linarith
    have hval := h (-t) (by linarith) (by linarith)
    nlinarith
  linarith

/-- Exact quadratic directional expansion of `partialDualObjective` along
$(\mathcal{Z} + t\,\delta\mathcal{Z},\, s + t\,\delta s)$ when each $\Theta_k$ is Hermitian. -/
theorem partialDualObjective_add_smul {m : Type*} [Fintype m]
    (C : ℝ) (lam : Fin K → ℝ) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).IsHermitian)
    (Z δZ : ((k : Fin K) → Fin (n k)) → ℝ) (s δs : m → ℝ) (t : ℝ) :
    partialDualObjective C lam Y_Ω A_adj Θ (Z + t • δZ) (s + t • δs) =
      partialDualObjective C lam Y_Ω A_adj Θ Z s +
        t * (Matrix.frobeniusInner δZ
              (Y_Ω - (1 / (2 * C)) • Z - primalDualReconstruction lam A_adj Θ Z s) -
            δs ⬝ᵥ A (primalDualReconstruction lam A_adj Θ Z s)) -
        t ^ 2 * ((1 / (4 * C)) * Matrix.frobeniusNorm δZ ^ 2 +
          ∑ k : Fin K, (lam k / 2) *
            matInner (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs))
              (Θ k * (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs)))) := by
  have hA' := (isStructuralAdjoint_def A A_adj).mp hA
  have hZ : Matrix.frobeniusInner (Z + t • δZ) Y_Ω =
      Matrix.frobeniusInner Z Y_Ω + t * Matrix.frobeniusInner δZ Y_Ω := by
    rw [Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_smul_left]
  have hnorm : Matrix.frobeniusNorm (Z + t • δZ) ^ 2 =
      Matrix.frobeniusNorm Z ^ 2 + 2 * t * Matrix.frobeniusInner δZ Z +
        t ^ 2 * Matrix.frobeniusNorm δZ ^ 2 := by
    rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm,
      Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_add_right,
      Matrix.frobeniusInner_add_right, Matrix.frobeniusInner_smul_left,
      Matrix.frobeniusInner_smul_right, Matrix.frobeniusInner_smul_left,
      Matrix.frobeniusInner_smul_right, Matrix.frobeniusInner_comm Z δZ]
    ring
  have hcross_sum : (∑ k : Fin K, lam k *
        matInner (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs))
          (Θ k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))) =
      Matrix.frobeniusInner δZ (primalDualReconstruction lam A_adj Θ Z s) +
        δs ⬝ᵥ A (primalDualReconstruction lam A_adj Θ Z s) := by
    rw [hA' δs, ← Matrix.frobeniusInner_add_left, primalDualReconstruction_def]
    have hdist : Matrix.frobeniusInner (δZ + A_adj δs)
        (∑ k : Fin K, primalDualComponent lam A_adj Θ Z s k) =
        ∑ k : Fin K, Matrix.frobeniusInner (δZ + A_adj δs)
          (primalDualComponent lam A_adj Θ Z s k) := by
      simp only [Matrix.frobeniusInner_def, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hdist]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [primalDualComponent_def, Matrix.frobeniusInner_smul_right, ← matInner_modeUnfold k,
      modeUnfold_add, modeUnfold_modeEndo, modeUnfold_add]
  have hpen : (∑ k : Fin K, (lam k / 2) *
        matInner (Matrix.modeUnfold k (Z + t • δZ) + Matrix.modeUnfold k (A_adj (s + t • δs)))
          (Θ k * (Matrix.modeUnfold k (Z + t • δZ) +
            Matrix.modeUnfold k (A_adj (s + t • δs))))) =
      (∑ k : Fin K, (lam k / 2) *
        matInner (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
          (Θ k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))) +
      t * (∑ k : Fin K, lam k *
        matInner (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs))
          (Θ k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))) +
      t ^ 2 * (∑ k : Fin K, (lam k / 2) *
        matInner (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs))
          (Θ k * (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set M := Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)
    set M_δ := Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs)
    have hM : Matrix.modeUnfold k (Z + t • δZ) + Matrix.modeUnfold k (A_adj (s + t • δs)) =
        M + t • M_δ := by
      rw [map_add, map_smul, modeUnfold_add, modeUnfold_smul, modeUnfold_add, modeUnfold_smul]
      ext i j; simp [M, M_δ, Matrix.add_apply, Matrix.smul_apply]; ring
    have hsym : matInner M (Θ k * M_δ) = matInner M_δ (Θ k * M) := by
      rw [matInner_comm, matInner_mul_left, show (Θ k)ᵀ = Θ k from (hΘ k).eq]
    rw [hM, Matrix.mul_add, Matrix.mul_smul, matInner_add_left, matInner_add_right,
      matInner_add_right, matInner_smul_left, matInner_smul_right, matInner_smul_left,
      matInner_smul_right, hsym]
    ring
  rw [partialDualObjective_def, partialDualObjective_def, hZ, hnorm, hpen, hcross_sum,
    Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_sub_right,
    Matrix.frobeniusInner_smul_right]
  ring

/-- **KKT Necessity from Dual Maximality (Theorem 2, )**:
Whenever $C > 0$, $\lambda_k > 0$, $\mathcal{Y}_\Omega \in \mathcal{C}(\Omega)$,
$\Theta_k \succeq 0$, and $(\bar{\mathcal{Z}}, \bar{s}) \in \mathcal{C}(\Omega) \times
\mathbb{R}_{\ge 0}^m$ maximizes `partialDualObjective` over
$\mathcal{C}(\Omega) \times \mathbb{R}_{\ge 0}^m$, first-order optimality of the concave
quadratic automatically yields all three KKT conditions for the primal-dual reconstruction
$\bar{\mathcal{W}} = \sum_{k=1}^K \lambda_k (\bar{\mathcal{Z}} + A^*(\bar{s})) \times_k
\Theta_k$:
1. $\bar{\mathcal{Z}} = 2C (\mathcal{Y}_\Omega - \bar{\mathcal{W}}_\Omega)$,
2. $A(\bar{\mathcal{W}}) \ge 0$ (`IsStructurallyFeasible`), and
3. $\langle \bar{s}, A(\bar{\mathcal{W}}) \rangle = 0$ (complementary slackness). -/
theorem kkt_of_isDualMax {m : Type*} [Fintype m]
    {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    {Ω : Set ((k : Fin K) → Fin (n k))} {Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ}
    (hY : Y_Ω ∈ obsSubspace Ω)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).PosSemidef)
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} (hZ_mem : Z ∈ obsSubspace Ω)
    {s : m → ℝ} (hs : 0 ≤ s)
    (hmax : ∀ (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → 0 ≤ s' →
      partialDualObjective C lam Y_Ω A_adj Θ Z' s' ≤
        partialDualObjective C lam Y_Ω A_adj Θ Z s) :
    Z = stationaryDualZ C Ω Y_Ω (primalDualComponent lam A_adj Θ Z s) ∧
    IsStructurallyFeasible A (primalDualComponent lam A_adj Θ Z s) ∧
    s ⬝ᵥ A (primalDualReconstruction lam A_adj Θ Z s) = 0 := by
  classical
  have hΘh : ∀ k, (Θ k).IsHermitian := fun k ↦ (hΘ k).isHermitian
  have hquad_nonneg : ∀ (δZ : ((k : Fin K) → Fin (n k)) → ℝ) (δs : m → ℝ),
      0 ≤ (1 / (4 * C)) * Matrix.frobeniusNorm δZ ^ 2 +
        ∑ k : Fin K, (lam k / 2) *
          matInner (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs))
            (Θ k * (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs))) := fun δZ δs ↦ by
    refine add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hlam k).le zero_le_two) ?_)
    rw [matInner_comm]
    exact matInner_posSemidef_mul_self_nonneg (hΘ k) _
  -- 1. Stationarity in Z over obsSubspace Ω
  have hZ_eq : Z = stationaryDualZ C Ω Y_Ω (primalDualComponent lam A_adj Θ Z s) := by
    set R := obsProj Ω (Y_Ω - (1 / (2 * C)) • Z - primalDualReconstruction lam A_adj Θ Z s)
    have hR_mem : R ∈ obsSubspace Ω := obsProj_mem_obsSubspace Ω _
    have hR_lin : Matrix.frobeniusInner R
        (Y_Ω - (1 / (2 * C)) • Z - primalDualReconstruction lam A_adj Θ Z s) =
        Matrix.frobeniusNorm R ^ 2 := by
      rw [frobeniusInner_eq_obsProj_right_of_mem_obsSubspace hR_mem, Matrix.sq_frobeniusNorm]
    have hR_zero : Matrix.frobeniusNorm R ^ 2 = 0 := by
      refine linear_eq_zero_of_quad_le_Icc (hquad_nonneg R 0) fun t _ _ ↦ ?_
      have hfeasZ : Z + t • R ∈ obsSubspace Ω := by
        rw [mem_obsSubspace_iff] at hZ_mem hR_mem ⊢
        rw [obsProj_add, obsProj_smul, ← hZ_mem, ← hR_mem]
      have hle := hmax (Z + t • R) (s + t • (0 : m → ℝ)) hfeasZ (by simpa using hs)
      rw [partialDualObjective_add_smul C lam Y_Ω hA hΘh Z R s 0 t, zero_dotProduct,
        sub_zero, hR_lin] at hle
      linarith
    have hR0 : R = 0 := by
      rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def] at hR_zero
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (R i)).mp hR_zero
      ext idx
      exact mul_self_eq_zero.mp (hterm idx (Finset.mem_univ idx))
    ext idx
    have hCne : C ≠ 0 := hC.ne'
    have hRidx := congrFun hR0 idx
    by_cases hidx : idx ∈ Ω
    · simp only [R, obsProj_apply_of_mem _ hidx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hRidx
      rw [primalDualReconstruction_def] at hRidx
      rw [stationaryDualZ_def]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, obsProj_apply_of_mem _ hidx]
      field_simp [hCne] at hRidx ⊢
      linarith
    · have hZ0 : Z idx = 0 := by
        have := congrFun (mem_obsSubspace_iff.mp hZ_mem) idx
        simpa [obsProj_apply_of_notMem _ hidx] using this
      have hY0 : Y_Ω idx = 0 := by
        have := congrFun (mem_obsSubspace_iff.mp hY) idx
        simpa [obsProj_apply_of_notMem _ hidx] using this
      rw [stationaryDualZ_def]
      simp [hZ0, hY0, obsProj_apply_of_notMem _ hidx]
  -- 2. Primal structural feasibility A(W̄) ≥ 0 from s + t • e_i (t ≥ 0)
  have hfeas : IsStructurallyFeasible A (primalDualComponent lam A_adj Θ Z s) := by
    rw [isStructurallyFeasible_iff]
    intro i
    have hle : -(A (primalDualReconstruction lam A_adj Θ Z s) i) ≤ 0 := by
      refine linear_le_zero_of_quad_le_nonneg (hquad_nonneg 0 (Pi.single i 1)) fun t ht ↦ ?_
      have hs' : 0 ≤ s + t • Pi.single i (1 : ℝ) := fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = i
        · subst hj; simp only [Pi.single_eq_same, mul_one]; linarith [hs j]
        · simp only [Pi.single_eq_of_ne hj, mul_zero, add_zero]; exact hs j
      have hopt := hmax (Z + t • 0) (s + t • Pi.single i 1) (by simpa using hZ_mem) hs'
      rw [partialDualObjective_add_smul C lam Y_Ω hA hΘh Z 0 s (Pi.single i 1) t,
        Matrix.frobeniusInner_zero_left, zero_sub, single_dotProduct, one_mul] at hopt
      linarith
    rw [← primalDualReconstruction_def, Pi.zero_apply]
    linarith
  -- 3. Complementary slackness ⟨s, A(W̄)⟩ = 0 from (1 + t) • s for t ∈ [-1, 1]
  have hcompl : s ⬝ᵥ A (primalDualReconstruction lam A_adj Θ Z s) = 0 := by
    have hneg : -(s ⬝ᵥ A (primalDualReconstruction lam A_adj Θ Z s)) = 0 := by
      refine linear_eq_zero_of_quad_le_Icc (hquad_nonneg 0 s) fun t ht1 _ ↦ ?_
      have hs' : 0 ≤ s + t • s := fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have : s j + t * s j = (1 + t) * s j := by ring
        rw [this]
        exact mul_nonneg (by linarith) (hs j)
      have hopt := hmax (Z + t • 0) (s + t • s) (by simpa using hZ_mem) hs'
      rw [partialDualObjective_add_smul C lam Y_Ω hA hΘh Z 0 s s t,
        Matrix.frobeniusInner_zero_left, zero_sub] at hopt
      linarith
    linarith
  exact ⟨hZ_eq, hfeas, hcompl⟩

/-- **Theorem 2, fixed-$\Theta$ Strong Duality & Primal Optimality (zero smuggled KKT binders)**:
whenever $(\bar{\mathcal{Z}}, \bar{s}) \in \mathcal{C}(\Omega) \times \mathbb{R}_{\ge 0}^m$
maximizes `partialDualObjective`
at $\Theta$ (with $C > 0$, $\lambda_k > 0$, $\mathcal{Y}_\Omega \in \mathcal{C}(\Omega)$,
$\Theta_k \succeq 0$), the reconstructed components
$\bar{\mathcal{W}}^{(k)} = \lambda_k (\bar{\mathcal{Z}} + A^*(\bar{s})) \times_k \Theta_k$
automatically satisfy structural feasibility, range feasibility, strong duality, and primal
optimality for fixed $\Theta$. -/
theorem isPrimalOptimal_of_isDualMax {m : Type*} [Fintype m]
    {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    {Ω : Set ((k : Fin K) → Fin (n k))} {Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ}
    (hY : Y_Ω ∈ obsSubspace Ω)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).PosSemidef)
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} (hZ_mem : Z ∈ obsSubspace Ω)
    {s : m → ℝ} (hs : 0 ≤ s)
    (hmax : ∀ (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → 0 ≤ s' →
      partialDualObjective C lam Y_Ω A_adj Θ Z' s' ≤
        partialDualObjective C lam Y_Ω A_adj Θ Z s) :
    IsStructurallyFeasible A (primalDualComponent lam A_adj Θ Z s) ∧
    (∀ k : Fin K,
      LinearMap.range
        (Matrix.modeUnfold k (primalDualComponent lam A_adj Θ Z s k)).toEuclideanLin ≤
        LinearMap.range (Θ k).toEuclideanLin) ∧
    rewrittenPrimalObjective C lam Ω Y_Ω Θ (primalDualComponent lam A_adj Θ Z s) =
      partialDualObjective C lam Y_Ω A_adj Θ Z s ∧
    (∀ W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ,
      IsStructurallyFeasible A W_comp →
      (∀ k : Fin K,
        LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
          LinearMap.range (Θ k).toEuclideanLin) →
      rewrittenPrimalObjective C lam Ω Y_Ω Θ (primalDualComponent lam A_adj Θ Z s) ≤
        rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp) := by
  obtain ⟨hZ_eq, hfeas_bar, hcompl⟩ := kkt_of_isDualMax hC hlam hY hA hΘ hZ_mem hs hmax
  have heq := rewrittenPrimalObjective_primalDualComponent_eq_partialDualObjective
    hC.ne' (fun k ↦ (hlam k).ne') Ω Y_Ω hA (fun k ↦ (hΘ k).isHermitian) hZ_mem s hZ_eq hcompl
  have hrange_bar : ∀ k : Fin K,
      LinearMap.range
        (Matrix.modeUnfold k (primalDualComponent lam A_adj Θ Z s k)).toEuclideanLin ≤
        LinearMap.range (Θ k).toEuclideanLin := fun k ↦ by
    rw [Matrix.range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self (hΘ k).isHermitian,
      modeUnfold_primalDualComponent, stationaryAuxU_def, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.hermitianRangeProj_mul_eq (hΘ k).isHermitian]
  refine ⟨hfeas_bar, hrange_bar, heq, fun W_comp hfeas hrange ↦ ?_⟩
  rw [heq]
  exact partialDualObjective_le_rewrittenPrimalObjective hC hlam Ω Y_Ω hA hΘ
    hfeas hrange hZ_mem hs

/-- **Theorem 2 (, equations (4)–(5), Section 4, lines 220–232)**:
Full minimax-to-primal equivalence over $\Theta \in P^{n_1} \times \cdots \times P^{n_K}$.
If $(\bar{\Theta}, \bar{\mathcal{Z}}, \bar{s})$ is an optimal minimax solution of problem (4)
over $(\prod_{k=1}^K P^{n_k}) \times \mathcal{C}(\Omega) \times \mathbb{R}_{\ge 0}^m$ (with
$n_k > 0$, $C > 0$, $\lambda_k > 0$, $\mathcal{Y}_\Omega \in \mathcal{C}(\Omega)$), then the
reconstructed components $\bar{\mathcal{W}}^{(k)} = \lambda_k (\bar{\mathcal{Z}} + A^*(\bar{s}))
\times_k \bar{\Theta}_k$ with sum tensor
$\bar{\mathcal{W}} = \sum_{k=1}^K \bar{\mathcal{W}}^{(k)}$ (`primalDualReconstruction`, eq. (5))
satisfy:
1. Primal structural feasibility $A(\bar{\mathcal{W}}) \ge 0$ and range feasibility
   $\mathrm{range}(\bar{W}_k^{(k)}) \subseteq \mathrm{range}(\bar{\Theta}_k)$,
2. Zero minimax-primal duality gap:
   $\mathrm{primalObjective}(\bar{\mathcal{W}}) = \mathrm{rewrittenPrimalObjective}(\bar{\Theta},
   \bar{\mathcal{W}}) = G_1(\bar{\Theta}) = \mathrm{partialDualObjective}(\bar{\Theta},
   \bar{\mathcal{Z}}, \bar{s})$,
3. Global optimality of $(\bar{\Theta}, \bar{\mathcal{W}})$ for the rewritten primal problem (3)
   over all $\Theta' \in \prod_k P^{n_k}$ and feasible $\mathcal{W}'$, and
4. Global optimality of $\bar{\mathcal{W}}$ for the primal problem (1) over all structurally
   feasible $\mathcal{W}'$. -/
theorem minimax_primal_dual_equivalence {m : Type*} [Fintype m]
    (hn : ∀ k : Fin K, 0 < n k)
    {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    {Ω : Set ((k : Fin K) → Fin (n k))} {Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ}
    (hY : Y_Ω ∈ obsSubspace Ω)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ_bar : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ_bar : ∀ k : Fin K, IsUnitTracePSD (Θ_bar k))
    {Z_bar : ((k : Fin K) → Fin (n k)) → ℝ} (hZ_bar : Z_bar ∈ obsSubspace Ω)
    {s_bar : m → ℝ} (hs_bar : 0 ≤ s_bar)
    (hinner : ∀ (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → 0 ≤ s' →
      partialDualObjective C lam Y_Ω A_adj Θ_bar Z' s' ≤
        partialDualObjective C lam Y_Ω A_adj Θ_bar Z_bar s_bar)
    (houter : ∀ Θ' : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ,
      (∀ k : Fin K, IsUnitTracePSD (Θ' k)) →
      dualUpperObjectiveG1 C lam Ω Y_Ω A_adj {s : m → ℝ | 0 ≤ s} Θ_bar ≤
        dualUpperObjectiveG1 C lam Ω Y_Ω A_adj {s : m → ℝ | 0 ≤ s} Θ') :
    let W_bar := primalDualComponent lam A_adj Θ_bar Z_bar s_bar
    IsStructurallyFeasible A W_bar ∧
    (∀ k : Fin K,
      LinearMap.range (Matrix.modeUnfold k (W_bar k)).toEuclideanLin ≤
        LinearMap.range (Θ_bar k).toEuclideanLin) ∧
    (∑ k : Fin K, W_bar k) = primalDualReconstruction lam A_adj Θ_bar Z_bar s_bar ∧
    rewrittenPrimalObjective C lam Ω Y_Ω Θ_bar W_bar =
      partialDualObjective C lam Y_Ω A_adj Θ_bar Z_bar s_bar ∧
    primalObjective C lam Ω Y_Ω W_bar =
      partialDualObjective C lam Y_Ω A_adj Θ_bar Z_bar s_bar ∧
    (∀ (Θ' : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
       (W' : Fin K → ((k : Fin K) → Fin (n k)) → ℝ),
      (∀ k : Fin K, IsUnitTracePSD (Θ' k)) →
      IsStructurallyFeasible A W' →
      (∀ k : Fin K,
        LinearMap.range (Matrix.modeUnfold k (W' k)).toEuclideanLin ≤
          LinearMap.range (Θ' k).toEuclideanLin) →
      rewrittenPrimalObjective C lam Ω Y_Ω Θ_bar W_bar ≤
        rewrittenPrimalObjective C lam Ω Y_Ω Θ' W') ∧
    (∀ W' : Fin K → ((k : Fin K) → Fin (n k)) → ℝ,
      IsStructurallyFeasible A W' →
      primalObjective C lam Ω Y_Ω W_bar ≤ primalObjective C lam Ω Y_Ω W') := by
  intro W_bar
  obtain ⟨hfeas_bar, hrange_bar, hrew_eq, _⟩ :=
    isPrimalOptimal_of_isDualMax hC hlam hY hA (fun k ↦ (hΘ_bar k).posSemidef) hZ_bar hs_bar hinner
  have hG1_bar : dualUpperObjectiveG1 C lam Ω Y_Ω A_adj {s : m → ℝ | 0 ≤ s} Θ_bar =
      partialDualObjective C lam Y_Ω A_adj Θ_bar Z_bar s_bar :=
    dualUpperObjectiveG1_eq_of_isMax C lam Ω Y_Ω A_adj {s : m → ℝ | 0 ≤ s} Θ_bar hZ_bar hs_bar
      hinner
  have hrew_opt : ∀ (Θ' : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
      (W' : Fin K → ((k : Fin K) → Fin (n k)) → ℝ),
      (∀ k : Fin K, IsUnitTracePSD (Θ' k)) →
      IsStructurallyFeasible A W' →
      (∀ k : Fin K,
        LinearMap.range (Matrix.modeUnfold k (W' k)).toEuclideanLin ≤
          LinearMap.range (Θ' k).toEuclideanLin) →
      rewrittenPrimalObjective C lam Ω Y_Ω Θ_bar W_bar ≤
        rewrittenPrimalObjective C lam Ω Y_Ω Θ' W' := by
    intro Θ' W' hΘ' hfeas' hrange'
    have hnonempty : ((fun p : (((k : Fin K) → Fin (n k)) → ℝ) × (m → ℝ) ↦
        partialDualObjective C lam Y_Ω A_adj Θ' p.1 p.2) ''
        (obsSubspace Ω ×ˢ {s : m → ℝ | 0 ≤ s})).Nonempty :=
      ⟨_, ⟨(0, 0), ⟨zero_mem_obsSubspace Ω, le_refl (0 : m → ℝ)⟩, rfl⟩⟩
    have hG1_le : dualUpperObjectiveG1 C lam Ω Y_Ω A_adj {s : m → ℝ | 0 ≤ s} Θ' ≤
        rewrittenPrimalObjective C lam Ω Y_Ω Θ' W' := by
      rw [dualUpperObjectiveG1_def]
      refine csSup_le hnonempty ?_
      rintro _ ⟨⟨Z', s'⟩, ⟨hZ', hs'⟩, rfl⟩
      exact partialDualObjective_le_rewrittenPrimalObjective hC hlam Ω Y_Ω hA
        (fun k ↦ (hΘ' k).posSemidef) hfeas' hrange' hZ' hs'
    calc rewrittenPrimalObjective C lam Ω Y_Ω Θ_bar W_bar
        = partialDualObjective C lam Y_Ω A_adj Θ_bar Z_bar s_bar := hrew_eq
      _ = dualUpperObjectiveG1 C lam Ω Y_Ω A_adj {s : m → ℝ | 0 ≤ s} Θ_bar := hG1_bar.symm
      _ ≤ dualUpperObjectiveG1 C lam Ω Y_Ω A_adj {s : m → ℝ | 0 ≤ s} Θ' := houter Θ' hΘ'
      _ ≤ rewrittenPrimalObjective C lam Ω Y_Ω Θ' W' := hG1_le
  have hprimal_le : ∀ W' : Fin K → ((k : Fin K) → Fin (n k)) → ℝ,
      IsStructurallyFeasible A W' →
      rewrittenPrimalObjective C lam Ω Y_Ω Θ_bar W_bar ≤ primalObjective C lam Ω Y_Ω W' := by
    intro W' hfeas'
    obtain ⟨Θ', hΘ', hrange', heq'⟩ :=
      exists_isUnitTracePSD_rewrittenPrimalObjective_eq_primalObjective hn C lam Ω Y_Ω W'
    rw [← heq']
    exact hrew_opt Θ' W' hΘ' hfeas' hrange'
  have hprimal_bar_eq : primalObjective C lam Ω Y_Ω W_bar =
      rewrittenPrimalObjective C lam Ω Y_Ω Θ_bar W_bar :=
    le_antisymm (primalObjective_le_rewrittenPrimalObjective C hlam Ω Y_Ω hΘ_bar W_bar hrange_bar)
      (hprimal_le W_bar hfeas_bar)
  refine ⟨hfeas_bar, hrange_bar, (primalDualReconstruction_def lam A_adj Θ_bar Z_bar s_bar).symm,
    hrew_eq, hprimal_bar_eq.trans hrew_eq, hrew_opt, fun W' hfeas' ↦ ?_⟩
  rw [hprimal_bar_eq]
  exact hprimal_le W' hfeas'

/-- **Theorem 2, KKT Sufficiency Corollary** (,
, Section 4, lines 228–232): conversely, if the KKT conditions
hold for $(\bar{\mathcal{Z}}, \bar{s}) \in \mathcal{C}(\Omega) \times \mathbb{R}_{\ge 0}^m$ at a
fixed $\Theta$, then the reconstructed components $\bar{\mathcal{W}}^{(k)}$ minimize
`rewrittenPrimalObjective` and $(\bar{\mathcal{Z}}, \bar{s})$ maximizes `partialDualObjective`
over $\mathcal{C}(\Omega) \times \mathbb{R}_{\ge 0}^m$. -/
theorem isPrimalDualOptimal_primalDualReconstruction {m : Type*} [Fintype m]
    {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)}
    (hA : IsStructuralAdjoint A A_adj)
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).PosSemidef)
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} (hZ_mem : Z ∈ obsSubspace Ω)
    {s : m → ℝ} (hs : 0 ≤ s)
    (hfeas_bar : IsStructurallyFeasible A (primalDualComponent lam A_adj Θ Z s))
    (hZ_eq : Z = stationaryDualZ C Ω Y_Ω (primalDualComponent lam A_adj Θ Z s))
    (hcompl : s ⬝ᵥ A (primalDualReconstruction lam A_adj Θ Z s) = 0) :
    (∀ W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ,
      IsStructurallyFeasible A W_comp →
      (∀ k : Fin K,
        LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
          LinearMap.range (Θ k).toEuclideanLin) →
      rewrittenPrimalObjective C lam Ω Y_Ω Θ (primalDualComponent lam A_adj Θ Z s) ≤
        rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp) ∧
    (∀ (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → 0 ≤ s' →
      partialDualObjective C lam Y_Ω A_adj Θ Z' s' ≤
        partialDualObjective C lam Y_Ω A_adj Θ Z s) := by
  have heq := rewrittenPrimalObjective_primalDualComponent_eq_partialDualObjective
    hC.ne' (fun k ↦ (hlam k).ne') Ω Y_Ω hA (fun k ↦ (hΘ k).isHermitian) hZ_mem s hZ_eq hcompl
  have hrange_bar : ∀ k : Fin K,
      LinearMap.range
        (Matrix.modeUnfold k (primalDualComponent lam A_adj Θ Z s k)).toEuclideanLin ≤
        LinearMap.range (Θ k).toEuclideanLin := by
    intro k
    rw [Matrix.range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self (hΘ k).isHermitian,
      modeUnfold_primalDualComponent, stationaryAuxU_def, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.hermitianRangeProj_mul_eq (hΘ k).isHermitian]
  refine ⟨fun W_comp hfeas hrange ↦ ?_, fun Z' s' hZ' hs' ↦ ?_⟩
  · rw [heq]
    exact partialDualObjective_le_rewrittenPrimalObjective hC hlam Ω Y_Ω hA hΘ
      hfeas hrange hZ_mem hs
  · rw [← heq]
    exact partialDualObjective_le_rewrittenPrimalObjective hC hlam Ω Y_Ω hA hΘ
      hfeas_bar hrange_bar hZ' hs'

end DualFormulation

end Papers.arxiv_2305_07967
