/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On
   receding-horizon approximation in time-varying optimal control", arXiv:2305.06010 (v1),
   https://arxiv.org/abs/2305.06010. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import PaperLib.Analysis.Matrix.HermitianRayleigh
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Preliminaries on the Riemannian Metric and Matrix Logarithm

Formalizes Section 1 (`Preliminaries`) and the Appendix proofs of
`root.tex`:

- `matLog`: symmetric matrix logarithm on positive definite real matrices via `cfc Real.log`.
- `def:log` (`exp_matLog`, `eq_matLog_of_exp_eq_of_isSymm`): existence and symmetric uniqueness.
- `lemma:logm` (`exp_inv_mul_diagonal_log_mul`, `matLog_unitary_conj_diagonal`): diagonalizable
  logarithm formulas.
- `lemma:log_symmetric` (`matLog_isSymm`): symmetry of `matLog M` for `M.PosDef`.
- `def:Riemannian` (`forstnerDist_eq_sqrt_sum_sq_log_eigenvalues`,
  `charpoly_forstnerMiddle_eq_charpoly_mul_inv`): spectral connection to `YZ⁻¹`.
- `lemma:delta_invariant` (`forstnerDist_eq_frobenius_norm_matLog`):
  `δ(Y, Z) = ‖log(Z^{-1/2} Y Z^{-1/2})‖_F`.
- `lemma:log_norm` (`l2_opNorm_matLog_eq_log`): `‖log(M)‖₂ = log ‖M‖₂` for `1 ≤ M`.
- `lemma:u-v_bound` (`l2_opNorm_sub_le_mul_exp_forstnerDist`):
  `‖Y - Z‖₂ ≤ ‖Z‖₂ (exp(δ(Y, Z)) - 1)` for `Z ≤ Y`.
-/

public section

noncomputable section

open scoped MatrixOrder

namespace Papers.arxiv_2305_06010

open Matrix

section MatrixLog

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real matrix logarithm via continuous functional calculus (`cfc Real.log`).
For `M ∈ 𝕊ⁿ_{++}`, this is the unique symmetric real matrix satisfying `exp (matLog M) = M`. -/
@[expose] def matLog (M : Matrix n n ℝ) : Matrix n n ℝ :=
  cfc Real.log M

/-- Definitional unfolding of `matLog`. -/
lemma matLog_def (M : Matrix n n ℝ) : matLog M = cfc Real.log M := rfl

/-- `Lemma` (`lemma:log_symmetric`, `root.tex:238-240`):
if `M ∈ 𝕊ⁿ_{++}`, then `log(M) ∈ 𝕊ⁿ`. -/
theorem matLog_isSymm {M : Matrix n n ℝ} : (matLog M).IsSymm := by
  rw [matLog_def]
  have hH : (cfc Real.log M).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  simpa only [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial] using hH.eq

/-- Existence part of `Definition` (`def:log`, `root.tex:207-217`):
for `M ∈ 𝕊ⁿ_{++}`, `exp (matLog M) = M`. -/
theorem exp_matLog {M : Matrix n n ℝ} (hM : M.PosDef) :
    NormedSpace.exp (matLog M) = M := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  exact Matrix.PosDef.exp_cfc_log hM

/-- Symmetric uniqueness part of `Definition` (`def:log`, `root.tex:207-217`):
if `L ∈ 𝕊ⁿ` and `exp L = M`, then `L = matLog M`. -/
theorem eq_matLog_of_exp_eq_of_isSymm {L M : Matrix n n ℝ} (hL : L.IsSymm)
    (hexp : NormedSpace.exp L = M) : L = matLog M := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hLH : L.IsHermitian := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hL.eq
  rw [← hexp, matLog_def, Matrix.IsHermitian.cfc_log_exp hLH]

/-- `Lemma` (`lemma:logm`, `root.tex:221-236` & Appendix `root.tex:1840-1848`):
given nonsingular `T` and positive `λ_1, …, λ_n`,
`exp (T⁻¹ diag(log λ_1, …, log λ_n) T) = T⁻¹ diag(λ_1, …, λ_n) T`. -/
theorem exp_inv_mul_diagonal_log_mul {T : Matrix n n ℝ} (hT : IsUnit T)
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    NormedSpace.exp (T⁻¹ * diagonal (fun i ↦ Real.log (d i)) * T) =
      T⁻¹ * diagonal d * T := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [Matrix.exp_conj' T (diagonal (fun i ↦ Real.log (d i))) hT, Matrix.exp_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [← Real.exp_eq_exp_ℝ, Real.exp_log (hd i)]
  · simp [hij]

/-- For an orthogonal matrix `U` (`U ∈ unitaryGroup n ℝ`) and positive `d`,
`matLog (U * diagonal d * Uᴴ) = U * diagonal (log ∘ d) * Uᴴ`. -/
theorem matLog_unitary_conj_diagonal (U : unitaryGroup n ℝ) {d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    matLog ((U : Matrix n n ℝ) * diagonal d * (U : Matrix n n ℝ)ᴴ) =
      (U : Matrix n n ℝ) * diagonal (fun i ↦ Real.log (d i)) * (U : Matrix n n ℝ)ᴴ := by
  have hU_mem := mem_unitaryGroup_iff.mp U.prop
  have hU'_mem := mem_unitaryGroup_iff'.mp U.prop
  have hUh_unit : IsUnit (U : Matrix n n ℝ)ᴴ :=
    ⟨⟨(U : Matrix n n ℝ)ᴴ, U, by simpa [star_eq_conjTranspose] using hU'_mem,
      by simpa [star_eq_conjTranspose] using hU_mem⟩, rfl⟩
  have hUh_inv : ((U : Matrix n n ℝ)ᴴ)⁻¹ = (U : Matrix n n ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simpa [star_eq_conjTranspose] using hU'_mem
  have hL_symm :
      ((U : Matrix n n ℝ) * diagonal (fun i ↦ Real.log (d i)) * (U : Matrix n n ℝ)ᴴ).IsSymm := by
    have hdiagH : (diagonal (fun i ↦ Real.log (d i))).IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hmul :
        ((U : Matrix n n ℝ) * diagonal (fun i ↦ Real.log (d i)) *
          (U : Matrix n n ℝ)ᴴ).IsHermitian := by
      simpa only [conjTranspose_conjTranspose] using
        Matrix.isHermitian_conjTranspose_mul_mul ((U : Matrix n n ℝ)ᴴ) hdiagH
    simpa only [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial] using hmul.eq
  refine (eq_matLog_of_exp_eq_of_isSymm hL_symm ?_).symm
  have hexp := exp_inv_mul_diagonal_log_mul hUh_unit hd
  rwa [hUh_inv] at hexp

end MatrixLog

section SpectralRiemannian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Similarity between the symmetric congruence middle `Z⁻¹/² Y Z⁻¹/²` and `Y Z⁻¹`:
`(forstnerMiddle Z Y).charpoly = (Y * Z⁻¹).charpoly`. -/
theorem charpoly_forstnerMiddle_eq_charpoly_mul_inv {Y Z : Matrix n n ℝ} (hZ : Z.PosDef) :
    (forstnerMiddle Z Y).charpoly = (Y * Z⁻¹).charpoly := by
  have hinv : (CFC.sqrt Z)⁻¹ * (CFC.sqrt Z)⁻¹ = Z⁻¹ := by
    simpa only [forstnerMiddle_def, Matrix.mul_one] using forstnerMiddle_one_right hZ
  rw [forstnerMiddle_def, Matrix.mul_assoc ((CFC.sqrt Z)⁻¹), charpoly_mul_comm,
    Matrix.mul_assoc Y, hinv]

/-- `Definition` (`def:Riemannian`, `\eqref{eq:delta_def}`, `root.tex:197-205`):
for `Y, Z ∈ 𝕊ⁿ_{++}`, `forstnerDist Y Z = √(∑ i, log² λ_i)` where `λ_i` are the positive
eigenvalues of `Z⁻¹/² Y Z⁻¹/²` (equivalently of `YZ⁻¹`). -/
theorem forstnerDist_eq_sqrt_sum_sq_log_eigenvalues {Y Z : Matrix n n ℝ}
    (hY : Y.PosDef) (hZ : Z.PosDef) :
    forstnerDist Y Z = Real.sqrt (∑ i : n,
      (Real.log ((posDef_forstnerMiddle hZ hY).isHermitian.eigenvalues i)) ^ 2) := by
  rw [forstnerDist_comm hY hZ, forstnerDist_def, forstnerDistSq_eq_sum_sq_log_eigenvalues hZ hY]

end SpectralRiemannian

section FrobeniusInvariant

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Frobenius norm dominates the Euclidean `L2Operator` norm: `‖A‖₂ ≤ ‖A‖_F`. -/
theorem l2_opNorm_le_frobenius [DecidableEq n] (A : Matrix m n ℝ) :
    @Norm.norm (Matrix m n ℝ) instL2OpNormedAddCommGroup.toNorm A ≤ ‖A‖ := by
  have hfr_nonneg : 0 ≤ ‖A‖ := norm_nonneg A
  have hfr_sq : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
    have h0 := @norm_sq_eq_re_inner ℝ (Matrix m n ℝ) _ _
      Matrix.frobeniusInnerProductSpace A
    rw [RCLike.re_to_real, Matrix.frobenius_real_inner_eq_sum_mul] at h0
    simpa only [sq] using h0
  rw [Matrix.l2_opNorm_def (𝕜 := ℝ) (m := m) (n := n) A]
  refine ContinuousLinearMap.opNorm_le_bound _ hfr_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfr_nonneg (norm_nonneg x))).mp ?_
  have hAx_sq :
      ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 =
        ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(A *ᵥ x.ofLp) i‖ ^ 2 = _
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hx_sq : ‖x‖ ^ 2 = ∑ j : n, x j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hAx_sq, mul_pow, hfr_sq, hx_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)

/-- `Lemma` (`lemma:delta_invariant`, `\eqref{eq:delta_equality}`, `root.tex:242-247`):
for `Y, Z ∈ 𝕊ⁿ_{++}`, `δ(Y, Z) = ‖log(Z^{-1/2} Y Z^{-1/2})‖_F`. -/
theorem forstnerDist_eq_frobenius_norm_matLog [DecidableEq n] {Y Z : Matrix n n ℝ}
    (hY : Y.PosDef) (hZ : Z.PosDef) :
    forstnerDist Y Z = ‖matLog (forstnerMiddle Z Y)‖ := by
  let M : Matrix n n ℝ := forstnerMiddle Z Y
  have hM : M.PosDef := posDef_forstnerMiddle hZ hY
  have hL_symm : (matLog M).IsSymm := matLog_isSymm
  have hspec_pos : ∀ t ∈ spectrum ℝ M, 0 < t := fun t ht ↦
    hM.isStrictlyPositive.spectrum_pos ht
  have hcont : ContinuousOn Real.log (spectrum ℝ M) :=
    Real.continuousOn_log.mono fun t ht ↦ by
      rw [Set.mem_compl_singleton_iff]; exact (hspec_pos t ht).ne'
  have hL_sq : matLog M * matLog M = cfc (fun t : ℝ ↦ (Real.log t) ^ 2) M := by
    rw [matLog_def, ← cfc_mul Real.log Real.log M hcont hcont]
    refine cfc_congr fun t _ ↦ by rw [sq]
  have hnorm_sq : ‖matLog M‖ ^ 2 = forstnerDistSq Y Z := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, hL_symm.eq, hL_sq, RCLike.re_to_real,
      forstnerDistSq_comm hY hZ, forstnerDistSq_def, RCLike.re_to_real]
  rw [forstnerDist_def, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

end FrobeniusInvariant

section L2OpBounds

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma l2_opNorm_diagonal_of_nonneg {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ‖diagonal d‖ = Finset.univ.sup' Finset.univ_nonempty d := by
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact (hd i₀).trans (Finset.le_sup' d (Finset.mem_univ i₀))
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nonneg (norm_nonneg x))).mp ?_
    have hnorm_lhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal d) x‖ ^ 2 =
        ∑ i : n, (d i * x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖((diagonal d) *ᵥ x.ofLp) i‖ ^ 2 = (d i * x i) ^ 2
      simp [Matrix.mulVec_diagonal, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_rhs : (S * ‖x‖) ^ 2 = S ^ 2 * ∑ i : n, ‖x i‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
    rw [hnorm_lhs, hnorm_rhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : d i ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (hd i) (Finset.le_sup' d (Finset.mem_univ i)) 2
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
  · have hle := Matrix.norm_apply_le_l2_opNorm (diagonal d) i i
    simpa only [diagonal_apply_eq, Real.norm_eq_abs, abs_of_nonneg (hd i)] using hle

omit [Nonempty n] in
private lemma one_le_eigenvalues_of_one_le {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (hle : (1 : Matrix n n ℝ) ≤ M) (i : n) :
    1 ≤ hM.eigenvalues i := by
  have hpsd : (M - 1).PosSemidef := Matrix.le_iff.mp hle
  let v : EuclideanSpace ℝ n := hM.eigenvectorBasis i
  have h1 : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.norm_eq_one i
  have h2 : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = 1 := by rw [← h2, h1, one_pow]
  have heig : hM.eigenvalues i = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
    simpa [v, star_trivial, RCLike.re_to_real] using hM.eigenvalues_eq i
  have hquad := hpsd.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial] at hquad
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← heig, hnorm_sq, sub_nonneg] at hquad
  exact hquad

/-- `Lemma` (`lemma:log_norm`, `root.tex:249-254` & Appendix `root.tex:1882-1897`):
if `M ∈ 𝕊ⁿ_{++}` with `1 ≤ M` (i.e., `λ_min(M) ≥ 1`), then `‖log(M)‖₂ = log ‖M‖₂`. -/
theorem l2_opNorm_matLog_eq_log {M : Matrix n n ℝ} (hM : M.PosDef)
    (hle : (1 : Matrix n n ℝ) ≤ M) :
    ‖matLog M‖ = Real.log ‖M‖ := by
  let d : n → ℝ := hM.isHermitian.eigenvalues
  have hd_ge_one : ∀ i, 1 ≤ d i := one_le_eigenvalues_of_one_le hM.isHermitian hle
  have hd_pos : ∀ i, 0 < d i := fun i ↦ zero_lt_one.trans_le (hd_ge_one i)
  have hspec :
      M = (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * diagonal d *
        (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    simpa [d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hlog :
      matLog M = (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
        diagonal (fun i ↦ Real.log (d i)) *
        (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    conv_lhs => rw [hspec]
    exact matLog_unitary_conj_diagonal hM.isHermitian.eigenvectorUnitary hd_pos
  have hnorm_M : ‖M‖ = ‖diagonal d‖ := by
    conv_lhs => rw [hspec]
    exact l2_opNorm_unitary_conj hM.isHermitian.eigenvectorUnitary (diagonal d)
  have hnorm_log : ‖matLog M‖ = ‖diagonal (fun i ↦ Real.log (d i))‖ := by
    rw [hlog]
    exact l2_opNorm_unitary_conj hM.isHermitian.eigenvectorUnitary
      (diagonal (fun i ↦ Real.log (d i)))
  rw [hnorm_M, hnorm_log]
  have hlog_nn : ∀ i, 0 ≤ Real.log (d i) := fun i ↦ Real.log_nonneg (hd_ge_one i)
  rw [l2_opNorm_diagonal_of_nonneg (fun i ↦ (hd_pos i).le),
    l2_opNorm_diagonal_of_nonneg hlog_nn]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    exact Real.log_le_log (hd_pos i) (Finset.le_sup' d (Finset.mem_univ i))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    rw [hi]
    exact Finset.le_sup' (fun j ↦ Real.log (d j)) (Finset.mem_univ i)

/-- `Lemma` (`lemma:u-v_bound`, `root.tex:256-262` & Appendix `root.tex:1899-1926`):
for `Y, Z ∈ 𝕊ⁿ_{++}` with `Z ≤ Y` (`Y ⪰ Z`), `‖Y - Z‖₂ ≤ ‖Z‖₂ (exp(δ(Y, Z)) - 1)`. -/
theorem l2_opNorm_sub_le_mul_exp_forstnerDist {Y Z : Matrix n n ℝ}
    (hY : Y.PosDef) (hZ : Z.PosDef) (hZY : Z ≤ Y) :
    ‖Y - Z‖ ≤ ‖Z‖ * (Real.exp (forstnerDist Y Z) - 1) := by
  let M : Matrix n n ℝ := forstnerMiddle Z Y
  have hM : M.PosDef := posDef_forstnerMiddle hZ hY
  have hZ_sqrt_herm : (CFC.sqrt Z).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)).isHermitian
  have hZ_inv_herm : ((CFC.sqrt Z)⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hZ_sqrt_herm.eq]
  have hZ_sqrt_unit : IsUnit (CFC.sqrt Z) :=
    hZ.isStrictlyPositive.isUnit_cfcSqrt Z
  have hZ_mul_inv : CFC.sqrt Z * (CFC.sqrt Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ_sqrt_unit)
  have hZ_inv_mul : (CFC.sqrt Z)⁻¹ * CFC.sqrt Z = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ_sqrt_unit)
  have hM_ge_one : (1 : Matrix n n ℝ) ≤ M := by
    have hsub_psd : (Y - Z).PosSemidef := Matrix.le_iff.mp hZY
    have hconj_psd : ((CFC.sqrt Z)⁻¹ * (Y - Z) * (CFC.sqrt Z)⁻¹).PosSemidef := by
      simpa only [hZ_inv_herm.eq] using hsub_psd.conjTranspose_mul_mul_same (CFC.sqrt Z)⁻¹
    have hmid_sub : (CFC.sqrt Z)⁻¹ * (Y - Z) * (CFC.sqrt Z)⁻¹ = M - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← forstnerMiddle_def]
      congr 1
      simpa only [forstnerMiddle_def] using forstnerMiddle_self hZ
    rw [Matrix.le_iff, ← hmid_sub]
    exact hconj_psd
  have hYZ_eq : Y - Z = CFC.sqrt Z * (M - 1) * CFC.sqrt Z := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg]
    congr 1
    simp only [M, forstnerMiddle_def, Matrix.mul_assoc, hZ_inv_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hZ_mul_inv, Matrix.one_mul]
  have hsqrt_norm_sq : ‖CFC.sqrt Z‖ * ‖CFC.sqrt Z‖ = ‖Z‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self (CFC.sqrt Z), hZ_sqrt_herm.eq,
      CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg]
  have hnorm_sub_le : ‖Y - Z‖ ≤ ‖Z‖ * ‖M - 1‖ := by
    calc ‖Y - Z‖ = ‖CFC.sqrt Z * (M - 1) * CFC.sqrt Z‖ := by rw [hYZ_eq]
      _ ≤ ‖CFC.sqrt Z * (M - 1)‖ * ‖CFC.sqrt Z‖ := norm_mul_le _ _
      _ ≤ (‖CFC.sqrt Z‖ * ‖M - 1‖) * ‖CFC.sqrt Z‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖CFC.sqrt Z‖ * ‖CFC.sqrt Z‖) * ‖M - 1‖ := by ring
      _ = ‖Z‖ * ‖M - 1‖ := by rw [hsqrt_norm_sq]
  let d : n → ℝ := hM.isHermitian.eigenvalues
  have hd_ge_one : ∀ i, 1 ≤ d i := one_le_eigenvalues_of_one_le hM.isHermitian hM_ge_one
  have hspec :
      M = (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * diagonal d *
        (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    simpa [d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hM_sub_spec :
      M - 1 = (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
        diagonal (fun i ↦ d i - 1) *
        (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    have hUU :
        (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * (1 : Matrix n n ℝ) *
          (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ = 1 := by
      rw [Matrix.mul_one]
      simpa [star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
    calc M - 1 =
          (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * diagonal d *
            (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ -
          (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * (1 : Matrix n n ℝ) *
            (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
          conv_lhs => rw [hspec, ← hUU]
      _ = (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * (diagonal d - 1) *
            (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hnorm_M : ‖M‖ = Finset.univ.sup' Finset.univ_nonempty d := by
    conv_lhs => rw [hspec]
    rw [l2_opNorm_unitary_conj hM.isHermitian.eigenvectorUnitary]
    exact l2_opNorm_diagonal_of_nonneg fun i ↦ (zero_lt_one.trans_le (hd_ge_one i)).le
  have hnorm_M_sub : ‖M - 1‖ = ‖M‖ - 1 := by
    rw [hM_sub_spec, l2_opNorm_unitary_conj hM.isHermitian.eigenvectorUnitary,
      l2_opNorm_diagonal_of_nonneg fun i ↦ sub_nonneg.mpr (hd_ge_one i), hnorm_M]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      exact sub_le_sub_right (Finset.le_sup' d (Finset.mem_univ i)) 1
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
      rw [hi]
      exact Finset.le_sup' (fun j ↦ d j - 1) (Finset.mem_univ i)
  have hM_norm_ge_one : 1 ≤ ‖M‖ := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    rw [hnorm_M]
    exact (hd_ge_one i₀).trans (Finset.le_sup' d (Finset.mem_univ i₀))
  have hM_norm_pos : 0 < ‖M‖ := zero_lt_one.trans_le hM_norm_ge_one
  have hlog_le : ‖matLog M‖ ≤ forstnerDist Y Z := by
    rw [forstnerDist_eq_frobenius_norm_matLog hY hZ]
    exact l2_opNorm_le_frobenius (matLog M)
  have hexp_bound : ‖M - 1‖ ≤ Real.exp (forstnerDist Y Z) - 1 := by
    rw [hnorm_M_sub, ← Real.exp_log hM_norm_pos, ← l2_opNorm_matLog_eq_log hM hM_ge_one]
    exact sub_le_sub_right (Real.exp_le_exp.mpr hlog_le) 1
  exact hnorm_sub_le.trans (mul_le_mul_of_nonneg_left hexp_bound (norm_nonneg Z))

/-- Quadratic-form difference bound for real symmetric matrices under `L2Operator` norm:
`|x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ x)| ≤ (x ⬝ᵥ x) * ‖A - B‖`. -/
theorem abs_dotProduct_sub_le_l2_opNorm {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (x : n → ℝ) :
    |x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ x)| ≤ (x ⬝ᵥ x) * ‖A - B‖ := by
  have hAB : (A - B).IsSymm := hA.sub hB
  have hABH : (A - B).IsHermitian := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hAB.eq
  have hsub : x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ ((A - B) *ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub]
  rw [hsub]
  have h1 := hABH.minEigenvalue_mul_dotProduct_le x
  have h2 := hABH.dotProduct_le_maxEigenvalue_mul x
  have hnorm : ‖A - B‖ = max |hABH.minEigenvalue| |hABH.maxEigenvalue| :=
    hABH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue
  have hmin_le : -‖A - B‖ ≤ hABH.minEigenvalue := by
    rw [hnorm]
    linarith [neg_abs_le hABH.minEigenvalue, le_max_left |hABH.minEigenvalue| |hABH.maxEigenvalue|]
  have hmax_le : hABH.maxEigenvalue ≤ ‖A - B‖ := by
    rw [hnorm]
    exact (le_abs_self _).trans (le_max_right _ _)
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  rw [abs_le]
  constructor <;> nlinarith

end L2OpBounds

end Papers.arxiv_2305_06010
