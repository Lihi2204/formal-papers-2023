module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2305_13184.ComplexMomentJacobian
public import Papers.arxiv_2305_13184.EigenvalueJacobian
public import Papers.arxiv_2305_13184.LanczosReconstruction
public import Papers.arxiv_2305_13184.MeasureModel

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Joint Eigenvalue Density of the Non-Hermitian $\beta$-Ensemble

Formalization of the main theorem (Theorem 1.1, Eqs. (1.4)–(1.6), rationality of $g$, and
phase-rotation invariance) and Section 4 of Francesco Mezzadri and Henry Taylor,
*A matrix model of a non-Hermitian $\beta$-ensemble* (`arXiv:2305.13184v2`). Single-eigenvalue
$O(|\lambda_k|^4)$ asymptotics are formalized in
`Papers.«arxiv-2305.13184».SpectralAsymptotics`.

## Main declarations
- **Spectral exponent, Schur bound, erratum witness, and rationality**:
  `specExponent`, `frobeniusNormSq_reconstructTridiag_sub`, `contDiffOn_specExponent`,
  `neg_half_sum_norm_sq_le_specExponent`, `schur_reconstructTridiag`,
  `neg_half_nat_le_specExponent`, `specExponent_neg_witness`, `specComplexCoords`,
  `specRealCoords`, `exists_mvPolynomial_div_reconstructTridiag_fst`,
  `exists_mvPolynomial_div_reconstructTridiag_snd`, `exists_mvPolynomial_div_specExponent`.
- **Eigenvalue-eigenvector factor, joint density, and pushforward laws**:
  `eigenvalueEigenvectorFactor`, `eigenvalueEigenvectorFactor_eq_polar`,
  `measurable_eigenvalueEigenvectorFactor`, `eigenvalueJointDensity`,
  `measurable_eigenvalueJointDensity`, `lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity`,
  `lintegral_eigenvalueJointDensity_eq_one`,
  `isProbabilityMeasure_withDensity_eigenvalueJointDensity`, `eigenvalueJointDensity_perm`,
  `isOpen_image_specToTriPacked_chamber`, `orderedEigenvalues`, `measurable_orderedEigenvalues`,
  `orderedEigenvalues_reconstructTridiag`, `ae_charpoly_orderedEigenvalues`,
  `map_orderedEigenvalues_tridiagBetaMeasure`, `symmetrized_map_orderedEigenvalues_eq_withDensity`.
- **Phase-rotation invariance**: `specExponent_exp_I_mul`,
  `eigenvalueEigenvectorFactor_exp_I_mul`, `eigenvalueJointDensity_exp_I_mul`.

## Source correspondence
Formalizes Theorem 1.1 (Eqs. (1.4)–(1.6)) and Sec. 4 of `betaEnsembles_revised.tex`,
establishing: (1) the unshifted `specExponent` convention (omitting the $+(n-1)/2$ shift of v2
Eq. (4.4) so that `tridiagNormConst` matches $Z_\beta$ in Eq. (4.1) without an $e^{(n-1)/2}$
factor), satisfying $2\,\mathrm{specExponent} = \|N\|_{\mathrm{F}}^2 - (n - 1) \ge -(n - 1)$
(`schur_reconstructTridiag`, `neg_half_nat_le_specExponent`);
(2) the repaired $r_n = 1 - \sum_{k=1}^{n-1} r_k$ and polar exponent $\beta/2 - 2$ on $|r_n|$
(`eigenvalueEigenvectorFactor_eq_polar`); and (3) the $((m + 1)!)^{-1}$ Weyl-chamber factor
(`lintegral_eigenvalueJointDensity_eq_one`).
-/

public section
noncomputable section
namespace Papers.arxiv_2305_13184

open Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Polynomial

/-! ### Spectral exponent, Frobenius norm, Schur decomposition, and erratum witness -/

/-- Spectral exponent `g(λ, r)` governing the non-Gaussian coupling in the β-ensemble. -/
def specExponent (m : ℕ) (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ i : Fin (m + 1), ‖(reconstructTridiag r' lam).1 i‖ ^ 2) +
    (∑ j : Fin m, ‖(reconstructTridiag r' lam).2 j‖ ^ 2) - ∑ i : Fin (m + 1), ‖lam i‖ ^ 2)

/-- Definitional expression for `specExponent`. -/
theorem specExponent_def (m : ℕ) (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    specExponent m r' lam =
      (1 / 2 : ℝ) * ((∑ i : Fin (m + 1), ‖(reconstructTridiag r' lam).1 i‖ ^ 2) +
        (∑ j : Fin m, ‖(reconstructTridiag r' lam).2 j‖ ^ 2) -
        ∑ i : Fin (m + 1), ‖lam i‖ ^ 2) := by rfl

/-- Frobenius norm decomposition `‖T‖_F^2 - m = ∑ i, ‖λ_i‖^2 + 2 * specExponent m r' lam`. -/
theorem frobeniusNormSq_reconstructTridiag_sub (m : ℕ) (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    let ab := reconstructTridiag r' lam
    ‖tridiagMat ab.1 ab.2‖ ^ 2 - (m : ℝ) =
      (∑ i : Fin (m + 1), ‖lam i‖ ^ 2) + 2 * specExponent m r' lam := by
  dsimp only; rw [frobeniusNormSq_tridiagMat, specExponent_def]; ring

private lemma contDiff_norm_sq_complex : ContDiff ℝ ⊤ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 :=
    funext fun z ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  exact heq ▸ (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

/-- Real-analytic (`ContDiffOn ℝ ⊤`) regularity of `specExponent` on `hankelNonzeroDomain m`. -/
theorem contDiffOn_specExponent (m : ℕ) :
    ContDiffOn ℝ ⊤ (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ specExponent m p.1 p.2)
      (hankelNonzeroDomain m) := by
  simp_rw [specExponent_def]
  have hrec := contDiffOn_reconstructTridiag_real m
  have ha := ContDiffOn.sum (s := Finset.univ) fun i _ ↦ contDiff_norm_sq_complex.comp_contDiffOn
    ((((ContinuousLinearMap.proj i : (Fin (m + 1) → ℂ) →L[ℝ] ℂ).contDiff).comp
      contDiff_fst).comp_contDiffOn hrec)
  have hb := ContDiffOn.sum (s := Finset.univ) fun j _ ↦ contDiff_norm_sq_complex.comp_contDiffOn
    ((((ContinuousLinearMap.proj j : (Fin m → ℂ) →L[ℝ] ℂ).contDiff).comp
      contDiff_snd).comp_contDiffOn hrec)
  have hl : ContDiffOn ℝ ⊤
      (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ ∑ i : Fin (m + 1), ‖p.2 i‖ ^ 2)
      (hankelNonzeroDomain m) :=
    (ContDiff.sum fun i _ ↦ contDiff_norm_sq_complex.comp
      (((ContinuousLinearMap.proj i : (Fin (m + 1) → ℂ) →L[ℝ] ℂ).contDiff).comp
        contDiff_snd)).contDiffOn
  exact contDiffOn_const.mul ((ha.add hb).sub hl)

/-- Unconditional lower bound `-(1 / 2) * ∑ i, ‖lam i‖^2 ≤ specExponent m r' lam`. -/
theorem neg_half_sum_norm_sq_le_specExponent (m : ℕ) (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    -(1 / 2 : ℝ) * (∑ i : Fin (m + 1), ‖lam i‖ ^ 2) ≤ specExponent m r' lam := by
  rw [specExponent_def]
  linarith [Fintype.sum_nonneg fun i ↦ sq_nonneg ‖(reconstructTridiag r' lam).1 i‖,
    Fintype.sum_nonneg fun j ↦ sq_nonneg ‖(reconstructTridiag r' lam).2 j‖]

/-- Schur decomposition of `tridiagMat ab.1 ab.2` on `hankelNonzeroDomain m`: there exist unitary
`Q ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ` and strictly upper-triangular `N` with
`tridiagMat ab.1 ab.2 = Q * (diagonal lam + N) * Qᴴ` and
`2 * specExponent m r' lam = ‖N‖ ^ 2 - m`. -/
theorem schur_reconstructTridiag {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) :
    let ab := reconstructTridiag r' lam
    ∃ Q ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ, ∃ N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      (∀ i j : Fin (m + 1), j ≤ i → N i j = 0) ∧
        tridiagMat ab.1 ab.2 = Q * (Matrix.diagonal lam + N) * Qᴴ ∧
        2 * specExponent m r' lam = ‖N‖ ^ 2 - (m : ℝ) := by
  dsimp only; obtain ⟨_, _, R, hR, _, hT⟩ := reconstructTridiag_spec hp
  let f : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun k ↦ WithLp.toLp 2 (fun i ↦ R i k)
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) = Fintype.card (Fin (m + 1)) := by
    simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i k ↦ (b k).ofLp i
  have hQ2 : Qᴴ * Q = 1 := by
    ext r s; rw [Matrix.mul_apply]
    have hin : ⟪b r, b s⟫_ℂ = ∑ i : Fin (m + 1), star (Q i r) * Q i s := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [show (∑ i : Fin (m + 1), Qᴴ r i * Q i s) = ∑ i : Fin (m + 1), star (Q i r) * Q i s
      from rfl, ← hin, orthonormal_iff_ite.mp b.orthonormal r s, Matrix.one_apply]
  have hQ1 : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ2
  have hQmem : Q ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr hQ1
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qᴴ * R
  have hQU : Q * U = R := by dsimp [U]; rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]
  have hU_tri : U.IsUpperTriangular := fun j i hij ↦ by
    have horth := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard f hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
    change ∑ r : Fin (m + 1), star (Q r j) * R r i = 0; simpa [Q, f, mul_comm] using horth
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hR.1.ne_zero (by rw [← hQU, Matrix.det_mul, h0, mul_zero])
  let _ : Invertible U := U.invertibleOfIsUnitDet hU_unit
  have hUinv_tri : U⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hU_tri
  have hD_tri : (Matrix.diagonal lam).IsUpperTriangular := fun _ _ h ↦
    Matrix.diagonal_apply_ne _ (ne_of_gt h)
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * Matrix.diagonal lam * U⁻¹
  have hS_tri : S.IsUpperTriangular := (hU_tri.mul hD_tri).mul hUinv_tri
  have hS_diag : ∀ i : Fin (m + 1), S i i = lam i := fun i ↦ by
    have hUU := Matrix.inv_apply_diag_mul_of_isUpperTriangular hU_tri i; dsimp [S]
    rw [Matrix.mul_apply_diag_of_isUpperTriangular (hU_tri.mul hD_tri) hUinv_tri i,
      Matrix.mul_apply_diag_of_isUpperTriangular hU_tri hD_tri i, Matrix.diagonal_apply_eq]
    linear_combination lam i * hUU
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := S - Matrix.diagonal lam
  have hN_strict : ∀ i j : Fin (m + 1), j ≤ i → N i j = 0 := fun i j hij ↦ by
    rcases hij.eq_or_lt with rfl | hlt
    · simp [N, hS_diag]
    · simp [N, hS_tri hlt, hlt.ne']
  have hR_inv : R⁻¹ = U⁻¹ * Qᴴ := Matrix.inv_eq_right_inv <| by
    rw [← hQU, Matrix.mul_assoc, ← Matrix.mul_assoc U U⁻¹ _,
      Matrix.mul_nonsing_inv _ hU_unit, Matrix.one_mul, hQ1]
  have hT_schur : tridiagMat (reconstructTridiag r' lam).1 (reconstructTridiag r' lam).2 =
      Q * (Matrix.diagonal lam + N) * Qᴴ := by
    rw [add_sub_cancel, hT, hR_inv, ← hQU]; simp only [S, Matrix.mul_assoc]
  have hfrob_SN : ‖Matrix.diagonal lam + N‖ ^ 2 =
      (∑ i : Fin (m + 1), ‖lam i‖ ^ 2) + ‖N‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.normSq_eq_norm_sq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∀ j, ‖(Matrix.diagonal lam + N) i j‖ ^ 2 =
        (if i = j then ‖lam i‖ ^ 2 else 0) + ‖N i j‖ ^ 2 := fun j ↦ by
      by_cases hij : i = j
      · subst hij; simp [hN_strict i i le_rfl]
      · simp [hij]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
  refine ⟨Q, hQmem, N, hN_strict, hT_schur, ?_⟩
  have hQinv_mem : Qᴴ ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact hQ2)
  have hconj : ‖Q * (Matrix.diagonal lam + N) * Qᴴ‖ ^ 2 =
      ‖Matrix.diagonal lam + N‖ ^ 2 := by
    have hc := Matrix.frobenius_norm_sq_conj_unitary Qᴴ (Matrix.diagonal lam + N) hQinv_mem
    rwa [Matrix.conjTranspose_conjTranspose] at hc
  have hf1 := frobeniusNormSq_reconstructTridiag_sub m r' lam; dsimp only at hf1
  rw [hT_schur, hconj, hfrob_SN] at hf1; linarith

/-- Sharp Schur lower bound `-(m : ℝ) / 2 ≤ specExponent m r' lam` on `hankelNonzeroDomain m`. -/
theorem neg_half_nat_le_specExponent {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) : -(m : ℝ) / 2 ≤ specExponent m r' lam := by
  obtain ⟨_, _, N, _, _, hspec⟩ := schur_reconstructTridiag hp
  have hnn : 0 ≤ ‖N‖ ^ 2 := sq_nonneg _
  linarith

/-- Explicit `m = 1` (`n = 2`) witness showing that the unshifted `specExponent` (without the
`+(n - 1) / 2` shift of `betaEnsembles_revised.tex` Eq. (4.4)) takes the negative value
`-16 / 81 < 0` at `r' = fun _ ↦ 1 / 3` and `lam = ![1, 0]`. -/
theorem specExponent_neg_witness :
    let r' : Fin 1 → ℂ := fun _ ↦ 1 / 3
    let lam : Fin 2 → ℂ := ![1, 0]
    (r', lam) ∈ hankelNonzeroDomain 1 ∧
      specExponent 1 r' lam = -16 / 81 ∧ specExponent 1 r' lam < 0 := by
  intro r' lam
  have hr0 : fullWeightsC r' 0 = 1 / 3 := by rw [← Fin.castSucc_zero, fullWeightsC_castSucc]
  have hr1 : fullWeightsC r' 1 = 2 / 3 := by
    change fullWeightsC r' (Fin.last 1) = 2 / 3
    rw [fullWeightsC_last, Fin.sum_univ_one]; dsimp only [r']; norm_num
  have hmem : (r', lam) ∈ hankelNonzeroDomain 1 := by
    refine (mem_hankelNonzeroDomain_iff _).mpr ⟨fun i j hij ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [lam]
    · fin_cases k <;> [change fullWeightsC r' 0 ≠ 0; change fullWeightsC r' 1 ≠ 0] <;>
        [rw [hr0]; rw [hr1]] <;> norm_num
    · fin_cases k
      · change hankelDet lam (fullWeightsC r') 1 ≠ 0
        rw [hankelDet_one, sum_fullWeightsC]; exact one_ne_zero
      · change hankelDet lam (fullWeightsC r') 2 ≠ 0
        rw [hankelDet_full_eq_vandermonde_sq_mul_prod, Matrix.det_fin_two, Fin.prod_univ_two,
          hr0, hr1]; simp [lam]
  have ha0 : lanczosA (fullWeightsC r') lam 0 = 1 / 3 := by
    rw [lanczosA_def, Fin.sum_univ_two, lanczosRow_zero, lanczosCol_zero, hr0, hr1]; norm_num [lam]
  have hb0 : lanczosB (fullWeightsC r') lam 0 = 2 / 9 := by
    rw [lanczosB_def, Fin.sum_univ_two, lanczosRow_one, lanczosRow_one, lanczosCol_zero,
      hr0, hr1, ha0]; norm_num [lam]
  have ha1 : lanczosA (fullWeightsC r') lam 1 = 2 / 3 := by
    rw [lanczosA_def, Fin.sum_univ_two, lanczosRow_one, lanczosRow_one, lanczosCol_one,
      lanczosCol_one, hr0, hr1, ha0, hb0]; norm_num [lam]
  have hval : specExponent 1 r' lam = -16 / 81 := by
    rw [specExponent_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two,
      show (reconstructTridiag r' lam).1 0 = 2 / 3 from ha1,
      show (reconstructTridiag r' lam).1 1 = 1 / 3 from ha0,
      show (reconstructTridiag r' lam).2 0 = 2 / 9 from hb0]; norm_num [lam]
  exact ⟨hmem, hval, by linarith⟩

/-! ### Algebraic rationality of Lanczos reconstruction and spectral exponent -/

/-- Canonical complex coordinate tuple `Fin m ⊕ Fin (m + 1) → ℂ` combining `p.1` and `p.2`. -/
def specComplexCoords (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) :
    Fin m ⊕ Fin (m + 1) → ℂ := Sum.elim p.1 p.2

/-- Definitional expression for `specComplexCoords`. -/
theorem specComplexCoords_def (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) :
    specComplexCoords m p = Sum.elim p.1 p.2 := by rfl

@[simp] theorem specComplexCoords_inl (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) (j : Fin m) :
    specComplexCoords m p (Sum.inl j) = p.1 j := by rfl

@[simp] theorem specComplexCoords_inr (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ))
    (i : Fin (m + 1)) : specComplexCoords m p (Sum.inr i) = p.2 i := by rfl

/-- Canonical real coordinate tuple collecting real and imaginary parts of `specComplexCoords`. -/
def specRealCoords (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) :
    (Fin m ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin (m + 1)) → ℝ :=
  Sum.elim (fun k ↦ (specComplexCoords m p k).re) (fun k ↦ (specComplexCoords m p k).im)

/-- Definitional expression for `specRealCoords`. -/
theorem specRealCoords_def (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) :
    specRealCoords m p = Sum.elim (fun k ↦ (specComplexCoords m p k).re)
      (fun k ↦ (specComplexCoords m p k).im) := by rfl

@[simp] theorem specRealCoords_inl (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ))
    (k : Fin m ⊕ Fin (m + 1)) :
    specRealCoords m p (Sum.inl k) = (specComplexCoords m p k).re := by rfl

@[simp] theorem specRealCoords_inr (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ))
    (k : Fin m ⊕ Fin (m + 1)) :
    specRealCoords m p (Sum.inr k) = (specComplexCoords m p k).im := by rfl

private def IsMvRatOn {σ K : Type*} [Field K] (m : ℕ)
    (coords : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → σ → K)
    (f : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → K) : Prop :=
  ∃ P Q : MvPolynomial σ K, (∀ p ∈ hankelNonzeroDomain m, MvPolynomial.eval (coords p) Q ≠ 0) ∧
    ∀ p ∈ hankelNonzeroDomain m,
      f p = MvPolynomial.eval (coords p) P / MvPolynomial.eval (coords p) Q

section MvRat
variable {σ K : Type*} [Field K] {m : ℕ} {coords : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → σ → K}
  {f g : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → K}

private lemma isMvRatOn_const (m : ℕ) (coords : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → σ → K)
    (c : K) : IsMvRatOn m coords (fun _ ↦ c) :=
  ⟨MvPolynomial.C c, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma isMvRatOn_var (m : ℕ) (coords : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → σ → K) (s : σ) :
    IsMvRatOn m coords (fun p ↦ coords p s) :=
  ⟨MvPolynomial.X s, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma isMvRatOn_add (hf : IsMvRatOn m coords f) (hg : IsMvRatOn m coords g) :
    IsMvRatOn m coords (fun p ↦ f p + g p) := by
  obtain ⟨P₁, Q₁, hQ₁, hf⟩ := hf; obtain ⟨P₂, Q₂, hQ₂, hg⟩ := hg
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
    fun p hp ↦ by rw [map_mul]; exact mul_ne_zero (hQ₁ p hp) (hQ₂ p hp), fun p hp ↦ ?_⟩
  dsimp only; rw [hf p hp, hg p hp, div_add_div _ _ (hQ₁ p hp) (hQ₂ p hp)]; simp; ring

private lemma isMvRatOn_mul (hf : IsMvRatOn m coords f) (hg : IsMvRatOn m coords g) :
    IsMvRatOn m coords (fun p ↦ f p * g p) := by
  obtain ⟨P₁, Q₁, hQ₁, hf⟩ := hf; obtain ⟨P₂, Q₂, hQ₂, hg⟩ := hg
  refine ⟨P₁ * P₂, Q₁ * Q₂,
    fun p hp ↦ by rw [map_mul]; exact mul_ne_zero (hQ₁ p hp) (hQ₂ p hp),
    fun p hp ↦ by dsimp only; rw [hf p hp, hg p hp, div_mul_div_comm]; simp⟩

private lemma isMvRatOn_sub (hf : IsMvRatOn m coords f) (hg : IsMvRatOn m coords g) :
    IsMvRatOn m coords (fun p ↦ f p - g p) := by
  rw [show (fun p ↦ f p - g p) = fun p ↦ f p + (-1 : K) * g p from funext fun _ ↦ by ring]
  exact isMvRatOn_add hf (isMvRatOn_mul (isMvRatOn_const m coords (-1)) hg)

private lemma isMvRatOn_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin m → ℂ) × (Fin (m + 1) → ℂ) → K} (hF : ∀ x ∈ s, IsMvRatOn m coords (F x)) :
    IsMvRatOn m coords (fun p ↦ ∑ x ∈ s, F x p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMvRatOn_const m coords 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isMvRatOn_add (hF a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

private lemma isMvRatOn_inv (hf : IsMvRatOn m coords f)
    (hne : ∀ p ∈ hankelNonzeroDomain m, f p ≠ 0) : IsMvRatOn m coords (fun p ↦ (f p)⁻¹) := by
  obtain ⟨P, Q, _, hf⟩ := hf
  exact ⟨Q, P, fun p hp hP0 ↦ hne p hp (by rw [hf p hp, hP0, zero_div]),
    fun p hp ↦ by dsimp only; rw [hf p hp, inv_div]⟩
end MvRat

private lemma isMvRatOn_lanczosA {m n : ℕ}
    (hr : ∀ k, IsMvRatOn m (specComplexCoords m) (fun p ↦ lanczosRow (fullWeightsC p.1) p.2 n k))
    (hc : ∀ k, IsMvRatOn m (specComplexCoords m)
      (fun p ↦ lanczosCol (fullWeightsC p.1) p.2 n k)) :
    IsMvRatOn m (specComplexCoords m) (fun p ↦ lanczosA (fullWeightsC p.1) p.2 n) := by
  simp_rw [lanczosA_def]
  exact isMvRatOn_sum Finset.univ fun k _ ↦
    isMvRatOn_mul (isMvRatOn_mul (hr k) (isMvRatOn_var m _ (Sum.inr k))) (hc k)

private lemma isMvRatOn_lanczosB {m n : ℕ}
    (hr1 : ∀ k, IsMvRatOn m (specComplexCoords m)
      (fun p ↦ lanczosRow (fullWeightsC p.1) p.2 (n + 1) k))
    (hc : ∀ k, IsMvRatOn m (specComplexCoords m)
      (fun p ↦ lanczosCol (fullWeightsC p.1) p.2 n k)) :
    IsMvRatOn m (specComplexCoords m) (fun p ↦ lanczosB (fullWeightsC p.1) p.2 n) := by
  simp_rw [lanczosB_def]
  exact isMvRatOn_sum Finset.univ fun k _ ↦
    isMvRatOn_mul (isMvRatOn_mul (hr1 k) (isMvRatOn_var m _ (Sum.inr k))) (hc k)

private lemma lanczosB_ne_zero_of_mem {m t : ℕ} (ht : t < m)
    {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)} (hp : p ∈ hankelNonzeroDomain m) :
    lanczosB (fullWeightsC p.1) p.2 t ≠ 0 := by
  have hj := (reconstructTridiag_spec hp).1 ⟨m - 1 - t, by omega⟩
  rwa [reconstructTridiag_snd_apply, show m - 1 - (m - 1 - t) = t by omega] at hj

private lemma isMvRatOn_lanczosRowCol {m : ℕ} : ∀ n ≤ m,
    (∀ k, IsMvRatOn m (specComplexCoords m) (fun p ↦ lanczosRow (fullWeightsC p.1) p.2 n k)) ∧
    (∀ k, IsMvRatOn m (specComplexCoords m) (fun p ↦ lanczosCol (fullWeightsC p.1) p.2 n k))
  | 0, _ => ⟨fun k ↦ Fin.lastCases
      (by simp_rw [lanczosRow_zero, fullWeightsC_last]
          exact isMvRatOn_sub (isMvRatOn_const m _ 1)
            (isMvRatOn_sum Finset.univ fun j _ ↦ isMvRatOn_var m _ (Sum.inl j)))
      (fun j ↦ by simp_rw [lanczosRow_zero, fullWeightsC_castSucc]
                  exact isMvRatOn_var m (specComplexCoords m) (Sum.inl j)) k,
    fun _ ↦ by simp_rw [lanczosCol_zero]; exact isMvRatOn_const m _ 1⟩
  | 1, hn => by
    obtain ⟨hr0, hc0⟩ := isMvRatOn_lanczosRowCol (m := m) 0 (by omega)
    have ha0 := isMvRatOn_lanczosA hr0 hc0
    have hr1 : ∀ k, IsMvRatOn m (specComplexCoords m)
        (fun p ↦ lanczosRow (fullWeightsC p.1) p.2 1 k) := fun k ↦ by
      simp_rw [lanczosRow_one]
      exact isMvRatOn_sub (isMvRatOn_mul (hr0 k) (isMvRatOn_var m _ (Sum.inr k)))
        (isMvRatOn_mul ha0 (hr0 k))
    have hb0 := isMvRatOn_lanczosB hr1 hc0
    exact ⟨hr1, fun k ↦ by
      simp_rw [lanczosCol_one]
      exact isMvRatOn_mul (isMvRatOn_inv hb0 fun _ hp ↦ lanczosB_ne_zero_of_mem (by omega) hp)
        (isMvRatOn_sub (isMvRatOn_var m _ (Sum.inr k)) ha0)⟩
  | n + 2, hn => by
    obtain ⟨hr0, hc0⟩ := isMvRatOn_lanczosRowCol (m := m) n (by omega)
    obtain ⟨hr1, hc1⟩ := isMvRatOn_lanczosRowCol (m := m) (n + 1) (by omega)
    have ha1 := isMvRatOn_lanczosA hr1 hc1; have hb0 := isMvRatOn_lanczosB hr1 hc0
    have hr2 : ∀ k, IsMvRatOn m (specComplexCoords m)
        (fun p ↦ lanczosRow (fullWeightsC p.1) p.2 (n + 2) k) := fun k ↦ by
      simp_rw [lanczosRow_succ_succ]
      exact isMvRatOn_sub (isMvRatOn_sub
        (isMvRatOn_mul (hr1 k) (isMvRatOn_var m _ (Sum.inr k)))
        (isMvRatOn_mul ha1 (hr1 k))) (isMvRatOn_mul hb0 (hr0 k))
    have hb1 := isMvRatOn_lanczosB hr2 hc1
    exact ⟨hr2, fun k ↦ by
      simp_rw [lanczosCol_succ_succ]
      exact isMvRatOn_mul (isMvRatOn_inv hb1 fun _ hp ↦ lanczosB_ne_zero_of_mem (by omega) hp)
        (isMvRatOn_sub (isMvRatOn_sub (isMvRatOn_mul (isMvRatOn_var m _ (Sum.inr k)) (hc1 k))
          (isMvRatOn_mul ha1 (hc1 k))) (hc0 k))⟩

/-- Each reconstructed diagonal entry `(reconstructTridiag p.1 p.2).1 i` is a quotient of complex
multivariate polynomials in `(p.1, p.2)` with nonvanishing denominator on
`hankelNonzeroDomain m`. -/
theorem exists_mvPolynomial_div_reconstructTridiag_fst (m : ℕ) (i : Fin (m + 1)) :
    ∃ P Q : MvPolynomial (Fin m ⊕ Fin (m + 1)) ℂ,
      (∀ p ∈ hankelNonzeroDomain m, MvPolynomial.eval (specComplexCoords m p) Q ≠ 0) ∧
      ∀ p ∈ hankelNonzeroDomain m, (reconstructTridiag p.1 p.2).1 i =
        MvPolynomial.eval (specComplexCoords m p) P /
          MvPolynomial.eval (specComplexCoords m p) Q := by
  simp_rw [reconstructTridiag_fst_apply]
  obtain ⟨hr, hc⟩ := isMvRatOn_lanczosRowCol (m := m) (m - i.1) (by omega)
  exact isMvRatOn_lanczosA hr hc

/-- Each reconstructed subdiagonal entry `(reconstructTridiag p.1 p.2).2 j` is a quotient of
complex multivariate polynomials in `(p.1, p.2)` with nonvanishing denominator on
`hankelNonzeroDomain m`. -/
theorem exists_mvPolynomial_div_reconstructTridiag_snd (m : ℕ) (j : Fin m) :
    ∃ P Q : MvPolynomial (Fin m ⊕ Fin (m + 1)) ℂ,
      (∀ p ∈ hankelNonzeroDomain m, MvPolynomial.eval (specComplexCoords m p) Q ≠ 0) ∧
      ∀ p ∈ hankelNonzeroDomain m, (reconstructTridiag p.1 p.2).2 j =
        MvPolynomial.eval (specComplexCoords m p) P /
          MvPolynomial.eval (specComplexCoords m p) Q := by
  simp_rw [reconstructTridiag_snd_apply]
  exact isMvRatOn_lanczosB (isMvRatOn_lanczosRowCol (m := m) (m - 1 - j.1 + 1) (by omega)).1
    (isMvRatOn_lanczosRowCol (m := m) (m - 1 - j.1) (by omega)).2

private lemma isMvRatOn_real_norm_sq {m : ℕ} {f : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → ℂ}
    (hf : IsMvRatOn m (specComplexCoords m) f) :
    IsMvRatOn m (specRealCoords m) (fun p ↦ ‖f p‖ ^ 2) := by
  have hri : ∀ R : MvPolynomial (Fin m ⊕ Fin (m + 1)) ℂ,
      ∃ Rsq : MvPolynomial ((Fin m ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin (m + 1))) ℝ,
        ∀ p, MvPolynomial.eval (specRealCoords m p) Rsq =
          ‖MvPolynomial.eval (specComplexCoords m p) R‖ ^ 2 := fun R ↦ by
    obtain ⟨Pre, Pim, h⟩ := MvPolynomial.induction_on
      (motive := fun Q ↦ ∃ Pre Pim : MvPolynomial _ ℝ, ∀ v : Fin m ⊕ Fin (m + 1) → ℂ,
        (MvPolynomial.eval v Q).re =
          MvPolynomial.eval (Sum.elim (fun k ↦ (v k).re) (fun k ↦ (v k).im)) Pre ∧
        (MvPolynomial.eval v Q).im =
          MvPolynomial.eval (Sum.elim (fun k ↦ (v k).re) (fun k ↦ (v k).im)) Pim)
      R (fun c ↦ ⟨MvPolynomial.C c.re, MvPolynomial.C c.im, fun _ ↦ by simp⟩)
      (fun _ _ ⟨Pre₁, Pim₁, h₁⟩ ⟨Pre₂, Pim₂, h₂⟩ ↦ ⟨Pre₁ + Pre₂, Pim₁ + Pim₂, fun v ↦ by
        simp [map_add, (h₁ v).1, (h₁ v).2, (h₂ v).1, (h₂ v).2]⟩)
      (fun _ k ⟨Pre, Pim, h⟩ ↦ ⟨Pre * MvPolynomial.X (Sum.inl k) - Pim * MvPolynomial.X (Sum.inr k),
        Pre * MvPolynomial.X (Sum.inr k) + Pim * MvPolynomial.X (Sum.inl k), fun v ↦ by
        simp [map_mul, (h v).1, (h v).2]⟩)
    refine ⟨Pre ^ 2 + Pim ^ 2, fun p ↦ ?_⟩
    have hpv := h (specComplexCoords m p); rw [← specRealCoords_def] at hpv
    rw [map_add, map_pow, map_pow, ← hpv.1, ← hpv.2, Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨P, Q, hQ, hf⟩ := hf; obtain ⟨Psq, hP⟩ := hri P; obtain ⟨Qsq, hQsq⟩ := hri Q
  exact ⟨Psq, Qsq, fun p hp ↦ by rw [hQsq p]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hQ p hp)),
    fun p hp ↦ by dsimp only; rw [hf p hp, norm_div, div_pow, hP p, hQsq p]⟩

/-- The spectral exponent `specExponent m p.1 p.2` is a rational function of the real and
imaginary parts of `(p.1, p.2)` with strictly positive denominator on `hankelNonzeroDomain m`. -/
theorem exists_mvPolynomial_div_specExponent (m : ℕ) :
    ∃ P Q : MvPolynomial ((Fin m ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin (m + 1))) ℝ,
      (∀ p ∈ hankelNonzeroDomain m, 0 < MvPolynomial.eval (specRealCoords m p) Q) ∧
      ∀ p ∈ hankelNonzeroDomain m, specExponent m p.1 p.2 =
        MvPolynomial.eval (specRealCoords m p) P / MvPolynomial.eval (specRealCoords m p) Q := by
  have hrat : IsMvRatOn m (specRealCoords m) (fun p ↦ specExponent m p.1 p.2) := by
    simp_rw [specExponent_def]
    exact isMvRatOn_mul (isMvRatOn_const m _ (1 / 2)) (isMvRatOn_sub (isMvRatOn_add
      (isMvRatOn_sum Finset.univ fun i _ ↦
        isMvRatOn_real_norm_sq (exists_mvPolynomial_div_reconstructTridiag_fst m i))
      (isMvRatOn_sum Finset.univ fun j _ ↦
        isMvRatOn_real_norm_sq (exists_mvPolynomial_div_reconstructTridiag_snd m j)))
      (isMvRatOn_sum Finset.univ fun i _ ↦
        isMvRatOn_real_norm_sq (isMvRatOn_var m (specComplexCoords m) (Sum.inr i))))
  obtain ⟨P₀, Q₀, hQ₀, hf₀⟩ := hrat; dsimp only at hf₀
  exact ⟨P₀ * Q₀, Q₀ ^ 2, fun p hp ↦ by rw [map_pow]; exact sq_pos_of_ne_zero (hQ₀ p hp),
    fun p hp ↦ by rw [hf₀ p hp, map_mul, map_pow, sq, mul_div_mul_right _ _ (hQ₀ p hp)]⟩

/-! ### Eigenvalue-eigenvector factor and joint eigenvalue probability density -/

/-- The `(n - 1)`-dimensional eigenvector coupling integral `f(λ)` over `r' : Fin m → ℂ`. -/
def eigenvalueEigenvectorFactor (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) : ℝ≥0∞ :=
  ∫⁻ r' in {r' : Fin m → ℂ | (r', lam) ∈ hankelNonzeroDomain m},
    ENNReal.ofReal (Real.exp (-specExponent m r' lam) *
      ∏ i : Fin (m + 1), ‖fullWeightsC r' i‖ ^ (β / 2 - 2)) ∂volume

/-- Definitional expression for `eigenvalueEigenvectorFactor`. -/
theorem eigenvalueEigenvectorFactor_def (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) :
    eigenvalueEigenvectorFactor β m lam =
      ∫⁻ r' in {r' : Fin m → ℂ | (r', lam) ∈ hankelNonzeroDomain m},
        ENNReal.ofReal (Real.exp (-specExponent m r' lam) *
          ∏ i : Fin (m + 1), ‖fullWeightsC r' i‖ ^ (β / 2 - 2)) ∂volume := by rfl

private lemma continuous_fullWeightsC_coord {m : ℕ} (i : Fin (m + 1)) :
    Continuous (fun r' : Fin m → ℂ ↦ fullWeightsC r' i) :=
  Fin.lastCases
    (by simp_rw [fullWeightsC_last]
        exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦ continuous_apply j))
    (fun j ↦ by simp_rw [fullWeightsC_castSucc]; exact continuous_apply j) i

private lemma measurable_indicator_of_isOpen_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [Zero Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} (hs : IsOpen s) {f : X → Y} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  borelize Y; refine measurable_generateFrom fun U hU ↦ ?_
  obtain ⟨W, hW_open, hW_eq⟩ := continuousOn_iff'.mp hf U hU
  by_cases h0 : (0 : Y) ∈ U
  · have hpre : s.indicator f ⁻¹' U = sᶜ ∪ (W ∩ s) := Set.ext fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx, h0]; simpa [hx] using Set.ext_iff.mp hW_eq x
    rw [hpre]; exact hs.measurableSet.compl.union (hW_open.inter hs).measurableSet
  · have hpre : s.indicator f ⁻¹' U = W ∩ s := Set.ext fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx, h0]; simpa [hx] using Set.ext_iff.mp hW_eq x
    rw [hpre]; exact (hW_open.inter hs).measurableSet

private def hankelFactorIntegrand (β : ℝ) (m : ℕ)
    (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) : ℝ≥0∞ :=
  (hankelNonzeroDomain m).indicator
    (fun q ↦ ENNReal.ofReal (Real.exp (-specExponent m q.1 q.2) *
      ∏ i : Fin (m + 1), ‖fullWeightsC q.1 i‖ ^ (β / 2 - 2))) p

private lemma measurable_hankelFactorIntegrand (β : ℝ) (m : ℕ) :
    Measurable (hankelFactorIntegrand β m) := by
  have hreal : Measurable ((hankelNonzeroDomain m).indicator
      (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ Real.exp (-specExponent m q.1 q.2) *
        ∏ i : Fin (m + 1), ‖fullWeightsC q.1 i‖ ^ (β / 2 - 2))) :=
    measurable_indicator_of_isOpen_continuousOn (isOpen_hankelNonzeroDomain m) <|
      (Real.continuous_exp.comp_continuousOn (contDiffOn_specExponent m).continuousOn.neg).mul
        (continuousOn_finsetProd _ fun i _ ↦ ContinuousOn.rpow
          (((continuous_fullWeightsC_coord i).comp continuous_fst).norm.continuousOn)
          continuousOn_const fun q hq ↦
            Or.inl (norm_ne_zero_iff.mpr (((mem_hankelNonzeroDomain_iff _).mp hq).2.1 i)))
  convert hreal.ennreal_ofReal using 1
  ext p; by_cases hp : p ∈ hankelNonzeroDomain m <;> simp [hankelFactorIntegrand, hp]

private lemma lintegral_hankelFactorIntegrand_eq (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) :
    (∫⁻ r' : Fin m → ℂ, hankelFactorIntegrand β m (r', lam) ∂volume) =
      eigenvalueEigenvectorFactor β m lam := by
  have hs : MeasurableSet {r' : Fin m → ℂ | (r', lam) ∈ hankelNonzeroDomain m} :=
    (isOpen_hankelNonzeroDomain m).measurableSet.preimage measurable_prodMk_right
  rw [eigenvalueEigenvectorFactor_def, ← lintegral_indicator hs]
  exact lintegral_congr fun r' ↦ by
    by_cases h : (r', lam) ∈ hankelNonzeroDomain m <;> simp [hankelFactorIntegrand, h]

/-- Borel measurability of `eigenvalueEigenvectorFactor β m`. -/
theorem measurable_eigenvalueEigenvectorFactor (β : ℝ) (m : ℕ) :
    Measurable (eigenvalueEigenvectorFactor β m) := by
  have heq : eigenvalueEigenvectorFactor β m =
      fun lam ↦ ∫⁻ r' : Fin m → ℂ, hankelFactorIntegrand β m (r', lam) ∂volume :=
    funext fun lam ↦ (lintegral_hankelFactorIntegrand_eq β m lam).symm
  have hm : Measurable (Function.uncurry fun r' lam ↦ hankelFactorIntegrand β m (r', lam)) :=
    measurable_hankelFactorIntegrand β m
  exact heq ▸ hm.lintegral_prod_left

private lemma polar_prod_rpow {m : ℕ} {r θ : Fin m → ℝ} (hr : ∀ j, 0 < r j) (e : Fin m → ℝ) :
    (∏ j : Fin m, r j) *
      (∏ j : Fin m, ‖(r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))‖ ^ (e j - 2)) =
      ∏ j : Fin m, r j ^ (e j - 1) := by
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr j),
    Complex.norm_exp_I_mul_ofReal, mul_one]
  nth_rw 1 [← Real.rpow_one (r j)]; rw [← Real.rpow_add (hr j)]; congr 1; ring

/-- Polar-coordinate representation of `eigenvalueEigenvectorFactor β m lam` over
`(0, ∞)^m × (0, 2π]^m`, exhibiting `|r_j|^(β / 2 - 1)` and `|1 - ∑_j r_j|^(β / 2 - 2)`. -/
theorem eigenvalueEigenvectorFactor_eq_polar (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) :
    eigenvalueEigenvectorFactor β m lam =
      ∫⁻ r in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
        ∫⁻ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
          (let r' : Fin m → ℂ := fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))
          {q : Fin m → ℂ | (q, lam) ∈ hankelNonzeroDomain m}.indicator
            (fun q ↦ ENNReal.ofReal (Real.exp (-specExponent m q lam) *
              (∏ j : Fin m, r j ^ (β / 2 - 1)) * ‖1 - ∑ j : Fin m, q j‖ ^ (β / 2 - 2)))
            r') ∂volume ∂volume := by
  have hg : Measurable (fun q : Fin m → ℂ ↦ hankelFactorIntegrand β m (q, lam)) :=
    (measurable_hankelFactorIntegrand β m).comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_hankelFactorIntegrand_eq β m lam, lintegral_pi_complex_eq_polar _ hg]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun r hr ↦
    setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun θ _ ↦ ?_
  let r' : Fin m → ℂ := fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))
  have hrpos : ∀ j : Fin m, 0 < r j := fun j ↦ hr j (Set.mem_univ j)
  change (∏ j : Fin m, ENNReal.ofReal (r j)) * hankelFactorIntegrand β m (r', lam) =
    {q : Fin m → ℂ | (q, lam) ∈ hankelNonzeroDomain m}.indicator _ r'
  by_cases hmem : (r', lam) ∈ hankelNonzeroDomain m
  · have hmem' : r' ∈ {q : Fin m → ℂ | (q, lam) ∈ hankelNonzeroDomain m} := hmem
    simp only [hankelFactorIntegrand, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hrpos j).le,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ (hrpos j).le)]
    congr 1; rw [Fin.prod_univ_castSucc]; simp only [fullWeightsC_castSucc, fullWeightsC_last]
    linear_combination Real.exp (-specExponent m r' lam) *
      ‖1 - ∑ j : Fin m, r' j‖ ^ (β / 2 - 2) * polar_prod_rpow (θ := θ) hrpos (fun _ ↦ β / 2)
  · have hmem' : r' ∉ {q : Fin m → ℂ | (q, lam) ∈ hankelNonzeroDomain m} := hmem
    simp [hankelFactorIntegrand, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-- The labeled joint eigenvalue probability density `P_β(λ)` on `Fin (m + 1) → ℂ`. -/
def eigenvalueJointDensity (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((Nat.factorial (m + 1) : ℝ) * tridiagNormConst β m)⁻¹ *
    (∏ j : Fin (m + 1), Real.exp (-(‖lam j‖ ^ 2 / 2))) *
    (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖lam k - lam j‖ ^ β)) *
    eigenvalueEigenvectorFactor β m lam

/-- Definitional expression for `eigenvalueJointDensity`. -/
theorem eigenvalueJointDensity_def (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) :
    eigenvalueJointDensity β m lam =
      ENNReal.ofReal (((Nat.factorial (m + 1) : ℝ) * tridiagNormConst β m)⁻¹ *
        (∏ j : Fin (m + 1), Real.exp (-(‖lam j‖ ^ 2 / 2))) *
        (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖lam k - lam j‖ ^ β)) *
        eigenvalueEigenvectorFactor β m lam := by rfl

private def gaussVandermonde (c β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (c * (∏ j : Fin (m + 1), Real.exp (-(‖lam j‖ ^ 2 / 2))) *
    (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖lam k - lam j‖ ^ β))

private lemma measurable_gaussVandermonde (c β : ℝ) (m : ℕ) :
    Measurable (gaussVandermonde c β m) :=
  Measurable.ennreal_ofReal <| (measurable_const.mul (Finset.measurable_prod _ fun _ _ ↦ by
    fun_prop)).mul (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_prod _ fun k _ ↦
      (((measurable_pi_apply k).sub (measurable_pi_apply j)).norm).pow_const β)

/-- Borel measurability of `eigenvalueJointDensity β m`. -/
theorem measurable_eigenvalueJointDensity (β : ℝ) (m : ℕ) :
    Measurable (eigenvalueJointDensity β m) :=
  (measurable_gaussVandermonde _ β m).mul (measurable_eigenvalueEigenvectorFactor β m)

private lemma lintegral_tridiagBetaMeasure_eq_cartesian {β : ℝ} (hβ : 0 < β) (m : ℕ)
    {Ψ : ((Fin (m + 1) → ℂ) × (Fin m → ℂ)) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ p, Ψ p ∂tridiagBetaMeasure β m =
      ∫⁻ p : (Fin (m + 1) → ℂ) × (Fin m → ℂ),
        ENNReal.ofReal (tridiagLebesgueDensity β m p) * Ψ p ∂volume := by
  have hρ := (measurable_tridiagLebesgueDensity β m).ennreal_ofReal
  rw [lintegral_tridiagBetaMeasure_eq_polar hβ m Ψ hΨ, Measure.volume_eq_prod,
    lintegral_prod (fun p ↦ ENNReal.ofReal (tridiagLebesgueDensity β m p) * Ψ p)
      (hρ.mul hΨ).aemeasurable]
  have hb : ∀ a : Fin (m + 1) → ℂ, Measurable fun b : Fin m → ℂ ↦
      ENNReal.ofReal (tridiagLebesgueDensity β m (a, b)) * Ψ (a, b) := fun a ↦
    (hρ.comp measurable_prodMk_left).mul (hΨ.comp measurable_prodMk_left)
  refine lintegral_congr fun a ↦ ?_; rw [lintegral_pi_complex_eq_polar _ (hb a)]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun r hr ↦
    setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun θ _ ↦ ?_
  have hrpos : ∀ j : Fin m, 0 < r j := fun j ↦ hr j (Set.mem_univ j)
  have hnorm : ∀ j : Fin m, ‖(r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))‖ = r j := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos j),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [tridiagLebesgueDensity_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hrpos j).le,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ (hrpos j).le)]
  congr 2; have hrpow := polar_prod_rpow (θ := θ) hrpos fun j ↦ β * ((j.val + 1 : ℕ) : ℝ) / 2
  simp only [hnorm] at hrpow ⊢
  linear_combination -(tridiagNormConst β m)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * ((∑ j : Fin (m + 1), ‖a j‖ ^ 2) + ∑ j : Fin m, r j ^ 2)) * hrpow

private lemma chamber_jacobian_mul_density_eq {β : ℝ} (hβ : 0 < β) (m : ℕ)
    {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) :
    ENNReal.ofReal |(fderiv ℝ (specToTriPacked m) (packRLam m (r', lam))).det| *
      ENNReal.ofReal (tridiagLebesgueDensity β m (reconstructTridiag r' lam)) =
    gaussVandermonde (tridiagNormConst β m)⁻¹ β m lam * hankelFactorIntegrand β m (r', lam) := by
  have hu : packRLam m (r', lam) ∈ packedHankelDomain m := by
    rw [mem_packedHankelDomain_iff, ContinuousLinearEquiv.symm_apply_apply]; exact hp
  have hpol := polar_density_factor_specToTriPacked hu β
  have hvdm : ‖(Matrix.vandermonde lam).det‖ ^ β =
      ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖lam k - lam j‖ ^ β := by
    rw [Matrix.det_vandermonde, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) β]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) β]
  simp only [packAB_symm_specToTriPacked, ContinuousLinearEquiv.symm_apply_apply, hvdm] at hpol
  have hexp : Real.exp (-(1 / 2 : ℝ) *
      ((∑ i : Fin (m + 1), ‖(reconstructTridiag r' lam).1 i‖ ^ 2) +
        ∑ j : Fin m, ‖(reconstructTridiag r' lam).2 j‖ ^ 2)) =
      (∏ j : Fin (m + 1), Real.exp (-(‖lam j‖ ^ 2 / 2))) * Real.exp (-specExponent m r' lam) := by
    rw [← Real.exp_sum, ← Real.exp_add]; congr 1
    rw [specExponent_def, show ∑ x : Fin (m + 1), -(‖lam x‖ ^ 2 / 2) =
      -(1 / 2 : ℝ) * ∑ x : Fin (m + 1), ‖lam x‖ ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hpre_nn : 0 ≤ (tridiagNormConst β m)⁻¹ *
      (∏ j : Fin (m + 1), Real.exp (-(‖lam j‖ ^ 2 / 2))) *
      (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖lam k - lam j‖ ^ β) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (tridiagNormConst_pos hβ m).le)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  rw [tridiagLebesgueDensity_apply]
  simp only [gaussVandermonde, hankelFactorIntegrand, Set.indicator_of_mem hp]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hpre_nn]; congr 1; rw [hexp]
  linear_combination (tridiagNormConst β m)⁻¹ *
    (∏ j : Fin (m + 1), Real.exp (-(‖lam j‖ ^ 2 / 2))) * Real.exp (-specExponent m r' lam) * hpol

private lemma factorial_mul_eigenvalueJointDensity {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (lam : Fin (m + 1) → ℂ) :
    (Nat.factorial (m + 1) : ℝ≥0∞) * eigenvalueJointDensity β m lam =
      gaussVandermonde (tridiagNormConst β m)⁻¹ β m lam *
        eigenvalueEigenvectorFactor β m lam := by
  rw [eigenvalueJointDensity_def, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 2
  have _ := tridiagNormConst_pos hβ m
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))]

/-- Main expectation identity for the joint eigenvalue probability density: for `0 < β` and any
measurable observable `Ψ` agreeing on `hankelNonzeroDomain m` with `Φ`,
`∫⁻ p, Ψ p ∂tridiagBetaMeasure β m = ∫⁻ lam, eigenvalueJointDensity β m lam * Φ lam ∂volume`. -/
theorem lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity {β : ℝ} (hβ : 0 < β) (m : ℕ)
    {Ψ : ((Fin (m + 1) → ℂ) × (Fin m → ℂ)) → ℝ≥0∞} (hΨ : Measurable Ψ)
    {Φ : (Fin (m + 1) → ℂ) → ℝ≥0∞}
    (hΨΦ : ∀ (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ),
      (r', lam) ∈ hankelNonzeroDomain m → Ψ (reconstructTridiag r' lam) = Φ lam) :
    ∫⁻ p, Ψ p ∂tridiagBetaMeasure β m =
      ∫⁻ lam : Fin (m + 1) → ℂ, eigenvalueJointDensity β m lam * Φ lam ∂volume := by
  let F : (Fin (2 * m + 1) → ℂ) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (tridiagLebesgueDensity β m ((packAB m).symm v)) * Ψ ((packAB m).symm v)
  have hF_meas : Measurable F := ((measurable_tridiagLebesgueDensity β m).comp
    (packAB m).symm.continuous.measurable).ennreal_ofReal.mul
    (hΨ.comp (packAB m).symm.continuous.measurable)
  have hcart : ∫⁻ p, Ψ p ∂tridiagBetaMeasure β m = ∫⁻ v : Fin (2 * m + 1) → ℂ, F v ∂volume := by
    rw [lintegral_tridiagBetaMeasure_eq_cartesian hβ m hΨ]
    exact ((volume_preserving_packAB_symm m).lintegral_comp_emb
      (packAB m).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding _).symm
  have hfac_ne_top : (Nat.factorial (m + 1) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  suffices hmul : (Nat.factorial (m + 1) : ℝ≥0∞) * ∫⁻ p, Ψ p ∂tridiagBetaMeasure β m =
      (Nat.factorial (m + 1) : ℝ≥0∞) *
        ∫⁻ lam : Fin (m + 1) → ℂ, eigenvalueJointDensity β m lam * Φ lam ∂volume from
    (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hfac_ne_top).mp hmul
  rw [hcart, factorial_mul_lintegral_eq_lintegral_hankel m F hF_meas]
  let recInd : (Fin m → ℂ) × (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ) × (Fin m → ℂ) :=
    (hankelNonzeroDomain m).indicator (fun q ↦ reconstructTridiag q.1 q.2)
  have hrecInd : Measurable recInd := measurable_indicator_of_isOpen_continuousOn
    (isOpen_hankelNonzeroDomain m) (contDiffOn_reconstructTridiag_real m).continuousOn
  let preFac := gaussVandermonde (tridiagNormConst β m)⁻¹ β m
  let W' : (Fin m → ℂ) → (Fin (m + 1) → ℂ) → ℝ≥0∞ := fun r' lam ↦
    preFac lam * hankelFactorIntegrand β m (r', lam) * Ψ (recInd (r', lam))
  have hW'_meas : Measurable (Function.uncurry W') := (((measurable_gaussVandermonde _ β m).comp
    measurable_snd).mul (measurable_hankelFactorIntegrand β m)).mul (hΨ.comp hrecInd)
  have hlhs_eq :
      (∫⁻ r' : Fin m → ℂ, ∫⁻ lam in {lam : Fin (m + 1) → ℂ | (r', lam) ∈ hankelNonzeroDomain m},
        ENNReal.ofReal |(fderiv ℝ (specToTriPacked m) (packRLam m (r', lam))).det| *
          F (specToTriPacked m (packRLam m (r', lam))) ∂volume ∂volume) =
      ∫⁻ r' : Fin m → ℂ, ∫⁻ lam : Fin (m + 1) → ℂ, W' r' lam ∂volume ∂volume := by
    refine lintegral_congr fun r' ↦ ?_
    have hslice : MeasurableSet {lam : Fin (m + 1) → ℂ | (r', lam) ∈ hankelNonzeroDomain m} :=
      (isOpen_hankelNonzeroDomain m).measurableSet.preimage measurable_prodMk_left
    rw [← lintegral_indicator hslice]; refine lintegral_congr fun lam ↦ ?_
    by_cases hp : (r', lam) ∈ hankelNonzeroDomain m
    · simp only [Set.indicator_of_mem (show lam ∈ {l | (r', l) ∈ hankelNonzeroDomain m} from hp),
        W', recInd, Set.indicator_of_mem hp, F, specToTriPacked_packRLam,
        ContinuousLinearEquiv.symm_apply_apply]
      rw [← mul_assoc, chamber_jacobian_mul_density_eq hβ m hp]
    · simp [hp, W', hankelFactorIntegrand]
  rw [hlhs_eq, lintegral_lintegral_swap hW'_meas.aemeasurable,
    ← lintegral_const_mul' _ _ hfac_ne_top]
  refine lintegral_congr fun lam ↦ ?_
  have hW'_lam : ∀ r' : Fin m → ℂ,
      W' r' lam = preFac lam * hankelFactorIntegrand β m (r', lam) * Φ lam := fun r' ↦ by
    by_cases hp : (r', lam) ∈ hankelNonzeroDomain m
    · simp only [W', recInd, Set.indicator_of_mem hp, hΨΦ r' lam hp]
    · simp [W', hankelFactorIntegrand, hp]
  simp_rw [hW'_lam]
  have hm_slice : Measurable (fun r' : Fin m → ℂ ↦ hankelFactorIntegrand β m (r', lam)) :=
    (measurable_hankelFactorIntegrand β m).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const (Φ lam) (hm_slice.const_mul (preFac lam)),
    lintegral_const_mul (preFac lam) hm_slice, lintegral_hankelFactorIntegrand_eq, ← mul_assoc,
    factorial_mul_eigenvalueJointDensity hβ m lam]

/-- The labeled joint eigenvalue density integrates to `1` over `Fin (m + 1) → ℂ` for `β > 0`. -/
theorem lintegral_eigenvalueJointDensity_eq_one {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∫⁻ lam : Fin (m + 1) → ℂ, eigenvalueJointDensity β m lam ∂volume = 1 := by
  have _ := isProbabilityMeasure_tridiagBetaMeasure hβ m
  simpa using (lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity hβ m
    (Ψ := fun _ ↦ 1) measurable_const (Φ := fun _ ↦ 1) (fun _ _ _ ↦ rfl)).symm

/-- For `0 < β`, `volume.withDensity (eigenvalueJointDensity β m)` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_eigenvalueJointDensity {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    IsProbabilityMeasure (volume.withDensity (eigenvalueJointDensity β m)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_eigenvalueJointDensity_eq_one hβ m]⟩

private def permWeights (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (r' : Fin m → ℂ) : Fin m → ℂ :=
  fun j ↦ fullWeightsC r' (σ j.castSucc)

private lemma fullWeightsC_permWeights (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (r' : Fin m → ℂ) :
    fullWeightsC (permWeights m σ r') = fullWeightsC r' ∘ σ := by
  unfold permWeights
  simpa [permPacked_packRLam] using fullWeightsC_permPacked m σ (packRLam m (r', 0))

private lemma volume_preserving_permWeights (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    MeasurePreserving (permWeights m σ) volume volume := by
  have hm : Measurable (permWeights m σ) :=
    measurable_pi_iff.mpr fun j ↦ (continuous_fullWeightsC_coord (σ j.castSucc)).measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩; rw [Measure.map_apply hm hs]
  have hprod_mp : MeasurePreserving
      (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ (permWeights m σ p.1, p.2 ∘ σ)) volume volume := by
    have heq : (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ (permWeights m σ p.1, p.2 ∘ σ)) =
        (packRLam m).symm ∘ permPacked m σ ∘ packRLam m := by
      ext ⟨r', lam⟩ <;> simp [permWeights, permPacked_packRLam]
    exact heq ▸ (volume_preserving_packRLam_symm m).comp
      ((volume_preserving_permPacked m σ).comp (volume_preserving_packRLam m))
  let B : Set (Fin (m + 1) → ℂ) := Set.pi Set.univ fun _ : Fin (m + 1) ↦ Metric.ball (0 : ℂ) 1
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hB_vol : volume B = ((volume : Measure ℂ) (Metric.ball 0 1)) ^ (m + 1) := by
    simp [B, MeasureTheory.volume_pi_pi]
  have hpre_eq := hprod_mp.measure_preimage (hs.prod hB_meas).nullMeasurableSet
  have hset : (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ (permWeights m σ p.1, p.2 ∘ σ)) ⁻¹'
      (s ×ˢ B) = (permWeights m σ ⁻¹' s) ×ˢ B := Set.ext fun ⟨_, l⟩ ↦ and_congr_right' <| by
    simp only [B, Set.mem_univ_pi, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h j ↦ h (σ j)⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod] at hpre_eq
  exact (ENNReal.mul_left_inj
    (hB_vol ▸ pow_ne_zero _ (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne')
    (hB_vol ▸ ENNReal.pow_ne_top measure_ball_lt_top.ne)).mp hpre_eq

private lemma mem_hankelNonzeroDomain_permWeights (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    (permWeights m σ r', lam ∘ σ) ∈ hankelNonzeroDomain m ↔ (r', lam) ∈ hankelNonzeroDomain m := by
  simp only [mem_hankelNonzeroDomain_iff, fullWeightsC_permWeights]
  have hhank : ∀ d,
      hankelDet (lam ∘ σ) (fullWeightsC r' ∘ σ) d = hankelDet lam (fullWeightsC r') d := fun d ↦ by
    simp only [hankelDet_def]; congr 1; ext a b
    simp only [hankelMat_apply, complexMoment_def, Function.comp_apply]
    exact Equiv.sum_comp σ fun k ↦ fullWeightsC r' k * lam k ^ (a.1 + b.1)
  exact and_congr ⟨fun h a b hab ↦ σ.symm.injective (h (by simp [Function.comp_apply, hab])),
    fun h ↦ h.comp σ.injective⟩
    (and_congr ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩
      (forall_congr' fun k ↦ by rw [hhank]))

private lemma reconstructTridiag_permWeights_of_mem {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) :
    reconstructTridiag (permWeights m σ r') (lam ∘ σ) = reconstructTridiag r' lam :=
  (reconstructTridiag_eq_iff_perm ((mem_hankelNonzeroDomain_permWeights m σ r' lam).mpr hp) hp).mpr
    ⟨σ.symm, by ext i; simp, by ext i; simp [fullWeightsC_permWeights]⟩

/-- Permutation invariance of `eigenvalueJointDensity β m` under `Equiv.Perm (Fin (m + 1))`. -/
theorem eigenvalueJointDensity_perm (β : ℝ) (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (lam : Fin (m + 1) → ℂ) :
    eigenvalueJointDensity β m (lam ∘ σ) = eigenvalueJointDensity β m lam := by
  have hgaus : (∏ j : Fin (m + 1), Real.exp (-(‖(lam ∘ σ) j‖ ^ 2 / 2))) =
      ∏ j : Fin (m + 1), Real.exp (-(‖lam j‖ ^ 2 / 2)) :=
    Equiv.prod_comp σ fun j ↦ Real.exp (-(‖lam j‖ ^ 2 / 2))
  have hvdm : ∀ v : Fin (m + 1) → ℂ, ‖(Matrix.vandermonde v).det‖ ^ β =
      ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖v k - v j‖ ^ β := fun v ↦ by
    rw [Matrix.det_vandermonde, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) β]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) β]
  have hvdm_rpow :
      (∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖(lam ∘ σ) k - (lam ∘ σ) j‖ ^ β) =
        ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, ‖lam k - lam j‖ ^ β := by
    rw [← hvdm (lam ∘ σ), ← hvdm lam,
      show Matrix.vandermonde (lam ∘ σ) = (Matrix.vandermonde lam).submatrix σ id from
        Matrix.ext fun _ _ ↦ rfl, Matrix.det_permute, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hfac_perm : eigenvalueEigenvectorFactor β m (lam ∘ σ) =
      eigenvalueEigenvectorFactor β m lam := by
    let e : (Fin m → ℂ) ≃ᵐ (Fin m → ℂ) :=
      { toFun := permWeights m σ, invFun := permWeights m σ.symm
        left_inv := fun r' ↦ by ext j; simp [permWeights, fullWeightsC_permWeights,
          fullWeightsC_castSucc]
        right_inv := fun r' ↦ by ext j; simp [permWeights, fullWeightsC_permWeights,
          fullWeightsC_castSucc]
        measurable_toFun := (volume_preserving_permWeights m σ).measurable
        measurable_invFun := (volume_preserving_permWeights m σ.symm).measurable }
    have hpre_set : permWeights m σ ⁻¹' {q : Fin m → ℂ | (q, lam ∘ σ) ∈ hankelNonzeroDomain m} =
        {r' : Fin m → ℂ | (r', lam) ∈ hankelNonzeroDomain m} :=
      Set.ext fun r' ↦ mem_hankelNonzeroDomain_permWeights m σ r' lam
    rw [eigenvalueEigenvectorFactor_def, eigenvalueEigenvectorFactor_def,
      ← (volume_preserving_permWeights m σ).setLIntegral_comp_preimage_emb
        e.measurableEmbedding _ _, hpre_set]
    refine setLIntegral_congr_fun
      ((isOpen_hankelNonzeroDomain m).measurableSet.preimage measurable_prodMk_right)
      fun r' hr' ↦ ?_
    rw [specExponent_def, specExponent_def, reconstructTridiag_permWeights_of_mem σ hr',
      fullWeightsC_permWeights]
    dsimp only [Function.comp_apply]
    rw [Equiv.sum_comp σ fun i ↦ ‖lam i‖ ^ 2,
      Equiv.prod_comp σ fun i ↦ ‖fullWeightsC r' i‖ ^ (β / 2 - 2)]
  rw [eigenvalueJointDensity_def, eigenvalueJointDensity_def, hgaus, hvdm_rpow, hfac_perm]

/-! ### Explicit ordered-eigenvalue map and pushforward measure identities -/

private lemma exists_nhds_invFunOn_specToTriPacked {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedSpectralChamber m) :
    specToTriPacked m '' packedSpectralChamber m ∈ 𝓝 (specToTriPacked m u) ∧
      ContinuousAt (Function.invFunOn (specToTriPacked m) (packedSpectralChamber m))
        (specToTriPacked m u) := by
  have hf : ContDiffAt ℂ ⊤ (specToTriPacked m) u :=
    (packAB m).contDiff.contDiffAt.comp u (((contDiffOn_reconstructTridiag m).contDiffAt
      ((isOpen_hankelNonzeroDomain m).mem_nhds hu.1)).comp u
        (packRLam m).symm.contDiff.contDiffAt)
  obtain ⟨hb, _, _⟩ := reconstructTridiag_spec hu.1
  have hr := ((mem_hankelNonzeroDomain_iff _).mp hu.1).2.1
  have hdet : (fderiv ℂ (specToTriPacked m) u).det ≠ 0 := by
    rw [det_fderiv_specToTriPacked hu.1, packAB_symm_specToTriPacked]
    exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb j)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i)
  let f' := (fderiv ℂ (specToTriPacked m) u).toContinuousLinearEquivOfDetNeZero hdet
  have hstrict : HasStrictFDerivAt (specToTriPacked m) (f' : _ →L[ℂ] _) u :=
    hf.hasStrictFDerivAt ((ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet).symm ▸
      (differentiableAt_specToTriPacked hu.1).hasFDerivAt) (by simp)
  let e := hstrict.toOpenPartialHomeomorph (specToTriPacked m)
  have he_coe : (e : _ → _) = specToTriPacked m := hstrict.toOpenPartialHomeomorph_coe
  let V := e.target ∩ e.symm ⁻¹' (packedSpectralChamber m ∩ e.source)
  have hV_nhds : V ∈ 𝓝 (specToTriPacked m u) :=
    Filter.inter_mem (e.open_target.mem_nhds hstrict.image_mem_toOpenPartialHomeomorph_target)
      ((e.continuousAt_symm hstrict.image_mem_toOpenPartialHomeomorph_target).preimage_mem_nhds
        (((isOpen_packedSpectralChamber m).inter e.open_source).mem_nhds <| by
          rw [show e.symm (specToTriPacked m u) = u by
            rw [← he_coe]; exact e.left_inv hstrict.mem_toOpenPartialHomeomorph_source]
          exact ⟨hu, hstrict.mem_toOpenPartialHomeomorph_source⟩))
  refine ⟨Filter.mem_of_superset hV_nhds fun y hy ↦
      ⟨e.symm y, hy.2.1, by rw [← he_coe]; exact e.right_inv hy.1⟩,
    (e.continuousAt_symm hstrict.image_mem_toOpenPartialHomeomorph_target).congr
      (Filter.eventuallyEq_of_mem hV_nhds fun y hy ↦ ?_)⟩
  exact ((show specToTriPacked m (e.symm y) = y by rw [← he_coe]; exact e.right_inv hy.1) ▸
    (injOn_specToTriPacked m).leftInvOn_invFunOn hy.2.1).symm

/-- The image `specToTriPacked m '' packedSpectralChamber m` of the open Weyl chamber is open. -/
theorem isOpen_image_specToTriPacked_chamber (m : ℕ) :
    IsOpen (specToTriPacked m '' packedSpectralChamber m) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨_, hu, hvu⟩ ↦ hvu ▸ (exists_nhds_invFunOn_specToTriPacked hu).1

/-- Borel-measurable ordered eigenvalue map assigning to tridiagonal parameters `p = (a, b)` on
the open generic locus the unique `Re`-increasing eigenvalue tuple `lam ∈ reOrderedComplex m`. -/
def orderedEigenvalues (m : ℕ) (p : (Fin (m + 1) → ℂ) × (Fin m → ℂ)) : Fin (m + 1) → ℂ :=
  (specToTriPacked m '' packedSpectralChamber m).indicator
    (fun v ↦ ((packRLam m).symm
      (Function.invFunOn (specToTriPacked m) (packedSpectralChamber m) v)).2) (packAB m p)

/-- Definitional expression for `orderedEigenvalues`. -/
theorem orderedEigenvalues_def (m : ℕ) (p : (Fin (m + 1) → ℂ) × (Fin m → ℂ)) :
    orderedEigenvalues m p =
      (specToTriPacked m '' packedSpectralChamber m).indicator
        (fun v ↦ ((packRLam m).symm
          (Function.invFunOn (specToTriPacked m) (packedSpectralChamber m) v)).2)
        (packAB m p) := by rfl

/-- `orderedEigenvalues m` is Borel measurable. -/
theorem measurable_orderedEigenvalues (m : ℕ) : Measurable (orderedEigenvalues m) := by
  have hcont_inv : ContinuousOn (Function.invFunOn (specToTriPacked m) (packedSpectralChamber m))
      (specToTriPacked m '' packedSpectralChamber m) :=
    fun _ ⟨_, hu, hvu⟩ ↦ (hvu ▸ (exists_nhds_invFunOn_specToTriPacked hu).2).continuousWithinAt
  exact (measurable_indicator_of_isOpen_continuousOn (isOpen_image_specToTriPacked_chamber m)
    ((continuous_snd.comp (packRLam m).symm.continuous).comp_continuousOn hcont_inv)).comp
      (packAB m).continuous.measurable

/-- On `hankelNonzeroDomain m` with `lam ∈ reOrderedComplex m`, `orderedEigenvalues m` recovers
`lam` from `reconstructTridiag r' lam`. -/
theorem orderedEigenvalues_reconstructTridiag {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (hord : lam ∈ reOrderedComplex m) :
    orderedEigenvalues m (reconstructTridiag r' lam) = lam := by
  let u := packRLam m (r', lam)
  have hu : u ∈ packedSpectralChamber m := by
    rw [mem_packedSpectralChamber_iff, mem_packedHankelDomain_iff,
      ContinuousLinearEquiv.symm_apply_apply]; exact ⟨hp, hord⟩
  have hmem : specToTriPacked m u ∈ specToTriPacked m '' packedSpectralChamber m := ⟨u, hu, rfl⟩
  rw [orderedEigenvalues_def, (specToTriPacked_packRLam m r' lam).symm, Set.indicator_of_mem hmem,
    (injOn_specToTriPacked m).leftInvOn_invFunOn hu]; simp [u]

/-- Almost everywhere under `tridiagBetaMeasure β m` (`0 < β`), `orderedEigenvalues m p` consists
of the exact roots of `(tridiagMat p.1 p.2).charpoly` in strictly increasing real-part order. -/
theorem ae_charpoly_orderedEigenvalues {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∀ᵐ p ∂tridiagBetaMeasure β m,
      (tridiagMat p.1 p.2).charpoly =
        (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (orderedEigenvalues m p i))) ∧
      StrictMono (fun i ↦ (orderedEigenvalues m p i).re) := by
  let S := specToTriPacked m '' packedSpectralChamber m
  have hpre_vol : volume (packAB m ⁻¹' Sᶜ) = 0 := by
    rw [(volume_preserving_packAB m).measure_preimage
      (isOpen_image_specToTriPacked_chamber m).measurableSet.compl.nullMeasurableSet,
      Set.compl_eq_univ_sdiff, volume_compl_image_specToTriPacked_eq_zero m]
  have hae : ∀ᵐ p ∂tridiagBetaMeasure β m, packAB m p ∈ S := by
    rw [ae_iff, tridiagBetaMeasure_eq_withDensity hβ m]
    exact withDensity_absolutelyContinuous volume _ hpre_vol
  filter_upwards [hae] with p ⟨u, hu, hpu⟩
  let r' := ((packRLam m).symm u).1; let lam := ((packRLam m).symm u).2
  have hp_rec : p = reconstructTridiag r' lam := by
    simpa [r', lam] using (congrArg (packAB m).symm hpu).symm
  have hval : orderedEigenvalues m p = lam :=
    hp_rec ▸ orderedEigenvalues_reconstructTridiag hu.1 hu.2
  obtain ⟨_, _, R, hR, _, hT⟩ := reconstructTridiag_spec (show (r', lam) ∈ _ from hu.1)
  exact ⟨by rw [hval, hp_rec, charpoly_eq_prod_of_conj_diagonal hR.1 hT],
    hval ▸ mem_reOrderedComplex_iff.mp hu.2⟩

private lemma volume_preserving_permLam (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    MeasurePreserving (fun lam : Fin (m + 1) → ℂ ↦ lam ∘ σ) volume volume := by
  have hm : Measurable (fun lam : Fin (m + 1) → ℂ ↦ lam ∘ σ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun lam : Fin (m + 1) → ℂ ↦ lam ∘ σ) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i ↦ s (σ.symm i)) := Set.ext fun _ ↦ by
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ by simpa using h (σ i)⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, MeasureTheory.volume_pi_pi]
  exact Equiv.prod_comp σ.symm fun i ↦ (volume : Measure ℂ) (s i)

private lemma volume_not_injective_re_eq_zero (m : ℕ) :
    volume {lam : Fin (m + 1) → ℂ | ¬ Function.Injective (fun i ↦ (lam i).re)} = 0 := by
  have hsub : {lam : Fin (m + 1) → ℂ | ¬ Function.Injective (fun i ↦ (lam i).re)} ⊆
      ⋃ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i ≠ j),
        {lam : Fin (m + 1) → ℂ | (lam i).re = (lam j).re} := fun lam hnot ↦ by
    by_contra hmem
    exact hnot fun i j hij ↦ by_contra fun hne ↦
      hmem (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, hij⟩⟩⟩)
  refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun i ↦
    measure_iUnion_null_iff.mpr fun j ↦ measure_iUnion_null_iff.mpr fun hij ↦ ?_)
  let L : (Fin (m + 1) → ℂ) →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (LinearMap.proj i) -
    Complex.reCLM.toLinearMap.comp (LinearMap.proj j)
  refine measure_mono_null (fun _ h ↦ sub_eq_zero.mpr h)
    (Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_)
  have hm : Pi.single i (1 : ℂ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hm; simp [L, hij.symm] at hm

private def sortByRe (m : ℕ) (lam : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ := by
  classical
  exact if Function.Injective (fun i ↦ (lam i).re) then
    lam ∘ Tuple.sort (fun i ↦ (lam i).re) else 0

private lemma orderedEigenvalues_reconstructTridiag_eq_sortByRe {m : ℕ}
    {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) :
    orderedEigenvalues m (reconstructTridiag r' lam) = sortByRe m lam := by
  by_cases hinj : Function.Injective (fun i ↦ (lam i).re)
  · let τ := Tuple.sort (fun i ↦ (lam i).re)
    have hord : lam ∘ τ ∈ reOrderedComplex m :=
      (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp τ.injective)
    rw [← reconstructTridiag_permWeights_of_mem τ hp, orderedEigenvalues_reconstructTridiag
      ((mem_hankelNonzeroDomain_permWeights m τ r' lam).mpr hp) hord]
    simp [sortByRe, hinj, τ]
  · have hnot_mem : packAB m (reconstructTridiag r' lam) ∉
        specToTriPacked m '' packedSpectralChamber m := by
      rintro ⟨u, hu, heq⟩
      have hrec : reconstructTridiag ((packRLam m).symm u).1 ((packRLam m).symm u).2 =
          reconstructTridiag r' lam := by
        simpa only [packAB_symm_specToTriPacked, ContinuousLinearEquiv.symm_apply_apply] using
          congrArg (packAB m).symm heq
      obtain ⟨σ, hlam, _⟩ := (reconstructTridiag_eq_iff_perm hu.1 hp).mp hrec
      have hs : StrictMono (fun i ↦ (((packRLam m).symm u).2 i).re) := hu.2
      exact hinj (by rw [hlam]; exact hs.injective.comp σ.injective)
    rw [orderedEigenvalues_def, Set.indicator_of_notMem hnot_mem]; simp [sortByRe, hinj]

private lemma tsum_perm_reOrdered_indicator (β : ℝ) (m : ℕ) {lam : Fin (m + 1) → ℂ}
    (hinj : Function.Injective (fun i ↦ (lam i).re)) (F : (Fin (m + 1) → ℂ) → ℝ≥0∞) :
    (∑' σ : Equiv.Perm (Fin (m + 1)),
      (reOrderedComplex m).indicator (fun l ↦ eigenvalueJointDensity β m l * F l) (lam ∘ σ)) =
    eigenvalueJointDensity β m lam * F (sortByRe m lam) := by
  let τ := Tuple.sort (fun i ↦ (lam i).re)
  have hτ : lam ∘ τ ∈ reOrderedComplex m :=
    (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp τ.injective)
  rw [tsum_fintype, Finset.sum_eq_single τ]
  · rw [show sortByRe m lam = lam ∘ τ by simp [sortByRe, hinj, τ], Set.indicator_of_mem hτ,
      eigenvalueJointDensity_perm]
  · intro σ _ hne
    have hnot : lam ∘ σ ∉ reOrderedComplex m := fun hσ ↦ hne <| Equiv.ext fun i ↦
      hinj (congrFun (Tuple.unique_monotone (f := fun k ↦ (lam k).re) hσ.monotone hτ.monotone) i)
    simp [Set.indicator_of_notMem hnot]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ τ))

/-- Pushforward of `tridiagBetaMeasure β m` along `orderedEigenvalues m` equals Lebesgue measure
on `reOrderedComplex m` weighted by `(m + 1)! * eigenvalueJointDensity β m`. -/
theorem map_orderedEigenvalues_tridiagBetaMeasure {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    (tridiagBetaMeasure β m).map (orderedEigenvalues m) =
      volume.withDensity (fun lam ↦
        (reOrderedComplex m).indicator
          (fun l ↦ (Nat.factorial (m + 1) : ℝ≥0∞) * eigenvalueJointDensity β m l) lam) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_orderedEigenvalues m) hs, withDensity_apply _ hs,
    ← lintegral_indicator_one (hs.preimage (measurable_orderedEigenvalues m))]
  have hΨ : Measurable ((orderedEigenvalues m ⁻¹' s).indicator
      (1 : ((Fin (m + 1) → ℂ) × (Fin m → ℂ)) → ℝ≥0∞)) :=
    measurable_const.indicator (hs.preimage (measurable_orderedEigenvalues m))
  rw [lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity hβ m hΨ
    (Φ := fun lam ↦ s.indicator 1 (sortByRe m lam)) (fun r' lam hp ↦ by
      by_cases h : sortByRe m lam ∈ s <;>
        simp [Set.mem_preimage, orderedEigenvalues_reconstructTridiag_eq_sortByRe hp, h])]
  let g : (Fin (m + 1) → ℂ) → ℝ≥0∞ :=
    (reOrderedComplex m).indicator (fun l ↦ eigenvalueJointDensity β m l * s.indicator 1 l)
  have hg : Measurable g := ((measurable_eigenvalueJointDensity β m).mul
    (measurable_const.indicator hs)).indicator (measurableSet_reOrderedComplex m)
  have hae : ∀ᵐ lam ∂volume, eigenvalueJointDensity β m lam * s.indicator 1 (sortByRe m lam) =
      ∑' σ : Equiv.Perm (Fin (m + 1)), g (lam ∘ σ) := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_not_injective_re_eq_zero m)] with lam hlam
    exact (tsum_perm_reOrdered_indicator β m (not_not.mp hlam) (s.indicator 1)).symm
  have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
      (∫⁻ lam : Fin (m + 1) → ℂ, g (lam ∘ σ) ∂volume) = ∫⁻ l : Fin (m + 1) → ℂ, g l ∂volume :=
    fun σ ↦ (volume_preserving_permLam m σ).lintegral_comp hg
  rw [lintegral_congr_ae hae, lintegral_tsum
    (f := fun (σ : Equiv.Perm (Fin (m + 1))) (lam : Fin (m + 1) → ℂ) ↦ g (lam ∘ σ))
    (fun σ ↦ (hg.comp (volume_preserving_permLam m σ).measurable).aemeasurable), tsum_fintype]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← lintegral_const_mul _ hg, ← lintegral_indicator hs]
  exact lintegral_congr fun l ↦ by
    by_cases hl : l ∈ s <;> by_cases ho : l ∈ reOrderedComplex m <;> simp [g, hl, ho]

/-- Symmetrizing the pushforward of `tridiagBetaMeasure β m` along `orderedEigenvalues m` over
all `(m + 1)!` coordinate permutations yields `volume.withDensity (eigenvalueJointDensity β m)`. -/
theorem symmetrized_map_orderedEigenvalues_eq_withDensity {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ((Nat.factorial (m + 1) : ℝ≥0∞))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (m + 1)),
        (tridiagBetaMeasure β m).map (fun p ↦ orderedEigenvalues m p ∘ σ)) =
      volume.withDensity (eigenvalueJointDensity β m) := by
  let D : (Fin (m + 1) → ℂ) → ℝ≥0∞ := (reOrderedComplex m).indicator
    (fun l ↦ (Nat.factorial (m + 1) : ℝ≥0∞) * eigenvalueJointDensity β m l)
  have hD : Measurable D := (measurable_const.mul
    (measurable_eigenvalueJointDensity β m)).indicator (measurableSet_reOrderedComplex m)
  refine Measure.ext fun s hs ↦ ?_
  rw [show (((Nat.factorial (m + 1) : ℝ≥0∞))⁻¹ • (∑ σ : Equiv.Perm (Fin (m + 1)),
      (tridiagBetaMeasure β m).map (fun p ↦ orderedEigenvalues m p ∘ σ))) s =
      ((Nat.factorial (m + 1) : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin (m + 1)),
        ((tridiagBetaMeasure β m).map (fun p ↦ orderedEigenvalues m p ∘ σ)) s by simp,
    withDensity_apply _ hs]
  have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
      ((tridiagBetaMeasure β m).map (fun p ↦ orderedEigenvalues m p ∘ σ)) s =
        ∫⁻ lam in s, D (lam ∘ σ.symm) ∂volume := fun σ ↦ by
    have hm_σ := (volume_preserving_permLam m σ).measurable
    rw [show (fun p ↦ orderedEigenvalues m p ∘ σ) = (fun lam ↦ lam ∘ σ) ∘ orderedEigenvalues m
        from rfl, ← Measure.map_map hm_σ (measurable_orderedEigenvalues m),
      Measure.map_apply hm_σ hs, map_orderedEigenvalues_tridiagBetaMeasure hβ m,
      withDensity_apply _ (hs.preimage hm_σ), ← lintegral_indicator (hs.preimage hm_σ),
      ← (volume_preserving_permLam m σ.symm).lintegral_comp (hD.indicator (hs.preimage hm_σ)),
      ← lintegral_indicator hs]
    exact lintegral_congr fun lam ↦ by by_cases hlam : lam ∈ s <;> simp [D, hlam, Function.comp_def]
  simp_rw [hterm]
  rw [show (∑ σ : Equiv.Perm (Fin (m + 1)), ∫⁻ lam in s, D (lam ∘ σ.symm) ∂volume) =
      ∑' σ : Equiv.Perm (Fin (m + 1)), ∫⁻ lam in s, D (lam ∘ σ.symm) ∂volume from
        (tsum_fintype _).symm,
    ← lintegral_tsum
      (f := fun (σ : Equiv.Perm (Fin (m + 1))) (lam : Fin (m + 1) → ℂ) ↦ D (lam ∘ σ.symm))
      fun σ ↦ (hD.comp (volume_preserving_permLam m σ.symm).measurable).aemeasurable]
  have hae_sum : ∀ᵐ lam ∂volume.restrict s,
      (∑' σ : Equiv.Perm (Fin (m + 1)), D (lam ∘ σ.symm)) =
        (Nat.factorial (m + 1) : ℝ≥0∞) * eigenvalueJointDensity β m lam := by
    have hae_res : ∀ᵐ lam ∂volume.restrict s, Function.Injective (fun i ↦ (lam i).re) := by
      rw [ae_iff, Measure.restrict_apply' hs]
      exact measure_mono_null Set.inter_subset_left (volume_not_injective_re_eq_zero m)
    filter_upwards [hae_res] with lam hinj
    have hinv : (∑' σ : Equiv.Perm (Fin (m + 1)), D (lam ∘ σ.symm)) =
        ∑' σ : Equiv.Perm (Fin (m + 1)), D (lam ∘ σ) := by
      rw [tsum_fintype, tsum_fintype]
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (m + 1)))) fun σ ↦ D (lam ∘ σ)
    rw [hinv]; simp_rw [show ∀ σ : Equiv.Perm (Fin (m + 1)), D (lam ∘ σ) =
      (reOrderedComplex m).indicator
        (fun l ↦ eigenvalueJointDensity β m l * (Nat.factorial (m + 1) : ℝ≥0∞)) (lam ∘ σ) from
      fun σ ↦ by simp only [D, mul_comm]]
    rw [tsum_perm_reOrdered_indicator β m hinj (fun _ ↦ (Nat.factorial (m + 1) : ℝ≥0∞)), mul_comm]
  rw [lintegral_congr_ae hae_sum, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (ENNReal.natCast_ne_top _), one_mul]

/-! ### Phase-rotation invariance -/

private lemma lanczosRowCol_smul {m : ℕ} (r lam : Fin (m + 1) → ℂ) {c : ℂ} (hc : c ≠ 0) : ∀ n,
    (∀ k, lanczosRow r (fun i ↦ c * lam i) n k = c ^ n * lanczosRow r lam n k) ∧
    (∀ k, lanczosCol r (fun i ↦ c * lam i) n k = (c⁻¹) ^ n * lanczosCol r lam n k)
  | 0 => ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  | 1 => by
    have ha0 : lanczosA r (fun i ↦ c * lam i) 0 = c * lanczosA r lam 0 := by
      rw [lanczosA_def, lanczosA_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_left_comm]
    have hr1 : ∀ k, lanczosRow r (fun i ↦ c * lam i) 1 k = c ^ 1 * lanczosRow r lam 1 k :=
      fun k ↦ by rw [lanczosRow_one, lanczosRow_one, ha0, pow_one]; ring
    have hb0 : lanczosB r (fun i ↦ c * lam i) 0 = c ^ 2 * lanczosB r lam 0 := by
      rw [lanczosB_def, lanczosB_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [hr1 k]; ring
    exact ⟨hr1, fun k ↦ by rw [lanczosCol_one, lanczosCol_one, hb0, ha0]; field_simp [hc]⟩
  | n + 2 => by
    obtain ⟨hr0, hl0⟩ := lanczosRowCol_smul r lam hc n
    obtain ⟨hr1, hl1⟩ := lanczosRowCol_smul r lam hc (n + 1)
    have ha1 : lanczosA r (fun i ↦ c * lam i) (n + 1) = c * lanczosA r lam (n + 1) := by
      rw [lanczosA_def, lanczosA_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hr1 k, hl1 k, inv_pow]; field_simp [hc]
    have hb0 : lanczosB r (fun i ↦ c * lam i) n = c ^ 2 * lanczosB r lam n := by
      rw [lanczosB_def, lanczosB_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hr1 k, hl0 k, inv_pow]; field_simp [hc]; rw [pow_succ]; ring
    have hr2 : ∀ k, lanczosRow r (fun i ↦ c * lam i) (n + 2) k =
        c ^ (n + 2) * lanczosRow r lam (n + 2) k := fun k ↦ by
      rw [lanczosRow_succ_succ, lanczosRow_succ_succ, hr1 k, hr0 k, ha1, hb0, pow_succ, pow_succ]
      ring
    have hb1 : lanczosB r (fun i ↦ c * lam i) (n + 1) = c ^ 2 * lanczosB r lam (n + 1) := by
      rw [lanczosB_def, lanczosB_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hr2 k, hl1 k, inv_pow]; field_simp [hc]; rw [pow_succ]; ring
    exact ⟨hr2, fun k ↦ by
      rw [lanczosCol_succ_succ, lanczosCol_succ_succ, hl1 k, hl0 k, ha1, hb1, pow_succ _ (n + 1),
        pow_succ _ n]; field_simp [hc]⟩

/-- Unconditional phase-rotation invariance of `specExponent`. -/
theorem specExponent_exp_I_mul (m : ℕ) (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) (φ : ℝ) :
    specExponent m r' (fun i ↦ Complex.exp (Complex.I * (φ : ℂ)) * lam i) =
      specExponent m r' lam := by
  let c : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hc : c ≠ 0 := Complex.exp_ne_zero _; have hcn : ‖c‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have ha : ∀ t, lanczosA (fullWeightsC r') (fun k ↦ c * lam k) t =
      c * lanczosA (fullWeightsC r') lam t := fun t ↦ by
    obtain ⟨hr, hl⟩ := lanczosRowCol_smul (fullWeightsC r') lam hc t
    rw [lanczosA_def, lanczosA_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hr k, hl k, inv_pow]; field_simp [hc]
  have hb : ∀ t, lanczosB (fullWeightsC r') (fun k ↦ c * lam k) t =
      c ^ 2 * lanczosB (fullWeightsC r') lam t := fun t ↦ by
    have hr1 := (lanczosRowCol_smul (fullWeightsC r') lam hc (t + 1)).1
    have hl := (lanczosRowCol_smul (fullWeightsC r') lam hc t).2
    rw [lanczosB_def, lanczosB_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hr1 k, hl k, inv_pow]; field_simp [hc]; rw [pow_succ]; ring
  change specExponent m r' (fun i ↦ c * lam i) = specExponent m r' lam
  rw [specExponent_def, specExponent_def]
  simp_rw [reconstructTridiag_fst_apply, reconstructTridiag_snd_apply, ha, hb, norm_mul, norm_pow,
    hcn, one_pow, one_mul]

/-- Phase-rotation invariance of `eigenvalueEigenvectorFactor β m`. -/
theorem eigenvalueEigenvectorFactor_exp_I_mul (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) (φ : ℝ) :
    eigenvalueEigenvectorFactor β m (fun i ↦ Complex.exp (Complex.I * (φ : ℂ)) * lam i) =
      eigenvalueEigenvectorFactor β m lam := by
  let c : ℂ := Complex.exp (Complex.I * (φ : ℂ)); have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hdom : {r' : Fin m → ℂ | (r', fun i ↦ c * lam i) ∈ hankelNonzeroDomain m} =
      {r' : Fin m → ℂ | (r', lam) ∈ hankelNonzeroDomain m} := Set.ext fun r' ↦
    ⟨fun hp ↦ by
      have hp' := (reconstructTridiag_smul hp (inv_ne_zero hc)).1
      rwa [show (fun i ↦ c⁻¹ * (c * lam i)) = lam from
        funext fun _ ↦ inv_mul_cancel_left₀ hc _] at hp',
      fun hp ↦ (reconstructTridiag_smul hp hc).1⟩
  rw [eigenvalueEigenvectorFactor_def, eigenvalueEigenvectorFactor_def]
  change (∫⁻ r' in {r' : Fin m → ℂ | (r', fun i ↦ c * lam i) ∈ hankelNonzeroDomain m},
      ENNReal.ofReal (Real.exp (-specExponent m r' (fun i ↦ c * lam i)) *
        ∏ i : Fin (m + 1), ‖fullWeightsC r' i‖ ^ (β / 2 - 2)) ∂volume) = _
  rw [hdom]; simp_rw [show c = Complex.exp (Complex.I * (φ : ℂ)) from rfl, specExponent_exp_I_mul]

/-- Phase-rotation invariance of `eigenvalueJointDensity β m`. -/
theorem eigenvalueJointDensity_exp_I_mul (β : ℝ) (m : ℕ) (lam : Fin (m + 1) → ℂ) (φ : ℝ) :
    eigenvalueJointDensity β m (fun i ↦ Complex.exp (Complex.I * (φ : ℂ)) * lam i) =
      eigenvalueJointDensity β m lam := by
  let c : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hcn : ‖c‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have hl : ∀ j, ‖c * lam j‖ = ‖lam j‖ := fun j ↦ by rw [norm_mul, hcn, one_mul]
  have hdiff : ∀ j k, ‖c * lam k - c * lam j‖ = ‖lam k - lam j‖ := fun j k ↦ by
    rw [← mul_sub, norm_mul, hcn, one_mul]
  rw [eigenvalueJointDensity_def, eigenvalueJointDensity_def, eigenvalueEigenvectorFactor_exp_I_mul]
  simp_rw [show Complex.exp (Complex.I * (φ : ℂ)) = c from rfl, hl, hdiff]

end Papers.arxiv_2305_13184

end
