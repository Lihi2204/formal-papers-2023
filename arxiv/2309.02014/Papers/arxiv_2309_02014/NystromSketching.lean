module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Regularized and Randomized Nyström Sketching

Regularized and randomized Nyström low-rank approximations, Albert generalized Schur complement
Loewner dominance, ridge-filter spectral properties, Alaoui–Mahoney resolvent factorization, and
the deterministic Alaoui–Mahoney spectral error bound (`lem:reg_nys_err_bnd`), formalized from
`arXiv:2309.02014` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.regularizedNystrom`,
  `Papers.arxiv_2309_02014.regularizedNystrom_def`,
  `Papers.arxiv_2309_02014.regularizedNystrom_zero_right`
* `Papers.arxiv_2309_02014.nystromApprox`, `Papers.arxiv_2309_02014.nystromApprox_def`,
  `Papers.arxiv_2309_02014.nystromApprox_zero_left`,
  `Papers.arxiv_2309_02014.nystromApprox_zero_right`,
  `Papers.arxiv_2309_02014.isHermitian_nystromApprox`,
  `Papers.arxiv_2309_02014.isSymm_nystromApprox`,
  `Papers.arxiv_2309_02014.posSemidef_nystromApprox`,
  `Papers.arxiv_2309_02014.nystromApprox_smul_right`
* `Papers.arxiv_2309_02014.norm_le_iff_neg_smul_le_and_le_smul`,
  `Papers.arxiv_2309_02014.ridgeFilter_props`
* `Papers.arxiv_2309_02014.nystromApprox_error_nonneg`,
  `Papers.arxiv_2309_02014.nystromApprox_le`,
  `Papers.arxiv_2309_02014.regularizedNystrom_le_nystromApprox`,
  `Papers.arxiv_2309_02014.sub_regularizedNystrom_eq_smul_cfcSqrt`,
  `Papers.arxiv_2309_02014.norm_sub_nystromApprox_le`

## Source correspondence

Formalized from the compiled (`\preprintfalse`) JMLR revision of `arXiv:2309.02014`
(dated `2023-09-05`; distinct from `arXiv:2309.02014v3` cited in `main.tex:131`):

* `preconditioners.tex` (compiled): `\label{eq:RandNysAppx}`
  (`Papers.arxiv_2309_02014.nystromApprox`).
* `proofs_appendix.tex` (`\ifpreprint`-only in Appendix A,
  disabled under `\preprintfalse`): `\label{lem:reg_nys_err_bnd}`
  (`Papers.arxiv_2309_02014.norm_sub_nystromApprox_le`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2309_02014

/-! ### 0. Regularized and Randomized Nyström Operators -/

/-- Regularized Nyström low-rank approximation
$(H \Omega)(\Omega^{\mathsf{T}} H \Omega + \sigma I)^{-1} (H \Omega)^{\mathsf{T}}$. -/
def regularizedNystrom {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin r) ℝ) (σ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (H * Ω) * (Ωᵀ * H * Ω + σ • 1)⁻¹ * (H * Ω)ᵀ

lemma regularizedNystrom_def {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin r) ℝ) (σ : ℝ) :
    regularizedNystrom H Ω σ = (H * Ω) * (Ωᵀ * H * Ω + σ • 1)⁻¹ * (H * Ω)ᵀ := by
  rw [regularizedNystrom]

@[simp]
lemma regularizedNystrom_zero_right {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) :
    regularizedNystrom H (0 : Matrix (Fin p) (Fin r) ℝ) σ = 0 := by
  simp [regularizedNystrom_def]

/-- Randomized Nyström low-rank approximation (`eq:RandNysAppx`):
$(H \Omega)(\Omega^{\mathsf{T}} H \Omega)^{\dagger} (H \Omega)^{\mathsf{T}}$. -/
def nystromApprox {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (H * Ω) * (Ωᵀ * H * Ω).hermitianPseudoInverse * (H * Ω)ᵀ

lemma nystromApprox_def {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin r) ℝ) :
    nystromApprox H Ω = (H * Ω) * (Ωᵀ * H * Ω).hermitianPseudoInverse * (H * Ω)ᵀ := by
  rw [nystromApprox]

@[simp]
lemma nystromApprox_zero_left {p r : ℕ} (Ω : Matrix (Fin p) (Fin r) ℝ) :
    nystromApprox (0 : Matrix (Fin p) (Fin p) ℝ) Ω = 0 := by
  simp [nystromApprox_def]

@[simp]
lemma nystromApprox_zero_right {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) :
    nystromApprox H (0 : Matrix (Fin p) (Fin r) ℝ) = 0 := by
  simp [nystromApprox_def]

lemma isHermitian_nystromApprox {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin r) ℝ) :
    (nystromApprox H Ω).IsHermitian := by
  rw [nystromApprox_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hp := Matrix.isHermitian_hermitianPseudoInverse (Ωᵀ * H * Ω)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hp
  calc ((H * Ω) * (Ωᵀ * H * Ω).hermitianPseudoInverse * (H * Ω)ᵀ)ᵀ
      = (H * Ω)ᵀᵀ * (Ωᵀ * H * Ω).hermitianPseudoInverseᵀ * (H * Ω)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (H * Ω) * (Ωᵀ * H * Ω).hermitianPseudoInverse * (H * Ω)ᵀ := by
        rw [Matrix.transpose_transpose, hp]

lemma isSymm_nystromApprox {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin r) ℝ) :
    (nystromApprox H Ω).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_nystromApprox H Ω)

lemma posSemidef_nystromApprox {p r : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    (Ω : Matrix (Fin p) (Fin r) ℝ) :
    (nystromApprox H Ω).PosSemidef := by
  have hΩHΩ : (Ωᵀ * H * Ω).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same Ω
  have hpinv := Matrix.posSemidef_hermitianPseudoInverse hΩHΩ
  simpa only [nystromApprox_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using hpinv.conjTranspose_mul_mul_same (H * Ω)ᵀ

private lemma hermitianPseudoInverse_smul_real {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) {t : ℝ} (ht : t ≠ 0) :
    (t • A).hermitianPseudoInverse = t⁻¹ • A.hermitianPseudoInverse := by
  by_cases hA : A.IsHermitian
  · have htA : (t • A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
    refine (Matrix.eq_hermitianPseudoInverse_of_penrose htA ?_ ?_ ?_ ?_).symm <;>
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · rw [inv_mul_cancel₀ ht, mul_one, Matrix.mul_hermitianPseudoInverse_mul hA]
    · rw [mul_inv_cancel₀ ht, mul_one, Matrix.hermitianPseudoInverse_mul_self_mul A]
    · rw [inv_mul_cancel₀ ht, one_smul]; exact Matrix.isHermitian_mul_hermitianPseudoInverse A
    · rw [mul_inv_cancel₀ ht, one_smul]; exact Matrix.isHermitian_hermitianPseudoInverse_mul A
  · have hntA : ¬ (t • A).IsHermitian := fun h ↦ hA <| by
      have h' : (t⁻¹ • (t • A)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h.eq]
      rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at h'
    rw [Matrix.hermitianPseudoInverse_of_not_isHermitian hntA,
      Matrix.hermitianPseudoInverse_of_not_isHermitian hA, smul_zero]

lemma nystromApprox_smul_right {p r : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin r) ℝ) {c : ℝ} (hc : c ≠ 0) :
    nystromApprox H (c • Ω) = nystromApprox H Ω := by
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  have hΩ : (c • Ω)ᵀ * H * (c • Ω) = (c * c) • (Ωᵀ * H * Ω) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [nystromApprox_def, nystromApprox_def, hΩ,
    hermitianPseudoInverse_smul_real (Ωᵀ * H * Ω) hc2, Matrix.mul_smul H c Ω,
    Matrix.transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show c * ((c * c)⁻¹ * c) = 1 by field_simp [hc], one_smul]

/-! ### 1. Matrix Loewner and Ridge-Filter Helpers -/

private lemma posDef_add_smul_one {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ) : (A + ρ • 1).PosDef := by
  rw [add_comm]; exact (Matrix.PosDef.one.smul hρ).add_posSemidef hA

private lemma isSymm_cfcSqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

lemma norm_le_iff_neg_smul_le_and_le_smul {p : ℕ} [NeZero p]
    {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm) (s : ℝ) :
    ‖X‖ ≤ s ↔ -(s • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤ X ∧ X ≤ s • 1 := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (NeZero.pos p)
  rw [hX.norm_le_iff_lambdaMax_le s, hX.lambdaMax_le_iff_le_smul_one s,
    hX.neg.lambdaMax_le_iff_le_smul_one s]
  refine and_comm.trans (and_congr_left fun _ ↦ ?_)
  rw [Matrix.le_iff, Matrix.le_iff, sub_neg_eq_add, sub_neg_eq_add, add_comm]

private lemma smul_le_smul_left_of_nonneg {p : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {X Y : Matrix (Fin p) (Fin p) ℝ} (hXY : X ≤ Y) : c • X ≤ c • Y := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hXY).smul hc

lemma ridgeFilter_props {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) :
    let D_σ := H * (H + σ • 1)⁻¹
    D_σ.PosSemidef ∧ D_σ ≤ 1 ∧ 1 - D_σ = σ • (H + σ • 1)⁻¹ ∧ (1 - D_σ).PosDef ∧
      H * (H + σ • 1)⁻¹ = (H + σ • 1)⁻¹ * H := by
  intro D_σ
  have hH_herm : H.IsHermitian := hH.isHermitian
  have hHσ_pd : (H + σ • 1).PosDef := posDef_add_smul_one hH hσ
  have hHσ_det : IsUnit (H + σ • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hHσ_pd.isUnit
  have hspec_nn : ∀ x ∈ spectrum ℝ H, 0 ≤ x := fun x hx ↦ by
    rw [hH_herm.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact hH.eigenvalues_nonneg i
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ H) := H.finite_real_spectrum.continuousOn f
  have hden : ∀ x ∈ spectrum ℝ H, x + σ ≠ 0 := fun x hx ↦ by linarith [hspec_nn x hx]
  have hadd_cfc : cfc (fun x : ℝ ↦ x + σ) H = H + σ • 1 := by
    rw [cfc_add H (fun x : ℝ ↦ x) (fun _ : ℝ ↦ σ) (hcont _) (hcont _),
      cfc_id' ℝ H hH_herm.isSelfAdjoint, cfc_const σ H hH_herm.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hinv_cfc : (H + σ • 1)⁻¹ = cfc (fun x : ℝ ↦ (x + σ)⁻¹) H := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hadd_cfc,
      cfc_inv (fun x : ℝ ↦ x + σ) H hden (hcont _) hH_herm.isSelfAdjoint]
  have hD_cfc : D_σ = cfc (fun x : ℝ ↦ x * (x + σ)⁻¹) H := by
    change H * (H + σ • 1)⁻¹ = _; rw [hinv_cfc, hH_herm.mul_cfc]
  have hD_psd : D_σ.PosSemidef := by
    rw [hD_cfc, ← Matrix.nonneg_iff_posSemidef]
    exact cfc_nonneg fun x hx ↦
      mul_nonneg (hspec_nn x hx) (inv_nonneg.mpr (by linarith [hspec_nn x hx]))
  have h1D_eq : 1 - D_σ = σ • (H + σ • 1)⁻¹ := by
    change 1 - H * (H + σ • 1)⁻¹ = σ • (H + σ • 1)⁻¹
    have h1 : (H + σ • 1) * (H + σ • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hHσ_det
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    exact sub_eq_of_eq_add' h1.symm
  have h1D_pd : (1 - D_σ).PosDef := h1D_eq ▸ hHσ_pd.inv.smul hσ
  have hH_comm : H * (H + σ • 1)⁻¹ = (H + σ • 1)⁻¹ * H := by
    rw [hinv_cfc, hH_herm.mul_cfc, hH_herm.cfc_mul]
    exact cfc_congr fun x _ ↦ mul_comm x _
  exact ⟨hD_psd, Matrix.le_iff.mpr h1D_pd.posSemidef, h1D_eq, h1D_pd, hH_comm⟩

/-! ### 2. Deterministic Alaoui–Mahoney Regularized Nyström Error Bound (`lem:reg_nys_err_bnd`) -/

section AlaouiMahoneyNystrom

private lemma posSemidef_fromBlocks_nystrom {p r : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) (Ω : Matrix (Fin p) (Fin r) ℝ) :
    (Matrix.fromBlocks H (H * Ω) (H * Ω)ᵀ (Ωᵀ * H * Ω)).PosSemidef := by
  let P : Matrix (Fin p) (Fin p ⊕ Fin r) ℝ :=
    Matrix.of fun k j ↦ Sum.elim (fun j₁ : Fin p ↦ if k = j₁ then (1 : ℝ) else 0)
      (fun j₂ : Fin r ↦ Ω k j₂) j
  have hHP : Pᴴ * H * P = Matrix.fromBlocks H (H * Ω) (H * Ω)ᵀ (Ωᵀ * H * Ω) := by
    have hHT : Hᵀ = H := (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).eq
    ext (i | i) (j | j)
    · change (Pᵀ * H * P) (Sum.inl i) (Sum.inl j) = H i j
      simp [P, Matrix.mul_apply, Function.swap]
    · change (Pᵀ * H * P) (Sum.inl i) (Sum.inr j) = (H * Ω) i j
      simp [P, Matrix.mul_apply, Function.swap]
    · change (Pᵀ * H * P) (Sum.inr i) (Sum.inl j) = (H * Ω)ᵀ i j
      rw [Matrix.transpose_mul, hHT]; simp [P, Matrix.mul_apply, Function.swap]
    · change (Pᵀ * H * P) (Sum.inr i) (Sum.inr j) = (Ωᵀ * H * Ω) i j
      simp [P, Matrix.mul_apply, Function.swap, Finset.sum_mul, mul_assoc]
  exact hHP ▸ hH.conjTranspose_mul_mul_same P

/-- The Nyström approximation error `H - nystromApprox H Ω` is positive semidefinite for any
positive-semidefinite matrix `H` and sketch matrix `Ω` (via Albert's generalized Schur
complement). -/
theorem nystromApprox_error_nonneg {p r : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    (Ω : Matrix (Fin p) (Fin r) ℝ) :
    (0 : Matrix (Fin p) (Fin p) ℝ) ≤ H - nystromApprox H Ω := by
  rw [Matrix.nonneg_iff_posSemidef]
  exact ((Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂
    (A := H) (B := H * Ω) (D := Ωᵀ * H * Ω)).mp (posSemidef_fromBlocks_nystrom hH Ω)).2.2

/-- The Nyström approximation is Loewner dominated by `H`: `nystromApprox H Ω ≤ H` for any
positive-semidefinite matrix `H` and sketch matrix `Ω`. -/
theorem nystromApprox_le {p r : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    (Ω : Matrix (Fin p) (Fin r) ℝ) :
    nystromApprox H Ω ≤ H :=
  sub_nonneg.mp (nystromApprox_error_nonneg hH Ω)

/-- The regularized Nyström approximation is Loewner dominated by the unregularized Nyström
approximation: `regularizedNystrom H Ω σ ≤ nystromApprox H Ω` for `H.PosSemidef` and
`σ > 0`. -/
theorem regularizedNystrom_le_nystromApprox {p r : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) (Ω : Matrix (Fin p) (Fin r) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    regularizedNystrom H Ω σ ≤ nystromApprox H Ω := by
  let A : Matrix (Fin r) (Fin r) ℝ := Ωᵀ * H * Ω
  have hA_psd : A.PosSemidef := by
    simpa only [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same Ω
  have hA_herm : A.IsHermitian := hA_psd.isHermitian
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hspec_nn : ∀ x ∈ spectrum ℝ A, 0 ≤ x := fun x hx ↦ by
    rw [hA_herm.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact hA_psd.eigenvalues_nonneg i
  have hden : ∀ x ∈ spectrum ℝ A, x + σ ≠ 0 := fun x hx ↦ by linarith [hspec_nn x hx]
  have hadd_cfc : cfc (fun x : ℝ ↦ x + σ) A = A + σ • 1 := by
    rw [cfc_add A (fun x : ℝ ↦ x) (fun _ : ℝ ↦ σ) (hcont _) (hcont _),
      cfc_id' ℝ A hA_herm.isSelfAdjoint, cfc_const σ A hA_herm.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hinv_cfc : (A + σ • 1)⁻¹ = cfc (fun x : ℝ ↦ (x + σ)⁻¹) A := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hadd_cfc,
      cfc_inv (fun x : ℝ ↦ x + σ) A hden (hcont _) hA_herm.isSelfAdjoint]
  let E : Matrix (Fin r) (Fin r) ℝ := cfc (fun x : ℝ ↦ x ^ 2 * x⁻¹ - x ^ 2 * (x + σ)⁻¹) A
  have hE_psd : E.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    refine cfc_nonneg fun x hx ↦ ?_
    rcases (hspec_nn x hx).eq_or_lt with rfl | hx_pos
    · simp
    · rw [sub_nonneg]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hx_pos (by linarith)) (sq_nonneg x)
  let R : Matrix (Fin r) (Fin p) ℝ := A.hermitianPseudoInverse * (H * Ω)ᵀ
  have habs : A * R = (H * Ω)ᵀ := by
    have hker := ((Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂
      (A := H) (B := H * Ω) (D := A)).mp (posSemidef_fromBlocks_nystrom hH Ω)).2.1
    have hright : (H * Ω) * (A * A.hermitianPseudoInverse) = H * Ω := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hker; exact hker.symm
    have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA_herm).eq
    have hpT : A.hermitianPseudoInverseᵀ = A.hermitianPseudoInverse :=
      (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_hermitianPseudoInverse A)).eq
    have htr := congrArg Matrix.transpose hright
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hpT, hAT,
      ← (Matrix.commute_hermitianPseudoInverse A).eq, Matrix.mul_assoc] at htr
    exact htr
  have habsT : Rᵀ * A = H * Ω := by
    have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA_herm).eq
    simpa only [Matrix.transpose_mul, hAT, Matrix.transpose_transpose] using
      congrArg Matrix.transpose habs
  have hmid : A * A.hermitianPseudoInverse * A - A * (A + σ • 1)⁻¹ * A = E := by
    rw [Matrix.hermitianPseudoInverse_def, hinv_cfc, hA_herm.mul_cfc, hA_herm.cfc_mul,
      hA_herm.mul_cfc, hA_herm.cfc_mul, ← cfc_sub _ _ A (hcont _) (hcont _)]
    exact cfc_congr fun x _ ↦ by ring
  have hdiff : nystromApprox H Ω - regularizedNystrom H Ω σ = Rᵀ * E * R := by
    rw [nystromApprox_def, regularizedNystrom_def, ← hmid]
    change (H * Ω) * A.hermitianPseudoInverse * (H * Ω)ᵀ -
      (H * Ω) * (A + σ • 1)⁻¹ * (H * Ω)ᵀ = Rᵀ * (A * A.hermitianPseudoInverse * A -
        A * (A + σ • 1)⁻¹ * A) * R
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc (H * Ω) * A.hermitianPseudoInverse * (H * Ω)ᵀ
          = (Rᵀ * A) * A.hermitianPseudoInverse * (A * R) := by rw [habsT, habs]
        _ = Rᵀ * (A * A.hermitianPseudoInverse * A) * R := by simp only [Matrix.mul_assoc]
    · calc (H * Ω) * (A + σ • 1)⁻¹ * (H * Ω)ᵀ
          = (Rᵀ * A) * (A + σ • 1)⁻¹ * (A * R) := by rw [habsT, habs]
        _ = Rᵀ * (A * (A + σ • 1)⁻¹ * A) * R := by simp only [Matrix.mul_assoc]
  rw [Matrix.le_iff, hdiff]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hE_psd.conjTranspose_mul_mul_same R

/-- **Alaoui–Mahoney Resolvent Factorization Identity**: for `H.PosSemidef`, `σ > 0`, and
`D_σ = H * (H + σ • 1)⁻¹`,
`H - regularizedNystrom H Ω σ = σ • (D_σ^{1/2} (D_σ^{1/2} Ω Ωᵀ D_σ^{1/2} + (1 - D_σ))⁻¹ D_σ^{1/2})`.
-/
theorem sub_regularizedNystrom_eq_smul_cfcSqrt {p r : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) (Ω : Matrix (Fin p) (Fin r) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let D_σ := H * (H + σ • 1)⁻¹
    H - regularizedNystrom H Ω σ =
      σ • (CFC.sqrt D_σ *
        (CFC.sqrt D_σ * Ω * Ωᵀ * CFC.sqrt D_σ + (1 - D_σ))⁻¹ * CFC.sqrt D_σ) := by
  intro D_σ
  have hHT : Hᵀ = H := (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).eq
  have hHσ_det : IsUnit (H + σ • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_smul_one hH hσ).isUnit
  have ⟨hD_psd, _, h1D_eq, h1D_pd, hH_comm⟩ := ridgeFilter_props hH hσ
  let R := CFC.sqrt D_σ
  have hR_symm : R.IsSymm := isSymm_cfcSqrt D_σ
  have hR_sq : R * R = D_σ := CFC.sqrt_mul_sqrt_self D_σ hD_psd.nonneg
  let K : Matrix (Fin p) (Fin p) ℝ := R * Ω * Ωᵀ * R + (1 - D_σ)
  have hK_pd : K.PosDef := by
    have heq : R * Ω * Ωᵀ * R = (R * Ω) * (R * Ω)ᴴ := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        hR_symm.eq, Matrix.mul_assoc]
    exact h1D_pd.posSemidef_add (heq ▸ Matrix.posSemidef_self_mul_conjTranspose (R * Ω))
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  let G : Matrix (Fin r) (Fin r) ℝ := Ωᵀ * H * Ω + σ • 1
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp <|
    (posDef_add_smul_one (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hH.conjTranspose_mul_mul_same Ω) hσ).isUnit
  have h1D_mul : (1 - D_σ) * (H + σ • 1) = σ • 1 := by
    rw [h1D_eq, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hHσ_det]
  have hR_comm_H : R * H = H * R := by
    have hDH : D_σ * H = H * D_σ := by
      change H * (H + σ • 1)⁻¹ * H = H * (H * (H + σ • 1)⁻¹); rw [Matrix.mul_assoc, ← hH_comm]
    have hR_eq : R = cfc Real.sqrt D_σ := by
      change CFC.sqrt D_σ = _; rw [CFC.sqrt_eq_real_sqrt D_σ hD_psd.nonneg, cfcₙ_eq_cfc]
    rw [hR_eq]; exact hD_psd.isHermitian.cfc_mul_eq_mul_cfc hD_psd.isHermitian hDH Real.sqrt
  have hR_Hσ_R : R * (H + σ • 1) * R = H := by
    have hR_comm_Hσ : R * (H + σ • 1) = (H + σ • 1) * R := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, hR_comm_H]
    rw [hR_comm_Hσ, Matrix.mul_assoc, hR_sq]
    change (H + σ • 1) * (H * (H + σ • 1)⁻¹) = H
    rw [hH_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHσ_det, Matrix.one_mul]
  let B : Matrix (Fin p) (Fin p) ℝ := H + σ • 1
  have hintertwine : K * (B * R * Ω) = R * Ω * G := by
    calc K * (B * R * Ω)
        = R * Ω * (Ωᵀ * (R * B * R) * Ω) + ((1 - D_σ) * B) * R * Ω := by
          simp only [K, B, Matrix.add_mul, Matrix.mul_assoc]
      _ = R * Ω * (Ωᵀ * H * Ω) + (σ • 1) * R * Ω := by rw [hR_Hσ_R, h1D_mul]
      _ = R * Ω * G := by
          simp only [G, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_one]
  have hpush : H * Ω * G⁻¹ = R * K⁻¹ * R * Ω := by
    have h1 : B * R * Ω = K⁻¹ * (R * Ω * G) := by
      rw [← hintertwine, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mul]
    have h2 : B * R * Ω * G⁻¹ = K⁻¹ * R * Ω := by
      rw [h1, Matrix.mul_assoc, Matrix.mul_assoc (R * Ω), Matrix.mul_nonsing_inv _ hG_det,
        Matrix.mul_one, ← Matrix.mul_assoc]
    calc H * Ω * G⁻¹ = (R * B * R) * Ω * G⁻¹ := by rw [hR_Hσ_R]
      _ = R * (B * R * Ω * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = R * K⁻¹ * R * Ω := by rw [h2]; simp only [Matrix.mul_assoc]
  have hKBR : K * (B * R) = R * Ω * (H * Ω)ᵀ + σ • R := by
    calc K * (B * R)
        = R * Ω * (Ωᵀ * (R * B * R)) + ((1 - D_σ) * B) * R := by
          simp only [K, B, Matrix.add_mul, Matrix.mul_assoc]
      _ = R * Ω * (Ωᵀ * H) + (σ • 1) * R := by rw [hR_Hσ_R, h1D_mul]
      _ = R * Ω * (H * Ω)ᵀ + σ • R := by
          rw [Matrix.transpose_mul, hHT, Matrix.smul_mul, Matrix.one_mul]
  refine sub_eq_of_eq_add' ?_
  calc H = R * B * R := hR_Hσ_R.symm
    _ = R * (K⁻¹ * (K * (B * R))) := by
        rw [← Matrix.mul_assoc K⁻¹, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mul,
          Matrix.mul_assoc]
    _ = R * (K⁻¹ * (R * Ω * (H * Ω)ᵀ + σ • R)) := by rw [hKBR]
    _ = (R * K⁻¹ * R * Ω) * (H * Ω)ᵀ + σ • (R * K⁻¹ * R) := by
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    _ = regularizedNystrom H Ω σ + σ • (R * K⁻¹ * R) := by
        rw [← hpush, regularizedNystrom_def]

/-- **Alaoui–Mahoney Regularized Nyström Error Bound (`lem:reg_nys_err_bnd`)**:
for any positive-semidefinite matrix `H : Matrix (Fin p) (Fin p) ℝ`, `σ > 0`,
`D_σ = H * (H + σ • 1)⁻¹`, and sketch matrix `Ω : Matrix (Fin p) (Fin r) ℝ`, if
`‖CFC.sqrt D_σ * Ω * Ωᵀ * CFC.sqrt D_σ - D_σ‖ ≤ η_tilde` with `η_tilde < 1`, then
`‖H - nystromApprox H Ω‖ ≤ σ / (1 - η_tilde)`. -/
theorem norm_sub_nystromApprox_le {p r : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    (Ω : Matrix (Fin p) (Fin r) ℝ) {σ η_tilde : ℝ} (hσ : 0 < σ) (hη_lt : η_tilde < 1)
    (happrox :
      let D_σ := H * (H + σ • 1)⁻¹
      ‖CFC.sqrt D_σ * Ω * Ωᵀ * CFC.sqrt D_σ - D_σ‖ ≤ η_tilde) :
    ‖H - nystromApprox H Ω‖ ≤ σ / (1 - η_tilde) := by
  have h1η_pos : 0 < 1 - η_tilde := sub_pos.mpr hη_lt
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Subsingleton.elim (H - nystromApprox H Ω) 0, norm_zero]
    exact div_nonneg hσ.le h1η_pos.le
  have _ : NeZero p := ⟨hp.ne'⟩
  have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  let D_σ : Matrix (Fin p) (Fin p) ℝ := H * (H + σ • 1)⁻¹
  have ⟨hD_psd, hD_le1, _, _, _⟩ := ridgeFilter_props hH hσ
  let R := CFC.sqrt D_σ
  have hR_symm : R.IsSymm := isSymm_cfcSqrt D_σ
  have hR_sq : R * R = D_σ := CFC.sqrt_mul_sqrt_self D_σ hD_psd.nonneg
  let K : Matrix (Fin p) (Fin p) ℝ := R * Ω * Ωᵀ * R + (1 - D_σ)
  have hK_symm : K.IsSymm := by
    have h1 : (R * Ω * Ωᵀ * R).IsSymm := by
      rw [Matrix.IsSymm]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm.eq, Matrix.mul_assoc]
    exact h1.add (Matrix.isSymm_one.sub (Matrix.isHermitian_iff_isSymm.mp hD_psd.isHermitian))
  have hK_sub_one : K - 1 = R * Ω * Ωᵀ * R - D_σ := by
    change R * Ω * Ωᵀ * R + (1 - D_σ) - 1 = _; abel
  obtain ⟨hlow, _⟩ := (norm_le_iff_neg_smul_le_and_le_smul (hK_symm.sub Matrix.isSymm_one)
    η_tilde).mp (hK_sub_one ▸ happrox)
  have hK_ge : (1 - η_tilde) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ K := by
    rw [sub_smul, one_smul, Matrix.le_iff]
    exact (show K - (1 - η_tilde • 1) = K - 1 - -(η_tilde • 1) by abel) ▸ Matrix.le_iff.mp hlow
  have hK_inv_le : K⁻¹ ≤ (1 - η_tilde)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hinv := (Matrix.PosDef.one.smul h1η_pos).inv_le_inv hK_ge
    have hsmul_inv : ((1 - η_tilde) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
        (1 - η_tilde)⁻¹ • 1 :=
      Matrix.inv_eq_right_inv (by simp [smul_smul, inv_mul_cancel₀ h1η_pos.ne'])
    rwa [hsmul_inv] at hinv
  have hE_psd : (H - nystromApprox H Ω).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (nystromApprox_error_nonneg hH Ω)
  have hRKR_le : R * K⁻¹ * R ≤ (1 - η_tilde)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hconj := (Matrix.le_iff.mp hK_inv_le).conjTranspose_mul_mul_same R
    have hRT : Rᴴ = R := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm.eq]
    have h1 : R * K⁻¹ * R ≤ (1 - η_tilde)⁻¹ • D_σ := by
      rw [hRT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hR_sq] at hconj
      exact Matrix.le_iff.mpr hconj
    exact h1.trans (by simpa only [one_smul] using
      smul_le_smul_left_of_nonneg (inv_nonneg.mpr h1η_pos.le) hD_le1)
  have hE_le_bound : H - nystromApprox H Ω ≤ (σ / (1 - η_tilde)) • 1 := by
    calc H - nystromApprox H Ω
        ≤ H - regularizedNystrom H Ω σ :=
          sub_le_sub_left (regularizedNystrom_le_nystromApprox hH Ω hσ) H
      _ = σ • (R * K⁻¹ * R) := sub_regularizedNystrom_eq_smul_cfcSqrt hH Ω hσ
      _ ≤ σ • ((1 - η_tilde)⁻¹ • 1) := smul_le_smul_left_of_nonneg hσ.le hRKR_le
      _ = (σ / (1 - η_tilde)) • 1 := by rw [smul_smul, div_eq_mul_inv]
  rw [← hE_psd.lambdaMax_eq_norm,
    (Matrix.isHermitian_iff_isSymm.mp hE_psd.isHermitian).lambdaMax_le_iff_le_smul_one]
  exact hE_le_bound

end AlaouiMahoneyNystrom

end Papers.arxiv_2309_02014
