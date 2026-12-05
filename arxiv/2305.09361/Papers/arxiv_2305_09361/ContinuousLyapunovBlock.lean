module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import Papers.arxiv_2305_09361.DiscreteLyapunovSolvability
public import Papers.arxiv_2305_09361.ExtendedBlockKrylovDecomp

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Extended Tensor Block Krylov Method for Continuous-Time Lyapunov Equations

This module formalizes the continuous-time tensor Lyapunov theory and extended tensor block Arnoldi
(ETBAA) projection method described in the concluding remark of Section 5.2 (lines 1044–1046) of
Hamadi, Jbilou, and Ratnani, *A model reduction method for large-scale linear multidimensional
dynamical systems* (`arXiv:2305.09361v1`), inside `namespace Papers.arxiv_2305_09361` under
standard Lean axioms:

1. **Unique Solvability, Symmetry, and `PosDef` Bridge for Continuous-Time Lyapunov Equations**:
   `existsUnique_matrix_contLyapunov`, `matrix_contLyapunov_transpose_eq_self`,
   `existsUnique_tensor_contLyapunov`, `tensor_contLyapunov_transpose_eq_self`,
   `existsUnique_tensor4_contLyapunov`, and `contLyapunov_transpose_eq_self` under pairwise
   eigenvalue sum non-resonance `∀ μ ν ∈ spec(A), μ + ν ≠ 0`, together with `psiUnfold4_posDef_iff`,
   Hurwitz spectral negativity `isTensorEigenvalue4_re_lt_zero_of_negPosDef`, and the explicit
   `Matrix.lyapunovSolve` bridge `lyapunovSolve_psiUnfold4_contLyapunov` and
   `existsUnique_tensor4_contLyapunov_of_negPosDef` when `(-A).PosDef`.
2. **ETBAA Galerkin Projection and Exact Residual Norm**:
   `contBlockLyapApprox`, `contBlockLyapRes`, `etbaaBasis_transpose_mul_B`,
   `contBlockLyap_galerkin_iff`, `contBlockLyap_galerkin_iff_etbaaE1`, exact residual identities
   `contBlockLyap_res_eq` and `contBlockLyap_res_eq_succ_basis` (with vanishing `(1, 1)` and
   `(2, 2)` diagonal blocks in `contBlockLyapResCore`), general Frobenius residual norm
   `contBlockLyap_res_norm_eq_general`, Simoncini's `√2` residual norm formula
   `contBlockLyap_res_norm_eq`, spectral corollary `contBlockLyap_res_norm_eq_of_eig`, and
   projected stability preservation `etbaaT_negPosDef` /
   `contBlockLyap_existsUnique_reduced_of_negPosDef`.
3. **Minus-Sign Erratum Obstruction and Concrete Multi-Input Hurwitz Witness**:
   `not_exists_contLyap_minus_of_isSymm` and `contLyap_minus_sign_counterexample` refuting the
   printed sign `𝒜 * 𝒳 - 𝒳 * 𝒜ᵀ = ℬ * ℬᵀ` on symmetric Hurwitz tensors, plus
   `contBlockLyap_witness` exhibiting a coupled non-diagonal symmetric negative-definite
   multi-input (`K₁ * K₂ = 2 > 1`, `m = 1`) system satisfying all ETBAA and continuous-time
   Lyapunov conclusions jointly.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 5.2 Remark
(lines 1044–1046):
* Continuous-time tensor Lyapunov solvability and `Matrix.lyapunovSolve` bridge:
  `existsUnique_tensor4_contLyapunov`, `contLyapunov_transpose_eq_self`,
  `lyapunovSolve_psiUnfold4_contLyapunov`, `existsUnique_tensor4_contLyapunov_of_negPosDef`.
* ETBAA Galerkin projection and residual norm: `contBlockLyapApprox`, `contBlockLyapRes`,
  `contBlockLyap_galerkin_iff`, `contBlockLyap_res_eq`, `contBlockLyap_res_norm_eq_general`,
  `contBlockLyap_res_norm_eq`, `contBlockLyap_res_norm_eq_of_eig`.

## Formalization Notes

* Section 5.2 Remark (`arXiv:2305.09361v1`, line 1045) writes the continuous-time Lyapunov equation
  as `𝒜 * 𝒳 - 𝒳 * 𝒜ᵀ = ℬ * ℬᵀ`, whereas continuous-time MLTI systems `x'(t) = 𝒜 * x(t) + ℬ * u(t)`
  yield `𝒜 * 𝒳 + 𝒳 * 𝒜ᵀ + ℬ * ℬᵀ = 0` (equivalently `(-𝒜) * 𝒳 + 𝒳 * (-𝒜)ᵀ = ℬ * ℬᵀ`). Whenever
  `𝒜 = 𝒜ᵀ` and `ℬ ≠ 0`, `tr(𝒜 * 𝒳 - 𝒳 * 𝒜ᵀ) = 0 < ‖ℬ‖² = tr(ℬ * ℬᵀ)`, so the printed equation has
  no solution (`contLyap_minus_sign_counterexample`), while `𝒜 * 𝒳 + 𝒳 * 𝒜ᵀ + ℬ * ℬᵀ = 0` admits a
  unique symmetric solution (`existsUnique_tensor4_contLyapunov_of_negPosDef`).
-/

public section

namespace Papers.arxiv_2305_09361

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Unique Solvability, Symmetry, and `PosDef` Bridge -/

private lemma spectrum_transpose_eq_cont {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    spectrum ℂ Aᵀ = spectrum ℂ A := by
  ext μ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have htr : (algebraMap ℂ (Matrix ι ι ℂ) μ - A)ᵀ = algebraMap ℂ (Matrix ι ι ℂ) μ - Aᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  rw [← htr, Matrix.det_transpose]

/-- Under pairwise eigenvalue sum non-resonance `∀ μ ν ∈ spec(A), μ + ν ≠ 0`, the continuous-time
matrix Lyapunov equation `A * X + X * Aᵀ = Q` admits a unique solution `X` for every `Q`. -/
theorem existsUnique_matrix_contLyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (hspec : ∀ μ ν : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofRealHom) →
      ν ∈ spectrum ℂ (A.map Complex.ofRealHom) → μ + ν ≠ 0)
    (Q : Matrix ι ι ℝ) :
    ∃! X : Matrix ι ι ℝ, A * X + X * Aᵀ = Q := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun X ↦ A * X + X * Aᵀ
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add] }
  have hker : ∀ X : Matrix ι ι ℝ, L X = 0 → X = 0 := by
    intro X hX
    let Aℂ : Matrix ι ι ℂ := A.map Complex.ofRealHom
    let Xℂ : Matrix ι ι ℂ := X.map Complex.ofRealHom
    have hXℂ_eq : Aℂ * Xℂ + Xℂ * Aℂᵀ = 0 := by
      have h := congrArg Complex.ofRealHom.mapMatrix hX
      change Complex.ofRealHom.mapMatrix (A * X + X * Aᵀ) = 0 at h
      rw [map_add, map_mul, map_mul] at h
      simpa [Aℂ, Xℂ, Matrix.transpose_map] using h
    let f : Module.End ℂ (ι → ℂ) := Matrix.toLin' Aℂᵀ
    have hgen_zero : ∀ k : ℕ, ∀ μ : ℂ, ∀ v : ι → ℂ,
        v ∈ f.genEigenspace μ k → Xℂ *ᵥ v = 0 := by
      intro k
      induction k with
      | zero =>
        intro μ v hv
        have hv0 : v = 0 := by simpa [Module.End.mem_genEigenspace_nat] using hv
        simp [hv0]
      | succ k ih =>
        intro μ v hv
        have hv_pow : ((f - μ • 1) ^ (k + 1)) v = 0 := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv
          exact hv
        let w : ι → ℂ := (f - μ • 1) v
        have hw_mem : w ∈ f.genEigenspace μ k := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
          change ((f - μ • 1) ^ k) ((f - μ • 1) v) = 0
          rw [← mul_apply_eq_comp, ← pow_succ]
          exact hv_pow
        have hw_zero : Xℂ *ᵥ w = 0 := ih μ w hw_mem
        have hXv_mul : Xℂ *ᵥ (Aℂᵀ *ᵥ v) = μ • (Xℂ *ᵥ v) := by
          have hw_def : w = Aℂᵀ *ᵥ v - μ • v := rfl
          rw [hw_def, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at hw_zero
          exact hw_zero
        have hAXv : Aℂ *ᵥ (Xℂ *ᵥ v) = (-μ) • (Xℂ *ᵥ v) := by
          have hsum0 : Aℂ *ᵥ (Xℂ *ᵥ v) + μ • (Xℂ *ᵥ v) = 0 := by
            calc
              Aℂ *ᵥ (Xℂ *ᵥ v) + μ • (Xℂ *ᵥ v)
                  = Aℂ *ᵥ (Xℂ *ᵥ v) + Xℂ *ᵥ (Aℂᵀ *ᵥ v) := by rw [hXv_mul]
              _ = (Aℂ * Xℂ + Xℂ * Aℂᵀ) *ᵥ v := by
                    simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec]
              _ = 0 := by rw [hXℂ_eq, Matrix.zero_mulVec]
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hsum0
        by_contra hy0
        have hv0 : v ≠ 0 := fun h ↦ hy0 (by rw [h, Matrix.mulVec_zero])
        have hμ_gen : f.HasGenEigenvalue μ (k + 1) := by
          rw [Module.End.hasGenEigenvalue_iff, ne_eq, Submodule.eq_bot_iff]
          exact fun hbot ↦ hv0 (hbot v hv)
        have hμ_spec : μ ∈ spectrum ℂ Aℂ := by
          rw [← spectrum_transpose_eq_cont, ← Matrix.spectrum_toLin',
            ← Module.End.hasEigenvalue_iff_mem_spectrum]
          exact Module.End.hasEigenvalue_of_hasGenEigenvalue hμ_gen
        have hneg_spec : -μ ∈ spectrum ℂ Aℂ := by
          rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
          exact ⟨Xℂ *ᵥ v, hy0, hAXv⟩
        exact hspec (-μ) μ hneg_spec hμ_spec (neg_add_cancel μ)
    have hmax : ∀ μ : ℂ, f.maxGenEigenspace μ ≤ LinearMap.ker (Matrix.toLin' Xℂ) := by
      intro μ v hv
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ v).mp hv
      have hvk : v ∈ f.genEigenspace μ k := by
        rwa [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
      exact hgen_zero k μ v hvk
    have htop : ⊤ ≤ LinearMap.ker (Matrix.toLin' Xℂ) := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
      exact iSup_le hmax
    have hXℂ_zero : ∀ v : ι → ℂ, Xℂ *ᵥ v = 0 := fun v ↦
      LinearMap.mem_ker.mp (htop trivial)
    ext i j
    have hij := congrFun (hXℂ_zero (Pi.single j 1)) i
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.zero_apply] at hij
    exact Complex.ofReal_eq_zero.mp (by simpa [Xℂ] using hij)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact hker
  obtain ⟨X, hXQ⟩ := LinearMap.injective_iff_surjective.mp hinj Q
  exact ⟨X, hXQ, fun Y hYQ ↦ hinj (hYQ.trans hXQ.symm)⟩

/-- Under pairwise eigenvalue sum non-resonance `∀ μ ν ∈ spec(A), μ + ν ≠ 0`, if `Q` is symmetric
and `A * X + X * Aᵀ = Q`, then `X` is symmetric (`Xᵀ = X`). -/
theorem matrix_contLyapunov_transpose_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (hspec : ∀ μ ν : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofRealHom) →
      ν ∈ spectrum ℂ (A.map Complex.ofRealHom) → μ + ν ≠ 0)
    {Q X : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (hX : A * X + X * Aᵀ = Q) :
    Xᵀ = X := by
  have hXt : A * Xᵀ + Xᵀ * Aᵀ = Q := by
    calc
      A * Xᵀ + Xᵀ * Aᵀ = (X * Aᵀ + A * X)ᵀ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      _ = (A * X + X * Aᵀ)ᵀ := by rw [add_comm]
      _ = Qᵀ := by rw [hX]
      _ = Q := hQ
  obtain ⟨_, _, huniq⟩ := existsUnique_matrix_contLyapunov A hspec Q
  exact (huniq Xᵀ hXt).trans (huniq X hX).symm

/-- Unique solvability of the continuous-time tensor Lyapunov equation `A * X + X * Aᵀ = Q` on
general multi-mode square tensors `Tensor J J ℝ` under pairwise eigenvalue sum non-resonance. -/
theorem existsUnique_tensor_contLyapunov {N : ℕ} {J : Fin N → ℕ}
    (A : Tensor J J ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue A μ → IsTensorEigenvalue A ν → μ + ν ≠ 0)
    (Q : Tensor J J ℝ) :
    ∃! X : Tensor J J ℝ, A * X + X * Aᵀ = Q :=
  existsUnique_matrix_contLyapunov A
    (fun μ ν hμ hν ↦ hspec μ ν ((isTensorEigenvalue_iff_mem_spectrum A μ).mpr hμ)
      ((isTensorEigenvalue_iff_mem_spectrum A ν).mpr hν))
    Q

/-- Transpose symmetry for solutions to `A * X + X * Aᵀ = Q` on general `Tensor J J ℝ`. -/
theorem tensor_contLyapunov_transpose_eq_self {N : ℕ} {J : Fin N → ℕ}
    (A : Tensor J J ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue A μ → IsTensorEigenvalue A ν → μ + ν ≠ 0)
    {Q X : Tensor J J ℝ} (hQ : Qᵀ = Q) (hX : A * X + X * Aᵀ = Q) :
    Xᵀ = X :=
  matrix_contLyapunov_transpose_eq_self A
    (fun μ ν hμ hν ↦ hspec μ ν ((isTensorEigenvalue_iff_mem_spectrum A μ).mpr hμ)
      ((isTensorEigenvalue_iff_mem_spectrum A ν).mpr hν))
    hQ hX

/-- Unique solvability of the 4th-order continuous-time tensor Lyapunov equation
`A * X + X * Aᵀ = Q` under pairwise eigenvalue sum non-resonance. -/
theorem existsUnique_tensor4_contLyapunov {J₁ J₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) μ →
      IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) ν → μ + ν ≠ 0)
    (Q : Tensor4 J₁ J₂ J₁ J₂ ℝ) :
    ∃! X : Tensor4 J₁ J₂ J₁ J₂ ℝ, A * X + X * Aᵀ = Q :=
  existsUnique_matrix_contLyapunov A
    (fun μ ν hμ hν ↦ hspec μ ν ((isTensorEigenvalue4_iff_mem_spectrum A μ).mpr hμ)
      ((isTensorEigenvalue4_iff_mem_spectrum A ν).mpr hν))
    Q

/-- Transpose symmetry for 4th-order solutions to `A * X + X * Aᵀ = Q` under pairwise eigenvalue
sum non-resonance. -/
theorem contLyapunov_transpose_eq_self {J₁ J₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) μ →
      IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) ν → μ + ν ≠ 0)
    {Q X : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hQ : Qᵀ = Q) (hX : A * X + X * Aᵀ = Q) :
    Xᵀ = X :=
  matrix_contLyapunov_transpose_eq_self A
    (fun μ ν hμ hν ↦ hspec μ ν ((isTensorEigenvalue4_iff_mem_spectrum A μ).mpr hμ)
      ((isTensorEigenvalue4_iff_mem_spectrum A ν).mpr hν))
    hQ hX

/-- Column-major matricization `psiUnfold4` preserves and reflects positive definiteness. -/
theorem psiUnfold4_posDef_iff {J₁ J₂ : ℕ} (S : Tensor4 J₁ J₂ J₁ J₂ ℝ) :
    (psiUnfold4 J₁ J₂ J₁ J₂ ℝ S).PosDef ↔ S.PosDef := by
  rw [psiUnfold4_def]
  let e := (colMajorProdEquiv J₁ J₂).symm
  constructor
  · intro h
    have h' := h.submatrix e.symm.injective
    change ((S.submatrix e e).submatrix e.symm e.symm).PosDef at h'
    have hS : (S.submatrix e e).submatrix e.symm e.symm = S := by
      ext i j
      simp [e]
    rwa [hS] at h'
  · exact fun h ↦ h.submatrix e.injective

/-- Every complex eigenvalue of a matrix `A` with `(-A).PosDef` has strictly negative real part
(Hurwitz stability). -/
theorem negPosDef_re_lt_zero_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : (-A).PosDef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom)) :
    μ.re < 0 := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv0, hAv⟩ := hμ
  let x : ι → ℝ := fun i ↦ (v i).re
  let y : ι → ℝ := fun i ↦ (v i).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    ext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hre : (-A) *ᵥ x = (-μ.re) • x + μ.im • y := by
    ext i
    have hi := congrArg Complex.re (congrFun hAv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
      at hi ⊢
    dsimp only [x, y]
    linarith
  have him : (-A) *ᵥ y = (-μ.im) • x + (-μ.re) • y := by
    ext i
    have hi := congrArg Complex.im (congrFun hAv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
      at hi ⊢
    dsimp only [x, y]
    linarith
  have hquad_eq : dotProduct x ((-A) *ᵥ x) + dotProduct y ((-A) *ᵥ y) =
      (-μ.re) * (dotProduct x x + dotProduct y y) := by
    rw [hre, him, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm y x]
    ring
  have hquad_nonneg : ∀ z : ι → ℝ, 0 ≤ dotProduct z ((-A) *ᵥ z) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · exact le_of_lt (by simpa using hA.re_dotProduct_pos hz)
  have hquad_pos : 0 < dotProduct x ((-A) *ᵥ x) + dotProduct y ((-A) *ᵥ y) := by
    rcases hxy_ne with hx | hy
    · exact add_pos_of_pos_of_nonneg (by simpa using hA.re_dotProduct_pos hx) (hquad_nonneg y)
    · exact add_pos_of_nonneg_of_pos (hquad_nonneg x) (by simpa using hA.re_dotProduct_pos hy)
  have hnorm_pos : 0 < dotProduct x x + dotProduct y y := by
    have hnn : ∀ z : ι → ℝ, 0 ≤ dotProduct z z := fun z ↦
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
    have hpos_of_ne : ∀ {z : ι → ℝ}, z ≠ 0 → 0 < dotProduct z z := by
      intro z hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    rcases hxy_ne with hx | hy
    · exact add_pos_of_pos_of_nonneg (hpos_of_ne hx) (hnn y)
    · exact add_pos_of_nonneg_of_pos (hnn x) (hpos_of_ne hy)
  rw [hquad_eq] at hquad_pos
  have hneg_re : 0 < -μ.re := pos_of_mul_pos_left hquad_pos hnorm_pos.le
  linarith

/-- Every complex tensor eigenvalue of `A : Tensor4 J₁ J₂ J₁ J₂ ℝ` with `(-A).PosDef` has strictly
negative real part. -/
theorem isTensorEigenvalue4_re_lt_zero_of_negPosDef {J₁ J₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : (-A).PosDef) {μ : ℂ}
    (hμ : IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) μ) :
    μ.re < 0 :=
  negPosDef_re_lt_zero_of_mem_spectrum hA ((isTensorEigenvalue4_iff_mem_spectrum A μ).mp hμ)

/-- Explicit construction of the symmetric continuous-time tensor Lyapunov solution via
`Matrix.lyapunovSolve` on `psiUnfold4` when `(-A).PosDef`. -/
theorem lyapunovSolve_psiUnfold4_contLyapunov {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : (-A).PosDef) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ((psiUnfold4 J₁ J₂ J₁ J₂ ℝ).symm
      (Matrix.lyapunovSolve (-psiUnfold4 J₁ J₂ J₁ J₂ ℝ A)
        (psiUnfold4 J₁ J₂ J₁ J₂ ℝ (B * Bᵀ))))ᵀ =
      (psiUnfold4 J₁ J₂ J₁ J₂ ℝ).symm
        (Matrix.lyapunovSolve (-psiUnfold4 J₁ J₂ J₁ J₂ ℝ A)
          (psiUnfold4 J₁ J₂ J₁ J₂ ℝ (B * Bᵀ))) ∧
    A * (psiUnfold4 J₁ J₂ J₁ J₂ ℝ).symm
        (Matrix.lyapunovSolve (-psiUnfold4 J₁ J₂ J₁ J₂ ℝ A)
          (psiUnfold4 J₁ J₂ J₁ J₂ ℝ (B * Bᵀ))) +
      (psiUnfold4 J₁ J₂ J₁ J₂ ℝ).symm
        (Matrix.lyapunovSolve (-psiUnfold4 J₁ J₂ J₁ J₂ ℝ A)
          (psiUnfold4 J₁ J₂ J₁ J₂ ℝ (B * Bᵀ))) * Aᵀ + B * Bᵀ = 0 := by
  let S := -psiUnfold4 J₁ J₂ J₁ J₂ ℝ A
  let C := psiUnfold4 J₁ J₂ J₁ J₂ ℝ (B * Bᵀ)
  have hS : S.PosDef := by
    have hmap : S = psiUnfold4 J₁ J₂ J₁ J₂ ℝ (-A) := (map_neg (psiUnfold4 J₁ J₂ J₁ J₂ ℝ) A).symm
    rw [hmap, psiUnfold4_posDef_iff]
    exact hA
  have hC : C.IsSymm := by
    rw [Matrix.IsSymm, ← psiUnfold4_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hA_symm : Aᵀ = A := by
    have hneg_symm : (-A)ᵀ = -A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
    rw [Matrix.transpose_neg] at hneg_symm
    exact neg_inj.mp hneg_symm
  have hX_symm : (Matrix.lyapunovSolve S C).IsSymm := hS.isSymm_lyapunovSolve_of_isSymm hC
  have hX_eq : S * Matrix.lyapunovSolve S C + Matrix.lyapunovSolve S C * S = C :=
    hS.mul_lyapunovSolve_add C
  refine ⟨?_, ?_⟩
  · apply (psiUnfold4 J₁ J₂ J₁ J₂ ℝ).injective
    rw [psiUnfold4_transpose, (psiUnfold4 J₁ J₂ J₁ J₂ ℝ).apply_symm_apply]
    exact hX_symm
  · apply (psiUnfold4 J₁ J₂ J₁ J₂ ℝ).injective
    rw [map_zero, map_add, map_add, psiUnfold4_mul A, psiUnfold4_mul _ Aᵀ, hA_symm,
      (psiUnfold4 J₁ J₂ J₁ J₂ ℝ).apply_symm_apply]
    dsimp only [S, C] at hX_eq
    rw [Matrix.neg_mul, Matrix.mul_neg] at hX_eq
    ext p q
    have hpq := congr_fun (congr_fun hX_eq p) q
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hpq ⊢
    linarith

/-- For any symmetric negative-definite `A : Tensor4 J₁ J₂ J₁ J₂ ℝ` (`(-A).PosDef`) and input
tensor `B`, the continuous-time tensor Lyapunov equation `A * X + X * Aᵀ + B * Bᵀ = 0` admits a
unique symmetric solution `X` (constructed via `Matrix.PosDef.existsUnique_isSymm_lyapunov`). -/
theorem existsUnique_tensor4_contLyapunov_of_negPosDef {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : (-A).PosDef) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ∃! X : Tensor4 J₁ J₂ J₁ J₂ ℝ, Xᵀ = X ∧ A * X + X * Aᵀ + B * Bᵀ = 0 := by
  have hA_symm : Aᵀ = A := by
    have hneg_symm : (-A)ᵀ = -A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
    rw [Matrix.transpose_neg] at hneg_symm
    exact neg_inj.mp hneg_symm
  have hBB_symm : (B * Bᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨X, ⟨hXsymm, hXeq⟩, huniq⟩ := hA.existsUnique_isSymm_lyapunov hBB_symm
  have hequiv : ∀ Z : Tensor4 J₁ J₂ J₁ J₂ ℝ,
      A * Z + Z * Aᵀ + B * Bᵀ = 0 ↔ (-A) * Z + Z * (-A) = B * Bᵀ := by
    intro Z
    rw [hA_symm, Matrix.neg_mul, Matrix.mul_neg]
    constructor <;> intro h <;> ext p q <;>
      have hpq := congr_fun (congr_fun h p) q <;>
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hpq ⊢ <;> linarith
  exact ⟨X, ⟨hXsymm, (hequiv X).mpr hXeq⟩,
    fun Z ⟨hZsymm, hZeq⟩ ↦ huniq Z ⟨hZsymm, (hequiv Z).mp hZeq⟩⟩

/-! ### 2. ETBAA Galerkin Projection and Exact Residual Norm -/

/-- Extended block Krylov approximate solution `𝒳_m = 𝒱̃_{2m} * 𝒴_{2m} * 𝒱̃_{2m}ᵀ` to the
continuous-time tensor Lyapunov equation. -/
noncomputable def contBlockLyapApprox {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  etbaaBasis A B m * Y * (etbaaBasis A B m)ᵀ

theorem contBlockLyapApprox_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    contBlockLyapApprox A B m Y = etbaaBasis A B m * Y * (etbaaBasis A B m)ᵀ := by
  rfl

/-- Residual tensor `ℛ_m^c = 𝒜 * 𝒳_m + 𝒳_m * 𝒜ᵀ + ℬ * ℬᵀ` of the continuous-time tensor Lyapunov
equation at `𝒳_m = contBlockLyapApprox A B m Y`. -/
noncomputable def contBlockLyapRes {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  A * contBlockLyapApprox A B m Y + contBlockLyapApprox A B m Y * Aᵀ + B * Bᵀ

theorem contBlockLyapRes_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    contBlockLyapRes A B m Y =
      A * contBlockLyapApprox A B m Y + contBlockLyapApprox A B m Y * Aᵀ + B * Bᵀ := by
  rfl

/-- Reduced input projection identities `(etbaaBasis A B m)ᵀ * B = ℰ_{2m}^1 * ℛ_0^{(1,1)}` and
exact reconstruction `B = etbaaBasis A B m * ((etbaaBasis A B m)ᵀ * B)` for `0 < m`. -/
theorem etbaaBasis_transpose_mul_B {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ} (hm : 0 < m)
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r)) :
    (etbaaBasis A B m)ᵀ * B = etbaaE1 K₁ K₂ m * blockTensorEntry (etbaaR0 A B) 0 0 ∧
    B = etbaaBasis A B m * ((etbaaBasis A B m)ᵀ * B) := by
  have hB0 := etbaa_B_eq_slice_zero_mul A B hR0
  have hproj : (etbaaBasis A B m)ᵀ * B =
      etbaaE1 K₁ K₂ m * blockTensorEntry (etbaaR0 A B) 0 0 := by
    conv_lhs => rhs; rw [hB0]
    rw [← Matrix.mul_assoc, etbaaBasis_transpose_mul_slice_zero A B hm hR0 hh]
  refine ⟨hproj, ?_⟩
  rw [hproj, ← Matrix.mul_assoc, etbaaBasis_mul_etbaaE1 A B hm, ← hB0]

/-- **ETBAA Galerkin orthogonality equivalence** for continuous-time tensor Lyapunov equations:
under non-breakdown, `𝒱̃_{2m}ᵀ * (ℛ_m^c * 𝒱̃_{2m}) = 0` holds if and only if `Y` solves the reduced
continuous-time Lyapunov equation `𝒯_m * Y + Y * 𝒯_mᵀ + ℬ_m * ℬ_mᵀ = 0` with
`ℬ_m = 𝒱̃_{2m}ᵀ * B`. -/
theorem contBlockLyap_galerkin_iff {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : 0 < m → IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r))
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    (etbaaBasis A B m)ᵀ * (contBlockLyapRes A B m Y * etbaaBasis A B m) = 0 ↔
      etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
        ((etbaaBasis A B m)ᵀ * B) * ((etbaaBasis A B m)ᵀ * B)ᵀ = 0 := by
  let V := etbaaBasis A B m
  have hVV : Vᵀ * V = 1 := etbaaBasis_transpose_mul_self A B hR0 hh
  have hproj_eq : Vᵀ * (contBlockLyapRes A B m Y * V) =
      etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ + (Vᵀ * B) * (Vᵀ * B)ᵀ := by
    rw [contBlockLyapRes_def, contBlockLyapApprox_def, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add]
    congr 1
    · congr 1
      · calc
          Vᵀ * (A * (V * Y * Vᵀ) * V)
              = (Vᵀ * (A * V)) * Y * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
          _ = etbaaT A B m * Y := by rw [hVV, Matrix.mul_one, ← etbaaT_def]
      · have hTt : (etbaaT A B m)ᵀ = Vᵀ * Aᵀ * V := by
          rw [etbaaT_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
        calc
          Vᵀ * (V * Y * Vᵀ * Aᵀ * V)
              = (Vᵀ * V) * Y * (Vᵀ * Aᵀ * V) := by simp only [Matrix.mul_assoc]
          _ = Y * (etbaaT A B m)ᵀ := by rw [hVV, Matrix.one_mul, hTt]
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
  rw [hproj_eq]

/-- **ETBAA Galerkin orthogonality equivalence** with reduced input factor
`ℬ_m = ℰ_{2m}^1 * ℛ_0^{(1,1)}`. -/
theorem contBlockLyap_galerkin_iff_etbaaE1 {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ} (hm : 0 < m)
    (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r))
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    (etbaaBasis A B m)ᵀ * (contBlockLyapRes A B m Y * etbaaBasis A B m) = 0 ↔
      etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
        (etbaaE1 K₁ K₂ m * blockTensorEntry (etbaaR0 A B) 0 0) *
          (etbaaE1 K₁ K₂ m * blockTensorEntry (etbaaR0 A B) 0 0)ᵀ = 0 := by
  rw [contBlockLyap_galerkin_iff A B (fun _ ↦ hR0) hh Y,
    (etbaaBasis_transpose_mul_B A B hm hR0 hh).1]

/-- **Exact residual decomposition for continuous-time ETBAA Lyapunov approximation**: when `Y`
solves the reduced continuous-time Lyapunov equation, `contBlockLyapRes A B m Y` reduces purely to
its two off-diagonal boundary terms between `𝒱̃_{2m}` and `𝒱_{m+1}`. -/
theorem contBlockLyap_res_eq {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
      ((etbaaBasis A B m)ᵀ * B) * ((etbaaBasis A B m)ᵀ * B)ᵀ = 0) :
    contBlockLyapRes A B m Y =
      etbaaPair A B m * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y) * (etbaaBasis A B m)ᵀ +
        etbaaBasis A B m * (Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ) *
          (etbaaPair A B m)ᵀ := by
  let V := etbaaBasis A B m
  let W := etbaaPair A B m
  let T := etbaaT A B m
  let S := etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ
  let Bm := Vᵀ * B
  have hAV : A * V = V * T + W * S := (etbaa_decomp hA B hR0 hh).2
  have hVAt : Vᵀ * Aᵀ = Tᵀ * Vᵀ + Sᵀ * Wᵀ := by
    have htr := congrArg Matrix.transpose hAV
    simpa only [Matrix.transpose_mul, Matrix.transpose_add] using htr
  have hSt : Sᵀ = etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ := by
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hB : B = V * Bm :=
    (etbaaBasis_transpose_mul_B A B hm hR0 (fun r hr ↦ hh r (by omega))).2
  have hBBt : B * Bᵀ = V * (Bm * Bmᵀ) * Vᵀ := by
    conv_lhs => rw [hB]
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  calc
    contBlockLyapRes A B m Y
        = (A * V) * Y * Vᵀ + V * Y * (Vᵀ * Aᵀ) + B * Bᵀ := by
            dsimp only [V]
            rw [contBlockLyapRes_def, contBlockLyapApprox_def]
            simp only [Matrix.mul_assoc]
    _ = (V * T + W * S) * Y * Vᵀ + V * Y * (Tᵀ * Vᵀ + Sᵀ * Wᵀ) + V * (Bm * Bmᵀ) * Vᵀ := by
          rw [hAV, hVAt, hBBt]
    _ = V * (T * Y + Y * Tᵀ + Bm * Bmᵀ) * Vᵀ +
          (W * (S * Y) * Vᵀ + V * (Y * Sᵀ) * Wᵀ) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
    _ = W * (S * Y) * Vᵀ + V * (Y * Sᵀ) * Wᵀ := by
          rw [hY, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    _ = etbaaPair A B m * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y) * (etbaaBasis A B m)ᵀ +
          etbaaBasis A B m * (Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ) *
            (etbaaPair A B m)ᵀ := by
          rw [hSt]
          simp only [W, V, S, Matrix.mul_assoc]

/-- Core `2(m + 1) × 2(m + 1)` block tensor `M_c` of the continuous-time residual in the basis
`etbaaBasis A B (m + 1)`, with vanishing `(1, 1)` (`i, j < 2m`) and `(2, 2)` (`i, j ≥ 2m`)
diagonal blocks. -/
noncomputable def contBlockLyapResCore {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    Tensor4 K₁ (2 * (m + 1) * K₂) K₁ (2 * (m + 1) * K₂) ℝ :=
  blockTensorMatrix fun i j ↦
    if hi : i.1 < 2 * m then
      if hj : j.1 < 2 * m then 0
      else blockTensorEntry (Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ)
        ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
    else
      if hj : j.1 < 2 * m then
        blockTensorEntry (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y)
          ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
      else 0

theorem contBlockLyapResCore_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    contBlockLyapResCore A B m Y =
      blockTensorMatrix fun i j ↦
        if hi : i.1 < 2 * m then
          if hj : j.1 < 2 * m then 0
          else blockTensorEntry (Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ)
            ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
        else
          if hj : j.1 < 2 * m then
            blockTensorEntry (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y)
              ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
          else 0 := by
  rfl

/-- Factored representation `ℛ_m^c = 𝒱̃_{2(m+1)} * contBlockLyapResCore A B m Y * 𝒱̃_{2(m+1)}ᵀ`
displaying the vanishing `(1, 1)` and `(2, 2)` blocks in contrast to discrete-time Lyapunov
residuals. -/
theorem contBlockLyap_res_eq_succ_basis {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
      ((etbaaBasis A B m)ᵀ * B) * ((etbaaBasis A B m)ᵀ * B)ᵀ = 0) :
    contBlockLyapRes A B m Y =
      etbaaBasis A B (m + 1) * contBlockLyapResCore A B m Y * (etbaaBasis A B (m + 1))ᵀ := by
  rw [contBlockLyap_res_eq hA B hm hR0 hh hY, contBlockLyapResCore_def,
    etbaaBasis_succ_mul_blockTensorMatrix]
  dsimp only
  let L₁ := etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y
  let L₂ := Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ
  have htop : blockTensorMatrix (fun (i : Fin (2 * m)) (j : Fin (2 * (m + 1))) ↦
      if hi : i.1 < 2 * m then
        if hj : j.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
        else blockTensorEntry L₂ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
      else
        if hj : j.1 < 2 * m then blockTensorEntry L₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
        else 0) * (etbaaBasis A B (m + 1))ᵀ = L₂ * (etbaaPair A B m)ᵀ := by
    have htr := etbaaBasis_succ_mul_blockTensorMatrix A B m fun (j : Fin (2 * (m + 1)))
        (i : Fin (2 * m)) ↦
      (if hi : i.1 < 2 * m then
        if hj : j.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
        else blockTensorEntry L₂ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
      else
        if hj : j.1 < 2 * m then blockTensorEntry L₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
        else 0)ᵀ
    have htr' := congrArg Matrix.transpose htr
    rw [Matrix.transpose_mul, blockTensorMatrix_transpose, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, blockTensorMatrix_transpose,
      blockTensorMatrix_transpose] at htr'
    simp only [Matrix.transpose_transpose] at htr'
    have hz : blockTensorMatrix (fun (i c : Fin (2 * m)) ↦
        if hi : i.1 < 2 * m then
          if hj : c.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
          else blockTensorEntry L₂ ⟨i.1, hi⟩ ⟨c.1 - 2 * m, by omega⟩
        else
          if hj : c.1 < 2 * m then blockTensorEntry L₁ ⟨i.1 - 2 * m, by omega⟩ ⟨c.1, hj⟩
          else 0) = 0 := by
      ext ⟨_, jp⟩ ⟨_, kp⟩
      rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply kp]
      rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
      rcases finProdFinEquiv.symm kp with ⟨s, k₂⟩
      rw [blockTensorMatrix_apply]
      simp only [r.isLt, s.isLt, ↓reduceDIte, Matrix.zero_apply]
    have hL₂ : blockTensorMatrix (fun (i : Fin (2 * m)) (a : Fin 2) ↦
        if hi : i.1 < 2 * m then
          if hj : 2 * m + a.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
          else blockTensorEntry L₂ ⟨i.1, hi⟩ ⟨2 * m + a.1 - 2 * m, by omega⟩
        else
          if hj : 2 * m + a.1 < 2 * m then
            blockTensorEntry L₁ ⟨i.1 - 2 * m, by omega⟩ ⟨2 * m + a.1, hj⟩
          else 0) = L₂ := by
      conv_rhs => rw [← blockTensorMatrix_blockTensorEntry L₂]
      congr 1; ext i a
      have hnot : ¬ (2 * m + a.1 < 2 * m) := by omega
      have hsub : (⟨2 * m + a.1 - 2 * m, by omega⟩ : Fin 2) = a := Fin.ext (by dsimp; omega)
      simp only [i.isLt, hnot, ↓reduceDIte, hsub]
    rw [hz, hL₂, Matrix.zero_mul, zero_add] at htr'
    exact htr'
  have hbot : blockTensorMatrix (fun (a : Fin 2) (j : Fin (2 * (m + 1))) ↦
      if hi : 2 * m + a.1 < 2 * m then
        if hj : j.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
        else blockTensorEntry L₂ ⟨2 * m + a.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
      else
        if hj : j.1 < 2 * m then
          blockTensorEntry L₁ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
        else 0) * (etbaaBasis A B (m + 1))ᵀ = L₁ * (etbaaBasis A B m)ᵀ := by
    have htr := etbaaBasis_succ_mul_blockTensorMatrix A B m fun (j : Fin (2 * (m + 1)))
        (a : Fin 2) ↦
      (if hi : 2 * m + a.1 < 2 * m then
        if hj : j.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
        else blockTensorEntry L₂ ⟨2 * m + a.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
      else
        if hj : j.1 < 2 * m then
          blockTensorEntry L₁ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
        else 0)ᵀ
    have htr' := congrArg Matrix.transpose htr
    rw [Matrix.transpose_mul, blockTensorMatrix_transpose, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, blockTensorMatrix_transpose,
      blockTensorMatrix_transpose] at htr'
    simp only [Matrix.transpose_transpose] at htr'
    have hL₁ : blockTensorMatrix (fun (a : Fin 2) (c : Fin (2 * m)) ↦
        if hi : 2 * m + a.1 < 2 * m then
          if hj : c.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
          else blockTensorEntry L₂ ⟨2 * m + a.1, hi⟩ ⟨c.1 - 2 * m, by omega⟩
        else
          if hj : c.1 < 2 * m then
            blockTensorEntry L₁ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨c.1, hj⟩
          else 0) = L₁ := by
      conv_rhs => rw [← blockTensorMatrix_blockTensorEntry L₁]
      congr 1; ext a c
      have hnot : ¬ (2 * m + a.1 < 2 * m) := by omega
      have hsub : (⟨2 * m + a.1 - 2 * m, by omega⟩ : Fin 2) = a := Fin.ext (by dsimp; omega)
      simp only [hnot, c.isLt, ↓reduceDIte, hsub]
    have hz : blockTensorMatrix (fun (a b : Fin 2) ↦
        if hi : 2 * m + a.1 < 2 * m then
          if hj : 2 * m + b.1 < 2 * m then (0 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
          else blockTensorEntry L₂ ⟨2 * m + a.1, hi⟩ ⟨2 * m + b.1 - 2 * m, by omega⟩
        else
          if hj : 2 * m + b.1 < 2 * m then
            blockTensorEntry L₁ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨2 * m + b.1, hj⟩
          else 0) = 0 := by
      ext ⟨_, jp⟩ ⟨_, kp⟩
      rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply kp]
      rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
      rcases finProdFinEquiv.symm kp with ⟨s, k₂⟩
      have hnr : ¬ (2 * m + r.1 < 2 * m) := by omega
      have hns : ¬ (2 * m + s.1 < 2 * m) := by omega
      rw [blockTensorMatrix_apply]
      simp only [hnr, hns, ↓reduceDIte, Matrix.zero_apply]
    rw [hL₁, hz, Matrix.zero_mul, add_zero] at htr'
    exact htr'
  dsimp only [L₁, L₂] at htop hbot
  conv_rhs =>
    rw [Matrix.add_mul, Matrix.mul_assoc (etbaaBasis A B m), htop,
      Matrix.mul_assoc (etbaaPair A B m), hbot, add_comm]
  simp only [Matrix.mul_assoc]

/-- **General exact Frobenius residual norm** for continuous-time ETBAA Lyapunov approximation
without assuming symmetry of `Y`. -/
theorem contBlockLyap_res_norm_eq_general {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
      ((etbaaBasis A B m)ᵀ * B) * ((etbaaBasis A B m)ᵀ * B)ᵀ = 0) :
    ‖contBlockLyapRes A B m Y‖ =
      Real.sqrt (‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y‖ ^ 2 +
        ‖Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ‖ ^ 2) := by
  let V := etbaaBasis A B m
  let W := etbaaPair A B m
  let L₁ := etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y
  let L₂ := Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ
  let R₁ := W * L₁ * Vᵀ
  let R₂ := V * L₂ * Wᵀ
  have hVV : Vᵀ * V = 1 :=
    etbaaBasis_transpose_mul_self A B (fun _ ↦ hR0) (fun r hr ↦ hh r (by omega))
  have hWW : Wᵀ * W = 1 := by
    simpa [W] using etbaaPair_orth A B hR0 hh m m le_rfl le_rfl
  have hVW : Vᵀ * W = 0 := etbaaBasis_transpose_mul_etbaaPair_eq_zero A B hR0 hh
  have hWV : Wᵀ * V = 0 := by
    have h := congrArg Matrix.transpose hVW
    simpa [Matrix.transpose_mul] using h
  have hR₁R₁ : R₁ᵀ * R₁ = V * (L₁ᵀ * L₁) * Vᵀ := by
    dsimp only [R₁]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (V * (L₁ᵀ * Wᵀ)) * (W * L₁ * Vᵀ)
          = V * L₁ᵀ * (Wᵀ * W) * L₁ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (L₁ᵀ * L₁) * Vᵀ := by rw [hWW, Matrix.mul_one, Matrix.mul_assoc V]
  have hR₁R₂ : R₁ᵀ * R₂ = 0 := by
    dsimp only [R₁, R₂]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (V * (L₁ᵀ * Wᵀ)) * (V * L₂ * Wᵀ)
          = V * L₁ᵀ * (Wᵀ * V) * L₂ * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hWV, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hR₂R₁ : R₂ᵀ * R₁ = 0 := by
    dsimp only [R₁, R₂]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (W * (L₂ᵀ * Vᵀ)) * (W * L₁ * Vᵀ)
          = W * L₂ᵀ * (Vᵀ * W) * L₁ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hVW, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hR₂R₂ : R₂ᵀ * R₂ = W * (L₂ᵀ * L₂) * Wᵀ := by
    dsimp only [R₂]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (W * (L₂ᵀ * Vᵀ)) * (V * L₂ * Wᵀ)
          = W * L₂ᵀ * (Vᵀ * V) * L₂ * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * (L₂ᵀ * L₂) * Wᵀ := by rw [hVV, Matrix.mul_one, Matrix.mul_assoc W]
  have hsq : ‖contBlockLyapRes A B m Y‖ ^ 2 = ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 := by
    rw [← tensor4Inner_self_eq_norm_sq, tensor4Inner_def, contBlockLyap_res_eq hA B hm hR0 hh hY]
    change ((R₁ + R₂)ᵀ * (R₁ + R₂)).trace = ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hR₁R₁, hR₁R₂, hR₂R₁, hR₂R₂, add_zero, zero_add, Matrix.trace_add]
    have htr1 : (V * (L₁ᵀ * L₁) * Vᵀ).trace = ‖L₁‖ ^ 2 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, ← tensor4Inner_def,
        tensor4Inner_self_eq_norm_sq]
    have htr2 : (W * (L₂ᵀ * L₂) * Wᵀ).trace = ‖L₂‖ ^ 2 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul, ← tensor4Inner_def,
        tensor4Inner_self_eq_norm_sq]
    rw [htr1, htr2]
  rw [← Real.sqrt_sq (norm_nonneg (contBlockLyapRes A B m Y)), hsq]

/-- **Simoncini's exact `√2` residual norm formula** for symmetric reduced solutions `Yᵀ = Y`:
`‖ℛ_m^c‖ = √2 * ‖𝒯_{m+1,m} * ℰ_{2m}ᵀ * Y‖`. -/
theorem contBlockLyap_res_norm_eq {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ} (hYsymm : Yᵀ = Y)
    (hY : etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
      ((etbaaBasis A B m)ᵀ * B) * ((etbaaBasis A B m)ᵀ * B)ᵀ = 0) :
    ‖contBlockLyapRes A B m Y‖ =
      Real.sqrt 2 * ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y‖ := by
  rw [contBlockLyap_res_norm_eq_general hA B hm hR0 hh hY]
  have htr : (Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ)ᵀ =
      etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hYsymm,
      Matrix.mul_assoc]
  have hnorm : ‖Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ‖ =
      ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y‖ := by
    rw [← Matrix.frobenius_norm_transpose, htr]
  rw [hnorm, ← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (norm_nonneg _)]

/-- **Spectral corollary for the continuous-time residual norm**: whenever `etbaaT A B m` satisfies
pairwise eigenvalue sum non-resonance `∀ μ ν ∈ spec(𝒯_m), μ + ν ≠ 0`, any solution `Y` of the
reduced continuous-time Lyapunov equation is automatically symmetric and satisfies Simoncini's
exact `√2` residual norm identity. -/
theorem contBlockLyap_res_norm_eq_of_eig {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    (hspec : ∀ μ ν : ℂ,
      IsTensorEigenvalue (tensor4ToTensor K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ (etbaaT A B m)) μ →
      IsTensorEigenvalue (tensor4ToTensor K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ (etbaaT A B m)) ν →
      μ + ν ≠ 0)
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
      ((etbaaBasis A B m)ᵀ * B) * ((etbaaBasis A B m)ᵀ * B)ᵀ = 0) :
    Yᵀ = Y ∧
    ‖contBlockLyapRes A B m Y‖ =
      Real.sqrt 2 * ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y‖ := by
  let Bm := (etbaaBasis A B m)ᵀ * B
  have hQ : (-(Bm * Bmᵀ))ᵀ = -(Bm * Bmᵀ) := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hY_eq : etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ = -(Bm * Bmᵀ) :=
    eq_neg_of_add_eq_zero_left hY
  have hYsymm : Yᵀ = Y := contLyapunov_transpose_eq_self (etbaaT A B m) hspec hQ hY_eq
  exact ⟨hYsymm, contBlockLyap_res_norm_eq hA B hm hR0 hh hYsymm hY⟩

/-- **Stability preservation under ETBAA projection**: if `(-A).PosDef` and ETBAA does not break
down through step `m - 1`, then `(-etbaaT A B m).PosDef` holds automatically. -/
theorem etbaaT_negPosDef {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : (-A).PosDef) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : 0 < m → IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r)) :
    (-etbaaT A B m).PosDef := by
  let V := etbaaBasis A B m
  have hVV : Vᵀ * V = 1 := etbaaBasis_transpose_mul_self A B hR0 hh
  have hinj : Function.Injective Vᵀ.vecMul := by
    intro x y hxy
    have hmul := congrArg (fun z ↦ z ᵥ* V) hxy
    simpa only [Matrix.vecMul_vecMul, hVV, Matrix.vecMul_one] using hmul
  have hpd := hA.mul_mul_conjTranspose_same hinj
  have hconj : (Vᵀ)ᴴ = V := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hconj] at hpd
  have heq : Vᵀ * (-A) * V = -etbaaT A B m := by
    dsimp only [V]
    rw [etbaaT_def, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rwa [heq] at hpd

/-- When `(-A).PosDef`, the reduced continuous-time ETBAA Lyapunov equation admits a unique
symmetric solution `Y = Matrix.lyapunovSolve (-etbaaT A B m) (ℬ_m * ℬ_mᵀ)`, which satisfies both
Galerkin orthogonality and Simoncini's exact `√2` residual norm formula. -/
theorem contBlockLyap_existsUnique_reduced_of_negPosDef {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : (-A).PosDef) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r)) :
    ∃! Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ,
      Yᵀ = Y ∧
      (etbaaBasis A B m)ᵀ * (contBlockLyapRes A B m Y * etbaaBasis A B m) = 0 ∧
      etbaaT A B m * Y + Y * (etbaaT A B m)ᵀ +
        ((etbaaBasis A B m)ᵀ * B) * ((etbaaBasis A B m)ᵀ * B)ᵀ = 0 ∧
      ‖contBlockLyapRes A B m Y‖ =
        Real.sqrt 2 * ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y‖ := by
  have hT_pd : (-etbaaT A B m).PosDef :=
    etbaaT_negPosDef hA B (fun _ ↦ hR0) (fun r hr ↦ hh r (by omega))
  have hA_unit : IsUnit A := by simpa using hA.isUnit.neg
  obtain ⟨Y, ⟨hYsymm, hYeq⟩, huniq⟩ :=
    existsUnique_tensor4_contLyapunov_of_negPosDef hT_pd ((etbaaBasis A B m)ᵀ * B)
  have hgal : (etbaaBasis A B m)ᵀ * (contBlockLyapRes A B m Y * etbaaBasis A B m) = 0 :=
    (contBlockLyap_galerkin_iff A B (fun _ ↦ hR0) (fun r hr ↦ hh r (by omega)) Y).mpr hYeq
  have hnorm := contBlockLyap_res_norm_eq hA_unit B hm hR0 hh hYsymm hYeq
  refine ⟨Y, ⟨hYsymm, hgal, hYeq, hnorm⟩, ?_⟩
  rintro Z ⟨hZsymm, _, hZeq, _⟩
  exact huniq Z ⟨hZsymm, hZeq⟩

/-! ### 3. Counterexample to the Minus-Sign Typo in Section 5.2 Remark -/

/-- **General trace obstruction to the printed minus-sign equation**: for every symmetric tensor
`A` (`Aᵀ = A`) and every nonzero input tensor `B ≠ 0`, `A * X - X * Aᵀ = B * Bᵀ` has no solution
`X`, because `tr(A * X - X * A) = 0` whereas `tr(B * Bᵀ) = ‖B‖² > 0`. -/
theorem not_exists_contLyap_minus_of_isSymm {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hAsymm : Aᵀ = A)
    {B : Tensor4 J₁ J₂ K₁ K₂ ℝ} (hB : B ≠ 0) :
    ¬ ∃ X : Tensor4 J₁ J₂ J₁ J₂ ℝ, A * X - X * Aᵀ = B * Bᵀ := by
  rintro ⟨X, hX⟩
  have htr_lhs : (A * X - X * Aᵀ).trace = 0 := by
    rw [hAsymm, Matrix.trace_sub, Matrix.trace_mul_comm A X, sub_self]
  have htr_rhs : 0 < (B * Bᵀ).trace := by
    rw [Matrix.trace_mul_comm B Bᵀ, ← tensor4Inner_def, tensor4Inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hB) 2
  rw [hX] at htr_lhs
  linarith

/-- **Concrete Hurwitz counterexample to the minus-sign typo (`arXiv:2305.09361v1`, line 1045)**:
on `Tensor4 2 1 2 1 ℝ`, the coupled symmetric negative-definite Hurwitz tensor
`A = ![![-2, 1], ![1, -2]]` and nonzero input `B = ![1, 0]` satisfy `(-A).PosDef` (so all tensor
eigenvalues have strictly negative real part), yet `A * X - X * Aᵀ = B * Bᵀ` admits **no**
solution `X`, whereas the true continuous-time Lyapunov equation `A * X + X * Aᵀ + B * Bᵀ = 0`
admits a unique symmetric solution. -/
theorem contLyap_minus_sign_counterexample :
    ∃ (A : Tensor4 2 1 2 1 ℝ) (B : Tensor4 2 1 1 1 ℝ),
      B ≠ 0 ∧ ¬ IsDiagonalTensor4 A ∧ (-A).PosDef ∧
      (∀ μ : ℂ, IsTensorEigenvalue (tensor4ToTensor 2 1 2 1 ℝ A) μ → μ.re < 0) ∧
      (¬ ∃ X : Tensor4 2 1 2 1 ℝ, A * X - X * Aᵀ = B * Bᵀ) ∧
      (∃! X : Tensor4 2 1 2 1 ℝ, Xᵀ = X ∧ A * X + X * Aᵀ + B * Bᵀ = 0) := by
  let A : Tensor4 2 1 2 1 ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then (-2 : ℝ) else 1
  let B : Tensor4 2 1 1 1 ℝ :=
    Matrix.of fun p _ ↦ if p.1 = 0 then (1 : ℝ) else 0
  have hB0 : B ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h (0, 0)) (0, 0)
    simp [B] at h0
  have hnot_diag : ¬ IsDiagonalTensor4 A := by
    rw [isDiagonalTensor4_iff]
    intro hd
    have h01 := hd (j := (0, 0)) (k := (1, 0)) (by decide)
    simp [A] at h01
  have hAsymm : Aᵀ = A := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [A]
  have hApd : (-A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
        hAsymm]
    · intro x hx
      have hx_or : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · exact h.1
        · exact h.2
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.neg_apply, A, Matrix.of_apply]
      norm_num
      rcases hx_or with h0 | h1
      · have hsq : 0 < x (0, 0) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x (0, 0) - x (1, 0)), sq_nonneg (x (1, 0))]
      · have hsq : 0 < x (1, 0) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x (0, 0) - x (1, 0)), sq_nonneg (x (0, 0))]
  exact ⟨A, B, hB0, hnot_diag, hApd,
    fun μ hμ ↦ isTensorEigenvalue4_re_lt_zero_of_negPosDef hApd hμ,
    not_exists_contLyap_minus_of_isSymm hAsymm hB0,
    existsUnique_tensor4_contLyapunov_of_negPosDef hApd B⟩

/-! ### 4. Concrete Non-Diagonal Hurwitz Multi-Input Witness -/

private lemma isUnit_tensorQRR_of_left_inv {J₁ J₂ M₁ M₂ : ℕ}
    {W : Tensor4 J₁ J₂ M₁ M₂ ℝ} {N : Tensor4 M₁ M₂ J₁ J₂ ℝ} (hNW : N * W = 1) :
    IsUnit (tensorQRR W) := by
  refine isUnit_tensorQRR_of_linearIndependent (Fintype.linearIndependent_iff.mpr fun g hg q ↦ ?_)
  let M_mat := psiUnfold4 J₁ J₂ M₁ M₂ ℝ W
  let N_mat := psiUnfold4 M₁ M₂ J₁ J₂ ℝ N
  have hNM : N_mat * M_mat = 1 := by
    dsimp only [M_mat, N_mat]
    rw [← psiUnfold4_mul, hNW, psiUnfold4_one]
  have hMg : M_mat *ᵥ g = 0 := by
    ext p
    have hp := congrFun hg p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
    rw [Pi.zero_apply]
    simpa only [M_mat, Matrix.mulVec, dotProduct, mul_comm] using hp
  have hg0 : g = 0 := by
    calc
      g = 1 *ᵥ g := (Matrix.one_mulVec g).symm
      _ = (N_mat * M_mat) *ᵥ g := by rw [hNM]
      _ = N_mat *ᵥ (M_mat *ᵥ g) := (Matrix.mulVec_mulVec g N_mat M_mat).symm
      _ = 0 := by rw [hMg, Matrix.mulVec_zero]
  exact congrFun hg0 q

private lemma etbaa_step_one_nonbreakdown_of_krylov4_isUnit {K₁ K₂ : ℕ}
    {A : Tensor4 K₁ (4 * K₂) K₁ (4 * K₂) ℝ} {B : Tensor4 K₁ (4 * K₂) K₁ K₂ ℝ}
    (hU : IsUnit (rowBlockSeq ![B, A⁻¹ * B, A * B, A⁻¹ * (A⁻¹ * B)])) :
    IsUnit (etbaaR0 A B) ∧ IsUnit (etbaaHSubBlock A B 0) := by
  let U := rowBlockSeq ![B, A⁻¹ * B, A * B, A⁻¹ * (A⁻¹ * B)]
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hU_inv : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU_det
  let E_top : Tensor4 K₁ (4 * K₂) K₁ (2 * K₂) ℝ :=
    blockTensorMatrix fun (i : Fin 4) (c : Fin 2) ↦ if i.1 = c.1 then 1 else 0
  have hEtop_orth : E_topᵀ * E_top = 1 := by
    rw [blockTensorMatrix_transpose, blockTensorMatrix_mul, ← blockTensorMatrix_one 2 K₁ K₂]
    congr 1; ext a b
    rw [Finset.sum_eq_single ⟨a.1, by omega⟩]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Fin.val_ne_of_ne hab]
    · intro i _ hine; simp [show i.1 ≠ a.1 from fun h ↦ hine (Fin.ext h)]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hUEtop : U * E_top = rowBlock2 B (A⁻¹ * B) := by
    dsimp only [U, E_top]
    rw [rowBlockSeq_mul_blockTensorMatrix, rowBlock2_def]
    congr 1; ext c j k
    fin_cases c <;> simp [Fin.sum_univ_four]
  have hR0 : IsUnit (etbaaR0 A B) := by
    rw [etbaaR0_def]
    refine isUnit_tensorQRR_of_left_inv (N := E_topᵀ * U⁻¹) ?_
    rw [← hUEtop, Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹, hU_inv, Matrix.one_mul, hEtop_orth]
  let V₀ := etbaaPair A B 0
  let R₀ := etbaaR0 A B
  let W₀ := etbaaWork A B 0
  let H₀ := etbaaMGSCoeff (fun s : Fin 1 ↦ etbaaPair A B s) W₀ 0
  let Res₀ := etbaaMGSFinalRes (fun s : Fin 1 ↦ etbaaPair A B s) W₀
  have hR0' : IsUnit (tensorQRR (rowBlock2 B (A⁻¹ * B))) := by rwa [← etbaaR0_def]
  have hqr0 : rowBlock2 B (A⁻¹ * B) = V₀ * R₀ := by
    simpa [V₀, R₀, etbaaPair_zero_eq, etbaaR0_def] using (tensorQR_orth_and_mul hR0').2
  have hR0_up : IsUpperTriangularTensor R₀ := by
    dsimp only [R₀]; rw [etbaaR0_def]; exact tensorQRR_isUpperTriangular _
  have hR10 : blockTensorEntry R₀ 1 0 = 0 :=
    blockTensorEntry_one_zero_eq_zero_of_isUpperTriangular hR0_up
  have hR00_unit : IsUnit (blockTensorEntry R₀ 0 0) :=
    (isUnit_two_block_upperTriangular hR0_up hR0).1
  have hR00_det : IsUnit (blockTensorEntry R₀ 0 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR00_unit
  let R₀₀ := blockTensorEntry R₀ 0 0
  let R₀₁ := blockTensorEntry R₀ 0 1
  let R₁₁ := blockTensorEntry R₀ 1 1
  have hB_eq : B = rowBlockSlice V₀ 0 * R₀₀ := etbaa_B_eq_slice_zero_mul A B hR0
  have hF0_eq : rowBlockSlice V₀ 0 = B * R₀₀⁻¹ := by
    have h := congrArg (fun X : Tensor4 K₁ (4 * K₂) K₁ K₂ ℝ ↦ X * R₀₀⁻¹) hB_eq
    simpa [R₀₀, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR00_det] using h.symm
  have hAinvB_eq : A⁻¹ * B = rowBlockSlice V₀ 0 * R₀₁ + rowBlockSlice V₀ 1 * R₁₁ := by
    have hs1 := congrArg (fun X ↦ rowBlockSlice X 1) hqr0
    rw [rowBlockSlice_rowBlock2_one] at hs1
    conv_rhs at hs1 =>
      rw [← rowBlockSeq_rowBlockSlice V₀, ← blockTensorMatrix_blockTensorEntry R₀,
        rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq, Fin.sum_univ_two]
    exact hs1
  have hW₀_decomp : W₀ = V₀ * H₀ + Res₀ := by
    have hm := eq_sum_etbaaMGSCoeff_add_etbaaMGSFinalRes (fun s : Fin 1 ↦ etbaaPair A B s) W₀
    rw [Fin.sum_univ_one] at hm
    exact hm
  have hW₀_slice : ∀ b : Fin 2, rowBlockSlice W₀ b =
      rowBlockSlice V₀ 0 * blockTensorEntry H₀ 0 b +
        rowBlockSlice V₀ 1 * blockTensorEntry H₀ 1 b + rowBlockSlice Res₀ b := by
    intro b
    have hb := congrArg (fun X ↦ rowBlockSlice X b) hW₀_decomp
    have hadd : rowBlockSlice (V₀ * H₀ + Res₀) b =
        rowBlockSlice (V₀ * H₀) b + rowBlockSlice Res₀ b := by
      ext j k; simp
    rw [hadd] at hb
    conv_rhs at hb =>
      lhs
      rw [← rowBlockSeq_rowBlockSlice V₀, ← blockTensorMatrix_blockTensorEntry H₀,
        rowBlockSeq_mul_blockTensorMatrix, rowBlockSlice_rowBlockSeq, Fin.sum_univ_two]
    exact hb
  have hAF0 : A * rowBlockSlice V₀ 0 = rowBlockSlice W₀ 0 := by
    dsimp only [W₀]; rw [etbaaWork_def, rowBlockSlice_rowBlock2_zero]
  have hAinvF1 : A⁻¹ * rowBlockSlice V₀ 1 = rowBlockSlice W₀ 1 := by
    dsimp only [W₀]; rw [etbaaWork_def, rowBlockSlice_rowBlock2_one]
  let F := rowBlockSeq ![rowBlockSlice V₀ 0, rowBlockSlice V₀ 1,
    rowBlockSlice Res₀ 0, rowBlockSlice Res₀ 1]
  let M_fn : Fin 4 → Fin 4 → Tensor4 K₁ K₂ K₁ K₂ ℝ := fun r s ↦
    match r, s with
    | 0, 0 => R₀₀
    | 0, 1 => R₀₁
    | 1, 1 => R₁₁
    | 0, 2 => blockTensorEntry H₀ 0 0 * R₀₀
    | 1, 2 => blockTensorEntry H₀ 1 0 * R₀₀
    | 2, 2 => R₀₀
    | 0, 3 => R₀₁ * (R₀₀⁻¹ * R₀₁) + blockTensorEntry H₀ 0 1 * R₁₁
    | 1, 3 => R₁₁ * (R₀₀⁻¹ * R₀₁) + blockTensorEntry H₀ 1 1 * R₁₁
    | 3, 3 => R₁₁
    | _, _ => 0
  have hUF : U = F * blockTensorMatrix M_fn := by
    dsimp only [U, F]
    rw [rowBlockSeq_mul_blockTensorMatrix]
    congr 1; funext s
    fin_cases s
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, M_fn,
        Matrix.mul_zero, add_zero]
      exact hB_eq
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, M_fn,
        Matrix.mul_zero, add_zero]
      exact hAinvB_eq
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, M_fn,
        Matrix.mul_zero, add_zero]
      calc
        A * B = (A * rowBlockSlice V₀ 0) * R₀₀ := by rw [hB_eq, Matrix.mul_assoc]
        _ = (rowBlockSlice V₀ 0 * blockTensorEntry H₀ 0 0 +
              rowBlockSlice V₀ 1 * blockTensorEntry H₀ 1 0 + rowBlockSlice Res₀ 0) * R₀₀ := by
              rw [hAF0, hW₀_slice 0]
        _ = rowBlockSlice V₀ 0 * (blockTensorEntry H₀ 0 0 * R₀₀) +
              rowBlockSlice V₀ 1 * (blockTensorEntry H₀ 1 0 * R₀₀) +
              rowBlockSlice Res₀ 0 * R₀₀ := by
              simp only [Matrix.add_mul, Matrix.mul_assoc]
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, M_fn,
        Matrix.mul_zero, add_zero]
      have hAinvF0 : A⁻¹ * rowBlockSlice V₀ 0 =
          (rowBlockSlice V₀ 0 * R₀₁ + rowBlockSlice V₀ 1 * R₁₁) * R₀₀⁻¹ := by
        conv_lhs => rw [hF0_eq]
        rw [← Matrix.mul_assoc, hAinvB_eq]
      calc
        A⁻¹ * (A⁻¹ * B)
            = (A⁻¹ * rowBlockSlice V₀ 0) * R₀₁ + (A⁻¹ * rowBlockSlice V₀ 1) * R₁₁ := by
                rw [hAinvB_eq, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (rowBlockSlice V₀ 0 * R₀₁ + rowBlockSlice V₀ 1 * R₁₁) * R₀₀⁻¹ * R₀₁ +
              (rowBlockSlice V₀ 0 * blockTensorEntry H₀ 0 1 +
                rowBlockSlice V₀ 1 * blockTensorEntry H₀ 1 1 + rowBlockSlice Res₀ 1) * R₁₁ := by
              rw [hAinvF0, hAinvF1, hW₀_slice 1]
        _ = rowBlockSlice V₀ 0 * (R₀₁ * (R₀₀⁻¹ * R₀₁) + blockTensorEntry H₀ 0 1 * R₁₁) +
              rowBlockSlice V₀ 1 * (R₁₁ * (R₀₀⁻¹ * R₀₁) + blockTensorEntry H₀ 1 1 * R₁₁) +
              rowBlockSlice Res₀ 1 * R₁₁ := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
              abel
  have hF_unit : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet_mul : IsUnit (F.det * (blockTensorMatrix M_fn).det) := by
      rwa [← Matrix.det_mul, ← hUF]
    exact isUnit_of_mul_isUnit_left hdet_mul
  have hF_det : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF_unit
  have hF_inv : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hF_det
  let E_bot : Tensor4 K₁ (4 * K₂) K₁ (2 * K₂) ℝ :=
    blockTensorMatrix fun (i : Fin 4) (c : Fin 2) ↦ if i.1 = 2 + c.1 then 1 else 0
  have hEbot_orth : E_botᵀ * E_bot = 1 := by
    rw [blockTensorMatrix_transpose, blockTensorMatrix_mul, ← blockTensorMatrix_one 2 K₁ K₂]
    congr 1; ext a b
    rw [Finset.sum_eq_single ⟨2 + a.1, by omega⟩]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Fin.val_ne_of_ne hab]
    · intro i _ hine; simp [show i.1 ≠ 2 + a.1 from fun h ↦ hine (Fin.ext h)]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hFEbot : F * E_bot = Res₀ := by
    dsimp only [F, E_bot]
    rw [rowBlockSeq_mul_blockTensorMatrix]
    conv_rhs => rw [← rowBlockSeq_rowBlockSlice Res₀]
    congr 1; ext c j k
    fin_cases c <;> simp [Fin.sum_univ_four]
  refine ⟨hR0, ?_⟩
  rw [etbaaHSubBlock_def]
  refine isUnit_tensorQRR_of_left_inv (N := E_botᵀ * F⁻¹) ?_
  dsimp only [Res₀] at hFEbot
  rw [← hFEbot, Matrix.mul_assoc, ← Matrix.mul_assoc F⁻¹, hF_inv, Matrix.one_mul, hEbot_orth]

/-- **Coupled non-diagonal Hurwitz multi-input continuous-time ETBAA Lyapunov witness**
(`J₁ = 2, J₂ = 4, K₁ = 2, K₂ = 1, m = 1`): `A` is non-diagonal and symmetric negative-definite
(hence Hurwitz-stable with all eigenvalues in the open left half-plane), `B ≠ 0` is multi-input
(`K₁ * K₂ = 2 > 1`), all ETBAA QR steps succeed without breakdown, and the unique reduced
continuous-time Lyapunov solution `Y` yields a nonzero symmetric approximation satisfying Galerkin
orthogonality and Simoncini's exact `√2` residual norm identity. -/
theorem contBlockLyap_witness :
    ∃ (A : Tensor4 2 4 2 4 ℝ) (B : Tensor4 2 4 2 1 ℝ)
      (Y : Tensor4 2 (2 * 1 * 1) 2 (2 * 1 * 1) ℝ),
      B ≠ 0 ∧ IsUnit A ∧ ¬ IsDiagonalTensor4 A ∧ (-A).PosDef ∧
      (∀ μ : ℂ, IsTensorEigenvalue (tensor4ToTensor 2 4 2 4 ℝ A) μ → μ.re < 0) ∧
      IsUnit (etbaaR0 A B) ∧ (∀ r < 1, IsUnit (etbaaHSubBlock A B r)) ∧
      Yᵀ = Y ∧ contBlockLyapApprox A B 1 Y ≠ 0 ∧
      (etbaaBasis A B 1)ᵀ * (contBlockLyapRes A B 1 Y * etbaaBasis A B 1) = 0 ∧
      etbaaT A B 1 * Y + Y * (etbaaT A B 1)ᵀ +
        ((etbaaBasis A B 1)ᵀ * B) * ((etbaaBasis A B 1)ᵀ * B)ᵀ = 0 ∧
      ‖contBlockLyapRes A B 1 Y‖ =
        Real.sqrt 2 * ‖etbaaTSubBlock A B 1 * (etbaaE 2 1 1)ᵀ * Y‖ := by
  let Q₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      if (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) ∨ (i = 3 ∧ (j = 1 ∨ j = 2)) then
        -(1 / 2 : ℝ)
      else
        (1 / 2 : ℝ)
  have hQ₄_symm : Q₄ᵀ = Q₄ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q₄]
  have hQ₄_sq : Q₄ * Q₄ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q₄, Matrix.mul_apply, Fin.sum_univ_four]
  let d : Fin 4 → ℝ := ![-1, -2, -(1 / 2 : ℝ), -4]
  let dinv : Fin 4 → ℝ := ![-1, -(1 / 2 : ℝ), -2, -(1 / 4 : ℝ)]
  let Q : Tensor4 2 4 2 4 ℝ :=
    Matrix.of fun (j₁, j₂) (i₁, i₂) ↦ if j₁ = i₁ then Q₄ j₂ i₂ else 0
  let D : Tensor4 2 4 2 4 ℝ :=
    Matrix.diagonal fun (_, j₂) ↦ d j₂
  let Dinv : Tensor4 2 4 2 4 ℝ :=
    Matrix.diagonal fun (_, j₂) ↦ dinv j₂
  have hQ_symm : Qᵀ = Q := by
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
    have hji := congr_fun (congr_fun hQ₄_symm j₂) i₂
    rw [Matrix.transpose_apply] at hji
    by_cases h1 : i₁ = j₁
    · subst h1; simp [hji]
    · simp [h1, Ne.symm h1]
  have hQ_sq : Q * Q = 1 := by
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Q, Matrix.of_apply]
    by_cases h1 : j₁ = i₁
    · subst h1
      rw [Finset.sum_eq_single j₁ (fun m _ hm ↦ by simp [Ne.symm hm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte, ← Matrix.mul_apply, hQ₄_sq, Matrix.one_apply, Prod.ext_iff, true_and]
    · have hz : ∀ m₁ : Fin 2, (∑ m₂ : Fin 4,
          (if j₁ = m₁ then Q₄ j₂ m₂ else 0) * (if m₁ = i₁ then Q₄ m₂ i₂ else 0)) = 0 := by
        intro m₁
        by_cases hm : j₁ = m₁
        · subst hm; simp [h1]
        · simp [hm]
      rw [Finset.sum_eq_zero fun m₁ _ ↦ hz m₁]
      simp only [Matrix.one_apply, Prod.ext_iff, h1, false_and, ↓reduceIte]
  have hDDinv : D * Dinv = 1 := by
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    by_cases h : (j₁, j₂) = (i₁, i₂)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      fin_cases j₂ <;> norm_num [D, Dinv, d, dinv]
    · simp [D, Dinv, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  let A : Tensor4 2 4 2 4 ℝ := Q * D * Q
  let Ainv : Tensor4 2 4 2 4 ℝ := Q * Dinv * Q
  have hAAinv : A * Ainv = 1 := by
    calc
      (Q * D * Q) * (Q * Dinv * Q)
          = Q * D * (Q * Q) * Dinv * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (D * Dinv) * Q := by rw [hQ_sq, Matrix.mul_one, Matrix.mul_assoc Q D Dinv]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hQ_sq]
  have hAinvA : Ainv * A = 1 := by
    have hDinvD : Dinv * D = 1 := by
      ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
      by_cases h : (j₁, j₂) = (i₁, i₂)
      · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
        fin_cases j₂ <;> norm_num [D, Dinv, d, dinv]
      · simp [D, Dinv, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    calc
      (Q * Dinv * Q) * (Q * D * Q)
          = Q * Dinv * (Q * Q) * D * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (Dinv * D) * Q := by rw [hQ_sq, Matrix.mul_one, Matrix.mul_assoc Q Dinv D]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hQ_sq]
  have hA_unit : IsUnit A := ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩
  have hAinv_eq : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hAAinv
  have hnot_diag : ¬ IsDiagonalTensor4 A := by
    rw [isDiagonalTensor4_iff]
    intro hd
    have h01 := hd (j := (0, 0)) (k := (0, 1)) (by decide)
    have hcalc : A (0, 0) (0, 1) = 9 / 8 := by
      dsimp only [A]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
        Q, D, d, Q₄, Matrix.of_apply, Matrix.diagonal_apply, Prod.ext_iff]
      norm_num
    rw [hcalc] at h01
    norm_num at h01
  have hnegD_pd : (-D).PosDef := by
    have hnegD_eq : -D = Matrix.diagonal (fun p : Fin 2 × Fin 4 ↦ -d p.2) := by
      ext p q; by_cases hpq : p = q
      · subst hpq; simp [D]
      · simp [D, Matrix.diagonal_apply_ne _ hpq]
    rw [hnegD_eq, Matrix.posDef_diagonal_iff]
    rintro ⟨_, j₂⟩
    fin_cases j₂ <;> norm_num [d]
  have hApd : (-A).PosDef := by
    have hinj : Function.Injective Q.vecMul := by
      intro x y hxy
      have hmul := congrArg (fun z ↦ z ᵥ* Q) hxy
      simpa only [Matrix.vecMul_vecMul, hQ_sq, Matrix.vecMul_one] using hmul
    have hpd := hnegD_pd.mul_mul_conjTranspose_same hinj
    have hQconj : Qᴴ = Q := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm]
    rw [hQconj] at hpd
    have heq : Q * (-D) * Q = -A := by
      dsimp only [A]; rw [Matrix.mul_neg, Matrix.neg_mul]
    rwa [heq] at hpd
  let B : Tensor4 2 4 2 1 ℝ :=
    Matrix.of fun (j₁, j₂) (k₁, _) ↦ if j₁ = k₁ ∧ j₂ = 0 then (2 : ℝ) else 0
  have hB0 : B ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h (0, 0)) (0, 0)
    simp [B] at h0
  let onesCol : Tensor4 2 4 2 1 ℝ :=
    Matrix.of fun (j₁, _) (k₁, _) ↦ if j₁ = k₁ then (1 : ℝ) else 0
  have hQB : Q * B = onesCol := by
    ext ⟨j₁, j₂⟩ ⟨k₁, _⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Q, B, Q₄, onesCol, Matrix.of_apply]
    fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> norm_num
  let V₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then 1 else if j = 1 then -1 else if j = 2 then -1 else 1
      else if i = 1 then
        if j = 0 then 1 else if j = 1 then -(1 / 2 : ℝ) else if j = 2 then -2 else 1 / 4
      else if i = 2 then
        if j = 0 then 1 else if j = 1 then -2 else if j = 2 then -(1 / 2 : ℝ) else 4
      else
        if j = 0 then 1 else if j = 1 then -(1 / 4 : ℝ) else if j = 2 then -4 else 1 / 16
  let V₄_inv : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -13 / 3 else if j = 1 then 22 / 3 else if j = 2 then 2 / 3 else -8 / 3
      else if i = 1 then
        if j = 0 then -22 / 3 else if j = 1 then 26 / 3 else if j = 2 then 4 / 3 else -8 / 3
      else if i = 2 then
        if j = 0 then -2 / 3 else if j = 1 then 4 / 3 else if j = 2 then 2 / 21 else -16 / 21
      else
        if j = 0 then -8 / 3 else if j = 1 then 8 / 3 else if j = 2 then 16 / 21 else -16 / 21
  have hV₄_mul : V₄ * V₄_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V₄, V₄_inv, Matrix.mul_apply, Fin.sum_univ_four]
  have hV₄_mul' : V₄_inv * V₄ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V₄, V₄_inv, Matrix.mul_apply, Fin.sum_univ_four]
  let V_ten : Tensor4 2 4 2 (4 * 1) ℝ :=
    Matrix.of fun (j₁, j₂) (i₁, ip) ↦
      if j₁ = i₁ then V₄ j₂ (finProdFinEquiv.symm ip).1 else 0
  let V_ten_inv : Tensor4 2 (4 * 1) 2 4 ℝ :=
    Matrix.of fun (j₁, jp) (i₁, i₂) ↦
      if j₁ = i₁ then V₄_inv (finProdFinEquiv.symm jp).1 i₂ else 0
  have hV_ten_unit : IsUnit V_ten := by
    have h1 : V_ten * V_ten_inv = 1 := by
      ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, V_ten, V_ten_inv, Matrix.of_apply]
      have heq_fin : ∀ m₂ : Fin (4 * 1), (finProdFinEquiv.symm m₂).1 = Fin.cast (by ring) m₂ := by
        intro m₂; ext; simp [finProdFinEquiv]
      by_cases hji : j₁ = i₁
      · subst hji
        rw [Finset.sum_eq_single j₁ (fun m _ hm ↦ by simp [Ne.symm hm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp only [↓reduceIte, heq_fin]
        rw [← (finCongr (by ring : 4 = 4 * 1)).sum_comp]
        have hv := congr_fun (congr_fun hV₄_mul j₂) i₂
        rw [Matrix.mul_apply] at hv
        simpa [Matrix.one_apply, Prod.ext_iff] using hv
      · have hz : ∀ m₁ : Fin 2, (∑ m₂ : Fin (4 * 1),
            (if j₁ = m₁ then V₄ j₂ (finProdFinEquiv.symm m₂).1 else 0) *
              (if m₁ = i₁ then V₄_inv (finProdFinEquiv.symm m₂).1 i₂ else 0)) = 0 := by
          intro m₁; by_cases hm : j₁ = m₁
          · subst hm; simp [hji]
          · simp [hm]
        rw [Finset.sum_eq_zero fun m₁ _ ↦ hz m₁]
        simp only [Matrix.one_apply, Prod.ext_iff, hji, false_and, ↓reduceIte]
    have h2 : V_ten_inv * V_ten = 1 := by
      ext ⟨j₁, jp⟩ ⟨i₁, ip⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, V_ten, V_ten_inv, Matrix.of_apply]
      by_cases hji : j₁ = i₁
      · subst hji
        rw [Finset.sum_eq_single j₁ (fun m _ hm ↦ by simp [Ne.symm hm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp only [↓reduceIte]
        have hv := congr_fun (congr_fun hV₄_mul' (finProdFinEquiv.symm jp).1)
          (finProdFinEquiv.symm ip).1
        rw [Matrix.mul_apply] at hv
        have hp_eq : (finProdFinEquiv.symm jp).1 = (finProdFinEquiv.symm ip).1 ↔ jp = ip := by
          refine ⟨fun hfst ↦ ?_, fun h ↦ h ▸ rfl⟩
          exact finProdFinEquiv.symm.injective (Prod.ext hfst (Subsingleton.elim _ _))
        simpa [Matrix.one_apply, Prod.ext_iff, hp_eq] using hv
      · have hz : ∀ m₁ : Fin 2, (∑ m₂ : Fin 4,
            (if j₁ = m₁ then V₄_inv (finProdFinEquiv.symm jp).1 m₂ else 0) *
              (if m₁ = i₁ then V₄ m₂ (finProdFinEquiv.symm ip).1 else 0)) = 0 := by
          intro m₁; by_cases hm : j₁ = m₁
          · subst hm; simp [hji]
          · simp [hm]
        rw [Finset.sum_eq_zero fun m₁ _ ↦ hz m₁]
        simp only [Matrix.one_apply, Prod.ext_iff, hji, false_and, ↓reduceIte]
    exact ⟨⟨V_ten, V_ten_inv, h1, h2⟩, rfl⟩
  have hQU : Q * rowBlockSeq ![B, A⁻¹ * B, A * B, A⁻¹ * (A⁻¹ * B)] = V_ten := by
    rw [rowBlockSeq_mul_left]
    have hQAinvB : Q * (Ainv * B) = Dinv * onesCol := by
      dsimp only [Ainv]
      calc
        Q * (Q * Dinv * Q * B) = (Q * Q) * Dinv * (Q * B) := by simp only [Matrix.mul_assoc]
        _ = Dinv * onesCol := by rw [hQ_sq, Matrix.one_mul, hQB]
    have hQAB : Q * (A * B) = D * onesCol := by
      dsimp only [A]
      calc
        Q * (Q * D * Q * B) = (Q * Q) * D * (Q * B) := by simp only [Matrix.mul_assoc]
        _ = D * onesCol := by rw [hQ_sq, Matrix.one_mul, hQB]
    have hQAinv2B : Q * (Ainv * (Ainv * B)) = Dinv * (Dinv * onesCol) := by
      dsimp only [Ainv]
      calc
        Q * (Q * Dinv * Q * (Q * Dinv * Q * B))
            = (Q * Q) * Dinv * (Q * Q) * Dinv * (Q * B) := by simp only [Matrix.mul_assoc]
        _ = Dinv * (Dinv * onesCol) := by
              rw [hQ_sq, Matrix.one_mul, Matrix.mul_one, hQB, Matrix.mul_assoc]
    ext ⟨j₁, j₂⟩ ⟨k₁, kp⟩
    rw [← finProdFinEquiv.apply_symm_apply kp]
    rcases finProdFinEquiv.symm kp with ⟨r, k₂⟩
    obtain rfl : k₂ = 0 := Subsingleton.elim _ _
    rw [rowBlockSeq_apply]
    fin_cases r
    · change (Q * B) (j₁, j₂) (k₁, 0) = _
      rw [hQB]
      simp only [V_ten, Matrix.of_apply, Equiv.symm_apply_apply, onesCol]
      fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> norm_num [V₄]
    · change (Q * (A⁻¹ * B)) (j₁, j₂) (k₁, 0) = _
      rw [hAinv_eq, hQAinvB]
      simp only [V_ten, Matrix.of_apply, Equiv.symm_apply_apply, Dinv, dinv, onesCol,
        Matrix.diagonal_mul]
      fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> norm_num [V₄]
    · change (Q * (A * B)) (j₁, j₂) (k₁, 0) = _
      rw [hQAB]
      simp only [V_ten, Matrix.of_apply, Equiv.symm_apply_apply, D, d, onesCol,
        Matrix.diagonal_mul]
      fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> norm_num [V₄]
    · change (Q * (A⁻¹ * (A⁻¹ * B))) (j₁, j₂) (k₁, 0) = _
      rw [hAinv_eq, hQAinv2B]
      simp only [V_ten, Matrix.of_apply, Equiv.symm_apply_apply, Dinv, dinv, onesCol,
        Matrix.diagonal_mul]
      fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> norm_num [V₄]
  have hU_unit : IsUnit (rowBlockSeq ![B, A⁻¹ * B, A * B, A⁻¹ * (A⁻¹ * B)]) := by
    have hQ_unit : IsUnit Q := ⟨⟨Q, Q, hQ_sq, hQ_sq⟩, rfl⟩
    have heq : rowBlockSeq ![B, A⁻¹ * B, A * B, A⁻¹ * (A⁻¹ * B)] = Q * V_ten := by
      rw [← hQU, ← Matrix.mul_assoc Q Q, hQ_sq, Matrix.one_mul]
    rw [heq]
    exact hQ_unit.mul hV_ten_unit
  obtain ⟨hR0, hsub0⟩ := etbaa_step_one_nonbreakdown_of_krylov4_isUnit hU_unit
  have hh : ∀ r < 1, IsUnit (etbaaHSubBlock A B r) := by
    intro r hr; obtain rfl : r = 0 := by omega
    exact hsub0
  obtain ⟨Y, ⟨hYsymm, hgal, hYeq, hnorm⟩, _⟩ :=
    contBlockLyap_existsUnique_reduced_of_negPosDef hApd B Nat.one_pos hR0 hh
  have happrox_ne : contBlockLyapApprox A B 1 Y ≠ 0 := by
    intro h0
    let V₁ := etbaaBasis A B 1
    have hV₁ : V₁ᵀ * V₁ = 1 :=
      etbaaBasis_transpose_mul_self A B (fun _ ↦ hR0) (fun r hr ↦ hh r (by omega))
    have hY0 : Y = 0 := by
      have hm := congrArg (fun Z ↦ V₁ᵀ * Z * V₁) h0
      rw [contBlockLyapApprox_def] at hm
      calc
        Y = 1 * Y * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (V₁ᵀ * V₁) * Y * (V₁ᵀ * V₁) := by rw [hV₁]
        _ = V₁ᵀ * (V₁ * Y * V₁ᵀ) * V₁ := by simp only [Matrix.mul_assoc]
        _ = 0 := by simpa [V₁] using hm
    rw [hY0, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hYeq
    have hBrec :=
      (etbaaBasis_transpose_mul_B A B Nat.one_pos hR0 (fun r hr ↦ hh r (by omega))).2
    have hBBt0 : B * Bᵀ = 0 := by
      conv_lhs => rw [hBrec]
      rw [Matrix.transpose_mul, Matrix.mul_assoc (etbaaBasis A B 1),
        ← Matrix.mul_assoc ((etbaaBasis A B 1)ᵀ * B), hYeq, Matrix.zero_mul, Matrix.mul_zero]
    have htr0 : (B * Bᵀ).trace = 0 := by rw [hBBt0, Matrix.trace_zero]
    have htr_pos : 0 < (B * Bᵀ).trace := by
      rw [Matrix.trace_mul_comm B Bᵀ, ← tensor4Inner_def, tensor4Inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hB0) 2
    linarith
  exact ⟨A, B, Y, hB0, hA_unit, hnot_diag, hApd,
    fun μ hμ ↦ isTensorEigenvalue4_re_lt_zero_of_negPosDef hApd hμ,
    hR0, hh, hYsymm, happrox_ne, hgal, hYeq, hnorm⟩

end Papers.arxiv_2305_09361
