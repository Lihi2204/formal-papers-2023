module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zlatko Drmač, Igor Mezić, "A Data Driven
   Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics",
   arXiv:2312.15837, https://arxiv.org/abs/2312.15837, DOI: https://doi.org/10.1137/24m1672584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrderedSchur
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.PEquiv
public import Papers.arxiv_2312_15837.ExtendedDMD

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# DMD Preliminaries, Defective Jordan Perturbations, and Ordered Finite Schur Flags

Formalization of Section 1 of Zlatko Drmač and Igor Mezić, *A Data Driven
Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics* (`arXiv:2312.15837`,
DOI `10.1137/24m1672584`) under standard Lean axioms: exact-linear DMD Rayleigh quotients,
spatio-temporal mode propagation, $2 \times 2$ defective Jordan perturbations and conditioning,
linear Koopman generalized eigenfunctions, ordered Schur forms, invariant subspace flags,
Loewner-monotone projectors, and adjoint/transpose Schur forms.

## Main declarations

- `dmd_rayleighQuotient_eq_data_formula`, `dmd_ritzPairs_intertwining_of_range_subset`,
  `dmd_partial_schur_intertwining_of_range_subset`, `dmd_spatioTemporal_pow_mulVec_eq`:
  data-only DMD Rayleigh quotient, Ritz/partial-Schur lifting, and spatio-temporal propagation.
- `jordanTwoOne`, `perturbedJordanTwo`, `perturbedEigenmatrix`, `perturbedEigenvalues`,
  `perturbedEigenmatrixInv`, `not_diagonalizable_jordanTwoOne`, `perturbedJordanTwo_eq_spectral`,
  `norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv`, `frobenius_cond_perturbedEigenmatrix_gt`,
  `van_der_sluis_perturbedEigenmatrix_scaling_gt`: defective Jordan perturbation, spectral and
  Frobenius conditioning, van der Sluis bound, and `jordanTwoOne_linear_koopman_*`.
- `exists_unitary_isUpperTriangular_schur_form`, `schur_normal_add_nilpotent`,
  `schur_invariant_flag_and_rayleigh`, `schurPrefixProj`, `revPermMatrix`,
  `conjTranspose_schur_form_via_revPermMatrix`, `transpose_schur_form_via_revPermMatrix`:
  ordered Schur form, normal-plus-nilpotent splitting, flags, projectors, and adjoint/transpose.

## Source correspondence

- `KSD.tex:71–78, 161` (`\label{S=Intro}`, `\label{eq:KMD-1}` in `arXiv:2312.15837`): Section 1.
- `KSD.tex:103–130` (`arXiv:2312.15837`): Section 2.
- `KSD.tex:136–156, 166`: Sections 3–4.

## Formalization notes

At `KSD.tex:112` (`arXiv:2312.15837`), for $0 < \varepsilon \le 1$, $\widetilde{G}(\varepsilon)$
has singular values $\sqrt{2}$ and $\sqrt{2\varepsilon}$, so
$\|\widetilde{G}(\varepsilon)\|_2 \|\widetilde{G}(\varepsilon)^{-1}\|_2 = 1 / \sqrt{\varepsilon}$
holds with equality rather than $> 1 / \sqrt{\varepsilon}$ (witnessed at $\varepsilon = 1/4$ in
`norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv_quarter`). Globally for $\varepsilon > 0$, the
$2$-norm condition number equals $\max(1 / \sqrt{\varepsilon}, \sqrt{\varepsilon}) \ge
1 / \sqrt{\varepsilon}$, while strict inequality holds in Frobenius norm ($(1 + \varepsilon) /
\sqrt{\varepsilon} > 1 / \sqrt{\varepsilon}$, `frobenius_cond_perturbedEigenmatrix_gt`) and under
arbitrary invertible diagonal scaling ($\ge \sqrt{(1 + \varepsilon) / (2\varepsilon)} >
1 / \sqrt{2\varepsilon}$, `van_der_sluis_perturbedEigenmatrix_scaling_gt`).
-/

public section
noncomputable section

namespace Papers.arxiv_2312_15837

open Matrix Polynomial
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Exact-linear DMD Rayleigh quotient and spatio-temporal mode expansion -/

/-- Data-only Rayleigh quotient $U_r^* A_n U_r = U_r^* Y V_r \Sigma_r^{-1}$ for $Y = A_n X$. -/
theorem dmd_rayleighQuotient_eq_data_formula {n m r : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin m) ℂ) (U_r : Matrix (Fin n) (Fin r) ℂ)
    (V_r : Matrix (Fin m) (Fin r) ℂ) (σ : Fin r → ℝ) (hY : Y = A_n * X)
    (hX : X = U_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * V_rᴴ)
    (hV : V_rᴴ * V_r = 1) (hσ : ∀ i, 0 < σ i) :
    U_rᴴ * A_n * U_r = U_rᴴ * Y * V_r * Matrix.diagonal (fun i ↦ ((σ i : ℂ))⁻¹) := by
  have hdiag :
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Matrix.diagonal (fun i ↦ ((σ i : ℂ))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, show (fun i : Fin r ↦ (σ i : ℂ) * ((σ i : ℂ))⁻¹) =
      fun _ ↦ (1 : ℂ) from funext fun i ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne'),
      Matrix.diagonal_one]
  symm; rw [hY, hX]
  calc U_rᴴ * (A_n * (U_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * V_rᴴ)) * V_r *
          Matrix.diagonal (fun i ↦ ((σ i : ℂ))⁻¹)
      = (U_rᴴ * A_n * U_r) * (Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (V_rᴴ * V_r) *
          Matrix.diagonal (fun i ↦ ((σ i : ℂ))⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = U_rᴴ * A_n * U_r := by rw [hV, Matrix.mul_one, hdiag, Matrix.mul_one]

/-- Compressed intertwining $(U_r^* A_n U_r) G = G \Lambda$ from $G \Lambda G^{-1}$. -/
theorem dmd_ritzPairs_compressed_eq {n r : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (G : Matrix (Fin r) (Fin r) ℂ) (lam : Fin r → ℂ)
    (hG : IsUnit G) (hA : U_rᴴ * A_n * U_r = G * Matrix.diagonal lam * G⁻¹) :
    (U_rᴴ * A_n * U_r) * G = G * Matrix.diagonal lam := by
  rw [hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul G ((G.isUnit_iff_isUnit_det).mp hG),
    Matrix.mul_one]

private lemma mul_rayleigh_eq_of_range_subset {n r : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (hU : U_rᴴ * U_r = 1)
    (hrange : Set.range (A_n * U_r).mulVec ⊆ Set.range U_r.mulVec) :
    U_r * (U_rᴴ * A_n * U_r) = A_n * U_r := by
  apply Matrix.mulVec_injective; funext v; obtain ⟨w, hw⟩ := hrange ⟨v, rfl⟩
  calc (U_r * (U_rᴴ * A_n * U_r)) *ᵥ v = U_r *ᵥ (U_rᴴ *ᵥ ((A_n * U_r) *ᵥ v)) := by
        rw [show U_rᴴ * A_n * U_r = U_rᴴ * (A_n * U_r) from Matrix.mul_assoc _ _ _,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = U_r *ᵥ ((U_rᴴ * U_r) *ᵥ w) := by rw [← hw]; congr 1; exact Matrix.mulVec_mulVec w U_rᴴ U_r
    _ = (A_n * U_r) *ᵥ v := by rw [hU, Matrix.one_mulVec, hw]

/-- Exact Ritz-pair lifting $A_n (U_r G) = (U_r G) \Lambda$ on an invariant POD subspace. -/
theorem dmd_ritzPairs_intertwining_of_range_subset {n r : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (G : Matrix (Fin r) (Fin r) ℂ) (lam : Fin r → ℂ)
    (hU : U_rᴴ * U_r = 1) (hrange : Set.range (A_n * U_r).mulVec ⊆ Set.range U_r.mulVec)
    (hRitz : (U_rᴴ * A_n * U_r) * G = G * Matrix.diagonal lam) :
    A_n * (U_r * G) = (U_r * G) * Matrix.diagonal lam := by
  rw [← Matrix.mul_assoc, ← mul_rayleigh_eq_of_range_subset A_n U_r hU hrange, Matrix.mul_assoc,
    hRitz, Matrix.mul_assoc]

/-- Exact partial-Schur DMD lifting $A_n (U_r Q) = (U_r Q) T$ with orthonormal columns. -/
theorem dmd_partial_schur_intertwining_of_range_subset {n r : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) {Q T : Matrix (Fin r) (Fin r) ℂ} (hU : U_rᴴ * U_r = 1)
    (hrange : Set.range (A_n * U_r).mulVec ⊆ Set.range U_r.mulVec)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hSchur : U_rᴴ * A_n * U_r = Q * T * Qᴴ) :
    (U_r * Q)ᴴ * (U_r * Q) = 1 ∧ A_n * (U_r * Q) = (U_r * Q) * T := by
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  refine ⟨by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_rᴴ, hU,
    Matrix.one_mul, hQ_left], ?_⟩
  rw [← Matrix.mul_assoc, ← mul_rayleigh_eq_of_range_subset A_n U_r hU hrange, hSchur]
  simp only [Matrix.mul_assoc]; rw [hQ_left, Matrix.mul_one]

/-- Applying $A_n$ once raises each eigenvalue power $\lambda_k^i$ in the mode sum by one. -/
theorem dmd_spatioTemporal_step_eq {n ℓ : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (k_mode : Fin ℓ → Fin n → ℂ) (lam α : Fin ℓ → ℂ)
    (heig : ∀ k : Fin ℓ, A_n *ᵥ k_mode k = lam k • k_mode k) (i : ℕ) :
    A_n *ᵥ (∑ k : Fin ℓ, (α k * lam k ^ i) • k_mode k) =
      ∑ k : Fin ℓ, (α k * lam k ^ (i + 1)) • k_mode k := by
  rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.mulVec_smul, heig k, smul_smul, mul_assoc, ← pow_succ]

/-- Spatio-temporal mode expansion $A_n^i x_1 = \sum_k (\alpha_k \lambda_k^i) k_k$. -/
theorem dmd_spatioTemporal_pow_mulVec_eq {n ℓ : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (k_mode : Fin ℓ → Fin n → ℂ) (lam α : Fin ℓ → ℂ) (x_1 : Fin n → ℂ)
    (hx1 : x_1 = ∑ k : Fin ℓ, α k • k_mode k)
    (heig : ∀ k : Fin ℓ, A_n *ᵥ k_mode k = lam k • k_mode k) (i : ℕ) :
    (A_n ^ i) *ᵥ x_1 = ∑ k : Fin ℓ, (α k * lam k ^ i) • k_mode k := by
  induction i with
  | zero => simpa using hx1
  | succ i ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, dmd_spatioTemporal_step_eq A_n k_mode lam α heig i]

/-- Trajectory form of the spatio-temporal DMD expansion for $x_{i+1} = A_n x_i$. -/
theorem dmd_spatioTemporal_trajectory_eq {n ℓ : ℕ} (A_n : Matrix (Fin n) (Fin n) ℂ)
    (x : ℕ → Fin n → ℂ) (k_mode : Fin ℓ → Fin n → ℂ) (lam α : Fin ℓ → ℂ)
    (hstep : ∀ i, x (i + 1) = A_n *ᵥ x i) (hx0 : x 0 = ∑ k : Fin ℓ, α k • k_mode k)
    (heig : ∀ k : Fin ℓ, A_n *ᵥ k_mode k = lam k • k_mode k) (i : ℕ) :
    x i = ∑ k : Fin ℓ, (α k * lam k ^ i) • k_mode k := by
  induction i with
  | zero => simpa using hx0
  | succ i ih => rw [hstep i, ih, dmd_spatioTemporal_step_eq A_n k_mode lam α heig i]

/-! ### 2. Defective $2 \times 2$ Jordan perturbation, conditioning, and linear eigenfunctions -/

/-- Defective $2 \times 2$ unit-eigenvalue Jordan block. -/
def jordanTwoOne : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
theorem jordanTwoOne_def : jordanTwoOne = Matrix.of ![![(1 : ℂ), 1], ![0, 1]] := by rfl

/-- Perturbed $2 \times 2$ Jordan matrix with $(1, 0)$-entry $\varepsilon$. -/
def perturbedJordanTwo (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![(ε : ℂ), 1]]
theorem perturbedJordanTwo_def (ε : ℝ) :
    perturbedJordanTwo ε = Matrix.of ![![(1 : ℂ), 1], ![(ε : ℂ), 1]] := by rfl
@[simp] theorem perturbedJordanTwo_zero : perturbedJordanTwo 0 = jordanTwoOne := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perturbedJordanTwo, jordanTwoOne]

/-- `jordanTwoOne` has characteristic polynomial $(X - 1)^2$. -/
theorem jordanTwoOne_charpoly : jordanTwoOne.charpoly = (Polynomial.X - 1) ^ 2 := by
  rw [Matrix.charpoly_fin_two]
  simp [jordanTwoOne, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- Right eigenvectors of `jordanTwoOne` for eigenvalue $1$ satisfy $v_1 = 0$. -/
theorem jordanTwoOne_mulVec_eq_iff (v : Fin 2 → ℂ) : jordanTwoOne *ᵥ v = v ↔ v 1 = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [jordanTwoOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The eigenspace $\ker(A - I)$ of `jordanTwoOne` has complex dimension $1$. -/
theorem finrank_ker_jordanTwoOne_sub_one :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (jordanTwoOne - 1))) = 1 := by
  let e : ℂ ≃ₗ[ℂ] LinearMap.ker (Matrix.mulVecLin (jordanTwoOne - 1)) :=
    { toFun := fun c ↦ ⟨c • ![1, 0], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero, jordanTwoOne_mulVec_eq_iff]; simp⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b _)
      invFun := fun v ↦ v.1 0, left_inv := fun _ ↦ by simp
      right_inv := fun ⟨v, hv⟩ ↦ by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero, jordanTwoOne_mulVec_eq_iff] at hv; ext i; fin_cases i <;> simp [hv] }
  simpa using e.symm.finrank_eq

/-- `jordanTwoOne` is defective (not diagonalizable over $\mathbb{C}$). -/
theorem not_diagonalizable_jordanTwoOne :
    ¬ ∃ (G : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ),
      IsUnit G ∧ jordanTwoOne = G * Matrix.diagonal lam * G⁻¹ := by
  rintro ⟨G, lam, hG, hEq⟩
  have hinter : jordanTwoOne * G = G * Matrix.diagonal lam := by
    rw [hEq, Matrix.mul_assoc, Matrix.nonsing_inv_mul G ((G.isUnit_iff_isUnit_det).mp hG),
      Matrix.mul_one]
  have hrow1 : ∀ j : Fin 2, G 1 j = 0 := fun j ↦ by
    have h0 := congr_fun (congr_fun hinter 0) j; have h1 := congr_fun (congr_fun hinter 1) j
    rw [Matrix.mul_diagonal] at h0 h1
    simp only [jordanTwoOne, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
      zero_add] at h0 h1
    by_cases hG1 : G 1 j = 0
    · exact hG1
    · rw [show lam j = 1 from mul_left_cancel₀ hG1 (by linear_combination -h1), mul_one] at h0
      linear_combination h0
  have hdet : G.det = 0 := by
    rw [Matrix.det_fin_two, hrow1 0, hrow1 1, mul_zero, mul_zero, sub_self]
  exact ((G.isUnit_iff_isUnit_det).mp hG).ne_zero hdet

/-- Eigenvector matrix $\widetilde{G}(\varepsilon)$ of `perturbedJordanTwo ε`. -/
def perturbedEigenmatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1], ![(Real.sqrt ε : ℂ), -(Real.sqrt ε : ℂ)]]
theorem perturbedEigenmatrix_def (ε : ℝ) : perturbedEigenmatrix ε =
    Matrix.of ![![(1 : ℂ), 1], ![(Real.sqrt ε : ℂ), -(Real.sqrt ε : ℂ)]] := by rfl

/-- Perturbed eigenvalues $\widetilde{\lambda}_{1,2}(\varepsilon) = 1 \pm \sqrt{\varepsilon}$. -/
def perturbedEigenvalues (ε : ℝ) : Fin 2 → ℂ := ![1 + (Real.sqrt ε : ℂ), 1 - (Real.sqrt ε : ℂ)]
theorem perturbedEigenvalues_def (ε : ℝ) :
    perturbedEigenvalues ε = ![1 + (Real.sqrt ε : ℂ), 1 - (Real.sqrt ε : ℂ)] := by rfl

/-- Explicit inverse formula for `perturbedEigenmatrix ε` ($\varepsilon > 0$). -/
def perturbedEigenmatrixInv (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.of ![![1, ((Real.sqrt ε : ℂ))⁻¹], ![1, -((Real.sqrt ε : ℂ))⁻¹]]
theorem perturbedEigenmatrixInv_def (ε : ℝ) : perturbedEigenmatrixInv ε =
    (1 / 2 : ℂ) • Matrix.of ![![1, ((Real.sqrt ε : ℂ))⁻¹], ![1, -((Real.sqrt ε : ℂ))⁻¹]] := by rfl

theorem perturbedEigenmatrix_mul_inv {ε : ℝ} (hε : 0 < ε) :
    perturbedEigenmatrix ε * perturbedEigenmatrixInv ε = 1 := by
  have hs : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [perturbedEigenmatrix, perturbedEigenmatrixInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs] <;> ring

theorem inv_mul_perturbedEigenmatrix {ε : ℝ} (hε : 0 < ε) :
    perturbedEigenmatrixInv ε * perturbedEigenmatrix ε = 1 := by
  have hs : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [perturbedEigenmatrix, perturbedEigenmatrixInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs] <;> ring

theorem isUnit_perturbedEigenmatrix {ε : ℝ} (hε : 0 < ε) : IsUnit (perturbedEigenmatrix ε) :=
  ⟨⟨_, _, perturbedEigenmatrix_mul_inv hε, inv_mul_perturbedEigenmatrix hε⟩, rfl⟩
theorem perturbedEigenmatrix_inv_eq {ε : ℝ} (hε : 0 < ε) :
    (perturbedEigenmatrix ε)⁻¹ = perturbedEigenmatrixInv ε :=
  Matrix.inv_eq_right_inv (perturbedEigenmatrix_mul_inv hε)

/-- Spectral decomposition $\widetilde{A}(\varepsilon) = \widetilde{G}(\varepsilon)
\widetilde{\Lambda}(\varepsilon) \widetilde{G}(\varepsilon)^{-1}$ for $\varepsilon > 0$. -/
theorem perturbedJordanTwo_eq_spectral {ε : ℝ} (hε : 0 < ε) :
    perturbedJordanTwo ε =
      perturbedEigenmatrix ε * Matrix.diagonal (perturbedEigenvalues ε) *
        (perturbedEigenmatrix ε)⁻¹ := by
  have hsq : (Real.sqrt ε : ℂ) ^ 2 = (ε : ℂ) := by norm_cast; exact Real.sq_sqrt hε.le
  have hinter : perturbedJordanTwo ε * perturbedEigenmatrix ε =
      perturbedEigenmatrix ε * Matrix.diagonal (perturbedEigenvalues ε) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [perturbedJordanTwo, perturbedEigenmatrix, perturbedEigenvalues, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring_nf <;> rw [hsq] <;> ring
  calc perturbedJordanTwo ε
      = perturbedJordanTwo ε * (perturbedEigenmatrix ε * (perturbedEigenmatrix ε)⁻¹) := by
          rw [perturbedEigenmatrix_inv_eq hε, perturbedEigenmatrix_mul_inv hε, Matrix.mul_one]
    _ = perturbedEigenmatrix ε * Matrix.diagonal (perturbedEigenvalues ε) *
          (perturbedEigenmatrix ε)⁻¹ := by rw [← Matrix.mul_assoc, hinter, Matrix.mul_assoc]

/-- Both columns of `perturbedEigenmatrix ε` have Euclidean $2$-norm $\sqrt{1 + \varepsilon}$. -/
theorem norm_col_perturbedEigenmatrix {ε : ℝ} (hε : 0 ≤ ε) (j : Fin 2) :
    ‖WithLp.toLp 2 (fun i ↦ perturbedEigenmatrix ε i j)‖ = Real.sqrt (1 + ε) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; fin_cases j <;>
    simp [perturbedEigenmatrix, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ε),
      Real.sq_sqrt hε]

private lemma complex_parallelogram_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]; ring

private lemma toEuclideanCLM_fin_two_norm_sq (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℂ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M x‖ ^ 2 =
      ‖M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1‖ ^ 2 + ‖M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma le_norm_toEuclideanCLM_fin_two_sq (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ)
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ‖M 0 0 * a + M 0 1 * b‖ ^ 2 + ‖M 1 0 * a + M 1 1 * b‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ ^ 2 := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hv : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [v] using hab
  have hle := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm v
  rw [show ‖v‖ = 1 by nlinarith [norm_nonneg v], mul_one] at hle
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  rw [toEuclideanCLM_fin_two_norm_sq] at hsq; simpa [v] using hsq

private lemma norm_toEuclideanCLM_pm_rows {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.of ![![(a : ℂ), (b : ℂ)], ![(a : ℂ), -(b : ℂ)]])‖ = Real.sqrt 2 * max a b := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), (b : ℂ)], ![(a : ℂ), -(b : ℂ)]]
  set C := Real.sqrt 2 * max a b
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg 2) (le_max_of_le_left ha)
  have hC2 : C ^ 2 = 2 * max (a ^ 2) (b ^ 2) := by
    rw [show C = Real.sqrt 2 * max a b from rfl, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by nlinarith)]
    · rw [max_eq_left h, max_eq_left (by nlinarith)]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun y ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _))).mp ?_
    rw [mul_pow, hC2, toEuclideanCLM_fin_two_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hr1 : M 1 0 * y.ofLp 0 + M 1 1 * y.ofLp 1 = (a : ℂ) * y.ofLp 0 - (b : ℂ) * y.ofLp 1 := by
      simp [M]; ring
    rw [show M 0 0 * y.ofLp 0 + M 0 1 * y.ofLp 1 = (a : ℂ) * y.ofLp 0 + (b : ℂ) * y.ofLp 1 from rfl,
      hr1, complex_parallelogram_sq]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left (a ^ 2) (b ^ 2))) (sq_nonneg ‖y.ofLp 0‖),
      mul_nonneg (sub_nonneg.mpr (le_max_right (a ^ 2) (b ^ 2))) (sq_nonneg ‖y.ofLp 1‖)]
  · have hle1 := le_norm_toEuclideanCLM_fin_two_sq M 1 0 (by simp)
    have hle2 := le_norm_toEuclideanCLM_fin_two_sq M 0 1 (by simp)
    rw [show ‖M 0 0 * 1 + M 0 1 * 0‖ ^ 2 + ‖M 1 0 * 1 + M 1 1 * 0‖ ^ 2 = 2 * a ^ 2 by
      simp [M, Complex.norm_real, Real.norm_of_nonneg ha]; ring] at hle1
    rw [show ‖M 0 0 * 0 + M 0 1 * 1‖ ^ 2 + ‖M 1 0 * 0 + M 1 1 * 1‖ ^ 2 = 2 * b ^ 2 by
      simp [M, Complex.norm_real, Real.norm_of_nonneg hb]; ring] at hle2
    have hC2_le : C ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ ^ 2 := by
      rw [hC2, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le hle1 hle2
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M)]

/-- Exact spectral $2$-norm of `perturbedEigenmatrix ε` for $\varepsilon > 0$. -/
theorem norm_toEuclideanCLM_perturbedEigenmatrix {ε : ℝ} (hε : 0 < ε) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix ε)‖ =
      Real.sqrt 2 * max 1 (Real.sqrt ε) := by
  have hstar : (perturbedEigenmatrix ε)ᴴ =
      Matrix.of ![![(1 : ℂ), (Real.sqrt ε : ℂ)], ![(1 : ℂ), -(Real.sqrt ε : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [perturbedEigenmatrix]
  rw [← norm_star, ← map_star, star_eq_conjTranspose, hstar]
  exact norm_toEuclideanCLM_pm_rows zero_le_one (Real.sqrt_pos.mpr hε).le

/-- Exact spectral $2$-norm of `(perturbedEigenmatrix ε)⁻¹` for $\varepsilon > 0$. -/
theorem norm_toEuclideanCLM_perturbedEigenmatrix_inv {ε : ℝ} (hε : 0 < ε) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix ε)⁻¹‖ =
      (Real.sqrt 2)⁻¹ * max 1 ((Real.sqrt ε)⁻¹) := by
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hEqM : perturbedEigenmatrixInv ε =
      Matrix.of ![![((1 / 2 : ℝ) : ℂ), ((1 / 2 * (Real.sqrt ε)⁻¹ : ℝ) : ℂ)],
        ![((1 / 2 : ℝ) : ℂ), -((1 / 2 * (Real.sqrt ε)⁻¹ : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [perturbedEigenmatrixInv]
  have hs2 : Real.sqrt 2 * (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [perturbedEigenmatrix_inv_eq hε, hEqM,
    norm_toEuclideanCLM_pm_rows (by norm_num) (mul_nonneg (by norm_num) (inv_nonneg.mpr hs_pos.le)),
    show max (1 / 2 : ℝ) (1 / 2 * (Real.sqrt ε)⁻¹) = (1 / 2) * max 1 ((Real.sqrt ε)⁻¹) by
      rw [mul_max_of_nonneg 1 ((Real.sqrt ε)⁻¹) (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one],
    ← mul_assoc, hs2]

/-- Exact spectral $2$-norm condition number of `perturbedEigenmatrix ε` for $\varepsilon > 0$. -/
theorem norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv {ε : ℝ} (hε : 0 < ε) :
    let κ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix ε)‖ *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix ε)⁻¹‖
    κ = max (1 / Real.sqrt ε) (Real.sqrt ε) ∧ 1 / Real.sqrt ε ≤ κ := by
  dsimp only
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hEq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix ε)‖ *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix ε)⁻¹‖ =
      max (1 / Real.sqrt ε) (Real.sqrt ε) := by
    rw [norm_toEuclideanCLM_perturbedEigenmatrix hε,
      norm_toEuclideanCLM_perturbedEigenmatrix_inv hε]
    rcases le_total ε 1 with hε1 | hε1
    · have hs1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_one).mpr hε1
      have hinv1 : 1 ≤ (Real.sqrt ε)⁻¹ := (one_le_inv₀ hs_pos).mpr hs1
      rw [max_eq_left hs1, max_eq_right hinv1, max_eq_left (by rw [one_div]; exact hs1.trans hinv1)]
      field_simp [h2_ne, hs_pos.ne']
    · have hs1 : 1 ≤ Real.sqrt ε := (Real.one_le_sqrt).mpr hε1
      have hinv1 : (Real.sqrt ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      rw [max_eq_right hs1, max_eq_left hinv1,
        max_eq_right (by rw [one_div]; exact hinv1.trans hs1)]
      field_simp [h2_ne]
  exact ⟨hEq, hEq ▸ le_max_left _ _⟩

/-- `spectralCondNum` specialization for `perturbedEigenmatrix ε` ($\varepsilon > 0$). -/
theorem spectralCondNum_perturbedEigenmatrix_eq {ε : ℝ} (hε : 0 < ε) :
    spectralCondNum (perturbedEigenmatrix ε) = max (1 / Real.sqrt ε) (Real.sqrt ε) := by
  rw [spectralCondNum_square_eq_toEuclideanCLM, (isUnit_perturbedEigenmatrix hε).pinv_eq_inv]
  exact (norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv hε).1

/-- Small-parameter witness ($\varepsilon = 1/4$) showing equality with $1 / \sqrt{1/4}$. -/
theorem norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv_quarter :
    let κ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix (1 / 4))‖ *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (perturbedEigenmatrix (1 / 4))⁻¹‖
    κ = 1 / Real.sqrt (1 / 4) ∧ ¬ (1 / Real.sqrt (1 / 4) < κ) := by
  dsimp only
  have hEq := (norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv (by norm_num : (0 : ℝ) < 1 / 4)).1
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hEq, show max (1 / Real.sqrt (1 / 4)) (Real.sqrt (1 / 4)) = 1 / Real.sqrt (1 / 4) by
    rw [hsqrt]; norm_num]
  exact ⟨rfl, lt_irrefl _⟩

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius condition number $(1 + \varepsilon) / \sqrt{\varepsilon} >
1 / \sqrt{\varepsilon}$ for `perturbedEigenmatrix ε` ($\varepsilon > 0$). -/
theorem frobenius_cond_perturbedEigenmatrix_gt {ε : ℝ} (hε : 0 < ε) :
    ‖perturbedEigenmatrix ε‖ * ‖(perturbedEigenmatrix ε)⁻¹‖ = (1 + ε) / Real.sqrt ε ∧
    1 / Real.sqrt ε < ‖perturbedEigenmatrix ε‖ * ‖(perturbedEigenmatrix ε)⁻¹‖ := by
  have hEq : ‖perturbedEigenmatrix ε‖ * ‖(perturbedEigenmatrix ε)⁻¹‖ = (1 + ε) / Real.sqrt ε := by
    rw [perturbedEigenmatrix_inv_eq hε]
    have hG_sq : ‖perturbedEigenmatrix ε‖ ^ 2 = 2 * (1 + ε) := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [perturbedEigenmatrix, Complex.normSq_ofReal, Real.mul_self_sqrt hε.le]; ring
    have hInv_sq : ‖perturbedEigenmatrixInv ε‖ ^ 2 = (1 + ε) / (2 * ε) := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [perturbedEigenmatrixInv, Complex.normSq_ofReal, Real.mul_self_sqrt hε.le]
      field_simp [hε.ne']; ring
    have hprod_sq : (‖perturbedEigenmatrix ε‖ * ‖perturbedEigenmatrixInv ε‖) ^ 2 =
        ((1 + ε) / Real.sqrt ε) ^ 2 := by
      rw [mul_pow, hG_sq, hInv_sq, div_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
    nlinarith [show 0 ≤ (1 + ε) / Real.sqrt ε by positivity,
      mul_nonneg (norm_nonneg (perturbedEigenmatrix ε)) (norm_nonneg (perturbedEigenmatrixInv ε))]
  exact ⟨hEq, hEq ▸ div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr hε)⟩

/-- Van der Sluis universal column-scaling lower bound for `perturbedEigenmatrix ε`. -/
theorem van_der_sluis_perturbedEigenmatrix_scaling_gt {ε : ℝ} (hε : 0 < ε) (d : Fin 2 → ℂ)
    (hd : IsUnit (Matrix.diagonal d)) :
    let κ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (perturbedEigenmatrix ε * Matrix.diagonal d)‖ *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (perturbedEigenmatrix ε * Matrix.diagonal d)⁻¹‖
    Real.sqrt ((1 + ε) / (2 * ε)) ≤ κ ∧ 1 / Real.sqrt (2 * ε) < κ := by
  dsimp only
  have hd_ne : ∀ j : Fin 2, d j ≠ 0 :=
    fun j ↦ (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hd) j).ne_zero
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  set G := perturbedEigenmatrix ε; set D := Matrix.diagonal d
  set D_inv := Matrix.diagonal (fun j : Fin 2 ↦ (d j)⁻¹)
  have hGD_inv : (G * D)⁻¹ = D_inv * perturbedEigenmatrixInv ε := Matrix.inv_eq_left_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (perturbedEigenmatrixInv ε),
      inv_mul_perturbedEigenmatrix hε, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      show (fun j : Fin 2 ↦ (d j)⁻¹ * d j) = fun _ ↦ (1 : ℂ) from
        funext fun j ↦ inv_mul_cancel₀ (hd_ne j), Matrix.diagonal_one])
  set T₁ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (G * D)
  set T₂ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (G * D)⁻¹
  have hcol_sq : ∀ j : Fin 2, ‖d j‖ ^ 2 * (1 + ε) ≤ ‖T₁‖ ^ 2 := Fin.forall_fin_two.mpr ⟨by
    have hle := le_norm_toEuclideanCLM_fin_two_sq (G * D) 1 0 (by simp)
    have h0 : (G * D) 0 0 = d 0 := by simp [G, D, perturbedEigenmatrix]
    have h1 : (G * D) 1 0 = (Real.sqrt ε : ℂ) * d 0 := by simp [G, D, perturbedEigenmatrix]
    simp only [mul_one, mul_zero, add_zero, h0, h1, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, Real.sq_sqrt hε.le] at hle; linarith, by
    have hle := le_norm_toEuclideanCLM_fin_two_sq (G * D) 0 1 (by simp)
    have h0 : (G * D) 0 1 = d 1 := by simp [G, D, perturbedEigenmatrix]
    have h1 : (G * D) 1 1 = -((Real.sqrt ε : ℂ) * d 1) := by simp [G, D, perturbedEigenmatrix]
    simp only [mul_zero, zero_add, mul_one, h0, h1, norm_neg, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Real.sq_sqrt hε.le] at hle; linarith⟩
  set M := max ‖d 0‖ ‖d 1‖
  have hM_pos : 0 < M := lt_max_of_lt_left (norm_pos_iff.mpr (hd_ne 0))
  have hT1_sq : M ^ 2 * (1 + ε) ≤ ‖T₁‖ ^ 2 := by
    rcases max_choice ‖d 0‖ ‖d 1‖ with hM | hM <;> rw [show M = _ from hM]
    · exact hcol_sq 0
    · exact hcol_sq 1
  have hT2_sq : M⁻¹ ^ 2 / (2 * ε) ≤ ‖T₂‖ ^ 2 := by
    have hle := le_norm_toEuclideanCLM_fin_two_sq ((G * D)⁻¹) 0 1 (by simp)
    have h0 : (G * D)⁻¹ 0 1 = (d 0)⁻¹ * ((1 / 2 : ℂ) * ((Real.sqrt ε : ℂ))⁻¹) := by
      rw [hGD_inv]; simp [D_inv, perturbedEigenmatrixInv]
    have h1 : (G * D)⁻¹ 1 1 = -((d 1)⁻¹ * ((1 / 2 : ℂ) * ((Real.sqrt ε : ℂ))⁻¹)) := by
      rw [hGD_inv]; simp [D_inv, perturbedEigenmatrixInv]
    simp only [mul_zero, zero_add, mul_one, h0, h1, norm_neg] at hle
    have hn (z : ℂ) : ‖z * ((1 / 2 : ℂ) * ((Real.sqrt ε : ℂ))⁻¹)‖ ^ 2 = ‖z‖ ^ 2 / (4 * ε) := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      norm_num; rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hε.le]; ring
    rw [hn (d 0)⁻¹, hn (d 1)⁻¹, norm_inv, norm_inv] at hle
    have hi_sq (j : Fin 2) (hj : ‖d j‖ ≤ M) : M⁻¹ ^ 2 ≤ ‖d j‖⁻¹ ^ 2 :=
      (sq_le_sq₀ (inv_nonneg.mpr hM_pos.le) (inv_nonneg.mpr (norm_nonneg _))).mpr
        (inv_anti₀ (norm_pos_iff.mpr (hd_ne j)) hj)
    have hsum := add_le_add (hi_sq 0 (le_max_left _ _)) (hi_sq 1 (le_max_right _ _))
    calc M⁻¹ ^ 2 / (2 * ε) = (2 * M⁻¹ ^ 2) / (4 * ε) := by ring
      _ ≤ (‖d 0‖⁻¹ ^ 2 + ‖d 1‖⁻¹ ^ 2) / (4 * ε) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ‖T₂‖ ^ 2 := by rw [add_div]; exact hle
  have hprod_sq : (1 + ε) / (2 * ε) ≤ (‖T₁‖ * ‖T₂‖) ^ 2 := by
    calc (1 + ε) / (2 * ε) = (M ^ 2 * (1 + ε)) * (M⁻¹ ^ 2 / (2 * ε)) := by
          field_simp [hM_pos.ne', hε.ne']
      _ ≤ ‖T₁‖ ^ 2 * ‖T₂‖ ^ 2 := mul_le_mul hT1_sq hT2_sq (by positivity) (sq_nonneg _)
      _ = (‖T₁‖ * ‖T₂‖) ^ 2 := (mul_pow _ _ _).symm
  have hle : Real.sqrt ((1 + ε) / (2 * ε)) ≤ ‖T₁‖ * ‖T₂‖ := by
    rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg T₁) (norm_nonneg T₂))]
    exact Real.sqrt_le_sqrt hprod_sq
  have hlt : 1 / Real.sqrt (2 * ε) < Real.sqrt ((1 + ε) / (2 * ε)) := by
    rw [show 1 / Real.sqrt (2 * ε) = Real.sqrt (1 / (2 * ε)) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) (by positivity))
  exact ⟨hle, hlt.trans_le hle⟩

private lemma jordanTwoOne_sub_one_sq : (jordanTwoOne - 1) ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, jordanTwoOne, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left eigenvector $w_1 = (0, 1)^T$ and characterization of all adjoint eigenvectors at $1$. -/
theorem jordanTwoOne_conjTranspose_eigenvec :
    jordanTwoOneᴴ *ᵥ (![0, 1] : Fin 2 → ℂ) = ![0, 1] ∧
    ∀ w : Fin 2 → ℂ, jordanTwoOneᴴ *ᵥ w = w ↔ w 0 = 0 := by
  refine ⟨by ext i; fin_cases i <;>
    simp [jordanTwoOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two], fun w ↦ ?_⟩
  rw [funext_iff, Fin.forall_fin_two]
  simp [jordanTwoOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Generalized left eigenvector $(A^* - I) w_2 = w_1$ and $(A^* - I)^2 w_2 = 0$. -/
theorem jordanTwoOne_conjTranspose_genEigenvec :
    (jordanTwoOneᴴ - 1) *ᵥ (![1, 0] : Fin 2 → ℂ) = ![0, 1] ∧
    ((jordanTwoOneᴴ - 1) ^ 2) *ᵥ (![1, 0] : Fin 2 → ℂ) = 0 := by
  have hsq : (jordanTwoOneᴴ - 1) ^ 2 = 0 := by
    rw [show jordanTwoOneᴴ - 1 = (jordanTwoOne - 1)ᴴ by simp, ← Matrix.conjTranspose_pow,
      jordanTwoOne_sub_one_sq, Matrix.conjTranspose_zero]
  refine ⟨?_, by rw [hsq, Matrix.zero_mulVec]⟩
  ext i; fin_cases i <;> simp [jordanTwoOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Linear Koopman eigenfunction $\langle y, w_1 \rangle = y_1$ for $\dot{y} = A y$. -/
theorem jordanTwoOne_linear_koopman_eigenfunction (y : Fin 2 → ℂ) :
    y ⬝ᵥ star (![0, 1] : Fin 2 → ℂ) = y 1 ∧
    (jordanTwoOne *ᵥ y) ⬝ᵥ star (![0, 1] : Fin 2 → ℂ) = y ⬝ᵥ star (![0, 1] : Fin 2 → ℂ) := by
  simp [jordanTwoOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Linear Koopman generalized eigenfunction $\langle y, w_2 \rangle = y_0$ for $\dot{y} = A y$. -/
theorem jordanTwoOne_linear_koopman_genEigenfunction (y : Fin 2 → ℂ) :
    y ⬝ᵥ star (![1, 0] : Fin 2 → ℂ) = y 0 ∧
    ((jordanTwoOne - 1) *ᵥ y) ⬝ᵥ star (![1, 0] : Fin 2 → ℂ) = y ⬝ᵥ star (![0, 1] : Fin 2 → ℂ) ∧
    (((jordanTwoOne - 1) ^ 2) *ᵥ y) ⬝ᵥ star (![1, 0] : Fin 2 → ℂ) = 0 := by
  refine ⟨by simp [dotProduct, Fin.sum_univ_two], ?_,
    by rw [jordanTwoOne_sub_one_sq, Matrix.zero_mulVec, zero_dotProduct]⟩
  simp [jordanTwoOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 3. Complex Schur form with prescribed eigenvalue order, flags, and projectors -/

/-- **Complex Schur form with prescribed eigenvalue ordering**: $A = Q T Q^*$ with $Q \in U(r)$,
upper-triangular $T$, and diagonal matching `lam` (`(lam : Multiset ℂ) = A.charpoly.roots`). -/
theorem exists_unitary_isUpperTriangular_schur_form {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    {lam : List ℂ} (hlam : (lam : Multiset ℂ) = A.charpoly.roots) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin r) ℂ, ∃ T : Matrix (Fin r) (Fin r) ℂ,
      T.IsUpperTriangular ∧
      (∀ i : Fin r, T i i = lam[i.1]'(i.isLt.trans_eq
        (Matrix.length_eq_of_coe_eq_roots_charpoly (IsAlgClosed.splits A.charpoly) hlam).symm)) ∧
      A = Q * T * Qᴴ := by
  obtain ⟨Q, hQ, htri, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex A hlam
  have hQ_right : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  refine ⟨Q, hQ, star Q * A * Q, htri, hdiag, ?_⟩
  calc A = (Q * Qᴴ) * A * (Q * Qᴴ) := by simp [hQ_right]
    _ = Q * (star Q * A * Q) * Qᴴ := by simp only [star_eq_conjTranspose, Matrix.mul_assoc]

private lemma unitary_conj_pow {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (M : Matrix (Fin r) (Fin r) ℂ) (k : ℕ) :
    (Q * M * Qᴴ) ^ k = Q * (M ^ k) * Qᴴ := by
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQ_right : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  induction k with
  | zero => simp [hQ_right]
  | succ k ih =>
    calc (Q * M * Qᴴ) ^ (k + 1) = Q * M ^ k * (Qᴴ * Q) * M * Qᴴ := by
          rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
      _ = Q * (M ^ (k + 1)) * Qᴴ := by
          rw [hQ_left, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

/-- **Normal-plus-nilpotent Schur splitting**: $T = D + N$ and $A = Q D Q^* + Q N Q^*$ with
`IsStarNormal (Q * D * Qᴴ)` and $(Q N Q^*)^r = 0$. -/
theorem schur_normal_add_nilpotent {r : ℕ} {A Q T : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hT : T.IsUpperTriangular) (hA : A = Q * T * Qᴴ) :
    let D_diag := Matrix.diagonal (fun i ↦ T i i); let N := T - D_diag
    T = D_diag + N ∧ A = Q * D_diag * Qᴴ + Q * N * Qᴴ ∧
      IsStarNormal (Q * D_diag * Qᴴ) ∧ (Q * N * Qᴴ) ^ r = 0 := by
  dsimp only; set D_diag := Matrix.diagonal (fun i ↦ T i i); set N := T - D_diag
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hTD : T = D_diag + N := (add_sub_cancel D_diag T).symm
  have hconj_mul (X Y : Matrix (Fin r) (Fin r) ℂ) :
      (Q * X * Qᴴ) * (Q * Y * Qᴴ) = Q * (X * Y) * Qᴴ := by
    calc (Q * X * Qᴴ) * (Q * Y * Qᴴ) = Q * X * (Qᴴ * Q) * Y * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (X * Y) * Qᴴ := by rw [hQ_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDcomm : D_diagᴴ * D_diag = D_diag * D_diagᴴ := by
    simp only [D_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm (star (T i i)) (T i i)
  have hnorm : IsStarNormal (Q * D_diag * Qᴴ) := ⟨by
    rw [commute_iff_eq, star_eq_conjTranspose,
      show (Q * D_diag * Qᴴ)ᴴ = Q * D_diagᴴ * Qᴴ by simp [Matrix.mul_assoc],
      hconj_mul, hconj_mul, hDcomm]⟩
  have hN_tri : N.IsUpperTriangular := fun i j hji ↦ by
    change j < i at hji; simp [N, D_diag, hT hji, Matrix.diagonal_apply_ne _ (ne_of_gt hji)]
  have hN_pow : N ^ r = 0 := by
    simpa using Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hN_tri
      (fun i ↦ by simp [N, D_diag])
  refine ⟨hTD, by rw [hA, hTD, Matrix.mul_add, Matrix.add_mul], hnorm, ?_⟩
  rw [unitary_conj_pow hQ N r, hN_pow, Matrix.mul_zero, Matrix.zero_mul]

private lemma submatrix_castLE_orthonormal {r i : ℕ} {Q : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hi : i ≤ r) :
    (Q.submatrix id (Fin.castLE hi))ᴴ * Q.submatrix id (Fin.castLE hi) = 1 := by
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  ext a b; simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hi).eq_iff] using
    congr_fun (congr_fun hQ_left (Fin.castLE hi a)) (Fin.castLE hi b)

/-- **Flag of invariant subspaces and Rayleigh compressions**: for $i \le r$, $Q_i^* Q_i = I_i$,
$T_i$ is upper triangular, $A Q_i = Q_i T_i$, and $Q_i^* A Q_i = T_i$. -/
theorem schur_invariant_flag_and_rayleigh {r i : ℕ} {A Q T : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hT : T.IsUpperTriangular) (hA : A = Q * T * Qᴴ)
    (hi : i ≤ r) :
    let Q_i := Q.submatrix id (Fin.castLE hi)
    let T_i := T.submatrix (Fin.castLE hi) (Fin.castLE hi)
    Q_iᴴ * Q_i = 1 ∧ T_i.IsUpperTriangular ∧ A * Q_i = Q_i * T_i ∧ Q_iᴴ * A * Q_i = T_i := by
  dsimp only; set Q_i := Q.submatrix id (Fin.castLE hi)
  set T_i := T.submatrix (Fin.castLE hi) (Fin.castLE hi)
  have hQi_orth := submatrix_castLE_orthonormal hQ hi
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hAQ : A * Q = Q * T := by rw [hA, Matrix.mul_assoc, hQ_left, Matrix.mul_one]
  have hAQi : A * Q_i = Q_i * T_i := by
    ext k j
    have hcol : (A * Q_i) k j = (Q * T) k (Fin.castLE hi j) := by
      rw [← hAQ]; simp [Q_i, Matrix.mul_apply]
    rw [hcol, Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin i ↪ Fin r := ⟨Fin.castLE hi, Fin.castLE_injective hi⟩
    rw [show ∑ m' : Fin i, Q_i k m' * T_i m' j =
      ∑ m ∈ Finset.univ.map emb, Q k m * T m (Fin.castLE hi j) by rw [Finset.sum_map]; rfl]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
    have hge : i ≤ m.1 := by
      by_contra hlt_i
      exact hm (Finset.mem_map.mpr ⟨⟨m.1, Nat.lt_of_not_le hlt_i⟩, Finset.mem_univ _, rfl⟩)
    rw [hT (Fin.lt_def.mpr (lt_of_lt_of_le j.isLt hge)), mul_zero]
  exact ⟨hQi_orth, fun a b hab ↦ hT hab, hAQi,
    by rw [Matrix.mul_assoc, hAQi, ← Matrix.mul_assoc, hQi_orth, Matrix.one_mul]⟩

/-- First-column eigenvector specialization: column $0$ of $Q$ satisfies $A q_0 = T_{0, 0} q_0$. -/
theorem schur_first_col_eigenvector {r : ℕ} (hr : 0 < r) {A Q T : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hT : T.IsUpperTriangular) (hA : A = Q * T * Qᴴ) :
    A *ᵥ (fun k ↦ Q k ⟨0, hr⟩) = T ⟨0, hr⟩ ⟨0, hr⟩ • (fun k ↦ Q k ⟨0, hr⟩) := by
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hAQ : A * Q = Q * T := by rw [hA, Matrix.mul_assoc, hQ_left, Matrix.mul_one]
  ext m; rw [show (A *ᵥ fun k ↦ Q k ⟨0, hr⟩) m = (Q * T) m ⟨0, hr⟩ by
    rw [← hAQ]; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply],
    Matrix.mul_apply, Finset.sum_eq_single ⟨0, hr⟩]
  · simp [mul_comm]
  · intro j _ hj
    have h0 : T j ⟨0, hr⟩ = 0 := hT (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦ hj (Fin.ext hz)))
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orthogonal projector $P_i = Q_{:,1:i} Q_{:,1:i}^*$ onto the $i$-th Schur flag subspace. -/
def schurPrefixProj {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℂ) {i : ℕ} (hi : i ≤ r) :
    Matrix (Fin r) (Fin r) ℂ :=
  Q.submatrix id (Fin.castLE hi) * (Q.submatrix id (Fin.castLE hi))ᴴ
theorem schurPrefixProj_def {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℂ) {i : ℕ} (hi : i ≤ r) :
    schurPrefixProj Q hi =
      Q.submatrix id (Fin.castLE hi) * (Q.submatrix id (Fin.castLE hi))ᴴ := by rfl
theorem isHermitian_schurPrefixProj {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℂ) {i : ℕ} (hi : i ≤ r) :
    (schurPrefixProj Q hi).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
theorem schurPrefixProj_mul_self {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) {i : ℕ} (hi : i ≤ r) :
    schurPrefixProj Q hi * schurPrefixProj Q hi = schurPrefixProj Q hi := by
  calc schurPrefixProj Q hi * schurPrefixProj Q hi
      = Q.submatrix id (Fin.castLE hi) *
          ((Q.submatrix id (Fin.castLE hi))ᴴ * Q.submatrix id (Fin.castLE hi)) *
          (Q.submatrix id (Fin.castLE hi))ᴴ := by simp only [schurPrefixProj_def, Matrix.mul_assoc]
    _ = schurPrefixProj Q hi := by rw [submatrix_castLE_orthonormal hQ hi, Matrix.mul_one]; rfl

/-- Rank-one increment identity $P_{i+1} - P_i = q_i q_i^*$ for consecutive Schur projectors. -/
theorem schurPrefixProj_succ_sub_eq_col_mul {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    schurPrefixProj Q i.isLt - schurPrefixProj Q i.isLt.le =
      Matrix.replicateCol (Fin 1) (fun k ↦ Q k i) *
        (Matrix.replicateCol (Fin 1) (fun k ↦ Q k i))ᴴ := by
  ext a b
  simp only [schurPrefixProj_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, id_eq, Matrix.replicateCol_apply, Fin.sum_univ_one]
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ m : Fin i.1, Fin.castLE i.isLt m.castSucc = Fin.castLE i.isLt.le m := fun _ ↦ rfl
  have hlast : Fin.castLE i.isLt (Fin.last i.1) = i := by ext; rfl
  simp only [hcast, hlast, add_sub_cancel_left]

/-- Loewner monotonicity of Schur prefix projectors: $P_{i+1} - P_i$ is positive semidefinite. -/
theorem posSemidef_schurPrefixProj_succ_sub {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    (schurPrefixProj Q i.isLt - schurPrefixProj Q i.isLt.le).PosSemidef := by
  rw [schurPrefixProj_succ_sub_eq_col_mul]; exact Matrix.posSemidef_self_mul_conjTranspose _

/-! ### 4. Adjoint and transpose Schur forms via the order-reversing permutation -/

/-- Order-reversing permutation matrix $\Pi_r \in M_r(\mathbb{k})$ sending column $j$ to
$\mathrm{rev}(j) = r - 1 - j$. -/
def revPermMatrix {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) : Matrix (Fin r) (Fin r) 𝕜 :=
  (Fin.revPerm : Equiv.Perm (Fin r)).toPEquiv.toMatrix
theorem revPermMatrix_def {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) :
    revPermMatrix (𝕜 := 𝕜) r = (Fin.revPerm : Equiv.Perm (Fin r)).toPEquiv.toMatrix := by rfl
@[simp] theorem revPermMatrix_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) (i j : Fin r) :
    revPermMatrix (𝕜 := 𝕜) r i j = if Fin.rev j = i then 1 else 0 := by
  rw [revPermMatrix_def, PEquiv.toMatrix_apply]; refine if_congr ?_ rfl rfl
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Fin.revPerm_apply]
  exact ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
@[simp] theorem revPermMatrix_transpose {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) :
    (revPermMatrix (𝕜 := 𝕜) r)ᵀ = revPermMatrix r := by
  rw [revPermMatrix_def, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, Fin.revPerm_symm]
@[simp] theorem revPermMatrix_map_star {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] (r : ℕ) :
    (revPermMatrix (𝕜 := 𝕜) r).map star = revPermMatrix r := by
  ext i j; simp only [Matrix.map_apply, revPermMatrix_apply]; split_ifs <;> simp
@[simp] theorem revPermMatrix_conjTranspose {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] (r : ℕ) :
    (revPermMatrix (𝕜 := 𝕜) r)ᴴ = revPermMatrix r := by
  rw [Matrix.conjTranspose, revPermMatrix_transpose, revPermMatrix_map_star]
@[simp] theorem revPermMatrix_mul_self {𝕜 : Type*} [Semiring 𝕜] (r : ℕ) :
    revPermMatrix (𝕜 := 𝕜) r * revPermMatrix r = 1 := by
  rw [revPermMatrix_def, PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [Matrix.one_apply]
theorem revPermMatrix_mem_unitaryGroup (r : ℕ) :
    revPermMatrix (𝕜 := ℂ) r ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, revPermMatrix_conjTranspose,
    revPermMatrix_mul_self]
private lemma revPermMatrix_conj_apply {𝕜 : Type*} [Semiring 𝕜] (r : ℕ)
    (B : Matrix (Fin r) (Fin r) 𝕜) (i j : Fin r) :
    ((revPermMatrix (𝕜 := 𝕜) r)ᵀ * B * revPermMatrix (𝕜 := 𝕜) r) i j =
      B (Fin.rev i) (Fin.rev j) := by
  rw [revPermMatrix_transpose, revPermMatrix_def, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]; simp [Fin.revPerm_symm]

/-- **Adjoint Schur form via column reversal**: $Q \Pi \in U(r)$, $\Pi^T T^* \Pi$ is upper
triangular with reversed conjugate diagonal, and $A^* = (Q \Pi) (\Pi^T T^* \Pi) (Q \Pi)^*$. -/
theorem conjTranspose_schur_form_via_revPermMatrix {r : ℕ} {A Q T : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hT : T.IsUpperTriangular) (hA : A = Q * T * Qᴴ) :
    let P_rev := revPermMatrix (𝕜 := ℂ) r
    Q * P_rev ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
    (P_revᵀ * Tᴴ * P_rev).IsUpperTriangular ∧
    (∀ i : Fin r, (P_revᵀ * Tᴴ * P_rev) i i = star (T (Fin.rev i) (Fin.rev i))) ∧
    Aᴴ = (Q * P_rev) * (P_revᵀ * Tᴴ * P_rev) * (Q * P_rev)ᴴ := by
  dsimp only; set P_rev := revPermMatrix (𝕜 := ℂ) r
  refine ⟨Submonoid.mul_mem _ hQ (revPermMatrix_mem_unitaryGroup r), fun i j hji ↦ ?_,
    fun i ↦ by rw [revPermMatrix_conj_apply, Matrix.conjTranspose_apply], ?_⟩
  · have h0 : T j.rev i.rev = 0 := hT (Fin.rev_lt_rev.mpr hji)
    rw [revPermMatrix_conj_apply, Matrix.conjTranspose_apply, h0, star_zero]
  · have h1 : P_rev * P_revᵀ = 1 := by simp [P_rev]
    have h2 : P_rev * P_revᴴ = 1 := by simp [P_rev]
    calc Aᴴ = Q * 1 * Tᴴ * 1 * Qᴴ := by simp [hA, Matrix.mul_assoc]
      _ = Q * (P_rev * P_revᵀ) * Tᴴ * (P_rev * P_revᴴ) * Qᴴ := by rw [h1, h2]
      _ = (Q * P_rev) * (P_revᵀ * Tᴴ * P_rev) * (Q * P_rev)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Transpose Schur form via column reversal**: $\overline{Q \Pi} = (Q \Pi)^{*T} \in U(r)$,
$\Pi^T T^T \Pi$ is upper triangular with reversed diagonal, and
$A^T = \overline{Q \Pi} (\Pi^T T^T \Pi) (\overline{Q \Pi})^* =
(Q \Pi)^{*T} (\Pi^T T^T \Pi) (Q \Pi)^T$. -/
theorem transpose_schur_form_via_revPermMatrix {r : ℕ} {A Q T : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hT : T.IsUpperTriangular) (hA : A = Q * T * Qᴴ) :
    let P_rev := revPermMatrix (𝕜 := ℂ) r
    (Q * P_rev).map star ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
    (P_revᵀ * Tᵀ * P_rev).IsUpperTriangular ∧
    (∀ i : Fin r, (P_revᵀ * Tᵀ * P_rev) i i = T (Fin.rev i) (Fin.rev i)) ∧
    Aᵀ = (Q * P_rev).map star * (P_revᵀ * Tᵀ * P_rev) * ((Q * P_rev).map star)ᴴ ∧
    Aᵀ = (Q * P_rev)ᴴᵀ * (P_revᵀ * Tᵀ * P_rev) * (Q * P_rev)ᵀ := by
  dsimp only; set P_rev := revPermMatrix (𝕜 := ℂ) r
  obtain ⟨hQP, _, _, hAdj⟩ := conjTranspose_schur_form_via_revPermMatrix hQ hT hA
  have hQP_right : (Q * P_rev) * (Q * P_rev)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQP
  have hmul_map (M N : Matrix (Fin r) (Fin r) ℂ) :
      (M * N).map star = M.map star * N.map star := Matrix.map_mul (f := starRingEnd ℂ)
  have hstar_adj (M : Matrix (Fin r) (Fin r) ℂ) : (Mᴴ).map star = Mᵀ := by ext i j; simp
  have hadj_star (M : Matrix (Fin r) (Fin r) ℂ) : (M.map star)ᴴ = Mᵀ := by ext i j; simp
  have htr_adj (M : Matrix (Fin r) (Fin r) ℂ) : (Mᴴ)ᵀ = M.map star := by ext i j; simp
  have hY : (P_revᵀ * Tᴴ * P_rev).map star = P_revᵀ * Tᵀ * P_rev := by
    ext i j; simp only [P_rev, Matrix.map_apply, revPermMatrix_conj_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, star_star]
  have hAT : Aᵀ = (Q * P_rev).map star * (P_revᵀ * Tᵀ * P_rev) * ((Q * P_rev).map star)ᴴ := by
    calc Aᵀ = (Aᴴ).map star := (hstar_adj A).symm
      _ = ((Q * P_rev) * (P_revᵀ * Tᴴ * P_rev) * (Q * P_rev)ᴴ).map star := by rw [hAdj]
      _ = (Q * P_rev).map star * (P_revᵀ * Tᴴ * P_rev).map star * ((Q * P_rev)ᴴ).map star := by
          rw [hmul_map ((Q * P_rev) * _), hmul_map (Q * P_rev)]
      _ = (Q * P_rev).map star * (P_revᵀ * Tᵀ * P_rev) * ((Q * P_rev).map star)ᴴ := by
          rw [hY, hstar_adj (Q * P_rev), ← hadj_star (Q * P_rev)]
  refine ⟨?_, fun i j hji ↦ ?_, fun i ↦ by rw [revPermMatrix_conj_apply, Matrix.transpose_apply],
    hAT, by rw [htr_adj (Q * P_rev), ← hadj_star (Q * P_rev)]; exact hAT⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hadj_star, ← hstar_adj, ← hmul_map,
      hQP_right]; ext i j; simp [Matrix.one_apply]
  · have h0 : T j.rev i.rev = 0 := hT (Fin.rev_lt_rev.mpr hji)
    rw [revPermMatrix_conj_apply, Matrix.transpose_apply, h0]

end Papers.arxiv_2312_15837
