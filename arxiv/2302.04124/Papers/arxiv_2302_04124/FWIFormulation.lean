
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "An extended Gauss-Newton
   method for full waveform inversion", arXiv:2302.04124, https://arxiv.org/abs/2302.04124.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04124.MatrixIdentities
public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Frequency-Domain Full Waveform Inversion and Gauss-Newton Matrix System

This module formalizes Section 3 ("Theory", Equations (4)–(18)) and the pseudo-Hessian comparison
of Section 5 (lines 515–516) of Ali Gholami, *An extended Gauss-Newton method for full waveform
inversion* (`arXiv:2302.04124v2`):

- **Equations (4)–(6)** (`helmholtzMatrix`, `forwardOp`, `forwardMatrix`, `wavefield`,
  `dataResidual`, `dataResidualMatrix`, `misfitObjective`):
  frequency-domain Helmholtz operator `A(m) = Δ + ω² diag(m)`, multisource forward modeling
  `F_i(m) = P A(m)⁻¹ b_i`, and least-squares misfit `E(m) = (1/2) ∑_i ‖F_i(m) - d_i‖₂²`.
- **Exact resolvent / secant perturbation identities** (`helmholtzMatrix_inv_sub_inv`,
  `forwardMatrix_sub_eq`):
  `F(m + δm) - F(m) = - S(m) diag(δm) U(m + δm)ᴴ`.
- **Equations (8)–(9)** (`jacobianMatrix`, `hasFDerivAt_helmholtzMatrix_inv`,
  `hasFDerivAt_forwardOp`, `hasFDerivAt_misfitObjective`):
  Fréchet derivatives of `A(m)⁻¹`, `F_i(m)`, and `E(m)` with respect to real model parameters `m`.
- **Equations (13)–(18)** (`receiverGreenMatrix`, `sourceWavefieldMatrix`,
  `gnGradientVec_eq_hadamard`, `gnGradientVec_apply_eq_diag`,
  `gnHessianMatrix_eq_hadamard_transpose`, `gaussNewton_system_iff_diag_eq`):
  Hadamard and diagonal matrix representations of the Gauss-Newton gradient and Hessian, and
  equivalence of the standard Gauss-Newton system with the diagonal matrix equation
  `[Sᴴ S diag(δm) Uᴴ U]_jj = [Sᴴ Δd U]_jj`.
- **Pseudo-Hessian comparison** (`pseudoHessianDiag`,
  `pseudoHessianDiag_eq_diag_conjTranspose_mul`):
  diagonal source-side scaling `∑_i |U_{ij}|² = (Uᴴ U)_{jj}`.
-/

public section

namespace Papers.arxiv_2302_04124

open Matrix
open scoped Matrix RCLike Topology Matrix.Norms.Operator

section ForwardModel

variable {n : Type*} [DecidableEq n]

/-- Frequency-domain Helmholtz operator `A(m) = Δ + ω² diag(m)` (`EGN_final_2024.tex`, Section 3,
line 182). -/
def helmholtzMatrix (Δ : Matrix n n ℂ) (ω : ℂ) (m : n → ℝ) : Matrix n n ℂ :=
  Δ + (ω ^ 2) • Matrix.diagonal (fun j => (m j : ℂ))

theorem helmholtzMatrix_def (Δ : Matrix n n ℂ) (ω : ℂ) (m : n → ℝ) :
    helmholtzMatrix Δ ω m = Δ + (ω ^ 2) • Matrix.diagonal (fun j => (m j : ℂ)) := by
  unfold helmholtzMatrix; rfl

@[simp]
theorem helmholtzMatrix_apply (Δ : Matrix n n ℂ) (ω : ℂ) (m : n → ℝ) (i j : n) :
    helmholtzMatrix Δ ω m i j = Δ i j + if i = j then ω ^ 2 * (m i : ℂ) else 0 := by
  simp [helmholtzMatrix, Matrix.diagonal_apply]

/-- Wavefield `u_i = A(m)⁻¹ b_i` for a single source vector `b` (`EGN_final_2024.tex`, line 182). -/
noncomputable def wavefield [Fintype n] (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (m : n → ℝ) :
    n → ℂ :=
  (helmholtzMatrix Δ ω m)⁻¹ *ᵥ b

theorem wavefield_def [Fintype n] (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (m : n → ℝ) :
    wavefield Δ ω b m = (helmholtzMatrix Δ ω m)⁻¹ *ᵥ b := by
  unfold wavefield; rfl

/-- Single-source forward modeling operator `F_i(m) = P A(m)⁻¹ b_i`
(`EGN_final_2024.tex`, eq. `F`). -/
noncomputable def forwardOp [Fintype n] {r : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (b : n → ℂ) (m : n → ℝ) : r → ℂ :=
  (P * (helmholtzMatrix Δ ω m)⁻¹) *ᵥ b

theorem forwardOp_def [Fintype n] {r : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (b : n → ℂ) (m : n → ℝ) :
    forwardOp P Δ ω b m = (P * (helmholtzMatrix Δ ω m)⁻¹) *ᵥ b := by
  unfold forwardOp; rfl

theorem forwardOp_eq_mulVec_wavefield [Fintype n] {r : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (m : n → ℝ) :
    forwardOp P Δ ω b m = P *ᵥ wavefield Δ ω b m := by
  rw [forwardOp_def, wavefield_def, Matrix.mulVec_mulVec]

/-- Multisource forward modeling matrix `F(m) = P A(m)⁻¹ B`
(`EGN_final_2024.tex`, eq. `F` & `S_GN`). -/
noncomputable def forwardMatrix [Fintype n] {r s : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (B : Matrix n s ℂ) (m : n → ℝ) : Matrix r s ℂ :=
  P * (helmholtzMatrix Δ ω m)⁻¹ * B

theorem forwardMatrix_def [Fintype n] {r s : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (B : Matrix n s ℂ) (m : n → ℝ) :
    forwardMatrix P Δ ω B m = P * (helmholtzMatrix Δ ω m)⁻¹ * B := by
  unfold forwardMatrix; rfl

theorem forwardMatrix_col [Fintype n] {r s : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (B : Matrix n s ℂ) (m : n → ℝ) (i : s) (j : r) :
    forwardMatrix P Δ ω B m j i = forwardOp P Δ ω (fun k => B k i) m j := by
  simp [forwardMatrix_def, forwardOp_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Single-source data residual `δd_i = F_i(m) - d_i` (`EGN_final_2024.tex`, line 198). -/
noncomputable def dataResidual [Fintype n] {r : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (b : n → ℂ) (d : r → ℂ) (m : n → ℝ) : r → ℂ :=
  forwardOp P Δ ω b m - d

theorem dataResidual_def [Fintype n] {r : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (b : n → ℂ) (d : r → ℂ) (m : n → ℝ) :
    dataResidual P Δ ω b d m = forwardOp P Δ ω b m - d := by
  unfold dataResidual; rfl

/-- Multisource data residual matrix `Δd = F(m) - D` (`EGN_final_2024.tex`, line 230). -/
noncomputable def dataResidualMatrix [Fintype n] {r s : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) :
    Matrix r s ℂ :=
  forwardMatrix P Δ ω B m - D

theorem dataResidualMatrix_def [Fintype n] {r s : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) :
    dataResidualMatrix P Δ ω B D m = forwardMatrix P Δ ω B m - D := by
  unfold dataResidualMatrix; rfl

theorem dataResidualMatrix_col [Fintype n] {r s : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ)
    (i : s) (j : r) :
    dataResidualMatrix P Δ ω B D m j i =
      dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m j := by
  simp [dataResidualMatrix_def, dataResidual_def, forwardMatrix_col]

/-- Frequency-domain FWI least-squares misfit objective
`E(m) = (1/2) ∑_{i=1}^{N_s} ‖F_i(m) - d_i‖₂²` (`EGN_final_2024.tex`, eq. `main_obj`). -/
noncomputable def misfitObjective [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq (dataResidualMatrix P Δ ω B D m)

theorem misfitObjective_def [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) :
    misfitObjective P Δ ω B D m = (1 / 2 : ℝ) * frobNormSq (dataResidualMatrix P Δ ω B D m) := by
  unfold misfitObjective; rfl

theorem misfitObjective_eq_sum_vecNormSq [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) :
    misfitObjective P Δ ω B D m =
      (1 / 2 : ℝ) *
        ∑ i : s, vecNormSq (dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m) := by
  rw [misfitObjective_def, frobNormSq_def,
    Finset.sum_comm (s := (Finset.univ : Finset r)) (t := (Finset.univ : Finset s))]
  simp only [vecNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dataResidualMatrix_col]

/-- Receiver-side Green function matrix `S = P A(m)⁻¹`
(`EGN_final_2024.tex`, eq. `S_GN`, macro `\G`). -/
noncomputable def receiverGreenMatrix [Fintype n] {r : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (m : n → ℝ) : Matrix r n ℂ :=
  P * (helmholtzMatrix Δ ω m)⁻¹

theorem receiverGreenMatrix_def [Fintype n] {r : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (m : n → ℝ) :
    receiverGreenMatrix P Δ ω m = P * (helmholtzMatrix Δ ω m)⁻¹ := by
  unfold receiverGreenMatrix; rfl

/-- Scaled source-side wavefield matrix `U = star(ω²) • (Bᴴ A(m)⁻¹ᴴ)` (`EGN_final_2024.tex`,
eq. `S_GN`, macro `\S`; equals `ω² Bᴴ A(m)⁻¹ᴴ` for real `ω`). -/
noncomputable def sourceWavefieldMatrix [Fintype n] {s : Type*} (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (m : n → ℝ) : Matrix s n ℂ :=
  star (ω ^ 2) • (Bᴴ * (helmholtzMatrix Δ ω m)⁻¹ᴴ)

theorem sourceWavefieldMatrix_def [Fintype n] {s : Type*} (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (m : n → ℝ) :
    sourceWavefieldMatrix Δ ω B m = star (ω ^ 2) • (Bᴴ * (helmholtzMatrix Δ ω m)⁻¹ᴴ) := by
  unfold sourceWavefieldMatrix; rfl

theorem sourceWavefieldMatrix_of_real [Fintype n] {s : Type*} (Δ : Matrix n n ℂ) (ω : ℝ)
    (B : Matrix n s ℂ) (m : n → ℝ) :
    sourceWavefieldMatrix Δ (ω : ℂ) B m =
      ((ω ^ 2 : ℝ) : ℂ) • (Bᴴ * (helmholtzMatrix Δ (ω : ℂ) m)⁻¹ᴴ) := by
  rw [sourceWavefieldMatrix_def]
  congr 1
  simp [RCLike.star_def]

theorem sourceWavefieldMatrix_apply [Fintype n] {s : Type*} (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (m : n → ℝ) (i : s) (j : n) :
    sourceWavefieldMatrix Δ ω B m i j =
      star (ω ^ 2) * star (wavefield Δ ω (fun k => B k i) m j) := by
  simp only [sourceWavefieldMatrix_def, wavefield_def, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, smul_eq_mul, star_sum, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr (M := ℂ) (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun k _ => ?_
  rw [mul_comm (star (B k i))]

end ForwardModel

section ResolventAndDerivatives

variable {n : Type*} [DecidableEq n]

/-- Difference of Helmholtz operators under a model perturbation `δm` is diagonal:
`A(m + δm) - A(m) = ω² diag(δm)`. -/
theorem helmholtzMatrix_sub (Δ : Matrix n n ℂ) (ω : ℂ) (m δm : n → ℝ) :
    helmholtzMatrix Δ ω (m + δm) - helmholtzMatrix Δ ω m =
      (ω ^ 2) • Matrix.diagonal (fun j => (δm j : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, helmholtzMatrix_apply, ↓reduceIte, Pi.add_apply,
      Complex.ofReal_add, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    ring
  · simp [hij]

/-- Exact resolvent identity for perturbed Helmholtz matrices:
`A(m + δm)⁻¹ - A(m)⁻¹ = - (A(m)⁻¹ * (ω² diag(δm)) * A(m + δm)⁻¹)`. -/
theorem helmholtzMatrix_inv_sub_inv [Fintype n] (Δ : Matrix n n ℂ) (ω : ℂ) (m δm : n → ℝ)
    (hA : IsUnit (helmholtzMatrix Δ ω m))
    (hA' : IsUnit (helmholtzMatrix Δ ω (m + δm))) :
    (helmholtzMatrix Δ ω (m + δm))⁻¹ - (helmholtzMatrix Δ ω m)⁻¹ =
      -((helmholtzMatrix Δ ω m)⁻¹ *
        ((ω ^ 2) • Matrix.diagonal (fun j => (δm j : ℂ))) *
        (helmholtzMatrix Δ ω (m + δm))⁻¹) := by
  have h1 := Matrix.inv_sub_inv_eq_inv_mul_sub_mul_inv' hA hA'
  have hsub : helmholtzMatrix Δ ω m - helmholtzMatrix Δ ω (m + δm) =
      -(helmholtzMatrix Δ ω (m + δm) - helmholtzMatrix Δ ω m) := by
    rw [neg_sub]
  rw [hsub, helmholtzMatrix_sub] at h1
  rw [h1, Matrix.mul_neg, Matrix.neg_mul]

/-- Exact secant perturbation identity for the multisource forward operator (`EGN_final_2024.tex`,
Section 3.4, line 325):
`F(m + δm) - F(m) = - (S(m) * diagonal δm * (U(m + δm))ᴴ)`. -/
theorem forwardMatrix_sub_eq [Fintype n] {r s : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (B : Matrix n s ℂ) (m δm : n → ℝ)
    (hA : IsUnit (helmholtzMatrix Δ ω m))
    (hA' : IsUnit (helmholtzMatrix Δ ω (m + δm))) :
    forwardMatrix P Δ ω B (m + δm) - forwardMatrix P Δ ω B m =
      -(receiverGreenMatrix P Δ ω m *
        Matrix.diagonal (fun j => (δm j : ℂ)) *
        (sourceWavefieldMatrix Δ ω B (m + δm))ᴴ) := by
  have hUH : (sourceWavefieldMatrix Δ ω B (m + δm))ᴴ =
      (ω ^ 2) • ((helmholtzMatrix Δ ω (m + δm))⁻¹ * B) := by
    ext i j
    rw [Matrix.conjTranspose_apply, sourceWavefieldMatrix_apply, wavefield_def]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul, star_mul', star_star, Finset.mul_sum]
  rw [forwardMatrix_def, forwardMatrix_def, receiverGreenMatrix_def, hUH]
  have hsub : P * (helmholtzMatrix Δ ω (m + δm))⁻¹ * B - P * (helmholtzMatrix Δ ω m)⁻¹ * B =
      P * ((helmholtzMatrix Δ ω (m + δm))⁻¹ - (helmholtzMatrix Δ ω m)⁻¹) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, helmholtzMatrix_inv_sub_inv Δ ω m δm hA hA']
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Continuous linear map `δm ↦ ω² diag(δm)` from real model perturbations to complex matrices. -/
noncomputable def helmholtzMatrixCLM [Fintype n] (ω : ℂ) : (n → ℝ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δm => (ω ^ 2) • Matrix.diagonal (fun j => (δm j : ℂ))
      map_add' := fun x y => by
        ext i j
        by_cases hij : i = j <;> simp [hij, mul_add]
      map_smul' := fun c x => by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Matrix.smul_apply,
            Matrix.diagonal_apply, ↓reduceIte, RingHom.id_apply, Complex.real_smul]
          ring
        · simp [hij] }

@[simp]
theorem helmholtzMatrixCLM_apply [Fintype n] (ω : ℂ) (δm : n → ℝ) :
    helmholtzMatrixCLM ω δm = (ω ^ 2) • Matrix.diagonal (fun j => (δm j : ℂ)) := by
  simp [helmholtzMatrixCLM]

/-- Fréchet derivative of `m ↦ A(m)` at any `m : n → ℝ`. -/
theorem hasFDerivAt_helmholtzMatrix [Fintype n] (Δ : Matrix n n ℂ) (ω : ℂ) (m : n → ℝ) :
    HasFDerivAt (helmholtzMatrix Δ ω) (helmholtzMatrixCLM ω) m := by
  have h0 : helmholtzMatrix Δ ω = fun x => Δ + helmholtzMatrixCLM ω x := by
    ext x i j
    simp [helmholtzMatrix_apply, Matrix.diagonal_apply]
  rw [h0]
  exact (helmholtzMatrixCLM ω).hasFDerivAt.const_add Δ

/-- Fréchet derivative of `m ↦ A(m)⁻¹` when `A(m)` is invertible (`EGN_final_2024.tex`, eq. `J`). -/
theorem hasFDerivAt_helmholtzMatrix_inv [Fintype n] (Δ : Matrix n n ℂ) (ω : ℂ) (m : n → ℝ)
    (hA : IsUnit (helmholtzMatrix Δ ω m)) :
    HasFDerivAt (fun x => (helmholtzMatrix Δ ω x)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ)
        (helmholtzMatrix Δ ω m)⁻¹ (helmholtzMatrix Δ ω m)⁻¹).comp
        (helmholtzMatrixCLM ω)) m := by
  have hinv := (Matrix.hasFDerivAt_inv_of_isUnit (𝕜 := ℂ) hA).restrictScalars ℝ
  have hcomp := hinv.comp m (hasFDerivAt_helmholtzMatrix Δ ω m)
  refine hcomp.congr_fderiv ?_
  ext δm i j
  rfl

/-- Single-source Jacobian matrix `J_i(m)` with `(r, j)`-entry `- ω² S_{r, j} u_{i, j}`
(`EGN_final_2024.tex`, eq. `J`). -/
noncomputable def jacobianMatrix [Fintype n] {r : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (b : n → ℂ) (m : n → ℝ) : Matrix r n ℂ :=
  Matrix.of fun i j => -(ω ^ 2) * receiverGreenMatrix P Δ ω m i j * wavefield Δ ω b m j

theorem jacobianMatrix_def [Fintype n] {r : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (b : n → ℂ) (m : n → ℝ) :
    jacobianMatrix P Δ ω b m =
      Matrix.of fun i j => -(ω ^ 2) * receiverGreenMatrix P Δ ω m i j * wavefield Δ ω b m j := by
  unfold jacobianMatrix; rfl

@[simp]
theorem jacobianMatrix_apply [Fintype n] {r : Type*} (P : Matrix r n ℂ) (Δ : Matrix n n ℂ)
    (ω : ℂ) (b : n → ℂ) (m : n → ℝ) (i : r) (j : n) :
    jacobianMatrix P Δ ω b m i j =
      -(ω ^ 2) * receiverGreenMatrix P Δ ω m i j * wavefield Δ ω b m j := by
  simp [jacobianMatrix]

/-- Action of the Jacobian `J_i(m)` on a real model perturbation `δm`:
`(J_i(m) δm)_k = - (P A(m)⁻¹ (ω² diag(δm)) u_i)_k`. -/
theorem jacobianMatrix_mulVec_ofReal [Fintype n] {r : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (m δm : n → ℝ) :
    jacobianMatrix P Δ ω b m *ᵥ (fun j => (δm j : ℂ)) =
      -((P * ((helmholtzMatrix Δ ω m)⁻¹ * ((ω ^ 2) • Matrix.diagonal (fun j => (δm j : ℂ))) *
        (helmholtzMatrix Δ ω m)⁻¹)) *ᵥ b) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, receiverGreenMatrix_def,
    wavefield_def, Pi.neg_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset n))]
  refine Finset.sum_congr (s₁ := (Finset.univ : Finset n)) rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset n))]
  refine Finset.sum_congr (s₁ := (Finset.univ : Finset n)) rfl fun l _ => ?_
  exact Finset.sum_congr (s₁ := (Finset.univ : Finset n)) rfl fun p _ => by ring

/-- Continuous linear map representing the Fréchet derivative of `F_i(m)` at `m`. -/
noncomputable def forwardOpFDerivCLM [Fintype n] {r : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (m : n → ℝ) : (n → ℝ) →L[ℝ] (r → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δm => jacobianMatrix P Δ ω b m *ᵥ (fun j => (δm j : ℂ))
      map_add' := fun x y => by
        have hxy : (fun j => ((x + y) j : ℂ)) =
            (fun j => (x j : ℂ)) + (fun j => (y j : ℂ)) := by
          ext j; simp
        rw [hxy, Matrix.mulVec_add]
      map_smul' := fun (c : ℝ) (x : n → ℝ) => by
        have hcx : (fun j => ((c • x) j : ℂ)) = (c : ℂ) • (fun j => (x j : ℂ)) := by
          ext j; simp
        rw [hcx, Matrix.mulVec_smul]
        ext k; simp [Complex.real_smul] }

@[simp]
theorem forwardOpFDerivCLM_apply [Fintype n] {r : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (m δm : n → ℝ) :
    forwardOpFDerivCLM P Δ ω b m δm = jacobianMatrix P Δ ω b m *ᵥ (fun j => (δm j : ℂ)) := by
  simp [forwardOpFDerivCLM]

/-- **Equation (9)** (`EGN_final_2024.tex`, eq. `J`, line 183): Fréchet derivative of the forward
operator `F_i(m) = P A(m)⁻¹ b_i` at `m` is given by multiplication by the Jacobian `J_i(m)`. -/
theorem hasFDerivAt_forwardOp [Fintype n] {r : Type*} (P : Matrix r n ℂ)
    (Δ : Matrix n n ℂ) (ω : ℂ) (b : n → ℂ) (m : n → ℝ)
    (hA : IsUnit (helmholtzMatrix Δ ω m)) :
    HasFDerivAt (forwardOp P Δ ω b) (forwardOpFDerivCLM P Δ ω b m) m := by
  let L : Matrix n n ℂ →L[ℝ] (r → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => (P * X) *ᵥ b
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mulVec]
        map_smul' := fun (c : ℝ) (X : Matrix n n ℂ) => by
          rw [Matrix.mul_smul, Matrix.smul_mulVec]
          rfl }
  have hcomp := L.hasFDerivAt.comp m (hasFDerivAt_helmholtzMatrix_inv Δ ω m hA)
  refine hcomp.congr_fderiv ?_
  ext δm k
  have hmul := congrFun (jacobianMatrix_mulVec_ofReal P Δ ω b m δm) k
  change L ((-(ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ)
    (helmholtzMatrix Δ ω m)⁻¹ (helmholtzMatrix Δ ω m)⁻¹)) (helmholtzMatrixCLM ω δm)) k =
    (forwardOpFDerivCLM P Δ ω b m δm) k
  change (jacobianMatrix P Δ ω b m *ᵥ fun j => (δm j : ℂ)) k =
    (-((P * (((helmholtzMatrix Δ ω m)⁻¹ * ((ω ^ 2) • Matrix.diagonal (fun j => (δm j : ℂ)))) *
      (helmholtzMatrix Δ ω m)⁻¹)) *ᵥ b)) k at hmul
  dsimp [L, forwardOpFDerivCLM]
  rw [hmul, helmholtzMatrixCLM_apply]
  have hneg :
      (-((ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (helmholtzMatrix Δ ω m)⁻¹
        (helmholtzMatrix Δ ω m)⁻¹))) ((ω ^ 2) • Matrix.diagonal fun j => (δm j : ℂ)) =
      -(((helmholtzMatrix Δ ω m)⁻¹ * ((ω ^ 2) • Matrix.diagonal fun j => (δm j : ℂ))) *
        (helmholtzMatrix Δ ω m)⁻¹) := rfl
  rw [hneg, Matrix.mul_neg, Matrix.neg_mulVec, Pi.neg_apply]

/-- **Equation (8)** (`EGN_final_2024.tex`, eq. `gradvec`, line 179): directional derivative of the
misfit objective `E(m) = (1/2) ∑_i ‖F_i(m) - d_i‖₂²` along `δm` equals
`Re ∑_i ⟨δm, J_i(m)ᴴ δd_i⟩`. -/
theorem hasFDerivAt_misfitObjective [Fintype n] {r s : Type*} [Fintype r] [Fintype s]
    (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ)
    (hA : IsUnit (helmholtzMatrix Δ ω m)) :
    HasFDerivAt (misfitObjective P Δ ω B D)
      (∑ i : s,
        LinearMap.toContinuousLinearMap
          { toFun := fun δm : n → ℝ =>
              RCLike.re (vecInner (fun j => (δm j : ℂ))
                ((jacobianMatrix P Δ ω (fun k => B k i) m)ᴴ *ᵥ
                  dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m))
            map_add' := fun x y => by
              have hxy : (fun j => ((x + y) j : ℂ)) =
                  (fun j => (x j : ℂ)) + (fun j => (y j : ℂ)) := by ext j; simp
              rw [hxy, vecInner_add_left, map_add]
            map_smul' := fun (c : ℝ) (x : n → ℝ) => by
              have hcx : (fun j => ((c • x) j : ℂ)) = (c : ℂ) • (fun j => (x j : ℂ)) := by
                ext j; simp
              rw [hcx, vecInner_smul_left]
              simp only [RCLike.star_def, Complex.conj_ofReal, RCLike.re_to_complex,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                RingHom.id_apply, smul_eq_mul] }) m := by
  have heq : misfitObjective P Δ ω B D = fun x =>
      ∑ i : s, (1 / 2 : ℝ) *
        ∑ k : r, ‖dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k‖ ^ 2 := by
    ext x
    rw [misfitObjective_eq_sum_vecNormSq, Finset.mul_sum]
    refine Finset.sum_congr (s₁ := (Finset.univ : Finset s)) rfl fun i _ => ?_
    rw [vecNormSq_def]
  rw [heq]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hres : HasFDerivAt (dataResidual P Δ ω (fun l => B l i) (fun l => D l i))
      (forwardOpFDerivCLM P Δ ω (fun l => B l i) m) m :=
    (hasFDerivAt_forwardOp P Δ ω (fun l => B l i) m hA).sub_const _
  have hterm : ∀ k : r, HasFDerivAt
      (fun x => ‖dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k‖ ^ 2)
      ((2 : ℝ) •
        ((dataResidual P Δ ω (fun l => B l i) (fun l => D l i) m k).re •
          (Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (ι := r) (φ := fun _ => ℂ) k).comp
            (forwardOpFDerivCLM P Δ ω (fun l => B l i) m))) +
         (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) m k).im •
          (Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (ι := r) (φ := fun _ => ℂ) k).comp
            (forwardOpFDerivCLM P Δ ω (fun l => B l i) m))))) m := by
    intro k
    have hk : HasFDerivAt (fun x => dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := r) (φ := fun _ => ℂ) k).comp
          (forwardOpFDerivCLM P Δ ω (fun l => B l i) m)) m :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := r) (φ := fun _ => ℂ) k).hasFDerivAt.comp m hres
    have hre : HasFDerivAt (fun x => (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (ι := r) (φ := fun _ => ℂ) k).comp
          (forwardOpFDerivCLM P Δ ω (fun l => B l i) m))) m :=
      Complex.reCLM.hasFDerivAt.comp m hk
    have him : HasFDerivAt (fun x => (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k).im)
        (Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (ι := r) (φ := fun _ => ℂ) k).comp
          (forwardOpFDerivCLM P Δ ω (fun l => B l i) m))) m :=
      Complex.imCLM.hasFDerivAt.comp m hk
    have hsq : (fun x => ‖dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k‖ ^ 2) =
        fun x => (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k).re ^ 2 +
          (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) x k).im ^ 2 := by
      ext x
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hsq]
    have hsum2 := (hre.pow 2).add (him.pow 2)
    refine hsum2.congr_fderiv ?_
    ext δm
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset r))
    (fun k _ => hterm k)).const_mul (1 / 2 : ℝ)
  refine hsum.congr_fderiv ?_
  ext δm
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    add_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.proj_apply, vecInner_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Finset.mul_sum]
  have hhalf : ∀ k : r,
      (1 / 2 : ℝ) * (2 *
        ((dataResidual P Δ ω (fun l => B l i) (fun l => D l i) m k).re *
          (forwardOpFDerivCLM P Δ ω (fun l => B l i) m δm k).re +
         (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) m k).im *
          (forwardOpFDerivCLM P Δ ω (fun l => B l i) m δm k).im)) =
      RCLike.re (star (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) m k) *
        forwardOpFDerivCLM P Δ ω (fun l => B l i) m δm k) := by
    intro k
    simp only [RCLike.star_def, RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  simp_rw [hhalf]
  rw [← map_sum]
  have hfop : ∀ k : r, forwardOpFDerivCLM P Δ ω (fun l => B l i) m δm k =
      ∑ j : n, jacobianMatrix P Δ ω (fun l => B l i) m k j * (δm j : ℂ) := fun k => rfl
  simp_rw [hfop, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset r)) (t := (Finset.univ : Finset n))]
  change (∑ y : n, ∑ x : r,
    star (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) m x) *
      (jacobianMatrix P Δ ω (fun l => B l i) m x y * (δm y : ℂ))).re = _
  rw [← Complex.conj_re (∑ y : n, ∑ x : r,
    star (dataResidual P Δ ω (fun l => B l i) (fun l => D l i) m x) *
      (jacobianMatrix P Δ ω (fun l => B l i) m x y * (δm y : ℂ)))]
  congr 1
  simp only [RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end ResolventAndDerivatives

section GaussNewtonMatrices

variable {n r s : Type*} [Fintype n] [Fintype r] [Fintype s] [DecidableEq n]

/-- Complex Gauss-Newton gradient vector `∑_{i=1}^{N_s} J_i(m)ᴴ δd_i` (`EGN_final_2024.tex`,
eq. `gradvec`). -/
noncomputable def gnGradientVec (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) : n → ℂ :=
  ∑ i : s, (jacobianMatrix P Δ ω (fun k => B k i) m)ᴴ *ᵥ
    dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m

theorem gnGradientVec_def (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (D : Matrix r s ℂ) (m : n → ℝ) :
    gnGradientVec P Δ ω B D m =
      ∑ i : s, (jacobianMatrix P Δ ω (fun k => B k i) m)ᴴ *ᵥ
        dataResidual P Δ ω (fun k => B k i) (fun k => D k i) m := by
  unfold gnGradientVec; rfl

/-- Complex Gauss-Newton Hessian matrix `∑_{i=1}^{N_s} J_i(m)ᴴ J_i(m)` (`EGN_final_2024.tex`,
eq. `Gauss_Newton`). -/
noncomputable def gnHessianMatrix (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (m : n → ℝ) : Matrix n n ℂ :=
  ∑ i : s, (jacobianMatrix P Δ ω (fun k => B k i) m)ᴴ *
    jacobianMatrix P Δ ω (fun k => B k i) m

theorem gnHessianMatrix_def (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ) (B : Matrix n s ℂ)
    (m : n → ℝ) :
    gnHessianMatrix P Δ ω B m =
      ∑ i : s, (jacobianMatrix P Δ ω (fun k => B k i) m)ᴴ *
        jacobianMatrix P Δ ω (fun k => B k i) m := by
  unfold gnHessianMatrix; rfl

/-- **Equation (14)** (`EGN_final_2024.tex`, eq. `grad_Hadamard`):
`∑_{i=1}^{N_s} J_iᴴ δd_i = - ((Sᴴ Δd) ⊙ Uᵀ) 1`. -/
theorem gnGradientVec_eq_hadamard (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) :
    gnGradientVec P Δ ω B D m =
      -(((receiverGreenMatrix P Δ ω m)ᴴ * dataResidualMatrix P Δ ω B D m) ⊙
        (sourceWavefieldMatrix Δ ω B m)ᵀ) *ᵥ (1 : s → ℂ) := by
  ext j
  simp only [gnGradientVec_def, Finset.sum_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, jacobianMatrix_apply, dataResidualMatrix_col,
    Matrix.neg_apply, Matrix.hadamard_apply, Matrix.transpose_apply,
    Matrix.mul_apply, sourceWavefieldMatrix_apply, Pi.one_apply, mul_one,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  simp only [star_mul', star_neg]
  exact Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun k _ => by ring

/-- **Equation (16)** (`EGN_final_2024.tex`, eq. `FWI_grad`):
the `j`-th component of the Gauss-Newton gradient equals the negative `j`-th diagonal entry of
`Sᴴ Δd U`: `[∑_{i=1}^{N_s} J_iᴴ δd_i]_j = - [Sᴴ Δd U]_{jj}`. -/
theorem gnGradientVec_apply_eq_diag (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) (j : n) :
    gnGradientVec P Δ ω B D m j =
      -((receiverGreenMatrix P Δ ω m)ᴴ * dataResidualMatrix P Δ ω B D m *
        sourceWavefieldMatrix Δ ω B m) j j := by
  classical
  rw [gnGradientVec_eq_hadamard]
  have h1 := diag_mul_diagonal_mul_transpose
    ((receiverGreenMatrix P Δ ω m)ᴴ * dataResidualMatrix P Δ ω B D m)
    (sourceWavefieldMatrix Δ ω B m)ᵀ (1 : s → ℂ) j
  have hdiag1 : Matrix.diagonal (1 : s → ℂ) = 1 := Matrix.diagonal_one
  rw [hdiag1, Matrix.mul_one, Matrix.transpose_transpose] at h1
  rw [Matrix.neg_mulVec, Pi.neg_apply, h1]

/-- **Equation (17)** (`EGN_final_2024.tex`, eq. `GN_Hessian`, general complex Hermitian form):
over `ℂ`, `∑_{i=1}^{N_s} J_iᴴ J_i = (Sᴴ S) ⊙ (Uᴴ U)ᵀ`. -/
theorem gnHessianMatrix_eq_hadamard_transpose (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (m : n → ℝ) :
    gnHessianMatrix P Δ ω B m =
      ((receiverGreenMatrix P Δ ω m)ᴴ * receiverGreenMatrix P Δ ω m) ⊙
        ((sourceWavefieldMatrix Δ ω B m)ᴴ * sourceWavefieldMatrix Δ ω B m)ᵀ := by
  ext j k
  simp only [gnHessianMatrix_def, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.hadamard_apply, Matrix.transpose_apply, sourceWavefieldMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  simp only [jacobianMatrix_apply, star_mul', star_neg, star_star]
  exact Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun l _ => by ring

/-- **Equation (17)** (`EGN_final_2024.tex`, eq. `GN_Hessian`, real / symmetric `Uᴴ U` case):
when `(Uᴴ U)ᵀ = Uᴴ U` (in particular for real wavefields),
`∑_{i=1}^{N_s} J_iᴴ J_i = (Sᴴ S) ⊙ (Uᴴ U)`. -/
theorem gnHessianMatrix_eq_hadamard_of_isSymm (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (m : n → ℝ)
    (hsym : ((sourceWavefieldMatrix Δ ω B m)ᴴ * sourceWavefieldMatrix Δ ω B m).IsSymm) :
    gnHessianMatrix P Δ ω B m =
      ((receiverGreenMatrix P Δ ω m)ᴴ * receiverGreenMatrix P Δ ω m) ⊙
        ((sourceWavefieldMatrix Δ ω B m)ᴴ * sourceWavefieldMatrix Δ ω B m) := by
  rw [gnHessianMatrix_eq_hadamard_transpose, hsym.eq]

/-- **Equation (18)** (`EGN_final_2024.tex`, eq. `Extended_GN_diag`):
for any search direction `δm : n → ℂ` (over `ℝ` or `ℂ`), `δm` solves the standard Gauss-Newton
system `(∑_i J_iᴴ J_i) δm = - ∑_i J_iᴴ δd_i` if and only if `diag(δm)` solves the diagonal
matrix equation `[Sᴴ S diag(δm) Uᴴ U]_{jj} = [Sᴴ Δd U]_{jj}` for every `j`. -/
theorem gaussNewton_system_iff_diag_eq (P : Matrix r n ℂ) (Δ : Matrix n n ℂ) (ω : ℂ)
    (B : Matrix n s ℂ) (D : Matrix r s ℂ) (m : n → ℝ) (δm : n → ℂ) :
    gnHessianMatrix P Δ ω B m *ᵥ δm = -gnGradientVec P Δ ω B D m ↔
      ∀ j : n,
        ((receiverGreenMatrix P Δ ω m)ᴴ * receiverGreenMatrix P Δ ω m *
          Matrix.diagonal δm *
          ((sourceWavefieldMatrix Δ ω B m)ᴴ * sourceWavefieldMatrix Δ ω B m)) j j =
        ((receiverGreenMatrix P Δ ω m)ᴴ * dataResidualMatrix P Δ ω B D m *
          sourceWavefieldMatrix Δ ω B m) j j := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [gnHessianMatrix_eq_hadamard_transpose, Pi.neg_apply, gnGradientVec_apply_eq_diag, neg_neg]
  have h1 := diag_mul_diagonal_mul_transpose
    ((receiverGreenMatrix P Δ ω m)ᴴ * receiverGreenMatrix P Δ ω m)
    ((sourceWavefieldMatrix Δ ω B m)ᴴ * sourceWavefieldMatrix Δ ω B m)ᵀ δm j
  rw [Matrix.transpose_transpose] at h1
  rw [← h1]

end GaussNewtonMatrices

section PseudoHessian

variable {n s : Type*} [Fintype s]

/-- Pseudo-Hessian diagonal preconditioner `∑_{i=1}^{N_s} ‖U_{ij}‖²` (Shin et al. 2001;
`EGN_final_2024.tex`, Section 5, lines 515–516). -/
noncomputable def pseudoHessianDiag (U : Matrix s n ℂ) (j : n) : ℝ :=
  ∑ i : s, ‖U i j‖ ^ 2

theorem pseudoHessianDiag_def (U : Matrix s n ℂ) (j : n) :
    pseudoHessianDiag U j = ∑ i : s, ‖U i j‖ ^ 2 := by
  unfold pseudoHessianDiag; rfl

/-- The pseudo-Hessian diagonal equals the diagonal of `Uᴴ U`, capturing only the source-side
Hessian diagonal while omitting the receiver-side factor `Sᴴ S` (`EGN_final_2024.tex`, line 515). -/
theorem pseudoHessianDiag_eq_diag_conjTranspose_mul (U : Matrix s n ℂ) (j : n) :
    ((pseudoHessianDiag U j : ℝ) : ℂ) = (Uᴴ * U) j j := by
  simp only [pseudoHessianDiag_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
  rfl

end PseudoHessian

end Papers.arxiv_2302_04124
