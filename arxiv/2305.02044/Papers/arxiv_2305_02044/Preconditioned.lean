module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Papež, Petr Tichý, "Estimating the
   error in CG-like algorithms for least-squares and least-norm problems", arXiv:2305.02044,
   https://arxiv.org/abs/2305.02044. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2305_02044.CGLS
public import Papers.arxiv_2305_02044.Craig
public import Papers.arxiv_2305_02044.LSQR
public import Papers.arxiv_2305_02044.LSQRError

/-!
# Error Estimation in Preconditioned CG-Like Algorithms

Formalization of Section 4 (`\label{sec:precond}`, lines 832–1104) of Papež and Tichý
(`arXiv:2305.02044`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Split-preconditioned least-squares equivalence and PCGLS (`Section 4.1`,
   `\label{eq:prec_LS}`, `\label{eq:prec_normeq}`, `\label{eq:prec_LS_errors}`,
   `\label{alg:form_pcgls}`, `\label{alg:pcgls}`)**:
   Least-squares equivalence `A.IsLeastSquaresSol b x ↔ (A * Lᵀ⁻¹).IsLeastSquaresSol b (Lᵀ x)`,
   energy-norm and residual invariance under `x_k = Lᵀ⁻¹ x̂_k`, Algorithm Preconditioned CGLS
   (`PCGLSState`, `pcglsInit`, `pcglsStep`, `pcglsIter`, `pcglsEstimate`), exact step-by-step
   equivalence with `cglsIter (A * Lᵀ⁻¹) b (Lᵀ x₀)`, and Hestenes–Stiefel error bounds.
2. **Preconditioned LSQR (`Section 4.1`, `\label{alg:form_pLSQR}`)**:
   State tuple `PLSQRState`, iteration `plsqrInit`--`plsqrIter`, estimator `plsqrEstimate`,
   exact step-by-step equivalence with `lsqrIter (A * Lᵀ⁻¹) b` (`x_k = Lᵀ⁻¹ x̂_k`), and
   Hestenes–Stiefel energy-norm error bounds under exact local orthogonality.
3. **Preconditioned CGNE (`Section 4.2`, `\label{alg:pCGNE}`) and corrected Krylov subspace**:
   State tuple `PCGNEState`, iteration `pcgneInit`--`pcgneIter`, estimator `pcgneEstimate`,
   equivalence with `cgneIter (L⁻¹ * A) (L⁻¹ b) x₀`, unpreconditioned-residual update
   `r_{k+1} = r_k - γ̂_k A p̂_k`, Hestenes–Stiefel error bounds, corrected Krylov subspace
   containment in `𝒦_k(Aᵀ Lᵀ⁻¹ L⁻¹ A, Aᵀ Lᵀ⁻¹ L⁻¹ r₀)`, and a `2 × 2` counterexample
   disproving the misprinted generator `L⁻¹ Aᵀ A Lᵀ⁻¹` in `main.tex` line 1018.
4. **Preconditioned CRAIG (`Section 4.2`, `\label{alg:pCraig}`)**:
   State tuple `PCraigState`, iteration `pcraigInit`--`pcraigIter`, estimator `pcraigEstimate`,
   equivalence with `craigIter (L⁻¹ * A) (L⁻¹ b)`, and Hestenes–Stiefel error bounds.

## Source correspondence

* `main.tex`:
  - Section 4.1 (`\label{eq:prec_LS}`, `\label{eq:prec_normeq}`, `\label{eq:prec_LS_errors}`,
    `\label{alg:form_pcgls}`, `\label{alg:pcgls}`, `lines 847–953`):
    `isLeastSquaresSol_iff_mul_transpose_inv`, `norm_mul_transpose_inv_toEuclideanLin_sub_sq`,
    `sub_toEuclideanLin_transpose_inv_eq`, `PCGLSState`, `pcglsInit`, `pcglsStep`, `pcglsIter`,
    `pcglsEstimate`, `pcglsIter_eq_cglsIter_hat`, `pcglsIter_hestenes_stiefel_telescoping`,
    `pcglsEstimate_le_norm_toEuclideanLin_sub_sq`.
  - Section 4.1 (`\label{alg:form_pLSQR}`, `lines 954–998`):
    `PLSQRState`, `plsqrInit`, `plsqrStep`, `plsqrIter`, `plsqrEstimate`, `plsqrLocalOrthog`,
    `plsqrIter_eq_lsqrIter_hat`, `plsqrLocalOrthog_eq_lsqrIterLocalOrthog`,
    `plsqrIter_hestenes_stiefel_telescoping`, `plsqrEstimate_le_norm_toEuclideanLin_sub_sq`.
  - Section 4.2 (`\label{alg:pCGNE}`, `lines 1006–1057`):
    `PCGNEState`, `pcgneInit`, `pcgneStep`, `pcgneIter`, `pcgneEstimate`,
    `pcgneIter_eq_cgneIter_hat`, `pcgneIter_rHat_eq_inv_mul_residual`,
    `pcgneIter_unpreconditioned_residual_succ`, `pcgneIter_hestenes_stiefel_telescoping`,
    `pcgneEstimate_le_norm_sub_sq`, `pcgneIter_sub_mem_krylovSubspace`,
    `exists_line1018_krylov_generator_ne`.
  - Section 4.2 (`\label{alg:pCraig}`, `lines 1059–1102`):
    `PCraigState`, `pcraigInit`, `pcraigStep`, `pcraigIter`, `pcraigEstimate`,
    `pcraigIter_eq_craigIter_hat`, `pcraigIter_hestenes_stiefel_telescoping`,
    `pcraigEstimate_le_norm_sub_sq`, `pcraigIter_exact_hestenes_stiefel_telescoping`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2305_02044

section MatrixHelpers

private theorem toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem transpose_mul_transpose_inv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) : (A * Lᵀ⁻¹)ᵀ = L⁻¹ * Aᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]

private theorem transpose_inv_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) : (L⁻¹ * A)ᵀ = Aᵀ * Lᵀ⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]

private theorem isUnit_det_of_isUnit {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    IsUnit L.det :=
  (Matrix.isUnit_iff_isUnit_det L).mp hL

private theorem transpose_mul_transpose_inv_toEuclideanLin {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (z : EuclideanSpace ℝ (Fin n)) :
    Lᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin z) = z := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv Lᵀ (by simpa using isUnit_det_of_isUnit hL)]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private theorem transpose_inv_mul_transpose_toEuclideanLin {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (z : EuclideanSpace ℝ (Fin n)) :
    Lᵀ⁻¹.toEuclideanLin (Lᵀ.toEuclideanLin z) = z := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul Lᵀ (by simpa using isUnit_det_of_isUnit hL)]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

end MatrixHelpers

/-! ### Section 4.1: Split-Preconditioned Least-Squares Equivalence and PCGLS -/

section PreconditionedCGLS

/-- **Split-preconditioned least-squares equivalence (`\label{eq:prec_LS}`,
`\label{eq:prec_normeq}`, lines 850–862).** For nonsingular `L : Matrix (Fin n) (Fin n) ℝ`,
`x` solves `min_z ‖b - A z‖` iff `x̂ = Lᵀ x` solves `min_ẑ ‖b - (A * Lᵀ⁻¹) ẑ‖`. -/
theorem isLeastSquaresSol_iff_mul_transpose_inv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    A.IsLeastSquaresSol b x ↔ (A * Lᵀ⁻¹).IsLeastSquaresSol b (Lᵀ.toEuclideanLin x) := by
  rw [Matrix.isLeastSquaresSol_iff, Matrix.isLeastSquaresSol_iff]
  have hx : (A * Lᵀ⁻¹).toEuclideanLin (Lᵀ.toEuclideanLin x) = A.toEuclideanLin x := by
    rw [toEuclideanLin_mul_apply, transpose_inv_mul_transpose_toEuclideanLin hL]
  refine ⟨fun h zHat ↦ ?_, fun h y ↦ ?_⟩
  · rw [hx, toEuclideanLin_mul_apply]; exact h (Lᵀ⁻¹.toEuclideanLin zHat)
  · rw [← hx]
    have hy : A.toEuclideanLin y = (A * Lᵀ⁻¹).toEuclideanLin (Lᵀ.toEuclideanLin y) := by
      rw [toEuclideanLin_mul_apply, transpose_inv_mul_transpose_toEuclideanLin hL]
    rw [hy]; exact h (Lᵀ.toEuclideanLin y)

/-- **Energy-norm invariance (`\label{eq:prec_LS_errors}`, line 866).** Setting `x̂ = Lᵀ x` and
`x_k = Lᵀ⁻¹ x̂_k`, we have `‖(A * Lᵀ⁻¹) (Lᵀ x - x̂_k)‖ ^ 2 = ‖A (x - Lᵀ⁻¹ x̂_k)‖ ^ 2`. -/
theorem norm_mul_transpose_inv_toEuclideanLin_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (x xHat : EuclideanSpace ℝ (Fin n)) :
    ‖(A * Lᵀ⁻¹).toEuclideanLin (Lᵀ.toEuclideanLin x - xHat)‖ ^ 2 =
      ‖A.toEuclideanLin (x - Lᵀ⁻¹.toEuclideanLin xHat)‖ ^ 2 := by
  congr 2
  rw [toEuclideanLin_mul_apply, map_sub, transpose_inv_mul_transpose_toEuclideanLin hL]

/-- **Residual invariance (`Section 4.1`, line 875).** For `x_k = Lᵀ⁻¹ x̂_k`, the original
residual `b - A x_k` equals the preconditioned residual `b - (A * Lᵀ⁻¹) x̂_k`. -/
theorem sub_toEuclideanLin_transpose_inv_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    b - A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin xHat) = b - (A * Lᵀ⁻¹).toEuclideanLin xHat := by
  rw [toEuclideanLin_mul_apply]

/-- Iteration state `(x_k, r_k, ŝ_k, p̂_k)` of Preconditioned CGLS (`\label{alg:pcgls}`). -/
@[ext]
structure PCGLSState (m n : ℕ) where
  /-- Current primal approximate solution `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_k = b - A x_k ∈ ℝ^m`. -/
  r : EuclideanSpace ℝ (Fin m)
  /-- Current preconditioned normal residual `ŝ_k = L⁻¹ Aᵀ r_k ∈ ℝ^n`. -/
  sHat : EuclideanSpace ℝ (Fin n)
  /-- Current preconditioned conjugate search direction `p̂_k ∈ ℝ^n`. -/
  pHat : EuclideanSpace ℝ (Fin n)

/-- PCGLS step size `γ̂_k = ‖ŝ_k‖ ^ 2 / ‖A (Lᵀ⁻¹ p̂_k)‖ ^ 2` (lines 5–7 of `\label{alg:pcgls}`). -/
def pcglsStepGamma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (st : PCGLSState m n) : ℝ :=
  ‖st.sHat‖ ^ 2 / ‖A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin st.pHat)‖ ^ 2

theorem pcglsStepGamma_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (st : PCGLSState m n) :
    pcglsStepGamma A L st =
      ‖st.sHat‖ ^ 2 / ‖A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin st.pHat)‖ ^ 2 := by
  rw [pcglsStepGamma]

@[simp, grind =] theorem pcglsStepGamma_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (st : PCGLSState m n) :
    pcglsStepGamma A L st =
      ‖st.sHat‖ ^ 2 / ‖A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin st.pHat)‖ ^ 2 :=
  pcglsStepGamma_def A L st

/-- PCGLS direction-update scalar `δ̂_{k+1} = ‖ŝ_{k+1}‖ ^ 2 / ‖ŝ_k‖ ^ 2`. -/
def pcglsStepDelta {n : ℕ} (sHat sHatNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖sHatNext‖ ^ 2 / ‖sHat‖ ^ 2

theorem pcglsStepDelta_def {n : ℕ} (sHat sHatNext : EuclideanSpace ℝ (Fin n)) :
    pcglsStepDelta sHat sHatNext = ‖sHatNext‖ ^ 2 / ‖sHat‖ ^ 2 := by rw [pcglsStepDelta]

@[simp, grind =] theorem pcglsStepDelta_apply {n : ℕ} (sHat sHatNext : EuclideanSpace ℝ (Fin n)) :
    pcglsStepDelta sHat sHatNext = ‖sHatNext‖ ^ 2 / ‖sHat‖ ^ 2 :=
  pcglsStepDelta_def sHat sHatNext

/-- Initialization of Preconditioned CGLS (`lines 2–3` of `\label{alg:pcgls}`). -/
def pcglsInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) : PCGLSState m n :=
  let r₀ := b - A.toEuclideanLin x₀
  let sHat₀ := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin r₀)
  ⟨x₀, r₀, sHat₀, sHat₀⟩

theorem pcglsInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) :
    pcglsInit A b x₀ L =
      let r₀ := b - A.toEuclideanLin x₀
      let sHat₀ := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin r₀)
      ⟨x₀, r₀, sHat₀, sHat₀⟩ := by rw [pcglsInit]

@[simp, grind =] theorem pcglsInit_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ) :
    pcglsInit A b x₀ L =
      let r₀ := b - A.toEuclideanLin x₀
      let sHat₀ := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin r₀)
      ⟨x₀, r₀, sHat₀, sHat₀⟩ := pcglsInit_def A b x₀ L

/-- Single iteration of Preconditioned CGLS (`lines 5–12` of `\label{alg:pcgls}`). -/
def pcglsStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (st : PCGLSState m n) : PCGLSState m n := by
  classical
  exact if st.sHat = 0 then st else
    let tHat := Lᵀ⁻¹.toEuclideanLin st.pHat; let qHat := A.toEuclideanLin tHat
    let γHat := pcglsStepGamma A L st; let r' := st.r - γHat • qHat
    let sHat' := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin r')
    ⟨st.x + γHat • tHat, r', sHat', sHat' + pcglsStepDelta st.sHat sHat' • st.pHat⟩

theorem pcglsStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (st : PCGLSState m n) :
    (st.sHat = 0 → pcglsStep A L st = st) ∧ (st.sHat ≠ 0 → pcglsStep A L st =
      let tHat := Lᵀ⁻¹.toEuclideanLin st.pHat; let qHat := A.toEuclideanLin tHat
      let γHat := pcglsStepGamma A L st; let r' := st.r - γHat • qHat
      let sHat' := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin r')
      ⟨st.x + γHat • tHat, r', sHat', sHat' + pcglsStepDelta st.sHat sHat' • st.pHat⟩) := by
  classical exact ⟨fun hs ↦ by simp [pcglsStep, hs], fun hs ↦ by simp [pcglsStep, hs]⟩

@[simp, grind =] theorem pcglsStep_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (st : PCGLSState m n) :
    pcglsStep A L st = by
      classical
      exact if st.sHat = 0 then st else
        let tHat := Lᵀ⁻¹.toEuclideanLin st.pHat; let qHat := A.toEuclideanLin tHat
        let γHat := pcglsStepGamma A L st; let r' := st.r - γHat • qHat
        let sHat' := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin r')
        ⟨st.x + γHat • tHat, r', sHat', sHat' + pcglsStepDelta st.sHat sHat' • st.pHat⟩ := by
  classical simp [pcglsStep]

/-- The `k`-th iterate of Preconditioned CGLS starting from `x₀`. -/
def pcglsIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) : ℕ → PCGLSState m n
  | 0 => pcglsInit A b x₀ L
  | k + 1 => pcglsStep A L (pcglsIter A b x₀ L k)

theorem pcglsIter_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) :
    pcglsIter A b x₀ L 0 = pcglsInit A b x₀ L ∧
      ∀ k : ℕ, pcglsIter A b x₀ L (k + 1) = pcglsStep A L (pcglsIter A b x₀ L k) := by
  rw [pcglsIter]; exact ⟨rfl, fun k ↦ by rw [pcglsIter]⟩

@[simp, grind =] theorem pcglsIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ) : pcglsIter A b x₀ L 0 = pcglsInit A b x₀ L :=
  (pcglsIter_def A b x₀ L).1

@[simp, grind =] theorem pcglsIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    pcglsIter A b x₀ L (k + 1) = pcglsStep A L (pcglsIter A b x₀ L k) :=
  (pcglsIter_def A b x₀ L).2 k

/-- The PCGLS Hestenes–Stiefel lower-bound estimator
`Δ^{PCGLS}_{ℓ:k} = ∑_{j=ℓ}^k γ̂_j ‖ŝ_j‖^2` (`Section 4.1`, line 885). -/
def pcglsEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k,
    pcglsStepGamma A L (pcglsIter A b x₀ L j) * ‖(pcglsIter A b x₀ L j).sHat‖ ^ 2

theorem pcglsEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ) (ℓ k : ℕ) :
    pcglsEstimate A b x₀ L ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      pcglsStepGamma A L (pcglsIter A b x₀ L j) * ‖(pcglsIter A b x₀ L j).sHat‖ ^ 2 := by
  rw [pcglsEstimate]

@[simp, grind =] theorem pcglsEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ) (ℓ k : ℕ) :
    pcglsEstimate A b x₀ L ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      pcglsStepGamma A L (pcglsIter A b x₀ L j) * ‖(pcglsIter A b x₀ L j).sHat‖ ^ 2 :=
  pcglsEstimate_def A b x₀ L ℓ k

/-- **Exact algebraic equivalence between PCGLS (`\label{alg:pcgls}`) and formally preconditioned
CGLS (`\label{alg:form_pcgls}`).** For nonsingular `L`, `Lᵀ x_k = x̂_k`, `r_k = r̂_k`,
`ŝ_k = ŝ_k`, and `p̂_k = p̂_k` at every iteration `k`. -/
theorem pcglsIter_eq_cglsIter_hat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (k : ℕ) :
    let st := pcglsIter A b x₀ L k
    let stHat := cglsIter (A * Lᵀ⁻¹) b (Lᵀ.toEuclideanLin x₀) k
    Lᵀ.toEuclideanLin st.x = stHat.x ∧
      st.r = stHat.r ∧ st.sHat = stHat.s ∧ st.pHat = stHat.p := by
  let AHat := A * Lᵀ⁻¹
  let x₀Hat := Lᵀ.toEuclideanLin x₀
  have hAt : AHatᵀ = L⁻¹ * Aᵀ := transpose_mul_transpose_inv A L
  induction k with
  | zero =>
    rw [pcglsIter_zero, pcglsInit_def, cglsIter_zero, cglsInit_def]
    dsimp only
    have hr₀ : b - A.toEuclideanLin x₀ = b - AHat.toEuclideanLin x₀Hat := by
      dsimp only [AHat, x₀Hat]
      rw [toEuclideanLin_mul_apply, transpose_inv_mul_transpose_toEuclideanLin hL]
    have hs₀ : L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) =
        AHatᵀ.toEuclideanLin (b - AHat.toEuclideanLin x₀Hat) := by
      rw [hr₀, hAt, ← toEuclideanLin_mul_apply]
    exact ⟨rfl, hr₀, hs₀, hs₀⟩
  | succ k ih =>
    obtain ⟨ihx, ihr, ihs, ihp⟩ := ih
    rw [pcglsIter_succ, cglsIter_succ]
    by_cases hs : (pcglsIter A b x₀ L k).sHat = 0
    · have hsHat : (cglsIter AHat b x₀Hat k).s = 0 := ihs ▸ hs
      rw [(pcglsStep_def A L _).1 hs, cglsStep_eq_self_of_s_eq_zero AHat hsHat]
      exact ⟨ihx, ihr, ihs, ihp⟩
    · have hsHat : (cglsIter AHat b x₀Hat k).s ≠ 0 := ihs ▸ hs
      rw [(pcglsStep_def A L _).2 hs, cglsStep_of_s_ne_zero AHat hsHat]
      dsimp only
      have hq : A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin (pcglsIter A b x₀ L k).pHat) =
          AHat.toEuclideanLin (cglsIter AHat b x₀Hat k).p := by
        rw [ihp, toEuclideanLin_mul_apply]
      have hγ : pcglsStepGamma A L (pcglsIter A b x₀ L k) =
          cglsStepGamma AHat (cglsIter AHat b x₀Hat k) := by
        rw [pcglsStepGamma_def, cglsStepGamma_def, ihs, hq]
      have hr' : (pcglsIter A b x₀ L k).r -
            pcglsStepGamma A L (pcglsIter A b x₀ L k) •
              A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin (pcglsIter A b x₀ L k).pHat) =
          (cglsIter AHat b x₀Hat k).r -
            cglsStepGamma AHat (cglsIter AHat b x₀Hat k) •
              AHat.toEuclideanLin (cglsIter AHat b x₀Hat k).p := by
        rw [ihr, hγ, hq]
      have hs' : L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin ((pcglsIter A b x₀ L k).r -
            pcglsStepGamma A L (pcglsIter A b x₀ L k) •
              A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin (pcglsIter A b x₀ L k).pHat))) =
          AHatᵀ.toEuclideanLin ((cglsIter AHat b x₀Hat k).r -
            cglsStepGamma AHat (cglsIter AHat b x₀Hat k) •
              AHat.toEuclideanLin (cglsIter AHat b x₀Hat k).p) := by
        rw [hr', hAt, ← toEuclideanLin_mul_apply]
      refine ⟨?_, hr', hs', ?_⟩
      · rw [map_add, map_smul, ihx, hγ, ihp,
          transpose_mul_transpose_inv_toEuclideanLin hL]
      · rw [hs', pcglsStepDelta_def, cglsStepDelta_def, ihs, ihp]

/-- **PCGLS Hestenes–Stiefel telescoping identity (`Section 4.1`, line 880).** For any
least-squares solution `x`, nonsingular `L`, and `ℓ ≤ k`,
`‖A (x - x_ℓ)‖ ^ 2 = pcglsEstimate A b x₀ L ℓ k + ‖A (x - x_{k+1})‖ ^ 2`. -/
theorem pcglsIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (x₀ : EuclideanSpace ℝ (Fin n)) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    ‖A.toEuclideanLin (x - (pcglsIter A b x₀ L ℓ).x)‖ ^ 2 =
      pcglsEstimate A b x₀ L ℓ k +
        ‖A.toEuclideanLin (x - (pcglsIter A b x₀ L (k + 1)).x)‖ ^ 2 := by
  let AHat := A * Lᵀ⁻¹
  let x₀Hat := Lᵀ.toEuclideanLin x₀
  have hxHat : AHat.IsLeastSquaresSol b (Lᵀ.toEuclideanLin x) :=
    (isLeastSquaresSol_iff_mul_transpose_inv A b x hL).mp hx
  have htel := cglsIter_hestenes_stiefel_telescoping AHat hxHat x₀Hat hℓk
  have hxEq : ∀ j, (pcglsIter A b x₀ L j).x =
      Lᵀ⁻¹.toEuclideanLin (cglsIter AHat b x₀Hat j).x := by
    intro j
    rw [← (pcglsIter_eq_cglsIter_hat A b x₀ hL j).1,
      transpose_inv_mul_transpose_toEuclideanLin hL]
  have hest : pcglsEstimate A b x₀ L ℓ k = cglsEstimate AHat b x₀Hat ℓ k := by
    rw [pcglsEstimate_def, cglsEstimate_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨_, _, hsj, hpj⟩ := pcglsIter_eq_cglsIter_hat A b x₀ hL j
    rw [pcglsStepGamma_def, cglsStepGamma_def, hsj, hpj, toEuclideanLin_mul_apply]
  rw [hxEq ℓ, hxEq (k + 1), ← norm_mul_transpose_inv_toEuclideanLin_sub_sq A hL,
    ← norm_mul_transpose_inv_toEuclideanLin_sub_sq A hL, hest]
  exact htel

/-- **Lower-bound property of the PCGLS estimator (`Section 4.1`, line 885).** In exact
arithmetic, `pcglsEstimate A b x₀ L ℓ k ≤ ‖A (x - x_ℓ)‖ ^ 2`. -/
theorem pcglsEstimate_le_norm_toEuclideanLin_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (x₀ : EuclideanSpace ℝ (Fin n)) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    pcglsEstimate A b x₀ L ℓ k ≤ ‖A.toEuclideanLin (x - (pcglsIter A b x₀ L ℓ).x)‖ ^ 2 := by
  linarith [pcglsIter_hestenes_stiefel_telescoping A hx x₀ hL hℓk,
    sq_nonneg ‖A.toEuclideanLin (x - (pcglsIter A b x₀ L (k + 1)).x)‖]

end PreconditionedCGLS

/-! ### Section 4.1: Preconditioned LSQR (`\label{alg:form_pLSQR}`) -/

section PreconditionedLSQR

/-- State of Preconditioned LSQR (`\label{alg:form_pLSQR}`, lines 961–998), carrying both
`x̂_k` and `x_k = Lᵀ⁻¹ x̂_k`. -/
@[ext]
structure PLSQRState (m n : ℕ) where
  /-- Current left Golub–Kahan vector `û_{k+1} ∈ ℝ^m`. -/
  uHat : EuclideanSpace ℝ (Fin m)
  /-- Current right Golub–Kahan vector `v̂_{k+1} ∈ ℝ^n`. -/
  vHat : EuclideanSpace ℝ (Fin n)
  /-- Current search direction `ŵ_{k+1} ∈ ℝ^n`. -/
  wHat : EuclideanSpace ℝ (Fin n)
  /-- Current preconditioned iterate `x̂_k ∈ ℝ^n`. -/
  xHat : EuclideanSpace ℝ (Fin n)
  /-- Current unpreconditioned iterate `x_k = Lᵀ⁻¹ x̂_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current Golub–Kahan diagonal scalar `α̂_{k+1}`. -/
  αHat : ℝ
  /-- Current Golub–Kahan subdiagonal scalar `β̂_{k+1}`. -/
  βHat : ℝ
  /-- Current uneliminated diagonal scalar `ρ̄̂_{k+1}`. -/
  ρBarHat : ℝ
  /-- Current uneliminated right-hand side scalar `φ̄̂_{k+1}`. -/
  φBarHat : ℝ

/-- Initial state of Preconditioned LSQR (`lines 2–7` of `\label{alg:form_pLSQR}`). -/
def plsqrInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin n) (Fin n) ℝ) : PLSQRState m n :=
  let β₁ := ‖b‖; let u₁ := β₁⁻¹ • b
  let vRaw := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin u₁); let α₁ := ‖vRaw‖
  { uHat := u₁, vHat := α₁⁻¹ • vRaw, wHat := α₁⁻¹ • vRaw, xHat := 0, x := 0,
    αHat := α₁, βHat := β₁, ρBarHat := α₁, φBarHat := β₁ }

theorem plsqrInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin n) (Fin n) ℝ) :
    plsqrInit A b L =
      let β₁ := ‖b‖; let u₁ := β₁⁻¹ • b
      let vRaw := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin u₁); let α₁ := ‖vRaw‖
      { uHat := u₁, vHat := α₁⁻¹ • vRaw, wHat := α₁⁻¹ • vRaw, xHat := 0, x := 0,
        αHat := α₁, βHat := β₁, ρBarHat := α₁, φBarHat := β₁ } := by rw [plsqrInit]

@[simp, grind =] theorem plsqrInit_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) :
    plsqrInit A b L =
      let β₁ := ‖b‖; let u₁ := β₁⁻¹ • b
      let vRaw := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin u₁); let α₁ := ‖vRaw‖
      { uHat := u₁, vHat := α₁⁻¹ • vRaw, wHat := α₁⁻¹ • vRaw, xHat := 0, x := 0,
        αHat := α₁, βHat := β₁, ρBarHat := α₁, φBarHat := β₁ } := plsqrInit_def A b L

/-- One iteration of Preconditioned LSQR (`lines 9–21` of `\label{alg:form_pLSQR}`). -/
def plsqrStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (st : PLSQRState m n) : PLSQRState m n :=
  let uRaw := A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin st.vHat) - st.αHat • st.uHat
  let βNext := ‖uRaw‖; let uNext := βNext⁻¹ • uRaw
  let vRaw := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin uNext) - βNext • st.vHat
  let αNext := ‖vRaw‖; let vNext := αNext⁻¹ • vRaw
  let ρ := lsqrRho st.ρBarHat βNext
  let xHatNext := st.xHat + (lsqrPhi st.ρBarHat βNext st.φBarHat / ρ) • st.wHat
  { uHat := uNext, vHat := vNext
    wHat := vNext - (lsqrThetaNext st.ρBarHat βNext αNext / ρ) • st.wHat
    xHat := xHatNext, x := Lᵀ⁻¹.toEuclideanLin xHatNext, αHat := αNext, βHat := βNext
    ρBarHat := lsqrRhoBarNext st.ρBarHat βNext αNext
    φBarHat := lsqrPhiBarNext st.ρBarHat βNext st.φBarHat }

theorem plsqrStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (st : PLSQRState m n) :
    plsqrStep A L st =
      let uRaw := A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin st.vHat) - st.αHat • st.uHat
      let βNext := ‖uRaw‖; let uNext := βNext⁻¹ • uRaw
      let vRaw := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin uNext) - βNext • st.vHat
      let αNext := ‖vRaw‖; let vNext := αNext⁻¹ • vRaw
      let ρ := lsqrRho st.ρBarHat βNext
      let xHatNext := st.xHat + (lsqrPhi st.ρBarHat βNext st.φBarHat / ρ) • st.wHat
      { uHat := uNext, vHat := vNext
        wHat := vNext - (lsqrThetaNext st.ρBarHat βNext αNext / ρ) • st.wHat
        xHat := xHatNext, x := Lᵀ⁻¹.toEuclideanLin xHatNext, αHat := αNext, βHat := βNext
        ρBarHat := lsqrRhoBarNext st.ρBarHat βNext αNext
        φBarHat := lsqrPhiBarNext st.ρBarHat βNext st.φBarHat } := by rw [plsqrStep]

@[simp, grind =] theorem plsqrStep_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (st : PLSQRState m n) :
    plsqrStep A L st =
      let uRaw := A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin st.vHat) - st.αHat • st.uHat
      let βNext := ‖uRaw‖; let uNext := βNext⁻¹ • uRaw
      let vRaw := L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin uNext) - βNext • st.vHat
      let αNext := ‖vRaw‖; let vNext := αNext⁻¹ • vRaw
      let ρ := lsqrRho st.ρBarHat βNext
      let xHatNext := st.xHat + (lsqrPhi st.ρBarHat βNext st.φBarHat / ρ) • st.wHat
      { uHat := uNext, vHat := vNext
        wHat := vNext - (lsqrThetaNext st.ρBarHat βNext αNext / ρ) • st.wHat
        xHat := xHatNext, x := Lᵀ⁻¹.toEuclideanLin xHatNext, αHat := αNext, βHat := βNext
        ρBarHat := lsqrRhoBarNext st.ρBarHat βNext αNext
        φBarHat := lsqrPhiBarNext st.ρBarHat βNext st.φBarHat } := plsqrStep_def A L st

/-- `k`-th state of Preconditioned LSQR (`\label{alg:form_pLSQR}`). -/
def plsqrIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin n) (Fin n) ℝ) : ℕ → PLSQRState m n
  | 0 => plsqrInit A b L
  | k + 1 => plsqrStep A L (plsqrIter A b L k)

theorem plsqrIter_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin n) (Fin n) ℝ) :
    plsqrIter A b L 0 = plsqrInit A b L ∧
      ∀ k : ℕ, plsqrIter A b L (k + 1) = plsqrStep A L (plsqrIter A b L k) := by
  rw [plsqrIter]; exact ⟨rfl, fun k ↦ by rw [plsqrIter]⟩

@[simp, grind =] theorem plsqrIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) :
    plsqrIter A b L 0 = plsqrInit A b L := (plsqrIter_def A b L).1

@[simp, grind =] theorem plsqrIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    plsqrIter A b L (k + 1) = plsqrStep A L (plsqrIter A b L k) := (plsqrIter_def A b L).2 k

/-- The PLSQR Hestenes–Stiefel lower-bound estimator
`Δ^{PLSQR}_{ℓ:k} = ∑_{j=ℓ}^k φ̂_{j+1}^2` (`Section 4.1`, line 958). -/
def plsqrEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin n) (Fin n) ℝ) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k,
    lsqrPhi (plsqrIter A b L j).ρBarHat (plsqrIter A b L (j + 1)).βHat
      (plsqrIter A b L j).φBarHat ^ 2

theorem plsqrEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) (ℓ k : ℕ) :
    plsqrEstimate A b L ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      lsqrPhi (plsqrIter A b L j).ρBarHat (plsqrIter A b L (j + 1)).βHat
        (plsqrIter A b L j).φBarHat ^ 2 := by rw [plsqrEstimate]

@[simp, grind =] theorem plsqrEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) (ℓ k : ℕ) :
    plsqrEstimate A b L ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      lsqrPhi (plsqrIter A b L j).ρBarHat (plsqrIter A b L (j + 1)).βHat
        (plsqrIter A b L j).φBarHat ^ 2 := plsqrEstimate_def A b L ℓ k

/-- Local orthogonality coefficient `ℓ_j^{(ŵ)}` along Preconditioned LSQR iterations: `0` at
`j = 0`, and `(θ̂_{j+1} / ρ̂_j) ⟪v̂_{j+1}, ŵ_j⟫_ℝ` at `j + 1`. -/
def plsqrLocalOrthog {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    let st := plsqrIter A b L j
    let stNext := plsqrIter A b L (j + 1)
    lsqrLocalOrthog (lsqrThetaNext st.ρBarHat stNext.βHat stNext.αHat)
      (lsqrRho st.ρBarHat stNext.βHat) stNext.vHat st.wHat

theorem plsqrLocalOrthog_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) :
    plsqrLocalOrthog A b L 0 = 0 ∧
      ∀ j : ℕ, plsqrLocalOrthog A b L (j + 1) =
        let st := plsqrIter A b L j
        let stNext := plsqrIter A b L (j + 1)
        lsqrLocalOrthog (lsqrThetaNext st.ρBarHat stNext.βHat stNext.αHat)
          (lsqrRho st.ρBarHat stNext.βHat) stNext.vHat st.wHat := by
  rw [plsqrLocalOrthog]
  exact ⟨rfl, fun j ↦ by rw [plsqrLocalOrthog]⟩

@[simp, grind =] theorem plsqrLocalOrthog_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) :
    plsqrLocalOrthog A b L 0 = 0 := (plsqrLocalOrthog_def A b L).1

@[simp, grind =] theorem plsqrLocalOrthog_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    plsqrLocalOrthog A b L (j + 1) =
      let st := plsqrIter A b L j
      let stNext := plsqrIter A b L (j + 1)
      lsqrLocalOrthog (lsqrThetaNext st.ρBarHat stNext.βHat stNext.αHat)
        (lsqrRho st.ρBarHat stNext.βHat) stNext.vHat st.wHat := (plsqrLocalOrthog_def A b L).2 j

private theorem plsqrStep_comm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (st : PLSQRState m n) (stHat : LSQRState m n)
    (hu : st.uHat = stHat.u) (hv : st.vHat = stHat.v) (hw : st.wHat = stHat.w)
    (hxHat : st.xHat = stHat.x) (hα : st.αHat = stHat.α) (hβ : st.βHat = stHat.β)
    (hρ : st.ρBarHat = stHat.ρBar) (hφ : st.φBarHat = stHat.φBar) :
    let st' := plsqrStep A L st
    let stHat' := lsqrStep (A * Lᵀ⁻¹) stHat
    st'.uHat = stHat'.u ∧ st'.vHat = stHat'.v ∧ st'.wHat = stHat'.w ∧
      st'.xHat = stHat'.x ∧ st'.x = Lᵀ⁻¹.toEuclideanLin stHat'.x ∧
      st'.αHat = stHat'.α ∧ st'.βHat = stHat'.β ∧
      st'.ρBarHat = stHat'.ρBar ∧ st'.φBarHat = stHat'.φBar := by
  obtain ⟨u, v, w, x, α, β, ρBar, φBar⟩ := stHat
  dsimp only at hu hv hw hxHat hα hβ hρ hφ
  subst hu hv hw hxHat hα hβ hρ hφ
  rw [plsqrStep_def, lsqrStep_def]
  dsimp only
  have huRaw : A.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin st.vHat) - st.αHat • st.uHat =
      (A * Lᵀ⁻¹).toEuclideanLin st.vHat - st.αHat • st.uHat := by
    rw [toEuclideanLin_mul_apply]
  have hvRaw : L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin
        (‖(A * Lᵀ⁻¹).toEuclideanLin st.vHat - st.αHat • st.uHat‖⁻¹ •
          ((A * Lᵀ⁻¹).toEuclideanLin st.vHat - st.αHat • st.uHat))) -
      ‖(A * Lᵀ⁻¹).toEuclideanLin st.vHat - st.αHat • st.uHat‖ • st.vHat =
      (A * Lᵀ⁻¹)ᵀ.toEuclideanLin
        (‖(A * Lᵀ⁻¹).toEuclideanLin st.vHat - st.αHat • st.uHat‖⁻¹ •
          ((A * Lᵀ⁻¹).toEuclideanLin st.vHat - st.αHat • st.uHat)) -
      ‖(A * Lᵀ⁻¹).toEuclideanLin st.vHat - st.αHat • st.uHat‖ • st.vHat := by
    rw [transpose_mul_transpose_inv, ← toEuclideanLin_mul_apply]
  simp only [huRaw, hvRaw, and_self]

/-- **Exact step-by-step equivalence between PLSQR (`\label{alg:form_pLSQR}`) and LSQR applied
to `(A * Lᵀ⁻¹, b)` (`x_k = Lᵀ⁻¹ x̂_k`).** -/
theorem plsqrIter_eq_lsqrIter_hat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    let st := plsqrIter A b L k
    let stHat := lsqrIter (A * Lᵀ⁻¹) b k
    st.uHat = stHat.u ∧ st.vHat = stHat.v ∧ st.wHat = stHat.w ∧
      st.xHat = stHat.x ∧ st.x = Lᵀ⁻¹.toEuclideanLin stHat.x ∧
      st.αHat = stHat.α ∧ st.βHat = stHat.β ∧
      st.ρBarHat = stHat.ρBar ∧ st.φBarHat = stHat.φBar := by
  induction k with
  | zero =>
    rw [plsqrIter_zero, plsqrInit_def, lsqrIter_zero, lsqrInit_def]
    dsimp only
    have hvRaw : L⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (‖b‖⁻¹ • b)) =
        (A * Lᵀ⁻¹)ᵀ.toEuclideanLin (‖b‖⁻¹ • b) := by
      rw [transpose_mul_transpose_inv, ← toEuclideanLin_mul_apply]
    simp only [hvRaw, map_zero, and_self]
  | succ k ih =>
    obtain ⟨ihu, ihv, ihw, ihxHat, _, ihα, ihβ, ihρ, ihφ⟩ := ih
    rw [plsqrIter_succ, lsqrIter_succ]
    exact plsqrStep_comm A L _ _ ihu ihv ihw ihxHat ihα ihβ ihρ ihφ

/-- Local orthogonality coefficients of PLSQR coincide with those of LSQR on `(A * Lᵀ⁻¹, b)`. -/
theorem plsqrLocalOrthog_eq_lsqrIterLocalOrthog {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    plsqrLocalOrthog A b L j = lsqrIterLocalOrthog (A * Lᵀ⁻¹) b j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [plsqrLocalOrthog_succ, lsqrIterLocalOrthog_succ]
    obtain ⟨_, _, ihw, _, _, _, _, ihρ, _⟩ := plsqrIter_eq_lsqrIter_hat A b L j
    obtain ⟨_, ihv', _, _, _, ihα', ihβ', _, _⟩ := plsqrIter_eq_lsqrIter_hat A b L (j + 1)
    dsimp only
    rw [ihρ, ihβ', ihα', ihv', ihw]

/-- **PLSQR Hestenes–Stiefel telescoping identity (`Section 4.1`, line 958).** For any
least-squares solution `x`, nonsingular `L`, and `ℓ ≤ k`, under non-breakdown (`α̂_j ≠ 0` for
`j ∈ Icc ℓ k` and `ρ̂_j ≠ 0` for `j ≤ k`) and local orthogonality
`plsqrLocalOrthog A b L j = 0` for `j ∈ Finset.Icc ℓ (k + 1)`,
`‖A (x - x_ℓ)‖ ^ 2 = plsqrEstimate A b L ℓ k + ‖A (x - x_{k+1})‖ ^ 2`. -/
theorem plsqrIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hα : ∀ j ∈ Finset.Icc ℓ k, (plsqrIter A b L j).αHat ≠ 0)
    (hρ : ∀ j ≤ k, lsqrRho (plsqrIter A b L j).ρBarHat (plsqrIter A b L (j + 1)).βHat ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ (k + 1), plsqrLocalOrthog A b L j = 0) :
    ‖A.toEuclideanLin (x - (plsqrIter A b L ℓ).x)‖ ^ 2 =
      plsqrEstimate A b L ℓ k +
        ‖A.toEuclideanLin (x - (plsqrIter A b L (k + 1)).x)‖ ^ 2 := by
  let AHat := A * Lᵀ⁻¹
  let xHat := Lᵀ.toEuclideanLin x
  have hxHat : AHat.IsLeastSquaresSol b xHat :=
    (isLeastSquaresSol_iff_mul_transpose_inv A b x hL).mp hx
  have hnormEq : ∀ j, ‖AHat.toEuclideanLin (xHat - (lsqrIter AHat b j).x)‖ ^ 2 =
      ‖A.toEuclideanLin (x - (plsqrIter A b L j).x)‖ ^ 2 := by
    intro j
    rw [(plsqrIter_eq_lsqrIter_hat A b L j).2.2.2.2.1]
    exact norm_mul_transpose_inv_toEuclideanLin_sub_sq A hL x (lsqrIter AHat b j).x
  have htel := lsqrIter_hestenes_stiefel_telescoping AHat hxHat hℓk
    (fun j hj ↦ by
      rw [← (plsqrIter_eq_lsqrIter_hat A b L j).2.2.2.2.2.1]; exact hα j hj)
    (fun j hj ↦ by
      rw [← (plsqrIter_eq_lsqrIter_hat A b L j).2.2.2.2.2.2.2.1,
        ← (plsqrIter_eq_lsqrIter_hat A b L (j + 1)).2.2.2.2.2.2.1]
      exact hρ j hj)
    (fun j hj ↦ by
      rw [← plsqrLocalOrthog_eq_lsqrIterLocalOrthog A b L j]; exact horth j hj)
  have hest : plsqrEstimate A b L ℓ k = lsqrEstimate AHat b ℓ k := by
    rw [plsqrEstimate_def, lsqrEstimate_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(plsqrIter_eq_lsqrIter_hat A b L j).2.2.2.2.2.2.2.1,
      (plsqrIter_eq_lsqrIter_hat A b L (j + 1)).2.2.2.2.2.2.1,
      (plsqrIter_eq_lsqrIter_hat A b L j).2.2.2.2.2.2.2.2]
  rw [← hnormEq ℓ, ← hnormEq (k + 1), hest]
  exact htel

/-- **Lower-bound property of the PLSQR estimator (`Section 4.1`, line 958).** Under the
hypotheses of `plsqrIter_hestenes_stiefel_telescoping`,
`plsqrEstimate A b L ℓ k ≤ ‖A (x - x_ℓ)‖ ^ 2`. -/
theorem plsqrEstimate_le_norm_toEuclideanLin_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hα : ∀ j ∈ Finset.Icc ℓ k, (plsqrIter A b L j).αHat ≠ 0)
    (hρ : ∀ j ≤ k, lsqrRho (plsqrIter A b L j).ρBarHat (plsqrIter A b L (j + 1)).βHat ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ (k + 1), plsqrLocalOrthog A b L j = 0) :
    plsqrEstimate A b L ℓ k ≤ ‖A.toEuclideanLin (x - (plsqrIter A b L ℓ).x)‖ ^ 2 := by
  linarith [plsqrIter_hestenes_stiefel_telescoping A hx hL hℓk hα hρ horth,
    sq_nonneg ‖A.toEuclideanLin (x - (plsqrIter A b L (k + 1)).x)‖]

end PreconditionedLSQR

/-! ### Section 4.2: Preconditioned CGNE (`\label{alg:pCGNE}`) and Corrected Krylov Space -/

section PreconditionedCGNE

/-- Iteration state `(x_k, r̂_k, p̂_k)` of Preconditioned CGNE (`\label{alg:pCGNE}`). -/
@[ext]
structure PCGNEState (m n : ℕ) where
  /-- Current primal approximate solution `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current preconditioned residual `r̂_k = L⁻¹ (b - A x_k) ∈ ℝ^m`. -/
  rHat : EuclideanSpace ℝ (Fin m)
  /-- Current preconditioned search direction `p̂_k ∈ ℝ^n`. -/
  pHat : EuclideanSpace ℝ (Fin n)

/-- PCGNE step size `γ̂_k = ‖r̂_k‖ ^ 2 / ‖p̂_k‖ ^ 2` (line 5 of `\label{alg:pCGNE}`). -/
def pcgneStepGamma {m n : ℕ} (st : PCGNEState m n) : ℝ :=
  ‖st.rHat‖ ^ 2 / ‖st.pHat‖ ^ 2

theorem pcgneStepGamma_def {m n : ℕ} (st : PCGNEState m n) :
    pcgneStepGamma st = ‖st.rHat‖ ^ 2 / ‖st.pHat‖ ^ 2 := by rw [pcgneStepGamma]

@[simp, grind =] theorem pcgneStepGamma_apply {m n : ℕ} (st : PCGNEState m n) :
    pcgneStepGamma st = ‖st.rHat‖ ^ 2 / ‖st.pHat‖ ^ 2 := pcgneStepGamma_def st

/-- PCGNE direction-update scalar `β̂_{k+1} = ‖r̂_{k+1}‖ ^ 2 / ‖r̂_k‖ ^ 2`. -/
def pcgneStepBeta {m : ℕ} (rHat rHatNext : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖rHatNext‖ ^ 2 / ‖rHat‖ ^ 2

theorem pcgneStepBeta_def {m : ℕ} (rHat rHatNext : EuclideanSpace ℝ (Fin m)) :
    pcgneStepBeta rHat rHatNext = ‖rHatNext‖ ^ 2 / ‖rHat‖ ^ 2 := by rw [pcgneStepBeta]

@[simp, grind =] theorem pcgneStepBeta_apply {m : ℕ} (rHat rHatNext : EuclideanSpace ℝ (Fin m)) :
    pcgneStepBeta rHat rHatNext = ‖rHatNext‖ ^ 2 / ‖rHat‖ ^ 2 :=
  pcgneStepBeta_def rHat rHatNext

/-- Initialization of Preconditioned CGNE (`lines 2–3` of `\label{alg:pCGNE}`). -/
def pcgneInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin m) (Fin m) ℝ) : PCGNEState m n :=
  let rHat₀ := L⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)
  ⟨x₀, rHat₀, Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin rHat₀)⟩

theorem pcgneInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin m) (Fin m) ℝ) :
    pcgneInit A b x₀ L =
      let rHat₀ := L⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)
      ⟨x₀, rHat₀, Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin rHat₀)⟩ := by rw [pcgneInit]

@[simp, grind =] theorem pcgneInit_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) :
    pcgneInit A b x₀ L =
      let rHat₀ := L⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)
      ⟨x₀, rHat₀, Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin rHat₀)⟩ := pcgneInit_def A b x₀ L

/-- Single iteration of Preconditioned CGNE (`lines 5–9` of `\label{alg:pCGNE}`). -/
def pcgneStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (st : PCGNEState m n) : PCGNEState m n := by
  classical
  exact if st.rHat = 0 then st else
    let γHat := pcgneStepGamma st
    let rHat' := st.rHat - γHat • L⁻¹.toEuclideanLin (A.toEuclideanLin st.pHat)
    ⟨st.x + γHat • st.pHat, rHat',
      Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin rHat') + pcgneStepBeta st.rHat rHat' • st.pHat⟩

theorem pcgneStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (st : PCGNEState m n) :
    (st.rHat = 0 → pcgneStep A L st = st) ∧ (st.rHat ≠ 0 → pcgneStep A L st =
      let γHat := pcgneStepGamma st
      let rHat' := st.rHat - γHat • L⁻¹.toEuclideanLin (A.toEuclideanLin st.pHat)
      ⟨st.x + γHat • st.pHat, rHat',
        Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin rHat') +
          pcgneStepBeta st.rHat rHat' • st.pHat⟩) := by
  classical exact ⟨fun hr ↦ by simp [pcgneStep, hr], fun hr ↦ by simp [pcgneStep, hr]⟩

@[simp, grind =] theorem pcgneStep_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (st : PCGNEState m n) :
    pcgneStep A L st = by
      classical
      exact if st.rHat = 0 then st else
        let γHat := pcgneStepGamma st
        let rHat' := st.rHat - γHat • L⁻¹.toEuclideanLin (A.toEuclideanLin st.pHat)
        ⟨st.x + γHat • st.pHat, rHat',
          Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin rHat') +
            pcgneStepBeta st.rHat rHat' • st.pHat⟩ := by
  classical simp [pcgneStep]

/-- The `k`-th iterate of Preconditioned CGNE starting from `x₀`. -/
def pcgneIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin m) (Fin m) ℝ) : ℕ → PCGNEState m n
  | 0 => pcgneInit A b x₀ L
  | k + 1 => pcgneStep A L (pcgneIter A b x₀ L k)

theorem pcgneIter_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin m) (Fin m) ℝ) :
    pcgneIter A b x₀ L 0 = pcgneInit A b x₀ L ∧
      ∀ k : ℕ, pcgneIter A b x₀ L (k + 1) = pcgneStep A L (pcgneIter A b x₀ L k) := by
  rw [pcgneIter]; exact ⟨rfl, fun k ↦ by rw [pcgneIter]⟩

@[simp, grind =] theorem pcgneIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) : pcgneIter A b x₀ L 0 = pcgneInit A b x₀ L :=
  (pcgneIter_def A b x₀ L).1

@[simp, grind =] theorem pcgneIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    pcgneIter A b x₀ L (k + 1) = pcgneStep A L (pcgneIter A b x₀ L k) :=
  (pcgneIter_def A b x₀ L).2 k

/-- The PCGNE Hestenes–Stiefel lower-bound estimator
`Δ^{PCGNE}_{ℓ:k} = ∑_{j=ℓ}^k γ̂_j ‖r̂_j‖^2` (`Section 4.2`, line 1099). -/
def pcgneEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : Matrix (Fin m) (Fin m) ℝ) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k,
    pcgneStepGamma (pcgneIter A b x₀ L j) * ‖(pcgneIter A b x₀ L j).rHat‖ ^ 2

theorem pcgneEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (ℓ k : ℕ) :
    pcgneEstimate A b x₀ L ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      pcgneStepGamma (pcgneIter A b x₀ L j) * ‖(pcgneIter A b x₀ L j).rHat‖ ^ 2 := by
  rw [pcgneEstimate]

@[simp, grind =] theorem pcgneEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (ℓ k : ℕ) :
    pcgneEstimate A b x₀ L ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      pcgneStepGamma (pcgneIter A b x₀ L j) * ‖(pcgneIter A b x₀ L j).rHat‖ ^ 2 :=
  pcgneEstimate_def A b x₀ L ℓ k

/-- **Exact step-by-step equivalence between PCGNE (`\label{alg:pCGNE}`) and CGNE applied to
`(L⁻¹ * A, L⁻¹ b)`.** -/
theorem pcgneIter_eq_cgneIter_hat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    let st := pcgneIter A b x₀ L k
    let stHat := cgneIter (L⁻¹ * A) (L⁻¹.toEuclideanLin b) x₀ k
    st.x = stHat.x ∧ st.rHat = stHat.r ∧ st.pHat = stHat.p := by
  let AHat := L⁻¹ * A
  let bHat := L⁻¹.toEuclideanLin b
  have hAt : AHatᵀ = Aᵀ * Lᵀ⁻¹ := transpose_inv_mul A L
  induction k with
  | zero =>
    rw [pcgneIter_zero, pcgneInit_def, cgneIter_zero, cgneInit_def]
    dsimp only
    have hr₀ : L⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀) =
        bHat - AHat.toEuclideanLin x₀ := by
      dsimp only [AHat, bHat]; rw [map_sub, toEuclideanLin_mul_apply]
    have hp₀ : Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin
          (L⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀))) =
        AHatᵀ.toEuclideanLin (bHat - AHat.toEuclideanLin x₀) := by
      rw [hr₀, hAt, ← toEuclideanLin_mul_apply]
    exact ⟨rfl, hr₀, hp₀⟩
  | succ k ih =>
    obtain ⟨ihx, ihr, ihp⟩ := ih
    rw [pcgneIter_succ, cgneIter_succ]
    by_cases hr : (pcgneIter A b x₀ L k).rHat = 0
    · have hrHat : (cgneIter AHat bHat x₀ k).r = 0 := ihr ▸ hr
      rw [(pcgneStep_def A L _).1 hr, cgneStep_eq_self_of_r_eq_zero AHat hrHat]
      exact ⟨ihx, ihr, ihp⟩
    · have hrHat : (cgneIter AHat bHat x₀ k).r ≠ 0 := ihr ▸ hr
      rw [(pcgneStep_def A L _).2 hr, cgneStep_of_r_ne_zero AHat hrHat]
      dsimp only
      have hγ : pcgneStepGamma (pcgneIter A b x₀ L k) =
          cgneStepGamma (cgneIter AHat bHat x₀ k) := by
        rw [pcgneStepGamma_def, cgneStepGamma_def, ihr, ihp]
      have hr' : (pcgneIter A b x₀ L k).rHat -
            pcgneStepGamma (pcgneIter A b x₀ L k) •
              L⁻¹.toEuclideanLin (A.toEuclideanLin (pcgneIter A b x₀ L k).pHat) =
          (cgneIter AHat bHat x₀ k).r -
            cgneStepGamma (cgneIter AHat bHat x₀ k) •
              AHat.toEuclideanLin (cgneIter AHat bHat x₀ k).p := by
        rw [ihr, hγ, ihp, toEuclideanLin_mul_apply]
      refine ⟨?_, hr', ?_⟩
      · rw [ihx, hγ, ihp]
      · rw [hr', hAt, ← toEuclideanLin_mul_apply, pcgneStepBeta_def, cgneStepBeta_def, ihr, ihp]

/-- **Preconditioned residual invariant (`Section 4.2`, line 1052).** At every step `k` of
PCGNE, `r̂_k = L⁻¹ (b - A x_k)`. -/
theorem pcgneIter_rHat_eq_inv_mul_residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    (pcgneIter A b x₀ L k).rHat =
      L⁻¹.toEuclideanLin (b - A.toEuclideanLin (pcgneIter A b x₀ L k).x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pcgneIter_succ]
    by_cases hr : (pcgneIter A b x₀ L k).rHat = 0
    · rw [(pcgneStep_def A L _).1 hr, ih]
    · rw [(pcgneStep_def A L _).2 hr]
      simp only [ih, map_add, map_sub, map_smul, sub_add_eq_sub_sub]

/-- **Unpreconditioned-residual update (`Section 4.2`, lines 1053–1056).** Defining
`r_k = b - A x_k`, we have `r_{k+1} = r_k - γ̂_k A p̂_k` and `r̂_k = L⁻¹ r_k`. -/
theorem pcgneIter_unpreconditioned_residual_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    let rCurr := b - A.toEuclideanLin (pcgneIter A b x₀ L k).x
    let rNext := b - A.toEuclideanLin (pcgneIter A b x₀ L (k + 1)).x
    rNext = rCurr - pcgneStepGamma (pcgneIter A b x₀ L k) •
      A.toEuclideanLin (pcgneIter A b x₀ L k).pHat ∧
      (pcgneIter A b x₀ L k).rHat = L⁻¹.toEuclideanLin rCurr := by
  refine ⟨?_, pcgneIter_rHat_eq_inv_mul_residual A b x₀ L k⟩
  rw [pcgneIter_succ]
  by_cases hr : (pcgneIter A b x₀ L k).rHat = 0
  · rw [(pcgneStep_def A L _).1 hr, pcgneStepGamma_def, hr, norm_zero,
      zero_pow (by decide), zero_div, zero_smul, sub_zero]
  · rw [(pcgneStep_def A L _).2 hr]
    rw [map_add, map_smul, sub_add_eq_sub_sub]

/-- **PCGNE Hestenes–Stiefel telescoping identity (`Section 4.2`, line 1099).** Whenever
`A x = b`, `L` is nonsingular, and `ℓ ≤ k`,
`‖x - x_ℓ‖ ^ 2 = pcgneEstimate A b x₀ L ℓ k + ‖x - x_{k+1}‖ ^ 2`. -/
theorem pcgneIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    ‖x - (pcgneIter A b x₀ L ℓ).x‖ ^ 2 =
      pcgneEstimate A b x₀ L ℓ k + ‖x - (pcgneIter A b x₀ L (k + 1)).x‖ ^ 2 := by
  let _ := hL
  let AHat := L⁻¹ * A
  let bHat := L⁻¹.toEuclideanLin b
  have hxHat : AHat.toEuclideanLin x = bHat := by
    dsimp only [AHat, bHat]; rw [toEuclideanLin_mul_apply, hx]
  have htel := cgneIter_hestenes_stiefel_telescoping AHat hxHat x₀ hℓk
  have hest : pcgneEstimate A b x₀ L ℓ k = cgneEstimate AHat bHat x₀ ℓ k := by
    rw [pcgneEstimate_def, cgneEstimate_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨_, ihr, ihp⟩ := pcgneIter_eq_cgneIter_hat A b x₀ L j
    rw [pcgneStepGamma_def, cgneStepGamma_def, ihr, ihp]
  rw [(pcgneIter_eq_cgneIter_hat A b x₀ L ℓ).1,
    (pcgneIter_eq_cgneIter_hat A b x₀ L (k + 1)).1, hest]
  exact htel

/-- **Lower-bound property of the PCGNE estimator (`Section 4.2`, line 1099).** When `A x = b`,
`L` is nonsingular, and `ℓ ≤ k`, `pcgneEstimate A b x₀ L ℓ k ≤ ‖x - x_ℓ‖ ^ 2`. -/
theorem pcgneEstimate_le_norm_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    pcgneEstimate A b x₀ L ℓ k ≤ ‖x - (pcgneIter A b x₀ L ℓ).x‖ ^ 2 := by
  linarith [pcgneIter_hestenes_stiefel_telescoping A hx x₀ hL hℓk,
    sq_nonneg ‖x - (pcgneIter A b x₀ L (k + 1)).x‖]

private theorem pcgneIter_krylov_invariants {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    let f : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := (Aᵀ * Lᵀ⁻¹ * L⁻¹ * A).toEuclideanLin
    let v₀ := (Aᵀ * Lᵀ⁻¹ * L⁻¹).toEuclideanLin (b - A.toEuclideanLin x₀)
    (pcgneIter A b x₀ L k).x - x₀ ∈ f.krylovSubspace v₀ k ∧
      (Aᵀ * Lᵀ⁻¹).toEuclideanLin (pcgneIter A b x₀ L k).rHat ∈ f.krylovSubspace v₀ (k + 1) ∧
      (pcgneIter A b x₀ L k).pHat ∈ f.krylovSubspace v₀ (k + 1) := by
  intro f v₀
  induction k with
  | zero =>
    rw [pcgneIter_zero, pcgneInit_def]
    dsimp only
    have hv₀ : (Aᵀ * Lᵀ⁻¹).toEuclideanLin
        (L⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)) = v₀ := by
      dsimp only [v₀]; rw [← toEuclideanLin_mul_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [hv₀]; exact f.mem_krylovSubspace_self le_rfl
    · rw [← toEuclideanLin_mul_apply Aᵀ Lᵀ⁻¹, hv₀]; exact f.mem_krylovSubspace_self le_rfl
  | succ k ih =>
    obtain ⟨ihx, ihr, ihp⟩ := ih
    rw [pcgneIter_succ]
    have hmono1 := f.krylovSubspace_mono v₀ (Nat.le_succ k)
    have hmono2 := f.krylovSubspace_mono v₀ (Nat.le_succ (k + 1))
    by_cases hr : (pcgneIter A b x₀ L k).rHat = 0
    · rw [(pcgneStep_def A L _).1 hr]
      exact ⟨hmono1 ihx, hmono2 ihr, hmono2 ihp⟩
    · rw [(pcgneStep_def A L _).2 hr]
      dsimp only
      have hx' : (pcgneIter A b x₀ L k).x +
          pcgneStepGamma (pcgneIter A b x₀ L k) • (pcgneIter A b x₀ L k).pHat - x₀ ∈
          f.krylovSubspace v₀ (k + 1) := by
        rw [show (pcgneIter A b x₀ L k).x +
            pcgneStepGamma (pcgneIter A b x₀ L k) • (pcgneIter A b x₀ L k).pHat - x₀ =
            ((pcgneIter A b x₀ L k).x - x₀) +
              pcgneStepGamma (pcgneIter A b x₀ L k) • (pcgneIter A b x₀ L k).pHat by abel]
        exact Submodule.add_mem _ (hmono1 ihx) (Submodule.smul_mem _ _ ihp)
      have hfp : f (pcgneIter A b x₀ L k).pHat ∈ f.krylovSubspace v₀ (k + 2) := by
        have hmap : (f.krylovSubspace v₀ (k + 1)).map f ≤ f.krylovSubspace v₀ (k + 2) := by
          rw [f.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          change f ((f ^ j) v₀) ∈ f.krylovSubspace v₀ (k + 2)
          rw [show f ((f ^ j) v₀) = (f ^ (j + 1)) v₀ by rw [pow_succ']; rfl]
          exact f.pow_apply_mem_krylovSubspace v₀ (Nat.succ_lt_succ hj)
        exact hmap (Submodule.mem_map_of_mem ihp)
      have hr' : (Aᵀ * Lᵀ⁻¹).toEuclideanLin ((pcgneIter A b x₀ L k).rHat -
            pcgneStepGamma (pcgneIter A b x₀ L k) •
              L⁻¹.toEuclideanLin (A.toEuclideanLin (pcgneIter A b x₀ L k).pHat)) ∈
          f.krylovSubspace v₀ (k + 2) := by
        rw [map_sub, map_smul]
        have hterm : (Aᵀ * Lᵀ⁻¹).toEuclideanLin
            (L⁻¹.toEuclideanLin (A.toEuclideanLin (pcgneIter A b x₀ L k).pHat)) =
            f (pcgneIter A b x₀ L k).pHat := by
          dsimp only [f]
          rw [← toEuclideanLin_mul_apply (Aᵀ * Lᵀ⁻¹) L⁻¹ (A.toEuclideanLin _),
            ← toEuclideanLin_mul_apply (Aᵀ * Lᵀ⁻¹ * L⁻¹) A]
        rw [hterm]
        exact Submodule.sub_mem _ (hmono2 ihr) (Submodule.smul_mem _ _ hfp)
      refine ⟨hx', hr', ?_⟩
      rw [← toEuclideanLin_mul_apply Aᵀ Lᵀ⁻¹]
      exact Submodule.add_mem _ hr' (Submodule.smul_mem _ _ (hmono2 ihp))

/-- **Corrected Krylov subspace containment for PCGNE (`Section 4.2`, line 1018).** At step `k`,
`(pcgneIter A b x₀ L k).x - x₀` lies in
`𝒦_k(Aᵀ Lᵀ⁻¹ L⁻¹ A, Aᵀ Lᵀ⁻¹ L⁻¹ (b - A x₀))`. -/
theorem pcgneIter_sub_mem_krylovSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    (pcgneIter A b x₀ L k).x - x₀ ∈
      Module.End.krylovSubspace (Aᵀ * Lᵀ⁻¹ * L⁻¹ * A).toEuclideanLin
        ((Aᵀ * Lᵀ⁻¹ * L⁻¹).toEuclideanLin (b - A.toEuclideanLin x₀)) k :=
  (pcgneIter_krylov_invariants A b x₀ L k).1

/-- **Counterexample to the Krylov generator written in `main.tex` line 1018.** For
`A = ![![1, 1], ![0, 1]]` and nonsingular `L = ![![1, 0], ![1, 1]]`,
`L⁻¹ * Aᵀ * A * Lᵀ⁻¹ = 1 ≠ ![![2, 1], ![1, 1]] = Aᵀ * Lᵀ⁻¹ * L⁻¹ * A`. -/
theorem exists_line1018_krylov_generator_ne :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ), IsUnit L ∧
      L⁻¹ * Aᵀ * A * Lᵀ⁻¹ ≠ Aᵀ * Lᵀ⁻¹ * L⁻¹ * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  have hdetL : L.det = 1 := by simp [L, Matrix.det_fin_two]
  have hL : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (by rw [hdetL]; exact isUnit_one)
  have hLinv : L⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] := by
    rw [Matrix.inv_eq_right_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hLtinv : Lᵀ⁻¹ = Matrix.of ![![1, -1], ![0, 1]] := by
    rw [← Matrix.transpose_nonsing_inv, hLinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hAt : Aᵀ = Matrix.of ![![1, 0], ![1, 1]] := by
    dsimp only [A]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨A, L, hL, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [hLinv, hLtinv, hAt] at h00
  norm_num [A, Matrix.mul_apply, Fin.sum_univ_two] at h00

end PreconditionedCGNE

/-! ### Section 4.2: Preconditioned CRAIG (`\label{alg:pCraig}`) -/

section PreconditionedCRAIG

/-- Iteration state `(x_k, û_{k+1}, v̂_{k+1}, ζ̂_k, α̂_{k+1}, β̂_{k+1})` of Preconditioned CRAIG
(`\label{alg:pCraig}`, lines 1062–1093). -/
@[ext]
structure PCraigState (m n : ℕ) where
  /-- Current primal approximate solution `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Next left Golub–Kahan vector `û_{k+1} ∈ ℝ^m`. -/
  uHat : EuclideanSpace ℝ (Fin m)
  /-- Next right Golub–Kahan vector `v̂_{k+1} ∈ ℝ^n`. -/
  vHat : EuclideanSpace ℝ (Fin n)
  /-- Current CRAIG scalar `ζ̂_k`. -/
  ζHat : ℝ
  /-- Next Golub–Kahan diagonal scalar `α̂_{k+1}`. -/
  αHat : ℝ
  /-- Next Golub–Kahan subdiagonal scalar `β̂_{k+1}`. -/
  βHat : ℝ

/-- Initialization of Preconditioned CRAIG (`lines 2–5` of `\label{alg:pCraig}`). -/
def pcraigInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin m) (Fin m) ℝ) : PCraigState m n := by
  classical
  let bHat := L⁻¹.toEuclideanLin b; let β₁ := ‖bHat‖
  let u₁ : EuclideanSpace ℝ (Fin m) := if β₁ = 0 then 0 else (1 / β₁) • bHat
  let w₁ := Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin u₁); let α₁ := ‖w₁‖
  exact ⟨0, u₁, if α₁ = 0 then 0 else (1 / α₁) • w₁, -1, α₁, β₁⟩

theorem pcraigInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin m) (Fin m) ℝ) :
    pcraigInit A b L = by
      classical
      let bHat := L⁻¹.toEuclideanLin b; let β₁ := ‖bHat‖
      let u₁ : EuclideanSpace ℝ (Fin m) := if β₁ = 0 then 0 else (1 / β₁) • bHat
      let w₁ := Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin u₁); let α₁ := ‖w₁‖
      exact ⟨0, u₁, if α₁ = 0 then 0 else (1 / α₁) • w₁, -1, α₁, β₁⟩ := by
  classical simp [pcraigInit]

@[simp, grind =] theorem pcraigInit_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin m) (Fin m) ℝ) :
    pcraigInit A b L = by
      classical
      let bHat := L⁻¹.toEuclideanLin b; let β₁ := ‖bHat‖
      let u₁ : EuclideanSpace ℝ (Fin m) := if β₁ = 0 then 0 else (1 / β₁) • bHat
      let w₁ := Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin u₁); let α₁ := ‖w₁‖
      exact ⟨0, u₁, if α₁ = 0 then 0 else (1 / α₁) • w₁, -1, α₁, β₁⟩ := pcraigInit_def A b L

/-- Single iteration of Preconditioned CRAIG (`lines 7–10` of `\label{alg:pCraig}`). -/
def pcraigStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (st : PCraigState m n) : PCraigState m n := by
  classical
  let ζ' := -(st.βHat / st.αHat) * st.ζHat
  let uRaw := L⁻¹.toEuclideanLin (A.toEuclideanLin st.vHat) - st.αHat • st.uHat
  let β' := ‖uRaw‖
  let u' : EuclideanSpace ℝ (Fin m) := if β' = 0 then 0 else (1 / β') • uRaw
  let vRaw := Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin u') - β' • st.vHat
  let α' := ‖vRaw‖
  exact ⟨st.x + ζ' • st.vHat, u', if α' = 0 then 0 else (1 / α') • vRaw, ζ', α', β'⟩

theorem pcraigStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (st : PCraigState m n) :
    pcraigStep A L st = by
      classical
      let ζ' := -(st.βHat / st.αHat) * st.ζHat
      let uRaw := L⁻¹.toEuclideanLin (A.toEuclideanLin st.vHat) - st.αHat • st.uHat
      let β' := ‖uRaw‖
      let u' : EuclideanSpace ℝ (Fin m) := if β' = 0 then 0 else (1 / β') • uRaw
      let vRaw := Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin u') - β' • st.vHat
      let α' := ‖vRaw‖
      exact ⟨st.x + ζ' • st.vHat, u', if α' = 0 then 0 else (1 / α') • vRaw, ζ', α', β'⟩ := by
  classical simp [pcraigStep]

@[simp, grind =] theorem pcraigStep_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (st : PCraigState m n) :
    pcraigStep A L st = by
      classical
      let ζ' := -(st.βHat / st.αHat) * st.ζHat
      let uRaw := L⁻¹.toEuclideanLin (A.toEuclideanLin st.vHat) - st.αHat • st.uHat
      let β' := ‖uRaw‖
      let u' : EuclideanSpace ℝ (Fin m) := if β' = 0 then 0 else (1 / β') • uRaw
      let vRaw := Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin u') - β' • st.vHat
      let α' := ‖vRaw‖
      exact ⟨st.x + ζ' • st.vHat, u', if α' = 0 then 0 else (1 / α') • vRaw, ζ', α', β'⟩ :=
  pcraigStep_def A L st

/-- The `k`-th state of Preconditioned CRAIG (`\label{alg:pCraig}`). -/
def pcraigIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin m) (Fin m) ℝ) : ℕ → PCraigState m n
  | 0 => pcraigInit A b L
  | k + 1 => pcraigStep A L (pcraigIter A b L k)

theorem pcraigIter_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin m) (Fin m) ℝ) :
    pcraigIter A b L 0 = pcraigInit A b L ∧
      ∀ k : ℕ, pcraigIter A b L (k + 1) = pcraigStep A L (pcraigIter A b L k) := by
  rw [pcraigIter]; exact ⟨rfl, fun k ↦ by rw [pcraigIter]⟩

@[simp, grind =] theorem pcraigIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin m) (Fin m) ℝ) :
    pcraigIter A b L 0 = pcraigInit A b L := (pcraigIter_def A b L).1

@[simp, grind =] theorem pcraigIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    pcraigIter A b L (k + 1) = pcraigStep A L (pcraigIter A b L k) := (pcraigIter_def A b L).2 k

/-- The PCRAIG Hestenes–Stiefel lower-bound estimator
`Δ^{PCRAIG}_{ℓ:k} = ∑_{j=ℓ}^k ζ̂_{j+1}^2` (`Section 4.2`, line 1101). -/
def pcraigEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (L : Matrix (Fin m) (Fin m) ℝ) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k, (pcraigIter A b L (j + 1)).ζHat ^ 2

theorem pcraigEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin m) (Fin m) ℝ) (ℓ k : ℕ) :
    pcraigEstimate A b L ℓ k = ∑ j ∈ Finset.Icc ℓ k, (pcraigIter A b L (j + 1)).ζHat ^ 2 := by
  rw [pcraigEstimate]

@[simp, grind =] theorem pcraigEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin m) (Fin m) ℝ) (ℓ k : ℕ) :
    pcraigEstimate A b L ℓ k = ∑ j ∈ Finset.Icc ℓ k, (pcraigIter A b L (j + 1)).ζHat ^ 2 :=
  pcraigEstimate_def A b L ℓ k

private theorem pcraigStep_comm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (st : PCraigState m n) (stHat : CraigState m n)
    (hx : st.x = stHat.x) (hu : st.uHat = stHat.u) (hv : st.vHat = stHat.v)
    (hζ : st.ζHat = stHat.ζ) (hα : st.αHat = stHat.α) (hβ : st.βHat = stHat.β) :
    let st' := pcraigStep A L st
    let stHat' := craigStep (L⁻¹ * A) stHat
    st'.x = stHat'.x ∧ st'.uHat = stHat'.u ∧ st'.vHat = stHat'.v ∧
      st'.ζHat = stHat'.ζ ∧ st'.αHat = stHat'.α ∧ st'.βHat = stHat'.β := by
  classical
  obtain ⟨x, y, u, v, d, ζ, α, β⟩ := stHat
  dsimp only at hx hu hv hζ hα hβ
  subst hx hu hv hζ hα hβ
  rw [pcraigStep_def, craigStep_def]
  dsimp only
  have huRaw : L⁻¹.toEuclideanLin (A.toEuclideanLin st.vHat) - st.αHat • st.uHat =
      (L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat := by
    rw [toEuclideanLin_mul_apply]
  have hvRaw : Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin
        (if ‖(L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat‖ = 0 then 0
          else (1 / ‖(L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat‖) •
            ((L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat))) -
      ‖(L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat‖ • st.vHat =
      (L⁻¹ * A)ᵀ.toEuclideanLin
        (if ‖(L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat‖ = 0 then 0
          else (1 / ‖(L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat‖) •
            ((L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat)) -
      ‖(L⁻¹ * A).toEuclideanLin st.vHat - st.αHat • st.uHat‖ • st.vHat := by
    rw [transpose_inv_mul, ← toEuclideanLin_mul_apply]
  simp only [huRaw, hvRaw, and_self]

/-- **Exact step-by-step equivalence between PCRAIG (`\label{alg:pCraig}`) and CRAIG applied to
`(L⁻¹ * A, L⁻¹ b)`.** In particular, `x_k` and `ζ̂_k` coincide at every iteration `k`. -/
theorem pcraigIter_eq_craigIter_hat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (L : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    let st := pcraigIter A b L k
    let stHat := craigIter (L⁻¹ * A) (L⁻¹.toEuclideanLin b) k
    st.x = stHat.x ∧ st.uHat = stHat.u ∧ st.vHat = stHat.v ∧
      st.ζHat = stHat.ζ ∧ st.αHat = stHat.α ∧ st.βHat = stHat.β := by
  classical
  induction k with
  | zero =>
    rw [pcraigIter_zero, pcraigInit_def, craigIter_zero, craigInit_def]
    dsimp only
    set bHat := L⁻¹.toEuclideanLin b
    have hw₁ : Aᵀ.toEuclideanLin (Lᵀ⁻¹.toEuclideanLin
          (if ‖bHat‖ = 0 then (0 : EuclideanSpace ℝ (Fin m)) else (1 / ‖bHat‖) • bHat)) =
        (L⁻¹ * A)ᵀ.toEuclideanLin
          (if ‖bHat‖ = 0 then (0 : EuclideanSpace ℝ (Fin m)) else (1 / ‖bHat‖) • bHat) := by
      rw [transpose_inv_mul, ← toEuclideanLin_mul_apply]
    simp only [hw₁, and_self]
  | succ k ih =>
    obtain ⟨ihx, ihu, ihv, ihζ, ihα, ihβ⟩ := ih
    rw [pcraigIter_succ, craigIter_succ]
    exact pcraigStep_comm A L _ _ ihx ihu ihv ihζ ihα ihβ

/-- **PCRAIG Hestenes–Stiefel telescoping identity (`Section 4.2`, line 1101).** Whenever
`A.toEuclideanLin x = b`, `(pcraigIter A b L i).αHat ≠ 0` for all `i ≤ k`, and local orthogonality
`⟪(craigIter (L⁻¹ * A) (L⁻¹ b) (j + 1)).d, û_{j+1}⟫_ℝ = 0` holds for `j ∈ Finset.Icc ℓ k`
(`ℓ ≤ k`), `‖x - x_ℓ‖ ^ 2 = pcraigEstimate A b L ℓ k + ‖x - x_{k+1}‖ ^ 2`. -/
theorem pcraigIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (L : Matrix (Fin m) (Fin m) ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hα : ∀ i ≤ k, (pcraigIter A b L i).αHat ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ k,
      ⟪(craigIter (L⁻¹ * A) (L⁻¹.toEuclideanLin b) (j + 1)).d,
        (pcraigIter A b L (j + 1)).uHat⟫_ℝ = 0) :
    ‖x - (pcraigIter A b L ℓ).x‖ ^ 2 =
      pcraigEstimate A b L ℓ k + ‖x - (pcraigIter A b L (k + 1)).x‖ ^ 2 := by
  let AHat := L⁻¹ * A
  let bHat := L⁻¹.toEuclideanLin b
  have hxHat : AHat.toEuclideanLin x = bHat := by
    dsimp only [AHat, bHat]; rw [toEuclideanLin_mul_apply, hx]
  have htel := craigIter_hestenes_stiefel_telescoping AHat hxHat hℓk
    (fun i hi ↦ by
      rw [← (pcraigIter_eq_craigIter_hat A b L i).2.2.2.2.1]; exact hα i hi)
    (fun j hj ↦ by
      rw [← (pcraigIter_eq_craigIter_hat A b L (j + 1)).2.1]; exact horth j hj)
  have hest : pcraigEstimate A b L ℓ k = craigEstimate AHat bHat ℓ k := by
    rw [pcraigEstimate_def, craigEstimate_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(pcraigIter_eq_craigIter_hat A b L (j + 1)).2.2.2.1]
  rw [(pcraigIter_eq_craigIter_hat A b L ℓ).1,
    (pcraigIter_eq_craigIter_hat A b L (k + 1)).1, hest]
  exact htel

/-- **Lower-bound property of the PCRAIG estimator (`Section 4.2`, line 1101).** Under the
hypotheses of `pcraigIter_hestenes_stiefel_telescoping`,
`pcraigEstimate A b L ℓ k ≤ ‖x - x_ℓ‖ ^ 2`. -/
theorem pcraigEstimate_le_norm_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (L : Matrix (Fin m) (Fin m) ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hα : ∀ i ≤ k, (pcraigIter A b L i).αHat ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ k,
      ⟪(craigIter (L⁻¹ * A) (L⁻¹.toEuclideanLin b) (j + 1)).d,
        (pcraigIter A b L (j + 1)).uHat⟫_ℝ = 0) :
    pcraigEstimate A b L ℓ k ≤ ‖x - (pcraigIter A b L ℓ).x‖ ^ 2 := by
  linarith [pcraigIter_hestenes_stiefel_telescoping A hx L hℓk hα horth,
    sq_nonneg ‖x - (pcraigIter A b L (k + 1)).x‖]

/-- **Exact-arithmetic PCRAIG Hestenes–Stiefel telescoping (`Section 4.2`, line 1101).** In exact
arithmetic, whenever `A.toEuclideanLin x = b` and `(pcraigIter A b L i).αHat ≠ 0` for all
`i ≤ k`, `‖x - x_ℓ‖ ^ 2 = pcraigEstimate A b L ℓ k + ‖x - x_{k+1}‖ ^ 2` without any external
orthogonality hypothesis. -/
theorem pcraigIter_exact_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b)
    (L : Matrix (Fin m) (Fin m) ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hα : ∀ i ≤ k, (pcraigIter A b L i).αHat ≠ 0) :
    ‖x - (pcraigIter A b L ℓ).x‖ ^ 2 =
      pcraigEstimate A b L ℓ k + ‖x - (pcraigIter A b L (k + 1)).x‖ ^ 2 := by
  let AHat := L⁻¹ * A
  let bHat := L⁻¹.toEuclideanLin b
  have hxHat : AHat.toEuclideanLin x = bHat := by
    dsimp only [AHat, bHat]; rw [toEuclideanLin_mul_apply, hx]
  have htel := craigIter_exact_hestenes_stiefel_telescoping AHat hxHat hℓk
    (fun i hi ↦ by
      rw [← (pcraigIter_eq_craigIter_hat A b L i).2.2.2.2.1]; exact hα i hi)
  have hest : pcraigEstimate A b L ℓ k = craigEstimate AHat bHat ℓ k := by
    rw [pcraigEstimate_def, craigEstimate_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(pcraigIter_eq_craigIter_hat A b L (j + 1)).2.2.2.1]
  rw [(pcraigIter_eq_craigIter_hat A b L ℓ).1,
    (pcraigIter_eq_craigIter_hat A b L (k + 1)).1, hest]
  exact htel

end PreconditionedCRAIG

end Papers.arxiv_2305_02044
