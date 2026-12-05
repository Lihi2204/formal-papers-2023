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

public import Papers.arxiv_2305_02044.LSQR
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.Finset.Interval

/-!
# Error Identity, Unconditional `lsqrIter` Bridge, and Errata for LSQR

This module formalizes the local-orthogonality error theory for LSQR (`\label{thm:LSQR}`,
`\label{eq:HSlsqr}`, `\label{eq:sknorm2}`) from Section 2.3 (`\label{sec:LSQR_deriveLB}`) and
Section 6 of Papež and Tichý (`arXiv:2305.02044v1`), together with an unconditional bridge from
`lsqrIter` to Lemma 1 and Theorem 1 and compiling counterexamples to the two LSQR sign misprints:

1. **Local orthogonality and Theorem 1 (`lsqrLocalOrthog`, `lsqr_error_sq_sub`,
   `lsqr_error_sq_sub_one`, `lsqr_hestenes_stiefel_sum`, `lsqrLocalOrthog_eq_neg_inner_div`)**:
   the repaired single-step identity
   `‖A (x - x_{k-1})‖² - ‖A (x - x_k)‖² = φ_k² (1 - ℓ_{k-1}^{(w)} - ℓ_k^{(w)})`, exact-arithmetic
   Hestenes–Stiefel telescoping, and the CGLS–LSQR local orthogonality ratio equivalence.
2. **Unconditional `lsqrIter` matrix bridge (`lsqrVMat`, `lsqrUMat`, `lsqrWMat`, `lsqrBackSub`,
   `lsqrIter_mul_V_eq`, `lsqrIter_transpose_mul_U_eq`, `lsqrIter_exists_upperBidiag_sol`)**:
   proving directly from `lsqrIter` that the generated vectors satisfy the Golub–Kahan bidiagonal
   relations and `x_k = V_k y_k` via `V_k = W_k M_k` and backward substitution on `R_k y_k = f_k`.
3. **Unconditional `lsqrIter` Lemma 1 and Theorem 1 (`lsqrIter_transpose_toEuclideanLin_residual`,
   `lsqrIter_error_sq_sub`, `lsqrIter_hestenes_stiefel_telescoping`,
   `lsqrEstimate_le_norm_toEuclideanLin_sub_sq`, `lsqrIter_rel_energy_error_eq`)**:
   proving both the finite-precision local-orthogonality expansion and exact-arithmetic
   telescoping directly on `lsqrIter` using only non-breakdown (`α ≠ 0`, `ρ ≠ 0`) and local
   orthogonality (for telescoping), with zero smuggled step/residual/norm hypotheses.
4. **Compiling LSQR errata counterexamples (`exists_lsqr_plus_sign_breaks_lemma1`,
   `exists_thm1_plus_sign_counterexample`)**: explicit `2 × 2` rational-norm witnesses refuting the
   misprinted `+` signs in `alg:LSQR` (line 321) and `thm:LSQR` (lines 528 and 564).

## Source correspondence

* `main.tex`:
  - Section 2.3 (`\label{eq:localterms}`, `\label{thm:LSQR}`, `\label{eq:sknorm1}`,
    `\label{eq:sknorm2}`, `\label{eq:HSlsqr}`, `lines 517–628`): `lsqrLocalOrthog`,
    `lsqr_neg_theta_mul_phi_div_eq_one`, `lsqr_beta_mul_alpha_div_eq_one`, `lsqr_error_sq_sub`,
    `lsqr_error_sq_sub_one`, `lsqr_hestenes_stiefel_sum`, `lsqrLocalOrthog_eq_neg_inner_div`,
    `lsqrEstimate`, `lsqrIterLocalOrthog`, `lsqrIter_transpose_toEuclideanLin_residual`,
    `lsqrIter_error_sq_sub`, `lsqrIter_hestenes_stiefel_telescoping`,
    `lsqrEstimate_le_norm_toEuclideanLin_sub_sq`.
  - Section 6 (`line 1609`): `lsqrIter_hestenes_stiefel_zero_init`,
    `lsqrIter_rel_energy_error_eq`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_02044

/-! ### 1. Local orthogonality, repaired Theorem 1 (`\label{thm:LSQR}`), and CGLS relation -/

section LocalOrthogonality

/-- Local orthogonality term `ℓ_k^{(w)} = (θ_{k+1} / ρ_k) * ⟪v_{k+1}, w_k⟫_ℝ`
(`\label{eq:localterms}`). -/
noncomputable def lsqrLocalOrthog {n : ℕ} (θNext ρ : ℝ)
    (vNext w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (θNext / ρ) * inner ℝ vNext w

/-- Definitional formula for `lsqrLocalOrthog`. -/
theorem lsqrLocalOrthog_def {n : ℕ} (θNext ρ : ℝ) (vNext w : EuclideanSpace ℝ (Fin n)) :
    lsqrLocalOrthog θNext ρ vNext w = (θNext / ρ) * inner ℝ vNext w := by
  rw [lsqrLocalOrthog]

/-- Simplification rule for `lsqrLocalOrthog`. -/
@[simp, grind =]
theorem lsqrLocalOrthog_apply {n : ℕ} (θNext ρ : ℝ) (vNext w : EuclideanSpace ℝ (Fin n)) :
    lsqrLocalOrthog θNext ρ vNext w = (θNext / ρ) * inner ℝ vNext w := by
  rw [lsqrLocalOrthog]

/-- Scalar product identity `-(θ_k φ_{k-1}) = ρ_k φ_k` (`\label{eq:sknorm1}`) without assuming
`φ_k ≠ 0`. -/
theorem lsqr_neg_theta_mul_phi_eq (ρBarPrev βCurr αCurr φBarPrev βNext : ℝ)
    (hρ : lsqrRho (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext ≠ 0) :
    -(lsqrThetaNext ρBarPrev βCurr αCurr * lsqrPhi ρBarPrev βCurr φBarPrev) =
      lsqrRho (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext *
        lsqrPhi (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext
          (lsqrPhiBarNext ρBarPrev βCurr φBarPrev) := by
  have hnum : -(lsqrThetaNext ρBarPrev βCurr αCurr * lsqrPhi ρBarPrev βCurr φBarPrev) =
      lsqrRhoBarNext ρBarPrev βCurr αCurr * lsqrPhiBarNext ρBarPrev βCurr φBarPrev := by
    rw [lsqrThetaNext_apply, lsqrPhi_apply, lsqrRhoBarNext_apply, lsqrPhiBarNext_apply]
    ring
  have hden : lsqrRho (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext *
      lsqrPhi (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext
        (lsqrPhiBarNext ρBarPrev βCurr φBarPrev) =
      lsqrRhoBarNext ρBarPrev βCurr αCurr * lsqrPhiBarNext ρBarPrev βCurr φBarPrev := by
    rw [lsqrPhi_apply, lsqrCos_apply]
    field_simp [hρ]
  rw [hnum, hden]

/-- Scalar identity `-(θ_k φ_{k-1}) / (ρ_k φ_k) = 1` (`\label{eq:sknorm1}`, line 549). -/
theorem lsqr_neg_theta_mul_phi_div_eq_one (ρBarPrev βCurr αCurr φBarPrev βNext : ℝ)
    (hρ : lsqrRho (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext ≠ 0)
    (hφ : lsqrPhi (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext
      (lsqrPhiBarNext ρBarPrev βCurr φBarPrev) ≠ 0) :
    -(lsqrThetaNext ρBarPrev βCurr αCurr * lsqrPhi ρBarPrev βCurr φBarPrev) /
      (lsqrRho (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext *
        lsqrPhi (lsqrRhoBarNext ρBarPrev βCurr αCurr) βNext
          (lsqrPhiBarNext ρBarPrev βCurr φBarPrev)) = 1 := by
  rw [lsqr_neg_theta_mul_phi_eq ρBarPrev βCurr αCurr φBarPrev βNext hρ,
    div_self (mul_ne_zero hρ hφ)]

/-- Base-case scalar product identity `β₁ α₁ = ρ₁ φ₁` for step `k = 1` (`ρ̄₁ = α₁`,
`φ̄₁ = β₁`) without assuming `φ₁ ≠ 0`. -/
theorem lsqr_beta_mul_alpha_eq (α₁ β₁ β₂ : ℝ) (hρ : lsqrRho α₁ β₂ ≠ 0) :
    β₁ * α₁ = lsqrRho α₁ β₂ * lsqrPhi α₁ β₂ β₁ := by
  rw [lsqrPhi_apply, lsqrCos_apply]
  field_simp [hρ]

/-- Base-case scalar identity `(β₁ α₁) / (ρ₁ φ₁) = 1` for step `k = 1` (`ρ̄₁ = α₁`, `φ̄₁ = β₁`). -/
theorem lsqr_beta_mul_alpha_div_eq_one (α₁ β₁ β₂ : ℝ)
    (hρ : lsqrRho α₁ β₂ ≠ 0) (hφ : lsqrPhi α₁ β₂ β₁ ≠ 0) :
    (β₁ * α₁) / (lsqrRho α₁ β₂ * lsqrPhi α₁ β₂ β₁) = 1 := by
  rw [lsqr_beta_mul_alpha_eq α₁ β₁ β₂ hρ, div_self (mul_ne_zero hρ hφ)]

private theorem norm_toEuclideanLin_sub_sq_sub {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x xPrev xCurr : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin (x - xPrev)‖ ^ 2 - ‖A.toEuclideanLin (x - xCurr)‖ ^ 2 =
      inner ℝ (xCurr - xPrev) (Aᵀ.toEuclideanLin (A.toEuclideanLin (x - xPrev))) +
        inner ℝ (xCurr - xPrev) (Aᵀ.toEuclideanLin (A.toEuclideanLin (x - xCurr))) := by
  let u := A.toEuclideanLin (x - xPrev)
  let v := A.toEuclideanLin (x - xCurr)
  have huv : u - v = A.toEuclideanLin (xCurr - xPrev) := by
    dsimp [u, v]
    rw [← map_sub]
    congr 1
    abel
  have hsq : ‖u‖ ^ 2 - ‖v‖ ^ 2 = inner ℝ (u - v) (u + v) := by
    rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm v u]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hsq, huv, inner_add_right,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]

private theorem transpose_toEuclideanLin_self_sub_eq_residual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x z : EuclideanSpace ℝ (Fin n)) (hx : (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp) :
    Aᵀ.toEuclideanLin (A.toEuclideanLin (x - z)) =
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin z) := by
  apply WithLp.ofLp_injective 2
  have h1 : (Aᵀ.toEuclideanLin (A.toEuclideanLin (x - z))).ofLp =
      (Aᵀ * A) *ᵥ x.ofLp - Aᵀ *ᵥ (A *ᵥ z.ofLp) := by
    rw [map_sub, map_sub]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have h2 : (Aᵀ.toEuclideanLin (b - A.toEuclideanLin z)).ofLp =
      Aᵀ *ᵥ b.ofLp - Aᵀ *ᵥ (A *ᵥ z.ofLp) := by
    rw [map_sub]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h1, h2, hx]

private theorem lsqr_error_sq_sub_of_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x xPrev xCurr vCurr vNext wPrev wCurr : EuclideanSpace ℝ (Fin n))
    (θCurr θNext ρPrev ρCurr φPrev φCurr : ℝ)
    (hx : (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp)
    (hv : ‖vCurr‖ = 1)
    (hxStep : xCurr - xPrev = (φCurr / ρCurr) • wCurr)
    (hwStep : wCurr = vCurr - (θCurr / ρPrev) • wPrev)
    (hresPrev : Aᵀ.toEuclideanLin (b - A.toEuclideanLin xPrev) = -(θCurr * φPrev) • vCurr)
    (hresCurr : Aᵀ.toEuclideanLin (b - A.toEuclideanLin xCurr) = -(θNext * φCurr) • vNext)
    (hρ : ρCurr ≠ 0)
    (hrel : -(θCurr * φPrev) = ρCurr * φCurr) :
    ‖A.toEuclideanLin (x - xPrev)‖ ^ 2 - ‖A.toEuclideanLin (x - xCurr)‖ ^ 2 =
      φCurr ^ 2 * (1 - lsqrLocalOrthog θCurr ρPrev vCurr wPrev -
        lsqrLocalOrthog θNext ρCurr vNext wCurr) := by
  rw [norm_toEuclideanLin_sub_sq_sub A x xPrev xCurr,
    transpose_toEuclideanLin_self_sub_eq_residual A b x xPrev hx,
    transpose_toEuclideanLin_self_sub_eq_residual A b x xCurr hx,
    hxStep, hresPrev, hresCurr,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hvw : inner ℝ wCurr vCurr = 1 - lsqrLocalOrthog θCurr ρPrev vCurr wPrev := by
    rw [real_inner_comm, hwStep, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, lsqrLocalOrthog_apply]
  have h1 : (φCurr / ρCurr) * (-(θCurr * φPrev) * inner ℝ wCurr vCurr) =
      φCurr ^ 2 * (1 - lsqrLocalOrthog θCurr ρPrev vCurr wPrev) := by
    rw [hvw, hrel]
    field_simp [hρ]
  have h2 : (φCurr / ρCurr) * (-(θNext * φCurr) * inner ℝ wCurr vNext) =
      -(φCurr ^ 2 * lsqrLocalOrthog θNext ρCurr vNext wCurr) := by
    rw [lsqrLocalOrthog_apply, real_inner_comm wCurr vNext]
    field_simp [hρ]
  rw [h1, h2]
  ring

/-- **Repaired Theorem 1 (`\label{thm:LSQR}`, lines 525–566)** without global orthogonality
assumptions: using the corrected direction recurrence `w_k = v_k - (θ_k / ρ_{k-1}) w_{k-1}`,
any least-squares normal-equation solution `x` satisfies
`‖x - x_{k-1}‖²_{Aᵀ A} - ‖x - x_k‖²_{Aᵀ A} = φ_k² (1 - ℓ_{k-1}^{(w)} - ℓ_k^{(w)})`. -/
theorem lsqr_error_sq_sub {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x xPrev xCurr vCurr vNext wPrev wCurr : EuclideanSpace ℝ (Fin n))
    (θCurr θNext ρPrev ρCurr φPrev φCurr : ℝ)
    (hx : (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp)
    (hv : ‖vCurr‖ = 1)
    (hxStep : xCurr - xPrev = (φCurr / ρCurr) • wCurr)
    (hwStep : wCurr = vCurr - (θCurr / ρPrev) • wPrev)
    (hresPrev : Aᵀ.toEuclideanLin (b - A.toEuclideanLin xPrev) = -(θCurr * φPrev) • vCurr)
    (hresCurr : Aᵀ.toEuclideanLin (b - A.toEuclideanLin xCurr) = -(θNext * φCurr) • vNext)
    (hρ : ρCurr ≠ 0) (hφ : φCurr ≠ 0)
    (hscalar : -(θCurr * φPrev) / (ρCurr * φCurr) = 1) :
    ‖A.toEuclideanLin (x - xPrev)‖ ^ 2 - ‖A.toEuclideanLin (x - xCurr)‖ ^ 2 =
      φCurr ^ 2 * (1 - lsqrLocalOrthog θCurr ρPrev vCurr wPrev -
        lsqrLocalOrthog θNext ρCurr vNext wCurr) :=
  lsqr_error_sq_sub_of_eq A b x xPrev xCurr vCurr vNext wPrev wCurr θCurr θNext ρPrev ρCurr
    φPrev φCurr hx hv hxStep hwStep hresPrev hresCurr hρ
    ((div_eq_one_iff_eq (mul_ne_zero hρ hφ)).mp hscalar)

private theorem lsqr_error_sq_sub_one_of_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x x₀ x₁ v₁ v₂ w₁ : EuclideanSpace ℝ (Fin n))
    (α₁ β₁ θ₂ ρ₁ φ₁ : ℝ)
    (hx : (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp)
    (hv : ‖v₁‖ = 1)
    (hw₁ : w₁ = v₁)
    (hx₁ : x₁ - x₀ = (φ₁ / ρ₁) • w₁)
    (hres₀ : Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀) = (β₁ * α₁) • v₁)
    (hres₁ : Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₁) = -(θ₂ * φ₁) • v₂)
    (hρ : ρ₁ ≠ 0)
    (hrel : β₁ * α₁ = ρ₁ * φ₁) :
    ‖A.toEuclideanLin (x - x₀)‖ ^ 2 - ‖A.toEuclideanLin (x - x₁)‖ ^ 2 =
      φ₁ ^ 2 * (1 - lsqrLocalOrthog θ₂ ρ₁ v₂ w₁) := by
  rw [norm_toEuclideanLin_sub_sq_sub A x x₀ x₁,
    transpose_toEuclideanLin_self_sub_eq_residual A b x x₀ hx,
    transpose_toEuclideanLin_self_sub_eq_residual A b x x₁ hx,
    hx₁, hres₀, hres₁, hw₁,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hv, one_pow, lsqrLocalOrthog_apply, real_inner_comm v₁ v₂]
  simp only [RCLike.conj_to_real]
  rw [hrel]
  field_simp [hρ]
  ring

/-- Base step `k = 1` of **Theorem 1 (`\label{thm:LSQR}`)**: with `x₀ = 0`, `w₁ = v₁`, `‖v₁‖ = 1`,
`Aᵀ b = (β₁ α₁) • v₁`, `x₁ - x₀ = (φ₁ / ρ₁) • w₁`, and `Aᵀ (b - A x₁) = -(θ₂ φ₁) • v₂`, we have
`‖x - x₀‖²_{Aᵀ A} - ‖x - x₁‖²_{Aᵀ A} = φ₁² (1 - ℓ₁^{(w)})`. -/
theorem lsqr_error_sq_sub_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x x₀ x₁ v₁ v₂ w₁ : EuclideanSpace ℝ (Fin n))
    (α₁ β₁ θ₂ ρ₁ φ₁ : ℝ)
    (hx : (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp)
    (hv : ‖v₁‖ = 1)
    (hw₁ : w₁ = v₁)
    (hx₁ : x₁ - x₀ = (φ₁ / ρ₁) • w₁)
    (hres₀ : Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀) = (β₁ * α₁) • v₁)
    (hres₁ : Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₁) = -(θ₂ * φ₁) • v₂)
    (hρ : ρ₁ ≠ 0) (hφ : φ₁ ≠ 0)
    (hscalar : (β₁ * α₁) / (ρ₁ * φ₁) = 1) :
    ‖A.toEuclideanLin (x - x₀)‖ ^ 2 - ‖A.toEuclideanLin (x - x₁)‖ ^ 2 =
      φ₁ ^ 2 * (1 - lsqrLocalOrthog θ₂ ρ₁ v₂ w₁) :=
  lsqr_error_sq_sub_one_of_eq A b x x₀ x₁ v₁ v₂ w₁ α₁ β₁ θ₂ ρ₁ φ₁ hx hv hw₁ hx₁ hres₀ hres₁
    hρ ((div_eq_one_iff_eq (mul_ne_zero hρ hφ)).mp hscalar)

/-- Exact-arithmetic Hestenes–Stiefel telescoping (`\label{eq:HSlsqr}`, line 621):
when `ℓ_j^{(w)} = 0` and the single-step error reduction holds for `j ∈ Finset.Icc ℓ k`,
`‖A (x - x_ℓ)‖² = ∑_{j=ℓ}^k φ_{j+1}² + ‖A (x - x_{k+1})‖²`. -/
theorem lsqr_hestenes_stiefel_sum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (φSeq ℓSeq : ℕ → ℝ)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hstep : ∀ j ∈ Finset.Icc ℓ k,
      ‖A.toEuclideanLin (x - xSeq j)‖ ^ 2 - ‖A.toEuclideanLin (x - xSeq (j + 1))‖ ^ 2 =
        φSeq (j + 1) ^ 2 * (1 - ℓSeq j - ℓSeq (j + 1)))
    (horth : ∀ j ∈ Finset.Icc ℓ (k + 1), ℓSeq j = 0) :
    ‖A.toEuclideanLin (x - xSeq ℓ)‖ ^ 2 =
      (∑ j ∈ Finset.Icc ℓ k, φSeq (j + 1) ^ 2) + ‖A.toEuclideanLin (x - xSeq (k + 1))‖ ^ 2 := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.eq_zero_of_le_zero hℓk
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hs := hstep 0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    have h0 := horth 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le 1⟩)
    have h1 := horth 1 (Finset.mem_Icc.mpr ⟨Nat.zero_le 1, le_rfl⟩)
    rw [h0, h1] at hs
    linarith
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · simp only [Finset.Icc_self, Finset.sum_singleton]
      have hs := hstep (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      have h0 := horth (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_succ _⟩)
      have h1 := horth (k + 2) (Finset.mem_Icc.mpr ⟨Nat.le_succ _, le_rfl⟩)
      rw [h0, h1] at hs
      linarith
    · have hle : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hle)]
      have ih' := ih hle
        (fun j hj ↦ hstep j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩))
        (fun j hj ↦ horth j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩))
      have hs := hstep (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hle, le_rfl⟩)
      have h0 := horth (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hle, Nat.le_succ _⟩)
      have h1 := horth (k + 2) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le (Nat.le_succ_of_le hle),
        le_rfl⟩)
      rw [h0, h1] at hs
      linarith

/-- CGLS–LSQR local orthogonality equivalence (`\label{eq:sknorm2}`, lines 587–592):
when `s_{k-1} = -(θ_k φ_{k-1}) • v_k`, `s_k = -(θ_{k+1} φ_k) • v_{k+1}`, `γ_{k-1} = ρ_k⁻¹ ^ 2`,
`γ_{k-1} • p_{k-1} = (φ_k / ρ_k) • w_k`, `‖v_k‖ = 1`, and `-(θ_k φ_{k-1}) / (ρ_k φ_k) = 1`, we have
`‖s_{k-1}‖ ^ 2 = θ_k ^ 2 * φ_{k-1} ^ 2` and `ℓ_k^{(w)} = -⟪s_k, p_{k-1}⟫_ℝ / ‖s_{k-1}‖ ^ 2`. -/
theorem lsqrLocalOrthog_eq_neg_inner_div {n : ℕ}
    (vCurr vNext wCurr sPrev sCurr pPrev : EuclideanSpace ℝ (Fin n))
    (θCurr θNext ρCurr φPrev φCurr γPrev : ℝ)
    (hv : ‖vCurr‖ = 1)
    (hsPrev : sPrev = -(θCurr * φPrev) • vCurr)
    (hsCurr : sCurr = -(θNext * φCurr) • vNext)
    (hγ : γPrev = ρCurr⁻¹ ^ 2)
    (hp : γPrev • pPrev = (φCurr / ρCurr) • wCurr)
    (hρ : ρCurr ≠ 0) (hθ : θCurr ≠ 0) (hφPrev : φPrev ≠ 0)
    (hscalar : -(θCurr * φPrev) / (ρCurr * φCurr) = 1) :
    ‖sPrev‖ ^ 2 = θCurr ^ 2 * φPrev ^ 2 ∧
      lsqrLocalOrthog θNext ρCurr vNext wCurr = -inner ℝ sCurr pPrev / ‖sPrev‖ ^ 2 := by
  have hsNorm : ‖sPrev‖ ^ 2 = θCurr ^ 2 * φPrev ^ 2 := by
    rw [hsPrev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one]
    ring
  have hp_eq : pPrev = (ρCurr * φCurr) • wCurr := by
    calc pPrev = (ρCurr ^ 2 * (ρCurr ^ 2)⁻¹) • pPrev := by
          rw [mul_inv_cancel₀ (pow_ne_zero 2 hρ), one_smul]
      _ = ρCurr ^ 2 • (γPrev • pPrev) := by rw [hγ, inv_pow, smul_smul]
      _ = ρCurr ^ 2 • ((φCurr / ρCurr) • wCurr) := by rw [hp]
      _ = (ρCurr * φCurr) • wCurr := by
          rw [smul_smul]
          congr 1
          field_simp [hρ]
  have hrel : -(θCurr * φPrev) = ρCurr * φCurr := by
    have hφCurr : φCurr ≠ 0 := by
      intro h0
      rw [h0, mul_zero, div_zero] at hscalar
      norm_num at hscalar
    exact (div_eq_one_iff_eq (mul_ne_zero hρ hφCurr)).mp hscalar
  have hsq_eq : (ρCurr * φCurr) ^ 2 = ‖sPrev‖ ^ 2 := by
    rw [← hrel, hsNorm]
    ring
  have hsNe : ‖sPrev‖ ^ 2 ≠ 0 := by
    rw [hsNorm]
    exact mul_ne_zero (pow_ne_zero 2 hθ) (pow_ne_zero 2 hφPrev)
  refine ⟨hsNorm, ?_⟩
  rw [lsqrLocalOrthog_apply, hsCurr, hp_eq, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hnum : -(-(θNext * φCurr) * ((ρCurr * φCurr) * inner ℝ vNext wCurr)) =
      ((θNext / ρCurr) * inner ℝ vNext wCurr) * (ρCurr * φCurr) ^ 2 := by
    field_simp [hρ]
  rw [hnum, hsq_eq, mul_div_cancel_right₀ _ hsNe]

end LocalOrthogonality

/-! ### 2. Unconditional `lsqrIter` matrix and back-substitution bridge -/

section IterBridge

/-- The LSQR Hestenes–Stiefel lower-bound estimator
`Δ^{LSQR}_{ℓ:k} = ∑_{j=ℓ}^k φ_{j+1}^2` (`\label{eq:HSlsqr}`, line 626). -/
noncomputable def lsqrEstimate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ k,
    lsqrPhi (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar ^ 2

/-- Definitional formula for `lsqrEstimate`. -/
theorem lsqrEstimate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) :
    lsqrEstimate A b ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      lsqrPhi (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar ^ 2 := by
  rw [lsqrEstimate]

/-- Simplification rule for `lsqrEstimate`. -/
@[simp, grind =]
theorem lsqrEstimate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) :
    lsqrEstimate A b ℓ k = ∑ j ∈ Finset.Icc ℓ k,
      lsqrPhi (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar ^ 2 := by
  rw [lsqrEstimate]

/-- Nonnegativity of `lsqrEstimate`. -/
theorem lsqrEstimate_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ℓ k : ℕ) : 0 ≤ lsqrEstimate A b ℓ k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Local orthogonality sequence `ℓ_j^{(w)}` along `lsqrIter A b`: `0` at `j = 0`, and
`(θ_{j+1} / ρ_j) ⟪v_{j+1}, w_j⟫_ℝ` at `j + 1`. -/
noncomputable def lsqrIterLocalOrthog {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    let st := lsqrIter A b j
    let stNext := lsqrIter A b (j + 1)
    lsqrLocalOrthog (lsqrThetaNext st.ρBar stNext.β stNext.α)
      (lsqrRho st.ρBar stNext.β) stNext.v st.w

/-- Definitional characterization of `lsqrIterLocalOrthog`. -/
theorem lsqrIterLocalOrthog_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    lsqrIterLocalOrthog A b 0 = 0 ∧
      ∀ j : ℕ, lsqrIterLocalOrthog A b (j + 1) =
        let st := lsqrIter A b j
        let stNext := lsqrIter A b (j + 1)
        lsqrLocalOrthog (lsqrThetaNext st.ρBar stNext.β stNext.α)
          (lsqrRho st.ρBar stNext.β) stNext.v st.w := by
  rw [lsqrIterLocalOrthog]
  exact ⟨rfl, fun j ↦ by rw [lsqrIterLocalOrthog]⟩

/-- Base case `j = 0` of `lsqrIterLocalOrthog`. -/
@[simp, grind =]
theorem lsqrIterLocalOrthog_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : lsqrIterLocalOrthog A b 0 = 0 := by
  rw [lsqrIterLocalOrthog]

/-- Step case `j + 1` of `lsqrIterLocalOrthog`. -/
@[simp, grind =]
theorem lsqrIterLocalOrthog_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    lsqrIterLocalOrthog A b (j + 1) =
      let st := lsqrIter A b j
      let stNext := lsqrIter A b (j + 1)
      lsqrLocalOrthog (lsqrThetaNext st.ρBar stNext.β stNext.α)
        (lsqrRho st.ρBar stNext.β) stNext.v st.w := by
  rw [lsqrIterLocalOrthog]

private theorem lsqrIter_rhoBar_and_phiBar_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    (lsqrIter A b j).ρBar =
        lsqrRhoBarSeq (fun t ↦ (lsqrIter A b t).α) (fun t ↦ (lsqrIter A b t).β) j ∧
      (lsqrIter A b j).φBar =
        lsqrPhiBarSeq (fun t ↦ (lsqrIter A b t).α) (fun t ↦ (lsqrIter A b t).β) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨ihρ, ihφ⟩ := ih
    rw [lsqrRhoBarSeq_succ, lsqrPhiBarSeq_succ, ← ihρ, ← ihφ]
    refine ⟨?_, ?_⟩
    · rw [lsqrIter_succ, lsqrStep_ρBar]
    · rw [lsqrIter_succ, lsqrStep_φBar]

/-- Exact match between `(lsqrIter A b j).ρBar` and `lsqrRhoBarSeq`. -/
theorem lsqrIter_rhoBar_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    (lsqrIter A b j).ρBar =
      lsqrRhoBarSeq (fun t ↦ (lsqrIter A b t).α) (fun t ↦ (lsqrIter A b t).β) j :=
  (lsqrIter_rhoBar_and_phiBar_eq A b j).1

/-- Exact match between `(lsqrIter A b j).φBar` and `lsqrPhiBarSeq`. -/
theorem lsqrIter_phiBar_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    (lsqrIter A b j).φBar =
      lsqrPhiBarSeq (fun t ↦ (lsqrIter A b t).α) (fun t ↦ (lsqrIter A b t).β) j :=
  (lsqrIter_rhoBar_and_phiBar_eq A b j).2

/-- Matrix `V_k ∈ ℝ^{n × k}` whose columns are the right Golub–Kahan vectors
`(lsqrIter A b j).v` (`j < k`). -/
noncomputable def lsqrVMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun r j ↦ (lsqrIter A b j).v r

/-- Definitional formula for `lsqrVMat`. -/
theorem lsqrVMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    lsqrVMat A b k = Matrix.of fun (r : Fin n) (j : Fin k) ↦ (lsqrIter A b j).v r := by
  rw [lsqrVMat]

/-- Entrywise formula for `lsqrVMat`. -/
@[simp, grind =]
theorem lsqrVMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) (r : Fin n) (j : Fin k) :
    lsqrVMat A b k r j = (lsqrIter A b j).v r := by
  rw [lsqrVMat, Matrix.of_apply]

/-- Matrix `U_{k+1} ∈ ℝ^{m × (k+1)}` whose columns are the left Golub–Kahan vectors
`(lsqrIter A b j).u` (`j ≤ k`). -/
noncomputable def lsqrUMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) : Matrix (Fin m) (Fin (k + 1)) ℝ :=
  Matrix.of fun r j ↦ (lsqrIter A b j).u r

/-- Definitional formula for `lsqrUMat`. -/
theorem lsqrUMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    lsqrUMat A b k = Matrix.of fun (r : Fin m) (j : Fin (k + 1)) ↦ (lsqrIter A b j).u r := by
  rw [lsqrUMat]

/-- Entrywise formula for `lsqrUMat`. -/
@[simp, grind =]
theorem lsqrUMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) (r : Fin m) (j : Fin (k + 1)) :
    lsqrUMat A b k r j = (lsqrIter A b j).u r := by
  rw [lsqrUMat, Matrix.of_apply]

/-- Matrix `W_k ∈ ℝ^{n × k}` whose columns are the LSQR search directions `(lsqrIter A b j).w`
(`j < k`). -/
noncomputable def lsqrWMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun r j ↦ (lsqrIter A b j).w r

/-- Definitional formula for `lsqrWMat`. -/
theorem lsqrWMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    lsqrWMat A b k = Matrix.of fun (r : Fin n) (j : Fin k) ↦ (lsqrIter A b j).w r := by
  rw [lsqrWMat]

/-- Entrywise formula for `lsqrWMat`. -/
@[simp, grind =]
theorem lsqrWMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) (r : Fin n) (j : Fin k) :
    lsqrWMat A b k r j = (lsqrIter A b j).w r := by
  rw [lsqrWMat, Matrix.of_apply]

/-- Initial column normalization along `lsqrIter`: `β₁ • (lsqrUMat A b k).col 0 = b.ofLp`. -/
theorem lsqrIter_beta_smul_col_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (lsqrIter A b 0).β • (lsqrUMat A b k).col 0 = b.ofLp := by
  ext r
  have h0 : ((lsqrIter A b 0).β • (lsqrIter A b 0).u) r = b r :=
    congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v r) (lsqrIter_beta_smul_u_zero A b)
  simpa [Matrix.col_apply] using h0

/-- Unconditional Golub–Kahan left bidiagonal relation `A * V_k = U_{k+1} * B_k` along
`lsqrIter A b`. -/
theorem lsqrIter_mul_V_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    A * lsqrVMat A b k =
      lsqrUMat A b k * lsqrBidiagMat (fun i : Fin k ↦ (lsqrIter A b i).α)
        (fun i : Fin k ↦ (lsqrIter A b (i + 1)).β) := by
  ext r c
  let Bk := lsqrBidiagMat (fun i : Fin k ↦ (lsqrIter A b i).α)
    (fun i : Fin k ↦ (lsqrIter A b (i + 1)).β)
  have hLHS : (A * lsqrVMat A b k) r c = (A.toEuclideanLin (lsqrIter A b c).v) r := by
    rw [Matrix.mul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hne : c.castSucc ≠ c.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  have hpair : (Finset.univ : Finset (Fin (k + 1))).filter
      (fun j : Fin (k + 1) ↦ j = c.castSucc ∨ j = c.succ) = {c.castSucc, c.succ} := by
    ext j; simp
  have hRHS : (lsqrUMat A b k * Bk) r c =
      (lsqrIter A b c).u r * (lsqrIter A b c).α +
        (lsqrIter A b (c + 1)).u r * (lsqrIter A b (c + 1)).β := by
    rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne
      (p := fun j : Fin (k + 1) ↦ j = c.castSucc ∨ j = c.succ)
      (fun j _ hj ↦ by
        by_contra hnot
        simp only [not_or] at hnot
        apply hj
        have h1 : (j : ℕ) ≠ (c : ℕ) := fun h ↦ hnot.1 (Fin.ext h)
        have h2 : (j : ℕ) ≠ (c : ℕ) + 1 := fun h ↦ hnot.2 (Fin.ext h)
        dsimp only [Bk]
        rw [lsqrBidiagMat_apply_of_ne _ _ ⟨h1, h2⟩, mul_zero]),
      hpair, Finset.sum_pair hne]
    simp [Bk]
  have hstep : (lsqrIter A b (c + 1)).β • (lsqrIter A b (c + 1)).u =
      A.toEuclideanLin (lsqrIter A b c).v - (lsqrIter A b c).α • (lsqrIter A b c).u :=
    lsqrIter_beta_smul_u_succ A b c
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v r) hstep
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  rw [hLHS, hRHS]
  linarith

/-- Unconditional Golub–Kahan right bidiagonal relation
`Aᵀ * U_{k+1} = V_k * B_kᵀ + α_{k+1} v_{k+1} e_{k+1}ᵀ` along `lsqrIter A b`. -/
theorem lsqrIter_transpose_mul_U_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Aᵀ * lsqrUMat A b k =
      lsqrVMat A b k * (lsqrBidiagMat (fun i : Fin k ↦ (lsqrIter A b i).α)
        (fun i : Fin k ↦ (lsqrIter A b (i + 1)).β))ᵀ +
      (lsqrIter A b k).α • Matrix.vecMulVec ((lsqrIter A b k).v).ofLp
        (Pi.single (Fin.last k) 1) := by
  ext r c
  let Bk := lsqrBidiagMat (fun i : Fin k ↦ (lsqrIter A b i).α)
    (fun i : Fin k ↦ (lsqrIter A b (i + 1)).β)
  have hLHS : (Aᵀ * lsqrUMat A b k) r c = (Aᵀ.toEuclideanLin (lsqrIter A b c).u) r := by
    rw [Matrix.mul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hLHS]
  by_cases hc0 : (c : ℕ) = 0
  · have hc_eq : c = 0 := Fin.ext hc0
    subst hc_eq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r)
      (lsqrIter_alpha_smul_v_zero A b)
    simp only [PiLp.smul_apply, smul_eq_mul] at h0
    cases k with
    | zero =>
      have hsum : (lsqrVMat A b 0 * (lsqrBidiagMat (fun i : Fin 0 ↦ (lsqrIter A b i).α)
          (fun i : Fin 0 ↦ (lsqrIter A b (i + 1)).β))ᵀ) r 0 = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
      rw [hsum]
      simp only [zero_add, Fin.val_zero, Fin.last_zero, Pi.single_eq_same, mul_one]
      rw [← h0]
    | succ k' =>
      have hne : (0 : Fin (k' + 2)) ≠ Fin.last (k' + 1) := by
        intro h
        have := congrArg Fin.val h
        simp at this
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k' + 1))
        (fun j _ hj ↦ by
          have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
          rw [Matrix.transpose_apply, lsqrBidiagMat_apply_of_ne _ _ ⟨by simp [hj0.symm],
            by simp⟩, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [lsqrVMat_apply, Fin.val_zero, Matrix.transpose_apply, Pi.single_eq_of_ne hne,
        mul_zero, add_zero]
      have hcast : (0 : Fin (k' + 2)) = (0 : Fin (k' + 1)).castSucc := rfl
      rw [hcast, lsqrBidiagMat_apply_castSucc, Fin.val_zero, ← h0, mul_comm]
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (c : ℕ) = t + 1 := ⟨(c : ℕ) - 1, by omega⟩
    have htc : t < k := by have := c.2; omega
    let jPrev : Fin k := ⟨t, htc⟩
    have hstep := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r)
      (lsqrIter_alpha_smul_v_succ A b t)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hstep
    by_cases hclast : c = Fin.last k
    · subst hclast
      have htk : t + 1 = k := by simpa using ht.symm
      rw [Matrix.mul_apply, Finset.sum_eq_single jPrev
        (fun j _ hj ↦ by
          have h1 : k ≠ (j : ℕ) := by have := j.2; omega
          have h2 : k ≠ (j : ℕ) + 1 := fun h ↦ hj (Fin.ext (by dsimp [jPrev]; omega))
          rw [Matrix.transpose_apply, lsqrBidiagMat_apply_of_ne _ _ ⟨by simpa, by simpa⟩,
            mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hsucc : Fin.last k = jPrev.succ := Fin.ext (by dsimp [jPrev]; omega)
      rw [lsqrVMat_apply, Matrix.transpose_apply, hsucc, lsqrBidiagMat_apply_succ,
        Pi.single_eq_same, mul_one]
      have hjv : (jPrev : ℕ) = t := rfl
      have hjsv : (jPrev.succ : ℕ) = k := by rw [Fin.val_succ, hjv, htk]
      rw [hjv, hjsv, ← htk]
      linarith [hstep]
    · have hlt : (c : ℕ) < k := by
        have := c.2
        have hne : (c : ℕ) ≠ k := fun h ↦ hclast (Fin.ext h)
        omega
      let jCurr : Fin k := ⟨t + 1, by omega⟩
      have hne_j : jPrev ≠ jCurr := by
        intro h
        have := congrArg Fin.val h
        dsimp [jPrev, jCurr] at this
        omega
      have hpair : (Finset.univ : Finset (Fin k)).filter
          (fun j : Fin k ↦ j = jPrev ∨ j = jCurr) = {jPrev, jCurr} := by
        ext j; simp
      rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne
        (p := fun j : Fin k ↦ j = jPrev ∨ j = jCurr)
        (fun j _ hj ↦ by
          by_contra hnot
          simp only [not_or] at hnot
          apply hj
          have h1 : (c : ℕ) ≠ (j : ℕ) := fun h ↦ hnot.2 (Fin.ext (by dsimp [jCurr]; omega))
          have h2 : (c : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hnot.1 (Fin.ext (by dsimp [jPrev]; omega))
          rw [Matrix.transpose_apply, lsqrBidiagMat_apply_of_ne _ _ ⟨h1, h2⟩, mul_zero]),
        hpair, Finset.sum_pair hne_j]
      have hsucc : c = jPrev.succ := Fin.ext (by dsimp [jPrev]; exact ht)
      have hcast : c = jCurr.castSucc := Fin.ext (by dsimp [jCurr]; exact ht)
      rw [lsqrVMat_apply, lsqrVMat_apply, Matrix.transpose_apply, Matrix.transpose_apply,
        Pi.single_eq_of_ne hclast, mul_zero, mul_zero, add_zero]
      conv_lhs => rw [ht]
      conv_rhs =>
        enter [1, 2]; rw [hsucc, lsqrBidiagMat_apply_succ]
      conv_rhs =>
        enter [2, 2]; rw [hcast, lsqrBidiagMat_apply_castSucc]
      dsimp only [jPrev, jCurr]
      linarith [hstep]

/-- Recursive auxiliary sequence for upper-bidiagonal backward substitution from the bottom row
`k - 1` up to `0`. -/
noncomputable def lsqrBackSubAux (ρ θ φ : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => φ (k - 1) / ρ (k - 1)
  | t + 1 =>
    let i := k - 1 - (t + 1)
    (φ i - θ i * lsqrBackSubAux ρ θ φ k t) / ρ i

/-- Base case `t = 0` of `lsqrBackSubAux`. -/
@[simp, grind =]
theorem lsqrBackSubAux_zero (ρ θ φ : ℕ → ℝ) (k : ℕ) :
    lsqrBackSubAux ρ θ φ k 0 = φ (k - 1) / ρ (k - 1) := by rw [lsqrBackSubAux]

/-- Step case `t + 1` of `lsqrBackSubAux`. -/
@[simp, grind =]
theorem lsqrBackSubAux_succ (ρ θ φ : ℕ → ℝ) (k t : ℕ) :
    lsqrBackSubAux ρ θ φ k (t + 1) =
      (φ (k - 1 - (t + 1)) - θ (k - 1 - (t + 1)) * lsqrBackSubAux ρ θ φ k t) /
        ρ (k - 1 - (t + 1)) := by
  rw [lsqrBackSubAux]

/-- Backward-substitution solution `y : Fin k → ℝ` of the upper-bidiagonal system
`Matrix.upperBidiag ρ θ *ᵥ y = φ`. -/
noncomputable def lsqrBackSub (ρ θ φ : ℕ → ℝ) (k : ℕ) (i : Fin k) : ℝ :=
  lsqrBackSubAux ρ θ φ k (k - 1 - i)

/-- Definitional formula for `lsqrBackSub`. -/
theorem lsqrBackSub_def (ρ θ φ : ℕ → ℝ) (k : ℕ) (i : Fin k) :
    lsqrBackSub ρ θ φ k i = lsqrBackSubAux ρ θ φ k (k - 1 - i) := by rw [lsqrBackSub]

/-- Entrywise formula for `lsqrBackSub`. -/
@[simp, grind =]
theorem lsqrBackSub_apply (ρ θ φ : ℕ → ℝ) (k : ℕ) (i : Fin k) :
    lsqrBackSub ρ θ φ k i = lsqrBackSubAux ρ θ φ k (k - 1 - i) := by rw [lsqrBackSub]

/-- Correctness of backward substitution: whenever `∀ j < k, ρ j ≠ 0`,
`Matrix.upperBidiag ρ θ *ᵥ lsqrBackSub ρ θ φ k = φ`. -/
theorem upperBidiag_mulVec_lsqrBackSub (ρ θ φ : ℕ → ℝ) (k : ℕ)
    (hρ : ∀ j < k, ρ j ≠ 0) :
    Matrix.upperBidiag (fun i : Fin k ↦ ρ i) (fun i : Fin (k - 1) ↦ θ i) *ᵥ
      lsqrBackSub ρ θ φ k = fun i : Fin k ↦ φ i := by
  ext i
  let R := Matrix.upperBidiag (fun i : Fin k ↦ ρ i) (fun i : Fin (k - 1) ↦ θ i)
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hlast : (i : ℕ) + 1 = k
  · rw [Finset.sum_eq_single i
      (fun j _ hj ↦ by
        have h1 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext h)
        have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by have := j.2; omega
        rw [Matrix.upperBidiag_apply_of_ne _ _ ⟨h1, h2⟩, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hidx : k - 1 - (i : ℕ) = 0 := by omega
    have hik : (i : ℕ) = k - 1 := by omega
    rw [Matrix.upperBidiag_apply_self, lsqrBackSub_apply, hidx, lsqrBackSubAux_zero, ← hik,
      mul_div_cancel₀ _ (hρ i i.2)]
  · have hlt : (i : ℕ) + 1 < k := by have := i.2; omega
    let iNext : Fin k := ⟨(i : ℕ) + 1, hlt⟩
    have hne : i ≠ iNext := by
      intro h
      have := congrArg Fin.val h
      dsimp [iNext] at this
      omega
    have hpair : (Finset.univ : Finset (Fin k)).filter
        (fun j : Fin k ↦ j = i ∨ j = iNext) = {i, iNext} := by
      ext j; simp
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin k ↦ j = i ∨ j = iNext)
      (fun j _ hj ↦ by
        by_contra hnot
        simp only [not_or] at hnot
        apply hj
        have h1 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hnot.1 (Fin.ext h)
        have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hnot.2 (Fin.ext (by dsimp [iNext]; exact h))
        rw [Matrix.upperBidiag_apply_of_ne _ _ ⟨h1, h2⟩, zero_mul]),
      hpair, Finset.sum_pair hne]
    have hdiff : k - 1 - (i : ℕ) = (k - 1 - ((i : ℕ) + 1)) + 1 := by omega
    have hback : k - 1 - ((k - 1 - ((i : ℕ) + 1)) + 1) = (i : ℕ) := by omega
    rw [Matrix.upperBidiag_apply_self,
      Matrix.upperBidiag_apply_of_eq_add_one _ _ (by dsimp [iNext]),
      lsqrBackSub_apply, lsqrBackSub_apply, hdiff, lsqrBackSubAux_succ, hback]
    dsimp only [iNext]
    have hρi : ρ i ≠ 0 := hρ i i.2
    field_simp [hρi]
    ring

/-- Factoring the search-direction recurrence (`lsqrStep_w` with corrected `-` sign) in matrix
form: `V_k = W_k * M_k`, where `M_k` is unit upper bidiagonal with superdiagonal
`θ_{j+2} / ρ_{j+1}`. -/
theorem lsqrVMat_eq_lsqrWMat_mul_upperBidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let αSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).α
    let βSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).β
    lsqrVMat A b k = lsqrWMat A b k *
      Matrix.upperBidiag (fun _ : Fin k ↦ 1)
        (fun j : Fin (k - 1) ↦ lsqrThetaSeq αSeq βSeq j / lsqrRhoSeq αSeq βSeq j) := by
  intro αSeq βSeq
  ext r c
  rw [Matrix.mul_apply]
  by_cases hc0 : (c : ℕ) = 0
  · have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2
    let c0 : Fin k := ⟨0, hk⟩
    have hc_eq : c = c0 := Fin.ext hc0
    subst hc_eq
    rw [Finset.sum_eq_single c0
      (fun j _ hj ↦ by
        have h1 : (0 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        have h2 : (0 : ℕ) ≠ (j : ℕ) + 1 := by omega
        rw [Matrix.upperBidiag_apply_of_ne _ _ ⟨h1, h2⟩, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [lsqrVMat_apply, lsqrWMat_apply, Matrix.upperBidiag_apply_self, mul_one]
    simp [c0]
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (c : ℕ) = t + 1 := ⟨(c : ℕ) - 1, by omega⟩
    have htc : t < k := by have := c.2; omega
    let jPrev : Fin k := ⟨t, htc⟩
    have hne : jPrev ≠ c := by
      intro h
      have := congrArg Fin.val h
      dsimp [jPrev] at this
      omega
    have hpair : (Finset.univ : Finset (Fin k)).filter
        (fun j : Fin k ↦ j = jPrev ∨ j = c) = {jPrev, c} := by
      ext j; simp
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin k ↦ j = jPrev ∨ j = c)
      (fun j _ hj ↦ by
        by_contra hnot
        simp only [not_or] at hnot
        apply hj
        have h1 : (c : ℕ) ≠ (j : ℕ) := fun h ↦ hnot.2 (Fin.ext h.symm)
        have h2 : (c : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hnot.1 (Fin.ext (by dsimp [jPrev]; omega))
        rw [Matrix.upperBidiag_apply_of_ne _ _ ⟨h1, h2⟩, mul_zero]),
      hpair, Finset.sum_pair hne]
    rw [lsqrVMat_apply, lsqrWMat_apply, lsqrWMat_apply,
      Matrix.upperBidiag_apply_of_eq_add_one _ _ ht, Matrix.upperBidiag_apply_self, mul_one]
    have hs : (lsqrIter A b (t + 1)).w = (lsqrIter A b (t + 1)).v -
        (lsqrThetaNext (lsqrIter A b t).ρBar (lsqrIter A b (t + 1)).β
          (lsqrIter A b (t + 1)).α /
          lsqrRho (lsqrIter A b t).ρBar (lsqrIter A b (t + 1)).β) •
        (lsqrIter A b t).w := by
      rw [lsqrIter_succ, lsqrStep_w]
    have hw := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) hs
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hw
    have hθ : lsqrThetaSeq αSeq βSeq t =
        lsqrThetaNext (lsqrIter A b t).ρBar (lsqrIter A b (t + 1)).β (lsqrIter A b (t + 1)).α := by
      rw [lsqrThetaSeq_apply, lsqrIter_rhoBar_eq]
    have hρ : lsqrRhoSeq αSeq βSeq t =
        lsqrRho (lsqrIter A b t).ρBar (lsqrIter A b (t + 1)).β := by
      rw [lsqrRhoSeq_apply, lsqrIter_rhoBar_eq]
    dsimp only [jPrev]
    rw [ht, hθ, hρ, hw]
    ring

/-- Unconditional iterate expansion `(lsqrIter A b k).x = W_k *ᵥ z_k` with
`z_j = φ_{j+1} / ρ_{j+1}`. -/
theorem lsqrIter_x_eq_lsqrWMat_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let αSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).α
    let βSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).β
    ((lsqrIter A b k).x).ofLp = lsqrWMat A b k *ᵥ
      (fun j : Fin k ↦ lsqrPhiSeq αSeq βSeq j / lsqrRhoSeq αSeq βSeq j) := by
  intro αSeq βSeq
  induction k with
  | zero =>
    ext r
    simp [Matrix.mulVec, dotProduct]
  | succ k ih =>
    ext r
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev : (∑ j : Fin k, lsqrWMat A b (k + 1) r j.castSucc *
        (lsqrPhiSeq αSeq βSeq j / lsqrRhoSeq αSeq βSeq j)) = ((lsqrIter A b k).x).ofLp r := by
      rw [ih, Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hlast : lsqrWMat A b (k + 1) r (Fin.last k) *
        (lsqrPhiSeq αSeq βSeq k / lsqrRhoSeq αSeq βSeq k) =
        (lsqrPhi (lsqrIter A b k).ρBar (lsqrIter A b (k + 1)).β (lsqrIter A b k).φBar /
          lsqrRho (lsqrIter A b k).ρBar (lsqrIter A b (k + 1)).β) * (lsqrIter A b k).w r := by
      have hφ : lsqrPhiSeq αSeq βSeq k =
          lsqrPhi (lsqrIter A b k).ρBar (lsqrIter A b (k + 1)).β (lsqrIter A b k).φBar := by
        rw [lsqrPhiSeq_apply, lsqrIter_rhoBar_eq, lsqrIter_phiBar_eq]
      have hρ : lsqrRhoSeq αSeq βSeq k =
          lsqrRho (lsqrIter A b k).ρBar (lsqrIter A b (k + 1)).β := by
        rw [lsqrRhoSeq_apply, lsqrIter_rhoBar_eq]
      rw [lsqrWMat_apply, hφ, hρ]
      simp [mul_comm]
    have hs : (lsqrIter A b (k + 1)).x = (lsqrIter A b k).x +
        (lsqrPhi (lsqrIter A b k).ρBar (lsqrIter A b (k + 1)).β (lsqrIter A b k).φBar /
          lsqrRho (lsqrIter A b k).ρBar (lsqrIter A b (k + 1)).β) •
        (lsqrIter A b k).w := by
      rw [lsqrIter_succ, lsqrStep_x]
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) hs
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
    rw [hprev, hlast, hx]

/-- Unconditional upper-bidiagonal representation of `(lsqrIter A b k).x`: whenever
`∀ j < k, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0`, back-substitution
`y = lsqrBackSub ...` satisfies `R_k *ᵥ y = f_k` and `(lsqrIter A b k).x.ofLp = V_k *ᵥ y`. -/
theorem lsqrIter_exists_upperBidiag_sol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (hρ : ∀ j < k, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0) :
    let αSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).α
    let βSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).β
    let y := lsqrBackSub (lsqrRhoSeq αSeq βSeq) (lsqrThetaSeq αSeq βSeq)
      (lsqrPhiSeq αSeq βSeq) k
    Matrix.upperBidiag (fun i : Fin k ↦ lsqrRhoSeq αSeq βSeq i)
        (fun i : Fin (k - 1) ↦ lsqrThetaSeq αSeq βSeq i) *ᵥ y =
      (fun i : Fin k ↦ lsqrPhiSeq αSeq βSeq i) ∧
      ((lsqrIter A b k).x).ofLp = lsqrVMat A b k *ᵥ y := by
  intro αSeq βSeq y
  have hρSeq : ∀ j < k, lsqrRhoSeq αSeq βSeq j ≠ 0 := fun j hj ↦ by
    rw [lsqrRhoSeq_apply, ← lsqrIter_rhoBar_eq]
    exact hρ j hj
  have hRy : Matrix.upperBidiag (fun i : Fin k ↦ lsqrRhoSeq αSeq βSeq i)
      (fun i : Fin (k - 1) ↦ lsqrThetaSeq αSeq βSeq i) *ᵥ y =
      fun i : Fin k ↦ lsqrPhiSeq αSeq βSeq i :=
    upperBidiag_mulVec_lsqrBackSub (lsqrRhoSeq αSeq βSeq) (lsqrThetaSeq αSeq βSeq)
      (lsqrPhiSeq αSeq βSeq) k hρSeq
  let M := Matrix.upperBidiag (fun _ : Fin k ↦ 1)
    (fun j : Fin (k - 1) ↦ lsqrThetaSeq αSeq βSeq j / lsqrRhoSeq αSeq βSeq j)
  have hR_eq : Matrix.upperBidiag (fun i : Fin k ↦ lsqrRhoSeq αSeq βSeq i)
      (fun i : Fin (k - 1) ↦ lsqrThetaSeq αSeq βSeq i) =
      Matrix.diagonal (fun i : Fin k ↦ lsqrRhoSeq αSeq βSeq i) * M := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hij : (j : ℕ) = (i : ℕ)
    · obtain rfl : j = i := Fin.ext hij
      simp [M]
    · by_cases hij1 : (j : ℕ) = (i : ℕ) + 1
      · dsimp only [M]
        rw [Matrix.upperBidiag_apply_of_eq_add_one _ _ hij1,
          Matrix.upperBidiag_apply_of_eq_add_one _ _ hij1]
        have hi : i.1 < k := i.2
        have hρi : lsqrRhoSeq αSeq βSeq i ≠ 0 := hρSeq i hi
        exact (mul_div_cancel₀ _ hρi).symm
      · dsimp only [M]
        rw [Matrix.upperBidiag_apply_of_ne _ _ ⟨hij, hij1⟩,
          Matrix.upperBidiag_apply_of_ne _ _ ⟨hij, hij1⟩, mul_zero]
  have hMy : M *ᵥ y = fun i : Fin k ↦ lsqrPhiSeq αSeq βSeq i / lsqrRhoSeq αSeq βSeq i := by
    ext i
    have hi := congrFun hRy i
    rw [hR_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hi
    exact (eq_div_iff (hρSeq i i.2)).mpr (by rw [mul_comm]; exact hi)
  refine ⟨hRy, ?_⟩
  rw [lsqrIter_x_eq_lsqrWMat_mulVec, lsqrVMat_eq_lsqrWMat_mul_upperBidiag,
    ← Matrix.mulVec_mulVec, hMy]

end IterBridge

/-! ### 3. Unconditional Lemma 1 and Theorem 1 on `lsqrIter` -/

section IterTheorems

/-- Base-case normal residual identity at `k = 0`:
`Aᵀ (b - A x₀) = (β₁ α₁) • v₁`. -/
theorem lsqrIter_transpose_toEuclideanLin_residual_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Aᵀ.toEuclideanLin (b - A.toEuclideanLin (lsqrIter A b 0).x) =
      ((lsqrIter A b 0).β * (lsqrIter A b 0).α) • (lsqrIter A b 0).v := by
  rw [lsqrIter_zero, lsqrInit_x, map_zero, sub_zero, ← lsqrIter_zero]
  conv_lhs => rw [← lsqrIter_beta_smul_u_zero A b]
  rw [map_smul, ← lsqrIter_alpha_smul_v_zero A b, smul_smul]

/-- **Algorithm 4 → Lemma 1 (`\label{lem:LSQR}`, `\label{eq:mulvk1}`)**: directly along
`lsqrIter A b`, under non-breakdown
`∀ j < m + 1, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0`,
we have `Aᵀ (b - A x_{m+1}) = -(θ_{m+2} φ_{m+1}) • v_{m+2}` with zero smuggled matrix or
solution hypotheses. -/
theorem lsqrIter_transpose_toEuclideanLin_residual {rows n : ℕ}
    (A : Matrix (Fin rows) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin rows)) (m : ℕ)
    (hρ : ∀ j < m + 1, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0) :
    Aᵀ.toEuclideanLin (b - A.toEuclideanLin (lsqrIter A b (m + 1)).x) =
      -(lsqrThetaNext (lsqrIter A b m).ρBar (lsqrIter A b (m + 1)).β (lsqrIter A b (m + 1)).α *
          lsqrPhi (lsqrIter A b m).ρBar (lsqrIter A b (m + 1)).β (lsqrIter A b m).φBar) •
        (lsqrIter A b (m + 1)).v := by
  let αSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).α
  let βSeq : ℕ → ℝ := fun j ↦ (lsqrIter A b j).β
  obtain ⟨hRy, hx⟩ := lsqrIter_exists_upperBidiag_sol A b (m + 1) hρ
  have hρSeq : ∀ j < m + 1, lsqrRhoSeq αSeq βSeq j ≠ 0 := fun j hj ↦ by
    rw [lsqrRhoSeq_apply, ← lsqrIter_rhoBar_eq]
    exact hρ j hj
  have hlem := lsqr_transpose_mulVec_residual A b.ofLp (lsqrVMat A b (m + 1))
    (lsqrUMat A b (m + 1)) αSeq βSeq ((lsqrIter A b (m + 1)).v).ofLp
    (lsqrBackSub (lsqrRhoSeq αSeq βSeq) (lsqrThetaSeq αSeq βSeq) (lsqrPhiSeq αSeq βSeq) (m + 1))
    ((lsqrIter A b (m + 1)).x).ofLp hx hRy (lsqrIter_mul_V_eq A b (m + 1))
    (lsqrIter_beta_smul_col_zero A b (m + 1)) (lsqrIter_transpose_mul_U_eq A b (m + 1)) hρSeq
  have hθ : lsqrThetaSeq αSeq βSeq m =
      lsqrThetaNext (lsqrIter A b m).ρBar (lsqrIter A b (m + 1)).β (lsqrIter A b (m + 1)).α := by
    rw [lsqrThetaSeq_apply, lsqrIter_rhoBar_eq]
  have hφ : lsqrPhiSeq αSeq βSeq m =
      lsqrPhi (lsqrIter A b m).ρBar (lsqrIter A b (m + 1)).β (lsqrIter A b m).φBar := by
    rw [lsqrPhiSeq_apply, lsqrIter_rhoBar_eq, lsqrIter_phiBar_eq]
  apply WithLp.ofLp_injective 2
  have hLHS : (Aᵀ.toEuclideanLin (b - A.toEuclideanLin (lsqrIter A b (m + 1)).x)).ofLp =
      Aᵀ *ᵥ (b.ofLp - A *ᵥ ((lsqrIter A b (m + 1)).x).ofLp) := by
    rw [map_sub]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_sub]
  rw [hLHS, hlem, hθ, hφ]
  rfl

/-- **Algorithm 4 → Theorem 1 (`\label{thm:LSQR}`)** in finite precision (no local orthogonality
assumed!): for any least-squares solution `x` and step `j : ℕ`, whenever `(lsqrIter A b j).α ≠ 0`
and `lsqrRho (lsqrIter A b i).ρBar (lsqrIter A b (i + 1)).β ≠ 0` for all `i ≤ j`,
`‖A (x - x_j)‖² - ‖A (x - x_{j+1})‖² = φ_{j+1}² (1 - ℓ_j^{(w)} - ℓ_{j+1}^{(w)})`. -/
theorem lsqrIter_error_sq_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (j : ℕ) (hα : (lsqrIter A b j).α ≠ 0)
    (hρ : ∀ i ≤ j, lsqrRho (lsqrIter A b i).ρBar (lsqrIter A b (i + 1)).β ≠ 0) :
    ‖A.toEuclideanLin (x - (lsqrIter A b j).x)‖ ^ 2 -
        ‖A.toEuclideanLin (x - (lsqrIter A b (j + 1)).x)‖ ^ 2 =
      lsqrPhi (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar ^ 2 *
        (1 - lsqrIterLocalOrthog A b j - lsqrIterLocalOrthog A b (j + 1)) := by
  have hxNorm : (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp :=
    Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hx
  have hv : ‖(lsqrIter A b j).v‖ = 1 := norm_lsqrIter_v_eq_one A b j hα
  have hxStep : (lsqrIter A b (j + 1)).x - (lsqrIter A b j).x =
      (lsqrPhi (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar /
        lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β) • (lsqrIter A b j).w := by
    rw [lsqrIter_succ, lsqrStep_x, add_sub_cancel_left]
  cases j with
  | zero =>
    have hw₁ : (lsqrIter A b 0).w = (lsqrIter A b 0).v := by rw [lsqrIter_zero, lsqrInit_w]
    have hres₀ := lsqrIter_transpose_toEuclideanLin_residual_zero A b
    have hres₁ := lsqrIter_transpose_toEuclideanLin_residual A b 0
      (fun i hi ↦ hρ i (Nat.lt_succ_iff.mp hi))
    have hρ0 : lsqrRho (lsqrIter A b 0).ρBar (lsqrIter A b 1).β ≠ 0 := hρ 0 le_rfl
    have hrel : (lsqrIter A b 0).β * (lsqrIter A b 0).α =
        lsqrRho (lsqrIter A b 0).ρBar (lsqrIter A b 1).β *
          lsqrPhi (lsqrIter A b 0).ρBar (lsqrIter A b 1).β (lsqrIter A b 0).φBar := by
      have hρb : (lsqrIter A b 0).ρBar = (lsqrIter A b 0).α := by
        rw [lsqrIter_zero, lsqrInit_ρBar]
      have hφb : (lsqrIter A b 0).φBar = (lsqrIter A b 0).β := by
        rw [lsqrIter_zero, lsqrInit_φBar]
      rw [hρb, hφb]
      exact lsqr_beta_mul_alpha_eq (lsqrIter A b 0).α (lsqrIter A b 0).β (lsqrIter A b 1).β
        (by rw [← hρb]; exact hρ0)
    rw [lsqrIterLocalOrthog_zero, lsqrIterLocalOrthog_succ, sub_zero]
    exact lsqr_error_sq_sub_one_of_eq A b x (lsqrIter A b 0).x (lsqrIter A b 1).x
      (lsqrIter A b 0).v (lsqrIter A b 1).v (lsqrIter A b 0).w
      (lsqrIter A b 0).α (lsqrIter A b 0).β
      (lsqrThetaNext (lsqrIter A b 0).ρBar (lsqrIter A b 1).β (lsqrIter A b 1).α)
      (lsqrRho (lsqrIter A b 0).ρBar (lsqrIter A b 1).β)
      (lsqrPhi (lsqrIter A b 0).ρBar (lsqrIter A b 1).β (lsqrIter A b 0).φBar)
      hxNorm hv hw₁ hxStep hres₀ hres₁ hρ0 hrel
  | succ j =>
    have hwStep : (lsqrIter A b (j + 1)).w = (lsqrIter A b (j + 1)).v -
        (lsqrThetaNext (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b (j + 1)).α /
          lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β) • (lsqrIter A b j).w := by
      rw [lsqrIter_succ, lsqrStep_w]
    have hresPrev := lsqrIter_transpose_toEuclideanLin_residual A b j
      (fun i hi ↦ hρ i (Nat.le_succ_of_le (Nat.lt_succ_iff.mp hi)))
    have hresCurr := lsqrIter_transpose_toEuclideanLin_residual A b (j + 1)
      (fun i hi ↦ hρ i (Nat.lt_succ_iff.mp hi))
    have hρj1 : lsqrRho (lsqrIter A b (j + 1)).ρBar (lsqrIter A b (j + 2)).β ≠ 0 :=
      hρ (j + 1) le_rfl
    have hrel : -(lsqrThetaNext (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β
          (lsqrIter A b (j + 1)).α *
          lsqrPhi (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar) =
        lsqrRho (lsqrIter A b (j + 1)).ρBar (lsqrIter A b (j + 2)).β *
          lsqrPhi (lsqrIter A b (j + 1)).ρBar (lsqrIter A b (j + 2)).β
            (lsqrIter A b (j + 1)).φBar := by
      have hρb : (lsqrIter A b (j + 1)).ρBar = lsqrRhoBarNext (lsqrIter A b j).ρBar
          (lsqrIter A b (j + 1)).β (lsqrIter A b (j + 1)).α := by
        rw [lsqrIter_succ, lsqrStep_ρBar]
      have hφb : (lsqrIter A b (j + 1)).φBar = lsqrPhiBarNext (lsqrIter A b j).ρBar
          (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar := by
        rw [lsqrIter_succ, lsqrStep_φBar]
      rw [hρb, hφb]
      exact lsqr_neg_theta_mul_phi_eq (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β
        (lsqrIter A b (j + 1)).α (lsqrIter A b j).φBar (lsqrIter A b (j + 2)).β
        (by rw [← hρb]; exact hρj1)
    rw [lsqrIterLocalOrthog_succ, lsqrIterLocalOrthog_succ]
    exact lsqr_error_sq_sub_of_eq A b x (lsqrIter A b (j + 1)).x (lsqrIter A b (j + 2)).x
      (lsqrIter A b (j + 1)).v (lsqrIter A b (j + 2)).v (lsqrIter A b j).w
      (lsqrIter A b (j + 1)).w
      (lsqrThetaNext (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b (j + 1)).α)
      (lsqrThetaNext (lsqrIter A b (j + 1)).ρBar (lsqrIter A b (j + 2)).β
        (lsqrIter A b (j + 2)).α)
      (lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β)
      (lsqrRho (lsqrIter A b (j + 1)).ρBar (lsqrIter A b (j + 2)).β)
      (lsqrPhi (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β (lsqrIter A b j).φBar)
      (lsqrPhi (lsqrIter A b (j + 1)).ρBar (lsqrIter A b (j + 2)).β (lsqrIter A b (j + 1)).φBar)
      hxNorm hv hxStep hwStep hresPrev hresCurr hρj1 hrel

/-- **Unconditional LSQR Hestenes–Stiefel telescoping identity (`\label{eq:HSlsqr}`, line 621)**:
for any least-squares solution `x` and `ℓ ≤ k`, under non-breakdown (`α_j ≠ 0` for `j ∈ Icc ℓ k`
and `ρ_j ≠ 0` for `j ≤ k`) and local orthogonality (`lsqrIterLocalOrthog A b j = 0` for
`j ∈ Icc ℓ (k + 1)`), `‖A (x - x_ℓ)‖² = lsqrEstimate A b ℓ k + ‖A (x - x_{k+1})‖²`. -/
theorem lsqrIter_hestenes_stiefel_telescoping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hα : ∀ j ∈ Finset.Icc ℓ k, (lsqrIter A b j).α ≠ 0)
    (hρ : ∀ j ≤ k, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ (k + 1), lsqrIterLocalOrthog A b j = 0) :
    ‖A.toEuclideanLin (x - (lsqrIter A b ℓ).x)‖ ^ 2 =
      lsqrEstimate A b ℓ k + ‖A.toEuclideanLin (x - (lsqrIter A b (k + 1)).x)‖ ^ 2 := by
  rw [lsqrEstimate_def]
  exact lsqr_hestenes_stiefel_sum A x (fun j ↦ (lsqrIter A b j).x)
    (fun j ↦ lsqrPhi (lsqrIter A b (j - 1)).ρBar (lsqrIter A b j).β (lsqrIter A b (j - 1)).φBar)
    (lsqrIterLocalOrthog A b) hℓk
    (fun j hj ↦ lsqrIter_error_sq_sub A hx j (hα j hj)
      (fun i hi ↦ hρ i (le_trans hi (Finset.mem_Icc.mp hj).2)))
    horth

/-- **Lower-bound property of the LSQR estimator (`Section 2.3`, line 626)**: under the
hypotheses of `lsqrIter_hestenes_stiefel_telescoping`,
`lsqrEstimate A b ℓ k ≤ ‖A (x - x_ℓ)‖²`. -/
theorem lsqrEstimate_le_norm_toEuclideanLin_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (hα : ∀ j ∈ Finset.Icc ℓ k, (lsqrIter A b j).α ≠ 0)
    (hρ : ∀ j ≤ k, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0)
    (horth : ∀ j ∈ Finset.Icc ℓ (k + 1), lsqrIterLocalOrthog A b j = 0) :
    lsqrEstimate A b ℓ k ≤ ‖A.toEuclideanLin (x - (lsqrIter A b ℓ).x)‖ ^ 2 := by
  linarith [lsqrIter_hestenes_stiefel_telescoping A hx hℓk hα hρ horth,
    sq_nonneg ‖A.toEuclideanLin (x - (lsqrIter A b (k + 1)).x)‖]

/-- **Zero-initial-guess LSQR Hestenes–Stiefel identity (`Section 6`, line 1609)**: since
`(lsqrIter A b 0).x = 0`, `‖A x‖² = lsqrEstimate A b 0 k + ‖A (x - x_{k+1})‖²`. -/
theorem lsqrIter_hestenes_stiefel_zero_init {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (k : ℕ)
    (hα : ∀ j ∈ Finset.Icc 0 k, (lsqrIter A b j).α ≠ 0)
    (hρ : ∀ j ≤ k, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0)
    (horth : ∀ j ∈ Finset.Icc 0 (k + 1), lsqrIterLocalOrthog A b j = 0) :
    ‖A.toEuclideanLin x‖ ^ 2 =
      lsqrEstimate A b 0 k + ‖A.toEuclideanLin (x - (lsqrIter A b (k + 1)).x)‖ ^ 2 := by
  have h := lsqrIter_hestenes_stiefel_telescoping A hx (Nat.zero_le k) hα hρ horth
  rwa [lsqrIter_zero, lsqrInit_x, sub_zero] at h

/-- **Relative energy-error identity for LSQR (`Section 6`, line 1609)**: when `A x ≠ 0`,
`‖A (x - x_{k+1})‖² / ‖A x‖² = 1 - lsqrEstimate A b 0 k / ‖A x‖²`. -/
theorem lsqrIter_rel_energy_error_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x)
    (hAx : A.toEuclideanLin x ≠ 0) (k : ℕ)
    (hα : ∀ j ∈ Finset.Icc 0 k, (lsqrIter A b j).α ≠ 0)
    (hρ : ∀ j ≤ k, lsqrRho (lsqrIter A b j).ρBar (lsqrIter A b (j + 1)).β ≠ 0)
    (horth : ∀ j ∈ Finset.Icc 0 (k + 1), lsqrIterLocalOrthog A b j = 0) :
    ‖A.toEuclideanLin (x - (lsqrIter A b (k + 1)).x)‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 =
      1 - lsqrEstimate A b 0 k / ‖A.toEuclideanLin x‖ ^ 2 := by
  have hpos : ‖A.toEuclideanLin x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hAx)
  rw [eq_sub_iff_add_eq, ← add_div, add_comm,
    ← lsqrIter_hestenes_stiefel_zero_init A hx k hα hρ horth, div_self hpos]

end IterTheorems

/-! ### 4. Compiling LSQR errata counterexamples -/

section ErrataCounterexamples

private theorem fin2_norm_eq {v : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 ≤ c)
    (hsq : v 0 ^ 2 + v 1 ^ 2 = c ^ 2) : ‖v‖ = c := by
  refine (sq_eq_sq₀ (norm_nonneg _) hc).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs]
  exact hsq

private theorem fin2_toEuclideanLin_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (M.toEuclideanLin v) i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Erratum counterexample for `\label{alg:LSQR}` line 19 (`main.tex` line 321):**
on `A = !![3, 4; 0, 15]`, `b = ![1, 0]` (a `2 × 2` nonsingular system with rational-norm LSQR
scalars `β₁ = 1`, `α₁ = 5`, `β₂ = 12`, `α₂ = 9`, `ρ₁ = 13`, `β₃ = 0`), replacing `-` by the
paper's misprinted `+` in `w₂ = v₂ + (θ₂ / ρ₁) w₁` produces an iterate `x₂⁺` that breaks Lemma 1
(`Aᵀ (b - A x₂⁺) ≠ -(θ₃ φ₂) • v₃`), whereas the repaired `-` recurrence (`lsqrIter A b 2`) yields
the exact solution `x₂ = ![1 / 3, 0]` and satisfies Lemma 1. -/
theorem exists_lsqr_plus_sign_breaks_lemma1 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 4], ![0, 15]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let st₀ := lsqrInit A b
    let st₁ := lsqrIter A b 1
    let st₂ := lsqrIter A b 2
    let θ₂ := lsqrThetaNext st₀.ρBar st₁.β st₁.α
    let ρ₁ := lsqrRho st₀.ρBar st₁.β
    let w₂Plus := st₁.v + (θ₂ / ρ₁) • st₀.w
    let x₂Plus := st₁.x +
      (lsqrPhi st₁.ρBar st₂.β st₁.φBar / lsqrRho st₁.ρBar st₂.β) • w₂Plus
    let θ₃ := lsqrThetaNext st₁.ρBar st₂.β st₂.α
    let φ₂ := lsqrPhi st₁.ρBar st₂.β st₁.φBar
    st₀.α ≠ 0 ∧ st₁.α ≠ 0 ∧
      lsqrRho st₀.ρBar st₁.β ≠ 0 ∧ lsqrRho st₁.ρBar st₂.β ≠ 0 ∧
      st₂.β = 0 ∧
      st₂.x = WithLp.toLp 2 ![1 / 3, 0] ∧
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin st₂.x) = -(θ₃ * φ₂) • st₂.v ∧
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₂Plus) ≠ -(θ₃ * φ₂) • st₂.v := by
  intro A b st₀ st₁ st₂ θ₂ ρ₁ w₂Plus x₂Plus θ₃ φ₂
  have hA_mul (v : EuclideanSpace ℝ (Fin 2)) :
      A.toEuclideanLin v = WithLp.toLp 2 ![3 * v 0 + 4 * v 1, 15 * v 1] := by
    ext i
    rw [fin2_toEuclideanLin_apply]
    fin_cases i <;> simp [A]
  have hAt_mul (v : EuclideanSpace ℝ (Fin 2)) :
      Aᵀ.toEuclideanLin v = WithLp.toLp 2 ![3 * v 0, 4 * v 0 + 15 * v 1] := by
    ext i
    rw [fin2_toEuclideanLin_apply]
    fin_cases i <;> simp [A]
  have hb_norm : ‖b‖ = 1 :=
    fin2_norm_eq (by norm_num) (by simp [b])
  have hu₁ : (1 : ℝ)⁻¹ • b = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b]
  have hAtu₁ : Aᵀ.toEuclideanLin (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![3, 4] := by
    rw [hAt_mul]
    ext i; fin_cases i <;> norm_num
  have hv₁_norm : ‖WithLp.toLp 2 ![(3 : ℝ), 4]‖ = 5 :=
    fin2_norm_eq (by norm_num) (by norm_num)
  have hst₀_eq : st₀ =
      { u := WithLp.toLp 2 ![1, 0]
        v := WithLp.toLp 2 ![3 / 5, 4 / 5]
        w := WithLp.toLp 2 ![3 / 5, 4 / 5]
        x := 0
        α := 5
        β := 1
        ρBar := 5
        φBar := 1 } := by
    dsimp [st₀]
    rw [lsqrInit_def]
    dsimp only
    rw [hb_norm, hu₁, hAtu₁, hv₁_norm]
    have hv : (5 : ℝ)⁻¹ • WithLp.toLp 2 ![(3 : ℝ), 4] = WithLp.toLp 2 ![3 / 5, 4 / 5] := by
      ext i; fin_cases i <;> norm_num
    rw [hv]
  have huRaw₁ : A.toEuclideanLin (WithLp.toLp 2 ![(3 : ℝ) / 5, 4 / 5]) -
      (5 : ℝ) • WithLp.toLp 2 ![1, 0] = WithLp.toLp 2 ![0, 12] := by
    rw [hA_mul]
    ext i; fin_cases i <;> norm_num
  have huRaw₁_norm : ‖WithLp.toLp 2 ![(0 : ℝ), 12]‖ = 12 :=
    fin2_norm_eq (by norm_num) (by norm_num)
  have hu₂ : (12 : ℝ)⁻¹ • WithLp.toLp 2 ![(0 : ℝ), 12] = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> norm_num
  have hvRaw₁ : Aᵀ.toEuclideanLin (WithLp.toLp 2 ![(0 : ℝ), 1]) -
      (12 : ℝ) • WithLp.toLp 2 ![3 / 5, 4 / 5] = WithLp.toLp 2 ![-36 / 5, 27 / 5] := by
    rw [hAt_mul]
    ext i; fin_cases i <;> norm_num
  have hvRaw₁_norm : ‖WithLp.toLp 2 ![(-36 : ℝ) / 5, 27 / 5]‖ = 9 :=
    fin2_norm_eq (by norm_num) (by norm_num)
  have hv₂ : (9 : ℝ)⁻¹ • WithLp.toLp 2 ![(-36 : ℝ) / 5, 27 / 5] =
      WithLp.toLp 2 ![-4 / 5, 3 / 5] := by
    ext i; fin_cases i <;> norm_num
  have hρ₁_val : lsqrRho 5 12 = 13 := by
    rw [lsqrRho_apply, show (5 : ℝ) ^ 2 + 12 ^ 2 = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hst₁_eq : st₁ =
      { u := WithLp.toLp 2 ![0, 1]
        v := WithLp.toLp 2 ![-4 / 5, 3 / 5]
        w := WithLp.toLp 2 ![-200 / 169, 15 / 169]
        x := WithLp.toLp 2 ![3 / 169, 4 / 169]
        α := 9
        β := 12
        ρBar := -45 / 13
        φBar := 12 / 13 } := by
    dsimp [st₁]
    rw [lsqrIter_succ, lsqrIter_zero]
    change lsqrStep A st₀ = _
    rw [lsqrStep_def, hst₀_eq]
    dsimp only
    rw [huRaw₁, huRaw₁_norm, hu₂, hvRaw₁, hvRaw₁_norm, hv₂]
    have hc1 : lsqrCos 5 12 = 5 / 13 := by rw [lsqrCos_apply, hρ₁_val]
    have hs1 : lsqrSin 5 12 = 12 / 13 := by rw [lsqrSin_apply, hρ₁_val]
    have hθ2 : lsqrThetaNext 5 12 9 = 108 / 13 := by rw [lsqrThetaNext_apply, hs1]; norm_num
    have hρb2 : lsqrRhoBarNext 5 12 9 = -45 / 13 := by rw [lsqrRhoBarNext_apply, hc1]; norm_num
    have hφ1 : lsqrPhi 5 12 1 = 5 / 13 := by rw [lsqrPhi_apply, hc1]; norm_num
    have hφb2 : lsqrPhiBarNext 5 12 1 = 12 / 13 := by rw [lsqrPhiBarNext_apply, hs1]; norm_num
    rw [hρ₁_val, hθ2, hρb2, hφ1, hφb2]
    refine LSQRState.ext ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;>
      · ext i; fin_cases i <;> norm_num
  have huRaw₂ : A.toEuclideanLin (WithLp.toLp 2 ![(-4 : ℝ) / 5, 3 / 5]) -
      (9 : ℝ) • WithLp.toLp 2 ![0, 1] = 0 := by
    rw [hA_mul]
    ext i; fin_cases i <;> norm_num
  have hρ₂_val : lsqrRho (-45 / 13) 0 = 45 / 13 := by
    rw [lsqrRho_apply, show (-45 / 13 : ℝ) ^ 2 + 0 ^ 2 = (45 / 13) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hst₂_parts : st₂.α = 0 ∧ st₂.β = 0 ∧ st₂.v = 0 ∧ st₂.x = WithLp.toLp 2 ![1 / 3, 0] := by
    have hstep : st₂ = lsqrStep A st₁ := by rw [show st₂ = lsqrIter A b 2 from rfl, lsqrIter_succ]
    rw [hstep, lsqrStep_def, hst₁_eq]
    dsimp only
    rw [huRaw₂]
    simp only [norm_zero, inv_zero, zero_smul, map_zero, sub_zero]
    have hc2 : lsqrCos (-45 / 13) 0 = -1 := by rw [lsqrCos_apply, hρ₂_val]; norm_num
    have hφ2 : lsqrPhi (-45 / 13) 0 (12 / 13) = -12 / 13 := by
      rw [lsqrPhi_apply, hc2]; norm_num
    rw [hρ₂_val, hφ2]
    refine ⟨trivial, trivial, trivial, ?_⟩
    ext i; fin_cases i <;> norm_num
  have hα0 : st₀.α ≠ 0 := by rw [hst₀_eq]; norm_num
  have hα1 : st₁.α ≠ 0 := by rw [hst₁_eq]; norm_num
  have hρ1_ne : lsqrRho st₀.ρBar st₁.β ≠ 0 := by rw [hst₀_eq, hst₁_eq, hρ₁_val]; norm_num
  have hρ2_ne : lsqrRho st₁.ρBar st₂.β ≠ 0 := by
    rw [hst₁_eq, hst₂_parts.2.1, hρ₂_val]; norm_num
  have hlem_ok : Aᵀ.toEuclideanLin (b - A.toEuclideanLin st₂.x) = -(θ₃ * φ₂) • st₂.v := by
    have hθ3 : θ₃ = 0 := by dsimp [θ₃]; rw [hst₂_parts.1, hst₂_parts.2.1]; simp
    rw [hθ3, zero_mul, neg_zero, zero_smul, hst₂_parts.2.2.2, hA_mul, hAt_mul]
    dsimp [b]
    ext i; fin_cases i <;> norm_num
  have hlem_bad : Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₂Plus) ≠ -(θ₃ * φ₂) • st₂.v := by
    have hθ3 : θ₃ = 0 := by dsimp [θ₃]; rw [hst₂_parts.1, hst₂_parts.2.1]; simp
    rw [hθ3, zero_mul, neg_zero, zero_smul]
    have hx2_coord1 : x₂Plus 1 = -1152 / 4225 := by
      dsimp [x₂Plus, w₂Plus, θ₂, ρ₁]
      rw [hst₀_eq, hst₁_eq, hst₂_parts.2.1]
      dsimp only
      have hc2 : lsqrCos (-45 / 13) 0 = -1 := by rw [lsqrCos_apply, hρ₂_val]; norm_num
      have hs1 : lsqrSin 5 12 = 12 / 13 := by rw [lsqrSin_apply, hρ₁_val]
      rw [lsqrThetaNext_apply, hs1, hρ₁_val, lsqrPhi_apply, hc2, hρ₂_val]
      norm_num
    have hres_bad : (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₂Plus)) 1 =
        (4 * (1 - 3 * x₂Plus 0) - 241 * x₂Plus 1) := by
      rw [hA_mul, hAt_mul]
      simp [b]
      ring
    have hres0_bad : (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₂Plus)) 0 =
        3 * (1 - 3 * x₂Plus 0 - 4 * x₂Plus 1) := by
      rw [hA_mul, hAt_mul]
      simp [b]
      ring
    intro h0
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [PiLp.zero_apply] at hc0 hc1
    rw [hres0_bad] at hc0
    rw [hres_bad] at hc1
    linarith [hx2_coord1]
  exact ⟨hα0, hα1, hρ1_ne, hρ2_ne, hst₂_parts.2.1, hst₂_parts.2.2.2, hlem_ok, hlem_bad⟩

/-- **Erratum counterexample for `\label{thm:LSQR}` (`main.tex` lines 528 and 564):**
there exist `2 × 2` real data satisfying every hypothesis of Theorem 1 (`lsqr_error_sq_sub`) with
nontrivial local orthogonality `ℓ_{k-1}^{(w)} = 3 / 5 ≠ 0`, where the repaired formula
`φ_k² (1 - ℓ_{k-1}^{(w)} - ℓ_k^{(w)})` holds identically while the paper's misprinted
`φ_k² (1 + ℓ_{k-1}^{(w)} - ℓ_k^{(w)})` fails (`0 ≠ 6 / 5`). -/
theorem exists_thm1_plus_sign_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x xPrev xCurr vCurr vNext wPrev wCurr :
        EuclideanSpace ℝ (Fin 2))
      (θCurr θNext ρPrev ρCurr φPrev φCurr : ℝ),
      A ≠ 0 ∧ x ≠ 0 ∧
      (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp ∧
      ‖vCurr‖ = 1 ∧ ‖vNext‖ = 1 ∧
      xCurr - xPrev = (φCurr / ρCurr) • wCurr ∧
      wCurr = vCurr - (θCurr / ρPrev) • wPrev ∧
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin xPrev) = -(θCurr * φPrev) • vCurr ∧
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin xCurr) = -(θNext * φCurr) • vNext ∧
      ρPrev ≠ 0 ∧ ρCurr ≠ 0 ∧ φCurr ≠ 0 ∧
      -(θCurr * φPrev) / (ρCurr * φCurr) = 1 ∧
      lsqrLocalOrthog θCurr ρPrev vCurr wPrev ≠ 0 ∧
      ‖A.toEuclideanLin (x - xPrev)‖ ^ 2 - ‖A.toEuclideanLin (x - xCurr)‖ ^ 2 =
        φCurr ^ 2 * (1 - lsqrLocalOrthog θCurr ρPrev vCurr wPrev -
          lsqrLocalOrthog θNext ρCurr vNext wCurr) ∧
      ‖A.toEuclideanLin (x - xPrev)‖ ^ 2 - ‖A.toEuclideanLin (x - xCurr)‖ ^ 2 ≠
        φCurr ^ 2 * (1 + lsqrLocalOrthog θCurr ρPrev vCurr wPrev -
          lsqrLocalOrthog θNext ρCurr vNext wCurr) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, -4 / 5]
  let x : EuclideanSpace ℝ (Fin 2) := b
  let xPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let wPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let vCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let vNext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let wCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2 / 5, 4 / 5]
  let xCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 5, -4 / 5]
  refine ⟨A, b, x, xPrev, xCurr, vCurr, vNext, wPrev, wCurr, 1, 1, 1, 1, 1, -1, ?_⟩
  have hA_ne : A ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A] at h00
  have hx_ne : x ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x, b] at h0
  have hx_normEq : (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp := by
    simp [A, x]
  have hvCurr_norm : ‖vCurr‖ = 1 :=
    fin2_norm_eq (by norm_num) (by simp [vCurr]; norm_num)
  have hvNext_norm : ‖vNext‖ = 1 :=
    fin2_norm_eq (by norm_num) (by simp [vNext])
  have hxStep : xCurr - xPrev = (-1 / (1 : ℝ)) • wCurr := by
    ext i; fin_cases i <;> simp [xCurr, xPrev, wCurr] <;> norm_num
  have hwStep : wCurr = vCurr - (1 / (1 : ℝ)) • wPrev := by
    ext i; fin_cases i <;> simp [wCurr, vCurr, wPrev]; norm_num
  have hresPrev : Aᵀ.toEuclideanLin (b - A.toEuclideanLin xPrev) =
      -((1 : ℝ) * 1) • vCurr := by
    ext i; fin_cases i <;>
      simp [A, b, xPrev, vCurr, Matrix.toEuclideanLin, Matrix.toLpLin_one] <;> norm_num
  have hresCurr : Aᵀ.toEuclideanLin (b - A.toEuclideanLin xCurr) =
      -((1 : ℝ) * -1) • vNext := by
    ext i; fin_cases i <;>
      simp [A, b, xCurr, vNext, Matrix.toEuclideanLin, Matrix.toLpLin_one]; norm_num
  have hℓ1 : lsqrLocalOrthog 1 1 vCurr wPrev = 3 / 5 := by
    rw [lsqrLocalOrthog_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [vCurr, wPrev]
  have hℓ2 : lsqrLocalOrthog 1 1 vNext wCurr = 2 / 5 := by
    rw [lsqrLocalOrthog_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [vNext, wCurr]
    norm_num
  have hLHS : ‖A.toEuclideanLin (x - xPrev)‖ ^ 2 - ‖A.toEuclideanLin (x - xCurr)‖ ^ 2 = 0 := by
    have h1 : ‖A.toEuclideanLin (x - xPrev)‖ = 1 :=
      fin2_norm_eq (by norm_num)
        (by simp [A, x, b, xPrev, Matrix.toEuclideanLin, Matrix.toLpLin_one]; norm_num)
    have h2 : ‖A.toEuclideanLin (x - xCurr)‖ = 1 :=
      fin2_norm_eq (by norm_num)
        (by simp [A, x, b, xCurr, Matrix.toEuclideanLin, Matrix.toLpLin_one]; norm_num)
    rw [h1, h2]
    norm_num
  refine ⟨hA_ne, hx_ne, hx_normEq, hvCurr_norm, hvNext_norm, hxStep, hwStep, hresPrev,
    hresCurr, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hℓ1]; norm_num
  · rw [hLHS, hℓ1, hℓ2]; norm_num
  · rw [hLHS, hℓ1, hℓ2]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2305_02044
