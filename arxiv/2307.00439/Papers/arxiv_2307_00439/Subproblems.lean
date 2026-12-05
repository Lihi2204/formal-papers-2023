module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Yifei Lou, Fredrick Park, Jack
   Xin, "Weighted Anisotropic-Isotropic Total Variation for Poisson Denoising", arXiv:2307.00439
   (v1), https://arxiv.org/abs/2307.00439v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.L1MinusL2.Optimality
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2307_00439.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Augmented Lagrangian and ADMM Subproblem Solutions

Formalization of the augmented Lagrangian $\mathcal{L}_\beta(u, v, w, y, z)$, the discrete
gradient adjoint $\nabla^\top$ and periodic Laplacian $\Delta = -\nabla^\top \nabla$, the 2D
discrete Fourier transform diagonalization and closed-form $u$-update, the pixelwise quadratic
closed-form $v$-update, and the pixelwise $\ell_1 - \alpha \ell_2$ proximal $w$-update (including
Lou and Yan's three-regime proximal lemma) from Section 2.2 of Bui, Lou, Park, and Xin,
*Weighted Anisotropic -- Isotropic Total Variation for Poisson Denoising* (`arXiv:2307.00439v1`).

## Main declarations

- `augLag`, `augLag_def`: augmented Lagrangian $\mathcal{L}_\beta(u, v, w, y, z)$ for the
  variable-splitting AITV Poisson denoising problem.
- `diffXAdj`, `diffYAdj`, `grad2DAdj`, `inner_grad2D_eq`, `laplacian2D`, `inner_laplacian2D_eq`,
  `inner_id_sub_laplacian2D_eq`: periodic backward finite-difference operators, discrete gradient
  adjoint $\nabla^\top$, and periodic discrete Laplacian $\Delta = -\nabla^\top \nabla$.
- `augLag_u_sub_eq`, `isMinOn_augLag_u_of_firstOrder`, `eq_of_isMinOn_augLag_u`: first-order
  optimality condition $\beta (I - \Delta) u^* = \beta v - y - \nabla^\top(z - \beta w)$ and
  global optimality / uniqueness for the $u$-subproblem.
- `dft2D`, `invDft2D`, `invDft2D_dft2D`, `dft2D_invDft2D`, `laplacianSymbol`,
  `one_le_laplacianSymbol`, `uUpdate`, `uUpdate_firstOrder`, `isMinOn_augLag_uUpdate`,
  `eq_uUpdate_of_isMinOn_augLag_u`: 2D discrete Fourier transform $\mathcal{F}$, Fourier
  multiplier diagonalization of $I - \Delta$, and closed-form DFT solution for the $u$-subproblem.
- `vUpdate`, `vUpdate_isPoissonDomain`, `vUpdate_isPositiveImage`, `isMinOn_augLag_vUpdate`,
  `eq_vUpdate_of_isMinOn_augLag_v`: closed-form quadratic formula for the $v$-subproblem and
  global optimality / uniqueness on `IsPoissonDomain f`.
- `wUpdate`, `isMinOn_augLag_wUpdate`, `lemma_prox_case1`, `lemma_prox_case2`,
  `lemma_prox_case3`: pixelwise $\ell_1 - \alpha \ell_2$ proximal $w$-update, global optimality
  for the $w$-subproblem, and Lou and Yan's three-regime proximal lemma.

## Source correspondence

Corresponds to `ICASSP.tex`, Section 2.2 (Numerical Algorithm):
- Augmented Lagrangian $\mathcal{L}_\beta(u, v, w, y, z)$ (`ICASSP.tex:125-130`).
- First-order optimality condition `\eqref{eq:first_order_u}` and 2D DFT closed-form solution
  `\eqref{eq:u_update}` for the $u$-subproblem `\eqref{eq:u_subprob}` (`ICASSP.tex:143-150`).
- Closed-form quadratic update `\eqref{eq:v_update}` for the $v$-subproblem `\eqref{eq:v_subprob}`
  (`ICASSP.tex:151-155`).
- Pixelwise proximal update `\eqref{eq:w_update}` for the $w$-subproblem `\eqref{eq:w_subprob}`
  and Lemma 1 (`\label{lemma:prox}`, `ICASSP.tex:156-185`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2307_00439

/-! ### 1. Augmented Lagrangian -/

section AugmentedLagrangian

/-- Augmented Lagrangian $\mathcal{L}_\beta(u, v, w, y, z)$ for the variable-splitting AITV
Poisson denoising problem with fidelity weight `lam`, AITV parameter `α`, and penalty `β`. -/
noncomputable def augLag {M N : ℕ} [NeZero M] [NeZero N]
    (lam α β : ℝ) (f u v : Image2D M N) (w : Grad2D M N)
    (y : Image2D M N) (z : Grad2D M N) : ℝ :=
  lam * poissonNegLogLik f v + gradL1Norm w - α * gradL21Norm w +
    ⟪y, u - v⟫_ℝ + (β / 2) * ‖u - v‖ ^ 2 +
    ⟪z, grad2D u - w⟫_ℝ + (β / 2) * ‖grad2D u - w‖ ^ 2

/-- Definitional unfolding of `augLag`. -/
theorem augLag_def {M N : ℕ} [NeZero M] [NeZero N]
    (lam α β : ℝ) (f u v : Image2D M N) (w : Grad2D M N)
    (y : Image2D M N) (z : Grad2D M N) :
    augLag lam α β f u v w y z =
      lam * poissonNegLogLik f v + gradL1Norm w - α * gradL21Norm w +
        ⟪y, u - v⟫_ℝ + (β / 2) * ‖u - v‖ ^ 2 +
        ⟪z, grad2D u - w⟫_ℝ + (β / 2) * ‖grad2D u - w‖ ^ 2 := rfl

end AugmentedLagrangian

/-! ### 2. Adjoint gradient, discrete Laplacian, and $u$-subproblem optimality -/

section LaplacianAndUSubproblem

/-- Periodic horizontal backward difference operator
$(\nabla_x^\top q)_{i,j} = q_{i, j - 1 \bmod N} - q_{i,j}$ on `Image2D M N`. -/
noncomputable def diffXAdj {M N : ℕ} [NeZero N] : Image2D M N →L[ℝ] Image2D M N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 fun p : Fin M × Fin N ↦ q (p.1, p.2 - 1) - q p
      map_add' := fun p q ↦ by ext x; simp; ring
      map_smul' := fun c p ↦ by ext x; simp; ring }

/-- Coordinate evaluation of `diffXAdj`. -/
@[simp, grind =]
theorem diffXAdj_apply {M N : ℕ} [NeZero N] (q : Image2D M N) (i : Fin M) (j : Fin N) :
    (diffXAdj q) (i, j) = q (i, j - 1) - q (i, j) := rfl

/-- Periodic vertical backward difference operator
$(\nabla_y^\top q)_{i,j} = q_{i - 1 \bmod M, j} - q_{i,j}$ on `Image2D M N`. -/
noncomputable def diffYAdj {M N : ℕ} [NeZero M] : Image2D M N →L[ℝ] Image2D M N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 fun p : Fin M × Fin N ↦ q (p.1 - 1, p.2) - q p
      map_add' := fun p q ↦ by ext x; simp; ring
      map_smul' := fun c p ↦ by ext x; simp; ring }

/-- Coordinate evaluation of `diffYAdj`. -/
@[simp, grind =]
theorem diffYAdj_apply {M N : ℕ} [NeZero M] (q : Image2D M N) (i : Fin M) (j : Fin N) :
    (diffYAdj q) (i, j) = q (i - 1, j) - q (i, j) := rfl

/-- Adjoint discrete divergence / transpose gradient operator
$\nabla^\top p = \nabla_x^\top p_1 + \nabla_y^\top p_2$ mapping `Grad2D M N` continuously and
linearly into `Image2D M N`. -/
noncomputable def grad2DAdj {M N : ℕ} [NeZero M] [NeZero N] : Grad2D M N →L[ℝ] Image2D M N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ diffXAdj p.fst + diffYAdj p.snd
      map_add' := fun p q ↦ by
        ext x
        simp [diffXAdj, diffYAdj]
        ring
      map_smul' := fun c p ↦ by
        ext x
        simp [diffXAdj, diffYAdj] }

/-- Evaluation of `grad2DAdj`. -/
theorem grad2DAdj_apply {M N : ℕ} [NeZero M] [NeZero N] (p : Grad2D M N) :
    grad2DAdj p = diffXAdj p.fst + diffYAdj p.snd := rfl

/-- Adjoint identity $\langle \nabla_x u, q \rangle = \langle u, \nabla_x^\top q \rangle$. -/
theorem inner_diffX_eq {M N : ℕ} [NeZero N] (u q : Image2D M N) :
    ⟪diffX u, q⟫_ℝ = ⟪u, diffXAdj q⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type, diffX_apply, diffXAdj_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ fun j ↦ ?_
  simp [add_sub_cancel_right]

/-- Adjoint identity $\langle \nabla_y u, q \rangle = \langle u, \nabla_y^\top q \rangle$. -/
theorem inner_diffY_eq {M N : ℕ} [NeZero M] (u q : Image2D M N) :
    ⟪diffY u, q⟫_ℝ = ⟪u, diffYAdj q⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type, diffY_apply, diffYAdj_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  nth_rw 2 [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin M)) _ _ fun i ↦ ?_
  simp [add_sub_cancel_right]

/-- Adjoint identity $\langle \nabla u, p \rangle = \langle u, \nabla^\top p \rangle$. -/
theorem inner_grad2D_eq {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) (p : Grad2D M N) :
    ⟪grad2D u, p⟫_ℝ = ⟪u, grad2DAdj p⟫_ℝ := by
  rw [grad2D_inner_eq, grad2D_fst, grad2D_snd, grad2DAdj_apply, inner_add_right,
    inner_diffX_eq, inner_diffY_eq]

/-- Periodic discrete Laplacian $\Delta = -\nabla^\top \nabla$ on `Image2D M N`. -/
noncomputable def laplacian2D {M N : ℕ} [NeZero M] [NeZero N] : Image2D M N →L[ℝ] Image2D M N :=
  -(grad2DAdj.comp grad2D)

/-- Evaluation of `laplacian2D`. -/
theorem laplacian2D_apply {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) :
    laplacian2D u = -grad2DAdj (grad2D u) := rfl

/-- Coordinate 5-point stencil of `laplacian2D`:
$(\Delta u)_{i,j} = u_{i,j+1} + u_{i,j-1} + u_{i+1,j} + u_{i-1,j} - 4 u_{i,j}$. -/
theorem laplacian2D_coord {M N : ℕ} [NeZero M] [NeZero N]
    (u : Image2D M N) (i : Fin M) (j : Fin N) :
    (laplacian2D u) (i, j) =
      u (i, j + 1) + u (i, j - 1) + u (i + 1, j) + u (i - 1, j) - 4 * u (i, j) := by
  simp only [laplacian2D_apply, PiLp.neg_apply, grad2DAdj_apply, PiLp.add_apply,
    diffXAdj_apply, diffYAdj_apply, grad2D_fst, grad2D_snd, diffX_apply, diffY_apply,
    sub_add_cancel]
  ring

/-- Negative semidefinite quadratic form of `laplacian2D`:
$\langle u, \Delta u \rangle = -\|\nabla u\|_2^2$. -/
theorem inner_laplacian2D_eq {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) :
    ⟪u, laplacian2D u⟫_ℝ = -‖grad2D u‖ ^ 2 := by
  rw [laplacian2D_apply, inner_neg_right, ← inner_grad2D_eq, real_inner_self_eq_norm_sq]

/-- Coercive quadratic form of $I - \Delta$:
$\langle u, (I - \Delta) u \rangle = \|u\|_2^2 + \|\nabla u\|_2^2$. -/
theorem inner_id_sub_laplacian2D_eq {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) :
    ⟪u, u - laplacian2D u⟫_ℝ = ‖u‖ ^ 2 + ‖grad2D u‖ ^ 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_laplacian2D_eq, sub_neg_eq_add]

/-- Exact quadratic expansion of the $u$-slice of `augLag` around any solution `u` of the
first-order optimality condition $\beta (I - \Delta) u = \beta v - y - \nabla^\top(z - \beta w)$. -/
theorem augLag_u_sub_eq {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} {f u u' v : Image2D M N} {w : Grad2D M N}
    {y : Image2D M N} {z : Grad2D M N}
    (hfo : β • (u - laplacian2D u) = β • v - y - grad2DAdj (z - β • w)) :
    augLag lam α β f u' v w y z - augLag lam α β f u v w y z =
      (β / 2) * (‖u' - u‖ ^ 2 + ‖grad2D (u' - u)‖ ^ 2) := by
  set d : Image2D M N := u' - u
  have hu' : u' = u + d := by simp [d]
  have h1 : ‖u' - v‖ ^ 2 - ‖u - v‖ ^ 2 = 2 * ⟪u - v, d⟫_ℝ + ‖d‖ ^ 2 := by
    rw [hu', add_sub_right_comm, norm_add_sq_real]
    ring
  have h2 : ‖grad2D u' - w‖ ^ 2 - ‖grad2D u - w‖ ^ 2 =
      2 * ⟪grad2D u - w, grad2D d⟫_ℝ + ‖grad2D d‖ ^ 2 := by
    rw [hu', map_add, add_sub_right_comm, norm_add_sq_real]
    ring
  have h3 : ⟪y, u' - v⟫_ℝ - ⟪y, u - v⟫_ℝ = ⟪y, d⟫_ℝ := by
    rw [hu', add_sub_right_comm, inner_add_right]
    ring
  have h4 : ⟪z, grad2D u' - w⟫_ℝ - ⟪z, grad2D u - w⟫_ℝ = ⟪z, grad2D d⟫_ℝ := by
    rw [hu', map_add, add_sub_right_comm, inner_add_right]
    ring
  have hlin : ⟪y, d⟫_ℝ + β * ⟪u - v, d⟫_ℝ + ⟪z, grad2D d⟫_ℝ + β * ⟪grad2D u - w, grad2D d⟫_ℝ =
      ⟪β • (u - laplacian2D u) - (β • v - y - grad2DAdj (z - β • w)), d⟫_ℝ := by
    have hz_d : ⟪z, grad2D d⟫_ℝ = ⟪grad2DAdj z, d⟫_ℝ :=
      ((real_inner_comm (grad2D d) z).trans (inner_grad2D_eq d z)).trans
        (real_inner_comm (grad2DAdj z) d)
    have hw_d : ⟪w, grad2D d⟫_ℝ = ⟪grad2DAdj w, d⟫_ℝ :=
      ((real_inner_comm (grad2D d) w).trans (inner_grad2D_eq d w)).trans
        (real_inner_comm (grad2DAdj w) d)
    have hgu_d : ⟪grad2D u, grad2D d⟫_ℝ = ⟪d, grad2DAdj (grad2D u)⟫_ℝ :=
      (real_inner_comm (grad2D d) (grad2D u)).trans (inner_grad2D_eq d (grad2D u))
    simp only [inner_sub_left, inner_smul_left, laplacian2D_apply, inner_neg_left,
      map_sub, map_smul, RCLike.conj_to_real, hz_d, hw_d, hgu_d]
    simp only [real_inner_comm d]
    ring
  rw [hfo, sub_self, inner_zero_left] at hlin
  calc augLag lam α β f u' v w y z - augLag lam α β f u v w y z
      = (⟪y, u' - v⟫_ℝ - ⟪y, u - v⟫_ℝ) +
          (β / 2) * (‖u' - v‖ ^ 2 - ‖u - v‖ ^ 2) +
          (⟪z, grad2D u' - w⟫_ℝ - ⟪z, grad2D u - w⟫_ℝ) +
          (β / 2) * (‖grad2D u' - w‖ ^ 2 - ‖grad2D u - w‖ ^ 2) := by
          simp only [augLag_def]
          ring
    _ = (⟪y, d⟫_ℝ + β * ⟪u - v, d⟫_ℝ + ⟪z, grad2D d⟫_ℝ + β * ⟪grad2D u - w, grad2D d⟫_ℝ) +
          (β / 2) * (‖d‖ ^ 2 + ‖grad2D d‖ ^ 2) := by
          rw [h1, h2, h3, h4]
          ring
    _ = (β / 2) * (‖u' - u‖ ^ 2 + ‖grad2D (u' - u)‖ ^ 2) := by
          rw [hlin, zero_add]

/-- Global optimality of any solution to the first-order condition
$\beta (I - \Delta) u = \beta v - y - \nabla^\top(z - \beta w)$ for the $u$-subproblem
when $\beta \ge 0$. -/
theorem isMinOn_augLag_u_of_firstOrder {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hβ : 0 ≤ β) {f u v : Image2D M N} {w : Grad2D M N}
    {y : Image2D M N} {z : Grad2D M N}
    (hfo : β • (u - laplacian2D u) = β • v - y - grad2DAdj (z - β • w)) :
    IsMinOn (fun u' ↦ augLag lam α β f u' v w y z) Set.univ u := by
  intro u' _
  simp only [Set.mem_ofPred_eq]
  have hdiff := augLag_u_sub_eq (lam := lam) (α := α) (f := f) (u' := u') hfo
  have hnonneg : 0 ≤ (β / 2) * (‖u' - u‖ ^ 2 + ‖grad2D (u' - u)‖ ^ 2) := by positivity
  rw [← sub_nonneg, hdiff]
  exact hnonneg

/-- Uniqueness of the global minimizer of the $u$-subproblem when $\beta > 0$ and `u` satisfies
the first-order optimality condition. -/
theorem eq_of_isMinOn_augLag_u {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hβ : 0 < β) {f u u' v : Image2D M N} {w : Grad2D M N}
    {y : Image2D M N} {z : Grad2D M N}
    (hfo : β • (u - laplacian2D u) = β • v - y - grad2DAdj (z - β • w))
    (hmin : IsMinOn (fun u'' ↦ augLag lam α β f u'' v w y z) Set.univ u') :
    u' = u := by
  have hle : augLag lam α β f u' v w y z ≤ augLag lam α β f u v w y z :=
    hmin (Set.mem_univ u)
  have hdiff := augLag_u_sub_eq (lam := lam) (α := α) (f := f) (u' := u') hfo
  have hsum_le : ‖u' - u‖ ^ 2 + ‖grad2D (u' - u)‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_sq : ‖u' - u‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖grad2D (u' - u)‖]
  have hnorm : ‖u' - u‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (u' - u)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end LaplacianAndUSubproblem

/-! ### 3. 2D Discrete Fourier Transform and closed-form $u$-update -/

section DiscreteFourierUUpdate

/-- Two-dimensional discrete Fourier transform $\mathcal{F}$ on `(ZMod M → ZMod N → ℂ)` obtained by
applying the 1D `ZMod.dft` along rows and columns. -/
noncomputable def dft2D {M N : ℕ} [NeZero M] [NeZero N]
    (Φ : ZMod M → ZMod N → ℂ) (ω₁ : ZMod M) (ω₂ : ZMod N) : ℂ :=
  ZMod.dft (fun i : ZMod M ↦ ZMod.dft (Φ i) ω₂) ω₁

/-- Two-dimensional inverse discrete Fourier transform $\mathcal{F}^{-1}$ on
`(ZMod M → ZMod N → ℂ)`. -/
noncomputable def invDft2D {M N : ℕ} [NeZero M] [NeZero N]
    (Ψ : ZMod M → ZMod N → ℂ) (i : ZMod M) (j : ZMod N) : ℂ :=
  (ZMod.dft.symm (fun ω₁ : ZMod M ↦ ZMod.dft.symm (Ψ ω₁) j)) i

/-- Left inverse identity $\mathcal{F}^{-1}(\mathcal{F} \Phi) = \Phi$. -/
@[simp]
theorem invDft2D_dft2D {M N : ℕ} [NeZero M] [NeZero N]
    (Φ : ZMod M → ZMod N → ℂ) (i : ZMod M) (j : ZMod N) :
    invDft2D (dft2D Φ) i j = Φ i j := by
  have h1 : (fun ω₁ : ZMod M ↦ ZMod.dft.symm (dft2D Φ ω₁) j) =
      fun ω₁ : ZMod M ↦ ZMod.dft (fun r : ZMod M ↦ Φ r j) ω₁ := by
    ext ω₁
    have hinner : dft2D Φ ω₁ =
        ZMod.dft (fun c : ZMod N ↦ ∑ r : ZMod M, ZMod.stdAddChar (-(r * ω₁)) * Φ r c) := by
      ext ω₂
      simp only [dft2D, ZMod.dft_def, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hinner, LinearEquiv.symm_apply_apply, ZMod.dft_apply]
    simp only [smul_eq_mul]
  simp only [invDft2D, h1, LinearEquiv.symm_apply_apply]

/-- Right inverse identity $\mathcal{F}(\mathcal{F}^{-1} \Psi) = \Psi$. -/
@[simp]
theorem dft2D_invDft2D {M N : ℕ} [NeZero M] [NeZero N]
    (Ψ : ZMod M → ZMod N → ℂ) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (invDft2D Ψ) ω₁ ω₂ = Ψ ω₁ ω₂ := by
  have h1 : (fun i : ZMod M ↦ ZMod.dft (invDft2D Ψ i) ω₂) =
      fun i : ZMod M ↦ ZMod.dft.symm (fun r : ZMod M ↦ Ψ r ω₂) i := by
    ext i
    have hinner : invDft2D Ψ i =
        ZMod.dft.symm (fun c : ZMod N ↦ (M : ℂ)⁻¹ * ∑ r : ZMod M,
          ZMod.stdAddChar (r * i) * Ψ r c) := by
      ext j
      simp only [invDft2D, ZMod.invDFT_def, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hinner, LinearEquiv.apply_symm_apply, ZMod.invDFT_apply]
    simp only [smul_eq_mul]
  simp only [dft2D, h1, LinearEquiv.apply_symm_apply]

/-- Conjugation symmetry of `ZMod.stdAddChar` under negation of frequency. -/
private lemma zmod_stdAddChar_neg_arg {N : ℕ} [NeZero N] (k : ZMod N) :
    ZMod.stdAddChar (-k) = star (ZMod.stdAddChar k) := by
  have hmul1 : ZMod.stdAddChar k * ZMod.stdAddChar (-k) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm1 : ‖ZMod.stdAddChar k‖ = 1 := by
    simp [ZMod.stdAddChar_apply]
  have hmul2 : ZMod.stdAddChar k * star (ZMod.stdAddChar k) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
    norm_num
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul1) (hmul1.trans hmul2.symm)

/-- 1D discrete Fourier shift property for `+ 1` on `ZMod N`. -/
private lemma zmod_dft_shift_add_one {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun j : ZMod N ↦ Φ (j + 1)) k = ZMod.stdAddChar k * ZMod.dft Φ k := by
  simp only [ZMod.dft_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j ↦ ?_
  simp only [Equiv.coe_addRight, smul_eq_mul]
  have hchar : ZMod.stdAddChar k * ZMod.stdAddChar (-((j + 1) * k)) =
      ZMod.stdAddChar (-(j * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← hchar]
  ring

/-- 1D discrete Fourier shift property for `- 1` on `ZMod N`. -/
private lemma zmod_dft_shift_sub_one {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun j : ZMod N ↦ Φ (j - 1)) k = star (ZMod.stdAddChar k) * ZMod.dft Φ k := by
  simp only [ZMod.dft_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply, smul_eq_mul]
  have hchar : ZMod.stdAddChar (-k) * ZMod.stdAddChar (-((j - 1) * k)) =
      ZMod.stdAddChar (-(j * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← zmod_stdAddChar_neg_arg, ← hchar]
  ring

/-- Canonical equivalence `Fin M ≃ ZMod M` for `[NeZero M]`. -/
def finZModEquiv (M : ℕ) [NeZero M] : Fin M ≃ ZMod M :=
  (ZMod.finEquiv (n := M)).toEquiv

@[simp]
lemma finZModEquiv_add_one {M : ℕ} [NeZero M] (i : Fin M) :
    finZModEquiv M (i + 1) = finZModEquiv M i + 1 := by
  simp [finZModEquiv, ZMod.finEquiv]

@[simp]
lemma finZModEquiv_sub_one {M : ℕ} [NeZero M] (i : Fin M) :
    finZModEquiv M (i - 1) = finZModEquiv M i - 1 := by
  have h := finZModEquiv_add_one (i - 1)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Embed a real image `u : Image2D M N` into a complex periodic grid `ZMod M → ZMod N → ℂ`. -/
noncomputable def imageToZModComplex {M N : ℕ} [NeZero M] [NeZero N]
    (u : Image2D M N) (i : ZMod M) (j : ZMod N) : ℂ :=
  (u ((finZModEquiv M).symm i, (finZModEquiv N).symm j) : ℂ)

/-- Project a complex periodic grid `ZMod M → ZMod N → ℂ` back to a real image `Image2D M N`. -/
noncomputable def zmodComplexToImage {M N : ℕ} [NeZero M] [NeZero N]
    (Φ : ZMod M → ZMod N → ℂ) : Image2D M N :=
  WithLp.toLp 2 fun p : Fin M × Fin N ↦ (Φ (finZModEquiv M p.1) (finZModEquiv N p.2)).re

@[simp]
private lemma zmodComplexToImage_imageToZModComplex {M N : ℕ} [NeZero M] [NeZero N]
    (u : Image2D M N) :
    zmodComplexToImage (imageToZModComplex u) = u := by
  ext ⟨i, j⟩
  simp [zmodComplexToImage, imageToZModComplex]

/-- 2D DFT of horizontal forward difference `diffX u`. -/
private lemma dft2D_diffX {M N : ℕ} [NeZero M] [NeZero N]
    (u : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex (diffX u)) ω₁ ω₂ =
      (ZMod.stdAddChar ω₂ - 1) * dft2D (imageToZModComplex u) ω₁ ω₂ := by
  have hshift : ∀ i : ZMod M, ZMod.dft (imageToZModComplex (diffX u) i) ω₂ =
      (ZMod.stdAddChar ω₂ - 1) * ZMod.dft (imageToZModComplex u i) ω₂ := by
    intro i
    have hfn : imageToZModComplex (diffX u) i =
        (fun j : ZMod N ↦ imageToZModComplex u i (j + 1)) - imageToZModComplex u i := by
      ext j
      simp only [imageToZModComplex, diffX_apply, Complex.ofReal_sub, Pi.sub_apply]
      have hidx : (finZModEquiv N).symm (j + 1) = (finZModEquiv N).symm j + 1 := by
        apply (finZModEquiv N).injective
        simp
      rw [hidx]
    rw [hfn, map_sub, Pi.sub_apply, zmod_dft_shift_add_one]
    ring
  simp only [dft2D, hshift, ZMod.dft_const_mul]

/-- 2D DFT of vertical forward difference `diffY u`. -/
private lemma dft2D_diffY {M N : ℕ} [NeZero M] [NeZero N]
    (u : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex (diffY u)) ω₁ ω₂ =
      (ZMod.stdAddChar ω₁ - 1) * dft2D (imageToZModComplex u) ω₁ ω₂ := by
  have hfn : (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex (diffY u) i) ω₂) =
      (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex u (i + 1)) ω₂) -
        (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex u i) ω₂) := by
    ext i
    have hrow : imageToZModComplex (diffY u) i =
        imageToZModComplex u (i + 1) - imageToZModComplex u i := by
      ext j
      simp only [imageToZModComplex, diffY_apply, Complex.ofReal_sub, Pi.sub_apply]
      have hidx : (finZModEquiv M).symm (i + 1) = (finZModEquiv M).symm i + 1 := by
        apply (finZModEquiv M).injective
        simp
      rw [hidx]
    rw [hrow, map_sub]
    rfl
  have hshift := zmod_dft_shift_add_one (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex u i) ω₂) ω₁
  simp only [dft2D, hfn, map_sub, Pi.sub_apply]
  rw [hshift]
  ring

/-- 2D DFT of horizontal backward difference `diffXAdj q`. -/
private lemma dft2D_diffXAdj {M N : ℕ} [NeZero M] [NeZero N]
    (q : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex (diffXAdj q)) ω₁ ω₂ =
      star (ZMod.stdAddChar ω₂ - 1) * dft2D (imageToZModComplex q) ω₁ ω₂ := by
  have hshift : ∀ i : ZMod M, ZMod.dft (imageToZModComplex (diffXAdj q) i) ω₂ =
      star (ZMod.stdAddChar ω₂ - 1) * ZMod.dft (imageToZModComplex q i) ω₂ := by
    intro i
    have hfn : imageToZModComplex (diffXAdj q) i =
        (fun j : ZMod N ↦ imageToZModComplex q i (j - 1)) - imageToZModComplex q i := by
      ext j
      simp only [imageToZModComplex, diffXAdj_apply, Complex.ofReal_sub, Pi.sub_apply]
      have hidx : (finZModEquiv N).symm (j - 1) = (finZModEquiv N).symm j - 1 := by
        apply (finZModEquiv N).injective
        simp
      rw [hidx]
    rw [hfn, map_sub, Pi.sub_apply, zmod_dft_shift_sub_one, star_sub, star_one]
    ring
  simp only [dft2D, hshift, ZMod.dft_const_mul]

/-- 2D DFT of vertical backward difference `diffYAdj q`. -/
private lemma dft2D_diffYAdj {M N : ℕ} [NeZero M] [NeZero N]
    (q : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex (diffYAdj q)) ω₁ ω₂ =
      star (ZMod.stdAddChar ω₁ - 1) * dft2D (imageToZModComplex q) ω₁ ω₂ := by
  have hfn : (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex (diffYAdj q) i) ω₂) =
      (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex q (i - 1)) ω₂) -
        (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex q i) ω₂) := by
    ext i
    have hrow : imageToZModComplex (diffYAdj q) i =
        imageToZModComplex q (i - 1) - imageToZModComplex q i := by
      ext j
      simp only [imageToZModComplex, diffYAdj_apply, Complex.ofReal_sub, Pi.sub_apply]
      have hidx : (finZModEquiv M).symm (i - 1) = (finZModEquiv M).symm i - 1 := by
        apply (finZModEquiv M).injective
        simp
      rw [hidx]
    rw [hrow, map_sub]
    rfl
  have hshift := zmod_dft_shift_sub_one (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex q i) ω₂) ω₁
  simp only [dft2D, hfn, map_sub, Pi.sub_apply]
  rw [hshift, star_sub, star_one]
  ring

/-- 2D DFT linearity under image addition and real scalar multiplication. -/
private lemma dft2D_add {M N : ℕ} [NeZero M] [NeZero N]
    (u v : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex (u + v)) ω₁ ω₂ =
      dft2D (imageToZModComplex u) ω₁ ω₂ + dft2D (imageToZModComplex v) ω₁ ω₂ := by
  have hfn : (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex (u + v) i) ω₂) =
      (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex u i) ω₂) +
        (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex v i) ω₂) := by
    ext i
    have hrow : imageToZModComplex (u + v) i =
        imageToZModComplex u i + imageToZModComplex v i := by
      ext j; simp [imageToZModComplex]
    rw [hrow, map_add]
    rfl
  simp only [dft2D, hfn, map_add, Pi.add_apply]

private lemma dft2D_smul {M N : ℕ} [NeZero M] [NeZero N]
    (c : ℝ) (u : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex (c • u)) ω₁ ω₂ =
      (c : ℂ) * dft2D (imageToZModComplex u) ω₁ ω₂ := by
  have hfn : (fun i : ZMod M ↦ ZMod.dft (imageToZModComplex (c • u) i) ω₂) =
      (fun i : ZMod M ↦ (c : ℂ) * ZMod.dft (imageToZModComplex u i) ω₂) := by
    ext i
    have hrow : imageToZModComplex (c • u) i =
        (fun j : ZMod N ↦ (c : ℂ) * imageToZModComplex u i j) := by
      ext j; simp [imageToZModComplex]
    rw [hrow, ZMod.dft_const_mul]
  simp only [dft2D, hfn, ZMod.dft_const_mul]

/-- Real-valued Fourier multiplier symbol of the operator $I - \Delta$ at frequency
$(\omega_1, \omega_2) \in \mathbb{Z}/M\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z}$:
$D(\omega_1, \omega_2) = 1 + |\psi_N(\omega_2) - 1|^2 + |\psi_M(\omega_1) - 1|^2$. -/
noncomputable def laplacianSymbol {M N : ℕ} [NeZero M] [NeZero N]
    (ω₁ : ZMod M) (ω₂ : ZMod N) : ℝ :=
  1 + Complex.normSq (ZMod.stdAddChar ω₂ - 1) + Complex.normSq (ZMod.stdAddChar ω₁ - 1)

/-- Strict positivity bound $1 \le D(\omega_1, \omega_2)$ for the Fourier symbol of $I - \Delta$. -/
theorem one_le_laplacianSymbol {M N : ℕ} [NeZero M] [NeZero N]
    (ω₁ : ZMod M) (ω₂ : ZMod N) :
    1 ≤ laplacianSymbol ω₁ ω₂ := by
  rw [laplacianSymbol]
  linarith [Complex.normSq_nonneg (ZMod.stdAddChar ω₂ - 1),
    Complex.normSq_nonneg (ZMod.stdAddChar ω₁ - 1)]

/-- Diagonalization of $I - \Delta$ by the 2D discrete Fourier transform:
$\mathcal{F}((I - \Delta)u)(\omega_1, \omega_2) =
D(\omega_1, \omega_2)\mathcal{F}(u)(\omega_1, \omega_2)$. -/
theorem dft2D_id_sub_laplacian2D {M N : ℕ} [NeZero M] [NeZero N]
    (u : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex (u - laplacian2D u)) ω₁ ω₂ =
      (laplacianSymbol ω₁ ω₂ : ℂ) * dft2D (imageToZModComplex u) ω₁ ω₂ := by
  have heq : u - laplacian2D u = u + (diffXAdj (diffX u) + diffYAdj (diffY u)) := by
    rw [sub_eq_add_neg, laplacian2D_apply, neg_neg, grad2DAdj_apply, grad2D_fst, grad2D_snd]
  rw [heq, dft2D_add, dft2D_add, dft2D_diffXAdj, dft2D_diffX, dft2D_diffYAdj, dft2D_diffY,
    laplacianSymbol]
  push_cast
  have h2 : star (ZMod.stdAddChar ω₂ - 1) * (ZMod.stdAddChar ω₂ - 1) =
      (Complex.normSq (ZMod.stdAddChar ω₂ - 1) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have h1 : star (ZMod.stdAddChar ω₁ - 1) * (ZMod.stdAddChar ω₁ - 1) =
      (Complex.normSq (ZMod.stdAddChar ω₁ - 1) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  calc dft2D (imageToZModComplex u) ω₁ ω₂ +
        (star (ZMod.stdAddChar ω₂ - 1) * ((ZMod.stdAddChar ω₂ - 1) *
            dft2D (imageToZModComplex u) ω₁ ω₂) +
          star (ZMod.stdAddChar ω₁ - 1) * ((ZMod.stdAddChar ω₁ - 1) *
            dft2D (imageToZModComplex u) ω₁ ω₂))
      = (1 + star (ZMod.stdAddChar ω₂ - 1) * (ZMod.stdAddChar ω₂ - 1) +
          star (ZMod.stdAddChar ω₁ - 1) * (ZMod.stdAddChar ω₁ - 1)) *
          dft2D (imageToZModComplex u) ω₁ ω₂ := by ring
    _ = (1 + (Complex.normSq (ZMod.stdAddChar ω₂ - 1) : ℂ) +
          (Complex.normSq (ZMod.stdAddChar ω₁ - 1) : ℂ)) *
          dft2D (imageToZModComplex u) ω₁ ω₂ := by rw [h2, h1]

/-- Closed-form 2D DFT solution `\eqref{eq:u_update}` to the $u$-subproblem:
$$u^* = \mathrm{Re}\mathcal{F}^{-1}\!\left(\frac{\mathcal{F}(\beta v - y) -
\mathcal{F}(\nabla)^* \circ \mathcal{F}(z - \beta w)}{\beta \mathcal{F}(I - \Delta)}\right).$$ -/
noncomputable def uUpdate {M N : ℕ} [NeZero M] [NeZero N]
    (β : ℝ) (v : Image2D M N) (w : Grad2D M N)
    (y : Image2D M N) (z : Grad2D M N) : Image2D M N :=
  let rhs : Image2D M N := β • v - y - grad2DAdj (z - β • w)
  zmodComplexToImage (invDft2D fun ω₁ ω₂ ↦
    dft2D (imageToZModComplex rhs) ω₁ ω₂ / ((β : ℂ) * (laplacianSymbol ω₁ ω₂ : ℂ)))

/-- Conjugation symmetry of the 2D DFT of a real image:
$\mathcal{F}(u)(-\omega_1, -\omega_2) = \overline{\mathcal{F}(u)(\omega_1, \omega_2)}$. -/
private lemma dft2D_real_neg {M N : ℕ} [NeZero M] [NeZero N]
    (u : Image2D M N) (ω₁ : ZMod M) (ω₂ : ZMod N) :
    dft2D (imageToZModComplex u) (-ω₁) (-ω₂) = star (dft2D (imageToZModComplex u) ω₁ ω₂) := by
  simp only [dft2D, ZMod.dft_def, smul_eq_mul, star_sum, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : ZMod.stdAddChar (-(r * -ω₁)) = star (ZMod.stdAddChar (-(r * ω₁))) := by
    rw [← zmod_stdAddChar_neg_arg]
    congr 1; ring
  have h2 : ZMod.stdAddChar (-(c * -ω₂)) = star (ZMod.stdAddChar (-(c * ω₂))) := by
    rw [← zmod_stdAddChar_neg_arg]
    congr 1; ring
  have h3 : star (imageToZModComplex u r c) = imageToZModComplex u r c := by
    simp [imageToZModComplex]
  rw [h1, h2, h3]

/-- Conjugation symmetry of `laplacianSymbol`:
$D(-\omega_1, -\omega_2) = D(\omega_1, \omega_2)$. -/
private lemma laplacianSymbol_neg {M N : ℕ} [NeZero M] [NeZero N]
    (ω₁ : ZMod M) (ω₂ : ZMod N) :
    laplacianSymbol (-ω₁) (-ω₂) = laplacianSymbol ω₁ ω₂ := by
  have h1 : Complex.normSq (ZMod.stdAddChar (-ω₁) - 1) =
      Complex.normSq (ZMod.stdAddChar ω₁ - 1) := by
    rw [zmod_stdAddChar_neg_arg, ← Complex.normSq_conj, Complex.star_def, map_sub, map_one,
      Complex.conj_conj]
  have h2 : Complex.normSq (ZMod.stdAddChar (-ω₂) - 1) =
      Complex.normSq (ZMod.stdAddChar ω₂ - 1) := by
    rw [zmod_stdAddChar_neg_arg, ← Complex.normSq_conj, Complex.star_def, map_sub, map_one,
      Complex.conj_conj]
  simp only [laplacianSymbol, h1, h2]

/-- If a complex spectrum $\Psi$ satisfies Hermitian symmetry $\Psi(-\omega_1, -\omega_2) =
\overline{\Psi(\omega_1, \omega_2)}$, then $\mathcal{F}^{-1}(\Psi)$ is purely real at every
grid point. -/
private lemma invDft2D_conj_eq_self {M N : ℕ} [NeZero M] [NeZero N]
    {Ψ : ZMod M → ZMod N → ℂ}
    (hsym : ∀ ω₁ ω₂, Ψ (-ω₁) (-ω₂) = star (Ψ ω₁ ω₂))
    (i : ZMod M) (j : ZMod N) :
    star (invDft2D Ψ i j) = invDft2D Ψ i j := by
  simp only [invDft2D, ZMod.invDFT_def, smul_eq_mul, star_mul', star_inv₀, star_natCast,
    star_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun ω₁ ↦ ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun ω₂ ↦ ?_
  simp only [Equiv.neg_apply, hsym ω₁ ω₂]
  have h1 : star (ZMod.stdAddChar (ω₁ * i)) = ZMod.stdAddChar (-ω₁ * i) := by
    rw [show (-ω₁ * i : ZMod M) = -(ω₁ * i) by ring, zmod_stdAddChar_neg_arg]
  have h2 : star (ZMod.stdAddChar (ω₂ * j)) = ZMod.stdAddChar (-ω₂ * j) := by
    rw [show (-ω₂ * j : ZMod N) = -(ω₂ * j) by ring, zmod_stdAddChar_neg_arg]
  rw [h1, h2]

/-- The closed-form 2D DFT update `uUpdate` satisfies the exact first-order optimality condition
`\eqref{eq:first_order_u}`: $\beta (I - \Delta) u^* = \beta v - y - \nabla^\top(z - \beta w)$
whenever $\beta \ne 0$. -/
theorem uUpdate_firstOrder {M N : ℕ} [NeZero M] [NeZero N]
    {β : ℝ} (hβ : β ≠ 0) (v : Image2D M N) (w : Grad2D M N)
    (y : Image2D M N) (z : Grad2D M N) :
    β • (uUpdate β v w y z - laplacian2D (uUpdate β v w y z)) =
      β • v - y - grad2DAdj (z - β • w) := by
  set rhs : Image2D M N := β • v - y - grad2DAdj (z - β • w)
  let Ψ : ZMod M → ZMod N → ℂ := fun ω₁ ω₂ ↦
    dft2D (imageToZModComplex rhs) ω₁ ω₂ / ((β : ℂ) * (laplacianSymbol ω₁ ω₂ : ℂ))
  have hsym : ∀ ω₁ ω₂, Ψ (-ω₁) (-ω₂) = star (Ψ ω₁ ω₂) := by
    intro ω₁ ω₂
    simp only [Ψ, dft2D_real_neg, laplacianSymbol_neg, star_div₀, star_mul', Complex.star_def,
      Complex.conj_ofReal]
  have himg : imageToZModComplex (uUpdate β v w y z) = invDft2D Ψ := by
    ext i j
    have hreal : star (invDft2D Ψ i j) = invDft2D Ψ i j := invDft2D_conj_eq_self hsym i j
    have him : (invDft2D Ψ i j).im = 0 := by
      have him' := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at him'
      linarith
    simp only [uUpdate, zmodComplexToImage, imageToZModComplex, Equiv.apply_symm_apply]
    exact Complex.ext rfl him.symm
  have hdft_eq : ∀ ω₁ ω₂,
      dft2D (imageToZModComplex (β • (uUpdate β v w y z - laplacian2D (uUpdate β v w y z))))
        ω₁ ω₂ = dft2D (imageToZModComplex rhs) ω₁ ω₂ := by
    intro ω₁ ω₂
    rw [dft2D_smul, dft2D_id_sub_laplacian2D, himg, dft2D_invDft2D]
    have hsym_ne : (laplacianSymbol ω₁ ω₂ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [one_le_laplacianSymbol ω₁ ω₂])
    have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    dsimp [Ψ]
    field_simp [hβ_ne, hsym_ne]
  have hgrid : imageToZModComplex (β • (uUpdate β v w y z - laplacian2D (uUpdate β v w y z))) =
      imageToZModComplex rhs := by
    ext i j
    rw [← invDft2D_dft2D (imageToZModComplex
        (β • (uUpdate β v w y z - laplacian2D (uUpdate β v w y z)))) i j,
      ← invDft2D_dft2D (imageToZModComplex rhs) i j]
    simp only [invDft2D, ZMod.invDFT_def, smul_eq_mul, hdft_eq]
  rw [← zmodComplexToImage_imageToZModComplex
      (β • (uUpdate β v w y z - laplacian2D (uUpdate β v w y z))),
    ← zmodComplexToImage_imageToZModComplex rhs, hgrid]

/-- `uUpdate β v w y z` is a global minimizer of the $u$-subproblem `\eqref{eq:u_subprob}`
whenever $\beta > 0$. -/
theorem isMinOn_augLag_uUpdate {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hβ : 0 < β) (f v : Image2D M N) (w : Grad2D M N)
    (y : Image2D M N) (z : Grad2D M N) :
    IsMinOn (fun u' ↦ augLag lam α β f u' v w y z) Set.univ (uUpdate β v w y z) :=
  isMinOn_augLag_u_of_firstOrder hβ.le (uUpdate_firstOrder hβ.ne' v w y z)

/-- `uUpdate β v w y z` is the unique global minimizer of the $u$-subproblem
whenever $\beta > 0$. -/
theorem eq_uUpdate_of_isMinOn_augLag_u {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hβ : 0 < β) {f u' v : Image2D M N} {w : Grad2D M N}
    {y : Image2D M N} {z : Grad2D M N}
    (hmin : IsMinOn (fun u'' ↦ augLag lam α β f u'' v w y z) Set.univ u') :
    u' = uUpdate β v w y z :=
  eq_of_isMinOn_augLag_u hβ (uUpdate_firstOrder hβ.ne' v w y z) hmin

end DiscreteFourierUUpdate

/-! ### 4. Closed-form $v$-subproblem solution -/

section VSubproblem

/-- Closed-form quadratic update `\eqref{eq:v_update}` for the $v$-subproblem:
$$v^* = \frac{r + \sqrt{r^2 + 4 \lambda \beta f}}{2 \beta}, \qquad
r = \beta u + y - \lambda \mathbbm{1}.$$ -/
noncomputable def vUpdate {M N : ℕ} (lam β : ℝ) (f u y : Image2D M N) : Image2D M N :=
  WithLp.toLp 2 fun p : Fin M × Fin N ↦
    let r := β * u p + y p - lam
    (r + Real.sqrt (r ^ 2 + 4 * lam * β * f p)) / (2 * β)

/-- Pixelwise evaluation of `vUpdate`. -/
@[simp, grind =]
theorem vUpdate_apply {M N : ℕ} (lam β : ℝ) (f u y : Image2D M N) (p : Fin M × Fin N) :
    vUpdate lam β f u y p =
      let r := β * u p + y p - lam
      (r + Real.sqrt (r ^ 2 + 4 * lam * β * f p)) / (2 * β) := by
  simp [vUpdate]

/-- When $\lambda > 0$, $\beta > 0$, and $f \ge 0$, `vUpdate lam β f u y` lies in the Poisson
likelihood domain `IsPoissonDomain f` (nonnegative everywhere and strictly positive wherever
$f_p > 0$). -/
theorem vUpdate_isPoissonDomain {M N : ℕ} {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {f : Image2D M N} (hf : ∀ p : Fin M × Fin N, 0 ≤ f p) (u y : Image2D M N) :
    IsPoissonDomain f (vUpdate lam β f u y) := by
  intro p
  set r : ℝ := β * u p + y p - lam
  have hdisc : r ^ 2 ≤ r ^ 2 + 4 * lam * β * f p := by
    have : 0 ≤ 4 * lam * β * f p := by positivity [hf p]
    linarith
  have habs_le : |r| ≤ Real.sqrt (r ^ 2 + 4 * lam * β * f p) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc
  have hnum_nonneg : 0 ≤ r + Real.sqrt (r ^ 2 + 4 * lam * β * f p) := by
    linarith [neg_abs_le r]
  refine ⟨div_nonneg hnum_nonneg (by positivity), fun hfp ↦ ?_⟩
  have hdisc_lt : r ^ 2 < r ^ 2 + 4 * lam * β * f p := by
    have : 0 < 4 * lam * β * f p := by positivity
    linarith
  have habs_lt : |r| < Real.sqrt (r ^ 2 + 4 * lam * β * f p) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) hdisc_lt
  have hnum_pos : 0 < r + Real.sqrt (r ^ 2 + 4 * lam * β * f p) := by
    linarith [neg_abs_le r]
  exact div_pos hnum_pos (by positivity)

/-- When $\lambda > 0$, $\beta > 0$, and $f > 0$ everywhere, `vUpdate lam β f u y` is strictly
positive at every pixel. -/
theorem vUpdate_isPositiveImage {M N : ℕ} {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {f : Image2D M N} (hf : IsPositiveImage f) (u y : Image2D M N) :
    IsPositiveImage (vUpdate lam β f u y) :=
  fun p ↦ (vUpdate_isPoissonDomain hlam hβ (fun q ↦ (hf q).le) u y p).2 (hf p)

/-- Scalar quadratic root identity satisfied by
$t^* = (r + \sqrt{r^2 + 4\lambda\beta c}) / (2\beta)$ when $c \ge 0$ and $\lambda, \beta > 0$:
$\beta (t^*)^2 - r t^* - \lambda c = 0$. -/
private lemma vUpdate_quad_eq {lam β r c : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 ≤ c) :
    let t := (r + Real.sqrt (r ^ 2 + 4 * lam * β * c)) / (2 * β)
    β * t ^ 2 - r * t - lam * c = 0 := by
  intro t
  have hdisc_nonneg : 0 ≤ r ^ 2 + 4 * lam * β * c := by positivity
  have hsq : Real.sqrt (r ^ 2 + 4 * lam * β * c) ^ 2 = r ^ 2 + 4 * lam * β * c :=
    Real.sq_sqrt hdisc_nonneg
  have harg : r ^ 2 + β * lam * c * 4 = r ^ 2 + 4 * lam * β * c := by ring
  have hsq' : Real.sqrt (r ^ 2 + β * lam * c * 4) ^ 2 = r ^ 2 + β * lam * c * 4 := by
    rw [harg, hsq]
  dsimp [t]
  have hβ_ne : β ≠ 0 := hβ.ne'
  field_simp [hβ_ne]
  ring_nf
  linarith [hsq']

/-- Scalar 1D lower bound for the pixelwise $v$-subproblem objective
$\phi(t) = \lambda (t - c \log t) - y_0 t + \frac{\beta}{2}(t - u_0)^2$ on the Poisson domain
$t \ge 0$ ($t > 0$ if $c > 0$). -/
private lemma vSubproblem_pixel_sub_ge {lam β c u₀ y₀ t' : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 ≤ c) (ht'0 : 0 ≤ t') (ht'c : 0 < c → 0 < t') :
    let r := β * u₀ + y₀ - lam
    let t := (r + Real.sqrt (r ^ 2 + 4 * lam * β * c)) / (2 * β)
    (β / 2) * (t' - t) ^ 2 ≤
      (lam * (t' - c * Real.log t') - y₀ * t' + (β / 2) * (t' - u₀) ^ 2) -
        (lam * (t - c * Real.log t) - y₀ * t + (β / 2) * (t - u₀) ^ 2) := by
  intro r t
  have hquad := vUpdate_quad_eq (r := r) hlam hβ hc
  dsimp [t] at hquad
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · dsimp [t]
    simp only [mul_zero, add_zero, zero_mul, sub_zero]
    rcases le_or_gt r 0 with hr | hr
    · have ht0 : (r + Real.sqrt (r ^ 2)) / (2 * β) = 0 := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hr]
        ring
      rw [ht0]
      have hr_le : 0 ≤ -r := neg_nonneg.mpr hr
      have hmul_nonneg : 0 ≤ (-r) * t' := mul_nonneg hr_le ht'0
      dsimp [r] at hmul_nonneg
      nlinarith
    · have ht_eq : (r + Real.sqrt (r ^ 2)) / (2 * β) = r / β := by
        rw [Real.sqrt_sq hr.le]
        field_simp [hβ.ne']
        ring
      rw [ht_eq]
      have hβt : β * (r / β) = β * u₀ + y₀ - lam := by
        dsimp [r]
        field_simp [hβ.ne']
      have hid : (lam * t' - y₀ * t' + (β / 2) * (t' - u₀) ^ 2) -
          (lam * (r / β) - y₀ * (r / β) + (β / 2) * (r / β - u₀) ^ 2) -
          (β / 2) * (t' - r / β) ^ 2 =
          (lam - y₀ - β * u₀ + β * (r / β)) * (t' - r / β) := by ring
      rw [hβt] at hid
      linarith [show (lam - y₀ - β * u₀ + (β * u₀ + y₀ - lam)) * (t' - r / β) = 0 by ring]
  · have ht'_pos : 0 < t' := ht'c hcpos
    have hdisc_lt : r ^ 2 < r ^ 2 + 4 * lam * β * c := by
      have : 0 < 4 * lam * β * c := by positivity
      linarith
    have habs_lt : |r| < Real.sqrt (r ^ 2 + 4 * lam * β * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg r) hdisc_lt
    have ht_pos : 0 < t := by
      dsimp [t]
      have : 0 < r + Real.sqrt (r ^ 2 + 4 * lam * β * c) := by linarith [neg_abs_le r]
      exact div_pos this (by positivity)
    have hfo : lam * (1 - c / t) - y₀ + β * (t - u₀) = 0 := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have h1 : t * (lam * (1 - c / t) - y₀ + β * (t - u₀)) = β * t ^ 2 - r * t - lam * c := by
        dsimp [r]
        field_simp [ht_ne]
        ring
      exact (mul_eq_zero.mp (h1.trans hquad)).resolve_left ht_ne
    have hlog : Real.log t' - Real.log t ≤ (t' - t) / t := by
      have h := Real.log_le_sub_one_of_pos (div_pos ht'_pos ht_pos)
      rw [Real.log_div ht'_pos.ne' ht_pos.ne'] at h
      have hdiv : t' / t - 1 = (t' - t) / t := by field_simp [ht_pos.ne']
      linarith
    have hkl : 0 ≤ (c / t) * (t' - t) - c * (Real.log t' - Real.log t) := by
      have hmul : c * (Real.log t' - Real.log t) ≤ c * ((t' - t) / t) :=
        mul_le_mul_of_nonneg_left hlog hcpos.le
      have hct : c * ((t' - t) / t) = (c / t) * (t' - t) := by ring
      linarith
    have hlam_kl : 0 ≤ lam * ((t' - t) - c * (Real.log t' - Real.log t)) -
        lam * (1 - c / t) * (t' - t) := by
      have hdiff_eq : lam * ((t' - t) - c * (Real.log t' - Real.log t)) -
          lam * (1 - c / t) * (t' - t) =
          lam * ((c / t) * (t' - t) - c * (Real.log t' - Real.log t)) := by ring
      rw [hdiff_eq]
      exact mul_nonneg hlam.le hkl
    have hquad_id : (lam * (t' - c * Real.log t') - y₀ * t' + (β / 2) * (t' - u₀) ^ 2) -
        (lam * (t - c * Real.log t) - y₀ * t + (β / 2) * (t - u₀) ^ 2) -
        (β / 2) * (t' - t) ^ 2 =
        (lam * ((t' - t) - c * (Real.log t' - Real.log t)) - lam * (1 - c / t) * (t' - t)) +
          (lam * (1 - c / t) - y₀ + β * (t - u₀)) * (t' - t) := by ring
    rw [hfo, zero_mul, add_zero] at hquad_id
    linarith

/-- Strong convexity / quadratic growth bound for the $v$-subproblem on `IsPoissonDomain f`:
$$\mathcal{L}_\beta(u, v', w, y, z) - \mathcal{L}_\beta(u, v^*, w, y, z) \ge
\frac{\beta}{2}\|v' - v^*\|_2^2$$
for every $v' \in \mathrm{IsPoissonDomain}(f)$. -/
theorem augLag_v_sub_ge {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {f : Image2D M N} (hf : ∀ p : Fin M × Fin N, 0 ≤ f p)
    (u : Image2D M N) (w : Grad2D M N) (y : Image2D M N) (z : Grad2D M N)
    {v' : Image2D M N} (hv' : IsPoissonDomain f v') :
    (β / 2) * ‖v' - vUpdate lam β f u y‖ ^ 2 ≤
      augLag lam α β f u v' w y z - augLag lam α β f u (vUpdate lam β f u y) w y z := by
  set v : Image2D M N := vUpdate lam β f u y
  have hnorm_diff : ‖v' - v‖ ^ 2 =
      ∑ p : Fin M × Fin N, (v' p - v p) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [PiLp.sub_apply]
  have haug_diff : augLag lam α β f u v' w y z - augLag lam α β f u v w y z =
      ∑ p : Fin M × Fin N,
        ((lam * (v' p - f p * Real.log (v' p)) - y p * v' p + (β / 2) * (v' p - u p) ^ 2) -
          (lam * (v p - f p * Real.log (v p)) - y p * v p + (β / 2) * (v p - u p) ^ 2)) := by
    simp only [augLag_def, poissonNegLogLik_def, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
    calc (∑ i, lam * (v' i - f i * Real.log (v' i))) + gradL1Norm w - α * gradL21Norm w +
          (∑ i, (u i - v' i) * y i) + (∑ i, β / 2 * (u i - v' i) ^ 2) +
          ⟪z, grad2D u - w⟫_ℝ + (β / 2) * ‖grad2D u - w‖ ^ 2 -
          ((∑ i, lam * (v i - f i * Real.log (v i))) + gradL1Norm w - α * gradL21Norm w +
          (∑ i, (u i - v i) * y i) + (∑ i, β / 2 * (u i - v i) ^ 2) +
          ⟪z, grad2D u - w⟫_ℝ + (β / 2) * ‖grad2D u - w‖ ^ 2)
        = (∑ i, (lam * (v' i - f i * Real.log (v' i)) -
            lam * (v i - f i * Real.log (v i)))) +
          (∑ i, ((u i - v' i) * y i - (u i - v i) * y i)) +
          (∑ i, (β / 2 * (u i - v' i) ^ 2 - β / 2 * (u i - v i) ^ 2)) := by
          simp only [Finset.sum_sub_distrib]
          ring
      _ = ∑ p, ((lam * (v' p - f p * Real.log (v' p)) - y p * v' p + (β / 2) * (v' p - u p) ^ 2) -
            (lam * (v p - f p * Real.log (v p)) - y p * v p + (β / 2) * (v p - u p) ^ 2)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
  rw [hnorm_diff, haug_diff, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact vSubproblem_pixel_sub_ge hlam hβ (hf p) (hv' p).1 (hv' p).2

/-- Global optimality of `vUpdate lam β f u y` on `IsPoissonDomain f` for the $v$-subproblem
`\eqref{eq:v_subprob}`. -/
theorem isMinOn_augLag_vUpdate {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {f : Image2D M N} (hf : ∀ p : Fin M × Fin N, 0 ≤ f p)
    (u : Image2D M N) (w : Grad2D M N) (y : Image2D M N) (z : Grad2D M N) :
    IsMinOn (fun v' ↦ augLag lam α β f u v' w y z) {v' | IsPoissonDomain f v'}
      (vUpdate lam β f u y) := by
  intro v' hv'
  simp only [Set.mem_ofPred_eq] at hv' ⊢
  have hge := augLag_v_sub_ge (α := α) (w := w) (z := z) hlam hβ hf u y hv'
  have hnonneg : 0 ≤ (β / 2) * ‖v' - vUpdate lam β f u y‖ ^ 2 := by positivity
  rw [← sub_nonneg]
  exact le_trans hnonneg hge

/-- Uniqueness of the global minimizer of the $v$-subproblem on `IsPoissonDomain f`. -/
theorem eq_vUpdate_of_isMinOn_augLag_v {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {f : Image2D M N} (hf : ∀ p : Fin M × Fin N, 0 ≤ f p)
    (u : Image2D M N) (w : Grad2D M N) (y : Image2D M N) (z : Grad2D M N)
    {v' : Image2D M N} (hv' : IsPoissonDomain f v')
    (hmin : IsMinOn (fun v'' ↦ augLag lam α β f u v'' w y z) {v'' | IsPoissonDomain f v''} v') :
    v' = vUpdate lam β f u y := by
  have hmem : vUpdate lam β f u y ∈ {v'' | IsPoissonDomain f v''} :=
    vUpdate_isPoissonDomain hlam hβ hf u y
  have hle : augLag lam α β f u v' w y z ≤ augLag lam α β f u (vUpdate lam β f u y) w y z :=
    hmin hmem
  have hge := augLag_v_sub_ge (α := α) (w := w) (z := z) hlam hβ hf u y hv'
  have hnorm_sq : ‖v' - vUpdate lam β f u y‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖v' - vUpdate lam β f u y‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (v' - vUpdate lam β f u y)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end VSubproblem

/-! ### 5. Pixelwise proximal $w$-subproblem solution and Lemma 1 (`lemma:prox`) -/

section WSubproblem

/-- Pixelwise closed-form update `\eqref{eq:w_update}` for the $w$-subproblem:
$$(w_{i,j})_{k+1} = \mathrm{prox}\!\left((\nabla u_{k+1})_{i,j} + \frac{(z_k)_{i,j}}{\beta_k},
\alpha, \frac{1}{\beta_k}\right).$$ -/
noncomputable def wUpdate {M N : ℕ} [NeZero M] [NeZero N]
    (α β : ℝ) (u : Image2D M N) (z : Grad2D M N) : Grad2D M N :=
  let q : Grad2D M N := grad2D u + (1 / β) • z
  WithLp.toLp 2
    (WithLp.toLp 2 fun p : Fin M × Fin N ↦
        Optimization.l1SubL2Prox (gradPixel q p.1 p.2) α (1 / β) 0,
      WithLp.toLp 2 fun p : Fin M × Fin N ↦
        Optimization.l1SubL2Prox (gradPixel q p.1 p.2) α (1 / β) 1)

/-- Pixelwise vector identity for `wUpdate`. -/
@[simp]
theorem gradPixel_wUpdate {M N : ℕ} [NeZero M] [NeZero N]
    (α β : ℝ) (u : Image2D M N) (z : Grad2D M N) (i : Fin M) (j : Fin N) :
    gradPixel (wUpdate α β u z) i j =
      Optimization.l1SubL2Prox (gradPixel (grad2D u + (1 / β) • z) i j) α (1 / β) := by
  ext k
  fin_cases k <;> simp [wUpdate, gradPixel_apply]

/-- Exact pixelwise decomposition of the $w$-dependent terms of `augLag` into a sum of
`Optimization.l1SubL2ProxObj` objectives when $\beta \ne 0$. -/
theorem augLag_w_eq_sum_l1SubL2ProxObj {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hβ : β ≠ 0) (f u v : Image2D M N) (w : Grad2D M N)
    (y : Image2D M N) (z : Grad2D M N) :
    augLag lam α β f u v w y z =
      lam * poissonNegLogLik f v + ⟪y, u - v⟫_ℝ + (β / 2) * ‖u - v‖ ^ 2 -
        ‖z‖ ^ 2 / (2 * β) +
        ∑ i : Fin M, ∑ j : Fin N,
          Optimization.l1SubL2ProxObj
            (gradPixel (grad2D u + (1 / β) • z) i j) α (1 / β) (gradPixel w i j) := by
  set q : Grad2D M N := grad2D u + (1 / β) • z
  have hcomp : ⟪z, grad2D u - w⟫_ℝ + (β / 2) * ‖grad2D u - w‖ ^ 2 =
      (β / 2) * ‖q - w‖ ^ 2 - ‖z‖ ^ 2 / (2 * β) := by
    have hqw : q - w = (grad2D u - w) + (1 / β) • z := by
      dsimp [q]; abel
    rw [hqw, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [real_inner_comm (grad2D u - w) z]
    field_simp [hβ]
    ring
  have hnorm_q : ‖q - w‖ ^ 2 =
      ∑ i : Fin M, ∑ j : Fin N, ‖gradPixel q i j - gradPixel w i j‖ ^ 2 := by
    rw [grad2D_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [gradPixel_apply, PiLp.sub_apply]
  have hsum : ∑ i : Fin M, ∑ j : Fin N,
      Optimization.l1SubL2ProxObj (gradPixel q i j) α (1 / β) (gradPixel w i j) =
      (gradL1Norm w - α * gradL21Norm w) +
        (β / 2) * ∑ i : Fin M, ∑ j : Fin N, ‖gradPixel q i j - gradPixel w i j‖ ^ 2 := by
    simp only [Optimization.l1SubL2ProxObj_def, Optimization.l1SubL2_def,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      gradL1Norm_eq_sum_l1Norm, gradL21Norm_eq_sum_norm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hβ]
  calc augLag lam α β f u v w y z
      = (lam * poissonNegLogLik f v + gradL1Norm w - α * gradL21Norm w +
          ⟪y, u - v⟫_ℝ + (β / 2) * ‖u - v‖ ^ 2) +
          (⟪z, grad2D u - w⟫_ℝ + (β / 2) * ‖grad2D u - w‖ ^ 2) := by
          simp only [augLag_def]
          ring
    _ = (lam * poissonNegLogLik f v + gradL1Norm w - α * gradL21Norm w +
          ⟪y, u - v⟫_ℝ + (β / 2) * ‖u - v‖ ^ 2) +
          ((β / 2) * ‖q - w‖ ^ 2 - ‖z‖ ^ 2 / (2 * β)) := by rw [hcomp]
    _ = lam * poissonNegLogLik f v + ⟪y, u - v⟫_ℝ + (β / 2) * ‖u - v‖ ^ 2 -
          ‖z‖ ^ 2 / (2 * β) +
          ((gradL1Norm w - α * gradL21Norm w) +
            (β / 2) * ∑ i : Fin M, ∑ j : Fin N, ‖gradPixel q i j - gradPixel w i j‖ ^ 2) := by
          rw [hnorm_q]
          ring
    _ = lam * poissonNegLogLik f v + ⟪y, u - v⟫_ℝ + (β / 2) * ‖u - v‖ ^ 2 -
          ‖z‖ ^ 2 / (2 * β) +
          ∑ i : Fin M, ∑ j : Fin N,
            Optimization.l1SubL2ProxObj (gradPixel q i j) α (1 / β) (gradPixel w i j) := by
          rw [hsum]

/-- Global optimality of `wUpdate α β u z` for the $w$-subproblem `\eqref{eq:w_subprob}`
for all $\alpha \in [0, 1]$ and $\beta > 0$. -/
theorem isMinOn_augLag_wUpdate {M N : ℕ} [NeZero M] [NeZero N]
    {lam α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (f u v : Image2D M N) (y : Image2D M N) (z : Grad2D M N) :
    IsMinOn (fun w' ↦ augLag lam α β f u v w' y z) Set.univ (wUpdate α β u z) := by
  intro w' _
  simp only [Set.mem_ofPred_eq]
  rw [augLag_w_eq_sum_l1SubL2ProxObj hβ.ne' f u v w' y z,
    augLag_w_eq_sum_l1SubL2ProxObj hβ.ne' f u v (wUpdate α β u z) y z]
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
  have hsum_le : ∑ i : Fin M, ∑ j : Fin N,
      Optimization.l1SubL2ProxObj (gradPixel (grad2D u + (1 / β) • z) i j) α (1 / β)
        (gradPixel (wUpdate α β u z) i j) ≤
      ∑ i : Fin M, ∑ j : Fin N,
        Optimization.l1SubL2ProxObj (gradPixel (grad2D u + (1 / β) • z) i j) α (1 / β)
          (gradPixel w' i j) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [gradPixel_wUpdate]
    exact Optimization.isMinOn_l1SubL2ProxObj _ hα0 hα1 hinv_pos (Set.mem_univ _)
  linarith

/-- Lemma 1 (`\label{lemma:prox}`, Case 1): when $\|x\|_\infty > \beta > 0$ and $\alpha \in [0, 1]$,
$\xi = \mathrm{sign}(x) \circ \max(|x| - \beta, 0)$ is nonzero and
$x^* = \frac{\|\xi\|_2 + \alpha \beta}{\|\xi\|_2} \xi$ is the unique global minimizer of
$\|y\|_1 - \alpha \|y\|_2 + \frac{\|x - y\|_2^2}{2\beta}$. -/
theorem lemma_prox_case1 {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β) (hgt : β < ‖WithLp.ofLp x‖) :
    let ξ := EuclideanSpace.softThreshold β x
    let xStar := ((‖ξ‖ + α * β) / ‖ξ‖) • ξ
    ξ ≠ 0 ∧
      IsMinOn (Optimization.l1SubL2ProxObj x α β) Set.univ xStar ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        IsMinOn (Optimization.l1SubL2ProxObj x α β) Set.univ y → y = xStar := by
  dsimp only
  refine ⟨Optimization.softThreshold_ne_zero_of_beta_lt hβ.le hgt, ?_, ?_⟩
  · have hmin := Optimization.isMinOn_l1SubL2ProxObj x hα0 hα1 hβ
    rwa [Optimization.l1SubL2Prox_of_beta_lt hβ.le hgt] at hmin
  · intro y hy
    have heq := Optimization.eq_l1SubL2Prox_of_isMinOn_of_beta_lt hα0 hβ hgt hy
    rwa [Optimization.l1SubL2Prox_of_beta_lt hβ.le hgt] at heq

/-- Lemma 1 (`\label{lemma:prox}`, Case 2): when $(1 - \alpha)\beta < \|x\|_\infty \le \beta$
($\beta > 0$, $\alpha \in [0, 1]$), for any index $i \in \arg\max_j |x_j|$, the $1$-sparse vector
$x^* = (|x_i| + (\alpha - 1)\beta)\mathrm{sign}(x_i) e_i$ is a global minimizer of
$\|y\|_1 - \alpha \|y\|_2 + \frac{\|x - y\|_2^2}{2\beta}$. -/
theorem lemma_prox_case2 {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (hα1 : α ≤ 1) (hβ : 0 < β)
    (hlow : (1 - α) * β < ‖WithLp.ofLp x‖) (hhigh : ‖WithLp.ofLp x‖ ≤ β)
    {i : Fin n} (hi : Optimization.IsArgmaxAbsIdx x i) :
    IsMinOn (Optimization.l1SubL2ProxObj x α β) Set.univ
      (((|x i| + (α - 1) * β) * Real.sign (x i)) • EuclideanSpace.single i (1 : ℝ)) := by
  have hmin := Optimization.isMinOn_l1SubL2ProxObj_of_between hα1 hβ hlow hhigh hi
  rwa [Optimization.l1SubL2ProxAt_of_between i hlow hhigh] at hmin

/-- Lemma 1 (`\label{lemma:prox}`, Case 3): when $\|x\|_\infty \le (1 - \alpha)\beta$
($\beta > 0$, $\alpha \in [0, 1]$), $x^* = 0$ is the unique global minimizer of
$\|y\|_1 - \alpha \|y\|_2 + \frac{\|x - y\|_2^2}{2\beta}$. -/
theorem lemma_prox_case3 {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (hα0 : 0 ≤ α) (hβ : 0 < β) (hle : ‖WithLp.ofLp x‖ ≤ (1 - α) * β) :
    IsMinOn (Optimization.l1SubL2ProxObj x α β) Set.univ (0 : EuclideanSpace ℝ (Fin n)) ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        IsMinOn (Optimization.l1SubL2ProxObj x α β) Set.univ y → y = 0 :=
  ⟨Optimization.isMinOn_l1SubL2ProxObj_of_le hα0 hβ hle,
    fun _ hy ↦ Optimization.eq_zero_of_isMinOn_of_le hα0 hβ hle hy⟩

end WSubproblem

end Papers.arxiv_2307_00439
