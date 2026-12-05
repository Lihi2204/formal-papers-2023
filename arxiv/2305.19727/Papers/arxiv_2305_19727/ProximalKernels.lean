module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_19727.Formulations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Unbalanced Low-Rank Optimal Transport: Proximal Kernels and Adaptive Step Size

This module formalizes the factored cost gradients (`ulotGradQ`, `ulotGradR`, `ulotOmega`,
`ulotGradG`) with exact `HasDerivAt` formulas, proximal running kernels (`ulotKernelQ`,
`ulotKernelR`, `ulotKernelG`), mirror-descent KL linearization (`klDivTuple_ulotKernel_eq`),
low-rank cost factorizations for `C = C₁ C₂ᵀ`, entrywise `ℓ_∞` norms (`vecInfNorm`,
`matInfNorm`), and Algorithm 1 adaptive step size (`adaptiveStepSize`,
`IsUlotProxStep`) for *Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`).

## Source correspondence

- `sections/contrib.tex`:
  - Proximal KL barycenter kernels $\bm{\xi}_k = (\xi_k^{(1)}, \xi_k^{(2)}, \xi_k^{(3)})$,
    low-rank gradient factorizations, and Algorithm 1 `\label{alg-prox-ulot}` (lines 30–40,
    97–114): `ulotGradQ`, `ulotGradR`, `ulotOmega`, `ulotGradG`,
    `hasDerivAt_linearFactoredCost_Q`, `hasDerivAt_linearFactoredCost_R`,
    `hasDerivAt_linearFactoredCost_g`, `ulotKernelQ`, `ulotKernelR`, `ulotKernelG`,
    `klDivTuple_ulotKernel_eq`, `ulotGradQ_mul_transpose`, `ulotGradR_mul_transpose`,
    `ulotOmega_mul_transpose`, `vecInfNorm`, `matInfNorm`, `adaptiveStepSize`, `IsUlotProxStep`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Linear Factored Cost Gradients, Proximal Running Kernels, and Low-Rank Factorization -/

section ProximalKernels

variable {ι κ ρ δ : Type*}

/-- Partial gradient `∇_Q ℒ_C(Q, R, g) = C R diag(1 / g)` with respect to `Q`. -/
def ulotGradQ [Fintype κ] (C : Matrix ι κ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦ (∑ j, C i j * R j l) * (g l)⁻¹

theorem ulotGradQ_def [Fintype κ] (C : Matrix ι κ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulotGradQ C R g = Matrix.of fun i l ↦ (∑ j, C i j * R j l) * (g l)⁻¹ := (rfl)

@[simp, grind =]
theorem ulotGradQ_apply [Fintype κ] (C : Matrix ι κ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (i : ι) (l : ρ) :
    ulotGradQ C R g i l = (∑ j, C i j * R j l) * (g l)⁻¹ := (rfl)

/-- Partial gradient `∇_R ℒ_C(Q, R, g) = Cᵀ Q diag(1 / g)` with respect to `R`. -/
def ulotGradR [Fintype ι] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (g : ρ → ℝ) : Matrix κ ρ ℝ :=
  Matrix.of fun j l ↦ (∑ i, C i j * Q i l) * (g l)⁻¹

theorem ulotGradR_def [Fintype ι] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (g : ρ → ℝ) :
    ulotGradR C Q g = Matrix.of fun j l ↦ (∑ i, C i j * Q i l) * (g l)⁻¹ := (rfl)

@[simp, grind =]
theorem ulotGradR_apply [Fintype ι] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (g : ρ → ℝ)
    (j : κ) (l : ρ) :
    ulotGradR C Q g j l = (∑ i, C i j * Q i l) * (g l)⁻¹ := (rfl)

/-- Diagonal interaction vector `ω_l = [Qᵀ C R]_{l, l} = ∑_{i, j} Q_{i, l} C_{i, j} R_{j, l}`. -/
def ulotOmega [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (l : ρ) : ℝ :=
  ∑ i, ∑ j, Q i l * C i j * R j l

theorem ulotOmega_def [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (l : ρ) :
    ulotOmega C Q R l = ∑ i, ∑ j, Q i l * C i j * R j l := (rfl)

@[simp, grind =]
theorem ulotOmega_apply [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (l : ρ) :
    ulotOmega C Q R l = ∑ i, ∑ j, Q i l * C i j * R j l := (rfl)

/-- The diagonal entry `(Qᵀ * C * R) l l` coincides with `ulotOmega C Q R l`. -/
theorem ulotOmega_eq_transpose_mul_mul_apply [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (l : ρ) :
    ulotOmega C Q R l = (Qᵀ * C * R) l l := by
  simp only [ulotOmega_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Partial gradient `∇_g ℒ_C(Q, R, g) = -ω / g²` with respect to `g`. -/
def ulotGradG [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) : ℝ :=
  -ulotOmega C Q R l / (g l) ^ 2

theorem ulotGradG_def [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulotGradG C Q R g l = -ulotOmega C Q R l / (g l) ^ 2 := (rfl)

@[simp, grind =]
theorem ulotGradG_apply [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulotGradG C Q R g l = -ulotOmega C Q R l / (g l) ^ 2 := (rfl)

/-- Latent-component decomposition `ℒ_C(Q, R, g) = ∑ l, ω_l * (g_l)⁻¹`. -/
theorem linearFactoredCost_eq_sum_ulotOmega [Fintype ι] [Fintype κ] [Fintype ρ]
    (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    linearFactoredCost C Q R g = ∑ l, ulotOmega C Q R l * (g l)⁻¹ := by
  simp only [linearFactoredCost_def, Matrix.frobenius_real_inner_eq_sum_mul,
    factoredCoupling_apply, ulotOmega_apply]
  calc
    (∑ i, ∑ j, C i j * ∑ l, Q i l * (g l)⁻¹ * R j l)
        = ∑ i, ∑ l, ∑ j, C i j * (Q i l * (g l)⁻¹ * R j l) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, C i j * (Q i l * (g l)⁻¹ * R j l) := Finset.sum_comm
    _ = ∑ l, (∑ i, ∑ j, Q i l * C i j * R j l) * (g l)⁻¹ := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact multilinear representation `ℒ_C(Q, R, g) = ⟨∇_Q ℒ_C(Q, R, g), Q⟩`. -/
theorem linearFactoredCost_eq_matInner_ulotGradQ [Fintype ι] [Fintype κ] [Fintype ρ]
    (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    linearFactoredCost C Q R g = ⟪ulotGradQ C R g, Q⟫_ℝ := by
  rw [linearFactoredCost_eq_sum_ulotOmega, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [ulotOmega_apply, ulotGradQ_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact multilinear representation `ℒ_C(Q, R, g) = ⟨∇_R ℒ_C(Q, R, g), R⟩`. -/
theorem linearFactoredCost_eq_matInner_ulotGradR [Fintype ι] [Fintype κ] [Fintype ρ]
    (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    linearFactoredCost C Q R g = ⟪ulotGradR C Q g, R⟫_ℝ := by
  rw [linearFactoredCost_eq_sum_ulotOmega, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ulotOmega_apply, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ulotGradR_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Directional derivative `d/dt ℒ_C(Q + t • dQ, R, g) = ⟨ulotGradQ C R g, dQ⟩`. -/
theorem hasDerivAt_linearFactoredCost_Q [Fintype ι] [Fintype κ] [Fintype ρ]
    (C : Matrix ι κ ℝ) (Q dQ : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearFactoredCost C (Q + t • dQ) R g)
      ⟪ulotGradQ C R g, dQ⟫_ℝ t₀ := by
  have hlin : ∀ t : ℝ, linearFactoredCost C (Q + t • dQ) R g =
      linearFactoredCost C Q R g + t * ⟪ulotGradQ C R g, dQ⟫_ℝ := fun t ↦ by
    rw [linearFactoredCost_eq_matInner_ulotGradQ C (Q + t • dQ) R g,
      linearFactoredCost_eq_matInner_ulotGradQ C Q R g]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hlin]
  simpa using ((hasDerivAt_id t₀).mul_const ⟪ulotGradQ C R g, dQ⟫_ℝ).const_add
    (linearFactoredCost C Q R g)

/-- Directional derivative `d/dt ℒ_C(Q, R + t • dR, g) = ⟨ulotGradR C Q g, dR⟩`. -/
theorem hasDerivAt_linearFactoredCost_R [Fintype ι] [Fintype κ] [Fintype ρ]
    (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (R dR : Matrix κ ρ ℝ) (g : ρ → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearFactoredCost C Q (R + t • dR) g)
      ⟪ulotGradR C Q g, dR⟫_ℝ t₀ := by
  have hlin : ∀ t : ℝ, linearFactoredCost C Q (R + t • dR) g =
      linearFactoredCost C Q R g + t * ⟪ulotGradR C Q g, dR⟫_ℝ := fun t ↦ by
    rw [linearFactoredCost_eq_matInner_ulotGradR C Q (R + t • dR) g,
      linearFactoredCost_eq_matInner_ulotGradR C Q R g]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hlin]
  simpa using ((hasDerivAt_id t₀).mul_const ⟪ulotGradR C Q g, dR⟫_ℝ).const_add
    (linearFactoredCost C Q R g)

/-- Directional derivative `d/dt|_{t=0} ℒ_C(Q, R, g + t • dg) = ulotGradG C Q R g ⬝ᵥ dg`. -/
theorem hasDerivAt_linearFactoredCost_g [Fintype ι] [Fintype κ] [Fintype ρ]
    (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) {g : ρ → ℝ}
    (hg : ∀ l, g l ≠ 0) (dg : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearFactoredCost C Q R (fun l ↦ g l + t * dg l))
      (ulotGradG C Q R g ⬝ᵥ dg) 0 := by
  have hfun : (fun t : ℝ ↦ linearFactoredCost C Q R (fun l ↦ g l + t * dg l)) =
      fun t : ℝ ↦ ∑ l, ulotOmega C Q R l * (g l + t * dg l)⁻¹ :=
    funext fun t ↦ linearFactoredCost_eq_sum_ulotOmega C Q R (fun l ↦ g l + t * dg l)
  rw [hfun, dotProduct]
  refine HasDerivAt.fun_sum fun l _ ↦ ?_
  have hinner : HasDerivAt (fun t : ℝ ↦ g l + t * dg l) (dg l) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dg l)).const_add (g l)
  have hne : g l + 0 * dg l ≠ 0 := by simpa using hg l
  convert (hinner.inv hne).const_mul (ulotOmega C Q R l) using 1
  simp only [ulotGradG_apply]
  ring

/-- First proximal running kernel `ξ_k⁽¹⁾ = Q_k ⊙ exp(-γ_k C R_k diag(1 / g_k))`. -/
def ulotKernelQ [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦ Q i l * Real.exp (-γ * ulotGradQ C R g i l)

theorem ulotKernelQ_def [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulotKernelQ γ C Q R g = Matrix.of fun i l ↦ Q i l * Real.exp (-γ * ulotGradQ C R g i l) := (rfl)

@[simp, grind =]
theorem ulotKernelQ_apply [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (i : ι) (l : ρ) :
    ulotKernelQ γ C Q R g i l = Q i l * Real.exp (-γ * ulotGradQ C R g i l) := (rfl)

/-- Second proximal running kernel `ξ_k⁽²⁾ = R_k ⊙ exp(-γ_k Cᵀ Q_k diag(1 / g_k))`. -/
def ulotKernelR [Fintype ι] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix κ ρ ℝ :=
  Matrix.of fun j l ↦ R j l * Real.exp (-γ * ulotGradR C Q g j l)

theorem ulotKernelR_def [Fintype ι] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulotKernelR γ C Q R g = Matrix.of fun j l ↦ R j l * Real.exp (-γ * ulotGradR C Q g j l) := (rfl)

@[simp, grind =]
theorem ulotKernelR_apply [Fintype ι] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (j : κ) (l : ρ) :
    ulotKernelR γ C Q R g j l = R j l * Real.exp (-γ * ulotGradR C Q g j l) := (rfl)

/-- Third proximal running kernel `ξ_k⁽³⁾ = g_k ⊙ exp(-γ_k ∇_g) = g_k ⊙ exp(γ_k ω_k / g_k²)`. -/
def ulotKernelG [Fintype ι] [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) : ℝ :=
  g l * Real.exp (-γ * ulotGradG C Q R g l)

theorem ulotKernelG_def [Fintype ι] [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulotKernelG γ C Q R g l = g l * Real.exp (-γ * ulotGradG C Q R g l) := (rfl)

@[simp, grind =]
theorem ulotKernelG_apply [Fintype ι] [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulotKernelG γ C Q R g l = g l * Real.exp (-γ * ulotGradG C Q R g l) := (rfl)

/-- Equivalence between `g_k ⊙ exp(-γ_k ∇_g)` and `g_k ⊙ exp(γ_k ω_k / g_k²)`. -/
theorem ulotKernelG_eq_mul_exp_div [Fintype ι] [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulotKernelG γ C Q R g l = g l * Real.exp (γ * ulotOmega C Q R l / (g l) ^ 2) := by
  simp only [ulotKernelG_apply, ulotGradG_apply]
  congr 2
  ring

/-- Strict positivity of `ulotKernelQ` when `Q` is strictly positive. -/
theorem isPosMat_ulotKernelQ [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ) {Q : Matrix ι ρ ℝ}
    (hQ : IsPosMat Q) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : IsPosMat (ulotKernelQ γ C Q R g) :=
  isPosMat_iff.mpr fun i l ↦ mul_pos (isPosMat_iff.mp hQ i l) (Real.exp_pos _)

/-- Strict positivity of `ulotKernelR` when `R` is strictly positive. -/
theorem isPosMat_ulotKernelR [Fintype ι] (γ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    {R : Matrix κ ρ ℝ} (hR : IsPosMat R) (g : ρ → ℝ) : IsPosMat (ulotKernelR γ C Q R g) :=
  isPosMat_iff.mpr fun j l ↦ mul_pos (isPosMat_iff.mp hR j l) (Real.exp_pos _)

/-- Strict positivity of `ulotKernelG` when `g` is strictly positive. -/
theorem isPosVec_ulotKernelG [Fintype ι] [Fintype κ] (γ : ℝ) (C : Matrix ι κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) {g : ρ → ℝ} (hg : IsPosVec g) :
    IsPosVec (ulotKernelG γ C Q R g) :=
  isPosVec_iff.mpr fun l ↦ mul_pos (isPosVec_iff.mp hg l) (Real.exp_pos _)

/-- Proximal mirror-descent linearization identity for `(1 / γ) * KL(ζ, ξ_k)`. -/
theorem klDivTuple_ulotKernel_eq [Fintype ι] [Fintype κ] [Fintype ρ] {γ : ℝ} (hγ : γ ≠ 0)
    (C : Matrix ι κ ℝ) {Q Q_k : Matrix ι ρ ℝ} {R R_k : Matrix κ ρ ℝ} {g g_k : ρ → ℝ}
    (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g)
    (hQk : IsPosMat Q_k) (hRk : IsPosMat R_k) (hgk : IsPosVec g_k) :
    (1 / γ) * klDivTuple Q (ulotKernelQ γ C Q_k R_k g_k)
        R (ulotKernelR γ C Q_k R_k g_k) g (ulotKernelG γ C Q_k R_k g_k) =
      ⟪ulotGradQ C R_k g_k, Q⟫_ℝ + ⟪ulotGradR C Q_k g_k, R⟫_ℝ +
        ulotGradG C Q_k R_k g_k ⬝ᵥ g + (1 / γ) * klDivTuple Q Q_k R R_k g g_k +
        (1 / γ) * ((matMass (ulotKernelQ γ C Q_k R_k g_k) - matMass Q_k) +
          (matMass (ulotKernelR γ C Q_k R_k g_k) - matMass R_k) +
          (vecMass (ulotKernelG γ C Q_k R_k g_k) - vecMass g_k)) := by
  have hQ_part : klDivMat Q (ulotKernelQ γ C Q_k R_k g_k) =
      klDivMat Q Q_k + γ * ⟪ulotGradQ C R_k g_k, Q⟫_ℝ +
        (matMass (ulotKernelQ γ C Q_k R_k g_k) - matMass Q_k) := by
    simp only [klDivMat_def, Matrix.frobenius_real_inner_eq_sum_mul, matMass_def,
      ulotKernelQ_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegMat_iff.mp hQ _ _) (isPosMat_iff.mp hQk _ _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hR_part : klDivMat R (ulotKernelR γ C Q_k R_k g_k) =
      klDivMat R R_k + γ * ⟪ulotGradR C Q_k g_k, R⟫_ℝ +
        (matMass (ulotKernelR γ C Q_k R_k g_k) - matMass R_k) := by
    simp only [klDivMat_def, Matrix.frobenius_real_inner_eq_sum_mul, matMass_def,
      ulotKernelR_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegMat_iff.mp hR _ _) (isPosMat_iff.mp hRk _ _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hg_part : klDivVec g (ulotKernelG γ C Q_k R_k g_k) =
      klDivVec g g_k + γ * (ulotGradG C Q_k R_k g_k ⬝ᵥ g) +
        (vecMass (ulotKernelG γ C Q_k R_k g_k) - vecMass g_k) := by
    simp only [klDivVec_def, dotProduct, vecMass_def, ulotKernelG_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegVec_iff.mp hg _) (isPosVec_iff.mp hgk _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [klDivTuple_def, klDivTuple_def, hQ_part, hR_part, hg_part]
  have hγ_inv : (1 / γ) * γ = 1 := one_div_mul_cancel hγ
  linear_combination
    (⟪ulotGradQ C R_k g_k, Q⟫_ℝ + ⟪ulotGradR C Q_k g_k, R⟫_ℝ +
      (ulotGradG C Q_k R_k g_k ⬝ᵥ g)) * hγ_inv

/-- Low-rank cost factorization for `∇_Q` when `C = C₁ * C₂ᵀ`. -/
theorem ulotGradQ_mul_transpose [Fintype κ] [Fintype δ] (C₁ : Matrix ι δ ℝ) (C₂ : Matrix κ δ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulotGradQ (C₁ * C₂ᵀ) R g = Matrix.of fun i l ↦ (C₁ * (C₂ᵀ * R)) i l * (g l)⁻¹ := by
  ext i l
  rw [ulotGradQ_apply, Matrix.of_apply, ← Matrix.mul_assoc]
  rfl

/-- Low-rank cost factorization for `∇_R` when `C = C₁ * C₂ᵀ`. -/
theorem ulotGradR_mul_transpose [Fintype ι] [Fintype δ] (C₁ : Matrix ι δ ℝ) (C₂ : Matrix κ δ ℝ)
    (Q : Matrix ι ρ ℝ) (g : ρ → ℝ) :
    ulotGradR (C₁ * C₂ᵀ) Q g = Matrix.of fun j l ↦ (C₂ * (C₁ᵀ * Q)) j l * (g l)⁻¹ := by
  ext j l
  rw [ulotGradR_apply, Matrix.of_apply, ← Matrix.mul_assoc]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

/-- Low-rank cost factorization for `ω_l` when `C = C₁ * C₂ᵀ`:
`ulotOmega (C₁ * C₂ᵀ) Q R l = ((C₁ᵀ * Q)ᵀ * (C₂ᵀ * R)) l l`. -/
theorem ulotOmega_mul_transpose [Fintype ι] [Fintype κ] [Fintype δ]
    (C₁ : Matrix ι δ ℝ) (C₂ : Matrix κ δ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (l : ρ) :
    ulotOmega (C₁ * C₂ᵀ) Q R l = ((C₁ᵀ * Q)ᵀ * (C₂ᵀ * R)) l l := by
  rw [ulotOmega_eq_transpose_mul_mul_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

end ProximalKernels

/-! ### 2. Entrywise Infinity Norms and Algorithm 1 Adaptive Proximal Step Size -/

section AdaptiveStepSize

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Entrywise `ℓ_∞` norm `‖v‖_∞ = max_l |v_l|` on a finite-dimensional vector (and `0` on an
empty index type). -/
def vecInfNorm (v : ρ → ℝ) : ℝ :=
  ((Finset.univ.sup fun l ↦ Real.toNNReal |v l| : NNReal) : ℝ)

theorem vecInfNorm_def (v : ρ → ℝ) :
    vecInfNorm v = ((Finset.univ.sup fun l ↦ Real.toNNReal |v l| : NNReal) : ℝ) :=
  (rfl)

theorem vecInfNorm_nonneg (v : ρ → ℝ) : 0 ≤ vecInfNorm v := by
  rw [vecInfNorm_def]
  exact NNReal.coe_nonneg _

theorem abs_le_vecInfNorm (v : ρ → ℝ) (l : ρ) : |v l| ≤ vecInfNorm v := by
  rw [vecInfNorm_def, ← Real.coe_toNNReal |v l| (abs_nonneg _), NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun l' ↦ Real.toNNReal |v l'|) (Finset.mem_univ l)

theorem vecInfNorm_le_iff {v : ρ → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    vecInfNorm v ≤ C ↔ ∀ l, |v l| ≤ C := by
  rw [vecInfNorm_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies, Real.toNNReal_le_iff_le_coe,
    Real.coe_toNNReal C hC]

/-- Entrywise `ℓ_∞` norm `‖M‖_∞ = max_{i, l} |M_{i, l}|` on a finite matrix (and `0` on an
empty index type). -/
def matInfNorm (M : Matrix ι ρ ℝ) : ℝ :=
  ((Finset.univ.sup fun p : ι × ρ ↦ Real.toNNReal |M p.1 p.2| : NNReal) : ℝ)

theorem matInfNorm_def (M : Matrix ι ρ ℝ) :
    matInfNorm M = ((Finset.univ.sup fun p : ι × ρ ↦ Real.toNNReal |M p.1 p.2| : NNReal) : ℝ) :=
  (rfl)

theorem matInfNorm_nonneg (M : Matrix ι ρ ℝ) : 0 ≤ matInfNorm M := by
  rw [matInfNorm_def]
  exact NNReal.coe_nonneg _

theorem abs_le_matInfNorm (M : Matrix ι ρ ℝ) (i : ι) (l : ρ) : |M i l| ≤ matInfNorm M := by
  rw [matInfNorm_def, ← Real.coe_toNNReal |M i l| (abs_nonneg _), NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun p : ι × ρ ↦ Real.toNNReal |M p.1 p.2|) (Finset.mem_univ (i, l))

theorem matInfNorm_le_iff {M : Matrix ι ρ ℝ} {C : ℝ} (hC : 0 ≤ C) :
    matInfNorm M ≤ C ↔ ∀ i l, |M i l| ≤ C := by
  rw [matInfNorm_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies, Prod.forall, Real.toNNReal_le_iff_le_coe,
    Real.coe_toNNReal C hC]

/-- Adaptive mirror-descent step size
`γ_k = γ₀ / max(‖∇_Q ℒ_C‖_∞², ‖∇_R ℒ_C‖_∞², ‖∇_g ℒ_C‖_∞²)`. -/
def adaptiveStepSize (γ₀ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  γ₀ / max (matInfNorm (ulotGradQ C R g) ^ 2)
    (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2))

theorem adaptiveStepSize_def (γ₀ : ℝ) (C : Matrix ι κ ℝ) (Q : Matrix ι ρ ℝ)
    (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    adaptiveStepSize γ₀ C Q R g =
      γ₀ / max (matInfNorm (ulotGradQ C R g) ^ 2)
        (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2)) :=
  (rfl)

theorem adaptiveStepSize_nonneg {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (C : Matrix ι κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    0 ≤ adaptiveStepSize γ₀ C Q R g :=
  div_nonneg hγ₀ (le_max_of_le_left (sq_nonneg _))

theorem adaptiveStepSize_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (C : Matrix ι κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (hnonzero : 0 < max (matInfNorm (ulotGradQ C R g) ^ 2)
      (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2))) :
    0 < adaptiveStepSize γ₀ C Q R g :=
  div_pos hγ₀ hnonzero

/-- Specification predicate for a single outer proximal mirror-descent iteration: given current
iterate `(Q, R, g)` and adaptive step size `γ = adaptiveStepSize γ₀ C Q R g`, the next iterate
`(Q', R', g') ∈ Π_r` minimizes the proximal KL barycenter objective around the running kernels
`(ulotKernelQ γ ..., ulotKernelR γ ..., ulotKernelG γ ...)`. -/
def IsUlotProxStep (γ₀ τ₁ τ₂ : ℝ) (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) : Prop :=
  let γ := adaptiveStepSize γ₀ C Q R g
  let Ξ₁ := ulotKernelQ γ C Q R g
  let Ξ₂ := ulotKernelR γ C Q R g
  let ξ₃ := ulotKernelG γ C Q R g
  (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
    IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
      (lowRankFactorSet ι κ ρ) (Q', R', g')

theorem isUlotProxStep_def (γ₀ τ₁ τ₂ : ℝ) (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) :
    IsUlotProxStep γ₀ τ₁ τ₂ C a b Q R g Q' R' g' =
      (let γ := adaptiveStepSize γ₀ C Q R g
       let Ξ₁ := ulotKernelQ γ C Q R g
       let Ξ₂ := ulotKernelR γ C Q R g
       let ξ₃ := ulotKernelG γ C Q R g
       (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
         IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
           (lowRankFactorSet ι κ ρ) (Q', R', g')) := (rfl)

end AdaptiveStepSize

end Papers.arxiv_2305_19727
