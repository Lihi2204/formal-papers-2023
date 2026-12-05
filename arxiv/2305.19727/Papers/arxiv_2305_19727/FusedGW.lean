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

public import Papers.arxiv_2305_19727.FGWFormulations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Unbalanced Low-Rank Fused Gromov–Wasserstein (ULFGW): Kernels and Step Operator

Building on `Papers.arxiv_2305_19727.FGWFormulations`, this module formalizes the remaining
Section 3.4 components of *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`): the smooth factored energy `ulfgwSmoothEnergy` with exact directional
`HasDerivAt` gradients (`ulfgwGradQ`, `ulfgwGradR`, `ulfgwGradG`), proximal running kernels
(`ulfgwKernelQ`, `ulfgwKernelR`, `ulfgwKernelG`), KL linearization identity
`klDivTuple_ulfgwKernel_eq`, low-rank cost factorizations for `C = C₁ C₂ᵀ`, `A = A₁ A₂ᵀ`,
`B = B₁ B₂ᵀ`, outer proximal step operator (`ulfgwAdaptiveStepSize`, `IsUlfgwProxStep`,
`ulfgwProxStep`, `ulfgwProxStep_spec`, `exists_ulfgwProxStep_nonvacuous`), a concrete `Fin 2`
witness `exists_ulfgw_witness`, and Case-1 counterexamples
`exists_counterexample_ulfgwGrad_printed`.

## Source correspondence

- `sections/contrib.tex`:
  - Smooth energy $\mathcal{H}$, repaired gradients, Algorithm 5 `\label{alg-prox-ulfw}`, KL
    linearization, and low-rank remark (lines 251–280):
    `ulfgwSmoothEnergy`, `hasDerivAt_vecMass_mul_linearFactoredCost`, `ulfgwGradQ`, `ulfgwGradR`,
    `ulfgwGradG`, `hasDerivAt_ulfgwSmoothEnergy_Q`, `hasDerivAt_ulfgwSmoothEnergy_R`,
    `hasDerivAt_ulfgwSmoothEnergy_g`, `ulfgwKernelQ`, `ulfgwKernelR`, `ulfgwKernelG`,
    `klDivTuple_ulfgwKernel_eq`, `linearFactoredCost_mul_transpose`,
    `ulfgwGradQ_of_symm_lowRank`, `ulfgwGradR_of_symm_lowRank`, `ulfgwGradG_of_symm_lowRank`,
    `ulfgwAdaptiveStepSize`, `IsUlfgwProxStep`, `ulfgwProxStep`, `ulfgwProxStep_spec`,
    `exists_ulfgw_witness`, `exists_ulfgwProxStep_nonvacuous`,
    `exists_counterexample_ulfgwGrad_printed`.

## Formalization Notes

- In `sections/contrib.tex` (lines 254–257 and Algorithm 5 lines
  267–270): (a) line 254 prints `ξ_k^{(2)} := R_k ⊙ exp(-γ_k ∇_Q ℋ_k)` using `∇_Q ℋ_k` instead of
  `∇_R ℋ_k`; (b) lines 255–257 and Algorithm 5 lines 267–270 omit the marginal quadratic factors
  `A^{⊙2}` and `B^{⊙2}`, flip the quadratic cross signs in `∇_Q ℋ` and `∇_R ℋ` from `-4` to
  `+4`, and flip the quadratic term in `∇_g ℋ` from `+4 ᾱ ω^{quad} / g²` to
  `-4 ᾱ ω^{quad} / g²`. `exists_counterexample_ulfgwGrad_printed` exhibits a concrete `Fin 2`
  instance showing that `ulfgwGradQ ≠ ulfgwGradR`, the printed `ξ^{(2)}` disagrees with
  `ulfgwKernelR`, and the printed gradients fail `HasDerivAt` for `ulfgwSmoothEnergy`.
-/

public section

noncomputable section

open Set
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Smooth Energy, Repaired Gradients, `HasDerivAt`, Kernels, and Low-Rank Costs -/

section UnbalancedLowRankFGW

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {ρ : Type*} [Fintype ρ]

/-- Smooth factored ULFGW energy
`ℋ(Q, R, g) = α |g| ℒ_C(Q, R, g) + (1 - α) 𝒬_{A, B}(Q, R, g)`. -/
def ulfgwSmoothEnergy (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  α * vecMass g * linearFactoredCost C Q R g + (1 - α) * gwFactoredEnergy A B Q R g

theorem ulfgwSmoothEnergy_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwSmoothEnergy α C A B Q R g =
      α * vecMass g * linearFactoredCost C Q R g + (1 - α) * gwFactoredEnergy A B Q R g := (rfl)

/-- At `α = 0`, `ulfgwSmoothEnergy` reduces to `gwFactoredEnergy`. -/
@[simp]
theorem ulfgwSmoothEnergy_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwSmoothEnergy 0 C A B Q R g = gwFactoredEnergy A B Q R g := by
  simp [ulfgwSmoothEnergy_def]

/-- Coordinate partial derivative of the mass-homogenized linear term `g ↦ |g| ℒ_C(Q, R, g)`
with respect to `g_{l₀}`: for `g_{l₀} ≠ 0`, the derivative equals
`⟨C, P⟩ - |g| ω_{l₀}^{lin} / g_{l₀}²`. -/
theorem hasDerivAt_vecMass_mul_linearFactoredCost [DecidableEq ρ] (C : Matrix ι κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) {l₀ : ρ} (hgl₀ : g l₀ ≠ 0) :
    HasDerivAt
      (fun x ↦
        vecMass (Function.update g l₀ x) *
          linearFactoredCost C Q R (Function.update g l₀ x))
      (linearFactoredCost C Q R g - vecMass g * ulotOmega C Q R l₀ / (g l₀) ^ 2)
      (g l₀) := by
  have hMass : HasDerivAt (fun x ↦ vecMass (Function.update g l₀ x)) 1 (g l₀) := by
    have hfun : (fun x ↦ vecMass (Function.update g l₀ x)) =
        fun x ↦ x + ∑ l ∈ Finset.univ.erase l₀, g l := by
      funext x
      rw [vecMass_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
    rw [hfun]
    exact (hasDerivAt_id' (g l₀)).add_const _
  have hLin : HasDerivAt (fun x ↦ linearFactoredCost C Q R (Function.update g l₀ x))
      (-(ulotOmega C Q R l₀ / (g l₀) ^ 2)) (g l₀) := by
    have hfun : (fun x ↦ linearFactoredCost C Q R (Function.update g l₀ x)) =
        fun x ↦ ulotOmega C Q R l₀ * x⁻¹ +
          ∑ l ∈ Finset.univ.erase l₀, ulotOmega C Q R l * (g l)⁻¹ := by
      funext x
      rw [linearFactoredCost_eq_sum_ulotOmega, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
        Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hfun]
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(1 / (g l₀) ^ 2)) (g l₀) := by
      simpa [one_div] using hasDerivAt_inv hgl₀
    convert (hinv.const_mul (ulotOmega C Q R l₀)).add_const _ using 1
    ring
  have hProd := hMass.mul hLin
  rw [Function.update_eq_self] at hProd
  convert hProd using 1
  ring

/-- Exact partial gradient `∇_Q ℋ = α |g| C R diag(1 / g) + (1 - α) ∇_Q^{GW}` for ULFGW. -/
def ulfgwGradQ (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦
    α * vecMass g * (C * R) i l * (g l)⁻¹ + (1 - α) * ulgwGradQ A B Q R g i l

theorem ulfgwGradQ_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradQ α C A B Q R g =
      Matrix.of fun i l ↦
        α * vecMass g * (C * R) i l * (g l)⁻¹ + (1 - α) * ulgwGradQ A B Q R g i l := (rfl)

@[simp, grind =]
theorem ulfgwGradQ_apply (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (i : ι) (l : ρ) :
    ulfgwGradQ α C A B Q R g i l =
      α * vecMass g * (C * R) i l * (g l)⁻¹ + (1 - α) * ulgwGradQ A B Q R g i l := (rfl)

/-- Symmetric specialization of `ulfgwGradQ` when `Aᵀ = A` and `Bᵀ = B`. -/
theorem ulfgwGradQ_of_symm (α : ℝ) (C : Matrix ι κ ℝ) {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradQ α C A B Q R g = Matrix.of fun i l ↦
      α * vecMass g * (C * R) i l * (g l)⁻¹ +
        (1 - α) * (2 * (Matrix.hadamard A A *ᵥ Q.rowSum) i -
          4 * (A * factoredCoupling Q R g * B * R) i l * (g l)⁻¹) := by
  ext i l
  rw [ulfgwGradQ_apply, Matrix.of_apply, ulgwGradQ_of_symm hA hB, Matrix.of_apply]

/-- Exact partial gradient `∇_R ℋ = α |g| Cᵀ Q diag(1 / g) + (1 - α) ∇_R^{GW}` for ULFGW. -/
def ulfgwGradR (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix κ ρ ℝ :=
  Matrix.of fun j l ↦
    α * vecMass g * (Cᵀ * Q) j l * (g l)⁻¹ + (1 - α) * ulgwGradR A B Q R g j l

theorem ulfgwGradR_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradR α C A B Q R g =
      Matrix.of fun j l ↦
        α * vecMass g * (Cᵀ * Q) j l * (g l)⁻¹ + (1 - α) * ulgwGradR A B Q R g j l := (rfl)

@[simp, grind =]
theorem ulfgwGradR_apply (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (j : κ) (l : ρ) :
    ulfgwGradR α C A B Q R g j l =
      α * vecMass g * (Cᵀ * Q) j l * (g l)⁻¹ + (1 - α) * ulgwGradR A B Q R g j l := (rfl)

/-- Symmetric specialization of `ulfgwGradR` when `Aᵀ = A` and `Bᵀ = B`. -/
theorem ulfgwGradR_of_symm (α : ℝ) (C : Matrix ι κ ℝ) {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradR α C A B Q R g = Matrix.of fun j l ↦
      α * vecMass g * (Cᵀ * Q) j l * (g l)⁻¹ +
        (1 - α) * (2 * (Matrix.hadamard B B *ᵥ R.rowSum) j -
          4 * (B * (factoredCoupling Q R g)ᵀ * A * Q) j l * (g l)⁻¹) := by
  ext j l
  rw [ulfgwGradR_apply, Matrix.of_apply, ulgwGradR_of_symm hA hB, Matrix.of_apply]

/-- Exact partial gradient
`∇_g ℋ = α (⟨C, P⟩ 1_r - |g| ω^{lin} / g²) + (1 - α) ∇_g^{GW}` for ULFGW
(equal to `+ 4 (1 - α) ω^{quad} / g²` on the quadratic term when `A` and `B` are symmetric). -/
def ulfgwGradG (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) : ℝ :=
  α * (linearFactoredCost C Q R g - vecMass g * ulotOmega C Q R l / (g l) ^ 2) +
    (1 - α) * ulgwGradG A B Q R g l

theorem ulfgwGradG_def (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulfgwGradG α C A B Q R g l =
      α * (linearFactoredCost C Q R g - vecMass g * ulotOmega C Q R l / (g l) ^ 2) +
        (1 - α) * ulgwGradG A B Q R g l := (rfl)

@[simp, grind =]
theorem ulfgwGradG_apply (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulfgwGradG α C A B Q R g l =
      α * (linearFactoredCost C Q R g - vecMass g * ulotOmega C Q R l / (g l) ^ 2) +
        (1 - α) * ulgwGradG A B Q R g l := (rfl)

/-- Symmetric specialization of `ulfgwGradG` when `Aᵀ = A` and `Bᵀ = B`. -/
theorem ulfgwGradG_of_symm (α : ℝ) (C : Matrix ι κ ℝ) {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulfgwGradG α C A B Q R g l =
      α * (linearFactoredCost C Q R g - vecMass g * ulotOmega C Q R l / (g l) ^ 2) +
        (1 - α) * (4 * ulgwOmega A B Q R g l / (g l) ^ 2) := by
  rw [ulfgwGradG_apply, ulgwGradG_of_symm hA hB]

/-- Exact directional derivative `d/dt|_{t=0} ulfgwSmoothEnergy α C A B (Q + t • dQ) R g =
⟨ulfgwGradQ α C A B Q R g, dQ⟩`. -/
theorem hasDerivAt_ulfgwSmoothEnergy_Q (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (Q dQ : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ulfgwSmoothEnergy α C A B (Q + t • dQ) R g)
      ⟪ulfgwGradQ α C A B Q R g, dQ⟫_ℝ 0 := by
  have hLin := (hasDerivAt_linearFactoredCost_Q C Q dQ R g 0).const_mul (α * vecMass g)
  have hQuad := (hasDerivAt_gwFactoredEnergy_Q A B Q dQ R g).const_mul (1 - α)
  convert hLin.add hQuad using 1
  · funext t; simp [ulfgwSmoothEnergy_def, mul_assoc]
  · simp only [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [ulfgwGradQ_apply, ulotGradQ_apply, Matrix.mul_apply]; ring

/-- Exact directional derivative `d/dt|_{t=0} ulfgwSmoothEnergy α C A B Q (R + t • dR) g =
⟨ulfgwGradR α C A B Q R g, dR⟩`. -/
theorem hasDerivAt_ulfgwSmoothEnergy_R (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R dR : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ulfgwSmoothEnergy α C A B Q (R + t • dR) g)
      ⟪ulfgwGradR α C A B Q R g, dR⟫_ℝ 0 := by
  have hLin := (hasDerivAt_linearFactoredCost_R C Q R dR g 0).const_mul (α * vecMass g)
  have hQuad := (hasDerivAt_gwFactoredEnergy_R A B Q R dR g).const_mul (1 - α)
  convert hLin.add hQuad using 1
  · funext t; simp [ulfgwSmoothEnergy_def, mul_assoc]
  · simp only [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [ulfgwGradR_apply, ulotGradR_apply, Matrix.mul_apply, Matrix.transpose_apply]; ring

/-- Exact directional derivative `d/dt|_{t=0} ulfgwSmoothEnergy α C A B Q R (g + t dg) =
ulfgwGradG α C A B Q R g ⬝ᵥ dg` whenever `∀ l, g l ≠ 0`. -/
theorem hasDerivAt_ulfgwSmoothEnergy_g (α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) {g : ρ → ℝ}
    (hg : ∀ l, g l ≠ 0) (dg : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ulfgwSmoothEnergy α C A B Q R (fun l ↦ g l + t * dg l))
      (ulfgwGradG α C A B Q R g ⬝ᵥ dg) 0 := by
  have hMass : HasDerivAt (fun t : ℝ ↦ vecMass (fun l ↦ g l + t * dg l)) (∑ l, dg l) 0 := by
    rw [show (fun t : ℝ ↦ vecMass (fun l ↦ g l + t * dg l)) = fun t ↦ ∑ l, (g l + t * dg l)
      from funext fun t ↦ vecMass_def _]
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dg l)).const_add (g l)
  have hLin := hasDerivAt_linearFactoredCost_g C Q R hg dg
  have hProd := (hMass.mul hLin).const_mul α
  have hQuad := (hasDerivAt_gwFactoredEnergy_g A B Q R hg dg).const_mul (1 - α)
  convert hProd.add hQuad using 1
  · funext t; simp [ulfgwSmoothEnergy_def, mul_assoc]
  · simp only [zero_mul, add_zero, dotProduct, ulfgwGradG_apply, ulotGradG_apply,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- First ULFGW proximal kernel `ξ⁽¹⁾ = Q ⊙ exp(-γ ∇_Q ℋ)`. -/
def ulfgwKernelQ (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦ Q i l * Real.exp (-γ * ulfgwGradQ α C A B Q R g i l)

theorem ulfgwKernelQ_def (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwKernelQ γ α C A B Q R g =
      Matrix.of fun i l ↦ Q i l * Real.exp (-γ * ulfgwGradQ α C A B Q R g i l) := (rfl)

@[simp, grind =]
theorem ulfgwKernelQ_apply (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (i : ι) (l : ρ) :
    ulfgwKernelQ γ α C A B Q R g i l =
      Q i l * Real.exp (-γ * ulfgwGradQ α C A B Q R g i l) := (rfl)

/-- Second ULFGW proximal kernel `ξ⁽²⁾ = R ⊙ exp(-γ ∇_R ℋ)`. -/
def ulfgwKernelR (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix κ ρ ℝ :=
  Matrix.of fun j l ↦ R j l * Real.exp (-γ * ulfgwGradR α C A B Q R g j l)

theorem ulfgwKernelR_def (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwKernelR γ α C A B Q R g =
      Matrix.of fun j l ↦ R j l * Real.exp (-γ * ulfgwGradR α C A B Q R g j l) := (rfl)

@[simp, grind =]
theorem ulfgwKernelR_apply (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (j : κ) (l : ρ) :
    ulfgwKernelR γ α C A B Q R g j l =
      R j l * Real.exp (-γ * ulfgwGradR α C A B Q R g j l) := (rfl)

/-- Third ULFGW proximal kernel `ξ⁽³⁾ = g ⊙ exp(-γ ∇_g ℋ)`. -/
def ulfgwKernelG (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) : ℝ :=
  g l * Real.exp (-γ * ulfgwGradG α C A B Q R g l)

theorem ulfgwKernelG_def (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulfgwKernelG γ α C A B Q R g l =
      g l * Real.exp (-γ * ulfgwGradG α C A B Q R g l) := (rfl)

@[simp, grind =]
theorem ulfgwKernelG_apply (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulfgwKernelG γ α C A B Q R g l =
      g l * Real.exp (-γ * ulfgwGradG α C A B Q R g l) := (rfl)

/-- At `α = 0`, `ulfgwGradQ` reduces to `ulgwGradQ`. -/
@[simp]
theorem ulfgwGradQ_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradQ 0 C A B Q R g = ulgwGradQ A B Q R g := by ext i l; simp

/-- At `α = 0`, `ulfgwGradR` reduces to `ulgwGradR`. -/
@[simp]
theorem ulfgwGradR_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradR 0 C A B Q R g = ulgwGradR A B Q R g := by ext j l; simp

/-- At `α = 0`, `ulfgwGradG` reduces to `ulgwGradG`. -/
@[simp]
theorem ulfgwGradG_zero (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradG 0 C A B Q R g = ulgwGradG A B Q R g := by funext l; simp

/-- Strict positivity of `ulfgwKernelQ` when `Q` is strictly positive. -/
theorem isPosMat_ulfgwKernelQ (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    IsPosMat (ulfgwKernelQ γ α C A B Q R g) :=
  isPosMat_iff.mpr fun i l ↦ mul_pos (isPosMat_iff.mp hQ i l) (Real.exp_pos _)

/-- Strict positivity of `ulfgwKernelR` when `R` is strictly positive. -/
theorem isPosMat_ulfgwKernelR (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) {R : Matrix κ ρ ℝ} (hR : IsPosMat R) (g : ρ → ℝ) :
    IsPosMat (ulfgwKernelR γ α C A B Q R g) :=
  isPosMat_iff.mpr fun j l ↦ mul_pos (isPosMat_iff.mp hR j l) (Real.exp_pos _)

/-- Strict positivity of `ulfgwKernelG` when `g` is strictly positive. -/
theorem isPosVec_ulfgwKernelG (γ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) {g : ρ → ℝ} (hg : IsPosVec g) :
    IsPosVec (ulfgwKernelG γ α C A B Q R g) :=
  isPosVec_iff.mpr fun l ↦ mul_pos (isPosVec_iff.mp hg l) (Real.exp_pos _)

/-- Proximal mirror-descent linearization identity for `(1 / γ) * KL(ζ, ξ_k^{FGW})`. -/
theorem klDivTuple_ulfgwKernel_eq {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) (C : Matrix ι κ ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {Q Q_k : Matrix ι ρ ℝ} {R R_k : Matrix κ ρ ℝ} {g g_k : ρ → ℝ}
    (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g)
    (hQk : IsPosMat Q_k) (hRk : IsPosMat R_k) (hgk : IsPosVec g_k) :
    (1 / γ) * klDivTuple Q (ulfgwKernelQ γ α C A B Q_k R_k g_k)
        R (ulfgwKernelR γ α C A B Q_k R_k g_k) g (ulfgwKernelG γ α C A B Q_k R_k g_k) =
      ⟪ulfgwGradQ α C A B Q_k R_k g_k, Q⟫_ℝ +
        ⟪ulfgwGradR α C A B Q_k R_k g_k, R⟫_ℝ +
        ulfgwGradG α C A B Q_k R_k g_k ⬝ᵥ g +
        (1 / γ) * klDivTuple Q Q_k R R_k g g_k +
        (1 / γ) * ((matMass (ulfgwKernelQ γ α C A B Q_k R_k g_k) - matMass Q_k) +
          (matMass (ulfgwKernelR γ α C A B Q_k R_k g_k) - matMass R_k) +
          (vecMass (ulfgwKernelG γ α C A B Q_k R_k g_k) - vecMass g_k)) := by
  have hQ_part : klDivMat Q (ulfgwKernelQ γ α C A B Q_k R_k g_k) =
      klDivMat Q Q_k + γ * ⟪ulfgwGradQ α C A B Q_k R_k g_k, Q⟫_ℝ +
        (matMass (ulfgwKernelQ γ α C A B Q_k R_k g_k) - matMass Q_k) := by
    simp only [klDivMat_def, Matrix.frobenius_real_inner_eq_sum_mul, matMass_def,
      ulfgwKernelQ_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegMat_iff.mp hQ _ _) (isPosMat_iff.mp hQk _ _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hR_part : klDivMat R (ulfgwKernelR γ α C A B Q_k R_k g_k) =
      klDivMat R R_k + γ * ⟪ulfgwGradR α C A B Q_k R_k g_k, R⟫_ℝ +
        (matMass (ulfgwKernelR γ α C A B Q_k R_k g_k) - matMass R_k) := by
    simp only [klDivMat_def, Matrix.frobenius_real_inner_eq_sum_mul, matMass_def,
      ulfgwKernelR_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegMat_iff.mp hR _ _) (isPosMat_iff.mp hRk _ _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hg_part : klDivVec g (ulfgwKernelG γ α C A B Q_k R_k g_k) =
      klDivVec g g_k + γ * (ulfgwGradG α C A B Q_k R_k g_k ⬝ᵥ g) +
        (vecMass (ulfgwKernelG γ α C A B Q_k R_k g_k) - vecMass g_k) := by
    simp only [klDivVec_def, dotProduct, vecMass_def, ulfgwKernelG_apply]
    simp_rw [klAtom_mul_exp_neg_mul (isNonnegVec_iff.mp hg _) (isPosVec_iff.mp hgk _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [klDivTuple_def, klDivTuple_def, hQ_part, hR_part, hg_part]
  have hγ_inv : (1 / γ) * γ = 1 := one_div_mul_cancel hγ
  linear_combination
    (⟪ulfgwGradQ α C A B Q_k R_k g_k, Q⟫_ℝ +
      ⟪ulfgwGradR α C A B Q_k R_k g_k, R⟫_ℝ +
      (ulfgwGradG α C A B Q_k R_k g_k ⬝ᵥ g)) * hγ_inv

/-- Linear-time evaluation of `linearFactoredCost (C₁ * C₂ᵀ) Q R g` via `C₁ᵀ * Q` and
`C₂ᵀ * R`. -/
theorem linearFactoredCost_mul_transpose {δ : Type*} [Fintype δ]
    (C₁ : Matrix ι δ ℝ) (C₂ : Matrix κ δ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    linearFactoredCost (C₁ * C₂ᵀ) Q R g =
      ∑ l, ((C₁ᵀ * Q)ᵀ * (C₂ᵀ * R)) l l * (g l)⁻¹ := by
  rw [linearFactoredCost_eq_sum_ulotOmega]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ulotOmega_mul_transpose]

/-- Linear-time formula for `ulfgwGradQ` when `C = C₁ C₂ᵀ`, `A = A₁ A₂ᵀ`, and `B = B₁ B₂ᵀ`
with symmetric `A` and `B`. -/
theorem ulfgwGradQ_of_symm_lowRank {δ δ₁ δ₂ : Type*} [Fintype δ] [Fintype δ₁] [Fintype δ₂]
    [DecidableEq ρ] (α : ℝ) (C₁ : Matrix ι δ ℝ) (C₂ : Matrix κ δ ℝ)
    {A₁ A₂ : Matrix ι δ₁ ℝ} {B₁ B₂ : Matrix κ δ₂ ℝ}
    (hA : (A₁ * A₂ᵀ)ᵀ = A₁ * A₂ᵀ) (hB : (B₁ * B₂ᵀ)ᵀ = B₁ * B₂ᵀ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradQ α (C₁ * C₂ᵀ) (A₁ * A₂ᵀ) (B₁ * B₂ᵀ) Q R g = Matrix.of fun i l ↦
      α * vecMass g * (C₁ * (C₂ᵀ * R)) i l * (g l)⁻¹ +
        (1 - α) * (2 * ((Matrix.of fun i' (p : δ₁ × δ₁) ↦ A₁ i' p.1 * A₁ i' p.2) *ᵥ
          ((Matrix.of fun i' (p : δ₁ × δ₁) ↦ A₂ i' p.1 * A₂ i' p.2)ᵀ *ᵥ Q.rowSum)) i -
          4 * (A₁ * (((A₂ᵀ * Q) * Matrix.diagonal (fun l' ↦ (g l')⁻¹) * (B₁ᵀ * R)ᵀ) *
            (B₂ᵀ * R))) i l * (g l)⁻¹) := by
  ext i l
  rw [ulfgwGradQ_apply, Matrix.of_apply, ulgwGradQ_of_symm_lowRank hA hB, Matrix.of_apply,
    Matrix.mul_assoc]

/-- Linear-time formula for `ulfgwGradR` when `C = C₁ C₂ᵀ`, `A = A₁ A₂ᵀ`, and `B = B₁ B₂ᵀ`
with symmetric `A` and `B`. -/
theorem ulfgwGradR_of_symm_lowRank {δ δ₁ δ₂ : Type*} [Fintype δ] [Fintype δ₁] [Fintype δ₂]
    [DecidableEq ρ] (α : ℝ) (C₁ : Matrix ι δ ℝ) (C₂ : Matrix κ δ ℝ)
    {A₁ A₂ : Matrix ι δ₁ ℝ} {B₁ B₂ : Matrix κ δ₂ ℝ}
    (hA : (A₁ * A₂ᵀ)ᵀ = A₁ * A₂ᵀ) (hB : (B₁ * B₂ᵀ)ᵀ = B₁ * B₂ᵀ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwGradR α (C₁ * C₂ᵀ) (A₁ * A₂ᵀ) (B₁ * B₂ᵀ) Q R g = Matrix.of fun j l ↦
      α * vecMass g * (C₂ * (C₁ᵀ * Q)) j l * (g l)⁻¹ +
        (1 - α) * (2 * ((Matrix.of fun j' (p : δ₂ × δ₂) ↦ B₁ j' p.1 * B₁ j' p.2) *ᵥ
          ((Matrix.of fun j' (p : δ₂ × δ₂) ↦ B₂ j' p.1 * B₂ j' p.2)ᵀ *ᵥ R.rowSum)) j -
          4 * (B₁ * (((B₂ᵀ * R) * Matrix.diagonal (fun l' ↦ (g l')⁻¹) * (A₁ᵀ * Q)ᵀ) *
            (A₂ᵀ * Q))) j l * (g l)⁻¹) := by
  ext j l
  rw [ulfgwGradR_apply, Matrix.of_apply, ulgwGradR_of_symm_lowRank hA hB, Matrix.of_apply,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Linear-time formula for `ulfgwGradG` when `C = C₁ C₂ᵀ`, `A = A₁ A₂ᵀ`, and `B = B₁ B₂ᵀ`
with symmetric `A` and `B`. -/
theorem ulfgwGradG_of_symm_lowRank {δ δ₁ δ₂ : Type*} [Fintype δ] [Fintype δ₁] [Fintype δ₂]
    [DecidableEq ρ] (α : ℝ) (C₁ : Matrix ι δ ℝ) (C₂ : Matrix κ δ ℝ)
    {A₁ A₂ : Matrix ι δ₁ ℝ} {B₁ B₂ : Matrix κ δ₂ ℝ}
    (hA : (A₁ * A₂ᵀ)ᵀ = A₁ * A₂ᵀ) (hB : (B₁ * B₂ᵀ)ᵀ = B₁ * B₂ᵀ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l : ρ) :
    ulfgwGradG α (C₁ * C₂ᵀ) (A₁ * A₂ᵀ) (B₁ * B₂ᵀ) Q R g l =
      α * ((∑ l', ((C₁ᵀ * Q)ᵀ * (C₂ᵀ * R)) l' l' * (g l')⁻¹) -
        vecMass g * ((C₁ᵀ * Q)ᵀ * (C₂ᵀ * R)) l l / (g l) ^ 2) +
      (1 - α) * (4 * ((A₁ᵀ * Q)ᵀ *
        ((A₂ᵀ * Q) * Matrix.diagonal (fun l' ↦ (g l')⁻¹) * (B₁ᵀ * R)ᵀ) *
        (B₂ᵀ * R)) l l / (g l) ^ 2) := by
  rw [ulfgwGradG_of_symm _ _ hA hB, linearFactoredCost_mul_transpose, ulotOmega_mul_transpose,
    ulgwOmega_lowRank]

/-- Adaptive proximal step size `γ_k = γ₀ / max(‖∇_Q ℋ‖_∞², ‖∇_R ℋ‖_∞², ‖∇_g ℋ‖_∞²)` for
ULFGW. -/
def ulfgwAdaptiveStepSize (γ₀ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  γ₀ / max (matInfNorm (ulfgwGradQ α C A B Q R g) ^ 2)
    (max (matInfNorm (ulfgwGradR α C A B Q R g) ^ 2)
      (vecInfNorm (ulfgwGradG α C A B Q R g) ^ 2))

theorem ulfgwAdaptiveStepSize_def (γ₀ α : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    ulfgwAdaptiveStepSize γ₀ α C A B Q R g =
      γ₀ / max (matInfNorm (ulfgwGradQ α C A B Q R g) ^ 2)
        (max (matInfNorm (ulfgwGradR α C A B Q R g) ^ 2)
          (vecInfNorm (ulfgwGradG α C A B Q R g) ^ 2)) :=
  (rfl)

theorem ulfgwAdaptiveStepSize_nonneg {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (α : ℝ) (C : Matrix ι κ ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    0 ≤ ulfgwAdaptiveStepSize γ₀ α C A B Q R g :=
  div_nonneg hγ₀ (le_max_of_le_left (sq_nonneg _))

theorem ulfgwAdaptiveStepSize_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (α : ℝ) (C : Matrix ι κ ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (hnonzero : 0 < max (matInfNorm (ulfgwGradQ α C A B Q R g) ^ 2)
      (max (matInfNorm (ulfgwGradR α C A B Q R g) ^ 2)
        (vecInfNorm (ulfgwGradG α C A B Q R g) ^ 2))) :
    0 < ulfgwAdaptiveStepSize γ₀ α C A B Q R g :=
  div_pos hγ₀ hnonzero

/-- Specification predicate for a single outer mirror-descent proximal iteration in ULFGW:
given `(Q, R, g)` and `γ = ulfgwAdaptiveStepSize γ₀ α C A B Q R g`, `(Q', R', g') ∈ Π_r`
minimizes the proximal KL barycenter objective around the ULFGW running kernels. -/
def IsUlfgwProxStep (γ₀ α τ₁ τ₂ : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) : Prop :=
  let γ := ulfgwAdaptiveStepSize γ₀ α C A B Q R g
  let Ξ₁ := ulfgwKernelQ γ α C A B Q R g
  let Ξ₂ := ulfgwKernelR γ α C A B Q R g
  let ξ₃ := ulfgwKernelG γ α C A B Q R g
  (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
    IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
      (lowRankFactorSet ι κ ρ) (Q', R', g')

theorem isUlfgwProxStep_def (γ₀ α τ₁ τ₂ : ℝ) (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ)
    (g : ρ → ℝ) (Q' : Matrix ι ρ ℝ) (R' : Matrix κ ρ ℝ) (g' : ρ → ℝ) :
    IsUlfgwProxStep γ₀ α τ₁ τ₂ C A B a b Q R g Q' R' g' =
      (let γ := ulfgwAdaptiveStepSize γ₀ α C A B Q R g
       let Ξ₁ := ulfgwKernelQ γ α C A B Q R g
       let Ξ₂ := ulfgwKernelR γ α C A B Q R g
       let ξ₃ := ulfgwKernelG γ α C A B Q R g
       (Q', R', g') ∈ lowRankFactorSet ι κ ρ ∧
         IsMinOn (fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2)
           (lowRankFactorSet ι κ ρ) (Q', R', g')) := (rfl)

/-- Canonical exact outer proximal step operator for ULFGW, producing the unique global
minimizer `(Q', R', g') ∈ Π_r⁺` of the proximal KL barycenter subproblem when `γ₀, τ₁, τ₂ > 0`,
`a, b > 0`, `(Q, R, g)` is strictly positive, and the gradient norm is nonzero. -/
def ulfgwProxStep [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (α : ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulfgwGradQ α C A B Q R g) ^ 2)
      (max (matInfNorm (ulfgwGradR α C A B Q R g) ^ 2)
        (vecInfNorm (ulfgwGradG α C A B Q R g) ^ 2))) :
    Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ) :=
  let γ := ulfgwAdaptiveStepSize γ₀ α C A B Q R g
  let hγ : 0 < γ := ulfgwAdaptiveStepSize_pos hγ₀ α C A B Q R g hgrad
  let ex := barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb
    (isPosMat_ulfgwKernelQ γ α C A B hQ R g) (isPosMat_ulfgwKernelR γ α C A B Q hR g)
    (isPosVec_ulfgwKernelG γ α C A B Q R hg)
  (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose)

/-- The canonical ULFGW proximal step `ulfgwProxStep` lies in `Π_r⁺` and satisfies
`IsUlfgwProxStep`. -/
theorem ulfgwProxStep_spec [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (α : ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulfgwGradQ α C A B Q R g) ^ 2)
      (max (matInfNorm (ulfgwGradR α C A B Q R g) ^ 2)
        (vecInfNorm (ulfgwGradG α C A B Q R g) ^ 2))) :
    let next := ulfgwProxStep hγ₀ α hτ₁ hτ₂ C A B ha hb hQ hR hg hgrad
    next ∈ posLowRankFactorSet ι κ ρ ∧
      IsUlfgwProxStep γ₀ α τ₁ τ₂ C A B a b Q R g next.1 next.2.1 next.2.2 := by
  dsimp only [ulfgwProxStep]
  set γ := ulfgwAdaptiveStepSize γ₀ α C A B Q R g
  have hγ : 0 < γ := ulfgwAdaptiveStepSize_pos hγ₀ α C A B Q R g hgrad
  have hex := barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb
    (isPosMat_ulfgwKernelQ γ α C A B hQ R g) (isPosMat_ulfgwKernelR γ α C A B Q hR g)
    (isPosVec_ulfgwKernelG γ α C A B Q R hg)
  obtain ⟨f₁Star, h₁Star, f₂Star, h₂Star, hpos, _, _, _, hleast, _⟩ :=
    hex.choose_spec.choose_spec.choose_spec
  refine ⟨hpos, ?_⟩
  rw [isUlfgwProxStep_def]
  refine ⟨(mem_posLowRankFactorSet_iff.mp hpos).1, ?_⟩
  intro ζ hζ
  exact hleast.2 ⟨ζ, hζ, rfl⟩

end UnbalancedLowRankFGW

/-! ### 2. Intended-Domain Witness and Case-1 Gradient Counterexamples -/

section WitnessAndErrata

private lemma fin2_ulfgw_data_spec :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (2 : ℝ) * i.val + j.val + 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 2
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 3
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
    let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
    IsNonnegMat C ∧ Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = 0) ∧ (∀ j, B j j = 0) ∧
      IsNonnegMat A ∧ IsNonnegMat B ∧ IsPosVec a ∧ vecMass a = 1 ∧
      (Q, Q, a) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) := by
  intro C A B Q a
  have hQpos : IsPosMat Q := isPosMat_iff.mpr fun _ _ ↦ by norm_num [Q]
  have hapos : IsPosVec a := isPosVec_iff.mpr fun _ ↦ by norm_num [a]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hapos, ?_, ?_⟩
  · exact isNonnegMat_iff.mpr fun i j ↦ by simp only [C, Matrix.of_apply]; positivity
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.transpose_apply]
  · ext j k; fin_cases j <;> fin_cases k <;> simp [B, Matrix.transpose_apply]
  · intro i; simp [A]
  · intro j; simp [B]
  · exact isNonnegMat_iff.mpr fun i j ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> norm_num
  · exact isNonnegMat_iff.mpr fun j k ↦ by simp only [B, Matrix.of_apply]; split_ifs <;> norm_num
  · simp [vecMass_def, a]
  · refine mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
      ⟨hQpos.isNonnegMat, hQpos.isNonnegMat, hapos.isNonnegVec, ?_, ?_⟩, hQpos, hQpos, hapos⟩
    · ext l; simp [Matrix.colSum_apply, Q, a]; norm_num
    · ext l; simp [Matrix.colSum_apply, Q, a]; norm_num

/-- Non-vacuity witness: there exist nondegenerate `Fin 2` matrices `C, A, B` (`A, B` symmetric
pseudometric costs), `α ∈ (0, 1)`, positive simplex marginals `a, b`, a strictly positive `Π_r⁺`
triplet `(Q, R, g)`, and positive parameters `γ, τ₁, τ₂` with both `ulotOmega > 0` and
`ulgwOmega > 0`. -/
theorem exists_ulfgw_witness :
    ∃ (α : ℝ) (C A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (γ τ₁ τ₂ : ℝ),
      α ∈ Icc (0 : ℝ) 1 ∧ 0 < α ∧ α < 1 ∧
      IsNonnegMat C ∧ Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = 0) ∧ (∀ j, B j j = 0) ∧
      IsNonnegMat A ∧ IsNonnegMat B ∧ IsPosVec a ∧ IsPosVec b ∧
      vecMass a = 1 ∧ vecMass b = 1 ∧ (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      0 < γ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < ulotOmega C Q R 0 ∧ 0 < ulgwOmega A B Q R g 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (2 : ℝ) * i.val + j.val + 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 3
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  rcases fin2_ulfgw_data_spec with ⟨hC, hA, hB, hAd, hBd, hAnn, hBnn, ha, hma, hζ⟩
  refine ⟨1 / 2, C, A, B, a, a, Q, Q, a, 1, 1, 1,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    hC, hA, hB, hAd, hBd, hAnn, hBnn, ha, ha, hma, hma, hζ,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simp only [ulotOmega_apply, C, Q, Fin.sum_univ_two]; norm_num
  · simp only [ulgwOmega_apply, factoredCoupling_apply, Matrix.mul_apply, Matrix.transpose_apply,
      A, B, Q, a, Fin.sum_univ_two]
    norm_num

/-- Non-vacuity witness for `ulfgwProxStep` and `ulfgwProxStep_spec`: there exist non-degenerate
`Fin 2` matrices `C, A, B` (`A, B` symmetric zero-diagonal pseudometric costs), `α = 1 / 2 ∈
(0, 1)`, `a, b ∈ Δ₂⁺`, and `(Q, R, g) ∈ Π_2⁺` where the gradient norm is strictly positive and
`ulfgwProxStep` outputs `(Q', R', g') ∈ Π_2⁺` satisfying `IsUlfgwProxStep`. -/
theorem exists_ulfgwProxStep_nonvacuous :
    ∃ (α : ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ)
      (a b : Fin 2 → ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
      (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      α ∈ Icc (0 : ℝ) 1 ∧ 0 < α ∧ α < 1 ∧
      IsNonnegMat C ∧ Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = 0) ∧ (∀ j, B j j = 0) ∧
      IsNonnegMat A ∧ IsNonnegMat B ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧
      (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      0 < max (matInfNorm (ulfgwGradQ α C A B Q R g) ^ 2)
        (max (matInfNorm (ulfgwGradR α C A B Q R g) ^ 2)
          (vecInfNorm (ulfgwGradG α C A B Q R g) ^ 2)) ∧
      (Q', R', g') ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      IsUlfgwProxStep 1 α 1 1 C A B a b Q R g Q' R' g' := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (2 : ℝ) * i.val + j.val + 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 3
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  rcases fin2_ulfgw_data_spec with ⟨hC, hA, hB, hAd, hBd, hAnn, hBnn, ha, hma, hζ⟩
  have hA' : Aᵀ = A := hA
  have hB' : Bᵀ = B := hB
  have ha_simp : IsPosSimplexVec a :=
    isPosSimplexVec_iff.mpr ⟨ha, by rw [← vecMass_def]; exact hma⟩
  rcases mem_posLowRankFactorSet_iff.mp hζ with ⟨_, hQ_pos, _, _⟩
  have h00 : ulfgwGradQ (1 / 2) C A B Q Q a 0 0 ≠ 0 := by
    rw [ulfgwGradQ_of_symm (1 / 2) C hA' hB']
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.mulVec,
      dotProduct, Matrix.rowSum_apply, factoredCoupling_apply, vecMass_def, A, B, C, Q, a,
      Fin.sum_univ_two]
    norm_num
  have hgrad : 0 < max (matInfNorm (ulfgwGradQ (1 / 2) C A B Q Q a) ^ 2)
      (max (matInfNorm (ulfgwGradR (1 / 2) C A B Q Q a) ^ 2)
        (vecInfNorm (ulfgwGradG (1 / 2) C A B Q Q a) ^ 2)) :=
    lt_max_of_lt_left (sq_pos_of_pos (lt_of_lt_of_le (abs_pos.mpr h00)
      (abs_le_matInfNorm (ulfgwGradQ (1 / 2) C A B Q Q a) 0 0)))
  obtain ⟨hnext_pos, hnext_step⟩ :=
    ulfgwProxStep_spec one_pos (1 / 2) one_pos one_pos C A B ha ha hQ_pos hQ_pos ha hgrad
  exact ⟨1 / 2, C, A, B, a, a, Q, Q, a, _, _, _,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    hC, hA, hB, hAd, hBd, hAnn, hBnn, ha_simp, ha_simp, hζ, hgrad, hnext_pos, hnext_step⟩

/-- Concrete `Fin 2` counterexample showing that for asymmetric `C` and distinct symmetric
pseudometric costs `A ≠ B`, with `α = 1 / 2`, positive `a, b`, and
`(Q, R, g) ∈ posLowRankFactorSet`:
1. `ulfgwGradQ ≠ ulfgwGradR`, so substituting `∇_Q ℋ` for `∇_R ℋ` in the second kernel
   `R ⊙ exp(-γ ∇_Q ℋ)` disagrees with `ulfgwKernelR`.
2. Dropping the marginal quadratic factors `A^{⊙2}` and `B^{⊙2}` and flipping the quadratic
   cross-term signs in `∇_Q`, `∇_R`, and `∇_g` breaks the exact `HasDerivAt` identities for
   `ulfgwSmoothEnergy`. -/
theorem exists_counterexample_ulfgwGrad_printed :
    ∃ (α γ : ℝ) (C A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R dQ dR : Matrix (Fin 2) (Fin 2) ℝ) (g dg : Fin 2 → ℝ),
      α ∈ Icc (0 : ℝ) 1 ∧ 0 < γ ∧
      IsNonnegMat C ∧ Aᵀ = A ∧ Bᵀ = B ∧ (∀ i, A i i = 0) ∧ (∀ j, B j j = 0) ∧
      IsNonnegMat A ∧ IsNonnegMat B ∧ IsPosVec a ∧ IsPosVec b ∧
      vecMass a = 1 ∧ vecMass b = 1 ∧ (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      (let printedKernelR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦
        R j l * Real.exp (-γ * ulfgwGradQ α C A B Q R g j l)
       let printedGradQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i l ↦
        α * vecMass g * (C * R) i l * (g l)⁻¹ +
          (1 - α) * (2 * Q.rowSum i + 4 * (A * factoredCoupling Q R g * B * R) i l * (g l)⁻¹)
       let printedGradR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦
        α * vecMass g * (Cᵀ * Q) j l * (g l)⁻¹ +
          (1 - α) * (2 * R.rowSum j +
            4 * (B * (factoredCoupling Q R g)ᵀ * A * Q) j l * (g l)⁻¹)
       let printedGradG : Fin 2 → ℝ := fun l ↦
        α * (linearFactoredCost C Q R g - vecMass g * ulotOmega C Q R l / (g l) ^ 2) -
          4 * (1 - α) * ulgwOmega A B Q R g l / (g l) ^ 2
       ulfgwGradQ α C A B Q R g ≠ ulfgwGradR α C A B Q R g ∧
       printedKernelR ≠ ulfgwKernelR γ α C A B Q R g ∧
       ¬ HasDerivAt (fun t : ℝ ↦ ulfgwSmoothEnergy α C A B (Q + t • dQ) R g)
          ⟪printedGradQ, dQ⟫_ℝ 0 ∧
       ¬ HasDerivAt (fun t : ℝ ↦ ulfgwSmoothEnergy α C A B Q (R + t • dR) g)
          ⟪printedGradR, dR⟫_ℝ 0 ∧
       ¬ HasDerivAt (fun t : ℝ ↦ ulfgwSmoothEnergy α C A B Q R (fun l ↦ g l + t * dg l))
          (printedGradG ⬝ᵥ dg) 0) := by
  let α : ℝ := 1 / 2
  let γ : ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (2 : ℝ) * i.val + j.val + 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 3
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let b : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  let g : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let dQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i l ↦ if i = 0 ∧ l = 0 then 1 else 0
  let dR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦ if j = 0 ∧ l = 0 then 1 else 0
  let dg : Fin 2 → ℝ := ![1, 0]
  rcases fin2_ulfgw_data_spec with ⟨hC, hA, hB, hAd, hBd, hAnn, hBnn, ha, hma, hζ⟩
  have hA' : Aᵀ = A := hA
  have hB' : Bᵀ = B := hB
  have hg : ∀ l, g l ≠ 0 := fun l ↦ by fin_cases l <;> simp [g]
  refine ⟨α, γ, C, A, B, a, b, Q, R, dQ, dR, g, dg, ⟨by norm_num [α], by norm_num [α]⟩,
    by norm_num [γ], hC, hA', hB', hAd, hBd, hAnn, hBnn, ha, ha, hma, hma, hζ, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [ulfgwGradQ_of_symm α C hA' hB', ulfgwGradR_of_symm α C hA' hB'] at h00
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.mulVec,
      dotProduct, Matrix.rowSum_apply, factoredCoupling_apply, Matrix.transpose_apply,
      vecMass_def, α, A, B, C, Q, R, g, Fin.sum_univ_two] at h00
    norm_num at h00
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [Matrix.of_apply, ulfgwKernelR_apply, ulfgwGradQ_of_symm α C hA' hB',
      ulfgwGradR_of_symm α C hA' hB'] at h00
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.mulVec,
      dotProduct, Matrix.rowSum_apply, factoredCoupling_apply, Matrix.transpose_apply,
      vecMass_def, α, γ, A, B, C, Q, R, g, Fin.sum_univ_two] at h00
    have hexp := Real.exp_injective (mul_left_cancel₀ (by norm_num [R] : (1 / 4 : ℝ) ≠ 0)
      (by simpa [R] using h00))
    norm_num at hexp
  · intro hbad
    have heq := hbad.unique (hasDerivAt_ulfgwSmoothEnergy_Q α C A B Q dQ R g)
    rw [ulfgwGradQ_of_symm α C hA' hB'] at heq
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply, Matrix.mul_apply,
      Matrix.hadamard_apply, Matrix.mulVec, dotProduct, Matrix.rowSum_apply,
      factoredCoupling_apply, vecMass_def, α, A, B, C, Q, R, g, dQ, Fin.sum_univ_two] at heq
    norm_num at heq
  · intro hbad
    have heq := hbad.unique (hasDerivAt_ulfgwSmoothEnergy_R α C A B Q R dR g)
    rw [ulfgwGradR_of_symm α C hA' hB'] at heq
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply, Matrix.mul_apply,
      Matrix.hadamard_apply, Matrix.mulVec, dotProduct, Matrix.rowSum_apply,
      factoredCoupling_apply, Matrix.transpose_apply, vecMass_def, α, A, B, C, Q, R, g, dR,
      Fin.sum_univ_two] at heq
    norm_num at heq
  · intro hbad
    have heq := hbad.unique (hasDerivAt_ulfgwSmoothEnergy_g α C A B Q R hg dg)
    simp only [dotProduct, ulfgwGradG_of_symm α C hA' hB', linearFactoredCost_def,
      Matrix.frobenius_real_inner_eq_sum_mul, ulotOmega_apply, ulgwOmega_apply,
      factoredCoupling_apply, Matrix.mul_apply, Matrix.transpose_apply, vecMass_def,
      α, A, B, C, Q, R, g, dg, Fin.sum_univ_two] at heq
    norm_num at heq

end WitnessAndErrata

end Papers.arxiv_2305_19727
