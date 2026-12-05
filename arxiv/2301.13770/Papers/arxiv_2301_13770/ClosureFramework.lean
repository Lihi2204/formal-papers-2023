module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Energy-Conserving Neural Network for Turbulence Closure Modeling",
   arXiv:2301.13770, https://arxiv.org/abs/2301.13770. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13770.DiscreteFiltering
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Structure-Preserving Turbulence Closure Framework

Formalizes Sections 3.1 and 3.3 of van Gastelen, Edeling, and Sanderse (`arXiv:2301.13770`),
establishing the block-extended energy-conserving/dissipative closure ODE, Lyapunov `L²` stability,
backscatter capability, and exact momentum conservation via zero-sum periodic stencil operators.

## Main declarations

- Block mass matrix and extended energy: `massMatrix₂` (`massMatrix₂_def`), `invMassMatrix₂`
  (`invMassMatrix₂_def`, `invMassMatrix₂_inl`, `invMassMatrix₂_inr`),
  `diagonal_massMatrix₂_eq_fromBlocks`, `weightedInner_massMatrix₂`, `extendedEnergy`,
  `extendedEnergy_eq_add`, `extendedEnergy_nonneg`.
- Factored closure operators and extended RHS: `diffusiveOp`, `advectiveOp`, `extendedRHS`,
  `extendedRHSFromOps`, `extendedRHSFromOps_eq_extendedRHS`.
- Energy balance, Lyapunov stability, and backscatter: `hasDerivAt_extendedEnergy`,
  `extendedEnergy_deriv_nonpos`, `extendedEnergy_antitone_of_dissipative`,
  `weightedNormSq_le_of_dissipative`, `extendedEnergy_const_of_conservative`,
  `backscatter_witness`.
- Centered periodic stencils and momentum conservation: `zeroSumWeights`, `sum_zeroSumWeights`,
  `periodicStencilMatrix`, `periodicStencilMatrix_mulVec_apply`,
  `periodicStencilMatrix_mulVec_const`, `periodicStencilMatrix_zeroSumWeights_mulVec_one`,
  `constrainedBlockOp`, `constrainedBlockOp_mulVec_one_zero`, `momentum_extendedRHSFromOps`,
  `hasDerivAt_momentum_extended`.

## Source correspondence

- `sections/framework.tex`:
  - , , : `massMatrix₂`,
    `diagonal_massMatrix₂_eq_fromBlocks`, `weightedInner_massMatrix₂`, `extendedEnergy`,
    `extendedEnergy_eq_add`.
  - , , : `diffusiveOp`, `advectiveOp`,
    `extendedRHS`, `extendedRHSFromOps`, `extendedRHSFromOps_eq_extendedRHS`.
  - : `hasDerivAt_extendedEnergy`, `extendedEnergy_deriv_nonpos`,
    `extendedEnergy_antitone_of_dissipative`, `weightedNormSq_le_of_dissipative`,
    `extendedEnergy_const_of_conservative`, `backscatter_witness`.
  - , , :
    `zeroSumWeights`, `sum_zeroSumWeights`, `periodicStencilMatrix`, `constrainedBlockOp`,
    `constrainedBlockOp_mulVec_one_zero`, `momentum_extendedRHSFromOps`,
    `hasDerivAt_momentum_extended`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2301_13770

/-! ### Block Mass Matrix and Extended Kinetic Energy -/

section ExtendedEnergy

variable {ιc : Type*}

/-- Concatenated block-diagonal mass weights `Ω₂ = diag(Ω, Ω)` on `ιc ⊕ ιc`. -/
def massMatrix₂ (Ω : ιc → ℝ) : ιc ⊕ ιc → ℝ :=
  Sum.elim Ω Ω

lemma massMatrix₂_def (Ω : ιc → ℝ) : massMatrix₂ Ω = Sum.elim Ω Ω := by rfl

@[simp, grind =]
theorem massMatrix₂_inl (Ω : ιc → ℝ) (i : ιc) : massMatrix₂ Ω (Sum.inl i) = Ω i := by rfl

@[simp, grind =]
theorem massMatrix₂_inr (Ω : ιc → ℝ) (i : ιc) : massMatrix₂ Ω (Sum.inr i) = Ω i := by rfl

/-- Block-matrix representation `diag(Ω₂) = fromBlocks (diag Ω) 0 0 (diag Ω)`. -/
theorem diagonal_massMatrix₂_eq_fromBlocks [DecidableEq ιc] (Ω : ιc → ℝ) :
    Matrix.diagonal (massMatrix₂ Ω) =
      Matrix.fromBlocks (Matrix.diagonal Ω) 0 0 (Matrix.diagonal Ω) := by
  ext x y
  cases x <;> cases y <;> simp [massMatrix₂_def, Matrix.diagonal_apply]

/-- Elementwise inverse block mass weights `Ω₂⁻¹ = diag(Ω⁻¹, Ω⁻¹)` on `ιc ⊕ ιc`. -/
noncomputable def invMassMatrix₂ (Ω : ιc → ℝ) : ιc ⊕ ιc → ℝ :=
  fun x ↦ (massMatrix₂ Ω x)⁻¹

lemma invMassMatrix₂_def (Ω : ιc → ℝ) :
    invMassMatrix₂ Ω = fun x ↦ (massMatrix₂ Ω x)⁻¹ := by rfl

@[simp, grind =]
theorem invMassMatrix₂_apply (Ω : ιc → ℝ) (x : ιc ⊕ ιc) :
    invMassMatrix₂ Ω x = (massMatrix₂ Ω x)⁻¹ := by rfl

theorem invMassMatrix₂_inl (Ω : ιc → ℝ) (i : ιc) :
    invMassMatrix₂ Ω (Sum.inl i) = (Ω i)⁻¹ := by rfl

theorem invMassMatrix₂_inr (Ω : ιc → ℝ) (i : ιc) :
    invMassMatrix₂ Ω (Sum.inr i) = (Ω i)⁻¹ := by rfl

theorem diagonal_massMatrix₂_mul_invMassMatrix₂ [Fintype ιc] [DecidableEq ιc]
    {Ω : ιc → ℝ} (hΩ : ∀ i, Ω i ≠ 0) :
    Matrix.diagonal (massMatrix₂ Ω) * Matrix.diagonal (invMassMatrix₂ Ω) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    have hx : massMatrix₂ Ω x ≠ 0 := by cases x <;> exact hΩ _
    exact mul_inv_cancel₀ hx
  · rfl

/-- The `Ω₂`-weighted inner product splits additively across resolved and SGS components. -/
theorem weightedInner_massMatrix₂ [Fintype ιc] (Ω u₁ s₁ u₂ s₂ : ιc → ℝ) :
    weightedInner (massMatrix₂ Ω) (Sum.elim u₁ s₁) (Sum.elim u₂ s₂) =
      weightedInner Ω u₁ u₂ + weightedInner Ω s₁ s₂ := by
  simp only [weightedInner_apply, Fintype.sum_sum_type, massMatrix₂_inl, massMatrix₂_inr,
    Sum.elim_inl, Sum.elim_inr]

/-- Extended total kinetic energy `E_s(u, s) = (1 / 2) ‖(u, s)‖_{Ω₂}²`. -/
noncomputable def extendedEnergy [Fintype ιc] (Ω u s : ιc → ℝ) : ℝ :=
  discreteEnergy (massMatrix₂ Ω) (Sum.elim u s)

lemma extendedEnergy_def [Fintype ιc] (Ω u s : ιc → ℝ) :
    extendedEnergy Ω u s = discreteEnergy (massMatrix₂ Ω) (Sum.elim u s) := by rfl

/-- Additive splitting `E_s(u, s) = E_Ω(u) + E_Ω(s)` into resolved and SGS energies. -/
theorem extendedEnergy_eq_add [Fintype ιc] (Ω u s : ιc → ℝ) :
    extendedEnergy Ω u s = discreteEnergy Ω u + discreteEnergy Ω s := by
  rw [extendedEnergy_def, discreteEnergy_def, discreteEnergy_def, discreteEnergy_def,
    weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, weightedInner_massMatrix₂]
  ring

/-- Non-negativity of the extended energy when cell volumes are non-negative. -/
theorem extendedEnergy_nonneg [Fintype ιc] {Ω : ιc → ℝ} (hΩ : ∀ i, 0 ≤ Ω i) (u s : ιc → ℝ) :
    0 ≤ extendedEnergy Ω u s := by
  rw [extendedEnergy_eq_add]
  exact add_nonneg (discreteEnergy_nonneg hΩ u) (discreteEnergy_nonneg hΩ s)

/-- The resolved weighted squared norm is bounded above by `2 * E_s(u, s)`. -/
theorem weightedNormSq_le_two_mul_extendedEnergy [Fintype ιc] {Ω : ιc → ℝ}
    (hΩ : ∀ i, 0 ≤ Ω i) (u s : ιc → ℝ) :
    weightedNormSq Ω u ≤ 2 * extendedEnergy Ω u s := by
  rw [extendedEnergy_eq_add, discreteEnergy_def, discreteEnergy_def]
  have hs : 0 ≤ weightedNormSq Ω s := weightedNormSq_nonneg hΩ s
  linarith

end ExtendedEnergy

/-! ### Factored Closure Operators, Extended RHS, Energy Balance, and Backscatter -/

section ExtendedSystem

variable {ιc : Type*}

/-- Factored diffusive operator `Q = diag(q₁, q₂) * B₁`. -/
def diffusiveOp [Fintype ιc] [DecidableEq ιc] (q₁ q₂ : ιc → ℝ)
    (B₁ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ) : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ :=
  Matrix.diagonal (Sum.elim q₁ q₂) * B₁

lemma diffusiveOp_def [Fintype ιc] [DecidableEq ιc] (q₁ q₂ : ιc → ℝ)
    (B₁ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ) :
    diffusiveOp q₁ q₂ B₁ = Matrix.diagonal (Sum.elim q₁ q₂) * B₁ := by rfl

/-- Factored advective operator `K = B₂ᵀ * diag(k₁, k₂) * B₃`. -/
def advectiveOp [Fintype ιc] [DecidableEq ιc] (k₁ k₂ : ιc → ℝ)
    (B₂ B₃ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ) : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ :=
  B₂ᵀ * Matrix.diagonal (Sum.elim k₁ k₂) * B₃

lemma advectiveOp_def [Fintype ιc] [DecidableEq ιc] (k₁ k₂ : ιc → ℝ)
    (B₂ B₃ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ) :
    advectiveOp k₁ k₂ B₂ B₃ = B₂ᵀ * Matrix.diagonal (Sum.elim k₁ k₂) * B₃ := by rfl

/-- Quadratic form identity `Qᵀ Q = B₁ᵀ diag(q₁², q₂²) B₁` for `Q = diag(q₁, q₂) B₁`. -/
theorem diffusiveOp_transpose_mul [Fintype ιc] [DecidableEq ιc] (q₁ q₂ : ιc → ℝ)
    (B₁ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ) :
    (diffusiveOp q₁ q₂ B₁)ᵀ * diffusiveOp q₁ q₂ B₁ =
      B₁ᵀ * Matrix.diagonal (fun x ↦ Sum.elim q₁ q₂ x ^ 2) * B₁ := by
  rw [diffusiveOp_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal (Sum.elim q₁ q₂)), Matrix.diagonal_mul_diagonal,
    Matrix.mul_assoc]
  congr 2
  ext x y
  simp only [Matrix.diagonal_apply, sq]

/-- Skew-symmetric difference `K - Kᵀ = B₂ᵀ k B₃ - B₃ᵀ k B₂` for `K = B₂ᵀ k B₃`. -/
theorem advectiveOp_sub_transpose [Fintype ιc] [DecidableEq ιc] (k₁ k₂ : ιc → ℝ)
    (B₂ B₃ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ) :
    advectiveOp k₁ k₂ B₂ B₃ - (advectiveOp k₁ k₂ B₂ B₃)ᵀ =
      B₂ᵀ * Matrix.diagonal (Sum.elim k₁ k₂) * B₃ -
        B₃ᵀ * Matrix.diagonal (Sum.elim k₁ k₂) * B₂ := by
  simp only [advectiveOp_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Extended structure-preserving right-hand side
`G(u, s) = [f_H(u); 0] + Ω₂⁻¹ ((K - Kᵀ) a - Qᵀ Q a)` with `a = [u; s]`. -/
noncomputable def extendedRHS [Fintype ιc] (Ω : ιc → ℝ) (f_H : (ιc → ℝ) → (ιc → ℝ))
    (K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ)
    (u s : ιc → ℝ) : ιc ⊕ ιc → ℝ :=
  Sum.elim (f_H u) 0 +
    invMassMatrix₂ Ω *
      ((K u s - (K u s)ᵀ) *ᵥ Sum.elim u s - ((Q u s)ᵀ * Q u s) *ᵥ Sum.elim u s)

lemma extendedRHS_def [Fintype ιc] (Ω : ιc → ℝ) (f_H : (ιc → ℝ) → (ιc → ℝ))
    (K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ)
    (u s : ιc → ℝ) :
    extendedRHS Ω f_H K Q u s =
      Sum.elim (f_H u) 0 +
        invMassMatrix₂ Ω *
          ((K u s - (K u s)ᵀ) *ᵥ Sum.elim u s - ((Q u s)ᵀ * Q u s) *ᵥ Sum.elim u s) := by rfl

/-- Matrix-diagonal form of `extendedRHS` matching
`[f_H(u); 0] + Ω₂⁻¹ (K - Kᵀ) a - Ω₂⁻¹ Qᵀ Q a`. -/
theorem extendedRHS_eq_diagonal [Fintype ιc] [DecidableEq ιc] (Ω : ιc → ℝ)
    (f_H : (ιc → ℝ) → (ιc → ℝ))
    (K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ)
    (u s : ιc → ℝ) :
    extendedRHS Ω f_H K Q u s =
      Sum.elim (f_H u) 0 +
        Matrix.diagonal (invMassMatrix₂ Ω) *ᵥ ((K u s - (K u s)ᵀ) *ᵥ Sum.elim u s) -
        Matrix.diagonal (invMassMatrix₂ Ω) *ᵥ (((Q u s)ᵀ * Q u s) *ᵥ Sum.elim u s) := by
  ext x
  simp only [extendedRHS_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Matrix.mulVec_diagonal]
  ring

/-- Expanded closure right-hand side built from diagonal fields `q₁, q₂, k₁, k₂` and linear
operators `B₁, B₂, B₃`:
`[f_H(u); 0] + Ω₂⁻¹ ((B₂ᵀ k B₃ - B₃ᵀ k B₂) a - (B₁ᵀ q² B₁) a)`. -/
noncomputable def extendedRHSFromOps [Fintype ιc] [DecidableEq ιc]
    (Ω : ιc → ℝ) (f_H : (ιc → ℝ) → (ιc → ℝ))
    (q₁ q₂ k₁ k₂ : (ιc → ℝ) → (ιc → ℝ) → ιc → ℝ)
    (B₁ B₂ B₃ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ)
    (u s : ιc → ℝ) : ιc ⊕ ιc → ℝ :=
  Sum.elim (f_H u) 0 +
    invMassMatrix₂ Ω *
      ((B₂ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₃ -
          B₃ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₂) *ᵥ Sum.elim u s -
        (B₁ᵀ * Matrix.diagonal (fun x ↦ Sum.elim (q₁ u s) (q₂ u s) x ^ 2) * B₁) *ᵥ
          Sum.elim u s)

lemma extendedRHSFromOps_def [Fintype ιc] [DecidableEq ιc]
    (Ω : ιc → ℝ) (f_H : (ιc → ℝ) → (ιc → ℝ))
    (q₁ q₂ k₁ k₂ : (ιc → ℝ) → (ιc → ℝ) → ιc → ℝ)
    (B₁ B₂ B₃ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ)
    (u s : ιc → ℝ) :
    extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂ B₁ B₂ B₃ u s =
      Sum.elim (f_H u) 0 +
        invMassMatrix₂ Ω *
          ((B₂ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₃ -
              B₃ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₂) *ᵥ Sum.elim u s -
            (B₁ᵀ * Matrix.diagonal (fun x ↦ Sum.elim (q₁ u s) (q₂ u s) x ^ 2) * B₁) *ᵥ
              Sum.elim u s) := by rfl

/-- `extendedRHSFromOps` coincides with `extendedRHS` evaluated at `advectiveOp` and
`diffusiveOp`. -/
theorem extendedRHSFromOps_eq_extendedRHS [Fintype ιc] [DecidableEq ιc]
    (Ω : ιc → ℝ) (f_H : (ιc → ℝ) → (ιc → ℝ))
    (q₁ q₂ k₁ k₂ : (ιc → ℝ) → (ιc → ℝ) → ιc → ℝ)
    (B₁ B₂ B₃ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ)
    (u s : ιc → ℝ) :
    extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂ B₁ B₂ B₃ u s =
      extendedRHS Ω f_H
        (fun u' s' ↦ advectiveOp (k₁ u' s') (k₂ u' s') B₂ B₃)
        (fun u' s' ↦ diffusiveOp (q₁ u' s') (q₂ u' s') B₁)
        u s := by
  rw [extendedRHSFromOps_def, extendedRHS_def, advectiveOp_sub_transpose,
    diffusiveOp_transpose_mul]

private lemma dotProduct_sub_transpose_mulVec_self {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (a : ι → ℝ) :
    a ⬝ᵥ ((K - Kᵀ) *ᵥ a) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub]
  have htr : a ⬝ᵥ (Kᵀ *ᵥ a) = a ⬝ᵥ (K *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr, sub_self]

private lemma dotProduct_transpose_mul_mulVec_self {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (a : ι → ℝ) :
    a ⬝ᵥ ((Qᵀ * Q) *ᵥ a) = (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma weightedInner_massMatrix₂_invMassMatrix₂ [Fintype ιc] {Ω : ιc → ℝ}
    (hΩ : ∀ i, Ω i ≠ 0) (a b : ιc ⊕ ιc → ℝ) :
    weightedInner (massMatrix₂ Ω) a (invMassMatrix₂ Ω * b) = a ⬝ᵥ b := by
  rw [weightedInner_apply, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : massMatrix₂ Ω x ≠ 0 := by cases x <;> exact hΩ _
  simp only [Pi.mul_apply, invMassMatrix₂_apply]
  field_simp

/-- Algebraic energy-rate identity for the extended closure right-hand side:
`(a, G(u, s))_{Ω₂} = (u, f_H(u))_Ω - ‖Q(u, s) a‖₂²`. -/
theorem weightedInner_extendedRHS [Fintype ιc] {Ω : ιc → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    (f_H : (ιc → ℝ) → (ιc → ℝ))
    (K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ)
    (u s : ιc → ℝ) :
    weightedInner (massMatrix₂ Ω) (Sum.elim u s) (extendedRHS Ω f_H K Q u s) =
      weightedInner Ω u (f_H u) -
        (Q u s *ᵥ Sum.elim u s) ⬝ᵥ (Q u s *ᵥ Sum.elim u s) := by
  rw [extendedRHS_def, weightedInner_add_right, weightedInner_massMatrix₂,
    weightedInner_zero_right, add_zero, weightedInner_massMatrix₂_invMassMatrix₂ hΩ,
    dotProduct_sub, dotProduct_sub_transpose_mulVec_self, dotProduct_transpose_mul_mulVec_self]
  ring

/-- Time derivative of the extended kinetic energy along any solution of the extended ODE:
`dE_s/dt = (u, f_H(u))_Ω - ‖Q(u, s) [u; s]‖₂²`. -/
theorem hasDerivAt_extendedEnergy [Fintype ιc] {Ω : ιc → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    {f_H : (ιc → ℝ) → (ιc → ℝ)}
    {K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ}
    {u s : ℝ → ιc → ℝ} {t : ℝ}
    (hu : HasDerivAt (fun τ ↦ Sum.elim (u τ) (s τ)) (extendedRHS Ω f_H K Q (u t) (s t)) t) :
    HasDerivAt (fun τ ↦ extendedEnergy Ω (u τ) (s τ))
      (weightedInner Ω (u t) (f_H (u t)) -
        (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t)) ⬝ᵥ
          (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t))) t := by
  have hd := hasDerivAt_discreteEnergy (ξ := massMatrix₂ Ω) hu
  simpa only [extendedEnergy_def, weightedInner_extendedRHS hΩ] using hd

/-- Non-positivity of the extended energy time derivative when the coarse discretization is
energy-dissipative (`(u, f_H(u))_Ω ≤ 0`). -/
theorem extendedEnergy_deriv_nonpos [Fintype ιc] {Ω : ιc → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    {f_H : (ιc → ℝ) → (ιc → ℝ)}
    {K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ}
    {u s : ℝ → ιc → ℝ} {t : ℝ}
    (hu : HasDerivAt (fun τ ↦ Sum.elim (u τ) (s τ)) (extendedRHS Ω f_H K Q (u t) (s t)) t)
    (hf : weightedInner Ω (u t) (f_H (u t)) ≤ 0) :
    deriv (fun τ ↦ extendedEnergy Ω (u τ) (s τ)) t ≤ 0 := by
  rw [(hasDerivAt_extendedEnergy hΩ hu).deriv]
  have hsq : 0 ≤ (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t)) ⬝ᵥ
      (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t)) :=
    Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _
  linarith

/-- Monotonicity of extended energy on `[t₀, t₁]` under a dissipative coarse operator:
`E_s(t₁) ≤ E_s(t₀)`. -/
theorem extendedEnergy_antitone_of_dissipative [Fintype ιc] {Ω : ιc → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    {f_H : (ιc → ℝ) → (ιc → ℝ)}
    {K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ}
    {u s : ℝ → ιc → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ Sum.elim (u τ) (s τ)) (extendedRHS Ω f_H K Q (u t) (s t)) t)
    (hf : ∀ t ∈ Set.Icc t₀ t₁, weightedInner Ω (u t) (f_H (u t)) ≤ 0) :
    extendedEnergy Ω (u t₁) (s t₁) ≤ extendedEnergy Ω (u t₀) (s t₀) := by
  let E : ℝ → ℝ := fun τ ↦ extendedEnergy Ω (u τ) (s τ)
  let dE : ℝ → ℝ := fun t ↦ weightedInner Ω (u t) (f_H (u t)) -
    (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t)) ⬝ᵥ (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t))
  have hE_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt E (dE t) t :=
    fun t hmem ↦ hasDerivAt_extendedEnergy hΩ (hu t hmem)
  have hcont : ContinuousOn E (Set.Icc t₀ t₁) := fun t hmem ↦
    (hE_deriv t hmem).continuousAt.continuousWithinAt
  have hle : ∀ t ∈ Set.Ico t₀ t₁, dE t ≤ 0 := fun t hmem ↦ by
    have hsq : 0 ≤ (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t)) ⬝ᵥ
        (Q (u t) (s t) *ᵥ Sum.elim (u t) (s t)) :=
      Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _
    linarith [hf t ⟨hmem.1, hmem.2.le⟩]
  exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ E t₀) hcont
    (fun t hmem ↦ (hE_deriv t ⟨hmem.1, hmem.2.le⟩).hasDerivWithinAt) le_rfl continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) (E t₀)) hle ⟨ht, le_rfl⟩

/-- Lyapunov `L²` stability bound for the resolved state under a dissipative coarse operator:
`‖u(t)‖_Ω² ≤ 2 * E_s(u(t₀), s(t₀))` for all `t ≥ t₀`. -/
theorem weightedNormSq_le_of_dissipative [Fintype ιc] {Ω : ιc → ℝ} (hΩ : ∀ i, 0 < Ω i)
    {f_H : (ιc → ℝ) → (ιc → ℝ)}
    {K Q : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ}
    {u s : ℝ → ιc → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hu : ∀ τ ∈ Set.Icc t₀ t,
      HasDerivAt (fun r ↦ Sum.elim (u r) (s r)) (extendedRHS Ω f_H K Q (u τ) (s τ)) τ)
    (hf : ∀ τ ∈ Set.Icc t₀ t, weightedInner Ω (u τ) (f_H (u τ)) ≤ 0) :
    weightedNormSq Ω (u t) ≤ 2 * extendedEnergy Ω (u t₀) (s t₀) := by
  have hanti := extendedEnergy_antitone_of_dissipative (fun i ↦ (hΩ i).ne') ht hu hf
  have hle := weightedNormSq_le_two_mul_extendedEnergy (fun i ↦ (hΩ i).le) (u t) (s t)
  linarith

/-- Exact conservation of extended energy on `[t₀, t₁]` when the dissipative closure vanishes
(`Q = 0`) and the coarse operator is energy-conserving (`(u, f_H(u))_Ω = 0`). -/
theorem extendedEnergy_const_of_conservative [Fintype ιc] {Ω : ιc → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    {f_H : (ιc → ℝ) → (ιc → ℝ)}
    {K : (ιc → ℝ) → (ιc → ℝ) → Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ}
    {u s : ℝ → ιc → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun τ ↦ Sum.elim (u τ) (s τ))
        (extendedRHS Ω f_H K (fun _ _ ↦ 0) (u t) (s t)) t)
    (hf : ∀ t ∈ Set.Icc t₀ t₁, weightedInner Ω (u t) (f_H (u t)) = 0) :
    extendedEnergy Ω (u t₁) (s t₁) = extendedEnergy Ω (u t₀) (s t₀) := by
  let E : ℝ → ℝ := fun τ ↦ extendedEnergy Ω (u τ) (s τ)
  have hE_zero : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt E 0 t := fun t hmem ↦ by
    have hd := hasDerivAt_extendedEnergy hΩ (hu t hmem)
    simpa only [Matrix.zero_mulVec, dotProduct_zero, sub_zero, hf t hmem] using hd
  have hcont : ContinuousOn E (Set.Icc t₀ t₁) := fun t hmem ↦
    (hE_zero t hmem).continuousAt.continuousWithinAt
  have hle1 : E t₁ ≤ E t₀ :=
    image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ E t₀) hcont
      (fun t hmem ↦ (hE_zero t ⟨hmem.1, hmem.2.le⟩).hasDerivWithinAt) le_rfl continuousOn_const
      (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) (E t₀)) (fun _ _ ↦ le_rfl) ⟨ht, le_rfl⟩
  have hle2 : -E t₁ ≤ -E t₀ :=
    image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ -E t₀) hcont.neg
      (fun t hmem ↦ by simpa using (hE_zero t ⟨hmem.1, hmem.2.le⟩).neg.hasDerivWithinAt)
      le_rfl continuousOn_const (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) (-E t₀))
      (fun _ _ ↦ le_rfl) ⟨ht, le_rfl⟩
  linarith

/-- Explicit finite backscatter witness on `Fin 2` with unit volumes `Ω = 1`, zero coarse operator
`f_H = 0`, zero dissipation `Q = 0`, and a constant skew-symmetric coupling `K - Kᵀ`: the
analytical trajectory `(u(t), s(t)) = (cos t + sin t, cos t - sin t)` solves the extended ODE for
all `t : ℝ`, conserves total extended energy (`dE_s/dt = 0`), and exhibits strict energy transfer
from the SGS state into the resolved scales (`dE_Ω(u)/dt = 2 > 0`) at `t = 0`. -/
theorem backscatter_witness :
    ∃ (K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (u s : ℝ → Fin 2 → ℝ),
      (∀ t : ℝ, HasDerivAt (fun τ ↦ Sum.elim (u τ) (s τ))
        (extendedRHS (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ K) (fun _ _ ↦ 0) (u t) (s t)) t) ∧
      HasDerivAt (fun τ ↦ extendedEnergy (fun _ ↦ 1) (u τ) (s τ)) 0 0 ∧
      0 < deriv (fun τ ↦ discreteEnergy (fun _ ↦ 1) (u τ)) 0 := by
  let K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 0 1 0 0
  let u : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.cos t + Real.sin t
  let s : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.cos t - Real.sin t
  have hKsub : K - Kᵀ = Matrix.fromBlocks 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) 0 := by
    ext x y
    cases x <;> cases y <;> simp [K, Matrix.one_apply, eq_comm]
  have hode : ∀ t : ℝ, HasDerivAt (fun τ ↦ Sum.elim (u τ) (s τ))
      (extendedRHS (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ K) (fun _ _ ↦ 0) (u t) (s t)) t := by
    intro t
    have hrhs : extendedRHS (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ K) (fun _ _ ↦ 0) (u t) (s t) =
        Sum.elim (s t) (-u t) := by
      rw [extendedRHS_def, hKsub, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mulVec,
        sub_zero, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      ext x
      cases x <;> simp [Matrix.neg_mulVec]
    rw [hrhs, hasDerivAt_pi]
    intro x
    cases x with
    | inl i =>
      simp only [Sum.elim_inl]
      convert (Real.hasDerivAt_cos t).fun_add (Real.hasDerivAt_sin t) using 1
      dsimp [s]
      ring
    | inr i =>
      simp only [Sum.elim_inr, Pi.neg_apply]
      convert (Real.hasDerivAt_cos t).fun_sub (Real.hasDerivAt_sin t) using 1
      dsimp [u]
      ring
  refine ⟨K, u, s, hode, ?_, ?_⟩
  · have hd := hasDerivAt_extendedEnergy (Ω := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero) (hode 0)
    simpa only [weightedInner_zero_right, Matrix.zero_mulVec, dotProduct_zero, sub_self] using hd
  · have hu0 : HasDerivAt u (s 0) 0 := by
      rw [hasDerivAt_pi]
      intro i
      convert (Real.hasDerivAt_cos 0).fun_add (Real.hasDerivAt_sin 0) using 1
      simp [s]
    have hE := hasDerivAt_discreteEnergy (ξ := fun _ ↦ (1 : ℝ)) hu0
    rw [hE.deriv, weightedInner_apply]
    simp [u, s]

end ExtendedSystem

/-! ### Centered Periodic Stencil Operators and Exact Momentum Conservation -/

section MomentumConservation

/-- Zero-sum-constrained centered stencil weights
`b̄_j = b_j - (∑_{k = -B}^B b_k) / (2 B + 1)`. -/
noncomputable def zeroSumWeights (B : ℕ) (b : ℤ → ℝ) (j : ℤ) : ℝ :=
  b j - (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), b k) / ((2 * B + 1 : ℕ) : ℝ)

lemma zeroSumWeights_def (B : ℕ) (b : ℤ → ℝ) (j : ℤ) :
    zeroSumWeights B b j =
      b j - (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), b k) / ((2 * B + 1 : ℕ) : ℝ) := by rfl

/-- The constrained stencil weights sum to zero over `[-B, B]` for every half-width `B : ℕ`. -/
theorem sum_zeroSumWeights (B : ℕ) (b : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), zeroSumWeights B b j = 0 := by
  simp_rw [zeroSumWeights_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have hne : ((2 * B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hcard, mul_div_cancel₀ _ hne, sub_self]

/-- Periodic centered convolution matrix on `ZMod I` with stencil half-width `B` and weights `b`:
`(B f)_i = ∑_{j = -B}^B b_j f_{i + j}`. -/
def periodicStencilMatrix (I B : ℕ) (b : ℤ → ℝ) : Matrix (ZMod I) (ZMod I) ℝ :=
  Matrix.of fun i l ↦
    ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), if l = i + (j : ZMod I) then b j else 0

lemma periodicStencilMatrix_def (I B : ℕ) (b : ℤ → ℝ) :
    periodicStencilMatrix I B b = Matrix.of fun i l ↦
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), if l = i + (j : ZMod I) then b j else 0 := by rfl

@[simp, grind =]
theorem periodicStencilMatrix_apply (I B : ℕ) (b : ℤ → ℝ) (i l : ZMod I) :
    periodicStencilMatrix I B b i l =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), if l = i + (j : ZMod I) then b j else 0 := by rfl

/-- Action of a periodic centered stencil matrix on a discrete field `f : ZMod I → ℝ`. -/
@[simp, grind =]
theorem periodicStencilMatrix_mulVec_apply (I : ℕ) [NeZero I] (B : ℕ) (b : ℤ → ℝ)
    (f : ZMod I → ℝ) (i : ZMod I) :
    (periodicStencilMatrix I B b *ᵥ f) i =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), b j * f (i + (j : ZMod I)) := by
  simp only [Matrix.mulVec, dotProduct, periodicStencilMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Action of a periodic centered stencil matrix on a constant field `fun _ ↦ c`. -/
theorem periodicStencilMatrix_mulVec_const (I : ℕ) [NeZero I] (B : ℕ) (b : ℤ → ℝ) (c : ℝ) :
    periodicStencilMatrix I B b *ᵥ (fun _ ↦ c) =
      fun _ ↦ (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), b j) * c := by
  ext i
  rw [periodicStencilMatrix_mulVec_apply, Finset.sum_mul]

/-- Any periodic stencil matrix with zero-sum weights annihilates the constant all-ones vector. -/
theorem periodicStencilMatrix_zeroSumWeights_mulVec_one (I : ℕ) [NeZero I] (B : ℕ) (b : ℤ → ℝ) :
    periodicStencilMatrix I B (zeroSumWeights B b) *ᵥ (1 : ZMod I → ℝ) = 0 := by
  have h := periodicStencilMatrix_mulVec_const I B (zeroSumWeights B b) 1
  rw [sum_zeroSumWeights, zero_mul] at h
  exact h

/-- Momentum-conserving `2 × 2` block stencil operator `B_m` on `ZMod I ⊕ ZMod I`, applying the
zero-sum weight constraint to the first block column (`b11`, `b21`) and leaving the second block
column (`b12`, `b22`) unconstrained. -/
noncomputable def constrainedBlockOp (I B : ℕ) (b11 b12 b21 b22 : ℤ → ℝ) :
    Matrix (ZMod I ⊕ ZMod I) (ZMod I ⊕ ZMod I) ℝ :=
  Matrix.fromBlocks
    (periodicStencilMatrix I B (zeroSumWeights B b11))
    (periodicStencilMatrix I B b12)
    (periodicStencilMatrix I B (zeroSumWeights B b21))
    (periodicStencilMatrix I B b22)

lemma constrainedBlockOp_def (I B : ℕ) (b11 b12 b21 b22 : ℤ → ℝ) :
    constrainedBlockOp I B b11 b12 b21 b22 =
      Matrix.fromBlocks
        (periodicStencilMatrix I B (zeroSumWeights B b11))
        (periodicStencilMatrix I B b12)
        (periodicStencilMatrix I B (zeroSumWeights B b21))
        (periodicStencilMatrix I B b22) := by rfl

/-- Every constrained block stencil operator annihilates the momentum test vector `[1; 0]`:
`B *ᵥ Sum.elim 1 0 = 0`, independent of the stencil weights. -/
theorem constrainedBlockOp_mulVec_one_zero (I : ℕ) [NeZero I] (B : ℕ)
    (b11 b12 b21 b22 : ℤ → ℝ) :
    constrainedBlockOp I B b11 b12 b21 b22 *ᵥ Sum.elim (1 : ZMod I → ℝ) 0 = 0 := by
  rw [constrainedBlockOp_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero,
    periodicStencilMatrix_zeroSumWeights_mulVec_one,
    periodicStencilMatrix_zeroSumWeights_mulVec_one]
  ext x
  cases x <;> rfl

private lemma dotProduct_transpose_mul_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {B M : Matrix ι ι ℝ} {v a : ι → ℝ} (hBv : B *ᵥ v = 0) :
    v ⬝ᵥ ((Bᵀ * M) *ᵥ a) = 0 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBv,
    zero_dotProduct]

/-- General algebraic momentum balance for `extendedRHSFromOps`: whenever `B₁, B₂, B₃` annihilate
`[1; 0]`, the closure contribution to resolved momentum vanishes identically. -/
theorem weightedInner_one_zero_extendedRHSFromOps {ιc : Type*} [Fintype ιc] [DecidableEq ιc]
    {Ω : ιc → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    (f_H : (ιc → ℝ) → (ιc → ℝ))
    (q₁ q₂ k₁ k₂ : (ιc → ℝ) → (ιc → ℝ) → ιc → ℝ)
    {B₁ B₂ B₃ : Matrix (ιc ⊕ ιc) (ιc ⊕ ιc) ℝ}
    (hB₁ : B₁ *ᵥ Sum.elim (1 : ιc → ℝ) 0 = 0)
    (hB₂ : B₂ *ᵥ Sum.elim (1 : ιc → ℝ) 0 = 0)
    (hB₃ : B₃ *ᵥ Sum.elim (1 : ιc → ℝ) 0 = 0)
    (u s : ιc → ℝ) :
    weightedInner (massMatrix₂ Ω) (Sum.elim (1 : ιc → ℝ) 0)
        (extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂ B₁ B₂ B₃ u s) =
      discreteMomentum Ω (f_H u) := by
  rw [extendedRHSFromOps_def, weightedInner_add_right, weightedInner_massMatrix₂,
    weightedInner_zero_right, add_zero, weightedInner_massMatrix₂_invMassMatrix₂ hΩ,
    dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub]
  have h1 : (Sum.elim (1 : ιc → ℝ) 0) ⬝ᵥ
      ((B₂ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₃) *ᵥ Sum.elim u s) = 0 := by
    rw [Matrix.mul_assoc]
    exact dotProduct_transpose_mul_mulVec_eq_zero hB₂
  have h2 : (Sum.elim (1 : ιc → ℝ) 0) ⬝ᵥ
      ((B₃ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₂) *ᵥ Sum.elim u s) = 0 := by
    rw [Matrix.mul_assoc]
    exact dotProduct_transpose_mul_mulVec_eq_zero hB₃
  have h3 : (Sum.elim (1 : ιc → ℝ) 0) ⬝ᵥ
      ((B₁ᵀ * Matrix.diagonal (fun x ↦ Sum.elim (q₁ u s) (q₂ u s) x ^ 2) * B₁) *ᵥ
        Sum.elim u s) = 0 := by
    rw [Matrix.mul_assoc]
    exact dotProduct_transpose_mul_mulVec_eq_zero hB₁
  rw [h1, h2, h3, sub_self, sub_self, add_zero, discreteMomentum_def]
  rfl

/-- Exact algebraic momentum conservation for `extendedRHSFromOps` using three constrained block
stencil operators and arbitrary network outputs `q₁, q₂, k₁, k₂`. -/
theorem momentum_extendedRHSFromOps (I : ℕ) [NeZero I] (B : ℕ)
    {Ω : ZMod I → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    {f_H : (ZMod I → ℝ) → (ZMod I → ℝ)}
    (q₁ q₂ k₁ k₂ : (ZMod I → ℝ) → (ZMod I → ℝ) → ZMod I → ℝ)
    (b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ : ℤ → ℝ)
    {u s : ZMod I → ℝ} (hf : discreteMomentum Ω (f_H u) = 0) :
    weightedInner (massMatrix₂ Ω) (Sum.elim (1 : ZMod I → ℝ) 0)
      (extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂
        (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
        (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
        (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) u s) = 0 := by
  rw [weightedInner_one_zero_extendedRHSFromOps hΩ f_H q₁ q₂ k₁ k₂
    (constrainedBlockOp_mulVec_one_zero I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
    (constrainedBlockOp_mulVec_one_zero I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
    (constrainedBlockOp_mulVec_one_zero I B b3₁₁ b3₁₂ b3₂₁ b3₂₂), hf]

/-- Exact time-derivative momentum conservation `dP_Ω(u)/dt = 0` along any trajectory of the
factored extended closure system with constrained block stencil operators. -/
theorem hasDerivAt_momentum_extended (I : ℕ) [NeZero I] (B : ℕ)
    {Ω : ZMod I → ℝ} (hΩ : ∀ i, Ω i ≠ 0)
    {f_H : (ZMod I → ℝ) → (ZMod I → ℝ)}
    (q₁ q₂ k₁ k₂ : (ZMod I → ℝ) → (ZMod I → ℝ) → ZMod I → ℝ)
    (b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ : ℤ → ℝ)
    {u s : ℝ → ZMod I → ℝ} {t : ℝ}
    (hu : HasDerivAt (fun τ ↦ Sum.elim (u τ) (s τ))
      (extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂
        (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
        (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
        (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) (u t) (s t)) t)
    (hf : discreteMomentum Ω (f_H (u t)) = 0) :
    HasDerivAt (fun τ ↦ discreteMomentum Ω (u τ)) 0 t := by
  have hu_top : HasDerivAt u
      (fun i ↦ extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂
        (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
        (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
        (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) (u t) (s t) (Sum.inl i)) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mp hu (Sum.inl i)
  have hd := hasDerivAt_discreteMomentum (ξ := Ω) hu_top
  have hzero : weightedInner Ω (fun _ ↦ 1)
      (fun i ↦ extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂
        (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
        (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
        (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) (u t) (s t) (Sum.inl i)) = 0 := by
    have hsplit : weightedInner Ω (fun _ ↦ 1)
        (fun i ↦ extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂
          (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
          (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
          (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) (u t) (s t) (Sum.inl i)) =
        weightedInner (massMatrix₂ Ω) (Sum.elim (1 : ZMod I → ℝ) 0)
          (extendedRHSFromOps Ω f_H q₁ q₂ k₁ k₂
            (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
            (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
            (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) (u t) (s t)) := by
      simp only [weightedInner_apply, Fintype.sum_sum_type, massMatrix₂_inl, massMatrix₂_inr,
        Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
    rw [hsplit]
    exact momentum_extendedRHSFromOps I B hΩ q₁ q₂ k₁ k₂
      b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ hf
  simpa only [hzero] using hd

end MomentumConservation

end Papers.arxiv_2301_13770
