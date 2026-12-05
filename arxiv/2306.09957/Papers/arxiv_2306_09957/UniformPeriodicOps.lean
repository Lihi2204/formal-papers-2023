module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Uniform Periodic Discrete Operators and Periodic Poisson Solver

Discrete staggered, interpolation, and nodal finite-difference operators, exact transpose and
factorization identities, interpolation contraction bounds, and the periodic Poisson solver on
`ZMod N × ZMod N` (`[NeZero N]`) with grid spacing `h : ℝ`
(`main.tex`, Section 3.2.1).

## Main declarations

* `staggeredGrad`, `staggeredDiv`, `staggeredLaplacian`, `interpNodeToEdge`,
  `interpEdgeToNode`, `nodalDiv`, `nodalGrad`, `nodalLaplacian`.
* `staggeredDiv_transpose`, `interpEdgeToNode_transpose`,
  `nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge`,
  `nodalGrad_eq_interpEdgeToNode_mul_staggeredGrad`,
  `nodalLaplacian_eq_staggeredLaplacian`, `nodalDiv_transpose`.
* `norm_interpEdgeToNode_mulVec_le`, `dotProduct_interpEdgeToNode_mulVec_le`,
  `l2_opNorm_interpEdgeToNode_le_one`, `l2_opNorm_interpEdgeToNode_lt_sqrt_two`.
* `periodicLaplacianShift`, `posDef_periodicLaplacianShift`, `isUnit_periodicLaplacianShift`,
  `periodicLaplacianSolve`, `isSymm_periodicLaplacianSolve`, `sum_staggeredDiv_mulVec`,
  `sum_nodalDiv_mulVec`, `staggeredLaplacian_mul_solve_mul_staggeredDiv`,
  `staggeredGrad_mul_pinning_eq`, `nodalGrad_mul_pinning_eq`, `staggeredProjResidual_mul_self`,
  `staggeredProjResidual_mulVec_staggeredGrad`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_09957

open Filter Matrix
open scoped BigOperators Topology

/-! ### 1. Discrete Staggered, Interpolation, and Nodal Operators -/

section DiscreteOperators

/-- The staggered discrete gradient matrix `G` from `ZMod N × ZMod N` to
`Fin 2 × (ZMod N × ZMod N)` with grid spacing `h : ℝ`. -/
noncomputable def staggeredGrad (N : ℕ) (h : ℝ) :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (ZMod N × ZMod N) ℝ :=
  Matrix.of fun ⟨c, p⟩ q ↦
    if c = 0 then h⁻¹ * Matrix.periodicDiffX N p q else h⁻¹ * Matrix.periodicDiffY N p q

/-- Definitional expansion of `staggeredGrad`. -/
theorem staggeredGrad_def (N : ℕ) (h : ℝ) :
    staggeredGrad N h = Matrix.of fun ⟨c, p⟩ q ↦
      if c = 0 then h⁻¹ * Matrix.periodicDiffX N p q
      else h⁻¹ * Matrix.periodicDiffY N p q := by rfl

/-- Entrywise formula for `staggeredGrad N h`. -/
@[simp, grind =]
theorem staggeredGrad_apply (N : ℕ) (h : ℝ) (c : Fin 2) (p q : ZMod N × ZMod N) :
    staggeredGrad N h (c, p) q =
      if c = 0 then h⁻¹ * Matrix.periodicDiffX N p q
      else h⁻¹ * Matrix.periodicDiffY N p q := by rfl

/-- Matrix-vector action of `staggeredGrad N h` on the `0` (horizontal) edge block. -/
theorem staggeredGrad_mulVec_zero (N : ℕ) [NeZero N] (h : ℝ) (φ : ZMod N × ZMod N → ℝ)
    (i j : ZMod N) :
    (staggeredGrad N h *ᵥ φ) (0, (i, j)) = h⁻¹ * (φ (i, j + 1) - φ (i, j)) := by
  simp only [mulVec, dotProduct, staggeredGrad_apply, ite_true, mul_assoc, ← Finset.mul_sum]
  exact congrArg (h⁻¹ * ·) (Matrix.periodicDiffX_mulVec N φ i j)

/-- Matrix-vector action of `staggeredGrad N h` on the `1` (vertical) edge block. -/
theorem staggeredGrad_mulVec_one (N : ℕ) [NeZero N] (h : ℝ) (φ : ZMod N × ZMod N → ℝ)
    (i j : ZMod N) :
    (staggeredGrad N h *ᵥ φ) (1, (i, j)) = h⁻¹ * (φ (i + 1, j) - φ (i, j)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [mulVec, dotProduct, staggeredGrad_apply, h10, ite_false, mul_assoc, ← Finset.mul_sum]
  exact congrArg (h⁻¹ * ·) (Matrix.periodicDiffY_mulVec N φ i j)

/-- The staggered discrete divergence matrix `D` from `Fin 2 × (ZMod N × ZMod N)` to
`ZMod N × ZMod N` with grid spacing `h : ℝ`. -/
noncomputable def staggeredDiv (N : ℕ) (h : ℝ) :
    Matrix (ZMod N × ZMod N) (Fin 2 × (ZMod N × ZMod N)) ℝ :=
  Matrix.of fun p ⟨c, q⟩ ↦ if c = 0 then h⁻¹ * Matrix.periodicBackwardDiffX N p q
    else h⁻¹ * Matrix.periodicBackwardDiffY N p q

/-- Definitional expansion of `staggeredDiv`. -/
theorem staggeredDiv_def (N : ℕ) (h : ℝ) :
    staggeredDiv N h = Matrix.of fun p ⟨c, q⟩ ↦ if c = 0 then
      h⁻¹ * Matrix.periodicBackwardDiffX N p q
      else h⁻¹ * Matrix.periodicBackwardDiffY N p q := by rfl

/-- Entrywise formula for `staggeredDiv N h`. -/
@[simp, grind =]
theorem staggeredDiv_apply (N : ℕ) (h : ℝ) (p : ZMod N × ZMod N) (c : Fin 2)
    (q : ZMod N × ZMod N) :
    staggeredDiv N h p (c, q) = if c = 0 then h⁻¹ * Matrix.periodicBackwardDiffX N p q
      else h⁻¹ * Matrix.periodicBackwardDiffY N p q := by rfl

/-- Matrix-vector action of `staggeredDiv N h`. -/
theorem staggeredDiv_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : Fin 2 × (ZMod N × ZMod N) → ℝ)
    (i j : ZMod N) :
    (staggeredDiv N h *ᵥ u) (i, j) =
      h⁻¹ * (u (0, (i, j)) - u (0, (i, j - 1))) +
        h⁻¹ * (u (1, (i, j)) - u (1, (i - 1, j))) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [staggeredDiv_apply, ite_true, h10, ite_false, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ q : ZMod N × ZMod N, Matrix.periodicBackwardDiffX N (i, j) q * u (0, q)) =
      u (0, (i, j)) - u (0, (i, j - 1)) from
      Matrix.periodicBackwardDiffX_mulVec N (fun q ↦ u (0, q)) i j,
    show (∑ q : ZMod N × ZMod N, Matrix.periodicBackwardDiffY N (i, j) q * u (1, q)) =
      u (1, (i, j)) - u (1, (i - 1, j)) from
      Matrix.periodicBackwardDiffY_mulVec N (fun q ↦ u (1, q)) i j]

/-- The staggered discrete Laplacian `L = D * G` on `ZMod N × ZMod N` with spacing `h : ℝ`. -/
noncomputable def staggeredLaplacian (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  staggeredDiv N h * staggeredGrad N h

/-- Definitional expansion of `staggeredLaplacian`. -/
theorem staggeredLaplacian_def (N : ℕ) [NeZero N] (h : ℝ) :
    staggeredLaplacian N h = staggeredDiv N h * staggeredGrad N h := by rfl

/-- The linear interpolation matrix from nodal values to staggered edge values on
`Fin 2 × (ZMod N × ZMod N)`. -/
noncomputable def interpNodeToEdge (N : ℕ) :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ :=
  Matrix.of fun ⟨c₁, p⟩ ⟨c₂, q⟩ ↦ if c₁ = c₂ then
    if c₁ = 0 then if p.1 = q.1 then
      ((if q.2 = p.2 then (1 : ℝ) else 0) + (if q.2 = p.2 + 1 then 1 else 0)) / 2 else 0
    else if p.2 = q.2 then
      ((if q.1 = p.1 then (1 : ℝ) else 0) + (if q.1 = p.1 + 1 then 1 else 0)) / 2 else 0
  else 0

/-- Definitional expansion of `interpNodeToEdge`. -/
theorem interpNodeToEdge_def (N : ℕ) :
    interpNodeToEdge N = Matrix.of fun ⟨c₁, p⟩ ⟨c₂, q⟩ ↦ if c₁ = c₂ then
      if c₁ = 0 then if p.1 = q.1 then
        ((if q.2 = p.2 then (1 : ℝ) else 0) + (if q.2 = p.2 + 1 then 1 else 0)) / 2 else 0
      else if p.2 = q.2 then
        ((if q.1 = p.1 then (1 : ℝ) else 0) + (if q.1 = p.1 + 1 then 1 else 0)) / 2 else 0
    else 0 := by rfl

/-- Entrywise formula for `interpNodeToEdge N`. -/
@[simp, grind =]
theorem interpNodeToEdge_apply (N : ℕ) (c₁ c₂ : Fin 2) (p q : ZMod N × ZMod N) :
    interpNodeToEdge N (c₁, p) (c₂, q) = if c₁ = c₂ then
      if c₁ = 0 then if p.1 = q.1 then
        ((if q.2 = p.2 then (1 : ℝ) else 0) + (if q.2 = p.2 + 1 then 1 else 0)) / 2 else 0
      else if p.2 = q.2 then
        ((if q.1 = p.1 then (1 : ℝ) else 0) + (if q.1 = p.1 + 1 then 1 else 0)) / 2 else 0
    else 0 := by rfl

private lemma sum_prod_eq_fst {N : ℕ} [NeZero N] (f : ZMod N × ZMod N → ℝ)
    (i j₁ j₂ : ZMod N) (c s : ℝ) :
    (∑ q : ZMod N × ZMod N, (if i = q.1 then c * ((if q.2 = j₁ then (1 : ℝ) else 0) +
        s * (if q.2 = j₂ then 1 else 0)) else 0) * f q) =
      c * (f (i, j₁) + s * f (i, j₂)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [ite_mul, zero_mul, Finset.sum_ite_eq, mul_add, add_mul, Finset.sum_add_distrib, mul_ite,
    Finset.sum_ite_eq', mul_assoc]

private lemma sum_prod_eq_snd {N : ℕ} [NeZero N] (f : ZMod N × ZMod N → ℝ)
    (j i₁ i₂ : ZMod N) (c s : ℝ) :
    (∑ q : ZMod N × ZMod N, (if j = q.2 then c * ((if q.1 = i₁ then (1 : ℝ) else 0) +
        s * (if q.1 = i₂ then 1 else 0)) else 0) * f q) =
      c * (f (i₁, j) + s * f (i₂, j)) := by
  rw [Fintype.sum_prod_type]
  simp [ite_mul, zero_mul, Finset.sum_ite_eq, mul_add, add_mul, Finset.sum_add_distrib, mul_ite,
    Finset.sum_ite_eq', mul_assoc]

private lemma ite_half_add (P : Prop) [Decidable P] (a b : ℝ) :
    (if P then (a + b) / 2 else 0) = if P then (1 / 2 : ℝ) * (a + 1 * b) else 0 := by
  split_ifs <;> ring

private lemma ite_half_sub (P : Prop) [Decidable P] (k a b : ℝ) :
    (if P then (k / 2) * (a - b) else 0) = if P then (k / 2) * (a + (-1) * b) else 0 := by
  split_ifs <;> ring

/-- Matrix-vector action of `interpNodeToEdge N` on the `0` block. -/
theorem interpNodeToEdge_mulVec_zero (N : ℕ) [NeZero N] (u : Fin 2 × (ZMod N × ZMod N) → ℝ)
    (i j : ZMod N) :
    (interpNodeToEdge N *ᵥ u) (0, (i, j)) = (u (0, (i, j)) + u (0, (i, j + 1))) / 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [interpNodeToEdge_apply, ite_true, h01, ite_false, zero_mul, Finset.sum_const_zero,
    add_zero, ite_half_add]
  rw [sum_prod_eq_fst (fun q ↦ u (0, q)) i j (j + 1) (1 / 2) 1]; ring

/-- Matrix-vector action of `interpNodeToEdge N` on the `1` block. -/
theorem interpNodeToEdge_mulVec_one (N : ℕ) [NeZero N] (u : Fin 2 × (ZMod N × ZMod N) → ℝ)
    (i j : ZMod N) :
    (interpNodeToEdge N *ᵥ u) (1, (i, j)) = (u (1, (i, j)) + u (1, (i + 1, j))) / 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [interpNodeToEdge_apply, ite_true, h10, ite_false, zero_mul, Finset.sum_const_zero,
    zero_add, ite_half_add]
  rw [sum_prod_eq_snd (fun q ↦ u (1, q)) j i (i + 1) (1 / 2) 1]; ring

/-- The linear interpolation matrix from staggered edge values back to nodal values on
`Fin 2 × (ZMod N × ZMod N)`. -/
noncomputable def interpEdgeToNode (N : ℕ) :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ :=
  Matrix.of fun ⟨c₁, p⟩ ⟨c₂, q⟩ ↦ if c₁ = c₂ then
    if c₁ = 0 then if p.1 = q.1 then
      ((if q.2 = p.2 - 1 then (1 : ℝ) else 0) + (if q.2 = p.2 then 1 else 0)) / 2 else 0
    else if p.2 = q.2 then
      ((if q.1 = p.1 - 1 then (1 : ℝ) else 0) + (if q.1 = p.1 then 1 else 0)) / 2 else 0
  else 0

/-- Definitional expansion of `interpEdgeToNode`. -/
theorem interpEdgeToNode_def (N : ℕ) :
    interpEdgeToNode N = Matrix.of fun ⟨c₁, p⟩ ⟨c₂, q⟩ ↦ if c₁ = c₂ then
      if c₁ = 0 then if p.1 = q.1 then
        ((if q.2 = p.2 - 1 then (1 : ℝ) else 0) + (if q.2 = p.2 then 1 else 0)) / 2 else 0
      else if p.2 = q.2 then
        ((if q.1 = p.1 - 1 then (1 : ℝ) else 0) + (if q.1 = p.1 then 1 else 0)) / 2 else 0
    else 0 := by rfl

/-- Entrywise formula for `interpEdgeToNode N`. -/
@[simp, grind =]
theorem interpEdgeToNode_apply (N : ℕ) (c₁ c₂ : Fin 2) (p q : ZMod N × ZMod N) :
    interpEdgeToNode N (c₁, p) (c₂, q) = if c₁ = c₂ then
      if c₁ = 0 then if p.1 = q.1 then
        ((if q.2 = p.2 - 1 then (1 : ℝ) else 0) + (if q.2 = p.2 then 1 else 0)) / 2 else 0
      else if p.2 = q.2 then
        ((if q.1 = p.1 - 1 then (1 : ℝ) else 0) + (if q.1 = p.1 then 1 else 0)) / 2 else 0
    else 0 := by rfl

/-- Matrix-vector action of `interpEdgeToNode N` on the `0` block. -/
theorem interpEdgeToNode_mulVec_zero (N : ℕ) [NeZero N] (u : Fin 2 × (ZMod N × ZMod N) → ℝ)
    (i j : ZMod N) :
    (interpEdgeToNode N *ᵥ u) (0, (i, j)) = (u (0, (i, j - 1)) + u (0, (i, j))) / 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [interpEdgeToNode_apply, ite_true, h01, ite_false, zero_mul, Finset.sum_const_zero,
    add_zero, ite_half_add]
  rw [sum_prod_eq_fst (fun q ↦ u (0, q)) i (j - 1) j (1 / 2) 1]; ring

/-- Matrix-vector action of `interpEdgeToNode N` on the `1` block. -/
theorem interpEdgeToNode_mulVec_one (N : ℕ) [NeZero N] (u : Fin 2 × (ZMod N × ZMod N) → ℝ)
    (i j : ZMod N) :
    (interpEdgeToNode N *ᵥ u) (1, (i, j)) = (u (1, (i - 1, j)) + u (1, (i, j))) / 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [interpEdgeToNode_apply, ite_true, h10, ite_false, zero_mul, Finset.sum_const_zero,
    zero_add, ite_half_add]
  rw [sum_prod_eq_snd (fun q ↦ u (1, q)) j (i - 1) i (1 / 2) 1]; ring

/-- The standard periodic second-order central-difference nodal divergence matrix `D_N` on
`ZMod N × ZMod N` with grid spacing `h : ℝ`. -/
noncomputable def nodalDiv (N : ℕ) (h : ℝ) :
    Matrix (ZMod N × ZMod N) (Fin 2 × (ZMod N × ZMod N)) ℝ :=
  Matrix.of fun p ⟨c, q⟩ ↦ if c = 0 then
    if p.1 = q.1 then
      (h⁻¹ / 2) * ((if q.2 = p.2 + 1 then (1 : ℝ) else 0) - (if q.2 = p.2 - 1 then 1 else 0))
    else 0
  else if p.2 = q.2 then
    (h⁻¹ / 2) * ((if q.1 = p.1 + 1 then (1 : ℝ) else 0) - (if q.1 = p.1 - 1 then 1 else 0))
  else 0

/-- Definitional expansion of `nodalDiv`. -/
theorem nodalDiv_def (N : ℕ) (h : ℝ) :
    nodalDiv N h = Matrix.of fun p ⟨c, q⟩ ↦ if c = 0 then
      if p.1 = q.1 then
        (h⁻¹ / 2) * ((if q.2 = p.2 + 1 then (1 : ℝ) else 0) - (if q.2 = p.2 - 1 then 1 else 0))
      else 0
    else if p.2 = q.2 then
      (h⁻¹ / 2) * ((if q.1 = p.1 + 1 then (1 : ℝ) else 0) - (if q.1 = p.1 - 1 then 1 else 0))
    else 0 := by rfl

/-- Entrywise formula for `nodalDiv N h`. -/
@[simp, grind =]
theorem nodalDiv_apply (N : ℕ) (h : ℝ) (p : ZMod N × ZMod N) (c : Fin 2)
    (q : ZMod N × ZMod N) :
    nodalDiv N h p (c, q) = if c = 0 then
      if p.1 = q.1 then
        (h⁻¹ / 2) * ((if q.2 = p.2 + 1 then (1 : ℝ) else 0) - (if q.2 = p.2 - 1 then 1 else 0))
      else 0
    else if p.2 = q.2 then
      (h⁻¹ / 2) * ((if q.1 = p.1 + 1 then (1 : ℝ) else 0) - (if q.1 = p.1 - 1 then 1 else 0))
    else 0 := by rfl

/-- Matrix-vector action of `nodalDiv N h`. -/
theorem nodalDiv_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : Fin 2 × (ZMod N × ZMod N) → ℝ)
    (i j : ZMod N) :
    (nodalDiv N h *ᵥ u) (i, j) =
      h⁻¹ * ((u (0, (i, j + 1)) - u (0, (i, j - 1))) / 2) +
        h⁻¹ * ((u (1, (i + 1, j)) - u (1, (i - 1, j))) / 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [nodalDiv_apply, ite_true, h10, ite_false, ite_half_sub]
  rw [sum_prod_eq_fst (fun q ↦ u (0, q)) i (j + 1) (j - 1) (h⁻¹ / 2) (-1),
    sum_prod_eq_snd (fun q ↦ u (1, q)) j (i + 1) (i - 1) (h⁻¹ / 2) (-1)]; ring

/-- The standard periodic second-order central-difference nodal gradient matrix `G_N` on
`ZMod N × ZMod N` with grid spacing `h : ℝ`. -/
noncomputable def nodalGrad (N : ℕ) (h : ℝ) :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (ZMod N × ZMod N) ℝ :=
  Matrix.of fun ⟨c, p⟩ q ↦ if c = 0 then
    if p.1 = q.1 then
      (h⁻¹ / 2) * ((if q.2 = p.2 + 1 then (1 : ℝ) else 0) - (if q.2 = p.2 - 1 then 1 else 0))
    else 0
  else if p.2 = q.2 then
    (h⁻¹ / 2) * ((if q.1 = p.1 + 1 then (1 : ℝ) else 0) - (if q.1 = p.1 - 1 then 1 else 0))
  else 0

/-- Definitional expansion of `nodalGrad`. -/
theorem nodalGrad_def (N : ℕ) (h : ℝ) :
    nodalGrad N h = Matrix.of fun ⟨c, p⟩ q ↦ if c = 0 then
      if p.1 = q.1 then
        (h⁻¹ / 2) * ((if q.2 = p.2 + 1 then (1 : ℝ) else 0) - (if q.2 = p.2 - 1 then 1 else 0))
      else 0
    else if p.2 = q.2 then
      (h⁻¹ / 2) * ((if q.1 = p.1 + 1 then (1 : ℝ) else 0) - (if q.1 = p.1 - 1 then 1 else 0))
    else 0 := by rfl

/-- Entrywise formula for `nodalGrad N h`. -/
@[simp, grind =]
theorem nodalGrad_apply (N : ℕ) (h : ℝ) (c : Fin 2) (p q : ZMod N × ZMod N) :
    nodalGrad N h (c, p) q = if c = 0 then
      if p.1 = q.1 then
        (h⁻¹ / 2) * ((if q.2 = p.2 + 1 then (1 : ℝ) else 0) - (if q.2 = p.2 - 1 then 1 else 0))
      else 0
    else if p.2 = q.2 then
      (h⁻¹ / 2) * ((if q.1 = p.1 + 1 then (1 : ℝ) else 0) - (if q.1 = p.1 - 1 then 1 else 0))
    else 0 := by rfl

/-- Matrix-vector action of `nodalGrad N h` on the `0` block. -/
theorem nodalGrad_mulVec_zero (N : ℕ) [NeZero N] (h : ℝ) (φ : ZMod N × ZMod N → ℝ)
    (i j : ZMod N) :
    (nodalGrad N h *ᵥ φ) (0, (i, j)) = h⁻¹ * ((φ (i, j + 1) - φ (i, j - 1)) / 2) := by
  simp only [mulVec, dotProduct, nodalGrad_apply, ite_true, ite_half_sub]
  rw [sum_prod_eq_fst φ i (j + 1) (j - 1) (h⁻¹ / 2) (-1)]; ring

/-- Matrix-vector action of `nodalGrad N h` on the `1` block. -/
theorem nodalGrad_mulVec_one (N : ℕ) [NeZero N] (h : ℝ) (φ : ZMod N × ZMod N → ℝ)
    (i j : ZMod N) :
    (nodalGrad N h *ᵥ φ) (1, (i, j)) = h⁻¹ * ((φ (i + 1, j) - φ (i - 1, j)) / 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [mulVec, dotProduct, nodalGrad_apply, h10, ite_false, ite_half_sub]
  rw [sum_prod_eq_snd φ j (i + 1) (i - 1) (h⁻¹ / 2) (-1)]; ring

/-- The standard periodic second-order five-point nodal Laplacian matrix `L_N` on
`ZMod N × ZMod N` with grid spacing `h : ℝ`. -/
noncomputable def nodalLaplacian (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  -(h⁻¹ ^ 2) • Matrix.periodicLaplacian2D N

/-- Definitional expansion of `nodalLaplacian`. -/
theorem nodalLaplacian_def (N : ℕ) [NeZero N] (h : ℝ) :
    nodalLaplacian N h = -(h⁻¹ ^ 2) • Matrix.periodicLaplacian2D N := by rfl

/-- Entrywise formula for `nodalLaplacian N h`. -/
@[simp, grind =]
theorem nodalLaplacian_apply (N : ℕ) [NeZero N] (h : ℝ) (p q : ZMod N × ZMod N) :
    nodalLaplacian N h p q = -(h⁻¹ ^ 2) * Matrix.periodicLaplacian2D N p q := by rfl

end DiscreteOperators

/-! ### 2. Exact Operator Identities -/

section OperatorIdentities

private lemma eq_of_mulVec_eq {α β : Type*} [Fintype β]
    {A B : Matrix α β ℝ} (h : ∀ x : β → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext i j
  simpa only [mulVec_single_one, col_apply] using congrFun (h (Pi.single j 1)) i

/-- Negative-transpose identity for the staggered divergence and gradient: `Dᵀ = -G`. -/
theorem staggeredDiv_transpose (N : ℕ) (h : ℝ) : (staggeredDiv N h)ᵀ = -staggeredGrad N h := by
  ext ⟨c, p⟩ q
  rw [transpose_apply, staggeredDiv_apply, Matrix.neg_apply, staggeredGrad_apply]
  split_ifs
  · rw [Matrix.periodicBackwardDiffX_eq_neg_transpose, Matrix.neg_apply, transpose_apply]; ring
  · rw [Matrix.periodicBackwardDiffY_eq_neg_transpose, Matrix.neg_apply, transpose_apply]; ring

/-- Transpose identity for the staggered gradient: `Gᵀ = -D`. -/
theorem staggeredGrad_transpose (N : ℕ) (h : ℝ) : (staggeredGrad N h)ᵀ = -staggeredDiv N h := by
  have ht := congrArg Matrix.transpose (staggeredDiv_transpose N h)
  rw [transpose_transpose, transpose_neg] at ht; rw [ht, neg_neg]

private lemma eq_sub_one_iff_add_one_eq {N : ℕ} (a b : ZMod N) : a = b - 1 ↔ b = a + 1 :=
  ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩

/-- Transpose identity for the edge-to-node and node-to-edge linear interpolations:
`(I_E^N)ᵀ = I_N^E`. -/
theorem interpEdgeToNode_transpose (N : ℕ) : (interpEdgeToNode N)ᵀ = interpNodeToEdge N := by
  ext ⟨c₁, p⟩ ⟨c₂, q⟩
  rw [transpose_apply, interpEdgeToNode_apply, interpNodeToEdge_apply]
  by_cases hc : c₁ = c₂
  · subst hc; fin_cases c₁
    · by_cases hp : p.1 = q.1 <;> simp [hp, eq_comm, eq_sub_one_iff_add_one_eq, add_comm]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      by_cases hp : p.2 = q.2 <;> simp [h10, hp, eq_comm, eq_sub_one_iff_add_one_eq, add_comm]
  · simp [hc, Ne.symm hc]

/-- Transpose identity for the node-to-edge interpolation: `(I_N^E)ᵀ = I_E^N`. -/
theorem interpNodeToEdge_transpose (N : ℕ) : (interpNodeToEdge N)ᵀ = interpEdgeToNode N := by
  rw [← interpEdgeToNode_transpose N, transpose_transpose]

/-- Factorization of the nodal divergence through staggered divergence and node-to-edge
interpolation: `D_N = D * I_N^E`. -/
theorem nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge (N : ℕ) [NeZero N] (h : ℝ) :
    nodalDiv N h = staggeredDiv N h * interpNodeToEdge N := by
  refine eq_of_mulVec_eq fun u ↦ ?_; ext ⟨i, j⟩
  rw [← mulVec_mulVec, nodalDiv_mulVec, staggeredDiv_mulVec,
    interpNodeToEdge_mulVec_zero, interpNodeToEdge_mulVec_zero,
    interpNodeToEdge_mulVec_one, interpNodeToEdge_mulVec_one, sub_add_cancel, sub_add_cancel]; ring

/-- Factorization of the nodal gradient through edge-to-node interpolation and staggered
gradient: `G_N = I_E^N * G`. -/
theorem nodalGrad_eq_interpEdgeToNode_mul_staggeredGrad (N : ℕ) [NeZero N] (h : ℝ) :
    nodalGrad N h = interpEdgeToNode N * staggeredGrad N h := by
  refine eq_of_mulVec_eq fun φ ↦ ?_; ext ⟨c, ⟨i, j⟩⟩; rw [← mulVec_mulVec]
  fin_cases c
  · change (nodalGrad N h *ᵥ φ) (0, (i, j)) =
        (interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ φ)) (0, (i, j))
    rw [nodalGrad_mulVec_zero, interpEdgeToNode_mulVec_zero,
      staggeredGrad_mulVec_zero, staggeredGrad_mulVec_zero, sub_add_cancel]; ring
  · change (nodalGrad N h *ᵥ φ) (1, (i, j)) =
        (interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ φ)) (1, (i, j))
    rw [nodalGrad_mulVec_one, interpEdgeToNode_mulVec_one,
      staggeredGrad_mulVec_one, staggeredGrad_mulVec_one, sub_add_cancel]; ring

/-- Identity of the nodal and staggered discrete Laplacians: `L_N = L = D * G`. -/
theorem nodalLaplacian_eq_staggeredLaplacian (N : ℕ) [NeZero N] (h : ℝ) :
    nodalLaplacian N h = staggeredLaplacian N h := by
  refine eq_of_mulVec_eq fun φ ↦ ?_; ext ⟨i, j⟩
  rw [staggeredLaplacian_def, ← mulVec_mulVec, staggeredDiv_mulVec,
    staggeredGrad_mulVec_zero, staggeredGrad_mulVec_zero, staggeredGrad_mulVec_one,
    staggeredGrad_mulVec_one, sub_add_cancel, sub_add_cancel, nodalLaplacian_def, smul_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.periodicLaplacian2D_mulVec]; ring

/-- Symmetry of the staggered discrete Laplacian `staggeredLaplacian N h`. -/
theorem isSymm_staggeredLaplacian (N : ℕ) [NeZero N] (h : ℝ) :
    (staggeredLaplacian N h).IsSymm := by
  rw [← nodalLaplacian_eq_staggeredLaplacian N h, nodalLaplacian_def, IsSymm, transpose_smul,
    (Matrix.isSymm_periodicLaplacian2D N).eq]

/-- Negative-transpose identity for the nodal divergence and gradient: `D_Nᵀ = -G_N`. -/
theorem nodalDiv_transpose (N : ℕ) (h : ℝ) : (nodalDiv N h)ᵀ = -nodalGrad N h := by
  ext ⟨c, p⟩ q; rw [transpose_apply, nodalDiv_apply, Matrix.neg_apply, nodalGrad_apply]
  fin_cases c
  · by_cases hp : p.1 = q.1
    · simp [hp, eq_sub_one_iff_add_one_eq]; ring
    · simp [hp, Ne.symm hp]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases hp : p.2 = q.2
    · simp [h10, hp, eq_sub_one_iff_add_one_eq]; ring
    · simp [h10, hp, Ne.symm hp]

/-- Transpose identity for the nodal gradient: `G_Nᵀ = -D_N`. -/
theorem nodalGrad_transpose (N : ℕ) (h : ℝ) : (nodalGrad N h)ᵀ = -nodalDiv N h := by
  have ht := congrArg Matrix.transpose (nodalDiv_transpose N h)
  rw [transpose_transpose, transpose_neg] at ht; rw [ht, neg_neg]

end OperatorIdentities

/-! ### 3. Contraction Bounds for Edge-to-Node Interpolation -/

section InterpBounds

/-- Uniform `L^∞` contraction bound for `interpEdgeToNode N`: `‖I_E^N *ᵥ v‖ ≤ ‖v‖` in the `Pi`
supremum norm. -/
theorem norm_interpEdgeToNode_mulVec_le (N : ℕ) [NeZero N]
    (v : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    ‖interpEdgeToNode N *ᵥ v‖ ≤ ‖v‖ := by
  have havg : ∀ a b : ℝ, |a| ≤ ‖v‖ → |b| ≤ ‖v‖ → |(a + b) / 2| ≤ ‖v‖ := fun a b ha hb ↦ by
    rw [abs_div, abs_two]; linarith [abs_add_le a b]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun ⟨c, ⟨i, j⟩⟩ ↦ ?_
  fin_cases c
  · change |(interpEdgeToNode N *ᵥ v) (0, (i, j))| ≤ ‖v‖
    rw [interpEdgeToNode_mulVec_zero]
    exact havg _ _ (norm_le_pi_norm v (0, (i, j - 1))) (norm_le_pi_norm v (0, (i, j)))
  · change |(interpEdgeToNode N *ᵥ v) (1, (i, j))| ≤ ‖v‖
    rw [interpEdgeToNode_mulVec_one]
    exact havg _ _ (norm_le_pi_norm v (1, (i - 1, j))) (norm_le_pi_norm v (1, (i, j)))

/-- Euclidean `L²` contraction bound for `interpEdgeToNode N`:
`(I_E^N *ᵥ v) ⬝ᵥ (I_E^N *ᵥ v) ≤ v ⬝ᵥ v`. -/
theorem dotProduct_interpEdgeToNode_mulVec_le (N : ℕ) [NeZero N]
    (v : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    (interpEdgeToNode N *ᵥ v) ⬝ᵥ (interpEdgeToNode N *ᵥ v) ≤ v ⬝ᵥ v := by
  have havg : ∀ a b : ℝ, ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a - b)]
  simp only [dotProduct, ← sq, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hx : ∑ i : ZMod N, ∑ j : ZMod N, ((interpEdgeToNode N *ᵥ v) (0, (i, j))) ^ 2 ≤
      ∑ i : ZMod N, ∑ j : ZMod N, (v (0, (i, j))) ^ 2 := by
    simp_rw [interpEdgeToNode_mulVec_zero]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : ∑ j : ZMod N, ((v (0, (i, j - 1)) + v (0, (i, j))) / 2) ^ 2 ≤
        ∑ j : ZMod N, ((v (0, (i, j - 1))) ^ 2 + (v (0, (i, j))) ^ 2) / 2 :=
      Finset.sum_le_sum fun j _ ↦ havg _ _
    have hs : ∑ j : ZMod N, (v (0, (i, j - 1))) ^ 2 = ∑ j : ZMod N, (v (0, (i, j))) ^ 2 :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun j ↦ (v (0, (i, j))) ^ 2)
    simpa only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hs, add_halves] using hle
  have hy : ∑ i : ZMod N, ∑ j : ZMod N, ((interpEdgeToNode N *ᵥ v) (1, (i, j))) ^ 2 ≤
      ∑ i : ZMod N, ∑ j : ZMod N, (v (1, (i, j))) ^ 2 := by
    simp_rw [interpEdgeToNode_mulVec_one]
    have hle : ∑ i : ZMod N, ∑ j : ZMod N, ((v (1, (i - 1, j)) + v (1, (i, j))) / 2) ^ 2 ≤
        ∑ i : ZMod N, ∑ j : ZMod N, ((v (1, (i - 1, j))) ^ 2 + (v (1, (i, j))) ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ havg _ _
    have hs : ∑ i : ZMod N, ∑ j : ZMod N, (v (1, (i - 1, j))) ^ 2 =
        ∑ i : ZMod N, ∑ j : ZMod N, (v (1, (i, j))) ^ 2 :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ ∑ j : ZMod N, (v (1, (i, j))) ^ 2)
    simpa only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hs, add_halves] using hle
  exact add_le_add hx hy

private lemma norm_sq_euclideanEquiv_symm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(EuclideanSpace.equiv ι ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- Spectral (`L²`) operator norm contraction bound for `interpEdgeToNode N`:
`‖interpEdgeToNode N‖ ≤ 1`. -/
theorem l2_opNorm_interpEdgeToNode_le_one (N : ℕ) [NeZero N] :
    open scoped Matrix.Norms.L2Operator in ‖interpEdgeToNode N‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖toEuclideanLin (interpEdgeToNode N) x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
    have hlhs : ‖toEuclideanLin (interpEdgeToNode N) x‖ ^ 2 =
        (interpEdgeToNode N *ᵥ x.ofLp) ⬝ᵥ (interpEdgeToNode N *ᵥ x.ofLp) := by
      simpa [Matrix.toLpLin_apply] using norm_sq_euclideanEquiv_symm (interpEdgeToNode N *ᵥ x.ofLp)
    have hrhs : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simpa using norm_sq_euclideanEquiv_symm x.ofLp
    rw [hlhs, one_mul, hrhs]; exact dotProduct_interpEdgeToNode_mulVec_le N x.ofLp
  exact le_of_sq_le_sq hsq (mul_nonneg zero_le_one (norm_nonneg x))

/-- Strict stability bound for `interpEdgeToNode N`: `‖interpEdgeToNode N‖ < √2`. -/
theorem l2_opNorm_interpEdgeToNode_lt_sqrt_two (N : ℕ) [NeZero N] :
    open scoped Matrix.Norms.L2Operator in ‖interpEdgeToNode N‖ < Real.sqrt 2 := by
  open scoped Matrix.Norms.L2Operator in
  exact (l2_opNorm_interpEdgeToNode_le_one N).trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))

end InterpBounds

/-! ### 4. Periodic Poisson Solver and Pinning Equivalence -/

section PoissonSolver

/-- The rank-one shifted periodic 2D discrete Laplacian `L_{2D} + J` on `ZMod N × ZMod N`,
eliminating the constant-mode nullspace while preserving the action on zero-mean fields. -/
def periodicLaplacianShift (N : ℕ) [NeZero N] :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  Matrix.periodicLaplacian2D N + Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional expansion of `periodicLaplacianShift`. -/
theorem periodicLaplacianShift_def (N : ℕ) [NeZero N] :
    periodicLaplacianShift N =
      Matrix.periodicLaplacian2D N + Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

/-- Entrywise formula for `periodicLaplacianShift N`. -/
@[simp, grind =]
theorem periodicLaplacianShift_apply (N : ℕ) [NeZero N] (p q : ZMod N × ZMod N) :
    periodicLaplacianShift N p q = Matrix.periodicLaplacian2D N p q + 1 := by rfl

/-- The shifted periodic 2D discrete Laplacian `periodicLaplacianShift N` is symmetric positive
definite for every `[NeZero N]`. -/
theorem posDef_periodicLaplacianShift (N : ℕ) [NeZero N] :
    (periodicLaplacianShift N).PosDef := by
  let J : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hshift_symm : (periodicLaplacianShift N).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, periodicLaplacianShift_def, IsSymm, transpose_add,
      (Matrix.isSymm_periodicLaplacian2D N).eq, show Jᵀ = J from Matrix.IsSymm.ext fun _ _ ↦ rfl]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hshift_symm fun u hu ↦ ?_
  rw [star_trivial, periodicLaplacianShift_def, add_mulVec, dotProduct_add]
  have hL_nn : 0 ≤ u ⬝ᵥ (Matrix.periodicLaplacian2D N *ᵥ u) := by
    simpa only [star_trivial] using
      (Matrix.posSemidef_periodicLaplacian2D N).dotProduct_mulVec_nonneg u
  have hJ_dot : u ⬝ᵥ (J *ᵥ u) = (∑ p : ZMod N × ZMod N, u p) ^ 2 := by
    simp only [dotProduct, mulVec, J, Matrix.of_apply, one_mul]; rw [← Finset.sum_mul, sq]
  rw [hJ_dot]
  refine lt_of_le_of_ne (add_nonneg hL_nn (sq_nonneg _)) fun hzero ↦ hu ?_
  have hJ_zero : ∑ p : ZMod N × ZMod N, u p = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (∑ p : ZMod N × ZMod N, u p)])
  have hLu : Matrix.periodicLaplacian2D N *ᵥ u = 0 :=
    (Matrix.posSemidef_periodicLaplacian2D N).dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using (by linarith [sq_nonneg (∑ p : ZMod N × ZMod N, u p)] :
        u ⬝ᵥ (Matrix.periodicLaplacian2D N *ᵥ u) = 0))
  have hconst := (Matrix.periodicLaplacian2D_mulVec_eq_zero_iff N u).mp hLu
  ext p; rw [Pi.zero_apply]
  have hsum_eq : ∑ q : ZMod N × ZMod N, u q = ((N : ℝ) * N) * u p := by
    rw [Finset.sum_congr rfl fun q _ ↦ hconst q p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  rw [hJ_zero] at hsum_eq
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact (mul_eq_zero.mp hsum_eq.symm).resolve_left (mul_ne_zero hN hN)

/-- Invertibility of `periodicLaplacianShift N` for every `[NeZero N]`. -/
theorem isUnit_periodicLaplacianShift (N : ℕ) [NeZero N] : IsUnit (periodicLaplacianShift N) :=
  (posDef_periodicLaplacianShift N).isUnit

/-- The symmetric closed-form periodic Poisson solver `-(h ^ 2) • (L_{2D} + J)⁻¹`, acting as the
exact zero-mean inverse of `staggeredLaplacian N h` on zero-mean fields. -/
noncomputable def periodicLaplacianSolve (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  -(h ^ 2) • (periodicLaplacianShift N)⁻¹

/-- Definitional expansion of `periodicLaplacianSolve`. -/
theorem periodicLaplacianSolve_def (N : ℕ) [NeZero N] (h : ℝ) :
    periodicLaplacianSolve N h = -(h ^ 2) • (periodicLaplacianShift N)⁻¹ := by rfl

/-- Symmetry of `periodicLaplacianSolve N h`. -/
theorem isSymm_periodicLaplacianSolve (N : ℕ) [NeZero N] (h : ℝ) :
    (periodicLaplacianSolve N h).IsSymm := by
  rw [periodicLaplacianSolve_def, IsSymm, transpose_smul,
    (Matrix.isHermitian_iff_isSymm.mp (posDef_periodicLaplacianShift N).inv.isHermitian).eq]

/-- Discrete divergence theorem on the periodic torus: the entries of `staggeredDiv N h *ᵥ v` sum
to zero. -/
theorem sum_staggeredDiv_mulVec (N : ℕ) [NeZero N] (h : ℝ)
    (v : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    ∑ p : ZMod N × ZMod N, (staggeredDiv N h *ᵥ v) p = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [staggeredDiv_mulVec, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hx : ∀ i : ZMod N, ∑ j : ZMod N, v (0, (i, j - 1)) = ∑ j : ZMod N, v (0, (i, j)) :=
    fun i ↦ Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun j ↦ v (0, (i, j)))
  have hy : ∑ i : ZMod N, ∑ j : ZMod N, v (1, (i - 1, j)) =
      ∑ i : ZMod N, ∑ j : ZMod N, v (1, (i, j)) :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ ∑ j : ZMod N, v (1, (i, j)))
  simp [hx, hy]

/-- Discrete divergence theorem for the nodal divergence: the entries of `nodalDiv N h *ᵥ X` sum
to zero. -/
theorem sum_nodalDiv_mulVec (N : ℕ) [NeZero N] (h : ℝ) (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    ∑ p : ZMod N × ZMod N, (nodalDiv N h *ᵥ X) p = 0 := by
  rw [nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge, ← mulVec_mulVec]
  exact sum_staggeredDiv_mulVec N h (interpNodeToEdge N *ᵥ X)

/-- On any zero-mean grid function `w`, `(periodicLaplacianShift N)⁻¹ *ᵥ w` solves the periodic
discrete Poisson equation `periodicLaplacian2D N *ᵥ u = w`. -/
theorem periodicLaplacian2D_mulVec_inv_shift_of_sum_eq_zero (N : ℕ) [NeZero N]
    {w : ZMod N × ZMod N → ℝ} (hw : ∑ p : ZMod N × ZMod N, w p = 0) :
    Matrix.periodicLaplacian2D N *ᵥ ((periodicLaplacianShift N)⁻¹ *ᵥ w) = w := by
  let u := (periodicLaplacianShift N)⁻¹ *ᵥ w
  have hu : periodicLaplacianShift N *ᵥ u = w := by
    dsimp [u]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_periodicLaplacianShift N)), one_mulVec]
  have hsum : ∑ p : ZMod N × ZMod N, u p = 0 := by
    have h1 := congrArg (Finset.sum Finset.univ) hu
    simp_rw [periodicLaplacianShift_def, add_mulVec, Pi.add_apply, Finset.sum_add_distrib,
      Matrix.sum_periodicLaplacian2D_mulVec, zero_add] at h1
    have hJ : ∑ p : ZMod N × ZMod N,
        ((Matrix.of fun (_ _ : ZMod N × ZMod N) ↦ (1 : ℝ)) *ᵥ u) p =
        ((N : ℝ) * N) * ∑ q : ZMod N × ZMod N, u q := by
      simp [mulVec, dotProduct, Finset.sum_const, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    rw [hJ, hw] at h1
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hN hN)
  have hJu : (Matrix.of fun (_ _ : ZMod N × ZMod N) ↦ (1 : ℝ)) *ᵥ u = 0 := by
    ext p; rw [mulVec, dotProduct, Pi.zero_apply]; simpa [Matrix.of_apply, one_mul] using hsum
  rw [periodicLaplacianShift_def, add_mulVec, hJu, add_zero] at hu; exact hu

/-- Exact Poisson solver identity: `L * L⁻¹ * D = D` for `h ≠ 0`. -/
theorem staggeredLaplacian_mul_solve_mul_staggeredDiv (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    staggeredLaplacian N h * periodicLaplacianSolve N h * staggeredDiv N h = staggeredDiv N h := by
  refine eq_of_mulVec_eq fun v ↦ ?_
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    ← nodalLaplacian_eq_staggeredLaplacian N h, nodalLaplacian_def, periodicLaplacianSolve_def,
    smul_mulVec, smul_mulVec, mulVec_smul,
    periodicLaplacian2D_mulVec_inv_shift_of_sum_eq_zero N (sum_staggeredDiv_mulVec N h v),
    smul_smul, show -(h⁻¹ ^ 2) * -(h ^ 2) = 1 by field_simp, one_smul]

/-- Dual Poisson solver identity: `G * L⁻¹ * L = G` for `h ≠ 0`. -/
theorem staggeredGrad_mul_solve_mul_staggeredLaplacian (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    staggeredGrad N h * periodicLaplacianSolve N h * staggeredLaplacian N h =
      staggeredGrad N h := by
  have ht := congrArg Matrix.transpose (staggeredLaplacian_mul_solve_mul_staggeredDiv N hh)
  rw [transpose_mul, transpose_mul, staggeredDiv_transpose, (isSymm_periodicLaplacianSolve N h).eq,
    (isSymm_staggeredLaplacian N h).eq, Matrix.neg_mul, ← Matrix.mul_assoc] at ht
  exact neg_inj.mp ht

/-- Pinning equivalence for the staggered Poisson solve: any generalized inverse `S'` satisfying
`L * S' * D = D` produces the identical staggered gradient operator `G * S' * D = G * L⁻¹ * D`. -/
theorem staggeredGrad_mul_pinning_eq (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (S' : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ)
    (hS' : staggeredLaplacian N h * S' * staggeredDiv N h = staggeredDiv N h) :
    staggeredGrad N h * S' * staggeredDiv N h =
      staggeredGrad N h * periodicLaplacianSolve N h * staggeredDiv N h := by
  refine eq_of_mulVec_eq fun v ↦ ?_
  let u : ZMod N × ZMod N → ℝ := (S' - periodicLaplacianSolve N h) *ᵥ (staggeredDiv N h *ᵥ v)
  have hLu : staggeredLaplacian N h *ᵥ u = 0 := by
    dsimp [u]
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hS',
      staggeredLaplacian_mul_solve_mul_staggeredDiv N hh, sub_self]
  rw [← nodalLaplacian_eq_staggeredLaplacian N h, nodalLaplacian_def, smul_mulVec] at hLu
  have hcoeff : -(h⁻¹ ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hh))
  have hconst := (Matrix.periodicLaplacian2D_mulVec_eq_zero_iff N u).mp
    ((smul_eq_zero.mp hLu).resolve_left hcoeff)
  have hGu : staggeredGrad N h *ᵥ u = 0 := by
    ext ⟨c, ⟨i, j⟩⟩; fin_cases c
    · change (staggeredGrad N h *ᵥ u) (0, (i, j)) = 0
      rw [staggeredGrad_mulVec_zero, hconst (i, j + 1) (i, j), sub_self, mul_zero]
    · change (staggeredGrad N h *ᵥ u) (1, (i, j)) = 0
      rw [staggeredGrad_mulVec_one, hconst (i + 1, j) (i, j), sub_self, mul_zero]
  dsimp [u] at hGu; rw [sub_mulVec, mulVec_sub] at hGu
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_eq_zero.mp hGu

/-- Pinning equivalence at the nodal level: any generalized inverse `S'` satisfying
`L * S' * D = D` produces the identical operator `G_N * S' * D_N = G_N * L⁻¹ * D_N`. -/
theorem nodalGrad_mul_pinning_eq (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (S' : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ)
    (hS' : staggeredLaplacian N h * S' * staggeredDiv N h = staggeredDiv N h) :
    nodalGrad N h * S' * nodalDiv N h =
      nodalGrad N h * periodicLaplacianSolve N h * nodalDiv N h := by
  rw [nodalGrad_eq_interpEdgeToNode_mul_staggeredGrad,
    nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge]
  simpa only [Matrix.mul_assoc] using congrArg
    (fun M ↦ interpEdgeToNode N * M * interpNodeToEdge N)
    (staggeredGrad_mul_pinning_eq N hh S' hS')

/-- The staggered projection residual `Q_E = G * L⁻¹ * D` is idempotent for `h ≠ 0`. -/
theorem staggeredProjResidual_mul_self (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    let Q_E := staggeredGrad N h * periodicLaplacianSolve N h * staggeredDiv N h
    Q_E * Q_E = Q_E := by
  intro Q_E
  have hassoc : Q_E * Q_E = staggeredGrad N h * periodicLaplacianSolve N h *
      (staggeredDiv N h * staggeredGrad N h * periodicLaplacianSolve N h *
        staggeredDiv N h) := by simp only [Q_E, Matrix.mul_assoc]
  rw [hassoc, ← staggeredLaplacian_def, staggeredLaplacian_mul_solve_mul_staggeredDiv N hh]

/-- Every staggered gradient `G *ᵥ φ` is fixed by the staggered projection residual
`Q_E = G * L⁻¹ * D` for `h ≠ 0`. -/
theorem staggeredProjResidual_mulVec_staggeredGrad (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (φ : ZMod N × ZMod N → ℝ) :
    (staggeredGrad N h * periodicLaplacianSolve N h * staggeredDiv N h) *ᵥ
      (staggeredGrad N h *ᵥ φ) = staggeredGrad N h *ᵥ φ := by
  rw [mulVec_mulVec, Matrix.mul_assoc (staggeredGrad N h * periodicLaplacianSolve N h),
    ← staggeredLaplacian_def, staggeredGrad_mul_solve_mul_staggeredLaplacian N hh]

end PoissonSolver

end Papers.arxiv_2306_09957
