module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.PoissonMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Extended Pendulum Non-Canonical Poisson Flows and Casimir Solvability

Formalization of Section 5.2 of Eldred, Gay-Balmaz, Huraka, and Putkaradze, *Lie-Poisson Neural
Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries*
(`arXiv:2308.15349v1`), under standard Lean axioms: the 2D pendulum, its 3D rank-2 extension, and
the diffeomorphism `extPendulumTheta` / `extPendulumThetaInv` to the affine Poisson tensor
`extPendulumB`; the paraboloid Casimir `extPendulumCasimir` and 1D kernel everywhere on
$\mathbb{R}^3$; explicit Poisson flows `extPendulumT1`, `extPendulumT2`, `extPendulumT3` and
`extPendulumCompose`; Casimir projection `extPendulumAlphaProj`, parameter-shift and intermediate
discrepancy counterexamples, and closed-form snapshot solvability (`extPendulumExactAlpha`).

## Main declarations

- `stdPendulumHam`, `hasDerivAt_stdPendulum_iff`, `extPendulumCanonMatrix`, `extPendulumTildeH`,
  `extPendulumTheta`, `extPendulumThetaInv`, `extPendulumThetaEquiv`, `extPendulumB`,
  `extPendulumK`, `isPoissonMap_extPendulumTheta`, `isPoissonOperatorField_extPendulumB`,
  `hasDerivAt_extPendulum_iff_theta`, `extPendulumCasimir`,
  `isCasimirInvariant_extPendulumCasimir`, `extPendulumB_mulVec_eq_zero_iff`,
  `finrank_ker_extPendulumB`.
- `noncanonicalHamiltonianVec_linearTest`, `extPendulumT1`, `extPendulumT2`, `extPendulumT3`,
  `extPendulumCompose`, `isPoissonMap_extPendulumCompose`, `extPendulumAlphaProj`,
  `extPendulumCompose_add_smul_grad_casimir_ne`, `noncanonicalHamiltonianVec_add_mul_casimir`,
  `extPendulumT2_T1_two_ne_printed`, `extPendulumT2_extPendulumT1`, `extPendulumExactAlpha`,
  `extPendulumCompose_exactAlpha`, `exists_extPendulumCompose_eq_iff`.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 844–1108):
  Eqs. (31)–(47) (`Main_Elsarticle.tex:851-1069`).

## Formalization Notes

- Eq. (42) (`Main_Elsarticle.tex:1029-1033`): $\boldsymbol{\alpha} \mapsto
  \boldsymbol{\alpha} + k \nabla C(\mathbf{y})$ preserves $\mathbb{B}(\mathbf{y})
  \boldsymbol{\alpha}$ and $X_{H + k C}$, but not $\mathbf{T}_3 \circ \mathbf{T}_2 \circ
  \mathbf{T}_1$ (`extPendulumCompose_add_smul_grad_casimir_ne`).
- Eq. (44) (`Main_Elsarticle.tex:1046`): the third component after two
  substeps is $y_3 + 2(\alpha_1 y_2 - \alpha_2 y_1)\Delta t + (\alpha_1^2 + \alpha_2^2)\Delta t^2$
  (`extPendulumT2_T1_two_ne_printed`, `extPendulumT2_extPendulumT1`).
-/

public section

namespace Papers.arxiv_2308_15349

open PaperLib PaperLib.Dynamics Dynamics Matrix
open scoped Matrix Topology

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  fun i ↦ by fin_cases i; exacts [h0, h1]
private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by fin_cases i; exacts [h0, h1, h2]
private lemma eq_vec2 {v : Fin 2 → ℝ} {a b : ℝ} (h0 : v 0 = a) (h1 : v 1 = b) : v = ![a, b] :=
  funext <| forall_fin_two h0 h1
private lemma eq_vec3 {v : Fin 3 → ℝ} {a b c : ℝ} (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) :
    v = ![a, b, c] := funext <| forall_fin_three h0 h1 h2
private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := by rfl
private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := by rfl
private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := by rfl

private lemma partialDeriv_coord {n : ℕ} (i a : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y a) x = if i = a then 1 else 0 := by
  by_cases hia : i = a
  · subst hia; simp only [↓reduceIte, partialDeriv_coord_self]
  · simp only [hia, ↓reduceIte, partialDeriv_coord_of_ne hia]
private lemma partialDeriv_coord_sq {n : ℕ} (i a : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y a ^ 2) x = if i = a then 2 * x a else 0 := by
  have hpow : (fun y : Fin n → ℝ ↦ y a ^ 2) = fun y ↦ y a * y a := funext fun y ↦ sq (y a)
  rw [hpow, partialDeriv_mul i (differentiableAt_apply a x) (differentiableAt_apply a x),
    partialDeriv_coord]
  by_cases hia : i = a <;> simp only [hia, ↓reduceIte] <;> ring
private lemma partialDeriv_cos_coord {n : ℕ} (i a : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ Real.cos (y a)) x =
      if i = a then -Real.sin (x a) else 0 := by
  have h := partialDeriv_comp_real (g := Real.cos) (f := fun y : Fin n → ℝ ↦ y a) i
    Real.differentiableAt_cos (differentiableAt_apply a x)
  rw [Function.comp_def, (Real.hasDerivAt_cos (x a)).deriv, partialDeriv_coord] at h
  rw [h]; by_cases hia : i = a <;> simp only [hia, ↓reduceIte, mul_one, mul_zero]

private lemma isPoissonMap_const_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    IsPoissonMap (fun _ ↦ A) (fun _ ↦ A) (fun x ↦ x + v) := by
  rw [isPoissonMap_iff_coordJacobianMatrix (by fun_prop)]; intro x
  have hjac : coordJacobianMatrix (fun y : Fin n → ℝ ↦ y + v) x = 1 := Matrix.ext fun i j ↦ by
    rw [coordJacobianMatrix_apply, Matrix.one_apply]
    change partialDeriv j (fun y : Fin n → ℝ ↦ y i + v i) x = if i = j then 1 else 0
    rw [partialDeriv_add j (differentiableAt_apply i x) (differentiableAt_const (v i)),
      partialDeriv_coord, partialDeriv_const, add_zero]; simp only [eq_comm]
  rw [hjac, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
private lemma coordJacobianMatrix_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    coordJacobianMatrix M.mulVec x = M := Matrix.ext fun i j ↦ by
  rw [coordJacobianMatrix_apply]
  change partialDeriv j (fun y : Fin n → ℝ ↦ ∑ k : Fin n, M i k * y k) x = M i j
  rw [partialDeriv_finset_sum Finset.univ j (fun k _ ↦ (differentiableAt_apply k x).const_mul _)]
  have hsum : (∑ k : Fin n, partialDeriv j (fun y : Fin n → ℝ ↦ M i k * y k) x) =
      ∑ k : Fin n, M i k * (if j = k then 1 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [partialDeriv_const_mul, partialDeriv_coord]
  rw [hsum]; simp

/-! ### Standard Pendulum, 3D Extended Pendulum, and Nonlinear Transformation `θ` -/

/-- Standard planar pendulum Hamiltonian $H(p, q) = \frac{1}{2}p^2 - \cos q$ on `(p, q)`. -/
noncomputable def stdPendulumHam (pq : Fin 2 → ℝ) : ℝ := (1 / 2) * (pq 0) ^ 2 - Real.cos (pq 1)
theorem stdPendulumHam_def :
    stdPendulumHam = fun pq : Fin 2 → ℝ ↦ (1 / 2) * (pq 0) ^ 2 - Real.cos (pq 1) := by rfl
@[simp, grind =] theorem stdPendulumHam_apply (pq : Fin 2 → ℝ) :
    stdPendulumHam pq = (1 / 2) * (pq 0) ^ 2 - Real.cos (pq 1) := by rfl
/-- Coordinate gradient $\nabla_{(p, q)} H = (p, \sin q)$ of `stdPendulumHam`. -/
theorem grad_stdPendulumHam (pq : Fin 2 → ℝ) :
    grad stdPendulumHam pq = ![pq 0, Real.sin (pq 1)] := by
  refine eq_vec2 ?_ ?_ <;>
  · rw [grad_apply, stdPendulumHam_def, partialDeriv_sub _ (by fun_prop) (by fun_prop),
      partialDeriv_const_mul, partialDeriv_coord_sq, partialDeriv_cos_coord]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
/-- Canonical Hamiltonian vector field $(\dot p, \dot q) = (-\sin q, p)$ of `stdPendulumHam`. -/
theorem noncanonicalHamiltonianVec_stdPendulumHam (pq : Fin 2 → ℝ) :
    noncanonicalHamiltonianVec (fun _ ↦ stdSymplecticMatrix2D) stdPendulumHam pq =
      ![-Real.sin (pq 1), pq 0] := by
  rw [noncanonicalHamiltonianVec_def, grad_stdPendulumHam]
  refine eq_vec2 ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, stdSymplecticMatrix2D_apply]
/-- Component ODE characterization $\dot p = -\sin q \wedge \dot q = p$ for the 2D pendulum. -/
theorem hasDerivAt_stdPendulum_iff {γ : ℝ → Fin 2 → ℝ} {t : ℝ} :
    HasDerivAt γ
        (noncanonicalHamiltonianVec (fun _ ↦ stdSymplecticMatrix2D) stdPendulumHam (γ t)) t ↔
      HasDerivAt (fun s ↦ γ s 0) (-Real.sin (γ t 1)) t ∧
        HasDerivAt (fun s ↦ γ s 1) (γ t 0) t := by
  rw [noncanonicalHamiltonianVec_stdPendulumHam, hasDerivAt_pi]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ↦ forall_fin_two h0 h1⟩

/-- Constant rank-2 Poisson matrix on `(p, q, c) ∈ ℝ³` with upper-left symplectic block. -/
def extPendulumCanonMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
theorem extPendulumCanonMatrix_def :
    extPendulumCanonMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem extPendulumCanonMatrix_apply (i j : Fin 3) : extPendulumCanonMatrix i j =
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by rfl
/-- The constant operator field `fun _ ↦ extPendulumCanonMatrix` is a Poisson operator field. -/
theorem isPoissonOperatorField_extPendulumCanonMatrix :
    IsPoissonOperatorField (fun _ : Fin 3 → ℝ ↦ extPendulumCanonMatrix) :=
  isPoissonOperatorField_const_of_transpose_eq_neg (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [extPendulumCanonMatrix_apply])

/-- Extended pendulum Hamiltonian $\widetilde{H}(p, q, c) = \frac{1}{2}p^2 - \cos q + p c$. -/
noncomputable def extPendulumTildeH (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (x 0) ^ 2 - Real.cos (x 1) + x 0 * x 2
theorem extPendulumTildeH_def : extPendulumTildeH = fun x : Fin 3 → ℝ ↦
    (1 / 2) * (x 0) ^ 2 - Real.cos (x 1) + x 0 * x 2 := by rfl
@[simp, grind =] theorem extPendulumTildeH_apply (x : Fin 3 → ℝ) :
    extPendulumTildeH x = (1 / 2) * (x 0) ^ 2 - Real.cos (x 1) + x 0 * x 2 := by rfl
/-- Coordinate gradient $\nabla_{(p, q, c)} \widetilde{H} = (p + c, \sin q, p)$. -/
theorem grad_extPendulumTildeH (x : Fin 3 → ℝ) :
    grad extPendulumTildeH x = ![x 0 + x 2, Real.sin (x 1), x 0] := by
  refine eq_vec3 ?_ ?_ ?_ <;>
  · rw [grad_apply, extPendulumTildeH_def, partialDeriv_add _ (by fun_prop) (by fun_prop),
      partialDeriv_sub _ (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord_sq, partialDeriv_cos_coord,
      partialDeriv_mul _ (differentiableAt_apply 0 x) (differentiableAt_apply 2 x),
      partialDeriv_coord, partialDeriv_coord]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
/-- Canonical-extension vector field $(-\sin q, p + c, 0)$ of `extPendulumTildeH`. -/
theorem noncanonicalHamiltonianVec_extPendulumTildeH (x : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec (fun _ ↦ extPendulumCanonMatrix) extPendulumTildeH x =
      ![-Real.sin (x 1), x 0 + x 2, 0] := by
  rw [noncanonicalHamiltonianVec_def, grad_extPendulumTildeH]
  refine eq_vec3 ?_ ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, extPendulumCanonMatrix_apply]

/-- Polynomial coordinate map $\theta(u, v, r) = (u, v, r - u^2 - v^2)$ to canonical variables. -/
def extPendulumTheta (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![y 0, y 1, y 2 - (y 0) ^ 2 - (y 1) ^ 2]
@[simp, grind =] theorem extPendulumTheta_zero (y : Fin 3 → ℝ) :
    extPendulumTheta y 0 = y 0 := by rfl
@[simp, grind =] theorem extPendulumTheta_one (y : Fin 3 → ℝ) :
    extPendulumTheta y 1 = y 1 := by rfl
@[simp, grind =] theorem extPendulumTheta_two (y : Fin 3 → ℝ) :
    extPendulumTheta y 2 = y 2 - (y 0) ^ 2 - (y 1) ^ 2 := by rfl

/-- Inverse polynomial coordinate map $\theta^{-1}(p, q, c) = (p, q, p^2 + q^2 + c)$. -/
def extPendulumThetaInv (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, (x 0) ^ 2 + (x 1) ^ 2 + x 2]
@[simp] theorem extPendulumThetaInv_zero (x : Fin 3 → ℝ) : extPendulumThetaInv x 0 = x 0 := by rfl
@[simp] theorem extPendulumThetaInv_one (x : Fin 3 → ℝ) : extPendulumThetaInv x 1 = x 1 := by rfl
@[simp, grind =] theorem extPendulumThetaInv_two (x : Fin 3 → ℝ) :
    extPendulumThetaInv x 2 = (x 0) ^ 2 + (x 1) ^ 2 + x 2 := by rfl

@[simp] theorem extPendulumTheta_thetaInv (x : Fin 3 → ℝ) :
    extPendulumTheta (extPendulumThetaInv x) = x := funext <| forall_fin_three rfl rfl (by
  simp only [extPendulumTheta_two, extPendulumThetaInv_zero, extPendulumThetaInv_one,
    extPendulumThetaInv_two]; ring)
@[simp] theorem extPendulumThetaInv_theta (y : Fin 3 → ℝ) :
    extPendulumThetaInv (extPendulumTheta y) = y := funext <| forall_fin_three rfl rfl (by
  simp only [extPendulumThetaInv_two, extPendulumTheta_zero, extPendulumTheta_one,
    extPendulumTheta_two]; ring)
@[simp] theorem extPendulumTheta_comp_inv : extPendulumTheta ∘ extPendulumThetaInv = id :=
  funext extPendulumTheta_thetaInv
@[simp] theorem extPendulumThetaInv_comp : extPendulumThetaInv ∘ extPendulumTheta = id :=
  funext extPendulumThetaInv_theta

/-- `extPendulumTheta` and `extPendulumThetaInv` packaged as a bijection of `Fin 3 → ℝ`. -/
def extPendulumThetaEquiv : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) :=
  ⟨extPendulumTheta, extPendulumThetaInv, extPendulumThetaInv_theta, extPendulumTheta_thetaInv⟩
@[simp] theorem extPendulumThetaEquiv_apply (y : Fin 3 → ℝ) :
    extPendulumThetaEquiv y = extPendulumTheta y := by rfl
@[simp] theorem extPendulumThetaEquiv_symm_apply (x : Fin 3 → ℝ) :
    extPendulumThetaEquiv.symm x = extPendulumThetaInv x := by rfl
/-- `extPendulumTheta` is smooth of every order $n$. -/
theorem contDiff_extPendulumTheta {n : WithTop ℕ∞} : ContDiff ℝ n extPendulumTheta :=
  contDiff_pi.mpr <| forall_fin_three (by simp only [extPendulumTheta_zero]; fun_prop)
    (by simp only [extPendulumTheta_one]; fun_prop)
    (by simp only [extPendulumTheta_two]; fun_prop)
/-- `extPendulumTheta` is smooth of every order $n$ on its inverse `extPendulumThetaInv`. -/
theorem contDiff_extPendulumThetaInv {n : WithTop ℕ∞} : ContDiff ℝ n extPendulumThetaInv :=
  contDiff_pi.mpr <| forall_fin_three (by simp only [extPendulumThetaInv_zero]; fun_prop)
    (by simp only [extPendulumThetaInv_one]; fun_prop)
    (by simp only [extPendulumThetaInv_two]; fun_prop)

/-- Transformed affine Poisson matrix $\mathbb{B}(u, v, r)$ on `Fin 3 → ℝ`. -/
def extPendulumB (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 0 ∧ j = 2 then -2 * y 1
    else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 2 * y 0
    else if i = 2 ∧ j = 0 then 2 * y 1 else if i = 2 ∧ j = 1 then -2 * y 0 else 0
theorem extPendulumB_def (y : Fin 3 → ℝ) : extPendulumB y =
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 0 ∧ j = 2 then -2 * y 1
      else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 2 * y 0
      else if i = 2 ∧ j = 0 then 2 * y 1 else if i = 2 ∧ j = 1 then -2 * y 0 else 0 := by rfl
@[simp, grind =] theorem extPendulumB_apply (y : Fin 3 → ℝ) (i j : Fin 3) : extPendulumB y i j =
    if i = 0 ∧ j = 1 then -1 else if i = 0 ∧ j = 2 then -2 * y 1
    else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 2 * y 0
    else if i = 2 ∧ j = 0 then 2 * y 1 else if i = 2 ∧ j = 1 then -2 * y 0 else 0 := by rfl
/-- Explicit matrix-vector product formula for `extPendulumB y`. -/
theorem extPendulumB_mulVec (y v : Fin 3 → ℝ) : (extPendulumB y).mulVec v =
    ![-v 1 - 2 * y 1 * v 2, v 0 + 2 * y 0 * v 2, 2 * y 1 * v 0 - 2 * y 0 * v 1] := by
  refine eq_vec3 ?_ ?_ ?_ <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, extPendulumB_apply, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]; ring

/-- Transformed Hamiltonian $K(u, v, r) = \frac{1}{2}u^2 - \cos v + u r - u^3 - u v^2$. -/
noncomputable def extPendulumK (y : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (y 0) ^ 2 - Real.cos (y 1) + y 0 * y 2 - (y 0) ^ 3 - y 0 * (y 1) ^ 2
theorem extPendulumK_def : extPendulumK = fun y : Fin 3 → ℝ ↦
    (1 / 2) * (y 0) ^ 2 - Real.cos (y 1) + y 0 * y 2 - (y 0) ^ 3 - y 0 * (y 1) ^ 2 := by rfl
@[simp, grind =] theorem extPendulumK_apply (y : Fin 3 → ℝ) : extPendulumK y =
    (1 / 2) * (y 0) ^ 2 - Real.cos (y 1) + y 0 * y 2 - (y 0) ^ 3 - y 0 * (y 1) ^ 2 := by rfl
/-- Pullback identity $K(y) = \widetilde{H}(\theta(y))$. -/
theorem extPendulumK_eq_tildeH_theta (y : Fin 3 → ℝ) :
    extPendulumK y = extPendulumTildeH (extPendulumTheta y) := by
  simp only [extPendulumK_apply, extPendulumTildeH_apply, extPendulumTheta_zero,
    extPendulumTheta_one, extPendulumTheta_two]; ring
/-- Inverse pullback identity $\widetilde{H}(x) = K(\theta^{-1}(x))$. -/
theorem extPendulumTildeH_eq_K_thetaInv (x : Fin 3 → ℝ) :
    extPendulumTildeH x = extPendulumK (extPendulumThetaInv x) := by
  rw [extPendulumK_eq_tildeH_theta, extPendulumTheta_thetaInv]

/-- `extPendulumThetaInv` is a Poisson map from `extPendulumCanonMatrix` to `extPendulumB`. -/
theorem isPoissonMap_extPendulumThetaInv :
    IsPoissonMap (fun _ ↦ extPendulumCanonMatrix) extPendulumB extPendulumThetaInv := by
  rw [isPoissonMap_iff_coordJacobianMatrix
    ((contDiff_extPendulumThetaInv (n := 1)).differentiable one_ne_zero)]
  intro x
  have hjac : coordJacobianMatrix extPendulumThetaInv x = Matrix.of fun i j : Fin 3 ↦
      if i = 2 ∧ j = 0 then 2 * x 0 else if i = 2 ∧ j = 1 then 2 * x 1
      else if i = j then 1 else 0 := by
    refine Matrix.ext <| forall_fin_three
      (forall_fin_three (partialDeriv_coord_self 0 x)
        (partialDeriv_coord_of_ne (by decide) x) (partialDeriv_coord_of_ne (by decide) x))
      (forall_fin_three (partialDeriv_coord_of_ne (by decide) x)
        (partialDeriv_coord_self 1 x) (partialDeriv_coord_of_ne (by decide) x))
      (forall_fin_three ?_ ?_ ?_)
    · change partialDeriv 0 (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 + y 2) x = 2 * x 0
      rw [partialDeriv_add 0 (by fun_prop) (differentiableAt_apply 2 x),
        partialDeriv_add 0 (by fun_prop) (by fun_prop), partialDeriv_coord_sq,
        partialDeriv_coord_sq, partialDeriv_coord_of_ne (by decide)]; simp
    · change partialDeriv 1 (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 + y 2) x = 2 * x 1
      rw [partialDeriv_add 1 (by fun_prop) (differentiableAt_apply 2 x),
        partialDeriv_add 1 (by fun_prop) (by fun_prop), partialDeriv_coord_sq,
        partialDeriv_coord_sq, partialDeriv_coord_of_ne (by decide)]; simp
    · change partialDeriv 2 (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 + y 2) x = 1
      rw [partialDeriv_add 2 (by fun_prop) (differentiableAt_apply 2 x),
        partialDeriv_add 2 (by fun_prop) (by fun_prop), partialDeriv_coord_sq,
        partialDeriv_coord_sq, partialDeriv_coord_self]; simp
  rw [hjac]
  refine Matrix.ext <| forall_fin_three (forall_fin_three ?_ ?_ ?_)
    (forall_fin_three ?_ ?_ ?_) (forall_fin_three ?_ ?_ ?_) <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, extPendulumCanonMatrix_apply,
      extPendulumB_apply, extPendulumThetaInv_zero, extPendulumThetaInv_one]
  ring
/-- `extPendulumTheta` is a Poisson map from `extPendulumB` to `extPendulumCanonMatrix`. -/
theorem isPoissonMap_extPendulumTheta :
    IsPoissonMap extPendulumB (fun _ ↦ extPendulumCanonMatrix) extPendulumTheta :=
  isPoissonMap_extPendulumThetaInv.symm_of_inverse
    ((contDiff_extPendulumThetaInv (n := 1)).differentiable one_ne_zero)
    ((contDiff_extPendulumTheta (n := 1)).differentiable one_ne_zero)
    extPendulumTheta_comp_inv extPendulumThetaInv_comp
/-- `extPendulumB` is a genuine non-canonical Poisson operator field on `Fin 3 → ℝ`. -/
theorem isPoissonOperatorField_extPendulumB : IsPoissonOperatorField extPendulumB :=
  isPoissonOperatorField_extPendulumCanonMatrix.of_isPoissonMap_surjective
    isPoissonMap_extPendulumThetaInv (contDiff_extPendulumThetaInv (n := 2))
    extPendulumThetaEquiv.symm.surjective <|
    forall_fin_three
      (forall_fin_three
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (0 : ℝ); fun_prop)
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (-1 : ℝ); fun_prop)
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ -2 * y 1; fun_prop))
      (forall_fin_three
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (1 : ℝ); fun_prop)
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (0 : ℝ); fun_prop)
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ 2 * y 0; fun_prop))
      (forall_fin_three
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ 2 * y 1; fun_prop)
        (by change Differentiable ℝ fun y : Fin 3 → ℝ ↦ -2 * y 0; fun_prop)
        (by change Differentiable ℝ fun _ : Fin 3 → ℝ ↦ (0 : ℝ); fun_prop))

private lemma hasDerivAt_comp_poisson {B₁ B₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K H : (Fin 3 → ℝ) → ℝ} {γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hP : IsPoissonMap B₁ B₂ Φ) (hΦ : Differentiable ℝ Φ) (hH : Differentiable ℝ H)
    (hKH : K = H ∘ Φ) (hγ : HasDerivAt γ (noncanonicalHamiltonianVec B₁ K (γ t)) t) :
    HasDerivAt (Φ ∘ γ) (noncanonicalHamiltonianVec B₂ H (Φ (γ t))) t := by
  have hc := (hΦ (γ t)).hasFDerivAt.comp_hasDerivAt t (hKH ▸ hγ)
  rwa [fderiv_apply_eq_coordJacobianMatrixOf_mulVec (hΦ (γ t)),
    coordJacobianMatrixOf_eq_coordJacobianMatrix,
    hP.coordJacobianMatrix_mulVec_hamiltonianVec hΦ hH (γ t)] at hc

/-- Trajectory equivalence between `(extPendulumB, extPendulumK)` and canonical coordinates. -/
theorem hasDerivAt_extPendulum_iff_theta {γ : ℝ → Fin 3 → ℝ} {t : ℝ} :
    HasDerivAt γ (noncanonicalHamiltonianVec extPendulumB extPendulumK (γ t)) t ↔
      HasDerivAt (extPendulumTheta ∘ γ)
        (noncanonicalHamiltonianVec (fun _ ↦ extPendulumCanonMatrix)
          extPendulumTildeH (extPendulumTheta (γ t))) t := by
  have hdθ := (contDiff_extPendulumTheta (n := 1)).differentiable one_ne_zero
  have hdθi := (contDiff_extPendulumThetaInv (n := 1)).differentiable one_ne_zero
  have hdH : Differentiable ℝ extPendulumTildeH := by rw [extPendulumTildeH_def]; fun_prop
  have hdK : Differentiable ℝ extPendulumK := by rw [extPendulumK_def]; fun_prop
  refine ⟨hasDerivAt_comp_poisson isPoissonMap_extPendulumTheta hdθ hdH
    (funext extPendulumK_eq_tildeH_theta), fun hθγ ↦ ?_⟩
  have hc := hasDerivAt_comp_poisson isPoissonMap_extPendulumThetaInv hdθi hdK
    (funext extPendulumTildeH_eq_K_thetaInv) hθγ
  simpa only [← Function.comp_assoc, extPendulumThetaInv_comp, Function.id_comp,
    Function.comp_apply, extPendulumThetaInv_theta] using hc

/-! ### Paraboloid Casimir `C(y)` and Exact 1D Nullspace Characterization -/

/-- Paraboloid Casimir invariant $C(u, v, r) = r - u^2 - v^2$ of `extPendulumB`. -/
def extPendulumCasimir (y : Fin 3 → ℝ) : ℝ := y 2 - (y 0) ^ 2 - (y 1) ^ 2
theorem extPendulumCasimir_def :
    extPendulumCasimir = fun y : Fin 3 → ℝ ↦ y 2 - (y 0) ^ 2 - (y 1) ^ 2 := by rfl
@[simp, grind =] theorem extPendulumCasimir_apply (y : Fin 3 → ℝ) :
    extPendulumCasimir y = y 2 - (y 0) ^ 2 - (y 1) ^ 2 := by rfl
/-- `extPendulumCasimir y` coincides with `(extPendulumTheta y) 2`. -/
theorem extPendulumCasimir_eq_theta_two (y : Fin 3 → ℝ) :
    extPendulumCasimir y = extPendulumTheta y 2 := by rfl
/-- Coordinate gradient $\nabla C(y) = (-2y_0, -2y_1, 1)$ of `extPendulumCasimir`. -/
theorem grad_extPendulumCasimir (y : Fin 3 → ℝ) :
    grad extPendulumCasimir y = ![-2 * y 0, -2 * y 1, 1] := by
  refine eq_vec3 ?_ ?_ ?_ <;>
  · rw [grad_apply, extPendulumCasimir_def, partialDeriv_sub _ (by fun_prop) (by fun_prop),
      partialDeriv_sub _ (by fun_prop) (by fun_prop), partialDeriv_coord, partialDeriv_coord_sq,
      partialDeriv_coord_sq]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
/-- `grad extPendulumCasimir y` lies in the nullspace of `extPendulumB y` at every `y`. -/
theorem extPendulumB_mulVec_grad_casimir (y : Fin 3 → ℝ) :
    (extPendulumB y).mulVec (grad extPendulumCasimir y) = 0 := by
  rw [extPendulumB_mulVec, grad_extPendulumCasimir]
  exact funext <| forall_fin_three (by rw [vec3_zero, vec3_one, vec3_two, Pi.zero_apply]; ring)
    (by rw [vec3_one, vec3_zero, vec3_two, Pi.zero_apply]; ring)
    (by rw [vec3_two, vec3_zero, vec3_one, Pi.zero_apply]; ring)
/-- `extPendulumCasimir` is a global Casimir invariant of `extPendulumB`. -/
theorem isCasimirInvariant_extPendulumCasimir :
    IsCasimirInvariant extPendulumB extPendulumCasimir :=
  isPoissonOperatorField_extPendulumB.1.isCasimirInvariant_of_grad_isKernelField
    extPendulumB_mulVec_grad_casimir

/-- Exact 1D nullspace: `v ∈ ker (extPendulumB y)` iff `v` is a multiple of $\nabla C(y)$. -/
theorem extPendulumB_mulVec_eq_zero_iff (y v : Fin 3 → ℝ) :
    (extPendulumB y).mulVec v = 0 ↔ ∃ c : ℝ, v = c • grad extPendulumCasimir y := by
  refine ⟨fun hv ↦ ⟨v 2, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [extPendulumB_mulVec] at hv
    have h0 : -v 1 - 2 * y 1 * v 2 = 0 := by
      simpa only [vec3_zero, Pi.zero_apply] using congrFun hv 0
    have h1 : v 0 + 2 * y 0 * v 2 = 0 := by
      simpa only [vec3_one, Pi.zero_apply] using congrFun hv 1
    rw [grad_extPendulumCasimir]
    exact funext <| forall_fin_three
      (by simp only [Pi.smul_apply, smul_eq_mul, vec3_zero]; linarith)
      (by simp only [Pi.smul_apply, smul_eq_mul, vec3_one]; linarith)
      (by simp only [Pi.smul_apply, smul_eq_mul, vec3_two]; ring)
  · rw [hc, Matrix.mulVec_smul, extPendulumB_mulVec_grad_casimir, smul_zero]
/-- `ker (extPendulumB y).mulVecLin` is the 1D subspace spanned by `grad extPendulumCasimir y`. -/
theorem ker_extPendulumB_eq_span (y : Fin 3 → ℝ) :
    LinearMap.ker (extPendulumB y).mulVecLin = Submodule.span ℝ {grad extPendulumCasimir y} := by
  ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, extPendulumB_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton, eq_comm]
/-- `grad extPendulumCasimir y` never vanishes on `Fin 3 → ℝ`. -/
theorem grad_extPendulumCasimir_ne_zero (y : Fin 3 → ℝ) : grad extPendulumCasimir y ≠ 0 := by
  intro h; have h2 : grad extPendulumCasimir y 2 = 0 := congrFun h 2
  rw [grad_extPendulumCasimir, vec3_two] at h2; norm_num at h2
/-- The nullspace of `extPendulumB y` has dimension `1` at every `y : Fin 3 → ℝ`. -/
theorem finrank_ker_extPendulumB (y : Fin 3 → ℝ) :
    Module.finrank ℝ (LinearMap.ker (extPendulumB y).mulVecLin) = 1 := by
  rw [ker_extPendulumB_eq_span]; exact finrank_span_singleton (grad_extPendulumCasimir_ne_zero y)

/-! ### Linear Test Hamiltonians, Explicit Flows `T₁, T₂, T₃`, and 3-Step Composition -/

private lemma grad_dotProduct_left {n : ℕ} (α y : Fin n → ℝ) :
    grad (fun z : Fin n → ℝ ↦ α ⬝ᵥ z) y = α := funext fun i ↦ by
  rw [grad_apply]; change partialDeriv i (fun z : Fin n → ℝ ↦ ∑ k : Fin n, α k * z k) y = α i
  rw [partialDeriv_finset_sum Finset.univ i (fun k _ ↦ (differentiableAt_apply k y).const_mul _)]
  have hcongr : (∑ k : Fin n, partialDeriv i (fun z : Fin n → ℝ ↦ α k * z k) y) =
      ∑ k : Fin n, α k * (if i = k then 1 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [partialDeriv_const_mul, partialDeriv_coord]
  rw [hcongr]; simp

/-- Equations of motion for $H_{\boldsymbol{\alpha}}(y) = \boldsymbol{\alpha} \cdot y$. -/
theorem noncanonicalHamiltonianVec_linearTest (α y : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec extPendulumB (fun z ↦ α ⬝ᵥ z) y =
      ![-α 1 - 2 * y 1 * α 2, α 0 + 2 * y 0 * α 2, 2 * α 0 * y 1 - 2 * α 1 * y 0] := by
  rw [noncanonicalHamiltonianVec_def, grad_dotProduct_left, extPendulumB_mulVec]
  exact eq_vec3 (by rw [vec3_zero]) (by rw [vec3_one]) (by rw [vec3_two]; ring)
private lemma coordTest_eq (a : Fin 3) (c : ℝ) :
    (fun z : Fin 3 → ℝ ↦ c * z a) = fun z ↦ (c • Pi.single a 1) ⬝ᵥ z := by
  ext z; simp [dotProduct, Pi.single_apply]
/-- Hamiltonian vector field of $H_1(y) = \alpha_1 y_0$ under `extPendulumB`. -/
theorem noncanonicalHamiltonianVec_coordTest0 (α₁ : ℝ) (y : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec extPendulumB (fun z ↦ α₁ * z 0) y = ![0, α₁, 2 * α₁ * y 1] := by
  rw [coordTest_eq 0 α₁, noncanonicalHamiltonianVec_linearTest]
  exact eq_vec3 (by simp) (by simp) (by simp)
/-- Hamiltonian vector field of $H_2(y) = \alpha_2 y_1$ under `extPendulumB`. -/
theorem noncanonicalHamiltonianVec_coordTest1 (α₂ : ℝ) (y : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec extPendulumB (fun z ↦ α₂ * z 1) y = ![-α₂, 0, -2 * α₂ * y 0] := by
  rw [coordTest_eq 1 α₂, noncanonicalHamiltonianVec_linearTest]
  exact eq_vec3 (by simp) (by simp) (by simp)
/-- Hamiltonian vector field of $H_3(y) = \alpha_3 y_2$ under `extPendulumB`. -/
theorem noncanonicalHamiltonianVec_coordTest2 (α₃ : ℝ) (y : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec extPendulumB (fun z ↦ α₃ * z 2) y =
      ![-2 * y 1 * α₃, 2 * y 0 * α₃, 0] := by
  rw [coordTest_eq 2 α₃, noncanonicalHamiltonianVec_linearTest]
  exact eq_vec3 (by simp) (by simp) (by simp)

/-- Explicit flow operator $\mathbf{T}_1(t, \alpha_1, y)$ of $H_1(y) = \alpha_1 y_0$. -/
def extPendulumT1 (t α₁ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0, y 1 + α₁ * t, y 2 + 2 * t * α₁ * y 1 + α₁ ^ 2 * t ^ 2]
@[simp, grind =] theorem extPendulumT1_zero_coord (t α₁ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT1 t α₁ y 0 = y 0 := by rfl
@[simp, grind =] theorem extPendulumT1_one_coord (t α₁ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT1 t α₁ y 1 = y 1 + α₁ * t := by rfl
@[simp, grind =] theorem extPendulumT1_two_coord (t α₁ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT1 t α₁ y 2 = y 2 + 2 * t * α₁ * y 1 + α₁ ^ 2 * t ^ 2 := by rfl

/-- Explicit flow operator $\mathbf{T}_2(t, \alpha_2, y)$ of $H_2(y) = \alpha_2 y_1$. -/
def extPendulumT2 (t α₂ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0 - α₂ * t, y 1, y 2 - 2 * t * α₂ * y 0 + α₂ ^ 2 * t ^ 2]
@[simp, grind =] theorem extPendulumT2_zero_coord (t α₂ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT2 t α₂ y 0 = y 0 - α₂ * t := by rfl
@[simp, grind =] theorem extPendulumT2_one_coord (t α₂ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT2 t α₂ y 1 = y 1 := by rfl
@[simp, grind =] theorem extPendulumT2_two_coord (t α₂ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT2 t α₂ y 2 = y 2 - 2 * t * α₂ * y 0 + α₂ ^ 2 * t ^ 2 := by rfl

/-- Explicit flow operator $\mathbf{T}_3(t, \alpha_3, y)$ of $H_3(y) = \alpha_3 y_2$. -/
noncomputable def extPendulumT3 (t α₃ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0 * Real.cos (2 * α₃ * t) - y 1 * Real.sin (2 * α₃ * t),
    y 0 * Real.sin (2 * α₃ * t) + y 1 * Real.cos (2 * α₃ * t), y 2]
@[simp, grind =] theorem extPendulumT3_zero_coord (t α₃ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT3 t α₃ y 0 = y 0 * Real.cos (2 * α₃ * t) - y 1 * Real.sin (2 * α₃ * t) := by rfl
@[simp, grind =] theorem extPendulumT3_one_coord (t α₃ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT3 t α₃ y 1 = y 0 * Real.sin (2 * α₃ * t) + y 1 * Real.cos (2 * α₃ * t) := by rfl
@[simp, grind =] theorem extPendulumT3_two_coord (t α₃ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT3 t α₃ y 2 = y 2 := by rfl

/-- Identity property $\mathbf{T}_1(0, \alpha_1, y) = y$. -/
theorem extPendulumT1_zero (α₁ : ℝ) (y : Fin 3 → ℝ) : extPendulumT1 0 α₁ y = y :=
  funext <| forall_fin_three rfl (by simp) (by simp)
/-- One-parameter group law for `extPendulumT1`. -/
theorem extPendulumT1_add (s t α₁ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT1 (s + t) α₁ y = extPendulumT1 s α₁ (extPendulumT1 t α₁ y) := by
  refine eq_vec3 rfl ?_ ?_ <;>
    simp only [extPendulumT1_one_coord, extPendulumT1_two_coord] <;> ring
/-- Identity property $\mathbf{T}_2(0, \alpha_2, y) = y$. -/
theorem extPendulumT2_zero (α₂ : ℝ) (y : Fin 3 → ℝ) : extPendulumT2 0 α₂ y = y :=
  funext <| forall_fin_three (by simp) rfl (by simp)
/-- One-parameter group law for `extPendulumT2`. -/
theorem extPendulumT2_add (s t α₂ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT2 (s + t) α₂ y = extPendulumT2 s α₂ (extPendulumT2 t α₂ y) := by
  refine eq_vec3 ?_ rfl ?_ <;>
    simp only [extPendulumT2_zero_coord, extPendulumT2_two_coord] <;> ring
/-- Identity property $\mathbf{T}_3(0, \alpha_3, y) = y$. -/
theorem extPendulumT3_zero (α₃ : ℝ) (y : Fin 3 → ℝ) : extPendulumT3 0 α₃ y = y :=
  funext <| forall_fin_three (by simp) (by simp) rfl
/-- Zero-parameter identity $\mathbf{T}_3(t, 0, y) = y$. -/
theorem extPendulumT3_zero_param (t : ℝ) (y : Fin 3 → ℝ) : extPendulumT3 t 0 y = y :=
  funext <| forall_fin_three (by simp) (by simp) rfl
/-- One-parameter group law for `extPendulumT3`. -/
theorem extPendulumT3_add (s t α₃ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT3 (s + t) α₃ y = extPendulumT3 s α₃ (extPendulumT3 t α₃ y) := by
  have hang : 2 * α₃ * (s + t) = 2 * α₃ * s + 2 * α₃ * t := by ring
  refine eq_vec3 ?_ ?_ rfl <;>
    simp only [extPendulumT3_zero_coord, extPendulumT3_one_coord, hang, Real.cos_add,
      Real.sin_add] <;> ring

/-- `extPendulumT1` solves the non-canonical Hamiltonian ODE of $H_1(y) = \alpha_1 y_0$. -/
theorem hasDerivAt_extPendulumT1 (α₁ : ℝ) (y : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ extPendulumT1 s α₁ y)
      (noncanonicalHamiltonianVec extPendulumB (fun z ↦ α₁ * z 0) (extPendulumT1 t α₁ y)) t := by
  rw [noncanonicalHamiltonianVec_coordTest0, hasDerivAt_pi]
  refine forall_fin_three (by rw [vec3_zero]; exact hasDerivAt_const t (y 0)) ?_ ?_
  · rw [vec3_one]; simp only [extPendulumT1_one_coord]
    convert ((hasDerivAt_id' t).const_mul α₁).const_add (y 1) using 1; ring
  · rw [vec3_two]; simp only [extPendulumT1_two_coord, extPendulumT1_one_coord]
    have hd1 := ((((hasDerivAt_id' t).const_mul 2).mul_const α₁).mul_const (y 1)).const_add (y 2)
    convert hd1.fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul (α₁ ^ 2)) using 1; ring
/-- `extPendulumT2` solves the non-canonical Hamiltonian ODE of $H_2(y) = \alpha_2 y_1$. -/
theorem hasDerivAt_extPendulumT2 (α₂ : ℝ) (y : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ extPendulumT2 s α₂ y)
      (noncanonicalHamiltonianVec extPendulumB (fun z ↦ α₂ * z 1) (extPendulumT2 t α₂ y)) t := by
  rw [noncanonicalHamiltonianVec_coordTest1, hasDerivAt_pi]
  refine forall_fin_three ?_ (by rw [vec3_one]; exact hasDerivAt_const t (y 1)) ?_
  · rw [vec3_zero]; simp only [extPendulumT2_zero_coord]
    convert (hasDerivAt_const t (y 0)).fun_sub ((hasDerivAt_id' t).const_mul α₂) using 1; ring
  · rw [vec3_two]; simp only [extPendulumT2_two_coord, extPendulumT2_zero_coord]
    have hd1 := (hasDerivAt_const t (y 2)).fun_sub
      ((((hasDerivAt_id' t).const_mul 2).mul_const α₂).mul_const (y 0))
    convert hd1.fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul (α₂ ^ 2)) using 1; ring
/-- `extPendulumT3` solves the non-canonical Hamiltonian ODE of $H_3(y) = \alpha_3 y_2$. -/
theorem hasDerivAt_extPendulumT3 (α₃ : ℝ) (y : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ extPendulumT3 s α₃ y)
      (noncanonicalHamiltonianVec extPendulumB (fun z ↦ α₃ * z 2) (extPendulumT3 t α₃ y)) t := by
  rw [noncanonicalHamiltonianVec_coordTest2, hasDerivAt_pi]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * α₃ * s) (2 * α₃) t := by
    convert (hasDerivAt_id' t).const_mul (2 * α₃) using 1; ring
  have hcos : HasDerivAt (fun s ↦ Real.cos (2 * α₃ * s)) (-Real.sin (2 * α₃ * t) * (2 * α₃)) t :=
    (Real.hasDerivAt_cos (2 * α₃ * t)).comp t hlin
  have hsin : HasDerivAt (fun s ↦ Real.sin (2 * α₃ * s)) (Real.cos (2 * α₃ * t) * (2 * α₃)) t :=
    (Real.hasDerivAt_sin (2 * α₃ * t)).comp t hlin
  refine forall_fin_three ?_ ?_ (by rw [vec3_two]; exact hasDerivAt_const t (y 2))
  · rw [vec3_zero, extPendulumT3_one_coord]; simp only [extPendulumT3_zero_coord]
    convert (hcos.const_mul (y 0)).fun_sub (hsin.const_mul (y 1)) using 1; ring
  · rw [vec3_one, extPendulumT3_zero_coord]; simp only [extPendulumT3_one_coord]
    convert (hsin.const_mul (y 0)).fun_add (hcos.const_mul (y 1)) using 1; ring

private lemma isPoissonMap_of_theta_conj {Φ Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΨ : IsPoissonMap (fun _ ↦ extPendulumCanonMatrix) (fun _ ↦ extPendulumCanonMatrix) Ψ)
    (hdΨ : Differentiable ℝ Ψ) (hconj : Φ = extPendulumThetaInv ∘ Ψ ∘ extPendulumTheta) :
    IsPoissonMap extPendulumB extPendulumB Φ :=
  hconj ▸ isPoissonMap_extPendulumThetaInv.comp (hΨ.comp isPoissonMap_extPendulumTheta hdΨ)
    ((contDiff_extPendulumThetaInv (n := 1)).differentiable one_ne_zero)

/-- `extPendulumT1 t α₁` is a coordinate Poisson map for `extPendulumB`. -/
theorem isPoissonMap_extPendulumT1 (t α₁ : ℝ) :
    IsPoissonMap extPendulumB extPendulumB (extPendulumT1 t α₁) :=
  isPoissonMap_of_theta_conj (isPoissonMap_const_add extPendulumCanonMatrix ![0, α₁ * t, 0])
    (by fun_prop) <| funext fun y ↦ funext <| forall_fin_three
      (by simp only [Function.comp_apply, Pi.add_apply, extPendulumT1_zero_coord,
            extPendulumThetaInv_zero, extPendulumTheta_zero, vec3_zero, add_zero]) rfl
      (by simp only [Function.comp_apply, Pi.add_apply, extPendulumT1_two_coord,
            extPendulumThetaInv_two, extPendulumTheta_zero, extPendulumTheta_one,
            extPendulumTheta_two, vec3_zero, vec3_one, vec3_two]; ring)
/-- `extPendulumT2 t α₂` is a coordinate Poisson map for `extPendulumB`. -/
theorem isPoissonMap_extPendulumT2 (t α₂ : ℝ) :
    IsPoissonMap extPendulumB extPendulumB (extPendulumT2 t α₂) :=
  isPoissonMap_of_theta_conj (isPoissonMap_const_add extPendulumCanonMatrix ![-α₂ * t, 0, 0])
    (by fun_prop) <| funext fun y ↦ funext <| forall_fin_three
      (by simp only [Function.comp_apply, Pi.add_apply, extPendulumT2_zero_coord,
            extPendulumThetaInv_zero, extPendulumTheta_zero, vec3_zero]; ring)
      (by simp only [Function.comp_apply, Pi.add_apply, extPendulumT2_one_coord,
            extPendulumThetaInv_one, extPendulumTheta_one, vec3_one, add_zero])
      (by simp only [Function.comp_apply, Pi.add_apply, extPendulumT2_two_coord,
            extPendulumThetaInv_two, extPendulumTheta_zero, extPendulumTheta_one,
            extPendulumTheta_two, vec3_zero, vec3_one, vec3_two]; ring)

private lemma differentiable_extPendulumT3 (t α₃ : ℝ) : Differentiable ℝ (extPendulumT3 t α₃) :=
  differentiable_pi.mpr <| forall_fin_three (by simp only [extPendulumT3_zero_coord]; fun_prop)
    (by simp only [extPendulumT3_one_coord]; fun_prop) (differentiable_apply 2)
private lemma isPoissonMap_extPendulumT3_canon (t α₃ : ℝ) :
    IsPoissonMap (fun _ ↦ extPendulumCanonMatrix) (fun _ ↦ extPendulumCanonMatrix)
      (extPendulumT3 t α₃) := by
  rw [isPoissonMap_iff_coordJacobianMatrix (differentiable_extPendulumT3 t α₃)]
  let c := Real.cos (2 * α₃ * t); let s := Real.sin (2 * α₃ * t)
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then c else if i = 0 ∧ j = 1 then -s
    else if i = 1 ∧ j = 0 then s else if i = 1 ∧ j = 1 then c
    else if i = 2 ∧ j = 2 then 1 else 0
  have hmul : extPendulumT3 t α₃ = R.mulVec := funext fun y ↦ by
    refine funext <| forall_fin_three ?_ ?_ ?_ <;>
    · simp only [extPendulumT3_zero_coord, extPendulumT3_one_coord, extPendulumT3_two_coord,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, R, Matrix.of_apply, Fin.isValue,
        Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]; ring
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * α₃ * t)
  intro x; rw [hmul, coordJacobianMatrix_mulVec]
  refine Matrix.ext <| forall_fin_three (forall_fin_three ?_ ?_ ?_)
    (forall_fin_three ?_ ?_ ?_) (forall_fin_three ?_ ?_ ?_) <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, R, Matrix.of_apply,
      extPendulumCanonMatrix_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte] <;> linarith [hcs]
/-- `extPendulumT3 t α₃` is a coordinate Poisson map for `extPendulumB`. -/
theorem isPoissonMap_extPendulumT3 (t α₃ : ℝ) :
    IsPoissonMap extPendulumB extPendulumB (extPendulumT3 t α₃) := by
  have hcs := Real.cos_sq_add_sin_sq (2 * α₃ * t)
  refine isPoissonMap_of_theta_conj (isPoissonMap_extPendulumT3_canon t α₃)
    (differentiable_extPendulumT3 t α₃) (funext fun y ↦ funext <| forall_fin_three rfl rfl ?_)
  simp only [Function.comp_apply, extPendulumThetaInv_two, extPendulumT3_zero_coord,
    extPendulumT3_one_coord, extPendulumT3_two_coord, extPendulumTheta_zero,
    extPendulumTheta_one, extPendulumTheta_two]
  linear_combination -((y 0) ^ 2 + (y 1) ^ 2) * hcs

/-- Exact Casimir conservation under `extPendulumT1`. -/
theorem extPendulumCasimir_T1 (t α₁ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumCasimir (extPendulumT1 t α₁ y) = extPendulumCasimir y := by
  simp only [extPendulumCasimir_apply, extPendulumT1_zero_coord, extPendulumT1_one_coord,
    extPendulumT1_two_coord]; ring
/-- Exact Casimir conservation under `extPendulumT2`. -/
theorem extPendulumCasimir_T2 (t α₂ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumCasimir (extPendulumT2 t α₂ y) = extPendulumCasimir y := by
  simp only [extPendulumCasimir_apply, extPendulumT2_zero_coord, extPendulumT2_one_coord,
    extPendulumT2_two_coord]; ring
/-- Exact Casimir conservation under `extPendulumT3`. -/
theorem extPendulumCasimir_T3 (t α₃ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumCasimir (extPendulumT3 t α₃ y) = extPendulumCasimir y := by
  have hcs := Real.cos_sq_add_sin_sq (2 * α₃ * t)
  simp only [extPendulumCasimir_apply, extPendulumT3_zero_coord, extPendulumT3_one_coord,
    extPendulumT3_two_coord]
  linear_combination -((y 0) ^ 2 + (y 1) ^ 2) * hcs

/-- Three-step LPNets composition $\mathbf{T}_3 \circ \mathbf{T}_2 \circ \mathbf{T}_1$. -/
noncomputable def extPendulumCompose (Δt : ℝ) (α y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  extPendulumT3 Δt (α 2) (extPendulumT2 Δt (α 1) (extPendulumT1 Δt (α 0) y))
@[simp, grind =] theorem extPendulumCompose_apply (Δt : ℝ) (α y : Fin 3 → ℝ) :
    extPendulumCompose Δt α y =
      extPendulumT3 Δt (α 2) (extPendulumT2 Δt (α 1) (extPendulumT1 Δt (α 0) y)) := by rfl
/-- `extPendulumCompose Δt α` is a coordinate Poisson map for `extPendulumB`. -/
theorem isPoissonMap_extPendulumCompose (Δt : ℝ) (α : Fin 3 → ℝ) :
    IsPoissonMap extPendulumB extPendulumB (extPendulumCompose Δt α) := by
  have hd2 : Differentiable ℝ (extPendulumT2 Δt (α 1)) := differentiable_pi.mpr <|
    forall_fin_three (by simp only [extPendulumT2_zero_coord]; fun_prop) (differentiable_apply 1)
      (by simp only [extPendulumT2_two_coord]; fun_prop)
  exact (isPoissonMap_extPendulumT3 Δt (α 2)).comp
    ((isPoissonMap_extPendulumT2 Δt (α 1)).comp (isPoissonMap_extPendulumT1 Δt (α 0)) hd2)
    (differentiable_extPendulumT3 Δt (α 2))
/-- Exact Casimir conservation under `extPendulumCompose`. -/
theorem extPendulumCasimir_compose (Δt : ℝ) (α y : Fin 3 → ℝ) :
    extPendulumCasimir (extPendulumCompose Δt α y) = extPendulumCasimir y := by
  rw [extPendulumCompose_apply, extPendulumCasimir_T3, extPendulumCasimir_T2,
    extPendulumCasimir_T1]

/-! ### Casimir Projection, Discrepancy Counterexamples, and Exact Snapshot Solvability -/

/-- Orthogonal projection of `α : Fin 3 → ℝ` perpendicular to `grad extPendulumCasimir y`. -/
noncomputable def extPendulumAlphaProj (y α : Fin 3 → ℝ) : Fin 3 → ℝ :=
  α - ((α ⬝ᵥ grad extPendulumCasimir y) /
    (grad extPendulumCasimir y ⬝ᵥ grad extPendulumCasimir y)) • grad extPendulumCasimir y
@[simp, grind =] theorem extPendulumAlphaProj_apply (y α : Fin 3 → ℝ) :
    extPendulumAlphaProj y α = α - ((α ⬝ᵥ grad extPendulumCasimir y) /
      (grad extPendulumCasimir y ⬝ᵥ grad extPendulumCasimir y)) • grad extPendulumCasimir y := by
  rfl
/-- Uniform lower bound $|\nabla C(y)|^2 \ge 1$ everywhere on $\mathbb{R}^3$. -/
theorem one_le_grad_extPendulumCasimir_dot_self (y : Fin 3 → ℝ) :
    1 ≤ grad extPendulumCasimir y ⬝ᵥ grad extPendulumCasimir y := by
  rw [grad_extPendulumCasimir, dotProduct, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
/-- Orthogonality `(extPendulumAlphaProj y α) ⬝ᵥ grad extPendulumCasimir y = 0`. -/
theorem extPendulumAlphaProj_dot_grad_casimir (y α : Fin 3 → ℝ) :
    extPendulumAlphaProj y α ⬝ᵥ grad extPendulumCasimir y = 0 := by
  have hne : grad extPendulumCasimir y ⬝ᵥ grad extPendulumCasimir y ≠ 0 := by
    linarith [one_le_grad_extPendulumCasimir_dot_self y]
  rw [extPendulumAlphaProj_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    div_mul_cancel₀ _ hne, sub_self]
/-- Projecting out $\nabla C(y)$ leaves `(extPendulumB y).mulVec α` unchanged. -/
theorem extPendulumB_mulVec_alphaProj (y α : Fin 3 → ℝ) :
    (extPendulumB y).mulVec (extPendulumAlphaProj y α) = (extPendulumB y).mulVec α := by
  rw [extPendulumAlphaProj_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
    extPendulumB_mulVec_grad_casimir, smul_zero, sub_zero]

/-- Counterexample to finite-step shift invariance of `extPendulumCompose` at $y = (0, 0, 0)$,
$\alpha = (1, 0, 0)$, $\Delta t = 1$, $k = \pi / 4$ (`(-1, 0, 1) ≠ (0, 1, 1)`). -/
theorem extPendulumCompose_add_smul_grad_casimir_ne :
    extPendulumCompose 1 (![1, 0, 0] + (Real.pi / 4) • grad extPendulumCasimir ![0, 0, 0])
        ![0, 0, 0] ≠
      extPendulumCompose 1 ![1, 0, 0] ![0, 0, 0] := by
  intro h; have h0 := congrFun h 0; rw [grad_extPendulumCasimir] at h0
  simp only [extPendulumCompose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    extPendulumT1_zero_coord, extPendulumT1_one_coord, extPendulumT2_zero_coord,
    extPendulumT2_one_coord, extPendulumT3_zero_coord, vec3_zero, vec3_one, vec3_two] at h0
  have hang : 2 * (0 + Real.pi / 4 * 1) * 1 = Real.pi / 2 := by ring
  have hang0 : 2 * (0 : ℝ) * 1 = 0 := by ring
  rw [hang, hang0, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] at h0
  norm_num at h0
/-- Infinitesimal invariance $\mathbb{B}(y)(\alpha + k \nabla C(y)) = \mathbb{B}(y)\alpha$. -/
theorem extPendulumB_mulVec_add_smul_grad_casimir (y α : Fin 3 → ℝ) (k : ℝ) :
    (extPendulumB y).mulVec (α + k • grad extPendulumCasimir y) = (extPendulumB y).mulVec α := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, extPendulumB_mulVec_grad_casimir, smul_zero,
    add_zero]
/-- Casimir gauge invariance $X_{H + k C} = X_H$ for differentiable $H$ under `extPendulumB`. -/
theorem noncanonicalHamiltonianVec_add_mul_casimir {H : (Fin 3 → ℝ) → ℝ} (hH : Differentiable ℝ H)
    (k : ℝ) : noncanonicalHamiltonianVec extPendulumB (fun z ↦ H z + k * extPendulumCasimir z) =
      noncanonicalHamiltonianVec extPendulumB H := by
  ext z i
  have hdC : DifferentiableAt ℝ (fun w ↦ k * extPendulumCasimir w) z := by
    rw [extPendulumCasimir_def]; fun_prop
  rw [noncanonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply,
    grad_add (hH z) hdC, grad_const_smul, extPendulumB_mulVec_add_smul_grad_casimir]

/-- Counterexample to the printed linear-in-$\Delta t$ third component after two substeps. -/
theorem extPendulumT2_T1_two_ne_printed :
    extPendulumT2 1 0 (extPendulumT1 1 1 ![0, 0, 0]) 2 ≠
      (![0, 0, 0] : Fin 3 → ℝ) 2 + ((1 : ℝ) - 0) * 1 + ((1 : ℝ) ^ 2 + 0 ^ 2) * 1 ^ 2 := by
  simp only [extPendulumT2_two_coord, extPendulumT1_two_coord, extPendulumT1_zero_coord,
    vec3_zero, vec3_two]; norm_num
/-- Exact two-step intermediate state $\mathbf{T}_2(\Delta t, \alpha_2, \mathbf{T}_1(\Delta t,
\alpha_1, y))$. -/
theorem extPendulumT2_extPendulumT1 (Δt α₁ α₂ : ℝ) (y : Fin 3 → ℝ) :
    extPendulumT2 Δt α₂ (extPendulumT1 Δt α₁ y) =
      ![y 0 - α₂ * Δt, y 1 + α₁ * Δt,
        y 2 + 2 * (α₁ * y 1 - α₂ * y 0) * Δt + (α₁ ^ 2 + α₂ ^ 2) * Δt ^ 2] :=
  eq_vec3 rfl rfl (by
    simp only [extPendulumT2_two_coord, extPendulumT1_two_coord, extPendulumT1_zero_coord]; ring)
/-- Matching $y_f$ in third coordinate and planar squared radius after two steps gives
$C(y_f) = C(y)$. -/
theorem extPendulumCasimir_eq_of_intermediate_compat {Δt α₁ α₂ : ℝ} {y yf : Fin 3 → ℝ}
    (h2 : extPendulumT2 Δt α₂ (extPendulumT1 Δt α₁ y) 2 = yf 2)
    (hr : (extPendulumT2 Δt α₂ (extPendulumT1 Δt α₁ y) 0) ^ 2 +
        (extPendulumT2 Δt α₂ (extPendulumT1 Δt α₁ y) 1) ^ 2 = yf 0 ^ 2 + yf 1 ^ 2) :
    extPendulumCasimir yf = extPendulumCasimir y := by
  have hcas : extPendulumCasimir (extPendulumT2 Δt α₂ (extPendulumT1 Δt α₁ y)) =
      extPendulumCasimir y := by rw [extPendulumCasimir_T2, extPendulumCasimir_T1]
  rw [extPendulumCasimir_apply] at hcas ⊢; linarith [h2, hr, hcas]

/-- Closed-form parameter tuple $\overline{\boldsymbol{\alpha}}(h, y, y_f)$ for $h \neq 0$. -/
noncomputable def extPendulumExactAlpha (h : ℝ) (y yf : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(3 / h) * (yf 1 - y 1), -(3 / h) * (yf 0 - y 0), 0]
@[simp, grind =] theorem extPendulumExactAlpha_zero (h : ℝ) (y yf : Fin 3 → ℝ) :
    extPendulumExactAlpha h y yf 0 = (3 / h) * (yf 1 - y 1) := by rfl
@[simp, grind =] theorem extPendulumExactAlpha_one (h : ℝ) (y yf : Fin 3 → ℝ) :
    extPendulumExactAlpha h y yf 1 = -(3 / h) * (yf 0 - y 0) := by rfl
@[simp, grind =] theorem extPendulumExactAlpha_two (h : ℝ) (y yf : Fin 3 → ℝ) :
    extPendulumExactAlpha h y yf 2 = 0 := by rfl
/-- For $h \neq 0$ and $C(y_f) = C(y)$, `extPendulumExactAlpha h y yf` maps `y` to `yf`. -/
theorem extPendulumCompose_exactAlpha {h : ℝ} (hh : h ≠ 0) {y yf : Fin 3 → ℝ}
    (hcas : extPendulumCasimir yf = extPendulumCasimir y) :
    extPendulumCompose (h / 3) (extPendulumExactAlpha h y yf) y = yf := by
  rw [extPendulumCompose_apply, extPendulumExactAlpha_two, extPendulumT3_zero_param,
    extPendulumExactAlpha_zero, extPendulumExactAlpha_one, extPendulumT2_extPendulumT1]
  have hyf2 : yf 2 = y 2 - y 0 ^ 2 - y 1 ^ 2 + yf 0 ^ 2 + yf 1 ^ 2 := by
    simp only [extPendulumCasimir_apply] at hcas; linarith
  refine funext <| forall_fin_three ?_ ?_ ?_
  · rw [vec3_zero]; field_simp [hh]; ring
  · rw [vec3_one]; field_simp [hh]; ring
  · rw [vec3_two, hyf2]; field_simp [hh]; ring
/-- For $h \neq 0$, `∃ α, extPendulumCompose (h / 3) α y = yf` iff $C(y_f) = C(y)$. -/
theorem exists_extPendulumCompose_eq_iff {h : ℝ} (hh : h ≠ 0) (y yf : Fin 3 → ℝ) :
    (∃ α : Fin 3 → ℝ, extPendulumCompose (h / 3) α y = yf) ↔
      extPendulumCasimir yf = extPendulumCasimir y :=
  ⟨fun ⟨α, hα⟩ ↦ by rw [← hα, extPendulumCasimir_compose],
    fun hcas ↦ ⟨extPendulumExactAlpha h y yf, extPendulumCompose_exactAlpha hh hcas⟩⟩

end Papers.arxiv_2308_15349
