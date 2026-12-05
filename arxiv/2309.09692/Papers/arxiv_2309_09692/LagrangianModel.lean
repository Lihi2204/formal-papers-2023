module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomi Saleva, Jukka Tuomela, "A Method for
   Finding Exact Solutions to the 2D and 3D Euler-Boussinesq Equations in Lagrangian
   Coordinates", arXiv:2309.09692, https://arxiv.org/abs/2309.09692v1, DOI:
   https://doi.org/10.1007/s00021-023-00835-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2309_09692.Defs

/-!
# Section 2: Lagrangian Euler--Boussinesq Model, Cauchy Invariants, and Separation of Variables

This module formalizes Section 2.2 and Section 2.3 of Tomi Saleva and Jukka Tuomela, *A Method for
Finding Exact Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates*
(`arXiv:2309.09692v1`), including:

1. Explicit Eulerian velocity recovery $u(x, t) = A'(t) A(t)^{-1} x$ and divergence-trace identity
   for linear Lagrangian flows $\varphi(z, t) = A(t) z$ (`main.tex:207-222`, Eq. (2.5)).
2. The algebraic Boussinesq vorticity reductions from Eq. (2.8) to Eq. (2.9) and the standard
   Boussinesq scaling (Eq. (2.7)), together with the density recovery formulas (the direct
   spatial-curl derivations from Eqs. (2.6b) and (2.7) are proved in `MomentumCurl.lean`).
3. Time differentiation of the 2D and 3D Cauchy invariants $h$ (Eqs. (2.10)--(2.11)) and
   Theorem 2.1 (`\label{yleinen}`, `main.tex:257-260`).
4. The 2D and 3D Cauchy--Binet determinant expansions for separated flows $\varphi(z, t) = A(t)v(z)$
   (`main.tex:268-279`, Eq. (2.12)).
5. The 2D and 3D separated Cauchy invariant expansions (`main.tex:280-294`, Eq. (2.13)).
6. Lemma 2.2 (`\label{properties}`, `main.tex:297-307`): spatial diffeomorphism invariance, linear
   basis change $H \in \mathrm{GL}_m(\mathbb{R})$ on separated factors, 3D vertical-axis rotation
   invariance, and the non-invariance of 2D solutions under nontrivial 2D rotations.

## Source correspondence

* `main.tex:190-260` (Section 2.2, Eqs. (2.4)--(2.11), Theorem 2.1 `\label{yleinen}`).
* `main.tex:266-307` (Section 2.3, Eqs. (2.12)--(2.13), Lemma 2.2 `\label{properties}`).
-/

public section

namespace Papers.arxiv_2309_09692

open Matrix BigOperators

/-! ### Section 2.2: Logarithmic density gradient and Eulerian velocity recovery -/

private lemma partialDeriv_const_mul_log {n : ℕ} (i : Fin n) (g : ℝ) {f : (Fin n → ℝ) → ℝ}
    {z : Fin n → ℝ} (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    partialDeriv i (fun w ↦ g * Real.log (f w)) z = (g / f z) * partialDeriv i f z := by
  rw [partialDeriv_const_mul i g (hf.log hfz), partialDeriv_def, partialDeriv_def]
  rw [(hf.hasFDerivAt.log hfz).fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- If $\rho(w) = g \ln \hat{\rho}(w)$ with $\hat{\rho}$ differentiable at $z$ and
$\hat{\rho}(z) \ne 0$, then $\nabla \rho(z) = (g / \hat{\rho}(z)) \nabla \hat{\rho}(z)$
(Section 2.2, `main.tex:234-239`). -/
theorem spatialGrad_const_mul_log {n : ℕ} (g : ℝ) {ρHat : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hρ : DifferentiableAt ℝ ρHat z) (hρz : ρHat z ≠ 0) :
    spatialGrad (fun w ↦ g * Real.log (ρHat w)) z = (g / ρHat z) • spatialGrad ρHat z := by
  ext i
  rw [spatialGrad_apply, Pi.smul_apply, spatialGrad_apply, smul_eq_mul,
    partialDeriv_const_mul_log i g hρ hρz]

/-- For a linear Lagrangian flow $\varphi(z, t) = A(t) z$ with invertible square matrix $A(t)$,
the Eulerian velocity field $u(x, t) = A'(t) A(t)^{-1} x$ satisfies Eq. (2.5),
$\frac{\partial \varphi}{\partial t}(z, t) = u(\varphi(z, t), t)$ (`main.tex:207-222`). -/
theorem linksEulerianVelocity_linearFlow {n : ℕ} (D : Set (Fin n → ℝ))
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t i j, DifferentiableAt ℝ (fun s ↦ A s i j) t)
    (hdet : ∀ t, IsUnit (A t).det) :
    LinksEulerianVelocity D (fun z t ↦ (A t).mulVec z)
      (fun x t ↦ (matrixTimeDeriv A t * (A t)⁻¹).mulVec x) := by
  rw [linksEulerianVelocity_iff]
  intro z _ t
  have hflow : (fun w s ↦ (A s).mulVec w) = separatedFlow A id := by
    ext w s i
    rw [separatedFlow_def, id]
  rw [hflow, timeDerivVec_separatedFlow A id z t (hA t), id]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul (A t) (hdet t),
    Matrix.mul_one]

/-- The spatial divergence of a linear vector field $x \mapsto B x$ on $\mathbb{R}^n$ equals the
matrix trace $\mathrm{tr}(B)$. -/
theorem spatialDiv_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    spatialDiv (fun y ↦ B.mulVec y) x = B.trace := by
  rw [spatialDiv_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ B i j * y j) x :=
    fun j _ ↦ differentiableAt_const (B i j) |>.mul (differentiableAt_pi.mp differentiableAt_id j)
  change partialDeriv i (fun y ↦ ∑ j : Fin n, B i j * y j) x = B i i
  rw [partialDeriv_sum Finset.univ i hdiff]
  have hterm : ∀ j : Fin n,
      partialDeriv i (fun y : Fin n → ℝ ↦ B i j * y j) x = if j = i then B i i else 0 := by
    intro j
    rw [partialDeriv_const_mul i (B i j) (differentiableAt_pi.mp differentiableAt_id j),
      partialDeriv_id_apply]
    split_ifs with hji
    · subst hji; ring
    · ring
  simp [hterm]

/-- For the Eulerian velocity field $u(x, t) = A'(t) A(t)^{-1} x$ associated with the linear
Lagrangian flow $\varphi(z, t) = A(t) z$, the incompressibility condition $\nabla \cdot u = 0$
holds at time $t$ if and only if $\mathrm{tr}(A'(t) A(t)^{-1}) = 0$ (`main.tex:193-222`). -/
theorem spatialDiv_linearEulerianVelocity_eq_zero_iff {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    spatialDiv (fun y ↦ (matrixTimeDeriv A t * (A t)⁻¹).mulVec y) x = 0 ↔
      (matrixTimeDeriv A t * (A t)⁻¹).trace = 0 := by
  rw [spatialDiv_mulVec]

/-! ### Section 2.2: Curl derivation of the Boussinesq vorticity equations and density recovery -/

/-- Multiplying the transposed spatial Jacobian matrix $d\psi(z)^T$ by the $k$-th standard basis
vector $e_k$ extracts the spatial gradient $\nabla \psi_k(z)$ of the $k$-th component. -/
theorem transpose_jacobianMatrix_mulVec_stdBasisVec {n m : ℕ}
    (ψ : (Fin n → ℝ) → (Fin m → ℝ)) (k : Fin m) (z : Fin n → ℝ) :
    (jacobianMatrix ψ z)ᵀ.mulVec (stdBasisVec m k) = spatialGrad (fun w ↦ ψ w k) z := by
  ext j
  simp [Matrix.mulVec, dotProduct, stdBasisVec_apply]

/-- Left-hand side of Eq. (2.8) (`\label{newton}`, `main.tex:231`): the 3D spatial curl of the
heterogeneous Lagrangian momentum equation Eq. (2.6b),
$\nabla \hat{\rho} \times (d\varphi^T \varphi'') +
\hat{\rho} \left(\sum_{i=1}^3 \nabla \varphi_i'' \times \nabla \varphi_i\right) +
g \nabla \hat{\rho} \times \nabla \varphi_3$. -/
noncomputable def lagrangianMomentumCurlLHS3D (g : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρHat : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  crossProduct (spatialGrad ρHat z)
      ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec (timeDeriv2Vec φ z t)) +
    ρHat z • (∑ i : Fin 3, crossProduct
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
        (spatialGrad (fun w ↦ φ w t i) z)) +
    g • crossProduct (spatialGrad ρHat z) (spatialGrad (fun w ↦ φ w t 2) z)

lemma lagrangianMomentumCurlLHS3D_def (g : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρHat : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) :
    lagrangianMomentumCurlLHS3D g φ ρHat z t =
      crossProduct (spatialGrad ρHat z)
          ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec (timeDeriv2Vec φ z t)) +
        ρHat z • (∑ i : Fin 3, crossProduct
            (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
            (spatialGrad (fun w ↦ φ w t i) z)) +
        g • crossProduct (spatialGrad ρHat z) (spatialGrad (fun w ↦ φ w t 2) z) := by
  rfl

/-- Exact algebraic decomposition relating Eq. (2.8) and Eq. (2.9) under the logarithmic scaled
density $\rho = g \ln \hat{\rho}$
(`main.tex:231-239`). -/
theorem lagrangianMomentumCurlLHS3D_eq_add_smul_vorticityLHS3D (g : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) {ρHat : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ} (t : ℝ)
    (hρ : DifferentiableAt ℝ ρHat z) (hρz : ρHat z ≠ 0) :
    lagrangianMomentumCurlLHS3D g φ ρHat z t =
      crossProduct (spatialGrad ρHat z)
          ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec (timeDeriv2Vec φ z t)) +
        ρHat z • vorticityLHS3D φ (fun w ↦ g * Real.log (ρHat w)) z t := by
  rw [lagrangianMomentumCurlLHS3D_def, vorticityLHS3D_def,
    spatialGrad_const_mul_log g hρ hρz]
  ext r
  simp only [Pi.add_apply, Pi.smul_apply, LinearMap.map_smul₂, smul_eq_mul]
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ g hρz, add_assoc]

/-- Derivation of Eq. (2.9) from Eq. (2.8) (`\label{newton}`,
`main.tex:231-239`): when Eq. (2.8) holds, $\nabla \hat{\rho} \times (d\varphi^T \varphi'') = 0$,
$\hat{\rho}(z) \ne 0$, and $\rho = g \ln \hat{\rho}$, the 3D Boussinesq vorticity equation
`vorticityLHS3D φ ρ z t = 0` holds. -/
theorem vorticityLHS3D_eq_zero_of_lagrangianMomentumCurl (g : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) {ρHat : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ} (t : ℝ)
    (hρ : DifferentiableAt ℝ ρHat z) (hρz : ρHat z ≠ 0)
    (hcurl : lagrangianMomentumCurlLHS3D g φ ρHat z t = 0)
    (happrox :
      crossProduct (spatialGrad ρHat z)
        ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec (timeDeriv2Vec φ z t)) = 0) :
    vorticityLHS3D φ (fun w ↦ g * Real.log (ρHat w)) z t = 0 := by
  have h1 := lagrangianMomentumCurlLHS3D_eq_add_smul_vorticityLHS3D g φ t hρ hρz
  rw [hcurl, happrox, zero_add] at h1
  ext r; have hr := congr_fun h1.symm r
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hr
  exact hr.resolve_left hρz

/-- Standard Boussinesq approximation reduction in 3D (`main.tex:226-240`, Eq. (2.7)
`\label{newton2}`): with $\rho(w) = g \hat{\rho}(w) / \overline{\rho}$ and
$\overline{\rho} \ne 0$, scaling `vorticityLHS3D φ ρ z t` by $\overline{\rho}$ gives the curl of
Eq. (2.7). -/
theorem standardBoussinesq_vorticityLHS3D (ρBar g : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) {ρHat : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ} (t : ℝ)
    (hρBar : ρBar ≠ 0) (hρ : DifferentiableAt ℝ ρHat z) :
    ρBar • vorticityLHS3D φ (fun w ↦ g * ρHat w / ρBar) z t =
      ρBar • (∑ i : Fin 3, crossProduct
          (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z)) +
        g • crossProduct (spatialGrad ρHat z) (spatialGrad (fun w ↦ φ w t 2) z) := by
  have hgrad : spatialGrad (fun w ↦ g * ρHat w / ρBar) z = (g / ρBar) • spatialGrad ρHat z := by
    have hfun : (fun w ↦ g * ρHat w / ρBar) = (fun w ↦ (g / ρBar) * ρHat w) := by ext w; ring
    rw [hfun, spatialGrad_const_mul (g / ρBar) hρ]
  rw [vorticityLHS3D_def, hgrad, smul_add]
  ext r; simp only [Pi.add_apply, Pi.smul_apply, LinearMap.map_smul₂, smul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ g hρBar]

/-- Standard Boussinesq approximation reduction in 2D (`main.tex:226-240`, Eq. (2.7)
`\label{newton2}`): with $\rho(w) = g \hat{\rho}(w) / \overline{\rho}$ and
$\overline{\rho} \ne 0$, scaling `vorticityLHS2D φ ρ z t` by $\overline{\rho}$ gives the 2D curl
of Eq. (2.7). -/
theorem standardBoussinesq_vorticityLHS2D (ρBar g : ℝ)
    (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) {ρHat : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ} (t : ℝ)
    (hρBar : ρBar ≠ 0) (hρ : DifferentiableAt ℝ ρHat z) :
    ρBar * vorticityLHS2D φ (fun w ↦ g * ρHat w / ρBar) z t =
      ρBar * (∑ i : Fin 2, det2Vec
          (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z)) +
        g * det2Vec (spatialGrad ρHat z) (spatialGrad (fun w ↦ φ w t 1) z) := by
  have hgrad : spatialGrad (fun w ↦ g * ρHat w / ρBar) z = (g / ρBar) • spatialGrad ρHat z := by
    have hfun : (fun w ↦ g * ρHat w / ρBar) = (fun w ↦ (g / ρBar) * ρHat w) := by ext w; ring
    rw [hfun, spatialGrad_const_mul (g / ρBar) hρ]
  rw [vorticityLHS2D_def, hgrad]
  simp only [det2Vec_def, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (spatialGrad ρHat z 0 * spatialGrad (fun w ↦ φ w t 1) z 1 -
      spatialGrad ρHat z 1 * spatialGrad (fun w ↦ φ w t 1) z 0) * mul_div_cancel₀ g hρBar

/-- Density recovery formula in the standard Boussinesq model (`main.tex:240`): when $g \ne 0$ and
$\overline{\rho} \ne 0$, $\rho = g \hat{\rho} / \overline{\rho}$ if and only if
$\hat{\rho} = \overline{\rho} \rho / g$. -/
theorem recoverDensity_standardBoussinesq {ρ ρHat ρBar g : ℝ} (hg : g ≠ 0) (hρBar : ρBar ≠ 0) :
    ρ = g * ρHat / ρBar ↔ ρHat = ρBar * ρ / g := by
  constructor <;> intro h <;> { rw [h]; field_simp }

/-- Density recovery formula in the logarithmic Boussinesq model (`main.tex:240`): when $g \ne 0$
and $\hat{\rho} > 0$, $\rho = g \ln \hat{\rho}$ if and only if $\hat{\rho} = \exp(\rho / g)$. -/
theorem recoverDensity_logBoussinesq {ρ ρHat g : ℝ} (hg : g ≠ 0) (hρHat : 0 < ρHat) :
    ρ = g * Real.log ρHat ↔ ρHat = Real.exp (ρ / g) := by
  constructor
  · intro h
    have hdiv : ρ / g = Real.log ρHat := by rw [h, mul_div_cancel_left₀ _ hg]
    rw [hdiv, Real.exp_log hρHat]
  · intro h; rw [h, Real.log_exp, mul_div_cancel₀ _ hg]

/-! ### Section 2.2: Time derivative of Cauchy invariants and Theorem 2.1 -/

private lemma crossProduct_zero (u w : Fin 3 → ℝ) :
    crossProduct u w 0 = u 1 * w 2 - u 2 * w 1 := rfl

private lemma crossProduct_one (u w : Fin 3 → ℝ) :
    crossProduct u w 1 = u 2 * w 0 - u 0 * w 2 := rfl

private lemma crossProduct_two (u w : Fin 3 → ℝ) :
    crossProduct u w 2 = u 0 * w 1 - u 1 * w 0 := rfl

private lemma det3Vec_expand (u w r : Fin 3 → ℝ) :
    det3Vec u w r =
      (u 1 * w 2 - u 2 * w 1) * r 0 + (u 2 * w 0 - u 0 * w 2) * r 1 +
        (u 0 * w 1 - u 1 * w 0) * r 2 := by
  rw [det3Vec_def]
  simp [dotProduct, Fin.sum_univ_three, crossProduct_zero, crossProduct_one, crossProduct_two]

/-- Product rule for the 2D vector determinant $\det(u(s), w(s))$ with respect to time $s$. -/
theorem hasDerivAt_det2Vec {u w : ℝ → (Fin 2 → ℝ)} {u' w' : Fin 2 → ℝ} {t : ℝ}
    (hu : ∀ j : Fin 2, HasDerivAt (fun s ↦ u s j) (u' j) t)
    (hw : ∀ j : Fin 2, HasDerivAt (fun s ↦ w s j) (w' j) t) :
    HasDerivAt (fun s ↦ det2Vec (u s) (w s)) (det2Vec u' (w t) + det2Vec (u t) w') t := by
  have h : HasDerivAt (fun s ↦ det2Vec (u s) (w s))
      ((u' 0 * w t 1 + u t 0 * w' 1) - (u' 1 * w t 0 + u t 1 * w' 0)) t := by
    simp only [det2Vec_def]; exact ((hu 0).mul (hw 1)).sub ((hu 1).mul (hw 0))
  convert h using 1; simp only [det2Vec_def]; ring

private lemma vec3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Product rule for the $r$-th component of the 3D cross product $u(s) \times w(s)$ with respect
to time $s$. -/
theorem hasDerivAt_crossProduct_apply {u w : ℝ → (Fin 3 → ℝ)} {u' w' : Fin 3 → ℝ} {t : ℝ}
    (hu : ∀ j : Fin 3, HasDerivAt (fun s ↦ u s j) (u' j) t)
    (hw : ∀ j : Fin 3, HasDerivAt (fun s ↦ w s j) (w' j) t) (r : Fin 3) :
    HasDerivAt (fun s ↦ crossProduct (u s) (w s) r)
      (crossProduct u' (w t) r + crossProduct (u t) w' r) t := by
  have h0 : HasDerivAt (fun s ↦ crossProduct (u s) (w s) 0)
      (crossProduct u' (w t) 0 + crossProduct (u t) w' 0) t := by
    simp only [crossProduct_zero]
    convert ((hu 1).mul (hw 2)).sub ((hu 2).mul (hw 1)) using 1; ring
  have h1 : HasDerivAt (fun s ↦ crossProduct (u s) (w s) 1)
      (crossProduct u' (w t) 1 + crossProduct (u t) w' 1) t := by
    simp only [crossProduct_one]
    convert ((hu 2).mul (hw 0)).sub ((hu 0).mul (hw 2)) using 1; ring
  have h2 : HasDerivAt (fun s ↦ crossProduct (u s) (w s) 2)
      (crossProduct u' (w t) 2 + crossProduct (u t) w' 2) t := by
    simp only [crossProduct_two]
    convert ((hu 0).mul (hw 1)).sub ((hu 1).mul (hw 0)) using 1; ring
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

/-- The time derivative of the 2D Cauchy invariant `cauchyInvariant2D φ ρ Φ₂ z s` at time $t$
(Eq. (2.11)) equals `vorticityLHS2D φ ρ z t` (`main.tex:251-255`). -/
theorem hasDerivAt_cauchyInvariant2D (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ) (Φ₂ : (Fin 2 → ℝ) → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hφ : ∀ i j : Fin 2, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ φ w s i) z j)
      (spatialGrad (fun w ↦ timeDerivVec φ w t i) z j) t)
    (hφ' : ∀ i j : Fin 2, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ timeDerivVec φ w s i) z j)
      (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z j) t)
    (hΦ₂ : ∀ j : Fin 2, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ Φ₂ w s) z j)
      (spatialGrad (fun w ↦ φ w t 1) z j) t) :
    HasDerivAt (fun s ↦ cauchyInvariant2D φ ρ Φ₂ z s) (vorticityLHS2D φ ρ z t) t := by
  have hterm : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ det2Vec (spatialGrad (fun w ↦ timeDerivVec φ w s i) z)
        (spatialGrad (fun w ↦ φ w s i) z))
        (det2Vec (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z)) t := fun i ↦ by
    have hd := hasDerivAt_det2Vec (hφ' i) (hφ i)
    rw [det2Vec_self, add_zero] at hd; exact hd
  have hbuoy : HasDerivAt
      (fun s ↦ det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ Φ₂ w s) z))
      (det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ φ w t 1) z)) t := by
    have hd := hasDerivAt_det2Vec (fun j ↦ hasDerivAt_const t (spatialGrad ρ z j)) hΦ₂
    have hzero : det2Vec (fun _ : Fin 2 ↦ (0 : ℝ)) (spatialGrad (fun w ↦ Φ₂ w t) z) = 0 := by
      simp [det2Vec_def]
    rw [hzero, zero_add] at hd; exact hd
  simp only [cauchyInvariant2D_def, vorticityLHS2D_def, Fin.sum_univ_two]
  exact ((hterm 0).add (hterm 1)).add hbuoy

/-- Time derivative formula $\frac{d}{dt} h(z, t) = \mathrm{vorticityLHS2D}(\varphi, \rho, z, t)$
for the 2D Cauchy invariant (Eq. (2.11)). -/
theorem deriv_cauchyInvariant2D (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ) (Φ₂ : (Fin 2 → ℝ) → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hφ : ∀ i j : Fin 2, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ φ w s i) z j)
      (spatialGrad (fun w ↦ timeDerivVec φ w t i) z j) t)
    (hφ' : ∀ i j : Fin 2, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ timeDerivVec φ w s i) z j)
      (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z j) t)
    (hΦ₂ : ∀ j : Fin 2, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ Φ₂ w s) z j)
      (spatialGrad (fun w ↦ φ w t 1) z j) t) :
    deriv (fun s ↦ cauchyInvariant2D φ ρ Φ₂ z s) t = vorticityLHS2D φ ρ z t :=
  (hasDerivAt_cauchyInvariant2D φ ρ Φ₂ z t hφ hφ' hΦ₂).deriv

/-- Time derivative formula $\frac{d}{dt} h(z, t) = \mathrm{vorticityLHS3D}(\varphi, \rho, z, t)$
for the 3D vector Cauchy invariant (Eq. (2.10), `main.tex:242-247`). -/
theorem timeDerivVec_cauchyInvariant3D (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρ : (Fin 3 → ℝ) → ℝ) (Φ₃ : (Fin 3 → ℝ) → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ : ∀ i j : Fin 3, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ φ w s i) z j)
      (spatialGrad (fun w ↦ timeDerivVec φ w t i) z j) t)
    (hφ' : ∀ i j : Fin 3, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ timeDerivVec φ w s i) z j)
      (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z j) t)
    (hΦ₃ : ∀ j : Fin 3, HasDerivAt (fun s ↦ spatialGrad (fun w ↦ Φ₃ w s) z j)
      (spatialGrad (fun w ↦ φ w t 2) z j) t) :
    timeDerivVec (cauchyInvariant3D φ ρ Φ₃) z t = vorticityLHS3D φ ρ z t := by
  ext r; rw [timeDerivVec_apply]
  have hterm : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ crossProduct (spatialGrad (fun w ↦ timeDerivVec φ w s i) z)
        (spatialGrad (fun w ↦ φ w s i) z) r)
        (crossProduct (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
          (spatialGrad (fun w ↦ φ w t i) z) r) t := fun i ↦ by
    have hd := hasDerivAt_crossProduct_apply (hφ' i) (hφ i) r
    rw [cross_self, Pi.zero_apply, add_zero] at hd; exact hd
  have hbuoy : HasDerivAt
      (fun s ↦ crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ Φ₃ w s) z) r)
      (crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ φ w t 2) z) r) t := by
    have hd := hasDerivAt_crossProduct_apply
      (fun j ↦ hasDerivAt_const t (spatialGrad ρ z j)) hΦ₃ r
    have hzero : crossProduct (fun _ : Fin 3 ↦ (0 : ℝ))
        (spatialGrad (fun w ↦ Φ₃ w t) z) r = 0 := by
      change crossProduct (0 : Fin 3 → ℝ) (spatialGrad (fun w ↦ Φ₃ w t) z) r = 0
      rw [LinearMap.map_zero₂]; rfl
    rw [hzero, zero_add] at hd; exact hd
  have htot : HasDerivAt (fun s ↦ cauchyInvariant3D φ ρ Φ₃ z s r)
      (vorticityLHS3D φ ρ z t r) t := by
    simp only [cauchyInvariant3D_def, vorticityLHS3D_def, Pi.add_apply, Fin.sum_univ_three]
    exact (((hterm 0).add (hterm 1)).add (hterm 2)).add hbuoy
  exact htot.deriv

/-- A spatially indexed real function $F : \mathbb{R}^n \to \mathbb{R} \to \mathbb{R}$ that is
differentiable in time on $D$ is independent of time on $D$ if and only if its time derivative
vanishes everywhere on $D \times \mathbb{R}$. -/
theorem isTimeIndependent_iff_deriv_eq_zero {n : ℕ} (D : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → ℝ → ℝ) (hdiff : ∀ z ∈ D, Differentiable ℝ (fun s ↦ F z s)) :
    IsTimeIndependent D F ↔ ∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ F z s) t = 0 := by
  rw [isTimeIndependent_iff]
  constructor
  · intro hconst z hz t
    have hfun : (fun s ↦ F z s) = fun _ ↦ F z 0 := by ext s; exact hconst z hz s 0
    rw [hfun, deriv_const]
  · intro hderiv z hz t₁ t₂
    exact is_const_of_deriv_eq_zero (hdiff z hz) (hderiv z hz) t₁ t₂

/-- A spatially indexed vector function $F : \mathbb{R}^n \to \mathbb{R} \to \mathbb{R}^k$ that is
componentwise differentiable in time on $D$ is independent of time on $D$ if and only if
`timeDerivVec F z t = 0` everywhere on $D \times \mathbb{R}$. -/
theorem isTimeIndependent_vec_iff_timeDerivVec_eq_zero {n k : ℕ} (D : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → ℝ → (Fin k → ℝ))
    (hdiff : ∀ z ∈ D, ∀ i : Fin k, Differentiable ℝ (fun s ↦ F z s i)) :
    IsTimeIndependent D F ↔ ∀ z ∈ D, ∀ t : ℝ, timeDerivVec F z t = 0 := by
  rw [isTimeIndependent_iff]
  constructor
  · intro hconst z hz t
    ext i; rw [timeDerivVec_apply, Pi.zero_apply]
    have hfun : (fun s ↦ F z s i) = fun _ ↦ F z 0 i := by
      ext s; exact congr_fun (hconst z hz s 0) i
    rw [hfun, deriv_const]
  · intro hderiv z hz t₁ t₂
    ext i
    exact is_const_of_deriv_eq_zero (hdiff z hz i)
      (fun t ↦ by simpa [timeDerivVec_apply] using congr_fun (hderiv z hz t) i) t₁ t₂

/-- **Theorem 2.1 (`\label{yleinen}`, 2D differential form, `main.tex:257-260`)**: for a
time-independent scalar field $\rho_0 : \mathbb{R}^2 \to \mathbb{R}$ and a time antiderivative
$\Phi_2$ of $\varphi_2$, the pair $(\varphi, (z, t) \mapsto \rho_0(z))$ is a solution to the 2D
Euler--Boussinesq equations on $D$ if and only if $\det(d\varphi) \ne 0$ and the time derivatives
of $\det(d\varphi)$ and the 2D Cauchy invariant $h$ vanish everywhere on $D \times \mathbb{R}$. -/
theorem isEulerBoussinesqSolution2D_iff_cauchyInvariant_timeDeriv_zero
    (D : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρ₀ : (Fin 2 → ℝ) → ℝ) (Φ₂ : (Fin 2 → ℝ) → ℝ → ℝ)
    (hφ : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ φ w s i) z j)
        (spatialGrad (fun w ↦ timeDerivVec φ w t i) z j) t)
    (hφ' : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ timeDerivVec φ w s i) z j)
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z j) t)
    (hΦ₂ : ∀ z ∈ D, ∀ t : ℝ, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ Φ₂ w s) z j)
        (spatialGrad (fun w ↦ φ w t 1) z j) t) :
    IsEulerBoussinesqSolution2D D φ (fun z _ ↦ ρ₀ z) ↔
      (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det) t = 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ cauchyInvariant2D φ ρ₀ Φ₂ z s) t = 0) := by
  rw [isEulerBoussinesqSolution2D_iff]
  constructor
  · rintro ⟨hdet, hdet', _, hvort⟩
    refine ⟨hdet, hdet', fun z hz t ↦ ?_⟩
    rw [deriv_cauchyInvariant2D φ ρ₀ Φ₂ z t (hφ z hz t) (hφ' z hz t) (hΦ₂ z hz t)]
    exact hvort z hz t
  · rintro ⟨hdet, hdet', hcauchy⟩
    refine ⟨hdet, hdet', fun _ _ _ ↦ deriv_const _ _, fun z hz t ↦ ?_⟩
    rw [← deriv_cauchyInvariant2D φ ρ₀ Φ₂ z t (hφ z hz t) (hφ' z hz t) (hΦ₂ z hz t)]
    exact hcauchy z hz t

/-- **Theorem 2.1 (`\label{yleinen}`, 2D time-independence form, `main.tex:257-260`)**: on an open
domain $D \subseteq \mathbb{R}^2$, under time differentiability on $D \times \mathbb{R}$, a pair
$(\varphi, \rho)$ solves the 2D Euler--Boussinesq equations on $D$ if and only if
$\det(d\varphi) \ne 0$ everywhere and $\det(d\varphi)$, $\rho$, and the 2D Cauchy invariant $h$
(Eq. (2.11)) are independent of time on $D$. -/
theorem theorem_2_1_2D (D : Set (Fin 2 → ℝ)) (hD : IsOpen D)
    (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ → ℝ)
    (Φ₂ : (Fin 2 → ℝ) → ℝ → ℝ)
    (hdetDiff : ∀ z ∈ D, Differentiable ℝ (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det))
    (hρDiff : ∀ z ∈ D, Differentiable ℝ (fun s ↦ ρ z s))
    (hφ : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ φ w s i) z j)
        (spatialGrad (fun w ↦ timeDerivVec φ w t i) z j) t)
    (hφ' : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ timeDerivVec φ w s i) z j)
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z j) t)
    (hΦ₂ : ∀ z ∈ D, ∀ t : ℝ, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ Φ₂ w s) z j)
        (spatialGrad (fun w ↦ φ w t 1) z j) t) :
    IsEulerBoussinesqSolution2D D φ ρ ↔
      (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
        IsTimeIndependent D (fun z t ↦ (jacobianMatrix (fun w ↦ φ w t) z).det) ∧
        IsTimeIndependent D ρ ∧
        IsTimeIndependent D (fun z t ↦ cauchyInvariant2D φ (fun w ↦ ρ w t) Φ₂ z t) := by
  have hgrad_eq : IsTimeIndependent D ρ →
      ∀ z ∈ D, ∀ t : ℝ, spatialGrad (fun w ↦ ρ w t) z = spatialGrad (fun w ↦ ρ w 0) z := by
    intro hρ z hz t
    have hev : (fun w ↦ ρ w t) =ᶠ[nhds z] (fun w ↦ ρ w 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨D, hD.mem_nhds hz, fun w hw ↦ (isTimeIndependent_iff D ρ).mp hρ w hw t 0⟩
    ext i
    rw [spatialGrad_apply, spatialGrad_apply, partialDeriv_def, partialDeriv_def, hev.fderiv_eq]
  have hcauchyDiff : ∀ z ∈ D,
      Differentiable ℝ (fun s ↦ cauchyInvariant2D φ (fun w ↦ ρ w 0) Φ₂ z s) :=
    fun z hz t ↦ (hasDerivAt_cauchyInvariant2D φ (fun w ↦ ρ w 0) Φ₂ z t
      (hφ z hz t) (hφ' z hz t) (hΦ₂ z hz t)).differentiableAt
  rw [isEulerBoussinesqSolution2D_iff,
    isTimeIndependent_iff_deriv_eq_zero D _ hdetDiff,
    isTimeIndependent_iff_deriv_eq_zero D ρ hρDiff]
  constructor
  · rintro ⟨hdet, hdet', hρ', hvort⟩
    have hρind : IsTimeIndependent D ρ :=
      (isTimeIndependent_iff_deriv_eq_zero D ρ hρDiff).mpr hρ'
    refine ⟨hdet, hdet', hρ', ?_⟩
    have hc0 : IsTimeIndependent D (cauchyInvariant2D φ (fun w ↦ ρ w 0) Φ₂) := by
      rw [isTimeIndependent_iff_deriv_eq_zero D _ hcauchyDiff]
      intro z hz t
      rw [deriv_cauchyInvariant2D φ (fun w ↦ ρ w 0) Φ₂ z t (hφ z hz t) (hφ' z hz t) (hΦ₂ z hz t),
        vorticityLHS2D_def, ← hgrad_eq hρind z hz t, ← vorticityLHS2D_def]
      exact hvort z hz t
    rw [isTimeIndependent_iff]
    intro z hz t₁ t₂
    rw [cauchyInvariant2D_def, cauchyInvariant2D_def,
      hgrad_eq hρind z hz t₁, hgrad_eq hρind z hz t₂,
      ← cauchyInvariant2D_def, ← cauchyInvariant2D_def]
    exact (isTimeIndependent_iff D _).mp hc0 z hz t₁ t₂
  · rintro ⟨hdet, hdet', hρ', hcauchy⟩
    have hρind : IsTimeIndependent D ρ :=
      (isTimeIndependent_iff_deriv_eq_zero D ρ hρDiff).mpr hρ'
    refine ⟨hdet, hdet', hρ', fun z hz t ↦ ?_⟩
    have hc0 : IsTimeIndependent D (cauchyInvariant2D φ (fun w ↦ ρ w 0) Φ₂) := by
      rw [isTimeIndependent_iff]
      intro w hw t₁ t₂
      have h := (isTimeIndependent_iff D _).mp hcauchy w hw t₁ t₂
      rw [cauchyInvariant2D_def, cauchyInvariant2D_def,
        hgrad_eq hρind w hw t₁, hgrad_eq hρind w hw t₂,
        ← cauchyInvariant2D_def, ← cauchyInvariant2D_def] at h
      exact h
    have hderiv0 := (isTimeIndependent_iff_deriv_eq_zero D _ hcauchyDiff).mp hc0 z hz t
    rw [deriv_cauchyInvariant2D φ (fun w ↦ ρ w 0) Φ₂ z t (hφ z hz t) (hφ' z hz t) (hΦ₂ z hz t)]
      at hderiv0
    rw [vorticityLHS2D_def, hgrad_eq hρind z hz t, ← vorticityLHS2D_def]
    exact hderiv0

/-- **Theorem 2.1 (`\label{yleinen}`, 3D differential form, `main.tex:257-260`)**: for a
time-independent scalar field $\rho_0 : \mathbb{R}^3 \to \mathbb{R}$ and a time antiderivative
$\Phi_3$ of $\varphi_3$, the pair $(\varphi, (z, t) \mapsto \rho_0(z))$ is a solution to the 3D
Euler--Boussinesq equations on $D$ if and only if $\det(d\varphi) \ne 0$ and the time derivatives
of $\det(d\varphi)$ and the 3D Cauchy invariant $h$ vanish everywhere on $D \times \mathbb{R}$. -/
theorem isEulerBoussinesqSolution3D_iff_cauchyInvariant_timeDeriv_zero
    (D : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρ₀ : (Fin 3 → ℝ) → ℝ) (Φ₃ : (Fin 3 → ℝ) → ℝ → ℝ)
    (hφ : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ φ w s i) z j)
        (spatialGrad (fun w ↦ timeDerivVec φ w t i) z j) t)
    (hφ' : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ timeDerivVec φ w s i) z j)
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z j) t)
    (hΦ₃ : ∀ z ∈ D, ∀ t : ℝ, ∀ j : Fin 3,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ Φ₃ w s) z j)
        (spatialGrad (fun w ↦ φ w t 2) z j) t) :
    IsEulerBoussinesqSolution3D D φ (fun z _ ↦ ρ₀ z) ↔
      (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, deriv (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det) t = 0) ∧
        (∀ z ∈ D, ∀ t : ℝ, timeDerivVec (cauchyInvariant3D φ ρ₀ Φ₃) z t = 0) := by
  rw [isEulerBoussinesqSolution3D_iff]
  constructor
  · rintro ⟨hdet, hdet', _, hvort⟩
    refine ⟨hdet, hdet', fun z hz t ↦ ?_⟩
    rw [timeDerivVec_cauchyInvariant3D φ ρ₀ Φ₃ z t (hφ z hz t) (hφ' z hz t) (hΦ₃ z hz t)]
    exact hvort z hz t
  · rintro ⟨hdet, hdet', hcauchy⟩
    refine ⟨hdet, hdet', fun _ _ _ ↦ deriv_const _ _, fun z hz t ↦ ?_⟩
    rw [← timeDerivVec_cauchyInvariant3D φ ρ₀ Φ₃ z t (hφ z hz t) (hφ' z hz t) (hΦ₃ z hz t)]
    exact hcauchy z hz t

/-- **Theorem 2.1 (`\label{yleinen}`, 3D time-independence form, `main.tex:257-260`)**: on an open
domain $D \subseteq \mathbb{R}^3$, under time differentiability on $D \times \mathbb{R}$, a pair
$(\varphi, \rho)$ solves the 3D Euler--Boussinesq equations on $D$ if and only if
$\det(d\varphi) \ne 0$ everywhere and $\det(d\varphi)$, $\rho$, and the 3D Cauchy invariant $h$
(Eq. (2.10)) are independent of time on $D$. -/
theorem theorem_2_1_3D (D : Set (Fin 3 → ℝ)) (hD : IsOpen D)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ → ℝ)
    (Φ₃ : (Fin 3 → ℝ) → ℝ → ℝ)
    (hdetDiff : ∀ z ∈ D, Differentiable ℝ (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det))
    (hρDiff : ∀ z ∈ D, Differentiable ℝ (fun s ↦ ρ z s))
    (hcauchyDiff : ∀ z ∈ D, ∀ r : Fin 3,
      Differentiable ℝ (fun s ↦ cauchyInvariant3D φ (fun w ↦ ρ w 0) Φ₃ z s r))
    (hφ : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ φ w s i) z j)
        (spatialGrad (fun w ↦ timeDerivVec φ w t i) z j) t)
    (hφ' : ∀ z ∈ D, ∀ t : ℝ, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ timeDerivVec φ w s i) z j)
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z j) t)
    (hΦ₃ : ∀ z ∈ D, ∀ t : ℝ, ∀ j : Fin 3,
      HasDerivAt (fun s ↦ spatialGrad (fun w ↦ Φ₃ w s) z j)
        (spatialGrad (fun w ↦ φ w t 2) z j) t) :
    IsEulerBoussinesqSolution3D D φ ρ ↔
      (∀ z ∈ D, ∀ t : ℝ, (jacobianMatrix (fun w ↦ φ w t) z).det ≠ 0) ∧
        IsTimeIndependent D (fun z t ↦ (jacobianMatrix (fun w ↦ φ w t) z).det) ∧
        IsTimeIndependent D ρ ∧
        IsTimeIndependent D (fun z t ↦ cauchyInvariant3D φ (fun w ↦ ρ w t) Φ₃ z t) := by
  have hgrad_eq : IsTimeIndependent D ρ →
      ∀ z ∈ D, ∀ t : ℝ, spatialGrad (fun w ↦ ρ w t) z = spatialGrad (fun w ↦ ρ w 0) z := by
    intro hρ z hz t
    have hev : (fun w ↦ ρ w t) =ᶠ[nhds z] (fun w ↦ ρ w 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨D, hD.mem_nhds hz, fun w hw ↦ (isTimeIndependent_iff D ρ).mp hρ w hw t 0⟩
    ext i
    rw [spatialGrad_apply, spatialGrad_apply, partialDeriv_def, partialDeriv_def, hev.fderiv_eq]
  rw [isEulerBoussinesqSolution3D_iff,
    isTimeIndependent_iff_deriv_eq_zero D _ hdetDiff,
    isTimeIndependent_iff_deriv_eq_zero D ρ hρDiff]
  constructor
  · rintro ⟨hdet, hdet', hρ', hvort⟩
    have hρind : IsTimeIndependent D ρ :=
      (isTimeIndependent_iff_deriv_eq_zero D ρ hρDiff).mpr hρ'
    refine ⟨hdet, hdet', hρ', ?_⟩
    have hc0 : IsTimeIndependent D (cauchyInvariant3D φ (fun w ↦ ρ w 0) Φ₃) := by
      rw [isTimeIndependent_vec_iff_timeDerivVec_eq_zero D _ hcauchyDiff]
      intro z hz t
      rw [timeDerivVec_cauchyInvariant3D φ (fun w ↦ ρ w 0) Φ₃ z t
        (hφ z hz t) (hφ' z hz t) (hΦ₃ z hz t),
        vorticityLHS3D_def, ← hgrad_eq hρind z hz t, ← vorticityLHS3D_def]
      exact hvort z hz t
    rw [isTimeIndependent_iff]
    intro z hz t₁ t₂
    rw [cauchyInvariant3D_def, cauchyInvariant3D_def,
      hgrad_eq hρind z hz t₁, hgrad_eq hρind z hz t₂,
      ← cauchyInvariant3D_def, ← cauchyInvariant3D_def]
    exact (isTimeIndependent_iff D _).mp hc0 z hz t₁ t₂
  · rintro ⟨hdet, hdet', hρ', hcauchy⟩
    have hρind : IsTimeIndependent D ρ :=
      (isTimeIndependent_iff_deriv_eq_zero D ρ hρDiff).mpr hρ'
    refine ⟨hdet, hdet', hρ', fun z hz t ↦ ?_⟩
    have hc0 : IsTimeIndependent D (cauchyInvariant3D φ (fun w ↦ ρ w 0) Φ₃) := by
      rw [isTimeIndependent_iff]
      intro w hw t₁ t₂
      have h := (isTimeIndependent_iff D _).mp hcauchy w hw t₁ t₂
      rw [cauchyInvariant3D_def, cauchyInvariant3D_def,
        hgrad_eq hρind w hw t₁, hgrad_eq hρind w hw t₂,
        ← cauchyInvariant3D_def, ← cauchyInvariant3D_def] at h
      exact h
    have hderiv0 := (isTimeIndependent_vec_iff_timeDerivVec_eq_zero D _ hcauchyDiff).mp hc0 z hz t
    rw [timeDerivVec_cauchyInvariant3D φ (fun w ↦ ρ w 0) Φ₃ z t
      (hφ z hz t) (hφ' z hz t) (hΦ₃ z hz t)] at hderiv0
    rw [vorticityLHS3D_def, hgrad_eq hρind z hz t, ← vorticityLHS3D_def]
    exact hderiv0

/-! ### Section 2.3: Cauchy--Binet and separated Cauchy invariant expansions -/

private lemma sum_pair_eq_sum_lt {m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin m → Fin m → α) (hf : ∀ i : Fin m, f i i = 0) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then f i j + f j i else 0 := by
  have hsplit : ∀ i j : Fin m,
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp [hf i]
    · simp [hji, not_lt_of_gt hji]
  calc
    (∑ i : Fin m, ∑ j : Fin m, f i j)
      = ∑ i : Fin m, ∑ j : Fin m,
          ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then f i j else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if i < j then f j i else 0) := by
        simp only [Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m, if i < j then f i j + f j i else 0 := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp

private lemma sum3_swap12 {m : ℕ} (g : Fin m → Fin m → Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, g j i k) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, g i j k :=
  Finset.sum_comm

private lemma sum3_swap23 {m : ℕ} (g : Fin m → Fin m → Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, g i k j) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, g i j k :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_triple_eq_sum_lt {m : ℕ} (f : Fin m → Fin m → Fin m → ℝ)
    (hf12 : ∀ i j k : Fin m, i = j → f i j k = 0)
    (hf23 : ∀ i j k : Fin m, j = k → f i j k = 0)
    (hf13 : ∀ i j k : Fin m, i = k → f i j k = 0) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, f i j k) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        if i < j ∧ j < k then
          f i j k + f i k j + f j i k + f j k i + f k i j + f k j i
        else 0 := by
  have hsplit : ∀ i j k : Fin m,
      f i j k =
        (if i < j ∧ j < k then f i j k else 0) + (if i < k ∧ k < j then f i j k else 0) +
        (if j < i ∧ i < k then f i j k else 0) + (if j < k ∧ k < i then f i j k else 0) +
        (if k < i ∧ i < j then f i j k else 0) + (if k < j ∧ j < i then f i j k else 0) := by
    intro i j k
    by_cases hij : i = j
    · have h0 := hf12 i j k hij; subst hij; simp [h0]
    by_cases hjk : j = k
    · have h0 := hf23 i j k hjk; subst hjk; simp [h0]
    by_cases hik : i = k
    · have h0 := hf13 i j k hik; subst hik; simp [h0]
    rw [Fin.ext_iff] at hij hjk hik; simp only [Fin.lt_def]; split_ifs
    all_goals try (exfalso; omega)
    all_goals ring
  have h1 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if i < k ∧ k < j then f i j k else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if i < j ∧ j < k then f i k j else 0 := by
    simpa using sum3_swap23 (fun i j k ↦ if i < j ∧ j < k then f i k j else 0)
  have h2 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if j < i ∧ i < k then f i j k else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if i < j ∧ j < k then f j i k else 0 := by
    simpa using sum3_swap12 (fun i j k ↦ if i < j ∧ j < k then f j i k else 0)
  have h3 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if j < k ∧ k < i then f i j k else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if i < j ∧ j < k then f k i j else 0 := by
    rw [← sum3_swap23 (fun i j k ↦ if i < j ∧ j < k then f k i j else 0),
      ← sum3_swap12 (fun i j k ↦ if i < k ∧ k < j then f j i k else 0)]
  have h4 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if k < i ∧ i < j then f i j k else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if i < j ∧ j < k then f j k i else 0 := by
    rw [← sum3_swap12 (fun i j k ↦ if i < j ∧ j < k then f j k i else 0),
      ← sum3_swap23 (fun i j k ↦ if j < i ∧ i < k then f i k j else 0)]
  have h5 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if k < j ∧ j < i then f i j k else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, if i < j ∧ j < k then f k j i else 0 := by
    rw [← sum3_swap12 (fun i j k ↦ if i < j ∧ j < k then f k j i else 0),
      ← sum3_swap23 (fun i j k ↦ if j < i ∧ i < k then f k i j else 0),
      ← sum3_swap12 (fun i j k ↦ if k < i ∧ i < j then f j i k else 0)]
  conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext k; rw [hsplit i j k]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, h5]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- **Eq. (2.12) (`\label{det2dja3d}`, 2D Cauchy--Binet formula, `main.tex:270-273`)**: for a
separated 2D flow $\varphi(z, t) = A(t) v(z)$, the Jacobian determinant expands as
$\det(d\varphi(z, t)) = \sum_{1 \le i < j \le m} p_{ij}(t) g_{ij}(z)$. -/
theorem det_jacobianMatrix_separatedFlow_2D {m : ℕ}
    (A : ℝ → Matrix (Fin 2) (Fin m) ℝ) (v : (Fin 2 → ℝ) → (Fin m → ℝ))
    (z : Fin 2 → ℝ) (t : ℝ)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    (jacobianMatrix (fun w ↦ separatedFlow A v w t) z).det = separatedDet2D A v z t := by
  rw [jacobianMatrix_separatedFlow A v z t hv, Matrix.det_fin_two, separatedDet2D_def]
  simp only [Matrix.mul_apply, jacobianMatrix_apply]
  trans ∑ i : Fin m, ∑ j : Fin m, A t 0 i * A t 1 j * spatialMinor2D v i j z
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [spatialMinor2D_def, det2Vec_def, spatialGrad_apply]; ring
  · rw [sum_pair_eq_sum_lt (fun i j ↦ A t 0 i * A t 1 j * spatialMinor2D v i j z)]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · simp only [matrixMinor2D_apply, spatialMinor2D_def, det2Vec_def, spatialGrad_apply]; ring
      · rfl
    · intro i; simp [spatialMinor2D_def, det2Vec_self]

/-- **Eq. (2.12) (`\label{det2dja3d}`, 3D Cauchy--Binet formula, `main.tex:274-278`)**: for a
separated 3D flow $\varphi(z, t) = A(t) v(z)$, the Jacobian determinant expands as
$\det(d\varphi(z, t)) = \sum_{1 \le i < j < k \le m} p_{ijk}(t) g_{ijk}(z)$. -/
theorem det_jacobianMatrix_separatedFlow_3D {m : ℕ}
    (A : ℝ → Matrix (Fin 3) (Fin m) ℝ) (v : (Fin 3 → ℝ) → (Fin m → ℝ))
    (z : Fin 3 → ℝ) (t : ℝ)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    (jacobianMatrix (fun w ↦ separatedFlow A v w t) z).det = separatedDet3D A v z t := by
  rw [jacobianMatrix_separatedFlow A v z t hv, Matrix.det_fin_three, separatedDet3D_def]
  simp only [Matrix.mul_apply, jacobianMatrix_apply]
  trans ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      A t 0 i * A t 1 j * A t 2 k * spatialMinor3D v i j k z
  · simp only [mul_assoc]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [spatialMinor3D_def, det3Vec_expand, spatialGrad_apply]; ring
  · rw [sum_triple_eq_sum_lt
      (fun i j k ↦ A t 0 i * A t 1 j * A t 2 k * spatialMinor3D v i j k z)]
    · refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_expand,
          matrixCol_apply, spatialGrad_apply]; ring
      · rfl
    · intro i j k hij; subst hij; simp only [spatialMinor3D_def, det3Vec_expand, spatialGrad_apply]
      ring
    · intro i j k hjk; subst hjk; simp only [spatialMinor3D_def, det3Vec_expand, spatialGrad_apply]
      ring
    · intro i j k hik; subst hik; simp only [spatialMinor3D_def, det3Vec_expand, spatialGrad_apply]
      ring

/-- The spatial gradient of the $r$-th component of a separated flow $\varphi(z, t) = A(t) v(z)$
is $\sum_{k=1}^m A_{rk}(t) \nabla v^k(z)$. -/
theorem spatialGrad_separatedFlow {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ) (r : Fin n)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    spatialGrad (fun w ↦ separatedFlow A v w t r) z =
      ∑ k : Fin m, A t r k • spatialGrad (fun w ↦ v w k) z := by
  ext j
  simp only [spatialGrad_apply, separatedFlow_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [partialDeriv_sum Finset.univ j (fun k _ ↦ (hv k).const_mul (A t r k))]
  refine Finset.sum_congr rfl fun k _ ↦ partialDeriv_const_mul j (A t r k) (hv k)

/-- **Eq. (2.13) (`\label{h2dja3d}`, 2D separated Cauchy invariant expansion,
`main.tex:280-294`)**: for $\varphi(z, t) = A(t) v(z)$ and time antiderivative
$\Phi_2(z, t) = \sum_{i=1}^m y_i(t) v^i(z)$, the 2D Cauchy invariant expands as
$h(z, t) = \sum_{1 \le i < j \le m} Q_{ij}(t) g_{ij}(z) +
\sum_{i=1}^m y_i(t) \det(\nabla \rho(z), \nabla v^i(z))$. -/
theorem cauchyInvariant2D_separatedFlow {m : ℕ}
    (A : ℝ → Matrix (Fin 2) (Fin m) ℝ) (v : (Fin 2 → ℝ) → (Fin m → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ) (y : Fin m → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    cauchyInvariant2D (separatedFlow A v) ρ (fun w s ↦ ∑ i : Fin m, y i s * v w i) z t =
      separatedCauchy2D A v ρ y z t := by
  rw [cauchyInvariant2D_def, separatedCauchy2D_def]
  have hdt : ∀ r : Fin 2,
      (fun w ↦ timeDerivVec (separatedFlow A v) w t r) =
        fun w ↦ separatedFlow (matrixTimeDeriv A) v w t r := by
    intro r; ext w; rw [timeDerivVec_separatedFlow A v w t hA, separatedFlow_def]
  congr 1
  · trans ∑ i : Fin m, ∑ j : Fin m,
        (matrixCol (matrixTimeDeriv A t) i ⬝ᵥ matrixCol (A t) j) * spatialMinor2D v i j z
    · have hr : ∀ r : Fin 2,
          det2Vec (spatialGrad (fun w ↦ timeDerivVec (separatedFlow A v) w t r) z)
            (spatialGrad (fun w ↦ separatedFlow A v w t r) z) =
          ∑ i : Fin m, ∑ j : Fin m,
            matrixTimeDeriv A t r i * A t r j * spatialMinor2D v i j z := fun r ↦ by
        rw [hdt r, spatialGrad_separatedFlow (matrixTimeDeriv A) v z t r hv,
          spatialGrad_separatedFlow A v z t r hv]
        simp only [det2Vec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [spatialMinor2D_def, det2Vec_def]; ring
      simp only [Fin.sum_univ_two, hr 0, hr 1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, Fin.sum_univ_two, matrixCol_apply]; ring
    · rw [sum_pair_eq_sum_lt
        (fun i j ↦ (matrixCol (matrixTimeDeriv A t) i ⬝ᵥ matrixCol (A t) j) *
          spatialMinor2D v i j z)]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · simp only [columnWronskian_def, spatialMinor2D_def, det2Vec_def]; ring
        · rfl
      · intro i; simp [spatialMinor2D_def, det2Vec_self]
  · have hΦ : spatialGrad (fun w ↦ ∑ i : Fin m, y i t * v w i) z =
        ∑ i : Fin m, y i t • spatialGrad (fun w ↦ v w i) z := by
      ext j; simp only [spatialGrad_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [partialDeriv_sum Finset.univ j (fun i _ ↦ (hv i).const_mul (y i t))]
      refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_const_mul j (y i t) (hv i)
    rw [hΦ]
    simp only [det2Vec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Eq. (2.13) (`\label{h2dja3d}`, 3D separated Cauchy invariant expansion,
`main.tex:280-294`)**: for $\varphi(z, t) = A(t) v(z)$ and time antiderivative
$\Phi_3(z, t) = \sum_{i=1}^m y_i(t) v^i(z)$, the 3D Cauchy invariant expands as
$h(z, t) = \sum_{1 \le i < j \le m} Q_{ij}(t) G_{ij}(z) +
\sum_{i=1}^m y_i(t) (\nabla \rho(z) \times \nabla v^i(z))$. -/
theorem cauchyInvariant3D_separatedFlow {m : ℕ}
    (A : ℝ → Matrix (Fin 3) (Fin m) ℝ) (v : (Fin 3 → ℝ) → (Fin m → ℝ))
    (ρ : (Fin 3 → ℝ) → ℝ) (y : Fin m → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    cauchyInvariant3D (separatedFlow A v) ρ (fun w s ↦ ∑ i : Fin m, y i s * v w i) z t =
      separatedCauchy3D A v ρ y z t := by
  rw [cauchyInvariant3D_def, separatedCauchy3D_def]
  have hdt : ∀ r : Fin 3,
      (fun w ↦ timeDerivVec (separatedFlow A v) w t r) =
        fun w ↦ separatedFlow (matrixTimeDeriv A) v w t r := by
    intro r; ext w; rw [timeDerivVec_separatedFlow A v w t hA, separatedFlow_def]
  congr 1
  · trans ∑ i : Fin m, ∑ j : Fin m,
        (matrixCol (matrixTimeDeriv A t) i ⬝ᵥ matrixCol (A t) j) • spatialCrossGrad v i j z
    · have hr : ∀ r : Fin 3,
          crossProduct (spatialGrad (fun w ↦ timeDerivVec (separatedFlow A v) w t r) z)
            (spatialGrad (fun w ↦ separatedFlow A v w t r) z) =
          ∑ i : Fin m, ∑ j : Fin m,
            (matrixTimeDeriv A t r i * A t r j) • spatialCrossGrad v i j z := fun r ↦ by
        rw [hdt r, spatialGrad_separatedFlow (matrixTimeDeriv A) v z t r hv,
          spatialGrad_separatedFlow A v z t r hv, LinearMap.map_sum₂]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.map_smul₂, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_smul, spatialCrossGrad_def]
      simp only [Fin.sum_univ_three, hr 0, hr 1, hr 2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, Fin.sum_univ_three, matrixCol_apply, ← add_smul]
    · rw [sum_pair_eq_sum_lt
        (fun i j ↦ (matrixCol (matrixTimeDeriv A t) i ⬝ᵥ matrixCol (A t) j) •
          spatialCrossGrad v i j z)]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · have hswap : spatialCrossGrad v j i z = -spatialCrossGrad v i j z := by
            rw [spatialCrossGrad_def, spatialCrossGrad_def, ← cross_anticomm]
          rw [hswap, smul_neg, ← sub_eq_add_neg, ← sub_smul, columnWronskian_def]
        · rfl
      · intro i; simp [spatialCrossGrad_def, cross_self]
  · have hΦ : spatialGrad (fun w ↦ ∑ i : Fin m, y i t * v w i) z =
        ∑ i : Fin m, y i t • spatialGrad (fun w ↦ v w i) z := by
      ext j; simp only [spatialGrad_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [partialDeriv_sum Finset.univ j (fun i _ ↦ (hv i).const_mul (y i t))]
      refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_const_mul j (y i t) (hv i)
    rw [hΦ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

/-! ### Section 2.3: Lemma 2.2 -/

/-- Chain rule for `partialDeriv` under composition with a spatial map
$\psi : \mathbb{R}^n \to \mathbb{R}^n$. -/
theorem partialDeriv_comp {n : ℕ} (j : Fin n) {f : (Fin n → ℝ) → ℝ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (ψ z))
    (hψ : ∀ i : Fin n, DifferentiableAt ℝ (fun w ↦ ψ w i) z) :
    partialDeriv j (fun w ↦ f (ψ w)) z =
      ∑ i : Fin n, partialDeriv i f (ψ z) * partialDeriv j (fun w ↦ ψ w i) z := by
  rw [partialDeriv_def]
  have hcomp : HasFDerivAt (fun w ↦ f (ψ w))
      ((fderiv ℝ f (ψ z)).comp (fderiv ℝ ψ z)) z :=
    hf.hasFDerivAt.comp z (differentiableAt_pi.mpr hψ).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : fderiv ℝ ψ z (stdBasisVec n j) =
      ∑ i : Fin n, partialDeriv j (fun w ↦ ψ w i) z • stdBasisVec n i := by
    ext k; rw [fderiv_pi hψ, ContinuousLinearMap.pi_apply, Finset.sum_apply]
    simp [partialDeriv_def, stdBasisVec_apply]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← partialDeriv_def]

/-- Chain rule for the spatial gradient under composition with $\psi : \mathbb{R}^n \to
\mathbb{R}^n$: $\nabla(f \circ \psi)(z) = d\psi(z)^T \nabla f(\psi(z))$. -/
theorem spatialGrad_comp {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (ψ z))
    (hψ : ∀ i : Fin n, DifferentiableAt ℝ (fun w ↦ ψ w i) z) :
    spatialGrad (fun w ↦ f (ψ w)) z =
      (jacobianMatrix ψ z)ᵀ.mulVec (spatialGrad f (ψ z)) := by
  ext j; rw [spatialGrad_apply, partialDeriv_comp j hf hψ, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, jacobianMatrix_apply, spatialGrad_apply, mul_comm]

/-- Chain rule for the spatial Jacobian matrix under composition:
$d(F \circ \psi)(z) = dF(\psi(z))\, d\psi(z)$. -/
theorem jacobianMatrix_comp {n m : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {z : Fin n → ℝ}
    (hF : ∀ r : Fin m, DifferentiableAt ℝ (fun y ↦ F y r) (ψ z))
    (hψ : ∀ i : Fin n, DifferentiableAt ℝ (fun w ↦ ψ w i) z) :
    jacobianMatrix (fun w ↦ F (ψ w)) z = jacobianMatrix F (ψ z) * jacobianMatrix ψ z := by
  ext r j; rw [jacobianMatrix_apply, partialDeriv_comp j (hF r) hψ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [jacobianMatrix_apply, jacobianMatrix_apply]

private lemma det2Vec_transpose_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (u w : Fin 2 → ℝ) :
    det2Vec (Mᵀ.mulVec u) (Mᵀ.mulVec w) = M.det * det2Vec u w := by
  simp only [det2Vec_def, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply]; ring

private lemma mulVec_crossProduct_transpose_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u w : Fin 3 → ℝ) :
    M.mulVec (crossProduct (Mᵀ.mulVec u) (Mᵀ.mulVec w)) = M.det • crossProduct u w := by
  refine vec3_ext ?_ ?_ ?_ <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.det_fin_three, Pi.smul_apply, smul_eq_mul,
      crossProduct_zero, crossProduct_one, crossProduct_two]; ring

/-- **Lemma 2.2, Item 1 (2D case, `main.tex:300`)**: if
$\psi : \hat{D} \to D$ is a spatial diffeomorphism (surjective onto $D$ with non-vanishing
Jacobian determinant on $\hat{D}$), then $(\tilde{\varphi}, \rho \circ \psi)$ with
$\tilde{\varphi}(z, t) = \varphi(\psi(z), t)$ solves the 2D Euler--Boussinesq equations on
$\hat{D}$ if and only if $(\varphi, \rho)$ solves them on $D$. -/
theorem lemma_2_2_item1_2D (DHat D : Set (Fin 2 → ℝ))
    (ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ → ℝ)
    (hmaps : Set.MapsTo ψ DHat D) (hsurj : Set.SurjOn ψ DHat D)
    (hψ : ∀ z ∈ DHat, ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ ψ w i) z)
    (hdetψ : ∀ z ∈ DHat, (jacobianMatrix ψ z).det ≠ 0)
    (hφ : ∀ y ∈ D, ∀ t : ℝ, ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ φ w t i) y)
    (hφ'' : ∀ y ∈ D, ∀ t : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) y)
    (hρ : ∀ y ∈ D, ∀ t : ℝ, DifferentiableAt ℝ (fun w ↦ ρ w t) y) :
    IsEulerBoussinesqSolution2D DHat (fun z t ↦ φ (ψ z) t) (fun z t ↦ ρ (ψ z) t) ↔
      IsEulerBoussinesqSolution2D D φ ρ := by
  rw [isEulerBoussinesqSolution2D_iff, isEulerBoussinesqSolution2D_iff]
  have hdet_comp : ∀ z ∈ DHat, ∀ s : ℝ,
      (jacobianMatrix (fun w ↦ φ (ψ w) s) z).det =
        (jacobianMatrix (fun w ↦ φ w s) (ψ z)).det * (jacobianMatrix ψ z).det := fun z hz s ↦ by
    rw [jacobianMatrix_comp (hφ (ψ z) (hmaps hz) s) (hψ z hz), Matrix.det_mul]
  have hvort_comp : ∀ z ∈ DHat, ∀ t : ℝ,
      vorticityLHS2D (fun w s ↦ φ (ψ w) s) (fun w ↦ ρ (ψ w) t) z t =
        (jacobianMatrix ψ z).det * vorticityLHS2D φ (fun w ↦ ρ w t) (ψ z) t := by
    intro z hz t
    have htd2 : timeDeriv2Vec (fun w s ↦ φ (ψ w) s) = fun w s ↦ timeDeriv2Vec φ (ψ w) s := by
      ext w s i; simp [timeDeriv2Vec_apply]
    rw [vorticityLHS2D_def, vorticityLHS2D_def, htd2]
    have h1 : ∀ i : Fin 2,
        det2Vec (spatialGrad (fun w ↦ timeDeriv2Vec φ (ψ w) t i) z)
          (spatialGrad (fun w ↦ φ (ψ w) t i) z) =
        (jacobianMatrix ψ z).det *
          det2Vec (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) (ψ z))
            (spatialGrad (fun w ↦ φ w t i) (ψ z)) := fun i ↦ by
      rw [spatialGrad_comp (hφ'' (ψ z) (hmaps hz) t i) (hψ z hz),
        spatialGrad_comp (hφ (ψ z) (hmaps hz) t i) (hψ z hz), det2Vec_transpose_mulVec]
    have h2 : det2Vec (spatialGrad (fun w ↦ ρ (ψ w) t) z)
          (spatialGrad (fun w ↦ φ (ψ w) t 1) z) =
        (jacobianMatrix ψ z).det *
          det2Vec (spatialGrad (fun w ↦ ρ w t) (ψ z))
            (spatialGrad (fun w ↦ φ w t 1) (ψ z)) := by
      rw [spatialGrad_comp (hρ (ψ z) (hmaps hz) t) (hψ z hz),
        spatialGrad_comp (hφ (ψ z) (hmaps hz) t 1) (hψ z hz), det2Vec_transpose_mulVec]
    simp only [Fin.sum_univ_two, h1 0, h1 1, h2]; ring
  constructor
  · rintro ⟨hdet, hdet', hρ', hvort⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩
      have h := hdet z hz t; rw [hdet_comp z hz t] at h; exact left_ne_zero_of_mul h
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩
      have h := hdet' z hz t
      have hfun : (fun s ↦ (jacobianMatrix (fun w ↦ φ (ψ w) s) z).det) =
          fun s ↦ (jacobianMatrix (fun w ↦ φ w s) (ψ z)).det * (jacobianMatrix ψ z).det := by
        ext s; exact hdet_comp z hz s
      rw [hfun, deriv_mul_const_field] at h
      exact (mul_eq_zero.mp h).resolve_right (hdetψ z hz)
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩; exact hρ' z hz t
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩
      have h := hvort z hz t; rw [hvort_comp z hz t] at h
      exact (mul_eq_zero.mp h).resolve_left (hdetψ z hz)
  · rintro ⟨hdet, hdet', hρ', hvort⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz t; rw [hdet_comp z hz t]
      exact mul_ne_zero (hdet (ψ z) (hmaps hz) t) (hdetψ z hz)
    · intro z hz t
      have hfun : (fun s ↦ (jacobianMatrix (fun w ↦ φ (ψ w) s) z).det) =
          fun s ↦ (jacobianMatrix (fun w ↦ φ w s) (ψ z)).det * (jacobianMatrix ψ z).det := by
        ext s; exact hdet_comp z hz s
      rw [hfun, deriv_mul_const_field, hdet' (ψ z) (hmaps hz) t, zero_mul]
    · intro z hz t; exact hρ' (ψ z) (hmaps hz) t
    · intro z hz t; rw [hvort_comp z hz t, hvort (ψ z) (hmaps hz) t, mul_zero]

/-- **Lemma 2.2, Item 1 (3D case, `main.tex:300`)**: if
$\psi : \hat{D} \to D$ is a spatial diffeomorphism (surjective onto $D$ with non-vanishing
Jacobian determinant on $\hat{D}$), then $(\tilde{\varphi}, \rho \circ \psi)$ with
$\tilde{\varphi}(z, t) = \varphi(\psi(z), t)$ solves the 3D Euler--Boussinesq equations on
$\hat{D}$ if and only if $(\varphi, \rho)$ solves them on $D$. -/
theorem lemma_2_2_item1_3D (DHat D : Set (Fin 3 → ℝ))
    (ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ → ℝ)
    (hmaps : Set.MapsTo ψ DHat D) (hsurj : Set.SurjOn ψ DHat D)
    (hψ : ∀ z ∈ DHat, ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ ψ w i) z)
    (hdetψ : ∀ z ∈ DHat, (jacobianMatrix ψ z).det ≠ 0)
    (hφ : ∀ y ∈ D, ∀ t : ℝ, ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ φ w t i) y)
    (hφ'' : ∀ y ∈ D, ∀ t : ℝ, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) y)
    (hρ : ∀ y ∈ D, ∀ t : ℝ, DifferentiableAt ℝ (fun w ↦ ρ w t) y) :
    IsEulerBoussinesqSolution3D DHat (fun z t ↦ φ (ψ z) t) (fun z t ↦ ρ (ψ z) t) ↔
      IsEulerBoussinesqSolution3D D φ ρ := by
  rw [isEulerBoussinesqSolution3D_iff, isEulerBoussinesqSolution3D_iff]
  have hdet_comp : ∀ z ∈ DHat, ∀ s : ℝ,
      (jacobianMatrix (fun w ↦ φ (ψ w) s) z).det =
        (jacobianMatrix (fun w ↦ φ w s) (ψ z)).det * (jacobianMatrix ψ z).det := fun z hz s ↦ by
    rw [jacobianMatrix_comp (hφ (ψ z) (hmaps hz) s) (hψ z hz), Matrix.det_mul]
  have hvort_comp : ∀ z ∈ DHat, ∀ t : ℝ,
      (jacobianMatrix ψ z).mulVec
        (vorticityLHS3D (fun w s ↦ φ (ψ w) s) (fun w ↦ ρ (ψ w) t) z t) =
      (jacobianMatrix ψ z).det • vorticityLHS3D φ (fun w ↦ ρ w t) (ψ z) t := by
    intro z hz t
    have htd2 : timeDeriv2Vec (fun w s ↦ φ (ψ w) s) = fun w s ↦ timeDeriv2Vec φ (ψ w) s := by
      ext w s i; simp [timeDeriv2Vec_apply]
    rw [vorticityLHS3D_def, vorticityLHS3D_def, htd2]
    simp only [Fin.sum_univ_three, Matrix.mulVec_add, smul_add]
    have h1 : ∀ i : Fin 3,
        (jacobianMatrix ψ z).mulVec
          (crossProduct (spatialGrad (fun w ↦ timeDeriv2Vec φ (ψ w) t i) z)
            (spatialGrad (fun w ↦ φ (ψ w) t i) z)) =
        (jacobianMatrix ψ z).det •
          crossProduct (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) (ψ z))
            (spatialGrad (fun w ↦ φ w t i) (ψ z)) := fun i ↦ by
      rw [spatialGrad_comp (hφ'' (ψ z) (hmaps hz) t i) (hψ z hz),
        spatialGrad_comp (hφ (ψ z) (hmaps hz) t i) (hψ z hz),
        mulVec_crossProduct_transpose_mulVec]
    have h2 :
        (jacobianMatrix ψ z).mulVec
          (crossProduct (spatialGrad (fun w ↦ ρ (ψ w) t) z)
            (spatialGrad (fun w ↦ φ (ψ w) t 2) z)) =
        (jacobianMatrix ψ z).det •
          crossProduct (spatialGrad (fun w ↦ ρ w t) (ψ z))
            (spatialGrad (fun w ↦ φ w t 2) (ψ z)) := by
      rw [spatialGrad_comp (hρ (ψ z) (hmaps hz) t) (hψ z hz),
        spatialGrad_comp (hφ (ψ z) (hmaps hz) t 2) (hψ z hz),
        mulVec_crossProduct_transpose_mulVec]
    rw [h1 0, h1 1, h1 2, h2]
  constructor
  · rintro ⟨hdet, hdet', hρ', hvort⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩
      have h := hdet z hz t; rw [hdet_comp z hz t] at h; exact left_ne_zero_of_mul h
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩
      have h := hdet' z hz t
      have hfun : (fun s ↦ (jacobianMatrix (fun w ↦ φ (ψ w) s) z).det) =
          fun s ↦ (jacobianMatrix (fun w ↦ φ w s) (ψ z)).det * (jacobianMatrix ψ z).det := by
        ext s; exact hdet_comp z hz s
      rw [hfun, deriv_mul_const_field] at h
      exact (mul_eq_zero.mp h).resolve_right (hdetψ z hz)
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩; exact hρ' z hz t
    · intro y hy t; rcases hsurj hy with ⟨z, hz, rfl⟩
      have h := hvort_comp z hz t; rw [hvort z hz t, Matrix.mulVec_zero] at h
      ext r; have hr := congr_fun h.symm r
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hr
      exact hr.resolve_left (hdetψ z hz)
  · rintro ⟨hdet, hdet', hρ', hvort⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz t; rw [hdet_comp z hz t]
      exact mul_ne_zero (hdet (ψ z) (hmaps hz) t) (hdetψ z hz)
    · intro z hz t
      have hfun : (fun s ↦ (jacobianMatrix (fun w ↦ φ (ψ w) s) z).det) =
          fun s ↦ (jacobianMatrix (fun w ↦ φ w s) (ψ z)).det * (jacobianMatrix ψ z).det := by
        ext s; exact hdet_comp z hz s
      rw [hfun, deriv_mul_const_field, hdet' (ψ z) (hmaps hz) t, zero_mul]
    · intro z hz t; exact hρ' (ψ z) (hmaps hz) t
    · intro z hz t
      have h := hvort_comp z hz t; rw [hvort (ψ z) (hmaps hz) t, smul_zero] at h
      have hunit : IsUnit (jacobianMatrix ψ z).det := isUnit_iff_ne_zero.mpr (hdetψ z hz)
      have hinv := congr_arg (jacobianMatrix ψ z)⁻¹.mulVec h
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv

/-- **Lemma 2.2, Item 2 (basis change identity, `main.tex:302`)**: for any
invertible constant matrix $H \in \mathrm{GL}_m(\mathbb{R})$, replacing $A(t)$ by
$\tilde{A}(t) = A(t) H^{-1}$ and $v(z)$ by $\tilde{v}(z) = H v(z)$ leaves the separated flow
$\varphi(z, t) = A(t) v(z)$ identically unchanged. -/
theorem separatedFlow_basisChange {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (H : Matrix (Fin m) (Fin m) ℝ)
    (hH : IsUnit H.det) :
    separatedFlow (fun t ↦ A t * H⁻¹) (fun z ↦ H.mulVec (v z)) = separatedFlow A v := by
  ext z t i
  simp only [separatedFlow_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul H hH, Matrix.mul_one]

/-- **Lemma 2.2, Item 2 (2D case, `main.tex:302`)**: if $H$ is an invertible
constant $m \times m$ matrix, $\tilde{v}(z) = H v(z)$, and $\tilde{A}(t) = A(t) H^{-1}$, then
$(\tilde{A}\tilde{v}, \rho)$ is a 2D Euler--Boussinesq solution on $D$ if and only if
$(Av, \rho)$ is. -/
theorem lemma_2_2_item2_2D {m : ℕ} (D : Set (Fin 2 → ℝ))
    (A : ℝ → Matrix (Fin 2) (Fin m) ℝ) (v : (Fin 2 → ℝ) → (Fin m → ℝ))
    (ρ : (Fin 2 → ℝ) → ℝ → ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (hH : IsUnit H.det) :
    IsEulerBoussinesqSolution2D D
        (separatedFlow (fun t ↦ A t * H⁻¹) (fun z ↦ H.mulVec (v z))) ρ ↔
      IsEulerBoussinesqSolution2D D (separatedFlow A v) ρ := by
  rw [separatedFlow_basisChange A v H hH]

/-- **Lemma 2.2, Item 2 (3D case, `main.tex:302`)**: if $H$ is an invertible
constant $m \times m$ matrix, $\tilde{v}(z) = H v(z)$, and $\tilde{A}(t) = A(t) H^{-1}$, then
$(\tilde{A}\tilde{v}, \rho)$ is a 3D Euler--Boussinesq solution on $D$ if and only if
$(Av, \rho)$ is. -/
theorem lemma_2_2_item2_3D {m : ℕ} (D : Set (Fin 3 → ℝ))
    (A : ℝ → Matrix (Fin 3) (Fin m) ℝ) (v : (Fin 3 → ℝ) → (Fin m → ℝ))
    (ρ : (Fin 3 → ℝ) → ℝ → ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (hH : IsUnit H.det) :
    IsEulerBoussinesqSolution3D D
        (separatedFlow (fun t ↦ A t * H⁻¹) (fun z ↦ H.mulVec (v z))) ρ ↔
      IsEulerBoussinesqSolution3D D (separatedFlow A v) ρ := by
  rw [separatedFlow_basisChange A v H hH]

private lemma timeDerivVec_const_mulVec3D (B : Matrix (Fin 3) (Fin 3) ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ φ z s j) t) :
    timeDerivVec (fun w s ↦ B.mulVec (φ w s)) z t = B.mulVec (timeDerivVec φ z t) := by
  ext i
  rw [timeDerivVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [timeDerivVec_apply]
  have hd : HasDerivAt
      (fun s ↦ B i 0 * φ z s 0 + B i 1 * φ z s 1 + B i 2 * φ z s 2)
      (B i 0 * deriv (fun s ↦ φ z s 0) t + B i 1 * deriv (fun s ↦ φ z s 1) t +
        B i 2 * deriv (fun s ↦ φ z s 2) t) t :=
    (((hφ 0).hasDerivAt.const_mul (B i 0)).add
      ((hφ 1).hasDerivAt.const_mul (B i 1))).add
      ((hφ 2).hasDerivAt.const_mul (B i 2))
  have heq : (fun s ↦ B.mulVec (φ z s) i) =
      fun s ↦ B i 0 * φ z s 0 + B i 1 * φ z s 1 + B i 2 * φ z s 2 := by
    ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [heq, hd.deriv]

private lemma timeDeriv2Vec_const_mulVec3D (B : Matrix (Fin 3) (Fin 3) ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ : ∀ s : ℝ, ∀ j : Fin 3, DifferentiableAt ℝ (fun τ ↦ φ z τ j) s)
    (hφ' : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ timeDerivVec φ z s j) t) :
    timeDeriv2Vec (fun w s ↦ B.mulVec (φ w s)) z t = B.mulVec (timeDeriv2Vec φ z t) := by
  ext i; rw [timeDeriv2Vec_apply]
  have h1 : (fun s ↦ deriv (fun τ ↦ B.mulVec (φ z τ) i) s) =
      fun s ↦ B.mulVec (timeDerivVec φ z s) i := by
    ext s; simpa [timeDerivVec_apply] using
      congr_fun (timeDerivVec_const_mulVec3D B φ z s (hφ s)) i
  rw [h1]
  simpa [timeDerivVec_apply, timeDeriv2Vec_def] using
    congr_fun (timeDerivVec_const_mulVec3D B (timeDerivVec φ) z t hφ') i

/-- **Lemma 2.2, Item 3 (3D vertical rotation invariance,
`main.tex:304`)**: for any constant vertical-axis rotation matrix
$R = \mathrm{rotMatrix3DZ}(\theta_0)$ (which satisfies $(R\varphi)_3 = \varphi_3$), the rotated
pair $(R\varphi, \rho)$ solves the 3D Euler--Boussinesq equations on $D$ if and only if
$(\varphi, \rho)$ does. -/
theorem lemma_2_2_item3_3D (D : Set (Fin 3 → ℝ)) (θ₀ : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ → ℝ)
    (hφ_space : ∀ z ∈ D, ∀ t : ℝ, ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ φ w t i) z)
    (hφ''_space : ∀ z ∈ D, ∀ t : ℝ, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hφ_time : ∀ w : Fin 3 → ℝ, ∀ s : ℝ, ∀ j : Fin 3,
      DifferentiableAt ℝ (fun τ ↦ φ w τ j) s)
    (hφ'_time : ∀ w : Fin 3 → ℝ, ∀ t : ℝ, ∀ j : Fin 3,
      DifferentiableAt ℝ (fun s ↦ timeDerivVec φ w s j) t) :
    IsEulerBoussinesqSolution3D D (fun z t ↦ (rotMatrix3DZ θ₀).mulVec (φ z t)) ρ ↔
      IsEulerBoussinesqSolution3D D φ ρ := by
  rw [isEulerBoussinesqSolution3D_iff, isEulerBoussinesqSolution3D_iff]
  have hdet_eq : ∀ z ∈ D, ∀ s : ℝ,
      (jacobianMatrix (fun w ↦ (rotMatrix3DZ θ₀).mulVec (φ w s)) z).det =
        (jacobianMatrix (fun w ↦ φ w s) z).det := by
    intro z hz s
    have hsep : (fun w ↦ (rotMatrix3DZ θ₀).mulVec (φ w s)) =
        fun w ↦ separatedFlow (fun _ ↦ rotMatrix3DZ θ₀) (fun w ↦ φ w s) w s := by
      ext w i; rw [separatedFlow_def]
    rw [hsep, jacobianMatrix_separatedFlow _ _ z s (hφ_space z hz s),
      Matrix.det_mul, det_rotMatrix3DZ, one_mul]
  have hvort_eq : ∀ z ∈ D, ∀ t : ℝ,
      vorticityLHS3D (fun w s ↦ (rotMatrix3DZ θ₀).mulVec (φ w s)) (fun w ↦ ρ w t) z t =
        vorticityLHS3D φ (fun w ↦ ρ w t) z t := by
    intro z hz t
    have hgrad_φ : ∀ i : Fin 3,
        spatialGrad (fun w ↦ (rotMatrix3DZ θ₀).mulVec (φ w t) i) z =
          ∑ k : Fin 3, rotMatrix3DZ θ₀ i k • spatialGrad (fun w ↦ φ w t k) z := by
      intro i
      have hfun : (fun w ↦ (rotMatrix3DZ θ₀).mulVec (φ w t) i) =
          fun w ↦ separatedFlow (fun _ ↦ rotMatrix3DZ θ₀) (fun w ↦ φ w t) w t i := by
        ext w; rw [separatedFlow_def]
      rw [hfun]
      exact spatialGrad_separatedFlow (fun _ ↦ rotMatrix3DZ θ₀) (fun w ↦ φ w t) z t i
        (hφ_space z hz t)
    have hgrad_φ'' : ∀ i : Fin 3,
        spatialGrad
          (fun w ↦ timeDeriv2Vec (fun w' s ↦ (rotMatrix3DZ θ₀).mulVec (φ w' s)) w t i) z =
          ∑ k : Fin 3, rotMatrix3DZ θ₀ i k • spatialGrad (fun w ↦ timeDeriv2Vec φ w t k) z := by
      intro i
      have hfun :
          (fun w ↦ timeDeriv2Vec (fun w' s ↦ (rotMatrix3DZ θ₀).mulVec (φ w' s)) w t i) =
          fun w ↦ separatedFlow (fun _ ↦ rotMatrix3DZ θ₀)
            (fun w' ↦ timeDeriv2Vec φ w' t) w t i := by
        ext w
        rw [timeDeriv2Vec_const_mulVec3D (rotMatrix3DZ θ₀) φ w t (hφ_time w) (hφ'_time w t),
          separatedFlow_def]
      rw [hfun]
      exact spatialGrad_separatedFlow (fun _ ↦ rotMatrix3DZ θ₀)
        (fun w ↦ timeDeriv2Vec φ w t) z t i (hφ''_space z hz t)
    rw [vorticityLHS3D_def, vorticityLHS3D_def]
    simp only [Fin.sum_univ_three, hgrad_φ 0, hgrad_φ 1, hgrad_φ 2,
      hgrad_φ'' 0, hgrad_φ'' 1, hgrad_φ'' 2]
    have hcs := Real.cos_sq_add_sin_sq θ₀
    refine vec3_ext ?_ ?_ ?_
    · simp only [rotMatrix3DZ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, crossProduct_zero]
      linear_combination
        ((spatialGrad (fun w ↦ timeDeriv2Vec φ w t 0) z 1 *
            spatialGrad (fun w ↦ φ w t 0) z 2 -
          spatialGrad (fun w ↦ timeDeriv2Vec φ w t 0) z 2 *
            spatialGrad (fun w ↦ φ w t 0) z 1) +
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t 1) z 1 *
            spatialGrad (fun w ↦ φ w t 1) z 2 -
          spatialGrad (fun w ↦ timeDeriv2Vec φ w t 1) z 2 *
            spatialGrad (fun w ↦ φ w t 1) z 1)) * hcs
    · simp only [rotMatrix3DZ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, crossProduct_one]
      linear_combination
        ((spatialGrad (fun w ↦ timeDeriv2Vec φ w t 0) z 2 *
            spatialGrad (fun w ↦ φ w t 0) z 0 -
          spatialGrad (fun w ↦ timeDeriv2Vec φ w t 0) z 0 *
            spatialGrad (fun w ↦ φ w t 0) z 2) +
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t 1) z 2 *
            spatialGrad (fun w ↦ φ w t 1) z 0 -
          spatialGrad (fun w ↦ timeDeriv2Vec φ w t 1) z 0 *
            spatialGrad (fun w ↦ φ w t 1) z 2)) * hcs
    · simp only [rotMatrix3DZ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, crossProduct_two]
      linear_combination
        ((spatialGrad (fun w ↦ timeDeriv2Vec φ w t 0) z 0 *
            spatialGrad (fun w ↦ φ w t 0) z 1 -
          spatialGrad (fun w ↦ timeDeriv2Vec φ w t 0) z 1 *
            spatialGrad (fun w ↦ φ w t 0) z 0) +
        (spatialGrad (fun w ↦ timeDeriv2Vec φ w t 1) z 0 *
            spatialGrad (fun w ↦ φ w t 1) z 1 -
          spatialGrad (fun w ↦ timeDeriv2Vec φ w t 1) z 1 *
            spatialGrad (fun w ↦ φ w t 1) z 0)) * hcs
  constructor <;> rintro ⟨hdet, hdet', hρ', hvort⟩ <;> refine ⟨?_, ?_, hρ', ?_⟩
  · intro z hz t; rw [← hdet_eq z hz t]; exact hdet z hz t
  · intro z hz t
    have hfun : (fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det) =
        fun s ↦ (jacobianMatrix (fun w ↦ (rotMatrix3DZ θ₀).mulVec (φ w s)) z).det := by
      ext s; exact (hdet_eq z hz s).symm
    rw [hfun]; exact hdet' z hz t
  · intro z hz t; rw [← hvort_eq z hz t]; exact hvort z hz t
  · intro z hz t; rw [hdet_eq z hz t]; exact hdet z hz t
  · intro z hz t
    have hfun :
        (fun s ↦ (jacobianMatrix (fun w ↦ (rotMatrix3DZ θ₀).mulVec (φ w s)) z).det) =
        fun s ↦ (jacobianMatrix (fun w ↦ φ w s) z).det := by
      ext s; exact hdet_eq z hz s
    rw [hfun]; exact hdet' z hz t
  · intro z hz t; rw [hvort_eq z hz t]; exact hvort z hz t

/-- Matrix $A(t) = \begin{pmatrix} 1 & t^2/2 \\ 0 & 1 \end{pmatrix}$ for the explicit 2D
accelerated shear solution witnessing Lemma 2.2, Item 3 (`main.tex:304`). -/
noncomputable def shearMatrix2D (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2⁻¹ * t ^ 2], ![0, 1]]

lemma shearMatrix2D_def (t : ℝ) :
    shearMatrix2D t = Matrix.of ![![1, 2⁻¹ * t ^ 2], ![0, 1]] := by
  unfold shearMatrix2D; rfl

/-- Explicit 2D Lagrangian flow $\varphi(z, t) = (z_1 + \frac{1}{2} t^2 z_2, z_2)$ used to prove
that nontrivial 2D rotations do not preserve 2D Euler--Boussinesq solutions. -/
noncomputable def shearFlow2D (z : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  separatedFlow shearMatrix2D id z t

lemma shearFlow2D_def (z : Fin 2 → ℝ) (t : ℝ) :
    shearFlow2D z t = separatedFlow shearMatrix2D id z t := by
  unfold shearFlow2D; rfl

/-- Time-independent horizontally stratified density $\rho(z, t) = z_1$ paired with
`shearFlow2D`. -/
def shearDensity2D (z : Fin 2 → ℝ) (_ : ℝ) : ℝ :=
  z 0

lemma shearDensity2D_def (z : Fin 2 → ℝ) (t : ℝ) :
    shearDensity2D z t = z 0 := by
  unfold shearDensity2D; rfl

private lemma hasDerivAt_half_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2⁻¹ * s ^ 2) t t := by
  convert (hasDerivAt_pow 2 t).const_mul (2⁻¹ : ℝ) using 1; ring

private lemma matrixTimeDeriv_rot_shearMatrix2D (θ₀ t : ℝ) :
    matrixTimeDeriv (fun s ↦ rotMatrix2D θ₀ * shearMatrix2D s) t =
      Matrix.of ![![0, Real.cos θ₀ * t], ![0, Real.sin θ₀ * t]] := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [matrixTimeDeriv_apply]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_def, shearMatrix2D_def]
  · rw [matrixTimeDeriv_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_def, shearMatrix2D_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos θ₀ * (2⁻¹ * s ^ 2) + -Real.sin θ₀)
        (Real.cos θ₀ * t) t := by
      simpa using ((hasDerivAt_half_sq t).const_mul (Real.cos θ₀)).add_const (-Real.sin θ₀)
    exact hd.deriv
  · rw [matrixTimeDeriv_apply]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_def, shearMatrix2D_def]
  · rw [matrixTimeDeriv_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_def, shearMatrix2D_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin θ₀ * (2⁻¹ * s ^ 2) + Real.cos θ₀)
        (Real.sin θ₀ * t) t := by
      simpa using ((hasDerivAt_half_sq t).const_mul (Real.sin θ₀)).add_const (Real.cos θ₀)
    exact hd.deriv

private lemma matrixTimeDeriv2_rot_shearMatrix2D (θ₀ t : ℝ) :
    matrixTimeDeriv (matrixTimeDeriv (fun s ↦ rotMatrix2D θ₀ * shearMatrix2D s)) t =
      Matrix.of ![![0, Real.cos θ₀], ![0, Real.sin θ₀]] := by
  have h1 : matrixTimeDeriv (fun s ↦ rotMatrix2D θ₀ * shearMatrix2D s) =
      fun s ↦ Matrix.of ![![0, Real.cos θ₀ * s], ![0, Real.sin θ₀ * s]] := by
    ext s i j; rw [matrixTimeDeriv_rot_shearMatrix2D]
  rw [h1]
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [matrixTimeDeriv_apply]; simp
  · rw [matrixTimeDeriv_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (by simpa using (hasDerivAt_id t).const_mul (Real.cos θ₀) :
      HasDerivAt (fun s : ℝ ↦ Real.cos θ₀ * s) (Real.cos θ₀) t).deriv
  · rw [matrixTimeDeriv_apply]; simp
  · rw [matrixTimeDeriv_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_one]
    exact (by simpa using (hasDerivAt_id t).const_mul (Real.sin θ₀) :
      HasDerivAt (fun s : ℝ ↦ Real.sin θ₀ * s) (Real.sin θ₀) t).deriv

private lemma vorticityLHS2D_rot_shearFlow2D (θ₀ : ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    vorticityLHS2D (separatedFlow (fun s ↦ rotMatrix2D θ₀ * shearMatrix2D s) id)
      (fun w ↦ shearDensity2D w t) z t =
      -1 + (2⁻¹ * t ^ 2) * Real.sin θ₀ + Real.cos θ₀ := by
  have hId : ∀ k : Fin 2, DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ id w k) z :=
    fun k ↦ differentiableAt_pi.mp differentiableAt_id k
  have hA : ∀ s : ℝ, ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun τ ↦ (rotMatrix2D θ₀ * shearMatrix2D τ) i j) s := by
    intro s i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        rotMatrix2D_def, shearMatrix2D_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
  have hA' : ∀ i j : Fin 2,
      DifferentiableAt ℝ
        (fun s ↦ matrixTimeDeriv (fun τ ↦ rotMatrix2D θ₀ * shearMatrix2D τ) s i j) t := by
    intro i j
    have hfun : (fun s ↦ matrixTimeDeriv (fun τ ↦ rotMatrix2D θ₀ * shearMatrix2D τ) s i j) =
        fun s ↦ (Matrix.of ![![0, Real.cos θ₀ * s], ![0, Real.sin θ₀ * s]] :
          Matrix (Fin 2) (Fin 2) ℝ) i j := by
      ext s; rw [matrixTimeDeriv_rot_shearMatrix2D]
    rw [hfun]
    fin_cases i <;> fin_cases j
    · exact differentiableAt_const 0
    · exact differentiableAt_id.const_mul (Real.cos θ₀)
    · exact differentiableAt_const 0
    · exact differentiableAt_id.const_mul (Real.sin θ₀)
  have htd2 : ∀ i : Fin 2,
      (fun w ↦ timeDeriv2Vec
        (separatedFlow (fun s ↦ rotMatrix2D θ₀ * shearMatrix2D s) id) w t i) =
      fun w ↦ separatedFlow
        (matrixTimeDeriv (matrixTimeDeriv (fun s ↦ rotMatrix2D θ₀ * shearMatrix2D s)))
        id w t i := by
    intro i; ext w; rw [timeDeriv2Vec_separatedFlow _ id w t hA hA', separatedFlow_def]
  rw [vorticityLHS2D_def]
  simp only [Fin.sum_univ_two, htd2 0, htd2 1,
    spatialGrad_separatedFlow _ id z t 0 hId,
    spatialGrad_separatedFlow _ id z t 1 hId,
    matrixTimeDeriv2_rot_shearMatrix2D, shearDensity2D_def]
  have hid0 : (fun w : Fin 2 → ℝ ↦ id w 0) = fun w ↦ w 0 := rfl
  have hid1 : (fun w : Fin 2 → ℝ ↦ id w 1) = fun w ↦ w 1 := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [hid0, hid1, spatialGrad_coord 0 z, spatialGrad_coord 1 z]
  simp only [det2Vec_def, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, stdBasisVec_apply, Matrix.mul_apply, rotMatrix2D_def, shearMatrix2D_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    ↓reduceIte, Fin.zero_ne_one, h10]
  linear_combination -(Real.cos_sq_add_sin_sq θ₀)

/-- The pair `(shearFlow2D, shearDensity2D)` is an exact solution to the 2D Euler--Boussinesq
equations on $\mathbb{R}^2$. -/
theorem isEulerBoussinesqSolution2D_shearFlow2D :
    IsEulerBoussinesqSolution2D Set.univ shearFlow2D shearDensity2D := by
  rw [isEulerBoussinesqSolution2D_iff]
  have hId : ∀ z : Fin 2 → ℝ, ∀ k : Fin 2,
      DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ id w k) z :=
    fun z k ↦ differentiableAt_pi.mp differentiableAt_id k
  have hdet_eq : ∀ z : Fin 2 → ℝ, ∀ s : ℝ,
      (jacobianMatrix (fun w ↦ shearFlow2D w s) z).det = 1 := by
    intro z s
    have hfun : (fun w ↦ shearFlow2D w s) = fun w ↦ separatedFlow shearMatrix2D id w s := by
      ext w i; rw [shearFlow2D_def]
    rw [hfun, jacobianMatrix_separatedFlow shearMatrix2D id z s (hId z),
      jacobianMatrix_id, Matrix.mul_one, Matrix.det_fin_two]
    simp only [shearMatrix2D_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z _ t; rw [hdet_eq z t]; exact one_ne_zero
  · intro z _ t
    have hfun : (fun s ↦ (jacobianMatrix (fun w ↦ shearFlow2D w s) z).det) = fun _ ↦ (1 : ℝ) := by
      ext s; exact hdet_eq z s
    rw [hfun, deriv_const]
  · intro z _ t
    have hfun : (fun s ↦ shearDensity2D z s) = fun _ ↦ z 0 := by
      ext s; rw [shearDensity2D_def]
    rw [hfun, deriv_const]
  · intro z _ t
    have hrot0 : rotMatrix2D 0 = 1 := mat2_ext (by simp) (by simp) (by simp) (by simp)
    have hflow0 : shearFlow2D =
        separatedFlow (fun s ↦ rotMatrix2D 0 * shearMatrix2D s) id := by
      ext w s i; simp [shearFlow2D_def, hrot0]
    rw [hflow0, vorticityLHS2D_rot_shearFlow2D 0 z t, Real.sin_zero, Real.cos_zero]
    ring

/-- **Lemma 2.2, Item 3 (2D non-invariance under nontrivial rotations,
`main.tex:304-305`)**: if a constant 2D rotation matrix $R = \mathrm{rotMatrix2D}(\theta_0)$
maps every 2D Euler--Boussinesq solution $(\varphi, \rho)$ on $\mathbb{R}^2$ to another 2D
Euler--Boussinesq solution $(R\varphi, \rho)$, then $\sin \theta_0 = 0$, $\cos \theta_0 = 1$, and
$R = I_2$. -/
theorem lemma_2_2_item3_2D_no_nontrivial_rotation (θ₀ : ℝ)
    (hrot : ∀ (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ → ℝ),
      IsEulerBoussinesqSolution2D Set.univ φ ρ →
        IsEulerBoussinesqSolution2D Set.univ
          (fun z t ↦ (rotMatrix2D θ₀).mulVec (φ z t)) ρ) :
    Real.sin θ₀ = 0 ∧ Real.cos θ₀ = 1 ∧ rotMatrix2D θ₀ = 1 := by
  have hsol := hrot shearFlow2D shearDensity2D isEulerBoussinesqSolution2D_shearFlow2D
  rw [isEulerBoussinesqSolution2D_iff] at hsol
  have hvort := hsol.2.2.2
  have hflow : (fun z t ↦ (rotMatrix2D θ₀).mulVec (shearFlow2D z t)) =
      separatedFlow (fun s ↦ rotMatrix2D θ₀ * shearMatrix2D s) id := by
    ext z t i; rw [shearFlow2D_def, separatedFlow_def, separatedFlow_def, Matrix.mulVec_mulVec]
  rw [hflow] at hvort
  have ht0 := hvort 0 (Set.mem_univ 0) 0
  have ht2 := hvort 0 (Set.mem_univ 0) 2
  rw [vorticityLHS2D_rot_shearFlow2D θ₀ 0 0] at ht0
  rw [vorticityLHS2D_rot_shearFlow2D θ₀ 0 2] at ht2
  have hcos : Real.cos θ₀ = 1 := by linarith
  have hsin : Real.sin θ₀ = 0 := by linarith
  refine ⟨hsin, hcos, mat2_ext (by simp [hcos]) (by simp [hsin]) (by simp [hsin]) (by simp [hcos])⟩

end Papers.arxiv_2309_09692

