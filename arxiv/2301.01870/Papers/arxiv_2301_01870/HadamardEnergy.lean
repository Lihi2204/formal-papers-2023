module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Hadamard Stored-Energy Densities, Fréchet Jacobian, and Quadratic Invariants

This module formalizes the foundational kinematic definitions and stored-energy densities of
Section 1 and Section 2 of Yury Grabovsky and Lev
Truskinovsky, *A class of nonlinear elasticity problems with no local but many global minimizers*
(`arXiv:2301.01870v1`), under standard Lean axioms:

1. **Fréchet Jacobian matrix (`jacobianMatrix`)**: coordinate matrix $(Dy(x))_{ij} =
   (\partial_j y(x))_i$ with action `jacobianMatrix_mulVec`, identity/linear evaluations
   `jacobianMatrix_id` and `jacobianMatrix_mulVec_const`, and Frobenius trace identities.
2. **Hadamard material energy densities (`\eqref{Hadamard}`, `\eqref{Hadamod}`, `\eqref{ex:ener}`,
   `\eqref{linisel}`)**:
   - `nonlinearHadamardEnergy`: $W(\mathbf{F}) = \mu |\mathbf{F}|^2 + h(\det \mathbf{F})$.
   - `modifiedHadamardEnergy`: $W(\mathbf{H}) = g(\mathrm{Tr}\,\mathbf{H}) + \mu |\mathbf{H}|^2$.
   - `linStrain`, `devStrain`, and `hadamardLinearizedEnergy`:
     $W_0(\mathbf{H}) = f(\mathrm{Tr}\,\boldsymbol{\varepsilon}(\mathbf{H})) +
     \mu |\mathrm{dev}(\boldsymbol{\varepsilon}(\mathbf{H}))|^2$.
   - `biQuadraticPotential`:
     $f(\theta) = \min\{\kappa_0 \theta^2, \kappa_0 (\theta - \theta_p)^2 + f_0\}$.
3. **Second principal invariant and strain decomposition (`\eqref{J2inv}`, `\eqref{translation}`)**:
   - `j2Invariant`, `two_mul_j2Invariant_eq_sum_lt`, and `frobInner_devStrain_self`:
     $|\mathrm{dev}(\boldsymbol{\varepsilon}(\mathbf{H}))|^2 =
       \frac{d-1}{d}(\mathrm{Tr}\,\mathbf{H})^2
     + \frac{1}{4}|\mathbf{H} - \mathbf{H}^{\mathsf{T}}|^2 - 2 J_2(\mathbf{H})$.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open scoped Matrix

/-! ### 1. Fréchet Jacobian Matrix Calculus -/

section JacobianMatrix

/-- The $m \times d$ Fréchet Jacobian matrix $(Dy(x))_{ij} = (\partial_j y(x))_i$ of a vector
field $y : (\mathrm{Fin}\, d \to \mathbb{R}) \to (\mathrm{Fin}\, m \to \mathbb{R})$. -/
noncomputable def jacobianMatrix {m d : ℕ} (y : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ y x (Pi.single j 1) i

/-- Definitional formula for `jacobianMatrix`. -/
lemma jacobianMatrix_def {m d : ℕ} (y : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) :
    jacobianMatrix y x = Matrix.of fun i j ↦ fderiv ℝ y x (Pi.single j 1) i := rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =] lemma jacobianMatrix_apply {m d : ℕ} (y : (Fin d → ℝ) → (Fin m → ℝ))
    (x : Fin d → ℝ) (i : Fin m) (j : Fin d) :
    jacobianMatrix y x i j = fderiv ℝ y x (Pi.single j 1) i := rfl

/-- The Jacobian matrix of the zero map vanishes identically. -/
@[simp] lemma jacobianMatrix_zero {m d : ℕ} (x : Fin d → ℝ) :
    jacobianMatrix (fun _ : Fin d → ℝ ↦ (0 : Fin m → ℝ)) x = 0 := by
  ext i j; simp

/-- Action of `jacobianMatrix y x` on a vector `h` agrees with `fderiv ℝ y x h`. -/
theorem jacobianMatrix_mulVec {m d : ℕ} (y : (Fin d → ℝ) → (Fin m → ℝ)) (x h : Fin d → ℝ) :
    jacobianMatrix y x *ᵥ h = fderiv ℝ y x h := by
  have hh : h = ∑ j : Fin d, h j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hh, map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The Jacobian matrix of the identity map on `Fin d → ℝ` is the identity matrix `1`. -/
@[simp, grind =] theorem jacobianMatrix_id {d : ℕ} (x : Fin d → ℝ) :
    jacobianMatrix (id : (Fin d → ℝ) → (Fin d → ℝ)) x = 1 := by
  ext i j; simp [jacobianMatrix_apply, Pi.single_apply, Matrix.one_apply]

/-- The Jacobian matrix of a linear map `z ↦ F *ᵥ z` is `F`. -/
@[simp, grind =] theorem jacobianMatrix_mulVec_const {m d : ℕ} (F : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    jacobianMatrix (fun z : Fin d → ℝ ↦ F *ᵥ z) x = F := by
  ext i j
  have hlin : (fun z : Fin d → ℝ ↦ F *ᵥ z) = (Matrix.mulVecLin F).toContinuousLinearMap := rfl
  rw [jacobianMatrix_apply, hlin, ContinuousLinearMap.fderiv]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Pairing any square matrix `A` with `jacobianMatrix id x` yields `A.trace`. -/
lemma frobInner_jacobianMatrix_id {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    Matrix.frobInner A (jacobianMatrix id x) = A.trace := by
  rw [Matrix.frobInner_def]; simp

/-- For a constant matrix `M : Matrix (Fin m) (Fin d) ℝ` and differentiable `η`,
$\langle M, D\eta(x) \rangle_{\mathrm{F}} = \mathrm{Tr}(D(M^{\mathsf{T}} \eta)(x))$. -/
lemma frobInner_const_mul_jacobianMatrix {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    {η : (Fin d → ℝ) → (Fin m → ℝ)} {x : Fin d → ℝ} (hη : DifferentiableAt ℝ η x) :
    Matrix.frobInner M (jacobianMatrix η x) =
      (jacobianMatrix (fun z ↦ Mᵀ *ᵥ η z) x).trace := by
  have hcomp : HasFDerivAt (fun z ↦ Mᵀ *ᵥ η z)
      ((Matrix.mulVecLin Mᵀ).toContinuousLinearMap.comp (fderiv ℝ η x)) x :=
    (Matrix.mulVecLin Mᵀ).toContinuousLinearMap.hasFDerivAt.comp x hη.hasFDerivAt
  rw [Matrix.frobInner_eq_sum, Matrix.trace]
  simp only [Matrix.diag_apply, jacobianMatrix_apply, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]

end JacobianMatrix

/-! ### 2. Hadamard Energy Densities and Quadratic Strain Decomposition -/

section EnergyDensities

/-- Nonlinear Hadamard energy density $W(\mathbf{F}) = \mu |\mathbf{F}|^2 + h(\det \mathbf{F})$
(`\eqref{Hadamard}`). -/
def nonlinearHadamardEnergy {d : ℕ} (μ : ℝ) (h : ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  μ * Matrix.frobInner F F + h F.det

/-- Definitional formula for `nonlinearHadamardEnergy`. -/
lemma nonlinearHadamardEnergy_def {d : ℕ} (μ : ℝ) (h : ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) :
    nonlinearHadamardEnergy μ h F = μ * Matrix.frobInner F F + h F.det := rfl

/-- Modified Hadamard energy density $W(\mathbf{H}) = g(\mathrm{Tr}\,\mathbf{H}) +
\mu |\mathbf{H}|^2$ (`\eqref{Hadamod}`). -/
def modifiedHadamardEnergy {d : ℕ} (μ : ℝ) (g : ℝ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  g H.trace + μ * Matrix.frobInner H H

/-- Definitional formula for `modifiedHadamardEnergy`. -/
lemma modifiedHadamardEnergy_def {d : ℕ} (μ : ℝ) (g : ℝ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    modifiedHadamardEnergy μ g H = g H.trace + μ * Matrix.frobInner H H := rfl

/-- Linearized infinitesimal strain $\boldsymbol{\varepsilon}(\mathbf{H}) =
\frac{1}{2}(\mathbf{H} + \mathbf{H}^{\mathsf{T}})$ (`\eqref{ex:ener}`). -/
noncomputable def linStrain {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (H + Hᵀ)

/-- Definitional formula for `linStrain`. -/
lemma linStrain_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    linStrain H = (1 / 2 : ℝ) • (H + Hᵀ) := rfl

/-- Deviatoric part $\mathrm{dev}(\boldsymbol{\varepsilon}) = \boldsymbol{\varepsilon} -
\frac{1}{d}(\mathrm{Tr}\,\boldsymbol{\varepsilon})\mathbf{I}$ (`\eqref{ex:ener}`). -/
noncomputable def devStrain (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  linStrain H - ((1 / (d : ℝ)) * (linStrain H).trace) • 1

/-- Definitional formula for `devStrain`. -/
lemma devStrain_def (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) :
    devStrain d H = linStrain H - ((1 / (d : ℝ)) * (linStrain H).trace) • 1 := rfl

/-- Geometrically linearized Hadamard energy density
$W_0(\mathbf{H}) = f(\mathrm{Tr}\,\boldsymbol{\varepsilon}(\mathbf{H})) +
\mu |\mathrm{dev}(\boldsymbol{\varepsilon}(\mathbf{H}))|^2$ (`\eqref{ex:ener}`). -/
noncomputable def hadamardLinearizedEnergy (d : ℕ) (f : ℝ → ℝ) (μ : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  f (linStrain H).trace + μ * Matrix.frobInner (devStrain d H) (devStrain d H)

/-- Definitional formula for `hadamardLinearizedEnergy`. -/
lemma hadamardLinearizedEnergy_def (d : ℕ) (f : ℝ → ℝ) (μ : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    hadamardLinearizedEnergy d f μ H =
      f (linStrain H).trace + μ * Matrix.frobInner (devStrain d H) (devStrain d H) := rfl

/-- Bi-quadratic double-well potential
$f(\theta) = \min\{\kappa_0 \theta^2, \kappa_0 (\theta - \theta_p)^2 + f_0\}$
(`\eqref{linisel}`). -/
def biQuadraticPotential (κ₀ θ_p f₀ θ : ℝ) : ℝ :=
  min (κ₀ * θ ^ 2) (κ₀ * (θ - θ_p) ^ 2 + f₀)

/-- Definitional formula for `biQuadraticPotential`. -/
lemma biQuadraticPotential_def (κ₀ θ_p f₀ θ : ℝ) :
    biQuadraticPotential κ₀ θ_p f₀ θ = min (κ₀ * θ ^ 2) (κ₀ * (θ - θ_p) ^ 2 + f₀) := rfl

/-- Second principal matrix invariant
$J_2(\mathbf{H}) = \frac{1}{2}\big((\mathrm{Tr}\,\mathbf{H})^2 - \mathrm{Tr}(\mathbf{H}^2)\big)$
(`\eqref{J2inv}`). -/
noncomputable def j2Invariant {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (H.trace ^ 2 - (H * H).trace)

/-- Definitional formula for `j2Invariant`. -/
lemma j2Invariant_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    j2Invariant H = (1 / 2 : ℝ) * (H.trace ^ 2 - (H * H).trace) := rfl

/-- The trace of the linearized strain tensor equals the trace of `H`. -/
@[simp] theorem trace_linStrain {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    (linStrain H).trace = H.trace := by
  rw [linStrain, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]; ring

/-- For positive dimension `0 < d`, the deviatoric strain tensor is trace-free. -/
theorem trace_devStrain {d : ℕ} (hd : 0 < d) (H : Matrix (Fin d) (Fin d) ℝ) :
    (devStrain d H).trace = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [devStrain, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  field_simp [hd_ne]; ring

/-- Expansion of `2 * j2Invariant H` as twice the sum of principal $2 \times 2$ minors
$\sum_{i < j} (H_{ii} H_{jj} - H_{ij} H_{ji})$ (`\eqref{J2inv}`). -/
theorem two_mul_j2Invariant_eq_sum_lt {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    2 * j2Invariant H =
      2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ i < j),
        (H i i * H j j - H i j * H j i) := by
  let m : Fin d → Fin d → ℝ := fun i j ↦ H i i * H j j - H i j * H j i
  have htr : H.trace ^ 2 - (H * H).trace = ∑ i : Fin d, ∑ j : Fin d, m i j := by
    rw [sq, Matrix.trace, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, m,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hsplit : ∑ i : Fin d, ∑ j : Fin d, m i j =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ i < j), m i j) +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j < i), m i j) := by
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h1 | rfl | h2
    · simp [h1, not_lt_of_gt h1]
    · simp [m]
    · simp [h2, not_lt_of_gt h2]
  have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j < i), m i j) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ i < j), m i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j <;> simp [h, m]; ring
  rw [j2Invariant]; linarith [htr, hsplit, hswap]

/-- Fundamental quadratic strain decomposition (`\eqref{translation}`):
$$|\mathrm{dev}(\boldsymbol{\varepsilon}(\mathbf{H}))|^2 =
\frac{d-1}{d}(\mathrm{Tr}\,\mathbf{H})^2 + \frac{1}{4}|\mathbf{H} - \mathbf{H}^{\mathsf{T}}|^2 -
2 J_2(\mathbf{H}).$$ -/
theorem frobInner_devStrain_self {d : ℕ} (hd : 0 < d) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (devStrain d H) (devStrain d H) =
      ((d - 1 : ℝ) / d) * H.trace ^ 2 + (1 / 4 : ℝ) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) -
        2 * j2Invariant H := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; set c : ℝ := (1 / (d : ℝ)) * H.trace
  have hht : Matrix.frobInner H Hᵀ = (H * H).trace := by
    rw [Matrix.frobInner_def, Matrix.transpose_transpose]
  have he1 : Matrix.frobInner (linStrain H) (1 : Matrix (Fin d) (Fin d) ℝ) = H.trace := by
    rw [Matrix.frobInner_def, Matrix.transpose_one, Matrix.mul_one, trace_linStrain]
  have h11 : Matrix.frobInner (1 : Matrix (Fin d) (Fin d) ℝ) 1 = d := by
    rw [Matrix.frobInner_def, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one,
      Fintype.card_fin]
  have he_sq : Matrix.frobInner (linStrain H) (linStrain H) =
      (1 / 2 : ℝ) * Matrix.frobInner H H + (1 / 2 : ℝ) * (H * H).trace := by
    rw [linStrain, Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
      Matrix.frobInner_add_self, Matrix.frobInner_transpose, hht]; ring
  have hsub_sq : Matrix.frobInner (H - Hᵀ) (H - Hᵀ) =
      2 * Matrix.frobInner H H - 2 * (H * H).trace := by
    rw [sub_eq_add_neg, Matrix.frobInner_add_self, Matrix.frobInner_neg_right,
      Matrix.frobInner_neg_left, Matrix.frobInner_neg_right, Matrix.frobInner_transpose, hht]; ring
  rw [show devStrain d H = linStrain H + (-c) • (1 : Matrix (Fin d) (Fin d) ℝ) by
      rw [devStrain, trace_linStrain, sub_eq_add_neg, neg_smul],
    Matrix.frobInner_add_self, Matrix.frobInner_smul_right, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_right, he1, h11, he_sq, hsub_sq, j2Invariant]
  dsimp only [c]; field_simp [hd_ne]; ring

end EnergyDensities

end Papers.arxiv_2301_01870
