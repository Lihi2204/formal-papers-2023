module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
   Jean-Christophe Nave, Kai Schneider, "A Characteristic Mapping Method for Vlasov-Poisson with
   Extreme Resolution Properties", arXiv:2311.09379, https://arxiv.org/abs/2311.09379v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave, and Kai Schneider, "A Characteristic Mapping Method for Vlasov--Poisson
with Extreme Resolution Properties", arXiv:2311.09379 (v2), https://arxiv.org/abs/2311.09379v2
(Commun. Comput. Phys., 35 (2024), pp. 905-937, DOI: 10.4208/cicp.OA-2024-0012).
Original paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09379/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Characteristic Mapping Method for 1D+1D Vlasov--Poisson (`arXiv:2311.09379v2`)

This module formalizes the continuous and compositional theory of the Characteristic Mapping Method
(CMM) on two-dimensional phase space $\mathbb{R} \times \mathbb{R}$ from Philipp Krah, Xi-Yuan Yin,
Julius Bergmann, Jean-Christophe Nave, and Kai Schneider, *A Characteristic Mapping Method for
Vlasov--Poisson with Extreme Resolution Properties* (`arXiv:2311.09379v2`), in Lean with standard
axioms.

## Main declarations

* **2D phase-space differential operators**:
  `phaseGrad`, `phaseDot`, `phaseDiv`,
  `phaseSkewGrad`, `jacobianDet2D`,
  `jacobianDet2D_eq_fderiv`, `jacobianDet2D_eq_deriv`,
  `jacobianDet2D_id`, `jacobianDet2D_comp`.
* **Scalar advection and characteristic curves**:
  `IsScalarAdvectionOn`, `IsCharacteristicCurve2DOn`,
  `hasDerivAt_along_characteristic2D`,
  `deriv_along_characteristic2D_eq_zero`,
  `eq_along_characteristic2D`, `eq_init_along_characteristic2D`.
* **Backward characteristic map, pullback representation, and physical bounds preservation**:
  `IsBackwardCharMapOn`,
  `hasDerivAt_backwardCharMap_along_characteristic2D`,
  `backwardCharMap_apply_characteristic2D`,
  `isScalarAdvectionOn_comp_backwardCharMap`,
  `eq_comp_backwardCharMap_of_isScalarAdvectionOn`,
  `backwardCharMap_eq_of_velocity_eqOn`,
  `pullback_eq_of_velocity_eqOn_support`,
  `nonneg_comp_map`, `bounds_comp_map`.
* **2D Liouville variational formula and volume preservation**:
  `hasDerivAt_jacobianDet2D_forwardFlow`,
  `jacobianDet2D_forwardFlow_eq_one`,
  `jacobianDet2D_backwardMap_eq_one`.
* **Vlasov 2D stream function and divergence-free phase-space velocity**:
  `vlasovPhaseVelocity`, `phaseDiv_vlasovPhaseVelocity_eq_zero`,
  `vlasovStreamFunc`, `phaseSkewGrad_vlasovStreamFunc`,
  `phaseDiv_phaseSkewGrad_eq_zero`.
* **Compositional sub-map decomposition and remapping criterion**:
  `composeSubmaps`, `composeSubmaps_nil`,
  `composeSubmaps_cons`, `composeSubmaps_append`,
  `submapJacobianFactors`, `jacobianDet2D_composeSubmaps`,
  `jacobianDetError`, `jacobianDetError_id`,
  `MeetsRemappingCriterion`, `jacobianDet2D_composeSubmaps_bounds`,
  `nonneg_comp_composeSubmaps`, `bounds_comp_composeSubmaps`.
* **Free-streaming Vlasov shear flow and remapping sharpness benchmarks**:
  `freeStreamVelocity`, `freeStreamForwardFlow`,
  `freeStreamBackwardMap`, `isBackwardCharMapOn_freeStreamBackwardMap`,
  `jacobianDet2D_freeStreamForwardFlow`,
  `jacobianDet2D_freeStreamBackwardMap`,
  `composeSubmaps_freeStreamBackwardMap_pair`,
  `perturbedShearSubmap`,
  `meetsRemappingCriterion_perturbedShearSubmap_iff`,
  `jacobianDet2D_composeSubmaps_replicate_perturbedShearSubmap`.

## Source correspondence

* `\label{sec:vp}`, `\label{eq:vlasov-advectb}`:
  `phaseGrad`, `phaseDot`, `phaseDiv`,
  `vlasovPhaseVelocity`, `phaseDiv_vlasovPhaseVelocity_eq_zero`.
* `\label{sec:CMM}`,
  `\label{eq-def:characteristic_curve}`:
  `IsScalarAdvectionOn`, `IsCharacteristicCurve2DOn`,
  `hasDerivAt_along_characteristic2D`,
  `deriv_along_characteristic2D_eq_zero`,
  `eq_along_characteristic2D`, `eq_init_along_characteristic2D`,
  `hasDerivAt_jacobianDet2D_forwardFlow`,
  `jacobianDet2D_forwardFlow_eq_one`,
  `jacobianDet2D_backwardMap_eq_one`.
* `\label{eq-def:CMM-map}`, `\label{subsec:advect-distr-func}`:
  `IsBackwardCharMapOn`, `backwardCharMap_apply_characteristic2D`,
  `isScalarAdvectionOn_comp_backwardCharMap`,
  `eq_comp_backwardCharMap_of_isScalarAdvectionOn`,
  `vlasovStreamFunc`, `phaseSkewGrad_vlasovStreamFunc`,
  `phaseDiv_phaseSkewGrad_eq_zero`.
* `\label{subsec:periodify}`:
  `backwardCharMap_eq_of_velocity_eqOn`,
  `pullback_eq_of_velocity_eqOn_support`.
* `\label{eq:remapping}`, `\label{sec:conclusion}`:
  `composeSubmaps`, `jacobianDet2D_composeSubmaps`,
  `jacobianDetError`, `jacobianDetError_id`,
  `MeetsRemappingCriterion`, `jacobianDet2D_composeSubmaps_bounds`,
  `nonneg_comp_map`, `bounds_comp_map`,
  `nonneg_comp_composeSubmaps`, `bounds_comp_composeSubmaps`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_09379

/-! ### 2D Phase-Space Differential Operators and Jacobian Determinant -/

section DifferentialOperators

/-- Phase-space gradient $\nabla^{\mathbf{u}} \theta(x, v) = (\partial_x \theta, \partial_v \theta)$
of a scalar function $\theta : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ at $z = (x, v)$. -/
def phaseGrad (θ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun x ↦ θ (x, z.2)) z.1, deriv (fun v ↦ θ (z.1, v)) z.2)

/-- Unfolding identity for `phaseGrad`. -/
theorem phaseGrad_def (θ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    phaseGrad θ z = (deriv (fun x ↦ θ (x, z.2)) z.1, deriv (fun v ↦ θ (z.1, v)) z.2) := by
  rfl

@[simp, grind =]
theorem phaseGrad_fst (θ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (phaseGrad θ z).1 = deriv (fun x ↦ θ (x, z.2)) z.1 := by
  rfl

@[simp, grind =]
theorem phaseGrad_snd (θ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (phaseGrad θ z).2 = deriv (fun v ↦ θ (z.1, v)) z.2 := by
  rfl

/-- Standard Euclidean dot product $u_1 w_1 + u_2 w_2$ on 2D phase space $\mathbb{R} \times
\mathbb{R}$. -/
def phaseDot (u w : ℝ × ℝ) : ℝ :=
  u.1 * w.1 + u.2 * w.2

/-- Unfolding identity for `phaseDot`. -/
theorem phaseDot_def (u w : ℝ × ℝ) :
    phaseDot u w = u.1 * w.1 + u.2 * w.2 := by
  rfl

@[simp, grind =]
theorem phaseDot_mk (u₁ u₂ w₁ w₂ : ℝ) :
    phaseDot (u₁, u₂) (w₁, w₂) = u₁ * w₁ + u₂ * w₂ := by
  rfl

@[simp]
theorem phaseDot_zero_left (w : ℝ × ℝ) : phaseDot 0 w = 0 := by
  simp [phaseDot_def]

@[simp]
theorem phaseDot_zero_right (u : ℝ × ℝ) : phaseDot u 0 = 0 := by
  simp [phaseDot_def]

/-- Commutativity of the 2D phase-space dot product. -/
theorem phaseDot_comm (u w : ℝ × ℝ) : phaseDot u w = phaseDot w u := by
  simp only [phaseDot_def]
  ring

/-- Phase-space divergence $\nabla^{\mathbf{u}} \cdot u(x, v) = \partial_x u_1 + \partial_v u_2$
of a 2D vector field $u : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$. -/
def phaseDiv (u : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ (u (x, z.2)).1) z.1 + deriv (fun v ↦ (u (z.1, v)).2) z.2

/-- Unfolding identity for `phaseDiv`. -/
theorem phaseDiv_def (u : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    phaseDiv u z = deriv (fun x ↦ (u (x, z.2)).1) z.1 + deriv (fun v ↦ (u (z.1, v)).2) z.2 := by
  rfl

/-- Two-dimensional Hamiltonian skew-gradient
$\nabla^{\mathbf{u}} \times (\psi \mathbf{e}_z) = (\partial_v \psi, -\partial_x \psi)$ generating
an incompressible phase-space velocity field from a scalar stream function $\psi$. -/
def phaseSkewGrad (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun v ↦ ψ (z.1, v)) z.2, -deriv (fun x ↦ ψ (x, z.2)) z.1)

/-- Unfolding identity for `phaseSkewGrad`. -/
theorem phaseSkewGrad_def (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    phaseSkewGrad ψ z = (deriv (fun v ↦ ψ (z.1, v)) z.2, -deriv (fun x ↦ ψ (x, z.2)) z.1) := by
  rfl

@[simp, grind =]
theorem phaseSkewGrad_fst (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (phaseSkewGrad ψ z).1 = deriv (fun v ↦ ψ (z.1, v)) z.2 := by
  rfl

@[simp, grind =]
theorem phaseSkewGrad_snd (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (phaseSkewGrad ψ z).2 = -deriv (fun x ↦ ψ (x, z.2)) z.1 := by
  rfl

/-- Orthogonality of the skew-gradient velocity field $\nabla^{\mathbf{u}} \times (\psi
\mathbf{e}_z)$ and the gradient $\nabla^{\mathbf{u}} \psi$ at every phase-space point. -/
@[simp]
theorem phaseDot_phaseSkewGrad_phaseGrad (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    phaseDot (phaseSkewGrad ψ z) (phaseGrad ψ z) = 0 := by
  simp only [phaseDot_def, phaseSkewGrad_fst, phaseSkewGrad_snd, phaseGrad_fst, phaseGrad_snd]
  ring

/-- Partial derivative in the first coordinate expressed via the Fréchet derivative along
$(1, 0)$. -/
private lemma deriv_fst_slice_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    deriv (fun x ↦ f (x, z.2)) z.1 = fderiv ℝ f z (1, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

/-- Partial derivative in the second coordinate expressed via the Fréchet derivative along
$(0, 1)$. -/
private lemma deriv_snd_slice_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    deriv (fun v ↦ f (z.1, v)) z.2 = fderiv ℝ f z (0, 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

/-- Decomposition of any vector $w \in \mathbb{R} \times \mathbb{R}$ in the standard basis
$(1, 0), (0, 1)$. -/
private lemma prod_eq_smul_basis (w : ℝ × ℝ) :
    w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp

/-- For a scalar function $\theta$ differentiable at $z$, `phaseGrad θ z` agrees with the Fréchet
derivative evaluated on $(1, 0)$ and $(0, 1)$. -/
theorem phaseGrad_eq_fderiv {θ : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hθ : DifferentiableAt ℝ θ z) :
    phaseGrad θ z = (fderiv ℝ θ z (1, 0), fderiv ℝ θ z (0, 1)) := by
  rw [phaseGrad_def, deriv_fst_slice_eq_fderiv hθ, deriv_snd_slice_eq_fderiv hθ]

/-- Directional Fréchet derivative of a differentiable scalar function $\theta$ at $z$ equals the
dot product `phaseDot w (phaseGrad θ z)`. -/
theorem fderiv_apply_eq_phaseDot_phaseGrad {θ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hθ : DifferentiableAt ℝ θ z) (w : ℝ × ℝ) :
    fderiv ℝ θ z w = phaseDot w (phaseGrad θ z) := by
  conv_lhs => rw [prod_eq_smul_basis w]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    phaseGrad_eq_fderiv hθ]
  simp [phaseDot_def]

/-- For a vector field $u$ differentiable at $z$, `phaseDiv u z` equals the trace
`(fderiv ℝ u z (1, 0)).1 + (fderiv ℝ u z (0, 1)).2` of its Fréchet derivative. -/
theorem phaseDiv_eq_fderiv {u : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) :
    phaseDiv u z = (fderiv ℝ u z (1, 0)).1 + (fderiv ℝ u z (0, 1)).2 := by
  have hu₁ : HasDerivAt (fun x ↦ (u (x, z.2)).1) (fderiv ℝ u z (1, 0)).1 z.1 := by
    have h := hu.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.1 h
  have hu₂ : HasDerivAt (fun v ↦ (u (z.1, v)).2) (fderiv ℝ u z (0, 1)).2 z.2 := by
    have h := hu.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.2 h
  rw [phaseDiv_def, hu₁.deriv, hu₂.deriv]

/-- For a stream function $\psi$ differentiable at $z$, `phaseSkewGrad ψ z` agrees with
`(fderiv ℝ ψ z (0, 1), -fderiv ℝ ψ z (1, 0))`. -/
theorem phaseSkewGrad_eq_fderiv {ψ : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ z) :
    phaseSkewGrad ψ z = (fderiv ℝ ψ z (0, 1), -fderiv ℝ ψ z (1, 0)) := by
  rw [phaseSkewGrad_def, deriv_snd_slice_eq_fderiv hψ, deriv_fst_slice_eq_fderiv hψ]

@[simp]
theorem phaseGrad_fst_proj (z : ℝ × ℝ) : phaseGrad Prod.fst z = (1, 0) := by
  rw [phaseGrad_eq_fderiv differentiableAt_fst]
  simp [fderiv_fst]

@[simp]
theorem phaseGrad_snd_proj (z : ℝ × ℝ) : phaseGrad Prod.snd z = (0, 1) := by
  rw [phaseGrad_eq_fderiv differentiableAt_snd]
  simp [fderiv_snd]

/-- Linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)` used to compute 2D linear determinants. -/
private def prodEquivFinTwo : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p i := if i = 0 then p.1 else p.2
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  invFun f := (f 0, f 1)
  left_inv p := by ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

/-- Explicit $2 \times 2$ formula for the determinant of any $\mathbb{R}$-linear endomorphism of
$\mathbb{R} \times \mathbb{R}$. -/
private lemma linearMap_det_prod_eq (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun prodEquivFinTwo
  have hb0 : b 0 = (1, 0) := by
    simp [b, prodEquivFinTwo]
  have hb1 : b 1 = (0, 1) := by
    simp [b, prodEquivFinTwo]
  have hrepr0 : ∀ p : ℝ × ℝ, b.repr p 0 = p.1 := fun p ↦ by
    simp [b, prodEquivFinTwo]
  have hrepr1 : ∀ p : ℝ × ℝ, b.repr p 1 = p.2 := fun p ↦ by
    simp [b, prodEquivFinTwo]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, hrepr0, hrepr1]

/-- Jacobian determinant $\det(\nabla F(z))$ of a phase-space map
$F : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ at $z$, defined as the linear
map determinant of its Fréchet derivative `fderiv ℝ F z`. -/
def jacobianDet2D (F : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ F z).toLinearMap

/-- Unfolding identity for `jacobianDet2D`. -/
theorem jacobianDet2D_def (F : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    jacobianDet2D F z = LinearMap.det (fderiv ℝ F z).toLinearMap := by
  rfl

/-- Explicit $2 \times 2$ Fréchet derivative formula for `jacobianDet2D`. -/
theorem jacobianDet2D_eq_fderiv (F : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    jacobianDet2D F z =
      (fderiv ℝ F z (1, 0)).1 * (fderiv ℝ F z (0, 1)).2 -
        (fderiv ℝ F z (0, 1)).1 * (fderiv ℝ F z (1, 0)).2 :=
  linearMap_det_prod_eq (fderiv ℝ F z).toLinearMap

/-- Coordinate partial-derivative formula
$\det(\nabla F) = \partial_x F_1 \, \partial_v F_2 - \partial_v F_1 \, \partial_x F_2$
for a phase-space map $F$ differentiable at $z$. -/
theorem jacobianDet2D_eq_deriv {F : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hF : DifferentiableAt ℝ F z) :
    jacobianDet2D F z =
      deriv (fun x ↦ (F (x, z.2)).1) z.1 * deriv (fun v ↦ (F (z.1, v)).2) z.2 -
        deriv (fun v ↦ (F (z.1, v)).1) z.2 * deriv (fun x ↦ (F (x, z.2)).2) z.1 := by
  have hx1 : HasDerivAt (fun x ↦ (F (x, z.2)).1) (fderiv ℝ F z (1, 0)).1 z.1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.1
      (hF.hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)))
  have hv1 : HasDerivAt (fun v ↦ (F (z.1, v)).1) (fderiv ℝ F z (0, 1)).1 z.2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.2
      (hF.hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)))
  have hx2 : HasDerivAt (fun x ↦ (F (x, z.2)).2) (fderiv ℝ F z (1, 0)).2 z.1 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.1
      (hF.hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)))
  have hv2 : HasDerivAt (fun v ↦ (F (z.1, v)).2) (fderiv ℝ F z (0, 1)).2 z.2 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.2
      (hF.hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)))
  rw [jacobianDet2D_eq_fderiv, hx1.deriv, hv2.deriv, hv1.deriv, hx2.deriv]

/-- The Jacobian determinant of the identity map on $\mathbb{R} \times \mathbb{R}$ is $1$. -/
@[simp]
theorem jacobianDet2D_id (z : ℝ × ℝ) : jacobianDet2D id z = 1 := by
  rw [jacobianDet2D_def, fderiv_id]
  exact LinearMap.det_id

/-- Chain-rule multiplicativity
$\det(\nabla(G \circ F)(z)) = \det(\nabla G(F(z))) \det(\nabla F(z))$ for composable differentiable
maps on $\mathbb{R} \times \mathbb{R}$. -/
theorem jacobianDet2D_comp {G F : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G (F z)) (hF : DifferentiableAt ℝ F z) :
    jacobianDet2D (G ∘ F) z = jacobianDet2D G (F z) * jacobianDet2D F z := by
  rw [jacobianDet2D_def, jacobianDet2D_def, jacobianDet2D_def, fderiv_comp z hG hF]
  exact LinearMap.det_comp (fderiv ℝ G (F z)).toLinearMap (fderiv ℝ F z).toLinearMap

/-- If $G$ is a global left inverse to $F$, $F$ is differentiable at $z$, and $G$ is differentiable
at $F(z)$, then $\det(\nabla G(F(z))) \det(\nabla F(z)) = 1$. -/
theorem jacobianDet2D_leftInv_mul_eq_one {G F : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G (F z)) (hF : DifferentiableAt ℝ F z) (hGF : ∀ w, G (F w) = w) :
    jacobianDet2D G (F z) * jacobianDet2D F z = 1 := by
  have hcomp : G ∘ F = id := funext hGF
  rw [← jacobianDet2D_comp hG hF, hcomp, jacobianDet2D_id]

end DifferentialOperators

/-! ### Scalar Advection Equation and Characteristic Curves -/

section ScalarAdvection

/-- Constancy of any real-valued function on a convex set $I \subseteq \mathbb{R}$ whose derivative
vanishes at every point of $I$. -/
private lemma eq_of_hasDerivAt_zero_on_convex {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg : ∀ s ∈ I, HasDerivAt g 0 s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    g t₁ = g t₂ := by
  have hnorm : ‖g t₁ - g t₂‖ ≤ 0 * ‖t₁ - t₂‖ :=
    hI.norm_image_sub_le_of_norm_deriv_le (fun s hs ↦ (hg s hs).differentiableAt)
      (fun s hs ↦ by rw [(hg s hs).deriv, norm_zero]) ht₂ ht₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- Classical solution predicate on a time set $I \subseteq \mathbb{R}$ for the 2D scalar advection
initial-value problem $\partial_t \theta + u \cdot \nabla^{\mathbf{u}} \theta = 0$ with initial
condition $\theta(0, z) = \theta_0(z)$. -/
def IsScalarAdvectionOn (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (θ : ℝ → ℝ × ℝ → ℝ) (θ₀ : ℝ × ℝ → ℝ) : Prop :=
  (∀ z, θ 0 z = θ₀ z) ∧
    ∀ t ∈ I, ∀ z,
      DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) ↦ θ p.1 p.2) (t, z) ∧
        deriv (fun s ↦ θ s z) t + phaseDot (u t z) (phaseGrad (θ t) z) = 0

/-- Unfolding identity for `IsScalarAdvectionOn`. -/
theorem isScalarAdvectionOn_def (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (θ : ℝ → ℝ × ℝ → ℝ) (θ₀ : ℝ × ℝ → ℝ) :
    IsScalarAdvectionOn u I θ θ₀ =
      ((∀ z, θ 0 z = θ₀ z) ∧
        ∀ t ∈ I, ∀ z,
          DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) ↦ θ p.1 p.2) (t, z) ∧
            deriv (fun s ↦ θ s z) t + phaseDot (u t z) (phaseGrad (θ t) z) = 0) := by
  rfl

@[simp, grind =]
theorem isScalarAdvectionOn_iff (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (θ : ℝ → ℝ × ℝ → ℝ) (θ₀ : ℝ × ℝ → ℝ) :
    IsScalarAdvectionOn u I θ θ₀ ↔
      (∀ z, θ 0 z = θ₀ z) ∧
        ∀ t ∈ I, ∀ z,
          DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) ↦ θ p.1 p.2) (t, z) ∧
            deriv (fun s ↦ θ s z) t + phaseDot (u t z) (phaseGrad (θ t) z) = 0 := by
  exact Iff.rfl

/-- Characteristic curve predicate on $I \subseteq \mathbb{R}$ for the 2D phase-space ODE
$\dot{\gamma}(t) = u(t, \gamma(t))$ with $\gamma(t_0) = z_0$. -/
def IsCharacteristicCurve2DOn (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (t₀ : ℝ) (z₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  γ t₀ = z₀ ∧ ∀ t ∈ I, HasDerivAt γ (u t (γ t)) t

/-- Unfolding identity for `IsCharacteristicCurve2DOn`. -/
theorem isCharacteristicCurve2DOn_def (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (t₀ : ℝ) (z₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) :
    IsCharacteristicCurve2DOn u I t₀ z₀ γ =
      (γ t₀ = z₀ ∧ ∀ t ∈ I, HasDerivAt γ (u t (γ t)) t) := by
  rfl

@[simp, grind =]
theorem isCharacteristicCurve2DOn_iff (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (t₀ : ℝ) (z₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) :
    IsCharacteristicCurve2DOn u I t₀ z₀ γ ↔
      γ t₀ = z₀ ∧ ∀ t ∈ I, HasDerivAt γ (u t (γ t)) t := by
  exact Iff.rfl

/-- Chain rule along characteristic curves: if $\theta$ solves the 2D scalar advection equation
under velocity field $u$ on $I$ and $\gamma$ is a characteristic curve of $u$ on $I$, then
$s \mapsto \theta(s, \gamma(s))$ has derivative $0$ at every $t \in I$. -/
theorem hasDerivAt_along_characteristic2D {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ} {t₀ t : ℝ} {z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hθ : IsScalarAdvectionOn u I θ θ₀) (hγ : IsCharacteristicCurve2DOn u I t₀ z₀ γ)
    (ht : t ∈ I) :
    HasDerivAt (fun s ↦ θ s (γ s)) 0 t := by
  let Θ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ θ p.1 p.2
  obtain ⟨hDiff, hPDE⟩ := hθ.2 t ht (γ t)
  have h_time : deriv (fun s ↦ θ s (γ t)) t = fderiv ℝ Θ (t, γ t) (1, (0, 0)) := by
    have h := hDiff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (γ t)))
    simpa [Function.comp_def, Θ, Prod.mk_zero_zero] using h.deriv
  have h_x : (phaseGrad (θ t) (γ t)).1 = fderiv ℝ Θ (t, γ t) (0, (1, 0)) := by
    have h := hDiff.hasFDerivAt.comp_hasDerivAt (γ t).1
      ((hasDerivAt_const (γ t).1 t).prodMk
        ((hasDerivAt_id' (γ t).1).prodMk (hasDerivAt_const (γ t).1 (γ t).2)))
    simpa [Function.comp_def, Θ] using h.deriv
  have h_v : (phaseGrad (θ t) (γ t)).2 = fderiv ℝ Θ (t, γ t) (0, (0, 1)) := by
    have h := hDiff.hasFDerivAt.comp_hasDerivAt (γ t).2
      ((hasDerivAt_const (γ t).2 t).prodMk
        ((hasDerivAt_const (γ t).2 (γ t).1).prodMk (hasDerivAt_id' (γ t).2)))
    simpa [Function.comp_def, Θ] using h.deriv
  have h_comp : HasDerivAt (fun s ↦ θ s (γ s)) (fderiv ℝ Θ (t, γ t) (1, u t (γ t))) t := by
    have h := hDiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hγ.2 t ht))
    simpa [Function.comp_def, Θ] using h
  have h_decomp : ((1 : ℝ), u t (γ t)) =
      ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
        (u t (γ t)).1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
        (u t (γ t)).2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  have h_zero : fderiv ℝ Θ (t, γ t) (1, u t (γ t)) = 0 := by
    rw [h_decomp, ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul]
    rw [← h_time, ← h_x, ← h_v, ← hPDE]
    simp [phaseDot_def, add_assoc]
  exact h_zero ▸ h_comp

/-- The scalar time derivative $\frac{\mathrm{d}}{\mathrm{d}t} \theta(t, \gamma(t))$ vanishes along
any characteristic curve on $I$. -/
theorem deriv_along_characteristic2D_eq_zero {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ} {t₀ t : ℝ} {z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hθ : IsScalarAdvectionOn u I θ θ₀) (hγ : IsCharacteristicCurve2DOn u I t₀ z₀ γ)
    (ht : t ∈ I) :
    deriv (fun s ↦ θ s (γ s)) t = 0 :=
  (hasDerivAt_along_characteristic2D hθ hγ ht).deriv

/-- Invariance of an advected scalar field between any two times $t_0, t \in I$ along a
characteristic curve on a convex time domain $I$. -/
theorem eq_along_characteristic2D {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ} {t₀ t : ℝ} {z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hθ : IsScalarAdvectionOn u I θ θ₀) (hγ : IsCharacteristicCurve2DOn u I t₀ z₀ γ)
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    θ t (γ t) = θ t₀ z₀ := by
  have hconst := eq_of_hasDerivAt_zero_on_convex hI
    (fun s hs ↦ hasDerivAt_along_characteristic2D hθ hγ hs) ht ht₀
  simpa [hγ.1] using hconst

/-- Invariance along characteristics starting at $t = 0$: if $I$ is convex with $0, t \in I$, then
$\theta(t, \gamma(t)) = \theta_0(z_0)$ for every characteristic curve $\gamma$ with
$\gamma(0) = z_0$. -/
theorem eq_init_along_characteristic2D {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ} {t : ℝ} {z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hθ : IsScalarAdvectionOn u I θ θ₀) (hγ : IsCharacteristicCurve2DOn u I 0 z₀ γ)
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) :
    θ t (γ t) = θ₀ z₀ := by
  rw [eq_along_characteristic2D hθ hγ hI h0 ht, hθ.1 z₀]

end ScalarAdvection

/-! ### Backward Characteristic Map, Pullback Representation, and Bounds Preservation -/

section BackwardCharMap

/-- Classical solution predicate on $I \subseteq \mathbb{R}$ for the 2D backward characteristic map
PDE $\partial_t X + (u \cdot \nabla^{\mathbf{u}}) X = 0$ with identity initial condition
$X(0, z) = z$, formulated componentwise on $X = (X_1, X_2)$. -/
def IsBackwardCharMapOn (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsScalarAdvectionOn u I (fun t z ↦ (X t z).1) Prod.fst ∧
    IsScalarAdvectionOn u I (fun t z ↦ (X t z).2) Prod.snd

/-- Unfolding identity for `IsBackwardCharMapOn`. -/
theorem isBackwardCharMapOn_def (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → ℝ × ℝ) :
    IsBackwardCharMapOn u I X =
      (IsScalarAdvectionOn u I (fun t z ↦ (X t z).1) Prod.fst ∧
        IsScalarAdvectionOn u I (fun t z ↦ (X t z).2) Prod.snd) := by
  rfl

@[simp, grind =]
theorem isBackwardCharMapOn_iff (u : ℝ → ℝ × ℝ → ℝ × ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → ℝ × ℝ) :
    IsBackwardCharMapOn u I X ↔
      IsScalarAdvectionOn u I (fun t z ↦ (X t z).1) Prod.fst ∧
        IsScalarAdvectionOn u I (fun t z ↦ (X t z).2) Prod.snd := by
  exact Iff.rfl

/-- At $t = 0$, any backward characteristic map equals the identity map on $\mathbb{R} \times
\mathbb{R}$. -/
theorem IsBackwardCharMapOn.zero_apply {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → ℝ × ℝ} (hX : IsBackwardCharMapOn u I X) (z : ℝ × ℝ) :
    X 0 z = z :=
  Prod.ext (hX.1.1 z) (hX.2.1 z)

/-- Joint space-time differentiability of a backward characteristic map at $(t, z)$ for $t \in I$.
-/
theorem IsBackwardCharMapOn.differentiableAt {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → ℝ × ℝ} {t : ℝ} (hX : IsBackwardCharMapOn u I X) (ht : t ∈ I)
    (z : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) ↦ X p.1 p.2) (t, z) :=
  (hX.1.2 t ht z).1.prodMk (hX.2.2 t ht z).1

/-- Time-derivative constancy $\frac{\mathrm{d}}{\mathrm{d}t} X(t, \gamma(t)) = 0$ of the backward
characteristic map along any characteristic curve $\gamma$ on $I$. -/
theorem hasDerivAt_backwardCharMap_along_characteristic2D {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → ℝ × ℝ} {t₀ t : ℝ} {z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hX : IsBackwardCharMapOn u I X) (hγ : IsCharacteristicCurve2DOn u I t₀ z₀ γ)
    (ht : t ∈ I) :
    HasDerivAt (fun s ↦ X s (γ s)) 0 t := by
  have h := (hasDerivAt_along_characteristic2D hX.1 hγ ht).prodMk
    (hasDerivAt_along_characteristic2D hX.2 hγ ht)
  simpa [Prod.mk_zero_zero] using h

/-- Foot-of-characteristic recovery: if $X$ solves the backward characteristic map equation on a
convex time set $I$ containing $0$, and $\gamma$ is a characteristic curve starting at
$\gamma(0) = z_0$, then $X(t, \gamma(t)) = z_0$ for all $t \in I$. -/
theorem backwardCharMap_apply_characteristic2D {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → ℝ × ℝ} {t : ℝ} {z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hX : IsBackwardCharMapOn u I X) (hγ : IsCharacteristicCurve2DOn u I 0 z₀ γ)
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) :
    X t (γ t) = z₀ :=
  Prod.ext (eq_init_along_characteristic2D hX.1 hγ hI h0 ht)
    (eq_init_along_characteristic2D hX.2 hγ hI h0 ht)

/-- Chain-rule helper for `deriv (θ₀ ∘ g)` in 2D phase space. -/
private lemma deriv_comp_phaseGrad {θ₀ : ℝ × ℝ → ℝ} {g : ℝ → ℝ × ℝ} {s : ℝ}
    (hθ₀ : DifferentiableAt ℝ θ₀ (g s))
    (hg₁ : DifferentiableAt ℝ (fun τ ↦ (g τ).1) s)
    (hg₂ : DifferentiableAt ℝ (fun τ ↦ (g τ).2) s) :
    deriv (fun τ ↦ θ₀ (g τ)) s =
      (phaseGrad θ₀ (g s)).1 * deriv (fun τ ↦ (g τ).1) s +
        (phaseGrad θ₀ (g s)).2 * deriv (fun τ ↦ (g τ).2) s := by
  have hg : HasDerivAt g (deriv (fun τ ↦ (g τ).1) s, deriv (fun τ ↦ (g τ).2) s) s :=
    hg₁.hasDerivAt.prodMk hg₂.hasDerivAt
  have hcomp := hθ₀.hasFDerivAt.comp_hasDerivAt s hg
  change deriv (θ₀ ∘ g) s = _
  rw [hcomp.deriv, fderiv_apply_eq_phaseDot_phaseGrad hθ₀, phaseDot_comm]
  simp [phaseDot_def]

/-- Pullback solution theorem for CMM: if $X$ is a backward characteristic map for $u$ on $I$ and
$\theta_0 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is differentiable, then the pullback
$\theta(t, z) := \theta_0(X(t, z))$ solves the scalar advection equation with initial data
$\theta_0$. -/
theorem isScalarAdvectionOn_comp_backwardCharMap {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → ℝ × ℝ} {θ₀ : ℝ × ℝ → ℝ}
    (hX : IsBackwardCharMapOn u I X) (hθ₀ : Differentiable ℝ θ₀) :
    IsScalarAdvectionOn u I (fun t z ↦ θ₀ (X t z)) θ₀ := by
  refine ⟨fun z ↦ by dsimp; rw [hX.zero_apply], fun t ht z ↦ ?_⟩
  obtain ⟨hDiff₁, hPDE₁⟩ := hX.1.2 t ht z
  obtain ⟨hDiff₂, hPDE₂⟩ := hX.2.2 t ht z
  have hDiffX : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) ↦ X p.1 p.2) (t, z) :=
    hDiff₁.prodMk hDiff₂
  refine ⟨(hθ₀ (X t z)).comp (t, z) hDiffX, ?_⟩
  have ht_emb : DifferentiableAt ℝ (fun s : ℝ ↦ (s, z)) t :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z)
  have hx_emb : DifferentiableAt ℝ (fun x : ℝ ↦ (t, (x, z.2))) z.1 :=
    (differentiableAt_const t).prodMk
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z.2))
  have hv_emb : DifferentiableAt ℝ (fun v : ℝ ↦ (t, (z.1, v))) z.2 :=
    (differentiableAt_const t).prodMk
      ((differentiableAt_const z.1).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have ht₁ : DifferentiableAt ℝ (fun s ↦ (X s z).1) t := by
    simpa [Function.comp_def] using hDiff₁.comp t ht_emb
  have ht₂ : DifferentiableAt ℝ (fun s ↦ (X s z).2) t := by
    simpa [Function.comp_def] using hDiff₂.comp t ht_emb
  have hx₁ : DifferentiableAt ℝ (fun x ↦ (X t (x, z.2)).1) z.1 := by
    simpa [Function.comp_def] using hDiff₁.comp z.1 hx_emb
  have hx₂ : DifferentiableAt ℝ (fun x ↦ (X t (x, z.2)).2) z.1 := by
    simpa [Function.comp_def] using hDiff₂.comp z.1 hx_emb
  have hv₁ : DifferentiableAt ℝ (fun v ↦ (X t (z.1, v)).1) z.2 := by
    simpa [Function.comp_def] using hDiff₁.comp z.2 hv_emb
  have hv₂ : DifferentiableAt ℝ (fun v ↦ (X t (z.1, v)).2) z.2 := by
    simpa [Function.comp_def] using hDiff₂.comp z.2 hv_emb
  have h_dt := deriv_comp_phaseGrad (g := fun s ↦ X s z) (hθ₀ (X t z)) ht₁ ht₂
  have h_dx := deriv_comp_phaseGrad (g := fun x ↦ X t (x, z.2)) (hθ₀ (X t z)) hx₁ hx₂
  have h_dv := deriv_comp_phaseGrad (g := fun v ↦ X t (z.1, v)) (hθ₀ (X t z)) hv₁ hv₂
  simp only [phaseDot_def, phaseGrad_fst, phaseGrad_snd] at hPDE₁ hPDE₂ ⊢
  rw [h_dt, h_dx, h_dv]
  linear_combination (phaseGrad θ₀ (X t z)).1 * hPDE₁ + (phaseGrad θ₀ (X t z)).2 * hPDE₂

/-- Uniqueness of scalar advection via the backward characteristic map: if $\theta$ solves scalar
advection with initial condition $\theta_0$, $X$ solves the backward characteristic map equation on
convex $I$ ($0 \in I$), and $(t, z)$ is reached at time $t \in I$ by a characteristic curve
$\gamma$ starting at $t = 0$, then $\theta(t, z) = \theta_0(X(t, z))$. -/
theorem eq_comp_backwardCharMap_of_isScalarAdvectionOn {u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ} {X : ℝ → ℝ × ℝ → ℝ × ℝ}
    {t : ℝ} {z z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hθ : IsScalarAdvectionOn u I θ θ₀) (hX : IsBackwardCharMapOn u I X)
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hγ : IsCharacteristicCurve2DOn u I 0 z₀ γ) (hγt : γ t = z) :
    θ t z = θ₀ (X t z) := by
  have hθz : θ t z = θ₀ z₀ := hγt ▸ eq_init_along_characteristic2D hθ hγ hI h0 ht
  have hXz : X t z = z₀ := hγt ▸ backwardCharMap_apply_characteristic2D hX hγ hI h0 ht
  rw [hθz, hXz]

/-- Velocity-periodization localization on unmodified phase-space strips: if a modified velocity
field $u$ agrees with an exact velocity field $u_{\mathrm{exact}}$ on
$S \subseteq \mathbb{R} \times \mathbb{R}$, then at any $(t, z)$ reached by a characteristic curve
$\gamma$ of $u_{\mathrm{exact}}$ remaining inside $S$ on convex $I$ ($0 \in I$), the backward maps
$X$ and $X_{\mathrm{exact}}$ coincide: $X(t, z) = X_{\mathrm{exact}}(t, z)$. -/
theorem backwardCharMap_eq_of_velocity_eqOn {u uExact : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {S : Set (ℝ × ℝ)} {X XExact : ℝ → ℝ × ℝ → ℝ × ℝ} {t : ℝ} {z z₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hX : IsBackwardCharMapOn u I X) (hXExact : IsBackwardCharMapOn uExact I XExact)
    (heq : ∀ s ∈ I, ∀ w ∈ S, u s w = uExact s w)
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hγ : IsCharacteristicCurve2DOn uExact I 0 z₀ γ) (hγS : ∀ s ∈ I, γ s ∈ S) (hγt : γ t = z) :
    X t z = XExact t z := by
  have hγ_u : IsCharacteristicCurve2DOn u I 0 z₀ γ :=
    ⟨hγ.1, fun s hs ↦ by rw [heq s hs (γ s) (hγS s hs)]; exact hγ.2 s hs⟩
  have h₁ : X t z = z₀ := hγt ▸ backwardCharMap_apply_characteristic2D hX hγ_u hI h0 ht
  have h₂ : XExact t z = z₀ := hγt ▸ backwardCharMap_apply_characteristic2D hXExact hγ hI h0 ht
  rw [h₁, h₂]

/-- Exact zero pullback error under velocity periodization outside an invariant support strip $S$:
if $u$ and $u_{\mathrm{exact}}$ agree on $S$ and at $(t, z)$ either $(t, z)$ is reached by an
$S$-confined characteristic of $u_{\mathrm{exact}}$ or both backward maps land outside
$\{w \mid f_0(w) \neq 0\}$, then $f_0(X(t, z)) = f_0(X_{\mathrm{exact}}(t, z))$. -/
theorem pullback_eq_of_velocity_eqOn_support {u uExact : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {S : Set (ℝ × ℝ)} {X XExact : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ} {t : ℝ} {z : ℝ × ℝ}
    (hX : IsBackwardCharMapOn u I X) (hXExact : IsBackwardCharMapOn uExact I XExact)
    (heq : ∀ s ∈ I, ∀ w ∈ S, u s w = uExact s w)
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hcase : (∃ z₀ γ, IsCharacteristicCurve2DOn uExact I 0 z₀ γ ∧
        (∀ s ∈ I, γ s ∈ S) ∧ γ t = z) ∨
      (f₀ (X t z) = 0 ∧ f₀ (XExact t z) = 0)) :
    f₀ (X t z) = f₀ (XExact t z) := by
  rcases hcase with ⟨z₀, γ, hγ, hγS, hγt⟩ | ⟨h0₁, h0₂⟩
  · rw [backwardCharMap_eq_of_velocity_eqOn hX hXExact heq hI h0 ht hγ hγS hγt]
  · rw [h0₁, h0₂]

/-- Pointwise positivity preservation of CMM pullback representations: if $f_0 \ge 0$ everywhere on
$\mathbb{R} \times \mathbb{R}$, then $f_0 \circ M \ge 0$ everywhere for any map $M$. -/
theorem nonneg_comp_map {f₀ : ℝ × ℝ → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) (M : ℝ × ℝ → ℝ × ℝ)
    (z : ℝ × ℝ) :
    0 ≤ f₀ (M z) :=
  hf₀ (M z)

/-- Pointwise two-sided $L^\infty$ bounds preservation of CMM pullback representations: if
$a \le f_0(z) \le b$ for all $z$, then $a \le f_0(M(z)) \le b$ for any map $M$ and all $z$. -/
theorem bounds_comp_map {f₀ : ℝ × ℝ → ℝ} {a b : ℝ} (hf₀ : ∀ z, a ≤ f₀ z ∧ f₀ z ≤ b)
    (M : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    a ≤ f₀ (M z) ∧ f₀ (M z) ≤ b :=
  hf₀ (M z)

end BackwardCharMap

/-! ### 2D Liouville Variational Formula and Exact Volume Preservation -/

section LiouvilleVolumePreservation

/-- Mixed space-time derivative commutation for a $C^2$ forward flow $\Phi$: for any fixed $t \in I$
where $\partial_t \Phi(t, w) = u(t, \Phi(t, w))$ holds for all $w$, and any spatial direction
$v \in \mathbb{R} \times \mathbb{R}$, the time derivative of $s \mapsto D(\Phi_s)(z)(v)$ at $t$
equals $D(u_t)(\Phi(t, z))(D(\Phi_t)(z)(v))$. -/
private lemma hasDerivAt_fderiv_forwardFlow {Φ u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {t : ℝ} {z : ℝ × ℝ}
    (hΦ_reg : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ Φ p.1 p.2))
    (hΦ_ode : ∀ s ∈ I, ∀ w, deriv (fun τ ↦ Φ τ w) s = u s (Φ s w))
    (hu : DifferentiableAt ℝ (u t) (Φ t z)) (ht : t ∈ I) (v : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (Φ s) z v)
      (fderiv ℝ (u t) (Φ t z) (fderiv ℝ (Φ t) z v)) t := by
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ Φ p.1 p.2
  have hF_diff : ∀ p, DifferentiableAt ℝ F p := fun p ↦
    (hΦ_reg.contDiffAt (x := p)).differentiableAt two_ne_zero
  have hDF_diff : ∀ p, DifferentiableAt ℝ (fderiv ℝ F) p := fun p ↦
    ((hΦ_reg.contDiffAt (x := p)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hΦs_eq : ∀ s, fderiv ℝ (Φ s) z v = fderiv ℝ F (s, z) (0, v) := fun s ↦ by
    have hcomp : HasFDerivAt (Φ s)
        ((fderiv ℝ F (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) z :=
      (hF_diff (s, z)).hasFDerivAt.comp z
        ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))
    simpa using DFunLike.congr_fun hcomp.fderiv v
  have heval_step : HasDerivAt (fun s ↦ fderiv ℝ F (s, z) (0, v))
      (fderiv ℝ (fderiv ℝ F) (t, z) (1, (0, 0)) (0, v)) t := by
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ F (s, z))
        (fderiv ℝ (fderiv ℝ F) (t, z) (1, (0, 0))) t :=
      (hDF_diff (t, z)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
    let ev : (ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ × ℝ := ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, v)
    exact ev.hasFDerivAt.comp_hasDerivAt t h1
  have hsymm : fderiv ℝ (fderiv ℝ F) (t, z) (1, (0, 0)) (0, v) =
      fderiv ℝ (fderiv ℝ F) (t, z) (0, v) (1, (0, 0)) :=
    ((hΦ_reg.contDiffAt (x := (t, z))).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])) (1, (0, 0)) (0, v)
  have htime_eq : (fun w ↦ fderiv ℝ F (t, w) (1, (0, 0))) = (u t ∘ Φ t) := by
    ext w : 1
    have hd := (hF_diff (t, w)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))
    have hd_eq : deriv (fun s ↦ Φ s w) t = fderiv ℝ F (t, w) (1, (0, 0)) := by
      simpa [Function.comp_def, F, Prod.mk_zero_zero] using hd.deriv
    rw [← hd_eq, hΦ_ode t ht w]
    rfl
  have hspatial : fderiv ℝ (fderiv ℝ F) (t, z) (0, v) (1, (0, 0)) =
      fderiv ℝ (u t) (Φ t z) (fderiv ℝ (Φ t) z v) := by
    let ev_t : (ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, (0, 0))
    have hstep : HasFDerivAt (fun w ↦ fderiv ℝ F (t, w) (1, (0, 0)))
        (ev_t.comp ((fderiv ℝ (fderiv ℝ F) (t, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) z :=
      ev_t.hasFDerivAt.comp z
        ((hDF_diff (t, z)).hasFDerivAt.comp z
          ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)))
    have hΦt_diff : DifferentiableAt ℝ (Φ t) z :=
      (hF_diff (t, z)).comp z (differentiableAt_const t |>.prodMk (differentiableAt_id (𝕜 := ℝ)))
    have h_eq := DFunLike.congr_fun hstep.fderiv v
    rw [htime_eq, fderiv_comp z hu hΦt_diff] at h_eq
    exact h_eq.symm
  rw [hsymm, hspatial] at heval_step
  exact heval_step.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦs_eq)

/-- Liouville's variational identity for a $C^2$ 2D forward flow $\Phi$: if
$\partial_t \Phi(s, w) = u(s, \Phi(s, w))$ for $s \in I$ and $u(t, \cdot)$ is differentiable at
$\Phi(t, z)$, then
$\frac{\mathrm{d}}{\mathrm{d}t} \det(\nabla \Phi_t(z)) = (\nabla^{\mathbf{u}} \cdot u_t)(\Phi_t(z))
\, \det(\nabla \Phi_t(z))$. -/
theorem hasDerivAt_jacobianDet2D_forwardFlow {Φ u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {t : ℝ} {z : ℝ × ℝ}
    (hΦ_reg : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ Φ p.1 p.2))
    (hΦ_ode : ∀ s ∈ I, ∀ w, deriv (fun τ ↦ Φ τ w) s = u s (Φ s w))
    (hu : DifferentiableAt ℝ (u t) (Φ t z)) (ht : t ∈ I) :
    HasDerivAt (fun s ↦ jacobianDet2D (Φ s) z)
      (phaseDiv (u t) (Φ t z) * jacobianDet2D (Φ t) z) t := by
  have he₁ := hasDerivAt_fderiv_forwardFlow hΦ_reg hΦ_ode hu ht (1, 0)
  have he₂ := hasDerivAt_fderiv_forwardFlow hΦ_reg hΦ_ode hu ht (0, 1)
  have ha : HasDerivAt (fun s ↦ (fderiv ℝ (Φ s) z (1, 0)).1)
      (fderiv ℝ (u t) (Φ t z) (fderiv ℝ (Φ t) z (1, 0))).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he₁
  have hc : HasDerivAt (fun s ↦ (fderiv ℝ (Φ s) z (1, 0)).2)
      (fderiv ℝ (u t) (Φ t z) (fderiv ℝ (Φ t) z (1, 0))).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he₁
  have hb : HasDerivAt (fun s ↦ (fderiv ℝ (Φ s) z (0, 1)).1)
      (fderiv ℝ (u t) (Φ t z) (fderiv ℝ (Φ t) z (0, 1))).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he₂
  have hd : HasDerivAt (fun s ↦ (fderiv ℝ (Φ s) z (0, 1)).2)
      (fderiv ℝ (u t) (Φ t z) (fderiv ℝ (Φ t) z (0, 1))).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he₂
  have hdet_deriv := (ha.mul hd).sub (hb.mul hc)
  simp_rw [jacobianDet2D_eq_fderiv]
  refine (hdet_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  let U := fderiv ℝ (u t) (Φ t z)
  let p₁ := fderiv ℝ (Φ t) z (1, 0)
  let p₂ := fderiv ℝ (Φ t) z (0, 1)
  have hp₁ : U p₁ = p₁.1 • U (1, 0) + p₁.2 • U (0, 1) := by
    conv_lhs => rw [prod_eq_smul_basis p₁]
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  have hp₂ : U p₂ = p₂.1 • U (1, 0) + p₂.2 • U (0, 1) := by
    conv_lhs => rw [prod_eq_smul_basis p₂]
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  change (U p₁).1 * p₂.2 + p₁.1 * (U p₂).2 - ((U p₂).1 * p₁.2 + p₂.1 * (U p₁).2) =
    phaseDiv (u t) (Φ t z) * (p₁.1 * p₂.2 - p₂.1 * p₁.2)
  rw [hp₁, hp₂, phaseDiv_eq_fderiv hu]
  change (p₁.1 * (U (1, 0)).1 + p₁.2 * (U (0, 1)).1) * p₂.2 +
      p₁.1 * (p₂.1 * (U (1, 0)).2 + p₂.2 * (U (0, 1)).2) -
      ((p₂.1 * (U (1, 0)).1 + p₂.2 * (U (0, 1)).1) * p₁.2 +
        p₂.1 * (p₁.1 * (U (1, 0)).2 + p₁.2 * (U (0, 1)).2)) =
    ((U (1, 0)).1 + (U (0, 1)).2) * (p₁.1 * p₂.2 - p₂.1 * p₁.2)
  ring

/-- Exact volume preservation of a $C^2$ forward flow generated by a divergence-free velocity field
on a convex time set $I$ containing $0$: $\det(\nabla \Phi_t(z)) = 1$ for all $t \in I$ and
$z \in \mathbb{R} \times \mathbb{R}$. -/
theorem jacobianDet2D_forwardFlow_eq_one {Φ u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {t : ℝ} (hΦ_reg : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ Φ p.1 p.2))
    (hΦ0 : ∀ w, Φ 0 w = w)
    (hΦ_ode : ∀ s ∈ I, ∀ w, deriv (fun τ ↦ Φ τ w) s = u s (Φ s w))
    (hu : ∀ s ∈ I, Differentiable ℝ (u s))
    (hdiv : ∀ s ∈ I, ∀ w, phaseDiv (u s) w = 0)
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) (z : ℝ × ℝ) :
    jacobianDet2D (Φ t) z = 1 := by
  have hderiv0 : ∀ s ∈ I, HasDerivAt (fun τ ↦ jacobianDet2D (Φ τ) z) 0 s := fun s hs ↦ by
    have h := hasDerivAt_jacobianDet2D_forwardFlow hΦ_reg hΦ_ode (hu s hs (Φ s z)) hs
    rwa [hdiv s hs (Φ s z), zero_mul] at h
  have hconst := eq_of_hasDerivAt_zero_on_convex hI hderiv0 ht h0
  have hΦ0_eq : Φ 0 = id := funext hΦ0
  rw [hconst, hΦ0_eq, jacobianDet2D_id]

/-- Exact volume preservation of the backward characteristic map $X_t$: if $\Phi$ is a $C^2$
forward flow of a divergence-free velocity field $u$ on convex $I$ ($0 \in I$) and $X_t$ is a
differentiable left inverse to $\Phi_t$ at $\Phi_t(z)$, then $\det(\nabla X_t(\Phi_t(z))) = 1$. -/
theorem jacobianDet2D_backwardMap_eq_one {Φ X u : ℝ → ℝ × ℝ → ℝ × ℝ} {I : Set ℝ}
    {t : ℝ} {z : ℝ × ℝ}
    (hΦ_reg : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ Φ p.1 p.2))
    (hΦ0 : ∀ w, Φ 0 w = w)
    (hΦ_ode : ∀ s ∈ I, ∀ w, deriv (fun τ ↦ Φ τ w) s = u s (Φ s w))
    (hu : ∀ s ∈ I, Differentiable ℝ (u s))
    (hdiv : ∀ s ∈ I, ∀ w, phaseDiv (u s) w = 0)
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hX_diff : DifferentiableAt ℝ (X t) (Φ t z))
    (hXΦ : ∀ w, X t (Φ t w) = w) :
    jacobianDet2D (X t) (Φ t z) = 1 := by
  have hΦ_diff : DifferentiableAt ℝ (Φ t) z :=
    ((hΦ_reg.contDiffAt (x := (t, z))).differentiableAt two_ne_zero).comp z
      (differentiableAt_const t |>.prodMk (differentiableAt_id (𝕜 := ℝ)))
  have hmul := jacobianDet2D_leftInv_mul_eq_one hX_diff hΦ_diff hXΦ
  rw [jacobianDet2D_forwardFlow_eq_one hΦ_reg hΦ0 hΦ_ode hu hdiv hI h0 ht z, mul_one] at hmul
  exact hmul

end LiouvilleVolumePreservation

/-! ### Vlasov 2D Stream Function and Divergence-Free Velocity Field -/

section VlasovStreamFunction

/-- Phase-space velocity field $u(t, (x, v)) = (v, \partial_x \varphi(x, t))$ of the 1D+1D
Vlasov--Poisson equation with electric potential $\varphi$. -/
def vlasovPhaseVelocity (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, deriv (fun x ↦ φ x t) z.1)

/-- Unfolding identity for `vlasovPhaseVelocity`. -/
theorem vlasovPhaseVelocity_def (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    vlasovPhaseVelocity φ t z = (z.2, deriv (fun x ↦ φ x t) z.1) := by
  rfl

@[simp, grind =]
theorem vlasovPhaseVelocity_fst (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    (vlasovPhaseVelocity φ t z).1 = z.2 := by
  rfl

@[simp, grind =]
theorem vlasovPhaseVelocity_snd (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    (vlasovPhaseVelocity φ t z).2 = deriv (fun x ↦ φ x t) z.1 := by
  rfl

/-- Exact phase-space incompressibility $\nabla^{\mathbf{u}} \cdot u = \partial_x v +
\partial_v(\partial_x \varphi(x, t)) = 0$ of the Vlasov velocity field. -/
@[simp]
theorem phaseDiv_vlasovPhaseVelocity_eq_zero (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    phaseDiv (vlasovPhaseVelocity φ t) z = 0 := by
  simp [phaseDiv_def, vlasovPhaseVelocity_def]

/-- Two-dimensional Vlasov stream function $\psi(x, v, t) = \frac{1}{2} v^2 - \varphi(x, t)$
associated with electric potential $\varphi$. -/
def vlasovStreamFunc (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 - φ z.1 t

/-- Unfolding identity for `vlasovStreamFunc`. -/
theorem vlasovStreamFunc_def (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    vlasovStreamFunc φ t z = z.2 ^ 2 / 2 - φ z.1 t := by
  rfl

@[simp, grind =]
theorem vlasovStreamFunc_apply (φ : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    vlasovStreamFunc φ t z = z.2 ^ 2 / 2 - φ z.1 t := by
  rfl

/-- Stream-function representation $\nabla^{\mathbf{u}} \times (\psi \mathbf{e}_z) =
(v, \partial_x \varphi(x, t))$ of the Vlasov phase-space velocity field whenever
$x \mapsto \varphi(x, t)$ is differentiable at $z_1$. -/
theorem phaseSkewGrad_vlasovStreamFunc {φ : ℝ → ℝ → ℝ} {t : ℝ} {z : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ (fun x ↦ φ x t) z.1) :
    phaseSkewGrad (vlasovStreamFunc φ t) z = (z.2, deriv (fun x ↦ φ x t) z.1) := by
  have hv : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2 - φ z.1 t) z.2 z.2 := by
    have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) ((2 * z.2 ^ (2 - 1)) / 2) z.2 :=
      (hasDerivAt_pow 2 z.2).div_const 2
    exact (hpow.sub_const (φ z.1 t)).congr_deriv (by ring)
  have hx : HasDerivAt (fun x : ℝ ↦ z.2 ^ 2 / 2 - φ x t) (-deriv (fun x ↦ φ x t) z.1) z.1 :=
    hφ.hasDerivAt.const_sub (z.2 ^ 2 / 2)
  rw [phaseSkewGrad_def]
  simp only [vlasovStreamFunc_apply, hv.deriv, hx.deriv, neg_neg]

/-- Every $C^2$ scalar stream function $\psi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
generates a divergence-free skew-gradient velocity field:
$\nabla^{\mathbf{u}} \cdot (\nabla^{\mathbf{u}} \times (\psi \mathbf{e}_z)) = 0$. -/
theorem phaseDiv_phaseSkewGrad_eq_zero {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : ℝ × ℝ) :
    phaseDiv (phaseSkewGrad ψ) z = 0 := by
  have hdiff : ∀ w, DifferentiableAt ℝ ψ w := fun w ↦
    (hψ.contDiffAt (x := w)).differentiableAt two_ne_zero
  have hDdiff : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    ((hψ.contDiffAt (x := z)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h₁ : (fun x ↦ (phaseSkewGrad ψ (x, z.2)).1) =
      fun x ↦ fderiv ℝ ψ (x, z.2) (0, 1) := by
    ext x
    rw [phaseSkewGrad_eq_fderiv (hdiff (x, z.2))]
  have h₂ : (fun v ↦ (phaseSkewGrad ψ (z.1, v)).2) =
      fun v ↦ -fderiv ℝ ψ (z.1, v) (1, 0) := by
    ext v
    rw [phaseSkewGrad_eq_fderiv (hdiff (z.1, v))]
  let ev₂ : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let ev₁ : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hd₁ : HasDerivAt (fun x ↦ fderiv ℝ ψ (x, z.2) (0, 1))
      (fderiv ℝ (fderiv ℝ ψ) z (1, 0) (0, 1)) z.1 :=
    ev₂.hasFDerivAt.comp_hasDerivAt z.1
      (hDdiff.hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)))
  have hd₂ : HasDerivAt (fun v ↦ -fderiv ℝ ψ (z.1, v) (1, 0))
      (-(fderiv ℝ (fderiv ℝ ψ) z (0, 1) (1, 0))) z.2 :=
    (ev₁.hasFDerivAt.comp_hasDerivAt z.2
      (hDdiff.hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)))).neg
  have hsymm : fderiv ℝ (fderiv ℝ ψ) z (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ ψ) z (0, 1) (1, 0) :=
    ((hψ.contDiffAt (x := z)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])) (1, 0) (0, 1)
  rw [phaseDiv_def, h₁, h₂, hd₁.deriv, hd₂.deriv, hsymm, add_neg_cancel]

end VlasovStreamFunction

/-! ### Compositional Sub-Map Decomposition and Remapping Criterion -/

section SubmapComposition

/-- Helper shifting the accumulator out of left-associated function-composition folds. -/
private lemma foldl_comp_eq {α : Type*} (f : α → α) (ms : List (α → α)) :
    ms.foldl (fun acc M ↦ acc ∘ M) f = f ∘ ms.foldl (fun acc M ↦ acc ∘ M) id := by
  induction ms generalizing f with
  | nil => rfl
  | cons M ms ih =>
    simp only [List.foldl_cons, Function.id_comp]
    rw [ih (f ∘ M), ih M]
    rfl

/-- Compositional CMM map $X_{[t_m, 0]} = M_1 \circ M_2 \circ \cdots \circ M_m$ formed by
composing a list of stored phase-space sub-maps `[M₁, ..., Mₘ]`. -/
def composeSubmaps (maps : List (ℝ × ℝ → ℝ × ℝ)) : ℝ × ℝ → ℝ × ℝ :=
  maps.foldl (fun acc M ↦ acc ∘ M) id

/-- Unfolding identity for `composeSubmaps`. -/
theorem composeSubmaps_def (maps : List (ℝ × ℝ → ℝ × ℝ)) :
    composeSubmaps maps = maps.foldl (fun acc M ↦ acc ∘ M) id := by
  rfl

/-- Composing the empty list of sub-maps yields the identity map. -/
@[simp, grind =]
theorem composeSubmaps_nil : composeSubmaps [] = id := by
  rfl

/-- Prepending a sub-map `M` composes `M` on the left of `composeSubmaps ms`. -/
@[simp, grind =]
theorem composeSubmaps_cons (M : ℝ × ℝ → ℝ × ℝ) (ms : List (ℝ × ℝ → ℝ × ℝ)) :
    composeSubmaps (M :: ms) = M ∘ composeSubmaps ms := by
  simp only [composeSubmaps_def, List.foldl_cons, Function.id_comp]
  exact foldl_comp_eq M ms

/-- Composing a single sub-map `[M]` yields `M`. -/
theorem composeSubmaps_singleton (M : ℝ × ℝ → ℝ × ℝ) : composeSubmaps [M] = M := by
  simp

/-- Concatenating two sub-map lists corresponds to composing their respective sub-map compositions.
-/
@[simp, grind =]
theorem composeSubmaps_append (ms₁ ms₂ : List (ℝ × ℝ → ℝ × ℝ)) :
    composeSubmaps (ms₁ ++ ms₂) = composeSubmaps ms₁ ∘ composeSubmaps ms₂ := by
  induction ms₁ with
  | nil => simp
  | cons M ms₁ ih =>
    simp only [List.cons_append, composeSubmaps_cons, ih]
    rfl

/-- Domain invariance of `composeSubmaps`: if each sub-map sends $\Omega$ into $\Omega$, then their
composition sends $\Omega$ into $\Omega$. -/
theorem mapsTo_composeSubmaps {Ω : Set (ℝ × ℝ)} {maps : List (ℝ × ℝ → ℝ × ℝ)}
    (hmaps : ∀ M ∈ maps, Set.MapsTo M Ω Ω) :
    Set.MapsTo (composeSubmaps maps) Ω Ω := by
  induction maps with
  | nil =>
    rw [composeSubmaps_nil]
    exact Set.mapsTo_id Ω
  | cons M ms ih =>
    rw [composeSubmaps_cons]
    exact (hmaps M List.mem_cons_self).comp
      (ih fun N hN ↦ hmaps N (List.mem_cons_of_mem M hN))

/-- Differentiability of `composeSubmaps maps` at $z \in \Omega$ whenever each sub-map sends
$\Omega$ into $\Omega$ and is differentiable at every point of $\Omega$. -/
theorem differentiableAt_composeSubmaps_of_mapsTo {Ω : Set (ℝ × ℝ)}
    {maps : List (ℝ × ℝ → ℝ × ℝ)} {z : ℝ × ℝ}
    (hdiff : ∀ M ∈ maps, ∀ w ∈ Ω, DifferentiableAt ℝ M w)
    (hmaps : ∀ M ∈ maps, Set.MapsTo M Ω Ω) (hz : z ∈ Ω) :
    DifferentiableAt ℝ (composeSubmaps maps) z := by
  induction maps with
  | nil =>
    rw [composeSubmaps_nil]
    exact differentiableAt_id
  | cons M ms ih =>
    rw [composeSubmaps_cons]
    have hms_maps : ∀ N ∈ ms, Set.MapsTo N Ω Ω :=
      fun N hN ↦ hmaps N (List.mem_cons_of_mem M hN)
    have hms_z : composeSubmaps ms z ∈ Ω := mapsTo_composeSubmaps hms_maps hz
    exact (hdiff M List.mem_cons_self _ hms_z).comp z
      (ih (fun N hN ↦ hdiff N (List.mem_cons_of_mem M hN)) hms_maps)

/-- Global differentiability of `composeSubmaps maps` when every sub-map in `maps` is globally
differentiable. -/
theorem differentiable_composeSubmaps {maps : List (ℝ × ℝ → ℝ × ℝ)}
    (hdiff : ∀ M ∈ maps, Differentiable ℝ M) :
    Differentiable ℝ (composeSubmaps maps) := fun _ ↦
  differentiableAt_composeSubmaps_of_mapsTo (Ω := Set.univ)
    (fun M hM w _ ↦ hdiff M hM w) (fun _ _ _ _ ↦ trivial) trivial

/-- Pointwise positivity preservation across arbitrarily many composed sub-maps. -/
theorem nonneg_comp_composeSubmaps {f₀ : ℝ × ℝ → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z)
    (maps : List (ℝ × ℝ → ℝ × ℝ)) (z : ℝ × ℝ) :
    0 ≤ f₀ (composeSubmaps maps z) :=
  nonneg_comp_map hf₀ (composeSubmaps maps) z

/-- Pointwise $L^\infty$ bounds preservation across arbitrarily many composed sub-maps. -/
theorem bounds_comp_composeSubmaps {f₀ : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf₀ : ∀ z, a ≤ f₀ z ∧ f₀ z ≤ b) (maps : List (ℝ × ℝ → ℝ × ℝ)) (z : ℝ × ℝ) :
    a ≤ f₀ (composeSubmaps maps z) ∧ f₀ (composeSubmaps maps z) ≤ b :=
  bounds_comp_map hf₀ (composeSubmaps maps) z

/-- List of trajectory-evaluated Jacobian determinants
$[\det \nabla M_1(M_2 \circ \cdots \circ M_m(z)), \dots, \det \nabla M_m(z)]$ along a sub-map
chain. -/
def submapJacobianFactors (maps : List (ℝ × ℝ → ℝ × ℝ)) (z : ℝ × ℝ) : List ℝ :=
  match maps with
  | [] => []
  | M :: ms => jacobianDet2D M (composeSubmaps ms z) :: submapJacobianFactors ms z

@[simp, grind =]
theorem submapJacobianFactors_nil (z : ℝ × ℝ) : submapJacobianFactors [] z = [] := by
  rfl

@[simp, grind =]
theorem submapJacobianFactors_cons (M : ℝ × ℝ → ℝ × ℝ) (ms : List (ℝ × ℝ → ℝ × ℝ))
    (z : ℝ × ℝ) :
    submapJacobianFactors (M :: ms) z =
      jacobianDet2D M (composeSubmaps ms z) :: submapJacobianFactors ms z := by
  rfl

@[simp]
theorem length_submapJacobianFactors (maps : List (ℝ × ℝ → ℝ × ℝ)) (z : ℝ × ℝ) :
    (submapJacobianFactors maps z).length = maps.length := by
  induction maps with
  | nil => rfl
  | cons M ms ih => simp [ih]

/-- Chain-rule Jacobian multiplicativity along a sub-map list on an invariant domain $\Omega$:
$\det \nabla(M_1 \circ \cdots \circ M_m)(z) = \prod_{k=1}^m \det \nabla M_k(z_k)$. -/
theorem jacobianDet2D_composeSubmaps_of_mapsTo {Ω : Set (ℝ × ℝ)}
    {maps : List (ℝ × ℝ → ℝ × ℝ)} {z : ℝ × ℝ}
    (hdiff : ∀ M ∈ maps, ∀ w ∈ Ω, DifferentiableAt ℝ M w)
    (hmaps : ∀ M ∈ maps, Set.MapsTo M Ω Ω) (hz : z ∈ Ω) :
    jacobianDet2D (composeSubmaps maps) z = (submapJacobianFactors maps z).prod := by
  induction maps with
  | nil => simp
  | cons M ms ih =>
    have hms_diff : ∀ N ∈ ms, ∀ w ∈ Ω, DifferentiableAt ℝ N w :=
      fun N hN ↦ hdiff N (List.mem_cons_of_mem M hN)
    have hms_maps : ∀ N ∈ ms, Set.MapsTo N Ω Ω :=
      fun N hN ↦ hmaps N (List.mem_cons_of_mem M hN)
    have hms_z : composeSubmaps ms z ∈ Ω := mapsTo_composeSubmaps hms_maps hz
    rw [composeSubmaps_cons, submapJacobianFactors_cons, List.prod_cons,
      jacobianDet2D_comp (hdiff M List.mem_cons_self _ hms_z)
        (differentiableAt_composeSubmaps_of_mapsTo hms_diff hms_maps hz),
      ih hms_diff hms_maps]

/-- Chain-rule Jacobian multiplicativity for globally differentiable sub-maps:
$\det \nabla(\mathrm{composeSubmaps}\; \mathrm{maps})(z)$ equals the product of the sub-map
Jacobian determinants along the backward trajectory. -/
theorem jacobianDet2D_composeSubmaps {maps : List (ℝ × ℝ → ℝ × ℝ)}
    (hdiff : ∀ M ∈ maps, Differentiable ℝ M) (z : ℝ × ℝ) :
    jacobianDet2D (composeSubmaps maps) z = (submapJacobianFactors maps z).prod :=
  jacobianDet2D_composeSubmaps_of_mapsTo (Ω := Set.univ) (z := z)
    (fun M hM w _ ↦ hdiff M hM w) (fun _ _ _ _ ↦ trivial) trivial

/-- Uniform Jacobian compressibility error
$e_{\mathrm{det}} = \sup_{z \in \Omega} |\det \nabla X(z) - 1|$ of a map $X$ on a phase-space
domain $\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
def jacobianDetError (Ω : Set (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  sSup ((fun z ↦ |jacobianDet2D X z - 1|) '' Ω)

/-- Unfolding identity for `jacobianDetError`. -/
theorem jacobianDetError_def (Ω : Set (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ) :
    jacobianDetError Ω X = sSup ((fun z ↦ |jacobianDet2D X z - 1|) '' Ω) := by
  rfl

/-- Reinitialized identity sub-map has zero Jacobian compressibility error on any nonempty domain
$\Omega$. -/
theorem jacobianDetError_id {Ω : Set (ℝ × ℝ)} (hΩ : Ω.Nonempty) :
    jacobianDetError Ω id = 0 := by
  rw [jacobianDetError_def]
  have himg : ((fun z ↦ |jacobianDet2D id z - 1|) '' Ω) = {0} := by
    simpa using hΩ.image_const (0 : ℝ)
  rw [himg, csSup_singleton]

/-- A posteriori CMM remapping criterion $e_{\mathrm{det}} = \sup_{z \in \Omega}
|\det \nabla X(z) - 1| \le \delta_{\mathrm{det}}$ on $\Omega$ with explicit boundedness witness for
the supremum. -/
def MeetsRemappingCriterion (Ω : Set (ℝ × ℝ)) (δ : ℝ) (X : ℝ × ℝ → ℝ × ℝ) : Prop :=
  BddAbove ((fun z ↦ |jacobianDet2D X z - 1|) '' Ω) ∧ jacobianDetError Ω X ≤ δ

/-- Unfolding identity for `MeetsRemappingCriterion`. -/
theorem meetsRemappingCriterion_def (Ω : Set (ℝ × ℝ)) (δ : ℝ) (X : ℝ × ℝ → ℝ × ℝ) :
    MeetsRemappingCriterion Ω δ X =
      (BddAbove ((fun z ↦ |jacobianDet2D X z - 1|) '' Ω) ∧ jacobianDetError Ω X ≤ δ) := by
  rfl

@[simp, grind =]
theorem meetsRemappingCriterion_iff (Ω : Set (ℝ × ℝ)) (δ : ℝ) (X : ℝ × ℝ → ℝ × ℝ) :
    MeetsRemappingCriterion Ω δ X ↔
      BddAbove ((fun z ↦ |jacobianDet2D X z - 1|) '' Ω) ∧ jacobianDetError Ω X ≤ δ := by
  exact Iff.rfl

/-- The identity map satisfies `MeetsRemappingCriterion Ω δ id` on any nonempty domain $\Omega$
for every threshold $\delta \ge 0$. -/
theorem meetsRemappingCriterion_id {Ω : Set (ℝ × ℝ)} {δ : ℝ} (hΩ : Ω.Nonempty) (hδ : 0 ≤ δ) :
    MeetsRemappingCriterion Ω δ id := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    simp
  · rw [jacobianDetError_id hΩ]
    exact hδ

/-- Pointwise Jacobian determinant bound $1 - \delta \le \det \nabla X(z) \le 1 + \delta$ for any
map $X$ satisfying `MeetsRemappingCriterion Ω δ X` at $z \in \Omega$. -/
theorem jacobianDet2D_bounds_of_meetsRemappingCriterion {Ω : Set (ℝ × ℝ)} {δ : ℝ}
    {X : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hX : MeetsRemappingCriterion Ω δ X) (hz : z ∈ Ω) :
    1 - δ ≤ jacobianDet2D X z ∧ jacobianDet2D X z ≤ 1 + δ := by
  have habs : |jacobianDet2D X z - 1| ≤ δ :=
    (le_csSup hX.1 (Set.mem_image_of_mem _ hz)).trans hX.2
  rw [abs_sub_le_iff] at habs
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

/-- Multi-submap volume preservation bound: if $m$ differentiable sub-maps map $\Omega$ into
$\Omega$ and each satisfies `MeetsRemappingCriterion Ω δ M` with $0 \le \delta \le 1$, then for
every $z \in \Omega$ the composed map satisfies
$(1 - \delta)^m \le \det \nabla(\mathrm{composeSubmaps}\; \mathrm{maps})(z) \le (1 + \delta)^m$. -/
theorem jacobianDet2D_composeSubmaps_bounds {Ω : Set (ℝ × ℝ)} {δ : ℝ}
    {maps : List (ℝ × ℝ → ℝ × ℝ)} {z : ℝ × ℝ}
    (hdiff : ∀ M ∈ maps, Differentiable ℝ M)
    (hmaps : ∀ M ∈ maps, Set.MapsTo M Ω Ω)
    (hcrit : ∀ M ∈ maps, MeetsRemappingCriterion Ω δ M)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hz : z ∈ Ω) :
    (1 - δ) ^ maps.length ≤ jacobianDet2D (composeSubmaps maps) z ∧
      jacobianDet2D (composeSubmaps maps) z ≤ (1 + δ) ^ maps.length := by
  have h1sub : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h1add : 0 ≤ 1 + δ := add_nonneg zero_le_one hδ0
  induction maps with
  | nil => simp
  | cons M ms ih =>
    have hms_diff : ∀ N ∈ ms, Differentiable ℝ N :=
      fun N hN ↦ hdiff N (List.mem_cons_of_mem M hN)
    have hms_maps : ∀ N ∈ ms, Set.MapsTo N Ω Ω :=
      fun N hN ↦ hmaps N (List.mem_cons_of_mem M hN)
    have hms_crit : ∀ N ∈ ms, MeetsRemappingCriterion Ω δ N :=
      fun N hN ↦ hcrit N (List.mem_cons_of_mem M hN)
    obtain ⟨hlo_ms, hhi_ms⟩ := ih hms_diff hms_maps hms_crit
    have hw : composeSubmaps ms z ∈ Ω := mapsTo_composeSubmaps hms_maps hz
    obtain ⟨hlo_M, hhi_M⟩ :=
      jacobianDet2D_bounds_of_meetsRemappingCriterion (hcrit M List.mem_cons_self) hw
    rw [List.length_cons, pow_succ', pow_succ', composeSubmaps_cons,
      jacobianDet2D_comp (hdiff M List.mem_cons_self _) (differentiable_composeSubmaps hms_diff z)]
    have hJM_nonneg : 0 ≤ jacobianDet2D M (composeSubmaps ms z) := h1sub.trans hlo_M
    have hJms_nonneg : 0 ≤ jacobianDet2D (composeSubmaps ms) z :=
      (pow_nonneg h1sub ms.length).trans hlo_ms
    exact ⟨mul_le_mul hlo_M hlo_ms (pow_nonneg h1sub ms.length) hJM_nonneg,
      mul_le_mul hhi_M hhi_ms hJms_nonneg h1add⟩

end SubmapComposition

/-! ### Free-Streaming Vlasov Shear Flow and Remapping Sharpness Benchmarks -/

section Benchmarks

/-- Free-streaming Vlasov velocity field $u(t, (x, v)) = (v, 0)$ corresponding to zero electric
potential $\varphi \equiv 0$. -/
def freeStreamVelocity (_t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, 0)

/-- Forward free-streaming Vlasov shear flow $\Phi_t(x, v) = (x + v t, v)$. -/
def freeStreamForwardFlow (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2 * t, z.2)

/-- Backward free-streaming Vlasov characteristic map $X_t(x, v) = (x - v t, v)$. -/
def freeStreamBackwardMap (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - z.2 * t, z.2)

/-- For $\varphi \equiv 0$, the skew-gradient of `vlasovStreamFunc` equals `freeStreamVelocity`. -/
theorem phaseSkewGrad_vlasovStreamFunc_zero (t : ℝ) (z : ℝ × ℝ) :
    phaseSkewGrad (vlasovStreamFunc (fun _ _ ↦ 0) t) z = freeStreamVelocity t z := by
  rw [phaseSkewGrad_vlasovStreamFunc (differentiableAt_const (0 : ℝ))]
  simp [freeStreamVelocity]

@[simp]
theorem freeStreamBackwardMap_comp_forwardFlow (t : ℝ) (z : ℝ × ℝ) :
    freeStreamBackwardMap t (freeStreamForwardFlow t z) = z := by
  ext <;> simp [freeStreamBackwardMap, freeStreamForwardFlow]

@[simp]
theorem freeStreamForwardFlow_comp_backwardMap (t : ℝ) (z : ℝ × ℝ) :
    freeStreamForwardFlow t (freeStreamBackwardMap t z) = z := by
  ext <;> simp [freeStreamBackwardMap, freeStreamForwardFlow]

/-- The forward free-streaming Vlasov shear flow is globally $C^2$ in $(t, (x, v))$ and traces
exact characteristic curves of `freeStreamVelocity`. -/
theorem contDiff_freeStreamForwardFlow :
    ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ freeStreamForwardFlow p.1 p.2) := by
  change ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ (p.2.1 + p.2.2 * p.1, p.2.2))
  fun_prop

/-- Forward free-streaming trajectories $t \mapsto \Phi_t(z_0)$ solve the characteristic ODE
$\dot{\gamma}(t) = u(t, \gamma(t))$ on $\mathbb{R}$. -/
theorem isCharacteristicCurve2DOn_freeStreamForwardFlow (z₀ : ℝ × ℝ) :
    IsCharacteristicCurve2DOn freeStreamVelocity Set.univ 0 z₀
      (fun t ↦ freeStreamForwardFlow t z₀) := by
  refine ⟨by simp [freeStreamForwardFlow], fun t _ ↦ ?_⟩
  have h₁ : HasDerivAt (fun s ↦ z₀.1 + z₀.2 * s) z₀.2 t :=
    (((hasDerivAt_id' t).const_mul z₀.2).const_add z₀.1).congr_deriv (mul_one z₀.2)
  exact h₁.prodMk (hasDerivAt_const t z₀.2)

/-- Non-triviality witness: for $t \neq 0$, the off-diagonal shear derivative of
`freeStreamForwardFlow t` equals $t \neq 0$. -/
theorem fderiv_freeStreamForwardFlow_shear (t : ℝ) (z : ℝ × ℝ) :
    (fderiv ℝ (freeStreamForwardFlow t) z (0, 1)).1 = t := by
  have hdiff : DifferentiableAt ℝ (freeStreamForwardFlow t) z := by
    change DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ (w.1 + w.2 * t, w.2)) z
    fun_prop
  have hv : HasDerivAt (fun v ↦ (freeStreamForwardFlow t (z.1, v)).1)
      (fderiv ℝ (freeStreamForwardFlow t) z (0, 1)).1 z.2 := by
    have h₁ := hdiff.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
    have h₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.2 h₁
    simpa [Function.comp_def] using h₂
  have hv_explicit : HasDerivAt (fun v ↦ z.1 + v * t) t z.2 :=
    (((hasDerivAt_id' z.2).mul_const t).const_add z.1).congr_deriv (one_mul t)
  exact hv.unique hv_explicit

/-- The backward free-streaming shear map $X_t(x, v) = (x - v t, v)$ satisfies
`IsBackwardCharMapOn freeStreamVelocity Set.univ freeStreamBackwardMap`. -/
theorem isBackwardCharMapOn_freeStreamBackwardMap :
    IsBackwardCharMapOn freeStreamVelocity Set.univ freeStreamBackwardMap := by
  constructor
  · refine ⟨fun z ↦ by simp [freeStreamBackwardMap], fun t _ z ↦ ⟨?_, ?_⟩⟩
    · change DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 - p.2.2 * p.1) (t, z)
      fun_prop
    · have ht : HasDerivAt (fun s ↦ z.1 - z.2 * s) (-z.2) t :=
        (((hasDerivAt_id' t).const_mul z.2).const_sub z.1).congr_deriv (by ring)
      have hx : HasDerivAt (fun x ↦ x - z.2 * t) 1 z.1 :=
        (hasDerivAt_id' z.1).sub_const (z.2 * t)
      have hv : HasDerivAt (fun v ↦ z.1 - v * t) (-t) z.2 :=
        (((hasDerivAt_id' z.2).mul_const t).const_sub z.1).congr_deriv (by ring)
      simp only [freeStreamBackwardMap, freeStreamVelocity, phaseDot_def, phaseGrad_fst,
        phaseGrad_snd, ht.deriv, hx.deriv, hv.deriv]
      ring
  · refine ⟨fun z ↦ by simp [freeStreamBackwardMap], fun t _ z ↦ ⟨?_, ?_⟩⟩
    · change DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) (t, z)
      fun_prop
    · simp [freeStreamBackwardMap, freeStreamVelocity, phaseDot_def]

/-- Exact unit Jacobian determinant of the forward free-streaming shear flow, proved via Liouville
volume preservation `jacobianDet2D_forwardFlow_eq_one`. -/
theorem jacobianDet2D_freeStreamForwardFlow (t : ℝ) (z : ℝ × ℝ) :
    jacobianDet2D (freeStreamForwardFlow t) z = 1 := by
  refine jacobianDet2D_forwardFlow_eq_one contDiff_freeStreamForwardFlow
    (fun w ↦ by simp [freeStreamForwardFlow])
    (fun s _ w ↦ ((isCharacteristicCurve2DOn_freeStreamForwardFlow w).2 s trivial).deriv)
    (fun s _ ↦ ?_) (fun s _ w ↦ ?_) convex_univ trivial trivial z
  · change Differentiable ℝ (fun w : ℝ × ℝ ↦ (w.2, (0 : ℝ)))
    fun_prop
  · simp [phaseDiv_def, freeStreamVelocity]

/-- Exact unit Jacobian determinant of the backward free-streaming characteristic map, proved via
`jacobianDet2D_backwardMap_eq_one`. -/
theorem jacobianDet2D_freeStreamBackwardMap (t : ℝ) (z : ℝ × ℝ) :
    jacobianDet2D (freeStreamBackwardMap t) z = 1 := by
  have hback_diff : Differentiable ℝ (freeStreamBackwardMap t) := by
    change Differentiable ℝ (fun w : ℝ × ℝ ↦ (w.1 - w.2 * t, w.2))
    fun_prop
  have key := jacobianDet2D_backwardMap_eq_one (X := freeStreamBackwardMap)
    contDiff_freeStreamForwardFlow
    (fun w ↦ by simp [freeStreamForwardFlow])
    (fun s _ w ↦ ((isCharacteristicCurve2DOn_freeStreamForwardFlow w).2 s trivial).deriv)
    (fun s _ ↦ by change Differentiable ℝ (fun w : ℝ × ℝ ↦ (w.2, (0 : ℝ))); fun_prop)
    (fun s _ w ↦ by simp [phaseDiv_def, freeStreamVelocity])
    convex_univ trivial (ht := trivial) (z := freeStreamBackwardMap t z)
    (hback_diff _) (freeStreamBackwardMap_comp_forwardFlow t)
  simpa using key

/-- Exact one-parameter sub-map semigroup law $X_{t_1} \circ X_{t_2} = X_{t_1 + t_2}$ for the
free-streaming backward characteristic map. -/
theorem composeSubmaps_freeStreamBackwardMap_pair (t₁ t₂ : ℝ) :
    composeSubmaps [freeStreamBackwardMap t₁, freeStreamBackwardMap t₂] =
      freeStreamBackwardMap (t₁ + t₂) := by
  ext ⟨x, v⟩
  · simp only [composeSubmaps_cons, composeSubmaps_nil, Function.comp_apply, id_eq,
      freeStreamBackwardMap]
    ring
  · simp [freeStreamBackwardMap]

/-- Perturbed shear sub-map $M_{\varepsilon, t}(x, v) = ((1 + \varepsilon)(x - v t), v)$ modeling a
numerical sub-map with uniform compressibility error $|\varepsilon|$. -/
def perturbedShearSubmap (ε t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + ε) * (z.1 - z.2 * t), z.2)

/-- Differentiability of `perturbedShearSubmap ε t`. -/
theorem differentiable_perturbedShearSubmap (ε t : ℝ) :
    Differentiable ℝ (perturbedShearSubmap ε t) := by
  change Differentiable ℝ (fun w : ℝ × ℝ ↦ ((1 + ε) * (w.1 - w.2 * t), w.2))
  fun_prop

/-- The Jacobian determinant of `perturbedShearSubmap ε t` is identically $1 + \varepsilon$. -/
@[simp]
theorem jacobianDet2D_perturbedShearSubmap (ε t : ℝ) (z : ℝ × ℝ) :
    jacobianDet2D (perturbedShearSubmap ε t) z = 1 + ε := by
  rw [jacobianDet2D_eq_deriv (differentiable_perturbedShearSubmap ε t z)]
  have hx₁ : HasDerivAt (fun x ↦ (1 + ε) * (x - z.2 * t)) (1 + ε) z.1 :=
    (((hasDerivAt_id' z.1).sub_const (z.2 * t)).const_mul (1 + ε)).congr_deriv (mul_one (1 + ε))
  have hv₂ : HasDerivAt (fun v : ℝ ↦ v) 1 z.2 := hasDerivAt_id' z.2
  have hx₂ : HasDerivAt (fun _ : ℝ ↦ z.2) 0 z.1 := hasDerivAt_const z.1 z.2
  simp only [perturbedShearSubmap, hx₁.deriv, hv₂.deriv, hx₂.deriv, mul_zero, sub_zero, mul_one]

/-- On any nonempty domain $\Omega$, the uniform Jacobian error of `perturbedShearSubmap ε t`
equals $|\varepsilon|$. -/
theorem jacobianDetError_perturbedShearSubmap {Ω : Set (ℝ × ℝ)} (hΩ : Ω.Nonempty) (ε t : ℝ) :
    jacobianDetError Ω (perturbedShearSubmap ε t) = |ε| := by
  rw [jacobianDetError_def]
  have himg : ((fun z ↦ |jacobianDet2D (perturbedShearSubmap ε t) z - 1|) '' Ω) = {|ε|} := by
    simpa using hΩ.image_const |ε|
  rw [himg, csSup_singleton]

/-- Exact threshold characterization: on any nonempty domain $\Omega$,
`perturbedShearSubmap ε t` meets the remapping criterion with threshold $\delta$ if and only if
$|\varepsilon| \le \delta$ (providing both positive and negative benchmark witnesses). -/
theorem meetsRemappingCriterion_perturbedShearSubmap_iff {Ω : Set (ℝ × ℝ)} (hΩ : Ω.Nonempty)
    (δ ε t : ℝ) :
    MeetsRemappingCriterion Ω δ (perturbedShearSubmap ε t) ↔ |ε| ≤ δ := by
  rw [meetsRemappingCriterion_iff, jacobianDetError_perturbedShearSubmap hΩ]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨|ε|, ?_⟩, h⟩⟩
  rintro _ ⟨z, -, rfl⟩
  simp

/-- Sharpness of the multi-submap volume bound: composing $m$ copies of `perturbedShearSubmap ε t`
attains $\det \nabla(\mathrm{composeSubmaps}\; \dots)(z) = (1 + \varepsilon)^m$, matching both
endpoints $(1 + \delta)^m$ and $(1 - \delta)^m$ of `jacobianDet2D_composeSubmaps_bounds`. -/
theorem jacobianDet2D_composeSubmaps_replicate_perturbedShearSubmap (m : ℕ) (ε t : ℝ)
    (z : ℝ × ℝ) :
    jacobianDet2D (composeSubmaps (List.replicate m (perturbedShearSubmap ε t))) z =
      (1 + ε) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, composeSubmaps_cons,
      jacobianDet2D_comp (differentiable_perturbedShearSubmap ε t _)
        (differentiable_composeSubmaps (fun M hM ↦ by
          rw [List.eq_of_mem_replicate hM]
          exact differentiable_perturbedShearSubmap ε t) z),
      jacobianDet2D_perturbedShearSubmap, ih, pow_succ']

end Benchmarks

end Papers.arxiv_2311_09379

end
end
