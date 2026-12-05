module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_03579.MongeAmpere

import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Darboux Coordinates, Symplectic Two-Form, and Monge-Ampère Two-Forms on $T^* \mathbb{R}^2$

Formalizes the canonical Darboux coordinate geometry on $T^* \mathbb{R}^2$ in Section 1 of
`main.tex` (`arXiv:2305.03579`): the coordinate functions
$(x, y, p, q)$, their exterior derivatives $(\mathrm{d}x, \mathrm{d}y, \mathrm{d}p, \mathrm{d}q)$,
the coordinate expression $\Omega = \mathrm{d}x \wedge \mathrm{d}p + \mathrm{d}y \wedge \mathrm{d}q$
of `TauCeti.CotangentBundle.symplecticForm`, the Darboux tangent frame
$(\partial_x, \partial_y, \partial_p, \partial_q)$, the general five-coefficient Monge-Ampère
$2$-form $\alpha$, and its Pfaffian $\mathrm{Pf}(\alpha) = -B^2 + AC - DE$.

## Main declarations

- `Papers.arxiv_2305_03579.E2`, `Papers.arxiv_2305_03579.finrank_e2`,
  `Papers.arxiv_2305_03579.CotangentE2`, `Papers.arxiv_2305_03579.e2Basis`,
  `Papers.arxiv_2305_03579.volXY`: the Euclidean base plane $\mathbb{R}^2$, its cotangent bundle
  $T^* \mathbb{R}^2$, orthonormal frame, and area form $\mathrm{d}x \wedge \mathrm{d}y$.
- `Papers.arxiv_2305_03579.coordX`, `Papers.arxiv_2305_03579.coordY`,
  `Papers.arxiv_2305_03579.coordP`, `Papers.arxiv_2305_03579.coordQ`,
  `Papers.arxiv_2305_03579.cotangentToFin4`, `Papers.arxiv_2305_03579.cotangentFromFin4`,
  `Papers.arxiv_2305_03579.darbouxModelEquiv`, `Papers.arxiv_2305_03579.darbouxModelBasis`:
  global smooth Darboux coordinates identifying $T^* \mathbb{R}^2$ and its model space with
  $\mathbb{R}^4$.
- `Papers.arxiv_2305_03579.dx`, `Papers.arxiv_2305_03579.dy`,
  `Papers.arxiv_2305_03579.dp`, `Papers.arxiv_2305_03579.dq`,
  `Papers.arxiv_2305_03579.symplecticForm_cotangentE2_eq`,
  `Papers.arxiv_2305_03579.darbouxBasis`: coordinate $1$-forms, Darboux tangent basis, and
  canonical symplectic $2$-form identity $\Omega = \mathrm{d}x \wedge \mathrm{d}p +
  \mathrm{d}y \wedge \mathrm{d}q$.
- `Papers.arxiv_2305_03579.maTwoForm`,
  `Papers.arxiv_2305_03579.isMongeAmpereStructure_maTwoForm`,
  `Papers.arxiv_2305_03579.isMongeAmpereStructure_cotangentE2_iff`: the general $2$-form $\alpha$
  in Darboux coordinates, verification that $\Omega \wedge \alpha = 0$, and the pointwise
  characterization $\alpha_z(\partial_x, \partial_p) + \alpha_z(\partial_y, \partial_q) = 0$.
- `Papers.arxiv_2305_03579.pfaffianExpr`,
  `Papers.arxiv_2305_03579.hasPfaffian_maTwoForm`,
  `Papers.arxiv_2305_03579.pfaffian_maTwoForm`,
  `Papers.arxiv_2305_03579.isNonDegenerateMA_maTwoForm_iff`: explicit Pfaffian formula
  $\mathrm{Pf}(\alpha) = -B^2 + AC - DE$ and non-degeneracy criterion.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - Section 1: `symplecticForm_cotangentE2_eq`.
  - Section 1: `maTwoForm`,
    `isMongeAmpereStructure_maTwoForm`, `isMongeAmpereStructure_cotangentE2_iff`.
  - Section 1 and Section 3.2.3
    (`\mathrm{Pf}(\alpha) = -B^2 + AC - DE`):
    `pfaffianExpr`, `hasPfaffian_maTwoForm`, `pfaffian_maTwoForm`,
    `isNonDegenerateMA_maTwoForm_iff`.

## Formalization Notes

None.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

namespace Papers.arxiv_2305_03579

noncomputable section

/-- Base plane `ℝ²` as a Euclidean space of dimension `2`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The base plane `E2` has real dimension `2`. -/
theorem finrank_e2 : Module.finrank ℝ E2 = 2 := by
  simp [E2]

/-- Cotangent bundle `T* E2`, modelled on `𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)`. -/
abbrev CotangentE2 : Type := TauCeti.CotangentBundle 𝓘(ℝ, E2) E2

/-- Standard orthonormal basis of `E2`: `e₀ = (1, 0)` and `e₁ = (0, 1)`. -/
def e2Basis : OrthonormalBasis (Fin 2) ℝ E2 := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem e2_eq_smul_basis (x : E2) : x = x 0 • e2Basis 0 + x 1 • e2Basis 1 := by
  ext i; fin_cases i <;> simp [e2Basis, EuclideanSpace.basisFun_apply]

/-- First base coordinate `x` on `E2`. -/
def coordXBase : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0

/-- Second base coordinate `y` on `E2`. -/
def coordYBase : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

@[simp]
theorem coordXBase_apply (x : E2) : coordXBase x = x.ofLp 0 := by rfl

@[simp]
theorem coordYBase_apply (x : E2) : coordYBase x = x.ofLp 1 := by rfl

@[simp]
theorem e2Basis_zero_ofLp (i : Fin 2) :
    (e2Basis 0).ofLp i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [e2Basis, EuclideanSpace.basisFun_apply]

@[simp]
theorem e2Basis_one_ofLp (i : Fin 2) :
    (e2Basis 1).ofLp i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [e2Basis, EuclideanSpace.basisFun_apply]

theorem clm_e2_apply (L : E2 →L[ℝ] ℝ) (x : E2) :
    L x = x.ofLp 0 * L (e2Basis 0) + x.ofLp 1 * L (e2Basis 1) := by
  conv_lhs => rw [e2_eq_smul_basis x]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Smooth coordinate `1`-form `dx` on `E2`. -/
def dxBase : TauCeti.SmoothForm 𝓘(ℝ, E2) E2 ℝ 1 :=
  TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ E2 ℝ 0 coordXBase)

/-- Smooth coordinate `1`-form `dy` on `E2`. -/
def dyBase : TauCeti.SmoothForm 𝓘(ℝ, E2) E2 ℝ 1 :=
  TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ E2 ℝ 0 coordYBase)

/-- Standard volume `2`-form `dx ∧ dy` on `E2`. -/
def volXY : TauCeti.SmoothTwoForm 𝓘(ℝ, E2) E2 := TauCeti.SmoothForm.wedge dxBase dyBase

@[simp]
theorem volXY_apply (x : E2) (u v : TangentSpace 𝓘(ℝ, E2) x) :
    volXY.1 x ![u, v] = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by
  simp only [volXY, TauCeti.SmoothForm.wedge_apply_one_one, dxBase, dyBase,
    TauCeti.SmoothForm.const_apply, NormedSpace.fromTangentSpace_apply]
  have heval (L : E2 →L[ℝ] ℝ) (w : TangentSpace 𝓘(ℝ, E2) x) :
      ContinuousAlternatingMap.ofSubsingleton ℝ E2 ℝ 0 L (fun i ↦ ![w] i) = L w := by
    have h1 : (fun i : Fin 1 ↦ ![w] i) = (fun _ : Fin 1 ↦ (w : E2)) :=
      funext fun i ↦ by fin_cases i; rfl
    rw [h1]
    change ContinuousAlternatingMap.ofSubsingleton ℝ E2 ℝ 0 L (fun _ : Fin 1 ↦ (w : E2)) = L w
    exact ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ E2 ℝ 0 L (fun _ ↦ (w : E2))
  rw [heval coordXBase u, heval coordYBase v, heval coordXBase v, heval coordYBase u]
  change u.ofLp 0 * v.ofLp 1 - v.ofLp 0 * u.ofLp 1 = _
  ring

/-- Smooth coordinate function `x` on `T* E2`. -/
def coordX : CotangentE2 → ℝ := fun z ↦ z.proj 0

/-- Smooth coordinate function `y` on `T* E2`. -/
def coordY : CotangentE2 → ℝ := fun z ↦ z.proj 1

/-- Smooth coordinate function `p` on `T* E2`. -/
def coordP : CotangentE2 → ℝ := fun z ↦ z.2 (e2Basis 0)

/-- Smooth coordinate function `q` on `T* E2`. -/
def coordQ : CotangentE2 → ℝ := fun z ↦ z.2 (e2Basis 1)

@[simp] theorem coordX_apply (z : CotangentE2) : coordX z = z.proj 0 := by rfl
@[simp] theorem coordY_apply (z : CotangentE2) : coordY z = z.proj 1 := by rfl
@[simp] theorem coordP_apply (z : CotangentE2) : coordP z = z.2 (e2Basis 0) := by rfl
@[simp] theorem coordQ_apply (z : CotangentE2) : coordQ z = z.2 (e2Basis 1) := by rfl

/-- Smoothness of the coordinate function `coordX` on `T* E2`. -/
theorem contMDiff_coordX : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞ coordX := by
  exact coordXBase.contMDiff.comp (Bundle.contMDiff_proj _)

/-- Smoothness of the coordinate function `coordY` on `T* E2`. -/
theorem contMDiff_coordY : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞ coordY := by
  exact coordYBase.contMDiff.comp (Bundle.contMDiff_proj _)

private theorem contMDiff_eval_basis (i : Fin 2) :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : CotangentE2 ↦ z.2 (e2Basis i)) := by
  intro z₀
  have hid : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) ∞ (fun z : CotangentE2 ↦ z) z₀ := contMDiffAt_id
  have htriv := (Bundle.contMDiffAt_totalSpace_iff (F := E2 →L[ℝ] ℝ)).mp hid
  have h2 : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ, E2 →L[ℝ] ℝ) ∞
      (fun z : CotangentE2 ↦ (trivializationAt (E2 →L[ℝ] ℝ)
        (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) z₀.proj z).2) z₀ := htriv.2
  have h3 : (fun z : CotangentE2 ↦ (trivializationAt (E2 →L[ℝ] ℝ)
      (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) z₀.proj z).2 (e2Basis i)) =
      fun z : CotangentE2 ↦ z.2 (e2Basis i) := by
    funext z
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_comp, TangentBundle.symmL_model_space]
    rfl
  rw [← h3]
  exact (ContinuousLinearMap.apply ℝ ℝ (e2Basis i)).contMDiff.contMDiffAt.comp z₀ h2

/-- Smoothness of the coordinate function `coordP` on `T* E2`. -/
theorem contMDiff_coordP : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞ coordP := by
  exact contMDiff_eval_basis 0

/-- Smoothness of the coordinate function `coordQ` on `T* E2`. -/
theorem contMDiff_coordQ : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞ coordQ := by
  exact contMDiff_eval_basis 1

/-- Smooth map representing the `x` coordinate on `T* E2`. -/
def coordXMap : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ := ⟨coordX, contMDiff_coordX⟩

/-- Smooth map representing the `y` coordinate on `T* E2`. -/
def coordYMap : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ := ⟨coordY, contMDiff_coordY⟩

/-- Smooth map representing the `p` coordinate on `T* E2`. -/
def coordPMap : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ := ⟨coordP, contMDiff_coordP⟩

/-- Smooth map representing the `q` coordinate on `T* E2`. -/
def coordQMap : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ := ⟨coordQ, contMDiff_coordQ⟩

@[simp] theorem coordXMap_apply (z : CotangentE2) : coordXMap z = z.proj 0 := by rfl
@[simp] theorem coordYMap_apply (z : CotangentE2) : coordYMap z = z.proj 1 := by rfl
@[simp] theorem coordPMap_apply (z : CotangentE2) : coordPMap z = z.2 (e2Basis 0) := by rfl
@[simp] theorem coordQMap_apply (z : CotangentE2) : coordQMap z = z.2 (e2Basis 1) := by rfl

/-- Continuous linear equivalence between the cotangent model space `E2 × (E2 →L[ℝ] ℝ)` and `ℝ⁴`
given by `(u, α) ↦ ![u₀, u₁, α(e₀), α(e₁)]`. -/
def darbouxModelEquiv : (E2 × (E2 →L[ℝ] ℝ)) ≃L[ℝ] (Fin 4 → ℝ) :=
  have : FiniteDimensional ℝ (E2 →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E2 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E2 →L[ℝ] ℝ).finiteDimensional
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ ![w.1.ofLp 0, w.1.ofLp 1, w.2 (e2Basis 0), w.2 (e2Basis 1)]
      invFun := fun c ↦ (c 0 • e2Basis 0 + c 1 • e2Basis 1, c 2 • coordXBase + c 3 • coordYBase)
      left_inv := fun w ↦ by
        refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_)
        · fin_cases i <;> simp
        · change w.2 (e2Basis 0) * coordXBase u + w.2 (e2Basis 1) * coordYBase u = w.2 u
          rw [clm_e2_apply w.2 u, coordXBase_apply, coordYBase_apply]; ring
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun a u ↦ by ext i; fin_cases i <;> rfl }

@[simp]
theorem darbouxModelEquiv_apply (w : E2 × (E2 →L[ℝ] ℝ)) :
    darbouxModelEquiv w = ![w.1.ofLp 0, w.1.ofLp 1, w.2 (e2Basis 0), w.2 (e2Basis 1)] := by rfl

@[simp]
theorem darbouxModelEquiv_symm_apply (c : Fin 4 → ℝ) :
    darbouxModelEquiv.symm c =
      (c 0 • e2Basis 0 + c 1 • e2Basis 1, c 2 • coordXBase + c 3 • coordYBase) := by rfl

/-- Standard Darboux basis `(∂_x, ∂_y, ∂_p, ∂_q)` of the model space `E2 × (E2 →L[ℝ] ℝ)`. -/
def darbouxModelBasis : Module.Basis (Fin 4) ℝ (E2 × (E2 →L[ℝ] ℝ)) :=
  Module.Basis.ofEquivFun darbouxModelEquiv.toLinearEquiv

@[simp]
theorem darbouxModelBasis_zero : darbouxModelBasis 0 = (e2Basis 0, 0) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;>
    [fin_cases i; skip] <;> simp [darbouxModelBasis]

@[simp]
theorem darbouxModelBasis_one : darbouxModelBasis 1 = (e2Basis 1, 0) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;>
    [fin_cases i; skip] <;> simp [darbouxModelBasis]

@[simp]
theorem darbouxModelBasis_two : darbouxModelBasis 2 = (0, coordXBase) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;>
    simp [darbouxModelBasis]

@[simp]
theorem darbouxModelBasis_three : darbouxModelBasis 3 = (0, coordYBase) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;>
    simp [darbouxModelBasis]

@[simp]
theorem darbouxModelBasis_repr (w : E2 × (E2 →L[ℝ] ℝ)) :
    darbouxModelBasis.repr w = darbouxModelEquiv w := by
  ext i; fin_cases i <;> simp [darbouxModelBasis]

/-- Global Darboux coordinate map `CotangentE2 → (Fin 4 → ℝ)` sending `z` to `![x, y, p, q]`. -/
def cotangentToFin4 (z : CotangentE2) : Fin 4 → ℝ :=
  ![coordX z, coordY z, coordP z, coordQ z]

/-- Inverse global Darboux coordinate map `(Fin 4 → ℝ) → CotangentE2`. -/
def cotangentFromFin4 (c : Fin 4 → ℝ) : CotangentE2 :=
  TotalSpace.mk' (E2 →L[ℝ] ℝ)
    (c 0 • e2Basis 0 + c 1 • e2Basis 1) (c 2 • coordXBase + c 3 • coordYBase)

/-- Coordinate tuple formula for `cotangentToFin4`. -/
theorem cotangentToFin4_apply (z : CotangentE2) :
    cotangentToFin4 z = ![z.proj 0, z.proj 1, z.2 (e2Basis 0), z.2 (e2Basis 1)] := by rfl

@[simp]
theorem cotangentFromFin4_proj (c : Fin 4 → ℝ) :
    (cotangentFromFin4 c).proj = c 0 • e2Basis 0 + c 1 • e2Basis 1 := by rfl

@[simp]
theorem cotangentFromFin4_snd (c : Fin 4 → ℝ) :
    (cotangentFromFin4 c).2 = c 2 • coordXBase + c 3 • coordYBase := by rfl

@[simp]
theorem cotangentToFin4_fromFin4 (c : Fin 4 → ℝ) :
    cotangentToFin4 (cotangentFromFin4 c) = c := by
  ext i
  fin_cases i
  · simp [cotangentToFin4, cotangentFromFin4, coordX]
  · simp [cotangentToFin4, cotangentFromFin4, coordY]
  · change (c 2 • coordXBase + c 3 • coordYBase : E2 →L[ℝ] ℝ) (e2Basis 0) = c 2
    simp
  · change (c 2 • coordXBase + c 3 • coordYBase : E2 →L[ℝ] ℝ) (e2Basis 1) = c 3
    simp

@[simp]
theorem cotangentFromFin4_toFin4 (z : CotangentE2) :
    cotangentFromFin4 (cotangentToFin4 z) = z := by
  refine TauCeti.CotangentBundle.ext (PiLp.ext fun i ↦ ?_) fun v ↦ ?_
  · fin_cases i <;> simp [cotangentFromFin4, cotangentToFin4, coordX, coordY]
  · let L : E2 →L[ℝ] ℝ := z.2
    let u : E2 := v
    change L (e2Basis 0) * coordXBase u + L (e2Basis 1) * coordYBase u = L u
    rw [clm_e2_apply L u, coordXBase_apply, coordYBase_apply]; ring

/-- Smoothness of `cotangentToFin4`. -/
theorem contMDiff_cotangentToFin4 :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ, Fin 4 → ℝ) ∞ cotangentToFin4 := by
  rw [contMDiff_pi_module_iff]
  intro i
  fin_cases i
  · exact contMDiff_coordX
  · exact contMDiff_coordY
  · exact contMDiff_coordP
  · exact contMDiff_coordQ

/-- Smoothness of `cotangentFromFin4`. -/
theorem contMDiff_cotangentFromFin4 :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) ∞ cotangentFromFin4 := by
  intro c₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ E2 (E2 →L[ℝ] ℝ) ∘L
      darbouxModelEquiv.symm.toContinuousLinearMap).contMDiff.contMDiffAt
  · have htriv : (fun c : Fin 4 → ℝ ↦ (trivializationAt (E2 →L[ℝ] ℝ)
        (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) (cotangentFromFin4 c₀).proj
        (cotangentFromFin4 c)).2) =
        fun c : Fin 4 → ℝ ↦ (darbouxModelEquiv.symm c).2 := by
      funext c
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.id_comp, TangentBundle.symmL_model_space]
      rfl
    rw [htriv]
    exact (ContinuousLinearMap.snd ℝ E2 (E2 →L[ℝ] ℝ) ∘L
      darbouxModelEquiv.symm.toContinuousLinearMap).contMDiff.contMDiffAt

/-- Smooth `1`-form `dx` on `T* E2`. -/
def dx : TauCeti.SmoothForm (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) CotangentE2 ℝ 1 :=
  TauCeti.mextDerivₗ _ 0 (TauCeti.SmoothForm.ofFunction coordXMap)

/-- Smooth `1`-form `dy` on `T* E2`. -/
def dy : TauCeti.SmoothForm (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) CotangentE2 ℝ 1 :=
  TauCeti.mextDerivₗ _ 0 (TauCeti.SmoothForm.ofFunction coordYMap)

/-- Smooth `1`-form `dp` on `T* E2`. -/
def dp : TauCeti.SmoothForm (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) CotangentE2 ℝ 1 :=
  TauCeti.mextDerivₗ _ 0 (TauCeti.SmoothForm.ofFunction coordPMap)

/-- Smooth `1`-form `dq` on `T* E2`. -/
def dq : TauCeti.SmoothForm (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) CotangentE2 ℝ 1 :=
  TauCeti.mextDerivₗ _ 0 (TauCeti.SmoothForm.ofFunction coordQMap)

private theorem mextDeriv_ofFunction_linear_cotangent
    (f : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (L : (E2 × (E2 →L[ℝ] ℝ)) →L[ℝ] ℝ)
    (hlin : ∀ z w, (writtenInExtChartAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) z
      (f : CotangentE2 → ℝ)) w = L w) (z : CotangentE2)
    (v : Fin 1 → TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (TauCeti.mextDerivₗ (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 0
      (TauCeti.SmoothForm.ofFunction f)).1 z v = L (v 0) := by
  rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_apply_eq_mfderiv_apply]
  have hhas :
      HasMFDerivAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) (f : CotangentE2 → ℝ) z L := by
    refine ⟨(f.contMDiff z).continuousAt, ?_⟩
    rw [show (writtenInExtChartAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) z
      (f : CotangentE2 → ℝ)) = L from funext (hlin z)]
    exact L.hasFDerivWithinAt
  rw [hhas.mfderiv]; rfl

@[simp]
theorem dx_apply (z : CotangentE2)
    (v : Fin 1 → TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) : dx.1 z v = (v 0).1 0 := by
  exact mextDeriv_ofFunction_linear_cotangent coordXMap
    (coordXBase.comp (ContinuousLinearMap.fst ℝ E2 (E2 →L[ℝ] ℝ))) (fun z w ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq]
      rw [TauCeti.CotangentBundle.extChartAt_symm_apply z w.2 (by simp)]; rfl) z v

@[simp]
theorem dy_apply (z : CotangentE2)
    (v : Fin 1 → TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) : dy.1 z v = (v 0).1 1 := by
  exact mextDeriv_ofFunction_linear_cotangent coordYMap
    (coordYBase.comp (ContinuousLinearMap.fst ℝ E2 (E2 →L[ℝ] ℝ))) (fun z w ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq]
      rw [TauCeti.CotangentBundle.extChartAt_symm_apply z w.2 (by simp)]; rfl) z v

@[simp]
theorem dp_apply (z : CotangentE2)
    (v : Fin 1 → TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    dp.1 z v = (v 0).2 (e2Basis 0) := by
  exact mextDeriv_ofFunction_linear_cotangent coordPMap
    ((ContinuousLinearMap.apply ℝ ℝ (e2Basis 0)).comp
      (ContinuousLinearMap.snd ℝ E2 (E2 →L[ℝ] ℝ)))
    (fun z w ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq]
      rw [TauCeti.CotangentBundle.extChartAt_symm_apply z w.2 (by simp)]
      simp only [coordPMap_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl) z v

@[simp]
theorem dq_apply (z : CotangentE2)
    (v : Fin 1 → TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    dq.1 z v = (v 0).2 (e2Basis 1) := by
  exact mextDeriv_ofFunction_linear_cotangent coordQMap
    ((ContinuousLinearMap.apply ℝ ℝ (e2Basis 1)).comp
      (ContinuousLinearMap.snd ℝ E2 (E2 →L[ℝ] ℝ)))
    (fun z w ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq]
      rw [TauCeti.CotangentBundle.extChartAt_symm_apply z w.2 (by simp)]
      simp only [coordQMap_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl) z v

private theorem symplecticForm_cotangentE2_apply (z : CotangentE2)
    (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2).1 z ![u, v] =
      v.2 u.1 - u.2 v.1 := by
  rw [TauCeti.CotangentBundle.symplecticForm_apply]
  change TauCeti.strongDualCotangentSymplecticForm u v = _
  exact TauCeti.strongDualCotangentSymplecticForm_apply u v

private theorem symplecticForm_cotangentE2_pt (z : CotangentE2)
    (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2).1 z ![u, v] =
      (TauCeti.SmoothForm.wedge dx dp).1 z ![u, v] +
      (TauCeti.SmoothForm.wedge dy dq).1 z ![u, v] := by
  simp only [symplecticForm_cotangentE2_apply, TauCeti.SmoothForm.wedge_apply_one_one,
    dx_apply, dp_apply, dy_apply, dq_apply, Matrix.cons_val_zero]
  change v.2 u.1 - u.2 v.1 = _
  rw [clm_e2_apply v.2 u.1, clm_e2_apply u.2 v.1]
  ring

/-- Canonical symplectic form on `T* E2` in Darboux coordinates:
`ω = dx ∧ dp + dy ∧ dq`. -/
theorem symplecticForm_cotangentE2_eq :
    TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2 =
      TauCeti.SmoothForm.wedge dx dp + TauCeti.SmoothForm.wedge dy dq := by
  apply Subtype.ext; funext z; ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  exact symplecticForm_cotangentE2_pt z (v 0) (v 1)

/-- Linear coordinate equivalence identifying `T_z (T* ℝ²)` with `ℝ⁴` in the Darboux basis
`(∂_x, ∂_y, ∂_p, ∂_q)`. -/
def darbouxEquiv (z : CotangentE2) :
    TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun w := ![w.1.ofLp 0, w.1.ofLp 1, w.2 (e2Basis 0), w.2 (e2Basis 1)]
  invFun c := (c 0 • e2Basis 0 + c 1 • e2Basis 1, c 2 • coordXBase + c 3 • coordYBase)
  left_inv w := by
    refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_)
    · fin_cases i <;> simp
    · change w.2 (e2Basis 0) * coordXBase u + w.2 (e2Basis 1) * coordYBase u = w.2 u
      rw [clm_e2_apply w.2 u, coordXBase_apply, coordYBase_apply]; ring
  right_inv c := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' a u := by ext i; fin_cases i <;> rfl

@[simp]
theorem darbouxEquiv_apply (z : CotangentE2)
    (w : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    darbouxEquiv z w = ![w.1.ofLp 0, w.1.ofLp 1, w.2 (e2Basis 0), w.2 (e2Basis 1)] := by rfl

@[simp]
theorem darbouxEquiv_symm_apply (z : CotangentE2) (c : Fin 4 → ℝ) :
    (darbouxEquiv z).symm c =
      (c 0 • e2Basis 0 + c 1 • e2Basis 1, c 2 • coordXBase + c 3 • coordYBase) := by rfl

/-- The canonical Darboux basis `(∂_x, ∂_y, ∂_p, ∂_q)` of `T_z (T* ℝ²)`. -/
def darbouxBasis (z : CotangentE2) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :=
  Module.Basis.ofEquivFun (darbouxEquiv z)

@[simp]
theorem darbouxBasis_zero (z : CotangentE2) : darbouxBasis z 0 = (e2Basis 0, 0) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;>
    [fin_cases i; skip] <;> simp [darbouxBasis]

@[simp]
theorem darbouxBasis_one (z : CotangentE2) : darbouxBasis z 1 = (e2Basis 1, 0) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;>
    [fin_cases i; skip] <;> simp [darbouxBasis]

@[simp] theorem darbouxBasis_two (z : CotangentE2) : darbouxBasis z 2 = (0, coordXBase) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;> simp [darbouxBasis]

@[simp] theorem darbouxBasis_three (z : CotangentE2) : darbouxBasis z 3 = (0, coordYBase) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousLinearMap.ext fun u ↦ ?_) <;> simp [darbouxBasis]

@[simp] theorem darbouxBasis_repr_zero (z : CotangentE2)
    (w : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (darbouxBasis z).repr w 0 = w.1.ofLp 0 := by simp [darbouxBasis]

@[simp] theorem darbouxBasis_repr_one (z : CotangentE2)
    (w : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (darbouxBasis z).repr w 1 = w.1.ofLp 1 := by simp [darbouxBasis]

@[simp] theorem darbouxBasis_repr_two (z : CotangentE2)
    (w : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (darbouxBasis z).repr w 2 = w.2 (e2Basis 0) := by simp [darbouxBasis]

@[simp] theorem darbouxBasis_repr_three (z : CotangentE2)
    (w : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (darbouxBasis z).repr w 3 = w.2 (e2Basis 1) := by simp [darbouxBasis]

/-- Evaluation of the canonical symplectic form `ω` on pairs of Darboux basis vectors. -/
theorem symplecticForm_darbouxBasis (z : CotangentE2) (i j : Fin 4) :
    (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2).1 z
        ![darbouxBasis z i, darbouxBasis z j] =
      if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else
      if i = 1 ∧ j = 3 then 1 else if i = 3 ∧ j = 1 then -1 else 0 := by
  rw [symplecticForm_cotangentE2_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Evaluation of `π^* volXY` on pairs of Darboux basis vectors. -/
theorem piVolXY_darbouxBasis (z : CotangentE2) (i j : Fin 4) :
    (TauCeti.SmoothForm.mpullback (TotalSpace.proj : CotangentE2 → E2)
        (Bundle.contMDiff_proj _) volXY).1 z ![darbouxBasis z i, darbouxBasis z j] =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  let u₀ : TangentSpace 𝓘(ℝ, E2) z.proj := (darbouxBasis z i).1
  let u₁ : TangentSpace 𝓘(ℝ, E2) z.proj := (darbouxBasis z j).1
  have hv : (fun k : Fin 2 ↦ mfderiv (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ, E2)
      (TotalSpace.proj : CotangentE2 → E2) z (![darbouxBasis z i, darbouxBasis z j] k)) =
      ![u₀, u₁] := by
    ext k; rw [Bundle.mfderiv_proj]; fin_cases k <;> rfl
  rw [TauCeti.SmoothForm.mpullback_apply, hv, volXY_apply]
  fin_cases i <;> fin_cases j <;> simp [u₀, u₁]

/-- Expansion of a wedge product `φ ∧ ψ` of smooth `2`-forms on the Darboux basis at `z`. -/
theorem smoothTwoForm_wedge_darbouxBasis
    (φ ψ : TauCeti.SmoothTwoForm (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) CotangentE2)
    (z : CotangentE2) :
    (TauCeti.SmoothForm.wedge φ ψ).1 z (darbouxBasis z) =
      φ.1 z ![darbouxBasis z 0, darbouxBasis z 1] *
          ψ.1 z ![darbouxBasis z 2, darbouxBasis z 3] -
        φ.1 z ![darbouxBasis z 0, darbouxBasis z 2] *
          ψ.1 z ![darbouxBasis z 1, darbouxBasis z 3] +
        φ.1 z ![darbouxBasis z 0, darbouxBasis z 3] *
          ψ.1 z ![darbouxBasis z 1, darbouxBasis z 2] +
        φ.1 z ![darbouxBasis z 1, darbouxBasis z 2] *
          ψ.1 z ![darbouxBasis z 0, darbouxBasis z 3] -
        φ.1 z ![darbouxBasis z 1, darbouxBasis z 3] *
          ψ.1 z ![darbouxBasis z 0, darbouxBasis z 2] +
        φ.1 z ![darbouxBasis z 2, darbouxBasis z 3] *
          ψ.1 z ![darbouxBasis z 0, darbouxBasis z 1] := by
  have h0 : (TauCeti.SmoothForm.wedge φ ψ).1 z (darbouxBasis z) =
      (TauCeti.RoughForm.wedge φ.1 ψ.1 z)
        ![darbouxBasis z 0, darbouxBasis z 1, darbouxBasis z 2, darbouxBasis z 3] := by
    rw [TauCeti.SmoothForm.coe_wedge φ ψ]
    congr 1
    exact (FinVec.etaExpand_eq (darbouxBasis z : Fin 4 → _)).symm
  have h1 : (TauCeti.RoughForm.wedge φ.1 ψ.1 z)
        ![darbouxBasis z 0, darbouxBasis z 1, darbouxBasis z 2, darbouxBasis z 3] =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (φ.1 z) (ψ.1 z)
        ![darbouxBasis z 0, darbouxBasis z 1, darbouxBasis z 2, darbouxBasis z 3] :=
    congrArg (fun f ↦ f ![darbouxBasis z 0, darbouxBasis z 1, darbouxBasis z 2, darbouxBasis z 3])
      ((congrArg (fun g : TauCeti.RoughForm _ _ _ _ ↦ g z)
        (TauCeti.RoughForm.wedge_def φ.1 ψ.1)).trans
        (TauCeti.RoughForm.wedgeWith_apply' (ContinuousLinearMap.mul ℝ ℝ) φ.1 ψ.1 z))
  exact (h0.trans h1).trans (ContinuousAlternatingMap.pairedWedge_mul_apply_two_two _ _
    (darbouxBasis z 0) (darbouxBasis z 1) (darbouxBasis z 2) (darbouxBasis z 3))

/-- On the Darboux basis `(∂_x, ∂_y, ∂_p, ∂_q)`, `(ω ∧ ω)` takes the constant value `-2`. -/
theorem wedge_symplecticForm_self_darbouxBasis (z : CotangentE2) :
    (TauCeti.SmoothForm.wedge
      (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2)
      (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2)).1 z (darbouxBasis z) = -2 := by
  rw [smoothTwoForm_wedge_darbouxBasis]
  simp only [symplecticForm_darbouxBasis]
  norm_num

/-- Pointwise coordinate characterization of `IsMongeAmpereStructure α` on `T* E2`:
`ω ∧ α = 0` holds iff `α_z(∂_x, ∂_p) + α_z(∂_y, ∂_q) = 0` for every `z : CotangentE2`. -/
theorem isMongeAmpereStructure_cotangentE2_iff
    (α : TauCeti.SmoothTwoForm (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) CotangentE2) :
    IsMongeAmpereStructure α ↔
      ∀ z : CotangentE2,
        α.1 z ![darbouxBasis z 0, darbouxBasis z 2] +
          α.1 z ![darbouxBasis z 1, darbouxBasis z 3] = 0 := by
  have hw : ∀ z : CotangentE2,
      (TauCeti.SmoothForm.wedge
        (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2) α).1 z (darbouxBasis z) =
      -(α.1 z ![darbouxBasis z 0, darbouxBasis z 2] +
        α.1 z ![darbouxBasis z 1, darbouxBasis z 3]) := by
    intro z
    rw [smoothTwoForm_wedge_darbouxBasis]
    simp only [symplecticForm_darbouxBasis, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, zero_mul, one_mul]
    ring
  constructor
  · intro h z
    rw [isMongeAmpereStructure_iff] at h
    have hz := hw z
    rw [h] at hz
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] at hz
    exact neg_eq_zero.mp hz.symm
  · intro h
    rw [isMongeAmpereStructure_iff]
    apply Subtype.ext
    funext z
    refine (ContinuousAlternatingMap.map_basis_eq_zero_iff _ (darbouxBasis z)).mp ?_
    rw [hw z, h z, neg_zero]

/-- General `2`-form `α = A dp ∧ dy + B (dx ∧ dp - dy ∧ dq) + C dx ∧ dq + D dp ∧ dq + E dx ∧ dy`
defining a Monge–Ampère structure in Darboux coordinates on `T* E2`. -/
def maTwoForm
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    TauCeti.SmoothTwoForm (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) CotangentE2 :=
  TauCeti.SmoothForm.funSMulₗ A (TauCeti.SmoothForm.wedge dp dy) +
    TauCeti.SmoothForm.funSMulₗ B
      (TauCeti.SmoothForm.wedge dx dp - TauCeti.SmoothForm.wedge dy dq) +
    TauCeti.SmoothForm.funSMulₗ C (TauCeti.SmoothForm.wedge dx dq) +
    TauCeti.SmoothForm.funSMulₗ D (TauCeti.SmoothForm.wedge dp dq) +
    TauCeti.SmoothForm.funSMulₗ E (TauCeti.SmoothForm.wedge dx dy)

/-- Definitional unfolding of `maTwoForm`. -/
theorem maTwoForm_def
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    maTwoForm A B C D E =
      TauCeti.SmoothForm.funSMulₗ A (TauCeti.SmoothForm.wedge dp dy) +
        TauCeti.SmoothForm.funSMulₗ B
          (TauCeti.SmoothForm.wedge dx dp - TauCeti.SmoothForm.wedge dy dq) +
        TauCeti.SmoothForm.funSMulₗ C (TauCeti.SmoothForm.wedge dx dq) +
        TauCeti.SmoothForm.funSMulₗ D (TauCeti.SmoothForm.wedge dp dq) +
        TauCeti.SmoothForm.funSMulₗ E (TauCeti.SmoothForm.wedge dx dy) := by rfl

/-- Evaluation formula for `maTwoForm` on a pair of tangent vectors at `z : T* E2`. -/
@[simp]
theorem maTwoForm_apply
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2)
    (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    (maTwoForm A B C D E).1 z ![u, v] =
      A z * (u.2 (e2Basis 0) * v.1.ofLp 1 - v.2 (e2Basis 0) * u.1.ofLp 1) +
        B z * ((u.1.ofLp 0 * v.2 (e2Basis 0) - v.1.ofLp 0 * u.2 (e2Basis 0)) -
          (u.1.ofLp 1 * v.2 (e2Basis 1) - v.1.ofLp 1 * u.2 (e2Basis 1))) +
        C z * (u.1.ofLp 0 * v.2 (e2Basis 1) - v.1.ofLp 0 * u.2 (e2Basis 1)) +
        D z * (u.2 (e2Basis 0) * v.2 (e2Basis 1) - v.2 (e2Basis 0) * u.2 (e2Basis 1)) +
        E z * (u.1.ofLp 0 * v.1.ofLp 1 - v.1.ofLp 0 * u.1.ofLp 1) := by
  rw [maTwoForm_def]
  simp only [TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    TauCeti.SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    TauCeti.SmoothForm.wedge_apply_one_one, dx_apply, dy_apply, dp_apply, dq_apply,
    Matrix.cons_val_zero]

/-- Evaluation of `maTwoForm A B C D E` on pairs of Darboux basis vectors. -/
theorem maTwoForm_darbouxBasis
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) (i j : Fin 4) :
    (maTwoForm A B C D E).1 z ![darbouxBasis z i, darbouxBasis z j] =
      if i = 0 ∧ j = 1 then E z else if i = 1 ∧ j = 0 then -E z else
      if i = 0 ∧ j = 2 then B z else if i = 2 ∧ j = 0 then -B z else
      if i = 0 ∧ j = 3 then C z else if i = 3 ∧ j = 0 then -C z else
      if i = 1 ∧ j = 2 then -A z else if i = 2 ∧ j = 1 then A z else
      if i = 1 ∧ j = 3 then -B z else if i = 3 ∧ j = 1 then B z else
      if i = 2 ∧ j = 3 then D z else if i = 3 ∧ j = 2 then -D z else 0 := by
  rw [maTwoForm_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Every `maTwoForm A B C D E` satisfies the Monge–Ampère condition `ω ∧ α = 0`. -/
theorem isMongeAmpereStructure_maTwoForm
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    IsMongeAmpereStructure (maTwoForm A B C D E) := by
  rw [isMongeAmpereStructure_cotangentE2_iff]
  intro z
  simp only [maTwoForm_darbouxBasis]
  norm_num

/-- The Pfaffian function `pf(α) = -B² + AC - DE` of `maTwoForm A B C D E`. -/
def pfaffianExpr
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) : ℝ :=
  -(B z) ^ 2 + A z * C z - D z * E z

/-- Definitional unfolding of `pfaffianExpr`. -/
theorem pfaffianExpr_def
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (z : CotangentE2) :
    pfaffianExpr A B C D E z = -(B z) ^ 2 + A z * C z - D z * E z := by rfl

private theorem alt_eq_smul_of_basis {E' ι : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] [Finite ι] (b : Module.Basis ι ℝ E')
    (A B : E' [⋀^ι]→L[ℝ] ℝ) (c : ℝ) (h : A b = c * B b) : A = c • B := by
  rw [← sub_eq_zero]
  refine (ContinuousAlternatingMap.map_basis_eq_zero_iff (A - c • B) b).mp ?_
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, h,
    sub_self]

/-- `maTwoForm A B C D E` has Pfaffian `pfaffianExpr A B C D E = -B² + AC - DE`. -/
theorem hasPfaffian_maTwoForm
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    HasPfaffian (maTwoForm A B C D E) (pfaffianExpr A B C D E) := by
  rw [hasPfaffian_iff]
  intro z
  have h1' : ((TauCeti.SmoothForm.wedge (maTwoForm A B C D E) (maTwoForm A B C D E)).1 z :
      TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z [⋀^Fin 4]→L[ℝ] ℝ) (darbouxBasis z) =
      pfaffianExpr A B C D E z * (-2) := by
    rw [smoothTwoForm_wedge_darbouxBasis]
    simp only [maTwoForm_darbouxBasis, pfaffianExpr_def]
    norm_num; ring
  have h2' : ((TauCeti.SmoothForm.wedge (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2)
      (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, E2) E2)).1 z :
      TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z [⋀^Fin 4]→L[ℝ] ℝ) (darbouxBasis z) =
      -2 := wedge_symplecticForm_self_darbouxBasis z
  exact alt_eq_smul_of_basis (darbouxBasis z) _ _ (pfaffianExpr A B C D E z)
    (h1'.trans (by rw [h2']))

/-- The intrinsic Pfaffian `pfaffian finrank_e2 (maTwoForm A B C D E)` equals
`pfaffianExpr A B C D E`. -/
@[simp]
theorem pfaffian_maTwoForm
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    pfaffian finrank_e2 (maTwoForm A B C D E) = pfaffianExpr A B C D E := by
  exact ((hasPfaffian_maTwoForm A B C D E).eq_pfaffian finrank_e2).symm

/-- Non-degeneracy of `maTwoForm A B C D E` holds iff `-B² + AC - DE ≠ 0` everywhere. -/
theorem isNonDegenerateMA_maTwoForm_iff
    (A B C D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    IsNonDegenerateMA (maTwoForm A B C D E) (pfaffianExpr A B C D E) ↔
      ∀ z : CotangentE2, -(B z) ^ 2 + A z * C z - D z * E z ≠ 0 := by
  rw [isNonDegenerateMA_iff]
  exact and_iff_right (hasPfaffian_maTwoForm A B C D E)

end

end Papers.arxiv_2305_03579
