module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Daniele Venturi,
   "Coordinate-adaptive integration of PDEs on tensor manifolds", arXiv:2308.02659,
   https://arxiv.org/abs/2308.02659. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinate Flows and Convective-Derivative PDE Formulation

Formalization of the Section 2 preamble (equations `\eqref{nonlinear_IBVP}`--`\eqref{Qdef}`) of
Dektor and Venturi, *Coordinate-adaptive integration of PDEs on tensor manifolds*
(`arXiv:2308.02659`), under standard Lean axioms.

## Mathematical Scope

Given an initial/boundary value problem `\eqref{nonlinear_IBVP}` for a scalar field $u(\bm{x}, t)$
on a spatial domain $\Omega \subseteq \mathbb{R}^d$ over $t \in [0, T]$, we formalize:
- Time-dependent curvilinear coordinate flows $\bm{y}(\bm{x}, t)$ with $\bm{y}(\bm{x}, 0) = \bm{x}$
  and smooth inverse flows $\bm{x}(\bm{y}, t)$ (`IsCoordFlow`), together with the transported
  spatial domain $\Omega_y(t) = \{\bm{y}(\bm{x}, t) : \bm{x} \in \Omega\}$ (`flowDomain`).
- Spatial gradients (`spatialGrad`), fixed-coordinate partial time derivatives (`timeDerivScalar`,
  `timeDerivFlow`), and the material / convective derivative (`convectiveDeriv`), proving the
  chain-rule identity `\eqref{total_derivative}` (`hasDerivAt_comp_flow`,
  `convectiveDeriv_eq_deriv`).
- The transformed PDE operator $Q_{\bm{y}}(v, \dot{\bm{y}})$ (`coordFlowOperator`, `\eqref{Qdef}`)
  and the two-way equivalence between the original initial value problem `\eqref{nonlinear_IBVP}`
  and the coordinate-flow evolution equation
  `\eqref{nonlinear_IBVP_y}`--`\eqref{total_derivative_PDE}`
  (`pde_along_coordinateFlow`, `pde_from_coordinateFlow`, `isSolutionIBVP_iff_isSolutionFlowPDE`).
- A concrete non-trivial instantiation on a smooth translation coordinate flow
  $\bm{y}(\bm{z}, t) = \bm{z} + t\bm{a}$ and a nonlinear advection-reaction PDE, jointly verifying
  all hypotheses.

## Main Declarations

- `Papers.arxiv_2308_02659.EuclidSpace`: canonical Euclidean space $\mathbb{R}^d$
  (`EuclideanSpace ℝ (Fin d)`).
- `Papers.arxiv_2308_02659.flowDomain`: transported spatial domain $\Omega_y(t)$.
- `Papers.arxiv_2308_02659.IsCoordFlow`: diffeomorphic coordinate flow predicate on
  $\Omega \times [0, T]$.
- `Papers.arxiv_2308_02659.IsCoordFlow.ofDiffeomorph`: constructor from a smooth family of global
  `Diffeomorph`s.
- `Papers.arxiv_2308_02659.spatialGrad`, `timeDerivScalar`, `timeDerivFlow`, `convectiveDeriv`:
  differential operators along a coordinate flow.
- `Papers.arxiv_2308_02659.hasDerivAt_comp_flow`, `convectiveDeriv_eq_deriv`: material derivative
  identity `\eqref{total_derivative}`.
- `Papers.arxiv_2308_02659.coordFlowOperator`: coordinate-flow PDE right-hand side $Q_{\bm{y}}$
  (`\eqref{Qdef}`).
- `Papers.arxiv_2308_02659.pde_along_coordinateFlow`, `pde_from_coordinateFlow`: equivalence
  between `\eqref{nonlinear_IBVP}` and `\eqref{nonlinear_IBVP_y}`--`\eqref{total_derivative_PDE}`.
- `Papers.arxiv_2308_02659.translationDiffeomorph`, `isCoordFlow_translation`: concrete
  diffeomorphic coordinate flow instantiation.

## Source Correspondence

- `\eqref{nonlinear_IBVP}` (`main.tex` lines 88--95): `IsSolutionIBVP`
- `\eqref{coordinate_flow_function}` (`main.tex` lines 232--247): `IsCoordFlow`,
  `IsCoordFlow.ofDiffeomorph`
- `\eqref{total_derivative}` (`main.tex` lines 276--279): `convectiveDeriv`,
  `hasDerivAt_comp_flow`, `convectiveDeriv_eq_deriv`
- `\eqref{nonlinear_IBVP_y}` (`main.tex` lines 285--292): `pde_along_coordinateFlow`
- `\eqref{total_derivative_PDE}` (`main.tex` lines 304--323): `flowDomain`, `IsSolutionFlowPDE`,
  `pde_along_coordinateFlow`, `pde_from_coordinateFlow`
- `\eqref{Qdef}` (`main.tex` lines 313--318): `coordFlowOperator`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02659

open scoped Manifold InnerProductSpace

/-! ### Canonical Euclidean Space and Transported Domains -/

/-- Canonical $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev EuclidSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The transported spatial domain $\Omega_y(t) = \{\bm{y}(\bm{x}, t) : \bm{x} \in \Omega\}$
from `\eqref{total_derivative_PDE}`. -/
def flowDomain {d : ℕ} (y : EuclidSpace d → ℝ → EuclidSpace d)
    (Ω : Set (EuclidSpace d)) (t : ℝ) : Set (EuclidSpace d) :=
  (fun z ↦ y z t) '' Ω

theorem flowDomain_def {d : ℕ} (y : EuclidSpace d → ℝ → EuclidSpace d)
    (Ω : Set (EuclidSpace d)) (t : ℝ) :
    flowDomain y Ω t = (fun z ↦ y z t) '' Ω :=
  rfl

@[simp]
theorem mem_flowDomain_iff {d : ℕ} {y : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {t : ℝ} {w : EuclidSpace d} :
    w ∈ flowDomain y Ω t ↔ ∃ z ∈ Ω, y z t = w :=
  Iff.rfl

theorem image_mem_flowDomain {d : ℕ} {y : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {z : EuclidSpace d} (hz : z ∈ Ω) (t : ℝ) :
    y z t ∈ flowDomain y Ω t :=
  ⟨z, hz, rfl⟩

theorem flowDomain_zero_on {d : ℕ} {y : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} (hy0 : ∀ z ∈ Ω, y z 0 = z) :
    flowDomain y Ω 0 = Ω := by
  ext w
  simp only [mem_flowDomain_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [hy0 z hz]
  · intro hw
    exact ⟨w, hw, hy0 w hw⟩

theorem flowDomain_zero {d : ℕ} {y : EuclidSpace d → ℝ → EuclidSpace d}
    (Ω : Set (EuclidSpace d)) (hy0 : ∀ z, y z 0 = z) :
    flowDomain y Ω 0 = Ω :=
  flowDomain_zero_on fun z _ ↦ hy0 z

theorem flowDomain_bijOn {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {t : ℝ}
    (hleft : ∀ z ∈ Ω, x (y z t) t = z) :
    Set.BijOn (fun z ↦ y z t) Ω (flowDomain y Ω t) := by
  refine ⟨fun _ hz ↦ image_mem_flowDomain hz t, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ h
    dsimp only at h
    calc z₁ = x (y z₁ t) t := (hleft z₁ hz₁).symm
      _ = x (y z₂ t) t := by rw [h]
      _ = z₂ := hleft z₂ hz₂
  · intro w hw
    rcases mem_flowDomain_iff.mp hw with ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

theorem flowDomain_inv_bijOn {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {t : ℝ}
    (hleft : ∀ z ∈ Ω, x (y z t) t = z)
    (hright : ∀ w ∈ flowDomain y Ω t, y (x w t) t = w) :
    Set.BijOn (fun w ↦ x w t) (flowDomain y Ω t) Ω := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases mem_flowDomain_iff.mp hw with ⟨z, hz, rfl⟩
    dsimp only
    rwa [hleft z hz]
  · intro w₁ hw₁ w₂ hw₂ h
    dsimp only at h
    calc w₁ = y (x w₁ t) t := (hright w₁ hw₁).symm
      _ = y (x w₂ t) t := by rw [h]
      _ = w₂ := hright w₂ hw₂
  · intro z hz
    exact ⟨y z t, image_mem_flowDomain hz t, hleft z hz⟩

theorem flowDomain_isCompact {d : ℕ} {y : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {t : ℝ}
    (hcont : Continuous (fun z ↦ y z t)) (hΩ : IsCompact Ω) :
    IsCompact (flowDomain y Ω t) :=
  hΩ.image hcont

/-! ### Time-Dependent Diffeomorphic Coordinate Flows -/

/-- A time-dependent diffeomorphic coordinate flow $\bm{y}(\bm{x}, t)$ with inverse flow
$\bm{x}(\bm{y}, t)$ on $\Omega \times [0, T]$ (`\eqref{coordinate_flow_function}`). -/
def IsCoordFlow {d : ℕ} (y x : EuclidSpace d → ℝ → EuclidSpace d)
    (Ω : Set (EuclidSpace d)) (T : ℝ) : Prop :=
  (∀ z, y z 0 = z) ∧
  (∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, x (y z t) t = z) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w ∈ flowDomain y Ω t, y (x w t) t = w) ∧
  ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ y p.1 p.2) ∧
  ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ x p.1 p.2)

namespace IsCoordFlow

theorem init {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T) (z : EuclidSpace d) :
    y z 0 = z :=
  h.1 z

theorem left_inv {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T)
    {z : EuclidSpace d} (hz : z ∈ Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    x (y z t) t = z :=
  h.2.1 z hz t ht

theorem right_inv {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {w : EuclidSpace d} (hw : w ∈ flowDomain y Ω t) :
    y (x w t) t = w :=
  h.2.2.1 t ht w hw

theorem contDiff_forward {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T) :
    ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ y p.1 p.2) :=
  h.2.2.2.1

theorem contDiff_inverse {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T) :
    ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ x p.1 p.2) :=
  h.2.2.2.2

theorem differentiableAt_time {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T)
    (z : EuclidSpace d) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ y z s) t :=
  (h.contDiff_forward.differentiable one_ne_zero).differentiableAt.comp t
    ((differentiableAt_const z).prodMk differentiableAt_id)

theorem differentiableAt_space {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T)
    (z : EuclidSpace d) (t : ℝ) :
    DifferentiableAt ℝ (fun w ↦ y w t) z :=
  (h.contDiff_forward.differentiable one_ne_zero).differentiableAt.comp z
    (differentiableAt_id.prodMk (differentiableAt_const t))

theorem bijOn {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Set.BijOn (fun z ↦ y z t) Ω (flowDomain y Ω t) :=
  flowDomain_bijOn (fun _ hz ↦ h.left_inv hz ht)

theorem init_inv {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {Ω : Set (EuclidSpace d)} {T : ℝ} (h : IsCoordFlow y x Ω T)
    (hT : 0 ≤ T) {z : EuclidSpace d} (hz : z ∈ Ω) :
    x z 0 = z := by
  calc x z 0 = x (y z 0) 0 := by rw [h.init z]
    _ = z := h.left_inv hz ⟨le_rfl, hT⟩

/-- Construct an `IsCoordFlow` from a $C^1$-smooth family of global diffeomorphisms
$\varphi_t : \mathbb{R}^d \simeq_m^1 \mathbb{R}^d$ with $\varphi_0 = \mathrm{id}$. -/
theorem ofDiffeomorph {d : ℕ}
    (φ : ℝ → Diffeomorph 𝓘(ℝ, EuclidSpace d) 𝓘(ℝ, EuclidSpace d)
      (EuclidSpace d) (EuclidSpace d) 1)
    (Ω : Set (EuclidSpace d)) (T : ℝ)
    (h0 : ∀ z, φ 0 z = z)
    (hy : ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ φ p.2 p.1))
    (hx : ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ (φ p.2).symm p.1)) :
    IsCoordFlow (fun z t ↦ φ t z) (fun w t ↦ (φ t).symm w) Ω T :=
  ⟨h0, fun _ _ _ _ ↦ (φ _).symm_apply_apply _, fun _ _ _ _ ↦ (φ _).apply_symm_apply _, hy, hx⟩

/-- Extract a global $C^1$ diffeomorphism at time $t \in [0, T]$ from a surjective global
`IsCoordFlow`. -/
def toDiffeomorphAt {d : ℕ} {y x : EuclidSpace d → ℝ → EuclidSpace d} {T : ℝ}
    (h : IsCoordFlow y x Set.univ T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hsurj : flowDomain y Set.univ t = Set.univ) :
    Diffeomorph 𝓘(ℝ, EuclidSpace d) 𝓘(ℝ, EuclidSpace d) (EuclidSpace d) (EuclidSpace d) 1 where
  toEquiv :=
    { toFun := fun z ↦ y z t
      invFun := fun w ↦ x w t
      left_inv := fun z ↦ h.left_inv (Set.mem_univ z) ht
      right_inv := fun w ↦ h.right_inv ht (hsurj.symm ▸ Set.mem_univ w) }
  contMDiff_toFun :=
    (h.contDiff_forward.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  contMDiff_invFun :=
    (h.contDiff_inverse.comp (contDiff_id.prodMk contDiff_const)).contMDiff

end IsCoordFlow

/-! ### Differential Operators and Convective Derivative -/

/-- Spatial gradient $\nabla_{\bm{z}} v(\bm{z}, t)$ with respect to the first argument. -/
noncomputable def spatialGrad {d : ℕ} (v : EuclidSpace d → ℝ → ℝ)
    (z : EuclidSpace d) (t : ℝ) : EuclidSpace d :=
  gradient (fun w ↦ v w t) z

theorem spatialGrad_def {d : ℕ} (v : EuclidSpace d → ℝ → ℝ)
    (z : EuclidSpace d) (t : ℝ) :
    spatialGrad v z t = gradient (fun w ↦ v w t) z :=
  rfl

/-- Partial time derivative $\partial v(\bm{z}, t)/\partial t$ at fixed spatial point $\bm{z}$. -/
noncomputable def timeDerivScalar {d : ℕ} (v : EuclidSpace d → ℝ → ℝ)
    (z : EuclidSpace d) (t : ℝ) : ℝ :=
  deriv (fun s ↦ v z s) t

theorem timeDerivScalar_def {d : ℕ} (v : EuclidSpace d → ℝ → ℝ)
    (z : EuclidSpace d) (t : ℝ) :
    timeDerivScalar v z t = deriv (fun s ↦ v z s) t :=
  rfl

/-- Flow velocity $\dot{\bm{y}}(\bm{z}, t) = \partial \bm{y}(\bm{z}, t)/\partial t$ at fixed
reference coordinate $\bm{z}$. -/
noncomputable def timeDerivFlow {d : ℕ} (y : EuclidSpace d → ℝ → EuclidSpace d)
    (z : EuclidSpace d) (t : ℝ) : EuclidSpace d :=
  deriv (fun s ↦ y z s) t

theorem timeDerivFlow_def {d : ℕ} (y : EuclidSpace d → ℝ → EuclidSpace d)
    (z : EuclidSpace d) (t : ℝ) :
    timeDerivFlow y z t = deriv (fun s ↦ y z s) t :=
  rfl

/-- Material / convective derivative along the coordinate flow $\bm{y}$
(`\eqref{total_derivative}`):
$$\frac{D v(\bm{y}(\bm{z}, t), t)}{D t}
  = \frac{\partial v(\bm{y}(\bm{z}, t), t)}{\partial t}
    + \frac{\partial \bm{y}(\bm{z}, t)}{\partial t}
      \cdot \nabla_{\bm{y}} v(\bm{y}(\bm{z}, t), t).$$ -/
noncomputable def convectiveDeriv {d : ℕ} (v : EuclidSpace d → ℝ → ℝ)
    (y : EuclidSpace d → ℝ → EuclidSpace d) (z : EuclidSpace d) (t : ℝ) : ℝ :=
  timeDerivScalar v (y z t) t + ⟪timeDerivFlow y z t, spatialGrad v (y z t) t⟫_ℝ

theorem convectiveDeriv_def {d : ℕ} (v : EuclidSpace d → ℝ → ℝ)
    (y : EuclidSpace d → ℝ → EuclidSpace d) (z : EuclidSpace d) (t : ℝ) :
    convectiveDeriv v y z t =
      timeDerivScalar v (y z t) t + ⟪timeDerivFlow y z t, spatialGrad v (y z t) t⟫_ℝ :=
  rfl

/-- Chain-rule identity for the material derivative (`\eqref{total_derivative}`): if $v$ is
differentiable at $(\bm{y}(\bm{z}, t), t)$ and $s \mapsto \bm{y}(\bm{z}, s)$ is differentiable at
$t$, then $s \mapsto v(\bm{y}(\bm{z}, s), s)$ has derivative `convectiveDeriv v y z t` at $t$. -/
theorem hasDerivAt_comp_flow {d : ℕ} {v : EuclidSpace d → ℝ → ℝ}
    {y : EuclidSpace d → ℝ → EuclidSpace d} {z : EuclidSpace d} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t, t))
    (hy : DifferentiableAt ℝ (fun s ↦ y z s) t) :
    HasDerivAt (fun s ↦ v (y z s) s) (convectiveDeriv v y z t) t := by
  let g : ℝ → EuclidSpace d × ℝ := fun s ↦ (y z s, s)
  let L : EuclidSpace d × ℝ →L[ℝ] ℝ :=
    fderiv ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t, t)
  have hf : HasFDerivAt (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) L (g t) :=
    hv.hasFDerivAt
  have hg : HasDerivAt g (timeDerivFlow y z t, (1 : ℝ)) t :=
    hy.hasDerivAt.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ v (y z s) s) (L (timeDerivFlow y z t, 1)) t :=
    hf.comp_hasDerivAt t hg
  have hv_space : DifferentiableAt ℝ (fun w ↦ v w t) (y z t) :=
    (hv.comp (y z t) (differentiableAt_id.prodMk (differentiableAt_const t)) :
      DifferentiableAt ℝ ((fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) ∘ fun w ↦ (w, t)) (y z t))
  have hv_time : DifferentiableAt ℝ (fun s ↦ v (y z t) s) t :=
    (hv.comp t ((differentiableAt_const (y z t)).prodMk differentiableAt_id) :
      DifferentiableAt ℝ ((fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) ∘ fun s ↦ (y z t, s)) t)
  have hinl_fderiv : HasFDerivAt (fun w : EuclidSpace d ↦ (w, t))
      (ContinuousLinearMap.inl ℝ (EuclidSpace d) ℝ) (y z t) := by
    have hprod : HasFDerivAt (fun w : EuclidSpace d ↦ (w, t))
        ((ContinuousLinearMap.id ℝ (EuclidSpace d)).prod (0 : EuclidSpace d →L[ℝ] ℝ))
        (y z t) :=
      (hasFDerivAt_id (y z t)).prodMk (hasFDerivAt_const t (y z t))
    have heq : (ContinuousLinearMap.id ℝ (EuclidSpace d)).prod (0 : EuclidSpace d →L[ℝ] ℝ) =
        ContinuousLinearMap.inl ℝ (EuclidSpace d) ℝ := by
      ext <;> rfl
    rwa [heq] at hprod
  have hv' : HasFDerivAt (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) L (y z t, t) :=
    hv.hasFDerivAt
  have hF_space : HasFDerivAt (fun w ↦ v w t)
      (L.comp (ContinuousLinearMap.inl ℝ (EuclidSpace d) ℝ)) (y z t) :=
    hv'.comp (g := fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t) hinl_fderiv
  have h_inl : ∀ h : EuclidSpace d, L (h, 0) = ⟪h, spatialGrad v (y z t) t⟫_ℝ := by
    intro h
    have huniq := hF_space.unique hv_space.hasGradientAt.hasFDerivAt
    have hval := congrArg (fun φ : EuclidSpace d →L[ℝ] ℝ ↦ φ h) huniq
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm] at hval
    exact hval
  have hinr_deriv : HasDerivAt (fun s : ℝ ↦ (y z t, s)) (0, (1 : ℝ)) t :=
    (hasDerivAt_const t (y z t)).prodMk (hasDerivAt_id t)
  have hF_time : HasDerivAt (fun s ↦ v (y z t) s) (L (0, 1)) t :=
    hv.hasFDerivAt.comp_hasDerivAt t hinr_deriv
  have h_inr : L (0, 1) = timeDerivScalar v (y z t) t :=
    hF_time.unique hv_time.hasDerivAt
  have hL_split : L (timeDerivFlow y z t, 1) = convectiveDeriv v y z t := by
    have hpair : (timeDerivFlow y z t, (1 : ℝ)) = (timeDerivFlow y z t, 0) + (0, 1) := by
      ext <;> simp
    rw [hpair, map_add, h_inl, h_inr, convectiveDeriv, add_comm]
  rwa [hL_split] at hcomp

/-- Equation `\eqref{total_derivative}` in `deriv` form. -/
theorem convectiveDeriv_eq_deriv {d : ℕ} {v : EuclidSpace d → ℝ → ℝ}
    {y : EuclidSpace d → ℝ → EuclidSpace d} {z : EuclidSpace d} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t, t))
    (hy : DifferentiableAt ℝ (fun s ↦ y z s) t) :
    convectiveDeriv v y z t = deriv (fun s ↦ v (y z s) s) t :=
  (hasDerivAt_comp_flow hv hy).deriv.symm

/-- When $u(\bm{z}, s) = v(\bm{y}(\bm{z}, s), s)$ (`\eqref{coordinate_flow_function}`), the
fixed-$\bm{z}$ time derivative $\partial u(\bm{z}, t)/\partial t$ equals the convective derivative
$D v(\bm{y}(\bm{z}, t), t)/D t$. -/
theorem timeDerivScalar_eq_convectiveDeriv {d : ℕ}
    {u v : EuclidSpace d → ℝ → ℝ} {y : EuclidSpace d → ℝ → EuclidSpace d}
    {z : EuclidSpace d} {t : ℝ}
    (huv : ∀ s, u z s = v (y z s) s)
    (hv : DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t, t))
    (hy : DifferentiableAt ℝ (fun s ↦ y z s) t) :
    timeDerivScalar u z t = convectiveDeriv v y z t := by
  have heq : (fun s ↦ u z s) = (fun s ↦ v (y z s) s) := funext huv
  rw [timeDerivScalar, heq, ← convectiveDeriv_eq_deriv hv hy]

/-! ### Coordinate-Flow PDE Operator and Equivalence Theorems -/

/-- The coordinate-flow PDE operator $Q_{\bm{y}}$ defined in `\eqref{Qdef}`:
$$Q_{\bm{y}}(v(\bm{y}, t), \dot{\bm{y}})
  = G_{\bm{y}}(v(\bm{y}, t))
    - \dot{\bm{y}}(\bm{x}(\bm{y}, t), t) \cdot \nabla_{\bm{y}} v(\bm{y}, t).$$ -/
noncomputable def coordFlowOperator {d : ℕ}
    (G_y : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ)
    (x : EuclidSpace d → ℝ → EuclidSpace d)
    (ydot : EuclidSpace d → ℝ → EuclidSpace d)
    (v : EuclidSpace d → ℝ → ℝ) (w : EuclidSpace d) (t : ℝ) : ℝ :=
  G_y v w t - ⟪ydot (x w t) t, spatialGrad v w t⟫_ℝ

theorem coordFlowOperator_def {d : ℕ}
    (G_y : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ)
    (x : EuclidSpace d → ℝ → EuclidSpace d)
    (ydot : EuclidSpace d → ℝ → EuclidSpace d)
    (v : EuclidSpace d → ℝ → ℝ) (w : EuclidSpace d) (t : ℝ) :
    coordFlowOperator G_y x ydot v w t =
      G_y v w t - ⟪ydot (x w t) t, spatialGrad v w t⟫_ℝ :=
  rfl

/-- Solution predicate for the original initial value problem `\eqref{nonlinear_IBVP}` on
$\Omega \times [0, T]$. -/
def IsSolutionIBVP {d : ℕ}
    (G_x : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ)
    (u₀ : EuclidSpace d → ℝ) (Ω : Set (EuclidSpace d)) (T : ℝ)
    (u : EuclidSpace d → ℝ → ℝ) : Prop :=
  (∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, timeDerivScalar u z t = G_x u z t) ∧
  (∀ z ∈ Ω, u z 0 = u₀ z)

/-- Solution predicate for the coordinate-flow evolution PDE `\eqref{total_derivative_PDE}` on
$\Omega_y(t)$ for $t \in [0, T]$. -/
def IsSolutionFlowPDE {d : ℕ}
    (G_y : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ)
    (y x : EuclidSpace d → ℝ → EuclidSpace d)
    (u₀ : EuclidSpace d → ℝ) (Ω : Set (EuclidSpace d)) (T : ℝ)
    (v : EuclidSpace d → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w ∈ flowDomain y Ω t,
    timeDerivScalar v w t = coordFlowOperator G_y x (timeDerivFlow y) v w t) ∧
  (∀ w ∈ Ω, v w 0 = u₀ w)

/-- Forward transformation (`\eqref{nonlinear_IBVP}` $\implies$ `\eqref{nonlinear_IBVP_y}` and
`\eqref{total_derivative_PDE}`): if $u(\bm{z}, t) = v(\bm{y}(\bm{z}, t), t)$ solves
`\eqref{nonlinear_IBVP}` on $\Omega \times [0, T]$ and $G_{\bm{y}}$ represents $G_{\bm{x}}$ in
$\bm{y}$-coordinates, then $v$ satisfies both the material-derivative PDE `\eqref{nonlinear_IBVP_y}`
and the Eulerian coordinate-flow PDE `\eqref{total_derivative_PDE}` on $\Omega_y(t)$. -/
theorem pde_along_coordinateFlow {d : ℕ}
    {G_x G_y : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ}
    {u v : EuclidSpace d → ℝ → ℝ}
    {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {u₀ : EuclidSpace d → ℝ} {Ω : Set (EuclidSpace d)} {T : ℝ}
    (huv : ∀ z ∈ Ω, ∀ s, u z s = v (y z s) s)
    (hu_pde : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, timeDerivScalar u z t = G_x u z t)
    (hu_init : ∀ z ∈ Ω, u z 0 = u₀ z)
    (hy_init : ∀ z ∈ Ω, y z 0 = z)
    (hx_left : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, x (y z t) t = z)
    (hG_equiv : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, G_y v (y z t) t = G_x u z t)
    (hv_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t, t))
    (hy_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun s ↦ y z s) t) :
    (∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, convectiveDeriv v y z t = G_y v (y z t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w ∈ flowDomain y Ω t,
      timeDerivScalar v w t = coordFlowOperator G_y x (timeDerivFlow y) v w t) ∧
    (∀ w ∈ Ω, v w 0 = u₀ w) := by
  have hconv : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, convectiveDeriv v y z t = G_y v (y z t) t := by
    intro z hz t ht
    calc convectiveDeriv v y z t
      _ = timeDerivScalar u z t :=
        (timeDerivScalar_eq_convectiveDeriv (huv z hz) (hv_diff z hz t ht) (hy_diff z hz t ht)).symm
      _ = G_x u z t := hu_pde z hz t ht
      _ = G_y v (y z t) t := (hG_equiv z hz t ht).symm
  refine ⟨hconv, ?_, ?_⟩
  · intro t ht w hw
    rcases mem_flowDomain_iff.mp hw with ⟨z, hz, rfl⟩
    have hc := hconv z hz t ht
    rw [convectiveDeriv] at hc
    rw [coordFlowOperator, hx_left z hz t ht]
    linarith
  · intro w hw
    calc v w 0 = v (y w 0) 0 := by rw [hy_init w hw]
      _ = u w 0 := (huv w hw 0).symm
      _ = u₀ w := hu_init w hw

/-- Converse transformation (`\eqref{total_derivative_PDE}` $\implies$ `\eqref{nonlinear_IBVP}`):
if $v$ solves `\eqref{total_derivative_PDE}` on $\Omega_y(t)$ for $t \in [0, T]$ with
$v(\bm{w}, 0) = u_0(\bm{w})$ on $\Omega$, then $u(\bm{z}, t) := v(\bm{y}(\bm{z}, t), t)$ solves
`\eqref{nonlinear_IBVP}` on $\Omega \times [0, T]$. -/
theorem pde_from_coordinateFlow {d : ℕ}
    {G_x G_y : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ}
    {u v : EuclidSpace d → ℝ → ℝ}
    {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {u₀ : EuclidSpace d → ℝ} {Ω : Set (EuclidSpace d)} {T : ℝ}
    (huv : ∀ z ∈ Ω, ∀ s, u z s = v (y z s) s)
    (hv_pde : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w ∈ flowDomain y Ω t,
      timeDerivScalar v w t = coordFlowOperator G_y x (timeDerivFlow y) v w t)
    (hv_init : ∀ w ∈ Ω, v w 0 = u₀ w)
    (hy_init : ∀ z ∈ Ω, y z 0 = z)
    (hx_left : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, x (y z t) t = z)
    (hG_equiv : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, G_y v (y z t) t = G_x u z t)
    (hv_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t, t))
    (hy_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun s ↦ y z s) t) :
    (∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, timeDerivScalar u z t = G_x u z t) ∧
    (∀ z ∈ Ω, u z 0 = u₀ z) := by
  refine ⟨?_, ?_⟩
  · intro z hz t ht
    have hp := hv_pde t ht (y z t) (image_mem_flowDomain hz t)
    rw [coordFlowOperator, hx_left z hz t ht] at hp
    calc timeDerivScalar u z t
      _ = convectiveDeriv v y z t :=
        timeDerivScalar_eq_convectiveDeriv (huv z hz) (hv_diff z hz t ht) (hy_diff z hz t ht)
      _ = G_y v (y z t) t := by
        rw [convectiveDeriv]
        linarith
      _ = G_x u z t := hG_equiv z hz t ht
  · intro z hz
    calc u z 0 = v (y z 0) 0 := huv z hz 0
      _ = v z 0 := by rw [hy_init z hz]
      _ = u₀ z := hv_init z hz

/-- Combined equivalence between `IsSolutionIBVP` and `IsSolutionFlowPDE` along an `IsCoordFlow`. -/
theorem isSolutionIBVP_iff_isSolutionFlowPDE {d : ℕ}
    {G_x G_y : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ}
    {u v : EuclidSpace d → ℝ → ℝ}
    {y x : EuclidSpace d → ℝ → EuclidSpace d}
    {u₀ : EuclidSpace d → ℝ} {Ω : Set (EuclidSpace d)} {T : ℝ}
    (hflow : IsCoordFlow y x Ω T)
    (huv : ∀ z ∈ Ω, ∀ s, u z s = v (y z s) s)
    (hG_equiv : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, G_y v (y z t) t = G_x u z t)
    (hv_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (y z t, t)) :
    IsSolutionIBVP G_x u₀ Ω T u ↔ IsSolutionFlowPDE G_y y x u₀ Ω T v := by
  have hy_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun s ↦ y z s) t :=
    fun z _ t _ ↦ hflow.differentiableAt_time z t
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · rcases pde_along_coordinateFlow huv hu.1 hu.2 (fun z _ ↦ hflow.init z)
      (fun z hz t ht ↦ hflow.left_inv hz ht) hG_equiv hv_diff hy_diff with ⟨_, hpde, hinit⟩
    exact ⟨hpde, hinit⟩
  · exact pde_from_coordinateFlow huv hv.1 hv.2 (fun z _ ↦ hflow.init z)
      (fun z hz t ht ↦ hflow.left_inv hz ht) hG_equiv hv_diff hy_diff

/-! ### Concrete Instantiation: Nonlinear Advection-Reaction Along a Translation Flow -/

/-- Translation coordinate flow $\bm{y}(\bm{z}, t) = \bm{z} + t\bm{a}$ with constant velocity
$\bm{a} \in \mathbb{R}^d$. -/
def translationFlow {d : ℕ} (a : EuclidSpace d) (z : EuclidSpace d) (t : ℝ) : EuclidSpace d :=
  z + t • a

/-- Inverse translation flow $\bm{x}(\bm{w}, t) = \bm{w} - t\bm{a}$. -/
def translationFlowInv {d : ℕ} (a : EuclidSpace d) (w : EuclidSpace d) (t : ℝ) : EuclidSpace d :=
  w - t • a

/-- At each time $t \in \mathbb{R}$, translation $\bm{z} \mapsto \bm{z} + t\bm{a}$ is a global
$C^1$ diffeomorphism of $\mathbb{R}^d$. -/
def translationDiffeomorph {d : ℕ} (a : EuclidSpace d) (t : ℝ) :
    Diffeomorph 𝓘(ℝ, EuclidSpace d) 𝓘(ℝ, EuclidSpace d) (EuclidSpace d) (EuclidSpace d) 1 where
  toEquiv :=
    { toFun := fun z ↦ translationFlow a z t
      invFun := fun w ↦ translationFlowInv a w t
      left_inv := fun z ↦ add_sub_cancel_right z (t • a)
      right_inv := fun w ↦ sub_add_cancel w (t • a) }
  contMDiff_toFun :=
    ((contDiff_id.add contDiff_const).of_le le_top).contMDiff
  contMDiff_invFun :=
    ((contDiff_id.sub contDiff_const).of_le le_top).contMDiff

/-- The translation family $\bm{y}(\bm{z}, t) = \bm{z} + t\bm{a}$ satisfies `IsCoordFlow` on any
spatial domain $\Omega \subseteq \mathbb{R}^d$ and time horizon $T$. -/
theorem isCoordFlow_translation {d : ℕ} (a : EuclidSpace d)
    (Ω : Set (EuclidSpace d)) (T : ℝ) :
    IsCoordFlow (translationFlow a) (translationFlowInv a) Ω T := by
  refine IsCoordFlow.ofDiffeomorph (translationDiffeomorph a) Ω T ?_ ?_ ?_
  · intro z
    change translationFlow a z 0 = z
    simp [translationFlow]
  · have h : (fun p : EuclidSpace d × ℝ ↦ translationDiffeomorph a p.2 p.1) =
        fun p ↦ p.1 + p.2 • a := rfl
    rw [h]
    exact (contDiff_fst.add (contDiff_snd.smul contDiff_const)).of_le le_top
  · have h : (fun p : EuclidSpace d × ℝ ↦ (translationDiffeomorph a p.2).symm p.1) =
        fun p ↦ p.1 - p.2 • a := rfl
    rw [h]
    exact (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).of_le le_top

/-- The time derivative of $\bm{y}(\bm{z}, t) = \bm{z} + t\bm{a}$ is identically $\bm{a}$. -/
theorem timeDerivFlow_translation {d : ℕ} (a z : EuclidSpace d) (t : ℝ) :
    timeDerivFlow (translationFlow a) z t = a := by
  have hd : HasDerivAt (fun s : ℝ ↦ z + s • a) a t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s • a) (t • (0 : EuclidSpace d) + (1 : ℝ) • a) t :=
      h1.smul (hasDerivAt_const t a)
    simp only [one_smul, smul_zero, zero_add] at h2
    exact h2.const_add z
  exact hd.deriv

/-- Spatial gradient invariance under translation: if $u(\bm{z}, t) = v(\bm{z} + t\bm{a}, t)$, then
$\nabla_{\bm{z}} u(\bm{z}, t) = \nabla_{\bm{w}} v(\bm{z} + t\bm{a}, t)$. -/
theorem spatialGrad_translation_comp {d : ℕ} (a : EuclidSpace d)
    (v : EuclidSpace d → ℝ → ℝ) (z : EuclidSpace d) (t : ℝ) :
    spatialGrad (fun z' s ↦ v (translationFlow a z' s) s) z t =
      spatialGrad v (translationFlow a z t) t := by
  have hcomp : (fun w ↦ v (translationFlow a w t) t) =
      (fun w ↦ v w t) ∘ (fun w ↦ w + t • a) := rfl
  rw [spatialGrad, hcomp, spatialGrad, translationFlow]
  by_cases hv : DifferentiableAt ℝ (fun w ↦ v w t) (z + t • a)
  · have htr : HasFDerivAt (fun w ↦ w + t • a) (ContinuousLinearMap.id ℝ (EuclidSpace d)) z :=
      (hasFDerivAt_id z).add_const (t • a)
    have hgrad : HasGradientAt ((fun w ↦ v w t) ∘ (fun w ↦ w + t • a))
        (gradient (fun w ↦ v w t) (z + t • a)) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using hv.hasGradientAt.hasFDerivAt.comp z htr
    exact hgrad.gradient
  · have hnot : ¬DifferentiableAt ℝ ((fun w ↦ v w t) ∘ (fun w ↦ w + t • a)) z := by
      intro hdiff
      have hsub : HasFDerivAt (fun w ↦ w - t • a)
          (ContinuousLinearMap.id ℝ (EuclidSpace d)) (z + t • a) :=
        (hasFDerivAt_id (z + t • a)).sub_const (t • a)
      have hdiff' : DifferentiableAt ℝ ((fun w ↦ v w t) ∘ (fun w ↦ w + t • a))
          (z + t • a - t • a) := by
        simpa [add_sub_cancel_right] using hdiff
      have hcomp_diff := hdiff'.comp (z + t • a) hsub.differentiableAt
      have hv' : DifferentiableAt ℝ (fun w ↦ v w t) (z + t • a) := by
        convert hcomp_diff using 1
        ext w
        simp [sub_add_cancel]
      exact hv hv'
    rw [gradient_eq_zero_of_not_differentiableAt hnot, gradient_eq_zero_of_not_differentiableAt hv]

/-- Nonlinear advection-reaction operator
$G_{\bm{x}}(u)(\bm{z}, t) = \langle \bm{a}, \nabla_{\bm{z}} u(\bm{z}, t) \rangle + u(\bm{z}, t)^2$
(`\eqref{nonlinear_IBVP}`). -/
noncomputable def nonlinearAdvectionReactionOp {d : ℕ} (a : EuclidSpace d)
    (u : EuclidSpace d → ℝ → ℝ) (z : EuclidSpace d) (t : ℝ) : ℝ :=
  ⟪a, spatialGrad u z t⟫_ℝ + (u z t) ^ 2

/-- Explicit separable profile in moving coordinates $v(\bm{w}, t) = (1 + \|\bm{w}\|^2 - t)^{-1}$,
which solves $\partial_t v = v^2$ on $\mathbb{R}^d \times [0, 1/2]$. -/
noncomputable def travelingProfileFlow {d : ℕ} (w : EuclidSpace d) (t : ℝ) : ℝ :=
  (1 + ⟪w, w⟫_ℝ - t)⁻¹

/-- Exact traveling nonlinear wave $u(\bm{z}, t) = v(\bm{z} + t\bm{a}, t) =
(1 + \|\bm{z} + t\bm{a}\|^2 - t)^{-1}$, solving the nonlinear advection-reaction PDE
$\partial_t u = \langle \bm{a}, \nabla u \rangle + u^2$ on $\Omega \times [0, 1/2]$. -/
noncomputable def travelingWaveSol {d : ℕ} (a : EuclidSpace d)
    (z : EuclidSpace d) (t : ℝ) : ℝ :=
  travelingProfileFlow (translationFlow a z t) t

theorem travelingProfileFlow_denom_pos {d : ℕ} (w : EuclidSpace d) {t : ℝ} (ht : t ≤ 1 / 2) :
    0 < 1 + ⟪w, w⟫_ℝ - t := by
  have hinner : 0 ≤ ⟪w, w⟫_ℝ := real_inner_self_nonneg
  linarith

theorem travelingProfileFlow_differentiableAt {d : ℕ} (w : EuclidSpace d)
    {t : ℝ} (ht : t ≤ 1 / 2) :
    DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ travelingProfileFlow p.1 p.2) (w, t) := by
  have hinner : ContDiff ℝ ⊤ (fun p : EuclidSpace d × ℝ ↦ ⟪p.1, p.1⟫_ℝ) :=
    contDiff_fst.inner (𝕜 := ℝ) contDiff_fst
  have hdenom : DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ 1 + ⟪p.1, p.1⟫_ℝ - p.2) (w, t) :=
    ((differentiableAt_const (1 : ℝ)).add
      (hinner.differentiable (by simp)).differentiableAt).sub differentiableAt_snd
  exact hdenom.inv (travelingProfileFlow_denom_pos w ht).ne'

theorem travelingProfileFlow_timeDeriv {d : ℕ} (w : EuclidSpace d) {t : ℝ} (ht : t ≤ 1 / 2) :
    timeDerivScalar travelingProfileFlow w t = (travelingProfileFlow w t) ^ 2 := by
  have hne : 1 + ⟪w, w⟫_ℝ - t ≠ 0 := (travelingProfileFlow_denom_pos w ht).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + ⟪w, w⟫_ℝ - s) (-1) t := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ 1 + ⟪w, w⟫_ℝ) 0 t := hasDerivAt_const t _
    have h2 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    convert h1.sub h2 using 1
    norm_num
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + ⟪w, w⟫_ℝ - s)⁻¹)
      (-(-1) / (1 + ⟪w, w⟫_ℝ - t) ^ 2) t :=
    HasDerivAt.inv hlin hne
  have heq : -(-1 : ℝ) / (1 + ⟪w, w⟫_ℝ - t) ^ 2 = (travelingProfileFlow w t) ^ 2 := by
    rw [travelingProfileFlow]
    field_simp [hne]
  rw [heq] at hinv
  exact hinv.deriv

/-- Joint verification of `IsCoordFlow`, `IsSolutionFlowPDE`, and `IsSolutionIBVP` on the
nonlinear advection-reaction PDE $\partial_t u = \langle \bm{a}, \nabla u \rangle + u^2$ along
the diffeomorphic translation flow $\bm{y}(\bm{z}, t) = \bm{z} + t\bm{a}$ over
$\Omega \times [0, 1/2]$. -/
theorem travelingWave_joint_verification {d : ℕ} (a : EuclidSpace d) (Ω : Set (EuclidSpace d)) :
    IsCoordFlow (translationFlow a) (translationFlowInv a) Ω (1 / 2) ∧
    IsSolutionFlowPDE (nonlinearAdvectionReactionOp a) (translationFlow a) (translationFlowInv a)
      (fun w ↦ travelingProfileFlow w 0) Ω (1 / 2) travelingProfileFlow ∧
    IsSolutionIBVP (nonlinearAdvectionReactionOp a)
      (fun w ↦ travelingProfileFlow w 0) Ω (1 / 2) (travelingWaveSol a) := by
  have hflow := isCoordFlow_translation a Ω (1 / 2)
  have hflow_sol : IsSolutionFlowPDE (nonlinearAdvectionReactionOp a)
      (translationFlow a) (translationFlowInv a)
      (fun w ↦ travelingProfileFlow w 0) Ω (1 / 2) travelingProfileFlow := by
    refine ⟨?_, fun _ _ ↦ rfl⟩
    intro t ht w _
    rw [coordFlowOperator, nonlinearAdvectionReactionOp, timeDerivFlow_translation,
      travelingProfileFlow_timeDeriv w ht.2]
    ring
  have hG_equiv : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      nonlinearAdvectionReactionOp a travelingProfileFlow (translationFlow a z t) t =
        nonlinearAdvectionReactionOp a (travelingWaveSol a) z t := by
    intro z _ t _
    rw [nonlinearAdvectionReactionOp, nonlinearAdvectionReactionOp, travelingWaveSol]
    exact congrArg (fun g ↦ ⟪a, g⟫_ℝ + travelingProfileFlow (translationFlow a z t) t ^ 2)
      (spatialGrad_translation_comp a travelingProfileFlow z t).symm
  have hv_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ travelingProfileFlow p.1 p.2)
        (translationFlow a z t, t) :=
    fun z _ t ht ↦ travelingProfileFlow_differentiableAt (translationFlow a z t) ht.2
  have hibvp : IsSolutionIBVP (nonlinearAdvectionReactionOp a)
      (fun w ↦ travelingProfileFlow w 0) Ω (1 / 2) (travelingWaveSol a) :=
    (isSolutionIBVP_iff_isSolutionFlowPDE hflow (fun _ _ _ ↦ rfl) hG_equiv hv_diff).mpr hflow_sol
  exact ⟨hflow, hflow_sol, hibvp⟩

end Papers.arxiv_2308_02659
