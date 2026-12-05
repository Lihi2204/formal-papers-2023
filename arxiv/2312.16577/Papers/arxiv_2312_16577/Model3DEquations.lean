module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 3D Self-Gravitating Euler–Poisson Model, Rescaling, Linearization, and Radial Operators

Formalization of the 3D fluid model, dimensionless rescaling, uniform equilibrium, $O(\epsilon)$
linearization ansatz, and spherical radial operators from Sections 2 and 3 of G. N. Koutsokostas,
S. Sypsas, O. Evnin, T. P. Horikis, and D. J. Frantzeskakis, *Nonlinear instability and solitons
in a self-gravitating fluid*, `arXiv:2312.16577v1` (compiled source `fluid14.tex`, lines
333–490 and 560–575), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.Vec3`, `Papers.arxiv_2312_16577.partialT3D`,
  `Papers.arxiv_2312_16577.grad3D`, `Papers.arxiv_2312_16577.div3D`,
  `Papers.arxiv_2312_16577.convective3D`, `Papers.arxiv_2312_16577.laplacian3D`: 3D vector
  calculus operators on `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2312_16577.EulerPoisson3DDim`, `Papers.arxiv_2312_16577.EulerPoisson3D`,
  `Papers.arxiv_2312_16577.eulerPoisson3DDim_iff_dimensionless`: dimensional (`1o`–`4o`) and
  dimensionless (`1`–`4`) 3D isothermal self-gravitating Euler–Poisson models and rescaling
  equivalence.
- `Papers.arxiv_2312_16577.uniformEquilibrium_solves_eulerPoisson3D`,
  `Papers.arxiv_2312_16577.LinearizedEulerPoisson3D`,
  `Papers.arxiv_2312_16577.perturbationAnsatz3D_linearizes`: stationary background (line 460),
  $O(\epsilon)$ perturbation ansatz (`3aa`), and linearized 3D system (`4a`–`4c`).
- `Papers.arxiv_2312_16577.radialDiv3D_apply`,
  `Papers.arxiv_2312_16577.radialLaplacian3D_apply`: radial divergence and spherical radial
  Laplacian identity (`P-r`).

## Source correspondence

Formalizes `fluid14.tex` (lines 333–490 and 560–575):
equations `\label{1o}`–`\label{4o}`, dimensionless units (lines 406–426), `\label{1}`–`\label{4}`,
uniform background (line 460), `\label{4a}`–`\label{4c}`, and `\label{P-r}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16577

open InnerProductSpace
open scoped Gradient Laplacian

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Temporal partial derivative $\partial_t f(\mathbf{r}, t)$ of a 3D field. -/
@[expose]
noncomputable def partialT3D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) (r : Vec3) (t : ℝ) : F :=
  deriv (f r) t

@[simp]
theorem partialT3D_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) (r : Vec3) (t : ℝ) :
    partialT3D f r t = deriv (f r) t := rfl

/-- Spatial gradient $\nabla \psi(\mathbf{r})$ of a scalar field
$\psi : \mathbb{R}^3 \to \mathbb{R}$. -/
@[expose]
noncomputable def grad3D (ψ : Vec3 → ℝ) (r : Vec3) : Vec3 :=
  gradient ψ r

@[simp]
theorem grad3D_apply (ψ : Vec3 → ℝ) (r : Vec3) :
    grad3D ψ r = gradient ψ r := rfl

/-- Spatial divergence $\nabla \cdot \mathbf{F}(\mathbf{r})$ of a 3D vector field
$\mathbf{F} : \mathbb{R}^3 \to \mathbb{R}^3$. -/
@[expose]
noncomputable def div3D (F : Vec3 → Vec3) (r : Vec3) : ℝ :=
  ∑ i : Fin 3,
    inner ℝ (fderiv ℝ F r (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (EuclideanSpace.basisFun (Fin 3) ℝ i)

@[simp]
theorem div3D_apply (F : Vec3 → Vec3) (r : Vec3) :
    div3D F r =
      ∑ i : Fin 3,
        inner ℝ (fderiv ℝ F r (EuclideanSpace.basisFun (Fin 3) ℝ i))
          (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
  rfl

/-- Convective acceleration $(\mathbf{u} \cdot \nabla)\mathbf{u}(\mathbf{r}, t)$ of a 3D
velocity field. -/
@[expose]
noncomputable def convective3D (u : Vec3 → ℝ → Vec3) (r : Vec3) (t : ℝ) : Vec3 :=
  fderiv ℝ (fun r' ↦ u r' t) r (u r t)

@[simp]
theorem convective3D_apply (u : Vec3 → ℝ → Vec3) (r : Vec3) (t : ℝ) :
    convective3D u r t = fderiv ℝ (fun r' ↦ u r' t) r (u r t) := rfl

/-- Spatial Laplacian $\Delta \Phi(\mathbf{r}, t)$ of a 3D scalar field. -/
@[expose]
noncomputable def laplacian3D (Φ : Vec3 → ℝ → ℝ) (r : Vec3) (t : ℝ) : ℝ :=
  (Δ (fun r' ↦ Φ r' t)) r

@[simp]
theorem laplacian3D_apply (Φ : Vec3 → ℝ → ℝ) (r : Vec3) (t : ℝ) :
    laplacian3D Φ r t = (Δ (fun r' ↦ Φ r' t)) r := rfl

/-- The dimensional 3D isothermal self-gravitating Euler–Poisson system (`1o`–`4o`). -/
@[expose]
def EulerPoisson3DDim (G ρ₀ cs : ℝ)
    (ρ p : Vec3 → ℝ → ℝ) (u : Vec3 → ℝ → Vec3) (Φ : Vec3 → ℝ → ℝ) : Prop :=
  (∀ r t, partialT3D ρ r t + div3D (fun r' ↦ ρ r' t • u r' t) r = 0) ∧
    (∀ r t,
      partialT3D u r t + convective3D u r t =
        -(1 / ρ r t) • grad3D (fun r' ↦ p r' t) r - grad3D (fun r' ↦ Φ r' t) r) ∧
    (∀ r t, laplacian3D Φ r t = 4 * Real.pi * G * (ρ r t - ρ₀)) ∧
    (∀ r t, p r t = cs ^ 2 * ρ r t)

/-- The dimensionless 3D isothermal self-gravitating Euler–Poisson system (`1`–`4`). -/
@[expose]
def EulerPoisson3D (ρ p : Vec3 → ℝ → ℝ) (u : Vec3 → ℝ → Vec3) (Φ : Vec3 → ℝ → ℝ) : Prop :=
  (∀ r t, partialT3D ρ r t + div3D (fun r' ↦ ρ r' t • u r' t) r = 0) ∧
    (∀ r t,
      partialT3D u r t + convective3D u r t =
        -(1 / ρ r t) • grad3D (fun r' ↦ p r' t) r - grad3D (fun r' ↦ Φ r' t) r) ∧
    (∀ r t, laplacian3D Φ r t = ρ r t - 1) ∧
    (∀ r t, p r t = ρ r t)

private lemma partialT3D_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) (a : ℝ) (r : Vec3) (t : ℝ) :
    partialT3D (fun r' t' ↦ f r' (a * t')) r t = a • partialT3D f r (a * t) := by
  simp only [partialT3D_apply]
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hf : DifferentiableAt ℝ (f r) (a * t)
    · have h1 : HasDerivAt (fun t' : ℝ ↦ a * t') a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hcomp := hf.hasDerivAt.hasFDerivAt.comp_hasDerivAt t h1
      simpa [Function.comp_def] using hcomp.deriv
    · have hnot : ¬ DifferentiableAt ℝ (fun t' ↦ f r (a * t')) t := by
        intro hcomp
        have hpt : a⁻¹ * (a * t) = t := inv_mul_cancel_left₀ ha t
        have hcomp' : DifferentiableAt ℝ (fun t' ↦ f r (a * t')) (a⁻¹ * (a * t)) := by rwa [hpt]
        have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ a⁻¹ * s) (a * t) :=
          differentiableAt_id.const_mul a⁻¹
        have hcomp2 :
            DifferentiableAt ℝ ((fun t' ↦ f r (a * t')) ∘ fun s : ℝ ↦ a⁻¹ * s) (a * t) :=
          hcomp'.comp (a * t) hinv
        have hfun : ((fun t' ↦ f r (a * t')) ∘ fun s : ℝ ↦ a⁻¹ * s) = f r := by
          ext s; simp [mul_inv_cancel_left₀ ha]
        rw [hfun] at hcomp2
        exact hf hcomp2
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, smul_zero]

private lemma fderiv_comp_smul_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Vec3 → F) (b : ℝ) (r v : Vec3) :
    fderiv ℝ (fun r' ↦ g (b • r')) r v = b • fderiv ℝ g (b • r) v := by
  by_cases hb : b = 0
  · subst hb
    have hfun : (fun r' : Vec3 ↦ g ((0 : ℝ) • r')) = fun _ ↦ g 0 := by
      ext r'; simp
    rw [hfun, fderiv_const_apply]
    simp
  · by_cases hg : DifferentiableAt ℝ g (b • r)
    · have h1 : HasFDerivAt (fun r' : Vec3 ↦ b • r') (b • ContinuousLinearMap.id ℝ Vec3) r :=
        (hasFDerivAt_id r).const_smul b
      have hcomp := hg.hasFDerivAt.comp r h1
      change (fderiv ℝ (g ∘ fun r' : Vec3 ↦ b • r') r) v = b • (fderiv ℝ g (b • r)) v
      rw [hcomp.fderiv]; simp
    · have hnot : ¬ DifferentiableAt ℝ (fun r' ↦ g (b • r')) r := by
        intro hcomp
        have hpt : b⁻¹ • (b • r) = r := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        have hcomp' : DifferentiableAt ℝ (fun r' ↦ g (b • r')) (b⁻¹ • (b • r)) := by rwa [hpt]
        have hinv : DifferentiableAt ℝ (fun y : Vec3 ↦ b⁻¹ • y) (b • r) :=
          differentiableAt_id.const_smul b⁻¹
        have hcomp2 :
            DifferentiableAt ℝ ((fun r' ↦ g (b • r')) ∘ fun y : Vec3 ↦ b⁻¹ • y) (b • r) :=
          hcomp'.comp (b • r) hinv
        have hfun : ((fun r' ↦ g (b • r')) ∘ fun y : Vec3 ↦ b⁻¹ • y) = g := by
          ext y; simp [smul_smul, mul_inv_cancel₀ hb]
        rw [hfun] at hcomp2
        exact hg hcomp2
      rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hnot]
      simp

private lemma grad3D_comp_smul (ψ : Vec3 → ℝ) (b : ℝ) (r : Vec3) :
    grad3D (fun r' ↦ ψ (b • r')) r = b • grad3D ψ (b • r) := by
  apply ext_inner_right ℝ
  intro v
  simp only [grad3D_apply, inner_smul_left, RCLike.conj_to_real]
  rw [inner_gradient_left, inner_gradient_left, fderiv_comp_smul_left, smul_eq_mul]

private lemma div3D_comp_smul (F : Vec3 → Vec3) (b : ℝ) (r : Vec3) :
    div3D (fun r' ↦ F (b • r')) r = b * div3D F (b • r) := by
  simp only [div3D_apply, fderiv_comp_smul_left, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum]

private lemma grad3D_const_smul_fun (c : ℝ) (ψ : Vec3 → ℝ) (r : Vec3) :
    grad3D (fun x ↦ c • ψ x) r = c • grad3D ψ r := by
  have h : (fun x ↦ c • ψ x) = c • ψ := rfl
  simp only [grad3D_apply, gradient, h, fderiv_const_smul_field, Pi.smul_apply, map_smul]

private lemma div3D_const_smul_fun (c : ℝ) (F : Vec3 → Vec3) (r : Vec3) :
    div3D (fun x ↦ c • F x) r = c * div3D F r := by
  have h : (fun x ↦ c • F x) = c • F := rfl
  simp only [div3D_apply, h, fderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply,
    inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]

private lemma laplacian_const_smul_fun (c : ℝ) (ψ : Vec3 → ℝ) (r : Vec3) :
    (Δ (fun x ↦ c • ψ x)) r = c * (Δ ψ) r := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (v := EuclideanSpace.basisFun (Fin 3) ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set ei := EuclideanSpace.basisFun (Fin 3) ℝ i
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hf1 : fderiv ℝ (fun x ↦ c • ψ x) = fun x ↦ c • fderiv ℝ ψ x := by
    ext x v
    have h : (fun x ↦ c • ψ x) = c • ψ := rfl
    rw [h, fderiv_const_smul_field]; rfl
  have hf2 : fderiv ℝ (fun x ↦ c • fderiv ℝ ψ x) r = c • fderiv ℝ (fderiv ℝ ψ) r := by
    have h : (fun x ↦ c • fderiv ℝ ψ x) = c • fderiv ℝ ψ := rfl
    rw [h, fderiv_const_smul_field]; rfl
  rw [hf1, hf2]
  simp [smul_eq_mul]

private lemma rescaled_3d_operators {G ρ₀ cs : ℝ} (hρ₀ : 0 < ρ₀) (hcs : 0 < cs)
    (ρ₁ p₁ : Vec3 → ℝ → ℝ) (u₁ : Vec3 → ℝ → Vec3) (Φ₁ : Vec3 → ℝ → ℝ) (r : Vec3) (t : ℝ) :
    let ωJ := Real.sqrt (4 * Real.pi * G * ρ₀)
    let invL := ωJ / cs
    let invT := ωJ
    let ρ := fun x s ↦ ρ₀ * ρ₁ (invL • x) (invT * s)
    let p := fun x s ↦ (cs ^ 2 * ρ₀) * p₁ (invL • x) (invT * s)
    let u := fun x s ↦ cs • u₁ (invL • x) (invT * s)
    let Φ := fun x s ↦ cs ^ 2 * Φ₁ (invL • x) (invT * s)
    (partialT3D ρ r t + div3D (fun x ↦ ρ x t • u x t) r =
      (ρ₀ * invT) * (partialT3D ρ₁ (invL • r) (invT * t) +
        div3D (fun y ↦ ρ₁ y (invT * t) • u₁ y (invT * t)) (invL • r))) ∧
    ((partialT3D u r t + convective3D u r t) -
        (-(1 / ρ r t) • grad3D (fun x ↦ p x t) r - grad3D (fun x ↦ Φ x t) r) =
      (cs * invT) • ((partialT3D u₁ (invL • r) (invT * t) +
          convective3D u₁ (invL • r) (invT * t)) -
        (-(1 / ρ₁ (invL • r) (invT * t)) • grad3D (fun y ↦ p₁ y (invT * t)) (invL • r) -
          grad3D (fun y ↦ Φ₁ y (invT * t)) (invL • r)))) ∧
    (laplacian3D Φ r t = (cs ^ 2 * invL ^ 2) * laplacian3D Φ₁ (invL • r) (invT * t)) := by
  intro ωJ invL invT ρ p u Φ
  have hfac1 : ρ₀ * invT = ρ₀ * cs * invL := by
    dsimp [invL, invT]; field_simp [hcs.ne']
  have hfac2 : cs * invT = cs ^ 2 * invL := by
    dsimp [invL, invT]; field_simp [hcs.ne']
  refine ⟨?_, ?_, ?_⟩
  · have hflux :
        (fun x ↦ ρ x t • u x t) =
          fun x ↦ (ρ₀ * cs) • (fun y ↦ ρ₁ y (invT * t) • u₁ y (invT * t)) (invL • x) := by
      ext x i; simp [ρ, u, mul_assoc, mul_left_comm]
    have hdt : partialT3D ρ r t = (ρ₀ * invT) * partialT3D ρ₁ (invL • r) (invT * t) := by
      change partialT3D (fun r' t' ↦ ρ₀ * ρ₁ (invL • r') (invT * t')) r t = _
      rw [partialT3D_comp_smul (fun x s ↦ ρ₀ * ρ₁ (invL • x) s) invT r t]
      simp only [partialT3D_apply, deriv_const_mul_field, smul_eq_mul]; ring
    have hdiv :
        div3D (fun x ↦ ρ x t • u x t) r =
          (ρ₀ * cs * invL) * div3D (fun y ↦ ρ₁ y (invT * t) • u₁ y (invT * t)) (invL • r) := by
      rw [hflux, div3D_const_smul_fun]
      dsimp only
      rw [div3D_comp_smul (fun y ↦ ρ₁ y (invT * t) • u₁ y (invT * t)) invL r]; ring
    rw [hdt, hdiv, ← hfac1, mul_add]
  · have hdt : partialT3D u r t = (cs * invT) • partialT3D u₁ (invL • r) (invT * t) := by
      change partialT3D (fun r' t' ↦ cs • u₁ (invL • r') (invT * t')) r t = _
      rw [partialT3D_comp_smul (fun x s ↦ cs • u₁ (invL • x) s) invT r t]
      have h1' : (fun s ↦ cs • u₁ (invL • r) s) = cs • u₁ (invL • r) := rfl
      simp only [partialT3D_apply, h1', deriv_const_smul_field, smul_smul, mul_comm invT cs]
    have hconv : convective3D u r t = (cs ^ 2 * invL) • convective3D u₁ (invL • r) (invT * t) := by
      have hfu : (fun r' ↦ u r' t) = cs • (fun r' ↦ u₁ (invL • r') (invT * t)) := rfl
      simp only [convective3D_apply, hfu, fderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply]
      dsimp [u]
      rw [map_smul,
        fderiv_comp_smul_left (fun r' ↦ u₁ r' (invT * t)) invL r (u₁ (invL • r) (invT * t)),
        smul_smul, smul_smul]
      congr 1; ring
    have hgp :
        grad3D (fun x ↦ p x t) r =
          (cs ^ 2 * ρ₀ * invL) • grad3D (fun y ↦ p₁ y (invT * t)) (invL • r) := by
      have h1' :
          (fun x ↦ p x t) = fun x ↦ (cs ^ 2 * ρ₀) • (fun y ↦ p₁ y (invT * t)) (invL • x) := rfl
      rw [h1', grad3D_const_smul_fun]
      dsimp only
      rw [grad3D_comp_smul (fun y ↦ p₁ y (invT * t)) invL r, smul_smul]
    have hgΦ :
        grad3D (fun x ↦ Φ x t) r =
          (cs ^ 2 * invL) • grad3D (fun y ↦ Φ₁ y (invT * t)) (invL • r) := by
      have h1' : (fun x ↦ Φ x t) = fun x ↦ cs ^ 2 • (fun y ↦ Φ₁ y (invT * t)) (invL • x) := rfl
      rw [h1', grad3D_const_smul_fun]
      dsimp only
      rw [grad3D_comp_smul (fun y ↦ Φ₁ y (invT * t)) invL r, smul_smul]
    have hfac3 :
        -(1 / ρ r t) * (cs ^ 2 * ρ₀ * invL) =
          (cs * invT) * -(1 / ρ₁ (invL • r) (invT * t)) := by
      dsimp [ρ]; rw [hfac2]; field_simp [hρ₀.ne']
    rw [hdt, hconv, hgp, hgΦ, ← hfac2, smul_smul, hfac3]
    module
  · dsimp [Φ, laplacian3D]
    have h1' : (fun x ↦ cs ^ 2 * Φ₁ (invL • x) (invT * t)) =
        fun x ↦ cs ^ 2 • Φ₁ (invL • x) (invT * t) := rfl
    rw [h1', laplacian_const_smul_fun]
    rw [TauCeti.laplacian_comp_smul_right invL (fun y ↦ Φ₁ y (invT * t))]
    simp [smul_eq_mul, mul_assoc]

/-- Dimensionless rescaling equivalence between the dimensional system (`1o`–`4o`) with units
$\rho_0$, $p_0 = c_s^2\rho_0$, $L = c_s / \sqrt{4\pi G \rho_0}$, $T = 1/\sqrt{4\pi G \rho_0}$
and the dimensionless system (`1`–`4`). -/
theorem eulerPoisson3DDim_iff_dimensionless {G ρ₀ cs : ℝ}
    (hG : 0 < G) (hρ₀ : 0 < ρ₀) (hcs : 0 < cs)
    (ρ₁ p₁ : Vec3 → ℝ → ℝ) (u₁ : Vec3 → ℝ → Vec3) (Φ₁ : Vec3 → ℝ → ℝ) :
    let ωJ := Real.sqrt (4 * Real.pi * G * ρ₀)
    let invL := ωJ / cs
    let invT := ωJ
    EulerPoisson3DDim G ρ₀ cs
      (fun r t ↦ ρ₀ * ρ₁ (invL • r) (invT * t))
      (fun r t ↦ (cs ^ 2 * ρ₀) * p₁ (invL • r) (invT * t))
      (fun r t ↦ cs • u₁ (invL • r) (invT * t))
      (fun r t ↦ cs ^ 2 * Φ₁ (invL • r) (invT * t)) ↔
      EulerPoisson3D ρ₁ p₁ u₁ Φ₁ := by
  intro ωJ invL invT
  have hωJ_pos : 0 < ωJ := Real.sqrt_pos.mpr (by positivity)
  have hωJ_sq : ωJ ^ 2 = 4 * Real.pi * G * ρ₀ := Real.sq_sqrt (by positivity)
  have hinvL_pos : 0 < invL := div_pos hωJ_pos hcs
  have hinvT_pos : 0 < invT := hωJ_pos
  have hfacL : cs ^ 2 * invL ^ 2 = 4 * Real.pi * G * ρ₀ := by
    dsimp [invL]; rw [div_pow, hωJ_sq]; field_simp [hcs.ne']
  have hbij : Function.Bijective (fun p : Vec3 × ℝ ↦ (invL • p.1, invT * p.2)) := by
    refine ⟨?_, ?_⟩
    · intro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext ?_ (mul_left_cancel₀ hinvT_pos.ne' h.2)
      calc
        r₁ = invL⁻¹ • (invL • r₁) := by rw [smul_smul, inv_mul_cancel₀ hinvL_pos.ne', one_smul]
        _ = invL⁻¹ • (invL • r₂) := by rw [h.1]
        _ = r₂ := by rw [smul_smul, inv_mul_cancel₀ hinvL_pos.ne', one_smul]
    · intro ⟨r', t'⟩
      refine ⟨(invL⁻¹ • r', invT⁻¹ * t'), ?_⟩
      simp [smul_smul, mul_inv_cancel₀ hinvL_pos.ne', mul_inv_cancel_left₀ hinvT_pos.ne']
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r' t'
      obtain ⟨⟨r, t⟩, hrt⟩ := hbij.2 (r', t')
      simp only [Prod.mk.injEq] at hrt
      obtain ⟨op1, _, _⟩ := rescaled_3d_operators (G := G) hρ₀ hcs ρ₁ p₁ u₁ Φ₁ r t
      have h1' := h1 r t
      rw [op1, hrt.1, hrt.2, mul_eq_zero] at h1'
      exact h1'.resolve_left (mul_pos hρ₀ hinvT_pos).ne'
    · intro r' t'
      obtain ⟨⟨r, t⟩, hrt⟩ := hbij.2 (r', t')
      simp only [Prod.mk.injEq] at hrt
      obtain ⟨_, op2, _⟩ := rescaled_3d_operators (G := G) hρ₀ hcs ρ₁ p₁ u₁ Φ₁ r t
      have h2' := sub_eq_zero.mpr (h2 r t)
      rw [op2, hrt.1, hrt.2, smul_eq_zero] at h2'
      exact sub_eq_zero.mp (h2'.resolve_left (mul_pos hcs hinvT_pos).ne')
    · intro r' t'
      obtain ⟨⟨r, t⟩, hrt⟩ := hbij.2 (r', t')
      simp only [Prod.mk.injEq] at hrt
      obtain ⟨_, _, op3⟩ := rescaled_3d_operators (G := G) hρ₀ hcs ρ₁ p₁ u₁ Φ₁ r t
      have h3' := h3 r t
      dsimp only at h3'
      rw [op3, hfacL, hrt.1, hrt.2] at h3'
      have h3'' : (4 * Real.pi * G * ρ₀) * laplacian3D Φ₁ r' t' =
          (4 * Real.pi * G * ρ₀) * (ρ₁ r' t' - 1) := by linarith
      exact mul_left_cancel₀ (by positivity) h3''
    · intro r' t'
      obtain ⟨⟨r, t⟩, hrt⟩ := hbij.2 (r', t')
      simp only [Prod.mk.injEq] at hrt
      have h4' := h4 r t
      dsimp only at h4'
      rw [hrt.1, hrt.2] at h4'
      have h4'' : (cs ^ 2 * ρ₀) * p₁ r' t' = (cs ^ 2 * ρ₀) * ρ₁ r' t' := by linarith
      exact mul_left_cancel₀ (by positivity) h4''
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t
      obtain ⟨op1, _, _⟩ := rescaled_3d_operators (G := G) hρ₀ hcs ρ₁ p₁ u₁ Φ₁ r t
      rw [op1, h1 (invL • r) (invT * t), mul_zero]
    · intro r t
      obtain ⟨_, op2, _⟩ := rescaled_3d_operators (G := G) hρ₀ hcs ρ₁ p₁ u₁ Φ₁ r t
      have h2' := sub_eq_zero.mpr (h2 (invL • r) (invT * t))
      exact sub_eq_zero.mp (by rw [op2, h2', smul_zero])
    · intro r t
      obtain ⟨_, _, op3⟩ := rescaled_3d_operators (G := G) hρ₀ hcs ρ₁ p₁ u₁ Φ₁ r t
      dsimp only
      rw [op3, hfacL, h3 (invL • r) (invT * t)]
      ring
    · intro r t
      dsimp only
      rw [h4 (invL • r) (invT * t)]
      ring

/-- The uniform background $(\rho, p, \mathbf{u}, \Phi) = (1, 1, \mathbf{0}, 0)$ is an exact
stationary solution of the dimensionless 3D Euler–Poisson system (`1`–`4`). -/
theorem uniformEquilibrium_solves_eulerPoisson3D :
    EulerPoisson3D (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t; simp [div3D_apply]
  · intro r t; simp [convective3D_apply, grad3D_apply, gradient_fun_const]
  · intro r t; simp [laplacian3D_apply]
  · intro r t; rfl

/-- The $O(\epsilon)$ linearized dimensionless 3D Euler–Poisson system
(`4a`–`4c`, $p_1 = \rho_1$). -/
@[expose]
def LinearizedEulerPoisson3D (ρ₁ p₁ : Vec3 → ℝ → ℝ) (u₁ : Vec3 → ℝ → Vec3)
    (Φ₁ : Vec3 → ℝ → ℝ) : Prop :=
  (∀ r t, partialT3D ρ₁ r t + div3D (fun r' ↦ u₁ r' t) r = 0) ∧
    (∀ r t, partialT3D u₁ r t = -grad3D (fun r' ↦ p₁ r' t) r - grad3D (fun r' ↦ Φ₁ r' t) r) ∧
    (∀ r t, laplacian3D Φ₁ r t = ρ₁ r t) ∧
    (∀ r t, p₁ r t = ρ₁ r t)

/-- Exact $O(\epsilon)$ linearization expansion of the dimensionless 3D Euler–Poisson system
(`1`–`4`) under the perturbation ansatz (`3aa`):
$\rho = 1 + \epsilon\rho_1$, $p = 1 + \epsilon p_1$, $\mathbf{u} = \epsilon \mathbf{u}_1$,
$\Phi = \epsilon\Phi_1$, isolating the linearized system (`4a`–`4c`) from the $O(\epsilon^2)$
nonlinear terms. -/
theorem perturbationAnsatz3D_linearizes {ε : ℝ} {ρ₁ p₁ : Vec3 → ℝ → ℝ} {u₁ : Vec3 → ℝ → Vec3}
    {Φ₁ : Vec3 → ℝ → ℝ} {r : Vec3} {t : ℝ}
    (hu_diff : DifferentiableAt ℝ (fun r' ↦ u₁ r' t) r)
    (hρ_diff : DifferentiableAt ℝ (fun r' ↦ ρ₁ r' t) r) :
    let ρ := fun r' t' ↦ 1 + ε * ρ₁ r' t'
    let p := fun r' t' ↦ 1 + ε * p₁ r' t'
    let u := fun r' t' ↦ ε • u₁ r' t'
    let Φ := fun r' t' ↦ ε * Φ₁ r' t'
    (partialT3D ρ r t + div3D (fun r' ↦ ρ r' t • u r' t) r =
      ε * (partialT3D ρ₁ r t + div3D (fun r' ↦ u₁ r' t) r) +
        ε ^ 2 * div3D (fun r' ↦ ρ₁ r' t • u₁ r' t) r) ∧
    (ρ r t • (partialT3D u r t + convective3D u r t) +
        grad3D (fun r' ↦ p r' t) r + ρ r t • grad3D (fun r' ↦ Φ r' t) r =
      ε • (partialT3D u₁ r t + grad3D (fun r' ↦ p₁ r' t) r + grad3D (fun r' ↦ Φ₁ r' t) r) +
        ε ^ 2 • (ρ₁ r t • partialT3D u₁ r t + (1 + ε * ρ₁ r t) • convective3D u₁ r t +
          ρ₁ r t • grad3D (fun r' ↦ Φ₁ r' t) r)) ∧
    (laplacian3D Φ r t - (ρ r t - 1) = ε * (laplacian3D Φ₁ r t - ρ₁ r t)) ∧
    (p r t - ρ r t = ε * (p₁ r t - ρ₁ r t)) := by
  dsimp only
  have hdt_ρ : partialT3D (fun r' t' ↦ 1 + ε * ρ₁ r' t') r t = ε * partialT3D ρ₁ r t := by
    simp only [partialT3D_apply, deriv_const_add, deriv_const_mul_field]
  have hdiv_flux :
      div3D (fun r' ↦ (1 + ε * ρ₁ r' t) • (ε • u₁ r' t)) r =
        ε * div3D (fun r' ↦ u₁ r' t) r + ε ^ 2 * div3D (fun r' ↦ ρ₁ r' t • u₁ r' t) r := by
    have hfun : (fun r' ↦ (1 + ε * ρ₁ r' t) • (ε • u₁ r' t)) =
        (ε • fun r' ↦ u₁ r' t) + (ε ^ 2 • fun r' ↦ ρ₁ r' t • u₁ r' t) := by
      ext r' i; simp; ring
    have hdiff1 : DifferentiableAt ℝ (ε • fun r' ↦ u₁ r' t) r := hu_diff.const_smul ε
    have hdiff2 : DifferentiableAt ℝ (ε ^ 2 • fun r' ↦ ρ₁ r' t • u₁ r' t) r :=
      (hρ_diff.smul hu_diff).const_smul (ε ^ 2)
    simp only [div3D_apply, hfun, fderiv_add hdiff1 hdiff2, add_apply,
      inner_add_left, Finset.sum_add_distrib]
    have hsum1 :
        ∑ i : Fin 3,
          inner ℝ (fderiv ℝ (ε • fun r' ↦ u₁ r' t) r (EuclideanSpace.basisFun (Fin 3) ℝ i))
            (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          ε * ∑ i : Fin 3,
            inner ℝ (fderiv ℝ (fun r' ↦ u₁ r' t) r (EuclideanSpace.basisFun (Fin 3) ℝ i))
              (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      have h' : (ε • fun r' ↦ u₁ r' t) = fun r' ↦ ε • u₁ r' t := rfl
      rw [h', ← div3D_apply, ← div3D_apply, div3D_const_smul_fun]
    have hsum2 :
        ∑ i : Fin 3,
          inner ℝ (fderiv ℝ (ε ^ 2 • fun r' ↦ ρ₁ r' t • u₁ r' t) r
              (EuclideanSpace.basisFun (Fin 3) ℝ i))
            (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          ε ^ 2 * ∑ i : Fin 3,
            inner ℝ (fderiv ℝ (fun r' ↦ ρ₁ r' t • u₁ r' t) r
                (EuclideanSpace.basisFun (Fin 3) ℝ i))
              (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      have h' : (ε ^ 2 • fun r' ↦ ρ₁ r' t • u₁ r' t) =
          fun r' ↦ ε ^ 2 • (ρ₁ r' t • u₁ r' t) := rfl
      rw [h', ← div3D_apply, ← div3D_apply, div3D_const_smul_fun]
    rw [hsum1, hsum2]
  have hdt_u : partialT3D (fun r' t' ↦ ε • u₁ r' t') r t = ε • partialT3D u₁ r t := by
    simp only [partialT3D_apply]
    have h : (fun t' ↦ ε • u₁ r t') = ε • u₁ r := rfl
    rw [h, deriv_const_smul_field]
  have hconv_u : convective3D (fun r' t' ↦ ε • u₁ r' t') r t =
      (ε ^ 2) • convective3D u₁ r t := by
    have hfun : (fun r' ↦ ε • u₁ r' t) = ε • fun r' ↦ u₁ r' t := rfl
    simp only [convective3D_apply, hfun, fderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply,
      map_smul, smul_smul]
    ring_nf
  have hgrad_p : grad3D (fun r' ↦ 1 + ε * p₁ r' t) r = ε • grad3D (fun r' ↦ p₁ r' t) r := by
    have h1 : grad3D (fun r' ↦ 1 + ε * p₁ r' t) r = grad3D (fun r' ↦ ε * p₁ r' t) r := by
      simp only [grad3D_apply, gradient, fderiv_const_add]
    rw [h1]
    exact grad3D_const_smul_fun ε (fun r' ↦ p₁ r' t) r
  have hgrad_Φ : grad3D (fun r' ↦ ε * Φ₁ r' t) r = ε • grad3D (fun r' ↦ Φ₁ r' t) r :=
    grad3D_const_smul_fun ε (fun r' ↦ Φ₁ r' t) r
  have hlap_Φ : laplacian3D (fun r' t' ↦ ε * Φ₁ r' t') r t = ε * laplacian3D Φ₁ r t := by
    simp only [laplacian3D_apply]
    have hfun : (fun r' ↦ ε * Φ₁ r' t) = fun r' ↦ ε • Φ₁ r' t := rfl
    rw [hfun, laplacian_const_smul_fun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdt_ρ, hdiv_flux]; ring
  · rw [hdt_u, hconv_u, hgrad_p, hgrad_Φ]; module
  · rw [hlap_Φ]; ring
  · ring

/-- Divergence of a radial vector field $\mathbf{u}(\mathbf{r}) = (f(\|\mathbf{r}\|) /
\|\mathbf{r}\|)\,\mathbf{r}$ in $\mathbb{R}^3$ for $\mathbf{r} \ne 0$:
$\nabla \cdot \mathbf{u}(\mathbf{r}) = f'(\|\mathbf{r}\|) + \frac{2}{\|\mathbf{r}\|}
f(\|\mathbf{r}\|)$. -/
theorem radialDiv3D_apply {f : ℝ → ℝ} {r : Vec3} (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ f ‖r‖) :
    div3D (fun y : Vec3 ↦ (f ‖y‖ / ‖y‖) • y) r =
      deriv f ‖r‖ + (2 / ‖r‖) * f ‖r‖ := by
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hr_ne : ‖r‖ ≠ 0 := hr_pos.ne'
  set g : ℝ → ℝ := fun s ↦ f s / s
  have hg_deriv : HasDerivAt g (deriv f ‖r‖ / ‖r‖ - f ‖r‖ / ‖r‖ ^ 2) ‖r‖ := by
    refine (hf.hasDerivAt.div (hasDerivAt_id ‖r‖) hr_ne).congr_deriv ?_
    simp only [id_eq]
    field_simp
  have hnorm_fd : HasFDerivAt (fun y : Vec3 ↦ ‖y‖) ((1 / ‖r‖) • innerSL ℝ r) r := by
    simpa [one_div] using TauCeti.hasFDerivAt_norm_of_ne (E := Vec3) hr
  have hcomp_g := hg_deriv.hasFDerivAt.comp r hnorm_fd
  have hprod := hcomp_g.smul (hasFDerivAt_id r)
  have hsum_inner :
      ∑ i : Fin 3,
        inner ℝ r (EuclideanSpace.basisFun (Fin 3) ℝ i) ^ 2 = ‖r‖ ^ 2 := by
    have hnorm := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_right r
    simpa [real_inner_comm] using hnorm
  have hsum_one :
      ∑ i : Fin 3,
        inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        (3 : ℝ) := by
    have hi : ∀ i : Fin 3,
        inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          (1 : ℝ) := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i, one_pow]
    simp_rw [hi]
    norm_num
  have hfun : (fun y : Vec3 ↦ (f ‖y‖ / ‖y‖) • y) = ((g ∘ (norm : Vec3 → ℝ)) • id) := by
    ext y; simp [g]
  rw [div3D_apply, hfun, hprod.fderiv]
  simp only [Function.comp_def, id_eq, add_apply, FunLike.coe_smul, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_term :
      ∑ i : Fin 3,
        1 / ‖r‖ * inner ℝ r (EuclideanSpace.basisFun (Fin 3) ℝ i) *
          (deriv f ‖r‖ / ‖r‖ - f ‖r‖ / ‖r‖ ^ 2) *
          inner ℝ r (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        1 / ‖r‖ * (deriv f ‖r‖ / ‖r‖ - f ‖r‖ / ‖r‖ ^ 2) * ‖r‖ ^ 2 := by
    rw [← hsum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_one, hsq_term]
  simp only [g]
  field_simp
  ring

/-- The 3D spherical radial Laplacian identity (`P-r`): for $f \in C^2$ at $r = \|\mathbf{r}\| > 0$,
$\Delta (f \circ \|\cdot\|)(\mathbf{r}) = f''(r) + \frac{2}{r} f'(r)$. -/
theorem radialLaplacian3D_apply {f : ℝ → ℝ} {r : Vec3} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f ‖r‖) :
    (Δ (fun y : Vec3 ↦ f ‖y‖)) r =
      deriv (deriv f) ‖r‖ + (2 / ‖r‖) * deriv f ‖r‖ := by
  rw [hf.laplacian_comp_norm hr, finrank_euclideanSpace_fin]
  simp only [Nat.cast_ofNat]
  ring

end Papers.arxiv_2312_16577
