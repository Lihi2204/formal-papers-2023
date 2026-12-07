module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.AnnihilatorBundle

import Papers.arxiv_2307_04177.BundleTransport

/-!
# Slit Annihilator Equivalence `S ≃ₘ 𝒟⁰ \ 0_C` and Dual Bundle `(𝒟⁰)* → C`

This module formalizes the first part of Section 5.2 of `arXiv:2307.04177v3`
(`main.tex:1468-1479`) directly on the annihilator line subbundle `𝒟⁰ ⊂ T*C`:

1. **Line-bundle equivalence transport (`SmoothLineBundleEquivHelpers`)**:
   - `transLineBundleEquiv`, `symmLineBundleEquiv`, `transportKirillovBracket`,
     `isKirillovEquiv_transportKirillovBracket`, `isKirillovBracket_transportKirillovBracket`.
2. **Slit annihilator equivalence (`S ≃ₘ 𝒟⁰ \ 0_C`, `main.tex:1468-1469`)**:
   - `slitAnnihilatorQuotient`, `slitAssociatedToSlitAnnihilator`, and
     `principalToSlitAnnihilatorDiffeomorph` (`S ≃ₘ 𝒟⁰ \ 0_C` when `S_grp = ℝˣ` and `χ = id`).
3. **Dual annihilator line bundle `(𝒟⁰)* → C` and Kirillov structure (`main.tex:1470-1479`)**:
   - `SymplecticScalingBundleData.AnnihilatorDual`: fiberwise dual `d.AnnihilatorLine c →ₗ[ℝ] ℝ`
     equipped with its smooth real line bundle structure via `BundleTransport`.
   - `associatedDualEquivAnnihilatorDual`, `annihilatorDualPairing`,
     `annihilatorSectionEquivHomogeneous`, `annihilatorKirillovBracket`,
     `annihilatorReducedSection`, and `mfderiv_proj_hamiltonian_eq_annihilatorSymbol`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold PaperLib.Kirillov Set TauCeti
  TauCeti.CotangentBundle Topology VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 0. General `SmoothLineBundleEquiv` composition and bracket transport helpers -/

section SmoothLineBundleEquivHelpers

/-- Composition of two `SmoothLineBundleEquiv`s. -/
@[expose]
def transLineBundleEquiv
    {E₁ H₁ K₁ E₂ H₂ K₂ E₃ H₃ K₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)] [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace K₃] [ChartedSpace H₃ K₃]
    {V₃ : K₃ → Type*} [TopologicalSpace (TotalSpace ℝ V₃)] [∀ z, TopologicalSpace (V₃ z)]
    [∀ z, AddCommGroup (V₃ z)] [∀ z, Module ℝ (V₃ z)] [FiberBundle ℝ V₃] [VectorBundle ℝ ℝ V₃]
    (Φ₁ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    (Φ₂ : SmoothLineBundleEquiv I₂ V₂ I₃ V₃) :
    SmoothLineBundleEquiv I₁ V₁ I₃ V₃ where
  baseDiffeomorph := Φ₁.baseDiffeomorph.trans Φ₂.baseDiffeomorph
  fiberEquiv x := (Φ₁.fiberEquiv x).trans (Φ₂.fiberEquiv (Φ₁.baseDiffeomorph x))
  pullbackSectionEquiv := Φ₂.pullbackSectionEquiv.trans Φ₁.pullbackSectionEquiv
  pullbackSectionEquiv_apply s x := by
    simp only [LinearEquiv.trans_apply, Diffeomorph.coe_trans, Function.comp_apply,
      Φ₁.pullbackSectionEquiv_apply, Φ₂.pullbackSectionEquiv_apply]
    rfl

@[simp] theorem transLineBundleEquiv_baseDiffeomorph
    {E₁ H₁ K₁ E₂ H₂ K₂ E₃ H₃ K₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)] [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace K₃] [ChartedSpace H₃ K₃]
    {V₃ : K₃ → Type*} [TopologicalSpace (TotalSpace ℝ V₃)] [∀ z, TopologicalSpace (V₃ z)]
    [∀ z, AddCommGroup (V₃ z)] [∀ z, Module ℝ (V₃ z)] [FiberBundle ℝ V₃] [VectorBundle ℝ ℝ V₃]
    (Φ₁ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    (Φ₂ : SmoothLineBundleEquiv I₂ V₂ I₃ V₃) :
    (transLineBundleEquiv Φ₁ Φ₂).baseDiffeomorph =
      Φ₁.baseDiffeomorph.trans Φ₂.baseDiffeomorph :=
  rfl

/-- Inverse of a `SmoothLineBundleEquiv`. -/
def symmLineBundleEquiv
    {E₁ H₁ K₁ E₂ H₂ K₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)] [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    (Φ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂) :
    SmoothLineBundleEquiv I₂ V₂ I₁ V₁ where
  baseDiffeomorph := Φ.baseDiffeomorph.symm
  fiberEquiv y :=
    { toFun := fun v ↦ (Φ.fiberEquiv (Φ.baseDiffeomorph.symm y)).symm
        (cast (congrArg V₂ (Φ.baseDiffeomorph.apply_symm_apply y).symm) v)
      invFun := fun u ↦ cast (congrArg V₂ (Φ.baseDiffeomorph.apply_symm_apply y))
        (Φ.fiberEquiv (Φ.baseDiffeomorph.symm y) u)
      map_add' := fun v₁ v₂ ↦ by
        have hc : ∀ {y₁ y₂ : K₂} (h : y₁ = y₂) (a b : V₂ y₁),
            cast (congrArg V₂ h) (a + b) = cast (congrArg V₂ h) a + cast (congrArg V₂ h) b := by
          rintro _ _ rfl _ _; rfl
        rw [hc (Φ.baseDiffeomorph.apply_symm_apply y).symm v₁ v₂, map_add]
      map_smul' := fun r v ↦ by
        have hc : ∀ {y₁ y₂ : K₂} (h : y₁ = y₂) (c : ℝ) (a : V₂ y₁),
            cast (congrArg V₂ h) (c • a) = c • cast (congrArg V₂ h) a := by
          rintro _ _ rfl _ _; rfl
        rw [hc (Φ.baseDiffeomorph.apply_symm_apply y).symm r v, map_smul]; rfl
      left_inv := fun v ↦ by
        simp only [LinearEquiv.apply_symm_apply]
        have hc : ∀ {y₁ y₂ : K₂} (h : y₁ = y₂) (a : V₂ y₂),
            cast (congrArg V₂ h) (cast (congrArg V₂ h.symm) a) = a := by
          rintro _ _ rfl _; rfl
        exact hc (Φ.baseDiffeomorph.apply_symm_apply y) v
      right_inv := fun u ↦ by
        dsimp only
        have hc : ∀ {y₁ y₂ : K₂} (h : y₁ = y₂) (a : V₂ y₁),
            cast (congrArg V₂ h.symm) (cast (congrArg V₂ h) a) = a := by
          rintro _ _ rfl _; rfl
        rw [hc (Φ.baseDiffeomorph.apply_symm_apply y) _, LinearEquiv.symm_apply_apply] }
  pullbackSectionEquiv := Φ.pullbackSectionEquiv.symm
  pullbackSectionEquiv_apply s y := by
    have hy := congrArg (Φ.fiberEquiv (Φ.baseDiffeomorph.symm y))
      (Φ.pullbackSectionEquiv_apply (Φ.pullbackSectionEquiv.symm s) (Φ.baseDiffeomorph.symm y))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hy
    have hsect : ∀ {y₁ y₂ : K₂} (h : y₁ = y₂),
        cast (congrArg V₂ h) ((Φ.pullbackSectionEquiv.symm s) y₁) =
          (Φ.pullbackSectionEquiv.symm s) y₂ := by
      rintro _ _ rfl; rfl
    change (Φ.pullbackSectionEquiv.symm s) y =
      cast (congrArg V₂ (Φ.baseDiffeomorph.apply_symm_apply y))
        (Φ.fiberEquiv (Φ.baseDiffeomorph.symm y) (s (Φ.baseDiffeomorph.symm y)))
    rw [hy]
    exact (hsect (Φ.baseDiffeomorph.apply_symm_apply y)).symm

/-- Transport a bracket `B₁` on `Γ(V₁)` to `Γ(V₂)` along `Φ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂`. -/
@[expose]
def transportKirillovBracket
    {E₁ H₁ K₁ E₂ H₂ K₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)] [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    (Φ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    (B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯) :
    Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯ where
  toFun s₁ :=
    { toFun := fun s₂ ↦
        Φ.pullbackSectionEquiv.symm (B₁ (Φ.pullbackSectionEquiv s₁) (Φ.pullbackSectionEquiv s₂))
      map_add' := fun s₂ s₃ ↦ by simp only [map_add]
      map_smul' := fun r s₂ ↦ by simp only [map_smul, RingHom.id_apply] }
  map_add' s₁ s₁' := LinearMap.ext fun s₂ ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
  map_smul' r s₁ := LinearMap.ext fun s₂ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply]

@[simp] theorem transportKirillovBracket_apply
    {E₁ H₁ K₁ E₂ H₂ K₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)] [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    (Φ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    (B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯)
    (s₁ s₂ : Cₛ^∞⟮I₂; ℝ, V₂⟯) :
    transportKirillovBracket Φ B₁ s₁ s₂ =
      Φ.pullbackSectionEquiv.symm
        (B₁ (Φ.pullbackSectionEquiv s₁) (Φ.pullbackSectionEquiv s₂)) :=
  rfl

theorem isKirillovEquiv_transportKirillovBracket
    {E₁ H₁ K₁ E₂ H₂ K₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)] [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    (Φ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    (B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯) :
    Φ.IsKirillovEquiv B₁ (transportKirillovBracket Φ B₁) := by
  rw [SmoothLineBundleEquiv.isKirillovEquiv_iff]
  intro s₁ s₂
  change B₁ (Φ.pullbackSectionEquiv s₁) (Φ.pullbackSectionEquiv s₂) =
    Φ.pullbackSectionEquiv (Φ.pullbackSectionEquiv.symm
      (B₁ (Φ.pullbackSectionEquiv s₁) (Φ.pullbackSectionEquiv s₂)))
  rw [LinearEquiv.apply_symm_apply]

theorem isKirillovBracket_transportKirillovBracket
    {E₁ H₁ K₁ E₂ H₂ K₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁] [IsManifold I₁ ∞ K₁]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂] [IsManifold I₂ ∞ K₂]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)] [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    (Φ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    {B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯}
    (hB₁ : IsKirillovBracket B₁) :
    IsKirillovBracket (transportKirillovBracket Φ B₁) := by
  rw [isKirillovBracket_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp only [transportKirillovBracket_apply, hB₁.apply_self, map_zero]
  · intro s₁ s₂ s₃
    apply Φ.pullbackSectionEquiv.injective
    simp only [map_add, map_zero, transportKirillovBracket_apply, LinearEquiv.apply_symm_apply]
    exact hB₁.jacobi _ _ _
  · intro s₂
    let X₁ := hB₁.symbolVectorField (Φ.pullbackSectionEquiv s₂)
    let ψ := Φ.baseDiffeomorph
    let X₂ : Cₛ^∞⟮I₂; E₂, (TangentSpace I₂ : K₂ → Type _)⟯ :=
      ⟨fun y ↦ mfderiv I₁ I₂ ψ (ψ.symm y) (X₁ (ψ.symm y)), by
        have hcomp : ContMDiff I₂ (I₂.prod 𝓘(ℝ, E₂)) ∞
            (fun y : K₂ ↦ tangentMap I₁ I₂ ψ ⟨ψ.symm y, X₁ (ψ.symm y)⟩) :=
          (ψ.contMDiff.contMDiff_tangentMap (m := ∞) (n := ∞) le_rfl).comp
            (X₁.contMDiff.comp ψ.symm.contMDiff)
        exact hcomp.congr fun y ↦ TotalSpace.ext (ψ.apply_symm_apply y).symm HEq.rfl⟩
    refine ⟨X₂, fun f s₁ ↦ ?_⟩
    apply Φ.pullbackSectionEquiv.injective
    simp only [map_add, Φ.pullbackSectionEquiv_smul, transportKirillovBracket_apply,
      LinearEquiv.apply_symm_apply]
    rw [hB₁.bracket_smul_left (f.comp Φ.baseMap) (Φ.pullbackSectionEquiv s₁)
      (Φ.pullbackSectionEquiv s₂)]
    congr 1
    congr 1
    ext x
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffMap.comp_apply, Φ.baseMap_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
    have hchain := mfderiv_comp (I := I₁) (I' := I₂) (I'' := 𝓘(ℝ, ℝ)) x
      (f.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have hmf : mfderiv I₁ 𝓘(ℝ, ℝ) (f ∘ ψ) x (X₁ x) =
        mfderiv I₂ 𝓘(ℝ, ℝ) f (ψ x) (mfderiv I₁ I₂ ψ x (X₁ x)) := by
      rw [hchain, ContinuousLinearMap.comp_apply]
    change (mfderiv I₁ 𝓘(ℝ, ℝ) (f.comp Φ.baseMap) x) (X₁ x) =
      (mfderiv I₂ 𝓘(ℝ, ℝ) f (ψ x)) (X₂ (ψ x))
    rw [show (f.comp Φ.baseMap : K₁ → ℝ) = f ∘ ψ from
      funext fun z ↦ by simp only [Function.comp_apply, ContMDiffMap.comp_apply, Φ.baseMap_apply,
        ψ], hmf]
    have hX₂ : X₂ (ψ x) = mfderiv I₁ I₂ ψ x (X₁ x) := by
      change (mfderiv I₁ I₂ ψ (ψ.symm (ψ x))) (X₁ (ψ.symm (ψ x))) = _
      rw [ψ.symm_apply_apply]
    rw [hX₂]

end SmoothLineBundleEquivHelpers

/-! ### 1. Slit annihilator equivalence `S ≃ₘ 𝒟⁰ \ 0_C` and dual line bundle `(𝒟⁰)* → C` -/

namespace SymplecticScalingBundleData

section SlitEquiv

variable {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp]
  [Group S_grp] [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ S_grp S]
  (d : SymplecticScalingBundleData (S_grp := S_grp) (IM := IM) (S := S) (IC := IC) (C := C))

/-- The slit annihilator line bundle `𝒟⁰ \ 0_C` as a smooth principal `ℝˣ`-quotient over `C`. -/
def slitAnnihilatorQuotient :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ (IC.prod 𝓘(ℝ, ℝ)) (SlitLineBundle d.AnnihilatorLine)
      IC C :=
  slitLineBundleQuotient IC d.AnnihilatorLine

/-- Diffeomorphism `SlitLineBundle (q_S.AssociatedLine χ) ≃ₘ SlitLineBundle d.AnnihilatorLine`
induced by `d.associatedLineEquivAnnihilator`. -/
@[expose]
def slitAssociatedToSlitAnnihilator :
    SlitLineBundle (d.qS.AssociatedLine d.χ) ≃ₘ⟮IC.prod 𝓘(ℝ, ℝ), IC.prod 𝓘(ℝ, ℝ)⟯
      SlitLineBundle d.AnnihilatorLine where
  toFun z := ⟨⟨z.proj, d.associatedLineFiberEquiv z.proj z.fiber⟩,
    by simpa [map_eq_zero_iff] using z.ne_zero⟩
  invFun w := ⟨⟨w.proj, (d.associatedLineFiberEquiv w.proj).symm w.fiber⟩,
    by simpa [map_eq_zero_iff] using w.ne_zero⟩
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp
  contMDiff_toFun z₀ := by
    rw [SlitLineBundle.contMDiffAt_iff]
    exact d.contMDiffAt_totalSpace_associatedLineEquiv
      (SlitLineBundle.contMDiff_toTotalSpace (V := d.qS.AssociatedLine d.χ) z₀)
  contMDiff_invFun w₀ := by
    rw [SlitLineBundle.contMDiffAt_iff]
    exact d.contMDiffAt_totalSpace_associatedLineEquiv_symm
      (SlitLineBundle.contMDiff_toTotalSpace (V := d.AnnihilatorLine) w₀)

@[simp] theorem slitAssociatedToSlitAnnihilator_proj
    (z : SlitLineBundle (d.qS.AssociatedLine d.χ)) :
    (d.slitAssociatedToSlitAnnihilator z).proj = z.proj :=
  rfl

@[simp] theorem slitAssociatedToSlitAnnihilator_smul
    (s : ℝˣ) (z : SlitLineBundle (d.qS.AssociatedLine d.χ)) :
    d.slitAssociatedToSlitAnnihilator (s • z) = s • d.slitAssociatedToSlitAnnihilator z := by
  apply SlitLineBundle.ext
  refine TotalSpace.ext rfl ?_
  exact heq_of_eq (map_smul (d.associatedLineFiberEquiv z.proj) (s : ℝ) z.fiber)

end SlitEquiv

section PrincipalSlit

variable {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S] [ContMDiffConstSMul IM ∞ ℝˣ S]
  (d : SymplecticScalingBundleData (S_grp := ℝˣ) (IM := IM) (S := S) (IC := IC) (C := C))

/-- **Principal `ℝˣ`-bundle isomorphism `S ≃ₘ 𝒟⁰ \ 0_C` (`main.tex:1468-1469`)**: for
`S_grp = ℝˣ` and `χ = id`, `x ↦ d.annihilatorAt x` is an `ℝˣ`-equivariant diffeomorphism from
`S` onto `SlitLineBundle d.AnnihilatorLine = 𝒟⁰ \ 0_C` covering `d.qS.proj`. -/
@[expose]
def principalToSlitAnnihilatorDiffeomorph
    (hχ : d.χ.toMonoidHom = MonoidHom.id ℝˣ) :
    S ≃ₘ⟮IM, IC.prod 𝓘(ℝ, ℝ)⟯ SlitLineBundle d.AnnihilatorLine :=
  (d.qS.principalToSlitDiffeomorph d.χ hχ).trans d.slitAssociatedToSlitAnnihilator

@[simp] theorem principalToSlitAnnihilatorDiffeomorph_apply
    (hχ : d.χ.toMonoidHom = MonoidHom.id ℝˣ) (x : S) :
    d.principalToSlitAnnihilatorDiffeomorph hχ x =
      ⟨⟨d.qS.proj x, d.annihilatorAt x⟩, d.annihilatorAt_ne_zero x⟩ := by
  apply SlitLineBundle.ext
  rw [principalToSlitAnnihilatorDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    d.qS.principalToSlitDiffeomorph_apply d.χ hχ x]
  refine TotalSpace.ext rfl ?_
  refine heq_of_eq ?_
  change d.associatedLineFiberEquiv (d.qS.proj x) (d.qS.associatedLineMk d.χ x 1) =
    d.annihilatorAt x
  rw [d.associatedLineFiberEquiv_associatedLineMk x 1, one_smul]

theorem principalToSlitAnnihilatorDiffeomorph_proj
    (hχ : d.χ.toMonoidHom = MonoidHom.id ℝˣ) (x : S) :
    (d.principalToSlitAnnihilatorDiffeomorph hχ x).proj = d.qS.proj x := by
  simp only [principalToSlitAnnihilatorDiffeomorph_apply, SlitLineBundle.proj]

theorem principalToSlitAnnihilatorDiffeomorph_smul
    (hχ : d.χ.toMonoidHom = MonoidHom.id ℝˣ) (s : ℝˣ) (x : S) :
    d.principalToSlitAnnihilatorDiffeomorph hχ (s • x) =
      s • d.principalToSlitAnnihilatorDiffeomorph hχ x := by
  simp only [principalToSlitAnnihilatorDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    d.qS.principalToSlitDiffeomorph_smul, d.slitAssociatedToSlitAnnihilator_smul]

end PrincipalSlit

section SlitAndDual

variable {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp]
  [Group S_grp] [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ S_grp S]
  (d : SymplecticScalingBundleData (S_grp := S_grp) (IM := IM) (S := S) (IC := IC) (C := C))

/-! #### The dual annihilator line bundle `(𝒟⁰)* → C` -/

/-- Fiber of the dual annihilator line bundle `(𝒟⁰)* → C`, whose elements over `c` are
`ℝ`-linear functionals `d.AnnihilatorLine c →ₗ[ℝ] ℝ`. -/
@[ext]
structure AnnihilatorDual (c : C) where
  /-- Underlying `ℝ`-linear functional on `d.AnnihilatorLine c`. -/
  toLinearMap : d.AnnihilatorLine c →ₗ[ℝ] ℝ

namespace AnnihilatorDual

variable {d}

instance instAddCommGroup (c : C) : AddCommGroup (d.AnnihilatorDual c) where
  add a b := ⟨a.toLinearMap + b.toLinearMap⟩
  add_assoc _a _b _c := AnnihilatorDual.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _a := AnnihilatorDual.ext (zero_add _)
  add_zero _a := AnnihilatorDual.ext (add_zero _)
  nsmul n a := ⟨n • a.toLinearMap⟩
  nsmul_zero _a := AnnihilatorDual.ext (zero_nsmul _)
  nsmul_succ n a := AnnihilatorDual.ext (succ_nsmul _ _)
  neg a := ⟨-a.toLinearMap⟩
  zsmul n a := ⟨n • a.toLinearMap⟩
  zsmul_zero' _a := AnnihilatorDual.ext (zero_zsmul _)
  zsmul_succ' n a := AnnihilatorDual.ext (SubNegMonoid.zsmul_succ' n a.toLinearMap)
  zsmul_neg' n a := AnnihilatorDual.ext (SubNegMonoid.zsmul_neg' n a.toLinearMap)
  neg_add_cancel _a := AnnihilatorDual.ext (neg_add_cancel _)
  add_comm _a _b := AnnihilatorDual.ext (add_comm _ _)

instance instModule (c : C) : Module ℝ (d.AnnihilatorDual c) where
  smul r a := ⟨r • a.toLinearMap⟩
  one_smul _a := AnnihilatorDual.ext (one_smul _ _)
  mul_smul _r _s _a := AnnihilatorDual.ext (mul_smul _ _ _)
  smul_zero _r := AnnihilatorDual.ext (smul_zero _)
  smul_add _r _a _b := AnnihilatorDual.ext (smul_add _ _ _)
  add_smul _r _s _a := AnnihilatorDual.ext (add_smul _ _ _)
  zero_smul a := AnnihilatorDual.ext (zero_smul ℝ a.toLinearMap)

@[simp] theorem toLinearMap_zero (c : C) : (0 : d.AnnihilatorDual c).toLinearMap = 0 := rfl
@[simp] theorem toLinearMap_add (c : C) (a b : d.AnnihilatorDual c) :
    (a + b).toLinearMap = a.toLinearMap + b.toLinearMap := rfl
@[simp] theorem toLinearMap_smul (c : C) (r : ℝ) (a : d.AnnihilatorDual c) :
    (r • a).toLinearMap = r • a.toLinearMap := rfl
@[simp] theorem toLinearMap_neg (c : C) (a : d.AnnihilatorDual c) :
    (-a).toLinearMap = -a.toLinearMap := rfl

end AnnihilatorDual

/-- Canonical fiberwise `ℝ`-linear equivalence
`q_S.AssociatedDualLine χ c ≃ₗ[ℝ] d.AnnihilatorDual c` sending `α` to
`v ↦ ⟨α, associatedLineFiberEquiv⁻¹ v⟩`. -/
@[expose]
def dualFiberEquiv (c : C) :
    d.qS.AssociatedDualLine d.χ c ≃ₗ[ℝ] d.AnnihilatorDual c :=
  let eL := (d.qS.associatedLineCore d.χ).localTriv c
  let eD := (d.qS.associatedDualLineCore d.χ).localTriv c
  have hcL : c ∈ eL.baseSet := by
    rw [d.qS.baseSet_localTriv_associatedLineCore]; exact d.qS.mem_trivOpen_self c
  have hcD : c ∈ eD.baseSet := by
    rw [d.qS.baseSet_localTriv_associatedDualLineCore]; exact d.qS.mem_trivOpen_self c
  let v₀ : d.qS.AssociatedLine d.χ c := eL.symmₗ ℝ c 1
  { toFun := fun α ↦
      ⟨{ toFun := fun v ↦
          d.qS.associatedDualPairing d.χ c α ((d.associatedLineFiberEquiv c).symm v)
         map_add' := fun v₁ v₂ ↦ by rw [map_add, map_add]
         map_smul' := fun r v ↦ by
           rw [map_smul, map_smul, RingHom.id_apply, smul_eq_mul] }⟩
    invFun := fun β ↦ eD.symmₗ ℝ c (β.toLinearMap (d.associatedLineFiberEquiv c v₀))
    map_add' := fun α₁ α₂ ↦ AnnihilatorDual.ext <| LinearMap.ext fun v ↦ by
      simp [AnnihilatorDual.toLinearMap_add, map_add]
    map_smul' := fun r α ↦ AnnihilatorDual.ext <| LinearMap.ext fun v ↦ by
      simp [AnnihilatorDual.toLinearMap_smul, map_smul]
    left_inv := fun α ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearEquiv.symm_apply_apply]
      have hp := d.qS.associatedDualPairing_eq_localTriv d.χ c α v₀
      have hv₀ : (eL ⟨c, v₀⟩).2 = 1 := by
        have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL hcL) v₀
        rw [← hlin]
        exact Trivialization.linearMapAt_symmₗ eL hcL 1
      rw [hv₀, mul_one] at hp
      rw [hp]
      have hlinD := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eD hcD) α
      rw [← hlinD]
      exact Trivialization.symmₗ_linearMapAt eD hcD α
    right_inv := fun β ↦ AnnihilatorDual.ext <| LinearMap.ext fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let u : d.qS.AssociatedLine d.χ c := (d.associatedLineFiberEquiv c).symm v
      let t : ℝ := (eL ⟨c, u⟩).2
      have hu : u = t • v₀ := by
        have hlinL := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL hcL) u
        dsimp only [t, v₀]
        rw [← hlinL]
        change u = (eL.linearMapAt ℝ c u) • eL.symmₗ ℝ c 1
        rw [← map_smul, smul_eq_mul, mul_one]
        exact (Trivialization.symmₗ_linearMapAt eL hcL u).symm
      have hv_eq : v = t • d.associatedLineFiberEquiv c v₀ := by
        calc v = d.associatedLineFiberEquiv c u :=
            ((d.associatedLineFiberEquiv c).apply_symm_apply v).symm
          _ = t • d.associatedLineFiberEquiv c v₀ := by rw [hu, map_smul]
      rw [d.qS.associatedDualPairing_eq_localTriv d.χ c]
      have hcoordD : (eD ⟨c, eD.symmₗ ℝ c (β.toLinearMap (d.associatedLineFiberEquiv c v₀))⟩).2 =
          β.toLinearMap (d.associatedLineFiberEquiv c v₀) := by
        have hlinD := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eD hcD)
          (eD.symmₗ ℝ c (β.toLinearMap (d.associatedLineFiberEquiv c v₀)))
        rw [← hlinD]
        exact Trivialization.linearMapAt_symmₗ eD hcD _
      rw [hcoordD]
      calc β.toLinearMap (d.associatedLineFiberEquiv c v₀) * (eL ⟨c, u⟩).2
          = t * β.toLinearMap (d.associatedLineFiberEquiv c v₀) := mul_comm _ _
        _ = β.toLinearMap (t • d.associatedLineFiberEquiv c v₀) := by
            rw [map_smul, smul_eq_mul]
        _ = β.toLinearMap v := by rw [← hv_eq] }

/-- Inverse fiberwise linear equivalence `d.AnnihilatorDual c ≃ₗ[ℝ] d.qS.AssociatedDualLine d.χ c`
needed by `BundleTransport`. -/
@[expose]
def toAssociatedDualLinearEquiv (c : C) :
    d.AnnihilatorDual c ≃ₗ[ℝ] d.qS.AssociatedDualLine d.χ c :=
  (d.dualFiberEquiv c).symm

namespace AnnihilatorDual

variable {d}

instance instTopologicalSpace (c : C) : TopologicalSpace (d.AnnihilatorDual c) :=
  TopologicalSpace.induced (d.toAssociatedDualLinearEquiv c) inferInstance

lemma isInducing_toAssociatedDual (c : C) :
    Topology.IsInducing (d.toAssociatedDualLinearEquiv c) :=
  ⟨rfl⟩

instance instTopologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace ℝ d.AnnihilatorDual) :=
  TopologicalSpace.induced
    (fun z : TotalSpace ℝ d.AnnihilatorDual ↦
      (⟨z.proj, d.toAssociatedDualLinearEquiv z.proj z.2⟩ :
        TotalSpace ℝ (d.qS.AssociatedDualLine d.χ)))
    inferInstance

/-- Homeomorphism between `TotalSpace ℝ d.AnnihilatorDual` and
`TotalSpace ℝ (d.qS.AssociatedDualLine d.χ)`. -/
@[expose]
def totalSpaceHomeomorph :
    TotalSpace ℝ d.AnnihilatorDual ≃ₜ TotalSpace ℝ (d.qS.AssociatedDualLine d.χ) where
  toFun z := ⟨z.proj, d.toAssociatedDualLinearEquiv z.proj z.2⟩
  invFun w := ⟨w.proj, d.dualFiberEquiv w.proj w.2⟩
  left_inv z := TotalSpace.ext rfl (heq_of_eq ((d.dualFiberEquiv z.proj).apply_symm_apply z.2))
  right_inv w := TotalSpace.ext rfl (heq_of_eq ((d.dualFiberEquiv w.proj).symm_apply_apply w.2))
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <|
    continuous_id.congr fun (w : TotalSpace ℝ (d.qS.AssociatedDualLine d.χ)) ↦
      TotalSpace.ext rfl (heq_of_eq ((d.dualFiberEquiv w.proj).symm_apply_apply w.2).symm)

/-- Open partial homeomorphism underlying a transported trivialization of `d.AnnihilatorDual`. -/
@[expose]
def annihilatorDualOpenPartialHomeomorph
    (e : Trivialization ℝ (π ℝ (d.qS.AssociatedDualLine d.χ))) :
    OpenPartialHomeomorph (TotalSpace ℝ d.AnnihilatorDual) (C × ℝ) :=
  (totalSpaceHomeomorph.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph).trans
    (Homeomorph.prodCongr (Homeomorph.refl C)
      (ContinuousLinearEquiv.refl ℝ ℝ).toHomeomorph).toOpenPartialHomeomorph

/-- Transported bundle `Trivialization` of `d.AnnihilatorDual`. -/
@[expose]
def annihilatorDualTrivialization
    (e : Trivialization ℝ (π ℝ (d.qS.AssociatedDualLine d.χ))) :
    Trivialization ℝ (π ℝ d.AnnihilatorDual) where
  toOpenPartialHomeomorph := annihilatorDualOpenPartialHomeomorph e
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := by
    ext z
    simp only [annihilatorDualOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_univ, Set.preimage_univ, and_true, true_and, e.source_eq]
    rfl
  target_eq := by
    ext ⟨b, w⟩
    simp only [annihilatorDualOpenPartialHomeomorph, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_symm,
      Homeomorph.refl_apply, id_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and,
      and_true, e.target_eq, Set.mem_prod]
  proj_toFun z hz := by
    have hz₁ : totalSpaceHomeomorph z ∈ e.source := by
      rw [annihilatorDualOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.trans_source] at hz
      exact hz.1.2
    exact e.proj_toFun (totalSpaceHomeomorph z) hz₁

instance instFiberBundle : FiberBundle ℝ d.AnnihilatorDual where
  totalSpaceMk_isInducing' b := by
    have h1 : IsInducing
        (fun v : d.qS.AssociatedDualLine d.χ b ↦
          (⟨b, v⟩ : TotalSpace ℝ (d.qS.AssociatedDualLine d.χ))) :=
      FiberBundle.totalSpaceMk_isInducing' b
    have hcomp :
        (totalSpaceHomeomorph (d := d) ∘ fun v : d.AnnihilatorDual b ↦
          (⟨b, v⟩ : TotalSpace ℝ d.AnnihilatorDual)) =
        (fun v : d.qS.AssociatedDualLine d.χ b ↦
          (⟨b, v⟩ : TotalSpace ℝ (d.qS.AssociatedDualLine d.χ))) ∘
          d.toAssociatedDualLinearEquiv b := rfl
    exact (totalSpaceHomeomorph.isInducing.of_comp_iff).mp
      (hcomp ▸ h1.comp (isInducing_toAssociatedDual b))
  trivializationAtlas' :=
    {e' | ∃ e ∈ trivializationAtlas ℝ (d.qS.AssociatedDualLine d.χ),
      annihilatorDualTrivialization e = e'}
  trivializationAt' b := annihilatorDualTrivialization
    (trivializationAt ℝ (d.qS.AssociatedDualLine d.χ) b)
  mem_baseSet_trivializationAt' b :=
    mem_baseSet_trivializationAt ℝ (d.qS.AssociatedDualLine d.χ) b
  trivialization_mem_atlas' b :=
    ⟨trivializationAt ℝ (d.qS.AssociatedDualLine d.χ) b,
      trivialization_mem_atlas ℝ (d.qS.AssociatedDualLine d.χ) b, rfl⟩

@[simp] theorem trivializationAt_apply (b₀ b : C) (β : d.AnnihilatorDual b) :
    (trivializationAt ℝ d.AnnihilatorDual b₀ ⟨b, β⟩).2 =
      (((d.qS.associatedDualLineCore d.χ).localTriv
        ((d.qS.associatedDualLineCore d.χ).indexAt b₀))
        ⟨b, (d.dualFiberEquiv b).symm β⟩).2 :=
  rfl

instance instVectorBundle : VectorBundle ℝ ℝ d.AnnihilatorDual :=
  transportVectorBundleOf (d.qS.AssociatedDualLine d.χ) d.AnnihilatorDual
    d.toAssociatedDualLinearEquiv totalSpaceHomeomorph (fun _ ↦ rfl)
    (ContinuousLinearEquiv.refl ℝ ℝ) rfl

instance instContMDiffVectorBundle : ContMDiffVectorBundle ∞ ℝ d.AnnihilatorDual IC :=
  transportContMDiffVectorBundleOf IC
    (d.qS.AssociatedDualLine d.χ) d.AnnihilatorDual
    d.toAssociatedDualLinearEquiv totalSpaceHomeomorph (fun _ ↦ rfl)
    (ContinuousLinearEquiv.refl ℝ ℝ) rfl

end AnnihilatorDual

/-- Smoothness of transporting maps into `TotalSpace ℝ d.AnnihilatorDual` along
`toAssociatedDualLinearEquiv`. -/
theorem contMDiffAt_totalSpace_dualEquiv_symm
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {f : N → TotalSpace ℝ d.AnnihilatorDual} {z₀ : N}
    (hf : ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞ f z₀) :
    ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨(f x).proj, d.toAssociatedDualLinearEquiv (f x).proj (f x).2⟩ :
        TotalSpace ℝ (d.qS.AssociatedDualLine d.χ))) z₀ :=
  ((contMDiff_transportSwapOf IC (d.qS.AssociatedDualLine d.χ) d.AnnihilatorDual
    d.toAssociatedDualLinearEquiv
    AnnihilatorDual.totalSpaceHomeomorph (fun _ ↦ rfl)
    (ContinuousLinearEquiv.refl ℝ ℝ) (fun _ ↦ rfl)).contMDiffAt).comp z₀ hf

/-- Smoothness of transporting maps into `TotalSpace ℝ (d.qS.AssociatedDualLine d.χ)` along
`dualFiberEquiv`. -/
theorem contMDiffAt_totalSpace_dualEquiv
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : N → TotalSpace ℝ (d.qS.AssociatedDualLine d.χ)} {z₀ : N}
    (hg : ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞ g z₀) :
    ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨(g x).proj, d.dualFiberEquiv (g x).proj (g x).2⟩ :
        TotalSpace ℝ d.AnnihilatorDual)) z₀ :=
  ((contMDiff_transportSwap_symmOf IC (d.qS.AssociatedDualLine d.χ) d.AnnihilatorDual
    d.toAssociatedDualLinearEquiv
    AnnihilatorDual.totalSpaceHomeomorph (fun _ ↦ rfl)
    (ContinuousLinearEquiv.refl ℝ ℝ) (fun _ ↦ rfl)).contMDiffAt).comp z₀ hg

/-- **Global smooth dual line bundle equivalence `(q_S.AssociatedDualLine χ) ≅ (𝒟⁰)*`** over
`id_C`. -/
@[expose]
def associatedDualEquivAnnihilatorDual :
    SmoothLineBundleEquiv IC (d.qS.AssociatedDualLine d.χ) IC d.AnnihilatorDual where
  baseDiffeomorph := Diffeomorph.refl IC C ∞
  fiberEquiv := d.dualFiberEquiv
  pullbackSectionEquiv :=
    { toFun := fun sec ↦
        ⟨fun c ↦ (d.dualFiberEquiv c).symm (sec c), fun c₀ ↦
          d.contMDiffAt_totalSpace_dualEquiv_symm (sec.contMDiff c₀)⟩
      invFun := fun h ↦
        ⟨fun c ↦ d.dualFiberEquiv c (h c), fun c₀ ↦
          d.contMDiffAt_totalSpace_dualEquiv (h.contMDiff c₀)⟩
      left_inv := fun sec ↦ ContMDiffSection.ext fun c ↦
        (d.dualFiberEquiv c).apply_symm_apply (sec c)
      right_inv := fun h ↦ ContMDiffSection.ext fun c ↦
        (d.dualFiberEquiv c).symm_apply_apply (h c)
      map_add' := fun s₁ s₂ ↦ ContMDiffSection.ext fun c ↦
        map_add (d.dualFiberEquiv c).symm (s₁ c) (s₂ c)
      map_smul' := fun r s ↦ ContMDiffSection.ext fun c ↦
        (d.dualFiberEquiv c).symm.map_smul r (s c) }
  pullbackSectionEquiv_apply _ _ := rfl

/-- Canonical fiberwise pairing between `(𝒟⁰)*` and `𝒟⁰`, given by literal linear-map evaluation.
-/
@[expose]
def annihilatorDualPairing (c : C) (β : d.AnnihilatorDual c) (v : d.AnnihilatorLine c) : ℝ :=
  β.toLinearMap v

@[simp] theorem annihilatorDualPairing_apply (c : C) (β : d.AnnihilatorDual c)
    (v : d.AnnihilatorLine c) :
    d.annihilatorDualPairing c β v = β.toLinearMap v :=
  rfl

theorem annihilatorDualPairing_dualFiberEquiv (c : C)
    (α : d.qS.AssociatedDualLine d.χ c) (v : d.qS.AssociatedLine d.χ c) :
    d.annihilatorDualPairing c (d.dualFiberEquiv c α) (d.associatedLineFiberEquiv c v) =
      d.qS.associatedDualPairing d.χ c α v := by
  simp [annihilatorDualPairing, dualFiberEquiv]

/-- One-to-one correspondence between smooth sections of `(𝒟⁰)* → C` and `χ`-homogeneous
functions on `S` (`main.tex:1470-1471`). -/
@[expose]
def annihilatorSectionEquivHomogeneous :
    Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ ≃ₗ[ℝ]
      SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) d.χ :=
  d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.trans
    (d.qS.homogeneousFunctionsEquivSections d.χ).symm

/-- Canonical Kirillov bracket `[\cdot,\cdot]_{(\mathcal{D}^o)^*}` on smooth sections of
`(𝒟⁰)* → C` (`main.tex:1472-1475`). -/
def annihilatorKirillovBracket [T2Space S] :
    Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ →ₗ[ℝ]
      Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ →ₗ[ℝ]
        Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ :=
  transportKirillovBracket d.associatedDualEquivAnnihilatorDual
    d.hSymp.isPoissonScalingAction.paperKirillovBracket

theorem isKirillovEquiv_annihilatorKirillovBracket [T2Space S] :
    d.associatedDualEquivAnnihilatorDual.IsKirillovEquiv
      d.hSymp.isPoissonScalingAction.paperKirillovBracket d.annihilatorKirillovBracket :=
  isKirillovEquiv_transportKirillovBracket d.associatedDualEquivAnnihilatorDual
    d.hSymp.isPoissonScalingAction.paperKirillovBracket

/-- `annihilatorKirillovBracket` is a genuine Kirillov bracket on `(𝒟⁰)* → C`
(`main.tex:1472-1475`). -/
theorem isKirillovBracket_annihilatorKirillovBracket [T2Space S] [BoundarylessManifold IM S]
    [T2Space C] [BoundarylessManifold IC C] :
    IsKirillovBracket d.annihilatorKirillovBracket :=
  isKirillovBracket_transportKirillovBracket d.associatedDualEquivAnnihilatorDual
    d.hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket

/-- Characteristic Poisson-bracket identity `H_{[h₁, h₂]_{(𝒟⁰)*}} = {H_{h₁}, H_{h₂}}_S`
(`main.tex:1474`). -/
theorem annihilatorSectionEquivHomogeneous_annihilatorKirillovBracket [T2Space S]
    (h₁ h₂ : Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯) :
    ⇑(d.annihilatorSectionEquivHomogeneous (d.annihilatorKirillovBracket h₁ h₂)).1 =
      d.sig.poissonBracket (d.annihilatorSectionEquivHomogeneous h₁).1
        (d.annihilatorSectionEquivHomogeneous h₂).1 := by
  have heq := (SmoothLineBundleEquiv.isKirillovEquiv_iff _ _ _).mp
    d.isKirillovEquiv_annihilatorKirillovBracket h₁ h₂
  ext x
  simp only [annihilatorSectionEquivHomogeneous, LinearEquiv.trans_apply,
    d.qS.homogeneousFunctionsEquivSections_symm_apply, ← heq,
    d.hSymp.isPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket,
    SmoothTwoForm.symplecticPoissonBracket_apply]

/-- Reduced Hamiltonian section `h_H ∈ Γ((𝒟⁰)*)` induced by `d.H` (`main.tex:1470-1478`). -/
@[expose]
def annihilatorReducedSection : Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ :=
  d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm
    (d.qS.homogeneousToSectionFun d.χ ⟨d.H, d.hSymp.hamiltonian_mem⟩)

/-- `X_H^ω` on `S` is `q_S`-projectable onto the Kirillov symbol of `h_H ∈ Γ((𝒟⁰)*)`
(`main.tex:1477-1478`). -/
theorem mfderiv_proj_hamiltonian_eq_annihilatorSymbol [T2Space S] [BoundarylessManifold IM S]
    [T2Space C] [BoundarylessManifold IC C] (x : S) :
    mfderiv IM IC d.qS.proj x (d.sig.hamiltonianVectorField d.H x) =
      d.isKirillovBracket_annihilatorKirillovBracket.symbolVectorField
        d.annihilatorReducedSection (d.qS.proj x) := by
  rw [d.hSymp.mfderiv_proj_hamiltonianVectorField x]
  have hrel := d.associatedDualEquivAnnihilatorDual.mfderiv_symbolVectorField
    d.hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket
    d.isKirillovBracket_annihilatorKirillovBracket
    d.isKirillovEquiv_annihilatorKirillovBracket
    d.annihilatorReducedSection (d.qS.proj x)
  have hpb : d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv
      d.annihilatorReducedSection =
      d.hSymp.isPoissonScalingAction.reducedSection := by
    rw [annihilatorReducedSection, LinearEquiv.apply_symm_apply,
      d.hSymp.isPoissonScalingAction.reducedSection_def]
  rw [hpb] at hrel
  have hrefl : d.associatedDualEquivAnnihilatorDual.baseDiffeomorph =
      Diffeomorph.refl IC C ∞ := rfl
  rw [hrefl, Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at hrel
  exact hrel

end SlitAndDual

end SymplecticScalingBundleData

end Papers.arxiv_2307_04177
