module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07178.AbelianExtension
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Classification of Abelian Extensions of Compatible Pre-Lie Algebras

This module formalizes the second half of Section 4.2 of Liu and Chen (`arXiv:2302.07178`),
establishing invariance of representations and cohomology classes under extension isomorphism and
constructing the classification bijection between isomorphism classes of abelian extensions and
`ℋ^2(g; V)`.

## Main declarations

- `Papers.arxiv_2302_07178.IsomorphicAbelianExtensions`,
  `Papers.arxiv_2302_07178.IsomorphicAbelianExtensions.same_representation`,
  `Papers.arxiv_2302_07178.sectionCocycle_sub_isTwoCoboundary`,
  `Papers.arxiv_2302_07178.IsomorphicAbelianExtensions.cocycle_sub_isTwoCoboundary`,
  `Papers.arxiv_2302_07178.twistedAbelianExtension`,
  `Papers.arxiv_2302_07178.twistedAbelianExtension_isomorphic_of_sub_isTwoCoboundary`,
  `Papers.arxiv_2302_07178.AbelianExtensionWithRep`,
  `Papers.arxiv_2302_07178.abelianExtensionSetoid`,
  `Papers.arxiv_2302_07178.abelianExtensionClassificationEquiv`,
  `Papers.arxiv_2302_07178.CompatiblePreLieExtension.exists_section`,
  `Papers.arxiv_2302_07178.CompatiblePreLieAbelianExtension.rho₁`,
  `Papers.arxiv_2302_07178.IsomorphicAbelianExtensions.same_representation_canonical`,
  `Papers.arxiv_2302_07178.AbelianExtensionOfFieldWithRep`,
  `Papers.arxiv_2302_07178.abelianExtensionOfFieldSetoid`,
  `Papers.arxiv_2302_07178.abelianExtensionOfFieldClassificationEquiv`.

## Source correspondence

- `main.tex`, Section 4.2 (`lines 1054–1133`):
  - Definition `\ref{defi:isomorphic}` (`lines 1054–1059`): `IsomorphicAbelianExtensions`.
  - Lemma on invariant representation (`lines 1061–1077`):
    `IsomorphicAbelianExtensions.same_representation`,
    `IsomorphicAbelianExtensions.same_representation_canonical`.
  - Classification theorem (`lines 1081–1132`): `sectionCocycle_sub_isTwoCoboundary`,
    `IsomorphicAbelianExtensions.cocycle_sub_isTwoCoboundary`,
    `twistedAbelianExtension_isomorphic_of_sub_isTwoCoboundary`,
    `abelianExtensionClassificationEquiv`, `abelianExtensionOfFieldClassificationEquiv`.
-/

public section

namespace Papers.arxiv_2302_07178

open scoped Papers.arxiv_2302_07178

section ExtensionClassification
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V]
  {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}


/-- Two abelian extensions `E₁` on `gHat₁` and `E₂` on `gHat₂` of `(g, mul₁, mul₂)` by `V` are
isomorphic (`\ref{defi:isomorphic}`) if there is a compatible pre-Lie isomorphism
`ζ : gHat₁ ≃ₗ[R] gHat₂` commuting with the inclusions from `V` and projections to `g`. -/
structure IsomorphicAbelianExtensions {gHat₁ gHat₂ : Type*}
    [AddCommGroup gHat₁] [Module R gHat₁] [AddCommGroup gHat₂] [Module R gHat₂]
    {mulHat₁ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₂ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₁' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {mulHat₂' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    (E₁ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂)
    (E₂ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁' mulHat₂') : Prop where
  exists_equiv : ∃ ζ : gHat₁ ≃ₗ[R] gHat₂,
    IsCompatiblePreLieHom mulHat₁ mulHat₂ mulHat₁' mulHat₂' ζ.toLinearMap ∧
    ζ.toLinearMap.comp E₁.incl = E₂.incl ∧
    E₂.proj.comp ζ.toLinearMap = E₁.proj

/-- Pull back a section `s₂` of `E₂` along an isomorphism `ζ : E₁ ≃ E₂`. -/
def ExtensionSection.compSymmOfIso {gHat₁ gHat₂ : Type*}
    [AddCommGroup gHat₁] [Module R gHat₁] [AddCommGroup gHat₂] [Module R gHat₂]
    {mulHat₁ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₂ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₁' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {mulHat₂' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {E₁ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    {E₂ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁' mulHat₂'}
    (ζ : gHat₁ ≃ₗ[R] gHat₂)
    (hproj : E₂.proj.comp ζ.toLinearMap = E₁.proj)
    (s₂ : ExtensionSection E₂.toCompatiblePreLieExtension) :
    ExtensionSection E₁.toCompatiblePreLieExtension where
  toLinearMap := ζ.symm.toLinearMap.comp s₂.toLinearMap
  proj_comp_self := by
    ext x
    have hp := DFunLike.congr_fun hproj (ζ.symm (s₂.toLinearMap x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      s₂.proj_apply, LinearMap.id_apply] at hp ⊢
    exact hp.symm

/-- **Lemma (`main.tex:1061–1077`)**: isomorphic abelian extensions induce the same
representation of `(g, mul₁, mul₂)` on `V`. -/
theorem IsomorphicAbelianExtensions.same_representation {gHat₁ gHat₂ : Type*}
    [AddCommGroup gHat₁] [Module R gHat₁] [AddCommGroup gHat₂] [Module R gHat₂]
    {mulHat₁ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₂ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₁' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {mulHat₂' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {E₁ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    {E₂ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁' mulHat₂'}
    (hiso : IsomorphicAbelianExtensions E₁ E₂)
    (s₁ : ExtensionSection E₁.toCompatiblePreLieExtension)
    (s₂ : ExtensionSection E₂.toCompatiblePreLieExtension) :
    s₁.rho₁ = s₂.rho₁ ∧ s₁.mu₁ = s₂.mu₁ ∧ s₁.rho₂ = s₂.rho₂ ∧ s₁.mu₂ = s₂.mu₂ := by
  obtain ⟨ζ, hhom, hincl, hproj⟩ := hiso.exists_equiv
  have hhom₁ : ∀ a b : gHat₁, ζ (mulHat₁ a b) = mulHat₁' (ζ a) (ζ b) :=
    (isCompatiblePreLieHom_iff.mp hhom).1
  have hhom₂ : ∀ a b : gHat₁, ζ (mulHat₂ a b) = mulHat₂' (ζ a) (ζ b) :=
    (isCompatiblePreLieHom_iff.mp hhom).2
  let s₁' := s₂.compSymmOfIso ζ hproj
  obtain ⟨hr₁, hmu₁, hr₂, hmu₂⟩ := sectionAction_indep_of_section s₁ s₁'
  have hincl_v : ∀ v : V, ζ (E₁.incl v) = E₂.incl v := fun v ↦
    DFunLike.congr_fun hincl v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr₁]; ext x u; apply E₂.injective_incl
    rw [← hincl_v, s₁'.incl_rho₁, hhom₁, hincl_v, s₂.incl_rho₁]
    simp [s₁', ExtensionSection.compSymmOfIso]
  · rw [hmu₁]; ext x u; apply E₂.injective_incl
    rw [← hincl_v, s₁'.incl_mu₁, hhom₁, hincl_v, s₂.incl_mu₁]
    simp [s₁', ExtensionSection.compSymmOfIso]
  · rw [hr₂]; ext x u; apply E₂.injective_incl
    rw [← hincl_v, s₁'.incl_rho₂, hhom₂, hincl_v, s₂.incl_rho₂]
    simp [s₁', ExtensionSection.compSymmOfIso]
  · rw [hmu₂]; ext x u; apply E₂.injective_incl
    rw [← hincl_v, s₁'.incl_mu₂, hhom₂, hincl_v, s₂.incl_mu₂]
    simp [s₁', ExtensionSection.compSymmOfIso]

/-- Changing the section of an abelian extension shifts the induced 2-cocycle `(θ₁, θ₂)` by a
2-coboundary. -/
theorem sectionCocycle_sub_isTwoCoboundary {gHat : Type*} [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    {E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    (s s' : ExtensionSection E.toCompatiblePreLieExtension) :
    IsCompatiblePreLieRepTwoCoboundary mul₁ mul₂ s.rho₁ s.mu₁ s.rho₂ s.mu₂
      (s.cocycle₁ - s'.cocycle₁) (s.cocycle₂ - s'.cocycle₂) := by
  let φ : g →ₗ[R] V := s.retract.comp (s.toLinearMap - s'.toLinearMap)
  have hφ : ∀ x : g, E.incl (φ x) = s.toLinearMap x - s'.toLinearMap x := by
    intro x; simp [φ]
  rw [isCompatiblePreLieRepTwoCoboundary_iff]
  refine ⟨φ, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · apply E.injective_incl
    have h0 : mulHat₁ (s.toLinearMap x - s'.toLinearMap x)
        (s.toLinearMap y - s'.toLinearMap y) = 0 := by
      rw [← hφ x, ← hφ y, E.mulHat₁_incl_incl]
    have hsub :
        E.incl ((s.cocycle₁ - s'.cocycle₁) x y) -
          E.incl (s.rho₁ x (φ y) + s.mu₁ y (φ x) - φ (mul₁ x y)) =
        -mulHat₁ (s.toLinearMap x - s'.toLinearMap x)
          (s.toLinearMap y - s'.toLinearMap y) := by
      simp only [LinearMap.sub_apply, map_sub, s.incl_cocycle₁, s'.incl_cocycle₁, map_add,
        s.incl_rho₁, s.incl_mu₁, hφ]
      abel
    apply eq_of_sub_eq_zero
    rw [hsub, h0, neg_zero]
  · apply E.injective_incl
    have h0 : mulHat₂ (s.toLinearMap x - s'.toLinearMap x)
        (s.toLinearMap y - s'.toLinearMap y) = 0 := by
      rw [← hφ x, ← hφ y, E.mulHat₂_incl_incl]
    have hsub :
        E.incl ((s.cocycle₂ - s'.cocycle₂) x y) -
          E.incl (s.rho₂ x (φ y) + s.mu₂ y (φ x) - φ (mul₂ x y)) =
        -mulHat₂ (s.toLinearMap x - s'.toLinearMap x)
          (s.toLinearMap y - s'.toLinearMap y) := by
      simp only [LinearMap.sub_apply, map_sub, s.incl_cocycle₂, s'.incl_cocycle₂, map_add,
        s.incl_rho₂, s.incl_mu₂, hφ]
      abel
    apply eq_of_sub_eq_zero
    rw [hsub, h0, neg_zero]

/-- Push forward a section `s₁` of `E₁` along an isomorphism `ζ : E₁ ≃ E₂`. -/
def ExtensionSection.mapOfIso {gHat₁ gHat₂ : Type*}
    [AddCommGroup gHat₁] [Module R gHat₁] [AddCommGroup gHat₂] [Module R gHat₂]
    {mulHat₁ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₂ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₁' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {mulHat₂' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {E₁ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    {E₂ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁' mulHat₂'}
    (ζ : gHat₁ ≃ₗ[R] gHat₂)
    (hproj : E₂.proj.comp ζ.toLinearMap = E₁.proj)
    (s₁ : ExtensionSection E₁.toCompatiblePreLieExtension) :
    ExtensionSection E₂.toCompatiblePreLieExtension where
  toLinearMap := ζ.toLinearMap.comp s₁.toLinearMap
  proj_comp_self := by
    ext x
    have hp := DFunLike.congr_fun hproj (s₁.toLinearMap x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, s₁.proj_apply,
      LinearMap.id_apply] at hp ⊢
    exact hp

/-- Isomorphic abelian extensions yield cohomologous 2-cocycles for any choice of sections. -/
theorem IsomorphicAbelianExtensions.cocycle_sub_isTwoCoboundary {gHat₁ gHat₂ : Type*}
    [AddCommGroup gHat₁] [Module R gHat₁] [AddCommGroup gHat₂] [Module R gHat₂]
    {mulHat₁ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₂ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₁' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {mulHat₂' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {E₁ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    {E₂ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁' mulHat₂'}
    (hiso : IsomorphicAbelianExtensions E₁ E₂)
    (s₁ : ExtensionSection E₁.toCompatiblePreLieExtension)
    (s₂ : ExtensionSection E₂.toCompatiblePreLieExtension) :
    IsCompatiblePreLieRepTwoCoboundary mul₁ mul₂ s₁.rho₁ s₁.mu₁ s₁.rho₂ s₁.mu₂
      (s₁.cocycle₁ - s₂.cocycle₁) (s₁.cocycle₂ - s₂.cocycle₂) := by
  obtain ⟨ζ, hhom, hincl, hproj⟩ := hiso.exists_equiv
  have hhom₁ : ∀ a b : gHat₁, ζ (mulHat₁ a b) = mulHat₁' (ζ a) (ζ b) :=
    (isCompatiblePreLieHom_iff.mp hhom).1
  have hhom₂ : ∀ a b : gHat₁, ζ (mulHat₂ a b) = mulHat₂' (ζ a) (ζ b) :=
    (isCompatiblePreLieHom_iff.mp hhom).2
  let s₂' := s₁.mapOfIso ζ hproj
  have hincl_v : ∀ v : V, ζ (E₁.incl v) = E₂.incl v := fun v ↦
    DFunLike.congr_fun hincl v
  have hc₁ : s₂'.cocycle₁ = s₁.cocycle₁ := by
    ext x y; apply E₂.injective_incl
    rw [s₂'.incl_cocycle₁, ← hincl_v, s₁.incl_cocycle₁, map_sub, hhom₁]
    rfl
  have hc₂ : s₂'.cocycle₂ = s₁.cocycle₂ := by
    ext x y; apply E₂.injective_incl
    rw [s₂'.incl_cocycle₂, ← hincl_v, s₁.incl_cocycle₂, map_sub, hhom₂]
    rfl
  obtain ⟨hr₁, hmu₁, hr₂, hmu₂⟩ := hiso.same_representation s₁ s₂'
  rw [hr₁, hmu₁, hr₂, hmu₂, ← hc₁, ← hc₂]
  exact sectionCocycle_sub_isTwoCoboundary s₂' s₂

/-- Abelian extension `0 → V → g × V → g → 0` associated to a 2-cocycle `(θ₁, θ₂)` with
respect to a representation `(ρ, μ, ρ', μ')`. -/
def twistedAbelianExtension {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂) :
    CompatiblePreLieAbelianExtension V mul₁ mul₂
      (twistedSemidirectBilin mul₁ θ₁ ρ μ) (twistedSemidirectBilin mul₂ θ₂ ρ' μ') where
  isCompat_base := h
  isCompat_total := isCompatiblePreLie_twistedSemidirectBilin_iff.mpr ⟨h, hrep, hcoc⟩
  isCompat_fiber := isCompatiblePreLie_zero_left_iff.mpr (by simp [LinearMap.isLeftSymmetric_iff])
  incl := LinearMap.inr R g V
  proj := LinearMap.fst R g V
  isHom_incl := isCompatiblePreLieHom_iff.mpr
    ⟨fun u v ↦ by ext <;> simp, fun u v ↦ by ext <;> simp⟩
  isHom_proj := isCompatiblePreLieHom_iff.mpr ⟨fun p q ↦ rfl, fun p q ↦ rfl⟩
  injective_incl := LinearMap.inr_injective
  exact_mid := by
    ext ⟨x, v⟩
    simp only [LinearMap.mem_range, LinearMap.inr_apply, Prod.mk.injEq, exists_eq_right,
      LinearMap.mem_ker, LinearMap.fst_apply]
    exact eq_comm
  surjective_proj x := ⟨(x, 0), rfl⟩

/-- Canonical section `x ↦ (x, 0)` of `twistedAbelianExtension`. -/
def twistedCanonicalSection {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂) :
    ExtensionSection (twistedAbelianExtension h hrep hcoc).toCompatiblePreLieExtension where
  toLinearMap := LinearMap.inl R g V
  proj_comp_self := by ext x; rfl

@[simp]
theorem twistedCanonicalSection_actions {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂) :
    (twistedCanonicalSection h hrep hcoc).rho₁ = ρ ∧
    (twistedCanonicalSection h hrep hcoc).mu₁ = μ ∧
    (twistedCanonicalSection h hrep hcoc).rho₂ = ρ' ∧
    (twistedCanonicalSection h hrep hcoc).mu₂ = μ' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x u; apply (twistedAbelianExtension h hrep hcoc).injective_incl
    rw [(twistedCanonicalSection h hrep hcoc).incl_rho₁]
    ext <;> simp [twistedAbelianExtension, twistedCanonicalSection]
  · ext x u; apply (twistedAbelianExtension h hrep hcoc).injective_incl
    rw [(twistedCanonicalSection h hrep hcoc).incl_mu₁]
    ext <;> simp [twistedAbelianExtension, twistedCanonicalSection]
  · ext x u; apply (twistedAbelianExtension h hrep hcoc).injective_incl
    rw [(twistedCanonicalSection h hrep hcoc).incl_rho₂]
    ext <;> simp [twistedAbelianExtension, twistedCanonicalSection]
  · ext x u; apply (twistedAbelianExtension h hrep hcoc).injective_incl
    rw [(twistedCanonicalSection h hrep hcoc).incl_mu₂]
    ext <;> simp [twistedAbelianExtension, twistedCanonicalSection]

@[simp]
theorem twistedCanonicalSection_cocycles {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂) :
    (twistedCanonicalSection h hrep hcoc).cocycle₁ = θ₁ ∧
    (twistedCanonicalSection h hrep hcoc).cocycle₂ = θ₂ := by
  refine ⟨?_, ?_⟩
  · ext x y; apply (twistedAbelianExtension h hrep hcoc).injective_incl
    rw [(twistedCanonicalSection h hrep hcoc).incl_cocycle₁]
    ext <;> simp [twistedAbelianExtension, twistedCanonicalSection]
  · ext x y; apply (twistedAbelianExtension h hrep hcoc).injective_incl
    rw [(twistedCanonicalSection h hrep hcoc).incl_cocycle₂]
    ext <;> simp [twistedAbelianExtension, twistedCanonicalSection]

/-- Cohomologous 2-cocycles `(θ₁, θ₂)` and `(θ₁', θ₂')` define isomorphic abelian extensions
via `ζ(x, u) = (x, u + φ(x))`. -/
theorem twistedAbelianExtension_isomorphic_of_sub_isTwoCoboundary
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {ρ μ ρ' μ' : g →ₗ[R] Module.End R V}
    {θ₁ θ₂ θ₁' θ₂' : g →ₗ[R] g →ₗ[R] V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂)
    (hcoc' : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁' θ₂')
    (hcob : IsCompatiblePreLieRepTwoCoboundary mul₁ mul₂ ρ μ ρ' μ'
      (θ₁ - θ₁') (θ₂ - θ₂')) :
    IsomorphicAbelianExtensions
      (twistedAbelianExtension h hrep hcoc) (twistedAbelianExtension h hrep hcoc') := by
  rw [isCompatiblePreLieRepTwoCoboundary_iff] at hcob
  obtain ⟨φ, hφ₁, hφ₂⟩ := hcob
  refine ⟨⟨{
    toFun := fun p ↦ (p.1, p.2 + φ p.1)
    map_add' := fun p q ↦ by ext <;> simp; abel
    map_smul' := fun r p ↦ by ext <;> simp
    invFun := fun p ↦ (p.1, p.2 - φ p.1)
    left_inv := fun p ↦ by ext <;> simp
    right_inv := fun p ↦ by ext <;> simp }, ?_, ?_, ?_⟩⟩
  · refine isCompatiblePreLieHom_iff.mpr ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩
    · ext
      · rfl
      · have h1 := hφ₁ p.1 q.1
        simp only [LinearMap.sub_apply] at h1
        simp only [twistedSemidirectBilin_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
        have hdiff :
            (θ₁ p.1 q.1 + ρ p.1 q.2 + μ q.1 p.2 + φ (mul₁ p.1 q.1)) -
              (θ₁' p.1 q.1 + (ρ p.1 q.2 + ρ p.1 (φ q.1)) +
                (μ q.1 p.2 + μ q.1 (φ p.1))) =
            (θ₁ p.1 q.1 - θ₁' p.1 q.1) -
              (ρ p.1 (φ q.1) + μ q.1 (φ p.1) - φ (mul₁ p.1 q.1)) := by abel
        apply eq_of_sub_eq_zero
        rw [hdiff, h1, sub_self]
    · ext
      · rfl
      · have h2 := hφ₂ p.1 q.1
        simp only [LinearMap.sub_apply] at h2
        simp only [twistedSemidirectBilin_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
        have hdiff :
            (θ₂ p.1 q.1 + ρ' p.1 q.2 + μ' q.1 p.2 + φ (mul₂ p.1 q.1)) -
              (θ₂' p.1 q.1 + (ρ' p.1 q.2 + ρ' p.1 (φ q.1)) +
                (μ' q.1 p.2 + μ' q.1 (φ p.1))) =
            (θ₂ p.1 q.1 - θ₂' p.1 q.1) -
              (ρ' p.1 (φ q.1) + μ' q.1 (φ p.1) - φ (mul₂ p.1 q.1)) := by abel
        apply eq_of_sub_eq_zero
        rw [hdiff, h2, sub_self]
  · ext v <;> simp [twistedAbelianExtension]
  · exact LinearMap.ext fun p ↦ rfl

/-- Any abelian extension `E` with a section `s` is isomorphic to the twisted abelian extension
built from `(s.cocycle₁, s.cocycle₂)`. -/
theorem ExtensionSection.isomorphic_twistedAbelianExtension {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat] {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    {E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    IsomorphicAbelianExtensions
      (twistedAbelianExtension E.isCompat_base s.isCompatiblePreLieRep
        s.isCompatiblePreLieRepTwoCocycle) E :=
  ⟨⟨s.linearEquiv, s.isCompatiblePreLieHom_linearEquiv,
    LinearMap.ext fun v ↦ by simp [twistedAbelianExtension],
    LinearMap.ext fun p ↦ by simp [twistedAbelianExtension]⟩⟩

end ExtensionClassification

section Classification
universe u_R u_g u_V
variable {R : Type u_R} {g : Type u_g} {V : Type u_V}
  [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup V] [Module R V]

/-- An abelian extension of `(g, mul₁, mul₂)` by `V` inducing the fixed representation
`(ρ, μ, ρ', μ')`, carried on an `R`-module in `Type (max u_g u_V)`. -/
structure AbelianExtensionWithRep (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) where
  /-- Underlying `R`-module of the extension algebra. -/
  carrier : Type (max u_g u_V)
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `R`-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- First multiplication on `carrier`. -/
  mulHat₁ : carrier →ₗ[R] carrier →ₗ[R] carrier
  /-- Second multiplication on `carrier`. -/
  mulHat₂ : carrier →ₗ[R] carrier →ₗ[R] carrier
  /-- Abelian extension data. -/
  ext : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂
  /-- Chosen linear section (for general commutative rings `R`; see
  `AbelianExtensionOfFieldWithRep` for the section-free formulation over a field). -/
  sec : ExtensionSection ext.toCompatiblePreLieExtension
  /-- The extension induces the prescribed representation `(ρ, μ, ρ', μ')`. -/
  action_eq :
    sec.rho₁ = ρ ∧ sec.mu₁ = μ ∧ sec.rho₂ = ρ' ∧ sec.mu₂ = μ'

scoped[Papers.arxiv_2302_07178] attribute [instance] AbelianExtensionWithRep.addCommGroup
  AbelianExtensionWithRep.module

/-- Isomorphism equivalence relation on `AbelianExtensionWithRep mul₁ mul₂ ρ μ ρ' μ'`. -/
def abelianExtensionSetoid (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) :
    Setoid (AbelianExtensionWithRep mul₁ mul₂ ρ μ ρ' μ') where
  r E₁ E₂ := IsomorphicAbelianExtensions E₁.ext E₂.ext
  iseqv := {
    refl := fun E ↦ ⟨⟨LinearEquiv.refl R E.carrier,
      isCompatiblePreLieHom_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, rfl, rfl⟩⟩
    symm := fun {E₁ E₂} ⟨⟨ζ, hhom, hincl, hproj⟩⟩ ↦ by
      have h1 : ∀ a b : _, ζ (E₁.mulHat₁ a b) = E₂.mulHat₁ (ζ a) (ζ b) :=
        (isCompatiblePreLieHom_iff.mp hhom).1
      have h2 : ∀ a b : _, ζ (E₁.mulHat₂ a b) = E₂.mulHat₂ (ζ a) (ζ b) :=
        (isCompatiblePreLieHom_iff.mp hhom).2
      exact ⟨⟨ζ.symm, isCompatiblePreLieHom_iff.mpr
        ⟨fun x y ↦ ζ.injective (by simp [h1]),
         fun x y ↦ ζ.injective (by simp [h2])⟩,
        LinearMap.ext fun v ↦ ζ.injective (by
          simpa using (DFunLike.congr_fun hincl v).symm),
        LinearMap.ext fun w ↦ by
          simpa using (DFunLike.congr_fun hproj (ζ.symm w)).symm⟩⟩
    trans := fun {E₁ E₂ E₃} ⟨⟨ζ₁, hhom₁, hincl₁, hproj₁⟩⟩ ⟨⟨ζ₂, hhom₂, hincl₂, hproj₂⟩⟩ ↦ by
      have h1₁ : ∀ a b : _, ζ₁ (E₁.mulHat₁ a b) = E₂.mulHat₁ (ζ₁ a) (ζ₁ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₁).1
      have h1₂ : ∀ a b : _, ζ₁ (E₁.mulHat₂ a b) = E₂.mulHat₂ (ζ₁ a) (ζ₁ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₁).2
      have h2₁ : ∀ a b : _, ζ₂ (E₂.mulHat₁ a b) = E₃.mulHat₁ (ζ₂ a) (ζ₂ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₂).1
      have h2₂ : ∀ a b : _, ζ₂ (E₂.mulHat₂ a b) = E₃.mulHat₂ (ζ₂ a) (ζ₂ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₂).2
      exact ⟨⟨ζ₁.trans ζ₂, isCompatiblePreLieHom_iff.mpr
        ⟨fun x y ↦ by simp [h1₁, h2₁],
         fun x y ↦ by simp [h1₂, h2₂]⟩,
        LinearMap.ext fun v ↦ by
          have hv₁ := DFunLike.congr_fun hincl₁ v
          have hv₂ := DFunLike.congr_fun hincl₂ v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hv₁ hv₂
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
          rw [hv₁, hv₂],
        LinearMap.ext fun w ↦ by
          have hw₁ := DFunLike.congr_fun hproj₁ w
          have hw₂ := DFunLike.congr_fun hproj₂ (ζ₁ w)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw₁ hw₂
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
          rw [hw₂, hw₁]⟩⟩ }

private lemma update_fin1_zero (a : g) :
    Function.update (![0] : Fin 1 → g) 0 a = ![a] := by
  ext i; fin_cases i; simp

private def cochainOneToBilin (P : PreLie.PreLieCochain R g V 1) : g →ₗ[R] g →ₗ[R] V :=
  LinearMap.mk₂ R (fun x z ↦ P.apply ![x] z)
    (fun x₁ x₂ z ↦ by
      have h := P.apply_update_add ![0] 0 x₁ x₂ z
      rwa [update_fin1_zero, update_fin1_zero, update_fin1_zero] at h)
    (fun r x z ↦ by
      have h := P.apply_update_smul ![0] 0 r x z
      rwa [update_fin1_zero, update_fin1_zero] at h)
    (fun x z₁ z₂ ↦ P.apply_add_right ![x] z₁ z₂)
    (fun r x z ↦ P.apply_smul_right ![x] r z)

private lemma cochainOneToBilin_ofBilin (θ : g →ₗ[R] g →ₗ[R] V) :
    cochainOneToBilin (PreLie.PreLieCochain.ofBilin θ) = θ := by
  ext x z; rfl

private lemma ofBilin_cochainOneToBilin (P : PreLie.PreLieCochain R g V 1) :
    PreLie.PreLieCochain.ofBilin (cochainOneToBilin P) = P := by
  ext xs z
  have heq : xs = ![xs 0] := by ext j; fin_cases j; rfl
  rw [heq]; rfl

private def cocycleToCohomology {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V}
    (hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂) :
    CompatPreLieRepCohomology mul₁ mul₂ ρ μ ρ' μ' 1 :=
  Submodule.Quotient.mk
    ⟨![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂],
      (isCompatiblePreLieRepTwoCocycle_iff_mem_ker mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂).mp hcoc⟩

private lemma cocycleToCohomology_eq_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ θ₁' θ₂' : g →ₗ[R] g →ₗ[R] V}
    (hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂)
    (hcoc' : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁' θ₂') :
    cocycleToCohomology hcoc = cocycleToCohomology hcoc' ↔
      IsCompatiblePreLieRepTwoCoboundary mul₁ mul₂ ρ μ ρ' μ' (θ₁ - θ₁') (θ₂ - θ₂') := by
  rw [cocycleToCohomology, cocycleToCohomology, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.coe_subtype, AddSubgroupClass.coe_sub, compatPreLieRepCoboundarySubmodule_succ,
    isCompatiblePreLieRepTwoCoboundary_iff_mem_range]
  have hvec :
      ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂] -
        ![PreLie.PreLieCochain.ofBilin θ₁', PreLie.PreLieCochain.ofBilin θ₂'] =
      ![PreLie.PreLieCochain.ofBilin (θ₁ - θ₁'),
        PreLie.PreLieCochain.ofBilin (θ₂ - θ₂')] := by
    ext i xs z; fin_cases i <;> simp
  rw [hvec]

private noncomputable def extRepToCohomology {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V}
    (E : AbelianExtensionWithRep mul₁ mul₂ ρ μ ρ' μ') :
    CompatPreLieRepCohomology mul₁ mul₂ ρ μ ρ' μ' 1 :=
  cocycleToCohomology (by
    have hcoc := E.sec.isCompatiblePreLieRepTwoCocycle
    obtain ⟨hr₁, hmu₁, hr₂, hmu₂⟩ := E.action_eq
    rwa [hr₁, hmu₁, hr₂, hmu₂] at hcoc)

private def cocycleRepToExt {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ')
    (z : LinearMap.ker (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1)) :
    AbelianExtensionWithRep mul₁ mul₂ ρ μ ρ' μ' :=
  let θ₁ := cochainOneToBilin (z.1 0)
  let θ₂ := cochainOneToBilin (z.1 1)
  have hof : z.1 = ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂] := by
    ext i xs z₀
    fin_cases i <;> simp [θ₁, θ₂, ofBilin_cochainOneToBilin]
  have hcoc : IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂ :=
    (isCompatiblePreLieRepTwoCocycle_iff_mem_ker mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂).mpr
      (hof ▸ z.2)
  { carrier := g × V
    mulHat₁ := twistedSemidirectBilin mul₁ θ₁ ρ μ
    mulHat₂ := twistedSemidirectBilin mul₂ θ₂ ρ' μ'
    ext := twistedAbelianExtension h hrep hcoc
    sec := twistedCanonicalSection h hrep hcoc
    action_eq := twistedCanonicalSection_actions h hrep hcoc }

/-- **Classification Theorem (`main.tex:1081–1132`)**: isomorphism classes of abelian
extensions of a compatible pre-Lie algebra `(g, mul₁, mul₂)` by `(V, ρ, μ, ρ', μ')` are in
explicit bijection with the second cohomology group `ℋ^2(g; V)`. -/
noncomputable def abelianExtensionClassificationEquiv {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    Quotient (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ') ≃
      CompatPreLieRepCohomology mul₁ mul₂ ρ μ ρ' μ' 1 where
  toFun := Quotient.lift extRepToCohomology (fun E₁ E₂ hiso ↦ by
    dsimp only [extRepToCohomology]
    rw [cocycleToCohomology_eq_iff]
    have hcob := hiso.cocycle_sub_isTwoCoboundary E₁.sec E₂.sec
    obtain ⟨hr₁, hmu₁, hr₂, hmu₂⟩ := E₁.action_eq
    rwa [hr₁, hmu₁, hr₂, hmu₂] at hcob)
  invFun := Quotient.lift (s := Submodule.quotientRel _)
    (fun z ↦ Quotient.mk (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ') (cocycleRepToExt h hrep z))
    (fun z₁ z₂ hrel ↦ by
      have hrel' : (⟦z₁⟧ : CompatPreLieRepCohomology mul₁ mul₂ ρ μ ρ' μ' 1) = ⟦z₂⟧ :=
        Quotient.sound hrel
      change Submodule.Quotient.mk z₁ = Submodule.Quotient.mk z₂ at hrel'
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
        AddSubgroupClass.coe_sub, compatPreLieRepCoboundarySubmodule_succ] at hrel'
      apply Quotient.sound
      dsimp only [cocycleRepToExt]
      set θ₁ := cochainOneToBilin (z₁.1 0)
      set θ₂ := cochainOneToBilin (z₁.1 1)
      set θ₁' := cochainOneToBilin (z₂.1 0)
      set θ₂' := cochainOneToBilin (z₂.1 1)
      have hof₁ : z₁.1 = ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂] := by
        ext i xs z₀
        fin_cases i <;> simp [θ₁, θ₂, ofBilin_cochainOneToBilin]
      have hof₂ : z₂.1 = ![PreLie.PreLieCochain.ofBilin θ₁', PreLie.PreLieCochain.ofBilin θ₂'] := by
        ext i xs z₀
        fin_cases i <;> simp [θ₁', θ₂', ofBilin_cochainOneToBilin]
      have hsub : z₁.1 - z₂.1 =
          ![PreLie.PreLieCochain.ofBilin (θ₁ - θ₁'), PreLie.PreLieCochain.ofBilin (θ₂ - θ₂')] := by
        rw [hof₁, hof₂]; ext i xs z₀; fin_cases i <;> simp
      rw [hsub, ← isCompatiblePreLieRepTwoCoboundary_iff_mem_range] at hrel'
      exact twistedAbelianExtension_isomorphic_of_sub_isTwoCoboundary h hrep
        ((isCompatiblePreLieRepTwoCocycle_iff_mem_ker mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂).mpr (hof₁ ▸ z₁.2))
        ((isCompatiblePreLieRepTwoCocycle_iff_mem_ker mul₁ mul₂ ρ μ ρ' μ' θ₁' θ₂').mpr
          (hof₂ ▸ z₂.2))
        hrel')
  left_inv q := Quotient.inductionOn q fun E ↦ by
    dsimp only [Quotient.lift_mk, extRepToCohomology, cocycleToCohomology]
    have hlift : ∀ (x : LinearMap.ker (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1))
        (hf : ∀ a b, ((compatPreLieRepCoboundarySubmodule mul₁ mul₂ ρ μ ρ' μ' 1).comap
          (LinearMap.ker (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1)).subtype).quotientRel
            a b →
          Quotient.mk (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ') (cocycleRepToExt h hrep a) =
          Quotient.mk (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ') (cocycleRepToExt h hrep b)),
        Quotient.lift (s := Submodule.quotientRel _)
          (fun z ↦ Quotient.mk (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ')
            (cocycleRepToExt h hrep z))
          hf (Submodule.Quotient.mk x) =
        Quotient.mk (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ') (cocycleRepToExt h hrep x) :=
      fun _ _ ↦ rfl
    rw [hlift]
    apply Quotient.sound
    obtain ⟨hr₁, hmu₁, hr₂, hmu₂⟩ := E.action_eq
    have hE := E.sec.isomorphic_twistedAbelianExtension
    obtain ⟨ζ, hhom, hincl, hproj⟩ := hE.exists_equiv
    dsimp only [cocycleRepToExt]
    refine ⟨⟨ζ, isCompatiblePreLieHom_iff.mpr ⟨?_, ?_⟩, hincl, hproj⟩⟩
    · dsimp only
      intro a b
      have h1 := (isCompatiblePreLieHom_iff.mp hhom).1 a b
      rw [hr₁, hmu₁] at h1
      have harg :
          twistedSemidirectBilin mul₁
              (cochainOneToBilin (![PreLie.PreLieCochain.ofBilin E.sec.cocycle₁,
                PreLie.PreLieCochain.ofBilin E.sec.cocycle₂] 0)) ρ μ a b =
            twistedSemidirectBilin mul₁ E.sec.cocycle₁ ρ μ a b := by
        simp [cochainOneToBilin_ofBilin]
      exact (congrArg ζ harg).trans h1
    · dsimp only
      intro a b
      have h2 := (isCompatiblePreLieHom_iff.mp hhom).2 a b
      rw [hr₂, hmu₂] at h2
      have harg :
          twistedSemidirectBilin mul₂
              (cochainOneToBilin (![PreLie.PreLieCochain.ofBilin E.sec.cocycle₁,
                PreLie.PreLieCochain.ofBilin E.sec.cocycle₂] 1)) ρ' μ' a b =
            twistedSemidirectBilin mul₂ E.sec.cocycle₂ ρ' μ' a b := by
        simp [cochainOneToBilin_ofBilin]
      exact (congrArg ζ harg).trans h2
  right_inv c := Quotient.inductionOn c fun z ↦ by
    rw [Quotient.lift_mk, Quotient.lift_mk, extRepToCohomology, cocycleToCohomology,
      show (⟦z⟧ : CompatPreLieRepCohomology mul₁ mul₂ ρ μ ρ' μ' 1) =
        Submodule.Quotient.mk z from rfl,
      Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
        AddSubgroupClass.coe_sub, compatPreLieRepCoboundarySubmodule_succ, Submodule.coe_mk]
    have hcoc1 : (cocycleRepToExt h hrep z).sec.cocycle₁ = cochainOneToBilin (z.1 0) :=
      (twistedCanonicalSection_cocycles h hrep _).1
    have hcoc2 : (cocycleRepToExt h hrep z).sec.cocycle₂ = cochainOneToBilin (z.1 1) :=
      (twistedCanonicalSection_cocycles h hrep _).2
    rw [hcoc1, hcoc2]
    have hof : ![PreLie.PreLieCochain.ofBilin (cochainOneToBilin (z.1 0)),
        PreLie.PreLieCochain.ofBilin (cochainOneToBilin (z.1 1))] - z.1 = 0 := by
      ext i xs z₀
      fin_cases i <;> simp [ofBilin_cochainOneToBilin]
    rw [hof]
    exact Submodule.zero_mem _

end Classification

section ProjectiveAndField

section Projective
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g] [Module.Projective R g]
  [AddCommGroup V] [Module R V] {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}

/-- Any compatible pre-Lie extension whose quotient `g` is a projective `R`-module admits a
linear section. -/
theorem CompatiblePreLieExtension.exists_section {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat} {mulV₁ mulV₂ : V →ₗ[R] V →ₗ[R] V}
    (E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂) :
    Nonempty (ExtensionSection E) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective E.proj
    (LinearMap.range_eq_top.mpr E.surjective_proj)
  exact ⟨⟨s, hs⟩⟩

private noncomputable def CompatiblePreLieAbelianExtension.someSection {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) :
    ExtensionSection E.toCompatiblePreLieExtension :=
  Classical.choice E.toCompatiblePreLieExtension.exists_section

/-- Canonical section-free left action `ρ₁` induced on `V` by an abelian extension over a
projective `R`-module `g`. -/
noncomputable def CompatiblePreLieAbelianExtension.rho₁ {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) :
    g →ₗ[R] Module.End R V :=
  E.someSection.rho₁

/-- Canonical section-free right action `μ₁` induced on `V` by an abelian extension over a
projective `R`-module `g`. -/
noncomputable def CompatiblePreLieAbelianExtension.mu₁ {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) :
    g →ₗ[R] Module.End R V :=
  E.someSection.mu₁

/-- Canonical section-free second left action `ρ₂` induced on `V` by an abelian extension over a
projective `R`-module `g`. -/
noncomputable def CompatiblePreLieAbelianExtension.rho₂ {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) :
    g →ₗ[R] Module.End R V :=
  E.someSection.rho₂

/-- Canonical section-free second right action `μ₂` induced on `V` by an abelian extension over a
projective `R`-module `g`. -/
noncomputable def CompatiblePreLieAbelianExtension.mu₂ {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) :
    g →ₗ[R] Module.End R V :=
  E.someSection.mu₂

theorem CompatiblePreLieAbelianExtension.rho₁_eq_section {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂)
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    E.rho₁ = s.rho₁ :=
  (sectionAction_indep_of_section E.someSection s).1

theorem CompatiblePreLieAbelianExtension.mu₁_eq_section {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂)
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    E.mu₁ = s.mu₁ :=
  (sectionAction_indep_of_section E.someSection s).2.1

theorem CompatiblePreLieAbelianExtension.rho₂_eq_section {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂)
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    E.rho₂ = s.rho₂ :=
  (sectionAction_indep_of_section E.someSection s).2.2.1

theorem CompatiblePreLieAbelianExtension.mu₂_eq_section {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂)
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    E.mu₂ = s.mu₂ :=
  (sectionAction_indep_of_section E.someSection s).2.2.2

/-- **Theorem (`\ref{thm:representation}`, section-free)**: an abelian extension onto a projective
`R`-module `g` canonically induces a representation `(V, E.rho₁, E.mu₁, E.rho₂, E.mu₂)`. -/
theorem CompatiblePreLieAbelianExtension.isCompatiblePreLieRep {gHat : Type*}
    [AddCommGroup gHat] [Module R gHat]
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) :
    IsCompatiblePreLieRep mul₁ mul₂ E.rho₁ E.mu₁ E.rho₂ E.mu₂ :=
  E.someSection.isCompatiblePreLieRep

/-- **Lemma (`main.tex:1061–1077`, section-free)**: isomorphic abelian extensions onto a
projective `R`-module `g` induce the same canonical representation. -/
theorem IsomorphicAbelianExtensions.same_representation_canonical {gHat₁ gHat₂ : Type*}
    [AddCommGroup gHat₁] [Module R gHat₁] [AddCommGroup gHat₂] [Module R gHat₂]
    {mulHat₁ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₂ : gHat₁ →ₗ[R] gHat₁ →ₗ[R] gHat₁}
    {mulHat₁' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {mulHat₂' : gHat₂ →ₗ[R] gHat₂ →ₗ[R] gHat₂}
    {E₁ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    {E₂ : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁' mulHat₂'}
    (hiso : IsomorphicAbelianExtensions E₁ E₂) :
    E₁.rho₁ = E₂.rho₁ ∧ E₁.mu₁ = E₂.mu₁ ∧ E₁.rho₂ = E₂.rho₂ ∧ E₁.mu₂ = E₂.mu₂ :=
  hiso.same_representation E₁.someSection E₂.someSection

end Projective

section FieldClassification
universe u_K u_g u_V
variable {𝕂 : Type u_K} {g : Type u_g} {V : Type u_V}
  [Field 𝕂] [AddCommGroup g] [Module 𝕂 g] [AddCommGroup V] [Module 𝕂 V]

/-- Section-free abelian extension of a compatible pre-Lie algebra `(g, mul₁, mul₂)` over a
field `𝕂` by `V`, inducing the prescribed representation `(ρ, μ, ρ', μ')`. -/
structure AbelianExtensionOfFieldWithRep (mul₁ mul₂ : g →ₗ[𝕂] g →ₗ[𝕂] g)
    (ρ μ ρ' μ' : g →ₗ[𝕂] Module.End 𝕂 V) where
  /-- Underlying `𝕂`-vector space of the extension algebra. -/
  carrier : Type (max u_g u_V)
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `𝕂`-vector space structure on `carrier`. -/
  [module : Module 𝕂 carrier]
  /-- First multiplication on `carrier`. -/
  mulHat₁ : carrier →ₗ[𝕂] carrier →ₗ[𝕂] carrier
  /-- Second multiplication on `carrier`. -/
  mulHat₂ : carrier →ₗ[𝕂] carrier →ₗ[𝕂] carrier
  /-- Abelian extension data (a linear section exists automatically over `𝕂`). -/
  ext : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂
  /-- The canonical induced representation equals `(ρ, μ, ρ', μ')`. -/
  action_eq :
    ext.rho₁ = ρ ∧ ext.mu₁ = μ ∧ ext.rho₂ = ρ' ∧ ext.mu₂ = μ'

scoped[Papers.arxiv_2302_07178] attribute [instance]
  AbelianExtensionOfFieldWithRep.addCommGroup AbelianExtensionOfFieldWithRep.module

/-- Isomorphism equivalence relation on `AbelianExtensionOfFieldWithRep mul₁ mul₂ ρ μ ρ' μ'`. -/
def abelianExtensionOfFieldSetoid (mul₁ mul₂ : g →ₗ[𝕂] g →ₗ[𝕂] g)
    (ρ μ ρ' μ' : g →ₗ[𝕂] Module.End 𝕂 V) :
    Setoid (AbelianExtensionOfFieldWithRep mul₁ mul₂ ρ μ ρ' μ') where
  r E₁ E₂ := IsomorphicAbelianExtensions E₁.ext E₂.ext
  iseqv := {
    refl := fun E ↦ ⟨⟨LinearEquiv.refl 𝕂 E.carrier,
      isCompatiblePreLieHom_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, rfl, rfl⟩⟩
    symm := fun {E₁ E₂} ⟨⟨ζ, hhom, hincl, hproj⟩⟩ ↦ by
      have h1 : ∀ a b : _, ζ (E₁.mulHat₁ a b) = E₂.mulHat₁ (ζ a) (ζ b) :=
        (isCompatiblePreLieHom_iff.mp hhom).1
      have h2 : ∀ a b : _, ζ (E₁.mulHat₂ a b) = E₂.mulHat₂ (ζ a) (ζ b) :=
        (isCompatiblePreLieHom_iff.mp hhom).2
      exact ⟨⟨ζ.symm, isCompatiblePreLieHom_iff.mpr
        ⟨fun x y ↦ ζ.injective (by simp [h1]),
         fun x y ↦ ζ.injective (by simp [h2])⟩,
        LinearMap.ext fun v ↦ ζ.injective (by
          simpa using (DFunLike.congr_fun hincl v).symm),
        LinearMap.ext fun w ↦ by
          simpa using (DFunLike.congr_fun hproj (ζ.symm w)).symm⟩⟩
    trans := fun {E₁ E₂ E₃} ⟨⟨ζ₁, hhom₁, hincl₁, hproj₁⟩⟩ ⟨⟨ζ₂, hhom₂, hincl₂, hproj₂⟩⟩ ↦ by
      have h1₁ : ∀ a b : _, ζ₁ (E₁.mulHat₁ a b) = E₂.mulHat₁ (ζ₁ a) (ζ₁ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₁).1
      have h1₂ : ∀ a b : _, ζ₁ (E₁.mulHat₂ a b) = E₂.mulHat₂ (ζ₁ a) (ζ₁ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₁).2
      have h2₁ : ∀ a b : _, ζ₂ (E₂.mulHat₁ a b) = E₃.mulHat₁ (ζ₂ a) (ζ₂ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₂).1
      have h2₂ : ∀ a b : _, ζ₂ (E₂.mulHat₂ a b) = E₃.mulHat₂ (ζ₂ a) (ζ₂ b) :=
        (isCompatiblePreLieHom_iff.mp hhom₂).2
      exact ⟨⟨ζ₁.trans ζ₂, isCompatiblePreLieHom_iff.mpr
        ⟨fun x y ↦ by simp [h1₁, h2₁],
         fun x y ↦ by simp [h1₂, h2₂]⟩,
        LinearMap.ext fun v ↦ by
          have hv₁ := DFunLike.congr_fun hincl₁ v
          have hv₂ := DFunLike.congr_fun hincl₂ v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hv₁ hv₂
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
          rw [hv₁, hv₂],
        LinearMap.ext fun w ↦ by
          have hw₁ := DFunLike.congr_fun hproj₁ w
          have hw₂ := DFunLike.congr_fun hproj₂ (ζ₁ w)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw₁ hw₂
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
          rw [hw₂, hw₁]⟩⟩ }

private noncomputable def fieldExtensionQuotientEquiv {mul₁ mul₂ : g →ₗ[𝕂] g →ₗ[𝕂] g}
    (ρ μ ρ' μ' : g →ₗ[𝕂] Module.End 𝕂 V) :
    Quotient (abelianExtensionOfFieldSetoid mul₁ mul₂ ρ μ ρ' μ') ≃
      Quotient (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ') where
  toFun := Quotient.lift
    (fun E ↦
      let s := Classical.choice E.ext.toCompatiblePreLieExtension.exists_section
      Quotient.mk (abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ')
        { carrier := E.carrier
          mulHat₁ := E.mulHat₁
          mulHat₂ := E.mulHat₂
          ext := E.ext
          sec := s
          action_eq := by
            obtain ⟨h1, h2, h3, h4⟩ := E.action_eq
            rw [← E.ext.rho₁_eq_section s, ← E.ext.mu₁_eq_section s,
              ← E.ext.rho₂_eq_section s, ← E.ext.mu₂_eq_section s]
            exact ⟨h1, h2, h3, h4⟩ })
    (fun _ _ hiso ↦ Quotient.sound hiso)
  invFun := Quotient.lift
    (fun E ↦ Quotient.mk (abelianExtensionOfFieldSetoid mul₁ mul₂ ρ μ ρ' μ')
      { carrier := E.carrier
        mulHat₁ := E.mulHat₁
        mulHat₂ := E.mulHat₂
        ext := E.ext
        action_eq := by
          obtain ⟨h1, h2, h3, h4⟩ := E.action_eq
          rw [E.ext.rho₁_eq_section E.sec, E.ext.mu₁_eq_section E.sec,
            E.ext.rho₂_eq_section E.sec, E.ext.mu₂_eq_section E.sec]
          exact ⟨h1, h2, h3, h4⟩ })
    (fun _ _ hiso ↦ Quotient.sound hiso)
  left_inv q := Quotient.inductionOn q fun E ↦
    Quotient.sound ((abelianExtensionOfFieldSetoid mul₁ mul₂ ρ μ ρ' μ').iseqv.refl E)
  right_inv q := Quotient.inductionOn q fun E ↦
    Quotient.sound ((abelianExtensionSetoid mul₁ mul₂ ρ μ ρ' μ').iseqv.refl E)

/-- **Classification Theorem (`main.tex:1081–1132`, section-free over a field `𝕂`)**:
isomorphism classes of section-free abelian extensions of `(g, mul₁, mul₂)` over `𝕂` by
`(V, ρ, μ, ρ', μ')` are in bijection with the second cohomology group `ℋ^2(g; V)`. -/
noncomputable def abelianExtensionOfFieldClassificationEquiv {mul₁ mul₂ : g →ₗ[𝕂] g →ₗ[𝕂] g}
    {ρ μ ρ' μ' : g →ₗ[𝕂] Module.End 𝕂 V}
    (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') :
    Quotient (abelianExtensionOfFieldSetoid mul₁ mul₂ ρ μ ρ' μ') ≃
      CompatPreLieRepCohomology mul₁ mul₂ ρ μ ρ' μ' 1 :=
  (fieldExtensionQuotientEquiv ρ μ ρ' μ').trans (abelianExtensionClassificationEquiv h hrep)

end FieldClassification

end ProjectiveAndField

end Papers.arxiv_2302_07178
