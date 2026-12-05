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

public import Papers.arxiv_2302_07178.RepCohomology

/-!
# Abelian Extensions of Compatible Pre-Lie Algebras

This module formalizes Section 4.2 of Liu and Chen (`arXiv:2302.07178`), developing the theory
and cohomological classification of abelian extensions of compatible pre-Lie algebras over an
arbitrary commutative ring `R`:

1. **Extensions, abelian extensions, and sections**: `CompatiblePreLieExtension`,
   `CompatiblePreLieAbelianExtension`, `ExtensionSection`, the induced linear retraction
   `ExtensionSection.retract`, and the splitting `R`-linear equivalence
   `ExtensionSection.linearEquiv`.
2. **Induced representation and 2-cocycle**: `ExtensionSection.rho₁`, `ExtensionSection.mu₁`,
   `ExtensionSection.rho₂`, `ExtensionSection.mu₂`, `ExtensionSection.cocycle₁`,
   `ExtensionSection.cocycle₂`, the twisted semidirect product `twistedSemidirectBilin`, its
   compatibility characterization `isCompatiblePreLie_twistedSemidirectBilin_iff`, the induced
   representation and section-independence (`ExtensionSection.isCompatiblePreLieRep`,
   `sectionAction_indep_of_section`), and the 2-cocycle theorem
   (`ExtensionSection.isCompatiblePreLieRepTwoCocycle`).
3. **Classification by `ℋ^2(g; V)`**: `IsomorphicAbelianExtensions`, representation invariance
   under extension isomorphism (`IsomorphicAbelianExtensions.same_representation`), section- and
   isomorphism-invariance of the cohomology class (`sectionCocycle_sub_isTwoCoboundary`,
   `IsomorphicAbelianExtensions.cocycle_sub_isTwoCoboundary`), reconstruction from 2-cocycles
   (`twistedAbelianExtension`, `twistedAbelianExtension_isomorphic_of_sub_isTwoCoboundary`), and
   the classification bijection `abelianExtensionClassificationEquiv`.

## Main declarations

- `Papers.arxiv_2302_07178.CompatiblePreLieExtension`,
  `Papers.arxiv_2302_07178.CompatiblePreLieAbelianExtension`,
  `Papers.arxiv_2302_07178.ExtensionSection`,
  `Papers.arxiv_2302_07178.twistedSemidirectBilin`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_twistedSemidirectBilin_iff`,
  `Papers.arxiv_2302_07178.ExtensionSection.isCompatiblePreLieRep`,
  `Papers.arxiv_2302_07178.sectionAction_indep_of_section`,
  `Papers.arxiv_2302_07178.ExtensionSection.isCompatiblePreLieRepTwoCocycle`,
  `Papers.arxiv_2302_07178.IsomorphicAbelianExtensions`,
  `Papers.arxiv_2302_07178.IsomorphicAbelianExtensions.same_representation`,
  `Papers.arxiv_2302_07178.twistedAbelianExtension`,
  `Papers.arxiv_2302_07178.AbelianExtensionWithRep`,
  `Papers.arxiv_2302_07178.abelianExtensionSetoid`,
  `Papers.arxiv_2302_07178.abelianExtensionClassificationEquiv`.

## Source correspondence

- `main.tex`, Section 4.2 (`lines 937–1133`):
  - Extension and abelian extension (`lines 938–946`): `CompatiblePreLieExtension`,
    `CompatiblePreLieAbelianExtension`.
  - Section (`lines 947–949`): `ExtensionSection`.
  - Cocycle and representation maps (`\eqref{product-1}`–`\eqref{representation-2}`):
    `ExtensionSection.cocycle₁`, `ExtensionSection.cocycle₂`, `ExtensionSection.rho₁`,
    `ExtensionSection.mu₁`, `ExtensionSection.rho₂`, `ExtensionSection.mu₂`.
  - Twisted semidirect product (`\eqref{new-compatible-1}`, `\eqref{new-compatible-2}`):
    `twistedSemidirectBilin`, `isCompatiblePreLie_twistedSemidirectBilin_iff`.
  - Theorem `\ref{thm:representation}` (`lines 967–1017`):
    `ExtensionSection.isCompatiblePreLieRep`, `sectionAction_indep_of_section`.
  - Theorem `\ref{thm:cocycle}` (`lines 1019–1052`):
    `ExtensionSection.isCompatiblePreLieRepTwoCocycle`.
  - Definition `\ref{defi:isomorphic}` (`lines 1054–1059`): `IsomorphicAbelianExtensions`.
  - Lemma on invariant representation (`lines 1061–1077`):
    `IsomorphicAbelianExtensions.same_representation`.
  - Classification theorem (`lines 1081–1132`): `sectionCocycle_sub_isTwoCoboundary`,
    `IsomorphicAbelianExtensions.cocycle_sub_isTwoCoboundary`,
    `twistedAbelianExtension_isomorphic_of_sub_isTwoCoboundary`,
    `abelianExtensionClassificationEquiv`.
-/

public section

namespace Papers.arxiv_2302_07178

/-! ### 1. Extensions, Abelian Extensions, and Sections -/

/-- An extension `0 → V → gHat → g → 0` of a compatible pre-Lie algebra `(g, mul₁, mul₂)` by
`(V, mulV₁, mulV₂)` is a short exact sequence of `R`-linear compatible pre-Lie algebra
homomorphisms. -/
structure CompatiblePreLieExtension {R g gHat V : Type*} [CommRing R]
    [AddCommGroup g] [Module R g] [AddCommGroup gHat] [Module R gHat]
    [AddCommGroup V] [Module R V]
    (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat)
    (mulV₁ mulV₂ : V →ₗ[R] V →ₗ[R] V) where
  /-- Compatible pre-Lie condition on the quotient `(g, mul₁, mul₂)`. -/
  isCompat_base : IsCompatiblePreLie mul₁ mul₂
  /-- Compatible pre-Lie condition on the total algebra `(gHat, mulHat₁, mulHat₂)`. -/
  isCompat_total : IsCompatiblePreLie mulHat₁ mulHat₂
  /-- Compatible pre-Lie condition on the kernel `(V, mulV₁, mulV₂)`. -/
  isCompat_fiber : IsCompatiblePreLie mulV₁ mulV₂
  /-- Injective homomorphism `τ : V →ₗ[R] gHat`. -/
  incl : V →ₗ[R] gHat
  /-- Surjective homomorphism `p : gHat →ₗ[R] g`. -/
  proj : gHat →ₗ[R] g
  /-- `incl` preserves both multiplications. -/
  isHom_incl : IsCompatiblePreLieHom mulV₁ mulV₂ mulHat₁ mulHat₂ incl
  /-- `proj` preserves both multiplications. -/
  isHom_proj : IsCompatiblePreLieHom mulHat₁ mulHat₂ mul₁ mul₂ proj
  /-- Exactness at `V`: `incl` is injective. -/
  injective_incl : Function.Injective incl
  /-- Exactness at `gHat`: `range incl = ker proj`. -/
  exact_mid : LinearMap.range incl = LinearMap.ker proj
  /-- Exactness at `g`: `proj` is surjective. -/
  surjective_proj : Function.Surjective proj

/-- An abelian extension of `(g, mul₁, mul₂)` by `V` is an extension in which `V` carries the
zero compatible pre-Lie structure `(0, 0)`. -/
structure CompatiblePreLieAbelianExtension {R g gHat : Type*} (V : Type*) [CommRing R]
    [AddCommGroup g] [Module R g] [AddCommGroup gHat] [Module R gHat]
    [AddCommGroup V] [Module R V]
    (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat)
    extends CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂
      (0 : V →ₗ[R] V →ₗ[R] V) (0 : V →ₗ[R] V →ₗ[R] V)

/-- A linear section `s : g →ₗ[R] gHat` of a compatible pre-Lie extension satisfying
`proj ∘ s = id`. -/
@[ext]
structure ExtensionSection {R g gHat V : Type*} [CommRing R]
    [AddCommGroup g] [Module R g] [AddCommGroup gHat] [Module R gHat]
    [AddCommGroup V] [Module R V]
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
    {mulV₁ mulV₂ : V →ₗ[R] V →ₗ[R] V}
    (E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂) where
  /-- Underlying `R`-linear map `g →ₗ[R] gHat`. -/
  toLinearMap : g →ₗ[R] gHat
  /-- Splitting property `E.proj ∘ₗ toLinearMap = LinearMap.id`. -/
  proj_comp_self : E.proj.comp toLinearMap = LinearMap.id

section ExtensionBasic
variable {R g gHat V : Type*} [CommRing R]
  [AddCommGroup g] [Module R g] [AddCommGroup gHat] [Module R gHat]
  [AddCommGroup V] [Module R V]
  {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
  {mulHat₁ mulHat₂ : gHat →ₗ[R] gHat →ₗ[R] gHat}
  {mulV₁ mulV₂ : V →ₗ[R] V →ₗ[R] V}

@[simp, grind =]
theorem ExtensionSection.proj_apply
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x : g) : E.proj (s.toLinearMap x) = x :=
  DFunLike.congr_fun s.proj_comp_self x

@[simp]
theorem CompatiblePreLieExtension.proj_incl
    (E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂) (v : V) :
    E.proj (E.incl v) = 0 := by
  have hv : E.incl v ∈ LinearMap.ker E.proj := by
    rw [← E.exact_mid]; exact LinearMap.mem_range_self E.incl v
  exact LinearMap.mem_ker.mp hv

@[simp]
theorem CompatiblePreLieAbelianExtension.mulHat₁_incl_incl
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) (u v : V) :
    mulHat₁ (E.incl u) (E.incl v) = 0 := by
  have h := (isCompatiblePreLieHom_iff.mp E.isHom_incl).1 u v
  simp only [LinearMap.zero_apply, map_zero] at h
  exact h.symm

@[simp]
theorem CompatiblePreLieAbelianExtension.mulHat₂_incl_incl
    (E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂) (u v : V) :
    mulHat₂ (E.incl u) (E.incl v) = 0 := by
  have h := (isCompatiblePreLieHom_iff.mp E.isHom_incl).2 u v
  simp only [LinearMap.zero_apply, map_zero] at h
  exact h.symm

/-- The `R`-linear retraction `gHat →ₗ[R] V` associated to a section `s`, characterized by
`E.incl (s.retract w) = w - s.toLinearMap (E.proj w)`. -/
@[expose] noncomputable def ExtensionSection.retract
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : gHat →ₗ[R] V where
  toFun w :=
    (LinearEquiv.ofInjective E.incl E.injective_incl).symm
      ⟨w - s.toLinearMap (E.proj w), by
        rw [E.exact_mid, LinearMap.mem_ker, map_sub, s.proj_apply, sub_self]⟩
  map_add' w₁ w₂ := by
    rw [← map_add]
    congr 1; ext
    simp only [Submodule.coe_add, map_add, sub_add_sub_comm]
  map_smul' r w := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1; ext
    simp only [SetLike.val_smul, map_smul, smul_sub]

@[simp]
theorem ExtensionSection.incl_retract
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (w : gHat) :
    E.incl (s.retract w) = w - s.toLinearMap (E.proj w) := by
  have h := (LinearEquiv.ofInjective E.incl E.injective_incl).apply_symm_apply
    ⟨w - s.toLinearMap (E.proj w), by
      rw [E.exact_mid, LinearMap.mem_ker, map_sub, s.proj_apply, sub_self]⟩
  exact congrArg Subtype.val h

@[simp]
theorem ExtensionSection.retract_incl
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (v : V) :
    s.retract (E.incl v) = v := by
  apply E.injective_incl
  simp

@[simp]
theorem ExtensionSection.retract_section
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x : g) :
    s.retract (s.toLinearMap x) = 0 := by
  apply E.injective_incl
  simp

/-- Splitting `R`-linear equivalence `(g × V) ≃ₗ[R] gHat` induced by a section `s`. -/
@[expose] noncomputable def ExtensionSection.linearEquiv
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : (g × V) ≃ₗ[R] gHat where
  toFun p := s.toLinearMap p.1 + E.incl p.2
  map_add' p q := by simp [add_add_add_comm]
  map_smul' r p := by simp [smul_add]
  invFun w := (E.proj w, s.retract w)
  left_inv p := by ext <;> simp
  right_inv w := by simp

@[simp]
theorem ExtensionSection.linearEquiv_apply
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (p : g × V) :
    s.linearEquiv p = s.toLinearMap p.1 + E.incl p.2 := rfl

@[simp]
theorem ExtensionSection.linearEquiv_symm_apply
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (w : gHat) :
    s.linearEquiv.symm w = (E.proj w, s.retract w) := rfl

/-! ### 2. Induced Representation, 2-Cocycle, and Twisted Semidirect Product -/

/-- First 2-cochain `θ(x, y) = s(x) ·_{gHat} s(y) - s(x · y)` (`\eqref{product-1}`). -/
noncomputable def ExtensionSection.cocycle₁
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : g →ₗ[R] g →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun x y ↦ s.retract (mulHat₁ (s.toLinearMap x) (s.toLinearMap y) -
      s.toLinearMap (mul₁ x y)))
    (fun x₁ x₂ y ↦ by
      simp only [map_add, LinearMap.add_apply]
      have h : mulHat₁ (s.toLinearMap x₁) (s.toLinearMap y) +
            mulHat₁ (s.toLinearMap x₂) (s.toLinearMap y) -
            (s.toLinearMap (mul₁ x₁ y) + s.toLinearMap (mul₁ x₂ y)) =
          (mulHat₁ (s.toLinearMap x₁) (s.toLinearMap y) - s.toLinearMap (mul₁ x₁ y)) +
            (mulHat₁ (s.toLinearMap x₂) (s.toLinearMap y) - s.toLinearMap (mul₁ x₂ y)) := by
        abel
      rw [h, map_add])
    (fun r x y ↦ by
      simp only [map_smul, LinearMap.smul_apply, ← smul_sub])
    (fun x y₁ y₂ ↦ by
      simp only [map_add]
      have h : mulHat₁ (s.toLinearMap x) (s.toLinearMap y₁) +
            mulHat₁ (s.toLinearMap x) (s.toLinearMap y₂) -
            (s.toLinearMap (mul₁ x y₁) + s.toLinearMap (mul₁ x y₂)) =
          (mulHat₁ (s.toLinearMap x) (s.toLinearMap y₁) - s.toLinearMap (mul₁ x y₁)) +
            (mulHat₁ (s.toLinearMap x) (s.toLinearMap y₂) - s.toLinearMap (mul₁ x y₂)) := by
        abel
      rw [h, map_add])
    (fun r x y ↦ by
      simp only [map_smul, ← smul_sub])

/-- Second 2-cochain `\tilde{θ}(x, y) = s(x) *_{gHat} s(y) - s(x * y)` (`\eqref{product-2}`). -/
noncomputable def ExtensionSection.cocycle₂
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : g →ₗ[R] g →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun x y ↦ s.retract (mulHat₂ (s.toLinearMap x) (s.toLinearMap y) -
      s.toLinearMap (mul₂ x y)))
    (fun x₁ x₂ y ↦ by
      simp only [map_add, LinearMap.add_apply]
      have h : mulHat₂ (s.toLinearMap x₁) (s.toLinearMap y) +
            mulHat₂ (s.toLinearMap x₂) (s.toLinearMap y) -
            (s.toLinearMap (mul₂ x₁ y) + s.toLinearMap (mul₂ x₂ y)) =
          (mulHat₂ (s.toLinearMap x₁) (s.toLinearMap y) - s.toLinearMap (mul₂ x₁ y)) +
            (mulHat₂ (s.toLinearMap x₂) (s.toLinearMap y) - s.toLinearMap (mul₂ x₂ y)) := by
        abel
      rw [h, map_add])
    (fun r x y ↦ by
      simp only [map_smul, LinearMap.smul_apply, ← smul_sub])
    (fun x y₁ y₂ ↦ by
      simp only [map_add]
      have h : mulHat₂ (s.toLinearMap x) (s.toLinearMap y₁) +
            mulHat₂ (s.toLinearMap x) (s.toLinearMap y₂) -
            (s.toLinearMap (mul₂ x y₁) + s.toLinearMap (mul₂ x y₂)) =
          (mulHat₂ (s.toLinearMap x) (s.toLinearMap y₁) - s.toLinearMap (mul₂ x y₁)) +
            (mulHat₂ (s.toLinearMap x) (s.toLinearMap y₂) - s.toLinearMap (mul₂ x y₂)) := by
        abel
      rw [h, map_add])
    (fun r x y ↦ by
      simp only [map_smul, ← smul_sub])

@[simp]
theorem ExtensionSection.incl_cocycle₁
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x y : g) :
    E.incl (s.cocycle₁ x y) =
      mulHat₁ (s.toLinearMap x) (s.toLinearMap y) - s.toLinearMap (mul₁ x y) := by
  simp [ExtensionSection.cocycle₁, (isCompatiblePreLieHom_iff.mp E.isHom_proj).1]

@[simp]
theorem ExtensionSection.incl_cocycle₂
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x y : g) :
    E.incl (s.cocycle₂ x y) =
      mulHat₂ (s.toLinearMap x) (s.toLinearMap y) - s.toLinearMap (mul₂ x y) := by
  simp [ExtensionSection.cocycle₂, (isCompatiblePreLieHom_iff.mp E.isHom_proj).2]

/-- Left action `ρ(x)(u) = s(x) ·_{gHat} u` (`\eqref{representation-1}`). -/
noncomputable def ExtensionSection.rho₁
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : g →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun x u ↦ s.retract (mulHat₁ (s.toLinearMap x) (E.incl u)))
    (fun x₁ x₂ u ↦ by simp) (fun r x u ↦ by simp)
    (fun x u₁ u₂ ↦ by simp) (fun r x u ↦ by simp)

/-- Right action `μ(x)(u) = u ·_{gHat} s(x)` (`\eqref{representation-1}`). -/
noncomputable def ExtensionSection.mu₁
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : g →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun x u ↦ s.retract (mulHat₁ (E.incl u) (s.toLinearMap x)))
    (fun x₁ x₂ u ↦ by simp) (fun r x u ↦ by simp)
    (fun x u₁ u₂ ↦ by simp) (fun r x u ↦ by simp)

/-- Second left action `\tilde{ρ}(x)(u) = s(x) *_{gHat} u` (`\eqref{representation-2}`). -/
noncomputable def ExtensionSection.rho₂
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : g →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun x u ↦ s.retract (mulHat₂ (s.toLinearMap x) (E.incl u)))
    (fun x₁ x₂ u ↦ by simp) (fun r x u ↦ by simp)
    (fun x u₁ u₂ ↦ by simp) (fun r x u ↦ by simp)

/-- Second right action `\tilde{μ}(x)(u) = u *_{gHat} s(x)` (`\eqref{representation-2}`). -/
noncomputable def ExtensionSection.mu₂
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) : g →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun x u ↦ s.retract (mulHat₂ (E.incl u) (s.toLinearMap x)))
    (fun x₁ x₂ u ↦ by simp) (fun r x u ↦ by simp)
    (fun x u₁ u₂ ↦ by simp) (fun r x u ↦ by simp)

@[simp]
theorem ExtensionSection.incl_rho₁
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x : g) (u : V) :
    E.incl (s.rho₁ x u) = mulHat₁ (s.toLinearMap x) (E.incl u) := by
  simp [ExtensionSection.rho₁, (isCompatiblePreLieHom_iff.mp E.isHom_proj).1]

@[simp]
theorem ExtensionSection.incl_mu₁
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x : g) (u : V) :
    E.incl (s.mu₁ x u) = mulHat₁ (E.incl u) (s.toLinearMap x) := by
  simp [ExtensionSection.mu₁, (isCompatiblePreLieHom_iff.mp E.isHom_proj).1]

@[simp]
theorem ExtensionSection.incl_rho₂
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x : g) (u : V) :
    E.incl (s.rho₂ x u) = mulHat₂ (s.toLinearMap x) (E.incl u) := by
  simp [ExtensionSection.rho₂, (isCompatiblePreLieHom_iff.mp E.isHom_proj).2]

@[simp]
theorem ExtensionSection.incl_mu₂
    {E : CompatiblePreLieExtension mul₁ mul₂ mulHat₁ mulHat₂ mulV₁ mulV₂}
    (s : ExtensionSection E) (x : g) (u : V) :
    E.incl (s.mu₂ x u) = mulHat₂ (E.incl u) (s.toLinearMap x) := by
  simp [ExtensionSection.mu₂, (isCompatiblePreLieHom_iff.mp E.isHom_proj).2]

/-- Twisted semidirect product `(x, u) ·_{(θ, ρ, μ)} (y, v) = (x · y, θ(x, y) + ρ(x)v + μ(y)u)`
on `g × V` (`\eqref{new-compatible-1}`, `\eqref{new-compatible-2}`). -/
@[expose] def twistedSemidirectBilin (mul : g →ₗ[R] g →ₗ[R] g)
    (θ : g →ₗ[R] g →ₗ[R] V) (ρ μ : g →ₗ[R] Module.End R V) :
    (g × V) →ₗ[R] (g × V) →ₗ[R] (g × V) :=
  LinearMap.mk₂ R
    (fun p q ↦ (mul p.1 q.1, θ p.1 q.1 + ρ p.1 q.2 + μ q.1 p.2))
    (fun p₁ p₂ q ↦ by ext <;> simp; abel)
    (fun r p q ↦ by ext <;> simp)
    (fun p q₁ q₂ ↦ by ext <;> simp; abel)
    (fun r p q ↦ by ext <;> simp)

@[simp, grind =]
theorem twistedSemidirectBilin_apply (mul : g →ₗ[R] g →ₗ[R] g)
    (θ : g →ₗ[R] g →ₗ[R] V) (ρ μ : g →ₗ[R] Module.End R V) (p q : g × V) :
    twistedSemidirectBilin mul θ ρ μ p q =
      (mul p.1 q.1, θ p.1 q.1 + ρ p.1 q.2 + μ q.1 p.2) := rfl

/-- The section splitting `s.linearEquiv` transports `(mulHat₁, mulHat₂)` on an abelian
extension to the twisted semidirect product on `g × V`. -/
theorem ExtensionSection.isCompatiblePreLieHom_linearEquiv
    {E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    IsCompatiblePreLieHom
      (twistedSemidirectBilin mul₁ s.cocycle₁ s.rho₁ s.mu₁)
      (twistedSemidirectBilin mul₂ s.cocycle₂ s.rho₂ s.mu₂)
      mulHat₁ mulHat₂ s.linearEquiv.toLinearMap := by
  refine isCompatiblePreLieHom_iff.mpr ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩
  · simp only [twistedSemidirectBilin_apply, LinearEquiv.coe_coe,
      ExtensionSection.linearEquiv_apply, map_add, LinearMap.add_apply, s.incl_cocycle₁,
      s.incl_rho₁, s.incl_mu₁, E.mulHat₁_incl_incl]
    abel
  · simp only [twistedSemidirectBilin_apply, LinearEquiv.coe_coe,
      ExtensionSection.linearEquiv_apply, map_add, LinearMap.add_apply, s.incl_cocycle₂,
      s.incl_rho₂, s.incl_mu₂, E.mulHat₂_incl_incl]
    abel

/-- Characterization of when `(twistedSemidirectBilin mul₁ θ₁ ρ μ,
twistedSemidirectBilin mul₂ θ₂ ρ' μ')` is a compatible pre-Lie algebra on `g × V`. -/
theorem isCompatiblePreLie_twistedSemidirectBilin_iff
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} {ρ μ ρ' μ' : g →ₗ[R] Module.End R V}
    {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V} :
    IsCompatiblePreLie (twistedSemidirectBilin mul₁ θ₁ ρ μ)
      (twistedSemidirectBilin mul₂ θ₂ ρ' μ') ↔
      IsCompatiblePreLie mul₁ mul₂ ∧ IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ' ∧
        IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂ := by
  rw [isCompatiblePreLie_iff, isCompatiblePreLie_iff, isCompatiblePreLieRep_iff,
    LinearMap.isLeftSymmetricRep_iff, LinearMap.isLeftSymmetricRep_iff,
    LinearMap.isLeftSymmetric_iff, LinearMap.isLeftSymmetric_iff,
    LinearMap.isLeftSymmetric_iff, LinearMap.isLeftSymmetric_iff,
    isCompatiblePreLieRepTwoCocycle_iff]
  refine ⟨fun ⟨hm₁, hm₂, hcomp⟩ ↦ ⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
    fun ⟨⟨hm₁, hm₂, hcomp⟩, ⟨⟨hr₁, hmu₁⟩, ⟨hr₂, hmu₂⟩, hmix₁, hmix₂⟩, hc₁, hc₂, hc₃⟩ ↦
      ⟨?_, ?_, ?_⟩⟩
  · intro x y z; simpa using congrArg Prod.fst (hm₁ (x, 0) (y, 0) (z, 0))
  · intro x y z; simpa using congrArg Prod.fst (hm₂ (x, 0) (y, 0) (z, 0))
  · intro x y z; simpa using congrArg Prod.fst (hcomp (x, 0) (y, 0) (z, 0))
  · intro x y; ext w
    have h := congrArg Prod.snd (hm₁ (x, 0) (y, 0) (0, w))
    simp only [twistedSemidirectBilin_apply, LinearMap.commBracket_apply, map_sub, map_zero,
      LinearMap.zero_apply, add_zero, zero_add, Prod.snd_sub, LinearMap.sub_apply,
      LinearMap.comp_apply] at h ⊢
    have h' := sub_eq_zero.mpr h
    exact eq_of_sub_eq_zero (by rw [← h']; abel)
  · intro x y; ext v
    have h := congrArg Prod.snd (hm₁ (0, v) (x, 0) (y, 0))
    simp only [twistedSemidirectBilin_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_sub, LinearMap.sub_apply, LinearMap.comp_apply] at h ⊢
    exact h
  · intro x y; ext w
    have h := congrArg Prod.snd (hm₂ (x, 0) (y, 0) (0, w))
    simp only [twistedSemidirectBilin_apply, LinearMap.commBracket_apply, map_sub, map_zero,
      LinearMap.zero_apply, add_zero, zero_add, Prod.snd_sub, LinearMap.sub_apply,
      LinearMap.comp_apply] at h ⊢
    have h' := sub_eq_zero.mpr h
    exact eq_of_sub_eq_zero (by rw [← h']; abel)
  · intro x y; ext v
    have h := congrArg Prod.snd (hm₂ (0, v) (x, 0) (y, 0))
    simp only [twistedSemidirectBilin_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_sub, LinearMap.sub_apply, LinearMap.comp_apply] at h ⊢
    exact h
  · intro x y; ext w
    have h := congrArg Prod.snd (hcomp (x, 0) (y, 0) (0, w))
    simp only [twistedSemidirectBilin_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_add, Prod.snd_sub, Prod.snd_zero, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply] at h ⊢
    exact eq_of_sub_eq_zero (by rw [← h]; abel)
  · intro x y; ext v
    have h := congrArg Prod.snd (hcomp (0, v) (x, 0) (y, 0))
    simp only [twistedSemidirectBilin_apply, map_zero, LinearMap.zero_apply, add_zero,
      zero_add, Prod.snd_add, Prod.snd_sub, Prod.snd_zero, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply] at h ⊢
    apply eq_of_sub_eq_zero; rw [← neg_zero, ← h]; abel
  · intro x y z
    have h := congrArg Prod.snd (hm₁ (x, 0) (y, 0) (z, 0))
    simp only [twistedSemidirectBilin_apply, map_zero, add_zero, Prod.snd_sub] at h
    have h' := sub_eq_zero.mpr h
    rw [← h']; abel
  · intro x y z
    have h := congrArg Prod.snd (hm₂ (x, 0) (y, 0) (z, 0))
    simp only [twistedSemidirectBilin_apply, map_zero, add_zero, Prod.snd_sub] at h
    have h' := sub_eq_zero.mpr h
    rw [← h']; abel
  · intro x y z
    have h := congrArg Prod.snd (hcomp (x, 0) (y, 0) (z, 0))
    simp only [twistedSemidirectBilin_apply, map_zero, add_zero, Prod.snd_add,
      Prod.snd_sub, Prod.snd_zero] at h
    rw [← h]; abel
  · intro p q r
    ext
    · simpa [LinearMap.mulAssociator_apply] using hm₁ p.1 q.1 r.1
    · have h1 := hc₁ p.1 q.1 r.1
      have h2 := DFunLike.congr_fun (hr₁ p.1 q.1) r.2
      have h3 := DFunLike.congr_fun (hmu₁ p.1 r.1) q.2
      have h4 := DFunLike.congr_fun (hmu₁ q.1 r.1) p.2
      simp only [LinearMap.commBracket_apply, map_sub] at h2
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h2 h3 h4
      simp only [twistedSemidirectBilin_apply, map_add, Prod.snd_sub]
      have hcomb := congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 (sub_eq_zero.mpr h2)) (sub_eq_zero.mpr h3))
        (sub_eq_zero.mpr h4)
      rw [add_zero, sub_zero, add_zero] at hcomb
      apply eq_of_sub_eq_zero
      rw [← hcomb]; abel
  · intro p q r
    ext
    · simpa [LinearMap.mulAssociator_apply] using hm₂ p.1 q.1 r.1
    · have h1 := hc₂ p.1 q.1 r.1
      have h2 := DFunLike.congr_fun (hr₂ p.1 q.1) r.2
      have h3 := DFunLike.congr_fun (hmu₂ p.1 r.1) q.2
      have h4 := DFunLike.congr_fun (hmu₂ q.1 r.1) p.2
      simp only [LinearMap.commBracket_apply, map_sub] at h2
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h2 h3 h4
      simp only [twistedSemidirectBilin_apply, map_add, Prod.snd_sub]
      have hcomb := congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 (sub_eq_zero.mpr h2)) (sub_eq_zero.mpr h3))
        (sub_eq_zero.mpr h4)
      rw [add_zero, sub_zero, add_zero] at hcomb
      apply eq_of_sub_eq_zero
      rw [← hcomb]; abel
  · intro p q r
    ext
    · simpa using hcomp p.1 q.1 r.1
    · have h1 := hc₃ p.1 q.1 r.1
      have h2 := DFunLike.congr_fun (hmix₁ p.1 q.1) r.2
      have h3 := DFunLike.congr_fun (hmix₂ p.1 r.1) q.2
      have h4 := DFunLike.congr_fun (hmix₂ q.1 r.1) p.2
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply] at h2 h3 h4
      simp only [twistedSemidirectBilin_apply, map_add, Prod.snd_add, Prod.snd_sub,
        Prod.snd_zero]
      have hcomb := congrArg₂ (· - ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 (sub_eq_zero.mpr h2)) (sub_eq_zero.mpr h3))
        (sub_eq_zero.mpr h4)
      rw [add_zero, add_zero, sub_zero] at hcomb
      rw [← hcomb]; abel

private lemma isCompatiblePreLie_of_equiv {g' : Type*} [AddCommGroup g'] [Module R g']
    {b₁ b₂ : g' →ₗ[R] g' →ₗ[R] g'} (e : g' ≃ₗ[R] gHat)
    (he : IsCompatiblePreLieHom b₁ b₂ mulHat₁ mulHat₂ e.toLinearMap)
    (hHat : IsCompatiblePreLie mulHat₁ mulHat₂) :
    IsCompatiblePreLie b₁ b₂ := by
  have he1 : ∀ u v : g', e (b₁ u v) = mulHat₁ (e u) (e v) := (isCompatiblePreLieHom_iff.mp he).1
  have he2 : ∀ u v : g', e (b₂ u v) = mulHat₂ (e u) (e v) := (isCompatiblePreLieHom_iff.mp he).2
  rw [isCompatiblePreLie_iff] at hHat ⊢
  refine ⟨fun x y z ↦ e.injective ?_, fun x y z ↦ e.injective ?_, fun x y z ↦ e.injective ?_⟩
  · have h := hHat.1 (e x) (e y) (e z)
    simp only [LinearMap.mulAssociator_apply] at h ⊢
    simp only [map_sub, he1]
    exact h
  · have h := hHat.2.1 (e x) (e y) (e z)
    simp only [LinearMap.mulAssociator_apply] at h ⊢
    simp only [map_sub, he2]
    exact h
  · have h := hHat.2.2 (e x) (e y) (e z)
    simp only [map_add, map_sub, map_zero, he1, he2]
    exact h

/-- **Theorem (`\ref{thm:representation}`)**, Part 1: every section `s` of an abelian extension
induces a representation `(V, s.rho₁, s.mu₁, s.rho₂, s.mu₂)` of `(g, mul₁, mul₂)`. -/
theorem ExtensionSection.isCompatiblePreLieRep
    {E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    IsCompatiblePreLieRep mul₁ mul₂ s.rho₁ s.mu₁ s.rho₂ s.mu₂ := by
  have htw := isCompatiblePreLie_of_equiv s.linearEquiv
    s.isCompatiblePreLieHom_linearEquiv E.isCompat_total
  exact (isCompatiblePreLie_twistedSemidirectBilin_iff.mp htw).2.1

/-- **Theorem (`\ref{thm:representation}`)**, Part 2: the induced representation is independent
of the choice of section `s`. -/
theorem sectionAction_indep_of_section
    {E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    (s s' : ExtensionSection E.toCompatiblePreLieExtension) :
    s.rho₁ = s'.rho₁ ∧ s.mu₁ = s'.mu₁ ∧ s.rho₂ = s'.rho₂ ∧ s.mu₂ = s'.mu₂ := by
  have hdiff : ∀ x : g, s.toLinearMap x - s'.toLinearMap x =
      E.incl (s.retract (s.toLinearMap x - s'.toLinearMap x)) := by
    intro x; rw [s.incl_retract]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x u; apply E.injective_incl; apply eq_of_sub_eq_zero
    rw [s.incl_rho₁, s'.incl_rho₁, ← LinearMap.sub_apply, ← map_sub, hdiff x, E.mulHat₁_incl_incl]
  · ext x u; apply E.injective_incl; apply eq_of_sub_eq_zero
    rw [s.incl_mu₁, s'.incl_mu₁, ← map_sub, hdiff x, E.mulHat₁_incl_incl]
  · ext x u; apply E.injective_incl; apply eq_of_sub_eq_zero
    rw [s.incl_rho₂, s'.incl_rho₂, ← LinearMap.sub_apply, ← map_sub, hdiff x, E.mulHat₂_incl_incl]
  · ext x u; apply E.injective_incl; apply eq_of_sub_eq_zero
    rw [s.incl_mu₂, s'.incl_mu₂, ← map_sub, hdiff x, E.mulHat₂_incl_incl]

/-- **Theorem (`\ref{thm:cocycle}`)**: for any section `s` of an abelian extension,
`(s.cocycle₁, s.cocycle₂)` is a `2`-cocycle of `(g, mul₁, mul₂)` with coefficients in
`(V, s.rho₁, s.mu₁, s.rho₂, s.mu₂)`. -/
theorem ExtensionSection.isCompatiblePreLieRepTwoCocycle
    {E : CompatiblePreLieAbelianExtension V mul₁ mul₂ mulHat₁ mulHat₂}
    (s : ExtensionSection E.toCompatiblePreLieExtension) :
    IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ s.rho₁ s.mu₁ s.rho₂ s.mu₂
      s.cocycle₁ s.cocycle₂ := by
  have htw := isCompatiblePreLie_of_equiv s.linearEquiv
    s.isCompatiblePreLieHom_linearEquiv E.isCompat_total
  exact (isCompatiblePreLie_twistedSemidirectBilin_iff.mp htw).2.2


end ExtensionBasic

end Papers.arxiv_2302_07178
