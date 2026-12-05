module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupCohomology.DirectProductSchur
public import PaperLib.GroupTheory.GroupCohomology.StemCentralTransgression
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.FiniteAbelian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Two
import TauCeti.RingTheory.Semisimple.HomDimension
import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Preliminaries and Abelian Direct-Product Setup (`arXiv:2311.11049`, §§1–3)

This module formalizes the foundational definitions, preliminary theorems, and abelian
`p`-group direct-product framework of Sumana Hatui, *On Projective representations of direct product
of groups* (`arXiv:2311.11049`):

1. **Preliminaries (§§1–2)**:
   - Genuine counterexample to the literal multiplication-order typo in Section 1 (`line 141`),
     confirming the left-cocycle convention `ρ g₁ (ρ g₂ v) = (α g₁ g₂ : ℂ) • ρ (g₁ * g₂) v`.
   - Hochschild–Serre transgression exact sequence for central extensions `N ≤ G' ∩ Z(G)`
     (`hochschildSerre_transgression_exact`, `hochschildSerre_transgression_section`).
   - Direct-product Schur multiplier decomposition (`schurMultiplier_directProduct_equiv`) and
     bilinear `2`-cocycles (`IsBilinearCocycle`).
   - `α`-regular elements (`isAlphaRegular_iff`), `α`-central type (`IsAlphaCentralType`), and
     its characterization via `SimpleSubmoduleClasses` and `skewPairingRadical`.
   - Projective Mackey irreducibility criterion (`mackey_irreducibility_criterion`) together with
     a counterexample when `1 ∉ T` (`mackey_criterion_counterexample_without_one_mem`).
2. **Abelian `p`-group direct product setup (§3)**:
   - Canonical carriers `G₁ p r`, `G₂ p s`, and `AbelianPProd p r s`, primitive `p`-th root of
     unity `xi p = exp (2πi/p)`, character homomorphism `zmodUnitHom p`, explicit bilinear
     cocycle `bilinearCocycleOfMatrix p hr C`, and skew-symmetric matrix `skewBlockMatrix C`.

## Main declarations

* `Papers.arxiv_2311_11049.isProjectiveRep_erratum1_counterexample`,
  `Papers.arxiv_2311_11049.hochschildSerre_transgression_exact`,
  `Papers.arxiv_2311_11049.schurMultiplier_directProduct_equiv`,
  `Papers.arxiv_2311_11049.schurMultiplier_directProduct_equiv_symm_cohomologyClass`,
  `Papers.arxiv_2311_11049.IsBilinearCocycle`,
  `Papers.arxiv_2311_11049.IsAlphaCentralType`,
  `Papers.arxiv_2311_11049.conjProjectiveRep_formula`,
  `Papers.arxiv_2311_11049.indProjectiveRep_matrix_entry`,
  `Papers.arxiv_2311_11049.mackey_irreducibility_criterion`,
  `Papers.arxiv_2311_11049.mackey_criterion_counterexample_without_one_mem`.
* `Papers.arxiv_2311_11049.G₁`, `Papers.arxiv_2311_11049.G₂`,
  `Papers.arxiv_2311_11049.AbelianPProd`, `Papers.arxiv_2311_11049.xi`,
  `Papers.arxiv_2311_11049.zmodUnitHom`, `Papers.arxiv_2311_11049.bilinearPairingOfMatrix`,
  `Papers.arxiv_2311_11049.bilinearCocycleOfMatrix`, `Papers.arxiv_2311_11049.skewBlockMatrix`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 1 (`lines 136–161`): projective representation convention, `\eqref{Schur}`, bilinear
    cocycle definition.
  - Section 2 (`lines 196–290`): `\eqref{Hochschild}`, `\eqref{bilinearcocycle}`, Definition of
    `α`-regular element, Definition of `α`-central type, and Theorem `\label{Mackey}`.
  - Section 3 (`lines 319–408`): `\eqref{elementaryabelian}`, `ξ = e^{2πi/p}`, `\eqref{bilinea}`,
    and skew-block matrix `A_α`.

## Formalization Notes

* Line 141 writes `ρ(gh) = α(g,h) ρ(g) ρ(h)`, whereas lines 271, 277, 480, 511–537, 583–595,
  809–818, and 1320–1332 use `ρ(g) ρ(h) = α(g,h) ρ(gh)`; formalized in
  `isProjectiveRep_erratum1_counterexample`.
* Line 273 says `ρ^{(g)}` is an `α`-representation of `G` (for `H ≤ G`, it is an
  `α|_{H×H}`-representation of `H`), and Theorem `\ref{Mackey}` (line 289) implicitly assumes
  `1 ∈ T`, shown necessary by `mackey_criterion_counterexample_without_one_mem`.
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology
open scoped TensorProduct

/-! ### 1. Section 1–2 Preliminaries -/

section HochschildSerreAndSchur

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- **Hochschild–Serre transgression exact sequence** (`\eqref{Hochschild}`, lines 205–207):
for a central subgroup `N ≤ Z(G)` contained in `G'`, the transgression map `Hom(N, ℂˣ) → H²(G/N,
ℂˣ)` is injective with image equal to the kernel of inflation `H²(G/N, ℂˣ) → H²(G, ℂˣ)`. -/
theorem hochschildSerre_transgression_exact
    (G : Type) [Group G] (N : Subgroup G) [N.Normal]
    (hcent : N ≤ Subgroup.center G) (hstem : N ≤ commutator G) :
    let _ : MulDistribMulAction (G ⧸ N) ℂˣ := trivialMulDistribMulAction (G ⧸ N) ℂˣ
    let infMap : H2 (Rep.ofMulDistribMulAction (G ⧸ N) ℂˣ) →ₗ[ℤ]
        H2 (Rep.ofMulDistribMulAction G ℂˣ) :=
      (groupCohomology.map (QuotientGroup.mk' N)
        (Rep.resOfMulDistribMulActionHom (QuotientGroup.mk' N) fun _ _ ↦ rfl) 2).hom
    let traMap := centralTransgression (G := G) (N := N) (M := ℂˣ)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent
    Function.Injective traMap ∧ LinearMap.range traMap = LinearMap.ker infMap :=
  ⟨centralTransgression_injective_of_le_commutator (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent hstem,
    range_centralTransgression_eq_ker_inf (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent⟩

/-- **Explicit section formula for transgression** (line 210): for any section `μ` of
`G → G ⧸ N` with `μ 1 = 1`, `tra(χ)` is represented by the factor set `(q₁, q₂) ↦
χ (μ(q₁) μ(q₂) μ(q₁ q₂)⁻¹)`. -/
theorem hochschildSerre_transgression_section
    (G : Type) [Group G] (N : Subgroup G) [N.Normal]
    (hcent : N ≤ Subgroup.center G) (μ : (G ⧸ N) → G)
    (hμ1 : μ 1 = 1) (hμ : ∀ q : G ⧸ N, (μ q : G ⧸ N) = q) (χ : N →* ℂˣ) :
    let _ : MulDistribMulAction (G ⧸ N) ℂˣ := trivialMulDistribMulAction (G ⧸ N) ℂˣ
    let _ := centralSubgroupCommGroup hcent
    let χ' : N →*[G ⧸ N] ℂˣ :=
      { toFun := χ
        map_one' := χ.map_one
        map_mul' := χ.map_mul
        map_smul' := fun _ _ ↦ rfl }
    centralTransgression (G := G) (N := N) (M := ℂˣ)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent (Additive.ofMul χ) =
      FactorSet.cohomologyClass
        (FactorSet.map (quotientSectionFactorSet hcent μ hμ1 hμ) χ') :=
  centralTransgression_apply_section (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcent μ hμ1 hμ χ

/-- **Direct-product Schur multiplier decomposition** (`\eqref{Schur}`, lines 151–153, 221–227):
`H²(G₁ × G₂, ℂˣ) ≃+ H²(G₁, ℂˣ) × H²(G₂, ℂˣ) × Hom(G₁ᵃᵇ ⊗ G₂ᵃᵇ, ℂˣ)`. -/
noncomputable def schurMultiplier_directProduct_equiv
    (G₁ G₂ : Type) [Group G₁] [Group G₂] :
    schurMultiplier ℂ (G₁ × G₂) ≃+
      schurMultiplier ℂ G₁ × schurMultiplier ℂ G₂ ×
        (Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive ℂˣ)
          :=
  h2ProdTensorAddEquiv (G₁ := G₁) (G₂ := G₂) (M := ℂˣ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Definitional unfolding of `schurMultiplier_directProduct_equiv`. -/
theorem schurMultiplier_directProduct_equiv_def
    (G₁ G₂ : Type) [Group G₁] [Group G₂] :
    schurMultiplier_directProduct_equiv G₁ G₂ =
      h2ProdTensorAddEquiv (G₁ := G₁) (G₂ := G₂) (M := ℂˣ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) := by
  rfl

/-- Pointwise evaluation of `schurMultiplier_directProduct_equiv`. -/
@[simp] theorem schurMultiplier_directProduct_equiv_apply
    (G₁ G₂ : Type) [Group G₁] [Group G₂] (c : schurMultiplier ℂ (G₁ × G₂)) :
    schurMultiplier_directProduct_equiv G₁ G₂ c =
      h2ProdTensorAddEquiv (G₁ := G₁) (G₂ := G₂) (M := ℂˣ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) c := by
  rfl

/-- Explicit `2`-cocycle formula for the inverse Schur multiplier isomorphism `ψ`
(`Proj_Abelian.tex`, line 226): `ψ([α₁], [α₂], f)` is represented by
`(g₁, g₂), (g₁', g₂') ↦ α₁(g₁, g₁') * α₂(g₂, g₂') * f(g₁' G₁' ⊗ g₂ G₂')`. -/
theorem schurMultiplier_directProduct_equiv_symm_cohomologyClass
    (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (α₁ : FactorSet G₁ ℂˣ) (α₂ : FactorSet G₂ ℂˣ)
    (f : Additive (Group.Abelianization G₁) ⊗[ℤ] Additive (Group.Abelianization G₂) →+ Additive ℂˣ)
      :
    (schurMultiplier_directProduct_equiv G₁ G₂).symm
        (α₁.cohomologyClass, α₂.cohomologyClass, f) =
      FactorSet.cohomologyClass
        (α₁.comap (MonoidHom.fst G₁ G₂) (fun _ _ ↦ rfl) *
          α₂.comap (MonoidHom.snd G₁ G₂) (fun _ _ ↦ rfl) *
          FactorSet.bilinearFactorSet (fun _ _ ↦ rfl)
            (Additive.toMul ((bilinearTensorAddEquiv G₁ G₂ ℂˣ).symm f))) ∧
      ∀ g₁ g₁' : G₁, ∀ g₂ g₂' : G₂,
        (α₁.comap (MonoidHom.fst G₁ G₂) (fun _ _ ↦ rfl) *
            α₂.comap (MonoidHom.snd G₁ G₂) (fun _ _ ↦ rfl) *
            FactorSet.bilinearFactorSet (fun _ _ ↦ rfl)
              (Additive.toMul ((bilinearTensorAddEquiv G₁ G₂ ℂˣ).symm f)))
          ((g₁, g₂), (g₁', g₂')) =
          α₁ (g₁, g₁') * α₂ (g₂, g₂') *
            Additive.toMul (f (Additive.ofMul (Group.Abelianization.of g₁') ⊗ₜ[ℤ]
              Additive.ofMul (Group.Abelianization.of g₂))) := by
  refine ⟨?_, fun g₁ g₁' g₂ g₂' ↦ ?_⟩
  · change (h2ProdTensorAddEquiv (G₁ := G₁) (G₂ := G₂) (M := ℂˣ)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
        (α₁.cohomologyClass, α₂.cohomologyClass, f) = _
    rw [h2ProdTensorAddEquiv_symm_apply, directProductInfLeft_cohomologyClass,
      directProductInfRight_cohomologyClass, bilinearH2TensorHom_apply]
    change _ = FactorSet.cohomologyClass _
    rw [← FactorSet.cohomologyClass_mul, ← FactorSet.cohomologyClass_mul]
  · simp [FactorSet.bilinearFactorSet_def]

/-- A normalized `2`-cocycle `α` of `G₁ × G₂` is **bilinear** (`\eqref{bilinearcocycle}`,
lines 154–155, 228–231) if its cohomology class in `schurMultiplier ℂ (G₁ × G₂)` lies in the
bilinear subgroup `schurMultiplierBilinear ℂ G₁ G₂`. -/
def IsBilinearCocycle (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (α : (G₁ × G₂) → (G₁ × G₂) → ℂˣ) [IsFactorSet α] : Prop :=
  (IsFactorSet.toFactorSet α
    (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass ∈
    schurMultiplierBilinear ℂ G₁ G₂

/-- Definitional unfolding of `IsBilinearCocycle`. -/
theorem isBilinearCocycle_def (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (α : (G₁ × G₂) → (G₁ × G₂) → ℂˣ) [IsFactorSet α] :
    IsBilinearCocycle G₁ G₂ α =
      ((IsFactorSet.toFactorSet α
        (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass ∈
        schurMultiplierBilinear ℂ G₁ G₂) := by
  rfl

/-- Characterization of `IsBilinearCocycle` via a bilinear pairing `b : G₁ →* G₂ →* ℂˣ` whose
explicit bilinear factor set `((g₁, g₂), (g₁', g₂')) ↦ b g₁' g₂` is cohomologous to `α`. -/
@[simp, grind =] theorem isBilinearCocycle_iff (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (α : (G₁ × G₂) → (G₁ × G₂) → ℂˣ) [IsFactorSet α] :
    IsBilinearCocycle G₁ G₂ α ↔
      ∃ b : G₁ →* G₂ →* ℂˣ,
        (FactorSet.bilinearFactorSet
          (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ)) b).cohomologyClass =
          (IsFactorSet.toFactorSet α
            (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass := by
  rw [isBilinearCocycle_def]
  exact mem_schurMultiplierBilinear_iff ℂ G₁ G₂

/-- Equivalently, a `2`-cocycle `α` of `G₁ × G₂` is bilinear iff its cohomology class vanishes under
both restrictions to `G₁` and `G₂`. -/
theorem isBilinearCocycle_iff_res_eq_zero (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (α : (G₁ × G₂) → (G₁ × G₂) → ℂˣ) [IsFactorSet α] :
    IsBilinearCocycle G₁ G₂ α ↔
      directProductResLeft (M := ℂˣ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (IsFactorSet.toFactorSet α
          (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass = 0 ∧
      directProductResRight (M := ℂˣ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (IsFactorSet.toFactorSet α
          (trivialMulDistribMulAction_smul (G := G₁ × G₂) (M := ℂˣ))).cohomologyClass = 0 := by
  rw [isBilinearCocycle_def]
  refine Iff.trans ⟨fun h ↦ (mem_bilinearH2_iff (G₁ := G₁) (G₂ := G₂) (M := ℂˣ)
        (fun _ _ ↦ rfl)).mpr ((mem_schurMultiplierBilinear_iff ℂ G₁ G₂).mp h),
      fun h ↦ (mem_schurMultiplierBilinear_iff ℂ G₁ G₂).mpr
        ((mem_bilinearH2_iff (G₁ := G₁) (G₂ := G₂) (M := ℂˣ) (fun _ _ ↦ rfl)).mp h)⟩ ?_
  exact mem_bilinearH2_iff_res_eq_zero (G₁ := G₁) (G₂ := G₂) (M := ℂˣ)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end HochschildSerreAndSchur

section RegularAndCentralType

/-- Characterization of `TauCeti.IsAlphaRegular` (`Proj_Abelian.tex`, lines 235–237): `g` is
`α`-regular iff `α g x = α x g` for every `x` commuting with `g`. -/
theorem isAlphaRegular_iff {k G : Type*} [CommSemiring k] [Group G]
    (α : G → G → kˣ) (g : G) :
    IsAlphaRegular α g ↔ ∀ x : G, Commute x g → α g x = α x g := by
  rw [TauCeti.isAlphaRegular_iff]
  exact ⟨fun h x hx ↦ (h x hx).symm, fun h x hx ↦ (h x hx).symm⟩

/-- Every irreducible `α`-projective representation of a finite group `G` over a field `k` is
finite-dimensional over `k`. -/
theorem module_finite_of_isIrreducibleProjectiveRep
    {k G V : Type*} [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α)
    (hirr : IsIrreducibleProjectiveRep ρ) : Module.Finite k V := by
  classical
  let _ := hρ.isFactorSet
  let _ := hρ.toTwistedModule
  have _ : IsScalarTower k (twistedMonoidAlgebra k G α) V :=
    IsScalarTower.of_algebraMap_smul fun c v ↦ by
      rw [hρ.toTwistedModule_smul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply]
  let _ := hirr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let φ : twistedMonoidAlgebra k G α →ₗ[twistedMonoidAlgebra k G α] V :=
    { toFun a := a • v₀
      map_add' _ _ := add_smul _ _ v₀
      map_smul' _ _ := mul_smul _ _ v₀ }
  let R : Submodule (twistedMonoidAlgebra k G α) V := LinearMap.range φ
  let W : Submodule k V := (hρ.twistedSubmoduleOrderIso R).1
  have hW : IsProjectiveSubmodule ρ W := (hρ.twistedSubmoduleOrderIso R).2
  have hv₀W : v₀ ∈ W := (hρ.mem_twistedSubmoduleOrderIso_apply R v₀).mpr ⟨1, by simp [φ]⟩
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hv₀ ((Submodule.mem_bot k).mp (hbot ▸ hv₀W))
  have hW_top : W = ⊤ := (hirr.eq_bot_or_eq_top hW).resolve_left hW_ne
  have hsurj : Function.Surjective (φ.restrictScalars k) := fun v ↦ by
    have hv : v ∈ W := hW_top ▸ Submodule.mem_top
    exact (hρ.mem_twistedSubmoduleOrderIso_apply R v).mp hv
  have _ : Module.Finite k (twistedMonoidAlgebra k G α) :=
    Module.Finite.of_basis (TwistedMonoidAlgebra.basis k G α)
  exact Module.Finite.of_surjective (φ.restrictScalars k) hsurj

section CentralType
universe u

/-- **`α`-central type** (`Proj_Abelian.tex`, lines 238–240): a group `G` is of `α`-central type
over a field `k` if `G` admits an irreducible `α`-projective representation and every two
irreducible `α`-projective representations of `G` are linearly projectively equivalent. -/
@[expose] def IsAlphaCentralType (k : Type u) (G : Type*) [Field k] [Group G]
    (α : G → G → kˣ) : Prop :=
  (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (ρ : G → V ≃ₗ[k] V),
    IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ) ∧
  ∀ {V₁ V₂ : Type u} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂},
    IsProjectiveRep ρ₁ α → IsIrreducibleProjectiveRep ρ₁ →
    IsProjectiveRep ρ₂ α → IsIrreducibleProjectiveRep ρ₂ →
    IsLinearlyProjectiveEquiv ρ₁ ρ₂

/-- Definitional unfolding of `IsAlphaCentralType`. -/
theorem isAlphaCentralType_def (k : Type u) (G : Type*) [Field k] [Group G]
    (α : G → G → kˣ) :
    IsAlphaCentralType k G α =
      ((∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (ρ : G → V ≃ₗ[k] V),
        IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ) ∧
      ∀ {V₁ V₂ : Type u} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
        {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂},
        IsProjectiveRep ρ₁ α → IsIrreducibleProjectiveRep ρ₁ →
        IsProjectiveRep ρ₂ α → IsIrreducibleProjectiveRep ρ₂ →
        IsLinearlyProjectiveEquiv ρ₁ ρ₂) := by
  rfl

private def repConjEquiv {k G V₁ V₂ : Type*} [CommSemiring k]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ : G → V₁ ≃ₗ[k] V₁) (e : V₁ ≃ₗ[k] V₂) (g : G) : V₂ ≃ₗ[k] V₂ :=
  e.symm.trans ((ρ g).trans e)

private theorem isProjectiveRep_repConjEquiv {k G V₁ V₂ : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    {ρ : G → V₁ ≃ₗ[k] V₁} {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α) (e : V₁ ≃ₗ[k] V₂) :
    IsProjectiveRep (repConjEquiv ρ e) α where
  isFactorSet := hρ.isFactorSet
  map_one := LinearEquiv.ext fun v ↦ by simp [repConjEquiv, hρ.map_one]
  mul_apply g₁ g₂ v := by simp [repConjEquiv, hρ.mul_apply]

private theorem isLinearlyEquiv_repConjEquiv {k G V₁ V₂ : Type*} [CommSemiring k]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ : G → V₁ ≃ₗ[k] V₁) (e : V₁ ≃ₗ[k] V₂) :
    IsLinearlyProjectiveEquiv ρ (repConjEquiv ρ e) :=
  isLinearlyProjectiveEquiv_iff.mpr
    ⟨{ toLinearEquiv := e, map_apply' := fun g v ↦ by simp [repConjEquiv] }⟩

private theorem isIrreducible_ideal_aux {k G A : Type*} [Field k] [Ring A] [Algebra k A]
    (b : Module.Basis G k A) (I : Submodule A A) [hI : IsSimpleModule A I] (U : Submodule k I)
    (hU : ∀ (g : G) (u : I), u ∈ U → b g • u ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let U' : Submodule A I :=
    { carrier := U
      zero_mem' := U.zero_mem'
      add_mem' := U.add_mem'
      smul_mem' := fun a {u} hu ↦ by
        let φ : A →ₗ[k] I :=
          { toFun x := x • u
            map_add' x y := add_smul x y u
            map_smul' r x := by rw [smul_assoc, RingHom.id_apply] }
        change φ a ∈ U
        rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        refine U.sum_mem fun g _ ↦ ?_
        rw [map_smul]
        exact U.smul_mem _ (hU g u hu) }
  rcases (isSimpleModule_iff A I).mp hI |>.eq_bot_or_eq_top U' with hbot | htop
  · left; exact SetLike.coe_injective (by simpa [U'] using congrArg SetLike.coe hbot)
  · right; exact SetLike.coe_injective (by simpa [U'] using congrArg SetLike.coe htop)

private def linearEquivIdealOfBasisEquivariant {k G A : Type*} [Field k] [Ring A] [Algebra k A]
    (b : Module.Basis G k A) {I₁ I₂ : Submodule A A} (e : I₁ ≃ₗ[k] I₂)
    (h : ∀ (g : G) (v : I₁),
      e ((Algebra.lsmul (A := A) k k I₁) (b g) v) = (Algebra.lsmul (A := A) k k I₂) (b g) (e v)) :
    I₁ ≃ₗ[A] I₂ where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' a v := by
    let L₁ : A →ₗ[k] I₂ :=
      { toFun x := e (x • v)
        map_add' x y := by rw [add_smul, e.map_add]
        map_smul' r x := by rw [smul_assoc, e.map_smul, RingHom.id_apply] }
    let L₂ : A →ₗ[k] I₂ :=
      { toFun x := x • (e v)
        map_add' x y := add_smul x y (e v)
        map_smul' r x := by rw [smul_assoc, RingHom.id_apply] }
    exact LinearMap.congr_fun (b.ext fun g ↦ h g v : L₁ = L₂) a

private def idealLsmulAlgHom {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    (I : Submodule A A) : A →ₐ[k] Module.End k I :=
  Algebra.lsmul k k I

private noncomputable def idealLsmulRep {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) : G → I ≃ₗ[k] I :=
  projectiveRepOfAlgHom (idealLsmulAlgHom I)

private theorem isIrreducibleProjectiveRep_idealLsmulRep {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α))
    [hI : IsSimpleModule (twistedMonoidAlgebra k G α) I] :
    IsIrreducibleProjectiveRep (idealLsmulRep I) := by
  have _ := IsSimpleModule.nontrivial (twistedMonoidAlgebra k G α) I
  refine isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun U hU ↦
    isIrreducible_ideal_aux (TwistedMonoidAlgebra.basis k G α) I U fun g u hu ↦ ?_⟩
  rw [TwistedMonoidAlgebra.basis_apply]
  have hmem := isProjectiveSubmodule_iff.mp hU g u hu
  dsimp only [idealLsmulRep] at hmem
  rwa [projectiveRepOfAlgHom_apply] at hmem

private noncomputable def equivIdealOfProjectiveEquiv {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    {I₁ I₂ : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)}
    (e : ProjectiveLinearEquiv (idealLsmulRep I₁) (idealLsmulRep I₂)) :
    I₁ ≃ₗ[twistedMonoidAlgebra k G α] I₂ :=
  linearEquivIdealOfBasisEquivariant (TwistedMonoidAlgebra.basis k G α) e.toLinearEquiv
    fun g v ↦ by
      rw [TwistedMonoidAlgebra.basis_apply]
      have hm := e.map_apply g v
      dsimp only [idealLsmulRep] at hm
      rwa [projectiveRepOfAlgHom_apply, projectiveRepOfAlgHom_apply] at hm

/-- For a finite abelian group `G` and algebraically closed field `k` with `(Nat.card G : k) ≠ 0`,
`G` is of `α`-central type iff `twistedMonoidAlgebra k G α` has a unique simple module class. -/
theorem isAlphaCentralType_iff_subsingleton_simpleSubmoduleClasses
    {k : Type u} {G : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (hchar : (Nat.card G : k) ≠ 0) :
    IsAlphaCentralType k G α ↔
      Subsingleton (SimpleSubmoduleClasses (twistedMonoidAlgebra k G α)
        (twistedMonoidAlgebra k G α)) := by
  classical
  have _ : IsSemisimpleRing (twistedMonoidAlgebra k G α) :=
    TwistedMonoidAlgebra.isSemisimpleRing α hchar
  constructor
  · rintro ⟨_, huniq⟩
    refine ⟨SimpleSubmoduleClasses.ind fun I₁ hI₁ ↦ SimpleSubmoduleClasses.ind fun I₂ hI₂ ↦ ?_⟩
    have _ : Module.Finite k (twistedMonoidAlgebra k G α) :=
      Module.Finite.of_basis (TwistedMonoidAlgebra.basis k G α)
    have _ : Module.Finite k I₁ :=
      Module.Finite.of_injective (I₁.subtype.restrictScalars k) Subtype.val_injective
    have _ : Module.Finite k I₂ :=
      Module.Finite.of_injective (I₂.subtype.restrictScalars k) Subtype.val_injective
    let e₁ : I₁ ≃ₗ[k] (Fin (Module.finrank k I₁) → k) := (Module.finBasis k I₁).equivFun
    let e₂ : I₂ ≃ₗ[k] (Fin (Module.finrank k I₂) → k) := (Module.finBasis k I₂).equivFun
    have hρ₁ : IsProjectiveRep (idealLsmulRep I₁) α := isProjectiveRep_projectiveRepOfAlgHom _
    have hρ₂ : IsProjectiveRep (idealLsmulRep I₂) α := isProjectiveRep_projectiveRepOfAlgHom _
    have heqv := huniq
      (isProjectiveRep_repConjEquiv hρ₁ e₁)
      ((isLinearlyEquiv_repConjEquiv (idealLsmulRep I₁) e₁).isIrreducibleProjectiveRep_iff.mp
        (isIrreducibleProjectiveRep_idealLsmulRep I₁))
      (isProjectiveRep_repConjEquiv hρ₂ e₂)
      ((isLinearlyEquiv_repConjEquiv (idealLsmulRep I₂) e₂).isIrreducibleProjectiveRep_iff.mp
        (isIrreducibleProjectiveRep_idealLsmulRep I₂))
    have h12 := (isLinearlyEquiv_repConjEquiv (idealLsmulRep I₁) e₁).trans
      (heqv.trans (isLinearlyEquiv_repConjEquiv (idealLsmulRep I₂) e₂).symm)
    obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp h12
    exact SimpleSubmoduleClasses.mk_eq_mk_iff.mpr ⟨equivIdealOfProjectiveEquiv e⟩
  · intro hsub
    obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α hchar
    refine ⟨⟨Fin d → k, inferInstance, inferInstance, ρ₀, hρ₀, hirr₀⟩, ?_⟩
    intro V₁ V₂ _ _ _ _ ρ₁ ρ₂ h₁ hirr₁ h₂ hirr₂
    have _ : Module.Finite k V₁ := module_finite_of_isIrreducibleProjectiveRep h₁ hirr₁
    have _ : Module.Finite k V₂ := module_finite_of_isIrreducibleProjectiveRep h₂ hirr₂
    rw [isLinearlyProjectiveEquiv_iff_forall_mem_skewPairingRadical h₁ hirr₁ h₂ hirr₂]
    intro r hr
    have hrad : skewPairingRadical α = ⊥ :=
      (subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff α hchar).mp hsub
    rw [hrad, Subgroup.mem_bot] at hr
    subst hr
    exact ⟨1, fun v ↦ by simp [h₁.map_one], fun v ↦ by simp [h₂.map_one]⟩

/-- For a finite abelian group `G` and algebraically closed field `k` with `(Nat.card G : k) ≠ 0`,
`G` is of `α`-central type iff the skew-pairing radical `skewPairingRadical α` is trivial. -/
theorem isAlphaCentralType_iff_skewPairingRadical_eq_bot
    {k : Type u} {G : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (hchar : (Nat.card G : k) ≠ 0) :
    IsAlphaCentralType k G α ↔ skewPairingRadical α = ⊥ :=
  (isAlphaCentralType_iff_subsingleton_simpleSubmoduleClasses α hchar).trans
    (subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff α hchar)

end CentralType

end RegularAndCentralType

section MackeyCriterion

/-- Explicit cocycle conjugation formula for `ρ^{(g)}` (`Proj_Abelian.tex`, line 271):
`ρ^{(g)}(x) = α⁻¹(xg, g⁻¹) α⁻¹(g, g⁻¹ x g) α(g, g⁻¹) ρ(g⁻¹ x g)`. -/
theorem conjProjectiveRep_formula
    {G V : Type*} [Group G] {H : Subgroup G} [H.Normal] [AddCommMonoid V] [Module ℂ V]
    (α : G → G → ℂˣ) (ρ : H → V ≃ₗ[ℂ] V) (g : G) (x : H) (v : V) :
    conjProjectiveRep α ρ g x v =
      (((α (x * g) g⁻¹)⁻¹ * (α g (g⁻¹ * (x : G) * g))⁻¹ * α g g⁻¹ : ℂˣ) : ℂ) •
        ρ ⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ v := by
  rw [conjProjectiveRep_apply, conjProjectiveScalar_def]

/-- Block-matrix entry formula for the induced projective representation `Ind_H^G(ρ)` with respect
to a transversal `{g_rep i}` of `H` in `G` (`Proj_Abelian.tex`, lines 275–280): the `(i, j)`-th
`V`-valued block of `Ind_H^G(ρ)(x)` sends `v : V` to
`α(x, g_rep j) * α⁻¹(g_rep i, (g_rep i)⁻¹ * x * g_rep j) • ρ((g_rep i)⁻¹ * x * g_rep j)(v)` if
`(g_rep i)⁻¹ * x * g_rep j ∈ H`, and `0` otherwise. -/
theorem indProjectiveRep_matrix_entry
    {G V : Type*} [Group G] {H : Subgroup G} [DecidablePred (· ∈ H)]
    [AddCommMonoid V] [Module ℂ V] {ι : Type*} (g_rep : ι → G)
    (hbij : Function.Bijective (fun i ↦ QuotientGroup.mk (s := H) (g_rep i)))
    (α : G → G → ℂˣ) (ρ : H → V ≃ₗ[ℂ] V) (x : G) (i j : ι) (v : V) :
    let eQ : (G ⧸ H) ≃ ι := (Equiv.ofBijective _ hbij).symm
    let s : G ⧸ H → G := fun q ↦ g_rep (eQ q)
    let hs : ∀ q, QuotientGroup.mk (s q) = q := fun q ↦ (Equiv.ofBijective _ hbij).right_inv q
    indProjectiveRep s hs α ρ x (Finsupp.single (QuotientGroup.mk (g_rep j)) v)
        (QuotientGroup.mk (g_rep i)) =
      if hmem : (g_rep i)⁻¹ * x * g_rep j ∈ H then
        ((α x (g_rep j) * (α (g_rep i) ((g_rep i)⁻¹ * x * g_rep j))⁻¹ : ℂˣ) : ℂ) •
          ρ ⟨(g_rep i)⁻¹ * x * g_rep j, hmem⟩ v
      else 0 := by
  classical
  intro eQ s hs
  let qᵢ : G ⧸ H := QuotientGroup.mk (g_rep i)
  let qⱼ : G ⧸ H := QuotientGroup.mk (g_rep j)
  have hsi : s qᵢ = g_rep i :=
    congrArg g_rep ((Equiv.ofBijective _ hbij).left_inv i)
  have hsj : s qⱼ = g_rep j :=
    congrArg g_rep ((Equiv.ofBijective _ hbij).left_inv j)
  have hmem_iff : x • qⱼ = qᵢ ↔ (g_rep i)⁻¹ * x * g_rep j ∈ H := by
    change QuotientGroup.mk (s := H) (x * g_rep j) = qᵢ ↔ _
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  rw [indProjectiveRep_apply_single]
  by_cases hmem : (g_rep i)⁻¹ * x * g_rep j ∈ H
  · have hq_eq : x • qⱼ = qᵢ := hmem_iff.mpr hmem
    simp only [hmem, ↓reduceDIte]
    change Finsupp.single (x • qⱼ) _ qᵢ = _
    rw [Finsupp.single_apply]
    simp only [hq_eq, ↓reduceIte]
    have hs_eq : s (x • qⱼ) = g_rep i := by rw [hq_eq, hsi]
    have hscal : indProjectiveScalar s α x qⱼ =
        α x (g_rep j) * (α (g_rep i) ((g_rep i)⁻¹ * x * g_rep j))⁻¹ := by
      rw [indProjectiveScalar_def, hs_eq, hsj]
    have harg : (⟨(s (x • qⱼ))⁻¹ * x * s qⱼ, quotientSection_inv_mul_mem s hs x qⱼ⟩ : H) =
        ⟨(g_rep i)⁻¹ * x * g_rep j, hmem⟩ :=
      Subtype.ext (by dsimp only; rw [hs_eq, hsj])
    rw [hscal, congrArg (fun z : H ↦ ρ z v) harg]
  · have hq_ne : x • qⱼ ≠ qᵢ := fun h ↦ hmem (hmem_iff.mp h)
    simp only [hmem, ↓reduceDIte]
    change Finsupp.single (x • qⱼ) _ qᵢ = 0
    exact Finsupp.single_eq_of_ne (Ne.symm hq_ne)

/-- **Mackey's irreducibility criterion** (Theorem `\ref{Mackey}`, `Proj_Abelian.tex`,
lines 288–290, with the implicit transversal normalization `1 ∈ T`): for a normal subgroup `H ⊴ G`,
transversal `T` containing `1`, and irreducible `α|_{H×H}`-representation `ρ` of `H`, the induced
representation `Ind_H^G(ρ)` is irreducible iff `ρ` and `ρ^{(t)}` are disjoint (inequivalent) for
all `t ∈ T \ {1}`. -/
theorem mackey_irreducibility_criterion
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {H : Subgroup G} [H.Normal] (T : Set G) (h1 : (1 : G) ∈ T)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.1))
    {α : G → G → ℂˣ} [IsFactorSet α]
    {ρ : H → V ≃ₗ[ℂ] V} (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y))
    (hirr : IsIrreducibleProjectiveRep ρ) :
    IsIrreducibleProjectiveRep
        (indProjectiveRep (transversalSection T hbij)
          (quotientGroup_mk_transversalSection T hbij) α ρ) ↔
      ∀ t ∈ T, t ≠ 1 → ¬ IsLinearlyProjectiveEquiv ρ (conjProjectiveRep α ρ t) :=
  have hchar : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  isIrreducibleProjectiveRep_indProjectiveRep_transversal_iff hchar T h1 hbij hρ hirr

/-- Counterexample showing that the hypothesis `1 ∈ T` is indispensable in Theorem `\ref{Mackey}`
(`Proj_Abelian.tex`, line 289): choosing a non-identity representative of `H` in `T` yields an
irreducible induced representation on `KleinFour` while `ρ^{(t₀)} ≃ ρ` for `t₀ ∈ T ∩ H \ {1}`. -/
theorem mackey_criterion_counterexample_without_one_mem :
    let H := kleinFirstSubgroup
    let t₀ : KleinFour := Multiplicative.ofAdd (1, 0)
    let y : KleinFour := Multiplicative.ofAdd (0, 1)
    let T : Set KleinFour := {t₀, y}
    ∃ (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.1)),
      IsIrreducibleProjectiveRep
          (indProjectiveRep (transversalSection T hbij)
            (quotientGroup_mk_transversalSection T hbij)
            (kleinFourCocycle ℂ) (kleinTrivSubgroupRep ℂ)) ∧
        ∃ t ∈ T, t ≠ 1 ∧ IsLinearlyProjectiveEquiv (kleinTrivSubgroupRep ℂ)
          (conjProjectiveRep (kleinFourCocycle ℂ) (kleinTrivSubgroupRep ℂ) t) := by
  classical
  let H := kleinFirstSubgroup
  let t₀ : KleinFour := Multiplicative.ofAdd (1, 0)
  let y : KleinFour := Multiplicative.ofAdd (0, 1)
  let T : Set KleinFour := {t₀, y}
  have ht0_mem : t₀ ∈ H := mem_kleinFirstSubgroup.mpr rfl
  have ht0_ne : t₀ ≠ 1 := by decide
  have hy_not : y ∉ H := by rw [mem_kleinFirstSubgroup]; decide
  have hq_ne : QuotientGroup.mk (s := H) t₀ ≠ QuotientGroup.mk (s := H) y := fun heq ↦ by
    rw [QuotientGroup.eq] at heq
    exact hy_not ((H.mul_mem_cancel_left (H.inv_mem ht0_mem)).mp heq)
  have hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.1) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact (hq_ne hab).elim
      · exact (hq_ne hab.symm).elim
      · rfl
    · intro q
      induction q using QuotientGroup.induction_on with | H g =>
        by_cases hg : g ∈ H
        · refine ⟨⟨t₀, Or.inl rfl⟩, ?_⟩
          exact QuotientGroup.eq.mpr (H.mul_mem (H.inv_mem ht0_mem) hg)
        · refine ⟨⟨y, Or.inr rfl⟩, QuotientGroup.eq.mpr ?_⟩
          have hyinv : y⁻¹ * g ∈ H := by
            rcases hgb : Multiplicative.toAdd g with ⟨a, b⟩
            have hg' : b ≠ 0 := fun h0 ↦ hg (mem_kleinFirstSubgroup.mpr (by rw [hgb]; exact h0))
            have hb : b = 1 := by
              fin_cases b
              · exact absurd rfl hg'
              · rfl
            rw [mem_kleinFirstSubgroup, toAdd_mul, toAdd_inv, hgb]
            change (-((0, 1) : ZMod 2 × ZMod 2) + (a, b)).2 = 0
            rw [Prod.snd_add, Prod.snd_neg, hb]
            change -(1 : ZMod 2) + 1 = 0
            decide
          simpa using hyinv
  let s := transversalSection T hbij
  let hs := quotientGroup_mk_transversalSection T hbij
  let ρ := kleinTrivSubgroupRep ℂ
  have hρ : IsProjectiveRep ρ (fun x y : H ↦ kleinFourCocycle ℂ x y) := by
    refine IsProjectiveRep.of_map_one_mul_apply (LinearEquiv.ext fun _ ↦ by simp [ρ])
      fun x₁ x₂ v ↦ ?_
    simp [ρ, kleinTrivSubgroupRep_apply, kleinFourCocycle_def, mem_kleinFirstSubgroup.mp x₁.2]
  have hirr_res : ¬ IsLinearlyProjectiveEquiv ρ (conjProjectiveRep (kleinFourCocycle ℂ) ρ y) := by
    intro heq
    obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heq
    have hm := e.map_apply ⟨t₀, ht0_mem⟩ 1
    have ht0_eq : (⟨y⁻¹ * t₀ * y, Subgroup.Normal.conj_mem' inferInstance t₀ ht0_mem y⟩ : H) =
        ⟨t₀, ht0_mem⟩ :=
      Subtype.ext (by simp [mul_comm y⁻¹ t₀, mul_assoc])
    have hconj_val : conjProjectiveRep (kleinFourCocycle ℂ) ρ y ⟨t₀, ht0_mem⟩ (e 1) =
        (-1 : ℂ) • e 1 := by
      rw [conjProjectiveRep_apply, ht0_eq, conjProjectiveScalar_eq_mul_inv]
      dsimp only [ρ]
      rw [kleinTrivSubgroupRep_apply]
      have hc1 : kleinFourCocycle ℂ t₀ y = 1 := by
        rw [kleinFourCocycle_ofAdd]; simp
      have hc2 : kleinFourCocycle ℂ y (y⁻¹ * t₀ * y) = -1 := by
        rw [show y⁻¹ * t₀ * y = t₀ by rw [mul_comm y⁻¹ t₀, mul_assoc, inv_mul_cancel, mul_one],
          kleinFourCocycle_ofAdd]
        simp
      rw [hc1, hc2]; norm_num
    rw [kleinTrivSubgroupRep_apply, hconj_val] at hm
    have he0 : e 1 = 0 := by
      have hm2 : (2 : ℂ) • e 1 = 0 := by
        calc (2 : ℂ) • e 1 = e 1 - (-1 : ℂ) • e 1 := by module
          _ = 0 := sub_eq_zero.mpr hm
      exact (smul_eq_zero.mp hm2).resolve_left (by norm_num)
    exact one_ne_zero (e.injective (he0.trans e.map_zero.symm))
  have hirr_ind : IsIrreducibleProjectiveRep (indProjectiveRep s hs (kleinFourCocycle ℂ) ρ) := by
    have hInd := isProjectiveRep_indProjectiveRep hs hρ
    refine isIrreducibleProjectiveRep_iff.mpr ⟨⟨⟨Finsupp.single 1 1, 0, by simp⟩⟩, fun W hW ↦ ?_⟩
    by_contra! hnot
    let eQ : (KleinFour ⧸ H) ≃ T :=
      (Equiv.ofBijective (fun t : T ↦ QuotientGroup.mk (s := H) t.1) hbij).symm
    let eT : T ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = t₀ then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨t₀, Or.inl rfl⟩ else ⟨y, Or.inr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases hx with rfl | rfl
          · simp
          · simp [show y ≠ t₀ from by decide]
        right_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [show y ≠ t₀ from by decide] }
    let eV : ((KleinFour ⧸ H) →₀ ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      (Finsupp.domLCongr (eQ.trans eT)).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 2))
    let W' : Submodule ℂ (Fin 2 → ℂ) := W.map (eV : ((KleinFour ⧸ H) →₀ ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    have hW'_bot : W' ≠ ⊥ := fun hb ↦ hnot.1 (eq_bot_iff.mpr fun x hx ↦ by
      rw [Submodule.mem_bot]
      have hx' : eV x ∈ W' := ⟨x, hx, rfl⟩
      rw [hb, Submodule.mem_bot] at hx'
      exact eV.injective (hx'.trans eV.map_zero.symm))
    have hW'_top : W' ≠ ⊤ := fun ht ↦ hnot.2 (by
      rw [eq_top_iff]
      intro x _
      have hx' : eV x ∈ W' := ht ▸ Submodule.mem_top
      obtain ⟨y', hy', hyx⟩ := hx'
      exact eV.injective hyx ▸ hy')
    have hfin1' : Module.finrank ℂ W' = 1 := by
      have hdim2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
      have hlt := Submodule.finrank_lt hW'_top
      rw [hdim2] at hlt
      have hpos : 0 < Module.finrank ℂ W' :=
        let _ := Submodule.nontrivial_iff_ne_bot.mpr hW'_bot
        Module.finrank_pos
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot.1
    have hline (g : KleinFour) : ∃ c : ℂ, indProjectiveRep s hs (kleinFourCocycle ℂ) ρ g v₀ =
        c • v₀ := by
      have hmem : indProjectiveRep s hs (kleinFourCocycle ℂ) ρ g v₀ ∈ W :=
        isProjectiveSubmodule_iff.mp hW g v₀ hv₀_mem
      have hle' : (Submodule.span ℂ {eV v₀}) ≤ W' :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨v₀, hv₀_mem, rfl⟩)
      have hspan' : Submodule.span ℂ {eV v₀} = W' := by
        refine Submodule.eq_of_le_of_finrank_eq hle' ?_
        rw [finrank_span_singleton (fun h0 ↦ hv₀_ne (eV.injective (h0.trans eV.map_zero.symm))),
          hfin1']
      have hmem' : eV (indProjectiveRep s hs (kleinFourCocycle ℂ) ρ g v₀) ∈
          Submodule.span ℂ {eV v₀} := hspan' ▸ ⟨_, hmem, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem'
      exact ⟨c, eV.injective (hc.symm.trans (map_smul eV c v₀).symm)⟩
    obtain ⟨c_t0, hct0⟩ := hline t₀
    obtain ⟨c_y, hcy⟩ := hline y
    have hcom : indProjectiveRep s hs (kleinFourCocycle ℂ) ρ t₀
        (indProjectiveRep s hs (kleinFourCocycle ℂ) ρ y v₀) =
        (-1 : ℂ) • indProjectiveRep s hs (kleinFourCocycle ℂ) ρ y
          (indProjectiveRep s hs (kleinFourCocycle ℂ) ρ t₀ v₀) := by
      rw [hInd.mul_apply, hInd.mul_apply, mul_comm t₀ y]
      have h1 : kleinFourCocycle ℂ t₀ y = 1 := by rw [kleinFourCocycle_ofAdd]; simp
      have h2 : kleinFourCocycle ℂ y t₀ = -1 := by rw [kleinFourCocycle_ofAdd]; simp
      rw [h1, h2]; simp
    rw [hcy, map_smul, hct0, map_smul, hcy, smul_smul, smul_smul, smul_smul] at hcom
    have hmul0 := smul_left_injective ℂ hv₀_ne hcom
    have : c_t0 * c_y = 0 := by
      have : (2 : ℂ) * (c_t0 * c_y) = 0 := by linear_combination hmul0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rcases mul_eq_zero.mp this with rfl | rfl
    · exact hv₀_ne ((indProjectiveRep s hs (kleinFourCocycle ℂ) ρ t₀).injective
        (by simpa using hct0))
    · exact hv₀_ne ((indProjectiveRep s hs (kleinFourCocycle ℂ) ρ y).injective
        (by simpa using hcy))
  exact ⟨hbij, hirr_ind, t₀, Or.inl rfl, ht0_ne,
    (isLinearlyProjectiveEquiv_conjProjectiveRep_of_mem hρ ht0_mem).symm⟩

end MackeyCriterion

/-! ### 2. Abelian Direct-Product Setup and Matrix–Cocycle Dictionary (§3) -/

section AbelianDirectProductSetup

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- First factor `G₁ = ∏ i : Fin t, ℤ / p^{r i} ℤ` (multiplicatively written) in
`\eqref{elementaryabelian}` (`Proj_Abelian.tex`, line 325). -/
abbrev G₁ (p : ℕ) {t : ℕ} (r : Fin t → ℕ) : Type :=
  ∀ i : Fin t, Multiplicative (ZMod (p ^ r i))

/-- Second elementary-abelian factor `G₂ = (ℤ / p ℤ)^s` (multiplicatively written) in
`\eqref{elementaryabelian}` (`Proj_Abelian.tex`, line 328). -/
abbrev G₂ (p s : ℕ) : Type :=
  Fin s → Multiplicative (ZMod p)

/-- Direct product `G = G₁ × G₂` of the abelian `p`-groups in `\eqref{elementaryabelian}`
(`Proj_Abelian.tex`, lines 320–329). -/
abbrev AbelianPProd (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (s : ℕ) : Type :=
  G₁ p r × G₂ p s

/-- Canonical generator `x_i` of the `i`-th cyclic factor of `G₁ p r`. -/
@[expose] def xGen (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (i : Fin t) : G₁ p r :=
  Pi.mulSingle i (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `xGen`. -/
theorem xGen_def (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (i : Fin t) :
    xGen p r i = Pi.mulSingle i (Multiplicative.ofAdd 1) := by
  rfl

/-- Coordinate evaluation of `xGen p r i`. -/
@[simp] theorem xGen_apply (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (i j : Fin t) :
    xGen p r i j = if j = i then Multiplicative.ofAdd 1 else 1 := by
  split_ifs with h
  · subst h; simp [xGen_def]
  · simp [xGen_def, h]

/-- Canonical generator `y_j` of the `j`-th cyclic factor of `G₂ p s`. -/
@[expose] def yGen (p s : ℕ) (j : Fin s) : G₂ p s :=
  Pi.mulSingle j (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `yGen`. -/
theorem yGen_def (p s : ℕ) (j : Fin s) :
    yGen p s j = Pi.mulSingle j (Multiplicative.ofAdd 1) := by
  rfl

/-- Coordinate evaluation of `yGen p s j`. -/
@[simp] theorem yGen_apply (p s : ℕ) (j k : Fin s) :
    yGen p s j k = if k = j then Multiplicative.ofAdd 1 else 1 := by
  split_ifs with h
  · subst h; simp [yGen_def]
  · simp [yGen_def, h]

/-- Order of `G₁ p r` when `p ≠ 0` (automatically true when `Fact p.Prime`). -/
theorem natCard_G₁ (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ) :
    Nat.card (G₁ p r) = ∏ i : Fin t, p ^ r i := by
  have (i : Fin t) : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (NeZero.ne p)⟩
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Order of `G₂ p s` when `p ≠ 0`. -/
theorem natCard_G₂ (p : ℕ) [NeZero p] (s : ℕ) :
    Nat.card (G₂ p s) = p ^ s := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Order of `AbelianPProd p r s` when `p ≠ 0`. -/
theorem natCard_AbelianPProd (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ) (s : ℕ) :
    Nat.card (AbelianPProd p r s) = (∏ i : Fin t, p ^ r i) * p ^ s := by
  rw [Nat.card_prod, natCard_G₁, natCard_G₂]

/-- Non-zero complex cast of `Nat.card (AbelianPProd p r s)` when `p ≠ 0`. -/
theorem natCard_AbelianPProd_cast_ne_zero (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ) (s : ℕ) :
    (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := by
  rw [natCard_AbelianPProd]
  exact Nat.cast_ne_zero.mpr (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (r i) (NeZero.ne p))
    (pow_ne_zero s (NeZero.ne p)))

/-- Decomposition of any `a : G₁ p r` into a product of powers of the generators `xGen p r i`. -/
theorem prod_xGen_pow (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ) (a : G₁ p r) :
    (∏ i : Fin t, xGen p r i ^ (a i).toAdd.val) = a := by
  have (i : Fin t) : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (NeZero.ne p)⟩
  ext j
  rw [Finset.prod_apply, Finset.prod_eq_single j
    (fun i _ hij ↦ by simp [xGen_apply, hij.symm])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
  simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Decomposition of any `b : G₂ p s` into a product of powers of the generators `yGen p s j`. -/
theorem prod_yGen_pow (p : ℕ) [NeZero p] (s : ℕ) (b : G₂ p s) :
    (∏ j : Fin s, yGen p s j ^ (b j).toAdd.val) = b := by
  ext k
  rw [Finset.prod_apply, Finset.prod_eq_single k
    (fun j _ hjk ↦ by simp [yGen_apply, hjk.symm])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp only [Pi.pow_apply, yGen_apply, ↓reduceIte, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Canonical ring projection `ZMod (p ^ n) →+* ZMod p` whenever `1 ≤ n`. -/
@[expose] def castToZModP (p : ℕ) {n : ℕ} (hn : 1 ≤ n) : ZMod (p ^ n) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)

/-- Definitional unfolding of `castToZModP`. -/
theorem castToZModP_def (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    castToZModP p hn = ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) := by
  rfl

/-- Evaluation of `castToZModP` on a natural cast `(m : ZMod (p ^ n))`. -/
theorem castToZModP_natCast (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    castToZModP p hn (m : ZMod (p ^ n)) = (m : ZMod p) := by
  rw [castToZModP_def, map_natCast]

/-- The fixed primitive `p`-th root of unity `ξ = exp (2 * π * I / p)` (`Proj_Abelian.tex`,
line 340). -/
@[expose] noncomputable def xi (p : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / p)) (Complex.exp_ne_zero _)

/-- Definitional unfolding of `xi`. -/
theorem xi_def (p : ℕ) :
    xi p = Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / p)) (Complex.exp_ne_zero _) := by
  rfl

/-- Coercion of `xi p` to `ℂ`. -/
@[simp] theorem coe_xi (p : ℕ) :
    ((xi p : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  rfl

/-- `xi p` is a primitive `p`-th root of unity in `ℂ` when `p ≠ 0`. -/
theorem isPrimitiveRoot_coe_xi (p : ℕ) [NeZero p] :
    IsPrimitiveRoot ((xi p : ℂˣ) : ℂ) p :=
  Complex.isPrimitiveRoot_exp p (NeZero.ne p)

/-- `xi p` is a primitive `p`-th root of unity in `ℂˣ` when `p ≠ 0`. -/
theorem isPrimitiveRoot_xi (p : ℕ) [NeZero p] : IsPrimitiveRoot (xi p) p :=
  ⟨Units.ext (isPrimitiveRoot_coe_xi p).pow_eq_one,
    fun l hl ↦ (isPrimitiveRoot_coe_xi p).dvd_of_pow_eq_one l (congrArg Units.val hl)⟩

/-- `(xi p) ^ p = 1` for all `p ≠ 0`. -/
@[simp] theorem xi_pow_prime (p : ℕ) [NeZero p] : xi p ^ p = 1 :=
  (isPrimitiveRoot_xi p).pow_eq_one

/-- `xi p ^ k = 1 ↔ p ∣ k` when `p ≠ 0`. -/
@[simp] theorem xi_pow_eq_one_iff (p : ℕ) [NeZero p] (k : ℕ) : xi p ^ k = 1 ↔ p ∣ k :=
  (isPrimitiveRoot_xi p).pow_eq_one_iff_dvd k

/-- `xi p ^ z = 1 ↔ (z : ZMod p) = 0` when `p ≠ 0`. -/
@[simp] theorem xi_zpow_eq_one_iff (p : ℕ) [NeZero p] (z : ℤ) :
    xi p ^ z = 1 ↔ (z : ZMod p) = 0 := by
  rw [(isPrimitiveRoot_xi p).zpow_eq_one_iff_dvd z, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Canonical character homomorphism `Multiplicative (ZMod p) →* ℂˣ` sending
`ofAdd c ↦ ξ ^ c.val`. -/
@[expose] noncomputable def zmodUnitHom (p : ℕ) [NeZero p] : Multiplicative (ZMod p) →* ℂˣ where
  toFun c := xi p ^ c.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod (a.toAdd.val + b.toAdd.val) p
    conv_rhs => rw [← hmod, pow_add, pow_mul, xi_pow_prime, one_pow, one_mul]

/-- Definitional unfolding of `zmodUnitHom`. -/
theorem zmodUnitHom_def (p : ℕ) [NeZero p] (c : Multiplicative (ZMod p)) :
    zmodUnitHom p c = xi p ^ c.toAdd.val := by
  rfl

/-- Evaluation of `zmodUnitHom p` on `Multiplicative.ofAdd c`. -/
@[simp] theorem zmodUnitHom_apply (p : ℕ) [NeZero p] (c : ZMod p) :
    zmodUnitHom p (Multiplicative.ofAdd c) = xi p ^ c.val := by
  rfl

/-- `zmodUnitHom p` is injective when `p ≠ 0`. -/
theorem zmodUnitHom_injective (p : ℕ) [NeZero p] : Function.Injective (zmodUnitHom p) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  rw [zmodUnitHom_def, xi_pow_eq_one_iff] at ha
  have hlt : a.toAdd.val < p := ZMod.val_lt a.toAdd
  have hz : a.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt ha hlt
  apply Multiplicative.toAdd.injective
  rw [toAdd_one, ← ZMod.val_eq_zero]
  exact hz

/-- Kernel characterization of `zmodUnitHom p`. -/
@[simp] theorem zmodUnitHom_eq_one_iff (p : ℕ) [NeZero p] (c : Multiplicative (ZMod p)) :
    zmodUnitHom p c = 1 ↔ c = 1 :=
  ⟨fun h ↦ (injective_iff_map_eq_one (zmodUnitHom p)).mp (zmodUnitHom_injective p) c h,
   fun h ↦ by simp [h]⟩

/-- The bilinear pairing `G₁ p r →* G₂ p s →* ℂˣ` attached to `C : Matrix (Fin t) (Fin s)
(ZMod p)`, mapping `(a, b)` to `ξ ^ ∑ i, ∑ j, a_i * C i j * b_j`. -/
@[expose] noncomputable def bilinearPairingOfMatrix (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    G₁ p r →* G₂ p s →* ℂˣ where
  toFun a :=
    { toFun := fun b ↦
        zmodUnitHom p (Multiplicative.ofAdd
          (∑ i : Fin t, ∑ j : Fin s, castToZModP p (hr i) (a i).toAdd * C i j * (b j).toAdd))
      map_one' := by simp
      map_mul' := fun b₁ b₂ ↦ by
        change zmodUnitHom p (Multiplicative.ofAdd _) =
          zmodUnitHom p (Multiplicative.ofAdd _) * zmodUnitHom p (Multiplicative.ofAdd _)
        rw [← map_mul, ← ofAdd_add]
        congr 2
        simp only [Pi.mul_apply, toAdd_mul, mul_add, Finset.sum_add_distrib] }
  map_one' := MonoidHom.ext fun b ↦ by simp
  map_mul' a₁ a₂ := MonoidHom.ext fun b ↦ by
    change zmodUnitHom p (Multiplicative.ofAdd _) =
      zmodUnitHom p (Multiplicative.ofAdd _) * zmodUnitHom p (Multiplicative.ofAdd _)
    rw [← map_mul, ← ofAdd_add]
    congr 2
    simp only [Pi.mul_apply, toAdd_mul, map_add, add_mul, Finset.sum_add_distrib]

/-- Definitional unfolding of `bilinearPairingOfMatrix`. -/
theorem bilinearPairingOfMatrix_def (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) (a : G₁ p r) (b : G₂ p s) :
    bilinearPairingOfMatrix p hr C a b =
      zmodUnitHom p (Multiplicative.ofAdd
        (∑ i : Fin t, ∑ j : Fin s, castToZModP p (hr i) (a i).toAdd * C i j * (b j).toAdd)) := by
  rfl

/-- Evaluation of `bilinearPairingOfMatrix` on arbitrary elements `(a, b)`. -/
@[simp] theorem bilinearPairingOfMatrix_apply (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) (a : G₁ p r) (b : G₂ p s) :
    bilinearPairingOfMatrix p hr C a b =
      xi p ^ (∑ i : Fin t, ∑ j : Fin s,
        castToZModP p (hr i) (a i).toAdd * C i j * (b j).toAdd).val := by
  rfl

/-- Evaluation of `bilinearPairingOfMatrix` on the canonical generators `xGen p r i` and
`yGen p s j`. -/
theorem bilinearPairingOfMatrix_xGen_yGen (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) (i : Fin t) (j : Fin s) :
    bilinearPairingOfMatrix p hr C (xGen p r i) (yGen p s j) = xi p ^ (C i j).val := by
  rw [bilinearPairingOfMatrix_def]
  have hsum : (∑ i' : Fin t, ∑ j' : Fin s,
      castToZModP p (hr i') (xGen p r i i').toAdd * C i' j' * (yGen p s j j').toAdd) = C i j := by
    rw [Finset.sum_eq_single i
      (fun i' _ hii' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [xGen_apply, hii'])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    rw [Finset.sum_eq_single j
      (fun j' _ hjj' ↦ by simp [yGen_apply, hjj'])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp [xGen_apply, yGen_apply]
  rw [hsum, zmodUnitHom_apply]

/-- The canonical bilinear `2`-cocycle on `AbelianPProd p r s` associated to
`C : Matrix (Fin t) (Fin s) (ZMod p)` (`\eqref{bilinea}`, `Proj_Abelian.tex`, line 346):
`α((a, b), (a', b')) = ξ ^ ∑ i, ∑ j, a'_i * C i j * b_j`. -/
@[expose] noncomputable def bilinearCocycleOfMatrix (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    (g h : AbelianPProd p r s) : ℂˣ :=
  bilinearPairingOfMatrix p hr C h.1 g.2

/-- Definitional unfolding of `bilinearCocycleOfMatrix`. -/
theorem bilinearCocycleOfMatrix_def (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) (g h : AbelianPProd p r s) :
    bilinearCocycleOfMatrix p hr C g h = bilinearPairingOfMatrix p hr C h.1 g.2 := by
  rfl

/-- Pointwise evaluation of `bilinearCocycleOfMatrix` matching `\eqref{bilinea}`. -/
@[simp] theorem bilinearCocycleOfMatrix_apply (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    (a a' : G₁ p r) (b b' : G₂ p s) :
    bilinearCocycleOfMatrix p hr C (a, b) (a', b') =
      xi p ^ (∑ i : Fin t, ∑ j : Fin s,
        castToZModP p (hr i) (a' i).toAdd * C i j * (b j).toAdd).val := by
  rfl

/-- Every `bilinearCocycleOfMatrix p hr C` is a normalized `2`-cocycle (`IsFactorSet`). -/
scoped instance instIsFactorSetBilinearCocycleOfMatrix (p : ℕ) [NeZero p] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    IsFactorSet (bilinearCocycleOfMatrix p hr C) where
  cocycle g₁ g₂ g₃ := by
    simp only [bilinearCocycleOfMatrix_def, Prod.fst_mul, Prod.snd_mul, map_mul,
      MonoidHom.mul_apply]
    ac_rfl
  one_left g := by simp [bilinearCocycleOfMatrix_def]

/-- Every `bilinearCocycleOfMatrix p hr C` is a bilinear cocycle (`IsBilinearCocycle`). -/
theorem isBilinearCocycle_bilinearCocycleOfMatrix (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    let _ := instIsFactorSetBilinearCocycleOfMatrix p hr C
    IsBilinearCocycle (G₁ p r) (G₂ p s) (bilinearCocycleOfMatrix p hr C) := by
  let _ := instIsFactorSetBilinearCocycleOfMatrix p hr C
  rw [isBilinearCocycle_iff]
  refine ⟨bilinearPairingOfMatrix p hr C, congrArg FactorSet.cohomologyClass ?_⟩
  ext ⟨g, h⟩
  simp only [FactorSet.bilinearFactorSet_def, IsFactorSet.toFactorSet_apply,
    bilinearCocycleOfMatrix_def]

/-- The `(t + s) × (t + s)` skew-symmetric block matrix `A_α = [[0, A_{1α}], [-A_{1α}ᵀ, 0]]`
over `ZMod p` (`Proj_Abelian.tex`, lines 371–401). -/
@[expose] def skewBlockMatrix {p t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    Matrix (Fin t ⊕ Fin s) (Fin t ⊕ Fin s) (ZMod p) :=
  Matrix.fromBlocks 0 C (-Matrix.transpose C) 0

/-- Definitional unfolding of `skewBlockMatrix`. -/
theorem skewBlockMatrix_def {p t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    skewBlockMatrix C = Matrix.fromBlocks 0 C (-Matrix.transpose C) 0 := by
  rfl

@[simp] theorem skewBlockMatrix_inl_inl {p t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p))
    (i i' : Fin t) : skewBlockMatrix C (Sum.inl i) (Sum.inl i') = 0 :=
  Matrix.fromBlocks_apply₁₁ 0 C (-Matrix.transpose C) 0 i i'

@[simp] theorem skewBlockMatrix_inl_inr {p t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p))
    (i : Fin t) (j : Fin s) : skewBlockMatrix C (Sum.inl i) (Sum.inr j) = C i j :=
  Matrix.fromBlocks_apply₁₂ 0 C (-Matrix.transpose C) 0 i j

@[simp] theorem skewBlockMatrix_inr_inl {p t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p))
    (j : Fin s) (i : Fin t) : skewBlockMatrix C (Sum.inr j) (Sum.inl i) = -C i j := by
  rw [skewBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply]

@[simp] theorem skewBlockMatrix_inr_inr {p t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p))
    (j j' : Fin s) : skewBlockMatrix C (Sum.inr j) (Sum.inr j') = 0 :=
  Matrix.fromBlocks_apply₂₂ 0 C (-Matrix.transpose C) 0 j j'

/-- Skew-pairing formula for `bilinearCocycleOfMatrix p hr C`:
`skewPairing α (a, b) (a', b') = ξ ^ (mᵀ C k' - kᵀ Cᵀ m')`, matching the action of
`skewBlockMatrix C`. -/
theorem skewPairing_bilinearCocycleOfMatrix (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    (a a' : G₁ p r) (b b' : G₂ p s) :
    let m : Fin t → ZMod p := fun i ↦ castToZModP p (hr i) (a i).toAdd
    let m' : Fin t → ZMod p := fun i ↦ castToZModP p (hr i) (a' i).toAdd
    let k : Fin s → ZMod p := fun j ↦ (b j).toAdd
    let k' : Fin s → ZMod p := fun j ↦ (b' j).toAdd
    skewPairing (bilinearCocycleOfMatrix p hr C) (a, b) (a', b') =
      zmodUnitHom p (Multiplicative.ofAdd
        (∑ i : Fin t, ∑ j : Fin s, m' i * C i j * k j -
          ∑ i : Fin t, ∑ j : Fin s, m i * C i j * k' j)) := by
  intro m m' k k'
  rw [skewPairing_def, bilinearCocycleOfMatrix_def, bilinearCocycleOfMatrix_def,
    bilinearPairingOfMatrix_def, bilinearPairingOfMatrix_def,
    ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]

end AbelianDirectProductSetup

section MultiplicationOrderErratum

/-- Genuine-carrier counterexample to the literal multiplication-order convention `ρ(gh) =
α(g,h) ρ(g) ρ(h)` (`Proj_Abelian.tex`, line 141): on `AbelianPProd 3 (fun _ ↦ 1) 1` with the
bilinear cocycle `bilinearCocycleOfMatrix 3 hr !![1]`, the `3`-dimensional clock-and-shift
representation `τ` satisfies the standard left-cocycle identity `IsProjectiveRep τ α` used
throughout the paper, whereas `τ (g₁ * g₂) v = (α g₁ g₂ : ℂ) • τ g₁ (τ g₂ v)` fails. -/
theorem isProjectiveRep_erratum1_counterexample :
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let hr : ∀ i : Fin 1, 1 ≤ r i := fun _ ↦ le_rfl
    let C : Matrix (Fin 1) (Fin 1) (ZMod 3) := Matrix.of fun _ _ ↦ 1
    let α := bilinearCocycleOfMatrix 3 hr C
    ∃ (τ : AbelianPProd 3 r 1 → (ZMod 3 → ℂ) ≃ₗ[ℂ] (ZMod 3 → ℂ)),
      IsProjectiveRep τ α ∧
        ¬ (∀ (g₁ g₂ : AbelianPProd 3 r 1) (v : ZMod 3 → ℂ),
          τ (g₁ * g₂) v = (α g₁ g₂ : ℂ) • τ g₁ (τ g₂ v)) := by
  intro r hr C α
  let σ : ZMod 3 → ℂˣ := fun c ↦ zmodUnitHom 3 (Multiplicative.ofAdd c)
  have hσ_add (x y : ZMod 3) : σ (x + y) = σ x * σ y := by
    change zmodUnitHom 3 (Multiplicative.ofAdd (x + y)) =
      zmodUnitHom 3 (Multiplicative.ofAdd x) * zmodUnitHom 3 (Multiplicative.ofAdd y)
    rw [ofAdd_add, map_mul]
  let τ : AbelianPProd 3 r 1 → (ZMod 3 → ℂ) ≃ₗ[ℂ] (ZMod 3 → ℂ) := fun ⟨a, b⟩ ↦
    let m : ZMod 3 := castToZModP 3 (hr 0) (a 0).toAdd
    let k : ZMod 3 := (b 0).toAdd
    { toFun := fun v j ↦ (σ (-(j * m)) : ℂ) * v (j - k)
      map_add' := fun u v ↦ funext fun j ↦ by simp [mul_add]
      map_smul' := fun c v ↦ funext fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun v j ↦ (σ ((j + k) * m) : ℂ) * v (j + k)
      left_inv := fun v ↦ funext fun j ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, ← hσ_add,
          show (j + k) * m + -((j + k) * m) = 0 by ring]
        simp [σ]
      right_inv := fun v ↦ funext fun j ↦ by
        simp only [sub_add_cancel]
        rw [← mul_assoc, ← Units.val_mul, ← hσ_add,
          show -(j * m) + j * m = 0 by ring]
        simp [σ] }
  let _ := instIsFactorSetBilinearCocycleOfMatrix 3 hr C
  have hτ : IsProjectiveRep τ α := by
    refine IsProjectiveRep.of_map_one_mul_apply ?_ ?_
    · ext v j; simp [τ, σ]
    · rintro ⟨a, b⟩ ⟨a', b'⟩ v
      ext j
      let m := castToZModP 3 (hr 0) (a 0).toAdd
      let m' := castToZModP 3 (hr 0) (a' 0).toAdd
      let k := (b 0).toAdd
      let k' := (b' 0).toAdd
      have hα : α (a, b) (a', b') = σ (m' * k) := by
        simp [α, σ, bilinearCocycleOfMatrix_def, C, m', k]
      change (σ (-(j * m)) : ℂ) * ((σ (-((j - k) * m')) : ℂ) * v (j - k - k')) =
        (α (a, b) (a', b') : ℂ) *
          ((σ (-(j * castToZModP 3 (hr 0) ((a * a') 0).toAdd)) : ℂ) *
            v (j - ((b * b') 0).toAdd))
      rw [hα, Pi.mul_apply, Pi.mul_apply, toAdd_mul, toAdd_mul, map_add,
        ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← hσ_add, ← hσ_add,
        sub_sub]
      change (σ (-(j * m) + -((j - k) * m')) : ℂ) * v (j - (k + k')) =
        (σ (m' * k + -(j * (m + m'))) : ℂ) * v (j - (k + k'))
      rw [show -(j * m) + -((j - k) * m') = m' * k + -(j * (m + m')) by ring]
  refine ⟨τ, hτ, fun hrev ↦ ?_⟩
  let g₁ : AbelianPProd 3 r 1 := (1, yGen 3 1 0)
  let g₂ : AbelianPProd 3 r 1 := (xGen 3 r 0, 1)
  let v : ZMod 3 → ℂ := fun j ↦ if j = 0 then 1 else 0
  have h1 := congrFun (hrev g₁ g₂ v) 1
  simp only [hτ.mul_apply g₁ g₂ v, Pi.smul_apply, smul_eq_mul, ← mul_assoc] at h1
  have hne : τ (g₁ * g₂) v 1 ≠ 0 := by
    change (σ (-(1 * castToZModP 3 (hr 0) ((1 * xGen 3 r 0) 0).toAdd)) : ℂ) *
      v (1 - ((yGen 3 1 0 * 1) 0).toAdd) ≠ 0
    have hv : v (1 - ((yGen 3 1 0 * 1) 0).toAdd) = 1 := by simp [v, yGen_apply]
    rw [hv, mul_one]
    exact Units.ne_zero _
  have hsq : (α g₁ g₂ : ℂ) * (α g₁ g₂ : ℂ) = 1 := by
    have hmul0 : ((α g₁ g₂ : ℂ) * (α g₁ g₂ : ℂ) - 1) * τ (g₁ * g₂) v 1 = 0 := by
      linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hne)
  have hαval : α g₁ g₂ = xi 3 := by
    have hp := bilinearPairingOfMatrix_xGen_yGen 3 hr C 0 0
    have hC00 : C 0 0 = 1 := rfl
    rw [hC00, ZMod.val_one, pow_one] at hp
    simpa [α, g₁, g₂, bilinearCocycleOfMatrix_def] using hp
  have hpow : xi 3 ^ 2 = 1 := Units.ext <| by
    push_cast; rw [sq, ← hαval]; exact hsq
  have hdvd : 3 ∣ 2 := (xi_pow_eq_one_iff 3 2).mp hpow
  omega

end MultiplicationOrderErratum

end Papers.arxiv_2311_11049
