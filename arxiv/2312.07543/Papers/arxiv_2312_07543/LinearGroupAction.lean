module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, "An elementary and direct
   computation of cohomology with and without a group action", arXiv:2312.07543,
   https://arxiv.org/abs/2312.07543. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Group Actions on Real Linear Spaces, Equivariant Maps, and Invariant Range Quotients

This module formalizes Section 1 (including Subsection 1.1) of Makiko Sasada,
*An elementary and direct computation of cohomology with and without a group action*
(`arXiv:2312.07543`), under standard Lean axioms.

Given real vector spaces `U` and `W` equipped with linear actions of a group `G` and a
`G`-equivariant linear map `π : U →ₗ[ℝ] W`, let `U^G` and `W^G` denote the `G`-fixed subspaces
and `π(U)^G = π(U) ∩ W^G`. Because `π` is `G`-equivariant, `π(U^G) ⊆ π(U)^G`, and the main object
of study is the quotient space `π(U)^G / π(U^G)`.

## Main declarations

* `Papers.arxiv_2312_07543.fixedSubmodule`: the `G`-invariant submodule `U^G`.
* `Papers.arxiv_2312_07543.invRange`: the invariant image `π(U)^G = π(U) ∩ W^G`.
* `Papers.arxiv_2312_07543.invRangeQuotient`: the quotient vector space `π(U)^G / π(U^G)`,
  equipped with `invRangeQuotientMk`, `invRangeQuotientLift`, and
  `invRangeQuotientEquivOfSurjective`.
* `Papers.arxiv_2312_07543.diffMap` and `Papers.arxiv_2312_07543.kerPiPow`: the difference map
  `u ↦ (g_i • u - u)_i` and the product submodule `(ker π)^d`.
* `Papers.arxiv_2312_07543.finiteDimensional_invRangeQuotient`,
  `Papers.arxiv_2312_07543.finrank_invRangeQuotient_le`,
  `Papers.arxiv_2312_07543.finrank_invRangeQuotient_eq_mul_iff`, and
  `Papers.arxiv_2312_07543.prop_decomp`: finite-dimensionality, the upper bound
  `dim(π(U)^G / π(U^G)) ≤ dim(ker π) * d` for a `d`-generated group `G`, and the necessary and
  sufficient conditions for equality.
* `Papers.arxiv_2312_07543.cor_decomp` and `Papers.arxiv_2312_07543.corDecompEquiv`:
  canonical decomposition of elements of `π(U)^G` modulo `π(U^G)` via Kronecker-delta cocycle
  lifts, with uniqueness of coefficients independent of the chosen lifts.
* `Papers.arxiv_2312_07543.preimageInv`,
  `Papers.arxiv_2312_07543.smul_eq_of_abelianization_eq`,
  `Papers.arxiv_2312_07543.AbelianizationFreePart`, and
  `Papers.arxiv_2312_07543.toAbelianizationFreePart`: when `ker π ≤ U^G`, the action of `G` on
  `π⁻¹(W^G)` factors through the torsion-free part of the abelianization `G^ab`.
* `Papers.arxiv_2312_07543.finiteDimensional_invRangeQuotient_of_fg_abelianization`,
  `Papers.arxiv_2312_07543.finrank_invRangeQuotient_le_of_fg_abelianization`,
  `Papers.arxiv_2312_07543.prop_general`, and
  `Papers.arxiv_2312_07543.prop_general_freePart`: reduction to the finitely generated
  abelianization rank `d = rank(G^ab)`.

## Source correspondence

* Section 1 setup (`U^G`, `W^G`, `π(U)^G`, `π(U)^G / π(U^G)`): `fixedSubmodule`, `invRange`,
  `map_fixedSubmodule_le_invRange`, `invRangeQuotient`.
* Section 1, Proposition 1.1 (`prop:decomp`): `finiteDimensional_invRangeQuotient`,
  `finrank_invRangeQuotient_le`, `finrank_invRangeQuotient_eq_mul_iff`, `prop_decomp`.
* Section 1, Corollary 1.1 (`cor:decomp`): `kerPiPow_le_range_diffMap_of_delta`,
  `finrank_invRangeQuotient_eq_of_delta`, `cor_decomp`, `corDecompEquiv`.
* Subsection 1.1, Lemma 1.1: `smul_eq_of_abelianization_eq` and
  `smul_eq_of_isOfFinOrder_abelianization`.
* Subsection 1.1, Proposition 1.2 (`prop:general`):
  `finiteDimensional_invRangeQuotient_of_fg_abelianization`,
  `finrank_invRangeQuotient_le_of_fg_abelianization`, `prop_general`, `prop_general_freePart`.
-/

public section

namespace Papers.arxiv_2312_07543

/-! ### Invariant submodules, invariant range quotient, and difference map -/

section Setup

/-- The `G`-fixed `ℝ`-submodule `U^G = {u ∈ U | ∀ g : G, g • u = u}`. -/
def fixedSubmodule (G U : Type*) [Group G] [AddCommGroup U] [Module ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U] : Submodule ℝ U where
  carrier := {u : U | ∀ g : G, g • u = u}
  add_mem' {x y} hx hy g := by rw [smul_add, hx g, hy g]
  zero_mem' g := smul_zero g
  smul_mem' r x hx g := by rw [smul_comm, hx g]
theorem fixedSubmodule_def (G U : Type*) [Group G] [AddCommGroup U] [Module ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U] :
    (fixedSubmodule G U : Set U) = {u : U | ∀ g : G, g • u = u} := by rfl
@[simp, grind =]
theorem mem_fixedSubmodule_iff {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U] {u : U} :
    u ∈ fixedSubmodule G U ↔ ∀ g : G, g • u = u := Iff.rfl

/-- If the range of `g : ι → G` generates `G`, an element of `U` lies in `fixedSubmodule G U` if
and only if it is fixed by every generator `g i`. -/
theorem mem_fixedSubmodule_iff_of_closure_eq_top {G U ι : Type*} [Group G] [AddCommGroup U]
    [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U] {g : ι → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) {u : U} :
    u ∈ fixedSubmodule G U ↔ ∀ i : ι, g i • u = u := by
  refine ⟨fun hu i ↦ hu (g i), fun hu x ↦ ?_⟩
  let S : Subgroup G :=
    { carrier := {h : G | h • u = u}
      mul_mem' := fun {a b} ha hb ↦ by change (a * b) • u = u; rw [mul_smul, hb, ha]
      one_mem' := one_smul G u
      inv_mem' := fun {a} ha ↦ by change a⁻¹ • u = u; rw [inv_smul_eq_iff, ha] }
  have hle : (⊤ : Subgroup G) ≤ S := by
    rw [← hg, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hu i
  exact hle (Subgroup.mem_top x)

/-- The `G`-invariant image submodule `π(U)^G = π(U) ∩ W^G`. -/
def invRange (G : Type*) {U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (π : U →ₗ[ℝ] W) : Submodule ℝ W :=
  LinearMap.range π ⊓ fixedSubmodule G W
theorem invRange_def (G : Type*) {U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] (π : U →ₗ[ℝ] W) :
    invRange G π = LinearMap.range π ⊓ fixedSubmodule G W := by rfl
@[simp, grind =]
theorem mem_invRange_iff {G U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    {π : U →ₗ[ℝ] W} {w : W} :
    w ∈ invRange G π ↔ w ∈ LinearMap.range π ∧ w ∈ fixedSubmodule G W := Iff.rfl

/-- The preimage submodule `π⁻¹(W^G) = {u ∈ U | π u ∈ W^G}`. -/
def preimageInv (G : Type*) {U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (π : U →ₗ[ℝ] W) : Submodule ℝ U :=
  (fixedSubmodule G W).comap π
theorem preimageInv_def (G : Type*) {U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] (π : U →ₗ[ℝ] W) :
    preimageInv G π = (fixedSubmodule G W).comap π := by rfl
@[simp, grind =]
theorem mem_preimageInv_iff {G U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    {π : U →ₗ[ℝ] W} {u : U} :
    u ∈ preimageInv G π ↔ π u ∈ fixedSubmodule G W := Iff.rfl

theorem ker_le_preimageInv {G U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] (π : U →ₗ[ℝ] W) :
    LinearMap.ker π ≤ preimageInv G π := fun _ hu ↦ by
  rw [mem_preimageInv_iff, LinearMap.mem_ker.mp hu]; exact (fixedSubmodule G W).zero_mem

theorem smul_sub_mem_ker_of_mem_preimageInv {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction G U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    {π : U →ₗ[ℝ] W} (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (g : G) {u : U}
    (hu : u ∈ preimageInv G π) : g • u - u ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, hπ, mem_preimageInv_iff.mp hu g, sub_self]

theorem smul_mem_preimageInv {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction G U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    {π : U →ₗ[ℝ] W} (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (g : G) {u : U}
    (hu : u ∈ preimageInv G π) : g • u ∈ preimageInv G π := by
  rw [mem_preimageInv_iff, hπ, mem_preimageInv_iff.mp hu g]; exact hu

/-- The quotient `ℝ`-vector space `π(U)^G / π(U^G)`, modeled as the quotient of `↥(invRange G π)`
by the preimage of `(fixedSubmodule G U).map π`. -/
def invRangeQuotient (G : Type*) {U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (π : U →ₗ[ℝ] W) : Type _ :=
  ↥(invRange G π) ⧸ ((fixedSubmodule G U).map π).comap (invRange G π).subtype

section SetupVars

variable {G U W : Type*} [Group G]
  [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
  [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]

/-- If `π` is `G`-equivariant, the image of `U^G` under `π` is contained in `π(U)^G`. -/
theorem map_fixedSubmodule_le_invRange {π : U →ₗ[ℝ] W}
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) :
    (fixedSubmodule G U).map π ≤ invRange G π := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨⟨u, rfl⟩, fun g ↦ by rw [← hπ, hu g]⟩

theorem fixedSubmodule_le_preimageInv {π : U →ₗ[ℝ] W}
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) :
    fixedSubmodule G U ≤ preimageInv G π :=
  fun u hu g ↦ by rw [← hπ, mem_fixedSubmodule_iff.mp hu g]

instance instAddCommGroupInvRangeQuotient (π : U →ₗ[ℝ] W) :
    AddCommGroup (invRangeQuotient G π) :=
  inferInstanceAs
    (AddCommGroup (↥(invRange G π) ⧸ ((fixedSubmodule G U).map π).comap (invRange G π).subtype))

instance instModuleInvRangeQuotient (π : U →ₗ[ℝ] W) :
    Module ℝ (invRangeQuotient G π) :=
  inferInstanceAs
    (Module ℝ (↥(invRange G π) ⧸ ((fixedSubmodule G U).map π).comap (invRange G π).subtype))

/-- The canonical quotient `ℝ`-linear map `π(U)^G →ₗ[ℝ] π(U)^G / π(U^G)`. -/
def invRangeQuotientMk (π : U →ₗ[ℝ] W) : ↥(invRange G π) →ₗ[ℝ] invRangeQuotient G π :=
  Submodule.mkQ (((fixedSubmodule G U).map π).comap (invRange G π).subtype)

theorem invRangeQuotientMk_surjective (π : U →ₗ[ℝ] W) :
    Function.Surjective (invRangeQuotientMk (G := G) π) := Submodule.mkQ_surjective _

@[simp, grind =]
theorem invRangeQuotientMk_eq_zero_iff {π : U →ₗ[ℝ] W} {x : ↥(invRange G π)} :
    invRangeQuotientMk (G := G) π x = 0 ↔ (x : W) ∈ (fixedSubmodule G U).map π := by
  change Submodule.Quotient.mk x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]

theorem invRangeQuotientMk_eq_iff {π : U →ₗ[ℝ] W} {x y : ↥(invRange G π)} :
    invRangeQuotientMk (G := G) π x = invRangeQuotientMk (G := G) π y ↔
      (x : W) - (y : W) ∈ (fixedSubmodule G U).map π := by
  rw [← sub_eq_zero, ← map_sub, invRangeQuotientMk_eq_zero_iff, Submodule.coe_sub]

/-- Universal lift of an `ℝ`-linear map on `↥(invRange G π)` vanishing on `π(U^G)` to
`invRangeQuotient G π`. -/
def invRangeQuotientLift {V : Type*} [AddCommGroup V] [Module ℝ V] (π : U →ₗ[ℝ] W)
    (f : ↥(invRange G π) →ₗ[ℝ] V)
    (hf : ∀ x : ↥(invRange G π), (x : W) ∈ (fixedSubmodule G U).map π → f x = 0) :
    invRangeQuotient G π →ₗ[ℝ] V :=
  Submodule.liftQ (((fixedSubmodule G U).map π).comap (invRange G π).subtype) f fun x hx ↦ hf x hx

@[simp, grind =]
theorem invRangeQuotientLift_mk {V : Type*} [AddCommGroup V] [Module ℝ V] (π : U →ₗ[ℝ] W)
    (f : ↥(invRange G π) →ₗ[ℝ] V)
    (hf : ∀ x : ↥(invRange G π), (x : W) ∈ (fixedSubmodule G U).map π → f x = 0)
    (x : ↥(invRange G π)) :
    invRangeQuotientLift π f hf (invRangeQuotientMk π x) = f x := by rfl

@[ext]
theorem invRangeQuotient_hom_ext {V : Type*} [AddCommGroup V] [Module ℝ V] {π : U →ₗ[ℝ] W}
    {f₁ f₂ : invRangeQuotient G π →ₗ[ℝ] V}
    (h : f₁.comp (invRangeQuotientMk π) = f₂.comp (invRangeQuotientMk π)) : f₁ = f₂ := by
  ext x; obtain ⟨y, rfl⟩ := invRangeQuotientMk_surjective (G := G) π x
  exact LinearMap.congr_fun h y

/-- Construct an `ℝ`-linear equivalence `invRangeQuotient G π ≃ₗ[ℝ] V` from a surjective linear map
`f : ↥(invRange G π) →ₗ[ℝ] V` whose kernel is precisely `π(U^G) ∩ π(U)^G`. -/
noncomputable def invRangeQuotientEquivOfSurjective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (π : U →ₗ[ℝ] W) (f : ↥(invRange G π) →ₗ[ℝ] V) (hf_surj : Function.Surjective f)
    (hf_ker : ∀ x : ↥(invRange G π), f x = 0 ↔ (x : W) ∈ (fixedSubmodule G U).map π) :
    invRangeQuotient G π ≃ₗ[ℝ] V :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker f) (by ext x; simp [hf_ker])).trans
    (f.quotKerEquivOfSurjective hf_surj)

@[simp, grind =]
theorem invRangeQuotientEquivOfSurjective_mk {V : Type*} [AddCommGroup V] [Module ℝ V]
    (π : U →ₗ[ℝ] W) (f : ↥(invRange G π) →ₗ[ℝ] V) (hf_surj : Function.Surjective f)
    (hf_ker : ∀ x : ↥(invRange G π), f x = 0 ↔ (x : W) ∈ (fixedSubmodule G U).map π)
    (x : ↥(invRange G π)) :
    invRangeQuotientEquivOfSurjective π f hf_surj hf_ker (invRangeQuotientMk π x) = f x := by rfl

/-- The difference `ℝ`-linear map `u ↦ (i ↦ g i • u - u)` associated to `d` elements of `G`. -/
def diffMap {d : ℕ} (g : Fin d → G) : U →ₗ[ℝ] (Fin d → U) where
  toFun u i := g i • u - u
  map_add' u v := by ext i; simp [smul_add, add_sub_add_comm]
  map_smul' r u := by ext i; simp [smul_sub, smul_comm (g i) r u]
theorem diffMap_def {d : ℕ} (g : Fin d → G) (u : U) : diffMap g u = fun i ↦ g i • u - u := by rfl
@[simp, grind =]
theorem diffMap_apply {d : ℕ} (g : Fin d → G) (u : U) (i : Fin d) :
    diffMap g u i = g i • u - u := by rfl

/-- When the entries of `g : Fin d → G` generate `G`, the kernel of `diffMap g` is `U^G`. -/
theorem ker_diffMap_eq_fixedSubmodule {d : ℕ} {g : Fin d → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    LinearMap.ker (diffMap (U := U) g) = fixedSubmodule G U := by
  ext u; rw [LinearMap.mem_ker, mem_fixedSubmodule_iff_of_closure_eq_top hg, funext_iff]
  simp [sub_eq_zero]

end SetupVars

/-- The `d`-fold product submodule `(ker π)^d` inside `Fin d → U`. -/
def kerPiPow {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (π : U →ₗ[ℝ] W) (d : ℕ) : Submodule ℝ (Fin d → U) :=
  Submodule.pi Set.univ fun _ : Fin d ↦ LinearMap.ker π
theorem kerPiPow_def {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (π : U →ₗ[ℝ] W) (d : ℕ) :
    kerPiPow π d = Submodule.pi Set.univ fun _ : Fin d ↦ LinearMap.ker π := by rfl
@[simp, grind =]
theorem mem_kerPiPow_iff {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {π : U →ₗ[ℝ] W} {d : ℕ} {v : Fin d → U} :
    v ∈ kerPiPow π d ↔ ∀ i : Fin d, v i ∈ LinearMap.ker π := by simp [kerPiPow]

/-- Canonical `ℝ`-linear equivalence `↥(kerPiPow π d) ≃ₗ[ℝ] (Fin d → ↥(LinearMap.ker π))`. -/
def kerPiPowEquiv {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (π : U →ₗ[ℝ] W) (d : ℕ) : ↥(kerPiPow π d) ≃ₗ[ℝ] (Fin d → ↥(LinearMap.ker π)) where
  toFun v i := ⟨v.1 i, mem_kerPiPow_iff.mp v.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, mem_kerPiPow_iff.mpr fun i ↦ (f i).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance instFiniteDimensionalKerPiPow {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (π : U →ₗ[ℝ] W) (d : ℕ) [FiniteDimensional ℝ (LinearMap.ker π)] :
    FiniteDimensional ℝ (kerPiPow π d) :=
  FiniteDimensional.of_injective (kerPiPowEquiv π d).toLinearMap (kerPiPowEquiv π d).injective

theorem finrank_kerPiPow {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (π : U →ₗ[ℝ] W) (d : ℕ) [FiniteDimensional ℝ (LinearMap.ker π)] :
    Module.finrank ℝ (kerPiPow π d) = d * Module.finrank ℝ (LinearMap.ker π) := by
  rw [(kerPiPowEquiv π d).finrank_eq, Module.finrank_pi_fintype]; simp

end Setup

/-! ### Dimension bound and equality criterion for finitely generated groups -/

section PropDecomp

variable {G U W : Type*} [Group G]
  [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
  [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {π : U →ₗ[ℝ] W}

private theorem mem_preimageInv_iff_diffMap_mem_kerPiPow
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) {d : ℕ} {g : Fin d → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) {u : U} :
    u ∈ preimageInv G π ↔ diffMap g u ∈ kerPiPow π d := by
  rw [mem_preimageInv_iff, mem_fixedSubmodule_iff_of_closure_eq_top hg, mem_kerPiPow_iff]
  exact forall_congr' fun i ↦ by rw [LinearMap.mem_ker, diffMap_apply, map_sub, hπ, sub_eq_zero]

private noncomputable def invRangeQuotientEquivPreimageQuot
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) :
    invRangeQuotient G π ≃ₗ[ℝ]
      ↥(preimageInv G π) ⧸
        ((fixedSubmodule G U).comap (preimageInv G π).subtype ⊔
          (LinearMap.ker π).comap (preimageInv G π).subtype) := by
  let p : ↥(preimageInv G π) →ₗ[ℝ] ↥(invRange G π) :=
    { toFun := fun u ↦ ⟨π u.1, ⟨u.1, rfl⟩, u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add π u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul π r u.1) }
  let q := (invRangeQuotientMk (G := G) π).comp p
  have hp_surj : Function.Surjective p := fun ⟨_, ⟨u, hu⟩, hw⟩ ↦
    ⟨⟨u, by rw [mem_preimageInv_iff, hu]; exact hw⟩, Subtype.ext hu⟩
  have hker_eq : LinearMap.ker q =
      (fixedSubmodule G U).comap (preimageInv G π).subtype ⊔
        (LinearMap.ker π).comap (preimageInv G π).subtype := by
    ext ⟨u, hu⟩
    simp only [q, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      invRangeQuotientMk_eq_zero_iff, p, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_map]
    refine ⟨fun ⟨u₀, hu₀, hπeq⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have hk : u - u₀ ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, hπeq, sub_self]
      have hsum : (⟨u₀, fixedSubmodule_le_preimageInv hπ hu₀⟩ : ↥(preimageInv G π)) +
          ⟨u - u₀, ker_le_preimageInv π hk⟩ = ⟨u, hu⟩ := Subtype.ext (add_sub_cancel u₀ u)
      rw [← hsum]; exact Submodule.add_mem_sup hu₀ hk
    · rcases Submodule.mem_sup.mp hmem with ⟨⟨u₀, _⟩, hu₀, ⟨k, _⟩, hk, hsum⟩
      have hu_eq : u₀ + k = u := congrArg Subtype.val hsum
      have hk0 : π k = 0 := hk
      exact ⟨u₀, hu₀, by rw [← hu_eq, map_add, hk0, add_zero]⟩
  exact (q.quotKerEquivOfSurjective ((invRangeQuotientMk_surjective (G := G) π).comp hp_surj)).symm
    |>.trans (Submodule.quotEquivOfEq _ _ hker_eq)

private noncomputable def preimageQuotFixedEquivRangeInfKerPiPow
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    (↥(preimageInv G π) ⧸ (fixedSubmodule G U).comap (preimageInv G π).subtype) ≃ₗ[ℝ]
      ↥(LinearMap.range (diffMap g) ⊓ kerPiPow π d) := by
  let δ : ↥(preimageInv G π) →ₗ[ℝ] ↥(LinearMap.range (diffMap g) ⊓ kerPiPow π d) :=
    { toFun := fun u ↦
        ⟨diffMap g u.1, ⟨u.1, rfl⟩, (mem_preimageInv_iff_diffMap_mem_kerPiPow hπ hg).mp u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (diffMap g) u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (diffMap g) r u.1) }
  have hδ_surj : Function.Surjective δ := fun ⟨_, ⟨u, hu⟩, hv⟩ ↦
    ⟨⟨u, (mem_preimageInv_iff_diffMap_mem_kerPiPow hπ hg).mpr (by rw [hu]; exact hv)⟩,
      Subtype.ext hu⟩
  have hδ_ker : LinearMap.ker δ = (fixedSubmodule G U).comap (preimageInv G π).subtype := by
    ext ⟨u, hu⟩; change δ ⟨u, hu⟩ = 0 ↔ u ∈ fixedSubmodule G U; rw [Subtype.ext_iff]
    change diffMap g u = 0 ↔ u ∈ fixedSubmodule G U
    rw [← LinearMap.mem_ker, ker_diffMap_eq_fixedSubmodule hg]
  exact (Submodule.quotEquivOfEq _ _ hδ_ker.symm).trans (δ.quotKerEquivOfSurjective hδ_surj)

/-- When `ker π` is finite-dimensional and `G` is generated by `d` elements, the quotient space
`π(U)^G / π(U^G)` is finite-dimensional over `ℝ` (even when `U` and `W` are infinite-dimensional).
-/
theorem finiteDimensional_invRangeQuotient
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) [FiniteDimensional ℝ (LinearMap.ker π)]
    {d : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    FiniteDimensional ℝ (invRangeQuotient G π) := by
  let N₀ := (fixedSubmodule G U).comap (preimageInv G π).subtype
  let K₀ := (LinearMap.ker π).comap (preimageInv G π).subtype
  have _ : FiniteDimensional ℝ ↥(LinearMap.range (diffMap g) ⊓ kerPiPow π d) :=
    Submodule.finiteDimensional_inf_right (LinearMap.range (diffMap g)) (kerPiPow π d)
  have _ : FiniteDimensional ℝ (↥(preimageInv G π) ⧸ N₀) :=
    (preimageQuotFixedEquivRangeInfKerPiPow hπ g hg).symm.finiteDimensional
  have _ : FiniteDimensional ℝ (↥(preimageInv G π) ⧸ (N₀ ⊔ K₀)) :=
    Module.Finite.of_surjective (Submodule.factor (le_sup_left : N₀ ≤ N₀ ⊔ K₀))
      (Submodule.factor_surjective le_sup_left)
  exact (invRangeQuotientEquivPreimageQuot hπ).symm.finiteDimensional

/-- Upper bound `dim_ℝ (π(U)^G / π(U^G)) ≤ dim_ℝ (ker π) * d` for a `G`-equivariant linear map `π`
when `ker π` is finite-dimensional and `G` is generated by `d` elements. -/
theorem finrank_invRangeQuotient_le
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) [FiniteDimensional ℝ (LinearMap.ker π)]
    {d : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    Module.finrank ℝ (invRangeQuotient G π) ≤ Module.finrank ℝ (LinearMap.ker π) * d := by
  let N₀ := (fixedSubmodule G U).comap (preimageInv G π).subtype
  let K₀ := (LinearMap.ker π).comap (preimageInv G π).subtype
  let L := LinearMap.range (diffMap g) ⊓ kerPiPow π d
  have _ : FiniteDimensional ℝ L :=
    Submodule.finiteDimensional_inf_right (LinearMap.range (diffMap g)) (kerPiPow π d)
  have _ : FiniteDimensional ℝ (↥(preimageInv G π) ⧸ N₀) :=
    (preimageQuotFixedEquivRangeInfKerPiPow hπ g hg).symm.finiteDimensional
  calc
    Module.finrank ℝ (invRangeQuotient G π)
      = Module.finrank ℝ (↥(preimageInv G π) ⧸ (N₀ ⊔ K₀)) :=
        (invRangeQuotientEquivPreimageQuot hπ).finrank_eq
    _ ≤ Module.finrank ℝ (↥(preimageInv G π) ⧸ N₀) :=
        LinearMap.finrank_le_finrank_of_surjective
          (Submodule.factor_surjective (le_sup_left : N₀ ≤ N₀ ⊔ K₀))
    _ = Module.finrank ℝ L := (preimageQuotFixedEquivRangeInfKerPiPow hπ g hg).finrank_eq
    _ ≤ Module.finrank ℝ (kerPiPow π d) :=
        LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective inf_le_right)
    _ = Module.finrank ℝ (LinearMap.ker π) * d := by rw [finrank_kerPiPow, Nat.mul_comm]

/-- Equality `dim_ℝ (π(U)^G / π(U^G)) = dim_ℝ (ker π) * d` holds if and only if both
`ker π ≤ U^G` and `(ker π)^d ≤ range (diffMap g)`. -/
theorem finrank_invRangeQuotient_eq_mul_iff
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) [FiniteDimensional ℝ (LinearMap.ker π)]
    {d : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    Module.finrank ℝ (invRangeQuotient G π) = Module.finrank ℝ (LinearMap.ker π) * d ↔
      LinearMap.ker π ≤ fixedSubmodule G U ∧ kerPiPow π d ≤ LinearMap.range (diffMap g) := by
  let N₀ := (fixedSubmodule G U).comap (preimageInv G π).subtype
  let K₀ := (LinearMap.ker π).comap (preimageInv G π).subtype
  let L := LinearMap.range (diffMap g) ⊓ kerPiPow π d
  let φ := Submodule.factor (le_sup_left : N₀ ≤ N₀ ⊔ K₀)
  have _ : FiniteDimensional ℝ L :=
    Submodule.finiteDimensional_inf_right (LinearMap.range (diffMap g)) (kerPiPow π d)
  have _ : FiniteDimensional ℝ (↥(preimageInv G π) ⧸ N₀) :=
    (preimageQuotFixedEquivRangeInfKerPiPow hπ g hg).symm.finiteDimensional
  have hfac_surj : Function.Surjective φ := Submodule.factor_surjective le_sup_left
  have _ : FiniteDimensional ℝ (↥(preimageInv G π) ⧸ (N₀ ⊔ K₀)) :=
    Module.Finite.of_surjective φ hfac_surj
  have h_eq_inv : Module.finrank ℝ (invRangeQuotient G π) =
      Module.finrank ℝ (↥(preimageInv G π) ⧸ (N₀ ⊔ K₀)) :=
    (invRangeQuotientEquivPreimageQuot hπ).finrank_eq
  have h_eq_L : Module.finrank ℝ (↥(preimageInv G π) ⧸ N₀) = Module.finrank ℝ L :=
    (preimageQuotFixedEquivRangeInfKerPiPow hπ g hg).finrank_eq
  have h_rn : Module.finrank ℝ (↥(preimageInv G π) ⧸ (N₀ ⊔ K₀)) +
      Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ (↥(preimageInv G π) ⧸ N₀) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rwa [LinearMap.range_eq_top.mpr hfac_surj, finrank_top] at hrn
  have hle_L : Module.finrank ℝ L ≤ Module.finrank ℝ (kerPiPow π d) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective inf_le_right)
  have h_ker_pow : Module.finrank ℝ (kerPiPow π d) = Module.finrank ℝ (LinearMap.ker π) * d := by
    rw [finrank_kerPiPow, Nat.mul_comm]
  have h_first :
      Module.finrank ℝ (↥(preimageInv G π) ⧸ (N₀ ⊔ K₀)) =
        Module.finrank ℝ (↥(preimageInv G π) ⧸ N₀) ↔ LinearMap.ker π ≤ fixedSubmodule G U := by
    have hzero : Module.finrank ℝ (↥(preimageInv G π) ⧸ (N₀ ⊔ K₀)) =
        Module.finrank ℝ (↥(preimageInv G π) ⧸ N₀) ↔ Module.finrank ℝ (LinearMap.ker φ) = 0 := by
      omega
    rw [hzero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    refine ⟨fun hbot u hu ↦ ?_, fun hle x hx ↦ ?_⟩
    · have hφ0 : (Submodule.Quotient.mk ⟨u, ker_le_preimageInv π hu⟩ : ↥(preimageInv G π) ⧸ N₀) ∈
          LinearMap.ker φ := (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right hu)
      exact (Submodule.Quotient.mk_eq_zero N₀).mp (hbot _ hφ0)
    · obtain ⟨⟨u, hu_pre⟩, rfl⟩ := Submodule.Quotient.mk_surjective N₀ x
      have hsup_le : N₀ ⊔ K₀ ≤ N₀ := sup_le le_rfl fun _ hv ↦ hle hv
      exact (Submodule.Quotient.mk_eq_zero N₀).mpr
        (hsup_le ((Submodule.Quotient.mk_eq_zero (N₀ ⊔ K₀)).mp hx))
  have h_second :
      Module.finrank ℝ L = Module.finrank ℝ (kerPiPow π d) ↔
        kerPiPow π d ≤ LinearMap.range (diffMap g) := by
    refine ⟨fun heq ↦ ?_, fun hle ↦ by rw [show L = kerPiPow π d from inf_eq_right.mpr hle]⟩
    rw [← Submodule.eq_of_le_of_finrank_eq inf_le_right heq]; exact inf_le_left
  rw [h_eq_inv, ← h_ker_pow, ← h_first, ← h_second, ← h_eq_L]; omega

/-- Combined dimension bound and equality characterization for `invRangeQuotient G π` when `ker π`
is finite-dimensional and `G` is generated by `d` elements. -/
theorem prop_decomp
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) [FiniteDimensional ℝ (LinearMap.ker π)]
    {d : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    Module.finrank ℝ (invRangeQuotient G π) ≤ Module.finrank ℝ (LinearMap.ker π) * d ∧
      (Module.finrank ℝ (invRangeQuotient G π) = Module.finrank ℝ (LinearMap.ker π) * d ↔
        LinearMap.ker π ≤ fixedSubmodule G U ∧ kerPiPow π d ≤ LinearMap.range (diffMap g)) :=
  ⟨finrank_invRangeQuotient_le hπ g hg, finrank_invRangeQuotient_eq_mul_iff hπ g hg⟩

end PropDecomp

/-! ### Explicit decomposition via Kronecker-delta cocycle lifts -/

section CorDecomp

private theorem diffMap_linearComb_delta {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
    [AddCommGroup W] [Module ℝ W] {π : U →ₗ[ℝ] W} {m d : ℕ}
    (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G) (u_jk : Fin d → Fin m → U)
    (hu : ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0)
    (a : Fin d → Fin m → ℝ) (i : Fin d) :
    diffMap g (∑ j : Fin d, ∑ k : Fin m, a j k • u_jk j k) i = ∑ k : Fin m, a i k • (b k : U) := by
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin d, diffMap g (∑ k : Fin m, a j k • u_jk j k) i =
      if i = j then ∑ k : Fin m, a j k • (b k : U) else 0 := fun j ↦ by
    rw [map_sum, Finset.sum_apply]; simp_rw [map_smul, Pi.smul_apply, diffMap_apply, hu]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq]; simp

/-- If `u_jk : Fin d → Fin m → U` satisfies `g i • u_jk j k - u_jk j k = δ_{i,j} b_k` for a basis
`b` of `ker π`, then `(ker π)^d ≤ range (diffMap g)`. -/
theorem kerPiPow_le_range_diffMap_of_delta {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
    [AddCommGroup W] [Module ℝ W] {π : U →ₗ[ℝ] W} {m d : ℕ}
    (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G) (u_jk : Fin d → Fin m → U)
    (hu : ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0) :
    kerPiPow π d ≤ LinearMap.range (diffMap g) := by
  intro v hv
  let a : Fin d → Fin m → ℝ := fun j k ↦ b.repr ⟨v j, mem_kerPiPow_iff.mp hv j⟩ k
  refine ⟨∑ j : Fin d, ∑ k : Fin m, a j k • u_jk j k, ?_⟩
  ext i; rw [diffMap_linearComb_delta b g u_jk hu a i]
  have hsum := congrArg (LinearMap.ker π).subtype (b.sum_repr ⟨v i, mem_kerPiPow_iff.mp hv i⟩)
  rw [map_sum] at hsum; exact hsum

/-- Given a basis `b` of `ker π`, `(ker π)^d ≤ range (diffMap g)` holds if and only if there exist
Kronecker-delta lifts `u_jk` with `g i • u_jk j k - u_jk j k = δ_{i,j} b_k`. -/
theorem kerPiPow_le_range_diffMap_iff_exists_delta {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
    [AddCommGroup W] [Module ℝ W] {π : U →ₗ[ℝ] W} {m d : ℕ}
    (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G) :
    kerPiPow π d ≤ LinearMap.range (diffMap g) ↔
      ∃ u_jk : Fin d → Fin m → U,
        ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0 := by
  refine ⟨fun hle ↦ ?_, fun ⟨u_jk, hu⟩ ↦ kerPiPow_le_range_diffMap_of_delta b g u_jk hu⟩
  choose u_jk hu_jk using fun (j : Fin d) (k : Fin m) ↦
    let hv : (fun i : Fin d ↦ if i = j then (b k : U) else 0) ∈ kerPiPow π d := by
      rw [mem_kerPiPow_iff]; intro i; split_ifs; exacts [(b k).2, (LinearMap.ker π).zero_mem]
    hle hv
  exact ⟨u_jk, fun i j k ↦ congrFun (hu_jk j k) i⟩

variable {G U W : Type*} [Group G]
  [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
  [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] {π : U →ₗ[ℝ] W}

/-- Under `ker π ≤ U^G` and Kronecker-delta lifts `u_jk`, `dim_ℝ (π(U)^G / π(U^G)) = m * d`. -/
theorem finrank_invRangeQuotient_eq_of_delta {m d : ℕ}
    (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) (u_jk : Fin d → Fin m → U)
    (hu : ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0) :
    Module.finrank ℝ (invRangeQuotient G π) = m * d := by
  have _ : FiniteDimensional ℝ (LinearMap.ker π) := Module.Finite.of_basis b
  have hbm : Module.finrank ℝ (LinearMap.ker π) = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hiff := finrank_invRangeQuotient_eq_mul_iff hπ g hg
  rw [hbm] at hiff; exact hiff.mpr ⟨hker, kerPiPow_le_range_diffMap_of_delta b g u_jk hu⟩

/-- Given a basis `b` of `ker π` and generators `g` of `G`, `dim_ℝ (π(U)^G / π(U^G)) = m * d`
holds if and only if `ker π ≤ U^G` and Kronecker-delta lifts `u_jk` exist. -/
theorem finrank_invRangeQuotient_eq_iff_exists_delta {m d : ℕ}
    (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) :
    Module.finrank ℝ (invRangeQuotient G π) = m * d ↔
      LinearMap.ker π ≤ fixedSubmodule G U ∧
        ∃ u_jk : Fin d → Fin m → U,
          ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0 := by
  have _ : FiniteDimensional ℝ (LinearMap.ker π) := Module.Finite.of_basis b
  have hbm : Module.finrank ℝ (LinearMap.ker π) = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hiff := finrank_invRangeQuotient_eq_mul_iff hπ g hg
  rw [hbm, kerPiPow_le_range_diffMap_iff_exists_delta b g] at hiff; exact hiff

/-- Decomposition of every `w ∈ π(U)^G` as `π (∑ j, ∑ k, a j k • u_jk j k + u)` with `u ∈ U^G`,
where the real coefficients `a` are uniquely determined by `b`, `g`, and `w` and are independent of
the choice of Kronecker-delta lifts `u_jk`. -/
theorem cor_decomp {m d : ℕ}
    (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) (u_jk : Fin d → Fin m → U)
    (hu : ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0)
    {w : W} (hw : w ∈ invRange G π) :
    ∃ a : Fin d → Fin m → ℝ,
      (∃ u ∈ fixedSubmodule G U, w = π (∑ j, ∑ k, a j k • u_jk j k + u)) ∧
      ∀ (u_jk' : Fin d → Fin m → U),
        (∀ i j k, g i • u_jk' j k - u_jk' j k = if i = j then (b k : U) else 0) →
        ∀ (a' : Fin d → Fin m → ℝ) (u' : U), u' ∈ fixedSubmodule G U →
          w = π (∑ j, ∑ k, a' j k • u_jk' j k + u') → a' = a := by
  rcases hw with ⟨⟨u₀, rfl⟩, hw_fixed⟩
  have hdiff_u₀ := (mem_preimageInv_iff_diffMap_mem_kerPiPow hπ hg).mp hw_fixed
  let a : Fin d → Fin m → ℝ := fun j k ↦ b.repr ⟨diffMap g u₀ j, mem_kerPiPow_iff.mp hdiff_u₀ j⟩ k
  have ha_sum : ∀ i : Fin d, ∑ k : Fin m, a i k • (b k : U) = diffMap g u₀ i := fun i ↦ by
    have h := congrArg (LinearMap.ker π).subtype
      (b.sum_repr ⟨diffMap g u₀ i, mem_kerPiPow_iff.mp hdiff_u₀ i⟩)
    rw [map_sum] at h; exact h
  refine ⟨a, ⟨u₀ - ∑ j, ∑ k, a j k • u_jk j k, ?_, by rw [add_sub_cancel]⟩, ?_⟩
  · rw [← ker_diffMap_eq_fixedSubmodule hg, LinearMap.mem_ker, map_sub]; ext i
    rw [Pi.sub_apply, Pi.zero_apply, diffMap_linearComb_delta b g u_jk hu a i, ha_sum i, sub_self]
  · intro u_jk' hu' a' u' hu'fixed hw'
    let s' : U := ∑ j, ∑ k, a' j k • u_jk' j k
    have hfixed_diff : s' + u' - u₀ ∈ fixedSubmodule G U :=
      hker (by rw [LinearMap.mem_ker, map_sub, ← hw', sub_self])
    rw [← ker_diffMap_eq_fixedSubmodule hg, LinearMap.mem_ker] at hfixed_diff hu'fixed
    have hds' : diffMap g s' = diffMap g u₀ := by
      rw [map_sub, map_add, hu'fixed, add_zero, sub_eq_zero] at hfixed_diff; exact hfixed_diff
    ext i k
    have hi : ∑ l : Fin m, a' i l • (b l : U) = ∑ l : Fin m, a i l • (b l : U) := by
      rw [← diffMap_linearComb_delta b g u_jk' hu' a' i, hds', ha_sum i]
    have hi_sub : (∑ l : Fin m, a' i l • b l : ↥(LinearMap.ker π)) = ∑ l : Fin m, a i l • b l :=
      (LinearMap.ker π).subtype_injective (by simpa [map_sum, map_smul] using hi)
    simpa [map_sum, map_smul, Finsupp.sum_fintype, Finsupp.single_apply] using
      congrArg (fun x ↦ b.repr x k) hi_sub

/-- Canonical `ℝ`-linear isomorphism `invRangeQuotient G π ≃ₗ[ℝ] (Fin d → Fin m → ℝ)` assigning
to each class `[w]` in `π(U)^G / π(U^G)` its unique coefficient matrix from `cor_decomp`. -/
noncomputable def corDecompEquiv {m d : ℕ}
    (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) (u_jk : Fin d → Fin m → U)
    (hu : ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0) :
    invRangeQuotient G π ≃ₗ[ℝ] (Fin d → Fin m → ℝ) := by
  have hu_inv : ∀ (j : Fin d) (k : Fin m), π (u_jk j k) ∈ invRange G π := fun j k ↦ by
    refine ⟨⟨u_jk j k, rfl⟩, ?_⟩; change u_jk j k ∈ preimageInv G π
    rw [mem_preimageInv_iff_diffMap_mem_kerPiPow hπ hg, mem_kerPiPow_iff]
    intro i; rw [diffMap_apply, hu]; split_ifs; exacts [(b k).2, (LinearMap.ker π).zero_mem]
  have hsum_inv : ∀ a : Fin d → Fin m → ℝ, π (∑ j, ∑ k, a j k • u_jk j k) ∈ invRange G π :=
    fun a ↦ by
      rw [map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [map_smul]; exact Submodule.smul_mem _ _ (hu_inv j k)
  let ψ : (Fin d → Fin m → ℝ) →ₗ[ℝ] invRangeQuotient G π :=
    { toFun := fun a ↦ invRangeQuotientMk (G := G) π ⟨π (∑ j, ∑ k, a j k • u_jk j k), hsum_inv a⟩
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]; congr 1; ext; simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext; simp [Finset.smul_sum, smul_smul] }
  refine (LinearEquiv.ofBijective ψ ⟨fun a₁ a₂ hψ ↦ ?_, fun q ↦ ?_⟩).symm
  · have hzero : invRangeQuotientMk (G := G) π
        (⟨π (∑ j, ∑ k, a₁ j k • u_jk j k), hsum_inv a₁⟩ -
          ⟨π (∑ j, ∑ k, a₂ j k • u_jk j k), hsum_inv a₂⟩) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hψ
    rcases invRangeQuotientMk_eq_zero_iff.mp hzero with ⟨u₀, hu₀, hπu₀⟩
    obtain ⟨a, _, huniq⟩ := cor_decomp b g hg hπ hker u_jk hu (hsum_inv a₁)
    have ha₁ : a₁ = a := huniq u_jk hu a₁ 0 (fixedSubmodule G U).zero_mem (by simp)
    have ha₂ : a₂ = a := huniq u_jk hu a₂ u₀ hu₀ (by
      have hπu₀' : π u₀ =
          π (∑ j, ∑ k, a₁ j k • u_jk j k) - π (∑ j, ∑ k, a₂ j k • u_jk j k) := hπu₀
      rw [map_add, hπu₀', add_sub_cancel])
    exact ha₁.trans ha₂.symm
  · obtain ⟨⟨w, hw⟩, rfl⟩ := invRangeQuotientMk_surjective (G := G) π q
    obtain ⟨a, ⟨u, hu_fixed, hwu⟩, -⟩ := cor_decomp b g hg hπ hker u_jk hu hw
    refine ⟨a, ?_⟩
    change invRangeQuotientMk (G := G) π ⟨π (∑ j, ∑ k, a j k • u_jk j k), hsum_inv a⟩ =
      invRangeQuotientMk (G := G) π ⟨w, hw⟩
    rw [invRangeQuotientMk_eq_iff]; refine ⟨-u, (fixedSubmodule G U).neg_mem hu_fixed, ?_⟩
    change π (-u) = π (∑ j, ∑ k, a j k • u_jk j k) - w; rw [hwu, map_neg, map_add]; abel

end CorDecomp

/-! ### Subsection 1.1: Factoring through the torsion-free abelianization when `ker π ≤ U^G` -/

section AbelianizationCocycle
variable {G U W : Type*} [Group G]
  [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
  [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] {π : U →ₗ[ℝ] W}

/-- Additive 1-cocycle identity on `preimageInv G π` when `ker π ≤ U^G`:
`(g₁ * g₂) • u - u = (g₁ • u - u) + (g₂ • u - u)`. -/
theorem mul_smul_sub_of_mem_preimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) {u : U} (hu : u ∈ preimageInv G π) (g₁ g₂ : G) :
    (g₁ * g₂) • u - u = (g₁ • u - u) + (g₂ • u - u) := by
  have hg₂ : g₂ • u - u ∈ fixedSubmodule G U :=
    hker (smul_sub_mem_ker_of_mem_preimageInv hπ g₂ hu)
  have hfix : g₁ • (g₂ • u - u) = g₂ • u - u := hg₂ g₁
  rw [smul_sub, ← mul_smul] at hfix
  calc
    (g₁ * g₂) • u - u = ((g₁ * g₂) • u - g₁ • u) + (g₁ • u - u) := by abel
    _ = (g₂ • u - u) + (g₁ • u - u) := by rw [hfix]
    _ = (g₁ • u - u) + (g₂ • u - u) := add_comm _ _

private def cocycleHom (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) {u : U} (hu : u ∈ preimageInv G π) :
    G →* Multiplicative U where
  toFun g := Multiplicative.ofAdd (g • u - u)
  map_one' := by simp
  map_mul' g₁ g₂ := by rw [← ofAdd_add, mul_smul_sub_of_mem_preimageInv hπ hker hu g₁ g₂]

theorem pow_smul_sub_of_mem_preimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) {u : U} (hu : u ∈ preimageInv G π) (g : G)
    (n : ℕ) : (g ^ n) • u - u = n • (g • u - u) :=
  Multiplicative.ofAdd.injective
    (by simpa [cocycleHom, ofAdd_nsmul] using map_pow (cocycleHom hπ hker hu) g n)

theorem zpow_smul_sub_of_mem_preimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) {u : U} (hu : u ∈ preimageInv G π) (g : G)
    (n : ℤ) : (g ^ n) • u - u = n • (g • u - u) :=
  Multiplicative.ofAdd.injective
    (by simpa [cocycleHom, ofAdd_zsmul] using map_zpow (cocycleHom hπ hker hu) g n)

theorem list_prod_zpow_smul_sub_of_mem_preimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) {u : U} (hu : u ∈ preimageInv G π) {ι : Type*}
    (s : List ι) (g : ι → G) (c : ι → ℤ) :
    (s.map fun i ↦ g i ^ c i).prod • u - u = (s.map fun i ↦ c i • (g i • u - u)).sum := by
  induction s with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [mul_smul_sub_of_mem_preimageInv hπ hker hu, zpow_smul_sub_of_mem_preimageInv hπ hker hu,
        ih]

/-- When `ker π ≤ U^G`, elements `g, h : G` with equal images in `Abelianization G` act identically
on every `u ∈ preimageInv G π`. -/
theorem smul_eq_of_abelianization_eq (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) {g h : G}
    (hgh : Group.Abelianization.of g = Group.Abelianization.of h)
    {u : U} (hu : u ∈ preimageInv G π) : g • u = h • u := by
  let φ : Group.Abelianization G →* Multiplicative U :=
    Group.Abelianization.lift (cocycleHom hπ hker hu)
  have hsub : g • u - u = h • u - u :=
    Multiplicative.ofAdd.injective (by simpa [φ, cocycleHom] using congrArg φ hgh)
  exact sub_left_inj.mp hsub

/-- When `ker π ≤ U^G`, any `g : G` whose image in `Abelianization G` has finite order fixes every
`u ∈ preimageInv G π`. -/
theorem smul_eq_of_isOfFinOrder_abelianization (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) {g : G}
    (hg : IsOfFinOrder (Group.Abelianization.of g)) {u : U} (hu : u ∈ preimageInv G π) :
    g • u = u := by
  obtain ⟨n, hn_pos, hn⟩ := hg.exists_pow_eq_one
  rw [← map_pow] at hn
  have hgn : (g ^ n) • u = u := by
    have h1 := smul_eq_of_abelianization_eq hπ hker (hn.trans (map_one
      Group.Abelianization.of).symm) hu
    rwa [one_smul] at h1
  have hnsmul : n • (g • u - u) = 0 := by
    rw [← pow_smul_sub_of_mem_preimageInv hπ hker hu g n, hgn, sub_self]
  have hrsmul : (n : ℝ) • (g • u - u) = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hrsmul).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne'))

end AbelianizationCocycle

/-- The canonical torsion-free quotient `G^ab / torsion(G^ab)` of the abelianization of `G`. -/
def AbelianizationFreePart (G : Type*) [Group G] : Type _ :=
  Group.Abelianization G ⧸ CommGroup.torsion (Group.Abelianization G)

instance instCommGroupAbelianizationFreePart (G : Type*) [Group G] :
    CommGroup (AbelianizationFreePart G) :=
  inferInstanceAs (CommGroup (Group.Abelianization G ⧸ CommGroup.torsion (Group.Abelianization G)))

instance instHasUniqueRootsAbelianizationFreePart (G : Type*) [Group G] :
    HasUniqueRoots (AbelianizationFreePart G) :=
  inferInstanceAs
    (HasUniqueRoots (Group.Abelianization G ⧸ CommGroup.torsion (Group.Abelianization G)))

/-- Canonical quotient homomorphism `Group.Abelianization G →* AbelianizationFreePart G`. -/
def abelianizationToFreePart (G : Type*) [Group G] :
    Group.Abelianization G →* AbelianizationFreePart G :=
  QuotientGroup.mk' (CommGroup.torsion (Group.Abelianization G))
theorem abelianizationToFreePart_surjective (G : Type*) [Group G] :
    Function.Surjective (abelianizationToFreePart G) := QuotientGroup.mk_surjective
/-- Canonical group homomorphism `G →* AbelianizationFreePart G` projecting `G` onto the free part
of its abelianization. -/
def toAbelianizationFreePart (G : Type*) [Group G] : G →* AbelianizationFreePart G :=
  (abelianizationToFreePart G).comp Group.Abelianization.of
@[simp, grind =]
theorem abelianizationToFreePart_of {G : Type*} [Group G] (g : G) :
    abelianizationToFreePart G (Group.Abelianization.of g) = toAbelianizationFreePart G g := by rfl
theorem toAbelianizationFreePart_surjective (G : Type*) [Group G] :
    Function.Surjective (toAbelianizationFreePart G) :=
  (abelianizationToFreePart_surjective G).comp QuotientGroup.mk_surjective
@[simp, grind =]
theorem toAbelianizationFreePart_eq_one_iff {G : Type*} [Group G] {g : G} :
    toAbelianizationFreePart G g = 1 ↔ IsOfFinOrder (Group.Abelianization.of g) :=
  QuotientGroup.eq_one_iff (Group.Abelianization.of g)

/-- When `ker π ≤ U^G`, elements `g, h : G` with equal images in `AbelianizationFreePart G` act
identically on `preimageInv G π`. -/
theorem smul_eq_of_toAbelianizationFreePart_eq {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] {π : U →ₗ[ℝ] W}
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (hker : LinearMap.ker π ≤ fixedSubmodule G U)
    {g h : G} (hgh : toAbelianizationFreePart G g = toAbelianizationFreePart G h)
    {u : U} (hu : u ∈ preimageInv G π) : g • u = h • u := by
  have h1 : toAbelianizationFreePart G (h⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, hgh, inv_mul_cancel]
  have hfix :=
    smul_eq_of_isOfFinOrder_abelianization hπ hker (toAbelianizationFreePart_eq_one_iff.mp h1) hu
  rwa [mul_smul, inv_smul_eq_iff] at hfix

/-- `ℤ`-linear equivalence between `Additive (AbelianizationFreePart G)` and the quotient of
`Additive (Abelianization G)` by its `ℤ`-torsion submodule. -/
noncomputable def additiveAbelianizationFreePartEquiv (G : Type*) [Group G] :
    Additive (AbelianizationFreePart G) ≃ₗ[ℤ]
      Additive (Group.Abelianization G) ⧸
        Submodule.torsion ℤ (Additive (Group.Abelianization G)) := by
  let N := (Submodule.torsion ℤ (Additive (Group.Abelianization G))).toAddSubgroup
  let f : Group.Abelianization G →* Multiplicative (Additive (Group.Abelianization G) ⧸ N) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (QuotientAddGroup.mk (s := N) (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [ofMul_mul, QuotientAddGroup.mk_add, ofAdd_add] }
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
    exact ⟨Additive.toMul z, by simp [f, hz]⟩
  have hf_ker : f.ker = CommGroup.torsion (Group.Abelianization G) := by
    ext x
    simp only [MonoidHom.mem_ker, f, MonoidHom.coe_mk, OneHom.coe_mk, ofAdd_eq_one,
      QuotientAddGroup.eq_zero_iff, N, Submodule.mem_toAddSubgroup, Submodule.mem_torsion_iff,
      CommGroup.mem_torsion]
    refine ⟨fun ⟨⟨a, ha⟩, hax⟩ ↦ ?_, fun hfin ↦ ?_⟩
    · have ha_ne : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
      have hax' : a • Additive.ofMul x = 0 := hax
      have hnat : (a.natAbs : ℤ) • Additive.ofMul x = 0 := by
        rcases Int.natAbs_eq a with h | h
        · have habs : (a.natAbs : ℤ) = a := h.symm; rwa [habs]
        · have habs : (a.natAbs : ℤ) = -a := by omega
          rw [habs, neg_smul, hax', neg_zero]
      rw [Nat.cast_smul_eq_nsmul, ← ofMul_pow, ofMul_eq_zero] at hnat
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨a.natAbs, Int.natAbs_pos.mpr ha_ne, hnat⟩
    · obtain ⟨n, hn_pos, hn⟩ := hfin.exists_pow_eq_one
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity)⟩, ?_⟩
      change (n : ℤ) • Additive.ofMul x = 0
      rw [Nat.cast_smul_eq_nsmul, ← ofMul_pow, hn, ofMul_one]
  let eMul : AbelianizationFreePart G ≃* Multiplicative (Additive (Group.Abelianization G) ⧸ N) :=
    (QuotientGroup.congr _ _ (MulEquiv.refl _) (by simp [hf_ker])).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  exact ((MulEquiv.toAdditive eMul).trans (AddEquiv.additiveMultiplicative _)).toIntLinearEquiv

instance instIsTorsionFreeAdditiveAbelianizationFreePart (G : Type*) [Group G] :
    Module.IsTorsionFree ℤ (Additive (AbelianizationFreePart G)) :=
  Function.Injective.moduleIsTorsionFree (additiveAbelianizationFreePartEquiv G)
    (additiveAbelianizationFreePartEquiv G).injective
    (map_smul (additiveAbelianizationFreePartEquiv G))

instance instGroupFGAbelianization (G : Type*) [Group G] [Group.FG G] :
    Group.FG (Group.Abelianization G) :=
  Group.fg_of_surjective (f := Group.Abelianization.of) QuotientGroup.mk_surjective

instance instGroupFGAbelianizationFreePart (G : Type*) [Group G]
    [Group.FG (Group.Abelianization G)] :
    Group.FG (AbelianizationFreePart G) :=
  Group.fg_of_surjective (abelianizationToFreePart_surjective G)

instance instModuleFiniteAdditiveAbelianization (G : Type*) [Group G]
    [Group.FG (Group.Abelianization G)] : Module.Finite ℤ (Additive (Group.Abelianization G)) :=
  Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)

instance instModuleFiniteAdditiveAbelianizationFreePart (G : Type*) [Group G]
    [Group.FG (Group.Abelianization G)] : Module.Finite ℤ (Additive (AbelianizationFreePart G)) :=
  Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)

instance instModuleFreeAdditiveAbelianizationFreePart (G : Type*) [Group G]
    [Group.FG (Group.Abelianization G)] : Module.Free ℤ (Additive (AbelianizationFreePart G)) :=
  Module.free_of_finite_type_torsion_free'

/-- Quotienting `Group.Abelianization G` by its torsion subgroup preserves its `ℤ`-rank
`finrank ℤ`. -/
theorem finrank_additive_abelianizationFreePart (G : Type*) [Group G] :
    Module.finrank ℤ (Additive (AbelianizationFreePart G)) =
      Module.finrank ℤ (Additive (Group.Abelianization G)) := by
  rw [(additiveAbelianizationFreePartEquiv G).finrank_eq]
  exact finrank_quotient_eq_of_le_torsion le_rfl

/-- Canonical `ℤ`-basis of `Additive (AbelianizationFreePart G)` indexed by
`Fin (Module.finrank ℤ (Additive (Group.Abelianization G)))` when `Group.Abelianization G` is
finitely generated. -/
noncomputable def additiveAbelianizationFreePartBasis (G : Type*) [Group G]
    [Group.FG (Group.Abelianization G)] :
    Module.Basis (Fin (Module.finrank ℤ (Additive (Group.Abelianization G)))) ℤ
      (Additive (AbelianizationFreePart G)) :=
  (Module.finBasis ℤ (Additive (AbelianizationFreePart G))).reindex
    (finCongr (finrank_additive_abelianizationFreePart G))

/-- Multiplicative isomorphism between `AbelianizationFreePart G` and `ℤ^d` (written
multiplicatively), where `d = Module.finrank ℤ (Additive (Group.Abelianization G))`. -/
noncomputable def abelianizationFreePartMulEquiv (G : Type*) [Group G]
    [Group.FG (Group.Abelianization G)] :
    AbelianizationFreePart G ≃*
      Multiplicative (Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → ℤ) :=
  (MulEquiv.multiplicativeAdditive (AbelianizationFreePart G)).symm.trans
    (AddEquiv.toMultiplicative (additiveAbelianizationFreePartBasis G).equivFun.toAddEquiv)

/-- Lifting a `ℤ`-basis of `AbelianizationFreePart G` to `G`: there exist `d` elements of `G`
whose images in `AbelianizationFreePart G` generate the entire group and are `ℤ`-linearly
independent. -/
theorem exists_generators_abelianizationFreePart (G : Type*) [Group G]
    [Group.FG (Group.Abelianization G)] :
    ∃ g : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → G,
      Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) = ⊤ ∧
      ∀ c : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → ℤ,
        (∏ i, toAbelianizationFreePart G (g i) ^ c i) = 1 → c = 0 := by
  let bℤ := additiveAbelianizationFreePartBasis G
  choose g hg using fun i ↦ toAbelianizationFreePart_surjective G (Additive.toMul (bℤ i))
  have hterm : ∀ (c : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → ℤ) i,
      Additive.ofMul (toAbelianizationFreePart G (g i) ^ c i) = c i • bℤ i :=
    fun c i ↦ by rw [hg i, ofMul_zpow, ofMul_toMul]
  refine ⟨g, ?_, ?_⟩
  · rw [eq_top_iff]; intro x _
    let c := bℤ.repr (Additive.ofMul x)
    have hprod : ∏ i, toAbelianizationFreePart G (g i) ^ c i = x :=
      Additive.ofMul.injective (by rw [ofMul_prod]; simp_rw [hterm c]; exact bℤ.sum_repr _)
    rw [← hprod]; refine prod_mem fun i _ ↦ ?_
    have hmem : toAbelianizationFreePart G (g i) ∈
        Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) :=
      Subgroup.subset_closure ⟨i, rfl⟩
    exact zpow_mem hmem (c i)
  · intro c hc
    have hsum : ∑ i, c i • bℤ i = 0 := by
      have h0 : Additive.ofMul (∏ i, toAbelianizationFreePart G (g i) ^ c i) = 0 := by
        rw [hc, ofMul_one]
      rw [ofMul_prod] at h0; simp_rw [hterm c] at h0; exact h0
    ext i
    simpa [map_sum, map_smul, Finsupp.sum_fintype, Finsupp.single_apply] using
      congrArg (fun x ↦ bℤ.repr x i) hsum

/-! ### Induced linear actions on `preimageInv G π` and `fixedSubmodule G W` -/

/-- Restricted `ℝ`-linear map `π : ↥(preimageInv G π) →ₗ[ℝ] ↥(fixedSubmodule G W)`. -/
def preimageInvMap {G U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] (π : U →ₗ[ℝ] W) :
    ↥(preimageInv G π) →ₗ[ℝ] ↥(fixedSubmodule G W) where
  toFun u := ⟨π u.1, u.2⟩
  map_add' u v := Subtype.ext (map_add π u.1 v.1)
  map_smul' r u := Subtype.ext (map_smul π r u.1)

@[simp, grind =]
theorem coe_preimageInvMap_apply {G U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (π : U →ₗ[ℝ] W) (u : ↥(preimageInv G π)) :
    (preimageInvMap (G := G) π u : W) = π u.1 := by rfl

/-- Canonical `ℝ`-linear isomorphism `LinearMap.ker π ≃ₗ[ℝ] LinearMap.ker (preimageInvMap π)`. -/
def kerPreimageInvMapEquiv {G U W : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] (π : U →ₗ[ℝ] W) :
    ↥(LinearMap.ker π) ≃ₗ[ℝ] ↥(LinearMap.ker (preimageInvMap (G := G) π)) where
  toFun k := ⟨⟨k.1, ker_le_preimageInv π k.2⟩, Subtype.ext k.2⟩
  invFun k := ⟨k.1.1, congrArg Subtype.val k.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance instFiniteDimensionalKerPreimageInvMap {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] (π : U →ₗ[ℝ] W)
    [FiniteDimensional ℝ (LinearMap.ker π)] :
    FiniteDimensional ℝ ↥(LinearMap.ker (preimageInvMap (G := G) π)) :=
  (kerPreimageInvMapEquiv (G := G) π).finiteDimensional

section AbelianizationReduction

variable {G U W : Type*} [Group G]
  [AddCommGroup U] [Module ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U]
  [AddCommGroup W] [Module ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] {π : U →ₗ[ℝ] W}

/-- Trivial `DistribMulAction` of a group `Q` on the `G`-fixed submodule `W^G`. -/
@[instance_reducible]
def distribMulActionQuotientFixedSubmodule (Q : Type*) [Group Q] :
    DistribMulAction Q ↥(fixedSubmodule G W) :=
  { smul := fun _ w ↦ w, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl
    smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }

theorem smulCommClassQuotientFixedSubmodule (Q : Type*) [Group Q] :
    @SMulCommClass Q ℝ ↥(fixedSubmodule G W)
      (distribMulActionQuotientFixedSubmodule (G := G) (W := W) Q).toSMul _ :=
  let _ := distribMulActionQuotientFixedSubmodule (G := G) (W := W) Q; ⟨fun _ _ _ ↦ rfl⟩

private def groupPreimageInvEndHom (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) :
    G →* Module.End ℝ ↥(preimageInv G π) where
  toFun g :=
    { toFun := fun u ↦ ⟨g • u.1, smul_mem_preimageInv hπ g u.2⟩
      map_add' := fun u v ↦ Subtype.ext (smul_add g u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (smul_comm g r u.1) }
  map_one' := by ext u; exact one_smul G u.1
  map_mul' g₁ g₂ := by ext u; exact mul_smul g₁ g₂ u.1

/-- Induced linear representation `Abelianization G →* Module.End ℝ ↥(preimageInv G π)` when
`ker π ≤ U^G`. -/
def abelianizationAct (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    Group.Abelianization G →* Module.End ℝ ↥(preimageInv G π) :=
  QuotientGroup.lift (commutator G) (groupPreimageInvEndHom hπ) fun g hg ↦ by
    ext ⟨u, hu⟩; change g • u = u
    have hof : Group.Abelianization.of g = Group.Abelianization.of 1 := by
      rw [map_one]; exact (QuotientGroup.eq_one_iff g).mpr hg
    simpa using smul_eq_of_abelianization_eq hπ hker hof hu

@[simp, grind =]
theorem coe_abelianizationAct_of (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) (g : G) (u : ↥(preimageInv G π)) :
    (abelianizationAct hπ hker (Group.Abelianization.of g) u : U) = g • u.1 := by rfl

/-- Induced linear representation `AbelianizationFreePart G →* Module.End ℝ ↥(preimageInv G π)`
when `ker π ≤ U^G`. -/
def freePartAct (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    AbelianizationFreePart G →* Module.End ℝ ↥(preimageInv G π) :=
  QuotientGroup.lift (CommGroup.torsion (Group.Abelianization G)) (abelianizationAct hπ hker)
    fun x hx ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      ext ⟨u, hu⟩; exact smul_eq_of_isOfFinOrder_abelianization hπ hker hx hu

@[simp, grind =]
theorem coe_freePartAct_toAbelianizationFreePart (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) (g : G) (u : ↥(preimageInv G π)) :
    (freePartAct hπ hker (toAbelianizationFreePart G g) u : U) = g • u.1 := by rfl

/-- Induced `DistribMulAction` of `Group.Abelianization G` on `↥(preimageInv G π)` under
`ker π ≤ U^G`. -/
@[instance_reducible]
def distribMulActionAbelianizationPreimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    DistribMulAction (Group.Abelianization G) ↥(preimageInv G π) :=
  DistribMulAction.compHom ↥(preimageInv G π) (abelianizationAct hπ hker)

theorem smulCommClassAbelianizationPreimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    @SMulCommClass (Group.Abelianization G) ℝ ↥(preimageInv G π)
      (distribMulActionAbelianizationPreimageInv hπ hker).toSMul _ :=
  let _ := distribMulActionAbelianizationPreimageInv hπ hker
  ⟨fun x r u ↦ (abelianizationAct hπ hker x).map_smul r u⟩

/-- Induced `DistribMulAction` of `AbelianizationFreePart G` on `↥(preimageInv G π)` under
`ker π ≤ U^G`. -/
@[instance_reducible]
def distribMulActionFreePartPreimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    DistribMulAction (AbelianizationFreePart G) ↥(preimageInv G π) :=
  DistribMulAction.compHom ↥(preimageInv G π) (freePartAct hπ hker)

theorem smulCommClassFreePartPreimageInv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    @SMulCommClass (AbelianizationFreePart G) ℝ ↥(preimageInv G π)
      (distribMulActionFreePartPreimageInv hπ hker).toSMul _ :=
  let _ := distribMulActionFreePartPreimageInv hπ hker
  ⟨fun x r u ↦ (freePartAct hπ hker x).map_smul r u⟩

private noncomputable def invRangeQuotientFactorEquiv {Q : Type*} [Group Q] (q : G →* Q)
    (hq : Function.Surjective q) (act : Q →* Module.End ℝ ↥(preimageInv G π))
    (hact : ∀ (g : G) (u : ↥(preimageInv G π)), (act (q g) u : U) = g • u.1)
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) :
    invRangeQuotient G π ≃ₗ[ℝ]
      @invRangeQuotient Q ↥(preimageInv G π) ↥(fixedSubmodule G W) _ _ _
        (DistribMulAction.compHom _ act)
        (@SMulCommClass.mk Q ℝ ↥(preimageInv G π) (DistribMulAction.compHom _ act).toSMul _
          fun x r u ↦ (act x).map_smul r u) _ _
        (distribMulActionQuotientFixedSubmodule (G := G) (W := W) Q)
        (smulCommClassQuotientFixedSubmodule (G := G) (W := W) Q)
        (preimageInvMap (G := G) π) := by
  let _ : DistribMulAction Q ↥(preimageInv G π) := DistribMulAction.compHom _ act
  let _ : SMulCommClass Q ℝ ↥(preimageInv G π) := ⟨fun x r u ↦ (act x).map_smul r u⟩
  let _ := distribMulActionQuotientFixedSubmodule (G := G) (W := W) Q
  let _ := smulCommClassQuotientFixedSubmodule (G := G) (W := W) Q
  have hfixed_eq : ∀ u : ↥(preimageInv G π),
      u ∈ fixedSubmodule Q ↥(preimageInv G π) ↔ u.1 ∈ fixedSubmodule G U :=
    fun u ↦ ⟨fun hu g ↦ by rw [← hact g u]; exact congrArg Subtype.val (hu (q g)),
      fun hu x ↦ by obtain ⟨g, rfl⟩ := hq x; exact Subtype.ext ((hact g u).trans (hu g))⟩
  let eRange : ↥(invRange G π) ≃ₗ[ℝ] ↥(invRange Q (preimageInvMap (G := G) π)) :=
    { toFun := fun w ↦
        ⟨⟨w.1, w.2.2⟩, ⟨by
            rcases w.2.1 with ⟨u, hu⟩
            exact ⟨⟨u, by rw [mem_preimageInv_iff, hu]; exact w.2.2⟩, Subtype.ext hu⟩,
          fun _ ↦ rfl⟩⟩
      invFun := fun w ↦
        ⟨w.1.1, ⟨by rcases w.2.1 with ⟨u, hu⟩; exact ⟨u.1, congrArg Subtype.val hu⟩, w.1.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let f := (invRangeQuotientMk (G := Q) (preimageInvMap (G := G) π)).comp eRange.toLinearMap
  refine invRangeQuotientEquivOfSurjective π f
    ((invRangeQuotientMk_surjective _).comp eRange.surjective) fun x ↦ ?_
  simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    invRangeQuotientMk_eq_zero_iff, Submodule.mem_map]
  exact ⟨fun ⟨u, hu, hπu⟩ ↦ ⟨u.1, (hfixed_eq u).mp hu, congrArg Subtype.val hπu⟩,
    fun ⟨u, hu, hπu⟩ ↦ ⟨⟨u, fixedSubmodule_le_preimageInv hπ hu⟩,
      (hfixed_eq _).mpr hu, Subtype.ext hπu⟩⟩

/-- Canonical `ℝ`-linear isomorphism identifying `invRangeQuotient G π` with the invariant range
quotient of `Abelianization G` acting on `preimageInvMap π`. -/
noncomputable def invRangeQuotientAbelianizationEquiv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    invRangeQuotient G π ≃ₗ[ℝ]
      @invRangeQuotient (Group.Abelianization G) ↥(preimageInv G π) ↥(fixedSubmodule G W)
        _ _ _ (distribMulActionAbelianizationPreimageInv hπ hker)
        (smulCommClassAbelianizationPreimageInv hπ hker) _ _
        (distribMulActionQuotientFixedSubmodule (G := G) (W := W) (Group.Abelianization G))
        (smulCommClassQuotientFixedSubmodule (G := G) (W := W) (Group.Abelianization G))
        (preimageInvMap (G := G) π) :=
  invRangeQuotientFactorEquiv Group.Abelianization.of QuotientGroup.mk_surjective
    (abelianizationAct hπ hker) (fun _ _ ↦ rfl) hπ

/-- Canonical `ℝ`-linear isomorphism identifying `invRangeQuotient G π` with the invariant range
quotient of `AbelianizationFreePart G` acting on `preimageInvMap π`. -/
noncomputable def invRangeQuotientFreePartEquiv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    invRangeQuotient G π ≃ₗ[ℝ]
      @invRangeQuotient (AbelianizationFreePart G) ↥(preimageInv G π) ↥(fixedSubmodule G W)
        _ _ _ (distribMulActionFreePartPreimageInv hπ hker)
        (smulCommClassFreePartPreimageInv hπ hker) _ _
        (distribMulActionQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G))
        (smulCommClassQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G))
        (preimageInvMap (G := G) π) :=
  invRangeQuotientFactorEquiv (toAbelianizationFreePart G) (toAbelianizationFreePart_surjective G)
    (freePartAct hπ hker) (fun _ _ ↦ rfl) hπ

/-! ### Proposition 1.2: Dimension bound and decomposition via `AbelianizationFreePart G` -/

private theorem preimageInvMap_freePart_equiv (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) (x : AbelianizationFreePart G)
    (u : ↥(preimageInv G π)) :
    preimageInvMap (G := G) π
        (@HSMul.hSMul (AbelianizationFreePart G) ↥(preimageInv G π) _
          (@instHSMul _ _ (distribMulActionFreePartPreimageInv hπ hker).toSMul) x u) =
      @HSMul.hSMul (AbelianizationFreePart G) ↥(fixedSubmodule G W) _
        (@instHSMul _ _
          (distribMulActionQuotientFixedSubmodule
            (G := G) (W := W) (AbelianizationFreePart G)).toSMul)
        x (preimageInvMap (G := G) π u) := by
  obtain ⟨g₀, rfl⟩ := toAbelianizationFreePart_surjective G x
  ext; change π (g₀ • u.1) = π u.1; rw [hπ, u.2 g₀]

private theorem ker_preimageInvMap_le_freePart_fixed (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u)
    (hker : LinearMap.ker π ≤ fixedSubmodule G U) :
    LinearMap.ker (preimageInvMap (G := G) π) ≤
      @fixedSubmodule (AbelianizationFreePart G) ↥(preimageInv G π) _ _ _
        (distribMulActionFreePartPreimageInv hπ hker)
        (smulCommClassFreePartPreimageInv hπ hker) := by
  intro u hu x; obtain ⟨g₀, rfl⟩ := toAbelianizationFreePart_surjective G x
  exact Subtype.ext (hker (congrArg Subtype.val hu) g₀)

/-- When `ker π ≤ U^G`, `ker π` is finite-dimensional, and `Abelianization G` is finitely
generated, `invRangeQuotient G π` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_invRangeQuotient_of_fg_abelianization
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (hker : LinearMap.ker π ≤ fixedSubmodule G U)
    [FiniteDimensional ℝ (LinearMap.ker π)] [Group.FG (Group.Abelianization G)] :
    FiniteDimensional ℝ (invRangeQuotient G π) := by
  let _ := distribMulActionFreePartPreimageInv hπ hker
  let _ := smulCommClassFreePartPreimageInv hπ hker
  let _ := distribMulActionQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  let _ := smulCommClassQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  obtain ⟨g, hg, -⟩ := exists_generators_abelianizationFreePart G
  have _ := finiteDimensional_invRangeQuotient (preimageInvMap_freePart_equiv hπ hker)
    (toAbelianizationFreePart G ∘ g) hg
  exact (invRangeQuotientFreePartEquiv hπ hker).symm.finiteDimensional

/-- Upper bound `dim_ℝ (π(U)^G / π(U^G)) ≤ dim_ℝ (ker π) * finrank_ℤ G^ab` under `ker π ≤ U^G`
and `[Group.FG (Group.Abelianization G)]`. -/
theorem finrank_invRangeQuotient_le_of_fg_abelianization
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (hker : LinearMap.ker π ≤ fixedSubmodule G U)
    [FiniteDimensional ℝ (LinearMap.ker π)] [Group.FG (Group.Abelianization G)] :
    Module.finrank ℝ (invRangeQuotient G π) ≤
      Module.finrank ℝ (LinearMap.ker π) *
        Module.finrank ℤ (Additive (Group.Abelianization G)) := by
  let _ := distribMulActionFreePartPreimageInv hπ hker
  let _ := smulCommClassFreePartPreimageInv hπ hker
  let _ := distribMulActionQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  let _ := smulCommClassQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  obtain ⟨g, hg, -⟩ := exists_generators_abelianizationFreePart G
  calc
    Module.finrank ℝ (invRangeQuotient G π)
      = Module.finrank ℝ
          (invRangeQuotient (AbelianizationFreePart G) (preimageInvMap (G := G) π)) :=
        (invRangeQuotientFreePartEquiv hπ hker).finrank_eq
    _ ≤ Module.finrank ℝ (LinearMap.ker (preimageInvMap (G := G) π)) *
          Module.finrank ℤ (Additive (Group.Abelianization G)) :=
        finrank_invRangeQuotient_le (preimageInvMap_freePart_equiv hπ hker)
          (toAbelianizationFreePart G ∘ g) hg
    _ = Module.finrank ℝ (LinearMap.ker π) *
          Module.finrank ℤ (Additive (Group.Abelianization G)) := by
        rw [(kerPreimageInvMapEquiv (G := G) π).finrank_eq]

/-- Equivalence between `dim_ℝ (π(U)^G / π(U^G)) = m * d` and the existence of Kronecker-delta
lifts in `preimageInv G π` for any `d`-element generating family of `AbelianizationFreePart G`
lifted to `G`. -/
theorem finrank_invRangeQuotient_eq_iff_exists_delta_preimageInv
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (hker : LinearMap.ker π ≤ fixedSubmodule G U)
    {m d : ℕ} (b : Module.Basis (Fin m) ℝ (LinearMap.ker π)) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) = ⊤) :
    Module.finrank ℝ (invRangeQuotient G π) = m * d ↔
      ∃ u_jk : Fin d → Fin m → U,
        (∀ j k, u_jk j k ∈ preimageInv G π) ∧
        ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0 := by
  let _ := distribMulActionFreePartPreimageInv hπ hker
  let _ := smulCommClassFreePartPreimageInv hπ hker
  let _ := distribMulActionQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  let _ := smulCommClassQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  rw [(invRangeQuotientFreePartEquiv hπ hker).finrank_eq,
    finrank_invRangeQuotient_eq_iff_exists_delta (b.map (kerPreimageInvMapEquiv (G := G) π))
      (toAbelianizationFreePart G ∘ g) hg (preimageInvMap_freePart_equiv hπ hker)]
  simp only [ker_preimageInvMap_le_freePart_fixed hπ hker, true_and]
  refine ⟨fun ⟨u_jk, hu⟩ ↦ ⟨fun j k ↦ (u_jk j k).1, fun j k ↦ (u_jk j k).2, fun i j k ↦ ?_⟩,
    fun ⟨u_jk, hu_mem, hu⟩ ↦ ⟨fun j k ↦ ⟨u_jk j k, hu_mem j k⟩, fun i j k ↦ Subtype.ext ?_⟩⟩
  · have hval := congrArg Subtype.val (hu i j k)
    change g i • (u_jk j k).1 - (u_jk j k).1 = _ at hval; rw [hval]; split_ifs <;> rfl
  · change g i • u_jk j k - u_jk j k = _; rw [hu i j k]; split_ifs <;> rfl

/-- Exact dimension `m * finrank_ℤ G^ab` and unique decomposition of `w ∈ π(U)^G` using generators
`g : Fin d → AbelianizationFreePart G` acting directly on `↥(preimageInv G π)`. -/
theorem prop_general_freePart
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (hker : LinearMap.ker π ≤ fixedSubmodule G U)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ (LinearMap.ker π))
    (g : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → AbelianizationFreePart G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (u_jk : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → Fin m → ↥(preimageInv G π))
    (hu : ∀ i j k,
      (freePartAct hπ hker (g i) (u_jk j k) : U) - (u_jk j k : U) =
        if i = j then (b k : U) else 0) :
    Module.finrank ℝ (invRangeQuotient G π) =
        m * Module.finrank ℤ (Additive (Group.Abelianization G)) ∧
      ∀ {w : W}, w ∈ invRange G π →
        ∃ a : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → Fin m → ℝ,
          (∃ u ∈ fixedSubmodule G U, w = π (∑ j, ∑ k, a j k • (u_jk j k : U) + u)) ∧
          ∀ (u_jk' :
              Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) →
                Fin m → ↥(preimageInv G π)),
            (∀ i j k,
              (freePartAct hπ hker (g i) (u_jk' j k) : U) - (u_jk' j k : U) =
                if i = j then (b k : U) else 0) →
            ∀ (a' : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → Fin m → ℝ)
              (u' : U),
              u' ∈ fixedSubmodule G U →
              w = π (∑ j, ∑ k, a' j k • (u_jk' j k : U) + u') → a' = a := by
  let _ := distribMulActionFreePartPreimageInv hπ hker
  let _ := smulCommClassFreePartPreimageInv hπ hker
  let _ := distribMulActionQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  let _ := smulCommClassQuotientFixedSubmodule (G := G) (W := W) (AbelianizationFreePart G)
  let b' := b.map (kerPreimageInvMapEquiv (G := G) π)
  have hu' : ∀ i j k,
      g i • u_jk j k - u_jk j k = if i = j then (b' k : ↥(preimageInv G π)) else 0 :=
    fun i j k ↦ Subtype.ext (by
      change (freePartAct hπ hker (g i) (u_jk j k) : U) - (u_jk j k : U) = _
      rw [hu i j k]; split_ifs <;> rfl)
  refine ⟨?_, fun {w} hw ↦ ?_⟩
  · rw [(invRangeQuotientFreePartEquiv hπ hker).finrank_eq]
    exact finrank_invRangeQuotient_eq_of_delta b' g hg (preimageInvMap_freePart_equiv hπ hker)
      (ker_preimageInvMap_le_freePart_fixed hπ hker) u_jk hu'
  · have hw' : (⟨w, hw.2⟩ : ↥(fixedSubmodule G W)) ∈
        invRange (AbelianizationFreePart G) (preimageInvMap (G := G) π) :=
      ⟨by rcases hw.1 with ⟨u₀, hu₀⟩
          exact ⟨⟨u₀, by rw [mem_preimageInv_iff, hu₀]; exact hw.2⟩, Subtype.ext hu₀⟩,
       fun _ ↦ rfl⟩
    obtain ⟨a, ⟨u₀, hu₀_fixed, hwu₀⟩, huniq⟩ := cor_decomp b' g hg
      (preimageInvMap_freePart_equiv hπ hker) (ker_preimageInvMap_le_freePart_fixed hπ hker)
      u_jk hu' hw'
    refine ⟨a,
      ⟨u₀.1, fun g₀ ↦ congrArg Subtype.val (hu₀_fixed (toAbelianizationFreePart G g₀)),
       by simpa [map_add, map_sum, map_smul] using congrArg Subtype.val hwu₀⟩,
      fun u_jk' hu_jk' a' u' hu' hw' ↦ ?_⟩
    have hu_jk'' : ∀ i j k,
        g i • u_jk' j k - u_jk' j k = if i = j then (b' k : ↥(preimageInv G π)) else 0 :=
      fun i j k ↦ Subtype.ext (by
        change (freePartAct hπ hker (g i) (u_jk' j k) : U) - (u_jk' j k : U) = _
        rw [hu_jk' i j k]; split_ifs <;> rfl)
    have hu'_fixed :
        (⟨u', fixedSubmodule_le_preimageInv hπ hu'⟩ : ↥(preimageInv G π)) ∈
          fixedSubmodule (AbelianizationFreePart G) ↥(preimageInv G π) := by
      intro x; obtain ⟨g₀, rfl⟩ := toAbelianizationFreePart_surjective G x
      exact Subtype.ext (hu' g₀)
    refine huniq u_jk' hu_jk'' a' ⟨u', fixedSubmodule_le_preimageInv hπ hu'⟩ hu'_fixed ?_
    ext; simpa [map_add, map_sum, map_smul] using hw'

/-- Exact dimension `m * finrank_ℤ G^ab` and unique decomposition of `w ∈ π(U)^G` for generators
`g : Fin d → G` whose images generate `AbelianizationFreePart G` and Kronecker-delta lifts
`u_jk` in `preimageInv G π`. -/
theorem prop_general
    (hπ : ∀ (g : G) (u : U), π (g • u) = g • π u) (hker : LinearMap.ker π ≤ fixedSubmodule G U)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ (LinearMap.ker π))
    (g : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → G)
    (hg : Subgroup.closure (Set.range (toAbelianizationFreePart G ∘ g)) = ⊤)
    (u_jk : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → Fin m → U)
    (hu_mem : ∀ j k, u_jk j k ∈ preimageInv G π)
    (hu : ∀ i j k, g i • u_jk j k - u_jk j k = if i = j then (b k : U) else 0) :
    Module.finrank ℝ (invRangeQuotient G π) =
        m * Module.finrank ℤ (Additive (Group.Abelianization G)) ∧
      ∀ {w : W}, w ∈ invRange G π →
        ∃ a : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → Fin m → ℝ,
          (∃ u ∈ fixedSubmodule G U, w = π (∑ j, ∑ k, a j k • u_jk j k + u)) ∧
          ∀ (u_jk' : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → Fin m → U),
            (∀ j k, u_jk' j k ∈ preimageInv G π) →
            (∀ i j k, g i • u_jk' j k - u_jk' j k = if i = j then (b k : U) else 0) →
            ∀ (a' : Fin (Module.finrank ℤ (Additive (Group.Abelianization G))) → Fin m → ℝ)
              (u' : U),
              u' ∈ fixedSubmodule G U →
              w = π (∑ j, ∑ k, a' j k • u_jk' j k + u') → a' = a := by
  have hmain := prop_general_freePart hπ hker b (toAbelianizationFreePart G ∘ g) hg
    (fun j k ↦ ⟨u_jk j k, hu_mem j k⟩) (fun i j k ↦ hu i j k)
  refine ⟨hmain.1, fun {w} hw ↦ ?_⟩
  obtain ⟨a, ha_ex, ha_uniq⟩ := hmain.2 hw
  exact ⟨a, ha_ex, fun u_jk' hu_mem' hu' a' u' hu'fixed hw' ↦
    ha_uniq (fun j k ↦ ⟨u_jk' j k, hu_mem' j k⟩) (fun i j k ↦ hu' i j k) a' u' hu'fixed hw'⟩

end AbelianizationReduction

/-! ### Non-vacuity benchmark: non-abelian group with torsion in its abelianization -/

section Benchmark

/-- Concrete non-abelian group `ℤ × S₃` with nontrivial commutator subgroup and nontrivial
2-torsion in its abelianization, of free abelianization rank `1`. -/
@[ext]
structure BenchGroup where
  /-- Infinite cyclic component in `Multiplicative ℤ`. -/
  z : Multiplicative ℤ
  /-- Non-abelian finite permutation component in `Equiv.Perm (Fin 3)`. -/
  perm : Equiv.Perm (Fin 3)
  deriving DecidableEq

namespace BenchGroup

instance instMul : Mul BenchGroup := ⟨fun a b ↦ ⟨a.z * b.z, a.perm * b.perm⟩⟩
instance instOne : One BenchGroup := ⟨⟨1, 1⟩⟩
instance instInv : Inv BenchGroup := ⟨fun a ↦ ⟨a.z⁻¹, a.perm⁻¹⟩⟩

@[simp] theorem mul_z (a b : BenchGroup) : (a * b).z = a.z * b.z := by rfl
@[simp] theorem mul_perm (a b : BenchGroup) : (a * b).perm = a.perm * b.perm := by rfl
@[simp] theorem one_z : (1 : BenchGroup).z = 1 := by rfl
@[simp] theorem one_perm : (1 : BenchGroup).perm = 1 := by rfl
@[simp] theorem inv_z (a : BenchGroup) : a⁻¹.z = a.z⁻¹ := by rfl
@[simp] theorem inv_perm (a : BenchGroup) : a⁻¹.perm = a.perm⁻¹ := by rfl

instance instGroup : Group BenchGroup where
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

private def equivProd : BenchGroup ≃* Multiplicative ℤ × Equiv.Perm (Fin 3) :=
  { toFun := fun g ↦ (g.z, g.perm), invFun := fun p ↦ ⟨p.1, p.2⟩
    left_inv := fun g ↦ by cases g; rfl, right_inv := fun p ↦ by cases p; rfl
    map_mul' := fun _ _ ↦ rfl }

instance instGroupFG : Group.FG BenchGroup := by
  have : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp this
  exact Group.fg_of_surjective (f := equivProd.symm.toMonoidHom) equivProd.symm.surjective

theorem not_commutative : ¬ ∀ g h : BenchGroup, g * h = h * g := fun hcomm ↦ by
  have h := congrArg (fun p : BenchGroup ↦ p.perm 0)
    (hcomm ⟨1, Equiv.swap 0 1⟩ ⟨1, Equiv.swap 1 2⟩)
  simp only [mul_perm] at h; revert h; decide

private def permInl : Equiv.Perm (Fin 3) →* BenchGroup :=
  { toFun := fun σ ↦ ⟨1, σ⟩, map_one' := by ext <;> simp, map_mul' := fun _ _ ↦ by ext <;> simp }

theorem finrank_abelianization :
    Module.finrank ℤ (Additive (Group.Abelianization BenchGroup)) = 1 := by
  rw [← finrank_additive_abelianizationFreePart]
  let fstHom : BenchGroup →* Multiplicative ℤ :=
    { toFun := fun g ↦ g.z, map_one' := by simp, map_mul' := fun _ _ ↦ by simp }
  let φ : Group.Abelianization BenchGroup →* Multiplicative ℤ := Group.Abelianization.lift fstHom
  have hφ_ker : CommGroup.torsion (Group.Abelianization BenchGroup) ≤ φ.ker := fun x hx ↦ by
    obtain ⟨n, hn_pos, hn⟩ := (φ.isOfFinOrder hx).exists_pow_eq_one
    have hz : (n : ℤ) * Multiplicative.toAdd (φ x) = 0 := by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hn
    exact Multiplicative.toAdd.injective
      ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne'))
  let ψ : AbelianizationFreePart BenchGroup →* Multiplicative ℤ :=
    QuotientGroup.lift (CommGroup.torsion (Group.Abelianization BenchGroup)) φ hφ_ker
  let inlHom : Multiplicative ℤ →* BenchGroup :=
    { toFun := fun z ↦ ⟨z, 1⟩, map_one' := by ext <;> simp, map_mul' := fun _ _ ↦ by ext <;> simp }
  let ι : Multiplicative ℤ →* AbelianizationFreePart BenchGroup :=
    (toAbelianizationFreePart BenchGroup).comp inlHom
  have hιψ : ∀ x : AbelianizationFreePart BenchGroup, ι (ψ x) = x := fun x ↦ by
    obtain ⟨⟨z, σ⟩, rfl⟩ := toAbelianizationFreePart_surjective BenchGroup x
    have hrel : (⟨z, σ⟩ : BenchGroup) = ⟨z, 1⟩ * permInl σ := by ext <;> simp [permInl]
    change toAbelianizationFreePart BenchGroup ⟨z, 1⟩ = toAbelianizationFreePart BenchGroup ⟨z, σ⟩
    rw [hrel, map_mul, toAbelianizationFreePart_eq_one_iff.mpr
      ((Group.Abelianization.of.comp permInl).isOfFinOrder (isOfFinOrder_of_finite σ)), mul_one]
  let eMul : AbelianizationFreePart BenchGroup ≃* Multiplicative ℤ :=
    { toFun := ψ, invFun := ι, left_inv := hιψ, right_inv := fun _ ↦ rfl, map_mul' := map_mul ψ }
  let eLin : Additive (AbelianizationFreePart BenchGroup) ≃ₗ[ℤ] ℤ :=
    ((MulEquiv.toAdditive eMul).trans (AddEquiv.additiveMultiplicative ℤ)).toIntLinearEquiv
  rw [eLin.finrank_eq, Module.finrank_self]

/-- Shear representation `BenchGroup →* Module.End ℝ (Fin 2 → ℝ)`. -/
def shearEndHom : BenchGroup →* Module.End ℝ (Fin 2 → ℝ) where
  toFun g :=
    { toFun := fun v i ↦
        if i = 0 then v 0 + ((Multiplicative.toAdd g.z : ℤ) : ℝ) * v 1 else v 1
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp; ring }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    fin_cases i
    · change v 0 + ((Multiplicative.toAdd (g₁ * g₂).z : ℤ) : ℝ) * v 1 =
        (v 0 + ((Multiplicative.toAdd g₂.z : ℤ) : ℝ) * v 1) +
          ((Multiplicative.toAdd g₁.z : ℤ) : ℝ) * v 1
      rw [mul_z, toAdd_mul, Int.cast_add]; ring
    · rfl

/-- Shear `DistribMulAction` of `BenchGroup` on `Fin 2 → ℝ`. -/
@[instance_reducible]
def distribMulActionPlane : DistribMulAction BenchGroup (Fin 2 → ℝ) :=
  DistribMulAction.compHom (Fin 2 → ℝ) shearEndHom
theorem smulCommClassPlane :
    @SMulCommClass BenchGroup ℝ (Fin 2 → ℝ) distribMulActionPlane.toSMul _ :=
  let _ := distribMulActionPlane; ⟨fun g r v ↦ (shearEndHom g).map_smul r v⟩

/-- Trivial `DistribMulAction` of `BenchGroup` on `Fin 1 → ℝ`. -/
@[instance_reducible]
def distribMulActionLine : DistribMulAction BenchGroup (Fin 1 → ℝ) :=
  { smul := fun _ w ↦ w, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl
    smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
theorem smulCommClassLine :
    @SMulCommClass BenchGroup ℝ (Fin 1 → ℝ) distribMulActionLine.toSMul _ :=
  let _ := distribMulActionLine; ⟨fun _ _ _ ↦ rfl⟩

/-- Second-coordinate projection `(Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)`. -/
def sndProj : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  { toFun := fun v _ ↦ v 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def benchGen :
    Fin (Module.finrank ℤ (Additive (Group.Abelianization BenchGroup))) → BenchGroup :=
  fun _ ↦ ⟨Multiplicative.ofAdd (1 : ℤ), 1⟩
private noncomputable def benchIdxZero :
    Fin (Module.finrank ℤ (Additive (Group.Abelianization BenchGroup))) :=
  Fin.cast finrank_abelianization.symm 0
private noncomputable def benchLift :
    Fin (Module.finrank ℤ (Additive (Group.Abelianization BenchGroup))) → Fin 1 → (Fin 2 → ℝ) :=
  fun _ _ i ↦ if i = 0 then 0 else 1
private theorem subsingleton_fin_finrank :
    Subsingleton (Fin (Module.finrank ℤ (Additive (Group.Abelianization BenchGroup)))) := by
  rw [finrank_abelianization]; infer_instance
end BenchGroup

/-- Non-vacuity benchmark witnessing that all hypotheses of `prop_general` hold jointly for the
non-abelian group `BenchGroup` (`ℤ × S₃`) acting by shears on `(Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)`,
attaining dimension `1`. -/
theorem benchmark_finrank_invRangeQuotient_eq_one :
    (¬ ∀ g h : BenchGroup, g * h = h * g) ∧
      Module.finrank ℝ
        (@invRangeQuotient BenchGroup (Fin 2 → ℝ) (Fin 1 → ℝ) _ _ _
          BenchGroup.distribMulActionPlane BenchGroup.smulCommClassPlane _ _
          BenchGroup.distribMulActionLine BenchGroup.smulCommClassLine BenchGroup.sndProj) = 1 := by
  let _ := BenchGroup.distribMulActionPlane; let _ := BenchGroup.smulCommClassPlane
  let _ := BenchGroup.distribMulActionLine; let _ := BenchGroup.smulCommClassLine
  let π := BenchGroup.sndProj
  have hπ : ∀ (g : BenchGroup) (u : Fin 2 → ℝ), π (g • u) = g • π u := fun g u ↦ by
    ext _; change (BenchGroup.shearEndHom g u) 1 = u 1; simp [BenchGroup.shearEndHom]
  have hker : LinearMap.ker π ≤ fixedSubmodule BenchGroup (Fin 2 → ℝ) := fun u hu g ↦ by
    have hu1 : u 1 = 0 := congrFun hu 0
    ext i; change (BenchGroup.shearEndHom g u) i = u i
    fin_cases i <;> simp [BenchGroup.shearEndHom, hu1]
  let eKer : ↥(LinearMap.ker π) ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun x _ ↦ x.1 0, invFun := fun f ↦ ⟨fun i ↦ if i = 0 then f 0 else 0, by ext; rfl⟩
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by
        have hu1 : u 1 = 0 := congrFun hu 0; ext i; fin_cases i <;> simp [hu1])
      right_inv := fun f ↦ by ext i; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let b : Module.Basis (Fin 1) ℝ (LinearMap.ker π) := (Pi.basisFun ℝ (Fin 1)).map eKer.symm
  have hg :
      Subgroup.closure
        (Set.range (toAbelianizationFreePart BenchGroup ∘ BenchGroup.benchGen)) = ⊤ := by
    rw [eq_top_iff]; intro x _; obtain ⟨⟨z, σ⟩, rfl⟩ := toAbelianizationFreePart_surjective _ x
    have htor : toAbelianizationFreePart BenchGroup (BenchGroup.permInl σ) = 1 :=
      toAbelianizationFreePart_eq_one_iff.mpr
        ((Group.Abelianization.of.comp BenchGroup.permInl).isOfFinOrder (isOfFinOrder_of_finite σ))
    have hrel : (⟨z, σ⟩ : BenchGroup) = ⟨z, 1⟩ * BenchGroup.permInl σ := by
      ext <;> simp [BenchGroup.permInl]
    have hsplit : toAbelianizationFreePart BenchGroup ⟨z, σ⟩ =
        toAbelianizationFreePart BenchGroup ⟨z, 1⟩ := by rw [hrel, map_mul, htor, mul_one]
    rw [hsplit]
    have hpow : (BenchGroup.benchGen BenchGroup.benchIdxZero) ^ (Multiplicative.toAdd z) =
        (⟨z, 1⟩ : BenchGroup) := by
      refine BenchGroup.equivProd.injective ?_; rw [map_zpow]; refine Prod.ext ?_ (one_zpow _)
      change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z) = z
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [← hpow, map_zpow]
    have hmem : toAbelianizationFreePart BenchGroup (BenchGroup.benchGen BenchGroup.benchIdxZero) ∈
        Subgroup.closure (Set.range (toAbelianizationFreePart BenchGroup ∘ BenchGroup.benchGen)) :=
      Subgroup.subset_closure ⟨BenchGroup.benchIdxZero, rfl⟩
    exact zpow_mem hmem _
  have hu_mem : ∀ j k, BenchGroup.benchLift j k ∈ preimageInv BenchGroup π := fun _ _ _ ↦ rfl
  have hu : ∀ i j k, BenchGroup.benchGen i • BenchGroup.benchLift j k - BenchGroup.benchLift j k =
      if i = j then (b k : Fin 2 → ℝ) else 0 := by
    intro i j k
    have _ := BenchGroup.subsingleton_fin_finrank
    have hij : i = j := Subsingleton.elim i j
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0; rw [ite_eq_left_iff.mpr fun hne ↦ (hne hij).elim]; ext idx
    change (BenchGroup.shearEndHom (BenchGroup.benchGen i) (BenchGroup.benchLift j 0)) idx -
        BenchGroup.benchLift j 0 idx =
      (eKer.symm (Pi.basisFun ℝ (Fin 1) 0) : Fin 2 → ℝ) idx
    fin_cases idx <;> simp [BenchGroup.shearEndHom, BenchGroup.benchGen, BenchGroup.benchLift, eKer]
  have hgen := (prop_general hπ hker b BenchGroup.benchGen hg BenchGroup.benchLift hu_mem hu).1
  rw [BenchGroup.finrank_abelianization, Nat.mul_one] at hgen
  exact ⟨BenchGroup.not_commutative, hgen⟩
end Benchmark
end Papers.arxiv_2312_07543
