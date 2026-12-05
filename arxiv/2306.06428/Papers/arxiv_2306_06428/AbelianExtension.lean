module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Nijenhuis
   operators on Leibniz algebras", arXiv:2306.06428, https://arxiv.org/abs/2306.06428, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06428.Cohomology
public import Papers.arxiv_2306_06428.BasicsAndExamples
public import PaperLib.Algebra.Lie.OuterAction
public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
public import Mathlib.Algebra.Module.Projective

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Abelian Extensions of Nijenhuis Left Leibniz Algebras

This module formalizes Section 6 of Bibhash Mondal and Ripan Saha, *Nijenhuis operators on Leibniz
algebras* (`arXiv:2306.06428v1`), developing the theory of abelian extensions of Nijenhuis left
Leibniz algebras over commutative rings and fields and their classification by the second
mapping-cone cohomology module `H^2_{NLA}(L, V)`:

1. **Abelian Nijenhuis left Leibniz algebras**: equips `LieAlgebra.AbelianLie V` with any
   `R`-linear operator `opV : V →ₗ[R] V` via `abelianNijenhuisOp` and proves
   `isNijenhuisOp_abelianNijenhuisOp`.
2. **Short-exact-sequence abelian extensions, equivalences, and sections**: defines
   `AbelianExtension`, proves its diagram identities and kernel equivalence `kerEquiv`, defines
   `AbelianExtension.Iso`, `AbelianExtension.Isomorphic`, and `AbelianExtension.Section`, and
   proves section existence over projective modules (`nonempty_section_of_projective`) and fields
   (`nonempty_section`).
3. **Induced Nijenhuis Leibniz bimodule and section-independence**: pulls the extension bracket
   back along `kerEquiv.symm` to construct `Section.inducedBimodule` and proves
   `Section.inducedBimodule_eq` for any two sections.
4. **Associated `2`-cocycle and cohomology invariance**: constructs `(cocyclePsi, cocycleChi)`,
   proves `Section.nlaD2_cocycle`, proves that changing sections shifts `(cocyclePsi, cocycleChi)`
   by `(d1 γ, -curriedPhi1 γ)`, and proves invariance of the `H^2_{NLA}(L, V)` class across
   sections and extension isomorphisms (over commutative rings and in section-free canonical form
   over fields).
5. **Split cocycle realization and non-Lie Demir witness**: constructs `cocycleAbelianExtension` on
   `L × V`, proves every sectioned abelian extension is isomorphic to its cocycle model, proves two
   split cocycle extensions are isomorphic iff their `H^2_{NLA}(L, V)` classes coincide, and
   exhibits two non-isomorphic non-Lie abelian extensions of `DemirLeibniz ℝ`.

## Main declarations

- `Papers.arxiv_2306_06428.abelianNijenhuisOp`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_abelianNijenhuisOp`.
- `Papers.arxiv_2306_06428.AbelianExtension`,
  `Papers.arxiv_2306_06428.AbelianExtension.kerEquiv`,
  `Papers.arxiv_2306_06428.AbelianExtension.Iso`,
  `Papers.arxiv_2306_06428.AbelianExtension.Isomorphic`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section`,
  `Papers.arxiv_2306_06428.AbelianExtension.nonempty_section`.
- `Papers.arxiv_2306_06428.AbelianExtension.Section.lact`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.ract`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.inducedBimodule`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.inducedBimodule_eq`.
- `Papers.arxiv_2306_06428.AbelianExtension.Section.cocyclePsi`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.cocycleChi`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.nlaD2_cocycle`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.cohomologyClassOf`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.cohomologyClassOf_eq`,
  `Papers.arxiv_2306_06428.AbelianExtension.Isomorphic.cohomologyClassOf_eq`,
  `Papers.arxiv_2306_06428.AbelianExtension.canonicalBimodule`,
  `Papers.arxiv_2306_06428.AbelianExtension.canonicalCohomologyClass`,
  `Papers.arxiv_2306_06428.AbelianExtension.Isomorphic.canonicalCohomologyClassOf_eq`.
- `Papers.arxiv_2306_06428.cocycleAbelianExtension`,
  `Papers.arxiv_2306_06428.cocycleAbelianExtension_isomorphic_iff`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.isoCocycleAbelianExtension`,
  `Papers.arxiv_2306_06428.DemirLeibniz.exists_nonisomorphic_abelianExtension_witness`.

## Source correspondence

- `main.tex`, `\label{chap6}` (lines 610–648):
  `Papers.arxiv_2306_06428.abelianNijenhuisOp`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_abelianNijenhuisOp`,
  `Papers.arxiv_2306_06428.AbelianExtension`,
  `Papers.arxiv_2306_06428.AbelianExtension.kerEquiv`,
  `Papers.arxiv_2306_06428.AbelianExtension.Iso`,
  `Papers.arxiv_2306_06428.AbelianExtension.Isomorphic`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section`,
  `Papers.arxiv_2306_06428.AbelianExtension.nonempty_section`.
- `main.tex`, `\label{chap6}` (lines 649–694):
  `Papers.arxiv_2306_06428.AbelianExtension.Section.lact`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.ract`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.inducedBimodule`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.inducedBimodule_eq`.
- `main.tex`, `\label{chap6}` (lines 696–742):
  `Papers.arxiv_2306_06428.AbelianExtension.Section.cocyclePsi`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.cocycleChi`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.nlaD2_cocycle`,
  `Papers.arxiv_2306_06428.AbelianExtension.Section.cohomologyClassOf_eq`,
  `Papers.arxiv_2306_06428.AbelianExtension.Isomorphic.cohomologyClassOf_eq`,
  `Papers.arxiv_2306_06428.AbelianExtension.Isomorphic.canonicalCohomologyClassOf_eq`,
  `Papers.arxiv_2306_06428.cocycleAbelianExtension`,
  `Papers.arxiv_2306_06428.cocycleAbelianExtension_isomorphic_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06428

universe u v w w₁ w₂ w₃

/-! ### 1. Abelian Nijenhuis left Leibniz algebra on `LieAlgebra.AbelianLie V` -/

section AbelianNijenhuis

variable {R : Type u} {V : Type w} [CommRing R] [AddCommGroup V] [Module R V]

/-- Transports `opV : V →ₗ[R] V` to the abelian left Leibniz algebra `LieAlgebra.AbelianLie V`. -/
def abelianNijenhuisOp (opV : V →ₗ[R] V) :
    LieAlgebra.AbelianLie V →ₗ[R] LieAlgebra.AbelianLie V :=
  ((LieAlgebra.AbelianLie.linearEquiv R V).toLinearMap.comp opV).comp
    (LieAlgebra.AbelianLie.linearEquiv R V).symm.toLinearMap

theorem abelianNijenhuisOp_def (opV : V →ₗ[R] V) :
    abelianNijenhuisOp opV =
      ((LieAlgebra.AbelianLie.linearEquiv R V).toLinearMap.comp opV).comp
        (LieAlgebra.AbelianLie.linearEquiv R V).symm.toLinearMap := rfl

@[simp, grind =] theorem abelianNijenhuisOp_mk (opV : V →ₗ[R] V) (v : V) :
    abelianNijenhuisOp opV ⟨v⟩ = ⟨opV v⟩ := rfl

@[simp, grind =] theorem val_abelianNijenhuisOp (opV : V →ₗ[R] V) (x : LieAlgebra.AbelianLie V) :
    (abelianNijenhuisOp opV x).val = opV x.val := rfl

/-- Every `R`-linear operator on `V` defines a Nijenhuis operator on `LieAlgebra.AbelianLie V`. -/
theorem isNijenhuisOp_abelianNijenhuisOp (opV : V →ₗ[R] V) :
    IsNijenhuisOp (abelianNijenhuisOp opV) := fun _ _ ↦ by simp

end AbelianNijenhuis

/-! ### 2. Short-exact-sequence abelian extensions and diagram commutativity -/

/-- Short exact sequence `0 → (AbelianLie V, abelianNijenhuisOp opV) → (E, opE) → (L, N) → 0` of
morphisms of Nijenhuis left Leibniz `R`-algebras in which `opE` is a Nijenhuis operator on `E`. -/
structure AbelianExtension.{u', v', w', w₁'} (R : Type u') (L : Type v') (V : Type w')
    [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    (N : L →ₗ[R] L) (opV : V →ₗ[R] V) : Type (max u' v' w' (w₁' + 1)) where
  /-- Total left Leibniz algebra carrier of the extension. -/
  E : Type w₁'
  /-- Left Leibniz ring structure on `E`. -/
  [instLeftLeibnizRing : LeftLeibnizRing E]
  /-- Left Leibniz `R`-algebra structure on `E`. -/
  [instLeftLeibnizAlgebra : LeftLeibnizAlgebra R E]
  /-- Distinguished `R`-linear Nijenhuis operator on `E`. -/
  opE : E →ₗ[R] E
  /-- Nijenhuis operator identity for `opE` on `E`. -/
  isNijenhuis_opE : IsNijenhuisOp opE
  /-- Injective Nijenhuis left Leibniz morphism embedding `(AbelianLie V, opV)` into `(E, opE)`. -/
  inl : NijenhuisLeibnizHom R (LieAlgebra.AbelianLie V) E (abelianNijenhuisOp opV) opE
  /-- Surjective Nijenhuis left Leibniz morphism projecting `(E, opE)` onto `(L, N)`. -/
  proj : NijenhuisLeibnizHom R E L opE N
  /-- Injectivity of the kernel embedding `inl`. -/
  inl_injective : Function.Injective inl
  /-- Surjectivity of the quotient projection `proj`. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness at `E`: the image of `inl` equals the kernel of `proj`. -/
  exact : ∀ x : E, (∃ v : LieAlgebra.AbelianLie V, inl v = x) ↔ proj x = 0

namespace AbelianExtension

instance instLeftLeibnizRingE {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    {N : L →ₗ[R] L} {opV : V →ₗ[R] V} (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    LeftLeibnizRing A.E :=
  A.instLeftLeibnizRing

instance instLeftLeibnizAlgebraE {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    {N : L →ₗ[R] L} {opV : V →ₗ[R] V} (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    LeftLeibnizAlgebra R A.E :=
  A.instLeftLeibnizAlgebra

section DiagramAndKernel

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L} {opV : V →ₗ[R] V}

/-- Left square of the extension diagram: `A.opE` intertwines `A.inl` with `abelianNijenhuisOp opV`.
-/
theorem opE_inl (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (v : LieAlgebra.AbelianLie V) :
    A.opE (A.inl v) = A.inl (abelianNijenhuisOp opV v) := (A.inl.map_op v).symm

@[simp, grind =] theorem opE_inl_mk (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (v : V) :
    A.opE (A.inl ⟨v⟩) = A.inl ⟨opV v⟩ := (A.inl.map_op ⟨v⟩).symm

/-- Right square of the extension diagram: `A.proj` intertwines `A.opE` with `N`. -/
theorem proj_opE (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (x : A.E) :
    A.proj (A.opE x) = N (A.proj x) := A.proj.map_op x

/-- Embedded elements of `LieAlgebra.AbelianLie V` have trivial bracket in `A.E`. -/
@[simp, grind =] theorem lie_inl_inl (A : AbelianExtension.{u, v, w, w₁} R L V N opV)
    (u v : LieAlgebra.AbelianLie V) : ⁅A.inl u, A.inl v⁆ = 0 := by
  rw [← A.inl.map_lie, LieAlgebra.AbelianLie.lie_eq_zero, map_zero]

theorem lie_inl_mk_inl_mk (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (u v : V) :
    ⁅A.inl ⟨u⟩, A.inl ⟨v⟩⁆ = 0 := A.lie_inl_inl ⟨u⟩ ⟨v⟩

/-- Composite `A.proj ∘ A.inl` vanishes identically. -/
@[simp, grind =] theorem proj_inl (A : AbelianExtension.{u, v, w, w₁} R L V N opV)
    (v : LieAlgebra.AbelianLie V) : A.proj (A.inl v) = 0 := (A.exact (A.inl v)).mp ⟨v, rfl⟩

@[simp] theorem inl_mk_zero (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    A.inl ⟨0⟩ = 0 := map_zero A.inl

@[simp] theorem inl_mk_add (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (u v : V) :
    A.inl ⟨u + v⟩ = A.inl ⟨u⟩ + A.inl ⟨v⟩ := A.inl.map_add ⟨u⟩ ⟨v⟩

@[simp] theorem inl_mk_neg (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (u : V) :
    A.inl ⟨-u⟩ = -A.inl ⟨u⟩ := map_neg A.inl ⟨u⟩

@[simp] theorem inl_mk_sub (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (u v : V) :
    A.inl ⟨u - v⟩ = A.inl ⟨u⟩ - A.inl ⟨v⟩ := map_sub A.inl ⟨u⟩ ⟨v⟩

@[simp] theorem inl_mk_smul (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (c : R) (u : V) :
    A.inl ⟨c • u⟩ = c • A.inl ⟨u⟩ := A.inl.map_smul c ⟨u⟩

@[simp] theorem inl_mk_inj (A : AbelianExtension.{u, v, w, w₁} R L V N opV) {u v : V} :
    A.inl ⟨u⟩ = A.inl ⟨v⟩ ↔ u = v :=
  ⟨fun h ↦ congrArg LieAlgebra.AbelianLie.val (A.inl_injective h), fun h ↦ h ▸ rfl⟩

/-- Surjectivity of `A.proj` forces the base operator `N` to satisfy `IsNijenhuisOp N`. -/
theorem isNijenhuisOp_base (A : AbelianExtension.{u, v, w, w₁} R L V N opV) : IsNijenhuisOp N := by
  intro x y
  obtain ⟨x', rfl⟩ := A.proj_surjective x
  obtain ⟨y', rfl⟩ := A.proj_surjective y
  calc ⁅N (A.proj x'), N (A.proj y')⁆
      = A.proj ⁅A.opE x', A.opE y'⁆ := by rw [← A.proj_opE, ← A.proj_opE, A.proj.map_lie]
    _ = A.proj (A.opE (⁅A.opE x', y'⁆ + ⁅x', A.opE y'⁆ - A.opE ⁅x', y'⁆)) := by
        rw [A.isNijenhuis_opE x' y']
    _ = N (⁅N (A.proj x'), A.proj y'⁆ + ⁅A.proj x', N (A.proj y')⁆ -
          N ⁅A.proj x', A.proj y'⁆) := by
        simp only [A.proj_opE, map_sub, map_add, NijenhuisLeibnizHom.map_lie]

/-- Underlying `R`-linear injection `v ↦ A.inl ⟨v⟩` from `V` into `A.E`. -/
def inlLinear (A : AbelianExtension.{u, v, w, w₁} R L V N opV) : V →ₗ[R] A.E :=
  A.inl.toLinearMap.comp (LieAlgebra.AbelianLie.linearEquiv R V).toLinearMap

@[simp] theorem inlLinear_apply (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (v : V) :
    A.inlLinear v = A.inl ⟨v⟩ := rfl

theorem inlLinear_injective (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    Function.Injective A.inlLinear :=
  A.inl_injective.comp (LieAlgebra.AbelianLie.linearEquiv R V).injective

/-- The `R`-linear range of `A.inlLinear` coincides with `ker A.proj.toLinearMap`. -/
theorem range_inlLinear_eq_ker_proj (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    LinearMap.range A.inlLinear = LinearMap.ker A.proj.toLinearMap := by
  ext x
  simp only [LinearMap.mem_range, inlLinear_apply, LinearMap.mem_ker,
    NijenhuisLeibnizHom.coe_toLinearMap, ← A.exact x]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u⟩, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u.val, hu⟩⟩

/-- Canonical `R`-linear equivalence `V ≃ₗ[R] LinearMap.ker A.proj.toLinearMap`. -/
noncomputable def kerEquiv (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    V ≃ₗ[R] LinearMap.ker A.proj.toLinearMap :=
  (LinearEquiv.ofInjective A.inlLinear A.inlLinear_injective).trans
    (LinearEquiv.ofEq _ _ A.range_inlLinear_eq_ker_proj)

@[simp] theorem coe_kerEquiv (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (v : V) :
    (A.kerEquiv v : A.E) = A.inl ⟨v⟩ := rfl

@[simp] theorem inl_kerEquiv_symm (A : AbelianExtension.{u, v, w, w₁} R L V N opV)
    (k : LinearMap.ker A.proj.toLinearMap) :
    A.inl ⟨A.kerEquiv.symm k⟩ = (k : A.E) :=
  congrArg Subtype.val (A.kerEquiv.apply_symm_apply k)

@[simp] theorem kerEquiv_symm_inl (A : AbelianExtension.{u, v, w, w₁} R L V N opV) (v : V)
    (hv : A.inl ⟨v⟩ ∈ LinearMap.ker A.proj.toLinearMap) :
    A.kerEquiv.symm ⟨A.inl ⟨v⟩, hv⟩ = v := by
  have hk : (⟨A.inl ⟨v⟩, hv⟩ : LinearMap.ker A.proj.toLinearMap) = A.kerEquiv v := Subtype.ext rfl
  rw [hk, LinearEquiv.symm_apply_apply]

private lemma lie_inl_eq_of_proj_eq (A : AbelianExtension.{u, v, w, w₁} R L V N opV)
    {a b : A.E} (hab : A.proj a = A.proj b) (u : V) :
    ⁅a, A.inl ⟨u⟩⁆ = ⁅b, A.inl ⟨u⟩⁆ ∧ ⁅A.inl ⟨u⟩, a⁆ = ⁅A.inl ⟨u⟩, b⁆ := by
  have hsub : A.proj (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨w, hw⟩ := (A.exact (a - b)).mpr hsub
  have hl : ⁅a - b, A.inl ⟨u⟩⁆ = 0 := by rw [← hw, A.lie_inl_inl]
  have hr : ⁅A.inl ⟨u⟩, a - b⁆ = 0 := by rw [← hw, A.lie_inl_inl]
  exact ⟨sub_eq_zero.mp (by rwa [LeftLeibnizRing.sub_lie] at hl),
    sub_eq_zero.mp (by rwa [LeftLeibnizRing.lie_sub] at hr)⟩

end DiagramAndKernel

/-! ### 3. Isomorphism of abelian extensions -/

section Isomorphism

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L} {opV : V →ₗ[R] V}

/-- Isomorphism between two abelian extensions of `(L, N)` by `(V, opV)`, intertwining both the
kernel embeddings and the quotient projections. -/
structure Iso (A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV)
    (A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV) where
  /-- Underlying equivalence of Nijenhuis left Leibniz `R`-algebras. -/
  equiv : NijenhuisLeibnizEquiv R A₁.E A₂.E A₁.opE A₂.opE
  /-- Left triangle commutativity `equiv (A₁.inl v) = A₂.inl v`. -/
  comm_inl : ∀ v : LieAlgebra.AbelianLie V, equiv (A₁.inl v) = A₂.inl v
  /-- Right triangle commutativity `A₂.proj (equiv x) = A₁.proj x`. -/
  comm_proj : ∀ x : A₁.E, A₂.proj (equiv x) = A₁.proj x

namespace Iso

@[ext] theorem ext {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV} {i₁ i₂ : Iso A₁ A₂}
    (h : ∀ x : A₁.E, i₁.equiv x = i₂.equiv x) : i₁ = i₂ := by
  cases i₁; cases i₂; congr; exact NijenhuisLeibnizEquiv.ext h

@[simp] theorem comm_inl_apply {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV} (iso : Iso A₁ A₂)
    (v : LieAlgebra.AbelianLie V) : iso.equiv (A₁.inl v) = A₂.inl v := iso.comm_inl v

@[simp] theorem comm_proj_apply {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV} (iso : Iso A₁ A₂) (x : A₁.E) :
    A₂.proj (iso.equiv x) = A₁.proj x := iso.comm_proj x

/-- Identity isomorphism of an abelian extension. -/
def refl (A : AbelianExtension.{u, v, w, w₁} R L V N opV) : Iso A A where
  equiv := NijenhuisLeibnizEquiv.refl
  comm_inl _ := rfl
  comm_proj _ := rfl

@[simp] theorem refl_equiv (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    (refl A).equiv = NijenhuisLeibnizEquiv.refl := rfl

/-- Inverse of an isomorphism of abelian extensions. -/
@[symm] def symm {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV} (iso : Iso A₁ A₂) : Iso A₂ A₁ where
  equiv := iso.equiv.symm
  comm_inl v := by rw [← iso.comm_inl v, NijenhuisLeibnizEquiv.symm_apply_apply]
  comm_proj y := by simpa using (iso.comm_proj (iso.equiv.symm y)).symm

@[simp] theorem symm_equiv {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV} (iso : Iso A₁ A₂) :
    iso.symm.equiv = iso.equiv.symm := rfl

/-- Composition of isomorphisms of abelian extensions. -/
@[trans] def trans {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV}
    {A₃ : AbelianExtension.{u, v, w, w₃} R L V N opV}
    (i₁ : Iso A₁ A₂) (i₂ : Iso A₂ A₃) : Iso A₁ A₃ where
  equiv := i₁.equiv.trans i₂.equiv
  comm_inl _ := by simp
  comm_proj _ := by simp

@[simp] theorem trans_equiv {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV}
    {A₃ : AbelianExtension.{u, v, w, w₃} R L V N opV}
    (i₁ : Iso A₁ A₂) (i₂ : Iso A₂ A₃) : (i₁.trans i₂).equiv = i₁.equiv.trans i₂.equiv := rfl

end Iso

/-- Proposition that two abelian extensions of `(L, N)` by `(V, opV)` are isomorphic. -/
def Isomorphic (A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV)
    (A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV) : Prop := Nonempty (Iso A₁ A₂)

theorem isomorphic_def (A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV)
    (A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV) :
    Isomorphic A₁ A₂ = Nonempty (Iso A₁ A₂) := rfl

@[refl] theorem Isomorphic.refl (A : AbelianExtension.{u, v, w, w₁} R L V N opV) :
    Isomorphic A A := ⟨Iso.refl A⟩

@[symm] theorem Isomorphic.symm {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV} (h : Isomorphic A₁ A₂) : Isomorphic A₂ A₁ :=
  h.map Iso.symm

@[trans] theorem Isomorphic.trans {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV}
    {A₃ : AbelianExtension.{u, v, w, w₃} R L V N opV}
    (h₁ : Isomorphic A₁ A₂) (h₂ : Isomorphic A₂ A₃) : Isomorphic A₁ A₃ :=
  Nonempty.map2 Iso.trans h₁ h₂

end Isomorphism

/-! ### 4. Linear sections and existence over projective modules and fields -/

section Sections

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L} {opV : V →ₗ[R] V}

/-- An `R`-linear section of `A` is an `R`-linear map `s : L →ₗ[R] A.E` with `A.proj (s x) = x`. -/
structure Section (A : AbelianExtension.{u, v, w, w₁} R L V N opV) where
  /-- Underlying `R`-linear splitting map `L →ₗ[R] A.E`. -/
  toLinearMap : L →ₗ[R] A.E
  /-- Right-inverse identity `A.proj (toLinearMap x) = x`. -/
  proj_apply : ∀ x : L, A.proj (toLinearMap x) = x

namespace Section

variable {A : AbelianExtension.{u, v, w, w₁} R L V N opV}

attribute [coe] Section.toLinearMap

instance instCoeToLinearMap : CoeOut A.Section (L →ₗ[R] A.E) := ⟨Section.toLinearMap⟩

instance instFunLike : FunLike A.Section L A.E where
  coe s := s.toLinearMap
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr; exact LinearMap.ext (congrFun h)

instance instLinearMapClass : LinearMapClass A.Section R L A.E where
  map_add s x y := map_add s.toLinearMap x y
  map_smulₛₗ s r x := map_smul s.toLinearMap r x

@[simp] theorem coe_toLinearMap (s : A.Section) : ⇑s.toLinearMap = s := rfl

@[simp] theorem mk_apply (f : L →ₗ[R] A.E) (hf) (x : L) : (⟨f, hf⟩ : A.Section) x = f x := rfl

@[ext] theorem ext {s₁ s₂ : A.Section} (h : ∀ x : L, s₁ x = s₂ x) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

@[simp, grind =] theorem proj_section (s : A.Section) (x : L) : A.proj (s x) = x := s.proj_apply x

end Section

/-- Whenever `L` is a projective `R`-module, every abelian extension of `(L, N)` admits a section.
-/
theorem nonempty_section_of_projective [Module.Projective R L]
    (A : AbelianExtension.{u, v, w, w₁} R L V N opV) : Nonempty A.Section := by
  have hsurj : LinearMap.range A.proj.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr A.proj_surjective
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective A.proj.toLinearMap hsurj
  exact ⟨⟨s, fun x ↦ LinearMap.congr_fun hs x⟩⟩

end Sections

section FieldSections

variable {K : Type u} {L : Type v} {V : Type w} [Field K]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra K L] [AddCommGroup V] [Module K V]
variable {N : L →ₗ[K] L} {opV : V →ₗ[K] V}

/-- Over a field `K`, every abelian extension of `(L, N)` by `(V, opV)` admits a `K`-linear section.
-/
theorem nonempty_section (A : AbelianExtension.{u, v, w, w₁} K L V N opV) : Nonempty A.Section :=
  A.nonempty_section_of_projective

end FieldSections

/-! ### 5. Induced Nijenhuis Leibniz representation and section-independence -/

namespace Section

section InducedRepresentation

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L} {opV : V →ₗ[R] V}
variable {A : AbelianExtension.{u, v, w, w₁} R L V N opV}

/-- Left `R`-bilinear action `L →ₗ[R] V →ₗ[R] V` induced by `s` via
`A.inl ⟨s.lact x u⟩ = ⁅s x, A.inl ⟨u⟩⁆`. -/
noncomputable def lact (s : A.Section) : L →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun x u ↦ A.kerEquiv.symm ⟨⁅s x, A.inl ⟨u⟩⁆, by simp [LinearMap.mem_ker]⟩)
    (fun x₁ x₂ u ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_add, map_add, A.inl_kerEquiv_symm, LeftLeibnizRing.add_lie])
    (fun c x u ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_smul, map_smul, A.inl_kerEquiv_symm, LeftLeibnizAlgebra.smul_lie])
    (fun x u₁ u₂ ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_add, A.inl_kerEquiv_symm, LeftLeibnizRing.lie_add])
    (fun c x u ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_smul, A.inl_kerEquiv_symm, LeftLeibnizAlgebra.lie_smul])

@[simp, grind =] theorem inl_lact (s : A.Section) (x : L) (u : V) :
    A.inl ⟨s.lact x u⟩ = ⁅s x, A.inl ⟨u⟩⁆ :=
  A.inl_kerEquiv_symm ⟨⁅s x, A.inl ⟨u⟩⁆, by simp [LinearMap.mem_ker]⟩

/-- Right `R`-bilinear action `V →ₗ[R] L →ₗ[R] V` induced by `s` via
`A.inl ⟨s.ract u x⟩ = ⁅A.inl ⟨u⟩, s x⁆`. -/
noncomputable def ract (s : A.Section) : V →ₗ[R] L →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun u x ↦ A.kerEquiv.symm ⟨⁅A.inl ⟨u⟩, s x⁆, by simp [LinearMap.mem_ker]⟩)
    (fun u₁ u₂ x ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_add, A.inl_kerEquiv_symm, LeftLeibnizRing.add_lie])
    (fun c u x ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_smul, A.inl_kerEquiv_symm, LeftLeibnizAlgebra.smul_lie])
    (fun u x₁ x₂ ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_add, map_add, A.inl_kerEquiv_symm, LeftLeibnizRing.lie_add])
    (fun c u x ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_smul, map_smul, A.inl_kerEquiv_symm, LeftLeibnizAlgebra.lie_smul])

@[simp, grind =] theorem inl_ract (s : A.Section) (u : V) (x : L) :
    A.inl ⟨s.ract u x⟩ = ⁅A.inl ⟨u⟩, s x⁆ :=
  A.inl_kerEquiv_symm ⟨⁅A.inl ⟨u⟩, s x⁆, by simp [LinearMap.mem_ker]⟩

theorem lact_lact (s : A.Section) (x y : L) (u : V) :
    s.lact x (s.lact y u) = s.lact ⁅x, y⁆ u + s.lact y (s.lact x u) := by
  apply A.inl_mk_inj.mp
  have hxy : A.proj ⁅s x, s y⁆ = A.proj (s ⁅x, y⁆) := by simp
  rw [A.inl_mk_add, inl_lact, inl_lact, inl_lact, inl_lact, inl_lact, leibniz_lie,
    (A.lie_inl_eq_of_proj_eq hxy u).1]

theorem lact_ract (s : A.Section) (x y : L) (u : V) :
    s.lact x (s.ract u y) = s.ract (s.lact x u) y + s.ract u ⁅x, y⁆ := by
  apply A.inl_mk_inj.mp
  have hxy : A.proj ⁅s x, s y⁆ = A.proj (s ⁅x, y⁆) := by simp
  rw [A.inl_mk_add, inl_lact, inl_ract, inl_ract, inl_lact, inl_ract, leibniz_lie,
    (A.lie_inl_eq_of_proj_eq hxy u).2]

theorem ract_lie (s : A.Section) (x y : L) (u : V) :
    s.ract u ⁅x, y⁆ = s.ract (s.ract u x) y + s.lact x (s.ract u y) := by
  apply A.inl_mk_inj.mp
  have hxy : A.proj (s ⁅x, y⁆) = A.proj ⁅s x, s y⁆ := by simp
  rw [A.inl_mk_add, inl_ract, inl_ract, inl_ract, inl_lact, inl_ract,
    (A.lie_inl_eq_of_proj_eq hxy u).2, leibniz_lie]

theorem lact_op (s : A.Section) (x : L) (u : V) :
    s.lact (N x) (opV u) = opV (s.lact (N x) u + s.lact x (opV u) - opV (s.lact x u)) := by
  apply A.inl_mk_inj.mp
  have hNx : A.proj (s (N x)) = A.proj (A.opE (s x)) := by simp
  rw [inl_lact, (A.lie_inl_eq_of_proj_eq hNx (opV u)).1, ← A.opE_inl_mk u,
    A.isNijenhuis_opE (s x) (A.inl ⟨u⟩), ← (A.lie_inl_eq_of_proj_eq hNx u).1,
    A.opE_inl_mk u, ← inl_lact, ← inl_lact, ← inl_lact, A.opE_inl_mk,
    ← A.inl_mk_add, ← A.inl_mk_sub, A.opE_inl_mk]

theorem ract_op (s : A.Section) (u : V) (x : L) :
    s.ract (opV u) (N x) = opV (s.ract (opV u) x + s.ract u (N x) - opV (s.ract u x)) := by
  apply A.inl_mk_inj.mp
  have hNx : A.proj (s (N x)) = A.proj (A.opE (s x)) := by simp
  rw [inl_ract, (A.lie_inl_eq_of_proj_eq hNx (opV u)).2, ← A.opE_inl_mk u,
    A.isNijenhuis_opE (A.inl ⟨u⟩) (s x), ← (A.lie_inl_eq_of_proj_eq hNx u).2,
    A.opE_inl_mk u, ← inl_ract, ← inl_ract, ← inl_ract, A.opE_inl_mk,
    ← A.inl_mk_add, ← A.inl_mk_sub, A.opE_inl_mk]

/-- Nijenhuis Leibniz bimodule `(V, s.lact, s.ract, opV)` over `(L, N)` induced by `s : A.Section`.
-/
noncomputable def inducedBimodule (s : A.Section) : NijenhuisLeibnizBimodule R L V N where
  lact := s.lact
  ract := s.ract
  op := opV
  lact_lact := s.lact_lact
  lact_ract := s.lact_ract
  ract_lie := s.ract_lie
  lact_op := s.lact_op
  ract_op := s.ract_op

@[simp] theorem inducedBimodule_lact (s : A.Section) : s.inducedBimodule.lact = s.lact := rfl

@[simp] theorem inducedBimodule_ract (s : A.Section) : s.inducedBimodule.ract = s.ract := rfl

@[simp] theorem inducedBimodule_op (s : A.Section) : s.inducedBimodule.op = opV := rfl

/-- Difference `γ : L →ₗ[R] V` between two sections `s₁, s₂ : A.Section`, characterized by
`A.inl ⟨sectionDiff s₁ s₂ x⟩ = s₁ x - s₂ x`. -/
noncomputable def sectionDiff (s₁ s₂ : A.Section) : L →ₗ[R] V where
  toFun x := A.kerEquiv.symm ⟨s₁ x - s₂ x, by simp [LinearMap.mem_ker]⟩
  map_add' x y := A.inl_mk_inj.mp <| by
    simp only [A.inl_mk_add, A.inl_kerEquiv_symm, map_add]; abel
  map_smul' c x := A.inl_mk_inj.mp <| by
    simp only [RingHom.id_apply, A.inl_mk_smul, A.inl_kerEquiv_symm, map_smul, smul_sub]

@[simp, grind =] theorem inl_sectionDiff (s₁ s₂ : A.Section) (x : L) :
    A.inl ⟨sectionDiff s₁ s₂ x⟩ = s₁ x - s₂ x :=
  A.inl_kerEquiv_symm ⟨s₁ x - s₂ x, by simp [LinearMap.mem_ker]⟩

theorem apply_eq_add_inl_sectionDiff (s₁ s₂ : A.Section) (x : L) :
    s₁ x = s₂ x + A.inl ⟨sectionDiff s₁ s₂ x⟩ := by rw [inl_sectionDiff, add_sub_cancel]

theorem lact_eq (s₁ s₂ : A.Section) : s₁.lact = s₂.lact := by
  ext x u; apply A.inl_mk_inj.mp
  rw [inl_lact, inl_lact, apply_eq_add_inl_sectionDiff s₁ s₂ x, LeftLeibnizRing.add_lie,
    A.lie_inl_mk_inl_mk, add_zero]

theorem ract_eq (s₁ s₂ : A.Section) : s₁.ract = s₂.ract := by
  ext u x; apply A.inl_mk_inj.mp
  rw [inl_ract, inl_ract, apply_eq_add_inl_sectionDiff s₁ s₂ x, LeftLeibnizRing.lie_add,
    A.lie_inl_mk_inl_mk, add_zero]

/-- Any two linear sections of `A` induce the exact same Nijenhuis Leibniz bimodule on `(V, opV)`.
-/
theorem inducedBimodule_eq (s₁ s₂ : A.Section) : s₁.inducedBimodule = s₂.inducedBimodule := by
  ext <;> simp [lact_eq s₁ s₂, ract_eq s₁ s₂]

end InducedRepresentation

/-! ### 6. Associated `2`-cocycle and section-independence of its cohomology class -/

section AssociatedCocycle

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L} {opV : V →ₗ[R] V}
variable {A : AbelianExtension.{u, v, w, w₁} R L V N opV}

/-- Algebra-bracket `2`-cochain `ψ : L →ₗ[R] L →ₗ[R] V` associated to `s : A.Section`, defined by
`A.inl ⟨s.cocyclePsi x y⟩ = ⁅s x, s y⁆ - s ⁅x, y⁆`. -/
noncomputable def cocyclePsi (s : A.Section) : L →ₗ[R] L →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun x y ↦ A.kerEquiv.symm ⟨⁅s x, s y⁆ - s ⁅x, y⁆, by simp [LinearMap.mem_ker]⟩)
    (fun _ _ _ ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_add, A.inl_kerEquiv_symm, map_add, LeftLeibnizRing.add_lie]; abel)
    (fun _ _ _ ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_smul, A.inl_kerEquiv_symm, map_smul, LeftLeibnizAlgebra.smul_lie,
        smul_sub])
    (fun _ _ _ ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_add, A.inl_kerEquiv_symm, map_add, LeftLeibnizRing.lie_add]; abel)
    (fun _ _ _ ↦ A.inl_mk_inj.mp <| by
      simp only [A.inl_mk_smul, A.inl_kerEquiv_symm, map_smul, LeftLeibnizAlgebra.lie_smul,
        smul_sub])

@[simp, grind =] theorem inl_cocyclePsi (s : A.Section) (x y : L) :
    A.inl ⟨s.cocyclePsi x y⟩ = ⁅s x, s y⁆ - s ⁅x, y⁆ :=
  A.inl_kerEquiv_symm ⟨⁅s x, s y⁆ - s ⁅x, y⁆, by simp [LinearMap.mem_ker]⟩

theorem lie_section_eq (s : A.Section) (x y : L) :
    ⁅s x, s y⁆ = s ⁅x, y⁆ + A.inl ⟨s.cocyclePsi x y⟩ := by rw [inl_cocyclePsi, add_sub_cancel]

/-- Operator-intertwining `1`-cochain `χ : L →ₗ[R] V` associated to `s : A.Section`, defined by
`A.inl ⟨s.cocycleChi x⟩ = A.opE (s x) - s (N x)`. -/
noncomputable def cocycleChi (s : A.Section) : L →ₗ[R] V where
  toFun x := A.kerEquiv.symm ⟨A.opE (s x) - s (N x), by simp [LinearMap.mem_ker]⟩
  map_add' _ _ := A.inl_mk_inj.mp <| by
    simp only [A.inl_mk_add, A.inl_kerEquiv_symm, map_add]; abel
  map_smul' _ _ := A.inl_mk_inj.mp <| by
    simp only [RingHom.id_apply, A.inl_mk_smul, A.inl_kerEquiv_symm, map_smul, smul_sub]

@[simp, grind =] theorem inl_cocycleChi (s : A.Section) (x : L) :
    A.inl ⟨s.cocycleChi x⟩ = A.opE (s x) - s (N x) :=
  A.inl_kerEquiv_symm ⟨A.opE (s x) - s (N x), by simp [LinearMap.mem_ker]⟩

theorem opE_section_eq (s : A.Section) (x : L) :
    A.opE (s x) = s (N x) + A.inl ⟨s.cocycleChi x⟩ := by rw [inl_cocycleChi, add_sub_cancel]

/-- `s.cocyclePsi` is a Loday–Pirashvili `2`-cocycle with coefficients in `s.inducedBimodule`. -/
theorem d2_cocyclePsi (s : A.Section) :
    s.inducedBimodule.toLeibnizBimodule.d2 s.cocyclePsi = 0 := by
  ext x y z
  apply A.inl_mk_inj.mp
  simp only [LeibnizBimodule.d2_apply, LinearMap.zero_apply, A.inl_mk_sub, A.inl_mk_add,
    A.inl_mk_zero, inducedBimodule_lact, inducedBimodule_ract, inl_lact, inl_ract, inl_cocyclePsi,
    LeftLeibnizRing.lie_sub, LeftLeibnizRing.sub_lie]
  rw [leibniz_lie (s x) (s y) (s z), leibniz_lie x y z, map_add]
  abel

/-- Operator-cocycle compatibility `curriedOpD1 s.cocycleChi + curriedPhi2 s.cocyclePsi = 0`. -/
theorem curriedOpD1_cocycleChi_add_curriedPhi2_cocyclePsi (s : A.Section) :
    s.inducedBimodule.curriedOpD1 s.cocycleChi +
      s.inducedBimodule.curriedPhi2 s.cocyclePsi = 0 := by
  ext x y
  apply A.inl_mk_inj.mp
  have hN := A.isNijenhuisOp_base
  have h1 : ⁅A.opE (s x), A.opE (s y)⁆ =
      s ⁅N x, N y⁆ + A.inl ⟨s.cocyclePsi (N x) (N y)⟩ +
        A.inl ⟨s.lact (N x) (s.cocycleChi y)⟩ + A.inl ⟨s.ract (s.cocycleChi x) (N y)⟩ := by
    rw [opE_section_eq s x, opE_section_eq s y, LeftLeibnizRing.add_lie,
      LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add, A.lie_inl_mk_inl_mk,
      lie_section_eq, inl_lact, inl_ract]
    abel
  have h2 : A.opE (⁅A.opE (s x), s y⁆ + ⁅s x, A.opE (s y)⁆ - A.opE ⁅s x, s y⁆) =
      s ⁅N x, N y⁆ + A.inl ⟨s.cocycleChi (nijenhuisBracket N x y)⟩ +
        A.inl ⟨opV (s.cocyclePsi (N x) y)⟩ + A.inl ⟨opV (s.cocyclePsi x (N y))⟩ -
        A.inl ⟨opV (opV (s.cocyclePsi x y))⟩ +
        A.inl ⟨opV (s.lact x (s.cocycleChi y) + s.ract (s.cocycleChi x) y -
          s.cocycleChi ⁅x, y⁆)⟩ := by
    have hinner : ⁅A.opE (s x), s y⁆ + ⁅s x, A.opE (s y)⁆ - A.opE ⁅s x, s y⁆ =
        s (nijenhuisBracket N x y) +
          A.inl ⟨s.cocyclePsi (N x) y + s.cocyclePsi x (N y) - opV (s.cocyclePsi x y) +
            (s.lact x (s.cocycleChi y) + s.ract (s.cocycleChi x) y - s.cocycleChi ⁅x, y⁆)⟩ := by
      rw [opE_section_eq s x, opE_section_eq s y, lie_section_eq s x y, LeftLeibnizRing.add_lie,
        LeftLeibnizRing.lie_add, map_add, A.opE_inl_mk, opE_section_eq s ⁅x, y⁆,
        lie_section_eq s (N x) y, lie_section_eq s x (N y), ← inl_ract, ← inl_lact,
        nijenhuisBracket_apply]
      simp only [map_add, map_sub, A.inl_mk_add, A.inl_mk_sub]
      abel
    rw [hinner, map_add, opE_section_eq s (nijenhuisBracket N x y),
      hN.map_nijenhuisBracket x y, A.opE_inl_mk]
    simp only [map_add, map_sub, A.inl_mk_add, A.inl_mk_sub]
    abel
  have hEq : ⁅A.opE (s x), A.opE (s y)⁆ -
      A.opE (⁅A.opE (s x), s y⁆ + ⁅s x, A.opE (s y)⁆ - A.opE ⁅s x, s y⁆) = 0 :=
    sub_eq_zero.mpr (A.isNijenhuis_opE (s x) (s y))
  rw [h1, h2] at hEq
  simp only [LinearMap.add_apply, LinearMap.zero_apply, NijenhuisLeibnizBimodule.curriedOpD1_apply,
    NijenhuisLeibnizBimodule.curriedPhi2_apply, inducedBimodule_lact, inducedBimodule_ract,
    inducedBimodule_op, A.inl_mk_add, A.inl_mk_sub, A.inl_mk_zero]
  rw [← hEq]
  abel

/-- For every section `s : A.Section`, `(s.cocyclePsi, s.cocycleChi)` satisfies `nlaD2 = 0`. -/
theorem nlaD2_cocycle (s : A.Section) :
    s.inducedBimodule.nlaD2 (s.cocyclePsi, s.cocycleChi) = 0 := by
  rw [NijenhuisLeibnizBimodule.nlaD2_apply, s.d2_cocyclePsi, ← neg_add',
    s.curriedOpD1_cocycleChi_add_curriedPhi2_cocyclePsi, neg_zero]
  rfl

theorem nlaD2_cocycle_of_eq (s : A.Section) {B : NijenhuisLeibnizBimodule R L V N}
    (hB : s.inducedBimodule = B) : B.nlaD2 (s.cocyclePsi, s.cocycleChi) = 0 := by
  subst hB; exact s.nlaD2_cocycle

/-- Cohomology class of `(s.cocyclePsi, s.cocycleChi)` in `B.nlaCohomology hN 2` for any
`B : NijenhuisLeibnizBimodule R L V N` satisfying `s.inducedBimodule = B`. -/
noncomputable def cohomologyClassOf (s : A.Section) (hN : IsNijenhuisOp N)
    {B : NijenhuisLeibnizBimodule R L V N} (hB : s.inducedBimodule = B) :
    B.nlaCohomology hN 2 :=
  B.mkNlaCohomology2 hN s.cocyclePsi s.cocycleChi (s.nlaD2_cocycle_of_eq hB)

/-- Cohomology class of `(s.cocyclePsi, s.cocycleChi)` in `s.inducedBimodule.nlaCohomology hN 2`. -/
noncomputable def cohomologyClass (s : A.Section) (hN : IsNijenhuisOp N) :
    s.inducedBimodule.nlaCohomology hN 2 :=
  s.cohomologyClassOf hN rfl

theorem cohomologyClass_def (s : A.Section) (hN : IsNijenhuisOp N) :
    s.cohomologyClass hN = s.cohomologyClassOf hN rfl := rfl

/-- Changing sections shifts `cocyclePsi` by `B.toLeibnizBimodule.d1 (sectionDiff s₁ s₂)`. -/
theorem cocyclePsi_sub_eq_d1 (s₁ s₂ : A.Section) {B : NijenhuisLeibnizBimodule R L V N}
    (hB : s₂.inducedBimodule = B) :
    s₁.cocyclePsi - s₂.cocyclePsi = B.toLeibnizBimodule.d1 (sectionDiff s₁ s₂) := by
  subst hB; ext x y; apply A.inl_mk_inj.mp
  simp only [LinearMap.sub_apply, LeibnizBimodule.d1_apply, inducedBimodule_lact,
    inducedBimodule_ract, A.inl_mk_sub, A.inl_mk_add, inl_cocyclePsi, inl_lact, inl_ract]
  rw [apply_eq_add_inl_sectionDiff s₁ s₂ x, apply_eq_add_inl_sectionDiff s₁ s₂ y,
    apply_eq_add_inl_sectionDiff s₁ s₂ ⁅x, y⁆, LeftLeibnizRing.add_lie,
    LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add, A.lie_inl_mk_inl_mk]
  abel

/-- Changing sections shifts `cocycleChi` by `-B.curriedPhi1 (sectionDiff s₁ s₂)`. -/
theorem cocycleChi_sub_eq_neg_curriedPhi1 (s₁ s₂ : A.Section)
    {B : NijenhuisLeibnizBimodule R L V N} (hB : s₂.inducedBimodule = B) :
    s₁.cocycleChi - s₂.cocycleChi = -B.curriedPhi1 (sectionDiff s₁ s₂) := by
  subst hB; ext x; apply A.inl_mk_inj.mp
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, NijenhuisLeibnizBimodule.curriedPhi1_apply,
    inducedBimodule_op, A.inl_mk_sub, A.inl_mk_neg, inl_cocycleChi]
  rw [apply_eq_add_inl_sectionDiff s₁ s₂ x, apply_eq_add_inl_sectionDiff s₁ s₂ (N x),
    map_add, A.opE_inl_mk]
  abel

/-- Changing sections shifts `(cocyclePsi, cocycleChi)` by `B.nlaD1 (sectionDiff s₁ s₂, 0)`. -/
theorem cocycle_sub_eq_nlaD1 (s₁ s₂ : A.Section) {B : NijenhuisLeibnizBimodule R L V N}
    (hB : s₂.inducedBimodule = B) :
    (s₁.cocyclePsi, s₁.cocycleChi) - (s₂.cocyclePsi, s₂.cocycleChi) =
      B.nlaD1 (sectionDiff s₁ s₂, 0) := by
  refine Prod.ext (cocyclePsi_sub_eq_d1 s₁ s₂ hB) ?_
  change s₁.cocycleChi - s₂.cocycleChi = -B.curriedOpD0 0 - B.curriedPhi1 (sectionDiff s₁ s₂)
  rw [map_zero, neg_zero, zero_sub, cocycleChi_sub_eq_neg_curriedPhi1 s₁ s₂ hB]

/-- The cohomology class in `B.nlaCohomology hN 2` of `(cocyclePsi, cocycleChi)` is independent of
the choice of linear section. -/
theorem cohomologyClassOf_eq (s₁ s₂ : A.Section) (hN : IsNijenhuisOp N)
    {B : NijenhuisLeibnizBimodule R L V N}
    (hB₁ : s₁.inducedBimodule = B) (hB₂ : s₂.inducedBimodule = B) :
    s₁.cohomologyClassOf hN hB₁ = s₂.cohomologyClassOf hN hB₂ := by
  unfold cohomologyClassOf
  rw [NijenhuisLeibnizBimodule.mkNlaCohomology2_eq_iff]
  exact ⟨sectionDiff s₁ s₂, cocyclePsi_sub_eq_d1 s₁ s₂ hB₂,
    cocycleChi_sub_eq_neg_curriedPhi1 s₁ s₂ hB₂⟩

end AssociatedCocycle

end Section

/-! ### 7. Isomorphism invariance and section-free canonical classes over fields -/

section IsomorphismInvariance

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L} {opV : V →ₗ[R] V}

namespace Iso

variable {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
variable {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV}

/-- Transports a linear section `s₁ : A₁.Section` across `iso : Iso A₁ A₂` to `iso.equiv ∘ s₁`. -/
def mapSection (iso : Iso A₁ A₂) (s₁ : A₁.Section) : A₂.Section where
  toLinearMap := iso.equiv.toLinearEquiv.toLinearMap.comp s₁.toLinearMap
  proj_apply _ := by simp

@[simp] theorem mapSection_apply (iso : Iso A₁ A₂) (s₁ : A₁.Section) (x : L) :
    iso.mapSection s₁ x = iso.equiv (s₁ x) := rfl

@[simp] theorem mapSection_lact (iso : Iso A₁ A₂) (s₁ : A₁.Section) :
    (iso.mapSection s₁).lact = s₁.lact := by
  ext x u; apply A₂.inl_mk_inj.mp
  rw [Section.inl_lact, mapSection_apply, ← iso.comm_inl ⟨u⟩,
    ← NijenhuisLeibnizEquiv.map_lie, ← Section.inl_lact, iso.comm_inl]

@[simp] theorem mapSection_ract (iso : Iso A₁ A₂) (s₁ : A₁.Section) :
    (iso.mapSection s₁).ract = s₁.ract := by
  ext u x; apply A₂.inl_mk_inj.mp
  rw [Section.inl_ract, mapSection_apply, ← iso.comm_inl ⟨u⟩,
    ← NijenhuisLeibnizEquiv.map_lie, ← Section.inl_ract, iso.comm_inl]

@[simp] theorem mapSection_inducedBimodule (iso : Iso A₁ A₂) (s₁ : A₁.Section) :
    (iso.mapSection s₁).inducedBimodule = s₁.inducedBimodule := by ext <;> simp

@[simp] theorem mapSection_cocyclePsi (iso : Iso A₁ A₂) (s₁ : A₁.Section) :
    (iso.mapSection s₁).cocyclePsi = s₁.cocyclePsi := by
  ext x y; apply A₂.inl_mk_inj.mp
  rw [Section.inl_cocyclePsi, mapSection_apply, mapSection_apply, mapSection_apply,
    ← NijenhuisLeibnizEquiv.map_lie, ← map_sub, ← Section.inl_cocyclePsi, iso.comm_inl]

@[simp] theorem mapSection_cocycleChi (iso : Iso A₁ A₂) (s₁ : A₁.Section) :
    (iso.mapSection s₁).cocycleChi = s₁.cocycleChi := by
  ext x; apply A₂.inl_mk_inj.mp
  rw [Section.inl_cocycleChi, mapSection_apply, mapSection_apply,
    ← NijenhuisLeibnizEquiv.map_op, ← map_sub, ← Section.inl_cocycleChi, iso.comm_inl]

@[simp] theorem mapSection_cohomologyClassOf (iso : Iso A₁ A₂) (s₁ : A₁.Section)
    (hN : IsNijenhuisOp N) {B : NijenhuisLeibnizBimodule R L V N}
    (hB : s₁.inducedBimodule = B) :
    (iso.mapSection s₁).cohomologyClassOf hN ((iso.mapSection_inducedBimodule s₁).trans hB) =
      s₁.cohomologyClassOf hN hB := by
  simp only [Section.cohomologyClassOf, mapSection_cocyclePsi, mapSection_cocycleChi]

end Iso

namespace Isomorphic

variable {A₁ : AbelianExtension.{u, v, w, w₁} R L V N opV}
variable {A₂ : AbelianExtension.{u, v, w, w₂} R L V N opV}

/-- Sections of two isomorphic abelian extensions induce the same Nijenhuis Leibniz bimodule. -/
theorem inducedBimodule_eq (hiso : Isomorphic A₁ A₂) (s₁ : A₁.Section) (s₂ : A₂.Section) :
    s₁.inducedBimodule = s₂.inducedBimodule := by
  rcases hiso with ⟨iso⟩
  rw [← iso.mapSection_inducedBimodule s₁]
  exact Section.inducedBimodule_eq (iso.mapSection s₁) s₂

/-- Over any commutative ring `R`, two isomorphic abelian extensions give rise to the same
cohomology class in `B.nlaCohomology hN 2` for any choice of sections `s₁` and `s₂`. -/
theorem cohomologyClassOf_eq (hiso : Isomorphic A₁ A₂) (hN : IsNijenhuisOp N)
    (s₁ : A₁.Section) (s₂ : A₂.Section) {B : NijenhuisLeibnizBimodule R L V N}
    (hB₁ : s₁.inducedBimodule = B) (hB₂ : s₂.inducedBimodule = B) :
    s₁.cohomologyClassOf hN hB₁ = s₂.cohomologyClassOf hN hB₂ := by
  rcases hiso with ⟨iso⟩
  rw [← iso.mapSection_cohomologyClassOf s₁ hN hB₁]
  exact Section.cohomologyClassOf_eq (iso.mapSection s₁) s₂ hN _ hB₂

end Isomorphic

end IsomorphismInvariance

section FieldCanonicalClass

variable {K : Type u} {L : Type v} {V : Type w} [Field K]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra K L] [AddCommGroup V] [Module K V]
variable {N : L →ₗ[K] L} {opV : V →ₗ[K] V}

/-- Section-free canonical Nijenhuis Leibniz bimodule induced by an abelian extension over `K`. -/
noncomputable def canonicalBimodule (A : AbelianExtension.{u, v, w, w₁} K L V N opV) :
    NijenhuisLeibnizBimodule K L V N :=
  (Classical.choice A.nonempty_section).inducedBimodule

@[simp] theorem canonicalBimodule_op (A : AbelianExtension.{u, v, w, w₁} K L V N opV) :
    A.canonicalBimodule.op = opV := rfl

theorem Section.inducedBimodule_eq_canonicalBimodule
    {A : AbelianExtension.{u, v, w, w₁} K L V N opV} (s : A.Section) :
    s.inducedBimodule = A.canonicalBimodule :=
  Section.inducedBimodule_eq s (Classical.choice A.nonempty_section)

/-- Section-free canonical cohomology class in `B.nlaCohomology hN 2` over a field `K`. -/
noncomputable def canonicalCohomologyClassOf (A : AbelianExtension.{u, v, w, w₁} K L V N opV)
    (hN : IsNijenhuisOp N) {B : NijenhuisLeibnizBimodule K L V N}
    (hB : A.canonicalBimodule = B) : B.nlaCohomology hN 2 :=
  (Classical.choice A.nonempty_section).cohomologyClassOf hN hB

/-- Section-free canonical cohomology class in `A.canonicalBimodule.nlaCohomology hN 2`. -/
noncomputable def canonicalCohomologyClass (A : AbelianExtension.{u, v, w, w₁} K L V N opV)
    (hN : IsNijenhuisOp N) : A.canonicalBimodule.nlaCohomology hN 2 :=
  A.canonicalCohomologyClassOf hN rfl

theorem canonicalCohomologyClass_def (A : AbelianExtension.{u, v, w, w₁} K L V N opV)
    (hN : IsNijenhuisOp N) :
    A.canonicalCohomologyClass hN = A.canonicalCohomologyClassOf hN rfl := rfl

@[simp] theorem canonicalCohomologyClassOf_eq_zero_iff
    (A : AbelianExtension.{u, v, w, w₁} K L V N opV) (hN : IsNijenhuisOp N)
    {B : NijenhuisLeibnizBimodule K L V N} (hB : A.canonicalBimodule = B) :
    A.canonicalCohomologyClassOf hN hB = 0 ↔ A.canonicalCohomologyClass hN = 0 := by
  subst hB; rfl

theorem Section.cohomologyClassOf_eq_canonicalCohomologyClassOf
    {A : AbelianExtension.{u, v, w, w₁} K L V N opV} (s : A.Section)
    (hN : IsNijenhuisOp N) {B : NijenhuisLeibnizBimodule K L V N}
    (hB : A.canonicalBimodule = B) :
    s.cohomologyClassOf hN (s.inducedBimodule_eq_canonicalBimodule.trans hB) =
      A.canonicalCohomologyClassOf hN hB :=
  Section.cohomologyClassOf_eq s (Classical.choice A.nonempty_section) hN _ hB

/-- Over a field `K`, two isomorphic abelian extensions induce the same canonical bimodule. -/
theorem Isomorphic.canonicalBimodule_eq
    {A₁ : AbelianExtension.{u, v, w, w₁} K L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} K L V N opV}
    (hiso : Isomorphic A₁ A₂) : A₁.canonicalBimodule = A₂.canonicalBimodule :=
  hiso.inducedBimodule_eq (Classical.choice A₁.nonempty_section)
    (Classical.choice A₂.nonempty_section)

/-- Over a field `K`, two isomorphic abelian extensions of `(L, N)` by `(V, opV)` give rise to the
same element in `H^2_{NLA}(L, V)`, without any choice of section in the statement. -/
theorem Isomorphic.canonicalCohomologyClassOf_eq
    {A₁ : AbelianExtension.{u, v, w, w₁} K L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} K L V N opV}
    (hiso : Isomorphic A₁ A₂) (hN : IsNijenhuisOp N)
    {B : NijenhuisLeibnizBimodule K L V N} (hB₁ : A₁.canonicalBimodule = B) :
    A₁.canonicalCohomologyClassOf hN hB₁ =
      A₂.canonicalCohomologyClassOf hN (hiso.canonicalBimodule_eq.symm.trans hB₁) :=
  hiso.cohomologyClassOf_eq hN (Classical.choice A₁.nonempty_section)
    (Classical.choice A₂.nonempty_section) hB₁ _

theorem Isomorphic.canonicalCohomologyClass_eq
    {A₁ : AbelianExtension.{u, v, w, w₁} K L V N opV}
    {A₂ : AbelianExtension.{u, v, w, w₂} K L V N opV}
    (hiso : Isomorphic A₁ A₂) (hN : IsNijenhuisOp N) :
    A₁.canonicalCohomologyClass hN =
      A₂.canonicalCohomologyClassOf hN hiso.canonicalBimodule_eq.symm :=
  hiso.canonicalCohomologyClassOf_eq hN rfl

end FieldCanonicalClass

end AbelianExtension

/-! ### 8. Split cocycle abelian extensions and cohomology classification -/

section SplitCocycleExtension

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L}

/-- Distinguished Nijenhuis operator `(x, v) ↦ (N x, B.op v + g x)` on the split cocycle carrier
`B.toLeibnizBimodule.CocycleExt ⟨ω, hω⟩`. -/
def cocycleExtensionOp (B : NijenhuisLeibnizBimodule R L V N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hω : ω ∈ LinearMap.ker B.toLeibnizBimodule.d2) :
    B.toLeibnizBimodule.CocycleExt ⟨ω, hω⟩ →ₗ[R] B.toLeibnizBimodule.CocycleExt ⟨ω, hω⟩ :=
  (N.comp (LinearMap.fst R L V)).prod
    (B.op.comp (LinearMap.snd R L V) + g.comp (LinearMap.fst R L V))

@[simp] theorem cocycleExtensionOp_fst (B : NijenhuisLeibnizBimodule R L V N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hω : ω ∈ LinearMap.ker B.toLeibnizBimodule.d2) (x : L) (v : V) :
    (cocycleExtensionOp B ω g hω (x, v)).1 = N x := rfl

@[simp] theorem cocycleExtensionOp_snd (B : NijenhuisLeibnizBimodule R L V N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hω : ω ∈ LinearMap.ker B.toLeibnizBimodule.d2) (x : L) (v : V) :
    (cocycleExtensionOp B ω g hω (x, v)).2 = B.op v + g x := rfl

/-- When `B.nlaD2 (ω, g) = 0` and `IsNijenhuisOp N`, `cocycleExtensionOp B ω g` is a Nijenhuis
operator on `B.toLeibnizBimodule.CocycleExt`. -/
theorem isNijenhuisOp_cocycleExtensionOp (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hcocycle : B.nlaD2 (ω, g) = 0) :
    IsNijenhuisOp
      (cocycleExtensionOp B ω g (LinearMap.mem_ker.mpr (congrArg Prod.fst hcocycle))) := by
  have hsnd : -B.curriedOpD1 g - B.curriedPhi2 ω = 0 := congrArg Prod.snd hcocycle
  rw [← neg_add', neg_eq_zero] at hsnd
  intro ⟨x, u⟩ ⟨y, v⟩
  have hxy : B.curriedOpD1 g x y + B.curriedPhi2 ω x y = 0 :=
    DFunLike.congr_fun (DFunLike.congr_fun hsnd x) y
  rw [NijenhuisLeibnizBimodule.curriedOpD1_apply, NijenhuisLeibnizBimodule.curriedPhi2_apply] at hxy
  refine Prod.ext (hN x y) ?_
  change B.lact (N x) (B.op v + g y) + B.ract (B.op u + g x) (N y) + ω (N x) (N y) =
    B.op ((B.lact (N x) v + B.ract (B.op u + g x) y + ω (N x) y) +
      (B.lact x (B.op v + g y) + B.ract u (N y) + ω x (N y)) -
      (B.op (B.lact x v + B.ract u y + ω x y) + g ⁅x, y⁆)) +
      g (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)
  have hnb : ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆ = nijenhuisBracket N x y := by
    rw [nijenhuisBracket_apply, add_comm ⁅N x, y⁆ ⁅x, N y⁆]
  rw [hnb]
  apply sub_eq_zero.mp
  calc (B.lact (N x) (B.op v + g y) + B.ract (B.op u + g x) (N y) + ω (N x) (N y)) -
        (B.op ((B.lact (N x) v + B.ract (B.op u + g x) y + ω (N x) y) +
          (B.lact x (B.op v + g y) + B.ract u (N y) + ω x (N y)) -
          (B.op (B.lact x v + B.ract u y + ω x y) + g ⁅x, y⁆)) +
          g (nijenhuisBracket N x y))
      = (B.lact (N x) (B.op v) -
          (B.op (B.lact (N x) v) + B.op (B.lact x (B.op v)) - B.op (B.op (B.lact x v)))) +
        (B.ract (B.op u) (N y) -
          (B.op (B.ract (B.op u) y) + B.op (B.ract u (N y)) - B.op (B.op (B.ract u y)))) +
        ((B.lact (N x) (g y) + B.ract (g x) (N y) -
            B.op (B.lact x (g y) + B.ract (g x) y - g ⁅x, y⁆) - g (nijenhuisBracket N x y)) +
          (ω (N x) (N y) - B.op (ω x (N y)) - B.op (ω (N x) y) + B.op (B.op (ω x y)))) := by
        simp only [map_add, map_sub, LinearMap.add_apply]; abel
    _ = 0 := by rw [B.lact_op x v, B.ract_op u y, hxy]; simp only [map_add, map_sub]; abel

/-- Kernel embedding `v ↦ (0, v.val)` into `B.toLeibnizBimodule.CocycleExt ⟨ω, hω⟩`. -/
def cocycleInl (B : NijenhuisLeibnizBimodule R L V N) (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hω : ω ∈ LinearMap.ker B.toLeibnizBimodule.d2) :
    NijenhuisLeibnizHom R (LieAlgebra.AbelianLie V)
      (B.toLeibnizBimodule.CocycleExt ⟨ω, hω⟩)
      (abelianNijenhuisOp B.op) (cocycleExtensionOp B ω g hω) where
  toLinearMap := (LinearMap.inr R L V).comp
    (LieAlgebra.AbelianLie.linearEquiv R V).symm.toLinearMap
  map_lie' u v := Prod.ext (LeftLeibnizRing.zero_lie 0).symm <| by
    change (0 : V) = B.lact 0 v.val + B.ract u.val 0 + ω 0 0; simp
  map_op' v := Prod.ext (map_zero N) <| by change B.op v.val + g 0 = B.op v.val; simp

/-- Quotient projection `(x, v) ↦ x` from `B.toLeibnizBimodule.CocycleExt ⟨ω, hω⟩` to `L`. -/
def cocycleProj (B : NijenhuisLeibnizBimodule R L V N) (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hω : ω ∈ LinearMap.ker B.toLeibnizBimodule.d2) :
    NijenhuisLeibnizHom R (B.toLeibnizBimodule.CocycleExt ⟨ω, hω⟩) L
      (cocycleExtensionOp B ω g hω) N where
  toLinearMap := LinearMap.fst R L V
  map_lie' _ _ := rfl
  map_op' _ := rfl

/-- Split abelian extension of `(L, N)` by `(V, B.op)` on `L × V` constructed from a Nijenhuis
Leibniz bimodule `B` and a degree-`2` mapping-cone cocycle `(ω, g)` (`B.nlaD2 (ω, g) = 0`). -/
def cocycleAbelianExtension (B : NijenhuisLeibnizBimodule R L V N) (hN : IsNijenhuisOp N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) (hcocycle : B.nlaD2 (ω, g) = 0) :
    AbelianExtension.{u, v, w, max v w} R L V N B.op where
  E := B.toLeibnizBimodule.CocycleExt ⟨ω, LinearMap.mem_ker.mpr (congrArg Prod.fst hcocycle)⟩
  opE := cocycleExtensionOp B ω g (LinearMap.mem_ker.mpr (congrArg Prod.fst hcocycle))
  isNijenhuis_opE := isNijenhuisOp_cocycleExtensionOp B hN ω g hcocycle
  inl := cocycleInl B ω g (LinearMap.mem_ker.mpr (congrArg Prod.fst hcocycle))
  proj := cocycleProj B ω g (LinearMap.mem_ker.mpr (congrArg Prod.fst hcocycle))
  inl_injective _ _ h := LieAlgebra.AbelianLie.ext (congrArg Prod.snd (h : (_, _) = (_, _)))
  proj_surjective x := ⟨(x, 0), rfl⟩
  exact := fun ⟨x, u⟩ ↦
    ⟨fun ⟨v, hv⟩ ↦ (congrArg Prod.fst (hv : ((0 : L), v.val) = (x, u))).symm,
     fun hx ↦ ⟨⟨u⟩, Prod.ext (hx : x = 0).symm rfl⟩⟩

/-- Canonical zero-fiber section `x ↦ (x, 0)` of `cocycleAbelianExtension B hN ω g hcocycle`. -/
def cocycleSection (B : NijenhuisLeibnizBimodule R L V N) (hN : IsNijenhuisOp N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) (hcocycle : B.nlaD2 (ω, g) = 0) :
    (cocycleAbelianExtension B hN ω g hcocycle).Section where
  toLinearMap := LinearMap.inl R L V
  proj_apply _ := rfl

theorem cocycleSection_apply (B : NijenhuisLeibnizBimodule R L V N) (hN : IsNijenhuisOp N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) (hcocycle : B.nlaD2 (ω, g) = 0) (x : L) :
    (cocycleSection B hN ω g hcocycle x : L × V) = (x, 0) := rfl

@[simp] theorem cocycleSection_inducedBimodule (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hcocycle : B.nlaD2 (ω, g) = 0) :
    (cocycleSection B hN ω g hcocycle).inducedBimodule = B := by
  let A := cocycleAbelianExtension B hN ω g hcocycle
  ext x u
  · apply A.inl_mk_inj.mp
    rw [AbelianExtension.Section.inducedBimodule_lact, AbelianExtension.Section.inl_lact]
    refine Prod.ext (LeftLeibnizRing.lie_zero x) ?_
    change B.lact x u + B.ract 0 0 + ω x 0 = B.lact x u; simp
  · apply A.inl_mk_inj.mp
    rw [AbelianExtension.Section.inducedBimodule_ract, AbelianExtension.Section.inl_ract]
    refine Prod.ext (LeftLeibnizRing.zero_lie u) ?_
    change B.lact 0 0 + B.ract x u + ω 0 u = B.ract x u; simp
  · rfl

@[simp] theorem cocycleSection_cocyclePsi (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hcocycle : B.nlaD2 (ω, g) = 0) :
    (cocycleSection B hN ω g hcocycle).cocyclePsi = ω := by
  let A := cocycleAbelianExtension B hN ω g hcocycle
  ext x y
  apply A.inl_mk_inj.mp
  rw [AbelianExtension.Section.inl_cocyclePsi]
  refine Prod.ext (sub_self ⁅x, y⁆) ?_
  change (B.lact x 0 + B.ract 0 y + ω x y) - 0 = ω x y; simp

@[simp] theorem cocycleSection_cocycleChi (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hcocycle : B.nlaD2 (ω, g) = 0) :
    (cocycleSection B hN ω g hcocycle).cocycleChi = g := by
  let A := cocycleAbelianExtension B hN ω g hcocycle
  ext x
  apply A.inl_mk_inj.mp
  rw [AbelianExtension.Section.inl_cocycleChi]
  refine Prod.ext (sub_self (N x)) ?_
  change (B.op 0 + g x) - 0 = g x; simp

@[simp] theorem cocycleSection_cohomologyClassOf (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V)
    (hcocycle : B.nlaD2 (ω, g) = 0) :
    (cocycleSection B hN ω g hcocycle).cohomologyClassOf hN
        (cocycleSection_inducedBimodule B hN ω g hcocycle) =
      B.mkNlaCohomology2 hN ω g hcocycle := by
  simp only [AbelianExtension.Section.cohomologyClassOf, cocycleSection_cocyclePsi,
    cocycleSection_cocycleChi]

/-- Shear isomorphism between two split cocycle extensions whose cocycle pairs differ by
`(B.toLeibnizBimodule.d1 ψ, -B.curriedPhi1 ψ)`. -/
def shearCocycleAbelianExtensionIso (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] V) (g₁ g₂ : L →ₗ[R] V)
    (h₁ : B.nlaD2 (ω₁, g₁) = 0) (h₂ : B.nlaD2 (ω₂, g₂) = 0)
    (ψ : L →ₗ[R] V) (hω : ω₁ - ω₂ = B.toLeibnizBimodule.d1 ψ)
    (hg : g₁ - g₂ = -B.curriedPhi1 ψ) :
    AbelianExtension.Iso (cocycleAbelianExtension B hN ω₁ g₁ h₁)
      (cocycleAbelianExtension B hN ω₂ g₂ h₂) where
  equiv :=
    { toLeibnizEquiv := B.toLeibnizBimodule.shearCocycleEquiv
        ⟨ω₁, LinearMap.mem_ker.mpr (congrArg Prod.fst h₁)⟩
        ⟨ω₂, LinearMap.mem_ker.mpr (congrArg Prod.fst h₂)⟩ ψ hω
      map_op' := fun ⟨x, v⟩ ↦ Prod.ext rfl <| by
        have hg' : g₁ x - g₂ x = -(ψ (N x) - B.op (ψ x)) := DFunLike.congr_fun hg x
        change B.op (v + ψ x) + g₂ x = (B.op v + g₁ x) + ψ (N x)
        rw [map_add]
        apply sub_eq_zero.mp
        calc (B.op v + B.op (ψ x) + g₂ x) - (B.op v + g₁ x + ψ (N x))
            = -((g₁ x - g₂ x) + (ψ (N x) - B.op (ψ x))) := by abel
          _ = 0 := by rw [hg', neg_add_cancel, neg_zero] }
  comm_inl v := Prod.ext rfl (by change v.val + ψ 0 = v.val; simp)
  comm_proj _ := rfl

/-- Two split cocycle extensions associated to `B` are isomorphic if and only if their `2`-cocycles
define the same cohomology class in `B.nlaCohomology hN 2`. -/
theorem cocycleAbelianExtension_isomorphic_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] V) (g₁ g₂ : L →ₗ[R] V)
    (h₁ : B.nlaD2 (ω₁, g₁) = 0) (h₂ : B.nlaD2 (ω₂, g₂) = 0) :
    AbelianExtension.Isomorphic (cocycleAbelianExtension B hN ω₁ g₁ h₁)
        (cocycleAbelianExtension B hN ω₂ g₂ h₂) ↔
      B.mkNlaCohomology2 hN ω₁ g₁ h₁ = B.mkNlaCohomology2 hN ω₂ g₂ h₂ := by
  constructor
  · intro hiso
    have hcl := hiso.cohomologyClassOf_eq hN
      (cocycleSection B hN ω₁ g₁ h₁) (cocycleSection B hN ω₂ g₂ h₂)
      (cocycleSection_inducedBimodule B hN ω₁ g₁ h₁)
      (cocycleSection_inducedBimodule B hN ω₂ g₂ h₂)
    rwa [cocycleSection_cohomologyClassOf, cocycleSection_cohomologyClassOf] at hcl
  · intro heq
    obtain ⟨ψ, hω, hg⟩ := (B.mkNlaCohomology2_eq_iff hN ω₁ ω₂ g₁ g₂ h₁ h₂).mp heq
    exact ⟨shearCocycleAbelianExtensionIso B hN ω₁ ω₂ g₁ g₂ h₁ h₂ ψ hω hg⟩

/-- Every abelian extension `A` equipped with a linear section `s` is canonically isomorphic via
`(x, v) ↦ s x + A.inl ⟨v⟩` to its split cocycle model `cocycleAbelianExtension`. -/
noncomputable def AbelianExtension.Section.isoCocycleAbelianExtension {opV : V →ₗ[R] V}
    {A : AbelianExtension.{u, v, w, w₁} R L V N opV} (s : A.Section) (hN : IsNijenhuisOp N) :
    AbelianExtension.Iso
      (cocycleAbelianExtension s.inducedBimodule hN s.cocyclePsi s.cocycleChi s.nlaD2_cocycle)
      A :=
  let fwd : (L × V) →ₗ[R] A.E :=
    s.toLinearMap.comp (LinearMap.fst R L V) + A.inlLinear.comp (LinearMap.snd R L V)
  let rem : A.E →ₗ[R] LinearMap.ker A.proj.toLinearMap :=
    (LinearMap.id - s.toLinearMap.comp A.proj.toLinearMap).codRestrict
      (LinearMap.ker A.proj.toLinearMap) (fun z ↦ by simp [LinearMap.mem_ker])
  let bwd : A.E →ₗ[R] L × V := A.proj.toLinearMap.prod (A.kerEquiv.symm.toLinearMap.comp rem)
  { equiv :=
      { toLeibnizEquiv :=
          { toLinearEquiv := LinearEquiv.ofLinearMap fwd bwd
              (LinearMap.ext fun z ↦ by
                change s (A.proj z) + A.inl ⟨A.kerEquiv.symm (rem z)⟩ = z
                rw [A.inl_kerEquiv_symm]; change s (A.proj z) + (z - s (A.proj z)) = z; abel)
              (LinearMap.ext fun ⟨x, v⟩ ↦ by
                have hp : A.proj (s x + A.inl ⟨v⟩) = x := by simp
                refine Prod.ext hp (A.inl_mk_inj.mp ?_)
                change A.inl ⟨A.kerEquiv.symm (rem (s x + A.inl ⟨v⟩))⟩ = A.inl ⟨v⟩
                rw [A.inl_kerEquiv_symm]
                change (s x + A.inl ⟨v⟩) - s (A.proj (s x + A.inl ⟨v⟩)) = A.inl ⟨v⟩
                rw [hp, add_sub_cancel_left])
            map_lie' := fun ⟨x, u⟩ ⟨y, v⟩ ↦ by
              change s ⁅x, y⁆ + A.inl ⟨s.lact x v + s.ract u y + s.cocyclePsi x y⟩ =
                ⁅s x + A.inl ⟨u⟩, s y + A.inl ⟨v⟩⁆
              rw [A.inl_mk_add, A.inl_mk_add, AbelianExtension.Section.inl_lact,
                AbelianExtension.Section.inl_ract, LeftLeibnizRing.add_lie,
                LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add, A.lie_inl_mk_inl_mk,
                AbelianExtension.Section.lie_section_eq]
              abel }
        map_op' := fun ⟨x, v⟩ ↦ by
          change A.opE (s x + A.inl ⟨v⟩) = s (N x) + A.inl ⟨opV v + s.cocycleChi x⟩
          rw [map_add, A.opE_inl_mk, AbelianExtension.Section.opE_section_eq, A.inl_mk_add]
          abel }
    comm_inl := fun v ↦ by change s 0 + A.inl ⟨v.val⟩ = A.inl v; simp
    comm_proj := fun ⟨x, v⟩ ↦ by change A.proj (s x + A.inl ⟨v⟩) = x; simp }

end SplitCocycleExtension

/-! ### 9. Concrete non-Lie abelian extension witness on `DemirLeibniz ℝ` -/

namespace DemirLeibniz

section AbelianExtensionWitness

private def sndMulCocycle : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 1 * y 1)
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm])

@[simp] private lemma sndMulCocycle_apply (x y : DemirLeibniz ℝ) :
    sndMulCocycle x y = x 1 * y 1 := rfl

private lemma nlaD2_sndMulCocycle_eq_zero :
    let N := matOp (1 : ℝ) 1 0 0
    let B := NijenhuisLeibnizBimodule.trivial ℝ (DemirLeibniz ℝ) ℝ N 0
    B.nlaD2 (sndMulCocycle, 0) = 0 := by
  intro N B
  rw [NijenhuisLeibnizBimodule.nlaD2_apply]
  refine Prod.ext ?_ ?_
  · ext x y z; simp [B, LeibnizBimodule.d2_apply]
  · ext x y; simp [B, N, NijenhuisLeibnizBimodule.curriedPhi2_apply]

/-- Concrete witness on the non-Lie left Leibniz algebra `DemirLeibniz ℝ` equipped with the
non-scalar idempotent Nijenhuis operator `N = matOp 1 1 0 0`: exhibits two `ℝ`-abelian extensions
`A₁` and `A₂` by `(ℝ, 0)` whose total spaces are non-Lie left Leibniz algebras, such that `A₁` has
nonzero canonical `H^2_{NLA}` class and is not isomorphic to `A₂`. -/
theorem exists_nonisomorphic_abelianExtension_witness :
    let N := matOp (1 : ℝ) 1 0 0
    let hN : IsNijenhuisOp N := matOp_idem_witness.2.2.2.2.1
    ∃ (A₁ A₂ : AbelianExtension.{0, 0, 0, 0} ℝ (DemirLeibniz ℝ) ℝ N 0),
      (∃ x : DemirLeibniz ℝ, ⁅x, x⁆ ≠ 0) ∧
      (∀ c : ℝ, N ≠ c • LinearMap.id) ∧
      (∃ z : A₁.E, ⁅z, z⁆ ≠ 0) ∧
      A₁.canonicalCohomologyClass hN ≠ 0 ∧
      ¬ AbelianExtension.Isomorphic A₁ A₂ := by
  intro N hN
  let B := NijenhuisLeibnizBimodule.trivial ℝ (DemirLeibniz ℝ) ℝ N 0
  have h1 : B.nlaD2 (sndMulCocycle, 0) = 0 := nlaD2_sndMulCocycle_eq_zero
  have h0 : B.nlaD2 (0, 0) = 0 := map_zero B.nlaD2
  let A₁ := cocycleAbelianExtension B hN sndMulCocycle 0 h1
  let A₂ := cocycleAbelianExtension B hN 0 0 h0
  let s₁ := cocycleSection B hN sndMulCocycle 0 h1
  have hclass_ne : B.mkNlaCohomology2 hN sndMulCocycle 0 h1 ≠ 0 := by
    rw [ne_eq, NijenhuisLeibnizBimodule.mkNlaCohomology2_eq_zero_iff]
    rintro ⟨ψ, hψω, hψg⟩
    have hψN : ψ (e₁ ℝ) = 0 := by
      have heval : -(B.curriedPhi1 ψ (e₁ ℝ)) = 0 := DFunLike.congr_fun hψg.symm (e₁ ℝ)
      have hNe1 : N (e₁ ℝ) = e₁ ℝ := by ext <;> simp [N]
      simpa [B, NijenhuisLeibnizBimodule.curriedPhi1_apply, hNe1] using heval
    have h22 : sndMulCocycle (e₂ ℝ) (e₂ ℝ) = B.toLeibnizBimodule.d1 ψ (e₂ ℝ) (e₂ ℝ) :=
      DFunLike.congr_fun (DFunLike.congr_fun hψω (e₂ ℝ)) (e₂ ℝ)
    simp [B, LeibnizBimodule.d1_apply, lie_e₂_e₂, hψN] at h22
  have hnonLieE : ∃ z : A₁.E, ⁅z, z⁆ ≠ 0 := by
    refine ⟨s₁ (e₂ ℝ), fun hz ↦ ?_⟩
    have hproj : A₁.proj ⁅s₁ (e₂ ℝ), s₁ (e₂ ℝ)⁆ = 0 := by rw [hz, map_zero]
    rw [NijenhuisLeibnizHom.map_lie, AbelianExtension.Section.proj_section] at hproj
    exact lie_e₂_self_ne_zero hproj
  have hB₁ : A₁.canonicalBimodule = B :=
    s₁.inducedBimodule_eq_canonicalBimodule.symm.trans
      (cocycleSection_inducedBimodule B hN sndMulCocycle 0 h1)
  have hcan_ne : A₁.canonicalCohomologyClass hN ≠ 0 := by
    intro hzero
    apply hclass_ne
    have htr := s₁.cohomologyClassOf_eq_canonicalCohomologyClassOf hN hB₁
    rw [cocycleSection_cohomologyClassOf] at htr
    rw [htr]
    exact (A₁.canonicalCohomologyClassOf_eq_zero_iff hN hB₁).mpr hzero
  have hnotIso : ¬ AbelianExtension.Isomorphic A₁ A₂ := by
    rw [cocycleAbelianExtension_isomorphic_iff]
    have hzero_mk : B.mkNlaCohomology2 hN 0 0 h0 = 0 := by
      rw [NijenhuisLeibnizBimodule.mkNlaCohomology2_eq_zero_iff]
      exact ⟨0, by simp, by simp⟩
    rw [hzero_mk]
    exact hclass_ne
  exact ⟨A₁, A₂, exists_lie_self_ne_zero, matOp_idem_witness.1, hnonLieE, hcan_ne, hnotIso⟩

end AbelianExtensionWitness

end DemirLeibniz

end Papers.arxiv_2306_06428
