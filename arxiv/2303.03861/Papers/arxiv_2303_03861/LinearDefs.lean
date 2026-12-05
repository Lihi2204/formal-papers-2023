module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mosarof Sarkar and Shubh N. Singh, "Semigroups of (linear) transformations whose restrictions
belong to a given semigroup", arXiv:2303.03861 (v1), https://arxiv.org/abs/2303.03861v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.LinearUnitRegular
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Module.Equiv.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Linarith

/-!
# Restricted Linear Transformation Semigroups $L_{\mathbb{S}(W)}(V)$ and Automorphism Subgroups

This module defines the restricted linear transformation semigroup
$L_{\mathbb{S}(W)}(V) = \{f \in L(V) \mid f_{\upharpoonright_W} \in \mathbb{S}(W)\}$ in
`(Module.End K V)ᵐᵒᵖ` for a vector space $V$ over a field $K$, a subspace $W \le V$, and a
subsemigroup $\mathbb{S}(W) \le L(W)$, proves the boundary identifications ($W = \bot$,
$W = \top$, $\mathbb{S}(W) = \top$) and surjectivity of the restriction epimorphism
$\varphi : L_{\mathbb{S}(W)}(V) \to \mathbb{S}(W)$, and develops `IsAutSubgroup` and the
monoid lift `restrictLinearSubmonoid` when $I_W \in \mathbb{S}(W)$.

## Main declarations

- `restrictModuleEndOp`, `restrictLinearSubsemigroup`, `mkRestrictLinear`,
  `mem_restrictLinearSubsemigroup_top_iff`, `restrictLinearSubsemigroup_bot`.
- `restrictLinearHom`, `restrictLinearHom_surjective`, `restrictLinearHom_one`,
  `restrictLinearEquivOfEqTop`, `restrictLinearTopMulEquiv`.
- `IsAutSubgroup`, `isAutSubgroup_iff_exists_units_subgroup`,
  `isAutSubgroup_iff_exists_linearEquiv_subgroup`, `isAutSubgroup_of_subsingleton`,
  `isAutSubgroup_iff_isRegular_and_forall_surjective`.
- `linearSubmonoidOfOneMem`, `IsAutSubgroup.isUnitRegular`, `restrictLinearSubmonoid`,
  `restrictLinearMonoidHom`, `restrictLinearMonoidHom_surjective`,
  `restrictLinearSubmonoidEquivOfEqTop`, `restrictLinearSubmonoidTopMulEquiv`.
- `autSubsemigroup`, `one_mem_autSubsemigroup`, `isAutSubgroup_autSubsemigroup`, `fin3Plane`,
  `fin3Plane_ne_bot_and_ne_top`, `nontrivial_autSubsemigroup_fin3Plane`.

## Source correspondence

- `main.tex` (`arXiv:2303.03861v1`), Section 1 (L103–107) and
  Section 4 (L592–612):
  - Section 1 (L103–107): `restrictModuleEndOp`, `restrictLinearSubsemigroup`,
    `restrictLinearSubsemigroup_bot`, `restrictLinearTopMulEquiv`,
    `mem_restrictLinearSubsemigroup_top_iff`.
  - : `restrictLinearHom`, `restrictLinearHom_surjective`,
    `restrictLinearHom_one`, `restrictLinearMonoidHom`, `restrictLinearMonoidHom_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03861

open Semigroup Monoid

section LinearSubsemigroupBasic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The restriction of a `W`-invariant linear endomorphism `f : Module.End K V` to `W`, viewed in
`(Module.End K W)ᵐᵒᵖ` for diagram-order composition. -/
def restrictModuleEndOp {W : Submodule K V} (f : Module.End K V) (hf : ∀ w ∈ W, f w ∈ W) :
    (Module.End K W)ᵐᵒᵖ := MulOpposite.op (LinearMap.restrict f hf)

lemma restrictModuleEndOp_def {W : Submodule K V} (f : Module.End K V) (hf : ∀ w ∈ W, f w ∈ W) :
    restrictModuleEndOp f hf = MulOpposite.op (LinearMap.restrict f hf) := rfl

@[simp, grind =] theorem unop_restrictModuleEndOp_apply {W : Submodule K V} (f : Module.End K V)
    (hf : ∀ w ∈ W, f w ∈ W) (w : W) : ((restrictModuleEndOp f hf).unop w : V) = f w := rfl

@[simp, grind =] theorem restrictModuleEndOp_id {W : Submodule K V}
    (hf : ∀ w ∈ W, (LinearMap.id : Module.End K V) w ∈ W := fun _ hw ↦ hw) :
    restrictModuleEndOp (LinearMap.id : Module.End K V) hf = 1 :=
  MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl)

@[simp, grind =] theorem restrictModuleEndOp_comp {W : Submodule K V} {f g : Module.End K V}
    (hf : ∀ w ∈ W, f w ∈ W) (hg : ∀ w ∈ W, g w ∈ W)
    (hfg : ∀ w ∈ W, (g ∘ₗ f) w ∈ W := fun w hw ↦ hg (f w) (hf w hw)) :
    restrictModuleEndOp (g ∘ₗ f) hfg = restrictModuleEndOp f hf * restrictModuleEndOp g hg :=
  MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl)

/-- Equality criterion for `restrictModuleEndOp` via values on `W`. -/
theorem restrictModuleEndOp_eq_iff {W : Submodule K V} {f g : Module.End K V}
    (hf : ∀ w ∈ W, f w ∈ W) (hg : ∀ w ∈ W, g w ∈ W) :
    restrictModuleEndOp f hf = restrictModuleEndOp g hg ↔ ∀ w ∈ W, f w = g w :=
  ⟨fun h w hw ↦ congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ (γ.unop ⟨w, hw⟩ : V)) h,
    fun h ↦ MulOpposite.unop_injective (LinearMap.ext fun w ↦ Subtype.ext (h w.1 w.2))⟩

/-- The subsemigroup $L_{\mathbb{S}(W)}(V) = \{f \in L(V) \mid f_{\upharpoonright_W} \in
\mathbb{S}(W)\}$ of `(Module.End K V)ᵐᵒᵖ` consisting of `W`-invariant linear endomorphisms whose
restriction to `W` belongs to `S`. -/
def restrictLinearSubsemigroup (W : Submodule K V) (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) :
    Subsemigroup (Module.End K V)ᵐᵒᵖ where
  carrier := {f : (Module.End K V)ᵐᵒᵖ |
    ∃ hf : ∀ w ∈ W, f.unop w ∈ W, restrictModuleEndOp f.unop hf ∈ S}
  mul_mem' := by
    rintro _ _ ⟨hf, hfS⟩ ⟨hg, hgS⟩
    exact ⟨fun w hw ↦ hg _ (hf w hw), restrictModuleEndOp_comp hf hg _ ▸ S.mul_mem hfS hgS⟩

lemma restrictLinearSubsemigroup_def (W : Submodule K V) (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) :
    (restrictLinearSubsemigroup W S : Set (Module.End K V)ᵐᵒᵖ) =
      {f | ∃ hf : ∀ w ∈ W, f.unop w ∈ W, restrictModuleEndOp f.unop hf ∈ S} := rfl

@[simp, grind =] theorem mem_restrictLinearSubsemigroup_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {f : (Module.End K V)ᵐᵒᵖ} :
    f ∈ restrictLinearSubsemigroup W S ↔
      ∃ hf : ∀ w ∈ W, f.unop w ∈ W, restrictModuleEndOp f.unop hf ∈ S := Iff.rfl

/-- Constructs an element of `restrictLinearSubsemigroup W S` from a `W`-invariant linear
endomorphism `f` whose restriction to `W` lies in `S`. -/
def mkRestrictLinear {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (f : Module.End K V) (hf : ∀ w ∈ W, f w ∈ W) (hfS : restrictModuleEndOp f hf ∈ S) :
    restrictLinearSubsemigroup W S := ⟨MulOpposite.op f, hf, hfS⟩

lemma mkRestrictLinear_def {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (f : Module.End K V) (hf : ∀ w ∈ W, f w ∈ W) (hfS : restrictModuleEndOp f hf ∈ S) :
    mkRestrictLinear f hf hfS = ⟨MulOpposite.op f, hf, hfS⟩ := rfl

@[simp, grind =] theorem coe_mkRestrictLinear {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (f : Module.End K V) (hf : ∀ w ∈ W, f w ∈ W)
    (hfS : restrictModuleEndOp f hf ∈ S) :
    ((mkRestrictLinear f hf hfS : restrictLinearSubsemigroup W S) : (Module.End K V)ᵐᵒᵖ) =
      MulOpposite.op f := rfl

/-- Any element of `restrictLinearSubsemigroup W S` maps `W` into `W`. -/
theorem map_mem_of_mem_restrictLinearSubsemigroup {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {f : (Module.End K V)ᵐᵒᵖ}
    (hf : f ∈ restrictLinearSubsemigroup W S) {w : V} (hw : w ∈ W) : f.unop w ∈ W :=
  hf.choose w hw

/-- Every element of `restrictLinearSubsemigroup W ⊤` is simply a `W`-invariant
endomorphism of `V`. -/
theorem mem_restrictLinearSubsemigroup_top_iff {W : Submodule K V} {f : (Module.End K V)ᵐᵒᵖ} :
    f ∈ restrictLinearSubsemigroup W ⊤ ↔ ∀ w ∈ W, f.unop w ∈ W :=
  ⟨fun ⟨hf, _⟩ ↦ hf, fun hf ↦ ⟨hf, Subsemigroup.mem_top _⟩⟩

/-- When `W = ⊥` and `S` is nonempty, `restrictLinearSubsemigroup (⊥ : Submodule K V) S`
is all of `(Module.End K V)ᵐᵒᵖ`. -/
theorem restrictLinearSubsemigroup_bot {S : Subsemigroup (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ}
    (hS : (S : Set (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ).Nonempty) :
    restrictLinearSubsemigroup (⊥ : Submodule K V) S = ⊤ := by
  rw [Subsemigroup.eq_top_iff']; intro f
  have hf : ∀ w ∈ (⊥ : Submodule K V), f.unop w ∈ (⊥ : Submodule K V) := fun w hw ↦ by
    rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]
  obtain ⟨s₀, hs₀⟩ := hS
  have heq : restrictModuleEndOp f.unop hf = s₀ :=
    MulOpposite.unop_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  exact ⟨hf, heq ▸ hs₀⟩

/-- The canonical restriction homomorphism $\varphi : L_{\mathbb{S}(W)}(V) \to \mathbb{S}(W)$
sending `f` to its restriction $f_{\upharpoonright_W}$. -/
def restrictLinearHom {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} :
    restrictLinearSubsemigroup W S →ₙ* S where
  toFun f := ⟨restrictModuleEndOp f.1.unop f.2.choose, f.2.choose_spec⟩
  map_mul' _ _ := Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl))

lemma restrictLinearHom_def {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (f : restrictLinearSubsemigroup W S) :
    restrictLinearHom f = ⟨restrictModuleEndOp f.1.unop f.2.choose, f.2.choose_spec⟩ := rfl

@[simp, grind =] theorem coe_unop_restrictLinearHom_apply {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (f : restrictLinearSubsemigroup W S) (w : W) :
    ((restrictLinearHom f : S).1.unop w : V) = f.1.unop w := rfl

/-- The underlying element `(restrictLinearHom f : (Module.End K W)ᵐᵒᵖ)` equals
`restrictModuleEndOp f.1.unop hf` for any invariance proof `hf`. -/
theorem coe_restrictLinearHom_eq {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (f : restrictLinearSubsemigroup W S) (hf : ∀ w ∈ W, f.1.unop w ∈ W) :
    (restrictLinearHom f : (Module.End K W)ᵐᵒᵖ) = restrictModuleEndOp f.1.unop hf :=
  MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl)

@[simp, grind =] theorem restrictLinearHom_mkRestrictLinear {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (f : Module.End K V) (hf : ∀ w ∈ W, f w ∈ W)
    (hfS : restrictModuleEndOp f hf ∈ S) :
    restrictLinearHom (mkRestrictLinear f hf hfS) = ⟨restrictModuleEndOp f hf, hfS⟩ :=
  Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl))

/-- The image of the range of `(restrictLinearHom f).1.unop` in `V` equals `W.map f.1.unop`. -/
theorem map_subtype_range_restrictLinearHom {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (f : restrictLinearSubsemigroup W S) :
    Submodule.map W.subtype (LinearMap.range (restrictLinearHom f).1.unop) =
      Submodule.map f.1.unop W := by
  ext y; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
  exact ⟨by rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w.1, w.2, rfl⟩,
    by rintro ⟨w, hw, rfl⟩; exact ⟨(restrictLinearHom f).1.unop ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩⟩

/-- The restriction homomorphism `restrictLinearHom` is surjective. -/
theorem restrictLinearHom_surjective {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} :
    Function.Surjective (restrictLinearHom (W := W) (S := S)) := fun α ↦ by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let f : Module.End K V := W.subtype ∘ₗ α.1.unop ∘ₗ W.projectionOnto Q hQ
  have hf : ∀ w ∈ W, f w ∈ W := fun _ _ ↦ SetLike.coe_mem _
  have heq : restrictModuleEndOp f hf = α.1 := MulOpposite.unop_injective <| LinearMap.ext fun w ↦
    Subtype.ext <| by
      simp only [unop_restrictModuleEndOp_apply, f, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_left, Submodule.coe_subtype]
  exact ⟨mkRestrictLinear f hf (heq ▸ α.2), Subtype.ext (by
    rw [restrictLinearHom_mkRestrictLinear]; exact heq)⟩

/-- The identity `1` belongs to `restrictLinearSubsemigroup W S` iff `1 ∈ S`. -/
@[grind =] theorem one_mem_restrictLinearSubsemigroup_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} :
    (1 : (Module.End K V)ᵐᵒᵖ) ∈ restrictLinearSubsemigroup W S ↔
      (1 : (Module.End K W)ᵐᵒᵖ) ∈ S := by
  refine ⟨fun ⟨hf, hfS⟩ ↦ ?_, fun h1 ↦ ⟨fun _ hw ↦ hw, ?_⟩⟩
  · have heq : restrictModuleEndOp (W := W) (1 : (Module.End K V)ᵐᵒᵖ).unop hf = 1 :=
      MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl)
    exact heq ▸ hfS
  · have heq : restrictModuleEndOp (W := W) (1 : (Module.End K V)ᵐᵒᵖ).unop (fun _ hw ↦ hw) = 1 :=
      MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl)
    exact heq ▸ h1

/-- If `1` belongs to `restrictLinearSubsemigroup W S`, then `restrictLinearHom` maps `1` to `1`.
-/
theorem restrictLinearHom_one {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (h1 : (1 : (Module.End K V)ᵐᵒᵖ) ∈ restrictLinearSubsemigroup W S) :
    (restrictLinearHom (W := W) (S := S) ⟨1, h1⟩ : (Module.End K W)ᵐᵒᵖ) = 1 :=
  (coe_restrictLinearHom_eq ⟨1, h1⟩ (fun _ hw ↦ hw)).trans
    (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl))

/-- When `W = ⊤`, `restrictLinearHom` upgrades to a multiplicative equivalence
`restrictLinearSubsemigroup W S ≃* S`. -/
noncomputable def restrictLinearEquivOfEqTop {W : Submodule K V} (hW : W = ⊤)
    (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) :
    restrictLinearSubsemigroup W S ≃* S :=
  let e : W ≃ₗ[K] V := LinearEquiv.ofBijective W.subtype
    ⟨Subtype.coe_injective, fun v ↦ ⟨⟨v, hW ▸ Submodule.mem_top⟩, rfl⟩⟩
  { toFun := restrictLinearHom
    invFun := fun α ↦
      let f : Module.End K V := W.subtype ∘ₗ α.1.unop ∘ₗ e.symm.toLinearMap
      have hf : ∀ w ∈ W, f w ∈ W := fun _ _ ↦ hW ▸ Submodule.mem_top
      have hfS : restrictModuleEndOp f hf ∈ S := by
        have heq : restrictModuleEndOp f hf = α.1 := MulOpposite.unop_injective <|
          LinearMap.ext fun w ↦ Subtype.ext <| by
            have hsymm : e.symm w.1 = w := e.injective (e.apply_symm_apply w.1)
            simp only [unop_restrictModuleEndOp_apply, f, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, hsymm, Submodule.coe_subtype]
        exact heq ▸ α.2
      mkRestrictLinear f hf hfS
    left_inv := fun f ↦ Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
      have hv : v ∈ W := hW ▸ Submodule.mem_top
      have hev : e ⟨v, hv⟩ = v := rfl
      have hsymm : e.symm v = ⟨v, hv⟩ := e.symm_apply_eq.mpr hev.symm
      change (W.subtype ∘ₗ (restrictLinearHom f).1.unop ∘ₗ e.symm.toLinearMap) v = f.1.unop v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, Submodule.coe_subtype,
        coe_unop_restrictLinearHom_apply]
    right_inv := fun α ↦ Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun w ↦
      Subtype.ext <| by
        have hsymm : e.symm w.1 = w := e.injective (e.apply_symm_apply w.1)
        change ((restrictLinearHom (mkRestrictLinear _ _ _)).1.unop w : V) = (α.1.unop w : V)
        simp only [restrictLinearHom_mkRestrictLinear, unop_restrictModuleEndOp_apply,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, Submodule.coe_subtype]
    map_mul' := map_mul restrictLinearHom }

/-- Forward evaluation of `restrictLinearEquivOfEqTop`. -/
@[simp, grind =] theorem restrictLinearEquivOfEqTop_apply {W : Submodule K V} (hW : W = ⊤)
    (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) (f : restrictLinearSubsemigroup W S) :
    restrictLinearEquivOfEqTop hW S f = restrictLinearHom f := rfl

/-- When `W = ⊤`, `restrictLinearSubsemigroup (⊤ : Submodule K V) S` is multiplicatively
isomorphic to `S`. -/
noncomputable def restrictLinearTopMulEquiv
    (S : Subsemigroup (Module.End K (⊤ : Submodule K V))ᵐᵒᵖ) :
    restrictLinearSubsemigroup (⊤ : Submodule K V) S ≃* S :=
  restrictLinearEquivOfEqTop rfl S

/-- Forward evaluation of `restrictLinearTopMulEquiv`. -/
@[simp, grind =] theorem restrictLinearTopMulEquiv_apply
    (S : Subsemigroup (Module.End K (⊤ : Submodule K V))ᵐᵒᵖ)
    (f : restrictLinearSubsemigroup (⊤ : Submodule K V) S) :
    restrictLinearTopMulEquiv S f = restrictLinearHom f := rfl

end LinearSubsemigroupBasic

section AutSubgroupAndMonoid

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ` is a subgroup of `Aut(W)` if `1 ∈ S` and every
element of `S` admits a two-sided inverse in `S`. -/
def IsAutSubgroup {W : Type*} [AddCommGroup W] [Module K W]
    (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) : Prop :=
  (1 : (Module.End K W)ᵐᵒᵖ) ∈ S ∧ ∀ f ∈ S, ∃ g ∈ S, f * g = 1 ∧ g * f = 1

/-- Definitional unfolding of `IsAutSubgroup`. -/
lemma isAutSubgroup_def {W : Type*} [AddCommGroup W] [Module K W]
    (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) :
    IsAutSubgroup S =
      ((1 : (Module.End K W)ᵐᵒᵖ) ∈ S ∧ ∀ f ∈ S, ∃ g ∈ S, f * g = 1 ∧ g * f = 1) := rfl

/-- Simp characterization of `IsAutSubgroup`. -/
@[simp, grind =] theorem isAutSubgroup_iff {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} :
    IsAutSubgroup S ↔
      (1 : (Module.End K W)ᵐᵒᵖ) ∈ S ∧ ∀ f ∈ S, ∃ g ∈ S, f * g = 1 ∧ g * f = 1 := Iff.rfl

/-- Every element of a subgroup of `Aut(W)` is a unit in `(Module.End K W)ᵐᵒᵖ`. -/
theorem IsAutSubgroup.isUnit {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hS : IsAutSubgroup S) {f : (Module.End K W)ᵐᵒᵖ}
    (hf : f ∈ S) : IsUnit f := by
  obtain ⟨g, _, hfg, hgf⟩ := hS.2 f hf
  exact ⟨⟨f, g, hfg, hgf⟩, rfl⟩

/-- Every element of a subgroup of `Aut(W)` has bijective underlying linear map. -/
theorem IsAutSubgroup.bijective {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hS : IsAutSubgroup S) {f : (Module.End K W)ᵐᵒᵖ}
    (hf : f ∈ S) : Function.Bijective f.unop :=
  isUnit_moduleEndOp_iff_bijective.mp
    (by simpa only [MulOpposite.op_unop] using hS.isUnit hf)

/-- A subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ` satisfies `IsAutSubgroup S` iff it is the image of
a subgroup of `((Module.End K W)ᵐᵒᵖ)ˣ`. -/
theorem isAutSubgroup_iff_exists_units_subgroup {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} :
    IsAutSubgroup S ↔
      ∃ H : Subgroup ((Module.End K W)ᵐᵒᵖ)ˣ,
        (S : Set (Module.End K W)ᵐᵒᵖ) = Units.val '' (H : Set ((Module.End K W)ᵐᵒᵖ)ˣ) := by
  refine ⟨fun hS ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
  · refine ⟨{ carrier := {u : ((Module.End K W)ᵐᵒᵖ)ˣ | (u : (Module.End K W)ᵐᵒᵖ) ∈ S}
              mul_mem' := fun ha hb ↦ S.mul_mem ha hb
              one_mem' := hS.1
              inv_mem' := fun {u} hu ↦ ?_ }, ?_⟩
    · obtain ⟨g, hgS, hfg, _⟩ := hS.2 _ hu
      have heq : (↑u⁻¹ : (Module.End K W)ᵐᵒᵖ) = g := by
        calc (↑u⁻¹ : (Module.End K W)ᵐᵒᵖ) = ↑u⁻¹ * ((u : (Module.End K W)ᵐᵒᵖ) * g) := by
              rw [hfg, mul_one]
          _ = ((↑u⁻¹ : (Module.End K W)ᵐᵒᵖ) * u) * g := (mul_assoc _ _ _).symm
          _ = g := by rw [u.inv_mul, one_mul]
      exact show (↑u⁻¹ : (Module.End K W)ᵐᵒᵖ) ∈ S from heq ▸ hgS
    · ext f
      refine ⟨fun hf ↦ ?_, by rintro ⟨u, hu, rfl⟩; exact hu⟩
      obtain ⟨u, rfl⟩ := hS.isUnit hf
      exact ⟨u, hf, rfl⟩
  · refine ⟨?_, fun f hf ↦ ?_⟩
    · rw [← SetLike.mem_coe, hH]; exact ⟨1, H.one_mem, rfl⟩
    · rw [← SetLike.mem_coe, hH] at hf
      obtain ⟨u, huH, rfl⟩ := hf
      exact ⟨↑u⁻¹, by rw [← SetLike.mem_coe, hH]; exact ⟨u⁻¹, H.inv_mem huH, rfl⟩,
        u.mul_inv, u.inv_mul⟩

/-- A subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ` satisfies `IsAutSubgroup S` iff it is the opposite
image of a subgroup of linear automorphisms `W ≃ₗ[K] W`. -/
theorem isAutSubgroup_iff_exists_linearEquiv_subgroup {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} :
    IsAutSubgroup S ↔
      ∃ H : Subgroup (W ≃ₗ[K] W),
        (S : Set (Module.End K W)ᵐᵒᵖ) =
          (fun e : W ≃ₗ[K] W ↦ MulOpposite.op e.toLinearMap) '' (H : Set (W ≃ₗ[K] W)) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · refine ⟨{ carrier := {e : W ≃ₗ[K] W | MulOpposite.op e.toLinearMap ∈ S}
              mul_mem' := fun {e₁ e₂} he₁ he₂ ↦ show MulOpposite.op (e₁ * e₂).toLinearMap ∈ S by
                have hmul : MulOpposite.op (e₁ * e₂).toLinearMap =
                    MulOpposite.op e₂.toLinearMap * MulOpposite.op e₁.toLinearMap := rfl
                rw [hmul]
                exact S.mul_mem he₂ he₁
              one_mem' := hS.1
              inv_mem' := fun {e} he ↦ show MulOpposite.op e⁻¹.toLinearMap ∈ S by
                obtain ⟨g, hgS, hfg, _⟩ := hS.2 _ he
                have heq : g = MulOpposite.op e⁻¹.toLinearMap := by
                  have hinj : MulOpposite.op e⁻¹.toLinearMap *
                      MulOpposite.op e.toLinearMap = 1 :=
                    MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
                      change e (e.symm x) = x
                      exact e.apply_symm_apply x)
                  calc g = 1 * g := (one_mul g).symm
                    _ = (MulOpposite.op e⁻¹.toLinearMap * MulOpposite.op e.toLinearMap) * g := by
                      rw [hinj]
                    _ = MulOpposite.op e⁻¹.toLinearMap * (MulOpposite.op e.toLinearMap * g) :=
                      mul_assoc _ _ _
                    _ = MulOpposite.op e⁻¹.toLinearMap := by rw [hfg, mul_one]
                exact heq ▸ hgS }, ?_⟩
    ext f
    refine ⟨fun hf ↦ ?_, ?_⟩
    · have hbij : Function.Bijective f.unop := hS.bijective hf
      let e : W ≃ₗ[K] W := LinearEquiv.ofBijective f.unop hbij
      have he_eq : MulOpposite.op e.toLinearMap = f := MulOpposite.unop_injective rfl
      refine ⟨e, ?_, he_eq⟩
      change MulOpposite.op e.toLinearMap ∈ S
      exact he_eq ▸ hf
    · rintro ⟨e, he, rfl⟩
      exact he
  · rintro ⟨H, hH⟩
    refine ⟨?_, fun f hf ↦ ?_⟩
    · rw [← SetLike.mem_coe, hH]
      exact ⟨1, H.one_mem, rfl⟩
    · rw [← SetLike.mem_coe, hH] at hf
      obtain ⟨e, heH, rfl⟩ := hf
      refine ⟨MulOpposite.op e⁻¹.toLinearMap, ?_, ?_, ?_⟩
      · rw [← SetLike.mem_coe, hH]
        exact ⟨e⁻¹, H.inv_mem heH, rfl⟩
      · exact MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
          change e.symm (e x) = x; exact e.symm_apply_apply x)
      · exact MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
          change e (e.symm x) = x; exact e.apply_symm_apply x)

/-- On a `Subsingleton` module, every nonempty subsemigroup of `(Module.End K W)ᵐᵒᵖ` is a subgroup
of `Aut(W)`. -/
theorem isAutSubgroup_of_subsingleton {W : Type*} [AddCommGroup W] [Module K W]
    [Subsingleton W] {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (hS : (S : Set (Module.End K W)ᵐᵒᵖ).Nonempty) : IsAutSubgroup S := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hs1 : ∀ x : (Module.End K W)ᵐᵒᵖ, x = 1 := fun x ↦
    MulOpposite.unop_injective (LinearMap.ext fun w ↦ Subsingleton.elim _ _)
  refine ⟨hs1 s₀ ▸ hs₀, fun f hf ↦ ⟨1, hs1 s₀ ▸ hs₀, ?_, ?_⟩⟩ <;>
    exact MulOpposite.unop_injective (LinearMap.ext fun w ↦ Subsingleton.elim _ _)

/-- A nonempty subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ` satisfies `IsAutSubgroup S` iff `S` is
regular and every element of `S` is surjective. -/
theorem isAutSubgroup_iff_isRegular_and_forall_surjective {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hS : (S : Set (Module.End K W)ᵐᵒᵖ).Nonempty) :
    IsAutSubgroup S ↔ IsRegular S ∧ ∀ f ∈ S, Function.Surjective f.unop := by
  refine ⟨fun hAut ↦ ⟨fun f ↦ ?_, fun f hf ↦ (hAut.bijective hf).2⟩, ?_⟩
  · obtain ⟨g, hgS, hfg, _⟩ := hAut.2 f.1 f.2
    exact ⟨⟨g, hgS⟩, Subtype.ext (by change f.1 * g * f.1 = f.1; rw [hfg, one_mul])⟩
  · rintro ⟨hreg, hsurj⟩
    have hregSub : IsRegularSubsemigroup S := hreg
    have hunit : ∀ f ∈ S, IsUnit f := fun f hf ↦
      isUnit_of_mem_isRegularSubsemigroup_moduleEndOp_of_surjective hregSub hsurj hf
    have hinv : ∀ f ∈ S, ∃ g ∈ S, f * g = 1 ∧ g * f = 1 := fun f hf ↦ by
      obtain ⟨g, hgS, hfgf⟩ := isRegularSubsemigroup_iff.mp hregSub f hf
      obtain ⟨u, rfl⟩ := hunit f hf
      have h1 : g * (u : (Module.End K W)ᵐᵒᵖ) = 1 :=
        u.isUnit.mul_left_cancel (by rw [← mul_assoc, hfgf, mul_one])
      have h2 : (u : (Module.End K W)ᵐᵒᵖ) * g = 1 := by
        have hg_eq : g = (↑u⁻¹ : (Module.End K W)ᵐᵒᵖ) :=
          u.isUnit.mul_right_cancel (by rw [h1, Units.inv_mul])
        rw [hg_eq, Units.mul_inv]
      exact ⟨g, hgS, h2, h1⟩
    obtain ⟨f₀, hf₀⟩ := hS
    obtain ⟨g₀, hg₀, hfg₀, _⟩ := hinv f₀ hf₀
    exact ⟨hfg₀ ▸ S.mul_mem hf₀ hg₀, hinv⟩

/-- Promotes a subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ` containing `1` to a submonoid. -/
def linearSubmonoidOfOneMem {W : Type*} [AddCommGroup W] [Module K W]
    (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) :
    Submonoid (Module.End K W)ᵐᵒᵖ where
  toSubsemigroup := S
  one_mem' := h1

lemma linearSubmonoidOfOneMem_def {W : Type*} [AddCommGroup W] [Module K W]
    (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) :
    (linearSubmonoidOfOneMem S h1 : Set (Module.End K W)ᵐᵒᵖ) = S := rfl

@[simp, grind =] theorem mem_linearSubmonoidOfOneMem_iff {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    {a : (Module.End K W)ᵐᵒᵖ} :
    a ∈ linearSubmonoidOfOneMem S h1 ↔ a ∈ S := Iff.rfl

/-- Any `IsAutSubgroup` subsemigroup yields a unit-regular submonoid. -/
theorem IsAutSubgroup.isUnitRegular {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hS : IsAutSubgroup S) :
    IsUnitRegular (linearSubmonoidOfOneMem S hS.1) := fun a ↦ by
  obtain ⟨g, hgS, hag, hga⟩ := hS.2 a.1 a.2
  exact ⟨⟨⟨g, hgS⟩, a, Subtype.ext hga, Subtype.ext hag⟩,
    Subtype.ext (by change a.1 * g * a.1 = a.1; rw [hag, one_mul])⟩

/-- When `(1 : (Module.End K W)ᵐᵒᵖ) ∈ S`, `restrictLinearSubsemigroup W S` forms a submonoid of
`(Module.End K V)ᵐᵒᵖ`. -/
def restrictLinearSubmonoid (W : Submodule K V) (S : Subsemigroup (Module.End K W)ᵐᵒᵖ)
    (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) : Submonoid (Module.End K V)ᵐᵒᵖ where
  toSubsemigroup := restrictLinearSubsemigroup W S
  one_mem' := one_mem_restrictLinearSubsemigroup_iff.mpr h1

lemma restrictLinearSubmonoid_def (W : Submodule K V) (S : Subsemigroup (Module.End K W)ᵐᵒᵖ)
    (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) :
    (restrictLinearSubmonoid W S h1 : Set (Module.End K V)ᵐᵒᵖ) =
      restrictLinearSubsemigroup W S := rfl

@[simp, grind =] theorem mem_restrictLinearSubmonoid_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    {f : (Module.End K V)ᵐᵒᵖ} :
    f ∈ restrictLinearSubmonoid W S h1 ↔ f ∈ restrictLinearSubsemigroup W S := Iff.rfl

/-- The canonical restriction monoid epimorphism from `restrictLinearSubmonoid W S h1` to
`linearSubmonoidOfOneMem S h1`. -/
def restrictLinearMonoidHom {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) :
    restrictLinearSubmonoid W S h1 →* linearSubmonoidOfOneMem S h1 where
  toFun f := ⟨(restrictLinearHom ⟨f.1, f.2⟩).1, (restrictLinearHom ⟨f.1, f.2⟩).2⟩
  map_one' := Subtype.ext (restrictLinearHom_one (one_mem_restrictLinearSubsemigroup_iff.mpr h1))
  map_mul' f g :=
    Subtype.ext (congrArg Subtype.val (map_mul restrictLinearHom ⟨f.1, f.2⟩ ⟨g.1, g.2⟩))

lemma restrictLinearMonoidHom_def {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) (f : restrictLinearSubmonoid W S h1) :
    restrictLinearMonoidHom h1 f =
      ⟨(restrictLinearHom ⟨f.1, f.2⟩).1, (restrictLinearHom ⟨f.1, f.2⟩).2⟩ := rfl

@[simp, grind =] theorem coe_unop_restrictLinearMonoidHom_apply {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    (f : restrictLinearSubmonoid W S h1) (w : W) :
    ((restrictLinearMonoidHom h1 f : linearSubmonoidOfOneMem S h1).1.unop w : V) =
      f.1.unop w := rfl

/-- The monoid restriction homomorphism `restrictLinearMonoidHom` is surjective. -/
theorem restrictLinearMonoidHom_surjective {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) :
    Function.Surjective (restrictLinearMonoidHom (W := W) h1) := fun α ↦ by
  obtain ⟨f, hf⟩ := restrictLinearHom_surjective (W := W) (S := S) ⟨α.1, α.2⟩
  exact ⟨⟨f.1, f.2⟩, Subtype.ext (congrArg Subtype.val hf)⟩

/-- When `W = ⊤`, `restrictLinearMonoidHom h1` upgrades to a multiplicative equivalence
`restrictLinearSubmonoid W S h1 ≃* linearSubmonoidOfOneMem S h1`. -/
noncomputable def restrictLinearSubmonoidEquivOfEqTop {W : Submodule K V} (hW : W = ⊤)
    (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) :
    restrictLinearSubmonoid W S h1 ≃* linearSubmonoidOfOneMem S h1 :=
  let e := restrictLinearEquivOfEqTop hW S
  { toFun := restrictLinearMonoidHom h1
    invFun := fun α ↦ ⟨(e.symm ⟨α.1, α.2⟩).1, (e.symm ⟨α.1, α.2⟩).2⟩
    left_inv := fun f ↦ Subtype.ext (congrArg Subtype.val (e.left_inv ⟨f.1, f.2⟩))
    right_inv := fun α ↦ Subtype.ext (congrArg Subtype.val (e.right_inv ⟨α.1, α.2⟩))
    map_mul' := map_mul (restrictLinearMonoidHom h1) }

/-- Forward evaluation of `restrictLinearSubmonoidEquivOfEqTop`. -/
@[simp, grind =] theorem restrictLinearSubmonoidEquivOfEqTop_apply {W : Submodule K V}
    (hW : W = ⊤) (S : Subsemigroup (Module.End K W)ᵐᵒᵖ) (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    (f : restrictLinearSubmonoid W S h1) :
    restrictLinearSubmonoidEquivOfEqTop hW S h1 f = restrictLinearMonoidHom h1 f := rfl

/-- When `W = ⊤`, `restrictLinearSubmonoid (⊤ : Submodule K V) S h1` is multiplicatively
isomorphic to `linearSubmonoidOfOneMem S h1`. -/
noncomputable def restrictLinearSubmonoidTopMulEquiv
    (S : Subsemigroup (Module.End K (⊤ : Submodule K V))ᵐᵒᵖ)
    (h1 : (1 : (Module.End K (⊤ : Submodule K V))ᵐᵒᵖ) ∈ S) :
    restrictLinearSubmonoid (⊤ : Submodule K V) S h1 ≃* linearSubmonoidOfOneMem S h1 :=
  restrictLinearSubmonoidEquivOfEqTop rfl S h1

/-- Forward evaluation of `restrictLinearSubmonoidTopMulEquiv`. -/
@[simp, grind =] theorem restrictLinearSubmonoidTopMulEquiv_apply
    (S : Subsemigroup (Module.End K (⊤ : Submodule K V))ᵐᵒᵖ)
    (h1 : (1 : (Module.End K (⊤ : Submodule K V))ᵐᵒᵖ) ∈ S)
    (f : restrictLinearSubmonoid (⊤ : Submodule K V) S h1) :
    restrictLinearSubmonoidTopMulEquiv S h1 f = restrictLinearMonoidHom h1 f := rfl

end AutSubgroupAndMonoid

section SharedLinearExamples

/-- The subsemigroup of `(Module.End K W)ᵐᵒᵖ` consisting of all automorphisms of `W`. -/
def autSubsemigroup (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    Subsemigroup (Module.End K W)ᵐᵒᵖ :=
  (IsUnit.submonoid (Module.End K W)ᵐᵒᵖ).toSubsemigroup

lemma autSubsemigroup_def (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    (autSubsemigroup K W : Set (Module.End K W)ᵐᵒᵖ) =
      (IsUnit.submonoid (Module.End K W)ᵐᵒᵖ : Set (Module.End K W)ᵐᵒᵖ) := rfl

@[simp, grind =] theorem mem_autSubsemigroup_iff {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {f : (Module.End K W)ᵐᵒᵖ} :
    f ∈ autSubsemigroup K W ↔ IsUnit f := Iff.rfl

/-- The identity `1` belongs to `autSubsemigroup K W`. -/
theorem one_mem_autSubsemigroup {K W : Type*} [Field K] [AddCommGroup W] [Module K W] :
    (1 : (Module.End K W)ᵐᵒᵖ) ∈ autSubsemigroup K W := isUnit_one

/-- `autSubsemigroup K W` is a subgroup of `Aut(W)`. -/
theorem isAutSubgroup_autSubsemigroup {K W : Type*} [Field K] [AddCommGroup W] [Module K W] :
    IsAutSubgroup (autSubsemigroup K W) :=
  ⟨one_mem_autSubsemigroup, fun _ ⟨u, h⟩ ↦
    h ▸ ⟨(↑u⁻¹ : (Module.End K W)ᵐᵒᵖ), u⁻¹.isUnit, u.mul_inv, u.inv_mul⟩⟩

/-- Proper 2-dimensional plane `{v | v 2 = 0}` inside `Fin 3 → ℝ`. -/
def fin3Plane : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v : Fin 3 → ℝ | v 2 = 0}
  add_mem' {a b} ha hb := by
    change a 2 + b 2 = 0; rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {v} hv := by change c * v 2 = 0; rw [Set.mem_ofPred_eq.mp hv, mul_zero]

lemma fin3Plane_def : (fin3Plane : Set (Fin 3 → ℝ)) = {v : Fin 3 → ℝ | v 2 = 0} := rfl

@[simp, grind =] theorem mem_fin3Plane_iff {v : Fin 3 → ℝ} :
    v ∈ fin3Plane ↔ v 2 = 0 := Iff.rfl

/-- `fin3Plane` is a nontrivial proper subspace of `Fin 3 → ℝ`. -/
theorem fin3Plane_ne_bot_and_ne_top : fin3Plane ≠ ⊥ ∧ fin3Plane ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0) ∈ fin3Plane := by
      simp only [mem_fin3Plane_iff, Fin.reduceEq, ↓reduceIte]
    rw [hbot, Submodule.mem_bot] at hmem
    simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun hmem 0
  · have hmem : (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0) ∈ fin3Plane :=
      htop ▸ Submodule.mem_top
    rw [mem_fin3Plane_iff] at hmem; simp only [↓reduceIte, one_ne_zero] at hmem

/-- `autSubsemigroup ℝ fin3Plane` is nontrivial. -/
theorem nontrivial_autSubsemigroup_fin3Plane :
    Nontrivial (autSubsemigroup ℝ fin3Plane) := by
  have hneg : IsUnit (MulOpposite.op (-LinearMap.id : Module.End ℝ fin3Plane)) :=
    isUnit_moduleEndOp_iff_bijective.mpr ⟨fun _ _ h ↦ neg_inj.mp h, fun a ↦ ⟨-a, neg_neg a⟩⟩
  refine ⟨⟨1, one_mem_autSubsemigroup⟩, ⟨MulOpposite.op (-LinearMap.id), hneg⟩, fun h ↦ ?_⟩
  let e₀ : fin3Plane := ⟨fun i : Fin 3 ↦ if i = 0 then 1 else 0, by
    simp only [mem_fin3Plane_iff, Fin.reduceEq, ↓reduceIte]⟩
  have hval := congrArg (fun γ : autSubsemigroup ℝ fin3Plane ↦ (γ.1.unop e₀ : Fin 3 → ℝ) 0) h
  change (1 : ℝ) = -1 at hval; linarith

end SharedLinearExamples

end Papers.arxiv_2303_03861
