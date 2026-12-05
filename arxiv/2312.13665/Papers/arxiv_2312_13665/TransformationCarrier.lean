module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Brookes, Victoria Gould, Nik
   Ruskuc, "Coherency properties for monoids of transformations and partitions",
   arXiv:2312.13665, https://arxiv.org/abs/2312.13665, DOI: https://doi.org/10.1112/mtk.70005.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import Mathlib.Data.PFun
public import Papers.arxiv_2312_13665.Preliminaries

/-!
# Transformation Monoid Carriers and Regularity / Green's Preorders

Formalizes Subsection 2.9 of Brookes, Gould, and Ruškuc (arXiv:2312.13665):
the partial transformation monoid `PartialTransformation X` ($\mathcal{PT}_X$) built on Mathlib's
`PFun X X` with diagram-order composition, domain/image/kernel parameters, regularity, Green's
preorders $\le_{\mathcal{R}}$ and $\le_{\mathcal{L}}$, and canonical monoid embeddings relating
$\mathcal{I}_X$ (`InverseSemigroup.PartialPerm X`), $\mathcal{PT}_X$, and $\mathcal{T}_X$
(`(Function.End X)ᵐᵒᵖ`).

## Main declarations

- `PartialTransformation`, `PartialTransformation.ext_mem_iff`, `PartialTransformation.dom`,
  `PartialTransformation.im`, `PartialTransformation.extKerSetoid`,
  `PartialTransformation.isRegular`, `PartialTransformation.greenRLE_iff`,
  `PartialTransformation.greenLLE_iff`.
- `partialPerm_one_eq_partialId`, `partialPerm_one_apply`, `partialPerm_greenRLE_iff`,
  `partialPerm_greenLLE_iff`, `partialPermToPartialTransformationHom`,
  `partialPermToPartialTransformationHom_injective`.
- `endOpToPartialTransformationHom`, `endOpToPartialTransformationHom_injective`,
  `partialTransformationToEndOpHom`, `partialTransformationToEndOpHom_injective`.

## Source correspondence

- `main.tex`:
  - Subsection `\label{ss:tran}` (lines 591–615) and embedding chain in `\label{thm:coh}`
    (lines 995–999).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13665

open InverseSemigroup Semigroup

/-! ### 1. The Partial Transformation Monoid $\mathcal{PT}_X$ -/

/-- The partial transformation monoid $\mathcal{PT}_X$ on a type `X`, wrapping Mathlib's partial
functions `X →. X` under diagram-order composition `(f * g).toPFun = g.toPFun.comp f.toPFun`. -/
@[ext] structure PartialTransformation (X : Type*) where
  /-- The underlying Mathlib partial function `X →. X`. -/
  toPFun : X →. X

namespace PartialTransformation

section Basic

variable {X : Type*}

/-- Definitional constructor projection for `PartialTransformation X`. -/
lemma mk_toPFun (f : X →. X) : (⟨f⟩ : PartialTransformation X).toPFun = f := rfl

/-- Graph extensionality for partial transformations. -/
theorem ext_mem_iff {f g : PartialTransformation X}
    (h : ∀ x y : X, y ∈ f.toPFun x ↔ y ∈ g.toPFun x) : f = g :=
  PartialTransformation.ext (PFun.ext h)

instance instOne : One (PartialTransformation X) where
  one := ⟨PFun.id X⟩

@[simp, grind =] lemma toPFun_one : (1 : PartialTransformation X).toPFun = PFun.id X := rfl

instance instMul : Mul (PartialTransformation X) where
  mul f g := ⟨g.toPFun.comp f.toPFun⟩

@[simp, grind =] lemma toPFun_mul (f g : PartialTransformation X) :
    (f * g).toPFun = g.toPFun.comp f.toPFun := rfl

instance instMonoid : Monoid (PartialTransformation X) where
  mul_assoc f g h := PartialTransformation.ext (PFun.comp_assoc h.toPFun g.toPFun f.toPFun).symm
  one_mul f := PartialTransformation.ext (PFun.comp_id f.toPFun)
  mul_one f := PartialTransformation.ext (PFun.id_comp f.toPFun)

/-- Membership in `(f * g).toPFun x` in diagram order. -/
theorem mem_toPFun_mul {f g : PartialTransformation X} {x z : X} :
    z ∈ (f * g).toPFun x ↔ ∃ y : X, y ∈ f.toPFun x ∧ z ∈ g.toPFun y :=
  Part.mem_bind_iff

/-- Domain `dom α` of a partial transformation. -/
def dom (f : PartialTransformation X) : Set X := f.toPFun.Dom

lemma dom_def (f : PartialTransformation X) : f.dom = f.toPFun.Dom := rfl

@[simp, grind =] theorem mem_dom_iff {f : PartialTransformation X} {x : X} :
    x ∈ f.dom ↔ ∃ y : X, y ∈ f.toPFun x := PFun.mem_dom f.toPFun x

@[simp] theorem dom_one (X : Type*) : (1 : PartialTransformation X).dom = Set.univ := rfl

/-- Image `im α` of a partial transformation. -/
def im (f : PartialTransformation X) : Set X := f.toPFun.ran

lemma im_def (f : PartialTransformation X) : f.im = f.toPFun.ran := rfl

@[simp, grind =] theorem mem_im_iff {f : PartialTransformation X} {y : X} :
    y ∈ f.im ↔ ∃ x : X, y ∈ f.toPFun x := Iff.rfl

@[simp] theorem im_one (X : Type*) : (1 : PartialTransformation X).im = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ ⟨x, Part.mem_some x⟩

/-- Extended kernel equivalence relation $\overline{\ker}\alpha$ on `X`, relating `x` and `y` iff
`α.toPFun x = α.toPFun y` (either both undefined or both defined with equal images). -/
def extKerSetoid (f : PartialTransformation X) : Setoid X := Setoid.ker f.toPFun

lemma extKerSetoid_def (f : PartialTransformation X) :
    f.extKerSetoid = Setoid.ker f.toPFun := rfl

theorem extKerSetoid_rel_iff {f : PartialTransformation X} {x y : X} :
    f.extKerSetoid x y ↔ f.toPFun x = f.toPFun y := Iff.rfl

/-- Characterization of `f.extKerSetoid x y` in terms of domain membership and values. -/
theorem extKerSetoid_iff_dom_and_eq {f : PartialTransformation X} {x y : X} :
    f.extKerSetoid x y ↔
      (x ∈ f.dom ↔ y ∈ f.dom) ∧ ∀ z : X, z ∈ f.toPFun x ↔ z ∈ f.toPFun y := by
  rw [extKerSetoid_rel_iff]
  refine ⟨fun h ↦ ⟨by simp [dom, PFun.Dom, h], fun z ↦ by rw [h]⟩,
    fun ⟨_, hz⟩ ↦ Part.ext hz⟩

/-- Domain inclusion for products: `(f * g).dom ⊆ f.dom`. -/
theorem dom_mul_subset (f g : PartialTransformation X) : (f * g).dom ⊆ f.dom := by
  intro x hx
  rcases mem_dom_iff.mp hx with ⟨z, hz⟩
  rcases mem_toPFun_mul.mp hz with ⟨y, hy, _⟩
  exact mem_dom_iff.mpr ⟨y, hy⟩

/-- Image inclusion for products: `(f * g).im ⊆ g.im`. -/
theorem im_mul_subset (f g : PartialTransformation X) : (f * g).im ⊆ g.im := by
  intro z ⟨x, hx⟩
  rcases mem_toPFun_mul.mp hx with ⟨y, _, hyz⟩
  exact ⟨y, hyz⟩

/-- Extended kernel coarsening for products: `f.extKerSetoid ≤ (f * g).extKerSetoid`. -/
theorem extKerSetoid_le_mul (f g : PartialTransformation X) :
    f.extKerSetoid ≤ (f * g).extKerSetoid := by
  intro x y hxy
  change g.toPFun.comp f.toPFun x = g.toPFun.comp f.toPFun y
  simp only [PFun.comp_apply, show f.toPFun x = f.toPFun y from hxy]

/-- Every partial transformation monoid `PartialTransformation X` is von Neumann regular
(`\ref{ss:tran}`). -/
theorem isRegular (X : Type*) : Semigroup.IsRegular (PartialTransformation X) := by
  classical
  intro f
  let gPFun : X →. X := fun y ↦
    ⟨∃ x : X, y ∈ f.toPFun x, fun hy ↦ Classical.choose hy⟩
  refine ⟨⟨gPFun⟩, ext_mem_iff fun x z ↦ ?_⟩
  simp only [mem_toPFun_mul]
  constructor
  · rintro ⟨w, ⟨y, hy, hwy⟩, hzw⟩
    have hy' : ∃ x₀ : X, y ∈ f.toPFun x₀ := ⟨x, hy⟩
    have hwy_eq : w = Classical.choose hy' := Part.mem_unique hwy ⟨hy', rfl⟩
    have hchoose : y ∈ f.toPFun (Classical.choose hy') := Classical.choose_spec hy'
    rw [hwy_eq] at hzw
    have hzy : z = y := Part.mem_unique hzw hchoose
    rwa [hzy]
  · intro hxz
    have hz' : ∃ x₀ : X, z ∈ f.toPFun x₀ := ⟨x, hxz⟩
    exact ⟨Classical.choose hz', ⟨z, hxz, ⟨hz', rfl⟩⟩, Classical.choose_spec hz'⟩

/-- Characterization of Green's preorder `Semigroup.GreenLLE α β` in `PartialTransformation X`:
`α.im ⊆ β.im` (`\ref{ss:tran}`). -/
theorem greenLLE_iff {α β : PartialTransformation X} :
    Semigroup.GreenLLE α β ↔ α.im ⊆ β.im := by
  classical
  rw [Semigroup.greenLLE_monoid_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact im_mul_subset s β
  · intro him
    let sPFun : X →. X := fun x ↦
      ⟨x ∈ α.dom, fun hx ↦
        have hy : α.toPFun.fn x hx ∈ β.im := him ⟨x, Part.get_mem _⟩
        Classical.choose hy⟩
    refine ⟨⟨sPFun⟩, ext_mem_iff fun x z ↦ ?_⟩
    simp only [mem_toPFun_mul]
    constructor
    · rintro ⟨y, ⟨hx, rfl⟩, hzy⟩
      have hy : α.toPFun.fn x hx ∈ β.im := him ⟨x, Part.get_mem _⟩
      have hspec : α.toPFun.fn x hx ∈ β.toPFun (Classical.choose hy) := Classical.choose_spec hy
      have hzeq : z = α.toPFun.fn x hx := Part.mem_unique hzy hspec
      rw [hzeq]
      exact Part.get_mem _
    · intro hxz
      have hx : x ∈ α.dom := mem_dom_iff.mpr ⟨z, hxz⟩
      have hy : α.toPFun.fn x hx ∈ β.im := him ⟨x, Part.get_mem _⟩
      have hspec : α.toPFun.fn x hx ∈ β.toPFun (Classical.choose hy) := Classical.choose_spec hy
      have hzeq : z = α.toPFun.fn x hx := Part.mem_unique hxz (Part.get_mem _)
      refine ⟨Classical.choose hy, ⟨hx, rfl⟩, ?_⟩
      rwa [hzeq]

/-- Characterization of Green's preorder `Semigroup.GreenRLE α β` in `PartialTransformation X`:
`α.dom ⊆ β.dom ∧ β.extKerSetoid ≤ α.extKerSetoid` (`\ref{ss:tran}`). -/
theorem greenRLE_iff {α β : PartialTransformation X} :
    Semigroup.GreenRLE α β ↔ α.dom ⊆ β.dom ∧ β.extKerSetoid ≤ α.extKerSetoid := by
  classical
  rw [Semigroup.greenRLE_monoid_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨dom_mul_subset β s, extKerSetoid_le_mul β s⟩
  · rintro ⟨hdom, hker⟩
    let sPFun : X →. X := fun y ↦
      ⟨∃ x : X, y ∈ β.toPFun x ∧ x ∈ α.dom, fun hy ↦
        α.toPFun.fn (Classical.choose hy) (Classical.choose_spec hy).2⟩
    refine ⟨⟨sPFun⟩, ext_mem_iff fun x z ↦ ?_⟩
    simp only [mem_toPFun_mul]
    constructor
    · rintro ⟨y, hxy, ⟨hex, rfl⟩⟩
      obtain ⟨hyβ, _⟩ := Classical.choose_spec hex
      have hkeq : β.toPFun (Classical.choose hex) = β.toPFun x :=
        Part.ext fun w ↦ ⟨fun hw ↦ Part.mem_unique hw hyβ ▸ hxy,
          fun hw ↦ Part.mem_unique hw hxy ▸ hyβ⟩
      have hαeq : α.toPFun (Classical.choose hex) = α.toPFun x := hker hkeq
      rw [← hαeq]
      exact Part.get_mem _
    · intro hxz
      have hxα : x ∈ α.dom := mem_dom_iff.mpr ⟨z, hxz⟩
      obtain ⟨y, hxy⟩ := mem_dom_iff.mp (hdom hxα)
      have hex : ∃ x₀ : X, y ∈ β.toPFun x₀ ∧ x₀ ∈ α.dom := ⟨x, hxy, hxα⟩
      obtain ⟨hyβ, _⟩ := Classical.choose_spec hex
      have hkeq : β.toPFun (Classical.choose hex) = β.toPFun x :=
        Part.ext fun w ↦ ⟨fun hw ↦ Part.mem_unique hw hyβ ▸ hxy,
          fun hw ↦ Part.mem_unique hw hxy ▸ hyβ⟩
      have hαeq : α.toPFun (Classical.choose hex) = α.toPFun x := hker hkeq
      refine ⟨y, hxy, ⟨hex, ?_⟩⟩
      have hmem : z ∈ α.toPFun (Classical.choose hex) := by rwa [hαeq]
      exact Part.mem_unique (Part.get_mem (Classical.choose_spec hex).2) hmem

end Basic

end PartialTransformation

/-! ### 2. Green's Preorders on `PartialPerm X` and Canonical Embeddings -/

section Bridges

/-- The multiplicative identity of `InverseSemigroup.PartialPerm X` is `PartialPerm.partialId univ`.
-/
theorem partialPerm_one_eq_partialId (X : Type*) :
    (1 : PartialPerm X) = PartialPerm.partialId Set.univ := by
  apply PartialPerm.ext_mem_iff
  intro x y
  have h1 : (1 : PartialPerm X) * PartialPerm.partialId Set.univ = PartialPerm.partialId Set.univ :=
    one_mul _
  have hmul := congrArg (fun f : PartialPerm X ↦ y ∈ f.toPEquiv x) h1
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_univ, true_and] at hmul
  exact ⟨fun hy ↦ PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨Set.mem_univ x, hmul.mp ⟨y, hy, rfl⟩⟩,
    fun hxy ↦ let ⟨z, hxz, hzy⟩ := hmul.mpr (PartialPerm.mem_toPEquiv_partialId_iff.mp hxy).2;
      hzy ▸ hxz⟩

/-- Evaluation of `(1 : PartialPerm X).toPEquiv x`. -/
@[simp] theorem partialPerm_one_apply {X : Type*} (x : X) :
    (1 : PartialPerm X).toPEquiv x = some x := by
  rw [partialPerm_one_eq_partialId]
  exact PartialPerm.toPEquiv_partialId_eq_some_iff.mpr ⟨Set.mem_univ x, rfl⟩

/-- Domain of `1 : PartialPerm X` is `Set.univ`. -/
@[simp] theorem partialPerm_dom_one (X : Type*) : (1 : PartialPerm X).dom = Set.univ := by
  rw [partialPerm_one_eq_partialId, PartialPerm.dom_partialId]

/-- Range of `1 : PartialPerm X` is `Set.univ`. -/
@[simp] theorem partialPerm_ran_one (X : Type*) : (1 : PartialPerm X).ran = Set.univ := by
  rw [partialPerm_one_eq_partialId, PartialPerm.ran_partialId]

/-- Characterization of `Semigroup.GreenRLE α β` in `PartialPerm X`: `α.dom ⊆ β.dom`
(`\ref{ss:tran}`). -/
theorem partialPerm_greenRLE_iff {X : Type*} {α β : PartialPerm X} :
    Semigroup.GreenRLE α β ↔ α.dom ⊆ β.dom := by
  rw [inverseSemigroup_greenRLE_iff_idemLE,
    PartialPerm.mul_star_self_eq_partialId_dom, PartialPerm.mul_star_self_eq_partialId_dom,
    idemLE_iff]
  simp only [PartialPerm.partialId_mul_partialId, PartialPerm.partialId_inj, Set.inter_comm]
  exact ⟨fun ⟨h, _⟩ ↦ Set.inter_eq_left.mp h,
    fun h ↦ ⟨Set.inter_eq_left.mpr h, Set.inter_eq_left.mpr h⟩⟩

/-- Characterization of `Semigroup.GreenLLE α β` in `PartialPerm X`: `α.ran ⊆ β.ran`
(`\ref{ss:tran}`). -/
theorem partialPerm_greenLLE_iff {X : Type*} {α β : PartialPerm X} :
    Semigroup.GreenLLE α β ↔ α.ran ⊆ β.ran := by
  rw [Semigroup.greenLLE_monoid_iff]
  constructor
  · rintro ⟨s, rfl⟩ y hy
    rcases PartialPerm.mem_ran_iff.mp hy with ⟨x, hx⟩
    rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hx
    rcases hx with ⟨z, _, hyz⟩
    exact PartialPerm.mem_ran_iff.mpr ⟨z, hyz⟩
  · intro hran
    refine ⟨α * star β, PartialPerm.ext_mem_iff fun x y ↦ ?_⟩
    simp only [PartialPerm.toPEquiv_mul, PartialPerm.toPEquiv_star, PEquiv.mem_trans,
      PEquiv.mem_iff_mem]
    constructor
    · rintro ⟨w, ⟨z, hxz, hwz⟩, hyw⟩
      have hzy : z = y := Option.some.inj (hwz.symm.trans hyw)
      rwa [← hzy]
    · intro hxy
      rcases PartialPerm.mem_ran_iff.mp (hran (PartialPerm.mem_ran_iff.mpr ⟨x, hxy⟩)) with
        ⟨w, hxw⟩
      exact ⟨w, ⟨y, hxy, hxw⟩, hxw⟩

/-- Canonical injective monoid homomorphism embedding `PartialPerm X` ($\mathcal{I}_X$) into
`PartialTransformation X` ($\mathcal{PT}_X$). -/
def partialPermToPartialTransformationHom (X : Type*) :
    PartialPerm X →* PartialTransformation X where
  toFun f := ⟨fun x ↦ Part.ofOption (f.toPEquiv x)⟩
  map_one' := PartialTransformation.ext_mem_iff fun x y ↦ by
    simp only [PartialTransformation.toPFun_one, PFun.id_apply, Part.mem_some_iff,
      Part.mem_ofOption, partialPerm_one_apply, Option.mem_def, Option.some.injEq, eq_comm]
  map_mul' f g := PartialTransformation.ext_mem_iff fun x y ↦ by
    rw [PartialTransformation.mem_toPFun_mul]
    simp only [Part.mem_ofOption, PartialPerm.toPEquiv_mul, PEquiv.mem_trans]

/-- `partialPermToPartialTransformationHom X` is injective. -/
theorem partialPermToPartialTransformationHom_injective (X : Type*) :
    Function.Injective (partialPermToPartialTransformationHom X) := by
  intro f g hfg
  apply PartialPerm.ext_mem_iff
  intro x y
  have h := congrArg (fun p : PartialTransformation X ↦ y ∈ p.toPFun x) hfg
  simp only [partialPermToPartialTransformationHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Part.mem_ofOption] at h
  exact propext_iff.mp h

/-- Canonical injective monoid homomorphism embedding `(Function.End X)ᵐᵒᵖ` ($\mathcal{T}_X$) into
`PartialTransformation X` ($\mathcal{PT}_X$). -/
def endOpToPartialTransformationHom (X : Type*) :
    (Function.End X)ᵐᵒᵖ →* PartialTransformation X where
  toFun f := ⟨PFun.lift f.unop⟩
  map_one' := rfl
  map_mul' f g := PartialTransformation.ext_mem_iff fun x y ↦ by
    rw [PartialTransformation.mem_toPFun_mul]
    change y ∈ Part.some ((MulOpposite.unop g ∘ MulOpposite.unop f) x) ↔
      ∃ z : X, z ∈ Part.some (MulOpposite.unop f x) ∧ y ∈ Part.some (MulOpposite.unop g z)
    simp only [Part.mem_some_iff, Function.comp_apply, exists_eq_left]
    rfl

/-- `endOpToPartialTransformationHom X` is injective. -/
theorem endOpToPartialTransformationHom_injective (X : Type*) :
    Function.Injective (endOpToPartialTransformationHom X) := by
  intro f g hfg
  apply MulOpposite.unop_injective
  funext x
  have h := propext_iff.mp (congrArg (fun p : PartialTransformation X ↦ f.unop x ∈ p.toPFun x) hfg)
  change f.unop x ∈ Part.some (f.unop x) ↔ f.unop x ∈ Part.some (g.unop x) at h
  simp only [Part.mem_some_iff, true_iff] at h
  exact h

/-- One-point sink embedding `PartialTransformation X →* (Function.End (Option X))ᵐᵒᵖ` sending
undefined inputs and `none` to `none`. -/
noncomputable def partialTransformationToOptionEndOpHom (X : Type*) :
    PartialTransformation X →* (Function.End (Option X))ᵐᵒᵖ where
  toFun f := MulOpposite.op fun
    | none => none
    | some x =>
      have := Classical.decPred (· ∈ f.dom)
      if hx : x ∈ f.dom then some (f.toPFun.fn x hx) else none
  map_one' := by
    apply MulOpposite.unop_injective
    funext u
    cases u with
    | none => rfl
    | some x =>
      classical
      have hx : x ∈ (1 : PartialTransformation X).dom := Set.mem_univ x
      change (if hx' : x ∈ (1 : PartialTransformation X).dom then
        some ((1 : PartialTransformation X).toPFun.fn x hx') else none) = some x
      simp only [hx, ↓reduceDIte]
      rfl
  map_mul' f g := by
    apply MulOpposite.unop_injective
    funext u
    cases u with
    | none => rfl
    | some x =>
      classical
      change (if hfg : x ∈ (f * g).dom then some ((f * g).toPFun.fn x hfg) else none) =
        (match (if hf : x ∈ f.dom then some (f.toPFun.fn x hf) else none) with
        | none => none
        | some y => if hg : y ∈ g.dom then some (g.toPFun.fn y hg) else none)
      by_cases hfg : x ∈ (f * g).dom
      · rcases PartialTransformation.mem_dom_iff.mp hfg with ⟨z, hz⟩
        rcases PartialTransformation.mem_toPFun_mul.mp hz with ⟨y, hy, hzy⟩
        have hf : x ∈ f.dom := PartialTransformation.mem_dom_iff.mpr ⟨y, hy⟩
        have hfy : f.toPFun.fn x hf = y := Part.mem_unique (Part.get_mem _) hy
        have hg : y ∈ g.dom := PartialTransformation.mem_dom_iff.mpr ⟨z, hzy⟩
        have hgz : g.toPFun.fn y hg = z := Part.mem_unique (Part.get_mem _) hzy
        have hfgz : (f * g).toPFun.fn x hfg = z := Part.mem_unique (Part.get_mem _) hz
        simp only [hfg, hf, ↓reduceDIte, hfy, hg, hgz, hfgz]
      · simp only [hfg, ↓reduceDIte]
        by_cases hf : x ∈ f.dom
        · simp only [hf, ↓reduceDIte]
          have hng : f.toPFun.fn x hf ∉ g.dom := by
            intro hg
            apply hfg
            exact PartialTransformation.mem_dom_iff.mpr ⟨g.toPFun.fn (f.toPFun.fn x hf) hg,
              PartialTransformation.mem_toPFun_mul.mpr
                ⟨f.toPFun.fn x hf, Part.get_mem _, Part.get_mem _⟩⟩
          simp only [hng, ↓reduceDIte]
        · simp only [hf, ↓reduceDIte]

/-- `partialTransformationToOptionEndOpHom X` is injective. -/
theorem partialTransformationToOptionEndOpHom_injective (X : Type*) :
    Function.Injective (partialTransformationToOptionEndOpHom X) := by
  classical
  intro f g hfg
  apply PartialTransformation.ext_mem_iff
  intro x y
  have h := congrArg (fun φ : (Function.End (Option X))ᵐᵒᵖ ↦ φ.unop (some x) = some y) hfg
  have hmem : ∀ (p : PartialTransformation X),
      ((partialTransformationToOptionEndOpHom X p).unop (some x) = some y) ↔ y ∈ p.toPFun x := by
    intro p
    change (if hp : x ∈ p.dom then some (p.toPFun.fn x hp) else none) = some y ↔ y ∈ p.toPFun x
    by_cases hp : x ∈ p.dom
    · simp only [hp, ↓reduceDIte, Option.some.injEq]
      exact ⟨fun heq ↦ heq ▸ Part.get_mem _, fun hy ↦ Part.mem_unique (Part.get_mem _) hy⟩
    · simp only [hp, ↓reduceDIte, reduceCtorEq, false_iff]
      intro hy
      exact hp (PartialTransformation.mem_dom_iff.mpr ⟨y, hy⟩)
  simp only [hmem f, hmem g] at h
  exact propext_iff.mp h

/-- Conjugation isomorphism `(Function.End α)ᵐᵒᵖ ≃* (Function.End β)ᵐᵒᵖ` induced by `e : α ≃ β`. -/
def endOpMulEquivOfEquiv {α β : Type*} (e : α ≃ β) :
    (Function.End α)ᵐᵒᵖ ≃* (Function.End β)ᵐᵒᵖ where
  toFun f := MulOpposite.op (fun b ↦ e (f.unop (e.symm b)))
  invFun g := MulOpposite.op (fun a ↦ e.symm (g.unop (e a)))
  left_inv f := MulOpposite.unop_injective (funext fun a ↦ by
    change e.symm (e (f.unop (e.symm (e a)))) = f.unop a
    simp)
  right_inv g := MulOpposite.unop_injective (funext fun b ↦ by
    change e (e.symm (g.unop (e (e.symm b)))) = g.unop b
    simp)
  map_mul' f g := MulOpposite.unop_injective (funext fun b ↦ by
    change e (g.unop (f.unop (e.symm b))) = e (g.unop (e.symm (e (f.unop (e.symm b)))))
    simp)

/-- Hilbert-hotel bijection `Option X ≃ X` for any infinite type `X`. -/
noncomputable def optionEquivOfInfinite (X : Type*) [Infinite X] : Option X ≃ X := by
  classical
  let emb : ℕ ↪ X := Infinite.natEmbedding X
  refine
    { toFun := fun
        | none => emb 0
        | some x => if hx : x ∈ Set.range emb then emb (Classical.choose hx + 1) else x
      invFun := fun y ↦
        if hy : y ∈ Set.range emb then
          match Classical.choose hy with
          | 0 => none
          | n + 1 => some (emb n)
        else some y
      left_inv := fun u ↦ ?_
      right_inv := fun y ↦ ?_ }
  · cases u with
    | none =>
      have h0 : emb 0 ∈ Set.range emb := ⟨0, rfl⟩
      have hc0 : Classical.choose h0 = 0 := emb.injective (Classical.choose_spec h0)
      change (if h : emb 0 ∈ Set.range emb then
        match Classical.choose h with | 0 => none | n + 1 => some (emb n)
        else some (emb 0)) = none
      simp only [h0, ↓reduceDIte, hc0]
    | some x =>
      by_cases hx : x ∈ Set.range emb
      · have hy : emb (Classical.choose hx + 1) ∈ Set.range emb := ⟨Classical.choose hx + 1, rfl⟩
        have hcy : Classical.choose hy = Classical.choose hx + 1 :=
          emb.injective (Classical.choose_spec hy)
        change (if hy' : (if hx' : x ∈ Set.range emb then emb (Classical.choose hx' + 1) else x) ∈
            Set.range emb then
          match Classical.choose hy' with | 0 => none | n + 1 => some (emb n)
          else some _) = some x
        simp only [hx, ↓reduceDIte, hy, hcy, Classical.choose_spec hx]
      · change (if hy' : (if hx' : x ∈ Set.range emb then emb (Classical.choose hx' + 1) else x) ∈
            Set.range emb then
          match Classical.choose hy' with | 0 => none | n + 1 => some (emb n)
          else some _) = some x
        simp only [hx, ↓reduceDIte]
  · by_cases hy : y ∈ Set.range emb
    · cases hc : Classical.choose hy with
      | zero =>
        have hy0 : emb 0 = y := hc ▸ Classical.choose_spec hy
        change (match (if hy' : y ∈ Set.range emb then
          match Classical.choose hy' with | 0 => none | n + 1 => some (emb n)
          else some y) with
          | none => emb 0
          | some x => if hx : x ∈ Set.range emb then emb (Classical.choose hx + 1) else x) = y
        simp only [hy, ↓reduceDIte, hc, hy0]
      | succ n =>
        have hyn : emb (n + 1) = y := hc ▸ Classical.choose_spec hy
        have hmem : emb n ∈ Set.range emb := ⟨n, rfl⟩
        have hcn : Classical.choose hmem = n := emb.injective (Classical.choose_spec hmem)
        change (match (if hy' : y ∈ Set.range emb then
          match Classical.choose hy' with | 0 => none | n + 1 => some (emb n)
          else some y) with
          | none => emb 0
          | some x => if hx : x ∈ Set.range emb then emb (Classical.choose hx + 1) else x) = y
        simp only [hy, ↓reduceDIte, hc, hmem, hcn, hyn]
    · change (match (if hy' : y ∈ Set.range emb then
        match Classical.choose hy' with | 0 => none | n + 1 => some (emb n)
        else some y) with
        | none => emb 0
        | some x => if hx : x ∈ Set.range emb then emb (Classical.choose hx + 1) else x) = y
      simp only [hy, ↓reduceDIte]

/-- When `X` is infinite, `PartialTransformation X` ($\mathcal{PT}_X$) embeds into
`(Function.End X)ᵐᵒᵖ` ($\mathcal{T}_X$) via `Option X ≃ X`. -/
noncomputable def partialTransformationToEndOpHom (X : Type*) [Infinite X] :
    PartialTransformation X →* (Function.End X)ᵐᵒᵖ :=
  (endOpMulEquivOfEquiv (optionEquivOfInfinite X)).toMonoidHom.comp
    (partialTransformationToOptionEndOpHom X)

/-- `partialTransformationToEndOpHom X` is injective for infinite `X`. -/
theorem partialTransformationToEndOpHom_injective (X : Type*) [Infinite X] :
    Function.Injective (partialTransformationToEndOpHom X) :=
  ((endOpMulEquivOfEquiv (optionEquivOfInfinite X)).injective).comp
    (partialTransformationToOptionEndOpHom_injective X)

end Bridges

end Papers.arxiv_2312_13665
