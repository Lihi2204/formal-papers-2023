module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.BaseTopology
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Continuous, Pointwise Continuous, and Uniformly Continuous Functions Between `csb`-Spaces

Formalization of Definition `\label{def: csbpcont}` and the subcategory hierarchy (Section 10, lines
4014–4089) of Iosif Petrakis, "Topologies of open complemented subsets" (`arXiv:2312.17095v1`),
under standard Lean axioms:

* Point-neighborhood and image-neighborhood base collections `ℬ(x)` (`CSBase.baseAt`), `ℬ(A)`
  (`CSBase.baseOn`), and `𝒞(f(X))` (`CSBase.baseRange`).
* Bundled `csb`-continuous functions `(f, op_f)` (`CSBContFun`), their action on disjoint-union
  modulus pairs `⋃_{H ∈ 𝒯_𝒞} Mod(H)` (`CSBContFun.pullbackPair`, `CSBContFun.equivFiberedMap`),
  identity, composition, Bishop inequality structure inherited from `𝔽(X, Y)`, and forgetful map to
  `cs`-continuous functions (`CSBContFun.isCSContinuous`, `CSBContFun.toCSContFun`).
* Pointwise `csb`-continuous functions `(f, op_f, ω_f)` (`IsCSBPointwiseContMod`,
  `CSBPointwiseContFun`, `CSBPointwiseContFun.ofMod`) and uniformly `csb`-continuous functions
  `(f, op_f, Ω_f)` (`IsCSBUniformContMod`, `CSBUniformContFun`, `CSBUniformContFun.ofMod`), together
  with identity and composite moduli `ω_{g ∘ f, x} = ω_{f, x} ∘ ω_{g, f(x)}` and
  `Ω_{g ∘ f} = Ω_f ∘ Ω_g`.
* The categories `(csbTop, csbCont)` (`CSBSpace.instCategory`), `(csbTop, csbPointCont)`
  (`CSBPointContCat`), and `(csbTop, csbUnifCont)` (`CSBUnifContCat`), together with the chain of
  faithful forgetful functors
  `(csbTop, csbUnifCont) ⥤ (csbTop, csbPointCont) ⥤ (csbTop, csbCont) ⥤ (csTop, csCont)`.

## Main declarations

* `Papers.«arxiv-2312.17095».CSBase.baseAt`, `Papers.«arxiv-2312.17095».CSBase.baseOn`,
  `Papers.«arxiv-2312.17095».CSBase.baseRange`.
* `Papers.«arxiv-2312.17095».CSBContFun`, `Papers.«arxiv-2312.17095».CSBContFun.pullbackPair`,
  `Papers.«arxiv-2312.17095».CSBContFun.equivFiberedMap`,
  `Papers.«arxiv-2312.17095».CSBContFun.id`, `Papers.«arxiv-2312.17095».CSBContFun.comp`,
  `Papers.«arxiv-2312.17095».CSBContFun.isCSContinuous`.
* `Papers.«arxiv-2312.17095».IsCSBPointwiseContMod`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.ofMod`,
  `Papers.«arxiv-2312.17095».IsCSBUniformContMod`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.ofMod`.
* `Papers.«arxiv-2312.17095».CSBSpace.instCategory`,
  `Papers.«arxiv-2312.17095».CSBPointContCat`, `Papers.«arxiv-2312.17095».CSBUnifContCat`,
  `Papers.«arxiv-2312.17095».CSBUnifContCat.toPointContFunctor`,
  `Papers.«arxiv-2312.17095».CSBPointContCat.toCSBSpaceFunctor`,
  `Papers.«arxiv-2312.17095».CSBSpace.toCSSpaceFunctor`,
  `Papers.«arxiv-2312.17095».CSBSpace.toSetExtIneqFunctor`.

## Source correspondence

* `main.tex`, Section 10 (`\label{sec: csbcont}`, lines 4014–4089):
  Definition `\label{def: csbpcont}` (lines 4022–4084) and the subcategory hierarchy (lines
  4087–4089).
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open CategoryTheory
open scoped Papers.arxiv_2312_17095

universe u v w

/-! ### Complemented preimage helpers and base neighborhood collections -/

/-- Complemented preimage along `SetoidFun.id X` is the identity on `CompSubset X`. -/
@[simp, grind =] theorem CompSubset.preimage_id {X : Type u} [Ineq X] (H : CompSubset X) :
    CompSubset.preimage (SetoidFun.id X) (SetoidFun.isStronglyExtensional_id X) H = H := by
  ext x <;> simp

/-- Pointwise equivalent strongly extensional maps induce equal complemented preimages. -/
theorem CompSubset.preimage_congr {X : Type u} {Y : Type v} [Ineq X] [Ineq Y]
    {f g : SetoidFun X Y} {hf : f.IsStronglyExtensional} {hg : g.IsStronglyExtensional}
    (hfg : f ≈ g) (H : CompSubset Y) :
    CompSubset.preimage f hf H = CompSubset.preimage g hg H := by
  apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x
  · exact ⟨fun hx ↦ ExtSubset.mem_preimage_iff.mpr
        (H.pos.isExt (hfg x) (ExtSubset.mem_preimage_iff.mp hx)),
      fun hx ↦ ExtSubset.mem_preimage_iff.mpr
        (H.pos.isExt (Setoid.symm (hfg x)) (ExtSubset.mem_preimage_iff.mp hx))⟩
  · exact ⟨fun hx ↦ ExtSubset.mem_preimage_iff.mpr
        (H.neg.isExt (hfg x) (ExtSubset.mem_preimage_iff.mp hx)),
      fun hx ↦ ExtSubset.mem_preimage_iff.mpr
        (H.neg.isExt (Setoid.symm (hfg x)) (ExtSubset.mem_preimage_iff.mp hx))⟩

namespace CSBase

section BaseNeighborhoods

variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- Point-neighborhood base collection `ℬ(x) := {B ∈ ℬ | x ∈ B¹}`. -/
def baseAt (ℬ : CSBase X) (x : X) : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun B ↦ B ∈ ℬ.carrier ∧ x ∈ B.pos

theorem baseAt_def (ℬ : CSBase X) (x : X) (B : CompSubset X) :
    B ∈ ℬ.baseAt x ↔ B ∈ ℬ.carrier ∧ x ∈ B.pos := by rfl

@[simp, grind =] theorem mem_baseAt_iff {ℬ : CSBase X} {x : X} {B : CompSubset X} :
    B ∈ ℬ.baseAt x ↔ B ∈ ℬ.carrier ∧ x ∈ B.pos := by rfl

/-- Inclusion `ℬ(x) ≤ ℬ` for every `x : X`. -/
theorem baseAt_le_carrier (ℬ : CSBase X) (x : X) : ℬ.baseAt x ≤ ℬ.carrier :=
  fun _ h ↦ (mem_baseAt_iff.mp h).1

/-- Equivalence of points `x ≈ x'` induces equality `ℬ(x) = ℬ(x')`. -/
theorem baseAt_congr (ℬ : CSBase X) {x x' : X} (h : x ≈ x') : ℬ.baseAt x = ℬ.baseAt x' :=
  ExtSubset.ext fun B ↦ by
    simp only [mem_baseAt_iff]
    exact ⟨fun ⟨hB, hx⟩ ↦ ⟨hB, B.pos.isExt h hx⟩,
      fun ⟨hB, hx'⟩ ↦ ⟨hB, B.pos.isExt (Setoid.symm h) hx'⟩⟩

/-- Every `β_X(x)` belongs to `ℬ(x)`. -/
theorem βX_mem_baseAt (ℬ : CSBase X) (x : X) : (ℬ.βX x).1 ∈ ℬ.baseAt x :=
  mem_baseAt_iff.mpr ⟨ℬ.βX_mem x, ℬ.mem_pos_βX x⟩

/-- Underlying element of `↥ℬ.carrier` forgotten from `B : ↥(ℬ.baseAt x)`. -/
def baseAtToCarrier {ℬ : CSBase X} {x : X} (B : ↥(ℬ.baseAt x)) : ↥ℬ.carrier :=
  ⟨B.1, (mem_baseAt_iff.mp B.2).1⟩

@[simp, grind =] theorem val_baseAtToCarrier {ℬ : CSBase X} {x : X} (B : ↥(ℬ.baseAt x)) :
    (baseAtToCarrier B).1 = B.1 := by rfl

/-- Membership `x ∈ B¹` extracted from `B : ↥(ℬ.baseAt x)`. -/
theorem mem_pos_of_baseAt {ℬ : CSBase X} {x : X} (B : ↥(ℬ.baseAt x)) : x ∈ B.1.pos :=
  (mem_baseAt_iff.mp B.2).2

/-- Transport an element of `↥(ℬ.baseAt x)` along `x ≈ x'`. -/
def baseAtCast {ℬ : CSBase X} {x x' : X} (h : x ≈ x') (B : ↥(ℬ.baseAt x)) : ↥(ℬ.baseAt x') :=
  ⟨B.1, mem_baseAt_iff.mpr ⟨(mem_baseAt_iff.mp B.2).1, B.1.pos.isExt h (mem_pos_of_baseAt B)⟩⟩

@[simp, grind =] theorem val_baseAtCast {ℬ : CSBase X} {x x' : X} (h : x ≈ x')
    (B : ↥(ℬ.baseAt x)) : (baseAtCast h B).1 = B.1 := by rfl

/-- Subset-neighborhood base collection `ℬ(A) := {B ∈ ℬ | ∃ x ∈ A, x ∈ B¹}`. -/
def baseOn (ℬ : CSBase X) (A : ExtSubset X) : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun B ↦ B ∈ ℬ.carrier ∧ ∃ x ∈ A, x ∈ B.pos

theorem baseOn_def (ℬ : CSBase X) (A : ExtSubset X) (B : CompSubset X) :
    B ∈ ℬ.baseOn A ↔ B ∈ ℬ.carrier ∧ ∃ x ∈ A, x ∈ B.pos := by rfl

@[simp, grind =] theorem mem_baseOn_iff {ℬ : CSBase X} {A : ExtSubset X} {B : CompSubset X} :
    B ∈ ℬ.baseOn A ↔ B ∈ ℬ.carrier ∧ ∃ x ∈ A, x ∈ B.pos := by rfl

/-- Inclusion `ℬ(A) ≤ ℬ` for every `A : ExtSubset X`. -/
theorem baseOn_le_carrier (ℬ : CSBase X) (A : ExtSubset X) : ℬ.baseOn A ≤ ℬ.carrier :=
  fun _ h ↦ (mem_baseOn_iff.mp h).1

/-- Inclusion `ℬ(x) ≤ ℬ(A)` whenever `x ∈ A`. -/
theorem baseAt_le_baseOn (ℬ : CSBase X) {A : ExtSubset X} {x : X} (hx : x ∈ A) :
    ℬ.baseAt x ≤ ℬ.baseOn A :=
  fun _ h ↦ let ⟨hB, hxB⟩ := mem_baseAt_iff.mp h; mem_baseOn_iff.mpr ⟨hB, x, hx, hxB⟩

/-- Evaluate `op : ℬ.OpenMod G` at `x : ↥G.pos` as an element of `↥(ℬ.baseAt x.1)`. -/
def OpenMod.applyBaseAt {ℬ : CSBase X} {G : CompSubset X} (op : ℬ.OpenMod G) (x : ↥G.pos) :
    ↥(ℬ.baseAt x.1) :=
  ⟨(op x).1, mem_baseAt_iff.mpr ⟨(op x).2, op.mem_pos x⟩⟩

theorem OpenMod.applyBaseAt_def {ℬ : CSBase X} {G : CompSubset X} (op : ℬ.OpenMod G)
    (x : ↥G.pos) : (op.applyBaseAt x).1 = (op x).1 := by rfl

@[simp, grind =] theorem OpenMod.val_applyBaseAt {ℬ : CSBase X} {G : CompSubset X}
    (op : ℬ.OpenMod G) (x : ↥G.pos) : (op.applyBaseAt x).1 = (op x).1 := by rfl

@[simp, grind =] theorem OpenMod.baseAtToCarrier_applyBaseAt {ℬ : CSBase X} {G : CompSubset X}
    (op : ℬ.OpenMod G) (x : ↥G.pos) : baseAtToCarrier (op.applyBaseAt x) = op x := by rfl

end BaseNeighborhoods

/-- Image-neighborhood base collection `𝒞(f(X)) := {C ∈ 𝒞 | ∃ x : X, f x ∈ C¹}`. -/
def baseRange {Y : Type v} [Ineq Y] [IsExtIneq Y] (𝒞 : CSBase Y) {X : Type u} [Setoid X]
    (f : SetoidFun X Y) : ExtSubset (CompSubset Y) :=
  CompSubset.collOfPred fun C ↦ C ∈ 𝒞.carrier ∧ ∃ x : X, f x ∈ C.pos

theorem baseRange_def {Y : Type v} [Ineq Y] [IsExtIneq Y] (𝒞 : CSBase Y) {X : Type u} [Setoid X]
    (f : SetoidFun X Y) (C : CompSubset Y) :
    C ∈ 𝒞.baseRange f ↔ C ∈ 𝒞.carrier ∧ ∃ x : X, f x ∈ C.pos := by rfl

@[simp, grind =] theorem mem_baseRange_iff {Y : Type v} [Ineq Y] [IsExtIneq Y] {𝒞 : CSBase Y}
    {X : Type u} [Setoid X] {f : SetoidFun X Y} {C : CompSubset Y} :
    C ∈ 𝒞.baseRange f ↔ C ∈ 𝒞.carrier ∧ ∃ x : X, f x ∈ C.pos := by rfl

/-- `𝒞.baseRange f` coincides with `𝒞.baseOn (ExtSubset.image f (ExtSubset.univ X))`. -/
theorem baseRange_eq_baseOn_image {Y : Type v} [Ineq Y] [IsExtIneq Y] (𝒞 : CSBase Y)
    {X : Type u} [Setoid X] (f : SetoidFun X Y) :
    𝒞.baseRange f = 𝒞.baseOn (ExtSubset.image f (ExtSubset.univ X)) := by
  ext C; simp only [mem_baseRange_iff, mem_baseOn_iff, ExtSubset.mem_image_iff,
    ExtSubset.mem_univ, true_and]
  exact ⟨fun ⟨hC, x, hx⟩ ↦ ⟨hC, f x, ⟨x, Setoid.refl (f x)⟩, hx⟩,
    fun ⟨hC, _, ⟨x, hy⟩, hyC⟩ ↦ ⟨hC, x, C.pos.isExt (Setoid.symm hy) hyC⟩⟩

/-- Inclusion `𝒞(f(X)) ≤ 𝒞`. -/
theorem baseRange_le_carrier {Y : Type v} [Ineq Y] [IsExtIneq Y] (𝒞 : CSBase Y)
    {X : Type u} [Setoid X] (f : SetoidFun X Y) : 𝒞.baseRange f ≤ 𝒞.carrier :=
  fun _ h ↦ (mem_baseRange_iff.mp h).1

/-- Inclusion `𝒞(f(x)) ≤ 𝒞(f(X))` for every `x : X`. -/
theorem baseAt_le_baseRange {Y : Type v} [Ineq Y] [IsExtIneq Y] (𝒞 : CSBase Y)
    {X : Type u} [Setoid X] (f : SetoidFun X Y) (x : X) :
    𝒞.baseAt (f x) ≤ 𝒞.baseRange f :=
  fun _ h ↦ let ⟨hC, hx⟩ := mem_baseAt_iff.mp h; mem_baseRange_iff.mpr ⟨hC, x, hx⟩

/-- Pointwise equivalent functions induce the same `baseRange`. -/
theorem baseRange_congr {Y : Type v} [Ineq Y] [IsExtIneq Y] (𝒞 : CSBase Y)
    {X : Type u} [Setoid X] {f g : SetoidFun X Y} (hfg : f ≈ g) :
    𝒞.baseRange f = 𝒞.baseRange g :=
  ExtSubset.ext fun C ↦ by
    simp only [mem_baseRange_iff]
    exact ⟨fun ⟨hC, x, hx⟩ ↦ ⟨hC, x, C.pos.isExt (hfg x) hx⟩,
      fun ⟨hC, x, hx⟩ ↦ ⟨hC, x, C.pos.isExt (Setoid.symm (hfg x)) hx⟩⟩

/-- Evaluate `opH : 𝒞.OpenMod H` at `f x.1` for `x ∈ (f⁻¹(H))¹` as an element of
`↥(𝒞.baseRange f)`. -/
def OpenMod.applyBaseRange {Y : Type v} [Ineq Y] [IsExtIneq Y] {𝒞 : CSBase Y} {H : CompSubset Y}
    (opH : 𝒞.OpenMod H) {X : Type u} [Ineq X] {f : SetoidFun X Y} {hf : f.IsStronglyExtensional}
    (x : ↥(CompSubset.preimage f hf H).pos) : ↥(𝒞.baseRange f) :=
  let fx : ↥H.pos := ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩
  ⟨(opH fx).1, mem_baseRange_iff.mpr ⟨(opH fx).2, x.1, opH.mem_pos fx⟩⟩

theorem OpenMod.applyBaseRange_def {Y : Type v} [Ineq Y] [IsExtIneq Y] {𝒞 : CSBase Y}
    {H : CompSubset Y} (opH : 𝒞.OpenMod H) {X : Type u} [Ineq X] {f : SetoidFun X Y}
    {hf : f.IsStronglyExtensional} (x : ↥(CompSubset.preimage f hf H).pos) :
    (opH.applyBaseRange x).1 = (opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩).1 := by rfl

@[simp, grind =] theorem OpenMod.val_applyBaseRange {Y : Type v} [Ineq Y] [IsExtIneq Y]
    {𝒞 : CSBase Y} {H : CompSubset Y} (opH : 𝒞.OpenMod H) {X : Type u} [Ineq X]
    {f : SetoidFun X Y} {hf : f.IsStronglyExtensional}
    (x : ↥(CompSubset.preimage f hf H).pos) :
    (opH.applyBaseRange x).1 = (opH ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩).1 := by rfl

end CSBase

/-! ### `csb`-continuous functions (`CSBContFun`) -/

/-- A `csb`-continuous function `(f, op_f)` from `(X, ℬ)` to `(Y, 𝒞)` (`\label{def: csbpcont}`,
lines 4022–4024), pairing a strongly extensional `SetoidFun X Y` with a pullback `opPull` sending
each openness modulus `op_H : 𝒞.OpenMod H` to a modulus `op_{f⁻¹(H)}` on `f⁻¹(H)`. -/
structure CSBContFun {X : Type u} {Y : Type v} [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    (ℬ : CSBase X) (𝒞 : CSBase Y) where
  /-- Underlying `SetoidFun` from `X` to `Y`. -/
  toSetoidFun : SetoidFun X Y
  /-- Strong extensionality of `toSetoidFun`. -/
  isStronglyExtensional : toSetoidFun.IsStronglyExtensional
  /-- Pullback assignment `op_H ↦ op_{f⁻¹(H)}` of openness moduli. -/
  opPull : ∀ {H : CompSubset Y}, 𝒞.OpenMod H →
    ℬ.OpenMod (CompSubset.preimage toSetoidFun isStronglyExtensional H)

namespace CSBContFun

section Basic

variable {X : Type u} {Y : Type v} {Z : Type w}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
  {ℬ : CSBase X} {𝒞 : CSBase Y}

/-- Function coercion evaluating `(f, op_f)` on elements of `X`. -/
instance instCoeFun : CoeFun (CSBContFun ℬ 𝒞) (fun _ ↦ X → Y) :=
  ⟨fun F ↦ F.toSetoidFun⟩

@[simp] theorem coe_mk (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (op : ∀ {H : CompSubset Y}, 𝒞.OpenMod H → ℬ.OpenMod (CompSubset.preimage f hf H)) (x : X) :
    (CSBContFun.mk f hf op : CSBContFun ℬ 𝒞) x = f x := by rfl

/-- Congruence of `F : CSBContFun ℬ 𝒞` with respect to `≈` on `X`. -/
theorem map_equiv (F : CSBContFun ℬ 𝒞) {x x' : X} (h : x ≈ x') : F x ≈ F x' :=
  F.toSetoidFun.map_equiv h

/-- Pointwise setoid equivalence on `CSBContFun ℬ 𝒞` inherited from `𝔽(X, Y)` (line 4025). -/
instance instSetoid (ℬ : CSBase X) (𝒞 : CSBase Y) : Setoid (CSBContFun ℬ 𝒞) where
  r F G := F.toSetoidFun ≈ G.toSetoidFun
  iseqv := ⟨fun F ↦ Setoid.refl F.toSetoidFun, Setoid.symm, Setoid.trans⟩

theorem equiv_def (F G : CSBContFun ℬ 𝒞) : (F ≈ G) ↔ F.toSetoidFun ≈ G.toSetoidFun := by rfl

@[simp, grind =] theorem equiv_iff (F G : CSBContFun ℬ 𝒞) :
    (F ≈ G) ↔ ∀ x : X, F x ≈ G x := by rfl

/-- Canonical Bishop inequality on `CSBContFun ℬ 𝒞` inherited from `𝔽(X, Y)`. -/
instance instIneq (ℬ : CSBase X) (𝒞 : CSBase Y) : Ineq (CSBContFun ℬ 𝒞) where
  toSetoid := instSetoid ℬ 𝒞
  ineq F G := F.toSetoidFun ≠ᵢ G.toSetoidFun
  irrefl_of_equiv h := Ineq.irrefl_of_equiv h

/-- Extensionality of the canonical inequality on `CSBContFun ℬ 𝒞`. -/
instance instIsExtIneq (ℬ : CSBase X) (𝒞 : CSBase Y) : IsExtIneq (CSBContFun ℬ 𝒞) where
  ext hF hG := fun ⟨x, hx⟩ ↦ ⟨x, IsExtIneq.ext (hF x) (hG x) hx⟩

/-- Action of `(f, op_f)` on the disjoint union `⋃_{H ∈ 𝒯_𝒞} Mod(H)` (`CSBOpenModPair`). -/
def pullbackPair (F : CSBContFun ℬ 𝒞) (p : CSBOpenModPair 𝒞) : CSBOpenModPair ℬ :=
  ⟨CompSubset.preimage F.toSetoidFun F.isStronglyExtensional p.subset, F.opPull p.mod⟩

theorem pullbackPair_def (F : CSBContFun ℬ 𝒞) (p : CSBOpenModPair 𝒞) :
    F.pullbackPair p =
      ⟨CompSubset.preimage F.toSetoidFun F.isStronglyExtensional p.subset, F.opPull p.mod⟩ := by rfl

@[simp, grind =] theorem subset_pullbackPair (F : CSBContFun ℬ 𝒞) (p : CSBOpenModPair 𝒞) :
    (F.pullbackPair p).subset =
      CompSubset.preimage F.toSetoidFun F.isStronglyExtensional p.subset := by rfl

@[simp, grind =] theorem mod_pullbackPair (F : CSBContFun ℬ 𝒞) (p : CSBOpenModPair 𝒞) :
    (F.pullbackPair p).mod = F.opPull p.mod := by rfl

/-- Equivalence between `CSBContFun ℬ 𝒞` and pairs of a strongly extensional `f : SetoidFun X Y`
with a fiber-preserving `SetoidFun (CSBOpenModPair 𝒞) (CSBOpenModPair ℬ)` sending `(H, op_H)` over
`f⁻¹(H)`. -/
def equivFiberedMap (ℬ : CSBase X) (𝒞 : CSBase Y) :
    CSBContFun ℬ 𝒞 ≃
      Σ (f : {f : SetoidFun X Y // f.IsStronglyExtensional}),
        {Φ : SetoidFun (CSBOpenModPair 𝒞) (CSBOpenModPair ℬ) //
          ∀ p : CSBOpenModPair 𝒞, (Φ p).subset = CompSubset.preimage f.1 f.2 p.subset} where
  toFun F := ⟨⟨F.toSetoidFun, F.isStronglyExtensional⟩,
    ⟨⟨F.pullbackPair, fun {_ _} hp ↦ by
        rw [CSBOpenModPair.equiv_iff_eq] at hp ⊢; subst hp; rfl⟩,
      fun _ ↦ rfl⟩⟩
  invFun S := ⟨S.1.1, S.1.2, fun {_} opH ↦ (S.2.1 ⟨_, opH⟩).mod.cast (S.2.2 ⟨_, opH⟩)⟩
  left_inv F := by
    rcases F with ⟨f, hf, opPull⟩
    dsimp [pullbackPair]
    congr
    funext _ opH
    exact CSBase.OpenMod.cast_rfl (opPull opH)
  right_inv S := by
    rcases S with ⟨⟨f, hf⟩, ⟨⟨Φ, hΦ⟩, hsub⟩⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (SetoidFun.ext (funext fun p ↦ ?_))))
    exact CSBOpenModPair.ext_cast (hsub p).symm (CSBase.OpenMod.cast_symm (hsub p) (Φ p).mod)

/-- Under standard Lean axioms, every `CSBContFun ℬ 𝒞` is `cs`-continuous between the induced
`CSTopology` structures `ℬ.toCSTopology` and `𝒞.toCSTopology`. -/
theorem isCSContinuous (F : CSBContFun ℬ 𝒞) :
    IsCSContinuous ℬ.toCSTopology 𝒞.toCSTopology F.toSetoidFun := by
  refine ⟨F.isStronglyExtensional, fun H hH ↦ ?_⟩
  rcases (𝒞.isOpen_iff_nonempty_openMod H).mp (𝒞.mem_toCSTopology_iff.mp hH) with ⟨opH⟩
  exact ℬ.mem_toCSTopology_iff.mpr (F.opPull opH).isOpen

/-- Identity `csb`-continuous function `(id_X, op_{id_X})` on `(X, ℬ)`. -/
def id (ℬ : CSBase X) : CSBContFun ℬ ℬ where
  toSetoidFun := SetoidFun.id X
  isStronglyExtensional := SetoidFun.isStronglyExtensional_id X
  opPull opG := opG.cast (CompSubset.preimage_id _).symm

theorem id_apply (ℬ : CSBase X) (x : X) : CSBContFun.id ℬ x = x := by rfl

@[simp, grind =] theorem toSetoidFun_id (ℬ : CSBase X) :
    (CSBContFun.id ℬ).toSetoidFun = SetoidFun.id X := by rfl

theorem opPull_id_apply {G : CompSubset X} (opG : ℬ.OpenMod G)
    (x : ↥(CompSubset.preimage (SetoidFun.id X) (SetoidFun.isStronglyExtensional_id X) G).pos) :
    (CSBContFun.id ℬ).opPull opG x = opG ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩ :=
  CSBase.OpenMod.cast_apply (CompSubset.preimage_id G).symm opG x

/-- Composite `(g, op_g) ∘ (f, op_f)` of two `csb`-continuous functions (lines 4025–4027). -/
def comp [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z} (G : CSBContFun 𝒞 𝒟) (F : CSBContFun ℬ 𝒞) :
    CSBContFun ℬ 𝒟 where
  toSetoidFun := G.toSetoidFun.comp F.toSetoidFun
  isStronglyExtensional := G.isStronglyExtensional.comp F.isStronglyExtensional
  opPull opK := (F.opPull (G.opPull opK)).cast
    (CompSubset.preimage_comp G.toSetoidFun G.isStronglyExtensional
      F.toSetoidFun F.isStronglyExtensional _).symm

theorem comp_apply [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBContFun 𝒞 𝒟) (F : CSBContFun ℬ 𝒞) (x : X) :
    (G.comp F) x = G (F x) := by rfl

@[simp, grind =] theorem toSetoidFun_comp [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBContFun 𝒞 𝒟) (F : CSBContFun ℬ 𝒞) :
    (G.comp F).toSetoidFun = G.toSetoidFun.comp F.toSetoidFun := by rfl

theorem opPull_comp_apply [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBContFun 𝒞 𝒟) (F : CSBContFun ℬ 𝒞)
    {K : CompSubset Z} (opK : 𝒟.OpenMod K)
    (x : ↥(CompSubset.preimage (G.toSetoidFun.comp F.toSetoidFun)
      (G.isStronglyExtensional.comp F.isStronglyExtensional) K).pos) :
    (G.comp F).opPull opK x =
      F.opPull (G.opPull opK)
        ⟨x.1, (CompSubset.preimage_comp G.toSetoidFun G.isStronglyExtensional
          F.toSetoidFun F.isStronglyExtensional K) ▸ x.2⟩ :=
  CSBase.OpenMod.cast_apply
    (CompSubset.preimage_comp G.toSetoidFun G.isStronglyExtensional
      F.toSetoidFun F.isStronglyExtensional K).symm
    (F.opPull (G.opPull opK)) x

/-- Composition respects setoid equivalence on `CSBContFun`. -/
theorem comp_congr [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    {G G' : CSBContFun 𝒞 𝒟} {F F' : CSBContFun ℬ 𝒞}
    (hG : G ≈ G') (hF : F ≈ F') : G.comp F ≈ G'.comp F' :=
  SetoidFun.comp_congr hG hF

/-- Forgetful conversion from `CSBContFun X.base Y.base` to a `CSContFun` between the underlying
`CSSpace` objects. -/
def toCSContFun {X Y : CSBSpace.{u}} (F : CSBContFun X.base Y.base) :
    CSContFun ⟨X.carrier, X.base.toCSTopology⟩ ⟨Y.carrier, Y.base.toCSTopology⟩ :=
  ⟨F.toSetoidFun, F.isCSContinuous⟩

@[simp, grind =] theorem toSetoidFun_toCSContFun {X Y : CSBSpace.{u}}
    (F : CSBContFun X.base Y.base) : F.toCSContFun.toSetoidFun = F.toSetoidFun := by rfl

end Basic

end CSBContFun

/-! ### Pointwise `csb`-continuous functions (`CSBPointwiseContFun`) -/

section PointwiseCSBContinuity

variable {X : Type u} {Y : Type v}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]

/-- Predicate that `ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)` is a modulus of pointwise
`csb`-continuity for `F : CSBContFun ℬ 𝒞`: for every open `(H, op_H)` and `x ∈ f⁻¹(H¹)`,
`op_{f⁻¹(H)}(x) = ω_{f, x}(op_H(f x))` in `ℬ(x)` (`\label{def: csbpcont}`, lines 4028–4034). -/
def IsCSBPointwiseContMod {ℬ : CSBase X} {𝒞 : CSBase Y} (F : CSBContFun ℬ 𝒞)
    (ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)) : Prop :=
  ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
    (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
    (F.opPull opH).applyBaseAt x =
      ω x.1 (opH.applyBaseAt ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)

theorem isCSBPointwiseContMod_def {ℬ : CSBase X} {𝒞 : CSBase Y} (F : CSBContFun ℬ 𝒞)
    (ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)) :
    IsCSBPointwiseContMod F ω ↔
      ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
        (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
        (F.opPull opH).applyBaseAt x =
          ω x.1 (opH.applyBaseAt ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩) := by rfl

theorem isCSBPointwiseContMod_iff_val {ℬ : CSBase X} {𝒞 : CSBase Y} (F : CSBContFun ℬ 𝒞)
    (ω : ∀ x : X, ↥(𝒞.baseAt (F x)) → ↥(ℬ.baseAt x)) :
    IsCSBPointwiseContMod F ω ↔
      ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
        (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
        (F.opPull opH x).1 =
          (ω x.1 (opH.applyBaseAt ⟨F x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)).1 :=
  ⟨fun h _ opH x ↦ congrArg Subtype.val (h opH x),
   fun h _ opH x ↦ Subtype.ext (h opH x)⟩

/-- Bundled pointwise `csb`-continuous function `(f, op_f, ω_f)` (`\label{def: csbpcont}`,
lines 4028–4055). -/
structure CSBPointwiseContFun (ℬ : CSBase X) (𝒞 : CSBase Y) where
  /-- Underlying `csb`-continuous function `(f, op_f)`. -/
  toCSBContFun : CSBContFun ℬ 𝒞
  /-- Pointwise modulus family `ω_{f, x} : 𝒞(f x) → ℬ(x)`. -/
  mod : ∀ x : X, ↥(𝒞.baseAt (toCSBContFun x)) → ↥(ℬ.baseAt x)
  /-- Proof that `mod` witnesses pointwise `csb`-continuity of `toCSBContFun`. -/
  isPointwiseCont : IsCSBPointwiseContMod toCSBContFun mod

end PointwiseCSBContinuity

namespace CSBPointwiseContFun

section API

variable {X : Type u} {Y : Type v} {Z : Type w}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
  {ℬ : CSBase X} {𝒞 : CSBase Y}

/-- Function coercion evaluating a `CSBPointwiseContFun` on elements of `X`. -/
instance instCoeFun : CoeFun (CSBPointwiseContFun ℬ 𝒞) (fun _ ↦ X → Y) :=
  ⟨fun F ↦ F.toCSBContFun⟩

/-- Underlying `SetoidFun X Y` of a `CSBPointwiseContFun`. -/
abbrev toSetoidFun (F : CSBPointwiseContFun ℬ 𝒞) : SetoidFun X Y :=
  F.toCSBContFun.toSetoidFun

/-- Strong extensionality of the underlying function. -/
theorem isStronglyExtensional (F : CSBPointwiseContFun ℬ 𝒞) :
    F.toSetoidFun.IsStronglyExtensional :=
  F.toCSBContFun.isStronglyExtensional

/-- Pointwise setoid equivalence on `CSBPointwiseContFun ℬ 𝒞` inherited from `𝔽(X, Y)`
(line 4053). -/
instance instSetoid (ℬ : CSBase X) (𝒞 : CSBase Y) : Setoid (CSBPointwiseContFun ℬ 𝒞) where
  r F G := F.toCSBContFun ≈ G.toCSBContFun
  iseqv := ⟨fun F ↦ Setoid.refl F.toCSBContFun, Setoid.symm, Setoid.trans⟩

@[simp, grind =] theorem equiv_iff (F G : CSBPointwiseContFun ℬ 𝒞) :
    (F ≈ G) ↔ ∀ x : X, F x ≈ G x := by rfl

/-- Canonical Bishop inequality on `CSBPointwiseContFun ℬ 𝒞` inherited from `𝔽(X, Y)`. -/
instance instIneq (ℬ : CSBase X) (𝒞 : CSBase Y) : Ineq (CSBPointwiseContFun ℬ 𝒞) where
  toSetoid := instSetoid ℬ 𝒞
  ineq F G := F.toSetoidFun ≠ᵢ G.toSetoidFun
  irrefl_of_equiv h := Ineq.irrefl_of_equiv h

/-- Extensionality of the canonical inequality on `CSBPointwiseContFun ℬ 𝒞`. -/
instance instIsExtIneq (ℬ : CSBase X) (𝒞 : CSBase Y) : IsExtIneq (CSBPointwiseContFun ℬ 𝒞) where
  ext hF hG := fun ⟨x, hx⟩ ↦ ⟨x, IsExtIneq.ext (hF x) (hG x) hx⟩

/-- Construct a `CSBPointwiseContFun ℬ 𝒞` directly from a strongly extensional `f : SetoidFun X Y`
and a pointwise modulus `ω : ∀ x : X, ↥(𝒞.baseAt (f x)) → ↥(ℬ.baseAt x)` satisfying `ω x C ≤ f⁻¹(C)`
and congruence in `x`. -/
def ofMod (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (ω : ∀ x : X, ↥(𝒞.baseAt (f x)) → ↥(ℬ.baseAt x))
    (hω_congr : ∀ ⦃x x' : X⦄ (hxx' : x ≈ x') (C : ↥(𝒞.baseAt (f x))),
      (ω x C).1 = (ω x' (CSBase.baseAtCast (f.map_equiv hxx') C)).1)
    (hω_le : ∀ (x : X) (C : ↥(𝒞.baseAt (f x))), (ω x C).1 ≤ CompSubset.preimage f hf C.1) :
    CSBPointwiseContFun ℬ 𝒞 where
  toCSBContFun :=
    { toSetoidFun := f
      isStronglyExtensional := hf
      opPull := fun {H} opH ↦
        { toFun := fun x ↦ CSBase.baseAtToCarrier
            (ω x.1 (opH.applyBaseAt ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
          map_equiv' := fun {x₁ x₂} hxx' ↦ Subtype.ext <| by
            let y₁ : ↥H.pos := ⟨f x₁.1, ExtSubset.mem_preimage_iff.mp x₁.2⟩
            let y₂ : ↥H.pos := ⟨f x₂.1, ExtSubset.mem_preimage_iff.mp x₂.2⟩
            have hop : (opH y₁).1 = (opH y₂).1 := opH.val_congr (f.map_equiv hxx')
            have hcast : CSBase.baseAtCast (f.map_equiv hxx') (opH.applyBaseAt y₁) =
                opH.applyBaseAt y₂ := Subtype.ext hop
            exact (hω_congr hxx' (opH.applyBaseAt y₁)).trans
              (congrArg (fun C ↦ (ω x₂.1 C).1) hcast)
          mem_pos' := fun x ↦ CSBase.mem_pos_of_baseAt
            (ω x.1 (opH.applyBaseAt ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩))
          base_le' := fun x ↦
            (hω_le x.1 (opH.applyBaseAt ⟨f x.1, ExtSubset.mem_preimage_iff.mp x.2⟩)).trans
              (CompSubset.preimage_mono hf (opH.base_le _)) } }
  mod := ω
  isPointwiseCont := fun _ _ ↦ Subtype.ext rfl

@[simp] theorem ofMod_apply (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (ω : ∀ x : X, ↥(𝒞.baseAt (f x)) → ↥(ℬ.baseAt x))
    (hω_congr : ∀ ⦃x x' : X⦄ (hxx' : x ≈ x') (C : ↥(𝒞.baseAt (f x))),
      (ω x C).1 = (ω x' (CSBase.baseAtCast (f.map_equiv hxx') C)).1)
    (hω_le : ∀ (x : X) (C : ↥(𝒞.baseAt (f x))), (ω x C).1 ≤ CompSubset.preimage f hf C.1)
    (x : X) :
    ofMod f hf ω hω_congr hω_le x = f x := by rfl

theorem mod_ofMod (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (ω : ∀ x : X, ↥(𝒞.baseAt (f x)) → ↥(ℬ.baseAt x))
    (hω_congr : ∀ ⦃x x' : X⦄ (hxx' : x ≈ x') (C : ↥(𝒞.baseAt (f x))),
      (ω x C).1 = (ω x' (CSBase.baseAtCast (f.map_equiv hxx') C)).1)
    (hω_le : ∀ (x : X) (C : ↥(𝒞.baseAt (f x))), (ω x C).1 ≤ CompSubset.preimage f hf C.1)
    (x : X) (C : ↥(𝒞.baseAt (f x))) :
    (ofMod f hf ω hω_congr hω_le).mod x C = ω x C := by rfl

/-- Identity pointwise `csb`-continuous function on `(X, ℬ)` with `ω_{id, x} = id_{ℬ(x)}`. -/
def id (ℬ : CSBase X) : CSBPointwiseContFun ℬ ℬ where
  toCSBContFun := CSBContFun.id ℬ
  mod _ B := B
  isPointwiseCont opG x :=
    let h : ((CSBContFun.id ℬ).opPull opG x).1 =
        (opG ⟨x.1, ExtSubset.mem_preimage_iff.mp x.2⟩).1 :=
      congrArg Subtype.val (CSBContFun.opPull_id_apply opG x)
    Subtype.ext h

@[simp] theorem id_apply (ℬ : CSBase X) (x : X) :
    CSBPointwiseContFun.id ℬ x = x := by rfl

theorem mod_id (ℬ : CSBase X) (x : X) (B : ↥(ℬ.baseAt x)) :
    (CSBPointwiseContFun.id ℬ).mod x B = B := by rfl

/-- Composite `(g, op_g, ω_g) ∘ (f, op_f, ω_f)` with modulus `ω_{g ∘ f, x} := ω_{f, x} ∘ ω_{g, f x}`
(lines 4054–4055). -/
def comp [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBPointwiseContFun 𝒞 𝒟) (F : CSBPointwiseContFun ℬ 𝒞) :
    CSBPointwiseContFun ℬ 𝒟 where
  toCSBContFun := G.toCSBContFun.comp F.toCSBContFun
  mod x D := F.mod x (G.mod (F x) D)
  isPointwiseCont {K} opK x := by
    apply Subtype.ext
    have h₀ := congrArg Subtype.val
      (CSBContFun.opPull_comp_apply G.toCSBContFun F.toCSBContFun opK x)
    have hfx : F x.1 ∈ (CompSubset.preimage G.toSetoidFun G.isStronglyExtensional K).pos :=
      ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_preimage_iff.mp x.2)
    have h₁ := congrArg Subtype.val <| F.isPointwiseCont (G.toCSBContFun.opPull opK)
      ⟨x.1, (CompSubset.preimage_comp G.toSetoidFun G.isStronglyExtensional
        F.toSetoidFun F.isStronglyExtensional K) ▸ x.2⟩
    have h₂ := G.isPointwiseCont opK ⟨F x.1, hfx⟩
    exact h₀.trans (h₁.trans (congrArg (fun C ↦ (F.mod x.1 C).1) h₂))

@[simp] theorem comp_apply [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBPointwiseContFun 𝒞 𝒟) (F : CSBPointwiseContFun ℬ 𝒞) (x : X) :
    (G.comp F) x = G (F x) := by rfl

theorem mod_comp [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBPointwiseContFun 𝒞 𝒟) (F : CSBPointwiseContFun ℬ 𝒞)
    (x : X) (D : ↥(𝒟.baseAt (G (F x)))) :
    (G.comp F).mod x D = F.mod x (G.mod (F x) D) := by rfl

/-- Composition respects setoid equivalence on `CSBPointwiseContFun`. -/
theorem comp_congr [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    {G G' : CSBPointwiseContFun 𝒞 𝒟} {F F' : CSBPointwiseContFun ℬ 𝒞}
    (hG : G ≈ G') (hF : F ≈ F') : G.comp F ≈ G'.comp F' :=
  CSBContFun.comp_congr hG hF

end API

end CSBPointwiseContFun

/-! ### Uniformly `csb`-continuous functions (`CSBUniformContFun`) -/

section UniformCSBContinuity

variable {X : Type u} {Y : Type v}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]

/-- Predicate that `Ω : ↥(𝒞.baseRange F.toSetoidFun) → ↥ℬ.carrier` is a modulus of uniform
`csb`-continuity for `F : CSBContFun ℬ 𝒞`: for every open `(H, op_H)` and `x ∈ f⁻¹(H¹)`,
`op_{f⁻¹(H)}(x) = Ω(op_H(f x))` (`\label{def: csbpcont}`, lines 4057–4061). -/
def IsCSBUniformContMod {ℬ : CSBase X} {𝒞 : CSBase Y} (F : CSBContFun ℬ 𝒞)
    (Ω : ↥(𝒞.baseRange F.toSetoidFun) → ↥ℬ.carrier) : Prop :=
  ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
    (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
    F.opPull opH x = Ω (opH.applyBaseRange x)

theorem isCSBUniformContMod_def {ℬ : CSBase X} {𝒞 : CSBase Y} (F : CSBContFun ℬ 𝒞)
    (Ω : ↥(𝒞.baseRange F.toSetoidFun) → ↥ℬ.carrier) :
    IsCSBUniformContMod F Ω ↔
      ∀ {H : CompSubset Y} (opH : 𝒞.OpenMod H)
        (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional H).pos),
        F.opPull opH x = Ω (opH.applyBaseRange x) := by rfl

/-- Bundled uniformly `csb`-continuous function `(f, op_f, Ω_f)` (`\label{def: csbpcont}`,
lines 4057–4083). -/
structure CSBUniformContFun (ℬ : CSBase X) (𝒞 : CSBase Y) where
  /-- Underlying `csb`-continuous function `(f, op_f)`. -/
  toCSBContFun : CSBContFun ℬ 𝒞
  /-- Uniform modulus `Ω_f : 𝒞(f(X)) → ℬ`. -/
  mod : ↥(𝒞.baseRange toCSBContFun.toSetoidFun) → ↥ℬ.carrier
  /-- Proof that `mod` witnesses uniform `csb`-continuity of `toCSBContFun`. -/
  isUnifCont : IsCSBUniformContMod toCSBContFun mod

end UniformCSBContinuity

namespace CSBUniformContFun

section API

variable {X : Type u} {Y : Type v} {Z : Type w}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
  {ℬ : CSBase X} {𝒞 : CSBase Y}

/-- Function coercion evaluating a `CSBUniformContFun` on elements of `X`. -/
instance instCoeFun : CoeFun (CSBUniformContFun ℬ 𝒞) (fun _ ↦ X → Y) :=
  ⟨fun F ↦ F.toCSBContFun⟩

/-- Underlying `SetoidFun X Y` of a `CSBUniformContFun`. -/
abbrev toSetoidFun (F : CSBUniformContFun ℬ 𝒞) : SetoidFun X Y :=
  F.toCSBContFun.toSetoidFun

/-- Strong extensionality of the underlying function. -/
theorem isStronglyExtensional (F : CSBUniformContFun ℬ 𝒞) :
    F.toSetoidFun.IsStronglyExtensional :=
  F.toCSBContFun.isStronglyExtensional

/-- Pointwise setoid equivalence on `CSBUniformContFun ℬ 𝒞` inherited from `𝔽(X, Y)` (line 4080). -/
instance instSetoid (ℬ : CSBase X) (𝒞 : CSBase Y) : Setoid (CSBUniformContFun ℬ 𝒞) where
  r F G := F.toCSBContFun ≈ G.toCSBContFun
  iseqv := ⟨fun F ↦ Setoid.refl F.toCSBContFun, Setoid.symm, Setoid.trans⟩

@[simp, grind =] theorem equiv_iff (F G : CSBUniformContFun ℬ 𝒞) :
    (F ≈ G) ↔ ∀ x : X, F x ≈ G x := by rfl

/-- Canonical Bishop inequality on `CSBUniformContFun ℬ 𝒞` inherited from `𝔽(X, Y)`. -/
instance instIneq (ℬ : CSBase X) (𝒞 : CSBase Y) : Ineq (CSBUniformContFun ℬ 𝒞) where
  toSetoid := instSetoid ℬ 𝒞
  ineq F G := F.toSetoidFun ≠ᵢ G.toSetoidFun
  irrefl_of_equiv h := Ineq.irrefl_of_equiv h

/-- Extensionality of the canonical inequality on `CSBUniformContFun ℬ 𝒞`. -/
instance instIsExtIneq (ℬ : CSBase X) (𝒞 : CSBase Y) : IsExtIneq (CSBUniformContFun ℬ 𝒞) where
  ext hF hG := fun ⟨x, hx⟩ ↦ ⟨x, IsExtIneq.ext (hF x) (hG x) hx⟩

/-- Evaluate `F.mod C` at any basic subset `C ∈ 𝒞(f(X))`: `F.opPull (ofBase 𝒞 C) x = F.mod C`
for every `x ∈ f⁻¹(C¹)`. -/
theorem opPull_ofBase_eq_mod (F : CSBUniformContFun ℬ 𝒞) (C : ↥(𝒞.baseRange F.toSetoidFun))
    (x : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos) :
    F.toCSBContFun.opPull
      (CSBase.OpenMod.ofBase 𝒞 ⟨C.1, (CSBase.mem_baseRange_iff.mp C.2).1⟩) x = F.mod C := by
  have heq := F.isUnifCont (CSBase.OpenMod.ofBase 𝒞 ⟨C.1, (CSBase.mem_baseRange_iff.mp C.2).1⟩) x
  refine heq.trans (congrArg F.mod (Subtype.ext ?_))
  rw [CSBase.OpenMod.val_applyBaseRange, CSBase.OpenMod.ofBase_apply]

/-- Every `C ∈ 𝒞(f(X))` satisfies `f x ∈ C¹ → x ∈ (Ω_f(C))¹`. -/
theorem mem_pos_mod (F : CSBUniformContFun ℬ 𝒞) (C : ↥(𝒞.baseRange F.toSetoidFun)) {x : X}
    (hx : F x ∈ C.1.pos) : x ∈ (F.mod C).1.pos := by
  let xp : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos :=
    ⟨x, ExtSubset.mem_preimage_iff.mpr hx⟩
  rw [← F.opPull_ofBase_eq_mod C xp]
  exact (F.toCSBContFun.opPull
    (CSBase.OpenMod.ofBase 𝒞 ⟨C.1, (CSBase.mem_baseRange_iff.mp C.2).1⟩)).mem_pos xp

/-- Every `C ∈ 𝒞(f(X))` satisfies `Ω_f(C) ≤ f⁻¹(C)` and `(Ω_f(C))¹ = f⁻¹(C¹)`. -/
theorem mod_le_preimage (F : CSBUniformContFun ℬ 𝒞) (C : ↥(𝒞.baseRange F.toSetoidFun)) :
    (F.mod C).1 ≤ CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1 := by
  rcases (CSBase.mem_baseRange_iff.mp C.2).2 with ⟨x₀, hx₀⟩
  let xp : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional C.1).pos :=
    ⟨x₀, ExtSubset.mem_preimage_iff.mpr hx₀⟩
  rw [← F.opPull_ofBase_eq_mod C xp]
  exact (F.toCSBContFun.opPull
    (CSBase.OpenMod.ofBase 𝒞 ⟨C.1, (CSBase.mem_baseRange_iff.mp C.2).1⟩)).base_le xp

theorem pos_mod_eq_preimage (F : CSBUniformContFun ℬ 𝒞) (C : ↥(𝒞.baseRange F.toSetoidFun)) :
    (F.mod C).1.pos = ExtSubset.preimage F.toSetoidFun C.1.pos :=
  le_antisymm (F.mod_le_preimage C).1 fun _ hx ↦ F.mem_pos_mod C (ExtSubset.mem_preimage_iff.mp hx)

/-- Every uniformly `csb`-continuous function induces a pointwise `csb`-continuous function with
modulus `ω_{f, x}(C) := Ω_f(C)`. -/
def toPointwiseContFun (F : CSBUniformContFun ℬ 𝒞) : CSBPointwiseContFun ℬ 𝒞 where
  toCSBContFun := F.toCSBContFun
  mod x C :=
    let CR : ↥(𝒞.baseRange F.toSetoidFun) := ⟨C.1, 𝒞.baseAt_le_baseRange F.toSetoidFun x C.2⟩
    ⟨(F.mod CR).1, CSBase.mem_baseAt_iff.mpr
      ⟨(F.mod CR).2, F.mem_pos_mod CR (CSBase.mem_pos_of_baseAt C)⟩⟩
  isPointwiseCont opH x := by
    apply Subtype.ext
    rw [CSBase.OpenMod.val_applyBaseAt]
    exact congrArg Subtype.val (F.isUnifCont opH x)

@[simp] theorem toPointwiseContFun_apply (F : CSBUniformContFun ℬ 𝒞) (x : X) :
    F.toPointwiseContFun x = F x := by rfl

theorem val_mod_toPointwiseContFun (F : CSBUniformContFun ℬ 𝒞) (x : X)
    (C : ↥(𝒞.baseAt (F x))) :
    (F.toPointwiseContFun.mod x C).1 =
      (F.mod ⟨C.1, 𝒞.baseAt_le_baseRange F.toSetoidFun x C.2⟩).1 := by rfl

/-- Construct a `CSBUniformContFun ℬ 𝒞` directly from a strongly extensional `f : SetoidFun X Y`
and a uniform modulus `Ω : ↥(𝒞.baseRange f) → ↥ℬ.carrier` satisfying `f x ∈ C¹ → x ∈ (Ω C)¹` and
`Ω C ≤ f⁻¹(C)`. -/
def ofMod (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (Ω : ↥(𝒞.baseRange f) → ↥ℬ.carrier)
    (hΩ_mem : ∀ (C : ↥(𝒞.baseRange f)) ⦃x : X⦄, f x ∈ C.1.pos → x ∈ (Ω C).1.pos)
    (hΩ_le : ∀ C : ↥(𝒞.baseRange f), (Ω C).1 ≤ CompSubset.preimage f hf C.1) :
    CSBUniformContFun ℬ 𝒞 where
  toCSBContFun :=
    { toSetoidFun := f
      isStronglyExtensional := hf
      opPull := fun {_} opH ↦
        { toFun := fun x ↦ Ω (opH.applyBaseRange x)
          map_equiv' := fun {_ _} hxx' ↦
            congrArg Ω (Subtype.ext (opH.val_congr (f.map_equiv hxx')))
          mem_pos' := fun x ↦ hΩ_mem (opH.applyBaseRange x) (opH.mem_pos _)
          base_le' := fun x ↦
            (hΩ_le (opH.applyBaseRange x)).trans (CompSubset.preimage_mono hf (opH.base_le _)) } }
  mod := Ω
  isUnifCont := fun _ _ ↦ rfl

@[simp] theorem ofMod_apply (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (Ω : ↥(𝒞.baseRange f) → ↥ℬ.carrier)
    (hΩ_mem : ∀ (C : ↥(𝒞.baseRange f)) ⦃x : X⦄, f x ∈ C.1.pos → x ∈ (Ω C).1.pos)
    (hΩ_le : ∀ C : ↥(𝒞.baseRange f), (Ω C).1 ≤ CompSubset.preimage f hf C.1) (x : X) :
    ofMod f hf Ω hΩ_mem hΩ_le x = f x := by rfl

theorem mod_ofMod (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (Ω : ↥(𝒞.baseRange f) → ↥ℬ.carrier)
    (hΩ_mem : ∀ (C : ↥(𝒞.baseRange f)) ⦃x : X⦄, f x ∈ C.1.pos → x ∈ (Ω C).1.pos)
    (hΩ_le : ∀ C : ↥(𝒞.baseRange f), (Ω C).1 ≤ CompSubset.preimage f hf C.1)
    (C : ↥(𝒞.baseRange f)) :
    (ofMod f hf Ω hΩ_mem hΩ_le).mod C = Ω C := by rfl

/-- Identity uniformly `csb`-continuous function on `(X, ℬ)`. -/
def id (ℬ : CSBase X) : CSBUniformContFun ℬ ℬ where
  toCSBContFun := CSBContFun.id ℬ
  mod B := ⟨B.1, (CSBase.mem_baseRange_iff.mp B.2).1⟩
  isUnifCont opG x :=
    Subtype.ext (congrArg Subtype.val (CSBContFun.opPull_id_apply opG x))

@[simp] theorem id_apply (ℬ : CSBase X) (x : X) :
    CSBUniformContFun.id ℬ x = x := by rfl

theorem val_mod_id (ℬ : CSBase X) (B : ↥(ℬ.baseRange (SetoidFun.id X))) :
    ((CSBUniformContFun.id ℬ).mod B).1 = B.1 := by rfl

/-- For `G : CSBUniformContFun 𝒞 𝒟` and `F : CSBUniformContFun ℬ 𝒞`, `G.mod` maps
`𝒟((g ∘ f)(X))` into `𝒞(f(X))`. -/
def compTargetMod [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBUniformContFun 𝒞 𝒟) (F : CSBUniformContFun ℬ 𝒞)
    (D : ↥(𝒟.baseRange (G.toSetoidFun.comp F.toSetoidFun))) : ↥(𝒞.baseRange F.toSetoidFun) :=
  let hD := CSBase.mem_baseRange_iff.mp D.2
  let DG : ↥(𝒟.baseRange G.toSetoidFun) :=
    ⟨D.1, CSBase.mem_baseRange_iff.mpr ⟨hD.1, let ⟨x, hx⟩ := hD.2; ⟨F x, hx⟩⟩⟩
  ⟨(G.mod DG).1, CSBase.mem_baseRange_iff.mpr
    ⟨(G.mod DG).2, let ⟨x, hx⟩ := hD.2; ⟨x, G.mem_pos_mod DG hx⟩⟩⟩

@[simp, grind =] theorem val_compTargetMod [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBUniformContFun 𝒞 𝒟) (F : CSBUniformContFun ℬ 𝒞)
    (D : ↥(𝒟.baseRange (G.toSetoidFun.comp F.toSetoidFun))) :
    (compTargetMod G F D).1 =
      (G.mod ⟨D.1, CSBase.mem_baseRange_iff.mpr
        ⟨(CSBase.mem_baseRange_iff.mp D.2).1,
          let ⟨x, hx⟩ := (CSBase.mem_baseRange_iff.mp D.2).2; ⟨F x, hx⟩⟩⟩).1 := by rfl

/-- Composite `(g, op_g, Ω_g) ∘ (f, op_f, Ω_f)` with modulus `Ω_{g ∘ f} := Ω_f ∘ Ω_g`
(lines 4081–4082). -/
def comp [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBUniformContFun 𝒞 𝒟) (F : CSBUniformContFun ℬ 𝒞) :
    CSBUniformContFun ℬ 𝒟 where
  toCSBContFun := G.toCSBContFun.comp F.toCSBContFun
  mod D := F.mod (compTargetMod G F D)
  isUnifCont {K} opK x := by
    have h₀ := CSBContFun.opPull_comp_apply G.toCSBContFun F.toCSBContFun opK x
    let x' : ↥(CompSubset.preimage F.toSetoidFun F.isStronglyExtensional
        (CompSubset.preimage G.toSetoidFun G.isStronglyExtensional K)).pos :=
      ⟨x.1, (CompSubset.preimage_comp G.toSetoidFun G.isStronglyExtensional
        F.toSetoidFun F.isStronglyExtensional K) ▸ x.2⟩
    have hfx : F x.1 ∈ (CompSubset.preimage G.toSetoidFun G.isStronglyExtensional K).pos :=
      ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_preimage_iff.mp x.2)
    have h₁ := F.isUnifCont (G.toCSBContFun.opPull opK) x'
    have h₂ : ((G.toCSBContFun.opPull opK) ⟨F x.1, hfx⟩).1 =
        (G.mod (opK.applyBaseRange ⟨F x.1, hfx⟩)).1 :=
      congrArg Subtype.val (G.isUnifCont opK ⟨F x.1, hfx⟩)
    have harg : (G.toCSBContFun.opPull opK).applyBaseRange x' =
        compTargetMod G F (opK.applyBaseRange x) :=
      Subtype.ext h₂
    exact h₀.trans (h₁.trans (congrArg F.mod harg))

@[simp] theorem comp_apply [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBUniformContFun 𝒞 𝒟) (F : CSBUniformContFun ℬ 𝒞) (x : X) :
    (G.comp F) x = G (F x) := by rfl

theorem mod_comp [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (G : CSBUniformContFun 𝒞 𝒟) (F : CSBUniformContFun ℬ 𝒞)
    (D : ↥(𝒟.baseRange (G.toSetoidFun.comp F.toSetoidFun))) :
    (G.comp F).mod D = F.mod (compTargetMod G F D) := by rfl

/-- Composition respects setoid equivalence on `CSBUniformContFun`. -/
theorem comp_congr [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    {G G' : CSBUniformContFun 𝒞 𝒟} {F F' : CSBUniformContFun ℬ 𝒞}
    (hG : G ≈ G') (hF : F ≈ F') : G.comp F ≈ G'.comp F' :=
  CSBContFun.comp_congr hG hF

end API

end CSBUniformContFun

/-! ### Categories `(csbTop, csbCont)`, `(csbTop, csbPointCont)`, `(csbTop, csbUnifCont)` and
their faithful forgetful functor hierarchy -/

/-- Morphisms in `(csbTop, csbCont)`: `CSBContFun X.base Y.base` modulo setoid equivalence in
`𝔽(X, Y)`. -/
abbrev CSBHom (X Y : CSBSpace.{u}) : Type u :=
  Quotient (CSBContFun.instSetoid X.base Y.base)

/-- The category `(csbTop, csbCont)` of `csb`-spaces and `csb`-continuous functions (line 4028). -/
instance CSBSpace.instCategory : Category.{u} CSBSpace.{u} where
  Hom X Y := CSBHom X Y
  id X := Quotient.mk' (CSBContFun.id X.base)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (CSBContFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  comp_id f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  assoc f g h := Quotient.inductionOn₃ f g h fun f' g' h' ↦
    Quotient.sound fun x ↦ Setoid.refl (h'.toSetoidFun (g'.toSetoidFun (f'.toSetoidFun x)))

namespace CSBSpace

/-- Quotient morphism constructor in `CSBSpace`. -/
def homMk {X Y : CSBSpace.{u}} (F : CSBContFun X.base Y.base) : X ⟶ Y := Quotient.mk' F

theorem id_def (X : CSBSpace.{u}) : (𝟙 X : X ⟶ X) = homMk (CSBContFun.id X.base) := by rfl

@[simp] theorem homMk_id (X : CSBSpace.{u}) :
    homMk (CSBContFun.id X.base) = (𝟙 X : X ⟶ X) := by rfl

@[simp] theorem homMk_comp {X Y Z : CSBSpace.{u}}
    (F : CSBContFun X.base Y.base) (G : CSBContFun Y.base Z.base) :
    homMk F ≫ homMk G = homMk (G.comp F) := by rfl

@[simp, grind =] theorem homMk_eq_iff {X Y : CSBSpace.{u}}
    (F G : CSBContFun X.base Y.base) :
    homMk F = homMk G ↔ F.toSetoidFun ≈ G.toSetoidFun := Quotient.eq

/-- Faithful forgetful functor `(csbTop, csbCont) ⥤ (csTop, csCont)` witnessing
`(csbTop, csbCont) ≤ (csTop, csCont)` (line 4088). -/
def toCSSpaceFunctor : CSBSpace.{u} ⥤ CSSpace.{u} where
  obj X := ⟨X.carrier, X.base.toCSTopology⟩
  map := Quotient.lift (fun F ↦ CSSpace.homMk F.toCSContFun) fun _ _ h ↦ by exact Quotient.sound h
  map_id _ := by rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ by rfl

@[simp] theorem toCSSpaceFunctor_obj (X : CSBSpace.{u}) :
    toCSSpaceFunctor.obj X = ⟨X.carrier, X.base.toCSTopology⟩ := by rfl

@[simp] theorem toCSSpaceFunctor_map_homMk {X Y : CSBSpace.{u}}
    (F : CSBContFun X.base Y.base) :
    toCSSpaceFunctor.map (homMk F) = CSSpace.homMk F.toCSContFun := by rfl

/-- Faithfulness of `(csbTop, csbCont) ⥤ (csTop, csCont)`. -/
instance instFaithfulToCSSpaceFunctor : toCSSpaceFunctor.{u}.Faithful where
  map_injective {_ _} q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun F₁ F₂ h ↦ by
    exact Quotient.sound ((CSSpace.homMk_eq_iff F₁.toCSContFun F₂.toCSContFun).mp h)

/-- Forgetful functor `(csbTop, csbCont) ⥤ (SetExtIneq, StrExtFun)`. -/
def toSetExtIneqFunctor : CSBSpace.{u} ⥤ SetExtIneqCat.{u} where
  obj X := ⟨⟨X.carrier⟩⟩
  map := Quotient.lift (fun F ↦ SetExtIneqCat.homMk ⟨F.toSetoidFun, F.isStronglyExtensional⟩)
    fun _ _ h ↦ by exact Quotient.sound h
  map_id _ := by rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ by rfl

/-- Faithfulness of `(csbTop, csbCont) ⥤ (SetExtIneq, StrExtFun)`. -/
instance instFaithfulToSetExtIneqFunctor : toSetExtIneqFunctor.{u}.Faithful where
  map_injective {X Y} q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun F₁ F₂ h ↦
    Quotient.sound ((@SetExtIneqCat.homMk_eq_iff ⟨⟨X.carrier⟩⟩ ⟨⟨Y.carrier⟩⟩
      ⟨F₁.toSetoidFun, F₁.isStronglyExtensional⟩
      ⟨F₂.toSetoidFun, F₂.isStronglyExtensional⟩).mp h)

end CSBSpace

/-- Bundled object of `(csbTop, csbPointCont)`, `csb`-spaces with pointwise `csb`-continuous
morphisms (line 4056). -/
@[ext] structure CSBPointContCat : Type (u + 1) where
  /-- The underlying `CSBSpace`. -/
  toCSBSpace : CSBSpace.{u}

namespace CSBPointContCat

/-- Construct an object of `CSBPointContCat` from `(X, ℬ)`. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] (ℬ : CSBase X) : CSBPointContCat.{u} :=
  ⟨CSBSpace.of X ℬ⟩

/-- The category `(csbTop, csbPointCont)` of `csb`-spaces and pointwise `csb`-continuous functions
modulo setoid equivalence in `𝔽(X, Y)` (line 4056). -/
instance instCategory : Category.{u} CSBPointContCat.{u} where
  Hom X Y := Quotient (CSBPointwiseContFun.instSetoid X.toCSBSpace.base Y.toCSBSpace.base)
  id X := Quotient.mk' (CSBPointwiseContFun.id X.toCSBSpace.base)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (CSBPointwiseContFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun f' ↦
    Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  comp_id f := Quotient.inductionOn f fun f' ↦
    Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  assoc f g h := Quotient.inductionOn₃ f g h fun f' g' h' ↦
    Quotient.sound fun x ↦ Setoid.refl (h'.toSetoidFun (g'.toSetoidFun (f'.toSetoidFun x)))

/-- Quotient morphism constructor in `CSBPointContCat`. -/
def homMk {X Y : CSBPointContCat.{u}}
    (F : CSBPointwiseContFun X.toCSBSpace.base Y.toCSBSpace.base) : X ⟶ Y := Quotient.mk' F

theorem id_def (X : CSBPointContCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (CSBPointwiseContFun.id X.toCSBSpace.base) := by rfl

@[simp] theorem homMk_id (X : CSBPointContCat.{u}) :
    homMk (CSBPointwiseContFun.id X.toCSBSpace.base) = (𝟙 X : X ⟶ X) := by rfl

@[simp] theorem homMk_comp {X Y Z : CSBPointContCat.{u}}
    (F : CSBPointwiseContFun X.toCSBSpace.base Y.toCSBSpace.base)
    (G : CSBPointwiseContFun Y.toCSBSpace.base Z.toCSBSpace.base) :
    homMk F ≫ homMk G = homMk (G.comp F) := by rfl

@[simp, grind =] theorem homMk_eq_iff {X Y : CSBPointContCat.{u}}
    (F G : CSBPointwiseContFun X.toCSBSpace.base Y.toCSBSpace.base) :
    homMk F = homMk G ↔ F.toSetoidFun ≈ G.toSetoidFun := Quotient.eq

/-- Faithful forgetful functor `(csbTop, csbPointCont) ⥤ (csbTop, csbCont)` witnessing
`(csbTop, csbPointCont) ≤ (csbTop, csbCont)` (line 4088). -/
def toCSBSpaceFunctor : CSBPointContCat.{u} ⥤ CSBSpace.{u} where
  obj X := X.toCSBSpace
  map := Quotient.lift (fun F ↦ CSBSpace.homMk F.toCSBContFun) fun _ _ h ↦ by exact Quotient.sound h
  map_id _ := by rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ by rfl

@[simp] theorem toCSBSpaceFunctor_obj (X : CSBPointContCat.{u}) :
    toCSBSpaceFunctor.obj X = X.toCSBSpace := by rfl

@[simp] theorem toCSBSpaceFunctor_map_homMk {X Y : CSBPointContCat.{u}}
    (F : CSBPointwiseContFun X.toCSBSpace.base Y.toCSBSpace.base) :
    toCSBSpaceFunctor.map (homMk F) = CSBSpace.homMk F.toCSBContFun := by rfl

/-- Faithfulness of `(csbTop, csbPointCont) ⥤ (csbTop, csbCont)`. -/
instance instFaithfulToCSBSpaceFunctor : toCSBSpaceFunctor.{u}.Faithful where
  map_injective {_ _} q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun F₁ F₂ h ↦ by
    exact Quotient.sound ((CSBSpace.homMk_eq_iff F₁.toCSBContFun F₂.toCSBContFun).mp h)

end CSBPointContCat

/-- Bundled object of `(csbTop, csbUnifCont)`, `csb`-spaces with uniformly `csb`-continuous
morphisms (line 4083). -/
@[ext] structure CSBUnifContCat : Type (u + 1) where
  /-- The underlying `CSBSpace`. -/
  toCSBSpace : CSBSpace.{u}

namespace CSBUnifContCat

/-- Construct an object of `CSBUnifContCat` from `(X, ℬ)`. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] (ℬ : CSBase X) : CSBUnifContCat.{u} :=
  ⟨CSBSpace.of X ℬ⟩

/-- The category `(csbTop, csbUnifCont)` of `csb`-spaces and uniformly `csb`-continuous functions
modulo setoid equivalence in `𝔽(X, Y)` (line 4083). -/
instance instCategory : Category.{u} CSBUnifContCat.{u} where
  Hom X Y := Quotient (CSBUniformContFun.instSetoid X.toCSBSpace.base Y.toCSBSpace.base)
  id X := Quotient.mk' (CSBUniformContFun.id X.toCSBSpace.base)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (CSBUniformContFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun f' ↦
    Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  comp_id f := Quotient.inductionOn f fun f' ↦
    Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  assoc f g h := Quotient.inductionOn₃ f g h fun f' g' h' ↦
    Quotient.sound fun x ↦ Setoid.refl (h'.toSetoidFun (g'.toSetoidFun (f'.toSetoidFun x)))

/-- Quotient morphism constructor in `CSBUnifContCat`. -/
def homMk {X Y : CSBUnifContCat.{u}}
    (F : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base) : X ⟶ Y := Quotient.mk' F

theorem id_def (X : CSBUnifContCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (CSBUniformContFun.id X.toCSBSpace.base) := by rfl

@[simp] theorem homMk_id (X : CSBUnifContCat.{u}) :
    homMk (CSBUniformContFun.id X.toCSBSpace.base) = (𝟙 X : X ⟶ X) := by rfl

@[simp] theorem homMk_comp {X Y Z : CSBUnifContCat.{u}}
    (F : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base)
    (G : CSBUniformContFun Y.toCSBSpace.base Z.toCSBSpace.base) :
    homMk F ≫ homMk G = homMk (G.comp F) := by rfl

@[simp, grind =] theorem homMk_eq_iff {X Y : CSBUnifContCat.{u}}
    (F G : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base) :
    homMk F = homMk G ↔ F.toSetoidFun ≈ G.toSetoidFun := Quotient.eq

/-- Faithful forgetful functor `(csbTop, csbUnifCont) ⥤ (csbTop, csbPointCont)` witnessing
`(csbTop, csbUnifCont) ≤ (csbTop, csbPointCont)` (line 4088). -/
def toPointContFunctor : CSBUnifContCat.{u} ⥤ CSBPointContCat.{u} where
  obj X := ⟨X.toCSBSpace⟩
  map := Quotient.lift (fun F ↦ CSBPointContCat.homMk F.toPointwiseContFun)
    fun _ _ h ↦ by exact Quotient.sound h
  map_id _ := by rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ by rfl

@[simp] theorem toPointContFunctor_obj (X : CSBUnifContCat.{u}) :
    toPointContFunctor.obj X = ⟨X.toCSBSpace⟩ := by rfl

@[simp] theorem toPointContFunctor_map_homMk {X Y : CSBUnifContCat.{u}}
    (F : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base) :
    toPointContFunctor.map (homMk F) = CSBPointContCat.homMk F.toPointwiseContFun := by rfl

/-- Faithfulness of `(csbTop, csbUnifCont) ⥤ (csbTop, csbPointCont)`. -/
instance instFaithfulToPointContFunctor : toPointContFunctor.{u}.Faithful where
  map_injective {X Y} q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun F₁ F₂ h ↦
    Quotient.sound
      ((@CSBPointContCat.homMk_eq_iff ⟨X.toCSBSpace⟩ ⟨Y.toCSBSpace⟩
        F₁.toPointwiseContFun F₂.toPointwiseContFun).mp h)

end CSBUnifContCat

end Papers.arxiv_2312_17095
