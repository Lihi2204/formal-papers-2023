module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v2),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.ExtSubset
public import Papers.arxiv_2312_17095.SwapAlgebra

/-!
# Complemented Subsets

Formalization of Section 4 ("Complemented subsets") of Iosif Petrakis,
"Topologies of open complemented subsets" (`arXiv:2312.17095v2`), covering overlapping and
positively disjoint extensional subsets (`ExtSubset.Overlaps`, `ExtSubset.Disj`), complemented
subsets (`CompSubset`) with their partial order, equivalence, domain, characteristic function, and
tightness/totality notions, empty-disjointness criteria, first-algebra operations,
`CompleteLattice`, canonical zeros/units (`botSubset`, `topSubset`, `oneOf`, `zeroOf`,
`EmptySet`, `CoEmptySet`), complemented preimages and direct images, product laws, and fields of
complemented subsets (`CompField`), together with counterexamples for omitted symmetry/totality/
surjectivity hypotheses and source typos. (Bishop's distributivity and `(D_ℕ) → LPO` are
formalized in `Papers.«arxiv-2312.17095».Distributivity`.)

## Main declarations

* `Papers.«arxiv-2312.17095».ExtSubset.Overlaps`, `Papers.«arxiv-2312.17095».ExtSubset.Disj`,
  `Papers.«arxiv-2312.17095».CompSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.instCompleteLattice`,
  `Papers.«arxiv-2312.17095».CompSubset.dom`, `Papers.«arxiv-2312.17095».CompSubset.chi`,
  `Papers.«arxiv-2312.17095».CompSubset.IsTotal`,
  `Papers.«arxiv-2312.17095».CompSubset.IsOneTight`,
  `Papers.«arxiv-2312.17095».CompSubset.IsZeroTight`,
  `Papers.«arxiv-2312.17095».ExtSubset.toCompSubset`,
  `Papers.«arxiv-2312.17095».CompSubset.isOneTight_iff_pos_isOneTight`.
* `Papers.«arxiv-2312.17095».CompSubset.union`, `Papers.«arxiv-2312.17095».CompSubset.inter`,
  `Papers.«arxiv-2312.17095».CompSubset.iUnion`, `Papers.«arxiv-2312.17095».CompSubset.iInter`,
  `Papers.«arxiv-2312.17095».CompSubset.sUnion`, `Papers.«arxiv-2312.17095».CompSubset.sInter`,
  `Papers.«arxiv-2312.17095».CompSubset.prod`, `Papers.«arxiv-2312.17095».CompSubset.compl`,
  `Papers.«arxiv-2312.17095».CompSubset.sdiff`, `Papers.«arxiv-2312.17095».CompSubset.preimage`,
  `Papers.«arxiv-2312.17095».CompSubset.image`, `Papers.«arxiv-2312.17095».CompField`.
* Errata counterexamples: `Papers.«arxiv-2312.17095».not_toCompSubset_disj_without_symm`,
  `Papers.«arxiv-2312.17095».not_isOneTight_iff_pos_without_symm`,
  `Papers.«arxiv-2312.17095».not_pos_isOneTight_imp_isOneTight`,
  `Papers.«arxiv-2312.17095».not_compl_disj_without_symm`,
  `Papers.«arxiv-2312.17095».not_top_sdiff_eq_self`,
  `Papers.«arxiv-2312.17095».not_image_sUnion_of_empty_without_surjection`,
  `Papers.«arxiv-2312.17095».not_compSubset_image_sInter_of_empty_without_surjection`,
  `Papers.«arxiv-2312.17095».not_prod_sdiff_eq_without_isTotal`.

## Source correspondence

* `main.tex`, Section 4 (`\label{sec: csub}`, lines 2054–2556):
  `\label{def: extapartsubsets}`, `\label{prp: isvoid}`, `\label{def: opers}`,
  `\label{cor: csoperations1}`, `\label{def: union}`, `\label{def: zeros}`, `\label{prp: isswapa1}`,
  `\label{prp: finvproperties}`, `\label{prp: fimageproperties}`, `\label{cor: invimage1}`,
  `\label{prp: emptyprod}`, `\label{prp: complemented4}`, `\label{def: cfield}`,
  `\label{rem: cfield1}`.
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v w

/-! ### Overlapping, disjointness, and empty-disjointness (`prp: isvoid`) -/

namespace ExtSubset

variable {X : Type u}

/-- Two extensional subsets overlap (`A \between B`) if `∃ x ∈ A, ∃ x' ∈ B, x ≈ x'`. -/
def Overlaps [Setoid X] (A B : ExtSubset X) : Prop := ∃ x ∈ A, ∃ x' ∈ B, x ≈ x'
theorem overlaps_def [Setoid X] (A B : ExtSubset X) :
    A.Overlaps B ↔ ∃ x ∈ A, ∃ x' ∈ B, x ≈ x' := Iff.rfl

/-- By extensionality of `A` and `B`, `A.Overlaps B` iff `A` and `B` share a member. -/
theorem overlaps_iff_exists_mem [Setoid X] (A B : ExtSubset X) :
    A.Overlaps B ↔ ∃ x : X, x ∈ A ∧ x ∈ B :=
  ⟨fun ⟨x, hxA, _, hxB, hxx'⟩ ↦ ⟨x, hxA, B.isExt (Setoid.symm hxx') hxB⟩,
   fun ⟨x, hxA, hxB⟩ ↦ ⟨x, hxA, x, hxB, Setoid.refl x⟩⟩

/-- Overlapping is symmetric. -/
theorem Overlaps.symm [Setoid X] {A B : ExtSubset X} (h : A.Overlaps B) : B.Overlaps A :=
  let ⟨x, hxA, x', hx'B, hxx'⟩ := h; ⟨x', hx'B, x, hxA, Setoid.symm hxx'⟩

/-- Two extensional subsets are positively disjoint (`A \Disj B`) when
`∀ x ∈ A, ∀ x' ∈ B, x ≠ᵢ x'`. -/
def Disj [Ineq X] (A B : ExtSubset X) : Prop := ∀ x ∈ A, ∀ x' ∈ B, x ≠ᵢ x'
theorem disj_def [Ineq X] (A B : ExtSubset X) :
    A.Disj B ↔ ∀ x ∈ A, ∀ x' ∈ B, x ≠ᵢ x' := Iff.rfl

/-- Disjointness is downward-closed in both arguments. -/
theorem Disj.mono [Ineq X] {A A' B B' : ExtSubset X}
    (hA : A' ≤ A) (hB : B' ≤ B) (h : A.Disj B) : A'.Disj B' :=
  fun x hx y hy ↦ h x (hA hx) y (hB hy)

/-- Positively disjoint extensional subsets cannot overlap. -/
theorem Disj.not_overlaps [Ineq X] {A B : ExtSubset X} (h : A.Disj B) : ¬ A.Overlaps B :=
  fun ⟨x, hxA, x', hx'B, hxx'⟩ ↦ Ineq.irrefl_of_equiv hxx' (h x hxA x' hx'B)

/-- Under a symmetric inequality, positive disjointness is symmetric. -/
theorem Disj.symm [Ineq X] [IsSymmIneq X] {A B : ExtSubset X} (h : A.Disj B) : B.Disj A :=
  fun x hx y hy ↦ IsSymmIneq.symm (h y hy x hx)

/-- Under a symmetric inequality, `A.Disj B ↔ B.Disj A`. -/
theorem disj_comm [Ineq X] [IsSymmIneq X] (A B : ExtSubset X) : A.Disj B ↔ B.Disj A :=
  ⟨Disj.symm, Disj.symm⟩

/-- Every extensional subset is disjoint from `extEmpty X` (`INT`, via `Ineq.irrefl`). -/
theorem disj_extEmpty [Ineq X] [IsExtIneq X] (A : ExtSubset X) : A.Disj (extEmpty X) :=
  fun _ _ y hy ↦ False.elim (Ineq.irrefl y hy)

/-- Under apartness, every extensional subset is disjoint from `extEmpty X` (`MIN`). -/
theorem disj_extEmpty_of_apartness [Ineq X] [IsExtIneq X] [IsApartness X] (A : ExtSubset X) :
    A.Disj (extEmpty X) := fun x _ _ hy ↦
  (IsCotransIneq.cotrans hy x).elim (fun h ↦ h) (fun h ↦ h)

/-- (`MIN`) If `A.Disj B`, then `A ∩ B ≤ ∅_X`. -/
theorem disj_inter_le_extEmpty [Ineq X] [IsExtIneq X] {A B : ExtSubset X} (h : A.Disj B) :
    A.inter B ≤ extEmpty X := fun x ⟨hxA, hxB⟩ ↦ h x hxA x hxB

/-- (`INT`) `∅_X ≤ A ∩ B` for any extensional subsets `A, B`. -/
theorem extEmpty_le_inter [Ineq X] [IsExtIneq X] (A B : ExtSubset X) :
    extEmpty X ≤ A.inter B := extEmpty_le _

/-- Positively disjoint subsets have empty intersection (`A ∩ B = ∅_X`). -/
theorem disj_inter_eq_extEmpty [Ineq X] [IsExtIneq X] {A B : ExtSubset X} (h : A.Disj B) :
    A.inter B = extEmpty X := le_antisymm (disj_inter_le_extEmpty h) (extEmpty_le_inter A B)

/-- (`MIN`) For a discrete inequality, `A ∩ B ≤ ∅_X` implies `A.Disj B`. -/
theorem disj_of_inter_le_extEmpty_of_discrete [Ineq X] [IsExtIneq X] [IsDiscreteIneq X]
    {A B : ExtSubset X} (h : A.inter B ≤ extEmpty X) : A.Disj B := fun a ha b hb ↦
  (IsDiscreteIneq.discrete a b).elim
    (fun hab ↦ IsExtIneq.ext (Setoid.refl a) hab (h ⟨ha, B.isExt (Setoid.symm hab) hb⟩))
    (fun hab ↦ hab)

/-- (`MIN`) Under apartness (cotransitive and symmetric), `∅_X.Disj A`. -/
theorem extEmpty_disj_of_apartness [Ineq X] [IsExtIneq X] [IsApartness X] (A : ExtSubset X) :
    (extEmpty X).Disj A :=
  fun _ hx y _ ↦ (IsCotransIneq.cotrans hx y).elim IsSymmIneq.symm IsSymmIneq.symm

/-- (`INT`) `∅_X.Disj A` for every extensional subset `A`. -/
theorem extEmpty_disj [Ineq X] [IsExtIneq X] (A : ExtSubset X) : (extEmpty X).Disj A :=
  fun x hx _ _ ↦ False.elim (Ineq.irrefl x hx)

end ExtSubset

/-! ### Complemented subsets (`CompSubset`), order, characteristic function, and tightness -/

/-- A complemented subset `A = (A¹, A⁰)` of a set with an inequality `X`: a pair of positively
disjoint extensional subsets `pos` (`A¹`) and `neg` (`A⁰`). -/
@[ext]
structure CompSubset (X : Type u) [Ineq X] where
  /-- The positive (`1`-)component `A¹`. -/
  pos : ExtSubset X
  /-- The negative (`0`-)component `A⁰`. -/
  neg : ExtSubset X
  /-- Positive disjointness `A¹ ≬ A⁰` with respect to `≠ᵢ`. -/
  disj : pos.Disj neg

namespace CompSubset

section Basic

variable {X : Type u} [Ineq X]

/-- Inclusion partial order on complemented subsets: `A ≤ B ↔ A¹ ≤ B¹ ∧ B⁰ ≤ A⁰`. -/
instance instLE : LE (CompSubset X) where le A B := A.pos ≤ B.pos ∧ B.neg ≤ A.neg
theorem le_def (A B : CompSubset X) : A ≤ B ↔ A.pos ≤ B.pos ∧ B.neg ≤ A.neg := Iff.rfl
@[simp, grind =] theorem le_iff {A B : CompSubset X} :
    A ≤ B ↔ A.pos ≤ B.pos ∧ B.neg ≤ A.neg := Iff.rfl

/-- `PartialOrder` instance on `CompSubset X`. -/
instance instPartialOrder : PartialOrder (CompSubset X) where
  le := (· ≤ ·)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  le_antisymm _ _ h1 h2 := CompSubset.ext (le_antisymm h1.1 h2.1) (le_antisymm h2.2 h1.2)

/-- Bishop-style equality on `CompSubset X`: mutual inclusion `A ≤ B ∧ B ≤ A`. -/
instance instSetoid : Setoid (CompSubset X) where
  r A B := A ≤ B ∧ B ≤ A
  iseqv :=
    ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun h ↦ ⟨h.2, h.1⟩, fun h1 h2 ↦ ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩⟩

theorem equiv_def (A B : CompSubset X) : (A ≈ B) ↔ A ≤ B ∧ B ≤ A := Iff.rfl

/-- Mutual-inclusion equivalence on `CompSubset X` coincides with equality. -/
@[simp, grind =] theorem equiv_iff_eq (A B : CompSubset X) : (A ≈ B) ↔ A = B :=
  ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ h ▸ Setoid.refl A⟩

/-- The domain `dom(A) := A¹ ∪ A⁰` of a complemented subset `A`. -/
def dom (A : CompSubset X) : ExtSubset X := A.pos.union A.neg
theorem dom_def (A : CompSubset X) : A.dom = A.pos.union A.neg := rfl
@[simp, grind =] theorem mem_dom_iff {A : CompSubset X} {x : X} :
    x ∈ A.dom ↔ x ∈ A.pos ∨ x ∈ A.neg := Iff.rfl

/-- The characteristic function `χ_A : dom(A) → Bool`, returning `true` on `A¹` and `false`
on `A⁰`. -/
noncomputable def chi (A : CompSubset X) : SetoidFun ↥A.dom Bool where
  toFun x := by classical exact decide ((x : X) ∈ A.pos)
  map_equiv {x y} hxy := by classical simp [A.pos.mem_congr hxy]

theorem chi_def (A : CompSubset X) (x : ↥A.dom) :
    A.chi x = by classical exact decide ((x : X) ∈ A.pos) := rfl

@[simp] theorem chi_of_mem_pos (A : CompSubset X) {x : ↥A.dom} (hx : (x : X) ∈ A.pos) :
    A.chi x = true := by
  classical
  change decide ((x : X) ∈ A.pos) = true
  simp [hx]

@[simp] theorem chi_of_mem_neg (A : CompSubset X) {x : ↥A.dom} (hx : (x : X) ∈ A.neg) :
    A.chi x = false := by
  classical
  change decide ((x : X) ∈ A.pos) = false
  have hnpos : (x : X) ∉ A.pos := fun hpos ↦ Ineq.irrefl (x : X) (A.disj _ hpos _ hx)
  simp [hnpos]

theorem chi_eq_true_iff (A : CompSubset X) (x : ↥A.dom) : A.chi x = true ↔ (x : X) ∈ A.pos := by
  classical
  change decide ((x : X) ∈ A.pos) = true ↔ (x : X) ∈ A.pos
  simp

theorem chi_eq_false_iff (A : CompSubset X) (x : ↥A.dom) : A.chi x = false ↔ (x : X) ∈ A.neg := by
  constructor
  · intro h
    refine (A.mem_dom_iff.mp x.2).resolve_left fun hp ↦ ?_
    have ht : A.chi x = true := A.chi_of_mem_pos hp
    rw [h] at ht; cases ht
  · exact fun hn ↦ A.chi_of_mem_neg hn

/-- `A` is inhabited if `A¹` is inhabited (`∃ x, x ∈ A¹`). -/
def IsInhabited (A : CompSubset X) : Prop := ∃ x : X, x ∈ A.pos
theorem isInhabited_def (A : CompSubset X) : A.IsInhabited ↔ ∃ x : X, x ∈ A.pos := Iff.rfl

/-- `A` is coinhabited if `A⁰` is inhabited (`∃ x, x ∈ A⁰`). -/
def IsCoinhabited (A : CompSubset X) : Prop := ∃ x : X, x ∈ A.neg
theorem isCoinhabited_def (A : CompSubset X) : A.IsCoinhabited ↔ ∃ x : X, x ∈ A.neg := Iff.rfl

/-- `A` is total if `dom(A) = univ X`. -/
def IsTotal (A : CompSubset X) : Prop := A.dom = ExtSubset.univ X
theorem isTotal_def (A : CompSubset X) : A.IsTotal ↔ A.dom = ExtSubset.univ X := Iff.rfl
theorem isTotal_iff_equiv_univ (A : CompSubset X) : A.IsTotal ↔ A.dom ≈ ExtSubset.univ X :=
  (ExtSubset.equiv_iff_eq _ _).symm
theorem isTotal_iff_forall (A : CompSubset X) : A.IsTotal ↔ ∀ x : X, x ∈ A.pos ∨ x ∈ A.neg :=
  ⟨fun h x ↦ by have hx := ExtSubset.mem_univ x; rw [← h] at hx; exact hx,
   fun h ↦ by ext x; simp [h x]⟩

/-- `A` is `1`-tight if `∀ x, x ∉ A¹ → x ∈ A⁰` (equivalently `(A¹)^c ≤ A⁰`). -/
def IsOneTight (A : CompSubset X) : Prop := ∀ x : X, x ∉ A.pos → x ∈ A.neg
theorem isOneTight_def (A : CompSubset X) :
    A.IsOneTight ↔ ∀ x : X, x ∉ A.pos → x ∈ A.neg := Iff.rfl
theorem isOneTight_iff_compl_le (A : CompSubset X) : A.IsOneTight ↔ A.pos.compl ≤ A.neg :=
  ⟨fun h _ hx ↦ h _ (ExtSubset.mem_compl_iff.mp hx),
   fun h _ hx ↦ h (ExtSubset.mem_compl_iff.mpr hx)⟩

/-- `A` is `0`-tight if `∀ x, x ∉ A⁰ → x ∈ A¹` (equivalently `(A⁰)^c ≤ A¹`). -/
def IsZeroTight (A : CompSubset X) : Prop := ∀ x : X, x ∉ A.neg → x ∈ A.pos
theorem isZeroTight_def (A : CompSubset X) :
    A.IsZeroTight ↔ ∀ x : X, x ∉ A.neg → x ∈ A.pos := Iff.rfl
theorem isZeroTight_iff_compl_le (A : CompSubset X) : A.IsZeroTight ↔ A.neg.compl ≤ A.pos :=
  ⟨fun h _ hx ↦ h _ (ExtSubset.mem_compl_iff.mp hx),
   fun h _ hx ↦ h (ExtSubset.mem_compl_iff.mpr hx)⟩

end Basic

end CompSubset

/-- Embedding `\boldsymbol{\mu}(A) := (A, A^{≠_X})` of an extensional subset into complemented
subsets, requiring `[IsSymmIneq X]` so `A ≬ A^{≠_X}`. -/
def ExtSubset.toCompSubset {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    (A : ExtSubset X) : CompSubset X where
  pos := A
  neg := A.ineqCompl
  disj _ hx _ hy := IsSymmIneq.symm (ExtSubset.mem_ineqCompl_iff.mp hy _ hx)

@[simp, grind =] theorem ExtSubset.toCompSubset_pos {X : Type u} [Ineq X] [IsExtIneq X]
    [IsSymmIneq X] (A : ExtSubset X) : A.toCompSubset.pos = A := rfl
@[simp, grind =] theorem ExtSubset.toCompSubset_neg {X : Type u} [Ineq X] [IsExtIneq X]
    [IsSymmIneq X] (A : ExtSubset X) : A.toCompSubset.neg = A.ineqCompl := rfl

/-- `1`-tightness of `\boldsymbol{\mu}(A)` coincides with `1`-tightness of `A`. -/
theorem ExtSubset.toCompSubset_isOneTight_iff {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    (A : ExtSubset X) : A.toCompSubset.IsOneTight ↔ A.IsOneTight := by
  rw [CompSubset.isOneTight_iff_compl_le, ExtSubset.isOneTight_def]; rfl

namespace CompSubset

section TightnessSymm

variable {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]

/-- Under symmetry, `A⁰ ≤ (A¹)^{≠_X}` for every complemented subset `A`. -/
theorem neg_le_pos_ineqCompl (A : CompSubset X) : A.neg ≤ A.pos.ineqCompl :=
  fun _ hx _ hy ↦ IsSymmIneq.symm (A.disj _ hy _ hx)

/-- If `A` is `1`-tight, then `A¹` is `1`-tight (`A.pos.IsOneTight`). -/
theorem IsOneTight.pos_isOneTight {A : CompSubset X} (h : A.IsOneTight) : A.pos.IsOneTight :=
  ((isOneTight_iff_compl_le A).mp h).trans (neg_le_pos_ineqCompl A)

/-- Any `1`-tight complemented subset satisfies `A = \boldsymbol{\mu}(A¹)`. -/
theorem IsOneTight.eq_toCompSubset {A : CompSubset X} (h : A.IsOneTight) :
    A = A.pos.toCompSubset :=
  CompSubset.ext rfl <| le_antisymm (neg_le_pos_ineqCompl A) <|
    (ExtSubset.ineqCompl_le_compl A.pos).trans ((isOneTight_iff_compl_le A).mp h)

/-- Under `[IsExtIneq X] [IsSymmIneq X]`, `A` is `1`-tight iff `A¹` is `1`-tight and
`A = \boldsymbol{\mu}(A¹)`. -/
theorem isOneTight_iff_pos_isOneTight (A : CompSubset X) :
    A.IsOneTight ↔ A.pos.IsOneTight ∧ A = A.pos.toCompSubset :=
  ⟨fun h ↦ ⟨h.pos_isOneTight, h.eq_toCompSubset⟩,
   fun ⟨hpos, heq⟩ ↦ heq ▸ (ExtSubset.toCompSubset_isOneTight_iff A.pos).mpr hpos⟩

end TightnessSymm

/-! ### Operations, complementation, and `def: union` -/

section Operations

variable {X : Type u} {Y : Type v}

/-- Binary union `A ∪ B := (A¹ ∪ B¹, A⁰ ∩ B⁰)` of complemented subsets. -/
def union [Ineq X] (A B : CompSubset X) : CompSubset X where
  pos := A.pos.union B.pos
  neg := A.neg.inter B.neg
  disj x hx y hy := hx.elim (fun hA ↦ A.disj x hA y hy.1) (fun hB ↦ B.disj x hB y hy.2)

/-- Binary intersection `A ∩ B := (A¹ ∩ B¹, A⁰ ∪ B⁰)` of complemented subsets. -/
def inter [Ineq X] (A B : CompSubset X) : CompSubset X where
  pos := A.pos.inter B.pos
  neg := A.neg.union B.neg
  disj x hx y hy := hy.elim (fun hA ↦ A.disj x hx.1 y hA) (fun hB ↦ B.disj x hx.2 y hB)

/-- Indexed union `⋃ i, f i := (⋃ i, (f i)¹, ⋂ i, (f i)⁰)` of complemented subsets. -/
def iUnion [Ineq X] {I : Sort v} (f : I → CompSubset X) : CompSubset X where
  pos := ExtSubset.iUnion fun i ↦ (f i).pos
  neg := ExtSubset.iInter fun i ↦ (f i).neg
  disj x hx y hy :=
    let ⟨i, hxi⟩ := ExtSubset.mem_iUnion_iff.mp hx
    (f i).disj x hxi y (ExtSubset.mem_iInter_iff.mp hy i)

/-- Indexed intersection `⋂ i, f i := (⋂ i, (f i)¹, ⋃ i, (f i)⁰)` of complemented subsets. -/
def iInter [Ineq X] {I : Sort v} (f : I → CompSubset X) : CompSubset X where
  pos := ExtSubset.iInter fun i ↦ (f i).pos
  neg := ExtSubset.iUnion fun i ↦ (f i).neg
  disj x hx y hy :=
    let ⟨i, hyi⟩ := ExtSubset.mem_iUnion_iff.mp hy
    (f i).disj x (ExtSubset.mem_iInter_iff.mp hx i) y hyi

/-- Product `A × C := (A¹ × C¹, (A⁰ × Y) ∪ (X × C⁰))` of complemented subsets. -/
def prod [Ineq X] [Ineq Y] (A : CompSubset X) (C : CompSubset Y) : CompSubset (X × Y) where
  pos := A.pos.prod C.pos
  neg := (A.neg.prod (ExtSubset.univ Y)).union ((ExtSubset.univ X).prod C.neg)
  disj p hp q hq :=
    let ⟨hp1, hp2⟩ := ExtSubset.mem_prod_iff.mp hp
    hq.elim (fun h ↦ Or.inl (A.disj p.1 hp1 q.1 (ExtSubset.mem_prod_iff.mp h).1))
      (fun h ↦ Or.inr (C.disj p.2 hp2 q.2 (ExtSubset.mem_prod_iff.mp h).2))

@[simp, grind =] theorem pos_union [Ineq X] (A B : CompSubset X) :
    (A.union B).pos = A.pos.union B.pos := rfl
@[simp, grind =] theorem neg_union [Ineq X] (A B : CompSubset X) :
    (A.union B).neg = A.neg.inter B.neg := rfl
@[simp, grind =] theorem pos_inter [Ineq X] (A B : CompSubset X) :
    (A.inter B).pos = A.pos.inter B.pos := rfl
@[simp, grind =] theorem neg_inter [Ineq X] (A B : CompSubset X) :
    (A.inter B).neg = A.neg.union B.neg := rfl
@[simp, grind =] theorem pos_iUnion [Ineq X] {I : Sort v} (f : I → CompSubset X) :
    (iUnion f).pos = ExtSubset.iUnion fun i ↦ (f i).pos := rfl
@[simp, grind =] theorem neg_iUnion [Ineq X] {I : Sort v} (f : I → CompSubset X) :
    (iUnion f).neg = ExtSubset.iInter fun i ↦ (f i).neg := rfl
@[simp, grind =] theorem pos_iInter [Ineq X] {I : Sort v} (f : I → CompSubset X) :
    (iInter f).pos = ExtSubset.iInter fun i ↦ (f i).pos := rfl
@[simp, grind =] theorem neg_iInter [Ineq X] {I : Sort v} (f : I → CompSubset X) :
    (iInter f).neg = ExtSubset.iUnion fun i ↦ (f i).neg := rfl
@[simp, grind =] theorem pos_prod [Ineq X] [Ineq Y] (A : CompSubset X) (C : CompSubset Y) :
    (A.prod C).pos = A.pos.prod C.pos := rfl
@[simp, grind =] theorem neg_prod [Ineq X] [Ineq Y] (A : CompSubset X) (C : CompSubset Y) :
    (A.prod C).neg = (A.neg.prod (ExtSubset.univ Y)).union ((ExtSubset.univ X).prod C.neg) := rfl

/-- Over `Bool`, indexed union coincides with binary union. -/
theorem iUnion_bool_eq [Ineq X] (f : Bool → CompSubset X) :
    iUnion f = (f false).union (f true) := by ext x <;> simp [Bool.exists_bool, Bool.forall_bool]

/-- Over `Bool`, indexed intersection coincides with binary intersection. -/
theorem iInter_bool_eq [Ineq X] (f : Bool → CompSubset X) :
    iInter f = (f false).inter (f true) := by ext x <;> simp [Bool.exists_bool, Bool.forall_bool]

/-- Complement `-A := (A⁰, A¹)` of a complemented subset, requiring `[IsSymmIneq X]`. -/
def compl [Ineq X] [IsSymmIneq X] (A : CompSubset X) : CompSubset X := ⟨A.neg, A.pos, A.disj.symm⟩
@[simp, grind =] theorem pos_compl [Ineq X] [IsSymmIneq X] (A : CompSubset X) :
    A.compl.pos = A.neg := rfl
@[simp, grind =] theorem neg_compl [Ineq X] [IsSymmIneq X] (A : CompSubset X) :
    A.compl.neg = A.pos := rfl

/-- Relative difference `A - B := A ∩ (-B)` of complemented subsets, requiring `[IsSymmIneq X]`. -/
def sdiff [Ineq X] [IsSymmIneq X] (A B : CompSubset X) : CompSubset X := A.inter B.compl
instance instSDiff [Ineq X] [IsSymmIneq X] : SDiff (CompSubset X) := ⟨sdiff⟩
theorem sdiff_eq [Ineq X] [IsSymmIneq X] (A B : CompSubset X) : A \ B = A.sdiff B := rfl
@[simp, grind =] theorem pos_sdiff [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A.sdiff B).pos = A.pos.inter B.neg := rfl
@[simp, grind =] theorem neg_sdiff [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A.sdiff B).neg = A.neg.union B.pos := rfl
@[simp, grind =] theorem pos_sdiff_op [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A \ B).pos = A.pos.inter B.neg := rfl
@[simp, grind =] theorem neg_sdiff_op [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A \ B).neg = A.neg.union B.pos := rfl

/-- Inclusion antitonicity of complementation: `A ≤ B ↔ -B ≤ -A`. -/
theorem le_iff_compl_le_compl [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    A ≤ B ↔ B.compl ≤ A.compl := by simp only [le_iff, pos_compl, neg_compl]; exact and_comm

/-- Involution of complementation: `-(-A) = A`. -/
@[simp, grind =] theorem compl_compl [Ineq X] [IsSymmIneq X] (A : CompSubset X) :
    A.compl.compl = A := rfl
/-- De Morgan law for union: `-(A ∪ B) = (-A) ∩ (-B)`. -/
theorem compl_union [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A.union B).compl = A.compl.inter B.compl := rfl
/-- De Morgan law for intersection: `-(A ∩ B) = (-A) ∪ (-B)`. -/
theorem compl_inter [Ineq X] [IsSymmIneq X] (A B : CompSubset X) :
    (A.inter B).compl = A.compl.union B.compl := rfl

/-- Projection map `A ↦ A¹` as a `SetoidFun (CompSubset X) (ExtSubset X)`. -/
def posMap [Ineq X] : SetoidFun (CompSubset X) (ExtSubset X) :=
  ⟨CompSubset.pos, fun h ↦
    (ExtSubset.equiv_iff_eq _ _).mpr (congrArg CompSubset.pos ((equiv_iff_eq _ _).mp h))⟩

/-- Projection map `A ↦ A⁰` as a `SetoidFun (CompSubset X) (ExtSubset X)`. -/
def negMap [Ineq X] : SetoidFun (CompSubset X) (ExtSubset X) :=
  ⟨CompSubset.neg, fun h ↦
    (ExtSubset.equiv_iff_eq _ _).mpr (congrArg CompSubset.neg ((equiv_iff_eq _ _).mp h))⟩

@[simp, grind =] theorem posMap_apply [Ineq X] (A : CompSubset X) : posMap A = A.pos := rfl
@[simp, grind =] theorem negMap_apply [Ineq X] (A : CompSubset X) : negMap A = A.neg := rfl

/-- The positive component family `ℱ¹ := {X_P | ∃ X_Q, (X_P, X_Q) ∈ ℱ}` of `ℱ`. -/
def posColl [Ineq X] (ℱ : ExtSubset (CompSubset X)) : ExtSubset (ExtSubset X) :=
  ExtSubset.image posMap ℱ
/-- The negative component family `ℱ⁰ := {X_Q | ∃ X_P, (X_P, X_Q) ∈ ℱ}` of `ℱ`. -/
def negColl [Ineq X] (ℱ : ExtSubset (CompSubset X)) : ExtSubset (ExtSubset X) :=
  ExtSubset.image negMap ℱ

theorem mem_posColl_iff [Ineq X] (ℱ : ExtSubset (CompSubset X)) (P : ExtSubset X) :
    P ∈ posColl ℱ ↔ ∃ A ∈ ℱ, A.pos = P := by
  simp only [posColl, ExtSubset.mem_image_iff, posMap_apply, ExtSubset.equiv_iff_eq]
theorem mem_negColl_iff [Ineq X] (ℱ : ExtSubset (CompSubset X)) (Q : ExtSubset X) :
    Q ∈ negColl ℱ ↔ ∃ A ∈ ℱ, A.neg = Q := by
  simp only [negColl, ExtSubset.mem_image_iff, negMap_apply, ExtSubset.equiv_iff_eq]

/-- Extensionality of the first-coordinate projection predicate `F¹` on `ExtSubset X`. -/
theorem isExtProp_posColl [Ineq X] (ℱ : ExtSubset (CompSubset X)) :
    IsExtProp (fun P : ExtSubset X ↦ P ∈ posColl ℱ) := (posColl ℱ).isExtProp_mem
/-- Extensionality of the second-coordinate projection predicate `F⁰` on `ExtSubset X`. -/
theorem isExtProp_negColl [Ineq X] (ℱ : ExtSubset (CompSubset X)) :
    IsExtProp (fun Q : ExtSubset X ↦ Q ∈ negColl ℱ) := (negColl ℱ).isExtProp_mem

/-- Union `⋃ ℱ := (⋃ ℱ¹, ⋂ ℱ⁰)` of an extensional collection of complemented subsets. -/
def sUnion [Ineq X] (ℱ : ExtSubset (CompSubset X)) : CompSubset X where
  pos := ExtSubset.sUnion (posColl ℱ)
  neg := ExtSubset.sInter (negColl ℱ)
  disj x hx y hy := by
    rcases ExtSubset.mem_sUnion_iff.mp hx with ⟨P, hP, hxP⟩
    rcases (mem_posColl_iff ℱ P).mp hP with ⟨A, hA, rfl⟩
    exact A.disj x hxP y
      (ExtSubset.mem_sInter_iff.mp hy A.neg ((mem_negColl_iff ℱ A.neg).mpr ⟨A, hA, rfl⟩))

/-- Intersection `⋂ ℱ := (⋂ ℱ¹, ⋃ ℱ⁰)` of an extensional collection of complemented subsets. -/
def sInter [Ineq X] (ℱ : ExtSubset (CompSubset X)) : CompSubset X where
  pos := ExtSubset.sInter (posColl ℱ)
  neg := ExtSubset.sUnion (negColl ℱ)
  disj x hx y hy := by
    rcases ExtSubset.mem_sUnion_iff.mp hy with ⟨Q, hQ, hyQ⟩
    rcases (mem_negColl_iff ℱ Q).mp hQ with ⟨A, hA, rfl⟩
    exact A.disj x
      (ExtSubset.mem_sInter_iff.mp hx A.pos ((mem_posColl_iff ℱ A.pos).mpr ⟨A, hA, rfl⟩)) y hyQ

theorem pos_sUnion [Ineq X] (ℱ : ExtSubset (CompSubset X)) :
    (sUnion ℱ).pos = ExtSubset.sUnion (posColl ℱ) := rfl
theorem neg_sUnion [Ineq X] (ℱ : ExtSubset (CompSubset X)) :
    (sUnion ℱ).neg = ExtSubset.sInter (negColl ℱ) := rfl
theorem pos_sInter [Ineq X] (ℱ : ExtSubset (CompSubset X)) :
    (sInter ℱ).pos = ExtSubset.sInter (posColl ℱ) := rfl
theorem neg_sInter [Ineq X] (ℱ : ExtSubset (CompSubset X)) :
    (sInter ℱ).neg = ExtSubset.sUnion (negColl ℱ) := rfl

@[simp, grind =] theorem mem_pos_sUnion [Ineq X] {ℱ : ExtSubset (CompSubset X)} {x : X} :
    x ∈ (sUnion ℱ).pos ↔ ∃ A ∈ ℱ, x ∈ A.pos := by
  rw [pos_sUnion, ExtSubset.mem_sUnion_iff]
  exact ⟨fun ⟨_, hP, hxP⟩ ↦ let ⟨A, hA, h⟩ := (mem_posColl_iff ℱ _).mp hP; ⟨A, hA, h ▸ hxP⟩,
   fun ⟨A, hA, hxA⟩ ↦ ⟨A.pos, (mem_posColl_iff ℱ A.pos).mpr ⟨A, hA, rfl⟩, hxA⟩⟩

@[simp, grind =] theorem mem_neg_sUnion [Ineq X] {ℱ : ExtSubset (CompSubset X)} {x : X} :
    x ∈ (sUnion ℱ).neg ↔ ∀ A ∈ ℱ, x ∈ A.neg := by
  rw [neg_sUnion, ExtSubset.mem_sInter_iff]
  exact ⟨fun h A hA ↦ h A.neg ((mem_negColl_iff ℱ A.neg).mpr ⟨A, hA, rfl⟩),
   fun h _ hQ ↦ let ⟨A, hA, heq⟩ := (mem_negColl_iff ℱ _).mp hQ; heq ▸ h A hA⟩

@[simp, grind =] theorem mem_pos_sInter [Ineq X] {ℱ : ExtSubset (CompSubset X)} {x : X} :
    x ∈ (sInter ℱ).pos ↔ ∀ A ∈ ℱ, x ∈ A.pos := by
  rw [pos_sInter, ExtSubset.mem_sInter_iff]
  exact ⟨fun h A hA ↦ h A.pos ((mem_posColl_iff ℱ A.pos).mpr ⟨A, hA, rfl⟩),
   fun h _ hP ↦ let ⟨A, hA, heq⟩ := (mem_posColl_iff ℱ _).mp hP; heq ▸ h A hA⟩

@[simp, grind =] theorem mem_neg_sInter [Ineq X] {ℱ : ExtSubset (CompSubset X)} {x : X} :
    x ∈ (sInter ℱ).neg ↔ ∃ A ∈ ℱ, x ∈ A.neg := by
  rw [neg_sInter, ExtSubset.mem_sUnion_iff]
  exact ⟨fun ⟨_, hQ, hxQ⟩ ↦ let ⟨A, hA, h⟩ := (mem_negColl_iff ℱ _).mp hQ; ⟨A, hA, h ▸ hxQ⟩,
   fun ⟨A, hA, hxA⟩ ↦ ⟨A.neg, (mem_negColl_iff ℱ A.neg).mpr ⟨A, hA, rfl⟩, hxA⟩⟩

end Operations

end CompSubset

/-- Corollary (`cor: csoperations1`(i)): if `A ≤ B` and `A ≤ C`, then `A ≤ B ∩ C`. -/
theorem compSubset_le_inter {X : Type u} [Ineq X] {A B C : CompSubset X}
    (hAB : A ≤ B) (hAC : A ≤ C) : A ≤ B.inter C :=
  ⟨fun _ hx ↦ ⟨hAB.1 hx, hAC.1 hx⟩, fun _ hx ↦ hx.elim (fun hB ↦ hAB.2 hB) (fun hC ↦ hAC.2 hC)⟩

/-- Corollary (`cor: csoperations1`(ii)): if `B ≤ f i`, then `B ≤ ⋃ i, f i`. -/
theorem compSubset_le_iUnion {X : Type u} [Ineq X] {I : Sort v} {B : CompSubset X}
    {f : I → CompSubset X} (i : I) (h : B ≤ f i) : B ≤ CompSubset.iUnion f :=
  ⟨fun _ hx ↦ ExtSubset.mem_iUnion_iff.mpr ⟨i, h.1 hx⟩,
   fun _ hy ↦ h.2 (ExtSubset.mem_iInter_iff.mp hy i)⟩

/-- Membership inclusion for `CompSubset.sUnion`: if `A ∈ ℱ` and `B ≤ A`, then `B ≤ ⋃ ℱ`. -/
theorem compSubset_le_sUnion {X : Type u} [Ineq X] {B A : CompSubset X}
    {ℱ : ExtSubset (CompSubset X)} (hA : A ∈ ℱ) (hBA : B ≤ A) : B ≤ CompSubset.sUnion ℱ :=
  ⟨fun _ hx ↦ CompSubset.mem_pos_sUnion.mpr ⟨A, hA, hBA.1 hx⟩,
   fun _ hy ↦ hBA.2 (CompSubset.mem_neg_sUnion.mp hy A hA)⟩

/-! ### Canonical zeros/units (`def: zeros`), `CompleteLattice`, and `prp: isswapa1` -/

namespace CompSubset

/-- The bottom complemented subset `0_X := (∅_X, X)` of `X`. -/
def botSubset (X : Type u) [Ineq X] [IsExtIneq X] : CompSubset X :=
  ⟨ExtSubset.extEmpty X, ExtSubset.univ X, ExtSubset.extEmpty_disj _⟩
/-- The top complemented subset `1_X := (X, ∅_X)` of `X`. -/
def topSubset (X : Type u) [Ineq X] [IsExtIneq X] : CompSubset X :=
  ⟨ExtSubset.univ X, ExtSubset.extEmpty X, ExtSubset.disj_extEmpty _⟩

/-- The extensional collection `Empty(X) := {A ∈ E^\Disj(X) | A¹ = ∅_X}`. -/
def EmptySet (X : Type u) [Ineq X] [IsExtIneq X] : ExtSubset (CompSubset X) :=
  ⟨{A : CompSubset X | A.pos = ExtSubset.extEmpty X},
   fun hAB hA ↦ by rw [← (equiv_iff_eq _ _).mp hAB]; exact hA⟩

/-- The extensional collection `coEmpty(X) := {A ∈ E^\Disj(X) | A⁰ = ∅_X}`. -/
def CoEmptySet (X : Type u) [Ineq X] [IsExtIneq X] : ExtSubset (CompSubset X) :=
  ⟨{A : CompSubset X | A.neg = ExtSubset.extEmpty X},
   fun hAB hA ↦ by rw [← (equiv_iff_eq _ _).mp hAB]; exact hA⟩

/-- Domain invariance under complementation: `dom(-A) = dom(A)`. -/
theorem dom_compl {X : Type u} [Ineq X] [IsSymmIneq X] (A : CompSubset X) : A.compl.dom = A.dom :=
  by ext x; simp [or_comm]

section ZerosAndLattice

variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- The local unit `1_A := (dom(A), ∅_X)` associated to a complemented subset `A`. -/
def oneOf (A : CompSubset X) : CompSubset X :=
  ⟨A.dom, ExtSubset.extEmpty X, ExtSubset.disj_extEmpty _⟩
/-- The local zero `0_A := (∅_X, dom(A))` associated to a complemented subset `A`. -/
def zeroOf (A : CompSubset X) : CompSubset X :=
  ⟨ExtSubset.extEmpty X, A.dom, ExtSubset.extEmpty_disj _⟩

@[simp, grind =] theorem pos_botSubset : (botSubset X).pos = ExtSubset.extEmpty X := rfl
@[simp, grind =] theorem neg_botSubset : (botSubset X).neg = ExtSubset.univ X := rfl
@[simp, grind =] theorem pos_topSubset : (topSubset X).pos = ExtSubset.univ X := rfl
@[simp, grind =] theorem neg_topSubset : (topSubset X).neg = ExtSubset.extEmpty X := rfl
@[simp, grind =] theorem pos_oneOf (A : CompSubset X) : A.oneOf.pos = A.dom := rfl
@[simp, grind =] theorem neg_oneOf (A : CompSubset X) : A.oneOf.neg = ExtSubset.extEmpty X := rfl
@[simp, grind =] theorem pos_zeroOf (A : CompSubset X) : A.zeroOf.pos = ExtSubset.extEmpty X := rfl
@[simp, grind =] theorem neg_zeroOf (A : CompSubset X) : A.zeroOf.neg = A.dom := rfl
@[simp, grind =] theorem mem_EmptySet_iff {A : CompSubset X} :
    A ∈ EmptySet X ↔ A.pos = ExtSubset.extEmpty X := Iff.rfl
@[simp, grind =] theorem mem_CoEmptySet_iff {A : CompSubset X} :
    A ∈ CoEmptySet X ↔ A.neg = ExtSubset.extEmpty X := Iff.rfl

instance instMax : Max (CompSubset X) := ⟨union⟩
instance instMin : Min (CompSubset X) := ⟨inter⟩
instance instTop : Top (CompSubset X) := ⟨topSubset X⟩
instance instBot : Bot (CompSubset X) := ⟨botSubset X⟩

instance instSupSet : SupSet (CompSubset X) where
  sSup S := ⟨sSup (pos '' S), sInf (neg '' S), fun x hx y hy ↦ by
    rcases ExtSubset.mem_sSup.mp hx with ⟨P, ⟨A, hAS, rfl⟩, hxA⟩
    exact A.disj x hxA y (ExtSubset.mem_sInf.mp hy A.neg ⟨A, hAS, rfl⟩)⟩

instance instInfSet : InfSet (CompSubset X) where
  sInf S := ⟨sInf (pos '' S), sSup (neg '' S), fun x hx y hy ↦ by
    rcases ExtSubset.mem_sSup.mp hy with ⟨Q, ⟨A, hAS, rfl⟩, hyA⟩
    exact A.disj x (ExtSubset.mem_sInf.mp hx A.pos ⟨A, hAS, rfl⟩) y hyA⟩

/-- `CompleteLattice` instance on `CompSubset X` with `⊥ = botSubset X` and `⊤ = topSubset X`. -/
instance instCompleteLattice : CompleteLattice (CompSubset X) where
  toPartialOrder := instPartialOrder
  sup := union; le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h1 h2 := ⟨sup_le h1.1 h2.1, le_inf h1.2 h2.2⟩
  inf := inter; inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h1 h2 := ⟨le_inf h1.1 h2.1, sup_le h1.2 h2.2⟩
  sSup := sSup
  isLUB_sSup _ := ⟨fun A hA ↦ ⟨le_sSup ⟨A, hA, rfl⟩, sInf_le ⟨A, hA, rfl⟩⟩,
    fun _ h ↦ ⟨sSup_le fun _ ⟨_, hA, heq⟩ ↦ heq ▸ (h hA).1,
      le_sInf fun _ ⟨_, hA, heq⟩ ↦ heq ▸ (h hA).2⟩⟩
  sInf := sInf
  isGLB_sInf _ := ⟨fun A hA ↦ ⟨sInf_le ⟨A, hA, rfl⟩, le_sSup ⟨A, hA, rfl⟩⟩,
    fun _ h ↦ ⟨le_sInf fun _ ⟨_, hA, heq⟩ ↦ heq ▸ (h hA).1,
      sSup_le fun _ ⟨_, hA, heq⟩ ↦ heq ▸ (h hA).2⟩⟩
  top := topSubset X; le_top A := ⟨ExtSubset.le_univ A.pos, ExtSubset.extEmpty_le A.neg⟩
  bot := botSubset X; bot_le A := ⟨ExtSubset.extEmpty_le A.pos, ExtSubset.le_univ A.neg⟩

omit [IsExtIneq X] in @[simp, grind =] theorem pos_sup (A B : CompSubset X) :
    (A ⊔ B).pos = A.pos.union B.pos := rfl
omit [IsExtIneq X] in @[simp, grind =] theorem neg_sup (A B : CompSubset X) :
    (A ⊔ B).neg = A.neg.inter B.neg := rfl
omit [IsExtIneq X] in @[simp, grind =] theorem pos_inf (A B : CompSubset X) :
    (A ⊓ B).pos = A.pos.inter B.pos := rfl
omit [IsExtIneq X] in @[simp, grind =] theorem neg_inf (A B : CompSubset X) :
    (A ⊓ B).neg = A.neg.union B.neg := rfl
@[simp, grind =] theorem pos_top : (⊤ : CompSubset X).pos = ExtSubset.univ X := rfl
@[simp, grind =] theorem neg_top : (⊤ : CompSubset X).neg = ExtSubset.extEmpty X := rfl
@[simp, grind =] theorem pos_bot : (⊥ : CompSubset X).pos = ExtSubset.extEmpty X := rfl
@[simp, grind =] theorem neg_bot : (⊥ : CompSubset X).neg = ExtSubset.univ X := rfl
omit [IsExtIneq X] in theorem sup_eq_union (A B : CompSubset X) : A ⊔ B = A.union B := rfl
omit [IsExtIneq X] in theorem inf_eq_inter (A B : CompSubset X) : A ⊓ B = A.inter B := rfl
theorem top_eq_topSubset : (⊤ : CompSubset X) = topSubset X := rfl
theorem bot_eq_botSubset : (⊥ : CompSubset X) = botSubset X := rfl

/-- `prp: isswapa1`(i): `0_X` is the bottom element of `CompSubset X`. -/
theorem botSubset_le (A : CompSubset X) : botSubset X ≤ A := bot_le (a := A)
/-- `prp: isswapa1`(i): `1_X` is the top element of `CompSubset X`. -/
theorem le_topSubset (A : CompSubset X) : A ≤ topSubset X := le_top (a := A)
/-- `prp: isswapa1`(ii): `-0_X = 1_X`. -/
theorem compl_botSubset [IsSymmIneq X] : (botSubset X).compl = topSubset X := rfl
/-- `prp: isswapa1`(ii): `-0_A = 1_A`. -/
theorem compl_zeroOf [IsSymmIneq X] (A : CompSubset X) : A.zeroOf.compl = A.oneOf := rfl
/-- Dual identity `-1_X = 0_X`. -/
theorem compl_topSubset [IsSymmIneq X] : (topSubset X).compl = botSubset X := rfl
/-- Dual identity `-1_A = 0_A`. -/
theorem compl_oneOf [IsSymmIneq X] (A : CompSubset X) : A.oneOf.compl = A.zeroOf := rfl
/-- `prp: isswapa1`(iii): `A ∪ (-A) = 1_A`. -/
theorem union_compl [IsSymmIneq X] (A : CompSubset X) : A.union A.compl = A.oneOf :=
  CompSubset.ext rfl (by simpa using ExtSubset.disj_inter_eq_extEmpty A.disj.symm)
/-- `prp: isswapa1`(iii): `A ∩ (-A) = 0_A`. -/
theorem inter_compl [IsSymmIneq X] (A : CompSubset X) : A.inter A.compl = A.zeroOf :=
  CompSubset.ext (by simpa using ExtSubset.disj_inter_eq_extEmpty A.disj) (by ext x; simp [or_comm])
/-- `prp: isswapa1`(iv): `0_X ∪ A = A`. -/
theorem botSubset_union (A : CompSubset X) : (botSubset X).union A = A := by ext x <;> simp
/-- `prp: isswapa1`(iv): `0_A ∪ A = A`. -/
theorem zeroOf_union (A : CompSubset X) : A.zeroOf.union A = A := by ext x <;> simp; tauto
/-- `prp: isswapa1`(v): `0_X ∩ A = 0_X`. -/
theorem botSubset_inter (A : CompSubset X) : (botSubset X).inter A = botSubset X := by
  ext x <;> simp
/-- `prp: isswapa1`(v): `0_A ∩ A = 0_A`. -/
theorem zeroOf_inter (A : CompSubset X) : A.zeroOf.inter A = A.zeroOf := by ext x <;> simp
/-- `prp: isswapa1`(vi): `1_X ∪ A = 1_X`. -/
theorem topSubset_union (A : CompSubset X) : (topSubset X).union A = topSubset X := by
  ext x <;> simp
/-- `prp: isswapa1`(vi): `1_A ∪ A = 1_A`. -/
theorem oneOf_union (A : CompSubset X) : A.oneOf.union A = A.oneOf := by ext x <;> simp; tauto
/-- `prp: isswapa1`(vii): `1_X ∩ A = A`. -/
theorem topSubset_inter (A : CompSubset X) : (topSubset X).inter A = A := by ext x <;> simp
/-- `prp: isswapa1`(vii): `1_A ∩ A = A`. -/
theorem oneOf_inter (A : CompSubset X) : A.oneOf.inter A = A := by ext x <;> simp; tauto
/-- `prp: isswapa1`(viii): `0_{-A} = 0_A`. -/
theorem zeroOf_compl [IsSymmIneq X] (A : CompSubset X) : A.compl.zeroOf = A.zeroOf := by
  ext x <;> simp [or_comm]
/-- `prp: isswapa1`(ix): `0_{0_X} = 0_X`. -/
theorem zeroOf_botSubset : (botSubset X).zeroOf = botSubset X := by ext x <;> simp
/-- `prp: isswapa1`(ix): `1_{1_X} = 1_X`. -/
theorem oneOf_topSubset : (topSubset X).oneOf = topSubset X := by ext x <;> simp
/-- `prp: isswapa1`(x): `0_{0_A} = 0_A`. -/
theorem zeroOf_zeroOf (A : CompSubset X) : A.zeroOf.zeroOf = A.zeroOf := by ext x <;> simp
/-- `prp: isswapa1`(x): `0_{1_A} = 0_A`. -/
theorem zeroOf_oneOf (A : CompSubset X) : A.oneOf.zeroOf = A.zeroOf := by ext x <;> simp
/-- Corrected identity from `main.tex` line 2159: `(X, ∅_X) - A = -A`. -/
theorem top_sdiff_eq_compl [IsSymmIneq X] (A : CompSubset X) : topSubset X \ A = A.compl := by
  ext x <;> simp

end ZerosAndLattice

/-! ### Complemented inverse and direct images (`prp: finvproperties`, `prp: fimageproperties`) -/

section Preimage

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Complemented inverse image `f⁻¹(B) := (f⁻¹(B¹), f⁻¹(B⁰))` for strongly extensional `f`. -/
def preimage [Ineq X] [Ineq Y] (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (B : CompSubset Y) : CompSubset X where
  pos := ExtSubset.preimage f B.pos
  neg := ExtSubset.preimage f B.neg
  disj _ hx _ hy :=
    hf (B.disj _ (ExtSubset.mem_preimage_iff.mp hx) _ (ExtSubset.mem_preimage_iff.mp hy))

@[simp, grind =] theorem pos_preimage [Ineq X] [Ineq Y] (f : SetoidFun X Y)
    (hf : f.IsStronglyExtensional) (B : CompSubset Y) :
    (preimage f hf B).pos = ExtSubset.preimage f B.pos := rfl
@[simp, grind =] theorem neg_preimage [Ineq X] [Ineq Y] (f : SetoidFun X Y)
    (hf : f.IsStronglyExtensional) (B : CompSubset Y) :
    (preimage f hf B).neg = ExtSubset.preimage f B.neg := rfl

/-- `prp: finvproperties`(ii): complemented inverse image as a `SetoidFun`. -/
def preimageMap [Ineq X] [Ineq Y] (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) :
    SetoidFun (CompSubset Y) (CompSubset X) :=
  ⟨preimage f hf, fun hAB ↦ (equiv_iff_eq _ _).mpr <| congrArg _ ((equiv_iff_eq _ _).mp hAB)⟩

@[simp, grind =] theorem preimageMap_apply [Ineq X] [Ineq Y] (f : SetoidFun X Y)
    (hf : f.IsStronglyExtensional) (B : CompSubset Y) :
    preimageMap f hf B = preimage f hf B := rfl

/-- `prp: finvproperties`(ii): monotonicity of `preimage`. -/
theorem preimage_mono [Ineq X] [Ineq Y] {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {A B : CompSubset Y} (h : A ≤ B) : preimage f hf A ≤ preimage f hf B :=
  ⟨fun _ hx ↦ ExtSubset.mem_preimage_iff.mpr (h.1 (ExtSubset.mem_preimage_iff.mp hx)),
   fun _ hx ↦ ExtSubset.mem_preimage_iff.mpr (h.2 (ExtSubset.mem_preimage_iff.mp hx))⟩

theorem monotone_preimageMap [Ineq X] [Ineq Y] (f : SetoidFun X Y)
    (hf : f.IsStronglyExtensional) : Monotone (preimageMap f hf) := fun _ _ h ↦ preimage_mono hf h

/-- `prp: finvproperties`(iii): preimage preserves totality. -/
theorem IsTotal.preimage [Ineq X] [Ineq Y] {f : SetoidFun X Y} (hf : f.IsStronglyExtensional)
    {B : CompSubset Y} (hB : B.IsTotal) : (preimage f hf B).IsTotal :=
  (isTotal_iff_forall _).mpr fun x ↦ by
    simpa [mem_dom_iff, ExtSubset.mem_preimage_iff] using (isTotal_iff_forall B).mp hB (f x)

/-- `prp: finvproperties`(iv): `f⁻¹(A ∪ B) = f⁻¹(A) ∪ f⁻¹(B)`. -/
theorem preimage_union [Ineq X] [Ineq Y] (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (A B : CompSubset Y) :
    preimage f hf (A.union B) = (preimage f hf A).union (preimage f hf B) := by ext x <;> simp

/-- `prp: finvproperties`(v): `f⁻¹(A ∩ B) = f⁻¹(A) ∩ f⁻¹(B)`. -/
theorem preimage_inter [Ineq X] [Ineq Y] (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (A B : CompSubset Y) :
    preimage f hf (A.inter B) = (preimage f hf A).inter (preimage f hf B) := by ext x <;> simp

/-- `prp: finvproperties`(vi): `f⁻¹(-A) = -f⁻¹(A)`. -/
theorem preimage_compl [Ineq X] [IsSymmIneq X] [Ineq Y] [IsSymmIneq Y]
    (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) (A : CompSubset Y) :
    preimage f hf A.compl = (preimage f hf A).compl := rfl

/-- `prp: finvproperties`(vii): `f⁻¹(A - B) = f⁻¹(A) - f⁻¹(B)`. -/
theorem preimage_sdiff [Ineq X] [IsSymmIneq X] [Ineq Y] [IsSymmIneq Y]
    (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) (A B : CompSubset Y) :
    preimage f hf (A \ B) = preimage f hf A \ preimage f hf B := by ext x <;> simp

/-- `prp: finvproperties`(viii): `f⁻¹(1_Y) = 1_X`. -/
theorem preimage_topSubset [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) :
    preimage f hf (topSubset Y) = topSubset X :=
  CompSubset.ext (by ext x; simp) (ExtSubset.preimage_extEmpty hf)

/-- `prp: finvproperties`(viii): `f⁻¹(0_Y) = 0_X`. -/
theorem preimage_botSubset [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) :
    preimage f hf (botSubset Y) = botSubset X :=
  CompSubset.ext (ExtSubset.preimage_extEmpty hf) (by ext x; simp)

/-- `prp: finvproperties`(ix): `f⁻¹(⋃ 𝒢) = ⋃ f⁻¹(𝒢)`. -/
theorem preimage_sUnion [Ineq X] [Ineq Y] (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (𝒢 : ExtSubset (CompSubset Y)) :
    preimage f hf (sUnion 𝒢) = sUnion (ExtSubset.image (preimageMap f hf) 𝒢) := by
  ext x
  · simp [ExtSubset.mem_image_iff]
  · simp only [neg_preimage, ExtSubset.mem_preimage_iff, mem_neg_sUnion, ExtSubset.mem_image_iff,
      equiv_iff_eq]
    exact ⟨fun h A ⟨G, hG, heq⟩ ↦ heq ▸ ExtSubset.mem_preimage_iff.mpr (h G hG),
     fun h G hG ↦ ExtSubset.mem_preimage_iff.mp (h (preimage f hf G) ⟨G, hG, rfl⟩)⟩

/-- `prp: finvproperties`(ix): `f⁻¹(⋂ 𝒢) = ⋂ f⁻¹(𝒢)`. -/
theorem preimage_sInter [Ineq X] [Ineq Y] (f : SetoidFun X Y) (hf : f.IsStronglyExtensional)
    (𝒢 : ExtSubset (CompSubset Y)) :
    preimage f hf (sInter 𝒢) = sInter (ExtSubset.image (preimageMap f hf) 𝒢) := by
  ext x
  · simp only [pos_preimage, ExtSubset.mem_preimage_iff, mem_pos_sInter, ExtSubset.mem_image_iff,
      equiv_iff_eq]
    exact ⟨fun h A ⟨G, hG, heq⟩ ↦ heq ▸ ExtSubset.mem_preimage_iff.mpr (h G hG),
     fun h G hG ↦ ExtSubset.mem_preimage_iff.mp (h (preimage f hf G) ⟨G, hG, rfl⟩)⟩
  · simp [ExtSubset.mem_image_iff]

/-- `prp: finvproperties`(x): `(g ∘ f)⁻¹(C) = f⁻¹(g⁻¹(C))`. -/
theorem preimage_comp [Ineq X] [Ineq Y] [Ineq Z]
    (g : SetoidFun Y Z) (hg : g.IsStronglyExtensional)
    (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) (C : CompSubset Z) :
    preimage (g.comp f) (hg.comp hf) C = preimage f hf (preimage g hg C) := by ext x <;> simp

end Preimage

section Image

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Complemented direct image `f(A) := (f(A¹), f(A⁰))` for an inequality-injection `f`. -/
def image [Ineq X] [Ineq Y] [IsExtIneq Y] (f : SetoidFun X Y) (hfinj : f.IsIneqInj)
    (A : CompSubset X) : CompSubset Y where
  pos := ExtSubset.image f A.pos
  neg := ExtSubset.image f A.neg
  disj _ hy1 _ hy0 := by
    rcases ExtSubset.mem_image_iff.mp hy1 with ⟨a1, ha1, hfa1⟩
    rcases ExtSubset.mem_image_iff.mp hy0 with ⟨a0, ha0, hfa0⟩
    exact IsExtIneq.ext hfa1 hfa0 (hfinj (A.disj a1 ha1 a0 ha0))

@[simp, grind =] theorem pos_image [Ineq X] [Ineq Y] [IsExtIneq Y] (f : SetoidFun X Y)
    (hfinj : f.IsIneqInj) (A : CompSubset X) :
    (image f hfinj A).pos = ExtSubset.image f A.pos := rfl
@[simp, grind =] theorem neg_image [Ineq X] [Ineq Y] [IsExtIneq Y] (f : SetoidFun X Y)
    (hfinj : f.IsIneqInj) (A : CompSubset X) :
    (image f hfinj A).neg = ExtSubset.image f A.neg := rfl

/-- `prp: fimageproperties`(ii): complemented direct image as a `SetoidFun`. -/
def imageMap [Ineq X] [Ineq Y] [IsExtIneq Y] (f : SetoidFun X Y) (hfinj : f.IsIneqInj) :
    SetoidFun (CompSubset X) (CompSubset Y) :=
  ⟨image f hfinj, fun hAB ↦ (equiv_iff_eq _ _).mpr <| congrArg _ ((equiv_iff_eq _ _).mp hAB)⟩

@[simp, grind =] theorem imageMap_apply [Ineq X] [Ineq Y] [IsExtIneq Y] (f : SetoidFun X Y)
    (hfinj : f.IsIneqInj) (A : CompSubset X) : imageMap f hfinj A = image f hfinj A := rfl

/-- `prp: fimageproperties`(ii): monotonicity of `image` (requiring only `IsIneqInj`). -/
theorem image_mono [Ineq X] [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} (hfinj : f.IsIneqInj)
    {A B : CompSubset X} (h : A ≤ B) : image f hfinj A ≤ image f hfinj B :=
  ⟨fun _ ⟨x, hx, hfx⟩ ↦ ⟨x, h.1 hx, hfx⟩, fun _ ⟨x, hx, hfx⟩ ↦ ⟨x, h.2 hx, hfx⟩⟩

theorem monotone_imageMap [Ineq X] [Ineq Y] [IsExtIneq Y] (f : SetoidFun X Y)
    (hfinj : f.IsIneqInj) : Monotone (imageMap f hfinj) := fun _ _ h ↦ image_mono hfinj h

/-- `prp: fimageproperties`(iii): `f(A ∪ B) = f(A) ∪ f(B)`. -/
theorem image_union [Ineq X] [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} (hf : f.IsStrongInj)
    (A B : CompSubset X) :
    image f hf.1 (A.union B) = (image f hf.1 A).union (image f hf.1 B) :=
  CompSubset.ext (ExtSubset.image_union f A.pos B.pos)
    ((ExtSubset.forall_image_inter_eq_iff_isEmbedding f).mpr hf.2 A.neg B.neg)

/-- `prp: fimageproperties`(iv): `f(A ∩ B) = f(A) ∩ f(B)` for a strong injection `f`. -/
theorem image_inter [Ineq X] [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} (hf : f.IsStrongInj)
    (A B : CompSubset X) :
    image f hf.1 (A.inter B) = (image f hf.1 A).inter (image f hf.1 B) :=
  CompSubset.ext ((ExtSubset.forall_image_inter_eq_iff_isEmbedding f).mpr hf.2 A.pos B.pos)
    (ExtSubset.image_union f A.neg B.neg)

/-- `prp: fimageproperties`(v): `f(-A) = -f(A)`. -/
theorem image_compl [Ineq X] [IsSymmIneq X] [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]
    (f : SetoidFun X Y) (hfinj : f.IsIneqInj) (A : CompSubset X) :
    image f hfinj A.compl = (image f hfinj A).compl := rfl

/-- `prp: fimageproperties`(vi): `f(A - B) = f(A) - f(B)` for a strong injection `f`. -/
theorem image_sdiff [Ineq X] [IsSymmIneq X] [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStrongInj) (A B : CompSubset X) :
    image f hf.1 (A \ B) = image f hf.1 A \ image f hf.1 B := image_inter hf A B.compl

/-- `prp: fimageproperties`(vii): `f(1_X) = (f(X), ∅_Y)`. -/
theorem image_topSubset [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj) :
    image f hfinj (topSubset X) =
      ⟨ExtSubset.image f (ExtSubset.univ X), ExtSubset.extEmpty Y, ExtSubset.disj_extEmpty _⟩ :=
  CompSubset.ext rfl (ExtSubset.image_extEmpty hfinj)

/-- `prp: fimageproperties`(vii): `f(0_X) = (∅_Y, f(X))`. -/
theorem image_botSubset [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj) :
    image f hfinj (botSubset X) =
      ⟨ExtSubset.extEmpty Y, ExtSubset.image f (ExtSubset.univ X), ExtSubset.extEmpty_disj _⟩ :=
  CompSubset.ext (ExtSubset.image_extEmpty hfinj) rfl

private lemma image_posColl_eq [Ineq X] [Ineq Y] [IsExtIneq Y]
    (f : SetoidFun X Y) (hfinj : f.IsIneqInj) (ℋ : ExtSubset (CompSubset X)) :
    posColl (ExtSubset.image (imageMap f hfinj) ℋ) =
      ExtSubset.image (ExtSubset.imageMap f) (posColl ℋ) := by
  ext P; simp only [mem_posColl_iff, ExtSubset.mem_image_iff, equiv_iff_eq,
    ExtSubset.imageMap_apply, ExtSubset.equiv_iff_eq]
  exact ⟨fun ⟨B, ⟨H, hH, hHB⟩, heq⟩ ↦ ⟨H.pos, ⟨H, hH, rfl⟩, by rw [← heq, ← hHB]; rfl⟩,
   fun ⟨Q, ⟨H, hH, hHQ⟩, heq⟩ ↦ ⟨image f hfinj H, ⟨H, hH, rfl⟩, by rw [← heq, ← hHQ]; rfl⟩⟩

private lemma image_negColl_eq [Ineq X] [Ineq Y] [IsExtIneq Y]
    (f : SetoidFun X Y) (hfinj : f.IsIneqInj) (ℋ : ExtSubset (CompSubset X)) :
    negColl (ExtSubset.image (imageMap f hfinj) ℋ) =
      ExtSubset.image (ExtSubset.imageMap f) (negColl ℋ) := by
  ext Q; simp only [mem_negColl_iff, ExtSubset.mem_image_iff, equiv_iff_eq,
    ExtSubset.imageMap_apply, ExtSubset.equiv_iff_eq]
  exact ⟨fun ⟨B, ⟨H, hH, hHB⟩, heq⟩ ↦ ⟨H.neg, ⟨H, hH, rfl⟩, by rw [← heq, ← hHB]; rfl⟩,
   fun ⟨P, ⟨H, hH, hHP⟩, heq⟩ ↦ ⟨image f hfinj H, ⟨H, hH, rfl⟩, by rw [← heq, ← hHP]; rfl⟩⟩

/-- General formula for `f(⋃ ℋ)` without assuming `ℋ` inhabited or `f` surjective:
`f(⋃ ℋ) = ⋃ f(ℋ) ∪ f(0_X)`. -/
theorem image_sUnion_eq_sUnion_union_image_botSubset [Ineq X] [IsExtIneq X]
    [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} (hf : f.IsStrongInj)
    (ℋ : ExtSubset (CompSubset X)) :
    image f hf.1 (sUnion ℋ) =
      (sUnion (ExtSubset.image (imageMap f hf.1) ℋ)).union (image f hf.1 (botSubset X)) := by
  apply CompSubset.ext
  · have h := ExtSubset.image_sUnion f (posColl ℋ); rw [← image_posColl_eq f hf.1 ℋ] at h
    ext y; simp only [pos_image, pos_sUnion, pos_union, image_botSubset, ExtSubset.mem_union_iff,
      ExtSubset.notMem_extEmpty, or_false] at h ⊢; exact (congrArg (y ∈ ·) h).to_iff
  · have h := ExtSubset.image_sInter_eq_inter_image_univ_of_isEmbedding hf.2 (negColl ℋ)
    rw [← image_negColl_eq f hf.1 ℋ] at h
    ext y; simp only [neg_image, neg_sUnion, neg_union, image_botSubset, ExtSubset.mem_inter_iff]
      at h ⊢; rw [h, ExtSubset.mem_inter_iff, and_comm]

/-- General formula for `f(⋂ ℋ)` without assuming `ℋ` inhabited or `f` surjective:
`f(⋂ ℋ) = ⋂ f(ℋ) ∩ f(1_X)`. -/
theorem image_sInter_eq_sInter_inter_image_topSubset [Ineq X] [IsExtIneq X]
    [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} (hf : f.IsStrongInj)
    (ℋ : ExtSubset (CompSubset X)) :
    image f hf.1 (sInter ℋ) =
      (sInter (ExtSubset.image (imageMap f hf.1) ℋ)).inter (image f hf.1 (topSubset X)) := by
  apply CompSubset.ext
  · have h := ExtSubset.image_sInter_eq_inter_image_univ_of_isEmbedding hf.2 (posColl ℋ)
    rw [← image_posColl_eq f hf.1 ℋ] at h
    ext y; simp only [pos_image, pos_sInter, pos_inter, image_topSubset, ExtSubset.mem_inter_iff]
      at h ⊢; rw [h, ExtSubset.mem_inter_iff, and_comm]
  · have h := ExtSubset.image_sUnion f (negColl ℋ); rw [← image_negColl_eq f hf.1 ℋ] at h
    ext y; simp only [neg_image, neg_sInter, neg_inter, image_topSubset, ExtSubset.mem_union_iff,
      ExtSubset.notMem_extEmpty, or_false] at h ⊢; exact (congrArg (y ∈ ·) h).to_iff

/-- `prp: fimageproperties`(viii) (inhabited collection): `f(⋃ ℋ) = ⋃ f(ℋ)`. -/
theorem image_sUnion [Ineq X] [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} (hf : f.IsStrongInj)
    (ℋ : ExtSubset (CompSubset X)) (hℋ : ∃ H, H ∈ ℋ) :
    image f hf.1 (sUnion ℋ) = sUnion (ExtSubset.image (imageMap f hf.1) ℋ) := by
  rcases hℋ with ⟨H₀, hH₀⟩
  apply CompSubset.ext
  · have hpos := ExtSubset.image_sUnion f (posColl ℋ)
    rw [← image_posColl_eq f hf.1 ℋ] at hpos; exact hpos
  · have hneg := ExtSubset.image_sInter_of_isEmbedding hf.2 (negColl ℋ)
      ⟨H₀.neg, (mem_negColl_iff ℋ H₀.neg).mpr ⟨H₀, hH₀, rfl⟩⟩
    rw [← image_negColl_eq f hf.1 ℋ] at hneg; exact hneg

/-- `prp: fimageproperties`(viii) (inhabited collection): `f(⋂ ℋ) = ⋂ f(ℋ)`. -/
theorem image_sInter [Ineq X] [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} (hf : f.IsStrongInj)
    (ℋ : ExtSubset (CompSubset X)) (hℋ : ∃ H, H ∈ ℋ) :
    image f hf.1 (sInter ℋ) = sInter (ExtSubset.image (imageMap f hf.1) ℋ) := by
  rcases hℋ with ⟨H₀, hH₀⟩
  apply CompSubset.ext
  · have hpos := ExtSubset.image_sInter_of_isEmbedding hf.2 (posColl ℋ)
      ⟨H₀.pos, (mem_posColl_iff ℋ H₀.pos).mpr ⟨H₀, hH₀, rfl⟩⟩
    rw [← image_posColl_eq f hf.1 ℋ] at hpos; exact hpos
  · have hneg := ExtSubset.image_sUnion f (negColl ℋ)
    rw [← image_negColl_eq f hf.1 ℋ] at hneg; exact hneg

/-- `prp: fimageproperties`(viii) for surjective strong injections (possibly empty `ℋ`). -/
theorem image_sUnion_of_isSurjection [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStrongInj) (hsurj : f.IsSurjection)
    (ℋ : ExtSubset (CompSubset X)) :
    image f hf.1 (sUnion ℋ) = sUnion (ExtSubset.image (imageMap f hf.1) ℋ) := by
  rw [image_sUnion_eq_sUnion_union_image_botSubset hf ℋ]
  have huniv : ExtSubset.image f (ExtSubset.univ X) = ExtSubset.univ Y := by
    ext y; simp [ExtSubset.mem_image_iff, hsurj y]
  ext y <;> simp [image_botSubset, huniv]

/-- `prp: fimageproperties`(viii) for surjective strong injections (possibly empty `ℋ`). -/
theorem image_sInter_of_isSurjection [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStrongInj) (hsurj : f.IsSurjection)
    (ℋ : ExtSubset (CompSubset X)) :
    image f hf.1 (sInter ℋ) = sInter (ExtSubset.image (imageMap f hf.1) ℋ) := by
  rw [image_sInter_eq_sInter_inter_image_topSubset hf ℋ]
  have huniv : ExtSubset.image f (ExtSubset.univ X) = ExtSubset.univ Y := by
    ext y; simp [ExtSubset.mem_image_iff, hsurj y]
  ext y <;> simp [image_topSubset, huniv]

/-- `prp: fimageproperties`(ix): `B ∩ f(1_X) ≤ f(f⁻¹(B))`. -/
theorem inter_image_topSubset_le_image_preimage [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfse : f.IsStronglyExtensional) (hfinj : f.IsIneqInj)
    (B : CompSubset Y) :
    B.inter (image f hfinj (topSubset X)) ≤ image f hfinj (preimage f hfse B) :=
  ⟨fun y hy ↦ by
    have hy' : y ∈ B.pos.inter (ExtSubset.image f (ExtSubset.univ X)) := by
      simpa [image_topSubset] using hy
    change y ∈ ExtSubset.image f (ExtSubset.preimage f B.pos)
    rw [ExtSubset.image_preimage_eq_inter_image_univ f B.pos]; exact hy',
   fun _ hy ↦ Or.inl (ExtSubset.image_preimage_le f B.neg hy)⟩

/-- `prp: fimageproperties`(x): `(g ∘ f)(A) = g(f(A))`. -/
theorem image_comp [Ineq X] [Ineq Y] [IsExtIneq Y] [Ineq Z] [IsExtIneq Z]
    {g : SetoidFun Y Z} (hginj : g.IsIneqInj)
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj) (A : CompSubset X) :
    image (g.comp f) (hginj.comp hfinj) A = image g hginj (image f hfinj A) :=
  CompSubset.ext (ExtSubset.image_comp g f A.pos) (ExtSubset.image_comp g f A.neg)

/-- `cor: invimage1`(i): `f⁻¹(f(A)) = A` for a strongly extensional strong injection `f`. -/
theorem preimage_image [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfse : f.IsStronglyExtensional) (hfstr : f.IsStrongInj)
    (A : CompSubset X) : preimage f hfse (image f hfstr.1 A) = A := by
  have hemb := (ExtSubset.forall_eq_preimage_image_iff_isEmbedding f).mpr hfstr.2
  exact CompSubset.ext (hemb A.pos).symm (hemb A.neg).symm

/-- `cor: invimage1`(ii): `f(f⁻¹(B)) = B` for a surjective strongly extensional
inequality-injection `f`. -/
theorem image_preimage [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfse : f.IsStronglyExtensional) (hfinj : f.IsIneqInj)
    (hfsurj : f.IsSurjection) (B : CompSubset Y) :
    image f hfinj (preimage f hfse B) = B := by
  have hsurj := (ExtSubset.forall_eq_image_preimage_iff_isSurjection f).mpr hfsurj
  exact CompSubset.ext (hsurj B.pos).symm (hsurj B.neg).symm

end Image

end CompSubset

/-! ### Product calculus (`prp: emptyprod`, `prp: complemented4`) -/

section ProductCalculus

variable {X : Type u} {Y : Type v}

/-- `prp: emptyprod`(i): `∅_{X × Y} = (∅_X × Y) ∪ (X × ∅_Y)`. -/
theorem extEmpty_prod_eq [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] :
    ExtSubset.extEmpty (X × Y) =
      ((ExtSubset.extEmpty X).prod (ExtSubset.univ Y)).union
        ((ExtSubset.univ X).prod (ExtSubset.extEmpty Y)) := by ext p; simp

/-- `prp: emptyprod`(ii): `∅_{X × Y} = ∅_X × ∅_Y` (`INT`). -/
theorem extEmpty_eq_prod_extEmpty [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] :
    ExtSubset.extEmpty (X × Y) = (ExtSubset.extEmpty X).prod (ExtSubset.extEmpty Y) := by
  ext p; simp

/-- `prp: emptyprod`(iii): `1_X × 1_Y = 1_{X × Y}`. -/
theorem CompSubset.topSubset_prod_topSubset [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] :
    (CompSubset.topSubset X).prod (CompSubset.topSubset Y) = CompSubset.topSubset (X × Y) := by
  apply CompSubset.ext (by ext p; simp)
  simpa [neg_prod, neg_topSubset, pos_topSubset] using (extEmpty_prod_eq (X := X) (Y := Y)).symm

/-- `prp: emptyprod`(iv): `0_X × 0_Y = 0_{X × Y}` (`INT`). -/
theorem CompSubset.botSubset_prod_botSubset [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] :
    (CompSubset.botSubset X).prod (CompSubset.botSubset Y) = CompSubset.botSubset (X × Y) :=
  CompSubset.ext
    (by simpa [pos_prod, pos_botSubset] using (extEmpty_eq_prod_extEmpty (X := X) (Y := Y)).symm)
    (by ext p; simp)

namespace CompSubset

/-- `prp: complemented4`(i): `A × (B ∪ C) = (A × B) ∪ (A × C)`. -/
theorem prod_union [Ineq X] [Ineq Y] (A : CompSubset X) (B C : CompSubset Y) :
    A.prod (B.union C) = (A.prod B).union (A.prod C) :=
  CompSubset.ext (ExtSubset.prod_union A.pos B.pos C.pos) (by ext p; simp [or_and_left])

/-- `prp: complemented4`(ii): `A × (B ∩ C) = (A × B) ∩ (A × C)`. -/
theorem prod_inter [Ineq X] [Ineq Y] (A : CompSubset X) (B C : CompSubset Y) :
    A.prod (B.inter C) = (A.prod B).inter (A.prod C) :=
  CompSubset.ext (ExtSubset.prod_inter A.pos B.pos C.pos) (by ext p; simp; tauto)

/-- Unconditional inclusion for `prp: complemented4`(iii): `A × (B - C) ≤ (A × B) - (A × C)`. -/
theorem prod_sdiff_le [Ineq X] [IsSymmIneq X] [Ineq Y] [IsSymmIneq Y]
    (A : CompSubset X) (B C : CompSubset Y) :
    A.prod (B \ C) ≤ (A.prod B) \ (A.prod C) :=
  ⟨fun p hp ↦ by
    simp only [pos_prod, pos_sdiff_op, ExtSubset.mem_prod_iff, ExtSubset.mem_inter_iff] at hp
    simpa [pos_sdiff_op, pos_prod, neg_prod] using ⟨⟨hp.1, hp.2.1⟩, Or.inr hp.2.2⟩,
   fun p hp ↦ by
    simp only [neg_sdiff_op, neg_prod, pos_prod, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff,
      ExtSubset.mem_univ, and_true, true_and] at hp ⊢
    rcases hp with (hA | hB) | ⟨_, hC⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr hC)⟩

/-- Repaired `prp: complemented4`(iii): when `A` is total, `A × (B - C) = (A × B) - (A × C)`. -/
theorem IsTotal.prod_sdiff [Ineq X] [IsSymmIneq X] [Ineq Y] [IsSymmIneq Y]
    {A : CompSubset X} (hA : A.IsTotal) (B C : CompSubset Y) :
    A.prod (B \ C) = (A.prod B) \ (A.prod C) := by
  refine le_antisymm (prod_sdiff_le A B C) ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [pos_sdiff_op, pos_prod, neg_prod, ExtSubset.mem_inter_iff, ExtSubset.mem_union_iff,
      ExtSubset.mem_prod_iff, ExtSubset.mem_univ, and_true, true_and] at hp ⊢
    rcases hp with ⟨⟨hpA, hpB⟩, hp0 | hpC⟩
    · exact False.elim (Ineq.irrefl p.1 (A.disj p.1 hpA p.1 hp0))
    · exact ⟨hpA, hpB, hpC⟩
  · simp only [neg_prod, neg_sdiff_op, pos_prod, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff,
      ExtSubset.mem_univ, and_true, true_and] at hp ⊢
    rcases hp with hA0 | hB0 | hC1
    · exact Or.inl (Or.inl hA0)
    · exact Or.inl (Or.inr hB0)
    · exact ((isTotal_iff_forall A).mp hA p.1).elim (fun h ↦ Or.inr ⟨h, hC1⟩) (Or.inl ∘ Or.inl)

/-- `prp: complemented4`(iv): `(A₁ × B₁) ∩ (A₂ × B₂) = (A₁ ∩ A₂) × (B₁ ∩ B₂)`. -/
theorem prod_inter_prod [Ineq X] [Ineq Y] (A₁ A₂ : CompSubset X) (B₁ B₂ : CompSubset Y) :
    (A₁.prod B₁).inter (A₂.prod B₂) = (A₁.inter A₂).prod (B₁.inter B₂) := by
  ext p
  · simp only [pos_inter, pos_prod, ExtSubset.mem_inter_iff, ExtSubset.mem_prod_iff]; tauto
  · simp only [neg_inter, neg_prod, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff,
      ExtSubset.mem_univ, and_true, true_and]; tauto

end CompSubset

end ProductCalculus

/-! ### Fields of complemented subsets (`def: cfield`) -/

/-- A field of complemented subsets (`def: cfield`): an extensional collection of complemented
subsets of `X` containing `1_X` and closed under complementation and binary union. -/
@[ext]
structure CompField (X : Type u) [Ineq X] [IsExtIneq X] [IsSymmIneq X] where
  /-- The underlying extensional collection of complemented subsets. -/
  carrier : ExtSubset (CompSubset X)
  /-- Closure under the top element `1_X = (X, ∅_X)`. -/
  topSubset_mem : CompSubset.topSubset X ∈ carrier
  /-- Closure under complementation `A ↦ -A`. -/
  compl_mem : ∀ {A : CompSubset X}, A ∈ carrier → A.compl ∈ carrier
  /-- Closure under binary union `A, B ↦ A ∪ B`. -/
  union_mem : ∀ {A B : CompSubset X}, A ∈ carrier → B ∈ carrier → A.union B ∈ carrier

namespace CompField

/-- The maximal field of all complemented subsets of `X`. -/
def univ (X : Type u) [Ineq X] [IsExtIneq X] [IsSymmIneq X] : CompField X :=
  ⟨ExtSubset.univ _, ExtSubset.mem_univ _, fun _ ↦ ExtSubset.mem_univ _,
   fun _ _ ↦ ExtSubset.mem_univ _⟩

section Basic

variable {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]

instance instSetLike : SetLike (CompField X) (CompSubset X) where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr 1; exact SetLike.coe_injective h

@[simp, grind =] theorem mem_carrier {F : CompField X} {A : CompSubset X} :
    A ∈ F.carrier ↔ A ∈ F := Iff.rfl
@[simp] theorem mem_univ (A : CompSubset X) : A ∈ univ X := ExtSubset.mem_univ A

/-- Every field of complemented subsets contains `0_X`. -/
theorem botSubset_mem (F : CompField X) : CompSubset.botSubset X ∈ F :=
  (CompSubset.compl_topSubset (X := X)) ▸ F.compl_mem F.topSubset_mem
/-- Every field of complemented subsets is closed under `1_A`. -/
theorem oneOf_mem (F : CompField X) {A : CompSubset X} (hA : A ∈ F) : A.oneOf ∈ F :=
  CompSubset.union_compl A ▸ F.union_mem hA (F.compl_mem hA)
/-- Every field of complemented subsets is closed under `0_A`. -/
theorem zeroOf_mem (F : CompField X) {A : CompSubset X} (hA : A ∈ F) : A.zeroOf ∈ F :=
  CompSubset.compl_oneOf A ▸ F.compl_mem (F.oneOf_mem hA)
/-- Every field of complemented subsets is closed under binary intersection. -/
theorem inter_mem (F : CompField X) {A B : CompSubset X} (hA : A ∈ F) (hB : B ∈ F) :
    A.inter B ∈ F :=
  (show (A.compl.union B.compl).compl = A.inter B by
    rw [CompSubset.compl_union, CompSubset.compl_compl, CompSubset.compl_compl]) ▸
    F.compl_mem (F.union_mem (F.compl_mem hA) (F.compl_mem hB))
/-- Every field of complemented subsets is closed under relative difference. -/
theorem sdiff_mem (F : CompField X) {A B : CompSubset X} (hA : A ∈ F) (hB : B ∈ F) :
    A \ B ∈ F := F.inter_mem hA (F.compl_mem hB)

end Basic

end CompField

/-! ### Source-errata counterexamples on genuine carriers -/

@[instance_reducible] private def asymBoolIneq : Ineq Bool where
  r := Eq; iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  ineq a b := a = false ∧ b = true; irrefl_of_equiv := by rintro a b rfl ⟨rfl, h⟩; cases h

private theorem isExtIneq_asymBool : @IsExtIneq Bool asymBoolIneq :=
  @IsExtIneq.mk Bool asymBoolIneq fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h

/-- Without symmetry (`IsSymmIneq`), `A.Disj A^{≠_X}` fails for `A = {true}` on `Bool`. -/
theorem not_toCompSubset_disj_without_symm :
    ∃ (iB : Ineq Bool) (hExt : @IsExtIneq Bool iB) (A : @ExtSubset Bool iB.toSetoid),
      ¬ @ExtSubset.Disj Bool iB A (@ExtSubset.ineqCompl Bool iB hExt A) :=
  ⟨asymBoolIneq, isExtIneq_asymBool, @ExtSubset.singleton Bool asymBoolIneq.toSetoid true,
   fun h ↦ absurd (h true (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true) false
     (fun _ hy ↦ ⟨rfl, hy⟩)).1 (by decide)⟩

/-- Without symmetry (`IsSymmIneq`), a `1`-tight complemented subset on `Bool` need not have a
`1`-tight positive component `A¹`. -/
theorem not_isOneTight_iff_pos_without_symm :
    ∃ (iB : Ineq Bool) (hExt : @IsExtIneq Bool iB) (A : @CompSubset Bool iB),
      @CompSubset.IsOneTight Bool iB A ∧ ¬ @ExtSubset.IsOneTight Bool iB hExt A.pos := by
  let posA : @ExtSubset Bool asymBoolIneq.toSetoid :=
    @ExtSubset.singleton Bool asymBoolIneq.toSetoid false
  let A : @CompSubset Bool asymBoolIneq := @CompSubset.mk Bool asymBoolIneq posA
    (@ExtSubset.singleton Bool asymBoolIneq.toSetoid true) fun _ hx _ hy ↦ ⟨hx, hy⟩
  refine ⟨asymBoolIneq, isExtIneq_asymBool, A, fun x hx ↦ ?_, fun hpos ↦ ?_⟩
  · cases x with
    | false =>
      exact False.elim (hx (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid false))
    | true => exact @ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true
  · exact absurd (hpos ((@ExtSubset.mem_compl_iff Bool asymBoolIneq.toSetoid posA true).mpr
      fun h ↦ by cases h) false (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid false)).1
      (by decide)

/-- Even on canonical `Bool`, `1`-tightness of `A¹` alone does not imply `1`-tightness of `A`. -/
theorem not_pos_isOneTight_imp_isOneTight :
    ∃ A : CompSubset Bool, A.pos.IsOneTight ∧ ¬ A.IsOneTight :=
  ⟨⟨ExtSubset.singleton false, ExtSubset.extEmpty Bool, ExtSubset.disj_extEmpty _⟩,
   ExtSubset.isOneTight_of_isDiscreteIneq _,
   fun h ↦ ExtSubset.notMem_extEmpty true (h true fun ht ↦ by cases ht)⟩

/-- Without symmetry (`IsSymmIneq`), `(A⁰, A¹)` need not be positively disjoint on `Bool`. -/
theorem not_compl_disj_without_symm :
    ∃ (iB : Ineq Bool) (A : @CompSubset Bool iB), ¬ @ExtSubset.Disj Bool iB A.neg A.pos :=
  ⟨asymBoolIneq, @CompSubset.mk Bool asymBoolIneq
    (@ExtSubset.singleton Bool asymBoolIneq.toSetoid false)
    (@ExtSubset.singleton Bool asymBoolIneq.toSetoid true) fun _ hx _ hy ↦ ⟨hx, hy⟩,
   fun h ↦ absurd (h true (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true) false
     (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid false)).1 (by decide)⟩

/-- Counterexample to the typo `(X, ∅_X) - A = A` (`main.tex` line 2159) on canonical `Bool`. -/
theorem not_top_sdiff_eq_self :
    ∃ A : CompSubset Bool, CompSubset.topSubset Bool \ A ≠ A :=
  ⟨CompSubset.topSubset Bool, fun heq ↦ by
    have hmem : true ∈ (CompSubset.topSubset Bool).pos := ExtSubset.mem_univ true
    rw [← heq] at hmem; exact ExtSubset.notMem_extEmpty true hmem.2⟩

/-- Counterexample to `f(⋃ ℋ) = ⋃ f(ℋ)` when `ℋ` is empty and `f : Unit → Bool` is not
surjective. -/
theorem not_image_sUnion_of_empty_without_surjection :
    let _ : Ineq Unit := Ineq.ofEq Unit; let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
    ∃ (f : SetoidFun Unit Bool) (hfstr : f.IsStrongInj) (ℋ : ExtSubset (CompSubset Unit)),
      f.IsStronglyExtensional ∧ CompSubset.image f hfstr.1 (CompSubset.sUnion ℋ) ≠
        CompSubset.sUnion (ExtSubset.image (CompSubset.imageMap f hfstr.1) ℋ) := by
  let _ : Ineq Unit := Ineq.ofEq Unit; let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
  let f : SetoidFun Unit Bool := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  let hfinj : f.IsIneqInj := fun _ _ h ↦ False.elim (h rfl)
  let ℋ : ExtSubset (CompSubset Unit) := ExtSubset.weakEmpty (CompSubset Unit)
  refine ⟨f, ⟨hfinj, fun _ _ _ ↦ rfl⟩, ℋ, fun _ _ h ↦ False.elim (Ineq.irrefl false h),
    fun heq ↦ ?_⟩
  have htrue : true ∈ (CompSubset.sUnion (ExtSubset.image (CompSubset.imageMap f hfinj) ℋ)).neg :=
    CompSubset.mem_neg_sUnion.mpr fun _ hmem ↦ by
      rcases ExtSubset.mem_image_iff.mp hmem with ⟨H, hH, _⟩
      exact False.elim (ExtSubset.notMem_weakEmpty H hH)
  rw [← heq] at htrue; rcases htrue with ⟨_, _, hfalse⟩; cases hfalse

/-- Counterexample to `f(⋂ ℋ) = ⋂ f(ℋ)` when `ℋ` is empty and `f : Unit → Bool` is not
surjective. -/
theorem not_compSubset_image_sInter_of_empty_without_surjection :
    let _ : Ineq Unit := Ineq.ofEq Unit; let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
    ∃ (f : SetoidFun Unit Bool) (hfstr : f.IsStrongInj) (ℋ : ExtSubset (CompSubset Unit)),
      f.IsStronglyExtensional ∧ CompSubset.image f hfstr.1 (CompSubset.sInter ℋ) ≠
        CompSubset.sInter (ExtSubset.image (CompSubset.imageMap f hfstr.1) ℋ) := by
  let _ : Ineq Unit := Ineq.ofEq Unit; let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
  let f : SetoidFun Unit Bool := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  let hfinj : f.IsIneqInj := fun _ _ h ↦ False.elim (h rfl)
  let ℋ : ExtSubset (CompSubset Unit) := ExtSubset.weakEmpty (CompSubset Unit)
  refine ⟨f, ⟨hfinj, fun _ _ _ ↦ rfl⟩, ℋ, fun _ _ h ↦ False.elim (Ineq.irrefl false h),
    fun heq ↦ ?_⟩
  have htrue : true ∈ (CompSubset.sInter (ExtSubset.image (CompSubset.imageMap f hfinj) ℋ)).pos :=
    CompSubset.mem_pos_sInter.mpr fun _ hmem ↦ by
      rcases ExtSubset.mem_image_iff.mp hmem with ⟨H, hH, _⟩
      exact False.elim (ExtSubset.notMem_weakEmpty H hH)
  rw [← heq] at htrue; rcases htrue with ⟨_, _, hfalse⟩; cases hfalse

/-- Counterexample to `A × (B - C) = (A × B) - (A × C)` (`main.tex` line 2520) on canonical `Bool`
when `A` is not total. -/
theorem not_prod_sdiff_eq_without_isTotal :
    ∃ A B C : CompSubset Bool, A.prod (B \ C) ≠ (A.prod B) \ (A.prod C) := by
  let e : CompSubset Bool :=
    ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool, ExtSubset.extEmpty_disj _⟩
  refine ⟨e, e, CompSubset.topSubset Bool, fun heq ↦ ?_⟩
  have hmem : (false, false) ∈ (e.prod (e \ CompSubset.topSubset Bool)).neg :=
    Or.inr (ExtSubset.mem_prod_iff.mpr
      ⟨ExtSubset.mem_univ false, Or.inr (ExtSubset.mem_univ false)⟩)
  rw [heq] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact ExtSubset.notMem_extEmpty false (ExtSubset.mem_prod_iff.mp h1).1
  · exact ExtSubset.notMem_extEmpty false (ExtSubset.mem_prod_iff.mp h2).2
  · exact ExtSubset.notMem_extEmpty false (ExtSubset.mem_prod_iff.mp h3).1

end Papers.arxiv_2312_17095
