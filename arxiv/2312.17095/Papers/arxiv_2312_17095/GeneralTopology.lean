module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.Categories
public import Papers.arxiv_2312_17095.Distributivity

/-!
# General cs-Topologies

Formalization of Section 8 ("General $\mathrm{cs}$-topologies") of Iosif Petrakis,
"Topologies of open complemented subsets" (`arXiv:2312.17095v1`, lines 3607–3793):
`CSTopology` and $(\mathrm{csTop}_3')$, bundled `CSSpace`, indiscrete/discrete/Sierpiński and
standard-topology bridges, closed/clopen/total-clopen algebras (`CompField`, Type (I)
`SwapAlgebra`, `BooleanAlgebra`), $\mathrm{cs}$-continuity and $(\mathbf{csTop}, \mathbf{csCont})$,
inverse images of fields and clopen algebras, $\mathrm{cs}$-homeomorphisms and $\mathrm{cs}$-open /
$\mathrm{cs}$-closed maps, relative $\mathrm{cs}$-topologies, and quotient / co-quotient
$\mathrm{cs}$-topologies.

## Main declarations

* `Papers.«arxiv-2312.17095».CSTopology`, `Papers.«arxiv-2312.17095».CSTopology.ofSUnion`,
  `Papers.«arxiv-2312.17095».forall_iUnion_mem_iff_forall_sUnion_mem`,
  `Papers.«arxiv-2312.17095».forall_setoidFun_iUnion_mem_iff`,
  `Papers.«arxiv-2312.17095».CSSpace`.
* `Papers.«arxiv-2312.17095».CSTopology.indiscrete`,
  `Papers.«arxiv-2312.17095».CSTopology.discrete`,
  `Papers.«arxiv-2312.17095».CSTopology.principalOpen`,
  `Papers.«arxiv-2312.17095».sierpinskiOpen`,
  `Papers.«arxiv-2312.17095».CSTopology.sierpinski`,
  `Papers.«arxiv-2312.17095».CSSpace.sierpinski`,
  `Papers.«arxiv-2312.17095».CSTopology.ofOpenClosed`,
  `Papers.«arxiv-2312.17095».CSTopology.ofOpenCompl`,
  `Papers.«arxiv-2312.17095».CSTopology.toTopologicalSpace`,
  `Papers.«arxiv-2312.17095».exists_csTopology_closed_notMem_negColl`.
* `Papers.«arxiv-2312.17095».CSTopology.IsClosed`,
  `Papers.«arxiv-2312.17095».CSTopology.closedSet`,
  `Papers.«arxiv-2312.17095».CSTopology.IsClopen`, `Papers.«arxiv-2312.17095».CSTopology.clop`,
  `Papers.«arxiv-2312.17095».CSTopology.totClop`,
  `Papers.«arxiv-2312.17095».CSTopology.clopCompField`,
  `Papers.«arxiv-2312.17095».CSTopology.clopSwapAlgebra`,
  `Papers.«arxiv-2312.17095».CSTopology.clopSwapAlgebra_isTypeI`,
  `Papers.«arxiv-2312.17095».CSTopology.instBooleanAlgebraTotClop`,
  `Papers.«arxiv-2312.17095».CSTopology.totClopOrderIsoTotalQuot`.
* `Papers.«arxiv-2312.17095».IsCSContinuous`, `Papers.«arxiv-2312.17095».CSContFun`,
  `Papers.«arxiv-2312.17095».CSHom`, `Papers.«arxiv-2312.17095».CSSpace.instCategory`,
  `Papers.«arxiv-2312.17095».CompField.preimage`,
  `Papers.«arxiv-2312.17095».IsCSContinuous.image_preimage_clop_le`,
  `Papers.«arxiv-2312.17095».IsCSContinuous.image_preimage_totClop_le`,
  `Papers.«arxiv-2312.17095».CSHomeo`, `Papers.«arxiv-2312.17095».IsCSOpen`,
  `Papers.«arxiv-2312.17095».IsCSClosed`, `Papers.«arxiv-2312.17095».isCSOpen_iff_isCSClosed`.
* `Papers.«arxiv-2312.17095».CompSubset.ofPos`,
  `Papers.«arxiv-2312.17095».CompSubset.relRestrict`,
  `Papers.«arxiv-2312.17095».CSTopology.relCompColl`,
  `Papers.«arxiv-2312.17095».CSTopology.restrict`,
  `Papers.«arxiv-2312.17095».CSTopology.restrictOrderIsoRelCompColl`,
  `Papers.«arxiv-2312.17095».not_relCompColl_iUnion_empty_real`.
* `Papers.«arxiv-2312.17095».CSTopology.quotient`,
  `Papers.«arxiv-2312.17095».CSTopology.coquotient`,
  `Papers.«arxiv-2312.17095».not_topSubset_image_mem_indiscrete_without_surjection`.

## Source correspondence

* `main.tex`, Section 8 (`\label{sec: cstop}`, lines 3607–3793):
  `\label{def: ctop}` (with `(\mathrm{csTop}_3')`), `\label{ex: top1}`, `\label{ex: top2}`,
  `\label{def: ccl}`, lines 3674–3677, `\label{cor: clopswap}`, `\label{def: ccont}`,
  `\label{prp: finvcont}`, `\label{def: homeo}`, `\label{def: relative}`, `\label{prp: relcstop}`
  (with line 3734 and footnote 11), and `\label{def: csquotient}` (with co-quotient, line 3782).

## Formalization notes

* `\label{def: ccl}`, `\label{cor: clopswap}`, `\label{prp: finvcont}`, and `IsCSClosed` in
  `\label{def: homeo}` use complementation `-\mathbf{F}`, requiring `[IsSymmIneq X]`
  (`not_compl_disj_without_symm` in `ComplementedSubset.lean`); in `\label{def: homeo}` (line
  3723), `\mathbf{G} \in -\boldsymbol{\mathcal{T}}` is a typo for
  `\mathbf{F} \in -\boldsymbol{\mathcal{T}}`.
* In the proof of `\label{prp: relcstop}` (line 3767), the ambient equality
  `A \cap \bigcap_{i \in I} G(i)^0 =_{\mathcal{E}(X)} \bigcap_{i \in I} (A \cap G(i)^0)` requires
  `[Nonempty I]`: for `I = Empty` and `A = (-1, 1) \subsetneq \mathbb{R}`, LHS `= A` while RHS
  `= \mathbb{R}` (`not_relCompColl_iUnion_empty_real`). Both inhabited-index ambient union closure
  (`CSTopology.iUnion_mem_relCompColl`) and unconditional relative/subtype union closure
  (`CSTopology.zeroOf_union_iUnion_mem_relCompColl`, `CSTopology.restrict`) are proved.
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open CategoryTheory
open scoped Papers.arxiv_2312_17095

universe u v w

/-! ### `cs`-topologies, `(csTop_3')`, and `CSSpace` -/

section UnionEquivHelpers

variable {X : Type u} [Ineq X]

/-- Extensional collection `{G ∈ E^\Disj(X) | P G}` determined by a predicate on `CompSubset X`. -/
def CompSubset.collOfPred (P : CompSubset X → Prop) : ExtSubset (CompSubset X) :=
  ⟨{G | P G}, fun hGH hG ↦ (CompSubset.equiv_iff_eq _ _).mp hGH ▸ hG⟩
@[simp, grind =] theorem CompSubset.mem_collOfPred_iff {P : CompSubset X → Prop}
    {G : CompSubset X} : G ∈ CompSubset.collOfPred P ↔ P G := Iff.rfl

/-- Least-upper-bound property for `CompSubset.iUnion`: `(∀ i, G i ≤ B) → ⋃ i, G i ≤ B`. -/
theorem CompSubset.iUnion_le {I : Sort v} {G : I → CompSubset X} {B : CompSubset X}
    (h : ∀ i : I, G i ≤ B) : CompSubset.iUnion G ≤ B :=
  ⟨fun _ hx ↦ let ⟨i, hxi⟩ := ExtSubset.mem_iUnion_iff.mp hx; (h i).1 hxi,
   fun _ hx ↦ ExtSubset.mem_iInter_iff.mpr fun i ↦ (h i).2 hx⟩

/-- Complemented preimage commutes with arbitrary `Sort w`-indexed unions `CompSubset.iUnion`. -/
theorem CompSubset.preimage_iUnion {Y : Type v} [Ineq Y] {I : Sort w}
    (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) (H : I → CompSubset Y) :
    CompSubset.preimage f hf (CompSubset.iUnion H) =
      CompSubset.iUnion (fun i ↦ CompSubset.preimage f hf (H i)) := by ext x <;> simp

/-- The extensional range `{A ∈ E^\Disj(X) | ∃ i : I, A = G i}` of an `I`-indexed family. -/
def CompSubset.rangeColl {I : Sort v} (G : I → CompSubset X) : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun A ↦ ∃ i : I, A = G i
@[simp, grind =] theorem CompSubset.mem_rangeColl_iff {I : Sort v} {G : I → CompSubset X}
    {A : CompSubset X} : A ∈ CompSubset.rangeColl G ↔ ∃ i : I, A = G i := Iff.rfl

/-- Every collection union `⋃ ℱ` coincides with the subtype-indexed union over `↥ℱ`. -/
theorem CompSubset.sUnion_eq_iUnion_subtype (ℱ : ExtSubset (CompSubset X)) :
    CompSubset.sUnion ℱ = CompSubset.iUnion (Subtype.val : ↥ℱ → CompSubset X) := by
  ext x
  · simp only [CompSubset.mem_pos_sUnion, CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff,
      Subtype.exists]
    exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx⟩, fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx⟩⟩
  · simp only [CompSubset.mem_neg_sUnion, CompSubset.neg_iUnion, ExtSubset.mem_iInter_iff,
      Subtype.forall]

/-- Every `Sort v`-indexed union `⋃ i, G i` coincides with `⋃ (rangeColl G)`. -/
theorem CompSubset.iUnion_eq_sUnion_rangeColl {I : Sort v} (G : I → CompSubset X) :
    CompSubset.iUnion G = CompSubset.sUnion (CompSubset.rangeColl G) := by
  ext x
  · simp only [CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff, CompSubset.mem_pos_sUnion,
      CompSubset.mem_rangeColl_iff]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨G i, ⟨i, rfl⟩, hx⟩, fun ⟨_, ⟨i, heq⟩, hx⟩ ↦ ⟨i, heq ▸ hx⟩⟩
  · simp only [CompSubset.neg_iUnion, ExtSubset.mem_iInter_iff, CompSubset.mem_neg_sUnion,
      CompSubset.mem_rangeColl_iff]
    exact ⟨fun h _ ⟨i, heq⟩ ↦ heq ▸ h i, fun h i ↦ h (G i) ⟨i, rfl⟩⟩

/-- Closure under `Type u`-indexed unions is equivalent to closure under subcollection unions. -/
theorem forall_iUnion_mem_iff_forall_sUnion_mem (S : ExtSubset (CompSubset X)) :
    (∀ {I : Type u} (G : I → CompSubset X), (∀ i, G i ∈ S) → CompSubset.iUnion G ∈ S) ↔
      (∀ ℱ : ExtSubset (CompSubset X), ℱ ≤ S → CompSubset.sUnion ℱ ∈ S) :=
  ⟨fun h ℱ hℱ ↦ CompSubset.sUnion_eq_iUnion_subtype ℱ ▸ h Subtype.val fun i ↦ hℱ i.2,
   fun h _ G hG ↦ CompSubset.iUnion_eq_sUnion_rangeColl G ▸
     h (CompSubset.rangeColl G) fun _ ⟨i, hi⟩ ↦ hi ▸ hG i⟩

/-- Closure under `SetoidFun` families over Bishop sets `(I, =_I)` is equivalent to closure under
arbitrary `Type u`-indexed families. -/
theorem forall_setoidFun_iUnion_mem_iff (S : ExtSubset (CompSubset X)) :
    (∀ {I : Type u} [Setoid I] (G : SetoidFun I (CompSubset X)),
      (∀ i, G i ∈ S) → CompSubset.iUnion G ∈ S) ↔
    (∀ {I : Type u} (G : I → CompSubset X), (∀ i, G i ∈ S) → CompSubset.iUnion G ∈ S) :=
  ⟨fun h I G hG ↦
    let sI : Setoid I := ⟨Eq, eq_equivalence⟩
    @h I sI (@SetoidFun.mk I (CompSubset X) sI _ G fun heq ↦ by subst heq; exact Setoid.refl _) hG,
   fun h _ _ G hG ↦ h G.toFun hG⟩

end UnionEquivHelpers

/-- A topology of open complemented subsets (`cs`-topology) on `X`: an extensional collection
containing `(X, ∅_X)` and `(∅_X, X)` and closed under binary intersections and set-indexed
unions. -/
structure CSTopology (X : Type u) [Ineq X] [IsExtIneq X] where
  /-- The underlying extensional collection of open complemented subsets. -/
  carrier : ExtSubset (CompSubset X)
  /-- Openness of `(X, ∅_X)`. -/
  topSubset_mem' : CompSubset.topSubset X ∈ carrier
  /-- Openness of `(∅_X, X)`. -/
  botSubset_mem' : CompSubset.botSubset X ∈ carrier
  /-- Closure under binary intersection `G ∩ H`. -/
  inter_mem' : ∀ {G H : CompSubset X}, G ∈ carrier → H ∈ carrier → G.inter H ∈ carrier
  /-- Closure under `Type u`-indexed unions `⋃ i, G i`. -/
  iUnion_mem' : ∀ {I : Type u} (G : I → CompSubset X),
    (∀ i, G i ∈ carrier) → CompSubset.iUnion G ∈ carrier

namespace CSTopology

section Basic

variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- `SetLike` coercion identifying a `CSTopology X` with its open complemented subsets. -/
instance instSetLike : SetLike (CSTopology X) (CompSubset X) where
  coe T := T.carrier
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr 1; exact SetLike.coe_injective h

@[simp, grind =] theorem mem_carrier {T : CSTopology X} {G : CompSubset X} :
    G ∈ T.carrier ↔ G ∈ T := Iff.rfl

/-- Two `cs`-topologies coincide iff they have the same open complemented subsets. -/
@[ext] theorem ext {T₁ T₂ : CSTopology X} (h : ∀ G : CompSubset X, G ∈ T₁ ↔ G ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- Inclusion partial order on `CSTopology X` (`T₁ ≤ T₂` means `T₁` is coarser than `T₂`). -/
instance instPartialOrder : PartialOrder (CSTopology X) := PartialOrder.ofSetLike (CSTopology X)
theorem le_def (T₁ T₂ : CSTopology X) : T₁ ≤ T₂ ↔ ∀ ⦃G : CompSubset X⦄, G ∈ T₁ → G ∈ T₂ := Iff.rfl

@[simp] theorem topSubset_mem (T : CSTopology X) : CompSubset.topSubset X ∈ T := T.topSubset_mem'
@[simp] theorem botSubset_mem (T : CSTopology X) : CompSubset.botSubset X ∈ T := T.botSubset_mem'

/-- Closure of open complemented subsets under binary intersection. -/
theorem inter_mem (T : CSTopology X) {G H : CompSubset X} (hG : G ∈ T) (hH : H ∈ T) :
    G.inter H ∈ T := T.inter_mem' hG hH

/-- Closure of open complemented subsets under subcollection unions `⋃ ℱ`. -/
theorem sUnion_mem (T : CSTopology X) {ℱ : ExtSubset (CompSubset X)} (hℱ : ℱ ≤ T.carrier) :
    CompSubset.sUnion ℱ ∈ T :=
  (forall_iUnion_mem_iff_forall_sUnion_mem T.carrier).mp T.iUnion_mem' ℱ hℱ

/-- Universe-polymorphic closure of open complemented subsets under `Sort v`-indexed unions. -/
theorem iUnion_mem (T : CSTopology X) {I : Sort v} {G : I → CompSubset X}
    (hG : ∀ i : I, G i ∈ T) : CompSubset.iUnion G ∈ T := by
  rw [CompSubset.iUnion_eq_sUnion_rangeColl]
  exact T.sUnion_mem fun _ ⟨i, hi⟩ ↦ hi ▸ hG i

/-- Closure of open complemented subsets under binary union `G ∪ H`. -/
theorem union_mem (T : CSTopology X) {G H : CompSubset X} (hG : G ∈ T) (hH : H ∈ T) :
    G.union H ∈ T := by
  have heq : G.union H = CompSubset.iUnion (fun b : Bool ↦ cond b H G) :=
    (CompSubset.iUnion_bool_eq (fun b : Bool ↦ cond b H G)).symm
  rw [heq]; exact T.iUnion_mem fun b ↦ by cases b <;> assumption

/-- Constructs a `CSTopology X` from subcollection-union closure. -/
def ofSUnion (carrier : ExtSubset (CompSubset X))
    (topSubset_mem : CompSubset.topSubset X ∈ carrier)
    (botSubset_mem : CompSubset.botSubset X ∈ carrier)
    (inter_mem : ∀ {G H : CompSubset X}, G ∈ carrier → H ∈ carrier → G.inter H ∈ carrier)
    (sUnion_mem : ∀ {ℱ : ExtSubset (CompSubset X)}, ℱ ≤ carrier → CompSubset.sUnion ℱ ∈ carrier) :
    CSTopology X :=
  ⟨carrier, topSubset_mem, botSubset_mem, inter_mem,
   (forall_iUnion_mem_iff_forall_sUnion_mem carrier).mpr fun _ hℱ ↦ sUnion_mem hℱ⟩

@[simp, grind =] theorem mem_ofSUnion_iff {carrier : ExtSubset (CompSubset X)}
    {htop : CompSubset.topSubset X ∈ carrier} {hbot : CompSubset.botSubset X ∈ carrier}
    {hinter : ∀ {G H : CompSubset X}, G ∈ carrier → H ∈ carrier → G.inter H ∈ carrier}
    {hsUnion : ∀ {_ℱ : ExtSubset (CompSubset X)}, _ℱ ≤ carrier → CompSubset.sUnion _ℱ ∈ carrier}
    {G : CompSubset X} : G ∈ ofSUnion carrier htop hbot hinter hsUnion ↔ G ∈ carrier := Iff.rfl

end Basic

end CSTopology

/-- Bundled `cs`-topological space `(X, T)`. -/
structure CSSpace : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The inequality structure on `carrier`. -/
  [ineq : Ineq carrier]
  /-- Extensionality of the inequality on `carrier`. -/
  [isExtIneq : IsExtIneq carrier]
  /-- The `cs`-topology of open complemented subsets on `carrier`. -/
  topology : CSTopology carrier

attribute [scoped instance] CSSpace.ineq CSSpace.isExtIneq

namespace CSSpace

/-- Bundles a carrier `X` and `T : CSTopology X` into a `CSSpace`. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] (T : CSTopology X) : CSSpace.{u} := ⟨X, T⟩
/-- Underlying object in `SetExtIneqCat` obtained by forgetting the `cs`-topology. -/
@[reducible] def toSetExtIneq (X : CSSpace.{u}) : SetExtIneqCat.{u} := SetExtIneqCat.of X.carrier

end CSSpace

/-! ### Trivial, discrete, Sierpiński, and standard-topology examples -/

namespace CSTopology

/-- The trivial (indiscrete) `cs`-topology `{(X, ∅_X), (∅_X, X)}` on `X`. -/
def indiscrete (X : Type u) [Ineq X] [IsExtIneq X] : CSTopology X where
  carrier := CompSubset.collOfPred fun G ↦ G = CompSubset.topSubset X ∨ G = CompSubset.botSubset X
  topSubset_mem' := Or.inl rfl
  botSubset_mem' := Or.inr rfl
  inter_mem' {G H} hG hH := by
    rcases hG with rfl | rfl
    · rw [CompSubset.topSubset_inter]; exact hH
    · rw [CompSubset.botSubset_inter]; exact Or.inr rfl
  iUnion_mem' G hG := by
    by_cases hex : ∃ i, G i = CompSubset.topSubset X
    · rcases hex with ⟨i₀, hi₀⟩
      exact Or.inl <| le_antisymm (CompSubset.le_topSubset _) (compSubset_le_iUnion i₀ hi₀.ge)
    · refine Or.inr <| le_antisymm (CompSubset.iUnion_le fun i ↦ ?_) (CompSubset.botSubset_le _)
      exact ((hG i).resolve_left fun ht ↦ hex ⟨i, ht⟩).le

/-- The discrete `cs`-topology `E^\Disj(X)` of all complemented subsets of `X`. -/
def discrete (X : Type u) [Ineq X] [IsExtIneq X] : CSTopology X :=
  ⟨ExtSubset.univ _, ExtSubset.mem_univ _, ExtSubset.mem_univ _,
   fun _ _ ↦ ExtSubset.mem_univ _, fun _ _ ↦ ExtSubset.mem_univ _⟩

section TrivialDiscretePrincipal

variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- The `cs`-topology `{1_X, 0_X, A}` generated by a single open complemented subset `A`. -/
def principalOpen (A : CompSubset X) : CSTopology X where
  carrier := CompSubset.collOfPred fun G ↦
    G = CompSubset.topSubset X ∨ G = CompSubset.botSubset X ∨ G = A
  topSubset_mem' := Or.inl rfl
  botSubset_mem' := Or.inr (Or.inl rfl)
  inter_mem' {G H} hG hH := by
    rcases hG with rfl | rfl | hGA
    · rw [CompSubset.topSubset_inter]; exact hH
    · rw [CompSubset.botSubset_inter]; exact Or.inr (Or.inl rfl)
    · subst hGA; rcases hH with rfl | rfl | hHG
      · exact Or.inr (Or.inr (inf_top_eq G))
      · exact Or.inr (Or.inl (inf_bot_eq G))
      · subst hHG; exact Or.inr (Or.inr (inf_idem H))
  iUnion_mem' G hG := by
    by_cases htop : ∃ i, G i = CompSubset.topSubset X
    · rcases htop with ⟨i₀, hi₀⟩
      exact Or.inl <| le_antisymm (CompSubset.le_topSubset _) (compSubset_le_iUnion i₀ hi₀.ge)
    · by_cases hA : ∃ i, G i = A
      · rcases hA with ⟨i₀, hi₀⟩
        refine Or.inr <| Or.inr <| le_antisymm (CompSubset.iUnion_le fun i ↦ ?_)
          (compSubset_le_iUnion i₀ hi₀.ge)
        exact ((hG i).resolve_left fun ht ↦ htop ⟨i, ht⟩).elim
          (fun hb ↦ hb.le.trans (CompSubset.botSubset_le A)) le_of_eq
      · refine Or.inr <| Or.inl <| le_antisymm (CompSubset.iUnion_le fun i ↦ ?_)
          (CompSubset.botSubset_le _)
        exact (((hG i).resolve_left fun ht ↦ htop ⟨i, ht⟩).resolve_right fun hAi ↦ hA ⟨i, hAi⟩).le

@[simp, grind =] theorem mem_indiscrete_iff {G : CompSubset X} :
    G ∈ indiscrete X ↔ G = CompSubset.topSubset X ∨ G = CompSubset.botSubset X := Iff.rfl
@[simp] theorem mem_discrete (G : CompSubset X) : G ∈ discrete X := ExtSubset.mem_univ G
@[simp, grind =] theorem mem_principalOpen_iff {A G : CompSubset X} :
    G ∈ principalOpen A ↔ G = CompSubset.topSubset X ∨ G = CompSubset.botSubset X ∨ G = A := Iff.rfl

/-- The indiscrete `cs`-topology is the coarsest `cs`-topology on `X`. -/
theorem indiscrete_le (T : CSTopology X) : indiscrete X ≤ T := by
  rintro G (rfl | rfl); exacts [T.topSubset_mem, T.botSubset_mem]

/-- The discrete `cs`-topology is the finest `cs`-topology on `X`. -/
theorem le_discrete (T : CSTopology X) : T ≤ discrete X := fun G _ ↦ mem_discrete G

/-- On any inhabited carrier `X`, `indiscrete X` is strictly coarser than `discrete X`. -/
theorem indiscrete_lt_discrete [Nonempty X] : indiscrete X < discrete X := by
  refine lt_of_le_of_ne (indiscrete_le (discrete X)) fun heq ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let E : CompSubset X := ⟨ExtSubset.extEmpty X, ExtSubset.extEmpty X, ExtSubset.extEmpty_disj _⟩
  rcases (heq ▸ mem_discrete E : E ∈ indiscrete X) with htop | hbot
  · exact ExtSubset.notMem_extEmpty x₀
      (by change x₀ ∈ E.pos; rw [htop]; exact ExtSubset.mem_univ x₀)
  · exact ExtSubset.notMem_extEmpty x₀
      (by change x₀ ∈ E.neg; rw [hbot]; exact ExtSubset.mem_univ x₀)

end TrivialDiscretePrincipal

end CSTopology

/-- The open complemented subset `({false}, {true})` of the Sierpiński `cs`-space on `Bool`. -/
def sierpinskiOpen : CompSubset Bool :=
  ⟨ExtSubset.singleton false, ExtSubset.singleton true, fun _ hx _ hy ↦ by
    rw [ExtSubset.mem_singleton_iff] at hx hy; rw [Bool.ineq_iff]; subst hx; subst hy; decide⟩

@[simp, grind =] theorem pos_sierpinskiOpen : sierpinskiOpen.pos = ExtSubset.singleton false := rfl
@[simp, grind =] theorem neg_sierpinskiOpen : sierpinskiOpen.neg = ExtSubset.singleton true := rfl

/-- `sierpinskiOpen` is distinct from `1_Bool`. -/
theorem sierpinskiOpen_ne_topSubset : sierpinskiOpen ≠ CompSubset.topSubset Bool := fun h ↦ by
  have ht : true ∈ sierpinskiOpen.pos := by rw [h]; exact ExtSubset.mem_univ true
  rw [pos_sierpinskiOpen, ExtSubset.mem_singleton_iff] at ht; cases ht

/-- `sierpinskiOpen` is distinct from `0_Bool`. -/
theorem sierpinskiOpen_ne_botSubset : sierpinskiOpen ≠ CompSubset.botSubset Bool := fun h ↦ by
  have hf : false ∈ sierpinskiOpen.pos := ExtSubset.mem_singleton_self false
  rw [h, CompSubset.pos_botSubset] at hf; exact ExtSubset.notMem_extEmpty false hf

/-- The Sierpiński `cs`-topology `{1_Bool, 0_Bool, ({false}, {true})}` on `Bool`. -/
def CSTopology.sierpinski : CSTopology Bool := CSTopology.principalOpen sierpinskiOpen
@[simp, grind =] theorem CSTopology.mem_sierpinski_iff {G : CompSubset Bool} :
    G ∈ CSTopology.sierpinski ↔
      G = CompSubset.topSubset Bool ∨ G = CompSubset.botSubset Bool ∨ G = sierpinskiOpen := Iff.rfl

/-- The bundled Sierpiński `cs`-space on `Bool`. -/
def CSSpace.sierpinski : CSSpace.{0} := CSSpace.of Bool CSTopology.sierpinski

/-- The Sierpiński `cs`-topology is strictly finer than `indiscrete Bool`. -/
theorem CSTopology.indiscrete_lt_sierpinski : CSTopology.indiscrete Bool < CSTopology.sierpinski :=
  lt_of_le_of_ne (CSTopology.indiscrete_le _) fun heq ↦
    (heq ▸ (CSTopology.mem_sierpinski_iff.mpr (Or.inr (Or.inr rfl))) :
      sierpinskiOpen ∈ CSTopology.indiscrete Bool).elim
      sierpinskiOpen_ne_topSubset sierpinskiOpen_ne_botSubset

/-- The Sierpiński `cs`-topology is strictly coarser than `discrete Bool`. -/
theorem CSTopology.sierpinski_lt_discrete : CSTopology.sierpinski < CSTopology.discrete Bool := by
  refine lt_of_le_of_ne (CSTopology.le_discrete _) fun heq ↦ ?_
  rcases (heq.symm ▸ CSTopology.mem_discrete sierpinskiOpen.compl :
      sierpinskiOpen.compl ∈ CSTopology.sierpinski) with htop | hbot | hself
  · have hf : false ∈ sierpinskiOpen.compl.pos := by rw [htop]; exact ExtSubset.mem_univ false
    rw [CompSubset.pos_compl, neg_sierpinskiOpen, ExtSubset.mem_singleton_iff] at hf; cases hf
  · have ht : true ∈ sierpinskiOpen.compl.pos := ExtSubset.mem_singleton_self true
    rw [hbot, CompSubset.pos_botSubset] at ht; exact ExtSubset.notMem_extEmpty true ht
  · have ht : true ∈ sierpinskiOpen.compl.pos := ExtSubset.mem_singleton_self true
    rw [hself, pos_sierpinskiOpen, ExtSubset.mem_singleton_iff] at ht; cases ht

section StandardTopologyBridge

@[simp] theorem ExtSubset.coe_univ {X : Type u} [Setoid X] :
    ((ExtSubset.univ X : ExtSubset X) : Set X) = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ExtSubset.mem_univ x⟩
@[simp] theorem ExtSubset.coe_extEmpty {X : Type u} [Ineq X] [IsExtIneq X] :
    ((ExtSubset.extEmpty X : ExtSubset X) : Set X) = ∅ :=
  Set.ext fun x ↦ ⟨fun hx ↦ ExtSubset.notMem_extEmpty x hx, False.elim⟩
@[simp] theorem ExtSubset.coe_iUnion {X : Type u} [Setoid X] {I : Sort v} (A : I → ExtSubset X) :
    ((ExtSubset.iUnion A : ExtSubset X) : Set X) = ⋃ i, (A i : Set X) := by
  ext x; simp only [SetLike.mem_coe, ExtSubset.mem_iUnion_iff, Set.mem_iUnion]
@[simp] theorem ExtSubset.coe_iInter {X : Type u} [Setoid X] {I : Sort v} (A : I → ExtSubset X) :
    ((ExtSubset.iInter A : ExtSubset X) : Set X) = ⋂ i, (A i : Set X) := by
  ext x; simp only [SetLike.mem_coe, ExtSubset.mem_iInter_iff, Set.mem_iInter]

/-- The `cs`-topology of complemented subsets `(G, H)` with `G` open and `H` closed in a standard
`TopologicalSpace X`. -/
def CSTopology.ofOpenClosed (X : Type u) [Ineq X] [IsExtIneq X] [TopologicalSpace X] :
    CSTopology X where
  carrier := CompSubset.collOfPred fun B ↦ IsOpen (B.pos : Set X) ∧ _root_.IsClosed (B.neg : Set X)
  topSubset_mem' := ⟨by simp, by simp⟩
  botSubset_mem' := ⟨by simp, by simp⟩
  inter_mem' hG hH := ⟨hG.1.inter hH.1, hG.2.union hH.2⟩
  iUnion_mem' G hG :=
    ⟨by rw [CompSubset.pos_iUnion, ExtSubset.coe_iUnion]; exact isOpen_iUnion fun i ↦ (hG i).1,
     by rw [CompSubset.neg_iUnion, ExtSubset.coe_iInter]; exact isClosed_iInter fun i ↦ (hG i).2⟩
@[simp, grind =] theorem CSTopology.mem_ofOpenClosed_iff {X : Type u} [Ineq X] [IsExtIneq X]
    [TopologicalSpace X] {B : CompSubset X} :
    B ∈ CSTopology.ofOpenClosed X ↔ IsOpen (B.pos : Set X) ∧ _root_.IsClosed (B.neg : Set X) :=
  Iff.rfl

/-- The `cs`-topology of complemented pairs `(G, G^c)` with `G` open in a standard
`TopologicalSpace X`. -/
def CSTopology.ofOpenCompl (X : Type u) [Ineq X] [IsExtIneq X] [TopologicalSpace X] :
    CSTopology X where
  carrier := CompSubset.collOfPred fun B ↦ IsOpen (B.pos : Set X) ∧ B.neg = B.pos.compl
  topSubset_mem' := ⟨by simp, ExtSubset.ext fun x ↦
    ⟨fun hx ↦ False.elim (ExtSubset.notMem_extEmpty x hx),
     fun hx ↦ False.elim (ExtSubset.mem_compl_iff.mp hx (ExtSubset.mem_univ x))⟩⟩
  botSubset_mem' := ⟨by simp, ExtSubset.ext fun x ↦
    ⟨fun _ ↦ ExtSubset.mem_compl_iff.mpr (ExtSubset.notMem_extEmpty x),
     fun _ ↦ ExtSubset.mem_univ x⟩⟩
  inter_mem' {G H} hG hH := ⟨hG.1.inter hH.1, by
    ext x; simp only [CompSubset.neg_inter, hG.2, hH.2, ExtSubset.mem_union_iff,
      ExtSubset.mem_compl_iff, CompSubset.pos_inter, ExtSubset.mem_inter_iff]; tauto⟩
  iUnion_mem' G hG :=
    ⟨by rw [CompSubset.pos_iUnion, ExtSubset.coe_iUnion]; exact isOpen_iUnion fun i ↦ (hG i).1, by
      ext x; simp only [CompSubset.neg_iUnion, ExtSubset.mem_iInter_iff, CompSubset.pos_iUnion,
        ExtSubset.mem_compl_iff, ExtSubset.mem_iUnion_iff, not_exists]
      exact ⟨fun h i ↦ by have hi := h i; rw [(hG i).2, ExtSubset.mem_compl_iff] at hi; exact hi,
        fun h i ↦ by rw [(hG i).2, ExtSubset.mem_compl_iff]; exact h i⟩⟩
@[simp, grind =] theorem CSTopology.mem_ofOpenCompl_iff {X : Type u} [Ineq X] [IsExtIneq X]
    [TopologicalSpace X] {B : CompSubset X} :
    B ∈ CSTopology.ofOpenCompl X ↔ IsOpen (B.pos : Set X) ∧ B.neg = B.pos.compl := Iff.rfl

/-- Under `[IsTightIneq X]`, an extensional subset `U` yields the complemented pair `(U, U^c)`. -/
def ExtSubset.toOpenComplPair {X : Type u} [Ineq X] [IsTightIneq X] (U : ExtSubset X) :
    CompSubset X :=
  ⟨U, U.compl, fun _ hx _ hy ↦ by
    by_contra hxy; exact ExtSubset.mem_compl_iff.mp hy (U.isExt (IsTightIneq.tight hxy) hx)⟩

/-- When `U` is open, `(U, U^c)` belongs to `CSTopology.ofOpenCompl X`. -/
theorem ExtSubset.toOpenComplPair_mem_ofOpenCompl {X : Type u} [Ineq X] [IsExtIneq X]
    [IsTightIneq X] [TopologicalSpace X] {U : ExtSubset X} (hU : IsOpen (U : Set X)) :
    U.toOpenComplPair ∈ CSTopology.ofOpenCompl X := ⟨hU, rfl⟩

/-- Standard `TopologicalSpace X` formed by the first components `T¹` of `T : CSTopology X`. -/
@[instance_reducible]
def CSTopology.toTopologicalSpace {X : Type u} [Ineq X] [IsExtIneq X] (T : CSTopology X) :
    TopologicalSpace X where
  IsOpen s := ∃ G ∈ T, (G.pos : Set X) = s
  isOpen_univ := ⟨CompSubset.topSubset X, T.topSubset_mem, ExtSubset.coe_univ⟩
  isOpen_inter := by
    rintro s₁ s₂ ⟨G₁, hG₁, rfl⟩ ⟨G₂, hG₂, rfl⟩; exact ⟨G₁.inter G₂, T.inter_mem hG₁ hG₂, rfl⟩
  isOpen_sUnion S hS := by
    let ℱ := CompSubset.collOfPred fun G : CompSubset X ↦ G ∈ T ∧ (G.pos : Set X) ∈ S
    refine ⟨CompSubset.sUnion ℱ, T.sUnion_mem fun _ h ↦ h.1, Set.ext fun x ↦ ?_⟩
    simp only [SetLike.mem_coe, CompSubset.mem_pos_sUnion, Set.mem_sUnion]
    exact ⟨fun ⟨G, hGℱ, hxG⟩ ↦ ⟨(G.pos : Set X), hGℱ.2, hxG⟩, fun ⟨t, htS, hxt⟩ ↦
      let ⟨G, hGT, hG⟩ := hS t htS; ⟨G, ⟨hGT, hG ▸ htS⟩, by change x ∈ (G.pos : Set X); rwa [hG]⟩⟩
theorem CSTopology.isOpen_toTopologicalSpace_iff {X : Type u} [Ineq X] [IsExtIneq X]
    (T : CSTopology X) (s : Set X) :
    @IsOpen X T.toTopologicalSpace s ↔ ∃ G ∈ T, (G.pos : Set X) = s := Iff.rfl

/-- There exists a `CSTopology Bool` whose first-component topology `T¹` has a closed set `{true}`
not belonging to `T⁰`. -/
theorem exists_csTopology_closed_notMem_negColl :
    ∃ (T : CSTopology Bool) (C : ExtSubset Bool),
      @_root_.IsClosed Bool T.toTopologicalSpace (C : Set Bool) ∧
        C ∉ CompSubset.negColl T.carrier := by
  let F₀ : CompSubset Bool :=
    ⟨ExtSubset.singleton false, ExtSubset.extEmpty Bool, ExtSubset.disj_extEmpty _⟩
  let T := CSTopology.principalOpen F₀
  refine ⟨T, ExtSubset.singleton true, ?_, fun hmem ↦ ?_⟩
  · rw [← @isOpen_compl_iff Bool _ T.toTopologicalSpace, CSTopology.isOpen_toTopologicalSpace_iff]
    refine ⟨F₀, Or.inr (Or.inr rfl), Set.ext fun x ↦ ?_⟩
    simp only [SetLike.mem_coe, F₀, ExtSubset.mem_singleton_iff, Set.mem_compl_iff]
    change (x = false) ↔ ¬ (x = true); cases x <;> decide
  · rcases (CompSubset.mem_negColl_iff T.carrier _).mp hmem with ⟨G, rfl | rfl | rfl, hGneg⟩
    · exact ExtSubset.notMem_extEmpty true
        (by change true ∈ (CompSubset.topSubset Bool).neg; rw [hGneg]; exact Setoid.refl true)
    · have hf : false ∈ ExtSubset.singleton true := by rw [← hGneg]; exact ExtSubset.mem_univ false
      rw [ExtSubset.mem_singleton_iff] at hf; cases hf
    · exact ExtSubset.notMem_extEmpty true
        (by change true ∈ F₀.neg; rw [hGneg]; exact Setoid.refl true)

end StandardTopologyBridge

/-! ### Closed, clopen, and total clopen subsets -/

section CompSubsetTotalAndDistrib

/-- Binary union distributes over binary intersection in `CompSubset X`. -/
theorem CompSubset.union_inter_distrib {X : Type u} [Ineq X] (A B C : CompSubset X) :
    A.union (B.inter C) = (A.union B).inter (A.union C) :=
  CompSubset.ext (ExtSubset.ext fun _ ↦ or_and_left) (ExtSubset.ext fun _ ↦ and_or_left)

/-- The top complemented subset `1_X = (X, ∅_X)` is total. -/
theorem CompSubset.isTotal_topSubset (X : Type u) [Ineq X] [IsExtIneq X] :
    (CompSubset.topSubset X).IsTotal :=
  (CompSubset.isTotal_iff_forall _).mpr fun x ↦ Or.inl (ExtSubset.mem_univ x)

/-- The bottom complemented subset `0_X = (∅_X, X)` is total. -/
theorem CompSubset.isTotal_botSubset (X : Type u) [Ineq X] [IsExtIneq X] :
    (CompSubset.botSubset X).IsTotal :=
  (CompSubset.isTotal_iff_forall _).mpr fun x ↦ Or.inr (ExtSubset.mem_univ x)

/-- Total complemented subsets are closed under complementation. -/
theorem CompSubset.IsTotal.compl {X : Type u} [Ineq X] [IsSymmIneq X] {G : CompSubset X}
    (hG : G.IsTotal) : G.compl.IsTotal := by
  rw [CompSubset.isTotal_def, CompSubset.dom_compl]; exact hG

/-- Total complemented subsets are closed under binary union. -/
theorem CompSubset.IsTotal.union {X : Type u} [Ineq X] {G H : CompSubset X}
    (hG : G.IsTotal) (hH : H.IsTotal) : (G.union H).IsTotal := by
  rw [CompSubset.isTotal_iff_forall] at hG hH ⊢; intro x
  exact (hG x).elim (Or.inl ∘ Or.inl) fun hxG ↦
    (hH x).elim (Or.inl ∘ Or.inr) (Or.inr ∘ And.intro hxG)

/-- Total complemented subsets are closed under binary intersection. -/
theorem CompSubset.IsTotal.inter {X : Type u} [Ineq X] {G H : CompSubset X}
    (hG : G.IsTotal) (hH : H.IsTotal) : (G.inter H).IsTotal := by
  rw [CompSubset.isTotal_iff_forall] at hG hH ⊢; intro x
  exact (hG x).elim (fun hxG ↦ (hH x).elim (Or.inl ∘ And.intro hxG) (Or.inr ∘ Or.inr))
    (Or.inr ∘ Or.inl)

end CompSubsetTotalAndDistrib

namespace CSTopology

section ClosedAndClopen

variable {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]

/-- A complemented subset `F` is closed in `(X, T)` if `-F ∈ T`. -/
def IsClosed (T : CSTopology X) (F : CompSubset X) : Prop := F.compl ∈ T
theorem isClosed_def (T : CSTopology X) (F : CompSubset X) : T.IsClosed F ↔ F.compl ∈ T := Iff.rfl

/-- Extensional collection `-T := {F ∈ E^\Disj(X) | -F ∈ T}` of closed complemented subsets. -/
def closedSet (T : CSTopology X) : ExtSubset (CompSubset X) := CompSubset.collOfPred T.IsClosed
@[simp, grind =] theorem mem_closedSet_iff {T : CSTopology X} {F : CompSubset X} :
    F ∈ T.closedSet ↔ F.compl ∈ T := Iff.rfl
@[simp] theorem isClosed_compl_iff {T : CSTopology X} {G : CompSubset X} :
    T.IsClosed G.compl ↔ G ∈ T := by rw [isClosed_def, CompSubset.compl_compl]
/-- `(X, ∅_X)` is closed in every `cs`-topology under `[IsSymmIneq X]`. -/
theorem topSubset_mem_closedSet (T : CSTopology X) : CompSubset.topSubset X ∈ T.closedSet :=
  T.botSubset_mem
/-- `(∅_X, X)` is closed in every `cs`-topology under `[IsSymmIneq X]`. -/
theorem botSubset_mem_closedSet (T : CSTopology X) : CompSubset.botSubset X ∈ T.closedSet :=
  T.topSubset_mem

/-- Closed complemented subsets are closed under binary union `F ∪ G`. -/
theorem union_mem_closedSet (T : CSTopology X) {F G : CompSubset X}
    (hF : F ∈ T.closedSet) (hG : G ∈ T.closedSet) : F.union G ∈ T.closedSet := T.inter_mem hF hG
/-- Closed complemented subsets are closed under binary intersection `F ∩ G`. -/
theorem inter_mem_closedSet (T : CSTopology X) {F G : CompSubset X}
    (hF : F ∈ T.closedSet) (hG : G ∈ T.closedSet) : F.inter G ∈ T.closedSet := T.union_mem hF hG
/-- Closed complemented subsets are closed under indexed intersections `⋂ i, F i`. -/
theorem iInter_mem_closedSet (T : CSTopology X) {I : Sort v} {F : I → CompSubset X}
    (hF : ∀ i : I, F i ∈ T.closedSet) : CompSubset.iInter F ∈ T.closedSet := T.iUnion_mem hF

/-- Closed complemented subsets are closed under collection intersections `⋂ ℱ`. -/
theorem sInter_mem_closedSet (T : CSTopology X) {ℱ : ExtSubset (CompSubset X)}
    (hℱ : ℱ ≤ T.closedSet) : CompSubset.sInter ℱ ∈ T.closedSet := by
  have heq : CompSubset.sInter ℱ = CompSubset.iInter (Subtype.val : ↥ℱ → CompSubset X) := by
    ext x
    · simp only [CompSubset.mem_pos_sInter, CompSubset.pos_iInter, ExtSubset.mem_iInter_iff,
        Subtype.forall]
    · simp only [CompSubset.mem_neg_sInter, CompSubset.neg_iInter, ExtSubset.mem_iUnion_iff,
        Subtype.exists]
      exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx⟩, fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx⟩⟩
  rw [heq]; exact T.iInter_mem_closedSet fun i ↦ hℱ i.2

/-- A complemented subset `G` is clopen in `(X, T)` if `G ∈ T` and `-G ∈ T`. -/
def IsClopen (T : CSTopology X) (G : CompSubset X) : Prop := G ∈ T ∧ G.compl ∈ T
theorem isClopen_def (T : CSTopology X) (G : CompSubset X) :
    T.IsClopen G ↔ G ∈ T ∧ G.compl ∈ T := Iff.rfl

/-- Extensional collection `Clop(X, T) := {G ∈ E^\Disj(X) | G ∈ T ∧ -G ∈ T}`. -/
def clop (T : CSTopology X) : ExtSubset (CompSubset X) := CompSubset.collOfPred T.IsClopen
@[simp, grind =] theorem mem_clop_iff {T : CSTopology X} {G : CompSubset X} :
    G ∈ T.clop ↔ G ∈ T ∧ G.compl ∈ T := Iff.rfl

/-- In the Sierpiński `cs`-space, `sierpinskiOpen` is open but not clopen. -/
theorem sierpinskiOpen_notMem_clop : sierpinskiOpen ∉ CSTopology.sierpinski.clop := fun h ↦ by
  rcases h.2 with htop | hbot | hself
  · have hf : false ∈ sierpinskiOpen.compl.pos := by rw [htop]; exact ExtSubset.mem_univ false
    rw [CompSubset.pos_compl, neg_sierpinskiOpen, ExtSubset.mem_singleton_iff] at hf; cases hf
  · have ht : true ∈ sierpinskiOpen.compl.pos := ExtSubset.mem_singleton_self true
    rw [hbot, CompSubset.pos_botSubset] at ht; exact ExtSubset.notMem_extEmpty true ht
  · have ht : true ∈ sierpinskiOpen.compl.pos := ExtSubset.mem_singleton_self true
    rw [hself, pos_sierpinskiOpen, ExtSubset.mem_singleton_iff] at ht; cases ht

/-- Extensional collection `TotClop(X, T)` of total clopen complemented subsets. -/
def totClop (T : CSTopology X) : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun G ↦ G ∈ T.clop ∧ G.IsTotal
@[simp, grind =] theorem mem_totClop_iff {T : CSTopology X} {G : CompSubset X} :
    G ∈ T.totClop ↔ (G ∈ T ∧ G.compl ∈ T) ∧ G.IsTotal := Iff.rfl

/-- The clopen complemented subsets `Clop(X, T)` form a `CompField X`. -/
def clopCompField (T : CSTopology X) : CompField X where
  carrier := T.clop
  topSubset_mem := ⟨T.topSubset_mem, T.botSubset_mem⟩
  compl_mem hG := ⟨hG.2, hG.1⟩
  union_mem hG hH := ⟨T.union_mem hG.1 hH.1, T.inter_mem hG.2 hH.2⟩
@[simp, grind =] theorem mem_clopCompField_iff {T : CSTopology X} {G : CompSubset X} :
    G ∈ T.clopCompField ↔ G ∈ T.clop := Iff.rfl

/-- On any inhabited carrier `X`, `Clop(X, T)` forms a swap algebra. -/
def clopSwapAlgebra (T : CSTopology X) [Nonempty X] : SwapAlgebra ↥T.clop where
  setoid := ⟨Eq, eq_equivalence⟩
  ineq G H := ∃ x : X, (x ∈ G.1.pos ∧ x ∈ H.1.neg) ∨ (x ∈ H.1.pos ∧ x ∈ G.1.neg)
  irrefl_of_equiv := by
    rintro G _ rfl ⟨x, ⟨hx1, hx0⟩ | ⟨hx1, hx0⟩⟩ <;> exact Ineq.irrefl x (G.1.disj x hx1 x hx0)
  sup G H := ⟨G.1.union H.1, T.clopCompField.union_mem G.2 H.2⟩
  inf G H := ⟨G.1.inter H.1, T.clopCompField.inter_mem G.2 H.2⟩
  zero := ⟨CompSubset.botSubset X, T.clopCompField.botSubset_mem⟩
  one := ⟨CompSubset.topSubset X, T.clopCompField.topSubset_mem⟩
  compl G := ⟨G.1.compl, T.clopCompField.compl_mem G.2⟩
  zeroOf G := ⟨G.1.zeroOf, T.clopCompField.zeroOf_mem G.2⟩
  oneOf G := ⟨G.1.oneOf, T.clopCompField.oneOf_mem G.2⟩
  sup_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  inf_congr h₁ h₂ := by subst h₁; subst h₂; rfl
  compl_congr h := by subst h; rfl
  zeroOf_congr h := by subst h; rfl
  oneOf_congr h := by subst h; rfl
  sup_idem G := Subtype.ext (sup_idem (a := G.1)); sup_comm G H := Subtype.ext (sup_comm G.1 H.1)
  sup_assoc G H K := Subtype.ext (sup_assoc G.1 H.1 K.1).symm
  sup_inf_left G H K := Subtype.ext (CompSubset.union_inter_distrib G.1 H.1 K.1)
  zero_ineq_one := let ⟨x₀⟩ := ‹Nonempty X›
    ⟨x₀, Or.inr ⟨ExtSubset.mem_univ x₀, ExtSubset.mem_univ x₀⟩⟩
  compl_zero := Subtype.ext CompSubset.compl_botSubset
  compl_compl G := Subtype.ext (CompSubset.compl_compl G.1)
  compl_sup G H := Subtype.ext (CompSubset.compl_union G.1 H.1)
  sup_compl G := Subtype.ext (CompSubset.union_compl G.1)
  inf_compl G := Subtype.ext (CompSubset.inter_compl G.1)
  zeroOf_sup G := Subtype.ext (CompSubset.zeroOf_union G.1)
  zero_sup G := Subtype.ext (CompSubset.botSubset_union G.1)

/-- `Clop(X, T)` is a swap algebra of Type (I). -/
theorem clopSwapAlgebra_isTypeI (T : CSTopology X) [Nonempty X] : T.clopSwapAlgebra.IsTypeI :=
  fun G H ↦ Subtype.ext ((inf_comm (G.1 ⊔ H.1) G.1).trans inf_sup_self)

/-- The total clopen complemented subsets `TotClop(X, T)` form a `BooleanAlgebra`. -/
instance instBooleanAlgebraTotClop (T : CSTopology X) : BooleanAlgebra ↥T.totClop where
  sup G H := ⟨G.1.union H.1, T.clopCompField.union_mem G.2.1 H.2.1, G.2.2.union H.2.2⟩
  inf G H := ⟨G.1.inter H.1, T.clopCompField.inter_mem G.2.1 H.2.1, G.2.2.inter H.2.2⟩
  top := ⟨CompSubset.topSubset X, T.clopCompField.topSubset_mem, CompSubset.isTotal_topSubset X⟩
  bot := ⟨CompSubset.botSubset X, T.clopCompField.botSubset_mem, CompSubset.isTotal_botSubset X⟩
  compl G := ⟨G.1.compl, T.clopCompField.compl_mem G.2.1, G.2.2.compl⟩
  sdiff G H := ⟨G.1 \ H.1, T.clopCompField.sdiff_mem G.2.1 H.2.1, G.2.2.inter H.2.2.compl⟩
  himp G H := ⟨H.1.union G.1.compl,
    T.clopCompField.union_mem H.2.1 (T.clopCompField.compl_mem G.2.1), H.2.2.union G.2.2.compl⟩
  le G H := G.1 ≤ H.1; le_refl G := le_refl G.1; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  le_sup_left G H := le_sup_left (a := G.1) (b := H.1)
  le_sup_right G H := le_sup_right (a := G.1) (b := H.1); sup_le _ _ _ := sup_le
  inf_le_left G H := inf_le_left (a := G.1) (b := H.1)
  inf_le_right G H := inf_le_right (a := G.1) (b := H.1); le_inf _ _ _ := le_inf
  le_sup_inf G H K := (CompSubset.union_inter_distrib G.1 H.1 K.1).ge
  le_top G := CompSubset.le_topSubset G.1; bot_le G := CompSubset.botSubset_le G.1
  inf_compl_le_bot G := by
    change G.1.inter G.1.compl ≤ CompSubset.botSubset X
    rw [CompSubset.inter_compl, CompSubset.le_iff, CompSubset.neg_zeroOf, CompSubset.neg_botSubset,
      (CompSubset.isTotal_def G.1).mp G.2.2]; exact ⟨le_rfl, le_rfl⟩
  top_le_sup_compl G := by
    change CompSubset.topSubset X ≤ G.1.union G.1.compl
    rw [CompSubset.union_compl, CompSubset.le_iff, CompSubset.pos_oneOf, CompSubset.pos_topSubset,
      (CompSubset.isTotal_def G.1).mp G.2.2]; exact ⟨le_rfl, le_rfl⟩
  sdiff_eq _ _ := rfl; himp_eq _ _ := rfl

/-- On any inhabited carrier `X`, `TotClop(X, T)` is a nontrivial Boolean algebra. -/
instance instNontrivialTotClop (T : CSTopology X) [Nonempty X] : Nontrivial ↥T.totClop := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; refine ⟨⊥, ⊤, fun h ↦ ExtSubset.notMem_extEmpty x₀ ?_⟩
  have hval : CompSubset.botSubset X = CompSubset.topSubset X := congrArg Subtype.val h
  change x₀ ∈ (CompSubset.botSubset X).pos; rw [hval]; exact ExtSubset.mem_univ x₀

/-- Order isomorphism identifying `↥T.totClop` with `TotalQuot T.clopSwapAlgebra`. -/
def totClopOrderIsoTotalQuot (T : CSTopology X) [Nonempty X] :
    ↥T.totClop ≃o TotalQuot T.clopSwapAlgebra where
  toFun G := TotalQuot.mk T.clopSwapAlgebra ⟨G.1, T.mem_clop_iff.mpr (T.mem_totClop_iff.mp G.2).1⟩
    <| Subtype.ext (CompSubset.ext ((CompSubset.isTotal_def G.1).mp (T.mem_totClop_iff.mp G.2).2)
      rfl)
  invFun := TotalQuot.lift
    (fun G hG ↦ ⟨G.1, T.mem_totClop_iff.mpr ⟨T.mem_clop_iff.mp G.2,
      (CompSubset.isTotal_def G.1).mpr (congrArg CompSubset.pos (congrArg Subtype.val hG))⟩⟩)
    (fun _ _ _ _ h ↦ by cases h; rfl)
  left_inv _ := rfl; right_inv := TotalQuot.ind fun _ _ ↦ rfl
  map_rel_iff' {G H} := (TotalQuot.mk_le_mk_iff _ _).trans
    ⟨fun h ↦ (sup_eq_right (a := G.1) (b := H.1)).mp (congrArg Subtype.val h),
     fun h ↦ Subtype.ext ((sup_eq_right (a := G.1) (b := H.1)).mpr h)⟩

end ClosedAndClopen

end CSTopology

/-! ### `cs`-continuity, `(csTop, csCont)`, inverse images, and `cs`-homeomorphisms -/

section CSContinuity

variable {X : Type u} {Y : Type v} {Z : Type w}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] [Ineq Z] [IsExtIneq Z]

/-- A function `f : SetoidFun X Y` is `cs`-continuous from `(X, T)` to `(Y, S)` if `f` is strongly
extensional and `f⁻¹(H) ∈ T` for every `H ∈ S`. -/
def IsCSContinuous (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) : Prop :=
  ∃ hf : f.IsStronglyExtensional, ∀ ⦃H : CompSubset Y⦄, H ∈ S → CompSubset.preimage f hf H ∈ T
theorem isCSContinuous_def (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) :
    IsCSContinuous T S f ↔ ∃ hf : f.IsStronglyExtensional,
      ∀ ⦃H : CompSubset Y⦄, H ∈ S → CompSubset.preimage f hf H ∈ T := Iff.rfl

/-- Every `cs`-continuous function is strongly extensional. -/
theorem IsCSContinuous.isStronglyExtensional {T : CSTopology X} {S : CSTopology Y}
    {f : SetoidFun X Y} (hf : IsCSContinuous T S f) : f.IsStronglyExtensional := hf.1

/-- A `cs`-continuous function pulls open complemented subsets back to open complemented subsets. -/
theorem IsCSContinuous.preimage_mem {T : CSTopology X} {S : CSTopology Y} {f : SetoidFun X Y}
    (hf : IsCSContinuous T S f) {H : CompSubset Y} (hH : H ∈ S) :
    CompSubset.preimage f hf.isStronglyExtensional H ∈ T := hf.2 hH

/-- The identity `SetoidFun` is `cs`-continuous on any `(X, T)`. -/
theorem isCSContinuous_id (T : CSTopology X) : IsCSContinuous T T (SetoidFun.id X) :=
  ⟨SetoidFun.isStronglyExtensional_id X, fun H hH ↦ by
    have hid : CompSubset.preimage (SetoidFun.id X) (SetoidFun.isStronglyExtensional_id X) H = H :=
      by ext x <;> simp
    rwa [hid]⟩

/-- Composition of `cs`-continuous functions is `cs`-continuous. -/
theorem IsCSContinuous.comp {T : CSTopology X} {S : CSTopology Y} {R : CSTopology Z}
    {g : SetoidFun Y Z} {f : SetoidFun X Y}
    (hg : IsCSContinuous S R g) (hf : IsCSContinuous T S f) : IsCSContinuous T R (g.comp f) :=
  ⟨hg.1.comp hf.1, fun _ hK ↦ CompSubset.preimage_comp g hg.1 f hf.1 _ ▸ hf.2 (hg.2 hK)⟩

/-- Pointwise setoid equivalence preserves `cs`-continuity. -/
theorem IsCSContinuous.congr {T : CSTopology X} {S : CSTopology Y} {f g : SetoidFun X Y}
    (hfg : f ≈ g) (hf : IsCSContinuous T S f) : IsCSContinuous T S g := by
  refine ⟨hf.1.congr hfg, fun H hH ↦ ?_⟩
  have heq : CompSubset.preimage g (hf.1.congr hfg) H = CompSubset.preimage f hf.1 H :=
    CompSubset.ext
      (ExtSubset.ext fun x ↦ ExtSubset.mem_preimage_iff.trans <|
        (H.pos.mem_congr (Setoid.symm (hfg x))).trans ExtSubset.mem_preimage_iff.symm)
      (ExtSubset.ext fun x ↦ ExtSubset.mem_preimage_iff.trans <|
        (H.neg.mem_congr (Setoid.symm (hfg x))).trans ExtSubset.mem_preimage_iff.symm)
  rw [heq]; exact hf.2 hH

/-- Equivalence invariance (`iff`) of `IsCSContinuous` under pointwise setoid equivalence. -/
theorem isCSContinuous_congr_iff {T : CSTopology X} {S : CSTopology Y} {f g : SetoidFun X Y}
    (hfg : f ≈ g) : IsCSContinuous T S f ↔ IsCSContinuous T S g :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr (Setoid.symm hfg)⟩

/-- Every strongly extensional map into an indiscrete `cs`-space is `cs`-continuous. -/
theorem isCSContinuous_indiscrete_right (T : CSTopology X) {f : SetoidFun X Y}
    (hf : f.IsStronglyExtensional) : IsCSContinuous T (CSTopology.indiscrete Y) f :=
  ⟨hf, by rintro H (rfl | rfl)
          · rw [CompSubset.preimage_topSubset]; exact T.topSubset_mem
          · rw [CompSubset.preimage_botSubset]; exact T.botSubset_mem⟩

/-- Every strongly extensional map out of a discrete `cs`-space is `cs`-continuous. -/
theorem isCSContinuous_discrete_left (S : CSTopology Y) {f : SetoidFun X Y}
    (hf : f.IsStronglyExtensional) : IsCSContinuous (CSTopology.discrete X) S f :=
  ⟨hf, fun _ _ ↦ CSTopology.mem_discrete _⟩

/-- Under symmetric inequalities, `cs`-continuity is equivalent to pulling back closed complemented
subsets to closed complemented subsets. -/
theorem isCSContinuous_iff_closedSet [IsSymmIneq X] [IsSymmIneq Y]
    (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) :
    IsCSContinuous T S f ↔ ∃ hf : f.IsStronglyExtensional,
      ∀ ⦃F : CompSubset Y⦄, F ∈ S.closedSet → CompSubset.preimage f hf F ∈ T.closedSet := by
  refine ⟨fun ⟨hf, hc⟩ ↦ ⟨hf, fun F hF ↦ ?_⟩, fun ⟨hf, hcl⟩ ↦ ⟨hf, fun H hH ↦ ?_⟩⟩
  · rw [CSTopology.mem_closedSet_iff, ← CompSubset.preimage_compl]; exact hc hF
  · have hpre := hcl (F := H.compl)
      (by rw [CSTopology.mem_closedSet_iff, CompSubset.compl_compl]; exact hH)
    rwa [CSTopology.mem_closedSet_iff, ← CompSubset.preimage_compl, CompSubset.compl_compl] at hpre

end CSContinuity

/-- Bundled `cs`-continuous function between `cs`-spaces, modeling `csC(X, Y)`. -/
@[ext] structure CSContFun (X Y : CSSpace.{u}) where
  /-- The underlying `SetoidFun`. -/
  toSetoidFun : SetoidFun X.carrier Y.carrier
  /-- Proof that `toSetoidFun` is `cs`-continuous. -/
  isCSContinuous : IsCSContinuous X.topology Y.topology toSetoidFun

namespace CSContFun

variable {X Y Z : CSSpace.{u}}

/-- `FunLike` coercion evaluating a `CSContFun` on elements of `X.carrier`. -/
instance instFunLike : FunLike (CSContFun X Y) X.carrier Y.carrier where
  coe f := f.toSetoidFun; coe_injective _ _ h := by ext x; exact congrFun h x
@[simp, grind =] theorem coe_mk (f : SetoidFun X.carrier Y.carrier)
    (hf : IsCSContinuous X.topology Y.topology f) (x : X.carrier) :
    (CSContFun.mk f hf : CSContFun X Y) x = f x := rfl

/-- Pointwise setoid equivalence on `CSContFun X Y`. -/
instance instSetoid (X Y : CSSpace.{u}) : Setoid (CSContFun X Y) where
  r f g := f.toSetoidFun ≈ g.toSetoidFun
  iseqv := ⟨fun f ↦ Setoid.refl f.toSetoidFun, Setoid.symm, Setoid.trans⟩

/-- Canonical Bishop inequality on `CSContFun X Y` inherited from `SetoidFun`. -/
instance instIneq (X Y : CSSpace.{u}) : Ineq (CSContFun X Y) where
  toSetoid := instSetoid X Y; ineq f g := f.toSetoidFun ≠ᵢ g.toSetoidFun
  irrefl_of_equiv h := Ineq.irrefl_of_equiv h

/-- Extensionality of the canonical inequality on `CSContFun X Y`. -/
instance instIsExtIneq (X Y : CSSpace.{u}) : IsExtIneq (CSContFun X Y) where
  ext hf hg := fun ⟨x, hx⟩ ↦ ⟨x, IsExtIneq.ext (hf x) (hg x) hx⟩

/-- The identity `CSContFun` on `X`. -/
def id (X : CSSpace.{u}) : CSContFun X X := ⟨SetoidFun.id X.carrier, isCSContinuous_id X.topology⟩
/-- Composition of bundled `CSContFun`s. -/
def comp (g : CSContFun Y Z) (f : CSContFun X Y) : CSContFun X Z :=
  ⟨g.toSetoidFun.comp f.toSetoidFun, g.isCSContinuous.comp f.isCSContinuous⟩
/-- Underlying bundled `StrExtFun` obtained by forgetting `cs`-continuity. -/
def toStrExtFun (f : CSContFun X Y) : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq :=
  ⟨f.toSetoidFun, f.isCSContinuous.isStronglyExtensional⟩

end CSContFun

/-- Morphisms in `(csTop, csCont)`: `CSContFun`s modulo pointwise setoid equivalence. -/
abbrev CSHom (X Y : CSSpace.{u}) : Type u := Quotient (CSContFun.instSetoid X Y)

/-- The category `(csTop, csCont)` of `cs`-spaces and `cs`-continuous functions. -/
instance CSSpace.instCategory : Category.{u} CSSpace.{u} where
  Hom X Y := CSHom X Y; id X := Quotient.mk' (CSContFun.id X)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (SetoidFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  comp_id f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  assoc f g h := Quotient.inductionOn₃ f g h fun f' g' h' ↦
    Quotient.sound fun x ↦ Setoid.refl (h'.toSetoidFun (g'.toSetoidFun (f'.toSetoidFun x)))

namespace CSSpace

/-- Quotient morphism constructor in `CSSpace`. -/
def homMk {X Y : CSSpace.{u}} (f : CSContFun X Y) : X ⟶ Y := Quotient.mk' f
theorem id_def (X : CSSpace.{u}) : (𝟙 X : X ⟶ X) = homMk (CSContFun.id X) := rfl
@[simp] theorem homMk_id (X : CSSpace.{u}) : homMk (CSContFun.id X) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : CSSpace.{u}} (f : CSContFun X Y) (g : CSContFun Y Z) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : CSSpace.{u}} (f g : CSContFun X Y) :
    homMk f = homMk g ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq

/-- Forgetful map embedding morphisms of `(csTop, csCont)` into `(SetExtIneq, StrExtFun)`. -/
def toSetExtIneqHom {X Y : CSSpace.{u}} : (X ⟶ Y) → (X.toSetExtIneq ⟶ Y.toSetExtIneq) :=
  Quotient.lift (fun f ↦ SetExtIneqCat.homMk f.toStrExtFun) fun _ _ h ↦ Quotient.sound h
@[simp] theorem toSetExtIneqHom_homMk {X Y : CSSpace.{u}} (f : CSContFun X Y) :
    toSetExtIneqHom (homMk f) = SetExtIneqCat.homMk f.toStrExtFun := rfl

/-- The forgetful map on hom-sets from `(csTop, csCont)` to `(SetExtIneq, StrExtFun)` is
injective. -/
theorem toSetExtIneqHom_injective {X Y : CSSpace.{u}} :
    Function.Injective (toSetExtIneqHom (X := X) (Y := Y)) := fun q₁ q₂ h ↦
  Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h' ↦
    Quotient.sound ((SetExtIneqCat.homMk_eq_iff f₁.toStrExtFun f₂.toStrExtFun).mp h')) h

end CSSpace

section PreimageFieldAndClop

variable {X : Type u} {Y : Type v}
  [Ineq X] [IsExtIneq X] [IsSymmIneq X] [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]

/-- The inverse image `f⁻¹(𝒢) := {f⁻¹(G) | G ∈ 𝒢}` of a field of complemented subsets in `Y` under
a strongly extensional `f : X → Y` is a field of complemented subsets in `X`. -/
def CompField.preimage (𝒢 : CompField Y) (f : SetoidFun X Y) (hf : f.IsStronglyExtensional) :
    CompField X where
  carrier := ExtSubset.image (CompSubset.preimageMap f hf) 𝒢.carrier
  topSubset_mem := ⟨CompSubset.topSubset Y, 𝒢.topSubset_mem,
    (CompSubset.equiv_iff_eq _ _).mpr (CompSubset.preimage_topSubset f hf)⟩
  compl_mem := fun ⟨B, hB, hBA⟩ ↦
    have heq := (CompSubset.equiv_iff_eq _ _).mp hBA
    ⟨B.compl, 𝒢.compl_mem hB,
     (CompSubset.equiv_iff_eq _ _).mpr ((CompSubset.preimage_compl f hf B).trans (heq ▸ rfl))⟩
  union_mem := fun ⟨B₁, hB₁, hB₁A₁⟩ ⟨B₂, hB₂, hB₂A₂⟩ ↦ by
    have heq₁ : CompSubset.preimage f hf B₁ = _ := (CompSubset.equiv_iff_eq _ _).mp hB₁A₁
    have heq₂ : CompSubset.preimage f hf B₂ = _ := (CompSubset.equiv_iff_eq _ _).mp hB₂A₂
    refine ⟨B₁.union B₂, 𝒢.union_mem hB₁ hB₂, (CompSubset.equiv_iff_eq _ _).mpr ?_⟩
    rw [CompSubset.preimageMap_apply, CompSubset.preimage_union, heq₁, heq₂]
@[simp, grind =] theorem CompField.mem_preimage_iff {𝒢 : CompField Y} {f : SetoidFun X Y}
    {hf : f.IsStronglyExtensional} {A : CompSubset X} :
    A ∈ 𝒢.preimage f hf ↔ ∃ B ∈ 𝒢, CompSubset.preimage f hf B = A := by
  change A ∈ ExtSubset.image (CompSubset.preimageMap f hf) 𝒢.carrier ↔ _
  simp only [ExtSubset.mem_image_iff, CompSubset.preimageMap_apply, CompSubset.equiv_iff_eq,
    CompField.mem_carrier]

/-- `cs`-continuous maps pull clopen complemented subsets back to clopen complemented subsets. -/
theorem IsCSContinuous.preimage_clop_mem {T : CSTopology X} {S : CSTopology Y}
    {f : SetoidFun X Y} (hcont : IsCSContinuous T S f) {H : CompSubset Y} (hH : H ∈ S.clop) :
    CompSubset.preimage f hcont.isStronglyExtensional H ∈ T.clop :=
  ⟨hcont.preimage_mem hH.1,
   CompSubset.preimage_compl f hcont.isStronglyExtensional H ▸ hcont.preimage_mem hH.2⟩

/-- `cs`-continuous maps pull total clopen complemented subsets back to total clopen subsets. -/
theorem IsCSContinuous.preimage_totClop_mem {T : CSTopology X} {S : CSTopology Y}
    {f : SetoidFun X Y} (hcont : IsCSContinuous T S f) {H : CompSubset Y} (hH : H ∈ S.totClop) :
    CompSubset.preimage f hcont.isStronglyExtensional H ∈ T.totClop :=
  ⟨hcont.preimage_clop_mem hH.1, hH.2.preimage hcont.isStronglyExtensional⟩

/-- For any `cs`-continuous map `f`, `f⁻¹(Clop(Y)) ⊆ Clop(X)`. -/
theorem IsCSContinuous.image_preimage_clop_le {T : CSTopology X} {S : CSTopology Y}
    {f : SetoidFun X Y} (hcont : IsCSContinuous T S f) :
    ExtSubset.image (CompSubset.preimageMap f hcont.isStronglyExtensional) S.clop ≤ T.clop := by
  rintro A ⟨H, hH, hHA⟩
  rw [← (CompSubset.equiv_iff_eq _ _).mp hHA]; exact hcont.preimage_clop_mem hH

/-- For any `cs`-continuous map `f`, `f⁻¹(TotClop(Y)) ⊆ TotClop(X)`. -/
theorem IsCSContinuous.image_preimage_totClop_le {T : CSTopology X} {S : CSTopology Y}
    {f : SetoidFun X Y} (hcont : IsCSContinuous T S f) :
    ExtSubset.image (CompSubset.preimageMap f hcont.isStronglyExtensional) S.totClop ≤
      T.totClop := by
  rintro A ⟨H, hH, hHA⟩
  rw [← (CompSubset.equiv_iff_eq _ _).mp hHA]; exact hcont.preimage_totClop_mem hH

end PreimageFieldAndClop

section HomeomorphismAndOpenClosed

variable {X : Type u} {Y : Type v} {Z : Type w}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] [Ineq Z] [IsExtIneq Z]

/-- A `cs`-homeomorphism between `(X, T)` and `(Y, S)`: a pair `(f, g)` of two-sided inverse
`cs`-continuous functions. -/
structure CSHomeo (T : CSTopology X) (S : CSTopology Y) where
  /-- Forward `cs`-continuous map `f : X → Y`. -/
  toFun : SetoidFun X Y
  /-- Inverse `cs`-continuous map `g : Y → X`. -/
  invFun : SetoidFun Y X
  /-- `cs`-continuity of `toFun`. -/
  continuous_toFun : IsCSContinuous T S toFun
  /-- `cs`-continuity of `invFun`. -/
  continuous_invFun : IsCSContinuous S T invFun
  /-- Two-sided inverse relation `f ∘ g ≈ id_Y ∧ g ∘ f ≈ id_X`. -/
  isInverse : invFun.IsInverse toFun

namespace CSHomeo

/-- Identity `cs`-homeomorphism on `(X, T)`. -/
def refl (T : CSTopology X) : CSHomeo T T :=
  ⟨SetoidFun.id X, SetoidFun.id X, isCSContinuous_id T, isCSContinuous_id T,
   SetoidFun.isInverse_id X⟩
/-- Symmetry of `cs`-homeomorphisms. -/
def symm {T : CSTopology X} {S : CSTopology Y} (e : CSHomeo T S) : CSHomeo S T :=
  ⟨e.invFun, e.toFun, e.continuous_invFun, e.continuous_toFun, ⟨e.isInverse.2, e.isInverse.1⟩⟩
/-- Composition of `cs`-homeomorphisms. -/
def trans {T : CSTopology X} {S : CSTopology Y} {R : CSTopology Z}
    (e₁ : CSHomeo T S) (e₂ : CSHomeo S R) : CSHomeo T R :=
  ⟨e₂.toFun.comp e₁.toFun, e₁.invFun.comp e₂.invFun,
   e₂.continuous_toFun.comp e₁.continuous_toFun, e₁.continuous_invFun.comp e₂.continuous_invFun,
   e₂.isInverse.comp e₁.isInverse⟩
/-- The forward map of any `cs`-homeomorphism is an inequality-injection. -/
theorem isIneqInj_toFun {T : CSTopology X} {S : CSTopology Y} (e : CSHomeo T S) :
    e.toFun.IsIneqInj :=
  (SetoidFun.isInverse_isIneqInj_iff_isStronglyExtensional e.isInverse).mpr
    e.continuous_invFun.isStronglyExtensional

end CSHomeo

/-- A function `f : SetoidFun X Y` is `cs`-open if `f` is an inequality-injection and `f(G) ∈ S`
for every `G ∈ T`. -/
def IsCSOpen (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) : Prop :=
  ∃ hfinj : f.IsIneqInj, ∀ ⦃G : CompSubset X⦄, G ∈ T → CompSubset.image f hfinj G ∈ S
theorem isCSOpen_def (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) :
    IsCSOpen T S f ↔
      ∃ hfinj : f.IsIneqInj, ∀ ⦃G : CompSubset X⦄, G ∈ T → CompSubset.image f hfinj G ∈ S := Iff.rfl

/-- A function `f : SetoidFun X Y` is `cs`-closed if `f` is an inequality-injection and `f(F) ∈ -S`
for every `F ∈ -T`. -/
def IsCSClosed [IsSymmIneq X] [IsSymmIneq Y]
    (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) : Prop :=
  ∃ hfinj : f.IsIneqInj,
    ∀ ⦃F : CompSubset X⦄, F ∈ T.closedSet → CompSubset.image f hfinj F ∈ S.closedSet
theorem isCSClosed_def [IsSymmIneq X] [IsSymmIneq Y]
    (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) :
    IsCSClosed T S f ↔ ∃ hfinj : f.IsIneqInj,
      ∀ ⦃F : CompSubset X⦄, F ∈ T.closedSet → CompSubset.image f hfinj F ∈ S.closedSet := Iff.rfl

/-- Under symmetric inequalities, `cs`-openness and `cs`-closedness coincide. -/
theorem isCSOpen_iff_isCSClosed [IsSymmIneq X] [IsSymmIneq Y]
    (T : CSTopology X) (S : CSTopology Y) (f : SetoidFun X Y) :
    IsCSOpen T S f ↔ IsCSClosed T S f := by
  refine ⟨fun ⟨hfinj, ho⟩ ↦ ⟨hfinj, fun F hF ↦ ?_⟩, fun ⟨hfinj, hc⟩ ↦ ⟨hfinj, fun G hG ↦ ?_⟩⟩
  · rw [CSTopology.mem_closedSet_iff, ← CompSubset.image_compl]; exact ho hF
  · have himg := hc (F := G.compl)
      (by rw [CSTopology.mem_closedSet_iff, CompSubset.compl_compl]; exact hG)
    rwa [CSTopology.mem_closedSet_iff, ← CompSubset.image_compl, CompSubset.compl_compl] at himg

/-- Every `cs`-homeomorphism is `cs`-open. -/
theorem CSHomeo.isCSOpen {T : CSTopology X} {S : CSTopology Y} (e : CSHomeo T S) :
    IsCSOpen T S e.toFun := by
  refine ⟨e.isIneqInj_toFun, fun G hG ↦ ?_⟩
  have hlinv := (SetoidFun.isLeftInverse_def e.invFun e.toFun).mp e.isInverse.1
  have hrinv := (SetoidFun.isRightInverse_def e.invFun e.toFun).mp e.isInverse.2
  have heq : CompSubset.image e.toFun e.isIneqInj_toFun G =
      CompSubset.preimage e.invFun e.continuous_invFun.isStronglyExtensional G :=
    CompSubset.ext
      (ExtSubset.ext fun y ↦ ExtSubset.mem_image_iff.trans <|
        ⟨fun ⟨x, hx, hfx⟩ ↦ ExtSubset.mem_preimage_iff.mpr <|
          G.pos.isExt (Setoid.trans (Setoid.symm (hrinv x)) (e.invFun.map_equiv hfx)) hx,
         fun hgy ↦ ⟨e.invFun y, ExtSubset.mem_preimage_iff.mp hgy, hlinv y⟩⟩)
      (ExtSubset.ext fun y ↦ ExtSubset.mem_image_iff.trans <|
        ⟨fun ⟨x, hx, hfx⟩ ↦ ExtSubset.mem_preimage_iff.mpr <|
          G.neg.isExt (Setoid.trans (Setoid.symm (hrinv x)) (e.invFun.map_equiv hfx)) hx,
         fun hgy ↦ ⟨e.invFun y, ExtSubset.mem_preimage_iff.mp hgy, hlinv y⟩⟩)
  rw [heq]; exact e.continuous_invFun.preimage_mem hG

/-- Every `cs`-homeomorphism is `cs`-closed under symmetric inequalities. -/
theorem CSHomeo.isCSClosed [IsSymmIneq X] [IsSymmIneq Y] {T : CSTopology X} {S : CSTopology Y}
    (e : CSHomeo T S) : IsCSClosed T S e.toFun :=
  (isCSOpen_iff_isCSClosed T S e.toFun).mp e.isCSOpen

/-- Two objects in `CSSpace` have inverse categorical morphisms iff they are `cs`-homeomorphic. -/
theorem CSSpace.exists_catInv_iff_nonempty_csHomeo (X Y : CSSpace.{u}) :
    (∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) ↔
      Nonempty (CSHomeo X.topology Y.topology) :=
  ⟨fun ⟨f, g, hfg, hgf⟩ ↦ Quotient.inductionOn₂ f g (fun f' g' hfg' hgf' ↦
      ⟨⟨f'.toSetoidFun, g'.toSetoidFun, f'.isCSContinuous, g'.isCSContinuous,
        (CSSpace.homMk_eq_iff (f'.comp g') (CSContFun.id Y)).mp hgf',
        (CSSpace.homMk_eq_iff (g'.comp f') (CSContFun.id X)).mp hfg'⟩⟩) hfg hgf,
   fun ⟨e⟩ ↦ ⟨CSSpace.homMk ⟨e.toFun, e.continuous_toFun⟩,
      CSSpace.homMk ⟨e.invFun, e.continuous_invFun⟩,
      (CSSpace.homMk_eq_iff _ (CSContFun.id X)).mpr e.isInverse.2,
      (CSSpace.homMk_eq_iff _ (CSContFun.id Y)).mpr e.isInverse.1⟩⟩

end HomeomorphismAndOpenClosed

/-! ### Relative `cs`-topology -/

section RelativeTopology

variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- The complemented subset `B_A := (A, ∅_X)` associated to `A : ExtSubset X`. -/
def CompSubset.ofPos (A : ExtSubset X) : CompSubset X :=
  ⟨A, ExtSubset.extEmpty X, ExtSubset.disj_extEmpty A⟩
@[simp, grind =] theorem CompSubset.pos_ofPos (A : ExtSubset X) :
    (CompSubset.ofPos A).pos = A := rfl
@[simp, grind =] theorem CompSubset.neg_ofPos (A : ExtSubset X) :
    (CompSubset.ofPos A).neg = ExtSubset.extEmpty X := rfl
@[simp] theorem CompSubset.ofPos_univ :
    CompSubset.ofPos (ExtSubset.univ X) = CompSubset.topSubset X := rfl

/-- `(X, ∅_X)` is the unique total complemented subset of the form `(A, ∅_X)`. -/
theorem CompSubset.isTotal_ofPos_iff {A : ExtSubset X} :
    (CompSubset.ofPos A).IsTotal ↔ A = ExtSubset.univ X := by
  rw [CompSubset.isTotal_def, CompSubset.dom_def, CompSubset.pos_ofPos, CompSubset.neg_ofPos]
  have hdom : A.union (ExtSubset.extEmpty X) = A := by ext x; simp
  rw [hdom]

/-- Ambient restriction `0_{B_A} ∪ (B_A ∩ G)` of `G : CompSubset X` to `B_A = (A, ∅_X)`. -/
def CompSubset.relRestrict (A : ExtSubset X) (G : CompSubset X) : CompSubset X :=
  (CompSubset.ofPos A).zeroOf.union ((CompSubset.ofPos A).inter G)

/-- Explicit component formula `0_{B_A} ∪ (B_A ∩ G) = (A ∩ G¹, A ∩ G⁰)`. -/
theorem CompSubset.relRestrict_eq_mk (A : ExtSubset X) (G : CompSubset X) :
    CompSubset.relRestrict A G =
      ⟨A.inter G.pos, A.inter G.neg, G.disj.mono (fun _ h ↦ h.2) (fun _ h ↦ h.2)⟩ := by
  ext x <;> simp [CompSubset.relRestrict]
@[simp, grind =] theorem CompSubset.pos_relRestrict (A : ExtSubset X) (G : CompSubset X) :
    (CompSubset.relRestrict A G).pos = A.inter G.pos :=
  congrArg CompSubset.pos (CompSubset.relRestrict_eq_mk A G)
@[simp, grind =] theorem CompSubset.neg_relRestrict (A : ExtSubset X) (G : CompSubset X) :
    (CompSubset.relRestrict A G).neg = A.inter G.neg :=
  congrArg CompSubset.neg (CompSubset.relRestrict_eq_mk A G)

/-- For any coinhabited `B = (A¹, A⁰)`, `0_B ∪ (B ∩ 0_X) ≠ (∅_X, A¹)`. -/
theorem CompSubset.zeroOf_union_inter_botSubset_ne_of_isCoinhabited {B : CompSubset X}
    (hB : B.IsCoinhabited) :
    B.zeroOf.union (B.inter (CompSubset.botSubset X)) ≠
      ⟨ExtSubset.extEmpty X, B.pos, ExtSubset.extEmpty_disj B.pos⟩ := by
  rcases hB with ⟨x, hx0⟩; intro heq
  have hx : x ∈ (B.zeroOf.union (B.inter (CompSubset.botSubset X))).neg := ⟨Or.inr hx0, Or.inl hx0⟩
  rw [heq] at hx; exact Ineq.irrefl x (B.disj x hx x hx0)

/-- The canonical inclusion of `↥A` into `X` maps `∅_A` onto `∅_X`. -/
theorem ExtSubset.image_incl_extEmpty (A : ExtSubset X) :
    ExtSubset.image A.incl (ExtSubset.extEmpty ↥A) = ExtSubset.extEmpty X :=
  ExtSubset.image_extEmpty A.isStronglyExtensional_incl.2.1

omit [IsExtIneq X] in
/-- Direct image of `↥A` under `A.incl` equals `A`. -/
theorem ExtSubset.image_incl_univ (A : ExtSubset X) :
    ExtSubset.image A.incl (ExtSubset.univ ↥A) = A :=
  ExtSubset.ext fun x ↦
    ⟨fun ⟨a, _, ha⟩ ↦ A.isExt ha a.2, fun hx ↦ ⟨⟨x, hx⟩, Setoid.refl _, Setoid.refl x⟩⟩

/-- `CompSubset.relRestrict A G` coincides with `A.incl(A.incl⁻¹(G))`. -/
theorem CompSubset.relRestrict_eq_image_preimage_incl (A : ExtSubset X) (G : CompSubset X) :
    CompSubset.relRestrict A G =
      CompSubset.image A.incl A.isStronglyExtensional_incl.2.1
        (CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 G) := by
  ext x
  · rw [CompSubset.pos_relRestrict, CompSubset.pos_image, CompSubset.pos_preimage,
      ExtSubset.image_preimage_eq_inter_image_univ, ExtSubset.image_incl_univ]; exact and_comm
  · rw [CompSubset.neg_relRestrict, CompSubset.neg_image, CompSubset.neg_preimage,
      ExtSubset.image_preimage_eq_inter_image_univ, ExtSubset.image_incl_univ]; exact and_comm

/-- Ambient relative `cs`-topology collection `T_{B_A} := {0_{B_A} ∪ (B_A ∩ G) | G ∈ T}`. -/
def CSTopology.relCompColl (T : CSTopology X) (A : ExtSubset X) : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun H ↦ ∃ G ∈ T, H = CompSubset.relRestrict A G
@[simp, grind =] theorem CSTopology.mem_relCompColl_iff {T : CSTopology X} {A : ExtSubset X}
    {H : CompSubset X} : H ∈ T.relCompColl A ↔ ∃ G ∈ T, H = CompSubset.relRestrict A G := Iff.rfl

/-- For `B_A = (X, ∅_X)`, the ambient relative collection `T_{B_A}` coincides with `T`. -/
theorem CSTopology.relCompColl_univ (T : CSTopology X) :
    T.relCompColl (ExtSubset.univ X) = T.carrier := by
  have hid : ∀ G : CompSubset X, CompSubset.relRestrict (ExtSubset.univ X) G = G :=
    fun G ↦ by ext x <;> simp
  ext H; simp only [CSTopology.mem_relCompColl_iff, CSTopology.mem_carrier]
  exact ⟨fun ⟨G, hG, heq⟩ ↦ heq ▸ (hid G).symm ▸ hG, fun hH ↦ ⟨H, hH, (hid H).symm⟩⟩

/-- `B_A = (A, ∅_X)` belongs to the ambient relative collection `T_{B_A}`. -/
theorem CSTopology.ofPos_mem_relCompColl (T : CSTopology X) (A : ExtSubset X) :
    CompSubset.ofPos A ∈ T.relCompColl A :=
  ⟨CompSubset.topSubset X, T.topSubset_mem, by ext x <;> simp⟩

/-- `(∅_X, A)` belongs to the ambient relative collection `T_{B_A}`. -/
theorem CSTopology.botOfPos_mem_relCompColl (T : CSTopology X) (A : ExtSubset X) :
    ⟨ExtSubset.extEmpty X, A, ExtSubset.extEmpty_disj A⟩ ∈ T.relCompColl A :=
  ⟨CompSubset.botSubset X, T.botSubset_mem, by ext x <;> simp⟩

/-- Under `[IsSymmIneq X]`, `-B_A = (∅_X, A)` belongs to `T_{B_A}`. -/
theorem CSTopology.compl_ofPos_mem_relCompColl [IsSymmIneq X] (T : CSTopology X)
    (A : ExtSubset X) : (CompSubset.ofPos A).compl ∈ T.relCompColl A :=
  T.botOfPos_mem_relCompColl A

/-- `T_{B_A}` is closed under binary intersection in `CompSubset X`. -/
theorem CSTopology.inter_mem_relCompColl (T : CSTopology X) (A : ExtSubset X)
    {H₁ H₂ : CompSubset X} (h₁ : H₁ ∈ T.relCompColl A) (h₂ : H₂ ∈ T.relCompColl A) :
    H₁.inter H₂ ∈ T.relCompColl A := by
  rcases h₁ with ⟨G₁, hG₁, rfl⟩; rcases h₂ with ⟨G₂, hG₂, rfl⟩
  refine ⟨G₁.inter G₂, T.inter_mem hG₁ hG₂, ?_⟩
  ext x <;> simp only [CompSubset.pos_inter, CompSubset.neg_inter, CompSubset.pos_relRestrict,
    CompSubset.neg_relRestrict, ExtSubset.mem_inter_iff, ExtSubset.mem_union_iff] <;> tauto

/-- Bishop-distributivity identity for `CompSubset.relRestrict` over any index type `I`. -/
theorem CompSubset.relRestrict_iUnion_eq {I : Sort v} (A : ExtSubset X) (G : I → CompSubset X) :
    CompSubset.relRestrict A (CompSubset.iUnion G) =
      (CompSubset.ofPos A).zeroOf.union
        (CompSubset.iUnion fun i ↦ CompSubset.relRestrict A (G i)) :=
  (CompSubset.bishop_distrib_iUnion (CompSubset.ofPos A) G).trans <| by
    ext x
    · simp [CompSubset.pos_relRestrict]
    · simp only [CompSubset.neg_union, CompSubset.neg_zeroOf, CompSubset.mem_dom_iff,
        CompSubset.pos_ofPos, CompSubset.neg_ofPos, CompSubset.neg_iUnion, CompSubset.neg_inter,
        CompSubset.neg_relRestrict, ExtSubset.mem_inter_iff, ExtSubset.mem_union_iff,
        ExtSubset.notMem_extEmpty, or_false, false_or, ExtSubset.mem_iInter_iff]
      exact ⟨fun ⟨hxA, h⟩ ↦ ⟨hxA, fun i ↦ ⟨hxA, h i⟩⟩, fun ⟨hxA, h⟩ ↦ ⟨hxA, fun i ↦ (h i).2⟩⟩

/-- For any (possibly empty) `I`, `0_{B_A} ∪ ⋃ i, K i ∈ T_{B_A}` whenever every `K i ∈ T_{B_A}`. -/
theorem CSTopology.zeroOf_union_iUnion_mem_relCompColl (T : CSTopology X) (A : ExtSubset X)
    {I : Sort v} {K : I → CompSubset X} (hK : ∀ i : I, K i ∈ T.relCompColl A) :
    (CompSubset.ofPos A).zeroOf.union (CompSubset.iUnion K) ∈ T.relCompColl A := by
  let G : I → CompSubset X := fun i ↦ Classical.choose (hK i)
  have hKG : K = fun i ↦ CompSubset.relRestrict A (G i) :=
    funext fun i ↦ (Classical.choose_spec (hK i)).2
  exact ⟨CompSubset.iUnion G, T.iUnion_mem fun i ↦ (Classical.choose_spec (hK i)).1,
    by rw [hKG, ← CompSubset.relRestrict_iUnion_eq A G]⟩

/-- When `I` is inhabited, `0_{B_A} ∪ (B_A ∩ ⋃ i, G i) = ⋃ i, (0_{B_A} ∪ (B_A ∩ G i))`. -/
theorem CompSubset.relRestrict_iUnion_eq_of_nonempty {I : Sort v} [Nonempty I] (A : ExtSubset X)
    (G : I → CompSubset X) :
    CompSubset.relRestrict A (CompSubset.iUnion G) =
      CompSubset.iUnion (fun i ↦ CompSubset.relRestrict A (G i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›; rw [CompSubset.relRestrict_iUnion_eq A G]; ext x
  · simp
  · simp only [CompSubset.neg_union, CompSubset.neg_zeroOf, CompSubset.mem_dom_iff,
      CompSubset.pos_ofPos, CompSubset.neg_ofPos, CompSubset.neg_iUnion, CompSubset.neg_relRestrict,
      ExtSubset.mem_inter_iff, ExtSubset.notMem_extEmpty, or_false, ExtSubset.mem_iInter_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h i₀).1, h⟩⟩

/-- When `I` is inhabited, `T_{B_A}` is closed under `CompSubset.iUnion` in `CompSubset X`. -/
theorem CSTopology.iUnion_mem_relCompColl (T : CSTopology X) (A : ExtSubset X)
    {I : Sort v} [Nonempty I] {K : I → CompSubset X} (hK : ∀ i : I, K i ∈ T.relCompColl A) :
    CompSubset.iUnion K ∈ T.relCompColl A := by
  let G : I → CompSubset X := fun i ↦ Classical.choose (hK i)
  have hKG : K = fun i ↦ CompSubset.relRestrict A (G i) :=
    funext fun i ↦ (Classical.choose_spec (hK i)).2
  exact ⟨CompSubset.iUnion G, T.iUnion_mem fun i ↦ (Classical.choose_spec (hK i)).1,
    by rw [hKG, CompSubset.relRestrict_iUnion_eq_of_nonempty A G]⟩

/-- Genuine relative `CSTopology ↥A` induced on the subtype `↥A`. -/
def CSTopology.restrict (T : CSTopology X) (A : ExtSubset X) : CSTopology ↥A where
  carrier := CompSubset.collOfPred fun H ↦
    ∃ G ∈ T, CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 G = H
  topSubset_mem' := ⟨CompSubset.topSubset X, T.topSubset_mem,
    CompSubset.preimage_topSubset A.incl A.isStronglyExtensional_incl.1⟩
  botSubset_mem' := ⟨CompSubset.botSubset X, T.botSubset_mem,
    CompSubset.preimage_botSubset A.incl A.isStronglyExtensional_incl.1⟩
  inter_mem' := fun ⟨G₁, hG₁, h₁⟩ ⟨G₂, hG₂, h₂⟩ ↦
    ⟨G₁.inter G₂, T.inter_mem hG₁ hG₂, by rw [CompSubset.preimage_inter, h₁, h₂]⟩
  iUnion_mem' H hH :=
    let G := fun i ↦ Classical.choose (hH i)
    ⟨CompSubset.iUnion G, T.iUnion_mem fun i ↦ (Classical.choose_spec (hH i)).1, by
      rw [CompSubset.preimage_iUnion]
      congr 1; exact funext fun i ↦ (Classical.choose_spec (hH i)).2⟩
@[simp, grind =] theorem CSTopology.mem_restrict_iff {T : CSTopology X} {A : ExtSubset X}
    {H : CompSubset ↥A} : H ∈ T.restrict A ↔
      ∃ G ∈ T, CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 G = H := Iff.rfl

/-- The canonical inclusion `A.incl : ↥A → X` is `cs`-continuous from `T.restrict A` to `T`. -/
theorem CSTopology.isCSContinuous_incl (T : CSTopology X) (A : ExtSubset X) :
    IsCSContinuous (T.restrict A) T A.incl :=
  ⟨A.isStronglyExtensional_incl.1, fun G hG ↦ ⟨G, hG, rfl⟩⟩

/-- `T.restrict A` is the coarsest `cs`-topology on `↥A` making `A.incl` `cs`-continuous. -/
theorem CSTopology.restrict_le_iff_isCSContinuous (T : CSTopology X) (A : ExtSubset X)
    (R : CSTopology ↥A) : T.restrict A ≤ R ↔ IsCSContinuous R T A.incl :=
  ⟨fun hle ↦ ⟨A.isStronglyExtensional_incl.1, fun G hG ↦ hle ⟨G, hG, rfl⟩⟩,
   fun ⟨_, hcont⟩ _ ⟨_, hGT, heq⟩ ↦ heq ▸ hcont hGT⟩

/-- Order isomorphism identifying `T.restrict A` on `↥A` with `T.relCompColl A`. -/
def CSTopology.restrictOrderIsoRelCompColl (T : CSTopology X) (A : ExtSubset X) :
    ↥(T.restrict A) ≃o ↥(T.relCompColl A) :=
  let hse := A.isStronglyExtensional_incl.1; let hstr := A.isStronglyExtensional_incl.2
  { toFun := fun H ↦ ⟨CompSubset.image A.incl hstr.1 H.1, by
      rcases H.2 with ⟨G, hGT, hGH⟩
      rw [← hGH]; exact ⟨G, hGT, (CompSubset.relRestrict_eq_image_preimage_incl A G).symm⟩⟩
    invFun := fun K ↦ ⟨CompSubset.preimage A.incl hse K.1, by
      rcases K.2 with ⟨G, hGT, hKG⟩; refine ⟨G, hGT, ?_⟩
      rw [hKG, CompSubset.relRestrict_eq_image_preimage_incl, CompSubset.preimage_image hse hstr]⟩
    left_inv := fun H ↦ Subtype.ext (CompSubset.preimage_image hse hstr H.1)
    right_inv := fun K ↦ by
      apply Subtype.ext; rcases K.2 with ⟨G, _, hKG⟩
      change CompSubset.image A.incl hstr.1 (CompSubset.preimage A.incl hse K.1) = K.1
      rw [hKG, CompSubset.relRestrict_eq_image_preimage_incl, CompSubset.preimage_image hse hstr]
    map_rel_iff' := @fun H₁ H₂ ↦
      ⟨fun h ↦ (CompSubset.preimage_image hse hstr H₁.1).symm.le.trans <|
         (CompSubset.preimage_mono hse h).trans (CompSubset.preimage_image hse hstr H₂.1).le,
       fun h ↦ CompSubset.image_mono hstr.1 h⟩ }

end RelativeTopology

/-- On `ℝ` with `A = (-1, 1)` and `I = Empty`, the ambient union
`⋃_{i ∈ ∅} (0_{B_A} ∪ (B_A ∩ G i)) = (∅_ℝ, ℝ)` differs from
`0_{B_A} ∪ (B_A ∩ ⋃_{i ∈ ∅} G i) = (∅_ℝ, (-1, 1))` and lies outside `T.relCompColl A`. -/
theorem not_relCompColl_iUnion_empty_real :
    let A : ExtSubset ℝ := ExtSubset.realOpenBall 0 1
    let G : Empty → CompSubset ℝ := Empty.elim
    CompSubset.relRestrict A (CompSubset.iUnion G) ≠
      CompSubset.iUnion (fun i ↦ CompSubset.relRestrict A (G i)) ∧
    CompSubset.iUnion (fun i ↦ CompSubset.relRestrict A (G i)) ∉
      (CSTopology.discrete ℝ).relCompColl A := by
  intro A G
  have hnotMem : (2 : ℝ) ∉ A := by rw [ExtSubset.mem_realOpenBall_iff, Real.dist_eq]; norm_num
  have h2rhs : (2 : ℝ) ∈ (CompSubset.iUnion (fun i ↦ CompSubset.relRestrict A (G i))).neg :=
    ExtSubset.mem_iInter_iff.mpr fun i ↦ Empty.elim i
  refine ⟨fun heq ↦ ?_, fun ⟨_, _, heq⟩ ↦ ?_⟩
  · rw [← heq, CompSubset.neg_relRestrict] at h2rhs; exact hnotMem h2rhs.1
  · rw [heq, CompSubset.neg_relRestrict] at h2rhs; exact hnotMem h2rhs.1

/-! ### Quotient and co-quotient `cs`-topologies -/

namespace CSTopology

section QuotientAndCoquotient

variable {X : Type u} {Y : Type v} {Z : Type w}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] [Ineq Z] [IsExtIneq Z]

/-- The quotient `cs`-topology `T_φ := {H ∈ E^\Disj(Y) | φ⁻¹(H) ∈ T}` on `Y` determined by a
strongly extensional map `φ : X → Y`. -/
def quotient (T : CSTopology X) (φ : SetoidFun X Y) (hφ : φ.IsStronglyExtensional) :
    CSTopology Y where
  carrier := CompSubset.collOfPred fun H ↦ CompSubset.preimage φ hφ H ∈ T
  topSubset_mem' := CompSubset.mem_collOfPred_iff.mpr <|
    by rw [CompSubset.preimage_topSubset]; exact T.topSubset_mem
  botSubset_mem' := CompSubset.mem_collOfPred_iff.mpr <|
    by rw [CompSubset.preimage_botSubset]; exact T.botSubset_mem
  inter_mem' h₁ h₂ := CompSubset.mem_collOfPred_iff.mpr <|
    by rw [CompSubset.preimage_inter]; exact T.inter_mem h₁ h₂
  iUnion_mem' H hH := CompSubset.mem_collOfPred_iff.mpr <|
    by rw [CompSubset.preimage_iUnion]; exact T.iUnion_mem hH
@[simp, grind =] theorem mem_quotient_iff {T : CSTopology X} {φ : SetoidFun X Y}
    {hφ : φ.IsStronglyExtensional} {H : CompSubset Y} :
    H ∈ T.quotient φ hφ ↔ CompSubset.preimage φ hφ H ∈ T := Iff.rfl

/-- `φ` is `cs`-continuous into `T.quotient φ hφ`. -/
theorem isCSContinuous_quotient (T : CSTopology X) (φ : SetoidFun X Y)
    (hφ : φ.IsStronglyExtensional) : IsCSContinuous T (T.quotient φ hφ) φ := ⟨hφ, fun _ hH ↦ hH⟩

/-- `T.quotient φ hφ` is the finest `cs`-topology on `Y` making `φ` `cs`-continuous. -/
theorem le_quotient_iff_isCSContinuous (T : CSTopology X) (S : CSTopology Y)
    {φ : SetoidFun X Y} (hφ : φ.IsStronglyExtensional) :
    S ≤ T.quotient φ hφ ↔ IsCSContinuous T S φ :=
  ⟨fun hle ↦ ⟨hφ, fun _ hH ↦ hle hH⟩, fun ⟨_, hcont⟩ _ hH ↦ hcont hH⟩

/-- Universal property of `T.quotient φ hφ` for postcomposition with strongly extensional `g`. -/
theorem isCSContinuous_quotient_iff (T : CSTopology X) (R : CSTopology Z)
    {φ : SetoidFun X Y} (hφ : φ.IsStronglyExtensional) {g : SetoidFun Y Z}
    (hg : g.IsStronglyExtensional) :
    IsCSContinuous (T.quotient φ hφ) R g ↔ IsCSContinuous T R (g.comp φ) :=
  ⟨fun hgcont ↦ hgcont.comp (T.isCSContinuous_quotient φ hφ),
   fun ⟨_, hcomp⟩ ↦ ⟨hg, fun K hK ↦ by
     rw [mem_quotient_iff, ← CompSubset.preimage_comp g hg φ hφ K]; exact hcomp hK⟩⟩

/-- The `cs`-co-quotient topology `T_θ := {G ∈ E^\Disj(X) | θ(G) ∈ S}` on `X` determined by a
surjective strong injection `θ : X → Y`. -/
def coquotient (S : CSTopology Y) (θ : SetoidFun X Y)
    (hθstr : θ.IsStrongInj) (hθsurj : θ.IsSurjection) : CSTopology X :=
  have huniv : ExtSubset.image θ (ExtSubset.univ X) = ExtSubset.univ Y := by
    ext y; simp [ExtSubset.mem_image_iff, hθsurj y]
  CSTopology.ofSUnion (CompSubset.collOfPred fun G ↦ CompSubset.image θ hθstr.1 G ∈ S)
    (CompSubset.mem_collOfPred_iff.mpr <| by
      have htop : CompSubset.image θ hθstr.1 (CompSubset.topSubset X) = CompSubset.topSubset Y := by
        rw [CompSubset.image_topSubset]; congr 1
      rw [htop]; exact S.topSubset_mem)
    (CompSubset.mem_collOfPred_iff.mpr <| by
      have hbot : CompSubset.image θ hθstr.1 (CompSubset.botSubset X) = CompSubset.botSubset Y := by
        rw [CompSubset.image_botSubset]; congr 1
      rw [hbot]; exact S.botSubset_mem)
    (fun h₁ h₂ ↦ CompSubset.mem_collOfPred_iff.mpr <|
      by rw [CompSubset.image_inter hθstr]; exact S.inter_mem h₁ h₂)
    (fun hℋ ↦ CompSubset.mem_collOfPred_iff.mpr <| by
      rw [CompSubset.image_sUnion_of_isSurjection hθstr hθsurj]
      exact S.sUnion_mem fun _ ⟨G, hG, hGB⟩ ↦ (CompSubset.equiv_iff_eq _ _).mp hGB ▸ hℋ hG)
@[simp, grind =] theorem mem_coquotient_iff {S : CSTopology Y} {θ : SetoidFun X Y}
    {hθstr : θ.IsStrongInj} {hθsurj : θ.IsSurjection} {G : CompSubset X} :
    G ∈ S.coquotient θ hθstr hθsurj ↔ CompSubset.image θ hθstr.1 G ∈ S := Iff.rfl

/-- Every surjective strong injection `θ` is `cs`-open from `S.coquotient θ hθstr hθsurj` to `S`. -/
theorem isCSOpen_coquotient (S : CSTopology Y) (θ : SetoidFun X Y)
    (hθstr : θ.IsStrongInj) (hθsurj : θ.IsSurjection) :
    IsCSOpen (S.coquotient θ hθstr hθsurj) S θ := ⟨hθstr.1, fun _ hG ↦ hG⟩

/-- When `θ` is also strongly extensional, `θ` is `cs`-continuous from
`S.coquotient θ hθstr hθsurj` to `S`. -/
theorem isCSContinuous_coquotient (S : CSTopology Y) {θ : SetoidFun X Y}
    (hθse : θ.IsStronglyExtensional) (hθstr : θ.IsStrongInj) (hθsurj : θ.IsSurjection) :
    IsCSContinuous (S.coquotient θ hθstr hθsurj) S θ :=
  ⟨hθse, fun H hH ↦ by
    rw [mem_coquotient_iff, CompSubset.image_preimage hθse hθstr.1 hθsurj H]; exact hH⟩

end QuotientAndCoquotient

end CSTopology

/-- Without surjectivity of `θ`, `{G | θ(G) ∈ S}` need not contain `1_X`: for `θ : Unit → Bool`
(`() ↦ false`) and `S = indiscrete Bool`, `θ(1_Unit) ∉ S`. -/
theorem not_topSubset_image_mem_indiscrete_without_surjection :
    let _ : Ineq Unit := Ineq.ofEq Unit; let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
    ∃ (θ : SetoidFun Unit Bool) (hθstr : θ.IsStrongInj),
      θ.IsStronglyExtensional ∧
        CompSubset.image θ hθstr.1 (CompSubset.topSubset Unit) ∉ CSTopology.indiscrete Bool := by
  let _ : Ineq Unit := Ineq.ofEq Unit; let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
  let θ : SetoidFun Unit Bool := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  let hθinj : θ.IsIneqInj := fun _ _ h ↦ False.elim (h rfl)
  refine ⟨θ, ⟨hθinj, fun _ _ _ ↦ rfl⟩, fun _ _ h ↦ False.elim (Ineq.irrefl false h), ?_⟩
  rintro (htop | hbot)
  · have ht : true ∈ (CompSubset.image θ hθinj (CompSubset.topSubset Unit)).pos := by
      rw [htop]; exact ExtSubset.mem_univ true
    rcases ht with ⟨_, _, hfalse⟩; cases hfalse
  · have hf : false ∈ (CompSubset.image θ hθinj (CompSubset.topSubset Unit)).pos :=
      ⟨(), ExtSubset.mem_univ (), rfl⟩
    rw [hbot, CompSubset.pos_botSubset] at hf; exact ExtSubset.notMem_extEmpty false hf

end Papers.arxiv_2312_17095
