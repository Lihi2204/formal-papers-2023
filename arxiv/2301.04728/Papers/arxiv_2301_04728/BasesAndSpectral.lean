module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayberk Tosun, Martín Hötzel Escardó, "Patch
   Locale of a Spectral Locale in Univalent Type Theory", arXiv:2301.04728 (v1),
   https://arxiv.org/abs/2301.04728v1, DOI: https://doi.org/10.46298/entics.10808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.Nucleus
public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Directed
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Topology.Category.Locale

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Small Bases, Spectral Locales, Regular Locales, and Stone Locales

Formalizes Sections 2 and 3 of Tosun and Escardó, *Patch Locale of a Spectral Locale in Univalent
Type Theory* (`arXiv:2301.04728v1`), stated on Mathlib's `Order.Frame`, `FrameHom`, `Locale`,
`Nucleus`, and `IsCompactElement`, and `PaperLib`'s `Order.WayBelow`, `Order.RatherBelow`,
`Order.IsRegularFrame`, and `Order.IsCoherentFrame`.

## Main declarations

- `Prenucleus`: inflationary binary-meet-preserving endomorphisms of a meet-semilattice.
- `IsSmallDirected`, `SmallFamily`, `SmallFamily.subfamily`: small indexed families and
  directedness.
- `IsBasis`, `HasSmallBasis`, `IsFiniteJoinClosed`, `IsFiniteMeetClosed`, `joinClosure`,
  `meetClosure`: small bases for frames and closure under finite joins and finite meets.
- `SmallWayBelow`, `smallWayBelow_iff_wayBelow`, `IsSmallCompact`,
  `isSmallCompact_iff_isCompactElement`, `IsCompactFrame`: equivalence of small-family and set-based
  way-below and compactness in frames with small bases.
- `IsSpectralFrame`, `IsSpectralHom`, `IsSpectralFrame.isCoherentFrame`,
  `exists_eq_of_isCompactElement`: spectral locales, spectral maps, coherence, and the compact
  basis membership theorem.
- `IsClopen`, `IsZeroDimensionalFrame`, `HasSmallRegularBasis`,
  `IsZeroDimensionalFrame.hasSmallRegularBasis`, `IsZeroDimensionalFrame.isRegularFrame`,
  `wayBelow_implies_ratherBelow`, `ratherBelow_implies_wayBelow`: zero-dimensional and regular
  locales and the coincidence of `Order.WayBelow` and `Order.RatherBelow`.
- `IsStoneFrame`, `isCompactElement_iff_isClopen_of_isStoneFrame`, `IsStoneFrame.isSpectralFrame`,
  `isSpectralHom_of_isStoneFrame`: Stone locales, coincidence of compact and clopen elements, and
  inclusion of Stone locales into spectral locales.

## Source correspondence

- `patch-mfps.tex` (`arXiv:2301.04728v1`):
  - `sec:foundations`: `SmallFamily`, `SmallFamily.subfamily`, `IsSmallDirected`, `Prenucleus`.
  - `sec:spec-and-stone` (`defn:basis`–`defn:stone` and Stone compactness/clopenness):
    `IsBasis`, `HasSmallBasis`, `SmallWayBelow`, `subsingleton_smallWayBelow`, `IsSmallCompact`,
    `IsCompactFrame`, `IsSpectralFrame`, `IsSpectralHom`, `exists_eq_of_isCompactElement`,
    `IsClopen`, `ratherBelow_of_ratherBelow_of_le`, `ratherBelow_of_le_of_ratherBelow`
    (`prop:well-inside-upwards-downwards`), `IsZeroDimensionalFrame`, `HasSmallRegularBasis`,
    `IsZeroDimensionalFrame.hasSmallRegularBasis`, `wayBelow_implies_ratherBelow`,
    `smallWayBelow_implies_ratherBelow`, `ratherBelow_implies_wayBelow`,
    `ratherBelow_implies_smallWayBelow`, `IsStoneFrame`,
    `isCompactElement_iff_isClopen_of_isStoneFrame`, `IsStoneFrame.isSpectralFrame`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04728

open Order

/-! ### Small families, directedness, and prenuclei -/

section Families

universe w u

/-- A `w`-small family of elements of a type `A`. -/
structure SmallFamily (A : Type u) : Type (max u (w + 1)) where
  /-- Index type of the family. -/
  idx : Type w
  /-- Map from indices to `A`. -/
  val : idx → A

namespace SmallFamily

/-- Construct a subfamily of `(ι, f)` via `(J, g)` on `ι`. -/
def subfamily {A : Type u} (F : SmallFamily.{w} A) (G : SmallFamily.{w} F.idx) :
    SmallFamily.{w} A where
  idx := G.idx
  val j := F.val (G.val j)

@[simp] lemma subfamily_idx {A : Type u} (F : SmallFamily.{w} A) (G : SmallFamily.{w} F.idx) :
    (F.subfamily G).idx = G.idx := rfl

@[simp] lemma subfamily_val {A : Type u} (F : SmallFamily.{w} A) (G : SmallFamily.{w} F.idx)
    (j : G.idx) : (F.subfamily G).val j = F.val (G.val j) := rfl

end SmallFamily

/-- A family `f : ι → A` in a preorder is directed if `ι` is nonempty and every pair of indices
has a common upper bound. -/
def IsSmallDirected {A : Type*} [Preorder A] {ι : Type*} (f : ι → A) : Prop :=
  Nonempty ι ∧ Directed (· ≤ ·) f

/-- Unfolding characterization of `IsSmallDirected`. -/
theorem isSmallDirected_def {A : Type*} [Preorder A] {ι : Type*} (f : ι → A) :
    IsSmallDirected f = (Nonempty ι ∧ Directed (· ≤ ·) f) := rfl

@[simp, grind =]
theorem isSmallDirected_iff {A : Type*} [Preorder A] {ι : Type*} (f : ι → A) :
    IsSmallDirected f ↔ Nonempty ι ∧ Directed (· ≤ ·) f := Iff.rfl

/-- The range of a `IsSmallDirected` family is a nonempty directed set. -/
theorem IsSmallDirected.range_nonempty_directedOn {A : Type*} [Preorder A] {ι : Type*}
    {f : ι → A} (hf : IsSmallDirected f) :
    (Set.range f).Nonempty ∧ DirectedOn (· ≤ ·) (Set.range f) :=
  ⟨@Set.range_nonempty _ _ hf.1 f, hf.2.directedOn_range⟩

/-- A nonempty directed set `S : Set A` yields a directed family on `{x : A // x ∈ S}`. -/
theorem isSmallDirected_subtype_of_directedOn {A : Type*} [Preorder A] {S : Set A}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    IsSmallDirected (Subtype.val : S → A) := by
  refine ⟨⟨⟨hne.some, hne.some_mem⟩⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
  exact ⟨⟨z, hz⟩, hxz, hyz⟩

end Families

/-- A prenucleus on a meet-semilattice `L` is an inflationary binary-meet-preserving
endofunction. -/
structure Prenucleus (L : Type*) [SemilatticeInf L] extends InfHom L L where
  /-- A prenucleus is inflationary. -/
  le_apply' (x : L) : x ≤ toFun x

namespace Prenucleus

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L]

instance instFunLike : FunLike (Prenucleus L) L L where
  coe p := p.toFun
  coe_injective p q h := by
    obtain ⟨⟨_, _⟩, _⟩ := p
    obtain ⟨⟨_, _⟩, _⟩ := q
    congr!

instance instInfHomClass : InfHomClass (Prenucleus L) L L where
  map_inf p := p.map_inf'

@[simp] lemma toFun_eq_coe (p : Prenucleus L) : p.toFun = p := rfl
@[simp] lemma coe_toInfHom (p : Prenucleus L) : ⇑p.toInfHom = p := rfl
@[simp] lemma coe_mk (f : InfHom L L) (h) : ⇑(mk f h) = f := rfl

@[ext] lemma ext {p q : Prenucleus L} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext p q h

instance instPartialOrder : PartialOrder (Prenucleus L) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

@[simp, norm_cast] lemma coe_le_coe {p q : Prenucleus L} : ⇑p ≤ q ↔ p ≤ q := Iff.rfl

/-- A prenucleus is inflationary: `x ≤ p x`. -/
lemma le_apply (p : Prenucleus L) (x : L) : x ≤ p x := p.le_apply' x

/-- A prenucleus is monotone. -/
lemma monotone (p : Prenucleus L) : Monotone p := OrderHomClass.mono p

/-- A prenucleus preserves binary meets. -/
lemma map_inf (p : Prenucleus L) (x y : L) : p (x ⊓ y) = p x ⊓ p y := InfHomClass.map_inf p x y

/-- View a `Nucleus L` as a `Prenucleus L`. -/
def ofNucleus (n : Nucleus L) : Prenucleus L where
  toInfHom := n.toInfHom
  le_apply' _ := n.le_apply

@[simp, grind =] lemma ofNucleus_apply (n : Nucleus L) (x : L) : ofNucleus n x = n x := rfl

variable (L) in
/-- The identity prenucleus. -/
def id : Prenucleus L where
  toInfHom := InfHom.id L
  le_apply' _ := le_rfl

@[simp, grind =] lemma id_apply (x : L) : id L x = x := rfl

/-- Composition of two prenuclei is a prenucleus. -/
def comp (q p : Prenucleus L) : Prenucleus L where
  toInfHom := q.toInfHom.comp p.toInfHom
  le_apply' x := (p.le_apply x).trans (q.le_apply (p x))

@[simp, grind =] lemma comp_apply (q p : Prenucleus L) (x : L) : q.comp p x = q (p x) := rfl

end SemilatticeInf

section OrderTop

variable {L : Type*} [SemilatticeInf L] [OrderTop L]

/-- Every prenucleus preserves `⊤`. -/
@[simp] lemma map_top (p : Prenucleus L) : p ⊤ = ⊤ := eq_top_iff.mpr (p.le_apply ⊤)

end OrderTop

end Prenucleus

/-! ### Small bases and finite closure properties -/

section Bases

universe w u

variable {L : Type u} [Order.Frame L]

/-- A `w`-small family `B : ι → L` forms a basis for `L` if every `u : L` is a `w`-indexed join
of elements of `B`. -/
def IsBasis {ι : Type w} (B : ι → L) : Prop :=
  ∀ u : L, ∃ (J : Type w) (g : J → ι), u = ⨆ j, B (g j)

/-- Unfolding characterization of `IsBasis`. -/
theorem isBasis_def {ι : Type w} (B : ι → L) :
    IsBasis B = (∀ u : L, ∃ (J : Type w) (g : J → ι), u = ⨆ j, B (g j)) := rfl

/-- Characterization of `IsBasis B` via subset joins `⨆ i ∈ S, B i`. -/
theorem isBasis_iff_exists_set {ι : Type w} (B : ι → L) :
    IsBasis B ↔ ∀ u : L, ∃ S : Set ι, u = ⨆ i ∈ S, B i := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨J, g, hu⟩ := h u
    refine ⟨Set.range g, hu.trans (le_antisymm ?_ ?_)⟩
    · exact iSup_le fun j ↦ le_iSup₂ (f := fun i _ ↦ B i) (g j) ⟨j, rfl⟩
    · refine iSup₂_le fun i ⟨j, hij⟩ ↦ ?_
      rw [← hij]
      exact le_iSup (fun j ↦ B (g j)) j
  · obtain ⟨S, hu⟩ := h u
    refine ⟨S, Subtype.val, hu.trans ?_⟩
    rw [iSup_subtype']

/-- Characterization of `IsBasis B` by `u = ⨆ (i : ι) (_ : B i ≤ u), B i`. -/
theorem isBasis_iff_eq_iSup_le {ι : Type w} (B : ι → L) :
    IsBasis B ↔ ∀ u : L, u = ⨆ (i : ι) (_ : B i ≤ u), B i := by
  rw [isBasis_iff_exists_set]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ⟨{i : ι | B i ≤ u}, h u⟩⟩
  obtain ⟨S, hu⟩ := h u
  refine le_antisymm ?_ (iSup₂_le fun _ hi ↦ hi)
  rw [hu]
  refine iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j _ ↦ B j) i ?_
  exact le_iSup₂ (f := fun j _ ↦ B j) i hi

variable (L) in
/-- A frame `L` has a `w`-small basis. -/
def HasSmallBasis : Prop :=
  ∃ (ι : Type w) (B : ι → L), IsBasis B

variable (L) in
/-- Unfolding characterization of `HasSmallBasis`. -/
theorem hasSmallBasis_def :
    HasSmallBasis.{w} L = (∃ (ι : Type w) (B : ι → L), IsBasis B) := rfl

/-- A family `B : ι → L` is closed under finite joins if it contains `⊥` and binary joins. -/
def IsFiniteJoinClosed {ι : Type*} (B : ι → L) : Prop :=
  (∃ b : ι, B b = ⊥) ∧ ∀ i j : ι, ∃ k : ι, B k = B i ⊔ B j

/-- Unfolding characterization of `IsFiniteJoinClosed`. -/
theorem isFiniteJoinClosed_def {ι : Type*} (B : ι → L) :
    IsFiniteJoinClosed B = ((∃ b : ι, B b = ⊥) ∧ ∀ i j : ι, ∃ k : ι, B k = B i ⊔ B j) := rfl

/-- A family `B : ι → L` is closed under finite meets if it contains `⊤` and binary meets. -/
def IsFiniteMeetClosed {ι : Type*} (B : ι → L) : Prop :=
  (∃ t : ι, B t = ⊤) ∧ ∀ i j : ι, ∃ k : ι, B k = B i ⊓ B j

/-- Unfolding characterization of `IsFiniteMeetClosed`. -/
theorem isFiniteMeetClosed_def {ι : Type*} (B : ι → L) :
    IsFiniteMeetClosed B = ((∃ t : ι, B t = ⊤) ∧ ∀ i j : ι, ∃ k : ι, B k = B i ⊓ B j) := rfl

/-- Finite-join closure of a family `B : ι → L`, indexed by `List ι`. -/
def joinClosure {ι : Type*} (B : ι → L) (s : List ι) : L :=
  s.foldr (fun i x ↦ B i ⊔ x) ⊥

@[simp] lemma joinClosure_nil {ι : Type*} (B : ι → L) : joinClosure B [] = ⊥ := rfl

@[simp] lemma joinClosure_cons {ι : Type*} (B : ι → L) (i : ι) (s : List ι) :
    joinClosure B (i :: s) = B i ⊔ joinClosure B s := rfl

lemma joinClosure_singleton {ι : Type*} (B : ι → L) (i : ι) :
    joinClosure B [i] = B i := sup_bot_eq (B i)

@[simp] lemma joinClosure_append {ι : Type*} (B : ι → L) (s t : List ι) :
    joinClosure B (s ++ t) = joinClosure B s ⊔ joinClosure B t := by
  induction s with
  | nil => simp
  | cons i s ih => simp [ih, sup_assoc]

/-- `joinClosure B` is always closed under finite joins. -/
theorem isFiniteJoinClosed_joinClosure {ι : Type*} (B : ι → L) :
    IsFiniteJoinClosed (joinClosure B) :=
  ⟨⟨[], rfl⟩, fun s t ↦ ⟨s ++ t, joinClosure_append B s t⟩⟩

/-- If `B : ι → L` is a `w`-small basis, then `joinClosure B : List ι → L` is also a `w`-small
basis. -/
theorem IsBasis.isBasis_joinClosure {ι : Type w} {B : ι → L} (hB : IsBasis B) :
    IsBasis (joinClosure B) := by
  rw [isBasis_iff_eq_iSup_le] at hB ⊢
  intro u
  refine le_antisymm ?_ (iSup₂_le fun _ hs ↦ hs)
  conv_lhs => rw [hB u]
  refine iSup₂_le fun i hi ↦ ?_
  rw [← joinClosure_singleton B i]
  exact le_iSup₂ (f := fun s (_ : joinClosure B s ≤ u) ↦ joinClosure B s) [i] (by simpa using hi)

/-- Finite joins of compact elements are compact. -/
theorem isCompactElement_joinClosure {ι : Type*} {B : ι → L}
    (hc : ∀ i, IsCompactElement (B i)) (s : List ι) :
    IsCompactElement (joinClosure B s) := by
  induction s with
  | nil => simp
  | cons i s ih => exact (hc i).sup ih

/-- If `B : ι → L` is closed under finite meets, so is `joinClosure B`. -/
theorem IsFiniteMeetClosed.isFiniteMeetClosed_joinClosure {ι : Type*} {B : ι → L}
    (hm : IsFiniteMeetClosed B) : IsFiniteMeetClosed (joinClosure B) := by
  obtain ⟨⟨t, ht⟩, hinf⟩ := hm
  refine ⟨⟨[t], by simp [ht]⟩, fun s₁ s₂ ↦ ?_⟩
  induction s₁ with
  | nil => exact ⟨[], by simp⟩
  | cons a₁ s₁ ih₁ =>
    obtain ⟨u₁, hu₁⟩ := ih₁
    have hsingle :
        ∀ a : ι, ∀ t' : List ι, ∃ r : List ι, joinClosure B r = B a ⊓ joinClosure B t' := by
      intro a t'
      induction t' with
      | nil => exact ⟨[], by simp⟩
      | cons b t' ih₂ =>
        obtain ⟨k, hk⟩ := hinf a b
        obtain ⟨r', hr'⟩ := ih₂
        refine ⟨k :: r', ?_⟩
        simp only [joinClosure_cons, inf_sup_left, hk, hr']
    obtain ⟨r₀, hr₀⟩ := hsingle a₁ s₂
    refine ⟨r₀ ++ u₁, ?_⟩
    simp only [joinClosure_append, joinClosure_cons, inf_sup_right, hu₁, hr₀]

/-- In a basis closed under finite joins, the basic elements below `u` form a directed family
whose join is `u`. -/
theorem isSmallDirected_below_of_isBasis {ι : Type w} {B : ι → L}
    (hB : IsBasis B) (hjoin : IsFiniteJoinClosed B) (u : L) :
    IsSmallDirected (fun i : {i : ι // B i ≤ u} ↦ B i.1) ∧
      u = ⨆ i : {i : ι // B i ≤ u}, B i.1 := by
  obtain ⟨⟨b₀, hb₀⟩, hsup⟩ := hjoin
  refine ⟨⟨⟨⟨b₀, hb₀ ▸ bot_le⟩⟩, fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hsup i j
    refine ⟨⟨k, hk ▸ sup_le hi hj⟩, ?_, ?_⟩
    · change B i ≤ B k; rw [hk]; exact le_sup_left
    · change B j ≤ B k; rw [hk]; exact le_sup_right
  · conv_lhs => rw [(isBasis_iff_eq_iSup_le B).mp hB u]
    rw [iSup_subtype']

/-- A `w`-small basis `B` can always be replaced by a `w`-small basis closed under finite joins. -/
theorem HasSmallBasis.exists_isFiniteJoinClosed (h : HasSmallBasis.{w} L) :
    ∃ (ι : Type w) (B : ι → L), IsBasis B ∧ IsFiniteJoinClosed B :=
  let ⟨ι, B, hB⟩ := h
  ⟨List ι, joinClosure B, hB.isBasis_joinClosure, isFiniteJoinClosed_joinClosure B⟩

/-- Finite-meet closure of a family `B : ι → L`, indexed by `List ι`. -/
def meetClosure {ι : Type*} (B : ι → L) (s : List ι) : L :=
  s.foldr (fun i x ↦ B i ⊓ x) ⊤

@[simp] lemma meetClosure_nil {ι : Type*} (B : ι → L) : meetClosure B [] = ⊤ := rfl

@[simp] lemma meetClosure_cons {ι : Type*} (B : ι → L) (i : ι) (s : List ι) :
    meetClosure B (i :: s) = B i ⊓ meetClosure B s := rfl

lemma meetClosure_singleton {ι : Type*} (B : ι → L) (i : ι) :
    meetClosure B [i] = B i := inf_top_eq (B i)

@[simp] lemma meetClosure_append {ι : Type*} (B : ι → L) (s t : List ι) :
    meetClosure B (s ++ t) = meetClosure B s ⊓ meetClosure B t := by
  induction s with
  | nil => simp
  | cons i s ih => simp [ih, inf_assoc]

/-- `meetClosure B` is closed under finite meets and extends `B` as a basis. -/
theorem IsBasis.isBasis_meetClosure {ι : Type w} {B : ι → L} (hB : IsBasis B) :
    IsBasis (meetClosure B) ∧ IsFiniteMeetClosed (meetClosure B) := by
  refine ⟨?_, ⟨⟨[], rfl⟩, fun s t ↦ ⟨s ++ t, meetClosure_append B s t⟩⟩⟩
  rw [isBasis_iff_eq_iSup_le] at hB ⊢
  intro u
  refine le_antisymm ?_ (iSup₂_le fun _ hs ↦ hs)
  conv_lhs => rw [hB u]
  refine iSup₂_le fun i hi ↦ ?_
  rw [← meetClosure_singleton B i]
  exact le_iSup₂ (f := fun s (_ : meetClosure B s ≤ u) ↦ meetClosure B s) [i] (by simpa using hi)

/-! ### Small way-below, compactness, and equivalence with `Order.WayBelow` -/

/-- The `w`-small-family way-below relation on a frame `L`. -/
def SmallWayBelow (u v : L) : Prop :=
  ∀ (ι : Type w) (f : ι → L), IsSmallDirected f → v ≤ ⨆ i, f i → ∃ i : ι, u ≤ f i

/-- Unfolding characterization of `SmallWayBelow`. -/
theorem smallWayBelow_def (u v : L) :
    SmallWayBelow.{w} u v =
      (∀ (ι : Type w) (f : ι → L), IsSmallDirected f → v ≤ ⨆ i, f i → ∃ i : ι, u ≤ f i) := rfl

/-- Given any two opens `u` and `v`, `SmallWayBelow.{w} u v` is a proposition (subsingleton). -/
theorem subsingleton_smallWayBelow (u v : L) : Subsingleton (SmallWayBelow.{w} u v) :=
  inferInstance

/-- `Order.WayBelow` implies `SmallWayBelow`. -/
theorem wayBelow_implies_smallWayBelow {u v : L} (h : WayBelow u v) :
    SmallWayBelow.{w} u v := by
  intro ι f hf hle
  obtain ⟨hne, hdir⟩ := hf.range_nonempty_directedOn
  have hsup : v ≤ sSup (Set.range f) := by simpa [sSup_range] using hle
  obtain ⟨x, ⟨i, rfl⟩, hux⟩ := (wayBelow_iff_sSup.mp h) hne hdir hsup
  exact ⟨i, hux⟩

/-- In a frame with a `w`-small basis, `SmallWayBelow.{w}` coincides with `Order.WayBelow`. -/
theorem smallWayBelow_iff_wayBelow (hL : HasSmallBasis.{w} L) {u v : L} :
    SmallWayBelow.{w} u v ↔ WayBelow u v := by
  classical
  refine ⟨fun h ↦ ?_, wayBelow_implies_smallWayBelow⟩
  obtain ⟨ι, B, hB⟩ := hL
  rw [wayBelow_iff_sSup]
  intro D hD_ne hD_dir hvD
  let J : Type w := {F : Finset ι // ∃ d ∈ D, ∀ i ∈ F, B i ≤ d}
  let g : J → L := fun F ↦ F.1.sup B
  have hg_dir : IsSmallDirected g := by
    obtain ⟨d₀, hd₀⟩ := hD_ne
    refine ⟨⟨⟨∅, d₀, hd₀, by simp⟩⟩, fun ⟨F₁, d₁, hd₁, hF₁⟩ ⟨F₂, d₂, hd₂, hF₂⟩ ↦ ?_⟩
    obtain ⟨d, hd, h₁d, h₂d⟩ := hD_dir d₁ hd₁ d₂ hd₂
    refine ⟨⟨F₁ ∪ F₂, d, hd, fun i hi ↦ ?_⟩, ?_, ?_⟩
    · rcases Finset.mem_union.mp hi with h1 | h2
      · exact (hF₁ i h1).trans h₁d
      · exact (hF₂ i h2).trans h₂d
    · exact Finset.sup_mono Finset.subset_union_left
    · exact Finset.sup_mono Finset.subset_union_right
  have hsup : sSup D ≤ ⨆ j : J, g j := by
    refine sSup_le fun d hd ↦ ?_
    rw [(isBasis_iff_eq_iSup_le B).mp hB d]
    refine iSup₂_le fun i hi ↦ ?_
    have hiJ : {i} ∈ {F : Finset ι | ∃ d' ∈ D, ∀ k ∈ F, B k ≤ d'} :=
      ⟨d, hd, fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hi⟩
    calc B i = g ⟨{i}, hiJ⟩ := by simp [g]
      _ ≤ ⨆ j : J, g j := le_iSup g ⟨{i}, hiJ⟩
  obtain ⟨⟨F, d, hd, hFd⟩, huF⟩ := h J g hg_dir (hvD.trans hsup)
  exact ⟨d, hd, huF.trans (Finset.sup_le hFd)⟩

/-- An open `u : L` is `w`-small-compact if `SmallWayBelow.{w} u u`. -/
def IsSmallCompact (u : L) : Prop := SmallWayBelow.{w} u u

/-- In a frame with a `w`-small basis, `IsSmallCompact.{w} u` is equivalent to
`IsCompactElement u`. -/
theorem isSmallCompact_iff_isCompactElement (hL : HasSmallBasis.{w} L) {u : L} :
    IsSmallCompact.{w} u ↔ IsCompactElement u :=
  (smallWayBelow_iff_wayBelow hL).trans wayBelow_self_iff_isCompactElement

variable (L) in
/-- A frame `L` represents a compact locale if its top element `⊤` is compact. -/
def IsCompactFrame : Prop :=
  IsCompactElement (⊤ : L)

variable (L) in
/-- Unfolding characterization of `IsCompactFrame`. -/
theorem isCompactFrame_def :
    IsCompactFrame L = IsCompactElement (⊤ : L) := rfl

variable (L) in
@[simp, grind =]
theorem isCompactFrame_iff :
    IsCompactFrame L ↔ IsCompactElement (⊤ : L) := Iff.rfl

/-! ### Spectral locales and spectral maps -/

variable (L) in
/-- A frame `L` represents a spectral locale if it has a `w`-small basis of compact elements
closed under finite meets. -/
def IsSpectralFrame : Prop :=
  ∃ (ι : Type w) (B : ι → L),
    IsBasis B ∧ (∀ i : ι, IsCompactElement (B i)) ∧ IsFiniteMeetClosed B

variable (L) in
/-- Unfolding characterization of `IsSpectralFrame`. -/
theorem isSpectralFrame_def :
    IsSpectralFrame.{w} L =
      (∃ (ι : Type w) (B : ι → L),
        IsBasis B ∧ (∀ i : ι, IsCompactElement (B i)) ∧ IsFiniteMeetClosed B) := rfl

/-- Every spectral frame has a `w`-small basis. -/
theorem IsSpectralFrame.hasSmallBasis (hL : IsSpectralFrame.{w} L) : HasSmallBasis.{w} L :=
  let ⟨ι, B, hB, _⟩ := hL
  ⟨ι, B, hB⟩

/-- Every spectral frame admits a `w`-small basis of compact elements closed under both finite
joins and finite meets. -/
theorem IsSpectralFrame.exists_joinMeetClosed_basis (hL : IsSpectralFrame.{w} L) :
    ∃ (ι : Type w) (B : ι → L),
      IsBasis B ∧ (∀ i : ι, IsCompactElement (B i)) ∧
        IsFiniteJoinClosed B ∧ IsFiniteMeetClosed B := by
  obtain ⟨ι, B, hB, hc, hm⟩ := hL
  exact ⟨List ι, joinClosure B, hB.isBasis_joinClosure, isCompactElement_joinClosure hc,
    isFiniteJoinClosed_joinClosure B, hm.isFiniteMeetClosed_joinClosure⟩

/-- In a spectral frame, `⊤` is a compact element (every spectral locale is compact). -/
theorem IsSpectralFrame.isCompactFrame (hL : IsSpectralFrame.{w} L) :
    IsCompactFrame L := by
  obtain ⟨_, B, _, hc, ⟨t, ht⟩, _⟩ := hL
  rw [isCompactFrame_iff, ← ht]
  exact hc t

/-- A spectral frame is compactly generated (`IsCompactlyGenerated L`). -/
theorem IsSpectralFrame.isCompactlyGenerated (hL : IsSpectralFrame.{w} L) :
    IsCompactlyGenerated L := by
  obtain ⟨ι, B, hB, hc, _⟩ := hL
  refine ⟨fun u ↦ ?_⟩
  refine ⟨{k : L | IsCompactElement k ∧ k ≤ u}, fun _ h ↦ h.1, ?_⟩
  refine ⟨fun _ h ↦ h.2, fun b hb ↦ ?_⟩
  conv_lhs => rw [(isBasis_iff_eq_iSup_le B).mp hB u]
  exact iSup₂_le fun i hi ↦ hb ⟨hc i, hi⟩

/-- For any basis `B : ι → L` of compact elements closed under finite joins, every compact element
of `L` falls in the range of `B`. -/
theorem exists_eq_of_isCompactElement {ι : Type w} {B : ι → L}
    (hB : IsBasis B) (hjoin : IsFiniteJoinClosed B) {c : L} (hc : IsCompactElement c) :
    ∃ i : ι, B i = c := by
  obtain ⟨hdir, hu⟩ := isSmallDirected_below_of_isBasis hB hjoin c
  obtain ⟨hne, hdirOn⟩ := hdir.range_nonempty_directedOn
  have hle : c ≤ sSup (Set.range fun i : {i : ι // B i ≤ c} ↦ B i.1) := by
    rw [sSup_range]
    exact hu.le
  obtain ⟨_, ⟨⟨i, hic⟩, rfl⟩, hci⟩ := (isCompactElement_iff_le_of_directed_sSup_le c).mp hc _
    hne hdirOn hle
  exact ⟨i, le_antisymm hic hci⟩

/-- Every spectral frame is a coherent frame (`Order.IsCoherentFrame`). -/
theorem IsSpectralFrame.isCoherentFrame (hL : IsSpectralFrame.{w} L) :
    Order.IsCoherentFrame L := by
  obtain ⟨ι, B, hB, hc, hjoin, hmeet⟩ := hL.exists_joinMeetClosed_basis
  have : IsCompactlyGenerated L := hL.isCompactlyGenerated
  refine
    { exists_isLUB := IsCompactlyGenerated.exists_isLUB
      isCompactElement_top := hL.isCompactFrame
      isCompactElement_inf := fun a b ha hb ↦ ?_ }
  obtain ⟨i, rfl⟩ := exists_eq_of_isCompactElement hB hjoin ha
  obtain ⟨j, rfl⟩ := exists_eq_of_isCompactElement hB hjoin hb
  obtain ⟨k, hk⟩ := hmeet.2 i j
  rw [← hk]
  exact hc k

/-- A frame homomorphism `f : FrameHom M L` (representing a continuous map of locales `L → M`) is
spectral if it preserves compact elements. -/
def IsSpectralHom {M : Type*} [Order.Frame M] (f : FrameHom M L) : Prop :=
  ∀ c : M, IsCompactElement c → IsCompactElement (f c)

/-- Unfolding characterization of `IsSpectralHom`. -/
theorem isSpectralHom_def {M : Type*} [Order.Frame M] (f : FrameHom M L) :
    IsSpectralHom f = (∀ c : M, IsCompactElement c → IsCompactElement (f c)) := rfl

@[simp, grind =]
theorem isSpectralHom_iff {M : Type*} [Order.Frame M] (f : FrameHom M L) :
    IsSpectralHom f ↔ ∀ c : M, IsCompactElement c → IsCompactElement (f c) := Iff.rfl

variable (L) in
/-- Identity frame homomorphisms are spectral. -/
theorem isSpectralHom_id : IsSpectralHom (FrameHom.id L) :=
  fun _ hc ↦ hc

/-- Composition of spectral frame homomorphisms is spectral. -/
theorem IsSpectralHom.comp {M N : Type*} [Order.Frame M] [Order.Frame N]
    {g : FrameHom M L} {f : FrameHom N M} (hg : IsSpectralHom g) (hf : IsSpectralHom f) :
    IsSpectralHom (g.comp f) :=
  fun c hc ↦ hg (f c) (hf c hc)

/-! ### Clopens, zero-dimensionality, regularity, and Stone locales -/

/-- An element `u : L` is clopen if it is well inside itself (`Order.RatherBelow u u`),
equivalently complemented (`uᶜ ⊔ u = ⊤`). -/
def IsClopen (u : L) : Prop := Order.RatherBelow u u

/-- Unfolding characterization of `IsClopen`. -/
theorem isClopen_def (u : L) : IsClopen u = Order.RatherBelow u u := rfl

@[simp, grind =]
theorem isClopen_iff_compl_sup (u : L) : IsClopen u ↔ uᶜ ⊔ u = ⊤ :=
  Order.ratherBelow_self_iff

/-- An element `u : L` is clopen if and only if `u` and `uᶜ` are Boolean complements. -/
theorem isClopen_iff_isCompl (u : L) : IsClopen u ↔ IsCompl u uᶜ := by
  rw [isClopen_iff_compl_sup, isCompl_iff, disjoint_iff, codisjoint_iff, sup_comm]
  exact ⟨fun h ↦ ⟨inf_compl_eq_bot, h⟩, fun h ↦ h.2⟩

/-- `IsClopen` is equivalent to admitting some Boolean complement. -/
theorem isClopen_iff_exists_isCompl (u : L) : IsClopen u ↔ ∃ v : L, IsCompl u v := by
  refine ⟨fun h ↦ ⟨uᶜ, (isClopen_iff_isCompl u).mp h⟩, ?_⟩
  rintro ⟨v, huv⟩
  rw [isClopen_def, Order.ratherBelow_iff_exists]
  exact ⟨v, huv.inf_eq_bot, sup_comm u v ▸ huv.sup_eq_top⟩

/-- Upwards closure of the well-inside relation (`prop:well-inside-upwards-downwards`, part 1):
if `u ⋜ v` and `v ≤ w`, then `u ⋜ w`. -/
theorem ratherBelow_of_ratherBelow_of_le {u v w : L} (huv : RatherBelow u v) (hvw : v ≤ w) :
    RatherBelow u w :=
  huv.mono le_rfl hvw

/-- Downwards closure of the well-inside relation (`prop:well-inside-upwards-downwards`, part 2):
if `u ≤ v` and `v ⋜ w`, then `u ⋜ w`. -/
theorem ratherBelow_of_le_of_ratherBelow {u v w : L} (huv : u ≤ v) (hvw : RatherBelow v w) :
    RatherBelow u w :=
  hvw.mono huv le_rfl

/-- `⊥` is clopen in any frame. -/
theorem isClopen_bot : IsClopen (⊥ : L) := by simp [isClopen_iff_compl_sup]

/-- `⊤` is clopen in any frame. -/
theorem isClopen_top : IsClopen (⊤ : L) := by simp [isClopen_iff_compl_sup]

/-- The complement `uᶜ` of a clopen `u` is clopen and satisfies `uᶜᶜ = u`. -/
theorem IsClopen.compl {u : L} (hu : IsClopen u) : IsClopen uᶜ ∧ uᶜᶜ = u := by
  have hc := (isClopen_iff_isCompl u).mp hu
  have hcc : uᶜᶜ = u := by
    refine le_antisymm ?_ le_compl_compl
    calc uᶜᶜ = uᶜᶜ ⊓ (uᶜ ⊔ u) := by rw [(isClopen_iff_compl_sup u).mp hu, inf_top_eq]
      _ = (uᶜᶜ ⊓ uᶜ) ⊔ (uᶜᶜ ⊓ u) := inf_sup_left _ _ _
      _ = ⊥ ⊔ (uᶜᶜ ⊓ u) := by rw [inf_comm uᶜᶜ uᶜ, inf_compl_eq_bot]
      _ ≤ u := by simp [inf_le_right]
  refine ⟨?_, hcc⟩
  rw [isClopen_iff_compl_sup, hcc, sup_comm]
  exact hc.symm.codisjoint.eq_top

/-- Binary joins of clopens are clopen. -/
theorem IsClopen.sup {u v : L} (hu : IsClopen u) (hv : IsClopen v) : IsClopen (u ⊔ v) := by
  obtain ⟨u', hu'⟩ := (isClopen_iff_exists_isCompl u).mp hu
  obtain ⟨v', hv'⟩ := (isClopen_iff_exists_isCompl v).mp hv
  rw [isClopen_iff_exists_isCompl]
  exact ⟨u' ⊓ v', hu'.sup_inf hv'⟩

/-- Binary meets of clopens are clopen. -/
theorem IsClopen.inf {u v : L} (hu : IsClopen u) (hv : IsClopen v) : IsClopen (u ⊓ v) := by
  obtain ⟨u', hu'⟩ := (isClopen_iff_exists_isCompl u).mp hu
  obtain ⟨v', hv'⟩ := (isClopen_iff_exists_isCompl v).mp hv
  rw [isClopen_iff_exists_isCompl]
  exact ⟨u' ⊔ v', hu'.inf_sup hv'⟩

/-- Frame homomorphisms preserve clopen elements and their Boolean complements. -/
theorem IsClopen.map {M : Type*} [Order.Frame M] (f : FrameHom L M) {u : L} (hu : IsClopen u) :
    IsClopen (f u) ∧ (f u)ᶜ = f uᶜ := by
  have hc := (isClopen_iff_isCompl u).mp hu
  have hfc : IsCompl (f u) (f uᶜ) :=
    IsCompl.of_eq (by rw [← map_inf, hc.inf_eq_bot, map_bot])
      (by rw [← map_sup, hc.sup_eq_top, map_top])
  exact ⟨(isClopen_iff_exists_isCompl (f u)).mpr ⟨f uᶜ, hfc⟩, hfc.compl_eq⟩

variable (L) in
/-- A frame `L` is zero-dimensional if it admits a `w`-small basis of clopen elements. -/
def IsZeroDimensionalFrame : Prop :=
  ∃ (ι : Type w) (B : ι → L), IsBasis B ∧ ∀ i : ι, IsClopen (B i)

variable (L) in
/-- Unfolding characterization of `IsZeroDimensionalFrame`. -/
theorem isZeroDimensionalFrame_def :
    IsZeroDimensionalFrame.{w} L =
      (∃ (ι : Type w) (B : ι → L), IsBasis B ∧ ∀ i : ι, IsClopen (B i)) := rfl

variable (L) in
/-- A frame `L` has a `w`-small regular basis if there is a `w`-small basis `{B_i}` such that
every `u : L` is a join of basic elements that are well inside `u`. -/
def HasSmallRegularBasis : Prop :=
  ∃ (ι : Type w) (B : ι → L),
    ∀ u : L, ∃ (J : Type w) (g : J → ι), u = (⨆ j, B (g j)) ∧ ∀ j : J, RatherBelow (B (g j)) u

variable (L) in
/-- Unfolding characterization of `HasSmallRegularBasis`. -/
theorem hasSmallRegularBasis_def :
    HasSmallRegularBasis.{w} L =
      (∃ (ι : Type w) (B : ι → L),
        ∀ u : L, ∃ (J : Type w) (g : J → ι),
          u = (⨆ j, B (g j)) ∧ ∀ j : J, RatherBelow (B (g j)) u) :=
  rfl

/-- Every `HasSmallRegularBasis` frame is a regular frame (`Order.IsRegularFrame`) with a
`w`-small basis. -/
theorem HasSmallRegularBasis.isRegularFrame (hL : HasSmallRegularBasis.{w} L) :
    Order.IsRegularFrame L := by
  refine ⟨fun u ↦ ?_⟩
  obtain ⟨ι, B, hB⟩ := hL
  obtain ⟨J, g, hu, hwb⟩ := hB u
  refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.le)
  conv_lhs => rw [hu]
  exact iSup_le fun j ↦ le_sSup (hwb j)

/-- A `HasSmallRegularBasis` frame has a `w`-small basis. -/
theorem HasSmallRegularBasis.hasSmallBasis (hL : HasSmallRegularBasis.{w} L) :
    HasSmallBasis.{w} L :=
  let ⟨ι, B, hB⟩ := hL
  ⟨ι, B, fun u ↦ let ⟨J, g, hu, _⟩ := hB u; ⟨J, g, hu⟩⟩

/-- Every zero-dimensional frame admits a small regular basis. -/
theorem IsZeroDimensionalFrame.hasSmallRegularBasis (hL : IsZeroDimensionalFrame.{w} L) :
    HasSmallRegularBasis.{w} L := by
  obtain ⟨ι, B, hB, hcl⟩ := hL
  refine ⟨ι, B, fun u ↦ ?_⟩
  obtain ⟨J, g, hu⟩ := hB u
  refine ⟨J, g, hu, fun j ↦ ?_⟩
  have hle : B (g j) ≤ u := hu ▸ le_iSup (fun j' ↦ B (g j')) j
  exact (hcl (g j)).mono le_rfl hle

/-- Every zero-dimensional frame is regular (`Order.IsRegularFrame`). -/
theorem IsZeroDimensionalFrame.isRegularFrame (hL : IsZeroDimensionalFrame.{w} L) :
    Order.IsRegularFrame L :=
  hL.hasSmallRegularBasis.isRegularFrame

/-- In any regular frame, `Order.WayBelow u v` implies `Order.RatherBelow u v`. -/
theorem wayBelow_implies_ratherBelow [Order.IsRegularFrame L] {u v : L}
    (h : WayBelow u v) : RatherBelow u v := by
  let S : Set L := {x : L | RatherBelow x v}
  let D : Set L := {y : L | ∃ F : Finset L, ↑F ⊆ S ∧ y = F.sup id}
  have hD_ne : D.Nonempty := ⟨⊥, ∅, by simp⟩
  have hD_dir : DirectedOn (· ≤ ·) D := by
    classical
    rintro _ ⟨F₁, h₁, rfl⟩ _ ⟨F₂, h₂, rfl⟩
    refine ⟨(F₁ ∪ F₂).sup id, ⟨F₁ ∪ F₂, ?_, rfl⟩, Finset.sup_mono Finset.subset_union_left,
      Finset.sup_mono Finset.subset_union_right⟩
    rw [Finset.coe_union]
    exact Set.union_subset h₁ h₂
  have hsup : v ≤ sSup D := by
    conv_lhs => rw [IsRegularFrame.eq_sSup_ratherBelow v]
    refine sSup_le fun x hx ↦ le_sSup ⟨{x}, by simpa [S] using hx, by simp⟩
  obtain ⟨_, ⟨F, hFS, rfl⟩, huF⟩ := (wayBelow_iff_sSup.mp h) hD_ne hD_dir hsup
  have hFv : ∀ G : Finset L, ↑G ⊆ S → RatherBelow (G.sup id) v := by
    classical
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s _ ih =>
      intro hG
      rw [Finset.coe_insert, Set.insert_subset_iff] at hG
      rw [Finset.sup_insert, id_eq]
      exact hG.1.sup_left (ih hG.2)
  exact (hFv F hFS).mono huF le_rfl

/-- In any compact frame, `Order.RatherBelow u v` implies `Order.WayBelow u v`. -/
theorem ratherBelow_implies_wayBelow (hL : IsCompactFrame L) {u v : L}
    (h : RatherBelow u v) : WayBelow u v :=
  h.wayBelow_of_isCompactElement_top hL

/-- Direct predicative form of `prop:way-below-implies-well-inside`: in any locale with a `w`-small
regular basis, `SmallWayBelow.{w} u v` implies `Order.RatherBelow u v`. -/
theorem smallWayBelow_implies_ratherBelow (hL : HasSmallRegularBasis.{w} L) {u v : L}
    (h : SmallWayBelow.{w} u v) : RatherBelow u v := by
  have : IsRegularFrame L := hL.isRegularFrame
  exact wayBelow_implies_ratherBelow ((smallWayBelow_iff_wayBelow hL.hasSmallBasis).mp h)

/-- Direct predicative form of `prop:well-inside-implies-way-below`: in any `w`-compact locale
(`SmallWayBelow.{w} ⊤ ⊤`), `Order.RatherBelow u v` implies `SmallWayBelow.{w} u v`. -/
theorem ratherBelow_implies_smallWayBelow (hL : IsSmallCompact.{w} (⊤ : L)) {u v : L}
    (h : RatherBelow u v) : SmallWayBelow.{w} u v := by
  intro ι f hf hv
  obtain ⟨w, huw, hvw⟩ := Order.ratherBelow_iff_exists.mp h
  have hdir : IsSmallDirected (fun i : ι ↦ w ⊔ f i) :=
    ⟨hf.1, fun i j ↦ let ⟨k, hik, hjk⟩ := hf.2 i j
      ⟨k, sup_le_sup_left hik w, sup_le_sup_left hjk w⟩⟩
  have htop : (⊤ : L) ≤ ⨆ i : ι, (w ⊔ f i) := by
    obtain ⟨i₀⟩ := hf.1
    calc (⊤ : L) = w ⊔ v := hvw.symm
      _ ≤ w ⊔ ⨆ i : ι, f i := sup_le_sup_left hv w
      _ ≤ ⨆ i : ι, (w ⊔ f i) := sup_le
        (le_sup_left.trans (le_iSup (fun i ↦ w ⊔ f i) i₀))
        (iSup_le fun i ↦ le_sup_right.trans (le_iSup (fun j ↦ w ⊔ f j) i))
  obtain ⟨i, hi⟩ := hL ι (fun i ↦ w ⊔ f i) hdir htop
  refine ⟨i, ?_⟩
  calc u = u ⊓ ⊤ := (inf_top_eq u).symm
    _ ≤ u ⊓ (w ⊔ f i) := inf_le_inf_left u hi
    _ = (u ⊓ w) ⊔ (u ⊓ f i) := inf_sup_left u w (f i)
    _ = u ⊓ f i := by rw [huw, bot_sup_eq]
    _ ≤ f i := inf_le_right

variable (L) in
/-- A frame `L` represents a Stone locale if `L` is compact and zero-dimensional. -/
def IsStoneFrame : Prop :=
  IsCompactFrame L ∧ IsZeroDimensionalFrame.{w} L

variable (L) in
/-- Unfolding characterization of `IsStoneFrame`. -/
theorem isStoneFrame_def :
    IsStoneFrame.{w} L = (IsCompactFrame L ∧ IsZeroDimensionalFrame.{w} L) := rfl

/-- In a Stone locale, an open `u : L` is compact if and only if it is clopen. -/
theorem isCompactElement_iff_isClopen_of_isStoneFrame (hL : IsStoneFrame.{w} L) (u : L) :
    IsCompactElement u ↔ IsClopen u := by
  have : IsRegularFrame L := hL.2.isRegularFrame
  refine ⟨fun hu ↦ wayBelow_implies_ratherBelow hu, fun hu ↦ ?_⟩
  exact (wayBelow_self_iff_isCompactElement).mp (ratherBelow_implies_wayBelow hL.1 hu)

/-- Every Stone locale is spectral. -/
theorem IsStoneFrame.isSpectralFrame (hL : IsStoneFrame.{w} L) : IsSpectralFrame.{w} L := by
  obtain ⟨htop, ι, B, hB, hcl⟩ := hL
  refine ⟨List ι, meetClosure B, hB.isBasis_meetClosure.1, fun s ↦ ?_, hB.isBasis_meetClosure.2⟩
  rw [isCompactElement_iff_isClopen_of_isStoneFrame ⟨htop, ι, B, hB, hcl⟩]
  induction s with
  | nil => simp
  | cons i s ih => exact (hcl i).inf ih

/-- Every frame homomorphism whose domain and codomain are Stone frames automatically preserves
compact elements. -/
theorem isSpectralHom_of_isStoneFrame {M : Type*} [Order.Frame M]
    (hM : IsStoneFrame.{w} M) (hL : IsStoneFrame.{w} L) (f : FrameHom M L) :
    IsSpectralHom f := by
  intro c hc
  rw [isCompactElement_iff_isClopen_of_isStoneFrame hL]
  rw [isCompactElement_iff_isClopen_of_isStoneFrame hM] at hc
  exact (hc.map f).1

end Bases

end Papers.arxiv_2301_04728
