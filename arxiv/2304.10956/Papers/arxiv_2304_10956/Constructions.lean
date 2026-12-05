module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Order.OrderClosed
public import Papers.arxiv_2304_10956.Basic

/-!
# Canonical Ultrastructures, Hom-Poset Completeness, Presheaf Ultraposets, and Closed Subposets

This module develops the core concrete ultraposet constructions and closed-subposet infrastructure
from Sections 2 and 3 of Lingyuan Ye, *Ultraposet, Distributive Lattice, and Coherent Locale*
(`arXiv:2304.10956v1`), proved under standard Lean axioms.

## Main declarations

- `CompactOrdUltra`, `CompactHausUltra`: topological ultraposet structure on compact ordered spaces
  and ultraset structure on compact Hausdorff spaces via `Ultrafilter.extend`.
- `CanonicalUltra`: canonical complete-lattice ultrastructure
  $\langle f, \mu \rangle = \bigvee_{A \in \mu} \bigwedge_{s \in A} f(s)$.
- `TwoPoset.instUltraposet`: canonical ultraposet instance on $\mathbf{2} = \{0 < 1\}$ and its
  agreement with both `CanonicalUltra` and `Ultrafilter.extend`.
- `instUltraposetOrderHom`: pointwise presheaf ultraposet structure on `[Q, P]` (`Q →o P`).
- `LeftUltrafunctor.instCompleteLattice`, `RightUltrafunctor.instCompleteLattice`: completeness of
  `UltLPos(P, Q)` and `UltRPos(P, Q)` when `Q` is a complete lattice, with joins (resp. meets)
  computed pointwise in `[P, Q]`.
- `IsUltraClosed`, `UltraClosedSet`, `LeftUltrafunctor.restrict`, `RightUltrafunctor.restrict`,
  `Ultrafunctor.restrict`: closed subsets of an ultraposet, induced sub-ultraposet structure, and
  restriction of left/right/strict ultrafunctors.

## Source correspondence

- `ultrposet.tex` (`arXiv:2304.10956v1`):
  - Section 2 (`\label{lem:compord}`, lines 179–194): `CompactOrdUltra`, `CompactHausUltra`.
  - Section 2 (lines 202–227): `CanonicalUltra`, `TwoPoset.instUltraposet`,
    `TwoPoset.ultraprod_eq_canonical`, `TwoPoset.ultraprod_eq_top_iff`,
    `TwoPoset.ultraprod_eq_bot_iff`, `TwoPoset.ultraprod_eq_extend`.
  - Section 2 (`\label{lem:joinpoint}`, lines 265–272): `LeftUltrafunctor.instCompleteLattice`,
    `RightUltrafunctor.instCompleteLattice`, `LeftUltrafunctor.sSup_apply`,
    `RightUltrafunctor.sInf_apply`.
  - Section 2 (`\label{exm:catconsultrapos}`, lines 289–291): `instUltraposetOrderHom`,
    `orderHom_ultraprod_apply`.
  - Section 3 (`\label{def:closeset}`, lines 302–318): `IsUltraClosed`,
    `isUltraClosed_iff_forall_mem`, `UltraClosedSet`, `LeftUltrafunctor.restrict`,
    `RightUltrafunctor.restrict`, `Ultrafunctor.restrict`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2304_10956

universe u

/-! ### 5. Compact Ordered and Compact Hausdorff Ultraposets -/

private lemma ultrafilter_extend_kleisliPair_eq {X S T : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (f : S → X) (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    Ultrafilter.extend f (kleisliPair μ ν) =
      Ultrafilter.extend (fun t ↦ Ultrafilter.extend f (μ t)) ν := by
  have hcont : Continuous (Ultrafilter.extend f) := continuous_ultrafilter_extend f
  have hconv : ((ν.map μ : Ultrafilter (Ultrafilter S)) : Filter (Ultrafilter S)) ≤
      nhds (kleisliPair μ ν) :=
    ultrafilter_converges_iff.mpr (kleisliPair_eq_joinM_map μ ν)
  have htend1 : Filter.Tendsto (fun t ↦ Ultrafilter.extend f (μ t)) (ν : Filter T)
      (nhds (Ultrafilter.extend f (kleisliPair μ ν))) :=
    Filter.Tendsto.comp hcont.continuousAt hconv
  have htend2 : Filter.Tendsto (fun t ↦ Ultrafilter.extend f (μ t)) (ν : Filter T)
      (nhds (Ultrafilter.extend (fun t ↦ Ultrafilter.extend f (μ t)) ν)) :=
    ultrafilter_extend_eq_iff.mp rfl
  exact tendsto_nhds_unique htend1 htend2

/-- Wrapper equipping a compact ordered space (`TopologicalSpace`, `PartialOrder`, `CompactSpace`,
`T2Space`, `OrderClosedTopology`) with its topological ultraposet structure given by
`Ultrafilter.extend`. -/
@[ext]
structure CompactOrdUltra (X : Type u) : Type u where
  /-- Construct an element of `CompactOrdUltra X` from a point of `X`. -/
  ofVal ::
  /-- The underlying point in `X`. -/
  val : X

namespace CompactOrdUltra
section Basic
variable {X : Type u}
/-- Canonical equivalence between `CompactOrdUltra X` and `X`. -/
def equiv (X : Type u) : CompactOrdUltra X ≃ X where
  toFun := val; invFun := ofVal; left_inv _ := rfl; right_inv _ := rfl
@[simp] theorem equiv_apply (x : CompactOrdUltra X) : equiv X x = x.val := rfl
@[simp] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl
@[simp, grind =] theorem ofVal_val (x : CompactOrdUltra X) : ofVal x.val = x := rfl
/-- Partial order on `CompactOrdUltra X` transported from `X`. -/
instance instPartialOrder [PartialOrder X] : PartialOrder (CompactOrdUltra X) :=
  PartialOrder.lift val (fun _ _ h ↦ CompactOrdUltra.ext h)
@[simp, grind =] theorem val_le_val [PartialOrder X] {x y : CompactOrdUltra X} :
    x.val ≤ y.val ↔ x ≤ y := Iff.rfl
@[simp, grind =] theorem val_lt_val [PartialOrder X] {x y : CompactOrdUltra X} :
    x.val < y.val ↔ x < y := Iff.rfl
/-- Every compact ordered space $(X, \le)$ equipped with the convergence pairing
$\langle f, \mu \rangle = \mathrm{Ultrafilter.extend}\ f\ \mu$ is an ultraposet. -/
noncomputable instance instUltraposet [TopologicalSpace X] [PartialOrder X] [CompactSpace X]
    [T2Space X] [OrderClosedTopology X] : Ultraposet (CompactOrdUltra X) where
  ultraprod f μ := ofVal (Ultrafilter.extend (val ∘ f) μ)
  ultraprod_mono {S f g} hfg μ := by
    change Ultrafilter.extend (val ∘ f) μ ≤ Ultrafilter.extend (val ∘ g) μ
    have hf : Filter.Tendsto (val ∘ f) (μ : Filter S) (nhds (Ultrafilter.extend (val ∘ f) μ)) :=
      ultrafilter_extend_eq_iff.mp rfl
    have hg : Filter.Tendsto (val ∘ g) (μ : Filter S) (nhds (Ultrafilter.extend (val ∘ g) μ)) :=
      ultrafilter_extend_eq_iff.mp rfl
    exact le_of_tendsto_of_tendsto' hf hg fun s ↦ hfg s
  ultraprod_pure f s := CompactOrdUltra.ext (ultrafilter_extend_pure (val ∘ f) s)
  ultraprod_kleisliPair_le f μ ν := by
    rw [← val_le_val, val_ofVal, val_ofVal]
    exact le_of_eq (ultrafilter_extend_kleisliPair_eq (val ∘ f) μ ν)
  ultraprod_map_of_injective {W S} f {i} _ ν := CompactOrdUltra.ext <| by
    change Ultrafilter.extend (val ∘ f) (ν.map i) = Ultrafilter.extend (val ∘ f ∘ i) ν
    rw [ultrafilter_extend_eq_iff, Ultrafilter.map_map]; exact ultrafilter_extend_eq_iff.mp rfl
@[simp, grind =]
theorem val_ultraprod [TopologicalSpace X] [PartialOrder X] [CompactSpace X] [T2Space X]
    [OrderClosedTopology X] {S : Type u} (f : S → CompactOrdUltra X) (μ : Ultrafilter S) :
    (Ultraposet.ultraprod f μ).val = Ultrafilter.extend (val ∘ f) μ := rfl
/-- Strict associativity holds on `CompactOrdUltra X` (even without discreteness). -/
theorem ultraprod_kleisliPair_eq [TopologicalSpace X] [PartialOrder X] [CompactSpace X]
    [T2Space X] [OrderClosedTopology X] {S T : Type u} (f : S → CompactOrdUltra X)
    (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    Ultraposet.ultraprod f (kleisliPair μ ν) =
      Ultraposet.ultraprod (fun t ↦ Ultraposet.ultraprod f (μ t)) ν :=
  CompactOrdUltra.ext (ultrafilter_extend_kleisliPair_eq (val ∘ f) μ ν)
end Basic
end CompactOrdUltra

/-- Wrapper equipping a compact Hausdorff space (`TopologicalSpace`, `CompactSpace`, `T2Space`)
with the discrete equality partial order (`=`) and the convergence ultraset structure given by
`Ultrafilter.extend`. -/
@[ext]
structure CompactHausUltra (X : Type u) : Type u where
  /-- Construct an element of `CompactHausUltra X` from a point of `X`. -/
  ofVal ::
  /-- The underlying point in `X`. -/
  val : X

namespace CompactHausUltra
section Basic
variable {X : Type u}
/-- Canonical equivalence between `CompactHausUltra X` and `X`. -/
def equiv (X : Type u) : CompactHausUltra X ≃ X where
  toFun := val; invFun := ofVal; left_inv _ := rfl; right_inv _ := rfl
@[simp] theorem equiv_apply (x : CompactHausUltra X) : equiv X x = x.val := rfl
@[simp] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl
@[simp, grind =] theorem ofVal_val (x : CompactHausUltra X) : ofVal x.val = x := rfl
/-- Discrete equality partial order (`x ≤ y ↔ x = y`) on `CompactHausUltra X`. -/
instance instPartialOrder : PartialOrder (CompactHausUltra X) where
  le x y := x = y; le_refl _ := rfl; le_trans _ _ _ h1 h2 := h1.trans h2; le_antisymm _ _ h _ := h
@[simp, grind =] theorem le_iff_eq {x y : CompactHausUltra X} : x ≤ y ↔ x = y := Iff.rfl
/-- `CompactHausUltra X` is a discrete poset (`IsUltraset`). -/
theorem isUltraset : IsUltraset (CompactHausUltra X) := fun _ _ h ↦ h
/-- Every compact Hausdorff space equipped with the discrete order and convergence pairing
$\langle f, \mu \rangle = \mathrm{Ultrafilter.extend}\ f\ \mu$ is an ultraset. -/
noncomputable instance instUltraposet [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Ultraposet (CompactHausUltra X) where
  ultraprod f μ := ofVal (Ultrafilter.extend (val ∘ f) μ)
  ultraprod_mono {S f g} hfg _ := by
    have hEq : f = g := funext fun s ↦ hfg s; subst hEq; exact le_rfl
  ultraprod_pure f s := CompactHausUltra.ext (ultrafilter_extend_pure (val ∘ f) s)
  ultraprod_kleisliPair_le f μ ν := by
    rw [le_iff_eq]; exact CompactHausUltra.ext (ultrafilter_extend_kleisliPair_eq (val ∘ f) μ ν)
  ultraprod_map_of_injective {W S} f {i} _ ν := CompactHausUltra.ext <| by
    change Ultrafilter.extend (val ∘ f) (ν.map i) = Ultrafilter.extend (val ∘ f ∘ i) ν
    rw [ultrafilter_extend_eq_iff, Ultrafilter.map_map]; exact ultrafilter_extend_eq_iff.mp rfl
@[simp, grind =]
theorem val_ultraprod [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Type u}
    (f : S → CompactHausUltra X) (μ : Ultrafilter S) :
    (Ultraposet.ultraprod f μ).val = Ultrafilter.extend (val ∘ f) μ := rfl
/-- Bundled `UltSet` object for a compact Hausdorff space `X`. -/
noncomputable def toUltSet (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    UltSet.{u} := UltSet.of (CompactHausUltra X) isUltraset
@[simp, grind =]
theorem coe_toUltSet (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (toUltSet X : Type u) = CompactHausUltra X := rfl
end Basic
end CompactHausUltra

/-! ### 6. Canonical Ultrastructure on Complete Lattices (`CanonicalUltra`) -/

/-- Wrapper equipping a complete lattice `L : Type u` with its canonical ultrastructure
$\langle f, \mu \rangle = \bigvee_{A \in \mu} \bigwedge_{s \in A} f(s)$, without polluting
`[CompleteLattice L]` typeclass search with a global `Ultraposet` instance. -/
@[ext]
structure CanonicalUltra (L : Type u) : Type u where
  /-- Construct an element of `CanonicalUltra L` from an element of `L`. -/
  ofVal ::
  /-- The underlying element of `L`. -/
  val : L

namespace CanonicalUltra
section Basic
variable {L : Type u}
/-- Canonical equivalence between `CanonicalUltra L` and `L`. -/
def equiv (L : Type u) : CanonicalUltra L ≃ L where
  toFun := val; invFun := ofVal; left_inv _ := rfl; right_inv _ := rfl
@[simp] theorem equiv_apply (x : CanonicalUltra L) : equiv L x = x.val := rfl
@[simp] theorem equiv_symm_apply (x : L) : (equiv L).symm x = ofVal x := rfl
@[simp] theorem val_ofVal (x : L) : (ofVal x).val = x := rfl
@[simp, grind =] theorem ofVal_val (x : CanonicalUltra L) : ofVal x.val = x := rfl
instance instLE [LE L] : LE (CanonicalUltra L) where le x y := x.val ≤ y.val
instance instLT [LT L] : LT (CanonicalUltra L) where lt x y := x.val < y.val
instance instMax [Max L] : Max (CanonicalUltra L) where max x y := ofVal (x.val ⊔ y.val)
instance instMin [Min L] : Min (CanonicalUltra L) where min x y := ofVal (x.val ⊓ y.val)
instance instTop [Top L] : Top (CanonicalUltra L) where top := ofVal ⊤
instance instBot [Bot L] : Bot (CanonicalUltra L) where bot := ofVal ⊥
instance instSupSet [SupSet L] : SupSet (CanonicalUltra L) where sSup s := ofVal (sSup (val '' s))
instance instInfSet [InfSet L] : InfSet (CanonicalUltra L) where sInf s := ofVal (sInf (val '' s))
/-- Complete lattice structure on `CanonicalUltra L` transported from `L`. -/
noncomputable instance instCompleteLattice [CompleteLattice L] :
    CompleteLattice (CanonicalUltra L) :=
  Function.Injective.completeLattice val (fun _ _ h ↦ CanonicalUltra.ext h) Iff.rfl Iff.rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun s ↦ by change sSup (val '' s) = ⨆ a ∈ s, a.val; rw [sSup_image])
    (fun s ↦ by change sInf (val '' s) = ⨅ a ∈ s, a.val; rw [sInf_image])
    rfl rfl
/-- Order isomorphism between `CanonicalUltra L` and `L`. -/
def orderIso [LE L] : CanonicalUltra L ≃o L where toEquiv := equiv L; map_rel_iff' := Iff.rfl
@[simp, grind =] theorem val_le_val [LE L] {x y : CanonicalUltra L} : x.val ≤ y.val ↔ x ≤ y :=
  Iff.rfl
@[simp, grind =] theorem val_lt_val [LT L] {x y : CanonicalUltra L} : x.val < y.val ↔ x < y :=
  Iff.rfl
@[simp, grind =] theorem val_top [Top L] : (⊤ : CanonicalUltra L).val = (⊤ : L) := rfl
@[simp, grind =] theorem val_bot [Bot L] : (⊥ : CanonicalUltra L).val = (⊥ : L) := rfl
@[simp, grind =] theorem val_sup [Max L] (x y : CanonicalUltra L) :
    (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp, grind =] theorem val_inf [Min L] (x y : CanonicalUltra L) :
    (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp, grind =] theorem val_sSup [SupSet L] (s : Set (CanonicalUltra L)) :
    (sSup s).val = sSup (val '' s) := rfl
@[simp, grind =] theorem val_sInf [InfSet L] (s : Set (CanonicalUltra L)) :
    (sInf s).val = sInf (val '' s) := rfl

private lemma canonical_ultraprod_pure_aux {M : Type u} [CompleteLattice M] {S : Type u}
    (g : S → M) (s : S) : (⨆ A ∈ (pure s : Ultrafilter S), ⨅ x ∈ A, g x) = g s := by
  refine le_antisymm (iSup₂_le fun A hA ↦ iInf₂_le s (hA : s ∈ A)) ?_
  have hs : ({s} : Set S) ∈ (pure s : Ultrafilter S) := rfl
  refine le_trans ?_ (le_iSup₂ (f := fun A _ ↦ ⨅ x ∈ A, g x) {s} hs)
  exact le_iInf₂ fun x hx ↦ by obtain rfl : x = s := hx; exact le_rfl

private lemma canonical_ultraprod_kleisli_aux {M : Type u} [CompleteLattice M] {S T : Type u}
    (g : S → M) (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    (⨆ A ∈ (kleisliPair μ ν : Filter S), ⨅ s ∈ A, g s) ≤
      ⨆ B ∈ (ν : Filter T), ⨅ t ∈ B, ⨆ C ∈ (μ t : Filter S), ⨅ s ∈ C, g s := by
  refine iSup₂_le fun A hA ↦ ?_
  have hB : {t : T | A ∈ μ t} ∈ ν := mem_kleisliPair_iff.mp hA
  refine le_trans ?_ (le_iSup₂ (f := fun B _ ↦
    ⨅ t ∈ B, ⨆ C ∈ (μ t : Filter S), ⨅ s ∈ C, g s) {t : T | A ∈ μ t} hB)
  exact le_iInf₂ fun t ht ↦ le_iSup₂ (f := fun C _ ↦ ⨅ s ∈ C, g s) A ht

private lemma canonical_ultraprod_map_aux {M : Type u} [CompleteLattice M] {W S : Type u}
    (g : S → M) (i : W → S) (ν : Ultrafilter W) :
    (⨆ A ∈ (ν.map i : Filter S), ⨅ s ∈ A, g s) = ⨆ B ∈ (ν : Filter W), ⨅ w ∈ B, g (i w) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun A hA ↦ ?_
    have hpre : i ⁻¹' A ∈ ν := (Ultrafilter.mem_map).mp hA
    refine le_trans ?_ (le_iSup₂ (f := fun B _ ↦ ⨅ w ∈ B, g (i w)) (i ⁻¹' A) hpre)
    exact le_iInf₂ fun w hw ↦ iInf₂_le (i w) hw
  · refine iSup₂_le fun B hB ↦ ?_
    have himg : i '' B ∈ ν.map i := by
      rw [Ultrafilter.mem_map]
      exact Filter.mem_of_superset hB (Set.subset_preimage_image i B)
    refine le_trans ?_ (le_iSup₂ (f := fun A _ ↦ ⨅ s ∈ A, g s) (i '' B) himg)
    refine le_iInf₂ fun s hs ↦ ?_
    rcases hs with ⟨w, hwB, rfl⟩
    exact iInf₂_le w hwB

/-- Canonical ultraposet structure on `CanonicalUltra L` for any complete lattice `L`,
defined by $\langle f, \mu \rangle := \bigvee_{A \in \mu} \bigwedge_{s \in A} f(s)$. -/
noncomputable instance instUltraposet [CompleteLattice L] : Ultraposet (CanonicalUltra L) where
  ultraprod f μ := ofVal (⨆ A ∈ (μ : Filter _), ⨅ s ∈ A, (f s).val)
  ultraprod_mono {S f g} hfg _ := by
    change (⨆ A ∈ (_ : Filter S), ⨅ s ∈ A, (f s).val) ≤
      ⨆ A ∈ (_ : Filter S), ⨅ s ∈ A, (g s).val
    exact iSup₂_mono fun _ _ ↦ iInf₂_mono fun s _ ↦ hfg s
  ultraprod_pure f s := by
    exact CanonicalUltra.ext (canonical_ultraprod_pure_aux (fun x ↦ (f x).val) s)
  ultraprod_kleisliPair_le {S T} f μ ν := by
    change (⨆ A ∈ (kleisliPair μ ν : Filter S), ⨅ s ∈ A, (f s).val) ≤
      ⨆ B ∈ (ν : Filter T), ⨅ t ∈ B, ⨆ C ∈ (μ t : Filter S), ⨅ s ∈ C, (f s).val
    exact canonical_ultraprod_kleisli_aux (fun s ↦ (f s).val) μ ν
  ultraprod_map_of_injective {W S} f {i} _ ν := by
    exact CanonicalUltra.ext (canonical_ultraprod_map_aux (fun s ↦ (f s).val) i ν)

/-- Explicit formula for the underlying `L`-value of the canonical ultraproduct. -/
theorem val_ultraprod [CompleteLattice L] {S : Type u} (f : S → CanonicalUltra L)
    (μ : Ultrafilter S) :
    (Ultraposet.ultraprod f μ).val = ⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, (f s).val := rfl
private lemma val_iSup_canonical [CompleteLattice L] {ι : Sort*} (g : ι → CanonicalUltra L) :
    (⨆ x, g x).val = ⨆ x, (g x).val := by rw [iSup, val_sSup, sSup_image, iSup_range]
private lemma val_iInf_canonical [CompleteLattice L] {ι : Sort*} (g : ι → CanonicalUltra L) :
    (⨅ x, g x).val = ⨅ x, (g x).val := by rw [iInf, val_sInf, sInf_image, iInf_range]
/-- Explicit formula for the canonical ultraproduct on `CanonicalUltra L`. -/
theorem ultraprod_eq [CompleteLattice L] {S : Type u} (f : S → CanonicalUltra L)
    (μ : Ultrafilter S) : Ultraposet.ultraprod f μ = ⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, f s := by
  apply CanonicalUltra.ext
  rw [val_ultraprod, val_iSup_canonical]
  refine iSup_congr fun A ↦ ?_
  rw [val_iSup_canonical]
  refine iSup_congr fun _ ↦ ?_
  rw [val_iInf_canonical]
  refine iInf_congr fun s ↦ ?_
  rw [val_iInf_canonical]
end Basic
end CanonicalUltra

/-! ### 7. Direct Ultraposet on $\mathbf{2} = \{0 < 1\}$ (`TwoPoset.instUltraposet`) -/

namespace TwoPoset
section Ultraposet
/-- Canonical ultraposet structure on $\mathbf{2} = \mathrm{TwoPoset}.\{u\}$:
$\langle f, \mu \rangle = \bigvee_{A \in \mu} \bigwedge_{s \in A} f(s)$, agreeing with both the
canonical complete-lattice ultrastructure and `Ultrafilter.extend`. -/
noncomputable instance instUltraposet : Ultraposet TwoPoset.{u} where
  ultraprod f μ := ⨆ A ∈ (μ : Filter _), ⨅ s ∈ A, f s
  ultraprod_mono {S f g} hfg μ := by
    change (⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, f s) ≤ ⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, g s
    exact iSup₂_mono fun _ _ ↦ iInf₂_mono fun s _ ↦ hfg s
  ultraprod_pure f s := by exact CanonicalUltra.canonical_ultraprod_pure_aux f s
  ultraprod_kleisliPair_le f μ ν := by exact CanonicalUltra.canonical_ultraprod_kleisli_aux f μ ν
  ultraprod_map_of_injective {W S} f {i} _ ν := by
    exact CanonicalUltra.canonical_ultraprod_map_aux f i ν
/-- Explicit formula showing the ultraproduct on `TwoPoset.{u}` coincides with the
canonical complete-lattice formula $\bigvee_{A \in \mu} \bigwedge_{s \in A} f(s)$. -/
theorem ultraprod_eq_canonical {S : Type u} (f : S → TwoPoset.{u}) (μ : Ultrafilter S) :
    Ultraposet.ultraprod f μ = ⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, f s := rfl
@[simp, grind =]
theorem ultraprod_eq_top_iff {S : Type u} (f : S → TwoPoset.{u}) (μ : Ultrafilter S) :
    Ultraposet.ultraprod f μ = (⊤ : TwoPoset.{u}) ↔ f ⁻¹' {⊤} ∈ μ := by
  change (⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, f s) = ⊤ ↔ f ⁻¹' {⊤} ∈ μ
  have hiInf : ∀ (s : Set S), (⨅ x ∈ s, f x) = ⊤ ↔ s ⊆ f ⁻¹' {⊤} := fun s ↦
    ⟨fun h x hx ↦ top_le_iff.mp (h ▸ iInf₂_le x hx),
      fun h ↦ top_unique (le_iInf₂ fun x hx ↦ (h hx : f x = ⊤).ge)⟩
  constructor
  · intro h
    rw [iSup, sSup_eq_top_iff, Set.mem_range] at h
    rcases h with ⟨A, hA⟩
    rw [iSup, sSup_eq_top_iff, Set.mem_range] at hA
    rcases hA with ⟨hAμ, htop⟩
    exact Filter.mem_of_superset hAμ ((hiInf A).mp htop)
  · intro hpre
    refine top_unique ?_
    refine le_trans ?_ (le_iSup₂ (f := fun A _ ↦ ⨅ s ∈ A, f s) (f ⁻¹' {⊤}) hpre)
    exact ((hiInf (f ⁻¹' {⊤})).mpr Set.Subset.rfl).ge
@[simp, grind =]
theorem ultraprod_eq_bot_iff {S : Type u} (f : S → TwoPoset.{u}) (μ : Ultrafilter S) :
    Ultraposet.ultraprod f μ = (⊥ : TwoPoset.{u}) ↔ f ⁻¹' {⊥} ∈ μ := by
  have hcompl : (f ⁻¹' {⊥} : Set S) = (f ⁻¹' {⊤})ᶜ := by
    ext s
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_preimage,
      Set.mem_singleton_iff, eq_bot_iff_ne_top]
  rw [← ne_top_iff, ne_eq, ultraprod_eq_top_iff, ← Ultrafilter.compl_mem_iff_notMem, ← hcompl]
/-- On $\mathbf{2} = \mathrm{TwoPoset}.\{u\}$, the canonical complete-lattice ultrastructure
coincides with the compact Hausdorff convergence ultrastructure `Ultrafilter.extend`. -/
theorem ultraprod_eq_extend {S : Type u} (f : S → TwoPoset.{u}) (μ : Ultrafilter S) :
    Ultraposet.ultraprod f μ = Ultrafilter.extend f μ := by
  symm
  rw [ultrafilter_extend_eq_iff, nhds_discrete, Filter.le_pure_iff, Ultrafilter.mem_coe,
    Ultrafilter.mem_map]
  rcases eq_bot_or_eq_top (Ultraposet.ultraprod f μ) with hbot | htop
  · rw [hbot]; exact (ultraprod_eq_bot_iff f μ).mp hbot
  · rw [htop]; exact (ultraprod_eq_top_iff f μ).mp htop
end Ultraposet
end TwoPoset
/-! ### 8. Pointwise Presheaf Ultrastructure on `[Q, P]` (`Q →o P`) -/

section PresheafUltraposet

variable {Q P : Type u} [Preorder Q] [PartialOrder P] [Ultraposet P]

/-- Pointwise ultraposet structure on the monotone map poset `[Q, P]` (`Q →o P`), sending
$f : S \to (Q \to_{\mathrm{o}} P)$ and $\mu \in \beta S$ to
$q \mapsto \langle s \mapsto f(s)(q), \mu \rangle$. -/
instance instUltraposetOrderHom : Ultraposet (Q →o P) where
  ultraprod f μ :=
    { toFun := fun q ↦ Ultraposet.ultraprod (fun s ↦ f s q) μ
      monotone' := fun _ _ hq ↦
        Ultraposet.ultraprod_mono (fun s ↦ (f s).monotone hq) μ }
  ultraprod_mono hfg μ q := Ultraposet.ultraprod_mono (fun s ↦ hfg s q) μ
  ultraprod_pure f s := OrderHom.ext _ _ (funext fun q ↦
    Ultraposet.ultraprod_pure (fun x ↦ f x q) s)
  ultraprod_kleisliPair_le f μ ν q :=
    Ultraposet.ultraprod_kleisliPair_le (fun s ↦ f s q) μ ν
  ultraprod_map_of_injective {_ _} f {_} hi ν := OrderHom.ext _ _ (funext fun q ↦
    Ultraposet.ultraprod_map_of_injective (fun s ↦ f s q) hi ν)

/-- Pointwise evaluation of the ultraproduct on `Q →o P`. -/
@[simp, grind =]
theorem orderHom_ultraprod_apply {S : Type u} (f : S → (Q →o P)) (μ : Ultrafilter S) (q : Q) :
    Ultraposet.ultraprod f μ q = Ultraposet.ultraprod (fun s ↦ f s q) μ :=
  rfl

end PresheafUltraposet

/-! ### 9. Completeness of `UltLPos(P, Q)` and `UltRPos(P, Q)` (`lem:joinpoint`) -/

namespace LeftUltrafunctor

section CompleteLattice

variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [CompleteLattice Q] [Ultraposet Q]

/-- Constant bottom map $p \mapsto \bot$ as a left ultrafunctor $P \to Q$. -/
instance instBot : Bot (LeftUltrafunctor P Q) where
  bot :=
    { toFun := fun _ ↦ ⊥
      monotone' := fun _ _ _ ↦ le_rfl
      map_ultraprod_le' := fun _ _ ↦ bot_le }

@[simp, grind =]
theorem bot_apply (p : P) : (⊥ : LeftUltrafunctor P Q) p = ⊥ := rfl

/-- Pointwise binary join of left ultrafunctors $P \to Q$. -/
instance instMax : Max (LeftUltrafunctor P Q) where
  max φ ψ :=
    { toFun := fun p ↦ φ p ⊔ ψ p
      monotone' := fun _ _ h ↦ sup_le_sup (φ.monotone h) (ψ.monotone h)
      map_ultraprod_le' := fun f μ ↦
        sup_le
          ((φ.map_ultraprod_le f μ).trans
            (Ultraposet.ultraprod_mono (fun s ↦ le_sup_left (b := ψ (f s))) μ))
          ((ψ.map_ultraprod_le f μ).trans
            (Ultraposet.ultraprod_mono (fun s ↦ le_sup_right (a := φ (f s))) μ)) }

@[simp, grind =]
theorem sup_apply (φ ψ : LeftUltrafunctor P Q) (p : P) : (φ ⊔ ψ) p = φ p ⊔ ψ p := rfl

/-- Pointwise arbitrary supremum of a set of left ultrafunctors $P \to Q$. -/
noncomputable instance instSupSet : SupSet (LeftUltrafunctor P Q) where
  sSup Φ :=
    { toFun := fun p ↦ ⨆ φ ∈ Φ, φ p
      monotone' := fun _ _ h ↦ iSup₂_mono fun φ _ ↦ φ.monotone h
      map_ultraprod_le' := fun f μ ↦
        iSup₂_le fun φ hφ ↦
          (φ.map_ultraprod_le f μ).trans
            (Ultraposet.ultraprod_mono
              (fun s ↦ le_biSup (fun (ψ : LeftUltrafunctor P Q) ↦ ψ (f s)) hφ) μ) }

@[simp, grind =]
theorem sSup_apply (Φ : Set (LeftUltrafunctor P Q)) (p : P) :
    sSup Φ p = ⨆ φ ∈ Φ, φ p := rfl

/-- For any ultraposet `P` and complete-lattice ultraposet `Q` (with an arbitrary ultraposet
structure), `LeftUltrafunctor P Q` is a complete lattice with joins computed pointwise in
`P →o Q`. -/
noncomputable instance instCompleteLattice : CompleteLattice (LeftUltrafunctor P Q) :=
  completeLatticeOfSup (LeftUltrafunctor P Q) fun _ ↦
    ⟨fun _ hφ p ↦ le_biSup (fun (ψ : LeftUltrafunctor P Q) ↦ ψ p) hφ,
      fun _ hψ p ↦ iSup₂_le fun _ hφ ↦ hψ hφ p⟩

@[simp, grind =]
theorem iSup_apply {ι : Sort*} (φ : ι → LeftUltrafunctor P Q) (p : P) :
    (⨆ i, φ i) p = ⨆ i, φ i p := by
  rw [iSup, sSup_apply, iSup_range]

/-- Pointwise evaluation of the top left ultrafunctor `⊤ : LeftUltrafunctor P Q` yields `⊤`. -/
@[simp, grind =]
theorem top_apply (p : P) : (⊤ : LeftUltrafunctor P Q) p = ⊤ := by
  let cTop : LeftUltrafunctor P Q :=
    { toFun := fun _ ↦ ⊤
      monotone' := fun _ _ _ ↦ le_rfl
      map_ultraprod_le' := fun _ μ ↦
        le_top.trans (Ultraposet.le_ultraprod_const (P := Q) ⊤ μ) }
  exact top_unique (le_top (a := cTop) p)

end CompleteLattice

end LeftUltrafunctor

namespace RightUltrafunctor

section CompleteLattice

variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [CompleteLattice Q] [Ultraposet Q]

/-- Constant top map $p \mapsto \top$ as a right ultrafunctor $P \to Q$. -/
instance instTop : Top (RightUltrafunctor P Q) where
  top :=
    { toFun := fun _ ↦ ⊤
      monotone' := fun _ _ _ ↦ le_rfl
      le_map_ultraprod' := fun _ _ ↦ le_top }

@[simp, grind =]
theorem top_apply (p : P) : (⊤ : RightUltrafunctor P Q) p = ⊤ := rfl

/-- Pointwise binary meet of right ultrafunctors $P \to Q$. -/
instance instMin : Min (RightUltrafunctor P Q) where
  min φ ψ :=
    { toFun := fun p ↦ φ p ⊓ ψ p
      monotone' := fun _ _ h ↦ inf_le_inf (φ.monotone h) (ψ.monotone h)
      le_map_ultraprod' := fun f μ ↦
        le_inf
          ((Ultraposet.ultraprod_mono (fun s ↦ inf_le_left (b := ψ (f s))) μ).trans
            (φ.le_map_ultraprod f μ))
          ((Ultraposet.ultraprod_mono (fun s ↦ inf_le_right (a := φ (f s))) μ).trans
            (ψ.le_map_ultraprod f μ)) }

@[simp, grind =]
theorem inf_apply (φ ψ : RightUltrafunctor P Q) (p : P) : (φ ⊓ ψ) p = φ p ⊓ ψ p := rfl

/-- Pointwise arbitrary infimum of a set of right ultrafunctors $P \to Q$. -/
noncomputable instance instInfSet : InfSet (RightUltrafunctor P Q) where
  sInf Φ :=
    { toFun := fun p ↦ ⨅ φ ∈ Φ, φ p
      monotone' := fun _ _ h ↦ iInf₂_mono fun φ _ ↦ φ.monotone h
      le_map_ultraprod' := fun f μ ↦
        le_iInf₂ fun φ hφ ↦
          (Ultraposet.ultraprod_mono
            (fun s ↦ biInf_le (fun (ψ : RightUltrafunctor P Q) ↦ ψ (f s)) hφ) μ).trans
            (φ.le_map_ultraprod f μ) }

@[simp, grind =]
theorem sInf_apply (Φ : Set (RightUltrafunctor P Q)) (p : P) :
    sInf Φ p = ⨅ φ ∈ Φ, φ p := rfl

/-- For any ultraposet `P` and complete-lattice ultraposet `Q` (with an arbitrary ultraposet
structure), `RightUltrafunctor P Q` is a complete lattice with meets computed pointwise in
`P →o Q`. -/
noncomputable instance instCompleteLattice : CompleteLattice (RightUltrafunctor P Q) :=
  completeLatticeOfInf (RightUltrafunctor P Q) fun _ ↦
    ⟨fun _ hφ p ↦ biInf_le (fun (ψ : RightUltrafunctor P Q) ↦ ψ p) hφ,
      fun _ hψ p ↦ le_iInf₂ fun _ hφ ↦ hψ hφ p⟩

@[simp, grind =]
theorem iInf_apply {ι : Sort*} (φ : ι → RightUltrafunctor P Q) (p : P) :
    (⨅ i, φ i) p = ⨅ i, φ i p := by
  rw [iInf, sInf_apply, iInf_range]

end CompleteLattice

end RightUltrafunctor

/-! ### 10. Closed Subsets of Ultraposets and Restriction (`def:closeset`, `lem:clores`) -/

section UltraClosed

section SingleUltraposet

variable {P : Type u} [PartialOrder P] [Ultraposet P]

/-- A subset $K \subseteq P$ of an ultraposet $P$ is *closed* (`IsUltraClosed K`) if for every
index type $S$, family $f : S \to P$, and ultrafilter $\mu \in \beta S$,
$f^{-1}(K) \in \mu \implies \langle f, \mu \rangle \in K$. -/
def IsUltraClosed (K : Set P) : Prop :=
  ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
    f ⁻¹' K ∈ μ → Ultraposet.ultraprod f μ ∈ K

/-- Definitional unfolding of `IsUltraClosed`. -/
theorem isUltraClosed_def (K : Set P) :
    IsUltraClosed K = ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
      f ⁻¹' K ∈ μ → Ultraposet.ultraprod f μ ∈ K :=
  rfl

@[simp, grind =]
theorem isUltraClosed_iff {K : Set P} :
    IsUltraClosed K ↔ ∀ {S : Type u} (f : S → P) (μ : Ultrafilter S),
      f ⁻¹' K ∈ μ → Ultraposet.ultraprod f μ ∈ K :=
  Iff.rfl

/-- By locality of ultraproducts, a subset $K \subseteq P$ is closed if and only if for every
family $f : S \to P$ valued everywhere in $K$ and every $\mu \in \beta S$,
$\langle f, \mu \rangle \in K$. -/
theorem isUltraClosed_iff_forall_mem {K : Set P} :
    IsUltraClosed K ↔ ∀ {S : Type u} (f : S → P), (∀ s, f s ∈ K) →
      ∀ μ : Ultrafilter S, Ultraposet.ultraprod f μ ∈ K := by
  refine ⟨fun hK S f hf μ ↦ hK f μ (Filter.univ_mem' hf), fun hK S f μ hpre ↦ ?_⟩
  let i : {s : S // s ∈ f ⁻¹' K} → S := Subtype.val
  have hi : Function.Injective i := Subtype.val_injective
  have hrange : Set.range i ∈ μ := by rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  obtain ⟨ν, rfl⟩ := (mem_range_ultrafilter_map_iff_of_injective hi).mpr hrange
  rw [Ultraposet.ultraprod_map_of_injective f hi ν]
  exact hK (f ∘ i) (fun w ↦ w.2) ν

end SingleUltraposet

/-- Bundled closed subset $K \in \mathrm{Cl}(P)$ of an ultraposet $P$, ordered by inclusion. -/
@[ext]
structure UltraClosedSet (P : Type u) [PartialOrder P] [Ultraposet P] : Type u where
  /-- Underlying subset of `P`. -/
  carrier : Set P
  /-- Closedness under ultraproducts in `P`. -/
  isUltraClosed' : IsUltraClosed carrier

namespace UltraClosedSet

section API

variable {P : Type u} [PartialOrder P] [Ultraposet P]

/-- Membership coercion `SetLike (UltraClosedSet P) P`. -/
instance instSetLike : SetLike (UltraClosedSet P) P where
  coe := carrier
  coe_injective _ _ h := UltraClosedSet.ext h

/-- Partial order by set inclusion on `UltraClosedSet P`. -/
instance instPartialOrder : PartialOrder (UltraClosedSet P) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Every `K : UltraClosedSet P` satisfies `IsUltraClosed (K : Set P)`. -/
theorem isUltraClosed (K : UltraClosedSet P) : IsUltraClosed (K : Set P) := K.isUltraClosed'

@[simp, grind =]
theorem coe_mk (K : Set P) (hK : IsUltraClosed K) : ((⟨K, hK⟩ : UltraClosedSet P) : Set P) = K :=
  rfl

@[simp, grind =]
theorem mem_mk {K : Set P} {hK : IsUltraClosed K} {x : P} :
    x ∈ (⟨K, hK⟩ : UltraClosedSet P) ↔ x ∈ K := Iff.rfl

@[simp, grind =]
theorem le_iff_subset {K L : UltraClosedSet P} : K ≤ L ↔ (K : Set P) ⊆ (L : Set P) := Iff.rfl

/-- Restricted ultraposet structure on any closed subposet `K : UltraClosedSet P`. -/
instance instUltraposet (K : UltraClosedSet P) : Ultraposet K where
  ultraprod f μ :=
    ⟨Ultraposet.ultraprod (fun s ↦ (f s : P)) μ,
      isUltraClosed_iff_forall_mem.mp K.isUltraClosed (fun s ↦ (f s : P)) (fun s ↦ (f s).2) μ⟩
  ultraprod_mono hfg μ := Ultraposet.ultraprod_mono (P := P) (fun s ↦ hfg s) μ
  ultraprod_pure f s := Subtype.ext (Ultraposet.ultraprod_pure (fun x ↦ (f x : P)) s)
  ultraprod_kleisliPair_le f μ ν :=
    Ultraposet.ultraprod_kleisliPair_le (fun s ↦ (f s : P)) μ ν
  ultraprod_map_of_injective {_ _} f {_} hi ν :=
    Subtype.ext (Ultraposet.ultraprod_map_of_injective (fun s ↦ (f s : P)) hi ν)

@[simp, grind =]
theorem coe_ultraprod (K : UltraClosedSet P) {S : Type u} (f : S → K) (μ : Ultrafilter S) :
    ((Ultraposet.ultraprod f μ : K) : P) = Ultraposet.ultraprod (fun s ↦ (f s : P)) μ :=
  rfl

/-- Subtype inclusion `K ↪ P` of a closed subposet is a strict ultrafunctor. -/
def subtypeUltrafunctor (K : UltraClosedSet P) : Ultrafunctor K P where
  toFun := Subtype.val
  monotone' _ _ h := h
  map_ultraprod' _ _ := rfl

@[simp, grind =]
theorem subtypeUltrafunctor_apply (K : UltraClosedSet P) (x : K) :
    K.subtypeUltrafunctor x = (x : P) := rfl

end API

end UltraClosedSet

variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]

/-- Restriction of a left ultrafunctor $\varphi : P \to Q$ to closed subposets $K \subseteq P$ and
$L \subseteq Q$ whenever $\varphi(K) \subseteq L$. -/
def LeftUltrafunctor.restrict (φ : LeftUltrafunctor P Q) (K : UltraClosedSet P)
    (L : UltraClosedSet Q) (hKL : ∀ x ∈ K, φ x ∈ L) : LeftUltrafunctor K L where
  toFun x := ⟨φ x.1, hKL x.1 x.2⟩
  monotone' _ _ h := φ.monotone h
  map_ultraprod_le' f μ := φ.map_ultraprod_le (fun s ↦ (f s : P)) μ

@[simp, grind =]
theorem LeftUltrafunctor.coe_restrict_apply (φ : LeftUltrafunctor P Q) (K : UltraClosedSet P)
    (L : UltraClosedSet Q) (hKL : ∀ x ∈ K, φ x ∈ L) (x : K) :
    ((φ.restrict K L hKL x : L) : Q) = φ x.1 := rfl

/-- Restriction of a right ultrafunctor $\varphi : P \to Q$ to closed subposets $K \subseteq P$
and $L \subseteq Q$ whenever $\varphi(K) \subseteq L$. -/
def RightUltrafunctor.restrict (φ : RightUltrafunctor P Q) (K : UltraClosedSet P)
    (L : UltraClosedSet Q) (hKL : ∀ x ∈ K, φ x ∈ L) : RightUltrafunctor K L where
  toFun x := ⟨φ x.1, hKL x.1 x.2⟩
  monotone' _ _ h := φ.monotone h
  le_map_ultraprod' f μ := φ.le_map_ultraprod (fun s ↦ (f s : P)) μ

@[simp, grind =]
theorem RightUltrafunctor.coe_restrict_apply (φ : RightUltrafunctor P Q) (K : UltraClosedSet P)
    (L : UltraClosedSet Q) (hKL : ∀ x ∈ K, φ x ∈ L) (x : K) :
    ((φ.restrict K L hKL x : L) : Q) = φ x.1 := rfl

/-- Restriction of an ultrafunctor $\varphi : P \to Q$ to closed subposets $K \subseteq P$ and
$L \subseteq Q$ whenever $\varphi(K) \subseteq L$. -/
def Ultrafunctor.restrict (φ : Ultrafunctor P Q) (K : UltraClosedSet P)
    (L : UltraClosedSet Q) (hKL : ∀ x ∈ K, φ x ∈ L) : Ultrafunctor K L where
  toFun x := ⟨φ x.1, hKL x.1 x.2⟩
  monotone' _ _ h := φ.monotone h
  map_ultraprod' f μ := Subtype.ext (φ.map_ultraprod (fun s ↦ (f s : P)) μ)

@[simp, grind =]
theorem Ultrafunctor.coe_restrict_apply (φ : Ultrafunctor P Q) (K : UltraClosedSet P)
    (L : UltraClosedSet Q) (hKL : ∀ x ∈ K, φ x ∈ L) (x : K) :
    ((φ.restrict K L hKL x : L) : Q) = φ x.1 := rfl

end UltraClosed

end Papers.arxiv_2304_10956
