module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Paula Catarino, "Constructive semigroups with apartness -- a state of the art",
   arXiv:2304.07290, https://arxiv.org/abs/2304.07290v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Setoid.Basic

/-!
# Classical Sets, Binary Relations, and Ordered Sets

This module formalizes the classical foundations on sets, binary relations, quotient sets, and
quasiordered and ordered sets from Section 2.1 (`ch-msa-21`) of Mitrović, Hounkonnou, and
Catarino, *Constructive semigroups with apartness -- a state of the art* (`arXiv:2304.07290`).

## Main declarations

* `SetRelAntisymm`, `SetRelPreorder`, `SetRelEquiv`, `SetRelOrder`: predicates characterizing
  antisymmetric relations, quasiorders (preorders), equivalences, and partial orders on `SetRel`.
* `isRefl_iff_id_subset`, `isSymm_iff_inv_subset`, `isSymm_iff_inv_eq`,
  `isAntisymm_iff_inter_inv_subset_id`: inclusion/identity characterizations of basic properties.
* `lemma_msart_11o`, `thm_msart_11_i`, `msart11Equiv`, `thm_msart_11_ii_bijective`,
  `thm_msart_11_iii`, `thm_msart_12`: surjectivity of the quotient map and the isomorphism
  theorems for sets.
* `IsIsotone`, `IsReverseIsotone`, `IsRelPreserving`, `OrderBijection`, `etaRel`, `lemma_pl1`:
  order morphisms, order bijections, and the kernel preorder `etaRel` induced by a map.
* `quotientRelExist`, `IsRelInvariant`, `quotientRelOfInv`, `quotientRelExist_isRefl`,
  `quotientRelExist_isSymm`, `lemma_rel_structure_repaired`, `lemma_msart_14`: quotient and
  inverse relations and the repaired preservation properties.
* `birkhoffSetoid`, `birkhoffOrderRel`, `toAntisymmetrization_surjective`,
  `toAntisymmetrization_isRelPreserving`, `lemma_msart_bl`, `isPartialOrder_iff_inter_inv_eq_id`,
  `lemma_msart_15`: Birkhoff's lemma reducing a quasiorder to a partial order and equivalence of
  the quotient relation conditions.
* `restrictRel`, `kerOrderRel`, `thm_d_msart_11_i`, `thm_d_msart_11_ii`, `thm_d_msart_11_iii`,
  `dMsart11RangeOrderBijection`, `dMsart11OrderBijection`, `thm_d_msart_11`, `thm_d_msart_112_i`,
  `dMsart112Lift`, `thm_d_msart_112_repaired`: the first and second isomorphism theorems
  for ordered sets.

## Source correspondence

* Section 2.1.2 (`ch-msa-212`, lines 384–477): `isRefl_iff_id_subset`, `isSymm_iff_inv_subset`,
  `isSymm_iff_inv_eq`, `isAntisymm_iff_inter_inv_subset_id`, `lemma_msart_11o` (`msart-11o`),
  `thm_msart_11_i`–`thm_msart_11_iii` (`msart-11`), `thm_msart_12` (`msart-12`).
* Section 2.1.3 (`ch-msa-213`, lines 482–696): `IsIsotone`, `IsReverseIsotone`,
  `IsRelPreserving`, `OrderBijection`, `etaRel`, `lemma_pl1` (`pl1`),
  `lemma_rel_structure_repaired` (`rel-structure`), `lemma_msart_14` (`msart-14`),
  `lemma_msart_bl` (`msart-bl`), `isPartialOrder_iff_inter_inv_eq_id`, `lemma_msart_15`
  (`msart-15`), `thm_d_msart_11_i`–`thm_d_msart_11_iii`, `dMsart11OrderBijection`,
  `thm_d_msart_11` (`d-msart-11`), `thm_d_msart_112_repaired` (`d-msart-112`).

## Source notes

* In `rel-structure`, preservation of antisymmetry and transitivity on `S / ε` requires
  `IsRelInvariant ε ρ`; without invariance, `quotientRelExist` preserves reflexivity and symmetry
  but need not preserve antisymmetry or transitivity.
* In `d-msart-11`, the ambient relation `ρ` on `S` is never used, so `thm_d_msart_11_i`–`iv`
  are stated without an unused relation on `S`.
* In `d-msart-112`, the induced map `S / ε_ρ → T` is not injective in general;
  `thm_d_msart_112_repaired` states the unique isotone factorization for quasiorders `ρ ⊆ η_f`
  together with the exact injectivity criterion `Setoid.ker f ≤ birkhoffSetoid ρ`.
-/

public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

/-! ### Section 2.1.2: Binary relations and set isomorphism theorems -/

section BinaryRelations

variable {S : Type*}

/-- Antisymmetry of a binary relation `ρ : SetRel S S`. -/
@[expose]
def SetRelAntisymm (ρ : SetRel S S) : Prop :=
  Std.Antisymm (· ~[ρ] ·)

theorem setRelAntisymm_def (ρ : SetRel S S) :
    SetRelAntisymm ρ ↔ Std.Antisymm (· ~[ρ] ·) :=
  Iff.rfl

@[simp, grind =]
theorem setRelAntisymm_iff (ρ : SetRel S S) :
    SetRelAntisymm ρ ↔ ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (y, x) ∈ ρ → x = y :=
  ⟨fun h _ _ hxy hyx ↦ h.antisymm _ _ hxy hyx, fun h ↦ ⟨h⟩⟩

/-- A binary relation `ρ : SetRel S S` is a quasiorder (preorder) if it is reflexive and
transitive. -/
def SetRelPreorder (ρ : SetRel S S) : Prop :=
  IsPreorder S (· ~[ρ] ·)

theorem setRelPreorder_def (ρ : SetRel S S) :
    SetRelPreorder ρ ↔ IsPreorder S (· ~[ρ] ·) :=
  Iff.rfl

@[simp, grind =]
theorem setRelPreorder_iff (ρ : SetRel S S) :
    SetRelPreorder ρ ↔ ρ.IsRefl ∧ ρ.IsTrans :=
  ⟨fun h ↦ ⟨h.toRefl, h.toIsTrans⟩, fun ⟨hr, ht⟩ ↦ { refl := hr.refl, trans := ht.trans }⟩

theorem setRelPreorder_iff_forall (ρ : SetRel S S) :
    SetRelPreorder ρ ↔
      (∀ x : S, (x, x) ∈ ρ) ∧ (∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (y, z) ∈ ρ → (x, z) ∈ ρ) :=
  ⟨fun h ↦ ⟨h.refl, h.trans⟩, fun ⟨hr, ht⟩ ↦ { refl := hr, trans := ht }⟩

/-- A binary relation `ρ : SetRel S S` is an equivalence if it is a symmetric quasiorder. -/
def SetRelEquiv (ρ : SetRel S S) : Prop :=
  IsEquiv S (· ~[ρ] ·)

theorem setRelEquiv_def (ρ : SetRel S S) :
    SetRelEquiv ρ ↔ IsEquiv S (· ~[ρ] ·) :=
  Iff.rfl

@[simp, grind =]
theorem setRelEquiv_iff (ρ : SetRel S S) :
    SetRelEquiv ρ ↔ ρ.IsRefl ∧ ρ.IsSymm ∧ ρ.IsTrans :=
  ⟨fun h ↦ ⟨h.toRefl, h.toSymm, h.toIsTrans⟩,
    fun ⟨hr, hs, ht⟩ ↦ { refl := hr.refl, symm := hs.symm, trans := ht.trans }⟩

theorem setRelEquiv_iff_preorder_symm (ρ : SetRel S S) :
    SetRelEquiv ρ ↔ SetRelPreorder ρ ∧ ρ.IsSymm := by
  simp only [setRelEquiv_iff, setRelPreorder_iff]
  tauto

/-- A binary relation `ρ : SetRel S S` is a partial order if it is an antisymmetric quasiorder. -/
@[expose]
def SetRelOrder (ρ : SetRel S S) : Prop :=
  IsPartialOrder S (· ~[ρ] ·)

theorem setRelOrder_def (ρ : SetRel S S) :
    SetRelOrder ρ ↔ IsPartialOrder S (· ~[ρ] ·) :=
  Iff.rfl

@[simp, grind =]
theorem setRelOrder_iff (ρ : SetRel S S) :
    SetRelOrder ρ ↔ ρ.IsRefl ∧ Std.Antisymm (· ~[ρ] ·) ∧ ρ.IsTrans :=
  ⟨fun h ↦ ⟨h.toRefl, h.toAntisymm, h.toIsTrans⟩,
    fun ⟨hr, ha, ht⟩ ↦ { refl := hr.refl, antisymm := ha.antisymm, trans := ht.trans }⟩

theorem setRelOrder_iff_preorder_antisymm (ρ : SetRel S S) :
    SetRelOrder ρ ↔ SetRelPreorder ρ ∧ SetRelAntisymm ρ := by
  simp only [setRelOrder_iff, setRelPreorder_iff, setRelAntisymm_def]
  tauto

/-- A binary relation `ρ` is reflexive if and only if the diagonal `SetRel.id` is contained in
`ρ`. -/
theorem isRefl_iff_id_subset (ρ : SetRel S S) : ρ.IsRefl ↔ SetRel.id ⊆ ρ :=
  SetRel.id_subset_iff.symm

/-- A binary relation `ρ` is symmetric if and only if `ρ.inv ⊆ ρ`. -/
theorem isSymm_iff_inv_subset (ρ : SetRel S S) : ρ.IsSymm ↔ ρ.inv ⊆ ρ :=
  ⟨fun h ⟨_x, _y⟩ hxy ↦ h.symm _ _ hxy, fun h ↦ ⟨fun _ _ hxy ↦ @h (_, _) hxy⟩⟩

/-- A binary relation `ρ` is symmetric if and only if `ρ.inv = ρ`. -/
theorem isSymm_iff_inv_eq (ρ : SetRel S S) : ρ.IsSymm ↔ ρ.inv = ρ :=
  SetRel.inv_eq_self_iff.symm

/-- A binary relation `ρ` is antisymmetric if and only if `ρ ∩ ρ.inv ⊆ SetRel.id`. -/
theorem isAntisymm_iff_inter_inv_subset_id (ρ : SetRel S S) :
    Std.Antisymm (· ~[ρ] ·) ↔ ρ ∩ ρ.inv ⊆ SetRel.id :=
  ⟨fun h ⟨_x, _y⟩ ⟨hxy, hyx⟩ ↦ h.antisymm _ _ hxy hyx,
    fun h ↦ ⟨fun _ _ hxy hyx ↦ h ⟨hxy, hyx⟩⟩⟩

/-- Equivalent characterization of `SetRelAntisymm ρ` as `ρ ∩ ρ.inv ⊆ SetRel.id`. -/
theorem setRelAntisymm_iff_inter_inv_subset_id (ρ : SetRel S S) :
    SetRelAntisymm ρ ↔ ρ ∩ ρ.inv ⊆ SetRel.id :=
  isAntisymm_iff_inter_inv_subset_id ρ

end BinaryRelations

section QuotientSets

variable {S T : Type*}

/-- The natural projection `Quotient.mk ε : S → Quotient ε` onto the quotient set is surjective. -/
theorem lemma_msart_11o (ε : Setoid S) : Function.Surjective (Quotient.mk ε) :=
  Quotient.mk_surjective

/-- First isomorphism theorem for sets, uniqueness and injectivity part: `Setoid.kerLift f` is
the unique map `φ : Quotient (Setoid.ker f) → T` satisfying `φ ∘ Quotient.mk (Setoid.ker f) = f`,
and it is injective. -/
theorem thm_msart_11_i (f : S → T) :
    Function.Injective (Setoid.kerLift f) ∧
      Setoid.kerLift f ∘ Quotient.mk (Setoid.ker f) = f ∧
      ∀ φ : Quotient (Setoid.ker f) → T,
        φ ∘ Quotient.mk (Setoid.ker f) = f → φ = Setoid.kerLift f := by
  refine ⟨Setoid.kerLift_injective f, rfl, fun φ hφ ↦ ?_⟩
  funext q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact congr_fun hφ x

/-- First isomorphism theorem for sets, surjectivity to bijectivity: if `f` is surjective, then
`Setoid.kerLift f` is bijective. -/
theorem thm_msart_11_ii_bijective {f : S → T} (hf : Function.Surjective f) :
    Function.Bijective (Setoid.kerLift f) :=
  ⟨Setoid.kerLift_injective f, fun y ↦
    let ⟨x, hx⟩ := hf y
    ⟨Quotient.mk (Setoid.ker f) x, hx⟩⟩

/-- First isomorphism theorem for sets, equivalence form: when `f : S → T` is surjective,
`Quotient (Setoid.ker f)` is in bijection with `T` via `⟦x⟧ ↦ f x`. -/
@[expose]
noncomputable def msart11Equiv (f : S → T) (hf : Function.Surjective f) :
    Quotient (Setoid.ker f) ≃ T :=
  Setoid.quotientKerEquivOfSurjective f hf

@[simp]
theorem thm_msart_11_ii_apply (f : S → T) (hf : Function.Surjective f) (x : S) :
    msart11Equiv f hf (Quotient.mk (Setoid.ker f) x) = f x :=
  rfl

/-- First isomorphism theorem for sets, surjectivity equivalence: `Setoid.kerLift f` is
surjective if and only if `f` is surjective. -/
theorem thm_msart_11_iii (f : S → T) :
    Function.Surjective (Setoid.kerLift f) ↔ Function.Surjective f :=
  ⟨fun h y ↦ by obtain ⟨q, hq⟩ := h y; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨x, hq⟩,
    fun h y ↦ let ⟨x, hx⟩ := h y; ⟨Quotient.mk (Setoid.ker f) x, hx⟩⟩

/-- Second isomorphism theorem for sets (universal property of quotients): if `ε ≤ Setoid.ker f`,
then `Quotient.lift f` is the unique map `φ : Quotient ε → T` with `φ ∘ Quotient.mk ε = f`. -/
theorem thm_msart_12 (ε : Setoid S) (f : S → T) (h : ε ≤ Setoid.ker f) :
    Quotient.lift (s := ε) f (fun _ _ hab ↦ h hab) ∘ Quotient.mk ε = f ∧
      ∀ ψ : Quotient ε → T,
        ψ ∘ Quotient.mk ε = f →
          ψ = Quotient.lift (s := ε) f (fun _ _ hab ↦ h hab) := by
  refine ⟨rfl, fun ψ hψ ↦ ?_⟩
  funext q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact congr_fun hψ x

end QuotientSets

/-! ### Section 2.1.3: Ordered sets, morphisms, and quotient relations -/

section OrderedMorphisms

variable {S T : Type*}

/-- A map `f : S → T` is isotone from `(S, ρ)` to `(T, σ)` if `(x, y) ∈ ρ` implies
`(f x, f y) ∈ σ`. -/
@[expose]
def IsIsotone (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (f x, f y) ∈ σ

@[simp, grind =]
theorem isIsotone_iff (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    IsIsotone ρ σ f ↔ ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (f x, f y) ∈ σ :=
  Iff.rfl

/-- A map `f : S → T` is reverse isotone from `(S, ρ)` to `(T, σ)` if `(f x, f y) ∈ σ` implies
`(x, y) ∈ ρ`. -/
@[expose]
def IsReverseIsotone (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, (f x, f y) ∈ σ → (x, y) ∈ ρ

@[simp, grind =]
theorem isReverseIsotone_iff (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    IsReverseIsotone ρ σ f ↔ ∀ ⦃x y : S⦄, (f x, f y) ∈ σ → (x, y) ∈ ρ :=
  Iff.rfl

/-- A map `f : S → T` is relation preserving between `(S, ρ)` and `(T, σ)` if
`(f x, f y) ∈ σ ↔ (x, y) ∈ ρ`. -/
@[expose]
def IsRelPreserving (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, (f x, f y) ∈ σ ↔ (x, y) ∈ ρ

@[simp, grind =]
theorem isRelPreserving_iff (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    IsRelPreserving ρ σ f ↔ ∀ ⦃x y : S⦄, (f x, f y) ∈ σ ↔ (x, y) ∈ ρ :=
  Iff.rfl

/-- A map is relation preserving if and only if it is both isotone and reverse isotone. -/
theorem isRelPreserving_iff_isotone_and_reverse (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    IsRelPreserving ρ σ f ↔ IsIsotone ρ σ f ∧ IsReverseIsotone ρ σ f :=
  ⟨fun h ↦ ⟨fun _ _ hxy ↦ (h).2 hxy, fun _ _ hxy ↦ (h).1 hxy⟩,
    fun ⟨hi, hr⟩ _ _ ↦ ⟨fun h ↦ hr h, fun h ↦ hi h⟩⟩

/-- An order bijection between relational systems `(S, ρ)` and `(T, σ)` is a relation
isomorphism `(· ~[ρ] ·) ≃r (· ~[σ] ·)`. -/
abbrev OrderBijection (ρ : SetRel S S) (σ : SetRel T T) :=
  (· ~[ρ] ·) ≃r (· ~[σ] ·)

/-- An `OrderBijection` is isotone. -/
theorem OrderBijection.isIsotone {ρ : SetRel S S} {σ : SetRel T T} (e : OrderBijection ρ σ) :
    IsIsotone ρ σ e :=
  fun _ _ h ↦ e.map_rel_iff.2 h

/-- An `OrderBijection` is reverse isotone. -/
theorem OrderBijection.isReverseIsotone {ρ : SetRel S S} {σ : SetRel T T}
    (e : OrderBijection ρ σ) : IsReverseIsotone ρ σ e :=
  fun _ _ h ↦ e.map_rel_iff.1 h

/-- An `OrderBijection` is relation preserving. -/
theorem OrderBijection.isRelPreserving {ρ : SetRel S S} {σ : SetRel T T}
    (e : OrderBijection ρ σ) : IsRelPreserving ρ σ e :=
  fun _ _ ↦ e.map_rel_iff

/-- Constructs an `OrderBijection` from a bijective, isotone, and reverse isotone map. -/
@[expose]
noncomputable def orderBijectionOfBijective {ρ : SetRel S S} {σ : SetRel T T} (f : S → T)
    (hbij : Function.Bijective f) (hiso : IsIsotone ρ σ f) (hrev : IsReverseIsotone ρ σ f) :
    OrderBijection ρ σ where
  toEquiv := Equiv.ofBijective f hbij
  map_rel_iff' := ⟨fun h ↦ hrev h, fun h ↦ hiso h⟩

/-- Evaluation of `orderBijectionOfBijective` at a point. -/
@[simp]
theorem orderBijectionOfBijective_apply {ρ : SetRel S S} {σ : SetRel T T} (f : S → T)
    (hbij : Function.Bijective f) (hiso : IsIsotone ρ σ f) (hrev : IsReverseIsotone ρ σ f)
    (x : S) :
    orderBijectionOfBijective f hbij hiso hrev x = f x :=
  rfl

/-- The relation `η_f` induced on `S` by pulling back `σ : SetRel T T` along `f : S → T`. -/
@[expose]
def etaRel (σ : SetRel T T) (f : S → T) : SetRel S S :=
  Prod.map f f ⁻¹' σ

theorem etaRel_def (σ : SetRel T T) (f : S → T) :
    etaRel σ f = Prod.map f f ⁻¹' σ :=
  rfl

@[simp, grind =]
theorem mem_etaRel_iff {σ : SetRel T T} {f : S → T} {x y : S} :
    (x, y) ∈ etaRel σ f ↔ (f x, f y) ∈ σ :=
  Iff.rfl

/-- Characterization of isotonicity via inclusion into `etaRel σ f`. -/
theorem lemma_pl1_i (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    IsIsotone ρ σ f ↔ ρ ⊆ etaRel σ f :=
  ⟨fun h _ p ↦ h p, fun h _ _ p ↦ h p⟩

/-- Characterization of reverse isotonicity via containing `etaRel σ f`. -/
theorem lemma_pl1_ii (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    IsReverseIsotone ρ σ f ↔ etaRel σ f ⊆ ρ :=
  ⟨fun h _ p ↦ h p, fun h _ _ p ↦ h p⟩

/-- Characterization of relation preservation via equality with `etaRel σ f`. -/
theorem lemma_pl1_iii (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    IsRelPreserving ρ σ f ↔ etaRel σ f = ρ :=
  ⟨fun h ↦ Set.ext fun ⟨x, y⟩ ↦ h (x := x) (y := y), fun h x y ↦ by rw [← mem_etaRel_iff, h]⟩

/-- Equivalences between monotonicity properties of `f : S → T` and inclusions with `etaRel σ f`.
-/
theorem lemma_pl1 (ρ : SetRel S S) (σ : SetRel T T) (f : S → T) :
    (IsIsotone ρ σ f ↔ ρ ⊆ etaRel σ f) ∧
      (IsReverseIsotone ρ σ f ↔ etaRel σ f ⊆ ρ) ∧
      (IsRelPreserving ρ σ f ↔ etaRel σ f = ρ) :=
  ⟨lemma_pl1_i ρ σ f, lemma_pl1_ii ρ σ f, lemma_pl1_iii ρ σ f⟩

end OrderedMorphisms

section QuotientRelations

variable {S : Type*}

/-- Existential quotient relation on `Quotient ε` induced by `ρ : SetRel S S`, relating two
equivalence classes when some pair of representatives is related by `ρ`. -/
@[expose]
def quotientRelExist (ε : Setoid S) (ρ : SetRel S S) :
    SetRel (Quotient ε) (Quotient ε) :=
  {(q₁, q₂) | ∃ a b, Quotient.mk ε a = q₁ ∧ Quotient.mk ε b = q₂ ∧ (a, b) ∈ ρ}

@[simp]
theorem mem_quotientRelExist_iff (ε : Setoid S) (ρ : SetRel S S) (q₁ q₂ : Quotient ε) :
    (q₁, q₂) ∈ quotientRelExist ε ρ ↔
      ∃ a b, Quotient.mk ε a = q₁ ∧ Quotient.mk ε b = q₂ ∧ (a, b) ∈ ρ :=
  Iff.rfl

theorem quotientRelExist_mk_iff (ε : Setoid S) (ρ : SetRel S S) (x y : S) :
    (Quotient.mk ε x, Quotient.mk ε y) ∈ quotientRelExist ε ρ ↔
      ∃ a b, ε x a ∧ ε y b ∧ (a, b) ∈ ρ := by
  simp only [mem_quotientRelExist_iff]
  constructor
  · rintro ⟨a, b, hax, hby, hab⟩
    exact ⟨a, b, ε.symm' (Quotient.exact hax), ε.symm' (Quotient.exact hby), hab⟩
  · rintro ⟨a, b, hxa, hyb, hab⟩
    exact ⟨a, b, Quotient.sound (ε.symm' hxa), Quotient.sound (ε.symm' hyb), hab⟩

/-- Invariance of a binary relation `ρ : SetRel S S` with respect to an equivalence `ε`. -/
@[expose]
def IsRelInvariant (ε : Setoid S) (ρ : SetRel S S) : Prop :=
  ∀ ⦃x x' y y' : S⦄, ε x x' → ε y y' → ((x, y) ∈ ρ ↔ (x', y') ∈ ρ)

@[simp, grind =]
theorem isRelInvariant_iff (ε : Setoid S) (ρ : SetRel S S) :
    IsRelInvariant ε ρ ↔ ∀ ⦃x x' y y' : S⦄, ε x x' → ε y y' → ((x, y) ∈ ρ ↔ (x', y') ∈ ρ) :=
  Iff.rfl

/-- Representative-independent quotient relation on `Quotient ε` when `ρ` is `ε`-invariant. -/
@[expose]
def quotientRelOfInv (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ) :
    SetRel (Quotient ε) (Quotient ε) :=
  {p | Quotient.lift₂ (s₁ := ε) (s₂ := ε) (fun x y ↦ (x, y) ∈ ρ)
    (fun _ _ _ _ hx hy ↦ propext (h hx hy)) p.1 p.2}

@[simp, grind =]
theorem mem_quotientRelOfInv_mk (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ)
    (x y : S) :
    (Quotient.mk ε x, Quotient.mk ε y) ∈ quotientRelOfInv ε ρ h ↔ (x, y) ∈ ρ :=
  Iff.rfl

/-- Under `IsRelInvariant ε ρ`, `quotientRelExist ε ρ` coincides with `quotientRelOfInv ε ρ h`. -/
theorem quotientRelExist_eq_of_inv (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ) :
    quotientRelExist ε ρ = quotientRelOfInv ε ρ h := by
  ext ⟨q₁, q₂⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  rw [quotientRelExist_mk_iff, mem_quotientRelOfInv_mk]
  exact ⟨fun ⟨a, b, hxa, hyb, hab⟩ ↦ (h (ε.symm' hxa) (ε.symm' hyb)).1 hab,
    fun hxy ↦ ⟨x, y, ε.refl' x, ε.refl' y, hxy⟩⟩

/-- Without invariance, `quotientRelExist` still preserves reflexivity. -/
theorem quotientRelExist_isRefl (ε : Setoid S) (ρ : SetRel S S) (hr : ρ.IsRefl) :
    (quotientRelExist ε ρ).IsRefl where
  refl q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, x, rfl, rfl, hr.refl x⟩

/-- Without invariance, `quotientRelExist` still preserves symmetry. -/
theorem quotientRelExist_isSymm (ε : Setoid S) (ρ : SetRel S S) (hs : ρ.IsSymm) :
    (quotientRelExist ε ρ).IsSymm where
  symm _ _ := by
    rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨b, a, hb, ha, hs.symm _ _ hab⟩

/-- Under `ε`-invariance, `quotientRelOfInv` preserves reflexivity. -/
theorem quotientRelOfInv_isRefl (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ)
    (hr : ρ.IsRefl) : (quotientRelOfInv ε ρ h).IsRefl where
  refl q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact hr.refl x

/-- Under `ε`-invariance, `quotientRelOfInv` preserves symmetry. -/
theorem quotientRelOfInv_isSymm (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ)
    (hs : ρ.IsSymm) : (quotientRelOfInv ε ρ h).IsSymm where
  symm q₁ q₂ hq := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact hs.symm _ _ hq

/-- Under `ε`-invariance, `quotientRelOfInv` preserves antisymmetry. -/
theorem quotientRelOfInv_antisymm (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ)
    (ha : Std.Antisymm (· ~[ρ] ·)) : Std.Antisymm (· ~[quotientRelOfInv ε ρ h] ·) where
  antisymm q₁ q₂ h₁₂ h₂₁ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact congrArg (Quotient.mk ε) (ha.antisymm _ _ h₁₂ h₂₁)

/-- Under `ε`-invariance, `quotientRelOfInv` preserves transitivity. -/
theorem quotientRelOfInv_isTrans (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ)
    (ht : ρ.IsTrans) : (quotientRelOfInv ε ρ h).IsTrans where
  trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q₃
    exact ht.trans _ _ _ h₁₂ h₂₃

/-- Under `ε`-invariance, `quotientRelOfInv` preserves preorders. -/
theorem quotientRelOfInv_isPreorder (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ)
    [IsPreorder S (· ~[ρ] ·)] : IsPreorder (Quotient ε) (· ~[quotientRelOfInv ε ρ h] ·) where
  refl := (quotientRelOfInv_isRefl ε ρ h inferInstance).refl
  trans := (quotientRelOfInv_isTrans ε ρ h inferInstance).trans

/-- Under `ε`-invariance, `quotientRelOfInv` preserves partial orders. -/
theorem quotientRelOfInv_isPartialOrder (ε : Setoid S) (ρ : SetRel S S)
    (h : IsRelInvariant ε ρ) [IsPartialOrder S (· ~[ρ] ·)] :
    IsPartialOrder (Quotient ε) (· ~[quotientRelOfInv ε ρ h] ·) where
  refl := (quotientRelOfInv_isRefl ε ρ h inferInstance).refl
  trans := (quotientRelOfInv_isTrans ε ρ h inferInstance).trans
  antisymm := (quotientRelOfInv_antisymm ε ρ h inferInstance).antisymm

/-- Repaired preservation of relational properties under quotients: when `ρ` is `ε`-invariant,
`quotientRelOfInv ε ρ h` preserves reflexivity, symmetry, antisymmetry, and transitivity. -/
theorem lemma_rel_structure_repaired (ε : Setoid S) (ρ : SetRel S S) (h : IsRelInvariant ε ρ) :
    (ρ.IsRefl → (quotientRelOfInv ε ρ h).IsRefl) ∧
      (ρ.IsSymm → (quotientRelOfInv ε ρ h).IsSymm) ∧
      (Std.Antisymm (· ~[ρ] ·) → Std.Antisymm (· ~[quotientRelOfInv ε ρ h] ·)) ∧
      (ρ.IsTrans → (quotientRelOfInv ε ρ h).IsTrans) :=
  ⟨quotientRelOfInv_isRefl ε ρ h, quotientRelOfInv_isSymm ε ρ h,
    quotientRelOfInv_antisymm ε ρ h, quotientRelOfInv_isTrans ε ρ h⟩

/-- The inverse relation `ρ.inv` preserves reflexivity, symmetry, antisymmetry, and
transitivity. -/
theorem lemma_msart_14 (ρ : SetRel S S) :
    (ρ.IsRefl → ρ.inv.IsRefl) ∧
      (ρ.IsSymm → ρ.inv.IsSymm) ∧
      (Std.Antisymm (· ~[ρ] ·) → Std.Antisymm (· ~[ρ.inv] ·)) ∧
      (ρ.IsTrans → ρ.inv.IsTrans) :=
  ⟨fun hr ↦ ⟨fun x ↦ hr.refl x⟩,
    fun hs ↦ ⟨fun _ _ h ↦ hs.symm _ _ h⟩,
    fun ha ↦ ⟨fun _ _ h₁ h₂ ↦ ha.antisymm _ _ h₂ h₁⟩,
    fun ht ↦ ⟨fun _ _ _ h₁ h₂ ↦ ht.trans _ _ _ h₂ h₁⟩⟩

/-- The inverse of a preorder is a preorder. -/
theorem inv_isPreorder (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    IsPreorder S (· ~[ρ.inv] ·) where
  refl := ((lemma_msart_14 ρ).1 inferInstance).refl
  trans := ((lemma_msart_14 ρ).2.2.2 inferInstance).trans

/-- The inverse of a partial order is a partial order. -/
theorem inv_isPartialOrder (ρ : SetRel S S) [IsPartialOrder S (· ~[ρ] ·)] :
    IsPartialOrder S (· ~[ρ.inv] ·) where
  refl := ((lemma_msart_14 ρ).1 inferInstance).refl
  trans := ((lemma_msart_14 ρ).2.2.2 inferInstance).trans
  antisymm := ((lemma_msart_14 ρ).2.2.1 inferInstance).antisymm

end QuotientRelations

section BirkhoffLemma

variable {S : Type*}

/-- The Birkhoff equivalence `ε_ρ = ρ ∩ ρ.inv` associated with a quasiorder `ρ`, given by
`AntisymmRel.setoid S (· ~[ρ] ·)`. -/
@[expose, instance_reducible]
def birkhoffSetoid (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] : Setoid S :=
  AntisymmRel.setoid S (· ~[ρ] ·)

theorem birkhoffSetoid_r_iff (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] {x y : S} :
    birkhoffSetoid ρ x y ↔ (x, y) ∈ ρ ∩ ρ.inv :=
  Iff.rfl

theorem birkhoffSetoid_apply (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] {x y : S} :
    birkhoffSetoid ρ x y ↔ (x, y) ∈ ρ ∧ (y, x) ∈ ρ :=
  Iff.rfl

/-- Any quasiorder `ρ` is invariant under its Birkhoff equivalence `birkhoffSetoid ρ`. -/
theorem isRelInvariant_birkhoffSetoid (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    IsRelInvariant (birkhoffSetoid ρ) ρ := by
  intro x x' y y' hx hy
  constructor
  · intro hxy
    exact trans_of (· ~[ρ] ·) hx.2 (trans_of (· ~[ρ] ·) hxy hy.1)
  · intro hx'y'
    exact trans_of (· ~[ρ] ·) hx.1 (trans_of (· ~[ρ] ·) hx'y' hy.2)

/-- The canonical quotient order relation `Θ̂_ρ = ρ / ε_ρ` induced by a quasiorder `ρ` on
`Antisymmetrization S (· ~[ρ] ·)`. -/
@[expose]
def birkhoffOrderRel (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    SetRel (Antisymmetrization S (· ~[ρ] ·)) (Antisymmetrization S (· ~[ρ] ·)) :=
  quotientRelOfInv (birkhoffSetoid ρ) ρ (isRelInvariant_birkhoffSetoid ρ)

@[simp, grind =]
theorem mem_birkhoffOrderRel_mk (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] (x y : S) :
    (toAntisymmetrization (· ~[ρ] ·) x, toAntisymmetrization (· ~[ρ] ·) y) ∈
      birkhoffOrderRel ρ ↔ (x, y) ∈ ρ :=
  Iff.rfl

/-- `birkhoffOrderRel ρ` coincides with `quotientRelOfInv` for `birkhoffSetoid ρ`. -/
theorem birkhoffOrderRel_eq_quotientRelOfInv (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    birkhoffOrderRel ρ =
      quotientRelOfInv (birkhoffSetoid ρ) ρ (isRelInvariant_birkhoffSetoid ρ) :=
  rfl

/-- `birkhoffOrderRel ρ` coincides with `quotientRelExist` for `birkhoffSetoid ρ`. -/
theorem birkhoffOrderRel_eq_quotientRelExist (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    birkhoffOrderRel ρ = quotientRelExist (birkhoffSetoid ρ) ρ :=
  (quotientRelExist_eq_of_inv (birkhoffSetoid ρ) ρ (isRelInvariant_birkhoffSetoid ρ)).symm

/-- The Birkhoff equivalence `birkhoffSetoid ρ` is contained in `ρ`. -/
theorem birkhoffSetoid_subset (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    ∀ ⦃x y : S⦄, birkhoffSetoid ρ x y → (x, y) ∈ ρ :=
  fun _ _ h ↦ h.1

/-- `birkhoffSetoid ρ` is the greatest equivalence on `S` contained in `ρ`. -/
theorem birkhoffSetoid_greatest (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] (ε : Setoid S)
    (h : ∀ ⦃x y : S⦄, ε x y → (x, y) ∈ ρ) : ε ≤ birkhoffSetoid ρ :=
  fun _ _ hxy ↦ ⟨h hxy, h (ε.symm' hxy)⟩

/-- `birkhoffOrderRel ρ` is a partial order on `Antisymmetrization S (· ~[ρ] ·)`. -/
theorem birkhoffOrderRel_isPartialOrder (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    IsPartialOrder (Antisymmetrization S (· ~[ρ] ·)) (· ~[birkhoffOrderRel ρ] ·) where
  refl q := by
    induction q using Antisymmetrization.induction_on with
    | _ x => exact refl_of (· ~[ρ] ·) x
  trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    induction q₁ using Antisymmetrization.induction_on with
    | _ x =>
      induction q₂ using Antisymmetrization.induction_on with
      | _ y =>
        induction q₃ using Antisymmetrization.induction_on with
        | _ z => exact trans_of (· ~[ρ] ·) h₁₂ h₂₃
  antisymm q₁ q₂ h₁₂ h₂₁ := by
    induction q₁ using Antisymmetrization.induction_on with
    | _ x =>
      induction q₂ using Antisymmetrization.induction_on with
      | _ y => exact (toAntisymmetrization_eq (· ~[ρ] ·) x y).2 ⟨h₁₂, h₂₁⟩

/-- Scoped partial order instance for `birkhoffOrderRel ρ`. -/
scoped instance instIsPartialOrderBirkhoffOrderRel (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    IsPartialOrder (Antisymmetrization S (· ~[ρ] ·)) (· ~[birkhoffOrderRel ρ] ·) :=
  birkhoffOrderRel_isPartialOrder ρ

/-- The canonical projection `toAntisymmetrization` onto the Birkhoff quotient is surjective. -/
theorem toAntisymmetrization_surjective (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    Function.Surjective (toAntisymmetrization (· ~[ρ] ·)) :=
  Quotient.mk_surjective

/-- The canonical projection `toAntisymmetrization` is relation preserving (isotone and reverse
isotone) from `(S, ρ)` to `(Antisymmetrization S (· ~[ρ] ·), birkhoffOrderRel ρ)`. -/
theorem toAntisymmetrization_isRelPreserving (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    IsRelPreserving ρ (birkhoffOrderRel ρ) (toAntisymmetrization (· ~[ρ] ·)) :=
  fun _ _ ↦ Iff.rfl

/-- Birkhoff's lemma for a quasiordered set `(S, ρ)`:
`(i)` `birkhoffSetoid ρ` is the greatest equivalence contained in `ρ`,
`(ii)` `birkhoffOrderRel ρ` is a partial order on `Antisymmetrization S (· ~[ρ] ·)`, and
`(iii)` `toAntisymmetrization (· ~[ρ] ·)` is surjective, isotone, and reverse isotone. -/
theorem lemma_msart_bl (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    (∀ ⦃x y : S⦄, birkhoffSetoid ρ x y → (x, y) ∈ ρ) ∧
      (∀ ε : Setoid S, (∀ ⦃x y : S⦄, ε x y → (x, y) ∈ ρ) → ε ≤ birkhoffSetoid ρ) ∧
      IsPartialOrder (Antisymmetrization S (· ~[ρ] ·)) (· ~[birkhoffOrderRel ρ] ·) ∧
      Function.Surjective (toAntisymmetrization (· ~[ρ] ·)) ∧
      IsIsotone ρ (birkhoffOrderRel ρ) (toAntisymmetrization (· ~[ρ] ·)) ∧
      IsReverseIsotone ρ (birkhoffOrderRel ρ) (toAntisymmetrization (· ~[ρ] ·)) :=
  ⟨birkhoffSetoid_subset ρ, birkhoffSetoid_greatest ρ, birkhoffOrderRel_isPartialOrder ρ,
    toAntisymmetrization_surjective ρ, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- A quasiorder `ρ` on `S` is a partial order if and only if `ρ ∩ ρ.inv = SetRel.id`. -/
theorem isPartialOrder_iff_inter_inv_eq_id (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    IsPartialOrder S (· ~[ρ] ·) ↔ ρ ∩ ρ.inv = SetRel.id := by
  constructor
  · intro hpo
    refine Set.Subset.antisymm ?_ ?_
    · exact (isAntisymm_iff_inter_inv_subset_id ρ).1 hpo.toAntisymm
    · rintro ⟨x, y⟩ hxy
      obtain rfl : x = y := hxy
      exact ⟨refl_of (· ~[ρ] ·) x, refl_of (· ~[ρ] ·) x⟩
  · intro heq
    have ha : Std.Antisymm (· ~[ρ] ·) :=
      (isAntisymm_iff_inter_inv_subset_id ρ).2 heq.subset
    exact { toIsPreorder := inferInstance, antisymm := ha.antisymm }

/-- Four equivalent characterizations of relatedness in a quasiordered set `(S, ρ)` and its
Birkhoff quotient `(Antisymmetrization S (· ~[ρ] ·), birkhoffOrderRel ρ)`. -/
theorem lemma_msart_15 (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] (x y : S) :
    List.TFAE
      [ (x, y) ∈ ρ,
        (toAntisymmetrization (· ~[ρ] ·) x, toAntisymmetrization (· ~[ρ] ·) y) ∈
          birkhoffOrderRel ρ,
        ∃ a b, birkhoffSetoid ρ x a ∧ birkhoffSetoid ρ y b ∧ (a, b) ∈ ρ,
        ∀ a b, birkhoffSetoid ρ x a → birkhoffSetoid ρ y b → (a, b) ∈ ρ ] := by
  apply List.tfae_of_forall (b := (x, y) ∈ ρ)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · constructor
    · rintro ⟨a, b, hxa, hyb, hab⟩
      exact trans_of (· ~[ρ] ·) hxa.1 (trans_of (· ~[ρ] ·) hab hyb.2)
    · intro hxy
      exact ⟨x, y, (birkhoffSetoid ρ).refl' x, (birkhoffSetoid ρ).refl' y, hxy⟩
  · constructor
    · intro h
      exact h x y ((birkhoffSetoid ρ).refl' x) ((birkhoffSetoid ρ).refl' y)
    · intro hxy a b hxa hyb
      exact trans_of (· ~[ρ] ·) hxa.2 (trans_of (· ~[ρ] ·) hxy hyb.1)

end BirkhoffLemma

section OrderedIsomorphismTheorems

variable {S T : Type*}

/-- Restriction of a binary relation `σ : SetRel T T` to a subset `s : Set T` on both
coordinates. -/
@[expose]
def restrictRel (σ : SetRel T T) (s : Set T) : SetRel s s :=
  Prod.map Subtype.val Subtype.val ⁻¹' σ

theorem restrictRel_def (σ : SetRel T T) (s : Set T) :
    restrictRel σ s = Prod.map Subtype.val Subtype.val ⁻¹' σ :=
  rfl

@[simp, grind =]
theorem mem_restrictRel_iff {σ : SetRel T T} {s : Set T} {x y : s} :
    (x, y) ∈ restrictRel σ s ↔ (x.1, y.1) ∈ σ :=
  Iff.rfl

/-- `restrictRel σ s` equals `etaRel σ Subtype.val`. -/
theorem restrictRel_eq_etaRel (σ : SetRel T T) (s : Set T) :
    restrictRel σ s = etaRel σ (Subtype.val : s → T) :=
  rfl

/-- `restrictRel σ s` expressed via `SetRel.restrictDomain` on both coordinates. -/
theorem restrictRel_eq_restrictDomain (σ : SetRel T T) (s : Set T) :
    restrictRel σ s = ((σ.restrictDomain s).inv.restrictDomain s).inv :=
  rfl

/-- Restriction of a partial order `σ` to a subset `s : Set T` is a partial order. -/
theorem restrictRel_isPartialOrder (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)] (s : Set T) :
    IsPartialOrder s (· ~[restrictRel σ s] ·) where
  refl x := refl_of (· ~[σ] ·) x.1
  trans _ _ _ := trans_of (· ~[σ] ·)
  antisymm _ _ hxy hyx := Subtype.ext (antisymm_of (· ~[σ] ·) hxy hyx)

/-- Scoped partial order instance for `restrictRel σ s`. -/
scoped instance instIsPartialOrderRestrictRel (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)]
    (s : Set T) : IsPartialOrder s (· ~[restrictRel σ s] ·) :=
  restrictRel_isPartialOrder σ s

/-- First isomorphism theorem for ordered sets, part (i): for a preorder `σ` on `T` and any map
`f : S → T`, `etaRel σ f` is a quasiorder (preorder) on `S`. -/
theorem thm_d_msart_11_i (σ : SetRel T T) [IsPreorder T (· ~[σ] ·)] (f : S → T) :
    IsPreorder S (· ~[etaRel σ f] ·) where
  refl x := refl_of (· ~[σ] ·) (f x)
  trans _ _ _ := trans_of (· ~[σ] ·)

/-- Scoped preorder instance for `etaRel σ f`. -/
scoped instance instIsPreorderEtaRel (σ : SetRel T T) (f : S → T) [IsPreorder T (· ~[σ] ·)] :
    IsPreorder S (· ~[etaRel σ f] ·) :=
  thm_d_msart_11_i σ f

/-- First isomorphism theorem for ordered sets, part (ii): when `(T, σ)` is a partial order,
`Setoid.ker f` coincides with the Birkhoff equivalence `birkhoffSetoid (etaRel σ f)`. -/
theorem thm_d_msart_11_ii (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)] (f : S → T) :
    Setoid.ker f = birkhoffSetoid (etaRel σ f) := by
  ext x y
  constructor
  · intro hxy
    change f x = f y at hxy
    rw [birkhoffSetoid_r_iff]
    exact ⟨by rw [mem_etaRel_iff, hxy]; exact refl_of (· ~[σ] ·) (f y),
      by rw [SetRel.mem_inv, mem_etaRel_iff, hxy]; exact refl_of (· ~[σ] ·) (f y)⟩
  · intro hxy
    rw [birkhoffSetoid_r_iff] at hxy
    exact antisymm_of (· ~[σ] ·) hxy.1 hxy.2

/-- `etaRel σ f` is invariant with respect to `Setoid.ker f`. -/
theorem isRelInvariant_ker_etaRel (σ : SetRel T T) (f : S → T) :
    IsRelInvariant (Setoid.ker f) (etaRel σ f) := by
  intro x x' y y' hx hy
  change f x = f x' at hx
  change f y = f y' at hy
  simp only [mem_etaRel_iff, hx, hy]

/-- The quotient relation `Θ_f = η_f / ker f` induced on `Quotient (Setoid.ker f)`. -/
@[expose]
def kerOrderRel (σ : SetRel T T) (f : S → T) :
    SetRel (Quotient (Setoid.ker f)) (Quotient (Setoid.ker f)) :=
  quotientRelOfInv (Setoid.ker f) (etaRel σ f) (isRelInvariant_ker_etaRel σ f)

@[simp, grind =]
theorem mem_kerOrderRel_mk (σ : SetRel T T) (f : S → T) (x y : S) :
    (Quotient.mk (Setoid.ker f) x, Quotient.mk (Setoid.ker f) y) ∈ kerOrderRel σ f ↔
      (f x, f y) ∈ σ :=
  Iff.rfl

/-- `kerOrderRel σ f` is a partial order on `Quotient (Setoid.ker f)` whenever `σ` is a partial
order on `T`. -/
theorem kerOrderRel_isPartialOrder (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)] (f : S → T) :
    IsPartialOrder (Quotient (Setoid.ker f)) (· ~[kerOrderRel σ f] ·) where
  refl q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact refl_of (· ~[σ] ·) (f x)
  trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q₃
    exact trans_of (· ~[σ] ·) h₁₂ h₂₃
  antisymm q₁ q₂ h₁₂ h₂₁ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (antisymm_of (· ~[σ] ·) h₁₂ h₂₁)

/-- Scoped partial order instance for `kerOrderRel σ f`. -/
scoped instance instIsPartialOrderKerOrderRel (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)]
    (f : S → T) : IsPartialOrder (Quotient (Setoid.ker f)) (· ~[kerOrderRel σ f] ·) :=
  kerOrderRel_isPartialOrder σ f

/-- Canonical order bijection identifying `(Quotient (Setoid.ker f), kerOrderRel σ f)` with
`(Antisymmetrization S (· ~[etaRel σ f] ·), birkhoffOrderRel (etaRel σ f))`. -/
@[expose]
def kerOrderBijectionBirkhoff (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)] (f : S → T) :
    OrderBijection (kerOrderRel σ f) (birkhoffOrderRel (etaRel σ f)) where
  toEquiv := Quotient.congrRight (Setoid.ext_iff.1 (thm_d_msart_11_ii σ f))
  map_rel_iff' {a b} := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    rfl

@[simp]
theorem kerOrderBijectionBirkhoff_apply_mk (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)]
    (f : S → T) (x : S) :
    kerOrderBijectionBirkhoff σ f (Quotient.mk (Setoid.ker f) x) =
      toAntisymmetrization (· ~[etaRel σ f] ·) x :=
  rfl

/-- `Setoid.kerLift f` as a relation embedding from `(Quotient (Setoid.ker f), kerOrderRel σ f)`
into `(T, σ)`. -/
@[expose]
def kerLiftRelEmbedding (σ : SetRel T T) (f : S → T) :
    (· ~[kerOrderRel σ f] ·) ↪r (· ~[σ] ·) where
  toFun := Setoid.kerLift f
  inj' := Setoid.kerLift_injective f
  map_rel_iff' {a b} := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    rfl

@[simp]
theorem coe_kerLiftRelEmbedding (σ : SetRel T T) (f : S → T) :
    (kerLiftRelEmbedding σ f : Quotient (Setoid.ker f) → T) = Setoid.kerLift f :=
  rfl

/-- First isomorphism theorem for ordered sets, part (iii): `kerOrderRel σ f` and
`birkhoffOrderRel (etaRel σ f)` are partial orders, and `Setoid.kerLift f` is the unique isotone
injective map `φ : Quotient (Setoid.ker f) → T` with `φ ∘ Quotient.mk (Setoid.ker f) = f`
(and is reverse isotone). -/
theorem thm_d_msart_11_iii (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)] (f : S → T) :
    IsPartialOrder (Quotient (Setoid.ker f)) (· ~[kerOrderRel σ f] ·) ∧
      IsPartialOrder (Antisymmetrization S (· ~[etaRel σ f] ·))
        (· ~[birkhoffOrderRel (etaRel σ f)] ·) ∧
      Function.Injective (Setoid.kerLift f) ∧
      IsIsotone (kerOrderRel σ f) σ (Setoid.kerLift f) ∧
      IsReverseIsotone (kerOrderRel σ f) σ (Setoid.kerLift f) ∧
      Setoid.kerLift f ∘ Quotient.mk (Setoid.ker f) = f ∧
      ∀ φ : Quotient (Setoid.ker f) → T,
        IsIsotone (kerOrderRel σ f) σ φ →
          φ ∘ Quotient.mk (Setoid.ker f) = f → φ = Setoid.kerLift f := by
  refine ⟨kerOrderRel_isPartialOrder σ f, birkhoffOrderRel_isPartialOrder (etaRel σ f),
    Setoid.kerLift_injective f, ?_, ?_, rfl, fun φ _ hφ ↦ (thm_msart_11_i f).2.2 φ hφ⟩
  · intro q₁ q₂ hq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact hq
  · intro q₁ q₂ hq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact hq

/-- First isomorphism theorem for ordered sets, part (iii) range isomorphism on the Birkhoff
quotient: `(Antisymmetrization S (· ~[etaRel σ f] ·), birkhoffOrderRel (etaRel σ f))` is order
bijective to `(Set.range f, restrictRel σ (Set.range f))`. -/
@[expose]
noncomputable def dMsart11RangeOrderBijection (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)]
    (f : S → T) :
    OrderBijection (birkhoffOrderRel (etaRel σ f)) (restrictRel σ (Set.range f)) where
  toEquiv := (kerOrderBijectionBirkhoff σ f).symm.toEquiv.trans (Setoid.quotientKerEquivRange f)
  map_rel_iff' {a b} := by
    induction a using Antisymmetrization.induction_on with
    | _ x =>
      induction b using Antisymmetrization.induction_on with
      | _ y => rfl

@[simp]
theorem thm_d_msart_11_iii_range_apply_mk (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)]
    (f : S → T) (x : S) :
    (dMsart11RangeOrderBijection σ f (toAntisymmetrization (· ~[etaRel σ f] ·) x)).1 = f x :=
  rfl

/-- Range order bijection on `Quotient (Setoid.ker f)` for `kerOrderRel σ f`. -/
@[expose]
noncomputable def dMsart11RangeKerOrderBijection (σ : SetRel T T) (f : S → T) :
    OrderBijection (kerOrderRel σ f) (restrictRel σ (Set.range f)) :=
  orderBijectionOfBijective (Setoid.quotientKerEquivRange f)
    (Setoid.quotientKerEquivRange f).bijective
    (fun a b h ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact h)
    (fun a b h ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact h)

@[simp]
theorem thm_d_msart_11_iii_range_ker_apply_mk (σ : SetRel T T) (f : S → T) (x : S) :
    (dMsart11RangeKerOrderBijection σ f (Quotient.mk (Setoid.ker f) x)).1 = f x :=
  rfl

/-- First isomorphism theorem for ordered sets, part (iv): when `f : S → T` is surjective,
`(Antisymmetrization S (· ~[etaRel σ f] ·), birkhoffOrderRel (etaRel σ f))` is order bijective
to `(T, σ)`. -/
@[expose]
noncomputable def dMsart11OrderBijection (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)]
    (f : S → T) (hf : Function.Surjective f) :
    OrderBijection (birkhoffOrderRel (etaRel σ f)) σ where
  toEquiv :=
    (kerOrderBijectionBirkhoff σ f).symm.toEquiv.trans (Setoid.quotientKerEquivOfSurjective f hf)
  map_rel_iff' {a b} := by
    induction a using Antisymmetrization.induction_on with
    | _ x =>
      induction b using Antisymmetrization.induction_on with
      | _ y => rfl

@[simp]
theorem thm_d_msart_11_iv_apply_mk (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)]
    (f : S → T) (hf : Function.Surjective f) (x : S) :
    dMsart11OrderBijection σ f hf (toAntisymmetrization (· ~[etaRel σ f] ·) x) = f x :=
  rfl

/-- Surjective order bijection on `Quotient (Setoid.ker f)` for `kerOrderRel σ f`. -/
@[expose]
noncomputable def dMsart11KerOrderBijection (σ : SetRel T T) (f : S → T)
    (hf : Function.Surjective f) :
    OrderBijection (kerOrderRel σ f) σ :=
  orderBijectionOfBijective (Setoid.kerLift f) (thm_msart_11_ii_bijective hf)
    (fun a b h ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact h)
    (fun a b h ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact h)

@[simp]
theorem thm_d_msart_11_iv_ker_apply_mk (σ : SetRel T T) (f : S → T)
    (hf : Function.Surjective f) (x : S) :
    dMsart11KerOrderBijection σ f hf (Quotient.mk (Setoid.ker f) x) = f x :=
  rfl

/-- First isomorphism theorem for ordered sets (`d-msart-11`), combining parts `(i)`, `(ii)`,
`(iii)`, and `(iv)`: for a partial order `σ` on `T` and `f : S → T`,
`(i)` `etaRel σ f` is a quasiorder on `S`,
`(ii)` `Setoid.ker f = birkhoffSetoid (etaRel σ f)`,
`(iii)` `kerOrderRel σ f` and `birkhoffOrderRel (etaRel σ f)` are partial orders,
`Setoid.kerLift f` is the unique isotone injective factorization of `f` through
`Quotient (Setoid.ker f)`, and
`(Antisymmetrization S (· ~[etaRel σ f] ·), birkhoffOrderRel (etaRel σ f))` is order bijective to
`(Set.range f, restrictRel σ (Set.range f))`, and
`(iv)` if `f` is surjective,
`(Antisymmetrization S (· ~[etaRel σ f] ·), birkhoffOrderRel (etaRel σ f))` is order bijective to
`(T, σ)`. -/
theorem thm_d_msart_11 (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)] (f : S → T) :
    IsPreorder S (· ~[etaRel σ f] ·) ∧
      Setoid.ker f = birkhoffSetoid (etaRel σ f) ∧
      IsPartialOrder (Quotient (Setoid.ker f)) (· ~[kerOrderRel σ f] ·) ∧
      IsPartialOrder (Antisymmetrization S (· ~[etaRel σ f] ·))
        (· ~[birkhoffOrderRel (etaRel σ f)] ·) ∧
      Function.Injective (Setoid.kerLift f) ∧
      IsIsotone (kerOrderRel σ f) σ (Setoid.kerLift f) ∧
      IsReverseIsotone (kerOrderRel σ f) σ (Setoid.kerLift f) ∧
      Setoid.kerLift f ∘ Quotient.mk (Setoid.ker f) = f ∧
      (∀ φ : Quotient (Setoid.ker f) → T,
        IsIsotone (kerOrderRel σ f) σ φ →
          φ ∘ Quotient.mk (Setoid.ker f) = f → φ = Setoid.kerLift f) ∧
      Nonempty (OrderBijection (birkhoffOrderRel (etaRel σ f)) (restrictRel σ (Set.range f))) ∧
      (Function.Surjective f →
        Nonempty (OrderBijection (birkhoffOrderRel (etaRel σ f)) σ)) :=
  ⟨thm_d_msart_11_i σ f, thm_d_msart_11_ii σ f,
    (thm_d_msart_11_iii σ f).1, (thm_d_msart_11_iii σ f).2.1,
    (thm_d_msart_11_iii σ f).2.2.1, (thm_d_msart_11_iii σ f).2.2.2.1,
    (thm_d_msart_11_iii σ f).2.2.2.2.1, (thm_d_msart_11_iii σ f).2.2.2.2.2.1,
    (thm_d_msart_11_iii σ f).2.2.2.2.2.2,
    ⟨dMsart11RangeOrderBijection σ f⟩,
    fun hf ↦ ⟨dMsart11OrderBijection σ f hf⟩⟩

/-- Second isomorphism theorem for ordered sets, part (i): if `(S, ρ)` is a quasiorder, `σ` is
antisymmetric on `T`, and `ρ ⊆ etaRel σ f`, then `birkhoffSetoid ρ ≤ Setoid.ker f`. -/
theorem thm_d_msart_112_i (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f) :
    birkhoffSetoid ρ ≤ Setoid.ker f :=
  fun _ _ hxy ↦ antisymm_of (· ~[σ] ·) (h hxy.1) (h hxy.2)

/-- The canonical lifted map `Antisymmetrization S (· ~[ρ] ·) → T` induced by `f : S → T` when
`ρ ⊆ etaRel σ f` and `σ` is antisymmetric. -/
@[expose]
def dMsart112Lift (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f) :
    Antisymmetrization S (· ~[ρ] ·) → T :=
  Quotient.lift (s := birkhoffSetoid ρ) f (fun _ _ hab ↦ thm_d_msart_112_i ρ σ f h hab)

theorem thm_d_msart_112_lift_def (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f) :
    dMsart112Lift ρ σ f h =
      Quotient.lift (s := birkhoffSetoid ρ) f (fun _ _ hab ↦ thm_d_msart_112_i ρ σ f h hab) :=
  rfl

@[simp]
theorem thm_d_msart_112_lift_apply_mk (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f) (x : S) :
    dMsart112Lift ρ σ f h (toAntisymmetrization (· ~[ρ] ·) x) = f x :=
  rfl

/-- `dMsart112Lift` is isotone from `(Antisymmetrization S (· ~[ρ] ·), birkhoffOrderRel ρ)`
to `(T, σ)`. -/
theorem thm_d_msart_112_isotone (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f) :
    IsIsotone (birkhoffOrderRel ρ) σ (dMsart112Lift ρ σ f h) := by
  intro q₁ q₂ hq
  induction q₁ using Antisymmetrization.induction_on with
  | _ x =>
    induction q₂ using Antisymmetrization.induction_on with
    | _ y => exact h hq

/-- Uniqueness of the factorization `ψ ∘ toAntisymmetrization (· ~[ρ] ·) = f`. -/
theorem thm_d_msart_112_unique (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f)
    (ψ : Antisymmetrization S (· ~[ρ] ·) → T)
    (hψ : ψ ∘ toAntisymmetrization (· ~[ρ] ·) = f) :
    ψ = dMsart112Lift ρ σ f h := by
  funext q
  induction q using Antisymmetrization.induction_on with
  | _ x => exact congr_fun hψ x

/-- Exact injectivity criterion for `dMsart112Lift`: it is injective if and only if
`Setoid.ker f ≤ birkhoffSetoid ρ`. -/
theorem thm_d_msart_112_injective_iff (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f) :
    Function.Injective (dMsart112Lift ρ σ f h) ↔ Setoid.ker f ≤ birkhoffSetoid ρ := by
  have hle : birkhoffSetoid ρ ≤ Setoid.ker f := thm_d_msart_112_i ρ σ f h
  rw [thm_d_msart_112_lift_def]
  change Function.Injective (Quotient.lift f hle) ↔ Setoid.ker f ≤ birkhoffSetoid ρ
  rw [Setoid.lift_injective_iff_ker_eq_of_le hle]
  exact ⟨fun heq ↦ heq ▸ le_rfl, fun hker ↦ le_antisymm hker hle⟩

/-- Repaired second isomorphism theorem for ordered sets: given a quasiordered set `(S, ρ)`,
an ordered set `(T, σ)`, and `f : S → T` with `ρ ⊆ etaRel σ f`, we have
`birkhoffSetoid ρ ≤ Setoid.ker f`, and `dMsart112Lift ρ σ f h` is the unique isotone map
`(Antisymmetrization S (· ~[ρ] ·), birkhoffOrderRel ρ) → (T, σ)` factoring `f` through
`toAntisymmetrization (· ~[ρ] ·)`; moreover, it is injective if and only if
`Setoid.ker f ≤ birkhoffSetoid ρ`. -/
theorem thm_d_msart_112_repaired (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (σ : SetRel T T) [IsPartialOrder T (· ~[σ] ·)] (f : S → T) (h : ρ ⊆ etaRel σ f) :
    birkhoffSetoid ρ ≤ Setoid.ker f ∧
      IsIsotone (birkhoffOrderRel ρ) σ (dMsart112Lift ρ σ f h) ∧
      dMsart112Lift ρ σ f h ∘ toAntisymmetrization (· ~[ρ] ·) = f ∧
      (∀ ψ : Antisymmetrization S (· ~[ρ] ·) → T,
        IsIsotone (birkhoffOrderRel ρ) σ ψ →
          ψ ∘ toAntisymmetrization (· ~[ρ] ·) = f →
            ψ = dMsart112Lift ρ σ f h) ∧
      (Function.Injective (dMsart112Lift ρ σ f h) ↔
        Setoid.ker f ≤ birkhoffSetoid ρ) :=
  ⟨thm_d_msart_112_i ρ σ f h, thm_d_msart_112_isotone ρ σ f h, rfl,
    fun ψ _ hψ ↦ thm_d_msart_112_unique ρ σ f h ψ hψ,
    thm_d_msart_112_injective_iff ρ σ f h⟩

end OrderedIsomorphismTheorems

end Papers.arxiv_2304_07290
