module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-E. Porst, "The history of the General
   Adjoint Functor Theorem", arXiv:2310.19528, https://arxiv.org/abs/2310.19528. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19528.UniversalMappings
public import Mathlib.Algebra.Category.Grp.Adjunctions

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Free Groups and the Paradigmatic Samuel Structure of Groups

Formalization of the free-group universal-mapping example in Section 1.1, the paradigmatic
Axiom `S₃` example `T_Grp` in Section 2.1, and the group example in the Appendix of Hans-E. Porst,
*The history of the General Adjoint Functor Theorem* (`arXiv:2310.19528`), together with
intended-domain instantiations of Proposition 1 (`prop_one_tSet` and `prop_one_concrete`) on the
concrete forgetful functor from groups to sets.

## Main declarations

- `Papers.arxiv_2310_19528.setStructureKind`: the Samuel structure kind of bare sets.
- `Papers.arxiv_2310_19528.grpStructureKind`: the Samuel structure kind `T_Grp` of groups and
  group homomorphisms.
- `Papers.arxiv_2310_19528.isTClosed_grpStructureKind_iff`,
  `Papers.arxiv_2310_19528.closure_grpStructureKind`: `T`-closed subsets are subgroups and
  `T`-closure coincides with `Subgroup.closure`.
- `Papers.arxiv_2310_19528.card_subgroup_closure_le_words`,
  `Papers.arxiv_2310_19528.card_subgroup_closure_le_max_aleph0`,
  `Papers.arxiv_2310_19528.grpWordKappa`,
  `Papers.arxiv_2310_19528.hasSizeBound_grpStructureKind`: word-union cardinality bound verifying
  Samuel's Axiom `S₃` for `T_Grp`, together with Kakutani's `max (#X) ℵ₀` bound.
- `Papers.arxiv_2310_19528.freeGroup_isUniversal`,
  `Papers.arxiv_2310_19528.grpForgetToSetFunctor`,
  `Papers.arxiv_2310_19528.grp_universal_via_prop_one_tSet`,
  `Papers.arxiv_2310_19528.grp_universal_via_prop_one_concrete`: universal property of
  `FreeGroup` and direct applications of Proposition 1 yielding a universal arrow isomorphic to
  `FreeGroup X`.

## Source correspondence

Anchored to `main.tex`:
- Section 1.1, Free groups (lines 247–249): `freeGroup_isUniversal`.
- Section 2.1, `T_Grp` (line 328) & Appendix Example (`Grp`, line 545): `grpStructureKind`,
  `isTClosed_grpStructureKind_iff`, `closure_grpStructureKind`, `card_subgroup_closure_le_words`,
  `grpWordKappa`, `hasSizeBound_grpStructureKind`, `grp_universal_via_prop_one_tSet`,
  `grp_universal_via_prop_one_concrete`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2310_19528

open CategoryTheory Limits
open scoped Cardinal

universe u

section SetStructureKind

/-- The trivial Bourbaki/Samuel `StructureKind` of bare sets and all functions. -/
def setStructureKind : StructureKind.{u} where
  Struct _ := PUnit
  Hom _ _ := Set.univ
  Iso _ _ := { f | Function.Bijective f }
  iso_bijective hf := hf
  id_mem_iso _ := Function.bijective_id
  iso_subset_hom _ := Set.mem_univ _
  comp_mem_hom _ _ := Set.mem_univ _
  mem_iso_iff e := ⟨fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩, fun _ ↦ e.bijective⟩

/-- `setStructureKind` is transportable. -/
instance instIsTransportableSetStructureKind : IsTransportable setStructureKind.{u} where
  exists_transport _ e := ⟨PUnit.unit, e.bijective⟩

/-- Every subset of a set in `TSet setStructureKind` is `T`-closed. -/
lemma isTClosed_setStructureKind (Y : TSet setStructureKind.{u}) (Z : Set Y.carrier) :
    IsTClosed Y Z :=
  ⟨PUnit.unit, Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _⟩

/-- `setStructureKind` satisfies Samuel's axioms `S₁`, `S₂`, `P₁`, `P₂`. -/
instance instIsSamuelStructureSetStructureKind : IsSamuelStructure setStructureKind.{u} where
  eq_isTClosed _ := isTClosed_setStructureKind _ _
  iInter_isTClosed _ _ _ := isTClosed_setStructureKind _ _
  exists_product _ := ⟨PUnit.unit, fun _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩

/-- `forget (TSet setStructureKind.{u})` reflects isomorphisms. -/
instance instReflectsIsomorphismsSetStructureKind :
    (forget (TSet setStructureKind.{u})).ReflectsIsomorphisms where
  reflects f hf :=
    (TSet.isIso_iff_mem_iso f).2 ((isIso_iff_bijective _).1 hf)

/-- `forget (TSet setStructureKind.{u})` creates all `u`-small limits. -/
noncomputable instance instCreatesLimitsOfSizeSetStructureKind :
    CreatesLimitsOfSize.{u, u} (forget (TSet setStructureKind.{u})) :=
  TSet.createsLimitsOfSizeOfReflectsIsomorphisms

end SetStructureKind

section GroupsAndFreeGroups

/-- The Bourbaki/Samuel `StructureKind` of groups and group homomorphisms (`T_Grp`). -/
def grpStructureKind : StructureKind.{u} where
  Struct Y := Group Y
  Hom τ₁ τ₂ := { f | ∀ x y, f (τ₁.mul x y) = τ₂.mul (f x) (f y) }
  Iso τ₁ τ₂ := { f | Function.Bijective f ∧ ∀ x y, f (τ₁.mul x y) = τ₂.mul (f x) (f y) }
  iso_bijective hf := hf.1
  id_mem_iso _ := ⟨Function.bijective_id, fun _ _ ↦ rfl⟩
  iso_subset_hom hf := hf.2
  comp_mem_hom {Y₁ Y₂ Y₃ τ₁ τ₂ τ₃ f g} hf hg x y := by
    change g (f (τ₁.mul x y)) = τ₃.mul (g (f x)) (g (f y))
    rw [hf x y, hg (f x) (f y)]
  mem_iso_iff {Y₁ Y₂ τ₁ τ₂} e := by
    constructor
    · intro h
      refine ⟨h.2, fun y₁ y₂ ↦ e.injective ?_⟩
      rw [e.apply_symm_apply, h.2, e.apply_symm_apply, e.apply_symm_apply]
    · rintro ⟨hf, _⟩
      exact ⟨e.bijective, hf⟩

/-- View a morphism in `TSet grpStructureKind` as a bundled `MonoidHom`. -/
def grpHomOfTSetHom {G H : TSet grpStructureKind.{u}} (f : G ⟶ H) :
    @MonoidHom G.carrier H.carrier G.struct.toMulOne H.struct.toMulOne :=
  let : Group G.carrier := G.struct
  let : Group H.carrier := H.struct
  MonoidHom.mk' f f.mem_hom

/-- `grpStructureKind` is transportable along bijections via `Equiv.group`. -/
instance instIsTransportableGrpStructureKind : IsTransportable grpStructureKind.{u} where
  exists_transport {Y₁ Y₂} τ₁ e := by
    let : Group Y₁ := τ₁
    let τ₂ : Group Y₂ := e.symm.group
    refine ⟨τ₂, e.bijective, fun x y ↦ ?_⟩
    change e (x * y) = e (e.symm (e x) * e.symm (e y))
    rw [e.symm_apply_apply, e.symm_apply_apply]

/-- A subset of a group is `T`-closed in `grpStructureKind` if and only if it is the carrier of a
subgroup. -/
theorem isTClosed_grpStructureKind_iff {G : Type u} [inst : Group G] (Z : Set G) :
    IsTClosed (⟨G, inst⟩ : TSet grpStructureKind.{u}) Z ↔
      ∃ H : Subgroup G, (H : Set G) = Z := by
  constructor
  · rintro ⟨τ', hInd⟩
    let : Group Z := τ'
    let incl : Z →* G := MonoidHom.mk' Subtype.val hInd.1
    refine ⟨incl.range, ?_⟩
    ext x
    exact ⟨fun ⟨⟨a, ha⟩, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  · rintro ⟨H, rfl⟩
    refine ⟨H.toGroup, (isInduced_iff (⟨G, inst⟩ : TSet grpStructureKind.{u}) H H.toGroup).2
      ⟨fun _ _ ↦ rfl, fun F f hf x y ↦ Subtype.ext (f.mem_hom x y)⟩⟩

/-- In `grpStructureKind`, the `T`-closure of any subset `Z` of a group `G` equals the subgroup
generated by `Z`. -/
theorem closure_grpStructureKind {G : Type u} [inst : Group G] (Z : Set G) :
    closure (⟨G, inst⟩ : TSet grpStructureKind.{u}) Z = (Subgroup.closure Z : Set G) := by
  apply Set.Subset.antisymm
  · exact closure_minimal Subgroup.subset_closure
      ((isTClosed_grpStructureKind_iff (G := G) _).2 ⟨Subgroup.closure Z, rfl⟩)
  · intro x hx S ⟨hS, hZS⟩
    obtain ⟨H, rfl⟩ := (isTClosed_grpStructureKind_iff (G := G) S).1 hS
    exact (Subgroup.closure_le H).2 hZS hx

/-- `grpStructureKind` satisfies Samuel's axioms `S₁`, `S₂`, `P₁`, `P₂`. -/
instance instIsSamuelStructureGrpStructureKind : IsSamuelStructure grpStructureKind.{u} where
  eq_isTClosed {ι} E Y f := by
    let : Group E.carrier := E.struct
    let : Group Y.carrier := Y.struct
    let H : Subgroup E.carrier :=
      { carrier := { x : E.carrier | ∀ i j : ι, f i x = f j x }
        one_mem' := fun i j ↦ by
          change grpHomOfTSetHom (f i) 1 = grpHomOfTSetHom (f j) 1
          rw [map_one, map_one]
        mul_mem' := fun {a b} ha hb i j ↦ by
          change grpHomOfTSetHom (f i) (a * b) = grpHomOfTSetHom (f j) (a * b)
          rw [map_mul, map_mul]
          exact congrArg₂ (· * ·) (ha i j) (hb i j)
        inv_mem' := fun {a} ha i j ↦ by
          change grpHomOfTSetHom (f i) a⁻¹ = grpHomOfTSetHom (f j) a⁻¹
          rw [map_inv, map_inv]
          exact congrArg Inv.inv (ha i j) }
    exact (isTClosed_grpStructureKind_iff (G := E.carrier) _).2 ⟨H, rfl⟩
  iInter_isTClosed {ι} Y Z hZ := by
    let : Group Y.carrier := Y.struct
    choose H hH using fun i ↦ (isTClosed_grpStructureKind_iff (G := Y.carrier) (Z i)).1 (hZ i)
    refine (isTClosed_grpStructureKind_iff (G := Y.carrier) _).2 ⟨⨅ i, H i, ?_⟩
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_iInf, Set.mem_iInter]
    exact forall_congr' fun i ↦ by
      change x ∈ (H i : Set Y.carrier) ↔ x ∈ Z i
      rw [hH i]
  exists_product {ι} E := by
    let : ∀ i, Group (E i).carrier := fun i ↦ (E i).struct
    refine ⟨Pi.group, (isProductStruct_iff grpStructureKind E Pi.group).2 ⟨?_, ?_⟩⟩
    · intro i x y
      rfl
    · intro X f x y
      funext i
      exact (f i).mem_hom x y

/-- `forget (TSet grpStructureKind.{u})` reflects isomorphisms. -/
instance instReflectsIsomorphismsGrpStructureKind :
    (forget (TSet grpStructureKind.{u})).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    have hbij : Function.Bijective (f : A.carrier → B.carrier) := (isIso_iff_bijective _).1 hf
    exact (TSet.isIso_iff_mem_iso f).2 ⟨hbij, f.mem_hom⟩

/-- `forget (TSet grpStructureKind.{u})` creates all `u`-small limits. -/
noncomputable instance instCreatesLimitsOfSizeGrpStructureKind :
    CreatesLimitsOfSize.{u, u} (forget (TSet grpStructureKind.{u})) :=
  TSet.createsLimitsOfSizeOfReflectsIsomorphisms

private def evalWord {G : Type u} [Group G] {X : Set G} : List (X ⊕ X) → G
  | [] => 1
  | Sum.inl x :: l => x.1 * evalWord l
  | Sum.inr x :: l => x.1⁻¹ * evalWord l

private def invertWord {α : Type u} : List (α ⊕ α) → List (α ⊕ α)
  | [] => []
  | Sum.inl x :: l => invertWord l ++ [Sum.inr x]
  | Sum.inr x :: l => invertWord l ++ [Sum.inl x]

private lemma evalWord_append {G : Type u} [Group G] {X : Set G} (l₁ l₂ : List (X ⊕ X)) :
    evalWord (l₁ ++ l₂) = evalWord l₁ * evalWord l₂ := by
  induction l₁ with
  | nil => simp [evalWord]
  | cons a l ih =>
    cases a with
    | inl x => simp [evalWord, ih, mul_assoc]
    | inr x => simp [evalWord, ih, mul_assoc]

private lemma evalWord_invertWord {G : Type u} [Group G] {X : Set G} (l : List (X ⊕ X)) :
    evalWord (invertWord l) = (evalWord l)⁻¹ := by
  induction l with
  | nil => simp [evalWord, invertWord]
  | cons a l ih =>
    cases a with
    | inl x =>
      simp [invertWord, evalWord_append, ih, evalWord, mul_inv_rev]
    | inr x =>
      simp [invertWord, evalWord_append, ih, evalWord, mul_inv_rev]

private lemma evalWord_mem_closure {G : Type u} [Group G] {X : Set G} (l : List (X ⊕ X)) :
    evalWord l ∈ Subgroup.closure X := by
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons a l ih =>
    cases a with
    | inl x => exact Subgroup.mul_mem _ (Subgroup.subset_closure x.2) ih
    | inr x => exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure x.2)) ih

private lemma exists_evalWord_of_mem_closure {G : Type u} [Group G] {X : Set G}
    {g : G} (hg : g ∈ Subgroup.closure X) : ∃ l : List (X ⊕ X), evalWord l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨[Sum.inl ⟨x, hx⟩], by simp [evalWord]⟩
  | one =>
    exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l₁, rfl⟩ := hx
    obtain ⟨l₂, rfl⟩ := hy
    exact ⟨l₁ ++ l₂, evalWord_append l₁ l₂⟩
  | inv x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨invertWord l, evalWord_invertWord l⟩

private lemma sigmaFin_left_inv {α : Type u} (p : Σ n : ℕ, Fin n → α) :
    (⟨(List.ofFn p.2).length, (List.ofFn p.2).get⟩ : Σ n : ℕ, Fin n → α) = p := by
  rcases p with ⟨n, f⟩
  refine Sigma.ext (List.length_ofFn (f := f)) ?_
  have hlen : (List.ofFn f).length = n := List.length_ofFn
  refine Function.hfunext (congrArg Fin hlen) fun i j hij ↦ ?_
  have hij' : i.1 = j.1 := by
    have hfin : ∀ {m₁ m₂ : ℕ}, m₁ = m₂ → ∀ (a : Fin m₁) (b : Fin m₂), HEq a b → a.1 = b.1 := by
      rintro m _ rfl a b h
      exact congrArg Fin.val (eq_of_heq h)
    exact hfin hlen i j hij
  simp [List.get_eq_getElem, List.getElem_ofFn, hij']

private def sigmaFinEquivList (α : Type u) : (Σ n : ℕ, Fin n → α) ≃ List α where
  toFun p := List.ofFn p.2
  invFun l := ⟨l.length, l.get⟩
  left_inv := sigmaFin_left_inv
  right_inv l := List.ofFn_get l

/-- Cardinality bound for generated subgroups in terms of finite words over `X ⊕ X` (matching
`⋃_n { (x₁, ..., x_n) | xᵢ ∈ X ⊎ X }`). -/
theorem card_subgroup_closure_le_words {G : Type u} [Group G] (X : Set G) :
    #(Subgroup.closure X) ≤ #(Σ n : ℕ, Fin n → X ⊕ X) := by
  have hsurj : Function.Surjective (fun l : List (X ⊕ X) ↦
      (⟨evalWord l, evalWord_mem_closure l⟩ : Subgroup.closure X)) := by
    rintro ⟨g, hg⟩
    obtain ⟨l, rfl⟩ := exists_evalWord_of_mem_closure hg
    exact ⟨l, rfl⟩
  calc #(Subgroup.closure X)
      ≤ #(List (X ⊕ X)) := Cardinal.mk_le_of_surjective hsurj
    _ = #(Σ n : ℕ, Fin n → X ⊕ X) := Cardinal.eq.2 ⟨(sigmaFinEquivList (X ⊕ X)).symm⟩

/-- Kakutani's cardinal bound for generated subgroups: `#(Subgroup.closure X) ≤ max (#X) ℵ₀`. -/
theorem card_subgroup_closure_le_max_aleph0 {G : Type u} [Group G] (X : Set G) :
    #(Subgroup.closure X) ≤ max (#X) ℵ₀ := by
  have h1 : #(Subgroup.closure X) ≤ #(List (X ⊕ X)) := by
    calc #(Subgroup.closure X)
        ≤ #(Σ n : ℕ, Fin n → X ⊕ X) := card_subgroup_closure_le_words X
      _ = #(List (X ⊕ X)) := Cardinal.eq.2 ⟨sigmaFinEquivList (X ⊕ X)⟩
  have h2 : #(List (X ⊕ X)) ≤ max ℵ₀ #(X ⊕ X) := Cardinal.mk_list_le_max (X ⊕ X)
  have h3 : #(X ⊕ X) ≤ max (#X) ℵ₀ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id]
    rcases le_or_gt (#X) ℵ₀ with hfin | hinf
    · calc #X + #X ≤ ℵ₀ + ℵ₀ := add_le_add hfin hfin
        _ = ℵ₀ := Cardinal.add_eq_self le_rfl
        _ ≤ max (#X) ℵ₀ := le_max_right _ _
    · calc #X + #X = #X := Cardinal.add_eq_self hinf.le
        _ ≤ max (#X) ℵ₀ := le_max_left _ _
  calc #(Subgroup.closure X)
      ≤ #(List (X ⊕ X)) := h1
    _ ≤ max ℵ₀ #(X ⊕ X) := h2
    _ ≤ max (#X) ℵ₀ := max_le (le_max_right _ _) h3

/-- The word-union cardinal function `κ_{T_Grp}(c) = #(Σ n : ℕ, Fin n → c.out ⊕ c.out)`. -/
def grpWordKappa (c : Cardinal.{u}) : Cardinal.{u} :=
  #(Σ n : ℕ, Fin n → c.out ⊕ c.out)

/-- `grpWordKappa` is monotone on cardinals. -/
lemma monotone_grpWordKappa : Monotone grpWordKappa.{u} := by
  intro c₁ c₂ hle
  have hcard : #c₁.out ≤ #c₂.out := by
    rw [Cardinal.mk_out, Cardinal.mk_out]
    exact hle
  obtain ⟨emb⟩ := (Cardinal.le_def c₁.out c₂.out).1 hcard
  refine Cardinal.mk_le_of_injective (f := fun p : Σ n : ℕ, Fin n → c₁.out ⊕ c₁.out ↦
      ⟨p.1, fun i ↦ Sum.map emb emb (p.2 i)⟩) ?_
  rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
  have hn : n₁ = n₂ := congrArg Sigma.fst h
  subst hn
  congr 1
  have hfun : (fun i ↦ Sum.map emb emb (f₁ i)) = (fun i ↦ Sum.map emb emb (f₂ i)) :=
    eq_of_heq (Sigma.mk.inj h).2
  funext i
  exact Sum.map_injective.2 ⟨emb.injective, emb.injective⟩ (congrFun hfun i)

/-- `grpStructureKind` satisfies Samuel's Axiom `S₃` with `κ = grpWordKappa`. -/
theorem hasSizeBound_grpStructureKind : HasSizeBound grpStructureKind.{u} := by
  refine ⟨grpWordKappa, monotone_grpWordKappa, fun G Z ↦ ?_⟩
  let : Group G.carrier := G.struct
  rw [closure_grpStructureKind (G := G.carrier)]
  have h1 : #(Subgroup.closure Z) ≤ #(Σ n : ℕ, Fin n → Z ⊕ Z) :=
    card_subgroup_closure_le_words Z
  have hEq : #(Σ n : ℕ, Fin n → Z ⊕ Z) = grpWordKappa (#Z) := by
    obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_out (#Z)).symm
    refine Cardinal.eq.2 ⟨{
      toFun := fun p ↦ ⟨p.1, fun i ↦ (Equiv.sumCongr e e) (p.2 i)⟩
      invFun := fun p ↦ ⟨p.1, fun i ↦ (Equiv.sumCongr e e).symm (p.2 i)⟩
      left_inv := fun ⟨n, f⟩ ↦ by simp only [Equiv.symm_apply_apply]
      right_inv := fun ⟨n, f⟩ ↦ by simp only [Equiv.apply_symm_apply] }⟩
  exact h1.trans hEq.le

/-- Universal property of the free group: `FreeGroup.of` is a `(forget GrpCat.{u})`-universal
arrow for every set `X : Type u`. -/
theorem freeGroup_isUniversal (X : Type u) :
    Nonempty (StructuredArrow.IsUniversal
      (StructuredArrow.mk (T := forget GrpCat.{u}) (Y := GrpCat.of (FreeGroup X))
        (↾(FreeGroup.of : X → FreeGroup X)))) := by
  refine (nonempty_isUniversal_iff_existsUnique _).2 fun G φ ↦ ?_
  refine ⟨GrpCat.ofHom (FreeGroup.lift φ), ?_, fun f hf ↦ ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun x ↦ FreeGroup.lift_apply_of
  · refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    have hEq : ConcreteCategory.hom f = FreeGroup.lift φ := by
      apply FreeGroup.ext_hom
      intro x
      exact (ConcreteCategory.congr_hom hf x).trans FreeGroup.lift_apply_of.symm
    exact DFunLike.congr_fun hEq w

/-- The concrete forgetful functor `TSet grpStructureKind ⥤ TSet setStructureKind`. -/
def grpForgetToSetFunctor : TSet grpStructureKind.{u} ⥤ TSet setStructureKind.{u} where
  obj G := ⟨G.carrier, PUnit.unit⟩
  map f := ⟨f.toFun, Set.mem_univ _⟩

/-- `grpForgetToSetFunctor` commutes strictly with forgetful functors. -/
def grpForgetToSetIso :
    grpForgetToSetFunctor.{u} ⋙ forget (TSet setStructureKind.{u}) ≅
      forget (TSet grpStructureKind.{u}) :=
  Iso.refl _

/-- Intended-domain application of `prop_one_tSet` to `grpForgetToSetFunctor`: Samuel's
construction produces a `grpForgetToSetFunctor`-universal arrow for every set `X`, canonically
isomorphic to `⟨FreeGroup X, inferInstance⟩`. -/
theorem grp_universal_via_prop_one_tSet (X : Type u) :
    ∃ (Y₀ : TSet grpStructureKind.{u})
      (ψ : (⟨X, PUnit.unit⟩ : TSet setStructureKind.{u}) ⟶ grpForgetToSetFunctor.{u}.obj Y₀),
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) ∧
        Nonempty (Y₀ ≅ ⟨FreeGroup X, (inferInstance : Group (FreeGroup X))⟩) := by
  have hProp := prop_one_tSet hasSizeBound_grpStructureKind.{u}
    grpForgetToSetFunctor.{u} grpForgetToSetIso.{u}
  obtain ⟨Y₀, ψ, ⟨hUniv⟩⟩ := hProp.2.1 ⟨X, PUnit.unit⟩
  let freeObj : TSet grpStructureKind.{u} := ⟨FreeGroup X, (inferInstance : Group (FreeGroup X))⟩
  let η : (⟨X, PUnit.unit⟩ : TSet setStructureKind.{u}) ⟶ grpForgetToSetFunctor.{u}.obj freeObj :=
    ⟨FreeGroup.of, Set.mem_univ _⟩
  have hFreeUniv : StructuredArrow.IsUniversal (StructuredArrow.mk η) :=
    isUniversalOfExistsUnique η fun G φ ↦ by
      let : Group G.carrier := G.struct
      let φFun : X → G.carrier := φ.toFun
      refine ⟨⟨FreeGroup.lift φFun, fun a b ↦ map_mul _ a b⟩, ?_, fun f hf ↦ ?_⟩
      · ext x
        change FreeGroup.lift φFun (FreeGroup.of x) = φFun x
        exact FreeGroup.lift_apply_of
      · apply TSetHom.ext
        funext w
        have hEq : grpHomOfTSetHom f = FreeGroup.lift φFun := by
          apply FreeGroup.ext_hom
          intro x
          have hfx : f (FreeGroup.of x) = φFun x := ConcreteCategory.congr_hom hf x
          exact hfx.trans (FreeGroup.lift_apply_of (f := φFun) (x := x)).symm
        exact DFunLike.congr_fun hEq w
  exact ⟨Y₀, ψ, ⟨hUniv⟩, ⟨universalArrowUniqueIso hUniv hFreeUniv⟩⟩

/-- Intended-domain application of `prop_one_concrete` to `grpForgetToSetFunctor`: verifies joint
satisfiability of all general concrete-category hypotheses of Proposition 1 on groups. -/
theorem grp_universal_via_prop_one_concrete :
    PreservesLimitsOfSize.{u, u} grpForgetToSetFunctor.{u} ∧
      HasObjectSolSet.{u} grpForgetToSetFunctor.{u} ∧
      (∀ X : TSet setStructureKind.{u}, ∃ (Y₀ : TSet grpStructureKind.{u})
        (ψ : X ⟶ grpForgetToSetFunctor.{u}.obj Y₀),
        Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ))) ∧
      grpForgetToSetFunctor.{u}.IsRightAdjoint :=
  prop_one_concrete
    (concreteHasSizeBound_tSet_iff.2 hasSizeBound_grpStructureKind)
    grpForgetToSetFunctor grpForgetToSetIso

end GroupsAndFreeGroups

end Papers.arxiv_2310_19528
