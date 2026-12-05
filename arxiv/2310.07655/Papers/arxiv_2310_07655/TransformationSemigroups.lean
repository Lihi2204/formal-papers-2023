module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Victoria Gould, Craig Miller,
   Thomas Quinn‐Gregson, Nik Ruškuc, "On the diameter of semigroups of transformations and
   partitions", arXiv:2310.07655, https://arxiv.org/abs/2310.07655, DOI:
   https://doi.org/10.1112/jlms.12944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07655.DiagonalActs
public import Mathlib.Basic.Rel
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Semigroups of Transformations and Binary Relations

This module formalizes Section 2.2 of `arXiv:2310.07655`, defining the
classical monoids and semigroups of binary relations, partial transformations, partial bijections,
and full transformations on an infinite set `X` under left-to-right (diagrammatic) composition,
together with their algebraic properties and $\kappa$-transitivity:

- `BinaryRel X` ($\mathcal{B}_X$): monoid of binary relations on `X` wrapping `SetRel X X`, with
  relational composition, relational inverse (`StarMul`), domain, image, and action on sets.
- `partialTransfSubmonoid X` / `PartialTransf X` ($\mathcal{PT}_X$): submonoid of single-valued
  relations, kernel/image idempotent characterizations (`main.tex:402-403`), and canonical
  embedding of `InverseSemigroup.PartialPerm X` ($\mathcal{I}_X$).
- `Transf X` ($\mathcal{T}_X := (\mathrm{Function.End}\ X)^{\mathrm{mop}}$): full transformation
  monoid under left-to-right composition `(α * β).toFn x = β.toFn (α.toFn x)`, and its canonical
  subsemigroups/submonoids: `symSubmonoid X` ($\mathcal{S}_X$), `finiteToOneSubmonoid X`
  ($\mathcal{F}_X$), `injSubmonoid X` ($\mathcal{I}\mathit{nj}_X$), `baerLeviSubsemigroup X q`
  ($\mathcal{BL}_{X,q}$), `baerLevi X` ($\mathcal{BL}_X$), `baerLeviWithOne X` ($\mathcal{BL}_X^1$),
  `groupUnionBaerLevi X G` ($G \cup \mathcal{BL}_X$), `symUnionBaerLevi X`
  ($\mathcal{S}_X \cup \mathcal{BL}_X$), `surjSubmonoid X` ($\mathcal{S}\mathit{urj}_X$),
  `dualBaerLeviSubsemigroup X q` ($\mathcal{DBL}_{X,q}$), `dualBaerLevi X` ($\mathcal{DBL}_X$),
  `dualBaerLeviWithOne X` ($\mathcal{DBL}_X^1$), `groupUnionDualBaerLevi X G`
  ($G \cup \mathcal{DBL}_X$), `symUnionDualBaerLevi X` ($\mathcal{S}_X \cup \mathcal{DBL}_X$),
  `nonInjSubsemigroup X` ($\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$),
  `nonSurjSubsemigroup X` ($\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$),
  `higginsSubmonoid X` ($\mathcal{H}_X$), and `kSubmonoid X` ($\mathcal{K}_X$).
- `IsCardTransitive` and `IsFinitelyTransitive` are formalized in `ClassicalDiagonalActs.lean`.

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - Section 2.2 (`main.tex:387-536`): carriers and structural properties of $\mathcal{B}_X$,
    $\mathcal{PT}_X$, $\mathcal{I}_X$, $\mathcal{T}_X$, $\mathcal{S}_X$, $\mathcal{F}_X$,
    $\mathcal{I}\mathit{nj}_X$, $\mathcal{BL}_{X,q}$, $\mathcal{BL}_X$, $\mathcal{BL}_X^1$,
    $\mathcal{S}_X \cup \mathcal{BL}_X$, $\mathcal{S}\mathit{urj}_X$, $\mathcal{DBL}_{X,q}$,
    $\mathcal{DBL}_X$, $\mathcal{DBL}_X^1$, $\mathcal{S}_X \cup \mathcal{DBL}_X$,
    $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$,
    $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$, $\mathcal{H}_X$, $\mathcal{K}_X$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Cardinal Semigroup InverseSemigroup

universe u

/-! ### Cardinality Helpers on Infinite Sets -/

section CardinalHelpers

lemma card_diff_eq_of_lt {X : Type u} {B A : Set X} (hB : ℵ₀ ≤ #B) (hA : #A < #B) :
    #(↑(B \ A)) = #B := by
  apply le_antisymm (Cardinal.mk_subtype_mono Set.sdiff_subset)
  by_contra hlt
  push Not at hlt
  have hBA : #(↑(B ∩ A)) ≤ #A := Cardinal.mk_subtype_mono Set.inter_subset_right
  have hlt2 : #(↑(B ∩ A)) < #B := hBA.trans_lt hA
  have hunion : B = (B \ A) ∪ (B ∩ A) := (Set.sdiff_union_inter B A).symm
  have hle : #B ≤ #(↑(B \ A)) + #(↑(B ∩ A)) := by
    conv_lhs => rw [hunion]
    exact Cardinal.mk_union_le (B \ A) (B ∩ A)
  exact (hle.trans_lt (Cardinal.add_lt_of_lt hB hlt hlt2)).false

lemma exists_disjoint_union_eq_card {X : Type u} {S : Set X} {q : Cardinal.{u}}
    (hS : ℵ₀ ≤ #S) (hq : q ≤ #S) :
    ∃ A B : Set X, Disjoint A B ∧ A ∪ B = S ∧ #A = #S ∧ #B = q := by
  have hsum : #(S ⊕ S) = #S := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self hS]
  have e : S ⊕ S ≃ S := Classical.choice (Cardinal.eq.mp hsum)
  let f₀ : S → X := fun y ↦ (e (Sum.inl y)).1
  let f₁ : S → X := fun y ↦ (e (Sum.inr y)).1
  have hf₀_inj : Function.Injective f₀ := fun y₁ y₂ h ↦
    Sum.inl.inj (e.injective (Subtype.ext h))
  have hf₁_inj : Function.Injective f₁ := fun y₁ y₂ h ↦
    Sum.inr.inj (e.injective (Subtype.ext h))
  let C₀ : Set X := Set.range f₀
  let C₁ : Set X := Set.range f₁
  have hC₀_card : #C₀ = #S := Cardinal.lift_inj.mp (Cardinal.mk_range_eq_of_injective hf₀_inj)
  have hC₁_card : #C₁ = #S := Cardinal.lift_inj.mp (Cardinal.mk_range_eq_of_injective hf₁_inj)
  have hdisj : Disjoint C₀ C₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, rfl⟩ ⟨y₂, h⟩
    have he := e.injective (Subtype.ext h.symm)
    cases he
  have hunion : C₀ ∪ C₁ = S := by
    ext x
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact (e (Sum.inl y)).2
      · exact (e (Sum.inr y)).2
    · intro hx
      obtain ⟨s, hy⟩ := e.surjective ⟨x, hx⟩
      cases s with
      | inl y => exact Or.inl ⟨y, congrArg Subtype.val hy⟩
      | inr y => exact Or.inr ⟨y, congrArg Subtype.val hy⟩
  have hqC₁ : #(q.out) ≤ #C₁ := by
    rw [Cardinal.mk_out, hC₁_card]
    exact hq
  obtain ⟨g⟩ := (Cardinal.le_def q.out C₁).mp hqC₁
  let B : Set X := Set.range (fun i : q.out ↦ (g i).1)
  have hg_inj : Function.Injective (fun i : q.out ↦ (g i).1) :=
    Subtype.val_injective.comp g.injective
  have hB_card : #B = q := by
    rw [Cardinal.lift_inj.mp (Cardinal.mk_range_eq_of_injective hg_inj), Cardinal.mk_out]
  have hBC₁ : B ⊆ C₁ := by
    rintro _ ⟨i, rfl⟩
    exact (g i).2
  refine ⟨C₀ ∪ (C₁ \ B), B, ?_, ?_, ?_, hB_card⟩
  · rw [Set.disjoint_left]
    rintro x (hx₀ | ⟨_, hxB⟩) hB
    · exact Set.disjoint_left.mp hdisj hx₀ (hBC₁ hB)
    · exact hxB hB
  · ext x
    constructor
    · rintro ((hx₀ | ⟨hx₁, _⟩) | hxB)
      · exact hunion ▸ Or.inl hx₀
      · exact hunion ▸ Or.inr hx₁
      · exact hunion ▸ Or.inr (hBC₁ hxB)
    · intro hxS
      rcases (hunion ▸ hxS : x ∈ C₀ ∪ C₁) with hx₀ | hx₁
      · exact Or.inl (Or.inl hx₀)
      · by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · exact Or.inl (Or.inr ⟨hx₁, hxB⟩)
  · apply le_antisymm
    · refine Cardinal.mk_subtype_mono ?_ |>.trans_eq (by rfl)
      rintro x (hx₀ | ⟨hx₁, _⟩)
      · exact hunion ▸ Or.inl hx₀
      · exact hunion ▸ Or.inr hx₁
    · rw [← hC₀_card]
      exact Cardinal.mk_subtype_mono Set.subset_union_left

lemma exists_partition_eq_card {X : Type u} [Infinite X] :
    ∃ A B : Set X, Disjoint A B ∧ A ∪ B = Set.univ ∧ #A = #X ∧ #B = #X := by
  have h := exists_disjoint_union_eq_card (S := (Set.univ : Set X)) (q := #X)
    (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
    (by rw [Cardinal.mk_univ])
  simpa only [Cardinal.mk_univ] using h

end CardinalHelpers

/-! ### Binary Relations $\mathcal{B}_X$ and Partial Transformations $\mathcal{PT}_X$ -/

/-- The monoid $\mathcal{B}_X$ of all binary relations on `X` under diagrammatic composition
`(x, y) ∈ α * β ↔ ∃ z, (x, z) ∈ α ∧ (z, y) ∈ β`, wrapping Mathlib's `SetRel X X`. -/
@[ext] structure BinaryRel (X : Type u) where
  /-- Underlying `SetRel X X` (`Set (X × X)`). -/
  toSetRel : SetRel X X

namespace BinaryRel

variable {X : Type u}

instance instMonoid : Monoid (BinaryRel X) where
  mul α β := ⟨α.toSetRel.comp β.toSetRel⟩
  one := ⟨SetRel.id⟩
  mul_assoc α β γ := BinaryRel.ext (SetRel.comp_assoc α.toSetRel β.toSetRel γ.toSetRel)
  one_mul α := BinaryRel.ext (SetRel.id_comp α.toSetRel)
  mul_one α := BinaryRel.ext (SetRel.comp_id α.toSetRel)

/-- Relational inverse $\alpha^{-1} = \{(y, x) : (x, y) \in \alpha\}$ on $\mathcal{B}_X$. -/
instance instStarMul : StarMul (BinaryRel X) where
  star α := ⟨α.toSetRel.inv⟩
  star_involutive _ := BinaryRel.ext rfl
  star_mul α β := BinaryRel.ext (SetRel.inv_comp α.toSetRel β.toSetRel)

instance instPartialOrder : PartialOrder (BinaryRel X) :=
  PartialOrder.lift toSetRel fun _ _ ↦ BinaryRel.ext

/-- The empty relation $\emptyset \in \mathcal{B}_X$. -/
def emptyRel (X : Type u) : BinaryRel X := ⟨∅⟩

@[simp] theorem toSetRel_one : (1 : BinaryRel X).toSetRel = SetRel.id := rfl
@[simp] theorem toSetRel_mul (α β : BinaryRel X) :
    (α * β).toSetRel = α.toSetRel.comp β.toSetRel := rfl
@[simp] theorem toSetRel_star (α : BinaryRel X) :
    (star α).toSetRel = α.toSetRel.inv := rfl
@[simp] theorem le_iff_subset {α β : BinaryRel X} : α ≤ β ↔ α.toSetRel ⊆ β.toSetRel := Iff.rfl

theorem mem_one_iff {x y : X} : (x, y) ∈ (1 : BinaryRel X).toSetRel ↔ x = y := Iff.rfl
theorem mem_mul_iff {α β : BinaryRel X} {x y : X} :
    (x, y) ∈ (α * β).toSetRel ↔ ∃ z : X, (x, z) ∈ α.toSetRel ∧ (z, y) ∈ β.toSetRel := Iff.rfl
theorem mem_star_iff {α : BinaryRel X} {x y : X} :
    (x, y) ∈ (star α).toSetRel ↔ (y, x) ∈ α.toSetRel := Iff.rfl

/-- Action $Y\alpha = \{x \in X : \exists y \in Y, (y, x) \in \alpha\}$ of a relation on a set. -/
def actSet (Y : Set X) (α : BinaryRel X) : Set X :=
  α.toSetRel.image Y

@[simp] theorem mem_actSet_iff {Y : Set X} {α : BinaryRel X} {x : X} :
    x ∈ actSet Y α ↔ ∃ y ∈ Y, (y, x) ∈ α.toSetRel := Iff.rfl

@[simp] theorem actSet_one (Y : Set X) : actSet Y (1 : BinaryRel X) = Y :=
  SetRel.image_id Y

theorem actSet_mul (Y : Set X) (α β : BinaryRel X) :
    actSet Y (α * β) = actSet (actSet Y α) β :=
  SetRel.image_comp α.toSetRel β.toSetRel Y

/-- Action $y\alpha = \{y\}\alpha$ of a relation on a single element. -/
def actPt (y : X) (α : BinaryRel X) : Set X :=
  actSet {y} α

theorem actPt_def (y : X) (α : BinaryRel X) :
    actPt y α = actSet {y} α := rfl

@[simp] theorem mem_actPt_iff {y x : X} {α : BinaryRel X} :
    x ∈ actPt y α ↔ (y, x) ∈ α.toSetRel := by
  simp [actPt]

/-- Domain $\mathrm{dom}\,\alpha = \{x \in X : \exists y, (x, y) \in \alpha\}$. -/
def dom (α : BinaryRel X) : Set X :=
  α.toSetRel.dom

/-- Image $\mathrm{im}\,\alpha = X\alpha = \{y \in X : \exists x, (x, y) \in \alpha\}$. -/
def im (α : BinaryRel X) : Set X :=
  α.toSetRel.cod

@[simp] theorem mem_dom_iff {α : BinaryRel X} {x : X} :
    x ∈ α.dom ↔ ∃ y : X, (x, y) ∈ α.toSetRel := Iff.rfl

@[simp] theorem mem_im_iff {α : BinaryRel X} {y : X} :
    y ∈ α.im ↔ ∃ x : X, (x, y) ∈ α.toSetRel := Iff.rfl

theorem im_eq_actSet_univ (α : BinaryRel X) : α.im = actSet Set.univ α :=
  (SetRel.image_univ_right (R := α.toSetRel)).symm

instance instNontrivial [Nonempty X] : Nontrivial (BinaryRel X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨emptyRel X, 1, fun h ↦ ?_⟩⟩
  have hx : (x, x) ∈ (1 : BinaryRel X).toSetRel := rfl
  rw [← h] at hx
  exact hx

/-- A binary relation on `X` is a partial transformation if $(x, y), (x, z) \in \alpha \Rightarrow
y = z$ (`main.tex:395`). -/
def IsPartialTransf (α : BinaryRel X) : Prop :=
  ∀ ⦃x y z : X⦄, (x, y) ∈ α.toSetRel → (x, z) ∈ α.toSetRel → y = z

lemma isPartialTransf_def (α : BinaryRel X) :
    IsPartialTransf α =
      ∀ ⦃x y z : X⦄, (x, y) ∈ α.toSetRel → (x, z) ∈ α.toSetRel → y = z := rfl

/-- The partial transformation monoid $\mathcal{PT}_X$ as a submonoid of $\mathcal{B}_X$
(`main.tex:414-415`). -/
def partialTransfSubmonoid (X : Type u) : Submonoid (BinaryRel X) where
  carrier := { α : BinaryRel X | IsPartialTransf α }
  one_mem' _ _ _ h1 h2 := h1.symm.trans h2
  mul_mem' := fun {_ _} hα hβ _ _ _ ⟨_, hx1, hz1⟩ ⟨_, hx2, hz2⟩ ↦
    hβ (hα hx1 hx2 ▸ hz1) hz2

/-- Carrier type of the partial transformation monoid $\mathcal{PT}_X$. -/
abbrev PartialTransf (X : Type u) : Type u := ↥(partialTransfSubmonoid X)

/-- Kernel $\ker \alpha = \{(x, y) \in \mathrm{dom}\,\alpha \times \mathrm{dom}\,\alpha :
x\alpha = y\alpha\}$ of a partial transformation, satisfying $\alpha\alpha^{-1} = \ker\alpha$ and
$\alpha^{-1}\alpha = \{(x, x) : x \in \mathrm{im}\,\alpha\}$ (`main.tex:400-402`). -/
theorem mul_star_partialTransf {α : BinaryRel X} (_ : IsPartialTransf α) :
    (α * star α).toSetRel =
      { p : X × X | ∃ z : X, (p.1, z) ∈ α.toSetRel ∧ (p.2, z) ∈ α.toSetRel } :=
  rfl

/-- For $\alpha \in \mathcal{PT}_X$, $\alpha^{-1}\alpha = \{(x, x) : x \in \mathrm{im}\,\alpha\}$
(`main.tex:402`). -/
theorem star_mul_partialTransf {α : BinaryRel X} (hα : IsPartialTransf α) :
    (star α * α).toSetRel = { p : X × X | p.1 = p.2 ∧ p.1 ∈ α.im } := by
  ext ⟨u, v⟩
  simp only [mem_mul_iff, mem_star_iff, Set.mem_ofPred_eq, mem_im_iff]
  refine ⟨fun ⟨x, hxu, hxv⟩ ↦ ⟨hα hxu hxv, x, hxu⟩, ?_⟩
  rintro ⟨rfl, x, hxu⟩
  exact ⟨x, hxu, hxu⟩

/-- For $\alpha \in \mathcal{PT}_X$, $\alpha\alpha^{-1} = 1_X$ iff $\mathrm{dom}\,\alpha = X$ and
$\alpha$ is injective (`main.tex:403`). -/
theorem mul_star_eq_one_iff (α : PartialTransf X) :
    α.1 * star α.1 = 1 ↔
      α.1.dom = Set.univ ∧
        ∀ ⦃x₁ x₂ y : X⦄, (x₁, y) ∈ α.1.toSetRel → (x₂, y) ∈ α.1.toSetRel → x₁ = x₂ := by
  constructor
  · intro h
    refine ⟨Set.eq_univ_of_forall fun x ↦ ?_, fun x₁ x₂ y h1 h2 ↦ ?_⟩
    · have hx : (x, x) ∈ (α.1 * star α.1).toSetRel := by rw [h]; rfl
      obtain ⟨y, hxy, _⟩ := hx
      exact ⟨y, hxy⟩
    · have h12 : (x₁, x₂) ∈ (α.1 * star α.1).toSetRel := ⟨y, h1, h2⟩
      rw [h] at h12
      exact h12
  · rintro ⟨hdom, hinj⟩
    apply BinaryRel.ext
    ext ⟨x₁, x₂⟩
    simp only [mem_mul_iff, mem_star_iff, mem_one_iff]
    refine ⟨fun ⟨y, h1, h2⟩ ↦ hinj h1 h2, ?_⟩
    rintro rfl
    obtain ⟨y, hxy⟩ : x₁ ∈ α.1.dom := hdom.symm ▸ Set.mem_univ x₁
    exact ⟨y, hxy, hxy⟩

/-- For $\alpha \in \mathcal{PT}_X$, $\alpha^{-1}\alpha = 1_X$ iff $\mathrm{im}\,\alpha = X$
(`main.tex:403`). -/
theorem star_mul_eq_one_iff (α : PartialTransf X) :
    star α.1 * α.1 = 1 ↔ α.1.im = Set.univ := by
  rw [BinaryRel.ext_iff, star_mul_partialTransf α.2]
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun y ↦ ?_
    have hy : (y, y) ∈ (1 : BinaryRel X).toSetRel := rfl
    rw [← h] at hy
    exact hy.2
  · intro him
    ext ⟨u, v⟩
    simp [him]

end BinaryRel

/-! ### Symmetric Inverse Monoid $\mathcal{I}_X$ -/

/-- Canonical multiplicative embedding of the symmetric inverse monoid
$\mathcal{I}_X = \mathrm{InverseSemigroup.PartialPerm}\ X$ into $\mathcal{B}_X$. -/
def partialPermToBinaryRel (X : Type u) : PartialPerm X →* BinaryRel X where
  toFun f := ⟨{ p : X × X | p.2 ∈ f.toPEquiv p.1 }⟩
  map_one' := by
    apply BinaryRel.ext
    ext ⟨x, y⟩
    change y ∈ (1 : PartialPerm X).toPEquiv x ↔ x = y
    have h1 : (1 : PartialPerm X) = ⟨PEquiv.refl X⟩ := by
      apply le_antisymm
      · refine PartialPerm.le_iff_mem.mpr fun a b hb ↦ ?_
        have hidem : (1 : PartialPerm X) ∈ idempotents (PartialPerm X) := mul_one 1
        obtain rfl := PartialPerm.mem_idempotents_iff_eq.mp hidem a b hb
        simp
      · have hrefl : (⟨PEquiv.refl X⟩ : PartialPerm X) ∈ idempotents (PartialPerm X) :=
          PartialPerm.mem_idempotents_iff_eq.mpr fun a b hb ↦ by simpa [eq_comm] using hb
        exact (Pseudogroup.mem_idempotents_iff_le_one (P := PartialPerm X)).mp hrefl
    rw [h1]
    simp
  map_mul' f g := by
    apply BinaryRel.ext
    ext ⟨x, y⟩
    exact PEquiv.mem_trans f.toPEquiv g.toPEquiv x y

theorem partialPermToBinaryRel_injective (X : Type u) :
    Function.Injective (partialPermToBinaryRel X) := fun f g h ↦ by
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  have hxy := Set.ext_iff.mp (congrArg BinaryRel.toSetRel h) (x, y)
  exact hxy

/-- The empty partial bijection $\emptyset \in \mathcal{I}_X$, acting as a two-sided zero. -/
def emptyPartialPerm (X : Type u) : PartialPerm X := ⟨⊥⟩

theorem emptyPartialPerm_def (X : Type u) : emptyPartialPerm X = ⟨⊥⟩ := rfl

@[simp] theorem toPEquiv_emptyPartialPerm (X : Type u) :
    (emptyPartialPerm X).toPEquiv = ⊥ := rfl

@[simp] theorem emptyPartialPerm_mul {X : Type u} (a : PartialPerm X) :
    emptyPartialPerm X * a = emptyPartialPerm X :=
  PartialPerm.ext (PEquiv.bot_trans a.toPEquiv)

@[simp] theorem mul_emptyPartialPerm {X : Type u} (a : PartialPerm X) :
    a * emptyPartialPerm X = emptyPartialPerm X :=
  PartialPerm.ext (PEquiv.trans_bot a.toPEquiv)

/-- Domain $\mathrm{dom}\,\lambda = \{x \in X : \lambda(x)\text{ is defined}\}$ of
$\lambda \in \mathcal{I}_X$. -/
def partialPermDom {X : Type u} (f : PartialPerm X) : Set X :=
  { x : X | (f.toPEquiv x).isSome }

theorem partialPermDom_def {X : Type u} (f : PartialPerm X) :
    partialPermDom f = { x : X | (f.toPEquiv x).isSome } := rfl

/-- Image $\mathrm{im}\,\lambda = \{y \in X : \lambda^{-1}(y)\text{ is defined}\}$ of
$\lambda \in \mathcal{I}_X$. -/
def partialPermIm {X : Type u} (f : PartialPerm X) : Set X :=
  { y : X | (f.toPEquiv.symm y).isSome }

theorem partialPermIm_def {X : Type u} (f : PartialPerm X) :
    partialPermIm f = { y : X | (f.toPEquiv.symm y).isSome } := rfl

@[simp] theorem partialPermDom_emptyPartialPerm (X : Type u) :
    partialPermDom (emptyPartialPerm X) = ∅ := by
  ext x; simp [partialPermDom]

@[simp] theorem partialPermIm_emptyPartialPerm (X : Type u) :
    partialPermIm (emptyPartialPerm X) = ∅ := by
  ext y; simp [partialPermIm, emptyPartialPerm]

theorem mem_partialPermDom_iff {X : Type u} {f : PartialPerm X} {x : X} :
    x ∈ partialPermDom f ↔ ∃ y : X, y ∈ f.toPEquiv x := by
  simp [partialPermDom, Option.isSome_iff_exists, Option.mem_def]

theorem mem_partialPermIm_iff {X : Type u} {f : PartialPerm X} {y : X} :
    y ∈ partialPermIm f ↔ ∃ x : X, y ∈ f.toPEquiv x := by
  simp only [partialPermIm, Option.isSome_iff_exists]
  exact exists_congr fun _ ↦ PEquiv.mem_iff_mem f.toPEquiv

/-! ### Full Transformation Monoid $\mathcal{T}_X$ -/

/-- The full transformation monoid $\mathcal{T}_X := (\mathrm{Function.End}\ X)^{\mathrm{mop}}$ on
`X`, equipped with left-to-right composition `(α * β).toFn x = β.toFn (α.toFn x)` matching
`x(αβ) = (xα)β` in `main.tex:424-427`. -/
abbrev Transf (X : Type u) : Type u := (Function.End X)ᵐᵒᵖ

namespace Transf

variable {X : Type u}

/-- Construct a transformation in $\mathcal{T}_X$ from a function `f : X → X`. -/
def ofFn (f : X → X) : Transf X := MulOpposite.op f

/-- Extract the underlying function `X → X` of a transformation $\alpha \in \mathcal{T}_X$. -/
def toFn (α : Transf X) : X → X := MulOpposite.unop α

@[simp] theorem toFn_ofFn (f : X → X) : (ofFn f).toFn = f := rfl
@[simp] theorem ofFn_toFn (α : Transf X) : ofFn α.toFn = α := rfl

@[ext] theorem ext {α β : Transf X} (h : ∀ x : X, α.toFn x = β.toFn x) : α = β :=
  MulOpposite.unop_injective (funext h)

@[simp] theorem toFn_one : (1 : Transf X).toFn = id := rfl
@[simp] theorem toFn_one_apply (x : X) : (1 : Transf X).toFn x = x := rfl

@[simp] theorem toFn_mul (α β : Transf X) : (α * β).toFn = β.toFn ∘ α.toFn := rfl
@[simp] theorem toFn_mul_apply (α β : Transf X) (x : X) :
    (α * β).toFn x = β.toFn (α.toFn x) := rfl

/-- Image $\mathrm{im}\,\alpha = \{x\alpha : x \in X\}$ of $\alpha \in \mathcal{T}_X$. -/
def im (α : Transf X) : Set X := Set.range α.toFn

theorem im_def (α : Transf X) : α.im = Set.range α.toFn := rfl

@[simp] theorem mem_im_iff {α : Transf X} {y : X} :
    y ∈ α.im ↔ ∃ x : X, α.toFn x = y := Iff.rfl

theorem im_mul (α β : Transf X) : (α * β).im = β.toFn '' α.im :=
  Set.range_comp β.toFn α.toFn

theorem im_mul_subset (α β : Transf X) : (α * β).im ⊆ β.im := by
  rw [im_mul]
  exact Set.image_subset_range β.toFn α.im

/-- Preimage fiber $x\alpha^{-1} = \{u \in X : u\alpha = x\}$ of $\alpha \in \mathcal{T}_X$. -/
def fiber (α : Transf X) (x : X) : Set X := α.toFn ⁻¹' {x}

theorem fiber_def (α : Transf X) (x : X) : α.fiber x = α.toFn ⁻¹' {x} := rfl

@[simp] theorem mem_fiber_iff {α : Transf X} {x u : X} :
    u ∈ α.fiber x ↔ α.toFn u = x := Iff.rfl

/-- Constant transformation $c_y \in \mathcal{T}_X$ sending every element of `X` to `y`. -/
def const (y : X) : Transf X := ofFn fun _ ↦ y

@[simp] theorem toFn_const (y x : X) : (const y).toFn x = y := rfl

theorem const_mul (y : X) (α : Transf X) : const y * α = const (α.toFn y) := by
  ext x; rfl

theorem mul_const (α : Transf X) (y : X) : α * const y = const y := by
  ext x; rfl

/-- Canonical monoid embedding $\mathcal{T}_X \hookrightarrow \mathcal{B}_X$ via function graphs. -/
def toBinaryRelHom (X : Type u) : Transf X →* BinaryRel X where
  toFun α := ⟨Function.graph α.toFn⟩
  map_one' := BinaryRel.ext Function.graph_id
  map_mul' α β := BinaryRel.ext (Function.graph_comp β.toFn α.toFn)

@[simp] theorem mem_toBinaryRelHom_iff {α : Transf X} {x y : X} :
    (x, y) ∈ (toBinaryRelHom X α).toSetRel ↔ α.toFn x = y := Iff.rfl

theorem toBinaryRelHom_injective (X : Type u) :
    Function.Injective (toBinaryRelHom X) := fun _ _ h ↦
  ext (funext_iff.mp (Function.graph_injective (congrArg BinaryRel.toSetRel h)))

instance instNontrivial [Nontrivial X] : Nontrivial (Transf X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨⟨const x, const y, fun h ↦ hxy (by simpa using congrFun (congrArg toFn h) x)⟩⟩

end Transf

/-! ### Subsemigroups and Submonoids of $\mathcal{T}_X$ (`main.tex:430-536`) -/

/-- The symmetric group $\mathcal{S}_X$ as a submonoid of $\mathcal{T}_X$ (`main.tex:430-431`). -/
def symSubmonoid (X : Type u) : Submonoid (Transf X) where
  carrier := { α : Transf X | Function.Bijective α.toFn }
  one_mem' := Function.bijective_id
  mul_mem' hα hβ := hβ.comp hα

/-- Multiplicative isomorphism $(\mathrm{Equiv.Perm}\ X)^{\mathrm{mop}} \simeq^* \mathcal{S}_X$. -/
noncomputable def permOpEquivSym (X : Type u) : (Equiv.Perm X)ᵐᵒᵖ ≃* symSubmonoid X where
  toFun σ := ⟨Transf.ofFn σ.unop, σ.unop.bijective⟩
  invFun α := MulOpposite.op (Equiv.ofBijective α.1.toFn α.2)
  left_inv _ := MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (Transf.ext fun _ ↦ rfl)
  map_mul' _ _ := rfl

/-- Group structure on `↥(symSubmonoid X)`. -/
noncomputable instance instGroupSymSubmonoid (X : Type u) : Group (symSubmonoid X) where
  inv α := ⟨Transf.ofFn (Equiv.ofBijective α.1.toFn α.2).symm,
    (Equiv.ofBijective α.1.toFn α.2).symm.bijective⟩
  inv_mul_cancel α := Subtype.ext <| Transf.ext fun x ↦
    Equiv.ofBijective_apply_symm_apply α.1.toFn α.2 x

/-- The monoid $\mathcal{F}_X$ of finite-to-one transformations on `X` (`main.tex:435-437`). -/
def finiteToOneSubmonoid (X : Type u) : Submonoid (Transf X) where
  carrier := { α : Transf X | ∀ x : X, (α.fiber x).Finite }
  one_mem' x := by
    have heq : (1 : Transf X).fiber x = {x} := by ext u; simp [Transf.fiber, eq_comm]
    rw [heq]
    exact Set.finite_singleton x
  mul_mem' {α β} hα hβ x := by
    have heq : (α * β).fiber x = ⋃ y ∈ β.fiber x, α.fiber y := by
      ext u; simp [Transf.fiber]
    rw [heq]
    exact (hβ x).biUnion fun y _ ↦ hα y

/-- The monoid $\mathcal{I}\mathit{nj}_X$ of injective transformations on `X`
(`main.tex:441-445`). -/
def injSubmonoid (X : Type u) : Submonoid (Transf X) where
  carrier := { α : Transf X | Function.Injective α.toFn }
  one_mem' := Function.injective_id
  mul_mem' hα hβ := hβ.comp hα

/-- $\mathcal{I}\mathit{nj}_X$ is right cancellative: $\beta\alpha = \gamma\alpha \Rightarrow
\beta = \gamma$ (`main.tex:444`). -/
theorem injSubmonoid_mul_right_cancel {X : Type u} {α β γ : injSubmonoid X}
    (h : β * α = γ * α) : β = γ := by
  ext x
  exact α.2 (by simpa using congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) x)

/-- $1_X$ is the unique idempotent of $\mathcal{I}\mathit{nj}_X$ (`main.tex:444`). -/
theorem injSubmonoid_isIdempotentElem_iff {X : Type u} {e : injSubmonoid X} :
    IsIdempotentElem e ↔ e = 1 :=
  ⟨fun he ↦ injSubmonoid_mul_right_cancel (α := e) (he.eq.trans (one_mul e).symm),
   fun h ↦ h ▸ IsIdempotentElem.one⟩

/-- The Baer–Levi semigroup $\mathcal{BL}_{X,q}$ of type $q$ ($\aleph_0 \le q \le |X|$,
`main.tex:449-456`). -/
def baerLeviSubsemigroup (X : Type u) (q : Cardinal.{u}) (hq_inf : ℵ₀ ≤ q) :
    Subsemigroup (Transf X) where
  carrier := { α : Transf X | Function.Injective α.toFn ∧ #(↑(Set.univ \ α.im)) = q }
  mul_mem' {α β} hα hβ := by
    refine ⟨hβ.1.comp hα.1, ?_⟩
    have hsplit : Set.univ \ (α * β).im =
        (Set.univ \ β.im) ∪ (β.toFn '' (Set.univ \ α.im)) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Transf.mem_im_iff, Transf.toFn_mul_apply,
        Set.mem_union, Set.mem_image]
      constructor
      · intro hy
        by_cases hyβ : ∃ z : X, β.toFn z = y
        · obtain ⟨z, rfl⟩ := hyβ
          refine Or.inr ⟨z, fun ⟨x, hx⟩ ↦ hy ⟨x, congrArg β.toFn hx⟩, rfl⟩
        · exact Or.inl hyβ
      · rintro (hyβ | ⟨z, hzα, rfl⟩) ⟨x, hx⟩
        · exact hyβ ⟨α.toFn x, hx⟩
        · exact hzα ⟨x, hβ.1 hx⟩
    have hdisj : Disjoint (Set.univ \ β.im) (β.toFn '' (Set.univ \ α.im)) := by
      rw [Set.disjoint_left]
      rintro _ hyβ ⟨z, _, rfl⟩
      exact hyβ.2 ⟨z, rfl⟩
    have himg : #(↑(β.toFn '' (Set.univ \ α.im))) = q := by
      rw [Cardinal.mk_image_eq_of_injOn β.toFn (Set.univ \ α.im) hβ.1.injOn, hα.2]
    rw [hsplit, Cardinal.mk_union_of_disjoint hdisj, hβ.2, himg, Cardinal.add_eq_self hq_inf]

/-- $\mathcal{BL}_{X,q}$ is nonempty whenever $\aleph_0 \le q \le |X|$. -/
theorem baerLeviSubsemigroup_nonempty (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    ((baerLeviSubsemigroup X q hq_inf : Set (Transf X))).Nonempty := by
  obtain ⟨A, B, hdisj, hunion, hA, hB⟩ :=
    exists_disjoint_union_eq_card (S := (Set.univ : Set X)) (q := q)
      (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
      (by rw [Cardinal.mk_univ]; exact hq_le)
  rw [Cardinal.mk_univ] at hA
  have e : X ≃ A := Classical.choice (Cardinal.eq.mp hA.symm)
  let α : Transf X := Transf.ofFn fun x ↦ (e x).1
  have hα_inj : Function.Injective α.toFn := Subtype.val_injective.comp e.injective
  have him : α.im = A := by
    ext y
    simp only [Transf.im, α, Transf.toFn_ofFn, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have hcompl : Set.univ \ α.im = B := by
    rw [him]
    ext y
    simp only [Set.mem_sdiff, Set.mem_univ, true_and]
    exact ⟨fun hyA ↦ (hunion ▸ Set.mem_univ y).resolve_left hyA,
      fun hyB hyA ↦ Set.disjoint_left.mp hdisj hyA hyB⟩
  exact ⟨α, hα_inj, by rw [hcompl, hB]⟩

/-- Each $\mathcal{BL}_{X,q}$ is right cancellative, right simple, and has no idempotents
(`\cite[Theorem 8.2]{Clifford:1967}`, `main.tex:455`). -/
theorem baerLeviSubsemigroup_properties (X : Type u) (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (_ : q ≤ #X) :
    let S := baerLeviSubsemigroup X q hq_inf
    (∀ a b c : S, b * a = c * a → b = c) ∧
      (∀ a b : S, GreenR a b) ∧
      (∀ e : S, ¬ IsIdempotentElem e) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro a b c h
    ext x
    exact a.2.1 (by simpa using congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) x)
  · have hfactor : ∀ u v : S, ∃ g : S, u * g = v := by
      intro u v
      have hcompl_v : #(↑(Set.univ \ v.1.im)) = q := v.2.2
      obtain ⟨Z₁, Z₂, hdisjZ, hunionZ, hZ₁, hZ₂⟩ :=
        exists_disjoint_union_eq_card (S := Set.univ \ v.1.im) (q := q)
          (hcompl_v ▸ hq_inf) (hcompl_v ▸ le_rfl)
      rw [hcompl_v] at hZ₁
      have hcompl_u : #(↑(Set.univ \ u.1.im)) = #Z₁ := u.2.2.trans hZ₁.symm
      have eZ : ↑(Set.univ \ u.1.im) ≃ Z₁ := Classical.choice (Cardinal.eq.mp hcompl_u)
      classical
      let gfn : X → X := fun y ↦
        if hy : y ∈ u.1.im then
          v.1.toFn (Classical.choose hy)
        else
          (eZ ⟨y, Set.mem_univ y, hy⟩).1
      have hg_inj : Function.Injective gfn := by
        intro y₁ y₂ h
        dsimp only [gfn] at h
        split_ifs at h with h1 h2 h2
        · have hx := v.2.1 h
          rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, hx]
        · exfalso
          have hmemV : v.1.toFn (Classical.choose h1) ∈ v.1.im := ⟨_, rfl⟩
          have hmemZ : (eZ ⟨y₂, Set.mem_univ y₂, h2⟩).1 ∈ Set.univ \ v.1.im :=
            hunionZ ▸ Or.inl (eZ _).2
          rw [← h] at hmemZ
          exact hmemZ.2 hmemV
        · exfalso
          have hmemV : v.1.toFn (Classical.choose h2) ∈ v.1.im := ⟨_, rfl⟩
          have hmemZ : (eZ ⟨y₁, Set.mem_univ y₁, h1⟩).1 ∈ Set.univ \ v.1.im :=
            hunionZ ▸ Or.inl (eZ _).2
          rw [h] at hmemZ
          exact hmemZ.2 hmemV
        · have he := eZ.injective (Subtype.ext h)
          exact congrArg Subtype.val he
      have hg_im : (Transf.ofFn gfn).im = v.1.im ∪ Z₁ := by
        ext w
        simp only [Transf.im, Transf.toFn_ofFn, Set.mem_range, Set.mem_union]
        constructor
        · rintro ⟨y, rfl⟩
          dsimp only [gfn]
          split_ifs with hy
          · exact Or.inl ⟨Classical.choose hy, rfl⟩
          · exact Or.inr (eZ _).2
        · rintro (⟨x, rfl⟩ | hwZ₁)
          · refine ⟨u.1.toFn x, ?_⟩
            have hy : u.1.toFn x ∈ u.1.im := ⟨x, rfl⟩
            dsimp only [gfn]
            simp only [hy, ↓reduceDIte]
            exact congrArg v.1.toFn (u.2.1 (Classical.choose_spec hy))
          · obtain ⟨⟨y, hy⟩, he⟩ := eZ.surjective ⟨w, hwZ₁⟩
            refine ⟨y, ?_⟩
            dsimp only [gfn]
            simp only [hy.2, ↓reduceDIte]
            exact congrArg Subtype.val he
      have hg_compl : Set.univ \ (Transf.ofFn gfn).im = Z₂ := by
        rw [hg_im]
        ext w
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or]
        constructor
        · rintro ⟨hwv, hwZ₁⟩
          have hw : w ∈ Set.univ \ v.1.im := ⟨Set.mem_univ w, hwv⟩
          exact (hunionZ ▸ hw).resolve_left hwZ₁
        · intro hwZ₂
          have hw : w ∈ Set.univ \ v.1.im := hunionZ ▸ Or.inr hwZ₂
          exact ⟨hw.2, fun hwZ₁ ↦ Set.disjoint_left.mp hdisjZ hwZ₁ hwZ₂⟩
      refine ⟨⟨Transf.ofFn gfn, hg_inj, by rw [hg_compl, hZ₂]⟩, ?_⟩
      ext x
      change gfn (u.1.toFn x) = v.1.toFn x
      have hy : u.1.toFn x ∈ u.1.im := ⟨x, rfl⟩
      dsimp only [gfn]
      simp only [hy, ↓reduceDIte]
      exact congrArg v.1.toFn (u.2.1 (Classical.choose_spec hy))
    intro a b
    obtain ⟨g₁, hg₁⟩ := hfactor b a
    obtain ⟨g₂, hg₂⟩ := hfactor a b
    exact ⟨⟨(g₁ : WithOne S), by rw [← WithOne.coe_mul, hg₁]⟩,
      ⟨(g₂ : WithOne S), by rw [← WithOne.coe_mul, hg₂]⟩⟩
  · intro e he
    have hid : ∀ x : X, e.1.toFn x = x := fun x ↦
      e.2.1 (by simpa using congrFun (congrArg (Transf.toFn ∘ Subtype.val) he.eq) x)
    have him : e.1.im = Set.univ := Set.eq_univ_of_forall fun x ↦ ⟨x, hid x⟩
    have hcard := e.2.2
    rw [him, Set.sdiff_self, Cardinal.mk_eq_zero] at hcard
    exact absurd (hcard ▸ hq_inf) (by simp)

/-- The Baer–Levi semigroup $\mathcal{BL}_X := \mathcal{BL}_{X,|X|}$ on `X` (`main.tex:460-461`). -/
def baerLevi (X : Type u) [Infinite X] : Subsemigroup (Transf X) :=
  baerLeviSubsemigroup X (#X) (Cardinal.aleph0_le_mk X)

@[simp] theorem mem_baerLevi_iff {X : Type u} [Infinite X] {α : Transf X} :
    α ∈ baerLevi X ↔ Function.Injective α.toFn ∧ #(↑(Set.univ \ α.im)) = #X := Iff.rfl

/-- $\mathcal{BL}_X$ is a two-sided ideal inside $\mathcal{I}\mathit{nj}_X$: for $\alpha \in
\mathcal{I}\mathit{nj}_X$ and $\beta \in \mathcal{BL}_X$, both $\alpha\beta$ and $\beta\alpha$ lie
in $\mathcal{BL}_X$ (`main.tex:463-465`). -/
theorem mul_mem_baerLevi_of_inj {X : Type u} [Infinite X] {α β : Transf X}
    (hα : Function.Injective α.toFn) (hβ : Function.Injective β.toFn)
    (h : α ∈ baerLevi X ∨ β ∈ baerLevi X) :
    α * β ∈ baerLevi X := by
  refine ⟨hβ.comp hα, le_antisymm ?_ ?_⟩
  · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  · rcases h with ⟨_, hαc⟩ | ⟨_, hβc⟩
    · rw [← hαc, ← Cardinal.mk_image_eq_of_injOn β.toFn (Set.univ \ α.im) hβ.injOn]
      refine Cardinal.mk_subtype_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨x, hx⟩
      exact hz.2 ⟨x, hβ hx⟩
    · rw [← hβc]
      exact Cardinal.mk_subtype_mono (Set.sdiff_subset_sdiff_right (Transf.im_mul_subset α β))

/-- The Baer–Levi semigroup with identity adjoined $\mathcal{BL}_X^1 \le \mathcal{T}_X$
(`main.tex:470`). -/
def baerLeviWithOne (X : Type u) [Infinite X] : Submonoid (Transf X) where
  carrier := { α : Transf X | α = 1 ∨ α ∈ baerLevi X }
  one_mem' := Or.inl rfl
  mul_mem' {α β} hα hβ := by
    rcases hα with rfl | hαB
    · simpa using hβ
    · rcases hβ with rfl | hβB
      · simpa using Or.inr hαB
      · exact Or.inr ((baerLevi X).mul_mem hαB hβB)

/-- For any subgroup $G \le \mathcal{S}_X$, $G \cup \mathcal{BL}_X$ is a submonoid of
$\mathcal{I}\mathit{nj}_X$ (`main.tex:474-477`). -/
def groupUnionBaerLevi (X : Type u) [Infinite X] (G : Subgroup (symSubmonoid X)) :
    Submonoid (Transf X) where
  carrier := { α : Transf X | (∃ g ∈ G, g.1 = α) ∨ α ∈ baerLevi X }
  one_mem' := Or.inl ⟨1, G.one_mem, rfl⟩
  mul_mem' {α β} hα hβ := by
    rcases hα with ⟨g₁, hg₁, rfl⟩ | hαB
    · rcases hβ with ⟨g₂, hg₂, rfl⟩ | hβB
      · exact Or.inl ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, rfl⟩
      · exact Or.inr (mul_mem_baerLevi_of_inj g₁.2.injective hβB.1 (Or.inr hβB))
    · rcases hβ with ⟨g₂, _, rfl⟩ | hβB
      · exact Or.inr (mul_mem_baerLevi_of_inj hαB.1 g₂.2.injective (Or.inl hαB))
      · exact Or.inr ((baerLevi X).mul_mem hαB hβB)

/-- The submonoid $\mathcal{S}_X \cup \mathcal{BL}_X \le \mathcal{T}_X$ (`main.tex:474`). -/
noncomputable def symUnionBaerLevi (X : Type u) [Infinite X] : Submonoid (Transf X) :=
  groupUnionBaerLevi X ⊤

/-- The monoid $\mathcal{S}\mathit{urj}_X$ of surjective transformations on `X`
(`main.tex:481-484`). -/
def surjSubmonoid (X : Type u) : Submonoid (Transf X) where
  carrier := { α : Transf X | Function.Surjective α.toFn }
  one_mem' := Function.surjective_id
  mul_mem' hα hβ := hβ.comp hα

/-- $\mathcal{S}\mathit{urj}_X$ is left cancellative (`main.tex:483`). -/
theorem surjSubmonoid_mul_left_cancel {X : Type u} {α β γ : surjSubmonoid X}
    (h : α * β = α * γ) : β = γ := by
  ext y
  obtain ⟨x, rfl⟩ := α.2 y
  simpa using congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) x

/-- $1_X$ is the unique idempotent of $\mathcal{S}\mathit{urj}_X$ (`main.tex:483`). -/
theorem surjSubmonoid_isIdempotentElem_iff {X : Type u} {e : surjSubmonoid X} :
    IsIdempotentElem e ↔ e = 1 :=
  ⟨fun he ↦ surjSubmonoid_mul_left_cancel (α := e) (he.eq.trans (mul_one e).symm),
   fun h ↦ h ▸ IsIdempotentElem.one⟩

/-- $\mathcal{S}\mathit{urj}_X \setminus \mathcal{S}_X$ is a two-sided ideal of
$\mathcal{S}\mathit{urj}_X$: if $\alpha, \beta \in \mathcal{S}\mathit{urj}_X$ satisfy
$\alpha * \beta = 1$, then $\alpha, \beta \in \mathcal{S}_X$ (`main.tex:1187`, `1263`). -/
theorem mem_symSubmonoid_of_mul_eq_one_in_surj {X : Type u} {α β : Transf X}
    (hα : α ∈ surjSubmonoid X) (hβ : β ∈ surjSubmonoid X) (hmul : α * β = 1) :
    α ∈ symSubmonoid X ∧ β ∈ symSubmonoid X := by
  have hlinv : Function.LeftInverse β.toFn α.toFn := fun x ↦
    congrFun (congrArg Transf.toFn hmul) x
  have hα_bij : Function.Bijective α.toFn := ⟨hlinv.injective, hα⟩
  have hβ_inj : Function.Injective β.toFn := by
    intro y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := hα y₁
    obtain ⟨x₂, rfl⟩ := hα y₂
    rw [hlinv x₁, hlinv x₂] at hy
    rw [hy]
  exact ⟨hα_bij, ⟨hβ_inj, hβ⟩⟩

/-- The dual Baer–Levi semigroup $\mathcal{DBL}_{X,q}$ of type $q$ ($\aleph_0 \le q \le |X|$,
`main.tex:488-495`). -/
def dualBaerLeviSubsemigroup (X : Type u) (q : Cardinal.{u}) (hq_inf : ℵ₀ ≤ q) :
    Subsemigroup (Transf X) where
  carrier := { α : Transf X | Function.Surjective α.toFn ∧ ∀ x : X, #(↑(α.fiber x)) = q }
  mul_mem' {α β} hα hβ := by
    refine ⟨hβ.1.comp hα.1, fun z ↦ ?_⟩
    let σEquiv : (Σ y : ↑(β.fiber z), ↑(α.fiber y.1)) ≃ ↑((α * β).fiber z) :=
      { toFun := fun ⟨y, u⟩ ↦ ⟨u.1, by
          change β.toFn (α.toFn u.1) = z
          have hu : α.toFn u.1 = y.1 := u.2
          have hy : β.toFn y.1 = z := y.2
          rw [hu, hy]⟩
        invFun := fun u ↦ ⟨⟨α.toFn u.1, u.2⟩, ⟨u.1, rfl⟩⟩
        left_inv := fun ⟨y, u⟩ ↦ by
          rcases y with ⟨yv, hy⟩
          rcases u with ⟨uv, hu⟩
          change α.toFn uv = yv at hu
          subst hu
          rfl
        right_inv := fun _ ↦ rfl }
    rw [← Cardinal.mk_congr σEquiv, Cardinal.mk_sigma]
    simp_rw [hα.2]
    rw [Cardinal.sum_const, hβ.2 z, Cardinal.lift_id, Cardinal.mul_eq_self hq_inf]

/-- $\mathcal{DBL}_{X,q}$ is nonempty whenever $\aleph_0 \le q \le |X|$. -/
theorem dualBaerLeviSubsemigroup_nonempty (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    ((dualBaerLeviSubsemigroup X q hq_inf : Set (Transf X))).Nonempty := by
  have hprod : #(X × q.out) = #X := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk X) hq_le
      (Cardinal.aleph0_pos.trans_le hq_inf).ne'
  have e : X ≃ X × q.out := Classical.choice (Cardinal.eq.mp hprod.symm)
  let α : Transf X := Transf.ofFn fun x ↦ (e x).1
  have hsurj : Function.Surjective α.toFn := fun y ↦
    have ⟨i⟩ : Nonempty q.out := by
      rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
      exact (Cardinal.aleph0_pos.trans_le hq_inf).ne'
    ⟨e.symm (y, i), by simp [α]⟩
  have hfib : ∀ y : X, #(↑(α.fiber y)) = q := fun y ↦ by
    let efib : q.out ≃ ↑(α.fiber y) :=
      { toFun := fun i ↦ ⟨e.symm (y, i), by simp [Transf.fiber, α]⟩
        invFun := fun u ↦ (e u.1).2
        left_inv := fun i ↦ by simp
        right_inv := fun u ↦ Subtype.ext (by
          have hu : (e u.1).1 = y := u.2
          have hpair : (y, (e u.1).2) = e u.1 := Prod.ext hu.symm rfl
          dsimp only
          rw [hpair, e.symm_apply_apply]) }
    rw [← Cardinal.mk_congr efib, Cardinal.mk_out]
  exact ⟨α, hsurj, hfib⟩

/-- Each $\mathcal{DBL}_{X,q}$ is left cancellative, left simple, and has no idempotents
(`\cite[Theorem 3]{Chen}`, `main.tex:494`). -/
theorem dualBaerLeviSubsemigroup_properties (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (_ : q ≤ #X) :
    let S := dualBaerLeviSubsemigroup X q hq_inf
    (∀ a b c : S, a * b = a * c → b = c) ∧
      (∀ a b : S, GreenL a b) ∧
      (∀ e : S, ¬ IsIdempotentElem e) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro a b c h
    ext y
    obtain ⟨x, rfl⟩ := a.2.1 y
    simpa using congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) x
  · have hfactor : ∀ u v : S, ∃ g : S, g * u = v := by
      intro u v
      have hfib_equiv : ∀ z : X,
          Nonempty (↑(v.1.fiber z) ≃ (↑(u.1.fiber z) × q.out)) := fun z ↦ by
        apply Cardinal.eq.mp
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out,
          u.2.2 z, v.2.2 z, Cardinal.mul_eq_self hq_inf]
      classical
      let ez : ∀ z : X, ↑(v.1.fiber z) ≃ (↑(u.1.fiber z) × q.out) :=
        fun z ↦ Classical.choice (hfib_equiv z)
      let gfn : X → X := fun x ↦ ((ez (v.1.toFn x) ⟨x, rfl⟩).1 : X)
      have hg_comp : ∀ x : X, u.1.toFn (gfn x) = v.1.toFn x := fun x ↦
        (ez (v.1.toFn x) ⟨x, rfl⟩).1.2
      have hval_eq : ∀ (w : X) (z' : X) (hw : v.1.toFn w = z'),
          ((ez (v.1.toFn w) ⟨w, rfl⟩).1 : X) = ((ez z' ⟨w, hw⟩).1 : X) := by
        intro w z' hw
        subst hw
        rfl
      have hg_fib : ∀ y : X, #(↑((Transf.ofFn gfn).fiber y)) = q := fun y ↦ by
        let z := u.1.toFn y
        let ef : q.out ≃ ↑((Transf.ofFn gfn).fiber y) :=
          { toFun := fun i ↦
              let xsub := (ez z).symm (⟨y, rfl⟩, i)
              ⟨xsub.1, by
                change gfn xsub.1 = y
                dsimp only [gfn]
                rw [hval_eq xsub.1 z xsub.2]
                have hsub : (⟨xsub.1, xsub.2⟩ : ↑(v.1.fiber z)) = xsub := Subtype.ext rfl
                rw [hsub, (ez z).apply_symm_apply]⟩
            invFun := fun x ↦
              have hx : v.1.toFn x.1 = z := by
                have hy : gfn x.1 = y := x.2
                rw [← hg_comp x.1, hy]
              (ez z ⟨x.1, hx⟩).2
            left_inv := fun i ↦ by
              dsimp only
              set xsub := (ez z).symm (⟨y, rfl⟩, i)
              have hsub : (⟨xsub.1, _⟩ : ↑(v.1.fiber z)) = xsub := Subtype.ext rfl
              rw [hsub, (ez z).apply_symm_apply]
            right_inv := fun x ↦ Subtype.ext (by
              dsimp only
              have hx : v.1.toFn x.1 = z := by
                have hy : gfn x.1 = y := x.2
                rw [← hg_comp x.1, hy]
              have h1 : ((ez z ⟨x.1, hx⟩).1 : ↑(u.1.fiber z)) = ⟨y, rfl⟩ := by
                apply Subtype.ext
                have hy : gfn x.1 = y := x.2
                dsimp only [gfn] at hy
                rw [← hval_eq x.1 z hx]
                exact hy
              have hpair : (⟨y, rfl⟩, (ez z ⟨x.1, hx⟩).2) = ez z ⟨x.1, hx⟩ :=
                Prod.ext h1.symm rfl
              rw [hpair, (ez z).symm_apply_apply]) }
        rw [← Cardinal.mk_congr ef, Cardinal.mk_out]
      have hg_surj : Function.Surjective gfn := fun y ↦ by
        have hne : #(↑((Transf.ofFn gfn).fiber y)) ≠ 0 := by
          rw [hg_fib y]
          exact (Cardinal.aleph0_pos.trans_le hq_inf).ne'
        obtain ⟨⟨x, hx⟩⟩ := Cardinal.mk_ne_zero_iff.mp hne
        exact ⟨x, hx⟩
      refine ⟨⟨Transf.ofFn gfn, hg_surj, hg_fib⟩, ?_⟩
      ext x
      exact hg_comp x
    intro a b
    obtain ⟨g₁, hg₁⟩ := hfactor b a
    obtain ⟨g₂, hg₂⟩ := hfactor a b
    exact ⟨⟨(g₁ : WithOne S), by rw [← WithOne.coe_mul, hg₁]⟩,
      ⟨(g₂ : WithOne S), by rw [← WithOne.coe_mul, hg₂]⟩⟩
  · intro e he
    have hid : ∀ y : X, e.1.toFn y = y := fun y ↦ by
      obtain ⟨x, rfl⟩ := e.2.1 y
      simpa using congrFun (congrArg (Transf.toFn ∘ Subtype.val) he.eq) x
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hfib : e.1.fiber x₀ = {x₀} := by
      ext u
      simp [Transf.fiber, hid]
    have hcard := e.2.2 x₀
    rw [hfib, Cardinal.mk_singleton] at hcard
    exact absurd (hcard ▸ hq_inf) (by simp)

/-- The dual Baer–Levi semigroup $\mathcal{DBL}_X := \mathcal{DBL}_{X,|X|}$ on `X`
(`main.tex:499-500`). -/
def dualBaerLevi (X : Type u) [Infinite X] : Subsemigroup (Transf X) :=
  dualBaerLeviSubsemigroup X (#X) (Cardinal.aleph0_le_mk X)

@[simp] theorem mem_dualBaerLevi_iff {X : Type u} [Infinite X] {α : Transf X} :
    α ∈ dualBaerLevi X ↔ Function.Surjective α.toFn ∧ ∀ x : X, #(↑(α.fiber x)) = #X := Iff.rfl

/-- $\mathcal{DBL}_X$ is a two-sided ideal of $\mathcal{S}\mathit{urj}_X$ (`main.tex:503`). -/
theorem mul_mem_dualBaerLevi_of_surj {X : Type u} [Infinite X] {α β : Transf X}
    (hα : Function.Surjective α.toFn) (hβ : Function.Surjective β.toFn)
    (h : α ∈ dualBaerLevi X ∨ β ∈ dualBaerLevi X) :
    α * β ∈ dualBaerLevi X := by
  refine ⟨hβ.comp hα, fun z ↦ le_antisymm ?_ ?_⟩
  · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  · rcases h with ⟨_, hαf⟩ | ⟨_, hβf⟩
    · obtain ⟨y, hy⟩ := hβ z
      rw [← hαf y]
      refine Cardinal.mk_subtype_mono ?_
      intro u hu
      simp [Transf.fiber, show α.toFn u = y from hu, hy]
    · rw [← hβf z]
      classical
      let sec : ↑(β.fiber z) → ↑((α * β).fiber z) := fun y ↦
        ⟨Classical.choose (hα y.1), by
          change β.toFn (α.toFn _) = z
          rw [Classical.choose_spec (hα y.1)]
          exact y.2⟩
      have hsec_inj : Function.Injective sec := fun y₁ y₂ heq ↦ by
        have h1 := congrArg (α.toFn ∘ Subtype.val) heq
        dsimp only [sec, Function.comp_apply] at h1
        rw [Classical.choose_spec (hα y₁.1), Classical.choose_spec (hα y₂.1)] at h1
        exact Subtype.ext h1
      exact Cardinal.mk_le_of_injective hsec_inj

/-- The dual Baer–Levi semigroup with identity adjoined $\mathcal{DBL}_X^1 \le \mathcal{T}_X$
(`main.tex:508`). -/
def dualBaerLeviWithOne (X : Type u) [Infinite X] : Submonoid (Transf X) where
  carrier := { α : Transf X | α = 1 ∨ α ∈ dualBaerLevi X }
  one_mem' := Or.inl rfl
  mul_mem' {α β} hα hβ := by
    rcases hα with rfl | hαD
    · simpa using hβ
    · rcases hβ with rfl | hβD
      · simpa using Or.inr hαD
      · exact Or.inr ((dualBaerLevi X).mul_mem hαD hβD)

@[simp] theorem mem_dualBaerLeviWithOne_iff {X : Type u} [Infinite X] {α : Transf X} :
    α ∈ dualBaerLeviWithOne X ↔ α = 1 ∨ α ∈ dualBaerLevi X := Iff.rfl

/-- For any subgroup $G \le \mathcal{S}_X$, $G \cup \mathcal{DBL}_X$ is a submonoid of
$\mathcal{S}\mathit{urj}_X$ (`main.tex:1194`). -/
def groupUnionDualBaerLevi (X : Type u) [Infinite X] (G : Subgroup (symSubmonoid X)) :
    Submonoid (Transf X) where
  carrier := { α : Transf X | (∃ g ∈ G, g.1 = α) ∨ α ∈ dualBaerLevi X }
  one_mem' := Or.inl ⟨1, G.one_mem, rfl⟩
  mul_mem' {α β} hα hβ := by
    rcases hα with ⟨g₁, hg₁, rfl⟩ | hαD
    · rcases hβ with ⟨g₂, hg₂, rfl⟩ | hβD
      · exact Or.inl ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, rfl⟩
      · exact Or.inr (mul_mem_dualBaerLevi_of_surj g₁.2.surjective hβD.1 (Or.inr hβD))
    · rcases hβ with ⟨g₂, _, rfl⟩ | hβD
      · exact Or.inr (mul_mem_dualBaerLevi_of_surj hαD.1 g₂.2.surjective (Or.inl hαD))
      · exact Or.inr ((dualBaerLevi X).mul_mem hαD hβD)

@[simp] theorem mem_groupUnionDualBaerLevi_iff {X : Type u} [Infinite X]
    {G : Subgroup (symSubmonoid X)} {α : Transf X} :
    α ∈ groupUnionDualBaerLevi X G ↔ (∃ g ∈ G, g.1 = α) ∨ α ∈ dualBaerLevi X := Iff.rfl

/-- The submonoid $\mathcal{S}_X \cup \mathcal{DBL}_X \le \mathcal{T}_X$ (`main.tex:512`). -/
noncomputable def symUnionDualBaerLevi (X : Type u) [Infinite X] : Submonoid (Transf X) :=
  groupUnionDualBaerLevi X ⊤

/-- The subsemigroup $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$ of non-injective
transformations on `X` (`main.tex:516`). -/
def nonInjSubsemigroup (X : Type u) : Subsemigroup (Transf X) where
  carrier := { α : Transf X | ¬ Function.Injective α.toFn }
  mul_mem' {_ β} hα _ hcomp := hα fun _ _ hxy ↦ hcomp (congrArg β.toFn hxy)

/-- The subsemigroup $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$ of non-surjective
transformations on `X` (`main.tex:520`). -/
def nonSurjSubsemigroup (X : Type u) : Subsemigroup (Transf X) where
  carrier := { α : Transf X | ¬ Function.Surjective α.toFn }
  mul_mem' {_ _} _ hβ hcomp := hβ fun y ↦ let ⟨_, hx⟩ := hcomp y; ⟨_, hx⟩

/-- Higgins's bisimple submonoid $\mathcal{H}_X$ (`main.tex:524-531`), consisting of all
$\alpha \in \mathcal{T}_X$ preserving $|Y| = |X|$ under images. -/
def higginsSubmonoid (X : Type u) : Submonoid (Transf X) where
  carrier := { α : Transf X | ∀ Y : Set X, #Y = #X → #(↑(α.toFn '' Y)) = #X }
  one_mem' Y hY := by simpa using hY
  mul_mem' {α β} hα hβ Y hY := by
    rw [Transf.toFn_mul, Set.image_comp]
    exact hβ (α.toFn '' Y) (hα Y hY)

/-- $\mathcal{I}\mathit{nj}_X \le \mathcal{H}_X$ (`main.tex:529`). -/
theorem injSubmonoid_le_higginsSubmonoid (X : Type u) :
    injSubmonoid X ≤ higginsSubmonoid X := fun α hα Y hY ↦ by
  rw [Cardinal.mk_image_eq_of_injOn α.toFn Y hα.injOn, hY]

/-- $\mathcal{F}_X \le \mathcal{H}_X$ on infinite `X` (`main.tex:529-531`). -/
theorem finiteToOneSubmonoid_le_higginsSubmonoid (X : Type u) [Infinite X] :
    finiteToOneSubmonoid X ≤ higginsSubmonoid X := fun α hα Y hY ↦ by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  · by_contra hlt
    push Not at hlt
    rcases lt_or_ge #(↑(α.toFn '' Y)) ℵ₀ with hfin | hinf
    · have hZfin : (α.toFn '' Y).Finite := by
        have : Finite ↑(α.toFn '' Y) := Cardinal.lt_aleph0_iff_finite.mp hfin
        exact Set.toFinite (α.toFn '' Y)
      have hYfin : Y.Finite :=
        (hZfin.biUnion fun z _ ↦ hα z).subset fun y hy ↦
          Set.mem_biUnion ⟨y, hy, rfl⟩ rfl
      have : Finite Y := hYfin.to_subtype
      have hYlt : #Y < #X :=
        (Cardinal.lt_aleph0_of_finite Y).trans_le (Cardinal.aleph0_le_mk X)
      exact hYlt.ne hY
    · have hsub : Y ⊆ ⋃ z : ↑(α.toFn '' Y), α.fiber z.1 := fun y hy ↦
        Set.mem_iUnion.mpr ⟨⟨α.toFn y, ⟨y, hy, rfl⟩⟩, rfl⟩
      have hle : #Y ≤ #(↑(α.toFn '' Y)) * ⨆ z : ↑(α.toFn '' Y), #(↑(α.fiber z.1)) :=
        (Cardinal.mk_subtype_mono hsub).trans (Cardinal.mk_iUnion_le _)
      have hsup : (⨆ z : ↑(α.toFn '' Y), #(↑(α.fiber z.1))) ≤ ℵ₀ := by
        refine ciSup_le' fun z ↦ ?_
        have : Finite ↑(α.fiber z.1) := (hα z.1).to_subtype
        exact (Cardinal.lt_aleph0_of_finite _).le
      have hbound : #Y ≤ #(↑(α.toFn '' Y)) * ℵ₀ :=
        hle.trans (mul_le_mul_right hsup _)
      rw [Cardinal.mul_aleph0_eq hinf] at hbound
      exact (hbound.trans_lt hlt).ne hY

/-- $\mathcal{DBL}_{X,q} \le \mathcal{H}_X$ when $\aleph_0 \le q < |X|$ (`main.tex:529-531`). -/
theorem dualBaerLeviSubsemigroup_le_higginsSubmonoid (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_lt : q < #X) :
    dualBaerLeviSubsemigroup X q hq_inf ≤ (higginsSubmonoid X).toSubsemigroup := by
  intro α hα Y hY
  apply le_antisymm
  · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  · by_contra hlt
    push Not at hlt
    have hsub : Y ⊆ ⋃ z : ↑(α.toFn '' Y), α.fiber z.1 := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨α.toFn y, ⟨y, hy, rfl⟩⟩, rfl⟩
    have hsup : (⨆ z : ↑(α.toFn '' Y), #(↑(α.fiber z.1))) ≤ q :=
      ciSup_le' fun z ↦ (hα.2 z.1).le
    have hle : #Y ≤ #(↑(α.toFn '' Y)) * q := by
      calc #Y ≤ #(↑(⋃ z : ↑(α.toFn '' Y), α.fiber z.1)) := Cardinal.mk_subtype_mono hsub
        _ ≤ #(↑(α.toFn '' Y)) * ⨆ z : ↑(α.toFn '' Y), #(↑(α.fiber z.1)) :=
          Cardinal.mk_iUnion_le _
        _ ≤ #(↑(α.toFn '' Y)) * q := mul_le_mul' le_rfl hsup
    have hmul_lt : #(↑(α.toFn '' Y)) * q < #X :=
      Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk X) hlt hq_lt
    exact (hle.trans_lt hmul_lt).ne hY

/-- $\mathcal{H}_X$ is bisimple (`\forall a b, GreenD a b`, `main.tex:528`). -/
theorem isBisimple_higginsSubmonoid (X : Type u) [Infinite X] :
    IsBisimple (higginsSubmonoid X) := by
  have h1 : ∀ a : higginsSubmonoid X, GreenD a (1 : higginsSubmonoid X) := by
    intro a
    have him : #(a.1.im) = #X := by
      have := a.2 Set.univ Cardinal.mk_univ
      simpa [Transf.im] using this
    have esig : X ≃ a.1.im := Classical.choice (Cardinal.eq.mp him.symm)
    let σfn : X → X := fun x ↦ (esig x).1
    have hσ_inj : Function.Injective σfn := Subtype.val_injective.comp esig.injective
    let σ : higginsSubmonoid X :=
      ⟨Transf.ofFn σfn, injSubmonoid_le_higginsSubmonoid X hσ_inj⟩
    have hL : GreenL a σ := by
      rw [greenL_monoid_iff]
      refine ⟨?_, ?_⟩
      · let ufn : X → X := fun x ↦ esig.symm ⟨a.1.toFn x, ⟨x, rfl⟩⟩
        have huH : Transf.ofFn ufn ∈ higginsSubmonoid X := fun Y hY ↦ by
          apply le_antisymm
          · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
          · have heq : σfn '' (ufn '' Y) = a.1.toFn '' Y := by
              rw [← Set.image_comp]
              ext z
              simp [ufn, σfn]
            calc #X = #(↑(a.1.toFn '' Y)) := (a.2 Y hY).symm
              _ = #(↑(σfn '' (ufn '' Y))) := by rw [heq]
              _ ≤ #(↑(ufn '' Y)) := Cardinal.mk_image_le
        refine ⟨⟨Transf.ofFn ufn, huH⟩, Subtype.ext (Transf.ext fun x ↦ ?_)⟩
        change σfn (ufn x) = a.1.toFn x
        simp [ufn, σfn]
      · classical
        let vfn : X → X := fun x ↦ Classical.choose (esig x).2
        have hv_comp : ∀ x : X, a.1.toFn (vfn x) = σfn x := fun x ↦
          Classical.choose_spec (esig x).2
        have hv_inj : Function.Injective vfn := fun x₁ x₂ h ↦
          hσ_inj (by rw [← hv_comp x₁, ← hv_comp x₂, h])
        refine ⟨⟨Transf.ofFn vfn, injSubmonoid_le_higginsSubmonoid X hv_inj⟩,
          Subtype.ext (Transf.ext fun x ↦ hv_comp x)⟩
    have hR : GreenR σ (1 : higginsSubmonoid X) := by
      rw [greenR_monoid_iff]
      refine ⟨⟨σ, one_mul σ⟩, ?_⟩
      classical
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      by_cases hc : #(↑(Set.univ \ a.1.im)) = #X
      · have ec : ↑(Set.univ \ a.1.im) ≃ X := Classical.choice (Cardinal.eq.mp hc)
        let τfn : X → X := fun y ↦
          if hy : y ∈ a.1.im then esig.symm ⟨y, hy⟩ else ec ⟨y, Set.mem_univ y, hy⟩
        have hτH : Transf.ofFn τfn ∈ higginsSubmonoid X := fun Y hY ↦ by
          apply le_antisymm
          · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
          · have hsplit : Y = (Y ∩ a.1.im) ∪ (Y \ a.1.im) :=
              (Set.inter_union_sdiff Y a.1.im).symm
            have hmax : #X ≤ #(↑(Y ∩ a.1.im)) + #(↑(Y \ a.1.im)) := by
              conv_lhs => rw [← hY, hsplit]
              exact Cardinal.mk_union_le _ _
            rcases le_or_gt #X #(↑(Y ∩ a.1.im)) with h1 | h1
            · have hinj1 : Set.InjOn τfn (Y ∩ a.1.im) := by
                intro u₁ hu₁ u₂ hu₂ heq
                dsimp only [τfn] at heq
                simp only [hu₁.2, hu₂.2, ↓reduceDIte] at heq
                exact congrArg Subtype.val (esig.symm.injective heq)
              calc #X ≤ #(↑(Y ∩ a.1.im)) := h1
                _ = #(↑(τfn '' (Y ∩ a.1.im))) := (Cardinal.mk_image_eq_of_injOn τfn _ hinj1).symm
                _ ≤ #(↑(τfn '' Y)) :=
                  Cardinal.mk_subtype_mono (Set.image_mono Set.inter_subset_left)
            · have h2 : #X ≤ #(↑(Y \ a.1.im)) := by
                by_contra hlt2
                push Not at hlt2
                exact (hmax.trans_lt
                  (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) h1 hlt2)).false
              have hinj2 : Set.InjOn τfn (Y \ a.1.im) := by
                intro u₁ hu₁ u₂ hu₂ heq
                dsimp only [τfn] at heq
                simp only [hu₁.2, hu₂.2, ↓reduceDIte] at heq
                exact congrArg Subtype.val (ec.injective heq)
              calc #X ≤ #(↑(Y \ a.1.im)) := h2
                _ = #(↑(τfn '' (Y \ a.1.im))) := (Cardinal.mk_image_eq_of_injOn τfn _ hinj2).symm
                _ ≤ #(↑(τfn '' Y)) := Cardinal.mk_subtype_mono (Set.image_mono Set.sdiff_subset)
        refine ⟨⟨Transf.ofFn τfn, hτH⟩, Subtype.ext (Transf.ext fun x ↦ ?_)⟩
        change τfn (σfn x) = x
        have hx : σfn x ∈ a.1.im := (esig x).2
        dsimp only [τfn]
        simp only [hx, ↓reduceDIte]
        exact esig.symm_apply_apply x
      · have hclt : #(↑(Set.univ \ a.1.im)) < #X :=
          lt_of_le_of_ne
            ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hc
        let τfn : X → X := fun y ↦
          if hy : y ∈ a.1.im then esig.symm ⟨y, hy⟩ else x₀
        have hτH : Transf.ofFn τfn ∈ higginsSubmonoid X := fun Y hY ↦ by
          apply le_antisymm
          · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
          · have hdiff_lt : #(↑(Y \ a.1.im)) < #X :=
              (Cardinal.mk_subtype_mono (Set.sdiff_subset_sdiff_left (Set.subset_univ Y))).trans_lt
                hclt
            have hinter : #(↑(Y ∩ a.1.im)) = #X := by
              have heq : Y \ (Y \ a.1.im) = Y ∩ a.1.im := Set.sdiff_sdiff_right_self Y a.1.im
              rw [← hY] at hdiff_lt ⊢
              rw [← heq]
              exact card_diff_eq_of_lt (hY ▸ Cardinal.aleph0_le_mk X) hdiff_lt
            have hinj1 : Set.InjOn τfn (Y ∩ a.1.im) := by
              intro u₁ hu₁ u₂ hu₂ heq
              dsimp only [τfn] at heq
              simp only [hu₁.2, hu₂.2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (esig.symm.injective heq)
            calc #X = #(↑(Y ∩ a.1.im)) := hinter.symm
              _ = #(↑(τfn '' (Y ∩ a.1.im))) := (Cardinal.mk_image_eq_of_injOn τfn _ hinj1).symm
              _ ≤ #(↑(τfn '' Y)) := Cardinal.mk_subtype_mono (Set.image_mono Set.inter_subset_left)
        refine ⟨⟨Transf.ofFn τfn, hτH⟩, Subtype.ext (Transf.ext fun x ↦ ?_)⟩
        change τfn (σfn x) = x
        have hx : σfn x ∈ a.1.im := (esig x).2
        dsimp only [τfn]
        simp only [hx, ↓reduceDIte]
        exact esig.symm_apply_apply x
    exact ⟨σ, hL, hR⟩
  exact isBisimple_iff.mpr fun a b ↦ (h1 a).trans (h1 b).symm

/-- The submonoid $\mathcal{K}_X = \{\alpha \in \mathcal{H}_X : |X \setminus \mathrm{im}\,\alpha| <
|X|\}$ (`main.tex:534-535`). -/
def kSubmonoid (X : Type u) [Infinite X] : Submonoid (Transf X) where
  carrier := { α : Transf X | α ∈ higginsSubmonoid X ∧ #(↑(Set.univ \ α.im)) < #X }
  one_mem' := ⟨(higginsSubmonoid X).one_mem, by
    have him : (1 : Transf X).im = Set.univ := Set.range_id
    rw [him, Set.sdiff_self, Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)⟩
  mul_mem' {α β} hα hβ := by
    refine ⟨(higginsSubmonoid X).mul_mem hα.1 hβ.1, ?_⟩
    have hsub : Set.univ \ (α * β).im ⊆
        (Set.univ \ β.im) ∪ (β.toFn '' (Set.univ \ α.im)) := by
      intro y hy
      by_cases hyβ : y ∈ β.im
      · obtain ⟨z, rfl⟩ := hyβ
        refine Or.inr ⟨z, ⟨Set.mem_univ z, fun ⟨x, hx⟩ ↦ hy.2 ⟨x, congrArg β.toFn hx⟩⟩, rfl⟩
      · exact Or.inl ⟨Set.mem_univ y, hyβ⟩
    have hlt2 : #(↑(β.toFn '' (Set.univ \ α.im))) < #X :=
      Cardinal.mk_image_le.trans_lt hα.2
    exact (Cardinal.mk_subtype_mono hsub).trans_lt <|
      (Cardinal.mk_union_le _ _).trans_lt <|
        Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hβ.2 hlt2

/-- $\mathcal{K}_X \cap \mathcal{I}\mathit{nj}_X =
\mathcal{I}\mathit{nj}_X \setminus \mathcal{BL}_X$ (`main.tex:695`). -/
theorem mem_kSubmonoid_and_inj_iff {X : Type u} [Infinite X] {α : Transf X} :
    (α ∈ kSubmonoid X ∧ α ∈ injSubmonoid X) ↔ α ∈ injSubmonoid X ∧ α ∉ baerLevi X := by
  refine ⟨fun ⟨hK, hinj⟩ ↦ ⟨hinj, fun hBL ↦ hK.2.ne hBL.2⟩, fun ⟨hinj, hnotBL⟩ ↦ ?_⟩
  refine ⟨⟨injSubmonoid_le_higginsSubmonoid X hinj, ?_⟩, hinj⟩
  refine lt_of_le_of_ne
    ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) ?_
  intro heq
  exact hnotBL ⟨hinj, heq⟩

end Papers.arxiv_2310_07655
