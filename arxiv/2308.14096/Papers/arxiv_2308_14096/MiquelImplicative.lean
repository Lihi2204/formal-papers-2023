module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.ArrowTripos

import Mathlib.Data.Set.Lattice.Image

/-!
# Miquel's Equivalent Implicative Algebra for an Arrow Algebra (`arXiv:2308.14096v5`)

Formalizes Remark `{equivalentimplicativealgebra}` of Benno van den Berg and Marcus Briet,
*"Arrow algebras"* (`arXiv:2308.14096v5`), constructing for any arrow algebra `(A, ≤, →, S^A)` an
equivalent implicative algebra `(I, ⊇, →_I, S^I)` following Miquel's construction and proving that
the induced implicative tripos is equivalent (as an `IndexedPreorder`) to `A.arrowTripos`,
verified under standard Lean axioms.

## Main declarations

- `MiquelAtom`, `MiquelAtom.cons`, `MiquelAtom.eval`, `MiquelAtom.eval_exists_himp`:
  the atom type `I₀ := Pow(A)^+ × A` of non-empty antecedent-set sequences paired with a target
  element, and its evaluation map `φ₀(Y₁, ..., Yₙ, y) = (⋀ Y₁) → ... → (⋀ Yₙ) → y` (always an
  implication because `head` is present).
- `miquelHimp`, `miquelImplicativeStructure`: the implicative structure on
  `I := OrderDual (Set (MiquelAtom A))` ordered by reverse inclusion `⊇`.
- `miquelPhi`, `miquelSep`, `isImplicativeSeparator_miquelSep`,
  `ArrowAlgebra.toMiquelImplicativeAlgebra`: the map `φ(i) := ⋀ φ₀[i]`, separator
  `S^I := { i | φ(i) ∈ A.sep }`, and resulting `ImplicativeAlgebra`.
- `miquelEmbed`, `ArrowAlgebra.miquelImplicativeTripos_le_iff`,
  `ArrowAlgebra.miquelEquivArrowTripos`, `ArrowAlgebra.exists_strong_equiv_arrowTripos`:
  equivalence of indexed preorders between `A.toMiquelImplicativeAlgebra.implicativeTripos` and
  `A.arrowTripos`, plus the induced equivalent strong arrow algebra.
- `exists_miquelImplicativeAlgebra_nontrivial`: non-vacuity witness on `diamondArrowAlgebra`.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex` (`arXiv:2308.14096v5`,
lines 1046–1054, Remark `{equivalentimplicativealgebra}`). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

universe u

/-! ### Atoms `I₀ := Pow(A)^+ × A` and evaluation `φ₀` -/

/-- An atom `(Y₁, ..., Yₙ, y) ∈ Pow(A)^+ × A` in Miquel's construction
(`{equivalentimplicativealgebra}`), represented with non-empty antecedent list `head :: tail`. -/
@[ext]
structure MiquelAtom (A : ArrowStructure.{u}) : Type u where
  /-- First antecedent subset `Y₁ ⊆ A`. -/
  head : Set A.carrier
  /-- Remaining antecedent subsets `[Y₂, ..., Yₙ]` of `A`. -/
  tail : List (Set A.carrier)
  /-- Target element `y ∈ A`. -/
  target : A.carrier

namespace MiquelAtom

/-- Prepend an antecedent subset `X ⊆ A` to an atom `(Y₁, ..., Yₙ, y)`. -/
def cons {A : ArrowStructure.{u}} (X : Set A.carrier) (atom : MiquelAtom A) : MiquelAtom A :=
  ⟨X, atom.head :: atom.tail, atom.target⟩

/-- Definitional unfolding of `MiquelAtom.cons`. -/
theorem cons_def {A : ArrowStructure.{u}} (X : Set A.carrier) (atom : MiquelAtom A) :
    atom.cons X = ⟨X, atom.head :: atom.tail, atom.target⟩ := by rfl

/-- Head subset of `atom.cons X` is `X`. -/
@[simp, grind =] theorem cons_head {A : ArrowStructure.{u}} (X : Set A.carrier)
    (atom : MiquelAtom A) : (atom.cons X).head = X := by rfl

/-- Tail list of `atom.cons X` is `atom.head :: atom.tail`. -/
@[simp, grind =] theorem cons_tail {A : ArrowStructure.{u}} (X : Set A.carrier)
    (atom : MiquelAtom A) : (atom.cons X).tail = atom.head :: atom.tail := by rfl

/-- Target element of `atom.cons X` is `atom.target`. -/
@[simp, grind =] theorem cons_target {A : ArrowStructure.{u}} (X : Set A.carrier)
    (atom : MiquelAtom A) : (atom.cons X).target = atom.target := by rfl

/-- Evaluation map `φ₀(Y₁, ..., Yₙ, y) := (⋀ Y₁) → ... → (⋀ Yₙ) → y` in `A`. -/
def eval (A : ArrowStructure.{u}) (atom : MiquelAtom A) : A.carrier :=
  A.himp (A.sInf atom.head) (atom.tail.foldr (fun Y acc ↦ A.himp (A.sInf Y) acc) atom.target)

/-- Definitional unfolding of `MiquelAtom.eval`. -/
theorem eval_def (A : ArrowStructure.{u}) (atom : MiquelAtom A) :
    MiquelAtom.eval A atom =
      A.himp (A.sInf atom.head)
        (atom.tail.foldr (fun Y acc ↦ A.himp (A.sInf Y) acc) atom.target) := by rfl

/-- Evaluation of an explicit `MiquelAtom` constructor. -/
@[simp, grind =] theorem eval_mk (A : ArrowStructure.{u}) (head : Set A.carrier)
    (tail : List (Set A.carrier)) (target : A.carrier) :
    MiquelAtom.eval A ⟨head, tail, target⟩ =
      A.himp (A.sInf head) (tail.foldr (fun Y acc ↦ A.himp (A.sInf Y) acc) target) := by rfl

/-- Evaluation of `atom.cons X` is `(⋀ X) → eval atom`. -/
@[simp, grind =] theorem eval_cons (A : ArrowStructure.{u}) (X : Set A.carrier)
    (atom : MiquelAtom A) :
    MiquelAtom.eval A (atom.cons X) = A.himp (A.sInf X) (MiquelAtom.eval A atom) := by rfl

/-- Every atom evaluates to an implication `A.himp u v` because `head` is always present. -/
theorem eval_exists_himp (A : ArrowStructure.{u}) (atom : MiquelAtom A) :
    ∃ u v : A.carrier, MiquelAtom.eval A atom = A.himp u v :=
  ⟨A.sInf atom.head, atom.tail.foldr (fun Y acc ↦ A.himp (A.sInf Y) acc) atom.target, rfl⟩

end MiquelAtom

/-! ### Implicative structure on `I = OrderDual (Set (MiquelAtom A))` -/

/-- Implication `i → j := { (X, Y₁, ..., Yₙ, y) | φ₀[i] ⊆ X ∧ (Y₁, ..., Yₙ, y) ∈ j }`
on `I := OrderDual (Set (MiquelAtom A))` (`{equivalentimplicativealgebra}`). -/
def miquelHimp (A : ArrowStructure.{u}) (i j : OrderDual (Set (MiquelAtom A))) :
    OrderDual (Set (MiquelAtom A)) :=
  OrderDual.toDual
    { t : MiquelAtom A | ∃ X : Set A.carrier, ∃ s ∈ OrderDual.ofDual j,
      t = s.cons X ∧ MiquelAtom.eval A '' OrderDual.ofDual i ⊆ X }

/-- Definitional unfolding of `miquelHimp`. -/
theorem miquelHimp_def (A : ArrowStructure.{u}) (i j : OrderDual (Set (MiquelAtom A))) :
    miquelHimp A i j = OrderDual.toDual
      { t : MiquelAtom A | ∃ X : Set A.carrier, ∃ s ∈ OrderDual.ofDual j,
        t = s.cons X ∧ MiquelAtom.eval A '' OrderDual.ofDual i ⊆ X } := by rfl

/-- Membership characterization for `OrderDual.ofDual (miquelHimp A i j)`. -/
@[simp, grind =] theorem mem_ofDual_miquelHimp_iff (A : ArrowStructure.{u})
    {i j : OrderDual (Set (MiquelAtom A))} {t : MiquelAtom A} :
    t ∈ OrderDual.ofDual (miquelHimp A i j) ↔
      ∃ X : Set A.carrier, ∃ s ∈ OrderDual.ofDual j,
        t = s.cons X ∧ MiquelAtom.eval A '' OrderDual.ofDual i ⊆ X := by rfl

private theorem mem_ofDual_sInf_iff {α : Type*} {B : Set (OrderDual (Set α))} {t : α} :
    t ∈ OrderDual.ofDual (sInf B) ↔ ∃ b ∈ B, t ∈ OrderDual.ofDual b := by
  have hsInf : sInf B = OrderDual.toDual (⋃ b ∈ B, OrderDual.ofDual b) :=
    _root_.le_antisymm
      (Set.iUnion₂_subset fun b hb ↦ (_root_.sInf_le hb : sInf B ≤ b))
      (_root_.le_sInf fun b hb ↦ OrderDual.ofDual_le_ofDual.mp (Set.subset_biUnion_of_mem hb))
  rw [hsInf, OrderDual.ofDual_toDual, Set.mem_iUnion₂]
  exact ⟨fun ⟨b, hb, ht⟩ ↦ ⟨b, hb, ht⟩, fun ⟨b, hb, ht⟩ ↦ ⟨b, hb, ht⟩⟩

/-- Miquel's implicative structure on `I := OrderDual (Set (MiquelAtom A))`, ordered by reverse
inclusion `⊇` (`{equivalentimplicativealgebra}`). -/
@[expose] def miquelImplicativeStructure (A : ArrowStructure.{u}) : ImplicativeStructure.{u} where
  carrier := OrderDual (Set (MiquelAtom A))
  completeLattice := inferInstance
  himp := miquelHimp A
  himp_anti_left' {i i' j} h := fun t ht ↦ by
    have hsub : OrderDual.ofDual i ⊆ OrderDual.ofDual i' := h
    rcases (mem_ofDual_miquelHimp_iff A).mp ht with ⟨X, s, hs, rfl, hX⟩
    exact (mem_ofDual_miquelHimp_iff A).mpr ⟨X, s, hs, rfl, (Set.image_mono hsub).trans hX⟩
  himp_mono_right' {i j j'} h := fun t ht ↦ by
    have hsub : OrderDual.ofDual j' ⊆ OrderDual.ofDual j := h
    rcases (mem_ofDual_miquelHimp_iff A).mp ht with ⟨X, s, hs, rfl, hX⟩
    exact (mem_ofDual_miquelHimp_iff A).mpr ⟨X, s, hsub hs, rfl, hX⟩
  himp_sInf' i B := by
    apply _root_.le_antisymm
    · change OrderDual.ofDual (sInf ((miquelHimp A i) '' B)) ⊆
        OrderDual.ofDual (miquelHimp A i (sInf B))
      intro t ht
      rcases mem_ofDual_sInf_iff.mp ht with ⟨_, ⟨j, hj, rfl⟩, ht⟩
      rcases (mem_ofDual_miquelHimp_iff A).mp ht with ⟨X, s, hs, rfl, hX⟩
      exact (mem_ofDual_miquelHimp_iff A).mpr
        ⟨X, s, mem_ofDual_sInf_iff.mpr ⟨j, hj, hs⟩, rfl, hX⟩
    · change OrderDual.ofDual (miquelHimp A i (sInf B)) ⊆
        OrderDual.ofDual (sInf ((miquelHimp A i) '' B))
      intro t ht
      rcases (mem_ofDual_miquelHimp_iff A).mp ht with ⟨X, s, hs, rfl, hX⟩
      rcases mem_ofDual_sInf_iff.mp hs with ⟨j, hj, hsj⟩
      exact mem_ofDual_sInf_iff.mpr ⟨miquelHimp A i j, ⟨j, hj, rfl⟩,
        (mem_ofDual_miquelHimp_iff A).mpr ⟨X, s, hsj, rfl, hX⟩⟩

section MiquelStructureAPI
variable (A : ArrowStructure.{u})

/-- Carrier of `miquelImplicativeStructure A` is `OrderDual (Set (MiquelAtom A))`. -/
@[simp, grind =] theorem miquelImplicativeStructure_carrier :
    (miquelImplicativeStructure A).carrier = OrderDual (Set (MiquelAtom A)) := by rfl

/-- Ordering in `miquelImplicativeStructure A` is reverse inclusion `⊇`. -/
@[simp, grind =] theorem miquelImplicativeStructure_le_iff
    {i j : OrderDual (Set (MiquelAtom A))} :
    (miquelImplicativeStructure A).le i j ↔ OrderDual.ofDual j ⊆ OrderDual.ofDual i :=
  iff_of_eq ((miquelImplicativeStructure A).toArrowStructure.le_def i j)

/-- Implication in `miquelImplicativeStructure A` is `miquelHimp A`. -/
@[simp, grind =] theorem miquelImplicativeStructure_himp
    (i j : OrderDual (Set (MiquelAtom A))) :
    (miquelImplicativeStructure A).himp i j = miquelHimp A i j := by rfl

private theorem mem_ofDual_miquel_iInf_iff {ι : Sort*}
    (f : ι → (miquelImplicativeStructure A).carrier) (t : MiquelAtom A) :
    t ∈ OrderDual.ofDual (α := Set (MiquelAtom A))
        ((miquelImplicativeStructure A).toArrowStructure.iInf f) ↔
      ∃ k : ι, t ∈ OrderDual.ofDual (α := Set (MiquelAtom A)) (f k) := by
  let S := (miquelImplicativeStructure A).toArrowStructure
  rw [S.iInf_eq_sInf, S.sInf_def]
  let f' : ι → OrderDual (Set (MiquelAtom A)) := f
  change t ∈ OrderDual.ofDual (sInf (Set.range f')) ↔ _
  rw [mem_ofDual_sInf_iff]
  exact ⟨by rintro ⟨_, ⟨k, rfl⟩, ht⟩; exact ⟨k, ht⟩,
    by rintro ⟨k, ht⟩; exact ⟨f' k, ⟨k, rfl⟩, ht⟩⟩

end MiquelStructureAPI

/-! ### The translation `φ(i) = ⋀ φ₀[i]` and separator `S^I` -/

/-- Translation map `φ(i) := ⋀ φ₀[i]` from `OrderDual (Set (MiquelAtom A))` to `A.carrier`
(`{equivalentimplicativealgebra}`). -/
def miquelPhi (A : ArrowStructure.{u}) (i : OrderDual (Set (MiquelAtom A))) : A.carrier :=
  A.sInf (MiquelAtom.eval A '' OrderDual.ofDual i)

/-- Definitional unfolding of `miquelPhi`. -/
theorem miquelPhi_def (A : ArrowStructure.{u}) (i : OrderDual (Set (MiquelAtom A))) :
    miquelPhi A i = A.sInf (MiquelAtom.eval A '' OrderDual.ofDual i) := by rfl

/-- Projection `φ(i) ≤ φ₀(s)` for any atom `s ∈ i`. -/
theorem miquelPhi_le_eval (A : ArrowStructure.{u}) {i : OrderDual (Set (MiquelAtom A))}
    {s : MiquelAtom A} (hs : s ∈ OrderDual.ofDual i) :
    A.le (miquelPhi A i) (MiquelAtom.eval A s) :=
  A.sInf_le ⟨s, hs, rfl⟩

/-- Monotonicity of `miquelPhi` from `(miquelImplicativeStructure A).le` to `A.le`. -/
theorem miquelPhi_mono (A : ArrowStructure.{u}) {i j : OrderDual (Set (MiquelAtom A))}
    (h : (miquelImplicativeStructure A).le i j) : A.le (miquelPhi A i) (miquelPhi A j) :=
  A.sInf_le_sInf (Set.image_mono ((miquelImplicativeStructure_le_iff A).mp h))

/-- `miquelPhi` preserves arbitrary indexed infima on the nose. -/
theorem miquelPhi_iInf (A : ArrowStructure.{u}) {ι : Sort*}
    (f : ι → OrderDual (Set (MiquelAtom A))) :
    miquelPhi A ((miquelImplicativeStructure A).toArrowStructure.iInf f) =
      A.iInf fun k ↦ miquelPhi A (f k) := by
  let f' : ι → (miquelImplicativeStructure A).carrier := f
  refine A.le_antisymm
    (A.le_iInf fun k ↦
      miquelPhi_mono A ((miquelImplicativeStructure A).toArrowStructure.iInf_le f' k))
    (A.le_sInf ?_)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨k, htk⟩ := (mem_ofDual_miquel_iInf_iff A f' t).mp ht
  exact A.le_trans (A.iInf_le _ k) (miquelPhi_le_eval A htk)

private theorem miquelPhi_iInf_carrier (A : ArrowStructure.{u}) {ι : Sort*}
    (f : ι → (miquelImplicativeStructure A).carrier) :
    miquelPhi A ((miquelImplicativeStructure A).toArrowStructure.iInf f) =
      A.iInf fun k ↦ miquelPhi A (f k) :=
  miquelPhi_iInf A f

/-- Key identity `φ(i →_I j) = ⋀_{b ∈ φ₀[j]} (φ(i) → b)` (`{equivalentimplicativealgebra}`). -/
theorem miquelPhi_miquelHimp_eq (A : ArrowStructure.{u})
    (i j : OrderDual (Set (MiquelAtom A))) :
    miquelPhi A (miquelHimp A i j) =
      A.sInf ((A.himp (miquelPhi A i)) '' (MiquelAtom.eval A '' OrderDual.ofDual j)) := by
  refine A.le_antisymm (A.le_sInf ?_) (A.le_sInf ?_)
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    let X : Set A.carrier := MiquelAtom.eval A '' OrderDual.ofDual i
    have hcons : s.cons X ∈ OrderDual.ofDual (miquelHimp A i j) :=
      (mem_ofDual_miquelHimp_iff A).mpr ⟨X, s, hs, rfl, Set.Subset.rfl⟩
    simpa [MiquelAtom.eval_cons, miquelPhi_def, X] using miquelPhi_le_eval A hcons
  · rintro _ ⟨t, ht, rfl⟩
    rcases (mem_ofDual_miquelHimp_iff A).mp ht with ⟨X, s, hs, rfl, hX⟩
    rw [MiquelAtom.eval_cons]
    exact A.le_trans (A.sInf_le ⟨MiquelAtom.eval A s, ⟨s, hs, rfl⟩, rfl⟩)
      (A.himp_anti_left (A.sInf_le_sInf hX))

/-- Evidential lower bound `φ(i) → φ(j) ≤ φ(i →_I j)`. -/
theorem himp_miquelPhi_le_miquelPhi_miquelHimp (A : ArrowStructure.{u})
    (i j : OrderDual (Set (MiquelAtom A))) :
    A.le (A.himp (miquelPhi A i) (miquelPhi A j)) (miquelPhi A (miquelHimp A i j)) := by
  rw [miquelPhi_miquelHimp_eq, miquelPhi_def A j]
  exact A.himp_sInf_le (miquelPhi A i) (MiquelAtom.eval A '' OrderDual.ofDual j)

/-- Separator bridge via `aComb`: `aComb ≤ φ(i →_I j) → (φ(i) → φ(j))`. -/
theorem aComb_le_miquelPhi_miquelHimp_himp (A : ArrowStructure.{u})
    (i j : OrderDual (Set (MiquelAtom A))) :
    A.le A.aComb
      (A.himp (miquelPhi A (miquelHimp A i j)) (A.himp (miquelPhi A i) (miquelPhi A j))) := by
  rw [miquelPhi_miquelHimp_eq, miquelPhi_def A j]
  refine A.aComb_le (miquelPhi A i) (MiquelAtom.eval A '' OrderDual.ofDual j) ?_
  rintro _ ⟨s, _, rfl⟩
  obtain ⟨u, v, huv⟩ := MiquelAtom.eval_exists_himp A s
  exact ⟨u, v, huv.symm⟩

/-- Miquel's separator `S^I := { i ∈ I | φ(i) ∈ A.sep }` (`{equivalentimplicativealgebra}`). -/
def miquelSep (A : ArrowAlgebra.{u}) :
    Set (OrderDual (Set (MiquelAtom A.toArrowStructure))) :=
  { i | miquelPhi A.toArrowStructure i ∈ A.sep }

/-- Definitional unfolding of `miquelSep`. -/
theorem miquelSep_def (A : ArrowAlgebra.{u}) :
    miquelSep A = { i | miquelPhi A.toArrowStructure i ∈ A.sep } := by rfl

/-- Membership characterization for `miquelSep`. -/
@[simp, grind =] theorem mem_miquelSep_iff (A : ArrowAlgebra.{u})
    {i : OrderDual (Set (MiquelAtom A.toArrowStructure))} :
    i ∈ miquelSep A ↔ miquelPhi A.toArrowStructure i ∈ A.sep := by rfl

private def sAuxFormula : ImpFormula (Fin 6) :=
  ((ImpFormula.var 4).imp ((ImpFormula.var 0).imp (ImpFormula.var 3))).imp
    (((ImpFormula.var 3).imp ((ImpFormula.var 1).imp (ImpFormula.var 2))).imp
      (((ImpFormula.var 5).imp ((ImpFormula.var 0).imp (ImpFormula.var 1))).imp
        ((ImpFormula.var 4).imp ((ImpFormula.var 5).imp
          ((ImpFormula.var 0).imp (ImpFormula.var 2))))))

private theorem fin6_s_aux_mem_sep (A : ArrowAlgebra.{u}) :
    (A.iInf fun v : Fin 6 → A.carrier ↦ evalImpFormula A.toArrowStructure v sAuxFormula) ∈
      A.sep := by
  refine iInf_evalImpFormula_mem_sep_of_heytingEntails A _
    (ImpFormula.heytingEntails_iff.mpr fun H _ v _ ↦ ?_)
  simp only [sAuxFormula, ImpFormula.eval_imp, ImpFormula.eval_var]
  rw [himp_eq_top_iff, le_himp_iff, le_himp_iff, le_himp_iff, le_himp_iff, le_himp_iff]
  set x := (v 4 ⇨ v 0 ⇨ v 3) ⊓ (v 3 ⇨ v 1 ⇨ v 2) ⊓ (v 5 ⇨ v 0 ⇨ v 1) ⊓ v 4 ⊓ v 5 ⊓ v 0
  have hx1 : x ≤ v 4 ⇨ v 0 ⇨ v 3 := le_trans inf_le_left
    (le_trans inf_le_left (le_trans inf_le_left (le_trans inf_le_left inf_le_left)))
  have hx2 : x ≤ v 3 ⇨ v 1 ⇨ v 2 := le_trans inf_le_left
    (le_trans inf_le_left (le_trans inf_le_left (le_trans inf_le_left inf_le_right)))
  have hx3 : x ≤ v 5 ⇨ v 0 ⇨ v 1 :=
    le_trans inf_le_left (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have hx4 : x ≤ v 4 := le_trans inf_le_left (le_trans inf_le_left inf_le_right)
  have hx5 : x ≤ v 5 := le_trans inf_le_left inf_le_right
  have hv3 : x ≤ v 3 :=
    le_trans (le_inf inf_le_right (le_trans (le_inf hx4 hx1) inf_himp_le)) inf_himp_le
  have hv1 : x ≤ v 1 :=
    le_trans (le_inf inf_le_right (le_trans (le_inf hx5 hx3) inf_himp_le)) inf_himp_le
  exact le_trans (le_inf hv1 (le_trans (le_inf hv3 hx2) inf_himp_le)) inf_himp_le

private theorem miquel_sComb_mem_sep (A : ArrowAlgebra.{u}) :
    (miquelImplicativeStructure A.toArrowStructure).sComb ∈ miquelSep A := by
  let I := miquelImplicativeStructure A.toArrowStructure
  let φ := miquelPhi A.toArrowStructure
  let H := miquelHimp A.toArrowStructure
  let I₀ := OrderDual (Set (MiquelAtom A.toArrowStructure))
  let T := I₀ × I₀ × I₀
  let v : T → Fin 6 → A.carrier := fun t ↦ fun
    | 0 => φ t.1 | 1 => φ t.2.1 | 2 => φ t.2.2
    | 3 => φ (H t.2.1 t.2.2) | 4 => φ (H t.1 (H t.2.1 t.2.2)) | 5 => φ (H t.1 t.2.1)
  have mk (x y : T → I₀) :
      (A.iInf fun t : T ↦ A.himp (φ (H (x t) (y t))) (A.himp (φ (x t)) (φ (y t)))) ∈ A.sep :=
    A.mem_sep_of_le A.aComb_mem
      (A.le_iInf fun t ↦ aComb_le_miquelPhi_miquelHimp_himp A.toArrowStructure (x t) (y t))
  have htaut : (A.iInf fun t : T ↦
      A.himp (A.himp (φ (H t.1 (H t.2.1 t.2.2))) (A.himp (φ t.1) (φ (H t.2.1 t.2.2))))
        (A.himp (A.himp (φ (H t.2.1 t.2.2)) (A.himp (φ t.2.1) (φ t.2.2)))
          (A.himp (A.himp (φ (H t.1 t.2.1)) (A.himp (φ t.1) (φ t.2.1)))
            (A.himp (φ (H t.1 (H t.2.1 t.2.2)))
              (A.himp (φ (H t.1 t.2.1)) (A.himp (φ t.1) (φ t.2.2))))))) ∈ A.sep := by
    refine A.mem_sep_of_le (fin6_s_aux_mem_sep A) (A.le_iInf fun t ↦ ?_)
    have hle := A.iInf_le (fun w : Fin 6 → A.carrier ↦
      evalImpFormula A.toArrowStructure w sAuxFormula) (v t)
    simpa only [sAuxFormula, evalImpFormula_imp, evalImpFormula_var] using hle
  have hs3 := sep_closed_under_limited_mp A _ _ _
    (sep_closed_under_limited_mp A _ _ _
      (sep_closed_under_limited_mp A _ _ _ htaut (mk (fun t ↦ t.1) (fun t ↦ H t.2.1 t.2.2)))
      (mk (fun t ↦ t.2.1) (fun t ↦ t.2.2)))
    (mk (fun t ↦ t.1) (fun t ↦ t.2.1))
  change miquelPhi A.toArrowStructure I.toArrowStructure.sComb ∈ A.sep
  rw [I.toArrowStructure.sComb_def, miquelPhi_iInf_carrier]
  refine A.mem_sep_of_le hs3 (A.le_iInf fun i ↦ ?_)
  rw [miquelPhi_iInf_carrier]; refine A.le_iInf fun j ↦ ?_
  rw [miquelPhi_iInf_carrier]; refine A.le_iInf fun k ↦ ?_
  change A.le _ (miquelPhi A.toArrowStructure (H (H i (H j k)) (H (H i j) (H i k))))
  refine A.le_trans (A.iInf_le _ (i, j, k)) (A.le_trans (A.himp_mono_right ?_)
    (himp_miquelPhi_le_miquelPhi_miquelHimp A.toArrowStructure (H i (H j k)) (H (H i j) (H i k))))
  exact A.le_trans
    (A.himp_mono_right (himp_miquelPhi_le_miquelPhi_miquelHimp A.toArrowStructure i k))
    (himp_miquelPhi_le_miquelPhi_miquelHimp A.toArrowStructure (H i j) (H i k))

/-- `miquelSep A` is an implicative separator on `miquelImplicativeStructure A.toArrowStructure`
(`{equivalentimplicativealgebra}`). -/
theorem isImplicativeSeparator_miquelSep (A : ArrowAlgebra.{u}) :
    (miquelImplicativeStructure A.toArrowStructure).IsImplicativeSeparator (miquelSep A) := by
  refine (ImplicativeStructure.isImplicativeSeparator_iff _).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hle
    exact A.mem_sep_of_le ((mem_miquelSep_iff A).mp hi) (miquelPhi_mono A.toArrowStructure hle)
  · intro i j hij hi
    have ha := A.mem_sep_of_le A.aComb_mem
      (aComb_le_miquelPhi_miquelHimp_himp A.toArrowStructure i j)
    exact (mem_miquelSep_iff A).mpr (A.mp_mem (A.mp_mem ha hij) hi)
  · change miquelPhi A.toArrowStructure
      (miquelImplicativeStructure A.toArrowStructure).toArrowStructure.kComb ∈ A.sep
    rw [(miquelImplicativeStructure A.toArrowStructure).toArrowStructure.kComb_def,
      miquelPhi_iInf_carrier]
    refine A.mem_sep_of_le A.kComb_mem (A.le_iInf fun i ↦ ?_)
    rw [miquelPhi_iInf_carrier]; refine A.le_iInf fun j ↦ ?_
    exact A.le_trans (A.kComb_le (miquelPhi A.toArrowStructure i) (miquelPhi A.toArrowStructure j))
      (A.le_trans
        (A.himp_mono_right (himp_miquelPhi_le_miquelPhi_miquelHimp A.toArrowStructure j i))
        (himp_miquelPhi_le_miquelPhi_miquelHimp A.toArrowStructure i
          (miquelHimp A.toArrowStructure j i)))
  · exact miquel_sComb_mem_sep A

/-- Miquel's equivalent implicative algebra `(I, S^I)` for any arrow algebra `A`
(`{equivalentimplicativealgebra}`). -/
@[expose] def ArrowAlgebra.toMiquelImplicativeAlgebra (A : ArrowAlgebra.{u}) :
    ImplicativeAlgebra.{u} where
  toImplicativeStructure := miquelImplicativeStructure A.toArrowStructure
  sep := miquelSep A
  isImplicativeSeparator' := isImplicativeSeparator_miquelSep A

section MiquelAlgebraAPI
variable (A : ArrowAlgebra.{u})

/-- Carrier of `A.toMiquelImplicativeAlgebra` is `OrderDual (Set (MiquelAtom A.toArrowStructure))`.
-/
@[simp, grind =] theorem ArrowAlgebra.toMiquelImplicativeAlgebra_carrier :
    A.toMiquelImplicativeAlgebra.carrier = OrderDual (Set (MiquelAtom A.toArrowStructure)) := by rfl

/-- Separator of `A.toMiquelImplicativeAlgebra` is `miquelSep A`. -/
@[simp, grind =] theorem ArrowAlgebra.toMiquelImplicativeAlgebra_sep :
    A.toMiquelImplicativeAlgebra.sep = miquelSep A := by rfl

/-- Ordering in `A.toMiquelImplicativeAlgebra` is reverse inclusion `⊇`. -/
@[simp, grind =] theorem ArrowAlgebra.toMiquelImplicativeAlgebra_le_iff
    {i j : OrderDual (Set (MiquelAtom A.toArrowStructure))} :
    A.toMiquelImplicativeAlgebra.le i j ↔ OrderDual.ofDual j ⊆ OrderDual.ofDual i :=
  iff_of_eq (A.toMiquelImplicativeAlgebra.toArrowStructure.le_def i j)

/-- Implication in `A.toMiquelImplicativeAlgebra` is `miquelHimp A.toArrowStructure`. -/
@[simp, grind =] theorem ArrowAlgebra.toMiquelImplicativeAlgebra_himp
    (i j : OrderDual (Set (MiquelAtom A.toArrowStructure))) :
    A.toMiquelImplicativeAlgebra.himp i j = miquelHimp A.toArrowStructure i j := by rfl

end MiquelAlgebraAPI

/-! ### Tripos equivalence between `(I, S^I)` and `(A, S^A)` -/

private theorem sInf_singleton_eq (A : ArrowStructure.{u}) (x : A.carrier) :
    A.sInf {x} = x :=
  A.le_antisymm (A.sInf_le (Set.mem_singleton x))
    (A.le_sInf fun _ hb ↦ (Set.mem_singleton_iff.mp hb) ▸ A.le_refl _)

/-- Embedding `a ↦ { ({⊤}, [], a) }` of `A` into `OrderDual (Set (MiquelAtom A))`. -/
def miquelEmbed (A : ArrowStructure.{u}) (a : A.carrier) : OrderDual (Set (MiquelAtom A)) :=
  OrderDual.toDual { ⟨{A.top}, [], a⟩ }

/-- Definitional unfolding of `miquelEmbed`. -/
theorem miquelEmbed_def (A : ArrowStructure.{u}) (a : A.carrier) :
    miquelEmbed A a = OrderDual.toDual { ⟨{A.top}, [], a⟩ } := by rfl

/-- Evaluating `miquelPhi` on `miquelEmbed A a` recovers `A.part a = ⊤ → a`. -/
@[simp] theorem miquelPhi_miquelEmbed (A : ArrowStructure.{u}) (a : A.carrier) :
    miquelPhi A (miquelEmbed A a) = A.part a := by
  rw [miquelPhi_def, miquelEmbed_def, OrderDual.ofDual_toDual, Set.image_singleton]
  have heval : MiquelAtom.eval A ⟨{A.top}, [], a⟩ = A.part a := by
    rw [MiquelAtom.eval_mk, List.foldr_nil, sInf_singleton_eq, A.part_def]
  rw [heval, sInf_singleton_eq]

/-- Fiberwise preorder equivalence: `α ≤ β` in `A.toMiquelImplicativeAlgebra.implicativeTripos`
iff `miquelPhi ∘ α ≤ miquelPhi ∘ β` in `A.arrowTripos`. -/
theorem ArrowAlgebra.miquelImplicativeTripos_le_iff (A : ArrowAlgebra.{u}) (J : Type u)
    (α β : J → OrderDual (Set (MiquelAtom A.toArrowStructure))) :
    (A.toMiquelImplicativeAlgebra.implicativeTripos.obj J).le α β ↔
      (A.arrowTripos.obj J).le (fun j ↦ miquelPhi A.toArrowStructure (α j))
        (fun j ↦ miquelPhi A.toArrowStructure (β j)) := by
  let M := A.toMiquelImplicativeAlgebra.toArrowAlgebra
  refine (ArrowAlgebra.piUniformPreHeyting_le_iff M J (φ := α) (ψ := β)).trans
    (Iff.trans ?_ (ArrowAlgebra.piUniformPreHeyting_le_iff A J).symm)
  change miquelPhi A.toArrowStructure
      ((miquelImplicativeStructure A.toArrowStructure).toArrowStructure.iInf
        fun j ↦ miquelHimp A.toArrowStructure (α j) (β j)) ∈ A.sep ↔ _
  rw [miquelPhi_iInf]
  constructor
  · intro h
    have ha : (A.iInf fun j ↦
        A.himp (miquelPhi A.toArrowStructure (miquelHimp A.toArrowStructure (α j) (β j)))
          (A.himp (miquelPhi A.toArrowStructure (α j))
            (miquelPhi A.toArrowStructure (β j)))) ∈ A.sep :=
      A.mem_sep_of_le A.aComb_mem
        (A.le_iInf fun j ↦ aComb_le_miquelPhi_miquelHimp_himp A.toArrowStructure (α j) (β j))
    exact sep_closed_under_limited_mp A _ _ _ ha h
  · intro h
    exact A.mem_sep_of_le h
      (A.iInf_mono fun j ↦ himp_miquelPhi_le_miquelPhi_miquelHimp A.toArrowStructure (α j) (β j))

private theorem part_equiv_piUniform (A : ArrowAlgebra.{u}) (J : Type u) (γ : J → A.carrier) :
    (A.piUniformPreHeyting J).le (fun j ↦ A.part (γ j)) γ ∧
      (A.piUniformPreHeyting J).le γ (fun j ↦ A.part (γ j)) := by
  simp only [ArrowAlgebra.piUniformPreHeyting_le_iff]
  exact ⟨A.mem_sep_of_le A.iInf_part_himp_mem_sep (A.le_iInf fun j ↦ A.iInf_le _ _),
    A.mem_sep_of_le A.iInf_himp_part_mem_sep (A.le_iInf fun j ↦ A.iInf_le _ _)⟩

/-- Equivalence of indexed preorders between Miquel's implicative tripos and `A.arrowTripos`
(`{equivalentimplicativealgebra}`). -/
def ArrowAlgebra.miquelEquivArrowTripos (A : ArrowAlgebra.{u}) :
    IndexedPreorderEquiv
      A.toMiquelImplicativeAlgebra.implicativeTripos.toIndexedPreorder
      A.arrowTripos.toIndexedPreorder where
  toTrans :=
    { app := fun J ↦
        { toFun := fun α j ↦ miquelPhi A.toArrowStructure (α j)
          monotone' := fun α β h ↦ (A.miquelImplicativeTripos_le_iff J α β).mp h }
      naturality := fun _ α ↦ (A.arrowTripos.toIndexedPreorder.obj _).equiv_refl _ }
  invTrans :=
    { app := fun J ↦
        { toFun := fun β j ↦ miquelEmbed A.toArrowStructure (β j)
          monotone' := fun β₁ β₂ h ↦ by
            change (A.toMiquelImplicativeAlgebra.implicativeTripos.obj J).le _ _
            rw [A.miquelImplicativeTripos_le_iff]; simp only [miquelPhi_miquelEmbed]
            change (A.piUniformPreHeyting J).le (fun j ↦ A.part (β₁ j)) (fun j ↦ A.part (β₂ j))
            rw [ArrowAlgebra.piUniformPreHeyting_le_iff, ← A.mem_piUniformSep_iff]
            have h' : (fun j ↦ A.himp (β₁ j) (β₂ j)) ∈ A.piUniformSep J :=
              (A.mem_piUniformSep_iff).mpr ((ArrowAlgebra.piUniformPreHeyting_le_iff A J).mp h)
            exact A.piUniformSep_part_himp_of_himp (A.piUniformSep_himp_part_of_himp h') }
      naturality := fun _ β ↦
        (A.toMiquelImplicativeAlgebra.implicativeTripos.toIndexedPreorder.obj _).equiv_refl _ }
  left_inv J α := by
    let α' : J → OrderDual (Set (MiquelAtom A.toArrowStructure)) := α
    rw [PreorderedSet.equiv_iff]
    change (A.toMiquelImplicativeAlgebra.implicativeTripos.obj J).le
        (fun j ↦ miquelEmbed A.toArrowStructure (miquelPhi A.toArrowStructure (α' j))) α' ∧
      (A.toMiquelImplicativeAlgebra.implicativeTripos.obj J).le α'
        (fun j ↦ miquelEmbed A.toArrowStructure (miquelPhi A.toArrowStructure (α' j)))
    simp only [A.miquelImplicativeTripos_le_iff, miquelPhi_miquelEmbed]
    exact part_equiv_piUniform A J (fun j ↦ miquelPhi A.toArrowStructure (α' j))
  right_inv J β := by
    let β' : J → A.carrier := β
    rw [PreorderedSet.equiv_iff]
    change (A.piUniformPreHeyting J).le
        (fun j ↦ miquelPhi A.toArrowStructure (miquelEmbed A.toArrowStructure (β' j))) β' ∧
      (A.piUniformPreHeyting J).le β'
        (fun j ↦ miquelPhi A.toArrowStructure (miquelEmbed A.toArrowStructure (β' j)))
    simp only [miquelPhi_miquelEmbed]
    exact part_equiv_piUniform A J β'

/-- Corollary (`{equivalentimplicativealgebra}`): every arrow algebra has an equivalent strong
arrow algebra given by Miquel's implicative algebra. -/
theorem ArrowAlgebra.exists_strong_equiv_arrowTripos (A : ArrowAlgebra.{u}) :
    ∃ (B : ArrowAlgebra.{u}), B.IsStrong ∧
      Nonempty (IndexedPreorderEquiv B.arrowTripos.toIndexedPreorder
        A.arrowTripos.toIndexedPreorder) :=
  ⟨A.toMiquelImplicativeAlgebra.toArrowAlgebra, A.toMiquelImplicativeAlgebra.isStrong,
    ⟨A.miquelEquivArrowTripos⟩⟩

/-! ### Non-vacuity witness on `diamondArrowAlgebra` -/

/-- Non-vacuity witness: Miquel's construction applied to `diamondArrowAlgebra` yields a
nontrivial implicative algebra with a proper separator, a nontrivial `PUnit` tripos fiber in
which `⊤ ≰ ⊥`, and an equivalence of indexed preorders with `diamondArrowAlgebra.arrowTripos`. -/
theorem exists_miquelImplicativeAlgebra_nontrivial :
    ∃ (I : ImplicativeAlgebra.{0}),
      Nontrivial I.carrier ∧
      (∃ x ∈ I.sep, ∃ y, y ∉ I.sep) ∧
      Nontrivial (I.implicativeTripos.obj PUnit).carrier ∧
      ¬ (I.implicativeTripos.obj PUnit).le
          (I.implicativeTripos.obj PUnit).top (I.implicativeTripos.obj PUnit).bot ∧
      Nonempty (IndexedPreorderEquiv I.implicativeTripos.toIndexedPreorder
        diamondArrowAlgebra.arrowTripos.toIndexedPreorder) := by
  let I := diamondArrowAlgebra.toMiquelImplicativeAlgebra
  let topEl : OrderDual (Set (MiquelAtom diamondArrowAlgebra.toArrowStructure)) :=
    OrderDual.toDual ∅
  let botEl : OrderDual (Set (MiquelAtom diamondArrowAlgebra.toArrowStructure)) :=
    OrderDual.toDual Set.univ
  have hphi_top : miquelPhi diamondArrowAlgebra.toArrowStructure topEl = Diamond4.top := by
    rw [miquelPhi_def]
    change diamondArrowStructure.sInf (MiquelAtom.eval diamondArrowStructure '' ∅) = Diamond4.top
    rw [Set.image_empty, diamondArrowStructure.sInf_empty]; exact diamondArrowStructure.top_def
  have hphi_bot : miquelPhi diamondArrowAlgebra.toArrowStructure botEl = Diamond4.bot := by
    have hbot : diamondArrowStructure.bot = Diamond4.bot := diamondArrowStructure.bot_def
    refine diamondArrowStructure.le_antisymm ?_ (hbot ▸ diamondArrowStructure.bot_le _)
    let t0 : diamondArrowStructure.carrier := Diamond4.top
    let b0 : diamondArrowStructure.carrier := Diamond4.bot
    let atom0 : MiquelAtom diamondArrowAlgebra.toArrowStructure := ⟨{t0}, [], b0⟩
    have heval0 : MiquelAtom.eval diamondArrowAlgebra.toArrowStructure atom0 = Diamond4.bot := by
      change MiquelAtom.eval diamondArrowStructure ⟨{t0}, [], b0⟩ = Diamond4.bot
      rw [MiquelAtom.eval_mk, List.foldr_nil, sInf_singleton_eq]; rfl
    exact heval0 ▸ miquelPhi_le_eval diamondArrowAlgebra.toArrowStructure (Set.mem_univ atom0)
  have htop_mem : topEl ∈ I.sep := by
    change topEl ∈ miquelSep diamondArrowAlgebra; rw [mem_miquelSep_iff, hphi_top]; exact nofun
  have hbot_nmem : botEl ∉ I.sep := by
    change botEl ∉ miquelSep diamondArrowAlgebra
    rw [mem_miquelSep_iff, hphi_bot]; exact not_not.mpr rfl
  have hne : topEl ≠ botEl := fun h ↦ hbot_nmem (h ▸ htop_mem)
  have hnot_le : ¬ (I.implicativeTripos.obj PUnit).le
      (I.implicativeTripos.obj PUnit).top (I.implicativeTripos.obj PUnit).bot := by
    intro hle
    change (diamondArrowAlgebra.toMiquelImplicativeAlgebra.implicativeTripos.obj PUnit).le
      (fun _ ↦ I.top) (fun _ ↦ I.bot) at hle
    have htop_eq : I.top = topEl := I.toArrowStructure.top_def
    have hbot_eq : I.bot = botEl := I.toArrowStructure.bot_def
    rw [htop_eq, hbot_eq, ArrowAlgebra.miquelImplicativeTripos_le_iff] at hle
    change (diamondArrowAlgebra.piUniformPreHeyting PUnit).le _ _ at hle
    rw [ArrowAlgebra.piUniformPreHeyting_le_iff] at hle
    have hmem : diamondArrowStructure.himp (miquelPhi diamondArrowAlgebra.toArrowStructure topEl)
        (miquelPhi diamondArrowAlgebra.toArrowStructure botEl) ∈ diamondArrowAlgebra.sep :=
      diamondArrowAlgebra.mem_sep_of_le hle (diamondArrowStructure.iInf_le _ PUnit.unit)
    rw [hphi_top, hphi_bot] at hmem; exact hmem (by rfl)
  exact ⟨I, ⟨⟨topEl, botEl, hne⟩⟩, ⟨topEl, htop_mem, botEl, hbot_nmem⟩,
    ⟨⟨fun _ ↦ topEl, fun _ ↦ botEl, fun h ↦ hne (congrFun h PUnit.unit)⟩⟩,
    hnot_le, ⟨diamondArrowAlgebra.miquelEquivArrowTripos⟩⟩

end Papers.arxiv_2308_14096
