module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Duentsch, Rafal Gruszczynski, Paula
   Menchon, "Betweenness algebras", arXiv:2309.00159 (v1), https://arxiv.org/abs/2309.00159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.GoldblattThomason
public import Mathlib.Algebra.Ring.Int.Parity
public import Papers.arxiv_2309_00159.Defs

/-!
# Non-Definability of Betweenness Relations

This module formalizes Section 4 of Ivo Düntsch, Rafał Gruszczyński, and Paula Menchón,
*Betweenness algebras* (`arXiv:2309.00159v1`), proving that the class of weak betweenness frames
is not possibility (modal) axiomatic and the class of betweenness frames is not sufficiency
axiomatic under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_00159.ternaryToModalFrame`,
  `Papers.arxiv_2309_00159.modalToTernaryRel`,
  `Papers.arxiv_2309_00159.IsFirstSlotBoundedMorphism`,
  `Papers.arxiv_2309_00159.IsFirstSlotCoBoundedMorphism`,
  `Papers.arxiv_2309_00159.IsTernaryBoundedMorphism`,
  `Papers.arxiv_2309_00159.IsTernaryCoBoundedMorphism`: middle-slot embedding of 3-frames into
  `PolyadicModal.Frame PolyadicModal.binaryArity.{0}`, literal first-slot and distinguished
  middle-slot bounded/co-bounded morphisms, and equivalence with `PolyadicModal` morphisms.
- `Papers.arxiv_2309_00159.th_key_for_possibility`,
  `Papers.arxiv_2309_00159.th_key_for_insufficiency`,
  `Papers.arxiv_2309_00159.th_key_for_insufficiency_goldblattThomason`: polyadic
  Goldblatt–Thomason theorem and its Düntsch–Orłowska sufficiency counterpart.
- `Papers.arxiv_2309_00159.inducedBetweenness`, `Papers.arxiv_2309_00159.orderBetweenness`,
  `Papers.arxiv_2309_00159.IsStronglyAntisymmetric`, `Papers.arxiv_2309_00159.prop_B_from_SA`,
  `Papers.arxiv_2309_00159.prop_B_from_poset`,
  `Papers.arxiv_2309_00159.isStrongBetweennessRel_orderBetweenness`: natural ternary relations
  induced by binary relations, strong antisymmetry characterization, and partial/linear order
  betweenness.
- `Papers.arxiv_2309_00159.weakBetweennessFrameClass`,
  `Papers.arxiv_2309_00159.betweennessFrameClass`,
  `Papers.arxiv_2309_00159.strongBetweennessFrameClass`,
  `Papers.arxiv_2309_00159.intParityMap`, `Papers.arxiv_2309_00159.thm_BnotP`,
  `Papers.arxiv_2309_00159.discreteTwoBetw`, `Papers.arxiv_2309_00159.emptyUnitBetw`,
  `Papers.arxiv_2309_00159.constUnitMap`, `Papers.arxiv_2309_00159.thm_BnotS`: first-order
  definability of betweenness frame classes, the integer parity bounded-morphism counterexample
  refuting possibility definability, and the 2-to-1 co-bounded-morphism counterexample refuting
  sufficiency definability.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`), Section 4
  (`\label{sec:non-definability}`, lines 444–542):
  - Subsection 4.1 (`lines 448–476`): Definition 4.1 (`IsFirstSlotBoundedMorphism`,
    `IsFirstSlotCoBoundedMorphism`, `IsTernaryBoundedMorphism`, `IsTernaryCoBoundedMorphism`),
    Theorem 4.2 `\label{th:key-for-possibility}` (`th_key_for_possibility`), Theorem 4.3
    `\label{th:key-for-insufficiency}` (`th_key_for_insufficiency`,
    `th_key_for_insufficiency_goldblattThomason`, `th_key_for_insufficiency_unconditional`,
    `th_key_for_insufficiency_bundled`).
  - Subsection 4.2 (`lines 478–541`): binary-induced betweenness `B_R` (`inducedBetweenness`,
    `orderBetweenness`), Definition 4.4 (`IsStronglyAntisymmetric`), Proposition 4.5
    `\label{prop:B-from-SA}` (`prop_B_from_SA`), Corollary 4.6 `\label{prop:B-from-poset}`
    (`prop_B_from_poset`), Theorem 4.7 `\label{thm:BnotP}` (`thm_BnotP`, `thm_BnotP_bundled`),
    Theorem 4.8 (`thm_BnotS`, `thm_BnotS_bundled`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_00159

universe u v w

/-! ### Ternary frame bridge and bounded / co-bounded morphisms -/

section TernaryFrameBridge

/-- Embed a ternary relation `B : U → U → U → Prop` as a binary-modal frame over
`PolyadicModal.binaryArity.{0}`, placing the distinguished middle argument of `B` in the modal
output coordinate: `(xs, y) ↦ B (xs 0) y (xs 1)`. -/
def ternaryToModalFrame {U : Type w} (B : U → U → U → Prop) :
    PolyadicModal.Frame PolyadicModal.binaryArity.{0} U :=
  ⟨fun _ xs y ↦ B (xs 0) y (xs 1)⟩

lemma ternaryToModalFrame_def {U : Type w} (B : U → U → U → Prop) :
    ternaryToModalFrame B = ⟨fun _ xs y ↦ B (xs 0) y (xs 1)⟩ := Eq.refl _

@[simp, grind =] theorem ternaryToModalFrame_rel {U : Type w} (B : U → U → U → Prop)
    (i : PUnit.{1}) (xs : Fin (PolyadicModal.binaryArity.{0} i) → U) (y : U) :
    (ternaryToModalFrame B).rel i xs y ↔ B (xs 0) y (xs 1) := Iff.rfl

/-- Extract the middle-slot ternary relation `(x, y, z) ↦ F.rel PUnit.unit ![x, z] y` from a
binary-modal frame `F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} U`. -/
def modalToTernaryRel {U : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} U) (x y z : U) : Prop :=
  F.rel PUnit.unit ![x, z] y

lemma modalToTernaryRel_def {U : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} U) :
    modalToTernaryRel F = fun x y z ↦ F.rel PUnit.unit ![x, z] y := Eq.refl _

@[simp, grind =] theorem modalToTernaryRel_iff {U : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} U) (x y z : U) :
    modalToTernaryRel F x y z ↔ F.rel PUnit.unit ![x, z] y := Iff.rfl

/-- Extracting the ternary relation of `ternaryToModalFrame B` recovers `B`. -/
@[simp] theorem modalToTernaryRel_ternaryToModalFrame {U : Type w} (B : U → U → U → Prop) :
    modalToTernaryRel (ternaryToModalFrame B) = B := by
  funext x y z
  exact propext Iff.rfl

/-- Embedding `modalToTernaryRel F` back into `PolyadicModal.Frame` recovers `F`. -/
@[simp] theorem ternaryToModalFrame_modalToTernaryRel {U : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} U) :
    ternaryToModalFrame (modalToTernaryRel F) = F := by
  cases F with
  | mk rel =>
    rw [ternaryToModalFrame_def]
    congr
    funext i xs y
    cases i
    have hxs : ![xs 0, xs 1] = xs := by
      ext j; fin_cases j <;> rfl
    exact propext (by rw [modalToTernaryRel_iff, hxs]; rfl)

/-- Relational complementation of `ternaryToModalFrame B` corresponds to pointwise negation of
`B`. -/
@[simp] theorem ternaryToModalFrame_compl {U : Type w} (B : U → U → U → Prop) :
    (ternaryToModalFrame B).compl = ternaryToModalFrame (fun x y z ↦ ¬ B x y z) := by
  rw [PolyadicModal.Frame.compl_def, ternaryToModalFrame_def, ternaryToModalFrame_def]; rfl

/-- Relational complementation under `modalToTernaryRel` negates the extracted ternary
relation. -/
@[simp] theorem modalToTernaryRel_compl {U : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} U) :
    modalToTernaryRel F.compl = fun x y z ↦ ¬ modalToTernaryRel F x y z := by
  funext x y z
  exact propext
    (by rw [modalToTernaryRel_iff, PolyadicModal.Frame.compl_rel, modalToTernaryRel_iff])

/-- The polyadic possibility complex operator of `ternaryToModalFrame B` agrees with the
middle-slot possibility operator `possBetw B`. -/
theorem possComplexOp_ternaryToModalFrame {U : Type w} (B : U → U → U → Prop) (X Y : Set U) :
    BooleanAlgebra.possComplexOp ((ternaryToModalFrame B).rel PUnit.unit) ![X, Y] =
      possBetw B X Y := by
  ext u
  simp only [BooleanAlgebra.mem_possComplexOp_iff, ternaryToModalFrame_rel, mem_possBetw_iff]
  refine ⟨fun ⟨xs, hxs, hB⟩ ↦ ⟨xs 0, by simpa using hxs 0, xs 1, by simpa using hxs 1, hB⟩,
    fun ⟨x, hx, y, hy, hB⟩ ↦ ⟨![x, y], fun j ↦ ?_, hB⟩⟩
  fin_cases j <;> simp [hx, hy]

/-- The polyadic sufficiency complex operator of `ternaryToModalFrame B` agrees with the
middle-slot sufficiency operator `suffBetw B`. -/
theorem suffComplexOp_ternaryToModalFrame {U : Type w} (B : U → U → U → Prop) (X Y : Set U) :
    BooleanAlgebra.suffComplexOp ((ternaryToModalFrame B).rel PUnit.unit) ![X, Y] =
      suffBetw B X Y := by
  ext u
  simp only [BooleanAlgebra.mem_suffComplexOp_iff, ternaryToModalFrame_rel, mem_suffBetw_iff]
  refine ⟨fun h x hx y hy ↦ h ![x, y] (fun j ↦ by fin_cases j <;> simp [hx, hy]),
    fun h xs hxs ↦ h (xs 0) (by simpa using hxs 0) (xs 1) (by simpa using hxs 1)⟩

/-- Bounded morphism between 3-frames `(U, R)` and `(V, S)` in the first-slot convention: `f`
preserves `R` and satisfies `S (f w) x y → ∃ u v, f u = x ∧ f v = y ∧ R w u v`. -/
def IsFirstSlotBoundedMorphism {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) : Prop :=
  (∀ x y z : U, R x y z → S (f x) (f y) (f z)) ∧
    (∀ (w : U) (x y : V), S (f w) x y → ∃ u v : U, f u = x ∧ f v = y ∧ R w u v)

lemma isFirstSlotBoundedMorphism_def {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) :
    IsFirstSlotBoundedMorphism R S f =
      ((∀ x y z : U, R x y z → S (f x) (f y) (f z)) ∧
        (∀ (w : U) (x y : V), S (f w) x y → ∃ u v : U, f u = x ∧ f v = y ∧ R w u v)) := Eq.refl _

@[simp, grind =] theorem isFirstSlotBoundedMorphism_iff {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsFirstSlotBoundedMorphism R S f ↔
      (∀ x y z : U, R x y z → S (f x) (f y) (f z)) ∧
        (∀ (w : U) (x y : V), S (f w) x y → ∃ u v : U, f u = x ∧ f v = y ∧ R w u v) := Iff.rfl

/-- Co-bounded morphism between 3-frames `(U, R)` and `(V, S)` in the first-slot convention:
`f` is a first-slot bounded morphism between the complementary 3-frames `(U, ¬ R)` and `(V, ¬ S)`.
-/
def IsFirstSlotCoBoundedMorphism {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) : Prop :=
  (∀ x y z : U, ¬ R x y z → ¬ S (f x) (f y) (f z)) ∧
    (∀ (w : U) (x y : V), ¬ S (f w) x y → ∃ u v : U, f u = x ∧ f v = y ∧ ¬ R w u v)

lemma isFirstSlotCoBoundedMorphism_def {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) :
    IsFirstSlotCoBoundedMorphism R S f =
      ((∀ x y z : U, ¬ R x y z → ¬ S (f x) (f y) (f z)) ∧
        (∀ (w : U) (x y : V), ¬ S (f w) x y → ∃ u v : U, f u = x ∧ f v = y ∧ ¬ R w u v)) :=
  Eq.refl _

@[simp, grind =] theorem isFirstSlotCoBoundedMorphism_iff {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsFirstSlotCoBoundedMorphism R S f ↔
      (∀ x y z : U, ¬ R x y z → ¬ S (f x) (f y) (f z)) ∧
        (∀ (w : U) (x y : V), ¬ S (f w) x y → ∃ u v : U, f u = x ∧ f v = y ∧ ¬ R w u v) := Iff.rfl

/-- A map is a first-slot co-bounded morphism from `R` to `S` iff it is a first-slot bounded
morphism between their relational complements. -/
theorem isFirstSlotCoBoundedMorphism_iff_compl {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsFirstSlotCoBoundedMorphism R S f ↔
      IsFirstSlotBoundedMorphism (fun x y z ↦ ¬ R x y z) (fun x y z ↦ ¬ S x y z) f := Iff.rfl

/-- Bounded morphism between 3-frames `(U, R)` and `(V, S)` with the middle argument distinguished
(matching betweenness frames): `f` preserves `R` and satisfies
`S u (f w) v → ∃ y z, f y = u ∧ f z = v ∧ R y w z`. -/
def IsTernaryBoundedMorphism {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) : Prop :=
  (∀ x y z : U, R x y z → S (f x) (f y) (f z)) ∧
    (∀ (w : U) (u v : V), S u (f w) v → ∃ y z : U, f y = u ∧ f z = v ∧ R y w z)

lemma isTernaryBoundedMorphism_def {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) :
    IsTernaryBoundedMorphism R S f =
      ((∀ x y z : U, R x y z → S (f x) (f y) (f z)) ∧
        (∀ (w : U) (u v : V), S u (f w) v → ∃ y z : U, f y = u ∧ f z = v ∧ R y w z)) := Eq.refl _

@[simp, grind =] theorem isTernaryBoundedMorphism_iff {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsTernaryBoundedMorphism R S f ↔
      (∀ x y z : U, R x y z → S (f x) (f y) (f z)) ∧
        (∀ (w : U) (u v : V), S u (f w) v → ∃ y z : U, f y = u ∧ f z = v ∧ R y w z) := Iff.rfl

/-- Co-bounded morphism between 3-frames `(U, R)` and `(V, S)` with the middle argument
distinguished: `f` preserves `¬ R` and satisfies
`¬ S u (f w) v → ∃ y z, f y = u ∧ f z = v ∧ ¬ R y w z`. -/
def IsTernaryCoBoundedMorphism {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) : Prop :=
  (∀ x y z : U, ¬ R x y z → ¬ S (f x) (f y) (f z)) ∧
    (∀ (w : U) (u v : V), ¬ S u (f w) v → ∃ y z : U, f y = u ∧ f z = v ∧ ¬ R y w z)

lemma isTernaryCoBoundedMorphism_def {U : Type u} {V : Type v}
    (R : U → U → U → Prop) (S : V → V → V → Prop) (f : U → V) :
    IsTernaryCoBoundedMorphism R S f =
      ((∀ x y z : U, ¬ R x y z → ¬ S (f x) (f y) (f z)) ∧
        (∀ (w : U) (u v : V), ¬ S u (f w) v → ∃ y z : U, f y = u ∧ f z = v ∧ ¬ R y w z)) :=
  Eq.refl _

@[simp, grind =] theorem isTernaryCoBoundedMorphism_iff {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsTernaryCoBoundedMorphism R S f ↔
      (∀ x y z : U, ¬ R x y z → ¬ S (f x) (f y) (f z)) ∧
        (∀ (w : U) (u v : V), ¬ S u (f w) v → ∃ y z : U, f y = u ∧ f z = v ∧ ¬ R y w z) := Iff.rfl

/-- A map is a middle-slot ternary co-bounded morphism iff it is a middle-slot ternary bounded
morphism between the complementary ternary relations. -/
theorem isTernaryCoBoundedMorphism_iff_compl {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsTernaryCoBoundedMorphism R S f ↔
      IsTernaryBoundedMorphism (fun x y z ↦ ¬ R x y z) (fun x y z ↦ ¬ S x y z) f := Iff.rfl

/-- Coordinate-swap equivalence between middle-slot `IsTernaryBoundedMorphism` and first-slot
`IsFirstSlotBoundedMorphism`. -/
theorem isTernaryBoundedMorphism_iff_firstSlot_swap {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsTernaryBoundedMorphism R S f ↔
      IsFirstSlotBoundedMorphism (fun y x z ↦ R x y z) (fun y x z ↦ S x y z) f := by
  rw [isTernaryBoundedMorphism_iff, isFirstSlotBoundedMorphism_iff]
  exact ⟨fun ⟨hf, hb⟩ ↦ ⟨fun y x z h ↦ hf x y z h, hb⟩,
    fun ⟨hf, hb⟩ ↦ ⟨fun x y z h ↦ hf y x z h, hb⟩⟩

/-- Coordinate-swap equivalence between first-slot `IsFirstSlotBoundedMorphism` and middle-slot
`IsTernaryBoundedMorphism`. -/
theorem isFirstSlotBoundedMorphism_iff_ternary_swap {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsFirstSlotBoundedMorphism R S f ↔
      IsTernaryBoundedMorphism (fun x y z ↦ R y x z) (fun x y z ↦ S y x z) f := by
  rw [isTernaryBoundedMorphism_iff_firstSlot_swap]

/-- Coordinate-swap equivalence between middle-slot `IsTernaryCoBoundedMorphism` and first-slot
`IsFirstSlotCoBoundedMorphism`. -/
theorem isTernaryCoBoundedMorphism_iff_firstSlot_swap {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsTernaryCoBoundedMorphism R S f ↔
      IsFirstSlotCoBoundedMorphism (fun y x z ↦ R x y z) (fun y x z ↦ S x y z) f := by
  rw [isTernaryCoBoundedMorphism_iff_compl, isFirstSlotCoBoundedMorphism_iff_compl]
  exact isTernaryBoundedMorphism_iff_firstSlot_swap

/-- Middle-slot `IsTernaryBoundedMorphism R S f` agrees with
`PolyadicModal.Frame.IsBoundedMorphism` on `ternaryToModalFrame`. -/
theorem isTernaryBoundedMorphism_iff_modal {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsTernaryBoundedMorphism R S f ↔
      (ternaryToModalFrame R).IsBoundedMorphism (ternaryToModalFrame S) f := by
  rw [isTernaryBoundedMorphism_iff, PolyadicModal.Frame.isBoundedMorphism_iff]
  constructor
  · rintro ⟨hforth, hback⟩
    refine ⟨fun _ xs w hR ↦ hforth (xs 0) w (xs 1) hR, fun _ ys w hS ↦ ?_⟩
    obtain ⟨y, z, hy, hz, hR⟩ := hback w (ys 0) (ys 1) hS
    refine ⟨![y, z], fun j ↦ ?_, hR⟩
    fin_cases j <;> simp [hy, hz]
  · rintro ⟨hforth, hback⟩
    refine ⟨fun x y z hR ↦ hforth PUnit.unit ![x, z] y hR, fun w u v hS ↦ ?_⟩
    obtain ⟨xs, hxs, hR⟩ := hback PUnit.unit ![u, v] w hS
    exact ⟨xs 0, xs 1, by simpa using hxs 0, by simpa using hxs 1, hR⟩

/-- Middle-slot `IsTernaryCoBoundedMorphism R S f` agrees with
`PolyadicModal.Frame.IsCoBoundedMorphism` on `ternaryToModalFrame`. -/
theorem isTernaryCoBoundedMorphism_iff_modal {U : Type u} {V : Type v}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V} :
    IsTernaryCoBoundedMorphism R S f ↔
      (ternaryToModalFrame R).IsCoBoundedMorphism (ternaryToModalFrame S) f := by
  rw [isTernaryCoBoundedMorphism_iff_compl, isTernaryBoundedMorphism_iff_modal,
    PolyadicModal.Frame.isCoBoundedMorphism_iff_compl, ternaryToModalFrame_compl,
    ternaryToModalFrame_compl]

end TernaryFrameBridge

/-! ### Polyadic Goldblatt–Thomason and sufficiency definability criteria -/

section GoldblattThomasonBridge

/-- Polyadic Goldblatt–Thomason characterization of possibility-definable elementary classes of
nonempty frames: a first-order definable class `C` is possibility definable iff it is closed under
surjective bounded morphic images, nonempty generated subframes, nonempty indexed disjoint unions,
and reflects ultrafilter extensions. -/
theorem th_key_for_possibility {I : Type u} {τ : I → ℕ}
    {C : Set (PolyadicModal.NonemptyBundledFrame.{u, max u w} τ)}
    (hFO : PolyadicModal.IsFirstOrderDefinable C) :
    PolyadicModal.IsModalDefinable C ↔
      PolyadicModal.ClosedUnderBoundedImages C ∧
      PolyadicModal.ClosedUnderGeneratedSubframes C ∧
      PolyadicModal.ClosedUnderDisjointUnions C ∧
      PolyadicModal.ReflectsUltrafilterExt C :=
  PolyadicModal.isModalDefinable_iff_goldblattThomason hFO

/-- Düntsch–Orłowska sufficiency–complement theorem for first-order definable classes of nonempty
frames: `complNonemptyClass C` remains first-order definable, and `C` is sufficiency definable iff
`complNonemptyClass C` is possibility definable. -/
theorem th_key_for_insufficiency {I : Type u} {τ : I → ℕ}
    {C : Set (PolyadicModal.NonemptyBundledFrame.{u, w} τ)}
    (hFO : PolyadicModal.IsFirstOrderDefinable C) :
    PolyadicModal.IsFirstOrderDefinable (PolyadicModal.complNonemptyClass C) ∧
      (PolyadicModal.IsSufficiencyModalDefinable C ↔
        PolyadicModal.IsModalDefinable (PolyadicModal.complNonemptyClass C)) :=
  ⟨hFO.complNonemptyClass, PolyadicModal.isSufficiencyModalDefinable_iff_complNonemptyClass⟩

/-- Combined Goldblatt–Thomason characterization for first-order definable sufficiency classes via
the closure conditions on `complNonemptyClass C`. -/
theorem th_key_for_insufficiency_goldblattThomason {I : Type u} {τ : I → ℕ}
    {C : Set (PolyadicModal.NonemptyBundledFrame.{u, max u w} τ)}
    (hFO : PolyadicModal.IsFirstOrderDefinable C) :
    PolyadicModal.IsSufficiencyModalDefinable C ↔
      PolyadicModal.ClosedUnderBoundedImages (PolyadicModal.complNonemptyClass C) ∧
      PolyadicModal.ClosedUnderGeneratedSubframes (PolyadicModal.complNonemptyClass C) ∧
      PolyadicModal.ClosedUnderDisjointUnions (PolyadicModal.complNonemptyClass C) ∧
      PolyadicModal.ReflectsUltrafilterExt (PolyadicModal.complNonemptyClass C) := by
  obtain ⟨hFOc, hiff⟩ := th_key_for_insufficiency hFO
  exact hiff.trans (th_key_for_possibility hFOc)

/-- Unconditional equivalence between sufficiency definability of `C` and possibility definability
of `complNonemptyClass C` on nonempty bundled polyadic frames. -/
theorem th_key_for_insufficiency_unconditional {I : Type u} {τ : I → ℕ}
    {C : Set (PolyadicModal.NonemptyBundledFrame.{u, w} τ)} :
    PolyadicModal.IsSufficiencyModalDefinable C ↔
      PolyadicModal.IsModalDefinable (PolyadicModal.complNonemptyClass C) :=
  PolyadicModal.isSufficiencyModalDefinable_iff_complNonemptyClass

/-- Unconditional equivalence between sufficiency definability of `C` and possibility definability
of `complClass C` on arbitrary bundled polyadic frames. -/
theorem th_key_for_insufficiency_bundled {I : Type u} {τ : I → ℕ}
    {C : Set (PolyadicModal.BundledFrame.{u, w} τ)} :
    PolyadicModal.IsSufficiencyDefinable C ↔
      PolyadicModal.IsPossibilityDefinable (PolyadicModal.complClass C) :=
  PolyadicModal.isSufficiencyDefinable_iff_complClass

end GoldblattThomasonBridge

/-! ### Betweenness induced by binary relations and strong antisymmetry -/

section BinaryInducedBetweenness

/-- Natural ternary relation `B_R` on `U` induced by a binary relation `R`:
`B_R(x, y, z) ↔ (R x y ∧ R y z) ∨ (R z y ∧ R y x)`. -/
def inducedBetweenness {U : Type*} (R : U → U → Prop) (x y z : U) : Prop :=
  (R x y ∧ R y z) ∨ (R z y ∧ R y x)

lemma inducedBetweenness_def {U : Type*} (R : U → U → Prop) :
    inducedBetweenness R = fun x y z ↦ (R x y ∧ R y z) ∨ (R z y ∧ R y x) := Eq.refl _

@[simp, grind =] theorem inducedBetweenness_iff {U : Type*} {R : U → U → Prop} {x y z : U} :
    inducedBetweenness R x y z ↔ (R x y ∧ R y z) ∨ (R z y ∧ R y x) := Iff.rfl

/-- Ternary betweenness relation `B_≤` induced by the order relation `(· ≤ ·)` on `U`. -/
def orderBetweenness (U : Type*) [LE U] (x y z : U) : Prop :=
  inducedBetweenness (· ≤ ·) x y z

lemma orderBetweenness_def (U : Type*) [LE U] :
    orderBetweenness U = inducedBetweenness (U := U) (· ≤ ·) := Eq.refl _

@[simp, grind =] theorem orderBetweenness_iff {U : Type*} [LE U] {x y z : U} :
    orderBetweenness U x y z ↔ (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x) := Iff.rfl

/-- Strong antisymmetry of a binary relation `R` on `U`:
`∀ x y z, R x y → R y z → R z x → y = z`. -/
def IsStronglyAntisymmetric {U : Type*} (R : U → U → Prop) : Prop :=
  ∀ x y z : U, R x y → R y z → R z x → y = z

lemma isStronglyAntisymmetric_def {U : Type*} (R : U → U → Prop) :
    IsStronglyAntisymmetric R = (∀ x y z : U, R x y → R y z → R z x → y = z) := Eq.refl _

@[simp, grind =] theorem isStronglyAntisymmetric_iff {U : Type*} {R : U → U → Prop} :
    IsStronglyAntisymmetric R ↔ ∀ x y z : U, R x y → R y z → R z x → y = z := Iff.rfl

/-- Every reflexive strongly antisymmetric binary relation is antisymmetric. -/
theorem IsStronglyAntisymmetric.antisymm {U : Type*} {R : U → U → Prop}
    (hSA : IsStronglyAntisymmetric R) (hRefl : Std.Refl R) {x y : U}
    (hxy : R x y) (hyx : R y x) : x = y :=
  (hSA x y x hxy hyx (hRefl.refl x)).symm

/-- A reflexive binary relation `R` on `U` is strongly antisymmetric if and only if
`inducedBetweenness R` is a betweenness relation. -/
theorem prop_B_from_SA {U : Type*} {R : U → U → Prop} (hRefl : Std.Refl R) :
    IsStronglyAntisymmetric R ↔ IsBetweennessRel (inducedBetweenness R) := by
  rw [isStronglyAntisymmetric_iff, isBetweennessRel_iff, bt0_iff, bt1_iff, bt2_iff, bt3_iff]
  constructor
  · intro hSA
    have hAnti : ∀ x y : U, R x y → R y x → x = y :=
      fun x y hxy hyx ↦ (hSA x y x hxy hyx (hRefl.refl x)).symm
    refine ⟨fun a ↦ Or.inl ⟨hRefl.refl a, hRefl.refl a⟩, fun a b c h ↦ h.symm, ?_, ?_⟩
    · rintro a b c (⟨hab, _⟩ | ⟨_, hba⟩)
      · exact Or.inl ⟨hRefl.refl a, hab⟩
      · exact Or.inr ⟨hba, hRefl.refl a⟩
    · rintro a b c (⟨hab, hbc⟩ | ⟨hcb, hba⟩) (⟨hac, hcb'⟩ | ⟨hbc', hca⟩)
      · exact hAnti b c hbc hcb'
      · exact hSA a b c hab hbc hca
      · exact (hSA a c b hac hcb hba).symm
      · exact hAnti b c hbc' hcb
  · intro ⟨_, _, _, hBT3⟩ x y z hxy hyz hzx
    exact hBT3 x y z (Or.inl ⟨hxy, hyz⟩) (Or.inr ⟨hyz, hzx⟩)

/-- Every partial order relation `(· ≤ ·)` on `U` is strongly antisymmetric. -/
theorem isStronglyAntisymmetric_le (U : Type*) [PartialOrder U] :
    IsStronglyAntisymmetric ((· ≤ ·) : U → U → Prop) :=
  fun _ _ _ hxy hyz hzx ↦ le_antisymm hyz (hzx.trans hxy)

/-- For any partial order `U`, `orderBetweenness U` is a betweenness relation. -/
theorem prop_B_from_poset (U : Type*) [PartialOrder U] :
    IsBetweennessRel (orderBetweenness U) :=
  (prop_B_from_SA (U := U) (R := (· ≤ ·)) ⟨le_refl⟩).mp (isStronglyAntisymmetric_le U)

/-- Relational form of poset-induced betweenness: any reflexive, transitive, antisymmetric binary
relation `R` on `U` induces a betweenness relation `inducedBetweenness R`. -/
theorem prop_B_from_poset_rel {U : Type*} (R : U → U → Prop) [IsPartialOrder U R] :
    IsBetweennessRel (inducedBetweenness R) := by
  refine (prop_B_from_SA ⟨fun x ↦ refl_of R x⟩).mp fun x y z hxy hyz hzx ↦ ?_
  exact antisymm (r := R) hyz (_root_.trans hzx hxy)

/-- For any linear order `U`, `orderBetweenness U` is a strong betweenness relation. -/
theorem isStrongBetweennessRel_orderBetweenness (U : Type*) [LinearOrder U] :
    IsStrongBetweennessRel (orderBetweenness U) := by
  have hB := isBetweennessRel_iff.mp (prop_B_from_poset U)
  rw [isStrongBetweennessRel_iff]
  refine ⟨hB.1, hB.2.1, ?_, hB.2.2.2⟩
  rw [bt2s_iff]
  intro a b
  exact (le_total a b).elim (fun hab ↦ Or.inl ⟨le_rfl, hab⟩) (fun hba ↦ Or.inr ⟨hba, le_rfl⟩)

end BinaryInducedBetweenness

/-! ### Elementary frame classes of weak, standard, and strong betweenness frames -/

section BetweennessFrameClasses

/-- Class of nonempty bundled binary-modal frames whose middle-slot ternary relation is a weak
betweenness relation. -/
def weakBetweennessFrameClass :
    Set (PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0}) :=
  {B | IsWeakBetweennessRel (modalToTernaryRel B.toFrame)}

lemma weakBetweennessFrameClass_def :
    weakBetweennessFrameClass.{w} =
      {B : PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0} |
        IsWeakBetweennessRel (modalToTernaryRel B.toFrame)} := Eq.refl _

@[simp, grind =] theorem mem_weakBetweennessFrameClass_iff
    {B : PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0}} :
    B ∈ weakBetweennessFrameClass.{w} ↔ IsWeakBetweennessRel (modalToTernaryRel B.toFrame) :=
  Iff.rfl

/-- Class of nonempty bundled binary-modal frames whose middle-slot ternary relation is a
betweenness relation. -/
def betweennessFrameClass :
    Set (PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0}) :=
  {B | IsBetweennessRel (modalToTernaryRel B.toFrame)}

lemma betweennessFrameClass_def :
    betweennessFrameClass.{w} =
      {B : PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0} |
        IsBetweennessRel (modalToTernaryRel B.toFrame)} := Eq.refl _

@[simp, grind =] theorem mem_betweennessFrameClass_iff
    {B : PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0}} :
    B ∈ betweennessFrameClass.{w} ↔ IsBetweennessRel (modalToTernaryRel B.toFrame) := Iff.rfl

/-- Class of nonempty bundled binary-modal frames whose middle-slot ternary relation is a strong
betweenness relation. -/
def strongBetweennessFrameClass :
    Set (PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0}) :=
  {B | IsStrongBetweennessRel (modalToTernaryRel B.toFrame)}

lemma strongBetweennessFrameClass_def :
    strongBetweennessFrameClass.{w} =
      {B : PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0} |
        IsStrongBetweennessRel (modalToTernaryRel B.toFrame)} := Eq.refl _

@[simp, grind =] theorem mem_strongBetweennessFrameClass_iff
    {B : PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0}} :
    B ∈ strongBetweennessFrameClass.{w} ↔ IsStrongBetweennessRel (modalToTernaryRel B.toFrame) :=
  Iff.rfl

/-- Class of bundled binary-modal frames (possibly empty) whose middle-slot ternary relation is a
weak betweenness relation. -/
def weakBetweennessBundledClass :
    Set (PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0}) :=
  {B | IsWeakBetweennessRel (modalToTernaryRel B.toFrame)}

lemma weakBetweennessBundledClass_def :
    weakBetweennessBundledClass.{w} =
      {B : PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0} |
        IsWeakBetweennessRel (modalToTernaryRel B.toFrame)} := Eq.refl _

@[simp, grind =] theorem mem_weakBetweennessBundledClass_iff
    {B : PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0}} :
    B ∈ weakBetweennessBundledClass.{w} ↔ IsWeakBetweennessRel (modalToTernaryRel B.toFrame) :=
  Iff.rfl

/-- Class of bundled binary-modal frames (possibly empty) whose middle-slot ternary relation is a
betweenness relation. -/
def betweennessBundledClass :
    Set (PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0}) :=
  {B | IsBetweennessRel (modalToTernaryRel B.toFrame)}

lemma betweennessBundledClass_def :
    betweennessBundledClass.{w} =
      {B : PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0} |
        IsBetweennessRel (modalToTernaryRel B.toFrame)} := Eq.refl _

@[simp, grind =] theorem mem_betweennessBundledClass_iff
    {B : PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0}} :
    B ∈ betweennessBundledClass.{w} ↔ IsBetweennessRel (modalToTernaryRel B.toFrame) := Iff.rfl

/-- Class of bundled binary-modal frames (possibly empty) whose middle-slot ternary relation is a
strong betweenness relation. -/
def strongBetweennessBundledClass :
    Set (PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0}) :=
  {B | IsStrongBetweennessRel (modalToTernaryRel B.toFrame)}

lemma strongBetweennessBundledClass_def :
    strongBetweennessBundledClass.{w} =
      {B : PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0} |
        IsStrongBetweennessRel (modalToTernaryRel B.toFrame)} := Eq.refl _

@[simp, grind =] theorem mem_strongBetweennessBundledClass_iff
    {B : PolyadicModal.BundledFrame.{0, w} PolyadicModal.binaryArity.{0}} :
    B ∈ strongBetweennessBundledClass.{w} ↔
      IsStrongBetweennessRel (modalToTernaryRel B.toFrame) := Iff.rfl

private abbrev betwLang : FirstOrder.Language.{0, 0} :=
  FirstOrder.Language.polyadicFrameLanguage PolyadicModal.binaryArity.{0}

private def foBetwAtom {n : ℕ} (tx ty tz : betwLang.Term (Empty ⊕ Fin n)) :
    betwLang.BoundedFormula Empty n :=
  FirstOrder.Language.Relations.boundedFormula ⟨PUnit.unit, rfl⟩ ![tx, tz, ty]

private lemma realize_foBetwAtom {W : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} W) {n : ℕ}
    (tx ty tz : betwLang.Term (Empty ⊕ Fin n)) (xs : Fin n → W) :
    @FirstOrder.Language.BoundedFormula.Realize _ W F.toStructure Empty n
        (foBetwAtom tx ty tz) default xs ↔
      modalToTernaryRel F
        (@FirstOrder.Language.Term.realize _ W F.toStructure _ (Sum.elim default xs) tx)
        (@FirstOrder.Language.Term.realize _ W F.toStructure _ (Sum.elim default xs) ty)
        (@FirstOrder.Language.Term.realize _ W F.toStructure _ (Sum.elim default xs) tz) := by
  let _ := F.toStructure
  rw [foBetwAtom, FirstOrder.Language.BoundedFormula.realize_rel]
  let vx := tx.realize (Sum.elim default xs)
  let vy := ty.realize (Sum.elim default xs)
  let vz := tz.realize (Sum.elim default xs)
  have hts : (fun k : Fin 3 ↦ (![tx, tz, ty] k).realize (Sum.elim default xs)) =
      Fin.snoc ![vx, vz] vy := by
    ext k; fin_cases k <;> rfl
  rw [hts, PolyadicModal.Frame.toStructure_relMap_snoc F PUnit.unit ![vx, vz] vy,
    modalToTernaryRel_iff]

private def foBT0 : betwLang.Sentence :=
  (foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 0)) (.var (Sum.inr 0))).all

private def foBT1 : betwLang.Sentence :=
  ((foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))).imp
    (foBetwAtom (.var (Sum.inr 2)) (.var (Sum.inr 1)) (.var (Sum.inr 0)))).all.all.all

private def foBT2 : betwLang.Sentence :=
  ((foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))).imp
    (foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 0)) (.var (Sum.inr 1)))).all.all.all

private def foBT3 : betwLang.Sentence :=
  ((foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))).imp
    ((foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 2)) (.var (Sum.inr 1))).imp
      (FirstOrder.Language.Term.bdEqual (.var (Sum.inr 1)) (.var (Sum.inr 2))))).all.all.all

private def foBTW : betwLang.Sentence :=
  ((foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 0))).imp
    (FirstOrder.Language.Term.bdEqual (.var (Sum.inr 0)) (.var (Sum.inr 1)))).all.all

private def foBT2s : betwLang.Sentence :=
  (foBetwAtom (.var (Sum.inr 0)) (.var (Sum.inr 0)) (.var (Sum.inr 1))).all.all

private lemma realize_foBT0_iff {W : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} W) :
    @FirstOrder.Language.Sentence.Realize _ W F.toStructure foBT0 ↔
      BT0 (modalToTernaryRel F) := by
  let _ := F.toStructure
  rw [bt0_iff, foBT0, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all]
  refine forall_congr' fun a ↦ ?_
  rw [realize_foBetwAtom]
  simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  rfl

private lemma realize_foBT1_iff {W : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} W) :
    @FirstOrder.Language.Sentence.Realize _ W F.toStructure foBT1 ↔
      BT1 (modalToTernaryRel F) := by
  let _ := F.toStructure
  rw [bt1_iff, foBT1, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  simp only [FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦ ?_
  rw [realize_foBetwAtom, realize_foBetwAtom]
  simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  rfl

private lemma realize_foBT2_iff {W : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} W) :
    @FirstOrder.Language.Sentence.Realize _ W F.toStructure foBT2 ↔
      BT2 (modalToTernaryRel F) := by
  let _ := F.toStructure
  rw [bt2_iff, foBT2, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  simp only [FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦ ?_
  rw [realize_foBetwAtom, realize_foBetwAtom]
  simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  rfl

private lemma realize_foBT3_iff {W : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} W) :
    @FirstOrder.Language.Sentence.Realize _ W F.toStructure foBT3 ↔
      BT3 (modalToTernaryRel F) := by
  let _ := F.toStructure
  rw [bt3_iff, foBT3, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  simp only [FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_bdEqual]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦ ?_
  rw [realize_foBetwAtom, realize_foBetwAtom]
  simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  rfl

private lemma realize_foBTW_iff {W : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} W) :
    @FirstOrder.Language.Sentence.Realize _ W F.toStructure foBTW ↔
      BTW (modalToTernaryRel F) := by
  let _ := F.toStructure
  rw [btw_iff, foBTW, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  simp only [FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_bdEqual]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  rw [realize_foBetwAtom]
  simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  rfl

private lemma realize_foBT2s_iff {W : Type w}
    (F : PolyadicModal.Frame PolyadicModal.binaryArity.{0} W) :
    @FirstOrder.Language.Sentence.Realize _ W F.toStructure foBT2s ↔
      BT2s (modalToTernaryRel F) := by
  let _ := F.toStructure
  rw [bt2s_iff, foBT2s, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  simp only [FirstOrder.Language.BoundedFormula.realize_all]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  rw [realize_foBetwAtom]
  simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  rfl

/-- `weakBetweennessFrameClass` is first-order definable over `polyadicFrameLanguage binaryArity`.
-/
theorem isFirstOrderDefinable_weakBetweennessFrameClass :
    PolyadicModal.IsFirstOrderDefinable (weakBetweennessFrameClass.{w}) := by
  rw [PolyadicModal.isFirstOrderDefinable_iff]
  refine ⟨{foBT0, foBT1, foBT2, foBTW}, ?_⟩
  ext B
  let _ := B.toFrame.toStructure
  simp only [mem_weakBetweennessFrameClass_iff, isWeakBetweennessRel_iff, Set.mem_ofPred_eq,
    FirstOrder.Language.Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, realize_foBT0_iff, realize_foBT1_iff, realize_foBT2_iff,
    realize_foBTW_iff]

/-- `betweennessFrameClass` is first-order definable over `polyadicFrameLanguage binaryArity`. -/
theorem isFirstOrderDefinable_betweennessFrameClass :
    PolyadicModal.IsFirstOrderDefinable (betweennessFrameClass.{w}) := by
  rw [PolyadicModal.isFirstOrderDefinable_iff]
  refine ⟨{foBT0, foBT1, foBT2, foBT3}, ?_⟩
  ext B
  let _ := B.toFrame.toStructure
  simp only [mem_betweennessFrameClass_iff, isBetweennessRel_iff, Set.mem_ofPred_eq,
    FirstOrder.Language.Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, realize_foBT0_iff, realize_foBT1_iff, realize_foBT2_iff,
    realize_foBT3_iff]

/-- `strongBetweennessFrameClass` is first-order definable over
`polyadicFrameLanguage binaryArity`. -/
theorem isFirstOrderDefinable_strongBetweennessFrameClass :
    PolyadicModal.IsFirstOrderDefinable (strongBetweennessFrameClass.{w}) := by
  rw [PolyadicModal.isFirstOrderDefinable_iff]
  refine ⟨{foBT0, foBT1, foBT2s, foBT3}, ?_⟩
  ext B
  let _ := B.toFrame.toStructure
  simp only [mem_strongBetweennessFrameClass_iff, isStrongBetweennessRel_iff, Set.mem_ofPred_eq,
    FirstOrder.Language.Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, realize_foBT0_iff, realize_foBT1_iff, realize_foBT2s_iff,
    realize_foBT3_iff]

end BetweennessFrameClasses

/-! ### Non-definability of weak betweenness and betweenness frame classes -/

section NonDefinabilityTheorems

private def uliftTernary {U : Type} (R : U → U → U → Prop) (x y z : ULift.{w} U) : Prop :=
  R x.down y.down z.down

private def uliftMap {U V : Type} (f : U → V) (x : ULift.{w} U) : ULift.{w} V :=
  ULift.up (f x.down)

private lemma isWeakBetweennessRel_uliftTernary_iff {U : Type} {R : U → U → U → Prop} :
    IsWeakBetweennessRel (uliftTernary.{w} R) ↔ IsWeakBetweennessRel R := by
  simp only [isWeakBetweennessRel_iff, bt0_iff, bt1_iff, bt2_iff, btw_iff, uliftTernary,
    ULift.forall, ULift.ext_iff]

private lemma isBetweennessRel_uliftTernary_iff {U : Type} {R : U → U → U → Prop} :
    IsBetweennessRel (uliftTernary.{w} R) ↔ IsBetweennessRel R := by
  simp only [isBetweennessRel_iff, bt0_iff, bt1_iff, bt2_iff, bt3_iff, uliftTernary,
    ULift.forall, ULift.ext_iff]

private lemma isStrongBetweennessRel_uliftTernary_iff {U : Type} {R : U → U → U → Prop} :
    IsStrongBetweennessRel (uliftTernary.{w} R) ↔ IsStrongBetweennessRel R := by
  simp only [isStrongBetweennessRel_iff, bt0_iff, bt1_iff, bt2s_iff, bt3_iff, uliftTernary,
    ULift.forall, ULift.ext_iff]

private lemma surjective_uliftMap {U V : Type} {f : U → V} (hf : Function.Surjective f) :
    Function.Surjective (uliftMap.{w} f) := by
  rintro ⟨v⟩
  obtain ⟨u, rfl⟩ := hf v
  exact ⟨ULift.up u, rfl⟩

private lemma isTernaryBoundedMorphism_uliftMap {U V : Type}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V}
    (hf : IsTernaryBoundedMorphism R S f) :
    IsTernaryBoundedMorphism (uliftTernary.{w} R) (uliftTernary.{w} S) (uliftMap.{w} f) := by
  rw [isTernaryBoundedMorphism_iff] at hf ⊢
  refine ⟨fun x y z h ↦ hf.1 x.down y.down z.down h, fun w u v h ↦ ?_⟩
  obtain ⟨y, z, hy, hz, hR⟩ := hf.2 w.down u.down v.down h
  exact ⟨ULift.up y, ULift.up z, congrArg ULift.up hy, congrArg ULift.up hz, hR⟩

private lemma isTernaryCoBoundedMorphism_uliftMap {U V : Type}
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V}
    (hf : IsTernaryCoBoundedMorphism R S f) :
    IsTernaryCoBoundedMorphism (uliftTernary.{w} R) (uliftTernary.{w} S) (uliftMap.{w} f) := by
  rw [isTernaryCoBoundedMorphism_iff_compl] at hf ⊢
  exact isTernaryBoundedMorphism_uliftMap hf

private def mkUliftNonemptyFrame {U : Type} [Nonempty U] (R : U → U → U → Prop) :
    PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0} :=
  ⟨ULift.{w} U, inferInstance, ternaryToModalFrame (uliftTernary.{w} R)⟩

private lemma not_closedUnderBoundedImages_of_ulift_witness
    {C : Set (PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0})}
    {U V : Type} [Nonempty U] [Nonempty V]
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V}
    (hsurj : Function.Surjective f)
    (hBM : IsTernaryBoundedMorphism R S f)
    (hmem : mkUliftNonemptyFrame.{w} R ∈ C)
    (hnot : mkUliftNonemptyFrame.{w} S ∉ C) :
    ¬ PolyadicModal.ClosedUnderBoundedImages C := by
  rw [PolyadicModal.closedUnderBoundedImages_iff]
  intro hClosed
  have hMod : (mkUliftNonemptyFrame.{w} R).toFrame.IsBoundedMorphism
      (mkUliftNonemptyFrame.{w} S).toFrame (uliftMap.{w} f) :=
    isTernaryBoundedMorphism_iff_modal.mp (isTernaryBoundedMorphism_uliftMap hBM)
  exact hnot (hClosed (uliftMap.{w} f) (surjective_uliftMap hsurj) hMod hmem)

private lemma not_closedUnderBoundedImages_compl_of_ulift_witness
    {C : Set (PolyadicModal.NonemptyBundledFrame.{0, w} PolyadicModal.binaryArity.{0})}
    {U V : Type} [Nonempty U] [Nonempty V]
    {R : U → U → U → Prop} {S : V → V → V → Prop} {f : U → V}
    (hsurj : Function.Surjective f)
    (hCoBM : IsTernaryCoBoundedMorphism R S f)
    (hmem : mkUliftNonemptyFrame.{w} R ∈ C)
    (hnot : mkUliftNonemptyFrame.{w} S ∉ C) :
    ¬ PolyadicModal.ClosedUnderBoundedImages (PolyadicModal.complNonemptyClass C) := by
  rw [PolyadicModal.closedUnderBoundedImages_iff]
  intro hClosed
  let B₁ := mkUliftNonemptyFrame.{w} R
  let B₂ := mkUliftNonemptyFrame.{w} S
  have hCoMod : B₁.toFrame.IsCoBoundedMorphism B₂.toFrame (uliftMap.{w} f) :=
    isTernaryCoBoundedMorphism_iff_modal.mp (isTernaryCoBoundedMorphism_uliftMap hCoBM)
  have hMod : B₁.compl.toFrame.IsBoundedMorphism B₂.compl.toFrame (uliftMap.{w} f) :=
    PolyadicModal.Frame.isCoBoundedMorphism_iff_compl.mp hCoMod
  have hB₁ : B₁.compl ∈ PolyadicModal.complNonemptyClass C := by
    rw [PolyadicModal.mem_complNonemptyClass_iff, PolyadicModal.NonemptyBundledFrame.compl_compl]
    exact hmem
  have hB₂ := @hClosed B₁.compl B₂.compl (uliftMap.{w} f) (surjective_uliftMap hsurj) hMod hB₁
  rw [PolyadicModal.mem_complNonemptyClass_iff,
    PolyadicModal.NonemptyBundledFrame.compl_compl] at hB₂
  exact hnot hB₂

/-- The linear order betweenness relation `orderBetweenness ℤ` on the integers is a strong
betweenness relation. -/
theorem isStrongBetweennessRel_int : IsStrongBetweennessRel (orderBetweenness ℤ) :=
  isStrongBetweennessRel_orderBetweenness ℤ

/-- The linear order betweenness relation `orderBetweenness ℤ` on the integers is a betweenness
relation. -/
theorem isBetweennessRel_int : IsBetweennessRel (orderBetweenness ℤ) :=
  prop_B_from_poset ℤ

/-- The universal ternary relation on `Bool` fails `(BTW)`. -/
theorem not_btw_univBool : ¬ BTW (fun _ _ _ : Bool ↦ True) := by
  rw [btw_iff]
  intro h
  exact Bool.false_ne_true (h false true trivial)

/-- The universal ternary relation on the 2-element carrier `Bool` is not a weak betweenness
relation. -/
theorem not_isWeakBetweennessRel_univBool : ¬ IsWeakBetweennessRel (fun _ _ _ : Bool ↦ True) := by
  rw [isWeakBetweennessRel_iff]
  exact fun h ↦ not_btw_univBool h.2.2.2

/-- Parity surjection `ℤ → Bool` mapping even integers to `false` (`w₀`) and odd integers to
`true` (`w₁`). -/
def intParityMap (x : ℤ) : Bool :=
  decide (x % 2 ≠ 0)

lemma intParityMap_def (x : ℤ) : intParityMap x = decide (x % 2 ≠ 0) := Eq.refl _

@[simp, grind =] theorem intParityMap_apply (x : ℤ) :
    intParityMap x = decide (x % 2 ≠ 0) := Eq.refl _

/-- `intParityMap x = false` if and only if `x` is even. -/
theorem intParityMap_eq_false_iff (x : ℤ) : intParityMap x = false ↔ Even x := by
  rw [intParityMap_apply, decide_eq_false_iff_not, not_not, Int.even_iff]

/-- `intParityMap x = true` if and only if `x` is odd. -/
theorem intParityMap_eq_true_iff (x : ℤ) : intParityMap x = true ↔ Odd x := by
  rw [intParityMap_apply, decide_eq_true_iff, Int.odd_iff]
  omega

/-- Subtracting `1` flips `intParityMap`. -/
theorem intParityMap_sub_one (x : ℤ) : intParityMap (x - 1) = !intParityMap x := by
  simp only [intParityMap_apply]
  by_cases h : x % 2 = 0 <;> simp [h] <;> omega

/-- Adding `1` flips `intParityMap`. -/
theorem intParityMap_add_one (x : ℤ) : intParityMap (x + 1) = !intParityMap x := by
  simp only [intParityMap_apply]
  by_cases h : x % 2 = 0 <;> simp [h] <;> omega

/-- `intParityMap : ℤ → Bool` is surjective. -/
theorem surjective_intParityMap : Function.Surjective intParityMap := by
  intro b
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- `intParityMap : ℤ → Bool` is a middle-slot ternary bounded morphism from `(ℤ, B_≤)` onto the
2-element universal 3-frame `(Bool, True)`. -/
theorem isTernaryBoundedMorphism_intParityMap :
    IsTernaryBoundedMorphism (orderBetweenness ℤ) (fun _ _ _ : Bool ↦ True) intParityMap := by
  rw [isTernaryBoundedMorphism_iff]
  refine ⟨fun _ _ _ _ ↦ trivial, fun x u v _ ↦ ?_⟩
  cases hx : intParityMap x <;> cases u <;> cases v
  · exact ⟨x, x, hx, hx, Or.inl ⟨le_rfl, le_rfl⟩⟩
  · exact ⟨x, x + 1, hx, by rw [intParityMap_add_one, hx]; rfl, Or.inl ⟨le_rfl, by omega⟩⟩
  · exact ⟨x - 1, x, by rw [intParityMap_sub_one, hx]; rfl, hx, Or.inl ⟨by omega, le_rfl⟩⟩
  · exact ⟨x - 1, x + 1, by rw [intParityMap_sub_one, hx]; rfl,
      by rw [intParityMap_add_one, hx]; rfl, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨x - 1, x + 1, by rw [intParityMap_sub_one, hx]; rfl,
      by rw [intParityMap_add_one, hx]; rfl, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨x - 1, x, by rw [intParityMap_sub_one, hx]; rfl, hx, Or.inl ⟨by omega, le_rfl⟩⟩
  · exact ⟨x, x + 1, hx, by rw [intParityMap_add_one, hx]; rfl, Or.inl ⟨le_rfl, by omega⟩⟩
  · exact ⟨x, x, hx, hx, Or.inl ⟨le_rfl, le_rfl⟩⟩

/-- `strongBetweennessFrameClass` is not closed under surjective bounded morphic images. -/
theorem not_closedUnderBoundedImages_strongBetweennessFrameClass :
    ¬ PolyadicModal.ClosedUnderBoundedImages (strongBetweennessFrameClass.{w}) := by
  refine not_closedUnderBoundedImages_of_ulift_witness surjective_intParityMap
    isTernaryBoundedMorphism_intParityMap ?_ ?_
  · simp only [mem_strongBetweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isStrongBetweennessRel_uliftTernary_iff]
    exact isStrongBetweennessRel_int
  · simp only [mem_strongBetweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isStrongBetweennessRel_uliftTernary_iff]
    exact fun h ↦ not_isWeakBetweennessRel_univBool h.isBetweennessRel.isWeakBetweennessRel

/-- `betweennessFrameClass` is not closed under surjective bounded morphic images. -/
theorem not_closedUnderBoundedImages_betweennessFrameClass :
    ¬ PolyadicModal.ClosedUnderBoundedImages (betweennessFrameClass.{w}) := by
  refine not_closedUnderBoundedImages_of_ulift_witness surjective_intParityMap
    isTernaryBoundedMorphism_intParityMap ?_ ?_
  · simp only [mem_betweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isBetweennessRel_uliftTernary_iff]
    exact isBetweennessRel_int
  · simp only [mem_betweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isBetweennessRel_uliftTernary_iff]
    exact fun h ↦ not_isWeakBetweennessRel_univBool h.isWeakBetweennessRel

/-- `weakBetweennessFrameClass` is not closed under surjective bounded morphic images. -/
theorem not_closedUnderBoundedImages_weakBetweennessFrameClass :
    ¬ PolyadicModal.ClosedUnderBoundedImages (weakBetweennessFrameClass.{w}) := by
  refine not_closedUnderBoundedImages_of_ulift_witness surjective_intParityMap
    isTernaryBoundedMorphism_intParityMap ?_ ?_
  · simp only [mem_weakBetweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isWeakBetweennessRel_uliftTernary_iff]
    exact isBetweennessRel_int.isWeakBetweennessRel
  · simp only [mem_weakBetweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isWeakBetweennessRel_uliftTernary_iff]
    exact not_isWeakBetweennessRel_univBool

/-- The class of weak betweenness frames is not possibility (modal) axiomatic. -/
theorem thm_BnotP : ¬ PolyadicModal.IsModalDefinable (weakBetweennessFrameClass.{w}) := by
  intro hModal
  have hGT := (th_key_for_possibility isFirstOrderDefinable_weakBetweennessFrameClass).mp hModal
  exact not_closedUnderBoundedImages_weakBetweennessFrameClass hGT.1

/-- Bundled-frame form: `weakBetweennessBundledClass` is not possibility definable. -/
theorem thm_BnotP_bundled :
    ¬ PolyadicModal.IsPossibilityDefinable (weakBetweennessBundledClass.{w}) := by
  rw [PolyadicModal.isPossibilityDefinable_iff]
  rintro ⟨Φ, hΦ⟩
  apply thm_BnotP.{w}
  rw [PolyadicModal.isModalDefinable_iff]
  exact ⟨Φ, Set.ext fun B ↦ Set.ext_iff.mp hΦ ⟨B.Carrier, B.toFrame⟩⟩

/-- The class of betweenness frames is not possibility (modal) axiomatic. -/
theorem not_isModalDefinable_betweennessFrameClass :
    ¬ PolyadicModal.IsModalDefinable (betweennessFrameClass.{w}) := by
  intro hModal
  have hGT := (th_key_for_possibility isFirstOrderDefinable_betweennessFrameClass).mp hModal
  exact not_closedUnderBoundedImages_betweennessFrameClass hGT.1

/-- Bundled-frame form: `betweennessBundledClass` is not possibility definable. -/
theorem not_isPossibilityDefinable_betweennessBundledClass :
    ¬ PolyadicModal.IsPossibilityDefinable (betweennessBundledClass.{w}) := by
  rw [PolyadicModal.isPossibilityDefinable_iff]
  rintro ⟨Φ, hΦ⟩
  apply not_isModalDefinable_betweennessFrameClass.{w}
  rw [PolyadicModal.isModalDefinable_iff]
  exact ⟨Φ, Set.ext fun B ↦ Set.ext_iff.mp hΦ ⟨B.Carrier, B.toFrame⟩⟩

/-- The class of strong betweenness frames is not possibility (modal) axiomatic. -/
theorem not_isModalDefinable_strongBetweennessFrameClass :
    ¬ PolyadicModal.IsModalDefinable (strongBetweennessFrameClass.{w}) := by
  intro hModal
  have hGT := (th_key_for_possibility isFirstOrderDefinable_strongBetweennessFrameClass).mp hModal
  exact not_closedUnderBoundedImages_strongBetweennessFrameClass hGT.1

/-- Bundled-frame form: `strongBetweennessBundledClass` is not possibility definable. -/
theorem not_isPossibilityDefinable_strongBetweennessBundledClass :
    ¬ PolyadicModal.IsPossibilityDefinable (strongBetweennessBundledClass.{w}) := by
  rw [PolyadicModal.isPossibilityDefinable_iff]
  rintro ⟨Φ, hΦ⟩
  apply not_isModalDefinable_strongBetweennessFrameClass.{w}
  rw [PolyadicModal.isModalDefinable_iff]
  exact ⟨Φ, Set.ext fun B ↦ Set.ext_iff.mp hΦ ⟨B.Carrier, B.toFrame⟩⟩

/-- Discrete identity ternary relation `{(a, a, a), (b, b, b)}` on the 2-element type `Bool`. -/
def discreteTwoBetw (a b c : Bool) : Prop :=
  a = b ∧ b = c

lemma discreteTwoBetw_def (a b c : Bool) :
    discreteTwoBetw a b c = (a = b ∧ b = c) := Eq.refl _

@[simp, grind =] theorem discreteTwoBetw_iff {a b c : Bool} :
    discreteTwoBetw a b c ↔ a = b ∧ b = c := Iff.rfl

/-- `discreteTwoBetw` on `Bool` is a betweenness relation. -/
theorem isBetweennessRel_discreteTwoBetw : IsBetweennessRel discreteTwoBetw := by
  rw [isBetweennessRel_iff, bt0_iff, bt1_iff, bt2_iff, bt3_iff]
  exact ⟨fun _ ↦ ⟨rfl, rfl⟩,
    fun _ _ _ ⟨hab, hbc⟩ ↦ ⟨hbc.symm, hab.symm⟩,
    fun _ _ _ ⟨hab, _⟩ ↦ ⟨rfl, hab⟩,
    fun _ _ _ ⟨_, hbc⟩ _ ↦ hbc⟩

/-- `discreteTwoBetw` on `Bool` is a weak betweenness relation. -/
theorem isWeakBetweennessRel_discreteTwoBetw : IsWeakBetweennessRel discreteTwoBetw :=
  isBetweennessRel_discreteTwoBetw.isWeakBetweennessRel

/-- Empty ternary relation `S = ∅ ⊆ Unit³` on the 1-element carrier `Unit`. -/
def emptyUnitBetw (x y z : Unit) : Prop :=
  (x, y, z) ∈ (∅ : Set (Unit × Unit × Unit))

lemma emptyUnitBetw_def (x y z : Unit) :
    emptyUnitBetw x y z = ((x, y, z) ∈ (∅ : Set (Unit × Unit × Unit))) := Eq.refl _

@[simp] theorem not_emptyUnitBetw (x y z : Unit) :
    ¬ emptyUnitBetw x y z :=
  Set.notMem_empty (x, y, z)

@[grind =] theorem emptyUnitBetw_iff {x y z : Unit} :
    emptyUnitBetw x y z ↔ False :=
  iff_false_intro (not_emptyUnitBetw x y z)

/-- `emptyUnitBetw` on `Unit` violates `(BT0)`. -/
theorem not_bt0_emptyUnitBetw : ¬ BT0 emptyUnitBetw := by
  rw [bt0_iff]
  exact fun h ↦ not_emptyUnitBetw () () () (h ())

/-- `emptyUnitBetw` on `Unit` is not a weak betweenness relation. -/
theorem not_isWeakBetweennessRel_emptyUnitBetw : ¬ IsWeakBetweennessRel emptyUnitBetw := by
  rw [isWeakBetweennessRel_iff]
  exact fun h ↦ not_bt0_emptyUnitBetw h.1

/-- `emptyUnitBetw` on `Unit` is not a betweenness relation. -/
theorem not_isBetweennessRel_emptyUnitBetw : ¬ IsBetweennessRel emptyUnitBetw := by
  rw [isBetweennessRel_iff]
  exact fun h ↦ not_bt0_emptyUnitBetw h.1

/-- Unique surjection `Bool → Unit` collapsing the 2-element carrier to `()`. -/
def constUnitMap : Bool → Unit :=
  fun _ ↦ ()

lemma constUnitMap_def : constUnitMap = fun _ : Bool ↦ () := Eq.refl _

@[simp, grind =] theorem constUnitMap_apply (b : Bool) : constUnitMap b = () := Eq.refl _

/-- `constUnitMap : Bool → Unit` is surjective. -/
theorem surjective_constUnitMap : Function.Surjective constUnitMap :=
  fun u ↦ ⟨false, Subsingleton.elim () u⟩

/-- `constUnitMap : Bool → Unit` is a middle-slot co-bounded morphism from
`(Bool, discreteTwoBetw)` onto `(Unit, emptyUnitBetw)`. -/
theorem isTernaryCoBoundedMorphism_constUnitMap :
    IsTernaryCoBoundedMorphism discreteTwoBetw emptyUnitBetw constUnitMap := by
  rw [isTernaryCoBoundedMorphism_iff]
  refine ⟨fun _ _ _ _ ↦ not_emptyUnitBetw _ _ _, fun w u v _ ↦ ⟨!w, !w, Subsingleton.elim () u,
    Subsingleton.elim () v, ?_⟩⟩
  rw [discreteTwoBetw_iff]
  cases w <;> decide

/-- `constUnitMap : Bool → Unit` is also a first-slot co-bounded morphism from
`(Bool, discreteTwoBetw)` onto `(Unit, emptyUnitBetw)`. -/
theorem isFirstSlotCoBoundedMorphism_constUnitMap :
    IsFirstSlotCoBoundedMorphism discreteTwoBetw emptyUnitBetw constUnitMap := by
  rw [isFirstSlotCoBoundedMorphism_iff]
  refine ⟨fun _ _ _ _ ↦ not_emptyUnitBetw _ _ _, fun w x y _ ↦ ⟨!w, !w, Subsingleton.elim () x,
    Subsingleton.elim () y, ?_⟩⟩
  rw [discreteTwoBetw_iff]
  cases w <;> decide

/-- The complementary class `complNonemptyClass betweennessFrameClass` is not closed under
surjective bounded morphic images. -/
theorem not_closedUnderBoundedImages_compl_betweennessFrameClass :
    ¬ PolyadicModal.ClosedUnderBoundedImages
        (PolyadicModal.complNonemptyClass (betweennessFrameClass.{w})) := by
  refine not_closedUnderBoundedImages_compl_of_ulift_witness surjective_constUnitMap
    isTernaryCoBoundedMorphism_constUnitMap ?_ ?_
  · simp only [mem_betweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isBetweennessRel_uliftTernary_iff]
    exact isBetweennessRel_discreteTwoBetw
  · simp only [mem_betweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isBetweennessRel_uliftTernary_iff]
    exact not_isBetweennessRel_emptyUnitBetw

/-- The complementary class `complNonemptyClass weakBetweennessFrameClass` is not closed under
surjective bounded morphic images. -/
theorem not_closedUnderBoundedImages_compl_weakBetweennessFrameClass :
    ¬ PolyadicModal.ClosedUnderBoundedImages
        (PolyadicModal.complNonemptyClass (weakBetweennessFrameClass.{w})) := by
  refine not_closedUnderBoundedImages_compl_of_ulift_witness surjective_constUnitMap
    isTernaryCoBoundedMorphism_constUnitMap ?_ ?_
  · simp only [mem_weakBetweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isWeakBetweennessRel_uliftTernary_iff]
    exact isWeakBetweennessRel_discreteTwoBetw
  · simp only [mem_weakBetweennessFrameClass_iff, mkUliftNonemptyFrame,
      modalToTernaryRel_ternaryToModalFrame, isWeakBetweennessRel_uliftTernary_iff]
    exact not_isWeakBetweennessRel_emptyUnitBetw

/-- The class of betweenness frames is not sufficiency axiomatic. -/
theorem thm_BnotS : ¬ PolyadicModal.IsSufficiencyModalDefinable (betweennessFrameClass.{w}) := by
  intro hSuff
  obtain ⟨hFOc, hiff⟩ := th_key_for_insufficiency isFirstOrderDefinable_betweennessFrameClass
  have hGT := (th_key_for_possibility hFOc).mp (hiff.mp hSuff)
  exact not_closedUnderBoundedImages_compl_betweennessFrameClass hGT.1

/-- Bundled-frame form: `betweennessBundledClass` is not sufficiency definable. -/
theorem thm_BnotS_bundled :
    ¬ PolyadicModal.IsSufficiencyDefinable (betweennessBundledClass.{w}) := by
  rw [PolyadicModal.isSufficiencyDefinable_iff]
  rintro ⟨Ψ, hΨ⟩
  apply thm_BnotS.{w}
  rw [PolyadicModal.isSufficiencyModalDefinable_iff]
  exact ⟨Ψ, Set.ext fun B ↦ Set.ext_iff.mp hΨ ⟨B.Carrier, B.toFrame⟩⟩

/-- The class of weak betweenness frames is not sufficiency axiomatic. -/
theorem not_isSufficiencyModalDefinable_weakBetweennessFrameClass :
    ¬ PolyadicModal.IsSufficiencyModalDefinable (weakBetweennessFrameClass.{w}) := by
  intro hSuff
  obtain ⟨hFOc, hiff⟩ := th_key_for_insufficiency isFirstOrderDefinable_weakBetweennessFrameClass
  have hGT := (th_key_for_possibility hFOc).mp (hiff.mp hSuff)
  exact not_closedUnderBoundedImages_compl_weakBetweennessFrameClass hGT.1

/-- Bundled-frame form: `weakBetweennessBundledClass` is not sufficiency definable. -/
theorem not_isSufficiencyDefinable_weakBetweennessBundledClass :
    ¬ PolyadicModal.IsSufficiencyDefinable (weakBetweennessBundledClass.{w}) := by
  rw [PolyadicModal.isSufficiencyDefinable_iff]
  rintro ⟨Ψ, hΨ⟩
  apply not_isSufficiencyModalDefinable_weakBetweennessFrameClass.{w}
  rw [PolyadicModal.isSufficiencyModalDefinable_iff]
  exact ⟨Ψ, Set.ext fun B ↦ Set.ext_iff.mp hΨ ⟨B.Carrier, B.toFrame⟩⟩

end NonDefinabilityTheorems

end Papers.arxiv_2309_00159
