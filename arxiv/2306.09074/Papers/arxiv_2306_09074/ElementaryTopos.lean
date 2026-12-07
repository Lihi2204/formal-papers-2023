module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bayer, Aleksey Gonus, Christoph
   Benzmüller, Dana S. Scott, "Category Theory in Isabelle/HOL as a Basis for Meta-logical
   Investigation", arXiv:2306.09074 (v2), https://arxiv.org/abs/2306.09074, DOI:
   https://doi.org/10.1007/978-3-031-42753-4_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.Order.Lattice
public import Papers.arxiv_2306_09074.FreeFunctorNatTrans

/-!
# Section 3: Formalization of Elementary Topoi

Formalizes Section 3 of Bayer, Gonus, Benzmüller, and Scott (`arXiv:2306.09074v2`), including
Figures 1 and 2 (`fig:pullback`, `fig:topos`) and all mathematical claims in Section 3:
- **Elementary categorical notions (`paper.tex:193-203` & Figure 1 `fig:pullback`)**:
  Initial and terminal objects, binary products and coproducts, equalizers, monomorphisms,
  epimorphisms, corners (`isCorner`), and pullbacks (`isPullback`, `isPullbackDiagram`), along
  with their elementary equivalences and relations.
- **Lattice Poset Category Validation (`paper.tex:207-208`)**:
  When a partially ordered set `P` is a lattice (`Lattice P`), the poset category has binary
  products given by meets (`⊓`) and binary coproducts given by joins (`⊔`), proved both on
  `Mathlib`'s `CategoryTheory` limits API (`Limits.IsLimit`, `Limits.IsColimit`,
  `Limits.HasBinaryProducts`, `Limits.HasBinaryCoproducts`) and in the one-sorted free-logic
  poset category `PosetFreeCategory P`.
- **Exponentials, Cartesian Closed Categories, and Elementary Topoi (`paper.tex:209-222` &
  Figure 2 `fig:topos`)**:
  Cartesian categories, exponential objects and evaluation morphisms, cartesian closed categories,
  and elementary topoi (`FreeTopos`) with subobject classifier `Ω` and truth arrow `t : 1 → Ω`
  (plus the erratum analysis of `χ : dom s → Ω` vs. `χ : cod s → Ω` in Figure 2).
- **Monomorphisms in a Topos vs. Arbitrary Categories (`paper.tex:220`)**:
  Proves that in any elementary topos every monomorphism is an equalizer (both in `FreeTopos` and
  on `Mathlib`'s `CategoryTheory.Subobject.Classifier` / `HasSubobjectClassifier`), whereas there
  exist categories and monomorphisms that are not equalizers (`exists_mono_not_isRegularMono` and
  `exists_freeCategory_isMonic_not_isEqualizer`).

## Main declarations

- `Papers.«arxiv-2306.09074».FreeCategory.isCorner`, `isPullback`, `isPullbackDiagram`: Figure 1
  definitions (`fig:pullback`, `paper.tex:197-202`).
- `Papers.«arxiv-2306.09074».latticeBinaryFanIsLimit`, `latticeBinaryCofanIsColimit`,
  `posetFreeCategory_isBinaryProduct_inf`, `posetFreeCategory_isBinaryCoproduct_sup`: Lattice
  binary products (meets) and coproducts (joins) (`paper.tex:207-208`).
- `Papers.«arxiv-2306.09074».FreeCartesianCategory`, `FreeCartesianClosedCategory`, `FreeTopos`:
  Section 3 & Figure 2 (`fig:topos`, `paper.tex:209-219`) structures.
- `Papers.«arxiv-2306.09074».FreeTopos.isEqualizer_of_isMonic`,
  `Papers.«arxiv-2306.09074».topos_regularMono_of_mono`: Every monomorphism in a topos is an
  equalizer (`paper.tex:220`).
- `Papers.«arxiv-2306.09074».exists_mono_not_isRegularMono`,
  `Papers.«arxiv-2306.09074».exists_freeCategory_isMonic_not_isEqualizer`: Counterexample showing
  that in arbitrary categories not every monomorphism is an equalizer (`paper.tex:220`).
-/

public section

namespace Papers.arxiv_2306_09074

open CategoryTheory CategoryTheory.Limits

universe u v

namespace FreeCategory

variable {α : Type u} [FreeCategory α]

/-! ### Elementary Notions and Figure 1 (`fig:pullback`, `paper.tex:193-203`) -/

/-- **Figure 1 (`fig:pullback`, `paper.tex:199`)**: Two morphisms `f` and `g` form a corner
(`is_corner f g`) if `cod f ≃ cod g`. -/
@[expose]
def isCorner (f g : α) : Prop :=
  exEq E (cod f) (cod g)

/-- **Figure 1 (`fig:pullback`, `paper.tex:199`)**: A pair of morphisms `(p1, p2)` is a pullback of
`(f, g)` (`is_pullback f g p1 p2`) if `f · p1 ≃ g · p2` and for all `h, k` with
`f · h ≃ g · k`, there exists a unique `u` such that `p1 · u ≃ h` and `p2 · u ≃ k`. -/
@[expose]
def isPullback (f g p1 p2 : α) : Prop :=
  exEq E (comp f p1) (comp g p2) ∧
    ∀ h k : α, exEq E (comp f h) (comp g k) →
      ∃! u : α, exEq E (comp p1 u) h ∧ exEq E (comp p2 u) k

/-- **Figure 1 (`fig:pullback`, `paper.tex:199`)**: Diagram syntax abbreviation
`is_pullback_diagram p2 p1 g f ≡ is_pullback f g p1 p2` (top arrow `p2`, left arrow `p1`,
right arrow `g`, bottom arrow `f`). -/
abbrev isPullbackDiagram (p2 p1 g f : α) : Prop :=
  isPullback f g p1 p2

/-- Initial object in a one-sorted `FreeCategory` (`paper.tex:193`). -/
@[expose]
def isInitial (I : α) : Prop :=
  IdEx I ∧ ∀ A : α, IdEx A → ∃! u : α, IsHom u I A

/-- Terminal (final) object in a one-sorted `FreeCategory` (`paper.tex:193`). -/
@[expose]
def isTerminal (T : α) : Prop :=
  IdEx T ∧ ∀ A : α, IdEx A → ∃! u : α, IsHom u A T

/-- Monomorphism predicate `is_monic` in a one-sorted `FreeCategory` (`paper.tex:193`, Figure 2). -/
@[expose]
def isMonic (s : α) : Prop :=
  E s ∧ ∀ g h : α, exEq E (comp s g) (comp s h) → exEq E g h

/-- Epimorphism predicate `is_epic` in a one-sorted `FreeCategory` (`paper.tex:193`). -/
@[expose]
def isEpic (s : α) : Prop :=
  E s ∧ ∀ g h : α, exEq E (comp g s) (comp h s) → exEq E g h

/-- Equalizer predicate in a one-sorted `FreeCategory` (`paper.tex:193, 220`): `e` is an equalizer
of parallel morphisms `f, g` if `f · e ≃ g · e` and every `h` satisfying `f · h ≃ g · h` factors
uniquely through `e`. -/
@[expose]
def isEqualizer (f g e : α) : Prop :=
  E f ∧ E g ∧ dom f = dom g ∧ cod f = cod g ∧
    exEq E (comp f e) (comp g e) ∧
    ∀ h : α, exEq E (comp f h) (comp g h) → ∃! u : α, exEq E (comp e u) h

/-- Binary product diagram in a one-sorted `FreeCategory` (`paper.tex:193, 207`). -/
@[expose]
def isBinaryProduct (A B P p1 p2 : α) : Prop :=
  IdEx A ∧ IdEx B ∧ IdEx P ∧ IsHom p1 P A ∧ IsHom p2 P B ∧
    ∀ X f g : α, IsHom f X A → IsHom g X B →
      ∃! u : α, IsHom u X P ∧ exEq E (comp p1 u) f ∧ exEq E (comp p2 u) g

/-- Binary coproduct diagram in a one-sorted `FreeCategory` (`paper.tex:193, 207`). -/
@[expose]
def isBinaryCoproduct (A B Q i1 i2 : α) : Prop :=
  IdEx A ∧ IdEx B ∧ IdEx Q ∧ IsHom i1 A Q ∧ IsHom i2 B Q ∧
    ∀ X f g : α, IsHom f A X → IsHom g B X →
      ∃! u : α, IsHom u Q X ∧ exEq E (comp u i1) f ∧ exEq E (comp u i2) g

/-! ### Elementary Equivalences and Relations (`paper.tex:193-194`) -/

/-- Any pullback square `(f, g, p1, p2)` induces a corner `isCorner f g`. -/
theorem isCorner_of_isPullback {f g p1 p2 : α} (hpb : isPullback f g p1 p2) :
    isCorner f g := by
  have hL : E (comp f p1) := hpb.1.2.1
  have hR : E (comp g p2) := hpb.1.2.2
  have hf : E f := (exists_dom_iff f).mp ((exists_comp_iff f p1).mp hL).2.1
  have hg : E g := (exists_dom_iff g).mp ((exists_comp_iff g p2).mp hR).2.1
  have hcod : cod f = cod g := by
    rw [← cod_comp f p1 hL, hpb.1.1, cod_comp g p2 hR]
  exact ⟨hcod, (exists_cod_iff f).mpr hf, (exists_cod_iff g).mpr hg⟩

/-- Symmetry of pullback squares: `isPullback f g p1 p2 ↔ isPullback g f p2 p1`. -/
theorem isPullback_symm (f g p1 p2 : α) :
    isPullback f g p1 p2 ↔ isPullback g f p2 p1 := by
  constructor <;> rintro ⟨hcomm, huniv⟩
  · refine ⟨hcomm.symm, fun h k hhk => ?_⟩
    rcases huniv k h hhk.symm with ⟨u, ⟨hu1, hu2⟩, huniq⟩
    exact ⟨u, ⟨hu2, hu1⟩, fun v ⟨hv2, hv1⟩ => huniq v ⟨hv1, hv2⟩⟩
  · refine ⟨hcomm.symm, fun h k hhk => ?_⟩
    rcases huniv k h hhk.symm with ⟨u, ⟨hu1, hu2⟩, huniq⟩
    exact ⟨u, ⟨hu2, hu1⟩, fun v ⟨hv2, hv1⟩ => huniq v ⟨hv1, hv2⟩⟩

/-- Every equalizer in a `FreeCategory` is a monomorphism (`isMonic`). -/
theorem isMonic_of_isEqualizer {f g e : α} (heq : isEqualizer f g e) :
    isMonic e := by
  rcases heq with ⟨_, _, _, _, hfe, huniv⟩
  have he : E e := (exists_cod_iff e).mp ((exists_comp_iff f e).mp hfe.2.1).2.2
  refine ⟨he, fun x y hxy => ?_⟩
  have hex : E (comp e x) := hxy.2.1
  have hey : E (comp e y) := hxy.2.2
  have hx : E x := (exists_cod_iff x).mp ((exists_comp_iff e x).mp hex).2.2
  have hy : E y := (exists_cod_iff y).mp ((exists_comp_iff e y).mp hey).2.2
  have hdom_fe : exEq E (dom f) (cod e) := (exists_comp_iff f e).mp hfe.2.1
  have hcod_ex : cod (comp e x) = cod e := cod_comp e x hex
  have hE_fex : E (comp f (comp e x)) := by
    rw [exists_comp_iff, hcod_ex]
    exact hdom_fe
  have hAssocL : comp (comp f e) x = comp f (comp e x) := comp_assoc_eq_of_right hE_fex
  have hE_gex : E (comp g (comp e x)) := by
    have hE_fe_x : E (comp (comp f e) x) := hAssocL.symm ▸ hE_fex
    have hE_ge_x : E (comp (comp g e) x) := hfe.1 ▸ hE_fe_x
    exact (exists_comp_assoc_iff g e x).mp hE_ge_x
  have hAssocR : comp (comp g e) x = comp g (comp e x) := comp_assoc_eq_of_right hE_gex
  have hfex_gex : exEq E (comp f (comp e x)) (comp g (comp e x)) := by
    refine ⟨?_, hE_fex, hE_gex⟩
    rw [← hAssocL, ← hAssocR, hfe.1]
  rcases huniv (comp e x) hfex_gex with ⟨u, _, huniq⟩
  have hux : x = u := huniq x ⟨rfl, hex, hex⟩
  have huy : y = u := huniq y ⟨hxy.1.symm, hey, hex⟩
  exact ⟨hux.trans huy.symm, hx, hy⟩

/-- The pullback of a monomorphism along any morphism is a monomorphism. -/
theorem isMonic_of_isPullback {f g p1 p2 : α} (hpb : isPullback f g p1 p2) (hg : isMonic g) :
    isMonic p1 := by
  have hfp1 : E (comp f p1) := hpb.1.2.1
  have hp1 : E p1 := (exists_cod_iff p1).mp ((exists_comp_iff f p1).mp hfp1).2.2
  refine ⟨hp1, fun x y hxy => ?_⟩
  have hp1x : E (comp p1 x) := hxy.2.1
  have hp1y : E (comp p1 y) := hxy.2.2
  have hx : E x := (exists_cod_iff x).mp ((exists_comp_iff p1 x).mp hp1x).2.2
  have hy : E y := (exists_cod_iff y).mp ((exists_comp_iff p1 y).mp hp1y).2.2
  have hdom_fp1 : exEq E (dom f) (cod p1) := (exists_comp_iff f p1).mp hfp1
  have hE_fp1_x : E (comp (comp f p1) x) := by
    rw [exists_comp_assoc_iff, exists_comp_iff, cod_comp p1 x hp1x]
    exact hdom_fp1
  have hE_gp2_x : E (comp (comp g p2) x) := hpb.1.1 ▸ hE_fp1_x
  have hE_fp1_y : E (comp (comp f p1) y) := by
    rw [exists_comp_assoc_iff, exists_comp_iff, cod_comp p1 y hp1y]
    exact hdom_fp1
  have hE_gp2_y : E (comp (comp g p2) y) := hpb.1.1 ▸ hE_fp1_y
  have hgp2x_eq : comp g (comp p2 x) = comp g (comp p2 y) := by
    rw [← comp_assoc_eq hE_gp2_x, ← hpb.1.1, comp_assoc_eq hE_fp1_x, hxy.1,
      ← comp_assoc_eq_of_right (hxy.1 ▸ (exists_comp_assoc_iff f p1 x).mp hE_fp1_x),
      hpb.1.1, comp_assoc_eq hE_gp2_y]
  have hp2x_p2y : exEq E (comp p2 x) (comp p2 y) :=
    hg.2 (comp p2 x) (comp p2 y)
      ⟨hgp2x_eq, (exists_comp_assoc_iff g p2 x).mp hE_gp2_x,
        (exists_comp_assoc_iff g p2 y).mp hE_gp2_y⟩
  have hfh : exEq E (comp f (comp p1 x)) (comp g (comp p2 x)) := by
    refine ⟨?_, (exists_comp_assoc_iff f p1 x).mp hE_fp1_x,
      (exists_comp_assoc_iff g p2 x).mp hE_gp2_x⟩
    rw [← comp_assoc_eq hE_fp1_x, hpb.1.1, comp_assoc_eq hE_gp2_x]
  rcases hpb.2 (comp p1 x) (comp p2 x) hfh with ⟨u, _, huniq⟩
  have hux : x = u := huniq x ⟨⟨rfl, hp1x, hp1x⟩, ⟨rfl, hp2x_p2y.2.1, hp2x_p2y.2.1⟩⟩
  have huy : y = u := huniq y ⟨hxy.symm, hp2x_p2y.symm⟩
  exact ⟨hux.trans huy.symm, hx, hy⟩

end FreeCategory

/-! ### Poset Category Has Binary Products (Meets) and Coproducts (Joins) When a Lattice
(`paper.tex:207-208`) -/

/-- Binary product cone in a lattice poset category `P`, with apex `a ⊓ b` (meet). -/
@[expose]
def latticeBinaryFan {P : Type u} [Lattice P] (a b : P) : BinaryFan a b :=
  BinaryFan.mk (homOfLE (inf_le_left : a ⊓ b ≤ a)) (homOfLE (inf_le_right : a ⊓ b ≤ b))

/-- **Validation Theorem (Products in a Lattice Poset Category, `paper.tex:207-208`)**:
When a poset `P` is a lattice, the binary meet `a ⊓ b` is the categorical binary product of `a`
and `b` in the poset category `P`. -/
def latticeBinaryFanIsLimit {P : Type u} [Lattice P] (a b : P) :
    IsLimit (latticeBinaryFan a b) :=
  BinaryFan.IsLimit.mk _
    (fun {_} f g => homOfLE (le_inf (leOfHom f) (leOfHom g)))
    (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- Every lattice poset category `P` has all categorical binary products (`HasBinaryProducts P`). -/
theorem lattice_hasBinaryProducts (P : Type u) [Lattice P] : HasBinaryProducts P := by
  have : ∀ a b : P, HasLimit (pair a b) := fun a b =>
    HasLimit.mk ⟨_, latticeBinaryFanIsLimit a b⟩
  exact hasBinaryProducts_of_hasLimit_pair P

/-- Binary coproduct cocone in a lattice poset category `P`, with nadir `a ⊔ b` (join). -/
@[expose]
def latticeBinaryCofan {P : Type u} [Lattice P] (a b : P) : BinaryCofan a b :=
  BinaryCofan.mk (homOfLE (le_sup_left : a ≤ a ⊔ b)) (homOfLE (le_sup_right : b ≤ a ⊔ b))

/-- **Validation Theorem (Coproducts in a Lattice Poset Category, `paper.tex:207-208`)**:
When a poset `P` is a lattice, the binary join `a ⊔ b` is the categorical binary coproduct of `a`
and `b` in the poset category `P`. -/
def latticeBinaryCofanIsColimit {P : Type u} [Lattice P] (a b : P) :
    IsColimit (latticeBinaryCofan a b) :=
  BinaryCofan.IsColimit.mk _
    (fun {_} f g => homOfLE (sup_le (leOfHom f) (leOfHom g)))
    (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- Every lattice poset category `P` has all categorical binary coproducts
(`HasBinaryCoproducts P`). -/
theorem lattice_hasBinaryCoproducts (P : Type u) [Lattice P] : HasBinaryCoproducts P := by
  have : ∀ a b : P, HasColimit (pair a b) := fun a b =>
    HasColimit.mk ⟨_, latticeBinaryCofanIsColimit a b⟩
  exact hasBinaryCoproducts_of_hasColimit_pair P

/-- Identity morphism corresponding to an element `a : P` in the one-sorted free-logic poset
category `FreeMor P`. -/
@[expose]
def posetIdMor {P : Type u} [PartialOrder P] (a : P) : FreeMor P :=
  some ⟨a, a, 𝟙 a⟩

/-- Morphism corresponding to an order relation `h : a ≤ b` in `FreeMor P`. -/
@[expose]
def posetHomMor {P : Type u} [PartialOrder P] {a b : P} (h : a ≤ b) : FreeMor P :=
  some ⟨a, b, homOfLE h⟩

/-- **Validation Theorem in One-Sorted Free Logic (Products = Meets, `paper.tex:207-208`)**:
In the one-sorted free-logic poset category `FreeMor P` of a lattice `P`, the meet `a ⊓ b` with
projections `a ⊓ b ≤ a` and `a ⊓ b ≤ b` forms a binary product of `a` and `b`. -/
theorem posetFreeCategory_isBinaryProduct_inf {P : Type u} [Lattice P] (a b : P) :
    FreeCategory.isBinaryProduct
      (posetIdMor a) (posetIdMor b) (posetIdMor (a ⊓ b))
      (posetHomMor (inf_le_left : a ⊓ b ≤ a))
      (posetHomMor (inf_le_right : a ⊓ b ≤ b)) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro X f g hf hg
  rcases f with _ | ⟨xf, af, mf⟩
  · exact (FreeMor.not_E_none hf.1).elim
  rcases g with _ | ⟨xg, bg, mg⟩
  · exact (FreeMor.not_E_none hg.1).elim
  have hX : X = posetIdMor xf := hf.2.1.symm
  cases hX
  have hxf : xg = xf :=
    congrArg (fun m => match m with | some s => s.1 | none => xf) hg.2.1
  cases hxf
  have haf : af = a :=
    congrArg (fun m => match m with | some s => s.2.1 | none => a) hf.2.2
  cases haf
  have hbg : bg = b :=
    congrArg (fun m => match m with | some s => s.2.1 | none => b) hg.2.2
  cases hbg
  have hle : xf ≤ a ⊓ b := le_inf (leOfHom mf) (leOfHom mg)
  refine ⟨posetHomMor hle, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · have hEq :
          FreeCategory.comp (posetHomMor (inf_le_left : a ⊓ b ≤ a)) (posetHomMor hle) =
            some ⟨xf, a, mf⟩ := by
        simp only [posetHomMor, FreeCategory.comp, FreeMor.comp_some_same, Option.some.injEq,
          Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Subsingleton.elim _ _
      exact ⟨hEq, hEq.symm ▸ rfl, rfl⟩
    · have hEq :
          FreeCategory.comp (posetHomMor (inf_le_right : a ⊓ b ≤ b)) (posetHomMor hle) =
            some ⟨xf, b, mg⟩ := by
        simp only [posetHomMor, FreeCategory.comp, FreeMor.comp_some_same, Option.some.injEq,
          Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Subsingleton.elim _ _
      exact ⟨hEq, hEq.symm ▸ rfl, rfl⟩
  · rintro u ⟨hu, _, _⟩
    rcases u with _ | ⟨xu, yu, mu⟩
    · exact (FreeMor.not_E_none hu.1).elim
    have hxu : xu = xf :=
      congrArg (fun m => match m with | some s => s.1 | none => xf) hu.2.1
    cases hxu
    have hyu : yu = a ⊓ b :=
      congrArg (fun m => match m with | some s => s.2.1 | none => a ⊓ b) hu.2.2
    cases hyu
    rfl

/-- **Validation Theorem in One-Sorted Free Logic (Coproducts = Joins, `paper.tex:207-208`)**:
In the one-sorted free-logic poset category `FreeMor P` of a lattice `P`, the join `a ⊔ b` with
injections `a ≤ a ⊔ b` and `b ≤ a ⊔ b` forms a binary coproduct of `a` and `b`. -/
theorem posetFreeCategory_isBinaryCoproduct_sup {P : Type u} [Lattice P] (a b : P) :
    FreeCategory.isBinaryCoproduct
      (posetIdMor a) (posetIdMor b) (posetIdMor (a ⊔ b))
      (posetHomMor (le_sup_left : a ≤ a ⊔ b))
      (posetHomMor (le_sup_right : b ≤ a ⊔ b)) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro X f g hf hg
  rcases f with _ | ⟨af, xf, mf⟩
  · exact (FreeMor.not_E_none hf.1).elim
  rcases g with _ | ⟨bg, xg, mg⟩
  · exact (FreeMor.not_E_none hg.1).elim
  have hX : X = posetIdMor xf := hf.2.2.symm
  cases hX
  have hxf : xg = xf :=
    congrArg (fun m => match m with | some s => s.2.1 | none => xf) hg.2.2
  cases hxf
  have haf : af = a :=
    congrArg (fun m => match m with | some s => s.1 | none => a) hf.2.1
  cases haf
  have hbg : bg = b :=
    congrArg (fun m => match m with | some s => s.1 | none => b) hg.2.1
  cases hbg
  have hle : a ⊔ b ≤ xf := sup_le (leOfHom mf) (leOfHom mg)
  refine ⟨posetHomMor hle, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · have hEq :
          FreeCategory.comp (posetHomMor hle) (posetHomMor (le_sup_left : a ≤ a ⊔ b)) =
            some ⟨a, xf, mf⟩ := by
        simp only [posetHomMor, FreeCategory.comp, FreeMor.comp_some_same, Option.some.injEq,
          Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Subsingleton.elim _ _
      exact ⟨hEq, hEq.symm ▸ rfl, rfl⟩
    · have hEq :
          FreeCategory.comp (posetHomMor hle) (posetHomMor (le_sup_right : b ≤ a ⊔ b)) =
            some ⟨b, xf, mg⟩ := by
        simp only [posetHomMor, FreeCategory.comp, FreeMor.comp_some_same, Option.some.injEq,
          Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Subsingleton.elim _ _
      exact ⟨hEq, hEq.symm ▸ rfl, rfl⟩
  · rintro u ⟨hu, _, _⟩
    rcases u with _ | ⟨xu, yu, mu⟩
    · exact (FreeMor.not_E_none hu.1).elim
    have hxu : xu = a ⊔ b :=
      congrArg (fun m => match m with | some s => s.1 | none => a ⊔ b) hu.2.1
    cases hxu
    have hyu : yu = xf :=
      congrArg (fun m => match m with | some s => s.2.1 | none => xf) hu.2.2
    cases hyu
    rfl

/-! ### Exponentials, Cartesian Closed Categories, and Elementary Topoi
(`paper.tex:209-222` & Figure 2 `fig:topos`) -/

/-- Cartesian category in one-sorted free logic (`paper.tex:209`, Figure 2): a `FreeCategory`
equipped with a terminal object `one` (`1`), unique terminal morphisms `termMor A : A → 1`
(`!₁ A`), and binary products `(prodObj A B, fstProj A B, sndProj A B)`. -/
class FreeCartesianCategory (α : Type u) extends FreeCategory α where
  /-- Designated terminal object `1`. -/
  one : α
  /-- Unique terminal morphism `!₁ A : A → 1` for each existing identity `A`. -/
  termMor : α → α
  /-- `1` is an existing identity morphism. -/
  idEx_one : FreeCategory.IdEx one
  /-- For every existing identity `A`, `!₁ A : A → 1`. -/
  termMor_isHom {A : α} : FreeCategory.IdEx A → FreeCategory.IsHom (termMor A) A one
  /-- Uniqueness of morphisms into `1`: any `u : A → 1` equals `!₁ A`. -/
  termMor_unique {A u : α} :
    FreeCategory.IdEx A → FreeCategory.IsHom u A one → u = termMor A
  /-- Binary product object `A × B`. -/
  prodObj : α → α → α
  /-- First projection `π₁ : A × B → A`. -/
  fstProj : α → α → α
  /-- Second projection `π₂ : A × B → B`. -/
  sndProj : α → α → α
  /-- `(prodObj A B, fstProj A B, sndProj A B)` is a binary product of `A` and `B`. -/
  isBinaryProduct_prod {A B : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx B →
      FreeCategory.isBinaryProduct A B (prodObj A B) (fstProj A B) (sndProj A B)

/-- Exponential structure and Cartesian Closed Category in one-sorted free logic
(`paper.tex:209`, Figure 2 `cartesian_closed_category`): a `FreeCartesianCategory` equipped with
exponential objects `expObj B A` (`B^A`) and evaluation morphisms
`evalMor A B : (B^A × A) → B` satisfying the universal property of currying. -/
class FreeCartesianClosedCategory (α : Type u) extends FreeCartesianCategory α where
  /-- Exponential object `B^A` for objects `A, B`. -/
  expObj : α → α → α
  /-- Exponential evaluation morphism `eval : B^A × A → B`. -/
  evalMor : α → α → α
  /-- `expObj B A` is an existing identity when `A` and `B` are. -/
  idEx_expObj {A B : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx (expObj B A)
  /-- `evalMor A B : prodObj (expObj B A) A → B`. -/
  evalMor_isHom {A B : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx B →
      FreeCategory.IsHom (evalMor A B) (prodObj (expObj B A) A) B
  /-- Universal property of exponential evaluation (McLarty [27], `paper.tex:209`):
  for every `f : C × A → B`, there exists a unique transpose `g : C → B^A` such that for the
  product morphism `h = g × 1_A : C × A → B^A × A` (characterized by `π₁ · h = g · π₁` and
  `π₂ · h = π₂`), `eval_{A,B} · h = f`. -/
  exp_universal {A B C f : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx C →
      FreeCategory.IsHom f (prodObj C A) B →
        ∃! g : α,
          FreeCategory.IsHom g C (expObj B A) ∧
            ∃ h : α,
              FreeCategory.IsHom h (prodObj C A) (prodObj (expObj B A) A) ∧
              comp (fstProj (expObj B A) A) h = comp g (fstProj C A) ∧
              comp (sndProj (expObj B A) A) h = sndProj C A ∧
              comp (evalMor A B) h = f

/-- **Figure 2 (`fig:topos`, `paper.tex:213-220`)**:
An elementary topos (`locale topos`) is a cartesian closed category equipped with a subobject
classifier `Ω` (`subobjectClassifier`) and a truth morphism `t : 1 → Ω` (`trueMor`) such that for
every monomorphism `s`, there is a unique characteristic morphism `χ : cod s → Ω` making
`(termMor (dom s), s, trueMor, χ)` a pullback diagram. -/
class FreeTopos (α : Type u) extends FreeCartesianClosedCategory α where
  /-- Subobject classifier `Ω`. -/
  subobjectClassifier : α
  /-- Truth morphism `t : 1 → Ω`. -/
  trueMor : α
  /-- `Ω` is an existing identity morphism. -/
  idEx_subobjectClassifier : FreeCategory.IdEx subobjectClassifier
  /-- `trueMap`: `t : 1 → Ω`. -/
  trueMap : FreeCategory.IsHom trueMor one subobjectClassifier
  /-- `toposProperty`: every monomorphism `s` has a unique classifying map `χ : cod s → Ω` forming
  a pullback square with `t` and `!₁ (dom s)`. -/
  toposProperty (s : α) :
    FreeCategory.isMonic s →
      ∃! χ : α,
        FreeCategory.IsHom χ (FreeCategory.cod s) subobjectClassifier ∧
          FreeCategory.isPullbackDiagram (termMor (FreeCategory.dom s)) s trueMor χ

/-- **Erratum / Obstruction Lemma for Literal Figure 2 Typing (`fig:topos`, `paper.tex:215`)**:
In Figure 2 (`topos.png`), the typing guard in `toposProperty` is printed as `χ : dom s → Ω`
while `is_pullback_diagram □ -!₁ (dom s)→ □ / s↓ ↓t / □ -χ→ □` requires `χ · s ≃ t · !₁ (dom s)`.
Because `E (χ · s)` holds iff `dom χ = cod s`, the literal guard `dom χ = dom s` forces every
monomorphism `s` satisfying the literal formula to be an endomorphism (`dom s = cod s`). -/
theorem toposPropertyLiteral_dom_eq_cod {α : Type u} [FreeCartesianClosedCategory α]
    {Ω t s χ : α} (hχ_literal : FreeCategory.IsHom χ (FreeCategory.dom s) Ω)
    (hpb : FreeCategory.isPullbackDiagram
      (FreeCartesianCategory.termMor (FreeCategory.dom s)) s t χ) :
    FreeCategory.dom s = FreeCategory.cod s := by
  have hcomp : FreeCategory.E (FreeCategory.comp χ s) := hpb.1.2.1
  have hdom_cod : exEq FreeCategory.E (FreeCategory.dom χ) (FreeCategory.cod s) :=
    (FreeCategory.exists_comp_iff χ s).mp hcomp
  exact hχ_literal.2.1.symm.trans hdom_cod.1

namespace FreeTopos

variable {α : Type u} [FreeTopos α]

/-- In any `FreeCartesianCategory`, composing `!₁ B` with any morphism `f : A → B` yields `!₁ A`. -/
theorem termMor_comp_eq {f A B : α} (hf : FreeCategory.IsHom f A B) :
    FreeCategory.comp (FreeCartesianCategory.termMor B) f =
      FreeCartesianCategory.termMor A := by
  have hA : FreeCategory.IdEx A := hf.idEx_dom
  have hB : FreeCategory.IdEx B := hf.idEx_cod
  have hTermB := FreeCartesianCategory.termMor_isHom hB
  have hComp : FreeCategory.IsHom (FreeCategory.comp (FreeCartesianCategory.termMor B) f) A
      FreeCartesianCategory.one :=
    hTermB.comp hf
  exact FreeCartesianCategory.termMor_unique hA hComp

/-- **Topos Monomorphism-is-Equalizer Theorem in Free Logic (`paper.tex:220`)**:
In an elementary topos (`FreeTopos α`), every monomorphism `s` is an equalizer (specifically, `s`
is the equalizer of its characteristic morphism `χ : cod s → Ω` and
`t · !₁ (cod s) : cod s → Ω`). -/
theorem isEqualizer_of_isMonic {s : α} (hs : FreeCategory.isMonic s) :
    ∃ f g : α, FreeCategory.isEqualizer f g s := by
  rcases toposProperty s hs with ⟨χ, ⟨hχ, hpb⟩, _⟩
  have hsHom : FreeCategory.IsHom s (FreeCategory.dom s) (FreeCategory.cod s) :=
    FreeCategory.isHom_self_of_exists hs.1
  have hdom : FreeCategory.IdEx (FreeCategory.dom s) := hsHom.idEx_dom
  have hcod : FreeCategory.IdEx (FreeCategory.cod s) := hsHom.idEx_cod
  let g : α := FreeCategory.comp trueMor (FreeCartesianCategory.termMor (FreeCategory.cod s))
  have hgHom : FreeCategory.IsHom g (FreeCategory.cod s) subobjectClassifier :=
    trueMap.comp (FreeCartesianCategory.termMor_isHom hcod)
  refine ⟨χ, g, hχ.1, hgHom.1, hχ.2.1.trans hgHom.2.1.symm, hχ.2.2.trans hgHom.2.2.symm, ?_, ?_⟩
  · have hgs : FreeCategory.IsHom (FreeCategory.comp g s) (FreeCategory.dom s)
        subobjectClassifier :=
      hgHom.comp hsHom
    have hAssoc :
        FreeCategory.comp (FreeCategory.comp trueMor
          (FreeCartesianCategory.termMor (FreeCategory.cod s))) s =
        FreeCategory.comp trueMor
          (FreeCategory.comp (FreeCartesianCategory.termMor (FreeCategory.cod s)) s) :=
      FreeCategory.comp_assoc_eq hgs.1
    have hTermEq :
        FreeCategory.comp (FreeCartesianCategory.termMor (FreeCategory.cod s)) s =
          FreeCartesianCategory.termMor (FreeCategory.dom s) :=
      termMor_comp_eq hsHom
    have hgs_eq :
        FreeCategory.comp g s =
          FreeCategory.comp trueMor (FreeCartesianCategory.termMor (FreeCategory.dom s)) :=
      hAssoc.trans (by rw [hTermEq])
    exact ⟨hpb.1.1.trans hgs_eq.symm, hpb.1.2.1, hgs.1⟩
  · intro h hh
    have hE_χh : FreeCategory.E (FreeCategory.comp χ h) := hh.2.1
    have hdom_χ_cod_h : exEq FreeCategory.E (FreeCategory.dom χ) (FreeCategory.cod h) :=
      (FreeCategory.exists_comp_iff χ h).mp hE_χh
    have hh_exists : FreeCategory.E h :=
      (FreeCategory.exists_cod_iff h).mp hdom_χ_cod_h.2.2
    have hcod_h : FreeCategory.cod h = FreeCategory.cod s :=
      hdom_χ_cod_h.1.symm.trans hχ.2.1
    have hhHom : FreeCategory.IsHom h (FreeCategory.dom h) (FreeCategory.cod s) :=
      ⟨hh_exists, rfl, hcod_h⟩
    have hdom_h : FreeCategory.IdEx (FreeCategory.dom h) := hhHom.idEx_dom
    have hgh : FreeCategory.IsHom (FreeCategory.comp g h) (FreeCategory.dom h)
        subobjectClassifier :=
      hgHom.comp hhHom
    have hAssoc :
        FreeCategory.comp (FreeCategory.comp trueMor
          (FreeCartesianCategory.termMor (FreeCategory.cod s))) h =
        FreeCategory.comp trueMor
          (FreeCategory.comp (FreeCartesianCategory.termMor (FreeCategory.cod s)) h) :=
      FreeCategory.comp_assoc_eq hgh.1
    have hTermH :
        FreeCategory.comp (FreeCartesianCategory.termMor (FreeCategory.cod s)) h =
          FreeCartesianCategory.termMor (FreeCategory.dom h) :=
      termMor_comp_eq hhHom
    have hgh_eq :
        FreeCategory.comp g h =
          FreeCategory.comp trueMor (FreeCartesianCategory.termMor (FreeCategory.dom h)) :=
      hAssoc.trans (by rw [hTermH])
    have hχh_t :
        exEq FreeCategory.E (FreeCategory.comp χ h)
          (FreeCategory.comp trueMor (FreeCartesianCategory.termMor (FreeCategory.dom h))) :=
      ⟨hh.1.trans hgh_eq, hh.2.1, hgh_eq ▸ hh.2.2⟩
    rcases hpb.2 h (FreeCartesianCategory.termMor (FreeCategory.dom h)) hχh_t with
      ⟨u, ⟨hu1, _⟩, huniq⟩
    refine ⟨u, hu1, fun v hv => huniq v ⟨hv, ?_⟩⟩
    have hE_sv : FreeCategory.E (FreeCategory.comp s v) := hv.2.1
    have hdom_s_cod_v : exEq FreeCategory.E (FreeCategory.dom s) (FreeCategory.cod v) :=
      (FreeCategory.exists_comp_iff s v).mp hE_sv
    have hv_exists : FreeCategory.E v :=
      (FreeCategory.exists_cod_iff v).mp hdom_s_cod_v.2.2
    have hdom_v : FreeCategory.dom v = FreeCategory.dom h := by
      rw [← FreeCategory.dom_comp s v hE_sv, hv.1]
    have hvHom : FreeCategory.IsHom v (FreeCategory.dom h) (FreeCategory.dom s) :=
      ⟨hv_exists, hdom_v, hdom_s_cod_v.1.symm⟩
    have hTermV :
        FreeCategory.comp (FreeCartesianCategory.termMor (FreeCategory.dom s)) v =
          FreeCartesianCategory.termMor (FreeCategory.dom h) :=
      termMor_comp_eq hvHom
    have hTermH_hom := FreeCartesianCategory.termMor_isHom hdom_h
    exact ⟨hTermV, hTermV.symm ▸ hTermH_hom.1, hTermH_hom.1⟩

end FreeTopos

/-! ### Topos Monomorphism-is-Equalizer Theorem on Canonical `Mathlib` Carriers (`paper.tex:220`) -/

/-- **Topos Monomorphism-is-Equalizer Theorem on `Mathlib` (`paper.tex:220`)**:
In any category `C` possessing a subobject classifier (`[HasSubobjectClassifier C]`, in particular
any elementary topos), every monomorphism `m : U ⟶ X` `[Mono m]` is a regular monomorphism
(`RegularMono m`), i.e., `m` is the equalizer (`IsLimit (Fork.ofι m _)`) of two parallel morphisms
out of `X`. -/
noncomputable def topos_regularMono_of_mono {C : Type u} [Category.{v} C]
    [HasSubobjectClassifier C] {U X : C} (m : U ⟶ X) [Mono m] :
    RegularMono m :=
  regularMonoOfMono m

/-- Every monomorphism `m : U ⟶ X` in a category with a subobject classifier is the equalizer limit
fork of its characteristic map `HasSubobjectClassifier.χ m` and
`Classifier.χ₀ _ X ≫ HasSubobjectClassifier.truth C`. -/
theorem topos_exists_equalizer_fork_of_mono {C : Type u} [Category.{v} C]
    [HasSubobjectClassifier C] {U X : C} (m : U ⟶ X) [Mono m] :
    ∃ (Z : C) (left right : X ⟶ Z) (w : m ≫ left = m ≫ right),
      Nonempty (IsLimit (Fork.ofι m w)) := by
  let rm := topos_regularMono_of_mono m
  exact ⟨rm.Z, rm.left, rm.right, rm.w, ⟨rm.isLimit⟩⟩

/-- **Topos Monomorphism-is-Equalizer Theorem on `PaperLib`'s `IsElementaryTopos`
(`paper.tex:220`)**:
In any Lawvere–Tierney elementary topos `C` (`[IsElementaryTopos C]`), every monomorphism
`m : U ⟶ X` `[Mono m]` is a regular monomorphism (`RegularMono m`). -/
noncomputable def elementaryTopos_regularMono_of_mono {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {U X : C} (m : U ⟶ X) [Mono m] :
    RegularMono m :=
  regularMonoOfMono m

/-! ### Counterexample: In Arbitrary Categories Not All Monomorphisms Are Equalizers
(`paper.tex:220`) -/

/-- In the 2-element poset category `Bool` (`false ≤ true`), the unique non-identity morphism
`false ⟶ true` is a monomorphism (`Mono`), but is not a regular monomorphism (not an equalizer of
any parallel pair of morphisms). -/
theorem bool_homOfLE_mono_not_isRegularMono :
    let f : (false : Bool) ⟶ true := homOfLE (Bool.false_le true)
    Mono f ∧ ¬ IsRegularMono f := by
  intro f
  refine ⟨inferInstance, ?_⟩
  rintro ⟨⟨rm⟩⟩
  have hleft_eq_right : rm.left = rm.right := Subsingleton.elim _ _
  have hw_id : (𝟙 true : true ⟶ true) ≫ rm.left = 𝟙 true ≫ rm.right := by
    rw [hleft_eq_right]
  let l := (RegularMono.lift' rm (𝟙 true) hw_id).1
  have hle : true ≤ false := leOfHom l
  exact (by decide : ¬ (true ≤ false)) hle

/-- **Negative Counterpart of the Topos Equalizer Theorem (`paper.tex:220`)**:
"which does not hold in arbitrary categories" — there exists a category `C` and a monomorphism
`f` in `C` that is not an equalizer (`¬ IsRegularMono f`). -/
theorem exists_mono_not_isRegularMono :
    ∃ (C : Type) (_ : SmallCategory C) (X Y : C) (f : X ⟶ Y),
      Mono f ∧ ¬ IsRegularMono f :=
  ⟨Bool, inferInstance, false, true, homOfLE (Bool.false_le true),
    bool_homOfLE_mono_not_isRegularMono⟩

/-- **Negative Counterpart in One-Sorted Free Logic (`paper.tex:220`)**:
In the one-sorted free-logic category `FreeMor Bool`, the morphism
`posetHomMor (Bool.false_le true)` is monic (`isMonic`), but is not an equalizer of any parallel
morphisms `g₁, g₂`. -/
theorem exists_freeCategory_isMonic_not_isEqualizer :
    ∃ s : FreeMor Bool,
      FreeCategory.isMonic s ∧ ∀ g₁ g₂ : FreeMor Bool, ¬ FreeCategory.isEqualizer g₁ g₂ s := by
  let s : FreeMor Bool := posetHomMor (Bool.false_le true)
  refine ⟨s, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro g h hgh
    rcases g with _ | ⟨ag, bg, mg⟩
    · exact (FreeMor.not_E_none
        ((FreeCategory.exists_cod_iff none).mp
          ((FreeCategory.exists_comp_iff s none).mp hgh.2.1).2.2)).elim
    rcases h with _ | ⟨ah, bh, mh⟩
    · exact (FreeMor.not_E_none
        ((FreeCategory.exists_cod_iff none).mp
          ((FreeCategory.exists_comp_iff s none).mp hgh.2.2).2.2)).elim
    have hbg : bg = false := by
      have h1 := ((FreeCategory.exists_comp_iff s (some ⟨ag, bg, mg⟩)).mp hgh.2.1).1
      exact (congrArg (fun m => match m with | some x => x.1 | none => false) h1).symm
    cases hbg
    have hbh : bh = false := by
      have h1 := ((FreeCategory.exists_comp_iff s (some ⟨ah, bh, mh⟩)).mp hgh.2.2).1
      exact (congrArg (fun m => match m with | some x => x.1 | none => false) h1).symm
    cases hbh
    have hag : ag = false :=
      Bool.eq_false_iff.mpr (fun h => (by decide : ¬ (true ≤ false)) (h ▸ leOfHom mg))
    cases hag
    have hah : ah = false :=
      Bool.eq_false_iff.mpr (fun h => (by decide : ¬ (true ≤ false)) (h ▸ leOfHom mh))
    cases hah
    have hmg : mg = mh := Subsingleton.elim _ _
    cases hmg
    exact ⟨rfl, rfl, rfl⟩
  · intro g₁ g₂ heq
    rcases heq with ⟨hg₁, hg₂, hdom, hcod, hg₁s, huniv⟩
    rcases g₁ with _ | ⟨a₁, b₁, m₁⟩
    · exact FreeMor.not_E_none hg₁
    rcases g₂ with _ | ⟨a₂, b₂, m₂⟩
    · exact FreeMor.not_E_none hg₂
    have ha₁ : a₁ = true := by
      have h1 := ((FreeCategory.exists_comp_iff (some ⟨a₁, b₁, m₁⟩) s).mp hg₁s.2.1).1
      exact congrArg (fun m => match m with | some x => x.1 | none => true) h1
    cases ha₁
    have ha₂ : a₂ = true := by
      have h1 := hdom.symm
      exact congrArg (fun m => match m with | some x => x.1 | none => true) h1
    cases ha₂
    have hb₂ : b₂ = b₁ := by
      have h1 := hcod.symm
      exact congrArg (fun m => match m with | some x => x.2.1 | none => b₁) h1
    cases hb₂
    have hm : m₁ = m₂ := Subsingleton.elim _ _
    cases hm
    have hId :
        exEq FreeCategory.E
          (FreeCategory.comp (some ⟨true, b₁, m₁⟩) (posetIdMor true))
          (FreeCategory.comp (some ⟨true, b₁, m₁⟩) (posetIdMor true)) :=
      ⟨rfl, by simp [posetIdMor, FreeCategory.comp, hg₁],
        by simp [posetIdMor, FreeCategory.comp, hg₁]⟩
    rcases huniv (posetIdMor true) hId with ⟨u, hu, _⟩
    rcases u with _ | ⟨au, bu, mu⟩
    · exact FreeMor.not_E_none
        ((FreeCategory.exists_cod_iff none).mp
          ((FreeCategory.exists_comp_iff s none).mp hu.2.1).2.2)
    have hbu : bu = false := by
      have h1 := ((FreeCategory.exists_comp_iff s (some ⟨au, bu, mu⟩)).mp hu.2.1).1
      exact (congrArg (fun m => match m with | some x => x.1 | none => false) h1).symm
    cases hbu
    have hau : au = true := by
      have h1 := hu.1
      simp only [s, posetHomMor, posetIdMor, FreeCategory.comp, FreeMor.comp_some_same,
        Option.some.injEq] at h1
      exact congrArg Sigma.fst h1
    cases hau
    exact (by decide : ¬ (true ≤ false)) (leOfHom mu)

end Papers.arxiv_2306_09074
