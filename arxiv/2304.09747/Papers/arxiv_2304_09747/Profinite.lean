module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. J. Amsberry, J. A. Bergquist, T. A.
   Horstkamp, M. H. Lee, D. N. Yetter, "Complementation of Subquandles", arXiv:2304.09747 (v1),
   https://arxiv.org/abs/2304.09747, DOI: https://doi.org/10.2140/involve.2025.18.417. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.Subrack
public import PaperLib.Algebra.Quandle.SubrackComplementation
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

import Mathlib.Topology.DiscreteQuotient

/-!
# Profinite Quandles, the Takasaki Adjunction, and Subquandle Lattice Complementation

This module formalizes Section 3.5 (Profinite Quandles) and the non-profiniteness assertion for
Saki--Kiani's rational Takasaki kei from the Abstract of Amsberry, Bergquist, Horstkamp, Lee, and
Yetter, *Complementation of Subquandles* (`arXiv:2304.09747v1`). All declarations live inside
`namespace Papers.«arxiv-2304.09747»` and reuse the canonical inverse system, profinite quandle,
and open conjecture definitions from `PaperLib.Algebra.Quandle.SubrackComplementation`.

## Main declarations (in `Papers.«arxiv-2304.09747»`)
- **Inverse limits & profinite quandles** (recalled 1-to-1 from
  `PaperLib.Algebra.Quandle.SubrackComplementation`): `Quandle.IsInverseSystem`,
  `Quandle.inverseLimitSubquandle`, `Quandle.InverseLimit`, `Quandle.inverseLimitProj`,
  `Quandle.inverseLimitLift`, `Quandle.inverseLimitLiftEquiv`,
  `Quandle.isInvolutory_inverseLimit`, `Quandle.isTrivial_inverseLimit`,
  `Quandle.isInverseSystem_const`, `Quandle.constPUnitInverseLimitEquiv`,
  `Quandle.IsProfinite`, `Quandle.isProfinite_congr`, `Quandle.isProfinite_of_finite`,
  `Quandle.isProfinite_inverseLimit`, `Quandle.isProfinite_iff_nonempty_index`.
- **Category of keis & Takasaki adjunction**: `KeiCat`, `Quandle.takFunctor`, `Quandle.AdTakRel`,
  `Quandle.AdTak`, `Quandle.toAdTak`, `Quandle.AdTak.lift`, `Quandle.AdTak.existsUnique_lift`,
  `Quandle.AdTak.liftEquiv`, `Quandle.adTakFunctor`, `Quandle.adTakAdjunction`.
- **Profinite Takasaki keis & examples**: `Quandle.addGroupInverseLimitSubgroup`,
  `Quandle.AddGroupInverseLimit`, `Quandle.takInverseSystem`, `Quandle.addCoreInverseLimitEquiv`,
  `Quandle.isProfinite_addCore_addGroupInverseLimit`, `Quandle.isProfinite_conj`,
  `Quandle.isProfinite_addCore`, `Quandle.padicIntTakInverseSystem`,
  `Quandle.addCorePadicIntLimitEquiv`, `Quandle.isProfinite_addCore_padicInt`,
  `Quandle.isProfinite_addCore_zHat`, `Quandle.addCoreZHatEquivPiPadicInt`,
  `Quandle.isProfinite_addCore_pi_padicInt`.
- **Trivial profinite quandles**: `Subrack.trivialOrderIsoSet`, `Subrack.booleanAlgebraTrivial`,
  `Subrack.complementedLattice_trivial_of_booleanAlgebra`, `Quandle.isProfinite_trivial`,
  `Quandle.infinite_and_isProfinite_and_complementedLattice_trivial_cantor`.
- **Divisible rigidity & open conjecture**: `Quandle.AddCore.apply_eq_of_divisible_of_finite`,
  `Quandle.not_isProfinite_addCore_of_divisible`, `Quandle.not_isProfinite_addCore_rat`,
  `Quandle.ProfiniteComplementedConjecture`, `Quandle.profiniteComplementedConjecture_def`,
  `Quandle.profiniteComplementedConjecture_iff`,
  `Quandle.complementedLattice_subquandle_addCore_padicInt_of_conjecture`,
  `Quandle.complementedLattice_subquandle_addCore_zHat_of_conjecture`,
  `Quandle.complementedLattice_subquandle_conj_of_conjecture`.

## Source correspondence
`main.tex` (Abstract line 106 and Section 3.5, lines 587--708):
- Abstract (line 106): `Quandle.AddCore.apply_eq_of_divisible_of_finite`,
  `Quandle.not_isProfinite_addCore_of_divisible`, `Quandle.not_isProfinite_addCore_rat`.
- §3.5 `InverseSystem` & `\label{limit}` (lines 590--620): `Quandle.IsInverseSystem`,
  `Quandle.InverseLimit`, `Quandle.inverseLimitLiftEquiv`, `Quandle.IsProfinite`,
  `Quandle.isProfinite_of_finite`, `Quandle.isProfinite_iff_nonempty_index`.
- `\label{Profinite Construction}` (lines 623--669): `KeiCat`, `Quandle.takFunctor`,
  `Quandle.AdTak`, `Quandle.AdTak.existsUnique_lift`, `Quandle.adTakFunctor`,
  `Quandle.adTakAdjunction`, `Quandle.AddGroupInverseLimit`, `Quandle.addCoreInverseLimitEquiv`,
  `Quandle.isProfinite_addCore_addGroupInverseLimit`.
- Examples (`\Z_p`, `\hat{\Z} = \prod_p \Z_p`, `\Conj(G)`, lines 673--685):
  `Quandle.isProfinite_conj`, `Quandle.isProfinite_addCore`, `Quandle.addCorePadicIntLimitEquiv`,
  `Quandle.isProfinite_addCore_padicInt`, `Quandle.isProfinite_addCore_zHat`,
  `Quandle.addCoreZHatEquivPiPadicInt`, `Quandle.isProfinite_addCore_pi_padicInt`.
- Trivial profinite quandles & open conjecture (lines 689--708): `Subrack.trivialOrderIsoSet`,
  `Subrack.booleanAlgebraTrivial`, `Subrack.complementedLattice_trivial_of_booleanAlgebra`,
  `Quandle.isProfinite_trivial`,
  `Quandle.infinite_and_isProfinite_and_complementedLattice_trivial_cantor`,
  `Quandle.ProfiniteComplementedConjecture`,
  `Quandle.complementedLattice_subquandle_addCore_padicInt_of_conjecture`,
  `Quandle.complementedLattice_subquandle_addCore_zHat_of_conjecture`,
  `Quandle.complementedLattice_subquandle_conj_of_conjecture`.

## Formalization notes
None. Note on left vs. right convention: the source writes quandles right-distributively with
Takasaki operation $x \triangleright_d y = 2y - x$, whereas `Mathlib.Algebra.Quandle` and
`PaperLib.Algebra.Quandle` use left-distributive actions `y ◃ x = 2 • y - x`; accordingly the
defining relation $x \triangleright y - 2y + x$ of $\mathrm{AdTak}(K)$ corresponds identically to
`Finsupp.single (y ◃ x) 1 - 2 • Finsupp.single y 1 + Finsupp.single x 1`.
-/

public section

namespace Papers.arxiv_2304_09747

open CategoryTheory
open scoped Quandles

universe u v w

/-! ### 1. Recalls of Inverse Systems, Inverse Limits, and Profinite Quandles -/

namespace Quandle

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.IsInverseSystem`. -/
abbrev IsInverseSystem := @_root_.Quandle.IsInverseSystem

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isInverseSystem_def`. -/
abbrev isInverseSystem_def := @_root_.Quandle.isInverseSystem_def

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isInverseSystem_iff`. -/
abbrev isInverseSystem_iff := @_root_.Quandle.isInverseSystem_iff

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitSubquandle`. -/
abbrev inverseLimitSubquandle := @_root_.Quandle.inverseLimitSubquandle

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitSubquandle_def`. -/
abbrev inverseLimitSubquandle_def := @_root_.Quandle.inverseLimitSubquandle_def

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.mem_inverseLimitSubquandle`. -/
abbrev mem_inverseLimitSubquandle := @_root_.Quandle.mem_inverseLimitSubquandle

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.InverseLimit`. -/
abbrev InverseLimit := @_root_.Quandle.InverseLimit

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitProj`. -/
abbrev inverseLimitProj := @_root_.Quandle.inverseLimitProj

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitProj_def`. -/
abbrev inverseLimitProj_def := @_root_.Quandle.inverseLimitProj_def

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitProj_apply`. -/
abbrev inverseLimitProj_apply := @_root_.Quandle.inverseLimitProj_apply

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.map_comp_inverseLimitProj`. -/
abbrev map_comp_inverseLimitProj := @_root_.Quandle.map_comp_inverseLimitProj

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.map_inverseLimitProj`. -/
abbrev map_inverseLimitProj := @_root_.Quandle.map_inverseLimitProj

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitLift`. -/
abbrev inverseLimitLift := @_root_.Quandle.inverseLimitLift

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.val_inverseLimitLift_apply`. -/
abbrev val_inverseLimitLift_apply := @_root_.Quandle.val_inverseLimitLift_apply

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitProj_comp_lift`. -/
abbrev inverseLimitProj_comp_lift := @_root_.Quandle.inverseLimitProj_comp_lift

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitLift_unique`. -/
abbrev inverseLimitLift_unique := @_root_.Quandle.inverseLimitLift_unique

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitLiftEquiv`. -/
abbrev inverseLimitLiftEquiv := @_root_.Quandle.inverseLimitLiftEquiv

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitLiftEquiv_apply`. -/
abbrev inverseLimitLiftEquiv_apply := @_root_.Quandle.inverseLimitLiftEquiv_apply

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.inverseLimitLiftEquiv_symm_apply`. -/
abbrev inverseLimitLiftEquiv_symm_apply := @_root_.Quandle.inverseLimitLiftEquiv_symm_apply

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isInvolutory_inverseLimit`. -/
abbrev isInvolutory_inverseLimit := @_root_.Quandle.isInvolutory_inverseLimit

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isTrivial_inverseLimit`. -/
abbrev isTrivial_inverseLimit := @_root_.Quandle.isTrivial_inverseLimit

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isInverseSystem_const`. -/
abbrev isInverseSystem_const := @_root_.Quandle.isInverseSystem_const

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.constPUnitInverseLimitEquiv`. -/
abbrev constPUnitInverseLimitEquiv := @_root_.Quandle.constPUnitInverseLimitEquiv

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.IsProfinite`. -/
abbrev IsProfinite := @_root_.Quandle.IsProfinite

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isProfinite_def`. -/
abbrev isProfinite_def := @_root_.Quandle.isProfinite_def

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isProfinite_iff`. -/
abbrev isProfinite_iff := @_root_.Quandle.isProfinite_iff

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isProfinite_congr`. -/
abbrev isProfinite_congr := @_root_.Quandle.isProfinite_congr

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isProfinite_of_finite`. -/
abbrev isProfinite_of_finite := @_root_.Quandle.isProfinite_of_finite

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isProfinite_inverseLimit`. -/
abbrev isProfinite_inverseLimit := @_root_.Quandle.isProfinite_inverseLimit

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.isProfinite_iff_nonempty_index`. -/
abbrev isProfinite_iff_nonempty_index := @_root_.Quandle.isProfinite_iff_nonempty_index

end Quandle

/-! ### 2. Category `KeiCat`, Takasaki Functor `Tak`, and Left Adjoint `AdTak ⊣ Tak` -/

/-- Bundled category `KeiCat` of keis (involutory quandles) and quandle homomorphisms. -/
structure KeiCat : Type (u + 1) where
  /-- Underlying carrier type of the kei. -/
  carrier : Type u
  /-- Quandle structure on `carrier`. -/
  [quandle : _root_.Quandle carrier]
  /-- Involutivity (`x ◃ (x ◃ y) = y`) on `carrier`. -/
  isInvolutory : Rack.IsInvolutory carrier

namespace KeiCat

/-- Coercion from an object of `KeiCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort KeiCat.{u} (Type u) :=
  ⟨KeiCat.carrier⟩

/-- Canonical quandle instance on the underlying carrier of an object `X : KeiCat`. -/
instance instQuandle (X : KeiCat.{u}) : _root_.Quandle X :=
  X.quandle

/-- Bundles a quandle `K` equipped with `hK : Rack.IsInvolutory K` as an object of `KeiCat`. -/
abbrev of (K : Type u) [_root_.Quandle K] (hK : Rack.IsInvolutory K) : KeiCat.{u} :=
  ⟨K, hK⟩

/-- Carrier of `KeiCat.of K hK` is `K`. -/
theorem coe_of (K : Type u) [_root_.Quandle K] (hK : Rack.IsInvolutory K) :
    (of K hK : Type u) = K := by
  rfl

/-- Morphisms in `KeiCat` are quandle (shelf) homomorphisms `X →◃ Y`. -/
@[ext]
structure Hom (X Y : KeiCat.{u}) where
  /-- Wraps a `ShelfHom` as a morphism in `KeiCat`. -/
  ofHom ::
  /-- Underlying `ShelfHom` of a morphism in `KeiCat`. -/
  hom : X →◃ Y

/-- Category structure on `KeiCat.{u}` with identity `ShelfHom.id` and composition of shelf
homomorphisms. -/
instance instCategory : CategoryTheory.Category KeiCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨ShelfHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := Hom.ext (ShelfHom.comp_id _)
  comp_id _ := Hom.ext (ShelfHom.id_comp _)
  assoc _ _ _ := Hom.ext (ShelfHom.comp_assoc _ _ _).symm

/-- Underlying `ShelfHom` of the identity morphism in `KeiCat`. -/
@[simp]
theorem hom_id (X : KeiCat.{u}) : (𝟙 X : X ⟶ X).hom = ShelfHom.id X := by
  rfl

/-- Underlying `ShelfHom` of a composite morphism `f ≫ g` in `KeiCat`. -/
@[simp]
theorem hom_comp {X Y Z : KeiCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := by
  rfl

/-- `KeiCat` is inhabited by the one-point trivial kei `Shelf.Trivial PUnit`. -/
instance instInhabited : Inhabited KeiCat.{u} :=
  ⟨of (Shelf.Trivial PUnit.{u + 1}) fun _ _ ↦ rfl⟩

end KeiCat

namespace Quandle

/-- Morphism in `KeiCat` induced by an additive group homomorphism `f : A →+ B` between Takasaki
keis `AddCore A` and `AddCore B`. -/
def addCoreKeiHom {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    KeiCat.of (_root_.Quandle.AddCore A) Rack.isInvolutory_addCore ⟶
      KeiCat.of (_root_.Quandle.AddCore B) Rack.isInvolutory_addCore :=
  ⟨_root_.Quandle.AddCore.map f⟩

/-- Underlying `ShelfHom` of `addCoreKeiHom f` is `Quandle.AddCore.map f`. -/
@[simp]
theorem addCoreKeiHom_hom {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (addCoreKeiHom f).hom = _root_.Quandle.AddCore.map f := by
  rfl

/-- The Takasaki functor $\mathrm{Tak} \colon \mathbf{Ab} \to \mathbf{Kei}$ sending each abelian
group `A` to its Takasaki kei `Quandle.AddCore A` and each homomorphism `f` to `AddCore.map f`. -/
@[expose]
def takFunctor : AddCommGrpCat.{u} ⥤ KeiCat.{u} where
  obj A := KeiCat.of (_root_.Quandle.AddCore A) Rack.isInvolutory_addCore
  map f := ⟨_root_.Quandle.AddCore.map f.hom⟩
  map_id _ := KeiCat.Hom.ext _root_.Quandle.AddCore.map_id
  map_comp f g := KeiCat.Hom.ext (_root_.Quandle.AddCore.map_comp g.hom f.hom)

/-- Object action of `takFunctor`. -/
@[simp]
theorem takFunctor_obj (A : AddCommGrpCat.{u}) :
    takFunctor.obj A = KeiCat.of (_root_.Quandle.AddCore A) Rack.isInvolutory_addCore := by
  rfl

/-- Morphism action of `takFunctor`. -/
@[simp]
theorem takFunctor_map {A B : AddCommGrpCat.{u}} (f : A ⟶ B) :
    (takFunctor.map f).hom = _root_.Quandle.AddCore.map f.hom := by
  rfl

/-- Defining relation subgroup of the free abelian group `K →₀ ℤ` generated by
`e_{y ◃ x} - 2 e_y + e_x` (corresponding to $x \triangleright y - 2y + x$ in right-action notation)
for a quandle `K`. -/
noncomputable def AdTakRel (K : Type u) [_root_.Quandle K] : AddSubgroup (K →₀ ℤ) :=
  AddSubgroup.closure
    {v : K →₀ ℤ | ∃ x y : K,
      v = Finsupp.single (y ◃ x) 1 - 2 • Finsupp.single y 1 + Finsupp.single x 1}

/-- Definitional unfolding of `AdTakRel`. -/
theorem adTakRel_def (K : Type u) [_root_.Quandle K] :
    AdTakRel K = AddSubgroup.closure
      {v : K →₀ ℤ | ∃ x y : K,
        v = Finsupp.single (y ◃ x) 1 - 2 • Finsupp.single y 1 + Finsupp.single x 1} := by
  rfl

/-- Every generator `e_{y ◃ x} - 2 e_y + e_x` lies in `AdTakRel K`. -/
theorem generator_mem_adTakRel {K : Type u} [_root_.Quandle K] (x y : K) :
    Finsupp.single (y ◃ x) 1 - 2 • Finsupp.single y 1 + Finsupp.single x 1 ∈ AdTakRel K :=
  AddSubgroup.subset_closure ⟨x, y, rfl⟩

/-- Left-adjoint Takasaki group $\mathrm{AdTak}(K) = \mathbb{Z}^{(K)} / \mathrm{AdTakRel}(K)$ of a
quandle `K`. -/
abbrev AdTak (K : Type u) [_root_.Quandle K] : Type u :=
  (K →₀ ℤ) ⧸ AdTakRel K

/-- Canonical unit shelf homomorphism $\eta \colon K \to \mathrm{Tak}(\mathrm{AdTak}(K))$ sending
each `x : K` to the residue class of the basis element `Finsupp.single x 1`. -/
noncomputable def toAdTak (K : Type u) [_root_.Quandle K] :
    K →◃ _root_.Quandle.AddCore (AdTak K) where
  toFun x := _root_.Quandle.AddCore.ofVal (QuotientAddGroup.mk (Finsupp.single x 1))
  map_act' {u v} := by
    rw [_root_.Quandle.AddCore.act_eq_two_nsmul_sub]
    ext
    change QuotientAddGroup.mk (Finsupp.single (u ◃ v) 1) =
      QuotientAddGroup.mk (2 • Finsupp.single u 1 - Finsupp.single v 1)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have heq :
        Finsupp.single (u ◃ v) (1 : ℤ) - (2 • Finsupp.single u 1 - Finsupp.single v 1) =
          Finsupp.single (u ◃ v) 1 - 2 • Finsupp.single u 1 + Finsupp.single v 1 := by
      abel
    rw [heq]
    exact generator_mem_adTakRel v u

/-- Evaluation of `toAdTak K` at `x : K`. -/
@[simp, grind =]
theorem toAdTak_apply {K : Type u} [_root_.Quandle K] (x : K) :
    toAdTak K x = _root_.Quandle.AddCore.ofVal (QuotientAddGroup.mk (Finsupp.single x 1)) := by
  rfl

namespace AdTak

private noncomputable def freeLift {K : Type u} {A : Type v} [AddCommGroup A] (g : K → A) :
    (K →₀ ℤ) →+ A where
  toFun v := v.sum fun x k ↦ k • g x
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)

private theorem freeLift_single {K : Type u} {A : Type v} [AddCommGroup A] (g : K → A)
    (x : K) (k : ℤ) :
    freeLift g (Finsupp.single x k) = k • g x := by
  change (Finsupp.single x k).sum (fun y m ↦ m • g y) = k • g x
  exact Finsupp.sum_single_index (zero_zsmul (g x))

/-- Universal additive group homomorphism `AdTak K →+ A` induced by a quandle homomorphism
`φ : K →◃ AddCore A` into a Takasaki kei. -/
noncomputable def lift {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    (φ : K →◃ _root_.Quandle.AddCore A) : AdTak K →+ A :=
  QuotientAddGroup.lift (AdTakRel K) (freeLift fun x ↦ (φ x).val) fun v hv ↦ by
    refine AddSubgroup.closure_induction (p := fun w _ ↦ freeLift (fun x ↦ (φ x).val) w = 0)
      ?_ (map_zero _) (fun _ _ _ _ hu hw ↦ by rw [map_add, hu, hw, add_zero])
      (fun _ _ hu ↦ by rw [map_neg, hu, neg_zero]) hv
    rintro _ ⟨x, y, rfl⟩
    have hact : (φ (y ◃ x)).val = 2 • (φ y).val - (φ x).val := by
      rw [φ.map_act, _root_.Quandle.AddCore.act_eq_two_nsmul_sub,
        _root_.Quandle.AddCore.val_ofVal]
    rw [map_add, map_sub, map_nsmul, freeLift_single, freeLift_single, freeLift_single,
      one_zsmul, one_zsmul, one_zsmul, hact]
    abel

/-- Evaluation of `AdTak.lift φ` on the class of `Finsupp.single x 1`. -/
@[simp, grind =]
theorem lift_mk_single_one {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    (φ : K →◃ _root_.Quandle.AddCore A) (x : K) :
    lift φ (QuotientAddGroup.mk (Finsupp.single x 1)) = (φ x).val := by
  change freeLift (fun z ↦ (φ z).val) (Finsupp.single x 1) = (φ x).val
  rw [freeLift_single, one_zsmul]

/-- `AdTak.lift φ` factors `φ` through `toAdTak K`. -/
@[simp]
theorem map_lift_comp_toAdTak {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    (φ : K →◃ _root_.Quandle.AddCore A) :
    (_root_.Quandle.AddCore.map (lift φ)).comp (toAdTak K) = φ := by
  ext x
  simp

/-- Two additive homomorphisms out of `AdTak K` are equal iff their induced shelf maps from `K`
agree. -/
theorem hom_ext {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    {ψ₁ ψ₂ : AdTak K →+ A}
    (h : (_root_.Quandle.AddCore.map ψ₁).comp (toAdTak K) =
      (_root_.Quandle.AddCore.map ψ₂).comp (toAdTak K)) :
    ψ₁ = ψ₂ := by
  ext x
  exact congrArg _root_.Quandle.AddCore.val (DFunLike.congr_fun h x)

/-- Uniqueness of the abelian-group factorization `AdTak K →+ A` of `φ : K →◃ AddCore A`. -/
theorem lift_unique {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    (φ : K →◃ _root_.Quandle.AddCore A) (φ' : AdTak K →+ A)
    (hφ' : (_root_.Quandle.AddCore.map φ').comp (toAdTak K) = φ) :
    φ' = lift φ :=
  hom_ext (hφ'.trans (map_lift_comp_toAdTak φ).symm)

/-- Universal factorization of a morphism `φ : K →◃ AddCore A` through a unique homomorphism of
abelian groups `φ' : AdTak K →+ A`. -/
theorem existsUnique_lift {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    (φ : K →◃ _root_.Quandle.AddCore A) :
    ∃! φ' : AdTak K →+ A, (_root_.Quandle.AddCore.map φ').comp (toAdTak K) = φ :=
  ⟨lift φ, map_lift_comp_toAdTak φ, lift_unique φ⟩

/-- Universal property of `AdTak` as a bijection `(K →◃ AddCore A) ≃ (AdTak K →+ A)`. -/
noncomputable def liftEquiv (K : Type u) [_root_.Quandle K] (A : Type v) [AddCommGroup A] :
    (K →◃ _root_.Quandle.AddCore A) ≃ (AdTak K →+ A) where
  toFun := lift
  invFun φ' := (_root_.Quandle.AddCore.map φ').comp (toAdTak K)
  left_inv := map_lift_comp_toAdTak
  right_inv φ' := (lift_unique _ φ' rfl).symm

/-- Forward evaluation of `AdTak.liftEquiv`. -/
@[simp]
theorem liftEquiv_apply {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    (φ : K →◃ _root_.Quandle.AddCore A) :
    liftEquiv K A φ = lift φ := by
  rfl

/-- Inverse evaluation of `AdTak.liftEquiv`. -/
@[simp]
theorem liftEquiv_symm_apply {K : Type u} [_root_.Quandle K] {A : Type v} [AddCommGroup A]
    (φ' : AdTak K →+ A) :
    (liftEquiv K A).symm φ' = (_root_.Quandle.AddCore.map φ').comp (toAdTak K) := by
  rfl

/-- Functorial action of `AdTak` on quandle homomorphisms `f : K₁ →◃ K₂`. -/
noncomputable def map {K₁ : Type u} [_root_.Quandle K₁] {K₂ : Type v} [_root_.Quandle K₂]
    (f : K₁ →◃ K₂) : AdTak K₁ →+ AdTak K₂ :=
  lift ((toAdTak K₂).comp f)

/-- Intertwining identity `(AddCore.map (AdTak.map f)).comp (toAdTak K₁) = (toAdTak K₂).comp f`. -/
@[simp]
theorem map_comp_toAdTak {K₁ : Type u} [_root_.Quandle K₁] {K₂ : Type v} [_root_.Quandle K₂]
    (f : K₁ →◃ K₂) :
    (_root_.Quandle.AddCore.map (map f)).comp (toAdTak K₁) = (toAdTak K₂).comp f :=
  map_lift_comp_toAdTak _

/-- `AdTak.map` preserves identity homomorphisms. -/
@[simp]
theorem map_id (K : Type u) [_root_.Quandle K] :
    map (ShelfHom.id K) = AddMonoidHom.id (AdTak K) :=
  (lift_unique _ (AddMonoidHom.id (AdTak K)) <| by
    rw [_root_.Quandle.AddCore.map_id, ShelfHom.id_comp, ShelfHom.comp_id]).symm

/-- `AdTak.map` respects composition of quandle homomorphisms. -/
theorem map_comp {K₁ : Type u} [_root_.Quandle K₁] {K₂ : Type v} [_root_.Quandle K₂]
    {K₃ : Type w} [_root_.Quandle K₃] (g : K₂ →◃ K₃) (f : K₁ →◃ K₂) :
    map (g.comp f) = (map g).comp (map f) :=
  (lift_unique _ ((map g).comp (map f)) <| by
    rw [_root_.Quandle.AddCore.map_comp, ShelfHom.comp_assoc, map_comp_toAdTak,
      ← ShelfHom.comp_assoc, map_comp_toAdTak, ShelfHom.comp_assoc]).symm

end AdTak

/-- Left-adjoint functor $\mathrm{AdTak} \colon \mathbf{Kei} \to \mathbf{Ab}$ sending a kei `K` to
`AddCommGrpCat.of (AdTak K)` and `f` to `AdTak.map f.hom`. -/
@[expose]
noncomputable def adTakFunctor : KeiCat.{u} ⥤ AddCommGrpCat.{u} where
  obj K := AddCommGrpCat.of (AdTak K)
  map f := AddCommGrpCat.ofHom (AdTak.map f.hom)
  map_id K := AddCommGrpCat.hom_ext (AdTak.map_id K)
  map_comp f g := AddCommGrpCat.hom_ext (AdTak.map_comp g.hom f.hom)

/-- Object action of `adTakFunctor`. -/
@[simp]
theorem adTakFunctor_obj (K : KeiCat.{u}) :
    adTakFunctor.obj K = AddCommGrpCat.of (AdTak K) := by
  rfl

/-- Morphism action of `adTakFunctor`. -/
@[simp]
theorem adTakFunctor_map {K₁ K₂ : KeiCat.{u}} (f : K₁ ⟶ K₂) :
    (adTakFunctor.map f).hom = AdTak.map f.hom := by
  rfl

/-- Explicit categorical adjunction $\mathrm{AdTak} \dashv \mathrm{Tak}$ between
`adTakFunctor : KeiCat.{u} ⥤ AddCommGrpCat.{u}` and
`takFunctor : AddCommGrpCat.{u} ⥤ KeiCat.{u}`. -/
noncomputable def adTakAdjunction : adTakFunctor.{u} ⊣ takFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv K A :=
        { toFun ψ := ⟨(_root_.Quandle.AddCore.map ψ.hom).comp (toAdTak K)⟩
          invFun φ := AddCommGrpCat.ofHom (AdTak.lift φ.hom)
          left_inv ψ := AddCommGrpCat.hom_ext ((AdTak.liftEquiv K A).right_inv ψ.hom)
          right_inv φ := KeiCat.Hom.ext ((AdTak.liftEquiv K A).left_inv φ.hom) }
      homEquiv_naturality_left_symm {K' K A} f g :=
        AddCommGrpCat.hom_ext <| (AdTak.lift_unique _ _ <| by
          change (_root_.Quandle.AddCore.map ((AdTak.lift g.hom).comp (AdTak.map f.hom))).comp
            (toAdTak K') = (f ≫ g).hom
          rw [_root_.Quandle.AddCore.map_comp, ShelfHom.comp_assoc, AdTak.map_comp_toAdTak,
            ← ShelfHom.comp_assoc]
          exact DFunLike.ext _ _ fun x ↦
            _root_.Quandle.AddCore.ext (AdTak.lift_mk_single_one g.hom (f.hom x))).symm
      homEquiv_naturality_right _ _ := KeiCat.Hom.ext (DFunLike.ext _ _ fun _ ↦ rfl) }

/-- `adTakFunctor` is a left adjoint. -/
instance instIsLeftAdjointAdTakFunctor : adTakFunctor.{u}.IsLeftAdjoint :=
  ⟨takFunctor.{u}, ⟨adTakAdjunction.{u}⟩⟩

/-- `takFunctor` is a right adjoint (and therefore preserves all categorical limits). -/
instance instIsRightAdjointTakFunctor : takFunctor.{u}.IsRightAdjoint :=
  ⟨adTakFunctor.{u}, ⟨adTakAdjunction.{u}⟩⟩

/-! ### 3. Inverse Limits of Finite Abelian Groups Give Profinite Takasaki Keis -/

section AddGroupInverseLimit
variable {ι : Type v} [Preorder ι] (A : ι → Type u) [∀ i, AddCommGroup (A i)]
  (f : ∀ ⦃i j : ι⦄, i ≤ j → (A j →+ A i))

/-- Additive subgroup of compatible threads `{a : ∀ i, A i | ∀ i ≤ j, f hij (a j) = a i}` in the
direct product `∀ i, A i`. -/
def addGroupInverseLimitSubgroup : AddSubgroup (∀ i, A i) where
  carrier := {a : ∀ i, A i | ∀ ⦃i j : ι⦄ (hij : i ≤ j), f hij (a j) = a i}
  add_mem' {a b} ha hb i j hij := by
    change f hij (a j + b j) = a i + b i
    rw [map_add, ha hij, hb hij]
  zero_mem' _ _ _ := map_zero _
  neg_mem' {a} ha i j hij := by
    change f hij (-a j) = -a i
    rw [map_neg, ha hij]

/-- Membership in `addGroupInverseLimitSubgroup`. -/
@[simp, grind =]
theorem mem_addGroupInverseLimitSubgroup {a : ∀ i, A i} :
    a ∈ addGroupInverseLimitSubgroup A f ↔ ∀ ⦃i j : ι⦄ (hij : i ≤ j), f hij (a j) = a i :=
  Iff.rfl

/-- Additive-group inverse limit $\varprojlim_{i \in \iota} A_i$ of an inverse system of abelian
groups. -/
abbrev AddGroupInverseLimit : Type (max v u) :=
  ↥(addGroupInverseLimitSubgroup A f)

/-- Inverse system property for the family of Takasaki keis `AddCore (A i)` with bonding maps
`AddCore.map (f hij)` induced by an inverse system of abelian groups `(A, f)`. -/
theorem takInverseSystem
    (f_id : ∀ i : ι, f (le_refl i) = AddMonoidHom.id (A i))
    (f_comp : ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k),
      f (le_trans hij hjk) = (f hij).comp (f hjk)) :
    _root_.Quandle.IsInverseSystem (fun i ↦ _root_.Quandle.AddCore (A i))
      (fun ⦃_ _⦄ hij ↦ _root_.Quandle.AddCore.map (f hij)) :=
  ⟨fun i ↦ by dsimp only; rw [f_id i]; exact _root_.Quandle.AddCore.map_id,
   fun _ _ _ hij hjk ↦ by
     dsimp only; rw [f_comp hij hjk]; exact _root_.Quandle.AddCore.map_comp _ _⟩

/-- Canonical quandle isomorphism identifying the Takasaki kei of the additive inverse limit
`AddGroupInverseLimit A f` with the quandle inverse limit
`Quandle.InverseLimit (fun i ↦ Quandle.AddCore (A i)) (fun ⦃_ _⦄ hij ↦ Quandle.AddCore.map (f hij))`
under coordinatewise operations. -/
def addCoreInverseLimitEquiv :
    _root_.Quandle.AddCore (AddGroupInverseLimit A f) ≃◃
      _root_.Quandle.InverseLimit (fun i ↦ _root_.Quandle.AddCore (A i))
        (fun ⦃_ _⦄ hij ↦ _root_.Quandle.AddCore.map (f hij)) where
  toFun x := ⟨fun i ↦ _root_.Quandle.AddCore.ofVal (x.val.val i),
    fun _ _ hij ↦ _root_.Quandle.AddCore.ext (x.val.property hij)⟩
  invFun q := _root_.Quandle.AddCore.ofVal ⟨fun i ↦ (q.val i).val,
    fun _ _ hij ↦ congrArg _root_.Quandle.AddCore.val (q.property hij)⟩
  left_inv x := by ext; rfl
  right_inv q := by ext i; rfl
  map_act' := by intro x y; ext i; rfl

/-- Coordinate evaluation of `addCoreInverseLimitEquiv`. -/
@[simp, grind =]
theorem val_addCoreInverseLimitEquiv_apply
    (x : _root_.Quandle.AddCore (AddGroupInverseLimit A f)) (i : ι) :
    (addCoreInverseLimitEquiv A f x).val i =
      _root_.Quandle.AddCore.ofVal (x.val.val i) := by
  rfl

end AddGroupInverseLimit

/-- Every directed inverse system of finite abelian groups yields a profinite Takasaki kei under
coordinatewise operations. -/
theorem isProfinite_addCore_addGroupInverseLimit {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)]
    (A : ι → Type u) [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (A j →+ A i))
    (f_id : ∀ i : ι, f (le_refl i) = AddMonoidHom.id (A i))
    (f_comp : ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k),
      f (le_trans hij hjk) = (f hij).comp (f hjk)) :
    _root_.Quandle.IsProfinite (_root_.Quandle.AddCore (AddGroupInverseLimit A f)) ∧
      Rack.IsInvolutory (_root_.Quandle.AddCore (AddGroupInverseLimit A f)) :=
  ⟨_root_.Quandle.isProfinite_iff.mpr
      ⟨ι, ‹Preorder ι›, ‹IsDirected ι (· ≤ ·)›,
        fun i ↦ _root_.Quandle.AddCore (A i),
        inferInstance,
        fun i ↦ Finite.of_equiv (A i) (_root_.Quandle.AddCore.equiv (A i)).symm,
        fun ⦃_ _⦄ hij ↦ _root_.Quandle.AddCore.map (f hij),
        takInverseSystem A f f_id f_comp,
        ⟨addCoreInverseLimitEquiv A f⟩⟩,
    Rack.isInvolutory_addCore⟩

/-! ### 4. Profinite Examples: `Conj G`, `AddCore A`, `ℤ_p`, `ℤ̂`, and `∏_p ℤ_p` -/

private abbrev conjQuotientObj (G : Type u) [Group G] [TopologicalSpace G]
    (i : (OpenNormalSubgroup G)ᵒᵈ) : Type u :=
  _root_.Quandle.Conj (G ⧸ (OrderDual.ofDual i).toSubgroup)

private def conjQuotientMap (G : Type u) [Group G] [TopologicalSpace G]
    ⦃i j : (OpenNormalSubgroup G)ᵒᵈ⦄ (hij : i ≤ j) :
    conjQuotientObj G j →◃ conjQuotientObj G i :=
  _root_.Quandle.Conj.map
    (QuotientGroup.map (OrderDual.ofDual j).toSubgroup (OrderDual.ofDual i).toSubgroup
      (MonoidHom.id G) fun _ hx ↦ hij hx)

private theorem isInverseSystem_conjQuotient (G : Type u) [Group G] [TopologicalSpace G] :
    _root_.Quandle.IsInverseSystem (conjQuotientObj G) (conjQuotientMap G) :=
  ⟨fun _ ↦ ShelfHom.ext (funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl),
   fun _ _ _ _ _ ↦ ShelfHom.ext (funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl)⟩

/-- For every profinite topological group `G`, the conjugation quandle `Quandle.Conj G` is
profinite, realized as the inverse limit of `Conj (G ⧸ U)` over `(OpenNormalSubgroup G)ᵒᵈ`. -/
theorem isProfinite_conj (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] :
    _root_.Quandle.IsProfinite (_root_.Quandle.Conj G) := by
  have hfin (i : (OpenNormalSubgroup G)ᵒᵈ) : Finite (conjQuotientObj G i) := by
    have : Subgroup.FiniteIndex (OrderDual.ofDual i).toSubgroup :=
      (OrderDual.ofDual i).toOpenSubgroup.finiteIndex_of_finite_quotient
    exact Subgroup.fintypeQuotientOfFiniteIndex.finite
  let φ : _root_.Quandle.Conj G →◃
      _root_.Quandle.InverseLimit (conjQuotientObj G) (conjQuotientMap G) :=
    { toFun := fun g ↦ ⟨fun i ↦ QuotientGroup.mk (s := (OrderDual.ofDual i).toSubgroup) g,
        fun _ _ _ ↦ rfl⟩
      map_act' := fun {x y} ↦ _root_.Quandle.InverseLimit.ext fun i ↦ by
        change QuotientGroup.mk (s := (OrderDual.ofDual i).toSubgroup) (x * y * x⁻¹) =
          (_root_.Quandle.Conj.map (QuotientGroup.mk' (OrderDual.ofDual i).toSubgroup) x) ◃
            (_root_.Quandle.Conj.map (QuotientGroup.mk' (OrderDual.ofDual i).toSubgroup) y)
        rw [← (_root_.Quandle.Conj.map (QuotientGroup.mk' (OrderDual.ofDual i).toSubgroup)).map_act]
        rfl }
  have hbij : Function.Bijective φ := by
    refine ⟨fun g₁ g₂ hg ↦ ?_, fun q ↦ ?_⟩
    · by_contra hne
      have h1 : (1 : G) ∈ ({g₁⁻¹ * g₂}ᶜ : Set G) :=
        fun h12 ↦ hne (inv_mul_eq_one.mp (Set.mem_singleton_iff.mp h12).symm)
      obtain ⟨U, hU⟩ :=
        ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton h1
      have hmk : QuotientGroup.mk (s := U.toSubgroup) g₁ = QuotientGroup.mk g₂ :=
        congrFun (congrArg Subtype.val hg) (OrderDual.toDual U)
      exact hU (QuotientGroup.eq.mp hmk) rfl
    · let F : OpenNormalSubgroup G → Set G := fun U ↦
        {x : G | QuotientGroup.mk (s := U.toSubgroup) x = q.val (OrderDual.toDual U)}
      have hne (U : OpenNormalSubgroup G) : (F U).Nonempty := by
        obtain ⟨g, hg⟩ :=
          QuotientGroup.mk_surjective (s := U.toSubgroup) (q.val (OrderDual.toDual U))
        exact ⟨g, hg⟩
      have hcl (U : OpenNormalSubgroup G) : IsClosed (F U) := by
        obtain ⟨g, hg⟩ :=
          QuotientGroup.mk_surjective (s := U.toSubgroup) (q.val (OrderDual.toDual U))
        have hcoset : F U = (g * ·) '' (U : Set G) := by
          ext x
          simp only [F, Set.mem_ofPred_eq, ← hg, eq_comm (b := QuotientGroup.mk g),
            QuotientGroup.eq, Set.mem_image]
          refine ⟨fun h ↦ ⟨g⁻¹ * x, h, mul_inv_cancel_left g x⟩, ?_⟩
          rintro ⟨u, hu, rfl⟩
          rw [inv_mul_cancel_left]
          exact hu
        rw [hcoset]
        exact (Homeomorph.mulLeft g).isClosedMap _ U.toOpenSubgroup.isClosed
      have hsub {U V : OpenNormalSubgroup G} (hUV : U ≤ V) : F U ⊆ F V := fun x hx ↦ by
        simp only [F, Set.mem_ofPred_eq] at hx ⊢
        rw [← q.property (show OrderDual.toDual V ≤ OrderDual.toDual U from hUV), ← hx]
        rfl
      have hdir : Directed (· ⊇ ·) F := fun U V ↦ ⟨U ⊓ V, hsub inf_le_left, hsub inf_le_right⟩
      obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F hdir hne (fun U ↦ (hcl U).isCompact) hcl
      refine ⟨g, _root_.Quandle.InverseLimit.ext fun i ↦ ?_⟩
      exact Set.mem_iInter.mp hg (OrderDual.ofDual i)
  exact _root_.Quandle.isProfinite_iff.mpr
    ⟨(OpenNormalSubgroup G)ᵒᵈ, inferInstance, inferInstance, conjQuotientObj G, inferInstance,
      hfin, conjQuotientMap G, isInverseSystem_conjQuotient G,
      ⟨ShelfEquiv.ofBijective φ hbij⟩⟩

/-- For every profinite topological abelian group `A`, its Takasaki kei `Quandle.AddCore A` is
profinite. -/
theorem isProfinite_addCore (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] :
    _root_.Quandle.IsProfinite (_root_.Quandle.AddCore A) := by
  let ι := (OpenNormalAddSubgroup A)ᵒᵈ
  let Q : ι → Type u := fun i ↦ A ⧸ (OrderDual.ofDual i).toAddSubgroup
  let f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →+ Q i) := fun i j hij ↦
    QuotientAddGroup.map (OrderDual.ofDual j).toAddSubgroup (OrderDual.ofDual i).toAddSubgroup
      (AddMonoidHom.id A) fun _ hx ↦ hij hx
  have hf_id (i : ι) : f (le_refl i) = AddMonoidHom.id (Q i) :=
    AddMonoidHom.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  have hf_comp : ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k),
      f (le_trans hij hjk) = (f hij).comp (f hjk) :=
    fun _ _ _ _ _ ↦ AddMonoidHom.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  have hfin (i : ι) : Finite (Q i) := by
    have : AddSubgroup.FiniteIndex (OrderDual.ofDual i).toAddSubgroup :=
      (OrderDual.ofDual i).toOpenAddSubgroup.finiteIndex_of_finite_quotient
    exact AddSubgroup.fintypeQuotientOfFiniteIndex.finite
  let ψ : A →+ AddGroupInverseLimit Q f :=
    { toFun := fun a ↦ ⟨fun i ↦ QuotientAddGroup.mk (s := (OrderDual.ofDual i).toAddSubgroup) a,
        fun _ _ _ ↦ rfl⟩
      map_zero' := Subtype.ext (funext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun a₁ a₂ ha ↦ ?_, fun q ↦ ?_⟩
    · by_contra hne
      have h0 : (0 : A) ∈ ({-a₁ + a₂}ᶜ : Set A) :=
        fun h12 ↦ hne (neg_add_eq_zero.mp (Set.mem_singleton_iff.mp h12).symm)
      obtain ⟨U, hU⟩ :=
        ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero isOpen_compl_singleton h0
      have hmk : QuotientAddGroup.mk (s := U.toAddSubgroup) a₁ = QuotientAddGroup.mk a₂ :=
        congrFun (congrArg Subtype.val ha) (OrderDual.toDual U)
      exact hU (QuotientAddGroup.eq.mp hmk) rfl
    · have : Nonempty (OpenNormalAddSubgroup A) :=
        ⟨{ toAddSubgroup := ⊤, isOpen' := isOpen_univ }⟩
      let F : OpenNormalAddSubgroup A → Set A := fun U ↦
        {x : A | QuotientAddGroup.mk (s := U.toAddSubgroup) x = q.val (OrderDual.toDual U)}
      have hne (U : OpenNormalAddSubgroup A) : (F U).Nonempty := by
        obtain ⟨a, ha⟩ :=
          QuotientAddGroup.mk_surjective (s := U.toAddSubgroup) (q.val (OrderDual.toDual U))
        exact ⟨a, ha⟩
      have hcl (U : OpenNormalAddSubgroup A) : IsClosed (F U) := by
        obtain ⟨a, ha⟩ :=
          QuotientAddGroup.mk_surjective (s := U.toAddSubgroup) (q.val (OrderDual.toDual U))
        have hcoset : F U = (a + ·) '' (U : Set A) := by
          ext x
          simp only [F, Set.mem_ofPred_eq, ← ha, eq_comm (b := QuotientAddGroup.mk a),
            QuotientAddGroup.eq, Set.mem_image]
          refine ⟨fun h ↦ ⟨-a + x, h, add_neg_cancel_left a x⟩, ?_⟩
          rintro ⟨u, hu, rfl⟩
          rw [neg_add_cancel_left]
          exact hu
        rw [hcoset]
        exact (Homeomorph.addLeft a).isClosedMap _ U.toOpenAddSubgroup.isClosed
      have hsub {U V : OpenNormalAddSubgroup A} (hUV : U ≤ V) : F U ⊆ F V := fun x hx ↦ by
        simp only [F, Set.mem_ofPred_eq] at hx ⊢
        rw [← q.property (show OrderDual.toDual V ≤ OrderDual.toDual U from hUV), ← hx]
        rfl
      have hdir : Directed (· ⊇ ·) F := fun U V ↦ ⟨U ⊓ V, hsub inf_le_left, hsub inf_le_right⟩
      obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F hdir hne (fun U ↦ (hcl U).isCompact) hcl
      refine ⟨a, Subtype.ext (funext fun i ↦ ?_)⟩
      exact Set.mem_iInter.mp ha (OrderDual.ofDual i)
  have hprof := (isProfinite_addCore_addGroupInverseLimit Q f hf_id hf_comp).1
  exact hprof.of_equiv (_root_.Quandle.AddCore.mapEquiv (AddEquiv.ofBijective ψ hbij)).symm

/-- Bonding additive homomorphisms `ZMod (p ^ n) →+ ZMod (p ^ m)` (`m ≤ n`) for the `p`-adic
inverse system. -/
def padicIntZModMap (p : ℕ) ⦃m n : ℕ⦄ (h : m ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ m) :=
  (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom

/-- Reflexivity of `padicIntZModMap p`. -/
theorem padicIntZModMap_id (p : ℕ) (n : ℕ) :
    padicIntZModMap p (le_refl n) = AddMonoidHom.id (ZMod (p ^ n)) :=
  congrArg RingHom.toAddMonoidHom ZMod.castHom_self

/-- Composition law of `padicIntZModMap p`. -/
theorem padicIntZModMap_comp (p : ℕ) ⦃k m n : ℕ⦄ (hkm : k ≤ m) (hmn : m ≤ n) :
    padicIntZModMap p (le_trans hkm hmn) =
      (padicIntZModMap p hkm).comp (padicIntZModMap p hmn) :=
  (congrArg RingHom.toAddMonoidHom
    (ZMod.castHom_comp (pow_dvd_pow p hkm) (pow_dvd_pow p hmn))).symm

/-- Explicit `ℕ`-indexed inverse system property for the finite Takasaki keis
`AddCore (ZMod (p ^ n))`. -/
theorem padicIntTakInverseSystem (p : ℕ) :
    _root_.Quandle.IsInverseSystem (fun n ↦ _root_.Quandle.AddCore (ZMod (p ^ n)))
      (fun ⦃_ _⦄ hij ↦ _root_.Quandle.AddCore.map (padicIntZModMap p hij)) :=
  takInverseSystem (fun n ↦ ZMod (p ^ n)) (padicIntZModMap p)
    (padicIntZModMap_id p) (padicIntZModMap_comp p)

/-- Additive group isomorphism between `ℤ_[p]` and the `ℕ`-indexed `AddGroupInverseLimit` of
`ZMod (p ^ n)`. -/
noncomputable def padicIntAddGroupLimitEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+ AddGroupInverseLimit (fun n ↦ ZMod (p ^ n)) (padicIntZModMap p) :=
  (PadicInt.inverseLimitRingEquiv p).toAddEquiv.trans
    { toFun := fun x ↦ ⟨x.1, fun _ _ h ↦ PadicInt.mem_inverseLimit_iff.mp x.2 h⟩
      invFun := fun y ↦ ⟨y.1, PadicInt.mem_inverseLimit_iff.mpr fun _ _ h ↦ y.2 h⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }

/-- Explicit quandle isomorphism between `Quandle.AddCore ℤ_[p]` and the `ℕ`-indexed inverse limit
of `AddCore (ZMod (p ^ n))`, induced by `PadicInt.inverseLimitRingEquiv p`. -/
noncomputable def addCorePadicIntLimitEquiv (p : ℕ) [Fact p.Prime] :
    _root_.Quandle.AddCore ℤ_[p] ≃◃
      _root_.Quandle.InverseLimit (fun n ↦ _root_.Quandle.AddCore (ZMod (p ^ n)))
        (fun ⦃_ _⦄ hij ↦ _root_.Quandle.AddCore.map (padicIntZModMap p hij)) :=
  (_root_.Quandle.AddCore.mapEquiv (padicIntAddGroupLimitEquiv p)).trans
    (addCoreInverseLimitEquiv (fun n ↦ ZMod (p ^ n)) (padicIntZModMap p))

/-- Coordinate evaluation of `addCorePadicIntLimitEquiv p` at level `n : ℕ`. -/
@[simp]
theorem val_addCorePadicIntLimitEquiv_apply (p : ℕ) [Fact p.Prime]
    (x : _root_.Quandle.AddCore ℤ_[p]) (n : ℕ) :
    (addCorePadicIntLimitEquiv p x).val n =
      _root_.Quandle.AddCore.ofVal (PadicInt.toZModPow n x.val) := by
  change _root_.Quandle.AddCore.ofVal ((PadicInt.inverseLimitRingEquiv p x.val).1 n) = _
  rw [PadicInt.inverseLimitRingEquiv_apply, PadicInt.toInverseLimit_apply]

/-- For every prime `p : ℕ`, the $p$-adic integers `ℤ_[p]` form a profinite Takasaki quandle. -/
theorem isProfinite_addCore_padicInt (p : ℕ) [Fact p.Prime] :
    _root_.Quandle.IsProfinite (_root_.Quandle.AddCore ℤ_[p]) :=
  have hfin (n : ℕ) : Finite (ZMod (p ^ n)) := by
    have : NeZero (p ^ n) := inferInstance
    infer_instance
  (isProfinite_addCore_addGroupInverseLimit (fun n ↦ ZMod (p ^ n)) (padicIntZModMap p)
    (padicIntZModMap_id p) (padicIntZModMap_comp p)).1.of_equiv
      (_root_.Quandle.AddCore.mapEquiv (padicIntAddGroupLimitEquiv p)).symm

private structure PNatDvd : Type u where
  ofPNat ::
  val : ℕ+

private instance : Preorder PNatDvd.{u} where
  le m n := (m.val : ℕ) ∣ (n.val : ℕ)
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans

private instance : IsDirected PNatDvd.{u} (· ≤ ·) where
  directed m n := ⟨⟨m.val * n.val⟩,
    show (m.val : ℕ) ∣ (m.val * n.val : ℕ+) by rw [PNat.mul_coe]; exact dvd_mul_right _ _,
    show (n.val : ℕ) ∣ (m.val * n.val : ℕ+) by rw [PNat.mul_coe]; exact dvd_mul_left _ _⟩

/-- The additive group of the profinite integers `Additive TauCeti.zHat.{u}` forms a profinite
Takasaki quandle, realized via the divisibility inverse system of `ZMod n` (`n : ℕ+`). -/
theorem isProfinite_addCore_zHat :
    _root_.Quandle.IsProfinite (_root_.Quandle.AddCore (Additive TauCeti.zHat.{u})) := by
  let A : PNatDvd.{u} → Type u := fun m ↦ ULift.{u} (ZMod m.val)
  let f : ∀ ⦃m n : PNatDvd.{u}⦄, m ≤ n → (A n →+ A m) := fun _ _ hmn ↦
    AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((ZMod.castHom hmn (ZMod _)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)
  have hf_id (m : PNatDvd.{u}) : f (le_refl m) = AddMonoidHom.id (A m) := by
    ext ⟨x⟩
    change ZMod.castHom dvd_rfl (ZMod m.val) x = x
    rw [ZMod.castHom_self, RingHom.id_apply]
  have hf_comp : ∀ ⦃k m n : PNatDvd.{u}⦄ (hkm : k ≤ m) (hmn : m ≤ n),
      f (le_trans hkm hmn) = (f hkm).comp (f hmn) := by
    intro k m n hkm hmn
    ext ⟨x⟩
    change ZMod.castHom (dvd_trans hkm hmn) (ZMod k.val) x =
      ZMod.castHom hkm (ZMod k.val) (ZMod.castHom hmn (ZMod m.val) x)
    exact (RingHom.congr_fun (ZMod.castHom_comp hkm hmn) x).symm
  have hfin (m : PNatDvd.{u}) : Finite (A m) := inferInstance
  let ψ : Additive TauCeti.zHat.{u} →+ AddGroupInverseLimit A f :=
    { toFun := fun a ↦ ⟨fun m ↦ ULift.up (TauCeti.zHat.toZMod m.val a), fun m n hmn ↦ by
        ext
        exact TauCeti.zHat.cast_toZMod hmn a⟩
      map_zero' := Subtype.ext (funext fun m ↦ congrArg ULift.up (map_zero _))
      map_add' := fun a b ↦ Subtype.ext (funext fun m ↦ congrArg ULift.up (map_add _ a b)) }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun a b hab ↦ TauCeti.zHat.ext_of_toZMod fun n ↦ ?_, fun q ↦ ?_⟩
    · exact congrArg ULift.down (congrFun (congrArg Subtype.val hab) ⟨n⟩)
    · obtain ⟨a, ha, -⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq
        (fun n ↦ (q.val ⟨n⟩).down) fun m n hmn ↦ congrArg ULift.down (q.property hmn)
      exact ⟨a, Subtype.ext (funext fun m ↦ congrArg ULift.up (ha m.val))⟩
  exact (isProfinite_addCore_addGroupInverseLimit A f hf_id hf_comp).1.of_equiv
    (_root_.Quandle.AddCore.mapEquiv (AddEquiv.ofBijective ψ hbij)).symm

/-- Canonical quandle isomorphism `AddCore (Additive TauCeti.zHat.{0}) ≃◃ AddCore (∀ p, ℤ_[p])`
induced by the Chinese-remainder ring decomposition `TauCeti.zHat.ringEquivPiPadicInt`. -/
noncomputable def addCoreZHatEquivPiPadicInt :
    _root_.Quandle.AddCore (Additive TauCeti.zHat.{0}) ≃◃
      _root_.Quandle.AddCore (∀ p : Nat.Primes, ℤ_[p]) :=
  _root_.Quandle.AddCore.mapEquiv TauCeti.zHat.ringEquivPiPadicInt.{0}.toAddEquiv

/-- The product $\prod_p \mathbb{Z}_p$ (`∀ p : Nat.Primes, ℤ_[p]`) forms a profinite Takasaki
quandle. -/
theorem isProfinite_addCore_pi_padicInt :
    _root_.Quandle.IsProfinite (_root_.Quandle.AddCore (∀ p : Nat.Primes, ℤ_[p])) :=
  isProfinite_addCore_zHat.{0}.of_equiv addCoreZHatEquivPiPadicInt

end Quandle

/-! ### 5. Trivial Profinite Quandles and Their Boolean Subquandle Lattices -/

namespace Subrack

/-- Order isomorphism between the subquandle lattice `Subquandle (Shelf.Trivial X)` of any trivial
quandle and the powerset Boolean algebra `Set X`. -/
def trivialOrderIsoSet (X : Type u) : Subquandle (Shelf.Trivial X) ≃o Set X where
  toFun U := {x : X | Shelf.Trivial.ofVal x ∈ U}
  invFun s :=
    { carrier := {x : Shelf.Trivial X | x.val ∈ s}
      act_mem' := fun _ hy ↦ hy
      invAct_mem' := fun _ hy ↦ hy }
  left_inv U := by ext ⟨x⟩; rfl
  right_inv s := by ext x; rfl
  map_rel_iff' := ⟨fun h ⟨x⟩ hx ↦ h hx, fun h _ hx ↦ h hx⟩

/-- Forward evaluation of `trivialOrderIsoSet X`. -/
@[simp, grind =]
theorem mem_trivialOrderIsoSet_apply {X : Type u} {U : Subquandle (Shelf.Trivial X)} {x : X} :
    x ∈ trivialOrderIsoSet X U ↔ Shelf.Trivial.ofVal x ∈ U := by
  rfl

/-- Inverse evaluation of `trivialOrderIsoSet X`. -/
@[simp, grind =]
theorem mem_trivialOrderIsoSet_symm_apply {X : Type u} {s : Set X} {x : Shelf.Trivial X} :
    x ∈ (trivialOrderIsoSet X).symm s ↔ x.val ∈ s := by
  rfl

/-- Membership in `U ⊔ V` on `Subquandle (Shelf.Trivial X)` reduces to set union `x ∈ U ∨ x ∈ V`. -/
theorem mem_sup_trivial {X : Type u} {U V : Subquandle (Shelf.Trivial X)}
    {x : Shelf.Trivial X} :
    x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := by
  have h := Set.ext_iff.mp ((trivialOrderIsoSet X).map_sup U V) x.val
  change x.val ∈ trivialOrderIsoSet X (U ⊔ V) ↔
    x.val ∈ trivialOrderIsoSet X U ∪ trivialOrderIsoSet X V at h
  rw [Set.mem_union, mem_trivialOrderIsoSet_apply, mem_trivialOrderIsoSet_apply,
    mem_trivialOrderIsoSet_apply] at h
  exact h

/-- Explicit Boolean algebra structure on `Subquandle (Shelf.Trivial X)` extending its canonical
`CompleteLattice` structure with set-theoretic complementation. -/
@[instance_reducible]
def booleanAlgebraTrivial (X : Type u) :
    BooleanAlgebra (Subquandle (Shelf.Trivial X)) where
  __ := (inferInstance : CompleteLattice (Subquandle (Shelf.Trivial X)))
  compl U := (trivialOrderIsoSet X).symm (trivialOrderIsoSet X U)ᶜ
  le_sup_inf U V W x hx := by
    simp only [_root_.Subrack.mem_inf, mem_sup_trivial] at hx ⊢
    tauto
  inf_compl_le_bot U x hx := by
    rw [_root_.Subrack.mem_inf, mem_trivialOrderIsoSet_symm_apply, Set.mem_compl_iff,
      mem_trivialOrderIsoSet_apply] at hx
    exact False.elim (hx.2 hx.1)
  top_le_sup_compl U x _ := by
    rw [mem_sup_trivial]
    simpa only [mem_trivialOrderIsoSet_symm_apply, Set.mem_compl_iff,
      mem_trivialOrderIsoSet_apply] using Classical.em (x ∈ U)

/-- Every trivial quandle `Shelf.Trivial X` has a complemented subquandle lattice (via its
Boolean algebra structure `Subrack.booleanAlgebraTrivial X`). -/
theorem complementedLattice_trivial_of_booleanAlgebra (X : Type u) :
    ComplementedLattice (Subquandle (Shelf.Trivial X)) :=
  (booleanAlgebraTrivial X).toComplementedLattice

end Subrack

namespace Quandle

/-- Every profinite topological space `X` (compact, Hausdorff, totally disconnected) equips
`Shelf.Trivial X` with a profinite quandle structure as the inverse limit of finite trivial
quandles over `(DiscreteQuotient X)ᵒᵈ`. -/
theorem isProfinite_trivial (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] :
    _root_.Quandle.IsProfinite (Shelf.Trivial X) := by
  let ι := (DiscreteQuotient X)ᵒᵈ
  let S : ι → Type u := fun i ↦ Shelf.Trivial ↥(OrderDual.ofDual i)
  let f : ∀ ⦃i j : ι⦄, i ≤ j → (S j →◃ S i) := fun _ _ hij ↦
    Shelf.Trivial.map (DiscreteQuotient.ofLE hij)
  have hsys : _root_.Quandle.IsInverseSystem S f :=
    ⟨fun _ ↦ DFunLike.ext _ _ fun x ↦
       Shelf.Trivial.ext (DiscreteQuotient.ofLE_refl_apply x.val),
     fun _ _ _ hij hjk ↦ DFunLike.ext _ _ fun x ↦
       Shelf.Trivial.ext (DiscreteQuotient.ofLE_ofLE hjk hij x.val).symm⟩
  let φ : Shelf.Trivial X →◃ _root_.Quandle.InverseLimit S f :=
    { toFun := fun x ↦ ⟨fun i ↦ Shelf.Trivial.ofVal ((OrderDual.ofDual i).proj x.val),
        fun _ _ hij ↦ Shelf.Trivial.ext (DiscreteQuotient.ofLE_proj hij x.val)⟩
      map_act' := rfl }
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ Shelf.Trivial.ext ?_, fun q ↦ ?_⟩
    · refine DiscreteQuotient.eq_of_forall_proj_eq fun Q ↦ ?_
      exact congrArg Shelf.Trivial.val
        (congrFun (congrArg Subtype.val hxy) (OrderDual.toDual Q))
    · obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat
        (fun Q ↦ (q.val (OrderDual.toDual Q)).val)
        (fun A B hAB ↦ congrArg Shelf.Trivial.val
          (q.property (show OrderDual.toDual B ≤ OrderDual.toDual A from hAB)))
      refine ⟨Shelf.Trivial.ofVal x, _root_.Quandle.InverseLimit.ext fun i ↦ ?_⟩
      exact Shelf.Trivial.ext (hx (OrderDual.ofDual i))
  exact _root_.Quandle.isProfinite_iff.mpr
    ⟨ι, inferInstance, inferInstance, S, inferInstance, fun _ ↦ inferInstance, f, hsys,
      ⟨ShelfEquiv.ofBijective φ hbij⟩⟩

/-- Explicit infinite profinite trivial quandle on the Cantor space `ℕ → Bool` possessing a
complemented subquandle lattice. -/
theorem infinite_and_isProfinite_and_complementedLattice_trivial_cantor :
    Infinite (Shelf.Trivial (ℕ → Bool)) ∧
      _root_.Quandle.IsProfinite (Shelf.Trivial (ℕ → Bool)) ∧
      ComplementedLattice (Subquandle (Shelf.Trivial (ℕ → Bool))) := by
  refine ⟨Infinite.of_injective (fun n : ℕ ↦ Shelf.Trivial.ofVal fun k ↦ decide (k = n)) ?_,
    isProfinite_trivial (ℕ → Bool),
    Subrack.complementedLattice_trivial_of_booleanAlgebra (ℕ → Bool)⟩
  intro m n hmn
  have hfun : (fun k ↦ decide (k = m)) = (fun k ↦ decide (k = n)) :=
    congrArg Shelf.Trivial.val hmn
  have hm := congrFun hfun m
  simp only [decide_true, true_eq_decide_iff] at hm
  exact hm

/-! ### 6. Non-Profiniteness of Divisible Takasaki Keis (`AddCore ℚ`) and Open Conjecture -/

/-- Every shelf homomorphism from the Takasaki kei `Quandle.AddCore A` of a divisible abelian group
`A` into a finite quandle `F` is constant. -/
theorem AddCore.apply_eq_of_divisible_of_finite {A : Type u} [AddCommGroup A]
    (hdiv : ∀ y : A, ∀ n : ℕ, n ≠ 0 → ∃ z : A, n • z = y)
    {F : Type v} [_root_.Quandle F] [Finite F] (φ : _root_.Quandle.AddCore A →◃ F)
    (x y : _root_.Quandle.AddCore A) :
    φ x = φ y := by
  have hfinAut : Finite (F ≃◃ F) := Finite.of_injective _ (ShelfEquiv.toPermHom_injective F)
  let N : ℕ := Nat.card (F ≃◃ F)
  have hN : N ≠ 0 := Nat.card_pos.ne'
  have hconst (b : A) :
      φ (_root_.Quandle.AddCore.ofVal b) = φ (_root_.Quandle.AddCore.ofVal 0) := by
    obtain ⟨a, ha⟩ := hdiv b (2 * N) (mul_ne_zero two_ne_zero hN)
    let τ : F ≃◃ F :=
      Rack.innerAut (φ (_root_.Quandle.AddCore.ofVal a)) *
        Rack.innerAut (φ (_root_.Quandle.AddCore.ofVal 0))
    have hstep (z : A) :
        τ (φ (_root_.Quandle.AddCore.ofVal z)) = φ (_root_.Quandle.AddCore.ofVal (z + 2 • a)) := by
      have hact :
          _root_.Quandle.AddCore.ofVal a ◃
            (_root_.Quandle.AddCore.ofVal 0 ◃ _root_.Quandle.AddCore.ofVal z) =
              _root_.Quandle.AddCore.ofVal (z + 2 • a) := by
        ext
        simp only [_root_.Quandle.AddCore.act_eq, _root_.Quandle.AddCore.val_ofVal]
        abel
      calc
        τ (φ (_root_.Quandle.AddCore.ofVal z)) =
            φ (_root_.Quandle.AddCore.ofVal a) ◃
              (φ (_root_.Quandle.AddCore.ofVal 0) ◃ φ (_root_.Quandle.AddCore.ofVal z)) := rfl
        _ = φ (_root_.Quandle.AddCore.ofVal a ◃
              (_root_.Quandle.AddCore.ofVal 0 ◃ _root_.Quandle.AddCore.ofVal z)) := by
          rw [← φ.map_act, ← φ.map_act]
        _ = φ (_root_.Quandle.AddCore.ofVal (z + 2 • a)) := by rw [hact]
    have hiter (k : ℕ) :
        (τ ^ k) (φ (_root_.Quandle.AddCore.ofVal 0)) =
          φ (_root_.Quandle.AddCore.ofVal (k • (2 • a))) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ShelfEquiv.mul_apply, ih, hstep]
        exact congrArg (fun w ↦ φ (_root_.Quandle.AddCore.ofVal w)) (by rw [add_nsmul, one_nsmul])
    have hpow : τ ^ N = 1 := pow_card_eq_one'
    have hmul : N • (2 • a) = b := by
      rw [← mul_nsmul, ha]
    calc
      φ (_root_.Quandle.AddCore.ofVal b) = φ (_root_.Quandle.AddCore.ofVal (N • (2 • a))) := by
        rw [hmul]
      _ = (τ ^ N) (φ (_root_.Quandle.AddCore.ofVal 0)) := (hiter N).symm
      _ = φ (_root_.Quandle.AddCore.ofVal 0) := by rw [hpow, ShelfEquiv.one_apply]
  rw [← _root_.Quandle.AddCore.ofVal_val x, ← _root_.Quandle.AddCore.ofVal_val y,
    hconst x.val, hconst y.val]

/-- For every nontrivial divisible abelian group `A`, its Takasaki kei `Quandle.AddCore A` is not
profinite. -/
theorem not_isProfinite_addCore_of_divisible {A : Type u} [AddCommGroup A] [Nontrivial A]
    (hdiv : ∀ y : A, ∀ n : ℕ, n ≠ 0 → ∃ z : A, n • z = y) :
    ¬ _root_.Quandle.IsProfinite (_root_.Quandle.AddCore A) := by
  intro hprof
  obtain ⟨ι, _, _, S, _, hfin, f, _, ⟨e⟩⟩ := _root_.Quandle.isProfinite_iff.mp hprof
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (_root_.Quandle.AddCore A)
  refine hxy (e.injective (_root_.Quandle.InverseLimit.ext fun i ↦ ?_))
  have : Finite (S i) := hfin i
  have h := AddCore.apply_eq_of_divisible_of_finite hdiv
    ((_root_.Quandle.inverseLimitProj S f i).comp e.toShelfHom) x y
  change (e.toShelfHom x).val i = (e.toShelfHom y).val i
  simpa only [ShelfHom.comp_apply, _root_.Quandle.inverseLimitProj_apply] using h

/-- Saki and Kiani's rational Takasaki kei `Quandle.AddCore ℚ` is not profinite. -/
theorem not_isProfinite_addCore_rat :
    ¬ _root_.Quandle.IsProfinite (_root_.Quandle.AddCore ℚ) :=
  not_isProfinite_addCore_of_divisible fun q n hn ↦
    ⟨q / (n : ℚ), by
      rw [nsmul_eq_mul, mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn)]⟩

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.ProfiniteComplementedConjecture`. -/
abbrev ProfiniteComplementedConjecture := _root_.Quandle.ProfiniteComplementedConjecture.{u}

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.profiniteComplementedConjecture_def`. -/
abbrev profiniteComplementedConjecture_def := _root_.Quandle.profiniteComplementedConjecture_def.{u}

/-- 1-to-1 paper recall of `PaperLib`'s `Quandle.profiniteComplementedConjecture_iff`. -/
abbrev profiniteComplementedConjecture_iff := _root_.Quandle.profiniteComplementedConjecture_iff.{u}

/-- Conditional on `Quandle.ProfiniteComplementedConjecture`, the subquandle lattice of the $p$-adic
Takasaki kei `Quandle.AddCore ℤ_[p]` is complemented for every prime `p`. -/
theorem complementedLattice_subquandle_addCore_padicInt_of_conjecture
    (h : _root_.Quandle.ProfiniteComplementedConjecture.{0}) (p : ℕ) [Fact p.Prime] :
    ComplementedLattice (Subquandle (_root_.Quandle.AddCore ℤ_[p])) :=
  _root_.Quandle.profiniteComplementedConjecture_iff.mp h
    (_root_.Quandle.AddCore ℤ_[p]) (isProfinite_addCore_padicInt p)

/-- Conditional on `Quandle.ProfiniteComplementedConjecture`, the subquandle lattice of the
profinite-integer Takasaki kei `Quandle.AddCore (Additive TauCeti.zHat.{u})` is complemented. -/
theorem complementedLattice_subquandle_addCore_zHat_of_conjecture
    (h : _root_.Quandle.ProfiniteComplementedConjecture.{u}) :
    ComplementedLattice (Subquandle (_root_.Quandle.AddCore (Additive TauCeti.zHat.{u}))) :=
  _root_.Quandle.profiniteComplementedConjecture_iff.mp h
    (_root_.Quandle.AddCore (Additive TauCeti.zHat.{u})) isProfinite_addCore_zHat

/-- Conditional on `Quandle.ProfiniteComplementedConjecture`, the subquandle lattice of the
conjugation quandle `Quandle.Conj G` of every profinite topological group `G` is complemented. -/
theorem complementedLattice_subquandle_conj_of_conjecture
    (h : _root_.Quandle.ProfiniteComplementedConjecture.{u}) (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    ComplementedLattice (Subquandle (_root_.Quandle.Conj G)) :=
  _root_.Quandle.profiniteComplementedConjecture_iff.mp h
    (_root_.Quandle.Conj G) (isProfinite_conj G)

end Quandle

end Papers.arxiv_2304_09747

end
