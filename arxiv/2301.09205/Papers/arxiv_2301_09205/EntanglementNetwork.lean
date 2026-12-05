module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09205.ColimitEntanglement

/-!
# Colimits Under Qualifying Pairs, Sequences, and Entanglement Networks (`arXiv:2301.09205`)

This module formalizes the colimit comparison and preservation theorems under left Kan extensions
and qualifying pairs (Theorem 5, Section 4), sequence colimit comparisons and `Filter.liminf` /
`Filter.limsup` bounds via prefix coproducts (Corollary 6, Section 4), and the directed-quiver
entanglement network theorem and sharpness counterexamples (Theorem 7, Section 6) of
`arXiv:2301.09205` (*The categorical basis of dynamical entropy* by Suddhasattwa Das).

## Main declarations

- `colimitLeftKanIso`, `colimitPreToLeftKan`, `PostRightAdjoint.ofQualifyingPair`,
  `HasPostRightAdjoint.of_isQualifyingPair`, `colimitSectionOfQualifyingPair`,
  `colimitIsoOfQualifyingPair`, `colimitLeftKanToPre`, `colimitLeftKanIsoPre`,
  `colimit_eq_of_isQualifyingPair`, `colimit_leftKan_eq_colimit`, `colimit_leftKan_eq_colimit_pre`:
  colimit comparison and preservation under qualifying pairs and left Kan extensions.
- `prefixCoprodFunctor`, `prefixCoprodIn`, `prefixCoprodPostRightAdjoint`,
  `colimitLeftKanToPrefixCoprod`, `colimitLeftKanToPrefixCoprodOfMonotone`,
  `colimit_leftKan_le_liminf_of_postRightAdjoint`, `colimit_leftKan_le_limsup_of_postRightAdjoint`:
  prefix-coproduct sequence colimit comparison and complete-lattice `Filter.liminf`/`Filter.limsup`
  bounds.
- `EntanglementEdge.colimitHom`, `colimitHomOfPath`, `colimitIsoOfMutualPaths`,
  `nonempty_colimitIso_of_mutual_paths`, `entanglement_colimit_eq_of_mutual_paths`,
  `entanglement_colimit_eq_of_stronglyConnected_fin`, `edgelessFin2Quiver`,
  `not_nonempty_path_edgelessFin2Quiver`, `oneWayFin2Quiver`, `colimit_oneWayFin2Functor_ne`:
  entanglement networks on directed quivers and strong-connectivity counterexamples.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Theorem 5 (`\label{thm:lim_qual}`, lines 378–400, 871–913):
  `colimitLeftKanIso`, `colimitPreToLeftKan`, `PostRightAdjoint.ofQualifyingPair`,
  `HasPostRightAdjoint.of_isQualifyingPair`, `colimitIsoOfQualifyingPair`,
  `colimit_eq_of_isQualifyingPair`, `colimitLeftKanToPre`, `colimitLeftKanIsoPre`,
  `colimit_leftKan_eq_colimit_pre`.
- Corollary 6 (`\label{cor:ddkw}`, lines 403–408, 915–941):
  `prefixCoprodFunctor`, `colimitLeftKanToPrefixCoprod`,
  `colimitLeftKanToPrefixCoprodOfMonotone`, `colimit_leftKan_le_liminf_of_postRightAdjoint`,
  `colimit_leftKan_le_limsup_of_postRightAdjoint`.
- Theorem 7 (`\label{thm:entangle}`, Equation (17) `\label{eqn:pkd4}`, lines 535–557, 943–950):
  `EntanglementEdge.colimitHom`,
  `colimitHomOfPath`, `colimitIsoOfMutualPaths`, `entanglement_colimit_eq_of_mutual_paths`,
  `entanglement_colimit_eq_of_stronglyConnected_fin`, `not_nonempty_path_edgelessFin2Quiver`,
  `colimit_oneWayFin2Functor_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Category Limits
open scoped ENNReal Papers.arxiv_2301_09205

/-! ### Colimits under left Kan extensions, qualifying pairs, and sequences -/

section ColimitsUnderQualifyingPair

section LeftKanColimit

variable {X E Z : Type*} [Category* X] [Category* E] [Category* Z]

/-- Canonical colimit isomorphism `colimit lan ≅ colimit m` for any left Kan extension `(lan, η)`
of `m : X ⥤ Z` along `D : X ⥤ E` (constructed via `Functor.descOfIsLeftKanExtension` on constant
cocone functors). -/
noncomputable def colimitLeftKanIso (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit m] [HasColimit lan] :
    colimit lan ≅ colimit m :=
  lan.colimitIsoOfIsLeftKanExtension η

/-- Definitional unfolding of `colimitLeftKanIso`. -/
theorem colimitLeftKanIso_def (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit m] [HasColimit lan] :
    colimitLeftKanIso D m lan η = lan.colimitIsoOfIsLeftKanExtension η := rfl

/-- Characterization of `(colimitLeftKanIso D m lan η).hom` on cocone injections. -/
theorem ι_colimitLeftKanIso_hom (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit m] [HasColimit lan] (x : X) :
    η.app x ≫ colimit.ι lan (D.obj x) ≫ (colimitLeftKanIso D m lan η).hom = colimit.ι m x :=
  lan.ι_colimitIsoOfIsLeftKanExtension_hom η x

/-- Characterization of `(colimitLeftKanIso D m lan η).inv` on cocone injections. -/
theorem ι_colimitLeftKanIso_inv (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit m] [HasColimit lan] (x : X) :
    colimit.ι m x ≫ (colimitLeftKanIso D m lan η).inv = η.app x ≫ colimit.ι lan (D.obj x) :=
  lan.ι_colimitIsoOfIsLeftKanExtension_inv η x

end LeftKanColimit

section QualifyingTransfer

variable {N X E : Type*} [Category* N] [Category* X] [Category* E] {L D : X ⥤ E} {P : N ⥤ X}

/-- Transfer of a post-right adjoint along a comma qualifier `q : CommaQualifier L D`: any
post-right adjoint `p` to `P ⋙ D` induces a post-right adjoint `L ⋙ p.right` to `P`. -/
def PostRightAdjoint.ofQualifyingPair (q : CommaQualifier L D)
    (p : PostRightAdjoint (P ⋙ D)) : PostRightAdjoint P where
  right := L ⋙ p.right
  unit := q.qualifyNatTrans
    { app x := p.unit.app (L.obj x)
      naturality _ _ f := p.unit.naturality (L.map f) }

@[simp, grind =]
lemma PostRightAdjoint.ofQualifyingPair_right (q : CommaQualifier L D)
    (p : PostRightAdjoint (P ⋙ D)) :
    (p.ofQualifyingPair q).right = L ⋙ p.right := rfl

@[simp, grind =]
lemma PostRightAdjoint.ofQualifyingPair_unit_app (q : CommaQualifier L D)
    (p : PostRightAdjoint (P ⋙ D)) (x : X) :
    (p.ofQualifyingPair q).unit.app x = q.qualify (p.unit.app (L.obj x)) := rfl

/-- If `(L, D)` is a qualifying pair and `P ⋙ D` has a post-right adjoint, then `P` has a
post-right adjoint. -/
theorem HasPostRightAdjoint.of_isQualifyingPair (hq : IsQualifyingPair L D)
    (hp : HasPostRightAdjoint (P ⋙ D)) : HasPostRightAdjoint P :=
  let ⟨q⟩ := hq; let ⟨p⟩ := hp; ⟨p.ofQualifyingPair q⟩

end QualifyingTransfer

section QualifyingColimitGeneral

variable {N X E Z : Type*} [Category* N] [Category* X] [Category* E] [Category* Z]

/-- Comparison morphism `colimit (P ⋙ m) ⟶ colimit lan` for any `P : N ⥤ X` and left Kan extension
`(lan, η)` of `m : X ⥤ Z` along `D : X ⥤ E`. -/
noncomputable def colimitPreToLeftKan (P : N ⥤ X) (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z)
    (η : m ⟶ D ⋙ lan) [lan.IsLeftKanExtension η]
    [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimit (P ⋙ m) ⟶ colimit lan :=
  colimit.pre m P ≫ (colimitLeftKanIso D m lan η).inv

/-- Definitional unfolding of `colimitPreToLeftKan`. -/
theorem colimitPreToLeftKan_def (P : N ⥤ X) (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z)
    (η : m ⟶ D ⋙ lan) [lan.IsLeftKanExtension η]
    [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimitPreToLeftKan P D m lan η = colimit.pre m P ≫ (colimitLeftKanIso D m lan η).inv := rfl

@[reassoc (attr := simp)]
lemma ι_colimitPreToLeftKan (P : N ⥤ X) (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z)
    (η : m ⟶ D ⋙ lan) [lan.IsLeftKanExtension η]
    [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] (n : N) :
    colimit.ι (P ⋙ m) n ≫ colimitPreToLeftKan P D m lan η =
      η.app (P.obj n) ≫ colimit.ι lan (D.obj (P.obj n)) := by
  rw [colimitPreToLeftKan_def, colimit.ι_pre_assoc, ι_colimitLeftKanIso_inv]

/-- Under a comma qualifier `q : CommaQualifier L D` and `p : PostRightAdjoint (P ⋙ D)`,
`colimit m` embeds as a section of `colimit.pre m P : colimit (P ⋙ m) ⟶ colimit m`. -/
noncomputable def colimitSectionOfQualifyingPair {L D : X ⥤ E} (q : CommaQualifier L D)
    {P : N ⥤ X} (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z)
    [HasColimit m] [HasColimit (P ⋙ m)] : colimit m ⟶ colimit (P ⋙ m) :=
  (p.ofQualifyingPair q).colimitSection m

@[reassoc (attr := simp)]
theorem colimitSectionOfQualifyingPair_comp_colimit_pre {L D : X ⥤ E} (q : CommaQualifier L D)
    {P : N ⥤ X} (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z)
    [HasColimit m] [HasColimit (P ⋙ m)] :
    colimitSectionOfQualifyingPair q p m ≫ colimit.pre m P = 𝟙 (colimit m) :=
  (p.ofQualifyingPair q).colimitSection_comp_colimit_pre m

/-- Under `q : CommaQualifier L D` and `p : PostRightAdjoint (P ⋙ D)`, `colimit.pre m P` is a
split epimorphism, exhibiting `colimit m` as a retract of `colimit (P ⋙ m)`. -/
noncomputable def splitEpiColimitPreOfQualifyingPair {L D : X ⥤ E} (q : CommaQualifier L D)
    {P : N ⥤ X} (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z)
    [HasColimit m] [HasColimit (P ⋙ m)] : SplitEpi (colimit.pre m P) :=
  (p.ofQualifyingPair q).splitEpiColimitPre m

/-- When `Z` is thin, `q : CommaQualifier L D` and `p : PostRightAdjoint (P ⋙ D)` induce an
isomorphism `colimit m ≅ colimit (P ⋙ m)`. -/
@[simps!]
noncomputable def colimitIsoOfQualifyingPair [Quiver.IsThin Z] {L D : X ⥤ E}
    (q : CommaQualifier L D) {P : N ⥤ X} (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z)
    [HasColimit m] [HasColimit (P ⋙ m)] : colimit m ≅ colimit (P ⋙ m) :=
  (p.ofQualifyingPair q).colimitIso m

/-- Comparison morphism `colimit lan ⟶ colimit (P ⋙ m)` induced in any category `Z` by a comma
qualifier `q : CommaQualifier L D`, a post-right adjoint `p` to `P ⋙ D`, and a left Kan extension
`(lan, η)` of `m` along `D`. -/
noncomputable def colimitLeftKanToPre {L D : X ⥤ E} (q : CommaQualifier L D) {P : N ⥤ X}
    (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimit lan ⟶ colimit (P ⋙ m) :=
  (colimitLeftKanIso D m lan η).hom ≫ colimitSectionOfQualifyingPair q p m

/-- Definitional unfolding of `colimitLeftKanToPre`. -/
theorem colimitLeftKanToPre_def {L D : X ⥤ E} (q : CommaQualifier L D) {P : N ⥤ X}
    (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimitLeftKanToPre q p m lan η =
      (colimitLeftKanIso D m lan η).hom ≫ colimitSectionOfQualifyingPair q p m := rfl

/-- `colimitLeftKanToPre` is a section of `colimitPreToLeftKan` in every category `Z` admitting the
three colimits. -/
@[reassoc (attr := simp)]
theorem colimitLeftKanToPre_comp_colimitPreToLeftKan {L D : X ⥤ E} (q : CommaQualifier L D)
    {P : N ⥤ X} (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimitLeftKanToPre q p m lan η ≫ colimitPreToLeftKan P D m lan η = 𝟙 (colimit lan) := by
  rw [colimitLeftKanToPre_def, colimitPreToLeftKan_def, assoc,
    colimitSectionOfQualifyingPair_comp_colimit_pre_assoc, Iso.hom_inv_id]

/-- `colimitPreToLeftKan` is a split epimorphism under `q : CommaQualifier L D` and
`p : PostRightAdjoint (P ⋙ D)`. -/
noncomputable def splitEpiColimitPreToLeftKan {L D : X ⥤ E} (q : CommaQualifier L D) {P : N ⥤ X}
    (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    SplitEpi (colimitPreToLeftKan P D m lan η) where
  section_ := colimitLeftKanToPre q p m lan η
  id := colimitLeftKanToPre_comp_colimitPreToLeftKan q p m lan η

/-- When `Z` is thin (in particular for any `[Preorder Z]`), `colimitLeftKanToPre` and
`colimitPreToLeftKan` form an isomorphism `colimit lan ≅ colimit (P ⋙ m)`. -/
@[simps]
noncomputable def colimitLeftKanIsoPre [Quiver.IsThin Z] {L D : X ⥤ E} (q : CommaQualifier L D)
    {P : N ⥤ X} (p : PostRightAdjoint (P ⋙ D)) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimit lan ≅ colimit (P ⋙ m) where
  hom := colimitLeftKanToPre q p m lan η
  inv := colimitPreToLeftKan P D m lan η
  hom_inv_id := colimitLeftKanToPre_comp_colimitPreToLeftKan q p m lan η
  inv_hom_id := Subsingleton.elim _ _

end QualifyingColimitGeneral

section QualifyingColimitPartialOrder

variable {N X E Z : Type*} [Category* N] [Category* X] [Category* E] [PartialOrder Z]

/-- In a partial order `Z`, `IsQualifyingPair L D` and `HasPostRightAdjoint (P ⋙ D)` imply
`colimit m = colimit (P ⋙ m)`. -/
theorem colimit_eq_of_isQualifyingPair {L D : X ⥤ E} (hq : IsQualifyingPair L D) {P : N ⥤ X}
    (hp : HasPostRightAdjoint (P ⋙ D)) (m : X ⥤ Z) [HasColimit m] [HasColimit (P ⋙ m)] :
    colimit m = colimit (P ⋙ m) :=
  (hp.of_isQualifyingPair hq).colimit_eq m

/-- In a partial order `Z`, `colimit lan = colimit m` for any left Kan extension `(lan, η)` of `m`
along `D`. -/
theorem colimit_leftKan_eq_colimit (D : X ⥤ E) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit m] [HasColimit lan] :
    colimit lan = colimit m := by
  let iso := colimitLeftKanIso D m lan η
  exact le_antisymm (leOfHom iso.hom) (leOfHom iso.inv)

/-- In a partial order `Z`, `IsQualifyingPair L D` and `HasPostRightAdjoint (P ⋙ D)` imply
`colimit lan = colimit (P ⋙ m)`. -/
theorem colimit_leftKan_eq_colimit_pre {L D : X ⥤ E} (hq : IsQualifyingPair L D) {P : N ⥤ X}
    (hp : HasPostRightAdjoint (P ⋙ D)) (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan)
    [lan.IsLeftKanExtension η] [HasColimit (P ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimit lan = colimit (P ⋙ m) :=
  (colimit_leftKan_eq_colimit D m lan η).trans (colimit_eq_of_isQualifyingPair hq hp m)

end QualifyingColimitPartialOrder

end ColimitsUnderQualifyingPair

section SequenceColimits

section PrefixCoprod

variable {X : Type*} [Category* X] [HasFiniteCoproducts X]

/-- Prefix coproduct functor `ℕ ⥤ X` sending `n` to `∐ j : Fin (n + 1), x j.1`. -/
noncomputable def prefixCoprodFunctor (x : ℕ → X) : ℕ ⥤ X where
  obj n := ∐ fun j : Fin (n + 1) ↦ x j.1
  map {m n} f := Sigma.desc fun j : Fin (m + 1) ↦
    Sigma.ι (fun k : Fin (n + 1) ↦ x k.1) (Fin.castLE (Nat.add_le_add_right f.le 1) j)
  map_id _ := Sigma.hom_ext _ _ fun _ ↦ by simp
  map_comp _ _ := Sigma.hom_ext _ _ fun _ ↦ by
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    rfl

@[simp]
lemma prefixCoprodFunctor_obj (x : ℕ → X) (n : ℕ) :
    (prefixCoprodFunctor x).obj n = ∐ fun j : Fin (n + 1) ↦ x j.1 := rfl

@[reassoc (attr := simp)]
lemma ι_prefixCoprodFunctor_map (x : ℕ → X) {m n : ℕ} (f : m ⟶ n) (j : Fin (m + 1)) :
    Sigma.ι (fun i : Fin (m + 1) ↦ x i.1) j ≫ (prefixCoprodFunctor x).map f =
      Sigma.ι (fun k : Fin (n + 1) ↦ x k.1) (Fin.castLE (Nat.add_le_add_right f.le 1) j) :=
  Sigma.ι_comp_desc _ j

/-- Canonical coproduct injection `x n ⟶ (prefixCoprodFunctor x).obj n` at index `Fin.last n`. -/
noncomputable def prefixCoprodIn (x : ℕ → X) (n : ℕ) : x n ⟶ (prefixCoprodFunctor x).obj n :=
  Sigma.ι (fun j : Fin (n + 1) ↦ x j.1) (Fin.last n)

/-- Definitional unfolding of `prefixCoprodIn`. -/
theorem prefixCoprodIn_def (x : ℕ → X) (n : ℕ) :
    prefixCoprodIn x n = Sigma.ι (fun j : Fin (n + 1) ↦ x j.1) (Fin.last n) := rfl

section PreorderScale

variable {E : Type*} [Preorder E]

/-- Any functor `D : X ⥤ E` into a preorder `E` satisfies
`D.obj (x n) ≤ D.obj ((prefixCoprodFunctor x).obj n)` via `prefixCoprodIn x n`. -/
theorem le_map_prefixCoprodFunctor_obj (D : X ⥤ E) (x : ℕ → X) (n : ℕ) :
    D.obj (x n) ≤ D.obj ((prefixCoprodFunctor x).obj n) :=
  (D.map (prefixCoprodIn x n)).le

/-- Post-right adjoint to `prefixCoprodFunctor x ⋙ D` induced from `p : PostRightAdjoint R` and a
pointwise bound `∀ n, R.obj n ≤ D.obj ((prefixCoprodFunctor x).obj n)`. -/
noncomputable def prefixCoprodPostRightAdjoint (D : X ⥤ E) (x : ℕ → X) {R : ℕ ⥤ E}
    (p : PostRightAdjoint R)
    (hRD : ∀ n : ℕ, R.obj n ≤ D.obj ((prefixCoprodFunctor x).obj n)) :
    PostRightAdjoint (prefixCoprodFunctor x ⋙ D) :=
  PostRightAdjoint.ofPreorder p.right fun e ↦
    (p.unit.app e).le.trans (hRD (p.right.obj e))

/-- Sequence colimit comparison `colimit lan ⟶ colimit (prefixCoprodFunctor x ⋙ m)` when
`R : ℕ ⥤ E` has a post-right adjoint `p` and `∀ n, R.obj n ≤ D.obj ((prefixCoprodFunctor x).obj n)`.
-/
noncomputable def colimitLeftKanToPrefixCoprod {Z : Type*} [Category* Z] {L D : X ⥤ E}
    (q : CommaQualifier L D) (x : ℕ → X) {R : ℕ ⥤ E} (p : PostRightAdjoint R)
    (hRD : ∀ n : ℕ, R.obj n ≤ D.obj ((prefixCoprodFunctor x).obj n))
    (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan) [lan.IsLeftKanExtension η]
    [HasColimit (prefixCoprodFunctor x ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimit lan ⟶ colimit (prefixCoprodFunctor x ⋙ m) :=
  colimitLeftKanToPre q (prefixCoprodPostRightAdjoint D x p hRD) m lan η

/-- Sequence colimit comparison `colimit lan ⟶ colimit (prefixCoprodFunctor x ⋙ m)` when
`n ↦ D.obj (x n)` is monotone and `Monotone.functor hmono` admits a post-right adjoint. -/
noncomputable def colimitLeftKanToPrefixCoprodOfMonotone {Z : Type*} [Category* Z] {L D : X ⥤ E}
    (q : CommaQualifier L D) {x : ℕ → X} (hmono : Monotone (fun n ↦ D.obj (x n)))
    (p : PostRightAdjoint (Monotone.functor hmono))
    (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan) [lan.IsLeftKanExtension η]
    [HasColimit (prefixCoprodFunctor x ⋙ m)] [HasColimit m] [HasColimit lan] :
    colimit lan ⟶ colimit (prefixCoprodFunctor x ⋙ m) :=
  colimitLeftKanToPrefixCoprod q x p (le_map_prefixCoprodFunctor_obj D x) m lan η

end PreorderScale

end PrefixCoprod

section CompleteLatticeTarget

variable {X E Z : Type*} [Category* X] [Preorder E] [CompleteLattice Z]

/-- For any category `X`, preorder `E`, and complete lattice `Z`, if `(L, D)` is a qualifying pair
and `x : ℕ → X` has `n ↦ D.obj (x n)` monotone with `HasPostRightAdjoint (Monotone.functor hmono)`,
then `colimit lan ≤ Filter.liminf (fun n ↦ m.obj (x n)) Filter.atTop`. -/
theorem colimit_leftKan_le_liminf_of_postRightAdjoint {L D : X ⥤ E} (hq : IsQualifyingPair L D)
    {x : ℕ → X} (hmono : Monotone (fun n ↦ D.obj (x n)))
    (hp : HasPostRightAdjoint (Monotone.functor hmono))
    (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan) [lan.IsLeftKanExtension η] :
    colimit lan ≤ Filter.liminf (fun n ↦ m.obj (x n)) Filter.atTop := by
  obtain ⟨q⟩ := hq
  obtain ⟨p⟩ := hp
  rw [colimit_leftKan_eq_colimit D m lan η, Limits.CompleteLattice.colimit_eq_iSup]
  refine iSup_le fun y ↦ Filter.le_liminf_of_le (by isBoundedDefault)
    (Filter.eventually_atTop.mpr ⟨p.right.obj (L.obj y), fun n hn ↦ ?_⟩)
  exact (m.map (q.qualify (homOfLE ((p.unit.app (L.obj y)).le.trans (hmono hn))))).le

/-- Under the hypotheses of `colimit_leftKan_le_liminf_of_postRightAdjoint`,
`colimit lan ≤ Filter.limsup (fun n ↦ m.obj (x n)) Filter.atTop`. -/
theorem colimit_leftKan_le_limsup_of_postRightAdjoint {L D : X ⥤ E} (hq : IsQualifyingPair L D)
    {x : ℕ → X} (hmono : Monotone (fun n ↦ D.obj (x n)))
    (hp : HasPostRightAdjoint (Monotone.functor hmono))
    (m : X ⥤ Z) (lan : E ⥤ Z) (η : m ⟶ D ⋙ lan) [lan.IsLeftKanExtension η] :
    colimit lan ≤ Filter.limsup (fun n ↦ m.obj (x n)) Filter.atTop :=
  (colimit_leftKan_le_liminf_of_postRightAdjoint hq hmono hp m lan η).trans
    (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))

end CompleteLatticeTarget

end SequenceColimits

/-! ### Entanglement networks on directed quivers -/

section EntanglementNetwork

universe u

namespace EntanglementEdge

variable {S : Type*} [Category* S] [HasColimitsOfSize.{u, u} S]
  {C₁ C₂ : Type u} [SmallCategory C₁] [SmallCategory C₂] {F₁ : C₁ ⥤ S} {F₂ : C₂ ⥤ S}

/-- Induced colimit morphism `colimit F₁ ⟶ colimit F₂` along an entanglement edge `e`. -/
noncomputable def colimitHom (e : EntanglementEdge F₁ F₂) : colimit F₁ ⟶ colimit F₂ :=
  e.postRightAdj.colimitSection F₁ ≫ colimMap e.entangle ≫ colimit.pre F₂ e.rightFunctor

/-- Definitional unfolding of `EntanglementEdge.colimitHom`. -/
theorem colimitHom_def (e : EntanglementEdge F₁ F₂) :
    e.colimitHom =
      e.postRightAdj.colimitSection F₁ ≫ colimMap e.entangle ≫ colimit.pre F₂ e.rightFunctor := rfl

@[reassoc (attr := simp)]
lemma ι_colimitHom (e : EntanglementEdge F₁ F₂) (x : C₁) :
    colimit.ι F₁ x ≫ e.colimitHom =
      F₁.map (e.postRightAdj.unit.app x) ≫ e.entangle.app (e.postRightAdj.right.obj x) ≫
        colimit.ι F₂ (e.rightFunctor.obj (e.postRightAdj.right.obj x)) := by
  rw [colimitHom_def, PostRightAdjoint.ι_colimitSection_assoc, ι_colimMap_assoc, colimit.ι_pre]

end EntanglementEdge

section PathColimits

variable {V : Type*} [Quiver V] {S : Type*} [Category* S] [HasColimitsOfSize.{u, u} S]
  {C : V → Type u} [∀ v, SmallCategory (C v)]

/-- Induced colimit morphism `colimit (F i) ⟶ colimit (F j)` along any directed path `p` in a
quiver `V` whose edges carry entanglement witnesses. -/
noncomputable def colimitHomOfPath (F : ∀ v, C v ⥤ S)
    (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j)) {i j : V} :
    Quiver.Path i j → (colimit (F i) ⟶ colimit (F j))
  | .nil => 𝟙 (colimit (F i))
  | .cons p f => colimitHomOfPath F edge p ≫ (edge f).colimitHom

@[simp, grind =]
lemma colimitHomOfPath_nil (F : ∀ v, C v ⥤ S)
    (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j)) (i : V) :
    colimitHomOfPath F edge (.nil : Quiver.Path i i) = 𝟙 (colimit (F i)) := rfl

@[simp, grind =]
lemma colimitHomOfPath_cons (F : ∀ v, C v ⥤ S)
    (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j))
    {i j k : V} (p : Quiver.Path i j) (f : j ⟶ k) :
    colimitHomOfPath F edge (p.cons f) = colimitHomOfPath F edge p ≫ (edge f).colimitHom := rfl

@[simp]
lemma colimitHomOfPath_toPath (F : ∀ v, C v ⥤ S)
    (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j)) {i j : V} (f : i ⟶ j) :
    colimitHomOfPath F edge f.toPath = (edge f).colimitHom := by
  simp [Quiver.Hom.toPath]

/-- `colimitHomOfPath` respects path concatenation. -/
theorem colimitHomOfPath_comp (F : ∀ v, C v ⥤ S)
    (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j))
    {i j k : V} (p : Quiver.Path i j) (q : Quiver.Path j k) :
    colimitHomOfPath F edge (p.comp q) =
      colimitHomOfPath F edge p ≫ colimitHomOfPath F edge q := by
  induction q with
  | nil => simp
  | cons q f ih => simp [Quiver.Path.comp_cons, ih, assoc]

/-- When `S` is thin (in particular for any `[Preorder S]`), a pair of directed paths between `i`
and `j` induces an isomorphism `colimit (F i) ≅ colimit (F j)`. -/
@[simps]
noncomputable def colimitIsoOfMutualPaths [Quiver.IsThin S] (F : ∀ v, C v ⥤ S)
    (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j))
    {i j : V} (p₁ : Quiver.Path i j) (p₂ : Quiver.Path j i) :
    colimit (F i) ≅ colimit (F j) where
  hom := colimitHomOfPath F edge p₁
  inv := colimitHomOfPath F edge p₂
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

end PathColimits

/-- In a preorder `S` with colimits of size `u`, mutual directed paths between `i` and `j` yield
`Nonempty (colimit (F i) ≅ colimit (F j))`. -/
theorem nonempty_colimitIso_of_mutual_paths {V : Type*} [Quiver V] {S : Type*} [Preorder S]
    [HasColimitsOfSize.{u, u} S] {C : V → Type u} [∀ v, SmallCategory (C v)]
    (F : ∀ v, C v ⥤ S) (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j))
    {i j : V} (hp₁ : Nonempty (Quiver.Path i j)) (hp₂ : Nonempty (Quiver.Path j i)) :
    Nonempty (colimit (F i) ≅ colimit (F j)) :=
  let ⟨p₁⟩ := hp₁; let ⟨p₂⟩ := hp₂; ⟨colimitIsoOfMutualPaths F edge p₁ p₂⟩

/-- In a partial order `S` with colimits of size `u`, if `i` and `j` lie in the same strongly
connected component (`Nonempty (Quiver.Path i j)` and `Nonempty (Quiver.Path j i)`), then
`colimit (F i) = colimit (F j)`. -/
theorem entanglement_colimit_eq_of_mutual_paths {V : Type*} [Quiver V] {S : Type*}
    [PartialOrder S] [HasColimitsOfSize.{u, u} S] {C : V → Type u} [∀ v, SmallCategory (C v)]
    (F : ∀ v, C v ⥤ S) (edge : ∀ {i j : V}, (i ⟶ j) → EntanglementEdge (F i) (F j))
    {i j : V} (hp₁ : Nonempty (Quiver.Path i j)) (hp₂ : Nonempty (Quiver.Path j i)) :
    colimit (F i) = colimit (F j) := by
  obtain ⟨p₁⟩ := hp₁
  obtain ⟨p₂⟩ := hp₂
  exact le_antisymm (leOfHom (colimitHomOfPath F edge p₁)) (leOfHom (colimitHomOfPath F edge p₂))

/-- On a strongly connected finite quiver `Fin n`, all vertex functors into a cocomplete partial
order `S` have equal colimits. -/
theorem entanglement_colimit_eq_of_stronglyConnected_fin {n : ℕ} [Quiver (Fin n)] {S : Type*}
    [PartialOrder S] [HasColimitsOfSize.{u, u} S] {C : Fin n → Type u}
    [∀ v, SmallCategory (C v)] (F : ∀ v, C v ⥤ S)
    (edge : ∀ {i j : Fin n}, (i ⟶ j) → EntanglementEdge (F i) (F j))
    (hsc : ∀ a b : Fin n, Nonempty (Quiver.Path a b)) (i j : Fin n) :
    colimit (F i) = colimit (F j) :=
  entanglement_colimit_eq_of_mutual_paths F edge (hsc i j) (hsc j i)

end EntanglementNetwork

section EntanglementCounterexamples

/-- Edgeless directed quiver structure on `Fin 2`. -/
@[instance_reducible]
def edgelessFin2Quiver : Quiver (Fin 2) where
  Hom _ _ := PEmpty

/-- Constant `0`-valued functor family on `Fin 2` into `ℝ≥0∞`. -/
def edgelessFin2Functor : Fin 2 → Discrete Unit ⥤ ℝ≥0∞ :=
  fun _ ↦ (Functor.const (Discrete Unit)).obj 0

/-- Vacuous entanglement-edge assignment on `edgelessFin2Quiver`. -/
def edgelessFin2Edge {i j : Fin 2} (f : @Quiver.Hom (Fin 2) edgelessFin2Quiver i j) :
    EntanglementEdge (edgelessFin2Functor i) (edgelessFin2Functor j) :=
  f.elim

/-- On `edgelessFin2Quiver`, `colimit (edgelessFin2Functor 0) = colimit (edgelessFin2Functor 1)`.
-/
theorem colimit_edgelessFin2Functor_eq :
    colimit (edgelessFin2Functor 0) = colimit (edgelessFin2Functor 1) := rfl

/-- No directed path exists from `0` to `1` in `edgelessFin2Quiver`, refuting the converse of the
entanglement theorem even when `colimit (F 0) = colimit (F 1)`. -/
theorem not_nonempty_path_edgelessFin2Quiver :
    ¬ Nonempty (@Quiver.Path (Fin 2) edgelessFin2Quiver 0 1) := by
  rintro ⟨p⟩
  cases p with
  | cons _ e => exact e.elim

/-- One-way directed quiver on `Fin 2` having a single edge `0 ⟶ 1`. -/
@[instance_reducible]
def oneWayFin2Quiver : Quiver (Fin 2) where
  Hom i j := PLift (i = 0 ∧ j = 1)

/-- Functor family on `Fin 2` into `ℝ≥0∞` with `F 0 = const 0` and `F 1 = const 1`. -/
def oneWayFin2Functor (i : Fin 2) : Discrete Unit ⥤ ℝ≥0∞ :=
  (Functor.const (Discrete Unit)).obj (if i = 0 then 0 else 1)

/-- Genuine entanglement edge along the arrow `0 ⟶ 1` of `oneWayFin2Quiver`. -/
def oneWayFin2Edge {i j : Fin 2} (f : @Quiver.Hom (Fin 2) oneWayFin2Quiver i j) :
    EntanglementEdge (oneWayFin2Functor i) (oneWayFin2Functor j) where
  Param := Discrete Unit
  leftFunctor := 𝟭 (Discrete Unit)
  postRightAdj := PostRightAdjoint.id (Discrete Unit)
  rightFunctor := 𝟭 (Discrete Unit)
  entangle := natTransOfForallLE fun _ ↦ by
    rcases f with ⟨rfl, rfl⟩
    change (0 : ℝ≥0∞) ≤ 1
    exact zero_le_one

/-- Vertices `0` and `1` are joined by a directed path `0 ⟶ 1` in `oneWayFin2Quiver` (hence lie in
the same weakly connected component). -/
theorem nonempty_path_oneWayFin2Quiver :
    Nonempty (@Quiver.Path (Fin 2) oneWayFin2Quiver 0 1) :=
  ⟨@Quiver.Hom.toPath (Fin 2) oneWayFin2Quiver 0 1 ⟨⟨rfl, rfl⟩⟩⟩

/-- No reverse directed path `1 ⟶ 0` exists in `oneWayFin2Quiver`. -/
theorem not_nonempty_revPath_oneWayFin2Quiver :
    ¬ Nonempty (@Quiver.Path (Fin 2) oneWayFin2Quiver 1 0) := by
  rintro ⟨p⟩
  cases p with
  | cons _ e =>
    rcases e with ⟨_, h0⟩
    exact absurd h0 (by decide)

/-- On `oneWayFin2Quiver`, `colimit (oneWayFin2Functor 0) ≠ colimit (oneWayFin2Functor 1)` in
`ℝ≥0∞`, showing weak connectivity does not suffice for colimit equality. -/
theorem colimit_oneWayFin2Functor_ne :
    colimit (oneWayFin2Functor 0) ≠ colimit (oneWayFin2Functor 1) := by
  rw [Limits.CompleteLattice.colimit_eq_iSup, Limits.CompleteLattice.colimit_eq_iSup]
  change (⨆ _ : Discrete Unit, (0 : ℝ≥0∞)) ≠ (⨆ _ : Discrete Unit, (1 : ℝ≥0∞))
  rw [iSup_const, iSup_const]
  exact zero_ne_one

end EntanglementCounterexamples

end Papers.arxiv_2301_09205
