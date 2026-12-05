module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazmiye Alemdar, Hasan Arslan, "A Note on
   the Soft Group Category", arXiv:2307.16493 (v1), https://arxiv.org/abs/2307.16493v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Papers.arxiv_2307_16493.Category

/-!
# Final Objects, Categorical Products, and Symmetric Monoidal Structure on SoftGrpCat

This module formalizes Section 4 (Properties of the Soft Group Category) together with the
Cartesian monoidal and symmetric monoidal claims from the Abstract, Section 1, and Section 4 of
Nazmiye Alemdar and Hasan Arslan, *A Note on the Soft Group Category* (`arXiv:2307.16493v1`),
proved under standard Lean axioms.

We prove that every soft group over a trivial group with a singleton parameter type is a terminal
object in `SoftGrpCat`, construct the coordinate projection morphisms for binary and finite
`n`-fold soft products, resolve the universal-property discrepancy in the binary product claim by
giving both a concrete counterexample on `Multiplicative (ZMod 2)` and the sharp necessary and
sufficient condition (`IsSubdirectFullPair`) under which `softProd` is a categorical product,
construct the genuine categorical binary product `catProd` in `SoftGrpCat` via subdirect subgroup
parameters, and equip `SoftGrpCat` with its `CartesianMonoidalCategory`, `BraidedCategory`,
`SymmetricCategory`, and `Limits.HasFiniteProducts` structures alongside direct symmetric
coherence isomorphisms on `softProd`.

## Main declarations

* `Papers.arxiv_2307_16493.isTerminal_mkOf_unique`,
  `Papers.arxiv_2307_16493.isTerminal_of_unique`,
  `Papers.arxiv_2307_16493.terminalSoftGrp`,
  `Papers.arxiv_2307_16493.terminalSoftGrpTo`,
  `Papers.arxiv_2307_16493.terminalSoftGrpIsTerminal`, and
  `Papers.arxiv_2307_16493.terminalLimitCone`: terminal objects and chosen terminal cone in
  `SoftGrpCat`.
* `Papers.arxiv_2307_16493.softProdFst`, `Papers.arxiv_2307_16493.softProdSnd`, and
  `Papers.arxiv_2307_16493.finSoftProdProj`: coordinate projection morphisms for binary and
  finite `n`-fold soft products.
* `Papers.arxiv_2307_16493.not_exists_lift_softProd_zmod2CompleteSoftGrp` and
  `Papers.arxiv_2307_16493.isEmpty_isLimit_softProd_zmod2CompleteSoftGrp`: counterexample showing
  that `softProd` on `zmod2CompleteSoftGrp` does not admit a diagonal mediating morphism and is not
  a categorical product.
* `Papers.arxiv_2307_16493.IsSubdirectFullPair`,
  `Papers.arxiv_2307_16493.softProdLiftOfSubdirectFull`,
  `Papers.arxiv_2307_16493.isLimit_softProd_of_isSubdirectFullPair`,
  `Papers.arxiv_2307_16493.nonempty_isLimit_softProd_iff`,
  `Papers.arxiv_2307_16493.isSubdirectFullPair_of_isTrivialSoftGroup`, and
  `Papers.arxiv_2307_16493.isLimit_softProd_of_isTrivialSoftGroup`: exact characterization of
  when `(softProd X₁ X₂, softProdFst, softProdSnd)` is a categorical binary product, together with
  unconditional sufficiency when either factor is a trivial soft group.
* `Papers.arxiv_2307_16493.SubdirectParam`, `Papers.arxiv_2307_16493.catProd`,
  `Papers.arxiv_2307_16493.catProdFst`, `Papers.arxiv_2307_16493.catProdSnd`,
  `Papers.arxiv_2307_16493.catProdLift`, `Papers.arxiv_2307_16493.softProdToCatProd`,
  `Papers.arxiv_2307_16493.catProdIsLimit`, and `Papers.arxiv_2307_16493.catProdLimitCone`:
  genuine categorical binary product in `SoftGrpCat` and canonical monomorphic section from
  `softProd` to `catProd`.
* `Papers.arxiv_2307_16493.instCartesianMonoidalCategorySoftGrpCat`,
  `Papers.arxiv_2307_16493.instBraidedCategorySoftGrpCat`,
  `Papers.arxiv_2307_16493.symmetricCategorySoftGrpCat`, and
  `Papers.arxiv_2307_16493.hasFiniteProducts_softGrpCat`: Cartesian monoidal, braided, and
  symmetric monoidal category structures and finite products on `SoftGrpCat`.
* `Papers.arxiv_2307_16493.softProdMap`, `Papers.arxiv_2307_16493.softProdBraiding`,
  `Papers.arxiv_2307_16493.softProdAssociator`, `Papers.arxiv_2307_16493.softProdLeftUnitor`,
  and `Papers.arxiv_2307_16493.softProdRightUnitor`: functorial action and symmetric monoidal
  coherence isomorphisms directly on `softProd`.

## Source correspondence

* Abstract (`main.tex` line 65), Section 1 (`main.tex` lines 88–90), and Section 4 opening
  (`main.tex` line 314): `instCartesianMonoidalCategorySoftGrpCat`,
  `instBraidedCategorySoftGrpCat`, `symmetricCategorySoftGrpCat`, `hasFiniteProducts_softGrpCat`,
  `softProdMap`, `softProdBraiding`, `softProdAssociator`, `softProdLeftUnitor`,
  `softProdRightUnitor`.
* Section 4, Theorem 4.1 (`main.tex` lines 318–337): `isTerminal_mkOf_unique`,
  `isTerminal_of_unique`, `terminalSoftGrp`, `terminalSoftGrp_approxSet`, `terminalSoftGrpTo`,
  `terminalSoftGrpIsTerminal`, `terminalLimitCone`.
* Section 4, Proposition 4.2 (`main.tex` lines 341–366): `softProdFst`, `softProdSnd`.
* Section 4, Corollary 4.3 (`main.tex` lines 370–372): `finSoftProdProj`.
* Section 4, Theorem 4.4 (`main.tex` lines 375–429):
  `not_exists_lift_softProd_zmod2CompleteSoftGrp`,
  `isEmpty_isLimit_softProd_zmod2CompleteSoftGrp`, `IsSubdirectFullPair`,
  `softProdLiftOfSubdirectFull`, `isLimit_softProd_of_isSubdirectFullPair`,
  `nonempty_isLimit_softProd_iff`, `isSubdirectFullPair_of_isTrivialSoftGroup`,
  `isLimit_softProd_of_isTrivialSoftGroup`, `SubdirectParam`, `catProd`, `catProdFst`,
  `catProdSnd`, `catProdLift`, `softProdToCatProd`, `catProdIsLimit`, `catProdLimitCone`.

## Formalization Notes

* In Section 4, Proposition 4.2 (`main.tex` line 342, `arXiv:2307.16493v1`), the target of
  `(p_i, Π_i)` is written with a typographical slip as `(F_i, G_i)_{G_i}` instead of
  `(F_i, A_i)_{G_i}` (compare the commutative diagram at `main.tex` lines 347–356 and Corollary
  4.3 at `main.tex` line 371, where `G_1 × ⋯ × G_2` similarly stands for `G_1 × ⋯ × G_n`). Both
  results are formalized with codomain `(F_i, A_i)_{G_i}` (`softProdFst`, `softProdSnd`,
  `finSoftProdProj`).
* In Section 4, Theorem 4.4 (`main.tex` lines 375–429, `arXiv:2307.16493v1`), the soft product
  `(F_1, A_1)_{G_1} ×̂ (F_2, A_2)_{G_2}` with projections `(p_i, Π_i)` is asserted to be the
  categorical binary product in `SGp` for arbitrary soft groups, relying at `main.tex` line 399 on
  the equality `γ̂(H(b)) = ĝ_1(H(b)) × ĝ_2(H(b))` for `γ = (g_1, g_2) : K → G_1 × G_2`. For a
  subgroup `H(b) ≤ K`, however, the image `{(g_1(k), g_2(k)) | k ∈ H(b)}` need only be a subdirect
  subgroup of `g_1(H(b)) × g_2(H(b)) = F_1(q_1(b)) × F_2(q_2(b))` rather than the full Cartesian
  product: on `zmod2CompleteSoftGrp` (`G = Multiplicative (ZMod 2)`, singleton parameter set,
  `F(*) = ⊤`), the diagonal `{(1, 1), (g, g)}` is a proper subgroup of `G × G`, so the identity
  cone `(𝟙, 𝟙)` admits no mediating morphism into `softProd`
  (`not_exists_lift_softProd_zmod2CompleteSoftGrp`,
  `isEmpty_isLimit_softProd_zmod2CompleteSoftGrp`). We prove that `softProd X₁ X₂` is a
  categorical binary product if and only if `IsSubdirectFullPair X₁ X₂` holds
  (`nonempty_isLimit_softProd_iff`), which holds unconditionally whenever `X₁` or `X₂` is a
  trivial soft group (`isLimit_softProd_of_isTrivialSoftGroup`), and we construct the categorical
  binary product `catProd X₁ X₂` for all objects in `SoftGrpCat` (`catProdIsLimit`) by indexing
  parameters over subdirect subgroups `S ≤ G_1 × G_2` projecting onto `F_1(a_1)` and `F_2(a_2)`,
  recovering the Cartesian and symmetric monoidal structures on `SoftGrpCat` (`main.tex` lines 65,
  88, 314).
-/

@[expose] public section

namespace Papers.arxiv_2307_16493

open CategoryTheory MonoidalCategory
open scoped Papers.arxiv_2307_16493

universe u

/-! ### Final objects in `SoftGrpCat` -/

/-- Every soft group `(F, A)_E` over a one-element group `E` with singleton parameter type `A` and
`F(a) = {1}` is a terminal object in `SoftGrpCat`. -/
def isTerminal_mkOf_unique (E A : Type u) [Group E] [Unique E] [Unique A]
    (F : A → Subgroup E) (hF : ∀ a : A, (F a : Set E) = {1}) :
    Limits.IsTerminal (SoftGrpCat.mkOf E A F) :=
  Limits.IsTerminal.ofUniqueHom
    (fun X ↦
      { hom := (1 : X.Grp →* E)
        paramMap := fun _ ↦ (default : A)
        map_approx := by
          intro x
          apply SetLike.coe_injective
          change (((X.approx x).map (1 : X.Grp →* E) : Subgroup E) : Set E) =
            (F (default : A) : Set E)
          rw [hF (default : A), Subgroup.coe_map]
          ext e
          simp only [Set.mem_image, SetLike.mem_coe, MonoidHom.one_apply, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, he⟩ ↦ he.symm, fun he ↦ ⟨1, (X.approx x).one_mem, he.symm⟩⟩ })
    (by
      intro X m
      apply hom_ext
      · ext g
        exact @Subsingleton.elim E _ _ _
      · funext x
        exact @Subsingleton.elim A _ _ _)

/-- In any soft group `S` whose underlying group `S.Grp` has a unique element, every approximation
set `S.approxSet a` equals `{1}`. -/
theorem approxSet_eq_singleton_one_of_unique (S : SoftGrpCat.{u}) [Unique S.Grp] (a : S.Param) :
    S.approxSet a = {1} := by
  ext e
  simp only [SoftGrpCat.approxSet_apply, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun _ ↦ Subsingleton.elim e 1, ?_⟩
  rintro rfl
  exact (S.approx a).one_mem

/-- Every soft group `S` whose underlying group `S.Grp` and parameter type `S.Param` are both
unique is a terminal object in `SoftGrpCat`. -/
def isTerminal_of_unique (S : SoftGrpCat.{u}) [Unique S.Grp] [Unique S.Param] :
    Limits.IsTerminal S :=
  Limits.IsTerminal.ofUniqueHom
    (fun X ↦
      { hom := 1
        paramMap := fun _ ↦ default
        map_approx := by
          intro x
          ext e
          obtain rfl : e = 1 := Subsingleton.elim e 1
          exact ⟨fun _ ↦ (S.approx default).one_mem,
            fun _ ↦ Subgroup.mem_map.mpr ⟨1, (X.approx x).one_mem, rfl⟩⟩ })
    (by
      intro X m
      apply hom_ext
      · ext g
        exact Subsingleton.elim _ _
      · funext x
        exact Subsingleton.elim _ _)

/-- Chosen canonical terminal object `(⊤, PUnit)_{PUnit}` in `SoftGrpCat.{u}`. -/
def terminalSoftGrp : SoftGrpCat.{u} :=
  SoftGrpCat.mkOf PUnit.{u + 1} PUnit.{u + 1} (fun _ ↦ ⊤)

/-- Underlying group of `terminalSoftGrp`. -/
@[simp]
theorem terminalSoftGrp_grp : terminalSoftGrp.{u}.Grp = PUnit.{u + 1} := rfl

/-- Parameter type of `terminalSoftGrp`. -/
@[simp]
theorem terminalSoftGrp_param : terminalSoftGrp.{u}.Param = PUnit.{u + 1} := rfl

/-- Subgroup approximation of `terminalSoftGrp` at any parameter. -/
@[simp, grind =]
theorem terminalSoftGrp_approx (a : PUnit.{u + 1}) : terminalSoftGrp.{u}.approx a = ⊤ := rfl

/-- `Unique` instance on the underlying group of `terminalSoftGrp`. -/
instance instUniqueTerminalSoftGrpGrp : Unique terminalSoftGrp.{u}.Grp :=
  inferInstanceAs (Unique PUnit.{u + 1})

/-- `Unique` instance on the parameter type of `terminalSoftGrp`. -/
instance instUniqueTerminalSoftGrpParam : Unique terminalSoftGrp.{u}.Param :=
  inferInstanceAs (Unique PUnit.{u + 1})

/-- Set-valued approximation of `terminalSoftGrp` at `PUnit.unit` equals `{1}`. -/
theorem terminalSoftGrp_approxSet : terminalSoftGrp.{u}.approxSet PUnit.unit = {1} :=
  approxSet_eq_singleton_one_of_unique terminalSoftGrp.{u} PUnit.unit

/-- Canonical morphism from any soft group `X` to the terminal soft group `terminalSoftGrp`. -/
def terminalSoftGrpTo (X : SoftGrpCat.{u}) : X ⟶ terminalSoftGrp.{u} where
  hom := (1 : X.Grp →* PUnit.{u + 1})
  paramMap := fun _ ↦ PUnit.unit
  map_approx := by
    intro x
    change (X.approx x).map (1 : X.Grp →* PUnit.{u + 1}) = (⊤ : Subgroup PUnit.{u + 1})
    ext ⟨⟩
    exact ⟨fun _ ↦ Subgroup.mem_top _,
      fun _ ↦ Subgroup.mem_map.mpr ⟨1, (X.approx x).one_mem, rfl⟩⟩

/-- Underlying group homomorphism of `terminalSoftGrpTo X`. -/
@[simp, grind =]
theorem terminalSoftGrpTo_hom (X : SoftGrpCat.{u}) : (terminalSoftGrpTo X).hom = 1 := rfl

/-- Underlying parameter map of `terminalSoftGrpTo X`. -/
@[simp, grind =]
theorem terminalSoftGrpTo_paramMap (X : SoftGrpCat.{u}) :
    (terminalSoftGrpTo X).paramMap = fun _ ↦ PUnit.unit := rfl

/-- Uniqueness of morphisms into `terminalSoftGrp`. -/
theorem terminalSoftGrpTo_unique {X : SoftGrpCat.{u}} (u : X ⟶ terminalSoftGrp.{u}) :
    u = terminalSoftGrpTo X := by
  apply hom_ext
  · ext g
    exact Subsingleton.elim _ _
  · funext x
    exact Subsingleton.elim _ _

/-- Witness that `terminalSoftGrp` is a terminal object in `SoftGrpCat`. -/
def terminalSoftGrpIsTerminal : Limits.IsTerminal terminalSoftGrp.{u} :=
  Limits.IsTerminal.ofUniqueHom terminalSoftGrpTo (fun _ u ↦ terminalSoftGrpTo_unique u)

/-- Chosen limit cone over the empty diagram in `SoftGrpCat` with vertex `terminalSoftGrp`. -/
def terminalLimitCone : Limits.LimitCone (Functor.empty.{0} SoftGrpCat.{u}) :=
  ⟨Limits.asEmptyCone terminalSoftGrp.{u}, terminalSoftGrpIsTerminal.{u}⟩

/-- Cone point of `terminalLimitCone` is definitionally `terminalSoftGrp`. -/
@[simp]
theorem terminalLimitCone_pt : terminalLimitCone.{u}.cone.pt = terminalSoftGrp.{u} := rfl

/-! ### Projection morphisms on binary and finite soft products -/

/-- First coordinate projection morphism `(p₁, Π₁) : softProd X₁ X₂ ⟶ X₁` on the binary soft
product. -/
def softProdFst (X₁ X₂ : SoftGrpCat.{u}) : softProd X₁ X₂ ⟶ X₁ where
  hom := MonoidHom.fst X₁.Grp X₂.Grp
  paramMap := Prod.fst
  map_approx := by
    intro p
    change ((X₁.approx p.1).prod (X₂.approx p.2)).map (MonoidHom.fst X₁.Grp X₂.Grp) =
      X₁.approx p.1
    ext g₁
    simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_fst]
    exact ⟨fun ⟨q, hq, hg⟩ ↦ hg ▸ hq.1,
      fun hg₁ ↦ ⟨(g₁, 1), ⟨hg₁, (X₂.approx p.2).one_mem⟩, rfl⟩⟩

/-- Underlying group homomorphism of `softProdFst X₁ X₂`. -/
@[simp, grind =]
theorem softProdFst_hom (X₁ X₂ : SoftGrpCat.{u}) :
    (softProdFst X₁ X₂).hom = MonoidHom.fst X₁.Grp X₂.Grp := rfl

/-- Underlying parameter map of `softProdFst X₁ X₂`. -/
@[simp, grind =]
theorem softProdFst_paramMap (X₁ X₂ : SoftGrpCat.{u}) :
    (softProdFst X₁ X₂).paramMap = Prod.fst := rfl

/-- Second coordinate projection morphism `(p₂, Π₂) : softProd X₁ X₂ ⟶ X₂` on the binary soft
product. -/
def softProdSnd (X₁ X₂ : SoftGrpCat.{u}) : softProd X₁ X₂ ⟶ X₂ where
  hom := MonoidHom.snd X₁.Grp X₂.Grp
  paramMap := Prod.snd
  map_approx := by
    intro p
    change ((X₁.approx p.1).prod (X₂.approx p.2)).map (MonoidHom.snd X₁.Grp X₂.Grp) =
      X₂.approx p.2
    ext g₂
    simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_snd]
    exact ⟨fun ⟨q, hq, hg⟩ ↦ hg ▸ hq.2,
      fun hg₂ ↦ ⟨(1, g₂), ⟨(X₁.approx p.1).one_mem, hg₂⟩, rfl⟩⟩

/-- Underlying group homomorphism of `softProdSnd X₁ X₂`. -/
@[simp, grind =]
theorem softProdSnd_hom (X₁ X₂ : SoftGrpCat.{u}) :
    (softProdSnd X₁ X₂).hom = MonoidHom.snd X₁.Grp X₂.Grp := rfl

/-- Underlying parameter map of `softProdSnd X₁ X₂`. -/
@[simp, grind =]
theorem softProdSnd_paramMap (X₁ X₂ : SoftGrpCat.{u}) :
    (softProdSnd X₁ X₂).paramMap = Prod.snd := rfl

/-- `i`-th coordinate projection morphism `(pᵢ, Πᵢ) : finSoftProd X ⟶ X i` on the `n`-fold soft
product of a finite family `X : Fin n → SoftGrpCat`. -/
def finSoftProdProj {n : ℕ} (X : Fin n → SoftGrpCat.{u}) (i : Fin n) :
    finSoftProd X ⟶ X i where
  hom := Pi.evalMonoidHom (fun j ↦ (X j).Grp) i
  paramMap x := x i
  map_approx := by
    intro x
    change (Subgroup.pi Set.univ (fun j ↦ (X j).approx (x j))).map
      (Pi.evalMonoidHom (fun j ↦ (X j).Grp) i) = (X i).approx (x i)
    ext gᵢ
    simp only [Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ, forall_const,
      Pi.evalMonoidHom_apply]
    refine ⟨fun ⟨g, hg, hgi⟩ ↦ hgi ▸ hg i, fun hgᵢ ↦ ?_⟩
    refine ⟨Function.update (1 : ∀ j : Fin n, (X j).Grp) i gᵢ, fun j ↦ ?_,
      Function.update_self i gᵢ (1 : ∀ j : Fin n, (X j).Grp)⟩
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      exact hgᵢ
    · rw [Function.update_of_ne hji]
      exact ((X j).approx (x j)).one_mem

/-- Underlying group homomorphism of `finSoftProdProj X i`. -/
@[simp, grind =]
theorem finSoftProdProj_hom {n : ℕ} (X : Fin n → SoftGrpCat.{u}) (i : Fin n) :
    (finSoftProdProj X i).hom = Pi.evalMonoidHom (fun j ↦ (X j).Grp) i := rfl

/-- Underlying parameter map of `finSoftProdProj X i`. -/
@[simp, grind =]
theorem finSoftProdProj_paramMap {n : ℕ} (X : Fin n → SoftGrpCat.{u}) (i : Fin n) :
    (finSoftProdProj X i).paramMap = fun x ↦ x i := rfl

/-! ### Discrepancy counterexample and sharp subdirect criterion for `softProd` -/

/-- On `zmod2CompleteSoftGrp` (`G = Multiplicative (ZMod 2)`, singleton parameter type, full
subgroup `⊤`), there is no morphism `u` into `softProd zmod2CompleteSoftGrp zmod2CompleteSoftGrp`
composing with both projections `softProdFst` and `softProdSnd` to the identity. -/
theorem not_exists_lift_softProd_zmod2CompleteSoftGrp :
    ¬ ∃ u : zmod2CompleteSoftGrp ⟶ softProd zmod2CompleteSoftGrp zmod2CompleteSoftGrp,
      u ≫ softProdFst _ _ = 𝟙 _ ∧ u ≫ softProdSnd _ _ = 𝟙 _ := by
  rintro ⟨u, h₁, h₂⟩
  have hg₁ : ∀ g : zmod2CompleteSoftGrp.Grp, (u.hom g).1 = g := fun g ↦
    congrArg (fun w : zmod2CompleteSoftGrp ⟶ zmod2CompleteSoftGrp ↦ w.hom g) h₁
  have hg₂ : ∀ g : zmod2CompleteSoftGrp.Grp, (u.hom g).2 = g := fun g ↦
    congrArg (fun w : zmod2CompleteSoftGrp ⟶ zmod2CompleteSoftGrp ↦ w.hom g) h₂
  let g₀ : zmod2CompleteSoftGrp.Grp := Multiplicative.ofAdd (1 : ZMod 2)
  have hmem_prod : (1, g₀) ∈
      (softProd zmod2CompleteSoftGrp zmod2CompleteSoftGrp).approx (u.paramMap PUnit.unit) :=
    Subgroup.mem_prod.mpr ⟨Subgroup.mem_top 1, Subgroup.mem_top g₀⟩
  rw [← u.map_approx PUnit.unit] at hmem_prod
  rcases Subgroup.mem_map.mp hmem_prod with ⟨g, _, hg_eq⟩
  have hfst : g = 1 := (hg₁ g).symm.trans (congrArg Prod.fst hg_eq)
  have hsnd : g = g₀ := (hg₂ g).symm.trans (congrArg Prod.snd hg_eq)
  have h01 : Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 : ZMod 2) :=
    hfst.symm.trans hsnd
  cases Multiplicative.ofAdd.injective h01

/-- The binary fan on `softProd zmod2CompleteSoftGrp zmod2CompleteSoftGrp` with projections
`softProdFst` and `softProdSnd` admits no `Limits.IsLimit` structure. -/
theorem isEmpty_isLimit_softProd_zmod2CompleteSoftGrp :
    IsEmpty (Limits.IsLimit (Limits.BinaryFan.mk
      (softProdFst zmod2CompleteSoftGrp zmod2CompleteSoftGrp)
      (softProdSnd zmod2CompleteSoftGrp zmod2CompleteSoftGrp))) := by
  refine ⟨fun hL ↦ not_exists_lift_softProd_zmod2CompleteSoftGrp ?_⟩
  obtain ⟨u, h₁, h₂⟩ := Limits.BinaryFan.IsLimit.lift' hL
    (𝟙 zmod2CompleteSoftGrp) (𝟙 zmod2CompleteSoftGrp)
  exact ⟨u, h₁, h₂⟩

/-- Predicate on a pair of soft groups `(X₁, X₂)` asserting that every subdirect subgroup
`S ≤ X₁.Grp × X₂.Grp` projecting onto `X₁.approx a₁` and `X₂.approx a₂` equals the full product
subgroup `(X₁.approx a₁).prod (X₂.approx a₂)`. -/
def IsSubdirectFullPair (X₁ X₂ : SoftGrpCat.{u}) : Prop :=
  ∀ (a₁ : X₁.Param) (a₂ : X₂.Param) (S : Subgroup (X₁.Grp × X₂.Grp)),
    S.map (MonoidHom.fst X₁.Grp X₂.Grp) = X₁.approx a₁ →
    S.map (MonoidHom.snd X₁.Grp X₂.Grp) = X₂.approx a₂ →
    S = (X₁.approx a₁).prod (X₂.approx a₂)

/-- Definitional unfolding of `IsSubdirectFullPair`. -/
theorem isSubdirectFullPair_def (X₁ X₂ : SoftGrpCat.{u}) :
    IsSubdirectFullPair X₁ X₂ =
      (∀ (a₁ : X₁.Param) (a₂ : X₂.Param) (S : Subgroup (X₁.Grp × X₂.Grp)),
        S.map (MonoidHom.fst X₁.Grp X₂.Grp) = X₁.approx a₁ →
        S.map (MonoidHom.snd X₁.Grp X₂.Grp) = X₂.approx a₂ →
        S = (X₁.approx a₁).prod (X₂.approx a₂)) := rfl

/-- Universal subdirect-product characterization of `IsSubdirectFullPair`. -/
theorem isSubdirectFullPair_iff (X₁ X₂ : SoftGrpCat.{u}) :
    IsSubdirectFullPair X₁ X₂ ↔
      ∀ (a₁ : X₁.Param) (a₂ : X₂.Param) (S : Subgroup (X₁.Grp × X₂.Grp)),
        S.map (MonoidHom.fst X₁.Grp X₂.Grp) = X₁.approx a₁ →
        S.map (MonoidHom.snd X₁.Grp X₂.Grp) = X₂.approx a₂ →
        S = (X₁.approx a₁).prod (X₂.approx a₂) := Iff.rfl

/-- Mediating morphism `(g₁.hom.prod g₂.hom, (g₁.paramMap, g₂.paramMap)) : W ⟶ softProd X₁ X₂`
when `(X₁, X₂)` satisfies `IsSubdirectFullPair`. -/
def softProdLiftOfSubdirectFull {W X₁ X₂ : SoftGrpCat.{u}} (h : IsSubdirectFullPair X₁ X₂)
    (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) : W ⟶ softProd X₁ X₂ where
  hom := g₁.hom.prod g₂.hom
  paramMap w := (g₁.paramMap w, g₂.paramMap w)
  map_approx := by
    intro w
    change (W.approx w).map (g₁.hom.prod g₂.hom) =
      (X₁.approx (g₁.paramMap w)).prod (X₂.approx (g₂.paramMap w))
    refine h (g₁.paramMap w) (g₂.paramMap w) ((W.approx w).map (g₁.hom.prod g₂.hom)) ?_ ?_
    · rw [Subgroup.map_map, MonoidHom.fst_comp_prod, g₁.map_approx]
    · rw [Subgroup.map_map, MonoidHom.snd_comp_prod, g₂.map_approx]

/-- Underlying group homomorphism of `softProdLiftOfSubdirectFull h g₁ g₂`. -/
@[simp, grind =]
theorem softProdLiftOfSubdirectFull_hom {W X₁ X₂ : SoftGrpCat.{u}}
    (h : IsSubdirectFullPair X₁ X₂) (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    (softProdLiftOfSubdirectFull h g₁ g₂).hom = g₁.hom.prod g₂.hom := rfl

/-- Underlying parameter map of `softProdLiftOfSubdirectFull h g₁ g₂`. -/
@[simp, grind =]
theorem softProdLiftOfSubdirectFull_paramMap {W X₁ X₂ : SoftGrpCat.{u}}
    (h : IsSubdirectFullPair X₁ X₂) (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    (softProdLiftOfSubdirectFull h g₁ g₂).paramMap = fun w ↦ (g₁.paramMap w, g₂.paramMap w) := rfl

/-- First projection factorization for `softProdLiftOfSubdirectFull`. -/
@[simp, grind =]
theorem softProdLiftOfSubdirectFull_fst {W X₁ X₂ : SoftGrpCat.{u}}
    (h : IsSubdirectFullPair X₁ X₂) (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    softProdLiftOfSubdirectFull h g₁ g₂ ≫ softProdFst X₁ X₂ = g₁ := by
  apply hom_ext <;> rfl

/-- Second projection factorization for `softProdLiftOfSubdirectFull`. -/
@[simp, grind =]
theorem softProdLiftOfSubdirectFull_snd {W X₁ X₂ : SoftGrpCat.{u}}
    (h : IsSubdirectFullPair X₁ X₂) (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    softProdLiftOfSubdirectFull h g₁ g₂ ≫ softProdSnd X₁ X₂ = g₂ := by
  apply hom_ext <;> rfl

/-- Uniqueness of morphisms into `softProd X₁ X₂` with prescribed projections. -/
theorem eq_softProdLiftOfSubdirectFull {W X₁ X₂ : SoftGrpCat.{u}}
    (h : IsSubdirectFullPair X₁ X₂) {g₁ : W ⟶ X₁} {g₂ : W ⟶ X₂}
    (m : W ⟶ softProd X₁ X₂) (h₁ : m ≫ softProdFst X₁ X₂ = g₁)
    (h₂ : m ≫ softProdSnd X₁ X₂ = g₂) :
    m = softProdLiftOfSubdirectFull h g₁ g₂ := by
  apply hom_ext
  · ext w
    exact Prod.ext
      (congrArg (fun u : W ⟶ X₁ ↦ u.hom w) h₁)
      (congrArg (fun u : W ⟶ X₂ ↦ u.hom w) h₂)
  · funext x
    exact Prod.ext
      (congrArg (fun u : W ⟶ X₁ ↦ u.paramMap x) h₁)
      (congrArg (fun u : W ⟶ X₂ ↦ u.paramMap x) h₂)

/-- When `IsSubdirectFullPair X₁ X₂` holds, `(softProd X₁ X₂, softProdFst, softProdSnd)` is a
categorical binary product in `SoftGrpCat`. -/
def isLimit_softProd_of_isSubdirectFullPair {X₁ X₂ : SoftGrpCat.{u}}
    (h : IsSubdirectFullPair X₁ X₂) :
    Limits.IsLimit (Limits.BinaryFan.mk (softProdFst X₁ X₂) (softProdSnd X₁ X₂)) :=
  Limits.BinaryFan.IsLimit.mk _
    (fun g₁ g₂ ↦ softProdLiftOfSubdirectFull h g₁ g₂)
    (fun g₁ g₂ ↦ softProdLiftOfSubdirectFull_fst h g₁ g₂)
    (fun g₁ g₂ ↦ softProdLiftOfSubdirectFull_snd h g₁ g₂)
    (fun _ _ m h₁ h₂ ↦ eq_softProdLiftOfSubdirectFull h m h₁ h₂)

/-- Exact characterization: the binary soft product cone `(softProd X₁ X₂, softProdFst,
softProdSnd)` is a limit cone in `SoftGrpCat` if and only if `IsSubdirectFullPair X₁ X₂` holds. -/
theorem nonempty_isLimit_softProd_iff (X₁ X₂ : SoftGrpCat.{u}) :
    Nonempty (Limits.IsLimit (Limits.BinaryFan.mk (softProdFst X₁ X₂) (softProdSnd X₁ X₂))) ↔
      IsSubdirectFullPair X₁ X₂ := by
  refine ⟨fun ⟨hL⟩ a₁ a₂ S hS₁ hS₂ ↦ ?_, fun h ↦ ⟨isLimit_softProd_of_isSubdirectFullPair h⟩⟩
  have htop_sub : (⊤ : Subgroup ↥S).map S.subtype = S := by
    ext p
    simp only [Subgroup.mem_map, Subgroup.mem_top, Subgroup.coe_subtype, true_and]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩
  let W : SoftGrpCat.{u} := SoftGrpCat.mkOf ↥S PUnit.{u + 1} (fun _ ↦ ⊤)
  let g₁ : W ⟶ X₁ :=
    { hom := (MonoidHom.fst X₁.Grp X₂.Grp).comp S.subtype
      paramMap := fun _ ↦ a₁
      map_approx := by
        intro _
        change (⊤ : Subgroup ↥S).map ((MonoidHom.fst X₁.Grp X₂.Grp).comp S.subtype) = X₁.approx a₁
        rw [← Subgroup.map_map, htop_sub, hS₁] }
  let g₂ : W ⟶ X₂ :=
    { hom := (MonoidHom.snd X₁.Grp X₂.Grp).comp S.subtype
      paramMap := fun _ ↦ a₂
      map_approx := by
        intro _
        change (⊤ : Subgroup ↥S).map ((MonoidHom.snd X₁.Grp X₂.Grp).comp S.subtype) = X₂.approx a₂
        rw [← Subgroup.map_map, htop_sub, hS₂] }
  obtain ⟨u, hu₁, hu₂⟩ := Limits.BinaryFan.IsLimit.lift' hL g₁ g₂
  let u' : W ⟶ softProd X₁ X₂ := u
  have huhom : ∀ s : ↥S, u'.hom s = s.1 := fun s ↦
    Prod.ext
      (congrArg (fun w : W ⟶ X₁ ↦ w.hom s) hu₁)
      (congrArg (fun w : W ⟶ X₂ ↦ w.hom s) hu₂)
  have huparam : u'.paramMap PUnit.unit = (a₁, a₂) :=
    Prod.ext
      (congrArg (fun w : W ⟶ X₁ ↦ w.paramMap PUnit.unit) hu₁)
      (congrArg (fun w : W ⟶ X₂ ↦ w.paramMap PUnit.unit) hu₂)
  have hmap : (W.approx PUnit.unit).map u'.hom =
      (softProd X₁ X₂).approx (a₁, a₂) :=
    (u'.map_approx PUnit.unit).trans (congrArg (softProd X₁ X₂).approx huparam)
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hmem : p ∈ (W.approx PUnit.unit).map u'.hom :=
      Subgroup.mem_map.mpr ⟨⟨p, hp⟩, Subgroup.mem_top _, huhom ⟨p, hp⟩⟩
    change p ∈ (softProd X₁ X₂).approx (a₁, a₂)
    exact hmap ▸ hmem
  · have hmem : p ∈ (W.approx PUnit.unit).map u'.hom := hmap.symm ▸ hp
    rcases Subgroup.mem_map.mp hmem with ⟨s, _, hsp⟩
    have hps : p = s.1 := (huhom s ▸ hsp).symm
    exact hps ▸ s.2

/-- `zmod2CompleteSoftGrp` paired with itself does not satisfy `IsSubdirectFullPair`. -/
theorem not_isSubdirectFullPair_zmod2CompleteSoftGrp :
    ¬ IsSubdirectFullPair zmod2CompleteSoftGrp zmod2CompleteSoftGrp := by
  rw [← nonempty_isLimit_softProd_iff]
  exact not_nonempty_iff.mpr isEmpty_isLimit_softProd_zmod2CompleteSoftGrp

/-- Whenever `X₁` or `X₂` is a trivial soft group (`F(a) = ⊥` for all parameters), the pair
`(X₁, X₂)` satisfies `IsSubdirectFullPair`. -/
theorem isSubdirectFullPair_of_isTrivialSoftGroup {X₁ X₂ : SoftGrpCat.{u}}
    (h : IsTrivialSoftGroup X₁ ∨ IsTrivialSoftGroup X₂) :
    IsSubdirectFullPair X₁ X₂ := by
  intro a₁ a₂ S hS₁ hS₂
  apply le_antisymm
  · rintro ⟨x₁, x₂⟩ hp
    refine Subgroup.mem_prod.mpr ⟨?_, ?_⟩
    · rw [← hS₁]
      exact Subgroup.mem_map.mpr ⟨(x₁, x₂), hp, rfl⟩
    · rw [← hS₂]
      exact Subgroup.mem_map.mpr ⟨(x₁, x₂), hp, rfl⟩
  · rcases h with h₁ | h₂
    · rintro ⟨x₁, x₂⟩ hp
      obtain ⟨hx₁, hx₂⟩ := Subgroup.mem_prod.mp hp
      rw [h₁ a₁, Subgroup.mem_bot] at hx₁
      subst hx₁
      rw [← hS₂] at hx₂
      rcases Subgroup.mem_map.mp hx₂ with ⟨⟨y₁, y₂⟩, hyS, rfl⟩
      have hy₁ : y₁ ∈ X₁.approx a₁ := by
        rw [← hS₁]
        exact Subgroup.mem_map.mpr ⟨(y₁, y₂), hyS, rfl⟩
      rw [h₁ a₁, Subgroup.mem_bot] at hy₁
      subst hy₁
      exact hyS
    · rintro ⟨x₁, x₂⟩ hp
      obtain ⟨hx₁, hx₂⟩ := Subgroup.mem_prod.mp hp
      rw [h₂ a₂, Subgroup.mem_bot] at hx₂
      subst hx₂
      rw [← hS₁] at hx₁
      rcases Subgroup.mem_map.mp hx₁ with ⟨⟨y₁, y₂⟩, hyS, rfl⟩
      have hy₂ : y₂ ∈ X₂.approx a₂ := by
        rw [← hS₂]
        exact Subgroup.mem_map.mpr ⟨(y₁, y₂), hyS, rfl⟩
      rw [h₂ a₂, Subgroup.mem_bot] at hy₂
      subst hy₂
      exact hyS

/-- Whenever `X₁` or `X₂` is a trivial soft group, `(softProd X₁ X₂, softProdFst, softProdSnd)` is
unconditionally a categorical binary product in `SoftGrpCat`. -/
def isLimit_softProd_of_isTrivialSoftGroup {X₁ X₂ : SoftGrpCat.{u}}
    (h : IsTrivialSoftGroup X₁ ∨ IsTrivialSoftGroup X₂) :
    Limits.IsLimit (Limits.BinaryFan.mk (softProdFst X₁ X₂) (softProdSnd X₁ X₂)) :=
  isLimit_softProd_of_isSubdirectFullPair (isSubdirectFullPair_of_isTrivialSoftGroup h)

/-! ### Genuine categorical binary product `catProd` in `SoftGrpCat` -/

/-- Parameter type for the categorical binary product of `X₁` and `X₂` in `SoftGrpCat`, consisting
of triples `(a₁, a₂, S)` where `S ≤ X₁.Grp × X₂.Grp` is a subdirect subgroup projecting onto
`X₁.approx a₁` and `X₂.approx a₂`. -/
def SubdirectParam (X₁ X₂ : SoftGrpCat.{u}) : Type u :=
  { p : X₁.Param × X₂.Param × Subgroup (X₁.Grp × X₂.Grp) //
    p.2.2.map (MonoidHom.fst X₁.Grp X₂.Grp) = X₁.approx p.1 ∧
      p.2.2.map (MonoidHom.snd X₁.Grp X₂.Grp) = X₂.approx p.2.1 }

/-- Categorical binary product `catProd X₁ X₂` of two objects in `SoftGrpCat`, over `X₁.Grp ×
X₂.Grp` with parameter type `SubdirectParam X₁ X₂` and subgroup approximation `(a₁, a₂, S) ↦ S`. -/
def catProd (X₁ X₂ : SoftGrpCat.{u}) : SoftGrpCat.{u} where
  Grp := X₁.Grp × X₂.Grp
  Param := SubdirectParam X₁ X₂
  approx p := p.1.2.2

/-- Underlying group of `catProd X₁ X₂`. -/
@[simp]
theorem catProd_grp (X₁ X₂ : SoftGrpCat.{u}) : (catProd X₁ X₂).Grp = (X₁.Grp × X₂.Grp) := rfl

/-- Parameter type of `catProd X₁ X₂`. -/
@[simp]
theorem catProd_param (X₁ X₂ : SoftGrpCat.{u}) : (catProd X₁ X₂).Param = SubdirectParam X₁ X₂ :=
  rfl

/-- Subgroup approximation of `catProd X₁ X₂` at `p : SubdirectParam X₁ X₂`. -/
@[simp, grind =]
theorem catProd_approx (X₁ X₂ : SoftGrpCat.{u}) (p : SubdirectParam X₁ X₂) :
    (catProd X₁ X₂).approx p = p.1.2.2 := rfl

/-- First categorical projection `catProd X₁ X₂ ⟶ X₁`. -/
def catProdFst (X₁ X₂ : SoftGrpCat.{u}) : catProd X₁ X₂ ⟶ X₁ where
  hom := MonoidHom.fst X₁.Grp X₂.Grp
  paramMap p := p.1.1
  map_approx := by
    intro p
    exact p.2.1

/-- Underlying group homomorphism of `catProdFst X₁ X₂`. -/
@[simp, grind =]
theorem catProdFst_hom (X₁ X₂ : SoftGrpCat.{u}) :
    (catProdFst X₁ X₂).hom = MonoidHom.fst X₁.Grp X₂.Grp := rfl

/-- Underlying parameter map of `catProdFst X₁ X₂`. -/
@[simp, grind =]
theorem catProdFst_paramMap (X₁ X₂ : SoftGrpCat.{u}) :
    (catProdFst X₁ X₂).paramMap = fun p ↦ p.1.1 := rfl

/-- Second categorical projection `catProd X₁ X₂ ⟶ X₂`. -/
def catProdSnd (X₁ X₂ : SoftGrpCat.{u}) : catProd X₁ X₂ ⟶ X₂ where
  hom := MonoidHom.snd X₁.Grp X₂.Grp
  paramMap p := p.1.2.1
  map_approx := by
    intro p
    exact p.2.2

/-- Underlying group homomorphism of `catProdSnd X₁ X₂`. -/
@[simp, grind =]
theorem catProdSnd_hom (X₁ X₂ : SoftGrpCat.{u}) :
    (catProdSnd X₁ X₂).hom = MonoidHom.snd X₁.Grp X₂.Grp := rfl

/-- Underlying parameter map of `catProdSnd X₁ X₂`. -/
@[simp, grind =]
theorem catProdSnd_paramMap (X₁ X₂ : SoftGrpCat.{u}) :
    (catProdSnd X₁ X₂).paramMap = fun p ↦ p.1.2.1 := rfl

/-- Universal mediating morphism `catProdLift g₁ g₂ : W ⟶ catProd X₁ X₂` for any pair of morphisms
`g₁ : W ⟶ X₁` and `g₂ : W ⟶ X₂` in `SoftGrpCat`. -/
def catProdLift {W X₁ X₂ : SoftGrpCat.{u}} (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    W ⟶ catProd X₁ X₂ where
  hom := g₁.hom.prod g₂.hom
  paramMap w :=
    ⟨(g₁.paramMap w, g₂.paramMap w, (W.approx w).map (g₁.hom.prod g₂.hom)), by
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [Subgroup.map_map, MonoidHom.fst_comp_prod, g₁.map_approx]
      · rw [Subgroup.map_map, MonoidHom.snd_comp_prod, g₂.map_approx]⟩
  map_approx := by
    intro _
    rfl

/-- Underlying group homomorphism of `catProdLift g₁ g₂`. -/
@[simp, grind =]
theorem catProdLift_hom {W X₁ X₂ : SoftGrpCat.{u}} (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    (catProdLift g₁ g₂).hom = g₁.hom.prod g₂.hom := rfl

/-- First projection factorization `catProdLift g₁ g₂ ≫ catProdFst X₁ X₂ = g₁`. -/
@[simp, grind =]
theorem catProdLift_fst {W X₁ X₂ : SoftGrpCat.{u}} (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    catProdLift g₁ g₂ ≫ catProdFst X₁ X₂ = g₁ := by
  apply hom_ext <;> rfl

/-- Second projection factorization `catProdLift g₁ g₂ ≫ catProdSnd X₁ X₂ = g₂`. -/
@[simp, grind =]
theorem catProdLift_snd {W X₁ X₂ : SoftGrpCat.{u}} (g₁ : W ⟶ X₁) (g₂ : W ⟶ X₂) :
    catProdLift g₁ g₂ ≫ catProdSnd X₁ X₂ = g₂ := by
  apply hom_ext <;> rfl

/-- Uniqueness of the universal lift into `catProd X₁ X₂`: any `m : W ⟶ catProd X₁ X₂` factoring
`g₁` and `g₂` through `catProdFst` and `catProdSnd` equals `catProdLift g₁ g₂`, since its third
parameter coordinate `(m.paramMap w).1.2.2` is forced by `m.map_approx w`. -/
theorem eq_catProdLift {W X₁ X₂ : SoftGrpCat.{u}} {g₁ : W ⟶ X₁} {g₂ : W ⟶ X₂}
    (m : W ⟶ catProd X₁ X₂) (h₁ : m ≫ catProdFst X₁ X₂ = g₁) (h₂ : m ≫ catProdSnd X₁ X₂ = g₂) :
    m = catProdLift g₁ g₂ := by
  have hhom : m.hom = g₁.hom.prod g₂.hom := by
    ext w
    exact Prod.ext
      (congrArg (fun u : W ⟶ X₁ ↦ u.hom w) h₁)
      (congrArg (fun u : W ⟶ X₂ ↦ u.hom w) h₂)
  apply hom_ext hhom
  funext w
  apply Subtype.ext
  refine Prod.ext (congrArg (fun u : W ⟶ X₁ ↦ u.paramMap w) h₁) (Prod.ext ?_ ?_)
  · exact congrArg (fun u : W ⟶ X₂ ↦ u.paramMap w) h₂
  · change (catProd X₁ X₂).approx (m.paramMap w) = (W.approx w).map (g₁.hom.prod g₂.hom)
    rw [← m.map_approx w, hhom]
    rfl

/-- Extensionality for morphisms into `catProd X₁ X₂` via the two projections `catProdFst` and
`catProdSnd`. -/
theorem catProd_hom_ext {W X₁ X₂ : SoftGrpCat.{u}} {m₁ m₂ : W ⟶ catProd X₁ X₂}
    (h₁ : m₁ ≫ catProdFst X₁ X₂ = m₂ ≫ catProdFst X₁ X₂)
    (h₂ : m₁ ≫ catProdSnd X₁ X₂ = m₂ ≫ catProdSnd X₁ X₂) : m₁ = m₂ :=
  (eq_catProdLift m₁ h₁ h₂).trans (eq_catProdLift m₂ rfl rfl).symm

/-- Canonical comparison morphism `softProd X₁ X₂ ⟶ catProd X₁ X₂` embedding full product
subgroups `(X₁.approx a₁).prod (X₂.approx a₂)` as subdirect parameters. -/
def softProdToCatProd (X₁ X₂ : SoftGrpCat.{u}) : softProd X₁ X₂ ⟶ catProd X₁ X₂ :=
  catProdLift (softProdFst X₁ X₂) (softProdSnd X₁ X₂)

/-- Composing `softProdToCatProd X₁ X₂` with `catProdFst X₁ X₂` recovers `softProdFst X₁ X₂`. -/
@[simp, grind =]
theorem softProdToCatProd_comp_catProdFst (X₁ X₂ : SoftGrpCat.{u}) :
    softProdToCatProd X₁ X₂ ≫ catProdFst X₁ X₂ = softProdFst X₁ X₂ :=
  catProdLift_fst (softProdFst X₁ X₂) (softProdSnd X₁ X₂)

/-- Composing `softProdToCatProd X₁ X₂` with `catProdSnd X₁ X₂` recovers `softProdSnd X₁ X₂`. -/
@[simp, grind =]
theorem softProdToCatProd_comp_catProdSnd (X₁ X₂ : SoftGrpCat.{u}) :
    softProdToCatProd X₁ X₂ ≫ catProdSnd X₁ X₂ = softProdSnd X₁ X₂ :=
  catProdLift_snd (softProdFst X₁ X₂) (softProdSnd X₁ X₂)

/-- `softProdToCatProd X₁ X₂` is always a monomorphism in `SoftGrpCat`. -/
instance instMonoSoftProdToCatProd (X₁ X₂ : SoftGrpCat.{u}) :
    CategoryTheory.Mono (softProdToCatProd X₁ X₂) := by
  refine mono_of_injective (softProdToCatProd X₁ X₂) ?_ ?_
  · intro x y hxy
    exact Prod.ext
      (congrArg (Prod.fst : X₁.Grp × X₂.Grp → X₁.Grp) hxy)
      (congrArg (Prod.snd : X₁.Grp × X₂.Grp → X₂.Grp) hxy)
  · intro a b hab
    have hval := congrArg Subtype.val hab
    exact Prod.ext
      (congrArg (fun t : X₁.Param × X₂.Param × Subgroup (X₁.Grp × X₂.Grp) ↦ t.1) hval)
      (congrArg (fun t : X₁.Param × X₂.Param × Subgroup (X₁.Grp × X₂.Grp) ↦ t.2.1) hval)

/-- Limit witness establishing that `(catProd X₁ X₂, catProdFst X₁ X₂, catProdSnd X₁ X₂)` is the
categorical binary product of `X₁` and `X₂` in `SoftGrpCat`. -/
def catProdIsLimit (X₁ X₂ : SoftGrpCat.{u}) :
    Limits.IsLimit (Limits.BinaryFan.mk (catProdFst X₁ X₂) (catProdSnd X₁ X₂)) :=
  Limits.BinaryFan.IsLimit.mk _
    (fun g₁ g₂ ↦ catProdLift g₁ g₂)
    (fun g₁ g₂ ↦ catProdLift_fst g₁ g₂)
    (fun g₁ g₂ ↦ catProdLift_snd g₁ g₂)
    (fun _ _ m h₁ h₂ ↦ eq_catProdLift m h₁ h₂)

/-- Chosen limit cone for the pair `(X₁, X₂)` in `SoftGrpCat` with vertex `catProd X₁ X₂`. -/
def catProdLimitCone (X₁ X₂ : SoftGrpCat.{u}) : Limits.LimitCone (Limits.pair X₁ X₂) :=
  ⟨Limits.BinaryFan.mk (catProdFst X₁ X₂) (catProdSnd X₁ X₂), catProdIsLimit X₁ X₂⟩

/-- Cone point of `catProdLimitCone X₁ X₂` is definitionally `catProd X₁ X₂`. -/
@[simp]
theorem catProdLimitCone_pt (X₁ X₂ : SoftGrpCat.{u}) :
    (catProdLimitCone X₁ X₂).cone.pt = catProd X₁ X₂ := rfl

/-! ### Cartesian monoidal and symmetric monoidal structures on `SoftGrpCat` -/

/-- Cartesian monoidal category structure on `SoftGrpCat` given by the chosen terminal cone
`terminalLimitCone` and chosen binary product cones `catProdLimitCone`. -/
scoped instance instCartesianMonoidalCategorySoftGrpCat :
    CartesianMonoidalCategory SoftGrpCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone catProdLimitCone

/-- Canonical braided monoidal structure on `SoftGrpCat` induced by its Cartesian monoidal
structure. -/
scoped instance instBraidedCategorySoftGrpCat : BraidedCategory SoftGrpCat.{u} :=
  .ofCartesianMonoidalCategory

/-- Symmetric monoidal category structure on `SoftGrpCat`, synthesized automatically from its
Cartesian braided monoidal structure. -/
@[instance_reducible]
def symmetricCategorySoftGrpCat : SymmetricCategory SoftGrpCat.{u} :=
  inferInstance

/-- `SoftGrpCat` has all finite categorical products, synthesized automatically from its Cartesian
monoidal structure. -/
theorem hasFiniteProducts_softGrpCat : Limits.HasFiniteProducts SoftGrpCat.{u} :=
  inferInstance

/-- The monoidal unit `𝟙_ SoftGrpCat` is definitionally `terminalSoftGrp`. -/
theorem tensorUnit_eq_terminalSoftGrp : (𝟙_ SoftGrpCat.{u}) = terminalSoftGrp.{u} := rfl

/-- The monoidal tensor product `X₁ ⊗ X₂` in `SoftGrpCat` is definitionally `catProd X₁ X₂`. -/
theorem tensorObj_eq_catProd (X₁ X₂ : SoftGrpCat.{u}) : (X₁ ⊗ X₂) = catProd X₁ X₂ := rfl

/-! ### Direct functorial action and symmetric coherence isomorphisms on `softProd` -/

/-- Functorial action `softProdMap u₁ u₂ : softProd X₁ X₂ ⟶ softProd Y₁ Y₂` of two soft group
morphisms on the binary soft product. -/
def softProdMap {X₁ Y₁ X₂ Y₂ : SoftGrpCat.{u}} (u₁ : X₁ ⟶ Y₁) (u₂ : X₂ ⟶ Y₂) :
    softProd X₁ X₂ ⟶ softProd Y₁ Y₂ where
  hom := u₁.hom.prodMap u₂.hom
  paramMap := Prod.map u₁.paramMap u₂.paramMap
  map_approx := by
    rintro ⟨a₁, a₂⟩
    change ((X₁.approx a₁).prod (X₂.approx a₂)).map (u₁.hom.prodMap u₂.hom) =
      (Y₁.approx (u₁.paramMap a₁)).prod (Y₂.approx (u₂.paramMap a₂))
    ext ⟨y₁, y₂⟩
    simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_prodMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨u₁.map_approx a₁ ▸ Subgroup.mem_map_of_mem u₁.hom hx₁,
        u₂.map_approx a₂ ▸ Subgroup.mem_map_of_mem u₂.hom hx₂⟩
    · rintro ⟨hy₁, hy₂⟩
      rw [← u₁.map_approx a₁] at hy₁
      rw [← u₂.map_approx a₂] at hy₂
      rcases Subgroup.mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Subgroup.mem_map.mp hy₂ with ⟨x₂, hx₂, rfl⟩
      exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩

/-- Underlying group homomorphism of `softProdMap u₁ u₂`. -/
@[simp, grind =]
theorem softProdMap_hom {X₁ Y₁ X₂ Y₂ : SoftGrpCat.{u}} (u₁ : X₁ ⟶ Y₁) (u₂ : X₂ ⟶ Y₂) :
    (softProdMap u₁ u₂).hom = u₁.hom.prodMap u₂.hom := rfl

/-- Underlying parameter map of `softProdMap u₁ u₂`. -/
@[simp, grind =]
theorem softProdMap_paramMap {X₁ Y₁ X₂ Y₂ : SoftGrpCat.{u}} (u₁ : X₁ ⟶ Y₁) (u₂ : X₂ ⟶ Y₂) :
    (softProdMap u₁ u₂).paramMap = Prod.map u₁.paramMap u₂.paramMap := rfl

/-- `softProdMap` preserves identity morphisms. -/
@[simp, grind =]
theorem softProdMap_id (X₁ X₂ : SoftGrpCat.{u}) :
    softProdMap (𝟙 X₁) (𝟙 X₂) = 𝟙 (softProd X₁ X₂) := by
  apply hom_ext
  · ext p
    rfl
  · funext a
    rfl

/-- `softProdMap` preserves composition of morphisms. -/
@[simp, grind =]
theorem softProdMap_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SoftGrpCat.{u}}
    (u₁ : X₁ ⟶ Y₁) (v₁ : Y₁ ⟶ Z₁) (u₂ : X₂ ⟶ Y₂) (v₂ : Y₂ ⟶ Z₂) :
    softProdMap (u₁ ≫ v₁) (u₂ ≫ v₂) = softProdMap u₁ u₂ ≫ softProdMap v₁ v₂ := by
  apply hom_ext
  · ext p
    rfl
  · funext a
    rfl

/-- Coordinate-swap morphism `softProd X Y ⟶ softProd Y X`. -/
def softProdSwap (X Y : SoftGrpCat.{u}) : softProd X Y ⟶ softProd Y X where
  hom := (MonoidHom.snd X.Grp Y.Grp).prod (MonoidHom.fst X.Grp Y.Grp)
  paramMap := Prod.swap
  map_approx := by
    rintro ⟨a, b⟩
    change ((X.approx a).prod (Y.approx b)).map
      ((MonoidHom.snd X.Grp Y.Grp).prod (MonoidHom.fst X.Grp Y.Grp)) =
      (Y.approx b).prod (X.approx a)
    ext ⟨y, x⟩
    simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.prod_apply, MonoidHom.coe_snd,
      MonoidHom.coe_fst, Prod.mk.injEq]
    exact ⟨fun ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hy, hx⟩ ↦ ⟨hy ▸ hy', hx ▸ hx'⟩,
      fun ⟨hy, hx⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, rfl, rfl⟩⟩

/-- Symmetric braiding isomorphism `softProd X Y ≅ softProd Y X` swapping group and parameter
coordinates. -/
def softProdBraiding (X Y : SoftGrpCat.{u}) : softProd X Y ≅ softProd Y X where
  hom := softProdSwap X Y
  inv := softProdSwap Y X
  hom_inv_id := by
    apply hom_ext
    · ext p
      rfl
    · funext a
      rfl
  inv_hom_id := by
    apply hom_ext
    · ext p
      rfl
    · funext a
      rfl

/-- Symmetry of `softProdBraiding`: `(softProdBraiding X Y).symm = softProdBraiding Y X`. -/
@[simp]
theorem softProdBraiding_symm (X Y : SoftGrpCat.{u}) :
    (softProdBraiding X Y).symm = softProdBraiding Y X := rfl

/-- Involution law `(softProdBraiding X Y).hom ≫ (softProdBraiding Y X).hom = 𝟙 (softProd X Y)`. -/
@[simp]
theorem softProdBraiding_hom_comp_hom (X Y : SoftGrpCat.{u}) :
    (softProdBraiding X Y).hom ≫ (softProdBraiding Y X).hom = 𝟙 (softProd X Y) :=
  (softProdBraiding X Y).hom_inv_id

/-- Associator isomorphism `softProd (softProd X Y) Z ≅ softProd X (softProd Y Z)` on `softProd`.
-/
def softProdAssociator (X Y Z : SoftGrpCat.{u}) :
    softProd (softProd X Y) Z ≅ softProd X (softProd Y Z) where
  hom :=
    { hom :=
        { toFun := fun p : (X.Grp × Y.Grp) × Z.Grp ↦ (p.1.1, (p.1.2, p.2))
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      paramMap := fun p : (X.Param × Y.Param) × Z.Param ↦ (p.1.1, (p.1.2, p.2))
      map_approx := by
        rintro ⟨⟨a, b⟩, c⟩
        let f : (X.Grp × Y.Grp) × Z.Grp →* X.Grp × (Y.Grp × Z.Grp) :=
          { toFun := fun p ↦ (p.1.1, (p.1.2, p.2))
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        change (((X.approx a).prod (Y.approx b)).prod (Z.approx c)).map f =
          (X.approx a).prod ((Y.approx b).prod (Z.approx c))
        ext ⟨x, y, z⟩
        simp only [f, Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_mk, OneHom.coe_mk,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨⟨x', y'⟩, z'⟩, ⟨⟨hx, hy⟩, hz⟩, hx_eq, hy_eq, hz_eq⟩ ↦
            ⟨hx_eq ▸ hx, hy_eq ▸ hy, hz_eq ▸ hz⟩,
          fun ⟨hx, hy, hz⟩ ↦ ⟨((x, y), z), ⟨⟨hx, hy⟩, hz⟩, rfl, rfl, rfl⟩⟩ }
  inv :=
    { hom :=
        { toFun := fun p : X.Grp × (Y.Grp × Z.Grp) ↦ ((p.1, p.2.1), p.2.2)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      paramMap := fun p : X.Param × (Y.Param × Z.Param) ↦ ((p.1, p.2.1), p.2.2)
      map_approx := by
        rintro ⟨a, b, c⟩
        let g : X.Grp × (Y.Grp × Z.Grp) →* (X.Grp × Y.Grp) × Z.Grp :=
          { toFun := fun p ↦ ((p.1, p.2.1), p.2.2)
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        change ((X.approx a).prod ((Y.approx b).prod (Z.approx c))).map g =
          ((X.approx a).prod (Y.approx b)).prod (Z.approx c)
        ext ⟨⟨x, y⟩, z⟩
        simp only [g, Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_mk, OneHom.coe_mk,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨x', y', z'⟩, ⟨hx, hy, hz⟩, ⟨hx_eq, hy_eq⟩, hz_eq⟩ ↦
            ⟨⟨hx_eq ▸ hx, hy_eq ▸ hy⟩, hz_eq ▸ hz⟩,
          fun ⟨⟨hx, hy⟩, hz⟩ ↦ ⟨(x, y, z), ⟨hx, hy, hz⟩, ⟨rfl, rfl⟩, rfl⟩⟩ }
  hom_inv_id := by
    apply hom_ext
    · ext p
      rfl
    · funext a
      rfl
  inv_hom_id := by
    apply hom_ext
    · ext p
      rfl
    · funext a
      rfl

/-- Left unitor isomorphism `softProd terminalSoftGrp X ≅ X` with forward morphism `softProdSnd`.
-/
def softProdLeftUnitor (X : SoftGrpCat.{u}) : softProd terminalSoftGrp.{u} X ≅ X where
  hom := softProdSnd terminalSoftGrp.{u} X
  inv :=
    { hom := MonoidHom.inr PUnit.{u + 1} X.Grp
      paramMap := fun a ↦ (PUnit.unit, a)
      map_approx := by
        intro a
        change (X.approx a).map (MonoidHom.inr PUnit.{u + 1} X.Grp) =
          (⊤ : Subgroup PUnit.{u + 1}).prod (X.approx a)
        ext ⟨⟨⟩, x⟩
        simp only [Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_top, MonoidHom.inr_apply,
          Prod.mk.injEq, true_and]
        exact ⟨fun ⟨x', hx', hx_eq⟩ ↦ hx_eq ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩ }
  hom_inv_id := by
    apply hom_ext
    · ext p
      exact Prod.ext (Subsingleton.elim _ _) rfl
    · funext a
      exact Prod.ext (Subsingleton.elim _ _) rfl
  inv_hom_id := by
    apply hom_ext <;> rfl

/-- Right unitor isomorphism `softProd X terminalSoftGrp ≅ X` with forward morphism `softProdFst`.
-/
def softProdRightUnitor (X : SoftGrpCat.{u}) : softProd X terminalSoftGrp.{u} ≅ X where
  hom := softProdFst X terminalSoftGrp.{u}
  inv :=
    { hom := MonoidHom.inl X.Grp PUnit.{u + 1}
      paramMap := fun a ↦ (a, PUnit.unit)
      map_approx := by
        intro a
        change (X.approx a).map (MonoidHom.inl X.Grp PUnit.{u + 1}) =
          (X.approx a).prod (⊤ : Subgroup PUnit.{u + 1})
        ext ⟨x, ⟨⟩⟩
        simp only [Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_top, MonoidHom.inl_apply,
          Prod.mk.injEq, and_true]
        exact ⟨fun ⟨x', hx', hx_eq⟩ ↦ hx_eq ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩ }
  hom_inv_id := by
    apply hom_ext
    · ext p
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · funext a
      exact Prod.ext rfl (Subsingleton.elim _ _)
  inv_hom_id := by
    apply hom_ext <;> rfl

end Papers.arxiv_2307_16493
