module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 Dmitry Filippov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# MLTT Identity Types, Groupoid Semantics, Univalence, and Truncations

Formalization of Sections 3.3, 3.5, and 3.6 (`main.tex:593-926`, Lemmas 2–6, Theorem 7,
Definitions 8–17, and Lemma 11) of Dmitry Filippov, *Canonicity and Computability in Homotopy
Type Theory* (`arXiv:2308.09621`).

Because Lean 4's inductive `Eq` satisfies proof irrelevance / UIP, we formalize Sections 3.3–3.6
using two complementary, non-vacuous, UIP-free frameworks:

1. **Abstract reflexive identity universes (`ReflexiveTypeUniverse`)** without path induction,
   proving Theorem 7 (`main.tex:701-723`) that based path induction is equivalent to transports
   plus contractibility of based path spaces, together with sharpness counterexamples showing
   neither half alone suffices.
2. **The Hofmann–Streicher Groupoid Model (`Mathlib.CategoryTheory.Groupoid` / `Grpd`)**, in
   which types are groupoids, identity types `x =_A y` are discrete hom-groupoids
   `Discrete (x ⟶ y)`, dependent functions are functorial sections, and dependent pairs are
   Grothendieck groupoids. In this model we prove Lemmas 2–6, Lemma 11 (`IdToEq`), the
   characterization of mere propositions (`main.tex:899-900`), propositional truncation, sets,
   `n`-truncated types, and the genuine consistency and non-vacuity of the Univalence Axiom on
   `SetUniverse` (whose identity type `Bool =_U Bool` has two distinct paths, refuting UIP).

## Main definitions

* `Papers.arxiv_2308_09621.ReflexiveTypeUniverse`: abstract MLTT universe with `Σ` and `Id`.
* `Papers.arxiv_2308_09621.DepSection`, `GrothendieckObj`, `SumObj`, `idGrpd`: dependent
  functions, dependent pairs, coproducts, and identity types in `Grpd`.
* `Papers.arxiv_2308_09621.IsGrpdEquiv`, `GrpdEquiv`: bi-invertible equivalences
  (Definitions 9–10, `main.tex:838-855`).
* `Papers.arxiv_2308_09621.IsUnivalent`, `UnivalenceAxiom`, `SetUniverse`: univalence
  (Definitions 12–13, `main.tex:870-884`) and the univalent universe of sets.
* `Papers.arxiv_2308_09621.IsMereProp`, `PropTrunc`, `IsSet`, `IsTruncated`: truncations
  (Definitions 14–17, `main.tex:893-926`).

## Main results

* `Papers.arxiv_2308_09621.basedPathInd_iff_transport_and_idUniq`: Theorem 7
  (`main.tex:701-723`).
* `Papers.arxiv_2308_09621.id_equivalence_grpd`: Lemma 2 (`main.tex:593-610`).
* `Papers.arxiv_2308_09621.coprodUniqObj`, `coprodUniq_exists`: Lemma 3 (`main.tex:624-638`).
* `Papers.arxiv_2308_09621.basedPathUniq`: Lemma 4 (`main.tex:649-657`).
* `Papers.arxiv_2308_09621.ap_refl_eq`: Lemma 5 (`main.tex:665-678`).
* `Papers.arxiv_2308_09621.transport_refl_eq`: Lemma 6 (`main.tex:683-695`).
* `Papers.arxiv_2308_09621.idToEq`: Lemma 11 (`main.tex:858-868`).
* `Papers.arxiv_2308_09621.setUniverse_isUnivalent`, `setUniverse_not_isSet`: non-vacuity of
  univalence and failure of UIP in the groupoid model.
* `Papers.arxiv_2308_09621.isMereProp_iff_equiv_unit_or_empty`: characterization of mere
  propositions (`main.tex:899-900`).
-/

public section

namespace Papers.arxiv_2308_09621

open CategoryTheory

universe u v u' v'

/-! ### Part 1: Abstract Reflexive Identity Universes and Theorem 7 (`main.tex:701-723`) -/

/-- A type universe equipped with dependent pair (`Σ`) types and a reflexive identity type
family `Id` with `refl`, without assuming path induction (`main.tex:701-704`). -/
structure ReflexiveTypeUniverse where
  /-- Universe of type codes. -/
  Obj : Type (u + 1)
  /-- Decoding of each code to its carrier type. -/
  El : Obj → Type u
  /-- Dependent pair (`Σ`) type former. -/
  sigma : (A : Obj) → (El A → Obj) → Obj
  /-- Equivalence identifying `El (sigma A B)` with dependent pairs `(x, y)`. -/
  sigmaEquiv : ∀ (A : Obj) (B : El A → Obj), El (sigma A B) ≃ Σ x : El A, El (B x)
  /-- Reflexive identity type family `x =_A y`. -/
  Id : (A : Obj) → El A → El A → Obj
  /-- Reflexivity constructor `refl_x : x =_A x`. -/
  refl : ∀ (A : Obj) (x : El A), El (Id A x x)

/-- The based path space `E_a := Σ_{x : A} (a =_A x)` in a `ReflexiveTypeUniverse`
(`main.tex:572, 650, 710`). -/
@[expose]
def basedPathObj (U : ReflexiveTypeUniverse.{u}) (A : U.Obj) (a : U.El A) : U.Obj :=
  U.sigma A (fun x ↦ U.Id A a x)

/-- The base point `(a, refl_a)` in `E_a` (`main.tex:573, 651`). -/
@[expose]
def basedPathOrigin (U : ReflexiveTypeUniverse.{u}) (A : U.Obj) (a : U.El A) :
    U.El (basedPathObj U A a) :=
  (U.sigmaEquiv A (fun x ↦ U.Id A a x)).symm ⟨a, U.refl A a⟩

/-- Based path induction (elimination rule) in a `ReflexiveTypeUniverse`
(`main.tex:575-577, 701-723`). -/
def HasBasedPathInd (U : ReflexiveTypeUniverse.{u}) : Prop :=
  Nonempty (∀ (A : U.Obj) (a : U.El A) (C : U.El (basedPathObj U A a) → U.Obj),
    U.El (C (basedPathOrigin U A a)) → ∀ z : U.El (basedPathObj U A a), U.El (C z))

/-- Indiscernibility of identicals (existence of transports `p_* : P x → P y`) in a
`ReflexiveTypeUniverse` (`main.tex:683-687, 702-703`). -/
def HasTransport (U : ReflexiveTypeUniverse.{u}) : Prop :=
  Nonempty (∀ (A : U.Obj) (P : U.El A → U.Obj) {x y : U.El A},
    U.El (U.Id A x y) → U.El (P x) → U.El (P y))

/-- Uniqueness principle for identity types (contractibility of based path spaces `E_a`) in a
`ReflexiveTypeUniverse` (`main.tex:649-652, 703`). -/
def HasIdUniq (U : ReflexiveTypeUniverse.{u}) : Prop :=
  Nonempty (∀ (A : U.Obj) (a : U.El A) (z : U.El (basedPathObj U A a)),
    U.El (U.Id (basedPathObj U A a) z (basedPathOrigin U A a)))

/-- Symmetry of identity derived solely from a transport operator. -/
def transportSymm {U : ReflexiveTypeUniverse.{u}}
    (tr : ∀ (A : U.Obj) (P : U.El A → U.Obj) {x y : U.El A},
      U.El (U.Id A x y) → U.El (P x) → U.El (P y))
    (A : U.Obj) {x y : U.El A} (p : U.El (U.Id A x y)) : U.El (U.Id A y x) :=
  tr A (fun w ↦ U.Id A w x) p (U.refl A x)

/-- Transitivity of identity derived solely from a transport operator. -/
def transportTrans {U : ReflexiveTypeUniverse.{u}}
    (tr : ∀ (A : U.Obj) (P : U.El A → U.Obj) {x y : U.El A},
      U.El (U.Id A x y) → U.El (P x) → U.El (P y))
    (A : U.Obj) {x y z : U.El A} (p : U.El (U.Id A x y)) (q : U.El (U.Id A y z)) :
    U.El (U.Id A x z) :=
  tr A (fun w ↦ U.Id A x w) q p

/-- **Theorem 7 (`main.tex:701-723`)**: In MLTT without path induction, based path induction is
equivalent to the existence of transports (indiscernibility of identicals) together with the
uniqueness principle for identity types (contractibility of based path spaces `E_a`). -/
theorem basedPathInd_iff_transport_and_idUniq (U : ReflexiveTypeUniverse.{u}) :
    HasBasedPathInd U ↔ HasTransport U ∧ HasIdUniq U := by
  constructor
  · rintro ⟨J⟩
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · intro A P x y p px
      let C : U.El (basedPathObj U A x) → U.Obj :=
        fun z ↦ P ((U.sigmaEquiv A (fun w ↦ U.Id A x w) z).1)
      have hbase : U.El (C (basedPathOrigin U A x)) := by
        simpa only [C, basedPathOrigin, Equiv.apply_symm_apply] using px
      have hz := J A x C hbase ((U.sigmaEquiv A (fun w ↦ U.Id A x w)).symm ⟨y, p⟩)
      simpa only [C, Equiv.apply_symm_apply] using hz
    · intro A a z
      let C : U.El (basedPathObj U A a) → U.Obj :=
        fun w ↦ U.Id (basedPathObj U A a) w (basedPathOrigin U A a)
      exact J A a C (U.refl (basedPathObj U A a) (basedPathOrigin U A a)) z
  · rintro ⟨⟨tr⟩, ⟨uniq⟩⟩
    refine ⟨fun A a C c z ↦ ?_⟩
    have hu : U.El (U.Id (basedPathObj U A a) z (basedPathOrigin U A a)) := uniq A a z
    have hq : U.El (U.Id (basedPathObj U A a) (basedPathOrigin U A a) z) :=
      transportSymm tr (basedPathObj U A a) hu
    exact tr (basedPathObj U A a) C hq c

/-- Computational refinement of Theorem 7: if a transport operator and a based-path contraction
satisfy their computation equations at `refl`, then the induced based path inductor computes
strictly to the base case on `(a, refl_a)`. -/
theorem basedPathInd_comp_of_transport_and_uniq (U : ReflexiveTypeUniverse.{u})
    (tr : ∀ (A : U.Obj) (P : U.El A → U.Obj) {x y : U.El A},
      U.El (U.Id A x y) → U.El (P x) → U.El (P y))
    (tr_refl : ∀ (A : U.Obj) (P : U.El A → U.Obj) (x : U.El A) (px : U.El (P x)),
      tr A P (U.refl A x) px = px)
    (uniq : ∀ (A : U.Obj) (a : U.El A) (z : U.El (basedPathObj U A a)),
      U.El (U.Id (basedPathObj U A a) z (basedPathOrigin U A a)))
    (uniq_refl : ∀ (A : U.Obj) (a : U.El A),
      uniq A a (basedPathOrigin U A a) = U.refl (basedPathObj U A a) (basedPathOrigin U A a)) :
    ∀ (A : U.Obj) (a : U.El A) (C : U.El (basedPathObj U A a) → U.Obj)
      (c : U.El (C (basedPathOrigin U A a))),
      tr (basedPathObj U A a) C
        (transportSymm tr (basedPathObj U A a) (uniq A a (basedPathOrigin U A a))) c = c := by
  intro A a C c
  unfold transportSymm
  rw [uniq_refl, tr_refl, tr_refl]

/-- Standard intensional `Type u` witness showing `HasBasedPathInd` is inhabited. -/
def typeReflexiveUniverse : ReflexiveTypeUniverse.{u} where
  Obj := Type u
  El X := X
  sigma A B := Σ x : A, B x
  sigmaEquiv _ _ := Equiv.refl _
  Id _ x y := ULift.{u} (PLift (x = y))
  refl _ _ := ⟨⟨rfl⟩⟩

/-- `typeReflexiveUniverse` satisfies based path induction (hence both transports and
based-path contractibility). -/
theorem typeReflexiveUniverse_hasBasedPathInd :
    HasBasedPathInd typeReflexiveUniverse.{u} := by
  refine ⟨fun _ _ _ c z ↦ ?_⟩
  rcases z with ⟨_, ⟨⟨rfl⟩⟩⟩
  exact c

/-- Sharpness witness 1 for Theorem 7: an indiscrete identity family (`Id _ _ _ := PUnit`)
satisfies `HasIdUniq` but fails `HasTransport` and `HasBasedPathInd`. -/
theorem exists_idUniq_without_transport :
    ∃ U : ReflexiveTypeUniverse.{0}, HasIdUniq U ∧ ¬ HasTransport U ∧ ¬ HasBasedPathInd U := by
  let U : ReflexiveTypeUniverse.{0} :=
    { Obj := Type 0
      El := id
      sigma := fun A B ↦ Σ x : A, B x
      sigmaEquiv := fun _ _ ↦ Equiv.refl _
      Id := fun _ _ _ ↦ PUnit
      refl := fun _ _ ↦ PUnit.unit }
  have hNotTr : ¬ HasTransport U := by
    rintro ⟨tr⟩
    let P : Bool → Type 0 := fun b ↦ if b then PUnit else PEmpty
    exact PEmpty.elim (tr Bool P (x := true) (y := false) PUnit.unit PUnit.unit)
  refine ⟨U, ⟨fun _ _ _ ↦ PUnit.unit⟩, hNotTr, fun hJ ↦
    hNotTr ((basedPathInd_iff_transport_and_idUniq U).mp hJ).1⟩

/-- Sharpness witness 2 for Theorem 7: a doubled-loop identity family
(`Id x y := if x = y then Bool else PEmpty`) satisfies `HasTransport` but fails `HasIdUniq`
and `HasBasedPathInd`. -/
theorem exists_transport_without_idUniq :
    ∃ U : ReflexiveTypeUniverse.{0}, HasTransport U ∧ ¬ HasIdUniq U ∧ ¬ HasBasedPathInd U := by
  classical
  let U : ReflexiveTypeUniverse.{0} :=
    { Obj := Type 0
      El := id
      sigma := fun A B ↦ Σ x : A, B x
      sigmaEquiv := fun _ _ ↦ Equiv.refl _
      Id := fun _ x y ↦ if x = y then Bool else PEmpty
      refl := fun _ x ↦ by simp only [↓reduceIte]; exact true }
  have hTr : HasTransport U := by
    refine ⟨fun A P x y p px ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact px
    · simp only [U, hxy, ↓reduceIte] at p
      exact PEmpty.elim p
  have hNotUniq : ¬ HasIdUniq U := by
    rintro ⟨uniq⟩
    let z : U.El (basedPathObj U PUnit PUnit.unit) :=
      ⟨PUnit.unit, by simp only [U, ↓reduceIte]; exact false⟩
    have hu := uniq PUnit PUnit.unit z
    have hne : z ≠ basedPathOrigin U PUnit PUnit.unit := by
      intro hEq
      have h2 : HEq (by simp only [U, ↓reduceIte]; exact false : U.Id PUnit PUnit.unit PUnit.unit)
          (by simp only [U, ↓reduceIte]; exact true : U.Id PUnit PUnit.unit PUnit.unit) :=
        (Sigma.mk.inj_iff.mp hEq).2
      have hbf : false = true := eq_of_heq (by
        have hL : HEq (by simp only [U, ↓reduceIte]; exact false : U.Id PUnit PUnit.unit PUnit.unit)
            false := by simp only [eq_mpr_eq_cast, cast_heq]
        have hR : HEq (by simp only [U, ↓reduceIte]; exact true : U.Id PUnit PUnit.unit PUnit.unit)
            true := by simp only [eq_mpr_eq_cast, cast_heq]
        exact hL.symm.trans (h2.trans hR))
      exact Bool.noConfusion hbf
    simp only [U, hne, ↓reduceIte] at hu
    exact PEmpty.elim hu
  exact ⟨U, hTr, hNotUniq, fun hJ ↦
    hNotUniq ((basedPathInd_iff_transport_and_idUniq U).mp hJ).2⟩

/-! ### Part 2: Hofmann–Streicher Groupoid Semantics of MLTT (`Grpd`) -/

private lemma discrete_hom_eq {X : Type u} {x y : Discrete X} (f g : x ⟶ y) : f = g := by
  cases f; cases g; rfl

private lemma discrete_hom_heq {X : Type u} {x₁ x₂ y : Discrete X}
    (hx : x₁ = x₂) (f : x₁ ⟶ y) (g : x₂ ⟶ y) : HEq f g := by
  subst hx
  exact heq_of_eq (discrete_hom_eq f g)

/-- The identity type `x =_A y` of a groupoid `A` is the discrete groupoid on morphisms
`x ⟶ y` (`main.tex:540-546`). -/
@[expose]
def idGrpd (A : Grpd.{v, u}) (x y : A) : Grpd.{v, v} :=
  Grpd.of (Discrete (x ⟶ y))

/-- Helper: transport of an object along `P.map (𝟙 x)` is the identity. -/
theorem grpd_map_id_obj {A : Grpd.{v, u}} (P : A ⥤ Grpd.{v', u'}) (x : A) (b : P.obj x) :
    (P.map (𝟙 x)).obj b = b := by
  rw [P.map_id, Grpd.id_eq_id]
  rfl

/-- Helper: transport of an object along `P.map (p ≫ q)` factors through `P.map p` then
`P.map q`. -/
theorem grpd_map_comp_obj {A : Grpd.{v, u}} (P : A ⥤ Grpd.{v', u'}) {x y z : A}
    (p : x ⟶ y) (q : y ⟶ z) (b : P.obj x) :
    (P.map (p ≫ q)).obj b = (P.map q).obj ((P.map p).obj b) := by
  rw [P.map_comp, Grpd.comp_eq_comp]
  rfl

/-- Helper: transport along `p` followed by `p⁻¹` is the identity on objects. -/
private theorem grpd_map_inv_comp_obj {A : Grpd.{v, u}} (P : A ⥤ Grpd.{v', u'}) {x y : A}
    (p : x ⟶ y) (b : P.obj x) :
    (P.map (Groupoid.inv p)).obj ((P.map p).obj b) = b := by
  rw [← grpd_map_comp_obj P p (Groupoid.inv p) b, Groupoid.comp_inv, grpd_map_id_obj]

/-- Dependent function (section) `f : Π_{x : A} P(x)` in the groupoid model: an assignment
`obj x : P.obj x` together with functorial transport morphisms
`map p : (P.map p).obj (obj x) ⟶ obj y`. -/
@[ext]
structure DepSection (A : Grpd.{v, u}) (P : A ⥤ Grpd.{v', u'}) where
  /-- Value on each object `x : A`. -/
  obj : ∀ x : A, P.obj x
  /-- Action on each morphism `p : x ⟶ y`. -/
  map : ∀ {x y : A} (p : x ⟶ y), (P.map p).obj (obj x) ⟶ obj y
  /-- Preservation of identities. -/
  map_id : ∀ x : A, map (𝟙 x) = eqToHom (grpd_map_id_obj P x (obj x))
  /-- Preservation of composition. -/
  map_comp : ∀ {x y z : A} (p : x ⟶ y) (q : y ⟶ z),
    map (p ≫ q) = eqToHom (grpd_map_comp_obj P p q (obj x)) ≫ (P.map q).map (map p) ≫ map q

/-- Homotopy `f ~ g` between dependent sections `f, g : Π_{x : A} P(x)` in the groupoid model
(Definition 8, `main.tex:829-833`). -/
@[ext]
structure DepHomotopy {A : Grpd.{v, u}} {P : A ⥤ Grpd.{v', u'}} (f g : DepSection A P) where
  /-- Pointwise path `f(x) =_{P(x)} g(x)`. -/
  app : ∀ x : A, f.obj x ⟶ g.obj x
  /-- Naturality with respect to paths in `A`. -/
  naturality : ∀ {x y : A} (p : x ⟶ y),
    (P.map p).map (app x) ≫ g.map p = f.map p ≫ app y

/-- Groupoid structure on dependent functions `DepSection A P` (`Π_{x : A} P(x)`). -/
instance instGroupoidDepSection {A : Grpd.{v, u}} {P : A ⥤ Grpd.{v', u'}} :
    Groupoid.{max u v'} (DepSection A P) where
  Hom f g := DepHomotopy f g
  id f :=
    { app := fun x ↦ 𝟙 (f.obj x)
      naturality := fun p ↦ by
        rw [(P.map p).map_id, Category.id_comp, Category.comp_id] }
  comp α β :=
    { app := fun x ↦ α.app x ≫ β.app x
      naturality := fun p ↦ by
        rw [(P.map p).map_comp, Category.assoc, β.naturality p, ← Category.assoc,
          α.naturality p, Category.assoc] }
  inv {f g} α :=
    { app := fun x ↦ Groupoid.inv (α.app x)
      naturality := fun {x y} p ↦ by
        have hnat := α.naturality p
        have h1 : (P.map p).map (Groupoid.inv (α.app x)) ≫ (P.map p).map (α.app x) =
            𝟙 ((P.map p).obj (g.obj x)) := by
          rw [← (P.map p).map_comp, Groupoid.inv_comp, (P.map p).map_id]
        calc (P.map p).map (Groupoid.inv (α.app x)) ≫ f.map p
            = (P.map p).map (Groupoid.inv (α.app x)) ≫ f.map p ≫
                (α.app y ≫ Groupoid.inv (α.app y)) := by
                rw [Groupoid.comp_inv, Category.comp_id]
          _ = (P.map p).map (Groupoid.inv (α.app x)) ≫
                (f.map p ≫ α.app y) ≫ Groupoid.inv (α.app y) := by
                rw [Category.assoc]
          _ = (P.map p).map (Groupoid.inv (α.app x)) ≫
                ((P.map p).map (α.app x) ≫ g.map p) ≫ Groupoid.inv (α.app y) := by
                rw [← hnat]
          _ = ((P.map p).map (Groupoid.inv (α.app x)) ≫ (P.map p).map (α.app x)) ≫
                g.map p ≫ Groupoid.inv (α.app y) := by
                simp only [Category.assoc]
          _ = g.map p ≫ Groupoid.inv (α.app y) := by
                rw [h1, Category.id_comp] }
  id_comp α := by ext x; exact Category.id_comp (α.app x)
  comp_id α := by ext x; exact Category.comp_id (α.app x)
  assoc α β γ := by ext x; exact Category.assoc (α.app x) (β.app x) (γ.app x)
  inv_comp α := by ext x; exact Groupoid.inv_comp (α.app x)
  comp_inv α := by ext x; exact Groupoid.comp_inv (α.app x)

/-- Dependent function groupoid `Π_{x : A} P(x)`. -/
@[expose]
def piGrpd (A : Grpd.{v, u}) (P : A ⥤ Grpd.{v', u'}) : Grpd.{max u v', max u v u' v'} :=
  Grpd.of (DepSection A P)

/-- Objects of the Grothendieck (dependent pair) groupoid `Σ_{x : A} P(x)`. -/
@[ext]
structure GrothendieckObj (A : Grpd.{v, u}) (P : A ⥤ Grpd.{v', u'}) where
  /-- First projection `x : A`. -/
  fst : A
  /-- Second projection `y : P(x)`. -/
  snd : P.obj fst

/-- Morphisms in the Grothendieck groupoid `Σ_{x : A} P(x)`. -/
@[ext]
structure GrothendieckHom {A : Grpd.{v, u}} {P : A ⥤ Grpd.{v', u'}}
    (z₁ z₂ : GrothendieckObj A P) where
  /-- Base path `p : z₁.fst ⟶ z₂.fst`. -/
  base : z₁.fst ⟶ z₂.fst
  /-- Fiber path `(P.map p).obj z₁.snd ⟶ z₂.snd`. -/
  fiber : (P.map base).obj z₁.snd ⟶ z₂.snd

private lemma eqToHom_comp_heq {C : Type u'} [Category.{v'} C] {a b c d : C}
    (hab : a = b) (hbc : b = c) (f : c ⟶ d) :
    HEq ((eqToHom hab ≫ eqToHom hbc) ≫ f) f := by
  subst hab; subst hbc
  simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma eqToHom_comp_heq_eqToHom_comp {C : Type u'} [Category.{v'} C] {a b c d : C}
    (hab : a = b) (hac : a = c) (hbc : b = c) (f : c ⟶ d) :
    HEq (eqToHom hac ≫ f) (eqToHom hbc ≫ f) := by
  subst hab; rfl

private lemma eqToHom_heq_eqToHom {C : Type u'} [Category.{v'} C] {a b c : C}
    (hab : a = b) (hac : a = c) (hbc : b = c) :
    HEq (eqToHom hac) (eqToHom hbc) := by
  subst hab; rfl

private lemma functor_eq_map_eqToHom {C D : Type u'} [Category.{v'} C] [Category.{v'} D]
    {F G : C ⥤ D} (hFG : F = G) {a b : C} (f : a ⟶ b) :
    F.map f = eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj a) hFG) ≫ G.map f ≫
      eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj b) hFG.symm) := by
  subst hFG
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma functor_map_eqToHom_eq {C D : Type u'} [Category.{v'} C] [Category.{v'} D]
    (F : C ⥤ D) {a b : C} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h
  exact F.map_id a

/-- Groupoid structure on `GrothendieckObj A P` (`Σ_{x : A} P(x)`). -/
instance instGroupoidGrothendieckObj {A : Grpd.{v, u}} {P : A ⥤ Grpd.{v', u'}} :
    Groupoid.{max v v'} (GrothendieckObj A P) where
  Hom z₁ z₂ := GrothendieckHom z₁ z₂
  id z :=
    { base := 𝟙 z.fst
      fiber := eqToHom (grpd_map_id_obj P z.fst z.snd) }
  comp f g :=
    { base := f.base ≫ g.base
      fiber := eqToHom (grpd_map_comp_obj P f.base g.base _) ≫
        (P.map g.base).map f.fiber ≫ g.fiber }
  inv f :=
    { base := Groupoid.inv f.base
      fiber := (P.map (Groupoid.inv f.base)).map (Groupoid.inv f.fiber) ≫
        eqToHom ((grpd_map_comp_obj P f.base (Groupoid.inv f.base) _).symm.trans
          (by rw [Groupoid.comp_inv, grpd_map_id_obj])) }
  id_comp {z₁ z₂} f := by
    refine GrothendieckHom.ext (Category.id_comp f.base) ?_
    change HEq (eqToHom (grpd_map_comp_obj P (𝟙 z₁.fst) f.base z₁.snd) ≫
      (P.map f.base).map (eqToHom (grpd_map_id_obj P z₁.fst z₁.snd)) ≫ f.fiber) f.fiber
    rw [functor_map_eqToHom_eq (P.map f.base), ← Category.assoc]
    exact eqToHom_comp_heq _ _ f.fiber
  comp_id {z₁ z₂} f := by
    refine GrothendieckHom.ext (Category.comp_id f.base) ?_
    change HEq (eqToHom (grpd_map_comp_obj P f.base (𝟙 z₂.fst) z₁.snd) ≫
      (P.map (𝟙 z₂.fst)).map f.fiber ≫ eqToHom (grpd_map_id_obj P z₂.fst z₂.snd)) f.fiber
    have hid : P.map (𝟙 z₂.fst) = 𝟭 (P.obj z₂.fst) := by rw [P.map_id, Grpd.id_eq_id]
    rw [functor_eq_map_eqToHom hid f.fiber]
    simp only [Functor.id_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc]
    exact eqToHom_comp_heq _ _ f.fiber
  assoc {z₁ z₂ z₃ z₄} f g h := by
    refine GrothendieckHom.ext (Category.assoc f.base g.base h.base) ?_
    change HEq
      (eqToHom (grpd_map_comp_obj P (f.base ≫ g.base) h.base z₁.snd) ≫
        (P.map h.base).map (eqToHom (grpd_map_comp_obj P f.base g.base z₁.snd) ≫
          (P.map g.base).map f.fiber ≫ g.fiber) ≫ h.fiber)
      (eqToHom (grpd_map_comp_obj P f.base (g.base ≫ h.base) z₁.snd) ≫
        (P.map (g.base ≫ h.base)).map f.fiber ≫
        eqToHom (grpd_map_comp_obj P g.base h.base z₂.snd) ≫
        (P.map h.base).map g.fiber ≫ h.fiber)
    have hmc : P.map (g.base ≫ h.base) = P.map g.base ⋙ P.map h.base := by
      rw [P.map_comp, Grpd.comp_eq_comp]
    rw [(P.map h.base).map_comp, (P.map h.base).map_comp, functor_map_eqToHom_eq,
      functor_eq_map_eqToHom hmc f.fiber]
    simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    have hdom : (P.map ((f.base ≫ g.base) ≫ h.base)).obj z₁.snd =
        (P.map (f.base ≫ g.base ≫ h.base)).obj z₁.snd :=
      congrArg (fun p ↦ (P.map p).obj z₁.snd) (Category.assoc f.base g.base h.base)
    exact eqToHom_comp_heq_eqToHom_comp hdom _ _ _
  inv_comp {z₁ z₂} f := by
    refine GrothendieckHom.ext (Groupoid.inv_comp f.base) ?_
    change HEq
      (eqToHom (grpd_map_comp_obj P (Groupoid.inv f.base) f.base z₂.snd) ≫
        (P.map f.base).map ((P.map (Groupoid.inv f.base)).map (Groupoid.inv f.fiber) ≫
          eqToHom (grpd_map_inv_comp_obj P f.base z₁.snd)) ≫ f.fiber)
      (eqToHom (grpd_map_id_obj P z₂.fst z₂.snd))
    have hinv_id : P.map (Groupoid.inv f.base) ⋙ P.map f.base = 𝟭 (P.obj z₂.fst) := by
      rw [← Grpd.comp_eq_comp, ← P.map_comp, Groupoid.inv_comp, P.map_id, Grpd.id_eq_id]
    rw [(P.map f.base).map_comp, functor_map_eqToHom_eq]
    have hcomp_map : (P.map f.base).map ((P.map (Groupoid.inv f.base)).map (Groupoid.inv f.fiber)) =
        (P.map (Groupoid.inv f.base) ⋙ P.map f.base).map (Groupoid.inv f.fiber) := rfl
    rw [hcomp_map, functor_eq_map_eqToHom hinv_id (Groupoid.inv f.fiber)]
    simp only [Functor.id_map, Category.assoc, eqToHom_refl,
      Groupoid.inv_comp, Category.comp_id, eqToHom_trans]
    have hdom : (P.map (Groupoid.inv f.base ≫ f.base)).obj z₂.snd =
        (P.map (𝟙 z₂.fst)).obj z₂.snd :=
      congrArg (fun p ↦ (P.map p).obj z₂.snd) (Groupoid.inv_comp f.base)
    exact eqToHom_heq_eqToHom hdom _ _
  comp_inv {z₁ z₂} f := by
    refine GrothendieckHom.ext (Groupoid.comp_inv f.base) ?_
    change HEq
      (eqToHom (grpd_map_comp_obj P f.base (Groupoid.inv f.base) z₁.snd) ≫
        (P.map (Groupoid.inv f.base)).map f.fiber ≫
        (P.map (Groupoid.inv f.base)).map (Groupoid.inv f.fiber) ≫
        eqToHom (grpd_map_inv_comp_obj P f.base z₁.snd))
      (eqToHom (grpd_map_id_obj P z₁.fst z₁.snd))
    have hmid : (P.map (Groupoid.inv f.base)).map f.fiber ≫
        (P.map (Groupoid.inv f.base)).map (Groupoid.inv f.fiber) =
        𝟙 ((P.map (Groupoid.inv f.base)).obj ((P.map f.base).obj z₁.snd)) := by
      rw [← (P.map (Groupoid.inv f.base)).map_comp, Groupoid.comp_inv,
        (P.map (Groupoid.inv f.base)).map_id]
    rw [← Category.assoc ((P.map (Groupoid.inv f.base)).map f.fiber), hmid, Category.id_comp,
      eqToHom_trans]
    have hdom : (P.map (f.base ≫ Groupoid.inv f.base)).obj z₁.snd =
        (P.map (𝟙 z₁.fst)).obj z₁.snd :=
      congrArg (fun p ↦ (P.map p).obj z₁.snd) (Groupoid.comp_inv f.base)
    exact eqToHom_heq_eqToHom hdom _ _

/-- Dependent pair (`Σ`) groupoid `Σ_{x : A} P(x)`. -/
@[expose]
def sigmaGrpd (A : Grpd.{v, u}) (P : A ⥤ Grpd.{v', u'}) : Grpd.{max v v', max u u'} :=
  Grpd.of (GrothendieckObj A P)

/-- Wrapper for the coproduct groupoid `A + B`. -/
structure SumObj (A : Grpd.{v, u}) (B : Grpd.{v', u'}) : Type max u u' where
  /-- Underlying disjoint-union element. -/
  val : A ⊕ B

/-- Morphisms in the coproduct groupoid `A + B`. -/
@[expose]
def SumHom {A : Grpd.{v, u}} {B : Grpd.{v', u'}} (x y : SumObj A B) : Type max v v' :=
  match x.val, y.val with
  | .inl a₁, .inl a₂ => ULift.{v'} (a₁ ⟶ a₂)
  | .inr b₁, .inr b₂ => ULift.{v} (b₁ ⟶ b₂)
  | .inl _, .inr _ => PEmpty
  | .inr _, .inl _ => PEmpty

/-- Groupoid structure on the coproduct `A + B`. -/
instance instGroupoidSumObj {A : Grpd.{v, u}} {B : Grpd.{v', u'}} :
    Groupoid.{max v v'} (SumObj A B) where
  Hom := SumHom
  id x := match x with
    | ⟨.inl a⟩ => ULift.up (𝟙 a)
    | ⟨.inr b⟩ => ULift.up (𝟙 b)
  comp {x y z} f g := match x, y, z, f, g with
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inl _⟩, ⟨p⟩, ⟨q⟩ => ⟨p ≫ q⟩
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inr _⟩, ⟨p⟩, ⟨q⟩ => ⟨p ≫ q⟩
  inv {x y} f := match x, y, f with
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨p⟩ => ⟨Groupoid.inv p⟩
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨p⟩ => ⟨Groupoid.inv p⟩
  id_comp {x y} f := match x, y, f with
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨p⟩ => congrArg ULift.up (Category.id_comp p)
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨p⟩ => congrArg ULift.up (Category.id_comp p)
  comp_id {x y} f := match x, y, f with
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨p⟩ => congrArg ULift.up (Category.comp_id p)
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨p⟩ => congrArg ULift.up (Category.comp_id p)
  assoc {w x y z} f g h := match w, x, y, z, f, g, h with
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inl _⟩, ⟨p⟩, ⟨q⟩, ⟨r⟩ =>
        congrArg ULift.up (Category.assoc p q r)
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inr _⟩, ⟨p⟩, ⟨q⟩, ⟨r⟩ =>
        congrArg ULift.up (Category.assoc p q r)
  inv_comp {x y} f := match x, y, f with
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨p⟩ => congrArg ULift.up (Groupoid.inv_comp p)
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨p⟩ => congrArg ULift.up (Groupoid.inv_comp p)
  comp_inv {x y} f := match x, y, f with
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨p⟩ => congrArg ULift.up (Groupoid.comp_inv p)
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨p⟩ => congrArg ULift.up (Groupoid.comp_inv p)

/-- Coproduct groupoid `A + B`. -/
@[expose]
def sumGrpd (A : Grpd.{v, u}) (B : Grpd.{v', u'}) : Grpd.{max v v', max u u'} :=
  Grpd.of (SumObj A B)

/-- Left injection functor `inl : A ⥤ A + B`. -/
@[expose]
def sumInl (A : Grpd.{v, u}) (B : Grpd.{v', u'}) : A ⥤ sumGrpd A B where
  obj a := ⟨.inl a⟩
  map p := ULift.up p
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Right injection functor `inr : B ⥤ A + B`. -/
@[expose]
def sumInr (A : Grpd.{v, u}) (B : Grpd.{v', u'}) : B ⥤ sumGrpd A B where
  obj b := ⟨.inr b⟩
  map q := ULift.up q
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma discrete_functor_ext {X : Type u} {Y : Type v}
    (F G : Discrete X ⥤ Discrete Y) (hobj : ∀ x : Discrete X, F.obj x = G.obj x) :
    F = G :=
  CategoryTheory.Functor.ext hobj fun _ _ _ ↦ discrete_hom_eq _ _

/-- The functor `x ↦ (a =_A x)` from `A` into `Grpd`. -/
@[expose]
def idFromFunctor (A : Grpd.{v, u}) (a : A) : A ⥤ Grpd.{v, v} where
  obj x := idGrpd A a x
  map p := Discrete.functor fun q ↦ Discrete.mk (q ≫ p)
  map_id _ := by
    change Discrete.functor (fun q ↦ Discrete.mk (q ≫ 𝟙 _)) = 𝟭 (Discrete _)
    refine discrete_functor_ext _ _ fun q ↦ ?_
    cases q with | mk q => simp only [Discrete.functor_obj_eq_as, Functor.id_obj, Category.comp_id]
  map_comp p q := by
    change Discrete.functor (fun r ↦ Discrete.mk (r ≫ p ≫ q)) =
      Discrete.functor (fun r ↦ Discrete.mk (r ≫ p)) ⋙
      Discrete.functor (fun r ↦ Discrete.mk (r ≫ q))
    refine discrete_functor_ext _ _ fun r ↦ ?_
    cases r with | mk r => simp only [Discrete.functor_obj_eq_as, Functor.comp_obj, Category.assoc]

/-- The based path space groupoid `E_a := Σ_{x : A} (a =_A x)` (`main.tex:572, 650`). -/
@[expose]
def basedPathGrpd (A : Grpd.{v, u}) (a : A) : Grpd.{v, max u v} :=
  sigmaGrpd A (idFromFunctor A a)

private lemma basedPath_step_comp {A : Grpd.{v, u}} (a : A) {z₁ z₂ : basedPathGrpd A a}
    (f : z₁ ⟶ z₂) :
    (⟨z₁.snd.as, Discrete.eqToHom (Category.id_comp z₁.snd.as)⟩ :
      (⟨a, Discrete.mk (𝟙 a)⟩ : basedPathGrpd A a) ⟶ z₁) ≫ f =
    (⟨z₂.snd.as, Discrete.eqToHom (Category.id_comp z₂.snd.as)⟩ :
      (⟨a, Discrete.mk (𝟙 a)⟩ : basedPathGrpd A a) ⟶ z₂) := by
  have hbase : z₁.snd.as ≫ f.base = z₂.snd.as := Discrete.eq_of_hom f.fiber
  refine GrothendieckHom.ext hbase ?_
  have hdom : ((idFromFunctor A a).map (z₁.snd.as ≫ f.base)).obj (Discrete.mk (𝟙 a)) =
      ((idFromFunctor A a).map z₂.snd.as).obj (Discrete.mk (𝟙 a)) :=
    congrArg (fun p ↦ ((idFromFunctor A a).map p).obj (Discrete.mk (𝟙 a))) hbase
  exact discrete_hom_heq hdom _ _

/-- Based path induction in the groupoid model (`main.tex:575-588`), yielding a dependent section
over `E_a` from a value at `(a, refl_a)`. -/
def basedPathIndGrpd {A : Grpd.{v, u}} (a : A) (C : basedPathGrpd A a ⥤ Grpd.{v', u'})
    (c : C.obj ⟨a, Discrete.mk (𝟙 a)⟩) :
    DepSection (basedPathGrpd A a) C where
  obj z :=
    let step : (⟨a, Discrete.mk (𝟙 a)⟩ : basedPathGrpd A a) ⟶ z :=
      ⟨z.snd.as, Discrete.eqToHom (Category.id_comp z.snd.as)⟩
    (C.map step).obj c
  map {z₁ z₂} f :=
    eqToHom (by
      let step₁ : (⟨a, Discrete.mk (𝟙 a)⟩ : basedPathGrpd A a) ⟶ z₁ :=
        ⟨z₁.snd.as, Discrete.eqToHom (Category.id_comp z₁.snd.as)⟩
      let step₂ : (⟨a, Discrete.mk (𝟙 a)⟩ : basedPathGrpd A a) ⟶ z₂ :=
        ⟨z₂.snd.as, Discrete.eqToHom (Category.id_comp z₂.snd.as)⟩
      have h := (grpd_map_comp_obj C step₁ f c).symm
      rw [basedPath_step_comp a f] at h
      exact h)
  map_id _ := rfl
  map_comp _ _ := by
    rw [functor_map_eqToHom_eq, eqToHom_trans, eqToHom_trans]

/-- Computation rule for `basedPathIndGrpd` at `(a, refl_a)` (`main.tex:587`). -/
theorem basedPathIndGrpd_refl {A : Grpd.{v, u}} (a : A)
    (C : basedPathGrpd A a ⥤ Grpd.{v', u'}) (c : C.obj ⟨a, Discrete.mk (𝟙 a)⟩) :
    (basedPathIndGrpd a C c).obj ⟨a, Discrete.mk (𝟙 a)⟩ = c := by
  let z₀ : basedPathGrpd A a := ⟨a, Discrete.mk (𝟙 a)⟩
  let step₀ : z₀ ⟶ z₀ := ⟨𝟙 a, Discrete.eqToHom (Category.id_comp (𝟙 a))⟩
  have hid : step₀ = 𝟙 z₀ := by
    refine GrothendieckHom.ext rfl ?_
    exact discrete_hom_heq rfl _ _
  change (C.map step₀).obj c = c
  rw [hid]
  exact grpd_map_id_obj C z₀ c

/-- Symmetry of propositional equality (`idGrpd`) constructed via based path induction
(`main.tex:600-603`). -/
def idSymmGrpd {A : Grpd.{v, u}} {x y : A} (p : idGrpd A x y) : idGrpd A y x :=
  let C : basedPathGrpd A x ⥤ Grpd.{v, v} :=
    { obj := fun w ↦ idGrpd A w.fst x
      map := fun f ↦ Discrete.functor fun q ↦ Discrete.mk (Groupoid.inv f.base ≫ q)
      map_id := fun w ↦ by
        change Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv (𝟙 w.fst) ≫ q)) = 𝟭 (Discrete _)
        refine discrete_functor_ext _ _ fun q ↦ ?_
        cases q with | mk q =>
          have hinv : Groupoid.inv (𝟙 w.fst) = 𝟙 w.fst := by rw [Groupoid.inv_eq_inv, IsIso.inv_id]
          change Discrete.mk (Groupoid.inv (𝟙 w.fst) ≫ q) = Discrete.mk q
          rw [hinv, Category.id_comp]
      map_comp := fun f g ↦ by
        change Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv (f.base ≫ g.base) ≫ q)) =
          Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv f.base ≫ q)) ⋙
          Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv g.base ≫ q))
        refine discrete_functor_ext _ _ fun q ↦ ?_
        cases q with | mk q =>
          have hinv : Groupoid.inv (f.base ≫ g.base) =
              Groupoid.inv g.base ≫ Groupoid.inv f.base := by
            simp only [Groupoid.inv_eq_inv, IsIso.inv_comp]
          change Discrete.mk (Groupoid.inv (f.base ≫ g.base) ≫ q) =
            Discrete.mk (Groupoid.inv g.base ≫ Groupoid.inv f.base ≫ q)
          rw [hinv, Category.assoc] }
  (basedPathIndGrpd x C (Discrete.mk (𝟙 x))).obj ⟨y, p⟩

/-- Transitivity of propositional equality (`idGrpd`) (`main.tex:605-609`). -/
def idTransGrpd {A : Grpd.{v, u}} {x y z : A} (p : idGrpd A x y) (q : idGrpd A y z) :
    idGrpd A x z :=
  Discrete.mk (p.as ≫ q.as)

/-- **Lemma 2 (`main.tex:593-610`)**: Propositional equality (`idGrpd A`) is an equivalence
relation on any groupoid `A` (reflexive, symmetric, and transitive). -/
theorem id_equivalence_grpd (A : Grpd.{v, u}) :
    Equivalence (fun x y : A ↦ Nonempty (idGrpd A x y)) where
  refl x := ⟨Discrete.mk (𝟙 x)⟩
  symm := fun ⟨p⟩ ↦ ⟨idSymmGrpd p⟩
  trans := fun ⟨p⟩ ⟨q⟩ ↦ ⟨idTransGrpd p q⟩

/-- Left summand fiber functor `a ↦ (c =_{A+B} inl a)`. -/
@[expose]
def coprodLeftFiber (A B : Grpd.{v, u}) (c : sumGrpd A B) : A ⥤ Grpd.{v, v} where
  obj a := idGrpd (sumGrpd A B) c ⟨.inl a⟩
  map p := Discrete.functor fun q ↦ Discrete.mk (q ≫ (sumInl A B).map p)
  map_id _ := by
    change Discrete.functor (fun q ↦ Discrete.mk (q ≫ (sumInl A B).map (𝟙 _))) = 𝟭 (Discrete _)
    refine discrete_functor_ext _ _ fun q ↦ ?_
    cases q with | mk q =>
      change Discrete.mk (q ≫ (sumInl A B).map (𝟙 _)) = Discrete.mk q
      rw [(sumInl A B).map_id, Category.comp_id]
  map_comp p q := by
    change Discrete.functor (fun r ↦ Discrete.mk (r ≫ (sumInl A B).map (p ≫ q))) =
      Discrete.functor (fun r ↦ Discrete.mk (r ≫ (sumInl A B).map p)) ⋙
      Discrete.functor (fun r ↦ Discrete.mk (r ≫ (sumInl A B).map q))
    refine discrete_functor_ext _ _ fun r ↦ ?_
    cases r with | mk r =>
      change Discrete.mk (r ≫ (sumInl A B).map (p ≫ q)) =
        Discrete.mk ((r ≫ (sumInl A B).map p) ≫ (sumInl A B).map q)
      rw [(sumInl A B).map_comp, Category.assoc]

/-- Right summand fiber functor `b ↦ (c =_{A+B} inr b)`. -/
@[expose]
def coprodRightFiber (A B : Grpd.{v, u}) (c : sumGrpd A B) : B ⥤ Grpd.{v, v} where
  obj b := idGrpd (sumGrpd A B) c ⟨.inr b⟩
  map p := Discrete.functor fun q ↦ Discrete.mk (q ≫ (sumInr A B).map p)
  map_id _ := by
    change Discrete.functor (fun q ↦ Discrete.mk (q ≫ (sumInr A B).map (𝟙 _))) = 𝟭 (Discrete _)
    refine discrete_functor_ext _ _ fun q ↦ ?_
    cases q with | mk q =>
      change Discrete.mk (q ≫ (sumInr A B).map (𝟙 _)) = Discrete.mk q
      rw [(sumInr A B).map_id, Category.comp_id]
  map_comp p q := by
    change Discrete.functor (fun r ↦ Discrete.mk (r ≫ (sumInr A B).map (p ≫ q))) =
      Discrete.functor (fun r ↦ Discrete.mk (r ≫ (sumInr A B).map p)) ⋙
      Discrete.functor (fun r ↦ Discrete.mk (r ≫ (sumInr A B).map q))
    refine discrete_functor_ext _ _ fun r ↦ ?_
    cases r with | mk r =>
      change Discrete.mk (r ≫ (sumInr A B).map (p ≫ q)) =
        Discrete.mk ((r ≫ (sumInr A B).map p) ≫ (sumInr A B).map q)
      rw [(sumInr A B).map_comp, Category.assoc]

/-- **Lemma 3 (`main.tex:624-638`)**: Uniqueness principle for coproduct types: every element
`c : A + B` admits an element of `(Σ_{a : A} (c =_{A+B} inl a)) + (Σ_{b : B} (c =_{A+B} inr b))`. -/
def coprodUniqObj (A B : Grpd.{v, u}) (c : sumGrpd A B) :
    sumGrpd (sigmaGrpd A (coprodLeftFiber A B c)) (sigmaGrpd B (coprodRightFiber A B c)) :=
  match c with
  | ⟨.inl a⟩ => ⟨.inl ⟨a, Discrete.mk (𝟙 (⟨.inl a⟩ : sumGrpd A B))⟩⟩
  | ⟨.inr b⟩ => ⟨.inr ⟨b, Discrete.mk (𝟙 (⟨.inr b⟩ : sumGrpd A B))⟩⟩

/-- Disjunctive form of Lemma 3 (`main.tex:624-628`): every `c : A + B` equals either `inl a`
or `inr b`. -/
theorem coprodUniq_exists (A B : Grpd.{v, u}) (c : sumGrpd A B) :
    Nonempty (sigmaGrpd A (coprodLeftFiber A B c)) ∨
    Nonempty (sigmaGrpd B (coprodRightFiber A B c)) := by
  rcases c with ⟨c⟩
  cases c with
  | inl a => exact Or.inl ⟨⟨a, Discrete.mk (𝟙 (⟨.inl a⟩ : sumGrpd A B))⟩⟩
  | inr b => exact Or.inr ⟨⟨b, Discrete.mk (𝟙 (⟨.inr b⟩ : sumGrpd A B))⟩⟩

/-- **Lemma 4 (`main.tex:649-657`)**: Uniqueness principle for identity types (contractibility
of the based path space `E_a = Σ_{x : A} (a =_A x)`): every `(x, p) : E_a` is canonically equal
to `(a, refl_a)` in `E_a`. -/
def basedPathUniq (A : Grpd.{v, u}) (a : A) :
    DepSection (basedPathGrpd A a)
      { obj := fun (z : basedPathGrpd A a) ↦ idGrpd (basedPathGrpd A a) z ⟨a, Discrete.mk (𝟙 a)⟩
        map := fun f ↦ Discrete.functor fun q ↦ Discrete.mk (Groupoid.inv f ≫ q)
        map_id := fun (z : basedPathGrpd A a) ↦ by
          change Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv (𝟙 z) ≫ q)) = 𝟭 (Discrete _)
          refine discrete_functor_ext _ _ fun q ↦ ?_
          cases q with | mk q =>
            have hinv : Groupoid.inv (𝟙 z) = 𝟙 z := by rw [Groupoid.inv_eq_inv, IsIso.inv_id]
            exact congrArg Discrete.mk (by
              change Groupoid.inv (𝟙 z) ≫ q = q
              rw [hinv]
              exact Category.id_comp q)
        map_comp := fun f g ↦ by
          change Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv (f ≫ g) ≫ q)) =
            Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv f ≫ q)) ⋙
            Discrete.functor (fun q ↦ Discrete.mk (Groupoid.inv g ≫ q))
          refine discrete_functor_ext _ _ fun q ↦ ?_
          cases q with | mk q =>
            have hinv : Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
              simp only [Groupoid.inv_eq_inv, IsIso.inv_comp]
            exact congrArg Discrete.mk (by
              change Groupoid.inv (f ≫ g) ≫ q = Groupoid.inv g ≫ (Groupoid.inv f ≫ q)
              rw [hinv]
              exact Category.assoc (Groupoid.inv g) (Groupoid.inv f) q) } :=
  basedPathIndGrpd a _ (Discrete.mk (𝟙 (⟨a, Discrete.mk (𝟙 a)⟩ : basedPathGrpd A a)))

/-- **Lemma 5 (`main.tex:665-678`, Functoriality of identity)**: Every function (functor)
`f : A ⥤ B` induces `ap_f : (x =_A y) → (f x =_B f y)` sending `refl_x` to `refl_{f x}`. -/
def apGrpd {A : Grpd.{v, u}} {B : Grpd.{v', u'}} (f : A ⥤ B) {x y : A}
    (p : idGrpd A x y) : idGrpd B (f.obj x) (f.obj y) :=
  let C : basedPathGrpd A x ⥤ Grpd.{v', v'} :=
    { obj := fun z ↦ idGrpd B (f.obj x) (f.obj z.fst)
      map := fun m ↦ Discrete.functor fun q ↦ Discrete.mk (q ≫ f.map m.base)
      map_id := fun _ ↦ by
        change Discrete.functor (fun q ↦ Discrete.mk (q ≫ f.map (𝟙 _))) = 𝟭 (Discrete _)
        refine discrete_functor_ext _ _ fun q ↦ ?_
        cases q with | mk q =>
          change Discrete.mk (q ≫ f.map (𝟙 _)) = Discrete.mk q
          rw [f.map_id, Category.comp_id]
      map_comp := fun m n ↦ by
        change Discrete.functor (fun q ↦ Discrete.mk (q ≫ f.map (m.base ≫ n.base))) =
          Discrete.functor (fun q ↦ Discrete.mk (q ≫ f.map m.base)) ⋙
          Discrete.functor (fun q ↦ Discrete.mk (q ≫ f.map n.base))
        refine discrete_functor_ext _ _ fun q ↦ ?_
        cases q with | mk q =>
          change Discrete.mk (q ≫ f.map (m.base ≫ n.base)) =
            Discrete.mk ((q ≫ f.map m.base) ≫ f.map n.base)
          rw [f.map_comp, Category.assoc] }
  (basedPathIndGrpd x C (Discrete.mk (𝟙 (f.obj x)))).obj ⟨y, p⟩

/-- `apGrpd f (refl_x) = refl_{f x}` (`main.tex:668`). -/
theorem ap_refl_eq {A : Grpd.{v, u}} {B : Grpd.{v', u'}} (f : A ⥤ B) (x : A) :
    apGrpd f (Discrete.mk (𝟙 x)) = Discrete.mk (𝟙 (f.obj x)) := by
  unfold apGrpd
  exact basedPathIndGrpd_refl x _ _

/-- `apGrpd f` agrees with functor action `f.map`. -/
theorem apGrpd_eq_map {A : Grpd.{v, u}} {B : Grpd.{v', u'}} (f : A ⥤ B) {x y : A}
    (p : x ⟶ y) : (apGrpd f (Discrete.mk p)).as = f.map p := by
  unfold apGrpd basedPathIndGrpd
  change 𝟙 (f.obj x) ≫ f.map p = f.map p
  exact Category.id_comp (f.map p)

/-- **Lemma 6 (`main.tex:683-695`, Transports)**: For a type family `P : A ⥤ Grpd`, every
path `p : x =_A y` induces a transport map `p_* : P(x) → P(y)`. -/
def transportGrpd {A : Grpd.{v, u}} (P : A ⥤ Grpd.{v', u'}) {x y : A}
    (p : idGrpd A x y) : P.obj x ⥤ P.obj y :=
  P.map p.as

/-- Transport along `refl_x` is the identity functor (`main.tex:693-694`). -/
theorem transport_refl_eq {A : Grpd.{v, u}} (P : A ⥤ Grpd.{v', u'}) (x : A) :
    transportGrpd P (Discrete.mk (𝟙 x)) = 𝟭 (P.obj x) := by
  unfold transportGrpd
  rw [P.map_id, Grpd.id_eq_id]

/-! ### Part 3: Equivalences and Univalence in the Groupoid Model (`main.tex:825-885`) -/

/-- **Definition 9 (`main.tex:838-842`, Equivalence / bi-invertible map)**: A functor `f : A ⥤ B`
is an equivalence if it possesses both a right inverse `(g, f ∘ g ~ id_B)` and a left inverse
`(h, h ∘ f ~ id_A)` up to homotopy (natural isomorphism). -/
structure IsGrpdEquiv {A : Grpd.{v, u}} {B : Grpd.{v', u'}} (f : A ⥤ B) where
  /-- Right inverse functor `g : B ⥤ A`. -/
  rightInv : B ⥤ A
  /-- Homotopy `f ∘ g ~ id_B`. -/
  rightHomotopy : rightInv ⋙ f ≅ 𝟭 B
  /-- Left inverse functor `h : B ⥤ A`. -/
  leftInv : B ⥤ A
  /-- Homotopy `h ∘ f ~ id_A`. -/
  leftHomotopy : f ⋙ leftInv ≅ 𝟭 A

/-- Any left inverse of an equivalence is homotopic to its right inverse (`main.tex:845`). -/
def IsGrpdEquiv.leftInvIsoRightInv {A : Grpd.{v, u}} {B : Grpd.{v', u'}} {f : A ⥤ B}
    (e : IsGrpdEquiv f) : e.leftInv ≅ e.rightInv :=
  (Functor.leftUnitor e.leftInv).symm ≪≫
    Functor.isoWhiskerRight e.rightHomotopy.symm e.leftInv ≪≫
    Functor.associator e.rightInv f e.leftInv ≪≫
    Functor.isoWhiskerLeft e.rightInv e.leftHomotopy ≪≫
    Functor.rightUnitor e.rightInv

/-- **Definition 10 (`main.tex:849-855`)**: The type of equivalences `A ≅ B` between two
groupoids `A` and `B`, defined as `Σ_{f : A → B} isequiv(f)`. -/
structure GrpdEquiv (A : Grpd.{v, u}) (B : Grpd.{v', u'}) where
  /-- Underlying functor `f : A ⥤ B`. -/
  toFun : A ⥤ B
  /-- Proof that `toFun` is a bi-invertible equivalence. -/
  isEquiv : IsGrpdEquiv toFun

/-- The identity equivalence on any groupoid `A`. -/
def GrpdEquiv.refl (A : Grpd.{v, u}) : GrpdEquiv A A where
  toFun := 𝟭 A
  isEquiv :=
    { rightInv := 𝟭 A
      rightHomotopy := Iso.refl (𝟭 A)
      leftInv := 𝟭 A
      leftHomotopy := Iso.refl (𝟭 A) }

/-- Groupoid structure on `GrpdEquiv A B`, where paths between equivalences are natural
isomorphisms between their underlying functors. -/
instance instGroupoidGrpdEquiv {A : Grpd.{v, u}} {B : Grpd.{v', u'}} :
    Groupoid.{max u v'} (GrpdEquiv A B) where
  Hom e₁ e₂ := e₁.toFun ≅ e₂.toFun
  id e := Iso.refl e.toFun
  comp α β := α ≪≫ β
  inv α := α.symm
  id_comp α := Iso.refl_trans α
  comp_id α := Iso.trans_refl α
  assoc α β γ := Iso.trans_assoc α β γ
  inv_comp α := Iso.symm_self_id α
  comp_inv α := Iso.self_symm_id α

/-- Bundled groupoid of equivalences `A ≅ B`. -/
@[expose]
def grpdEquivGrpd (A : Grpd.{v, u}) (B : Grpd.{v', u'}) :
    Grpd.{max u v', max u v u' v'} :=
  Grpd.of (GrpdEquiv A B)

/-- **Lemma 11 (`main.tex:858-868`, `IdToEq`)**: For any universe groupoid `U` with decoding
functor `El : U ⥤ Grpd`, every identity path `p : X =_U Y` induces an equivalence
`El X ≅ El Y` via transport, sending `refl_X` to the identity equivalence. -/
@[expose]
def idToEq (U : Grpd.{v, u}) (El : U ⥤ Grpd.{v', u'}) (X Y : U) (p : X ⟶ Y) :
    GrpdEquiv (El.obj X) (El.obj Y) where
  toFun := El.map p
  isEquiv :=
    { rightInv := El.map (Groupoid.inv p)
      rightHomotopy := eqToIso (by
        rw [← Grpd.comp_eq_comp, ← El.map_comp, Groupoid.inv_comp, El.map_id, Grpd.id_eq_id])
      leftInv := El.map (Groupoid.inv p)
      leftHomotopy := eqToIso (by
        rw [← Grpd.comp_eq_comp, ← El.map_comp, Groupoid.comp_inv, El.map_id, Grpd.id_eq_id]) }

/-- `idToEq` maps `refl_X` to the identity functor (`main.tex:866`). -/
theorem idToEq_refl (U : Grpd.{v, u}) (El : U ⥤ Grpd.{v', u'}) (X : U) :
    (idToEq U El X X (𝟙 X)).toFun = 𝟭 (El.obj X) := by
  change El.map (𝟙 X) = 𝟭 (El.obj X)
  rw [El.map_id, Grpd.id_eq_id]

/-- Functor `IdToEq : (X =_U Y) ⥤ (El X ≅ El Y)` on identity groupoids. -/
@[expose]
def idToEqFunctor (U : Grpd.{v, u}) (El : U ⥤ Grpd.{v', u'}) (X Y : U) :
    idGrpd U X Y ⥤ grpdEquivGrpd (El.obj X) (El.obj Y) :=
  Discrete.functor (idToEq U El X Y)

/-- **Definition 12 (`main.tex:870-873`, Univalence)**: A universe `(U, El)` is univalent if
`IdToEq(X, Y)` is an equivalence for all `X, Y : U`. -/
def IsUnivalent (U : Grpd.{v, u}) (El : U ⥤ Grpd.{v', u'}) : Prop :=
  ∀ X Y : U, Nonempty (IsGrpdEquiv (idToEqFunctor U El X Y))

/-- **Definition 13 (`main.tex:881-884`, Univalence Axiom)**: The type of univalence witnesses
`univ : Π_{X, Y : U} isEquiv(IdToEq(X, Y))`. -/
@[expose]
def UnivalenceAxiom (U : Grpd.{v, u}) (El : U ⥤ Grpd.{v', u'}) : Type _ :=
  ∀ X Y : U, IsGrpdEquiv (idToEqFunctor U El X Y)

/-- Carrier for the univalent universe of sets (`Core (Type u)`): objects are types `X : Type u`,
and morphisms `X ⟶ Y` are equivalences `X ≃ Y`. -/
structure SetObj : Type (u + 1) where
  /-- Underlying set (type). -/
  carrier : Type u

/-- Groupoid structure on `SetObj` with equivalences `X ≃ Y` as paths. -/
instance instGroupoidSetObj : Groupoid.{u} SetObj.{u} where
  Hom X Y := X.carrier ≃ Y.carrier
  id X := Equiv.refl X.carrier
  comp e₁ e₂ := e₁.trans e₂
  inv e := e.symm
  id_comp _ := Equiv.refl_trans _
  comp_id _ := Equiv.trans_refl _
  assoc _ _ _ := Equiv.trans_assoc _ _ _
  inv_comp _ := Equiv.symm_trans_self _
  comp_inv _ := Equiv.self_trans_symm _

/-- The universe groupoid `U` of sets in the Hofmann–Streicher groupoid model. -/
@[expose]
def SetUniverse : Grpd.{u, u + 1} :=
  Grpd.of SetObj.{u}

/-- Decoding functor `El : SetUniverse ⥤ Grpd` sending a set `X` to the discrete groupoid
`Discrete X`. -/
@[expose]
def setUniverseEl : SetUniverse.{u} ⥤ Grpd.{u, u} where
  obj X := Grpd.of (Discrete X.carrier)
  map {X Y} (e : X.carrier ≃ Y.carrier) := Discrete.functor (fun x ↦ Discrete.mk (e x))
  map_id _ := by
    change Discrete.functor (fun x ↦ Discrete.mk ((Equiv.refl _ : _ ≃ _) x)) = 𝟭 (Discrete _)
    exact discrete_functor_ext _ _ fun x ↦ by cases x; rfl
  map_comp _ _ := by
    change Discrete.functor (fun x ↦ Discrete.mk _) =
      Discrete.functor (fun x ↦ Discrete.mk _) ⋙ Discrete.functor (fun x ↦ Discrete.mk _)
    exact discrete_functor_ext _ _ fun x ↦ by cases x; rfl

/-- Extract an `Equiv X.carrier Y.carrier` from a `GrpdEquiv` between discrete groupoids. -/
def grpdEquivDiscreteToEquiv {X Y : SetUniverse.{u}}
    (e : GrpdEquiv (setUniverseEl.obj X) (setUniverseEl.obj Y)) : X.carrier ≃ Y.carrier where
  toFun x := (e.toFun.obj (Discrete.mk x)).as
  invFun y := (e.isEquiv.rightInv.obj (Discrete.mk y)).as
  left_inv x := by
    have h1 : (e.isEquiv.leftInv.obj (e.toFun.obj (Discrete.mk x))).as = x :=
      Discrete.eq_of_hom (e.isEquiv.leftHomotopy.hom.app (Discrete.mk x))
    have h2 : (e.isEquiv.leftInv.obj (e.toFun.obj (Discrete.mk x))).as =
        (e.isEquiv.rightInv.obj (e.toFun.obj (Discrete.mk x))).as :=
      Discrete.eq_of_hom (e.isEquiv.leftInvIsoRightInv.hom.app (e.toFun.obj (Discrete.mk x)))
    exact h2.symm.trans h1
  right_inv y :=
    Discrete.eq_of_hom (e.isEquiv.rightHomotopy.hom.app (Discrete.mk y))

/-- The inverse functor `(El X ≅ El Y) ⥤ (X =_U Y)` for `SetUniverse`. -/
def eqToIdSetUniverse (X Y : SetUniverse.{u}) :
    grpdEquivGrpd (setUniverseEl.obj X) (setUniverseEl.obj Y) ⥤ idGrpd SetUniverse.{u} X Y where
  obj e := Discrete.mk (grpdEquivDiscreteToEquiv e)
  map {e₁ e₂} α := Discrete.eqToHom (by
    change (grpdEquivDiscreteToEquiv e₁ : X.carrier ≃ Y.carrier) = grpdEquivDiscreteToEquiv e₂
    exact Equiv.ext fun x ↦ Discrete.eq_of_hom (α.hom.app (Discrete.mk x)))
  map_id _ := discrete_hom_eq _ _
  map_comp _ _ := discrete_hom_eq _ _

/-- **Consistency & Non-Vacuity of Univalence (`main.tex:875-884`)**: `SetUniverse` explicitly
inhabits `UnivalenceAxiom` under standard Lean axioms. -/
def setUniverse_univalence : UnivalenceAxiom SetUniverse.{u} setUniverseEl := by
  intro X Y
  refine
    { rightInv := eqToIdSetUniverse X Y
      rightHomotopy := NatIso.ofComponents (fun e ↦ ?_) (fun {e₁ e₂} α ↦ ?_)
      leftInv := eqToIdSetUniverse X Y
      leftHomotopy := NatIso.ofComponents (fun p ↦ ?_) (fun _ ↦ discrete_hom_eq _ _) }
  · let isoFun : (idToEq SetUniverse setUniverseEl X Y (grpdEquivDiscreteToEquiv e)).toFun ≅
        e.toFun :=
      NatIso.ofComponents
        (fun x ↦ eqToIso (by
          cases x with | mk x =>
            change Discrete.mk (e.toFun.obj (Discrete.mk x)).as = e.toFun.obj (Discrete.mk x)
            rfl))
        (fun _ ↦ discrete_hom_eq _ _)
    exact
      { hom := isoFun
        inv := isoFun.symm
        hom_inv_id := Iso.self_symm_id isoFun
        inv_hom_id := Iso.symm_self_id isoFun }
  · exact Iso.ext (NatTrans.ext (funext fun x ↦ discrete_hom_eq _ _))
  · cases p with | mk p =>
      refine Discrete.eqToIso (Equiv.ext fun x ↦ ?_)
      rfl

/-- `SetUniverse` is univalent (`IsUnivalent SetUniverse setUniverseEl`). -/
theorem setUniverse_isUnivalent : IsUnivalent SetUniverse.{u} setUniverseEl :=
  fun X Y ↦ ⟨setUniverse_univalence X Y⟩

/-! ### Part 4: Mere Propositions, Propositional Truncation, Sets, and `n`-Truncated Types
(`main.tex:888-926`) -/

/-- **Definition 14 (`main.tex:893-897`, Mere Proposition)**: A groupoid `P` is a mere
proposition if it admits at most one element up to unique path (i.e., `∀ x y : P`, there is a
unique path `x ⟶ y`, equivalent to a coherent dependent section of `(x, y) ↦ (x =_P y)`). -/
def IsMereProp (P : Grpd.{v, u}) : Prop :=
  ∀ x y : P, Nonempty (Unique (x ⟶ y))

/-- A groupoid `P` is a mere proposition iff `P` is inhabited by a coherent family of paths
`c : ∀ x y, x ⟶ y` satisfying naturality `p⁻¹ ≫ c x₁ y₁ ≫ q = c x₂ y₂` (the groupoid
interpretation of `Π_{x, y : P} (x =_P y)`). -/
theorem isMereProp_iff_coherent_paths (P : Grpd.{v, u}) :
    IsMereProp P ↔
      ∃ c : ∀ x y : P, x ⟶ y,
        ∀ {x₁ x₂ y₁ y₂ : P} (p : x₁ ⟶ x₂) (q : y₁ ⟶ y₂),
          Groupoid.inv p ≫ c x₁ y₁ ≫ q = c x₂ y₂ := by
  constructor
  · intro h
    refine ⟨fun x y ↦ (Classical.choice (h x y)).default, fun {x₁ x₂ y₁ y₂} p q ↦ ?_⟩
    exact (Classical.choice (h x₂ y₂)).uniq _
  · rintro ⟨c, hc⟩ x y
    refine ⟨{ default := c x y, uniq := fun f ↦ ?_ }⟩
    have hloop : ∀ {w : P} (g : w ⟶ w), g = 𝟙 w := by
      intro w g
      have h1 := hc g (𝟙 w)
      rw [Category.comp_id] at h1
      have h2 := congrArg (fun m ↦ m ≫ Groupoid.inv (c w w)) h1
      simp only [Category.assoc, Groupoid.comp_inv, Category.comp_id] at h2
      have h3 := congrArg Groupoid.inv h2
      simpa only [Groupoid.inv_eq_inv, IsIso.inv_inv, IsIso.inv_id] using h3
    have hcomp : f ≫ Groupoid.inv (c x y) = 𝟙 x := hloop (f ≫ Groupoid.inv (c x y))
    have h4 := congrArg (fun m ↦ m ≫ c x y) hcomp
    simpa only [Category.assoc, Groupoid.inv_comp, Category.comp_id, Category.id_comp] using h4

/-- Characterization of mere propositions (`main.tex:899-900`): a type (groupoid) is a mere
proposition iff it is equivalent either to the unit type `1` or to the empty type `⊥`. -/
theorem isMereProp_iff_equiv_unit_or_empty (P : Grpd.{v, u}) :
    IsMereProp P ↔
      Nonempty (GrpdEquiv P (Grpd.of (Discrete PUnit.{u + 1}))) ∨
      Nonempty (GrpdEquiv P (Grpd.of (Discrete PEmpty.{u + 1}))) := by
  constructor
  · intro hP
    by_cases hne : Nonempty P
    · left
      obtain ⟨p₀⟩ := hne
      let toUnit : P ⥤ Grpd.of (Discrete PUnit.{u + 1}) :=
        { obj := fun _ ↦ Discrete.mk PUnit.unit
          map := fun _ ↦ 𝟙 _
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      let fromUnit : Grpd.of (Discrete PUnit.{u + 1}) ⥤ P :=
        { obj := fun _ ↦ p₀
          map := fun _ ↦ 𝟙 p₀
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ (Category.id_comp (𝟙 p₀)).symm }
      refine ⟨{ toFun := toUnit, isEquiv := ?_ }⟩
      exact
        { rightInv := fromUnit
          rightHomotopy := NatIso.ofComponents
            (fun u ↦ by cases u with | mk u => cases u; exact Iso.refl _)
            (fun _ ↦ discrete_hom_eq _ _)
          leftInv := fromUnit
          leftHomotopy := NatIso.ofComponents
            (fun x ↦
              { hom := (Classical.choice (hP p₀ x)).default
                inv := (Classical.choice (hP x p₀)).default
                hom_inv_id := ((Classical.choice (hP p₀ p₀)).uniq _).trans
                  ((Classical.choice (hP p₀ p₀)).uniq (𝟙 p₀)).symm
                inv_hom_id := ((Classical.choice (hP x x)).uniq _).trans
                  ((Classical.choice (hP x x)).uniq (𝟙 x)).symm })
            (fun {x y} f ↦
              ((Classical.choice (hP p₀ y)).uniq _).trans
                ((Classical.choice (hP p₀ y)).uniq _).symm) }
    · right
      let toEmpty : P ⥤ Grpd.of (Discrete PEmpty.{u + 1}) :=
        { obj := fun x ↦ False.elim (hne ⟨x⟩)
          map := fun {x} _ ↦ False.elim (hne ⟨x⟩)
          map_id := fun x ↦ False.elim (hne ⟨x⟩)
          map_comp := fun {x} _ _ ↦ False.elim (hne ⟨x⟩) }
      let fromEmpty : Grpd.of (Discrete PEmpty.{u + 1}) ⥤ P :=
        { obj := fun x ↦ PEmpty.elim x.as
          map := fun {x} _ ↦ PEmpty.elim x.as
          map_id := fun x ↦ PEmpty.elim x.as
          map_comp := fun {x} _ _ ↦ PEmpty.elim x.as }
      refine ⟨{ toFun := toEmpty, isEquiv := ?_ }⟩
      exact
        { rightInv := fromEmpty
          rightHomotopy := NatIso.ofComponents (fun x ↦ PEmpty.elim x.as)
            (fun {x} _ ↦ PEmpty.elim x.as)
          leftInv := fromEmpty
          leftHomotopy := NatIso.ofComponents (fun x ↦ False.elim (hne ⟨x⟩))
            (fun {x} _ ↦ False.elim (hne ⟨x⟩)) }
  · rintro (hunit | hempty)
    · obtain ⟨e⟩ := hunit
      intro x y
      have huniq : ∀ {a b : P} (f g : a ⟶ b), f = g := by
        intro a b f g
        have hnatf := e.isEquiv.leftHomotopy.hom.naturality f
        have hnatg := e.isEquiv.leftHomotopy.hom.naturality g
        have hmap : e.isEquiv.leftInv.map (e.toFun.map f) =
            e.isEquiv.leftInv.map (e.toFun.map g) := by
          have hfg : e.toFun.map f = e.toFun.map g := discrete_hom_eq _ _
          rw [hfg]
        have hEq : e.isEquiv.leftHomotopy.hom.app a ≫ f =
            e.isEquiv.leftHomotopy.hom.app a ≫ g := by
          change (e.isEquiv.leftHomotopy.hom.app a ≫ (𝟭 P).map f) =
            (e.isEquiv.leftHomotopy.hom.app a ≫ (𝟭 P).map g)
          rw [← hnatf, ← hnatg]
          change e.isEquiv.leftInv.map (e.toFun.map f) ≫ e.isEquiv.leftHomotopy.hom.app b =
            e.isEquiv.leftInv.map (e.toFun.map g) ≫ e.isEquiv.leftHomotopy.hom.app b
          rw [hmap]
        exact (cancel_epi (e.isEquiv.leftHomotopy.hom.app a)).mp hEq
      have hxy : x ⟶ y :=
        e.isEquiv.leftHomotopy.inv.app x ≫
          e.isEquiv.leftInv.map (eqToHom (by cases e.toFun.obj x; cases e.toFun.obj y; rfl)) ≫
          e.isEquiv.leftHomotopy.hom.app y
      exact ⟨{ default := hxy, uniq := fun f ↦ huniq f hxy }⟩
    · obtain ⟨e⟩ := hempty
      intro x _
      exact PEmpty.elim (e.toFun.obj x).as

/-- **Definition 15 (`main.tex:904-907`, Propositional Truncation)**: The propositional
truncation `‖A‖` of a groupoid `A` is the discrete groupoid on `PLift (Nonempty A)`. -/
@[expose]
def PropTrunc (A : Grpd.{v, u}) : Grpd.{0, 0} :=
  Grpd.of (Discrete (PLift (Nonempty A)))

/-- Canonical constructor `|·| : A ⥤ ‖A‖` (`main.tex:905`). -/
def propTruncMk (A : Grpd.{v, u}) : A ⥤ PropTrunc A where
  obj a := Discrete.mk ⟨⟨a⟩⟩
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The propositional truncation `‖A‖` is a mere proposition (`main.tex:906`). -/
theorem propTrunc_isMereProp (A : Grpd.{v, u}) : IsMereProp (PropTrunc A) := by
  intro x y
  cases x with | mk x =>
  cases y with | mk y =>
  cases x; cases y
  exact ⟨{ default := 𝟙 _, uniq := fun f ↦ discrete_hom_eq f _ }⟩

/-- Recursion principle for propositional truncation into any mere proposition `B`. -/
noncomputable def propTruncRec {A : Grpd.{v, u}} {B : Grpd.{v', u'}} (hB : IsMereProp B)
    (f : A ⥤ B) : PropTrunc A ⥤ B where
  obj x := f.obj (Classical.choice x.as.down)
  map _ := (Classical.choice (hB _ _)).default
  map_id _ := ((Classical.choice (hB _ _)).uniq _).trans
    ((Classical.choice (hB _ _)).uniq (𝟙 _)).symm
  map_comp _ _ := ((Classical.choice (hB _ _)).uniq _).trans
    ((Classical.choice (hB _ _)).uniq _).symm

/-- **Definition 16 (`main.tex:913-916`, Set)**: A type (groupoid) `A` is a set if every
identity type `x =_A y` is a mere proposition. -/
def IsSet (A : Grpd.{v, u}) : Prop :=
  ∀ x y : A, IsMereProp (idGrpd A x y)

/-- A groupoid `A` is a set iff every hom-type `x ⟶ y` is a subsingleton (i.e., `A` is thin). -/
theorem isSet_iff_subsingleton_hom (A : Grpd.{v, u}) :
    IsSet A ↔ ∀ x y : A, Subsingleton (x ⟶ y) := by
  constructor
  · intro hA x y
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨u⟩ := hA x y (Discrete.mk p) (Discrete.mk q)
    exact Discrete.eq_of_hom u.default
  · intro hsub x y p q
    have hpq : p = q := by
      cases p; cases q; congr 1; exact (hsub x y).elim _ _
    subst hpq
    exact ⟨{ default := 𝟙 p, uniq := fun f ↦ discrete_hom_eq f _ }⟩

/-- Every discrete groupoid is a set. -/
theorem discrete_isSet (X : Type u) : IsSet (Grpd.of (Discrete X)) := by
  rw [isSet_iff_subsingleton_hom]
  intro _ _
  exact ⟨fun f g ↦ discrete_hom_eq f g⟩

/-- Boolean negation equivalence `Bool ≃ Bool` witnessing non-trivial automorphism of `Bool`. -/
def boolNotEquiv : Bool ≃ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- **Failure of UIP in the Groupoid Model**: `SetUniverse.{0}` is NOT a set, witnessed by
the two distinct paths `Equiv.refl Bool ≠ boolNotEquiv` in `Bool =_U Bool`. -/
theorem setUniverse_not_isSet : ¬ IsSet SetUniverse.{0} := by
  rw [isSet_iff_subsingleton_hom]
  intro hsub
  let b : SetUniverse.{0} := ⟨Bool⟩
  have hEq : (Equiv.refl Bool : b ⟶ b) = boolNotEquiv := (hsub b b).elim _ _
  have hval : true = false := congrArg (fun e : Bool ≃ Bool ↦ e true) hEq
  exact Bool.noConfusion hval

private def IsTruncatedHom : ℕ → Grpd.{v, v} → Prop
  | 0, A => IsMereProp A
  | n + 1, A => ∀ x y : A, IsTruncatedHom n (idGrpd A x y)

/-- **Definition 17 (`main.tex:923-926`, `n`-truncated type)**: Following the paper's indexing,
`0`-truncated is a mere proposition, `1`-truncated is a set, and `(n + 1)`-truncated means
every identity type `x =_A y` is `n`-truncated. -/
def IsTruncated : ℕ → Grpd.{v, u} → Prop
  | 0, A => IsMereProp A
  | n + 1, A => ∀ x y : A, IsTruncatedHom n (idGrpd A x y)

/-- `0`-truncated agrees with `IsMereProp`. -/
theorem isTruncated_zero_iff (A : Grpd.{v, u}) : IsTruncated 0 A ↔ IsMereProp A :=
  Iff.rfl

/-- `1`-truncated agrees with `IsSet` (`main.tex:924`). -/
theorem isTruncated_one_iff_isSet (A : Grpd.{v, u}) : IsTruncated 1 A ↔ IsSet A :=
  Iff.rfl

/-- Inductive step characterization of `(n + 1)`-truncated types (`main.tex:924-925`). -/
theorem isTruncated_succ_iff (n : ℕ) (A : Grpd.{v, u}) :
    IsTruncated (n + 1) A ↔ ∀ x y : A, IsTruncated n (idGrpd A x y) := by
  cases n with
  | zero => rfl
  | succ m => rfl

/-- Every groupoid is `2`-truncated (in the paper's indexing where sets are `1`-truncated). -/
theorem grpd_isTruncated_two (A : Grpd.{v, u}) : IsTruncated 2 A := by
  intro x y
  exact discrete_isSet (x ⟶ y)

/-- `SetUniverse.{0}` is `2`-truncated but NOT `1`-truncated. -/
theorem setUniverse_truncated_two_not_one :
    IsTruncated 2 SetUniverse.{0} ∧ ¬ IsTruncated 1 SetUniverse.{0} :=
  ⟨grpd_isTruncated_two SetUniverse.{0}, setUniverse_not_isSet⟩

end Papers.arxiv_2308_09621
