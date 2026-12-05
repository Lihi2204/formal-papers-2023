module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v1), https://arxiv.org/abs/2310.08374v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08374.AxiomColimit

/-!
# Consistency of the Rich Completion for Boolean Existential Doctrines

This module formalizes the Boolean consistency argument of Section 3.4 of Francesca Guffanti,
"Rich doctrines and Henkin's Theorem" (`arXiv:2310.08374v1`):

1. **Henkin witness claims with an available section / factor `B`**:
   - `le_existsQuant_reindex_fst_of_section`: existence of a section `s : C ⟶ B` yields
     `γ ≤ ∃_C^B (P(pr₁) γ)`.
   - `top_le_existsQuant_henkinImp_of_section` and
     `top_le_existsQuant_reindex_henkinImp_of_section`: sharp section-parametrized forms of
     Claims `claim` and `claim:wit` for any Boolean existential doctrine `P`.
   - `claim_henkin_with_factor_B`: exact paper form of Claim `claim` over `X ⨯ (Y ⨯ B)`.
2. **Counterexample to literal Claim `claim` without the extra factor `B`**:
   - `TwoObj` and `twoObjCounterexampleDoctrine`: the two-object preorder `{0 ≤ 1}` with fibers
     `P(1) = Bool × Bool` and `P(0) = Bool` and reindexing `(a, b) ↦ a`.
   - `twoObjCounterexampleDoctrine_isBoolean`, `twoObjCounterexampleDoctrine_isExistential`,
     `twoObjCounterexampleDoctrine_nontrivial_fiber`: verification of all standing assumptions.
   - `claim_counterexample_without_factor_B` and `not_claim_without_factor_B`: explicit
     refutation of the literal universal claim without a factor `B` (or section `X ⨯ Y ⟶ B`).
3. **Consistency of `richCompletion P` for Boolean existential `P`
   (Proposition `prop:coher_bool`)**:
   - `richCompletion_isConsistent_of_isBoolean`: if `P` is a Boolean existential doctrine with
     non-trivial fibers, then `richCompletion P` is consistent.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

/-! ### Part 1: Henkin witness claims with a section `s : C ⟶ B` or factor `B` -/

section HenkinWitnessClaims

/-- Existence of a section `s : C ⟶ B` in an existential doctrine `P` implies
`γ ≤ ∃_C^B (P(pr₁) γ)` for every `γ ∈ P(C)`. -/
theorem le_existsQuant_reindex_fst_of_section (P : Doctrine.{u, v, w}) [P.IsExistential]
    {C B : P.C} (s : C ⟶ B) (γ : P.fiber C) :
    γ ≤ P.existsQuant C B (P.reindex prod.fst γ) :=
  P.le_existsQuant_reindex_fst_of_hom s γ

/-- Sharp form of the Henkin witness claim in a Boolean existential doctrine: given a section
`s : C ⟶ B`, the existential quantification over `B` of the Henkin implication for any
`φ ∈ P(C ⨯ B)` is valid (`⊤ ≤ ∃_C^B (P(pr₁)(∃_C^B φ) → φ)`). -/
theorem top_le_existsQuant_henkinImp_of_section (P : Doctrine.{u, v, w})
    [P.IsBoolean] [P.IsExistential] {C B : P.C} (s : C ⟶ B) (φ : P.fiber (C ⨯ B)) :
    P.top C ≤
      P.existsQuant C B
        (P.imp (C ⨯ B) (P.reindex prod.fst (P.existsQuant C B φ)) φ) := by
  rw [← P.sup_neg_eq_top C (P.existsQuant C B φ), P.sup_le_iff]
  constructor
  · exact (P.existsQuant C B).monotone (P.le_imp_self_right _ φ)
  · refine (le_existsQuant_reindex_fst_of_section P s (P.neg C (P.existsQuant C B φ))).trans ?_
    apply (P.existsQuant C B).monotone
    rw [P.reindex_neg]
    exact P.neg_le_imp _ φ

/-- Reindexed Henkin witness claim: for any morphism `f : C ⟶ X`, section `s : C ⟶ B`, and
predicate `φ ∈ P(X ⨯ B)` in a Boolean existential doctrine, the reindexed Henkin base implication
over `C ⨯ B` has valid existential quantification over `B`. -/
theorem top_le_existsQuant_reindex_henkinImp_of_section (P : Doctrine.{u, v, w})
    [P.IsBoolean] [P.IsExistential] {X C B : P.C} (f : C ⟶ X) (s : C ⟶ B)
    (φ : P.fiber (X ⨯ B)) :
    P.top C ≤
      P.existsQuant C B
        (P.reindex (prod.map f (𝟙 B))
          (P.imp (X ⨯ B) (P.reindex prod.fst (P.existsQuant X B φ)) φ)) := by
  rw [P.reindex_imp, ← P.reindex_comp, prod.map_fst, P.reindex_comp,
    ← P.existsQuant_reindex_map_id B f φ]
  exact top_le_existsQuant_henkinImp_of_section P s (P.reindex (prod.map f (𝟙 B)) φ)

/-- Product-factor form of the Henkin witness claim over `X ⨯ (Y ⨯ B)` in a Boolean existential
doctrine. -/
theorem claim_henkin_with_factor_B (P : Doctrine.{u, v, w})
    [P.IsBoolean] [P.IsExistential] (X Y B : P.C) (φ : P.fiber (X ⨯ B)) :
    P.top (X ⨯ (Y ⨯ B)) ≤
      P.existsQuant (X ⨯ (Y ⨯ B)) B
        (P.imp ((X ⨯ (Y ⨯ B)) ⨯ B)
          (P.reindex
            ((prod.fst : (X ⨯ (Y ⨯ B)) ⨯ B ⟶ X ⨯ (Y ⨯ B)) ≫
              (prod.fst : X ⨯ (Y ⨯ B) ⟶ X))
            (P.existsQuant X B φ))
          (P.reindex (prod.map (prod.fst : X ⨯ (Y ⨯ B) ⟶ X) (𝟙 B)) φ)) := by
  have h := top_le_existsQuant_reindex_henkinImp_of_section P
    (prod.fst : X ⨯ (Y ⨯ B) ⟶ X)
    ((prod.snd : X ⨯ (Y ⨯ B) ⟶ Y ⨯ B) ≫ (prod.snd : Y ⨯ B ⟶ B)) φ
  rwa [P.reindex_imp, ← P.reindex_comp, prod.map_fst] at h

end HenkinWitnessClaims

/-! ### Part 2: Counterexample to literal Claim without factor `B` -/

section Counterexample

/-- Two-element linearly ordered set `{0 ≤ 1}` serving as the base category of
`twoObjCounterexampleDoctrine`. -/
inductive TwoObj : Type
  | zero
  | one
  deriving DecidableEq

namespace TwoObj

/-- Order relation `zero ≤ one` on `TwoObj`. -/
abbrev le : TwoObj → TwoObj → Prop
  | .zero, _ => True
  | .one, .zero => False
  | .one, .one => True

/-- Explicit meet operation on `TwoObj`. -/
abbrev meet : TwoObj → TwoObj → TwoObj
  | .one, .one => .one
  | _, _ => .zero

/-- Explicit join operation on `TwoObj`. -/
abbrev join : TwoObj → TwoObj → TwoObj
  | .zero, .zero => .zero
  | _, _ => .one

/-- `LinearOrder` structure on `TwoObj` with `zero < one`. -/
instance instLinearOrder : LinearOrder TwoObj where
  le := TwoObj.le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba
  le_total a b := by cases a <;> cases b <;> simp [TwoObj.le]
  min := TwoObj.meet
  max := TwoObj.join
  min_def a b := by cases a <;> cases b <;> rfl
  max_def a b := by cases a <;> cases b <;> rfl
  toDecidableLE a b := by
    cases a <;> cases b
    · exact isTrue trivial
    · exact isTrue trivial
    · exact isFalse id
    · exact isTrue trivial

/-- `TwoObj.one` is not below `TwoObj.zero`. -/
theorem not_one_le_zero : ¬ (TwoObj.one ≤ TwoObj.zero) := id

/-- `TwoObj.one` is the top element of `TwoObj`. -/
theorem le_one (a : TwoObj) : a ≤ TwoObj.one := by
  cases a <;> trivial

theorem meet_le_left (a b : TwoObj) : TwoObj.meet a b ≤ a := by
  cases a <;> cases b <;> trivial

theorem meet_le_right (a b : TwoObj) : TwoObj.meet a b ≤ b := by
  cases a <;> cases b <;> trivial

theorem le_meet {x a b : TwoObj} (ha : x ≤ a) (hb : x ≤ b) : x ≤ TwoObj.meet a b := by
  cases x <;> cases a <;> cases b <;> trivial

/-- Explicit binary product cone in `TwoObj` with vertex `TwoObj.meet a b`. -/
def binaryProductCone (a b : TwoObj) : BinaryFan a b :=
  BinaryFan.mk (P := TwoObj.meet a b) (homOfLE (meet_le_left a b)) (homOfLE (meet_le_right a b))

/-- The explicit binary product cone `binaryProductCone a b` is a limit cone. -/
def binaryProductIsLimit (a b : TwoObj) : IsLimit (binaryProductCone a b) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ homOfLE (le_meet (leOfHom f) (leOfHom g)))
    (fun _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)

/-- `TwoObj` has all binary products. -/
instance instHasBinaryProducts : HasBinaryProducts TwoObj :=
  have : ∀ {a b : TwoObj}, HasLimit (pair a b) := fun {a b} ↦
    HasLimit.mk ⟨binaryProductCone a b, binaryProductIsLimit a b⟩
  hasBinaryProducts_of_hasLimit_pair TwoObj

/-- `TwoObj.one` is terminal in `TwoObj`. -/
def isTerminalOne : IsTerminal TwoObj.one :=
  IsTerminal.ofUniqueHom (fun a ↦ homOfLE (le_one a)) (fun _ _ ↦ Subsingleton.elim _ _)

/-- `TwoObj` has a terminal object. -/
instance instHasTerminal : HasTerminal TwoObj :=
  isTerminalOne.hasTerminal

/-- `TwoObj` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts TwoObj :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Every categorical binary product `a ⨯ b` in `TwoObj` equals `TwoObj.meet a b`. -/
theorem prod_eq_meet (a b : TwoObj) : (a ⨯ b) = TwoObj.meet a b := by
  have e : (a ⨯ b) ≅ TwoObj.meet a b :=
    limit.isoLimitCone ⟨binaryProductCone a b, binaryProductIsLimit a b⟩
  exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)

/-- The categorical terminal object `⊤_ TwoObj` equals `TwoObj.one`. -/
theorem terminal_eq_one : (⊤_ TwoObj) = TwoObj.one := by
  have e : (⊤_ TwoObj) ≅ TwoObj.one := terminalIsTerminal.uniqueUpToIso isTerminalOne
  exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)

end TwoObj

/-- Fiber assignment for the two-object counterexample doctrine: `P(0) = Bool` and
`P(1) = Bool × Bool`. -/
abbrev twoObjFiber : TwoObj → PartOrd.{0}
  | .zero => PartOrd.of Bool
  | .one => PartOrd.of (Bool × Bool)

/-- Monotone reindexing maps for `twoObjCounterexampleDoctrine`: the identity on `0` and `1`,
and the first projection `(a, b) ↦ a` along `0 ≤ 1`. -/
@[expose] def twoObjReindex : ∀ {a b : TwoObj}, (a ⟶ b) → (twoObjFiber b →o twoObjFiber a)
  | .zero, .zero, _ => OrderHom.id
  | .one, .one, _ => OrderHom.id
  | .zero, .one, _ => ⟨Prod.fst, fun _ _ h ↦ h.1⟩
  | .one, .zero, f => False.elim (TwoObj.not_one_le_zero (leOfHom f))

/-- Contravariant functor `TwoObjᵒᵖ ⥤ PartOrd` underlying `twoObjCounterexampleDoctrine`. -/
abbrev twoObjFunctor : TwoObjᵒᵖ ⥤ PartOrd.{0} where
  obj x := twoObjFiber (unop x)
  map f := PartOrd.ofHom (twoObjReindex f.unop)
  map_id x := by
    cases x with
    | op a =>
      cases a <;> rfl
  map_comp f g := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    rename_i x y z
    cases x with
    | op a =>
      cases y with
      | op b =>
        cases z with
        | op c =>
          cases a <;> cases b <;> cases c
          · rfl
          · exact False.elim (TwoObj.not_one_le_zero (leOfHom g))
          · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
          · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
          · rfl
          · exact False.elim (TwoObj.not_one_le_zero (leOfHom g))
          · rfl
          · rfl

/-- Two-object Boolean existential doctrine with non-trivial fibers (`P(1) = Bool × Bool`,
`P(0) = Bool`, reindexing along `0 ≤ 1` given by `Prod.fst`) refuting the literal universal
Henkin claim without an available factor `B`. -/
abbrev twoObjCounterexampleDoctrine : Doctrine.{0, 0, 0} where
  C := TwoObj
  cat := inferInstance
  finProd := inferInstance
  P := twoObjFunctor

/-- Every fiber of `twoObjCounterexampleDoctrine` is non-trivial. -/
theorem twoObjCounterexampleDoctrine_nontrivial_fiber (A : twoObjCounterexampleDoctrine.C) :
    Nontrivial (twoObjCounterexampleDoctrine.fiber A) := by
  cases A
  · exact ⟨⟨false, true, Bool.false_ne_true⟩⟩
  · exact ⟨⟨(false, false), (true, true), fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)⟩⟩

/-- `twoObjCounterexampleDoctrine` is a primary doctrine. -/
instance twoObjCounterexampleDoctrine_isPrimary :
    twoObjCounterexampleDoctrine.IsPrimary where
  exists_top a := by
    cases a
    · exact ⟨true, fun x ↦ le_top (a := x)⟩
    · exact ⟨(true, true), fun x ↦ le_top (a := x)⟩
  exists_inf a x y := by
    cases a
    · exact ⟨x ⊓ y, fun z ↦ le_inf_iff⟩
    · exact ⟨x ⊓ y, fun z ↦ le_inf_iff⟩
  reindex_top {a b} f t ht x := by
    cases a <;> cases b
    · exact ht x
    · exact (ht (x, true)).1
    · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
    · exact ht x
  reindex_inf {a b} f x y m hm z := by
    cases a <;> cases b
    · exact hm z
    · have hm' : m = x ⊓ y :=
        le_antisymm (le_inf_iff.mpr ((hm m).mp le_rfl)) ((hm (x ⊓ y)).mpr (le_inf_iff.mp le_rfl))
      subst hm'
      exact le_inf_iff
    · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
    · exact hm z

/-- `twoObjCounterexampleDoctrine` has bottom elements in every fiber. -/
instance twoObjCounterexampleDoctrine_hasBot :
    twoObjCounterexampleDoctrine.HasBot where
  exists_bot a := by
    cases a
    · exact ⟨false, fun x ↦ bot_le (a := x)⟩
    · exact ⟨(false, false), fun x ↦ bot_le (a := x)⟩
  reindex_bot {a b} f c hc x := by
    cases a <;> cases b
    · exact hc x
    · exact (hc (x, false)).1
    · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
    · exact hc x

/-- `twoObjCounterexampleDoctrine` has finite joins in every fiber. -/
instance twoObjCounterexampleDoctrine_hasFiniteJoins :
    twoObjCounterexampleDoctrine.HasFiniteJoins where
  exists_sup a x y := by
    cases a
    · exact ⟨x ⊔ y, fun z ↦ sup_le_iff⟩
    · exact ⟨x ⊔ y, fun z ↦ sup_le_iff⟩
  reindex_sup {a b} f x y j hj z := by
    cases a <;> cases b
    · exact hj z
    · have hj' : j = x ⊔ y :=
        le_antisymm ((hj (x ⊔ y)).mpr (sup_le_iff.mp le_rfl)) (sup_le_iff.mpr ((hj j).mp le_rfl))
      subst hj'
      exact sup_le_iff
    · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
    · exact hj z

private lemma twoObj_inf_zero (u v : Bool) :
    twoObjCounterexampleDoctrine.inf TwoObj.zero u v = u ⊓ v :=
  (twoObjCounterexampleDoctrine.eq_inf_of_iff (X := TwoObj.zero) (a := u) (b := v) (m := u ⊓ v)
    (fun _ ↦ le_inf_iff)).symm

private lemma twoObj_inf_one (u v : Bool × Bool) :
    twoObjCounterexampleDoctrine.inf TwoObj.one u v = u ⊓ v :=
  (twoObjCounterexampleDoctrine.eq_inf_of_iff (X := TwoObj.one) (a := u) (b := v) (m := u ⊓ v)
    (fun _ ↦ le_inf_iff)).symm

/-- `twoObjCounterexampleDoctrine` is implicational. -/
instance twoObjCounterexampleDoctrine_isImplicative :
    twoObjCounterexampleDoctrine.IsImplicative where
  exists_imp a x y := by
    cases a
    · exact ⟨x ⇨ y, fun z ↦ by
        rw [twoObj_inf_zero]
        exact le_himp_iff⟩
    · exact ⟨x ⇨ y, fun z ↦ by
        rw [twoObj_inf_one]
        exact le_himp_iff⟩
  reindex_imp {a b} f x y c hc z := by
    cases a <;> cases b
    · exact hc z
    · have hc' : c = x ⇨ y := by
        apply le_antisymm
        · exact le_himp_iff.mpr (by rw [← twoObj_inf_one]; exact (hc c).mp le_rfl)
        · exact (hc (x ⇨ y)).mpr (by rw [twoObj_inf_one]; exact le_himp_iff.mp le_rfl)
      subst hc'
      rw [twoObj_inf_zero]
      exact le_himp_iff
    · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
    · exact hc z

/-- `twoObjCounterexampleDoctrine` is Heyting. -/
instance twoObjCounterexampleDoctrine_isHeyting :
    twoObjCounterexampleDoctrine.IsHeyting where

/-- `twoObjCounterexampleDoctrine` is Boolean. -/
instance twoObjCounterexampleDoctrine_isBoolean :
    twoObjCounterexampleDoctrine.IsBoolean where
  neg_neg a x := by
    have hbot0 : twoObjCounterexampleDoctrine.bot TwoObj.zero = false :=
      (twoObjCounterexampleDoctrine.eq_bot_of_forall_le (X := TwoObj.zero) (b := false)
        (fun y ↦ bot_le (a := y))).symm
    have hbot1 : twoObjCounterexampleDoctrine.bot TwoObj.one = (false, false) :=
      (twoObjCounterexampleDoctrine.eq_bot_of_forall_le (X := TwoObj.one) (b := (false, false))
        (fun y ↦ bot_le (a := y))).symm
    have himp0 : ∀ u v : Bool, twoObjCounterexampleDoctrine.imp TwoObj.zero u v = u ⇨ v := by
      intro u v
      refine (twoObjCounterexampleDoctrine.eq_imp_of_iff (X := TwoObj.zero) (a := u) (b := v)
        (c := u ⇨ v) (fun z ↦ ?_)).symm
      rw [twoObj_inf_zero]
      exact le_himp_iff
    have himp1 : ∀ u v : Bool × Bool,
        twoObjCounterexampleDoctrine.imp TwoObj.one u v = u ⇨ v := by
      intro u v
      refine (twoObjCounterexampleDoctrine.eq_imp_of_iff (X := TwoObj.one) (a := u) (b := v)
        (c := u ⇨ v) (fun z ↦ ?_)).symm
      rw [twoObj_inf_one]
      exact le_himp_iff
    cases a
    · rw [Doctrine.neg_def, Doctrine.neg_def, hbot0, himp0, himp0]
      cases x <;> decide
    · rw [Doctrine.neg_def, Doctrine.neg_def, hbot1, himp1, himp1]
      rcases x with ⟨x₁, x₂⟩
      cases x₁ <;> cases x₂ <;> decide

/-- Auxiliary left-adjoint map `twoObjFiber (TwoObj.meet C B) →o twoObjFiber C`. -/
private def twoObjExAux : (C B : TwoObj) → twoObjFiber (TwoObj.meet C B) →o twoObjFiber C
  | .zero, .zero => OrderHom.id
  | .zero, .one => OrderHom.id
  | .one, .zero => ⟨fun x ↦ (x, false), fun _ _ h ↦ ⟨h, le_rfl⟩⟩
  | .one, .one => OrderHom.id

/-- Explicit existential quantifier candidate on `twoObjCounterexampleDoctrine`. -/
private noncomputable def twoObjEx (C B : TwoObj) :
    twoObjCounterexampleDoctrine.fiber (C ⨯ B) →o twoObjCounterexampleDoctrine.fiber C :=
  (twoObjExAux C B).comp
    (twoObjCounterexampleDoctrine.reindex (eqToHom (TwoObj.prod_eq_meet C B).symm))

private lemma twoObj_ex_adj_aux (C B Z : TwoObj) (hZ : Z = TwoObj.meet C B) (p : Z ⟶ C)
    (α : twoObjCounterexampleDoctrine.fiber Z) (β : twoObjCounterexampleDoctrine.fiber C) :
    twoObjExAux C B (twoObjCounterexampleDoctrine.reindex (eqToHom hZ.symm) α) ≤ β ↔
      α ≤ twoObjCounterexampleDoctrine.reindex p β := by
  subst hZ
  rw [eqToHom_refl, twoObjCounterexampleDoctrine.reindex_id]
  cases C <;> cases B
  · rfl
  · rfl
  · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, bot_le⟩⟩
  · rfl

private lemma twoObj_ex_bc_aux (C C' B Z₁ Z₂ : TwoObj)
    (h₁ : Z₁ = TwoObj.meet C B) (h₂ : Z₂ = TwoObj.meet C' B)
    (f : C ⟶ C') (g : Z₁ ⟶ Z₂) (α : twoObjCounterexampleDoctrine.fiber Z₂) :
    twoObjExAux C B
        (twoObjCounterexampleDoctrine.reindex (eqToHom h₁.symm)
          (twoObjCounterexampleDoctrine.reindex g α)) =
      twoObjCounterexampleDoctrine.reindex f
        (twoObjExAux C' B (twoObjCounterexampleDoctrine.reindex (eqToHom h₂.symm) α)) := by
  subst h₁; subst h₂
  rw [eqToHom_refl, eqToHom_refl, twoObjCounterexampleDoctrine.reindex_id,
    twoObjCounterexampleDoctrine.reindex_id]
  cases C <;> cases C' <;> cases B
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
  · exact False.elim (TwoObj.not_one_le_zero (leOfHom f))
  · rfl
  · rfl

private lemma twoObj_ex_frob_aux (C B Z : TwoObj) (hZ : Z = TwoObj.meet C B) (p : Z ⟶ C)
    (α : twoObjCounterexampleDoctrine.fiber Z) (β : twoObjCounterexampleDoctrine.fiber C) :
    twoObjExAux C B
        (twoObjCounterexampleDoctrine.reindex (eqToHom hZ.symm)
          (twoObjCounterexampleDoctrine.inf Z α (twoObjCounterexampleDoctrine.reindex p β))) =
      twoObjCounterexampleDoctrine.inf C
        (twoObjExAux C B (twoObjCounterexampleDoctrine.reindex (eqToHom hZ.symm) α)) β := by
  subst hZ
  rw [eqToHom_refl, twoObjCounterexampleDoctrine.reindex_id]
  cases C <;> cases B
  · rfl
  · rfl
  · change (twoObjCounterexampleDoctrine.inf TwoObj.zero α β.1, false) =
      twoObjCounterexampleDoctrine.inf TwoObj.one (α, false) β
    rw [twoObj_inf_zero, twoObj_inf_one]
    apply Prod.ext
    · rfl
    · simp
  · rfl

/-- `twoObjCounterexampleDoctrine` is an existential doctrine. -/
instance twoObjCounterexampleDoctrine_isExistential :
    twoObjCounterexampleDoctrine.IsExistential where
  exists_quant :=
    ⟨twoObjEx,
      fun C B α β ↦ twoObj_ex_adj_aux C B (C ⨯ B) (TwoObj.prod_eq_meet C B) prod.fst α β,
      fun {C C'} B f α ↦
        twoObj_ex_bc_aux C C' B (C ⨯ B) (C' ⨯ B)
          (TwoObj.prod_eq_meet C B) (TwoObj.prod_eq_meet C' B) f (prod.map f (𝟙 B)) α,
      fun C B α β ↦
        twoObj_ex_frob_aux C B (C ⨯ B) (TwoObj.prod_eq_meet C B) prod.fst α β⟩

private lemma twoObj_existsQuant_eq (C B : TwoObj)
    (α : twoObjCounterexampleDoctrine.fiber (C ⨯ B)) :
    twoObjCounterexampleDoctrine.existsQuant C B α = twoObjEx C B α :=
  (twoObjCounterexampleDoctrine.eq_existsQuant_of_adj
    (fun β ↦ twoObj_ex_adj_aux C B (C ⨯ B) (TwoObj.prod_eq_meet C B) prod.fst α β)).symm

private lemma twoObj_not_top_le_existsQuant_one_zero
    (ψ : twoObjCounterexampleDoctrine.fiber (TwoObj.one ⨯ TwoObj.zero)) :
    ¬ (twoObjCounterexampleDoctrine.top TwoObj.one ≤
        twoObjCounterexampleDoctrine.existsQuant TwoObj.one TwoObj.zero ψ) := by
  rw [twoObj_existsQuant_eq]
  have htop : twoObjCounterexampleDoctrine.top TwoObj.one = (true, true) :=
    (twoObjCounterexampleDoctrine.eq_top_of_forall_le (X := TwoObj.one) (t := (true, true))
      (fun x ↦ le_top (a := x))).symm
  rw [htop]
  intro hle
  have h2 : (true : Bool) ≤ false := hle.2
  exact Bool.false_ne_true (le_antisymm bot_le h2)

/-- Direct counterexample over the terminal object `1` and `0` in `twoObjCounterexampleDoctrine`:
for every `φ ∈ P(1 ⨯ 0)`, `⊤_1 ≤ ∃_1^0 (P(pr₁)(∃_1^0 φ) → φ)` fails. -/
theorem claim_counterexample_terminal
    (φ : twoObjCounterexampleDoctrine.fiber (TwoObj.one ⨯ TwoObj.zero)) :
    ¬ (twoObjCounterexampleDoctrine.top TwoObj.one ≤
        twoObjCounterexampleDoctrine.existsQuant TwoObj.one TwoObj.zero
          (twoObjCounterexampleDoctrine.imp (TwoObj.one ⨯ TwoObj.zero)
            (twoObjCounterexampleDoctrine.reindex prod.fst
              (twoObjCounterexampleDoctrine.existsQuant TwoObj.one TwoObj.zero φ))
            φ)) :=
  twoObj_not_top_le_existsQuant_one_zero _

/-- Explicit counterexample to the literal universal Henkin claim without an extra factor `B`:
in `twoObjCounterexampleDoctrine` with `X = 1`, `Y = 1`, `B = 0`, the inequality
`⊤_{1 ⨯ 1} ≤ ∃_{1 ⨯ 1}^0 (P(pr₁ ≫ pr₁)(∃_1^0 φ) → P(pr₁ ⨯ id_0) φ)` fails for every `φ`. -/
theorem claim_counterexample_without_factor_B
    (φ : twoObjCounterexampleDoctrine.fiber (TwoObj.one ⨯ TwoObj.zero)) :
    ¬ (twoObjCounterexampleDoctrine.top (TwoObj.one ⨯ TwoObj.one) ≤
        twoObjCounterexampleDoctrine.existsQuant (TwoObj.one ⨯ TwoObj.one) TwoObj.zero
          (twoObjCounterexampleDoctrine.imp ((TwoObj.one ⨯ TwoObj.one) ⨯ TwoObj.zero)
            (twoObjCounterexampleDoctrine.reindex
              ((prod.fst : (TwoObj.one ⨯ TwoObj.one) ⨯ TwoObj.zero ⟶ TwoObj.one ⨯ TwoObj.one) ≫
                (prod.fst : TwoObj.one ⨯ TwoObj.one ⟶ TwoObj.one))
              (twoObjCounterexampleDoctrine.existsQuant TwoObj.one TwoObj.zero φ))
            (twoObjCounterexampleDoctrine.reindex
              (prod.map (prod.fst : TwoObj.one ⨯ TwoObj.one ⟶ TwoObj.one) (𝟙 TwoObj.zero))
              φ))) := by
  intro hle
  have h11 : (TwoObj.one ⨯ TwoObj.one) = TwoObj.one := TwoObj.prod_eq_meet TwoObj.one TwoObj.one
  have hre := twoObjCounterexampleDoctrine.reindex_mono (eqToHom h11.symm) hle
  rw [twoObjCounterexampleDoctrine.reindex_top,
    ← twoObjCounterexampleDoctrine.existsQuant_reindex_map_id] at hre
  exact twoObj_not_top_le_existsQuant_one_zero _ hre

/-- Universal refutation of the literal Henkin claim without an extra factor `B` (or section
`X ⨯ Y ⟶ B`) across all small Boolean existential doctrines with non-trivial fibers. -/
theorem not_claim_without_factor_B :
    ¬ (∀ (P : Doctrine.{0, 0, 0}) [P.IsBoolean] [P.IsExistential],
      (∀ A : P.C, Nontrivial (P.fiber A)) →
      ∀ (X Y B : P.C) (φ : P.fiber (X ⨯ B)),
        P.top (X ⨯ Y) ≤
          P.existsQuant (X ⨯ Y) B
            (P.imp ((X ⨯ Y) ⨯ B)
              (P.reindex
                ((prod.fst : (X ⨯ Y) ⨯ B ⟶ X ⨯ Y) ≫ (prod.fst : X ⨯ Y ⟶ X))
                (P.existsQuant X B φ))
              (P.reindex (prod.map (prod.fst : X ⨯ Y ⟶ X) (𝟙 B)) φ))) := by
  intro h
  have h0 := h twoObjCounterexampleDoctrine twoObjCounterexampleDoctrine_nontrivial_fiber
    TwoObj.one TwoObj.one TwoObj.zero
    (twoObjCounterexampleDoctrine.bot (TwoObj.one ⨯ TwoObj.zero))
  exact claim_counterexample_without_factor_B _ h0

end Counterexample

/-! ### Part 3: Consistency of `richCompletion P` for Boolean existential `P` -/

section ConsistencyBool

noncomputable section

private lemma henkinAxiom_eq_fiberMk (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]
    (B : P.C) (j : RichIdx P) :
    henkinAxiom P B j =
      (constColimit P (RichIdx P)).reindex (constColimTerminalIso P (RichIdx P)).hom
        (constColimFiberMk P (RichIdx P)
          (ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j))
          (P.reindex
            (prod.fst : (listProd P (repList P B j).entries ⨯ B) ⨯ ⊤_ P.C ⟶
              listProd P (repList P B j).entries ⨯ B)
            (P.imp (listProd P (repList P B j).entries ⨯ B)
              (P.reindex prod.fst
                (P.existsQuant (listProd P (repList P B j).entries) B (repFormula P B j)))
              (repFormula P B j)))) := by
  rw [henkinAxiom_eq_imp, ← constColimFiberMk_rep P B j,
    ← constColimit_comp_impl_eq P (RichIdx P) (repList P B j) B (witnessIdx P B j)
      (witnessIdx_not_mem P B j) (repFormula P B j)]

private lemma exists_rep_henkinAxiomFinset_avoid (P : Doctrine.{u, v, w})
    [P.IsImplicative] [P.IsExistential] (U : Finset (P.C × RichIdx P)) (q : P.C × RichIdx P)
    (havoid : ∀ p ∈ U,
      q ∉ (ConstList.cons (p.1, witnessIdx P p.1 p.2) (repList P p.1 p.2)
        (witnessIdx_not_mem P p.1 p.2)).entries) :
    ∃ (lF : ConstList P (RichIdx P)) (θ : P.fiber (listProd P lF.entries ⨯ ⊤_ P.C)),
      q ∉ lF.entries ∧
      henkinAxiomFinset P U =
        (constColimit P (RichIdx P)).reindex (constColimTerminalIso P (RichIdx P)).hom
          (constColimFiberMk P (RichIdx P) lF θ) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨ConstList.nil, P.top (listProd P ConstList.nil.entries ⨯ ⊤_ P.C), List.not_mem_nil, ?_⟩
    rw [henkinAxiomFinset_empty, ← constColimit_top_eq P (RichIdx P) ConstList.nil (⊤_ P.C),
      (constColimit P (RichIdx P)).reindex_top]
  | @insert p U hpU ih =>
    have hqp :
        q ∉ (ConstList.cons (p.1, witnessIdx P p.1 p.2) (repList P p.1 p.2)
          (witnessIdx_not_mem P p.1 p.2)).entries :=
      havoid p (Finset.mem_insert_self p U)
    obtain ⟨lF, θ, hqF, hU⟩ := ih (fun r hr ↦ havoid r (Finset.mem_insert_of_mem hr))
    let lP : ConstList P (RichIdx P) :=
      ConstList.cons (p.1, witnessIdx P p.1 p.2) (repList P p.1 p.2)
        (witnessIdx_not_mem P p.1 p.2)
    let ψ : P.fiber (listProd P lP.entries ⨯ ⊤_ P.C) :=
      P.reindex
        (prod.fst : (listProd P (repList P p.1 p.2).entries ⨯ p.1) ⨯ ⊤_ P.C ⟶
          listProd P (repList P p.1 p.2).entries ⨯ p.1)
        (P.imp (listProd P (repList P p.1 p.2).entries ⨯ p.1)
          (P.reindex prod.fst
            (P.existsQuant (listProd P (repList P p.1 p.2).entries) p.1 (repFormula P p.1 p.2)))
          (repFormula P p.1 p.2))
    let lU : ConstList P (RichIdx P) := lP.union lF
    have hqU : q ∉ lU.entries := by
      rw [ConstList.mem_union_iff]
      exact fun h ↦ h.elim hqp hqF
    have hPl : lP ≤ lU := ConstList.le_union_left lP lF
    have hFl : lF ≤ lU := ConstList.le_union_right lP lF
    refine ⟨lU,
      P.inf (listProd P lU.entries ⨯ ⊤_ P.C)
        (P.reindex (prod.map (listProdProj P hPl) (𝟙 (⊤_ P.C))) ψ)
        (P.reindex (prod.map (listProdProj P hFl) (𝟙 (⊤_ P.C))) θ),
      hqU, ?_⟩
    rw [henkinAxiomFinset_insert, henkinAxiom_eq_fiberMk P p.1 p.2, hU,
      ← (constColimit P (RichIdx P)).reindex_inf,
      ← constColimFiberMk_le P (RichIdx P) hPl ψ,
      ← constColimFiberMk_le P (RichIdx P) hFl θ,
      constColimit_inf_eq]

private lemma listProdProj_cons_eq_map (P : Doctrine.{u, v, w}) {Λ : Type*}
    {B : P.C} {d : Λ} {l₁ l₂ : ConstList P Λ}
    (hd₁ : (B, d) ∉ l₁.entries) (hd₂ : (B, d) ∉ l₂.entries)
    (h : l₁ ≤ l₂) (hcons : ConstList.cons (B, d) l₁ hd₁ ≤ ConstList.cons (B, d) l₂ hd₂) :
    listProdProj P hcons = prod.map (listProdProj P h) (𝟙 B) := by
  apply prod.hom_ext
  · apply listProdProj_ext P
    intro p hp
    have hp₁ : p ∈ (ConstList.cons (B, d) l₁ hd₁).entries := List.mem_cons_of_mem _ hp
    have hcomp := listProdProj_comp_coord P hcons p hp₁
    have hcoord₁ :
        listProdCoord P (ConstList.cons (B, d) l₁ hd₁).entries p hp₁ =
          prod.fst ≫ listProdCoord P l₁.entries p hp :=
      listProdCoord_tail_of_nodup P (B, d) p l₁.entries (ConstList.cons (B, d) l₁ hd₁).nodup hp
    have hcoord₂ :
        listProdCoord P (ConstList.cons (B, d) l₂ hd₂).entries p (hcons p hp₁) =
          prod.fst ≫ listProdCoord P l₂.entries p (h p hp) :=
      listProdCoord_tail_of_nodup P (B, d) p l₂.entries (ConstList.cons (B, d) l₂ hd₂).nodup
        (h p hp)
    rw [hcoord₁, hcoord₂] at hcomp
    refine (Category.assoc _ _ _).trans (hcomp.trans ?_)
    rw [← listProdProj_comp_coord P h p hp]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ listProdCoord P l₁.entries p hp)
        (prod.map_fst (listProdProj P h) (𝟙 B))).symm
  · have hcomp := listProdProj_comp_coord P hcons (B, d) List.mem_cons_self
    have hhead₁ :
        listProdCoord P (ConstList.cons (B, d) l₁ hd₁).entries (B, d) List.mem_cons_self =
          prod.snd :=
      listProdCoord_head P (B, d) l₁.entries List.mem_cons_self
    have hhead₂ :
        listProdCoord P (ConstList.cons (B, d) l₂ hd₂).entries (B, d)
            (hcons (B, d) List.mem_cons_self) =
          prod.snd :=
      listProdCoord_head P (B, d) l₂.entries _
    rw [hhead₁, hhead₂] at hcomp
    exact hcomp.trans (by simp)

private lemma mem_foldr_insert_snd {α β : Type*} [DecidableEq β]
    (L : List (α × β)) (p : α × β) (hp : p ∈ L) :
    p.2 ∈ L.foldr (fun q s ↦ insert q.2 s) (∅ : Finset β) := by
  induction L with
  | nil => exact absurd hp List.not_mem_nil
  | cons a l ihL =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ihL hp')

private lemma henkinAxiomFinset_not_le_bot (P : Doctrine.{u, v, w})
    [P.IsBoolean] [P.IsExistential] (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    ∀ (n : ℕ) (U : Finset (P.C × RichIdx P)), U.card = n →
      ¬ (henkinAxiomFinset P U ≤
          (constColimit P (RichIdx P)).bot (⊤_ (constColimit P (RichIdx P)).C)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro U hcard hle
    rw [Finset.card_eq_zero.mp hcard, henkinAxiomFinset_empty] at hle
    exact constColimit_not_top_le_bot P (RichIdx P) hnt hle
  | succ n ih =>
    intro U hcard hle
    have hne : U.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
    obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image U (fun p ↦ witnessIdx P p.1 p.2) hne
    rcases p₀ with ⟨B, j⟩
    let d : RichIdx P := witnessIdx P B j
    let U' : Finset (P.C × RichIdx P) := U.erase (B, j)
    have hcard' : U'.card = n := by
      change (U.erase (B, j)).card = n
      rw [Finset.card_erase_of_mem hp₀, hcard]
      rfl
    have hUeq : insert (B, j) U' = U := Finset.insert_erase hp₀
    have havoid : ∀ p ∈ U',
        (B, d) ∉ (ConstList.cons (p.1, witnessIdx P p.1 p.2) (repList P p.1 p.2)
          (witnessIdx_not_mem P p.1 p.2)).entries := by
      intro p hp hmem
      rcases List.mem_cons.mp hmem with heq | htail
      · have hB : B = p.1 := congrArg Prod.fst heq
        have hd : d = witnessIdx P p.1 p.2 := congrArg Prod.snd heq
        rcases p with ⟨B', j'⟩
        dsimp only at hB hd
        subst hB
        have hj : j = j' := witnessIdx_injective P B hd
        subst hj
        exact (Finset.mem_erase.mp hp).1 rfl
      · have hlt : d < witnessIdx P p.1 p.2 := lt_witnessIdx_of_mem P le_rfl htail
        have hle' : witnessIdx P p.1 p.2 ≤ d := hmax p (Finset.mem_of_mem_erase hp)
        exact lt_irrefl d (hlt.trans_le hle')
    obtain ⟨lF, θ, hdF, hU'_eq⟩ := exists_rep_henkinAxiomFinset_avoid P U' (B, d) havoid
    let lG : ConstList P (RichIdx P) := repList P B j
    let φ : P.fiber (listProd P lG.entries ⨯ B) := repFormula P B j
    let ψ : P.fiber (listProd P lG.entries ⨯ B) :=
      P.imp (listProd P lG.entries ⨯ B)
        (P.reindex prod.fst (P.existsQuant (listProd P lG.entries) B φ)) φ
    have hdG : (B, d) ∉ lG.entries := witnessIdx_not_mem P B j
    let lGstar : ConstList P (RichIdx P) := ConstList.cons (B, d) lG hdG
    let ψ' : P.fiber (listProd P lGstar.entries ⨯ ⊤_ P.C) :=
      P.reindex (prod.fst : listProd P lGstar.entries ⨯ ⊤_ P.C ⟶ listProd P lGstar.entries) ψ
    have hax : henkinAxiom P B j =
        (constColimit P (RichIdx P)).reindex (constColimTerminalIso P (RichIdx P)).hom
          (constColimFiberMk P (RichIdx P) lGstar ψ') :=
      henkinAxiom_eq_fiberMk P B j
    rw [← hUeq, henkinAxiomFinset_insert, hax, hU'_eq] at hle
    have hle1 := (constColimit P (RichIdx P)).reindex_mono
      (constColimTerminalIso P (RichIdx P)).inv hle
    rw [(constColimit P (RichIdx P)).reindex_inf,
      ← (constColimit P (RichIdx P)).reindex_comp, ← (constColimit P (RichIdx P)).reindex_comp,
      Iso.inv_hom_id, (constColimit P (RichIdx P)).reindex_id,
      (constColimit P (RichIdx P)).reindex_id, (constColimit P (RichIdx P)).reindex_bot] at hle1
    let l₀ : ConstList P (RichIdx P) := lGstar.union lF
    have hG0 : lGstar ≤ l₀ := ConstList.le_union_left lGstar lF
    have hF0 : lF ≤ l₀ := ConstList.le_union_right lGstar lF
    rw [← constColimFiberMk_le P (RichIdx P) hG0 ψ', ← constColimFiberMk_le P (RichIdx P) hF0 θ,
      constColimit_inf_eq, constColimit_bot_eq P (RichIdx P) l₀ (⊤_ P.C),
      constColimFiberMk_le_iff] at hle1
    rcases hle1 with ⟨l₃, h₀₃, _, hle3⟩
    rw [P.reindex_inf, ← P.reindex_comp, ← P.reindex_comp, prod.map_map, prod.map_map,
      listProdProj_comp, listProdProj_comp, Category.comp_id, P.reindex_bot] at hle3
    have hGstar3 : lGstar ≤ l₃ := hG0.trans h₀₃
    have hF3 : lF ≤ l₃ := hF0.trans h₀₃
    have hBd3 : (B, d) ∈ l₃.entries := hGstar3 (B, d) List.mem_cons_self
    let idxFinset : Finset (RichIdx P) := l₃.entries.foldr (fun p s ↦ insert p.2 s) ∅
    obtain ⟨k, hk⟩ := exists_fresh_richIdx P idxFinset
    have hk3 : (B, k) ∉ l₃.entries := fun hmem ↦ hk (mem_foldr_insert_snd l₃.entries (B, k) hmem)
    have hkd : k ≠ d := fun heq ↦ hk (heq ▸ mem_foldr_insert_snd l₃.entries (B, d) hBd3)
    let l₄ : ConstList P (RichIdx P) := ConstList.cons (B, k) l₃ hk3
    have h₃₄ : l₃ ≤ l₄ := ConstList.le_cons (B, k) l₃ hk3
    let lRest : ConstList P (RichIdx P) := l₄.erase (B, d)
    have hdRest : (B, d) ∉ lRest.entries := ConstList.not_mem_erase (B, d) l₄
    let l₅ : ConstList P (RichIdx P) := ConstList.cons (B, d) lRest hdRest
    have h₄₅ : l₄ ≤ l₅ := ConstList.le_cons_erase (B, d) l₄
    have h₃₅ : l₃ ≤ l₅ := h₃₄.trans h₄₅
    have hFRest : lF ≤ lRest := fun p hp ↦
      (ConstList.mem_erase_iff (B, d) p l₄).mpr
        ⟨fun heq ↦ hdF (heq ▸ hp), h₃₄ p (hF3 p hp)⟩
    have hGRest : lG ≤ lRest := fun p hp ↦
      (ConstList.mem_erase_iff (B, d) p l₄).mpr
        ⟨fun heq ↦ hdG (heq ▸ hp), h₃₄ p (hGstar3 p (List.mem_cons_of_mem (B, d) hp))⟩
    have hkRest : (B, k) ∈ lRest.entries :=
      (ConstList.mem_erase_iff (B, d) (B, k) l₄).mpr
        ⟨fun heq ↦ hkd (congrArg Prod.snd heq), List.mem_cons_self⟩
    let u : listProd P l₅.entries ⟶ listProd P l₃.entries ⨯ ⊤_ P.C :=
      prod.lift (listProdProj P h₃₅) (terminal.from (listProd P l₅.entries))
    let θC : P.fiber (listProd P lRest.entries) :=
      P.reindex (prod.lift (listProdProj P hFRest) (terminal.from (listProd P lRest.entries))) θ
    have hψ_re :
        P.reindex u (P.reindex (prod.map (listProdProj P hGstar3) (𝟙 (⊤_ P.C))) ψ') =
          P.reindex (prod.map (listProdProj P hGRest) (𝟙 B)) ψ := by
      have hGmap :
          (u ≫ prod.map (listProdProj P hGstar3) (𝟙 (⊤_ P.C))) ≫
              (prod.fst : listProd P lGstar.entries ⨯ ⊤_ P.C ⟶ listProd P lGstar.entries) =
            prod.map (listProdProj P hGRest) (𝟙 B) := by
        have h1 :
            (u ≫ prod.map (listProdProj P hGstar3) (𝟙 (⊤_ P.C))) ≫
                (prod.fst : listProd P lGstar.entries ⨯ ⊤_ P.C ⟶ listProd P lGstar.entries) =
              listProdProj P (hGstar3.trans h₃₅) := by
          rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, listProdProj_comp]
        rw [h1]
        exact listProdProj_cons_eq_map P hdG hdRest hGRest (hGstar3.trans h₃₅)
      exact (((P.reindex_comp _ _ _).symm.trans (P.reindex_comp _ _ _).symm).trans
        (congrArg (fun f ↦ P.reindex f (ψ : P.fiber (listProd P lGstar.entries))) hGmap))
    have hθ_re :
        P.reindex u (P.reindex (prod.map (listProdProj P hF3) (𝟙 (⊤_ P.C))) θ) =
          P.reindex
            (prod.fst : listProd P lRest.entries ⨯ B ⟶ listProd P lRest.entries) θC := by
      have hFmap :
          u ≫ prod.map (listProdProj P hF3) (𝟙 (⊤_ P.C)) =
            (prod.fst : listProd P lRest.entries ⨯ B ⟶ listProd P lRest.entries) ≫
              prod.lift (listProdProj P hFRest) (terminal.from (listProd P lRest.entries)) := by
        apply prod.hom_ext
        · have hlhs :
              (u ≫ prod.map (listProdProj P hF3) (𝟙 (⊤_ P.C))) ≫ prod.fst =
                listProdProj P (hF3.trans h₃₅) := by
            rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, listProdProj_comp]
          have hrhs :
              ((prod.fst : listProd P lRest.entries ⨯ B ⟶ listProd P lRest.entries) ≫
                prod.lift (listProdProj P hFRest) (terminal.from (listProd P lRest.entries))) ≫
                  prod.fst =
                listProdProj P (hFRest.trans (ConstList.le_cons (B, d) lRest hdRest)) := by
            rw [Category.assoc, prod.lift_fst]
            exact (congrArg (· ≫ listProdProj P hFRest)
              (listProdProj_le_cons P (B, d) lRest hdRest).symm).trans
              (listProdProj_comp P hFRest (ConstList.le_cons (B, d) lRest hdRest))
          exact hlhs.trans hrhs.symm
        · exact terminal.hom_ext _ _
      exact ((P.reindex_comp _ _ _).symm.trans
        (congrArg (fun f ↦ P.reindex f θ) hFmap)).trans (P.reindex_comp _ _ _)
    have hle5 :
        P.inf (listProd P lRest.entries ⨯ B)
          (P.reindex (prod.map (listProdProj P hGRest) (𝟙 B)) ψ)
          (P.reindex
            (prod.fst : listProd P lRest.entries ⨯ B ⟶ listProd P lRest.entries) θC) ≤
          P.bot (listProd P lRest.entries ⨯ B) := by
      have h := P.reindex_mono u hle3
      rw [P.reindex_inf, P.reindex_bot, hψ_re, hθ_re] at h
      exact h
    have hbot_eq :
        P.bot (listProd P lRest.entries ⨯ B) =
          P.reindex prod.fst (P.bot (listProd P lRest.entries)) :=
      (P.reindex_bot prod.fst).symm
    rw [hbot_eq, ← P.existsQuant_le_iff, P.existsQuant_inf_reindex_fst] at hle5
    let s : listProd P lRest.entries ⟶ B := listProdCoord P lRest.entries (B, k) hkRest
    have hclaim :
        P.top (listProd P lRest.entries) ≤
          P.existsQuant (listProd P lRest.entries) B
            (P.reindex (prod.map (listProdProj P hGRest) (𝟙 B)) ψ) :=
      top_le_existsQuant_reindex_henkinImp_of_section P (listProdProj P hGRest) s φ
    have hθC_le : θC ≤ P.bot (listProd P lRest.entries) := by
      calc θC = P.inf (listProd P lRest.entries) (P.top (listProd P lRest.entries)) θC :=
            (P.top_inf θC).symm
        _ ≤ P.inf (listProd P lRest.entries)
              (P.existsQuant (listProd P lRest.entries) B
                (P.reindex (prod.map (listProdProj P hGRest) (𝟙 B)) ψ)) θC :=
            P.inf_le_inf hclaim le_rfl
        _ ≤ P.bot (listProd P lRest.entries) := hle5
    have hθ_lift :=
      P.reindex_mono
        (prod.fst : listProd P lRest.entries ⨯ ⊤_ P.C ⟶ listProd P lRest.entries) hθC_le
    rw [P.reindex_bot] at hθ_lift
    have hFback :
        (prod.fst : listProd P lRest.entries ⨯ ⊤_ P.C ⟶ listProd P lRest.entries) ≫
            prod.lift (listProdProj P hFRest) (terminal.from (listProd P lRest.entries)) =
          prod.map (listProdProj P hFRest) (𝟙 (⊤_ P.C)) := by
      apply prod.hom_ext
      · simp
      · exact terminal.hom_ext _ _
    dsimp only [θC] at hθ_lift
    rw [← P.reindex_comp, hFback] at hθ_lift
    have hU'_bot :
        henkinAxiomFinset P U' ≤
          (constColimit P (RichIdx P)).bot (⊤_ (constColimit P (RichIdx P)).C) := by
      rw [hU'_eq,
        ← (constColimit P (RichIdx P)).reindex_bot (constColimTerminalIso P (RichIdx P)).hom]
      apply (constColimit P (RichIdx P)).reindex_mono
      rw [constColimit_bot_eq P (RichIdx P) lRest (⊤_ P.C), constColimFiberMk_le_iff]
      refine ⟨lRest, hFRest, le_rfl, ?_⟩
      simpa [P.reindex_bot] using hθ_lift
    exact ih U' hcard' hU'_bot

/-- For every Boolean existential doctrine `P` whose fibers are all non-trivial, the rich
completion `richCompletion P` is consistent. -/
theorem richCompletion_isConsistent_of_isBoolean (P : Doctrine.{u, v, w})
    [P.IsBoolean] [P.IsExistential] (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    IsConsistent (richCompletion P) := by
  rw [isConsistent_iff_not_top_le_bot, richCompletion_top_le_bot_iff]
  push Not
  intro U
  exact henkinAxiomFinset_not_le_bot P hnt U.card U rfl

end

end ConsistencyBool

end Papers.arxiv_2310_08374
