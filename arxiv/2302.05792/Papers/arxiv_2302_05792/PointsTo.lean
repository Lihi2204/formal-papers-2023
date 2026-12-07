module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2302_05792.Defs
public import Papers.arxiv_2302_05792.CongruenceClosure

/-!
# Application 1: Steensgaard's Points-to Analysis

Formalization of Section 4.1 (`main.tex:577-622`) from Martin E. Bidlingmaier,
*An Evaluation Algorithm for Datalog with Equality* (`arXiv:2302.05792`):
Andersen's subset-based points-to analysis in Datalog, Steensgaard's equality-based points-to
analysis in RHL, exact characterizations of their strongly free models via reflexive-transitive
and equivalence closure of `Assign`, equivalence with the direct union-find points-to algorithm,
and strict precision comparison.

## Main definitions

* `Papers.arxiv_2302_05792.pointsToSig`, `andersenTheory`, `steensgaardTheory`: RHL signature
  and theories for Andersen's and Steensgaard's points-to analyses (`main.tex:593-622`).
* `Papers.arxiv_2302_05792.andersenFreeModel`, `steensgaardFreeModel`: explicit strongly free
  models over any input program `(alloc, assign)`.
* `Papers.arxiv_2302_05792.SteensgaardState`, `PointsToStmt`, `steensgaardDirect`: direct
  union-find implementation maintaining per-root points-to sets over interleaved statements
  (`main.tex:608-616`).

## Main results

* `andersenFreeModel_stronglyFree`, `andersen_free_pointsTo_iff`: exact characterization of
  Andersen's points-to relation as reachability via `Assign*` (`main.tex:586-604`).
* `steensgaardFreeModel_stronglyFree`, `steensgaard_free_pointsTo_iff`: exact characterization
  of Steensgaard's points-to relation as undirected equivalence closure of `Assign`
  (`main.tex:605-622`).
* `andersen_subset_steensgaard`, `steensgaard_strictly_less_precise`: Steensgaard over-approximates
  and is strictly less precise than Andersen (`main.tex:605, 617`).
* `steensgaardDirect_iff_rhl`: exact equivalence between the direct union-find algorithm
  (`main.tex:608-616`) and the RHL Steensgaard encoding (`main.tex:618-622`) for arbitrarily
  interleaved statements.
-/

public section

namespace Papers.arxiv_2302_05792

/-- Sorts for points-to analysis (`main.tex:580-622`): program variables and heap objects
(allocation sites). -/
inductive PointsToSort : Type
  /-- Program variables. -/
  | var
  /-- Heap objects (allocation sites). -/
  | obj
  deriving DecidableEq

/-- Relations for points-to analysis (`main.tex:593-600`). -/
inductive PointsToRel : Type
  /-- `Alloc(x, e)`: variable `x` is assigned an allocation site `e`. -/
  | alloc
  /-- `Assign(x, y)`: variable `y` may take the value of variable `x`. -/
  | assign
  /-- `PointsTo(x, e)`: variable `x` may point to heap object `e`. -/
  | pointsTo
  deriving DecidableEq

/-- RHL signature for Andersen's and Steensgaard's points-to analyses (`main.tex:593-621`). -/
abbrev pointsToSig : RHLSignature.{0, 0} where
  Sorts := PointsToSort
  Rels := PointsToRel
  arity
    | .alloc => [.var, .obj]
    | .assign => [.var, .var]
    | .pointsTo => [.var, .obj]

/-- Tuple constructor for `Alloc(x, e)`. -/
@[expose]
def allocTuple {M : RHLStructure.{0, 0, 0} pointsToSig}
    (x : M.carrier .var) (e : M.carrier .obj) : Tuple pointsToSig M.carrier .alloc :=
  fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => e

/-- Tuple constructor for `Assign(x, y)`. -/
@[expose]
def assignTuple {M : RHLStructure.{0, 0, 0} pointsToSig}
    (x y : M.carrier .var) : Tuple pointsToSig M.carrier .assign :=
  fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y

/-- Tuple constructor for `PointsTo(x, e)`. -/
@[expose]
def pointsToTuple {M : RHLStructure.{0, 0, 0} pointsToSig}
    (x : M.carrier .var) (e : M.carrier .obj) : Tuple pointsToSig M.carrier .pointsTo :=
  fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => e

/-- Rule 1 (`main.tex:597`): `Alloc(x, e) ⟹ PointsTo(x, e)`. -/
abbrev ptAllocSequent : RHLSequent pointsToSig where
  nPrem := 2
  premSort i := if i.1 = 0 then .var else .obj
  premise :=
    [.rel .alloc (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .pointsTo (fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inl ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Andersen Rule 2 (`main.tex:600`): `Assign(x, y) ∧ PointsTo(x, e) ⟹ PointsTo(y, e)`. -/
abbrev andersenSubsetSequent : RHLSequent pointsToSig where
  nPrem := 3
  premSort i := if i.1 = 2 then .obj else .var
  premise :=
    [.rel .assign (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .pointsTo (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .pointsTo (fun i ↦ if i.1 = 0 then .inl ⟨1, by decide⟩ else .inl ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Steensgaard Rule 2 (`main.tex:620`): `Assign(x, y) ⟹ x ≡ y`. -/
abbrev steensgaardEqSequent : RHLSequent pointsToSig where
  nPrem := 2
  premSort _ := .var
  premise :=
    [.rel .assign (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨0, by decide⟩) (.inl ⟨1, by decide⟩) rfl]

/-- Andersen's Datalog points-to analysis theory (`main.tex:595-601`). -/
abbrev andersenTheory : List (RHLSequent pointsToSig) := [ptAllocSequent, andersenSubsetSequent]

/-- Steensgaard's RHL points-to analysis theory (`main.tex:618-622`). -/
abbrev steensgaardTheory : List (RHLSequent pointsToSig) := [ptAllocSequent, steensgaardEqSequent]

/-- Andersen's theory is surjective (`main.tex:595-601`). -/
theorem andersenTheory_isSurjective : ∀ seq ∈ andersenTheory, seq.IsSurjective := by
  intro seq hseq
  rw [RHLSequent.isSurjective_iff]
  simp only [andersenTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
  rcases hseq with rfl | rfl <;> rfl

/-- Andersen's theory is equality-free (pure Datalog, `main.tex:593-601`). -/
theorem andersenTheory_isEqualityFree : ∀ seq ∈ andersenTheory, seq.IsEqualityFree := by
  intro seq hseq
  rw [RHLSequent.isEqualityFree_iff]
  simp only [andersenTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
  rcases hseq with rfl | rfl
  · exact ⟨fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact RHLAtom.isEq_rel _ _ _,
      fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact RHLAtom.isEq_rel _ _ _⟩
  · exact ⟨fun a ha ↦ by
      simp only [andersenSubsetSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact RHLAtom.isEq_rel _ _ _,
      fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact RHLAtom.isEq_rel _ _ _⟩

/-- Steensgaard's theory is surjective (`main.tex:618-622`). -/
theorem steensgaardTheory_isSurjective : ∀ seq ∈ steensgaardTheory, seq.IsSurjective := by
  intro seq hseq
  rw [RHLSequent.isSurjective_iff]
  simp only [steensgaardTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
  rcases hseq with rfl | rfl <;> rfl

/-- Input relational structure populated from program source code (`main.tex:593`):
`Alloc` and `Assign` hold the program statements and `PointsTo` is initially empty. -/
abbrev pointsToInputStruct {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) : RHLStructure.{0, 0, 0} pointsToSig where
  carrier
    | .var => Var
    | .obj => Obj
  interp
    | .alloc => { t | alloc (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) }
    | .assign => { t | assign (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) }
    | .pointsTo => ∅

/-- Explicit strongly free model for Andersen's points-to theory: `PointsTo(y, e)` holds iff
`e` is allocated to some `x` reaching `y` via `Assign*`. -/
abbrev andersenFreeModel {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) : RHLStructure.{0, 0, 0} pointsToSig where
  carrier
    | .var => Var
    | .obj => Obj
  interp
    | .alloc => { t | alloc (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) }
    | .assign => { t | assign (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) }
    | .pointsTo => { t |
        ∃ x, alloc x (t ⟨1, by decide⟩) ∧ Relation.ReflTransGen assign x (t ⟨0, by decide⟩) }

/-- Canonical inclusion homomorphism from `pointsToInputStruct` into `andersenFreeModel`. -/
@[expose]
def andersenFreeHom {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) :
    RHLHom (pointsToInputStruct alloc assign) (andersenFreeModel alloc assign) where
  toFun _ := id
  map_rel r t ht := by cases r with
    | alloc => exact ht
    | assign => exact ht
    | pointsTo => exact False.elim ht

private theorem satisfies_ptAlloc_iff (M : RHLStructure.{0, 0, 0} pointsToSig) :
    SatisfiesSequent M ptAllocSequent ↔
      ∀ (x : M.carrier .var) (e : M.carrier .obj),
        allocTuple x e ∈ M.interp .alloc → pointsToTuple x e ∈ M.interp .pointsTo := by
  rw [satisfiesSequent_iff]
  constructor
  · intro h x e hal
    let ρ : (v : Fin 2) → M.carrier (ptAllocSequent.premSort v) := fun v ↦
      match v with | ⟨0, _⟩ => x | ⟨1, _⟩ => e
    have hprem : SatisfiesFormula M ρ ptAllocSequent.premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_rel]
      convert hal using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨_, hconc⟩ := h ρ hprem
    have hc := (satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self
    rw [satisfiesAtom_rel] at hc
    convert hc using 1
    funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  · intro h ρ hprem
    have hp := (satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self
    rw [satisfiesAtom_rel] at hp
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [satisfiesAtom_rel]
    have hpt := h (ρ ⟨0, by decide⟩) (ρ ⟨1, by decide⟩) (by
      convert hp using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
    convert hpt using 1
    funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl

private theorem satisfies_andersenSubset_iff (M : RHLStructure.{0, 0, 0} pointsToSig) :
    SatisfiesSequent M andersenSubsetSequent ↔
      ∀ (x y : M.carrier .var) (e : M.carrier .obj),
        assignTuple x y ∈ M.interp .assign → pointsToTuple x e ∈ M.interp .pointsTo →
          pointsToTuple y e ∈ M.interp .pointsTo := by
  rw [satisfiesSequent_iff]
  constructor
  · intro h x y e has hpt
    let ρ : (v : Fin 3) → M.carrier (andersenSubsetSequent.premSort v) := fun v ↦
      match v with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => e
    have hprem : SatisfiesFormula M ρ andersenSubsetSequent.premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      simp only [andersenSubsetSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [satisfiesAtom_rel]
        convert has using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      · rw [satisfiesAtom_rel]
        convert hpt using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨_, hconc⟩ := h ρ hprem
    have hc := (satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self
    rw [satisfiesAtom_rel] at hc
    convert hc using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  · intro h ρ hprem
    have hp0 := (satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self
    have hp1 := (satisfiesFormula_iff _ _ _).mp hprem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [satisfiesAtom_rel] at hp0 hp1
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [satisfiesAtom_rel]
    have hpt := h (ρ ⟨0, by decide⟩) (ρ ⟨1, by decide⟩) (ρ ⟨2, by decide⟩)
      (by convert hp0 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
      (by convert hp1 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
    convert hpt using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl

private theorem satisfies_steensgaardEq_iff (M : RHLStructure.{0, 0, 0} pointsToSig) :
    SatisfiesSequent M steensgaardEqSequent ↔
      ∀ (x y : M.carrier .var), assignTuple x y ∈ M.interp .assign → x = y := by
  rw [satisfiesSequent_iff]
  constructor
  · intro h x y has
    let ρ : (v : Fin 2) → M.carrier (steensgaardEqSequent.premSort v) := fun v ↦
      match v with | ⟨0, _⟩ => x | ⟨1, _⟩ => y
    have hprem : SatisfiesFormula M ρ steensgaardEqSequent.premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_rel]
      convert has using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨_, hconc⟩ := h ρ hprem
    have hc := (satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self
    exact (satisfiesAtom_eq _ _ _ _ _).mp hc
  · intro h ρ hprem
    have hp := (satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self
    rw [satisfiesAtom_rel] at hp
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    exact (satisfiesAtom_eq _ _ _ _ _).mpr (h (ρ ⟨0, by decide⟩) (ρ ⟨1, by decide⟩)
      (by convert hp using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl))

/-- `andersenFreeModel` is the strongly free model of `andersenTheory` over
`pointsToInputStruct alloc assign` (`main.tex:586-604`). -/
theorem andersenFreeModel_stronglyFree {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) :
    IsStronglyFree.{0, 0, 0, 0, 0} andersenTheory (pointsToInputStruct alloc assign)
      (andersenFreeModel alloc assign) (andersenFreeHom alloc assign) := by
  rw [isStronglyFree_iff]
  refine ⟨(satisfiesTheory_iff _ _).mpr ?_, ?_⟩
  · intro seq hseq
    simp only [andersenTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
    rcases hseq with rfl | rfl
    · exact (satisfies_ptAlloc_iff _).mpr fun x e hal ↦ ⟨x, hal, .refl⟩
    · exact (satisfies_andersenSubset_iff _).mpr fun x y e has ⟨x₀, hal, hpath⟩ ↦
        ⟨x₀, hal, .tail hpath has⟩
  · intro N hN h
    have hAlloc := (satisfies_ptAlloc_iff N).mp
      ((satisfiesTheory_iff _ _).mp hN _ List.mem_cons_self)
    have hSub := (satisfies_andersenSubset_iff N).mp
      ((satisfiesTheory_iff _ _).mp hN _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨{ toFun := h.toFun, map_rel := fun r t ht ↦ ?_ }, ?_, ?_⟩
    · cases r with
      | alloc => exact h.map_rel .alloc t ht
      | assign => exact h.map_rel .assign t ht
      | pointsTo =>
        obtain ⟨x₀, hal, hpath⟩ := ht
        have hstep : ∀ y, Relation.ReflTransGen assign x₀ y →
            pointsToTuple (h.toFun .var y) (h.toFun .obj (t ⟨1, by decide⟩)) ∈
              N.interp .pointsTo := by
          intro y hp
          induction hp with
          | refl =>
            have h0 := h.map_rel .alloc (allocTuple (M := pointsToInputStruct alloc assign) x₀
              (t ⟨1, by decide⟩)) hal
            exact hAlloc _ _ (by
              convert h0 using 1; funext i; rcases i with ⟨k, hk⟩
              match k with | 0 => rfl | 1 => rfl)
          | @tail b c _ hbc ih =>
            have h1 := h.map_rel .assign
              (assignTuple (M := pointsToInputStruct alloc assign) b c) hbc
            exact hSub _ _ _ (by
              convert h1 using 1; funext i; rcases i with ⟨k, hk⟩
              match k with | 0 => rfl | 1 => rfl) ih
        have hres := hstep (t ⟨0, by decide⟩) hpath
        convert hres using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    · rfl
    · intro f hf
      ext s x
      exact congrArg (fun g ↦ g.toFun s x) hf

/-- Model-independent characterization of Andersen's points-to analysis (`main.tex:586-604`):
in *any* strongly free model `(M, η)` of `andersenTheory` over `(alloc, assign)`, `PointsTo(y, e)`
holds iff `e` is allocated at some `x` reaching `y` by a chain of assignments. -/
theorem andersen_free_pointsTo_iff {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) (M : RHLStructure.{0, 0, 0} pointsToSig)
    (η : RHLHom (pointsToInputStruct alloc assign) M)
    (hfree : IsStronglyFree.{0, 0, 0, 0, 0} andersenTheory (pointsToInputStruct alloc assign) M η)
    (y : Var) (e : Obj) :
    pointsToTuple (η.toFun .var y) (η.toFun .obj e) ∈ M.interp .pointsTo ↔
      ∃ x, alloc x e ∧ Relation.ReflTransGen assign x y := by
  obtain ⟨iso, hiso, _⟩ :=
    stronglyFree_unique_up_to_iso (andersenFreeModel_stronglyFree alloc assign) hfree
  have hvar : iso.toHom.toFun .var y = η.toFun .var y :=
    congrArg (fun f ↦ f.toFun .var y) hiso
  have hobj : iso.toHom.toFun .obj e = η.toFun .obj e :=
    congrArg (fun f ↦ f.toFun .obj e) hiso
  constructor
  · intro hpt
    have hback := iso.invHom.map_rel .pointsTo _ hpt
    have heq : (fun i : Fin (pointsToSig.arity .pointsTo).length ↦
        iso.invHom.toFun (pointsToSig.arity .pointsTo)[i]
          (pointsToTuple (η.toFun .var y) (η.toFun .obj e) i)) =
        pointsToTuple (M := andersenFreeModel alloc assign) y e := by
      funext i; rcases i with ⟨k, hk⟩
      match k with
      | 0 =>
        dsimp only [pointsToTuple]
        rw [← hvar]
        exact congrArg (fun f ↦ f.toFun .var y) iso.left_inv
      | 1 =>
        dsimp only [pointsToTuple]
        rw [← hobj]
        exact congrArg (fun f ↦ f.toFun .obj e) iso.left_inv
    rw [heq] at hback
    exact hback
  · intro hpath
    have hfwd := iso.toHom.map_rel .pointsTo
      (pointsToTuple (M := andersenFreeModel alloc assign) y e) hpath
    convert hfwd using 1
    funext i; rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact hvar.symm
    | 1 => exact hobj.symm

/-- Explicit strongly free model for Steensgaard's points-to theory (`main.tex:605-622`):
variables are quotiented by `Quot assign` (i.e., `Relation.EqvGen assign`). -/
abbrev steensgaardFreeModel {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) : RHLStructure.{0, 0, 0} pointsToSig where
  carrier
    | .var => Quot assign
    | .obj => Obj
  interp
    | .alloc => { t | ∃ x, Quot.mk assign x = t ⟨0, by decide⟩ ∧ alloc x (t ⟨1, by decide⟩) }
    | .assign => { t |
        ∃ x y, Quot.mk assign x = t ⟨0, by decide⟩ ∧ Quot.mk assign y = t ⟨1, by decide⟩ ∧
          assign x y }
    | .pointsTo => { t | ∃ x, Quot.mk assign x = t ⟨0, by decide⟩ ∧ alloc x (t ⟨1, by decide⟩) }

/-- Canonical quotient homomorphism from `pointsToInputStruct` into `steensgaardFreeModel`. -/
@[expose]
def steensgaardFreeHom {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) :
    RHLHom (pointsToInputStruct alloc assign) (steensgaardFreeModel alloc assign) where
  toFun
    | .var => Quot.mk assign
    | .obj => id
  map_rel r t ht := by cases r with
    | alloc => exact ⟨t ⟨0, by decide⟩, rfl, ht⟩
    | assign => exact ⟨t ⟨0, by decide⟩, t ⟨1, by decide⟩, rfl, rfl, ht⟩
    | pointsTo => exact False.elim ht

/-- `steensgaardFreeModel` is the strongly free model of `steensgaardTheory` over
`pointsToInputStruct alloc assign` (`main.tex:618-622`). -/
theorem steensgaardFreeModel_stronglyFree {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) :
    IsStronglyFree.{0, 0, 0, 0, 0} steensgaardTheory (pointsToInputStruct alloc assign)
      (steensgaardFreeModel alloc assign) (steensgaardFreeHom alloc assign) := by
  rw [isStronglyFree_iff]
  refine ⟨(satisfiesTheory_iff _ _).mpr ?_, ?_⟩
  · intro seq hseq
    simp only [steensgaardTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
    rcases hseq with rfl | rfl
    · exact (satisfies_ptAlloc_iff _).mpr fun q e ⟨x, hqx, hal⟩ ↦ ⟨x, hqx, hal⟩
    · exact (satisfies_steensgaardEq_iff _).mpr fun q₁ q₂ ⟨x, y, hqx, hqy, has⟩ ↦ by
        dsimp only [assignTuple] at hqx hqy
        rw [← hqx, ← hqy]; exact Quot.sound has
  · intro N hN h
    have hAlloc := (satisfies_ptAlloc_iff N).mp
      ((satisfiesTheory_iff _ _).mp hN _ List.mem_cons_self)
    have hEq := (satisfies_steensgaardEq_iff N).mp
      ((satisfiesTheory_iff _ _).mp hN _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hresp : ∀ a b, assign a b → h.toFun .var a = h.toFun .var b := fun a b hab ↦ by
      have hm := h.map_rel .assign (assignTuple (M := pointsToInputStruct alloc assign) a b) hab
      exact hEq _ _ (by
        convert hm using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
    let liftFun : (s : PointsToSort) →
        (steensgaardFreeModel alloc assign).carrier s → N.carrier s
      | .var => Quot.lift (h.toFun .var) hresp
      | .obj => h.toFun .obj
    refine ⟨{ toFun := liftFun, map_rel := fun r t ht ↦ ?_ }, ?_, ?_⟩
    · cases r with
      | alloc =>
        obtain ⟨x, hqx, hal⟩ := ht
        have hm := h.map_rel .alloc
          (allocTuple (M := pointsToInputStruct alloc assign) x (t ⟨1, by decide⟩)) hal
        convert hm using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => dsimp only [liftFun]; rw [← hqx]; rfl
        | 1 => rfl
      | assign =>
        obtain ⟨x, y, hqx, hqy, has⟩ := ht
        have hm := h.map_rel .assign
          (assignTuple (M := pointsToInputStruct alloc assign) x y) has
        convert hm using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => dsimp only [liftFun]; rw [← hqx]; rfl
        | 1 => dsimp only [liftFun]; rw [← hqy]; rfl
      | pointsTo =>
        obtain ⟨x, hqx, hal⟩ := ht
        have hm := h.map_rel .alloc
          (allocTuple (M := pointsToInputStruct alloc assign) x (t ⟨1, by decide⟩)) hal
        have hpt := hAlloc (h.toFun .var x) (h.toFun .obj (t ⟨1, by decide⟩)) (by
          convert hm using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
        convert hpt using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => dsimp only [liftFun]; rw [← hqx]; rfl
        | 1 => rfl
    · ext s x
      cases s with
      | var => rfl
      | obj => rfl
    · intro f hf
      ext s q
      cases s with
      | var =>
        refine Quot.inductionOn q fun x ↦ ?_
        exact congrArg (fun g ↦ g.toFun .var x) hf
      | obj =>
        exact congrArg (fun g ↦ g.toFun .obj q) hf

/-- Model-independent characterization of Steensgaard's RHL points-to analysis
(`main.tex:605-622`): in *any* strongly free model `(M, η)` of `steensgaardTheory` over
`(alloc, assign)`, `PointsTo(y, e)` holds iff `e` is allocated at some `x` in the same
undirected connected component (`Relation.EqvGen assign`) as `y`. -/
theorem steensgaard_free_pointsTo_iff {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) (M : RHLStructure.{0, 0, 0} pointsToSig)
    (η : RHLHom (pointsToInputStruct alloc assign) M)
    (hfree : IsStronglyFree.{0, 0, 0, 0, 0} steensgaardTheory (pointsToInputStruct alloc assign)
      M η) (y : Var) (e : Obj) :
    pointsToTuple (η.toFun .var y) (η.toFun .obj e) ∈ M.interp .pointsTo ↔
      ∃ x, alloc x e ∧ Relation.EqvGen assign x y := by
  obtain ⟨iso, hiso, _⟩ :=
    stronglyFree_unique_up_to_iso (steensgaardFreeModel_stronglyFree alloc assign) hfree
  have hvar : iso.toHom.toFun .var (Quot.mk assign y) = η.toFun .var y :=
    congrArg (fun f ↦ f.toFun .var y) hiso
  have hobj : iso.toHom.toFun .obj e = η.toFun .obj e :=
    congrArg (fun f ↦ f.toFun .obj e) hiso
  constructor
  · intro hpt
    have hback := iso.invHom.map_rel .pointsTo _ hpt
    have heq : (fun i : Fin (pointsToSig.arity .pointsTo).length ↦
        iso.invHom.toFun (pointsToSig.arity .pointsTo)[i]
          (pointsToTuple (η.toFun .var y) (η.toFun .obj e) i)) =
        pointsToTuple (M := steensgaardFreeModel alloc assign) (Quot.mk assign y) e := by
      funext i; rcases i with ⟨k, hk⟩
      match k with
      | 0 =>
        dsimp only [pointsToTuple]
        rw [← hvar]
        exact congrArg (fun f ↦ f.toFun .var (Quot.mk assign y)) iso.left_inv
      | 1 =>
        dsimp only [pointsToTuple]
        rw [← hobj]
        exact congrArg (fun f ↦ f.toFun .obj e) iso.left_inv
    rw [heq] at hback
    obtain ⟨x, hqx, hal⟩ := hback
    exact ⟨x, hal, Quot.eq.mp hqx⟩
  · rintro ⟨x, hal, heqv⟩
    have hmod :
        pointsToTuple (M := steensgaardFreeModel alloc assign) (Quot.mk assign y) e ∈
          (steensgaardFreeModel alloc assign).interp .pointsTo :=
      ⟨x, Quot.eq.mpr heqv, hal⟩
    have hfwd := iso.toHom.map_rel .pointsTo _ hmod
    convert hfwd using 1
    funext i; rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact hvar.symm
    | 1 => exact hobj.symm

/-- Soundness / inclusion (`main.tex:605, 617`): every points-to fact inferred by Andersen's
analysis is also inferred by Steensgaard's analysis. -/
theorem andersen_subset_steensgaard {Var Obj : Type} (alloc : Var → Obj → Prop)
    (assign : Var → Var → Prop) (y : Var) (e : Obj)
    (hA : pointsToTuple (M := andersenFreeModel alloc assign) y e ∈
      (andersenFreeModel alloc assign).interp .pointsTo) :
    pointsToTuple (M := steensgaardFreeModel alloc assign) (Quot.mk assign y) e ∈
      (steensgaardFreeModel alloc assign).interp .pointsTo := by
  obtain ⟨x, hal, hpath⟩ := hA
  dsimp only [pointsToTuple] at hal hpath ⊢
  refine ⟨x, Quot.eq.mpr ?_, hal⟩
  induction hpath with
  | refl => exact .refl x
  | tail _ hbc ih => exact .trans _ _ _ ih (.rel _ _ hbc)

/-- Strict precision gap (`main.tex:605, 617`): Steensgaard's analysis is strictly less precise
than Andersen's — for `Alloc(y, e₀)` and `Assign(x, y)` (so `y` may take `x`'s value, not vice
versa), Steensgaard infers `PointsTo(x, e₀)` whereas Andersen does not. -/
theorem steensgaard_strictly_less_precise :
    pointsToTuple
      (M := steensgaardFreeModel (fun (v : Fin 2) (_ : Unit) ↦ v = 1)
        (fun (u v : Fin 2) ↦ u = 0 ∧ v = 1))
      (Quot.mk (fun (u v : Fin 2) ↦ u = 0 ∧ v = 1) 0) () ∈
      (steensgaardFreeModel (fun (v : Fin 2) (_ : Unit) ↦ v = 1)
        (fun (u v : Fin 2) ↦ u = 0 ∧ v = 1)).interp .pointsTo ∧
    pointsToTuple
      (M := andersenFreeModel (fun (v : Fin 2) (_ : Unit) ↦ v = 1)
        (fun (u v : Fin 2) ↦ u = 0 ∧ v = 1)) 0 () ∉
      (andersenFreeModel (fun (v : Fin 2) (_ : Unit) ↦ v = 1)
        (fun (u v : Fin 2) ↦ u = 0 ∧ v = 1)).interp .pointsTo := by
  constructor
  · exact ⟨1, (Quot.sound ⟨rfl, rfl⟩).symm, rfl⟩
  · rintro ⟨x, rfl, hpath⟩
    cases hpath with
    | tail _ hlast => exact absurd hlast.2 (by decide)

/-- State of the direct union-find Steensgaard points-to algorithm (`main.tex:608-616`):
a union-find over program variables plus a per-root points-to set of heap objects. -/
structure SteensgaardState where
  /-- Union-find over variable identifiers `0, ..., nVars - 1`. -/
  uf : Batteries.UnionFind
  /-- Points-to set attached to each canonical root representative. -/
  pts : ℕ → Finset ℕ

/-- Initial union-find with `n` singleton equivalence classes. -/
def mkSingletonUF : ℕ → Batteries.UnionFind
  | 0 => Batteries.UnionFind.empty
  | n + 1 => (mkSingletonUF n).push

private theorem mkSingletonUF_size (n : ℕ) : (mkSingletonUF n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mkSingletonUF, Cslib.DataStructure.DisjointSet.UnionFind.size_push, ih]

private theorem mkSingletonUF_rootD (n x : ℕ) : (mkSingletonUF n).rootD x = x := by
  induction n with
  | zero => exact Batteries.UnionFind.rootD_empty
  | succ n ih =>
    dsimp only [mkSingletonUF]
    rw [Batteries.UnionFind.root_push]
    exact ih

/-- Add allocation `Alloc(x, e)` to the points-to set of `x`'s canonical root (`main.tex:612`). -/
def SteensgaardState.addAlloc (st : SteensgaardState) (x e : ℕ) : SteensgaardState :=
  let r := st.uf.rootD x
  { uf := st.uf
    pts := fun k ↦ if k = r then insert e (st.pts k) else st.pts k }

/-- Process assignment `Assign(x, y)` (`main.tex:614-615`): unify the equivalence classes of `x`
and `y`, assigning the union of their points-to sets to the new canonical root. -/
def SteensgaardState.addAssign (st : SteensgaardState) (x y : ℕ) : SteensgaardState :=
  let rx := st.uf.rootD x
  let ry := st.uf.rootD y
  let uf' := ufUnionD st.uf x y
  let r' := uf'.rootD x
  { uf := uf'
    pts := fun k ↦ if k = r' then st.pts rx ∪ st.pts ry else st.pts k }

/-- A source-program statement scanned by the direct Steensgaard algorithm (`main.tex:609-616`). -/
inductive PointsToStmt : Type
  /-- Allocation statement `x := alloc(e)` (`Alloc(x, e)`). -/
  | alloc (x e : ℕ)
  /-- Assignment statement `y := x` (`Assign(x, y)`). -/
  | assign (x y : ℕ)
  deriving DecidableEq

/-- Process a single program statement `s` in `SteensgaardState` (`main.tex:610-616`). -/
@[expose]
def SteensgaardState.step (nVars : ℕ) (st : SteensgaardState) : PointsToStmt → SteensgaardState
  | .alloc x e => if x < nVars then st.addAlloc x e else st
  | .assign x y => if x < nVars ∧ y < nVars then st.addAssign x y else st

/-- Direct union-find implementation of Steensgaard's algorithm (`main.tex:608-616`) scanning an
arbitrarily interleaved sequence `stmts` of allocation and assignment statements over variables
`{0, ..., nVars - 1}`. -/
def steensgaardDirect (nVars : ℕ) (stmts : List PointsToStmt) : SteensgaardState :=
  stmts.foldl (SteensgaardState.step nVars) { uf := mkSingletonUF nVars, pts := fun _ ↦ ∅ }

/-- `ufUnionD` leaves the canonical root of every element outside the two merged classes
unchanged. -/
private theorem ufUnionD_rootD_unchanged {uf : Batteries.UnionFind} {x y i : ℕ}
    (hx : x < uf.size) (hy : y < uf.size)
    (h1 : uf.rootD i ≠ uf.rootD x) (h2 : uf.rootD i ≠ uf.rootD y) :
    (ufUnionD uf x y).rootD i = uf.rootD i := by
  have hdef : ufUnionD uf x y = uf.union ⟨x, hx⟩ ⟨y, hy⟩ :=
    ufUnionD_eq_union hx hy
  rw [hdef, Batteries.UnionFind.union]
  set f1 := uf.find ⟨x, hx⟩
  have hy1 : y < f1.1.size := by rw [Batteries.UnionFind.find_size]; exact hy
  set f2 := f1.1.find ⟨y, hy1⟩
  have hr1 : ∀ z, f1.1.rootD z = uf.rootD z := fun z ↦
    Batteries.UnionFind.find_root_1 uf ⟨x, hx⟩ z
  have hr2 : ∀ z, f2.1.rootD z = uf.rootD z := fun z ↦
    (Batteries.UnionFind.find_root_1 f1.1 ⟨y, hy1⟩ z).trans (hr1 z)
  have hx_eq : f1.2.1.1 = uf.rootD x := by
    simp [f1, Batteries.UnionFind.rootD, hx]
  have hy_eq : f2.2.1.1 = uf.rootD y := by
    have h2 : f2.2.1.1 = f1.1.rootD y := by simp [f2, Batteries.UnionFind.rootD, hy1]
    exact h2.trans (hr1 y)
  have hxr : f2.1.parent f1.2.1.1 = f1.2.1.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hr2, hx_eq, Batteries.UnionFind.rootD_rootD]
  have hyr : f2.1.parent f2.2.1.1 = f2.2.1.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hr2, hy_eq, Batteries.UnionFind.rootD_rootD]
  have hf1_lt : f1.2.1.1 < f2.1.size := Nat.lt_of_lt_of_eq f1.2.1.2 f2.2.2.symm
  obtain ⟨r, _, hlink⟩ := Batteries.UnionFind.root_link (self := f2.1)
    (x := ⟨f1.2.1.1, hf1_lt⟩) (y := f2.2.1) hxr hyr
  have hi := hlink i
  have hcond : ¬ (f2.1.rootD i = f1.2.1.1 ∨ f2.1.rootD i = f2.2.1.1) := by
    rw [hr2 i, hx_eq, hy_eq]; push Not; exact ⟨h1, h2⟩
  rw [ite_eq_right (fun h ↦ False.elim (hcond h)), hr2 i] at hi
  exact hi

/-- Equivalence of the direct union-find Steensgaard algorithm (`main.tex:608-616`) with the
RHL Steensgaard theory (`main.tex:618-622`): after scanning an arbitrarily interleaved sequence
`stmts` of allocation and assignment statements, an object `e` lies in the points-to set of `y`'s
canonical representative iff `(y, e)` belongs to the strongly free RHL model
`steensgaardFreeModel`. -/
theorem steensgaardDirect_iff_rhl (nVars : ℕ) (stmts : List PointsToStmt)
    (y : Fin nVars) (e : ℕ) :
    e ∈ (steensgaardDirect nVars stmts).pts
      ((steensgaardDirect nVars stmts).uf.rootD y.1) ↔
      pointsToTuple
        (M := steensgaardFreeModel
          (fun (v : Fin nVars) (obj : ℕ) ↦ PointsToStmt.alloc v.1 obj ∈ stmts)
          (fun (u v : Fin nVars) ↦ PointsToStmt.assign u.1 v.1 ∈ stmts))
        (Quot.mk (fun (u v : Fin nVars) ↦ PointsToStmt.assign u.1 v.1 ∈ stmts) y) e ∈
        (steensgaardFreeModel
          (fun (v : Fin nVars) (obj : ℕ) ↦ PointsToStmt.alloc v.1 obj ∈ stmts)
          (fun (u v : Fin nVars) ↦ PointsToStmt.assign u.1 v.1 ∈ stmts)).interp .pointsTo := by
  let st₀ : SteensgaardState := { uf := mkSingletonUF nVars, pts := fun _ ↦ ∅ }
  have hinv : ∀ (rest seen : List PointsToStmt) (acc : SteensgaardState),
      acc.uf.size = nVars →
      (∀ a b : Fin nVars, acc.uf.rootD a.1 = acc.uf.rootD b.1 ↔
        Relation.EqvGen (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen) a b) →
      (∀ (v : Fin nVars) (obj : ℕ),
        obj ∈ acc.pts (acc.uf.rootD v.1) ↔
          ∃ x : Fin nVars,
            Relation.EqvGen (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen) x v ∧
              PointsToStmt.alloc x.1 obj ∈ seen) →
      (rest.foldl (SteensgaardState.step nVars) acc).uf.size = nVars ∧
      (∀ a b : Fin nVars,
        (rest.foldl (SteensgaardState.step nVars) acc).uf.rootD a.1 =
          (rest.foldl (SteensgaardState.step nVars) acc).uf.rootD b.1 ↔
            Relation.EqvGen
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ rest ++ seen) a b) ∧
      (∀ (v : Fin nVars) (obj : ℕ),
        obj ∈ (rest.foldl (SteensgaardState.step nVars) acc).pts
            ((rest.foldl (SteensgaardState.step nVars) acc).uf.rootD v.1) ↔
          ∃ x : Fin nVars,
            Relation.EqvGen
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ rest ++ seen) x v ∧
              PointsToStmt.alloc x.1 obj ∈ rest ++ seen) := by
    intro rest
    induction rest with
    | nil =>
      intro seen acc hsz heqv hpts
      exact ⟨hsz, heqv, hpts⟩
    | cons s tail ih =>
      intro seen acc hsz heqv hpts
      simp only [List.foldl_cons]
      have hperm_assign : ∀ u v : Fin nVars,
          (PointsToStmt.assign u.1 v.1 ∈ tail ++ s :: seen) ↔
            (PointsToStmt.assign u.1 v.1 ∈ (s :: tail) ++ seen) := by
        intro u v; simp only [List.mem_append, List.mem_cons]; tauto
      have hperm_alloc : ∀ (x : Fin nVars) (obj : ℕ),
          (PointsToStmt.alloc x.1 obj ∈ tail ++ s :: seen) ↔
            (PointsToStmt.alloc x.1 obj ∈ (s :: tail) ++ seen) := by
        intro x obj; simp only [List.mem_append, List.mem_cons]; tauto
      cases s with
      | alloc p1 p2 =>
        let seen' := PointsToStmt.alloc p1 p2 :: seen
        have hassign_eq : (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen') =
            (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen) := by
          funext u v; apply propext; simp [seen']
        have hrec : ∀ acc',
            acc'.uf.size = nVars →
            (∀ a b : Fin nVars, acc'.uf.rootD a.1 = acc'.uf.rootD b.1 ↔
              Relation.EqvGen
                (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen') a b) →
            (∀ (v : Fin nVars) (obj : ℕ),
              obj ∈ acc'.pts (acc'.uf.rootD v.1) ↔
                ∃ x : Fin nVars,
                  Relation.EqvGen
                    (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen') x v ∧
                    PointsToStmt.alloc x.1 obj ∈ seen') →
            (tail.foldl (SteensgaardState.step nVars) acc').uf.size = nVars ∧
            (∀ a b : Fin nVars,
              (tail.foldl (SteensgaardState.step nVars) acc').uf.rootD a.1 =
                (tail.foldl (SteensgaardState.step nVars) acc').uf.rootD b.1 ↔
                  Relation.EqvGen
                    (fun u v : Fin nVars ↦
                      PointsToStmt.assign u.1 v.1 ∈ (PointsToStmt.alloc p1 p2 :: tail) ++ seen)
                    a b) ∧
            (∀ (v : Fin nVars) (obj : ℕ),
              obj ∈ (tail.foldl (SteensgaardState.step nVars) acc').pts
                  ((tail.foldl (SteensgaardState.step nVars) acc').uf.rootD v.1) ↔
                ∃ x : Fin nVars,
                  Relation.EqvGen
                    (fun u v : Fin nVars ↦
                      PointsToStmt.assign u.1 v.1 ∈ (PointsToStmt.alloc p1 p2 :: tail) ++ seen)
                    x v ∧
                    PointsToStmt.alloc x.1 obj ∈ (PointsToStmt.alloc p1 p2 :: tail) ++ seen) := by
          intro acc' hsz' heqv' hpts'
          have h := ih seen' acc' hsz' heqv' hpts'
          have hReq :
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ tail ++ seen') =
              (fun u v : Fin nVars ↦
                PointsToStmt.assign u.1 v.1 ∈ (PointsToStmt.alloc p1 p2 :: tail) ++ seen) := by
            funext u v; exact propext (hperm_assign u v)
          refine ⟨h.1, ?_, ?_⟩
          · intro a b; rw [← hReq]; exact h.2.1 a b
          · intro v obj
            rw [h.2.2 v obj, hReq]
            simp only [seen', hperm_alloc]
        by_cases hlt : p1 < nVars
        · have hstep_eq : SteensgaardState.step nVars acc (.alloc p1 p2) = acc.addAlloc p1 p2 := by
            simp [SteensgaardState.step, hlt]
          rw [hstep_eq]
          apply hrec (acc.addAlloc p1 p2) hsz
          · intro a b; rw [hassign_eq]; exact heqv a b
          · intro v obj
            rw [hassign_eq]
            dsimp only [SteensgaardState.addAlloc]
            by_cases hrv : acc.uf.rootD v.1 = acc.uf.rootD p1
            · simp only [hrv, ↓reduceIte, Finset.mem_insert, seen', List.mem_cons]
              rw [← hrv, hpts v obj]
              have hpv : Relation.EqvGen
                  (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen)
                  ⟨p1, hlt⟩ v := (heqv ⟨p1, hlt⟩ v).mp hrv.symm
              constructor
              · rintro (rfl | ⟨x, hxv, hx⟩)
                · exact ⟨⟨p1, hlt⟩, hpv, .inl rfl⟩
                · exact ⟨x, hxv, .inr hx⟩
              · rintro ⟨x, hxv, heq | hx⟩
                · injection heq with _ hp; exact .inl hp
                · exact .inr ⟨x, hxv, hx⟩
            · simp only [hrv, ↓reduceIte, seen', List.mem_cons]
              rw [hpts v obj]
              constructor
              · rintro ⟨x, hxv, hx⟩; exact ⟨x, hxv, .inr hx⟩
              · rintro ⟨x, hxv, heq | hx⟩
                · have hx1 : x.1 = p1 := by injection heq
                  have heq_root : acc.uf.rootD v.1 = acc.uf.rootD p1 :=
                    ((heqv v x).mpr hxv.symm).trans (congrArg acc.uf.rootD hx1)
                  exact False.elim (hrv heq_root)
                · exact ⟨x, hxv, hx⟩
        · have hstep_eq : SteensgaardState.step nVars acc (.alloc p1 p2) = acc := by
            simp [SteensgaardState.step, hlt]
          rw [hstep_eq]
          apply hrec acc hsz
          · intro a b; rw [hassign_eq]; exact heqv a b
          · intro v obj
            rw [hassign_eq, hpts v obj]
            simp only [seen', List.mem_cons]
            constructor
            · rintro ⟨x, hxv, hx⟩; exact ⟨x, hxv, .inr hx⟩
            · rintro ⟨x, hxv, heq | hx⟩
              · have hx1 : x.1 = p1 := by injection heq
                exact False.elim (hlt (hx1 ▸ x.2))
              · exact ⟨x, hxv, hx⟩
      | assign p1 p2 =>
        let seen' := PointsToStmt.assign p1 p2 :: seen
        by_cases hlt : p1 < nVars ∧ p2 < nVars
        · let a₀ : Fin nVars := ⟨p1, hlt.1⟩
          let b₀ : Fin nVars := ⟨p2, hlt.2⟩
          let R₀ : Fin nVars → Fin nVars → Prop :=
            fun u v ↦ PointsToStmt.assign u.1 v.1 ∈ seen
          let R₁ : Fin nVars → Fin nVars → Prop :=
            fun u v ↦ R₀ u v ∨ (u = a₀ ∧ v = b₀)
          have hR₁_eq :
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen') = R₁ := by
            funext u v; apply propext
            simp only [seen', List.mem_cons, PointsToStmt.assign.injEq, R₁, R₀, a₀, b₀,
              Fin.ext_iff]
            tauto
          have hstep_eq :
              SteensgaardState.step nVars acc (.assign p1 p2) = acc.addAssign p1 p2 := by
            simp [SteensgaardState.step, hlt]
          rw [hstep_eq]
          have hsz1 : (acc.addAssign p1 p2).uf.size = nVars :=
            (ufUnionD_size acc.uf p1 p2).trans hsz
          have hlt1 : p1 < acc.uf.size := by rw [hsz]; exact hlt.1
          have hlt2 : p2 < acc.uf.size := by rw [hsz]; exact hlt.2
          have hmono : ∀ {u v : Fin nVars}, Relation.EqvGen R₀ u v → Relation.EqvGen R₁ u v := by
            intro u v h
            induction h with
            | rel a b hab => exact .rel a b (.inl hab)
            | refl a => exact .refl a
            | symm _ _ _ ih => exact .symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
          have heqv1 : ∀ a b : Fin nVars,
              (acc.addAssign p1 p2).uf.rootD a.1 = (acc.addAssign p1 p2).uf.rootD b.1 ↔
                Relation.EqvGen R₁ a b := by
            intro a b
            change (ufUnionD acc.uf p1 p2).Equiv a.1 b.1 ↔ Relation.EqvGen R₁ a b
            constructor
            · intro h
              rw [ufUnionD_equiv hlt1 hlt2] at h
              rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact hmono ((heqv a b).mp h)
              · exact .trans _ _ _ (hmono ((heqv a a₀).mp ha))
                  (.trans _ _ _ (.rel a₀ b₀ (.inr ⟨rfl, rfl⟩)) (hmono ((heqv b₀ b).mp hb)))
              · exact .trans _ _ _ (hmono ((heqv a b₀).mp ha))
                  (.trans _ _ _ (.symm _ _ (.rel a₀ b₀ (.inr ⟨rfl, rfl⟩)))
                    (hmono ((heqv a₀ b).mp hb)))
            · intro h
              induction h with
              | rel u v huv =>
                rw [ufUnionD_equiv hlt1 hlt2]
                rcases huv with huv | ⟨rfl, rfl⟩
                · exact .inl ((heqv u v).mpr (.rel u v huv))
                · exact .inr (.inl ⟨rfl, rfl⟩)
              | refl u => rfl
              | symm _ _ _ ihh => exact ihh.symm
              | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          have hpts1 : ∀ (v : Fin nVars) (obj : ℕ),
              obj ∈ (acc.addAssign p1 p2).pts ((acc.addAssign p1 p2).uf.rootD v.1) ↔
                ∃ x : Fin nVars, Relation.EqvGen R₁ x v ∧ PointsToStmt.alloc x.1 obj ∈ seen' := by
            intro v obj
            have halloc_eq : ∀ x : Fin nVars,
                (PointsToStmt.alloc x.1 obj ∈ seen') ↔
                  (PointsToStmt.alloc x.1 obj ∈ seen) := fun x ↦
              ⟨fun h ↦ by
                rcases List.mem_cons.mp h with h | h
                · cases h
                · exact h,
                fun h ↦ List.mem_cons_of_mem _ h⟩
            simp only [halloc_eq]
            dsimp only [SteensgaardState.addAssign]
            have hmerge : (ufUnionD acc.uf p1 p2).rootD p1 = (ufUnionD acc.uf p1 p2).rootD p2 :=
              (heqv1 a₀ b₀).mpr (.rel a₀ b₀ (.inr ⟨rfl, rfl⟩))
            by_cases hrv : (ufUnionD acc.uf p1 p2).rootD v.1 = (ufUnionD acc.uf p1 p2).rootD p1
            · simp only [hrv, ↓reduceIte, Finset.mem_union]
              rw [hpts a₀ obj, hpts b₀ obj]
              have hva : Relation.EqvGen R₁ v a₀ := (heqv1 v a₀).mp hrv
              have hvb : Relation.EqvGen R₁ v b₀ :=
                .trans _ _ _ hva (.rel a₀ b₀ (.inr ⟨rfl, rfl⟩))
              constructor
              · rintro (⟨x, hxa, hal⟩ | ⟨x, hxb, hal⟩)
                · exact ⟨x, .trans _ _ _ (hmono hxa) (.symm _ _ hva), hal⟩
                · exact ⟨x, .trans _ _ _ (hmono hxb) (.symm _ _ hvb), hal⟩
              · rintro ⟨x, hxv, hal⟩
                have hx1 : (ufUnionD acc.uf p1 p2).Equiv x.1 p1 :=
                  ((heqv1 x v).mpr hxv).trans hrv
                have hu := (ufUnionD_equiv (uf := acc.uf) (a := p1) (b := p2)
                  (x := x.1) (y := p1) hlt1 hlt2).mp hx1
                rcases hu with h | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact .inl ⟨x, (heqv x a₀).mp h, hal⟩
                · exact .inl ⟨x, (heqv x a₀).mp h1, hal⟩
                · exact .inr ⟨x, (heqv x b₀).mp h1, hal⟩
            · simp only [hrv, ↓reduceIte]
              have hne_a : acc.uf.rootD v.1 ≠ acc.uf.rootD p1 := fun heq ↦
                hrv ((heqv1 v a₀).mpr (hmono ((heqv v a₀).mp heq)))
              have hne_b : acc.uf.rootD v.1 ≠ acc.uf.rootD p2 := fun heq ↦
                hrv (((heqv1 v b₀).mpr (hmono ((heqv v b₀).mp heq))).trans hmerge.symm)
              rw [ufUnionD_rootD_unchanged hlt1 hlt2 hne_a hne_b, hpts v obj]
              constructor
              · rintro ⟨x, hxv, hal⟩
                exact ⟨x, hmono hxv, hal⟩
              · rintro ⟨x, hxv, hal⟩
                have hxv' : (ufUnionD acc.uf p1 p2).Equiv x.1 v.1 := (heqv1 x v).mpr hxv
                have hu := (ufUnionD_equiv (uf := acc.uf) (a := p1) (b := p2)
                  (x := x.1) (y := v.1) hlt1 hlt2).mp hxv'
                rcases hu with h | ⟨_, h2⟩ | ⟨_, h2⟩
                · exact ⟨x, (heqv x v).mp h, hal⟩
                · exact False.elim (hne_b h2.symm)
                · exact False.elim (hne_a h2.symm)
          have hrec := ih seen' (acc.addAssign p1 p2) hsz1
            (fun a b ↦ by rw [hR₁_eq]; exact heqv1 a b)
            (fun v obj ↦ by rw [hR₁_eq]; exact hpts1 v obj)
          have hReq :
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ tail ++ seen') =
              (fun u v : Fin nVars ↦
                PointsToStmt.assign u.1 v.1 ∈ (PointsToStmt.assign p1 p2 :: tail) ++ seen) := by
            funext u v; exact propext (hperm_assign u v)
          refine ⟨hrec.1, ?_, ?_⟩
          · intro a b; rw [← hReq]; exact hrec.2.1 a b
          · intro v obj
            rw [hrec.2.2 v obj, hReq]
            simp only [seen', hperm_alloc]
        · have hstep_eq : SteensgaardState.step nVars acc (.assign p1 p2) = acc := by
            simp [SteensgaardState.step, hlt]
          rw [hstep_eq]
          have hReq_seen :
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen') =
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ seen) := by
            funext u v; apply propext
            simp only [seen', List.mem_cons, PointsToStmt.assign.injEq]
            constructor
            · rintro (⟨h1, h2⟩ | h)
              · exact False.elim (hlt ⟨h1 ▸ u.2, h2 ▸ v.2⟩)
              · exact h
            · exact .inr
          have hrec := ih seen' acc hsz
            (fun a b ↦ by rw [hReq_seen]; exact heqv a b)
            (fun v obj ↦ by
              rw [hReq_seen, hpts v obj]
              simp only [seen', List.mem_cons]
              constructor
              · rintro ⟨x, hxv, hx⟩; exact ⟨x, hxv, .inr hx⟩
              · rintro ⟨x, hxv, heq | hx⟩
                · cases heq
                · exact ⟨x, hxv, hx⟩)
          have hReq :
              (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ tail ++ seen') =
              (fun u v : Fin nVars ↦
                PointsToStmt.assign u.1 v.1 ∈ (PointsToStmt.assign p1 p2 :: tail) ++ seen) := by
            funext u v; exact propext (hperm_assign u v)
          refine ⟨hrec.1, ?_, ?_⟩
          · intro a b; rw [← hReq]; exact hrec.2.1 a b
          · intro v obj
            rw [hrec.2.2 v obj, hReq]
            simp only [seen', hperm_alloc]
  have hsz0 : st₀.uf.size = nVars := mkSingletonUF_size nVars
  have heqv_false : ∀ {a b : Fin nVars}, Relation.EqvGen (fun _ _ : Fin nVars ↦ False) a b →
      a = b := by
    intro a b h
    induction h with
    | rel _ _ hf => exact False.elim hf
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have heqv0 : ∀ a b : Fin nVars,
      st₀.uf.rootD a.1 = st₀.uf.rootD b.1 ↔
        Relation.EqvGen
          (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ ([] : List PointsToStmt))
          a b := by
    intro a b
    dsimp only [st₀]
    rw [mkSingletonUF_rootD, mkSingletonUF_rootD]
    have hF : (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ ([] : List PointsToStmt)) =
        (fun _ _ : Fin nVars ↦ False) := by funext _ _; simp
    rw [hF]
    constructor
    · intro h; exact Fin.ext h ▸ Relation.EqvGen.refl a
    · intro h; exact congrArg Fin.val (heqv_false h)
  have hpts0 : ∀ (v : Fin nVars) (obj : ℕ),
      obj ∈ st₀.pts (st₀.uf.rootD v.1) ↔
        ∃ x : Fin nVars,
          Relation.EqvGen
            (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ ([] : List PointsToStmt))
            x v ∧ PointsToStmt.alloc x.1 obj ∈ ([] : List PointsToStmt) := by
    intro v obj
    simp [st₀]
  have hfinal := hinv stmts [] st₀ hsz0 heqv0 hpts0
  simp only [List.append_nil] at hfinal
  have hres := hfinal.2.2 y e
  change e ∈ (steensgaardDirect nVars stmts).pts
    ((steensgaardDirect nVars stmts).uf.rootD y.1) ↔ _ at hres
  rw [hres]
  change (∃ x : Fin nVars,
      Relation.EqvGen (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ stmts) x y ∧
        PointsToStmt.alloc x.1 e ∈ stmts) ↔
    ∃ x : Fin nVars,
      Quot.mk (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ stmts) x =
        Quot.mk (fun u v : Fin nVars ↦ PointsToStmt.assign u.1 v.1 ∈ stmts) y ∧
          PointsToStmt.alloc x.1 e ∈ stmts
  constructor
  · rintro ⟨x, hxy, hal⟩; exact ⟨x, Quot.eq.mpr hxy, hal⟩
  · rintro ⟨x, hqx, hal⟩; exact ⟨x, Quot.eq.mp hqx, hal⟩

end Papers.arxiv_2302_05792

end
