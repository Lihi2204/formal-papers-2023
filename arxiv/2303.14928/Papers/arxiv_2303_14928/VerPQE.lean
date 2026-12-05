module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Goldberg, "Verification Of Partial
   Quantifier Elimination", arXiv:2303.14928, https://arxiv.org/abs/2303.14928. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14928.BoundaryPoints
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# The `ChkRed` and `VerPQE` Verification Algorithms

Formalization of Section 3 (`sec:ver_alg`, `main.tex:572-679`) of Eugene Goldberg,
*"Verification Of Partial Quantifier Elimination"* (`arXiv:2303.14928`).

We formalize:
* A sound and complete branching SAT decision procedure `findModelList` / `findModel` over
  arbitrary finite variable sets (`[DecidableEq V]`).
* Soundness of the plugging-clause strategy `PlugCls`, including shortened plugging clauses built
  from a sub-assignment `yStar ⊆ y` (`main.tex:639-647`).
* The redundancy checker `chkRedWith` / `chkRed` (`main.tex:606-648`), proved terminating by
  well-founded recursion on the number of remaining `Y`-subspaces (`≤ 2 ^ |Y|`), and proved sound
  and complete.
* The PQE verifier `verPQEWith` / `verPQE` (`main.tex:580-602`), proved sound and complete for
  `IsPQESolution`.
* The exact `|H| + |G|` SAT-call complexity theorem in the important case where `F` has no
  `Y`-unremovable `G`-boundary points (Subsection 3.3, `ssec:perf`, `main.tex:670-678`).

## Main definitions

* `Papers.arxiv_2303_14928.findModelList`, `Papers.arxiv_2303_14928.findModel`: sound and
  complete SAT solver returning a full satisfying assignment on a given variable domain.
* `Papers.arxiv_2303_14928.IsValidPlugSubassignment`: validity of a (possibly shortened)
  plugging sub-assignment `yStar ⊆ y` (`main.tex:640-647`).
* `Papers.arxiv_2303_14928.remainingSubspaces`: finite set of `Y`-assignments not yet excluded
  by `Plg`, providing the termination measure for `ChkRed`.
* `Papers.arxiv_2303_14928.chkRedLoopWith`, `Papers.arxiv_2303_14928.chkRedWith`,
  `Papers.arxiv_2303_14928.chkRed`, `Papers.arxiv_2303_14928.chkRedSatCalls`: the `ChkRed`
  algorithm and its SAT-call counter.
* `Papers.arxiv_2303_14928.verPQEWith`, `Papers.arxiv_2303_14928.verPQE`,
  `Papers.arxiv_2303_14928.verPQESatCalls`: the `VerPQE` algorithm and its SAT-call counter.

## Main results

* `Papers.arxiv_2303_14928.plugClause_sound`: soundness of shortened plugging clauses.
* `Papers.arxiv_2303_14928.chkRedWith_fst_eq_true_iff`,
  `Papers.arxiv_2303_14928.chkRed_eq_true_iff`: soundness and completeness of `ChkRed`.
* `Papers.arxiv_2303_14928.verPQEWith_fst_eq_true_iff`,
  `Papers.arxiv_2303_14928.verPQE_eq_true_iff`: soundness and completeness of `VerPQE`.
* `Papers.arxiv_2303_14928.verPQESatCalls_eq_card_add_card`: when `H` is a valid PQE solution
  and `F` has no `Y`-unremovable `G`-boundary points, `VerPQE` returns `true` in exactly
  `H.card + G.card` SAT calls.
-/

public section

namespace Papers.arxiv_2303_14928

open Cslib.Logic.PL Cslib.BitString

variable {V : Type*} [DecidableEq V]

/-! ### Branching SAT decision procedure over finite variable sets -/

/-- Branching SAT solver over a list of variables `vs`: recursively fixes each variable to `false`
then `true` via `formulaCofactor`, returning a full satisfying assignment on `vs.toFinset` when
`vs.Nodup` and `formulaVars F ⊆ vs.toFinset`. -/
@[expose]
def findModelList : List V → Formula V → Option (PartialAssignment V)
  | [], F => if ∅ ∈ F then none else some PartialAssignment.empty
  | v :: vs, F =>
    let qFalse : PartialAssignment V := Function.update PartialAssignment.empty v (some false)
    match findModelList vs (formulaCofactor F qFalse) with
    | some p => some (Function.update p v (some false))
    | none =>
      let qTrue : PartialAssignment V := Function.update PartialAssignment.empty v (some true)
      match findModelList vs (formulaCofactor F qTrue) with
      | some p => some (Function.update p v (some true))
      | none => none

/-- Helper: cofactoring by a single-variable assignment `v ↦ b` removes `v` from `formulaVars`.
-/
private theorem mem_vars_cofactor_single {F : Formula V} {v : V} {b : Bool} {vs : List V}
    (hvars : ∀ u ∈ formulaVars F, u ∈ v :: vs) :
    ∀ u ∈ formulaVars (formulaCofactor F
      (Function.update PartialAssignment.empty v (some b))), u ∈ vs := by
  intro u hu
  obtain ⟨huF, hunone⟩ := mem_formulaVars_cofactor hu
  rcases List.mem_cons.1 (hvars u huF) with rfl | huvs
  · simp at hunone
  · exact huvs

/-- Helper: if `findModelList` succeeds on a single-variable branch `v ↦ b`, updating the returned
assignment at `v := some b` yields a full satisfying assignment on `(v :: vs).toFinset`. -/
private theorem findModelList_step_sound {v : V} {vs : List V} {b : Bool} {F : Formula V}
    {p : PartialAssignment V} (hv : v ∉ vs) (hvars : ∀ u ∈ formulaVars F, u ∈ v :: vs)
    (hpFull : IsFullAssignmentOn vs.toFinset p)
    (hpSat : FormulaSat p
      (formulaCofactor F (Function.update PartialAssignment.empty v (some b)))) :
    IsFullAssignmentOn (v :: vs).toFinset (Function.update p v (some b)) ∧
      FormulaSat (Function.update p v (some b)) F := by
  let qvb : PartialAssignment V := Function.update PartialAssignment.empty v (some b)
  let p' : PartialAssignment V := Function.update p v (some b)
  have hp'Full : IsFullAssignmentOn (v :: vs).toFinset p' := by
    refine isFullAssignmentOn_iff.2 fun u ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp [p']
    · simp only [p', Function.update_of_ne huv, List.toFinset_cons, Finset.mem_insert, huv,
        false_or]
      exact isFullAssignmentOn_iff.1 hpFull u
  have hpvNone : p v = none := by
    by_contra hne
    have hsome : (p v).isSome := Option.isSome_iff_ne_none.2 hne
    exact hv (List.mem_toFinset.1 (hpFull.mem_of_isSome hsome))
  have hdomCof : ∀ u ∈ formulaVars (formulaCofactor F qvb), (p u).isSome := fun u hu ↦
    hpFull.isSome_of_mem (List.mem_toFinset.2 (mem_vars_cofactor_single hvars u hu))
  have hdomF : ∀ u ∈ formulaVars F, (p' u).isSome := fun u hu ↦
    hp'Full.isSome_of_mem (List.mem_toFinset.2 (hvars u hu))
  let σ : V → Bool := p.fill (fun _ ↦ false)
  have hσSatCof : (formulaCofactor F qvb).Sat σ :=
    (formulaSat_iff_sat hdomCof (PartialAssignment.agrees_fill p _)).1 hpSat
  have hfillEq : qvb.fill σ = p'.fill (fun _ ↦ false) := by
    funext u
    by_cases huv : u = v
    · subst huv
      simp [qvb, p', PartialAssignment.fill]
    · simp [qvb, p', σ, PartialAssignment.fill, huv]
  have hσ'SatF : F.Sat (p'.fill (fun _ ↦ false)) := by
    rw [← hfillEq]
    exact (sat_formulaCofactor_iff F qvb σ).1 hσSatCof
  exact ⟨hp'Full, (formulaSat_iff_sat hdomF (PartialAssignment.agrees_fill p' _)).2 hσ'SatF⟩

/-- **Soundness of `findModelList`**: if `vs.Nodup`, `formulaVars F ⊆ vs.toFinset`, and
`findModelList vs F = some p`, then `p` is a full assignment on `vs.toFinset` satisfying `F`. -/
theorem findModelList_eq_some {vs : List V} {F : Formula V} {p : PartialAssignment V}
    (hnd : vs.Nodup) (hvars : ∀ u ∈ formulaVars F, u ∈ vs)
    (hres : findModelList vs F = some p) :
    IsFullAssignmentOn vs.toFinset p ∧ FormulaSat p F := by
  induction vs generalizing F p with
  | nil =>
    simp only [findModelList] at hres
    split at hres
    · cases hres
    · rename_i hne
      injection hres with hp
      subst hp
      refine ⟨isFullAssignmentOn_iff.2 fun u ↦ by simp, fun C hC ↦ ?_⟩
      exfalso
      have hCemp : C = ∅ := by
        ext l
        simp only [Finset.notMem_empty, iff_false]
        intro hl
        exact List.not_mem_nil (hvars l.1 (fst_mem_formulaVars hC hl))
      exact hne (hCemp ▸ hC)
  | cons v vs ih =>
    obtain ⟨hv, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [findModelList] at hres
    split at hres
    · rename_i p0 h0
      injection hres with hp
      subst hp
      obtain ⟨hfull0, hsat0⟩ := ih hnd' (mem_vars_cofactor_single hvars) h0
      exact findModelList_step_sound hv hvars hfull0 hsat0
    · split at hres
      · rename_i p1 h1
        injection hres with hp
        subst hp
        obtain ⟨hfull1, hsat1⟩ := ih hnd' (mem_vars_cofactor_single hvars) h1
        exact findModelList_step_sound hv hvars hfull1 hsat1
      · cases hres

/-- **Completeness of `findModelList`**: if `formulaVars F ⊆ vs.toFinset`, then
`findModelList vs F = none` iff `F` is unsatisfiable. -/
theorem findModelList_eq_none_iff {vs : List V} {F : Formula V}
    (hvars : ∀ u ∈ formulaVars F, u ∈ vs) :
    findModelList vs F = none ↔ ¬ Satisfiable F := by
  induction vs generalizing F with
  | nil =>
    simp only [findModelList]
    by_cases hemp : ∅ ∈ F
    · simp only [hemp, ↓reduceIte, true_iff]
      intro hsat
      obtain ⟨σ, hσ⟩ := satisfiable_iff.1 hsat
      exact not_sat_of_empty_mem hemp σ hσ
    · simp only [hemp, ↓reduceIte, reduceCtorEq, false_iff, not_not]
      refine satisfiable_iff.2 ⟨fun _ ↦ false, fun C hC ↦ ?_⟩
      exfalso
      have hCemp : C = ∅ := by
        ext l
        simp only [Finset.notMem_empty, iff_false]
        intro hl
        exact List.not_mem_nil (hvars l.1 (fst_mem_formulaVars hC hl))
      exact hemp (hCemp ▸ hC)
  | cons v vs ih =>
    let qFalse : PartialAssignment V := Function.update PartialAssignment.empty v (some false)
    let qTrue : PartialAssignment V := Function.update PartialAssignment.empty v (some true)
    have hnone_iff : findModelList (v :: vs) F = none ↔
        findModelList vs (formulaCofactor F qFalse) = none ∧
          findModelList vs (formulaCofactor F qTrue) = none := by
      simp only [findModelList]
      cases findModelList vs (formulaCofactor F qFalse) with
      | some _ => simp
      | none =>
        cases findModelList vs (formulaCofactor F qTrue) with
        | some _ => simp
        | none => simp
    rw [hnone_iff, ih (mem_vars_cofactor_single hvars), ih (mem_vars_cofactor_single hvars)]
    rw [satisfiable_formulaCofactor_iff, satisfiable_formulaCofactor_iff, satisfiable_iff]
    simp only [not_exists]
    constructor
    · rintro ⟨hf, ht⟩ σ hFσ
      cases hvσ : σ v
      · refine hf σ ⟨?_, hFσ⟩
        intro u b hu
        by_cases huv : u = v
        · subst huv
          simp only [Function.update_self, Option.some.injEq] at hu
          rw [hvσ, hu]
        · simp [huv] at hu
      · refine ht σ ⟨?_, hFσ⟩
        intro u b hu
        by_cases huv : u = v
        · subst huv
          simp only [Function.update_self, Option.some.injEq] at hu
          rw [hvσ, hu]
        · simp [huv] at hu
    · intro hunsat
      exact ⟨fun σ ⟨_, hFσ⟩ ↦ hunsat σ hFσ, fun σ ⟨_, hFσ⟩ ↦ hunsat σ hFσ⟩

/-- SAT decision procedure over a finite variable domain `D : Finset V`. -/
noncomputable def findModel (D : Finset V) (F : Formula V) : Option (PartialAssignment V) :=
  findModelList D.toList F

/-- Soundness of `findModel`: if `formulaVars F ⊆ D` and `findModel D F = some p`, then `p` is a
full assignment on `D` satisfying `F`. -/
theorem findModel_eq_some {D : Finset V} {F : Formula V} {p : PartialAssignment V}
    (hvars : formulaVars F ⊆ D) (hres : findModel D F = some p) :
    IsFullAssignmentOn D p ∧ FormulaSat p F := by
  have hvars' : ∀ u ∈ formulaVars F, u ∈ D.toList :=
    fun u hu ↦ Finset.mem_toList.2 (hvars hu)
  have h := findModelList_eq_some (Finset.nodup_toList D) hvars' hres
  rwa [Finset.toList_toFinset] at h

/-- Completeness of `findModel`: if `formulaVars F ⊆ D`, then `findModel D F = none` iff `F` is
unsatisfiable. -/
theorem findModel_eq_none_iff {D : Finset V} {F : Formula V} (hvars : formulaVars F ⊆ D) :
    findModel D F = none ↔ ¬ Satisfiable F :=
  findModelList_eq_none_iff fun _ hu ↦ Finset.mem_toList.2 (hvars hu)

/-- If `findModel D F = some p` and `formulaVars F ⊆ D`, then `F` is satisfiable. -/
theorem satisfiable_of_findModel_eq_some {D : Finset V} {F : Formula V} {p : PartialAssignment V}
    (hvars : formulaVars F ⊆ D) (hres : findModel D F = some p) : Satisfiable F := by
  by_contra hunsat
  have hnone := (findModel_eq_none_iff hvars).2 hunsat
  rw [hres] at hnone
  cases hnone

/-! ### Plugging clauses and shortened plugging clauses (`PlugCls`, `main.tex:633-647`) -/

/-- A sub-assignment `yStar ⊆ y` on `Y` is a **valid plugging sub-assignment** for `(F ∧ H)` if
some assignment `xStar` on `X` already satisfies the cofactor `(F ∧ H)_{yStar}`
(`main.tex:640-647`). -/
def IsValidPlugSubassignment (X Y : Finset V) (F H : Formula V)
    (y yStar : PartialAssignment V) : Prop :=
  y.Extends yStar ∧
    IsAssignmentOn Y yStar ∧
    ∃ xStar : PartialAssignment V,
      IsAssignmentOn X xStar ∧ FormulaSat xStar (formulaCofactor (F ∪ H) yStar)

/-- The full assignment `y` itself is always a valid plugging sub-assignment whenever `(F ∧ H)_y`
is satisfiable (`main.tex:639-640`). -/
theorem isValidPlugSubassignment_self {X Y : Finset V} {F H : Formula V}
    {y : PartialAssignment V} (hFH : formulaVars (F ∪ H) ⊆ X ∪ Y)
    (hyFull : IsFullAssignmentOn Y y) (hsat : Satisfiable (formulaCofactor (F ∪ H) y)) :
    IsValidPlugSubassignment X Y F H y y := by
  obtain ⟨τ, hτ, hFHτ⟩ := (satisfiable_formulaCofactor_iff (F ∪ H) y).1 hsat
  let xStar : PartialAssignment V := restrictAssignment X τ
  refine ⟨PartialAssignment.Extends.refl y, hyFull.isAssignmentOn, xStar,
    (isFullAssignmentOn_restrictAssignment X τ).isAssignmentOn, ?_⟩
  have hdomCof : ∀ v ∈ formulaVars (formulaCofactor (F ∪ H) y), (xStar v).isSome := by
    intro v hv
    obtain ⟨hvFH, hvnone⟩ := mem_formulaVars_cofactor hv
    have hvnotY : v ∉ Y := fun hvY ↦ by
      have hsome := hyFull.isSome_of_mem hvY
      simp [hvnone] at hsome
    rcases Finset.mem_union.1 (hFH hvFH) with hvX | hvY
    · exact (isFullAssignmentOn_restrictAssignment X τ).isSome_of_mem hvX
    · exact absurd hvY hvnotY
  rw [formulaSat_iff_sat hdomCof (agrees_restrictAssignment X τ), sat_formulaCofactor_iff,
    PartialAssignment.agrees_iff_fill_eq.1 hτ]
  exact hFHτ

/-- **Soundness of `PlugCls` (`main.tex:640-647`)**: for any valid (possibly shortened) plugging
sub-assignment `yStar ⊆ y`, the plugging clause `D = blockingClause Y yStar` has variables in `Y`,
is falsified by `y`, and every subspace falsifying `D` makes `∃ X [F ∧ H]` true (so every boundary
point excluded by adding `D` to `Plg` is `Y`-unremovable). -/
theorem plugClause_sound {X Y : Finset V} {F H : Formula V}
    {y yStar : PartialAssignment V} (hXY : Disjoint X Y)
    (hvalid : IsValidPlugSubassignment X Y F H y yStar) :
    clauseVars (blockingClause Y yStar) ⊆ Y ∧
      ClauseFalsified y (blockingClause Y yStar) ∧
      ∀ σ : V → Bool, ¬ ({blockingClause Y yStar} : Formula V).Sat σ → ExSat X (F ∪ H) σ := by
  obtain ⟨hyExt, hyStarOn, xStar, hxStarOn, hxStarSat⟩ := hvalid
  refine ⟨clauseVars_blockingClause_subset Y yStar,
    (clauseFalsified_blockingClause Y yStar).of_extends hyExt, ?_⟩
  intro σ hDfals
  have hyStarAg : yStar.Agrees σ := by
    by_contra hnag
    exact hDfals ((sat_singleton_blockingClause_iff hyStarOn σ).2 hnag)
  refine exSat_iff.2 ⟨xStar.fill σ, ?_, ?_⟩
  · intro v hvX
    have hxnone : xStar v = none := by
      by_contra hne
      exact hvX (hxStarOn.mem_of_isSome (Option.isSome_iff_ne_none.2 hne))
    exact PartialAssignment.fill_of_eq_none hxnone σ
  · intro C hC
    by_cases hCsat : ClauseSat yStar C
    · obtain ⟨l, hl, hls⟩ := hCsat
      have hls' : yStar l.1 = some l.2 := literalSat_iff.1 hls
      have hlY : l.1 ∈ Y := hyStarOn.mem_of_isSome (by simp [hls'])
      have hlnotX : l.1 ∉ X := Finset.disjoint_right.1 hXY hlY
      have hxnone : xStar l.1 = none := by
        by_contra hne
        exact hlnotX (hxStarOn.mem_of_isSome (Option.isSome_iff_ne_none.2 hne))
      refine ⟨l, hl, ?_⟩
      rw [PartialAssignment.fill_of_eq_none hxnone σ]
      exact hyStarAg l.1 l.2 hls
    · have hmem : clauseCofactor C yStar ∈ formulaCofactor (F ∪ H) yStar :=
        mem_formulaCofactor.2 ⟨C, hC, hCsat, rfl⟩
      obtain ⟨l, hl, hls⟩ := hxStarSat _ hmem
      exact ⟨l, (mem_clauseCofactor.1 hl).1, PartialAssignment.fill_of_eq_some hls σ⟩

/-! ### Termination measure and `ChkRed` (`main.tex:606-648`) -/

/-- Extend a Boolean assignment on a finite set `Y` to all variables by setting variables outside
`Y` to `false`. -/
@[expose]
def extendFromFinset (Y : Finset V) (f : Y → Bool) : V → Bool :=
  fun v ↦ if hv : v ∈ Y then f ⟨v, hv⟩ else false

/-- The finite set of full assignments to `Y` that still satisfy the plugging formula `Plg`. -/
@[expose]
def remainingSubspaces (Y : Finset V) (Plg : Formula V) : Finset (Y → Bool) :=
  Finset.univ.filter fun f ↦ Plg.Sat (extendFromFinset Y f)

/-- Adding a plugging clause `D` falsified by a remaining `Y`-assignment strictly decreases the
number of remaining `Y`-subspaces. -/
theorem card_remainingSubspaces_insert_lt {Y : Finset V} {Plg : Formula V} {D : SetClause V}
    {f : Y → Bool} (hfPlg : Plg.Sat (extendFromFinset Y f))
    (hfD : ¬ ({D} : Formula V).Sat (extendFromFinset Y f)) :
    (remainingSubspaces Y (insert D Plg)).card < (remainingSubspaces Y Plg).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro g hg
    simp only [remainingSubspaces, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact (sat_insert_iff D Plg _).1 hg |>.2
  · intro heq
    have hfmem : f ∈ remainingSubspaces Y Plg := by
      simp [remainingSubspaces, hfPlg]
    rw [← heq] at hfmem
    simp only [remainingSubspaces, Finset.mem_filter, Finset.mem_univ, true_and] at hfmem
    have hDsat : ({D} : Formula V).Sat (extendFromFinset Y f) := fun C hC ↦
      (Finset.mem_singleton.1 hC) ▸ (sat_insert_iff D Plg _).1 hfmem |>.1
    exact hfD hDsat

/-- The cardinality of `remainingSubspaces Y Plg` is always at most `2 ^ Y.card`. -/
theorem card_remainingSubspaces_le (Y : Finset V) (Plg : Formula V) :
    (remainingSubspaces Y Plg).card ≤ 2 ^ Y.card := by
  calc
    (remainingSubspaces Y Plg).card ≤ (Finset.univ : Finset (Y → Bool)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = Fintype.card (Y → Bool) := Finset.card_univ
    _ = 2 ^ Y.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- The main loop of `ChkRed` (`main.tex:617-647`), parameterized by a plugging sub-assignment
strategy `plug`, returning `(isRedundant, satCalls)` and terminating by well-founded recursion on
`(remainingSubspaces Y Plg).card`. -/
noncomputable def chkRedLoopWith (X Y : Finset V) (F H : Formula V) (C : SetClause V)
    (plug : PartialAssignment V → PartialAssignment V) (Plg : Formula V) : Bool × ℕ :=
  match findModel (X ∪ Y) (Plg ∪ (F \ {C}) ∪ H ∪ negClause C) with
  | none => (true, 1)
  | some p =>
    let y := p.unassign X
    match findModel X (formulaCofactor (F ∪ H) y) with
    | none => (false, 2)
    | some _ =>
      let D := blockingClause Y (plug y)
      if hdec : (remainingSubspaces Y (insert D Plg)).card < (remainingSubspaces Y Plg).card then
        let res := chkRedLoopWith X Y F H C plug (insert D Plg)
        (res.1, res.2 + 2)
      else
        (false, 2)
termination_by (remainingSubspaces Y Plg).card

/-- **`ChkRed` (`main.tex:606-648`)** with an arbitrary plugging strategy `plug`, returning
`(isRedundant, satCalls)`. Computes `Y := (formulaVars F ∪ formulaVars H) \ X` (line 1),
initializes `Plg := ∅` (line 2), and runs `chkRedLoopWith`. -/
noncomputable def chkRedWith (X : Finset V) (F H : Formula V) (C : SetClause V)
    (plug : PartialAssignment V → PartialAssignment V) : Bool × ℕ :=
  let Y := (formulaVars F ∪ formulaVars H) \ X
  chkRedLoopWith X Y F H C plug ∅

/-- **`ChkRed` (`main.tex:606-648`)** using the canonical full plugging clause (`plug := id`). -/
noncomputable def chkRed (X : Finset V) (F H : Formula V) (C : SetClause V) : Bool :=
  (chkRedWith X F H C id).1

/-- Number of SAT checks performed by `chkRed`. -/
noncomputable def chkRedSatCalls (X : Finset V) (F H : Formula V) (C : SetClause V) : ℕ :=
  (chkRedWith X F H C id).2

/-- Helper: `extendFromFinset Y` from `y = p.unassign X` agrees with `p` on all of `Y`. -/
private theorem sat_extendFromFinset_of_formulaSat {X Y : Finset V} {Plg : Formula V}
    {p : PartialAssignment V} (hPlgVars : formulaVars Plg ⊆ Y)
    (hpFull : IsFullAssignmentOn (X ∪ Y) p) (hpSat : FormulaSat p Plg) :
    Plg.Sat (extendFromFinset Y fun v : Y ↦ (p v.1).getD false) := by
  let f : Y → Bool := fun v ↦ (p v.1).getD false
  let σ : V → Bool := p.fill (fun _ ↦ false)
  have hdom : ∀ v ∈ formulaVars Plg, (p v).isSome :=
    fun v hv ↦ hpFull.isSome_of_mem (Finset.mem_union_right X (hPlgVars hv))
  have hσSat : Plg.Sat σ := (formulaSat_iff_sat hdom (PartialAssignment.agrees_fill p _)).1 hpSat
  refine (sat_congr fun v hv ↦ ?_).1 hσSat
  have hvY : v ∈ Y := hPlgVars hv
  simp [σ, PartialAssignment.fill, extendFromFinset, hvY]

/-- Helper: if `ClauseFalsified (p.unassign X) D` and `clauseVars D ⊆ Y`, then `extendFromFinset Y`
from `p` falsifies `{D}`. -/
private theorem not_sat_singleton_extendFromFinset {X Y : Finset V} {D : SetClause V}
    {p : PartialAssignment V} (hXY : Disjoint X Y) (hDvars : clauseVars D ⊆ Y)
    (hDfals : ClauseFalsified (p.unassign X) D) :
    ¬ ({D} : Formula V).Sat (extendFromFinset Y fun v : Y ↦ (p v.1).getD false) := by
  intro hsat
  obtain ⟨l, hl, hlEq⟩ := hsat D (Finset.mem_singleton_self D)
  have hlY : l.1 ∈ Y := hDvars (mem_clauseVars.2 ⟨l.2, hl⟩)
  have hlnotX : l.1 ∉ X := Finset.disjoint_right.1 hXY hlY
  have hfl : p.unassign X l.1 = some !l.2 := hDfals l hl
  simp only [PartialAssignment.unassign_of_notMem hlnotX] at hfl
  simp only [extendFromFinset, hlY, ↓reduceDIte, hfl, Option.getD_some] at hlEq
  cases hl2 : l.2 <;> simp [hl2] at hlEq

/-- **Soundness and completeness of `chkRedLoopWith`**: under the loop invariant on `Plg` and a
valid plugging strategy `plug`, `chkRedLoopWith` returns `true` iff `{C}` is redundant in
`∃ X [F ∧ H]`. -/
theorem chkRedLoopWith_fst_eq_true_iff {X Y : Finset V} {F H : Formula V} {C : SetClause V}
    {plug : PartialAssignment V → PartialAssignment V} {Plg : Formula V}
    (hXY : Disjoint X Y) (hF : formulaVars F ⊆ X ∪ Y) (hH : formulaVars H ⊆ Y)
    (hCF : C ∈ F) (hCq : IsQuantifiedClause X C)
    (hplug : ∀ y, IsFullAssignmentOn Y y → Satisfiable (formulaCofactor (F ∪ H) y) →
      IsValidPlugSubassignment X Y F H y (plug y))
    (hPlgVars : formulaVars Plg ⊆ Y)
    (hPlgSound : ∀ σ : V → Bool, ¬ Plg.Sat σ → ExSat X (F ∪ H) σ) :
    (chkRedLoopWith X Y F H C plug Plg).1 = true ↔ IsRedundant X (F ∪ H) {C} := by
  induction hn : (remainingSubspaces Y Plg).card using Nat.strong_induction_on
      generalizing Plg with
  | _ n ih =>
    have hHX : Disjoint (formulaVars H) X := Finset.disjoint_of_subset_left hH hXY.symm
    have hCnotH : C ∉ H := notMem_of_isQuantifiedClause hHX hCq
    have hFHvars : formulaVars (F ∪ H) ⊆ X ∪ Y := by
      rw [formulaVars_union]
      exact Finset.union_subset hF (hH.trans Finset.subset_union_right)
    have hCvars : clauseVars C ⊆ X ∪ Y := by
      rw [← formulaVars_singleton]
      exact (formulaVars_subset_of_subset (Finset.singleton_subset_iff.2 hCF)).trans hF
    have hQvars : formulaVars (Plg ∪ (F \ {C}) ∪ H ∪ negClause C) ⊆ X ∪ Y := by
      simp only [formulaVars_union, formulaVars_negClause]
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) hCvars
      · exact hPlgVars.trans Finset.subset_union_right
      · exact (formulaVars_sdiff_subset F {C}).trans hF
      · exact hH.trans Finset.subset_union_right
    have hsdiffFH : (F ∪ H) \ {C} = (F \ {C}) ∪ H := by
      ext D
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hDF | hDH, hDC⟩
        · exact Or.inl ⟨hDF, hDC⟩
        · exact Or.inr hDH
      · rintro (⟨hDF, hDC⟩ | hDH)
        · exact ⟨Or.inl hDF, hDC⟩
        · exact ⟨Or.inr hDH, fun hDC ↦ hCnotH (hDC ▸ hDH)⟩
    have hCFH : ({C} : Formula V) ⊆ F ∪ H :=
      Finset.singleton_subset_iff.2 (Finset.mem_union_left H hCF)
    rw [chkRedLoopWith]
    cases hfind1 : findModel (X ∪ Y) (Plg ∪ (F \ {C}) ∪ H ∪ negClause C) with
    | none =>
      simp only [true_iff]
      rw [isRedundant_iff_forall_boundaryPointOn_unremovable hFHvars hCFH]
      intro p hbp
      have hbp' := isBoundaryPointOn_singleton_iff.1 hbp
      rw [hsdiffFH] at hbp'
      let σ : V → Bool := p.fill (fun _ ↦ false)
      have hag : p.Agrees σ := PartialAssignment.agrees_fill p _
      have hdomBody : ∀ v ∈ formulaVars ((F \ {C}) ∪ H ∪ negClause C), (p v).isSome := by
        intro v hv
        apply hbp'.1.isSome_of_mem
        simp only [formulaVars_union, formulaVars_negClause] at hv
        rcases Finset.mem_union.1 hv with hv1 | hvC
        · rcases Finset.mem_union.1 hv1 with hvFC | hvH
          · exact hF (formulaVars_sdiff_subset F {C} hvFC)
          · exact Finset.mem_union_right X (hH hvH)
        · exact hCvars hvC
      have hsatBody : ((F \ {C}) ∪ H ∪ negClause C).Sat σ :=
        (formulaSat_iff_sat hdomBody hag).1 hbp'.2
      have hunsatQ : ¬ Satisfiable (Plg ∪ (F \ {C}) ∪ H ∪ negClause C) :=
        (findModel_eq_none_iff hQvars).1 hfind1
      have hnotPlg : ¬ Plg.Sat σ := by
        intro hPlgσ
        apply hunsatQ
        refine satisfiable_iff.2 ⟨σ, ?_⟩
        simp only [sat_union_iff] at hsatBody ⊢
        exact ⟨⟨⟨hPlgσ, hsatBody.1.1⟩, hsatBody.1.2⟩, hsatBody.2⟩
      exact (isYUnremovable_iff_exSat hFHvars hbp'.1 hag).2 (hPlgSound σ hnotPlg)
    | some p =>
      obtain ⟨hpFull, hpSatQ⟩ := findModel_eq_some hQvars hfind1
      simp only [formulaSat_union_iff] at hpSatQ
      have hbp : IsBoundaryPointOn (X ∪ Y) (F ∪ H) {C} p := by
        rw [isBoundaryPointOn_singleton_iff, hsdiffFH]
        refine ⟨hpFull, ?_⟩
        simp only [formulaSat_union_iff]
        exact ⟨⟨hpSatQ.1.1.2, hpSatQ.1.2⟩, hpSatQ.2⟩
      let y := p.unassign X
      have hyFull : IsFullAssignmentOn Y y := isFullAssignmentOn_unassign hXY hpFull
      have hCofVars : formulaVars (formulaCofactor (F ∪ H) y) ⊆ X := by
        intro v hv
        obtain ⟨hvFH, hvnone⟩ := mem_formulaVars_cofactor hv
        rcases Finset.mem_union.1 (hFHvars hvFH) with hvX | hvY
        · exact hvX
        · exfalso
          have hsome := hyFull.isSome_of_mem hvY
          simp [hvnone] at hsome
      dsimp only
      cases hfind2 : findModel X (formulaCofactor (F ∪ H) (p.unassign X)) with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rw [isRedundant_iff_forall_boundaryPointOn_unremovable hFHvars hCFH]
        intro hall
        have hunrem : IsYUnremovable X (F ∪ H) p := hall p hbp
        exact (findModel_eq_none_iff hCofVars).1 hfind2 (isYUnremovable_iff.1 hunrem)
      | some xModel =>
        have hsatCof : Satisfiable (formulaCofactor (F ∪ H) y) :=
          satisfiable_of_findModel_eq_some hCofVars hfind2
        have hvalid := hplug y hyFull hsatCof
        obtain ⟨hDvars, hDfals, hDsound⟩ := plugClause_sound hXY hvalid
        let D := blockingClause Y (plug y)
        let f : Y → Bool := fun v ↦ (p v.1).getD false
        have hfPlg : Plg.Sat (extendFromFinset Y f) :=
          sat_extendFromFinset_of_formulaSat hPlgVars hpFull hpSatQ.1.1.1
        have hfD : ¬ ({D} : Formula V).Sat (extendFromFinset Y f) :=
          not_sat_singleton_extendFromFinset hXY hDvars hDfals
        have hdec : (remainingSubspaces Y (insert D Plg)).card <
            (remainingSubspaces Y Plg).card :=
          card_remainingSubspaces_insert_lt hfPlg hfD
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hdec)]
        have hPlgVars' : formulaVars (insert D Plg) ⊆ Y := by
          rw [formulaVars_insert]
          exact Finset.union_subset hDvars hPlgVars
        have hPlgSound' : ∀ σ : V → Bool, ¬ (insert D Plg).Sat σ → ExSat X (F ∪ H) σ := by
          intro σ hnot
          by_cases hPlgσ : Plg.Sat σ
          · apply hDsound σ
            intro hDσ
            exact hnot ((sat_insert_iff D Plg σ).2 ⟨hDσ D (Finset.mem_singleton_self D), hPlgσ⟩)
          · exact hPlgSound σ hPlgσ
        exact ih _ (hn ▸ hdec) hPlgVars' hPlgSound' rfl

/-- Iteration/SAT-call upper bound for `chkRedLoopWith`: at most
`2 * (remainingSubspaces Y Plg).card + 2` SAT calls (and hence at most `2 * 2 ^ Y.card + 2`
total SAT calls). -/
theorem chkRedLoopWith_snd_le (X Y : Finset V) (F H : Formula V) (C : SetClause V)
    (plug : PartialAssignment V → PartialAssignment V) (Plg : Formula V) :
    (chkRedLoopWith X Y F H C plug Plg).2 ≤ 2 * (remainingSubspaces Y Plg).card + 2 := by
  induction hn : (remainingSubspaces Y Plg).card using Nat.strong_induction_on
      generalizing Plg with
  | _ n ih =>
    rw [chkRedLoopWith]
    cases findModel (X ∪ Y) (Plg ∪ (F \ {C}) ∪ H ∪ negClause C) with
    | none => simp
    | some p =>
      dsimp only
      cases findModel X (formulaCofactor (F ∪ H) (p.unassign X)) with
      | none => simp
      | some _ =>
        dsimp only
        split
        · rename_i hdec
          have hsub := ih _ (hn ▸ hdec) _ rfl
          dsimp only
          omega
        · simp

/-- Exponential upper bound on SAT calls of `chkRed`: at most `2 * 2 ^ |Y| + 2` SAT checks, where
`Y = (formulaVars F ∪ formulaVars H) \ X`. -/
theorem chkRedSatCalls_le (X : Finset V) (F H : Formula V) (C : SetClause V) :
    chkRedSatCalls X F H C ≤ 2 * 2 ^ ((formulaVars F ∪ formulaVars H) \ X).card + 2 := by
  have h1 := chkRedLoopWith_snd_le X ((formulaVars F ∪ formulaVars H) \ X) F H C id ∅
  have h2 := card_remainingSubspaces_le ((formulaVars F ∪ formulaVars H) \ X) ∅
  change (chkRedLoopWith X ((formulaVars F ∪ formulaVars H) \ X) F H C id ∅).2 ≤ _
  omega

/-- **Soundness and completeness of `chkRedWith`** (`main.tex:606-648`) for any valid plugging
strategy `plug`. -/
theorem chkRedWith_fst_eq_true_iff {X : Finset V} {F H : Formula V} {C : SetClause V}
    {plug : PartialAssignment V → PartialAssignment V}
    (hH : Disjoint (formulaVars H) X) (hCF : C ∈ F) (hCq : IsQuantifiedClause X C)
    (hplug : ∀ y, IsFullAssignmentOn ((formulaVars F ∪ formulaVars H) \ X) y →
      Satisfiable (formulaCofactor (F ∪ H) y) →
      IsValidPlugSubassignment X ((formulaVars F ∪ formulaVars H) \ X) F H y (plug y)) :
    (chkRedWith X F H C plug).1 = true ↔ IsRedundant X (F ∪ H) {C} := by
  let Y := (formulaVars F ∪ formulaVars H) \ X
  have hXY : Disjoint X Y := Finset.disjoint_sdiff
  have hF : formulaVars F ⊆ X ∪ Y := by
    intro v hv
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left Y hvX
    · exact Finset.mem_union_right X (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hv, hvX⟩)
  have hHY : formulaVars H ⊆ Y := fun v hv ↦
    Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hv, Finset.disjoint_left.1 hH hv⟩
  have hPlgVars : formulaVars (∅ : Formula V) ⊆ Y := by simp
  have hPlgSound : ∀ σ : V → Bool, ¬ (∅ : Formula V).Sat σ → ExSat X (F ∪ H) σ :=
    fun σ h ↦ absurd (sat_empty σ) h
  exact chkRedLoopWith_fst_eq_true_iff hXY hF hHY hCF hCq hplug hPlgVars hPlgSound

/-- **Soundness and completeness of `chkRed`** (`main.tex:606-648`). -/
theorem chkRed_eq_true_iff {X : Finset V} {F H : Formula V} {C : SetClause V}
    (hH : Disjoint (formulaVars H) X) (hCF : C ∈ F) (hCq : IsQuantifiedClause X C) :
    chkRed X F H C = true ↔ IsRedundant X (F ∪ H) {C} := by
  let Y := (formulaVars F ∪ formulaVars H) \ X
  have hXY : Disjoint X Y := Finset.disjoint_sdiff
  have hFH : formulaVars (F ∪ H) ⊆ X ∪ Y := by
    rw [formulaVars_union]
    intro v hv
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left Y hvX
    · exact Finset.mem_union_right X (Finset.mem_sdiff.2 ⟨hv, hvX⟩)
  exact chkRedWith_fst_eq_true_iff hH hCF hCq fun y hyFull hsat ↦
    isValidPlugSubassignment_self hFH hyFull hsat

/-- Fast-path lemma for `chkRedWith` (`main.tex:674-677`): if `(F \ {C}) ∧ H ∧ \overline{C}` is
unsatisfiable, then `chkRedWith` returns `(true, 1)` on its very first SAT check. -/
theorem chkRedWith_eq_true_one_of_not_satisfiable {X : Finset V} {F H : Formula V}
    {C : SetClause V} {plug : PartialAssignment V → PartialAssignment V}
    (hCF : C ∈ F) (hunsat : ¬ Satisfiable ((F \ {C}) ∪ H ∪ negClause C)) :
    chkRedWith X F H C plug = (true, 1) := by
  let Y := (formulaVars F ∪ formulaVars H) \ X
  have hCvars : clauseVars C ⊆ X ∪ Y := by
    intro v hv
    have hvF : v ∈ formulaVars F :=
      (formulaVars_subset_of_subset (Finset.singleton_subset_iff.2 hCF))
        (by simpa [formulaVars_singleton] using hv)
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left Y hvX
    · exact Finset.mem_union_right X (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hvF, hvX⟩)
  have hQvars : formulaVars (∅ ∪ (F \ {C}) ∪ H ∪ negClause C) ⊆ X ∪ Y := by
    simp only [Finset.empty_union, formulaVars_union, formulaVars_negClause]
    refine Finset.union_subset (Finset.union_subset ?_ ?_) hCvars
    · intro v hv
      have hvF := formulaVars_sdiff_subset F {C} hv
      by_cases hvX : v ∈ X
      · exact Finset.mem_union_left Y hvX
      · exact Finset.mem_union_right X (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hvF, hvX⟩)
    · intro v hv
      by_cases hvX : v ∈ X
      · exact Finset.mem_union_left Y hvX
      · exact Finset.mem_union_right X (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hv, hvX⟩)
  have hnone : findModel (X ∪ Y) (∅ ∪ (F \ {C}) ∪ H ∪ negClause C) = none := by
    rw [findModel_eq_none_iff hQvars]
    simpa only [Finset.empty_union] using hunsat
  simp only [chkRedWith]
  rw [chkRedLoopWith]
  simp only [Y] at hnone
  rw [hnone]

/-! ### The `VerPQE` algorithm (`main.tex:580-602`, `main.tex:670-678`) -/

/-- Part 1 of `VerPQE` (`main.tex:590-594`): checks for each clause `C` in `cs` whether
`F ∧ \overline{C}` is unsatisfiable, returning `(allImplied, satCalls)`. -/
noncomputable def checkImpliesList (F : Formula V) : List (SetClause V) → Bool × ℕ
  | [] => (true, 0)
  | C :: cs =>
    match findModel (formulaVars F ∪ clauseVars C) (F ∪ negClause C) with
    | some _ => (false, 1)
    | none =>
      let res := checkImpliesList F cs
      (res.1, res.2 + 1)

/-- Correctness of Part 1 of `VerPQE`: `checkImpliesList F cs` returns `true` iff `F ∧ \overline{C}`
is unsatisfiable for every `C ∈ cs`. -/
theorem checkImpliesList_fst_eq_true_iff (F : Formula V) (cs : List (SetClause V)) :
    (checkImpliesList F cs).1 = true ↔ ∀ C ∈ cs, ¬ Satisfiable (F ∪ negClause C) := by
  induction cs with
  | nil => simp [checkImpliesList]
  | cons C cs ih =>
    have hvars : formulaVars (F ∪ negClause C) ⊆ formulaVars F ∪ clauseVars C := by
      simp [formulaVars_union]
    simp only [checkImpliesList]
    cases hfind : findModel (formulaVars F ∪ clauseVars C) (F ∪ negClause C) with
    | some p =>
      simp only [Bool.false_eq_true, false_iff, not_forall, exists_prop]
      exact ⟨C, List.mem_cons_self, fun h ↦ h (satisfiable_of_findModel_eq_some hvars hfind)⟩
    | none =>
      have hunsat : ¬ Satisfiable (F ∪ negClause C) := (findModel_eq_none_iff hvars).1 hfind
      simp only [ih, List.mem_cons, forall_eq_or_imp, hunsat, not_false_eq_true, true_and]

/-- Part 1 of `VerPQE` makes at most `cs.length` SAT calls, and exactly `cs.length` calls when it
returns `true`. -/
theorem checkImpliesList_snd_eq_of_fst_eq_true {F : Formula V} {cs : List (SetClause V)}
    (h : (checkImpliesList F cs).1 = true) : (checkImpliesList F cs).2 = cs.length := by
  induction cs with
  | nil => simp [checkImpliesList]
  | cons C cs ih =>
    simp only [checkImpliesList] at h ⊢
    cases hfind : findModel (formulaVars F ∪ clauseVars C) (F ∪ negClause C) with
    | some _ => simp [hfind] at h
    | none =>
      simp only [hfind] at h ⊢
      rw [ih h, List.length_cons]

/-- Part 2 of `VerPQE` (`main.tex:594-602`): iteratively checks each clause `C ∈ gs` for
redundancy in `∃ X [Fcurr ∧ H]` via `chkRedWith` and removes `C` from `Fcurr` when redundant,
returning `(allRedundant, satCalls)`. -/
noncomputable def checkRedListWith (X : Finset V) (H : Formula V)
    (plug : Formula V → PartialAssignment V → PartialAssignment V) :
    Formula V → List (SetClause V) → Bool × ℕ
  | _, [] => (true, 0)
  | Fcurr, C :: gs =>
    let r1 := chkRedWith X Fcurr H C (plug Fcurr)
    if r1.1 then
      let r2 := checkRedListWith X H plug (Fcurr.erase C) gs
      (r2.1, r1.2 + r2.2)
    else
      (false, r1.2)

/-- Iterative one-clause-at-a-time redundancy equivalence (`main.tex:595-602`): removing
`insert C G'` from `∃ X [F ∧ H]` is equivalent to removing `C` first and then removing `G'` from
`∃ X [(F.erase C) ∧ H]`. -/
theorem isRedundant_insert_iff {X : Finset V} {F H G' : Formula V} {C : SetClause V}
    (hCnotH : C ∉ H) :
    IsRedundant X (F ∪ H) (insert C G') ↔
      IsRedundant X (F ∪ H) {C} ∧ IsRedundant X (F.erase C ∪ H) G' := by
  have hstep : (F ∪ H) \ {C} = F.erase C ∪ H := by
    ext D
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨hDF | hDH, hDC⟩
      · exact Or.inl ⟨hDC, hDF⟩
      · exact Or.inr hDH
    · rintro (⟨hDC, hDF⟩ | hDH)
      · exact ⟨Or.inl hDF, hDC⟩
      · exact ⟨Or.inr hDH, fun hDC ↦ hCnotH (hDC ▸ hDH)⟩
  have hfull : (F ∪ H) \ insert C G' = (F.erase C ∪ H) \ G' := by
    rw [← hstep]
    ext D
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  rw [isRedundant_iff_eval, isRedundant_iff_eval, isRedundant_iff_eval, hstep, hfull]
  constructor
  · intro hall
    refine ⟨fun σ ↦ ⟨exSat_of_subset ?_, fun hmid ↦ (hall σ).2 (exSat_of_subset ?_ hmid)⟩,
      fun σ ↦ ⟨exSat_of_subset Finset.sdiff_subset,
        fun hbot ↦ exSat_of_subset ?_ ((hall σ).2 hbot)⟩⟩
    · rw [← hstep]
      exact Finset.sdiff_subset
    · exact Finset.sdiff_subset
    · rw [← hstep]
      exact Finset.sdiff_subset
  · rintro ⟨h1, h2⟩ σ
    exact (h1 σ).trans (h2 σ)

/-- Correctness of Part 2 of `VerPQE` (`main.tex:594-602`): for a duplicate-free list `gs` of
quantified clauses of `F`, `checkRedListWith` returns `true` iff `gs.toFinset` is redundant in
`∃ X [F ∧ H]`. -/
theorem checkRedListWith_fst_eq_true_iff {X : Finset V} {H : Formula V}
    {plug : Formula V → PartialAssignment V → PartialAssignment V}
    {F : Formula V} {gs : List (SetClause V)}
    (hnd : gs.Nodup) (hsub : gs.toFinset ⊆ F) (hH : Disjoint (formulaVars H) X)
    (hGq : ∀ C ∈ gs, IsQuantifiedClause X C)
    (hplug : ∀ Fcurr ⊆ F, ∀ y,
      IsFullAssignmentOn ((formulaVars Fcurr ∪ formulaVars H) \ X) y →
      Satisfiable (formulaCofactor (Fcurr ∪ H) y) →
      IsValidPlugSubassignment X ((formulaVars Fcurr ∪ formulaVars H) \ X) Fcurr H y
        (plug Fcurr y)) :
    (checkRedListWith X H plug F gs).1 = true ↔ IsRedundant X (F ∪ H) gs.toFinset := by
  induction gs generalizing F with
  | nil =>
    simp [checkRedListWith, isRedundant_iff_eval]
  | cons C gs ih =>
    obtain ⟨hCnotgs, hnd'⟩ := List.nodup_cons.1 hnd
    have hCF : C ∈ F := hsub (by simp)
    have hCq : IsQuantifiedClause X C := hGq C List.mem_cons_self
    have hCnotH : C ∉ H := notMem_of_isQuantifiedClause hH hCq
    have hsub' : gs.toFinset ⊆ F.erase C := by
      intro D hD
      have hDgs : D ∈ gs := List.mem_toFinset.1 hD
      exact Finset.mem_erase.2 ⟨fun hDC ↦ hCnotgs (hDC ▸ hDgs),
        hsub (List.mem_toFinset.2 (List.mem_cons_of_mem C hDgs))⟩
    have h1 := chkRedWith_fst_eq_true_iff hH hCF hCq (hplug F Finset.Subset.rfl)
    have h2 := ih hnd' hsub' (fun D hD ↦ hGq D (List.mem_cons_of_mem C hD))
      (fun Fcurr hFc ↦ hplug Fcurr (hFc.trans (Finset.erase_subset C F)))
    simp only [checkRedListWith, List.toFinset_cons, isRedundant_insert_iff hCnotH]
    cases hr1 : (chkRedWith X F H C (plug F)).1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
      intro hred1
      exact Bool.noConfusion (hr1.symm.trans (h1.2 hred1))
    | true =>
      simp only [↓reduceIte, h2, h1.1 hr1, true_and]

/-- **`VerPQE` (`main.tex:580-602`)** with plugging strategy `plug`, returning
`(isCorrectSolution, satCalls)`. -/
noncomputable def verPQEWith (X : Finset V) (F G H : Formula V)
    (plug : Formula V → PartialAssignment V → PartialAssignment V) : Bool × ℕ :=
  let r1 := checkImpliesList F H.toList
  if r1.1 then
    let r2 := checkRedListWith X H plug F G.toList
    (r2.1, r1.2 + r2.2)
  else
    (false, r1.2)

/-- **`VerPQE` (`main.tex:580-602`)** with the canonical full plugging clause. -/
noncomputable def verPQE (X : Finset V) (F G H : Formula V) : Bool :=
  (verPQEWith X F G H (fun _ y ↦ y)).1

/-- Total number of SAT checks executed by `verPQE`. -/
noncomputable def verPQESatCalls (X : Finset V) (F G H : Formula V) : ℕ :=
  (verPQEWith X F G H (fun _ y ↦ y)).2

/-- **Soundness and completeness of `verPQEWith` (`main.tex:580-602`)**: for any valid plugging
strategy `plug`, `G ⊆ F` of quantified clauses, and `H(Y)` with `formulaVars H` disjoint from `X`,
`verPQEWith` returns `true` iff `H` is a solution to the PQE problem of taking `G` out of
`∃ X [F]`. -/
theorem verPQEWith_fst_eq_true_iff {X : Finset V} {F G H : Formula V}
    {plug : Formula V → PartialAssignment V → PartialAssignment V}
    (hGF : G ⊆ F) (hGq : ∀ C ∈ G, IsQuantifiedClause X C) (hH : Disjoint (formulaVars H) X)
    (hplug : ∀ Fcurr ⊆ F, ∀ y,
      IsFullAssignmentOn ((formulaVars Fcurr ∪ formulaVars H) \ X) y →
      Satisfiable (formulaCofactor (Fcurr ∪ H) y) →
      IsValidPlugSubassignment X ((formulaVars Fcurr ∪ formulaVars H) \ X) Fcurr H y
        (plug Fcurr y)) :
    (verPQEWith X F G H plug).1 = true ↔ IsPQESolution X F G H := by
  have hGH : Disjoint G H := disjoint_of_forall_isQuantifiedClause hGq hH
  rw [isPQESolution_iff hH, implies_iff_forall_not_satisfiable_union_negClause,
    isRedundantWith_iff_isRedundant_union hH hGH]
  have h1 : (checkImpliesList F H.toList).1 = true ↔
      ∀ C ∈ H, ¬ Satisfiable (F ∪ negClause C) := by
    rw [checkImpliesList_fst_eq_true_iff]
    exact ⟨fun h C hC ↦ h C (Finset.mem_toList.2 hC),
      fun h C hC ↦ h C (Finset.mem_toList.1 hC)⟩
  have h2 : (checkRedListWith X H plug F G.toList).1 = true ↔ IsRedundant X (F ∪ H) G := by
    have h := checkRedListWith_fst_eq_true_iff (Finset.nodup_toList G)
      (by simpa [Finset.toList_toFinset] using hGF) hH
      (fun C hC ↦ hGq C (Finset.mem_toList.1 hC)) hplug
    simpa [Finset.toList_toFinset] using h
  simp only [verPQEWith]
  cases hr1 : (checkImpliesList F H.toList).1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
    intro himp
    exact Bool.noConfusion (hr1.symm.trans (h1.2 himp))
  | true =>
    simp only [↓reduceIte, h2]
    exact ⟨fun h ↦ ⟨h1.1 hr1, h⟩, And.right⟩

/-- **Soundness and completeness of `verPQE` (`main.tex:580-602`)**: for `G ⊆ F` of quantified
clauses and `H(Y)` with `formulaVars H` disjoint from `X`, `verPQE X F G H = true` iff `H` is a
solution to the PQE problem of taking `G` out of `∃ X [F]`. -/
theorem verPQE_eq_true_iff {X : Finset V} {F G H : Formula V}
    (hGF : G ⊆ F) (hGq : ∀ C ∈ G, IsQuantifiedClause X C) (hH : Disjoint (formulaVars H) X) :
    verPQE X F G H = true ↔ IsPQESolution X F G H := by
  refine verPQEWith_fst_eq_true_iff hGF hGq hH fun Fcurr _ y hyFull hsat ↦ ?_
  let Y := (formulaVars Fcurr ∪ formulaVars H) \ X
  have hXY : Disjoint X Y := Finset.disjoint_sdiff
  have hFH : formulaVars (Fcurr ∪ H) ⊆ X ∪ Y := by
    rw [formulaVars_union]
    intro v hv
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left Y hvX
    · exact Finset.mem_union_right X (Finset.mem_sdiff.2 ⟨hv, hvX⟩)
  exact isValidPlugSubassignment_self hFH hyFull hsat

/-! ### Exact `|H| + |G|` SAT-call theorem in the removable-only case (`ssec:perf`,
`main.tex:670-678`) -/

/-- Helper for `verPQESatCalls_eq_card_add_card`: when every clause step has unsatisfiable
boundary-point formula, `checkRedListWith` returns `(true, gs.length)`. -/
private theorem checkRedListWith_eq_true_length {X : Finset V} {H : Formula V}
    {plug : Formula V → PartialAssignment V → PartialAssignment V}
    {F G Fcurr : Formula V} {gs : List (SetClause V)}
    (hnd : gs.Nodup) (hsub : gs.toFinset ⊆ Fcurr) (hlow : F \ G ⊆ Fcurr \ gs.toFinset)
    (hgsG : gs.toFinset ⊆ G)
    (hnoSat : ∀ C ∈ G, ∀ F' : Formula V, F \ G ⊆ F' → ¬ Satisfiable (F' ∪ H ∪ negClause C)) :
    checkRedListWith X H plug Fcurr gs = (true, gs.length) := by
  induction gs generalizing Fcurr with
  | nil => simp [checkRedListWith]
  | cons C gs ih =>
    obtain ⟨hCnotgs, hnd'⟩ := List.nodup_cons.1 hnd
    have hCFcurr : C ∈ Fcurr := hsub (by simp)
    have hCG : C ∈ G := hgsG (by simp)
    have hlowC : F \ G ⊆ Fcurr \ {C} := by
      intro D hD
      have hmem := hlow hD
      simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or] at hmem
      exact Finset.mem_sdiff.2 ⟨hmem.1, Finset.notMem_singleton.2 hmem.2.1⟩
    have hunsatC : ¬ Satisfiable ((Fcurr \ {C}) ∪ H ∪ negClause C) := hnoSat C hCG _ hlowC
    have hr1 : chkRedWith X Fcurr H C (plug Fcurr) = (true, 1) :=
      chkRedWith_eq_true_one_of_not_satisfiable hCFcurr hunsatC
    have hsub' : gs.toFinset ⊆ Fcurr.erase C := by
      intro D hD
      have hDgs : D ∈ gs := List.mem_toFinset.1 hD
      exact Finset.mem_erase.2 ⟨fun hDC ↦ hCnotgs (hDC ▸ hDgs),
        hsub (List.mem_toFinset.2 (List.mem_cons_of_mem C hDgs))⟩
    have hlow' : F \ G ⊆ Fcurr.erase C \ gs.toFinset := by
      intro D hD
      have hmem := hlow hD
      simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or] at hmem
      exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hmem.2.1, hmem.1⟩, hmem.2.2⟩
    have hgsG' : gs.toFinset ⊆ G := by
      intro D hD
      exact hgsG (List.mem_toFinset.2 (List.mem_cons_of_mem C (List.mem_toFinset.1 hD)))
    have hr2 := ih hnd' hsub' hlow' hgsG'
    simp only [checkRedListWith, hr1, ↓reduceIte, hr2, List.length_cons, Nat.add_comm 1]

/-- **Subsection 3.3 (`ssec:perf`, `main.tex:670-678`)**: if `H(Y)` is a valid PQE solution for
taking quantified clauses `G ⊆ F` out of `∃ X [F]` and `F` has no `Y`-unremovable `G`-boundary
points, then `VerPQE` returns `true` and executes **exact total `H.card + G.card` SAT checks**
(`|H|` checks in Part 1 and `1` check per clause of `G` in Part 2, with zero plugging clauses).
-/
theorem verPQESatCalls_eq_card_add_card {X : Finset V} {F G H : Formula V}
    (hGF : G ⊆ F) (hGq : ∀ C ∈ G, IsQuantifiedClause X C) (hH : Disjoint (formulaVars H) X)
    (hsol : IsPQESolution X F G H)
    (hnoUnrem : ∀ p : PartialAssignment V, IsBoundaryPoint F G p → ¬ IsYUnremovable X F p) :
    verPQE X F G H = true ∧ verPQESatCalls X F G H = H.card + G.card := by
  have hver : verPQE X F G H = true := (verPQE_eq_true_iff hGF hGq hH).2 hsol
  refine ⟨hver, ?_⟩
  have himp : Implies F H := implies_of_isPQESolution hsol
  have h1_true : (checkImpliesList F H.toList).1 = true := by
    rw [checkImpliesList_fst_eq_true_iff]
    intro C hC
    exact (implies_iff_forall_not_satisfiable_union_negClause F H).1 himp C (Finset.mem_toList.1 hC)
  have h1_calls : (checkImpliesList F H.toList).2 = H.card := by
    rw [checkImpliesList_snd_eq_of_fst_eq_true h1_true, Finset.length_toList]
  have hnoSat : ∀ C ∈ G, ∀ F' : Formula V, F \ G ⊆ F' →
      ¬ Satisfiable (F' ∪ H ∪ negClause C) := by
    intro C hCG F' hlow hsat
    obtain ⟨σ, hσ⟩ := satisfiable_iff.1 hsat
    simp only [sat_union_iff, sat_negClause_iff] at hσ
    have hnotG : ¬ G.Sat σ := by
      intro hGσ
      obtain ⟨l, hl, hσl⟩ := hGσ C hCG
      have hfl := hσ.2 l hl
      rw [hσl] at hfl
      cases hl2 : l.2 <;> simp [hl2] at hfl
    have hFGσ : (F \ G).Sat σ := sat_of_subset hlow hσ.1.1
    have hbp : IsBoundaryPoint F G (restrictAssignment (formulaVars F) σ) :=
      isBoundaryPoint_iff.2 ((isBoundaryPointOn_restrictAssignment_iff Finset.Subset.rfl
        (formulaVars_subset_of_subset hGF) σ).2 ⟨hnotG, hFGσ⟩)
    have hExF : ExSat X F σ := (isPQESolution_iff_eval.1 hsol σ).2 ⟨hσ.1.2, exSat_of_sat hFGσ⟩
    have hunrem : IsYUnremovable X F (restrictAssignment (formulaVars F) σ) :=
      (isYUnremovable_iff_exSat Finset.Subset.rfl
        (isFullAssignmentOn_restrictAssignment (formulaVars F) σ)
        (agrees_restrictAssignment (formulaVars F) σ)).2 hExF
    exact hnoUnrem _ hbp hunrem
  have h2 : checkRedListWith X H (fun _ y ↦ y) F G.toList = (true, G.card) := by
    have h := checkRedListWith_eq_true_length (X := X) (H := H) (plug := fun _ y ↦ y)
      (F := F) (G := G) (Fcurr := F) (gs := G.toList)
      (Finset.nodup_toList G)
      (by simpa [Finset.toList_toFinset] using hGF)
      (by simp [Finset.toList_toFinset])
      (by simp [Finset.toList_toFinset])
      hnoSat
    simpa [Finset.length_toList] using h
  simp only [verPQESatCalls, verPQEWith, h1_true, ↓reduceIte, h1_calls, h2]

end Papers.arxiv_2303_14928

end
