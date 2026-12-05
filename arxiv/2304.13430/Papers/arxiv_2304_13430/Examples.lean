module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Denecker, David S. Warren, "The Logic
   of Logic Programming", arXiv:2304.13430, https://arxiv.org/abs/2304.13430. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13430.Modularization
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Family and List-Membership Examples and Joint Witnesses

This file formalizes the family/sibling and list-membership examples from Marc Denecker and
David S. Warren, *"The Logic of Logic Programming"* (`arXiv:2304.13430`), together with
unconditional non-degenerate joint-hypothesis witnesses for Theorems 3.1 and 4.1:

1. **Family & Sibling (`exdef` 1, `main.tex:163–165, 197–199`; Example `\label{ex-family}`,
   `main.tex:288–298`; Section 4 `main.tex:323`)**:
   - `siblingDef`: non-inductive (`siblingDef_not_isInductive`), exact necessary-and-sufficient
     semantics (`satisfiesDef_siblingDef_iff`).
   - `childOfDef`: exhaustive-enumeration semantics (`satisfiesDef_childOfDef_iff`).
   - `familyProg` and `familyModel` on `{tessa, jonah, david}`: concrete non-degenerate joint
     witnesses for Theorem 3.1 and Theorem 4.1 via the 2-module decomposition `familyPartition`
     (`familyPartition_acyclicModDep`, `familyModel_modularization_witness`).
2. **List Membership (`main.tex:69–78, 136`, Example `\label{ex-member}` `main.tex:284–285`,
   Section 5 `main.tex:355–368`)**:
   - Inconsistency of `H({|/2})` without constants (`memberCFNoConsts_inconsistent`).
   - Failure of Horn semantics: all-true Herbrand model (`memberAllTrueModel`, `main.tex:78`) and
     1-element collapse model (`memberCollapseModel`, `main.tex:136`) both satisfy `FO(member)`
     and make `member(0, [1, 2, 3])` true.
   - Exact characterization of `memberProg.lhm` along `|/2`-spines (not requiring lists to end
     with `[]`, `main.tex:75`), classical negation entailment `¬ member(0, [1, 2, 3])` in every
     model of `memberProg` (`member_zero_oneTwoThree_false_in_all_models`, `main.tex:367`), and
     unconstrained extra predicate `other/1` (`member_other_predicate_unconstrained`,
     `main.tex:285`).
-/

public section

namespace Papers.arxiv_2304_13430

open FirstOrder FirstOrder.Language

universe w

/-! ## 1. Family & Sibling (`exdef` 1, Example `ex-family`, Section 4) -/

/-- Constant symbols `{tessa, jonah, david}` for the family program (`main.tex:291–295`). -/
inductive FamilyFun : ℕ → Type
  /-- Constant `tessa`. -/
  | tessa : FamilyFun 0
  /-- Constant `jonah`. -/
  | jonah : FamilyFun 0
  /-- Constant `david`. -/
  | david : FamilyFun 0
  deriving DecidableEq

/-- Relation symbols `{child_of/2, sibling/2}` for the family program (`main.tex:291–295`). -/
inductive FamilyRel : ℕ → Type
  /-- Binary relation `child_of/2`. -/
  | childOf : FamilyRel 2
  /-- Binary relation `sibling/2`. -/
  | sibling : FamilyRel 2
  deriving DecidableEq

/-- First-order language for the family and sibling examples (`main.tex:197–199, 288–298`). -/
abbrev familyLang : FirstOrder.Language.{0, 0} where
  Functions := FamilyFun
  Relations := FamilyRel

/-- Constructor vocabulary `CF = {tessa, jonah, david}` (`main.tex:295`). -/
abbrev familyCF : FunVocab familyLang where
  funMem _ := True

/-- Rule `sibling(x, y) ← child_of(x, z), child_of(y, z), x ≠ y` (`main.tex:198`). -/
def siblingRule : DefRule familyLang ℕ where
  head := ⟨2, .sibling, ![Term.var 0, Term.var 1]⟩
  body :=
    [.rel ⟨2, .childOf, ![Term.var 0, Term.var 2]⟩,
     .rel ⟨2, .childOf, ![Term.var 1, Term.var 2]⟩,
     .neq (Term.var 0) (Term.var 1)]

/-- Formal definition `D_s` of `sibling` (`main.tex:197–199`). -/
def siblingDef : FormalDef familyLang ℕ where
  rules := {siblingRule}
  nonempty := ⟨siblingRule, Set.mem_singleton _⟩

/-- Fact rule `child_of(tessa, david) ←` (`main.tex:292`). -/
def childOfTessaRule : DefRule familyLang ℕ where
  head := ⟨2, .childOf, ![Term.func FamilyFun.tessa Fin.elim0, Term.func FamilyFun.david Fin.elim0]⟩
  body := []

/-- Fact rule `child_of(jonah, david) ←` (`main.tex:293`). -/
def childOfJonahRule : DefRule familyLang ℕ where
  head := ⟨2, .childOf, ![Term.func FamilyFun.jonah Fin.elim0, Term.func FamilyFun.david Fin.elim0]⟩
  body := []

/-- Subdefinition of `child_of` by exhaustive enumeration (`main.tex:292–296, 323`). -/
def childOfDef : FormalDef familyLang ℕ where
  rules := {childOfTessaRule, childOfJonahRule}
  nonempty := ⟨childOfTessaRule, Set.mem_insert _ _⟩

/-- Full definition `D` of the family program (`main.tex:290–294`). -/
def familyDef : FormalDef familyLang ℕ where
  rules := {siblingRule, childOfTessaRule, childOfJonahRule}
  nonempty := ⟨siblingRule, Set.mem_insert _ _⟩

/-- `siblingDef` defines `{sibling/2}`. -/
theorem siblingDef_defPreds : siblingDef.defPreds = {⟨2, FamilyRel.sibling⟩} := by
  ext p
  rw [FormalDef.mem_defPreds_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [siblingDef, Set.mem_singleton_iff] at hr
    subst hr; rfl
  · rintro rfl
    exact ⟨siblingRule, Set.mem_singleton _, rfl⟩

/-- `siblingDef` has `{child_of/2}` as its unique parameter predicate. -/
theorem siblingDef_paramRels : siblingDef.paramRels = {⟨2, FamilyRel.childOf⟩} := by
  ext p
  rw [FormalDef.mem_paramRels_iff, siblingDef_defPreds, Set.mem_singleton_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨r, hr, hbp⟩, _⟩
    rw [siblingDef, Set.mem_singleton_iff] at hr
    subst hr
    rw [DefRule.mem_bodyPreds_iff] at hbp
    obtain ⟨b, hb, hbm⟩ := hbp
    simp only [siblingRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm; exact hbm
    · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm; exact hbm
    · rw [BodyAtom.predSyms_neq] at hbm; exact hbm.elim
  · rintro rfl
    refine ⟨⟨siblingRule, Set.mem_singleton _, ?_⟩, fun h ↦ ?_⟩
    · rw [DefRule.mem_bodyPreds_iff]
      exact ⟨.rel ⟨2, .childOf, ![Term.var 0, Term.var 2]⟩, List.mem_cons_self,
        by simp⟩
    · have hval : FamilyRel.childOf = FamilyRel.sibling := eq_of_heq (Sigma.mk.inj h).2
      cases hval

/-- `childOfDef` defines `{child_of/2}`. -/
theorem childOfDef_defPreds : childOfDef.defPreds = {⟨2, FamilyRel.childOf⟩} := by
  ext p
  rw [FormalDef.mem_defPreds_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with rfl | rfl <;> rfl
  · rintro rfl
    exact ⟨childOfTessaRule, Set.mem_insert _ _, rfl⟩

/-- `childOfDef` has no parameter predicates. -/
theorem childOfDef_paramRels : childOfDef.paramRels = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [FormalDef.mem_paramRels_iff]
  rintro ⟨⟨r, hr, hbp⟩, _⟩
  rw [DefRule.mem_bodyPreds_iff] at hbp
  obtain ⟨b, hb, _⟩ := hbp
  rcases hr with rfl | rfl <;> cases hb

/-- `familyDef` defines both `sibling/2` and `child_of/2`. -/
theorem familyDef_defPreds :
    familyDef.defPreds = {⟨2, FamilyRel.sibling⟩, ⟨2, FamilyRel.childOf⟩} := by
  ext p
  rw [FormalDef.mem_defPreds_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨siblingRule, Set.mem_insert _ _, rfl⟩
    · exact ⟨childOfTessaRule, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩

/-- Every predicate occurring in `familyDef` is defined by `familyDef`. -/
theorem familyDef_paramRels : familyDef.paramRels = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [FormalDef.mem_paramRels_iff, familyDef_defPreds]
  rintro ⟨⟨r, hr, hbp⟩, hnot⟩
  rw [DefRule.mem_bodyPreds_iff] at hbp
  obtain ⟨b, hb, hbm⟩ := hbp
  rcases hr with rfl | rfl | rfl
  · simp only [siblingRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm
      exact hnot (hbm ▸ Set.mem_insert_of_mem _ rfl)
    · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm
      exact hnot (hbm ▸ Set.mem_insert_of_mem _ rfl)
    · rw [BodyAtom.predSyms_neq] at hbm; exact hbm.elim
  · cases hb
  · cases hb

/-- `siblingDef` is a non-inductive definition (`main.tex:161, 192–199`). -/
theorem siblingDef_not_isInductive : ¬ siblingDef.IsInductive := by
  rw [FormalDef.isInductive_iff]
  rintro ⟨p, hcyc⟩
  have hstep : ∀ q₁ q₂, siblingDef.DepEdge q₁ q₂ →
      q₁ = ⟨2, FamilyRel.childOf⟩ ∧ q₂ = ⟨2, FamilyRel.sibling⟩ := by
    intro q₁ q₂ he
    rw [FormalDef.depEdge_iff] at he
    obtain ⟨r, hr, rfl, hbp⟩ := he
    rw [siblingDef, Set.mem_singleton_iff] at hr
    subst hr
    rw [DefRule.mem_bodyPreds_iff] at hbp
    obtain ⟨b, hb, hbm⟩ := hbp
    simp only [siblingRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm; exact ⟨hbm, rfl⟩
    · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm; exact ⟨hbm, rfl⟩
    · rw [BodyAtom.predSyms_neq] at hbm; exact hbm.elim
  cases hcyc with
  | single he =>
    have ⟨h1, h2⟩ := hstep _ _ he
    have heq : (⟨2, FamilyRel.childOf⟩ : Σ n, familyLang.Relations n) =
        ⟨2, FamilyRel.sibling⟩ := h1.symm.trans h2
    have hval : FamilyRel.childOf = FamilyRel.sibling := eq_of_heq (Sigma.mk.inj heq).2
    cases hval
  | tail hprev hlast =>
    have ⟨h1, _⟩ := hstep _ _ hlast
    cases hprev with
    | single h0 =>
      have ⟨_, h02⟩ := hstep _ _ h0
      have heq : (⟨2, FamilyRel.childOf⟩ : Σ n, familyLang.Relations n) =
          ⟨2, FamilyRel.sibling⟩ := h1.symm.trans h02
      have hval : FamilyRel.childOf = FamilyRel.sibling := eq_of_heq (Sigma.mk.inj heq).2
      cases hval
    | tail _ h0 =>
      have ⟨_, h02⟩ := hstep _ _ h0
      have heq : (⟨2, FamilyRel.childOf⟩ : Σ n, familyLang.Relations n) =
          ⟨2, FamilyRel.sibling⟩ := h1.symm.trans h02
      have hval : FamilyRel.childOf = FamilyRel.sibling := eq_of_heq (Sigma.mk.inj heq).2
      cases hval

/-- Exact semantics of `D_s` (`main.tex:163–165, 297`): `sibling` holds iff `x` and `y` share a
parent and `x ≠ y` (a necessary and sufficient condition, not merely a material implication). -/
theorem satisfiesDef_siblingDef_iff {M : Type w} (S : familyLang.Structure M) :
    siblingDef.SatisfiesDef S ↔
      ∀ x y : M, S.RelMap .sibling ![x, y] ↔
        (∃ z : M, S.RelMap .childOf ![x, z] ∧ S.RelMap .childOf ![y, z]) ∧ x ≠ y := by
  have hfo_iff : ∀ T : familyLang.Structure M, siblingDef.SatisfiesFO T ↔
      ∀ x y z : M, T.RelMap .childOf ![x, z] → T.RelMap .childOf ![y, z] → x ≠ y →
        T.RelMap .sibling ![x, y] := by
    intro T
    rw [FormalDef.satisfiesFO_iff]
    constructor
    · intro hfo x y z hxz hyz hne
      let v : ℕ → M := fun k ↦ match k with | 0 => x | 1 => y | _ => z
      have hr := (DefRule.holds_iff siblingRule T).mp (hfo siblingRule (Set.mem_singleton _)) v
      have hbody : ∀ b ∈ siblingRule.body, b.Holds T v := by
        intro b hb
        simp only [siblingRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          have hv : (fun i : Fin 2 ↦ @Term.realize familyLang M T ℕ v
              (![Term.var 0, Term.var 2] i)) = ![x, z] := by ext i; fin_cases i <;> rfl
          rwa [hv]
        · rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          have hv : (fun i : Fin 2 ↦ @Term.realize familyLang M T ℕ v
              (![Term.var 1, Term.var 2] i)) = ![y, z] := by ext i; fin_cases i <;> rfl
          rwa [hv]
        · rw [BodyAtom.holds_neq]; exact hne
      have hhead := hr hbody
      rw [RelAtom.holds_iff] at hhead
      dsimp only [siblingRule] at hhead
      have hv : (fun i : Fin 2 ↦ @Term.realize familyLang M T ℕ v
          (![Term.var 0, Term.var 1] i)) = ![x, y] := by ext i; fin_cases i <;> rfl
      rwa [hv] at hhead
    · intro himp r hr
      rw [siblingDef, Set.mem_singleton_iff] at hr
      subst hr
      rw [DefRule.holds_iff]
      intro v hbody
      have hb1 := hbody _ List.mem_cons_self
      have hb2 := hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hb3 := hbody _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb1 hb2
      rw [BodyAtom.holds_neq] at hb3
      rw [RelAtom.holds_iff]
      dsimp only [siblingRule] at hb1 hb2 hb3 ⊢
      have hv1 : (fun i : Fin 2 ↦ @Term.realize familyLang M T ℕ v
          (![Term.var 0, Term.var 2] i)) = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
      have hv2 : (fun i : Fin 2 ↦ @Term.realize familyLang M T ℕ v
          (![Term.var 1, Term.var 2] i)) = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
      have hv3 : (fun i : Fin 2 ↦ @Term.realize familyLang M T ℕ v
          (![Term.var 0, Term.var 1] i)) = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv1] at hb1; rw [hv2] at hb2; rw [hv3]
      exact himp (v 0) (v 1) (v 2) hb1 hb2 hb3
  let S_exact : familyLang.Structure M := {
    funMap := S.funMap
    RelMap := fun r xs ↦ match r with
      | .childOf => S.RelMap .childOf xs
      | .sibling => (∃ z, S.RelMap .childOf ![xs 0, z] ∧ S.RelMap .childOf ![xs 1, z]) ∧
          xs 0 ≠ xs 1
  }
  have hparam : siblingDef.paramVocab.AgreesOn S S_exact := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun _ _ _ ↦ rfl, fun r hr xs ↦ ?_⟩
    rw [FormalDef.paramVocab_relMem, siblingDef_paramRels, Set.mem_singleton_iff] at hr
    cases r with
    | childOf => exact Iff.rfl
    | sibling =>
      have hval : FamilyRel.sibling = FamilyRel.childOf := eq_of_heq (Sigma.mk.inj hr).2
      cases hval
  have hfo_exact : siblingDef.SatisfiesFO S_exact :=
    (hfo_iff S_exact).mpr (fun x y z hxz hyz hne ↦ ⟨⟨z, hxz, hyz⟩, hne⟩)
  constructor
  · intro hsat x y
    constructor
    · intro hxy
      exact hsat.minimal hparam hfo_exact
        (by rw [siblingDef_defPreds]; exact Set.mem_singleton _) hxy
    · rintro ⟨⟨z, hxz, hyz⟩, hne⟩
      exact (hfo_iff S).mp hsat.satisfiesFO x y z hxz hyz hne
  · intro hiff
    rw [FormalDef.satisfiesDef_iff]
    refine ⟨(hfo_iff S).mpr (fun x y z hxz hyz hne ↦ (hiff x y).mpr ⟨⟨z, hxz, hyz⟩, hne⟩),
      fun S' hp hfo' n p hpm xs hxs ↦ ?_⟩
    rw [siblingDef_defPreds, Set.mem_singleton_iff] at hpm
    cases p with
    | childOf =>
      have hval : FamilyRel.childOf = FamilyRel.sibling := eq_of_heq (Sigma.mk.inj hpm).2
      cases hval
    | sibling =>
      have hvec : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
      rw [hvec] at hxs ⊢
      obtain ⟨⟨z, hxz, hyz⟩, hne⟩ := (hiff (xs 0) (xs 1)).mp hxs
      have hmem : siblingDef.paramVocab.relMem (n := 2) FamilyRel.childOf := by
        rw [FormalDef.paramVocab_relMem, siblingDef_paramRels]; exact Set.mem_singleton _
      exact (hfo_iff S').mp hfo' (xs 0) (xs 1) z
        ((hp.relMap hmem ![xs 0, z]).mp hxz) ((hp.relMap hmem ![xs 1, z]).mp hyz) hne

/-- Exact semantics of `childOfDef` (`main.tex:296`): the facts behave as an exhaustive
enumeration, not merely a conjunction of true facts. -/
theorem satisfiesDef_childOfDef_iff {M : Type w} (S : familyLang.Structure M) :
    childOfDef.SatisfiesDef S ↔
      ∀ x y : M, S.RelMap .childOf ![x, y] ↔
        (x = S.funMap .tessa Fin.elim0 ∧ y = S.funMap .david Fin.elim0) ∨
        (x = S.funMap .jonah Fin.elim0 ∧ y = S.funMap .david Fin.elim0) := by
  have hconst_vec : ∀ (T : familyLang.Structure M) (v : ℕ → M) (c₁ c₂ : FamilyFun 0),
      (fun i : Fin 2 ↦ @Term.realize familyLang M T ℕ v
        (![Term.func c₁ Fin.elim0, Term.func c₂ Fin.elim0] i)) =
        ![T.funMap c₁ Fin.elim0, T.funMap c₂ Fin.elim0] := by
    intro T v c₁ c₂
    ext i; fin_cases i
    · change T.funMap c₁ _ = T.funMap c₁ Fin.elim0
      congr 1; exact Subsingleton.elim _ _
    · change T.funMap c₂ _ = T.funMap c₂ Fin.elim0
      congr 1; exact Subsingleton.elim _ _
  have hfo_iff : ∀ T : familyLang.Structure M, childOfDef.SatisfiesFO T ↔
      T.RelMap .childOf ![T.funMap .tessa Fin.elim0, T.funMap .david Fin.elim0] ∧
      T.RelMap .childOf ![T.funMap .jonah Fin.elim0, T.funMap .david Fin.elim0] := by
    intro T
    rw [FormalDef.satisfiesFO_iff]
    constructor
    · intro hfo
      have h1 := (DefRule.holds_iff _ T).mp (hfo childOfTessaRule (Set.mem_insert _ _))
        (fun _ ↦ T.funMap .tessa Fin.elim0) (fun _ hb ↦ nomatch hb)
      have h2 := (DefRule.holds_iff _ T).mp
        (hfo childOfJonahRule (Set.mem_insert_of_mem _ rfl))
        (fun _ ↦ T.funMap .jonah Fin.elim0) (fun _ hb ↦ nomatch hb)
      rw [RelAtom.holds_iff] at h1 h2
      dsimp only [childOfTessaRule, childOfJonahRule] at h1 h2
      rw [hconst_vec] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ r hr
      rw [DefRule.holds_iff]
      intro v _
      rcases hr with rfl | rfl
      · rw [RelAtom.holds_iff]; dsimp only [childOfTessaRule]; rw [hconst_vec]; exact h1
      · rw [RelAtom.holds_iff]; dsimp only [childOfJonahRule]; rw [hconst_vec]; exact h2
  let S_exact : familyLang.Structure M := {
    funMap := S.funMap
    RelMap := fun r xs ↦ match r with
      | .sibling => S.RelMap .sibling xs
      | .childOf =>
        (xs 0 = S.funMap .tessa Fin.elim0 ∧ xs 1 = S.funMap .david Fin.elim0) ∨
        (xs 0 = S.funMap .jonah Fin.elim0 ∧ xs 1 = S.funMap .david Fin.elim0)
  }
  have hparam : childOfDef.paramVocab.AgreesOn S S_exact := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun _ _ _ ↦ rfl, fun r hr _ ↦ ?_⟩
    rw [FormalDef.paramVocab_relMem, childOfDef_paramRels] at hr
    exact hr.elim
  have hfo_exact : childOfDef.SatisfiesFO S_exact :=
    (hfo_iff S_exact).mpr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  constructor
  · intro hsat x y
    constructor
    · intro hxy
      exact hsat.minimal hparam hfo_exact
        (by rw [childOfDef_defPreds]; exact Set.mem_singleton _) hxy
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ((hfo_iff S).mp hsat.satisfiesFO).1
      · exact ((hfo_iff S).mp hsat.satisfiesFO).2
  · intro hiff
    rw [FormalDef.satisfiesDef_iff]
    refine ⟨(hfo_iff S).mpr ⟨(hiff _ _).mpr (Or.inl ⟨rfl, rfl⟩),
        (hiff _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩, fun S' hp hfo' n p hpm xs hxs ↦ ?_⟩
    rw [childOfDef_defPreds, Set.mem_singleton_iff] at hpm
    cases p with
    | sibling =>
      have hval : FamilyRel.sibling = FamilyRel.childOf := eq_of_heq (Sigma.mk.inj hpm).2
      cases hval
    | childOf =>
      have hvec : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
      rw [hvec] at hxs ⊢
      have ht : S.funMap .tessa Fin.elim0 = S'.funMap .tessa Fin.elim0 :=
        hp.funMap (by
          rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
          refine ⟨childOfTessaRule, Set.mem_insert _ _, ?_⟩
          rw [DefRule.mem_funSyms_iff]; left; rw [RelAtom.mem_funSyms_iff]
          dsimp only [childOfTessaRule]
          exact ⟨0, by simp⟩) Fin.elim0
      have hj : S.funMap .jonah Fin.elim0 = S'.funMap .jonah Fin.elim0 :=
        hp.funMap (by
          rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
          refine ⟨childOfJonahRule, Set.mem_insert_of_mem _ rfl, ?_⟩
          rw [DefRule.mem_funSyms_iff]; left; rw [RelAtom.mem_funSyms_iff]
          dsimp only [childOfJonahRule]
          exact ⟨0, by simp⟩) Fin.elim0
      have hd : S.funMap .david Fin.elim0 = S'.funMap .david Fin.elim0 :=
        hp.funMap (by
          rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
          refine ⟨childOfTessaRule, Set.mem_insert _ _, ?_⟩
          rw [DefRule.mem_funSyms_iff]; left; rw [RelAtom.mem_funSyms_iff]
          dsimp only [childOfTessaRule]
          exact ⟨1, by simp⟩) Fin.elim0
      rcases (hiff (xs 0) (xs 1)).mp hxs with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, ht, hd]; exact ((hfo_iff S').mp hfo').1
      · rw [h0, h1, hj, hd]; exact ((hfo_iff S').mp hfo').2

/-- The full family logic program `Π_family = {H({tessa, jonah, david}), D}`
(Example `\label{ex-family}`, `main.tex:288–298`). -/
abbrev familyProg : LogicProgram familyLang ℕ where
  cf := familyCF
  definition := familyDef
  all_preds_defined := familyDef_paramRels
  funs_subset_cf _ _ := trivial

/-- Two-module partition `{childOfDef, siblingDef}` of `familyDef` (Section 4, `main.tex:323`). -/
def familyPartition : DefPartition familyDef 2 where
  modules i := match i with | ⟨0, _⟩ => childOfDef | ⟨1, _⟩ => siblingDef
  union_rules := by
    ext r
    simp only [Set.mem_iUnion, familyDef, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · rcases hi with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rw [siblingDef, Set.mem_singleton_iff] at hi
        exact Or.inl hi
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, Set.mem_singleton _⟩
      · exact ⟨0, Set.mem_insert _ _⟩
      · exact ⟨0, Set.mem_insert_of_mem _ rfl⟩
  disjoint_defs := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · rw [childOfDef_defPreds, Set.mem_singleton_iff] at hpi
      rw [siblingDef_defPreds, Set.mem_singleton_iff] at hpj
      have hval : FamilyRel.childOf = FamilyRel.sibling :=
        eq_of_heq (Sigma.mk.inj (hpi.symm.trans hpj)).2
      cases hval
    · rw [siblingDef_defPreds, Set.mem_singleton_iff] at hpi
      rw [childOfDef_defPreds, Set.mem_singleton_iff] at hpj
      have hval : FamilyRel.sibling = FamilyRel.childOf :=
        eq_of_heq (Sigma.mk.inj (hpi.symm.trans hpj)).2
      cases hval
    · exact hij rfl

/-- The two-module partition of `familyProg` has acyclic module dependencies (`0 → 1` only). -/
theorem familyPartition_acyclicModDep : familyPartition.AcyclicModDep := by
  have hedge : ∀ i j : Fin 2, familyPartition.ModDepEdge i j → i = 0 ∧ j = 1 := by
    intro i j h
    rw [DefPartition.modDepEdge_iff] at h
    obtain ⟨hne, p, _, hj⟩ := h
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact ⟨rfl, rfl⟩
    · dsimp only [familyPartition] at hj
      rw [childOfDef_paramRels] at hj
      exact hj.elim
    · exact (hne rfl).elim
  rw [DefPartition.acyclicModDep_iff]
  intro i hcyc
  cases hcyc with
  | single he =>
    have ⟨h0, h1⟩ := hedge _ _ he
    exact Fin.zero_ne_one (h0.symm.trans h1)
  | tail hprev hlast =>
    have ⟨h0, _⟩ := hedge _ _ hlast
    cases hprev with
    | single he =>
      have ⟨_, h1⟩ := hedge _ _ he
      exact Fin.zero_ne_one (h0.symm.trans h1)
    | tail _ he =>
      have ⟨_, h1⟩ := hedge _ _ he
      exact Fin.zero_ne_one (h0.symm.trans h1)

/-- Concrete 3-person universe `{tessa, jonah, david}` for Example `ex-family`. -/
inductive FamilyPerson : Type
  /-- Person `tessa`. -/
  | tessa
  /-- Person `jonah`. -/
  | jonah
  /-- Person `david`. -/
  | david
  deriving DecidableEq

/-- `FamilyPerson` is nonempty. -/
instance : Nonempty FamilyPerson := ⟨.tessa⟩

/-- Intended model of the family program on `FamilyPerson` (`main.tex:295`). -/
@[instance_reducible]
def familyModel : familyLang.Structure FamilyPerson where
  funMap f _ := match f with
    | .tessa => .tessa
    | .jonah => .jonah
    | .david => .david
  RelMap r xs := match r with
    | .childOf => (xs 0 = .tessa ∧ xs 1 = .david) ∨ (xs 0 = .jonah ∧ xs 1 = .david)
    | .sibling => (xs 0 = .tessa ∧ xs 1 = .jonah) ∨ (xs 0 = .jonah ∧ xs 1 = .tessa)

/-- `familyModel` satisfies the Herbrand Axiom `H({tessa, jonah, david})`. -/
theorem familyModel_satisfiesHerbrandAxiom : familyCF.SatisfiesHerbrandAxiom familyModel := by
  rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval]
  refine ⟨inferInstance, ?_, ?_⟩
  · intro t₁ t₂ heq
    cases t₁ with
    | var e => exact e.elim
    | func f₁ ts₁ =>
      cases t₂ with
      | var e => exact e.elim
      | func f₂ ts₂ =>
        rcases f₁ with ⟨f₁, hf₁⟩
        rcases f₂ with ⟨f₂, hf₂⟩
        cases f₁ <;> cases f₂ <;> simp only [familyModel] at heq
        · congr; exact Subsingleton.elim _ _
        · cases heq
        · cases heq
        · cases heq
        · congr; exact Subsingleton.elim _ _
        · cases heq
        · cases heq
        · cases heq
        · congr; exact Subsingleton.elim _ _
  · intro x
    cases x with
    | tessa => exact ⟨Term.func ⟨FamilyFun.tessa, trivial⟩ Fin.elim0, rfl⟩
    | jonah => exact ⟨Term.func ⟨FamilyFun.jonah, trivial⟩ Fin.elim0, rfl⟩
    | david => exact ⟨Term.func ⟨FamilyFun.david, trivial⟩ Fin.elim0, rfl⟩

/-- `familyModel` satisfies both component modules `childOfDef` and `siblingDef`. -/
theorem familyModel_satisfies_modules :
    ∀ i : Fin 2, (familyPartition.modules i).SatisfiesDef familyModel := by
  intro i
  fin_cases i
  · dsimp only [familyPartition]
    rw [satisfiesDef_childOfDef_iff]
    intro x y; exact Iff.rfl
  · dsimp only [familyPartition]
    rw [satisfiesDef_siblingDef_iff]
    intro x y
    change ((x = .tessa ∧ y = .jonah) ∨ (x = .jonah ∧ y = .tessa)) ↔
      (∃ z : FamilyPerson,
        ((x = .tessa ∧ z = .david) ∨ (x = .jonah ∧ z = .david)) ∧
        ((y = .tessa ∧ z = .david) ∨ (y = .jonah ∧ z = .david))) ∧ x ≠ y
    cases x <;> cases y <;> simp

/-- Example `\label{ex-family}` (`main.tex:288–298`) & joint non-degenerate witness for
Theorems 3.1 and 4.1: `familyModel` satisfies `familyDef`, `H({tessa, jonah, david})`, both
modules `childOfDef` and `siblingDef`, and is `Σ`-isomorphic to `LHM^{CF}(familyProg)`. -/
theorem familyModel_modularization_witness :
    familyProg.IsoToLHM familyModel ∧
      (familyProg.definition.SatisfiesDef familyModel ∧
        familyProg.cf.SatisfiesHerbrandAxiom familyModel) ∧
      ((∀ i : Fin 2, (familyPartition.modules i).SatisfiesDef familyModel) ∧
        familyProg.cf.SatisfiesHerbrandAxiom familyModel) := by
  have htfae := familyProg.program_modularization_tfae familyPartition
    familyPartition_acyclicModDep familyModel
  have h3 : (∀ i : Fin 2, (familyPartition.modules i).SatisfiesDef familyModel) ∧
      familyProg.cf.SatisfiesHerbrandAxiom familyModel :=
    ⟨familyModel_satisfies_modules, familyModel_satisfiesHerbrandAxiom⟩
  have h2 := (htfae.out 3 2).mp h3
  have h1 := (htfae.out 3 1).mp h3
  exact ⟨h1, h2, h3⟩

/-! ## 2. List Membership Program (`member`, Sections 1, 2, 3, and 5) -/

/-- Function symbols for the `member` program (`main.tex:74`): `[]`, numerals `0, 1, 2, …`,
and binary list constructor `|/2`. -/
inductive MemberFun : ℕ → Type
  /-- Empty list constant `[]`. -/
  | nil : MemberFun 0
  /-- Numeral constant `n`. -/
  | num : ℕ → MemberFun 0
  /-- Binary list constructor `|/2`. -/
  | cons : MemberFun 2
  deriving DecidableEq

/-- Relation symbols for the `member` program: `member/2` plus an unconstrained extra predicate
`other/1` (`main.tex:285`). -/
inductive MemberRel : ℕ → Type
  /-- Binary list membership `member/2`. -/
  | member : MemberRel 2
  /-- Unconstrained auxiliary unary predicate (`main.tex:285`). -/
  | other : MemberRel 1
  deriving DecidableEq

/-- First-order language for the `member` program. -/
abbrev memberLang : FirstOrder.Language.{0, 0} where
  Functions := MemberFun
  Relations := MemberRel

/-- Constructor vocabulary `{|/2}` with no constants (Example `\label{ex-member}`,
`main.tex:284`). -/
abbrev memberCFNoConsts : FunVocab memberLang where
  funMem {n} f := match n, f with
    | 2, .cons => True
    | _, _ => False

/-- Example `\label{ex-member}` (`main.tex:284`, part 1): taking `CF = {|/2}` without constants
makes `H(CF)` inconsistent (no structure satisfies it). -/
theorem memberCFNoConsts_inconsistent {M : Type w} (S : memberLang.Structure M) :
    ¬ memberCFNoConsts.SatisfiesHerbrandAxiom S := by
  refine FunVocab.not_satisfiesHerbrandAxiom_of_no_constants (fun c hc ↦ ?_) S
  cases c with
  | nil => exact hc
  | num _ => exact hc

/-- Standard constructor vocabulary `CF = {[], 0, 1, 2, …, |/2}` (`main.tex:74`). -/
abbrev memberCF : FunVocab memberLang where
  funMem _ := True

/-- Base rule `member(x, [x | t]) ←` (`main.tex:71`). -/
def memberBaseRule : DefRule memberLang ℕ where
  head := ⟨2, .member,
    ![Term.var 0, Term.func MemberFun.cons ![Term.var 0, Term.var 1] ]⟩
  body := []

/-- Recursive rule `member(x, [h | t]) ← member(x, t)` (`main.tex:72`). -/
def memberStepRule : DefRule memberLang ℕ where
  head := ⟨2, .member,
    ![Term.var 0, Term.func MemberFun.cons ![Term.var 1, Term.var 2] ]⟩
  body := [.rel ⟨2, .member, ![Term.var 0, Term.var 2]⟩]

/-- Formal definition of `member/2` (`main.tex:70–73`). -/
def memberDef : FormalDef memberLang ℕ where
  rules := {memberBaseRule, memberStepRule}
  nonempty := ⟨memberBaseRule, Set.mem_insert _ _⟩

/-- `memberDef` defines exactly `{member/2}`. -/
theorem memberDef_defPreds : memberDef.defPreds = {⟨2, MemberRel.member⟩} := by
  ext p
  rw [FormalDef.mem_defPreds_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with rfl | rfl <;> rfl
  · rintro rfl
    exact ⟨memberBaseRule, Set.mem_insert _ _, rfl⟩

/-- `memberDef` has no parameter predicates. -/
theorem memberDef_paramRels : memberDef.paramRels = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [FormalDef.mem_paramRels_iff, memberDef_defPreds, Set.mem_singleton_iff]
  rintro ⟨⟨r, hr, hbp⟩, hnot⟩
  rw [DefRule.mem_bodyPreds_iff] at hbp
  obtain ⟨b, hb, hbm⟩ := hbp
  rcases hr with rfl | rfl
  · cases hb
  · simp only [memberStepRule, List.mem_singleton] at hb
    subst hb
    rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm
    exact hnot hbm

/-- Full logic program `Π_member = {H(CF), memberDef}` (`main.tex:69–75, 284–285`). -/
abbrev memberProg : LogicProgram memberLang ℕ where
  cf := memberCF
  definition := memberDef
  all_preds_defined := memberDef_paramRels
  funs_subset_cf _ _ := trivial

/-- Ground term `[]` in `HU(memberCF)`. -/
def memberNil : memberCF.Universe :=
  Term.func ⟨MemberFun.nil, trivial⟩ Fin.elim0

/-- Ground numeral term `n` in `HU(memberCF)`. -/
def memberNum (n : ℕ) : memberCF.Universe :=
  Term.func ⟨MemberFun.num n, trivial⟩ Fin.elim0

/-- Ground list cons term `[h | t]` in `HU(memberCF)`. -/
def memberCons (h t : memberCF.Universe) : memberCF.Universe :=
  Term.func ⟨MemberFun.cons, trivial⟩ ![h, t]

/-- Ground term `[1, 2, 3]` in `HU(memberCF)` (`main.tex:78, 357`). -/
def termOneTwoThree : memberCF.Universe :=
  memberCons (memberNum 1) (memberCons (memberNum 2) (memberCons (memberNum 3) memberNil))

/-- `M ⊨_FO memberDef` characterization on any structure. -/
theorem satisfiesFO_memberDef_iff {M : Type w} (S : memberLang.Structure M) :
    memberDef.SatisfiesFO S ↔
      (∀ x t : M, S.RelMap .member ![x, S.funMap .cons ![x, t] ]) ∧
      (∀ x h t : M, S.RelMap .member ![x, t] →
        S.RelMap .member ![x, S.funMap .cons ![h, t] ]) := by
  rw [FormalDef.satisfiesFO_iff]
  constructor
  · intro hfo
    constructor
    · intro x t
      let v : ℕ → M := fun k ↦ match k with | 0 => x | _ => t
      have hr := (DefRule.holds_iff _ S).mp (hfo memberBaseRule (Set.mem_insert _ _)) v
        (fun _ hb ↦ nomatch hb)
      rw [RelAtom.holds_iff] at hr
      dsimp only [memberBaseRule] at hr
      have hv : (fun i : Fin 2 ↦ @Term.realize memberLang M S ℕ v
          (![Term.var 0, Term.func MemberFun.cons ![Term.var 0, Term.var 1] ] i)) =
          ![x, S.funMap .cons ![x, t] ] := by
        ext i; fin_cases i
        · rfl
        · change S.funMap .cons _ = S.funMap .cons ![x, t]
          congr 1; ext j; fin_cases j <;> rfl
      rwa [hv] at hr
    · intro x h t hxt
      let v : ℕ → M := fun k ↦ match k with | 0 => x | 1 => h | _ => t
      have hr := (DefRule.holds_iff _ S).mp
        (hfo memberStepRule (Set.mem_insert_of_mem _ rfl)) v
      have hbody : ∀ b ∈ memberStepRule.body, b.Holds S v := by
        intro b hb
        simp only [memberStepRule, List.mem_singleton] at hb
        subst hb
        rw [BodyAtom.holds_rel, RelAtom.holds_iff]
        have hv : (fun i : Fin 2 ↦ @Term.realize memberLang M S ℕ v
            (![Term.var 0, Term.var 2] i)) = ![x, t] := by ext i; fin_cases i <;> rfl
        rwa [hv]
      have hhead := hr hbody
      rw [RelAtom.holds_iff] at hhead
      dsimp only [memberStepRule] at hhead
      have hv : (fun i : Fin 2 ↦ @Term.realize memberLang M S ℕ v
          (![Term.var 0, Term.func MemberFun.cons ![Term.var 1, Term.var 2] ] i)) =
          ![x, S.funMap .cons ![h, t] ] := by
        ext i; fin_cases i
        · rfl
        · change S.funMap .cons _ = S.funMap .cons ![h, t]
          congr 1; ext j; fin_cases j <;> rfl
      rwa [hv] at hhead
  · rintro ⟨hbase, hstep⟩ r hr
    rw [DefRule.holds_iff]
    intro v hbody
    rcases hr with rfl | rfl
    · rw [RelAtom.holds_iff]; dsimp only [memberBaseRule]
      have hv : (fun i : Fin 2 ↦ @Term.realize memberLang M S ℕ v
          (![Term.var 0, Term.func MemberFun.cons ![Term.var 0, Term.var 1] ] i)) =
          ![v 0, S.funMap .cons ![v 0, v 1] ] := by
        ext i; fin_cases i
        · rfl
        · change S.funMap .cons _ = S.funMap .cons ![v 0, v 1]
          congr 1; ext j; fin_cases j <;> rfl
      rw [hv]; exact hbase (v 0) (v 1)
    · have hb := hbody _ List.mem_cons_self
      rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
      rw [RelAtom.holds_iff]; dsimp only [memberStepRule] at hb ⊢
      have hv1 : (fun i : Fin 2 ↦ @Term.realize memberLang M S ℕ v
          (![Term.var 0, Term.var 2] i)) = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
      have hv2 : (fun i : Fin 2 ↦ @Term.realize memberLang M S ℕ v
          (![Term.var 0, Term.func MemberFun.cons ![Term.var 1, Term.var 2] ] i)) =
          ![v 0, S.funMap .cons ![v 1, v 2] ] := by
        ext i; fin_cases i
        · rfl
        · change S.funMap .cons _ = S.funMap .cons ![v 1, v 2]
          congr 1; ext j; fin_cases j <;> rfl
      rw [hv1] at hb; rw [hv2]
      exact hstep (v 0) (v 1) (v 2) hb

/-- The all-true Herbrand structure for `member` (`main.tex:78`). -/
@[instance_reducible]
def memberAllTrueModel : memberLang.Structure memberCF.Universe where
  funMap f ts := Term.func ⟨f, trivial⟩ ts
  RelMap _ _ := True

/-- Section 1 (`main.tex:78`): `memberAllTrueModel` satisfies `FO(member)` and `H(CF)` while
making `member(0, [1, 2, 3])` true. -/
theorem memberAllTrueModel_satisfiesFO_and_erroneous :
    memberDef.SatisfiesFO memberAllTrueModel ∧
      memberCF.SatisfiesHerbrandAxiom memberAllTrueModel ∧
      memberAllTrueModel.RelMap .member ![memberNum 0, termOneTwoThree] := by
  refine ⟨(satisfiesFO_memberDef_iff _).mpr ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩, ?_,
    trivial⟩
  rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval]
  have hid : (id : memberCF.Universe → memberCF.Universe) =
      memberCF.evalTerm memberAllTrueModel :=
    memberCF.eq_evalTerm_of_map_fun memberAllTrueModel id (fun _ _ _ ↦ rfl)
  exact ⟨⟨memberNil⟩, hid ▸ Function.bijective_id⟩

/-- The 1-element collapse structure `M'` for `member` (`main.tex:136`). -/
@[instance_reducible]
def memberCollapseModel : memberLang.Structure Unit where
  funMap _ _ := ()
  RelMap _ _ := True

/-- Section 2 (`main.tex:136`): the 1-element structure `M'` satisfies `FO(member)` and makes
`member(0, [1, 2, 3])` true, while failing `H(CF)` (all terms collapse to one element). -/
theorem memberCollapseModel_satisfiesFO_and_not_H :
    memberDef.SatisfiesFO memberCollapseModel ∧
      ¬ memberCF.SatisfiesHerbrandAxiom memberCollapseModel ∧
      memberCollapseModel.RelMap .member
        ![memberCF.evalTerm memberCollapseModel (memberNum 0),
          memberCF.evalTerm memberCollapseModel termOneTwoThree] := by
  refine ⟨(satisfiesFO_memberDef_iff _).mpr ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩, ?_,
    trivial⟩
  rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval]
  rintro ⟨_, hinj, _⟩
  have heq : memberNil = memberNum 0 := hinj (Subsingleton.elim _ _)
  cases heq

/-- Inductive list-membership predicate on `HU(memberCF)` (`main.tex:74–75`): holds iff `x` occurs
along the `|/2`-spine of `l` (`l` need not end with `[]`). -/
inductive IsListMember : memberCF.Universe → memberCF.Universe → Prop
  /-- Base case: `x` is the head of `[x | t]`. -/
  | head (x t : memberCF.Universe) : IsListMember x (memberCons x t)
  /-- Inductive step: `x` is a member of `[h | t]` if `x` is a member of `t`. -/
  | tail (x h t : memberCF.Universe) : IsListMember x t → IsListMember x (memberCons h t)

/-- Inversion lemma for `IsListMember` on `memberCons`. -/
theorem isListMember_cons_iff (x h t : memberCF.Universe) :
    IsListMember x (memberCons h t) ↔ x = h ∨ IsListMember x t := by
  have hcons_inj : ∀ h₁ t₁ h₂ t₂, memberCons h₁ t₁ = memberCons h₂ t₂ → h₁ = h₂ ∧ t₁ = t₂ := by
    intro h₁ t₁ h₂ t₂ heq
    have hts : ![h₁, t₁] = ![h₂, t₂] := eq_of_heq (Term.func.inj heq).2.2
    exact ⟨congrFun hts 0, congrFun hts 1⟩
  constructor
  · intro hm
    generalize hl : memberCons h t = l at hm
    cases hm with
    | head t' =>
      exact Or.inl (hcons_inj h t x t' hl).1.symm
    | tail h' t' hm' =>
      have ⟨_, ht⟩ := hcons_inj h t h' t' hl
      exact Or.inr (ht ▸ hm')
  · rintro (rfl | hm)
    · exact IsListMember.head x t
    · exact IsListMember.tail x h t hm

/-- Inversion lemma: nothing is a member of `[]`. -/
theorem not_isListMember_nil (x : memberCF.Universe) : ¬ IsListMember x memberNil := by
  intro hm
  generalize hl : memberNil = l at hm
  cases hm with
  | head _ =>
    have har : (0 : ℕ) = 2 := (Term.func.inj hl).1
    omega
  | tail _ _ _ =>
    have har : (0 : ℕ) = 2 := (Term.func.inj hl).1
    omega

/-- `member(0, [1, 2, 3])` does NOT hold in `IsListMember`. -/
theorem not_isListMember_zero_oneTwoThree : ¬ IsListMember (memberNum 0) termOneTwoThree := by
  have hnum_ne : ∀ m n : ℕ, m ≠ n → memberNum m ≠ memberNum n := by
    intro m n hne heq
    have hf : (⟨MemberFun.num m, trivial⟩ : memberCF.toLanguage.Functions 0) =
        ⟨MemberFun.num n, trivial⟩ := eq_of_heq (Term.func.inj heq).2.1
    exact hne (MemberFun.num.inj (congrArg Subtype.val hf))
  unfold termOneTwoThree
  rw [isListMember_cons_iff, isListMember_cons_iff, isListMember_cons_iff]
  rintro (h1 | h2 | h3 | hnil)
  · exact hnum_ne 0 1 (by omega) h1
  · exact hnum_ne 0 2 (by omega) h2
  · exact hnum_ne 0 3 (by omega) h3
  · exact not_isListMember_nil (memberNum 0) hnil

/-- Intended Herbrand model of `memberProg` on `HU(memberCF)` with an arbitrary interpretation `P`
of the unconstrained predicate `other/1` (`main.tex:74–75, 285`). -/
@[instance_reducible]
def memberIntendedModel (P : memberCF.Universe → Prop) :
    memberLang.Structure memberCF.Universe where
  funMap f ts := Term.func ⟨f, trivial⟩ ts
  RelMap r xs := match r with
    | .member => IsListMember (xs 0) (xs 1)
    | .other => P (xs 0)

/-- For every choice of `P : HU(memberCF) → Prop`, `memberIntendedModel P` satisfies `memberProg`
(both `memberDef` and `H(memberCF)`). -/
theorem memberIntendedModel_satisfies_program (P : memberCF.Universe → Prop) :
    memberDef.SatisfiesDef (memberIntendedModel P) ∧
      memberCF.SatisfiesHerbrandAxiom (memberIntendedModel P) := by
  constructor
  · rw [FormalDef.satisfiesDef_iff]
    refine ⟨(satisfiesFO_memberDef_iff _).mpr ⟨fun x t ↦ IsListMember.head x t,
        fun x h t hxt ↦ IsListMember.tail x h t hxt⟩, fun S' hparam hfo' n p hpm xs hxs ↦ ?_⟩
    rw [memberDef_defPreds, Set.mem_singleton_iff] at hpm
    cases p with
    | other =>
      have har : (1 : ℕ) = 2 := congrArg Sigma.fst hpm
      omega
    | member =>
      have hvec : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
      rw [hvec] at hxs ⊢
      have hcons_eq : ∀ a b, S'.funMap .cons ![a, b] = memberCons a b := fun a b ↦
        (hparam.funMap (by
          rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
          refine ⟨memberBaseRule, Set.mem_insert _ _, ?_⟩
          rw [DefRule.mem_funSyms_iff]; left; rw [RelAtom.mem_funSyms_iff]
          dsimp only [memberBaseRule]
          exact ⟨1, by simp⟩) ![a, b]).symm
      have ⟨hbase', hstep'⟩ := (satisfiesFO_memberDef_iff S').mp hfo'
      have himp : ∀ x l : memberCF.Universe, IsListMember x l → S'.RelMap .member ![x, l] := by
        intro x l h
        induction h with
        | head t =>
          rw [← hcons_eq x t]
          exact hbase' x t
        | tail h t _ ih =>
          rw [← hcons_eq h t]
          exact hstep' x h t ih
      exact himp (xs 0) (xs 1) hxs
  · rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval]
    have hid : (id : memberCF.Universe → memberCF.Universe) =
        memberCF.evalTerm (memberIntendedModel P) :=
      memberCF.eq_evalTerm_of_map_fun (memberIntendedModel P) id (fun _ _ _ ↦ rfl)
    exact ⟨⟨memberNil⟩, hid ▸ Function.bijective_id⟩

/-- Membership proof that `member/2` lies in `memberProg.progVocab`. -/
theorem member_mem_progVocab : memberProg.progVocab.relMem (n := 2) MemberRel.member := by
  change (⟨2, MemberRel.member⟩ : Σ n, memberLang.Relations n) ∈ memberDef.defPreds
  rw [memberDef_defPreds]
  exact Set.mem_singleton _

/-- Exact characterization of `memberProg.lhm` (`main.tex:74–75`): `member(x, l)` holds in
`LHM^{CF}(member)` if and only if `IsListMember x l`. -/
theorem member_lhm_iff (x l : memberCF.Universe) :
    memberProg.lhm.RelMap ⟨MemberRel.member, member_mem_progVocab⟩
      (memberProg.cfToProgTerm ∘ ![x, l]) ↔ IsListMember x l := by
  have _ : Nonempty memberCF.Universe := ⟨memberNil⟩
  have ⟨hsatD, hsatH⟩ := memberIntendedModel_satisfies_program (fun _ ↦ False)
  have hground := memberProg.groundAtom_iff_lhm hsatD hsatH
    ⟨MemberRel.member, member_mem_progVocab⟩ ![x, l]
  have hid : (id : memberCF.Universe → memberCF.Universe) =
      memberCF.evalTerm (memberIntendedModel (fun _ ↦ False)) :=
    memberCF.eq_evalTerm_of_map_fun _ id (fun _ _ _ ↦ rfl)
  rw [← hground, ← hid]
  exact Iff.rfl

/-- **Section 5 (`main.tex:367`)**: `member(0, [1, 2, 3])` is false in *every* first-order model
of `memberProg`, so `memberProg` semantically entails the classical negation
`¬ member(0, [1, 2, 3])`. -/
theorem member_zero_oneTwoThree_false_in_all_models {M : Type w} [Nonempty M]
    {S : memberLang.Structure M} (hsatD : memberProg.definition.SatisfiesDef S)
    (hsatH : memberProg.cf.SatisfiesHerbrandAxiom S) :
    ¬ S.RelMap .member
        ![memberCF.evalTerm S (memberNum 0), memberCF.evalTerm S termOneTwoThree] := by
  have hfalse : ¬ memberProg.lhm.RelMap ⟨MemberRel.member, member_mem_progVocab⟩
      (memberProg.cfToProgTerm ∘ ![memberNum 0, termOneTwoThree]) := by
    rw [member_lhm_iff]
    exact not_isListMember_zero_oneTwoThree
  have h1 := memberProg.groundAtom_false_in_all_models_of_not_lhm
    ⟨MemberRel.member, member_mem_progVocab⟩
    ![memberNum 0, termOneTwoThree] hfalse hsatD hsatH
  have hcomp : memberCF.evalTerm S ∘ ![memberNum 0, termOneTwoThree] =
      ![memberCF.evalTerm S (memberNum 0), memberCF.evalTerm S termOneTwoThree] := by
    ext i; fin_cases i <;> rfl
  rwa [hcomp] at h1

/-- **Example `\label{ex-member}` (`main.tex:285`)**: Predicates other than `member/2` (such as
`other/1`) are completely unconstrained by `memberProg` — there exist models of `memberProg`
making `other([])` true and models making `other([])` false. -/
theorem member_other_predicate_unconstrained :
    (memberDef.SatisfiesDef (memberIntendedModel (fun _ ↦ True)) ∧
      memberCF.SatisfiesHerbrandAxiom (memberIntendedModel (fun _ ↦ True)) ∧
      (memberIntendedModel (fun _ ↦ True)).RelMap .other ![memberNil]) ∧
    (memberDef.SatisfiesDef (memberIntendedModel (fun _ ↦ False)) ∧
      memberCF.SatisfiesHerbrandAxiom (memberIntendedModel (fun _ ↦ False)) ∧
      ¬ (memberIntendedModel (fun _ ↦ False)).RelMap .other ![memberNil]) :=
  ⟨⟨(memberIntendedModel_satisfies_program _).1, (memberIntendedModel_satisfies_program _).2,
    trivial⟩,
   ⟨(memberIntendedModel_satisfies_program _).1, (memberIntendedModel_satisfies_program _).2,
    id⟩⟩

end Papers.arxiv_2304_13430
