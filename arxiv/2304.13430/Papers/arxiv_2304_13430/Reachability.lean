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

public import Papers.arxiv_2304_13430.Semantics
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Reachability Example, FO Non-Expressibility, and Clark Completion Counterexample

This file formalizes the graph reachability definition `D_R`, Example 2.1, and Footnotes 5 and 6
from Section 2 of Marc Denecker and David S. Warren,
*"The Logic of Logic Programming"* (`arXiv:2304.13430`):

- **Reachability definition `D_R` (`reachLang`, `reachDef`, `main.tex:169–175, 204–207`)**:
  `R(x, y) ← G(x, y)` and `R(x, z) ← R(x, y), G(y, z)`.
  - Proved inductive (`reachDef_isInductive`, Definition 2.6).
  - Contains no function or constant symbols, so it has no Herbrand structures
    (`reachDef_no_herbrand_structures`, `main.tex:237`).
  - Exact semantics across all first-order structures (`satisfiesDef_reachDef_iff`):
    `M ⊨_D D_R ↔ R^M = Relation.TransGen G^M` (`main.tex:237`).
- **Example 2.1 concrete 3-element model (`ThreeNode`, `reachExampleModel`, `main.tex:238–240`)**:
  `U = {a, b, c}`, `G = {(a,b), (b,a), (c,c)}`, `R = {(a,a), (b,b), (c,c), (a,b), (b,a)}`
  satisfies `D_R` (`reachExampleModel_satisfiesDef`), serving as a concrete non-degenerate
  witness for Theorems 2.1 and 2.2.
- **Footnote `\label{foot-completion}` (`main.tex:241`)**: Adding `(a, c)` and `(b, c)` to `R`
  yields a structure `reachClarkModel` that satisfies the Clark completion of `D_R`
  (`reachClarkModel_satisfiesClarkCompletion`) yet does not satisfy `D_R`
  (`reachClarkModel_not_satisfiesDef`).
- **Footnote `\label{foot-reach}` (`main.tex:241`)**: Full compactness proof (via
  `FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`) that "`R` is the
  reachability relation of `G`" (equivalently, `M ⊨_D D_R`) is not expressible by any
  first-order theory (`reachability_not_fo_expressible`,
  `reachDef_not_fo_expressible`).
-/

public section

namespace Papers.arxiv_2304_13430

open FirstOrder FirstOrder.Language

universe w

/-! ## Reachability Vocabulary and Formal Definition `D_R` -/

/-- Binary relation symbols for graph reachability: edge relation `G` and reachability `R`. -/
inductive ReachRel : ℕ → Type
  /-- Edge relation `G/2`. -/
  | edge : ReachRel 2
  /-- Reachability relation `R/2`. -/
  | reach : ReachRel 2
  deriving DecidableEq

/-- Purely relational language `{G/2, R/2}` for the reachability definition `D_R`
(`main.tex:204–207, 237`). -/
abbrev reachLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations := ReachRel

/-- Base rule `R(x₀, x₁) ← G(x₀, x₁)` of `D_R` (`main.tex:205`). -/
def reachBaseRule : DefRule reachLang ℕ where
  head := ⟨2, .reach, ![Term.var 0, Term.var 1]⟩
  body := [.rel ⟨2, .edge, ![Term.var 0, Term.var 1]⟩]

/-- Inductive rule `R(x₀, x₂) ← R(x₀, x₁), G(x₁, x₂)` of `D_R` (`main.tex:206`). -/
def reachStepRule : DefRule reachLang ℕ where
  head := ⟨2, .reach, ![Term.var 0, Term.var 2]⟩
  body :=
    [.rel ⟨2, .reach, ![Term.var 0, Term.var 1]⟩,
     .rel ⟨2, .edge, ![Term.var 1, Term.var 2]⟩]

/-- Formal definition `D_R` of graph reachability (`main.tex:204–207`). -/
def reachDef : FormalDef reachLang ℕ where
  rules := {reachBaseRule, reachStepRule}
  nonempty := ⟨reachBaseRule, Set.mem_insert _ _⟩

/-- `D_R` defines exactly the predicate `R/2`. -/
theorem reachDef_defPreds : reachDef.defPreds = {⟨2, ReachRel.reach⟩} := by
  ext p
  rw [FormalDef.mem_defPreds_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with rfl | rfl <;> rfl
  · rintro rfl
    exact ⟨reachBaseRule, Set.mem_insert _ _, rfl⟩

/-- `D_R` has `G/2` as its unique parameter predicate. -/
theorem reachDef_paramRels : reachDef.paramRels = {⟨2, ReachRel.edge⟩} := by
  ext p
  rw [FormalDef.mem_paramRels_iff, reachDef_defPreds, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨r, hr, hbp⟩, hnot⟩
    rw [DefRule.mem_bodyPreds_iff] at hbp
    obtain ⟨b, hb, hpm⟩ := hbp
    rcases hr with rfl | rfl
    · simp only [reachBaseRule, List.mem_singleton] at hb
      subst hb
      rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hpm
      exact hpm
    · simp only [reachStepRule, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hpm
        exact (hnot hpm).elim
      · rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hpm
        exact hpm
  · rintro rfl
    refine ⟨⟨reachBaseRule, Set.mem_insert _ _, ?_⟩, ?_⟩
    · rw [DefRule.mem_bodyPreds_iff]
      exact ⟨.rel ⟨2, .edge, ![Term.var 0, Term.var 1]⟩, List.mem_cons_self, by simp⟩
    · intro h
      have hval : ReachRel.edge = ReachRel.reach := eq_of_heq (Sigma.mk.inj h).2
      cases hval

/-- `D_R` is an inductive definition (`main.tex:192–194, 204–207`): `(R, R)` is a cycle in its
dependency graph. -/
theorem reachDef_isInductive : reachDef.IsInductive := by
  rw [FormalDef.isInductive_iff]
  refine ⟨⟨2, ReachRel.reach⟩, Relation.TransGen.single ?_⟩
  rw [FormalDef.depEdge_iff]
  refine ⟨reachStepRule, Set.mem_insert_of_mem _ rfl, rfl, ?_⟩
  rw [DefRule.mem_bodyPreds_iff]
  exact ⟨.rel ⟨2, .reach, ![Term.var 0, Term.var 1]⟩, List.mem_cons_self, by simp⟩

/-- `D_R` contains only predicate symbols and has no Herbrand structures (`main.tex:237`). -/
theorem reachDef_no_herbrand_structures : IsEmpty (HerbrandUniverse reachLang) := by
  refine ⟨fun t ↦ ?_⟩
  have hne : Nonempty (HerbrandUniverse reachLang) := ⟨t⟩
  obtain ⟨c⟩ := (nonempty_herbrandUniverse_iff reachLang).mp hne
  exact c.elim

/-- `M ⊨_FO D_R` holds iff `R^M` contains `G^M` and is closed under right-composition with `G^M`. -/
theorem satisfiesFO_reachDef_iff {M : Type w} (S : reachLang.Structure M) :
    reachDef.SatisfiesFO S ↔
      (∀ x y : M, S.RelMap .edge ![x, y] → S.RelMap .reach ![x, y]) ∧
      (∀ x y z : M, S.RelMap .reach ![x, y] → S.RelMap .edge ![y, z] →
        S.RelMap .reach ![x, z]) := by
  rw [FormalDef.satisfiesFO_iff]
  constructor
  · intro hfo
    constructor
    · intro x y hxy
      have h1 := (DefRule.holds_iff _ _).mp (hfo reachBaseRule (Set.mem_insert _ _))
        (fun k ↦ match k with | 0 => x | _ => y)
      have hbody :
          ∀ b ∈ reachBaseRule.body, b.Holds S (fun k ↦ match k with | 0 => x | _ => y) := by
        intro b hb
        simp only [reachBaseRule, List.mem_singleton] at hb
        subst hb
        rw [BodyAtom.holds_rel, RelAtom.holds_iff]
        have hvec : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ
            (fun k ↦ match k with | 0 => x | _ => y) (![Term.var 0, Term.var 1] i)) = ![x, y] := by
          ext i; fin_cases i <;> rfl
        rw [hvec]
        exact hxy
      have hhead := h1 hbody
      rw [RelAtom.holds_iff] at hhead
      dsimp only [reachBaseRule] at hhead
      have hvec : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ
          (fun k ↦ match k with | 0 => x | _ => y) (![Term.var 0, Term.var 1] i)) = ![x, y] := by
        ext i; fin_cases i <;> rfl
      rwa [hvec] at hhead
    · intro x y z hxy hyz
      let v : ℕ → M := fun k ↦ match k with | 0 => x | 1 => y | _ => z
      have h1 := (DefRule.holds_iff _ _).mp
        (hfo reachStepRule (Set.mem_insert_of_mem _ rfl)) v
      have hbody : ∀ b ∈ reachStepRule.body, b.Holds S v := by
        intro b hb
        simp only [reachStepRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          have hvec : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ v
              (![Term.var 0, Term.var 1] i)) = ![x, y] := by
            ext i; fin_cases i <;> rfl
          rwa [hvec]
        · rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          have hvec : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ v
              (![Term.var 1, Term.var 2] i)) = ![y, z] := by
            ext i; fin_cases i <;> rfl
          rwa [hvec]
      have hhead := h1 hbody
      rw [RelAtom.holds_iff] at hhead
      dsimp only [reachStepRule] at hhead
      have hvec : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ v
          (![Term.var 0, Term.var 2] i)) = ![x, z] := by
        ext i; fin_cases i <;> rfl
      rwa [hvec] at hhead
  · rintro ⟨hbase, hstep⟩ r hr
    rw [DefRule.holds_iff]
    intro v hbody
    rcases hr with rfl | rfl
    · have hb := hbody _ List.mem_cons_self
      rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
      rw [RelAtom.holds_iff]
      dsimp only [reachBaseRule] at hb ⊢
      have hvec : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ v
          (![Term.var 0, Term.var 1] i)) = ![v 0, v 1] := by
        ext i; fin_cases i <;> rfl
      rw [hvec] at hb ⊢
      exact hbase (v 0) (v 1) hb
    · have hb₁ := hbody _ List.mem_cons_self
      have hb₂ := hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb₁ hb₂
      rw [RelAtom.holds_iff]
      dsimp only [reachStepRule] at hb₁ hb₂ ⊢
      have hvec₁ : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ v
          (![Term.var 0, Term.var 1] i)) = ![v 0, v 1] := by
        ext i; fin_cases i <;> rfl
      have hvec₂ : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ v
          (![Term.var 1, Term.var 2] i)) = ![v 1, v 2] := by
        ext i; fin_cases i <;> rfl
      have hvec₃ : (fun i : Fin 2 ↦ @Term.realize reachLang M S ℕ v
          (![Term.var 0, Term.var 2] i)) = ![v 0, v 2] := by
        ext i; fin_cases i <;> rfl
      rw [hvec₁] at hb₁
      rw [hvec₂] at hb₂
      rw [hvec₃]
      exact hstep (v 0) (v 1) (v 2) hb₁ hb₂

/-- Example 2.1 (`main.tex:237`): In every first-order model `M` of `D_R` in `L_D`, the
interpretation of `R` is exactly the reachability relation (transitive closure) of `G`. -/
theorem satisfiesDef_reachDef_iff {M : Type w} (S : reachLang.Structure M) :
    reachDef.SatisfiesDef S ↔
      ∀ x y : M, S.RelMap .reach ![x, y] ↔
        Relation.TransGen (fun u v ↦ S.RelMap .edge ![u, v]) x y := by
  let S_tc : reachLang.Structure M := {
    funMap := fun f _ ↦ f.elim
    RelMap := fun r xs ↦ match r with
      | .edge => S.RelMap .edge xs
      | .reach => Relation.TransGen (fun u v ↦ S.RelMap .edge ![u, v]) (xs 0) (xs 1)
  }
  have hS_tc_fo : reachDef.SatisfiesFO S_tc := by
    rw [satisfiesFO_reachDef_iff]
    refine ⟨fun x y hxy ↦ Relation.TransGen.single hxy,
      fun x y z hxy hyz ↦ Relation.TransGen.tail hxy hyz⟩
  have hS_tc_param : reachDef.paramVocab.AgreesOn S S_tc := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun f _ _ ↦ f.elim, fun r hr xs ↦ ?_⟩
    rw [FormalDef.paramVocab_relMem, reachDef_paramRels, Set.mem_singleton_iff] at hr
    cases r with
    | edge => exact Iff.rfl
    | reach =>
      have hval : ReachRel.reach = ReachRel.edge := eq_of_heq (Sigma.mk.inj hr).2
      cases hval
  constructor
  · intro hsat x y
    have ⟨hbase, hstep⟩ := (satisfiesFO_reachDef_iff S).mp hsat.satisfiesFO
    constructor
    · intro hxy
      exact hsat.minimal hS_tc_param hS_tc_fo
        (by rw [reachDef_defPreds]; exact Set.mem_singleton _) hxy
    · intro htc
      induction htc with
      | single h => exact hbase _ _ h
      | tail _ h ih => exact hstep _ _ _ ih h
  · intro hiff
    rw [FormalDef.satisfiesDef_iff]
    refine ⟨?_, fun S' hparam hfo' n p hp xs hxs ↦ ?_⟩
    · rw [satisfiesFO_reachDef_iff]
      refine ⟨fun x y hxy ↦ (hiff x y).mpr (Relation.TransGen.single hxy),
        fun x y z hxy hyz ↦ (hiff x z).mpr (Relation.TransGen.tail ((hiff x y).mp hxy) hyz)⟩
    · rw [reachDef_defPreds, Set.mem_singleton_iff] at hp
      cases p with
      | edge =>
        have hval : ReachRel.edge = ReachRel.reach := eq_of_heq (Sigma.mk.inj hp).2
        cases hval
      | reach =>
        have hvec : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
        rw [hvec] at hxs ⊢
        have htc : Relation.TransGen (fun u v ↦ S.RelMap .edge ![u, v]) (xs 0) (xs 1) :=
          (hiff (xs 0) (xs 1)).mp hxs
        have ⟨hbase', hstep'⟩ := (satisfiesFO_reachDef_iff S').mp hfo'
        have hmem_edge :
            reachDef.paramVocab.relMem (n := 2) (ReachRel.edge : reachLang.Relations 2) := by
          rw [FormalDef.paramVocab_relMem, reachDef_paramRels]
          exact Set.mem_singleton _
        have hedge : ∀ u v, S.RelMap .edge ![u, v] → S'.RelMap .edge ![u, v] := fun u v h ↦
          (hparam.relMap hmem_edge ![u, v]).mp h
        have himp : ∀ u v : M,
            Relation.TransGen (fun p q ↦ S.RelMap .edge ![p, q]) u v →
            S'.RelMap .reach ![u, v] := by
          intro u v h
          induction h with
          | single h1 => exact hbase' _ _ (hedge _ _ h1)
          | tail _ h1 ih => exact hstep' _ _ _ ih (hedge _ _ h1)
        exact himp (xs 0) (xs 1) htc

/-! ## Example 2.1 Concrete Model and Footnote `foot-completion` Counterexample -/

/-- Three-element universe `{a, b, c}` for Example 2.1 (`main.tex:238`). -/
inductive ThreeNode : Type
  /-- Vertex `a`. -/
  | a
  /-- Vertex `b`. -/
  | b
  /-- Vertex `c`. -/
  | c
  deriving DecidableEq

/-- `ThreeNode` is nonempty. -/
instance : Nonempty ThreeNode := ⟨.a⟩

/-- Edge relation `G^M = {(a, b), (b, a), (c, c)}` of Example 2.1 (`main.tex:238`). -/
def exampleEdge : ThreeNode → ThreeNode → Prop
  | .a, .b => True
  | .b, .a => True
  | .c, .c => True
  | _, _ => False

/-- Reachability relation `R^M = {(a, a), (b, b), (c, c), (a, b), (b, a)}` (`main.tex:238`). -/
def exampleReach : ThreeNode → ThreeNode → Prop
  | .a, .a => True
  | .b, .b => True
  | .c, .c => True
  | .a, .b => True
  | .b, .a => True
  | _, _ => False

/-- Structure `M` of Example 2.1 (`main.tex:238`). -/
@[instance_reducible]
def reachExampleModel : reachLang.Structure ThreeNode where
  funMap f _ := f.elim
  RelMap r xs := match r with
    | .edge => exampleEdge (xs 0) (xs 1)
    | .reach => exampleReach (xs 0) (xs 1)

/-- Example 2.1 (`main.tex:238–239`): The concrete 3-element structure `reachExampleModel`
satisfies `D_R` in `L_D` (also serving as a non-degenerate intended-domain witness for
Theorems 2.1 and 2.2). -/
theorem reachExampleModel_satisfiesDef : reachDef.SatisfiesDef reachExampleModel := by
  rw [satisfiesDef_reachDef_iff]
  intro x y
  constructor
  · intro hxy
    cases x <;> cases y
    · exact Relation.TransGen.tail (Relation.TransGen.single (b := ThreeNode.b) trivial) trivial
    · exact Relation.TransGen.single trivial
    · exact hxy.elim
    · exact Relation.TransGen.single trivial
    · exact Relation.TransGen.tail (Relation.TransGen.single (b := ThreeNode.a) trivial) trivial
    · exact hxy.elim
    · exact hxy.elim
    · exact hxy.elim
    · exact Relation.TransGen.single trivial
  · intro htc
    induction htc with
    | @single v h =>
      change exampleEdge x v at h
      change exampleReach x v
      cases x <;> cases v <;> simp [exampleEdge, exampleReach] at h ⊢
    | @tail v w _ h ih =>
      change exampleEdge v w at h
      change exampleReach x v at ih
      change exampleReach x w
      cases x <;> cases v <;> cases w <;> simp [exampleEdge, exampleReach] at ih h ⊢

/-- Extended relation `R' = R^M ∪ {(a, c), (b, c)}` from Footnote `foot-completion`
(`main.tex:241`). -/
def clarkExtraReach : ThreeNode → ThreeNode → Prop
  | .c, .a => False
  | .c, .b => False
  | _, _ => True

/-- Structure obtained from Example 2.1 by adding `(a, c)` and `(b, c)` to `R`
(Footnote `foot-completion`, `main.tex:241`). -/
@[instance_reducible]
def reachClarkModel : reachLang.Structure ThreeNode where
  funMap f _ := f.elim
  RelMap r xs := match r with
    | .edge => exampleEdge (xs 0) (xs 1)
    | .reach => clarkExtraReach (xs 0) (xs 1)

/-- Footnote `\label{foot-completion}` (`main.tex:241`, part 1): `reachClarkModel` satisfies the
Clark completion of `D_R`. -/
theorem reachClarkModel_satisfiesClarkCompletion :
    reachDef.SatisfiesClarkCompletion reachClarkModel := by
  rw [FormalDef.satisfiesClarkCompletion_iff]
  intro n p hp xs
  rw [reachDef_defPreds, Set.mem_singleton_iff] at hp
  cases p with
  | edge =>
    have hval : ReachRel.edge = ReachRel.reach := eq_of_heq (Sigma.mk.inj hp).2
    cases hval
  | reach =>
    have hbaseWit : ∀ (u v : ThreeNode), xs 0 = u → xs 1 = v → exampleEdge u v →
        ∃ r ∈ reachDef.rules, ∃ hpred : r.head.pred = ⟨2, ReachRel.reach⟩,
          ∃ val : ℕ → ThreeNode,
            (∀ b ∈ r.body, b.Holds reachClarkModel val) ∧
            ∀ i : Fin 2, @Term.realize reachLang ThreeNode reachClarkModel ℕ val
              (r.head.args (Fin.cast (congrArg Sigma.fst hpred).symm i)) = xs i := by
      intro u v hu hv huv
      refine ⟨reachBaseRule, Set.mem_insert _ _, rfl, fun k ↦ match k with | 0 => u | _ => v,
        ?_, ?_⟩
      · intro b hb
        simp only [reachBaseRule, List.mem_singleton] at hb
        subst hb
        rw [BodyAtom.holds_rel, RelAtom.holds_iff]
        exact huv
      · intro i; fin_cases i <;> simp [reachBaseRule, hu, hv]
    have hstepWit : ∀ (u w v : ThreeNode), xs 0 = u → xs 1 = v →
        clarkExtraReach u w → exampleEdge w v →
        ∃ r ∈ reachDef.rules, ∃ hpred : r.head.pred = ⟨2, ReachRel.reach⟩,
          ∃ val : ℕ → ThreeNode,
            (∀ b ∈ r.body, b.Holds reachClarkModel val) ∧
            ∀ i : Fin 2, @Term.realize reachLang ThreeNode reachClarkModel ℕ val
              (r.head.args (Fin.cast (congrArg Sigma.fst hpred).symm i)) = xs i := by
      intro u w v hu hv huw hwv
      refine ⟨reachStepRule, Set.mem_insert_of_mem _ rfl, rfl,
        fun k ↦ match k with | 0 => u | 1 => w | _ => v, ?_, ?_⟩
      · intro b hb
        simp only [reachStepRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [BodyAtom.holds_rel, RelAtom.holds_iff]; exact huw
        · rw [BodyAtom.holds_rel, RelAtom.holds_iff]; exact hwv
      · intro i; fin_cases i <;> simp [reachStepRule, hu, hv]
    constructor
    · intro hxs
      cases hx0 : xs 0 <;> cases hx1 : xs 1
      · exact hstepWit .a .b .a hx0 hx1 trivial trivial
      · exact hbaseWit .a .b hx0 hx1 trivial
      · exact hstepWit .a .c .c hx0 hx1 trivial trivial
      · exact hbaseWit .b .a hx0 hx1 trivial
      · exact hstepWit .b .a .b hx0 hx1 trivial trivial
      · exact hstepWit .b .c .c hx0 hx1 trivial trivial
      · change clarkExtraReach (xs 0) (xs 1) at hxs
        rw [hx0, hx1] at hxs; exact hxs.elim
      · change clarkExtraReach (xs 0) (xs 1) at hxs
        rw [hx0, hx1] at hxs; exact hxs.elim
      · exact hbaseWit .c .c hx0 hx1 trivial
    · rintro ⟨r, hr, hpred, v, hbody, hargs⟩
      have h0 := hargs 0
      have h1 := hargs 1
      rcases hr with rfl | rfl
      · have hb := hbody _ List.mem_cons_self
        rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
        change clarkExtraReach (xs 0) (xs 1)
        change exampleEdge (v 0) (v 1) at hb
        change v 0 = xs 0 at h0
        change v 1 = xs 1 at h1
        rw [← h0, ← h1]
        cases hv0 : v 0 <;> cases hv1 : v 1 <;>
          simp [hv0, hv1, exampleEdge, clarkExtraReach] at hb ⊢
      · have hb₁ := hbody _ List.mem_cons_self
        have hb₂ := hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb₁ hb₂
        change clarkExtraReach (xs 0) (xs 1)
        change clarkExtraReach (v 0) (v 1) at hb₁
        change exampleEdge (v 1) (v 2) at hb₂
        change v 0 = xs 0 at h0
        change v 2 = xs 1 at h1
        rw [← h0, ← h1]
        cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;>
          simp [hv0, hv1, hv2, exampleEdge, clarkExtraReach] at hb₁ hb₂ ⊢

/-- Footnote `\label{foot-completion}` (`main.tex:241`, part 2): `reachClarkModel` does NOT
satisfy `D_R` in `L_D` (since `(a, c) ∈ R'` while `c` is not reachable from `a` in `G`). -/
theorem reachClarkModel_not_satisfiesDef : ¬ reachDef.SatisfiesDef reachClarkModel := by
  rw [satisfiesDef_reachDef_iff]
  intro hiff
  have htc : Relation.TransGen (fun u v ↦ reachClarkModel.RelMap .edge ![u, v]) .a .c :=
    (hiff .a .c).mp trivial
  have hclosed : ∀ u v : ThreeNode,
      Relation.TransGen (fun x y ↦ reachClarkModel.RelMap .edge ![x, y]) u v →
      (u = .a ∨ u = .b) → (v = .a ∨ v = .b) := by
    intro u v h
    induction h with
    | @single y hxy =>
      change exampleEdge u y at hxy
      intro hx
      cases u <;> cases y <;> simp [exampleEdge] at hxy hx ⊢
    | @tail y z _ hyz ih =>
      change exampleEdge y z at hyz
      intro hx
      have hy := ih hx
      cases y <;> cases z <;> simp [exampleEdge] at hyz hy ⊢
  rcases hclosed .a .c htc (Or.inl rfl) with h | h <;> cases h

/-! ## Footnote `foot-reach`: First-Order Non-Expressibility of Reachability -/

section NonExpressibility

/-- Expanded language `reachLang[[Bool]]` with two new constants `A = con false`, `B = con true`. -/
private abbrev reachLangAB : FirstOrder.Language.{0, 0} := reachLang[[Bool]]

/-- Constant term `A` (`false`) in `reachLangAB`. -/
private def constATerm {n : ℕ} : reachLangAB.Term (Empty ⊕ Fin n) :=
  (reachLang.con false).term

/-- Constant term `B` (`true`) in `reachLangAB`. -/
private def constBTerm {n : ℕ} : reachLangAB.Term (Empty ⊕ Fin n) :=
  (reachLang.con true).term

/-- The `j`-th vertex term along a path of `k + 1` edges from `A` (`j = 0`) through `x₀, …, x_{k-1}`
to `B` (`j = k + 1`). -/
private def pathVertexTerm (k j : ℕ) : reachLangAB.Term (Empty ⊕ Fin k) :=
  if j = 0 then constATerm
  else if h : j - 1 < k then Term.var (Sum.inr ⟨j - 1, h⟩)
  else constBTerm

/-- Realization value of `pathVertexTerm k j` in a structure with endpoints `a, b` and intermediate
vertices `xs : Fin k → M`. -/
private def pathVertexVal {M : Type*} (a b : M) {k : ℕ} (xs : Fin k → M) (j : ℕ) : M :=
  if j = 0 then a
  else if h : j - 1 < k then xs ⟨j - 1, h⟩
  else b

private theorem realize_pathVertexTerm {M : Type*} [reachLangAB.Structure M]
    (k j : ℕ) (xs : Fin k → M) :
    (pathVertexTerm k j).realize (Sum.elim Empty.elim xs) =
      pathVertexVal (reachLang.con false : M) (reachLang.con true : M) xs j := by
  unfold pathVertexTerm pathVertexVal
  split_ifs with h0 h1
  · exact Term.realize_constants
  · rfl
  · exact Term.realize_constants

/-- Edge relation symbol in `reachLangAB`. -/
private noncomputable def edgeAB : reachLangAB.Relations 2 := Sum.inl ReachRel.edge

/-- Reachability relation symbol in `reachLangAB`. -/
private noncomputable def reachAB : reachLangAB.Relations 2 := Sum.inl ReachRel.reach

/-- Quantifier-free formula asserting that `(A, x₀, …, x_{k-1}, B)` is a directed `G`-path of
length `k + 1`. -/
private noncomputable def pathEdgesQF (k : ℕ) : ℕ → reachLangAB.BoundedFormula Empty k
  | 0 => ⊤
  | m + 1 =>
    pathEdgesQF k m ⊓
      Relations.boundedFormula₂ edgeAB (pathVertexTerm k m) (pathVertexTerm k (m + 1))

private theorem realize_pathEdgesQF {M : Type*} [reachLangAB.Structure M]
    (v : Empty → M) (k m : ℕ) (xs : Fin k → M) :
    (pathEdgesQF k m).Realize v xs ↔
      ∀ j < m, Structure.RelMap edgeAB
        ![pathVertexVal (reachLang.con false : M) (reachLang.con true : M) xs j,
          pathVertexVal (reachLang.con false : M) (reachLang.con true : M) xs (j + 1)] := by
  have hv : v = Empty.elim := Subsingleton.elim _ _
  subst hv
  induction m with
  | zero =>
    simp [pathEdgesQF]
  | succ m ih =>
    simp only [pathEdgesQF, BoundedFormula.realize_inf, BoundedFormula.realize_rel₂,
      realize_pathVertexTerm]
    constructor
    · rintro ⟨hprev, hlast⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ih.mp hprev j hlt
      · exact hlast
    · intro hall
      exact ⟨ih.mpr (fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)), hall m (Nat.lt_succ_self m)⟩

/-- Sentence `R(A, B)` in `reachLangAB`. -/
private noncomputable def sentReachAB : reachLangAB.Sentence :=
  Relations.boundedFormula₂ reachAB constATerm constBTerm

private theorem realize_sentReachAB {M : Type*} [reachLangAB.Structure M] :
    (M ⊨ sentReachAB) ↔
      Structure.RelMap reachAB
        ![(reachLang.con false : M), (reachLang.con true : M)] := by
  change BoundedFormula.Realize sentReachAB (default : Empty → M) (default : Fin 0 → M) ↔ _
  unfold sentReachAB
  rw [BoundedFormula.realize_rel₂]
  simp only [constATerm, constBTerm, Term.realize_constants]

/-- Sentence `ψ_{k+1}` asserting there is no directed `G`-path of length `k + 1` from `A` to `B`. -/
private noncomputable def sentNoPathOfLen (k : ℕ) : reachLangAB.Sentence :=
  (pathEdgesQF k (k + 1)).not.alls

private theorem realize_sentNoPathOfLen {M : Type*} [reachLangAB.Structure M] (k : ℕ) :
    (M ⊨ sentNoPathOfLen k) ↔
      ∀ xs : Fin k → M, ¬ ∀ j < k + 1,
        Structure.RelMap edgeAB
          ![pathVertexVal (reachLang.con false : M) (reachLang.con true : M) xs j,
            pathVertexVal (reachLang.con false : M) (reachLang.con true : M) xs (j + 1)] := by
  change Formula.Realize (sentNoPathOfLen k) (default : Empty → M) ↔ _
  unfold sentNoPathOfLen
  rw [BoundedFormula.realize_alls]
  refine forall_congr' fun xs ↦ ?_
  rw [BoundedFormula.realize_not, realize_pathEdgesQF]

private theorem exists_path_of_transGen {M : Type*} {G : M → M → Prop} {a b : M}
    (h : Relation.TransGen G a b) :
    ∃ k : ℕ, ∃ xs : Fin k → M, ∀ j < k + 1,
      G (pathVertexVal a b xs j) (pathVertexVal a b xs (j + 1)) := by
  induction h with
  | @single v huv =>
    refine ⟨0, Fin.elim0, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simpa [pathVertexVal] using huv
  | @tail v w _ hvw ih =>
    obtain ⟨k, xs, hxs⟩ := ih
    let xs' : Fin (k + 1) → M := Fin.snoc xs v
    refine ⟨k + 1, xs', fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hstep := hxs j hlt
      have hleft : pathVertexVal a w xs' j = pathVertexVal a v xs j := by
        unfold pathVertexVal
        by_cases hj0 : j = 0
        · simp [hj0]
        · have hj1 : j - 1 < k := by omega
          have hj1' : j - 1 < k + 1 := by omega
          simp only [hj0, ite_false, hj1, hj1', dite_true]
          exact Fin.snoc_castSucc (α := fun _ ↦ M) v xs ⟨j - 1, hj1⟩
      have hright : pathVertexVal a w xs' (j + 1) = pathVertexVal a v xs (j + 1) := by
        unfold pathVertexVal
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        by_cases hjk : j < k
        · have hjk' : j < k + 1 := by omega
          simp only [hjk, hjk', dite_true]
          exact Fin.snoc_castSucc (α := fun _ ↦ M) v xs ⟨j, hjk⟩
        · have hjeq : j = k := by omega
          rw [hjeq]
          have hklt : k < k + 1 := Nat.lt_succ_self k
          simp only [lt_irrefl, dite_false, hklt, dite_true]
          exact Fin.snoc_last (α := fun _ ↦ M) v xs
      rw [hleft, hright]
      exact hstep
    · have hleft : pathVertexVal a w xs' (k + 1) = v := by
        unfold pathVertexVal
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.lt_succ_self, dite_true]
        exact Fin.snoc_last (α := fun _ ↦ M) v xs
      have hright : pathVertexVal a w xs' (k + 2) = w := by
        unfold pathVertexVal
        have hsub : k + 2 - 1 = k + 1 := by omega
        simp [hsub]
      rw [hleft, hright]
      exact hvw

/-- Directed path structure on `Fin (N + 2)` with `G(i, j) ↔ i + 1 = j`, `R(i, j) ↔ i < j`,
`A = 0`, `B = N + 1`. -/
@[instance_reducible]
private def finPathReachStructure (N : ℕ) : reachLang.Structure (Fin (N + 2)) where
  funMap f _ := f.elim
  RelMap r xs := match r with
    | .edge => (xs 0).val + 1 = (xs 1).val
    | .reach => (xs 0).val < (xs 1).val

private theorem finPathReachStructure_satisfiesDef (N : ℕ) :
    reachDef.SatisfiesDef (finPathReachStructure N) := by
  rw [satisfiesDef_reachDef_iff]
  intro x y
  constructor
  · intro hlt
    change x.val < y.val at hlt
    have hdiff : ∀ d : ℕ, ∀ u v : Fin (N + 2), u.val + (d + 1) = v.val →
        Relation.TransGen (fun p q : Fin (N + 2) ↦ p.val + 1 = q.val) u v := by
      intro d
      induction d with
      | zero =>
        intro u v huv
        exact Relation.TransGen.single huv
      | succ d ih =>
        intro u v huv
        let w : Fin (N + 2) := ⟨u.val + (d + 1), by omega⟩
        exact Relation.TransGen.tail (ih u w rfl) (by change u.val + (d + 1) + 1 = v.val; omega)
    exact hdiff (y.val - x.val - 1) x y (by omega)
  · intro htc
    induction htc with
    | @single b h =>
      change x.val + 1 = b.val at h
      change x.val < b.val
      omega
    | @tail b c _ h ih =>
      change b.val + 1 = c.val at h
      change x.val < b.val at ih
      change x.val < c.val
      omega

/-- **Footnote `\label{foot-reach}` (`main.tex:241`)**: Graph reachability (`M ⊨_D D_R`) is not
expressible by any first-order theory `Ψ` over `reachLang`. -/
theorem reachDef_not_fo_expressible :
    ¬ ∃ Ψ : reachLang.Theory,
      ∀ (M : Type) [Nonempty M] [S : reachLang.Structure M],
        (M ⊨ Ψ) ↔ reachDef.SatisfiesDef S := by
  rintro ⟨Ψ, hΨ⟩
  let φ : reachLang →ᴸ reachLangAB := reachLang.lhomWithConstants Bool
  let T : reachLangAB.Theory := φ.onTheory Ψ ∪ {sentReachAB} ∪ Set.range sentNoPathOfLen
  have hunsat : ¬ T.IsSatisfiable := by
    rintro ⟨M⟩
    have hM_T : M ⊨ T := Theory.ModelType.is_model M
    have hM_onΨ : M ⊨ φ.onTheory Ψ :=
      hM_T.mono (Set.subset_union_of_subset_left Set.subset_union_left _)
    have hM_reach : M ⊨ sentReachAB :=
      Theory.realize_sentence_of_mem (T := T)
        (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _)))
    have hM_nopath : ∀ k : ℕ, M ⊨ sentNoPathOfLen k := fun k ↦
      Theory.realize_sentence_of_mem (T := T) (Set.mem_union_right _ ⟨k, rfl⟩)
    let S_red : reachLang.Structure M := φ.reduct M
    have hred_Ψ : @Theory.Model reachLang M S_red Ψ := by
      let _ := S_red
      exact (φ.onTheory_model Ψ).mp hM_onΨ
    have hsatD : reachDef.SatisfiesDef S_red := (@hΨ M _ S_red).mp hred_Ψ
    have htc : Relation.TransGen (fun u v : M ↦ S_red.RelMap .edge ![u, v])
        (reachLang.con false : M) (reachLang.con true : M) := by
      have h1 := realize_sentReachAB.mp hM_reach
      exact ((satisfiesDef_reachDef_iff S_red).mp hsatD _ _).mp h1
    obtain ⟨k, xs, hxs⟩ := exists_path_of_transGen htc
    exact (realize_sentNoPathOfLen k).mp (hM_nopath k) xs hxs
  have hfin : T.IsFinitelySatisfiable := by
    intro T0 hT0
    classical
    let idxOf : reachLangAB.Sentence → ℕ := fun σ ↦
      if h : ∃ k : ℕ, sentNoPathOfLen k = σ then h.choose + 1 else 0
    let N : ℕ := T0.sup idxOf
    let S_reach : reachLang.Structure (Fin (N + 2)) := finPathReachStructure N
    let _ := S_reach
    let S_con : (constantsOn Bool).Structure (Fin (N + 2)) :=
      constantsOn.structure (fun b ↦ if b then ⟨N + 1, by omega⟩ else ⟨0, by omega⟩)
    let _ := S_con
    have hΨ_mod : Fin (N + 2) ⊨ Ψ := (hΨ (Fin (N + 2))).mpr (finPathReachStructure_satisfiesDef N)
    have hAB_mod : Fin (N + 2) ⊨ (T0 : reachLangAB.Theory) := by
      rw [Theory.model_iff]
      intro σ hσ
      have hσT : σ ∈ T := hT0 hσ
      rcases hσT with (hΨ_mem | hreach_mem) | ⟨k, rfl⟩
      · have _ : Fin (N + 2) ⊨ φ.onTheory Ψ := (φ.onTheory_model Ψ).mpr hΨ_mod
        exact Theory.realize_sentence_of_mem (T := φ.onTheory Ψ) hΨ_mem
      · rw [Set.mem_singleton_iff] at hreach_mem
        subst hreach_mem
        rw [realize_sentReachAB]
        change (0 : ℕ) < N + 1
        omega
      · rw [realize_sentNoPathOfLen]
        intro xs hpath
        have hk_le : k + 1 ≤ N := by
          have hex : ∃ m : ℕ, sentNoPathOfLen m = sentNoPathOfLen k := ⟨k, rfl⟩
          have hle : idxOf (sentNoPathOfLen k) ≤ N := Finset.le_sup (f := idxOf) hσ
          have hinj : ∀ m₁ m₂ : ℕ, sentNoPathOfLen m₁ = sentNoPathOfLen m₂ → m₁ = m₂ := by
            intro m₁ m₂ heq
            by_contra hne
            -- Test on Fin (max m₁ m₂ + 2) with B = m₁ + 1: distinguishes sentNoPathOfLen m₁ vs m₂
            let M₀ := Fin (max m₁ m₂ + 2)
            let _ := finPathReachStructure (max m₁ m₂)
            let _ : (constantsOn Bool).Structure M₀ :=
              constantsOn.structure (fun b ↦ if b then ⟨m₁ + 1, by omega⟩ else ⟨0, by omega⟩)
            have hnot₁ : ¬ (M₀ ⊨ sentNoPathOfLen m₁) := by
              rw [realize_sentNoPathOfLen]
              intro h
              refine h (fun i : Fin m₁ ↦ ⟨i.val + 1, by omega⟩) (fun j hj ↦ ?_)
              change (pathVertexVal (⟨0, by omega⟩ : M₀) ⟨m₁ + 1, by omega⟩
                (fun i : Fin m₁ ↦ ⟨i.val + 1, by omega⟩) j).val + 1 =
                (pathVertexVal (⟨0, by omega⟩ : M₀) ⟨m₁ + 1, by omega⟩
                (fun i : Fin m₁ ↦ ⟨i.val + 1, by omega⟩) (j + 1)).val
              unfold pathVertexVal
              split_ifs <;> (try dsimp only) <;> omega
            have hyes₂ : M₀ ⊨ sentNoPathOfLen m₂ := by
              rw [realize_sentNoPathOfLen]
              intro ys hys
              have hval : ∀ j ≤ m₂ + 1,
                  (pathVertexVal (⟨0, by omega⟩ : M₀) ⟨m₁ + 1, by omega⟩ ys j).val = j := by
                intro j hj
                induction j with
                | zero => simp [pathVertexVal]
                | succ j ih =>
                  have hstep := hys j hj
                  change (pathVertexVal (⟨0, by omega⟩ : M₀) ⟨m₁ + 1, by omega⟩ ys j).val + 1 =
                    (pathVertexVal (⟨0, by omega⟩ : M₀) ⟨m₁ + 1, by omega⟩ ys (j + 1)).val at hstep
                  have hp := ih (by omega)
                  omega
              have hend := hval (m₂ + 1) (le_refl _)
              have hB : pathVertexVal (⟨0, by omega⟩ : M₀) ⟨m₁ + 1, by omega⟩ ys (m₂ + 1) =
                  ⟨m₁ + 1, by omega⟩ := by
                unfold pathVertexVal
                simp
              rw [hB] at hend
              dsimp at hend
              exact hne (by omega)
            rw [heq] at hnot₁
            exact hnot₁ hyes₂
          have hchoose : hex.choose = k := hinj hex.choose k hex.choose_spec
          have hidx : idxOf (sentNoPathOfLen k) = k + 1 := by
            change (if h : ∃ m, sentNoPathOfLen m = sentNoPathOfLen k then h.choose + 1 else 0) =
              k + 1
            simp only [hex, dite_true, hchoose]
          omega
        have hval : ∀ j ≤ k + 1,
            (pathVertexVal (⟨0, by omega⟩ : Fin (N + 2)) ⟨N + 1, by omega⟩ xs j).val = j := by
          intro j hj
          induction j with
          | zero => simp [pathVertexVal]
          | succ j ih =>
            have hstep := hpath j hj
            change (pathVertexVal (⟨0, by omega⟩ : Fin (N + 2)) ⟨N + 1, by omega⟩ xs j).val + 1 =
              (pathVertexVal (⟨0, by omega⟩ : Fin (N + 2)) ⟨N + 1, by omega⟩ xs (j + 1)).val
              at hstep
            have hp := ih (by omega)
            omega
        have hend := hval (k + 1) (le_refl _)
        have hB : pathVertexVal (⟨0, by omega⟩ : Fin (N + 2)) ⟨N + 1, by omega⟩ xs (k + 1) =
            ⟨N + 1, by omega⟩ := by
          unfold pathVertexVal
          simp
        rw [hB] at hend
        dsimp at hend
        omega
    exact Theory.Model.isSatisfiable (Fin (N + 2))
  exact hunsat (Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin)

/-- Direct relation-level formulation of Footnote `\label{foot-reach}` (`main.tex:241`):
"`R` is the reachability relation (transitive closure) of `G`" is not expressible by any
first-order theory. -/
theorem reachability_not_fo_expressible :
    ¬ ∃ Ψ : reachLang.Theory,
      ∀ (M : Type) [Nonempty M] [S : reachLang.Structure M],
        (M ⊨ Ψ) ↔
          (∀ x y : M, S.RelMap .reach ![x, y] ↔
            Relation.TransGen (fun u v ↦ S.RelMap .edge ![u, v]) x y) := by
  rintro ⟨Ψ, hΨ⟩
  refine reachDef_not_fo_expressible ⟨Ψ, fun M _ S ↦ ?_⟩
  rw [hΨ M, satisfiesDef_reachDef_iff]

end NonExpressibility

end Papers.arxiv_2304_13430
