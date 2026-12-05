module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Rebola-Pardo, "Even shorter proofs
   without new variables", arXiv:2307.12098, https://arxiv.org/abs/2307.12098. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12098.MutationLogic

/-!
# Weak Substitution Redundancy (WSR) and the WSR Proof System

This module formalizes Section 4 (`sec:extensions`, `ssc:wsr`) and the general WSR principles
of Sections 5.2 (`ssc:cores`) and 5.3 (`ssc:lemmas`) of Adrián Rebola-Pardo,
*Even shorter proofs without new variables* (`arXiv:2307.12098`, `main.tex:771-870, 989-1098`).

## Main definitions

* `Papers.arxiv_2307_12098.IsWSR`: Definition 2 (`main.tex:818-827`), weak substitution
  redundancy of a clause `C` over `F` upon atomic substitution `σ` modulo `Δ ⊆ F`.
* `Papers.arxiv_2307_12098.WSRStep`, `WSRProof`, `WSRRefutation`: the single-rule WSR proof
  system `w: C, σ \ Δ` (`main.tex:854-858`).

## Main results

* `Papers.arxiv_2307_12098.wsr_mutation_semantics` and `wsr_satEntails`: Theorem 5
  (`main.tex:829-838`), proving `F ⊨ ∇(σ := C̄). ((F \ Δ) ∪ {C})` and
  `F ⊨_sat (F \ Δ) ∪ {C}`.
* `Papers.arxiv_2307_12098.isRUP_iff_isWSR_id_empty`: Corollary 1 (`main.tex:849-852`),
  `C` is RUP over `F` iff `C` is WSR over `F` upon `id` modulo `∅`.
* `Papers.arxiv_2307_12098.wsrProof_mutation_semantics`, `wsrProof_satEntails`, and
  `not_satisfiable_of_wsrRefutation`: mutation semantics and soundness of WSR proofs.
* `Papers.arxiv_2307_12098.isWSR_backwards_check`: WSR soundness of single-pass backwards
  checking (`main.tex:1016-1020`).
* `Papers.arxiv_2307_12098.isRUP_filter_not_neg_mem`: why newly marked clauses in RAT
  backwards checking never contain `l̄` (`main.tex:1010-1011`).
* `Papers.arxiv_2307_12098.wsrProof_with_interference_lemmas`: interference-free lemma
  introduction in WSR (`main.tex:1095-1097`).
-/

public section

namespace Papers.arxiv_2307_12098

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Weak Substitution Redundancy (Definition 2, `main.tex:818-827`) -/

/-- **Definition 2** (`main.tex:818-827`):
A clause `C` is a *WSR clause* over a CNF formula `F` upon an atomic substitution `σ` modulo
a subformula `Δ ⊆ F` whenever, for each clause `D ∈ (F \ Δ) ∪ {C}`, either:
(a) `σ` trivializes `D`,
(b) `C̄ ⊨ D|_σ`, or
(c) `C ∨ D|_σ` is a RUP clause over `F`. -/
@[expose] def IsWSR [DecidableEq V] (F : CNFFormula V) (C : Clause V)
    (σ : AtomicSubst V) (Δ : CNFFormula V) : Prop :=
  Δ ⊆ F ∧ ∀ D ∈ insert C (F \ Δ), SatisfiesSRCond F C σ D

/-- Explicit 3-disjunct characterization of `IsWSR` matching `main.tex:818-827` verbatim. -/
theorem isWSR_iff [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} {Δ : CNFFormula V} :
    IsWSR F C σ Δ ↔
      Δ ⊆ F ∧ ∀ D ∈ insert C (F \ Δ),
        σ.Trivializes D ∨
        ∃ hnt : ¬ σ.Trivializes D,
          C.comp.EntailsClause (D.reduct σ hnt) ∨
          ∃ hcomp : C.Compatible (D.reduct σ hnt),
            IsRUP F (C.union (D.reduct σ hnt) hcomp) := by
  simp only [IsWSR, satisfiesSRCond_iff]

/-- Every SR clause over `F` upon `σ` is a WSR clause over `F` upon `σ` modulo `∅`. -/
theorem isWSR_of_isSR [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsSR F C σ) : IsWSR F C σ ∅ := by
  refine ⟨Finset.empty_subset F, fun D hD => ?_⟩
  rcases Finset.mem_insert.mp hD with rfl | hDF
  · intro hnt _; exact (hnt h.1).elim
  · exact h.2 D (Finset.mem_sdiff.mp hDF).1

/-- Every RUP clause over `F` is a WSR clause over `F` upon `id` modulo any subformula `Δ ⊆ F`. -/
theorem isWSR_id_of_isRUP [DecidableEq V] {F Δ : CNFFormula V} {C : Clause V}
    (hrup : IsRUP F C) (hΔ : Δ ⊆ F) : IsWSR F C AtomicSubst.id Δ := by
  refine ⟨hΔ, fun D hD hnt hcomp => ?_⟩
  have hred : D.reduct AtomicSubst.id hnt = D := Clause.reduct_id D
  rcases Finset.mem_insert.mp hD with hDC | hDF
  · subst hDC
    have hunion : D.union (D.reduct AtomicSubst.id hnt) hcomp = D := by
      ext m
      change m ∈ D.union _ hcomp ↔ m ∈ D
      rw [Clause.mem_union, hred, or_self]
    rwa [hunion]
  · have hDinF : D ∈ F := (Finset.mem_sdiff.mp hDF).1
    refine .subsumed hDinF fun m hm => ?_
    change m ∈ C.union (D.reduct AtomicSubst.id hnt) hcomp
    rw [Clause.mem_union, hred]
    exact Or.inr hm

/-! ### Theorem 5 (`main.tex:829-838`): Mutation Semantics and Soundness of WSR -/

/-- **Theorem 5, Part 1** (`main.tex:829-831`):
Let `C` be a WSR clause over a CNF formula `F` upon an atomic substitution `σ` modulo a
subformula `Δ ⊆ F`. Then `F ⊨ ∇(σ := C̄). ((F \ Δ) ∪ {C})`. -/
theorem wsr_mutation_semantics [DecidableEq V] {F Δ : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsWSR F C σ Δ) (I : V → Bool) (hI : F.Sat I) :
    (UMCNF.mk [⟨σ, C.comp⟩] (insert C (F \ Δ))).Sat I := by
  change (insert C (F \ Δ)).Sat (CubicMutationRule.applyModel I ⟨σ, C.comp⟩)
  by_cases hC : C.Sat I
  · have hnot : ¬ C.comp.Sat I := by rwa [Clause.sat_comp_iff, Classical.not_not]
    rw [CubicMutationRule.applyModel_of_not_sat hnot]
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hDF
    · exact hC
    · exact hI D (Finset.mem_sdiff.mp hDF).1
  · have htrig : C.comp.Sat I := (Clause.sat_comp_iff C I).mpr hC
    rw [CubicMutationRule.applyModel_of_sat htrig]
    intro D hD
    by_cases htriv : σ.Trivializes D
    · exact (trivializes_iff_forall_sat D σ).mp htriv I
    · rw [sat_applySubst_clause_iff D σ htriv I]
      by_cases hent : C.comp.EntailsClause (D.reduct σ htriv)
      · exact hent I htrig
      · have hcomp : C.Compatible (D.reduct σ htriv) :=
          (Clause.compatible_iff_not_entails C _).mpr hent
        have hsat := entails_of_isRUP (h.2 D hD htriv hcomp) I hI
        exact ((Clause.sat_union_iff C _ hcomp I).mp hsat).resolve_left hC

/-- **Theorem 5, Part 2** (`main.tex:832`):
If `C` is a WSR clause over `F` upon `σ` modulo `Δ ⊆ F`, then `F ⊨_sat (F \ Δ) ∪ {C}`:
if `F` is satisfiable, then so is `(F \ Δ) ∪ {C}`. -/
theorem wsr_satEntails [DecidableEq V] {F Δ : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsWSR F C σ Δ) :
    F.SatEntails (insert C (F \ Δ)) := by
  rintro ⟨I, hI⟩
  exact ⟨CubicMutationRule.applyModel I ⟨σ, C.comp⟩, wsr_mutation_semantics h I hI⟩

/-- **Theorem 5** (`main.tex:829-833`, combined statement):
both the mutation-logic entailment `F ⊨ ∇(σ := C̄). ((F \ Δ) ∪ {C})` and satisfiability
preservation `F ⊨_sat (F \ Δ) ∪ {C}`. -/
theorem wsr_soundness [DecidableEq V] {F Δ : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (h : IsWSR F C σ Δ) :
    (∀ I, F.Sat I → (UMCNF.mk [⟨σ, C.comp⟩] (insert C (F \ Δ))).Sat I) ∧
    F.SatEntails (insert C (F \ Δ)) :=
  ⟨wsr_mutation_semantics h, wsr_satEntails h⟩

/-! ### Corollary 1 (`main.tex:849-852`): RUP Equivalence with Identity WSR -/

/-- **Corollary 1** (`main.tex:849-852`):
Let `C` be a clause and `F` be a CNF formula. Then `C` is a RUP clause over `F` if and only if
`C` is a WSR clause over `F` upon the identity atomic substitution modulo `∅`. -/
theorem isRUP_iff_isWSR_id_empty [DecidableEq V] (F : CNFFormula V) (C : Clause V) :
    IsRUP F C ↔ IsWSR F C AtomicSubst.id ∅ := by
  constructor
  · intro hrup
    exact isWSR_id_of_isRUP hrup (Finset.empty_subset F)
  · intro hwsr
    have hcond := hwsr.2 C (Finset.mem_insert_self C _)
    have hnt : ¬ (AtomicSubst.id : AtomicSubst V).Trivializes C := AtomicSubst.not_trivializes_id C
    have hred : C.reduct AtomicSubst.id hnt = C := Clause.reduct_id C
    have hcomp : C.Compatible (C.reduct AtomicSubst.id hnt) := by
      rw [hred]; exact Clause.compatible_self C
    have hrup := hcond hnt hcomp
    have hunion : C.union (C.reduct AtomicSubst.id hnt) hcomp = C := by
      ext m
      change m ∈ C.union _ hcomp ↔ m ∈ C
      rw [Clause.mem_union, hred, or_self]
    rwa [hunion] at hrup

/-! ### The WSR Proof System (`main.tex:854-858`) -/

/-- A single instruction `w: C, σ \ Δ` in the WSR proof system (`main.tex:854-857`):
introduces clause `C` upon atomic substitution `σ` while deleting `Δ`. -/
@[ext]
structure WSRStep (V : Type*) where
  /-- The clause `C` being introduced. -/
  clause : Clause V
  /-- The witness atomic substitution `σ`. -/
  subst : AtomicSubst V
  /-- The set of clauses `Δ` deleted by this step. -/
  del : CNFFormula V

/-- Apply a WSR instruction `w: C, σ \ Δ` to the accumulated formula `F`, yielding
`(F \ Δ) ∪ {C}`. -/
@[expose] def WSRStep.apply [DecidableEq V] (F : CNFFormula V) (s : WSRStep V) : CNFFormula V :=
  insert s.clause (F \ s.del)

@[simp] theorem WSRStep.apply_mk [DecidableEq V] (F : CNFFormula V) (C : Clause V)
    (σ : AtomicSubst V) (Δ : CNFFormula V) :
    (WSRStep.mk C σ Δ).apply F = insert C (F \ Δ) := rfl

/-- A WSR instruction `w: C, σ \ Δ` is valid over `F` iff `C` is a WSR clause over `F` upon `σ`
modulo `Δ`. -/
@[expose] def WSRStep.Valid [DecidableEq V] (F : CNFFormula V) (s : WSRStep V) : Prop :=
  IsWSR F s.clause s.subst s.del

/-- A valid *WSR proof* transforming an initial CNF formula `F` into a final formula `G`
(`main.tex:854-857`). -/
inductive WSRProof [DecidableEq V] : CNFFormula V → List (WSRStep V) → CNFFormula V → Prop
  /-- Empty WSR proof. -/
  | nil (F : CNFFormula V) : WSRProof F [] F
  /-- A valid WSR step followed by the remainder of the proof. -/
  | cons {F G : CNFFormula V} {s : WSRStep V} {rest : List (WSRStep V)}
      (hs : s.Valid F) (hrest : WSRProof (s.apply F) rest G) :
      WSRProof F (s :: rest) G

/-- Sequential composition (concatenation) of WSR proofs. -/
theorem WSRProof.append [DecidableEq V] {F G H : CNFFormula V} {π₁ π₂ : List (WSRStep V)}
    (h₁ : WSRProof F π₁ G) (h₂ : WSRProof G π₂ H) : WSRProof F (π₁ ++ π₂) H := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- The sequence of cubic mutation rules `[(σ₁ := C₁̄), …, (σₖ := Cₖ̄)]` associated to a WSR
proof `π`. -/
@[expose] def wsrMutationPrefix [DecidableEq V] (π : List (WSRStep V)) :
    List (CubicMutationRule V) :=
  π.map fun s => ⟨s.subst, s.clause.comp⟩

/-- **Mutation semantics of WSR proofs**: every valid WSR proof `π` from `F` to `G` satisfies
`F ⊨ ∇(wsrMutationPrefix π). G`. -/
theorem wsrProof_mutation_semantics [DecidableEq V] {F G : CNFFormula V} {π : List (WSRStep V)}
    (h : WSRProof F π G) (I : V → Bool) (hI : F.Sat I) :
    (UMCNF.mk (wsrMutationPrefix π) G).Sat I := by
  induction h generalizing I with
  | nil _ => exact hI
  | @cons F G s rest hs _ ih =>
    change G.Sat (applyMutationPrefix I (⟨s.subst, s.clause.comp⟩ :: wsrMutationPrefix rest))
    rw [applyMutationPrefix_cons]
    exact ih _ (wsr_mutation_semantics hs I hI)

/-- **Satisfiability-preservation of WSR proofs**: every valid WSR proof from `F` to `G` satisfies
`F ⊨_sat G`. -/
theorem wsrProof_satEntails [DecidableEq V] {F G : CNFFormula V} {π : List (WSRStep V)}
    (h : WSRProof F π G) : F.SatEntails G := by
  rintro ⟨I, hI⟩
  exact ⟨applyMutationPrefix I (wsrMutationPrefix π), wsrProof_mutation_semantics h I hI⟩

/-- A *WSR refutation* of `F` is a valid WSR proof deriving a formula containing the empty clause
`∅`. -/
@[expose] def WSRRefutation [DecidableEq V] (F : CNFFormula V) (π : List (WSRStep V)) : Prop :=
  ∃ G, WSRProof F π G ∧ (∅ : Clause V) ∈ G

/-- **Soundness of WSR refutations**: any CNF formula admitting a WSR refutation is
unsatisfiable. -/
theorem not_satisfiable_of_wsrRefutation [DecidableEq V] {F : CNFFormula V}
    {π : List (WSRStep V)} (h : WSRRefutation F π) : ¬ F.Satisfiable := by
  obtain ⟨G, hproof, hempty⟩ := h
  exact fun hsat => CNFFormula.not_satisfiable_of_empty_mem hempty (wsrProof_satEntails hproof hsat)

/-! ### General Backwards-Checking & Interference-Lemma Theorems (Sections 5.2–5.3) -/

/-- **Backwards checking in WSR (`main.tex:1016-1020`)**:
If `σ` trivializes `C` (or `SatisfiesSRCond (M ∪ Δ) C σ C`), and every currently marked clause
`D ∈ M` satisfies `SatisfiesSRCond (M ∪ Δ) C σ D` using newly marked clauses `Δ`,
then `C` is immediately a WSR clause over `M ∪ Δ` upon `σ` modulo `Δ` without requiring
fixpoint checks on `Δ`. -/
theorem isWSR_backwards_check [DecidableEq V] {M Δ : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V}
    (hC : SatisfiesSRCond (M ∪ Δ) C σ C)
    (hM : ∀ D ∈ M, SatisfiesSRCond (M ∪ Δ) C σ D) :
    IsWSR (M ∪ Δ) C σ Δ := by
  refine ⟨Finset.subset_union_right, fun D hD => ?_⟩
  rcases Finset.mem_insert.mp hD with rfl | hDsdiff
  · exact hC
  · obtain ⟨hDunion, hDnotΔ⟩ := Finset.mem_sdiff.mp hDsdiff
    have hDM : D ∈ M := (Finset.mem_union.mp hDunion).resolve_right hDnotΔ
    exact hM D hDM

/-- **RAT backwards checking non-contagion (`main.tex:1010-1011`)**:
In a RUP derivation of any clause `S` containing `l` (such as `C ∨ (D \ {l̄})` during a RAT check
upon `l ∈ C`), no clause containing `l̄` is ever needed as a premise. Hence the newly marked
clauses `Δ` in a RAT check never contain `l̄` and never trigger further RAT checks. -/
theorem isRUP_filter_not_neg_mem [DecidableEq V] {F : CNFFormula V} {S : Clause V}
    {l : Literal V} (hlS : l ∈ S) (hrup : IsRUP F S) :
    IsRUP (F.filter fun B => Std.Sat.Literal.negate l ∉ B) S := by
  induction hrup with
  | @subsumed E S hE hES =>
    refine .subsumed (Finset.mem_filter.mpr ⟨hE, fun hnlE => ?_⟩) hES
    exact S.notTaut l hlS (hES hnlE)
  | @unitProp E S k hE hnk hk hnkS hrest _ ih =>
    have hnlE : Std.Sat.Literal.negate l ∉ E := by
      intro hmem
      by_cases heq : Std.Sat.Literal.negate l = Std.Sat.Literal.negate k
      · have hlk : l = k := by
          have := congrArg Std.Sat.Literal.negate heq
          simpa using this
        exact hk (hlk ▸ hlS)
      · exact S.notTaut l hlS (hrest (Clause.mem_erase.mpr ⟨heq, hmem⟩))
    exact .unitProp k (Finset.mem_filter.mpr ⟨hE, hnlE⟩) hnk hk hnkS hrest
      (ih (Finset.mem_insert_of_mem hlS))

/-- **Interference-free interference lemmas (`main.tex:1095-1097`)**:
If `L` is a set of helper lemmas, `σ` trivializes `C` (or `C` satisfies the SR condition over
`F ∪ L`), and every clause `D ∈ F` satisfies `SatisfiesSRCond (F ∪ L) C σ D`, then `C` is a
WSR clause over `F ∪ L` upon `σ` modulo `L`, so the lemmas in `L` need not undergo their own
SR checks and are deleted simultaneously upon introducing `C`. -/
theorem isWSR_with_interference_lemmas [DecidableEq V] {F L : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V}
    (hC : SatisfiesSRCond (F ∪ L) C σ C)
    (hF : ∀ D ∈ F, SatisfiesSRCond (F ∪ L) C σ D) :
    IsWSR (F ∪ L) C σ L :=
  isWSR_backwards_check hC hF

/-- Applying a WSR step `w: C, σ \ L` on `F ∪ L` (with `Disjoint F L`) yields `insert C F`,
completely removing the temporary interference lemmas `L`. -/
theorem wsrStep_apply_with_lemmas [DecidableEq V] {F L : CNFFormula V} {C : Clause V}
    {σ : AtomicSubst V} (hdisj : Disjoint F L) :
    (WSRStep.mk C σ L).apply (F ∪ L) = insert C F := by
  simp only [WSRStep.apply]
  congr 1
  ext D
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hDF | hDL, hnotL⟩
    · exact hDF
    · exact (hnotL hDL).elim
  · intro hDF
    exact ⟨Or.inl hDF, fun hDL => Finset.disjoint_left.mp hdisj hDF hDL⟩

end Papers.arxiv_2307_12098
