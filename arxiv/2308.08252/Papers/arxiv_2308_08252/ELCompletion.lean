module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hirschbrunn, Yevgeny Kazakov,
   "Description Logics Go Second-Order -- Extending EL with Universally Quantified Concepts",
   arXiv:2308.08252, https://arxiv.org/abs/2308.08252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08252.Semantics
public import Papers.arxiv_2308_08252.Encoding
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card

/-!
# Polynomial-Time Completion Algorithm for Classical `EL` Entailment

Formalizes the classical polynomial-time subsumption/entailment algorithm for ground `EL`
ontologies (Baader, Brandt, and Lutz, IJCAI 2005; cited in Section 4 of `arXiv:2308.08252` in the
proof of Theorem 5) directly on Polish-notation token lists, without any black-box axioms.

## Main definitions

* `Papers.arxiv_2308_08252.ELEntailment`: the decision problem for ground `EL` axiom entailment.
* `Papers.arxiv_2308_08252.elSubconcepts`, `elAllPairs`, `elRuleEnabled`, `elStep`, `elClosure`,
  `elDecideTokens`, `elDecide`: executable six-rule completion algorithm on Polish-notation token
  lists.

## Main results

* `Papers.arxiv_2308_08252.elDecideTokens_queryToTokens_iff`: exact soundness and completeness of
  the completion algorithm for every finite ground `EL` ontology and ground `EL` query axiom.
* `Papers.arxiv_2308_08252.computableInPolyTime_elDecideTokens`,
  `computableInPolyTime_elDecide`: multi-tape polynomial-time certificates.
* `Papers.arxiv_2308_08252.elEntailment_mem_P`: `ELEntailment ∈ Cslib.Complexity.P encELXQuery`.
-/

public section

namespace Papers.arxiv_2308_08252

open Turing.MultiTapeTM

universe u v w d

/-! ### Ground-Syntax Recognizers on Polish Tokens -/

/-- Token-level representation of an `ELX` concept. -/
abbrev TokenConcept := List ConceptToken

/-- Token-level representation of an `ELX` axiom. -/
abbrev TokenAxiom := TokenConcept × TokenConcept

/-- Token-level representation of a finite `ELX` ontology. -/
abbrev TokenOntology := List TokenAxiom

/-- Token-level representation of an entailment query `(G, α)`. -/
abbrev TokenQuery := TokenOntology × TokenAxiom

/-- Binary encoding of a token-level axiom. -/
abbrev encTokenAxiom : TokenAxiom ↪ List Bool :=
  encPair encTokens encTokens

/-- Binary encoding of a token-level ontology. -/
abbrev encTokenOntology : TokenOntology ↪ List Bool :=
  encList encTokenAxiom

/-- Boolean recognizer for ground (variable-free) Polish-notation token lists. -/
@[expose] def isGroundTokens (ts : TokenConcept) : Bool :=
  ts.all fun t => !t.isVar

theorem isGroundTokens_eq_true_iff (ts : TokenConcept) :
    isGroundTokens ts = true ↔ ∀ t ∈ ts, t.isVar = false := by
  simp only [isGroundTokens, List.all_eq_true, Bool.not_eq_true']

/-- Boolean recognizer for ground token-level axioms. -/
@[expose] def isGroundAxiomTokens (a : TokenAxiom) : Bool :=
  isGroundTokens a.1 && isGroundTokens a.2

/-- Boolean recognizer for ground token-level ontologies. -/
@[expose] def isGroundOntologyTokens (G : TokenOntology) : Bool :=
  G.all isGroundAxiomTokens

theorem isGroundTokens_toTokens (C : ELXConcept ℕ ℕ ℕ) :
    isGroundTokens (toTokens C) = true ↔ C.IsGround := by
  induction C with
  | top => simp [isGroundTokens]
  | atom A => simp [isGroundTokens]
  | var X => simp [isGroundTokens]
  | existsR r C ih =>
    simp only [toTokens_existsR, isGroundTokens, List.all_cons, ConceptToken.isVar_existsR,
      Bool.not_false, Bool.true_and, ELXConcept.isGround_existsR_iff] at ih ⊢
    exact ih
  | and C D ihC ihD =>
    simp only [toTokens_and, isGroundTokens, List.all_cons, List.all_append, ConceptToken.isVar_and,
      Bool.not_false, Bool.true_and, Bool.and_eq_true, ELXConcept.isGround_and_iff] at ihC ihD ⊢
    exact and_congr ihC ihD

theorem isGroundAxiomTokens_axiomToTokens (α : ELXAxiom ℕ ℕ ℕ) :
    isGroundAxiomTokens (axiomToTokens α) = true ↔ α.IsGround := by
  simp only [isGroundAxiomTokens, axiomToTokens_fst, axiomToTokens_snd, Bool.and_eq_true,
    isGroundTokens_toTokens, ELXAxiom.isGround_iff]

theorem isGroundOntologyTokens_ontologyToTokens (K : List (ELXAxiom ℕ ℕ ℕ)) :
    isGroundOntologyTokens (ontologyToTokens K) = true ↔ ∀ β ∈ K, β.IsGround := by
  simp only [isGroundOntologyTokens, List.all_eq_true, mem_ontologyToTokens_iff]
  constructor
  · intro h β hβ
    exact (isGroundAxiomTokens_axiomToTokens β).mp (h (axiomToTokens β) ⟨β, hβ, rfl⟩)
  · rintro h _ ⟨β, hβ, rfl⟩
    exact (isGroundAxiomTokens_axiomToTokens β).mpr (h β hβ)

@[fun_prop]
theorem computableInPolyTime_isGroundTokens :
    ComputableInPolyTime isGroundTokens encTokens encBool := by
  unfold isGroundTokens
  refine ComputableInPolyTime.allWithInput .id' ?_
  exact ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_isVar.comp (ComputableInPolyTime.snd encTokens encToken))

@[fun_prop]
theorem computableInPolyTime_isGroundAxiomTokens :
    ComputableInPolyTime isGroundAxiomTokens encTokenAxiom encBool := by
  unfold isGroundAxiomTokens
  exact ComputableInPolyTime.bool_and.comp
    ((computableInPolyTime_isGroundTokens.comp (ComputableInPolyTime.fst encTokens encTokens)).prod
      (computableInPolyTime_isGroundTokens.comp (ComputableInPolyTime.snd encTokens encTokens)))

@[fun_prop]
theorem computableInPolyTime_isGroundOntologyTokens :
    ComputableInPolyTime isGroundOntologyTokens encTokenOntology encBool := by
  unfold isGroundOntologyTokens
  refine ComputableInPolyTime.allWithInput .id' ?_
  exact computableInPolyTime_isGroundAxiomTokens.comp
    (ComputableInPolyTime.snd encTokenOntology encTokenAxiom)

/-! ### Classical `EL` Entailment Decision Problem and Six-Rule Completion -/

/-- The decision problem for ground `EL` axiom entailment: finite ground `EL` ontology `G` and
ground `EL` axiom `α` such that `G ⊨ α`. -/
def ELEntailment : Set (List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :=
  {p | (∀ β ∈ p.1, β.IsGround) ∧ p.2.IsGround ∧ GroundEntails.{0, 0, 0, 0} {β | β ∈ p.1} p.2}

/-- For a ground ontology and ground axiom, second-order entailment coincides with ground
entailment. -/
theorem soEntails_iff_groundEntails_of_ground {NC : Type u} {NR : Type v} {NX : Type w}
    {G : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX}
    (hG : ∀ β ∈ G, β.IsGround) (hα : α.IsGround) :
    SOEntails.{u, v, w, d} G α ↔ GroundEntails.{u, v, w, d} G α := by
  constructor
  · intro h
    rw [groundEntails_iff]
    intro I hI
    rw [← modelsSO_iff_modelsGround hα]
    apply soEntails_iff.mp h I
    rw [modelsSOOntology_iff]
    intro β hβ
    exact (modelsSO_iff_modelsGround (hG β hβ)).mpr (modelsGroundOntology_iff.mp hI β hβ)
  · intro h
    rw [soEntails_iff]
    intro I hI
    rw [modelsSO_iff_modelsGround hα]
    apply groundEntails_iff.mp h I
    rw [modelsGroundOntology_iff]
    intro β hβ
    exact (modelsSO_iff_modelsGround (hG β hβ)).mp (modelsSOOntology_iff.mp hI β hβ)

/-- Subconcept universe for an `EL` entailment query `(G, (F, E))`, always containing `[.top]`. -/
@[expose] def elSubconcepts (q : TokenQuery) : List TokenConcept :=
  [.top] :: (subTokens q.2.1 ++ subTokens q.2.2 ++
    q.1.flatMap fun ax => subTokens ax.1 ++ subTokens ax.2)

/-- All ordered pairs `(c, d)` drawn from the subconcept universe `elSubconcepts q`. -/
@[expose] def elAllPairs (q : TokenQuery) : List TokenAxiom :=
  (elSubconcepts q).flatMap fun c => (elSubconcepts q).map fun d => (c, d)

/-- The six completion rules for ground `EL` subsumption on token lists:
(1) reflexivity `C ⊑ C`,
(2) top `C ⊑ ⊤`,
(3) conjunction introduction `C ⊑ D₁, C ⊑ D₂ ⊢ C ⊑ D₁ ⊓ D₂`,
(4) conjunction elimination `C ⊑ D₁ ⊓ D₂ ⊢ C ⊑ D₁, C ⊑ D₂`,
(5) existential monotonicity `C ⊑ ∃r.E₁, E₁ ⊑ E₂ ⊢ C ⊑ ∃r.E₂`,
(6) ontology axiom application `C ⊑ A, (A ⊑ B) ∈ G ⊢ C ⊑ B`. -/
@[expose] def elRuleEnabled (G : TokenOntology) (sub : List TokenConcept)
    (s : List TokenAxiom) (p : TokenAxiom) : Bool :=
  let c := p.1
  let d := p.2
  (c == d) ||
  (d == [.top]) ||
  (sub.any fun d₁ => sub.any fun d₂ =>
    (d == .and :: (d₁ ++ d₂)) && s.contains (c, d₁) && s.contains (c, d₂)) ||
  (sub.any fun d₂ =>
    s.contains (c, .and :: (d ++ d₂)) || s.contains (c, .and :: (d₂ ++ d))) ||
  ((!((d.getD 0 .top).getExistsR? == none)) &&
    sub.any fun e₁ =>
      s.contains (c, d.getD 0 .top :: e₁) && s.contains (e₁, d.drop 1)) ||
  (G.any fun ax => ax.2 == d && s.contains (c, ax.1))

/-- One simultaneous saturation pass over `elAllPairs q`. -/
@[expose] def elStep (q : TokenQuery) (s : List TokenAxiom) : List TokenAxiom :=
  (elAllPairs q).filter fun p => s.contains p || elRuleEnabled q.1 (elSubconcepts q) s p

/-- State after `n` saturation passes starting from the empty subsumption set. -/
@[expose] def elForced (q : TokenQuery) (n : ℕ) : List TokenAxiom :=
  (elStep q)^[n] []

/-- Saturated subsumption relation after `(elAllPairs q).length + 1` passes. -/
@[expose] def elClosure (q : TokenQuery) : List TokenAxiom :=
  elForced q ((elAllPairs q).length + 1)

/-- Executable token-level `EL` entailment check (assumes ground syntax; checks `q.2 ∈ elClosure q`
directly). -/
@[expose] def elEntailsTokens (q : TokenQuery) : Bool :=
  (elClosure q).contains q.2

/-- Total executable decider for `ELEntailment` on token queries: checks ground syntax and
completion closure. -/
@[expose] def elDecideTokens (q : TokenQuery) : Bool :=
  isGroundOntologyTokens q.1 && isGroundAxiomTokens q.2 && elEntailsTokens q

/-- Total executable decider for `ELEntailment` on `(K, α)`. -/
@[expose] def elDecide (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) : Bool :=
  elDecideTokens (queryToTokens p)

/-! ### Sublist, Monotonicity, and Fixed-Point Properties -/

theorem mem_elStep_iff (q : TokenQuery) (s : List TokenAxiom) (p : TokenAxiom) :
    p ∈ elStep q s ↔
      p ∈ elAllPairs q ∧ (p ∈ s ∨ elRuleEnabled q.1 (elSubconcepts q) s p = true) := by
  simp [elStep, List.mem_filter]

theorem elForced_sublist (q : TokenQuery) (n : ℕ) :
    List.Sublist (elForced q n) (elAllPairs q) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    rw [elForced, Function.iterate_succ_apply']
    exact List.filter_sublist

theorem elForced_subset_succ (q : TokenQuery) (n : ℕ) :
    elForced q n ⊆ elForced q (n + 1) := by
  intro p hp
  rw [elForced, Function.iterate_succ_apply']
  exact (mem_elStep_iff q _ p).mpr ⟨(elForced_sublist q n).subset hp, Or.inl hp⟩

private theorem elStep_congr (q : TokenQuery) {s t : List TokenAxiom}
    (h : ∀ p, p ∈ s ↔ p ∈ t) : elStep q s = elStep q t := by
  have hc : ∀ p, s.contains p = t.contains p := fun p => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact h p
  simp only [elStep, elRuleEnabled, hc]

/-- The saturation loop reaches a fixed point within `(elAllPairs q).length + 1` steps. -/
theorem elStep_elClosure (q : TokenQuery) :
    elStep q (elClosure q) = elClosure q := by
  classical
  let s (n : ℕ) := (elForced q n).toFinset
  have hincl (n : ℕ) : s n ⊆ s (n + 1) := fun p hp =>
    List.mem_toFinset.mpr (elForced_subset_succ q n (List.mem_toFinset.mp hp))
  have hbound (n : ℕ) : (s n).card ≤ (elAllPairs q).length := by
    have h1 : (s n).card ≤ (elAllPairs q).toFinset.card := Finset.card_le_card fun p hp =>
      List.mem_toFinset.mpr ((elForced_sublist q n).subset (List.mem_toFinset.mp hp))
    exact h1.trans (List.toFinset_card_le (elAllPairs q))
  have hnext (n : ℕ) (h : (s n).card = (s (n + 1)).card) :
      elForced q (n + 1) = elForced q (n + 2) := by
    have heq := Finset.eq_of_subset_of_card_le (hincl n) h.ge
    have hm (p : TokenAxiom) : p ∈ elForced q n ↔ p ∈ elForced q (n + 1) := by
      simpa only [s, List.mem_toFinset] using Finset.ext_iff.mp heq p
    simpa only [elForced, Function.iterate_succ_apply'] using elStep_congr q hm
  have hc := Nat.stabilises_of_monotone
    (monotone_nat_of_le_succ fun n => Finset.card_le_card (hincl n)) hbound
    (fun n h => by simp only [s, hnext n h]) (n := (elAllPairs q).length + 1) (by omega)
  simpa only [elClosure, elForced, Function.iterate_succ_apply'] using
    (hnext (elAllPairs q).length hc.symm).symm

theorem mem_elClosure_of_ruleEnabled {q : TokenQuery} {p : TokenAxiom}
    (hp : p ∈ elAllPairs q)
    (hr : elRuleEnabled q.1 (elSubconcepts q) (elClosure q) p = true) :
    p ∈ elClosure q := by
  rw [← elStep_elClosure q]
  exact (mem_elStep_iff q _ p).mpr ⟨hp, Or.inr hr⟩

/-! ### Subconcept Closure Properties of `elSubconcepts` -/

private theorem mem_elSubconcepts_queryToTokens_iff (K : List (ELXAxiom ℕ ℕ ℕ))
    (α : ELXAxiom ℕ ℕ ℕ) (u : TokenConcept) :
    u ∈ elSubconcepts (queryToTokens (K, α)) ↔
      ∃ D : ELXConcept ℕ ℕ ℕ, u = toTokens D ∧
        (D = .top ∨ D ∈ α.lhs.subconcepts ∨ D ∈ α.rhs.subconcepts ∨
          ∃ β ∈ K, D ∈ β.lhs.subconcepts ∨ D ∈ β.rhs.subconcepts) := by
  simp only [elSubconcepts, queryToTokens_fst, queryToTokens_snd, axiomToTokens_fst,
    axiomToTokens_snd, List.mem_cons, List.mem_append, List.mem_flatMap, mem_ontologyToTokens_iff]
  constructor
  · rintro (rfl | ((h1 | h2) | ⟨ax, ⟨β, hβ, rfl⟩, h3 | h4⟩))
    · exact ⟨.top, rfl, Or.inl rfl⟩
    · rcases (mem_subTokens_iff α.lhs u).mp h1 with ⟨D, hD, rfl⟩
      exact ⟨D, rfl, Or.inr (Or.inl hD)⟩
    · rcases (mem_subTokens_iff α.rhs u).mp h2 with ⟨D, hD, rfl⟩
      exact ⟨D, rfl, Or.inr (Or.inr (Or.inl hD))⟩
    · rcases (mem_subTokens_iff β.lhs u).mp h3 with ⟨D, hD, rfl⟩
      exact ⟨D, rfl, Or.inr (Or.inr (Or.inr ⟨β, hβ, Or.inl hD⟩))⟩
    · rcases (mem_subTokens_iff β.rhs u).mp h4 with ⟨D, hD, rfl⟩
      exact ⟨D, rfl, Or.inr (Or.inr (Or.inr ⟨β, hβ, Or.inr hD⟩))⟩
  · rintro ⟨D, rfl, hD⟩
    rcases hD with rfl | hD | hD | ⟨β, hβ, hD | hD⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl ((mem_subTokens_iff α.lhs _).mpr ⟨D, hD, rfl⟩)))
    · exact Or.inr (Or.inl (Or.inr ((mem_subTokens_iff α.rhs _).mpr ⟨D, hD, rfl⟩)))
    · exact Or.inr (Or.inr ⟨axiomToTokens β, ⟨β, hβ, rfl⟩,
        Or.inl ((mem_subTokens_iff β.lhs _).mpr ⟨D, hD, rfl⟩)⟩)
    · exact Or.inr (Or.inr ⟨axiomToTokens β, ⟨β, hβ, rfl⟩,
        Or.inr ((mem_subTokens_iff β.rhs _).mpr ⟨D, hD, rfl⟩)⟩)

private theorem elSubconcepts_closed_subconcepts {K : List (ELXAxiom ℕ ℕ ℕ)}
    {α : ELXAxiom ℕ ℕ ℕ} {C D : ELXConcept ℕ ℕ ℕ}
    (hC : toTokens C ∈ elSubconcepts (queryToTokens (K, α)))
    (hDC : D ∈ C.subconcepts) :
    toTokens D ∈ elSubconcepts (queryToTokens (K, α)) := by
  rw [mem_elSubconcepts_queryToTokens_iff] at hC ⊢
  rcases hC with ⟨C', hEq, hmem⟩
  have hCC' : C = C' := toTokens_injective hEq
  subst hCC'
  refine ⟨D, rfl, ?_⟩
  rcases hmem with rfl | h1 | h2 | ⟨β, hβ, h3 | h4⟩
  · simp only [ELXConcept.subconcepts_top, Set.mem_singleton_iff] at hDC
    exact Or.inl hDC
  · exact Or.inr (Or.inl (ELXConcept.subconcepts_trans hDC h1))
  · exact Or.inr (Or.inr (Or.inl (ELXConcept.subconcepts_trans hDC h2)))
  · exact Or.inr (Or.inr (Or.inr ⟨β, hβ, Or.inl (ELXConcept.subconcepts_trans hDC h3)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨β, hβ, Or.inr (ELXConcept.subconcepts_trans hDC h4)⟩))

private theorem elSubconcepts_isGround {K : List (ELXAxiom ℕ ℕ ℕ)} {α : ELXAxiom ℕ ℕ ℕ}
    (hK : ∀ β ∈ K, β.IsGround) (hα : α.IsGround) {D : ELXConcept ℕ ℕ ℕ}
    (hD : toTokens D ∈ elSubconcepts (queryToTokens (K, α))) : D.IsGround := by
  rw [mem_elSubconcepts_queryToTokens_iff] at hD
  rcases hD with ⟨D', hEq, hmem⟩
  have hDD' : D = D' := toTokens_injective hEq
  subst hDD'
  rcases hmem with rfl | h1 | h2 | ⟨β, hβ, h3 | h4⟩
  · exact ELXConcept.isGround_top
  · exact ELXConcept.isGround_of_mem_subconcepts ((ELXAxiom.isGround_iff α).mp hα).1 h1
  · exact ELXConcept.isGround_of_mem_subconcepts ((ELXAxiom.isGround_iff α).mp hα).2 h2
  · exact ELXConcept.isGround_of_mem_subconcepts ((ELXAxiom.isGround_iff β).mp (hK β hβ)).1 h3
  · exact ELXConcept.isGround_of_mem_subconcepts ((ELXAxiom.isGround_iff β).mp (hK β hβ)).2 h4

private theorem mem_elAllPairs_iff {q : TokenQuery} {c d : TokenConcept} :
    (c, d) ∈ elAllPairs q ↔ c ∈ elSubconcepts q ∧ d ∈ elSubconcepts q := by
  simp [elAllPairs]

/-! ### Soundness and Completeness of `EL` Completion -/

private theorem elForced_sound {K : List (ELXAxiom ℕ ℕ ℕ)} {α : ELXAxiom ℕ ℕ ℕ}
    {I : Interp.{0, 0, 0} ℕ ℕ} (hI : ModelsGroundOntology I {β | β ∈ K}) (n : ℕ) :
    ∀ C D : ELXConcept ℕ ℕ ℕ,
      (toTokens C, toTokens D) ∈ elForced (queryToTokens (K, α)) n →
        C.evalGround I ⊆ D.evalGround I := by
  induction n with
  | zero => simp [elForced]
  | succ n ih =>
    intro C D hmem
    rw [elForced, Function.iterate_succ_apply'] at hmem
    rcases (mem_elStep_iff _ _ _).mp hmem with ⟨_, hs | hr⟩
    · exact ih C D hs
    · simp only [elRuleEnabled, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.any_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hr
      rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · have hCD : C = D := toTokens_injective h1
        subst hCD
        exact Set.Subset.rfl
      · have hD : D = .top := toTokens_injective h2
        subst hD
        intro _ _
        simp [ELXConcept.evalGround_top]
      · rcases h3 with ⟨d₁, hd₁, d₂, hd₂, ⟨hEq, hc1⟩, hc2⟩
        rcases (mem_elSubconcepts_queryToTokens_iff K α d₁).mp hd₁ with ⟨D₁, rfl, -⟩
        rcases (mem_elSubconcepts_queryToTokens_iff K α d₂).mp hd₂ with ⟨D₂, rfl, -⟩
        have hD : D = .and D₁ D₂ := toTokens_injective hEq
        subst hD
        intro a ha
        rw [ELXConcept.evalGround_and]
        exact ⟨ih C D₁ hc1 ha, ih C D₂ hc2 ha⟩
      · rcases h4 with ⟨d₂, hd₂, hc1 | hc2⟩
        · rcases (mem_elSubconcepts_queryToTokens_iff K α d₂).mp hd₂ with ⟨D₂, rfl, -⟩
          have hsub := ih C (.and D D₂) hc1
          intro a ha
          have hmem' := hsub ha
          rw [ELXConcept.evalGround_and] at hmem'
          exact hmem'.1
        · rcases (mem_elSubconcepts_queryToTokens_iff K α d₂).mp hd₂ with ⟨D₂, rfl, -⟩
          have hsub := ih C (.and D₂ D) hc2
          intro a ha
          have hmem' := hsub ha
          rw [ELXConcept.evalGround_and] at hmem'
          exact hmem'.2
      · rcases h5 with ⟨hisEx, e₁, he₁, hc1, hc2⟩
        rcases (mem_elSubconcepts_queryToTokens_iff K α e₁).mp he₁ with ⟨E₁, rfl, -⟩
        cases D with
        | top | atom _ | var _ | and _ _ =>
          simp at hisEx
        | existsR r E₂ =>
          simp only [toTokens_existsR, List.getD_cons_zero, List.drop_succ_cons,
            List.drop_zero] at hc1 hc2
          have h1 : C.evalGround I ⊆ (ELXConcept.existsR r E₁).evalGround I :=
            ih C (.existsR r E₁) hc1
          have h2 : E₁.evalGround I ⊆ E₂.evalGround I := ih E₁ E₂ hc2
          intro a ha
          have hmem' := h1 ha
          rw [ELXConcept.evalGround_existsR] at hmem' ⊢
          rcases hmem' with ⟨b, hb, hab⟩
          exact ⟨b, h2 hb, hab⟩
      · rcases h6 with ⟨ax, hax, hax2, hc1⟩
        simp only [queryToTokens_fst, mem_ontologyToTokens_iff] at hax
        rcases hax with ⟨β, hβ, rfl⟩
        simp only [axiomToTokens_fst, axiomToTokens_snd] at hax2 hc1
        have hD : β.rhs = D := toTokens_injective hax2
        have hsub1 : C.evalGround I ⊆ β.lhs.evalGround I := ih C β.lhs hc1
        have hsub2 : β.lhs.evalGround I ⊆ β.rhs.evalGround I :=
          modelsGround_iff.mp (modelsGroundOntology_iff.mp hI β hβ)
        rw [← hD]
        exact hsub1.trans hsub2

/-- Canonical model built from the saturated completion closure `elClosure q`. -/
private def elCanonicalInterp (K : List (ELXAxiom ℕ ℕ ℕ)) (α : ELXAxiom ℕ ℕ ℕ) :
    Interp.{0, 0, 0} ℕ ℕ where
  Dom := {C : ELXConcept ℕ ℕ ℕ // toTokens C ∈ elSubconcepts (queryToTokens (K, α))}
  nonempty := ⟨⟨.top, List.mem_cons_self⟩⟩
  concept A := {x | (toTokens x.1, [.atom A]) ∈ elClosure (queryToTokens (K, α))}
  role r := {p | (toTokens p.1.1, .existsR r :: toTokens p.2.1) ∈ elClosure (queryToTokens (K, α))}

private theorem mem_evalGround_elCanonicalInterp_iff {K : List (ELXAxiom ℕ ℕ ℕ)}
    {α : ELXAxiom ℕ ℕ ℕ} (hK : ∀ β ∈ K, β.IsGround) (hα : α.IsGround)
    (E : ELXConcept ℕ ℕ ℕ) (hE : toTokens E ∈ elSubconcepts (queryToTokens (K, α)))
    (x : (elCanonicalInterp K α).Dom) :
    x ∈ E.evalGround (elCanonicalInterp K α) ↔
      (toTokens x.1, toTokens E) ∈ elClosure (queryToTokens (K, α)) := by
  let q := queryToTokens (K, α)
  induction E generalizing x with
  | top =>
    simp only [ELXConcept.evalGround_top, Set.mem_univ, true_iff]
    refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨x.2, hE⟩) ?_
    simp [elRuleEnabled]
  | atom A =>
    rw [ELXConcept.evalGround_atom]
    rfl
  | var X => exact (ELXConcept.not_isGround_var X (elSubconcepts_isGround hK hα hE)).elim
  | and E₁ E₂ ih₁ ih₂ =>
    have hE₁ : toTokens E₁ ∈ elSubconcepts q :=
      elSubconcepts_closed_subconcepts hE (by simp [ELXConcept.self_mem_subconcepts])
    have hE₂ : toTokens E₂ ∈ elSubconcepts q :=
      elSubconcepts_closed_subconcepts hE (by simp [ELXConcept.self_mem_subconcepts])
    simp only [ELXConcept.evalGround_and, Set.mem_inter_iff, ih₁ hE₁ x, ih₂ hE₂ x]
    constructor
    · rintro ⟨h1, h2⟩
      refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨x.2, hE⟩) ?_
      simp only [elRuleEnabled, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.any_eq_true, List.contains_iff_mem]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨toTokens E₁, hE₁, toTokens E₂, hE₂,
        ⟨rfl, h1⟩, h2⟩)))
    · intro h12
      constructor
      · refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨x.2, hE₁⟩) ?_
        simp only [elRuleEnabled, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
        exact Or.inl (Or.inl (Or.inr ⟨toTokens E₂, hE₂, Or.inl h12⟩))
      · refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨x.2, hE₂⟩) ?_
        simp only [elRuleEnabled, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
        exact Or.inl (Or.inl (Or.inr ⟨toTokens E₁, hE₁, Or.inr h12⟩))
  | existsR r E' ih =>
    have hE' : toTokens E' ∈ elSubconcepts q :=
      elSubconcepts_closed_subconcepts hE (by simp [ELXConcept.self_mem_subconcepts])
    simp only [ELXConcept.evalGround_existsR, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hy' : (toTokens y.1, toTokens E') ∈ elClosure q := (ih hE' y).mp hy
      have hxy' : (toTokens x.1, .existsR r :: toTokens y.1) ∈ elClosure q := hxy
      refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨x.2, hE⟩) ?_
      simp only [elRuleEnabled, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
        List.contains_iff_mem, toTokens_existsR, List.getD_cons_zero, List.drop_succ_cons,
        List.drop_zero, ConceptToken.getExistsR?_existsR]
      exact Or.inl (Or.inr ⟨by simp, toTokens y.1, y.2, hxy', hy'⟩)
    · intro hmem
      refine ⟨⟨E', hE'⟩, (ih hE' ⟨E', hE'⟩).mpr ?_, hmem⟩
      refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨hE', hE'⟩) ?_
      simp [elRuleEnabled]

private theorem modelsGroundOntology_elCanonicalInterp {K : List (ELXAxiom ℕ ℕ ℕ)}
    {α : ELXAxiom ℕ ℕ ℕ} (hK : ∀ β ∈ K, β.IsGround) (hα : α.IsGround) :
    ModelsGroundOntology (elCanonicalInterp K α) {β | β ∈ K} := by
  rw [modelsGroundOntology_iff]
  intro β hβ
  rw [modelsGround_iff]
  have hβl : toTokens β.lhs ∈ elSubconcepts (queryToTokens (K, α)) :=
    (mem_elSubconcepts_queryToTokens_iff K α (toTokens β.lhs)).mpr
      ⟨β.lhs, rfl, Or.inr (Or.inr (Or.inr ⟨β, hβ, Or.inl (ELXConcept.self_mem_subconcepts _)⟩))⟩
  have hβr : toTokens β.rhs ∈ elSubconcepts (queryToTokens (K, α)) :=
    (mem_elSubconcepts_queryToTokens_iff K α (toTokens β.rhs)).mpr
      ⟨β.rhs, rfl, Or.inr (Or.inr (Or.inr ⟨β, hβ, Or.inr (ELXConcept.self_mem_subconcepts _)⟩))⟩
  intro x hx
  have hx' := (mem_evalGround_elCanonicalInterp_iff hK hα β.lhs hβl x).mp hx
  refine (mem_evalGround_elCanonicalInterp_iff hK hα β.rhs hβr x).mpr ?_
  refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨x.2, hβr⟩) ?_
  simp only [elRuleEnabled, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    List.contains_iff_mem]
  exact Or.inr ⟨axiomToTokens β, List.mem_map.mpr ⟨β, hβ, rfl⟩, rfl, hx'⟩

/-- Soundness and completeness of the six-rule completion procedure `elEntailsTokens` for every
finite ground `EL` ontology `K` and ground `EL` query axiom `α`. -/
theorem elEntailsTokens_queryToTokens_iff {K : List (ELXAxiom ℕ ℕ ℕ)} {α : ELXAxiom ℕ ℕ ℕ}
    (hK : ∀ β ∈ K, β.IsGround) (hα : α.IsGround) :
    elEntailsTokens (queryToTokens (K, α)) = true ↔
      GroundEntails.{0, 0, 0, 0} {β | β ∈ K} α := by
  simp only [elEntailsTokens, List.contains_iff_mem, queryToTokens_snd, axiomToTokens_eq_pair]
  constructor
  · intro hmem
    rw [groundEntails_iff]
    intro I hI
    rw [modelsGround_iff]
    exact elForced_sound hI _ α.lhs α.rhs hmem
  · intro hent
    have hmod := modelsGround_iff.mp (groundEntails_iff.mp hent (elCanonicalInterp K α)
      (modelsGroundOntology_elCanonicalInterp hK hα))
    have hl : toTokens α.lhs ∈ elSubconcepts (queryToTokens (K, α)) :=
      (mem_elSubconcepts_queryToTokens_iff K α (toTokens α.lhs)).mpr
        ⟨α.lhs, rfl, Or.inr (Or.inl (ELXConcept.self_mem_subconcepts _))⟩
    have hr : toTokens α.rhs ∈ elSubconcepts (queryToTokens (K, α)) :=
      (mem_elSubconcepts_queryToTokens_iff K α (toTokens α.rhs)).mpr
        ⟨α.rhs, rfl, Or.inr (Or.inr (Or.inl (ELXConcept.self_mem_subconcepts _)))⟩
    have hself : (toTokens α.lhs, toTokens α.lhs) ∈ elClosure (queryToTokens (K, α)) := by
      refine mem_elClosure_of_ruleEnabled (mem_elAllPairs_iff.mpr ⟨hl, hl⟩) ?_
      simp [elRuleEnabled]
    have hx : (⟨α.lhs, hl⟩ : (elCanonicalInterp K α).Dom) ∈
        α.lhs.evalGround (elCanonicalInterp K α) :=
      (mem_evalGround_elCanonicalInterp_iff hK hα α.lhs hl ⟨α.lhs, hl⟩).mpr hself
    exact (mem_evalGround_elCanonicalInterp_iff hK hα α.rhs hr ⟨α.lhs, hl⟩).mp (hmod hx)

/-- Exact correctness of the total `EL` entailment decider `elDecide`. -/
theorem elDecide_eq_true_iff (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :
    elDecide p = true ↔ p ∈ ELEntailment := by
  rcases p with ⟨K, α⟩
  simp only [elDecide, elDecideTokens, queryToTokens_fst, queryToTokens_snd, Bool.and_eq_true,
    isGroundOntologyTokens_ontologyToTokens, isGroundAxiomTokens_axiomToTokens,
    ELEntailment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hK, hα⟩, hent⟩
    exact ⟨hK, hα, (elEntailsTokens_queryToTokens_iff hK hα).mp hent⟩
  · rintro ⟨hK, hα, hent⟩
    exact ⟨⟨hK, hα⟩, (elEntailsTokens_queryToTokens_iff hK hα).mpr hent⟩

/-! ### Multi-Tape Polynomial-Time Certificates and `ELEntailment ∈ P` -/

@[fun_prop]
theorem computableInPolyTime_elSubconcepts :
    ComputableInPolyTime elSubconcepts encTokenQuery (encList encTokens) := by
  unfold elSubconcepts
  have h1 : ComputableInPolyTime (fun q : TokenQuery => subTokens q.2.1)
      encTokenQuery (encList encTokens) := by fun_prop
  have h2 : ComputableInPolyTime (fun q : TokenQuery => subTokens q.2.2)
      encTokenQuery (encList encTokens) := by fun_prop
  have h3 : ComputableInPolyTime
      (fun q : TokenQuery => q.1.flatMap fun ax => subTokens ax.1 ++ subTokens ax.2)
      encTokenQuery (encList encTokens) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have ha : ComputableInPolyTime (fun r : TokenQuery × TokenAxiom => subTokens r.2.1)
        (encPair encTokenQuery encTokenAxiom) (encList encTokens) := by fun_prop
    have hb : ComputableInPolyTime (fun r : TokenQuery × TokenAxiom => subTokens r.2.2)
        (encPair encTokenQuery encTokenAxiom) (encList encTokens) := by fun_prop
    exact (ComputableInPolyTime.listAppend encTokens).comp (ha.prod hb)
  have h12 : ComputableInPolyTime (fun q : TokenQuery => subTokens q.2.1 ++ subTokens q.2.2)
      encTokenQuery (encList encTokens) :=
    (ComputableInPolyTime.listAppend encTokens).comp (h1.prod h2)
  have hall : ComputableInPolyTime
      (fun q : TokenQuery => subTokens q.2.1 ++ subTokens q.2.2 ++
        q.1.flatMap fun ax => subTokens ax.1 ++ subTokens ax.2)
      encTokenQuery (encList encTokens) :=
    (ComputableInPolyTime.listAppend encTokens).comp (h12.prod h3)
  exact (ComputableInPolyTime.cons encTokens).comp
    ((ComputableInPolyTime.const [ConceptToken.top]).prod hall)

@[fun_prop]
theorem computableInPolyTime_elAllPairs :
    ComputableInPolyTime elAllPairs encTokenQuery (encList encTokenAxiom) := by
  unfold elAllPairs
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_elSubconcepts ?_
  refine ComputableInPolyTime.mapWithInput
    (computableInPolyTime_elSubconcepts.comp (ComputableInPolyTime.fst encTokenQuery encTokens)) ?_
  have hc : ComputableInPolyTime (fun r : (TokenQuery × TokenConcept) × TokenConcept => r.1.2)
      (encPair (encPair encTokenQuery encTokens) encTokens) encTokens := by fun_prop
  have hd : ComputableInPolyTime (fun r : (TokenQuery × TokenConcept) × TokenConcept => r.2)
      (encPair (encPair encTokenQuery encTokens) encTokens) encTokens := by fun_prop
  exact hc.prod hd

private abbrev RuleState := (TokenOntology × List TokenConcept) × List TokenAxiom
private abbrev encRuleState : RuleState ↪ List Bool :=
  encPair (encPair encTokenOntology (encList encTokens)) (encList encTokenAxiom)

private theorem computableInPolyTime_elRuleEnabled :
    ComputableInPolyTime
      (fun r : RuleState × TokenAxiom => elRuleEnabled r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair encRuleState encTokenAxiom) encBool := by
  unfold elRuleEnabled
  have hG : ComputableInPolyTime (fun r : RuleState × TokenAxiom => r.1.1.1)
      (encPair encRuleState encTokenAxiom) encTokenOntology := by fun_prop
  have hsub : ComputableInPolyTime (fun r : RuleState × TokenAxiom => r.1.1.2)
      (encPair encRuleState encTokenAxiom) (encList encTokens) := by fun_prop
  have hs : ComputableInPolyTime (fun r : RuleState × TokenAxiom => r.1.2)
      (encPair encRuleState encTokenAxiom) (encList encTokenAxiom) := by fun_prop
  have hc : ComputableInPolyTime (fun r : RuleState × TokenAxiom => r.2.1)
      (encPair encRuleState encTokenAxiom) encTokens := by fun_prop
  have hd : ComputableInPolyTime (fun r : RuleState × TokenAxiom => r.2.2)
      (encPair encRuleState encTokenAxiom) encTokens := by fun_prop
  have hr1 : ComputableInPolyTime (fun r : RuleState × TokenAxiom => r.2.1 == r.2.2)
      (encPair encRuleState encTokenAxiom) encBool :=
    ComputableInPolyTime.beq hc hd
  have hr2 : ComputableInPolyTime (fun r : RuleState × TokenAxiom => r.2.2 == [ConceptToken.top])
      (encPair encRuleState encTokenAxiom) encBool :=
    ComputableInPolyTime.beq hd (.const [ConceptToken.top])
  have hr3 : ComputableInPolyTime
      (fun r : RuleState × TokenAxiom =>
        r.1.1.2.any fun d₁ => r.1.1.2.any fun d₂ =>
          (r.2.2 == .and :: (d₁ ++ d₂)) && r.1.2.contains (r.2.1, d₁) &&
            r.1.2.contains (r.2.1, d₂))
      (encPair encRuleState encTokenAxiom) encBool := by
    refine ComputableInPolyTime.anyWithInput hsub ?_
    refine ComputableInPolyTime.anyWithInput
      (hsub.comp (ComputableInPolyTime.fst _ encTokens)) ?_
    have hcomb : ComputableInPolyTime
        (fun u : ((RuleState × TokenAxiom) × TokenConcept) × TokenConcept =>
          ConceptToken.and :: (u.1.2 ++ u.2))
        (encPair (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens) encTokens :=
      (ComputableInPolyTime.cons encToken).comp
        ((ComputableInPolyTime.const ConceptToken.and).prod
          ((ComputableInPolyTime.listAppend encToken).comp ((by fun_prop : ComputableInPolyTime
            (fun u : ((RuleState × TokenAxiom) × TokenConcept) × TokenConcept => u.1.2)
            _ encTokens).prod (by fun_prop))))
    have heq : ComputableInPolyTime
        (fun u : ((RuleState × TokenAxiom) × TokenConcept) × TokenConcept =>
          u.1.1.2.2 == ConceptToken.and :: (u.1.2 ++ u.2))
        (encPair (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens) encBool :=
      ComputableInPolyTime.beq (by fun_prop) hcomb
    have hm1 : ComputableInPolyTime
        (fun u : ((RuleState × TokenAxiom) × TokenConcept) × TokenConcept =>
          u.1.1.1.2.contains (u.1.1.2.1, u.1.2))
        (encPair (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens) encBool := by
      fun_prop
    have hm2 : ComputableInPolyTime
        (fun u : ((RuleState × TokenAxiom) × TokenConcept) × TokenConcept =>
          u.1.1.1.2.contains (u.1.1.2.1, u.2))
        (encPair (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens) encBool := by
      fun_prop
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (heq.prod hm1)).prod hm2)
  have hr4 : ComputableInPolyTime
      (fun r : RuleState × TokenAxiom =>
        r.1.1.2.any fun d₂ =>
          r.1.2.contains (r.2.1, .and :: (r.2.2 ++ d₂)) ||
            r.1.2.contains (r.2.1, .and :: (d₂ ++ r.2.2)))
      (encPair encRuleState encTokenAxiom) encBool := by
    refine ComputableInPolyTime.anyWithInput hsub ?_
    have hL : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenConcept =>
          ConceptToken.and :: (u.1.2.2 ++ u.2))
        (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens :=
      (ComputableInPolyTime.cons encToken).comp
        ((ComputableInPolyTime.const ConceptToken.and).prod
          ((ComputableInPolyTime.listAppend encToken).comp ((by fun_prop : ComputableInPolyTime
            (fun u : (RuleState × TokenAxiom) × TokenConcept => u.1.2.2) _ encTokens).prod
            (by fun_prop))))
    have hR : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenConcept =>
          ConceptToken.and :: (u.2 ++ u.1.2.2))
        (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens :=
      (ComputableInPolyTime.cons encToken).comp
        ((ComputableInPolyTime.const ConceptToken.and).prod
          ((ComputableInPolyTime.listAppend encToken).comp ((by fun_prop : ComputableInPolyTime
            (fun u : (RuleState × TokenAxiom) × TokenConcept => u.2) _ encTokens).prod
            (by fun_prop))))
    have hmL : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenConcept =>
          u.1.1.2.contains (u.1.2.1, ConceptToken.and :: (u.1.2.2 ++ u.2)))
        (encPair (encPair encRuleState encTokenAxiom) encTokens) encBool :=
      ComputableInPolyTime.contains (by fun_prop) ((by fun_prop : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenConcept => u.1.2.1) _ encTokens).prod hL)
    have hmR : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenConcept =>
          u.1.1.2.contains (u.1.2.1, ConceptToken.and :: (u.2 ++ u.1.2.2)))
        (encPair (encPair encRuleState encTokenAxiom) encTokens) encBool :=
      ComputableInPolyTime.contains (by fun_prop) ((by fun_prop : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenConcept => u.1.2.1) _ encTokens).prod hR)
    exact ComputableInPolyTime.bool_or.comp (hmL.prod hmR)
  have hr5 : ComputableInPolyTime
      (fun r : RuleState × TokenAxiom =>
        (!((r.2.2.getD 0 .top).getExistsR? == none)) &&
          r.1.1.2.any fun e₁ =>
            r.1.2.contains (r.2.1, r.2.2.getD 0 .top :: e₁) &&
              r.1.2.contains (e₁, r.2.2.drop 1))
      (encPair encRuleState encTokenAxiom) encBool := by
    have hhead : ComputableInPolyTime
        (fun r : RuleState × TokenAxiom => r.2.2.getD 0 ConceptToken.top)
        (encPair encRuleState encTokenAxiom) encToken :=
      ComputableInPolyTime.listGetDWithInput hd (.const 0) ConceptToken.top
    have hisEx : ComputableInPolyTime
        (fun r : RuleState × TokenAxiom => !((r.2.2.getD 0 ConceptToken.top).getExistsR? == none))
        (encPair encRuleState encTokenAxiom) encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.beq (computableInPolyTime_getExistsR?.comp hhead) (.const none))
    have hany : ComputableInPolyTime
        (fun r : RuleState × TokenAxiom =>
          r.1.1.2.any fun e₁ =>
            r.1.2.contains (r.2.1, r.2.2.getD 0 ConceptToken.top :: e₁) &&
              r.1.2.contains (e₁, r.2.2.drop 1))
        (encPair encRuleState encTokenAxiom) encBool := by
      refine ComputableInPolyTime.anyWithInput hsub ?_
      have hhead' : ComputableInPolyTime
          (fun u : (RuleState × TokenAxiom) × TokenConcept => u.1.2.2.getD 0 ConceptToken.top)
          (encPair (encPair encRuleState encTokenAxiom) encTokens) encToken :=
        hhead.comp (ComputableInPolyTime.fst _ encTokens)
      have hcons : ComputableInPolyTime
          (fun u : (RuleState × TokenAxiom) × TokenConcept =>
            u.1.2.2.getD 0 ConceptToken.top :: u.2)
          (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens :=
        (ComputableInPolyTime.cons encToken).comp (hhead'.prod (by fun_prop))
      have hdrop : ComputableInPolyTime
          (fun u : (RuleState × TokenAxiom) × TokenConcept => u.1.2.2.drop 1)
          (encPair (encPair encRuleState encTokenAxiom) encTokens) encTokens :=
        ComputableInPolyTime.listDropWithInput (by fun_prop) (.const 1)
      have hm1 : ComputableInPolyTime
          (fun u : (RuleState × TokenAxiom) × TokenConcept =>
            u.1.1.2.contains (u.1.2.1, u.1.2.2.getD 0 ConceptToken.top :: u.2))
          (encPair (encPair encRuleState encTokenAxiom) encTokens) encBool :=
        ComputableInPolyTime.contains (by fun_prop) ((by fun_prop : ComputableInPolyTime
          (fun u : (RuleState × TokenAxiom) × TokenConcept => u.1.2.1) _ encTokens).prod hcons)
      have hm2 : ComputableInPolyTime
          (fun u : (RuleState × TokenAxiom) × TokenConcept =>
            u.1.1.2.contains (u.2, u.1.2.2.drop 1))
          (encPair (encPair encRuleState encTokenAxiom) encTokens) encBool :=
        ComputableInPolyTime.contains (by fun_prop) ((by fun_prop : ComputableInPolyTime
          (fun u : (RuleState × TokenAxiom) × TokenConcept => u.2) _ encTokens).prod hdrop)
      exact ComputableInPolyTime.bool_and.comp (hm1.prod hm2)
    exact ComputableInPolyTime.bool_and.comp (hisEx.prod hany)
  have hr6 : ComputableInPolyTime
      (fun r : RuleState × TokenAxiom =>
        r.1.1.1.any fun ax => ax.2 == r.2.2 && r.1.2.contains (r.2.1, ax.1))
      (encPair encRuleState encTokenAxiom) encBool := by
    refine ComputableInPolyTime.anyWithInput hG ?_
    have heq : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenAxiom => u.2.2 == u.1.2.2)
        (encPair (encPair encRuleState encTokenAxiom) encTokenAxiom) encBool :=
      ComputableInPolyTime.beq (by fun_prop) (by fun_prop)
    have hm : ComputableInPolyTime
        (fun u : (RuleState × TokenAxiom) × TokenAxiom =>
          u.1.1.2.contains (u.1.2.1, u.2.1))
        (encPair (encPair encRuleState encTokenAxiom) encTokenAxiom) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp (heq.prod hm)
  exact ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.bool_or.comp (hr1.prod hr2)).prod hr3)).prod hr4)).prod hr5)).prod
      hr6)

@[fun_prop]
theorem computableInPolyTime_elStep :
    ComputableInPolyTime (fun p : TokenQuery × List TokenAxiom => elStep p.1 p.2)
      (encPair encTokenQuery (encList encTokenAxiom)) (encList encTokenAxiom) := by
  unfold elStep
  refine ComputableInPolyTime.filterWithInput
    (computableInPolyTime_elAllPairs.comp (ComputableInPolyTime.fst _ _)) ?_
  have hmem : ComputableInPolyTime
      (fun u : (TokenQuery × List TokenAxiom) × TokenAxiom => u.1.2.contains u.2)
      (encPair (encPair encTokenQuery (encList encTokenAxiom)) encTokenAxiom) encBool := by
    fun_prop
  have hpack : ComputableInPolyTime
      (fun u : (TokenQuery × List TokenAxiom) × TokenAxiom =>
        (((u.1.1.1, elSubconcepts u.1.1), u.1.2), u.2))
      (encPair (encPair encTokenQuery (encList encTokenAxiom)) encTokenAxiom)
      (encPair encRuleState encTokenAxiom) := by
    have hG : ComputableInPolyTime
        (fun u : (TokenQuery × List TokenAxiom) × TokenAxiom => u.1.1.1)
        (encPair (encPair encTokenQuery (encList encTokenAxiom)) encTokenAxiom)
        encTokenOntology := by fun_prop
    have hsub : ComputableInPolyTime
        (fun u : (TokenQuery × List TokenAxiom) × TokenAxiom => elSubconcepts u.1.1)
        (encPair (encPair encTokenQuery (encList encTokenAxiom)) encTokenAxiom)
        (encList encTokens) := by fun_prop
    have hs : ComputableInPolyTime
        (fun u : (TokenQuery × List TokenAxiom) × TokenAxiom => u.1.2)
        (encPair (encPair encTokenQuery (encList encTokenAxiom)) encTokenAxiom)
        (encList encTokenAxiom) := by fun_prop
    have hp : ComputableInPolyTime
        (fun u : (TokenQuery × List TokenAxiom) × TokenAxiom => u.2)
        (encPair (encPair encTokenQuery (encList encTokenAxiom)) encTokenAxiom)
        encTokenAxiom := by fun_prop
    exact (((hG.prod hsub).prod hs).prod hp)
  have hrule := computableInPolyTime_elRuleEnabled.comp hpack
  exact ComputableInPolyTime.bool_or.comp (hmem.prod hrule)

@[fun_prop]
theorem computableInPolyTime_elClosure :
    ComputableInPolyTime elClosure encTokenQuery (encList encTokenAxiom) := by
  unfold elClosure elForced
  have hcount : ComputableInPolyTime (fun q : TokenQuery => (elAllPairs q).length + 1)
      encTokenQuery encUnary :=
    ComputableInPolyTime.unary_add' (by fun_prop) (.const 1)
  exact ComputableInPolyTime.iterateWith .id' hcount (.const [])
    computableInPolyTime_elStep computableInPolyTime_elAllPairs.polyBounded_length
    (fun q n _ => length_encList_sublist encTokenAxiom (elForced_sublist q n))

@[fun_prop]
theorem computableInPolyTime_elEntailsTokens :
    ComputableInPolyTime elEntailsTokens encTokenQuery encBool := by
  unfold elEntailsTokens
  exact ComputableInPolyTime.contains computableInPolyTime_elClosure (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_elDecideTokens :
    ComputableInPolyTime elDecideTokens encTokenQuery encBool := by
  unfold elDecideTokens
  have h1 : ComputableInPolyTime (fun q : TokenQuery => isGroundOntologyTokens q.1)
      encTokenQuery encBool :=
    computableInPolyTime_isGroundOntologyTokens.comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun q : TokenQuery => isGroundAxiomTokens q.2)
      encTokenQuery encBool :=
    computableInPolyTime_isGroundAxiomTokens.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod computableInPolyTime_elEntailsTokens)

@[fun_prop]
theorem computableInPolyTime_elDecide :
    ComputableInPolyTime elDecide encELXQuery encBool :=
  computableInPolyTime_elDecideTokens.comp computableInPolyTime_queryToTokens

/-- **Baader, Brandt, and Lutz (2005), proved unconditionally under standard Lean axioms**:
Ground `EL` axiom entailment is decidable in polynomial time (`P`). -/
theorem elEntailment_mem_P : ELEntailment ∈ Cslib.Complexity.P encELXQuery :=
  ⟨elDecide, computableInPolyTime_elDecide, fun p => (elDecide_eq_true_iff p).symm⟩

end Papers.arxiv_2308_08252
