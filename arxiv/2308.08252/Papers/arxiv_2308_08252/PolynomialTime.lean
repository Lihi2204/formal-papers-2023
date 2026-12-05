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

public import Papers.arxiv_2308_08252.Coincidence
public import Papers.arxiv_2308_08252.ELCompletion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-Time Decidability of `ELX_F2` (Lemma 7 and Theorem 5)

Formalizes the second half of Section 4 of `arXiv:2308.08252`:

* **Lemma 7 (`lem:domainsEqual`, `main.tex:958-962`)**: for every `ELX_F2` ontology `K` and axiom
  `α`, the expansion base collapses to `H^∞ = H^0 ∪ {D | ∃r.D ∈ sub^+(K) ∧ vars(D) = ∅}`.
* **Normalization to at most one variable per axiom (`main.tex:988`)**: every `ELX_F2` ontology
  can be normalized in polynomial time into an equivalent `ELX_F2` ontology in which every axiom
  contains at most one concept variable, yielding a polynomially sized ground `EL` expansion
  `K'^∞`.
* **Theorem 5 (`thm:polynomial`, `main.tex:977-981`)**: axiom entailment in `ELX_F2` under both
  second-order semantics (`ELXF2Entailment`) and `EL`-schema semantics (`ELXF2SchemaEntailment`)
  belongs to `Cslib.Complexity.P encELXQuery`, proved unconditionally under standard Lean axioms
  via the classical `EL` completion algorithm of `ELCompletion.lean`.

## Main definitions

* `Papers.arxiv_2308_08252.ELXF2Entailment`, `ELXF2SchemaEntailment`: decision problems for
  `ELX_F2` entailment under second-order and `EL`-schema semantics.
* `Papers.arxiv_2308_08252.normalizeELXF2Ontology`, `elxF2ToELTokens`, `elxF2DecideTokens`,
  `elxF2Decide`: polynomial-time `V ≤ 1` normalization, finite ground expansion, and decider.

## Main results

* `Papers.arxiv_2308_08252.expansionBase_eq_of_isELXF2`: Lemma 7 (`lem:domainsEqual`).
* `Papers.arxiv_2308_08252.elxF2Entailment_mem_P`,
  `elxF2SchemaEntailment_mem_P`: Theorem 5 (`thm:polynomial`).
-/

public section

namespace Papers.arxiv_2308_08252

open Turing.MultiTapeTM

universe u v w d

private theorem axiom_subPos_eq {NC : Type u} {NR : Type v} {NX : Type w}
    (β : ELXAxiom NC NR NX) : β.subPos = β.rhs.subconcepts := by
  rcases β with ⟨C, D⟩
  exact ELXAxiom.subPos_mk C D

private theorem axiom_vars_eq {NC : Type u} {NR : Type v} {NX : Type w}
    (β : ELXAxiom NC NR NX) : β.vars = β.lhs.vars ∪ β.rhs.vars := by
  rcases β with ⟨C, D⟩
  exact ELXAxiom.vars_mk C D

/-! ### Lemma 7 (`lem:domainsEqual`) and Equivalence with Expansion Entailment -/

section Lemma7

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- One step of `expansionBaseStep` on an `ELX_F2` ontology adds only the ground existential
fillers of `sub^+(K)`. -/
theorem expansionBaseStep_eq_of_isELXF2 {K : ELXOntology NC NR NX} (hK : ELXOntology.IsELXF2 K)
    (H : Set (ELXConcept NC NR NX)) :
    expansionBaseStep K H =
      H ∪ {D | (∃ r : NR, ELXConcept.existsR r D ∈ K.subPos) ∧ D.IsGround} := by
  ext C
  rw [mem_expansionBaseStep_iff]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (hH | ⟨D, r, hsub, hC⟩)
    · exact Or.inl hH
    · rcases ELXOntology.mem_subPos_iff.mp hsub with ⟨β, hβ, hβsub⟩
      have hβf2 := ELXAxiom.isELXF2_iff.mp (ELXOntology.isELXF2_iff.mp hK β hβ)
      rcases hβf2.2 r D hβsub with ⟨X, rfl⟩ | hDg
      · rw [ELXConcept.instances_var] at hC
        exact Or.inl hC
      · rw [ELXConcept.instances_of_isGround H hDg, Set.mem_singleton_iff] at hC
        subst hC
        exact Or.inr ⟨⟨r, hsub⟩, hDg⟩
  · rintro (hH | ⟨⟨r, hsub⟩, hDg⟩)
    · exact Or.inl hH
    · refine Or.inr ⟨C, r, hsub, ?_⟩
      rw [ELXConcept.instances_of_isGround H hDg]
      exact Set.mem_singleton C

/-- **Lemma 7 (`lem:domainsEqual`, `main.tex:958-962`)**:
For every `ELX_F2` ontology `K` and axiom `α`, the expansion base `H^∞` equals
`H^0 ∪ {D | ∃r.D ∈ sub^+(K) ∧ vars(D) = ∅}`. -/
theorem expansionBase_eq_of_isELXF2 {K : ELXOntology NC NR NX} (hK : ELXOntology.IsELXF2 K)
    (α : ELXAxiom NC NR NX) :
    expansionBase K α =
      expansionBaseZero α ∪ {D | (∃ r : NR, ELXConcept.existsR r D ∈ K.subPos) ∧ D.IsGround} := by
  let S : Set (ELXConcept NC NR NX) :=
    {D | (∃ r : NR, ELXConcept.existsR r D ∈ K.subPos) ∧ D.IsGround}
  have hstep : ∀ i : ℕ, expansionBaseIter K α (i + 1) = expansionBaseZero α ∪ S := by
    intro i
    induction i with
    | zero =>
      rw [expansionBaseIter_succ, expansionBaseIter_zero, expansionBaseStep_eq_of_isELXF2 hK]
    | succ i ih =>
      rw [expansionBaseIter_succ, ih, expansionBaseStep_eq_of_isELXF2 hK, Set.union_assoc,
        Set.union_self]
  ext C
  rw [mem_expansionBase_iff]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      rw [expansionBaseIter_zero] at hi
      exact Or.inl hi
    | succ j =>
      rw [hstep j] at hi
      exact hi
  · intro hC
    exact ⟨1, by rw [hstep 0]; exact hC⟩

/-- For any `ELX_F1` ontology `K` and ground `EL` axiom `α`, second-order entailment `K ⊨² α`
coincides with classical ground entailment `K^∞ ⊨ α` from the expansion `K^∞`. -/
theorem soEntails_iff_groundEntails_expansion {K : ELXOntology NC NR NX}
    (hK : ELXOntology.IsELXF1 K) {α : ELXAxiom NC NR NX} (hα : α.IsGround) :
    SOEntails.{u, v, w, max u v w d} K α ↔
      GroundEntails.{u, v, w, max u v w d} (expansion K α) α := by
  constructor
  · intro hent
    exact groundEntails_expansion_of_soEntails.{u, v, w, max u v w d} hK hα hent
  · intro hent
    rw [soEntails_iff]
    intro I hI
    rw [modelsSO_iff_modelsGround hα]
    rw [expansion_eq_instances] at hent
    exact groundEntails_iff.mp hent I (modelsGroundOntology_instances_of_modelsSO hI)

end Lemma7

/-! ### Normalization of `ELX_F2` Ontologies to `V ≤ 1` Variables per Axiom (`main.tex:988`) -/

section Normalization

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Replace every concept variable other than `keep` (all variables if `keep = none`) by `⊤`. -/
@[expose] def substOtherTop [DecidableEq NX] (keep : Option NX) (C : ELXConcept NC NR NX) :
    ELXConcept NC NR NX :=
  C.subst fun Y => if some Y = keep then .var Y else .top

/-- Normalize a single top-level RHS conjunct `Dj` paired with LHS `C`. -/
@[expose] def normalizeOneConjunct [DecidableEq NX] (C Dj : ELXConcept NC NR NX) :
    ELXAxiom NC NR NX :=
  match Dj with
  | .existsR _ (.var X) => ⟨substOtherTop (some X) C, Dj⟩
  | _ => ⟨substOtherTop none C, Dj⟩

theorem normalizeOneConjunct_existsVar [DecidableEq NX] (C : ELXConcept NC NR NX) (r : NR)
    (X : NX) :
    normalizeOneConjunct C (.existsR r (.var X)) =
      ⟨substOtherTop (some X) C, .existsR r (.var X)⟩ := rfl

theorem normalizeOneConjunct_of_isGround [DecidableEq NX] (C : ELXConcept NC NR NX)
    {Dj : ELXConcept NC NR NX} (hDg : Dj.IsGround) :
    normalizeOneConjunct C Dj = ⟨substOtherTop none C, Dj⟩ := by
  unfold normalizeOneConjunct
  cases Dj with
  | top | atom _ | var _ | and _ _ => rfl
  | existsR r E =>
    cases E with
    | top | atom _ | and _ _ | existsR _ _ => rfl
    | var X =>
      exact (ELXConcept.not_isGround_var X ((ELXConcept.isGround_existsR_iff r _).mp hDg)).elim

theorem normalizeOneConjunct_rhs [DecidableEq NX] (C Dj : ELXConcept NC NR NX) :
    (normalizeOneConjunct C Dj).rhs = Dj := by
  unfold normalizeOneConjunct
  cases Dj with
  | top | atom _ | var _ | and _ _ => rfl
  | existsR r E =>
    cases E with
    | top | atom _ | var _ | and _ _ | existsR _ _ => rfl

theorem eval_conjunctList {I : Interp.{u, v, d} NC NR} {η : Valuation I NX}
    (C : ELXConcept NC NR NX) (a : I.Dom) :
    a ∈ C.eval I η ↔ ∀ D ∈ C.conjunctList, a ∈ D.eval I η := by
  induction C with
  | top | atom _ | var _ | existsR _ _ => simp
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [ELXConcept.eval_and, Set.mem_inter_iff, ELXConcept.conjunctList_and,
      List.mem_append, ih₁, ih₂]
    exact ⟨fun ⟨h1, h2⟩ D hD => hD.elim (h1 D) (h2 D),
      fun h => ⟨fun D hD => h D (Or.inl hD), fun D hD => h D (Or.inr hD)⟩⟩

theorem modelsSO_iff_forall_conjunctList {I : Interp.{u, v, d} NC NR}
    (C D : ELXConcept NC NR NX) :
    ModelsSO I ⟨C, D⟩ ↔ ∀ Dj ∈ D.conjunctList, ModelsSO I ⟨C, Dj⟩ := by
  simp only [modelsSO_iff, modelsAt_iff, Set.subset_def]
  constructor
  · intro h Dj hDj η a ha
    exact (eval_conjunctList D a).mp (h η a ha) Dj hDj
  · intro h η a ha
    exact (eval_conjunctList D a).mpr fun Dj hDj => h Dj hDj η a ha

theorem mem_subconcepts_of_mem_conjunctList {C D : ELXConcept NC NR NX}
    (hD : D ∈ C.conjunctList) : D ∈ C.subconcepts := by
  induction C with
  | top | atom _ | var _ | existsR _ _ =>
    simp only [ELXConcept.conjunctList_top, ELXConcept.conjunctList_atom,
      ELXConcept.conjunctList_var, ELXConcept.conjunctList_existsR, List.mem_singleton] at hD
    subst hD
    exact ELXConcept.self_mem_subconcepts _
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [ELXConcept.conjunctList_and, List.mem_append] at hD
    rw [ELXConcept.subconcepts_and]
    rcases hD with h1 | h2
    · exact Or.inr (Or.inl (ih₁ h1))
    · exact Or.inr (Or.inr (ih₂ h2))

theorem existsR_mem_subconcepts_iff_exists_conjunctList {C : ELXConcept NC NR NX}
    {r : NR} {E : ELXConcept NC NR NX} :
    ELXConcept.existsR r E ∈ C.subconcepts ↔
      ∃ D ∈ C.conjunctList, ELXConcept.existsR r E ∈ D.subconcepts := by
  induction C with
  | top | atom _ | var _ | existsR _ _ => simp
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [ELXConcept.subconcepts_and, Set.mem_insert_iff, reduceCtorEq, false_or,
      Set.mem_union, ELXConcept.conjunctList_and, List.mem_append, ih₁, ih₂]
    constructor
    · rintro (⟨D, hD, hsub⟩ | ⟨D, hD, hsub⟩)
      · exact ⟨D, Or.inl hD, hsub⟩
      · exact ⟨D, Or.inr hD, hsub⟩
    · rintro ⟨D, hD | hD, hsub⟩
      · exact Or.inl ⟨D, hD, hsub⟩
      · exact Or.inr ⟨D, hD, hsub⟩

theorem vars_eq_biUnion_conjunctList (C : ELXConcept NC NR NX) :
    C.vars = ⋃ D ∈ C.conjunctList, D.vars := by
  induction C with
  | top | atom _ | var _ | existsR _ _ => simp
  | and C₁ C₂ ih₁ ih₂ =>
    ext X
    simp only [ELXConcept.vars_and, Set.mem_union, ELXConcept.conjunctList_and, List.mem_append,
      Set.mem_iUnion, exists_prop]
    rw [ih₁, ih₂]
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨D, hD, hX⟩ | ⟨D, hD, hX⟩)
      · exact ⟨D, Or.inl hD, hX⟩
      · exact ⟨D, Or.inr hD, hX⟩
    · rintro ⟨D, hD | hD, hX⟩
      · exact Or.inl ⟨D, hD, hX⟩
      · exact Or.inr ⟨D, hD, hX⟩

/-- Structural characterization of `ELX_F2` right-hand side concepts. -/
theorem isSafe_and_elxF2Rhs_iff (D : ELXConcept NC NR NX) :
    (D.IsSafe ∧ ∀ r E, ELXConcept.existsR r E ∈ D.subconcepts →
      (∃ X, E = .var X) ∨ E.IsGround) ↔
    ((∀ Dj ∈ D.conjunctList, ∀ X, Dj ≠ .var X) ∧
      ∀ r E, ELXConcept.existsR r E ∈ D.subconcepts → (∃ X, E = .var X) ∨ E.IsGround) := by
  constructor
  · rintro ⟨hsafe, hf2⟩
    refine ⟨?_, hf2⟩
    induction D with
    | top | atom _ | existsR _ _ =>
      intro Dj hDj X hEq
      simp only [ELXConcept.conjunctList_top, ELXConcept.conjunctList_atom,
        ELXConcept.conjunctList_existsR, List.mem_singleton] at hDj
      subst hDj
      exact nomatch hEq
    | var X => exact (ELXConcept.not_isSafe_var X hsafe).elim
    | and D₁ D₂ ih₁ ih₂ =>
      have ⟨hs1, hs2⟩ := ELXConcept.isSafe_and_iff.mp hsafe
      intro Dj hDj X hEq
      simp only [ELXConcept.conjunctList_and, List.mem_append] at hDj
      rcases hDj with h1 | h2
      · exact ih₁ hs1
          (fun r E h => hf2 r E (by rw [ELXConcept.subconcepts_and]; exact Or.inr (Or.inl h)))
          Dj h1 X hEq
      · exact ih₂ hs2
          (fun r E h => hf2 r E (by rw [ELXConcept.subconcepts_and]; exact Or.inr (Or.inr h)))
          Dj h2 X hEq
  · rintro ⟨hnoVar, hf2⟩
    refine ⟨?_, hf2⟩
    induction D with
    | top => exact .top
    | atom A => exact .atom A
    | var X => exact (hnoVar (.var X) (by simp) X rfl).elim
    | and D₁ D₂ ih₁ ih₂ =>
      exact .and
        (ih₁ (fun Dj hDj => hnoVar Dj (by simp [hDj]))
          (fun r E h => hf2 r E (by rw [ELXConcept.subconcepts_and]; exact Or.inr (Or.inl h))))
        (ih₂ (fun Dj hDj => hnoVar Dj (by simp [hDj]))
          (fun r E h => hf2 r E (by rw [ELXConcept.subconcepts_and]; exact Or.inr (Or.inr h))))
    | existsR r E =>
      rcases hf2 r E (ELXConcept.self_mem_subconcepts _) with ⟨X, rfl⟩ | hEg
      · exact .existsVar r X
      · exact .existsSafe (ELXConcept.isSafe_of_isGround hEg)

/-- Every top-level conjunct of an `ELX_F2` right-hand side is either ground or of the form
`∃r.X`. -/
theorem conjunctList_cases_of_elxF2Rhs {D : ELXConcept NC NR NX}
    (hsafe : D.IsSafe)
    (hf2 : ∀ r E, ELXConcept.existsR r E ∈ D.subconcepts → (∃ X, E = .var X) ∨ E.IsGround)
    {Dj : ELXConcept NC NR NX} (hDj : Dj ∈ D.conjunctList) :
    Dj.IsGround ∨ ∃ r X, Dj = .existsR r (.var X) := by
  induction D with
  | top =>
    simp only [ELXConcept.conjunctList_top, List.mem_singleton] at hDj
    subst hDj
    exact Or.inl ELXConcept.isGround_top
  | atom A =>
    simp only [ELXConcept.conjunctList_atom, List.mem_singleton] at hDj
    subst hDj
    exact Or.inl (ELXConcept.isGround_atom A)
  | var X => exact (ELXConcept.not_isSafe_var X hsafe).elim
  | and D₁ D₂ ih₁ ih₂ =>
    have ⟨hs1, hs2⟩ := ELXConcept.isSafe_and_iff.mp hsafe
    simp only [ELXConcept.conjunctList_and, List.mem_append] at hDj
    rcases hDj with h1 | h2
    · exact ih₁ hs1
        (fun r E h => hf2 r E (by rw [ELXConcept.subconcepts_and]; exact Or.inr (Or.inl h))) h1
    · exact ih₂ hs2
        (fun r E h => hf2 r E (by rw [ELXConcept.subconcepts_and]; exact Or.inr (Or.inr h))) h2
  | existsR r E =>
    simp only [ELXConcept.conjunctList_existsR, List.mem_singleton] at hDj
    subst hDj
    rcases hf2 r E (ELXConcept.self_mem_subconcepts _) with ⟨X, rfl⟩ | hEg
    · exact Or.inr ⟨r, X, rfl⟩
    · exact Or.inl ((ELXConcept.isGround_existsR_iff r E).mpr hEg)

/-- Replacing variables not occurring in `D` on the left-hand side of `C ⊑ D` by `⊤` preserves
second-order satisfaction in every interpretation. -/
theorem modelsSO_substOtherTop_iff [DecidableEq NX] {I : Interp.{u, v, d} NC NR}
    {keep : Option NX} {C D : ELXConcept NC NR NX}
    (hD : ∀ Y ∈ D.vars, some Y = keep) :
    ModelsSO I ⟨substOtherTop keep C, D⟩ ↔ ModelsSO I ⟨C, D⟩ := by
  constructor
  · intro h
    rw [modelsSO_iff]
    intro η
    rw [modelsAt_iff]
    intro a ha
    let η' : Valuation I NX := fun Y => if some Y = keep then η Y else Set.univ
    have hle : ∀ Y, η Y ⊆ η' Y := by
      intro Y
      dsimp only [η']
      split_ifs
      · exact Set.Subset.rfl
      · exact Set.subset_univ _
    have hsub : a ∈ C.eval I η' := eval_mono_valuation (fun Y _ => hle Y) ha
    have heqC : (substOtherTop keep C).eval I η = C.eval I η' := by
      unfold substOtherTop
      rw [ELXConcept.eval_subst]
      apply ELXConcept.eval_congr
      intro Y _
      dsimp only [η']
      split_ifs <;> simp
    exact modelsAt_iff.mp (modelsSO_iff.mp h η) (heqC.symm ▸ hsub)
  · intro h
    rw [modelsSO_iff]
    intro η
    rw [modelsAt_iff]
    intro a ha
    let η' : Valuation I NX := fun Y => if some Y = keep then η Y else Set.univ
    have heqC : (substOtherTop keep C).eval I η = C.eval I η' := by
      unfold substOtherTop
      rw [ELXConcept.eval_subst]
      apply ELXConcept.eval_congr
      intro Y _
      dsimp only [η']
      split_ifs <;> simp
    have heqD : D.eval I η' = D.eval I η := by
      apply ELXConcept.eval_congr
      intro Y hY
      dsimp only [η']
      simp [hD Y hY]
    rw [heqC] at ha
    rw [← heqD]
    exact modelsAt_iff.mp (modelsSO_iff.mp h η') ha

theorem vars_substOtherTop [DecidableEq NX] (keep : Option NX) (C : ELXConcept NC NR NX) :
    (substOtherTop keep C).vars = {Y ∈ C.vars | some Y = keep} := by
  ext Y
  unfold substOtherTop
  rw [ELXConcept.vars_subst]
  simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Z, hZ, hY⟩
    split_ifs at hY with hZk
    · simp only [ELXConcept.vars_var, Set.mem_singleton_iff] at hY
      subst hY
      exact ⟨hZ, hZk⟩
    · simp only [ELXConcept.vars_top, Set.mem_empty_iff_false] at hY
  · rintro ⟨hY, hYk⟩
    refine ⟨Y, hY, ?_⟩
    simp [hYk]

theorem isLinear_substOtherTop [DecidableEq NX] (keep : Option NX) {C : ELXConcept NC NR NX}
    (hC : C.IsLinear) : (substOtherTop keep C).IsLinear := by
  induction C with
  | top | atom _ => exact hC
  | var X =>
    unfold substOtherTop
    simp only [ELXConcept.subst_var]
    split_ifs <;> simp
  | existsR r C ih =>
    unfold substOtherTop
    rw [ELXConcept.subst_existsR, ELXConcept.isLinear_existsR_iff]
    exact ih ((ELXConcept.isLinear_existsR_iff r C).mp hC)
  | and C₁ C₂ ih₁ ih₂ =>
    rw [ELXConcept.isLinear_and_iff] at hC
    unfold substOtherTop
    rw [ELXConcept.subst_and, ELXConcept.isLinear_and_iff]
    refine ⟨ih₁ hC.1, ih₂ hC.2.1, ?_⟩
    rw [Set.disjoint_left]
    intro X h1 h2
    have h1' : X ∈ C₁.vars := ((Set.ext_iff.mp (vars_substOtherTop keep C₁) X).mp h1).1
    have h2' : X ∈ C₂.vars := ((Set.ext_iff.mp (vars_substOtherTop keep C₂) X).mp h2).1
    exact Set.disjoint_left.mp hC.2.2 h1' h2'

/-- Normalize a single `ELX_F2` axiom `C ⊑ D` into a list of `ELX_F2` axioms, each having at most
one concept variable (`V ≤ 1`). -/
@[expose] def normalizeELXF2Axiom [DecidableEq NX] (β : ELXAxiom NC NR NX) :
    List (ELXAxiom NC NR NX) :=
  β.rhs.conjunctList.map (normalizeOneConjunct β.lhs)

/-- Normalize a finite `ELX_F2` ontology into a list of `V ≤ 1` `ELX_F2` axioms. -/
@[expose] def normalizeELXF2Ontology [DecidableEq NX] (K : List (ELXAxiom NC NR NX)) :
    List (ELXAxiom NC NR NX) :=
  K.flatMap normalizeELXF2Axiom

theorem modelsSO_normalizeELXF2Axiom_iff [DecidableEq NX] {I : Interp.{u, v, d} NC NR}
    {β : ELXAxiom NC NR NX} (hβ : β.IsELXF2) :
    (∀ γ ∈ normalizeELXF2Axiom β, ModelsSO I γ) ↔ ModelsSO I β := by
  have ⟨hβ1, hβ2⟩ := ELXAxiom.isELXF2_iff.mp hβ
  have ⟨_, _, hsafe⟩ := ELXAxiom.isELXF1_iff.mp hβ1
  have hf2 : ∀ r E, ELXConcept.existsR r E ∈ β.rhs.subconcepts →
      (∃ X, E = .var X) ∨ E.IsGround := by
    intro r E hE
    exact hβ2 r E (by rw [axiom_subPos_eq]; exact hE)
  rw [modelsSO_iff_forall_conjunctList β.lhs β.rhs]
  simp only [normalizeELXF2Axiom, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun Dj hDj => ?_
  rcases conjunctList_cases_of_elxF2Rhs hsafe hf2 hDj with hDg | ⟨r, X, rfl⟩
  · rw [normalizeOneConjunct_of_isGround β.lhs hDg]
    exact modelsSO_substOtherTop_iff fun Y hY =>
      False.elim (by rw [ELXConcept.isGround_iff_forall_not_mem_vars] at hDg; exact hDg Y hY)
  · rw [normalizeOneConjunct_existsVar]
    exact modelsSO_substOtherTop_iff fun Y hY => by
      simp only [ELXConcept.vars_existsR, ELXConcept.vars_var, Set.mem_singleton_iff] at hY
      rw [hY]

theorem isELXF2_of_mem_normalizeELXF2Axiom [DecidableEq NX] {β γ : ELXAxiom NC NR NX}
    (hβ : β.IsELXF2) (hγ : γ ∈ normalizeELXF2Axiom β) : γ.IsELXF2 := by
  have ⟨hβ1, hβ2⟩ := ELXAxiom.isELXF2_iff.mp hβ
  have ⟨hrr, hlin, hsafe⟩ := ELXAxiom.isELXF1_iff.mp hβ1
  have hf2 : ∀ r E, ELXConcept.existsR r E ∈ β.rhs.subconcepts →
      (∃ X, E = .var X) ∨ E.IsGround := by
    intro r E hE
    exact hβ2 r E (by rw [axiom_subPos_eq]; exact hE)
  simp only [normalizeELXF2Axiom, List.mem_map] at hγ
  rcases hγ with ⟨Dj, hDj, rfl⟩
  have hsubDj : Dj ∈ β.rhs.subconcepts := mem_subconcepts_of_mem_conjunctList hDj
  have hf2Dj : ∀ r E, ELXConcept.existsR r E ∈ Dj.subconcepts →
      (∃ X, E = .var X) ∨ E.IsGround :=
    fun r E hE => hf2 r E (ELXConcept.subconcepts_trans hE hsubDj)
  rcases conjunctList_cases_of_elxF2Rhs hsafe hf2 hDj with hDg | ⟨r, X, rfl⟩
  · rw [normalizeOneConjunct_of_isGround β.lhs hDg, ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff]
    refine ⟨⟨?_, isLinear_substOtherTop none hlin, ELXConcept.isSafe_of_isGround hDg⟩, ?_⟩
    · rw [ELXAxiom.isRangeRestricted_iff]
      intro Y hY
      exact False.elim (by rw [ELXConcept.isGround_iff_forall_not_mem_vars] at hDg; exact hDg Y hY)
    · intro r E hE
      rw [ELXAxiom.subPos_mk] at hE
      exact hf2Dj r E hE
  · rw [normalizeOneConjunct_existsVar, ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff]
    refine ⟨⟨?_, isLinear_substOtherTop (some X) hlin, .existsVar r X⟩, ?_⟩
    · rw [ELXAxiom.isRangeRestricted_iff]
      intro Y hY
      simp only [ELXConcept.vars_existsR, ELXConcept.vars_var, Set.mem_singleton_iff] at hY
      subst hY
      rw [vars_substOtherTop]
      refine ⟨ELXAxiom.isRangeRestricted_iff.mp hrr ?_, rfl⟩
      rw [vars_eq_biUnion_conjunctList]
      exact Set.mem_iUnion₂.mpr ⟨_, hDj, by simp⟩
    · intro r' E hE
      rw [ELXAxiom.subPos_mk] at hE
      exact hf2Dj r' E hE

theorem modelsSOOntology_normalizeELXF2Ontology_iff [DecidableEq NX]
    {I : Interp.{u, v, d} NC NR} {K : List (ELXAxiom NC NR NX)}
    (hK : ∀ β ∈ K, β.IsELXF2) :
    ModelsSOOntology I {γ | γ ∈ normalizeELXF2Ontology K} ↔
      ModelsSOOntology I {β | β ∈ K} := by
  simp only [modelsSOOntology_iff, Set.mem_ofPred_eq, normalizeELXF2Ontology, List.mem_flatMap]
  constructor
  · intro h β hβ
    exact (modelsSO_normalizeELXF2Axiom_iff (hK β hβ)).mp fun γ hγ => h γ ⟨β, hβ, hγ⟩
  · rintro h γ ⟨β, hβ, hγ⟩
    exact (modelsSO_normalizeELXF2Axiom_iff (hK β hβ)).mpr (h β hβ) γ hγ

theorem soEntails_normalizeELXF2Ontology_iff [DecidableEq NX]
    {K : List (ELXAxiom NC NR NX)} (hK : ∀ β ∈ K, β.IsELXF2) (α : ELXAxiom NC NR NX) :
    SOEntails.{u, v, w, d} {γ | γ ∈ normalizeELXF2Ontology K} α ↔
      SOEntails.{u, v, w, d} {β | β ∈ K} α := by
  simp only [soEntails_iff, modelsSOOntology_normalizeELXF2Ontology_iff hK]

theorem isELXF2_normalizeELXF2Ontology [DecidableEq NX] {K : List (ELXAxiom NC NR NX)}
    (hK : ∀ β ∈ K, β.IsELXF2) :
    ELXOntology.IsELXF2 {γ | γ ∈ normalizeELXF2Ontology K} := by
  rw [ELXOntology.isELXF2_iff]
  intro γ hγ
  simp only [Set.mem_ofPred_eq, normalizeELXF2Ontology, List.mem_flatMap] at hγ
  rcases hγ with ⟨β, hβ, hγ⟩
  exact isELXF2_of_mem_normalizeELXF2Axiom (hK β hβ) hγ

theorem expansionBase_normalizeELXF2Ontology [DecidableEq NX] {K : List (ELXAxiom NC NR NX)}
    (hK : ∀ β ∈ K, β.IsELXF2) (α : ELXAxiom NC NR NX) :
    expansionBase {γ | γ ∈ normalizeELXF2Ontology K} α = expansionBase {β | β ∈ K} α := by
  rw [expansionBase_eq_of_isELXF2 (isELXF2_normalizeELXF2Ontology hK),
    expansionBase_eq_of_isELXF2 (ELXOntology.isELXF2_iff.mpr hK)]
  congr 1
  ext D
  simp only [Set.mem_ofPred_eq, ELXOntology.mem_subPos_iff,
    normalizeELXF2Ontology, List.mem_flatMap]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨r, γ, ⟨β, hβ, hγ⟩, hsub⟩
    simp only [normalizeELXF2Axiom, List.mem_map] at hγ
    rcases hγ with ⟨Dj, hDj, rfl⟩
    rw [axiom_subPos_eq, normalizeOneConjunct_rhs] at hsub
    refine ⟨r, β, hβ, ?_⟩
    rw [axiom_subPos_eq]
    exact ELXConcept.subconcepts_trans hsub (mem_subconcepts_of_mem_conjunctList hDj)
  · rintro ⟨r, β, hβ, hsub⟩
    rw [axiom_subPos_eq] at hsub
    rcases existsR_mem_subconcepts_iff_exists_conjunctList.mp hsub with ⟨Dj, hDj, hDsub⟩
    refine ⟨r, normalizeOneConjunct β.lhs Dj,
      ⟨β, hβ, List.mem_map.mpr ⟨Dj, hDj, rfl⟩⟩, ?_⟩
    rw [axiom_subPos_eq, normalizeOneConjunct_rhs]
    exact hDsub

end Normalization

/-! ### Token-Level `ELX_F2` Syntax Recognizer and Polynomial-Time Expansion -/

/-- Extract the variable identifier if `t = .var X`, and `0` otherwise. -/
@[expose] def ConceptToken.varIdx : ConceptToken → ℕ
  | .var X => X
  | _ => 0

private abbrev encTokenSum' : (Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ) ↪ List Bool :=
  encSum encBool (encSum encNat (encSum encNat encNat))

@[fun_prop]
theorem computableInPolyTime_varIdx :
    ComputableInPolyTime ConceptToken.varIdx encToken encNat := by
  have hto : ComputableInPolyTime ConceptToken.equivSum encToken encTokenSum' :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h : ConceptToken.varIdx = (Sum.elim (fun _ : Bool => (0 : ℕ))
      (Sum.elim (fun _ : ℕ => (0 : ℕ))
        (Sum.elim (fun X : ℕ => X) (fun _ : ℕ => (0 : ℕ))))) ∘
      ConceptToken.equivSum := by
    funext t; cases t <;> rfl
  rw [h]
  exact (ComputableInPolyTime.sumElim (.const 0)
    (ComputableInPolyTime.sumElim (.const 0)
      (ComputableInPolyTime.sumElim .id' (.const 0)))).comp hto

/-- All existential fillers `E` for `∃r.E ∈ sub(C)`, computed directly on Polish tokens. -/
@[expose] def existsFillersTokens (ts : TokenConcept) : List TokenConcept :=
  ((subTokens ts).filter fun u => !((u.getD 0 .top).getExistsR? == none)).map fun u => u.drop 1

theorem mem_existsFillersTokens_iff (C : ELXConcept ℕ ℕ ℕ) (u : TokenConcept) :
    u ∈ existsFillersTokens (toTokens C) ↔
      ∃ (r : ℕ) (D : ELXConcept ℕ ℕ ℕ),
        ELXConcept.existsR r D ∈ C.subconcepts ∧ u = toTokens D := by
  simp only [existsFillersTokens, List.mem_map, List.mem_filter, mem_subTokens_iff,
    Bool.not_eq_true']
  constructor
  · rintro ⟨v, ⟨⟨E, hE, rfl⟩, hEx⟩, rfl⟩
    cases E with
    | top | atom _ | var _ | and _ _ => simp at hEx
    | existsR r D => exact ⟨r, D, hE, by simp [toTokens_existsR]⟩
  · rintro ⟨r, D, hsub, rfl⟩
    refine ⟨toTokens (.existsR r D), ⟨⟨.existsR r D, hsub, rfl⟩, ?_⟩, ?_⟩
    · simp [toTokens_existsR]
    · simp [toTokens_existsR]

@[fun_prop]
theorem computableInPolyTime_existsFillersTokens :
    ComputableInPolyTime existsFillersTokens encTokens (encList encTokens) := by
  unfold existsFillersTokens
  have hfilt : ComputableInPolyTime
      (fun ts : TokenConcept =>
        (subTokens ts).filter fun u => !((u.getD 0 ConceptToken.top).getExistsR? == none))
      encTokens (encList encTokens) := by
    refine ComputableInPolyTime.filterWithInput computableInPolyTime_subTokens ?_
    have hhead : ComputableInPolyTime
        (fun p : TokenConcept × TokenConcept => p.2.getD 0 ConceptToken.top)
        (encPair encTokens encTokens) encToken :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (.const 0) ConceptToken.top
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.beq (computableInPolyTime_getExistsR?.comp hhead) (.const none))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ComputableInPolyTime.listDropWithInput (by fun_prop) (.const 1)

/-- Boolean recognizer for duplicate-free lists of concept tokens. -/
@[expose] def isNodupTokens (l : List ConceptToken) : Bool :=
  (List.range l.length).all fun i => !((l.drop (i + 1)).contains (l.getD i .top))

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getD_eq_default_of_le {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

theorem isNodupTokens_eq_true_iff (l : List ConceptToken) :
    isNodupTokens l = true ↔ l.Nodup := by
  simp only [isNodupTokens, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hEq
    dsimp only at hEq
    by_contra hne
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := by omega
    rcases hlt with hij | hji
    · have hnot : l.getD i.1 .top ∉ l.drop (i.1 + 1) := by
        intro hmem
        have hc := h i.1 i.2
        rw [List.contains_iff_mem.mpr hmem] at hc
        exact Bool.noConfusion hc
      rw [getD_eq_getElem_of_lt _ _ i.2] at hnot
      apply hnot
      rw [hEq, List.mem_drop_iff_getElem]
      refine ⟨j.1 - (i.1 + 1), by omega, ?_⟩
      congr 1
      omega
    · have hnot : l.getD j.1 .top ∉ l.drop (j.1 + 1) := by
        intro hmem
        have hc := h j.1 j.2
        rw [List.contains_iff_mem.mpr hmem] at hc
        exact Bool.noConfusion hc
      rw [getD_eq_getElem_of_lt _ _ j.2] at hnot
      apply hnot
      rw [← hEq, List.mem_drop_iff_getElem]
      refine ⟨i.1 - (j.1 + 1), by omega, ?_⟩
      congr 1
      omega
  · intro hinj i hi
    cases hval : (l.drop (i + 1)).contains (l.getD i .top)
    · rfl
    · have hmem := List.contains_iff_mem.mp hval
      rw [getD_eq_getElem_of_lt _ _ hi, List.mem_drop_iff_getElem] at hmem
      rcases hmem with ⟨k, hk, hEq⟩
      have hidx := congrArg Fin.val (@hinj ⟨i + 1 + k, by omega⟩ ⟨i, hi⟩ hEq)
      dsimp only at hidx
      omega

/-- Boolean recognizer for linear `ELX` concepts on Polish tokens. -/
@[expose] def isLinearTokens (ts : TokenConcept) : Bool :=
  isNodupTokens (ts.filter ConceptToken.isVar)

private theorem filter_isVar_toTokens (C : ELXConcept ℕ ℕ ℕ) :
    (toTokens C).filter ConceptToken.isVar = C.varList.map ConceptToken.var := by
  induction C with
  | top | atom _ => simp
  | var X => simp
  | existsR r C ih => simpa [toTokens_existsR] using ih
  | and C D ihC ihD =>
    simp [toTokens_and, List.filter_append, ihC, ihD]

theorem isLinearTokens_toTokens (C : ELXConcept ℕ ℕ ℕ) :
    isLinearTokens (toTokens C) = true ↔ C.IsLinear := by
  rw [isLinearTokens, isNodupTokens_eq_true_iff, filter_isVar_toTokens,
    List.nodup_map_iff (fun _ _ h => ConceptToken.var.inj h), ELXConcept.isLinear_iff_nodup_varList]

/-- Boolean recognizer for `ELX_F2` axioms on Polish tokens. -/
@[expose] def isELXF2AxiomTokens (a : TokenAxiom) : Bool :=
  (a.2.all fun t => !t.isVar || a.1.contains t) &&
  isLinearTokens a.1 &&
  ((topConjuncts a.2).all fun u => !(u.getD 0 .top).isVar) &&
  ((existsFillersTokens a.2).all fun e => (e.getD 0 .top).isVar || isGroundTokens e)

/-- Boolean recognizer for `ELX_F2` ontologies on Polish tokens. -/
@[expose] def isELXF2OntologyTokens (K : TokenOntology) : Bool :=
  K.all isELXF2AxiomTokens

private theorem mem_toTokens_var_iff (C : ELXConcept ℕ ℕ ℕ) (X : ℕ) :
    ConceptToken.var X ∈ toTokens C ↔ X ∈ C.vars := by
  induction C with
  | top | atom _ => simp
  | var Y => simp
  | existsR r C ih => simpa [toTokens_existsR] using ih
  | and C D ihC ihD => simp [toTokens_and, ihC, ihD]

private theorem isVar_head_toTokens_iff (C : ELXConcept ℕ ℕ ℕ) :
    ((toTokens C).getD 0 .top).isVar = true ↔ ∃ X, C = .var X := by
  cases C with
  | top | atom _ | and _ _ | existsR _ _ => simp
  | var X => simp

theorem isELXF2AxiomTokens_axiomToTokens (β : ELXAxiom ℕ ℕ ℕ) :
    isELXF2AxiomTokens (axiomToTokens β) = true ↔ β.IsELXF2 := by
  simp only [isELXF2AxiomTokens, axiomToTokens_fst, axiomToTokens_snd, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    isLinearTokens_toTokens, topConjuncts_toTokens, List.mem_map, mem_existsFillersTokens_iff]
  have hrr : (∀ t ∈ toTokens β.rhs, t.isVar = false ∨ t ∈ toTokens β.lhs) ↔
      β.IsRangeRestricted := by
    rw [ELXAxiom.isRangeRestricted_iff]
    constructor
    · intro h X hX
      have hmem := (mem_toTokens_var_iff β.rhs X).mpr hX
      rcases h (.var X) hmem with hv | hin
      · simp at hv
      · exact (mem_toTokens_var_iff β.lhs X).mp hin
    · intro h t ht
      cases t with
      | top | atom _ | and | existsR _ => exact Or.inl rfl
      | var X =>
        exact Or.inr ((mem_toTokens_var_iff β.lhs X).mpr
          (h ((mem_toTokens_var_iff β.rhs X).mp ht)))
  have hnoVar : (∀ u, (∃ Dj ∈ β.rhs.conjunctList, toTokens Dj = u) →
      (u.getD 0 .top).isVar = false) ↔
      (∀ Dj ∈ β.rhs.conjunctList, ∀ X, Dj ≠ .var X) := by
    constructor
    · intro h Dj hDj X hEq
      have hf := h (toTokens Dj) ⟨Dj, hDj, rfl⟩
      rw [hEq] at hf
      simp at hf
    · rintro h _ ⟨Dj, hDj, rfl⟩
      cases hval : ((toTokens Dj).getD 0 .top).isVar
      · rfl
      · rcases (isVar_head_toTokens_iff Dj).mp hval with ⟨X, rfl⟩
        exact (h (.var X) hDj X rfl).elim
  have hf2 : (∀ e, (∃ r D, ELXConcept.existsR r D ∈ β.rhs.subconcepts ∧ e = toTokens D) →
      (e.getD 0 .top).isVar = true ∨ isGroundTokens e = true) ↔
      (∀ r D, ELXConcept.existsR r D ∈ β.rhs.subconcepts → (∃ X, D = .var X) ∨ D.IsGround) := by
    constructor
    · intro h r D hsub
      have hres := h (toTokens D) ⟨r, D, hsub, rfl⟩
      exact hres.imp (isVar_head_toTokens_iff D).mp (isGroundTokens_toTokens D).mp
    · rintro h _ ⟨r, D, hsub, rfl⟩
      exact (h r D hsub).imp (isVar_head_toTokens_iff D).mpr (isGroundTokens_toTokens D).mpr
  rw [hrr, hnoVar, hf2, ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff, axiom_subPos_eq]
  have hsafe := isSafe_and_elxF2Rhs_iff β.rhs
  tauto

theorem isELXF2OntologyTokens_ontologyToTokens (K : List (ELXAxiom ℕ ℕ ℕ)) :
    isELXF2OntologyTokens (ontologyToTokens K) = true ↔ ∀ β ∈ K, β.IsELXF2 := by
  simp only [isELXF2OntologyTokens, List.all_eq_true, mem_ontologyToTokens_iff]
  constructor
  · intro h β hβ
    exact (isELXF2AxiomTokens_axiomToTokens β).mp (h (axiomToTokens β) ⟨β, hβ, rfl⟩)
  · rintro h _ ⟨β, hβ, rfl⟩
    exact (isELXF2AxiomTokens_axiomToTokens β).mpr (h β hβ)

@[fun_prop]
theorem computableInPolyTime_isNodupTokens :
    ComputableInPolyTime isNodupTokens encTokens encBool := by
  unfold isNodupTokens
  have hrange : ComputableInPolyTime (fun l : TokenConcept => List.range l.length)
      encTokens (encList encUnary) := by fun_prop
  refine ComputableInPolyTime.allWithInput hrange ?_
  have hdrop : ComputableInPolyTime (fun p : TokenConcept × ℕ => p.1.drop (p.2 + 1))
      (encPair encTokens encUnary) encTokens :=
    ComputableInPolyTime.listDropWithInput (by fun_prop)
      (ComputableInPolyTime.unary_add' (by fun_prop) (.const 1))
  have hget : ComputableInPolyTime (fun p : TokenConcept × ℕ => p.1.getD p.2 ConceptToken.top)
      (encPair encTokens encUnary) encToken :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) ConceptToken.top
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.contains hdrop hget)

@[fun_prop]
theorem computableInPolyTime_isLinearTokens :
    ComputableInPolyTime isLinearTokens encTokens encBool := by
  unfold isLinearTokens
  have hfilt : ComputableInPolyTime (fun ts : TokenConcept => ts.filter ConceptToken.isVar)
      encTokens encTokens :=
    ComputableInPolyTime.filterWithInput .id'
      (computableInPolyTime_isVar.comp (ComputableInPolyTime.snd encTokens encToken))
  exact computableInPolyTime_isNodupTokens.comp hfilt

@[fun_prop]
theorem computableInPolyTime_isELXF2AxiomTokens :
    ComputableInPolyTime isELXF2AxiomTokens encTokenAxiom encBool := by
  unfold isELXF2AxiomTokens
  have hrr : ComputableInPolyTime
      (fun a : TokenAxiom => a.2.all fun t => !t.isVar || a.1.contains t)
      encTokenAxiom encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hnotv : ComputableInPolyTime (fun p : TokenAxiom × ConceptToken => !p.2.isVar)
        (encPair encTokenAxiom encToken) encBool :=
      ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_isVar.comp (ComputableInPolyTime.snd _ _))
    have hmem : ComputableInPolyTime (fun p : TokenAxiom × ConceptToken => p.1.1.contains p.2)
        (encPair encTokenAxiom encToken) encBool := by fun_prop
    exact ComputableInPolyTime.bool_or.comp (hnotv.prod hmem)
  have hlin : ComputableInPolyTime (fun a : TokenAxiom => isLinearTokens a.1)
      encTokenAxiom encBool :=
    computableInPolyTime_isLinearTokens.comp (ComputableInPolyTime.fst _ _)
  have hnoVar : ComputableInPolyTime
      (fun a : TokenAxiom => (topConjuncts a.2).all fun u => !(u.getD 0 ConceptToken.top).isVar)
      encTokenAxiom encBool := by
    refine ComputableInPolyTime.allWithInput
      (computableInPolyTime_topConjuncts.comp (ComputableInPolyTime.snd _ _)) ?_
    have hget : ComputableInPolyTime
        (fun p : TokenAxiom × TokenConcept => p.2.getD 0 ConceptToken.top)
        (encPair encTokenAxiom encTokens) encToken :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (.const 0) ConceptToken.top
    exact ComputableInPolyTime.bool_not.comp (computableInPolyTime_isVar.comp hget)
  have hf2 : ComputableInPolyTime
      (fun a : TokenAxiom =>
        (existsFillersTokens a.2).all fun e =>
          (e.getD 0 ConceptToken.top).isVar || isGroundTokens e)
      encTokenAxiom encBool := by
    refine ComputableInPolyTime.allWithInput
      (computableInPolyTime_existsFillersTokens.comp (ComputableInPolyTime.snd _ _)) ?_
    have hget : ComputableInPolyTime
        (fun p : TokenAxiom × TokenConcept => p.2.getD 0 ConceptToken.top)
        (encPair encTokenAxiom encTokens) encToken :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (.const 0) ConceptToken.top
    have hv : ComputableInPolyTime
        (fun p : TokenAxiom × TokenConcept => (p.2.getD 0 ConceptToken.top).isVar)
        (encPair encTokenAxiom encTokens) encBool :=
      computableInPolyTime_isVar.comp hget
    have hg : ComputableInPolyTime
        (fun p : TokenAxiom × TokenConcept => isGroundTokens p.2)
        (encPair encTokenAxiom encTokens) encBool :=
      computableInPolyTime_isGroundTokens.comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_or.comp (hv.prod hg)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hrr.prod hlin)).prod hnoVar)).prod hf2)

@[fun_prop]
theorem computableInPolyTime_isELXF2OntologyTokens :
    ComputableInPolyTime isELXF2OntologyTokens encTokenOntology encBool := by
  unfold isELXF2OntologyTokens
  refine ComputableInPolyTime.allWithInput .id' ?_
  exact computableInPolyTime_isELXF2AxiomTokens.comp
    (ComputableInPolyTime.snd encTokenOntology encTokenAxiom)

/-! ### Token-Level Normalization, Finite Expansion, and Theorem 5 -/

/-- Token-level normalization of a single `ELX_F2` axiom to `V ≤ 1` axioms. -/
@[expose] def normalizeELXF2AxiomTokens (a : TokenAxiom) : List TokenAxiom :=
  (topConjuncts a.2).map fun dj =>
    (substOtherTopTokens (dj.getD 1 .top).getVar? a.1, dj)

/-- Token-level normalization of an `ELX_F2` ontology to `V ≤ 1` axioms. -/
@[expose] def normalizeELXF2OntologyTokens (K : TokenOntology) : TokenOntology :=
  K.flatMap normalizeELXF2AxiomTokens

/-- Finite expansion base `H^∞` for an `ELX_F2` query `(K, α)` computed directly on tokens
(Lemma 7). -/
@[expose] def elxF2BaseTokens (q : TokenQuery) : List TokenConcept :=
  q.2.1 :: (existsFillersTokens q.2.1 ++
    (q.1.flatMap fun ax => existsFillersTokens ax.2).filter isGroundTokens)

/-- Instantiate a normalized `V ≤ 1` axiom over the finite expansion base `H`. -/
@[expose] def instantiateNormAxiomTokens (H : List TokenConcept) (a : TokenAxiom) :
    List TokenAxiom :=
  if (a.2.getD 1 .top).isVar then
    H.map fun e =>
      (substVarTokens (a.2.getD 1 .top).varIdx e a.1,
        substVarTokens (a.2.getD 1 .top).varIdx e a.2)
  else [a]

/-- Polynomial-time reduction from an `ELX_F2` query `(K, α)` to its ground `EL` expansion
`(K'^∞, α)`. -/
@[expose] def elxF2ToELTokens (q : TokenQuery) : TokenQuery :=
  ((normalizeELXF2OntologyTokens q.1).flatMap (instantiateNormAxiomTokens (elxF2BaseTokens q)),
    q.2)

/-- Total executable decider for `ELXF2Entailment` on token queries. -/
@[expose] def elxF2DecideTokens (q : TokenQuery) : Bool :=
  isELXF2OntologyTokens q.1 && isGroundAxiomTokens q.2 && elEntailsTokens (elxF2ToELTokens q)

/-- Total executable decider for `ELXF2Entailment` on `(K, α)`. -/
@[expose] def elxF2Decide (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) : Bool :=
  elxF2DecideTokens (queryToTokens p)

/-- The decision problem for axiom entailment in `ELX_F2` under second-order semantics
(Theorem 5 of `arXiv:2308.08252`). -/
def ELXF2Entailment : Set (List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :=
  {p | (∀ β ∈ p.1, β.IsELXF2) ∧ p.2.IsGround ∧ SOEntails.{0, 0, 0, 0} {β | β ∈ p.1} p.2}

theorem mem_elxF2Entailment_iff {p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ} :
    p ∈ ELXF2Entailment ↔
      (∀ β ∈ p.1, β.IsELXF2) ∧ p.2.IsGround ∧ SOEntails.{0, 0, 0, 0} {β | β ∈ p.1} p.2 := by rfl

/-- The decision problem for axiom entailment in `ELX_F2` under `EL`-schema semantics. -/
def ELXF2SchemaEntailment : Set (List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :=
  {p | (∀ β ∈ p.1, β.IsELXF2) ∧ p.2.IsGround ∧ ELSchemaEntails.{0, 0, 0, 0} {β | β ∈ p.1} p.2}

private theorem getD_one_toTokens_of_isGround {C : ELXConcept ℕ ℕ ℕ} (hC : C.IsGround) :
    ((toTokens C).getD 1 .top).isVar = false ∧ ((toTokens C).getD 1 .top).getVar? = none := by
  have hall : ∀ t ∈ toTokens C, t.isVar = false :=
    (isGroundTokens_eq_true_iff _).mp ((isGroundTokens_toTokens C).mpr hC)
  by_cases hlen : 1 < (toTokens C).length
  · rw [getD_eq_getElem_of_lt _ _ hlen]
    have hv := hall _ (List.getElem_mem hlen)
    cases ht : (toTokens C)[1] with
    | var X =>
      rw [ht] at hv
      simp at hv
    | top | atom _ | and | existsR _ => simp
  · rw [getD_eq_default_of_le _ _ (Nat.le_of_not_lt hlen)]
    simp

private theorem conjunctList_cases_of_isELXF2 {β : ELXAxiom ℕ ℕ ℕ} (hβ : β.IsELXF2)
    {Dj : ELXConcept ℕ ℕ ℕ} (hDj : Dj ∈ β.rhs.conjunctList) :
    Dj.IsGround ∨ ∃ r X, Dj = .existsR r (.var X) := by
  have ⟨hβ1, hβ2⟩ := ELXAxiom.isELXF2_iff.mp hβ
  have ⟨_, _, hsafe⟩ := ELXAxiom.isELXF1_iff.mp hβ1
  exact conjunctList_cases_of_elxF2Rhs hsafe
    (fun r E hE => hβ2 r E (by rw [axiom_subPos_eq]; exact hE)) hDj

private theorem normalizeELXF2AxiomTokens_eq {β : ELXAxiom ℕ ℕ ℕ} (hβ : β.IsELXF2) :
    normalizeELXF2AxiomTokens (axiomToTokens β) =
      ontologyToTokens (normalizeELXF2Axiom β) := by
  simp only [normalizeELXF2AxiomTokens, axiomToTokens_fst, axiomToTokens_snd,
    topConjuncts_toTokens, normalizeELXF2Axiom, ontologyToTokens_map, List.map_map]
  apply List.map_congr_left
  intro Dj hDj
  simp only [Function.comp_def]
  rcases conjunctList_cases_of_isELXF2 hβ hDj with hDg | ⟨r, X, rfl⟩
  · rw [normalizeOneConjunct_of_isGround β.lhs hDg, (getD_one_toTokens_of_isGround hDg).2,
      substOtherTopTokens_toTokens]
    rfl
  · rw [normalizeOneConjunct_existsVar]
    simp only [toTokens_existsR, toTokens_var, List.getD_cons_succ, List.getD_cons_zero,
      ConceptToken.getVar?_var, substOtherTopTokens_toTokens, axiomToTokens_eq_pair,
      substOtherTop]

private theorem normalizeELXF2OntologyTokens_eq {K : List (ELXAxiom ℕ ℕ ℕ)}
    (hK : ∀ β ∈ K, β.IsELXF2) :
    normalizeELXF2OntologyTokens (ontologyToTokens K) =
      ontologyToTokens (normalizeELXF2Ontology K) := by
  simp only [normalizeELXF2OntologyTokens, normalizeELXF2Ontology, flatMap_ontologyToTokens,
    ontologyToTokens_flatMap]
  apply List.flatMap_congr
  intro β hβ
  exact normalizeELXF2AxiomTokens_eq (hK β hβ)

private theorem mem_elxF2BaseTokens_iff {K : List (ELXAxiom ℕ ℕ ℕ)} (hK : ∀ β ∈ K, β.IsELXF2)
    (α : ELXAxiom ℕ ℕ ℕ) (u : TokenConcept) :
    u ∈ elxF2BaseTokens (queryToTokens (K, α)) ↔
      ∃ D ∈ expansionBase {β | β ∈ K} α, u = toTokens D := by
  rw [expansionBase_eq_of_isELXF2 (ELXOntology.isELXF2_iff.mpr hK) α]
  simp only [elxF2BaseTokens, queryToTokens_fst, queryToTokens_snd, axiomToTokens_fst,
    List.mem_cons, List.mem_append, List.mem_filter, List.mem_flatMap, mem_ontologyToTokens_iff,
    Set.mem_union, mem_expansionBaseZero_iff, Set.mem_ofPred_eq, ELXOntology.mem_subPos_iff]
  constructor
  · rintro (rfl | h1 | ⟨⟨ax, ⟨β, hβ, rfl⟩, h2⟩, hDg⟩)
    · exact ⟨α.lhs, Or.inl (Or.inl rfl), rfl⟩
    · rcases (mem_existsFillersTokens_iff α.lhs u).mp h1 with ⟨r, D, hsub, rfl⟩
      exact ⟨D, Or.inl (Or.inr ⟨r, hsub⟩), rfl⟩
    · rcases (mem_existsFillersTokens_iff β.rhs u).mp h2 with ⟨r, D, hsub, rfl⟩
      refine ⟨D, Or.inr ⟨⟨r, β, hβ, ?_⟩, (isGroundTokens_toTokens D).mp hDg⟩, rfl⟩
      rw [axiom_subPos_eq]
      exact hsub
  · rintro ⟨D, (rfl | ⟨r, hsub⟩) | ⟨⟨r, β, hβ, hsub⟩, hDg⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((mem_existsFillersTokens_iff α.lhs _).mpr ⟨r, D, hsub, rfl⟩))
    · rw [axiom_subPos_eq] at hsub
      exact Or.inr (Or.inr ⟨⟨axiomToTokens β, ⟨β, hβ, rfl⟩,
        (mem_existsFillersTokens_iff β.rhs _).mpr ⟨r, D, hsub, rfl⟩⟩,
        (isGroundTokens_toTokens D).mpr hDg⟩)

/-- Every token list in `elxF2BaseTokens (queryToTokens (K, α))` decodes to a concept in
`expansionBase K α`. -/
private noncomputable def elxF2BaseConcepts (K : List (ELXAxiom ℕ ℕ ℕ)) (α : ELXAxiom ℕ ℕ ℕ) :
    List (ELXConcept ℕ ℕ ℕ) := by
  classical
  exact (elxF2BaseTokens (queryToTokens (K, α))).attach.map fun ⟨u, _⟩ =>
    if h : ∃ D : ELXConcept ℕ ℕ ℕ, toTokens D = u then Classical.choose h else .top

private theorem map_toTokens_elxF2BaseConcepts {K : List (ELXAxiom ℕ ℕ ℕ)}
    (hK : ∀ β ∈ K, β.IsELXF2) (α : ELXAxiom ℕ ℕ ℕ) :
    (elxF2BaseConcepts K α).map toTokens = elxF2BaseTokens (queryToTokens (K, α)) := by
  classical
  unfold elxF2BaseConcepts
  rw [List.map_map]
  conv_rhs =>
    rw [← List.map_id (elxF2BaseTokens (queryToTokens (K, α))), ← List.attach_map_val]
  apply List.map_congr_left
  rintro ⟨u, hu⟩ _
  simp only [Function.comp_def]
  rcases (mem_elxF2BaseTokens_iff hK α u).mp hu with ⟨D, -, rfl⟩
  have hex : ∃ D' : ELXConcept ℕ ℕ ℕ, toTokens D' = toTokens D := ⟨D, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem mem_elxF2BaseConcepts_iff {K : List (ELXAxiom ℕ ℕ ℕ)}
    (hK : ∀ β ∈ K, β.IsELXF2) (α : ELXAxiom ℕ ℕ ℕ) (D : ELXConcept ℕ ℕ ℕ) :
    D ∈ elxF2BaseConcepts K α ↔ D ∈ expansionBase {β | β ∈ K} α := by
  have hmap := map_toTokens_elxF2BaseConcepts hK α
  constructor
  · intro hD
    have hu : toTokens D ∈ elxF2BaseTokens (queryToTokens (K, α)) := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨D, hD, rfl⟩
    rcases (mem_elxF2BaseTokens_iff hK α (toTokens D)).mp hu with ⟨D', hD', hEq⟩
    exact (toTokens_injective hEq) ▸ hD'
  · intro hD
    have hu : toTokens D ∈ (elxF2BaseConcepts K α).map toTokens := by
      rw [hmap]
      exact (mem_elxF2BaseTokens_iff hK α (toTokens D)).mpr ⟨D, hD, rfl⟩
    rcases List.mem_map.mp hu with ⟨D', hD', hEq⟩
    exact (toTokens_injective hEq) ▸ hD'

/-- Concept-level instantiation of a normalized `V ≤ 1` axiom over a finite list `H_list`. -/
private def instantiateNormAxiom (H_list : List (ELXConcept ℕ ℕ ℕ)) (γ : ELXAxiom ℕ ℕ ℕ) :
    List (ELXAxiom ℕ ℕ ℕ) :=
  match γ.rhs with
  | .existsR _ (.var X) =>
    H_list.map fun E => γ.subst fun Y => if Y = X then E else .var Y
  | _ => [γ]

private theorem instantiateNormAxiom_of_isGround (H_list : List (ELXConcept ℕ ℕ ℕ))
    {γ : ELXAxiom ℕ ℕ ℕ} (hDg : γ.rhs.IsGround) :
    instantiateNormAxiom H_list γ = [γ] := by
  unfold instantiateNormAxiom
  cases h : γ.rhs with
  | top | atom _ | var _ | and _ _ => rfl
  | existsR r E =>
    rw [h] at hDg
    cases E with
    | top | atom _ | and _ _ | existsR _ _ => rfl
    | var X =>
      exact (ELXConcept.not_isGround_var X ((ELXConcept.isGround_existsR_iff r _).mp hDg)).elim

private theorem instantiateNormAxiomTokens_eq {H_list : List (ELXConcept ℕ ℕ ℕ)}
    {β γ : ELXAxiom ℕ ℕ ℕ} (hβ : β.IsELXF2) (hγ : γ ∈ normalizeELXF2Axiom β) :
    instantiateNormAxiomTokens (H_list.map toTokens) (axiomToTokens γ) =
      ontologyToTokens (instantiateNormAxiom H_list γ) := by
  simp only [normalizeELXF2Axiom, List.mem_map] at hγ
  rcases hγ with ⟨Dj, hDj, rfl⟩
  rcases conjunctList_cases_of_isELXF2 hβ hDj with hDg | ⟨r, X, rfl⟩
  · rw [normalizeOneConjunct_of_isGround β.lhs hDg,
      instantiateNormAxiom_of_isGround H_list hDg]
    simp only [instantiateNormAxiomTokens, axiomToTokens_snd,
      (getD_one_toTokens_of_isGround hDg).1, Bool.false_eq_true, ↓reduceIte,
      ontologyToTokens_cons, ontologyToTokens_nil]
  · rw [normalizeOneConjunct_existsVar]
    simp only [instantiateNormAxiomTokens, instantiateNormAxiom, axiomToTokens_fst,
      axiomToTokens_snd, ontologyToTokens_map, toTokens_existsR, toTokens_var,
      List.getD_cons_succ, List.getD_cons_zero, ConceptToken.isVar_var, ConceptToken.varIdx,
      ↓reduceIte, List.map_map]
    apply List.map_congr_left
    intro E _
    simp only [Function.comp_def, axiomToTokens_eq_pair, ELXAxiom.subst_lhs, ELXAxiom.subst_rhs,
      substVarTokens_toTokens]
    congr 1
    exact substVarTokens_toTokens X E (.existsR r (.var X))

private theorem mem_instantiateNormAxiom_iff {H_list : List (ELXConcept ℕ ℕ ℕ)}
    {H : Set (ELXConcept ℕ ℕ ℕ)} (hH : ∀ E, E ∈ H_list ↔ E ∈ H)
    {β γ δ : ELXAxiom ℕ ℕ ℕ} (hβ : β.IsELXF2) (hγ : γ ∈ normalizeELXF2Axiom β) :
    δ ∈ instantiateNormAxiom H_list γ ↔ δ ∈ γ.instances H := by
  simp only [normalizeELXF2Axiom, List.mem_map] at hγ
  rcases hγ with ⟨Dj, hDj, rfl⟩
  rcases conjunctList_cases_of_isELXF2 hβ hDj with hDg | ⟨r, X, rfl⟩
  · rw [normalizeOneConjunct_of_isGround β.lhs hDg,
      instantiateNormAxiom_of_isGround H_list hDg]
    have hγg : (⟨substOtherTop none β.lhs, Dj⟩ : ELXAxiom ℕ ℕ ℕ).IsGround := by
      rw [ELXAxiom.isGround_iff]
      refine ⟨?_, hDg⟩
      rw [ELXConcept.isGround_iff_forall_not_mem_vars]
      intro Y hY
      have hnone := ((Set.ext_iff.mp (vars_substOtherTop none β.lhs) Y).mp hY).2
      exact nomatch hnone
    rw [List.mem_singleton, ELXAxiom.instances_of_isGround H hγg, Set.mem_singleton_iff]
  · rw [normalizeOneConjunct_existsVar]
    simp only [instantiateNormAxiom, List.mem_map, ELXAxiom.mem_instances]
    constructor
    · rintro ⟨E, hE, rfl⟩
      refine ⟨fun Y => if Y = X then E else .var Y, ?_, rfl⟩
      intro Y hY
      have hYX : Y = X := by
        simp only [ELXAxiom.vars_mk, Set.mem_union, vars_substOtherTop, Set.mem_ofPred_eq,
          ELXConcept.vars_existsR, ELXConcept.vars_var, Set.mem_singleton_iff] at hY
        rcases hY with ⟨-, hEq⟩ | hEq
        · exact Option.some.inj hEq
        · exact hEq
      subst hYX
      simpa only [↓reduceIte] using (hH E).mp hE
    · rintro ⟨θ, hθ, rfl⟩
      have hXmem : X ∈ (ELXAxiom.mk (substOtherTop (some X) β.lhs)
          (ELXConcept.existsR r (.var X))).vars := by
        rw [ELXAxiom.vars_mk, ELXConcept.vars_existsR, ELXConcept.vars_var]
        exact Or.inr (Set.mem_singleton X)
      refine ⟨θ X, (hH (θ X)).mpr (hθ X hXmem), ?_⟩
      apply ELXAxiom.subst_congr
      intro Y hY
      have hYX : Y = X := by
        simp only [ELXAxiom.vars_mk, Set.mem_union, vars_substOtherTop, Set.mem_ofPred_eq,
          ELXConcept.vars_existsR, ELXConcept.vars_var, Set.mem_singleton_iff] at hY
        rcases hY with ⟨-, hEq⟩ | hEq
        · exact Option.some.inj hEq
        · exact hEq
      subst hYX
      simp

/-- Concept-level finite expansion list corresponding to `elxF2ToELTokens`. -/
private noncomputable def elxF2ExpandedOntology (K : List (ELXAxiom ℕ ℕ ℕ)) (α : ELXAxiom ℕ ℕ ℕ) :
    List (ELXAxiom ℕ ℕ ℕ) :=
  (normalizeELXF2Ontology K).flatMap (instantiateNormAxiom (elxF2BaseConcepts K α))

private theorem elxF2ToELTokens_queryToTokens {K : List (ELXAxiom ℕ ℕ ℕ)}
    (hK : ∀ β ∈ K, β.IsELXF2) (α : ELXAxiom ℕ ℕ ℕ) :
    elxF2ToELTokens (queryToTokens (K, α)) =
      queryToTokens (elxF2ExpandedOntology K α, α) := by
  simp only [elxF2ToELTokens, queryToTokens_eq_pair, elxF2ExpandedOntology]
  congr 1
  change (normalizeELXF2OntologyTokens (ontologyToTokens K)).flatMap
      (instantiateNormAxiomTokens (elxF2BaseTokens (queryToTokens (K, α)))) = _
  rw [normalizeELXF2OntologyTokens_eq hK, ← map_toTokens_elxF2BaseConcepts hK α,
    flatMap_ontologyToTokens, ontologyToTokens_flatMap]
  apply List.flatMap_congr
  intro γ hγ
  simp only [normalizeELXF2Ontology, List.mem_flatMap] at hγ
  rcases hγ with ⟨β, hβ, hγβ⟩
  exact instantiateNormAxiomTokens_eq (hK β hβ) hγβ

private theorem setOf_elxF2ExpandedOntology_eq {K : List (ELXAxiom ℕ ℕ ℕ)}
    (hK : ∀ β ∈ K, β.IsELXF2) (α : ELXAxiom ℕ ℕ ℕ) :
    {δ | δ ∈ elxF2ExpandedOntology K α} =
      expansion {γ | γ ∈ normalizeELXF2Ontology K} α := by
  ext δ
  rw [expansion_eq_instances]
  simp only [Set.mem_ofPred_eq, elxF2ExpandedOntology, List.mem_flatMap,
    ELXOntology.mem_instances, expansionBase_normalizeELXF2Ontology hK α]
  constructor
  · rintro ⟨γ, hγ, hδ⟩
    simp only [normalizeELXF2Ontology, List.mem_flatMap] at hγ
    rcases hγ with ⟨β, hβ, hγβ⟩
    exact ⟨γ, List.mem_flatMap.mpr ⟨β, hβ, hγβ⟩,
      (mem_instantiateNormAxiom_iff (mem_elxF2BaseConcepts_iff hK α) (hK β hβ) hγβ).mp hδ⟩
  · rintro ⟨γ, hγ, hδ⟩
    simp only [normalizeELXF2Ontology, List.mem_flatMap] at hγ
    rcases hγ with ⟨β, hβ, hγβ⟩
    exact ⟨γ, List.mem_flatMap.mpr ⟨β, hβ, hγβ⟩,
      (mem_instantiateNormAxiom_iff (mem_elxF2BaseConcepts_iff hK α) (hK β hβ) hγβ).mpr hδ⟩

/-- Exact soundness and completeness of the total `ELX_F2` decider `elxF2Decide`. -/
theorem elxF2Decide_eq_true_iff (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :
    elxF2Decide p = true ↔ p ∈ ELXF2Entailment := by
  rcases p with ⟨K, α⟩
  simp only [elxF2Decide, elxF2DecideTokens, queryToTokens_fst, queryToTokens_snd,
    Bool.and_eq_true, isELXF2OntologyTokens_ontologyToTokens, isGroundAxiomTokens_axiomToTokens,
    ELXF2Entailment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hK, hα⟩, hent⟩
    refine ⟨hK, hα, ?_⟩
    rw [elxF2ToELTokens_queryToTokens hK α] at hent
    have hG_ground : ∀ δ ∈ elxF2ExpandedOntology K α, δ.IsGround := by
      intro δ hδ
      have hmem : δ ∈ expansion {γ | γ ∈ normalizeELXF2Ontology K} α := by
        rw [← setOf_elxF2ExpandedOntology_eq hK α]
        exact hδ
      rw [expansion_eq_instances] at hmem
      exact ELXOntology.isGround_iff.mp
        (ELXOntology.isGround_instances (fun C hC => isGround_of_mem_expansionBase hα hC) _) δ hmem
    have hgent := (elEntailsTokens_queryToTokens_iff hG_ground hα).mp hent
    rw [setOf_elxF2ExpandedOntology_eq hK α] at hgent
    rw [← soEntails_normalizeELXF2Ontology_iff hK α]
    exact (soEntails_iff_groundEntails_expansion
      (isELXF2_normalizeELXF2Ontology hK).isELXF1 hα).mpr hgent
  · rintro ⟨hK, hα, hent⟩
    refine ⟨⟨hK, hα⟩, ?_⟩
    rw [elxF2ToELTokens_queryToTokens hK α]
    have hG_ground : ∀ δ ∈ elxF2ExpandedOntology K α, δ.IsGround := by
      intro δ hδ
      have hmem : δ ∈ expansion {γ | γ ∈ normalizeELXF2Ontology K} α := by
        rw [← setOf_elxF2ExpandedOntology_eq hK α]
        exact hδ
      rw [expansion_eq_instances] at hmem
      exact ELXOntology.isGround_iff.mp
        (ELXOntology.isGround_instances (fun C hC => isGround_of_mem_expansionBase hα hC) _) δ hmem
    rw [elEntailsTokens_queryToTokens_iff hG_ground hα, setOf_elxF2ExpandedOntology_eq hK α]
    rw [← soEntails_normalizeELXF2Ontology_iff hK α] at hent
    exact (soEntails_iff_groundEntails_expansion
      (isELXF2_normalizeELXF2Ontology hK).isELXF1 hα).mp hent

/-! ### Polynomial-Time Certificates and Theorem 5 (`thm:polynomial`) -/

@[fun_prop]
theorem computableInPolyTime_normalizeELXF2AxiomTokens :
    ComputableInPolyTime normalizeELXF2AxiomTokens encTokenAxiom encTokenOntology := by
  unfold normalizeELXF2AxiomTokens
  refine ComputableInPolyTime.mapWithInput
    (computableInPolyTime_topConjuncts.comp (ComputableInPolyTime.snd _ _)) ?_
  have hget : ComputableInPolyTime
      (fun p : TokenAxiom × TokenConcept => p.2.getD 1 ConceptToken.top)
      (encPair encTokenAxiom encTokens) encToken :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (.const 1) ConceptToken.top
  have hkeep : ComputableInPolyTime
      (fun p : TokenAxiom × TokenConcept => (p.2.getD 1 ConceptToken.top).getVar?)
      (encPair encTokenAxiom encTokens) (encOption encNat) :=
    computableInPolyTime_getVar?.comp hget
  have hp11 : ComputableInPolyTime
      (fun p : TokenAxiom × TokenConcept => p.1.1)
      (encPair encTokenAxiom encTokens) encTokens :=
    (ComputableInPolyTime.fst encTokens encTokens).comp
      (ComputableInPolyTime.fst encTokenAxiom encTokens)
  have hlhs : ComputableInPolyTime
      (fun p : TokenAxiom × TokenConcept =>
        substOtherTopTokens (p.2.getD 1 ConceptToken.top).getVar? p.1.1)
      (encPair encTokenAxiom encTokens) encTokens :=
    computableInPolyTime_substOtherTopTokens.comp (hkeep.prod hp11)
  exact hlhs.prod (ComputableInPolyTime.snd encTokenAxiom encTokens)

@[fun_prop]
theorem computableInPolyTime_normalizeELXF2OntologyTokens :
    ComputableInPolyTime normalizeELXF2OntologyTokens encTokenOntology encTokenOntology := by
  unfold normalizeELXF2OntologyTokens
  refine ComputableInPolyTime.flatMapWithInput .id' ?_
  exact computableInPolyTime_normalizeELXF2AxiomTokens.comp
    (ComputableInPolyTime.snd encTokenOntology encTokenAxiom)

@[fun_prop]
theorem computableInPolyTime_elxF2BaseTokens :
    ComputableInPolyTime elxF2BaseTokens encTokenQuery (encList encTokens) := by
  unfold elxF2BaseTokens
  have h1 : ComputableInPolyTime (fun q : TokenQuery => existsFillersTokens q.2.1)
      encTokenQuery (encList encTokens) := by fun_prop
  have hflat : ComputableInPolyTime
      (fun q : TokenQuery => q.1.flatMap fun ax => existsFillersTokens ax.2)
      encTokenQuery (encList encTokens) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    exact computableInPolyTime_existsFillersTokens.comp
      ((ComputableInPolyTime.snd encTokens encTokens).comp
        (ComputableInPolyTime.snd encTokenQuery encTokenAxiom))
  have hfilt : ComputableInPolyTime
      (fun q : TokenQuery =>
        (q.1.flatMap fun ax => existsFillersTokens ax.2).filter isGroundTokens)
      encTokenQuery (encList encTokens) :=
    ComputableInPolyTime.filterWithInput hflat
      (computableInPolyTime_isGroundTokens.comp (ComputableInPolyTime.snd _ _))
  have happ : ComputableInPolyTime
      (fun q : TokenQuery =>
        existsFillersTokens q.2.1 ++
          (q.1.flatMap fun ax => existsFillersTokens ax.2).filter isGroundTokens)
      encTokenQuery (encList encTokens) :=
    (ComputableInPolyTime.listAppend encTokens).comp (h1.prod hfilt)
  have hq21 : ComputableInPolyTime (fun q : TokenQuery => q.2.1) encTokenQuery encTokens :=
    (ComputableInPolyTime.fst encTokens encTokens).comp
      (ComputableInPolyTime.snd encTokenOntology encTokenAxiom)
  exact (ComputableInPolyTime.cons encTokens).comp (hq21.prod happ)

private theorem computableInPolyTime_instSubstLeft :
    ComputableInPolyTime
      (fun q : ((List TokenConcept × TokenAxiom) × TokenConcept) =>
        substVarTokens (q.1.2.2.getD 1 ConceptToken.top).varIdx q.2 q.1.2.1)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokens := by
  have hp2 : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept => q.1.2)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokenAxiom :=
    (ComputableInPolyTime.snd (encList encTokens) encTokenAxiom).comp
      (ComputableInPolyTime.fst (encPair (encList encTokens) encTokenAxiom) encTokens)
  have htok : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept =>
        q.1.2.2.getD 1 ConceptToken.top)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encToken :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd encTokens encTokens).comp hp2) (.const 1) ConceptToken.top
  have hidx : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept =>
        (q.1.2.2.getD 1 ConceptToken.top).varIdx)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encNat :=
    computableInPolyTime_varIdx.comp htok
  have hq2 : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept => q.2)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokens :=
    ComputableInPolyTime.snd (encPair (encList encTokens) encTokenAxiom) encTokens
  have hlhs : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept => q.1.2.1)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokens :=
    (ComputableInPolyTime.fst encTokens encTokens).comp hp2
  exact computableInPolyTime_substVarTokens.comp ((hidx.prod hq2).prod hlhs)

private theorem computableInPolyTime_instSubstRight :
    ComputableInPolyTime
      (fun q : ((List TokenConcept × TokenAxiom) × TokenConcept) =>
        substVarTokens (q.1.2.2.getD 1 ConceptToken.top).varIdx q.2 q.1.2.2)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokens := by
  have hp2 : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept => q.1.2)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokenAxiom :=
    (ComputableInPolyTime.snd (encList encTokens) encTokenAxiom).comp
      (ComputableInPolyTime.fst (encPair (encList encTokens) encTokenAxiom) encTokens)
  have hrhs : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept => q.1.2.2)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokens :=
    (ComputableInPolyTime.snd encTokens encTokens).comp hp2
  have htok : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept =>
        q.1.2.2.getD 1 ConceptToken.top)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encToken :=
    ComputableInPolyTime.listGetDWithInput hrhs (.const 1) ConceptToken.top
  have hidx : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept =>
        (q.1.2.2.getD 1 ConceptToken.top).varIdx)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encNat :=
    computableInPolyTime_varIdx.comp htok
  have hq2 : ComputableInPolyTime
      (fun q : (List TokenConcept × TokenAxiom) × TokenConcept => q.2)
      (encPair (encPair (encList encTokens) encTokenAxiom) encTokens) encTokens :=
    ComputableInPolyTime.snd (encPair (encList encTokens) encTokenAxiom) encTokens
  exact computableInPolyTime_substVarTokens.comp ((hidx.prod hq2).prod hrhs)

private theorem computableInPolyTime_instThen :
    ComputableInPolyTime
      (fun p : List TokenConcept × TokenAxiom =>
        p.1.map fun e =>
          (substVarTokens (p.2.2.getD 1 ConceptToken.top).varIdx e p.2.1,
            substVarTokens (p.2.2.getD 1 ConceptToken.top).varIdx e p.2.2))
      (encPair (encList encTokens) encTokenAxiom) encTokenOntology :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.fst (encList encTokens) encTokenAxiom)
    (computableInPolyTime_instSubstLeft.prod computableInPolyTime_instSubstRight)

private theorem computableInPolyTime_instCond :
    ComputableInPolyTime
      (fun p : List TokenConcept × TokenAxiom => (p.2.2.getD 1 ConceptToken.top).isVar)
      (encPair (encList encTokens) encTokenAxiom) encBool :=
  computableInPolyTime_isVar.comp
    (ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd encTokens encTokens).comp
        (ComputableInPolyTime.snd (encList encTokens) encTokenAxiom))
      (.const 1) ConceptToken.top)

private theorem computableInPolyTime_instElse :
    ComputableInPolyTime
      (fun p : List TokenConcept × TokenAxiom => [p.2])
      (encPair (encList encTokens) encTokenAxiom) encTokenOntology :=
  ComputableInPolyTime.cons'
    (ComputableInPolyTime.snd (encList encTokens) encTokenAxiom)
    (ComputableInPolyTime.const (encOut := encTokenOntology) ([] : TokenOntology))

theorem computableInPolyTime_instantiateNormAxiomTokens :
    ComputableInPolyTime
      (fun p : List TokenConcept × TokenAxiom => instantiateNormAxiomTokens p.1 p.2)
      (encPair (encList encTokens) encTokenAxiom) encTokenOntology :=
  ComputableInPolyTime.ite computableInPolyTime_instCond
    computableInPolyTime_instThen computableInPolyTime_instElse

@[fun_prop]
theorem computableInPolyTime_elxF2ToELTokens :
    ComputableInPolyTime elxF2ToELTokens encTokenQuery encTokenQuery := by
  unfold elxF2ToELTokens
  have hK' : ComputableInPolyTime (fun q : TokenQuery => normalizeELXF2OntologyTokens q.1)
      encTokenQuery encTokenOntology :=
    computableInPolyTime_normalizeELXF2OntologyTokens.comp (ComputableInPolyTime.fst _ _)
  have hexp : ComputableInPolyTime
      (fun q : TokenQuery =>
        (normalizeELXF2OntologyTokens q.1).flatMap
          (instantiateNormAxiomTokens (elxF2BaseTokens q)))
      encTokenQuery encTokenOntology := by
    refine ComputableInPolyTime.flatMapWithInput hK' ?_
    exact computableInPolyTime_instantiateNormAxiomTokens.comp
      ((computableInPolyTime_elxF2BaseTokens.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  exact hexp.prod (ComputableInPolyTime.snd _ _)

@[fun_prop]
theorem computableInPolyTime_elxF2DecideTokens :
    ComputableInPolyTime elxF2DecideTokens encTokenQuery encBool := by
  unfold elxF2DecideTokens
  have h1 : ComputableInPolyTime (fun q : TokenQuery => isELXF2OntologyTokens q.1)
      encTokenQuery encBool :=
    computableInPolyTime_isELXF2OntologyTokens.comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun q : TokenQuery => isGroundAxiomTokens q.2)
      encTokenQuery encBool :=
    computableInPolyTime_isGroundAxiomTokens.comp (ComputableInPolyTime.snd _ _)
  have h3 : ComputableInPolyTime (fun q : TokenQuery => elEntailsTokens (elxF2ToELTokens q))
      encTokenQuery encBool :=
    computableInPolyTime_elEntailsTokens.comp computableInPolyTime_elxF2ToELTokens
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

@[fun_prop]
theorem computableInPolyTime_elxF2Decide :
    ComputableInPolyTime elxF2Decide encELXQuery encBool :=
  computableInPolyTime_elxF2DecideTokens.comp computableInPolyTime_queryToTokens

/-- **Theorem 5 (`thm:polynomial`, `main.tex:977-981`)**:
Axiom entailment `K ⊨² α` for a finite `ELX_F2` ontology `K` and a ground `EL` axiom `α`
is decidable in polynomial time (`P`). -/
theorem elxF2Entailment_mem_P : ELXF2Entailment ∈ Cslib.Complexity.P encELXQuery :=
  ⟨elxF2Decide, computableInPolyTime_elxF2Decide, fun p => (elxF2Decide_eq_true_iff p).symm⟩

/-- Promise form of Theorem 5: there exists a polynomial-time Boolean decider `f` such that for
every finite `ELX_F2` ontology `K` and ground `EL` axiom `α`, `f (K, α) = true ↔ K ⊨² α`. -/
theorem exists_polyTime_decider_elxF2 :
    ∃ f : (List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) → Bool,
      ComputableInPolyTime f encELXQuery encBool ∧
      ∀ (K : List (ELXAxiom ℕ ℕ ℕ)) (α : ELXAxiom ℕ ℕ ℕ),
        (∀ β ∈ K, β.IsELXF2) → α.IsGround →
          (f (K, α) = true ↔ SOEntails.{0, 0, 0, 0} {β | β ∈ K} α) := by
  refine ⟨elxF2Decide, computableInPolyTime_elxF2Decide, fun K α hK hα => ?_⟩
  rw [elxF2Decide_eq_true_iff]
  simp only [ELXF2Entailment, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨hK, hα, h⟩⟩

/-- **Theorem 5 under `EL`-schema semantics** (`main.tex:950, 977-981`):
By Theorem 3 (`thm:SemanticsCoincide`), `EL`-schema entailment for `ELX_F2` ontologies and ground
`EL` axioms coincides with second-order entailment and is also in `P`. -/
theorem elxF2SchemaEntailment_mem_P : ELXF2SchemaEntailment ∈ Cslib.Complexity.P encELXQuery := by
  refine ⟨elxF2Decide, computableInPolyTime_elxF2Decide, fun p => ?_⟩
  rw [elxF2Decide_eq_true_iff]
  rcases p with ⟨K, α⟩
  simp only [ELXF2Entailment, ELXF2SchemaEntailment, Set.mem_ofPred_eq]
  refine and_congr_right fun hK => and_congr_right fun hα => ?_
  exact (soEntails_iff_elSchemaEntails.{0, 0, 0, 0}
    (ELXOntology.isELXF2_iff.mpr hK).isELXF1 hα).symm

/-- Explicit polynomial upper bound on the finite expansion base `elxF2BaseTokens q`
(`main.tex:986`): its length is at most `1 + |α.lhs| + ∑_{(C, D) ∈ K} |D|`. -/
theorem length_elxF2BaseTokens_le (q : TokenQuery) :
    (elxF2BaseTokens q).length ≤
      1 + q.2.1.length + (q.1.map fun ax => ax.2.length).sum := by
  have hfil : ∀ ts : TokenConcept, (existsFillersTokens ts).length ≤ ts.length := fun ts => by
    unfold existsFillersTokens
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [length_subTokens])
  have hflat : ((q.1.flatMap fun ax => existsFillersTokens ax.2).filter isGroundTokens).length ≤
      (q.1.map fun ax => ax.2.length).sum := by
    calc ((q.1.flatMap fun ax => existsFillersTokens ax.2).filter isGroundTokens).length
        ≤ (q.1.flatMap fun ax => existsFillersTokens ax.2).length := List.length_filter_le _ _
      _ = (q.1.map fun ax => (existsFillersTokens ax.2).length).sum := by
          rw [List.length_flatMap]
      _ ≤ (q.1.map fun ax => ax.2.length).sum := by
          induction q.1 with
          | nil => simp
          | cons ax rest ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hfil ax.2) ih
  simp only [elxF2BaseTokens, List.length_cons, List.length_append]
  have h1 := hfil q.2.1
  omega

/-- Explicit quadratic upper bound on the number of axioms in the ground expansion
`elxF2ToELTokens q` (`main.tex:989`). -/
theorem length_elxF2ToELTokens_le (q : TokenQuery) :
    (elxF2ToELTokens q).1.length ≤
      (normalizeELXF2OntologyTokens q.1).length * (elxF2BaseTokens q).length := by
  have hHpos : 1 ≤ (elxF2BaseTokens q).length := by simp [elxF2BaseTokens]
  have hinst : ∀ a : TokenAxiom,
      (instantiateNormAxiomTokens (elxF2BaseTokens q) a).length ≤ (elxF2BaseTokens q).length := by
    intro a
    unfold instantiateNormAxiomTokens
    split_ifs
    · simp
    · simpa using hHpos
  simp only [elxF2ToELTokens, List.length_flatMap]
  induction (normalizeELXF2OntologyTokens q.1) with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hinst a
    omega

end Papers.arxiv_2308_08252
