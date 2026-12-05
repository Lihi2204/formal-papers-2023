module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander and Arthur Paul
   Pedersen, "Strengthening Consistency Results in Modal Logic", arXiv:2307.05053 (v1),
   https://arxiv.org/abs/2307.05053v1 (EPTCS 379, 2023, pp. 4-15, DOI: 10.4204/EPTCS.379.4).
   Original paper copyright (c) 2023 S.A. Alexander & A.P. Pedersen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_05053.BaseLogic

/-!
# Generic and Closed Generic Theories in Base Epistemic Logic

Formalization of agent models, generic and closed generic theories, basic closure properties under
unions and schemas $\mathbf{V}$, $\mathbf{K}$, and $\mathbf{KK}$, closure under knowledge and
semantic entailment, and the normal Kripke closure theorem over an arbitrary type of propositional
atoms `α : Type u`, formalized under standard Lean axioms.

## Main declarations

- `EpistemicModel.agentModel`, `EpistemicModel.satisfies_agentModel_atom`,
  `EpistemicModel.satisfies_agentModel_know`.
- `EpistemicFormula.IsGeneric`, `EpistemicFormula.IsGeneric.isConsistent`,
  `EpistemicFormula.IsClosedGeneric`, `EpistemicFormula.IsClosedGeneric.isConsistent`.
- `EpistemicFormula.isGeneric_sUnion`, `EpistemicFormula.isGeneric_iUnion`,
  `EpistemicFormula.IsGeneric.union`, `EpistemicFormula.isClosedGeneric_sUnion`,
  `EpistemicFormula.isClosedGeneric_iUnion`, `EpistemicFormula.IsClosedGeneric.union`,
  `EpistemicFormula.IsGeneric.isClosedGeneric`, `EpistemicFormula.isGeneric_schemaV`,
  `EpistemicFormula.isGeneric_schemaK`, `EpistemicFormula.isGeneric_schemaV_union_schemaK`.
- `EpistemicFormula.isClosedGeneric_schemaV_union_schemaK_union_schemaKK`.
- `EpistemicFormula.IsGeneric.knowClosure`, `EpistemicFormula.IsClosedGeneric.knowClosure`.
- `EpistemicFormula.deductClosure`, `EpistemicFormula.IsGeneric.entailsSet`,
  `EpistemicFormula.IsGeneric.deductClosure`, `EpistemicFormula.IsClosedGeneric.entailsSet`,
  `EpistemicFormula.IsClosedGeneric.deductClosure`.
- `EpistemicFormula.normalKripkeClosure`, `EpistemicFormula.isLeast_normalKripkeClosure`,
  `EpistemicFormula.normalKripkeClosure_eq_entailsSet_knowClosure`,
  `EpistemicFormula.IsGeneric.normalKripkeClosure`,
  `EpistemicFormula.IsClosedGeneric.normalKripkeClosure`.

## Source correspondence

Corresponds to Section 4 of
`main.tex` (`arXiv:2307.05053v1`):

- Section 4 (agent model $\mathscr{M}_{T,S}$): `EpistemicModel.agentModel`,
  `EpistemicModel.agentModel_atom`, `EpistemicModel.agentModel_know`,
  `EpistemicModel.satisfies_agentModel_atom`, `EpistemicModel.satisfies_agentModel_know`.
- Section 4 (generic and closed generic theories): `EpistemicFormula.IsGeneric`,
  `EpistemicFormula.IsGeneric.isConsistent`, `EpistemicFormula.IsClosedGeneric`,
  `EpistemicFormula.IsClosedGeneric.isConsistent`.
- Section 4: `EpistemicFormula.isGeneric_sUnion`,
  `EpistemicFormula.isGeneric_iUnion`, `EpistemicFormula.IsGeneric.union`,
  `EpistemicFormula.isClosedGeneric_sUnion`, `EpistemicFormula.isClosedGeneric_iUnion`,
  `EpistemicFormula.IsClosedGeneric.union`, `EpistemicFormula.IsGeneric.isClosedGeneric`,
  `EpistemicFormula.isGeneric_schemaV`, `EpistemicFormula.isClosedGeneric_schemaV`,
  `EpistemicFormula.isGeneric_schemaK`, `EpistemicFormula.isClosedGeneric_schemaK`,
  `EpistemicFormula.isGeneric_schemaV_union_schemaK`.
- Section 4:
  `EpistemicFormula.isClosedGeneric_schemaV_union_schemaK_union_schemaKK`.
- Section 4: `EpistemicFormula.IsGeneric.knowClosure`,
  `EpistemicFormula.IsClosedGeneric.knowClosure`.
- Section 4: `EpistemicFormula.deductClosure`,
  `EpistemicFormula.IsGeneric.entailsSet`, `EpistemicFormula.IsGeneric.deductClosure`,
  `EpistemicFormula.IsClosedGeneric.entailsSet`,
  `EpistemicFormula.IsClosedGeneric.deductClosure`.
- Section 4 (Normal Kripke Closure Theorem): `EpistemicFormula.normalKripkeClosure`,
  `EpistemicFormula.isLeast_normalKripkeClosure`,
  `EpistemicFormula.normalKripkeClosure_eq_entailsSet_knowClosure`,
  `EpistemicFormula.IsGeneric.normalKripkeClosure`,
  `EpistemicFormula.IsClosedGeneric.normalKripkeClosure`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2307_05053

/-! ### Agent Models -/

namespace EpistemicModel

variable {α : Type u}

/-- The agent model $\mathscr{M}_{T,S}$ whose true atoms are `S` and whose known formulas are
those entailed by `T`. -/
noncomputable def agentModel (T : Set (EpistemicFormula α)) (S : Set α) : EpistemicModel α :=
  ofAtomAndKnow (fun p ↦ @decide (p ∈ S) (Classical.propDecidable _))
    (fun φ ↦ @decide (EpistemicFormula.Entails T φ) (Classical.propDecidable _))

/-- Definitional expansion of `EpistemicModel.agentModel`. -/
lemma agentModel_def (T : Set (EpistemicFormula α)) (S : Set α) :
    agentModel T S =
      ofAtomAndKnow (fun p ↦ @decide (p ∈ S) (Classical.propDecidable _))
        (fun φ ↦ @decide (EpistemicFormula.Entails T φ) (Classical.propDecidable _)) :=
  rfl

/-- Evaluating `agentModel T S` on an atomic formula decides `p ∈ S`. -/
@[simp, grind =] theorem agentModel_atom (T : Set (EpistemicFormula α)) (S : Set α) (p : α) :
    agentModel T S ⟨.atom p, trivial⟩ = @decide (p ∈ S) (Classical.propDecidable _) :=
  rfl

/-- Evaluating `agentModel T S` on a knowledge formula decides `EpistemicFormula.Entails T φ`. -/
@[simp, grind =] theorem agentModel_know (T : Set (EpistemicFormula α)) (S : Set α)
    (φ : EpistemicFormula α) :
    agentModel T S ⟨.know φ, trivial⟩ =
      @decide (EpistemicFormula.Entails T φ) (Classical.propDecidable _) :=
  rfl

/-- An atom `p` is true in `agentModel T S` iff `p ∈ S`. -/
@[simp high, grind =] theorem satisfies_agentModel_atom (T : Set (EpistemicFormula α)) (S : Set α)
    (p : α) : (agentModel T S).Satisfies (.atom p) ↔ p ∈ S := by
  rw [satisfies_atom, agentModel_atom]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- A knowledge formula `φ.know` is true in `agentModel T S` iff `T` entails `φ`. -/
@[simp high, grind =] theorem satisfies_agentModel_know (T : Set (EpistemicFormula α)) (S : Set α)
    (φ : EpistemicFormula α) :
    (agentModel T S).Satisfies φ.know ↔ EpistemicFormula.Entails T φ := by
  rw [satisfies_know, agentModel_know]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

end EpistemicModel

/-! ### Generic and Closed Generic Theories -/

namespace EpistemicFormula

variable {α : Type u}

/-- A theory `T` is generic if every superset `T' ⊇ T` and atom valuation `S` yields an agent
model `agentModel T' S` satisfying `T`. -/
def IsGeneric (T : Set (EpistemicFormula α)) : Prop :=
  ∀ (S : Set α) (T' : Set (EpistemicFormula α)),
    T ⊆ T' → (EpistemicModel.agentModel T' S).SatisfiesTheory T

/-- Definitional expansion of `EpistemicFormula.IsGeneric`. -/
lemma isGeneric_def (T : Set (EpistemicFormula α)) :
    IsGeneric T =
      ∀ (S : Set α) (T' : Set (EpistemicFormula α)),
        T ⊆ T' → (EpistemicModel.agentModel T' S).SatisfiesTheory T :=
  rfl

/-- Characterization of `EpistemicFormula.IsGeneric`. -/
@[simp, grind =] theorem isGeneric_iff (T : Set (EpistemicFormula α)) :
    IsGeneric T ↔
      ∀ (S : Set α) (T' : Set (EpistemicFormula α)),
        T ⊆ T' → (EpistemicModel.agentModel T' S).SatisfiesTheory T :=
  Iff.rfl

/-- The empty theory is generic. -/
theorem isGeneric_empty : IsGeneric (∅ : Set (EpistemicFormula α)) := by
  simp

/-- Unpacking a generic theory at an arbitrary atom valuation `S` and superset `T' ⊇ T`. -/
theorem IsGeneric.satisfiesTheory {T : Set (EpistemicFormula α)} (hT : IsGeneric T)
    (S : Set α) (T' : Set (EpistemicFormula α)) (hsub : T ⊆ T') :
    (EpistemicModel.agentModel T' S).SatisfiesTheory T :=
  (isGeneric_iff T).mp hT S T' hsub

/-- Every generic theory is consistent, witnessed by `agentModel T ∅`. -/
theorem IsGeneric.isConsistent {T : Set (EpistemicFormula α)} (hT : IsGeneric T) :
    IsConsistent T :=
  (isConsistent_iff T).mpr
    ⟨EpistemicModel.agentModel T ∅, hT.satisfiesTheory ∅ T Set.Subset.rfl⟩

/-- A theory `T` is closed generic if every closed superset `T' ⊇ T` and atom valuation `S`
yields an agent model `agentModel T' S` satisfying `T`. -/
def IsClosedGeneric (T : Set (EpistemicFormula α)) : Prop :=
  ∀ (S : Set α) (T' : Set (EpistemicFormula α)),
    IsClosed T' → T ⊆ T' → (EpistemicModel.agentModel T' S).SatisfiesTheory T

/-- Definitional expansion of `EpistemicFormula.IsClosedGeneric`. -/
lemma isClosedGeneric_def (T : Set (EpistemicFormula α)) :
    IsClosedGeneric T =
      ∀ (S : Set α) (T' : Set (EpistemicFormula α)),
        IsClosed T' → T ⊆ T' → (EpistemicModel.agentModel T' S).SatisfiesTheory T :=
  rfl

/-- Characterization of `EpistemicFormula.IsClosedGeneric`. -/
@[simp, grind =] theorem isClosedGeneric_iff (T : Set (EpistemicFormula α)) :
    IsClosedGeneric T ↔
      ∀ (S : Set α) (T' : Set (EpistemicFormula α)),
        IsClosed T' → T ⊆ T' → (EpistemicModel.agentModel T' S).SatisfiesTheory T :=
  Iff.rfl

/-- The empty theory is closed generic. -/
theorem isClosedGeneric_empty : IsClosedGeneric (∅ : Set (EpistemicFormula α)) := by
  simp

/-- Unpacking a closed generic theory at an atom valuation `S` and closed superset `T' ⊇ T`. -/
theorem IsClosedGeneric.satisfiesTheory {T : Set (EpistemicFormula α)} (hT : IsClosedGeneric T)
    (S : Set α) (T' : Set (EpistemicFormula α)) (hT' : IsClosed T') (hsub : T ⊆ T') :
    (EpistemicModel.agentModel T' S).SatisfiesTheory T :=
  (isClosedGeneric_iff T).mp hT S T' hT' hsub

/-- Every closed generic theory is consistent, witnessed by `agentModel Set.univ ∅`. -/
theorem IsClosedGeneric.isConsistent {T : Set (EpistemicFormula α)} (hT : IsClosedGeneric T) :
    IsConsistent T :=
  (isConsistent_iff T).mpr
    ⟨EpistemicModel.agentModel Set.univ ∅,
      hT.satisfiesTheory ∅ Set.univ isClosed_univ (Set.subset_univ T)⟩

/-! ### Basic Properties and Modal Schemas -/

/-- Arbitrary set unions of generic theories are generic. -/
theorem isGeneric_sUnion {ℱ : Set (Set (EpistemicFormula α))} (hℱ : ∀ T ∈ ℱ, IsGeneric T) :
    IsGeneric (⋃₀ ℱ) := by
  rw [isGeneric_iff]
  intro S T' hsub
  rw [EpistemicModel.satisfiesTheory_sUnion]
  intro T hT
  exact (hℱ T hT).satisfiesTheory S T' ((Set.subset_sUnion_of_mem hT).trans hsub)

/-- Arbitrary indexed unions of generic theories are generic. -/
theorem isGeneric_iUnion {ι : Sort*} {T : ι → Set (EpistemicFormula α)}
    (hT : ∀ i, IsGeneric (T i)) : IsGeneric (⋃ i, T i) := by
  rw [isGeneric_iff]
  intro S T' hsub
  rw [EpistemicModel.satisfiesTheory_iUnion]
  intro i
  exact (hT i).satisfiesTheory S T' ((Set.subset_iUnion T i).trans hsub)

/-- The union of two generic theories is generic. -/
theorem IsGeneric.union {T₁ T₂ : Set (EpistemicFormula α)} (h₁ : IsGeneric T₁)
    (h₂ : IsGeneric T₂) : IsGeneric (T₁ ∪ T₂) := by
  rw [isGeneric_iff]
  intro S T' hsub
  rw [EpistemicModel.satisfiesTheory_union]
  exact ⟨h₁.satisfiesTheory S T' (Set.subset_union_left.trans hsub),
    h₂.satisfiesTheory S T' (Set.subset_union_right.trans hsub)⟩

/-- Arbitrary set unions of closed generic theories are closed generic. -/
theorem isClosedGeneric_sUnion {ℱ : Set (Set (EpistemicFormula α))}
    (hℱ : ∀ T ∈ ℱ, IsClosedGeneric T) : IsClosedGeneric (⋃₀ ℱ) := by
  rw [isClosedGeneric_iff]
  intro S T' hT' hsub
  rw [EpistemicModel.satisfiesTheory_sUnion]
  intro T hT
  exact (hℱ T hT).satisfiesTheory S T' hT' ((Set.subset_sUnion_of_mem hT).trans hsub)

/-- Arbitrary indexed unions of closed generic theories are closed generic. -/
theorem isClosedGeneric_iUnion {ι : Sort*} {T : ι → Set (EpistemicFormula α)}
    (hT : ∀ i, IsClosedGeneric (T i)) : IsClosedGeneric (⋃ i, T i) := by
  rw [isClosedGeneric_iff]
  intro S T' hT' hsub
  rw [EpistemicModel.satisfiesTheory_iUnion]
  intro i
  exact (hT i).satisfiesTheory S T' hT' ((Set.subset_iUnion T i).trans hsub)

/-- The union of two closed generic theories is closed generic. -/
theorem IsClosedGeneric.union {T₁ T₂ : Set (EpistemicFormula α)} (h₁ : IsClosedGeneric T₁)
    (h₂ : IsClosedGeneric T₂) : IsClosedGeneric (T₁ ∪ T₂) := by
  rw [isClosedGeneric_iff]
  intro S T' hT' hsub
  rw [EpistemicModel.satisfiesTheory_union]
  exact ⟨h₁.satisfiesTheory S T' hT' (Set.subset_union_left.trans hsub),
    h₂.satisfiesTheory S T' hT' (Set.subset_union_right.trans hsub)⟩

/-- Every generic theory is closed generic. -/
theorem IsGeneric.isClosedGeneric {T : Set (EpistemicFormula α)} (hT : IsGeneric T) :
    IsClosedGeneric T :=
  fun S T' _ hsub ↦ hT.satisfiesTheory S T' hsub

/-- Schema $\mathbf{V}$ is generic. -/
theorem isGeneric_schemaV : IsGeneric (schemaV (α := α)) := by
  rw [isGeneric_iff]
  intro S T' _
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rcases mem_schemaV_iff.mp hφ with ⟨ψ, hψ, rfl⟩
  rw [EpistemicModel.satisfies_agentModel_know]
  exact hψ.entails T'

/-- Schema $\mathbf{V}$ is closed generic. -/
theorem isClosedGeneric_schemaV : IsClosedGeneric (schemaV (α := α)) :=
  isGeneric_schemaV.isClosedGeneric

/-- Schema $\mathbf{K}$ is generic. -/
theorem isGeneric_schemaK : IsGeneric (schemaK (α := α)) := by
  rw [isGeneric_iff]
  intro S T' _
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rcases mem_schemaK_iff.mp hφ with ⟨ψ, ρ, rfl⟩
  simp only [EpistemicModel.satisfies_imp, EpistemicModel.satisfies_agentModel_know]
  exact fun himp hψ ↦ himp.mp hψ

/-- Schema $\mathbf{K}$ is closed generic. -/
theorem isClosedGeneric_schemaK : IsClosedGeneric (schemaK (α := α)) :=
  isGeneric_schemaK.isClosedGeneric

/-- The union $\mathbf{V} \cup \mathbf{K}$ is generic. -/
theorem isGeneric_schemaV_union_schemaK : IsGeneric (schemaV (α := α) ∪ schemaK) :=
  isGeneric_schemaV.union isGeneric_schemaK

/-- The theory $\mathbf{V} \cup \mathbf{K} \cup \mathbf{KK}$ is closed generic. -/
theorem isClosedGeneric_schemaV_union_schemaK_union_schemaKK :
    IsClosedGeneric (schemaV (α := α) ∪ schemaK ∪ schemaKK) := by
  rw [isClosedGeneric_iff]
  intro S T' hT' hsub
  rw [EpistemicModel.satisfiesTheory_union]
  refine ⟨isGeneric_schemaV_union_schemaK.satisfiesTheory S T'
    (Set.subset_union_left.trans hsub), ?_⟩
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rcases mem_schemaKK_iff.mp hφ with ⟨ψ, rfl⟩
  simp only [EpistemicModel.satisfies_imp, EpistemicModel.satisfies_agentModel_know]
  have hV : schemaV ⊆ T' :=
    Set.subset_union_left.trans (Set.subset_union_left.trans hsub)
  have hK : schemaK ⊆ T' :=
    Set.subset_union_right.trans (Set.subset_union_left.trans hsub)
  exact fun hψ ↦ entails_know_of_isClosed hT' hV hK hψ

/-! ### Closure under Knowledge and Semantic Entailment -/

/-- If `T₀` is generic, then its knowledge closure `knowClosure T₀` is generic. -/
theorem IsGeneric.knowClosure {T₀ : Set (EpistemicFormula α)} (hT₀ : IsGeneric T₀) :
    IsGeneric (knowClosure T₀) := by
  rw [isGeneric_iff]
  intro S T' hsub
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rcases mem_knowClosure_cases.mp hφ with hφ₀ | ⟨ψ, hψ, rfl⟩
  · exact (EpistemicModel.satisfiesTheory_iff _ _).mp
      (hT₀.satisfiesTheory S T' ((subset_knowClosure T₀).trans hsub)) φ hφ₀
  · rw [EpistemicModel.satisfies_agentModel_know]
    exact entails_of_mem (hsub hψ)

/-- If `T₀` is closed generic, then its knowledge closure `knowClosure T₀` is closed generic. -/
theorem IsClosedGeneric.knowClosure {T₀ : Set (EpistemicFormula α)} (hT₀ : IsClosedGeneric T₀) :
    IsClosedGeneric (knowClosure T₀) := by
  rw [isClosedGeneric_iff]
  intro S T' hT' hsub
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rcases mem_knowClosure_cases.mp hφ with hφ₀ | ⟨ψ, hψ, rfl⟩
  · exact (EpistemicModel.satisfiesTheory_iff _ _).mp
      (hT₀.satisfiesTheory S T' hT' ((subset_knowClosure T₀).trans hsub)) φ hφ₀
  · rw [EpistemicModel.satisfies_agentModel_know]
    exact entails_of_mem (hsub hψ)

/-- The semantic deductive closure $\{\varphi \mid T_0 \models \varphi\}$ of a theory `T₀`. -/
def deductClosure (T₀ : Set (EpistemicFormula α)) : Set (EpistemicFormula α) :=
  {φ | Entails T₀ φ}

/-- Definitional expansion of `EpistemicFormula.deductClosure`. -/
lemma deductClosure_def (T₀ : Set (EpistemicFormula α)) :
    deductClosure T₀ = {φ | Entails T₀ φ} :=
  rfl

/-- Membership characterization for `EpistemicFormula.deductClosure`. -/
@[simp, grind =] theorem mem_deductClosure_iff {T₀ : Set (EpistemicFormula α)}
    {φ : EpistemicFormula α} : φ ∈ deductClosure T₀ ↔ Entails T₀ φ :=
  Iff.rfl

/-- Every theory `T₀` is contained in its deductive closure `deductClosure T₀`. -/
theorem subset_deductClosure (T₀ : Set (EpistemicFormula α)) : T₀ ⊆ deductClosure T₀ :=
  fun _ hφ ↦ entails_of_mem hφ

/-- Semantic entailment from `deductClosure T₀` agrees with entailment from `T₀`. -/
theorem entails_deductClosure_iff (T₀ : Set (EpistemicFormula α)) (φ : EpistemicFormula α) :
    Entails (deductClosure T₀) φ ↔ Entails T₀ φ := by
  constructor
  · intro h
    rw [entails_iff] at h ⊢
    intro M hM
    apply h M
    rw [EpistemicModel.satisfiesTheory_iff]
    intro ψ hψ
    exact (entails_iff T₀ ψ).mp ((mem_deductClosure_iff).mp hψ) M hM
  · intro h
    exact h.mono (subset_deductClosure T₀)

/-- If `T₀` is closed and includes `schemaV` and `schemaK`, then `deductClosure T₀` is closed. -/
theorem isClosed_deductClosure {T₀ : Set (EpistemicFormula α)} (hT₀ : IsClosed T₀)
    (hV : schemaV ⊆ T₀) (hK : schemaK ⊆ T₀) : IsClosed (deductClosure T₀) := by
  rw [isClosed_iff]
  intro φ hφ
  rw [mem_deductClosure_iff] at hφ ⊢
  exact entails_know_of_isClosed hT₀ hV hK hφ

/-- If `T₀` is generic, then `{φ | Entails T₀ φ}` is generic. -/
theorem IsGeneric.entailsSet {T₀ : Set (EpistemicFormula α)} (hT₀ : IsGeneric T₀) :
    IsGeneric {φ | Entails T₀ φ} := by
  rw [isGeneric_iff]
  intro S T' hsub
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rw [Set.mem_ofPred_eq] at hφ
  have hT₀T' : T₀ ⊆ T' := fun ψ hψ ↦ hsub (entails_of_mem hψ)
  exact (entails_iff T₀ φ).mp hφ (EpistemicModel.agentModel T' S)
    (hT₀.satisfiesTheory S T' hT₀T')

/-- If `T₀` is generic, then `deductClosure T₀` is generic. -/
theorem IsGeneric.deductClosure {T₀ : Set (EpistemicFormula α)} (hT₀ : IsGeneric T₀) :
    IsGeneric (deductClosure T₀) :=
  hT₀.entailsSet

/-- If `T₀` is closed generic, then `{φ | Entails T₀ φ}` is closed generic. -/
theorem IsClosedGeneric.entailsSet {T₀ : Set (EpistemicFormula α)} (hT₀ : IsClosedGeneric T₀) :
    IsClosedGeneric {φ | Entails T₀ φ} := by
  rw [isClosedGeneric_iff]
  intro S T' hT' hsub
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rw [Set.mem_ofPred_eq] at hφ
  have hT₀T' : T₀ ⊆ T' := fun ψ hψ ↦ hsub (entails_of_mem hψ)
  exact (entails_iff T₀ φ).mp hφ (EpistemicModel.agentModel T' S)
    (hT₀.satisfiesTheory S T' hT' hT₀T')

/-- If `T₀` is closed generic, then `deductClosure T₀` is closed generic. -/
theorem IsClosedGeneric.deductClosure {T₀ : Set (EpistemicFormula α)} (hT₀ : IsClosedGeneric T₀) :
    IsClosedGeneric (deductClosure T₀) :=
  hT₀.entailsSet

/-! ### Normal Kripke Closure Theorem -/

/-- The normal Kripke closure of `T₀`: the smallest closed theory containing `T₀`, `schemaV`,
and `schemaK` that is closed under semantic entailment. -/
def normalKripkeClosure (T₀ : Set (EpistemicFormula α)) : Set (EpistemicFormula α) :=
  ⋂₀ {T : Set (EpistemicFormula α) |
    IsClosed T ∧ T₀ ⊆ T ∧ schemaV ⊆ T ∧ schemaK ⊆ T ∧ ∀ φ, Entails T φ → φ ∈ T}

/-- Definitional expansion of `EpistemicFormula.normalKripkeClosure`. -/
lemma normalKripkeClosure_def (T₀ : Set (EpistemicFormula α)) :
    normalKripkeClosure T₀ =
      ⋂₀ {T : Set (EpistemicFormula α) |
        IsClosed T ∧ T₀ ⊆ T ∧ schemaV ⊆ T ∧ schemaK ⊆ T ∧ ∀ φ, Entails T φ → φ ∈ T} :=
  rfl

/-- `normalKripkeClosure T₀` is closed under `EpistemicFormula.know`. -/
theorem isClosed_normalKripkeClosure (T₀ : Set (EpistemicFormula α)) :
    IsClosed (normalKripkeClosure T₀) :=
  IsClosed.sInter fun _ ⟨hT, _⟩ ↦ hT

/-- Every theory `T₀` is contained in its normal Kripke closure `normalKripkeClosure T₀`. -/
theorem subset_normalKripkeClosure (T₀ : Set (EpistemicFormula α)) :
    T₀ ⊆ normalKripkeClosure T₀ :=
  fun _ hφ _ ⟨_, hT₀, _⟩ ↦ hT₀ hφ

/-- Schema $\mathbf{V}$ is contained in `normalKripkeClosure T₀`. -/
theorem schemaV_subset_normalKripkeClosure (T₀ : Set (EpistemicFormula α)) :
    schemaV ⊆ normalKripkeClosure T₀ :=
  fun _ hφ _ ⟨_, _, hV, _⟩ ↦ hV hφ

/-- Schema $\mathbf{K}$ is contained in `normalKripkeClosure T₀`. -/
theorem schemaK_subset_normalKripkeClosure (T₀ : Set (EpistemicFormula α)) :
    schemaK ⊆ normalKripkeClosure T₀ :=
  fun _ hφ _ ⟨_, _, _, hK, _⟩ ↦ hK hφ

/-- `normalKripkeClosure T₀` contains every formula it entails. -/
theorem mem_normalKripkeClosure_of_entails {T₀ : Set (EpistemicFormula α)}
    {φ : EpistemicFormula α} (hφ : Entails (normalKripkeClosure T₀) φ) :
    φ ∈ normalKripkeClosure T₀ := by
  intro T hT
  exact hT.2.2.2.2 φ (hφ.mono (Set.sInter_subset_of_mem hT))

/-- `normalKripkeClosure T₀` is contained in every closed superset of `T₀`, `schemaV`, and
`schemaK` that is closed under semantic entailment. -/
theorem normalKripkeClosure_minimal {T₀ T : Set (EpistemicFormula α)} (hclosed : IsClosed T)
    (hT₀ : T₀ ⊆ T) (hV : schemaV ⊆ T) (hK : schemaK ⊆ T) (hent : ∀ φ, Entails T φ → φ ∈ T) :
    normalKripkeClosure T₀ ⊆ T :=
  Set.sInter_subset_of_mem ⟨hclosed, hT₀, hV, hK, hent⟩

/-- `normalKripkeClosure T₀` is the least closed superset of `T₀`, `schemaV`, and `schemaK`
closed under semantic entailment. -/
theorem isLeast_normalKripkeClosure (T₀ : Set (EpistemicFormula α)) :
    IsLeast {T : Set (EpistemicFormula α) |
      IsClosed T ∧ T₀ ⊆ T ∧ schemaV ⊆ T ∧ schemaK ⊆ T ∧ ∀ φ, Entails T φ → φ ∈ T}
      (normalKripkeClosure T₀) :=
  ⟨⟨isClosed_normalKripkeClosure T₀, subset_normalKripkeClosure T₀,
    schemaV_subset_normalKripkeClosure T₀, schemaK_subset_normalKripkeClosure T₀,
    fun _ ↦ mem_normalKripkeClosure_of_entails⟩,
    fun _ ⟨hclosed, hT₀, hV, hK, hent⟩ ↦ normalKripkeClosure_minimal hclosed hT₀ hV hK hent⟩

/-- Explicit characterization of `normalKripkeClosure T₀` as the deductive closure of
`knowClosure (T₀ ∪ schemaV ∪ schemaK)`. -/
theorem normalKripkeClosure_eq_entailsSet_knowClosure (T₀ : Set (EpistemicFormula α)) :
    normalKripkeClosure T₀ = {φ | Entails (knowClosure (T₀ ∪ schemaV ∪ schemaK)) φ} := by
  let K₀ : Set (EpistemicFormula α) := knowClosure (T₀ ∪ schemaV ∪ schemaK)
  have hT₀K₀ : T₀ ⊆ K₀ :=
    Set.subset_union_left.trans (Set.subset_union_left.trans (subset_knowClosure _))
  have hVK₀ : schemaV ⊆ K₀ :=
    Set.subset_union_right.trans (Set.subset_union_left.trans (subset_knowClosure _))
  have hKK₀ : schemaK ⊆ K₀ :=
    Set.subset_union_right.trans (subset_knowClosure _)
  apply Set.Subset.antisymm
  · refine normalKripkeClosure_minimal
      (isClosed_deductClosure (isClosed_knowClosure _) hVK₀ hKK₀)
      (hT₀K₀.trans (subset_deductClosure K₀))
      (hVK₀.trans (subset_deductClosure K₀))
      (hKK₀.trans (subset_deductClosure K₀))
      (fun φ hφ ↦ (entails_deductClosure_iff K₀ φ).mp hφ)
  · have hK₀N : K₀ ⊆ normalKripkeClosure T₀ := by
      refine knowClosure_minimal ?_ (isClosed_normalKripkeClosure T₀)
      exact Set.union_subset
        (Set.union_subset (subset_normalKripkeClosure T₀) (schemaV_subset_normalKripkeClosure T₀))
        (schemaK_subset_normalKripkeClosure T₀)
    intro φ hφ
    rw [Set.mem_ofPred_eq] at hφ
    exact mem_normalKripkeClosure_of_entails (hφ.mono hK₀N)

/-- The normal Kripke closure of a generic theory is generic. -/
theorem IsGeneric.normalKripkeClosure {T₀ : Set (EpistemicFormula α)} (hT₀ : IsGeneric T₀) :
    IsGeneric (normalKripkeClosure T₀) := by
  rw [normalKripkeClosure_eq_entailsSet_knowClosure]
  exact ((hT₀.union isGeneric_schemaV).union isGeneric_schemaK).knowClosure.entailsSet

/-- The normal Kripke closure of a closed generic theory is closed generic. -/
theorem IsClosedGeneric.normalKripkeClosure {T₀ : Set (EpistemicFormula α)}
    (hT₀ : IsClosedGeneric T₀) : IsClosedGeneric (normalKripkeClosure T₀) := by
  rw [normalKripkeClosure_eq_entailsSet_knowClosure]
  exact ((hT₀.union isClosedGeneric_schemaV).union isClosedGeneric_schemaK).knowClosure.entailsSet

end EpistemicFormula

end Papers.arxiv_2307_05053

end
