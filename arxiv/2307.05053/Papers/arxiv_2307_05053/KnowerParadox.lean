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

public import Papers.arxiv_2307_05053.GenericTheory

/-!
# Propositional Knower Paradox, Generalized Consistency, and Negative Results

Formalization of the propositional Knower Paradox, the two generalized consistency theorems for
generic and closed generic background theories, the consistency of weakened Knower theories with
$\mathbf{V} \cup \mathbf{K}$ and $\mathbf{V} \cup \mathbf{K} \cup \mathbf{KK}$, and the
non-closed-genericity of supersets of schemas $\mathbf{T}$ and $\mathbf{5}$ (including
$\mathbf{S4}$, $\mathbf{S5}$, and $\mathbf{KD45}$) over an arbitrary type of propositional atoms
`α : Type u`, formalized under standard Lean axioms.

## Main declarations

- `EpistemicFormula.knowerSentence`, `EpistemicFormula.satisfies_knowerSentence_iff`,
  `EpistemicFormula.knowerParadoxTheory`,
  `EpistemicFormula.not_isConsistent_knowerParadoxTheory`.
- `EpistemicFormula.genKnowerBase`, `EpistemicFormula.genKnowerTheory`,
  `EpistemicFormula.IsGeneric.satisfiesTheory_genKnowerTheory`,
  `EpistemicFormula.IsGeneric.isConsistent_genKnowerTheory`,
  `EpistemicFormula.IsClosedGeneric.satisfiesTheory_genKnowerTheory`,
  `EpistemicFormula.IsClosedGeneric.isConsistent_genKnowerTheory`.
- `EpistemicFormula.weakKnowerBase`, `EpistemicFormula.weakKnowerTheory`,
  `EpistemicFormula.satisfiesTheory_weakKnowerTheory`,
  `EpistemicFormula.isConsistent_weakKnowerTheory`,
  `EpistemicFormula.isConsistent_genKnowerTheory_schemaV_union_schemaK_union_schemaKK`.
- `EpistemicFormula.not_isClosedGeneric_of_schemaT_subset`,
  `EpistemicFormula.not_isClosedGeneric_schemaT`,
  `EpistemicFormula.not_isGeneric_of_schemaT_subset`,
  `EpistemicFormula.not_isClosedGeneric_S4`, `EpistemicFormula.not_isClosedGeneric_S5`.
- `EpistemicFormula.not_isClosedGeneric_of_schema5_subset`,
  `EpistemicFormula.not_isClosedGeneric_schema5`,
  `EpistemicFormula.not_isGeneric_of_schema5_subset`, `EpistemicFormula.schemaD`,
  `EpistemicFormula.not_isClosedGeneric_KD45`.

## Source correspondence

Corresponds to Section 3, Section 5, Appendix A,
and Section 6 (`\label{negativeresultssecn}`, lines 663–701) of
`main.tex` (`arXiv:2307.05053v1`):

- Section 3: `EpistemicFormula.knowerSentence`,
  `EpistemicFormula.satisfies_knowerSentence_iff`, `EpistemicFormula.knowerParadoxTheory`,
  `EpistemicFormula.not_isConsistent_knowerParadoxTheory`.
- Section 5 and Appendix A: `EpistemicFormula.genKnowerBase`,
  `EpistemicFormula.genKnowerTheory`,
  `EpistemicFormula.IsGeneric.satisfiesTheory_genKnowerTheory`,
  `EpistemicFormula.IsGeneric.isConsistent_genKnowerTheory`.
- Section 5:
  `EpistemicFormula.IsClosedGeneric.satisfiesTheory_genKnowerTheory`,
  `EpistemicFormula.IsClosedGeneric.isConsistent_genKnowerTheory`.
- Section 3 and Section 5: `EpistemicFormula.weakKnowerBase`,
  `EpistemicFormula.weakKnowerTheory`, `EpistemicFormula.satisfiesTheory_weakKnowerTheory`,
  `EpistemicFormula.isConsistent_weakKnowerTheory`,
  `EpistemicFormula.isConsistent_genKnowerTheory_schemaV_union_schemaK_union_schemaKK`.
- Section 6:
  `EpistemicFormula.not_isClosedGeneric_of_schemaT_subset`,
  `EpistemicFormula.not_isClosedGeneric_schemaT`,
  `EpistemicFormula.not_isGeneric_of_schemaT_subset`,
  `EpistemicFormula.not_isClosedGeneric_S4`, `EpistemicFormula.not_isClosedGeneric_S5`.
- Section 6 (non-closed-genericity of supersets of $\mathbf{5}$):
  `EpistemicFormula.not_isClosedGeneric_of_schema5_subset`,
  `EpistemicFormula.not_isClosedGeneric_schema5`,
  `EpistemicFormula.not_isGeneric_of_schema5_subset`, `EpistemicFormula.schemaD`,
  `EpistemicFormula.not_isClosedGeneric_KD45`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2307_05053

namespace EpistemicFormula

variable {α : Type u}

/-! ### Propositional Knower Sentence and the Knower Paradox -/

/-- The propositional Knower sentence $p \leftrightarrow \mathrm{K}\neg p$ expressing that `p`
is known to be false. -/
def knowerSentence (p : α) : EpistemicFormula α :=
  (atom p).iff (atom p).neg.know

/-- Definitional expansion of `EpistemicFormula.knowerSentence`. -/
lemma knowerSentence_def (p : α) :
    knowerSentence p = (atom p).iff (atom p).neg.know := rfl

/-- Satisfaction of `knowerSentence p` holds iff `p` and $\mathrm{K}\neg p$ have identical truth
values in `M`. -/
@[simp, grind =] theorem satisfies_knowerSentence_iff (M : EpistemicModel α) (p : α) :
    M.Satisfies (knowerSentence p) ↔
      (M.Satisfies (.atom p) ↔ M.Satisfies (atom p).neg.know) := by
  rw [knowerSentence_def, EpistemicModel.satisfies_iff]

/-- The paradoxical Knower theory $T_{KP}$: the smallest closed theory containing
$\mathbf{V}$, $\mathbf{K}$, $\mathbf{T}$, and $p \leftrightarrow \mathrm{K}\neg p$. -/
def knowerParadoxTheory (p : α) : Set (EpistemicFormula α) :=
  knowClosure (schemaV ∪ schemaK ∪ schemaT ∪ {knowerSentence p})

/-- Definitional expansion of `EpistemicFormula.knowerParadoxTheory`. -/
lemma knowerParadoxTheory_def (p : α) :
    knowerParadoxTheory p =
      knowClosure (schemaV ∪ schemaK ∪ schemaT ∪ {knowerSentence p}) := rfl

/-- The Knower theory `knowerParadoxTheory p` is closed under `EpistemicFormula.know`. -/
theorem isClosed_knowerParadoxTheory (p : α) : IsClosed (knowerParadoxTheory p) :=
  isClosed_knowClosure _

/-- Schema $\mathbf{V}$ is contained in `knowerParadoxTheory p`. -/
theorem schemaV_subset_knowerParadoxTheory (p : α) : schemaV ⊆ knowerParadoxTheory p :=
  (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)).trans
    (subset_knowClosure _)

/-- Schema $\mathbf{K}$ is contained in `knowerParadoxTheory p`. -/
theorem schemaK_subset_knowerParadoxTheory (p : α) : schemaK ⊆ knowerParadoxTheory p :=
  (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)).trans
    (subset_knowClosure _)

/-- Schema $\mathbf{T}$ is contained in `knowerParadoxTheory p`. -/
theorem schemaT_subset_knowerParadoxTheory (p : α) : schemaT ⊆ knowerParadoxTheory p :=
  (Set.subset_union_right.trans Set.subset_union_left).trans (subset_knowClosure _)

/-- The Knower sentence `knowerSentence p` belongs to `knowerParadoxTheory p`. -/
theorem knowerSentence_mem_knowerParadoxTheory (p : α) :
    knowerSentence p ∈ knowerParadoxTheory p :=
  subset_knowClosure _ (Set.subset_union_right (Set.mem_singleton _))

/-- Propositional Knower Paradox: `knowerParadoxTheory p` is inconsistent. -/
theorem not_isConsistent_knowerParadoxTheory (p : α) :
    ¬ IsConsistent (knowerParadoxTheory p) := by
  rintro ⟨M, hM⟩
  have hT_inst : Entails (knowerParadoxTheory p) ((atom p).neg.know.imp (atom p).neg) :=
    entails_of_mem (schemaT_subset_knowerParadoxTheory p (mem_schemaT (atom p).neg))
  have hKS : Entails (knowerParadoxTheory p) (knowerSentence p) :=
    entails_of_mem (knowerSentence_mem_knowerParadoxTheory p)
  have hneg : Entails (knowerParadoxTheory p) (atom p).neg := by
    intro N hN
    have h1 := (EpistemicModel.satisfies_imp N _ _).mp (hT_inst N hN)
    have h2 := (satisfies_knowerSentence_iff N p).mp (hKS N hN)
    by_cases hp : N.Satisfies (.atom p)
    · exact h1 (h2.mp hp)
    · exact hp
  have hkneg : Entails (knowerParadoxTheory p) (atom p).neg.know :=
    entails_know_of_isClosed (isClosed_knowerParadoxTheory p)
      (schemaV_subset_knowerParadoxTheory p) (schemaK_subset_knowerParadoxTheory p) hneg
  have hpos : Entails (knowerParadoxTheory p) (.atom p) := fun N hN ↦
    ((satisfies_knowerSentence_iff N p).mp (hKS N hN)).mpr (hkneg N hN)
  exact hneg M hM (hpos M hM)

/-! ### Two Generalized Consistency Statements -/

/-- The closed base theory $(T_{KP})_0$ generated by a background theory `H` and
$p \leftrightarrow \mathrm{K}\neg p$. -/
def genKnowerBase (H : Set (EpistemicFormula α)) (p : α) : Set (EpistemicFormula α) :=
  knowClosure (H ∪ {knowerSentence p})

/-- Definitional expansion of `EpistemicFormula.genKnowerBase`. -/
lemma genKnowerBase_def (H : Set (EpistemicFormula α)) (p : α) :
    genKnowerBase H p = knowClosure (H ∪ {knowerSentence p}) := rfl

/-- The base theory `genKnowerBase H p` is closed under `EpistemicFormula.know`. -/
theorem isClosed_genKnowerBase (H : Set (EpistemicFormula α)) (p : α) :
    IsClosed (genKnowerBase H p) :=
  isClosed_knowClosure _

/-- The background theory `H` is contained in `genKnowerBase H p`. -/
theorem subset_genKnowerBase (H : Set (EpistemicFormula α)) (p : α) :
    H ⊆ genKnowerBase H p :=
  Set.subset_union_left.trans (subset_knowClosure _)

/-- The Knower sentence `knowerSentence p` belongs to `genKnowerBase H p`. -/
theorem knowerSentence_mem_genKnowerBase (H : Set (EpistemicFormula α)) (p : α) :
    knowerSentence p ∈ genKnowerBase H p :=
  subset_knowClosure _ (Set.subset_union_right (Set.mem_singleton _))

/-- The generalized Knower theory $T_{KP} = (T_{KP})_0 \cup \mathbf{T}$ over background `H`. -/
def genKnowerTheory (H : Set (EpistemicFormula α)) (p : α) : Set (EpistemicFormula α) :=
  genKnowerBase H p ∪ schemaT

/-- Definitional expansion of `EpistemicFormula.genKnowerTheory`. -/
lemma genKnowerTheory_def (H : Set (EpistemicFormula α)) (p : α) :
    genKnowerTheory H p = genKnowerBase H p ∪ schemaT := rfl

/-- Second Generalized Consistency Statement (model satisfaction): if `H` is closed generic and
`p ∉ S`, then the agent model `agentModel (genKnowerBase H p) S` satisfies `genKnowerTheory H p`. -/
theorem IsClosedGeneric.satisfiesTheory_genKnowerTheory {H : Set (EpistemicFormula α)}
    (hH : IsClosedGeneric H) (p : α) {S : Set α} (hp : p ∉ S) :
    (EpistemicModel.agentModel (genKnowerBase H p) S).SatisfiesTheory (genKnowerTheory H p) := by
  let T₀ := genKnowerBase H p
  let M := EpistemicModel.agentModel T₀ S
  have hM_T₀ : M.SatisfiesTheory T₀ := by
    rw [EpistemicModel.satisfiesTheory_iff]
    intro φ hφ
    rcases mem_knowClosure_cases.mp hφ with (hφH | hφKS) | ⟨ψ, hψ, rfl⟩
    · exact hH.satisfiesTheory S T₀ (isClosed_genKnowerBase H p) (subset_genKnowerBase H p) φ hφH
    · rw [Set.mem_singleton_iff] at hφKS
      subst hφKS
      rw [satisfies_knowerSentence_iff]
      have hnotp : ¬ M.Satisfies (.atom p) := by
        rw [EpistemicModel.satisfies_agentModel_atom]
        exact hp
      refine ⟨fun h ↦ False.elim (hnotp h), fun hk ↦ False.elim ?_⟩
      rw [EpistemicModel.satisfies_agentModel_know] at hk
      let M' := EpistemicModel.agentModel (Set.univ : Set (EpistemicFormula α)) Set.univ
      have hM'_T₀ : M'.SatisfiesTheory T₀ := by
        rw [EpistemicModel.satisfiesTheory_iff]
        intro ψ hψ
        rcases mem_knowClosure_cases.mp hψ with (hψH | hψKS) | ⟨ρ, hρ, rfl⟩
        · exact hH.satisfiesTheory Set.univ Set.univ isClosed_univ (Set.subset_univ H) ψ hψH
        · rw [Set.mem_singleton_iff] at hψKS
          subst hψKS
          rw [satisfies_knowerSentence_iff]
          refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
          · rw [EpistemicModel.satisfies_agentModel_know]
            exact entails_of_mem (Set.mem_univ (atom p).neg)
          · rw [EpistemicModel.satisfies_agentModel_atom]
            exact Set.mem_univ p
        · rw [EpistemicModel.satisfies_agentModel_know]
          exact entails_of_mem (Set.mem_univ ρ)
      have hM'_p : M'.Satisfies (.atom p) :=
        (EpistemicModel.satisfies_agentModel_atom Set.univ Set.univ p).mpr (Set.mem_univ p)
      exact hk M' hM'_T₀ hM'_p
    · rw [EpistemicModel.satisfies_agentModel_know]
      exact entails_of_mem hψ
  rw [genKnowerTheory_def, EpistemicModel.satisfiesTheory_union]
  refine ⟨hM_T₀, ?_⟩
  rw [EpistemicModel.satisfiesTheory_iff]
  intro φ hφ
  rcases mem_schemaT_iff.mp hφ with ⟨ψ, rfl⟩
  rw [EpistemicModel.satisfies_imp, EpistemicModel.satisfies_agentModel_know]
  intro hψ
  exact hψ M hM_T₀

/-- Second Generalized Consistency Statement: if `H` is closed generic, then
`genKnowerTheory H p` is consistent. -/
theorem IsClosedGeneric.isConsistent_genKnowerTheory {H : Set (EpistemicFormula α)}
    (hH : IsClosedGeneric H) (p : α) : IsConsistent (genKnowerTheory H p) :=
  ⟨EpistemicModel.agentModel (genKnowerBase H p) ∅,
    hH.satisfiesTheory_genKnowerTheory p (Set.notMem_empty p)⟩

/-- First Generalized Consistency Statement (model satisfaction): if `H` is generic and `p ∉ S`,
then the agent model `agentModel (genKnowerBase H p) S` satisfies `genKnowerTheory H p`. -/
theorem IsGeneric.satisfiesTheory_genKnowerTheory {H : Set (EpistemicFormula α)}
    (hH : IsGeneric H) (p : α) {S : Set α} (hp : p ∉ S) :
    (EpistemicModel.agentModel (genKnowerBase H p) S).SatisfiesTheory (genKnowerTheory H p) :=
  hH.isClosedGeneric.satisfiesTheory_genKnowerTheory p hp

/-- First Generalized Consistency Statement: if `H` is generic, then `genKnowerTheory H p`
is consistent. -/
theorem IsGeneric.isConsistent_genKnowerTheory {H : Set (EpistemicFormula α)}
    (hH : IsGeneric H) (p : α) : IsConsistent (genKnowerTheory H p) :=
  hH.isClosedGeneric.isConsistent_genKnowerTheory p

/-- The weakened closed base theory $(T^-_{KP})_0$ generated by $\mathbf{V} \cup \mathbf{K}$
and $p \leftrightarrow \mathrm{K}\neg p$. -/
def weakKnowerBase (p : α) : Set (EpistemicFormula α) :=
  genKnowerBase (schemaV ∪ schemaK) p

/-- Definitional expansion of `EpistemicFormula.weakKnowerBase`. -/
lemma weakKnowerBase_def (p : α) :
    weakKnowerBase p = genKnowerBase (schemaV ∪ schemaK) p := rfl

/-- The weakened Knower theory $T^-_{KP} = (T^-_{KP})_0 \cup \mathbf{T}$. -/
def weakKnowerTheory (p : α) : Set (EpistemicFormula α) :=
  genKnowerTheory (schemaV ∪ schemaK) p

/-- Definitional expansion of `EpistemicFormula.weakKnowerTheory`. -/
lemma weakKnowerTheory_def (p : α) :
    weakKnowerTheory p = genKnowerTheory (schemaV ∪ schemaK) p := rfl

/-- Whenever `p ∉ S`, the agent model `agentModel (weakKnowerBase p) S` satisfies
`weakKnowerTheory p`. -/
theorem satisfiesTheory_weakKnowerTheory (p : α) {S : Set α} (hp : p ∉ S) :
    (EpistemicModel.agentModel (weakKnowerBase p) S).SatisfiesTheory (weakKnowerTheory p) :=
  isGeneric_schemaV_union_schemaK.satisfiesTheory_genKnowerTheory p hp

/-- Consistency of the weakened Knower theory $T^-_{KP}$ obtained by omitting knowledge of
factivity while keeping factivity $\mathbf{T}$. -/
theorem isConsistent_weakKnowerTheory (p : α) : IsConsistent (weakKnowerTheory p) :=
  isGeneric_schemaV_union_schemaK.isConsistent_genKnowerTheory p

/-- Consistency of the generalized Knower theory over $\mathbf{V} \cup \mathbf{K} \cup
\mathbf{KK}$ together with $\mathbf{T}$. -/
theorem isConsistent_genKnowerTheory_schemaV_union_schemaK_union_schemaKK (p : α) :
    IsConsistent (genKnowerTheory (schemaV ∪ schemaK ∪ schemaKK) p) :=
  isClosedGeneric_schemaV_union_schemaK_union_schemaKK.isConsistent_genKnowerTheory p

/-! ### Negative Results on Schemas $\mathbf{T}$ and $\mathbf{5}$ -/

/-- No superset of schema $\mathbf{T}$ is closed generic when the atom type is nonempty. -/
theorem not_isClosedGeneric_of_schemaT_subset [Nonempty α] {T : Set (EpistemicFormula α)}
    (hT : schemaT ⊆ T) : ¬ IsClosedGeneric T := by
  obtain ⟨p⟩ := ‹Nonempty α›
  intro hclosed
  let H := schemaV ∪ schemaK ∪ T
  have hH : IsClosedGeneric H :=
    (isClosedGeneric_schemaV.union isClosedGeneric_schemaK).union hclosed
  have hcons : IsConsistent (genKnowerTheory H p) := hH.isConsistent_genKnowerTheory p
  have hsub : knowerParadoxTheory p ⊆ genKnowerTheory H p := by
    refine (knowClosure_mono ?_).trans Set.subset_union_left
    intro φ hφ
    rcases hφ with ((hV | hK) | hT') | hKS
    · exact Or.inl (Or.inl (Or.inl hV))
    · exact Or.inl (Or.inl (Or.inr hK))
    · exact Or.inl (Or.inr (hT hT'))
    · exact Or.inr hKS
  exact not_isConsistent_knowerParadoxTheory p (hcons.mono hsub)

/-- Schema $\mathbf{T}$ is not closed generic when the atom type is nonempty. -/
theorem not_isClosedGeneric_schemaT [Nonempty α] : ¬ IsClosedGeneric (schemaT (α := α)) :=
  not_isClosedGeneric_of_schemaT_subset Set.Subset.rfl

/-- No superset of schema $\mathbf{T}$ is generic when the atom type is nonempty. -/
theorem not_isGeneric_of_schemaT_subset [Nonempty α] {T : Set (EpistemicFormula α)}
    (hT : schemaT ⊆ T) : ¬ IsGeneric T :=
  fun h ↦ not_isClosedGeneric_of_schemaT_subset hT h.isClosedGeneric

/-- The modal system $\mathbf{S4} = \mathbf{V} \cup \mathbf{K} \cup \mathbf{T} \cup \mathbf{KK}$
is not closed generic when the atom type is nonempty. -/
theorem not_isClosedGeneric_S4 [Nonempty α] :
    ¬ IsClosedGeneric (schemaV (α := α) ∪ schemaK ∪ schemaT ∪ schemaKK) :=
  not_isClosedGeneric_of_schemaT_subset (Set.subset_union_right.trans Set.subset_union_left)

/-- The modal system $\mathbf{S5} = \mathbf{V} \cup \mathbf{K} \cup \mathbf{T} \cup \mathbf{KK}
\cup \mathbf{5}$ is not closed generic when the atom type is nonempty. -/
theorem not_isClosedGeneric_S5 [Nonempty α] :
    ¬ IsClosedGeneric (schemaV (α := α) ∪ schemaK ∪ schemaT ∪ schemaKK ∪ schema5) :=
  not_isClosedGeneric_of_schemaT_subset
    (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))

/-- No superset of schema $\mathbf{5}$ is closed generic when the atom type is nonempty. -/
theorem not_isClosedGeneric_of_schema5_subset [Nonempty α] {T : Set (EpistemicFormula α)}
    (h5 : schema5 ⊆ T) : ¬ IsClosedGeneric T := by
  obtain ⟨p⟩ := ‹Nonempty α›
  intro hclosed
  let T' := knowClosure T
  have hT' : IsClosedGeneric T' := hclosed.knowClosure
  have h5' : schema5 ⊆ T' := h5.trans (subset_knowClosure T)
  have key : ∀ (φ : EpistemicFormula α) (S : Set α),
      (EpistemicModel.agentModel (knowClosure (T' ∪ {φ})) S).Satisfies φ →
        ¬ Entails T' φ → False := by
    intro φ S hS hnot
    have hM' : (EpistemicModel.agentModel T' ∅).SatisfiesTheory T' :=
      hT'.satisfiesTheory ∅ T' (isClosed_knowClosure T) Set.Subset.rfl
    have h5inst :
        (EpistemicModel.agentModel T' ∅).Satisfies (φ.know.neg.imp φ.know.neg.know) :=
      hM' _ (h5' (mem_schema5 φ))
    have hkneg' : (EpistemicModel.agentModel T' ∅).Satisfies φ.know.neg := by
      rw [EpistemicModel.satisfies_neg, EpistemicModel.satisfies_agentModel_know]
      exact hnot
    have hEnt_kneg : Entails T' φ.know.neg :=
      (EpistemicModel.satisfies_agentModel_know T' ∅ φ.know.neg).mp
        ((EpistemicModel.satisfies_imp _ _ _).mp h5inst hkneg')
    let T'' := knowClosure (T' ∪ {φ})
    have hT'T'' : T' ⊆ T'' := Set.subset_union_left.trans (subset_knowClosure _)
    have hM'' : (EpistemicModel.agentModel T'' S).SatisfiesTheory T'' := by
      rw [EpistemicModel.satisfiesTheory_iff]
      intro ψ hψ
      rcases mem_knowClosure_cases.mp hψ with (hψT' | hψφ) | ⟨ρ, hρ, rfl⟩
      · exact hT'.satisfiesTheory S T'' (isClosed_knowClosure _) hT'T'' ψ hψT'
      · rw [Set.mem_singleton_iff] at hψφ
        subst hψφ
        exact hS
      · rw [EpistemicModel.satisfies_agentModel_know]
        exact entails_of_mem hρ
    have hnot_ent : ¬ Entails T'' φ := by
      have hk := (hEnt_kneg.mono hT'T'') (EpistemicModel.agentModel T'' S) hM''
      rw [EpistemicModel.satisfies_neg, EpistemicModel.satisfies_agentModel_know] at hk
      exact hk
    exact hnot_ent
      (entails_of_mem (subset_knowClosure _ (Set.subset_union_right (Set.mem_singleton _))))
  by_cases hp : Entails T' (.atom p)
  · have hnot_neg : ¬ Entails T' (atom p).neg := by
      intro hneg
      rcases hT'.isConsistent with ⟨M₀, hM₀⟩
      exact hneg M₀ hM₀ (hp M₀ hM₀)
    refine key (atom p).neg ∅ ?_ hnot_neg
    rw [EpistemicModel.satisfies_neg, EpistemicModel.satisfies_agentModel_atom]
    exact Set.notMem_empty p
  · refine key (.atom p) {p} ?_ hp
    rw [EpistemicModel.satisfies_agentModel_atom]
    exact Set.mem_singleton p

/-- Schema $\mathbf{5}$ is not closed generic when the atom type is nonempty. -/
theorem not_isClosedGeneric_schema5 [Nonempty α] : ¬ IsClosedGeneric (schema5 (α := α)) :=
  not_isClosedGeneric_of_schema5_subset Set.Subset.rfl

/-- No superset of schema $\mathbf{5}$ is generic when the atom type is nonempty. -/
theorem not_isGeneric_of_schema5_subset [Nonempty α] {T : Set (EpistemicFormula α)}
    (h5 : schema5 ⊆ T) : ¬ IsGeneric T :=
  fun h ↦ not_isClosedGeneric_of_schema5_subset h5 h.isClosedGeneric

/-- Schema $\mathbf{D}$: all consistency formulas
$\mathrm{K}\varphi \rightarrow \neg \mathrm{K}\neg \varphi$. -/
def schemaD : Set (EpistemicFormula α) :=
  {χ | ∃ φ : EpistemicFormula α, χ = φ.know.imp φ.neg.know.neg}

/-- Definitional expansion of `EpistemicFormula.schemaD`. -/
lemma schemaD_def :
    (schemaD : Set (EpistemicFormula α)) =
      {χ | ∃ φ : EpistemicFormula α, χ = φ.know.imp φ.neg.know.neg} := rfl

/-- Membership characterization for `EpistemicFormula.schemaD`. -/
@[simp, grind =] theorem mem_schemaD_iff {χ : EpistemicFormula α} :
    χ ∈ (schemaD : Set (EpistemicFormula α)) ↔
      ∃ φ : EpistemicFormula α, χ = φ.know.imp φ.neg.know.neg := Iff.rfl

/-- Every formula `φ` yields an instance `φ.know.imp φ.neg.know.neg ∈ schemaD`. -/
theorem mem_schemaD (φ : EpistemicFormula α) :
    φ.know.imp φ.neg.know.neg ∈ (schemaD : Set (EpistemicFormula α)) :=
  ⟨φ, rfl⟩

/-- The modal system $\mathbf{KD45} = \mathbf{V} \cup \mathbf{K} \cup \mathbf{D} \cup \mathbf{KK}
\cup \mathbf{5}$ is not closed generic when the atom type is nonempty. -/
theorem not_isClosedGeneric_KD45 [Nonempty α] :
    ¬ IsClosedGeneric (schemaV (α := α) ∪ schemaK ∪ schemaD ∪ schemaKK ∪ schema5) :=
  not_isClosedGeneric_of_schema5_subset Set.subset_union_right

end EpistemicFormula

end Papers.arxiv_2307_05053

end
