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
# Negative Results on Genericity and Closed Genericity

Formalization of negative results concerning generic and closed generic theories in propositional
base epistemic logic over an arbitrary type of propositional atoms `α : Type u`, formalized in
standard Lean axioms.

## Main declarations

- `EpistemicModel.kkTruth2`, `EpistemicModel.kkCounterModel2`, `EpistemicModel.kkCounterModel1`,
  `EpistemicModel.satisfiesTheory_kkCounterModel1_union_atom`.
- `EpistemicFormula.not_isGeneric_schemaV_union_schemaK_union_schemaKK`,
  `EpistemicFormula.not_isGeneric_schemaV_union_schemaKK`,
  `EpistemicFormula.not_isGeneric_schemaK_union_schemaKK`,
  `EpistemicFormula.not_isGeneric_schemaKK`,
  `EpistemicFormula.exists_isClosedGeneric_not_isGeneric`.
- `EpistemicModel.vkkCounterModel2`, `EpistemicModel.vkkCounterModel1`,
  `EpistemicModel.satisfiesTheory_vkkCounterModel1_knowClosure`.
- `EpistemicFormula.not_isClosedGeneric_schemaV_union_schemaKK_of_ne`,
  `EpistemicFormula.subsingleton_of_isClosedGeneric_schemaV_union_schemaKK`.
- `EpistemicFormula.IsBadFormula`, `EpistemicModel.kukkCounterModel`,
  `EpistemicModel.satisfiesTheory_kukkCounterModel_knowClosure`,
  `EpistemicFormula.not_isClosedGeneric_schemaK_union_schemaKK`,
  `EpistemicFormula.not_isClosedGeneric_schemaKK`.

## Source correspondence

Corresponds to Section 6 (`\label{negativeresultssecn}`, lines 566--662) and Appendix A
(`\label{appendix:proofs}`, lines 793--905) of `main.tex`
(`arXiv:2307.05053v1`):

- Section 6: `EpistemicModel.kkTruth2`, `EpistemicModel.kkCounterModel2`,
  `EpistemicModel.kkCounterModel1`, `EpistemicModel.satisfiesTheory_kkCounterModel1_union_atom`,
  `EpistemicFormula.not_isGeneric_schemaV_union_schemaK_union_schemaKK`.
- Section 6: `EpistemicFormula.not_isGeneric_schemaV_union_schemaKK`,
  `EpistemicFormula.not_isGeneric_schemaK_union_schemaKK`,
  `EpistemicFormula.not_isGeneric_schemaKK`.
- Section 6 (unlabeled corollary on closed generic vs. generic):
  `EpistemicFormula.exists_isClosedGeneric_not_isGeneric`.
- Section 6 & Appendix A: `EpistemicModel.vkkCounterModel2`,
  `EpistemicModel.vkkCounterModel1`, `EpistemicModel.satisfiesTheory_vkkCounterModel1_knowClosure`,
  `EpistemicFormula.not_isClosedGeneric_schemaV_union_schemaKK_of_ne`,
  `EpistemicFormula.subsingleton_of_isClosedGeneric_schemaV_union_schemaKK`.
- Section 6 & Appendix A (`\label{kukknotclosedgeneric}` and unlabeled corollary on $\mathbf{KK}$):
  `EpistemicFormula.IsBadFormula`, `EpistemicModel.kukkCounterModel`,
  `EpistemicModel.satisfiesTheory_kukkCounterModel_knowClosure`,
  `EpistemicFormula.not_isClosedGeneric_schemaK_union_schemaKK`,
  `EpistemicFormula.not_isClosedGeneric_schemaKK`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2307_05053

/-! ### Non-Genericity of $\mathbf{V} \cup \mathbf{K} \cup \mathbf{KK}$ and Subtheories -/

namespace EpistemicModel

variable {α : Type u}

/-- Recursive Boolean truth valuation for the auxiliary countermodel $\mathscr{N}_2$ in which
all propositional atoms are false and $\mathrm{K}\varphi$ has the same truth value as $\varphi$. -/
def kkTruth2 : EpistemicFormula α → Bool
  | .atom _ => false
  | .neg φ => !(kkTruth2 φ)
  | .and φ ψ => kkTruth2 φ && kkTruth2 ψ
  | .or φ ψ => kkTruth2 φ || kkTruth2 ψ
  | .imp φ ψ => !(kkTruth2 φ) || kkTruth2 ψ
  | .know φ => kkTruth2 φ

/-- Definitional expansion of `EpistemicModel.kkTruth2` by structural cases. -/
lemma kkTruth2_def (φ : EpistemicFormula α) :
    kkTruth2 φ = match φ with
      | .atom _ => false
      | .neg ψ => !(kkTruth2 ψ)
      | .and ψ χ => kkTruth2 ψ && kkTruth2 χ
      | .or ψ χ => kkTruth2 ψ || kkTruth2 χ
      | .imp ψ χ => !(kkTruth2 ψ) || kkTruth2 χ
      | .know ψ => kkTruth2 ψ := by
  cases φ <;> rfl

/-- Evaluating `kkTruth2` on a propositional atom returns `false`. -/
@[simp, grind =] theorem kkTruth2_atom (p : α) : kkTruth2 (.atom p) = false := rfl

/-- Evaluating `kkTruth2` on a negation negates the truth value. -/
@[simp, grind =] theorem kkTruth2_neg (φ : EpistemicFormula α) :
    kkTruth2 φ.neg = !(kkTruth2 φ) := rfl

/-- Evaluating `kkTruth2` on a conjunction takes the Boolean conjunction. -/
@[simp, grind =] theorem kkTruth2_and (φ ψ : EpistemicFormula α) :
    kkTruth2 (φ.and ψ) = (kkTruth2 φ && kkTruth2 ψ) := rfl

/-- Evaluating `kkTruth2` on a disjunction takes the Boolean disjunction. -/
@[simp, grind =] theorem kkTruth2_or (φ ψ : EpistemicFormula α) :
    kkTruth2 (φ.or ψ) = (kkTruth2 φ || kkTruth2 ψ) := rfl

/-- Evaluating `kkTruth2` on an implication takes `!(kkTruth2 φ) || kkTruth2 ψ`. -/
@[simp, grind =] theorem kkTruth2_imp (φ ψ : EpistemicFormula α) :
    kkTruth2 (φ.imp ψ) = (!(kkTruth2 φ) || kkTruth2 ψ) := rfl

/-- Evaluating `kkTruth2` on a knowledge formula `φ.know` returns `kkTruth2 φ`. -/
@[simp, grind =] theorem kkTruth2_know (φ : EpistemicFormula α) :
    kkTruth2 φ.know = kkTruth2 φ := rfl

/-- Auxiliary countermodel $\mathscr{N}_2$ falsifying all propositional atoms and satisfying
$\mathrm{K}\varphi \leftrightarrow \varphi$. -/
def kkCounterModel2 : EpistemicModel α :=
  ofAtomAndKnow (fun _ ↦ false) kkTruth2

/-- Definitional expansion of `EpistemicModel.kkCounterModel2`. -/
lemma kkCounterModel2_def :
    (kkCounterModel2 : EpistemicModel α) = ofAtomAndKnow (fun _ ↦ false) kkTruth2 := rfl

/-- Evaluating `kkCounterModel2` on a propositional atom returns `false`. -/
@[simp, grind =] theorem kkCounterModel2_atom (p : α) :
    (kkCounterModel2 : EpistemicModel α) ⟨.atom p, trivial⟩ = false := rfl

/-- Evaluating `kkCounterModel2` on a knowledge formula returns `kkTruth2 φ`. -/
@[simp, grind =] theorem kkCounterModel2_know (φ : EpistemicFormula α) :
    (kkCounterModel2 : EpistemicModel α) ⟨.know φ, trivial⟩ = kkTruth2 φ := rfl

/-- Satisfaction in `kkCounterModel2` agrees with `kkTruth2` on all formulas. -/
theorem satisfies_kkCounterModel2_iff (φ : EpistemicFormula α) :
    (kkCounterModel2 : EpistemicModel α).Satisfies φ ↔ kkTruth2 φ = true := by
  induction φ with
  | atom p => simp
  | neg ψ ih => simp [ih]
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | or ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp ψ χ ih₁ ih₂ =>
    cases h₁ : kkTruth2 ψ <;> cases h₂ : kkTruth2 χ <;> simp [ih₁, ih₂, h₁, h₂]
  | know ψ _ => simp

/-- Every propositional atom is false in `kkCounterModel2`. -/
@[grind .] theorem not_satisfies_kkCounterModel2_atom (p : α) :
    ¬ (kkCounterModel2 : EpistemicModel α).Satisfies (.atom p) := by
  simp

/-- In `kkCounterModel2`, $\mathrm{K}\varphi$ holds iff $\varphi$ holds. -/
theorem satisfies_kkCounterModel2_know (φ : EpistemicFormula α) :
    (kkCounterModel2 : EpistemicModel α).Satisfies φ.know ↔
      (kkCounterModel2 : EpistemicModel α).Satisfies φ := by
  rw [satisfies_know, kkCounterModel2_know, satisfies_kkCounterModel2_iff]

/-- Countermodel $\mathscr{N}_1$ validating all propositional atoms and satisfying
$\mathrm{K}\varphi$ iff $\mathscr{N}_2 \models \varphi$. -/
def kkCounterModel1 : EpistemicModel α :=
  ofAtomAndKnow (fun _ ↦ true) kkTruth2

/-- Definitional expansion of `EpistemicModel.kkCounterModel1`. -/
lemma kkCounterModel1_def :
    (kkCounterModel1 : EpistemicModel α) = ofAtomAndKnow (fun _ ↦ true) kkTruth2 := rfl

/-- Evaluating `kkCounterModel1` on a propositional atom returns `true`. -/
@[simp, grind =] theorem kkCounterModel1_atom (p : α) :
    (kkCounterModel1 : EpistemicModel α) ⟨.atom p, trivial⟩ = true := rfl

/-- Evaluating `kkCounterModel1` on a knowledge formula returns `kkTruth2 φ`. -/
@[simp, grind =] theorem kkCounterModel1_know (φ : EpistemicFormula α) :
    (kkCounterModel1 : EpistemicModel α) ⟨.know φ, trivial⟩ = kkTruth2 φ := rfl

/-- Every propositional atom is true in `kkCounterModel1`. -/
@[grind .] theorem satisfies_kkCounterModel1_atom (p : α) :
    (kkCounterModel1 : EpistemicModel α).Satisfies (.atom p) := by
  simp

/-- In `kkCounterModel1`, $\mathrm{K}\varphi$ holds iff `kkCounterModel2` satisfies $\varphi$. -/
theorem satisfies_kkCounterModel1_know (φ : EpistemicFormula α) :
    (kkCounterModel1 : EpistemicModel α).Satisfies φ.know ↔
      (kkCounterModel2 : EpistemicModel α).Satisfies φ := by
  rw [satisfies_know, kkCounterModel1_know, satisfies_kkCounterModel2_iff]

/-- The countermodel `kkCounterModel1` satisfies
$\mathbf{V} \cup \mathbf{K} \cup \mathbf{KK} \cup \{p\}$ for any atom `p`. -/
theorem satisfiesTheory_kkCounterModel1_union_atom (p : α) :
    (kkCounterModel1 : EpistemicModel α).SatisfiesTheory
      (EpistemicFormula.schemaV ∪ EpistemicFormula.schemaK ∪
        EpistemicFormula.schemaKK ∪ {EpistemicFormula.atom p}) := by
  rw [satisfiesTheory_union, satisfiesTheory_union, satisfiesTheory_union]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [satisfiesTheory_iff]
    intro φ hφ
    rcases EpistemicFormula.mem_schemaV_iff.mp hφ with ⟨ψ, hψ, rfl⟩
    rw [satisfies_kkCounterModel1_know]
    exact (EpistemicFormula.valid_iff_forall_satisfies ψ).mp hψ kkCounterModel2
  · rw [satisfiesTheory_iff]
    intro φ hφ
    rcases EpistemicFormula.mem_schemaK_iff.mp hφ with ⟨ψ, ρ, rfl⟩
    simp only [satisfies_imp, satisfies_kkCounterModel1_know]
    exact fun himp hψ ↦ himp hψ
  · rw [satisfiesTheory_iff]
    intro φ hφ
    rcases EpistemicFormula.mem_schemaKK_iff.mp hφ with ⟨ψ, rfl⟩
    simp only [satisfies_imp, satisfies_kkCounterModel1_know, satisfies_kkCounterModel2_know]
    exact id
  · rw [satisfiesTheory_singleton]
    exact satisfies_kkCounterModel1_atom p

private lemma not_satisfies_agentModel_kkCounterTheory_kk (p : α) :
    ¬ (agentModel
        (EpistemicFormula.schemaV ∪ EpistemicFormula.schemaK ∪
          EpistemicFormula.schemaKK ∪ {EpistemicFormula.atom p}) ∅).Satisfies
      ((EpistemicFormula.atom p).know.imp (EpistemicFormula.atom p).know.know) := by
  let T' : Set (EpistemicFormula α) :=
    EpistemicFormula.schemaV ∪ EpistemicFormula.schemaK ∪
      EpistemicFormula.schemaKK ∪ {EpistemicFormula.atom p}
  rw [satisfies_imp, satisfies_agentModel_know, satisfies_agentModel_know]
  intro himp
  have hp : EpistemicFormula.Entails T' (EpistemicFormula.atom p) :=
    EpistemicFormula.entails_of_mem (Set.mem_union_right _ rfl)
  have hkp : EpistemicFormula.Entails T' (EpistemicFormula.atom p).know := himp hp
  have hsat :=
    (EpistemicFormula.entails_iff T' (EpistemicFormula.atom p).know).mp hkp kkCounterModel1
      (satisfiesTheory_kkCounterModel1_union_atom p)
  rw [satisfies_kkCounterModel1_know] at hsat
  exact not_satisfies_kkCounterModel2_atom p hsat

end EpistemicModel

namespace EpistemicFormula

variable {α : Type u}

private lemma not_isGeneric_of_schemaKK_subset {T : Set (EpistemicFormula α)}
    (hKK : schemaKK ⊆ T) (hsub : T ⊆ schemaV ∪ schemaK ∪ schemaKK) [Nonempty α] :
    ¬ IsGeneric T := by
  let p : α := Classical.arbitrary α
  let T' : Set (EpistemicFormula α) := schemaV ∪ schemaK ∪ schemaKK ∪ {atom p}
  intro hgen
  have hsat := hgen.satisfiesTheory ∅ T' (hsub.trans Set.subset_union_left)
  have hmem : (atom p).know.imp (atom p).know.know ∈ T := hKK (mem_schemaKK (atom p))
  exact EpistemicModel.not_satisfies_agentModel_kkCounterTheory_kk p (hsat _ hmem)

/-- The theory $\mathbf{V} \cup \mathbf{K} \cup \mathbf{KK}$ fails to be generic whenever the
type of atoms is nonempty. -/
theorem not_isGeneric_schemaV_union_schemaK_union_schemaKK [Nonempty α] :
    ¬ IsGeneric (schemaV (α := α) ∪ schemaK ∪ schemaKK) :=
  not_isGeneric_of_schemaKK_subset Set.subset_union_right Set.Subset.rfl

/-- The theory $\mathbf{V} \cup \mathbf{KK}$ fails to be generic whenever the type of atoms is
nonempty. -/
theorem not_isGeneric_schemaV_union_schemaKK [Nonempty α] :
    ¬ IsGeneric (schemaV (α := α) ∪ schemaKK) :=
  not_isGeneric_of_schemaKK_subset Set.subset_union_right
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right)

/-- The theory $\mathbf{K} \cup \mathbf{KK}$ fails to be generic whenever the type of atoms is
nonempty. -/
theorem not_isGeneric_schemaK_union_schemaKK [Nonempty α] :
    ¬ IsGeneric (schemaK (α := α) ∪ schemaKK) :=
  not_isGeneric_of_schemaKK_subset Set.subset_union_right
    (Set.union_subset (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right)

/-- The theory $\mathbf{KK}$ alone fails to be generic whenever the type of atoms is nonempty. -/
theorem not_isGeneric_schemaKK [Nonempty α] :
    ¬ IsGeneric (schemaKK (α := α)) :=
  not_isGeneric_of_schemaKK_subset Set.Subset.rfl Set.subset_union_right

/-- Not every closed generic theory is generic when the type of atoms is nonempty. -/
theorem exists_isClosedGeneric_not_isGeneric [Nonempty α] :
    ∃ T : Set (EpistemicFormula α), IsClosedGeneric T ∧ ¬ IsGeneric T :=
  ⟨schemaV ∪ schemaK ∪ schemaKK,
    isClosedGeneric_schemaV_union_schemaK_union_schemaKK,
    not_isGeneric_schemaV_union_schemaK_union_schemaKK⟩

end EpistemicFormula

/-! ### Non-Closed-Genericity of $\mathbf{V} \cup \mathbf{KK}$ with Two Distinct Atoms -/

namespace EpistemicModel

variable {α : Type u}

/-- Auxiliary countermodel $\mathscr{N}_2$ for $\mathbf{V} \cup \mathbf{KK}$, falsifying every
atom and satisfying $\mathrm{K}\varphi \leftrightarrow \varphi$. -/
def vkkCounterModel2 : EpistemicModel α :=
  kkCounterModel2

/-- Definitional expansion of `EpistemicModel.vkkCounterModel2`. -/
lemma vkkCounterModel2_def : (vkkCounterModel2 : EpistemicModel α) = kkCounterModel2 := rfl

/-- Every propositional atom is false in `vkkCounterModel2`. -/
@[grind .] theorem not_satisfies_vkkCounterModel2_atom (p : α) :
    ¬ (vkkCounterModel2 : EpistemicModel α).Satisfies (.atom p) :=
  not_satisfies_kkCounterModel2_atom p

/-- In `vkkCounterModel2`, $\mathrm{K}\varphi$ holds iff $\varphi$ holds. -/
theorem satisfies_vkkCounterModel2_know (φ : EpistemicFormula α) :
    (vkkCounterModel2 : EpistemicModel α).Satisfies φ.know ↔
      (vkkCounterModel2 : EpistemicModel α).Satisfies φ :=
  satisfies_kkCounterModel2_know φ

/-- In `vkkCounterModel2`, iterated knowledge $\mathrm{K}^n \varphi$ holds iff $\varphi$ holds. -/
theorem satisfies_vkkCounterModel2_iterKnow (n : ℕ) (φ : EpistemicFormula α) :
    (vkkCounterModel2 : EpistemicModel α).Satisfies (EpistemicFormula.iterKnow n φ) ↔
      (vkkCounterModel2 : EpistemicModel α).Satisfies φ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [EpistemicFormula.iterKnow_succ, satisfies_vkkCounterModel2_know, ih]

/-- Countermodel $\mathscr{N}_1$ for an atom `p`, validating every atom and satisfying
$\mathrm{K}\varphi$ iff `vkkCounterModel2` satisfies $\varphi$ or $\varphi = \mathrm{K}^n p$ for
some $n \in \mathbb{N}$. -/
noncomputable def vkkCounterModel1 (p : α) : EpistemicModel α :=
  ofAtomAndKnow (fun _ ↦ true)
    (fun φ ↦
      @decide ((vkkCounterModel2 : EpistemicModel α).Satisfies φ ∨
          ∃ n : ℕ, φ = EpistemicFormula.iterKnow n (.atom p))
        (Classical.propDecidable _))

/-- Definitional expansion of `EpistemicModel.vkkCounterModel1`. -/
lemma vkkCounterModel1_def (p : α) :
    vkkCounterModel1 p =
      ofAtomAndKnow (fun _ ↦ true)
        (fun φ ↦
          @decide ((vkkCounterModel2 : EpistemicModel α).Satisfies φ ∨
              ∃ n : ℕ, φ = EpistemicFormula.iterKnow n (.atom p))
            (Classical.propDecidable _)) := rfl

/-- Evaluating `vkkCounterModel1 p` on any propositional atom returns `true`. -/
@[simp, grind =] theorem vkkCounterModel1_atom (p a : α) :
    vkkCounterModel1 p ⟨.atom a, trivial⟩ = true := rfl

/-- Evaluating `vkkCounterModel1 p` on a knowledge formula decides the disjunctive condition. -/
@[simp, grind =] theorem vkkCounterModel1_know (p : α) (φ : EpistemicFormula α) :
    vkkCounterModel1 p ⟨.know φ, trivial⟩ =
      @decide ((vkkCounterModel2 : EpistemicModel α).Satisfies φ ∨
          ∃ n : ℕ, φ = EpistemicFormula.iterKnow n (.atom p))
        (Classical.propDecidable _) := rfl

/-- Every propositional atom is true in `vkkCounterModel1 p`. -/
@[grind .] theorem satisfies_vkkCounterModel1_atom (p a : α) :
    (vkkCounterModel1 p).Satisfies (.atom a) := by
  simp

/-- In `vkkCounterModel1 p`, $\mathrm{K}\varphi$ holds iff `vkkCounterModel2` satisfies $\varphi$
or $\varphi = \mathrm{K}^n p$ for some $n \in \mathbb{N}$. -/
theorem satisfies_vkkCounterModel1_know (p : α) (φ : EpistemicFormula α) :
    (vkkCounterModel1 p).Satisfies φ.know ↔
      (vkkCounterModel2 : EpistemicModel α).Satisfies φ ∨
        ∃ n : ℕ, φ = EpistemicFormula.iterKnow n (.atom p) := by
  rw [satisfies_know, vkkCounterModel1_know]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The countermodel `vkkCounterModel1 p` satisfies the knowledge closure of
$\mathbf{V} \cup \mathbf{KK} \cup \{p \rightarrow q, p\}$. -/
theorem satisfiesTheory_vkkCounterModel1_knowClosure (p q : α) :
    (vkkCounterModel1 p).SatisfiesTheory
      (EpistemicFormula.knowClosure
        (EpistemicFormula.schemaV ∪ EpistemicFormula.schemaKK ∪
          {(EpistemicFormula.atom p).imp (.atom q), .atom p})) := by
  rw [satisfiesTheory_iff]
  intro χ hχ
  rcases EpistemicFormula.mem_knowClosure_iff_iterKnow.mp hχ with ⟨n, φ, hφ, rfl⟩
  clear hχ
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with ((hV | hKK) | (rfl | rfl))
  · rcases EpistemicFormula.mem_schemaV_iff.mp hV with ⟨ψ, hψ, rfl⟩
    have heq : EpistemicFormula.iterKnow n ψ.know =
        (EpistemicFormula.iterKnow n ψ).know := by
      induction n with
      | zero => rfl
      | succ m ih => rw [EpistemicFormula.iterKnow_succ, ih, EpistemicFormula.iterKnow_succ]
    rw [heq, satisfies_vkkCounterModel1_know]
    left
    rw [satisfies_vkkCounterModel2_iterKnow]
    exact (EpistemicFormula.valid_iff_forall_satisfies ψ).mp hψ vkkCounterModel2
  · rcases EpistemicFormula.mem_schemaKK_iff.mp hKK with ⟨ρ, rfl⟩
    cases n with
    | zero =>
      simp only [EpistemicFormula.iterKnow_zero, satisfies_imp, satisfies_vkkCounterModel1_know]
      rintro (hρ | ⟨m, rfl⟩)
      · left
        exact (satisfies_vkkCounterModel2_know ρ).mpr hρ
      · right
        exact ⟨m + 1, rfl⟩
    | succ m =>
      rw [EpistemicFormula.iterKnow_succ, satisfies_vkkCounterModel1_know]
      left
      rw [satisfies_vkkCounterModel2_iterKnow, satisfies_imp, satisfies_vkkCounterModel2_know,
        satisfies_vkkCounterModel2_know, satisfies_vkkCounterModel2_know]
      exact id
  · cases n with
    | zero =>
      simp
    | succ m =>
      rw [EpistemicFormula.iterKnow_succ, satisfies_vkkCounterModel1_know]
      left
      rw [satisfies_vkkCounterModel2_iterKnow, satisfies_imp]
      intro hp
      exact False.elim (not_satisfies_vkkCounterModel2_atom p hp)
  · cases n with
    | zero =>
      exact satisfies_vkkCounterModel1_atom p p
    | succ m =>
      rw [EpistemicFormula.iterKnow_succ, satisfies_vkkCounterModel1_know]
      exact Or.inr ⟨m, rfl⟩

end EpistemicModel

namespace EpistemicFormula

variable {α : Type u}

/-- If there exist distinct propositional atoms `p ≠ q`, then $\mathbf{V} \cup \mathbf{KK}$ is
not closed generic. -/
theorem not_isClosedGeneric_schemaV_union_schemaKK_of_ne {p q : α} (hpq : p ≠ q) :
    ¬ IsClosedGeneric (schemaV (α := α) ∪ schemaKK) := by
  let T' : Set (EpistemicFormula α) :=
    knowClosure (schemaV ∪ schemaKK ∪ {(atom p).imp (.atom q), .atom p})
  intro hcgen
  have hsub : schemaV ∪ schemaKK ⊆ T' :=
    Set.subset_union_left.trans (subset_knowClosure _)
  have hsat := hcgen.satisfiesTheory ∅ T' (isClosed_knowClosure _) hsub
  have hmem : (atom q).know.imp (atom q).know.know ∈ schemaV ∪ schemaKK :=
    Or.inr (mem_schemaKK (.atom q))
  have hkk := hsat _ hmem
  rw [EpistemicModel.satisfies_imp, EpistemicModel.satisfies_agentModel_know,
    EpistemicModel.satisfies_agentModel_know] at hkk
  have hq : Entails T' (atom q) := by
    have hpqEnt : Entails T' ((atom p).imp (atom q)) :=
      entails_of_mem (subset_knowClosure _ (Or.inr (Or.inl rfl)))
    have hpEnt : Entails T' (atom p) :=
      entails_of_mem (subset_knowClosure _ (Or.inr (Or.inr rfl)))
    exact hpqEnt.mp hpEnt
  have hkq : Entails T' (atom q).know := hkk hq
  have hsat1 := (entails_iff T' (atom q).know).mp hkq (EpistemicModel.vkkCounterModel1 p)
    (EpistemicModel.satisfiesTheory_vkkCounterModel1_knowClosure p q)
  rw [EpistemicModel.satisfies_vkkCounterModel1_know] at hsat1
  rcases hsat1 with hbad | ⟨n, heq⟩
  · exact EpistemicModel.not_satisfies_vkkCounterModel2_atom q hbad
  · cases n with
    | zero =>
      cases heq
      exact hpq rfl
    | succ m =>
      nomatch heq

/-- If $\mathbf{V} \cup \mathbf{KK}$ is closed generic, then there is at most one propositional
atom. -/
theorem subsingleton_of_isClosedGeneric_schemaV_union_schemaKK
    (h : IsClosedGeneric (schemaV (α := α) ∪ schemaKK)) : Subsingleton α :=
  ⟨fun _ _ ↦ by_contra fun hpq ↦ not_isClosedGeneric_schemaV_union_schemaKK_of_ne hpq h⟩

end EpistemicFormula

/-! ### Non-Closed-Genericity of $\mathbf{K} \cup \mathbf{KK}$ and $\mathbf{KK}$ -/

namespace EpistemicFormula

variable {α : Type u}

/-- A formula is bad for atom `p` if it is an implication chain
$\varphi_1 \rightarrow \cdots \rightarrow \varphi_n \rightarrow (p \vee \neg p)$ (including
$p \vee \neg p$ when the list of antecedents is empty). -/
def IsBadFormula (p : α) (φ : EpistemicFormula α) : Prop :=
  ∃ l : List (EpistemicFormula α), φ = impChain l ((atom p).or (atom p).neg)

/-- Definitional expansion of `EpistemicFormula.IsBadFormula`. -/
lemma isBadFormula_def (p : α) (φ : EpistemicFormula α) :
    IsBadFormula p φ =
      ∃ l : List (EpistemicFormula α), φ = impChain l ((atom p).or (atom p).neg) := rfl

/-- Characterization of `EpistemicFormula.IsBadFormula`. -/
@[simp, grind =] theorem isBadFormula_iff (p : α) (φ : EpistemicFormula α) :
    IsBadFormula p φ ↔
      ∃ l : List (EpistemicFormula α), φ = impChain l ((atom p).or (atom p).neg) := Iff.rfl

/-- The excluded-middle disjunction $p \vee \neg p$ is bad for `p`. -/
theorem isBadFormula_or_neg (p : α) : IsBadFormula p ((atom p).or (atom p).neg) :=
  ⟨[], rfl⟩

/-- Prepending any antecedent preserves badness for `p`. -/
theorem IsBadFormula.imp (ψ : EpistemicFormula α) {p : α} {ρ : EpistemicFormula α}
    (h : IsBadFormula p ρ) : IsBadFormula p (ψ.imp ρ) := by
  rcases h with ⟨l, rfl⟩
  exact ⟨ψ :: l, rfl⟩

/-- If an implication `ψ.imp ρ` is bad for `p`, then its consequent `ρ` is bad for `p`. -/
theorem IsBadFormula.of_imp {p : α} {ψ ρ : EpistemicFormula α}
    (h : IsBadFormula p (ψ.imp ρ)) : IsBadFormula p ρ := by
  rcases h with ⟨l, heq⟩
  cases l with
  | nil => nomatch heq
  | cons χ l =>
    cases heq
    exact ⟨l, rfl⟩

/-- No knowledge formula $\mathrm{K}\varphi$ is bad for `p`. -/
@[grind .] theorem not_isBadFormula_know (p : α) (φ : EpistemicFormula α) :
    ¬ IsBadFormula p φ.know := by
  rintro ⟨l, heq⟩
  cases l with
  | nil => nomatch heq
  | cons χ l => nomatch heq

end EpistemicFormula

namespace EpistemicModel

variable {α : Type u}

/-- Countermodel $\mathscr{N}$ for an atom `p`, validating every propositional atom and
satisfying $\mathrm{K}\varphi$ iff $\varphi$ is not bad for `p`. -/
noncomputable def kukkCounterModel (p : α) : EpistemicModel α :=
  ofAtomAndKnow (fun _ ↦ true)
    (fun φ ↦ @decide (¬ EpistemicFormula.IsBadFormula p φ) (Classical.propDecidable _))

/-- Definitional expansion of `EpistemicModel.kukkCounterModel`. -/
lemma kukkCounterModel_def (p : α) :
    kukkCounterModel p =
      ofAtomAndKnow (fun _ ↦ true)
        (fun φ ↦ @decide (¬ EpistemicFormula.IsBadFormula p φ) (Classical.propDecidable _)) := rfl

/-- Evaluating `kukkCounterModel p` on any propositional atom returns `true`. -/
@[simp, grind =] theorem kukkCounterModel_atom (p a : α) :
    kukkCounterModel p ⟨.atom a, trivial⟩ = true := rfl

/-- Evaluating `kukkCounterModel p` on a knowledge formula decides `¬ IsBadFormula p φ`. -/
@[simp, grind =] theorem kukkCounterModel_know (p : α) (φ : EpistemicFormula α) :
    kukkCounterModel p ⟨.know φ, trivial⟩ =
      @decide (¬ EpistemicFormula.IsBadFormula p φ) (Classical.propDecidable _) := rfl

/-- Every propositional atom is true in `kukkCounterModel p`. -/
@[grind .] theorem satisfies_kukkCounterModel_atom (p a : α) :
    (kukkCounterModel p).Satisfies (.atom a) := by
  simp

/-- In `kukkCounterModel p`, $\mathrm{K}\varphi$ holds iff $\varphi$ is not bad for `p`. -/
theorem satisfies_kukkCounterModel_know (p : α) (φ : EpistemicFormula α) :
    (kukkCounterModel p).Satisfies φ.know ↔ ¬ EpistemicFormula.IsBadFormula p φ := by
  rw [satisfies_know, kukkCounterModel_know]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma not_isBadFormula_of_mem_schemaK_union_schemaKK (p : α)
    {φ : EpistemicFormula α} (hφ : φ ∈ EpistemicFormula.schemaK ∪ EpistemicFormula.schemaKK) :
    ¬ EpistemicFormula.IsBadFormula p φ := by
  rcases hφ with hK | hKK
  · rcases EpistemicFormula.mem_schemaK_iff.mp hK with ⟨ψ, ρ, rfl⟩
    intro hbad
    exact EpistemicFormula.not_isBadFormula_know p ρ hbad.of_imp.of_imp
  · rcases EpistemicFormula.mem_schemaKK_iff.mp hKK with ⟨ψ, rfl⟩
    intro hbad
    exact EpistemicFormula.not_isBadFormula_know p ψ.know hbad.of_imp

/-- The countermodel `kukkCounterModel p` satisfies the knowledge closure of
$\mathbf{K} \cup \mathbf{KK}$. -/
theorem satisfiesTheory_kukkCounterModel_knowClosure (p : α) :
    (kukkCounterModel p).SatisfiesTheory
      (EpistemicFormula.knowClosure (EpistemicFormula.schemaK ∪ EpistemicFormula.schemaKK)) := by
  rw [satisfiesTheory_iff]
  intro χ hχ
  rcases EpistemicFormula.mem_knowClosure_iff_iterKnow.mp hχ with ⟨n, φ, hφ, rfl⟩
  cases n with
  | zero =>
    rw [EpistemicFormula.iterKnow_zero]
    rcases hφ with hK | hKK
    · rcases EpistemicFormula.mem_schemaK_iff.mp hK with ⟨ψ, ρ, rfl⟩
      simp only [satisfies_imp, satisfies_kukkCounterModel_know]
      intro himp _ hbad
      exact himp (hbad.imp ψ)
    · rcases EpistemicFormula.mem_schemaKK_iff.mp hKK with ⟨ψ, rfl⟩
      simp only [satisfies_imp, satisfies_kukkCounterModel_know]
      intro _
      exact EpistemicFormula.not_isBadFormula_know p ψ
  | succ m =>
    cases m with
    | zero =>
      rw [EpistemicFormula.iterKnow_one, satisfies_kukkCounterModel_know]
      exact not_isBadFormula_of_mem_schemaK_union_schemaKK p hφ
    | succ k =>
      rw [EpistemicFormula.iterKnow_succ, satisfies_kukkCounterModel_know]
      exact EpistemicFormula.not_isBadFormula_know p (EpistemicFormula.iterKnow k φ)

end EpistemicModel

namespace EpistemicFormula

variable {α : Type u}

private lemma valid_or_neg (φ : EpistemicFormula α) : (φ.or φ.neg).Valid := by
  rw [valid_iff_forall_satisfies]
  intro M
  simp only [EpistemicModel.satisfies_or, EpistemicModel.satisfies_neg]
  exact Classical.em _

private lemma not_isClosedGeneric_of_schemaKK_subset_knowClosure_schemaK_union_schemaKK
    {T : Set (EpistemicFormula α)} (hKK : schemaKK ⊆ T)
    (hsub : T ⊆ schemaK ∪ schemaKK) [Nonempty α] :
    ¬ IsClosedGeneric T := by
  let p : α := Classical.arbitrary α
  let T' : Set (EpistemicFormula α) := knowClosure (schemaK ∪ schemaKK)
  let ψ : EpistemicFormula α := (atom p).or (atom p).neg
  intro hcgen
  have hsat := hcgen.satisfiesTheory ∅ T' (isClosed_knowClosure _)
    (hsub.trans (subset_knowClosure _))
  have hmem : ψ.know.imp ψ.know.know ∈ T := hKK (mem_schemaKK ψ)
  have hkk := hsat _ hmem
  rw [EpistemicModel.satisfies_imp, EpistemicModel.satisfies_agentModel_know,
    EpistemicModel.satisfies_agentModel_know] at hkk
  have hkψ : Entails T' ψ.know := hkk ((valid_or_neg (atom p)).entails T')
  have hsatk := (entails_iff T' ψ.know).mp hkψ (EpistemicModel.kukkCounterModel p)
    (EpistemicModel.satisfiesTheory_kukkCounterModel_knowClosure p)
  rw [EpistemicModel.satisfies_kukkCounterModel_know] at hsatk
  exact hsatk (isBadFormula_or_neg p)

/-- The theory $\mathbf{K} \cup \mathbf{KK}$ is not closed generic whenever the type of atoms is
nonempty. -/
theorem not_isClosedGeneric_schemaK_union_schemaKK [Nonempty α] :
    ¬ IsClosedGeneric (schemaK (α := α) ∪ schemaKK) :=
  not_isClosedGeneric_of_schemaKK_subset_knowClosure_schemaK_union_schemaKK
    Set.subset_union_right Set.Subset.rfl

/-- The theory $\mathbf{KK}$ alone is not closed generic whenever the type of atoms is
nonempty. -/
theorem not_isClosedGeneric_schemaKK [Nonempty α] :
    ¬ IsClosedGeneric (schemaKK (α := α)) :=
  not_isClosedGeneric_of_schemaKK_subset_knowClosure_schemaK_union_schemaKK
    Set.Subset.rfl Set.subset_union_right

end EpistemicFormula

end Papers.arxiv_2307_05053

end
