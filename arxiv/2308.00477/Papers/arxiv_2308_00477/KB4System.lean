module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Goubault, Roman Kniazev, Jérémy
   Ledent, "A many-sorted epistemic logic for chromatic hypergraphs", arXiv:2308.00477 (v1),
   https://arxiv.org/abs/2308.00477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import PaperLib.Logic.NeighborhoodModal.Syntax
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2308_00477.PartialFrames
import Mathlib.Order.Zorn

/-!
# Hilbert Axiomatics, Soundness, and Completeness of `KB4_n + NE`

This module formalizes the Hilbert proof system, soundness, consistency, and canonical-model
completeness of $\mathsf{KB4}_n + \mathsf{NE}$ (Section 3 and Section 4.2 of Éric Goubault, Roman
Kniazev, and Jérémy Ledent, *A many-sorted epistemic logic for chromatic hypergraphs*,
`arXiv:2308.00477v1`), over `MultiModal.Formula` and `PartialEpistemicModel` under standard Lean
axioms:
1. **Modal axioms and Hilbert system**: `axiomB` ($\mathsf{B}_a$), `axiomNE` ($\mathsf{NE}$),
   and `KB4NEProvable` ($\vdash_{\mathsf{KB4}_n + \mathsf{NE}}$) with axioms $\mathsf{K}$,
   $\mathsf{B}$, $\mathsf{4}$, and $\mathsf{NE}$.
2. **Soundness and consistency**: `KB4NEProvable.sound`, `KB4NEProvable.validInAllModels`,
   `not_kb4NEProvable_bot` (for `[Nonempty A]`), and `kb4NEProvable_bot_of_isEmpty`.
3. **MCS, Lindenbaum, and completeness**: `KB4NEDerives`, `IsKB4NEConsistent`, `IsKB4NEMCS`,
   `KB4NEMCS`, `exists_kb4nemcs_superset`, `kb4NECanonicalFrame`, `kb4NECanonicalModel`,
   `kb4NECanonicalModel_satisfies_iff`, `kb4NEProvable_of_validInAllModels`, and
   `kb4NEProvable_iff_validInAllModels`.

## Main declarations
- `Papers.arxiv_2308_00477.axiomB`, `axiomNE`, `KB4NEProvable`, `kb4NEProvable_axiomNE_univ`
- `Papers.arxiv_2308_00477.KB4NEProvable.sound`, `KB4NEProvable.validInAllModels`,
  `not_kb4NEProvable_bot`, `kb4NEProvable_bot_of_isEmpty`
- `Papers.arxiv_2308_00477.KB4NEDerives`, `IsKB4NEConsistent`, `IsKB4NEMCS`, `KB4NEMCS`,
  `exists_kb4nemcs_superset`, `isKB4NEConsistent_empty`, `nonempty_kb4nemcs`
- `Papers.arxiv_2308_00477.kb4NECanonicalRel`, `kb4NECanonicalFrame`, `kb4NECanonicalModel`,
  `kb4NECanonicalModel_satisfies_iff`, `kb4NEProvable_of_validInAllModels`,
  `kb4NEProvable_iff_validInAllModels`

## Source correspondence
- Section 3 & Section 4.2, $\mathsf{KB4}_n + \mathsf{NE}$ axiomatics ↔ `axiomB`, `axiomNE`,
  `KB4NEProvable`, `kb4NEProvable_axiomNE_univ`
- Section 4.2, soundness onto partial epistemic models ↔ `KB4NEProvable.sound`,
  `KB4NEProvable.validInAllModels`, `not_kb4NEProvable_bot`, `kb4NEProvable_bot_of_isEmpty`
- Section 4.2, Theorem 29 proof (`arxiv.tex:929–937`) ↔ `KB4NEDerives`, `IsKB4NEConsistent`,
  `IsKB4NEMCS`, `KB4NEMCS`, `exists_kb4nemcs_superset`, `kb4NECanonicalFrame`,
  `kb4NECanonicalModel`, `kb4NECanonicalModel_satisfies_iff`,
  `kb4NEProvable_of_validInAllModels`, `kb4NEProvable_iff_validInAllModels`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2308_00477

universe u v w₂

variable {A : Type u} {ApE : Type w₂}

/-! ### Propositional List Helpers -/

/-- Propositional evaluation of a finite conjunction `MultiModal.Formula.conjList l`. -/
theorem propEval_conjList (v : MultiModal.Formula A ApE → Prop)
    (l : List (MultiModal.Formula A ApE)) :
    (MultiModal.Formula.conjList l).propEval v ↔ ∀ φ ∈ l, φ.propEval v := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Propositional evaluation of a finite disjunction `MultiModal.Formula.disjList l`. -/
theorem propEval_disjList (v : MultiModal.Formula A ApE → Prop)
    (l : List (MultiModal.Formula A ApE)) :
    (MultiModal.Formula.disjList l).propEval v ↔ ∃ φ ∈ l, φ.propEval v := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-! ### Modal Axioms and Hilbert System `KB4NEProvable` -/

/-- Symmetry modal axiom schema $\mathsf{B}_a(\varphi) := \varphi \to \Box_a \Diamond_a \varphi$. -/
def axiomB (a : A) (φ : MultiModal.Formula A ApE) : MultiModal.Formula A ApE :=
  φ.imp (.box a (.dia a φ))

/-- Definitional expansion of `axiomB`. -/
lemma axiomB_def (a : A) (φ : MultiModal.Formula A ApE) :
    axiomB a φ = φ.imp (.box a (.dia a φ)) := axiomB.eq_def a φ

/-- Non-emptiness axiom $\mathsf{NE} := \bigvee_{a \in \text{agents}} \neg \Box_a \bot$. -/
def axiomNE (agents : List A) : MultiModal.Formula A ApE :=
  MultiModal.Formula.disjList (agents.map fun a => .neg (.box a .bot))

/-- Definitional expansion of `axiomNE`. -/
lemma axiomNE_def (agents : List A) :
    (axiomNE agents : MultiModal.Formula A ApE) =
      MultiModal.Formula.disjList (agents.map fun a => .neg (.box a .bot)) :=
  axiomNE.eq_def agents

/-- Hilbert derivability judgment $\vdash_{\mathsf{KB4}_n + \mathsf{NE}} \varphi$ over
`MultiModal.Formula A ApE`. -/
inductive KB4NEProvable {A : Type u} {ApE : Type w₂} : MultiModal.Formula A ApE → Prop
  /-- Classical propositional tautologies. -/
  | taut {φ : MultiModal.Formula A ApE} : φ.IsPropositionalTautology → KB4NEProvable φ
  /-- Modus ponens. -/
  | mp {φ ψ : MultiModal.Formula A ApE} :
      KB4NEProvable (φ.imp ψ) → KB4NEProvable φ → KB4NEProvable ψ
  /-- Necessitation rule for agent `a`. -/
  | nec (a : A) {φ : MultiModal.Formula A ApE} :
      KB4NEProvable φ → KB4NEProvable (.box a φ)
  /-- Distribution axiom $\mathsf{K}_a$. -/
  | ax_K (a : A) (φ ψ : MultiModal.Formula A ApE) :
      KB4NEProvable (MultiModal.Formula.axiomK a φ ψ)
  /-- Symmetry axiom $\mathsf{B}_a$. -/
  | ax_B (a : A) (φ : MultiModal.Formula A ApE) : KB4NEProvable (axiomB a φ)
  /-- Positive introspection axiom $\mathsf{4}_a$. -/
  | ax_four (a : A) (φ : MultiModal.Formula A ApE) :
      KB4NEProvable (MultiModal.Formula.axiomFour a φ)
  /-- Non-emptiness axiom $\mathsf{NE}$ over any covering list of agents. -/
  | ax_ne (agents : List A) (hcover : ∀ a : A, a ∈ agents) :
      KB4NEProvable (axiomNE agents)

/-- The non-emptiness axiom instantiated at `Finset.univ.toList` for finite agent types. -/
theorem kb4NEProvable_axiomNE_univ [Fintype A] :
    KB4NEProvable (A := A) (ApE := ApE) (axiomNE (Finset.univ : Finset A).toList) :=
  KB4NEProvable.ax_ne _ fun a => Finset.mem_toList.2 (Finset.mem_univ a)

/-! ### Soundness, Consistency, and Empty-Agent Behavior -/

/-- Pointwise soundness of $\mathsf{KB4}_n + \mathsf{NE}$ with respect to partial epistemic
models: every derivable formula holds at every world of every `PartialEpistemicModel`. -/
theorem KB4NEProvable.sound {φ : MultiModal.Formula A ApE} (h : KB4NEProvable φ)
    (M : PartialEpistemicModel.{u, v, w₂} A ApE) (w : M.World) : M.satisfies w φ := by
  induction h generalizing w with
  | taut htaut => exact M.satisfies_of_isPropositionalTautology htaut
  | mp _ _ ih₁ ih₂ => exact (M.satisfies_imp_iff w _ _).1 (ih₁ w) (ih₂ w)
  | nec a _ ih => exact (M.satisfies_box_iff w a _).2 fun w' _ => ih w'
  | ax_K a φ ψ =>
    rw [MultiModal.Formula.axiomK_def]
    simp only [PartialEpistemicModel.satisfies_imp_iff, PartialEpistemicModel.satisfies_box_iff]
    exact fun h₁ h₂ w' hw' => h₁ w' hw' (h₂ w' hw')
  | ax_B a φ =>
    rw [axiomB_def]
    simp only [PartialEpistemicModel.satisfies_imp_iff, PartialEpistemicModel.satisfies_box_iff,
      PartialEpistemicModel.satisfies_dia_iff]
    exact fun hφ w' hw' => ⟨w, M.rel_symm a hw', hφ⟩
  | ax_four a φ =>
    rw [MultiModal.Formula.axiomFour_def]
    simp only [PartialEpistemicModel.satisfies_imp_iff, PartialEpistemicModel.satisfies_box_iff]
    exact fun hbox w₁ hw₁ w₂ hw₂ => hbox w₂ (M.rel_trans a hw₁ hw₂)
  | ax_ne agents hcover =>
    rw [axiomNE_def, PartialEpistemicModel.satisfies_disjList_iff]
    rcases M.exists_rel_self w with ⟨a, ha⟩
    refine ⟨.neg (.box a .bot), List.mem_map.2 ⟨a, hcover a, rfl⟩, ?_⟩
    simp only [PartialEpistemicModel.satisfies_neg_iff, PartialEpistemicModel.satisfies_box_iff,
      PartialEpistemicModel.satisfies_bot_iff, not_forall]
    exact ⟨w, ha, fun hbot => hbot⟩

/-- Global soundness of $\mathsf{KB4}_n + \mathsf{NE}$ across all partial epistemic models. -/
theorem KB4NEProvable.validInAllModels {φ : MultiModal.Formula A ApE} (h : KB4NEProvable φ) :
    PartialEpistemicModel.ValidInAllModels.{u, v, w₂} φ :=
  (PartialEpistemicModel.validInAllModels_iff φ).2 fun M w => h.sound M w

private def unitPartialEpistemicModel [Nonempty A] :
    PartialEpistemicModel.{u, 0, w₂} A ApE where
  World := Unit
  setRel _ := Set.univ
  rel_symm _ {_ _} _ := trivial
  rel_trans _ {_ _ _} _ _ := trivial
  exists_rel_self _ := ⟨Classical.arbitrary A, trivial⟩
  valWorld _ := ∅

/-- Non-vacuity and syntactic consistency of $\mathsf{KB4}_n + \mathsf{NE}$ whenever `A` is
nonempty. -/
theorem not_kb4NEProvable_bot [Nonempty A] :
    ¬ KB4NEProvable (A := A) (ApE := ApE) .bot :=
  fun h => (unitPartialEpistemicModel.satisfies_bot_iff ()).1
    (h.sound unitPartialEpistemicModel ())

/-- When the agent type `A` is empty, $\bot$ is derivable from `ax_ne []`. -/
theorem kb4NEProvable_bot_of_isEmpty [IsEmpty A] :
    KB4NEProvable (A := A) (ApE := ApE) .bot := by
  have h := KB4NEProvable.ax_ne (A := A) (ApE := ApE) [] isEmptyElim
  rwa [axiomNE_def, List.map_nil, MultiModal.Formula.disjList_nil] at h

/-! ### Derived Rules, Syntactic Consequence, and Maximal Consistent Sets -/

/-- Syntactic consequence $\Gamma \vdash_{\mathsf{KB4}_n + \mathsf{NE}} \varphi$ from a set of
multimodal formulas $\Gamma$. -/
def KB4NEDerives {A : Type u} {ApE : Type w₂}
    (Γ : Set (MultiModal.Formula A ApE)) (φ : MultiModal.Formula A ApE) : Prop :=
  ∃ l : List (MultiModal.Formula A ApE),
    (∀ ψ ∈ l, ψ ∈ Γ) ∧ KB4NEProvable ((MultiModal.Formula.conjList l).imp φ)

/-- Definitional expansion of `KB4NEDerives`. -/
lemma kb4NEDerives_def (Γ : Set (MultiModal.Formula A ApE)) (φ : MultiModal.Formula A ApE) :
    KB4NEDerives Γ φ = ∃ l : List (MultiModal.Formula A ApE),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ KB4NEProvable ((MultiModal.Formula.conjList l).imp φ) :=
  KB4NEDerives.eq_def Γ φ

/-- Characterization of `KB4NEDerives`. -/
@[simp, grind =] theorem kb4NEDerives_iff (Γ : Set (MultiModal.Formula A ApE))
    (φ : MultiModal.Formula A ApE) :
    KB4NEDerives Γ φ ↔ ∃ l : List (MultiModal.Formula A ApE),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ KB4NEProvable ((MultiModal.Formula.conjList l).imp φ) :=
  Iff.rfl

/-- Consistency of a formula set $\Gamma$ in $\mathsf{KB4}_n + \mathsf{NE}$:
$\Gamma \not\vdash_{\mathsf{KB4}_n + \mathsf{NE}} \bot$. -/
def IsKB4NEConsistent {A : Type u} {ApE : Type w₂}
    (Γ : Set (MultiModal.Formula A ApE)) : Prop :=
  ¬ KB4NEDerives Γ .bot

/-- Definitional expansion of `IsKB4NEConsistent`. -/
lemma isKB4NEConsistent_def (Γ : Set (MultiModal.Formula A ApE)) :
    IsKB4NEConsistent Γ = ¬ KB4NEDerives Γ .bot := IsKB4NEConsistent.eq_def Γ

/-- Characterization of `IsKB4NEConsistent`. -/
@[simp, grind =] theorem isKB4NEConsistent_iff (Γ : Set (MultiModal.Formula A ApE)) :
    IsKB4NEConsistent Γ ↔ ¬ KB4NEDerives Γ .bot := Iff.rfl

/-- A set $\Gamma$ is a maximal consistent set (MCS) in $\mathsf{KB4}_n + \mathsf{NE}$ when it is
consistent and admits no proper consistent superset. -/
def IsKB4NEMCS {A : Type u} {ApE : Type w₂} (Γ : Set (MultiModal.Formula A ApE)) : Prop :=
  IsKB4NEConsistent Γ ∧
    ∀ Δ : Set (MultiModal.Formula A ApE), IsKB4NEConsistent Δ → Γ ⊆ Δ → Δ = Γ

/-- Definitional expansion of `IsKB4NEMCS`. -/
lemma isKB4NEMCS_def (Γ : Set (MultiModal.Formula A ApE)) :
    IsKB4NEMCS Γ = (IsKB4NEConsistent Γ ∧
      ∀ Δ : Set (MultiModal.Formula A ApE), IsKB4NEConsistent Δ → Γ ⊆ Δ → Δ = Γ) :=
  IsKB4NEMCS.eq_def Γ

/-- Characterization of `IsKB4NEMCS`. -/
@[simp, grind =] theorem isKB4NEMCS_iff (Γ : Set (MultiModal.Formula A ApE)) :
    IsKB4NEMCS Γ ↔ IsKB4NEConsistent Γ ∧
      ∀ Δ : Set (MultiModal.Formula A ApE), IsKB4NEConsistent Δ → Γ ⊆ Δ → Δ = Γ :=
  Iff.rfl

/-- Bundled maximal consistent sets of $\mathsf{KB4}_n + \mathsf{NE}$. -/
@[ext]
structure KB4NEMCS (A : Type u) (ApE : Type w₂) : Type (max u w₂) where
  /-- The underlying set of formulas. -/
  carrier : Set (MultiModal.Formula A ApE)
  /-- Proof that `carrier` is a maximal consistent set. -/
  isMCS : IsKB4NEMCS carrier

private theorem kb4NEProvable_top : KB4NEProvable (.top : MultiModal.Formula A ApE) :=
  KB4NEProvable.taut fun _ => by simp

private theorem kb4NEProvable_imp_trans {φ ψ χ : MultiModal.Formula A ApE}
    (h₁ : KB4NEProvable (φ.imp ψ)) (h₂ : KB4NEProvable (ψ.imp χ)) :
    KB4NEProvable (φ.imp χ) :=
  KB4NEProvable.mp (KB4NEProvable.mp (KB4NEProvable.taut fun _ => by simp; tauto) h₁) h₂

private theorem kb4NEProvable_rm_box (a : A) {φ ψ : MultiModal.Formula A ApE}
    (h : KB4NEProvable (φ.imp ψ)) :
    KB4NEProvable ((MultiModal.Formula.box a φ).imp (.box a ψ)) :=
  KB4NEProvable.mp (KB4NEProvable.ax_K a φ ψ) (KB4NEProvable.nec a h)

private theorem kb4NEProvable_box_imp_box_imp (a : A) {φ ψ χ : MultiModal.Formula A ApE}
    (h : KB4NEProvable (φ.imp (ψ.imp χ))) :
    KB4NEProvable ((MultiModal.Formula.box a φ).imp
      ((MultiModal.Formula.box a ψ).imp (.box a χ))) :=
  kb4NEProvable_imp_trans (kb4NEProvable_rm_box a h) (KB4NEProvable.ax_K a ψ χ)

private theorem kb4NEProvable_absurd (φ : MultiModal.Formula A ApE) :
    KB4NEProvable (φ.neg.imp (φ.imp .bot)) := KB4NEProvable.taut fun _ => by simp

private theorem kb4NEProvable_dne (φ : MultiModal.Formula A ApE) :
    KB4NEProvable (φ.neg.neg.imp φ) := KB4NEProvable.taut fun _ => by simp

private theorem kb4NEProvable_and_fst (φ ψ : MultiModal.Formula A ApE) :
    KB4NEProvable ((φ.and ψ).imp φ) := KB4NEProvable.taut fun _ => by
  simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_and]
  exact And.left

private theorem kb4NEProvable_and_snd (φ ψ : MultiModal.Formula A ApE) :
    KB4NEProvable ((φ.and ψ).imp ψ) := KB4NEProvable.taut fun _ => by simp

private theorem kb4NEProvable_conjList_append (l₁ l₂ : List (MultiModal.Formula A ApE)) :
    KB4NEProvable ((MultiModal.Formula.conjList (l₁ ++ l₂)).imp
      ((MultiModal.Formula.conjList l₁).and (MultiModal.Formula.conjList l₂))) :=
  KB4NEProvable.taut fun v => by
    simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_and,
      propEval_conjList, List.mem_append]
    exact fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩

/-- Any formula in $\Gamma$ is derivable from $\Gamma$. -/
theorem KB4NEDerives.of_mem {Γ : Set (MultiModal.Formula A ApE)}
    {φ : MultiModal.Formula A ApE} (h : φ ∈ Γ) : KB4NEDerives Γ φ :=
  ⟨[φ], by simp [h], KB4NEProvable.taut fun _ => by simp⟩

/-- Any theorem of $\mathsf{KB4}_n + \mathsf{NE}$ is derivable from any premise set $\Gamma$. -/
theorem KB4NEDerives.of_provable {Γ : Set (MultiModal.Formula A ApE)}
    {φ : MultiModal.Formula A ApE} (h : KB4NEProvable φ) : KB4NEDerives Γ φ :=
  ⟨[], by simp, KB4NEProvable.mp (KB4NEProvable.taut fun _ => by simp) h⟩

/-- Weakening of syntactic derivability under inclusion of premise sets. -/
theorem KB4NEDerives.mono {Γ Δ : Set (MultiModal.Formula A ApE)}
    {φ : MultiModal.Formula A ApE} (hsub : Γ ⊆ Δ) (h : KB4NEDerives Γ φ) :
    KB4NEDerives Δ φ :=
  let ⟨l, hl, hp⟩ := h; ⟨l, fun ψ hψ => hsub (hl ψ hψ), hp⟩

/-- Modus ponens for syntactic derivability from $\Gamma$. -/
theorem KB4NEDerives.mp {Γ : Set (MultiModal.Formula A ApE)}
    {φ ψ : MultiModal.Formula A ApE} (h₁ : KB4NEDerives Γ (φ.imp ψ)) (h₂ : KB4NEDerives Γ φ) :
    KB4NEDerives Γ ψ := by
  rcases h₁ with ⟨l₁, hl₁, hp₁⟩; rcases h₂ with ⟨l₂, hl₂, hp₂⟩
  refine ⟨l₁ ++ l₂, fun χ hχ => (List.mem_append.1 hχ).elim (hl₁ χ) (hl₂ χ), ?_⟩
  exact KB4NEProvable.mp (KB4NEProvable.mp
    (KB4NEProvable.mp (KB4NEProvable.taut fun _ => by simp; tauto)
      (kb4NEProvable_conjList_append l₁ l₂)) hp₁) hp₂

private theorem exists_conjList_remove_insert {Γ : Set (MultiModal.Formula A ApE)}
    (φ : MultiModal.Formula A ApE) :
    ∀ (l : List (MultiModal.Formula A ApE)), (∀ χ ∈ l, χ ∈ insert φ Γ) →
      ∃ l' : List (MultiModal.Formula A ApE), (∀ χ ∈ l', χ ∈ Γ) ∧
        KB4NEProvable
          (((MultiModal.Formula.conjList l').and φ).imp (MultiModal.Formula.conjList l))
  | [], _ => ⟨[], by simp, KB4NEProvable.taut fun _ => by simp⟩
  | χ :: l, hl => by
    rcases exists_conjList_remove_insert φ l (fun ξ hξ => hl ξ (List.mem_cons_of_mem χ hξ)) with
      ⟨l', hl', hp'⟩
    rcases hl χ List.mem_cons_self with rfl | hχΓ
    · refine ⟨l', hl', KB4NEProvable.mp (KB4NEProvable.taut fun v => ?_) hp'⟩
      simp only [MultiModal.Formula.conjList_cons, MultiModal.Formula.propEval_imp,
        MultiModal.Formula.propEval_and]
      exact fun h ⟨hl', hφ⟩ => ⟨hφ, h ⟨hl', hφ⟩⟩
    · refine ⟨χ :: l', fun ξ hξ => (List.mem_cons.1 hξ).elim (· ▸ hχΓ) (hl' ξ),
        KB4NEProvable.mp (KB4NEProvable.taut fun v => ?_) hp'⟩
      simp only [MultiModal.Formula.conjList_cons, MultiModal.Formula.propEval_imp,
        MultiModal.Formula.propEval_and]
      exact fun h ⟨⟨hχ, hl'⟩, hφ⟩ => ⟨hχ, h ⟨hl', hφ⟩⟩

/-- Deduction theorem for $\mathsf{KB4}_n + \mathsf{NE}$. -/
theorem KB4NEDerives.imp_of_insert {Γ : Set (MultiModal.Formula A ApE)}
    {φ ψ : MultiModal.Formula A ApE} (h : KB4NEDerives (insert φ Γ) ψ) :
    KB4NEDerives Γ (φ.imp ψ) := by
  rcases h with ⟨l, hl, hp⟩
  rcases exists_conjList_remove_insert φ l hl with ⟨l', hl', hconj⟩
  exact ⟨l', hl',
    KB4NEProvable.mp (KB4NEProvable.taut fun _ => by simp) (kb4NEProvable_imp_trans hconj hp)⟩

/-- Adding $\varphi$ to $\Gamma$ is inconsistent if and only if $\Gamma$ derives $\neg \varphi$.
-/
theorem not_isKB4NEConsistent_insert_iff {Γ : Set (MultiModal.Formula A ApE)}
    {φ : MultiModal.Formula A ApE} :
    ¬ IsKB4NEConsistent (insert φ Γ) ↔ KB4NEDerives Γ φ.neg := by
  simp only [isKB4NEConsistent_iff, not_not]
  exact ⟨fun h => KB4NEDerives.mp
      (KB4NEDerives.of_provable (KB4NEProvable.taut fun _ => by simp))
      (KB4NEDerives.imp_of_insert h),
    fun hneg => KB4NEDerives.mp
      (KB4NEDerives.mp (KB4NEDerives.of_provable (kb4NEProvable_absurd φ))
        (KB4NEDerives.mono (Set.subset_insert φ Γ) hneg))
      (KB4NEDerives.of_mem (Set.mem_insert φ Γ))⟩

/-- Every consistent set can be consistently extended by either $\varphi$ or $\neg \varphi$. -/
theorem IsKB4NEConsistent.insert_or_insert_neg {Γ : Set (MultiModal.Formula A ApE)}
    (h : IsKB4NEConsistent Γ) (φ : MultiModal.Formula A ApE) :
    IsKB4NEConsistent (insert φ Γ) ∨ IsKB4NEConsistent (insert φ.neg Γ) := by
  by_contra hboth; push Not at hboth
  exact h (KB4NEDerives.mp
    (KB4NEDerives.mp (KB4NEDerives.of_provable (kb4NEProvable_absurd φ.neg))
      (not_isKB4NEConsistent_insert_iff.1 hboth.2))
    (not_isKB4NEConsistent_insert_iff.1 hboth.1))

/-- A maximal consistent set contains every formula derivable from it. -/
theorem IsKB4NEMCS.mem_iff_derives {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    {φ : MultiModal.Formula A ApE} : φ ∈ Γ ↔ KB4NEDerives Γ φ := by
  refine ⟨KB4NEDerives.of_mem, fun hder => ?_⟩
  have hcons : IsKB4NEConsistent (insert φ Γ) := by
    by_contra hinc
    exact h.1 (KB4NEDerives.mp
      (KB4NEDerives.mp (KB4NEDerives.of_provable (kb4NEProvable_absurd φ))
        (not_isKB4NEConsistent_insert_iff.1 hinc)) hder)
  exact (h.2 (insert φ Γ) hcons (Set.subset_insert φ Γ)) ▸ Set.mem_insert φ Γ

/-- Every theorem of $\mathsf{KB4}_n + \mathsf{NE}$ belongs to every MCS. -/
theorem IsKB4NEMCS.mem_of_provable {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    {φ : MultiModal.Formula A ApE} (hp : KB4NEProvable φ) : φ ∈ Γ :=
  h.mem_iff_derives.2 (KB4NEDerives.of_provable hp)

/-- Every MCS is closed under modus ponens. -/
theorem IsKB4NEMCS.mp {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    {φ ψ : MultiModal.Formula A ApE} (h₁ : φ.imp ψ ∈ Γ) (h₂ : φ ∈ Γ) : ψ ∈ Γ :=
  h.mem_iff_derives.2 (KB4NEDerives.mp (KB4NEDerives.of_mem h₁) (KB4NEDerives.of_mem h₂))

/-- Negation completeness of an MCS: either $\varphi \in \Gamma$ or $\neg \varphi \in \Gamma$. -/
theorem IsKB4NEMCS.mem_or_neg_mem {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    (φ : MultiModal.Formula A ApE) : φ ∈ Γ ∨ φ.neg ∈ Γ :=
  (h.1.insert_or_insert_neg φ).imp
    (fun h₁ => (h.2 (insert φ Γ) h₁ (Set.subset_insert φ Γ)) ▸ Set.mem_insert φ Γ)
    (fun h₂ => (h.2 (insert φ.neg Γ) h₂ (Set.subset_insert φ.neg Γ)) ▸ Set.mem_insert φ.neg Γ)

/-- Falsum $\bot$ never belongs to an MCS. -/
theorem IsKB4NEMCS.bot_not_mem {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ) :
    (MultiModal.Formula.bot : MultiModal.Formula A ApE) ∉ Γ :=
  fun hbot => h.1 (KB4NEDerives.of_mem hbot)

/-- Negation membership equivalence in an MCS: $\neg \varphi \in \Gamma \iff \varphi \notin \Gamma$.
-/
theorem IsKB4NEMCS.neg_mem_iff_not_mem {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    {φ : MultiModal.Formula A ApE} : φ.neg ∈ Γ ↔ φ ∉ Γ :=
  ⟨fun hneg hφ =>
      h.bot_not_mem (h.mp (h.mp (h.mem_of_provable (kb4NEProvable_absurd φ)) hneg) hφ),
    fun hnot => (h.mem_or_neg_mem φ).resolve_left hnot⟩

/-- Conjunction membership equivalence in an MCS. -/
theorem IsKB4NEMCS.and_mem_iff {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    {φ ψ : MultiModal.Formula A ApE} : φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ :=
  ⟨fun hand =>
      ⟨h.mp (h.mem_of_provable (kb4NEProvable_and_fst φ ψ)) hand,
       h.mp (h.mem_of_provable (kb4NEProvable_and_snd φ ψ)) hand⟩,
    fun ⟨hφ, hψ⟩ =>
      h.mp (h.mp (h.mem_of_provable (KB4NEProvable.taut fun _ => by simp; tauto)) hφ) hψ⟩

/-- Disjunction membership equivalence in an MCS. -/
theorem IsKB4NEMCS.or_mem_iff {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    {φ ψ : MultiModal.Formula A ApE} : φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  rw [MultiModal.Formula.or_def, h.neg_mem_iff_not_mem, h.and_mem_iff,
    h.neg_mem_iff_not_mem, h.neg_mem_iff_not_mem]
  tauto

/-- Finite disjunction membership equivalence in an MCS. -/
theorem IsKB4NEMCS.disjList_mem_iff {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEMCS Γ)
    (l : List (MultiModal.Formula A ApE)) :
    MultiModal.Formula.disjList l ∈ Γ ↔ ∃ φ ∈ l, φ ∈ Γ := by
  induction l with
  | nil =>
    simp only [MultiModal.Formula.disjList_nil, List.not_mem_nil, false_and, exists_false,
      iff_false]
    exact h.bot_not_mem
  | cons φ l ih =>
    simp only [MultiModal.Formula.disjList_cons, h.or_mem_iff, ih, List.mem_cons,
      exists_eq_or_imp]

private theorem exists_mem_chain_of_list_mem_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ (l : List α), (∀ x ∈ l, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ l, x ∈ s
  | [], _ => let ⟨s, hs⟩ := hne; ⟨s, hs, fun _ h => False.elim (List.not_mem_nil h)⟩
  | x :: l, hl => by
    rcases Set.mem_sUnion.1 (hl x List.mem_cons_self) with ⟨s₁, hs₁c, hxs₁⟩
    rcases exists_mem_chain_of_list_mem_sUnion hc hne l
      (fun y hy => hl y (List.mem_cons_of_mem x hy)) with ⟨s₂, hs₂c, hls₂⟩
    rcases hc.total hs₁c hs₂c with hsub | hsub
    · exact ⟨s₂, hs₂c, fun y hy => (List.mem_cons.1 hy).elim (fun h => h ▸ hsub hxs₁) (hls₂ y)⟩
    · exact ⟨s₁, hs₁c, fun y hy =>
        (List.mem_cons.1 hy).elim (fun h => h ▸ hxs₁) (fun h => hsub (hls₂ y h))⟩

/-- Lindenbaum's extension lemma: every consistent set of multimodal formulas is contained in a
maximal consistent set for $\mathsf{KB4}_n + \mathsf{NE}$. -/
theorem exists_kb4nemcs_superset {Γ : Set (MultiModal.Formula A ApE)} (h : IsKB4NEConsistent Γ) :
    ∃ Δ : Set (MultiModal.Formula A ApE), Γ ⊆ Δ ∧ IsKB4NEMCS Δ := by
  let S : Set (Set (MultiModal.Formula A ApE)) := {Δ | Γ ⊆ Δ ∧ IsKB4NEConsistent Δ}
  have hS : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain hne
    refine ⟨⋃₀ c, ⟨let ⟨s₀, hs₀⟩ := hne; (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀), ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro ⟨l, hl, hp⟩
    rcases exists_mem_chain_of_list_mem_sUnion hchain hne l hl with ⟨s, hsc, hls⟩
    exact (hcS hsc).2 ⟨l, hls, hp⟩
  rcases zorn_subset_nonempty S hS Γ ⟨Set.Subset.rfl, h⟩ with ⟨M, hΓM, hmax⟩
  exact ⟨M, hΓM, hmax.prop.2, fun Δ hΔ hMΔ => (hmax.eq_of_subset ⟨hΓM.trans hMΔ, hΔ⟩ hMΔ).symm⟩

/-- The empty formula set is consistent in $\mathsf{KB4}_n + \mathsf{NE}$ when there is at least
one agent. -/
theorem isKB4NEConsistent_empty [Nonempty A] :
    IsKB4NEConsistent (A := A) (ApE := ApE) ∅ := by
  rintro ⟨l, hl, hp⟩
  have hl_nil : l = [] := by
    cases l with
    | nil => rfl
    | cons φ _ => exact False.elim (hl φ List.mem_cons_self)
  rw [hl_nil, MultiModal.Formula.conjList_nil] at hp
  exact not_kb4NEProvable_bot (KB4NEProvable.mp hp kb4NEProvable_top)

/-- Whenever there is at least one agent, there exists a maximal consistent set for
$\mathsf{KB4}_n + \mathsf{NE}$. -/
theorem nonempty_kb4nemcs [Nonempty A] : Nonempty (KB4NEMCS A ApE) := by
  rcases exists_kb4nemcs_superset (isKB4NEConsistent_empty (A := A) (ApE := ApE)) with
    ⟨Δ, _, hMCS⟩
  exact ⟨⟨Δ, hMCS⟩⟩

/-! ### Canonical Model, Truth Lemma, and Completeness -/

/-- Canonical accessibility relation $S \sim_a T$ on maximal consistent sets of
$\mathsf{KB4}_n + \mathsf{NE}$: for every formula $\varphi$, $\Box_a \varphi \in S$ implies
$\varphi \in T$. -/
def kb4NECanonicalRel (a : A) (S T : KB4NEMCS A ApE) : Prop :=
  ∀ φ : MultiModal.Formula A ApE, .box a φ ∈ S.carrier → φ ∈ T.carrier

/-- Definitional expansion of `kb4NECanonicalRel`. -/
lemma kb4NECanonicalRel_def (a : A) (S T : KB4NEMCS A ApE) :
    kb4NECanonicalRel a S T =
      ∀ φ : MultiModal.Formula A ApE, .box a φ ∈ S.carrier → φ ∈ T.carrier :=
  kb4NECanonicalRel.eq_def a S T

/-- Characterization of `kb4NECanonicalRel`. -/
@[simp, grind =] theorem kb4NECanonicalRel_iff (a : A) (S T : KB4NEMCS A ApE) :
    kb4NECanonicalRel a S T ↔
      ∀ φ : MultiModal.Formula A ApE, .box a φ ∈ S.carrier → φ ∈ T.carrier :=
  Iff.rfl

/-- Symmetry of the canonical accessibility relation, derived from axiom $\mathsf{B}$. -/
theorem kb4NECanonicalRel_symm (a : A) {S T : KB4NEMCS A ApE}
    (hST : kb4NECanonicalRel a S T) : kb4NECanonicalRel a T S := by
  intro φ hBoxT; by_contra hnotS
  have hnegS : φ.neg ∈ S.carrier := S.isMCS.neg_mem_iff_not_mem.2 hnotS
  have haxB := KB4NEProvable.ax_B a φ.neg
  rw [axiomB_def, MultiModal.Formula.dia_def] at haxB
  have hBS : MultiModal.Formula.box a (.neg (.box a φ.neg.neg)) ∈ S.carrier :=
    S.isMCS.mp (S.isMCS.mem_of_provable haxB) hnegS
  have hBoxDneT : MultiModal.Formula.box a φ.neg.neg ∈ T.carrier := T.isMCS.mp
    (T.isMCS.mem_of_provable (kb4NEProvable_rm_box a (KB4NEProvable.taut fun _ => by simp)))
    hBoxT
  exact T.isMCS.neg_mem_iff_not_mem.1 (hST _ hBS) hBoxDneT

/-- Transitivity of the canonical accessibility relation, derived from axiom $\mathsf{4}$. -/
theorem kb4NECanonicalRel_trans (a : A) {S₁ S₂ S₃ : KB4NEMCS A ApE}
    (h₁₂ : kb4NECanonicalRel a S₁ S₂) (h₂₃ : kb4NECanonicalRel a S₂ S₃) :
    kb4NECanonicalRel a S₁ S₃ :=
  fun φ hBox => h₂₃ φ
    (h₁₂ (.box a φ) (S₁.isMCS.mp (S₁.isMCS.mem_of_provable (KB4NEProvable.ax_four a φ)) hBox))

private theorem box_conjList_mem_of_forall_mem (a : A) (S : KB4NEMCS A ApE)
    (l : List (MultiModal.Formula A ApE))
    (hl : ∀ ψ ∈ l, MultiModal.Formula.box a ψ ∈ S.carrier) :
    MultiModal.Formula.box a (MultiModal.Formula.conjList l) ∈ S.carrier := by
  induction l with
  | nil => exact S.isMCS.mem_of_provable (KB4NEProvable.nec a kb4NEProvable_top)
  | cons ψ l ih =>
    have hIntro : KB4NEProvable ((MultiModal.Formula.box a ψ).imp
        ((MultiModal.Formula.box a (MultiModal.Formula.conjList l)).imp
          (.box a (ψ.and (MultiModal.Formula.conjList l))))) :=
      kb4NEProvable_box_imp_box_imp a (KB4NEProvable.taut fun _ => by simp; tauto)
    exact S.isMCS.mp (S.isMCS.mp (S.isMCS.mem_of_provable hIntro) (hl ψ List.mem_cons_self))
      (ih fun χ hχ => hl χ (List.mem_cons_of_mem ψ hχ))

private theorem exists_kb4nemcs_rel_and_neg_mem_of_not_box_mem {a : A} {S : KB4NEMCS A ApE}
    {φ : MultiModal.Formula A ApE} (hnot : MultiModal.Formula.box a φ ∉ S.carrier) :
    ∃ T : KB4NEMCS A ApE, kb4NECanonicalRel a S T ∧ φ.neg ∈ T.carrier := by
  let Γ : Set (MultiModal.Formula A ApE) :=
    insert φ.neg {ψ | MultiModal.Formula.box a ψ ∈ S.carrier}
  have hcons : IsKB4NEConsistent Γ := by
    by_contra hnotCons
    rcases not_isKB4NEConsistent_insert_iff.1 hnotCons with ⟨l, hl, hp⟩
    exact hnot (S.isMCS.mp
      (S.isMCS.mem_of_provable
        (kb4NEProvable_rm_box a (kb4NEProvable_imp_trans hp (kb4NEProvable_dne φ))))
      (box_conjList_mem_of_forall_mem a S l hl))
  rcases exists_kb4nemcs_superset hcons with ⟨Δ, hΓΔ, hMCS⟩
  exact ⟨⟨Δ, hMCS⟩, fun ψ hψ => hΓΔ (Set.mem_insert_of_mem φ.neg hψ),
    hΓΔ (Set.mem_insert φ.neg _)⟩

/-- A maximal consistent set $S$ is $a$-reflexive in the canonical frame if and only if
$\neg \Box_a \bot \in S$. -/
theorem kb4NECanonicalRel_self_iff (a : A) (S : KB4NEMCS A ApE) :
    kb4NECanonicalRel a S S ↔ (MultiModal.Formula.box a .bot).neg ∈ S.carrier := by
  rw [S.isMCS.neg_mem_iff_not_mem]
  refine ⟨fun hRel hBoxBot => S.isMCS.bot_not_mem (hRel .bot hBoxBot), fun hnot => ?_⟩
  rcases exists_kb4nemcs_rel_and_neg_mem_of_not_box_mem hnot with ⟨T, hST, _⟩
  exact kb4NECanonicalRel_trans a hST (kb4NECanonicalRel_symm a hST)

/-- By axiom $\mathsf{NE}$, every maximal consistent set over a finite agent type is reflexive
for at least one agent. -/
theorem kb4NECanonicalRel_exists_self [Finite A] (S : KB4NEMCS A ApE) :
    ∃ a : A, kb4NECanonicalRel a S S := by
  cases nonempty_fintype A
  have hne : axiomNE (ApE := ApE) (Finset.univ : Finset A).toList ∈ S.carrier :=
    S.isMCS.mem_of_provable kb4NEProvable_axiomNE_univ
  rw [axiomNE_def] at hne
  rcases (S.isMCS.disjList_mem_iff _).1 hne with ⟨φ, hφmem, hφS⟩
  rcases List.mem_map.1 hφmem with ⟨a, _, rfl⟩
  exact ⟨a, (kb4NECanonicalRel_self_iff a S).2 hφS⟩

/-- The canonical partial epistemic frame for $\mathsf{KB4}_n + \mathsf{NE}$ over a finite agent
type `A`. -/
@[expose, reducible] def kb4NECanonicalFrame [Fintype A] (ApE : Type w₂) :
    PartialEpistemicFrame.{u, max u w₂} A where
  World := KB4NEMCS A ApE
  setRel a := {p | kb4NECanonicalRel a p.1 p.2}
  rel_symm a {_ _} h := kb4NECanonicalRel_symm a h
  rel_trans a {_ _ _} h₁ h₂ := kb4NECanonicalRel_trans a h₁ h₂
  exists_rel_self := kb4NECanonicalRel_exists_self

/-- The canonical partial epistemic model for $\mathsf{KB4}_n + \mathsf{NE}$ over a finite agent
type `A`. -/
@[expose, reducible] def kb4NECanonicalModel [Fintype A] (ApE : Type w₂) :
    PartialEpistemicModel.{u, max u w₂, w₂} A ApE where
  toPartialEpistemicFrame := kb4NECanonicalFrame ApE
  valWorld p := {S | .var p ∈ S.carrier}

/-- Truth lemma for the canonical partial epistemic model of $\mathsf{KB4}_n + \mathsf{NE}$:
$\mathcal{M}^{\mathrm{can}}, S \models \varphi \iff \varphi \in S$. -/
theorem kb4NECanonicalModel_satisfies_iff [Fintype A] (S : KB4NEMCS A ApE)
    (φ : MultiModal.Formula A ApE) :
    (kb4NECanonicalModel ApE).satisfies S φ ↔ φ ∈ S.carrier := by
  induction φ generalizing S with
  | var p => simp [kb4NECanonicalModel]
  | bot => simp only [PartialEpistemicModel.satisfies_bot_iff, false_iff]; exact S.isMCS.bot_not_mem
  | neg φ ih => rw [PartialEpistemicModel.satisfies_neg_iff, ih S, S.isMCS.neg_mem_iff_not_mem]
  | and φ ψ ih₁ ih₂ =>
    rw [PartialEpistemicModel.satisfies_and_iff, ih₁ S, ih₂ S, S.isMCS.and_mem_iff]
  | box a φ ih =>
    rw [PartialEpistemicModel.satisfies_box_iff]
    refine ⟨fun hAll => ?_, fun hBox T hRel => (ih T).2 (hRel φ hBox)⟩
    by_contra hnotBox
    rcases exists_kb4nemcs_rel_and_neg_mem_of_not_box_mem hnotBox with ⟨T, hRel, hneg⟩
    exact T.isMCS.neg_mem_iff_not_mem.1 hneg ((ih T).1 (hAll T hRel))

/-- Completeness of $\mathsf{KB4}_n + \mathsf{NE}$ with respect to partial epistemic models over
a finite agent type `A`: every globally valid formula is derivable. -/
theorem kb4NEProvable_of_validInAllModels [Finite A] {φ : MultiModal.Formula A ApE}
    (h : PartialEpistemicModel.ValidInAllModels.{u, max u w₂, w₂} φ) : KB4NEProvable φ := by
  cases nonempty_fintype A
  by_contra hnot
  have hcons : IsKB4NEConsistent (insert φ.neg (∅ : Set (MultiModal.Formula A ApE))) := by
    by_contra hnotCons
    rcases not_isKB4NEConsistent_insert_iff.1 hnotCons with ⟨l, hl, hp⟩
    have hl_nil : l = [] := by
      cases l with
      | nil => rfl
      | cons ψ _ => exact False.elim (hl ψ List.mem_cons_self)
    rw [hl_nil, MultiModal.Formula.conjList_nil] at hp
    exact hnot (KB4NEProvable.mp (kb4NEProvable_dne φ) (KB4NEProvable.mp hp kb4NEProvable_top))
  rcases exists_kb4nemcs_superset hcons with ⟨Δ, hsub, hMCS⟩
  let S : KB4NEMCS A ApE := ⟨Δ, hMCS⟩
  exact S.isMCS.neg_mem_iff_not_mem.1 (hsub (Set.mem_insert φ.neg ∅))
    ((kb4NECanonicalModel_satisfies_iff S φ).1
      ((PartialEpistemicModel.validInAllModels_iff φ).1 h (kb4NECanonicalModel ApE) S))

/-- Soundness and completeness of $\mathsf{KB4}_n + \mathsf{NE}$ with respect to partial
epistemic models over a finite agent type `A`:
$\vdash_{\mathsf{KB4}_n + \mathsf{NE}} \varphi \iff \models \varphi$. -/
theorem kb4NEProvable_iff_validInAllModels [Finite A] (φ : MultiModal.Formula A ApE) :
    KB4NEProvable φ ↔ PartialEpistemicModel.ValidInAllModels.{u, max u w₂, w₂} φ :=
  ⟨KB4NEProvable.validInAllModels, kb4NEProvable_of_validInAllModels⟩

end Papers.arxiv_2308_00477
