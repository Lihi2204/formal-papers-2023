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

public import Papers.arxiv_2308_00477.ProofSystem
import Mathlib.Order.Zorn

/-!
# Canonical Model and Completeness of Two-Level Chromatic Hypergraph Logic `2CH`

This module formalizes Section 3.2 of Éric Goubault, Roman Kniazev, and Jérémy Ledent,
*A many-sorted epistemic logic for chromatic hypergraphs* (`arXiv:2308.00477v1`), under standard
Lean axioms: syntactic consequence and maximal consistent sets, Lindenbaum's lemma via Zorn's
lemma, the canonical chromatic hypergraph model, the Truth Lemma, and completeness.

## Main declarations
- `DerivesAgent`, `DerivesWorld`, `IsConsistentAgent`, `IsConsistentWorld`, `IsMCSAgent`,
  `IsMCSWorld`, `AgentMCS`, `WorldMCS`
- `exists_mcsAgent_superset`, `exists_mcsWorld_superset`, `nonempty_worldMCS`, `nonempty_agentMCS`
- `canonicalRel`, `canonicalProj`, `canonicalHypergraph`, `canonicalModel`
- `canonicalModel_satisfiesAgent_iff`, `canonicalModel_satisfiesWorld_iff`,
  `provableWorld_iff_valid`, `provableAgent_iff_valid`

## Source correspondence
- Def. 16 ↔ `DerivesAgent`, `DerivesWorld`, `IsConsistentAgent`, `IsConsistentWorld`,
  `IsMCSAgent`, `IsMCSWorld`, `AgentMCS`, `WorldMCS`
- Prop. 17 ↔ `IsMCSAgent.mp`, `IsMCSWorld.mp`, `IsMCSAgent.mem_or_neg_mem`,
  `IsMCSWorld.mem_or_neg_mem`, `exists_mcsAgent_superset`, `exists_mcsWorld_superset`
- Def. 18, Prop. 19 ↔ `canonicalRel`, `canonicalValAgent`,
  `canonicalValWorld`, `canonicalRel_imp_mem_of_boxWorld_mem`, `canonicalRel_iff_forall_boxWorld`
- Lem. 20 ↔ `canonicalRel_unique`, `canonicalRel_surj`, `exists_canonicalRel_of_alive_mem`,
  `canonicalRel_exists_agent`, `canonicalProj`, `canonicalHypergraph`, `canonicalModel`
- Lem. 21, Thm. 22 ↔ `canonicalModel_satisfiesAgent_iff`,
  `canonicalModel_satisfiesWorld_iff`, `provableWorld_iff_valid`, `provableAgent_iff_valid`
-/

public section

namespace Papers.arxiv_2308_00477

universe u w₁ w₂

/-! ### Syntactic Consequence, Consistency, and Maximal Consistent Sets -/

/-- Syntactic consequence $\Gamma \vdash_a \varphi$ from a set of agent formulas $\Gamma$. -/
def DerivesAgent {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}
    (Γ : Set (AgentFormula A Ap ApE a)) (φ : AgentFormula A Ap ApE a) : Prop :=
  ∃ l : List (AgentFormula A Ap ApE a),
    (∀ ψ ∈ l, ψ ∈ Γ) ∧ ProvableAgent ((AgentFormula.conjList l).imp φ)

/-- Syntactic consequence $\Gamma \vdash_e \Phi$ from a set of world formulas $\Gamma$. -/
def DerivesWorld {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (Γ : Set (WorldFormula A Ap ApE)) (Φ : WorldFormula A Ap ApE) : Prop :=
  ∃ l : List (WorldFormula A Ap ApE),
    (∀ Ψ ∈ l, Ψ ∈ Γ) ∧ ProvableWorld ((WorldFormula.conjList l).imp Φ)

/-- A set of agent formulas $\Gamma$ of sort $a$ is consistent when $\Gamma \not\vdash_a \bot$. -/
def IsConsistentAgent {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}
    (Γ : Set (AgentFormula A Ap ApE a)) : Prop := ¬ DerivesAgent Γ .bot

/-- A set of world formulas $\Gamma$ is consistent when $\Gamma \not\vdash_e \bot$. -/
def IsConsistentWorld {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (Γ : Set (WorldFormula A Ap ApE)) : Prop := ¬ DerivesWorld Γ .bot

/-- A set of agent formulas $\Gamma$ of sort $a$ is an MCS when consistent and maximal. -/
def IsMCSAgent {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}
    (Γ : Set (AgentFormula A Ap ApE a)) : Prop :=
  IsConsistentAgent Γ ∧ ∀ Δ : Set (AgentFormula A Ap ApE a), IsConsistentAgent Δ → Γ ⊆ Δ → Δ = Γ

/-- A set of world formulas $\Gamma$ is an MCS when consistent and maximal. -/
def IsMCSWorld {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (Γ : Set (WorldFormula A Ap ApE)) : Prop :=
  IsConsistentWorld Γ ∧ ∀ Δ : Set (WorldFormula A Ap ApE), IsConsistentWorld Δ → Γ ⊆ Δ → Δ = Γ

/-- Bundled maximal consistent sets of agent formulas of sort `a` (canonical `a`-views). -/
@[ext] structure AgentMCS (A : Type u) (Ap : A → Type w₁) (ApE : Type w₂) (a : A) :
    Type (max u w₁ w₂) where
  /-- The underlying set of agent formulas of sort `a`. -/
  carrier : Set (AgentFormula A Ap ApE a)
  /-- Proof that `carrier` is a maximal consistent set of sort `a`. -/
  isMCS : IsMCSAgent carrier

/-- Bundled type of maximal consistent sets of world formulas (canonical hyperedges). -/
@[ext] structure WorldMCS (A : Type u) (Ap : A → Type w₁) (ApE : Type w₂) :
    Type (max u w₁ w₂) where
  /-- The underlying set of world formulas. -/
  carrier : Set (WorldFormula A Ap ApE)
  /-- Proof that `carrier` is a maximal consistent set of world sort. -/
  isMCS : IsMCSWorld carrier

/-! ### MCS Closure, Lindenbaum's Lemma, and Non-Vacuity -/

section MCSProperties

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}

private theorem provableAgent_taut {φ : AgentFormula A Ap ApE a} (h : ∀ v, φ.propEval v) :
    ProvableAgent φ := ProvableAgent.taut ((AgentFormula.isTautology_iff φ).2 h)
private theorem provableWorld_taut {Φ : WorldFormula A Ap ApE} (h : ∀ v, Φ.propEval v) :
    ProvableWorld Φ := ProvableWorld.taut ((WorldFormula.isTautology_iff Φ).2 h)
private theorem provableAgent_neg_imp_bot (φ : AgentFormula A Ap ApE a) :
    ProvableAgent (φ.neg.imp (φ.imp .bot)) := provableAgent_taut fun v => by simp
private theorem provableWorld_neg_imp_bot (Φ : WorldFormula A Ap ApE) :
    ProvableWorld (Φ.neg.imp (Φ.imp .bot)) := provableWorld_taut fun v => by simp

theorem derivesAgent_iff (Γ : Set (AgentFormula A Ap ApE a)) (φ : AgentFormula A Ap ApE a) :
    DerivesAgent Γ φ ↔ ∃ l, (∀ ψ ∈ l, ψ ∈ Γ) ∧ ProvableAgent ((AgentFormula.conjList l).imp φ) :=
  Iff.rfl
theorem derivesWorld_iff (Γ : Set (WorldFormula A Ap ApE)) (Φ : WorldFormula A Ap ApE) :
    DerivesWorld Γ Φ ↔ ∃ l, (∀ Ψ ∈ l, Ψ ∈ Γ) ∧ ProvableWorld ((WorldFormula.conjList l).imp Φ) :=
  Iff.rfl
theorem isConsistentAgent_iff (Γ : Set (AgentFormula A Ap ApE a)) :
    IsConsistentAgent Γ ↔ ¬ DerivesAgent Γ .bot := Iff.rfl
theorem isConsistentWorld_iff (Γ : Set (WorldFormula A Ap ApE)) :
    IsConsistentWorld Γ ↔ ¬ DerivesWorld Γ .bot := Iff.rfl
theorem isMCSAgent_iff (Γ : Set (AgentFormula A Ap ApE a)) :
    IsMCSAgent Γ ↔ IsConsistentAgent Γ ∧ ∀ Δ, IsConsistentAgent Δ → Γ ⊆ Δ → Δ = Γ := Iff.rfl
theorem isMCSWorld_iff (Γ : Set (WorldFormula A Ap ApE)) :
    IsMCSWorld Γ ↔ IsConsistentWorld Γ ∧ ∀ Δ, IsConsistentWorld Δ → Γ ⊆ Δ → Δ = Γ := Iff.rfl

/-- Any member of $\Gamma$ is derivable from $\Gamma$ in agent sort `a`. -/
theorem DerivesAgent.of_mem {Γ : Set (AgentFormula A Ap ApE a)} {φ : AgentFormula A Ap ApE a}
    (h : φ ∈ Γ) : DerivesAgent Γ φ := ⟨[φ], by simp [h], provableAgent_taut fun v => by simp⟩
/-- Any member of $\Gamma$ is derivable from $\Gamma$ in world sort. -/
theorem DerivesWorld.of_mem {Γ : Set (WorldFormula A Ap ApE)} {Φ : WorldFormula A Ap ApE}
    (h : Φ ∈ Γ) : DerivesWorld Γ Φ := ⟨[Φ], by simp [h], provableWorld_taut fun v => by simp⟩
/-- Any Hilbert theorem of agent sort `a` is derivable from any premise set $\Gamma$. -/
theorem DerivesAgent.of_provable {Γ : Set (AgentFormula A Ap ApE a)} {φ : AgentFormula A Ap ApE a}
    (h : ProvableAgent φ) : DerivesAgent Γ φ :=
  ⟨[], by simp, ProvableAgent.mp (provableAgent_taut fun v => by simp) h⟩
/-- Any Hilbert theorem of world sort is derivable from any premise set $\Gamma$. -/
theorem DerivesWorld.of_provable {Γ : Set (WorldFormula A Ap ApE)} {Φ : WorldFormula A Ap ApE}
    (h : ProvableWorld Φ) : DerivesWorld Γ Φ :=
  ⟨[], by simp, ProvableWorld.mp (provableWorld_taut fun v => by simp) h⟩
/-- Monotonicity of agent syntactic consequence under inclusion of premise sets. -/
theorem DerivesAgent.mono {Γ Δ : Set (AgentFormula A Ap ApE a)} {φ : AgentFormula A Ap ApE a}
    (hsub : Γ ⊆ Δ) (h : DerivesAgent Γ φ) : DerivesAgent Δ φ :=
  let ⟨l, hl, hp⟩ := h; ⟨l, fun ψ hψ => hsub (hl ψ hψ), hp⟩
/-- Monotonicity of world syntactic consequence under inclusion of premise sets. -/
theorem DerivesWorld.mono {Γ Δ : Set (WorldFormula A Ap ApE)} {Φ : WorldFormula A Ap ApE}
    (hsub : Γ ⊆ Δ) (h : DerivesWorld Γ Φ) : DerivesWorld Δ Φ :=
  let ⟨l, hl, hp⟩ := h; ⟨l, fun Ψ hΨ => hsub (hl Ψ hΨ), hp⟩

/-- Modus ponens for agent syntactic consequence. -/
theorem DerivesAgent.mp {Γ : Set (AgentFormula A Ap ApE a)} {φ ψ : AgentFormula A Ap ApE a}
    (h₁ : DerivesAgent Γ (φ.imp ψ)) (h₂ : DerivesAgent Γ φ) : DerivesAgent Γ ψ :=
  let ⟨l₁, hl₁, hp₁⟩ := h₁; let ⟨l₂, hl₂, hp₂⟩ := h₂
  ⟨l₁ ++ l₂, fun χ hχ => (List.mem_append.1 hχ).elim (hl₁ χ) (hl₂ χ),
    ProvableAgent.mp (ProvableAgent.mp (ProvableAgent.mp
      (provableAgent_taut fun v => by simp; tauto)
      (provableAgent_biImp_mp (provableAgent_conjList_append l₁ l₂))) hp₁) hp₂⟩
/-- Modus ponens for world syntactic consequence. -/
theorem DerivesWorld.mp {Γ : Set (WorldFormula A Ap ApE)} {Φ Ψ : WorldFormula A Ap ApE}
    (h₁ : DerivesWorld Γ (Φ.imp Ψ)) (h₂ : DerivesWorld Γ Φ) : DerivesWorld Γ Ψ :=
  let ⟨l₁, hl₁, hp₁⟩ := h₁; let ⟨l₂, hl₂, hp₂⟩ := h₂
  ⟨l₁ ++ l₂, fun Χ hΧ => (List.mem_append.1 hΧ).elim (hl₁ Χ) (hl₂ Χ),
    ProvableWorld.mp (ProvableWorld.mp (ProvableWorld.mp
      (provableWorld_taut fun v => by simp; tauto)
      (provableWorld_biImp_mp (provableWorld_conjList_append l₁ l₂))) hp₁) hp₂⟩

private theorem exists_conjList_remove_insert_agent {Γ : Set (AgentFormula A Ap ApE a)}
    (φ : AgentFormula A Ap ApE a) : ∀ l, (∀ χ ∈ l, χ ∈ insert φ Γ) →
      ∃ l', (∀ χ ∈ l', χ ∈ Γ) ∧
        ProvableAgent (((AgentFormula.conjList l').conj φ).imp (AgentFormula.conjList l))
  | [], _ => ⟨[], by simp, provableAgent_taut fun v => by simp⟩
  | χ :: l, hl => by
    rcases exists_conjList_remove_insert_agent φ l
      (fun ξ hξ => hl ξ (List.mem_cons_of_mem χ hξ)) with ⟨l', hl', hp'⟩
    rcases hl χ List.mem_cons_self with rfl | hχΓ
    · exact ⟨l', hl', ProvableAgent.mp (provableAgent_taut fun v => by simp; tauto) hp'⟩
    · exact ⟨χ :: l', fun ξ hξ => (List.mem_cons.1 hξ).elim (· ▸ hχΓ) (hl' ξ),
        ProvableAgent.mp (provableAgent_taut fun v => by simp; tauto) hp'⟩
private theorem exists_conjList_remove_insert_world {Γ : Set (WorldFormula A Ap ApE)}
    (Φ : WorldFormula A Ap ApE) : ∀ l, (∀ Χ ∈ l, Χ ∈ insert Φ Γ) →
      ∃ l', (∀ Χ ∈ l', Χ ∈ Γ) ∧
        ProvableWorld (((WorldFormula.conjList l').conj Φ).imp (WorldFormula.conjList l))
  | [], _ => ⟨[], by simp, provableWorld_taut fun v => by simp⟩
  | Χ :: l, hl => by
    rcases exists_conjList_remove_insert_world Φ l
      (fun Ξ hΞ => hl Ξ (List.mem_cons_of_mem Χ hΞ)) with ⟨l', hl', hp'⟩
    rcases hl Χ List.mem_cons_self with rfl | hΧΓ
    · exact ⟨l', hl', ProvableWorld.mp (provableWorld_taut fun v => by simp; tauto) hp'⟩
    · exact ⟨Χ :: l', fun Ξ hΞ => (List.mem_cons.1 hΞ).elim (· ▸ hΧΓ) (hl' Ξ),
        ProvableWorld.mp (provableWorld_taut fun v => by simp; tauto) hp'⟩

/-- Deduction theorem for `DerivesAgent`. -/
theorem DerivesAgent.imp_of_insert {Γ : Set (AgentFormula A Ap ApE a)}
    {φ ψ : AgentFormula A Ap ApE a} (h : DerivesAgent (insert φ Γ) ψ) :
    DerivesAgent Γ (φ.imp ψ) :=
  let ⟨l, hl, hp⟩ := h; let ⟨l', hl', hconj⟩ := exists_conjList_remove_insert_agent φ l hl
  ⟨l', hl', ProvableAgent.mp (provableAgent_taut fun v => by simp)
    (provableAgent_imp_trans hconj hp)⟩
/-- Deduction theorem for `DerivesWorld`. -/
theorem DerivesWorld.imp_of_insert {Γ : Set (WorldFormula A Ap ApE)}
    {Φ Ψ : WorldFormula A Ap ApE} (h : DerivesWorld (insert Φ Γ) Ψ) :
    DerivesWorld Γ (Φ.imp Ψ) :=
  let ⟨l, hl, hp⟩ := h; let ⟨l', hl', hconj⟩ := exists_conjList_remove_insert_world Φ l hl
  ⟨l', hl', ProvableWorld.mp (provableWorld_taut fun v => by simp)
    (provableWorld_imp_trans hconj hp)⟩

/-- Adjoining $\varphi$ to $\Gamma$ makes it inconsistent iff $\Gamma \vdash_a \neg \varphi$. -/
theorem not_isConsistentAgent_insert_iff {Γ : Set (AgentFormula A Ap ApE a)}
    {φ : AgentFormula A Ap ApE a} : ¬ IsConsistentAgent (insert φ Γ) ↔ DerivesAgent Γ φ.neg :=
  not_not.trans
    ⟨fun h => (DerivesAgent.of_provable (provableAgent_taut fun v => by simp)).mp h.imp_of_insert,
     fun h => ((DerivesAgent.of_provable (provableAgent_neg_imp_bot φ)).mp
       (h.mono (Set.subset_insert φ Γ))).mp (DerivesAgent.of_mem (Set.mem_insert φ Γ))⟩
/-- Adjoining $\Phi$ to $\Gamma$ makes it inconsistent iff $\Gamma \vdash_e \neg \Phi$. -/
theorem not_isConsistentWorld_insert_iff {Γ : Set (WorldFormula A Ap ApE)}
    {Φ : WorldFormula A Ap ApE} : ¬ IsConsistentWorld (insert Φ Γ) ↔ DerivesWorld Γ Φ.neg :=
  not_not.trans
    ⟨fun h => (DerivesWorld.of_provable (provableWorld_taut fun v => by simp)).mp h.imp_of_insert,
     fun h => ((DerivesWorld.of_provable (provableWorld_neg_imp_bot Φ)).mp
       (h.mono (Set.subset_insert Φ Γ))).mp (DerivesWorld.of_mem (Set.mem_insert Φ Γ))⟩

/-- If $\Gamma$ is consistent, $\Gamma \cup \{\varphi\}$ or $\Gamma \cup \{\neg\varphi\}$ is. -/
theorem IsConsistentAgent.insert_or_insert_neg {Γ : Set (AgentFormula A Ap ApE a)}
    (h : IsConsistentAgent Γ) (φ : AgentFormula A Ap ApE a) :
    IsConsistentAgent (insert φ Γ) ∨ IsConsistentAgent (insert φ.neg Γ) := by
  by_contra hboth; push Not at hboth
  exact h (((DerivesAgent.of_provable (provableAgent_neg_imp_bot φ.neg)).mp
    (not_isConsistentAgent_insert_iff.1 hboth.2)).mp (not_isConsistentAgent_insert_iff.1 hboth.1))
/-- If $\Gamma$ is consistent, $\Gamma \cup \{\Phi\}$ or $\Gamma \cup \{\neg\Phi\}$ is. -/
theorem IsConsistentWorld.insert_or_insert_neg {Γ : Set (WorldFormula A Ap ApE)}
    (h : IsConsistentWorld Γ) (Φ : WorldFormula A Ap ApE) :
    IsConsistentWorld (insert Φ Γ) ∨ IsConsistentWorld (insert Φ.neg Γ) := by
  by_contra hboth; push Not at hboth
  exact h (((DerivesWorld.of_provable (provableWorld_neg_imp_bot Φ.neg)).mp
    (not_isConsistentWorld_insert_iff.1 hboth.2)).mp (not_isConsistentWorld_insert_iff.1 hboth.1))

/-- A maximal consistent set of agent formulas contains $\varphi$ iff it derives $\varphi$. -/
theorem IsMCSAgent.mem_iff_derives {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ)
    {φ : AgentFormula A Ap ApE a} : φ ∈ Γ ↔ DerivesAgent Γ φ :=
  ⟨DerivesAgent.of_mem, fun hder =>
    have hcons : IsConsistentAgent (insert φ Γ) := fun hinc => h.1
      (((DerivesAgent.of_provable (provableAgent_neg_imp_bot φ)).mp
        (not_isConsistentAgent_insert_iff.1 (not_not.2 hinc))).mp hder)
    h.2 (insert φ Γ) hcons (Set.subset_insert φ Γ) ▸ Set.mem_insert φ Γ⟩
/-- A maximal consistent set of world formulas contains $\Phi$ iff it derives $\Phi$. -/
theorem IsMCSWorld.mem_iff_derives {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    {Φ : WorldFormula A Ap ApE} : Φ ∈ Γ ↔ DerivesWorld Γ Φ :=
  ⟨DerivesWorld.of_mem, fun hder =>
    have hcons : IsConsistentWorld (insert Φ Γ) := fun hinc => h.1
      (((DerivesWorld.of_provable (provableWorld_neg_imp_bot Φ)).mp
        (not_isConsistentWorld_insert_iff.1 (not_not.2 hinc))).mp hder)
    h.2 (insert Φ Γ) hcons (Set.subset_insert Φ Γ) ▸ Set.mem_insert Φ Γ⟩

/-- Every provable agent formula belongs to every maximal consistent set of agent sort `a`. -/
theorem IsMCSAgent.mem_of_provable {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ)
    {φ : AgentFormula A Ap ApE a} (hp : ProvableAgent φ) : φ ∈ Γ :=
  h.mem_iff_derives.2 (DerivesAgent.of_provable hp)
/-- Every provable world formula belongs to every maximal consistent set of world sort. -/
theorem IsMCSWorld.mem_of_provable {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    {Φ : WorldFormula A Ap ApE} (hp : ProvableWorld Φ) : Φ ∈ Γ :=
  h.mem_iff_derives.2 (DerivesWorld.of_provable hp)
/-- Maximal consistent sets of agent formulas are closed under modus ponens. -/
theorem IsMCSAgent.mp {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ)
    {φ ψ : AgentFormula A Ap ApE a} (h₁ : φ.imp ψ ∈ Γ) (h₂ : φ ∈ Γ) : ψ ∈ Γ :=
  h.mem_iff_derives.2 ((DerivesAgent.of_mem h₁).mp (DerivesAgent.of_mem h₂))
/-- Maximal consistent sets of world formulas are closed under modus ponens. -/
theorem IsMCSWorld.mp {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    {Φ Ψ : WorldFormula A Ap ApE} (h₁ : Φ.imp Ψ ∈ Γ) (h₂ : Φ ∈ Γ) : Ψ ∈ Γ :=
  h.mem_iff_derives.2 ((DerivesWorld.of_mem h₁).mp (DerivesWorld.of_mem h₂))
/-- Negation-completeness of agent MCSs: $\varphi \in \Gamma$ or $\neg \varphi \in \Gamma$. -/
theorem IsMCSAgent.mem_or_neg_mem {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ)
    (φ : AgentFormula A Ap ApE a) : φ ∈ Γ ∨ φ.neg ∈ Γ :=
  (h.1.insert_or_insert_neg φ).imp
    (fun h₁ => h.2 (insert φ Γ) h₁ (Set.subset_insert φ Γ) ▸ Set.mem_insert φ Γ)
    (fun h₂ => h.2 (insert φ.neg Γ) h₂ (Set.subset_insert φ.neg Γ) ▸ Set.mem_insert φ.neg Γ)
/-- Negation-completeness of world MCSs: $\Phi \in \Gamma$ or $\neg \Phi \in \Gamma$. -/
theorem IsMCSWorld.mem_or_neg_mem {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    (Φ : WorldFormula A Ap ApE) : Φ ∈ Γ ∨ Φ.neg ∈ Γ :=
  (h.1.insert_or_insert_neg Φ).imp
    (fun h₁ => h.2 (insert Φ Γ) h₁ (Set.subset_insert Φ Γ) ▸ Set.mem_insert Φ Γ)
    (fun h₂ => h.2 (insert Φ.neg Γ) h₂ (Set.subset_insert Φ.neg Γ) ▸ Set.mem_insert Φ.neg Γ)
/-- $\bot$ does not belong to any agent maximal consistent set. -/
theorem IsMCSAgent.bot_not_mem {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ) :
    AgentFormula.bot ∉ Γ := fun hbot => h.1 (DerivesAgent.of_mem hbot)
/-- $\bot$ does not belong to any world maximal consistent set. -/
theorem IsMCSWorld.bot_not_mem {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ) :
    WorldFormula.bot ∉ Γ := fun hbot => h.1 (DerivesWorld.of_mem hbot)

/-- In an agent MCS $\Gamma$, $\neg \varphi \in \Gamma \iff \varphi \notin \Gamma$. -/
theorem IsMCSAgent.neg_mem_iff_not_mem {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ)
    {φ : AgentFormula A Ap ApE a} : φ.neg ∈ Γ ↔ φ ∉ Γ :=
  ⟨fun hn hφ =>
      h.bot_not_mem (h.mp (h.mp (h.mem_of_provable (provableAgent_neg_imp_bot φ)) hn) hφ),
    fun hnot => (h.mem_or_neg_mem φ).resolve_left hnot⟩
/-- In a world MCS $\Gamma$, $\neg \Phi \in \Gamma \iff \Phi \notin \Gamma$. -/
theorem IsMCSWorld.neg_mem_iff_not_mem {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    {Φ : WorldFormula A Ap ApE} : Φ.neg ∈ Γ ↔ Φ ∉ Γ :=
  ⟨fun hn hΦ =>
      h.bot_not_mem (h.mp (h.mp (h.mem_of_provable (provableWorld_neg_imp_bot Φ)) hn) hΦ),
    fun hnot => (h.mem_or_neg_mem Φ).resolve_left hnot⟩
/-- In an agent MCS $\Gamma$, $\varphi \land \psi \in \Gamma \iff \varphi, \psi \in \Gamma$. -/
theorem IsMCSAgent.conj_mem_iff {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ)
    {φ ψ : AgentFormula A Ap ApE a} : φ.conj ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ :=
  ⟨fun hc => ⟨h.mp (h.mem_of_provable (provableAgent_conj_fst φ ψ)) hc,
      h.mp (h.mem_of_provable (provableAgent_conj_snd φ ψ)) hc⟩,
    fun ⟨hφ, hψ⟩ => h.mp (h.mp (h.mem_of_provable
      (provableAgent_taut (φ := φ.imp (ψ.imp (φ.conj ψ))) fun v => by simp; tauto)) hφ) hψ⟩
/-- In a world MCS $\Gamma$, $\Phi \land \Psi \in \Gamma \iff \Phi, \Psi \in \Gamma$. -/
theorem IsMCSWorld.conj_mem_iff {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    {Φ Ψ : WorldFormula A Ap ApE} : Φ.conj Ψ ∈ Γ ↔ Φ ∈ Γ ∧ Ψ ∈ Γ :=
  ⟨fun hc => ⟨h.mp (h.mem_of_provable (provableWorld_conj_fst Φ Ψ)) hc,
      h.mp (h.mem_of_provable (provableWorld_conj_snd Φ Ψ)) hc⟩,
    fun ⟨hΦ, hΨ⟩ => h.mp (h.mp (h.mem_of_provable
      (provableWorld_taut (Φ := Φ.imp (Ψ.imp (Φ.conj Ψ))) fun v => by simp; tauto)) hΦ) hΨ⟩
/-- In a world MCS $\Gamma$, $\Phi \lor \Psi \in \Gamma$ iff
$\Phi \in \Gamma \lor \Psi \in \Gamma$. -/
theorem IsMCSWorld.disj_mem_iff {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    {Φ Ψ : WorldFormula A Ap ApE} : Φ.disj Ψ ∈ Γ ↔ Φ ∈ Γ ∨ Ψ ∈ Γ := by
  rw [WorldFormula.disj_def, h.neg_mem_iff_not_mem, h.conj_mem_iff,
    h.neg_mem_iff_not_mem, h.neg_mem_iff_not_mem]; tauto
/-- In an agent MCS $\Gamma$, `AgentFormula.conjList l ∈ Γ` iff every member of `l` is in `Γ`. -/
theorem IsMCSAgent.conjList_mem_iff {Γ : Set (AgentFormula A Ap ApE a)} (h : IsMCSAgent Γ)
    (l : List (AgentFormula A Ap ApE a)) : AgentFormula.conjList l ∈ Γ ↔ ∀ φ ∈ l, φ ∈ Γ := by
  induction l <;> simp [h.mem_of_provable provableAgent_top, h.conj_mem_iff, *]
/-- In a world MCS $\Gamma$, `WorldFormula.conjList l ∈ Γ` iff every member of `l` is in `Γ`. -/
theorem IsMCSWorld.conjList_mem_iff {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    (l : List (WorldFormula A Ap ApE)) : WorldFormula.conjList l ∈ Γ ↔ ∀ Φ ∈ l, Φ ∈ Γ := by
  induction l <;> simp [h.mem_of_provable provableWorld_top, h.conj_mem_iff, *]
/-- In a world MCS $\Gamma$, `WorldFormula.disjList l ∈ Γ` iff some member of `l` is in `Γ`. -/
theorem IsMCSWorld.disjList_mem_iff {Γ : Set (WorldFormula A Ap ApE)} (h : IsMCSWorld Γ)
    (l : List (WorldFormula A Ap ApE)) : WorldFormula.disjList l ∈ Γ ↔ ∃ Φ ∈ l, Φ ∈ Γ := by
  induction l with | nil => simpa using h.bot_not_mem | cons _ _ ih => simp [h.disj_mem_iff, ih]

private theorem exists_mem_chain_of_list_mem_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ l : List α, (∀ x ∈ l, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ l, x ∈ s
  | [], _ => let ⟨s, hs⟩ := hne; ⟨s, hs, fun _ h => False.elim (List.not_mem_nil h)⟩
  | x :: l, hl => by
    rcases Set.mem_sUnion.1 (hl x List.mem_cons_self) with ⟨s₁, hs₁c, hxs₁⟩
    rcases exists_mem_chain_of_list_mem_sUnion hc hne l
      (fun y hy => hl y (List.mem_cons_of_mem x hy)) with ⟨s₂, hs₂c, hls₂⟩
    rcases hc.total hs₁c hs₂c with hsub | hsub
    · exact ⟨s₂, hs₂c, fun y hy => (List.mem_cons.1 hy).elim (· ▸ hsub hxs₁) (hls₂ y)⟩
    · exact ⟨s₁, hs₁c, fun y hy => (List.mem_cons.1 hy).elim (· ▸ hxs₁) (hsub <| hls₂ y ·)⟩

private theorem exists_maximal_of_finSup {α : Type*} (Good : List α → Prop) {Γ : Set α}
    (hΓ : ¬ ∃ l : List α, (∀ x ∈ l, x ∈ Γ) ∧ Good l) :
    ∃ Δ : Set α, Γ ⊆ Δ ∧ (¬ ∃ l : List α, (∀ x ∈ l, x ∈ Δ) ∧ Good l) ∧
      ∀ Δ', (¬ ∃ l : List α, (∀ x ∈ l, x ∈ Δ') ∧ Good l) → Δ ⊆ Δ' → Δ' = Δ := by
  let S : Set (Set α) := {Δ | Γ ⊆ Δ ∧ ¬ ∃ l : List α, (∀ x ∈ l, x ∈ Δ) ∧ Good l}
  have hS : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain hne
    refine ⟨⋃₀ c, ⟨let ⟨s₀, hs₀⟩ := hne; (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀),
      fun ⟨l, hl, hg⟩ => let ⟨s, hsc, hls⟩ := exists_mem_chain_of_list_mem_sUnion hchain hne l hl
        (hcS hsc).2 ⟨l, hls, hg⟩⟩, fun _ hs => Set.subset_sUnion_of_mem hs⟩
  rcases zorn_subset_nonempty S hS Γ ⟨Set.Subset.rfl, hΓ⟩ with ⟨M, hΓM, hmax⟩
  exact ⟨M, hΓM, hmax.prop.2, fun Δ hΔ hMΔ => (hmax.eq_of_subset ⟨hΓM.trans hMΔ, hΔ⟩ hMΔ).symm⟩

/-- Lindenbaum's Extension Lemma for agent formulas of sort `a`. -/
theorem exists_mcsAgent_superset {Γ : Set (AgentFormula A Ap ApE a)} (h : IsConsistentAgent Γ) :
    ∃ Δ : Set (AgentFormula A Ap ApE a), Γ ⊆ Δ ∧ IsMCSAgent Δ :=
  exists_maximal_of_finSup (fun l => ProvableAgent ((AgentFormula.conjList l).imp .bot)) h
/-- Lindenbaum's Extension Lemma for world formulas. -/
theorem exists_mcsWorld_superset {Γ : Set (WorldFormula A Ap ApE)} (h : IsConsistentWorld Γ) :
    ∃ Δ : Set (WorldFormula A Ap ApE), Γ ⊆ Δ ∧ IsMCSWorld Δ :=
  exists_maximal_of_finSup (fun l => ProvableWorld ((WorldFormula.conjList l).imp .bot)) h

/-- When `A` is nonempty, the empty set of world formulas is consistent. -/
theorem isConsistentWorld_empty [Nonempty A] : IsConsistentWorld (Ap := Ap) (ApE := ApE) ∅ :=
  fun ⟨l, hl, hp⟩ => match l, hl, hp with
  | [], _, hp => not_provableWorld_bot
      (ProvableWorld.mp (WorldFormula.conjList_nil ▸ hp) provableWorld_top)
  | Φ :: _, hl, _ => hl Φ List.mem_cons_self
/-- Non-emptiness of `WorldMCS` when `A` is nonempty. -/
theorem nonempty_worldMCS [Nonempty A] : Nonempty (WorldMCS A Ap ApE) :=
  let ⟨Δ, _, hMCS⟩ := exists_mcsWorld_superset (isConsistentWorld_empty (Ap := Ap) (ApE := ApE))
  ⟨⟨Δ, hMCS⟩⟩
/-- For any agent `a : A`, the empty set of agent formulas of sort `a` is consistent. -/
theorem isConsistentAgent_empty (a : A) : IsConsistentAgent (Ap := Ap) (ApE := ApE) (a := a) ∅ :=
  fun ⟨l, hl, hp⟩ => match l, hl, hp with
  | [], _, hp => not_provableAgent_bot a
      (ProvableAgent.mp (AgentFormula.conjList_nil ▸ hp) provableAgent_top)
  | φ :: _, hl, _ => hl φ List.mem_cons_self
/-- Non-emptiness of `AgentMCS A Ap ApE a` for every agent `a : A`. -/
theorem nonempty_agentMCS (a : A) : Nonempty (AgentMCS A Ap ApE a) :=
  let ⟨Δ, _, hMCS⟩ := exists_mcsAgent_superset (isConsistentAgent_empty (Ap := Ap) (ApE := ApE) a)
  ⟨⟨Δ, hMCS⟩⟩

end MCSProperties

/-! ### Canonical Chromatic Hypergraph Model -/

/-- The canonical incidence relation $S_E R_a S_a$ between a world MCS $S_E$ and an $a$-agent MCS
$S_a$: for every world formula $\Phi \in S_E$, $\widehat{\mathsf{K}}_a \Phi \in S_a$. -/
def canonicalRel {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}
    (S_E : WorldMCS A Ap ApE) (S_a : AgentMCS A Ap ApE a) : Prop :=
  ∀ Φ : WorldFormula A Ap ApE, Φ ∈ S_E.carrier → AgentFormula.diaWorld a Φ ∈ S_a.carrier

@[simp, grind =] theorem canonicalRel_iff {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}
    (S_E : WorldMCS A Ap ApE) (S_a : AgentMCS A Ap ApE a) :
    canonicalRel S_E S_a ↔ ∀ Φ : WorldFormula A Ap ApE,
      Φ ∈ S_E.carrier → AgentFormula.diaWorld a Φ ∈ S_a.carrier := Iff.rfl

/-- Canonical atomic valuation on views of sort `a`: $\{S_a \mid p_a \in S_a\}$. -/
def canonicalValAgent {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} (a : A) (p : Ap a) :
    Set (AgentMCS A Ap ApE a) := {S_a | .var p ∈ S_a.carrier}
/-- Canonical atomic valuation on worlds: $\{S_E \mid p_e \in S_E\}$. -/
def canonicalValWorld {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} (p : ApE) :
    Set (WorldMCS A Ap ApE) := {S_E | .var p ∈ S_E.carrier}
@[simp, grind =] theorem mem_canonicalValAgent_iff {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (a : A) (p : Ap a) (S_a : AgentMCS A Ap ApE a) :
    S_a ∈ canonicalValAgent (ApE := ApE) a p ↔ .var p ∈ S_a.carrier := Iff.rfl
@[simp, grind =] theorem mem_canonicalValWorld_iff {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (p : ApE) (S_E : WorldMCS A Ap ApE) :
    S_E ∈ canonicalValWorld (Ap := Ap) p ↔ .var p ∈ S_E.carrier := Iff.rfl

section CanonicalModel

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}

/-- If $S_E R_a S_a$ and $\mathsf{K}_a \Phi \in S_a$, then $\Phi \in S_E$. -/
theorem canonicalRel_imp_mem_of_boxWorld_mem {S_E : WorldMCS A Ap ApE}
    {S_a : AgentMCS A Ap ApE a} (hRel : canonicalRel S_E S_a) {Φ : WorldFormula A Ap ApE}
    (hBox : AgentFormula.boxWorld a Φ ∈ S_a.carrier) : Φ ∈ S_E.carrier := by
  by_contra hnot
  exact S_a.isMCS.bot_not_mem (S_a.isMCS.mp (S_a.isMCS.mp (S_a.isMCS.mem_of_provable
    (provableAgent_taut (φ := (AgentFormula.boxWorld a Φ).imp
      ((AgentFormula.diaWorld a Φ.neg).imp .bot)) fun v => by simp)) hBox)
    ((canonicalRel_iff S_E S_a).1 hRel Φ.neg (S_E.isMCS.neg_mem_iff_not_mem.2 hnot)))

/-- Characterization of `canonicalRel` via universal modalities:
$S_E R_a S_a \iff \forall \Phi, \mathsf{K}_a \Phi \in S_a \implies \Phi \in S_E$. -/
theorem canonicalRel_iff_forall_boxWorld (S_E : WorldMCS A Ap ApE) (S_a : AgentMCS A Ap ApE a) :
    canonicalRel S_E S_a ↔
      ∀ Φ : WorldFormula A Ap ApE, AgentFormula.boxWorld a Φ ∈ S_a.carrier → Φ ∈ S_E.carrier := by
  refine ⟨fun hRel Φ => canonicalRel_imp_mem_of_boxWorld_mem hRel, fun hBox => ?_⟩
  rw [canonicalRel_iff]; intro Φ hΦ; by_contra hnot
  have hcontra : ProvableAgent (((AgentFormula.diaWorld a Φ.neg.neg).imp (.diaWorld a Φ)).imp
      ((AgentFormula.diaWorld a Φ).neg.imp (.boxWorld a Φ.neg))) :=
    provableAgent_taut fun v => by simp; tauto
  exact S_E.isMCS.neg_mem_iff_not_mem.1 (hBox Φ.neg (S_a.isMCS.mp (S_a.isMCS.mem_of_provable
    (ProvableAgent.mp hcontra (ProvableAgent.rm_diaWorld a (provableWorld_taut
      (Φ := Φ.neg.neg.imp Φ) fun v => by simp))))
    (S_a.isMCS.neg_mem_iff_not_mem.2 hnot))) hΦ

/-- Functionality of $R_a$: each canonical hyperedge $S_E$ relates to at most one $S_a$. -/
theorem canonicalRel_unique {S_E : WorldMCS A Ap ApE} {S_a S_a' : AgentMCS A Ap ApE a}
    (h₁ : canonicalRel S_E S_a) (h₂ : canonicalRel S_E S_a') : S_a = S_a' := by
  have hsub : ∀ {T₁ T₂ : AgentMCS A Ap ApE a},
      canonicalRel S_E T₁ → canonicalRel S_E T₂ → T₁.carrier ⊆ T₂.carrier :=
    fun {T₁ T₂} hT₁ hT₂ φ hφ =>
      T₂.isMCS.mp (T₂.isMCS.mem_of_provable (ProvableAgent.ax_functionality φ))
        ((canonicalRel_iff S_E T₂).1 hT₂ (.existsAgent a φ) (canonicalRel_imp_mem_of_boxWorld_mem
          hT₁ (T₁.isMCS.mp (T₁.isMCS.mem_of_provable (provable_imp_boxWorld_existsAgent φ)) hφ)))
  exact AgentMCS.ext (Set.Subset.antisymm (hsub h₁ h₂) (hsub h₂ h₁))

private theorem boxWorld_conjList_mem_of_forall_mem (S_a : AgentMCS A Ap ApE a)
    (l : List (WorldFormula A Ap ApE))
    (hl : ∀ Φ ∈ l, AgentFormula.boxWorld a Φ ∈ S_a.carrier) :
    AgentFormula.boxWorld a (WorldFormula.conjList l) ∈ S_a.carrier :=
  S_a.isMCS.mp (S_a.isMCS.mem_of_provable (provable_boxWorld_conjList a l))
    ((S_a.isMCS.conjList_mem_iff _).2 (by simpa using hl))

/-- Surjectivity of $R_a$: every canonical vertex $S_a$ belongs to some canonical hyperedge. -/
theorem canonicalRel_surj (S_a : AgentMCS A Ap ApE a) :
    ∃ S_E : WorldMCS A Ap ApE, canonicalRel S_E S_a := by
  have hcons : IsConsistentWorld {Φ | AgentFormula.boxWorld a Φ ∈ S_a.carrier} :=
    fun ⟨l, hl, hp⟩ => S_a.isMCS.bot_not_mem (S_a.isMCS.mp (S_a.isMCS.mem_of_provable
      (provableAgent_imp_trans (ProvableAgent.rm_diaWorld a (provableWorld_taut
        (Φ := (.bot : WorldFormula A Ap ApE).imp (.existsAgent a .bot)) fun v => by simp))
        (ProvableAgent.ax_functionality .bot)))
      (S_a.isMCS.mp (S_a.isMCS.mem_of_provable (provable_boxWorld_imp_diaWorld a .bot))
        (S_a.isMCS.mp (S_a.isMCS.mem_of_provable (ProvableAgent.rm_boxWorld a hp))
          (boxWorld_conjList_mem_of_forall_mem S_a l hl))))
  rcases exists_mcsWorld_superset hcons with ⟨Δ, hΓΔ, hMCS⟩
  exact ⟨⟨Δ, hMCS⟩, (canonicalRel_iff_forall_boxWorld ⟨Δ, hMCS⟩ S_a).2 hΓΔ⟩

private theorem forallAgent_conjList_mem_of_mem_image_diaWorld (S_E : WorldMCS A Ap ApE)
    (l : List (AgentFormula A Ap ApE a))
    (hl : ∀ φ ∈ l, φ ∈ (AgentFormula.diaWorld a) '' S_E.carrier) :
    WorldFormula.forallAgent a (AgentFormula.conjList l) ∈ S_E.carrier := by
  refine S_E.isMCS.mp (S_E.isMCS.mem_of_provable (provable_forallAgent_conjList l))
    ((S_E.isMCS.conjList_mem_iff _).2 fun Ψ hΨ => ?_)
  rcases List.mem_map.1 hΨ with ⟨φ, hφl, rfl⟩; rcases hl φ hφl with ⟨Φ, hΦ, rfl⟩
  exact S_E.isMCS.mp (S_E.isMCS.mem_of_provable (provable_imp_forallAgent_diaWorld a Φ)) hΦ

/-- If $\mathsf{E}_a \mathsf{true} \in S_E$, then there exists $S_a$ with $S_E R_a S_a$. -/
theorem exists_canonicalRel_of_alive_mem (S_E : WorldMCS A Ap ApE)
    (halive : WorldFormula.existsAgent a .top ∈ S_E.carrier) :
    ∃ S_a : AgentMCS A Ap ApE a, canonicalRel S_E S_a := by
  have hcons : IsConsistentAgent ((AgentFormula.diaWorld a) '' S_E.carrier) := by
    rintro ⟨l, hl, hp⟩
    have hImp : ProvableWorld (Ap := Ap) (ApE := ApE) ((WorldFormula.forallAgent a .bot).imp
        ((WorldFormula.existsAgent a .top).imp .bot)) := by
      rw [WorldFormula.forallAgent_def, ← AgentFormula.top_def]
      exact provableWorld_taut fun v => by simp
    exact S_E.isMCS.bot_not_mem (S_E.isMCS.mp (S_E.isMCS.mp (S_E.isMCS.mem_of_provable hImp)
      (S_E.isMCS.mp (S_E.isMCS.mem_of_provable (ProvableWorld.rm_forallAgent hp))
        (forallAgent_conjList_mem_of_mem_image_diaWorld S_E l hl))) halive)
  rcases exists_mcsAgent_superset hcons with ⟨Δ, hsub, hMCS⟩
  exact ⟨⟨Δ, hMCS⟩, (canonicalRel_iff S_E ⟨Δ, hMCS⟩).2 fun Φ hΦ => hsub ⟨Φ, hΦ, rfl⟩⟩

/-- Every canonical hyperedge $S_E$ relates to at least one $S_a$ when `A` is finite. -/
theorem canonicalRel_exists_agent [Finite A] (S_E : WorldMCS A Ap ApE) :
    ∃ (a : A) (S_a : AgentMCS A Ap ApE a), canonicalRel S_E S_a := by
  cases nonempty_fintype A
  have hdisj := S_E.isMCS.mem_of_provable (provableWorld_nonemptiness_existsAgent
    (Finset.univ : Finset A).toList fun a => Finset.mem_toList.2 (Finset.mem_univ a))
  rcases (S_E.isMCS.disjList_mem_iff _).1 hdisj with ⟨Φ, hΦmem, hΦS⟩
  rcases List.mem_map.1 hΦmem with ⟨a, _, rfl⟩
  let ⟨S_a, hRel⟩ := exists_canonicalRel_of_alive_mem S_E hΦS; exact ⟨a, S_a, hRel⟩

/-- Partial projection map `canonicalProj a : WorldMCS A Ap ApE → Option (AgentMCS A Ap ApE a)`
induced by `canonicalRel`. -/
noncomputable def canonicalProj (a : A) (S_E : WorldMCS A Ap ApE) :
    Option (AgentMCS A Ap ApE a) :=
  @dite _ (∃ S_a : AgentMCS A Ap ApE a, canonicalRel S_E S_a) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

/-- `canonicalProj a S_E = some S_a` if and only if $S_E R_a S_a$. -/
@[simp, grind =] theorem canonicalProj_eq_some_iff (a : A) (S_E : WorldMCS A Ap ApE)
    (S_a : AgentMCS A Ap ApE a) : canonicalProj a S_E = some S_a ↔ canonicalRel S_E S_a := by
  rw [canonicalProj.eq_def]; split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hEq => hEq ▸ Classical.choose_spec h,
      fun hRel => canonicalRel_unique (Classical.choose_spec h) hRel⟩
  · simp only [false_iff]; exact fun hRel => h ⟨S_a, hRel⟩

/-- The canonical chromatic hypergraph over a finite agent set `A`. -/
@[expose, reducible] noncomputable def canonicalHypergraph [Fintype A] (Ap : A → Type w₁)
    (ApE : Type w₂) : ChromaticHypergraph.{u, max u w₁ w₂} A where
  Edge := WorldMCS A Ap ApE
  View := AgentMCS A Ap ApE
  proj := canonicalProj
  proj_surj a S_a := let ⟨S_E, hRel⟩ := canonicalRel_surj S_a
    ⟨S_E, (canonicalProj_eq_some_iff a S_E S_a).2 hRel⟩
  exists_proj_isSome S_E := let ⟨a, S_a, hRel⟩ := canonicalRel_exists_agent S_E
    ⟨a, Option.isSome_iff_exists.2 ⟨S_a, (canonicalProj_eq_some_iff a S_E S_a).2 hRel⟩⟩

/-- The canonical chromatic hypergraph model over a finite agent set `A`. -/
@[expose, reducible] noncomputable def canonicalModel [Fintype A] (Ap : A → Type w₁)
    (ApE : Type w₂) : ChromaticHypergraphModel.{u, max u w₁ w₂, w₁, w₂} A Ap ApE where
  toChromaticHypergraph := canonicalHypergraph Ap ApE
  valAgent := canonicalValAgent
  valWorld := canonicalValWorld

/-! ### Truth Lemma and Completeness -/

mutual
/-- Truth Lemma for agent formulas in the canonical model:
$\mathcal{M}^{\mathrm{can}}, S_a \models_a \varphi \iff \varphi \in S_a$. -/
theorem canonicalModel_satisfiesAgent_iff [Fintype A] {a : A}
    (S_a : AgentMCS A Ap ApE a) (φ : AgentFormula A Ap ApE a) :
    (canonicalModel Ap ApE).satisfiesAgent S_a φ ↔ φ ∈ S_a.carrier := by
  cases φ with
  | var _ => simp
  | bot => simp [S_a.isMCS.bot_not_mem]
  | neg φ => simp [canonicalModel_satisfiesAgent_iff S_a φ, S_a.isMCS.neg_mem_iff_not_mem]
  | conj φ ψ => simp [canonicalModel_satisfiesAgent_iff S_a φ,
      canonicalModel_satisfiesAgent_iff S_a ψ, S_a.isMCS.conj_mem_iff]
  | diaWorld _ Φ =>
    rw [ChromaticHypergraphModel.satisfiesAgent_diaWorld]
    refine ⟨fun ⟨S_E, hp, hΦ⟩ => (canonicalRel_iff S_E S_a).1
        ((canonicalProj_eq_some_iff a S_E S_a).1 hp) Φ
        ((canonicalModel_satisfiesWorld_iff S_E Φ).1 hΦ), fun hDia => ?_⟩
    let Γ : Set (WorldFormula A Ap ApE) := insert Φ {Ψ | AgentFormula.boxWorld a Ψ ∈ S_a.carrier}
    have hcons : IsConsistentWorld Γ := fun hnc =>
      let ⟨l, hl, hp⟩ := not_isConsistentWorld_insert_iff.1 (not_not.2 hnc)
      let hBoxNeg := S_a.isMCS.mp (S_a.isMCS.mem_of_provable (ProvableAgent.rm_boxWorld a hp))
        (boxWorld_conjList_mem_of_forall_mem S_a l hl)
      S_a.isMCS.neg_mem_iff_not_mem.1 (AgentFormula.boxWorld_def a Φ.neg ▸ hBoxNeg)
        (S_a.isMCS.mp (S_a.isMCS.mem_of_provable (ProvableAgent.rm_diaWorld a
          (provableWorld_taut (Φ := Φ.imp Φ.neg.neg) fun v => by simp))) hDia)
    rcases exists_mcsWorld_superset hcons with ⟨Δ, hΓΔ, hMCS⟩
    exact ⟨⟨Δ, hMCS⟩, (canonicalProj_eq_some_iff a ⟨Δ, hMCS⟩ S_a).2
        ((canonicalRel_iff_forall_boxWorld ⟨Δ, hMCS⟩ S_a).2 fun Ψ hΨ =>
          hΓΔ (Set.mem_insert_of_mem Φ hΨ)),
      (canonicalModel_satisfiesWorld_iff ⟨Δ, hMCS⟩ Φ).2 (hΓΔ (Set.mem_insert Φ _))⟩

/-- Truth Lemma for world formulas in the canonical model:
$\mathcal{M}^{\mathrm{can}}, S_E \models_e \Phi \iff \Phi \in S_E$. -/
theorem canonicalModel_satisfiesWorld_iff [Fintype A]
    (S_E : WorldMCS A Ap ApE) (Φ : WorldFormula A Ap ApE) :
    (canonicalModel Ap ApE).satisfiesWorld S_E Φ ↔ Φ ∈ S_E.carrier := by
  cases Φ with
  | var _ => simp
  | bot => simp [S_E.isMCS.bot_not_mem]
  | neg Φ => simp [canonicalModel_satisfiesWorld_iff S_E Φ, S_E.isMCS.neg_mem_iff_not_mem]
  | conj Φ Ψ => simp [canonicalModel_satisfiesWorld_iff S_E Φ,
      canonicalModel_satisfiesWorld_iff S_E Ψ, S_E.isMCS.conj_mem_iff]
  | existsAgent a φ =>
    rw [ChromaticHypergraphModel.satisfiesWorld_existsAgent]
    refine ⟨fun ⟨S_a, hp, hφ⟩ => canonicalRel_imp_mem_of_boxWorld_mem
        ((canonicalProj_eq_some_iff a S_E S_a).1 hp)
        (S_a.isMCS.mp (S_a.isMCS.mem_of_provable (provable_imp_boxWorld_existsAgent φ))
          ((canonicalModel_satisfiesAgent_iff S_a φ).1 hφ)), fun hEx => ?_⟩
    have hAlive := S_E.isMCS.mp (S_E.isMCS.mem_of_provable (ProvableWorld.rm_existsAgent
      (provableAgent_taut (φ := φ.imp .top) fun v => by simp))) hEx
    rcases exists_canonicalRel_of_alive_mem S_E hAlive with ⟨S_a, hRel⟩
    exact ⟨S_a, (canonicalProj_eq_some_iff a S_E S_a).2 hRel,
      (canonicalModel_satisfiesAgent_iff S_a φ).2 (S_a.isMCS.mp (S_a.isMCS.mem_of_provable
        (ProvableAgent.ax_functionality φ)) ((canonicalRel_iff S_E S_a).1 hRel _ hEx))⟩
end

/-- Completeness of `2CH` for world formulas over a finite agent set `A` (`⊨_e Φ → ⊢_e Φ`). -/
theorem provableWorld_of_valid [Finite A] {Φ : WorldFormula A Ap ApE}
    (h : ValidWorld.{u, max u w₁ w₂, w₁, w₂} Φ) : ProvableWorld Φ := by
  cases nonempty_fintype A; by_contra hnot
  have hcons : IsConsistentWorld (insert Φ.neg ∅ : Set (WorldFormula A Ap ApE)) := fun hnc =>
    match not_isConsistentWorld_insert_iff.1 (not_not.2 hnc) with
    | ⟨[], _, hp⟩ => hnot (provableWorld_dne
        (ProvableWorld.mp (WorldFormula.conjList_nil ▸ hp) provableWorld_top))
    | ⟨Ψ :: _, hl, _⟩ => hl Ψ List.mem_cons_self
  rcases exists_mcsWorld_superset hcons with ⟨Δ, hsub, hMCS⟩
  exact hMCS.neg_mem_iff_not_mem.1 (hsub (Set.mem_insert Φ.neg ∅))
    ((canonicalModel_satisfiesWorld_iff ⟨Δ, hMCS⟩ Φ).1
      ((validWorld_iff Φ).1 h (canonicalModel Ap ApE) ⟨Δ, hMCS⟩))

/-- Completeness of `2CH` for agent formulas over a finite agent set `A` (`⊨_a φ → ⊢_a φ`). -/
theorem provableAgent_of_valid [Finite A] {a : A} {φ : AgentFormula A Ap ApE a}
    (h : ValidAgent.{u, max u w₁ w₂, w₁, w₂} φ) : ProvableAgent φ := by
  cases nonempty_fintype A; by_contra hnot
  have hcons : IsConsistentAgent (insert φ.neg ∅ : Set (AgentFormula A Ap ApE a)) := fun hnc =>
    match not_isConsistentAgent_insert_iff.1 (not_not.2 hnc) with
    | ⟨[], _, hp⟩ => hnot (provableAgent_dne
        (ProvableAgent.mp (AgentFormula.conjList_nil ▸ hp) provableAgent_top))
    | ⟨ψ :: _, hl, _⟩ => hl ψ List.mem_cons_self
  rcases exists_mcsAgent_superset hcons with ⟨Δ, hsub, hMCS⟩
  exact hMCS.neg_mem_iff_not_mem.1 (hsub (Set.mem_insert φ.neg ∅))
    ((canonicalModel_satisfiesAgent_iff ⟨Δ, hMCS⟩ φ).1
      ((validAgent_iff φ).1 h (canonicalModel Ap ApE) ⟨Δ, hMCS⟩))

/-- Soundness and completeness for world formulas: $\vdash_e \Phi \iff \models_e \Phi$. -/
theorem provableWorld_iff_valid [Finite A] {Φ : WorldFormula A Ap ApE} :
    ProvableWorld Φ ↔ ValidWorld.{u, max u w₁ w₂, w₁, w₂} Φ :=
  ⟨ProvableWorld.validWorld, provableWorld_of_valid⟩
/-- Soundness and completeness for agent formulas: $\vdash_a \varphi \iff \models_a \varphi$. -/
theorem provableAgent_iff_valid [Finite A] {a : A} {φ : AgentFormula A Ap ApE a} :
    ProvableAgent φ ↔ ValidAgent.{u, max u w₁ w₂, w₁, w₂} φ :=
  ⟨ProvableAgent.validAgent, provableAgent_of_valid⟩

end CanonicalModel

end Papers.arxiv_2308_00477
