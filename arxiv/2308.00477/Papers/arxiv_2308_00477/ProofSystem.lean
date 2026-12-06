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

public import Papers.arxiv_2308_00477.Syntax
public import Mathlib.Data.Fintype.Defs

/-!
# Proof System and Soundness of Two-Level Chromatic Hypergraph Logic `2CH`

Hilbert proof system, soundness, consistency, and derived modal laws for `2CH` (Section 3 and
Appendices A.1–A.2 of Éric Goubault, Roman Kniazev, and Jérémy Ledent, `arXiv:2308.00477v1`),
under standard Lean axioms: `Prop`-valued propositional evaluation (`propEval`, `IsTautology`),
mutual derivability (`ProvableAgent`, `ProvableWorld`), soundness/consistency, and derived modal
laws.

## Main declarations
- `Papers.arxiv_2308_00477.AgentFormula.propEval`, `AgentFormula.IsTautology`
- `Papers.arxiv_2308_00477.WorldFormula.propEval`, `WorldFormula.IsTautology`
- `Papers.arxiv_2308_00477.ProvableAgent`, `ProvableWorld`
- `Papers.arxiv_2308_00477.ProvableAgent.sound`, `ProvableWorld.sound`

## Source correspondence
- Section 3 ↔ `ProvableAgent`, `ProvableWorld`,
  `provable_adj1_iff`, `provable_adj2_iff`, `provableWorld_nonemptiness_univ`
- Proposition 12 ↔ `ProvableAgent.sound`, `ProvableWorld.sound`,
  `ProvableAgent.validAgent`, `ProvableWorld.validWorld`
- Proposition 13, App. A.1 ↔ `provable_forallAgent_conj_iff`,
  `provable_boxWorld_conj_iff`, `provable_K_forallAgent`, `provable_K_boxWorld`
- Proposition 14, App. A.2 ↔
  `provable_existsAgent_imp_forallAgent`, `provable_boxWorld_imp_boxWorld_existsAgent_boxWorld`,
  `provable_existsAgent_boxWorld_imp`, `provable_imp_forallAgent_diaWorld`,
  `provable_imp_boxWorld_existsAgent`, `provable_boxWorld_imp_diaWorld`
- Proposition 15 (Section 3.1) ↔ `provable_locality`, `provable_locality_var`

## Formalization Notes
- Section 3 (`arxiv.tex:661`) swaps the $\heartsuit$ conditions for `RM` (`\mathsf{E}_a`,
  `\mathsf{A}_a`) and `RM'` (`\widehat{\mathsf{K}}_a`, `\mathsf{K}_a`), which is unformable in the
  sorted syntax; we formalize the unique sort-consistent rules (`rm_diaWorld`/`rm_boxWorld` in
  `ProvableAgent`, `rm_existsAgent`/`rm_forallAgent` in `ProvableWorld`).
- Appendix A.1 (`arxiv.tex:1199`) writes $\heartsuit(\xi \land \eta) \to \heartsuit\xi \land
  \heartsuit\eta$ instead of $(\heartsuit\xi \land \heartsuit\eta) \to \heartsuit(\xi \land \eta)$;
  `provable_forallAgent_conj_iff` and `provable_boxWorld_conj_iff` prove the equivalence.
-/

public section

namespace Papers.arxiv_2308_00477

universe u v w₁ w₂

/-! ### Propositional Evaluation and Tautologies -/

namespace AgentFormula

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}

/-- Propositional evaluation of an agent formula of sort `a`, treating atomic propositions and
`.diaWorld a Φ` as propositional atoms. -/
def propEval (v : AgentFormula A Ap ApE a → Prop) : AgentFormula A Ap ApE a → Prop
  | .var p => v (.var p)
  | .bot => False
  | .neg φ => ¬ propEval v φ
  | .conj φ ψ => propEval v φ ∧ propEval v ψ
  | .diaWorld _ Φ => v (.diaWorld a Φ)

theorem propEval_def (v : AgentFormula A Ap ApE a → Prop) :
    (propEval v : AgentFormula A Ap ApE a → Prop) = fun φ => match φ with
      | .var p => v (.var p) | .bot => False | .neg ψ => ¬ ψ.propEval v
      | .conj ψ χ => ψ.propEval v ∧ χ.propEval v | .diaWorld _ Φ => v (.diaWorld a Φ) :=
  funext (propEval.eq_def v)

section
variable (v : AgentFormula A Ap ApE a → Prop)
@[simp, grind =] theorem propEval_var (p : Ap a) :
    (AgentFormula.var p : AgentFormula A Ap ApE a).propEval v ↔ v (.var p) := by rw [propEval]
@[simp, grind =] theorem propEval_bot :
    (AgentFormula.bot : AgentFormula A Ap ApE a).propEval v ↔ False := by rw [propEval]
@[simp, grind =] theorem propEval_neg (φ : AgentFormula A Ap ApE a) :
    (AgentFormula.neg φ).propEval v ↔ ¬ φ.propEval v := by rw [propEval]
@[simp, grind =] theorem propEval_conj (φ ψ : AgentFormula A Ap ApE a) :
    (AgentFormula.conj φ ψ).propEval v ↔ φ.propEval v ∧ ψ.propEval v := by rw [propEval]
@[simp, grind =] theorem propEval_diaWorld (Φ : WorldFormula A Ap ApE) :
    (AgentFormula.diaWorld a Φ).propEval v ↔ v (.diaWorld a Φ) := by rw [propEval]
@[simp, grind =] theorem propEval_top : (AgentFormula.top : AgentFormula A Ap ApE a).propEval v ↔
    True := by simp [AgentFormula.top_def]
@[simp, grind =] theorem propEval_disj (φ ψ : AgentFormula A Ap ApE a) :
    (φ.disj ψ).propEval v ↔ φ.propEval v ∨ ψ.propEval v := by
  simp only [AgentFormula.disj_def, propEval_neg, propEval_conj]; tauto
@[simp, grind =] theorem propEval_imp (φ ψ : AgentFormula A Ap ApE a) :
    (φ.imp ψ).propEval v ↔ (φ.propEval v → ψ.propEval v) := by
  simp only [AgentFormula.imp_def, propEval_neg, propEval_conj]; tauto
@[simp, grind =] theorem propEval_biImp (φ ψ : AgentFormula A Ap ApE a) :
    (φ.biImp ψ).propEval v ↔ (φ.propEval v ↔ ψ.propEval v) := by
  simp only [AgentFormula.biImp_def, propEval_conj, propEval_imp]; tauto
@[simp, grind =] theorem propEval_conjList (φs : List (AgentFormula A Ap ApE a)) :
    (AgentFormula.conjList φs).propEval v ↔ ∀ φ ∈ φs, φ.propEval v := by induction φs <;> simp [*]
@[simp, grind =] theorem propEval_disjList (φs : List (AgentFormula A Ap ApE a)) :
    (AgentFormula.disjList φs).propEval v ↔ ∃ φ ∈ φs, φ.propEval v := by induction φs <;> simp [*]
@[simp, grind =] theorem propEval_boxWorld (Φ : WorldFormula A Ap ApE) :
    (AgentFormula.boxWorld a Φ).propEval v ↔ ¬ v (.diaWorld a Φ.neg) := by simp [boxWorld_def]
end

/-- An agent formula `φ` is a propositional tautology if it holds under every assignment `v`. -/
def IsTautology (φ : AgentFormula A Ap ApE a) : Prop := ∀ v, φ.propEval v

theorem isTautology_def :
    (IsTautology : AgentFormula A Ap ApE a → Prop) = fun φ => ∀ v, φ.propEval v :=
  funext fun φ => IsTautology.eq_def φ

@[simp, grind =] theorem isTautology_iff (φ : AgentFormula A Ap ApE a) :
    φ.IsTautology ↔ ∀ v, φ.propEval v := Iff.rfl

/-- Evaluation with `v ψ := M.satisfiesAgent w ψ` agrees with `M.satisfiesAgent w`. -/
theorem propEval_satisfiesAgent (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE)
    (w : M.View a) : ∀ (φ : AgentFormula A Ap ApE a),
    φ.propEval (fun ψ => M.satisfiesAgent w ψ) ↔ M.satisfiesAgent w φ := fun
  | .var p => by simp [M.satisfiesAgent_var w p]
  | .bot | .diaWorld _ _ => by simp
  | .neg φ => by simp [propEval_satisfiesAgent M w φ]
  | .conj φ ψ => by simp [propEval_satisfiesAgent M w φ, propEval_satisfiesAgent M w ψ]

/-- Every classical tautology among agent formulas is satisfied at every view of every model. -/
theorem IsTautology.satisfiesAgent {φ : AgentFormula A Ap ApE a} (h : φ.IsTautology)
    (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) (w : M.View a) :
    M.satisfiesAgent w φ :=
  (propEval_satisfiesAgent M w φ).1 ((isTautology_iff φ).1 h _)

end AgentFormula

namespace WorldFormula

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- Propositional evaluation of a world formula, treating atomic propositions and
`.existsAgent a φ` as propositional atoms. -/
def propEval (v : WorldFormula A Ap ApE → Prop) : WorldFormula A Ap ApE → Prop
  | .var p => v (.var p)
  | .bot => False
  | .neg Φ => ¬ propEval v Φ
  | .conj Φ Ψ => propEval v Φ ∧ propEval v Ψ
  | .existsAgent a φ => v (.existsAgent a φ)

theorem propEval_def (v : WorldFormula A Ap ApE → Prop) :
    (propEval v : WorldFormula A Ap ApE → Prop) = fun Φ => match Φ with
      | .var p => v (.var p) | .bot => False | .neg Ψ => ¬ Ψ.propEval v
      | .conj Ψ Χ => Ψ.propEval v ∧ Χ.propEval v | .existsAgent a φ => v (.existsAgent a φ) :=
  funext (propEval.eq_def v)

section
variable (v : WorldFormula A Ap ApE → Prop)
@[simp, grind =] theorem propEval_var (p : ApE) :
    (WorldFormula.var p : WorldFormula A Ap ApE).propEval v ↔ v (.var p) := by rw [propEval]
@[simp, grind =] theorem propEval_bot :
    (WorldFormula.bot : WorldFormula A Ap ApE).propEval v ↔ False := by rw [propEval]
@[simp, grind =] theorem propEval_neg (Φ : WorldFormula A Ap ApE) :
    (WorldFormula.neg Φ).propEval v ↔ ¬ Φ.propEval v := by rw [propEval]
@[simp, grind =] theorem propEval_conj (Φ Ψ : WorldFormula A Ap ApE) :
    (WorldFormula.conj Φ Ψ).propEval v ↔ Φ.propEval v ∧ Ψ.propEval v := by rw [propEval]
@[simp, grind =] theorem propEval_existsAgent (a : A) (φ : AgentFormula A Ap ApE a) :
    (WorldFormula.existsAgent a φ).propEval v ↔ v (.existsAgent a φ) := by rw [propEval]
@[simp, grind =] theorem propEval_top :
    (WorldFormula.top : WorldFormula A Ap ApE).propEval v ↔ True := by simp [WorldFormula.top_def]
@[simp, grind =] theorem propEval_disj (Φ Ψ : WorldFormula A Ap ApE) :
    (Φ.disj Ψ).propEval v ↔ Φ.propEval v ∨ Ψ.propEval v := by
  simp only [WorldFormula.disj_def, propEval_neg, propEval_conj]; tauto
@[simp, grind =] theorem propEval_imp (Φ Ψ : WorldFormula A Ap ApE) :
    (Φ.imp Ψ).propEval v ↔ (Φ.propEval v → Ψ.propEval v) := by
  simp only [WorldFormula.imp_def, propEval_neg, propEval_conj]; tauto
@[simp, grind =] theorem propEval_biImp (Φ Ψ : WorldFormula A Ap ApE) :
    (Φ.biImp Ψ).propEval v ↔ (Φ.propEval v ↔ Ψ.propEval v) := by
  simp only [WorldFormula.biImp_def, propEval_conj, propEval_imp]; tauto
@[simp, grind =] theorem propEval_conjList (Φs : List (WorldFormula A Ap ApE)) :
    (WorldFormula.conjList Φs).propEval v ↔ ∀ Φ ∈ Φs, Φ.propEval v := by induction Φs <;> simp [*]
@[simp, grind =] theorem propEval_disjList (Φs : List (WorldFormula A Ap ApE)) :
    (WorldFormula.disjList Φs).propEval v ↔ ∃ Φ ∈ Φs, Φ.propEval v := by induction Φs <;> simp [*]
@[simp, grind =] theorem propEval_forallAgent (a : A) (φ : AgentFormula A Ap ApE a) :
    (forallAgent a φ).propEval v ↔ ¬ v (.existsAgent a φ.neg) := by simp [forallAgent_def]
@[simp, grind =] theorem propEval_alive (a : A) :
    (alive a : WorldFormula A Ap ApE).propEval v ↔ v (.alive a) := by simp [alive_def]
end

/-- A world formula `Φ` is a propositional tautology if it holds under every assignment `v`. -/
def IsTautology (Φ : WorldFormula A Ap ApE) : Prop := ∀ v, Φ.propEval v

theorem isTautology_def :
    (IsTautology : WorldFormula A Ap ApE → Prop) = fun Φ => ∀ v, Φ.propEval v :=
  funext fun Φ => IsTautology.eq_def Φ

@[simp, grind =] theorem isTautology_iff (Φ : WorldFormula A Ap ApE) :
    Φ.IsTautology ↔ ∀ v, Φ.propEval v := Iff.rfl

/-- Evaluation with `v Ψ := M.satisfiesWorld e Ψ` agrees with `M.satisfiesWorld e`. -/
theorem propEval_satisfiesWorld (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE)
    (e : M.Edge) : ∀ (Φ : WorldFormula A Ap ApE),
    Φ.propEval (fun Ψ => M.satisfiesWorld e Ψ) ↔ M.satisfiesWorld e Φ := fun
  | .var p => by simp [M.satisfiesWorld_var e p]
  | .bot | .existsAgent _ _ => by simp
  | .neg Φ => by simp [propEval_satisfiesWorld M e Φ]
  | .conj Φ Ψ => by simp [propEval_satisfiesWorld M e Φ, propEval_satisfiesWorld M e Ψ]

/-- Every classical tautology among world formulas is satisfied at every edge of every model. -/
theorem IsTautology.satisfiesWorld {Φ : WorldFormula A Ap ApE} (h : Φ.IsTautology)
    (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) (e : M.Edge) :
    M.satisfiesWorld e Φ :=
  (propEval_satisfiesWorld M e Φ).1 ((isTautology_iff Φ).1 h _)

end WorldFormula

/-! ### Section 3: Mutual Hilbert Proof System `2CH` -/

mutual
/-- Derivability judgment $\vdash_a \varphi$ for agent formulas of sort `a` in `2CH`. -/
inductive ProvableAgent {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} :
    {a : A} → AgentFormula A Ap ApE a → Prop where
  | taut {a : A} {φ : AgentFormula A Ap ApE a} : φ.IsTautology → ProvableAgent φ
  | mp {a : A} {φ ψ : AgentFormula A Ap ApE a} :
      ProvableAgent (φ.imp ψ) → ProvableAgent φ → ProvableAgent ψ
  | nec_agent (a : A) {Φ : WorldFormula A Ap ApE} :
      ProvableWorld Φ → ProvableAgent (.boxWorld a Φ)
  /-- Sort-consistent monotonicity rule `RM` for $\widehat{\mathsf{K}}_a$. -/
  | rm_diaWorld (a : A) {Φ Ψ : WorldFormula A Ap ApE} :
      ProvableWorld (Φ.imp Ψ) → ProvableAgent ((AgentFormula.diaWorld a Φ).imp (.diaWorld a Ψ))
  /-- Sort-consistent monotonicity rule `RM` for $\mathsf{K}_a$. -/
  | rm_boxWorld (a : A) {Φ Ψ : WorldFormula A Ap ApE} :
      ProvableWorld (Φ.imp Ψ) → ProvableAgent ((AgentFormula.boxWorld a Φ).imp (.boxWorld a Ψ))
  | adj1_mp {a : A} {Φ : WorldFormula A Ap ApE} {ψ : AgentFormula A Ap ApE a} :
      ProvableWorld (Φ.imp (.forallAgent a ψ)) → ProvableAgent ((AgentFormula.diaWorld a Φ).imp ψ)
  | adj2_mpr {a : A} {φ : AgentFormula A Ap ApE a} {Ψ : WorldFormula A Ap ApE} :
      ProvableWorld ((WorldFormula.existsAgent a φ).imp Ψ) → ProvableAgent (φ.imp (.boxWorld a Ψ))
  | ax_surjectivity {a : A} (φ : AgentFormula A Ap ApE a) :
      ProvableAgent (φ.imp (.diaWorld a (.existsAgent a φ)))
  | ax_functionality {a : A} (φ : AgentFormula A Ap ApE a) :
      ProvableAgent ((AgentFormula.diaWorld a (.existsAgent a φ)).imp φ)

/-- Derivability judgment $\vdash_e \Phi$ for world formulas in `2CH`. -/
inductive ProvableWorld {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} :
    WorldFormula A Ap ApE → Prop where
  | taut {Φ : WorldFormula A Ap ApE} : Φ.IsTautology → ProvableWorld Φ
  | mp {Φ Ψ : WorldFormula A Ap ApE} : ProvableWorld (Φ.imp Ψ) → ProvableWorld Φ → ProvableWorld Ψ
  | nec_world {a : A} {φ : AgentFormula A Ap ApE a} :
      ProvableAgent φ → ProvableWorld (.forallAgent a φ)
  /-- Sort-consistent monotonicity rule `RM'` for $\mathsf{E}_a$. -/
  | rm_existsAgent {a : A} {φ ψ : AgentFormula A Ap ApE a} :
      ProvableAgent (φ.imp ψ) →
      ProvableWorld ((WorldFormula.existsAgent a φ).imp (.existsAgent a ψ))
  /-- Sort-consistent monotonicity rule `RM'` for $\mathsf{A}_a$. -/
  | rm_forallAgent {a : A} {φ ψ : AgentFormula A Ap ApE a} :
      ProvableAgent (φ.imp ψ) →
      ProvableWorld ((WorldFormula.forallAgent a φ).imp (.forallAgent a ψ))
  | adj1_mpr {a : A} {Φ : WorldFormula A Ap ApE} {ψ : AgentFormula A Ap ApE a} :
      ProvableAgent ((AgentFormula.diaWorld a Φ).imp ψ) → ProvableWorld (Φ.imp (.forallAgent a ψ))
  | adj2_mp {a : A} {φ : AgentFormula A Ap ApE a} {Ψ : WorldFormula A Ap ApE} :
      ProvableAgent (φ.imp (.boxWorld a Ψ)) → ProvableWorld ((WorldFormula.existsAgent a φ).imp Ψ)
  | ax_nonemptiness (agents : List A) (hcover : ∀ a : A, a ∈ agents) :
      ProvableWorld (WorldFormula.disjList (agents.map WorldFormula.alive))
end

section BasicRules

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- Bidirectional equivalence for adjunction rule `Adj-1`. -/
theorem provable_adj1_iff {a : A} (Φ : WorldFormula A Ap ApE) (ψ : AgentFormula A Ap ApE a) :
    ProvableWorld (Φ.imp (.forallAgent a ψ)) ↔
      ProvableAgent ((AgentFormula.diaWorld a Φ).imp ψ) :=
  ⟨ProvableAgent.adj1_mp, ProvableWorld.adj1_mpr⟩

/-- Bidirectional equivalence for adjunction rule `Adj-2`. -/
theorem provable_adj2_iff {a : A} (φ : AgentFormula A Ap ApE a) (Ψ : WorldFormula A Ap ApE) :
    ProvableAgent (φ.imp (.boxWorld a Ψ)) ↔
      ProvableWorld ((WorldFormula.existsAgent a φ).imp Ψ) :=
  ⟨ProvableWorld.adj2_mp, ProvableAgent.adj2_mpr⟩

/-- Non-emptiness axiom instantiated at `Finset.univ.toList` when `A` is a `Fintype`. -/
theorem provableWorld_nonemptiness_univ [Fintype A] :
    ProvableWorld (Ap := Ap) (ApE := ApE)
      (WorldFormula.disjList ((Finset.univ : Finset A).toList.map WorldFormula.alive)) :=
  ProvableWorld.ax_nonemptiness _ fun a => Finset.mem_toList.2 (Finset.mem_univ a)

/-- Non-emptiness axiom written directly with `.existsAgent a .top`. -/
theorem provableWorld_nonemptiness_existsAgent (agents : List A) (hcover : ∀ a : A, a ∈ agents) :
    ProvableWorld (Ap := Ap) (ApE := ApE)
      (WorldFormula.disjList (agents.map fun a => .existsAgent a .top)) := by
  have h := ProvableWorld.ax_nonemptiness (Ap := Ap) (ApE := ApE) agents hcover
  rwa [List.map_congr_left fun a _ => WorldFormula.alive_def a] at h

/-! ### Proposition 12: Soundness and Consistency -/

mutual
private theorem provableAgent_sound_aux (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    ∀ {a : A} {φ : AgentFormula A Ap ApE a},
      ProvableAgent φ → ∀ w : M.View a, M.satisfiesAgent w φ
  | _, _, .taut htaut => fun w => htaut.satisfiesAgent M w
  | _, _, .mp h₁ h₂ => fun w => (M.satisfiesAgent_imp w _ _).1
      (provableAgent_sound_aux M h₁ w) (provableAgent_sound_aux M h₂ w)
  | _, _, .nec_agent _ h => fun w =>
      (M.satisfiesAgent_boxWorld _ w _).2 fun e _ => provableWorld_sound_aux M h e
  | _, _, .rm_diaWorld _ h => fun w => by
      rw [M.satisfiesAgent_imp, M.satisfiesAgent_diaWorld, M.satisfiesAgent_diaWorld]
      rintro ⟨e, he, hΦ⟩
      exact ⟨e, he, (M.satisfiesWorld_imp e _ _).1 (provableWorld_sound_aux M h e) hΦ⟩
  | _, _, .rm_boxWorld _ h => fun w => by
      rw [M.satisfiesAgent_imp, M.satisfiesAgent_boxWorld, M.satisfiesAgent_boxWorld]
      exact fun hΦ e he =>
        (M.satisfiesWorld_imp e _ _).1 (provableWorld_sound_aux M h e) (hΦ e he)
  | _, _, .adj1_mp h => fun w => by
      rw [M.satisfiesAgent_imp, M.satisfiesAgent_diaWorld]
      rintro ⟨e, he, hΦ⟩
      exact (M.satisfiesWorld_forallAgent e _ _).1
        ((M.satisfiesWorld_imp e _ _).1 (provableWorld_sound_aux M h e) hΦ) w he
  | _, _, .adj2_mpr h => fun w => by
      rw [M.satisfiesAgent_imp, M.satisfiesAgent_boxWorld]
      intro hφ e he
      exact (M.satisfiesWorld_imp e _ _).1 (provableWorld_sound_aux M h e)
        ((M.satisfiesWorld_existsAgent e _ _).2 ⟨w, he, hφ⟩)
  | _, _, .ax_surjectivity φ => fun w => by
      rw [M.satisfiesAgent_imp, M.satisfiesAgent_diaWorld]
      intro hφ; rcases M.proj_surj _ w with ⟨e, he⟩
      exact ⟨e, he, (M.satisfiesWorld_existsAgent e _ φ).2 ⟨w, he, hφ⟩⟩
  | _, _, .ax_functionality φ => fun w => by
      rw [M.satisfiesAgent_imp, M.satisfiesAgent_diaWorld]
      rintro ⟨e, he, hE⟩
      rcases (M.satisfiesWorld_existsAgent e _ φ).1 hE with ⟨w', he', hφ⟩
      cases Option.some.inj (he'.symm.trans he); exact hφ

private theorem provableWorld_sound_aux (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    ∀ {Φ : WorldFormula A Ap ApE}, ProvableWorld Φ → ∀ e : M.Edge, M.satisfiesWorld e Φ
  | _, .taut htaut => fun e => htaut.satisfiesWorld M e
  | _, .mp h₁ h₂ => fun e => (M.satisfiesWorld_imp e _ _).1
      (provableWorld_sound_aux M h₁ e) (provableWorld_sound_aux M h₂ e)
  | _, .nec_world h => fun e =>
      (M.satisfiesWorld_forallAgent e _ _).2 fun w _ => provableAgent_sound_aux M h w
  | _, .rm_existsAgent h => fun e => by
      rw [M.satisfiesWorld_imp, M.satisfiesWorld_existsAgent, M.satisfiesWorld_existsAgent]
      rintro ⟨w, hw, hφ⟩
      exact ⟨w, hw, (M.satisfiesAgent_imp w _ _).1 (provableAgent_sound_aux M h w) hφ⟩
  | _, .rm_forallAgent h => fun e => by
      rw [M.satisfiesWorld_imp, M.satisfiesWorld_forallAgent, M.satisfiesWorld_forallAgent]
      exact fun hφ w hw =>
        (M.satisfiesAgent_imp w _ _).1 (provableAgent_sound_aux M h w) (hφ w hw)
  | _, .adj1_mpr h => fun e => by
      rw [M.satisfiesWorld_imp, M.satisfiesWorld_forallAgent]
      intro hΦ w hw
      exact (M.satisfiesAgent_imp w _ _).1 (provableAgent_sound_aux M h w)
        ((M.satisfiesAgent_diaWorld _ w _).2 ⟨e, hw, hΦ⟩)
  | _, .adj2_mp h => fun e => by
      rw [M.satisfiesWorld_imp, M.satisfiesWorld_existsAgent]
      rintro ⟨w, hw, hφ⟩
      exact (M.satisfiesAgent_boxWorld _ w _).1
        ((M.satisfiesAgent_imp w _ _).1 (provableAgent_sound_aux M h w) hφ) e hw
  | _, .ax_nonemptiness agents hcover => fun e => by
      rw [M.satisfiesWorld_disjList]
      rcases M.exists_proj_isSome e with ⟨a, ha⟩
      exact ⟨WorldFormula.alive a, List.mem_map.2 ⟨a, hcover a, rfl⟩,
        (M.satisfiesWorld_alive_iff e a).2 ha⟩
end

/-- Soundness for agent formulas: every derivable agent formula holds in every model. -/
theorem ProvableAgent.sound {M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE} {a : A}
    {φ : AgentFormula A Ap ApE a} (h : ProvableAgent φ) : M.ValidAgentInModel φ :=
  (M.validAgentInModel_iff φ).2 (provableAgent_sound_aux M h)

/-- Soundness for world formulas: every derivable world formula holds in every model. -/
theorem ProvableWorld.sound {M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE}
    {Φ : WorldFormula A Ap ApE} (h : ProvableWorld Φ) : M.ValidWorldInModel Φ :=
  (M.validWorldInModel_iff Φ).2 (provableWorld_sound_aux M h)

/-- Global soundness for agent formulas across all chromatic hypergraph models. -/
theorem ProvableAgent.validAgent {a : A} {φ : AgentFormula A Ap ApE a} (h : ProvableAgent φ) :
    ValidAgent.{u, v, w₁, w₂} φ :=
  (validAgent_iff φ).2 fun M => (M.validAgentInModel_iff φ).1 (h.sound (M := M))

/-- Global soundness for world formulas across all chromatic hypergraph models. -/
theorem ProvableWorld.validWorld {Φ : WorldFormula A Ap ApE} (h : ProvableWorld Φ) :
    ValidWorld.{u, v, w₁, w₂} Φ :=
  (validWorld_iff Φ).2 fun M => (M.validWorldInModel_iff Φ).1 (h.sound (M := M))

private def unitHypergraphModel [Nonempty A] :
    ChromaticHypergraphModel.{u, 0, w₁, w₂} A Ap ApE where
  Edge := Unit; View _ := Unit; proj _ _ := some (); proj_surj _ _ := ⟨(), rfl⟩
  exists_proj_isSome _ := ⟨Classical.arbitrary A, rfl⟩; valAgent _ _ := ∅; valWorld _ := ∅

/-- Consistency on the world sort when there is at least one agent. -/
theorem not_provableWorld_bot [Nonempty A] : ¬ ProvableWorld (Ap := Ap) (ApE := ApE) .bot :=
  fun h => (unitHypergraphModel.satisfiesWorld_bot ()).1
    (provableWorld_sound_aux unitHypergraphModel h ())

/-- Consistency on agent sort `a`. -/
theorem not_provableAgent_bot (a : A) :
    ¬ ProvableAgent (Ap := Ap) (ApE := ApE) (.bot : AgentFormula A Ap ApE a) :=
  have : Nonempty A := ⟨a⟩
  fun h => (unitHypergraphModel.satisfiesAgent_bot ()).1
    (provableAgent_sound_aux unitHypergraphModel h ())

/-- When `A` is empty, `WorldFormula.bot` is derivable from `ax_nonemptiness []`. -/
theorem provableWorld_bot_of_isEmpty [IsEmpty A] : ProvableWorld (Ap := Ap) (ApE := ApE) .bot := by
  simpa using ProvableWorld.ax_nonemptiness (Ap := Ap) (ApE := ApE) [] isEmptyElim

end BasicRules

/-! ### Reusable Propositional Helpers -/

section PropositionalHelpers
variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}

/-- Reflexivity of implication on agent formulas: $\vdash_a \varphi \to \varphi$. -/
theorem provableAgent_imp_self (φ : AgentFormula A Ap ApE a) : ProvableAgent (φ.imp φ) :=
  ProvableAgent.taut fun v => by simp
/-- Reflexivity of implication on world formulas: $\vdash_e \Phi \to \Phi$. -/
theorem provableWorld_imp_self (Φ : WorldFormula A Ap ApE) : ProvableWorld (Φ.imp Φ) :=
  ProvableWorld.taut fun v => by simp

/-- Derivability of truth $\vdash_a \top$ for agent formulas. -/
theorem provableAgent_top : ProvableAgent (AgentFormula.top : AgentFormula A Ap ApE a) :=
  ProvableAgent.taut fun v => by simp
/-- Derivability of truth $\vdash_e \top$ for world formulas. -/
theorem provableWorld_top : ProvableWorld (WorldFormula.top : WorldFormula A Ap ApE) :=
  ProvableWorld.taut fun v => by simp

/-- Whenever `Ap a` has an atom `p`, primitive `.bot` is provably equivalent to $p \land \neg p$. -/
theorem provableAgent_bot_biImp_var_conj_neg (p : Ap a) :
    ProvableAgent (ApE := ApE)
      ((AgentFormula.bot : AgentFormula A Ap ApE a).biImp (.conj (.var p) (.neg (.var p)))) :=
  ProvableAgent.taut fun v => by simp

/-- Whenever `ApE` has an atom `p`, primitive `.bot` is provably equivalent to $p \land \neg p$. -/
theorem provableWorld_bot_biImp_var_conj_neg (p : ApE) :
    ProvableWorld (A := A) (Ap := Ap)
      ((WorldFormula.bot : WorldFormula A Ap ApE).biImp (.conj (.var p) (.neg (.var p)))) :=
  ProvableWorld.taut fun v => by simp

/-- Whenever `Ap a` has an atom `p`, `.top` is provably equivalent to $p \lor \neg p$. -/
theorem provableAgent_top_biImp_var_disj_neg (p : Ap a) :
    ProvableAgent (ApE := ApE)
      ((AgentFormula.top : AgentFormula A Ap ApE a).biImp (.disj (.var p) (.neg (.var p)))) :=
  ProvableAgent.taut fun v => by simp [em]

/-- Whenever `ApE` has an atom `p`, `.top` is provably equivalent to $p \lor \neg p$. -/
theorem provableWorld_top_biImp_var_disj_neg (p : ApE) :
    ProvableWorld (A := A) (Ap := Ap)
      ((WorldFormula.top : WorldFormula A Ap ApE).biImp (.disj (.var p) (.neg (.var p)))) :=
  ProvableWorld.taut fun v => by simp [em]

/-- Ex falso from contradictory derivable agent formulas. -/
theorem provableAgent_absurd {φ ψ : AgentFormula A Ap ApE a}
    (hφ : ProvableAgent φ) (hneg : ProvableAgent φ.neg) : ProvableAgent ψ :=
  ProvableAgent.mp (ProvableAgent.mp (ProvableAgent.taut fun v => by simp; tauto) hφ) hneg
/-- Ex falso from contradictory derivable world formulas. -/
theorem provableWorld_absurd {Φ Ψ : WorldFormula A Ap ApE}
    (hΦ : ProvableWorld Φ) (hneg : ProvableWorld Φ.neg) : ProvableWorld Ψ :=
  ProvableWorld.mp (ProvableWorld.mp (ProvableWorld.taut fun v => by simp; tauto) hΦ) hneg

/-- Double-negation elimination for agent formulas. -/
theorem provableAgent_dne {φ : AgentFormula A Ap ApE a} (h : ProvableAgent φ.neg.neg) :
    ProvableAgent φ := ProvableAgent.mp (ProvableAgent.taut fun v => by simp) h
/-- Double-negation elimination for world formulas. -/
theorem provableWorld_dne {Φ : WorldFormula A Ap ApE} (h : ProvableWorld Φ.neg.neg) :
    ProvableWorld Φ := ProvableWorld.mp (ProvableWorld.taut fun v => by simp) h

/-- Transitivity (cut) of derivable implication for agent formulas. -/
theorem provableAgent_imp_trans {φ ψ χ : AgentFormula A Ap ApE a}
    (h₁ : ProvableAgent (φ.imp ψ)) (h₂ : ProvableAgent (ψ.imp χ)) : ProvableAgent (φ.imp χ) :=
  ProvableAgent.mp (ProvableAgent.mp (ProvableAgent.taut fun v => by simp; tauto) h₁) h₂
/-- Transitivity (cut) of derivable implication for world formulas. -/
theorem provableWorld_imp_trans {Φ Ψ Χ : WorldFormula A Ap ApE}
    (h₁ : ProvableWorld (Φ.imp Ψ)) (h₂ : ProvableWorld (Ψ.imp Χ)) : ProvableWorld (Φ.imp Χ) :=
  ProvableWorld.mp (ProvableWorld.mp (ProvableWorld.taut fun v => by simp; tauto) h₁) h₂

/-- Left conjunction projection for agent formulas. -/
theorem provableAgent_conj_fst (φ ψ : AgentFormula A Ap ApE a) :
    ProvableAgent ((φ.conj ψ).imp φ) := ProvableAgent.taut fun v => by simp; tauto
/-- Right conjunction projection for agent formulas. -/
theorem provableAgent_conj_snd (φ ψ : AgentFormula A Ap ApE a) :
    ProvableAgent ((φ.conj ψ).imp ψ) := ProvableAgent.taut fun v => by simp
/-- Left conjunction projection for world formulas. -/
theorem provableWorld_conj_fst (Φ Ψ : WorldFormula A Ap ApE) :
    ProvableWorld ((Φ.conj Ψ).imp Φ) := ProvableWorld.taut fun v => by simp; tauto
/-- Right conjunction projection for world formulas. -/
theorem provableWorld_conj_snd (Φ Ψ : WorldFormula A Ap ApE) :
    ProvableWorld ((Φ.conj Ψ).imp Ψ) := ProvableWorld.taut fun v => by simp

/-- Conjunction introduction for agent formulas. -/
theorem provableAgent_conj_intro {φ ψ : AgentFormula A Ap ApE a}
    (h₁ : ProvableAgent φ) (h₂ : ProvableAgent ψ) : ProvableAgent (φ.conj ψ) :=
  ProvableAgent.mp (ProvableAgent.mp (ProvableAgent.taut fun v => by simp; tauto) h₁) h₂
/-- Conjunction introduction for world formulas. -/
theorem provableWorld_conj_intro {Φ Ψ : WorldFormula A Ap ApE}
    (h₁ : ProvableWorld Φ) (h₂ : ProvableWorld Ψ) : ProvableWorld (Φ.conj Ψ) :=
  ProvableWorld.mp (ProvableWorld.mp (ProvableWorld.taut fun v => by simp; tauto) h₁) h₂
/-- Conditional conjunction introduction for agent formulas. -/
theorem provableAgent_imp_conj {χ φ ψ : AgentFormula A Ap ApE a}
    (h₁ : ProvableAgent (χ.imp φ)) (h₂ : ProvableAgent (χ.imp ψ)) :
    ProvableAgent (χ.imp (φ.conj ψ)) :=
  ProvableAgent.mp (ProvableAgent.mp (ProvableAgent.taut fun v => by simp; tauto) h₁) h₂
/-- Conditional conjunction introduction for world formulas. -/
theorem provableWorld_imp_conj {Χ Φ Ψ : WorldFormula A Ap ApE}
    (h₁ : ProvableWorld (Χ.imp Φ)) (h₂ : ProvableWorld (Χ.imp Ψ)) :
    ProvableWorld (Χ.imp (Φ.conj Ψ)) :=
  ProvableWorld.mp (ProvableWorld.mp (ProvableWorld.taut fun v => by simp; tauto) h₁) h₂

/-- Bi-implication introduction for agent formulas. -/
theorem provableAgent_biImp_intro {φ ψ : AgentFormula A Ap ApE a}
    (h₁ : ProvableAgent (φ.imp ψ)) (h₂ : ProvableAgent (ψ.imp φ)) :
    ProvableAgent (φ.biImp ψ) := by
  rw [AgentFormula.biImp_def]; exact provableAgent_conj_intro h₁ h₂
/-- Bi-implication introduction for world formulas. -/
theorem provableWorld_biImp_intro {Φ Ψ : WorldFormula A Ap ApE}
    (h₁ : ProvableWorld (Φ.imp Ψ)) (h₂ : ProvableWorld (Ψ.imp Φ)) :
    ProvableWorld (Φ.biImp Ψ) := by
  rw [WorldFormula.biImp_def]; exact provableWorld_conj_intro h₁ h₂
/-- Forward implication extraction from an agent bi-implication. -/
theorem provableAgent_biImp_mp {φ ψ : AgentFormula A Ap ApE a} (h : ProvableAgent (φ.biImp ψ)) :
    ProvableAgent (φ.imp ψ) := ProvableAgent.mp (ProvableAgent.taut fun v => by simp; tauto) h
/-- Backward implication extraction from an agent bi-implication. -/
theorem provableAgent_biImp_mpr {φ ψ : AgentFormula A Ap ApE a} (h : ProvableAgent (φ.biImp ψ)) :
    ProvableAgent (ψ.imp φ) := ProvableAgent.mp (ProvableAgent.taut fun v => by simp; tauto) h
/-- Forward implication extraction from a world bi-implication. -/
theorem provableWorld_biImp_mp {Φ Ψ : WorldFormula A Ap ApE} (h : ProvableWorld (Φ.biImp Ψ)) :
    ProvableWorld (Φ.imp Ψ) := ProvableWorld.mp (ProvableWorld.taut fun v => by simp; tauto) h
/-- Backward implication extraction from a world bi-implication. -/
theorem provableWorld_biImp_mpr {Φ Ψ : WorldFormula A Ap ApE} (h : ProvableWorld (Φ.biImp Ψ)) :
    ProvableWorld (Ψ.imp Φ) := ProvableWorld.mp (ProvableWorld.taut fun v => by simp; tauto) h

/-- Equivalence of `conjList (φs ++ ψs)` and `(conjList φs).conj (conjList ψs)`. -/
theorem provableAgent_conjList_append (φs ψs : List (AgentFormula A Ap ApE a)) :
    ProvableAgent ((AgentFormula.conjList (φs ++ ψs)).biImp
      ((AgentFormula.conjList φs).conj (AgentFormula.conjList ψs))) :=
  ProvableAgent.taut fun v => by simp [or_imp, forall_and]
/-- Equivalence of `conjList (Φs ++ Ψs)` and `(conjList Φs).conj (conjList Ψs)`. -/
theorem provableWorld_conjList_append (Φs Ψs : List (WorldFormula A Ap ApE)) :
    ProvableWorld ((WorldFormula.conjList (Φs ++ Ψs)).biImp
      ((WorldFormula.conjList Φs).conj (WorldFormula.conjList Ψs))) :=
  ProvableWorld.taut fun v => by simp [or_imp, forall_and]

/-- Membership projection from `AgentFormula.conjList φs`. -/
theorem provableAgent_conjList_mem {φs : List (AgentFormula A Ap ApE a)} {φ} (hmem : φ ∈ φs) :
    ProvableAgent ((AgentFormula.conjList φs).imp φ) := ProvableAgent.taut fun v => by
  simp only [AgentFormula.propEval_imp, AgentFormula.propEval_conjList]; exact fun h => h _ hmem
/-- Membership projection from `WorldFormula.conjList Φs`. -/
theorem provableWorld_conjList_mem {Φs : List (WorldFormula A Ap ApE)} {Φ} (hmem : Φ ∈ Φs) :
    ProvableWorld ((WorldFormula.conjList Φs).imp Φ) := ProvableWorld.taut fun v => by
  simp only [WorldFormula.propEval_imp, WorldFormula.propEval_conjList]; exact fun h => h _ hmem

/-- List-conjunction introduction for agent formulas. -/
theorem provableAgent_imp_conjList {χ : AgentFormula A Ap ApE a}
    (φs : List (AgentFormula A Ap ApE a)) (h : ∀ φ ∈ φs, ProvableAgent (χ.imp φ)) :
    ProvableAgent (χ.imp (AgentFormula.conjList φs)) := by
  induction φs with
  | nil => exact ProvableAgent.taut fun v => by simp
  | cons φ φs ih =>
    rw [AgentFormula.conjList_cons]
    exact provableAgent_imp_conj
      (h φ List.mem_cons_self) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- List-conjunction introduction for world formulas. -/
theorem provableWorld_imp_conjList {Χ : WorldFormula A Ap ApE}
    (Φs : List (WorldFormula A Ap ApE)) (h : ∀ Φ ∈ Φs, ProvableWorld (Χ.imp Φ)) :
    ProvableWorld (Χ.imp (WorldFormula.conjList Φs)) := by
  induction Φs with
  | nil => exact ProvableWorld.taut fun v => by simp
  | cons Φ Φs ih =>
    rw [WorldFormula.conjList_cons]
    exact provableWorld_imp_conj
      (h Φ List.mem_cons_self) (ih fun Ψ hΨ => h Ψ (List.mem_cons_of_mem _ hΨ))

/-- Elimination of `WorldFormula.disjList` from elementwise implications. -/
theorem provableWorld_disjList_imp {Ψ : WorldFormula A Ap ApE}
    (Φs : List (WorldFormula A Ap ApE)) (h : ∀ Φ ∈ Φs, ProvableWorld (Φ.imp Ψ)) :
    ProvableWorld ((WorldFormula.disjList Φs).imp Ψ) := by
  induction Φs with
  | nil => exact ProvableWorld.taut fun v => by simp
  | cons Φ Φs ih =>
    rw [WorldFormula.disjList_cons]
    exact ProvableWorld.mp
      (ProvableWorld.mp (ProvableWorld.taut fun v => by simp; tauto) (h Φ List.mem_cons_self))
      (ih fun Χ hΧ => h Χ (List.mem_cons_of_mem _ hΧ))

end PropositionalHelpers

/-! ### Propositions 13–15 and Appendices A.1–A.2: Derived Modal Laws -/

section ModalLaws
variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}

/-- Distribution of $\mathsf{A}_a$ over conjunction. -/
theorem provable_forallAgent_conj_iff (φ ψ : AgentFormula A Ap ApE a) :
    ProvableWorld ((WorldFormula.forallAgent a (φ.conj ψ)).biImp
      ((WorldFormula.forallAgent a φ).conj (.forallAgent a ψ))) := by
  have hL := provableWorld_imp_conj (ProvableWorld.rm_forallAgent (provableAgent_conj_fst φ ψ))
    (ProvableWorld.rm_forallAgent (provableAgent_conj_snd φ ψ))
  have h3 := provableAgent_imp_conj
    (ProvableAgent.rm_diaWorld a (provableWorld_conj_fst (.forallAgent a φ) (.forallAgent a ψ)))
    (ProvableAgent.rm_diaWorld a (provableWorld_conj_snd (.forallAgent a φ) (.forallAgent a ψ)))
  have h4 := provableAgent_imp_conj
    (provableAgent_imp_trans (provableAgent_conj_fst _ _)
      (ProvableAgent.adj1_mp (provableWorld_imp_self (.forallAgent a φ))))
    (provableAgent_imp_trans (provableAgent_conj_snd _ _)
      (ProvableAgent.adj1_mp (provableWorld_imp_self (.forallAgent a ψ))))
  exact provableWorld_biImp_intro hL (ProvableWorld.adj1_mpr (provableAgent_imp_trans h3 h4))

/-- Distribution of $\mathsf{K}_a$ over conjunction. -/
theorem provable_boxWorld_conj_iff (a : A) (Φ Ψ : WorldFormula A Ap ApE) :
    ProvableAgent ((AgentFormula.boxWorld a (Φ.conj Ψ)).biImp
      ((AgentFormula.boxWorld a Φ).conj (.boxWorld a Ψ))) := by
  have hL := provableAgent_imp_conj (ProvableAgent.rm_boxWorld a (provableWorld_conj_fst Φ Ψ))
    (ProvableAgent.rm_boxWorld a (provableWorld_conj_snd Φ Ψ))
  have h3 := provableWorld_imp_conj
    (ProvableWorld.rm_existsAgent (provableAgent_conj_fst (.boxWorld a Φ) (.boxWorld a Ψ)))
    (ProvableWorld.rm_existsAgent (provableAgent_conj_snd (.boxWorld a Φ) (.boxWorld a Ψ)))
  have h4 := provableWorld_imp_conj
    (provableWorld_imp_trans (provableWorld_conj_fst _ _)
      (ProvableWorld.adj2_mp (provableAgent_imp_self (.boxWorld a Φ))))
    (provableWorld_imp_trans (provableWorld_conj_snd _ _)
      (ProvableWorld.adj2_mp (provableAgent_imp_self (.boxWorld a Ψ))))
  exact provableAgent_biImp_intro hL (ProvableAgent.adj2_mpr (provableWorld_imp_trans h3 h4))

/-- Distribution axiom $\mathsf{K}$ for the universal agent modality $\mathsf{A}_a$. -/
theorem provable_K_forallAgent (φ ψ : AgentFormula A Ap ApE a) :
    ProvableWorld ((WorldFormula.forallAgent a (φ.imp ψ)).imp
      ((WorldFormula.forallAgent a φ).imp (.forallAgent a ψ))) :=
  ProvableWorld.mp (ProvableWorld.taut fun v => by simp)
    (provableWorld_imp_trans (provableWorld_biImp_mpr (provable_forallAgent_conj_iff (φ.imp ψ) φ))
      (ProvableWorld.rm_forallAgent
        (ProvableAgent.taut (φ := ((φ.imp ψ).conj φ).imp ψ) fun v => by simp)))

/-- Distribution axiom $\mathsf{K}$ for the universal world modality $\mathsf{K}_a$. -/
theorem provable_K_boxWorld (a : A) (Φ Ψ : WorldFormula A Ap ApE) :
    ProvableAgent ((AgentFormula.boxWorld a (Φ.imp Ψ)).imp
      ((AgentFormula.boxWorld a Φ).imp (.boxWorld a Ψ))) :=
  ProvableAgent.mp (ProvableAgent.taut fun v => by simp)
    (provableAgent_imp_trans (provableAgent_biImp_mpr (provable_boxWorld_conj_iff a (Φ.imp Ψ) Φ))
      (ProvableAgent.rm_boxWorld a
        (ProvableWorld.taut (Φ := ((Φ.imp Ψ).conj Φ).imp Ψ) fun v => by simp)))

/-- Distribution of $\mathsf{A}_a$ over finite conjunction lists. -/
theorem provable_forallAgent_conjList (φs : List (AgentFormula A Ap ApE a)) :
    ProvableWorld ((WorldFormula.conjList (φs.map (WorldFormula.forallAgent a))).imp
      (.forallAgent a (AgentFormula.conjList φs))) := by
  induction φs with
  | nil =>
      rw [List.map_nil, WorldFormula.conjList_nil, AgentFormula.conjList_nil]
      exact ProvableWorld.mp (ProvableWorld.taut fun v => by simp)
        (ProvableWorld.nec_world (provableAgent_top (a := a)))
  | cons φ φs ih =>
      rw [List.map_cons, WorldFormula.conjList_cons, AgentFormula.conjList_cons]
      exact provableWorld_imp_trans
        (provableWorld_imp_conj (provableWorld_conj_fst (WorldFormula.forallAgent a φ) _)
          (provableWorld_imp_trans (provableWorld_conj_snd _ _) ih))
        (provableWorld_biImp_mpr (provable_forallAgent_conj_iff φ (.conjList φs)))

/-- Distribution of $\mathsf{K}_a$ over finite conjunction lists. -/
theorem provable_boxWorld_conjList (a : A) (Φs : List (WorldFormula A Ap ApE)) :
    ProvableAgent ((AgentFormula.conjList (Φs.map (AgentFormula.boxWorld a))).imp
      (.boxWorld a (WorldFormula.conjList Φs))) := by
  induction Φs with
  | nil =>
      rw [List.map_nil, AgentFormula.conjList_nil, WorldFormula.conjList_nil]
      exact ProvableAgent.mp (ProvableAgent.taut fun v => by simp)
        (ProvableAgent.nec_agent a provableWorld_top)
  | cons Φ Φs ih =>
      rw [List.map_cons, AgentFormula.conjList_cons, WorldFormula.conjList_cons]
      exact provableAgent_imp_trans
        (provableAgent_imp_conj (provableAgent_conj_fst (AgentFormula.boxWorld a Φ) _)
          (provableAgent_imp_trans (provableAgent_conj_snd _ _) ih))
        (provableAgent_biImp_mpr (provable_boxWorld_conj_iff a Φ (.conjList Φs)))

/-- Interaction law $\vdash_e \mathsf{E}_a \varphi \to \mathsf{A}_a \varphi$. -/
theorem provable_existsAgent_imp_forallAgent (φ : AgentFormula A Ap ApE a) :
    ProvableWorld ((WorldFormula.existsAgent a φ).imp (.forallAgent a φ)) :=
  ProvableWorld.adj1_mpr (ProvableAgent.ax_functionality φ)

/-- Positive introspection for the universal world modality $\mathsf{K}_a$. -/
theorem provable_boxWorld_imp_boxWorld_existsAgent_boxWorld (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableAgent
      ((AgentFormula.boxWorld a Φ).imp (.boxWorld a (.existsAgent a (.boxWorld a Φ)))) :=
  ProvableAgent.adj2_mpr (provableWorld_imp_self (.existsAgent a (.boxWorld a Φ)))

/-- Veracity law $\vdash_e \mathsf{E}_a \mathsf{K}_a \Phi \to \Phi$. -/
theorem provable_existsAgent_boxWorld_imp (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld ((WorldFormula.existsAgent a (.boxWorld a Φ)).imp Φ) :=
  ProvableWorld.adj2_mp (provableAgent_imp_self (.boxWorld a Φ))

/-- Possibility interaction $\vdash_e \Phi \to \mathsf{A}_a \widehat{\mathsf{K}}_a \Phi$. -/
theorem provable_imp_forallAgent_diaWorld (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld (Φ.imp (.forallAgent a (.diaWorld a Φ))) :=
  ProvableWorld.adj1_mpr (provableAgent_imp_self (.diaWorld a Φ))

/-- Local-fact introspection $\vdash_a \varphi \to \mathsf{K}_a \mathsf{E}_a \varphi$. -/
theorem provable_imp_boxWorld_existsAgent (φ : AgentFormula A Ap ApE a) :
    ProvableAgent (φ.imp (.boxWorld a (.existsAgent a φ))) :=
  ProvableAgent.adj2_mpr (provableWorld_imp_self (.existsAgent a φ))

/-- Modal axiom $\mathsf{D}$: $\vdash_a \mathsf{K}_a \Phi \to \widehat{\mathsf{K}}_a \Phi$. -/
theorem provable_boxWorld_imp_diaWorld (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableAgent ((AgentFormula.boxWorld a Φ).imp (.diaWorld a Φ)) :=
  provableAgent_imp_trans (ProvableAgent.ax_surjectivity (.boxWorld a Φ))
    (ProvableAgent.adj1_mp (provableWorld_imp_trans
      (provable_existsAgent_boxWorld_imp a Φ) (provable_imp_forallAgent_diaWorld a Φ)))

/-- General locality principle for any agent formula $\varphi$. -/
theorem provable_locality (φ : AgentFormula A Ap ApE a) :
    ProvableAgent ((AgentFormula.boxWorld a (.existsAgent a φ)).disj
      (.boxWorld a (.existsAgent a φ.neg))) :=
  ProvableAgent.mp (ProvableAgent.taut fun v => by simp [WorldFormula.forallAgent_def]; tauto)
    (provableAgent_imp_trans (ProvableAgent.adj1_mp (provableWorld_imp_self (.forallAgent a φ)))
      (provable_imp_boxWorld_existsAgent φ))

/-- Atomic locality principle for agent propositions $p_a$. -/
theorem provable_locality_var (p : Ap a) :
    ProvableAgent (ApE := ApE) ((AgentFormula.boxWorld a (.existsAgent a (.var p))).disj
      (.boxWorld a (.existsAgent a (AgentFormula.var p).neg))) :=
  provable_locality (.var p)

end ModalLaws

end Papers.arxiv_2308_00477
