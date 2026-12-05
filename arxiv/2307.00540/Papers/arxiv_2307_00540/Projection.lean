module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josu Oca, Montserrat Hermo, Alexander
   Bolotov, "A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems",
   arXiv:2307.00540, https://arxiv.org/abs/2307.00540. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00540.TraceAlgebra
public import Mathlib.Data.Finset.Basic
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Tactic.FinCases

/-!
# Projection Formulae, Characterization Lemmas, and Literal-Conjunction Properties

This module formalizes Definition 10 (`def:not`), Lemmas 2–4 (`lem:totallynew`, `lem: auxiliar`,
`lem:important`), Lemma 6 (`lem:first`), Corollary 1 (`cor:first`), Lemma 7 (`lem:alg-first`),
Lemma 8 (`lem:alg-second`), and Lemma 9 (`lem:trivial`) from Section 2 of Oca, Hermo, and
Bolotov (`arXiv:2307.00540`).

For Lemma 9(ii) (`lem:trivial`, item `(ii)`), we prove a counterexample showing that the literal
statement does not hold in general (even for a realisable formula with nonempty environment and
system alphabets), together with a sharp repaired version holding when the constrained literals
are independent of `W ∪ {z}`.

## Main definitions

- `Papers.arxiv_2307_00540.projFormula`, `projFormulaFinset`, `embedFormula`: Projection
  formulae `φ'_W` and unprimed embedding `φ` in `ExtVar E S` (Definition 10, `def:not`).
- `Papers.arxiv_2307_00540.restrictUnprimed`, `unprimeTrace`: Restriction of extended traces
  to unprimed (`α ↾ 𝒮`) and `W`-renamed system traces.
- `Papers.arxiv_2307_00540.SysLiteral`, `alwaysLiterals`: System variable literals and
  conjunction formulae `Λ_r = □(ℓ₁ ∧ ⋯ ∧ ℓ_r)`.

## Main results

- `Papers.arxiv_2307_00540.mem_traceJoin_of_sat_projFormula_and`: Lemma 2 (`lem:totallynew`).
- `Papers.arxiv_2307_00540.exists_extTrace_sat_projFormula_and`: Lemma 3 (`lem: auxiliar`).
- `Papers.arxiv_2307_00540.exists_extTrace_extend_compl`: Lemma 4 (`lem:important`).
- `Papers.arxiv_2307_00540.isIndependent_iff_forall_sat_projFormula`: Lemma 6 (`lem:first`).
- `Papers.arxiv_2307_00540.isDependent_iff_exists_sat_projFormula_neg`: Corollary 1
  (`cor:first`).
- `Papers.arxiv_2307_00540.exists_differing_var_of_isDependent`: Lemma 7 (`lem:alg-first`).
- `Papers.arxiv_2307_00540.isCertifiedDependent_of_unsat_eq`: Lemma 8 (`lem:alg-second`).
- `Papers.arxiv_2307_00540.isIndependent_and_alwaysLiterals`: Lemma 9(i) (`lem:trivial`).
- `Papers.arxiv_2307_00540.not_lemma_trivial_ii`: Refutation of literal Lemma 9(ii).
- `Papers.arxiv_2307_00540.isCertifiedDependent_of_and_alwaysLiterals_of_independent`: Sharp
  repair of Lemma 9(ii).
-/

public section

namespace Papers.arxiv_2307_00540

universe u v

variable {E : Type u} {S : Type v}

/-! ### Projection formulae and extended-trace semantics (Definition 10, `def:not`) -/

/-- Variable renaming sending each `s ∈ W` to its primed copy `ExtVar.primed s`, leaving
environment variables and `s ∉ W` unprimed. -/
noncomputable def projRename (W : Set S) : E ⊕ S → ExtVar E S
  | .inl e => .env e
  | .inr s => @ite _ (s ∈ W) (Classical.propDecidable _) (.primed s) (.sys s)

/-- Computable `Finset` variant of `projRename`. -/
def projRenameFinset [DecidableEq S] (W : Finset S) : E ⊕ S → ExtVar E S
  | .inl e => .env e
  | .inr s => if s ∈ W then .primed s else .sys s

theorem projRenameFinset_eq [DecidableEq S] (W : Finset S) :
    projRenameFinset (E := E) W = projRename (W : Set S) := by
  funext v
  cases v with
  | inl e => rfl
  | inr s =>
    simp [projRenameFinset, projRename]

/-- Unprimed embedding `ℰ ∪ 𝒮 ↪ ℰ ∪ 𝒮 ∪ 𝒮'`. -/
def embedRename : E ⊕ S → ExtVar E S
  | .inl e => .env e
  | .inr s => .sys s

/-- Projection formula `φ'_W` obtained by replacing each `w ∈ W` with its primed copy `w'`
(Definition 10, `def:not`). -/
noncomputable def projFormula (W : Set S) (φ : LTLFormula (E ⊕ S)) : LTLFormula (ExtVar E S) :=
  φ.map (projRename W)

/-- Computable `Finset` projection formula `φ'_W`. -/
def projFormulaFinset [DecidableEq S] (W : Finset S) (φ : LTLFormula (E ⊕ S)) :
    LTLFormula (ExtVar E S) :=
  φ.map (projRenameFinset W)

theorem projFormulaFinset_eq [DecidableEq S] (W : Finset S) (φ : LTLFormula (E ⊕ S)) :
    projFormulaFinset W φ = projFormula (W : Set S) φ := by
  simp [projFormulaFinset, projFormula, projRenameFinset_eq]

/-- Embedding of an unprimed formula `φ` into the extended alphabet `ℰ ∪ 𝒮 ∪ 𝒮'`. -/
def embedFormula (φ : LTLFormula (E ⊕ S)) : LTLFormula (ExtVar E S) :=
  φ.map embedRename

@[simp]
theorem size_projFormula (W : Set S) (φ : LTLFormula (E ⊕ S)) :
    (projFormula W φ).size = φ.size := by
  simp [projFormula]

@[simp]
theorem size_projFormulaFinset [DecidableEq S] (W : Finset S) (φ : LTLFormula (E ⊕ S)) :
    (projFormulaFinset W φ).size = φ.size := by
  simp [projFormulaFinset]

@[simp]
theorem size_embedFormula (φ : LTLFormula (E ⊕ S)) :
    (embedFormula φ).size = φ.size := by
  simp [embedFormula]

@[simp]
theorem projFormula_empty (φ : LTLFormula (E ⊕ S)) :
    projFormula (∅ : Set S) φ = embedFormula φ := by
  have h : projRename (E := E) (∅ : Set S) = embedRename := by
    funext v
    cases v <;> simp [projRename, embedRename]
  simp [projFormula, embedFormula, h]

@[simp]
theorem projFormula_and (W : Set S) (φ ψ : LTLFormula (E ⊕ S)) :
    projFormula W (φ.and ψ) = (projFormula W φ).and (projFormula W ψ) := by rfl

@[simp]
theorem embedFormula_and (φ ψ : LTLFormula (E ⊕ S)) :
    embedFormula (φ.and ψ) = (embedFormula φ).and (embedFormula ψ) := by rfl

/-- Restriction `α ↾ 𝒮` of an extended trace over `ℰ ∪ 𝒮 ∪ 𝒮'` to unprimed variables `ℰ ∪ 𝒮`. -/
def restrictUnprimed (α : ExtTrace E S) : SystemTrace E S :=
  α.map (embedRename ⁻¹' ·)

@[simp]
theorem mem_restrictUnprimed_inl_iff (α : ExtTrace E S) (i : ℕ) (e : E) :
    Sum.inl e ∈ restrictUnprimed α i ↔ ExtVar.env e ∈ α i := by
  simp [restrictUnprimed, embedRename, Cslib.ωSequence.get_map]

@[simp]
theorem mem_restrictUnprimed_inr_iff (α : ExtTrace E S) (i : ℕ) (s : S) :
    Sum.inr s ∈ restrictUnprimed α i ↔ ExtVar.sys s ∈ α i := by
  simp [restrictUnprimed, embedRename, Cslib.ωSequence.get_map]

/-- The unprimed trace induced by reading primed variables on `W` and unprimed variables
elsewhere. -/
noncomputable def unprimeTrace (W : Set S) (α : ExtTrace E S) : SystemTrace E S :=
  α.map (projRename W ⁻¹' ·)

@[simp]
theorem mem_unprimeTrace_inl_iff (W : Set S) (α : ExtTrace E S) (i : ℕ) (e : E) :
    Sum.inl e ∈ unprimeTrace W α i ↔ ExtVar.env e ∈ α i := by
  simp [unprimeTrace, projRename, Cslib.ωSequence.get_map]

theorem mem_unprimeTrace_inr_of_mem {W : Set S} {s : S} (hs : s ∈ W)
    (α : ExtTrace E S) (i : ℕ) :
    Sum.inr s ∈ unprimeTrace W α i ↔ ExtVar.primed s ∈ α i := by
  simp [unprimeTrace, projRename, hs, Cslib.ωSequence.get_map]

theorem mem_unprimeTrace_inr_of_not_mem {W : Set S} {s : S} (hs : s ∉ W)
    (α : ExtTrace E S) (i : ℕ) :
    Sum.inr s ∈ unprimeTrace W α i ↔ ExtVar.sys s ∈ α i := by
  simp [unprimeTrace, projRename, hs, Cslib.ωSequence.get_map]

theorem sat_projFormula_iff (W : Set S) (α : ExtTrace E S) (φ : LTLFormula (E ⊕ S)) :
    Sat α (projFormula W φ) ↔ Sat (unprimeTrace W α) φ :=
  sat_map (projRename W) α φ

theorem sat_embedFormula_iff (α : ExtTrace E S) (φ : LTLFormula (E ⊕ S)) :
    Sat α (embedFormula φ) ↔ Sat (restrictUnprimed α) φ :=
  sat_map embedRename α φ

theorem traceProj_unprimeTrace_of_disjoint {U W : Set S} (hdisj : Disjoint U W)
    (α : ExtTrace E S) :
    traceProj U (unprimeTrace W α) = traceProj U (restrictUnprimed α) := by
  apply Cslib.ωSequence.ext
  intro i
  ext v
  cases v with
  | inl e => simp
  | inr s =>
    simp only [mem_traceProj_inr_iff, mem_restrictUnprimed_inr_iff]
    by_cases hsU : s ∈ U
    · have hsW : s ∉ W := Set.disjoint_left.mp hdisj hsU
      simp [mem_unprimeTrace_inr_of_not_mem hsW, hsU]
    · simp [hsU]

/-! ### Lemmas 2–4, Lemma 6, Corollary 1, Lemma 7 -/

/-- Lemma 2 (`lem:totallynew`):
If `U ∩ W = ∅` and `α ⊨ φ'_U ∧ φ'_W`, then `α ↾ (U ∪ W) ∈ (Σ_φ ↾ U) ⋈ (Σ_φ ↾ W)`. -/
theorem mem_traceJoin_of_sat_projFormula_and (φ : LTLFormula (E ⊕ S)) {U W : Set S}
    (hdisj : Disjoint U W) {α : ExtTrace E S}
    (hα : Sat α ((projFormula U φ).and (projFormula W φ))) :
    traceProj (U ∪ W) (restrictUnprimed α) ∈
      traceJoin U W (traceSetProj U (models φ)) (traceSetProj W (models φ)) := by
  rw [sat_and] at hα
  rcases hα with ⟨hU, hW⟩
  rw [sat_projFormula_iff] at hU hW
  rw [mem_traceJoin_iff]
  refine ⟨isTraceOver_traceProj (U ∪ W) (restrictUnprimed α), ?_, ?_⟩
  · rw [traceProj_traceProj_of_subset Set.subset_union_left, mem_traceSetProj_iff]
    refine ⟨unprimeTrace W α, mem_models_iff.mpr hW, ?_⟩
    exact traceProj_unprimeTrace_of_disjoint hdisj α
  · rw [traceProj_traceProj_of_subset Set.subset_union_right, mem_traceSetProj_iff]
    refine ⟨unprimeTrace U α, mem_models_iff.mpr hU, ?_⟩
    exact traceProj_unprimeTrace_of_disjoint hdisj.symm α

/-- Lemma 3 (`lem: auxiliar`):
Given pairwise disjoint `U, W, Y` partitioning `𝒮`, if
`α ∈ (Σ_φ ↾ (U ∪ Y)) ⋈ (Σ_φ ↾ (Y ∪ W))`, then there exists an extension `α̂` of `α`
(`restrictUnprimed α̂ = α`) such that `α̂ ⊨ φ'_U ∧ φ'_W`. -/
theorem exists_extTrace_sat_projFormula_and (φ : LTLFormula (E ⊕ S)) {U W Y : Set S}
    (hUW : Disjoint U W) (hcover : U ∪ W ∪ Y = Set.univ) {α : SystemTrace E S}
    (hα : α ∈ traceJoin (U ∪ Y) (Y ∪ W)
      (traceSetProj (U ∪ Y) (models φ)) (traceSetProj (Y ∪ W) (models φ))) :
    ∃ αhat : ExtTrace E S,
      restrictUnprimed αhat = α ∧
      Sat αhat ((projFormula U φ).and (projFormula W φ)) := by
  rw [mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff] at hα
  rcases hα with ⟨_, ⟨αw, hαw, hprojw⟩, ⟨αu, hαu, hproju⟩⟩
  rw [mem_models_iff] at hαw hαu
  let αhat : ExtTrace E S :=
    ⟨fun i => {v | match v with
      | .env e => Sum.inl e ∈ α i
      | .sys s => Sum.inr s ∈ α i
      | .primed s => (s ∈ U ∧ Sum.inr s ∈ αu i) ∨ (s ∈ W ∧ Sum.inr s ∈ αw i)}⟩
  have hrest : restrictUnprimed αhat = α := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v <;> simp [αhat]
  have hunpU : unprimeTrace U αhat = αu := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e =>
      have h := congrArg (fun t => Sum.inl e ∈ t i) hproju
      simp only [mem_traceProj_inl_iff] at h
      simpa [αhat] using h.symm
    | inr s =>
      by_cases hsU : s ∈ U
      · rw [mem_unprimeTrace_inr_of_mem hsU]
        have hsW : s ∉ W := Set.disjoint_left.mp hUW hsU
        simp [αhat, hsU, hsW]
      · rw [mem_unprimeTrace_inr_of_not_mem hsU]
        have hsYW : s ∈ Y ∪ W := by
          have hmem : s ∈ U ∪ W ∪ Y := by rw [hcover]; trivial
          rcases hmem with (hU | hW) | hY
          · exact (hsU hU).elim
          · exact Or.inr hW
          · exact Or.inl hY
        have h := congrArg (fun t => Sum.inr s ∈ t i) hproju
        simp only [mem_traceProj_inr_iff, hsYW, and_true] at h
        simpa [αhat] using h.symm
  have hunpW : unprimeTrace W αhat = αw := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e =>
      have h := congrArg (fun t => Sum.inl e ∈ t i) hprojw
      simp only [mem_traceProj_inl_iff] at h
      simpa [αhat] using h.symm
    | inr s =>
      by_cases hsW : s ∈ W
      · rw [mem_unprimeTrace_inr_of_mem hsW]
        have hsU : s ∉ U := Set.disjoint_right.mp hUW hsW
        simp [αhat, hsU, hsW]
      · rw [mem_unprimeTrace_inr_of_not_mem hsW]
        have hsUY : s ∈ U ∪ Y := by
          have hmem : s ∈ U ∪ W ∪ Y := by rw [hcover]; trivial
          rcases hmem with (hU | hW) | hY
          · exact Or.inl hU
          · exact (hsW hW).elim
          · exact Or.inr hY
        have h := congrArg (fun t => Sum.inr s ∈ t i) hprojw
        simp only [mem_traceProj_inr_iff, hsUY, and_true] at h
        simpa [αhat] using h.symm
  refine ⟨αhat, hrest, sat_and _ _ _ |>.mpr ⟨?_, ?_⟩⟩
  · rw [sat_projFormula_iff, hunpU]; exact hαu
  · rw [sat_projFormula_iff, hunpW]; exact hαw

/-- Lemma 4 (`lem:important`):
If `U ∩ W = ∅` and `α ⊨ φ'_U ∧ φ'_W`, then there exists an extended trace `α̂` agreeing with `α`
on all unprimed variables and on `(U ∪ W)'`, setting `y' ↔ y` for `y ∉ U ∪ W`, such that
`α̂ ⊨ φ'_U ∧ φ'_{𝒮 \ U}`. -/
theorem exists_extTrace_extend_compl (φ : LTLFormula (E ⊕ S)) {U W : Set S}
    (hdisj : Disjoint U W) {α : ExtTrace E S}
    (hα : Sat α ((projFormula U φ).and (projFormula W φ))) :
    ∃ αhat : ExtTrace E S,
      restrictUnprimed αhat = restrictUnprimed α ∧
      (∀ s ∈ U ∪ W, ∀ i : ℕ, ExtVar.primed s ∈ αhat i ↔ ExtVar.primed s ∈ α i) ∧
      (∀ s ∉ U ∪ W, ∀ i : ℕ, ExtVar.primed s ∈ αhat i ↔ ExtVar.sys s ∈ αhat i) ∧
      Sat αhat ((projFormula U φ).and (projFormula Uᶜ φ)) := by
  rw [sat_and] at hα
  rcases hα with ⟨hU, hW⟩
  rw [sat_projFormula_iff] at hU hW
  let αhat : ExtTrace E S :=
    ⟨fun i => {v | match v with
      | .env e => ExtVar.env e ∈ α i
      | .sys s => ExtVar.sys s ∈ α i
      | .primed s => (s ∈ U ∪ W ∧ ExtVar.primed s ∈ α i) ∨
                     (s ∉ U ∪ W ∧ ExtVar.sys s ∈ α i)}⟩
  have hrest : restrictUnprimed αhat = restrictUnprimed α := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v <;> simp [αhat]
  have hprimedUW : ∀ s ∈ U ∪ W, ∀ i : ℕ, ExtVar.primed s ∈ αhat i ↔ ExtVar.primed s ∈ α i := by
    intro s hs i
    change (s ∈ U ∪ W ∧ ExtVar.primed s ∈ α i) ∨ (s ∉ U ∪ W ∧ ExtVar.sys s ∈ α i) ↔ _
    tauto
  have hprimedOut : ∀ s ∉ U ∪ W, ∀ i : ℕ, ExtVar.primed s ∈ αhat i ↔ ExtVar.sys s ∈ αhat i := by
    intro s hs i
    change (s ∈ U ∪ W ∧ ExtVar.primed s ∈ α i) ∨ (s ∉ U ∪ W ∧ ExtVar.sys s ∈ α i) ↔ _
    tauto
  have hunpU : unprimeTrace U αhat = unprimeTrace U α := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp [αhat]
    | inr s =>
      by_cases hsU : s ∈ U
      · rw [mem_unprimeTrace_inr_of_mem hsU, mem_unprimeTrace_inr_of_mem hsU]
        exact hprimedUW s (Or.inl hsU) i
      · rw [mem_unprimeTrace_inr_of_not_mem hsU, mem_unprimeTrace_inr_of_not_mem hsU]
        simp [αhat]
  have hunpUc : unprimeTrace Uᶜ αhat = unprimeTrace W α := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp [αhat]
    | inr s =>
      by_cases hsU : s ∈ U
      · have hsUc : s ∉ Uᶜ := fun h => h hsU
        have hsW : s ∉ W := Set.disjoint_left.mp hdisj hsU
        rw [mem_unprimeTrace_inr_of_not_mem hsUc, mem_unprimeTrace_inr_of_not_mem hsW]
        simp [αhat]
      · have hsUc : s ∈ Uᶜ := hsU
        rw [mem_unprimeTrace_inr_of_mem hsUc]
        by_cases hsW : s ∈ W
        · rw [mem_unprimeTrace_inr_of_mem hsW]
          exact hprimedUW s (Or.inr hsW) i
        · rw [mem_unprimeTrace_inr_of_not_mem hsW]
          have hsNotUW : s ∉ U ∪ W := by rintro (h | h) <;> contradiction
          exact hprimedOut s hsNotUW i
  refine ⟨αhat, hrest, hprimedUW, hprimedOut, sat_and _ _ _ |>.mpr ⟨?_, ?_⟩⟩
  · rw [sat_projFormula_iff, hunpU]; exact hU
  · rw [sat_projFormula_iff, hunpUc]; exact hW

/-- Lemma 6 (`lem:first`):
`W ⊆ 𝒮` is independent in `φ` if and only if for every extended trace `α`,
`α ⊨ φ'_W ∧ φ'_{𝒮 \ W}` implies `α ↾ 𝒮 ∈ Σ_φ`. -/
theorem isIndependent_iff_forall_sat_projFormula (φ : LTLFormula (E ⊕ S)) (W : Set S) :
    IsIndependent φ W ↔
      ∀ α : ExtTrace E S,
        Sat α ((projFormula W φ).and (projFormula Wᶜ φ)) →
        restrictUnprimed α ∈ models φ := by
  constructor
  · intro hInd α hα
    have hmem := mem_traceJoin_of_sat_projFormula_and φ disjoint_compl_right hα
    rw [Set.union_compl_self, traceProj_univ] at hmem
    rwa [isIndependent_iff.mp hInd] at hmem
  · intro hAll
    rw [isIndependent_iff_subset]
    intro γ hγ
    have hγ' : γ ∈ traceJoin (W ∪ ∅) (∅ ∪ Wᶜ)
        (traceSetProj (W ∪ ∅) (models φ)) (traceSetProj (∅ ∪ Wᶜ) (models φ)) := by
      simpa using hγ
    have hcover : W ∪ Wᶜ ∪ (∅ : Set S) = Set.univ := by simp
    obtain ⟨γhat, hrest, hsat⟩ :=
      exists_extTrace_sat_projFormula_and φ disjoint_compl_right hcover hγ'
    rw [← hrest]
    exact hAll γhat hsat

/-- Corollary 1 (`cor:first`):
`W ⊆ 𝒮` is dependent in `φ` if and only if there exists a trace `α` modelling
`φ'_W ∧ φ'_{𝒮 \ W} ∧ ¬φ`. -/
theorem isDependent_iff_exists_sat_projFormula_neg (φ : LTLFormula (E ⊕ S)) (W : Set S) :
    IsDependent φ W ↔
      ∃ α : ExtTrace E S,
        Sat α (((projFormula W φ).and (projFormula Wᶜ φ)).and (embedFormula φ).neg) := by
  rw [isDependent_iff, isIndependent_iff_forall_sat_projFormula]
  push Not
  constructor
  · rintro ⟨α, hsat, hnot⟩
    refine ⟨α, (sat_and _ _ _).mpr ⟨hsat, ?_⟩⟩
    rwa [sat_neg, sat_embedFormula_iff, ← mem_models_iff]
  · rintro ⟨α, hsat⟩
    rw [sat_and, sat_neg, sat_embedFormula_iff, ← mem_models_iff] at hsat
    exact ⟨α, hsat.1, hsat.2⟩

/-- Helper for Algorithm 1/2 loop invariant: any trace modelling `φ'_Y ∧ ¬φ` must disagree
between `v` and `v'` for some `v ∈ Y` at some state `i`. -/
theorem exists_differing_var_in_set (φ : LTLFormula (E ⊕ S)) {Y : Set S} {α : ExtTrace E S}
    (hY : Sat α (projFormula Y φ)) (hneg : Sat α (embedFormula φ).neg) :
    ∃ (i : ℕ) (v : S), v ∈ Y ∧ (ExtVar.primed v ∈ α i ↔ ExtVar.sys v ∉ α i) := by
  by_contra hno
  push Not at hno
  have heq : unprimeTrace Y α = restrictUnprimed α := by
    apply Cslib.ωSequence.ext
    intro i
    ext x
    cases x with
    | inl e => simp
    | inr s =>
      by_cases hsY : s ∈ Y
      · rw [mem_unprimeTrace_inr_of_mem hsY, mem_restrictUnprimed_inr_iff]
        have h := hno i s hsY
        tauto
      · rw [mem_unprimeTrace_inr_of_not_mem hsY, mem_restrictUnprimed_inr_iff]
  rw [sat_projFormula_iff, heq] at hY
  rw [sat_neg, sat_embedFormula_iff] at hneg
  exact hneg hY

/-- Lemma 7 (`lem:alg-first`):
If `W ⊆ 𝒮` is dependent in `φ`, then there exist a trace `α`, a state `i ≥ 0`, and `v ∈ 𝒮 \ W`
such that `α ⊨ φ'_W ∧ φ'_{𝒮 \ W} ∧ ¬φ` and `v' ∈ α_i ↔ v ∉ α_i`. -/
theorem exists_differing_var_of_isDependent (φ : LTLFormula (E ⊕ S)) {W : Set S}
    (hDep : IsDependent φ W) :
    ∃ (α : ExtTrace E S) (i : ℕ) (v : S),
      v ∈ Wᶜ ∧
      Sat α (((projFormula W φ).and (projFormula Wᶜ φ)).and (embedFormula φ).neg) ∧
      (ExtVar.primed v ∈ α i ↔ ExtVar.sys v ∉ α i) := by
  obtain ⟨α, hsat⟩ := (isDependent_iff_exists_sat_projFormula_neg φ W).mp hDep
  have hparts := hsat
  rw [sat_and, sat_and] at hparts
  obtain ⟨i, v, hv, hdiff⟩ := exists_differing_var_in_set φ hparts.1.2 hparts.2
  exact ⟨α, i, v, hv, hsat, hdiff⟩

/-! ### Lemma 8 (`lem:alg-second`) -/

/-- Helper lemma (Claim inside Lemma 8, `lem:alg-second`, lines 710–731):
if `𝒮 = W ∪ U ∪ Y` (pairwise disjoint) with `U` independent in `φ`, and `(i₂)` holds for `z ∈ Y`,
then any trace `α ⊨ φ'_W ∧ φ'_{𝒮 \ W}` agreeing on `z ↔ z'` satisfies `α ↾ 𝒮 ⊨ φ`. -/
private theorem sat_unprimed_of_eq_on_var (φ : LTLFormula (E ⊕ S)) {W U Y : Set S}
    (hWU : Disjoint W U) (hWY : Disjoint W Y) (hUY : Disjoint U Y)
    (hcover : W ∪ U ∪ Y = Set.univ) (hUind : IsIndependent φ U)
    {z : S} (hz : z ∈ Y)
    (hi2 : ∀ α : ExtTrace E S,
      (∀ i : ℕ, ExtVar.sys z ∈ α i ↔ ExtVar.primed z ∈ α i) →
      Sat α ((projFormula W φ).and (projFormula Y φ)) →
      Sat (restrictUnprimed α) φ)
    {α : ExtTrace E S} (hzEq : ∀ i : ℕ, ExtVar.sys z ∈ α i ↔ ExtVar.primed z ∈ α i)
    (hα : Sat α ((projFormula W φ).and (projFormula Wᶜ φ))) :
    Sat (restrictUnprimed α) φ := by
  rw [sat_and] at hα
  rcases hα with ⟨hW, hWc⟩
  rw [sat_projFormula_iff] at hW hWc
  let δ₁ := unprimeTrace W α
  let δ₂ := unprimeTrace Wᶜ α
  -- Combine δ₁ on U with δ₂ on Uᶜ = W ∪ Y using independence of U.
  let γ₂ : SystemTrace E S :=
    ⟨fun i => {v | match v with
      | .inl e => ExtVar.env e ∈ α i
      | .inr s => (s ∈ U ∧ ExtVar.sys s ∈ α i) ∨ (s ∉ U ∧ Sum.inr s ∈ δ₂ i)}⟩
  have hγ₂_U : traceProj U γ₂ = traceProj U δ₁ := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp [γ₂, δ₁]
    | inr s =>
      simp only [mem_traceProj_inr_iff]
      by_cases hsU : s ∈ U
      · have hsW : s ∉ W := Set.disjoint_right.mp hWU hsU
        simp [γ₂, δ₁, hsU, mem_unprimeTrace_inr_of_not_mem hsW]
      · simp [hsU]
  have hγ₂_Uc : traceProj Uᶜ γ₂ = traceProj Uᶜ δ₂ := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp [γ₂, δ₂]
    | inr s =>
      simp only [mem_traceProj_inr_iff]
      by_cases hsU : s ∈ U
      · simp [hsU]
      · simp [γ₂, hsU]
  have hγ₂_mem : γ₂ ∈ models φ := by
    rw [← isIndependent_iff.mp hUind, mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff]
    refine ⟨by rw [Set.union_compl_self]; exact isTraceOver_univ γ₂, ?_, ?_⟩
    · rw [hγ₂_U]; exact ⟨δ₁, mem_models_iff.mpr hW, rfl⟩
    · rw [hγ₂_Uc]; exact ⟨δ₂, mem_models_iff.mpr hWc, rfl⟩
  let αhat : ExtTrace E S :=
    ⟨fun i => {v | match v with
      | .env e => ExtVar.env e ∈ α i
      | .sys s => ExtVar.sys s ∈ α i
      | .primed s => (s ∈ W ∧ ExtVar.primed s ∈ α i) ∨
                     (s ∈ Y ∧ Sum.inr s ∈ γ₂ i)}⟩
  have hrest : restrictUnprimed αhat = restrictUnprimed α := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v <;> simp [αhat]
  have hunpW : unprimeTrace W αhat = δ₁ := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp [αhat, δ₁]
    | inr s =>
      by_cases hsW : s ∈ W
      · have hsY : s ∉ Y := Set.disjoint_left.mp hWY hsW
        rw [mem_unprimeTrace_inr_of_mem hsW, mem_unprimeTrace_inr_of_mem hsW]
        simp [αhat, hsW, hsY]
      · rw [mem_unprimeTrace_inr_of_not_mem hsW, mem_unprimeTrace_inr_of_not_mem hsW]
        simp [αhat]
  have hunpY : unprimeTrace Y αhat = γ₂ := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp [αhat, γ₂]
    | inr s =>
      by_cases hsY : s ∈ Y
      · have hsW : s ∉ W := Set.disjoint_right.mp hWY hsY
        rw [mem_unprimeTrace_inr_of_mem hsY]
        simp [αhat, hsW, hsY]
      · rw [mem_unprimeTrace_inr_of_not_mem hsY]
        have hsWU : s ∈ W ∪ U := by
          have hmem : s ∈ W ∪ U ∪ Y := by rw [hcover]; trivial
          rcases hmem with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr h2
          · exact (hsY h3).elim
        rcases hsWU with hsW | hsU
        · have hsNotU : s ∉ U := Set.disjoint_left.mp hWU hsW
          have hsNotWc : s ∉ Wᶜ := fun h => h hsW
          simp [αhat, γ₂, δ₂, hsNotU, mem_unprimeTrace_inr_of_not_mem hsNotWc]
        · simp [αhat, γ₂, hsU]
  have hzHat : ∀ i : ℕ, ExtVar.sys z ∈ αhat i ↔ ExtVar.primed z ∈ αhat i := by
    intro i
    have hzNotW : z ∉ W := Set.disjoint_right.mp hWY hz
    have hzNotU : z ∉ U := Set.disjoint_right.mp hUY hz
    have hzWc : z ∈ Wᶜ := hzNotW
    have h1 : ExtVar.primed z ∈ αhat i ↔ Sum.inr z ∈ γ₂ i := by
      simp [αhat, hz, hzNotW]
    have h2 : Sum.inr z ∈ γ₂ i ↔ Sum.inr z ∈ δ₂ i := by
      simp [γ₂, hzNotU]
    have h3 : Sum.inr z ∈ δ₂ i ↔ ExtVar.primed z ∈ α i :=
      mem_unprimeTrace_inr_of_mem hzWc α i
    rw [h1, h2, h3]
    simpa [αhat] using hzEq i
  have hsatHat : Sat (restrictUnprimed αhat) φ := by
    apply hi2 αhat hzHat
    rw [sat_and]
    constructor
    · rw [sat_projFormula_iff, hunpW]; exact hW
    · rw [sat_projFormula_iff, hunpY]; exact mem_models_iff.mp hγ₂_mem
  rwa [hrest] at hsatHat

/-- Lemma 8 (`lem:alg-second`):
Let `𝒮 = W ∪ U ∪ Y` (pairwise disjoint) with `U` independent in `φ` and `z ∈ Y`. If:
- `(i₁)` there exists `β ⊨ φ'_W ∧ φ'_Y ∧ ¬φ`, and
- `(i₂)` every `α ⊨ φ'_W ∧ φ'_Y` with `z ∈ α_i ↔ z' ∈ α_i` for all `i` satisfies `α ↾ 𝒮 ⊨ φ`,
then the dependence of `W` on `z` in `φ` is certified. -/
theorem isCertifiedDependent_of_unsat_eq (φ : LTLFormula (E ⊕ S)) {W U Y : Set S}
    (hWU : Disjoint W U) (hWY : Disjoint W Y) (hUY : Disjoint U Y)
    (hcover : W ∪ U ∪ Y = Set.univ) (hUind : IsIndependent φ U)
    {z : S} (hz : z ∈ Y)
    (hi1 : ∃ β : ExtTrace E S,
      Sat β (((projFormula W φ).and (projFormula Y φ)).and (embedFormula φ).neg))
    (hi2 : ∀ α : ExtTrace E S,
      (∀ i : ℕ, ExtVar.sys z ∈ α i ↔ ExtVar.primed z ∈ α i) →
      Sat α ((projFormula W φ).and (projFormula Y φ)) →
      Sat (restrictUnprimed α) φ) :
    IsCertifiedDependent φ W z := by
  have hzNotW : z ∉ W := Set.disjoint_right.mp hWY hz
  -- Step 1: W is dependent in φ.
  have hDepW : IsDependent φ W := by
    obtain ⟨β, hβ⟩ := hi1
    rw [sat_and] at hβ
    rcases hβ with ⟨hβWY, hβNeg⟩
    obtain ⟨βhat, hrest, _, _, hβhat⟩ := exists_extTrace_extend_compl φ hWY hβWY
    rw [isDependent_iff_exists_sat_projFormula_neg]
    refine ⟨βhat, (sat_and _ _ _).mpr ⟨hβhat, ?_⟩⟩
    rw [sat_neg, sat_embedFormula_iff, hrest]
    rwa [sat_neg, sat_embedFormula_iff] at hβNeg
  -- Step 2 (Eq. eq:new2): (Σ_φ ↾ (W ∪ {z})) ⋈ (Σ_φ ↾ Wᶜ) = Σ_φ.
  have hEq2 : traceJoin (W ∪ {z}) Wᶜ
      (traceSetProj (W ∪ {z}) (models φ)) (traceSetProj Wᶜ (models φ)) = models φ := by
    apply Set.Subset.antisymm
    · intro γ hγ
      let R : Set S := (W ∪ {z})ᶜ
      have hWR : Disjoint W R := by
        rw [Set.disjoint_left]
        intro s hsW hsR
        exact hsR (Or.inl hsW)
      have hcovR : W ∪ R ∪ {z} = Set.univ := by
        ext s
        simp only [R, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
          iff_true]
        tauto
      have hRWc : ({z} : Set S) ∪ R = Wᶜ := by
        ext s
        simp only [R, Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff]
        constructor
        · rintro (rfl | hnot)
          · exact hzNotW
          · exact fun hsW => hnot (Or.inl hsW)
        · intro hsNotW
          by_cases hsz : s = z
          · exact Or.inl hsz
          · exact Or.inr (by rintro (h | h) <;> contradiction)
      have hγ' : γ ∈ traceJoin (W ∪ {z}) ({z} ∪ R)
          (traceSetProj (W ∪ {z}) (models φ)) (traceSetProj ({z} ∪ R) (models φ)) := by
        rwa [hRWc]
      obtain ⟨γhat, hrest1, hsat1⟩ :=
        exists_extTrace_sat_projFormula_and φ hWR hcovR hγ'
      obtain ⟨γhat2, hrest2, _, hprimedOut, hsat2⟩ :=
        exists_extTrace_extend_compl φ hWR hsat1
      have hzNotWR : z ∉ W ∪ R := by
        rintro (hW | hR)
        · exact hzNotW hW
        · exact hR (Or.inr rfl)
      have hzEq2 : ∀ i : ℕ, ExtVar.sys z ∈ γhat2 i ↔ ExtVar.primed z ∈ γhat2 i :=
        fun i => (hprimedOut z hzNotWR i).symm
      have hsatγ : Sat (restrictUnprimed γhat2) φ :=
        sat_unprimed_of_eq_on_var φ hWU hWY hUY hcover hUind hz hi2 hzEq2 hsat2
      rw [hrest2, hrest1] at hsatγ
      exact mem_models_iff.mpr hsatγ
    · have hsub := traceSetProj_union_subset_traceJoin (W ∪ {z}) Wᶜ (models φ)
      have hunion : (W ∪ {z}) ∪ Wᶜ = Set.univ := by
        ext s; simp; tauto
      rw [hunion, traceSetProj_univ] at hsub
      exact hsub
  -- Step 3: Derive contradiction from non-certification.
  rw [isCertifiedDependent_iff]
  intro hNotCert
  have hzSub : ({z} : Set S) ⊆ Wᶜ := Set.singleton_subset_iff.mpr hzNotW
  have hIdemp : traceJoin Wᶜ {z}
      (traceSetProj Wᶜ (models φ)) (traceSetProj {z} (models φ)) =
      traceSetProj Wᶜ (models φ) := by
    have h := traceJoin_idemp_left (isTraceSetOver_traceSetProj Wᶜ (models φ)) hzSub
    rwa [traceSetProj_traceSetProj_of_subset hzSub] at h
  have hIndW : IsIndependent φ W := by
    rw [isIndependent_iff]
    calc
      traceJoin W Wᶜ (traceSetProj W (models φ)) (traceSetProj Wᶜ (models φ))
          = traceJoin W (Wᶜ ∪ {z}) (traceSetProj W (models φ))
              (traceJoin Wᶜ {z} (traceSetProj Wᶜ (models φ))
                (traceSetProj {z} (models φ))) := by
            rw [hIdemp, Set.union_eq_left.mpr hzSub]
      _ = traceJoin W ({z} ∪ Wᶜ) (traceSetProj W (models φ))
            (traceJoin {z} Wᶜ (traceSetProj {z} (models φ))
              (traceSetProj Wᶜ (models φ))) := by
            rw [Set.union_comm Wᶜ {z}, traceJoin_comm Wᶜ {z}]
      _ = traceJoin (W ∪ {z}) Wᶜ
            (traceJoin W {z} (traceSetProj W (models φ)) (traceSetProj {z} (models φ)))
            (traceSetProj Wᶜ (models φ)) :=
            (traceJoin_assoc W {z} Wᶜ _ _ _).symm
      _ = traceJoin (W ∪ {z}) Wᶜ
            (traceSetProj (W ∪ {z}) (models φ)) (traceSetProj Wᶜ (models φ)) := by
            rw [hNotCert]
      _ = models φ := hEq2
  exact isDependent_iff.mp hDepW hIndW

/-! ### Lemma 9 (`lem:trivial`): part `(i)`, refutation of literal part `(ii)`, and sharp repair -/

/-- A system-variable literal: either a variable `s` (`positive = true`) or its negation `¬s`
(`positive = false`). -/
@[ext]
structure SysLiteral (S : Type v) where
  /-- The underlying system variable of the literal. -/
  var : S
  /-- Polarity of the literal (`true` for positive `var`, `false` for negated `¬var`). -/
  positive : Bool
  deriving DecidableEq

/-- Translate a `SysLiteral S` to an LTL formula over `E ⊕ S`. -/
def SysLiteral.toFormula {E : Type u} (ℓ : SysLiteral S) : LTLFormula (E ⊕ S) :=
  if ℓ.positive then .atom (.inr ℓ.var) else .neg (.atom (.inr ℓ.var))

/-- The set of system variables appearing in a list of literals. -/
def literalVars (lits : List (SysLiteral S)) : Set S :=
  {s | ∃ ℓ ∈ lits, ℓ.var = s}

theorem mem_literalVars_iff {lits : List (SysLiteral S)} {s : S} :
    s ∈ literalVars lits ↔ ∃ ℓ ∈ lits, ℓ.var = s := by rfl

/-- Formula `Λ_r = □(ℓ₁ ∧ ⋯ ∧ ℓ_r)` for a list of system-variable literals (Lemma 9). -/
def alwaysLiterals {E : Type u} (lits : List (SysLiteral S)) : LTLFormula (E ⊕ S) :=
  (LTLFormula.conjList (lits.map (SysLiteral.toFormula (E := E)))).always

theorem sat_alwaysLiterals_iff (tr : SystemTrace E S) (lits : List (SysLiteral S)) :
    Sat tr (alwaysLiterals lits) ↔
      ∀ (k : ℕ) (ℓ : SysLiteral S), ℓ ∈ lits →
        (if ℓ.positive then Sum.inr ℓ.var ∈ tr k else Sum.inr ℓ.var ∉ tr k) := by
  simp only [alwaysLiterals, sat_always_iff, sat_conjList_iff, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h k ℓ hℓ
    have hk := h k ℓ hℓ
    cases hp : ℓ.positive
    · simpa [SysLiteral.toFormula, hp, Cslib.ωSequence.get_drop] using hk
    · simpa [SysLiteral.toFormula, hp, Cslib.ωSequence.get_drop] using hk
  · intro h k ℓ hℓ
    have hk := h k ℓ hℓ
    cases hp : ℓ.positive
    · simpa [SysLiteral.toFormula, hp, Cslib.ωSequence.get_drop] using hk
    · simpa [SysLiteral.toFormula, hp, Cslib.ωSequence.get_drop] using hk

theorem sat_alwaysLiterals_of_traceProj_eq {lits : List (SysLiteral S)} {R : Set S}
    (hsub : literalVars lits ⊆ R) {α β : SystemTrace E S}
    (hproj : traceProj R α = traceProj R β) (hα : Sat α (alwaysLiterals lits)) :
    Sat β (alwaysLiterals lits) := by
  rw [sat_alwaysLiterals_iff] at hα ⊢
  intro k ℓ hℓ
  have hvar : ℓ.var ∈ R := hsub ⟨ℓ, hℓ, rfl⟩
  have hmem : Sum.inr ℓ.var ∈ α k ↔ Sum.inr ℓ.var ∈ β k := by
    have h := congrArg (fun t => Sum.inr ℓ.var ∈ t k) hproj
    simpa [hvar] using h
  have hk := hα k ℓ hℓ
  cases hp : ℓ.positive
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    exact fun hb => hk (hmem.mpr hb)
  · simp only [hp, ↓reduceIte] at hk ⊢
    exact hmem.mp hk

/-- Lemma 9(i) (`lem:trivial`, item `(i)`):
If `W` is independent in `φ` and `Λ_r = □(ℓ₁ ∧ ⋯ ∧ ℓ_r)` uses only system variables outside `W`,
then `W` is independent in `φ ∧ Λ_r`. -/
theorem isIndependent_and_alwaysLiterals (φ : LTLFormula (E ⊕ S)) {W : Set S}
    (lits : List (SysLiteral S)) (hdisj : ∀ ℓ ∈ lits, ℓ.var ∉ W)
    (hInd : IsIndependent φ W) :
    IsIndependent (φ.and (alwaysLiterals lits)) W := by
  rw [isIndependent_iff_forall_sat_projFormula]
  intro α hα
  rw [sat_and, projFormula_and, projFormula_and, sat_and, sat_and] at hα
  rcases hα with ⟨⟨hWφ, hWΛ⟩, ⟨hWcφ, _⟩⟩
  have hφ : Sat (restrictUnprimed α) φ :=
    mem_models_iff.mp ((isIndependent_iff_forall_sat_projFormula φ W).mp hInd α
      ((sat_and _ _ _).mpr ⟨hWφ, hWcφ⟩))
  have hΛ : Sat (restrictUnprimed α) (alwaysLiterals lits) := by
    rw [sat_projFormula_iff] at hWΛ
    refine sat_alwaysLiterals_of_traceProj_eq (R := Wᶜ) (fun s ⟨ℓ, hℓ, hEq⟩ => hEq ▸ hdisj ℓ hℓ)
      ?_ hWΛ
    exact traceProj_unprimeTrace_of_disjoint disjoint_compl_left α
  exact mem_models_iff.mpr ((sat_and _ _ _).mpr ⟨hφ, hΛ⟩)

/-- Sharp repair of Lemma 9(ii) (`lem:trivial`, item `(ii)`):
If the literal variables `R = literalVars lits` are disjoint from `W ∪ {z}` and decouple from
`W ∪ {z}` in `φ`, i.e. `Σ_φ ↾ (W ∪ {z} ∪ R) = (Σ_φ ↾ (W ∪ {z})) ⋈ (Σ_φ ↾ R)`, then certified
dependence of `W` on `z` in `φ ∧ Λ_r` implies certified dependence of `W` on `z` in `φ`. -/
theorem isCertifiedDependent_of_and_alwaysLiterals_of_decoupled (φ : LTLFormula (E ⊕ S))
    {W : Set S} {z : S} (lits : List (SysLiteral S))
    (hdisj : ∀ ℓ ∈ lits, ℓ.var ∉ W ∧ ℓ.var ≠ z)
    (hdec : traceSetProj ((W ∪ {z}) ∪ literalVars lits) (models φ) =
      traceJoin (W ∪ {z}) (literalVars lits)
        (traceSetProj (W ∪ {z}) (models φ)) (traceSetProj (literalVars lits) (models φ)))
    (hCert : IsCertifiedDependent (φ.and (alwaysLiterals lits)) W z) :
    IsCertifiedDependent φ W z := by
  rw [isCertifiedDependent_iff] at hCert ⊢
  intro hNotCert
  apply hCert
  apply Set.Subset.antisymm _ (traceSetProj_union_subset_traceJoin W {z} _)
  intro α hα
  rw [mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff] at hα
  rcases hα with ⟨hover, ⟨β₁, hβ₁, hproj₁⟩, ⟨β₂, hβ₂, hproj₂⟩⟩
  rw [mem_models_iff, sat_and] at hβ₁ hβ₂
  have hαMem : α ∈ traceSetProj (W ∪ {z}) (models φ) := by
    rw [← hNotCert, mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff]
    exact ⟨hover, ⟨β₁, mem_models_iff.mpr hβ₁.1, hproj₁⟩, ⟨β₂, mem_models_iff.mpr hβ₂.1, hproj₂⟩⟩
  have hdisjSet : Disjoint (W ∪ {z}) (literalVars lits) := by
    rw [Set.disjoint_left]
    rintro s (hsW | rfl) ⟨ℓ, hℓ, rfl⟩
    · exact (hdisj ℓ hℓ).1 hsW
    · exact (hdisj ℓ hℓ).2 rfl
  have henv : envPlayOf β₁ = envPlayOf α := by
    rw [← envPlayOf_traceProj W β₁, hproj₁, envPlayOf_traceProj]
  let R := literalVars lits
  let γ : SystemTrace E S :=
    ⟨fun i => {v | match v with
      | .inl e => Sum.inl e ∈ α i
      | .inr s => (s ∈ W ∪ {z} ∧ Sum.inr s ∈ α i) ∨ (s ∈ R ∧ Sum.inr s ∈ β₁ i)}⟩
  have hγ_over : IsTraceOver ((W ∪ {z}) ∪ R) γ := by
    rw [isTraceOver_iff]
    intro i s hs
    rcases hs with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hγ_Wz : traceProj (W ∪ {z}) γ = α := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp [γ]
    | inr s =>
      simp only [mem_traceProj_inr_iff, γ]
      constructor
      · rintro ⟨⟨_, hαs⟩ | ⟨hsR, _⟩, hsWz⟩
        · exact hαs
        · exact (Set.disjoint_left.mp hdisjSet hsWz hsR).elim
      · intro hαs
        have hsWz : s ∈ W ∪ {z} := isTraceOver_iff.mp hover i s hαs
        exact ⟨Or.inl ⟨hsWz, hαs⟩, hsWz⟩
  have hγ_R : traceProj R γ = traceProj R β₁ := by
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e =>
      have h := congrArg (fun t => e ∈ t i) henv
      simpa [γ] using h.symm
    | inr s =>
      simp only [mem_traceProj_inr_iff, γ]
      constructor
      · rintro ⟨⟨hsWz, _⟩ | ⟨_, hβs⟩, hsR⟩
        · exact (Set.disjoint_left.mp hdisjSet hsWz hsR).elim
        · exact ⟨hβs, hsR⟩
      · rintro ⟨hβs, hsR⟩
        exact ⟨Or.inr ⟨hsR, hβs⟩, hsR⟩
  have hγ_join : γ ∈ traceSetProj ((W ∪ {z}) ∪ R) (models φ) := by
    rw [hdec, mem_traceJoin_iff]
    refine ⟨hγ_over, ?_, ?_⟩
    · rwa [hγ_Wz]
    · rw [hγ_R, mem_traceSetProj_iff]
      exact ⟨β₁, mem_models_iff.mpr hβ₁.1, rfl⟩
  rw [mem_traceSetProj_iff] at hγ_join
  obtain ⟨δ, hδ, hδproj⟩ := hγ_join
  have hδΛ : Sat δ (alwaysLiterals lits) := by
    apply sat_alwaysLiterals_of_traceProj_eq (R := R) Set.Subset.rfl _ hβ₁.2
    rw [← hγ_R, ← hδproj, traceProj_traceProj_of_subset Set.subset_union_right]
  rw [mem_traceSetProj_iff]
  refine ⟨δ, mem_models_iff.mpr ((sat_and _ _ _).mpr ⟨mem_models_iff.mp hδ, hδΛ⟩), ?_⟩
  rw [← hγ_Wz, ← hδproj, traceProj_traceProj_of_subset Set.subset_union_left]

/-- Corollary of the sharp repair of Lemma 9(ii): if the set of variables occurring in `Λ_r`
is independent in `φ` and disjoint from `W ∪ {z}`, then certified dependence in `φ ∧ Λ_r`
implies certified dependence in `φ`. -/
theorem isCertifiedDependent_of_and_alwaysLiterals_of_independent (φ : LTLFormula (E ⊕ S))
    {W : Set S} {z : S} (lits : List (SysLiteral S))
    (hdisj : ∀ ℓ ∈ lits, ℓ.var ∉ W ∧ ℓ.var ≠ z)
    (hIndR : IsIndependent φ (literalVars lits))
    (hCert : IsCertifiedDependent (φ.and (alwaysLiterals lits)) W z) :
    IsCertifiedDependent φ W z := by
  apply isCertifiedDependent_of_and_alwaysLiterals_of_decoupled φ lits hdisj _ hCert
  have hdisjSet : Disjoint (W ∪ {z}) (literalVars lits) := by
    rw [Set.disjoint_left]
    rintro s (hsW | rfl) ⟨ℓ, hℓ, rfl⟩
    · exact (hdisj ℓ hℓ).1 hsW
    · exact (hdisj ℓ hℓ).2 rfl
  exact (isIndependent_iff_forall_disjoint_join φ (literalVars lits)).mp hIndR (W ∪ {z}) hdisjSet

/-! ### Counterexample refuting the literal statement of Lemma 9(ii) (`lem:trivial`, item `(ii)`) -/

/-- Counterexample formula `φ = □((p ∨ ¬p) ∧ (c → (a ↔ b)))` over `ℰ = {p}` (`Unit`) and
`𝒮 = {a, b, c}` (`Fin 3`, with `0 = a`, `1 = b`, `2 = c`). -/
def trivialIICounterexampleFormula : LTLFormula (Unit ⊕ Fin 3) :=
  LTLFormula.always
    ((LTLFormula.or (.atom (.inl ())) (.neg (.atom (.inl ())))).and
      (LTLFormula.imp (.atom (.inr 2))
        (LTLFormula.iff (.atom (.inr 0)) (.atom (.inr 1)))))

theorem sat_trivialIICounterexampleFormula_iff (α : SystemTrace Unit (Fin 3)) :
    Sat α trivialIICounterexampleFormula ↔
      ∀ k : ℕ, Sum.inr (2 : Fin 3) ∈ α k →
        (Sum.inr (0 : Fin 3) ∈ α k ↔ Sum.inr (1 : Fin 3) ∈ α k) := by
  simp only [trivialIICounterexampleFormula, sat_always_iff, sat_and, sat_or, sat_neg, sat_imp,
    sat_iff, sat_atom, Cslib.ωSequence.get_drop, add_zero]
  exact ⟨fun h k => (h k).2, fun h k => ⟨em _, h k⟩⟩

/-- The counterexample formula `φ` is realisable (a winning strategy simply sets all system
variables false at every step). -/
theorem isRealisable_trivialIICounterexampleFormula :
    IsRealisable trivialIICounterexampleFormula := by
  rw [isRealisable_iff]
  refine ⟨fun _ => ∅, isWinningStrategy_iff.mpr (fun env => ?_)⟩
  rw [sat_trivialIICounterexampleFormula_iff]
  intro k hc
  simp at hc

/-- In `φ = □((p ∨ ¬p) ∧ (c → (a ↔ b)))`, the dependence of `{a}` on `b` is NOT certified,
because every trace over `{a, b}` extends to a model of `φ` by setting `c` false. -/
theorem not_isCertifiedDependent_trivialIICounterexample :
    ¬ IsCertifiedDependent trivialIICounterexampleFormula ({(0 : Fin 3)} : Set (Fin 3)) 1 := by
  rw [isCertifiedDependent_iff]
  push Not
  apply Set.Subset.antisymm _ (traceSetProj_union_subset_traceJoin _ _ _)
  intro α hα
  have hover : IsTraceOver ({(0 : Fin 3)} ∪ {1}) α := (mem_traceJoin_iff.mp hα).1
  rw [mem_traceSetProj_iff]
  refine ⟨α, mem_models_iff.mpr ?_, isTraceOver_iff_traceProj_eq.mp hover⟩
  rw [sat_trivialIICounterexampleFormula_iff]
  intro k hc
  have hmem : (2 : Fin 3) ∈ ({(0 : Fin 3)} ∪ {1} : Set (Fin 3)) :=
    isTraceOver_iff.mp hover k 2 hc
  simp at hmem

/-- After conjoining `Λ₁ = □c` (with `c ∉ {a, b}`), the dependence of `{a}` on `b` in `φ ∧ □c`
IS certified: `{a}^ω` lies in `(Σ_{φ ∧ □c} ↾ {a}) ⋈ (Σ_{φ ∧ □c} ↾ {b})` but not in
`Σ_{φ ∧ □c} ↾ {a, b}`. -/
theorem isCertifiedDependent_trivialIICounterexample_and_c :
    IsCertifiedDependent
      (trivialIICounterexampleFormula.and (alwaysLiterals [⟨(2 : Fin 3), true⟩]))
      ({(0 : Fin 3)} : Set (Fin 3)) 1 := by
  rw [isCertifiedDependent_iff]
  intro hEq
  let α : SystemTrace Unit (Fin 3) := Cslib.ωSequence.const {Sum.inr (0 : Fin 3)}
  let β₁ : SystemTrace Unit (Fin 3) :=
    Cslib.ωSequence.const {Sum.inr (0 : Fin 3), Sum.inr (1 : Fin 3), Sum.inr (2 : Fin 3)}
  let β₂ : SystemTrace Unit (Fin 3) := Cslib.ωSequence.const {Sum.inr (2 : Fin 3)}
  have hβ₁ : β₁ ∈ models (trivialIICounterexampleFormula.and
      (alwaysLiterals [⟨(2 : Fin 3), true⟩])) := by
    rw [mem_models_iff, sat_and, sat_trivialIICounterexampleFormula_iff, sat_alwaysLiterals_iff]
    refine ⟨fun _ _ => by simp [β₁], ?_⟩
    intro k ℓ hℓ
    simp only [List.mem_singleton] at hℓ
    subst hℓ
    simp [β₁]
  have hβ₂ : β₂ ∈ models (trivialIICounterexampleFormula.and
      (alwaysLiterals [⟨(2 : Fin 3), true⟩])) := by
    rw [mem_models_iff, sat_and, sat_trivialIICounterexampleFormula_iff, sat_alwaysLiterals_iff]
    refine ⟨fun _ _ => by simp [β₂], ?_⟩
    intro k ℓ hℓ
    simp only [List.mem_singleton] at hℓ
    subst hℓ
    simp [β₂]
  have hα_join : α ∈ traceJoin ({(0 : Fin 3)} : Set (Fin 3)) {1}
      (traceSetProj {0} (models (trivialIICounterexampleFormula.and
        (alwaysLiterals [⟨(2 : Fin 3), true⟩]))))
      (traceSetProj {1} (models (trivialIICounterexampleFormula.and
        (alwaysLiterals [⟨(2 : Fin 3), true⟩])))) := by
    rw [mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff]
    refine ⟨isTraceOver_iff.mpr ?_, ⟨β₁, hβ₁, ?_⟩, ⟨β₂, hβ₂, ?_⟩⟩
    · intro i s hs
      simp only [α, Cslib.ωSequence.get_const, Set.mem_singleton_iff, Sum.inr.injEq] at hs
      exact Or.inl hs
    · apply Cslib.ωSequence.ext
      intro i; ext v
      cases v with
      | inl e => simp [α, β₁]
      | inr s =>
        simp only [mem_traceProj_inr_iff, α, β₁, Cslib.ωSequence.get_const, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sum.inr.injEq]
        fin_cases s <;> decide
    · apply Cslib.ωSequence.ext
      intro i; ext v
      cases v with
      | inl e => simp [α, β₂]
      | inr s =>
        simp only [mem_traceProj_inr_iff, α, β₂, Cslib.ωSequence.get_const, Set.mem_singleton_iff,
          Sum.inr.injEq]
        fin_cases s <;> decide
  rw [hEq, mem_traceSetProj_iff] at hα_join
  obtain ⟨δ, hδ, hδproj⟩ := hα_join
  rw [mem_models_iff, sat_and, sat_trivialIICounterexampleFormula_iff, sat_alwaysLiterals_iff] at hδ
  have hc0 : Sum.inr (2 : Fin 3) ∈ δ 0 := by
    simpa using hδ.2 0 ⟨2, true⟩ (by simp)
  have ha0 : Sum.inr (0 : Fin 3) ∈ δ 0 := by
    have h := congrArg (fun t => Sum.inr (0 : Fin 3) ∈ t 0) hδproj
    simp only [mem_traceProj_inr_iff, α, Cslib.ωSequence.get_const, Set.mem_singleton_iff,
      Set.mem_union, true_or, and_true] at h
    exact of_eq_true h
  have hb0 : Sum.inr (1 : Fin 3) ∈ δ 0 := (hδ.1 0 hc0).mp ha0
  have hnotb0 : Sum.inr (1 : Fin 3) ∉ δ 0 := by
    have h := congrArg (fun t => Sum.inr (1 : Fin 3) ∈ t 0) hδproj
    simp only [mem_traceProj_inr_iff, α, Cslib.ωSequence.get_const, Set.mem_singleton_iff,
      Sum.inr.injEq, Set.mem_union, or_true, and_true] at h
    intro hb
    have h10 : (1 : Fin 3) = 0 := h.mp hb
    exact absurd h10 (by decide)
  exact hnotb0 hb0

/-- Public disproof of the literal statement of Lemma 9(ii) (`lem:trivial`, item `(ii)`,
`main.tex:772-783`) under all standing and local hypotheses (realisable formula over nonempty
environment and system variable sets, nonempty `W`, `z ∈ 𝒮 \ W`, and literal in
`𝒮 \ (W ∪ {z})`). -/
theorem not_lemma_trivial_ii :
    ∃ (φ : LTLFormula (Unit ⊕ Fin 3)) (W : Set (Fin 3)) (z : Fin 3)
      (lits : List (SysLiteral (Fin 3))),
      IsRealisable φ ∧ W.Nonempty ∧ z ∉ W ∧
      (∀ ℓ ∈ lits, ℓ.var ∉ W ∧ ℓ.var ≠ z) ∧
      IsCertifiedDependent (φ.and (alwaysLiterals lits)) W z ∧
      ¬ IsCertifiedDependent φ W z := by
  refine ⟨trivialIICounterexampleFormula, {0}, 1, [⟨2, true⟩],
    isRealisable_trivialIICounterexampleFormula, ⟨0, rfl⟩, by simp, ?_,
    isCertifiedDependent_trivialIICounterexample_and_c,
    not_isCertifiedDependent_trivialIICounterexample⟩
  intro ℓ hℓ
  simp only [List.mem_singleton] at hℓ
  subst hℓ
  simp

end Papers.arxiv_2307_00540
