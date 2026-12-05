module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Propositional.Basic
public import Papers.arxiv_2301_09833.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Hybrid Boolean Constraints and Section 5.1 QBF Encodings

Formalizes Definition 1 (hybrid Boolean constraints and satisfiability) and Section 5.1
(`Exact-One` perfect-matching and QBF encodings) of Vardi and Zhang (2023), `arXiv:2301.09833v2`,
on `PropositionalLogic.PropFormula` (`PaperLib.Logic.Propositional.Basic`) and `BicoloredGraph`
(`Papers.arxiv_2301_09833.Defs`) under standard Lean axioms:

- **Hybrid Boolean constraints (`HybridConstraint`, `HybridFormula`)**: propositional/disjunctive
  clauses, cardinality constraints (`atLeast`, `exactK`, `exactOne`), pseudo-Boolean inequalities
  (`pseudoBool`), and parity / XOR constraints (`xorList`, `iffXor`), with non-vacuity witness
  `hybridConstraint_examples_satisfiable`.
- **Variable reindexing (`mapPropFormula`, `HybridConstraint.map`)**: preserves constraint
  satisfaction along variable maps (`HybridConstraint.satisfies_map`).
- **Exact-one `PM` encoding (`pmEncoding`)**: `pmEncoding_isSatisfiable_iff` proves `PM` is
  satisfiable iff the underlying uncolored multigraph `G.toGraph` has a perfect matching.
- **Vertex-coloring & quantum-state formulas**: `validColoringFormula`, `dickeLegalFormula`,
  `wLegalFormula`, `ghzLegalFormula`, and general `blockingLegalFormula` with exact
  `RepresentsLegalColorings` characterizations.
- **Section 5.1 QBF Equation (1) discrepancy and repair**: `rawQBFHolds` formalizes the literal
  Eq. (1) omitting color agreement (reducing to uncolored matching existence whenever
  `C.Nonempty`, disproved via `not_rawQBFHolds_iff_forallPMVC`), while `qbfHolds` adds
  `pmColorAgreement` and is proved equivalent to `FORALL-PMVC` (`qbfHolds_iff_forallPMVC`).

## Source correspondence

- `mainPaper.tex`:
  - Section 2 (`mainPaper.tex:139-149`): `HybridConstraint`, `HybridFormula`,
    `SatisfiesFormula`, `IsSatisfiableFormula`, `hybridConstraint_examples_satisfiable`.
  - Section 5.1 (`\label{subsection:exactone}`, `mainPaper.tex:312-337`): `pmEncoding`,
    `pmEncoding_isSatisfiable_iff`, `validColoringFormula`, `dickeLegalFormula`,
    `wLegalFormula`, `ghzLegalFormula`, `rawQBFHolds`, `not_rawQBFHolds_iff_forallPMVC`,
    `pmColorAgreement`, `qbfHolds`, `qbfHolds_iff_forallPMVC`.

## Formalization notes

1. Equation (1) (`mainPaper.tex:314, 318-334`) uses the uncolored matching encoding `PM` inside
   `(ValidColoring ∧ LegalColoring) → PM` without constraining `edge_e` by endpoint colors
   `vc_v^i`. Disproved in `not_rawQBFHolds_iff_forallPMVC` and repaired in
   `pmColorAgreement` / `qbfHolds_iff_forallPMVC`.
-/

public section

namespace Papers.arxiv_2301_09833

open Finset PropositionalLogic
open scoped Graph

/-! ### 1. Hybrid Boolean Constraints, Formula Satisfaction, and Reindexing -/

/-- A hybrid Boolean constraint over variable type `ι`, encompassing propositional formulas
(including disjunctive clauses), cardinality constraints (`atLeast`, `exactK`), pseudo-Boolean
linear inequalities (`pseudoBool`), and parity / XOR constraints (`xorList`, `iffXor`). -/
inductive HybridConstraint (ι : Type*) : Type _
  | prop (φ : PropFormula ι)
  | atLeast (vars : List ι) (k : ℕ)
  | exactK (vars : List ι) (k : ℕ)
  | pseudoBool (terms : List (ℤ × ι)) (rhs : ℤ)
  | xorList (vars : List ι)
  | iffXor (lhs : ι) (vars : List ι)

/-- Exact-one cardinality constraint over `vars`. -/
abbrev HybridConstraint.exactOne {ι : Type*} (vars : List ι) : HybridConstraint ι :=
  .exactK vars 1

/-- Satisfaction of a single `HybridConstraint` under Boolean assignment `σ : ι → Bool`. -/
def HybridConstraint.Satisfies {ι : Type*} (σ : ι → Bool) : HybridConstraint ι → Prop
  | .prop φ => eval σ φ = true
  | .atLeast vars k => k ≤ (vars.filter fun x ↦ σ x).length
  | .exactK vars k => (vars.filter fun x ↦ σ x).length = k
  | .pseudoBool terms rhs => rhs ≤ (terms.map fun t ↦ if σ t.2 then t.1 else 0).sum
  | .xorList vars => Odd (vars.filter fun x ↦ σ x).length
  | .iffXor lhs vars => (σ lhs = true) ↔ Odd (vars.filter fun x ↦ σ x).length

theorem HybridConstraint.satisfies_def {ι : Type*} (σ : ι → Bool) (c : HybridConstraint ι) :
    c.Satisfies σ = match c with
      | .prop φ => eval σ φ = true
      | .atLeast vars k => k ≤ (vars.filter fun x ↦ σ x).length
      | .exactK vars k => (vars.filter fun x ↦ σ x).length = k
      | .pseudoBool terms rhs => rhs ≤ (terms.map fun t ↦ if σ t.2 then t.1 else 0).sum
      | .xorList vars => Odd (vars.filter fun x ↦ σ x).length
      | .iffXor lhs vars => (σ lhs = true) ↔ Odd (vars.filter fun x ↦ σ x).length := by
  rfl

@[simp, grind =]
theorem HybridConstraint.satisfies_prop {ι : Type*} (σ : ι → Bool) (φ : PropFormula ι) :
    (HybridConstraint.prop φ).Satisfies σ ↔ eval σ φ = true := by
  rfl

@[simp, grind =]
theorem HybridConstraint.satisfies_atLeast {ι : Type*} (σ : ι → Bool) (vars : List ι) (k : ℕ) :
    (HybridConstraint.atLeast vars k).Satisfies σ ↔ k ≤ (vars.filter fun x ↦ σ x).length := by
  rfl

@[simp, grind =]
theorem HybridConstraint.satisfies_exactK {ι : Type*} (σ : ι → Bool) (vars : List ι) (k : ℕ) :
    (HybridConstraint.exactK vars k).Satisfies σ ↔ (vars.filter fun x ↦ σ x).length = k := by
  rfl

@[simp, grind =]
theorem HybridConstraint.satisfies_pseudoBool {ι : Type*} (σ : ι → Bool)
    (terms : List (ℤ × ι)) (rhs : ℤ) :
    (HybridConstraint.pseudoBool terms rhs).Satisfies σ ↔
      rhs ≤ (terms.map fun t ↦ if σ t.2 then t.1 else 0).sum := by
  rfl

@[simp, grind =]
theorem HybridConstraint.satisfies_xorList {ι : Type*} (σ : ι → Bool) (vars : List ι) :
    (HybridConstraint.xorList vars).Satisfies σ ↔ Odd (vars.filter fun x ↦ σ x).length := by
  rfl

@[simp, grind =]
theorem HybridConstraint.satisfies_iffXor {ι : Type*} (σ : ι → Bool) (lhs : ι) (vars : List ι) :
    (HybridConstraint.iffXor lhs vars).Satisfies σ ↔
      ((σ lhs = true) ↔ Odd (vars.filter fun x ↦ σ x).length) := by
  rfl

/-- Lift variables inside a `PropFormula` along `f : ι → ι'`. -/
def mapPropFormula {ι ι' : Type*} (f : ι → ι') : PropFormula ι → PropFormula ι'
  | .var x => .var (f x)
  | .top => .top
  | .bot => .bot
  | .neg φ => .neg (mapPropFormula f φ)
  | .and φ ψ => .and (mapPropFormula f φ) (mapPropFormula f ψ)
  | .or φ ψ => .or (mapPropFormula f φ) (mapPropFormula f ψ)

@[simp, grind =]
theorem eval_mapPropFormula {ι ι' : Type*} (σ : ι' → Bool) (f : ι → ι') (φ : PropFormula ι) :
    eval σ (mapPropFormula f φ) = eval (σ ∘ f) φ := by
  induction φ with
  | var x => rfl
  | top => rfl
  | bot => rfl
  | neg φ ih => simp [mapPropFormula, ih]
  | and φ ψ ih1 ih2 => simp [mapPropFormula, ih1, ih2]
  | or φ ψ ih1 ih2 => simp [mapPropFormula, ih1, ih2]

/-- Lift variables inside a `HybridConstraint` along `f : ι → ι'`. -/
def HybridConstraint.map {ι ι' : Type*} (f : ι → ι') :
    HybridConstraint ι → HybridConstraint ι'
  | .prop φ => .prop (mapPropFormula f φ)
  | .atLeast vars k => .atLeast (vars.map f) k
  | .exactK vars k => .exactK (vars.map f) k
  | .pseudoBool terms rhs => .pseudoBool (terms.map fun t ↦ (t.1, f t.2)) rhs
  | .xorList vars => .xorList (vars.map f)
  | .iffXor lhs vars => .iffXor (f lhs) (vars.map f)

@[simp, grind =]
theorem HybridConstraint.satisfies_map {ι ι' : Type*} (σ : ι' → Bool) (f : ι → ι')
    (c : HybridConstraint ι) :
    (c.map f).Satisfies σ ↔ c.Satisfies (σ ∘ f) := by
  cases c with
  | prop φ => simp [HybridConstraint.map]
  | atLeast vars k => simp [HybridConstraint.map, List.filter_map, Function.comp_def]
  | exactK vars k => simp [HybridConstraint.map, List.filter_map, Function.comp_def]
  | pseudoBool terms rhs => simp [HybridConstraint.map, List.map_map, Function.comp_def]
  | xorList vars => simp [HybridConstraint.map, List.filter_map, Function.comp_def]
  | iffXor lhs vars => simp [HybridConstraint.map, List.filter_map, Function.comp_def]

/-- A hybrid Boolean formula is a set of hybrid constraints evaluated conjunctively. -/
abbrev HybridFormula (ι : Type*) : Type _ := Set (HybridConstraint ι)

/-- Reindex a `HybridFormula` along `f : ι → ι'`. -/
def HybridFormula.map {ι ι' : Type*} (f : ι → ι') (F : HybridFormula ι) : HybridFormula ι' :=
  HybridConstraint.map f '' F

/-- An assignment `σ` satisfies formula `F` if it satisfies every constraint in `F`. -/
def SatisfiesFormula {ι : Type*} (σ : ι → Bool) (F : HybridFormula ι) : Prop :=
  ∀ c ∈ F, c.Satisfies σ

theorem satisfiesFormula_def {ι : Type*} (σ : ι → Bool) (F : HybridFormula ι) :
    SatisfiesFormula σ F = (∀ c ∈ F, c.Satisfies σ) := by
  rfl

@[simp, grind =]
theorem satisfiesFormula_iff {ι : Type*} {σ : ι → Bool} {F : HybridFormula ι} :
    SatisfiesFormula σ F ↔ ∀ c ∈ F, c.Satisfies σ := by
  rfl

@[grind =]
theorem satisfiesFormula_union {ι : Type*} (σ : ι → Bool) (F₁ F₂ : HybridFormula ι) :
    SatisfiesFormula σ (F₁ ∪ F₂) ↔ SatisfiesFormula σ F₁ ∧ SatisfiesFormula σ F₂ := by
  simp only [satisfiesFormula_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (.inl hc), fun c hc ↦ h c (.inr hc)⟩,
    fun ⟨h₁, h₂⟩ c hc ↦ hc.elim (h₁ c) (h₂ c)⟩

@[grind =]
theorem satisfiesFormula_map {ι ι' : Type*} (σ : ι' → Bool) (f : ι → ι')
    (F : HybridFormula ι) :
    SatisfiesFormula σ (HybridFormula.map f F) ↔ SatisfiesFormula (σ ∘ f) F := by
  simp [SatisfiesFormula, HybridFormula.map]

/-- Satisfiability of a hybrid Boolean formula `F`. -/
def IsSatisfiableFormula {ι : Type*} (F : HybridFormula ι) : Prop :=
  ∃ σ : ι → Bool, SatisfiesFormula σ F

theorem isSatisfiableFormula_def {ι : Type*} (F : HybridFormula ι) :
    IsSatisfiableFormula F = (∃ σ : ι → Bool, SatisfiesFormula σ F) := by
  rfl

@[simp, grind =]
theorem isSatisfiableFormula_iff {ι : Type*} {F : HybridFormula ι} :
    IsSatisfiableFormula F ↔ ∃ σ : ι → Bool, SatisfiesFormula σ F := by
  rfl

/-- Non-vacuity witness for Definition 1 (`mainPaper.tex:139-149`): the example disjunctive,
cardinality, pseudo-Boolean, and XOR constraints are simultaneously satisfiable on `Fin 3`. -/
theorem hybridConstraint_examples_satisfiable :
    IsSatisfiableFormula
      ({ HybridConstraint.prop (disjList [.var (0 : Fin 3), .var 1, .var 2]),
         HybridConstraint.atLeast [0, 1, 2] 2,
         HybridConstraint.pseudoBool [(3, 0), (-4, 1), (5, 2)] 0,
         HybridConstraint.xorList [0, 1, 2] } : HybridFormula (Fin 3)) := by
  refine ⟨fun _ ↦ true, fun c hc ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [HybridConstraint.satisfies_def, eval_disjList_eq_true_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, eval_var] <;>
    decide

/-! ### 2. List-to-Finset Counting Helpers -/

theorem length_filter_univ_toList {α : Type*} [Fintype α] (p : α → Bool) :
    ((Finset.univ : Finset α).toList.filter p).length = (Finset.univ.filter fun a ↦ p a).card := by
  classical
  have hnd : ((Finset.univ : Finset α).toList.filter p).Nodup := (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp

theorem length_filter_filter_toList {α : Type*} [Fintype α]
    (P : α → Prop) (decP : DecidablePred P) (p : α → Bool)
    (decBoth : DecidablePred fun a ↦ P a ∧ p a = true) :
    ((@Finset.filter α P decP Finset.univ).toList.filter p).length =
      (@Finset.filter α (fun a ↦ P a ∧ p a = true) decBoth Finset.univ).card := by
  classical
  have hnd : ((@Finset.filter α P decP Finset.univ).toList.filter p).Nodup :=
    (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp

theorem length_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (Finset.univ.filter fun i : Fin n ↦ p i).card := by
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

theorem sum_map_univ_toList {α : Type*} [Fintype α] (g : α → ℤ) :
    ((Finset.univ : Finset α).toList.map g).sum = ∑ a : α, g a := by
  classical
  rw [← List.sum_toFinset g (Finset.nodup_toList _), Finset.toList_toFinset]

/-! ### 3. Section 5.1: Exact-One `PM` Encoding and Vertex-Coloring Formulas -/

/-- Exact-one perfect-matching encoding `PM` on the uncolored multigraph `G.toGraph`. -/
noncomputable def pmEncoding {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    [Fintype E(G.toGraph)] : HybridFormula E(G.toGraph) :=
  let _ := Classical.propDecidable
  { c | ∃ v : V, c = HybridConstraint.exactOne
    ((Finset.univ.filter fun e : E(G.toGraph) ↦ G.toGraph.Inc e.1 v).toList) }

/-- Assignment-level characterization of `pmEncoding G`: `σ` satisfies `pmEncoding G` iff
`{e | σ e = true}` is a perfect matching of `G.toGraph`. -/
theorem satisfiesFormula_pmEncoding_iff {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    [Fintype E(G.toGraph)] (σ : E(G.toGraph) → Bool) :
    SatisfiesFormula σ (pmEncoding G) ↔
      G.toGraph.IsPerfectMatching {e | σ e = true} := by
  classical
  have hlen : ∀ v : V,
      (((let _ := Classical.propDecidable
        Finset.univ.filter fun e : E(G.toGraph) ↦ G.toGraph.Inc e.1 v).toList.filter
        fun e ↦ σ e).length) =
      (Finset.univ.filter fun e : E(G.toGraph) ↦ G.toGraph.Inc e.1 v ∧ σ e = true).card :=
    fun v ↦ length_filter_filter_toList
      (fun e : E(G.toGraph) ↦ G.toGraph.Inc e.1 v)
      (fun _ ↦ Classical.propDecidable _) (fun e ↦ σ e) _
  constructor
  · intro hσ
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun e _ x hl ↦ G.loopless.not_isLoopAt e.1 x hl,
        fun e₁ he₁ e₂ he₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, fun v ↦ ?_⟩
    · have hc := hσ _ ⟨x, rfl⟩
      simp only [HybridConstraint.satisfies_exactK] at hc
      rw [hlen x] at hc
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hc
      have hm₁ : e₁ ∈ ({e₀} : Finset E(G.toGraph)) := by
        rw [← he₀]; simp [hx₁, show σ e₁ = true from he₁]
      have hm₂ : e₂ ∈ ({e₀} : Finset E(G.toGraph)) := by
        rw [← he₀]; simp [hx₂, show σ e₂ = true from he₂]
      rw [Finset.mem_singleton] at hm₁ hm₂
      exact hne (hm₁.trans hm₂.symm)
    · have hc := hσ _ ⟨v.1, rfl⟩
      simp only [HybridConstraint.satisfies_exactK] at hc
      rw [hlen v.1] at hc
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hc
      have hmem : e₀ ∈ Finset.univ.filter fun e : E(G.toGraph) ↦
          G.toGraph.Inc e.1 v.1 ∧ σ e = true := by
        rw [he₀]; exact Finset.mem_singleton_self e₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨e₀, hmem.2, hmem.1⟩
  · intro hM c hc
    rcases hc with ⟨v, rfl⟩
    simp only [HybridConstraint.satisfies_exactK, hlen v]
    obtain ⟨e₀, he₀M, he₀v⟩ := (Graph.isPerfectMatching_def.mp hM).2 ⟨v, G.mem_vertexSet v⟩
    have hsing : (Finset.univ.filter fun e : E(G.toGraph) ↦
        G.toGraph.Inc e.1 v ∧ σ e = true) = {e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hev, heM⟩ ↦
        (Graph.isPerfectMatching_def.mp hM).1.eq_of_inc heM he₀M hev he₀v, ?_⟩
      rintro rfl
      exact ⟨he₀v, he₀M⟩
    rw [hsing, Finset.card_singleton]

/-- Satisfiability of `pmEncoding G` is equivalent to the existence of a perfect matching of the
uncolored graph `G.toGraph`. -/
theorem pmEncoding_isSatisfiable_iff {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    [Fintype E(G.toGraph)] :
    IsSatisfiableFormula (pmEncoding G) ↔
      ∃ M : Set E(G.toGraph), G.toGraph.IsPerfectMatching M := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨{e | σ e = true}, (satisfiesFormula_pmEncoding_iff G σ).mp hσ⟩
  · rintro ⟨M, hM⟩
    refine ⟨fun e ↦ decide (e ∈ M), (satisfiesFormula_pmEncoding_iff G _).mpr ?_⟩
    convert hM using 1
    ext e
    simp

/-- `ValidColoring`: each vertex `v : V` receives exactly one color `i : Fin d`. -/
def validColoringFormula (V : Type*) (d : ℕ) : HybridFormula (V × Fin d) :=
  { c | ∃ v : V, c = HybridConstraint.exactOne ((List.finRange d).map fun i ↦ (v, i)) }

/-- An assignment `σ : V × Fin d → Bool` satisfies `validColoringFormula V d` iff it encodes a
unique vertex coloring `c : V → Fin d`. -/
theorem satisfiesFormula_validColoringFormula_iff {V : Type*} {d : ℕ} (σ : V × Fin d → Bool) :
    SatisfiesFormula σ (validColoringFormula V d) ↔
      ∃ c : V → Fin d, ∀ v i, σ (v, i) = decide (c v = i) := by
  classical
  have hlen : ∀ v : V,
      (((List.finRange d).map fun i ↦ (v, i)).filter fun x ↦ σ x).length =
      (Finset.univ.filter fun i : Fin d ↦ σ (v, i) = true).card := fun v ↦ by
    rw [List.filter_map, List.length_map, Function.comp_def]
    exact length_filter_finRange (fun i ↦ σ (v, i))
  constructor
  · intro hσ
    have hun : ∀ v : V, ∃ i₀ : Fin d, ∀ i : Fin d, σ (v, i) = decide (i₀ = i) := fun v ↦ by
      have hc := hσ _ ⟨v, rfl⟩
      simp only [HybridConstraint.satisfies_exactK, hlen v] at hc
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc
      refine ⟨i₀, fun i ↦ ?_⟩
      apply Bool.eq_iff_iff.mpr
      have hmem : i ∈ Finset.univ.filter (fun j : Fin d ↦ σ (v, j) = true) ↔
          i ∈ ({i₀} : Finset _) := by rw [hi₀]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem
      rw [hmem, decide_eq_true_eq, eq_comm]
    exact ⟨fun v ↦ (hun v).choose, fun v ↦ (hun v).choose_spec⟩
  · rintro ⟨c, hc⟩ k hk
    rcases hk with ⟨v, rfl⟩
    simp only [HybridConstraint.satisfies_exactK, hlen v]
    have hsing : (Finset.univ.filter fun i : Fin d ↦ σ (v, i) = true) = {c v} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hc v i,
        decide_eq_true_eq]
      exact eq_comm
    rw [hsing, Finset.card_singleton]

/-- Uniqueness of the coloring encoded by `σ : V × Fin d → Bool`. -/
theorem coloring_unique_of_encode {V : Type*} {d : ℕ} {σ : V × Fin d → Bool} {c₁ c₂ : V → Fin d}
    (h₁ : ∀ v i, σ (v, i) = decide (c₁ v = i)) (h₂ : ∀ v i, σ (v, i) = decide (c₂ v = i)) :
    c₁ = c₂ := by
  funext v
  have hv := (h₁ v (c₁ v)).symm.trans (h₂ v (c₁ v))
  simp only [decide_true, eq_comm] at hv
  exact of_decide_eq_true hv.symm

/-- Predicate specifying that a constraint formula `legalF : HybridFormula (V × Fin d)`
faithfully represents a legal coloring set `C : Set (V → Fin d)`. -/
def RepresentsLegalColorings {V : Type*} {d : ℕ}
    (C : Set (V → Fin d)) (legalF : HybridFormula (V × Fin d)) : Prop :=
  ∀ (σ : V × Fin d → Bool) (c : V → Fin d),
    (∀ v i, σ (v, i) = decide (c v = i)) →
    (SatisfiesFormula σ legalF ↔ c ∈ C)

theorem representsLegalColorings_def {V : Type*} {d : ℕ}
    (C : Set (V → Fin d)) (legalF : HybridFormula (V × Fin d)) :
    RepresentsLegalColorings C legalF =
      (∀ (σ : V × Fin d → Bool) (c : V → Fin d),
        (∀ v i, σ (v, i) = decide (c v = i)) →
        (SatisfiesFormula σ legalF ↔ c ∈ C)) := by
  rfl

@[simp, grind =]
theorem representsLegalColorings_iff {V : Type*} {d : ℕ}
    {C : Set (V → Fin d)} {legalF : HybridFormula (V × Fin d)} :
    RepresentsLegalColorings C legalF ↔
      ∀ (σ : V × Fin d → Bool) (c : V → Fin d),
        (∀ v i, σ (v, i) = decide (c v = i)) →
        (SatisfiesFormula σ legalF ↔ c ∈ C) := by
  rfl

/-- `LegalColoring` formula for `Dicke(|V|, k)` (`mainPaper.tex:332`): `∑_{v ∈ V} vc_v^0 = k`. -/
noncomputable def dickeLegalFormula (V : Type*) [Fintype V] (k : ℕ) : HybridFormula (V × Fin 2) :=
  { HybridConstraint.exactK ((Finset.univ : Finset V).toList.map fun v ↦ (v, (0 : Fin 2))) k }

theorem representsLegalColorings_dickeLegalFormula (V : Type*) [Fintype V] (k : ℕ) :
    RepresentsLegalColorings (dickeColorings V k) (dickeLegalFormula V k) := by
  intro σ c hσ
  classical
  simp only [SatisfiesFormula, dickeLegalFormula, Set.mem_singleton_iff, forall_eq,
    HybridConstraint.satisfies_exactK, List.filter_map, List.length_map, Function.comp_def,
    mem_dickeColorings_iff, colorCount_eq_card]
  rw [length_filter_univ_toList (fun v ↦ σ (v, 0))]
  rw [show (Finset.univ.filter fun v ↦ σ (v, 0) = true).card =
      (Finset.univ.filter fun v ↦ c v = 0).card from
    congrArg Finset.card (by ext v; simp [hσ v 0])]
  convert Iff.rfl

/-- `LegalColoring` formula for `W(|V|)` (`Dicke(|V|, 1)`). -/
noncomputable def wLegalFormula (V : Type*) [Fintype V] : HybridFormula (V × Fin 2) :=
  dickeLegalFormula V 1

theorem representsLegalColorings_wLegalFormula (V : Type*) [Fintype V] :
    RepresentsLegalColorings (wColorings V) (wLegalFormula V) := by
  intro σ c hσ
  rw [wLegalFormula, representsLegalColorings_dickeLegalFormula V 1 σ c hσ,
    mem_dickeColorings_iff, mem_wColorings_iff]

/-- `LegalColoring` formula for `GHZ(|V|, d)`: all vertices agree on every color indicator. -/
def ghzLegalFormula (V : Type*) (d : ℕ) : HybridFormula (V × Fin d) :=
  { c | ∃ u v : V, ∃ i : Fin d,
    c = HybridConstraint.prop (PropositionalLogic.iff (.var (u, i)) (.var (v, i))) }

theorem representsLegalColorings_ghzLegalFormula (V : Type*) [Nonempty V] (d : ℕ) :
    RepresentsLegalColorings (ghzColorings V d) (ghzLegalFormula V d) := by
  intro σ c hσ
  simp only [SatisfiesFormula, mem_ghzColorings_iff]
  constructor
  · intro h
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨c v₀, funext fun u ↦ ?_⟩
    have hu := h _ ⟨u, v₀, c v₀, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_iff, eval_var, beq_iff_eq,
      hσ u (c v₀), hσ v₀ (c v₀), decide_true] at hu
    exact of_decide_eq_true hu
  · rintro ⟨j, rfl⟩ k ⟨u, v, i, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_iff, eval_var, beq_iff_eq, hσ]

/-- General clause-blocking representation for an arbitrary set `C : Set (V → Fin d)` over a
finite vertex set `V`. -/
noncomputable def blockingLegalFormula {V : Type*} [Fintype V] {d : ℕ}
    (C : Set (V → Fin d)) : HybridFormula (V × Fin d) :=
  { c | ∃ b : V → Fin d, b ∉ C ∧
    c = HybridConstraint.prop
      (disjList ((Finset.univ : Finset V).toList.map fun v ↦ .neg (.var (v, b v)))) }

theorem representsLegalColorings_blockingLegalFormula {V : Type*} [Fintype V] {d : ℕ}
    (C : Set (V → Fin d)) :
    RepresentsLegalColorings C (blockingLegalFormula C) := by
  intro σ c hσ
  dsimp only [SatisfiesFormula, blockingLegalFormula]
  constructor
  · intro h
    by_contra hc
    have hc' := h _ (Set.mem_ofPred_eq.mpr ⟨c, hc, rfl⟩)
    simp only [HybridConstraint.satisfies_prop, eval_disjList_eq_true_iff, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and] at hc'
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hc'
    simp [hσ] at hv
  · intro hc k hk
    rw [Set.mem_ofPred_eq] at hk
    obtain ⟨b, hb, rfl⟩ := hk
    simp only [HybridConstraint.satisfies_prop, eval_disjList_eq_true_iff, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    by_contra hne
    push Not at hne
    apply hb
    convert hc using 1
    funext v
    have hv := hne (.neg (.var (v, b v))) ⟨v, rfl⟩
    by_cases hbv : b v = c v
    · exact hbv
    · exfalso; apply hv
      simp [hσ v (b v), Ne.symm hbv]

/-! ### 4. Section 5.1 Equation (1) Discrepancy and Sharp Repair -/

/-- Literal QBF statement from Equation (1) (`mainPaper.tex:314, 318-334`), where `PM` is the
uncolored matching formula `pmEncoding G` independent of `σ_vc`. -/
noncomputable def rawQBFHolds {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    [Fintype E(G.toGraph)] (legalF : HybridFormula (V × Fin d)) : Prop :=
  ∀ σ_vc : V × Fin d → Bool,
    SatisfiesFormula σ_vc (validColoringFormula V d) →
    SatisfiesFormula σ_vc legalF →
    IsSatisfiableFormula (pmEncoding G)

/-- Whenever `C` is nonempty, `rawQBFHolds G legalF` ignores vertex colors and holds iff the
underlying uncolored multigraph `G.toGraph` has a perfect matching. -/
theorem rawQBFHolds_iff_exists_isPerfectMatching {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) [Fintype E(G.toGraph)]
    {C : Set (V → Fin d)} {legalF : HybridFormula (V × Fin d)}
    (hrep : RepresentsLegalColorings C legalF) (hne : C.Nonempty) :
    rawQBFHolds G legalF ↔ ∃ M : Set E(G.toGraph), G.toGraph.IsPerfectMatching M := by
  rw [← pmEncoding_isSatisfiable_iff G]
  constructor
  · intro hraw
    obtain ⟨c, hc⟩ := hne
    let σ_vc : V × Fin d → Bool := fun p ↦ decide (c p.1 = p.2)
    have hval : SatisfiesFormula σ_vc (validColoringFormula V d) :=
      (satisfiesFormula_validColoringFormula_iff σ_vc).mpr ⟨c, fun _ _ ↦ rfl⟩
    have hleg : SatisfiesFormula σ_vc legalF := (hrep σ_vc c fun _ _ ↦ rfl).mpr hc
    exact hraw σ_vc hval hleg
  · intro hsat _ _ _
    exact hsat

/-- **Counterexample to Equation (1) (`mainPaper.tex:314, 318-334`)**: on `Fin 2` with
`d = 2` colors and `GHZ(2, 2)`, the graph with a single monochromatic red edge `s((0, 0), (1, 0))`
satisfies `rawQBFHolds`, yet fails `FORALL-PMVC` because it has no all-blue perfect matching. -/
theorem not_rawQBFHolds_iff_forallPMVC :
    ∃ (G : BicoloredGraph (Fin 2) (Sym2 (Fin 2 × Fin 2)) 2)
      (_ : Fintype E(G.toGraph))
      (C : Set (Fin 2 → Fin 2))
      (legalF : HybridFormula (Fin 2 × Fin 2)),
      RepresentsLegalColorings C legalF ∧
      rawQBFHolds G legalF ∧
      ¬ G.SatisfiesForallPMVC C := by
  classical
  let e₀ : Sym2 (Fin 2 × Fin 2) := s((0, 0), (1, 0))
  let G : BicoloredGraph (Fin 2) (Sym2 (Fin 2 × Fin 2)) 2 :=
    BicoloredGraph.ofSym2Edges (Fin 2) 2 {e₀} fun p q hpq hp ↦ by
      simp only [Set.mem_singleton_iff] at hpq
      dsimp only [e₀] at hpq
      rw [Sym2.eq_iff] at hpq
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have := congrArg Prod.fst h1 <;> have := congrArg Prod.fst h2 <;> simp_all
  let _ : Fintype E(G.toGraph) := Fintype.ofFinite _
  refine ⟨G, inferInstance, ghzColorings (Fin 2) 2, ghzLegalFormula (Fin 2) 2,
    representsLegalColorings_ghzLegalFormula (Fin 2) 2, ?_, ?_⟩
  · rw [rawQBFHolds_iff_exists_isPerfectMatching G
      (representsLegalColorings_ghzLegalFormula (Fin 2) 2)
      ⟨fun _ ↦ 0, mem_ghzColorings_iff.mpr ⟨0, rfl⟩⟩]
    have he₀ : e₀ ∈ E(G.toGraph) :=
      (BicoloredGraph.ofSym2Edges_edgeSet _ _).symm ▸ Set.mem_singleton e₀
    refine ⟨{⟨e₀, he₀⟩}, ?_⟩
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun e _ x hl ↦ G.loopless.not_isLoopAt e.1 x hl,
        fun e₁ he₁ e₂ he₂ hne ↦ by
          rcases he₁ with rfl; rcases he₂ with rfl; exact (hne rfl).elim⟩, fun v ↦ ?_⟩
    refine ⟨⟨e₀, he₀⟩, rfl, ?_⟩
    obtain ⟨v, _⟩ := v
    fin_cases v
    · exact ⟨1, (BicoloredGraph.ofSym2Edges_isLink _ _).mpr ⟨Set.mem_singleton e₀, 0, 0, rfl⟩⟩
    · exact ⟨0, (BicoloredGraph.ofSym2Edges_isLink _ _).mpr
        ⟨Set.mem_singleton e₀, 0, 0, Sym2.eq_swap⟩⟩
  · intro hforall
    rw [BicoloredGraph.satisfiesForallPMVC_iff] at hforall
    have hblue := hforall (fun _ ↦ 1) (mem_ghzColorings_iff.mpr ⟨1, rfl⟩)
    rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph] at hblue
    obtain ⟨M, hM⟩ := hblue
    obtain ⟨e, _, he0⟩ := (Graph.isPerfectMatching_def.mp hM).2
      ⟨0, BicoloredGraph.mem_vertexSet _ 0⟩
    let eVal : Sym2 (Fin 2 × Fin 2) := e.1
    have heE : eVal ∈ E((G.inducedColorGraph fun _ ↦ 1).toGraph) := e.2
    rw [BicoloredGraph.inducedColorGraph_edgeSet] at heE
    obtain ⟨heG, hcol⟩ := heE
    have heG' : eVal ∈ E(G.toGraph) := heG
    rw [BicoloredGraph.ofSym2Edges_edgeSet] at heG'
    have hee₀ : eVal = e₀ := Set.mem_singleton_iff.mp heG'
    obtain ⟨y, hy⟩ := he0
    have hyG := ((BicoloredGraph.inducedColorGraph_isLink_iff G (fun _ ↦ 1)).mp hy).1
    have hinc : G.toGraph.Inc eVal 0 := ⟨y, hyG⟩
    have h0 := hcol 0 hinc
    rw [hee₀] at h0
    have hepc : G.endpointColor e₀ 0 = 0 := by
      simp [G, e₀, sym2EndpointColor_mk_left]
    rw [hepc] at h0
    cases h0

/-- Color-compatibility clauses for the repaired Equation (1): `edge_e → vc_v^{endpointColor e v}`
whenever `v` is an endpoint of `e`. -/
def pmColorAgreement {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d) :
    HybridFormula ((V × Fin d) ⊕ E(G.toGraph)) :=
  { c | ∃ (e : E(G.toGraph)) (v : V), G.toGraph.Inc e.1 v ∧
    c = HybridConstraint.prop
      (PropositionalLogic.imp (.var (.inr e)) (.var (.inl (v, G.endpointColor e.1 v)))) }

/-- Repaired Equation (1) QBF condition (`mainPaper.tex:318-324`): for every valid legal coloring
`σ_vc`, there exists an edge assignment `σ_e` satisfying both `pmEncoding G` and
`pmColorAgreement G`. -/
noncomputable def qbfHolds {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    [Fintype E(G.toGraph)] (legalF : HybridFormula (V × Fin d)) : Prop :=
  ∀ σ_vc : V × Fin d → Bool,
    SatisfiesFormula σ_vc (validColoringFormula V d) →
    SatisfiesFormula σ_vc legalF →
    ∃ σ_e : E(G.toGraph) → Bool,
      SatisfiesFormula σ_e (pmEncoding G) ∧
      SatisfiesFormula (Sum.elim σ_vc σ_e) (pmColorAgreement G)

/-- Soundness and completeness of the repaired QBF encoding `qbfHolds`: `qbfHolds G legalF` holds
iff `G` satisfies `FORALL-PMVC` w.r.t. the represented legal coloring set `C`. -/
theorem qbfHolds_iff_forallPMVC {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    [Fintype E(G.toGraph)] {C : Set (V → Fin d)} {legalF : HybridFormula (V × Fin d)}
    (hrep : RepresentsLegalColorings C legalF) :
    qbfHolds G legalF ↔ G.SatisfiesForallPMVC C := by
  classical
  rw [BicoloredGraph.satisfiesForallPMVC_iff]
  constructor
  · intro hqbf c hc
    let σ_vc : V × Fin d → Bool := fun p ↦ decide (c p.1 = p.2)
    have hval : SatisfiesFormula σ_vc (validColoringFormula V d) :=
      (satisfiesFormula_validColoringFormula_iff σ_vc).mpr ⟨c, fun _ _ ↦ rfl⟩
    have hleg : SatisfiesFormula σ_vc legalF := (hrep σ_vc c fun _ _ ↦ rfl).mpr hc
    obtain ⟨σ_e, hpm, hagr⟩ := hqbf σ_vc hval hleg
    have hM := (satisfiesFormula_pmEncoding_iff G σ_e).mp hpm
    rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff]
    refine ⟨{e | σ_e e = true}, hM, funext fun v ↦ ?_⟩
    obtain ⟨e₀, he₀M, he₀v⟩ := (Graph.isPerfectMatching_def.mp hM).2 ⟨v, G.mem_vertexSet v⟩
    rw [G.inheritedColor_eq_of_mem_inc hM he₀M he₀v]
    have hc_agr := hagr _ ⟨e₀, v, he₀v, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Sum.elim_inr,
      Sum.elim_inl, Bool.or_eq_true, Bool.not_eq_true'] at hc_agr
    have htrue : σ_vc (v, G.endpointColor e₀.1 v) = true :=
      hc_agr.resolve_left (by simp [show σ_e e₀ = true from he₀M])
    exact (of_decide_eq_true htrue).symm
  · intro hforall σ_vc hval hleg
    obtain ⟨c, hc⟩ := (satisfiesFormula_validColoringFormula_iff σ_vc).mp hval
    have hcC : c ∈ C := (hrep σ_vc c hc).mp hleg
    have hpmw := hforall c hcC
    rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff] at hpmw
    obtain ⟨M, hM, rfl⟩ := hpmw
    let σ_e : E(G.toGraph) → Bool := fun e ↦ decide (e ∈ M)
    have hpm : SatisfiesFormula σ_e (pmEncoding G) :=
      (satisfiesFormula_pmEncoding_iff G σ_e).mpr (by convert hM using 1; ext e; simp [σ_e])
    refine ⟨σ_e, hpm, fun k hk ↦ ?_⟩
    rcases hk with ⟨e, v, hev, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Sum.elim_inr,
      Sum.elim_inl, Bool.or_eq_true, Bool.not_eq_true']
    by_cases heM : e ∈ M
    · right
      rw [hc v (G.endpointColor e.1 v), decide_eq_true_eq]
      exact G.inheritedColor_eq_of_mem_inc hM heM hev
    · left
      simp [σ_e, heM]

end Papers.arxiv_2301_09833
