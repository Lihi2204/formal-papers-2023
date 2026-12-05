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
public import Papers.arxiv_2308_08252.Encoding
public import CslibFrontier.Computability.PostCorrespondence.Basic
public import CslibFrontier.Computability.PostCorrespondence.Rewrite
public import Mathlib.Computability.RE
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import CslibFrontier.Computability.PostCorrespondence.OfTM0
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Data.Set.Finite.Basic

/-!
# Role-Value-Maps, Undecidability of `ELX_F1`, and Example 6

Formalizes the first part of Section 4 of `arXiv:2308.08252`: role-value-maps (Definition 10),
emulation of role-value-maps in `ELX_F1` (Lemma 6 / `lem:roleValueMapEmulation`), unconditional
undecidability of axiom entailment in `EL` extended with role-value-maps (Baader 2003) and in
`ELX_F1` (Theorem 4, proved directly from the halting problem via the universal `TM0` semi-Thue
simulation in `CslibFrontier` under standard Lean axioms), and Example 6 showing that the
expansion base `H^∞` can be infinite for `ELX_F1`.

## Main definitions

* `Papers.arxiv_2308_08252.RoleValueMap`, `relComp`, `ModelsRVM`: role-value-maps
  (Definition 10).
* `Papers.arxiv_2308_08252.ELXF1Entailment`, `ELXF1SchemaEntailment`, `ELRVMEntailment`:
  decision problems for axiom entailment in `ELX_F1` and in `EL` with role-value-maps.

## Main results

* `Papers.arxiv_2308_08252.modelsSO_existsChain_iff_relComp_subset`: Lemma 6
  (`lem:roleValueMapEmulation`).
* `Papers.arxiv_2308_08252.not_computablePred_elRVMEntailment`: undecidability of axiom
  entailment in `EL` extended with role-value-maps.
* `Papers.arxiv_2308_08252.not_computablePred_elxF1Entailment`,
  `not_computablePred_of_agrees_elxF1Entailment`,
  `not_computablePred_elxF1SchemaEntailment`: Theorem 4 (undecidability of axiom entailment in
  `ELX_F1`, even for a fixed ontology and ground `EL` query axioms).
* `Papers.arxiv_2308_08252.example6_infinite_expansionBase`: Example 6.
-/

public section

namespace Papers.arxiv_2308_08252

universe u v w d

/-! ### Role-Value-Maps and Lemma 6 (Definition 10, `lem:roleValueMapEmulation`) -/

section RoleValueMaps

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- A role-value-map `r₁ ∘ ⋯ ∘ rₘ ⊑ s₁ ∘ ⋯ ∘ sₙ` with `m, n ≥ 1`
(Definition 10 / `def:roleValueMap` of `arXiv:2308.08252`). -/
@[ext]
structure RoleValueMap (NR : Type v) : Type v where
  /-- Left-hand role chain `r₁, …, rₘ`. -/
  lhs : List NR
  /-- Right-hand role chain `s₁, …, sₙ`. -/
  rhs : List NR
  /-- The left-hand chain is nonempty (`m ≥ 1`). -/
  lhs_ne : lhs ≠ []
  /-- The right-hand chain is nonempty (`n ≥ 1`). -/
  rhs_ne : rhs ≠ []

/-- Composition `r₁^I ∘ ⋯ ∘ rₘ^I` of binary role relations along a list of role names
(empty list gives the identity relation). -/
def relComp (I : Interp.{u, v, d} NC NR) : List NR → Set (I.Dom × I.Dom)
  | [] => {p | p.1 = p.2}
  | r :: rs => {p | ∃ y : I.Dom, (p.1, y) ∈ I.role r ∧ (y, p.2) ∈ relComp I rs}

@[simp] theorem mem_relComp_nil {I : Interp.{u, v, d} NC NR} {x z : I.Dom} :
    (x, z) ∈ relComp I [] ↔ x = z := by rfl

@[simp] theorem mem_relComp_cons {I : Interp.{u, v, d} NC NR} {r : NR} {rs : List NR}
    {x z : I.Dom} :
    (x, z) ∈ relComp I (r :: rs) ↔ ∃ y : I.Dom, (x, y) ∈ I.role r ∧ (y, z) ∈ relComp I rs := by
  rfl

theorem mem_relComp_singleton {I : Interp.{u, v, d} NC NR} {r : NR} {x z : I.Dom} :
    (x, z) ∈ relComp I [r] ↔ (x, z) ∈ I.role r := by
  simp only [mem_relComp_cons, mem_relComp_nil]
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨z, h, rfl⟩⟩

theorem mem_relComp_append {I : Interp.{u, v, d} NC NR} {rs ss : List NR} {x z : I.Dom} :
    (x, z) ∈ relComp I (rs ++ ss) ↔
      ∃ y : I.Dom, (x, y) ∈ relComp I rs ∧ (y, z) ∈ relComp I ss := by
  induction rs generalizing x with
  | nil =>
    simp only [List.nil_append, mem_relComp_nil]
    exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons r rs ih =>
    simp only [List.cons_append, mem_relComp_cons]
    constructor
    · rintro ⟨w, hxw, hres⟩
      rcases (ih (x := w)).mp hres with ⟨y, hwy, hyz⟩
      exact ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
    · rintro ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
      exact ⟨w, hxw, (ih (x := w)).mpr ⟨y, hwy, hyz⟩⟩

/-- Satisfaction of a role-value-map `I ⊨ r₁ ∘ ⋯ ∘ rₘ ⊑ s₁ ∘ ⋯ ∘ sₙ`
(Definition 10 of `arXiv:2308.08252`). -/
def ModelsRVM (I : Interp.{u, v, d} NC NR) (rvm : RoleValueMap NR) : Prop :=
  relComp I rvm.lhs ⊆ relComp I rvm.rhs

theorem modelsRVM_iff {I : Interp.{u, v, d} NC NR} {rvm : RoleValueMap NR} :
    ModelsRVM I rvm ↔ relComp I rvm.lhs ⊆ relComp I rvm.rhs := by rfl

/-- Evaluation of a nested existential chain `∃r₁.…∃rₘ.C` equals preimage under `relComp`. -/
theorem mem_eval_existsChain_iff {I : Interp.{u, v, d} NC NR} {η : Valuation I NX}
    {rs : List NR} {C : ELXConcept NC NR NX} {x : I.Dom} :
    x ∈ (ELXConcept.existsChain rs C).eval I η ↔
      ∃ z ∈ C.eval I η, (x, z) ∈ relComp I rs := by
  induction rs generalizing x with
  | nil =>
    simp only [ELXConcept.existsChain_nil, mem_relComp_nil]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨_, h, rfl⟩ => h⟩
  | cons r rs ih =>
    simp only [ELXConcept.existsChain_cons, ELXConcept.eval_existsR, Set.mem_ofPred_eq,
      mem_relComp_cons]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases (ih (x := y)).mp hy with ⟨z, hz, hyz⟩
      exact ⟨z, hz, y, hxy, hyz⟩
    · rintro ⟨z, hz, y, hxy, hyz⟩
      exact ⟨y, (ih (x := y)).mpr ⟨z, hz, hyz⟩, hxy⟩

/-- Translate a role-value-map `r₁ ∘ ⋯ ∘ rₘ ⊑ s₁ ∘ ⋯ ∘ sₙ` into the `ELX_F1` axiom
`∃r₁.…∃rₘ.X ⊑ ∃s₁.…∃sₙ.X`. -/
@[expose] def RoleValueMap.toELXAxiom (rvm : RoleValueMap NR) (X : NX) : ELXAxiom NC NR NX :=
  ⟨ELXConcept.existsChain rvm.lhs (.var X), ELXConcept.existsChain rvm.rhs (.var X)⟩

/-- Every translated role-value-map belongs to `ELX_F1`. -/
theorem RoleValueMap.isELXF1_toELXAxiom (rvm : RoleValueMap NR) (X : NX) :
    (rvm.toELXAxiom (NC := NC) X).IsELXF1 := by
  refine ELXAxiom.isELXF1_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [ELXAxiom.isRangeRestricted_iff]
    simp [RoleValueMap.toELXAxiom]
  · simp [RoleValueMap.toELXAxiom]
  · exact ELXConcept.isSafe_existsChain_var rvm.rhs_ne X

/-- **Lemma 6 (`lem:roleValueMapEmulation`, `main.tex:816-822`)**:
For every interpretation `I`,
`I ⊨² ∃r₁.…∃rₘ.X ⊑ ∃s₁.…∃sₙ.X` if and only if `r₁^I ∘ ⋯ ∘ rₘ^I ⊆ s₁^I ∘ ⋯ ∘ sₙ^I`. -/
theorem modelsSO_existsChain_iff_relComp_subset (I : Interp.{u, v, d} NC NR)
    (rs ss : List NR) (X : NX) :
    ModelsSO I ⟨ELXConcept.existsChain rs (.var X), ELXConcept.existsChain ss (.var X)⟩ ↔
      relComp I rs ⊆ relComp I ss := by
  rw [modelsSO_iff]
  constructor
  · rintro h ⟨x, z⟩ hxz
    let η : Valuation I NX := fun _ => {z}
    have hxin : x ∈ (ELXConcept.existsChain rs (.var X)).eval I η :=
      mem_eval_existsChain_iff.mpr ⟨z, by rw [ELXConcept.eval_var]; exact Set.mem_singleton z, hxz⟩
    have hxout : x ∈ (ELXConcept.existsChain ss (.var X)).eval I η :=
      modelsAt_iff.mp (h η) hxin
    rcases mem_eval_existsChain_iff.mp hxout with ⟨z', hz', hxz'⟩
    simp only [ELXConcept.eval_var, η, Set.mem_singleton_iff] at hz'
    subst hz'
    exact hxz'
  · intro hsub η
    rw [modelsAt_iff]
    intro x hx
    rcases mem_eval_existsChain_iff.mp hx with ⟨z, hz, hxz⟩
    exact mem_eval_existsChain_iff.mpr ⟨z, hz, hsub hxz⟩

/-- Emulation stated directly on a `RoleValueMap`. -/
theorem modelsSO_toELXAxiom_iff_modelsRVM (I : Interp.{u, v, d} NC NR)
    (rvm : RoleValueMap NR) (X : NX) :
    ModelsSO I (rvm.toELXAxiom (NC := NC) X) ↔ ModelsRVM I rvm :=
  modelsSO_existsChain_iff_relComp_subset I rvm.lhs rvm.rhs X

end RoleValueMaps

/-! ### Free Word-Rewriting Model and Reduction from Nonempty Semi-Thue Systems -/

section WordRewritingReduction

open Relation Cslib.PostCorrespondence

/-- Translate a list of rewriting rules (dominoes with nonempty top and bottom) into `ELX_F1`
axioms. -/
@[expose] def rulesToELXF1 (rules : List (Domino ℕ)) : List (ELXAxiom ℕ ℕ ℕ) :=
  rules.map fun d => ⟨ELXConcept.existsChain d.top (.var 0),
    ELXConcept.existsChain d.bottom (.var 0)⟩

theorem isELXF1_of_mem_rulesToELXF1 {rules : List (Domino ℕ)}
    (hne : ∀ d ∈ rules, d.top ≠ [] ∧ d.bottom ≠ [])
    {β : ELXAxiom ℕ ℕ ℕ} (hβ : β ∈ rulesToELXF1 rules) : β.IsELXF1 := by
  simp only [rulesToELXF1, List.mem_map] at hβ
  rcases hβ with ⟨d, hd, rfl⟩
  let rvm : RoleValueMap ℕ := ⟨d.top, d.bottom, (hne d hd).1, (hne d hd).2⟩
  exact rvm.isELXF1_toELXAxiom 0

/-- Congruence of `relComp` under a single semi-Thue rewriting step. -/
private theorem relComp_subset_of_rewrites {I : Interp.{0, 0, d} ℕ ℕ}
    {R : Domino ℕ → Prop} (hR : ∀ d, R d → relComp I d.top ⊆ relComp I d.bottom)
    {u v : List ℕ} (h : Rewrites R u v) : relComp I u ⊆ relComp I v := by
  rcases h with ⟨p, d, s, hd, rfl, rfl⟩
  rintro ⟨x, z⟩ hxz
  rcases mem_relComp_append.mp hxz with ⟨y₂, hxy₂, hy₂z⟩
  rcases mem_relComp_append.mp hxy₂ with ⟨y₁, hxy₁, hy₁y₂⟩
  exact mem_relComp_append.mpr ⟨y₂, mem_relComp_append.mpr ⟨y₁, hxy₁, hR d hd hy₁y₂⟩, hy₂z⟩

/-- Congruence of `relComp` under reflexive-transitive semi-Thue rewriting. -/
private theorem relComp_subset_of_reflTransGen {I : Interp.{0, 0, d} ℕ ℕ}
    {R : Domino ℕ → Prop} (hR : ∀ d, R d → relComp I d.top ⊆ relComp I d.bottom)
    {u v : List ℕ} (h : ReflTransGen (Rewrites R) u v) : relComp I u ⊆ relComp I v := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact ih.trans (relComp_subset_of_rewrites hR hstep)

/-- Free word-rewriting interpretation for a semi-Thue relation `R` and starting word `u`:
`Δ^I = List ℕ`, `0^I = {u}`, and `(w₁, w₂) ∈ r^I ↔ w₂ →*_R w₁ ++ [r]`. -/
private abbrev wordInterp (R : Domino ℕ → Prop) (u : List ℕ) : Interp.{0, 0, 0} ℕ ℕ where
  Dom := List ℕ
  nonempty := ⟨[]⟩
  concept A := if A = 0 then {u} else ∅
  role r := {p | ReflTransGen (Rewrites R) p.2 (p.1 ++ [r])}

/-- Exact characterization of `relComp (wordInterp R u) w` for every nonempty word `w ≠ []`. -/
private theorem mem_relComp_wordInterp_iff (R : Domino ℕ → Prop) (u : List ℕ)
    {w : List ℕ} (hw : w ≠ []) (w₁ w₂ : List ℕ) :
    (w₁, w₂) ∈ relComp (wordInterp R u) w ↔
      ReflTransGen (Rewrites R) w₂ (w₁ ++ w) := by
  induction w generalizing w₁ with
  | nil => exact (hw rfl).elim
  | cons r ws ih =>
    cases ws with
    | nil =>
      rw [mem_relComp_singleton]
      rfl
    | cons r' ws' =>
      rw [mem_relComp_cons]
      have hne : r' :: ws' ≠ [] := List.cons_ne_nil r' ws'
      constructor
      · rintro ⟨y, hxy, hyz⟩
        have hy : ReflTransGen (Rewrites R) y (w₁ ++ [r]) := hxy
        have hz : ReflTransGen (Rewrites R) w₂ (y ++ (r' :: ws')) := (ih hne y).mp hyz
        have happ : ReflTransGen (Rewrites R) (y ++ (r' :: ws'))
            ((w₁ ++ [r]) ++ (r' :: ws')) := reflTransGen_rewrites_append_right hy _
        simpa only [List.append_assoc, List.singleton_append] using hz.trans happ
      · intro h
        refine ⟨w₁ ++ [r], ReflTransGen.refl, (ih hne (w₁ ++ [r])).mpr ?_⟩
        simpa only [List.append_assoc, List.singleton_append] using h

/-- `wordInterp R u` satisfies the role-value-map of every nonempty rule `d` in `R`. -/
private theorem wordInterp_relComp_subset (R : Domino ℕ → Prop) (u : List ℕ)
    {d : Domino ℕ} (hd : R d) (htop : d.top ≠ []) (hbot : d.bottom ≠ []) :
    relComp (wordInterp R u) d.top ⊆ relComp (wordInterp R u) d.bottom := by
  rintro ⟨w₁, w₂⟩ h
  have h' := (mem_relComp_wordInterp_iff R u htop w₁ w₂).mp h
  refine (mem_relComp_wordInterp_iff R u hbot w₁ w₂).mpr ?_
  have hstep : Rewrites R (w₁ ++ d.top) (w₁ ++ d.bottom) :=
    ⟨w₁, d, [], hd, by simp, by simp⟩
  exact h'.tail hstep

/-- Exact equivalence between `ELX_F1` entailment for role-value-map rules and semi-Thue
word reachability. -/
theorem soEntails_rulesToELXF1_iff_reflTransGen {rules : List (Domino ℕ)}
    (hne : ∀ d ∈ rules, d.top ≠ [] ∧ d.bottom ≠ [])
    {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ []) :
    SOEntails.{0, 0, 0, 0} {β | β ∈ rulesToELXF1 rules}
      ⟨ELXConcept.existsChain u (.atom 0), ELXConcept.existsChain v (.atom 0)⟩ ↔
      ReflTransGen (Rewrites (· ∈ rules)) u v := by
  constructor
  · intro hent
    let I := wordInterp (· ∈ rules) u
    have hIK : ModelsSOOntology I {β | β ∈ rulesToELXF1 rules} := by
      rw [modelsSOOntology_iff]
      intro β hβ
      simp only [Set.mem_ofPred_eq, rulesToELXF1, List.mem_map] at hβ
      rcases hβ with ⟨d, hd, rfl⟩
      exact (modelsSO_existsChain_iff_relComp_subset I d.top d.bottom 0).mpr
        (wordInterp_relComp_subset (· ∈ rules) u hd (hne d hd).1 (hne d hd).2)
    have hmod := modelsAt_iff.mp
      (modelsSO_iff.mp (soEntails_iff.mp hent I hIK) (fun _ : ℕ => ∅))
    have hnil_in : ([] : List ℕ) ∈
        (ELXConcept.existsChain (NX := ℕ) u (.atom 0)).eval I (fun _ => ∅) := by
      refine mem_eval_existsChain_iff.mpr ⟨u, ?_, ?_⟩
      · simp [I, wordInterp]
      · exact (mem_relComp_wordInterp_iff (· ∈ rules) u hu [] u).mpr ReflTransGen.refl
    have hnil_out := hmod hnil_in
    rcases mem_eval_existsChain_iff.mp hnil_out with ⟨z, hz, hrel⟩
    simp only [ELXConcept.eval_atom, I, wordInterp, ↓reduceIte, Set.mem_singleton_iff] at hz
    rw [hz] at hrel
    simpa only [List.nil_append] using
      (mem_relComp_wordInterp_iff (· ∈ rules) u hv [] u).mp hrel
  · intro hrt
    rw [soEntails_iff]
    intro I hI
    have hR : ∀ d, d ∈ rules → relComp I d.top ⊆ relComp I d.bottom := by
      intro d hd
      have hmem : (⟨ELXConcept.existsChain d.top (.var 0),
          ELXConcept.existsChain d.bottom (.var 0)⟩ : ELXAxiom ℕ ℕ ℕ) ∈
          {β | β ∈ rulesToELXF1 rules} :=
        List.mem_map.mpr ⟨d, hd, rfl⟩
      exact (modelsSO_existsChain_iff_relComp_subset I d.top d.bottom 0).mp
        (modelsSOOntology_iff.mp hI _ hmem)
    have hsub := relComp_subset_of_reflTransGen hR hrt
    rw [modelsSO_iff]
    intro η
    rw [modelsAt_iff]
    intro x hx
    rcases mem_eval_existsChain_iff.mp hx with ⟨z, hz, hxz⟩
    exact mem_eval_existsChain_iff.mpr ⟨z, hz, hsub hxz⟩

end WordRewritingReduction

/-! ### Nonempty Semi-Thue Simulation of Universal `TM0` and Theorem 4 -/

section Theorem4Undecidability

open Relation Turing StateTransition Cslib.PostCorrespondence Cslib.PostCorrespondence.OfTM0

section TM0Sim

variable {Γ Λ : Type*}

/-- Configuration word `⊢ L⁻¹ x R ⊣` matching `OfTM0.word`. -/
private def cfgWord (x : Letter Γ Λ) (L R : List Γ) : List (Letter Γ Λ) :=
  Letter.lb :: (L.reverse.map Letter.sym ++ x :: (R.map Letter.sym ++ [Letter.rb]))

private def IsActiveLetter : Letter Γ Λ → Prop
  | Letter.cell _ _ => True
  | Letter.halt => True
  | _ => False

private theorem split_active_letter {x y : Letter Γ Λ} (hy : IsActiveLetter y) :
    ∀ {p s u v : List (Letter Γ Λ)},
      (∀ z ∈ u, ¬IsActiveLetter z) → (∀ z ∈ v, ¬IsActiveLetter z) →
      p ++ y :: s = u ++ x :: v → p = u ∧ y = x ∧ s = v
  | [], _, [], _, _, _, h => ⟨rfl, List.cons.inj h⟩
  | [], _, _ :: _, _, hu, _, h => by
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact absurd hy (hu y List.mem_cons_self)
  | _ :: p, _, [], _, _, hv, h => by
    obtain ⟨-, h⟩ := List.cons.inj h
    exact absurd hy (hv y (h ▸ List.mem_append_right p List.mem_cons_self))
  | _ :: _, _, _ :: _, _, hu, hv, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ :=
      split_active_letter hy (fun w hw => hu w (List.mem_cons_of_mem _ hw)) hv h
    exact ⟨congrArg _ h₁, h₂, h₃⟩

private theorem not_active_left_tape (L : List Γ) :
    ∀ z ∈ (Letter.lb :: L.reverse.map Letter.sym : List (Letter Γ Λ)), ¬IsActiveLetter z :=
  fun _ hz => by
    rcases (List.mem_cons.mp hz).imp_right List.mem_map.mp with rfl | ⟨_, -, rfl⟩ <;> exact id

private theorem not_active_right_tape (R : List Γ) :
    ∀ z ∈ (R.map Letter.sym ++ [Letter.rb] : List (Letter Γ Λ)), ¬IsActiveLetter z :=
  fun _ hz => by
    rcases (List.mem_append.mp hz).imp List.mem_map.mp List.mem_singleton.mp with
      ⟨_, -, rfl⟩ | rfl <;> exact id

private theorem split_cfgWord {x y : Letter Γ Λ} {L R : List Γ} {p s : List (Letter Γ Λ)}
    (h : p ++ y :: s = cfgWord x L R) (hy : IsActiveLetter y) :
    p = Letter.lb :: L.reverse.map Letter.sym ∧ y = x ∧ s = R.map Letter.sym ++ [Letter.rb] :=
  split_active_letter hy (not_active_left_tape L) (not_active_right_tape R) h

private theorem split1_cfg {x y : Letter Γ Λ} {L R : List Γ} {p s : List (Letter Γ Λ)}
    (h : p ++ [y] ++ s = cfgWord x L R) (hy : IsActiveLetter y) :
    p = Letter.lb :: L.reverse.map Letter.sym ∧ y = x ∧ s = R.map Letter.sym ++ [Letter.rb] :=
  split_cfgWord (by rw [← h, List.append_assoc, List.singleton_append]) hy

private theorem split2_cfg {x y z : Letter Γ Λ} {L R : List Γ} {p s : List (Letter Γ Λ)}
    (h : p ++ [y, z] ++ s = cfgWord x L R) (hy : IsActiveLetter y) :
    p = Letter.lb :: L.reverse.map Letter.sym ∧ y = x ∧
      z :: s = R.map Letter.sym ++ [Letter.rb] :=
  split_cfgWord (by rw [← h]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hy

private theorem split2'_cfg {x y z : Letter Γ Λ} {L R : List Γ} {p s : List (Letter Γ Λ)}
    (h : p ++ [z, y] ++ s = cfgWord x L R) (hy : IsActiveLetter y) :
    p ++ [z] = Letter.lb :: L.reverse.map Letter.sym ∧ y = x ∧
      s = R.map Letter.sym ++ [Letter.rb] :=
  split_cfgWord (by rw [← h]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hy

private theorem peel_right_sym_cfg {R : List Γ} {s : List (Letter Γ Λ)} {c : Γ}
    (h : Letter.sym c :: s = R.map Letter.sym ++ [Letter.rb]) :
    ∃ R', R = c :: R' ∧ s = R'.map Letter.sym ++ [Letter.rb] := by
  rcases R with _ | ⟨c', R'⟩ <;> cases h
  exact ⟨R', rfl, rfl⟩

private theorem peel_right_rb_cfg {R : List Γ} {s : List (Letter Γ Λ)}
    (h : (Letter.rb : Letter Γ Λ) :: s = R.map Letter.sym ++ [Letter.rb]) : R = [] ∧ s = [] := by
  rcases R with _ | ⟨c', R'⟩ <;> cases h
  exact ⟨rfl, rfl⟩

private theorem peel_left_sym_cfg {L : List Γ} {p : List (Letter Γ Λ)} {c : Γ}
    (h : p ++ [Letter.sym c] = Letter.lb :: L.reverse.map Letter.sym) :
    ∃ L', L = c :: L' ∧ p = Letter.lb :: L'.reverse.map Letter.sym := by
  rcases L with _ | ⟨c', L'⟩
  · exact nomatch (List.append_inj' (s₂ := []) (t₂ := [Letter.lb]) h rfl).2
  · rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.cons_append] at h
    obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' h rfl
    exact ⟨L', rfl, rfl⟩

private theorem peel_left_lb_cfg {L : List Γ} {p : List (Letter Γ Λ)}
    (h : p ++ [Letter.lb] = Letter.lb :: L.reverse.map Letter.sym) : L = [] ∧ p = [] := by
  rcases L with _ | ⟨c', L'⟩
  · exact ⟨rfl, (List.append_inj' (s₂ := []) (t₂ := [Letter.lb]) h rfl).1⟩
  · rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.cons_append] at h
    exact nomatch (List.append_inj' h rfl).2

section MachineRules

variable [Inhabited Γ] [Inhabited Λ]

/-- The nonempty rules of `OfTM0.Rule M` (all rules except `finish`, which erases to `[]`). -/
private def NonEmptyRule (M : TM0.Machine Γ Λ) (d : Domino (Letter Γ Λ)) : Prop :=
  OfTM0.Rule M d ∧ d.bottom ≠ []

private theorem rule_top_ne_nil {M : TM0.Machine Γ Λ} {d : Domino (Letter Γ Λ)}
    (hd : OfTM0.Rule M d) : d.top ≠ [] := by
  cases hd <;> simp

private theorem halt_rewrites_to_end {M : TM0.Machine Γ Λ} :
    ∀ L R : List Γ,
      ReflTransGen (Rewrites (NonEmptyRule M)) (cfgWord Letter.halt L R)
        [Letter.lb, Letter.halt, Letter.rb]
  | c :: L, R =>
    ReflTransGen.head
      ⟨Letter.lb :: L.reverse.map Letter.sym, ⟨[Letter.sym c, Letter.halt], [Letter.halt]⟩,
        R.map Letter.sym ++ [Letter.rb], ⟨OfTM0.Rule.eatLeft c, by simp⟩,
        by simp [cfgWord], by simp [cfgWord]⟩
      (halt_rewrites_to_end L R)
  | [], c :: R =>
    ReflTransGen.head
      ⟨[Letter.lb], ⟨[Letter.halt, Letter.sym c], [Letter.halt]⟩,
        R.map Letter.sym ++ [Letter.rb], ⟨OfTM0.Rule.eatRight c, by simp⟩,
        by simp [cfgWord], by simp [cfgWord]⟩
      (halt_rewrites_to_end [] R)
  | [], [] => by
    simpa [cfgWord] using ReflTransGen.refl

private theorem reaches_imp_nonEmptyRule {M : TM0.Machine Γ Λ} {c c' : TM0.Cfg Γ Λ}
    (h : StateTransition.Reaches (TM0.step M) c c') (hc' : TM0.step M c' = none) :
    ∀ q a L R, c = TM0.cfgOf q a L R →
      ReflTransGen (Rewrites (NonEmptyRule M)) (cfgWord (Letter.cell q a) L R)
        [Letter.lb, Letter.halt, Letter.rb] := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rintro q a L R rfl
    refine ReflTransGen.head
      ⟨Letter.lb :: L.reverse.map Letter.sym, ⟨[Letter.cell q a], [Letter.halt]⟩,
        R.map Letter.sym ++ [Letter.rb],
        ⟨OfTM0.Rule.stop (Option.map_eq_none_iff.mp hc'), by simp⟩,
        by simp [cfgWord], by simp [cfgWord]⟩
      (halt_rewrites_to_end L R)
  | @head c₀ c₁ hstep _ ih =>
    rintro q a L R rfl
    rcases hM : M q a with _ | ⟨q', dir | b⟩
    · simp [Option.mem_def, TM0.step_of_eq_none hM] at hstep
    · cases dir with
      | left =>
        rw [Option.mem_def, TM0.step_of_eq_left hM, Option.some_inj] at hstep
        rcases L with _ | ⟨c', L'⟩
        · refine ReflTransGen.head
            ⟨[], ⟨[Letter.lb, Letter.cell q a], [Letter.lb, Letter.cell q' default, Letter.sym a]⟩,
              R.map Letter.sym ++ [Letter.rb], ⟨OfTM0.Rule.leftEnd hM, by simp⟩,
              by simp [cfgWord], by simp [cfgWord]⟩
            (ih q' default [] (a :: R) hstep.symm)
        · refine ReflTransGen.head
            ⟨Letter.lb :: L'.reverse.map Letter.sym,
              ⟨[Letter.sym c', Letter.cell q a], [Letter.cell q' c', Letter.sym a]⟩,
              R.map Letter.sym ++ [Letter.rb], ⟨OfTM0.Rule.left c' hM, by simp⟩,
              by simp [cfgWord], by simp [cfgWord]⟩
            (ih q' c' L' (a :: R) hstep.symm)
      | right =>
        rw [Option.mem_def, TM0.step_of_eq_right hM, Option.some_inj] at hstep
        rcases R with _ | ⟨c', R'⟩
        · refine ReflTransGen.head
            ⟨Letter.lb :: L.reverse.map Letter.sym,
              ⟨[Letter.cell q a, Letter.rb], [Letter.sym a, Letter.cell q' default, Letter.rb]⟩,
              [], ⟨OfTM0.Rule.rightEnd hM, by simp⟩,
              by simp [cfgWord], by simp [cfgWord]⟩
            (ih q' default (a :: L) [] hstep.symm)
        · refine ReflTransGen.head
            ⟨Letter.lb :: L.reverse.map Letter.sym,
              ⟨[Letter.cell q a, Letter.sym c'], [Letter.sym a, Letter.cell q' c']⟩,
              R'.map Letter.sym ++ [Letter.rb], ⟨OfTM0.Rule.right c' hM, by simp⟩,
              by simp [cfgWord], by simp [cfgWord]⟩
            (ih q' c' (a :: L) R' hstep.symm)
    · rw [Option.mem_def, TM0.step_of_eq_write hM, Option.some_inj] at hstep
      refine ReflTransGen.head
        ⟨Letter.lb :: L.reverse.map Letter.sym, ⟨[Letter.cell q a], [Letter.cell q' b]⟩,
          R.map Letter.sym ++ [Letter.rb], ⟨OfTM0.Rule.write hM, by simp⟩,
          by simp [cfgWord], by simp [cfgWord]⟩
        (ih q' b L R hstep.symm)

private def GoodCfg (M : TM0.Machine Γ Λ) (l : List Γ) (w : List (Letter Γ Λ)) : Prop :=
  (∃ q a L R, StateTransition.Reaches (TM0.step M) (TM0.init l) (TM0.cfgOf q a L R) ∧
      w = cfgWord (Letter.cell q a) L R) ∨
    ((TM0.eval M l).Dom ∧ ∃ L R, w = cfgWord Letter.halt L R)

private theorem goodCfg_of_rewrites {M : TM0.Machine Γ Λ} {l : List Γ}
    {u v : List (Letter Γ Λ)} (hu : GoodCfg M l u) (h : Rewrites (NonEmptyRule M) u v) :
    GoodCfg M l v := by
  obtain ⟨p, d, s, ⟨hd, hbot⟩, rfl, rfl⟩ := h
  rcases hu with ⟨q, a, L, R, hr, hw⟩ | ⟨hh, L, R, hw⟩
  · cases hd with
    | stop hM =>
      obtain ⟨rfl, ⟨⟩, rfl⟩ := split1_cfg hw trivial
      exact Or.inr ⟨(TM0.eval_dom_iff M l).mpr ⟨_, hr, TM0.step_of_eq_none hM L R⟩,
        L, R, by simp [cfgWord]⟩
    | @write _ _ q' b hM =>
      obtain ⟨rfl, ⟨⟩, rfl⟩ := split1_cfg hw trivial
      exact Or.inl ⟨q', b, L, R, hr.tail (TM0.step_of_eq_write hM L R), by simp [cfgWord]⟩
    | @right _ _ q' c hM =>
      obtain ⟨rfl, ⟨⟩, hs⟩ := split2_cfg hw trivial
      obtain ⟨R', rfl, rfl⟩ := peel_right_sym_cfg hs
      exact Or.inl ⟨q', c, _ :: L, R', hr.tail (TM0.step_of_eq_right hM L (c :: R')),
        by simp [cfgWord]⟩
    | @rightEnd _ _ q' hM =>
      obtain ⟨rfl, ⟨⟩, hs⟩ := split2_cfg hw trivial
      obtain ⟨rfl, rfl⟩ := peel_right_rb_cfg hs
      exact Or.inl ⟨q', default, _ :: L, [], hr.tail (TM0.step_of_eq_right hM L []),
        by simp [cfgWord]⟩
    | @left _ _ q' c hM =>
      obtain ⟨hp, ⟨⟩, rfl⟩ := split2'_cfg hw trivial
      obtain ⟨L', rfl, rfl⟩ := peel_left_sym_cfg hp
      exact Or.inl ⟨q', c, L', _ :: R, hr.tail (TM0.step_of_eq_left hM (c :: L') R),
        by simp [cfgWord]⟩
    | @leftEnd _ _ q' hM =>
      obtain ⟨hp, ⟨⟩, rfl⟩ := split2'_cfg hw trivial
      obtain ⟨rfl, rfl⟩ := peel_left_lb_cfg hp
      exact Or.inl ⟨q', default, [], _ :: R, hr.tail (TM0.step_of_eq_left hM [] R),
        by simp [cfgWord]⟩
    | eatLeft _ => exact nomatch (split2'_cfg hw trivial).2.1
    | eatRight _ => exact nomatch (split2_cfg hw trivial).2.1
    | finish => exact (hbot rfl).elim
  · cases hd with
    | stop _ | write _ => exact nomatch (split1_cfg hw trivial).2.1
    | right _ _ | rightEnd _ => exact nomatch (split2_cfg hw trivial).2.1
    | left _ _ | leftEnd _ => exact nomatch (split2'_cfg hw trivial).2.1
    | eatLeft c =>
      obtain ⟨hp, -, rfl⟩ := split2'_cfg hw trivial
      obtain ⟨L', rfl, rfl⟩ := peel_left_sym_cfg hp
      exact Or.inr ⟨hh, L', R, by simp [cfgWord]⟩
    | eatRight c =>
      obtain ⟨rfl, -, hs⟩ := split2_cfg hw trivial
      obtain ⟨R', rfl, rfl⟩ := peel_right_sym_cfg hs
      exact Or.inr ⟨hh, L, R', by simp [cfgWord]⟩
    | finish => exact (hbot rfl).elim

private theorem goodCfg_of_reflTransGen {M : TM0.Machine Γ Λ} {l : List Γ}
    {w : List (Letter Γ Λ)}
    (hrt : ReflTransGen (Rewrites (NonEmptyRule M))
      (cfgWord (Letter.cell default l.headI) [] l.tail) w) :
    GoodCfg M l w := by
  induction hrt with
  | refl =>
    exact Or.inl ⟨default, l.headI, [], l.tail, by rw [← TM0.init_eq l]; exact ReflTransGen.refl,
      rfl⟩
  | tail _ hstep ih => exact goodCfg_of_rewrites ih hstep

private theorem eval_dom_iff_nonEmptyRule_reaches (M : TM0.Machine Γ Λ) (l : List Γ) :
    (TM0.eval M l).Dom ↔
      ReflTransGen (Rewrites (NonEmptyRule M))
        (cfgWord (Letter.cell default l.headI) [] l.tail)
        [Letter.lb, Letter.halt, Letter.rb] := by
  constructor
  · intro hdom
    rcases (TM0.eval_dom_iff M l).mp hdom with ⟨c', hreach, hhalt⟩
    exact reaches_imp_nonEmptyRule hreach hhalt default l.headI [] l.tail (TM0.init_eq l)
  · intro hrt
    rcases goodCfg_of_reflTransGen hrt with ⟨q, a, L, R, -, hw⟩ | ⟨hdom, -⟩
    · have hact : [Letter.lb] ++ Letter.halt :: [Letter.rb] = cfgWord (Letter.cell q a) L R := hw
      exact nomatch (split_cfgWord hact trivial).2.1
    · exact hdom

end MachineRules

private theorem reflTransGen_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {R : Domino α → Prop} {u v : List α} :
    ReflTransGen (Rewrites (fun d' => ∃ d, R d ∧ d' = ⟨d.top.map f, d.bottom.map f⟩))
      (u.map f) (v.map f) ↔ ReflTransGen (Rewrites R) u v := by
  constructor
  · intro h
    suffices ∀ w', ReflTransGen
        (Rewrites (fun d' => ∃ d, R d ∧ d' = ⟨d.top.map f, d.bottom.map f⟩)) (u.map f) w' →
        ∃ w, w' = w.map f ∧ ReflTransGen (Rewrites R) u w by
      rcases this (v.map f) h with ⟨w, hw, hrt⟩
      have heq : v = w := List.map_injective_iff.mpr hf hw
      exact heq ▸ hrt
    intro w' hw'
    induction hw' with
    | refl => exact ⟨u, rfl, ReflTransGen.refl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w, rfl, hrt⟩
      rcases hstep with ⟨p', d', s', ⟨d, hd, rfl⟩, hwu, rfl⟩
      have hlen : p'.length + d.top.length ≤ w.length := by
        have := congrArg List.length hwu
        simp only [List.length_map, List.length_append] at this
        omega
      let p := w.take p'.length
      let mid := (w.drop p'.length).take d.top.length
      let s := w.drop (p'.length + d.top.length)
      have hwsplit : w = p ++ mid ++ s := by
        simp only [p, mid, s]
        rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have hmap : p.map f ++ (mid.map f ++ s.map f) = p' ++ (d.top.map f ++ s') := by
        rw [← List.append_assoc, ← List.map_append, ← List.map_append, ← hwsplit, hwu,
          List.append_assoc]
      have hlenp : (p.map f).length = p'.length := by
        simp only [List.length_map, p, List.length_take]
        omega
      have hsplit1 := List.append_inj hmap hlenp
      have hp_eq : p.map f = p' := hsplit1.1
      have hrest : mid.map f ++ s.map f = d.top.map f ++ s' := hsplit1.2
      have hlenm : (mid.map f).length = (d.top.map f).length := by
        simp only [List.length_map, mid, List.length_take, List.length_drop]
        omega
      have hsplit2 := List.append_inj hrest hlenm
      have hmid_eq : mid.map f = d.top.map f := hsplit2.1
      have hs_eq : s.map f = s' := hsplit2.2
      have hmid : mid = d.top := List.map_injective_iff.mpr hf hmid_eq
      refine ⟨p ++ d.bottom ++ s, ?_, hrt.tail ⟨p, d, s, hd, ?_, rfl⟩⟩
      · simp only [List.map_append, hp_eq, hs_eq]
      · rw [← hmid, ← hwsplit]
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨p, d, s, hd, rfl, rfl⟩
      exact ih.tail ⟨p.map f, ⟨d.top.map f, d.bottom.map f⟩, s.map f,
        ⟨d, hd, rfl⟩, by simp, by simp⟩

end TM0Sim

/-- The decision problem for axiom entailment in `ELX_F1` under second-order semantics:
finite `ELX_F1` ontology `K` and ground `EL` axiom `α` such that `K ⊨² α`. -/
def ELXF1Entailment (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) : Prop :=
  (∀ β ∈ p.1, β.IsELXF1) ∧ p.2.IsGround ∧ SOEntails.{0, 0, 0, 0} {β | β ∈ p.1} p.2

/-- The decision problem for axiom entailment in `ELX_F1` under `EL`-schema semantics. -/
def ELXF1SchemaEntailment (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) : Prop :=
  (∀ β ∈ p.1, β.IsELXF1) ∧ p.2.IsGround ∧ ELSchemaEntails.{0, 0, 0, 0} {β | β ∈ p.1} p.2

/-- The decision problem for ground `EL` axiom entailment from a finite set of role-value-maps
(Baader 2003, cited in the proof of Theorem 4 of `arXiv:2308.08252`). -/
def ELRVMEntailment (p : List (List ℕ × List ℕ) × ELXAxiom ℕ ℕ ℕ) : Prop :=
  (∀ r ∈ p.1, r.1 ≠ [] ∧ r.2 ≠ []) ∧ p.2.IsGround ∧
    ∀ I : Interp.{0, 0, 0} ℕ ℕ,
      (∀ r ∈ p.1, relComp I r.1 ⊆ relComp I r.2) → ModelsGround I p.2

private abbrev UΓ := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
private noncomputable abbrev UΛ := (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))
private noncomputable abbrev ULetter := OfTM0.Letter UΓ UΛ

private noncomputable def universalRules : List (Domino ℕ) :=
  ((OfTM0.finite_rule TM0.Universal.M₀').subset
    (t := {d : Domino ULetter | NonEmptyRule TM0.Universal.M₀' d})
    fun _ hd => hd.1).toFinset.toList.map
    fun d => ⟨d.top.map Encodable.encode, d.bottom.map Encodable.encode⟩

private theorem mem_universalRules_iff (d' : Domino ℕ) :
    d' ∈ universalRules ↔
      ∃ d : Domino ULetter, NonEmptyRule TM0.Universal.M₀' d ∧
        d' = ⟨d.top.map Encodable.encode, d.bottom.map Encodable.encode⟩ := by
  simp only [universalRules, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private theorem universalRules_ne_nil :
    ∀ d ∈ universalRules, d.top ≠ [] ∧ d.bottom ≠ [] := by
  intro d' hd'
  rcases (mem_universalRules_iff d').mp hd' with ⟨d, hd, rfl⟩
  exact ⟨by simp [rule_top_ne_nil hd.1], by simp [hd.2]⟩

/-- Fixed finite `ELX_F1` ontology simulating the universal `TM0` machine `M₀'`. -/
noncomputable def universalELXF1Ontology : List (ELXAxiom ℕ ℕ ℕ) :=
  rulesToELXF1 universalRules

/-- Primitive recursive query axiom encoding the halting of partial recursive code `c` on `0`. -/
noncomputable def universalELQuery (c : Nat.Partrec.Code) : ELXAxiom ℕ ℕ ℕ :=
  let l := TM0.Universal.input (Encodable.encode c)
  let initW := (cfgWord (Letter.cell (default : UΛ) l.headI) [] l.tail).map Encodable.encode
  let haltW := ([Letter.lb, Letter.halt, Letter.rb] : List ULetter).map Encodable.encode
  ⟨ELXConcept.existsChain initW (.atom 0), ELXConcept.existsChain haltW (.atom 0)⟩

private theorem isGround_existsChain {NC NR NX : Type*} :
    ∀ (rs : List NR) {C : ELXConcept NC NR NX},
      C.IsGround → (ELXConcept.existsChain rs C).IsGround
  | [], _, hC => hC
  | r :: rs, _, hC =>
    (ELXConcept.isGround_existsR_iff r _).mpr (isGround_existsChain rs hC)

private theorem isGround_universalELQuery (c : Nat.Partrec.Code) :
    (universalELQuery c).IsGround := by
  rw [ELXAxiom.isGround_iff]
  exact ⟨isGround_existsChain _ (ELXConcept.isGround_atom 0),
    isGround_existsChain _ (ELXConcept.isGround_atom 0)⟩

private theorem primrec_universalELQuery : Primrec universalELQuery := by
  have hsym : Primrec (fun a : UΓ => Encodable.encode (Letter.sym a : ULetter)) :=
    Primrec.dom_finite _
  have hcell : Primrec (fun a : UΓ =>
      Encodable.encode (Letter.cell (default : UΛ) a : ULetter)) :=
    Primrec.dom_finite _
  have hinit : Primrec (fun l : List UΓ =>
      (cfgWord (Letter.cell (default : UΛ) l.headI) [] l.tail).map Encodable.encode) := by
    have heq : (fun l : List UΓ =>
        (cfgWord (Letter.cell (default : UΛ) l.headI) [] l.tail).map Encodable.encode) =
        fun l => Encodable.encode (Letter.lb : ULetter) ::
          Encodable.encode (Letter.cell (default : UΛ) l.headI : ULetter) ::
          (l.tail.map (fun a => Encodable.encode (Letter.sym a : ULetter)) ++
            [Encodable.encode (Letter.rb : ULetter)]) := by
      funext l
      simp only [cfgWord, List.reverse_nil, List.map_nil, List.nil_append, List.map_cons,
        List.map_append, List.map_map]
      rfl
    rw [heq]
    exact Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp (hcell.comp Primrec.list_headI)
        (Primrec.list_append.comp
          (Primrec.list_map Primrec.list_tail (hsym.comp Primrec.snd).to₂)
          (Primrec.const _)))
  have hlhs : Primrec (fun c : Nat.Partrec.Code => (universalELQuery c).lhs) :=
    (primrec_existsChain_atom 0).comp
      (hinit.comp (TM0.Universal.primrec_input.comp Primrec.encode))
  exact primrec₂_elxAxiom_mk.comp hlhs (Primrec.const _)

/-- Halting of `c` on `0` is equivalent to second-order entailment of `universalELQuery c`
from the fixed `ELX_F1` ontology `universalELXF1Ontology`. -/
theorem eval_dom_iff_soEntails_universal (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔
      SOEntails.{0, 0, 0, 0} {β | β ∈ universalELXF1Ontology} (universalELQuery c) := by
  let l := TM0.Universal.input (Encodable.encode c)
  have hdom : (c.eval 0).Dom ↔ (TM0.eval TM0.Universal.M₀' l).Dom := by
    rw [TM0.Universal.eval_dom_iff, Denumerable.ofNat_encode]
  rw [hdom, eval_dom_iff_nonEmptyRule_reaches]
  have hmap := reflTransGen_map_iff (f := (Encodable.encode : ULetter → ℕ))
    Encodable.encode_injective (R := NonEmptyRule TM0.Universal.M₀')
    (u := cfgWord (Letter.cell default l.headI) [] l.tail)
    (v := [Letter.lb, Letter.halt, Letter.rb])
  have hR_eq : (fun d' : Domino ℕ => ∃ d : Domino ULetter,
      NonEmptyRule TM0.Universal.M₀' d ∧
        d' = ⟨d.top.map Encodable.encode, d.bottom.map Encodable.encode⟩) =
      (· ∈ universalRules) := by
    funext d'
    exact propext (mem_universalRules_iff d').symm
  rw [hR_eq] at hmap
  rw [← hmap]
  exact (soEntails_rulesToELXF1_iff_reflTransGen universalRules_ne_nil
    (by simp [cfgWord]) (by simp)).symm

/-- **Baader (2003), proved unconditionally under standard Lean axioms**:
Axiom entailment in `EL` extended with role-value-maps is undecidable. -/
theorem not_computablePred_elRVMEntailment : ¬ ComputablePred ELRVMEntailment := by
  intro hcomp
  let f : Nat.Partrec.Code → List (List ℕ × List ℕ) × ELXAxiom ℕ ℕ ℕ :=
    fun c => (universalRules.map fun d => (d.top, d.bottom), universalELQuery c)
  have hf : Primrec f := Primrec.pair (Primrec.const _) primrec_universalELQuery
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ ELRVMEntailment := by
    refine ⟨f, hf.to_comp, fun c => ?_⟩
    dsimp only
    rw [eval_dom_iff_soEntails_universal c]
    have hne : ∀ r ∈ universalRules.map (fun d => (d.top, d.bottom)), r.1 ≠ [] ∧ r.2 ≠ [] := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨d, hd, rfl⟩
      exact universalRules_ne_nil d hd
    have hq : (universalELQuery c).IsGround := isGround_universalELQuery c
    constructor
    · intro hent
      refine ⟨hne, hq, fun I hI => ?_⟩
      have hIK : ModelsSOOntology I {β | β ∈ universalELXF1Ontology} := by
        rw [modelsSOOntology_iff]
        intro β hβ
        simp only [Set.mem_ofPred_eq, universalELXF1Ontology, rulesToELXF1, List.mem_map] at hβ
        rcases hβ with ⟨d, hd, rfl⟩
        exact (modelsSO_existsChain_iff_relComp_subset I d.top d.bottom 0).mpr
          (hI (d.top, d.bottom) (List.mem_map.mpr ⟨d, hd, rfl⟩))
      exact (modelsSO_iff_modelsGround hq).mp (soEntails_iff.mp hent I hIK)
    · rintro ⟨-, -, hent⟩
      rw [soEntails_iff]
      intro I hI
      rw [modelsSO_iff_modelsGround hq]
      apply hent I
      intro r hr
      rcases List.mem_map.mp hr with ⟨d, hd, rfl⟩
      have hmem : (⟨ELXConcept.existsChain d.top (.var 0),
          ELXConcept.existsChain d.bottom (.var 0)⟩ : ELXAxiom ℕ ℕ ℕ) ∈
          {β | β ∈ universalELXF1Ontology} :=
        List.mem_map.mpr ⟨d, hd, rfl⟩
      exact (modelsSO_existsChain_iff_relComp_subset I d.top d.bottom 0).mp
        (modelsSOOntology_iff.mp hI _ hmem)
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred hcomp)

/-- **Theorem 4 (Strong Promise Form, `main.tex:928-935`)**:
No computable predicate agrees with second-order axiom entailment `K ⊨² α` on valid
`(ELX_F1 ontology, ground EL axiom)` pairs. -/
theorem not_computablePred_of_agrees_elxF1Entailment
    {P : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ → Prop}
    (hP : ∀ K α, (∀ β ∈ K, β.IsELXF1) → α.IsGround →
      (P (K, α) ↔ SOEntails.{0, 0, 0, 0} {β | β ∈ K} α)) :
    ¬ ComputablePred P := by
  intro hcomp
  let f : Nat.Partrec.Code → List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ :=
    fun c => (universalELXF1Ontology, universalELQuery c)
  have hf : Primrec f := Primrec.pair (Primrec.const _) primrec_universalELQuery
  have hK : ∀ β ∈ universalELXF1Ontology, β.IsELXF1 :=
    fun _ hβ => isELXF1_of_mem_rulesToELXF1 universalRules_ne_nil hβ
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ P :=
    ⟨f, hf.to_comp, fun c =>
      (eval_dom_iff_soEntails_universal c).trans
        (hP universalELXF1Ontology (universalELQuery c) hK (isGround_universalELQuery c)).symm⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred hcomp)

/-- **Theorem 4 (`main.tex:928-935`)**: Axiom entailment in `ELX_F1` under second-order semantics
is undecidable. -/
theorem not_computablePred_elxF1Entailment : ¬ ComputablePred ELXF1Entailment :=
  not_computablePred_of_agrees_elxF1Entailment fun _ _ hK hα =>
    ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hK, hα, h⟩⟩

/-- **Theorem 4 (Schema-Semantics Corollary)**: Axiom entailment in `ELX_F1` under `EL`-schema
semantics is also undecidable (combining Theorem 3 and Theorem 4). -/
theorem not_computablePred_elxF1SchemaEntailment : ¬ ComputablePred ELXF1SchemaEntailment := by
  apply not_computablePred_of_agrees_elxF1Entailment
  intro K α hK hα
  have hKont : ELXOntology.IsELXF1 {β | β ∈ K} :=
    ELXOntology.isELXF1_iff.mpr fun β hβ => hK β hβ
  exact ⟨fun ⟨_, _, h⟩ => (soEntails_iff_elSchemaEntails.{0, 0, 0, 0} hKont hα).mpr h,
    fun h => ⟨hK, hα, (soEntails_iff_elSchemaEntails.{0, 0, 0, 0} hKont hα).mp h⟩⟩

end Theorem4Undecidability

/-! ### Example 6 (`main.tex:940-948`): Infinite Expansion Base in `ELX_F1` -/

section Example6

/-- **Example 6 (`main.tex:940-948`)**: For the `ELX_F1` ontology `K = {X ⊑ ∃r.∃r.X}` and
ground axiom `α = A ⊑ B`, every nested existential `∃rⁿ.A` belongs to `H^n ⊆ H^∞`, so the
expansion base `H^∞` is infinite. -/
theorem example6_infinite_expansionBase {NC NR NX : Type u} (A B : NC) (r : NR) (X : NX) :
    let K : ELXOntology NC NR NX := {⟨.var X, .existsR r (.existsR r (.var X))⟩}
    let α : ELXAxiom NC NR NX := ⟨.atom A, .atom B⟩
    ELXOntology.IsELXF1 K ∧
      (∀ n : ℕ, ELXConcept.existsChain (List.replicate n r) (.atom A) ∈
        expansionBaseIter K α n) ∧
      (expansionBase K α).Infinite := by
  intro K α
  have hK : ELXOntology.IsELXF1 K := by
    rw [ELXOntology.isELXF1_iff]
    intro β hβ
    rw [Set.mem_singleton_iff] at hβ
    subst hβ
    refine ELXAxiom.isELXF1_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [ELXAxiom.isRangeRestricted_iff]
      simp
    · simp
    · exact .existsSafe (.existsVar r X)
  have hmem : ∀ n : ℕ, ELXConcept.existsChain (List.replicate n r) (.atom A) ∈
      expansionBaseIter K α n := by
    intro n
    induction n with
    | zero =>
      rw [expansionBaseIter_zero, mem_expansionBaseZero_iff]
      exact Or.inl rfl
    | succ n ih =>
      rw [expansionBaseIter_succ, mem_expansionBaseStep_iff]
      refine Or.inr ⟨.existsR r (.var X), r, ?_, ?_⟩
      · rw [ELXOntology.mem_subPos_iff]
        exact ⟨⟨.var X, .existsR r (.existsR r (.var X))⟩, Set.mem_singleton _,
          by simp [ELXAxiom.subPos_mk]⟩
      · refine ELXConcept.mem_instances.mpr ⟨fun _ =>
          ELXConcept.existsChain (List.replicate n r) (.atom A), ?_, ?_⟩
        · intro _ _
          exact ih
        · simp [List.replicate_succ]
  have hinj : Function.Injective (fun n : ℕ =>
      (ELXConcept.existsChain (List.replicate n r) (.atom A) : ELXConcept NC NR NX)) := by
    intro m n h
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => simp [List.replicate_succ] at h
    | succ m ih =>
      cases n with
      | zero => simp [List.replicate_succ] at h
      | succ n =>
        simp only [List.replicate_succ, ELXConcept.existsChain_cons,
          ELXConcept.existsR.injEq] at h
        exact congrArg Nat.succ (ih h.2)
  have hinf : (expansionBase K α).Infinite :=
    (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨n, rfl⟩
      exact mem_expansionBase_iff.mpr ⟨n, hmem n⟩)
  exact ⟨hK, hmem, hinf⟩

end Example6

end Papers.arxiv_2308_08252
