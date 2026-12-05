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

public import Papers.arxiv_2308_08252.PolynomialTime
public import Papers.arxiv_2308_08252.Undecidability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Expressive Power of `ELX_F2`, Non-Ground Query Generalizations, and Non-Vacuity Witnesses

Formalizes Section 5 ("Conclusions and Outlook", `main.tex:1017-1056`) of `arXiv:2308.08252`:

* Expressivity of `ELX_F2`:
  - Role chain axioms `r₁ ∘ ⋯ ∘ rₙ ⊑ s` as `∃r₁.⋯.∃rₙ.X ⊑ ∃s.X` (`main.tex:1018-1026`).
  - Self-restrictions `C ⊑ ∃r.Self` as `C ⊓ X ⊑ ∃r.X` (`main.tex:1026-1033`).
  - Local role-value-map concepts `C ⊑ (r ⊆ s)` as `C ⊓ ∃r.X ⊑ ∃s.X` (`main.tex:1034-1040`).
  - Generalized chain axioms (`ax:generalized`, `main.tex:1043-1046`):
    `C₀ ⊓ ∃r₁.(C₁ ⊓ ⋯ ⊓ ∃rₙ.(Cₙ ⊓ X)⋯) ⊑ ∃s.X`.
* Generalization of Theorem 3 (`thm:SemanticsCoincide`) and Theorem 5 (`thm:polynomial`) to
  arbitrary (possibly non-ground) `ELX` query axioms `α` by replacing variables in `α` with fresh
  atomic concept names (`main.tex:1052-1056`).
* Joint non-vacuity witnesses for Theorems 4 and 5 and Lemma 7 on nontrivial domain objects.

## Main results

* `Papers.arxiv_2308_08252.modelsSO_roleChain_iff`, `isELXF2_roleChain`: role chain axioms.
* `Papers.arxiv_2308_08252.modelsSO_selfRestriction_iff`, `isELXF2_selfRestriction`:
  self-restrictions.
* `Papers.arxiv_2308_08252.modelsSO_localRoleValueMap_iff`, `isELXF2_localRoleValueMap`:
  local role-value-map concepts.
* `Papers.arxiv_2308_08252.modelsSO_generalizedChain_iff`, `isELXF2_generalizedChain`:
  generalized chain axioms (equation `ax:generalized`).
* `Papers.arxiv_2308_08252.soEntails_iff_soEntails_freshAtoms`,
  `elSchemaEntails_iff_elSchemaEntails_freshAtoms`,
  `soEntails_iff_elSchemaEntails_general`,
  `elxF2GeneralEntailment_mem_P`: generalization of Theorems 3 and 5 to arbitrary `ELX` queries.
* `Papers.arxiv_2308_08252.elxF2_nonvacuity_witness`: concrete non-vacuity witness for
  `ELX_F2` entailment, non-entailment, and strict inclusion `ELX_F2 ⊊ ELX_F1`.
-/

public section

namespace Papers.arxiv_2308_08252

open Turing.MultiTapeTM

universe u v w d

/-! ### Expressive Power of `ELX_F2` (`main.tex:1017-1050`) -/

section ExpressivePower

variable {NC : Type u} {NR : Type v} {NX : Type w}

private theorem elxF2_subPos_existsVar (C : ELXConcept NC NR NX) (s : NR) (X : NX) :
    ∀ r' D, ELXConcept.existsR r' D ∈ (ELXAxiom.mk C (.existsR s (.var X))).subPos →
      (∃ Y, D = .var Y) ∨ D.IsGround := by
  intro r' D hsub
  rw [ELXAxiom.subPos_mk] at hsub
  simp only [ELXConcept.subconcepts_existsR, ELXConcept.subconcepts_var, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hsub
  rcases hsub with hEq | hEq
  · cases hEq
    exact Or.inl ⟨X, rfl⟩
  · cases hEq

/-- Every role chain axiom `∃r₁.⋯.∃rₙ.X ⊑ ∃s.X` belongs to `ELX_F2`. -/
theorem isELXF2_roleChain (rs : List NR) (s : NR) (X : NX) :
    (⟨ELXConcept.existsChain rs (.var X), .existsR s (.var X)⟩ : ELXAxiom NC NR NX).IsELXF2 := by
  rw [ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff]
  refine ⟨⟨?_, ?_, .existsVar s X⟩, elxF2_subPos_existsVar _ s X⟩
  · rw [ELXAxiom.isRangeRestricted_iff]
    intro Y hY
    simp only [ELXConcept.vars_existsR, ELXConcept.vars_var, Set.mem_singleton_iff] at hY
    subst hY
    simp
  · simp

/-- Role chain expressivity (`main.tex:1018-1026`): for any role chain `r₁ ∘ ⋯ ∘ rₙ`,
`I ⊨² ∃r₁.⋯.∃rₙ.X ⊑ ∃s.X` if and only if `r₁^I ∘ ⋯ ∘ rₙ^I ⊆ s^I`. -/
theorem modelsSO_roleChain_iff (I : Interp.{u, v, d} NC NR) (rs : List NR) (s : NR) (X : NX) :
    ModelsSO I (⟨ELXConcept.existsChain rs (.var X), .existsR s (.var X)⟩ : ELXAxiom NC NR NX) ↔
      relComp I rs ⊆ I.role s := by
  have h := modelsSO_existsChain_iff_relComp_subset (NC := NC) I rs [s] X
  have hsing : relComp I [s] = I.role s := by
    ext ⟨x, y⟩
    exact mem_relComp_singleton
  simpa only [ELXConcept.existsChain_cons, ELXConcept.existsChain_nil, hsing] using h

/-- Every self-restriction encoding `C ⊓ X ⊑ ∃r.X` (for ground `C`) belongs to `ELX_F2`. -/
theorem isELXF2_selfRestriction {C : ELXConcept NC NR NX} (hC : C.IsGround) (r : NR) (X : NX) :
    (⟨.and C (.var X), .existsR r (.var X)⟩ : ELXAxiom NC NR NX).IsELXF2 := by
  rw [ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff]
  refine ⟨⟨?_, ?_, .existsVar r X⟩, elxF2_subPos_existsVar _ r X⟩
  · rw [ELXAxiom.isRangeRestricted_iff]
    intro Y hY
    simp only [ELXConcept.vars_existsR, ELXConcept.vars_var, Set.mem_singleton_iff] at hY
    subst hY
    simp
  · rw [ELXConcept.isLinear_and_iff]
    refine ⟨ELXConcept.isLinear_of_isGround hC, ELXConcept.isLinear_var X, ?_⟩
    rw [Set.disjoint_left]
    intro Y hY
    exact False.elim ((ELXConcept.isGround_iff_forall_not_mem_vars C).mp hC Y hY)

/-- Self-restriction expressivity (`main.tex:1026-1033`): for any ground concept `C`,
`I ⊨² C ⊓ X ⊑ ∃r.X` if and only if `∀ x ∈ C^I, (x, x) ∈ r^I` (`I ⊨ C ⊑ ∃r.Self`). -/
theorem modelsSO_selfRestriction_iff (I : Interp.{u, v, d} NC NR)
    {C : ELXConcept NC NR NX} (hC : C.IsGround) (r : NR) (X : NX) :
    ModelsSO I (⟨.and C (.var X), .existsR r (.var X)⟩ : ELXAxiom NC NR NX) ↔
      ∀ x ∈ C.evalGround I, (x, x) ∈ I.role r := by
  rw [modelsSO_iff]
  constructor
  · intro h x hx
    have hη := modelsAt_iff.mp (h (fun _ => {x}))
    have hlhs : x ∈ (ELXConcept.and C (.var X)).eval I (fun _ => {x}) := by
      rw [ELXConcept.eval_and, ELXConcept.eval_eq_evalGround hC, ELXConcept.eval_var]
      exact ⟨hx, Set.mem_singleton x⟩
    have hrhs := hη hlhs
    rw [ELXConcept.eval_existsR] at hrhs
    rcases hrhs with ⟨y, hy, hxy⟩
    simp only [ELXConcept.eval_var, Set.mem_singleton_iff] at hy
    exact hy ▸ hxy
  · intro h η
    rw [modelsAt_iff]
    intro x hx
    rw [ELXConcept.eval_and, ELXConcept.eval_eq_evalGround hC, ELXConcept.eval_var] at hx
    rw [ELXConcept.eval_existsR, ELXConcept.eval_var]
    exact ⟨x, hx.2, h x hx.1⟩

/-- Every local role-value-map encoding `C ⊓ ∃r.X ⊑ ∃s.X` (for ground `C`) belongs to `ELX_F2`. -/
theorem isELXF2_localRoleValueMap {C : ELXConcept NC NR NX} (hC : C.IsGround) (r s : NR) (X : NX) :
    (⟨.and C (.existsR r (.var X)), .existsR s (.var X)⟩ : ELXAxiom NC NR NX).IsELXF2 := by
  rw [ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff]
  refine ⟨⟨?_, ?_, .existsVar s X⟩, elxF2_subPos_existsVar _ s X⟩
  · rw [ELXAxiom.isRangeRestricted_iff]
    intro Y hY
    simp only [ELXConcept.vars_existsR, ELXConcept.vars_var, Set.mem_singleton_iff] at hY
    subst hY
    simp
  · rw [ELXConcept.isLinear_and_iff]
    refine ⟨ELXConcept.isLinear_of_isGround hC, by simp, ?_⟩
    rw [Set.disjoint_left]
    intro Y hY
    exact False.elim ((ELXConcept.isGround_iff_forall_not_mem_vars C).mp hC Y hY)

/-- Local role-value-map expressivity (`main.tex:1034-1040`): for any ground concept `C`,
`I ⊨² C ⊓ ∃r.X ⊑ ∃s.X` if and only if `∀ x ∈ C^I, ∀ y, (x, y) ∈ r^I → (x, y) ∈ s^I`
(`I ⊨ C ⊑ (r ⊆ s)`). -/
theorem modelsSO_localRoleValueMap_iff (I : Interp.{u, v, d} NC NR)
    {C : ELXConcept NC NR NX} (hC : C.IsGround) (r s : NR) (X : NX) :
    ModelsSO I (⟨.and C (.existsR r (.var X)), .existsR s (.var X)⟩ : ELXAxiom NC NR NX) ↔
      ∀ x ∈ C.evalGround I, ∀ y, (x, y) ∈ I.role r → (x, y) ∈ I.role s := by
  rw [modelsSO_iff]
  constructor
  · intro h x hx y hxy
    have hη := modelsAt_iff.mp (h (fun _ => {y}))
    have hlhs : x ∈ (ELXConcept.and C (.existsR r (.var X))).eval I (fun _ => {y}) := by
      rw [ELXConcept.eval_and, ELXConcept.eval_eq_evalGround hC, ELXConcept.eval_existsR,
        ELXConcept.eval_var]
      exact ⟨hx, ⟨y, Set.mem_singleton y, hxy⟩⟩
    have hrhs := hη hlhs
    rw [ELXConcept.eval_existsR] at hrhs
    rcases hrhs with ⟨z, hz, hxz⟩
    simp only [ELXConcept.eval_var, Set.mem_singleton_iff] at hz
    exact hz ▸ hxz
  · intro h η
    rw [modelsAt_iff]
    intro x hx
    rw [ELXConcept.eval_and, ELXConcept.eval_eq_evalGround hC, ELXConcept.eval_existsR] at hx
    rcases hx with ⟨hxC, y, hy, hxy⟩
    rw [ELXConcept.eval_existsR]
    exact ⟨y, hy, h x hxC y hxy⟩

/-- Left-hand side concept `C₀ ⊓ ∃r₁.(C₁ ⊓ ⋯ ⊓ ∃rₙ.(Cₙ ⊓ X)⋯)` of equation (`ax:generalized`)
(`main.tex:1043-1046`). -/
@[expose] def generalizedChainLHS (C₀ : ELXConcept NC NR NX) :
    List (NR × ELXConcept NC NR NX) → NX → ELXConcept NC NR NX
  | [], X => .and C₀ (.var X)
  | (r, C₁) :: rest, X => .and C₀ (.existsR r (generalizedChainLHS C₁ rest X))

/-- Semantic path relation corresponding to equation (`ax:generalized`): there is a chain
`x = x₀ -r₁-> x₁ -r₂-> ⋯ -rₙ-> xₙ = y` with `xᵢ ∈ Cᵢ^I` for all `0 ≤ i ≤ n`. -/
def GeneralizedChainReach (I : Interp.{u, v, d} NC NR) (C₀ : ELXConcept NC NR NX) :
    List (NR × ELXConcept NC NR NX) → I.Dom → I.Dom → Prop
  | [], x, y => x ∈ C₀.evalGround I ∧ x = y
  | (r, C₁) :: rest, x, y =>
    x ∈ C₀.evalGround I ∧ ∃ z, (x, z) ∈ I.role r ∧ GeneralizedChainReach I C₁ rest z y

private theorem vars_generalizedChainLHS {C₀ : ELXConcept NC NR NX} (hC₀ : C₀.IsGround)
    {steps : List (NR × ELXConcept NC NR NX)} (hsteps : ∀ p ∈ steps, p.2.IsGround) (X : NX) :
    (generalizedChainLHS C₀ steps X).vars = {X} := by
  induction steps generalizing C₀ with
  | nil =>
    simp only [generalizedChainLHS, ELXConcept.vars_and, ELXConcept.vars_var]
    ext Y
    simp only [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro (hY | rfl)
      · exact False.elim ((ELXConcept.isGround_iff_forall_not_mem_vars C₀).mp hC₀ Y hY)
      · rfl
    · intro hEq
      exact Or.inr hEq
  | cons p rest ih =>
    rcases p with ⟨r, C₁⟩
    simp only [generalizedChainLHS, ELXConcept.vars_and, ELXConcept.vars_existsR]
    rw [ih (hsteps (r, C₁) List.mem_cons_self)
      (fun q hq => hsteps q (List.mem_cons_of_mem _ hq))]
    ext Y
    simp only [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro (hY | rfl)
      · exact False.elim ((ELXConcept.isGround_iff_forall_not_mem_vars C₀).mp hC₀ Y hY)
      · rfl
    · intro hEq
      exact Or.inr hEq

private theorem isLinear_generalizedChainLHS {C₀ : ELXConcept NC NR NX} (hC₀ : C₀.IsGround)
    {steps : List (NR × ELXConcept NC NR NX)} (hsteps : ∀ p ∈ steps, p.2.IsGround) (X : NX) :
    (generalizedChainLHS C₀ steps X).IsLinear := by
  induction steps generalizing C₀ with
  | nil =>
    rw [generalizedChainLHS, ELXConcept.isLinear_and_iff]
    refine ⟨ELXConcept.isLinear_of_isGround hC₀, ELXConcept.isLinear_var X, ?_⟩
    rw [Set.disjoint_left]
    intro Y hY
    exact False.elim ((ELXConcept.isGround_iff_forall_not_mem_vars C₀).mp hC₀ Y hY)
  | cons p rest ih =>
    rcases p with ⟨r, C₁⟩
    rw [generalizedChainLHS, ELXConcept.isLinear_and_iff, ELXConcept.isLinear_existsR_iff]
    refine ⟨ELXConcept.isLinear_of_isGround hC₀,
      ih (hsteps (r, C₁) List.mem_cons_self) (fun q hq => hsteps q (List.mem_cons_of_mem _ hq)),
      ?_⟩
    rw [Set.disjoint_left]
    intro Y hY
    exact False.elim ((ELXConcept.isGround_iff_forall_not_mem_vars C₀).mp hC₀ Y hY)

/-- Every generalized chain axiom (`ax:generalized`, `main.tex:1043-1046`) belongs to `ELX_F2`. -/
theorem isELXF2_generalizedChain {C₀ : ELXConcept NC NR NX} (hC₀ : C₀.IsGround)
    {steps : List (NR × ELXConcept NC NR NX)} (hsteps : ∀ p ∈ steps, p.2.IsGround)
    (s : NR) (X : NX) :
    (⟨generalizedChainLHS C₀ steps X, .existsR s (.var X)⟩ : ELXAxiom NC NR NX).IsELXF2 := by
  rw [ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff]
  refine ⟨⟨?_, isLinear_generalizedChainLHS hC₀ hsteps X, .existsVar s X⟩,
    elxF2_subPos_existsVar _ s X⟩
  rw [ELXAxiom.isRangeRestricted_iff, vars_generalizedChainLHS hC₀ hsteps X]
  simp

private theorem mem_eval_generalizedChainLHS_iff (I : Interp.{u, v, d} NC NR)
    (η : Valuation I NX) {C₀ : ELXConcept NC NR NX} (hC₀ : C₀.IsGround)
    {steps : List (NR × ELXConcept NC NR NX)} (hsteps : ∀ p ∈ steps, p.2.IsGround)
    (X : NX) (x : I.Dom) :
    x ∈ (generalizedChainLHS C₀ steps X).eval I η ↔
      ∃ y ∈ η X, GeneralizedChainReach I C₀ steps x y := by
  induction steps generalizing C₀ x with
  | nil =>
    simp only [generalizedChainLHS, ELXConcept.eval_and, ELXConcept.eval_eq_evalGround hC₀,
      ELXConcept.eval_var, Set.mem_inter_iff, GeneralizedChainReach]
    constructor
    · rintro ⟨hxC, hxX⟩
      exact ⟨x, hxX, hxC, rfl⟩
    · rintro ⟨y, hyX, hxC, rfl⟩
      exact ⟨hxC, hyX⟩
  | cons p rest ih =>
    rcases p with ⟨r, C₁⟩
    simp only [generalizedChainLHS, ELXConcept.eval_and, ELXConcept.eval_eq_evalGround hC₀,
      ELXConcept.eval_existsR, Set.mem_inter_iff, Set.mem_ofPred_eq, GeneralizedChainReach]
    have hih := fun z => ih (hsteps (r, C₁) List.mem_cons_self)
      (fun q hq => hsteps q (List.mem_cons_of_mem _ hq)) z
    constructor
    · rintro ⟨hxC, z, hz, hxz⟩
      rcases (hih z).mp hz with ⟨y, hy, hreach⟩
      exact ⟨y, hy, hxC, z, hxz, hreach⟩
    · rintro ⟨y, hy, hxC, z, hxz, hreach⟩
      exact ⟨hxC, z, (hih z).mpr ⟨y, hy, hreach⟩, hxz⟩

/-- Generalized chain expressivity (equation `ax:generalized`, `main.tex:1043-1046`):
`I ⊨² C₀ ⊓ ∃r₁.(C₁ ⊓ ⋯ ⊓ ∃rₙ.(Cₙ ⊓ X)⋯) ⊑ ∃s.X` if and only if every `C₀–r₁–C₁–⋯–rₙ–Cₙ` chain
from `x` to `y` implies `(x, y) ∈ s^I`. -/
theorem modelsSO_generalizedChain_iff (I : Interp.{u, v, d} NC NR)
    {C₀ : ELXConcept NC NR NX} (hC₀ : C₀.IsGround)
    {steps : List (NR × ELXConcept NC NR NX)} (hsteps : ∀ p ∈ steps, p.2.IsGround)
    (s : NR) (X : NX) :
    ModelsSO I (⟨generalizedChainLHS C₀ steps X, .existsR s (.var X)⟩ : ELXAxiom NC NR NX) ↔
      ∀ x y, GeneralizedChainReach I C₀ steps x y → (x, y) ∈ I.role s := by
  rw [modelsSO_iff]
  constructor
  · intro h x y hreach
    have hη := modelsAt_iff.mp (h (fun _ => {y}))
    have hlhs : x ∈ (generalizedChainLHS C₀ steps X).eval I (fun _ => {y}) :=
      (mem_eval_generalizedChainLHS_iff I (fun _ => {y}) hC₀ hsteps X x).mpr
        ⟨y, Set.mem_singleton y, hreach⟩
    have hrhs := hη hlhs
    rw [ELXConcept.eval_existsR] at hrhs
    rcases hrhs with ⟨z, hz, hxz⟩
    simp only [ELXConcept.eval_var, Set.mem_singleton_iff] at hz
    exact hz ▸ hxz
  · intro h η
    rw [modelsAt_iff]
    intro x hx
    rcases (mem_eval_generalizedChainLHS_iff I η hC₀ hsteps X x).mp hx with ⟨y, hy, hreach⟩
    rw [ELXConcept.eval_existsR, ELXConcept.eval_var]
    exact ⟨y, hy, h x y hreach⟩

end ExpressivePower

/-! ### Generalization of Theorems 3 and 5 to Non-Ground `ELX` Queries (`main.tex:1052-1056`) -/

section NonGroundQueries

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Set of atomic concept names occurring in an `ELX` concept. -/
def ELXConcept.atoms : ELXConcept NC NR NX → Set NC
  | .top => ∅
  | .atom A => {A}
  | .var _ => ∅
  | .and C D => C.atoms ∪ D.atoms
  | .existsR _ C => C.atoms

/-- Set of atomic concept names occurring in an `ELX` axiom. -/
def ELXAxiom.atoms (α : ELXAxiom NC NR NX) : Set NC :=
  α.lhs.atoms ∪ α.rhs.atoms

/-- Set of atomic concept names occurring in an `ELX` ontology. -/
def ELXOntology.atoms (K : ELXOntology NC NR NX) : Set NC :=
  ⋃ β ∈ K, β.atoms

private theorem evalGround_subst_eq (I : Interp.{u, v, d} NC NR)
    (θ : NX → ELXConcept NC NR NX) (C : ELXConcept NC NR NX) :
    (C.subst θ).evalGround I = C.eval I (fun X => (θ X).evalGround I) := by
  induction C with
  | top => rw [ELXConcept.subst_top, ELXConcept.evalGround_top, ELXConcept.eval_top]
  | atom A => rw [ELXConcept.subst_atom, ELXConcept.evalGround_atom, ELXConcept.eval_atom]
  | var X => rw [ELXConcept.subst_var, ELXConcept.eval_var]
  | and C₁ C₂ ih₁ ih₂ =>
    rw [ELXConcept.subst_and, ELXConcept.evalGround_and, ELXConcept.eval_and, ih₁, ih₂]
  | existsR r C ih =>
    rw [ELXConcept.subst_existsR, ELXConcept.evalGround_existsR, ELXConcept.eval_existsR, ih]

/-- Update an interpretation `I` on atomic concept names in the range of an injective map
`fresh : NX → NC`, setting `(fresh X)^{I'} := v X`. -/
private noncomputable abbrev overrideInterp (I : Interp.{u, v, d} NC NR) (fresh : NX → NC)
    (v : NX → Set I.Dom) : Interp.{u, v, d} NC NR where
  Dom := I.Dom
  nonempty := I.nonempty
  concept A := by
    classical
    exact if h : ∃ X, fresh X = A then v (Classical.choose h) else I.concept A
  role := I.role

private theorem overrideInterp_concept_fresh (I : Interp.{u, v, d} NC NR)
    {fresh : NX → NC} (hinj : Function.Injective fresh) (v : NX → Set I.Dom) (X : NX) :
    (overrideInterp I fresh v).concept (fresh X) = v X := by
  classical
  have hex : ∃ Y, fresh Y = fresh X := ⟨X, rfl⟩
  simp only [overrideInterp, hex, ↓reduceDIte]
  exact congrArg v (hinj (Classical.choose_spec hex))

private theorem overrideInterp_concept_of_not_range (I : Interp.{u, v, d} NC NR)
    {fresh : NX → NC} (v : NX → Set I.Dom) {A : NC} (hA : ∀ X, fresh X ≠ A) :
    (overrideInterp I fresh v).concept A = I.concept A := by
  classical
  have hnot : ¬ ∃ X, fresh X = A := fun ⟨X, hX⟩ => hA X hX
  simp only [overrideInterp, hnot, ↓reduceDIte]

private theorem eval_overrideInterp_of_disjoint (I : Interp.{u, v, d} NC NR)
    {fresh : NX → NC} (v : NX → Set I.Dom) (η : Valuation I NX)
    {C : ELXConcept NC NR NX} (hdisj : ∀ X, fresh X ∉ C.atoms) :
    C.eval (overrideInterp I fresh v) η = C.eval I η := by
  induction C with
  | top => rw [ELXConcept.eval_top, ELXConcept.eval_top]
  | var X => rw [ELXConcept.eval_var, ELXConcept.eval_var]
  | atom A =>
    rw [ELXConcept.eval_atom, ELXConcept.eval_atom]
    exact overrideInterp_concept_of_not_range I v fun X hX =>
      hdisj X (by simp [ELXConcept.atoms, hX])
  | and C₁ C₂ ih₁ ih₂ =>
    rw [ELXConcept.eval_and, ELXConcept.eval_and,
      ih₁ fun X hX => hdisj X (Or.inl hX), ih₂ fun X hX => hdisj X (Or.inr hX)]
  | existsR r C ih =>
    rw [ELXConcept.eval_existsR, ELXConcept.eval_existsR, ih hdisj]

private theorem eval_freshAtoms_overrideInterp (I : Interp.{u, v, d} NC NR)
    {fresh : NX → NC} (hinj : Function.Injective fresh) (v : NX → Set I.Dom)
    {C : ELXConcept NC NR NX} (hdisj : ∀ X, fresh X ∉ C.atoms) :
    (C.subst fun X => .atom (fresh X)).evalGround (overrideInterp I fresh v) =
      C.eval I v := by
  induction C with
  | top => rw [ELXConcept.subst_top, ELXConcept.evalGround_top, ELXConcept.eval_top]
  | atom A =>
    rw [ELXConcept.subst_atom, ELXConcept.evalGround_atom, ELXConcept.eval_atom]
    exact overrideInterp_concept_of_not_range I v fun X hX =>
      hdisj X (by simp [ELXConcept.atoms, hX])
  | var X =>
    rw [ELXConcept.subst_var, ELXConcept.evalGround_atom, ELXConcept.eval_var]
    exact overrideInterp_concept_fresh I hinj v X
  | and C₁ C₂ ih₁ ih₂ =>
    rw [ELXConcept.subst_and, ELXConcept.evalGround_and, ELXConcept.eval_and,
      ih₁ fun X hX => hdisj X (Or.inl hX), ih₂ fun X hX => hdisj X (Or.inr hX)]
  | existsR r C ih =>
    rw [ELXConcept.subst_existsR, ELXConcept.evalGround_existsR, ELXConcept.eval_existsR, ih hdisj]

/-- Substituting fresh atomic concept names for all variables in `α` produces a
ground `EL` axiom. -/
theorem isGround_subst_freshAtoms (fresh : NX → NC) (α : ELXAxiom NC NR NX) :
    (α.subst fun X => .atom (fresh X)).IsGround := by
  rw [ELXAxiom.isGround_iff]
  exact ⟨ELXConcept.isGround_subst fun X _ => ELXConcept.isGround_atom (fresh X),
    ELXConcept.isGround_subst fun X _ => ELXConcept.isGround_atom (fresh X)⟩

/-- **Section 5 reduction for second-order entailment (`main.tex:1052-1056`)**:
For any `ELX` ontology `K`, any (possibly non-ground) `ELX` axiom `α`, and any injective family of
fresh atomic concept names `fresh : NX → NC` disjoint from `K` and `α`, second-order entailment
`K ⊨² α` is equivalent to second-order entailment of the ground axiom `α[X ↦ fresh X]`. -/
theorem soEntails_iff_soEntails_freshAtoms {K : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX}
    {fresh : NX → NC} (hinj : Function.Injective fresh)
    (hK : ∀ X, fresh X ∉ K.atoms) (hα : ∀ X, fresh X ∉ α.atoms) :
    SOEntails.{u, v, w, d} K α ↔
      SOEntails.{u, v, w, d} K (α.subst fun X => .atom (fresh X)) := by
  constructor
  · intro hent
    rw [soEntails_iff]
    intro I hI
    rw [modelsSO_iff_modelsGround (isGround_subst_freshAtoms fresh α), modelsGround_iff]
    have hη := modelsAt_iff.mp
      (modelsSO_iff.mp (soEntails_iff.mp hent I hI) (fun X => I.concept (fresh X)))
    rw [ELXAxiom.subst_lhs, ELXAxiom.subst_rhs, evalGround_subst_eq, evalGround_subst_eq]
    simpa only [ELXConcept.evalGround_atom] using hη
  · intro hent
    rw [soEntails_iff]
    intro I hI
    rw [modelsSO_iff]
    intro η
    let I' := overrideInterp I fresh η
    have hI'K : ModelsSOOntology I' K := by
      rw [modelsSOOntology_iff]
      intro β hβ
      rw [modelsSO_iff]
      intro η'
      rw [modelsAt_iff]
      have hβdisjL : ∀ X, fresh X ∉ β.lhs.atoms := fun X hX =>
        hK X (Set.mem_iUnion₂.mpr ⟨β, hβ, Or.inl hX⟩)
      have hβdisjR : ∀ X, fresh X ∉ β.rhs.atoms := fun X hX =>
        hK X (Set.mem_iUnion₂.mpr ⟨β, hβ, Or.inr hX⟩)
      rw [eval_overrideInterp_of_disjoint I η η' hβdisjL,
        eval_overrideInterp_of_disjoint I η η' hβdisjR]
      exact modelsAt_iff.mp (modelsSO_iff.mp (modelsSOOntology_iff.mp hI β hβ) η')
    have hmod := modelsGround_iff.mp
      ((modelsSO_iff_modelsGround (isGround_subst_freshAtoms fresh α)).mp
        (soEntails_iff.mp hent I' hI'K))
    rw [ELXAxiom.subst_lhs, ELXAxiom.subst_rhs,
      eval_freshAtoms_overrideInterp I hinj η (fun X hX => hα X (Or.inl hX)),
      eval_freshAtoms_overrideInterp I hinj η (fun X hX => hα X (Or.inr hX))] at hmod
    exact modelsAt_iff.mpr hmod

/-- Replace atomic concept names in an `ELX` concept by arbitrary `ELX` concepts. -/
private def substAtom (f : NC → ELXConcept NC NR NX) : ELXConcept NC NR NX → ELXConcept NC NR NX
  | .top => .top
  | .atom A => f A
  | .var X => .var X
  | .and C D => .and (substAtom f C) (substAtom f D)
  | .existsR r C => .existsR r (substAtom f C)

private theorem isGround_substAtom {f : NC → ELXConcept NC NR NX}
    (hf : ∀ A, (f A).IsGround) {C : ELXConcept NC NR NX} (hC : C.IsGround) :
    (substAtom f C).IsGround := by
  induction C with
  | top => exact ELXConcept.isGround_top
  | atom A => exact hf A
  | var X => exact (ELXConcept.not_isGround_var X hC).elim
  | and C₁ C₂ ih₁ ih₂ =>
    have ⟨h1, h2⟩ := (ELXConcept.isGround_and_iff C₁ C₂).mp hC
    exact (ELXConcept.isGround_and_iff _ _).mpr ⟨ih₁ h1, ih₂ h2⟩
  | existsR r C ih =>
    exact (ELXConcept.isGround_existsR_iff r _).mpr
      (ih ((ELXConcept.isGround_existsR_iff r C).mp hC))

private theorem evalGround_substAtom_override (I : Interp.{u, v, d} NC NR)
    (fresh : NX → NC) (θ : NX → ELXConcept NC NR NX)
    {C : ELXConcept NC NR NX} (hC : C.IsGround) :
    C.evalGround (overrideInterp I fresh (fun X => (θ X).evalGround I)) =
      (substAtom (fun A => by
        classical
        exact if h : ∃ X, fresh X = A then θ (Classical.choose h)
          else .atom A) C).evalGround I := by
  classical
  induction C with
  | top => simp only [substAtom, ELXConcept.evalGround_top]
  | var X => exact (ELXConcept.not_isGround_var X hC).elim
  | atom A =>
    simp only [ELXConcept.evalGround_atom, substAtom]
    split_ifs <;> simp [ELXConcept.evalGround_atom]
  | and C₁ C₂ ih₁ ih₂ =>
    have ⟨h1, h2⟩ := (ELXConcept.isGround_and_iff C₁ C₂).mp hC
    simp only [ELXConcept.evalGround_and, substAtom, ih₁ h1, ih₂ h2]
  | existsR r C ih =>
    simp only [ELXConcept.evalGround_existsR, substAtom,
      ih ((ELXConcept.isGround_existsR_iff r C).mp hC)]

/-- **Section 5 reduction for `EL`-schema entailment (`main.tex:1052-1056`)**:
Replacing concept variables in an arbitrary `ELX` query axiom `α` with fresh atomic concept names
preserves `EL`-schema entailment `K ⊨*_EL α`. -/
theorem elSchemaEntails_iff_elSchemaEntails_freshAtoms {K : ELXOntology NC NR NX}
    {α : ELXAxiom NC NR NX} {fresh : NX → NC} (hinj : Function.Injective fresh)
    (hK : ∀ X, fresh X ∉ K.atoms) (hα : ∀ X, fresh X ∉ α.atoms) :
    ELSchemaEntails.{u, v, w, d} K α ↔
      ELSchemaEntails.{u, v, w, d} K (α.subst fun X => .atom (fresh X)) := by
  let α' := α.subst fun X => .atom (fresh X)
  have hα'g : α'.IsGround := isGround_subst_freshAtoms fresh α
  rw [elSchemaEntails_iff, elSchemaEntails_iff, schemaEntails_iff, schemaEntails_iff,
    ELXAxiom.instances_of_isGround _ hα'g]
  constructor
  · intro h γ hγ
    simp only [Set.mem_singleton_iff] at hγ
    subst hγ
    exact h α' (ELXAxiom.mem_instances.mpr
      ⟨fun X => .atom (fresh X),
        fun X _ => ELXConcept.mem_elConcepts.mpr (ELXConcept.isGround_atom (fresh X)), rfl⟩)
  · intro h γ hγ
    rcases ELXAxiom.mem_instances.mp hγ with ⟨θ, hθ, rfl⟩
    have hα'_ent : GroundEntails.{u, v, w, d}
        (ELXOntology.instances (ELXConcept.elConcepts NC NR NX) K) α' :=
      h α' (Set.mem_singleton α')
    rw [groundEntails_iff]
    intro I hI
    classical
    let θ' : NX → ELXConcept NC NR NX := fun X => if X ∈ α.vars then θ X else .top
    have hθ'g : ∀ X, (θ' X).IsGround := by
      intro X
      dsimp only [θ']
      split_ifs with hX
      · exact ELXConcept.mem_elConcepts.mp (hθ X hX)
      · exact ELXConcept.isGround_top
    let I' := overrideInterp I fresh (fun X => (θ' X).evalGround I)
    let f : NC → ELXConcept NC NR NX := fun A =>
      if h : ∃ X, fresh X = A then θ' (Classical.choose h) else .atom A
    have hfg : ∀ A, (f A).IsGround := by
      intro A
      dsimp only [f]
      split_ifs
      · exact hθ'g _
      · exact ELXConcept.isGround_atom A
    have hI'K : ModelsGroundOntology I'
        (ELXOntology.instances (ELXConcept.elConcepts NC NR NX) K) := by
      rw [modelsGroundOntology_iff]
      intro δ hδ
      rcases ELXOntology.mem_instances.mp hδ with ⟨β, hβ, hβinst⟩
      rcases ELXAxiom.mem_instances.mp hβinst with ⟨σ, hσ, rfl⟩
      let σ' : NX → ELXConcept NC NR NX := fun Y =>
        if Y ∈ β.vars then substAtom f (σ Y) else .top
      have hσ' : ∀ Y ∈ β.vars, σ' Y ∈ ELXConcept.elConcepts NC NR NX := by
        intro Y hY
        dsimp only [σ']
        simp only [hY, ↓reduceIte]
        exact ELXConcept.mem_elConcepts.mpr
          (isGround_substAtom hfg (ELXConcept.mem_elConcepts.mp (hσ Y hY)))
      have hmodσ' : ModelsGround I (β.subst σ') :=
        modelsGroundOntology_iff.mp hI (β.subst σ')
          (ELXOntology.mem_instances.mpr ⟨β, hβ, ELXAxiom.subst_mem_instances hσ'⟩)
      rw [modelsGround_iff, ELXAxiom.subst_lhs, ELXAxiom.subst_rhs] at hmodσ' ⊢
      have hβdisjL : ∀ X, fresh X ∉ β.lhs.atoms := fun X hX =>
        hK X (Set.mem_iUnion₂.mpr ⟨β, hβ, Or.inl hX⟩)
      have hβdisjR : ∀ X, fresh X ∉ β.rhs.atoms := fun X hX =>
        hK X (Set.mem_iUnion₂.mpr ⟨β, hβ, Or.inr hX⟩)
      have hEvalEq : ∀ C : ELXConcept NC NR NX, (∀ X, fresh X ∉ C.atoms) → C.vars ⊆ β.vars →
          (C.subst σ).evalGround I' = (C.subst σ').evalGround I := by
        intro C hCdisj hCvars
        rw [evalGround_subst_eq I' σ C, eval_overrideInterp_of_disjoint I _ _ hCdisj,
          evalGround_subst_eq I σ' C]
        apply ELXConcept.eval_congr
        intro Y hY
        have hYβ : Y ∈ β.vars := hCvars hY
        dsimp only [σ']
        simp only [hYβ, ↓reduceIte]
        exact evalGround_substAtom_override I fresh θ'
          (ELXConcept.mem_elConcepts.mp (hσ Y hYβ))
      have hLsub : β.lhs.vars ⊆ β.vars := fun Y hY => by
        rcases β with ⟨C, D⟩
        rw [ELXAxiom.vars_mk]
        exact Or.inl hY
      have hRsub : β.rhs.vars ⊆ β.vars := fun Y hY => by
        rcases β with ⟨C, D⟩
        rw [ELXAxiom.vars_mk]
        exact Or.inr hY
      rw [hEvalEq β.lhs hβdisjL hLsub, hEvalEq β.rhs hβdisjR hRsub]
      exact hmodσ'
    have hmodα' := modelsGround_iff.mp (groundEntails_iff.mp hα'_ent I' hI'K)
    rw [ELXAxiom.subst_lhs, ELXAxiom.subst_rhs,
      eval_freshAtoms_overrideInterp I hinj _ (fun X hX => hα X (Or.inl hX)),
      eval_freshAtoms_overrideInterp I hinj _ (fun X hX => hα X (Or.inr hX))] at hmodα'
    have hθ_eq : α.subst θ = α.subst θ' := by
      apply ELXAxiom.subst_congr
      intro X hX
      dsimp only [θ']
      simp only [hX, ↓reduceIte]
    rw [hθ_eq, modelsGround_iff, ELXAxiom.subst_lhs, ELXAxiom.subst_rhs,
      evalGround_subst_eq, evalGround_subst_eq]
    exact hmodα'

/-- **Generalization of Theorem 3 (`main.tex:1052-1056`)**:
For every `ELX_F1` ontology `K` and arbitrary (possibly non-ground) `ELX` query axiom `α`,
whenever fresh atomic concept names `fresh : NX → NC` disjoint from `K` and `α` exist,
second-order entailment and `EL`-schema entailment coincide: `K ⊨² α ↔ K ⊨*_EL α`. -/
theorem soEntails_iff_elSchemaEntails_general {K : ELXOntology NC NR NX}
    (hK : ELXOntology.IsELXF1 K) (α : ELXAxiom NC NR NX)
    {fresh : NX → NC} (hinj : Function.Injective fresh)
    (hKfresh : ∀ X, fresh X ∉ K.atoms) (hαfresh : ∀ X, fresh X ∉ α.atoms) :
    SOEntails.{u, v, w, max u v w d} K α ↔ ELSchemaEntails.{u, v, w, max u v w d} K α := by
  rw [soEntails_iff_soEntails_freshAtoms hinj hKfresh hαfresh,
    elSchemaEntails_iff_elSchemaEntails_freshAtoms hinj hKfresh hαfresh]
  exact soEntails_iff_elSchemaEntails.{u, v, w, d} hK (isGround_subst_freshAtoms fresh α)

/-! ### Polynomial-Time Decidability of Arbitrary (Non-Ground) `ELX` Queries over `ELX_F2` -/

/-- General `ELX_F2` entailment decision problem allowing arbitrary (possibly non-ground) `ELX`
query axioms `α` (`main.tex:1052-1056`). -/
def ELXF2GeneralEntailment : Set (List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :=
  {p | (∀ β ∈ p.1, β.IsELXF2) ∧ SOEntails.{0, 0, 0, 0} {β | β ∈ p.1} p.2}

/-- Rename every atomic concept name `A` by `f A` in an `ELX` concept. -/
@[expose] def ELXConcept.mapAtoms (f : ℕ → ℕ) : ELXConcept ℕ ℕ ℕ → ELXConcept ℕ ℕ ℕ
  | .top => .top
  | .atom A => .atom (f A)
  | .var X => .var X
  | .and C D => .and (C.mapAtoms f) (D.mapAtoms f)
  | .existsR r C => .existsR r (C.mapAtoms f)

/-- Rename every atomic concept name `A` by `f A` in an `ELX` axiom. -/
@[expose] def ELXAxiom.mapAtoms (f : ℕ → ℕ) (α : ELXAxiom ℕ ℕ ℕ) : ELXAxiom ℕ ℕ ℕ :=
  ⟨α.lhs.mapAtoms f, α.rhs.mapAtoms f⟩

/-- Shift atomic concept names `A ↦ 2 * A` on a single token. -/
@[expose] def ConceptToken.doubleAtom : ConceptToken → ConceptToken
  | .atom A => .atom (2 * A)
  | t => t

/-- Shift atomic concept names `A ↦ 2 * A` and replace variables `X ↦ atom (2 * X + 1)` on a
single token. -/
@[expose] def ConceptToken.doubleAtomAndGroundVar : ConceptToken → ConceptToken
  | .atom A => .atom (2 * A)
  | .var X => .atom (2 * X + 1)
  | t => t

/-- Token-level polynomial-time reduction of a general `ELX_F2` query `(K, α)` (with possibly
non-ground `α`) to a ground-query `ELX_F2` instance via `A ↦ 2A` and `X ↦ 2X + 1`. -/
@[expose] def generalToGroundTokens (q : TokenQuery) : TokenQuery :=
  (q.1.map fun a => (a.1.map ConceptToken.doubleAtom, a.2.map ConceptToken.doubleAtom),
    (q.2.1.map ConceptToken.doubleAtomAndGroundVar, q.2.2.map ConceptToken.doubleAtomAndGroundVar))

/-- Total polynomial-time decider for `ELXF2GeneralEntailment`. -/
@[expose] def elxF2GeneralDecide (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) : Bool :=
  elxF2DecideTokens (generalToGroundTokens (queryToTokens p))

private theorem mapAtoms_even_toTokens (C : ELXConcept ℕ ℕ ℕ) :
    (toTokens C).map ConceptToken.doubleAtom = toTokens (C.mapAtoms (2 * ·)) := by
  induction C with
  | top | atom _ | var _ => rfl
  | existsR r C ih => simp [toTokens_existsR, ELXConcept.mapAtoms, ConceptToken.doubleAtom, ih]
  | and C D ihC ihD =>
    simp [toTokens_and, ELXConcept.mapAtoms, ConceptToken.doubleAtom, List.map_append, ihC, ihD]

private theorem mapAtoms_even_groundVar_toTokens (C : ELXConcept ℕ ℕ ℕ) :
    (toTokens C).map ConceptToken.doubleAtomAndGroundVar =
      toTokens ((C.mapAtoms (2 * ·)).subst fun X => .atom (2 * X + 1)) := by
  induction C with
  | top | atom _ | var _ => rfl
  | existsR r C ih =>
    simp [toTokens_existsR, ELXConcept.mapAtoms, ConceptToken.doubleAtomAndGroundVar, ih]
  | and C D ihC ihD =>
    simp [toTokens_and, ELXConcept.mapAtoms, ConceptToken.doubleAtomAndGroundVar,
      List.map_append, ihC, ihD]

private theorem vars_mapAtoms (f : ℕ → ℕ) (C : ELXConcept ℕ ℕ ℕ) :
    (C.mapAtoms f).vars = C.vars := by
  induction C with
  | top | var _ => rfl
  | atom A => simp [ELXConcept.mapAtoms]
  | existsR r C ih => simpa only [ELXConcept.mapAtoms, ELXConcept.vars_existsR] using ih
  | and C D ihC ihD => simp only [ELXConcept.mapAtoms, ELXConcept.vars_and, ihC, ihD]

private theorem isGround_mapAtoms_iff (f : ℕ → ℕ) (C : ELXConcept ℕ ℕ ℕ) :
    (C.mapAtoms f).IsGround ↔ C.IsGround := by
  simp only [ELXConcept.isGround_iff_forall_not_mem_vars, vars_mapAtoms]

private theorem isLinear_mapAtoms_iff (f : ℕ → ℕ) (C : ELXConcept ℕ ℕ ℕ) :
    (C.mapAtoms f).IsLinear ↔ C.IsLinear := by
  induction C with
  | top | atom _ | var _ => simp [ELXConcept.mapAtoms]
  | existsR r C ih => simpa only [ELXConcept.mapAtoms, ELXConcept.isLinear_existsR_iff] using ih
  | and C D ihC ihD =>
    simp only [ELXConcept.mapAtoms, ELXConcept.isLinear_and_iff, vars_mapAtoms, ihC, ihD]

private theorem isSafe_mapAtoms_iff (f : ℕ → ℕ) (C : ELXConcept ℕ ℕ ℕ) :
    (C.mapAtoms f).IsSafe ↔ C.IsSafe := by
  induction C with
  | top => simp [ELXConcept.mapAtoms, ELXConcept.IsSafe.top]
  | atom A => simp [ELXConcept.mapAtoms, ELXConcept.IsSafe.atom]
  | var X => simp [ELXConcept.mapAtoms]
  | and C D ihC ihD => simp only [ELXConcept.mapAtoms, ELXConcept.isSafe_and_iff, ihC, ihD]
  | existsR r C ih =>
    simp only [ELXConcept.mapAtoms, ELXConcept.isSafe_existsR_iff, ih]
    refine or_congr_left ?_
    cases C <;> simp [ELXConcept.mapAtoms]

private theorem mem_subconcepts_mapAtoms_iff (f : ℕ → ℕ) (C E : ELXConcept ℕ ℕ ℕ) :
    E ∈ (C.mapAtoms f).subconcepts ↔ ∃ D ∈ C.subconcepts, E = D.mapAtoms f := by
  induction C with
  | top | atom _ | var _ =>
    simp [ELXConcept.mapAtoms]
  | existsR r C ih =>
    simp only [ELXConcept.mapAtoms, ELXConcept.subconcepts_existsR, Set.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨D, hD, rfl⟩)
      · exact ⟨.existsR r C, Or.inl rfl, rfl⟩
      · exact ⟨D, Or.inr hD, rfl⟩
    · rintro ⟨D, rfl | hD, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨D, hD, rfl⟩
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [ELXConcept.mapAtoms, ELXConcept.subconcepts_and, Set.mem_insert_iff,
      Set.mem_union, ih₁, ih₂]
    constructor
    · rintro (rfl | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩)
      · exact ⟨.and C₁ C₂, Or.inl rfl, rfl⟩
      · exact ⟨D, Or.inr (Or.inl hD), rfl⟩
      · exact ⟨D, Or.inr (Or.inr hD), rfl⟩
    · rintro ⟨D, rfl | hD | hD, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨D, hD, rfl⟩)
      · exact Or.inr (Or.inr ⟨D, hD, rfl⟩)

private theorem isELXF2_mapAtoms_iff (f : ℕ → ℕ) (β : ELXAxiom ℕ ℕ ℕ) :
    (β.mapAtoms f).IsELXF2 ↔ β.IsELXF2 := by
  rcases β with ⟨C, D⟩
  simp only [ELXAxiom.mapAtoms, ELXAxiom.isELXF2_iff, ELXAxiom.isELXF1_iff,
    ELXAxiom.isRangeRestricted_iff, vars_mapAtoms, isLinear_mapAtoms_iff, isSafe_mapAtoms_iff,
    ELXAxiom.subPos_mk, mem_subconcepts_mapAtoms_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h r E hsub
    rcases h r (E.mapAtoms f) ⟨.existsR r E, hsub, rfl⟩ with ⟨X, hX⟩ | hEg
    · cases E with
      | top | atom _ | and _ _ | existsR _ _ => simp [ELXConcept.mapAtoms] at hX
      | var Y => exact Or.inl ⟨Y, rfl⟩
    · exact Or.inr ((isGround_mapAtoms_iff f E).mp hEg)
  · intro h r E' hsub
    rcases hsub with ⟨E, hE, hEq⟩
    cases E with
    | top | atom _ | var _ | and _ _ => simp [ELXConcept.mapAtoms] at hEq
    | existsR r' F =>
      simp only [ELXConcept.mapAtoms, ELXConcept.existsR.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rcases h r F hE with ⟨X, rfl⟩ | hFg
      · exact Or.inl ⟨X, rfl⟩
      · exact Or.inr ((isGround_mapAtoms_iff f F).mpr hFg)

private theorem atoms_mapAtoms_even (C : ELXConcept ℕ ℕ ℕ) (X : ℕ) :
    2 * X + 1 ∉ (C.mapAtoms (2 * ·)).atoms := by
  induction C with
  | top | var _ => simp [ELXConcept.mapAtoms, ELXConcept.atoms]
  | atom A =>
    simp only [ELXConcept.mapAtoms, ELXConcept.atoms, Set.mem_singleton_iff]
    omega
  | existsR r C ih => exact ih
  | and C D ihC ihD =>
    intro h
    rcases h with h1 | h2
    · exact ihC h1
    · exact ihD h2

private theorem soEntails_mapAtoms_iff {f : ℕ → ℕ} (hf : Function.Injective f)
    {K : ELXOntology ℕ ℕ ℕ} {α : ELXAxiom ℕ ℕ ℕ} :
    SOEntails.{0, 0, 0, 0} (ELXAxiom.mapAtoms f '' K) (α.mapAtoms f) ↔
      SOEntails.{0, 0, 0, 0} K α := by
  have heval : ∀ (I : Interp.{0, 0, 0} ℕ ℕ) (η : Valuation I ℕ) (C : ELXConcept ℕ ℕ ℕ),
      (C.mapAtoms f).eval I η =
        C.eval ⟨I.Dom, I.nonempty, fun A => I.concept (f A), I.role⟩ η := by
    intro I η C
    induction C with
    | top => simp [ELXConcept.mapAtoms]
    | atom A => simp [ELXConcept.mapAtoms]
    | var X => simp [ELXConcept.mapAtoms]
    | and C₁ C₂ ih₁ ih₂ => simp only [ELXConcept.mapAtoms, ELXConcept.eval_and, ih₁, ih₂]
    | existsR r C ih => simp only [ELXConcept.mapAtoms, ELXConcept.eval_existsR, ih]
  constructor
  · intro hent
    rw [soEntails_iff]
    intro I hI
    classical
    let J : Interp.{0, 0, 0} ℕ ℕ :=
      ⟨I.Dom, I.nonempty, fun B =>
        if h : ∃ A, f A = B then I.concept (Classical.choose h) else ∅, I.role⟩
    have hJf : ∀ A, J.concept (f A) = I.concept A := by
      intro A
      have hex : ∃ A', f A' = f A := ⟨A, rfl⟩
      simp only [J, hex, ↓reduceDIte]
      exact congrArg I.concept (hf (Classical.choose_spec hex))
    have hJeval : ∀ (η : Valuation I ℕ) (C : ELXConcept ℕ ℕ ℕ),
        (C.mapAtoms f).eval J η = C.eval I η := by
      intro η C
      induction C with
      | top => rw [ELXConcept.mapAtoms, ELXConcept.eval_top, ELXConcept.eval_top]
      | atom A => rw [ELXConcept.mapAtoms, ELXConcept.eval_atom, ELXConcept.eval_atom, hJf A]
      | var X => rw [ELXConcept.mapAtoms, ELXConcept.eval_var, ELXConcept.eval_var]
      | and C₁ C₂ ih₁ ih₂ =>
        rw [ELXConcept.mapAtoms, ELXConcept.eval_and, ELXConcept.eval_and, ih₁, ih₂]
      | existsR r C ih =>
        rw [ELXConcept.mapAtoms, ELXConcept.eval_existsR, ELXConcept.eval_existsR, ih]
    have hJK : ModelsSOOntology J (ELXAxiom.mapAtoms f '' K) := by
      rw [modelsSOOntology_iff]
      rintro _ ⟨β, hβ, rfl⟩
      rw [modelsSO_iff]
      intro η
      rw [modelsAt_iff, ELXAxiom.mapAtoms, hJeval η β.lhs, hJeval η β.rhs]
      exact modelsAt_iff.mp (modelsSO_iff.mp (modelsSOOntology_iff.mp hI β hβ) η)
    have hJα := soEntails_iff.mp hent J hJK
    rw [modelsSO_iff]
    intro η
    have hη := modelsAt_iff.mp (modelsSO_iff.mp hJα η)
    rw [ELXAxiom.mapAtoms, hJeval η α.lhs, hJeval η α.rhs] at hη
    exact modelsAt_iff.mpr hη
  · intro hent
    rw [soEntails_iff]
    intro I hI
    let I' : Interp.{0, 0, 0} ℕ ℕ := ⟨I.Dom, I.nonempty, fun A => I.concept (f A), I.role⟩
    have hI'K : ModelsSOOntology I' K := by
      rw [modelsSOOntology_iff]
      intro β hβ
      rw [modelsSO_iff]
      intro η
      have hη := modelsAt_iff.mp
        (modelsSO_iff.mp (modelsSOOntology_iff.mp hI _ ⟨β, hβ, rfl⟩) η)
      rw [ELXAxiom.mapAtoms, heval, heval] at hη
      exact modelsAt_iff.mpr hη
    rw [modelsSO_iff]
    intro η
    rw [modelsAt_iff, ELXAxiom.mapAtoms, heval, heval]
    exact modelsAt_iff.mp (modelsSO_iff.mp (soEntails_iff.mp hent I' hI'K) η)

theorem elxF2GeneralDecide_eq_true_iff (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :
    elxF2GeneralDecide p = true ↔ p ∈ ELXF2GeneralEntailment := by
  rcases p with ⟨K, α⟩
  let K' : List (ELXAxiom ℕ ℕ ℕ) := K.map (ELXAxiom.mapAtoms (2 * ·))
  let α' : ELXAxiom ℕ ℕ ℕ := (α.mapAtoms (2 * ·)).subst fun X => .atom (2 * X + 1)
  have hred : generalToGroundTokens (queryToTokens (K, α)) = queryToTokens (K', α') := by
    simp only [generalToGroundTokens, queryToTokens_eq_pair, map_ontologyToTokens,
      ontologyToTokens_map, axiomToTokens_fst, axiomToTokens_snd, K', α']
    refine Prod.ext ?_ ?_
    · apply List.map_congr_left
      intro β _
      rw [axiomToTokens_eq_pair]
      simp only [ELXAxiom.mapAtoms, mapAtoms_even_toTokens]
    · rw [axiomToTokens_eq_pair]
      simp only [ELXAxiom.subst_lhs, ELXAxiom.subst_rhs, ELXAxiom.mapAtoms,
        mapAtoms_even_groundVar_toTokens]
  change elxF2DecideTokens (generalToGroundTokens (queryToTokens (K, α))) = true ↔ _
  rw [hred]
  change elxF2Decide (K', α') = true ↔ _
  rw [elxF2Decide_eq_true_iff, mem_elxF2Entailment_iff]
  simp only [ELXF2GeneralEntailment, Set.mem_ofPred_eq]
  have hα'g : α'.IsGround := isGround_subst_freshAtoms (fun X => 2 * X + 1) (α.mapAtoms (2 * ·))
  have hK'f2 : (∀ β ∈ K', β.IsELXF2) ↔ (∀ β ∈ K, β.IsELXF2) := by
    simp only [K', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      isELXF2_mapAtoms_iff]
  have hsetK' : {β | β ∈ K'} = ELXAxiom.mapAtoms (2 * ·) '' {β | β ∈ K} := by
    ext β
    simp [K']
  simp only [hα'g, true_and]
  rw [hK'f2, hsetK']
  refine and_congr_right fun _ => ?_
  have hfreshK : ∀ X,
      2 * X + 1 ∉ ELXOntology.atoms (ELXAxiom.mapAtoms (2 * ·) '' {β | β ∈ K}) := by
    intro X hX
    simp only [ELXOntology.atoms, Set.mem_iUnion, exists_prop, Set.mem_image] at hX
    rcases hX with ⟨_, ⟨β, -, rfl⟩, h1 | h2⟩
    · exact atoms_mapAtoms_even β.lhs X h1
    · exact atoms_mapAtoms_even β.rhs X h2
  have hfreshα : ∀ X, 2 * X + 1 ∉ (α.mapAtoms (2 * ·)).atoms := by
    intro X hX
    rcases hX with h1 | h2
    · exact atoms_mapAtoms_even α.lhs X h1
    · exact atoms_mapAtoms_even α.rhs X h2
  have hinj_odd : Function.Injective (fun X : ℕ => 2 * X + 1) := fun _ _ h => by
    dsimp only at h; omega
  have hinj_even : Function.Injective (fun A : ℕ => 2 * A) := fun _ _ h => by
    dsimp only at h; omega
  rw [← soEntails_iff_soEntails_freshAtoms hinj_odd hfreshK hfreshα]
  exact soEntails_mapAtoms_iff hinj_even

private theorem computableInPolyTime_twoMul :
    ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat := by
  have hraw : ComputableInPolyTime (fun n : ℕ => encNat n) encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hemp : ComputableInPolyTime (fun n : ℕ => (encNat n).isEmpty) encNat encBool :=
    ComputableInPolyTime.bitsIsEmpty.comp hraw
  have hnonemp : ComputableInPolyTime (fun n : ℕ => [false] ++ encNat n) encNat encBits :=
    ComputableInPolyTime.bitsAppend (.const [false]) hraw
  have hbits : ComputableInPolyTime
      (fun n : ℕ => if (encNat n).isEmpty then ([] : List Bool) else [false] ++ encNat n)
      encNat encBits :=
    ComputableInPolyTime.ite' hemp (.const ([] : List Bool)) hnonemp
  refine ComputableInPolyTime.of_enc_eq hbits fun n => ?_
  change (2 * n).bits = if n.bits.isEmpty then [] else [false] ++ n.bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : n.bits ≠ [] := by
      intro h
      have h0 : n = 0 := encNat.injective (by simpa [encNat_apply] using h)
      omega
    have hnot : n.bits.isEmpty = false := by
      cases h : n.bits with
      | nil => exact (hne h).elim
      | cons _ _ => rfl
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
    exact Nat.bit0_bits n (by omega)

private theorem computableInPolyTime_twoMulSucc :
    ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encNat encNat := by
  have hraw : ComputableInPolyTime (fun n : ℕ => encNat n) encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hbits : ComputableInPolyTime (fun n : ℕ => [true] ++ encNat n) encNat encBits :=
    ComputableInPolyTime.bitsAppend (.const [true]) hraw
  refine ComputableInPolyTime.of_enc_eq hbits fun n => ?_
  change (2 * n + 1).bits = true :: n.bits
  exact Nat.bit1_bits n

private abbrev encTokenSumG : (Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ) ↪ List Bool :=
  encSum encBool (encSum encNat (encSum encNat encNat))

private theorem computableInPolyTime_doubleAtom :
    ComputableInPolyTime ConceptToken.doubleAtom encToken encToken := by
  have hto : ComputableInPolyTime ConceptToken.equivSum encToken encTokenSumG :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hof : ComputableInPolyTime ConceptToken.equivSum.symm encTokenSumG encToken :=
    ComputableInPolyTime.of_eq fun x => encToken_equivSum_symm x
  have hmid : ComputableInPolyTime
      (Sum.elim (fun b : Bool => (Sum.inl b : Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ))
        (Sum.elim (fun A : ℕ => Sum.inr (Sum.inl (2 * A)))
          (Sum.elim (fun X : ℕ => Sum.inr (Sum.inr (Sum.inl X)))
            (fun r : ℕ => Sum.inr (Sum.inr (Sum.inr r))))))
      encTokenSumG encTokenSumG := by
    refine ComputableInPolyTime.sumElim
      (ComputableInPolyTime.sumInl encBool _)
      (ComputableInPolyTime.sumElim
        ((ComputableInPolyTime.sumInr encBool _).comp
          ((ComputableInPolyTime.sumInl encNat _).comp computableInPolyTime_twoMul))
        (ComputableInPolyTime.sumElim
          ((ComputableInPolyTime.sumInr encBool _).comp
            ((ComputableInPolyTime.sumInr encNat _).comp
              (ComputableInPolyTime.sumInl encNat encNat)))
          ((ComputableInPolyTime.sumInr encBool _).comp
            ((ComputableInPolyTime.sumInr encNat _).comp
              (ComputableInPolyTime.sumInr encNat encNat)))))
  have heq : ConceptToken.doubleAtom =
      ConceptToken.equivSum.symm ∘
        (Sum.elim (fun b : Bool => (Sum.inl b : Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ))
          (Sum.elim (fun A : ℕ => Sum.inr (Sum.inl (2 * A)))
            (Sum.elim (fun X : ℕ => Sum.inr (Sum.inr (Sum.inl X)))
              (fun r : ℕ => Sum.inr (Sum.inr (Sum.inr r)))))) ∘
        ConceptToken.equivSum := by
    funext t; cases t <;> rfl
  rw [heq]
  exact hof.comp (hmid.comp hto)

private theorem computableInPolyTime_doubleAtomAndGroundVar :
    ComputableInPolyTime ConceptToken.doubleAtomAndGroundVar encToken encToken := by
  have hto : ComputableInPolyTime ConceptToken.equivSum encToken encTokenSumG :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hof : ComputableInPolyTime ConceptToken.equivSum.symm encTokenSumG encToken :=
    ComputableInPolyTime.of_eq fun x => encToken_equivSum_symm x
  have hmid : ComputableInPolyTime
      (Sum.elim (fun b : Bool => (Sum.inl b : Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ))
        (Sum.elim (fun A : ℕ => Sum.inr (Sum.inl (2 * A)))
          (Sum.elim (fun X : ℕ => Sum.inr (Sum.inl (2 * X + 1)))
            (fun r : ℕ => Sum.inr (Sum.inr (Sum.inr r))))))
      encTokenSumG encTokenSumG := by
    refine ComputableInPolyTime.sumElim
      (ComputableInPolyTime.sumInl encBool _)
      (ComputableInPolyTime.sumElim
        ((ComputableInPolyTime.sumInr encBool _).comp
          ((ComputableInPolyTime.sumInl encNat _).comp computableInPolyTime_twoMul))
        (ComputableInPolyTime.sumElim
          ((ComputableInPolyTime.sumInr encBool _).comp
            ((ComputableInPolyTime.sumInl encNat _).comp computableInPolyTime_twoMulSucc))
          ((ComputableInPolyTime.sumInr encBool _).comp
            ((ComputableInPolyTime.sumInr encNat _).comp
              (ComputableInPolyTime.sumInr encNat encNat)))))
  have heq : ConceptToken.doubleAtomAndGroundVar =
      ConceptToken.equivSum.symm ∘
        (Sum.elim (fun b : Bool => (Sum.inl b : Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ))
          (Sum.elim (fun A : ℕ => Sum.inr (Sum.inl (2 * A)))
            (Sum.elim (fun X : ℕ => Sum.inr (Sum.inl (2 * X + 1)))
              (fun r : ℕ => Sum.inr (Sum.inr (Sum.inr r)))))) ∘
        ConceptToken.equivSum := by
    funext t; cases t <;> rfl
  rw [heq]
  exact hof.comp (hmid.comp hto)

@[fun_prop]
theorem computableInPolyTime_generalToGroundTokens :
    ComputableInPolyTime generalToGroundTokens encTokenQuery encTokenQuery := by
  unfold generalToGroundTokens
  have hmapEven : ComputableInPolyTime (List.map ConceptToken.doubleAtom) encTokens encTokens :=
    ComputableInPolyTime.map computableInPolyTime_doubleAtom
  have hmapGround :
      ComputableInPolyTime (List.map ConceptToken.doubleAtomAndGroundVar) encTokens encTokens :=
    ComputableInPolyTime.map computableInPolyTime_doubleAtomAndGroundVar
  have hK : ComputableInPolyTime
      (fun q : TokenQuery =>
        q.1.map fun a => (a.1.map ConceptToken.doubleAtom, a.2.map ConceptToken.doubleAtom))
      encTokenQuery encTokenOntology :=
    (ComputableInPolyTime.map
      ((hmapEven.comp (ComputableInPolyTime.fst encTokens encTokens)).prod
        (hmapEven.comp (ComputableInPolyTime.snd encTokens encTokens)))).comp
      (ComputableInPolyTime.fst encTokenOntology encTokenAxiom)
  have hα : ComputableInPolyTime
      (fun q : TokenQuery =>
        (q.2.1.map ConceptToken.doubleAtomAndGroundVar,
          q.2.2.map ConceptToken.doubleAtomAndGroundVar))
      encTokenQuery encTokenAxiom :=
    ((hmapGround.comp (ComputableInPolyTime.fst encTokens encTokens)).prod
      (hmapGround.comp (ComputableInPolyTime.snd encTokens encTokens))).comp
      (ComputableInPolyTime.snd encTokenOntology encTokenAxiom)
  exact hK.prod hα

/-- **Generalization of Theorem 5 (`main.tex:1052-1056`)**:
Second-order axiom entailment `K ⊨² α` from a finite `ELX_F2` ontology `K` to an arbitrary
(possibly non-ground!) `ELX` query axiom `α` is decidable in polynomial time (`P`). -/
theorem elxF2GeneralEntailment_mem_P :
    ELXF2GeneralEntailment ∈ Cslib.Complexity.P encELXQuery :=
  ⟨elxF2GeneralDecide,
    computableInPolyTime_elxF2DecideTokens.comp
      (computableInPolyTime_generalToGroundTokens.comp computableInPolyTime_queryToTokens),
    fun p => (elxF2GeneralDecide_eq_true_iff p).symm⟩

end NonGroundQueries

/-! ### Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `ELX_F2`, `ELX_F1`, Lemma 7, and Theorems 4–5:
exhibits a nontrivial `ELX_F2` ontology `K` (combining a role-chain axiom and a local
role-value-map axiom over multiple concept and role names), an entailed ground query `α₁`,
a non-entailed ground query `α₂`, and an `ELX_F1` axiom outside `ELX_F2`. -/
theorem elxF2_nonvacuity_witness :
    ∃ (K : List (ELXAxiom ℕ ℕ ℕ)) (α₁ α₂ β_f1 : ELXAxiom ℕ ℕ ℕ),
      (∀ β ∈ K, β.IsELXF2) ∧
      α₁.IsGround ∧ α₂.IsGround ∧
      (K, α₁) ∈ ELXF2Entailment ∧
      (K, α₂) ∉ ELXF2Entailment ∧
      β_f1.IsELXF1 ∧ ¬ β_f1.IsELXF2 := by
  let axChain : ELXAxiom ℕ ℕ ℕ :=
    ⟨.existsR 0 (.existsR 0 (.var 0)), .existsR 1 (.var 0)⟩
  let axLocal : ELXAxiom ℕ ℕ ℕ :=
    ⟨.and (.atom 0) (.existsR 1 (.var 0)), .existsR 2 (.var 0)⟩
  let K : List (ELXAxiom ℕ ℕ ℕ) := [axChain, axLocal]
  let α₁ : ELXAxiom ℕ ℕ ℕ :=
    ⟨.and (.atom 0) (.existsR 0 (.existsR 0 (.atom 1))), .existsR 2 (.atom 1)⟩
  let α₂ : ELXAxiom ℕ ℕ ℕ :=
    ⟨.existsR 0 (.existsR 0 (.atom 1)), .existsR 2 (.atom 1)⟩
  let β_f1 : ELXAxiom ℕ ℕ ℕ :=
    ⟨.existsR 0 (.var 0), .existsR 0 (.existsR 0 (.var 0))⟩
  have hChain : axChain.IsELXF2 := isELXF2_roleChain [0, 0] 1 0
  have hLocal : axLocal.IsELXF2 := isELXF2_localRoleValueMap (ELXConcept.isGround_atom 0) 1 2 0
  have hKf2 : ∀ β ∈ K, β.IsELXF2 := by
    intro β hβ
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl
    · exact hChain
    · exact hLocal
  have hα₁g : α₁.IsGround := by
    rw [ELXAxiom.isGround_iff]
    exact ⟨(ELXConcept.isGround_and_iff _ _).mpr ⟨ELXConcept.isGround_atom 0,
      (ELXConcept.isGround_existsR_iff 0 _).mpr
        ((ELXConcept.isGround_existsR_iff 0 _).mpr (ELXConcept.isGround_atom 1))⟩,
      (ELXConcept.isGround_existsR_iff 2 _).mpr (ELXConcept.isGround_atom 1)⟩
  have hα₂g : α₂.IsGround := by
    rw [ELXAxiom.isGround_iff]
    exact ⟨(ELXConcept.isGround_existsR_iff 0 _).mpr
        ((ELXConcept.isGround_existsR_iff 0 _).mpr (ELXConcept.isGround_atom 1)),
      (ELXConcept.isGround_existsR_iff 2 _).mpr (ELXConcept.isGround_atom 1)⟩
  refine ⟨K, α₁, α₂, β_f1, hKf2, hα₁g, hα₂g, ?_, ?_, ?_, ?_⟩
  · rw [mem_elxF2Entailment_iff]
    refine ⟨hKf2, hα₁g, ?_⟩
    rw [soEntails_iff]
    intro I hI
    rw [modelsSO_iff_modelsGround hα₁g, modelsGround_iff]
    have h1 : relComp I [0, 0] ⊆ I.role 1 :=
      (modelsSO_roleChain_iff I [0, 0] 1 0).mp
        (modelsSOOntology_iff.mp hI axChain (by simp [K]))
    have h2 : ∀ x ∈ (ELXConcept.atom 0 : ELXConcept ℕ ℕ ℕ).evalGround I,
        ∀ y, (x, y) ∈ I.role 1 → (x, y) ∈ I.role 2 :=
      (modelsSO_localRoleValueMap_iff I (ELXConcept.isGround_atom 0) 1 2 0).mp
        (modelsSOOntology_iff.mp hI axLocal (by simp [K]))
    intro x hx
    rw [ELXConcept.evalGround_and, ELXConcept.evalGround_existsR] at hx
    rcases hx with ⟨hx0, y, hy, hxy⟩
    rw [ELXConcept.evalGround_existsR] at hy
    rcases hy with ⟨z, hz, hyz⟩
    rw [ELXConcept.evalGround_existsR]
    have hxz1 : (x, z) ∈ I.role 1 := h1 (by
      rw [mem_relComp_cons]
      exact ⟨y, hxy, by rw [mem_relComp_singleton]; exact hyz⟩)
    exact ⟨z, hz, h2 x hx0 z hxz1⟩
  · intro hmem
    have hmem' := mem_elxF2Entailment_iff.mp hmem
    let I : Interp.{0, 0, 0} ℕ ℕ :=
      ⟨Fin 3, ⟨0⟩, fun A => if A = 1 then {2} else ∅,
        fun r => if r = 0 then {(0, 1), (1, 2)} else if r = 1 then {(0, 2)} else ∅⟩
    have hIK : ModelsSOOntology I {β | β ∈ K} := by
      rw [modelsSOOntology_iff]
      intro β hβ
      simp only [Set.mem_ofPred_eq, K, List.mem_cons, List.not_mem_nil, or_false] at hβ
      rcases hβ with rfl | rfl
      · change ModelsSO I ⟨ELXConcept.existsChain [0, 0] (.var 0), .existsR 1 (.var 0)⟩
        rw [modelsSO_roleChain_iff]
        rintro ⟨x, z⟩ hxz
        rw [mem_relComp_cons] at hxz
        rcases hxz with ⟨y, hxy, hyz⟩
        rw [mem_relComp_singleton] at hyz
        simp only [I, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at hxy hyz
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp at h1
        · subst h2; simp [I]
        · simp at h1
        · simp at h1
      · change ModelsSO I ⟨.and (.atom 0) (.existsR 1 (.var 0)), .existsR 2 (.var 0)⟩
        rw [modelsSO_localRoleValueMap_iff _ (ELXConcept.isGround_atom 0)]
        intro x hx
        simp [I] at hx
    have hmod := modelsGround_iff.mp
      ((modelsSO_iff_modelsGround hα₂g).mp (soEntails_iff.mp hmem'.2.2 I hIK))
    have hin : (0 : Fin 3) ∈ α₂.lhs.evalGround I := by
      rw [ELXConcept.evalGround_existsR]
      refine ⟨1, ?_, by simp [I]⟩
      rw [ELXConcept.evalGround_existsR]
      exact ⟨2, by simp [I], by simp [I]⟩
    have hout := hmod hin
    rw [ELXConcept.evalGround_existsR] at hout
    rcases hout with ⟨_, _, hrel⟩
    simp [I] at hrel
  · rw [ELXAxiom.isELXF1_iff]
    refine ⟨?_, by simp [β_f1], .existsSafe (.existsVar 0 0)⟩
    rw [ELXAxiom.isRangeRestricted_iff]
    simp [β_f1]
  · intro hf2
    rcases (ELXAxiom.isELXF2_iff.mp hf2).2 0 (.existsR 0 (.var 0))
        (by rw [ELXAxiom.subPos_mk]; exact ELXConcept.self_mem_subconcepts _) with
      ⟨X, hEq⟩ | hg
    · exact nomatch hEq
    · exact ELXConcept.not_isGround_var 0 ((ELXConcept.isGround_existsR_iff 0 _).mp hg)

end Papers.arxiv_2308_08252
