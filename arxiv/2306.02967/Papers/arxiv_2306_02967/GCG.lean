module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Synthesis
   of Distributed Protocols by Enumeration Modulo Isomorphisms", arXiv:2306.02967,
   https://arxiv.org/abs/2306.02967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02967.LTS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Generic Guess-Check-Generalize (GCG) Algorithm and Correctness

Formalization of Section 3.1 (Algorithm 1, `fig:newalgo`; Lemma `termination`; Theorem
`sounds-and-complete`) of Egolf & Tripakis, *Synthesis of Distributed Protocols by Enumeration
Modulo Isomorphisms* (`arXiv:2306.02967`).

## Main definitions

- `Papers.arxiv_2306_02967.IsProper`: proper generalizer (self-inclusion and
  correct-exclusion, `main.tex:414-415`).
- `Papers.arxiv_2306_02967.GCGState`, `GCGState.init`, `GCGState.pruned`: execution state of
  GCG tracking `Φ`, `Cand`, `Sol`, generalized candidates, and `Pruned`.
- `Papers.arxiv_2306_02967.GCGStep`, `GCGPartialRun`, `GCGCompleteRun`: operational semantics
  of Algorithm 1 (`gcg[Φ, ψ, γ]`, `main.tex:372-385`).
- `Papers.arxiv_2306_02967.IsSatOracle`, `execGCG`: terminating executable Algorithm 1 driven
  by an arbitrary valid SAT oracle.

## Main results

- `Papers.arxiv_2306_02967.gcg_step_bound`, `gcg_no_infinite_run`, `gcg_acc_init`
  (Lemma `termination`, `main.tex:419-423`): if `γ` is proper then `gcg[Φ, ψ, γ]` terminates.
- `Papers.arxiv_2306_02967.gcg_sound`, `gcg_complete`
  (Theorem `sounds-and-complete`, `main.tex:439-447`): `gcg[Φ, ψ, γ]` is sound, and if `γ` is
  proper then it is complete.
- `Papers.arxiv_2306_02967.execGCG_completeRun`, `execGCG_solves_completionEnum`: deterministic
  oracle-driven execution produces a complete run solving completion enumeration.
-/

public section

namespace Papers.arxiv_2306_02967

open Cslib.Logic.PL

universe u v

section GeneralizerAndState

variable {V : Type u} {M : Type v}

/-- A generalizer `γ` is *proper* (Section 3.1, `main.tex:414-415`) if for every bad valid
assignment `σ` (`σ ⊨ Φ₀` and `M_σ ⊭ ψ`):
1. *Self-inclusion*: `σ ⊨ γ(σ)`;
2. *Correct-exclusion*: no correct valid assignment `ρ` (`ρ ⊨ Φ₀` and `M_ρ ⊨ ψ`) satisfies
   `γ(σ)`. -/
def IsProper (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (γ : Asgn V → Proposition V) : Prop :=
  ∀ σ, Satisfies Φ₀ σ → ¬ ψ (model σ) →
    Satisfies (γ σ) σ ∧
    ∀ ρ, Satisfies Φ₀ ρ → ψ (model ρ) → ¬ Satisfies (γ σ) ρ

/-- Characterization of `IsProper`. -/
theorem isProper_iff (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (γ : Asgn V → Proposition V) :
    IsProper Φ₀ ψ model γ ↔
      ∀ σ, Satisfies Φ₀ σ → ¬ ψ (model σ) →
        Satisfies (γ σ) σ ∧
        ∀ ρ, Satisfies Φ₀ ρ → ψ (model ρ) → ¬ Satisfies (γ σ) ρ := by rfl

/-- Self-inclusion projection of `IsProper`. -/
theorem IsProper.self_inclusion {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (h : IsProper Φ₀ ψ model γ) {σ : Asgn V}
    (hΦ : Satisfies Φ₀ σ) (hψ : ¬ ψ (model σ)) :
    Satisfies (γ σ) σ :=
  (h σ hΦ hψ).1

/-- Correct-exclusion projection of `IsProper`. -/
theorem IsProper.correct_exclusion {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (h : IsProper Φ₀ ψ model γ) {σ ρ : Asgn V}
    (hΦσ : Satisfies Φ₀ σ) (hψσ : ¬ ψ (model σ))
    (hΦρ : Satisfies Φ₀ ρ) (hψρ : ψ (model ρ)) :
    ¬ Satisfies (γ σ) ρ :=
  (h σ hΦσ hψσ).2 ρ hΦρ hψρ

/-- Execution state of GCG (Algorithms 1 and 2): current formula `Φ`, candidates `Cand`,
returned solutions `Sol`, and bad candidates on which `Φ := Φ ∧ ¬γ(σ)` was invoked. -/
@[ext]
structure GCGState (V : Type u) : Type u where
  /-- Current syntactic constraint formula `Φ`. -/
  formula : Proposition V
  /-- Candidate assignments guessed so far (`Cand`). -/
  cand : Set (Asgn V)
  /-- Solution assignments returned so far (`Sol`). -/
  sol : Set (Asgn V)
  /-- Bad candidates `σ` for which `Φ := Φ ∧ ¬γ(σ)` was invoked. -/
  generalized : Set (Asgn V)

/-- Initial GCG state with initial constraint formula `Φ₀`. -/
def GCGState.init (Φ₀ : Proposition V) : GCGState V where
  formula := Φ₀
  cand := ∅
  sol := ∅
  generalized := ∅

/-- Initial formula projection of `GCGState.init`. -/
@[simp]
theorem GCGState.init_formula (Φ₀ : Proposition V) : (GCGState.init Φ₀).formula = Φ₀ := by rfl

/-- Initial candidate set projection of `GCGState.init`. -/
@[simp]
theorem GCGState.init_cand (Φ₀ : Proposition V) : (GCGState.init Φ₀).cand = ∅ := by rfl

/-- Initial solution set projection of `GCGState.init`. -/
@[simp]
theorem GCGState.init_sol (Φ₀ : Proposition V) : (GCGState.init Φ₀).sol = ∅ := by rfl

/-- Initial generalized set projection of `GCGState.init`. -/
@[simp]
theorem GCGState.init_generalized (Φ₀ : Proposition V) :
    (GCGState.init Φ₀).generalized = ∅ := by rfl

/-- The set `Pruned` of valid initial assignments excluded from the current formula `st.formula`
that were not returned as solutions (`main.tex:437, 615-645`). -/
def GCGState.pruned (Φ₀ : Proposition V) (st : GCGState V) : Set (Asgn V) :=
  { τ | Satisfies Φ₀ τ ∧ ¬ Satisfies st.formula τ ∧ τ ∉ st.sol }

/-- Membership characterization of `GCGState.pruned`. -/
theorem mem_pruned_iff (Φ₀ : Proposition V) (st : GCGState V) (τ : Asgn V) :
    τ ∈ st.pruned Φ₀ ↔ Satisfies Φ₀ τ ∧ ¬ Satisfies st.formula τ ∧ τ ∉ st.sol := Iff.rfl

/-- Initially no assignments have been pruned. -/
@[simp]
theorem GCGState.pruned_init (Φ₀ : Proposition V) :
    (GCGState.init Φ₀).pruned Φ₀ = ∅ := by
  ext τ
  simp [GCGState.pruned, GCGState.init]

/-- Number of Boolean assignments satisfying `φ` over a finite variable space `V`. -/
noncomputable def satCount [Fintype V] (φ : Proposition V) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : Asgn V ↦ Satisfies φ σ).card

/-- `satCount φ = 0` iff `φ` is unsatisfiable. -/
theorem satCount_eq_zero_iff [Fintype V] (φ : Proposition V) :
    satCount φ = 0 ↔ ¬ Satisfiable φ := by
  classical
  unfold satCount
  rw [satisfiable_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Excluding any formula `χ` satisfied by some model `σ` of `φ` strictly decreases
`satCount φ`. -/
theorem satCount_and_neg_lt [Fintype V] {φ χ : Proposition V} {σ : Asgn V}
    (hφ : Satisfies φ σ) (hχ : Satisfies χ σ) :
    satCount (Proposition.and φ (Proposition.neg χ)) < satCount φ := by
  classical
  unfold satCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro τ hτ
    rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ τ, ((satisfies_and_iff φ (Proposition.neg χ) τ).mp hτ.2).1⟩
  · intro heq
    have hmem : σ ∈ Finset.univ.filter (fun τ : Asgn V ↦ Satisfies φ τ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hφ⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact (satisfies_neg_iff χ σ).mp ((satisfies_and_iff φ (Proposition.neg χ) σ).mp hmem.2).2 hχ

/-- A valid SAT oracle returns `none` iff the input formula is unsatisfiable, and otherwise
returns a satisfying assignment (`main.tex:374, 568`). -/
def IsSatOracle (sat : Proposition V → Option (Asgn V)) : Prop :=
  ∀ φ, (sat φ = none ↔ ¬ Satisfiable φ) ∧ (∀ σ, sat φ = some σ → Satisfies φ σ)

/-- Characterization of `IsSatOracle`. -/
theorem isSatOracle_iff (sat : Proposition V → Option (Asgn V)) :
    IsSatOracle sat ↔
      ∀ φ, (sat φ = none ↔ ¬ Satisfiable φ) ∧ (∀ σ, sat φ = some σ → Satisfies φ σ) := by rfl

end GeneralizerAndState

section GenericGCG

variable {V : Type u} [Fintype V] {M : Type v}

/-- One loop iteration of Algorithm 1 (`gcg[Φ, ψ, γ]`, `main.tex:372-385`). -/
inductive GCGStep (ψ : M → Prop) (model : Asgn V → M) (γ : Asgn V → Proposition V) :
    GCGState V → GCGState V → Prop
  /-- Solution branch (lines 375–377): `M_σ ⊨ ψ`, return `σ`, and set `Φ := Φ ∧ ¬σ`. -/
  | sol {st : GCGState V} {σ : Asgn V}
      (hsat : Satisfies st.formula σ) (hψ : ψ (model σ)) :
      GCGStep ψ model γ st
        ⟨Proposition.and st.formula (Proposition.neg (exactFormula σ)),
         insert σ st.cand, insert σ st.sol, st.generalized⟩
  /-- Generalization branch (lines 379–380): `M_σ ⊭ ψ`, and set `Φ := Φ ∧ ¬γ(σ)`. -/
  | gen {st : GCGState V} {σ : Asgn V}
      (hsat : Satisfies st.formula σ) (hψ : ¬ ψ (model σ)) :
      GCGStep ψ model γ st
        ⟨Proposition.and st.formula (Proposition.neg (γ σ)),
         insert σ st.cand, st.sol, insert σ st.generalized⟩

/-- An `n`-step partial execution of Algorithm 1 starting from `GCGState.init Φ₀`. -/
inductive GCGPartialRun (Φ₀ : Proposition V) (ψ : M → Prop)
    (model : Asgn V → M) (γ : Asgn V → Proposition V) : ℕ → GCGState V → Prop
  /-- Zero-step partial run at the initial state. -/
  | zero : GCGPartialRun Φ₀ ψ model γ 0 (GCGState.init Φ₀)
  /-- Extend an `n`-step partial run by one iteration of `GCGStep`. -/
  | step {n : ℕ} {st st' : GCGState V}
      (hrun : GCGPartialRun Φ₀ ψ model γ n st)
      (hstep : GCGStep ψ model γ st st') :
      GCGPartialRun Φ₀ ψ model γ (n + 1) st'

/-- A complete (terminating) execution of Algorithm 1 ending in an unsatisfiable formula. -/
def GCGCompleteRun (Φ₀ : Proposition V) (ψ : M → Prop)
    (model : Asgn V → M) (γ : Asgn V → Proposition V) (st : GCGState V) : Prop :=
  (∃ n, GCGPartialRun Φ₀ ψ model γ n st) ∧ ¬ Satisfiable st.formula

/-- Every model of the current formula `st.formula` satisfies the initial constraint `Φ₀`. -/
theorem gcg_formula_imp_init {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGPartialRun Φ₀ ψ model γ n st) :
    ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ := by
  induction hrun with
  | zero => intro _ h; exact h
  | step _ hstep ih =>
    cases hstep with
    | sol _ _ =>
      intro τ hτ
      exact ih τ ((satisfies_and_iff _ _ τ).mp hτ).1
    | gen _ _ =>
      intro τ hτ
      exact ih τ ((satisfies_and_iff _ _ τ).mp hτ).1

/-- Every returned solution is a candidate: `Sol ⊆ Cand` (`main.tex:435`). -/
theorem gcg_sol_subset_cand {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGPartialRun Φ₀ ψ model γ n st) :
    st.sol ⊆ st.cand := by
  induction hrun with
  | zero => exact Set.Subset.refl ∅
  | step _ hstep ih =>
    cases hstep with
    | sol _ _ =>
      intro x hx
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (ih hx)
    | gen _ _ => exact ih.trans (Set.subset_insert _ _)

/-- Partial-run soundness: every solution returned so far satisfies `Φ₀` and `ψ`. -/
theorem gcg_sound_partial {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGPartialRun Φ₀ ψ model γ n st) :
    ∀ σ ∈ st.sol, Satisfies Φ₀ σ ∧ ψ (model σ) := by
  induction hrun with
  | zero => intro σ hσ; exact False.elim hσ
  | step hprev hstep ih =>
    cases hstep with
    | sol hsat hψ =>
      rintro σ (rfl | hmem)
      · exact ⟨gcg_formula_imp_init hprev σ hsat, hψ⟩
      · exact ih σ hmem
    | gen _ _ => exact ih

/-- Every generalized candidate satisfies `Φ₀` and violates `ψ`. -/
theorem gcg_generalized_spec {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGPartialRun Φ₀ ψ model γ n st) :
    ∀ σ ∈ st.generalized, Satisfies Φ₀ σ ∧ ¬ ψ (model σ) := by
  induction hrun with
  | zero => intro σ hσ; exact False.elim hσ
  | step hprev hstep ih =>
    cases hstep with
    | sol _ _ => exact ih
    | gen hsat hψ =>
      rintro σ (rfl | hmem)
      · exact ⟨gcg_formula_imp_init hprev σ hsat, hψ⟩
      · exact ih σ hmem

/-- Every valid assignment excluded from `st.formula` is either in `st.sol` or satisfied `γ(σ)`
for some generalized bad candidate `σ`. -/
theorem gcg_excluded_cases {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGPartialRun Φ₀ ψ model γ n st) {τ : Asgn V}
    (hΦ : Satisfies Φ₀ τ) (hnot : ¬ Satisfies st.formula τ) :
    τ ∈ st.sol ∨ ∃ σ ∈ st.generalized, Satisfies (γ σ) τ := by
  induction hrun with
  | zero => exact False.elim (hnot hΦ)
  | @step _ stPrev _ _ hstep ih =>
    cases hstep with
    | @sol σPrev _ _ =>
      by_cases hprev : Satisfies stPrev.formula τ
      · have hneg : ¬ Satisfies (Proposition.neg (exactFormula σPrev)) τ := fun hn ↦
          hnot ((satisfies_and_iff _ _ τ).mpr ⟨hprev, hn⟩)
        have hex : Satisfies (exactFormula σPrev) τ := by
          by_contra hne
          exact hneg ((satisfies_neg_iff _ τ).mpr hne)
        have heq : τ = σPrev := (satisfies_exactFormula_iff σPrev τ).mp hex
        exact Or.inl (heq ▸ Set.mem_insert σPrev stPrev.sol)
      · rcases ih hprev with hsol | ⟨σ, hgen, hsat⟩
        · exact Or.inl (Set.mem_insert_of_mem _ hsol)
        · exact Or.inr ⟨σ, hgen, hsat⟩
    | @gen σPrev _ _ =>
      by_cases hprev : Satisfies stPrev.formula τ
      · have hneg : ¬ Satisfies (Proposition.neg (γ σPrev)) τ := fun hn ↦
          hnot ((satisfies_and_iff _ _ τ).mpr ⟨hprev, hn⟩)
        have hγ : Satisfies (γ σPrev) τ := by
          by_contra hne
          exact hneg ((satisfies_neg_iff _ τ).mpr hne)
        exact Or.inr ⟨σPrev, Set.mem_insert σPrev stPrev.generalized, hγ⟩
      · rcases ih hprev with hsol | ⟨σ, hgen, hsat⟩
        · exact Or.inl hsol
        · exact Or.inr ⟨σ, Set.mem_insert_of_mem _ hgen, hsat⟩

/-- One step of Algorithm 1 with a proper generalizer strictly decreases `satCount`. -/
theorem gcg_step_satCount_lt {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) {st st' : GCGState V}
    (himp : ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ)
    (hstep : GCGStep ψ model γ st st') :
    satCount st'.formula < satCount st.formula := by
  cases hstep with
  | sol hsat _ =>
    exact satCount_and_neg_lt hsat ((satisfies_exactFormula_iff _ _).mpr rfl)
  | gen hsat hψ =>
    exact satCount_and_neg_lt hsat (hproper.self_inclusion (himp _ hsat) hψ)

/-- **Lemma `termination` (`main.tex:419-423`, quantitative bound)**:
If `γ` is proper, then every `n`-step partial run of `gcg[Φ₀, ψ, γ]` satisfies
`satCount st.formula + n ≤ satCount Φ₀`, so Algorithm 1 terminates in at most `satCount Φ₀`
iterations. -/
theorem gcg_step_bound {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) {n : ℕ} {st : GCGState V}
    (hrun : GCGPartialRun Φ₀ ψ model γ n st) :
    satCount st.formula + n ≤ satCount Φ₀ := by
  induction hrun with
  | zero => exact le_refl _
  | step hprev hstep ih =>
    have hlt := gcg_step_satCount_lt hproper (gcg_formula_imp_init hprev) hstep
    omega

/-- **Lemma `termination` (`main.tex:419-423`, non-existence of infinite runs)**:
If `γ` is proper, then `gcg[Φ₀, ψ, γ]` has no infinite execution. -/
theorem gcg_no_infinite_run {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) :
    ¬ ∃ run : ℕ → GCGState V,
        run 0 = GCGState.init Φ₀ ∧ ∀ n, GCGStep ψ model γ (run n) (run (n + 1)) := by
  rintro ⟨run, h0, hstep⟩
  have hpartial : ∀ n, GCGPartialRun Φ₀ ψ model γ n (run n) := by
    intro n
    induction n with
    | zero => simpa [h0] using GCGPartialRun.zero
    | succ k ih => exact GCGPartialRun.step ih (hstep k)
  have hbound := gcg_step_bound hproper (hpartial (satCount Φ₀ + 1))
  omega

/-- **Lemma `termination` (`main.tex:419-423`, well-founded accessibility)**:
If `γ` is proper, then `GCGState.init Φ₀` is accessible under the reverse step relation
restricted to states whose formula implies `Φ₀`. -/
theorem gcg_acc_init {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) :
    Acc (fun st' st ↦ (∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) ∧
      GCGStep ψ model γ st st') (GCGState.init Φ₀) := by
  have hacc : ∀ k (st : GCGState V), satCount st.formula = k →
      Acc (fun st' st ↦ (∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) ∧
        GCGStep ψ model γ st st') st := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro st hk
      refine Acc.intro st (fun st' ⟨himp, hstep⟩ ↦ ?_)
      have hlt : satCount st'.formula < k := hk ▸ gcg_step_satCount_lt hproper himp hstep
      exact ih (satCount st'.formula) hlt st' rfl
  exact hacc (satCount Φ₀) (GCGState.init Φ₀) rfl

/-- **Theorem `sounds-and-complete` Part (1) (`main.tex:439-442`)**:
`gcg[Φ₀, ψ, γ]` is sound: every `σ ∈ Sol` satisfies `Φ₀` and `M_σ ⊨ ψ` (without requiring
`γ` to be proper). -/
theorem gcg_sound {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V} {st : GCGState V}
    (hrun : GCGCompleteRun Φ₀ ψ model γ st) :
    ∀ σ ∈ st.sol, Satisfies Φ₀ σ ∧ ψ (model σ) := by
  rcases hrun with ⟨⟨_, hpart⟩, _⟩
  exact gcg_sound_partial hpart

/-- **Theorem `sounds-and-complete` Part (2) (`main.tex:443-445`)**:
If `γ` is proper, then `gcg[Φ₀, ψ, γ]` is complete: every `σ` satisfying `Φ₀` with `M_σ ⊨ ψ`
is returned in `Sol`. -/
theorem gcg_complete {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) {st : GCGState V}
    (hrun : GCGCompleteRun Φ₀ ψ model γ st) :
    ∀ σ, Satisfies Φ₀ σ → ψ (model σ) → σ ∈ st.sol := by
  rcases hrun with ⟨⟨_, hpart⟩, hunsat⟩
  intro ρ hΦρ hψρ
  have hnot : ¬ Satisfies st.formula ρ := fun h ↦ hunsat ((satisfiable_iff _).mpr ⟨ρ, h⟩)
  rcases gcg_excluded_cases hpart hΦρ hnot with hsol | ⟨σ, hgen, hγ⟩
  · exact hsol
  · obtain ⟨hΦσ, hψσ⟩ := gcg_generalized_spec hpart σ hgen
    exact False.elim (hproper.correct_exclusion hΦσ hψσ hΦρ hψρ hγ)

/-- Combined soundness and completeness characterization: `Sol = { σ | σ ⊨ Φ₀ ∧ M_σ ⊨ ψ }`. -/
theorem gcg_sol_eq {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) {st : GCGState V}
    (hrun : GCGCompleteRun Φ₀ ψ model γ st) :
    st.sol = { σ | Satisfies Φ₀ σ ∧ ψ (model σ) } := by
  ext σ
  exact ⟨gcg_sound hrun σ, fun ⟨hΦ, hψ⟩ ↦ gcg_complete hproper hrun σ hΦ hψ⟩

/-! ### Terminating Oracle-Driven Execution of Algorithm 1 -/

/-- Recursive loop body of Algorithm 1 driven by a valid SAT oracle, terminating by well-founded
recursion on `satCount st.formula`. -/
noncomputable def execGCGLoop (Φ₀ : Proposition V) (ψ : M → Prop)
    (model : Asgn V → M) (γ : Asgn V → Proposition V)
    (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat)
    (st : GCGState V) (himp : ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) :
    GCGState V := by
  classical
  match hres : sat st.formula with
  | none => exact st
  | some σ =>
    have hσ : Satisfies st.formula σ := (hsat st.formula).2 σ hres
    by_cases hψ : ψ (model σ)
    · let st' : GCGState V :=
        ⟨Proposition.and st.formula (Proposition.neg (exactFormula σ)),
         insert σ st.cand, insert σ st.sol, st.generalized⟩
      have _hlt : satCount st'.formula < satCount st.formula :=
        gcg_step_satCount_lt hproper himp (GCGStep.sol hσ hψ)
      exact execGCGLoop Φ₀ ψ model γ hproper sat hsat st' (fun τ hτ ↦
        himp τ ((satisfies_and_iff _ _ τ).mp hτ).1)
    · let st' : GCGState V :=
        ⟨Proposition.and st.formula (Proposition.neg (γ σ)),
         insert σ st.cand, st.sol, insert σ st.generalized⟩
      have _hlt : satCount st'.formula < satCount st.formula :=
        gcg_step_satCount_lt hproper himp (GCGStep.gen hσ hψ)
      exact execGCGLoop Φ₀ ψ model γ hproper sat hsat st' (fun τ hτ ↦
        himp τ ((satisfies_and_iff _ _ τ).mp hτ).1)
termination_by satCount st.formula

/-- Executable Algorithm 1 (`gcg[Φ₀, ψ, γ]`) starting from `GCGState.init Φ₀`. -/
noncomputable def execGCG (Φ₀ : Proposition V) (ψ : M → Prop)
    (model : Asgn V → M) (γ : Asgn V → Proposition V)
    (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat) : GCGState V :=
  execGCGLoop Φ₀ ψ model γ hproper sat hsat (GCGState.init Φ₀) (fun _ h ↦ h)

/-- Helper proving that `execGCGLoop` extends any partial run to a complete run. -/
private theorem execGCGLoop_completeRun (Φ₀ : Proposition V) (ψ : M → Prop)
    (model : Asgn V → M) (γ : Asgn V → Proposition V)
    (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat)
    (n : ℕ) (st : GCGState V) (hpart : GCGPartialRun Φ₀ ψ model γ n st)
    (himp : ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) :
    GCGCompleteRun Φ₀ ψ model γ (execGCGLoop Φ₀ ψ model γ hproper sat hsat st himp) := by
  classical
  unfold execGCGLoop
  split
  · rename_i hnone
    exact ⟨⟨n, hpart⟩, (hsat st.formula).1.mp hnone⟩
  · rename_i σ hsome
    have hσ : Satisfies st.formula σ := (hsat st.formula).2 σ hsome
    split
    · rename_i hψ
      have hstep : GCGStep ψ model γ st
          ⟨Proposition.and st.formula (Proposition.neg (exactFormula σ)),
           insert σ st.cand, insert σ st.sol, st.generalized⟩ := GCGStep.sol hσ hψ
      have _hlt := gcg_step_satCount_lt hproper himp hstep
      exact execGCGLoop_completeRun Φ₀ ψ model γ hproper sat hsat (n + 1) _
        (GCGPartialRun.step hpart hstep) _
    · rename_i hψ
      have hstep : GCGStep ψ model γ st
          ⟨Proposition.and st.formula (Proposition.neg (γ σ)),
           insert σ st.cand, st.sol, insert σ st.generalized⟩ := GCGStep.gen hσ hψ
      have _hlt := gcg_step_satCount_lt hproper himp hstep
      exact execGCGLoop_completeRun Φ₀ ψ model γ hproper sat hsat (n + 1) _
        (GCGPartialRun.step hpart hstep) _
termination_by satCount st.formula

/-- `execGCG` always terminates in a complete run of Algorithm 1. -/
theorem execGCG_completeRun (Φ₀ : Proposition V) (ψ : M → Prop)
    (model : Asgn V → M) (γ : Asgn V → Proposition V)
    (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat) :
    GCGCompleteRun Φ₀ ψ model γ (execGCG Φ₀ ψ model γ hproper sat hsat) :=
  execGCGLoop_completeRun Φ₀ ψ model γ hproper sat hsat 0 (GCGState.init Φ₀)
    GCGPartialRun.zero (fun _ h ↦ h)

/-- When instantiated on LTS completions with initial formula `completionFormula M₀ ∧ Φ_extra`,
a complete run of Algorithm 1 solves Problem 4 (`SolvesCompletionEnum`, `main.tex:350-353`). -/
theorem gcg_solves_completionEnum {Q L : Type*} [Fintype Q] [Fintype L]
    (M₀ : LabeledTransitionSystem Q L)
    (Φextra : Proposition (TransVar Q L))
    (ψ : LabeledTransitionSystem Q L → Prop)
    (γ : Asgn (TransVar Q L) → Proposition (TransVar Q L))
    (hproper : IsProper (Proposition.and (completionFormula M₀) Φextra) ψ
      (ltsOfAsgn M₀.start) γ)
    {st : GCGState (TransVar Q L)}
    (hrun : GCGCompleteRun (Proposition.and (completionFormula M₀) Φextra) ψ
      (ltsOfAsgn M₀.start) γ st) :
    SolvesCompletionEnum M₀ (ltsOfAsgn M₀.start '' st.sol)
      (fun M ↦ Satisfies Φextra (asgnOfLTS M)) ψ := by
  rw [solvesCompletionEnum_iff]
  ext M
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hΦ, hψ⟩ := gcg_sound hrun σ hσ
    obtain ⟨hcomp, hextra⟩ := (satisfies_and_iff _ _ σ).mp hΦ
    refine ⟨(satisfies_completionFormula_iff M₀ σ).mp hcomp, ?_, hψ⟩
    simpa only [asgnOfLTS_ltsOfAsgn] using hextra
  · rintro ⟨hcomp, hextra, hψ⟩
    have hstart : M.start = M₀.start := (isCompletion_iff M₀ M).mp hcomp |>.1
    refine ⟨asgnOfLTS M, ?_, ?_⟩
    · apply gcg_complete hproper hrun
      · rw [satisfies_and_iff]
        refine ⟨(satisfies_completionFormula_iff M₀ (asgnOfLTS M)).mpr ?_, hextra⟩
        rw [← hstart, ltsOfAsgn_asgnOfLTS]
        exact hcomp
      · rw [← hstart, ltsOfAsgn_asgnOfLTS]
        exact hψ
    · rw [← hstart, ltsOfAsgn_asgnOfLTS]

end GenericGCG

end Papers.arxiv_2306_02967
