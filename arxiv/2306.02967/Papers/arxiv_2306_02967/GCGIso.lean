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

public import Papers.arxiv_2306_02967.GCG

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# GCG Modulo Isomorphisms, Efficiency Properties, Equivalence Closure, and Permuters

Formalization of Sections 4.2–4.4 (Algorithm 2 `fig:newalgo2`, Properties 1–4, Theorem
`main.tex:628-630`, Theorem `invertible`, Theorems `thm_correctness`, `thm_properties123`,
`thm_property4`, and `thm_permuter`) of Egolf & Tripakis, *Synthesis of Distributed Protocols
by Enumeration Modulo Isomorphisms* (`arXiv:2306.02967`).

## Main definitions

- `Papers.arxiv_2306_02967.IsoInvariantFormula`, `IsoInvariantModelSpec`: standing
  isomorphism-invariance assumptions on `Φ₀` and `ψ` (`main.tex:543-550`).
- `Papers.arxiv_2306_02967.GCGIsoStep`, `GCGIsoPartialRun`, `GCGIsoCompleteRun`,
  `execGCGIso`: operational semantics and terminating oracle-driven execution of Algorithm 2
  (`gcg_≃[Φ, ψ, γ]`, `main.tex:566-579`).
- `Papers.arxiv_2306_02967.PropertySol`, `PropertyCand`, `PropertyGen`, `PropertyPru`:
  Properties 1–4 (`inv:sol`, `inv:cand`, `inv:gen`, `inv:pru`, `main.tex:586-645`).
- `Papers.arxiv_2306_02967.invGeneralizer`, `SubsumesModIso`, `EquivModIso`, `IsInvertible`,
  `IsInvertibleOnBad`: inverse generalizer and invertibility (`main.tex:652-665`).
- `Papers.arxiv_2306_02967.equivClosure`, `IsClosedUnderEquiv`: equivalence closure
  `γ^≃` (`main.tex:684-689`).
- `Papers.arxiv_2306_02967.IsPermuter`, `IsStrongPermuter`, `permuterClosure`: permuters `π`
  and `γ_π` (`main.tex:722-730`).

## Main results

- `Papers.arxiv_2306_02967.gcgIso_property_sol`: `gcg_≃` satisfies Property 1 regardless of
  the generalizer (`main.tex:596`).
- `Papers.arxiv_2306_02967.gcgIso_property_cand_of_gen`: Theorem (`main.tex:628-630`),
  Property 3 invariant implies Property 2.
- `Papers.arxiv_2306_02967.gcgIso_property_pru_of_gen`: Theorem `invertible`
  (`main.tex:667-670`), Property 3 invariant + invertibility implies Property 4 invariant.
- `Papers.arxiv_2306_02967.thm_correctness` (`main.tex:695-699`): soundness, termination, and
  completeness modulo isomorphisms for `gcg_≃[Φ, ψ, γ^≃]`.
- `Papers.arxiv_2306_02967.thm_properties123` (`main.tex:700-703`): Properties 1–3 for
  `gcg_≃[Φ, ψ, γ^≃]`.
- `Papers.arxiv_2306_02967.thm_property4` (`main.tex:704-708`): invertibility of `γ^≃` and
  Property 4 invariant for `gcg_≃[Φ, ψ, γ^≃]`.
- `Papers.arxiv_2306_02967.thm_permuter_correctness`, `thm_permuter_properties123`,
  `thm_permuter_property4_invariant`, `thm_permuter_invertibleOnBad`,
  `thm_permuter_invertible_of_strongPermuter`: Theorem `thm_permuter` (`main.tex:732-740`).
-/

public section

namespace Papers.arxiv_2306_02967

open Cslib.Logic.PL

universe u v

section StandingAssumptions

variable {V : Type u} {M : Type v}

/-- Standing assumption (`main.tex:550`): the equivalence classes of `eqv` partition `⟦Φ₀⟧`,
i.e., `Φ₀` is closed under `eqv`. -/
def IsoInvariantFormula (eqv : Asgn V → Asgn V → Prop) (Φ₀ : Proposition V) : Prop :=
  ∀ σ ρ, eqv σ ρ → (Satisfies Φ₀ σ ↔ Satisfies Φ₀ ρ)

/-- Standing assumption (`main.tex:543-544`): the semantic specification `ψ` is preserved by
`eqv`. -/
def IsoInvariantModelSpec (eqv : Asgn V → Asgn V → Prop) (ψ : M → Prop)
    (model : Asgn V → M) : Prop :=
  ∀ σ ρ, eqv σ ρ → (ψ (model σ) ↔ ψ (model ρ))

/-- Characterization of `IsoInvariantFormula`. -/
theorem isoInvariantFormula_iff (eqv : Asgn V → Asgn V → Prop) (Φ₀ : Proposition V) :
    IsoInvariantFormula eqv Φ₀ ↔ ∀ σ ρ, eqv σ ρ → (Satisfies Φ₀ σ ↔ Satisfies Φ₀ ρ) := by rfl

/-- Characterization of `IsoInvariantModelSpec`. -/
theorem isoInvariantModelSpec_iff (eqv : Asgn V → Asgn V → Prop) (ψ : M → Prop)
    (model : Asgn V → M) :
    IsoInvariantModelSpec eqv ψ model ↔ ∀ σ ρ, eqv σ ρ → (ψ (model σ) ↔ ψ (model ρ)) := by rfl

end StandingAssumptions

section AlgorithmTwo

variable {V : Type u} [Fintype V] {M : Type v}

/-- One loop iteration of Algorithm 2 (`gcg_≃[Φ, ψ, γ]`, `main.tex:566-579`). -/
inductive GCGIsoStep (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) :
    GCGState V → GCGState V → Prop
  /-- Solution branch (lines 569–571): `M_σ ⊨ ψ`, return `σ`, and set `Φ := Φ ∧ ¬[σ]`. -/
  | sol {st : GCGState V} {σ : Asgn V}
      (hsat : Satisfies st.formula σ) (hψ : ψ (model σ)) :
      GCGIsoStep ψ model eqv γ st
        ⟨Proposition.and st.formula (Proposition.neg (eqClassFormula eqv σ)),
         insert σ st.cand, insert σ st.sol, st.generalized⟩
  /-- Generalization branch (lines 573–574): `M_σ ⊭ ψ`, and set `Φ := Φ ∧ ¬γ(σ)`. -/
  | gen {st : GCGState V} {σ : Asgn V}
      (hsat : Satisfies st.formula σ) (hψ : ¬ ψ (model σ)) :
      GCGIsoStep ψ model eqv γ st
        ⟨Proposition.and st.formula (Proposition.neg (γ σ)),
         insert σ st.cand, st.sol, insert σ st.generalized⟩

/-- An `n`-step partial execution of Algorithm 2 starting from `GCGState.init Φ₀`. -/
inductive GCGIsoPartialRun (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) : ℕ → GCGState V → Prop
  /-- Zero-step partial run at the initial state. -/
  | zero : GCGIsoPartialRun Φ₀ ψ model eqv γ 0 (GCGState.init Φ₀)
  /-- Extend an `n`-step partial run by one iteration of `GCGIsoStep`. -/
  | step {n : ℕ} {st st' : GCGState V}
      (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st)
      (hstep : GCGIsoStep ψ model eqv γ st st') :
      GCGIsoPartialRun Φ₀ ψ model eqv γ (n + 1) st'

/-- A complete (terminating) execution of Algorithm 2 ending in an unsatisfiable formula. -/
def GCGIsoCompleteRun (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) (st : GCGState V) : Prop :=
  (∃ n, GCGIsoPartialRun Φ₀ ψ model eqv γ n st) ∧ ¬ Satisfiable st.formula

/-- Characterization of `GCGIsoCompleteRun`. -/
theorem gcgIsoCompleteRun_iff (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) (st : GCGState V) :
    GCGIsoCompleteRun Φ₀ ψ model eqv γ st ↔
      (∃ n, GCGIsoPartialRun Φ₀ ψ model eqv γ n st) ∧ ¬ Satisfiable st.formula := by rfl

/-- Every model of the current formula `st.formula` satisfies the initial constraint `Φ₀`. -/
theorem gcgIso_formula_imp_init {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ := by
  induction hrun with
  | zero => intro _ h; simpa only [GCGState.init_formula] using h
  | step _ hstep ih =>
    cases hstep with
    | sol _ _ =>
      intro τ hτ
      exact ih τ ((satisfies_and_iff _ _ τ).mp hτ).1
    | gen _ _ =>
      intro τ hτ
      exact ih τ ((satisfies_and_iff _ _ τ).mp hτ).1

/-- Every returned solution is a candidate: `Sol ⊆ Cand`. -/
theorem gcgIso_sol_subset_cand {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    st.sol ⊆ st.cand := by
  induction hrun with
  | zero => simp only [GCGState.init_sol, GCGState.init_cand, Set.Subset.refl]
  | step _ hstep ih =>
    cases hstep with
    | sol _ _ =>
      intro x hx
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (ih hx)
    | gen _ _ => exact ih.trans (Set.subset_insert _ _)

/-- Every candidate is either a returned solution or a generalized bad candidate. -/
theorem gcgIso_cand_eq_sol_union_generalized {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V}
    {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    st.cand = st.sol ∪ st.generalized := by
  induction hrun with
  | zero => simp only [GCGState.init_cand, GCGState.init_sol, GCGState.init_generalized,
      Set.empty_union]
  | step _ hstep ih =>
    cases hstep with
    | sol _ _ =>
      ext x
      simp [ih, or_assoc]
    | gen _ _ =>
      ext x
      simp only [Set.mem_insert_iff, Set.mem_union, ih]
      tauto

/-- Partial-run soundness of Algorithm 2: every returned solution satisfies `Φ₀` and `ψ`. -/
theorem gcgIso_sound_partial {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    ∀ σ ∈ st.sol, Satisfies Φ₀ σ ∧ ψ (model σ) := by
  induction hrun with
  | zero => intro _ h; simp only [GCGState.init_sol, Set.mem_empty_iff_false] at h
  | step hprev hstep ih =>
    cases hstep with
    | sol hsat hψ =>
      rintro σ (rfl | hmem)
      · exact ⟨gcgIso_formula_imp_init hprev σ hsat, hψ⟩
      · exact ih σ hmem
    | gen _ _ => exact ih

/-- Every generalized candidate in Algorithm 2 satisfies `Φ₀` and violates `ψ`. -/
theorem gcgIso_generalized_spec {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    ∀ σ ∈ st.generalized, Satisfies Φ₀ σ ∧ ¬ ψ (model σ) := by
  induction hrun with
  | zero => intro _ h; simp only [GCGState.init_generalized, Set.mem_empty_iff_false] at h
  | step hprev hstep ih =>
    cases hstep with
    | sol _ _ => exact ih
    | gen hsat hψ =>
      rintro σ (rfl | hmem)
      · exact ⟨gcgIso_formula_imp_init hprev σ hsat, hψ⟩
      · exact ih σ hmem

/-- Every assignment equivalent to a returned solution `s ∈ st.sol` is excluded from
`st.formula`. -/
theorem gcgIso_sol_eqClass_excluded {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    ∀ s ∈ st.sol, ∀ τ, eqv τ s → ¬ Satisfies st.formula τ := by
  induction hrun with
  | zero => intro _ h; simp only [GCGState.init_sol, Set.mem_empty_iff_false] at h
  | @step _ stPrev _ _ hstep ih =>
    cases hstep with
    | @sol σPrev _ _ =>
      rintro s (rfl | hmem) τ hτ hsat
      · have hneg := ((satisfies_and_iff _ _ τ).mp hsat).2
        exact (satisfies_neg_iff _ τ).mp hneg
          ((satisfies_eqClassFormula_iff eqv s τ).mpr hτ)
      · exact ih s hmem τ hτ ((satisfies_and_iff _ _ τ).mp hsat).1
    | gen _ _ =>
      intro s hmem τ hτ hsat
      exact ih s hmem τ hτ ((satisfies_and_iff _ _ τ).mp hsat).1

/-- Every assignment satisfying `γ(σ)` for a generalized candidate `σ ∈ st.generalized` is
excluded from `st.formula`. -/
theorem gcgIso_generalized_excluded {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    ∀ σ ∈ st.generalized, ∀ τ, Satisfies (γ σ) τ → ¬ Satisfies st.formula τ := by
  induction hrun with
  | zero => intro _ h; simp only [GCGState.init_generalized, Set.mem_empty_iff_false] at h
  | @step _ stPrev _ _ hstep ih =>
    cases hstep with
    | sol _ _ =>
      intro σ hmem τ hγ hsat
      exact ih σ hmem τ hγ ((satisfies_and_iff _ _ τ).mp hsat).1
    | @gen σPrev _ _ =>
      rintro σ (rfl | hmem) τ hγ hsat
      · have hneg := ((satisfies_and_iff _ _ τ).mp hsat).2
        exact (satisfies_neg_iff _ τ).mp hneg hγ
      · exact ih σ hmem τ hγ ((satisfies_and_iff _ _ τ).mp hsat).1

/-- Exact decomposition of excluded valid assignments in Algorithm 2: any `τ ⊨ Φ₀` excluded
from `st.formula` is either equivalent to some `σ ∈ st.sol` or satisfies `γ(σ)` for some
`σ ∈ st.generalized`. -/
theorem gcgIso_excluded_cases {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) {τ : Asgn V}
    (hΦ : Satisfies Φ₀ τ) (hnot : ¬ Satisfies st.formula τ) :
    (∃ σ ∈ st.sol, eqv τ σ) ∨ (∃ σ ∈ st.generalized, Satisfies (γ σ) τ) := by
  induction hrun with
  | zero =>
    rw [GCGState.init_formula] at hnot
    exact False.elim (hnot hΦ)
  | @step _ stPrev _ _ hstep ih =>
    cases hstep with
    | @sol σPrev _ _ =>
      by_cases hprev : Satisfies stPrev.formula τ
      · have hneg : ¬ Satisfies (Proposition.neg (eqClassFormula eqv σPrev)) τ := fun hn ↦
          hnot ((satisfies_and_iff _ _ τ).mpr ⟨hprev, hn⟩)
        have heq : Satisfies (eqClassFormula eqv σPrev) τ := by
          by_contra hne
          exact hneg ((satisfies_neg_iff _ τ).mpr hne)
        exact Or.inl ⟨σPrev, Set.mem_insert σPrev stPrev.sol,
          (satisfies_eqClassFormula_iff eqv σPrev τ).mp heq⟩
      · rcases ih hprev with ⟨σ, hsol, hτ⟩ | ⟨σ, hgen, hsat⟩
        · exact Or.inl ⟨σ, Set.mem_insert_of_mem _ hsol, hτ⟩
        · exact Or.inr ⟨σ, hgen, hsat⟩
    | @gen σPrev _ _ =>
      by_cases hprev : Satisfies stPrev.formula τ
      · have hneg : ¬ Satisfies (Proposition.neg (γ σPrev)) τ := fun hn ↦
          hnot ((satisfies_and_iff _ _ τ).mpr ⟨hprev, hn⟩)
        have hγ : Satisfies (γ σPrev) τ := by
          by_contra hne
          exact hneg ((satisfies_neg_iff _ τ).mpr hne)
        exact Or.inr ⟨σPrev, Set.mem_insert σPrev stPrev.generalized, hγ⟩
      · rcases ih hprev with ⟨σ, hsol, hτ⟩ | ⟨σ, hgen, hsat⟩
        · exact Or.inl ⟨σ, hsol, hτ⟩
        · exact Or.inr ⟨σ, Set.mem_insert_of_mem _ hgen, hsat⟩

/-- One step of Algorithm 2 with a reflexive equivalence and proper generalizer strictly
decreases `satCount`. -/
theorem gcgIso_step_satCount_lt {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) {st st' : GCGState V}
    (himp : ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ)
    (hstep : GCGIsoStep ψ model eqv γ st st') :
    satCount st'.formula < satCount st.formula := by
  cases hstep with
  | sol hsat _ =>
    exact satCount_and_neg_lt hsat ((satisfies_eqClassFormula_iff eqv _ _).mpr (heqv.refl _))
  | gen hsat hψ =>
    exact satCount_and_neg_lt hsat (hproper.self_inclusion (himp _ hsat) hψ)

/-- Step-count termination bound for Algorithm 2 with any proper generalizer. -/
theorem gcgIso_step_bound {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    satCount st.formula + n ≤ satCount Φ₀ := by
  induction hrun with
  | zero => simp only [GCGState.init_formula, add_zero, le_refl]
  | step hprev hstep ih =>
    have hlt := gcgIso_step_satCount_lt heqv hproper (gcgIso_formula_imp_init hprev) hstep
    omega

/-- Non-existence of infinite executions of Algorithm 2 with any proper generalizer. -/
theorem gcgIso_no_infinite_run {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) :
    ¬ ∃ run : ℕ → GCGState V,
        run 0 = GCGState.init Φ₀ ∧ ∀ n, GCGIsoStep ψ model eqv γ (run n) (run (n + 1)) := by
  rintro ⟨run, h0, hstep⟩
  have hpartial : ∀ n, GCGIsoPartialRun Φ₀ ψ model eqv γ n (run n) := by
    intro n
    induction n with
    | zero => simpa [h0] using GCGIsoPartialRun.zero
    | succ k ih => exact GCGIsoPartialRun.step ih (hstep k)
  have hbound := gcgIso_step_bound heqv hproper (hpartial (satCount Φ₀ + 1))
  omega

/-- Well-founded accessibility of `GCGState.init Φ₀` under Algorithm 2 with a proper
generalizer. -/
theorem gcgIso_acc_init {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) :
    Acc (fun st' st ↦ (∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) ∧
      GCGIsoStep ψ model eqv γ st st') (GCGState.init Φ₀) := by
  have hacc : ∀ k (st : GCGState V), satCount st.formula = k →
      Acc (fun st' st ↦ (∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) ∧
        GCGIsoStep ψ model eqv γ st st') st := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro st hk
      refine Acc.intro st (fun st' ⟨himp, hstep⟩ ↦ ?_)
      have hlt : satCount st'.formula < k :=
        hk ▸ gcgIso_step_satCount_lt heqv hproper himp hstep
      exact ih (satCount st'.formula) hlt st' rfl
  exact hacc (satCount Φ₀) (GCGState.init Φ₀) (by simp only [GCGState.init_formula])

/-- Soundness of Algorithm 2 (holds for any generalizer). -/
theorem gcgIso_sound {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V} {st : GCGState V}
    (hrun : GCGIsoCompleteRun Φ₀ ψ model eqv γ st) :
    ∀ σ ∈ st.sol, Satisfies Φ₀ σ ∧ ψ (model σ) := by
  rcases hrun with ⟨⟨_, hpart⟩, _⟩
  exact gcgIso_sound_partial hpart

/-- Completeness up to isomorphisms of Algorithm 2 for any proper generalizer: every correct
completion `ρ` has an equivalent representative `σ ∈ Sol`. -/
theorem gcgIso_complete_mod_iso {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) {st : GCGState V}
    (hrun : GCGIsoCompleteRun Φ₀ ψ model eqv γ st) :
    ∀ ρ, Satisfies Φ₀ ρ → ψ (model ρ) → ∃ σ ∈ st.sol, eqv ρ σ := by
  rcases hrun with ⟨⟨_, hpart⟩, hunsat⟩
  intro ρ hΦρ hψρ
  have hnot : ¬ Satisfies st.formula ρ := fun h ↦ hunsat ((satisfiable_iff _).mpr ⟨ρ, h⟩)
  rcases gcgIso_excluded_cases hpart hΦρ hnot with ⟨σ, hsol, heq⟩ | ⟨σ, hgen, hγ⟩
  · exact ⟨σ, hsol, heq⟩
  · obtain ⟨hΦσ, hψσ⟩ := gcgIso_generalized_spec hpart σ hgen
    exact False.elim (hproper.correct_exclusion hΦσ hψσ hΦρ hψρ hγ)

/-- Terminating oracle-driven recursive loop for Algorithm 2. -/
noncomputable def execGCGIsoLoop (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (heqv : Equivalence eqv)
    (γ : Asgn V → Proposition V) (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat)
    (st : GCGState V) (himp : ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) :
    GCGState V := by
  classical
  match hres : sat st.formula with
  | none => exact st
  | some σ =>
    have hσ : Satisfies st.formula σ := ((isSatOracle_iff sat).mp hsat st.formula).2 σ hres
    by_cases hψ : ψ (model σ)
    · let st' : GCGState V :=
        ⟨Proposition.and st.formula (Proposition.neg (eqClassFormula eqv σ)),
         insert σ st.cand, insert σ st.sol, st.generalized⟩
      have _hlt : satCount st'.formula < satCount st.formula :=
        gcgIso_step_satCount_lt heqv hproper himp (GCGIsoStep.sol hσ hψ)
      exact execGCGIsoLoop Φ₀ ψ model eqv heqv γ hproper sat hsat st' (fun τ hτ ↦
        himp τ ((satisfies_and_iff _ _ τ).mp hτ).1)
    · let st' : GCGState V :=
        ⟨Proposition.and st.formula (Proposition.neg (γ σ)),
         insert σ st.cand, st.sol, insert σ st.generalized⟩
      have _hlt : satCount st'.formula < satCount st.formula :=
        gcgIso_step_satCount_lt heqv hproper himp (GCGIsoStep.gen hσ hψ)
      exact execGCGIsoLoop Φ₀ ψ model eqv heqv γ hproper sat hsat st' (fun τ hτ ↦
        himp τ ((satisfies_and_iff _ _ τ).mp hτ).1)
termination_by satCount st.formula

/-- Executable Algorithm 2 (`gcg_≃[Φ₀, ψ, γ]`) driven by an arbitrary valid SAT oracle. -/
noncomputable def execGCGIso (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (heqv : Equivalence eqv)
    (γ : Asgn V → Proposition V) (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat) : GCGState V :=
  execGCGIsoLoop Φ₀ ψ model eqv heqv γ hproper sat hsat (GCGState.init Φ₀)
    (fun _ h ↦ by simpa only [GCGState.init_formula] using h)

/-- Helper proving `execGCGIsoLoop` extends any partial run to a complete run. -/
private theorem execGCGIsoLoop_completeRun (Φ₀ : Proposition V) (ψ : M → Prop)
    (model : Asgn V → M) (eqv : Asgn V → Asgn V → Prop) (heqv : Equivalence eqv)
    (γ : Asgn V → Proposition V) (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat)
    (n : ℕ) (st : GCGState V) (hpart : GCGIsoPartialRun Φ₀ ψ model eqv γ n st)
    (himp : ∀ τ, Satisfies st.formula τ → Satisfies Φ₀ τ) :
    GCGIsoCompleteRun Φ₀ ψ model eqv γ
      (execGCGIsoLoop Φ₀ ψ model eqv heqv γ hproper sat hsat st himp) := by
  classical
  unfold execGCGIsoLoop
  split
  · rename_i hnone
    exact ⟨⟨n, hpart⟩, ((isSatOracle_iff sat).mp hsat st.formula).1.mp hnone⟩
  · rename_i σ hsome
    have hσ : Satisfies st.formula σ := ((isSatOracle_iff sat).mp hsat st.formula).2 σ hsome
    split
    · rename_i hψ
      have hstep : GCGIsoStep ψ model eqv γ st
          ⟨Proposition.and st.formula (Proposition.neg (eqClassFormula eqv σ)),
           insert σ st.cand, insert σ st.sol, st.generalized⟩ := GCGIsoStep.sol hσ hψ
      have _hlt := gcgIso_step_satCount_lt heqv hproper himp hstep
      exact execGCGIsoLoop_completeRun Φ₀ ψ model eqv heqv γ hproper sat hsat (n + 1) _
        (GCGIsoPartialRun.step hpart hstep) _
    · rename_i hψ
      have hstep : GCGIsoStep ψ model eqv γ st
          ⟨Proposition.and st.formula (Proposition.neg (γ σ)),
           insert σ st.cand, st.sol, insert σ st.generalized⟩ := GCGIsoStep.gen hσ hψ
      have _hlt := gcgIso_step_satCount_lt heqv hproper himp hstep
      exact execGCGIsoLoop_completeRun Φ₀ ψ model eqv heqv γ hproper sat hsat (n + 1) _
        (GCGIsoPartialRun.step hpart hstep) _
termination_by satCount st.formula

/-- `execGCGIso` always terminates in a complete run of Algorithm 2. -/
theorem execGCGIso_completeRun (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (heqv : Equivalence eqv)
    (γ : Asgn V → Proposition V) (hproper : IsProper Φ₀ ψ model γ)
    (sat : Proposition V → Option (Asgn V)) (hsat : IsSatOracle sat) :
    GCGIsoCompleteRun Φ₀ ψ model eqv γ
      (execGCGIso Φ₀ ψ model eqv heqv γ hproper sat hsat) :=
  execGCGIsoLoop_completeRun Φ₀ ψ model eqv heqv γ hproper sat hsat 0 (GCGState.init Φ₀)
    GCGIsoPartialRun.zero (fun _ h ↦ by simpa only [GCGState.init_formula] using h)

end AlgorithmTwo

section EfficiencyProperties

variable {V : Type u} [Fintype V] {M : Type v}

/-- **Property 1 (`inv:sol`, `main.tex:586-591`)**: for every `σ ⊨ Φ₀`, `[σ] ∩ Sol` has at most
one element (0 or 1 elements). -/
def PropertySol (Φ₀ : Proposition V) (eqv : Asgn V → Asgn V → Prop) (st : GCGState V) : Prop :=
  ∀ σ, Satisfies Φ₀ σ → ({ τ | eqv τ σ } ∩ st.sol).Subsingleton

/-- **Property 2 (`inv:cand`, `main.tex:599-604`)**: for every `σ ⊨ Φ₀`, `[σ] ∩ Cand` has at
most one element (0 or 1 elements). -/
def PropertyCand (Φ₀ : Proposition V) (eqv : Asgn V → Asgn V → Prop) (st : GCGState V) : Prop :=
  ∀ σ, Satisfies Φ₀ σ → ({ τ | eqv τ σ } ∩ st.cand).Subsingleton

/-- **Property 3 (`inv:gen`, `main.tex:615-622`)**: whenever `gcg_≃` has invoked
`Φ := Φ ∧ ¬γ(σ)`, for every `ρ ≃ σ`, all valid assignments satisfying `γ(ρ)` lie in `Pruned`. -/
def PropertyGen (Φ₀ : Proposition V) (eqv : Asgn V → Asgn V → Prop)
    (γ : Asgn V → Proposition V) (st : GCGState V) : Prop :=
  ∀ σ ∈ st.generalized, ∀ ρ, eqv ρ σ → ∀ τ, Satisfies Φ₀ τ → Satisfies (γ ρ) τ →
    τ ∈ st.pruned Φ₀

/-- **Property 4 (`inv:pru`, `main.tex:638-645`)**: if `τ ∈ Pruned` and `τ' ≃ τ`, then
`τ' ∈ Pruned` or `τ' ∈ Sol`. -/
def PropertyPru (Φ₀ : Proposition V) (eqv : Asgn V → Asgn V → Prop) (st : GCGState V) : Prop :=
  ∀ τ ∈ st.pruned Φ₀, ∀ τ', eqv τ' τ → τ' ∈ st.pruned Φ₀ ∨ τ' ∈ st.sol

/-- Algorithm 2 maintains Property 3 (`inv:gen`) as an invariant across all partial runs. -/
def MaintainsPropertyGen (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) : Prop :=
  ∀ n st, GCGIsoPartialRun Φ₀ ψ model eqv γ n st → PropertyGen Φ₀ eqv γ st

/-- Algorithm 2 maintains Property 4 (`inv:pru`) as an invariant across all partial runs. -/
def MaintainsPropertyPru (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) : Prop :=
  ∀ n st, GCGIsoPartialRun Φ₀ ψ model eqv γ n st → PropertyPru Φ₀ eqv st

/-- Characterization of `MaintainsPropertyPru`. -/
theorem maintainsPropertyPru_iff (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) :
    MaintainsPropertyPru Φ₀ ψ model eqv γ ↔
      ∀ n st, GCGIsoPartialRun Φ₀ ψ model eqv γ n st → PropertyPru Φ₀ eqv st := by rfl

omit [Fintype V] in
/-- Cardinality characterization of Property 1: `|[σ] ∩ Sol| ≤ 1` (0 or 1 elements). -/
theorem propertySol_iff_ncard_le_one [Finite V] (Φ₀ : Proposition V)
    (eqv : Asgn V → Asgn V → Prop) (st : GCGState V) :
    PropertySol Φ₀ eqv st ↔
      ∀ σ, Satisfies Φ₀ σ → ({ τ | eqv τ σ } ∩ st.sol).ncard ≤ 1 := by
  unfold PropertySol
  constructor
  · intro h σ hσ
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mpr (fun ha hb ↦ h σ hσ ha hb)
  · intro h σ hσ _ ha _ hb
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (h σ hσ) ha hb

omit [Fintype V] in
/-- Cardinality characterization of Property 2: `|[σ] ∩ Cand| ≤ 1` (0 or 1 elements). -/
theorem propertyCand_iff_ncard_le_one [Finite V] (Φ₀ : Proposition V)
    (eqv : Asgn V → Asgn V → Prop) (st : GCGState V) :
    PropertyCand Φ₀ eqv st ↔
      ∀ σ, Satisfies Φ₀ σ → ({ τ | eqv τ σ } ∩ st.cand).ncard ≤ 1 := by
  unfold PropertyCand
  constructor
  · intro h σ hσ
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mpr (fun ha hb ↦ h σ hσ ha hb)
  · intro h σ hσ _ ha _ hb
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (h σ hσ) ha hb

omit [Fintype V] in
/-- Property 2 implies Property 1 whenever `Sol ⊆ Cand` (`main.tex:608`). -/
theorem propertyCand_imp_sol {Φ₀ : Proposition V} {eqv : Asgn V → Asgn V → Prop}
    {st : GCGState V} (hsub : st.sol ⊆ st.cand) (hcand : PropertyCand Φ₀ eqv st) :
    PropertySol Φ₀ eqv st := by
  intro σ hσ τ₁ h₁ τ₂ h₂
  exact hcand σ hσ ⟨h₁.1, hsub h₁.2⟩ ⟨h₂.1, hsub h₂.2⟩

/-- **Property 1 (`main.tex:596`)**: `gcg_≃[Φ₀, ψ, γ]` satisfies Property 1 (`inv:sol`) across
every partial (and complete) run, regardless of the generalizer `γ`. -/
theorem gcgIso_property_sol {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    PropertySol Φ₀ eqv st := by
  induction hrun with
  | zero =>
    intro _ _ _ h
    have hsol := h.2
    simp only [GCGState.init_sol, Set.mem_empty_iff_false] at hsol
  | step hprev hstep ih =>
    cases hstep with
    | sol hsat _ =>
      intro σ hσ τ₁ ⟨hτ₁eq, hτ₁mem⟩ τ₂ ⟨hτ₂eq, hτ₂mem⟩
      rcases hτ₁mem with rfl | hτ₁old <;> rcases hτ₂mem with rfl | hτ₂old
      · rfl
      · have hrel : eqv τ₁ τ₂ := heqv.trans hτ₁eq (heqv.symm hτ₂eq)
        exact False.elim (gcgIso_sol_eqClass_excluded hprev τ₂ hτ₂old τ₁ hrel hsat)
      · have hrel : eqv τ₂ τ₁ := heqv.trans hτ₂eq (heqv.symm hτ₁eq)
        exact False.elim (gcgIso_sol_eqClass_excluded hprev τ₁ hτ₁old τ₂ hrel hsat)
      · exact ih σ hσ ⟨hτ₁eq, hτ₁old⟩ ⟨hτ₂eq, hτ₂old⟩
    | gen _ _ => exact ih

/-- On LTS completion instances, any complete run of Algorithm 2 with a proper generalizer solves
Problem 5 (`SolvesCompletionEnumModIso`, `prob_completion_enumeration_iso`,
`main.tex:556-560`). -/
theorem gcgIso_solves_completionEnumModIso {Q L : Type*} [Fintype Q] [Fintype L]
    (M₀ : LabeledTransitionSystem Q L) (A : Set Q)
    (Φextra : Proposition (TransVar Q L))
    (ψ : LabeledTransitionSystem Q L → Prop)
    (γ : Asgn (TransVar Q L) → Proposition (TransVar Q L))
    (hproper : IsProper (Proposition.and (completionFormula M₀) Φextra) ψ
      (ltsOfAsgn M₀.start) γ)
    {st : GCGState (TransVar Q L)}
    (hrun : GCGIsoCompleteRun (Proposition.and (completionFormula M₀) Φextra) ψ
      (ltsOfAsgn M₀.start) (AsgnIso A) γ st) :
    SolvesCompletionEnumModIso M₀ A (ltsOfAsgn M₀.start '' st.sol)
      (fun M ↦ Satisfies Φextra (asgnOfLTS M)) ψ := by
  rw [solvesCompletionEnumModIso_iff]
  have heqv : Equivalence (AsgnIso (L := L) A) := asgnIso_equivalence A
  constructor
  · ext C
    constructor
    · rintro ⟨M, ⟨σ, hσ, rfl⟩, rfl⟩
      obtain ⟨hΦ, hψ⟩ := gcgIso_sound hrun σ hσ
      obtain ⟨hcomp, hextra⟩ := (satisfies_and_iff _ _ σ).mp hΦ
      refine ⟨ltsOfAsgn M₀.start σ, ⟨(satisfies_completionFormula_iff M₀ σ).mp hcomp, ?_, hψ⟩,
        rfl⟩
      simpa only [asgnOfLTS_ltsOfAsgn] using hextra
    · rintro ⟨M, ⟨hcomp, hextra, hψ⟩, rfl⟩
      have hstart : M.start = M₀.start := (isCompletion_iff M₀ M).mp hcomp |>.1
      have hΦ : Satisfies (Proposition.and (completionFormula M₀) Φextra) (asgnOfLTS M) := by
        rw [satisfies_and_iff]
        refine ⟨(satisfies_completionFormula_iff M₀ (asgnOfLTS M)).mpr ?_, hextra⟩
        rw [← hstart, ltsOfAsgn_asgnOfLTS]
        exact hcomp
      have hψ' : ψ (ltsOfAsgn M₀.start (asgnOfLTS M)) := by
        rw [← hstart, ltsOfAsgn_asgnOfLTS]
        exact hψ
      obtain ⟨σ, hσsol, hisoAsgn⟩ := gcgIso_complete_mod_iso hproper hrun (asgnOfLTS M) hΦ hψ'
      refine ⟨ltsOfAsgn M₀.start σ, ⟨σ, hσsol, rfl⟩, ?_⟩
      have hisoM : IsomorphicUpTo A M (ltsOfAsgn M₀.start σ) := by
        have h' := (asgnIso_iff_isomorphicUpTo A M₀.start (asgnOfLTS M) σ).mp hisoAsgn
        have hM : ltsOfAsgn M₀.start (asgnOfLTS M) = M := by
          rw [← hstart, ltsOfAsgn_asgnOfLTS]
        rwa [hM] at h'
      ext N
      rw [mem_isoClass_iff, mem_isoClass_iff]
      exact ⟨fun hN ↦ isomorphicUpTo_trans hN (isomorphicUpTo_symm hisoM),
        fun hN ↦ isomorphicUpTo_trans hN hisoM⟩
  · rintro M₁ ⟨σ₁, hσ₁, rfl⟩ M₂ ⟨σ₂, hσ₂, rfl⟩ hisoM
    have hisoAsgn : AsgnIso A σ₁ σ₂ :=
      (asgnIso_iff_isomorphicUpTo A M₀.start σ₁ σ₂).mpr hisoM
    have hΦ₁ : Satisfies (Proposition.and (completionFormula M₀) Φextra) σ₁ :=
      (gcgIso_sound hrun σ₁ hσ₁).1
    have hpsol : PropertySol (Proposition.and (completionFormula M₀) Φextra) (AsgnIso A) st :=
      gcgIso_property_sol heqv hrun.1.choose_spec
    have heqσ : σ₁ = σ₂ :=
      hpsol σ₁ hΦ₁ ⟨heqv.refl σ₁, hσ₁⟩ ⟨heqv.symm hisoAsgn, hσ₂⟩
    rw [heqσ]

/-- **Theorem (`main.tex:628-630`)**:
Suppose `γ` is proper (and `ψ` is isomorphism-invariant). If `gcg_≃[Φ₀, ψ, γ]` maintains
Property 3 (`inv:gen`) as an invariant, then it also maintains Property 2 (`inv:cand`). -/
theorem gcgIso_property_cand_of_gen {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} (hproper : IsProper Φ₀ ψ model γ)
    (hinv : MaintainsPropertyGen Φ₀ ψ model eqv γ)
    {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st) :
    PropertyCand Φ₀ eqv st := by
  have hno_prev_eqv : ∀ {k : ℕ} {stPrev : GCGState V} {σ : Asgn V},
      GCGIsoPartialRun Φ₀ ψ model eqv γ k stPrev →
      Satisfies stPrev.formula σ →
      ∀ τ ∈ stPrev.cand, ¬ eqv σ τ := by
    intro k stPrev σ hprev hsat τ hτ hrel
    have hcandEq := gcgIso_cand_eq_sol_union_generalized hprev
    rw [hcandEq] at hτ
    rcases hτ with hsol | hgen
    · exact gcgIso_sol_eqClass_excluded hprev τ hsol σ hrel hsat
    · obtain ⟨_, hnotψτ⟩ := gcgIso_generalized_spec hprev τ hgen
      have hΦσ : Satisfies Φ₀ σ := gcgIso_formula_imp_init hprev σ hsat
      have hnotψσ : ¬ ψ (model σ) := fun hψσ ↦ hnotψτ ((hψiso σ τ hrel).mp hψσ)
      have hself : Satisfies (γ σ) σ := hproper.self_inclusion hΦσ hnotψσ
      have hpruned : σ ∈ stPrev.pruned Φ₀ := hinv k stPrev hprev τ hgen σ hrel σ hΦσ hself
      exact ((mem_pruned_iff Φ₀ stPrev σ).mp hpruned).2.1 hsat
  induction hrun with
  | zero =>
    intro _ _ _ h
    have hcand := h.2
    simp only [GCGState.init_cand, Set.mem_empty_iff_false] at hcand
  | step hprev hstep ih =>
    cases hstep with
    | sol hsat _ =>
      intro σ hσ τ₁ ⟨hτ₁eq, hτ₁mem⟩ τ₂ ⟨hτ₂eq, hτ₂mem⟩
      rcases hτ₁mem with rfl | hτ₁old <;> rcases hτ₂mem with rfl | hτ₂old
      · rfl
      · exact False.elim (hno_prev_eqv hprev hsat τ₂ hτ₂old (heqv.trans hτ₁eq (heqv.symm hτ₂eq)))
      · exact False.elim (hno_prev_eqv hprev hsat τ₁ hτ₁old (heqv.trans hτ₂eq (heqv.symm hτ₁eq)))
      · exact ih σ hσ ⟨hτ₁eq, hτ₁old⟩ ⟨hτ₂eq, hτ₂old⟩
    | gen hsat _ =>
      intro σ hσ τ₁ ⟨hτ₁eq, hτ₁mem⟩ τ₂ ⟨hτ₂eq, hτ₂mem⟩
      rcases hτ₁mem with rfl | hτ₁old <;> rcases hτ₂mem with rfl | hτ₂old
      · rfl
      · exact False.elim (hno_prev_eqv hprev hsat τ₂ hτ₂old (heqv.trans hτ₁eq (heqv.symm hτ₂eq)))
      · exact False.elim (hno_prev_eqv hprev hsat τ₁ hτ₁old (heqv.trans hτ₂eq (heqv.symm hτ₁eq)))
      · exact ih σ hσ ⟨hτ₁eq, hτ₁old⟩ ⟨hτ₂eq, hτ₂old⟩

end EfficiencyProperties

section Invertibility

variable {V : Type u} [Fintype V] {M : Type v}

/-- The inverse generalizer `γ⁻¹(τ)` (`main.tex:655-656`): the propositional formula satisfied
by all assignments `σ` such that `τ ⊨ γ(σ)`. -/
noncomputable def invGeneralizer (γ : Asgn V → Proposition V) (τ : Asgn V) : Proposition V :=
  predFormula (fun σ ↦ Satisfies (γ σ) τ)

/-- Exact defining property of `γ⁻¹(τ)`: `σ ⊨ γ⁻¹(τ) ↔ τ ⊨ γ(σ)` (`main.tex:656`). -/
theorem satisfies_invGeneralizer_iff (γ : Asgn V → Proposition V) (τ σ : Asgn V) :
    Satisfies (invGeneralizer γ τ) σ ↔ Satisfies (γ σ) τ :=
  satisfies_predFormula_iff (fun σ ↦ Satisfies (γ σ) τ) σ

/-- Formula `φ` subsumes `φ'` up to isomorphism (`main.tex:658-660`). -/
def SubsumesModIso (eqv : Asgn V → Asgn V → Prop) (φ φ' : Proposition V) : Prop :=
  ∀ σ, Satisfies φ σ → ∃ σ', Satisfies φ' σ' ∧ eqv σ' σ

/-- Formulas `φ` and `φ'` are equivalent up to isomorphism (`main.tex:660`). -/
def EquivModIso (eqv : Asgn V → Asgn V → Prop) (φ φ' : Proposition V) : Prop :=
  SubsumesModIso eqv φ φ' ∧ SubsumesModIso eqv φ' φ

/-- A generalizer `γ` is *invertible* (`main.tex:662-664`) if for all `τ, τ' ⊨ Φ₀` with
`τ ≃ τ'`, `γ⁻¹(τ)` and `γ⁻¹(τ')` are equivalent up to isomorphism. -/
def IsInvertible (Φ₀ : Proposition V) (eqv : Asgn V → Asgn V → Prop)
    (γ : Asgn V → Proposition V) : Prop :=
  ∀ τ τ', Satisfies Φ₀ τ → Satisfies Φ₀ τ' → eqv τ τ' →
    EquivModIso eqv (invGeneralizer γ τ) (invGeneralizer γ τ')

/-- Characterization of `IsInvertible` directly in terms of `Satisfies (γ σ) τ`
(`main.tex:665`). -/
theorem isInvertible_iff {Φ₀ : Proposition V} {eqv : Asgn V → Asgn V → Prop}
    (heqv : Equivalence eqv) (γ : Asgn V → Proposition V) :
    IsInvertible Φ₀ eqv γ ↔
      ∀ τ τ', Satisfies Φ₀ τ → Satisfies Φ₀ τ' → eqv τ τ' →
        ∀ σ, Satisfies (γ σ) τ → ∃ σ', Satisfies (γ σ') τ' ∧ eqv σ' σ := by
  constructor
  · intro hinv τ τ' hτ hτ' heq σ hγ
    obtain ⟨σ', hγ', hrel⟩ := (hinv τ τ' hτ hτ' heq).1 σ
      ((satisfies_invGeneralizer_iff γ τ σ).mpr hγ)
    exact ⟨σ', (satisfies_invGeneralizer_iff γ τ' σ').mp hγ', hrel⟩
  · intro h τ τ' hτ hτ' heq
    refine ⟨?_, ?_⟩
    · intro σ hσ
      obtain ⟨σ', hγ', hrel⟩ :=
        h τ τ' hτ hτ' heq σ ((satisfies_invGeneralizer_iff γ τ σ).mp hσ)
      exact ⟨σ', (satisfies_invGeneralizer_iff γ τ' σ').mpr hγ', hrel⟩
    · intro σ hσ
      obtain ⟨σ', hγ', hrel⟩ :=
        h τ' τ hτ' hτ (heqv.symm heq) σ ((satisfies_invGeneralizer_iff γ τ' σ).mp hσ)
      exact ⟨σ', (satisfies_invGeneralizer_iff γ τ σ').mpr hγ', hrel⟩

/-- Invertibility restricted to bad valid completions `σ` (`σ ⊨ Φ₀` and `M_σ ⊭ ψ`), which is
the exact condition consumed in Theorem `invertible` and preserved by all permuters `γ_π`. -/
def IsInvertibleOnBad (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) : Prop :=
  ∀ τ τ', Satisfies Φ₀ τ → Satisfies Φ₀ τ' → eqv τ τ' →
    ∀ σ, Satisfies Φ₀ σ → ¬ ψ (model σ) → Satisfies (γ σ) τ →
      ∃ σ', Satisfies (γ σ') τ' ∧ eqv σ' σ

/-- Unconstrained invertibility implies bad-domain invertibility. -/
theorem IsInvertible.toOnBad {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    (hinv : IsInvertible Φ₀ eqv γ) :
    IsInvertibleOnBad Φ₀ ψ model eqv γ := by
  intro τ τ' hτ hτ' heq σ _ _ hγ
  exact (isInvertible_iff heqv γ).mp hinv τ τ' hτ hτ' heq σ hγ

/-- **Theorem `invertible` (bad-domain form, `main.tex:667-670`)**:
If `γ` is invertible on bad completions and a reachable state `st` of `gcg_≃[Φ₀, ψ, γ]`
satisfies Property 3 (`inv:gen`), then `st` satisfies Property 4 (`inv:pru`). -/
theorem gcgIso_property_pru_of_gen_onBad {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀)
    {γ : Asgn V → Proposition V} (hinv : IsInvertibleOnBad Φ₀ ψ model eqv γ)
    {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv γ n st)
    (hgen : PropertyGen Φ₀ eqv γ st) :
    PropertyPru Φ₀ eqv st := by
  intro τ hτ τ' hτ'
  obtain ⟨hΦτ, hnotSat, _⟩ := (mem_pruned_iff Φ₀ st τ).mp hτ
  have hΦτ' : Satisfies Φ₀ τ' := (hΦiso τ' τ hτ').mpr hΦτ
  rcases gcgIso_excluded_cases hrun hΦτ hnotSat with ⟨σ, hsol, hτσ⟩ | ⟨σ, hσgen, hγσ⟩
  · have hτ'σ : eqv τ' σ := heqv.trans hτ' hτσ
    have hnotSat' : ¬ Satisfies st.formula τ' :=
      gcgIso_sol_eqClass_excluded hrun σ hsol τ' hτ'σ
    by_cases hmem : τ' ∈ st.sol
    · exact Or.inr hmem
    · exact Or.inl ((mem_pruned_iff Φ₀ st τ').mpr ⟨hΦτ', hnotSat', hmem⟩)
  · obtain ⟨hΦσ, hnotψσ⟩ := gcgIso_generalized_spec hrun σ hσgen
    obtain ⟨σ', hγσ', hσ'σ⟩ := hinv τ τ' hΦτ hΦτ' (heqv.symm hτ') σ hΦσ hnotψσ hγσ
    exact Or.inl (hgen σ hσgen σ' hσ'σ τ' hΦτ' hγσ')

/-- **Theorem `invertible` (`main.tex:667-670`)**:
If `γ` is invertible and `gcg_≃[Φ₀, ψ, γ]` maintains Property 3 (`inv:gen`) as an invariant,
then `gcg_≃[Φ₀, ψ, γ]` also maintains Property 4 (`inv:pru`) as an invariant.
(Generalizes the paper statement by not requiring `IsProper`.) -/
theorem gcgIso_property_pru_of_gen {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀)
    {γ : Asgn V → Proposition V} (hinv : IsInvertible Φ₀ eqv γ)
    (hmaint : MaintainsPropertyGen Φ₀ ψ model eqv γ) :
    MaintainsPropertyPru Φ₀ ψ model eqv γ :=
  fun n st hrun ↦
    gcgIso_property_pru_of_gen_onBad heqv hΦiso (hinv.toOnBad heqv) hrun (hmaint n st hrun)

end Invertibility

section EquivalenceClosure

variable {V : Type u} [Fintype V] {M : Type v}

/-- The equivalence closure `γ^≃(ρ) := ⋁_{σ ∈ [ρ]} γ(σ)` (`main.tex:686-688`). -/
noncomputable def equivClosure (eqv : Asgn V → Asgn V → Prop)
    (γ : Asgn V → Proposition V) (ρ : Asgn V) : Proposition V := by
  classical
  exact bigOr (Finset.univ.filter fun σ : Asgn V ↦ eqv σ ρ) γ

/-- Satisfaction characterization of `equivClosure`. -/
theorem satisfies_equivClosure_iff (eqv : Asgn V → Asgn V → Prop)
    (γ : Asgn V → Proposition V) (ρ τ : Asgn V) :
    Satisfies (equivClosure eqv γ ρ) τ ↔ ∃ σ, eqv σ ρ ∧ Satisfies (γ σ) τ := by
  classical
  unfold equivClosure
  rw [satisfies_bigOr_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A generalizer `γ` is *closed under equivalence* if `γ(σ) ≡ γ^≃(σ)` for all `σ`
(`main.tex:689`). -/
def IsClosedUnderEquiv (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V) : Prop :=
  ∀ σ, FormulaEquiv (γ σ) (equivClosure eqv γ σ)

/-- Equivalent inputs yield semantically equivalent equivalence closures. -/
theorem equivClosure_congr_eqv {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (γ : Asgn V → Proposition V) {ρ₁ ρ₂ : Asgn V} (h : eqv ρ₁ ρ₂) :
    FormulaEquiv (equivClosure eqv γ ρ₁) (equivClosure eqv γ ρ₂) := by
  rw [formulaEquiv_iff]
  intro τ
  rw [satisfies_equivClosure_iff, satisfies_equivClosure_iff]
  exact ⟨fun ⟨σ, hσ, hsat⟩ ↦ ⟨σ, heqv.trans hσ h, hsat⟩,
    fun ⟨σ, hσ, hsat⟩ ↦ ⟨σ, heqv.trans hσ (heqv.symm h), hsat⟩⟩

/-- `equivClosure eqv γ` is closed under equivalence. -/
theorem equivClosure_isClosed {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (γ : Asgn V → Proposition V) :
    IsClosedUnderEquiv eqv (equivClosure eqv γ) := by
  intro ρ
  rw [formulaEquiv_iff]
  intro τ
  rw [satisfies_equivClosure_iff eqv (equivClosure eqv γ) ρ τ]
  constructor
  · intro h
    exact ⟨ρ, heqv.refl ρ, h⟩
  · rintro ⟨σ, hσ, hsat⟩
    exact ((equivClosure_congr_eqv heqv γ hσ).satisfies_iff τ).mp hsat

/-- Equivalence closure preserves properness (under standing iso-invariance of `Φ₀` and `ψ`). -/
theorem equivClosure_isProper {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} (hproper : IsProper Φ₀ ψ model γ) :
    IsProper Φ₀ ψ model (equivClosure eqv γ) := by
  rw [isProper_iff]
  intro ρ hΦρ hnotψρ
  refine ⟨?_, ?_⟩
  · rw [satisfies_equivClosure_iff]
    exact ⟨ρ, heqv.refl ρ, hproper.self_inclusion hΦρ hnotψρ⟩
  · intro τ hΦτ hψτ hsat
    rw [satisfies_equivClosure_iff] at hsat
    rcases hsat with ⟨σ, hσρ, hγσ⟩
    have hΦσ : Satisfies Φ₀ σ := (hΦiso σ ρ hσρ).mpr hΦρ
    have hnotψσ : ¬ ψ (model σ) := fun hψσ ↦ hnotψρ ((hψiso σ ρ hσρ).mp hψσ)
    exact hproper.correct_exclusion hΦσ hnotψσ hΦτ hψτ hγσ

/-- **Theorem `thm_correctness` (`main.tex:695-699`)**:
If `γ` is a proper generalizer (and `Φ₀, ψ` are isomorphism-invariant), then
`gcg_≃[Φ₀, ψ, γ^≃]` is:
1. sound (for every complete run),
2. terminating (no infinite run, and `n ≤ satCount Φ₀`),
3. complete up to isomorphisms (every correct completion has a representative in `Sol`). -/
theorem thm_correctness {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} (hproper : IsProper Φ₀ ψ model γ) :
    (∀ st, GCGIsoCompleteRun Φ₀ ψ model eqv (equivClosure eqv γ) st →
      ∀ σ ∈ st.sol, Satisfies Φ₀ σ ∧ ψ (model σ)) ∧
    (¬ ∃ run : ℕ → GCGState V, run 0 = GCGState.init Φ₀ ∧
      ∀ n, GCGIsoStep ψ model eqv (equivClosure eqv γ) (run n) (run (n + 1))) ∧
    (∀ st, GCGIsoCompleteRun Φ₀ ψ model eqv (equivClosure eqv γ) st →
      ∀ ρ, Satisfies Φ₀ ρ → ψ (model ρ) → ∃ σ ∈ st.sol, eqv ρ σ) := by
  have hclProper := equivClosure_isProper heqv hΦiso hψiso hproper
  exact ⟨fun _ hrun ↦ gcgIso_sound hrun,
    gcgIso_no_infinite_run heqv hclProper,
    fun _ hrun ↦ gcgIso_complete_mod_iso hclProper hrun⟩

/-- `gcg_≃[Φ₀, ψ, γ^≃]` maintains Property 3 (`inv:gen`) as an invariant. -/
theorem equivClosure_maintains_propertyGen {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} (hproper : IsProper Φ₀ ψ model γ) :
    MaintainsPropertyGen Φ₀ ψ model eqv (equivClosure eqv γ) := by
  have hclProper := equivClosure_isProper heqv hΦiso hψiso hproper
  intro n st hrun σ hσgen ρ hρσ τ hΦτ hγρ
  have hγσ : Satisfies (equivClosure eqv γ σ) τ :=
    ((equivClosure_congr_eqv heqv γ hρσ).satisfies_iff τ).mp hγρ
  have hnotSat : ¬ Satisfies st.formula τ :=
    gcgIso_generalized_excluded hrun σ hσgen τ hγσ
  have hnotSol : τ ∉ st.sol := by
    intro hτsol
    obtain ⟨hΦσ, hnotψσ⟩ := gcgIso_generalized_spec hrun σ hσgen
    obtain ⟨_, hψτ⟩ := gcgIso_sound_partial hrun τ hτsol
    exact hclProper.correct_exclusion hΦσ hnotψσ hΦτ hψτ hγσ
  exact (mem_pruned_iff Φ₀ st τ).mpr ⟨hΦτ, hnotSat, hnotSol⟩

/-- **Theorem `thm_properties123` (`main.tex:700-703`)**:
If `γ` is proper, then across every partial (and complete) run, `gcg_≃[Φ₀, ψ, γ^≃]` maintains:
1. Property 1 (`inv:sol`),
2. Property 2 (`inv:cand`),
3. Property 3 (`inv:gen`) as an invariant (both for `γ^≃` and hence for the base `γ`). -/
theorem thm_properties123 {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} (hproper : IsProper Φ₀ ψ model γ)
    {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv (equivClosure eqv γ) n st) :
    PropertySol Φ₀ eqv st ∧
    PropertyCand Φ₀ eqv st ∧
    PropertyGen Φ₀ eqv (equivClosure eqv γ) st ∧
    PropertyGen Φ₀ eqv γ st := by
  have hclProper := equivClosure_isProper heqv hΦiso hψiso hproper
  have hmaint := equivClosure_maintains_propertyGen heqv hΦiso hψiso hproper
  have hgenCl := hmaint n st hrun
  have hgenBase : PropertyGen Φ₀ eqv γ st := by
    intro σ hσgen ρ hρσ τ hΦτ hγρ
    apply hgenCl σ hσgen ρ hρσ τ hΦτ
    rw [satisfies_equivClosure_iff]
    exact ⟨ρ, heqv.refl ρ, hγρ⟩
  exact ⟨gcgIso_property_sol heqv hrun,
    gcgIso_property_cand_of_gen heqv hψiso hclProper hmaint hrun,
    hgenCl, hgenBase⟩

/-- **Theorem `thm_property4` Part (1) (`main.tex:704-706`)**:
If `γ` is invertible, then `γ^≃` is invertible. (Generalizes the paper statement by not
requiring `IsProper`.) -/
theorem equivClosure_isInvertible {Φ₀ : Proposition V} {eqv : Asgn V → Asgn V → Prop}
    (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    (hinv : IsInvertible Φ₀ eqv γ) :
    IsInvertible Φ₀ eqv (equivClosure eqv γ) := by
  rw [isInvertible_iff heqv]
  intro τ τ' hτ hτ' heq σ hsat
  rw [satisfies_equivClosure_iff] at hsat
  rcases hsat with ⟨ρ, hρσ, hγρ⟩
  obtain ⟨ρ', hγρ', hρ'ρ⟩ := (isInvertible_iff heqv γ).mp hinv τ τ' hτ hτ' heq ρ hγρ
  refine ⟨σ, ?_, heqv.refl σ⟩
  rw [satisfies_equivClosure_iff]
  exact ⟨ρ', heqv.trans hρ'ρ hρσ, hγρ'⟩

/-- Equivalence closure also preserves bad-domain invertibility. -/
theorem equivClosure_isInvertibleOnBad {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} (hinv : IsInvertibleOnBad Φ₀ ψ model eqv γ) :
    IsInvertibleOnBad Φ₀ ψ model eqv (equivClosure eqv γ) := by
  intro τ τ' hτ hτ' heq σ hΦσ hnotψσ hsat
  rw [satisfies_equivClosure_iff] at hsat
  rcases hsat with ⟨ρ, hρσ, hγρ⟩
  have hΦρ : Satisfies Φ₀ ρ := (hΦiso ρ σ hρσ).mpr hΦσ
  have hnotψρ : ¬ ψ (model ρ) := fun hψρ ↦ hnotψσ ((hψiso ρ σ hρσ).mp hψρ)
  obtain ⟨ρ', hγρ', hρ'ρ⟩ := hinv τ τ' hτ hτ' heq ρ hΦρ hnotψρ hγρ
  refine ⟨σ, ?_, heqv.refl σ⟩
  rw [satisfies_equivClosure_iff]
  exact ⟨ρ', heqv.trans hρ'ρ hρσ, hγρ'⟩

/-- **Theorem `thm_property4` (`main.tex:704-708`)**:
If `γ` is both proper and invertible, then:
1. `γ^≃` is invertible;
2. `gcg_≃[Φ₀, ψ, γ^≃]` maintains Property 4 (`inv:pru`) as an invariant. -/
theorem thm_property4 {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} (hproper : IsProper Φ₀ ψ model γ)
    (hinv : IsInvertible Φ₀ eqv γ) :
    IsInvertible Φ₀ eqv (equivClosure eqv γ) ∧
    MaintainsPropertyPru Φ₀ ψ model eqv (equivClosure eqv γ) := by
  have hclInv := equivClosure_isInvertible heqv hinv
  have hmaintGen := equivClosure_maintains_propertyGen heqv hΦiso hψiso hproper
  exact ⟨hclInv, gcgIso_property_pru_of_gen heqv hΦiso hclInv hmaintGen⟩

end EquivalenceClosure

section Permuters

variable {V : Type u} [Fintype V] {M : Type v}

/-- A *permuter* (`main.tex:724-727`) for `γ` is a function `π(ρ, φ)` such that for every
bad valid `ρ ⊨ Φ₀` (`M_ρ ⊭ ψ`) and every `σ ≃ ρ`, `π(ρ, γ(σ)) ≡ γ(ρ)`. -/
def IsPermuter (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V)
    (π : Asgn V → Proposition V → Proposition V) : Prop :=
  ∀ ρ, Satisfies Φ₀ ρ → ∀ σ, eqv σ ρ → ¬ ψ (model ρ) →
    FormulaEquiv (π ρ (γ σ)) (γ ρ)

/-- A *strong permuter* satisfies `π(ρ, γ(σ)) ≡ γ(ρ)` for all `ρ` and `σ ≃ ρ`, without
restricting to bad valid completions (fulfilled by the concrete syntactic permuter `permLTS`). -/
def IsStrongPermuter (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V)
    (π : Asgn V → Proposition V → Proposition V) : Prop :=
  ∀ ρ σ, eqv σ ρ → FormulaEquiv (π ρ (γ σ)) (γ ρ)

omit [Fintype V] in
/-- Characterization of `IsPermuter`. -/
theorem isPermuter_iff (Φ₀ : Proposition V) (ψ : M → Prop) (model : Asgn V → M)
    (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V)
    (π : Asgn V → Proposition V → Proposition V) :
    IsPermuter Φ₀ ψ model eqv γ π ↔
      ∀ ρ, Satisfies Φ₀ ρ → ∀ σ, eqv σ ρ → ¬ ψ (model ρ) →
        FormulaEquiv (π ρ (γ σ)) (γ ρ) := by rfl

omit [Fintype V] in
/-- Characterization of `IsStrongPermuter`. -/
theorem isStrongPermuter_iff (eqv : Asgn V → Asgn V → Prop) (γ : Asgn V → Proposition V)
    (π : Asgn V → Proposition V → Proposition V) :
    IsStrongPermuter eqv γ π ↔ ∀ ρ σ, eqv σ ρ → FormulaEquiv (π ρ (γ σ)) (γ ρ) := by rfl

omit [Fintype V] in
/-- Every strong permuter is a permuter in the sense of `main.tex:726`. -/
theorem IsStrongPermuter.toIsPermuter {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} {γ : Asgn V → Proposition V}
    {π : Asgn V → Proposition V → Proposition V} (h : IsStrongPermuter eqv γ π) :
    IsPermuter Φ₀ ψ model eqv γ π :=
  fun ρ _ σ hσ _ ↦ h ρ σ hσ

/-- The permuter-based equivalence closure `γ_π(ρ) := ⋁_{σ ∈ [ρ]} π(σ, γ(ρ))`
(`main.tex:729-730`). -/
noncomputable def permuterClosure (eqv : Asgn V → Asgn V → Prop)
    (γ : Asgn V → Proposition V) (π : Asgn V → Proposition V → Proposition V)
    (ρ : Asgn V) : Proposition V := by
  classical
  exact bigOr (Finset.univ.filter fun σ : Asgn V ↦ eqv σ ρ) (fun σ ↦ π σ (γ ρ))

/-- Satisfaction characterization of `permuterClosure`. -/
theorem satisfies_permuterClosure_iff (eqv : Asgn V → Asgn V → Prop)
    (γ : Asgn V → Proposition V) (π : Asgn V → Proposition V → Proposition V)
    (ρ τ : Asgn V) :
    Satisfies (permuterClosure eqv γ π ρ) τ ↔ ∃ σ, eqv σ ρ ∧ Satisfies (π σ (γ ρ)) τ := by
  classical
  unfold permuterClosure
  rw [satisfies_bigOr_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- On every bad valid completion `ρ` (`ρ ⊨ Φ₀`, `M_ρ ⊭ ψ`), `γ_π(ρ) ≡ γ^≃(ρ)`. -/
theorem permuterClosure_equiv_on_bad {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hperm : IsPermuter Φ₀ ψ model eqv γ π) {ρ : Asgn V}
    (hΦρ : Satisfies Φ₀ ρ) (hnotψρ : ¬ ψ (model ρ)) :
    FormulaEquiv (permuterClosure eqv γ π ρ) (equivClosure eqv γ ρ) := by
  rw [formulaEquiv_iff]
  intro τ
  rw [satisfies_permuterClosure_iff, satisfies_equivClosure_iff]
  constructor
  · rintro ⟨σ, hσρ, hπ⟩
    have hΦσ : Satisfies Φ₀ σ := (hΦiso σ ρ hσρ).mpr hΦρ
    have hnotψσ : ¬ ψ (model σ) := fun hψσ ↦ hnotψρ ((hψiso σ ρ hσρ).mp hψσ)
    exact ⟨σ, hσρ, ((hperm σ hΦσ ρ (heqv.symm hσρ) hnotψσ).satisfies_iff τ).mp hπ⟩
  · rintro ⟨σ, hσρ, hγ⟩
    have hΦσ : Satisfies Φ₀ σ := (hΦiso σ ρ hσρ).mpr hΦρ
    have hnotψσ : ¬ ψ (model σ) := fun hψσ ↦ hnotψρ ((hψiso σ ρ hσρ).mp hψσ)
    exact ⟨σ, hσρ, ((hperm σ hΦσ ρ (heqv.symm hσρ) hnotψσ).satisfies_iff τ).mpr hγ⟩

/-- For a strong permuter `π`, `γ_π(ρ) ≡ γ^≃(ρ)` holds for every assignment `ρ`. -/
theorem permuterClosure_equiv_all_of_strong {eqv : Asgn V → Asgn V → Prop}
    (heqv : Equivalence eqv) {γ : Asgn V → Proposition V}
    {π : Asgn V → Proposition V → Proposition V} (hperm : IsStrongPermuter eqv γ π)
    (ρ : Asgn V) :
    FormulaEquiv (permuterClosure eqv γ π ρ) (equivClosure eqv γ ρ) := by
  rw [formulaEquiv_iff]
  intro τ
  rw [satisfies_permuterClosure_iff, satisfies_equivClosure_iff]
  exact ⟨fun ⟨σ, hσρ, hπ⟩ ↦ ⟨σ, hσρ, ((hperm σ ρ (heqv.symm hσρ)).satisfies_iff τ).mp hπ⟩,
    fun ⟨σ, hσρ, hγ⟩ ↦ ⟨σ, hσρ, ((hperm σ ρ (heqv.symm hσρ)).satisfies_iff τ).mpr hγ⟩⟩

/-- `permuterClosure` preserves properness under `IsPermuter`. -/
theorem permuterClosure_isProper {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) (hperm : IsPermuter Φ₀ ψ model eqv γ π) :
    IsProper Φ₀ ψ model (permuterClosure eqv γ π) := by
  have hclProper := equivClosure_isProper heqv hΦiso hψiso hproper
  rw [isProper_iff]
  intro ρ hΦρ hnotψρ
  have heq := permuterClosure_equiv_on_bad heqv hΦiso hψiso hperm hΦρ hnotψρ
  refine ⟨(heq.satisfies_iff ρ).mpr (hclProper.self_inclusion hΦρ hnotψρ), ?_⟩
  intro τ hΦτ hψτ hsat
  exact hclProper.correct_exclusion hΦρ hnotψρ hΦτ hψτ ((heq.satisfies_iff τ).mp hsat)

/-- **Theorem `thm_permuter` (Correctness, `main.tex:732-736`)**:
Theorem `thm_correctness` holds for `gcg_≃[Φ₀, ψ, γ_π]`: it is sound, terminating, and
complete up to isomorphisms. -/
theorem thm_permuter_correctness {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) (hperm : IsPermuter Φ₀ ψ model eqv γ π) :
    (∀ st, GCGIsoCompleteRun Φ₀ ψ model eqv (permuterClosure eqv γ π) st →
      ∀ σ ∈ st.sol, Satisfies Φ₀ σ ∧ ψ (model σ)) ∧
    (¬ ∃ run : ℕ → GCGState V, run 0 = GCGState.init Φ₀ ∧
      ∀ n, GCGIsoStep ψ model eqv (permuterClosure eqv γ π) (run n) (run (n + 1))) ∧
    (∀ st, GCGIsoCompleteRun Φ₀ ψ model eqv (permuterClosure eqv γ π) st →
      ∀ ρ, Satisfies Φ₀ ρ → ψ (model ρ) → ∃ σ ∈ st.sol, eqv ρ σ) := by
  have hpProper := permuterClosure_isProper heqv hΦiso hψiso hproper hperm
  exact ⟨fun _ hrun ↦ gcgIso_sound hrun,
    gcgIso_no_infinite_run heqv hpProper,
    fun _ hrun ↦ gcgIso_complete_mod_iso hpProper hrun⟩

/-- `gcg_≃[Φ₀, ψ, γ_π]` maintains Property 3 (`inv:gen`) as an invariant. -/
theorem permuterClosure_maintains_propertyGen {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) (hperm : IsPermuter Φ₀ ψ model eqv γ π) :
    MaintainsPropertyGen Φ₀ ψ model eqv (permuterClosure eqv γ π) := by
  have hpProper := permuterClosure_isProper heqv hΦiso hψiso hproper hperm
  intro n st hrun σ hσgen ρ hρσ τ hΦτ hγρ
  obtain ⟨hΦσ, hnotψσ⟩ := gcgIso_generalized_spec hrun σ hσgen
  have hΦρ : Satisfies Φ₀ ρ := (hΦiso ρ σ hρσ).mpr hΦσ
  have hnotψρ : ¬ ψ (model ρ) := fun hψρ ↦ hnotψσ ((hψiso ρ σ hρσ).mp hψρ)
  have hγσ : Satisfies (permuterClosure eqv γ π σ) τ := by
    have h1 := ((permuterClosure_equiv_on_bad heqv hΦiso hψiso hperm hΦρ hnotψρ).satisfies_iff
      τ).mp hγρ
    have h2 := ((equivClosure_congr_eqv heqv γ hρσ).satisfies_iff τ).mp h1
    exact ((permuterClosure_equiv_on_bad heqv hΦiso hψiso hperm hΦσ hnotψσ).satisfies_iff
      τ).mpr h2
  have hnotSat : ¬ Satisfies st.formula τ :=
    gcgIso_generalized_excluded hrun σ hσgen τ hγσ
  have hnotSol : τ ∉ st.sol := by
    intro hτsol
    obtain ⟨_, hψτ⟩ := gcgIso_sound_partial hrun τ hτsol
    exact hpProper.correct_exclusion hΦσ hnotψσ hΦτ hψτ hγσ
  exact (mem_pruned_iff Φ₀ st τ).mpr ⟨hΦτ, hnotSat, hnotSol⟩

/-- **Theorem `thm_permuter` (Properties 1–3, `main.tex:732-736`)**:
Theorem `thm_properties123` holds for `gcg_≃[Φ₀, ψ, γ_π]`: it maintains Properties 1 and 2,
and maintains Property 3 (`inv:gen`) as an invariant. -/
theorem thm_permuter_properties123 {Φ₀ : Proposition V} {ψ : M → Prop} {model : Asgn V → M}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) (hperm : IsPermuter Φ₀ ψ model eqv γ π)
    {n : ℕ} {st : GCGState V}
    (hrun : GCGIsoPartialRun Φ₀ ψ model eqv (permuterClosure eqv γ π) n st) :
    PropertySol Φ₀ eqv st ∧
    PropertyCand Φ₀ eqv st ∧
    PropertyGen Φ₀ eqv (permuterClosure eqv γ π) st ∧
    PropertyGen Φ₀ eqv γ st := by
  have hpProper := permuterClosure_isProper heqv hΦiso hψiso hproper hperm
  have hmaint := permuterClosure_maintains_propertyGen heqv hΦiso hψiso hproper hperm
  have hgenP := hmaint n st hrun
  have hgenBase : PropertyGen Φ₀ eqv γ st := by
    intro σ hσgen ρ hρσ τ hΦτ hγρ
    obtain ⟨hΦσ, hnotψσ⟩ := gcgIso_generalized_spec hrun σ hσgen
    have hΦρ : Satisfies Φ₀ ρ := (hΦiso ρ σ hρσ).mpr hΦσ
    have hnotψρ : ¬ ψ (model ρ) := fun hψρ ↦ hnotψσ ((hψiso ρ σ hρσ).mp hψρ)
    apply hgenP σ hσgen ρ hρσ τ hΦτ
    rw [(permuterClosure_equiv_on_bad heqv hΦiso hψiso hperm hΦρ hnotψρ).satisfies_iff τ,
      satisfies_equivClosure_iff]
    exact ⟨ρ, heqv.refl ρ, hγρ⟩
  exact ⟨gcgIso_property_sol heqv hrun,
    gcgIso_property_cand_of_gen heqv hψiso hpProper hmaint hrun,
    hgenP, hgenBase⟩

/-- **Theorem `thm_permuter` (Bad-domain invertibility, sharp repair A)**:
Under `IsPermuter` (`main.tex:726`), `γ_π` is invertible on all bad valid completions. -/
theorem thm_permuter_invertibleOnBad {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hinv : IsInvertible Φ₀ eqv γ) (hperm : IsPermuter Φ₀ ψ model eqv γ π) :
    IsInvertibleOnBad Φ₀ ψ model eqv (permuterClosure eqv γ π) := by
  have hclInv := equivClosure_isInvertibleOnBad heqv hΦiso hψiso (hinv.toOnBad heqv)
  intro τ τ' hτ hτ' heq σ hΦσ hnotψσ hsat
  have hsatCl :=
    ((permuterClosure_equiv_on_bad heqv hΦiso hψiso hperm hΦσ hnotψσ).satisfies_iff τ).mp hsat
  obtain ⟨σ', hsatCl', hσ'σ⟩ := hclInv τ τ' hτ hτ' heq σ hΦσ hnotψσ hsatCl
  have hΦσ' : Satisfies Φ₀ σ' := (hΦiso σ' σ hσ'σ).mpr hΦσ
  have hnotψσ' : ¬ ψ (model σ') := fun hψσ' ↦ hnotψσ ((hψiso σ' σ hσ'σ).mp hψσ')
  exact ⟨σ',
    ((permuterClosure_equiv_on_bad heqv hΦiso hψiso hperm hΦσ' hnotψσ').satisfies_iff τ').mpr
      hsatCl',
    hσ'σ⟩

/-- **Theorem `thm_permuter` (Property 4 invariant, `main.tex:732-736`)**:
`gcg_≃[Φ₀, ψ, γ_π]` maintains Property 4 (`inv:pru`) as an invariant unconditionally under
`IsPermuter`. -/
theorem thm_permuter_property4_invariant {Φ₀ : Proposition V} {ψ : M → Prop}
    {model : Asgn V → M} {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    (hΦiso : IsoInvariantFormula eqv Φ₀) (hψiso : IsoInvariantModelSpec eqv ψ model)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hproper : IsProper Φ₀ ψ model γ) (hinv : IsInvertible Φ₀ eqv γ)
    (hperm : IsPermuter Φ₀ ψ model eqv γ π) :
    MaintainsPropertyPru Φ₀ ψ model eqv (permuterClosure eqv γ π) := by
  have hpInv := thm_permuter_invertibleOnBad heqv hΦiso hψiso hinv hperm
  have hmaint := permuterClosure_maintains_propertyGen heqv hΦiso hψiso hproper hperm
  exact fun n st hrun ↦ gcgIso_property_pru_of_gen_onBad heqv hΦiso hpInv hrun (hmaint n st hrun)

/-- **Theorem `thm_permuter` (Unconstrained invertibility under strong permuter, sharp
repair B)**: if `π` is a strong permuter (`π(ρ, γ(σ)) ≡ γ(ρ)` for all `ρ` and `σ ≃ ρ`), then
`γ_π` satisfies unconstrained invertibility (`thm_property4` Part 1). -/
theorem thm_permuter_invertible_of_strongPermuter {Φ₀ : Proposition V}
    {eqv : Asgn V → Asgn V → Prop} (heqv : Equivalence eqv)
    {γ : Asgn V → Proposition V} {π : Asgn V → Proposition V → Proposition V}
    (hinv : IsInvertible Φ₀ eqv γ) (hperm : IsStrongPermuter eqv γ π) :
    IsInvertible Φ₀ eqv (permuterClosure eqv γ π) := by
  have hclInv := equivClosure_isInvertible heqv hinv
  rw [isInvertible_iff heqv] at hclInv ⊢
  intro τ τ' hτ hτ' heq σ hsat
  have hsatCl := ((permuterClosure_equiv_all_of_strong heqv hperm σ).satisfies_iff τ).mp hsat
  obtain ⟨σ', hsatCl', hσ'σ⟩ := hclInv τ τ' hτ hτ' heq σ hsatCl
  exact ⟨σ', ((permuterClosure_equiv_all_of_strong heqv hperm σ').satisfies_iff τ').mpr hsatCl',
    hσ'σ⟩

end Permuters

end Papers.arxiv_2306_02967
