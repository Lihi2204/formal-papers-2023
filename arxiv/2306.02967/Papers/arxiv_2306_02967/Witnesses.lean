module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Synthesis
   of Distributed Protocols by Enumeration Modulo Isomorphisms", arXiv:2306.02967v1,
   https://arxiv.org/abs/2306.02967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02967.ConcreteLTS

import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Concrete Non-Degenerate Witnesses and Permuter Invertibility Counterexample

This module provides:
1. A formalization of the concrete 4-state LTS example from Section 4.4 (Figures 4–6),
   demonstrating syntactic formula permutation and establishing unconditional non-degenerate
   joint-hypothesis non-vacuity of the main theorems (`thm_correctness`, `thm_properties123`,
   `thm_property4`, `thm_permuter`, and `concrete_lts_permuter_full_correctness`) on a genuine
   multi-state LTS with both isomorphic correct completions and isomorphic violating completions.
2. A compiling counterexample (`thm_permuter_unconstrained_invertible_counterexample`) under
   standard Lean axioms showing that under the literal definitions of `γ⁻¹(τ)` (Section 4.3)
   and `IsPermuter` (Section 4.4, guarded by `M_ρ ⊭ ψ`), the unguarded proof step
   `∀ ρ, γ_π(ρ) ≡ γ^≃(ρ)` and unconstrained invertibility of `γ_π` (Theorem 6 Part 1 cited in
   Theorem 7) fail on a concrete 3-state LTS with a trace-safety specification and `γ_safe`,
   motivating the two sharp repairs proved in `GCGIso.lean` (`thm_permuter_invertibleOnBad` and
   `thm_permuter_invertible_of_strongPermuter`).

## Main results

- `Papers.arxiv_2306_02967.optExample_permuteFormula_eq`: verifies the exact syntactic
  formula permutation of Section 4.4.
- `Papers.arxiv_2306_02967.headline_joint_nonvacuity_witness`: unconditional non-degenerate
  intended-domain witness inhabiting all hypotheses of `concrete_lts_permuter_full_correctness`
  and `execGCGIso`.
- `Papers.arxiv_2306_02967.thm_permuter_unconstrained_invertible_counterexample`: compiling
  counterexample for unconstrained invertibility of `γ_π` under the guarded `IsPermuter`
  definition.
-/

public section

namespace Papers.arxiv_2306_02967

open Cslib
open Cslib.Automata
open Cslib.Logic.PL

section Section44ExampleAndNonVacuity

/-- Incomplete 4-state LTS `M₀` from Section 4.4 (`fig:opt-example`, `main.tex:753`), with
states `Q = Fin 4` (`p₀, p₁, p₂, p₃`), label `Unit` (`a`), initial state `{0}`, and empty
transition relation. -/
def optExampleM₀ : LabeledTransitionSystem (Fin 4) Unit where
  Tr _ _ _ := False
  start := {0}

/-- Default permutable states of `optExampleM₀` are `{1, 2, 3}` (all non-initial states). -/
theorem defaultPermutableStates_optExampleM₀ :
    defaultPermutableStates optExampleM₀ = { q : Fin 4 | q ≠ 0 } := by
  ext q
  rw [mem_defaultPermutableStates_iff]
  simp [optExampleM₀]

/-- The 3-cycle permutation `f` of Section 4.4 (`main.tex:755`): `p₀ ↦ p₀`, `p₁ ↦ p₃`,
`p₃ ↦ p₂`, `p₂ ↦ p₁`. -/
def optExamplePerm : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 2
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `optExamplePerm` fixes all states outside `defaultPermutableStates optExampleM₀`. -/
theorem optExamplePerm_isPermOn :
    IsPermOn (defaultPermutableStates optExampleM₀) optExamplePerm := by
  rw [isPermOn_iff, defaultPermutableStates_optExampleM₀]
  intro q hq
  have h0 : q = 0 := by
    by_contra hne
    exact hq hne
  subst h0
  rfl

/-- Generalization formula `γ(σ₁) = (p₀ ↪^a p₁) ∧ (p₁ ↪^a p₂) ∧ (p₂ ↪^a p₃)` from
Section 4.4 (`main.tex:758`, `fig:M1`). -/
def optExampleFormula1 : Proposition (TransVar (Fin 4) Unit) :=
  Proposition.and (Proposition.atom ⟨0, (), 1⟩)
    (Proposition.and (Proposition.atom ⟨1, (), 2⟩) (Proposition.atom ⟨2, (), 3⟩))

/-- Permuted generalization formula `γ(σ₂) = (p₀ ↪^a p₃) ∧ (p₃ ↪^a p₁) ∧ (p₁ ↪^a p₂)` from
Section 4.4 (`main.tex:762`, `fig:M2`). -/
def optExampleFormula2 : Proposition (TransVar (Fin 4) Unit) :=
  Proposition.and (Proposition.atom ⟨0, (), 3⟩)
    (Proposition.and (Proposition.atom ⟨3, (), 1⟩) (Proposition.atom ⟨1, (), 2⟩))

/-- Exact verification of Section 4.4 (`main.tex:758-762`): applying `optExamplePerm`
syntactically to `optExampleFormula1` yields `optExampleFormula2`. -/
theorem optExample_permuteFormula_eq :
    permuteFormula optExamplePerm optExampleFormula1 = optExampleFormula2 := by
  simp only [optExampleFormula1, optExampleFormula2, permuteFormula_and, permuteFormula_atom,
    permuteVar_mk]
  rfl

/-- Completion `σ₁` of `optExampleM₀` with transitions `p₀ → p₁ → p₂ → p₃`. -/
def optExampleAsgn1 : Asgn (TransVar (Fin 4) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 1⟩ ∨ v = ⟨1, (), 2⟩ ∨ v = ⟨2, (), 3⟩)

/-- Completion `σ₂ = f • σ₁` of `optExampleM₀` with transitions `p₀ → p₃ → p₁ → p₂`. -/
def optExampleAsgn2 : Asgn (TransVar (Fin 4) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 3⟩ ∨ v = ⟨3, (), 1⟩ ∨ v = ⟨1, (), 2⟩)

/-- `optExampleAsgn1` and `optExampleAsgn2` are distinct isomorphic completions of
`optExampleM₀`. -/
theorem optExampleAsgn1_iso_asgn2 :
    optExampleAsgn1 ≠ optExampleAsgn2 ∧
    AsgnIso (defaultPermutableStates optExampleM₀) optExampleAsgn1 optExampleAsgn2 := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h := congrFun heq ⟨0, (), 1⟩
    simp [optExampleAsgn1, optExampleAsgn2] at h
  · rw [asgnIso_iff]
    refine ⟨optExamplePerm, optExamplePerm_isPermOn, fun p a q ↦ ?_⟩
    cases a
    fin_cases p <;> fin_cases q <;> simp [optExampleAsgn1, optExampleAsgn2, optExamplePerm]

/-- Bad completion `β₁` of `optExampleM₀` with transitions `p₀ → p₁` and self-loop `p₁ → p₁`. -/
def optExampleBad1 : Asgn (TransVar (Fin 4) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 1⟩ ∨ v = ⟨1, (), 1⟩)

/-- Bad completion `β₂` of `optExampleM₀` with transitions `p₀ → p₃` and self-loop `p₃ → p₃`. -/
def optExampleBad2 : Asgn (TransVar (Fin 4) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 3⟩ ∨ v = ⟨3, (), 3⟩)

/-- A canonical valid SAT oracle over any variable type `V`. -/
noncomputable def canonicalSatOracle {V : Type*} :
    Proposition V → Option (Asgn V) := by
  classical
  exact fun φ ↦ if h : Satisfiable φ then some ((satisfiable_iff φ).mp h).choose else none

/-- `canonicalSatOracle` satisfies `IsSatOracle`. -/
theorem canonicalSatOracle_isSatOracle {V : Type*} :
    IsSatOracle (canonicalSatOracle (V := V)) := by
  classical
  rw [isSatOracle_iff]
  intro φ
  unfold canonicalSatOracle
  constructor
  · constructor
    · intro hnone hsat
      split_ifs at hnone
    · intro hnot
      split_ifs
      rfl
  · intro σ hsome
    split_ifs at hsome with hsat
    cases hsome
    exact ((satisfiable_iff φ).mp hsat).choose_spec

/-- **Joint intended-domain non-vacuity witness**: on the 4-state LTS `optExampleM₀` with
safety specification `traceLanguage M ⊆ ∅`, liveness bad states `B = {0}`, and `Φextra = ⊤`,
all hypotheses of `concrete_lts_permuter_full_correctness` are jointly satisfied, there exist
distinct isomorphic correct completions (`optExampleAsgn1 ≃ optExampleAsgn2`), distinct
isomorphic violating completions (`optExampleBad1 ≃ optExampleBad2`), and `execGCGIso`
terminates in a complete run solving `SolvesCompletionEnumModIso` while satisfying Properties
1–4. -/
theorem headline_joint_nonvacuity_witness :
    let A := defaultPermutableStates optExampleM₀
    let B : Set (Fin 4) := {0}
    let Φextra : Proposition (TransVar (Fin 4) Unit) := Proposition.verum
    let Φ₀ := Proposition.and (completionFormula optExampleM₀) Φextra
    let ψSafe : LabeledTransitionSystem (Fin 4) Unit → Prop := fun M ↦ traceLanguage M ⊆ ∅
    let ψ : LabeledTransitionSystem (Fin 4) Unit → Prop := fun M ↦ ψSafe M ∧ NoBadLasso B M
    let γ := gammaLTS optExampleM₀.start B
    let π := permLTS A γ
    let γπ := permuterClosure (AsgnIso A) γ π
    (Disjoint A B ∧
     IsoInvariantFormula (AsgnIso A) Φextra ∧
     IsoInvariantSpec A ψSafe ∧
     IsTraceMonotoneSpec ψSafe) ∧
    (optExampleAsgn1 ≠ optExampleAsgn2 ∧ AsgnIso A optExampleAsgn1 optExampleAsgn2 ∧
      Satisfies Φ₀ optExampleAsgn1 ∧ ψ (ltsOfAsgn optExampleM₀.start optExampleAsgn1)) ∧
    (optExampleBad1 ≠ optExampleBad2 ∧ AsgnIso A optExampleBad1 optExampleBad2 ∧
      Satisfies Φ₀ optExampleBad1 ∧ ¬ ψ (ltsOfAsgn optExampleM₀.start optExampleBad1)) ∧
    ∃ st, GCGIsoCompleteRun Φ₀ ψ (ltsOfAsgn optExampleM₀.start) (AsgnIso A) γπ st ∧
      SolvesCompletionEnumModIso optExampleM₀ A (ltsOfAsgn optExampleM₀.start '' st.sol)
        (fun M ↦ Satisfies Φextra (asgnOfLTS M)) ψ ∧
      PropertySol Φ₀ (AsgnIso A) st ∧ PropertyCand Φ₀ (AsgnIso A) st ∧
      PropertyGen Φ₀ (AsgnIso A) γπ st ∧ PropertyPru Φ₀ (AsgnIso A) st := by
  intro A B Φextra Φ₀ ψSafe ψ γ π γπ
  have hAB : Disjoint A B := disjoint_defaultPermutableStates_start optExampleM₀
  have hΦextraIso : IsoInvariantFormula (AsgnIso A) Φextra := by
    rw [isoInvariantFormula_iff]
    intro _ _ _
    simp only [Φextra, satisfies_verum_iff]
  have hψSafeIso : IsoInvariantSpec A ψSafe :=
    traceSpec_isoInvariant A (fun S ↦ S ⊆ ∅)
  have hψSafeMono : IsTraceMonotoneSpec ψSafe :=
    traceInclusion_isTraceMonotoneSpec ∅
  have hΦsat : ∀ σ : Asgn (TransVar (Fin 4) Unit), Satisfies Φ₀ σ := by
    intro σ
    rw [satisfies_and_iff]
    refine ⟨(satisfies_completionFormula_iff optExampleM₀ σ).mpr ?_, ?_⟩
    · rw [isCompletion_iff]
      exact ⟨ltsOfAsgn_start _ _, fun _ _ _ h ↦ False.elim h⟩
    · exact (satisfies_verum_iff σ).mpr trivial
  have hasgn1_good : ψ (ltsOfAsgn optExampleM₀.start optExampleAsgn1) := by
    have hnoRun : traceLanguage (ltsOfAsgn optExampleM₀.start optExampleAsgn1) ⊆ ∅ := by
      intro xs hxs
      rcases (mem_traceLanguage_iff _ xs).mp hxs with ⟨ss, hrun⟩
      have h0 : ss 0 = 0 := by simpa [ltsOfAsgn_start, optExampleM₀] using hrun.start
      have h1 : ss 1 = 1 := by
        have ht := (ltsOfAsgn_tr_iff _ _ _ _ _).mp (hrun.trans 0)
        rw [h0] at ht
        cases hx : xs 0
        rw [hx] at ht
        have hs := ss 1
        revert ht
        fin_cases hs <;> simp [optExampleAsgn1]
      have h2 : ss 2 = 2 := by
        have ht := (ltsOfAsgn_tr_iff _ _ _ _ _).mp (hrun.trans 1)
        rw [h1] at ht
        cases hx : xs 1
        rw [hx] at ht
        have hs := ss 2
        revert ht
        fin_cases hs <;> simp [optExampleAsgn1]
      have h3 : ss 3 = 3 := by
        have ht := (ltsOfAsgn_tr_iff _ _ _ _ _).mp (hrun.trans 2)
        rw [h2] at ht
        cases hx : xs 2
        rw [hx] at ht
        have hs := ss 3
        revert ht
        fin_cases hs <;> simp [optExampleAsgn1]
      have ht3 := (ltsOfAsgn_tr_iff _ _ _ _ _).mp (hrun.trans 3)
      rw [h3] at ht3
      cases hx : xs 3
      rw [hx] at ht3
      have hs := ss 4
      revert ht3
      fin_cases hs <;> simp [optExampleAsgn1]
    refine ⟨hnoRun, ?_⟩
    rw [noBadLasso_iff_no_infOcc_run]
    rintro ⟨xs, ss, hrun, _⟩
    exact hnoRun ((mem_traceLanguage_iff _ xs).mpr ⟨ss, hrun⟩)
  have hbad_iso : optExampleBad1 ≠ optExampleBad2 ∧ AsgnIso A optExampleBad1 optExampleBad2 := by
    refine ⟨?_, ?_⟩
    · intro heq
      have h := congrFun heq ⟨0, (), 1⟩
      simp [optExampleBad1, optExampleBad2] at h
    · rw [asgnIso_iff]
      refine ⟨optExamplePerm, optExamplePerm_isPermOn, fun p a q ↦ ?_⟩
      cases a
      fin_cases p <;> fin_cases q <;> simp [optExampleBad1, optExampleBad2, optExamplePerm]
  have hbad1_bad : ¬ ψ (ltsOfAsgn optExampleM₀.start optExampleBad1) := by
    intro ⟨hsafe, _⟩
    let xs : ωSequence Unit := ωSequence.mk (fun _ ↦ ())
    let ss : ωSequence (Fin 4) := ωSequence.mk (fun n ↦ if n = 0 then 0 else 1)
    have hrun : (ltsOfAsgn optExampleM₀.start optExampleBad1).Run xs ss := by
      refine ⟨by simp [ltsOfAsgn_start, optExampleM₀, ss], fun i ↦ ?_⟩
      rw [ltsOfAsgn_tr_iff]
      cases i with
      | zero => simp [optExampleBad1, ss, xs]
      | succ k => simp [optExampleBad1, ss, xs]
    exact hsafe ((mem_traceLanguage_iff _ xs).mpr ⟨ss, hrun⟩)
  have hfull := concrete_lts_permuter_full_correctness optExampleM₀ B Φextra ψSafe
    hAB hΦextraIso hψSafeIso hψSafeMono
  have heqv := asgnIso_equivalence (L := Unit) A
  have hΦiso : IsoInvariantFormula (AsgnIso A) Φ₀ := by
    rw [isoInvariantFormula_iff]
    intro σ ρ hiso
    rw [satisfies_and_iff, satisfies_and_iff]
    exact and_congr (completionFormula_isoInvariant optExampleM₀ hiso)
      ((isoInvariantFormula_iff _ _).mp hΦextraIso σ ρ hiso)
  have hψiso : IsoInvariantModelSpec (AsgnIso A) ψ (ltsOfAsgn optExampleM₀.start) := by
    rw [isoInvariantModelSpec_iff]
    intro σ ρ hiso
    have hM := (asgnIso_iff_isomorphicUpTo A optExampleM₀.start σ ρ).mp hiso
    have hAQ₀ : Disjoint A (ltsOfAsgn optExampleM₀.start σ).start := by
      simpa only [ltsOfAsgn_start] using disjoint_defaultPermutableStates_start optExampleM₀
    exact and_congr ((isoInvariantSpec_iff A ψSafe).mp hψSafeIso _ _ hAQ₀ hM)
      ((isoInvariantSpec_iff A (NoBadLasso B)).mp (noBadLasso_isoInvariant hAB) _ _ hAQ₀ hM)
  have hproper : IsProper Φ₀ ψ (ltsOfAsgn optExampleM₀.start) γ :=
    gammaLTS_isProper optExampleM₀.start B Φ₀ hψSafeMono
  have hequiv : IsEquivariantGeneralizer A γ :=
    gammaLTS_isEquivariant (disjoint_defaultPermutableStates_start optExampleM₀) hAB
  have hperm : IsPermuter Φ₀ ψ (ltsOfAsgn optExampleM₀.start) (AsgnIso A) γ π :=
    (permLTS_isStrongPermuter A hequiv).toIsPermuter
  have hpProper : IsProper Φ₀ ψ (ltsOfAsgn optExampleM₀.start) γπ :=
    permuterClosure_isProper heqv hΦiso hψiso hproper hperm
  let stFinal := execGCGIso Φ₀ ψ (ltsOfAsgn optExampleM₀.start) (AsgnIso A) heqv γπ hpProper
    canonicalSatOracle canonicalSatOracle_isSatOracle
  have hcompRun : GCGIsoCompleteRun Φ₀ ψ (ltsOfAsgn optExampleM₀.start) (AsgnIso A) γπ stFinal :=
    execGCGIso_completeRun Φ₀ ψ (ltsOfAsgn optExampleM₀.start) (AsgnIso A) heqv γπ hpProper
      canonicalSatOracle canonicalSatOracle_isSatOracle
  obtain ⟨⟨n, hpart⟩, _⟩ := (gcgIsoCompleteRun_iff _ _ _ _ _ _).mp hcompRun
  have hprops := hfull.2.2.1 n stFinal hpart
  refine ⟨⟨hAB, hΦextraIso, hψSafeIso, hψSafeMono⟩,
    ⟨optExampleAsgn1_iso_asgn2.1, optExampleAsgn1_iso_asgn2.2, hΦsat optExampleAsgn1, hasgn1_good⟩,
    ⟨hbad_iso.1, hbad_iso.2, hΦsat optExampleBad1, hbad1_bad⟩,
    stFinal, hcompRun, hfull.1 stFinal hcompRun, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2⟩

end Section44ExampleAndNonVacuity

section Case1Counterexample

/-- Concrete 3-state incomplete LTS `M₀` with states `Fin 3`, initial state `{0}`, empty
transition relation, and default permutable states `A = {1, 2}`. -/
def counterexM₀ : LabeledTransitionSystem (Fin 3) Unit where
  Tr _ _ _ := False
  start := {0}

/-- Default permutable states of `counterexM₀` are `{1, 2}`. -/
theorem defaultPermutableStates_counterexM₀ :
    defaultPermutableStates counterexM₀ = { q : Fin 3 | q ≠ 0 } := by
  ext q
  rw [mem_defaultPermutableStates_iff]
  simp [counterexM₀]

/-- Transposition swapping states `1` and `2` in `Fin 3`, fixing initial state `0`. -/
def counterexSwap : Equiv.Perm (Fin 3) where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `counterexSwap` is supported on `defaultPermutableStates counterexM₀`. -/
theorem counterexSwap_isPermOn :
    IsPermOn (defaultPermutableStates counterexM₀) counterexSwap := by
  rw [isPermOn_iff, defaultPermutableStates_counterexM₀]
  intro q hq
  have h0 : q = 0 := by
    by_contra hne
    exact hq hne
  subst h0
  rfl

/-- Good completion `ρ₁`: single transition `0 → 1`. -/
def counterexRho1 : Asgn (TransVar (Fin 3) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 1⟩)

/-- Good completion `ρ₂`: single transition `0 → 2` (isomorphic to `ρ₁` via `counterexSwap`). -/
def counterexRho2 : Asgn (TransVar (Fin 3) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 2⟩)

/-- Bad completion `τ₁`: transitions `0 → 1` and `1 → 1`. -/
def counterexTau1 : Asgn (TransVar (Fin 3) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 1⟩ ∨ v = ⟨1, (), 1⟩)

/-- Bad completion `τ₂`: transitions `0 → 2` and `2 → 2` (isomorphic to `τ₁`). -/
def counterexTau2 : Asgn (TransVar (Fin 3) Unit) :=
  fun v ↦ decide (v = ⟨0, (), 2⟩ ∨ v = ⟨2, (), 2⟩)

/-- Safety trace-inclusion specification `ψ(M) := ⟦M⟧ ⊆ ∅` (no infinite traces). -/
def counterexSpec (M : LabeledTransitionSystem (Fin 3) Unit) : Prop :=
  traceLanguage M ⊆ ∅

/-- Permuter agreeing with `permLTS` on all bad completions (`M_ρ ⊭ ψ`), and mapping `ρ₁` to
`exactFormula τ₁` and all other good completions to `⊥`. -/
noncomputable def counterexPerm :
    Asgn (TransVar (Fin 3) Unit) → Proposition (TransVar (Fin 3) Unit) →
      Proposition (TransVar (Fin 3) Unit) := by
  classical
  exact fun ρ φ ↦
    if counterexSpec (ltsOfAsgn counterexM₀.start ρ) then
      if ρ = counterexRho1 then exactFormula counterexTau1 else Proposition.falsum
    else
      permLTS (defaultPermutableStates counterexM₀) gammaSafe ρ φ

/-- **Counterexample to Unconstrained Invertibility in Theorem 7**:
On the 3-state LTS `counterexM₀` with `A = {1, 2}`, `Φ₀ = completionFormula counterexM₀`,
trace-safety specification `counterexSpec`, and base generalizer `gammaSafe`, all standing and
local hypotheses of Theorem 7 hold (`Equivalence`, `IsoInvariantFormula`,
`IsoInvariantModelSpec`, `IsProper`, `IsInvertible`, `IsPermuter`), yet:
1. the unguarded proof step `γ_π(ρ) ≡ γ^≃(ρ)` fails at the good completion `ρ₁`, and
2. unconstrained invertibility `IsInvertible Φ₀ (AsgnIso A) γ_π` (Theorem 6 Part 1 cited in
   Theorem 7) does not hold.

Sharp repairs `thm_permuter_invertibleOnBad` and `thm_permuter_invertible_of_strongPermuter`
(together with unconditional `thm_permuter_correctness`, `thm_permuter_properties123`, and
`thm_permuter_property4_invariant`) are proved in `GCGIso.lean`. -/
theorem thm_permuter_unconstrained_invertible_counterexample :
    let A := defaultPermutableStates counterexM₀
    let Φ₀ := completionFormula counterexM₀
    let γ := gammaSafe (Q := Fin 3) (L := Unit)
    let γπ := permuterClosure (AsgnIso A) γ counterexPerm
    Equivalence (AsgnIso (L := Unit) A) ∧
    IsoInvariantFormula (AsgnIso A) Φ₀ ∧
    IsoInvariantModelSpec (AsgnIso A) counterexSpec (ltsOfAsgn counterexM₀.start) ∧
    IsProper Φ₀ counterexSpec (ltsOfAsgn counterexM₀.start) γ ∧
    IsInvertible Φ₀ (AsgnIso A) γ ∧
    IsPermuter Φ₀ counterexSpec (ltsOfAsgn counterexM₀.start) (AsgnIso A) γ counterexPerm ∧
    ¬ FormulaEquiv (γπ counterexRho1) (equivClosure (AsgnIso A) γ counterexRho1) ∧
    ¬ IsInvertible Φ₀ (AsgnIso A) γπ := by
  classical
  intro A Φ₀ γ γπ
  have heqv : Equivalence (AsgnIso (L := Unit) A) := asgnIso_equivalence A
  have hΦall : ∀ σ : Asgn (TransVar (Fin 3) Unit), Satisfies Φ₀ σ := by
    intro σ
    rw [satisfies_completionFormula_iff, isCompletion_iff]
    exact ⟨ltsOfAsgn_start _ _, fun _ _ _ h ↦ False.elim h⟩
  have hΦiso : IsoInvariantFormula (AsgnIso A) Φ₀ := by
    rw [isoInvariantFormula_iff]
    intro σ ρ _
    exact ⟨fun _ ↦ hΦall ρ, fun _ ↦ hΦall σ⟩
  have hψiso : IsoInvariantModelSpec (AsgnIso A) counterexSpec (ltsOfAsgn counterexM₀.start) := by
    rw [isoInvariantModelSpec_iff]
    intro σ ρ hiso
    have hM := (asgnIso_iff_isomorphicUpTo A counterexM₀.start σ ρ).mp hiso
    have hAQ₀ : Disjoint A (ltsOfAsgn counterexM₀.start σ).start := by
      simpa only [ltsOfAsgn_start] using disjoint_defaultPermutableStates_start counterexM₀
    exact (isoInvariantSpec_iff A counterexSpec).mp
      (traceSpec_isoInvariant A (fun S ↦ S ⊆ ∅)) _ _ hAQ₀ hM
  have hproper : IsProper Φ₀ counterexSpec (ltsOfAsgn counterexM₀.start) γ :=
    gammaSafe_isProper counterexM₀.start Φ₀ (traceInclusion_isTraceMonotoneSpec ∅)
  have hinv : IsInvertible Φ₀ (AsgnIso A) γ := gammaSafe_isInvertible A Φ₀
  have hperm :
      IsPermuter Φ₀ counterexSpec (ltsOfAsgn counterexM₀.start) (AsgnIso A) γ counterexPerm := by
    rw [isPermuter_iff]
    intro ρ _ σ hiso hnotψ
    have hstrong := permLTS_isStrongPermuter A (gammaSafe_isEquivariant (Q := Fin 3) (L := Unit) A)
    have hEq : counterexPerm ρ (γ σ) = permLTS A γ ρ (γ σ) := by
      unfold counterexPerm
      split_ifs
      rfl
    rw [hEq]
    exact (isStrongPermuter_iff _ _ _).mp hstrong ρ σ hiso
  have hrho1_good : counterexSpec (ltsOfAsgn counterexM₀.start counterexRho1) := by
    intro xs hxs
    rcases (mem_traceLanguage_iff _ xs).mp hxs with ⟨ss, hrun⟩
    have h0 : ss 0 = 0 := by simpa [ltsOfAsgn_start, counterexM₀] using hrun.start
    have h1 : ss 1 = 1 := by
      have ht := (ltsOfAsgn_tr_iff _ _ _ _ _).mp (hrun.trans 0)
      rw [h0] at ht
      cases hx : xs 0
      rw [hx] at ht
      have hs := ss 1
      revert ht
      fin_cases hs <;> simp [counterexRho1]
    have ht1 := (ltsOfAsgn_tr_iff _ _ _ _ _).mp (hrun.trans 1)
    rw [h1] at ht1
    cases hx : xs 1
    rw [hx] at ht1
    have hs := ss 2
    revert ht1
    fin_cases hs <;> simp [counterexRho1]
  have hγπ_char : ∀ ρ, AsgnIso A ρ counterexRho1 → ∀ τ,
      Satisfies (γπ ρ) τ ↔ τ = counterexTau1 := by
    intro ρ hρ τ
    rw [satisfies_permuterClosure_iff]
    constructor
    · rintro ⟨σ, hσρ, hsat⟩
      have hσ1 : AsgnIso A σ counterexRho1 := heqv.trans hσρ hρ
      have hσgood : counterexSpec (ltsOfAsgn counterexM₀.start σ) :=
        ((isoInvariantModelSpec_iff _ _ _).mp hψiso σ counterexRho1 hσ1).mpr hrho1_good
      unfold counterexPerm at hsat
      split_ifs at hsat
      · exact (satisfies_exactFormula_iff counterexTau1 τ).mp hsat
      · exact False.elim ((satisfies_falsum_iff τ).mp hsat)
    · rintro rfl
      refine ⟨counterexRho1, heqv.symm hρ, ?_⟩
      unfold counterexPerm
      split_ifs
      · exact (satisfies_exactFormula_iff counterexTau1 counterexTau1).mpr rfl
      · exact False.elim (‹counterexRho1 ≠ counterexRho1› rfl)
  have hnotEquiv : ¬ FormulaEquiv (γπ counterexRho1)
      (equivClosure (AsgnIso A) γ counterexRho1) := by
    intro heq
    have hsatCl : Satisfies (equivClosure (AsgnIso A) γ counterexRho1) counterexRho1 := by
      rw [satisfies_equivClosure_iff]
      exact ⟨counterexRho1, heqv.refl _, (satisfies_gammaSafe_iff _ _).mpr (fun _ h ↦ h)⟩
    have hsatP : Satisfies (γπ counterexRho1) counterexRho1 :=
      (heq.satisfies_iff counterexRho1).mpr hsatCl
    have hEq : counterexRho1 = counterexTau1 :=
      (hγπ_char counterexRho1 (heqv.refl _) counterexRho1).mp hsatP
    have h11 := congrFun hEq ⟨1, (), 1⟩
    simp [counterexRho1, counterexTau1] at h11
  have htau_iso : AsgnIso A counterexTau1 counterexTau2 := by
    rw [asgnIso_iff]
    refine ⟨counterexSwap, counterexSwap_isPermOn, fun p a q ↦ ?_⟩
    cases a
    fin_cases p <;> fin_cases q <;> simp [counterexTau1, counterexTau2, counterexSwap]
  have hnotInv : ¬ IsInvertible Φ₀ (AsgnIso A) γπ := by
    intro hinvP
    have hsat1 : Satisfies (γπ counterexRho1) counterexTau1 :=
      (hγπ_char counterexRho1 (heqv.refl _) counterexTau1).mpr rfl
    obtain ⟨ρ', hsat2, hρ'iso⟩ :=
      (isInvertible_iff heqv γπ).mp hinvP counterexTau1 counterexTau2
        (hΦall counterexTau1) (hΦall counterexTau2) htau_iso counterexRho1 hsat1
    have hEq : counterexTau2 = counterexTau1 := (hγπ_char ρ' hρ'iso counterexTau2).mp hsat2
    have h11 := congrFun hEq ⟨1, (), 1⟩
    simp [counterexTau1, counterexTau2] at h11
  exact ⟨heqv, hΦiso, hψiso, hproper, hinv, hperm, hnotEquiv, hnotInv⟩

end Case1Counterexample

end Papers.arxiv_2306_02967
