module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis,
   "Compositional Inductive Invariant Based Verification of Neural Network Controlled Systems",
   arXiv:2312.10842, https://arxiv.org/abs/2312.10842. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Logic.Relation
public import Papers.arxiv_2312_10842.Compositional
public import Papers.arxiv_2312_10842.Defs

import Cslib.Foundations.Relation.Preserves
import Mathlib.Tactic.Linarith

/-!
# Compositional Inductiveness Checking Algorithm (Algorithm 1)

This module formalizes Section 3.4 (`subsec:algorithm`, Algorithm 1 `alg:inductiveness_check`,
`main.tex:439-500`) of Zhou and Tripakis (`arXiv:2312.10842`).

## Main definitions

- `AlgState`: Configurations of Algorithm 1 (`running verified queue`, `verifiedDone bridge`,
  `falsifiedDone fState`).
- `bridgeOf`: Disjunctive bridge predicate accumulated from verified `(pᵢ, ψᵢ)` clauses.
- `initialAlgState`: Initial configuration `Bridge := False`, `Q := {IndInv}` (Lines 2–3).
- `AlgStep` and `algLTS`: Small-step relational semantics of Algorithm 1 (Lines 4–18), capturing
  non-deterministic selection of `p ∈ Q`, postcondition `ψ ∈ AllPosts(Next_NNC, p)`, branch
  dispatch (Lines 8–16), and arbitrary finite satisfiable splitting (Line 15).
- `AlgInv`: Loop invariant preserved across every step of `AlgStep`.

## Main results

- `algInv_preserved`: `Relation.Preserves (AlgStep nextNNC nextEnv indInv) (AlgInv ...)`.
- `alg_verified_sound` and `nncs_alg_verified_sound`: partial correctness when Algorithm 1
  returns `(True, Bridge)` — the returned `bridge` satisfies Conditions (`eq:nnc_check`) and
  (`eq:env_check`), and `IndInv` is inductive (via Theorems 1 and 3).
- `alg_falsified_sound_rel` and `alg_falsified_sound`: partial correctness when Algorithm 1
  returns `(False, p)` — `p` is a satisfiable subset of `IndInv` witnessing failure of
  inductiveness (via Theorem 4).
- `alg_nontermination_exists`: witness that in an infinite state space (`ℝ`), Algorithm 1 admits
  an infinite non-terminating execution via repeated midpoint splitting (`main.tex:496-499`).
-/

public section

namespace Papers.arxiv_2312_10842

open Cslib

section AlgorithmSemantics

variable {State Action : Type*}

/-- Configuration of Algorithm 1 (`alg:inductiveness_check`, `main.tex:465-492`). -/
inductive AlgState (State Action : Type*) where
  /-- Active while-loop state holding verified `(pᵢ, ψᵢ)` pairs and pending queue `Q`. -/
  | running (verified : List ((State → Prop) × (Action → Prop))) (queue : List (State → Prop))
  /-- Terminated via Line 18 (`return (True, Bridge)`). -/
  | verifiedDone (bridge : State → Action → Prop)
  /-- Terminated via Line 12 (`return (False, p)`). -/
  | falsifiedDone (fState : State → Prop)

/-- Disjunctive generalized bridge predicate represented by a list of verified `(pᵢ, ψᵢ)`
clauses (`main.tex:473, 480`). -/
def bridgeOf (verified : List ((State → Prop) × (Action → Prop))) (s : State) (a : Action) : Prop :=
  ∃ pair ∈ verified, pair.1 s ∧ pair.2 a

/-- Characterization of `bridgeOf`. -/
theorem bridgeOf_iff (verified : List ((State → Prop) × (Action → Prop))) (s : State) (a : Action) :
    bridgeOf verified s a ↔ ∃ pair ∈ verified, pair.1 s ∧ pair.2 a :=
  Iff.rfl

/-- Empty verified list represents `Bridge = False` (Line 2 of Algorithm 1). -/
@[simp]
theorem bridgeOf_nil (s : State) (a : Action) : ¬bridgeOf ([] : List _) s a := by
  intro h
  obtain ⟨_, hmem, _⟩ := (bridgeOf_iff ..).mp h
  exact List.not_mem_nil hmem

/-- Adding a verified clause `(p, ψ)` corresponds to `Bridge := Bridge ∨ (p ∧ ψ)` (Line 9). -/
theorem bridgeOf_cons_iff (p : State → Prop) (ψ : Action → Prop)
    (verified : List ((State → Prop) × (Action → Prop))) (s : State) (a : Action) :
    bridgeOf ((p, ψ) :: verified) s a ↔ (p s ∧ ψ a) ∨ bridgeOf verified s a := by
  simp only [bridgeOf_iff, List.mem_cons]
  constructor
  · rintro ⟨pair, rfl | hmem, hp, hψ⟩
    · exact Or.inl ⟨hp, hψ⟩
    · exact Or.inr ⟨pair, hmem, hp, hψ⟩
  · rintro (⟨hp, hψ⟩ | ⟨pair, hmem, hp, hψ⟩)
    · exact ⟨(p, ψ), Or.inl rfl, hp, hψ⟩
    · exact ⟨pair, Or.inr hmem, hp, hψ⟩

/-- `bridgeOf verified` has the exact disjunctive form `disjBridge` of Equation
(`eq:bridge_predicate_form`, `main.tex:337-340, 447`). -/
theorem bridgeOf_eq_disjBridge (verified : List ((State → Prop) × (Action → Prop))) :
    bridgeOf verified =
      disjBridge (fun i : Fin verified.length ↦ (verified[i]).1)
        (fun i : Fin verified.length ↦ (verified[i]).2) := by
  funext s a
  apply propext
  rw [bridgeOf_iff, disjBridge_iff]
  constructor
  · rintro ⟨pair, hmem, hp, hψ⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, hp, hψ⟩
  · rintro ⟨i, hp, hψ⟩
    exact ⟨verified[i], List.getElem_mem i.isLt, hp, hψ⟩

/-- Initial configuration of Algorithm 1 (Lines 2–3): `Bridge := False`, `Q := {IndInv}`. -/
def initialAlgState (indInv : State → Prop) : AlgState State Action :=
  .running [] [indInv]

/-- Equation characterizing `initialAlgState`. -/
theorem initialAlgState_eq (indInv : State → Prop) :
    (initialAlgState indInv : AlgState State Action) = .running [] [indInv] := by
  rfl

/-- Single-step operational semantics of Algorithm 1 (`alg:inductiveness_check`,
`main.tex:472-491`). -/
inductive AlgStep (nextNNC : State → Action → Prop) (nextEnv : State → Action → State → Prop)
    (indInv : State → Prop) : AlgState State Action → AlgState State Action → Prop where
  /-- While loop exits when `Q = ∅`, returning `(True, Bridge)` (Lines 4, 18). -/
  | finish (verified : List ((State → Prop) × (Action → Prop))) :
      AlgStep nextNNC nextEnv indInv (.running verified []) (.verifiedDone (bridgeOf verified))
  /-- Lines 5–10: pop `p ∈ Q`, choose `ψ ∈ AllPosts(Next_NNC, p)`; if
  `(p ∧ ψ ∧ Next_ENV) → IndInv'` holds, add `(p, ψ)` to `Bridge`. -/
  | verify (verified : List ((State → Prop) × (Action → Prop)))
      (q₁ q₂ : List (State → Prop)) (p : State → Prop) (ψ : Action → Prop)
      (hpost : ψ ∈ allPosts nextNNC p)
      (henv : ∀ s a s', p s → ψ a → nextEnv s a s' → indInv s') :
      AlgStep nextNNC nextEnv indInv
        (.running verified (q₁ ++ p :: q₂))
        (.running ((p, ψ) :: verified) (q₁ ++ q₂))
  /-- Lines 5–7, 11–13: pop `p ∈ Q`, choose `ψ ∈ AllPosts(Next_NNC, p)`; if Line 8 fails and
  `(p ∧ ψ ∧ Next_ENV) → ¬IndInv'` holds, return `(False, p)`. -/
  | falsify (verified : List ((State → Prop) × (Action → Prop)))
      (q₁ q₂ : List (State → Prop)) (p : State → Prop) (ψ : Action → Prop)
      (hpost : ψ ∈ allPosts nextNNC p)
      (hnot_env : ¬∀ s a s', p s → ψ a → nextEnv s a s' → indInv s')
      (hfals : FalsifyingEnvCheck nextEnv indInv p ψ) :
      AlgStep nextNNC nextEnv indInv
        (.running verified (q₁ ++ p :: q₂))
        (.falsifiedDone p)
  /-- Lines 5–7, 14–17: pop `p ∈ Q`, choose `ψ ∈ AllPosts(Next_NNC, p)`; if neither Line 8 nor
  Line 11 holds, split `p` into satisfiable predicates `ps` covering `p` and enqueue `ps`. -/
  | split (verified : List ((State → Prop) × (Action → Prop)))
      (q₁ q₂ : List (State → Prop)) (p : State → Prop) (ψ : Action → Prop)
      (ps : List (State → Prop))
      (hpost : ψ ∈ allPosts nextNNC p)
      (hnot_env : ¬∀ s a s', p s → ψ a → nextEnv s a s' → indInv s')
      (hnot_fals : ¬FalsifyingEnvCheck nextEnv indInv p ψ)
      (hcover : ∀ s, p s ↔ ∃ q ∈ ps, q s)
      (hsat : ∀ q ∈ ps, ∃ s, q s) :
      AlgStep nextNNC nextEnv indInv
        (.running verified (q₁ ++ p :: q₂))
        (.running verified (q₁ ++ q₂ ++ ps))

/-- Lift `AlgStep` to a unit-labelled `Cslib.LTS`. -/
def algLTS (nextNNC : State → Action → Prop) (nextEnv : State → Action → State → Prop)
    (indInv : State → Prop) : LTS (AlgState State Action) Unit where
  Tr s _ s' := AlgStep nextNNC nextEnv indInv s s'

/-- Loop and post-state invariant for Algorithm 1 (`main.tex:443-463`). -/
def AlgInv (nextNNC : State → Action → Prop) (nextEnv : State → Action → State → Prop)
    (indInv : State → Prop) : AlgState State Action → Prop
  | .running verified queue =>
      (∀ s, indInv s ↔ (∃ pair ∈ verified, pair.1 s) ∨ (∃ p ∈ queue, p s)) ∧
      (∀ pair ∈ verified, pair.2 ∈ allPosts nextNNC pair.1) ∧
      (∀ pair ∈ verified, ∀ s a s', pair.1 s → pair.2 a → nextEnv s a s' → indInv s')
  | .verifiedDone bridge =>
      NncCheck nextNNC indInv bridge ∧ EnvCheck nextEnv indInv bridge
  | .falsifiedDone fState =>
      (∃ s, fState s) ∧
      (∀ s, fState s → indInv s) ∧
      ∃ fPred, FalsifyingNncCheck nextNNC fState fPred ∧
        FalsifyingEnvCheck nextEnv indInv fState fPred

/-- The loop invariant `AlgInv` holds at `initialAlgState indInv`. -/
theorem algInv_initial (nextNNC : State → Action → Prop)
    (nextEnv : State → Action → State → Prop) (indInv : State → Prop) :
    AlgInv nextNNC nextEnv indInv (initialAlgState indInv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp only [List.not_mem_nil, false_and, exists_false, false_or, List.mem_singleton,
      exists_eq_left]
  · intro _ hmem
    exact False.elim (List.not_mem_nil hmem)
  · intro _ hmem
    exact False.elim (List.not_mem_nil hmem)

/-- Every transition of `AlgStep` preserves `AlgInv` (using `Relation.Preserves`). -/
theorem algInv_preserved (nextNNC : State → Action → Prop)
    (nextEnv : State → Action → State → Prop) (indInv : State → Prop) :
    Relation.Preserves (AlgStep nextNNC nextEnv indInv) (AlgInv nextNNC nextEnv indInv) := by
  intro st₁ st₂ hstep hinv
  cases hstep with
  | finish verified =>
    rcases hinv with ⟨hcov, hpost, henv⟩
    have hdecomp : IsDecomposition indInv (fun i : Fin verified.length ↦ (verified[i]).1) := by
      rw [isDecomposition_iff]
      intro s
      rw [hcov s]
      simp only [List.not_mem_nil, false_and, exists_false, or_false]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨verified[i], List.getElem_mem i.isLt, hi⟩
      · rintro ⟨pair, hmem, hp⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact ⟨⟨i, hi⟩, hp⟩
    have hpostFin : ∀ i : Fin verified.length,
        (verified[i]).2 ∈ allPosts nextNNC (verified[i]).1 :=
      fun i ↦ hpost verified[i] (List.getElem_mem i.isLt)
    have henvFin : ∀ i : Fin verified.length, ∀ s a s',
        (verified[i]).1 s → (verified[i]).2 a → nextEnv s a s' → indInv s' :=
      fun i ↦ henv verified[i] (List.getElem_mem i.isLt)
    rw [bridgeOf_eq_disjBridge]
    exact ⟨nnc_check_valid_by_construction hdecomp hpostFin,
      envCheck_disjBridge_iff.mpr henvFin⟩
  | verify verified q₁ q₂ p ψ hpost_p henv_p =>
    rcases hinv with ⟨hcov, hpost, henv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [hcov s]
      simp only [List.mem_cons, List.mem_append]
      constructor
      · rintro (⟨pair, hmem, hp⟩ | ⟨q, hq₁ | rfl | hq₂, hqs⟩)
        · exact Or.inl ⟨pair, Or.inr hmem, hp⟩
        · exact Or.inr ⟨q, Or.inl hq₁, hqs⟩
        · exact Or.inl ⟨(q, ψ), Or.inl rfl, hqs⟩
        · exact Or.inr ⟨q, Or.inr hq₂, hqs⟩
      · rintro (⟨pair, rfl | hmem, hp⟩ | ⟨q, hq₁ | hq₂, hqs⟩)
        · exact Or.inr ⟨p, Or.inr (Or.inl rfl), hp⟩
        · exact Or.inl ⟨pair, hmem, hp⟩
        · exact Or.inr ⟨q, Or.inl hq₁, hqs⟩
        · exact Or.inr ⟨q, Or.inr (Or.inr hq₂), hqs⟩
    · intro pair hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hpost_p
      · exact hpost pair hmem'
    · intro pair hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact henv_p
      · exact henv pair hmem'
  | falsify verified q₁ q₂ p ψ hpost_p hnot_env hfals =>
    rcases hinv with ⟨hcov, _, _⟩
    have hsat : ∃ s, p s := by
      classical
      push Not at hnot_env
      obtain ⟨s, _, _, hp, _, _, _⟩ := hnot_env
      exact ⟨s, hp⟩
    have himp : ∀ s, p s → indInv s := by
      intro s hp
      exact (hcov s).mpr (Or.inr ⟨p, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)), hp⟩)
    refine ⟨hsat, himp, ψ, (falsifyingNncCheck_iff_mem_allPosts ..).mpr hpost_p, hfals⟩
  | split verified q₁ q₂ p ψ ps _ _ _ hcover _ =>
    rcases hinv with ⟨hcov, hpost, henv⟩
    refine ⟨?_, hpost, henv⟩
    intro s
    rw [hcov s]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq₁ | rfl | hq₂, hqs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, Or.inl (Or.inl hq₁), hqs⟩
      · obtain ⟨r, hr, hrs⟩ := (hcover s).mp hqs
        exact Or.inr ⟨r, Or.inr hr, hrs⟩
      · exact Or.inr ⟨q, Or.inl (Or.inr hq₂), hqs⟩
    · rintro (h | ⟨q, (hq₁ | hq₂) | hps, hqs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, Or.inl hq₁, hqs⟩
      · exact Or.inr ⟨q, Or.inr (Or.inr hq₂), hqs⟩
      · exact Or.inr ⟨p, Or.inr (Or.inl rfl), (hcover s).mpr ⟨q, hps, hqs⟩⟩

/-- `AlgInv` holds at every configuration reachable from `initialAlgState indInv`. -/
theorem algInv_of_reflTransGen {nextNNC : State → Action → Prop}
    {nextEnv : State → Action → State → Prop} {indInv : State → Prop}
    {st : AlgState State Action}
    (hrun : Relation.ReflTransGen (AlgStep nextNNC nextEnv indInv) (initialAlgState indInv) st) :
    AlgInv nextNNC nextEnv indInv st :=
  (Relation.preserves_reflTransGen_iff.mpr (algInv_preserved nextNNC nextEnv indInv))
    hrun (algInv_initial nextNNC nextEnv indInv)

/-- **Algorithm 1 Verification Soundness (general relational form)** (`alg:inductiveness_check`,
`main.tex:443-452, 462-491`): if Algorithm 1 terminates with `(True, bridge)`, then `bridge`
satisfies Conditions (`eq:nnc_check`) and (`eq:env_check`), and monolithic inductiveness
Condition (`eq:monolithic_method_inductiveness`) holds. -/
theorem alg_verified_sound {nextNNC : State → Action → Prop}
    {nextEnv : State → Action → State → Prop} {indInv : State → Prop}
    {bridge : State → Action → Prop}
    (hrun : Relation.ReflTransGen (AlgStep nextNNC nextEnv indInv)
      (initialAlgState indInv) (.verifiedDone bridge)) :
    NncCheck nextNNC indInv bridge ∧
      EnvCheck nextEnv indInv bridge ∧
      MonolithicInductive nextNNC nextEnv indInv := by
  obtain ⟨hnnc, henv⟩ := algInv_of_reflTransGen hrun
  exact ⟨hnnc, henv, sufficiency_of_bridge_predicate hnnc henv⟩

/-- **Algorithm 1 Verification Soundness for NNCS**: if Algorithm 1 terminates with
`(True, bridge)` on an NNCS `M`, then `indInv` is inductive for `M.toSTS`. -/
theorem nncs_alg_verified_sound (M : NNCS State Action) {indInv : State → Prop}
    {bridge : State → Action → Prop}
    (hrun : Relation.ReflTransGen (AlgStep M.nextNNC M.nextEnv indInv)
      (initialAlgState indInv) (.verifiedDone bridge)) :
    M.toSTS.IsInductive indInv := by
  obtain ⟨_, _, hmono⟩ := alg_verified_sound hrun
  exact (monolithicInductive_iff_isInductive M indInv).mp hmono

/-- **Algorithm 1 Falsification Soundness (general relational form)** (`alg:inductiveness_check`,
`main.tex:453-459, 482-484`): if Algorithm 1 terminates with `(False, fState)` and every state
satisfying `fState` has a closed-loop transition, then `fState` is a satisfiable sub-predicate
of `indInv` and monolithic inductiveness fails. -/
theorem alg_falsified_sound_rel {nextNNC : State → Action → Prop}
    {nextEnv : State → Action → State → Prop} {indInv fState : State → Prop}
    (htotal : ∀ s, fState s → ∃ a s', nextNNC s a ∧ nextEnv s a s')
    (hrun : Relation.ReflTransGen (AlgStep nextNNC nextEnv indInv)
      (initialAlgState indInv) (.falsifiedDone fState)) :
    (∃ s, fState s) ∧ (∀ s, fState s → indInv s) ∧
      ¬MonolithicInductive nextNNC nextEnv indInv := by
  obtain ⟨hsat, himp, fPred, hnnc, henv⟩ := algInv_of_reflTransGen hrun
  exact ⟨hsat, himp, falsifying_predicate_rel hsat htotal himp hnnc henv⟩

/-- **Algorithm 1 Falsification Soundness for NNCS** (`alg:inductiveness_check`,
`main.tex:453-459, 482-484`): if Algorithm 1 terminates with `(False, fState)` on an NNCS `M`,
then `fState` is a satisfiable sub-predicate of `indInv` and `indInv` is not inductive for
`M.toSTS`. -/
theorem alg_falsified_sound (M : NNCS State Action) {indInv fState : State → Prop}
    (hrun : Relation.ReflTransGen (AlgStep M.nextNNC M.nextEnv indInv)
      (initialAlgState indInv) (.falsifiedDone fState)) :
    (∃ s, fState s) ∧ (∀ s, fState s → indInv s) ∧
      ¬M.toSTS.IsInductive indInv := by
  obtain ⟨hsat, himp, fPred, hnnc, henv⟩ := algInv_of_reflTransGen hrun
  exact ⟨hsat, himp, not_isInductive_of_falsifying M hsat himp hnnc henv⟩

end AlgorithmSemantics

/-! ### Non-Termination in Infinite State Spaces (`main.tex:496-499`) -/

section NonTermination

/-- Closed interval predicate `[lo, hi]` on `ℝ`. -/
private def intervalPred (I : ℝ × ℝ) (s : ℝ) : Prop :=
  I.1 ≤ s ∧ s ≤ I.2

/-- Midpoint-splitting step on a queue of non-degenerate real intervals: pops the head interval
`[lo, hi]` and appends its two halves `[lo, (lo + hi) / 2]` and `[(lo + hi) / 2, hi]`. -/
private noncomputable def splitQueueStep : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (lo, hi) :: rest => rest ++ [(lo, (lo + hi) / 2), ((lo + hi) / 2, hi)]

private theorem splitQueueStep_nonempty_and_strict {q : List (ℝ × ℝ)}
    (hne : q ≠ []) (hstrict : ∀ I ∈ q, I.1 < I.2) :
    splitQueueStep q ≠ [] ∧ ∀ I ∈ splitQueueStep q, I.1 < I.2 := by
  cases q with
  | nil => exact False.elim (hne rfl)
  | cons I rest =>
    rcases I with ⟨lo, hi⟩
    have hlt : lo < hi := hstrict (lo, hi) (List.mem_cons_self ..)
    refine ⟨?_, ?_⟩
    · intro h
      have h' := (List.append_eq_nil_iff.mp h).2
      exact List.cons_ne_nil _ _ h'
    · intro J hJ
      simp only [splitQueueStep, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hJ
      rcases hJ with hrest | rfl | rfl
      · exact hstrict J (List.mem_cons_of_mem _ hrest)
      · dsimp only
        linarith
      · dsimp only
        linarith

/-- **Non-termination remark** (`main.tex:496-499`): in an infinite state space (`ℝ`), there exists
a deadlock-free NNCS `M`, an inductive invariant `indInv`, and an infinite execution
(`Cslib.LTS.OmegaExecution`) of Algorithm 1 starting from `initialAlgState indInv` that splits
predicates ad infinitum and never reaches a terminal state (`verifiedDone` or `falsifiedDone`). -/
theorem alg_nontermination_exists :
    ∃ (M : NNCS ℝ ℝ) (indInv : ℝ → Prop) (σ : ωSequence (AlgState ℝ ℝ)),
      M.toSTS.IsInductive indInv ∧
      σ 0 = initialAlgState indInv ∧
      (algLTS M.nextNNC M.nextEnv indInv).OmegaExecution σ (ωSequence.const ()) ∧
      ∀ k : ℕ, ∃ verified queue, σ k = .running verified queue ∧ queue ≠ [] := by
  let M : NNCS ℝ ℝ :=
    { init := fun s ↦ 0 ≤ s ∧ s ≤ 1
      fNN := fun _ ↦ 0
      nextEnv := fun _ a s' ↦ (a = 0 ∧ s' = 0) ∨ (a ≠ 0 ∧ (s' = 0 ∨ s' = 2))
      deadlock_free := fun _ a ↦ by
        by_cases ha : a = 0
        · exact ⟨0, Or.inl ⟨ha, rfl⟩⟩
        · exact ⟨0, Or.inr ⟨ha, Or.inl rfl⟩⟩ }
  let indInv : ℝ → Prop := intervalPred (0, 1)
  let qSeq : ℕ → List (ℝ × ℝ) := fun k ↦ splitQueueStep^[k] [(0, 1)]
  have hqInv : ∀ k, qSeq k ≠ [] ∧ ∀ I ∈ qSeq k, I.1 < I.2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      intro I hI
      change I ∈ [(0, 1)] at hI
      rw [List.mem_singleton] at hI
      subst hI
      linarith
    | succ k ih =>
      have heq : qSeq (k + 1) = splitQueueStep (qSeq k) :=
        Function.iterate_succ_apply' splitQueueStep k [(0, 1)]
      rw [heq]
      exact splitQueueStep_nonempty_and_strict ih.1 ih.2
  let σ : ωSequence (AlgState ℝ ℝ) :=
    ⟨fun k ↦ .running [] ((qSeq k).map intervalPred)⟩
  refine ⟨M, indInv, σ, ?_, rfl, ?_, ?_⟩
  · rw [← monolithicInductive_iff_isInductive, monolithicInductive_iff]
    intro s a s' _ hnnc henv
    rw [M.nextNNC_iff] at hnnc
    have ha0 : a = 0 := hnnc
    rcases henv with ⟨_, hs'⟩ | ⟨hne, _⟩
    · rw [hs']
      exact ⟨le_rfl, zero_le_one⟩
    · exact False.elim (hne ha0)
  · intro k
    have heq : qSeq (k + 1) = splitQueueStep (qSeq k) :=
      Function.iterate_succ_apply' splitQueueStep k [(0, 1)]
    obtain ⟨hne, hstrict⟩ := hqInv k
    cases hqk : qSeq k with
    | nil => exact False.elim (hne hqk)
    | cons I rest =>
      rcases I with ⟨lo, hi⟩
      have hlt : lo < hi := hstrict (lo, hi) (hqk ▸ List.mem_cons_self ..)
      have hmid_lo : lo < (lo + hi) / 2 := by linarith
      have hmid_hi : (lo + hi) / 2 < hi := by linarith
      have hpost : (fun _ : ℝ ↦ True) ∈ allPosts M.nextNNC (intervalPred (lo, hi)) := by
        rw [mem_allPosts_iff]
        intro _ _ _ _
        trivial
      have hnot_env : ¬∀ s a s', intervalPred (lo, hi) s → True → M.nextEnv s a s' → indInv s' := by
        intro h
        have hbad : indInv 2 :=
          h lo 1 2 ⟨le_rfl, le_of_lt hlt⟩ trivial (Or.inr ⟨one_ne_zero, Or.inr rfl⟩)
        have h21 : (2 : ℝ) ≤ 1 := hbad.2
        linarith
      have hnot_fals :
          ¬FalsifyingEnvCheck M.nextEnv indInv (intervalPred (lo, hi)) (fun _ ↦ True) := by
        rw [falsifyingEnvCheck_iff]
        intro h
        exact h lo 0 0 ⟨le_rfl, le_of_lt hlt⟩ trivial (Or.inl ⟨rfl, rfl⟩) ⟨le_rfl, zero_le_one⟩
      have hcover : ∀ s, intervalPred (lo, hi) s ↔
          ∃ q ∈ [intervalPred (lo, (lo + hi) / 2), intervalPred ((lo + hi) / 2, hi)], q s := by
        intro s
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          intervalPred]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hm : s ≤ (lo + hi) / 2
          · exact Or.inl ⟨h1, hm⟩
          · exact Or.inr ⟨le_of_not_ge hm, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith⟩
          · exact ⟨by linarith, h2⟩
      have hsat : ∀ q ∈ [intervalPred (lo, (lo + hi) / 2), intervalPred ((lo + hi) / 2, hi)],
          ∃ s, q s := by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨lo, le_rfl, le_of_lt hmid_lo⟩
        · exact ⟨(lo + hi) / 2, le_rfl, le_of_lt hmid_hi⟩
      have hstep : AlgStep M.nextNNC M.nextEnv indInv
          (.running [] ([] ++ intervalPred (lo, hi) :: rest.map intervalPred))
          (.running [] ([] ++ rest.map intervalPred ++
            [intervalPred (lo, (lo + hi) / 2), intervalPred ((lo + hi) / 2, hi)])) :=
        AlgStep.split [] [] (rest.map intervalPred) (intervalPred (lo, hi)) (fun _ ↦ True)
          [intervalPred (lo, (lo + hi) / 2), intervalPred ((lo + hi) / 2, hi)]
          hpost hnot_env hnot_fals hcover hsat
      change AlgStep M.nextNNC M.nextEnv indInv
        (.running [] ((qSeq k).map intervalPred))
        (.running [] ((qSeq (k + 1)).map intervalPred))
      rw [heq, hqk]
      simpa only [splitQueueStep, List.map_cons, List.map_append, List.nil_append, List.map_nil]
        using hstep
  · intro k
    refine ⟨[], (qSeq k).map intervalPred, rfl, ?_⟩
    intro h
    exact (hqInv k).1 (List.map_eq_nil_iff.mp h)

end NonTermination

end Papers.arxiv_2312_10842
