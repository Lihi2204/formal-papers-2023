module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sapunov, "Directional movement of a
   collective of compassless automata on square lattice of width 2", arXiv:2309.00292,
   https://arxiv.org/abs/2309.00292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00292.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed Movement with Four Pebbles (Algorithm 1 and Theorem 2)

Formalizes Algorithm 1 and Theorem 2 of Sergey Sapunov's preprint *Directional movement of a
collective of compassless automata on square lattice of width 2* (`arXiv:2309.00292`,
`main.tex:289-389`).

## Main definitions

- `alg1Collective`: explicit compassless collective of type `(1, 4)` implementing Algorithm 1
  (`main.tex:300-327`), with active automaton `A₁` (index `0`) and pebbles `B, C, D, H` (indices
  `1, 2, 3, 4`).
- `alg1InitPos`: initial configuration at base column `i : ℤ`, placing `A₁` and `B` at
  `(i - 1, 0)`, `C` at `(i, 0)`, `D` at `(i + 1, 0)`, and `H` at `(i, 1)` (`main.tex:296, 372`).
- `alg1Branch1Exec`, `alg1Branch2Exec`: explicit executions realizing the `9`-step `if`-branch
  and `11`-step `else`-branch of Algorithm 1.

## Main results

- `coord_alg1InitPos`: the centroid of `alg1InitPos i` equals `(i - 1/5, 1/5)` (`main.tex:373`).
- `alg1_iteration`, `alg1_iteration_strict`: every execution starting from `alg1InitPos i`
  advances deterministically to `alg1InitPos (i + 1)` in either `9` steps (when line 4 selects
  `(i + 1, 1)`) or `11` steps (when line 4 selects `(i + 2, 0)`), maintaining `diameter ≤ 2`
  and `StrictValidMove` at every intermediate step.
- `alg1_strictValidMove_all`: every execution of `alg1Collective` from `alg1InitPos i` satisfies
  `StrictValidMove` at every time step `t : ℕ`.
- `alg1_isDirected`: `alg1Collective` performs directed movement from `alg1InitPos i` with
  `c₁ = 2`, `c₂ = 11`, and checkpoint displacement `(1, 0)` for every `i : ℤ`.
- `theorem_two`: there exists a collective of one automaton and four pebbles that performs
  directed movement on `Lattice2` (`main.tex:289-291`).
- `alg1_both_branches_exist`, `alg1_branches_uniform`: both the `9`-step and `11`-step branches
  are realized by valid uniform directed executions of `alg1Collective`.
-/

public section

namespace Papers.arxiv_2309_00292

/-! ### Explicit Inputs and Local Transition Tables for Algorithm 1 -/

private abbrev inp0 : Input 4 := ⟨{0, 1}, {{2}, ∅}⟩
private abbrev inp1 : Input 4 := ⟨{0, 1, 2}, {{3}, {4}, ∅}⟩
private abbrev inp2 : Input 4 := ⟨{0, 2, 3}, {{1}, ∅}⟩
private abbrev inp3a : Input 4 := ⟨{0, 3}, {{2}, {4}, ∅}⟩
private abbrev inp4a : Input 4 := ⟨{0, 4}, {{1}, {3}, ∅}⟩
private abbrev inp5a : Input 4 := ⟨{0, 3, 4}, {{2}, ∅}⟩
private abbrev inp6a : Input 4 := ⟨{0, 2, 3}, {{1}, {4}, ∅}⟩
private abbrev inp7a : Input 4 := ⟨{0, 3}, {{2}, ∅}⟩
private abbrev inp8a : Input 4 := ⟨{0, 2}, {{1}, {3}, {4}}⟩
private abbrev inp4b : Input 4 := ⟨{0, 2}, {{1}, {3}, ∅}⟩
private abbrev inp5b : Input 4 := ⟨{0, 1}, {{2}, {4}, ∅}⟩
private abbrev inp6b : Input 4 := ⟨{0, 4}, {{1}, ∅}⟩
private abbrev inp7b : Input 4 := ⟨{0, 1, 4}, {{2}, ∅}⟩
private abbrev inp8b : Input 4 := ⟨{0, 2, 4}, {{1}, {3}, ∅}⟩
private abbrev inp9b : Input 4 := ⟨{0, 4}, {{2}, ∅}⟩

private def alg1ActiveOutput (x : Input 4) : Output 4 :=
  if x = inp0 then .move {2}
  else if x = inp1 then .move {3}
  else if x = inp2 then .move ∅
  else if x = inp3a then .move {4}
  else if x = inp4a then .move {3}
  else if x = inp5a then .move {2}
  else if x = inp6a then .move ∅
  else if x = inp7a then .move {2}
  else if x = inp8a then .move {1}
  else if x = inp4b then .move {1}
  else if x = inp5b then .move {4}
  else if x = inp6b then .move {1}
  else if x = inp7b then .move {2}
  else if x = inp8b then .move ∅
  else if x = inp9b then .move {2}
  else .stay

private def alg1PebbleOutput (k : Fin 4) (x : Input 4) : Output 4 :=
  match k with
  | ⟨0, _⟩ => if x = inp0 then .move {2} else .stay
  | ⟨1, _⟩ => if x = inp1 then .move {3} else .stay
  | ⟨2, _⟩ =>
      if x = inp2 then .move ∅
      else if x = inp5a then .move {2}
      else if x = inp6a then .move ∅
      else .stay
  | ⟨3, _⟩ =>
      if x = inp4a then .move {3}
      else if x = inp6b then .move {1}
      else if x = inp7b then .move {2}
      else if x = inp8b then .move ∅
      else .stay

private lemma finite_unit : Finite Unit :=
  Finite.intro ⟨fun _ ↦ (0 : Fin 1), fun _ ↦ (), fun _ ↦ rfl, fun i ↦ (Fin.eq_zero i).symm⟩

/-- The collective `𝒜 = (A₁, B, C, D, H)` of type `(1, 4)` implementing Algorithm 1
(`main.tex:294-327`). -/
def alg1Collective : Collective.{0} 4 where
  active :=
    { State := Unit
      finiteState := finite_unit
      init := ()
      transition := fun _ _ ↦ ()
      output := fun _ x ↦ alg1ActiveOutput x }
  pebble := fun k ↦
    { State := Unit
      finiteState := finite_unit
      init := ()
      transition := fun _ _ ↦ ()
      output := fun _ x ↦ alg1PebbleOutput k x }
  pebble_subsingleton := fun _ ↦ inferInstance
  pebble_move_cond := by
    intro k x
    fin_cases k
    · change alg1PebbleOutput 0 x = .stay ∨
        ((0 : Fin 5) ∈ x.here ∧ ∃ _ : Unit, alg1ActiveOutput x = alg1PebbleOutput 0 x)
      dsimp only [alg1PebbleOutput]
      split_ifs with h
      · subst h
        exact Or.inr ⟨by decide, (), by decide⟩
      · exact Or.inl rfl
    · change alg1PebbleOutput 1 x = .stay ∨
        ((0 : Fin 5) ∈ x.here ∧ ∃ _ : Unit, alg1ActiveOutput x = alg1PebbleOutput 1 x)
      dsimp only [alg1PebbleOutput]
      split_ifs with h
      · subst h
        exact Or.inr ⟨by decide, (), by decide⟩
      · exact Or.inl rfl
    · change alg1PebbleOutput 2 x = .stay ∨
        ((0 : Fin 5) ∈ x.here ∧ ∃ _ : Unit, alg1ActiveOutput x = alg1PebbleOutput 2 x)
      dsimp only [alg1PebbleOutput]
      split_ifs with h1 h2 h3
      · subst h1; exact Or.inr ⟨by decide, (), by decide⟩
      · subst h2; exact Or.inr ⟨by decide, (), by decide⟩
      · subst h3; exact Or.inr ⟨by decide, (), by decide⟩
      · exact Or.inl rfl
    · change alg1PebbleOutput 3 x = .stay ∨
        ((0 : Fin 5) ∈ x.here ∧ ∃ _ : Unit, alg1ActiveOutput x = alg1PebbleOutput 3 x)
      dsimp only [alg1PebbleOutput]
      split_ifs with h1 h2 h3 h4
      · subst h1; exact Or.inr ⟨by decide, (), by decide⟩
      · subst h2; exact Or.inr ⟨by decide, (), by decide⟩
      · subst h3; exact Or.inr ⟨by decide, (), by decide⟩
      · subst h4; exact Or.inr ⟨by decide, (), by decide⟩
      · exact Or.inl rfl

private lemma alg1_activeOutput_eq (pos : Config 4) :
    activeOutput alg1Collective pos () = alg1ActiveOutput (observe pos (pos 0)) := rfl

private lemma alg1_pebbleOutput_eq (pos : Config 4) (k : Fin 4) :
    pebbleOutput alg1Collective pos k = alg1PebbleOutput k (observe pos (pos k.succ)) := rfl

private lemma alg1_pebbleMoves_iff (pos : Config 4) (k : Fin 4) :
    pebbleMoves alg1Collective pos () k ↔
      pos k.succ = pos 0 ∧
      alg1PebbleOutput k (observe pos (pos k.succ)) = alg1ActiveOutput (observe pos (pos 0)) ∧
      alg1ActiveOutput (observe pos (pos 0)) ≠ .stay := Iff.rfl

/-! ### Configurations Along One Cycle of Algorithm 1 (at Base Column `i = 0`) -/

private def mkCfg (v0 v1 v2 v3 v4 : Lattice2) : Config 4
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4

private abbrev cfg0 : Config 4 := mkCfg (-1, 0) (-1, 0) (0, 0) (1, 0) (0, 1)
private abbrev cfg1 : Config 4 := mkCfg (0, 0) (0, 0) (0, 0) (1, 0) (0, 1)
private abbrev cfg2 : Config 4 := mkCfg (1, 0) (0, 0) (1, 0) (1, 0) (0, 1)
private abbrev cfg3a : Config 4 := mkCfg (1, 1) (0, 0) (1, 0) (1, 1) (0, 1)
private abbrev cfg4a : Config 4 := mkCfg (0, 1) (0, 0) (1, 0) (1, 1) (0, 1)
private abbrev cfg5a : Config 4 := mkCfg (1, 1) (0, 0) (1, 0) (1, 1) (1, 1)
private abbrev cfg6a : Config 4 := mkCfg (1, 0) (0, 0) (1, 0) (1, 0) (1, 1)
private abbrev cfg7a : Config 4 := mkCfg (2, 0) (0, 0) (1, 0) (2, 0) (1, 1)
private abbrev cfg8a : Config 4 := mkCfg (1, 0) (0, 0) (1, 0) (2, 0) (1, 1)
private abbrev cfg3b : Config 4 := mkCfg (2, 0) (0, 0) (1, 0) (2, 0) (0, 1)
private abbrev cfg4b : Config 4 := mkCfg (1, 0) (0, 0) (1, 0) (2, 0) (0, 1)
private abbrev cfg5b : Config 4 := mkCfg (0, 0) (0, 0) (1, 0) (2, 0) (0, 1)
private abbrev cfg6b : Config 4 := mkCfg (0, 1) (0, 0) (1, 0) (2, 0) (0, 1)
private abbrev cfg7b : Config 4 := mkCfg (0, 0) (0, 0) (1, 0) (2, 0) (0, 0)
private abbrev cfg8b : Config 4 := mkCfg (1, 0) (0, 0) (1, 0) (2, 0) (1, 0)
private abbrev cfg9b : Config 4 := mkCfg (1, 1) (0, 0) (1, 0) (2, 0) (1, 1)
private abbrev cfgEnd : Config 4 := mkCfg (0, 0) (0, 0) (1, 0) (2, 0) (1, 1)

/-- Base initial configuration at `i = 0`: `A₁, B` at `(-1, 0)`, `C` at `(0, 0)`, `D` at `(1, 0)`,
`H` at `(0, 1)` (`main.tex:296, 372`). -/
def alg1BasePos : Config 4 := cfg0

/-- Initial configuration of Algorithm 1 shifted to column `i : ℤ`: `A₁, B` at `(i - 1, 0)`,
`C` at `(i, 0)`, `D` at `(i + 1, 0)`, `H` at `(i, 1)` (`main.tex:372`). -/
def alg1InitPos (i : ℤ) : Config 4 :=
  translatePos i alg1BasePos

private lemma alg1InitPos_eq (i : ℤ) : alg1InitPos i = translatePos i cfg0 := rfl

private lemma cfgEnd_eq_translate : cfgEnd = translatePos 1 cfg0 := by
  funext j
  fin_cases j <;> rfl

/-! ### Step Verification Helper Lemmas -/

private lemma det_step_check (pos posNext : Config 4) (s : Finset (Fin 5)) (w : Lattice2)
    (hy : alg1ActiveOutput (observe pos (pos 0)) = .move s)
    (hw_mem : w ∈ neighbors (pos 0))
    (hw_occ : occupants pos w = s)
    (hw_uniq : ∀ w' ∈ neighbors (pos 0), occupants pos w' = s → w' = w)
    (hnext0 : posNext 0 = w)
    (hnext_peb : ∀ k : Fin 4,
      (pos k.succ = pos 0 ∧
        alg1PebbleOutput k (observe pos (pos k.succ)) = alg1ActiveOutput (observe pos (pos 0)) ∧
        alg1ActiveOutput (observe pos (pos 0)) ≠ .stay → posNext k.succ = w) ∧
      (¬ (pos k.succ = pos 0 ∧
        alg1PebbleOutput k (observe pos (pos k.succ)) = alg1ActiveOutput (observe pos (pos 0)) ∧
        alg1ActiveOutput (observe pos (pos 0)) ≠ .stay) → posNext k.succ = pos k.succ)) :
    (∀ pos', ValidStep alg1Collective pos () pos' → pos' = posNext) ∧
    ValidStep alg1Collective pos () posNext ∧
    StrictValidMove pos (pos 0) (activeOutput alg1Collective pos ()) (posNext 0) := by
  have hy' : activeOutput alg1Collective pos () = .move s := by
    rw [alg1_activeOutput_eq]; exact hy
  have hstrict : StrictValidMove pos (pos 0) (activeOutput alg1Collective pos ()) w := by
    rw [hy']
    exact ⟨hw_mem, hw_occ⟩
  have hvalid : ValidStep alg1Collective pos () posNext := by
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [hnext0]
      exact validMove_of_strictValidMove hstrict
    · rw [hnext0]
      exact ⟨fun hm ↦ (hnext_peb k).1 ((alg1_pebbleMoves_iff pos k).mp hm),
        fun hnm ↦ (hnext_peb k).2 (fun h ↦ hnm ((alg1_pebbleMoves_iff pos k).mpr h))⟩
  refine ⟨fun pos' hstep ↦ ?_, hvalid, hnext0 ▸ hstrict⟩
  have hmv := hstep.1
  rw [hy'] at hmv
  have hex : ∃ w' ∈ neighbors (pos 0), occupants pos w' = s := ⟨w, hw_mem, hw_occ⟩
  rw [validMove_move_of_exists hex] at hmv
  have h0eq : pos' 0 = w := hw_uniq (pos' 0) hmv.1 hmv.2
  funext i
  refine Fin.cases (h0eq.trans hnext0.symm) (fun k ↦ ?_) i
  by_cases hm : pebbleMoves alg1Collective pos () k
  · rw [(hstep.2 k).1 hm, h0eq, (hnext_peb k).1 ((alg1_pebbleMoves_iff pos k).mp hm)]
  · rw [(hstep.2 k).2 hm, (hnext_peb k).2 (fun h ↦ hm ((alg1_pebbleMoves_iff pos k).mpr h))]

private lemma step_0_1 :
    (∀ pos', ValidStep alg1Collective cfg0 () pos' → pos' = cfg1) ∧
    ValidStep alg1Collective cfg0 () cfg1 ∧
    StrictValidMove cfg0 (cfg0 0) (activeOutput alg1Collective cfg0 ()) (cfg1 0) := by
  refine det_step_check cfg0 cfg1 {2} (0, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k
    fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_1_2 :
    (∀ pos', ValidStep alg1Collective cfg1 () pos' → pos' = cfg2) ∧
    ValidStep alg1Collective cfg1 () cfg2 ∧
    StrictValidMove cfg1 (cfg1 0) (activeOutput alg1Collective cfg1 ()) (cfg2 0) := by
  refine det_step_check cfg1 cfg2 {3} (1, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k
    fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_2_branch :
    (∀ pos', ValidStep alg1Collective cfg2 () pos' → pos' = cfg3a ∨ pos' = cfg3b) ∧
    ValidStep alg1Collective cfg2 () cfg3a ∧
    ValidStep alg1Collective cfg2 () cfg3b ∧
    StrictValidMove cfg2 (cfg2 0) (activeOutput alg1Collective cfg2 ()) (cfg3a 0) ∧
    StrictValidMove cfg2 (cfg2 0) (activeOutput alg1Collective cfg2 ()) (cfg3b 0) := by
  have hy : activeOutput alg1Collective cfg2 () = .move ∅ := by
    rw [alg1_activeOutput_eq]; decide
  have hsa : StrictValidMove cfg2 (cfg2 0) (activeOutput alg1Collective cfg2 ()) (cfg3a 0) := by
    rw [hy]; exact ⟨by decide, by decide⟩
  have hsb : StrictValidMove cfg2 (cfg2 0) (activeOutput alg1Collective cfg2 ()) (cfg3b 0) := by
    rw [hy]; exact ⟨by decide, by decide⟩
  have hpm0 : ¬ pebbleMoves alg1Collective cfg2 () 0 := by
    rw [alg1_pebbleMoves_iff]; decide
  have hpm1 : ¬ pebbleMoves alg1Collective cfg2 () 1 := by
    rw [alg1_pebbleMoves_iff]; decide
  have hpm2 : pebbleMoves alg1Collective cfg2 () 2 := by
    rw [alg1_pebbleMoves_iff]; decide
  have hpm3 : ¬ pebbleMoves alg1Collective cfg2 () 3 := by
    rw [alg1_pebbleMoves_iff]; decide
  have hva : ValidStep alg1Collective cfg2 () cfg3a := by
    refine ⟨validMove_of_strictValidMove hsa, fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨fun h ↦ absurd h hpm0, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h hpm1, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ rfl, fun h ↦ absurd hpm2 h⟩
    · exact ⟨fun h ↦ absurd h hpm3, fun _ ↦ rfl⟩
  have hvb : ValidStep alg1Collective cfg2 () cfg3b := by
    refine ⟨validMove_of_strictValidMove hsb, fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨fun h ↦ absurd h hpm0, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h hpm1, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ rfl, fun h ↦ absurd hpm2 h⟩
    · exact ⟨fun h ↦ absurd h hpm3, fun _ ↦ rfl⟩
  refine ⟨fun pos' hstep ↦ ?_, hva, hvb, hsa, hsb⟩
  have hmv := hstep.1
  rw [hy] at hmv
  have hex : ∃ w' ∈ neighbors (cfg2 0), occupants cfg2 w' = ∅ :=
    ⟨(1, 1), by decide, by decide⟩
  rw [validMove_move_of_exists hex] at hmv
  rcases hmv with ⟨hw', hocc⟩
  rw [mem_neighbors_cases] at hw'
  rcases hw' with h0 | h0 | h0
  · exfalso; rw [h0] at hocc; exact absurd hocc (by decide)
  · refine Or.inr ?_
    funext i
    refine Fin.cases h0 (fun k ↦ ?_) i
    fin_cases k
    · exact ((hstep.2 0).2 hpm0).trans rfl
    · exact ((hstep.2 1).2 hpm1).trans rfl
    · exact ((hstep.2 2).1 hpm2).trans h0
    · exact ((hstep.2 3).2 hpm3).trans rfl
  · refine Or.inl ?_
    funext i
    refine Fin.cases h0 (fun k ↦ ?_) i
    fin_cases k
    · exact ((hstep.2 0).2 hpm0).trans rfl
    · exact ((hstep.2 1).2 hpm1).trans rfl
    · exact ((hstep.2 2).1 hpm2).trans h0
    · exact ((hstep.2 3).2 hpm3).trans rfl

private lemma step_3a_4a :
    (∀ pos', ValidStep alg1Collective cfg3a () pos' → pos' = cfg4a) ∧
    ValidStep alg1Collective cfg3a () cfg4a ∧
    StrictValidMove cfg3a (cfg3a 0) (activeOutput alg1Collective cfg3a ()) (cfg4a 0) := by
  refine det_step_check cfg3a cfg4a {4} (0, 1) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_4a_5a :
    (∀ pos', ValidStep alg1Collective cfg4a () pos' → pos' = cfg5a) ∧
    ValidStep alg1Collective cfg4a () cfg5a ∧
    StrictValidMove cfg4a (cfg4a 0) (activeOutput alg1Collective cfg4a ()) (cfg5a 0) := by
  refine det_step_check cfg4a cfg5a {3} (1, 1) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_5a_6a :
    (∀ pos', ValidStep alg1Collective cfg5a () pos' → pos' = cfg6a) ∧
    ValidStep alg1Collective cfg5a () cfg6a ∧
    StrictValidMove cfg5a (cfg5a 0) (activeOutput alg1Collective cfg5a ()) (cfg6a 0) := by
  refine det_step_check cfg5a cfg6a {2} (1, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_6a_7a :
    (∀ pos', ValidStep alg1Collective cfg6a () pos' → pos' = cfg7a) ∧
    ValidStep alg1Collective cfg6a () cfg7a ∧
    StrictValidMove cfg6a (cfg6a 0) (activeOutput alg1Collective cfg6a ()) (cfg7a 0) := by
  refine det_step_check cfg6a cfg7a ∅ (2, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_7a_8a :
    (∀ pos', ValidStep alg1Collective cfg7a () pos' → pos' = cfg8a) ∧
    ValidStep alg1Collective cfg7a () cfg8a ∧
    StrictValidMove cfg7a (cfg7a 0) (activeOutput alg1Collective cfg7a ()) (cfg8a 0) := by
  refine det_step_check cfg7a cfg8a {2} (1, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_8a_end :
    (∀ pos', ValidStep alg1Collective cfg8a () pos' → pos' = cfgEnd) ∧
    ValidStep alg1Collective cfg8a () cfgEnd ∧
    StrictValidMove cfg8a (cfg8a 0) (activeOutput alg1Collective cfg8a ()) (cfgEnd 0) := by
  refine det_step_check cfg8a cfgEnd {1} (0, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_3b_4b :
    (∀ pos', ValidStep alg1Collective cfg3b () pos' → pos' = cfg4b) ∧
    ValidStep alg1Collective cfg3b () cfg4b ∧
    StrictValidMove cfg3b (cfg3b 0) (activeOutput alg1Collective cfg3b ()) (cfg4b 0) := by
  refine det_step_check cfg3b cfg4b {2} (1, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_4b_5b :
    (∀ pos', ValidStep alg1Collective cfg4b () pos' → pos' = cfg5b) ∧
    ValidStep alg1Collective cfg4b () cfg5b ∧
    StrictValidMove cfg4b (cfg4b 0) (activeOutput alg1Collective cfg4b ()) (cfg5b 0) := by
  refine det_step_check cfg4b cfg5b {1} (0, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_5b_6b :
    (∀ pos', ValidStep alg1Collective cfg5b () pos' → pos' = cfg6b) ∧
    ValidStep alg1Collective cfg5b () cfg6b ∧
    StrictValidMove cfg5b (cfg5b 0) (activeOutput alg1Collective cfg5b ()) (cfg6b 0) := by
  refine det_step_check cfg5b cfg6b {4} (0, 1) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_6b_7b :
    (∀ pos', ValidStep alg1Collective cfg6b () pos' → pos' = cfg7b) ∧
    ValidStep alg1Collective cfg6b () cfg7b ∧
    StrictValidMove cfg6b (cfg6b 0) (activeOutput alg1Collective cfg6b ()) (cfg7b 0) := by
  refine det_step_check cfg6b cfg7b {1} (0, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_7b_8b :
    (∀ pos', ValidStep alg1Collective cfg7b () pos' → pos' = cfg8b) ∧
    ValidStep alg1Collective cfg7b () cfg8b ∧
    StrictValidMove cfg7b (cfg7b 0) (activeOutput alg1Collective cfg7b ()) (cfg8b 0) := by
  refine det_step_check cfg7b cfg8b {2} (1, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_8b_9b :
    (∀ pos', ValidStep alg1Collective cfg8b () pos' → pos' = cfg9b) ∧
    ValidStep alg1Collective cfg8b () cfg9b ∧
    StrictValidMove cfg8b (cfg8b 0) (activeOutput alg1Collective cfg8b ()) (cfg9b 0) := by
  refine det_step_check cfg8b cfg9b ∅ (1, 1) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private lemma step_9b_8a :
    (∀ pos', ValidStep alg1Collective cfg9b () pos' → pos' = cfg8a) ∧
    ValidStep alg1Collective cfg9b () cfg8a ∧
    StrictValidMove cfg9b (cfg9b 0) (activeOutput alg1Collective cfg9b ()) (cfg8a 0) := by
  refine det_step_check cfg9b cfg8a {2} (1, 0) (by decide) (by decide) (by decide) ?_ rfl ?_
  · intro w' hw' hocc
    rw [mem_neighbors_cases] at hw'
    rcases hw' with rfl | rfl | rfl <;> revert hocc <;> decide
  · intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

/-! ### Translation Lift and Single-Iteration Analysis -/

private lemma step_translate_unique (dx : ℤ) {c1 c2 : Config 4}
    (h : ∀ pos', ValidStep alg1Collective c1 () pos' → pos' = c2)
    {pos' : Config 4} (hstep : ValidStep alg1Collective (translatePos dx c1) () pos') :
    pos' = translatePos dx c2 := by
  have hback : translatePos dx (translatePos (-dx) pos') = pos' := by
    rw [translatePos_add, add_neg_cancel, translatePos_zero]
  rw [← hback] at hstep
  have hbase := (validStep_translatePos alg1Collective dx c1 (translatePos (-dx) pos') ()).mp hstep
  have heq := h (translatePos (-dx) pos') hbase
  rw [← hback, heq]

private lemma step_translate_branch (dx : ℤ) {pos' : Config 4}
    (hstep : ValidStep alg1Collective (translatePos dx cfg2) () pos') :
    pos' = translatePos dx cfg3a ∨ pos' = translatePos dx cfg3b := by
  have hback : translatePos dx (translatePos (-dx) pos') = pos' := by
    rw [translatePos_add, add_neg_cancel, translatePos_zero]
  rw [← hback] at hstep
  have hbase :=
    (validStep_translatePos alg1Collective dx cfg2 (translatePos (-dx) pos') ()).mp hstep
  rcases step_2_branch.1 (translatePos (-dx) pos') hbase with h | h
  · exact Or.inl (by rw [← hback, h])
  · exact Or.inr (by rw [← hback, h])

private lemma diameter_cfg_le_two :
    diameter cfg0 ≤ 2 ∧ diameter cfg1 ≤ 2 ∧ diameter cfg2 ≤ 2 ∧
    diameter cfg3a ≤ 2 ∧ diameter cfg4a ≤ 2 ∧ diameter cfg5a ≤ 2 ∧
    diameter cfg6a ≤ 2 ∧ diameter cfg7a ≤ 2 ∧ diameter cfg8a ≤ 2 ∧
    diameter cfg3b ≤ 2 ∧ diameter cfg4b ≤ 2 ∧ diameter cfg5b ≤ 2 ∧
    diameter cfg6b ≤ 2 ∧ diameter cfg7b ≤ 2 ∧ diameter cfg8b ≤ 2 ∧
    diameter cfg9b ≤ 2 := by
  decide

private lemma sum_fin_four_succ {α : Type*} [AddCommMonoid α] (f : Fin (4 + 1) → α) :
    ∑ i : Fin (4 + 1), f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simpa only [add_assoc] using Fin.sum_univ_five f

/-- Centroid of `alg1InitPos i` equals `(i - 1/5, 1/5)` (`main.tex:373`). -/
theorem coord_alg1InitPos (i : ℤ) :
    coord (alg1InitPos i) = ((i : ℚ) - 1 / 5, 1 / 5) := by
  have hbase : coord cfg0 = (-1 / 5, 1 / 5) := by
    rw [coord_eq_pair]
    simp only [sum_fin_four_succ, cfg0, mkCfg, yInt_mk_zero, yInt_mk_one]
    norm_num
  rw [alg1InitPos_eq, coord_translatePos, hbase]
  ext <;> ring

private lemma strictValidMove_translatePos (dx : ℤ) (c1 c2 : Config 4)
    (h : StrictValidMove c1 (c1 0) (activeOutput alg1Collective c1 ()) (c2 0)) :
    StrictValidMove (translatePos dx c1) ((translatePos dx c1) 0)
      (activeOutput alg1Collective (translatePos dx c1) ()) ((translatePos dx c2) 0) := by
  have hact : activeOutput alg1Collective (translatePos dx c1) () =
      activeOutput alg1Collective c1 () := by
    rw [alg1_activeOutput_eq, alg1_activeOutput_eq]
    change alg1ActiveOutput (observe (translatePos dx c1) (translateVertex dx (c1 0))) =
      alg1ActiveOutput (observe c1 (c1 0))
    rw [observe_translatePos]
  rw [hact]
  cases hy : activeOutput alg1Collective c1 () with
  | stay =>
    rw [hy] at h
    change c2 0 = c1 0 at h
    change translateVertex dx (c2 0) = translateVertex dx (c1 0)
    exact congrArg (translateVertex dx) h
  | move s =>
    rw [hy] at h
    change c2 0 ∈ neighbors (c1 0) ∧ occupants c1 (c2 0) = s at h
    change translateVertex dx (c2 0) ∈ neighbors (translateVertex dx (c1 0)) ∧
      occupants (translatePos dx c1) (translateVertex dx (c2 0)) = s
    refine ⟨?_, ?_⟩
    · rw [neighbors_translateVertex]
      exact Finset.mem_image_of_mem _ h.1
    · rw [occupants_translatePos]
      exact h.2

/-- One iteration of Algorithm 1 starting at time `t` in configuration `alg1InitPos i` completes
in either `9` steps (`if`-branch, lines 6–9) or `11` steps (`else`-branch, lines 11–16), arriving
at `alg1InitPos (i + 1)` while maintaining `diameter ≤ 2` and `StrictValidMove` at every step
(`main.tex:339-387`). -/
theorem alg1_iteration_strict {initPos : Config 4} (e : Execution alg1Collective initPos)
    (t : ℕ) (i : ℤ) (ht : e.pos t = alg1InitPos i) :
    ∃ dt : ℕ, (dt = 9 ∨ dt = 11) ∧
      e.pos (t + dt) = alg1InitPos (i + 1) ∧
      (∀ s : ℕ, s ≤ dt → diameter (e.pos (t + s)) ≤ 2) ∧
      ∀ s : ℕ, s < dt →
        StrictValidMove (e.pos (t + s)) (e.pos (t + s) 0)
          (activeOutput alg1Collective (e.pos (t + s)) (e.state (t + s)))
          (e.pos (t + s + 1) 0) := by
  have hstep : ∀ k : ℕ, ValidStep alg1Collective (e.pos k) () (e.pos (k + 1)) := fun k ↦
    e.step_valid k
  have ht' : e.pos t = translatePos i cfg0 := ht
  have h1 : e.pos (t + 1) = translatePos i cfg1 :=
    step_translate_unique i step_0_1.1 (ht' ▸ hstep t)
  have h2 : e.pos (t + 2) = translatePos i cfg2 :=
    step_translate_unique i step_1_2.1 (h1 ▸ hstep (t + 1))
  rcases step_translate_branch i (h2 ▸ hstep (t + 2)) with h3a | h3b
  · have h4a : e.pos (t + 4) = translatePos i cfg4a :=
      step_translate_unique i step_3a_4a.1 (h3a ▸ hstep (t + 3))
    have h5a : e.pos (t + 5) = translatePos i cfg5a :=
      step_translate_unique i step_4a_5a.1 (h4a ▸ hstep (t + 4))
    have h6a : e.pos (t + 6) = translatePos i cfg6a :=
      step_translate_unique i step_5a_6a.1 (h5a ▸ hstep (t + 5))
    have h7a : e.pos (t + 7) = translatePos i cfg7a :=
      step_translate_unique i step_6a_7a.1 (h6a ▸ hstep (t + 6))
    have h8a : e.pos (t + 8) = translatePos i cfg8a :=
      step_translate_unique i step_7a_8a.1 (h7a ▸ hstep (t + 7))
    have h9a : e.pos (t + 9) = translatePos i cfgEnd :=
      step_translate_unique i step_8a_end.1 (h8a ▸ hstep (t + 8))
    have hend : e.pos (t + 9) = alg1InitPos (i + 1) := by
      rw [h9a, cfgEnd_eq_translate, translatePos_add, alg1InitPos_eq]
    refine ⟨9, Or.inl rfl, hend, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hd := diameter_cfg_le_two
      interval_cases s
      · rw [Nat.add_zero, ht', diameter_translatePos]; exact hd.1
      · rw [h1, diameter_translatePos]; exact hd.2.1
      · rw [h2, diameter_translatePos]; exact hd.2.2.1
      · rw [h3a, diameter_translatePos]; exact hd.2.2.2.1
      · rw [h4a, diameter_translatePos]; exact hd.2.2.2.2.1
      · rw [h5a, diameter_translatePos]; exact hd.2.2.2.2.2.1
      · rw [h6a, diameter_translatePos]; exact hd.2.2.2.2.2.2.1
      · rw [h7a, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.1
      · rw [h8a, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.1
      · rw [hend, alg1InitPos_eq, diameter_translatePos]; exact hd.1
    · interval_cases s
      · rw [Nat.add_zero, ht', h1]
        exact strictValidMove_translatePos i cfg0 cfg1 step_0_1.2.2
      · rw [h1, h2]
        exact strictValidMove_translatePos i cfg1 cfg2 step_1_2.2.2
      · rw [h2, h3a]
        exact strictValidMove_translatePos i cfg2 cfg3a step_2_branch.2.2.2.1
      · rw [h3a, h4a]
        exact strictValidMove_translatePos i cfg3a cfg4a step_3a_4a.2.2
      · rw [h4a, h5a]
        exact strictValidMove_translatePos i cfg4a cfg5a step_4a_5a.2.2
      · rw [h5a, h6a]
        exact strictValidMove_translatePos i cfg5a cfg6a step_5a_6a.2.2
      · rw [h6a, h7a]
        exact strictValidMove_translatePos i cfg6a cfg7a step_6a_7a.2.2
      · rw [h7a, h8a]
        exact strictValidMove_translatePos i cfg7a cfg8a step_7a_8a.2.2
      · rw [h8a, h9a]
        exact strictValidMove_translatePos i cfg8a cfgEnd step_8a_end.2.2
  · have h4b : e.pos (t + 4) = translatePos i cfg4b :=
      step_translate_unique i step_3b_4b.1 (h3b ▸ hstep (t + 3))
    have h5b : e.pos (t + 5) = translatePos i cfg5b :=
      step_translate_unique i step_4b_5b.1 (h4b ▸ hstep (t + 4))
    have h6b : e.pos (t + 6) = translatePos i cfg6b :=
      step_translate_unique i step_5b_6b.1 (h5b ▸ hstep (t + 5))
    have h7b : e.pos (t + 7) = translatePos i cfg7b :=
      step_translate_unique i step_6b_7b.1 (h6b ▸ hstep (t + 6))
    have h8b : e.pos (t + 8) = translatePos i cfg8b :=
      step_translate_unique i step_7b_8b.1 (h7b ▸ hstep (t + 7))
    have h9b : e.pos (t + 9) = translatePos i cfg9b :=
      step_translate_unique i step_8b_9b.1 (h8b ▸ hstep (t + 8))
    have h10b : e.pos (t + 10) = translatePos i cfg8a :=
      step_translate_unique i step_9b_8a.1 (h9b ▸ hstep (t + 9))
    have h11b : e.pos (t + 11) = translatePos i cfgEnd :=
      step_translate_unique i step_8a_end.1 (h10b ▸ hstep (t + 10))
    have hend : e.pos (t + 11) = alg1InitPos (i + 1) := by
      rw [h11b, cfgEnd_eq_translate, translatePos_add, alg1InitPos_eq]
    refine ⟨11, Or.inr rfl, hend, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hd := diameter_cfg_le_two
      interval_cases s
      · rw [Nat.add_zero, ht', diameter_translatePos]; exact hd.1
      · rw [h1, diameter_translatePos]; exact hd.2.1
      · rw [h2, diameter_translatePos]; exact hd.2.2.1
      · rw [h3b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.2.1
      · rw [h4b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.2.2.1
      · rw [h5b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [h6b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [h7b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [h8b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [h9b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      · rw [h10b, diameter_translatePos]; exact hd.2.2.2.2.2.2.2.2.1
      · rw [hend, alg1InitPos_eq, diameter_translatePos]; exact hd.1
    · interval_cases s
      · rw [Nat.add_zero, ht', h1]
        exact strictValidMove_translatePos i cfg0 cfg1 step_0_1.2.2
      · rw [h1, h2]
        exact strictValidMove_translatePos i cfg1 cfg2 step_1_2.2.2
      · rw [h2, h3b]
        exact strictValidMove_translatePos i cfg2 cfg3b step_2_branch.2.2.2.2
      · rw [h3b, h4b]
        exact strictValidMove_translatePos i cfg3b cfg4b step_3b_4b.2.2
      · rw [h4b, h5b]
        exact strictValidMove_translatePos i cfg4b cfg5b step_4b_5b.2.2
      · rw [h5b, h6b]
        exact strictValidMove_translatePos i cfg5b cfg6b step_5b_6b.2.2
      · rw [h6b, h7b]
        exact strictValidMove_translatePos i cfg6b cfg7b step_6b_7b.2.2
      · rw [h7b, h8b]
        exact strictValidMove_translatePos i cfg7b cfg8b step_7b_8b.2.2
      · rw [h8b, h9b]
        exact strictValidMove_translatePos i cfg8b cfg9b step_8b_9b.2.2
      · rw [h9b, h10b]
        exact strictValidMove_translatePos i cfg9b cfg8a step_9b_8a.2.2
      · rw [h10b, h11b]
        exact strictValidMove_translatePos i cfg8a cfgEnd step_8a_end.2.2

/-- One iteration of Algorithm 1 starting at time `t` in configuration `alg1InitPos i` completes
in either `9` steps (`if`-branch, lines 6–9) or `11` steps (`else`-branch, lines 11–16), arriving
at `alg1InitPos (i + 1)` while maintaining `diameter ≤ 2` at every intermediate step
(`main.tex:339-387`). -/
theorem alg1_iteration {initPos : Config 4} (e : Execution alg1Collective initPos)
    (t : ℕ) (i : ℤ) (ht : e.pos t = alg1InitPos i) :
    ∃ dt : ℕ, (dt = 9 ∨ dt = 11) ∧
      e.pos (t + dt) = alg1InitPos (i + 1) ∧
      ∀ s : ℕ, s ≤ dt → diameter (e.pos (t + s)) ≤ 2 := by
  obtain ⟨dt, hdt, hend, hdiam, _⟩ := alg1_iteration_strict e t i ht
  exact ⟨dt, hdt, hend, hdiam⟩

/-- Every execution of `alg1Collective` starting from `alg1InitPos i` satisfies strict neighbor
matching (`StrictValidMove`) at every time step `t : ℕ`, never invoking the stay-in-place fallback
of `ValidMove`. -/
theorem alg1_strictValidMove_all (i : ℤ) (e : Execution alg1Collective (alg1InitPos i))
    (t : ℕ) :
    StrictValidMove (e.pos t) (e.pos t 0)
      (activeOutput alg1Collective (e.pos t) (e.state t)) (e.pos (t + 1) 0) := by
  classical
  let stepRec : ∀ k : ℕ, { τ : ℕ // e.pos τ = alg1InitPos (i + k) } := fun k ↦
    Nat.rec ⟨0, by simpa using e.pos_zero⟩
      (fun m ih ↦
        let hiter := alg1_iteration_strict e ih.1 (i + m) ih.2
        ⟨ih.1 + hiter.choose, by
          have heq : (i + (m : ℤ)) + 1 = i + ((m + 1 : ℕ) : ℤ) := by omega
          rw [← heq]
          exact hiter.choose_spec.2.1⟩) k
  let T : ℕ → ℕ := fun k ↦ (stepRec k).1
  have hT_pos : ∀ k : ℕ, e.pos (T k) = alg1InitPos (i + k) := fun k ↦ (stepRec k).2
  have hT_strict : ∀ k : ℕ,
      0 < T (k + 1) - T k ∧
      ∀ s : ℕ, s < T (k + 1) - T k →
        StrictValidMove (e.pos (T k + s)) (e.pos (T k + s) 0)
          (activeOutput alg1Collective (e.pos (T k + s)) (e.state (T k + s)))
          (e.pos (T k + s + 1) 0) := by
    intro k
    have hspec := (alg1_iteration_strict e (T k) (i + k) (hT_pos k)).choose_spec
    have hdiff : T (k + 1) - T k =
        (alg1_iteration_strict e (T k) (i + k) (hT_pos k)).choose := by
      change (T k + (alg1_iteration_strict e (T k) (i + k) (hT_pos k)).choose) - T k = _
      omega
    rw [hdiff]
    exact ⟨by rcases hspec.1 with h9 | h11 <;> omega, hspec.2.2.2⟩
  have hT_gt : ∀ k : ℕ, T k < T (k + 1) := by
    intro k
    have hpos := (hT_strict k).1
    have hle : T k ≤ T (k + 1) := Nat.le_add_right _ _
    omega
  have hT_ge : ∀ k : ℕ, k ≤ T k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have := hT_gt k
      omega
  have hex : ∃ k : ℕ, t < T (k + 1) := ⟨t, lt_of_le_of_lt (hT_ge t) (hT_gt t)⟩
  set k : ℕ := Nat.find hex with hk_def
  have hlt : t < T (k + 1) := Nat.find_spec hex
  have hge : T k ≤ t := by
    cases hk : k with
    | zero => exact Nat.zero_le t
    | succ m =>
      have hmlt : m < Nat.find hex := by rw [← hk_def, hk]; exact Nat.lt_succ_self m
      have hnot : ¬ (t < T (m + 1)) := Nat.find_min hex hmlt
      omega
  have hs : t - T k < T (k + 1) - T k := by omega
  have hrew : T k + (t - T k) = t := by omega
  have hres := (hT_strict k).2 (t - T k) hs
  rwa [hrew] at hres

/-! ### Main Positive Result: Directed Movement of Algorithm 1 and Theorem 2 -/

/-- For every starting column `i : ℤ`, `alg1Collective` performs directed movement from
`alg1InitPos i`, with diameter `≤ 2`, iteration lengths in `{9, 11}`, and per-iteration
displacement `(1, 0)` (`main.tex:372-388`). -/
theorem alg1_isDirected (i : ℤ) : IsDirectedCollective alg1Collective (alg1InitPos i) := by
  intro e
  classical
  let stepRec : ∀ k : ℕ, { t : ℕ // e.pos t = alg1InitPos (i + k) } := fun k ↦
    Nat.rec ⟨0, by simpa using e.pos_zero⟩
      (fun m ih ↦
        let hiter := alg1_iteration e ih.1 (i + m) ih.2
        ⟨ih.1 + hiter.choose, by
          have heq : (i + (m : ℤ)) + 1 = i + ((m + 1 : ℕ) : ℤ) := by omega
          rw [← heq]
          exact hiter.choose_spec.2.1⟩) k
  let T : ℕ → ℕ := fun k ↦ (stepRec k).1
  have hT_pos : ∀ k : ℕ, e.pos (T k) = alg1InitPos (i + k) := fun k ↦ (stepRec k).2
  have hT_step : ∀ k : ℕ,
      (T (k + 1) - T k = 9 ∨ T (k + 1) - T k = 11) ∧
      ∀ s : ℕ, s ≤ T (k + 1) - T k → diameter (e.pos (T k + s)) ≤ 2 := by
    intro k
    have hspec := (alg1_iteration e (T k) (i + k) (hT_pos k)).choose_spec
    have hdiff : T (k + 1) - T k = (alg1_iteration e (T k) (i + k) (hT_pos k)).choose := by
      change (T k + (alg1_iteration e (T k) (i + k) (hT_pos k)).choose) - T k = _
      omega
    rw [hdiff]
    exact ⟨hspec.1, hspec.2.2⟩
  have hT_gt : ∀ k : ℕ, T k < T (k + 1) := by
    intro k
    have hdt := (hT_step k).1
    have hle : T k ≤ T (k + 1) := Nat.le_add_right _ _
    omega
  have hT_ge : ∀ k : ℕ, k ≤ T k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have := hT_gt k
      omega
  refine ⟨2, 11, (1, 0), by decide, ?_, T, rfl, ?_, ?_⟩
  · intro t
    have hex : ∃ k : ℕ, t < T (k + 1) := ⟨t, lt_of_le_of_lt (hT_ge t) (hT_gt t)⟩
    set k : ℕ := Nat.find hex with hk_def
    have hlt : t < T (k + 1) := Nat.find_spec hex
    have hge : T k ≤ t := by
      cases hk : k with
      | zero => exact Nat.zero_le t
      | succ m =>
        have hmlt : m < Nat.find hex := by rw [← hk_def, hk]; exact Nat.lt_succ_self m
        have hnot : ¬ (t < T (m + 1)) := Nat.find_min hex hmlt
        omega
    have hs : t - T k ≤ T (k + 1) - T k := by omega
    have hrew : T k + (t - T k) = t := by omega
    rw [← hrew]
    exact (hT_step k).2 (t - T k) hs
  · intro k
    have hdt := (hT_step k).1
    omega
  · intro k
    rw [hT_pos (k + 1), hT_pos k, coord_alg1InitPos, coord_alg1InitPos]
    ext
    · simp only [Prod.fst_sub]; push_cast; ring
    · simp only [Prod.snd_sub]; norm_num

/-- **Theorem 2** (`main.tex:289-291`): there exists a collective of one compassless automaton
and four pebbles that performs directed movement on the square lattice of width `2`. -/
theorem theorem_two :
    ∃ (A : Collective.{0} 4) (initPos : Config 4), IsDirectedCollective A initPos :=
  ⟨alg1Collective, alg1InitPos 0, alg1_isDirected 0⟩

/-! ### Explicit Branch-1 and Branch-2 Executions (Non-Vacuity of Algorithm 1) -/

/-- Periodic `9`-step configuration schedule realizing the `if`-branch of Algorithm 1 in every
iteration. -/
def alg1Branch1Pos (t : ℕ) : Config 4 :=
  let k : ℤ := ((t / 9 : ℕ) : ℤ)
  let r : ℕ := t % 9
  translatePos k (match r with
    | 0 => cfg0
    | 1 => cfg1
    | 2 => cfg2
    | 3 => cfg3a
    | 4 => cfg4a
    | 5 => cfg5a
    | 6 => cfg6a
    | 7 => cfg7a
    | _ => cfg8a)

/-- Valid execution of `alg1Collective` taking the `9`-step `if`-branch in every iteration. -/
def alg1Branch1Exec : Execution alg1Collective (alg1InitPos 0) where
  pos := alg1Branch1Pos
  state := fun _ ↦ alg1Collective.active.init
  pos_zero := by simp [alg1Branch1Pos, alg1InitPos_eq]
  state_zero := rfl
  state_succ := fun _ ↦ rfl
  step_valid t := by
    have hq_lt : t % 9 < 8 → (t + 1) / 9 = t / 9 ∧ (t + 1) % 9 = t % 9 + 1 := fun h ↦ by omega
    have hq_eq : t % 9 = 8 → (t + 1) / 9 = t / 9 + 1 ∧ (t + 1) % 9 = 0 := fun h ↦ by omega
    by_cases h8 : t % 9 = 8
    · obtain ⟨hd, hm⟩ := hq_eq h8
      dsimp only [alg1Branch1Pos]
      rw [h8, hd, hm]
      change ValidStep alg1Collective (translatePos ((t / 9 : ℕ) : ℤ) cfg8a)
        alg1Collective.active.init (translatePos ((t / 9 + 1 : ℕ) : ℤ) cfg0)
      have heq : translatePos ((t / 9 + 1 : ℕ) : ℤ) cfg0 =
          translatePos ((t / 9 : ℕ) : ℤ) cfgEnd := by
        rw [cfgEnd_eq_translate, translatePos_add]
        congr 1
      rw [heq]
      exact (validStep_translatePos alg1Collective ((t / 9 : ℕ) : ℤ) cfg8a cfgEnd
        alg1Collective.active.init).mpr step_8a_end.2.1
    · have hlt : t % 9 < 8 := by omega
      obtain ⟨hd, hm⟩ := hq_lt hlt
      dsimp only [alg1Branch1Pos]
      rw [hd, hm]
      refine (validStep_translatePos alg1Collective ((t / 9 : ℕ) : ℤ) _ _
        alg1Collective.active.init).mpr ?_
      generalize hr : t % 9 = r at hlt
      interval_cases r
      · exact step_0_1.2.1
      · exact step_1_2.2.1
      · exact step_2_branch.2.1
      · exact step_3a_4a.2.1
      · exact step_4a_5a.2.1
      · exact step_5a_6a.2.1
      · exact step_6a_7a.2.1
      · exact step_7a_8a.2.1

/-- Periodic `11`-step configuration schedule realizing the `else`-branch of Algorithm 1 in every
iteration. -/
def alg1Branch2Pos (t : ℕ) : Config 4 :=
  let k : ℤ := ((t / 11 : ℕ) : ℤ)
  let r : ℕ := t % 11
  translatePos k (match r with
    | 0 => cfg0
    | 1 => cfg1
    | 2 => cfg2
    | 3 => cfg3b
    | 4 => cfg4b
    | 5 => cfg5b
    | 6 => cfg6b
    | 7 => cfg7b
    | 8 => cfg8b
    | 9 => cfg9b
    | _ => cfg8a)

/-- Valid execution of `alg1Collective` taking the `11`-step `else`-branch in every iteration. -/
def alg1Branch2Exec : Execution alg1Collective (alg1InitPos 0) where
  pos := alg1Branch2Pos
  state := fun _ ↦ alg1Collective.active.init
  pos_zero := by simp [alg1Branch2Pos, alg1InitPos_eq]
  state_zero := rfl
  state_succ := fun _ ↦ rfl
  step_valid t := by
    have hq_lt : t % 11 < 10 → (t + 1) / 11 = t / 11 ∧ (t + 1) % 11 = t % 11 + 1 :=
      fun h ↦ by omega
    have hq_eq : t % 11 = 10 → (t + 1) / 11 = t / 11 + 1 ∧ (t + 1) % 11 = 0 :=
      fun h ↦ by omega
    by_cases h10 : t % 11 = 10
    · obtain ⟨hd, hm⟩ := hq_eq h10
      dsimp only [alg1Branch2Pos]
      rw [h10, hd, hm]
      change ValidStep alg1Collective (translatePos ((t / 11 : ℕ) : ℤ) cfg8a)
        alg1Collective.active.init (translatePos ((t / 11 + 1 : ℕ) : ℤ) cfg0)
      have heq : translatePos ((t / 11 + 1 : ℕ) : ℤ) cfg0 =
          translatePos ((t / 11 : ℕ) : ℤ) cfgEnd := by
        rw [cfgEnd_eq_translate, translatePos_add]
        congr 1
      rw [heq]
      exact (validStep_translatePos alg1Collective ((t / 11 : ℕ) : ℤ) cfg8a cfgEnd
        alg1Collective.active.init).mpr step_8a_end.2.1
    · have hlt : t % 11 < 10 := by omega
      obtain ⟨hd, hm⟩ := hq_lt hlt
      dsimp only [alg1Branch2Pos]
      rw [hd, hm]
      refine (validStep_translatePos alg1Collective ((t / 11 : ℕ) : ℤ) _ _
        alg1Collective.active.init).mpr ?_
      generalize hr : t % 11 = r at hlt
      interval_cases r
      · exact step_0_1.2.1
      · exact step_1_2.2.1
      · exact step_2_branch.2.2.1
      · exact step_3b_4b.2.1
      · exact step_4b_5b.2.1
      · exact step_5b_6b.2.1
      · exact step_6b_7b.2.1
      · exact step_7b_8b.2.1
      · exact step_8b_9b.2.1
      · exact step_9b_8a.2.1

/-- Non-vacuity witness: `alg1Collective` admits a `9`-step uniform execution (the `if`-branch)
and an `11`-step uniform execution (the `else`-branch), both strictly directed. -/
theorem alg1_both_branches_exist :
    IsDirectedExec alg1Branch1Exec ∧ IsDirectedExec alg1Branch2Exec :=
  ⟨alg1_isDirected 0 alg1Branch1Exec, alg1_isDirected 0 alg1Branch2Exec⟩

/-- Both explicit branch executions (`alg1Branch1Exec` with period `9` and `alg1Branch2Exec` with
period `11`) satisfy uniform directed movement (`main.tex:144`). -/
theorem alg1_branches_uniform :
    IsUniformDirectedExec alg1Branch1Exec ∧ IsUniformDirectedExec alg1Branch2Exec := by
  have hd := diameter_cfg_le_two
  constructor
  · refine ⟨2, 9, (1, 0), by decide, by decide, ?_, fun k ↦ 9 * k, rfl, ?_, ?_⟩
    · intro t
      change diameter (alg1Branch1Pos t) ≤ 2
      dsimp only [alg1Branch1Pos]
      rw [diameter_translatePos]
      have hrm : t % 9 < 9 := Nat.mod_lt t (by omega)
      generalize t % 9 = r at hrm
      interval_cases r
      · exact hd.1
      · exact hd.2.1
      · exact hd.2.2.1
      · exact hd.2.2.2.1
      · exact hd.2.2.2.2.1
      · exact hd.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.1
    · intro k; dsimp only; omega
    · intro k
      have hpos : ∀ m : ℕ, alg1Branch1Exec.pos (9 * m) = alg1InitPos (m : ℤ) := fun m ↦ by
        change alg1Branch1Pos (9 * m) = alg1InitPos (m : ℤ)
        simp [alg1Branch1Pos, alg1InitPos_eq, Nat.mul_mod_right]
      rw [hpos (k + 1), hpos k, coord_alg1InitPos, coord_alg1InitPos]
      ext
      · simp only [Prod.fst_sub]; push_cast; ring
      · simp only [Prod.snd_sub]; norm_num
  · refine ⟨2, 11, (1, 0), by decide, by decide, ?_, fun k ↦ 11 * k, rfl, ?_, ?_⟩
    · intro t
      change diameter (alg1Branch2Pos t) ≤ 2
      dsimp only [alg1Branch2Pos]
      rw [diameter_translatePos]
      have hrm : t % 11 < 11 := Nat.mod_lt t (by omega)
      generalize t % 11 = r at hrm
      interval_cases r
      · exact hd.1
      · exact hd.2.1
      · exact hd.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      · exact hd.2.2.2.2.2.2.2.2.1
    · intro k; dsimp only; omega
    · intro k
      have hpos : ∀ m : ℕ, alg1Branch2Exec.pos (11 * m) = alg1InitPos (m : ℤ) := fun m ↦ by
        change alg1Branch2Pos (11 * m) = alg1InitPos (m : ℤ)
        simp [alg1Branch2Pos, alg1InitPos_eq, Nat.mul_mod_right]
      rw [hpos (k + 1), hpos k, coord_alg1InitPos, coord_alg1InitPos]
      ext
      · simp only [Prod.fst_sub]; push_cast; ring
      · simp only [Prod.snd_sub]; norm_num

/-- Mixed execution of `alg1Collective` taking the `11`-step `else`-branch in iteration `0` and
the `9`-step `if`-branch in every subsequent iteration `k ≥ 1`. -/
def alg1MixedPos (t : ℕ) : Config 4 :=
  if t ≤ 11 then alg1Branch2Pos t else translatePos 1 (alg1Branch1Pos (t - 11))

/-- Valid execution of `alg1Collective` taking the `else`-branch in iteration `0` and the
`if`-branch in all subsequent iterations (used in `FormalizationNotes.lean`). -/
def alg1MixedExec : Execution alg1Collective (alg1InitPos 0) where
  pos := alg1MixedPos
  state := fun _ ↦ alg1Collective.active.init
  pos_zero := by simp [alg1MixedPos, alg1Branch2Pos, alg1InitPos_eq]
  state_zero := rfl
  state_succ := fun _ ↦ rfl
  step_valid t := by
    by_cases hlt : t < 11
    · have h1 : t ≤ 11 := Nat.le_of_lt hlt
      have h2 : t + 1 ≤ 11 := hlt
      simp only [alg1MixedPos, h1, h2, ↓reduceIte]
      exact alg1Branch2Exec.step_valid t
    · by_cases heq : t = 11
      · subst heq
        have h11 : alg1MixedPos 11 = translatePos 1 cfg0 := by
          simp [alg1MixedPos, alg1Branch2Pos]
        have h12 : alg1MixedPos 12 = translatePos 1 cfg1 := by
          have hnot : ¬ (12 ≤ 11) := by omega
          simp only [alg1MixedPos, hnot, ↓reduceIte, alg1Branch1Pos]
          rw [translatePos_add]
          rfl
        rw [h11, h12]
        exact (validStep_translatePos alg1Collective 1 cfg0 cfg1
          alg1Collective.active.init).mpr step_0_1.2.1
      · have hgt : 11 < t := by omega
        have hn1 : ¬ (t ≤ 11) := by omega
        have hn2 : ¬ (t + 1 ≤ 11) := by omega
        have hsub : t + 1 - 11 = (t - 11) + 1 := by omega
        simp only [alg1MixedPos, hn1, hn2, ↓reduceIte, hsub]
        exact (validStep_translatePos alg1Collective 1 _ _
          alg1Collective.active.init).mpr (alg1Branch1Exec.step_valid (t - 11))

/-- At `t = 9` in `alg1MixedExec`, the second coordinate of the centroid equals `2 / 5`. -/
theorem coord_snd_alg1MixedExec_nine : (coord (alg1MixedExec.pos 9)).2 = 2 / 5 := by
  have h9 : alg1MixedExec.pos 9 = translatePos 0 cfg9b := rfl
  rw [h9, coord_translatePos, coord_snd_eq]
  simp only [sum_fin_four_succ, cfg9b, mkCfg, yInt_mk_zero, yInt_mk_one]
  norm_num

/-- For every time `t > 9` in `alg1MixedExec`, the second coordinate of the centroid equals
either `1 / 5` or `3 / 5`. -/
theorem coord_snd_alg1MixedExec_gt_nine {t : ℕ} (ht : 9 < t) :
    (coord (alg1MixedExec.pos t)).2 = 1 / 5 ∨ (coord (alg1MixedExec.pos t)).2 = 3 / 5 := by
  have hy_cfg :
      (coord cfg0).2 = 1 / 5 ∧ (coord cfg1).2 = 1 / 5 ∧ (coord cfg2).2 = 1 / 5 ∧
      (coord cfg3a).2 = 3 / 5 ∧ (coord cfg4a).2 = 3 / 5 ∧ (coord cfg5a).2 = 3 / 5 ∧
      (coord cfg6a).2 = 1 / 5 ∧ (coord cfg7a).2 = 1 / 5 ∧ (coord cfg8a).2 = 1 / 5 := by
    simp only [coord_snd_eq, sum_fin_four_succ, cfg0, cfg1, cfg2, cfg3a, cfg4a, cfg5a, cfg6a,
      cfg7a, cfg8a, mkCfg, yInt_mk_zero, yInt_mk_one]
    norm_num
  by_cases h10 : t = 10
  · subst h10
    have hpos : alg1MixedExec.pos 10 = translatePos 0 cfg8a := rfl
    rw [hpos, coord_translatePos]
    exact Or.inl hy_cfg.2.2.2.2.2.2.2.2
  · by_cases h11 : t = 11
    · subst h11
      have hpos : alg1MixedExec.pos 11 = translatePos 1 cfg0 := by
        simp [alg1MixedExec, alg1MixedPos, alg1Branch2Pos]
      rw [hpos, coord_translatePos]
      exact Or.inl hy_cfg.1
    · have hgt : 11 < t := by omega
      have hn : ¬ (t ≤ 11) := by omega
      change (coord (alg1MixedPos t)).2 = 1 / 5 ∨ (coord (alg1MixedPos t)).2 = 3 / 5
      simp only [alg1MixedPos, hn, ↓reduceIte, coord_translatePos, alg1Branch1Pos]
      have hrm : (t - 11) % 9 < 9 := Nat.mod_lt _ (by omega)
      generalize hr : (t - 11) % 9 = r at hrm
      interval_cases r
      · exact Or.inl hy_cfg.1
      · exact Or.inl hy_cfg.2.1
      · exact Or.inl hy_cfg.2.2.1
      · exact Or.inr hy_cfg.2.2.2.1
      · exact Or.inr hy_cfg.2.2.2.2.1
      · exact Or.inr hy_cfg.2.2.2.2.2.1
      · exact Or.inl hy_cfg.2.2.2.2.2.2.1
      · exact Or.inl hy_cfg.2.2.2.2.2.2.2.1
      · exact Or.inl hy_cfg.2.2.2.2.2.2.2.2

end Papers.arxiv_2309_00292
