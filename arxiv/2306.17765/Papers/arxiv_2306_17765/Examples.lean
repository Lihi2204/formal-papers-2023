module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17765.SpecSMS.Theorems
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Paper Examples and Non-Vacuity Witnesses

This module formalizes the concrete worked examples from *Speculative SAT Modulo SAT*
(`arXiv:2306.17765`) and provides unconditional, non-degenerate joint-hypothesis non-vacuity
witnesses for every headline theorem in the formalization:

* **Example 3 (`main.tex:478-529`)**: a concrete 2-module satisfiable query (`a` local to `S_m`,
  `z` local to `S_s`, `i, j, k` shared) together with an explicit `SpecStep` trace entering
  speculation (`SPECM_m`), building the exact trail table of Example 3, triggering `REFINE` upon
  conflict in clause (4), and reaching `⟨F, F⟩` (plus a `GuidedStep` trace via `example6NextSplit`).
* **Figure 2 (`fig:drup`, `main.tex:730-760`) & Example 4 (`main.tex:809-821`)**: the exact 18-step
  modular DRUP proof over 9 variables (`s₁..s₄` shared, `l_{a1}, l_{a2}` local to `S_s`,
  `l_{b1}..l_{b3}` local to `S_m`), proved to satisfy `IsStrictModDRUPProofOf`, monolithic
  `ValidDRUP (modDRUP2DRUP ...)`, trimming preservation (including with redundant/deleted steps),
  and exact Algorithm 3 Craig interpolant extraction `(s₂ ⇒ s₃) ⇒ (s₁ ⇒ s₄)`.
* **Joint non-vacuity witnesses** for Theorems 1–5, repaired Lemma 1, and Lemmas 2–3.

## Main definitions

* `ex3PhiS`, `ex3PhiM`, `ex3I`: Example 3 (`main.tex:478-529`) modular SAT query.
* `fig2PhiS`, `fig2PhiM`, `fig2I`, `fig2Proof`: Figure 2 (`fig:drup`, `main.tex:730-760`) modular
  SAT query and 18-step modular DRUP proof.

## Main results

* `ex3_specsms_sat_trace`: explicit `specSMS` run exercising speculation, `REFINE`, and `⟨F, F⟩`.
* `ex3_guided_speculate_trace`: explicit `GuidedStep` prefix guided by `example6NextSplit`.
* `fig2Proof_strict`, `fig2Proof_modDRUP2DRUP_valid`, `fig2Proof_unsat`: Figure 2 validity,
  monolithic conversion (Lemma 1), and unsatisfiability (Theorem 2).
* `fig2Proof_example4_interpolant`: Example 4 (`main.tex:809-821`) verifying Algorithm 3 outputs
  `(s₂ ⇒ s₃) ⇒ (s₁ ⇒ s₄)` and satisfies `IsInterpolant` (Theorem 5).
* `fig2_specsms_produces_modDRUP_and_interpolant`: non-vacuity witness for Theorems 1, 3, 4, and 5
  on the unsatisfiable 9-variable query of Figure 2.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section Example3

/-! ### Example 3 (`main.tex:478-529`): Speculation and Refinement

Variable encoding (`ℕ`): `0 = a` (local to `S_m`), `1 = i`, `2 = j`, `3 = k` (shared),
`4 = z` (local to `S_s`). -/

/-- Clause (1) of Example 3: `¬a ∨ i ∨ ¬j` (`main.tex:492`). -/
@[expose] def ex3C1 : Clause ℕ := [(0, false), (1, true), (2, false)]

/-- Clause (2) of Example 3: `j ∨ k` (`main.tex:493`). -/
@[expose] def ex3C2 : Clause ℕ := [(2, true), (3, true)]

/-- Clause (3) of Example 3: `¬z ∨ ¬i` (`main.tex:484`). -/
@[expose] def ex3C3 : Clause ℕ := [(4, false), (1, false)]

/-- Clause (4) of Example 3: `i ∨ j ∨ ¬k` (`main.tex:485`). -/
@[expose] def ex3C4 : Clause ℕ := [(1, true), (2, true), (3, false)]

/-- Secondary formula `Φ_s(i, j, k, z)` of Example 3 (`main.tex:482-486`). -/
@[expose] def ex3PhiS : CNF ℕ := [ex3C3, ex3C4]

/-- Main formula `Φ_m(a, i, j, k)` of Example 3 (`main.tex:490-494`). -/
@[expose] def ex3PhiM : CNF ℕ := [ex3C1, ex3C2]

/-- Interface predicate `I = {i, j, k}` of Example 3. -/
@[expose] def ex3I (v : ℕ) : Bool := v == 1 || v == 2 || v == 3

/-- Interface validity for Example 3. -/
theorem ex3_validInterface : ValidInterface ex3PhiS ex3PhiM ex3I := by
  intro v hvS hvM
  revert v hvS hvM
  decide

/-- Concrete `specSMS` run on Example 3 (`main.tex:478-529`):
1. `S_m` decides `a` (`0 ↦ true`),
2. `SPECM_m` enters speculation `.speculate 1`,
3. `S_s` decides `z` (`4 ↦ true`), propagates `¬i` via (3), `S_m` propagates `¬j` via (1) and `k`
   via (2) (matching the trail table at `main.tex:503-511`),
4. `S_s` hits conflict in clause (4), Algorithm 1 (`reasonFromM`) fails because `a ∉ I`, triggering
   `REFINE` back to `.normal` with a new shared decision in `S_m`,
5. `S_m` and `S_s` extend the refined assignment to `⟨F, F⟩` (`.sat`), witnessing satisfiability
   via `joinTrails`. -/
theorem ex3_specsms_sat_trace :
    ∃ dbS dbM T log,
      SpecReachable ex3PhiS ex3PhiM ex3I (.running .sat dbS dbM T log) ∧
      (ex3PhiS ++ ex3PhiM).eval (joinTrails (trailS T) (trailM T)) = true := by
  let log0 := initDRUPLog ex3PhiS ex3PhiM
  let T1 : JointTrail ℕ := [.decideM (0, true) false]
  let T2 : JointTrail ℕ := .decideS (4, true) false :: T1
  let T3 : JointTrail ℕ := .propS (1, false) ex3C3 true :: T2
  let T4 : JointTrail ℕ := .propM (2, false) ex3C1 true :: T3
  let T5 : JointTrail ℕ := .propM (3, true) ex3C2 true :: T4
  -- Step 1: S_m decides `a`
  have hs1 : SpecStep ex3PhiS ex3PhiM ex3I (initSpecSMS ex3PhiS ex3PhiM)
      (.running .normal ex3PhiS ex3PhiM T1 log0) :=
    SpecStep.decideM (l := (0, true)) (Or.inl rfl) (by decide) (by decide) (by decide)
  -- Step 2: SPECM_m enters speculation at boundary length 1
  have hq1 : NoConflictOrUnitM ex3PhiM T1 := by
    refine ⟨?_, ?_⟩
    · intro c hc hF
      simp only [ex3PhiM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have h := hF (1, true) (by decide)
        simp [T1, Std.Sat.Literal.negate] at h
      · have h := hF (2, true) (by decide)
        simp [T1, Std.Sat.Literal.negate] at h
    · intro c hc l hl hnot
      simp only [ex3PhiM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [ex3C1, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exfalso; exact hnot (by decide)
        · exact ⟨(2, false), by decide, by decide, by decide⟩
        · exact ⟨(1, true), by decide, by decide, by decide⟩
      · simp only [ex3C2, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨(3, true), by decide, by decide, by decide⟩
        · exact ⟨(2, true), by decide, by decide, by decide⟩
  have hs2 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running .normal ex3PhiS ex3PhiM T1 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T1 log0) :=
    SpecStep.speculate hq1
  -- Step 3: S_s decides `z`
  have hs3 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.speculate 1) ex3PhiS ex3PhiM T1 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T2 log0) :=
    SpecStep.decideS (l := (4, true)) (Or.inl ⟨1, rfl⟩) (by decide) (by decide) (by decide)
  -- Step 4: S_s propagates `¬i` from clause (3)
  have hs4 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.speculate 1) ex3PhiS ex3PhiM T2 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T3 log0) :=
    SpecStep.propS (r := ex3C3) (l := (1, false)) (Or.inr (Or.inl ⟨1, rfl⟩))
      (by decide) (by decide) (by decide) (by decide)
  -- Step 5: S_m propagates `¬j` from clause (1)
  have hs5 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.speculate 1) ex3PhiS ex3PhiM T3 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T4 log0) :=
    SpecStep.propM (r := ex3C1) (l := (2, false)) (Or.inr (Or.inl ⟨1, rfl⟩))
      (by decide) (by decide) (by decide) (by decide)
  -- Step 6: S_m propagates `k` from clause (2)
  have hs6 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.speculate 1) ex3PhiS ex3PhiM T4 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T5 log0) :=
    SpecStep.propM (r := ex3C2) (l := (3, true)) (Or.inr (Or.inl ⟨1, rfl⟩))
      (by decide) (by decide) (by decide) (by decide)
  -- Step 7: Conflict in S_s on clause (4), Algorithm 1 fails on `a ∉ I` -> REFINE!
  let T6 : JointTrail ℕ := .decideM (3, false) true :: T1
  have hs7 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.speculate 1) ex3PhiS ex3PhiM T5 log0)
      (.running .normal ex3PhiS ex3PhiM T6 log0) :=
    SpecStep.conflictSpecS (c := ex3C4) (by decide)
      (by intro l hl; revert l hl; decide)
      (SpecSConflictStep.refine (lit := (3, true)) rfl)
  -- Step 8: S_m propagates `j` from clause (2) (`j ∨ k` with `¬k`)
  let T7 : JointTrail ℕ := .propM (2, true) ex3C2 true :: T6
  have hs8 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running .normal ex3PhiS ex3PhiM T6 log0)
      (.running .normal ex3PhiS ex3PhiM T7 log0) :=
    SpecStep.propM (r := ex3C2) (l := (2, true)) (Or.inl rfl)
      (by decide) (by decide) (by decide) (by decide)
  -- Step 9: S_m propagates `i` from clause (1) (`¬a ∨ i ∨ ¬j` with `a, j`)
  let T8 : JointTrail ℕ := .propM (1, true) ex3C1 true :: T7
  have hs9 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running .normal ex3PhiS ex3PhiM T7 log0)
      (.running .normal ex3PhiS ex3PhiM T8 log0) :=
    SpecStep.propM (r := ex3C1) (l := (1, true)) (Or.inl rfl)
      (by decide) (by decide) (by decide) (by decide)
  -- Step 10: S_m finishes `Φ_m` (`FA_m` -> `.finishS 4`)
  have hs10 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running .normal ex3PhiS ex3PhiM T8 log0)
      (.running (.finishS 4) ex3PhiS ex3PhiM T8 log0) :=
    SpecStep.finishM (by intro c hc; rw [falsifiesM_iff]; revert c hc; decide) (by decide)
  -- Step 11: S_s propagates `¬z` from clause (3) (`¬z ∨ ¬i` with `i`)
  let T9 : JointTrail ℕ := .propS (4, false) ex3C3 false :: T8
  have hs11 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.finishS 4) ex3PhiS ex3PhiM T8 log0)
      (.running (.finishS 4) ex3PhiS ex3PhiM T9 log0) :=
    SpecStep.propS (r := ex3C3) (l := (4, false)) (Or.inr (Or.inr ⟨4, rfl⟩))
      (by decide) (by decide) (by decide) (by decide)
  -- Step 12: S_s finishes `Φ_s` (`FA_A` -> `.sat`)
  have hs12 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.finishS 4) ex3PhiS ex3PhiM T9 log0)
      (.running .sat ex3PhiS ex3PhiM T9 log0) :=
    SpecStep.finishS_to_sat (by intro c hc; rw [falsifiesS_iff]; revert c hc; decide) (by decide)
  have hreach : SpecReachable ex3PhiS ex3PhiM ex3I (.running .sat ex3PhiS ex3PhiM T9 log0) :=
    ((((((((((((Relation.ReflTransGen.refl.tail hs1).tail hs2).tail hs3).tail hs4).tail hs5).tail
      hs6).tail hs7).tail hs8).tail hs9).tail hs10).tail hs11).tail hs12)
  exact ⟨ex3PhiS, ex3PhiM, T9, log0, hreach,
    ((theorem_specsms ex3_validInterface).2.2.1 _ _ _ _ hreach).1⟩

/-- Section 5 callback guidance witness (`example6NextSplit [0] [4]`): first decides `a` (`0`) in
`S_m`, then switches to speculation (`ch_mode = true`) and decides `z` (`4`) in `S_s`. -/
theorem ex3_guided_speculate_trace :
    ∃ st, Relation.ReflTransGen (GuidedStep ex3PhiS ex3PhiM ex3I (example6NextSplit [0] [4]))
      (initSpecSMS ex3PhiS ex3PhiM) st ∧
      st = .running (.speculate 1) ex3PhiS ex3PhiM
        [.decideS (4, true) false, .decideM (0, true) false] (initDRUPLog ex3PhiS ex3PhiM) := by
  let log0 := initDRUPLog ex3PhiS ex3PhiM
  let T1 : JointTrail ℕ := [.decideM (0, true) false]
  let T2 : JointTrail ℕ := .decideS (4, true) false :: T1
  have hs1 : SpecStep ex3PhiS ex3PhiM ex3I (initSpecSMS ex3PhiS ex3PhiM)
      (.running .normal ex3PhiS ex3PhiM T1 log0) :=
    SpecStep.decideM (l := (0, true)) (Or.inl rfl) (by decide) (by decide) (by decide)
  have hg1 : GuidedStep ex3PhiS ex3PhiM ex3I (example6NextSplit [0] [4])
      (initSpecSMS ex3PhiS ex3PhiM) (.running .normal ex3PhiS ex3PhiM T1 log0) :=
    GuidedStep.step hs1 (by
      change (match example6NextSplit [0] [4] (isFixed []) with
        | none => True
        | some (chMode, vs) => chMode = false ∧ ((∃ v ∈ vs, v ∉ varsM []) → (0 : ℕ) ∈ vs))
      have hcb : example6NextSplit [0] [4] (isFixed []) = some (false, [0]) := rfl
      rw [hcb]
      exact ⟨rfl, fun _ => List.mem_cons_self⟩)
  have hq1 : NoConflictOrUnitM ex3PhiM T1 := by
    refine ⟨?_, ?_⟩
    · intro c hc hF
      simp only [ex3PhiM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have h := hF (1, true) (by decide)
        simp [T1, Std.Sat.Literal.negate] at h
      · have h := hF (2, true) (by decide)
        simp [T1, Std.Sat.Literal.negate] at h
    · intro c hc l hl hnot
      simp only [ex3PhiM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [ex3C1, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exfalso; exact hnot (by decide)
        · exact ⟨(2, false), by decide, by decide, by decide⟩
        · exact ⟨(1, true), by decide, by decide, by decide⟩
      · simp only [ex3C2, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨(3, true), by decide, by decide, by decide⟩
        · exact ⟨(2, true), by decide, by decide, by decide⟩
  have hs2 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running .normal ex3PhiS ex3PhiM T1 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T1 log0) :=
    SpecStep.speculate hq1
  have hg2 : GuidedStep ex3PhiS ex3PhiM ex3I (example6NextSplit [0] [4])
      (.running .normal ex3PhiS ex3PhiM T1 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T1 log0) :=
    GuidedStep.step hs2 (by
      change (match example6NextSplit [0] [4] (isFixed T1) with
        | none => True
        | some (chMode, _) => chMode = true)
      have hcb : example6NextSplit [0] [4] (isFixed T1) = some (true, [4]) := rfl
      rw [hcb])
  have hs3 : SpecStep ex3PhiS ex3PhiM ex3I
      (.running (.speculate 1) ex3PhiS ex3PhiM T1 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T2 log0) :=
    SpecStep.decideS (l := (4, true)) (Or.inl ⟨1, rfl⟩) (by decide) (by decide) (by decide)
  have hg3 : GuidedStep ex3PhiS ex3PhiM ex3I (example6NextSplit [0] [4])
      (.running (.speculate 1) ex3PhiS ex3PhiM T1 log0)
      (.running (.speculate 1) ex3PhiS ex3PhiM T2 log0) :=
    GuidedStep.step hs3 (by
      change (match example6NextSplit [0] [4] (isFixed T1) with
        | none => True
        | some (_, vs) => (∃ v ∈ vs, v ∉ varsS T1) → (4 : ℕ) ∈ vs)
      have hcb : example6NextSplit [0] [4] (isFixed T1) = some (true, [4]) := rfl
      rw [hcb]
      exact fun _ => List.mem_cons_self)
  exact ⟨_, ((Relation.ReflTransGen.refl.tail hg1).tail hg2).tail hg3, rfl⟩

end Example3

section Figure2AndExample4

/-! ### Figure 2 (`fig:drup`, `main.tex:730-760`) & Example 4 (`main.tex:809-821`)

Variable encoding (`ℕ`):
* Shared variables: `0 = s₁`, `1 = s₂`, `2 = s₃`, `3 = s₄`.
* Local variables of `S_s` (`ψ₀`): `4 = l_{a1}`, `5 = l_{a2}`.
* Local variables of `S_m` (`ψ₁`): `6 = l_{b1}`, `7 = l_{b2}`, `8 = l_{b3}`. -/

/-- Secondary formula `ψ₀` of Figure 2 (`main.tex:730`):
`((s₁ ∧ l_{a1}) → s₂) ∧ ((s₁ ∧ ¬l_{a1}) → s₂) ∧ ((s₃ ∧ l_{a2}) → s₄) ∧ ((s₃ ∧ ¬l_{a2}) → s₄)`. -/
@[expose] def fig2PhiS : CNF ℕ :=
  [ [(0, false), (4, false), (1, true)],
    [(0, false), (4, true), (1, true)],
    [(2, false), (5, false), (3, true)],
    [(2, false), (5, true), (3, true)] ]

/-- Main formula `ψ₁` of Figure 2 (`main.tex:730`):
`(¬s₁ → l_{b1}) ∧ (¬s₁ → ¬l_{b1}) ∧ ((s₂ ∧ l_{b2}) → s₃) ∧ ((s₂ ∧ ¬l_{b2}) → s₃) ∧
 (s₄ → l_{b3}) ∧ (s₄ → ¬l_{b3})`. -/
@[expose] def fig2PhiM : CNF ℕ :=
  [ [(0, true), (6, true)],
    [(0, true), (6, false)],
    [(1, false), (7, false), (2, true)],
    [(1, false), (7, true), (2, true)],
    [(3, false), (8, true)],
    [(3, false), (8, false)] ]

/-- Interface predicate `I = {s₁, s₂, s₃, s₄}` of Figure 2. -/
@[expose] def fig2I (v : ℕ) : Bool := v < 4

/-- Exact 18-step modular DRUP proof from Figure 2 (`fig:drup`, `main.tex:736-758`). -/
@[expose] def fig2Proof : List (ModDRUPStep ℕ) :=
  [ .asserted .m [(0, true), (6, true)],
    .asserted .m [(0, true), (6, false)],
    .asserted .s [(0, false), (4, false), (1, true)],
    .asserted .s [(0, false), (4, true), (1, true)],
    .asserted .m [(1, false), (7, false), (2, true)],
    .asserted .m [(1, false), (7, true), (2, true)],
    .asserted .s [(2, false), (5, false), (3, true)],
    .asserted .s [(2, false), (5, true), (3, true)],
    .asserted .m [(3, false), (8, true)],
    .asserted .m [(3, false), (8, false)],
    .rup .m [(0, true)],
    .rup .m [(3, false)],
    .rup .m [(1, false), (2, true)],
    .cp .m .s [(1, false), (2, true)],
    .rup .s [(2, false), (3, true)],
    .rup .s [(0, false), (3, true)],
    .cp .s .m [(0, false), (3, true)],
    .rup .m [] ]

/-- Interface validity for Figure 2. -/
theorem fig2_validInterface : ValidInterface fig2PhiS fig2PhiM fig2I := by
  intro v hvS hvM
  revert v hvS hvM
  decide

/-- Figure 2 (`fig:drup`) is a strict valid modular DRUP proof of `ψ₀ ∧ ψ₁`. -/
theorem fig2Proof_strict : IsStrictModDRUPProofOf fig2PhiS fig2PhiM fig2Proof := by
  refine ⟨⟨?_, ?_, by decide, Or.inl rfl⟩, ?_, ?_⟩
  · intro i hi idx c hstep
    have hlt : i < 18 := hi
    interval_cases i <;> simp only [fig2Proof, List.getElem_cons_zero, List.getElem_cons_succ,
      reduceCtorEq, ModDRUPStep.rup.injEq] at hstep
    · rcases hstep with ⟨rfl, rfl⟩
      exact chkRup_isSome_iff.1 (by decide)
    · rcases hstep with ⟨rfl, rfl⟩
      exact chkRup_isSome_iff.1 (by decide)
    · rcases hstep with ⟨rfl, rfl⟩
      exact chkRup_isSome_iff.1 (by decide)
    · rcases hstep with ⟨rfl, rfl⟩
      exact chkRup_isSome_iff.1 (by decide)
    · rcases hstep with ⟨rfl, rfl⟩
      exact chkRup_isSome_iff.1 (by decide)
    · rcases hstep with ⟨rfl, rfl⟩
      exact chkRup_isSome_iff.1 (by decide)
  · intro i hi src dst c hstep
    have hlt : i < 18 := hi
    interval_cases i <;> simp only [fig2Proof, List.getElem_cons_zero, List.getElem_cons_succ,
      reduceCtorEq, ModDRUPStep.cp.injEq] at hstep
    · rcases hstep with ⟨rfl, rfl, rfl⟩; decide
    · rcases hstep with ⟨rfl, rfl, rfl⟩; decide
  · intro c hc; revert c hc; decide
  · intro c hc; revert c hc; decide

/-- All copy steps of Figure 2 use only interface variables `{s₁, s₂, s₃, s₄}`. -/
theorem fig2Proof_copyOverInterface : CopyOverInterface (fun v => fig2I v = true) fig2Proof := by
  intro src dst c hc
  simp only [fig2Proof, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    cases h
  · intro l hl; revert l hl; decide
  · intro l hl; revert l hl; decide

/-- Non-vacuity witness for **repaired Lemma 1** (`modDRUP2DRUP_valid`): converting Figure 2 yields
a valid monolithic DRUP proof. -/
theorem fig2Proof_modDRUP2DRUP_valid : ValidDRUP (modDRUP2DRUP fig2Proof) :=
  modDRUP2DRUP_valid fig2Proof_strict.valid

/-- Non-vacuity witness for **Theorem 2** (`modDRUP_unsat`): Figure 2 certifies `ψ₀ ∧ ψ₁` is
unsatisfiable. -/
theorem fig2Proof_unsat : ¬ (fig2PhiS ++ fig2PhiM).Satisfiable :=
  unsat_of_isModDRUPProofOf fig2Proof_strict.toModDRUP

/-- **Example 4 (`main.tex:809-821`) & Theorem 5 non-vacuity witness**: Algorithm 3
(`interpolateModDRUPClauses fig2Proof`) computes the exact implication `(s₂ ⇒ s₃) ⇒ (s₁ ⇒ s₄)`
from Figure 2, and `interpolateModDRUP fig2Proof` is a verified Craig interpolant for
`⟨ψ₀, ψ₁⟩` over `{s₁, s₂, s₃, s₄}`. -/
theorem fig2Proof_example4_interpolant :
    interpolateModDRUPClauses fig2Proof =
      [([[(1, false), (2, true)]], [(0, false), (3, true)])] ∧
    IsInterpolant (fun v => fig2I v = true) fig2PhiS fig2PhiM (interpolateModDRUP fig2Proof) := by
  refine ⟨by decide, ?_⟩
  exact interpolateModDRUP_isInterpolant fig2Proof_strict
    (fun s hs => by
      simp only [fig2Proof, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    fig2Proof_copyOverInterface

/-- Non-vacuity witness for **Theorem 4** (`trimModDRUP_valid`) on a non-trivial proof with an
unused clause and a deletion step prepended to Figure 2. -/
theorem fig2Proof_trim_witness :
    let πWithDel :=
      [.asserted .s [(0, false), (1, true), (2, true)],
       .del .s [(0, false), (1, true), (2, true)]] ++ fig2Proof
    IsStrictModDRUPProofOf ([(0, false), (1, true), (2, true)] :: fig2PhiS) fig2PhiM
      (trimModDRUP πWithDel) ∧
    (∀ s ∈ trimModDRUP πWithDel, s.isDel = false) := by
  let extra : Clause ℕ := [(0, false), (1, true), (2, true)]
  let πWithDel := [.asserted .s extra, .del .s extra] ++ fig2Proof
  have hactEq : ∀ k, modActiveClauses (πWithDel.take (k + 2)) =
      modActiveClauses (fig2Proof.take k) := by
    intro k
    funext idx
    have htake : πWithDel.take (k + 2) = [.asserted .s extra, .del .s extra] ++ fig2Proof.take k :=
      rfl
    rw [htake]
    have hpre : modActiveClauses [.asserted .s extra, .del .s extra] idx = [] := by
      cases idx <;> decide
    induction (fig2Proof.take k) using List.reverseRecOn with
    | nil => simpa using hpre
    | append_singleton xs x ih =>
      rw [← List.append_assoc, modActiveClauses_append_singleton,
        modActiveClauses_append_singleton, ih]
  have hstrict : IsStrictModDRUPProofOf (extra :: fig2PhiS) fig2PhiM πWithDel := by
    refine ⟨⟨?_, ?_, by simp [πWithDel], Or.inl rfl⟩, ?_, ?_⟩
    · intro i hi idx c hstep
      match i with
      | 0 => simp [πWithDel] at hstep
      | 1 => simp [πWithDel] at hstep
      | k + 2 =>
        have hk : k < fig2Proof.length := by simp [πWithDel] at hi; omega
        have hstep' : fig2Proof[k] = .rup idx c := by simpa [πWithDel] using hstep
        rw [hactEq k]
        exact fig2Proof_strict.valid.rup_valid k hk idx c hstep'
    · intro i hi src dst c hstep
      match i with
      | 0 => simp [πWithDel] at hstep
      | 1 => simp [πWithDel] at hstep
      | k + 2 =>
        have hk : k < fig2Proof.length := by simp [πWithDel] at hi; omega
        have hstep' : fig2Proof[k] = .cp src dst c := by simpa [πWithDel] using hstep
        rw [hactEq k]
        exact fig2Proof_strict.valid.cp_mem k hk src dst c hstep'
    · intro c hc
      rw [mem_modAsserted_iff] at hc
      simp only [πWithDel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        ModDRUPStep.asserted.injEq, reduceCtorEq] at hc
      rcases hc with ⟨_, rfl⟩ | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fig2Proof_strict.asserted_s c (mem_modAsserted_iff.2 hmem))
    · intro c hc
      rw [mem_modAsserted_iff] at hc
      simp only [πWithDel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        ModDRUPStep.asserted.injEq, reduceCtorEq] at hc
      rcases hc with ⟨h, _⟩ | hmem
      · cases h
      · exact fig2Proof_strict.asserted_m c (mem_modAsserted_iff.2 hmem)
  exact ⟨trimModDRUP_valid hstrict, trimModDRUP_noDel hstrict.valid⟩

/-- Joint non-vacuity witness for **Theorem 1** (`theorem_specsms`), **Theorem 3**
(`specsms_produces_modDRUP`), **Theorem 4** (`trimModDRUP_valid`), and **Theorem 5**
(`specsms_produces_interpolant`) on the 9-variable unsatisfiable query of Figure 2. -/
theorem fig2_specsms_produces_modDRUP_and_interpolant :
    ∃ log, SpecReachable fig2PhiS fig2PhiM fig2I (.unsat log) ∧
      IsStrictModDRUPProofOf fig2PhiS fig2PhiM log ∧
      IsInterpolant (fun v => fig2I v = true) fig2PhiS fig2PhiM
        (interpolateModDRUP (trimModDRUP log)) := by
  obtain ⟨⟨log, hreach, hstrict, _, hcopy⟩, _⟩ :=
    specsms_produces_modDRUP fig2_validInterface fig2Proof_unsat
  exact ⟨log, hreach, hstrict, trim_then_interpolate_isInterpolant hstrict hcopy⟩

end Figure2AndExample4

end Papers.arxiv_2306_17765
