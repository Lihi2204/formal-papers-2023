module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01632.Problem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal Appendix D 1-in-3-SAT Reduction

This module constructs an explicit, kernel-verified counterexample to the soundness of the literal
1-in-3-SAT reduction in Appendix D (`main.tex:840-975`) of Josef Hoppe and
Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes*
(`arXiv:2309.01632`).

Specifically, for the unsatisfiable 3-variable, 3-clause 1-in-3-SAT instance
`𝒮₀ = {(x₀, x₁, x₂), (¬x₀, x₁, x₂), (x₀, ¬x₁, ¬x₂)}` (satisfying every standing hypothesis of
`main.tex:851` — three distinct variables per clause and every literal occurring at least once):

1. We build the exact subdivided simple graph `appDGraph` with `p = 2l + 2k + 3 = 15`, variable
   paths `πᵢ` of exact length `p⁷ = 15⁷ = 170,859,375`, loop edges, clause cycles `γⱼ` of length
   `3p + 3 = 48`, and connecting edges (`main.tex:868-886`).
2. We construct the exact `2l + 1 = 7` gradient-free flows `f_{0,1}, f_{0,0}, f_{1,1}, f_{1,0},
   f_{2,1}, f_{2,0}, f_d` (`main.tex:921-953`) and exact threshold
   `ε = √(p - 2 + ∑ᵢ ‖f_{i,0} - f_{i,1}‖₂²) = √6583` (`main.tex:848-849, 944-946`).
3. We exhibit a 3-cell complex `appDCounterexampleComplex` whose cycles `C₁, C₂, C₃` mix `π₁` and
   `π₂` via the non-monomial invertible matrix `[[1,0,0],[0,1,1],[0,1,-1]]`, violating the implicit
   assumption at `main.tex:932-940` that changing basis in `Im(B₂)` produces single simple cycles
   with `{-1, 0, 1}` entries. Using explicit rational coefficients (`±1/2` on `C₂, C₃`), all `3·15⁷`
   variable-path edges cancel identically to zero, yielding `loss² ≤ 6434 < 6583 = ε²`.

## Main definitions

- `Papers.arxiv_2309_01632.appDClauses`: the unsatisfiable 3-variable, 3-clause 1-in-3-SAT
  instance `𝒮₀`.
- `Papers.arxiv_2309_01632.appDGraph`, `Papers.arxiv_2309_01632.appDOrientation`: the exact
  subdivided graph with `p = 15` and `p⁷ = 15⁷` path lengths.
- `Papers.arxiv_2309_01632.appDFlows`, `Papers.arxiv_2309_01632.appDEps`: the exact 7
  gradient-free flows and threshold `ε = √6583`.
- `Papers.arxiv_2309_01632.appDCounterexampleComplex`: the 3-cell complex refuting the reduction.

## Main results

- `Papers.arxiv_2309_01632.appDClauses_distinct_vars`,
  `Papers.arxiv_2309_01632.appDClauses_every_literal_occurs`: `𝒮₀` satisfies all standing
  hypotheses of Appendix D (`main.tex:851`).
- `Papers.arxiv_2309_01632.appDClauses_unsat`: `𝒮₀` is not 1-in-3-satisfiable.
- `Papers.arxiv_2309_01632.appDFlows_gradFree`: all 7 constructed flows satisfy `B₁ f = 0`.
- `Papers.arxiv_2309_01632.appendixD_reduction_counterexample`: `𝒮₀` is unsatisfiable, yet the
  literal Appendix D cell-selection instance `(G(𝒮₀), F(𝒮₀), 3, ε(𝒮₀))` is feasible (`loss < ε`).
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators

section UnsatFormula

/-- A literal over 3 Boolean variables: `(var, isPositive)`. -/
abbrev AppDLit := Fin 3 × Bool

/-- A 3-literal clause over 3 Boolean variables. -/
abbrev AppDClause := AppDLit × AppDLit × AppDLit

/-- The 3-variable, 3-clause 1-in-3-SAT instance `𝒮₀`:
`c₀ = (x₀, x₁, x₂)`, `c₁ = (¬x₀, x₁, x₂)`, `c₂ = (x₀, ¬x₁, ¬x₂)`. -/
@[expose] def appDClauses : Fin 3 → AppDClause
  | ⟨0, _⟩ => ((0, true), (1, true), (2, true))
  | ⟨1, _⟩ => ((0, false), (1, true), (2, true))
  | ⟨2, _⟩ => ((0, true), (1, false), (2, false))

/-- Evaluate a literal under truth assignment `σ : Fin 3 → Bool`. -/
@[expose] def evalAppDLit (σ : Fin 3 → Bool) (lit : AppDLit) : Bool :=
  if lit.2 then σ lit.1 else !(σ lit.1)

/-- Exact-one-of-three Boolean predicate (`main.tex:843`). -/
@[expose] def exactOneOfThree (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

/-- 1-in-3-SAT satisfaction predicate for a 3-clause family over 3 variables. -/
@[expose] def IsOneInThreeSat3 (clauses : Fin 3 → AppDClause) (σ : Fin 3 → Bool) : Prop :=
  ∀ j : Fin 3,
    exactOneOfThree
      (evalAppDLit σ (clauses j).1)
      (evalAppDLit σ (clauses j).2.1)
      (evalAppDLit σ (clauses j).2.2) = true

/-- Standing hypothesis (`main.tex:851`): no clause of `𝒮₀` contains any variable twice. -/
theorem appDClauses_distinct_vars :
    ∀ j : Fin 3,
      (appDClauses j).1.1 ≠ (appDClauses j).2.1.1 ∧
      (appDClauses j).1.1 ≠ (appDClauses j).2.2.1 ∧
      (appDClauses j).2.1.1 ≠ (appDClauses j).2.2.1 := by
  decide

/-- Every positive and negative literal over `{x₀, x₁, x₂}` occurs in at least one clause
of `𝒮₀`. -/
theorem appDClauses_every_literal_occurs :
    ∀ lit : AppDLit, ∃ j : Fin 3,
      (appDClauses j).1 = lit ∨ (appDClauses j).2.1 = lit ∨ (appDClauses j).2.2 = lit := by
  decide

/-- `𝒮₀` is NOT 1-in-3-satisfiable (`c₀` and `c₁` already force `x₀ = ¬x₀`). -/
theorem appDClauses_unsat : ∀ σ : Fin 3 → Bool, ¬ IsOneInThreeSat3 appDClauses σ := by
  intro σ hsat
  have h0 := hsat 0
  have h1 := hsat 1
  simp only [appDClauses, evalAppDLit, exactOneOfThree] at h0 h1
  cases hσ0 : σ 0 <;> cases hσ1 : σ 1 <;> cases hσ2 : σ 2 <;>
    simp [hσ0, hσ1, hσ2] at h0 h1

end UnsatFormula

section SubdividedGraph

/-- Parameter `p = 2l + 2k + 3 = 15` for `l = 3, k = 3` (`main.tex:868`). -/
@[expose] def appDP : ℕ := 2 * 3 + 2 * 3 + 3

/-- Variable-path length `p⁷ = 15⁷ = 170,859,375` (`main.tex:869`). -/
@[expose] def appDP7 : ℕ := appDP ^ 7

/-- Source base vertex (in `Fin 24`) of each of the 39 macro-edges of `G(𝒮₀)`.
Vertices `0..2` are `u_{i,in}`, `3..5` are `u_{i,out}`, `6 + 3j + r` are `v_{j,r,in}`, and
`15 + 3j + r` are `v_{j,r,out}` (`main.tex:869-876`). -/
@[expose] def macroSrc (m : Fin 39) : Fin 24 :=
  match m.val with
  | 0 => 0 | 1 => 1 | 2 => 2                   -- pi_0, pi_1, pi_2
  | 3 => 3 | 4 => 4 | 5 => 5                   -- loop_0, loop_1, loop_2
  | 6 => 6 | 7 => 7 | 8 => 8                   -- seg_0_0, seg_0_1, seg_0_2
  | 9 => 9 | 10 => 10 | 11 => 11               -- seg_1_0, seg_1_1, seg_1_2
  | 12 => 12 | 13 => 13 | 14 => 14             -- seg_2_0, seg_2_1, seg_2_2
  | 15 => 15 | 16 => 16 | 17 => 17             -- short_0_0, short_0_1, short_0_2
  | 18 => 18 | 19 => 19 | 20 => 20             -- short_1_0, short_1_1, short_1_2
  | 21 => 21 | 22 => 22 | 23 => 23             -- short_2_0, short_2_1, short_2_2
  | 24 => 3 | 25 => 15 | 26 => 21              -- x0: uOut0->vIn00, vOut00->vIn20, vOut20->uIn0
  | 27 => 3 | 28 => 18                         -- ~x0: uOut0->vIn10, vOut10->uIn0
  | 29 => 4 | 30 => 16 | 31 => 19              -- x1: uOut1->vIn01, vOut01->vIn11, vOut11->uIn1
  | 32 => 4 | 33 => 22                         -- ~x1: uOut1->vIn21, vOut21->uIn1
  | 34 => 5 | 35 => 17 | 36 => 20              -- x2: uOut2->vIn02, vOut02->vIn12, vOut12->uIn2
  | 37 => 5 | _ => 23                          -- ~x2: uOut2->vIn22, vOut22->uIn2

/-- Target base vertex (in `Fin 24`) of each of the 39 macro-edges of `G(𝒮₀)`. -/
@[expose] def macroDst (m : Fin 39) : Fin 24 :=
  match m.val with
  | 0 => 3 | 1 => 4 | 2 => 5                   -- pi_i: uIn_i -> uOut_i
  | 3 => 0 | 4 => 1 | 5 => 2                   -- loop_i: uOut_i -> uIn_i
  | 6 => 16 | 7 => 17 | 8 => 15                -- seg_0_r: vIn_0_r -> vOut_0_(r+1)
  | 9 => 19 | 10 => 20 | 11 => 18              -- seg_1_r
  | 12 => 22 | 13 => 23 | 14 => 21             -- seg_2_r
  | 15 => 6 | 16 => 7 | 17 => 8                -- short_0_r: vOut_0_r -> vIn_0_r
  | 18 => 9 | 19 => 10 | 20 => 11              -- short_1_r
  | 21 => 12 | 22 => 13 | 23 => 14             -- short_2_r
  | 24 => 6 | 25 => 12 | 26 => 0               -- x0 connectors
  | 27 => 9 | 28 => 0                          -- ~x0 connectors
  | 29 => 7 | 30 => 10 | 31 => 1               -- x1 connectors
  | 32 => 13 | 33 => 1                         -- ~x1 connectors
  | 34 => 8 | 35 => 11 | 36 => 2               -- x2 connectors
  | 37 => 14 | _ => 2                          -- ~x2 connectors

/-- Exact number of elementary edges in each of the 39 subdivided macro-edges (`main.tex:869-876`):
`p⁷ = 15⁷` on `π₀, π₁, π₂`, `p = 15` on the 9 clause segments, and `1` on loops, short edges, and
connecting edges. -/
@[expose] def macroLen (m : Fin 39) : ℕ :=
  if m.val < 3 then appDP7
  else if 6 ≤ m.val ∧ m.val < 15 then appDP
  else 1

private theorem macroLen_pos (m : Fin 39) : 1 ≤ macroLen m := by
  fin_cases m <;> simp [macroLen, appDP7, appDP]

private theorem macroSrc_ne_dst (m : Fin 39) : macroSrc m ≠ macroDst m := by
  revert m; decide

private theorem macroLen_eq_one_iff (m : Fin 39) :
    macroLen m = 1 ↔ ¬ (m.val < 3) ∧ ¬ (6 ≤ m.val ∧ m.val < 15) := by
  fin_cases m <;> simp [macroLen, appDP7, appDP]

private theorem macroLen_one_disjoint :
    ∀ m₁ m₂ : Fin 39,
      (¬ (m₁.val < 3) ∧ ¬ (6 ≤ m₁.val ∧ m₁.val < 15)) →
      (¬ (m₂.val < 3) ∧ ¬ (6 ≤ m₂.val ∧ m₂.val < 15)) →
      ((macroSrc m₁ = macroSrc m₂ ∧ macroDst m₁ = macroDst m₂) ∨
       (macroSrc m₁ = macroDst m₂ ∧ macroDst m₁ = macroSrc m₂)) →
      m₁ = m₂ := by
  decide

/-- Vertex set of the literal subdivided simple graph `G(𝒮₀)`: the 24 base vertices together with
`macroLen m - 1` internal subdivision vertices along each macro-edge `m`. -/
abbrev AppDVertex := Fin 24 ⊕ (Σ m : Fin 39, Fin (macroLen m - 1))

/-- The `k`-th vertex along macro-edge `m` (`0 ≤ k ≤ macroLen m`), interpolating from
`Sum.inl (macroSrc m)` at `k = 0` through internal vertices to `Sum.inl (macroDst m)` at
`k = macroLen m`. -/
def stepVert (m : Fin 39) (k : ℕ) (_hk : k ≤ macroLen m) : AppDVertex :=
  if h0 : k = 0 then Sum.inl (macroSrc m)
  else if h : k < macroLen m then Sum.inr ⟨m, ⟨k - 1, by omega⟩⟩
  else Sum.inl (macroDst m)

private theorem stepVert_zero (m : Fin 39) :
    stepVert m 0 (Nat.zero_le _) = Sum.inl (macroSrc m) := by
  simp [stepVert]

private theorem stepVert_end (m : Fin 39) :
    stepVert m (macroLen m) le_rfl = Sum.inl (macroDst m) := by
  have hpos := macroLen_pos m
  unfold stepVert
  have hne : macroLen m ≠ 0 := by omega
  have hnotlt : ¬ macroLen m < macroLen m := lt_irrefl _
  simp only [hne, hnotlt, ↓reduceDIte]

private theorem stepVert_eq_inl_iff {m : Fin 39} {k : ℕ} {hk : k ≤ macroLen m} {b : Fin 24} :
    stepVert m k hk = Sum.inl b ↔
      (k = 0 ∧ b = macroSrc m) ∨ (k = macroLen m ∧ b = macroDst m) := by
  have hpos := macroLen_pos m
  unfold stepVert
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceDIte, Sum.inl.injEq, true_and, show (0 : ℕ) ≠ macroLen m by omega, false_and,
      or_false]
    exact eq_comm
  · by_cases hlt : k < macroLen m
    · simp only [h0, hlt, ↓reduceDIte, reduceCtorEq, false_and, show k ≠ macroLen m by omega,
        or_self]
    · have hkEq : k = macroLen m := by omega
      have hne0 : macroLen m ≠ 0 := by omega
      have hnotlt : ¬ macroLen m < macroLen m := lt_irrefl _
      simp only [hkEq, hne0, hnotlt, ↓reduceDIte, Sum.inl.injEq, false_and, false_or, true_and]
      exact eq_comm

private theorem stepVert_eq_inr_iff {m : Fin 39} {k : ℕ} {hk : k ≤ macroLen m}
    {p : Σ m' : Fin 39, Fin (macroLen m' - 1)} :
    stepVert m k hk = Sum.inr p ↔
      0 < k ∧ k < macroLen m ∧ p.1 = m ∧ p.2.val = k - 1 := by
  unfold stepVert
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceDIte, reduceCtorEq, lt_irrefl, false_and]
  · by_cases hlt : k < macroLen m
    · simp only [h0, hlt, ↓reduceDIte, Sum.inr.injEq]
      constructor
      · intro h
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
        have hval := congrArg Fin.val (eq_of_heq h2)
        exact ⟨by omega, trivial, rfl, hval.symm⟩
      · rintro ⟨-, -, hm, hv⟩
        rcases p with ⟨m', q⟩
        dsimp only at hm hv
        subst hm
        congr 1
        exact Fin.ext hv.symm
    · simp only [h0, hlt, ↓reduceDIte, reduceCtorEq, false_and, and_false]

private theorem stepVert_ne_succ (m : Fin 39) (t : Fin (macroLen m)) :
    stepVert m t.val (le_of_lt t.isLt) ≠ stepVert m (t.val + 1) t.isLt := by
  intro h
  rcases hcase : stepVert m t.val (le_of_lt t.isLt) with b | p
  · rw [hcase] at h
    obtain ⟨h1, hb1⟩ | ⟨h1, _⟩ := stepVert_eq_inl_iff.mp hcase
    · obtain ⟨h2, _⟩ | ⟨_, hb2⟩ := stepVert_eq_inl_iff.mp h.symm
      · omega
      · exact macroSrc_ne_dst m (hb1.symm.trans hb2)
    · have := t.isLt; omega
  · rw [hcase] at h
    obtain ⟨_, _, _, hv1⟩ := stepVert_eq_inr_iff.mp hcase
    obtain ⟨_, _, _, hv2⟩ := stepVert_eq_inr_iff.mp h.symm
    omega

private theorem stepVert_edge_unique {m₁ m₂ : Fin 39}
    {t₁ : Fin (macroLen m₁)} {t₂ : Fin (macroLen m₂)}
    (hsym : s(stepVert m₁ t₁.val (le_of_lt t₁.isLt), stepVert m₁ (t₁.val + 1) t₁.isLt) =
      s(stepVert m₂ t₂.val (le_of_lt t₂.isLt), stepVert m₂ (t₂.val + 1) t₂.isLt)) :
    m₁ = m₂ ∧ HEq t₁ t₂ ∧
      stepVert m₁ t₁.val (le_of_lt t₁.isLt) = stepVert m₂ t₂.val (le_of_lt t₂.isLt) ∧
      stepVert m₁ (t₁.val + 1) t₁.isLt = stepVert m₂ (t₂.val + 1) t₂.isLt := by
  have ht1 := t₁.isLt
  have ht2 := t₂.isLt
  have hsame : stepVert m₁ t₁.val (le_of_lt t₁.isLt) = stepVert m₂ t₂.val (le_of_lt t₂.isLt) →
      stepVert m₁ (t₁.val + 1) t₁.isLt = stepVert m₂ (t₂.val + 1) t₂.isLt →
      m₁ = m₂ ∧ t₁.val = t₂.val := by
    intro ha hb
    rcases h1 : stepVert m₁ t₁.val (le_of_lt t₁.isLt) with b1 | p1
    · rcases h2 : stepVert m₁ (t₁.val + 1) t₁.isLt with b2 | p2
      · rw [h1] at ha; rw [h2] at hb
        obtain ⟨ht10, hb1⟩ | ⟨hbad, _⟩ := stepVert_eq_inl_iff.mp h1
        · obtain ⟨hbad2, _⟩ | ⟨ht1L, hb2⟩ := stepVert_eq_inl_iff.mp h2
          · omega
          · obtain ⟨ht20, hb1'⟩ | ⟨hbad3, _⟩ := stepVert_eq_inl_iff.mp ha.symm
            · obtain ⟨hbad4, _⟩ | ⟨ht2L, hb2'⟩ := stepVert_eq_inl_iff.mp hb.symm
              · omega
              · have hm1 : macroLen m₁ = 1 := by omega
                have hm2 : macroLen m₂ = 1 := by omega
                have hm := macroLen_one_disjoint m₁ m₂
                  ((macroLen_eq_one_iff m₁).mp hm1) ((macroLen_eq_one_iff m₂).mp hm2)
                  (Or.inl ⟨hb1.symm.trans hb1', hb2.symm.trans hb2'⟩)
                exact ⟨hm, by omega⟩
            · omega
        · omega
      · rw [h2] at hb
        obtain ⟨_, _, hm1, hv1⟩ := stepVert_eq_inr_iff.mp h2
        obtain ⟨_, _, hm2, hv2⟩ := stepVert_eq_inr_iff.mp hb.symm
        exact ⟨hm1.symm.trans hm2, by omega⟩
    · rw [h1] at ha
      obtain ⟨_, _, hm1, hv1⟩ := stepVert_eq_inr_iff.mp h1
      obtain ⟨_, _, hm2, hv2⟩ := stepVert_eq_inr_iff.mp ha.symm
      exact ⟨hm1.symm.trans hm2, by omega⟩
  have hrev : stepVert m₁ t₁.val (le_of_lt t₁.isLt) = stepVert m₂ (t₂.val + 1) t₂.isLt →
      stepVert m₁ (t₁.val + 1) t₁.isLt = stepVert m₂ t₂.val (le_of_lt t₂.isLt) → False := by
    intro ha hb
    rcases h1 : stepVert m₁ t₁.val (le_of_lt t₁.isLt) with b1 | p1
    · rcases h2 : stepVert m₁ (t₁.val + 1) t₁.isLt with b2 | p2
      · rw [h1] at ha; rw [h2] at hb
        obtain ⟨ht10, hb1⟩ | ⟨hbad, _⟩ := stepVert_eq_inl_iff.mp h1
        · obtain ⟨hbad2, _⟩ | ⟨ht1L, hb2⟩ := stepVert_eq_inl_iff.mp h2
          · omega
          · obtain ⟨hbad3, _⟩ | ⟨ht2L, hb1'⟩ := stepVert_eq_inl_iff.mp ha.symm
            · omega
            · obtain ⟨ht20, hb2'⟩ | ⟨hbad4, _⟩ := stepVert_eq_inl_iff.mp hb.symm
              · have hm1 : macroLen m₁ = 1 := by omega
                have hm2 : macroLen m₂ = 1 := by omega
                have hm := macroLen_one_disjoint m₁ m₂
                  ((macroLen_eq_one_iff m₁).mp hm1) ((macroLen_eq_one_iff m₂).mp hm2)
                  (Or.inr ⟨hb1.symm.trans hb1', hb2.symm.trans hb2'⟩)
                subst hm
                exact macroSrc_ne_dst m₁ (hb1.symm.trans hb1')
              · omega
        · omega
      · rw [h2] at hb
        obtain ⟨_, _, hm1, hv1⟩ := stepVert_eq_inr_iff.mp h2
        obtain ⟨_, _, hm2, hv2⟩ := stepVert_eq_inr_iff.mp hb.symm
        have hm := hm1.symm.trans hm2
        subst hm
        obtain ⟨ht10, hb1⟩ | ⟨hbad, _⟩ := stepVert_eq_inl_iff.mp h1
        · rw [h1] at ha
          obtain ⟨hbad2, _⟩ | ⟨_, hb1'⟩ := stepVert_eq_inl_iff.mp ha.symm
          · omega
          · exact macroSrc_ne_dst m₁ (hb1.symm.trans hb1')
        · omega
    · rw [h1] at ha
      obtain ⟨hpos1, _, hm1, hv1⟩ := stepVert_eq_inr_iff.mp h1
      obtain ⟨_, _, hm2, hv2⟩ := stepVert_eq_inr_iff.mp ha.symm
      have hm := hm1.symm.trans hm2
      subst hm
      rcases h2 : stepVert m₁ (t₁.val + 1) t₁.isLt with b2 | p2
      · rw [h2] at hb
        obtain ⟨_, _⟩ | ⟨_, hb2⟩ := stepVert_eq_inl_iff.mp h2
        · omega
        · obtain ⟨_, hb2'⟩ | ⟨_, _⟩ := stepVert_eq_inl_iff.mp hb.symm
          · exact macroSrc_ne_dst m₁ (hb2'.symm.trans hb2)
          · omega
      · rw [h2] at hb
        obtain ⟨_, _, _, hv1'⟩ := stepVert_eq_inr_iff.mp h2
        obtain ⟨_, _, _, hv2'⟩ := stepVert_eq_inr_iff.mp hb.symm
        omega
  rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨hm, ht⟩ := hsame ha hb
    subst hm
    have htFin : t₁ = t₂ := Fin.ext ht
    subst htFin
    exact ⟨rfl, HEq.rfl, ha, hb⟩
  · exact absurd (hrev ha hb) id

/-- The literal subdivided simple graph `G(𝒮₀)` constructed in Appendix D (`main.tex:868-886`). -/
def appDGraph : SimpleGraph AppDVertex where
  Adj u v :=
    ∃ (m : Fin 39) (t : Fin (macroLen m)),
      (u = stepVert m t.val (le_of_lt t.isLt) ∧ v = stepVert m (t.val + 1) t.isLt) ∨
      (u = stepVert m (t.val + 1) t.isLt ∧ v = stepVert m t.val (le_of_lt t.isLt))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨m, t, h1 | h2⟩
    · exact ⟨m, t, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact ⟨m, t, Or.inl ⟨h2.2, h2.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨m, t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact stepVert_ne_succ m t (h1.symm.trans h2)
    · exact stepVert_ne_succ m t (h2.symm.trans h1)⟩

/-- Adjacency of consecutive vertices along macro-edge `m`. -/
private theorem appDGraph_adj_step (m : Fin 39) (t : Fin (macroLen m)) :
    appDGraph.Adj (stepVert m t.val (le_of_lt t.isLt)) (stepVert m (t.val + 1) t.isLt) :=
  ⟨m, t, Or.inl ⟨rfl, rfl⟩⟩

/-- Explicit bijection between elementary macro-edge segments `(m, t)` and edges of `appDGraph`. -/
noncomputable def appDEdgeEquiv : (Σ m : Fin 39, Fin (macroLen m)) ≃ appDGraph.edgeSet :=
  Equiv.ofBijective
    (fun p ↦ ⟨s(stepVert p.1 p.2.val (le_of_lt p.2.isLt), stepVert p.1 (p.2.val + 1) p.2.isLt),
      appDGraph_adj_step p.1 p.2⟩)
    (by
      constructor
      · rintro ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ h
        have hsym : s(stepVert m₁ t₁.val (le_of_lt t₁.isLt), stepVert m₁ (t₁.val + 1) t₁.isLt) =
            s(stepVert m₂ t₂.val (le_of_lt t₂.isLt), stepVert m₂ (t₂.val + 1) t₂.isLt) :=
          congrArg Subtype.val h
        obtain ⟨hm, ht, -, -⟩ := stepVert_edge_unique hsym
        subst hm
        exact Sigma.ext rfl ht
      · rintro ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ u v =>
          rcases hs with ⟨m, t, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
          · refine ⟨⟨m, t⟩, Subtype.ext ?_⟩
            dsimp only at hu hv
            change s(stepVert m t.val (le_of_lt t.isLt), stepVert m (t.val + 1) t.isLt) = s(u, v)
            rw [← hu, ← hv]
          · refine ⟨⟨m, t⟩, Subtype.ext ?_⟩
            dsimp only at hu hv
            change s(stepVert m t.val (le_of_lt t.isLt), stepVert m (t.val + 1) t.isLt) = s(u, v)
            rw [← hu, ← hv, Sym2.eq_swap])

/-- `Fintype` instance on `appDGraph.edgeSet` transported from `appDEdgeEquiv`. -/
noncomputable instance instFintypeAppDEdgeSet : Fintype appDGraph.edgeSet :=
  Fintype.ofEquiv _ appDEdgeEquiv

/-- Canonical reference edge orientation on `appDGraph`, orienting every elementary segment `(m, t)`
from `stepVert m t` to `stepVert m (t + 1)`. -/
noncomputable def appDOrientation : EdgeOrientation appDGraph where
  dart e :=
    let p := appDEdgeEquiv.symm e
    ⟨(stepVert p.1 p.2.val (le_of_lt p.2.isLt), stepVert p.1 (p.2.val + 1) p.2.isLt),
      appDGraph_adj_step p.1 p.2⟩
  dart_edge e := by
    have h := appDEdgeEquiv.apply_symm_apply e
    exact congrArg Subtype.val h

private theorem appDOrientation_dart_equiv (m : Fin 39) (t : Fin (macroLen m)) :
    appDOrientation.dart (appDEdgeEquiv ⟨m, t⟩) =
      ⟨(stepVert m t.val (le_of_lt t.isLt), stepVert m (t.val + 1) t.isLt),
        appDGraph_adj_step m t⟩ := by
  exact congrArg
    (fun p : (m : Fin 39) × Fin (macroLen m) ↦
      (⟨(stepVert p.1 p.2.val (le_of_lt p.2.isLt), stepVert p.1 (p.2.val + 1) p.2.isLt),
        appDGraph_adj_step p.1 p.2⟩ : appDGraph.Dart))
    (appDEdgeEquiv.symm_apply_apply ⟨m, t⟩)

end SubdividedGraph

section MacroCycleExpansion

/-- Entry base vertex of an oriented macro-step `(m, dir)`. -/
@[expose] def macroStepEntry (s : Fin 39 × Bool) : Fin 24 :=
  if s.2 then macroSrc s.1 else macroDst s.1

/-- Exit base vertex of an oriented macro-step `(m, dir)`. -/
@[expose] def macroStepExit (s : Fin 39 × Bool) : Fin 24 :=
  if s.2 then macroDst s.1 else macroSrc s.1

/-- Decidable certificate that `steps` forms a simple cycle on the macro-graph `G(𝒮₀)` with
expanded length at least 3. -/
@[expose] def IsSimpleMacroCycle (steps : List (Fin 39 × Bool)) : Prop :=
  1 ≤ steps.length ∧
  3 ≤ (steps.map fun s ↦ macroLen s.1).sum ∧
  (steps.map Prod.fst).Nodup ∧
  (steps.map macroStepEntry).Nodup ∧
  ∀ r : Fin steps.length,
    macroStepExit steps[r.val] =
      macroStepEntry (steps[(r.val + 1) % steps.length]'(Nat.mod_lt _
        (lt_of_le_of_lt (Nat.zero_le _) r.isLt)))

private instance instDecidableIsSimpleMacroCycle (steps : List (Fin 39 × Bool)) :
    Decidable (IsSimpleMacroCycle steps) := by
  unfold IsSimpleMacroCycle
  infer_instance

/-- Expand one oriented macro-step `(m, dir)` into its `macroLen m` starting vertices (excluding
the exit base vertex, which begins the next macro-step). -/
def expandMacroStep (s : Fin 39 × Bool) : List AppDVertex :=
  if s.2 then
    (List.finRange (macroLen s.1)).map fun t ↦ stepVert s.1 t.val (le_of_lt t.isLt)
  else
    (List.finRange (macroLen s.1)).map fun t ↦
      stepVert s.1 (macroLen s.1 - t.val) (Nat.sub_le _ _)

private theorem length_expandMacroStep (s : Fin 39 × Bool) :
    (expandMacroStep s).length = macroLen s.1 := by
  unfold expandMacroStep
  cases s.2 <;> simp

private theorem expandMacroStep_ne_nil (s : Fin 39 × Bool) : expandMacroStep s ≠ [] := by
  intro h
  have hlen := length_expandMacroStep s
  rw [h, List.length_nil] at hlen
  have := macroLen_pos s.1
  omega

private theorem expandMacroStep_getElem_zero (s : Fin 39 × Bool) :
    (expandMacroStep s)[0]'(by rw [length_expandMacroStep]; exact macroLen_pos s.1) =
      Sum.inl (macroStepEntry s) := by
  rcases s with ⟨m, dir⟩
  cases dir
  · simp [expandMacroStep, macroStepEntry, stepVert_end]
  · simp [expandMacroStep, macroStepEntry, stepVert_zero]

private theorem expandMacroStep_nodup (s : Fin 39 × Bool) : (expandMacroStep s).Nodup := by
  rcases s with ⟨m, dir⟩
  unfold expandMacroStep
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine List.Nodup.map (fun t₁ t₂ h ↦ ?_) (List.nodup_finRange _)
    have ht1 := t₁.isLt; have ht2 := t₂.isLt
    rcases hv : stepVert m (macroLen m - t₁.val) (Nat.sub_le _ _) with b | p
    · rw [hv] at h
      obtain ⟨h1, _⟩ | ⟨h1, _⟩ := stepVert_eq_inl_iff.mp hv
      · omega
      · obtain ⟨h2, _⟩ | ⟨h2, _⟩ := stepVert_eq_inl_iff.mp h.symm
        · omega
        · exact Fin.ext (by omega)
    · rw [hv] at h
      obtain ⟨_, _, _, hv1⟩ := stepVert_eq_inr_iff.mp hv
      obtain ⟨_, _, _, hv2⟩ := stepVert_eq_inr_iff.mp h.symm
      exact Fin.ext (by omega)
  · simp only [↓reduceIte]
    refine List.Nodup.map (fun t₁ t₂ h ↦ ?_) (List.nodup_finRange _)
    have ht1 := t₁.isLt; have ht2 := t₂.isLt
    rcases hv : stepVert m t₁.val (le_of_lt t₁.isLt) with b | p
    · rw [hv] at h
      obtain ⟨h1, _⟩ | ⟨h1, _⟩ := stepVert_eq_inl_iff.mp hv
      · obtain ⟨h2, _⟩ | ⟨h2, _⟩ := stepVert_eq_inl_iff.mp h.symm
        · exact Fin.ext (by omega)
        · omega
      · omega
    · rw [hv] at h
      obtain ⟨_, _, _, hv1⟩ := stepVert_eq_inr_iff.mp hv
      obtain ⟨_, _, _, hv2⟩ := stepVert_eq_inr_iff.mp h.symm
      exact Fin.ext (by omega)

private theorem mem_expandMacroStep_inl {s : Fin 39 × Bool} {b : Fin 24}
    (h : Sum.inl b ∈ expandMacroStep s) : b = macroStepEntry s := by
  rcases s with ⟨m, dir⟩
  unfold expandMacroStep at h
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨t, ht⟩ := h
    have htlt := t.isLt
    obtain ⟨h1, _⟩ | ⟨_, hb⟩ := stepVert_eq_inl_iff.mp ht
    · omega
    · exact hb
  · simp only [↓reduceIte, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨t, ht⟩ := h
    have htlt := t.isLt
    obtain ⟨_, hb⟩ | ⟨h1, _⟩ := stepVert_eq_inl_iff.mp ht
    · exact hb
    · omega

private theorem mem_expandMacroStep_inr {s : Fin 39 × Bool}
    {p : Σ m : Fin 39, Fin (macroLen m - 1)} (h : Sum.inr p ∈ expandMacroStep s) : p.1 = s.1 := by
  rcases s with ⟨m, dir⟩
  unfold expandMacroStep at h
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨t, ht⟩ := h
    exact (stepVert_eq_inr_iff.mp ht).2.2.1
  · simp only [↓reduceIte, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨t, ht⟩ := h
    exact (stepVert_eq_inr_iff.mp ht).2.2.1

/-- Prefix length before block `r` in a list of blocks. -/
private def blockOffset {α : Type*} (blocks : List (List α)) (r : ℕ) : ℕ :=
  (blocks.take r).flatten.length

private theorem blockOffset_add_lt {α : Type*} {blocks : List (List α)}
    {r t : ℕ} (hr : r < blocks.length) (ht : t < blocks[r].length) :
    blockOffset blocks r + t < blocks.flatten.length := by
  have hsplit : blocks = blocks.take r ++ blocks[r] :: blocks.drop (r + 1) := by
    conv_lhs => rw [← List.take_append_drop r blocks]
    rw [List.drop_eq_getElem_cons hr]
  have hflat : blocks.flatten =
      (blocks.take r).flatten ++ (blocks[r] ++ (blocks.drop (r + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons]
  have hlen := congrArg List.length hflat
  simp only [List.length_append] at hlen
  unfold blockOffset
  omega

private theorem flatten_getElem_blockOffset {α : Type*} {blocks : List (List α)}
    {r t : ℕ} (hr : r < blocks.length) (ht : t < blocks[r].length) :
    blocks.flatten[blockOffset blocks r + t]'(blockOffset_add_lt hr ht) = blocks[r][t] := by
  have hsplit : blocks = blocks.take r ++ blocks[r] :: blocks.drop (r + 1) := by
    conv_lhs => rw [← List.take_append_drop r blocks]
    rw [List.drop_eq_getElem_cons hr]
  have hflat : blocks.flatten =
      (blocks.take r).flatten ++ (blocks[r] ++ (blocks.drop (r + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons]
  have h1 : (blocks.take r).flatten.length ≤ blockOffset blocks r + t := by
    unfold blockOffset; omega
  have h2 : blockOffset blocks r + t - (blocks.take r).flatten.length = t := by
    unfold blockOffset; omega
  calc blocks.flatten[blockOffset blocks r + t]'(blockOffset_add_lt hr ht)
      = ((blocks.take r).flatten ++
          (blocks[r] ++ (blocks.drop (r + 1)).flatten))[blockOffset blocks r + t]'(by
            rw [← hflat]; exact blockOffset_add_lt hr ht) := by
          simp only [hflat]
    _ = (blocks[r] ++ (blocks.drop (r + 1)).flatten)[t]'(by
          simp only [List.length_append]; omega) := by
          rw [List.getElem_append_right h1]
          simp only [h2]
    _ = blocks[r][t] := List.getElem_append_left ht

private theorem flatten_getElem_next_blockOffset {α : Type*} {blocks : List (List α)}
    (hne : ∀ b ∈ blocks, b ≠ []) {r t : ℕ} (hr : r < blocks.length) (ht : t < blocks[r].length) :
    blocks.flatten[(blockOffset blocks r + t + 1) % blocks.flatten.length]'(Nat.mod_lt _
      (lt_of_le_of_lt (Nat.zero_le _) (blockOffset_add_lt hr ht))) =
      if h : t + 1 < blocks[r].length then blocks[r][t + 1]
      else (blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)))[0]'(
        List.length_pos_iff.mpr (hne _ (List.getElem_mem _))) := by
  by_cases ht1 : t + 1 < blocks[r].length
  · simp only [ht1, ↓reduceDIte]
    have hlt := blockOffset_add_lt hr ht1
    have hmod : (blockOffset blocks r + t + 1) % blocks.flatten.length =
        blockOffset blocks r + (t + 1) := by
      rw [add_assoc]
      exact Nat.mod_eq_of_lt hlt
    simpa only [hmod] using flatten_getElem_blockOffset hr ht1
  · simp only [ht1, ↓reduceDIte]
    have htEq : t + 1 = blocks[r].length := by omega
    by_cases hr1 : r + 1 < blocks.length
    · have htake : blocks.take (r + 1) = blocks.take r ++ [blocks[r]] :=
        List.take_succ_eq_append_getElem hr
      have hoff : blockOffset blocks (r + 1) = blockOffset blocks r + blocks[r].length := by
        unfold blockOffset
        rw [htake, List.flatten_append, List.flatten_singleton, List.length_append]
      have hpos : 0 < blocks[r + 1].length :=
        List.length_pos_iff.mpr (hne _ (List.getElem_mem hr1))
      have hlt : blockOffset blocks (r + 1) + 0 < blocks.flatten.length :=
        blockOffset_add_lt hr1 hpos
      have heq : blockOffset blocks r + t + 1 = blockOffset blocks (r + 1) + 0 := by omega
      have hmod : (blockOffset blocks r + t + 1) % blocks.flatten.length =
          blockOffset blocks (r + 1) + 0 := by
        rw [heq]
        exact Nat.mod_eq_of_lt hlt
      have hrmod : (r + 1) % blocks.length = r + 1 := Nat.mod_eq_of_lt hr1
      simpa only [hmod, hrmod] using flatten_getElem_blockOffset hr1 hpos
    · have hrEq : r + 1 = blocks.length := by omega
      have htake : blocks.take (r + 1) = blocks := by rw [hrEq, List.take_length]
      have htake' : blocks.take (r + 1) = blocks.take r ++ [blocks[r]] :=
        List.take_succ_eq_append_getElem hr
      have htot : blocks.flatten.length = blockOffset blocks r + blocks[r].length := by
        unfold blockOffset
        calc blocks.flatten.length
            = (blocks.take (r + 1)).flatten.length := by rw [htake]
          _ = (blocks.take r).flatten.length + blocks[r].length := by
              rw [htake', List.flatten_append, List.flatten_singleton, List.length_append]
      have hmod : (blockOffset blocks r + t + 1) % blocks.flatten.length = 0 := by
        rw [show blockOffset blocks r + t + 1 = blocks.flatten.length by omega, Nat.mod_self]
      have hrmod : (r + 1) % blocks.length = 0 := by rw [hrEq, Nat.mod_self]
      have h0 : 0 < blocks.length := by omega
      have hpos0 : 0 < blocks[0].length :=
        List.length_pos_iff.mpr (hne _ (List.getElem_mem h0))
      have h0eq : (blockOffset blocks r + t + 1) % blocks.flatten.length =
          blockOffset blocks 0 + 0 := by
        rw [hmod]; simp [blockOffset]
      simpa only [h0eq, hrmod] using flatten_getElem_blockOffset h0 hpos0

private theorem exists_block_pos_of_flatten {α : Type*} (blocks : List (List α))
    {k : ℕ} (hk : k < blocks.flatten.length) :
    ∃ (r : ℕ) (hr : r < blocks.length) (t : ℕ) (_ht : t < blocks[r].length),
      k = blockOffset blocks r + t := by
  induction blocks generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append] at hk
    by_cases hkb : k < b.length
    · refine ⟨0, by simp, k, hkb, ?_⟩
      simp [blockOffset]
    · obtain ⟨r, hr, t, ht, hkEq⟩ := ih (k := k - b.length) (by omega)
      refine ⟨r + 1, by simp [hr], t, by simpa using ht, ?_⟩
      have hoff : blockOffset (b :: bs) (r + 1) = b.length + blockOffset bs r := by
        simp [blockOffset]
      omega

/-- Expand a certified simple macro-cycle into a genuine `OrientedSimpleCycle appDGraph`. -/
def expandMacroCycle (steps : List (Fin 39 × Bool)) (h : IsSimpleMacroCycle steps) :
    OrientedSimpleCycle appDGraph where
  verts := (steps.map expandMacroStep).flatten
  length_ge_three := by
    have hlen : ((steps.map expandMacroStep).flatten).length =
        (steps.map fun s ↦ macroLen s.1).sum := by
      rw [List.length_flatten, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ ↦ ?_
      exact length_expandMacroStep s
    rw [hlen]
    exact h.2.1
  nodup := by
    change (steps.flatMap expandMacroStep).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun s _ ↦ expandMacroStep_nodup s, ?_⟩
    have hpair_edge : steps.Pairwise (fun s₁ s₂ ↦ s₁.1 ≠ s₂.1) :=
      List.pairwise_map.mp h.2.2.1
    have hpair_entry : steps.Pairwise (fun s₁ s₂ ↦ macroStepEntry s₁ ≠ macroStepEntry s₂) :=
      List.pairwise_map.mp h.2.2.2.1
    refine List.Pairwise.imp₂ (fun {s₁ s₂} hneE hneV ↦ ?_) hpair_edge hpair_entry
    intro v hv1 hv2
    cases v with
    | inl b =>
      exact hneV ((mem_expandMacroStep_inl hv1).symm.trans (mem_expandMacroStep_inl hv2))
    | inr p =>
      exact hneE ((mem_expandMacroStep_inr hv1).symm.trans (mem_expandMacroStep_inr hv2))
  adj_cycle k := by
    let blocks := steps.map expandMacroStep
    have hne : ∀ b ∈ blocks, b ≠ [] := by
      intro b hb
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hb
      exact expandMacroStep_ne_nil s
    obtain ⟨r, hr, t, ht, hkEq⟩ := exists_block_pos_of_flatten blocks k.isLt
    have hr' : r < steps.length := by simpa [blocks] using hr
    have hget1 : blocks.flatten[k.val] = blocks[r][t] := by
      simpa only [hkEq] using flatten_getElem_blockOffset hr ht
    have hget2 : blocks.flatten[(k.val + 1) % blocks.flatten.length]'(Nat.mod_lt _
        (lt_of_le_of_lt (Nat.zero_le _) k.isLt)) =
        if h' : t + 1 < blocks[r].length then blocks[r][t + 1]
        else (blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)))[0]'(
          List.length_pos_iff.mpr (hne _ (List.getElem_mem _))) := by
      simpa only [hkEq] using flatten_getElem_next_blockOffset hne hr ht
    change appDGraph.Adj blocks.flatten[k]
      (blocks.flatten[(k.val + 1) % blocks.flatten.length]'(Nat.mod_lt _
        (lt_of_le_of_lt (Nat.zero_le _) k.isLt)))
    simp only [Fin.getElem_fin]
    rw [hget1, hget2]
    set s := steps[r]'hr' with hs
    have hbr : blocks[r] = expandMacroStep s := by simp [blocks, s]
    have htL : t < macroLen s.1 := by simpa [hbr, length_expandMacroStep] using ht
    by_cases ht1 : t + 1 < blocks[r].length
    · simp only [ht1, ↓reduceDIte]
      have ht1L : t + 1 < macroLen s.1 := by simpa [hbr, length_expandMacroStep] using ht1
      rcases s with ⟨m, dir⟩
      dsimp only at htL ht1L
      cases dir
      · have hv1 : blocks[r][t] = stepVert m (macroLen m - t) (Nat.sub_le _ _) := by
          simp [hbr, expandMacroStep]
        have hv2 : blocks[r][t + 1] = stepVert m (macroLen m - (t + 1)) (Nat.sub_le _ _) := by
          simp [hbr, expandMacroStep]
        rw [hv1, hv2]
        have heq : macroLen m - (t + 1) + 1 = macroLen m - t := by omega
        have hadj := (appDGraph_adj_step m ⟨macroLen m - (t + 1), by omega⟩).symm
        simpa only [heq] using hadj
      · have hv1 : blocks[r][t] = stepVert m t (le_of_lt htL) := by
          simp [hbr, expandMacroStep]
        have hv2 : blocks[r][t + 1] = stepVert m (t + 1) htL := by
          simp [hbr, expandMacroStep]
        rw [hv1, hv2]
        exact appDGraph_adj_step m ⟨t, htL⟩
    · simp only [ht1, ↓reduceDIte]
      have htEq : t + 1 = macroLen s.1 := by
        have : blocks[r].length = macroLen s.1 := by rw [hbr, length_expandMacroStep]
        omega
      have hnext_head : (blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)))[0]'(
          List.length_pos_iff.mpr (hne _ (List.getElem_mem _))) =
          Sum.inl (macroStepExit s) := by
        have hlenB : blocks.length = steps.length := by simp [blocks]
        have hblk_next : blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)) =
            expandMacroStep (steps[(r + 1) % steps.length]'(Nat.mod_lt _ (by omega))) := by
          simp [blocks, hlenB]
        have hch : macroStepEntry (steps[(r + 1) % steps.length]'(Nat.mod_lt _ (by omega))) =
            macroStepExit s := by
          have h0 := h.2.2.2.2 ⟨r, hr'⟩
          simpa only [hs] using h0.symm
        simpa only [hblk_next, hch] using expandMacroStep_getElem_zero
          (steps[(r + 1) % steps.length]'(Nat.mod_lt _ (by omega)))
      rw [hnext_head]
      rcases s with ⟨m, dir⟩
      dsimp only at htL htEq
      cases dir
      · have hv1 : blocks[r][t] = stepVert m 1 (macroLen_pos m) := by
          have hsub : macroLen m - t = 1 := by omega
          simp [hbr, expandMacroStep, hsub]
        rw [hv1]
        have hexit : (Sum.inl (macroStepExit (m, false)) : AppDVertex) =
            stepVert m 0 (Nat.zero_le _) := by
          simp [macroStepExit, stepVert_zero]
        rw [hexit]
        exact (appDGraph_adj_step m ⟨0, macroLen_pos m⟩).symm
      · have hv1 : blocks[r][t] = stepVert m t (le_of_lt htL) := by
          simp [hbr, expandMacroStep]
        rw [hv1]
        have hexit : (Sum.inl (macroStepExit (m, true)) : AppDVertex) =
            stepVert m (t + 1) htL := by
          simp [macroStepExit, htEq, stepVert_end]
        rw [hexit]
        exact appDGraph_adj_step m ⟨t, htL⟩

/-- Integer boundary coefficient (`+1`, `-1`, or `0`) of macro-cycle `steps` on macro-edge `m`. -/
@[expose] def macroCycleCoeffZ (steps : List (Fin 39 × Bool)) (m : Fin 39) : ℤ :=
  if (m, true) ∈ steps then 1 else if (m, false) ∈ steps then -1 else 0

/-- Exact evaluation of `(expandMacroCycle steps h).boundaryVec appDOrientation` on every
elementary edge `(m, t)`: constant in `t` and equal to `macroCycleCoeffZ steps m`. -/
theorem boundaryVec_expandMacroCycle (steps : List (Fin 39 × Bool)) (h : IsSimpleMacroCycle steps)
    (m : Fin 39) (t : Fin (macroLen m)) :
    (expandMacroCycle steps h).boundaryVec appDOrientation (appDEdgeEquiv ⟨m, t⟩) =
      (macroCycleCoeffZ steps m : ℝ) := by
  set c := expandMacroCycle steps h
  set blocks := steps.map expandMacroStep
  have hne : ∀ b ∈ blocks, b ≠ [] := by
    intro b hb
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hb
    exact expandMacroStep_ne_nil s
  have hdart_at : ∀ (r : ℕ) (hr : r < steps.length) (m₀ : Fin 39) (dir : Bool)
      (_hsr : steps[r] = (m₀, dir)) (u : ℕ) (hu : u < macroLen m₀),
      let hrB : r < blocks.length := by simpa [blocks] using hr
      let huB : u < blocks[r].length := by
        have : blocks[r] = expandMacroStep (m₀, dir) := by simp [blocks, _hsr]
        simpa [this, length_expandMacroStep] using hu
      let k : Fin c.verts.length := ⟨blockOffset blocks r + u, blockOffset_add_lt hrB huB⟩
      if dir then
        c.stepDart k = appDOrientation.dart (appDEdgeEquiv ⟨m₀, ⟨u, hu⟩⟩)
      else
        c.stepDart k = (appDOrientation.dart
          (appDEdgeEquiv ⟨m₀, ⟨macroLen m₀ - 1 - u, by omega⟩⟩)).symm := by
    intro r hr m₀ dir hsr u hu
    dsimp only
    have hrB : r < blocks.length := by simpa [blocks] using hr
    have hbr : blocks[r] = expandMacroStep (m₀, dir) := by simp [blocks, hsr]
    have huB : u < blocks[r].length := by simpa [hbr, length_expandMacroStep] using hu
    let k : Fin c.verts.length := ⟨blockOffset blocks r + u, blockOffset_add_lt hrB huB⟩
    have h1 : (c.stepDart k).fst = blocks[r][u] := by
      rw [c.stepDart_fst]
      exact flatten_getElem_blockOffset hrB huB
    have h2 : (c.stepDart k).snd =
        if h' : u + 1 < blocks[r].length then blocks[r][u + 1]
        else (blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)))[0]'(
          List.length_pos_iff.mpr (hne _ (List.getElem_mem _))) := by
      rw [c.stepDart_snd]
      exact flatten_getElem_next_blockOffset hne hrB huB
    have hnext_head : (blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)))[0]'(
        List.length_pos_iff.mpr (hne _ (List.getElem_mem _))) =
        Sum.inl (macroStepExit (m₀, dir)) := by
      have hlenB : blocks.length = steps.length := by simp [blocks]
      have hblk_next : blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)) =
          expandMacroStep (steps[(r + 1) % steps.length]'(Nat.mod_lt _ (by omega))) := by
        simp [blocks, hlenB]
      have hch : macroStepExit (m₀, dir) =
          macroStepEntry (steps[(r + 1) % steps.length]'(Nat.mod_lt _ (by omega))) := by
        simpa only [hsr] using h.2.2.2.2 ⟨r, hr⟩
      simpa only [hblk_next, hch] using expandMacroStep_getElem_zero
        (steps[(r + 1) % steps.length]'(Nat.mod_lt _ (by omega)))
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [appDOrientation_dart_equiv]
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · rw [h1]
        change blocks[r][u] = stepVert m₀ (macroLen m₀ - 1 - u + 1) (by omega)
        have hsub : macroLen m₀ - u = macroLen m₀ - 1 - u + 1 := by omega
        simp [hbr, expandMacroStep, hsub]
      · rw [h2]
        change (if h' : u + 1 < blocks[r].length then blocks[r][u + 1]
          else (blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)))[0]'(
            List.length_pos_iff.mpr (hne _ (List.getElem_mem _)))) =
          stepVert m₀ (macroLen m₀ - 1 - u) (by omega)
        by_cases hu1 : u + 1 < blocks[r].length
        · simp only [hu1, ↓reduceDIte]
          have hsub : macroLen m₀ - (u + 1) = macroLen m₀ - 1 - u := by omega
          simp [hbr, expandMacroStep, hsub]
        · simp only [hu1, ↓reduceDIte, hnext_head, macroStepExit]
          have hlenr : blocks[r].length = macroLen m₀ := by
            rw [hbr, length_expandMacroStep]
          have hsub : macroLen m₀ - 1 - u = 0 := by omega
          simp [hsub, stepVert_zero]
    · simp only [↓reduceIte]
      rw [appDOrientation_dart_equiv]
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · rw [h1]
        change blocks[r][u] = stepVert m₀ u (le_of_lt hu)
        simp [hbr, expandMacroStep]
      · rw [h2]
        change (if h' : u + 1 < blocks[r].length then blocks[r][u + 1]
          else (blocks[(r + 1) % blocks.length]'(Nat.mod_lt _ (by omega)))[0]'(
            List.length_pos_iff.mpr (hne _ (List.getElem_mem _)))) =
          stepVert m₀ (u + 1) hu
        by_cases hu1 : u + 1 < blocks[r].length
        · simp only [hu1, ↓reduceDIte]
          simp [hbr, expandMacroStep]
        · simp only [hu1, ↓reduceDIte, hnext_head, macroStepExit]
          have hlenr : blocks[r].length = macroLen m₀ := by
            rw [hbr, length_expandMacroStep]
          have huEq : u + 1 = macroLen m₀ := by omega
          simp [huEq, stepVert_end]
  unfold macroCycleCoeffZ
  by_cases hpos : (m, true) ∈ steps
  · simp only [hpos, ↓reduceIte, Int.cast_one]
    obtain ⟨r, hr, hrEq⟩ := List.getElem_of_mem hpos
    have hst := hdart_at r hr m true hrEq t.val t.isLt
    simp only [↓reduceIte] at hst
    exact c.boundaryVec_apply_of_stepDart_eq appDOrientation hst
  · by_cases hneg : (m, false) ∈ steps
    · simp only [hpos, hneg, ↓reduceIte, Int.cast_neg, Int.cast_one]
      obtain ⟨r, hr, hrEq⟩ := List.getElem_of_mem hneg
      have hst := hdart_at r hr m false hrEq (macroLen m - 1 - t.val) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hst
      have htback : (⟨macroLen m - 1 - (macroLen m - 1 - t.val), by omega⟩ : Fin (macroLen m)) =
          t := Fin.ext (by dsimp only; omega)
      rw [htback] at hst
      exact c.boundaryVec_apply_of_stepDart_symm appDOrientation hst
    · simp only [hpos, hneg, ↓reduceIte, Int.cast_zero]
      refine c.boundaryVec_apply_of_not_mem appDOrientation fun k hkEq ↦ ?_
      obtain ⟨r, hrB, u, huB, hkVal⟩ := exists_block_pos_of_flatten blocks k.isLt
      have hr : r < steps.length := by simpa [blocks] using hrB
      rcases hsr : steps[r] with ⟨m₀, dir⟩
      have hbr : blocks[r] = expandMacroStep (m₀, dir) := by simp [blocks, hsr]
      have hu : u < macroLen m₀ := by simpa [hbr, length_expandMacroStep] using huB
      have hst := hdart_at r hr m₀ dir hsr u hu
      dsimp only at hst
      have hkFin : (⟨blockOffset blocks r + u, blockOffset_add_lt
          (by simpa [blocks] using hr) (by simpa [hbr, length_expandMacroStep] using hu)⟩ :
          Fin c.verts.length) = k := Fin.ext hkVal.symm
      rw [hkFin] at hst
      have hedge : (c.stepDart k).edge = (appDEdgeEquiv ⟨m, t⟩).1 := congrArg Subtype.val hkEq
      have hmemr : (m₀, dir) ∈ steps := hsr ▸ List.getElem_mem hr
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte] at hst
        rw [hst, SimpleGraph.Dart.edge_symm, appDOrientation.dart_edge] at hedge
        have heq := appDEdgeEquiv.injective (Subtype.ext hedge)
        have hmEq : m₀ = m := (Sigma.mk.inj heq).1
        subst hmEq
        exact hneg hmemr
      · simp only [↓reduceIte] at hst
        rw [hst, appDOrientation.dart_edge] at hedge
        have heq := appDEdgeEquiv.injective (Subtype.ext hedge)
        have hmEq : m₀ = m := (Sigma.mk.inj heq).1
        subst hmEq
        exact hpos hmemr

end MacroCycleExpansion

section FlowsAndCounterexample

/-- Lift a macro-edge vector `g : Fin 39 → ℝ` to a real 1-cochain on `appDGraph` (constant along
every subdivided macro-edge). -/
noncomputable def macroFlow (g : Fin 39 → ℝ) : EuclideanSpace ℝ appDGraph.edgeSet :=
  WithLp.toLp 2 fun e ↦ g (appDEdgeEquiv.symm e).1

private theorem macroFlow_apply (g : Fin 39 → ℝ) (m : Fin 39) (t : Fin (macroLen m)) :
    macroFlow g (appDEdgeEquiv ⟨m, t⟩) = g m := by
  simp [macroFlow]

/-- Exact symbolic Euclidean squared norm of any constant-per-macro-edge flow on `appDGraph`,
valid for arbitrary path lengths (including `15⁷`) without expanding internal edges. -/
theorem norm_sq_macroFlow (g : Fin 39 → ℝ) :
    ‖macroFlow g‖ ^ 2 = ∑ m : Fin 39, (macroLen m : ℝ) * (g m) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp appDEdgeEquiv]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, macroFlow_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Computable integer squared norm of a short-edge residual `r : Fin 39 → ℤ` vanishing on
`π₀, π₁, π₂`. -/
@[expose] def shortScoreZ (r : Fin 39 → ℤ) : ℤ :=
  ((List.finRange 36).map fun k ↦
    (macroLen ⟨k.val + 3, by omega⟩ : ℤ) * (r ⟨k.val + 3, by omega⟩) ^ 2).sum

private theorem shortScoreZ_eq_sum (r : Fin 39 → ℤ) :
    (shortScoreZ r : ℝ) =
      ∑ k : Fin 36, (macroLen ⟨k.val + 3, by omega⟩ : ℝ) * (r ⟨k.val + 3, by omega⟩ : ℝ) ^ 2 := by
  unfold shortScoreZ
  rw [← Fin.sum_univ_def]
  push_cast
  rfl

private theorem norm_sq_macroFlow_of_pi_zero {r : Fin 39 → ℤ}
    (h0 : r 0 = 0) (h1 : r 1 = 0) (h2 : r 2 = 0) :
    ‖macroFlow (fun m ↦ (r m : ℝ))‖ ^ 2 = (shortScoreZ r : ℝ) := by
  rw [norm_sq_macroFlow, shortScoreZ_eq_sum]
  have hsplit : ∑ m : Fin 39, (macroLen m : ℝ) * (r m : ℝ) ^ 2 =
      (∑ i : Fin 3, (macroLen ⟨i.val, by omega⟩ : ℝ) * (r ⟨i.val, by omega⟩ : ℝ) ^ 2) +
      ∑ k : Fin 36, (macroLen ⟨k.val + 3, by omega⟩ : ℝ) * (r ⟨k.val + 3, by omega⟩ : ℝ) ^ 2 := by
    have h := Fin.sum_univ_add (a := 3) (b := 36)
      (f := fun m : Fin (3 + 36) ↦ (macroLen m : ℝ) * (r m : ℝ) ^ 2)
    simpa [Fin.castAdd, Fin.castLE, Fin.natAdd, add_comm] using h
  rw [hsplit, Fin.sum_univ_three]
  have hr0 : (r ⟨0, by omega⟩ : ℝ) = 0 := by exact_mod_cast h0
  have hr1 : (r ⟨1, by omega⟩ : ℝ) = 0 := by exact_mod_cast h1
  have hr2 : (r ⟨2, by omega⟩ : ℝ) = 0 := by exact_mod_cast h2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  change (macroLen ⟨0, by omega⟩ : ℝ) * (r ⟨0, by omega⟩ : ℝ) ^ 2 +
      (macroLen ⟨1, by omega⟩ : ℝ) * (r ⟨1, by omega⟩ : ℝ) ^ 2 +
      (macroLen ⟨2, by omega⟩ : ℝ) * (r ⟨2, by omega⟩ : ℝ) ^ 2 + _ = _
  rw [hr0, hr1, hr2]
  ring

/-- Literal macro-cycle `χ₀` representing `x₀` (`main.tex:887`). -/
@[expose] def chi0PosSteps : List (Fin 39 × Bool) :=
  [(0, true), (24, true), (6, true), (16, true), (7, true), (17, true), (8, true),
   (25, true), (12, true), (22, true), (13, true), (23, true), (14, true), (26, true)]

/-- Literal macro-cycle `χ̄₀` representing `¬x₀` (`main.tex:887`). -/
@[expose] def chi0NegSteps : List (Fin 39 × Bool) :=
  [(0, true), (27, true), (9, true), (19, true), (10, true), (20, true), (11, true), (28, true)]

/-- Literal macro-cycle `χ₁` representing `x₁` (`main.tex:887`). -/
@[expose] def chi1PosSteps : List (Fin 39 × Bool) :=
  [(1, true), (29, true), (7, true), (17, true), (8, true), (15, true), (6, true),
   (30, true), (10, true), (20, true), (11, true), (18, true), (9, true), (31, true)]

/-- Literal macro-cycle `χ̄₁` representing `¬x₁` (`main.tex:887`). -/
@[expose] def chi1NegSteps : List (Fin 39 × Bool) :=
  [(1, true), (32, true), (13, true), (23, true), (14, true), (21, true), (12, true), (33, true)]

/-- Literal macro-cycle `χ₂` representing `x₂` (`main.tex:887`). -/
@[expose] def chi2PosSteps : List (Fin 39 × Bool) :=
  [(2, true), (34, true), (8, true), (15, true), (6, true), (16, true), (7, true),
   (35, true), (11, true), (18, true), (9, true), (19, true), (10, true), (36, true)]

/-- Literal macro-cycle `χ̄₂` representing `¬x₂` (`main.tex:887`). -/
@[expose] def chi2NegSteps : List (Fin 39 × Bool) :=
  [(2, true), (37, true), (14, true), (21, true), (12, true), (22, true), (13, true), (38, true)]

/-- Counterexample cycle `C₂` traversing `+π₁` and `+π₂` through clause `c₂`. -/
@[expose] def c2Steps : List (Fin 39 × Bool) :=
  [(1, true), (32, true), (13, true), (38, true), (2, true),
   (37, true), (14, true), (21, true), (12, true), (33, true)]

/-- Counterexample cycle `C₃` traversing `+π₁` and `-π₂` via short cuts in clauses `c₀, c₁`. -/
@[expose] def c3Steps : List (Fin 39 × Bool) :=
  [(1, true), (29, true), (7, true), (17, true), (34, false),
   (2, false), (36, false), (10, false), (19, false), (31, true)]

/-- Variable-loop macro-cycles `πᵢ ∪ {loopᵢ}` contributing to `f_d` (`main.tex:951-952`). -/
@[expose] def varLoopSteps (i : Fin 3) : List (Fin 39 × Bool) :=
  [(⟨i.val, by omega⟩, true), (⟨i.val + 3, by omega⟩, true)]

/-- Clause macro-cycles `γⱼ` contributing to `f_d` (`main.tex:951`). -/
@[expose] def clauseCycleSteps (j : Fin 3) : List (Fin 39 × Bool) :=
  [(⟨6 + 3 * j.val, by omega⟩, true), (⟨15 + 3 * j.val + 1, by omega⟩, true),
   (⟨6 + 3 * j.val + 1, by omega⟩, true), (⟨15 + 3 * j.val + 2, by omega⟩, true),
   (⟨6 + 3 * j.val + 2, by omega⟩, true), (⟨15 + 3 * j.val, by omega⟩, true)]

private theorem isSimple_chi0Pos : IsSimpleMacroCycle chi0PosSteps := by decide
private theorem isSimple_chi0Neg : IsSimpleMacroCycle chi0NegSteps := by decide
private theorem isSimple_chi1Pos : IsSimpleMacroCycle chi1PosSteps := by decide
private theorem isSimple_chi1Neg : IsSimpleMacroCycle chi1NegSteps := by decide
private theorem isSimple_chi2Pos : IsSimpleMacroCycle chi2PosSteps := by decide
private theorem isSimple_chi2Neg : IsSimpleMacroCycle chi2NegSteps := by decide
private theorem isSimple_c2 : IsSimpleMacroCycle c2Steps := by decide
private theorem isSimple_c3 : IsSimpleMacroCycle c3Steps := by decide
private theorem isSimple_varLoop (i : Fin 3) : IsSimpleMacroCycle (varLoopSteps i) := by
  fin_cases i <;> decide
private theorem isSimple_clauseCycle (j : Fin 3) : IsSimpleMacroCycle (clauseCycleSteps j) := by
  fin_cases j <;> decide

/-- Literal cycle `χ₀` in `appDGraph`. -/
def appDChi0Pos : OrientedSimpleCycle appDGraph := expandMacroCycle chi0PosSteps isSimple_chi0Pos
/-- Literal cycle `χ̄₀` in `appDGraph`. -/
def appDChi0Neg : OrientedSimpleCycle appDGraph := expandMacroCycle chi0NegSteps isSimple_chi0Neg
/-- Literal cycle `χ₁` in `appDGraph`. -/
def appDChi1Pos : OrientedSimpleCycle appDGraph := expandMacroCycle chi1PosSteps isSimple_chi1Pos
/-- Literal cycle `χ̄₁` in `appDGraph`. -/
def appDChi1Neg : OrientedSimpleCycle appDGraph := expandMacroCycle chi1NegSteps isSimple_chi1Neg
/-- Literal cycle `χ₂` in `appDGraph`. -/
def appDChi2Pos : OrientedSimpleCycle appDGraph := expandMacroCycle chi2PosSteps isSimple_chi2Pos
/-- Literal cycle `χ̄₂` in `appDGraph`. -/
def appDChi2Neg : OrientedSimpleCycle appDGraph := expandMacroCycle chi2NegSteps isSimple_chi2Neg
/-- Counterexample cycle `C₂` in `appDGraph`. -/
def appDCycle2 : OrientedSimpleCycle appDGraph := expandMacroCycle c2Steps isSimple_c2
/-- Counterexample cycle `C₃` in `appDGraph`. -/
def appDCycle3 : OrientedSimpleCycle appDGraph := expandMacroCycle c3Steps isSimple_c3

/-- The 6 literal flows `f_{i,1} = √p · ∂₂(χᵢ)` and `f_{i,0} = √p · ∂₂(χ̄ᵢ)`
(`main.tex:925-926`). -/
noncomputable def appDFlow01 : EuclideanSpace ℝ appDGraph.edgeSet :=
  Real.sqrt (appDP : ℝ) • appDChi0Pos.boundaryVec appDOrientation
/-- Flow `f_{0,0} = √p · ∂₂(χ̄₀)`. -/
noncomputable def appDFlow00 : EuclideanSpace ℝ appDGraph.edgeSet :=
  Real.sqrt (appDP : ℝ) • appDChi0Neg.boundaryVec appDOrientation
/-- Flow `f_{1,1} = √p · ∂₂(χ₁)`. -/
noncomputable def appDFlow11 : EuclideanSpace ℝ appDGraph.edgeSet :=
  Real.sqrt (appDP : ℝ) • appDChi1Pos.boundaryVec appDOrientation
/-- Flow `f_{1,0} = √p · ∂₂(χ̄₁)`. -/
noncomputable def appDFlow10 : EuclideanSpace ℝ appDGraph.edgeSet :=
  Real.sqrt (appDP : ℝ) • appDChi1Neg.boundaryVec appDOrientation
/-- Flow `f_{2,1} = √p · ∂₂(χ₂)`. -/
noncomputable def appDFlow21 : EuclideanSpace ℝ appDGraph.edgeSet :=
  Real.sqrt (appDP : ℝ) • appDChi2Pos.boundaryVec appDOrientation
/-- Flow `f_{2,0} = √p · ∂₂(χ̄₂)`. -/
noncomputable def appDFlow20 : EuclideanSpace ℝ appDGraph.edgeSet :=
  Real.sqrt (appDP : ℝ) • appDChi2Neg.boundaryVec appDOrientation

/-- The clause-evaluation flow `f_d` (`main.tex:950-952`): value `1` on all variable paths `πᵢ`,
loop edges, and clause cycles `γⱼ`, and `0` on all connecting edges. -/
noncomputable def appDFlowD : EuclideanSpace ℝ appDGraph.edgeSet :=
  (∑ i : Fin 3, (expandMacroCycle (varLoopSteps i) (isSimple_varLoop i)).boundaryVec
    appDOrientation) +
  (∑ j : Fin 3, (expandMacroCycle (clauseCycleSteps j) (isSimple_clauseCycle j)).boundaryVec
    appDOrientation)

/-- Exact list of `2l + 1 = 7` flows specified in Appendix D (`main.tex:921-953`). -/
noncomputable def appDFlows : List (EuclideanSpace ℝ appDGraph.edgeSet) :=
  [appDFlow01, appDFlow00, appDFlow11, appDFlow10, appDFlow21, appDFlow20, appDFlowD]

private theorem boundaryLin1_boundaryVec_zero (c : OrientedSimpleCycle appDGraph) :
    boundaryLin1 appDOrientation (c.boundaryVec appDOrientation) = 0 := by
  ext v
  have hv := congrFun (CellComplex2.boundaryMatrix1_mulVec_boundaryVec appDOrientation c) v
  rw [boundaryLin1_apply]
  simpa [Matrix.mulVec, dotProduct] using hv

/-- All 7 flows of the literal Appendix D construction are gradient-free (`B₁ f = 0`,
`main.tex:925, 952`). -/
theorem appDFlows_gradFree : ∀ f ∈ appDFlows, boundaryLin1 appDOrientation f = 0 := by
  intro f hf
  simp only [appDFlows, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [appDFlow01, boundaryLin1_boundaryVec_zero]
  · simp [appDFlow00, boundaryLin1_boundaryVec_zero]
  · simp [appDFlow11, boundaryLin1_boundaryVec_zero]
  · simp [appDFlow10, boundaryLin1_boundaryVec_zero]
  · simp [appDFlow21, boundaryLin1_boundaryVec_zero]
  · simp [appDFlow20, boundaryLin1_boundaryVec_zero]
  · simp only [appDFlowD, map_add, map_sum, boundaryLin1_boundaryVec_zero, Finset.sum_const_zero,
      add_zero]

/-- Macro-edge indicator of `f_d` (`1` on `πᵢ`, `loopᵢ`, `seg`, `short`; `0` on connectors). -/
@[expose] def fdCoeffZ (m : Fin 39) : ℤ :=
  if m.val < 24 then 1 else 0

private theorem appDFlowD_eq_macroFlow :
    appDFlowD = macroFlow (fun m ↦ (fdCoeffZ m : ℝ)) := by
  ext e
  obtain ⟨⟨m, t⟩, rfl⟩ := appDEdgeEquiv.surjective e
  rw [macroFlow_apply]
  simp only [appDFlowD, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    boundaryVec_expandMacroCycle]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_cast
  have hZ : (macroCycleCoeffZ (varLoopSteps 0) m + macroCycleCoeffZ (varLoopSteps 1) m +
      macroCycleCoeffZ (varLoopSteps 2) m) +
      (macroCycleCoeffZ (clauseCycleSteps 0) m + macroCycleCoeffZ (clauseCycleSteps 1) m +
      macroCycleCoeffZ (clauseCycleSteps 2) m) = fdCoeffZ m := by
    fin_cases m <;> decide
  exact hZ

/-- Exact squared threshold `ε² = p - 2 + ∑ᵢ ‖f_{i,0} - f_{i,1}‖₂²` from `main.tex:945`. -/
noncomputable def appDEpsSq : ℝ :=
  ((appDP : ℝ) - 2) +
    (‖appDFlow00 - appDFlow01‖ ^ 2 + ‖appDFlow10 - appDFlow11‖ ^ 2 +
      ‖appDFlow20 - appDFlow21‖ ^ 2)

/-- Exact Frobenius-norm threshold `ε = √(ε²)` (`main.tex:848-849, 945`). -/
noncomputable def appDEps : ℝ := Real.sqrt appDEpsSq

private theorem norm_sq_diff_literal (s₁ s₂ : List (Fin 39 × Bool))
    (h₁ : IsSimpleMacroCycle s₁) (h₂ : IsSimpleMacroCycle s₂)
    (h0 : macroCycleCoeffZ s₁ 0 - macroCycleCoeffZ s₂ 0 = 0)
    (h1 : macroCycleCoeffZ s₁ 1 - macroCycleCoeffZ s₂ 1 = 0)
    (h2 : macroCycleCoeffZ s₁ 2 - macroCycleCoeffZ s₂ 2 = 0) :
    ‖Real.sqrt (appDP : ℝ) • (expandMacroCycle s₁ h₁).boundaryVec appDOrientation -
      Real.sqrt (appDP : ℝ) • (expandMacroCycle s₂ h₂).boundaryVec appDOrientation‖ ^ 2 =
      (appDP : ℝ) * (shortScoreZ (fun m ↦ macroCycleCoeffZ s₁ m - macroCycleCoeffZ s₂ m) : ℝ) := by
  have heq : Real.sqrt (appDP : ℝ) • (expandMacroCycle s₁ h₁).boundaryVec appDOrientation -
      Real.sqrt (appDP : ℝ) • (expandMacroCycle s₂ h₂).boundaryVec appDOrientation =
      Real.sqrt (appDP : ℝ) •
        macroFlow (fun m ↦ ((macroCycleCoeffZ s₁ m - macroCycleCoeffZ s₂ m : ℤ) : ℝ)) := by
    ext e
    obtain ⟨⟨m, t⟩, rfl⟩ := appDEdgeEquiv.surjective e
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, boundaryVec_expandMacroCycle,
      macroFlow_apply, Int.cast_sub]
    ring
  rw [heq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
    norm_sq_macroFlow_of_pi_zero h0 h1 h2]

/-- Exact evaluation of the Appendix D squared threshold: `ε² = 6583`. -/
theorem appDEpsSq_eq : appDEpsSq = 6583 := by
  unfold appDEpsSq appDFlow00 appDFlow01 appDFlow10 appDFlow11 appDFlow20 appDFlow21
    appDChi0Neg appDChi0Pos appDChi1Neg appDChi1Pos appDChi2Neg appDChi2Pos
  rw [norm_sq_diff_literal _ _ _ _ (by decide) (by decide) (by decide),
    norm_sq_diff_literal _ _ _ _ (by decide) (by decide) (by decide),
    norm_sq_diff_literal _ _ _ _ (by decide) (by decide) (by decide)]
  have hq0 : shortScoreZ (fun m ↦ macroCycleCoeffZ chi0NegSteps m -
      macroCycleCoeffZ chi0PosSteps m) = 146 := by decide
  have hq1 : shortScoreZ (fun m ↦ macroCycleCoeffZ chi1NegSteps m -
      macroCycleCoeffZ chi1PosSteps m) = 146 := by decide
  have hq2 : shortScoreZ (fun m ↦ macroCycleCoeffZ chi2NegSteps m -
      macroCycleCoeffZ chi2PosSteps m) = 146 := by decide
  rw [hq0, hq1, hq2]
  norm_num [appDP]

/-- The three counterexample 2-cells `[C₁, C₂, C₃]` have pairwise distinct boundary edge sets. -/
private theorem appDCounterexample_distinct :
    ([appDChi0Pos, appDCycle2, appDCycle3].map OrientedSimpleCycle.edgeSetOf).Nodup := by
  have hne_of_bvec : ∀ (c₁ c₂ : OrientedSimpleCycle appDGraph) (m : Fin 39),
      c₁.boundaryVec appDOrientation (appDEdgeEquiv ⟨m, ⟨0, macroLen_pos m⟩⟩) ≠ 0 →
      c₂.boundaryVec appDOrientation (appDEdgeEquiv ⟨m, ⟨0, macroLen_pos m⟩⟩) = 0 →
      c₁.edgeSetOf ≠ c₂.edgeSetOf := by
    intro c₁ c₂ m h1 h2 heq
    set e := appDEdgeEquiv ⟨m, ⟨0, macroLen_pos m⟩⟩
    have hmem1 : e.1 ∈ c₁.edgeSetOf := by
      rw [OrientedSimpleCycle.mem_edgeSetOf_iff]
      by_contra hnot
      push Not at hnot
      have hnotk : ∀ k : Fin c₁.verts.length, c₁.stepEdge k ≠ e := by
        intro k hk
        exact hnot k (congrArg Subtype.val hk)
      exact h1 (c₁.boundaryVec_apply_of_not_mem appDOrientation hnotk)
    rw [heq, OrientedSimpleCycle.mem_edgeSetOf_iff] at hmem1
    obtain ⟨k, hk⟩ := hmem1
    rcases appDOrientation.eq_or_eq_symm (c₂.stepDart k) e hk with hd | hd
    · have := c₂.boundaryVec_apply_of_stepDart_eq appDOrientation hd
      linarith
    · have := c₂.boundaryVec_apply_of_stepDart_symm appDOrientation hd
      linarith
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine hne_of_bvec appDChi0Pos appDCycle2 0 ?_ ?_
    · rw [appDChi0Pos, boundaryVec_expandMacroCycle]; norm_num [macroCycleCoeffZ, chi0PosSteps]
    · rw [appDCycle2, boundaryVec_expandMacroCycle]; norm_num [macroCycleCoeffZ, c2Steps]
  · refine hne_of_bvec appDChi0Pos appDCycle3 0 ?_ ?_
    · rw [appDChi0Pos, boundaryVec_expandMacroCycle]; norm_num [macroCycleCoeffZ, chi0PosSteps]
    · rw [appDCycle3, boundaryVec_expandMacroCycle]; norm_num [macroCycleCoeffZ, c3Steps]
  · refine hne_of_bvec appDCycle2 appDCycle3 32 ?_ ?_
    · rw [appDCycle2, boundaryVec_expandMacroCycle]; norm_num [macroCycleCoeffZ, c2Steps]
    · rw [appDCycle3, boundaryVec_expandMacroCycle]; norm_num [macroCycleCoeffZ, c3Steps]

/-- The 3-cell complex `𝒞 = (G(𝒮₀), [C₁, C₂, C₃])` refuting the literal Appendix D reduction. -/
def appDCounterexampleComplex : CellComplex2 appDGraph appDOrientation where
  cells := [appDChi0Pos, appDCycle2, appDCycle3]
  distinct_cells := appDCounterexample_distinct

private theorem boundaryLin2_counterexample (a₀ a₁ a₂ : ℝ) :
    appDCounterexampleComplex.boundaryLin2
      (WithLp.toLp 2 (fun i : Fin appDCounterexampleComplex.cells.length ↦
        match i.val with | 0 => a₀ | 1 => a₁ | _ => a₂)) =
      a₀ • appDChi0Pos.boundaryVec appDOrientation +
      a₁ • appDCycle2.boundaryVec appDOrientation +
      a₂ • appDCycle3.boundaryVec appDOrientation := by
  ext e
  rw [appDCounterexampleComplex.boundaryLin2_apply]
  have hsum : ∑ j : Fin appDCounterexampleComplex.cells.length,
      (appDCounterexampleComplex.cells[j]).boundaryVec appDOrientation e *
        (match j.val with | 0 => a₀ | 1 => a₁ | _ => a₂) =
      appDChi0Pos.boundaryVec appDOrientation e * a₀ +
      appDCycle2.boundaryVec appDOrientation e * a₁ +
      appDCycle3.boundaryVec appDOrientation e * a₂ := by
    change ∑ j : Fin 3,
      ([appDChi0Pos, appDCycle2, appDCycle3][j.val]'(j.isLt)).boundaryVec appDOrientation e *
        (match j.val with | 0 => a₀ | 1 => a₁ | _ => a₂) = _
    rw [Fin.sum_univ_three]
    rfl
  rw [show (∑ j : Fin appDCounterexampleComplex.cells.length,
      (appDCounterexampleComplex.cells[j]).boundaryVec appDOrientation e *
        (WithLp.toLp 2 (fun i : Fin appDCounterexampleComplex.cells.length ↦
          match i.val with | 0 => a₀ | 1 => a₁ | _ => a₂)) j) =
      appDChi0Pos.boundaryVec appDOrientation e * a₀ +
      appDCycle2.boundaryVec appDOrientation e * a₁ +
      appDCycle3.boundaryVec appDOrientation e * a₂ from hsum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Half-integer residual bound using pure integer arithmetic (`2 * ξ = (c₀, c₁, c₂) ∈ ℤ³`). -/
private theorem harmProj_sq_le_of_half_int (scale : ℝ)
    (target : Fin 39 → ℤ) (c₀ c₁ c₂ : ℤ)
    (h0 : 2 * target 0 - (c₀ * macroCycleCoeffZ chi0PosSteps 0 + c₁ * macroCycleCoeffZ c2Steps 0 +
      c₂ * macroCycleCoeffZ c3Steps 0) = 0)
    (h1 : 2 * target 1 - (c₀ * macroCycleCoeffZ chi0PosSteps 1 + c₁ * macroCycleCoeffZ c2Steps 1 +
      c₂ * macroCycleCoeffZ c3Steps 1) = 0)
    (h2 : 2 * target 2 - (c₀ * macroCycleCoeffZ chi0PosSteps 2 + c₁ * macroCycleCoeffZ c2Steps 2 +
      c₂ * macroCycleCoeffZ c3Steps 2) = 0) :
    ‖appDCounterexampleComplex.harmProj
        (scale • macroFlow (fun m ↦ (target m : ℝ)))‖ ^ 2 ≤
      scale ^ 2 / 4 * (shortScoreZ (fun m ↦ 2 * target m -
        (c₀ * macroCycleCoeffZ chi0PosSteps m + c₁ * macroCycleCoeffZ c2Steps m +
          c₂ * macroCycleCoeffZ c3Steps m)) : ℝ) := by
  let ξ : EuclideanSpace ℝ (Fin appDCounterexampleComplex.cells.length) :=
    WithLp.toLp 2 (fun i ↦ match i.val with
      | 0 => scale * ((c₀ : ℝ) / 2) | 1 => scale * ((c₁ : ℝ) / 2) | _ => scale * ((c₂ : ℝ) / 2))
  have hle := appDCounterexampleComplex.norm_harmProj_sq_le
    (scale • macroFlow (fun m ↦ (target m : ℝ))) ξ
  have hdiff : scale • macroFlow (fun m ↦ (target m : ℝ)) -
      appDCounterexampleComplex.boundaryLin2 ξ =
      (scale / 2) • macroFlow (fun m ↦
        ((2 * target m - (c₀ * macroCycleCoeffZ chi0PosSteps m + c₁ * macroCycleCoeffZ c2Steps m +
          c₂ * macroCycleCoeffZ c3Steps m) : ℤ) : ℝ)) := by
    rw [boundaryLin2_counterexample]
    ext e
    obtain ⟨⟨m, t⟩, rfl⟩ := appDEdgeEquiv.surjective e
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, macroFlow_apply,
      appDChi0Pos, appDCycle2, appDCycle3, boundaryVec_expandMacroCycle, Int.cast_sub,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    norm_sq_macroFlow_of_pi_zero h0 h1 h2] at hle
  have htwo : (2 : ℝ) ^ 2 = 4 := by norm_num
  rwa [htwo] at hle

/-- Exact squared-loss upper bound `loss²(𝒞, F(𝒮₀)) ≤ 6434 < 6583 = ε²` for the 3-cell complex
`appDCounterexampleComplex` (`C₁, C₂, C₃`). -/
theorem appDCounterexample_lossSq_le :
    cellComplexLossSq appDCounterexampleComplex appDFlows ≤ 6434 := by
  have hmacro : ∀ (s : List (Fin 39 × Bool)) (hs : IsSimpleMacroCycle s),
      Real.sqrt (appDP : ℝ) • (expandMacroCycle s hs).boundaryVec appDOrientation =
        Real.sqrt (appDP : ℝ) • macroFlow (fun m ↦ (macroCycleCoeffZ s m : ℝ)) := by
    intro s hs
    ext e
    obtain ⟨⟨m, t⟩, rfl⟩ := appDEdgeEquiv.surjective e
    simp only [PiLp.smul_apply, smul_eq_mul, boundaryVec_expandMacroCycle, macroFlow_apply]
  have hsqp : Real.sqrt (appDP : ℝ) ^ 2 = 15 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num [appDP]
  have hf01 : ‖appDCounterexampleComplex.harmProj appDFlow01‖ ^ 2 ≤ 0 := by
    rw [appDFlow01, appDChi0Pos, hmacro]
    have h := harmProj_sq_le_of_half_int (Real.sqrt (appDP : ℝ))
      (macroCycleCoeffZ chi0PosSteps) 2 0 0 (by decide) (by decide) (by decide)
    have hq : shortScoreZ (fun m ↦ 2 * macroCycleCoeffZ chi0PosSteps m -
        (2 * macroCycleCoeffZ chi0PosSteps m + 0 * macroCycleCoeffZ c2Steps m +
          0 * macroCycleCoeffZ c3Steps m)) = 0 := by decide
    exact h.trans (by rw [hq, hsqp]; norm_num)
  have hf00 : ‖appDCounterexampleComplex.harmProj appDFlow00‖ ^ 2 ≤ 2190 := by
    rw [appDFlow00, appDChi0Neg, hmacro]
    have h := harmProj_sq_le_of_half_int (Real.sqrt (appDP : ℝ))
      (macroCycleCoeffZ chi0NegSteps) 2 0 0 (by decide) (by decide) (by decide)
    have hq : shortScoreZ (fun m ↦ 2 * macroCycleCoeffZ chi0NegSteps m -
        (2 * macroCycleCoeffZ chi0PosSteps m + 0 * macroCycleCoeffZ c2Steps m +
          0 * macroCycleCoeffZ c3Steps m)) = 584 := by decide
    exact h.trans (by rw [hq, hsqp]; norm_num)
  have hf11 : ‖appDCounterexampleComplex.harmProj appDFlow11‖ ^ 2 ≤ 3465 / 2 := by
    rw [appDFlow11, appDChi1Pos, hmacro]
    have h := harmProj_sq_le_of_half_int (Real.sqrt (appDP : ℝ))
      (macroCycleCoeffZ chi1PosSteps) 0 1 1 (by decide) (by decide) (by decide)
    have hq : shortScoreZ (fun m ↦ 2 * macroCycleCoeffZ chi1PosSteps m -
        (0 * macroCycleCoeffZ chi0PosSteps m + 1 * macroCycleCoeffZ c2Steps m +
          1 * macroCycleCoeffZ c3Steps m)) = 462 := by decide
    exact h.trans (by rw [hq, hsqp]; norm_num)
  have hf10 : ‖appDCounterexampleComplex.harmProj appDFlow10‖ ^ 2 ≤ 675 / 2 := by
    rw [appDFlow10, appDChi1Neg, hmacro]
    have h := harmProj_sq_le_of_half_int (Real.sqrt (appDP : ℝ))
      (macroCycleCoeffZ chi1NegSteps) 0 1 1 (by decide) (by decide) (by decide)
    have hq : shortScoreZ (fun m ↦ 2 * macroCycleCoeffZ chi1NegSteps m -
        (0 * macroCycleCoeffZ chi0PosSteps m + 1 * macroCycleCoeffZ c2Steps m +
          1 * macroCycleCoeffZ c3Steps m)) = 90 := by decide
    exact h.trans (by rw [hq, hsqp]; norm_num)
  have hf21 : ‖appDCounterexampleComplex.harmProj appDFlow21‖ ^ 2 ≤ 3465 / 2 := by
    rw [appDFlow21, appDChi2Pos, hmacro]
    have h := harmProj_sq_le_of_half_int (Real.sqrt (appDP : ℝ))
      (macroCycleCoeffZ chi2PosSteps) 0 1 (-1) (by decide) (by decide) (by decide)
    have hq : shortScoreZ (fun m ↦ 2 * macroCycleCoeffZ chi2PosSteps m -
        (0 * macroCycleCoeffZ chi0PosSteps m + 1 * macroCycleCoeffZ c2Steps m +
          (-1) * macroCycleCoeffZ c3Steps m)) = 462 := by decide
    exact h.trans (by rw [hq, hsqp]; norm_num)
  have hf20 : ‖appDCounterexampleComplex.harmProj appDFlow20‖ ^ 2 ≤ 675 / 2 := by
    rw [appDFlow20, appDChi2Neg, hmacro]
    have h := harmProj_sq_le_of_half_int (Real.sqrt (appDP : ℝ))
      (macroCycleCoeffZ chi2NegSteps) 0 1 (-1) (by decide) (by decide) (by decide)
    have hq : shortScoreZ (fun m ↦ 2 * macroCycleCoeffZ chi2NegSteps m -
        (0 * macroCycleCoeffZ chi0PosSteps m + 1 * macroCycleCoeffZ c2Steps m +
          (-1) * macroCycleCoeffZ c3Steps m)) = 90 := by decide
    exact h.trans (by rw [hq, hsqp]; norm_num)
  have hfd : ‖appDCounterexampleComplex.harmProj appDFlowD‖ ^ 2 ≤ 104 := by
    have h1 : appDFlowD = (1 : ℝ) • macroFlow (fun m ↦ (fdCoeffZ m : ℝ)) := by
      rw [one_smul, appDFlowD_eq_macroFlow]
    rw [h1]
    have h := harmProj_sq_le_of_half_int 1 fdCoeffZ 2 2 0
      (by decide) (by decide) (by decide)
    have hq : shortScoreZ (fun m ↦ 2 * fdCoeffZ m -
        (2 * macroCycleCoeffZ chi0PosSteps m + 2 * macroCycleCoeffZ c2Steps m +
          0 * macroCycleCoeffZ c3Steps m)) = 416 := by decide
    exact h.trans (by rw [hq]; norm_num)
  simp only [appDFlows, cellComplexLossSq_cons, cellComplexLossSq_nil]
  linarith

/-- **Refutation of the literal Appendix D reduction (`main.tex:840-975`)**:
The 3-variable, 3-clause 1-in-3-SAT formula `appDClauses` satisfies all standing hypotheses of
Appendix D (`main.tex:851`) and is unsatisfiable, yet its literal Appendix D cell-selection
instance `(appDGraph, appDFlows, 3, appDEps)` is feasible (`cellComplexLoss < appDEps`, with
`loss² ≤ 6434 < 6583 = ε²`), falsifying the claimed equivalence at `main.tex:865, 972`. -/
theorem appendixD_reduction_counterexample :
    (∀ σ : Fin 3 → Bool, ¬ IsOneInThreeSat3 appDClauses σ) ∧
    (∀ f ∈ appDFlows, boundaryLin1 appDOrientation f = 0) ∧
    CellSelectionFeasible appDOrientation appDFlows 3 appDEps := by
  refine ⟨appDClauses_unsat, appDFlows_gradFree, ?_⟩
  rw [cellSelectionFeasible_iff]
  refine ⟨appDCounterexampleComplex, by simp [appDCounterexampleComplex], ?_⟩
  have heps_pos : 0 < appDEps := by
    unfold appDEps
    rw [appDEpsSq_eq]
    positivity
  rw [cellComplexLoss_lt_iff appDCounterexampleComplex appDFlows heps_pos]
  have heps_sq : appDEps ^ 2 = 6583 := by
    unfold appDEps
    rw [appDEpsSq_eq, Real.sq_sqrt (by norm_num)]
  linarith [appDCounterexample_lossSq_le]

end FlowsAndCounterexample

end Papers.arxiv_2309_01632
