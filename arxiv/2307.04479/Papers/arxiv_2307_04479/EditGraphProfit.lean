module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rabiul Islam Khan, Shadman Shahriar,
   Shaikh Farhan Rafid, "A Linear Time Quantum Algorithm for Pairwise Sequence Alignment",
   arXiv:2307.04479, https://arxiv.org/abs/2307.04479. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2307_04479.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edit-Graph Path Combinatorics, Profit Theory, and Discrepancy Analysis

This module proves all combinatorial and scoring results from Sections 2.1, 2.2, 3.1, 3.3, and 3.4
of Khan, Shahriar, and Rafid (`arXiv:2307.04479`), together with the exact Delannoy path count
`Fintype.card (EditPath m n) = delannoy m n` and the formal discrepancy analysis for Section 3.1.

## Main results

* `editPathEquivScript`: 1-to-1 bijection between `EditPath u.length v.length` and valid
  `Cslib.Algorithms.Lean.EditDistance.EditScript`s transforming `u` into `v` (Section 2.2).
* `card_example_editGrid`, `fig3Path_optimal_unit`: verification of the Section 2.1–2.2 / Figure 3
  worked example (`A T G G T C A G C` vs `A C G G T C`, `70` grid nodes, optimal unit edit
  distance `4`).
* `EditPath.length_le_add`, `EditPath.length_ge_of_eq`, `EditPath.length_ge_of_gt`,
  `EditPath.length_ge_of_lt`, `exists_editPath_of_length`: exact transition-count bounds and
  tightness (Section 3.3, `main.tex:243-250`).
* `pathProfit_add_mul_diag`, `pathProfit_paper_eq`, `two_mul_pathProfit_paper_add_indel_cost`,
  `isGreatest_pathProfit_paper`: exact closed-form profit identities and duality with
  `Costs.indel` / `lcsLength` (Section 3.1, `main.tex:186-220`).
* `not_paper_profit_optimality_unit_editDist`, `not_general_profit_optimality_unit_editDist`:
  counterexamples showing that maximizing `pathProfit 1 1 2` (or general `x, y, z > 0, y < z`)
  does not minimize unit Levenshtein edit distance (`Costs.unit`).
* `pathProfit_add_unit_cost_of_linear`, `pathProfit_max_iff_unit_min`: sharp repair proving
  equivalence with `Costs.unit` under `x < y ∧ z + x = 2 * y` (e.g. `(x, y, z) = (1, 2, 3)`).
* `pathProfit_paper_le_of_eq`, `pathProfit_paper_le_of_gt`, `pathProfit_paper_le_of_lt`,
  `exists_seq_pathProfit_paper_eq_max`, `minBits_le_iff`: Section 3.4 maximum-profit bounds,
  tightness, and register bit-width characterization (`main.tex:251-259`).
* `card_editPath`, `three_pow_le_delannoy_diag`: exact cardinality
  `Fintype.card (EditPath m n) = delannoy m n` and exponential lower bound `3 ^ N ≤ delannoy N N`.
-/

public section

namespace Papers.arxiv_2307_04479

open Cslib.Algorithms.Lean.EditDistance
open scoped List

/-! ### Bijection between `EditPath` and `EditScript` (Section 2.2) -/

private theorem movesToEditScript_spec {α : Type*} :
    ∀ (ms : List GridMove) (u v : List α),
      horzSteps ms = u.length → vertSteps ms = v.length →
      (movesToEditScript ms u v).src = u ∧
      (movesToEditScript ms u v).tgt = v ∧
      editScriptMoves (movesToEditScript ms u v) = ms
  | [], u, v, hu, hv => by
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons _ _ => simp at hv
    | cons _ _ => simp at hu
  | .horz :: ms, u, v, hu, hv => by
    cases u with
    | nil => simp at hu
    | cons a u =>
      simp only [horzSteps_cons, GridMove.dx_horz, List.length_cons] at hu
      simp only [vertSteps_cons, GridMove.dy_horz, zero_add] at hv
      obtain ⟨h1, h2, h3⟩ := movesToEditScript_spec ms u v (by omega) hv
      simp [EditOp.src, EditOp.tgt, h1, h2, h3]
  | .vert :: ms, u, v, hu, hv => by
    cases v with
    | nil => simp at hv
    | cons b v =>
      simp only [horzSteps_cons, GridMove.dx_vert, zero_add] at hu
      simp only [vertSteps_cons, GridMove.dy_vert, List.length_cons] at hv
      obtain ⟨h1, h2, h3⟩ := movesToEditScript_spec ms u v hu (by omega)
      simp [EditOp.src, EditOp.tgt, h1, h2, h3]
  | .diag :: ms, u, v, hu, hv => by
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [horzSteps_cons, GridMove.dx_diag, List.length_cons] at hu
        simp only [vertSteps_cons, GridMove.dy_diag, List.length_cons] at hv
        obtain ⟨h1, h2, h3⟩ := movesToEditScript_spec ms u v (by omega) (by omega)
        simp [EditOp.src, EditOp.tgt, h1, h2, h3]

private theorem movesToEditScript_editScriptMoves {α : Type*} :
    ∀ s : EditScript α, movesToEditScript (editScriptMoves s) s.src s.tgt = s
  | [] => by simp
  | .del a :: s => by
    simp only [editScriptMoves_del, EditScript.src_cons, EditScript.tgt_cons,
      EditOp.src, EditOp.tgt, List.singleton_append, List.nil_append, movesToEditScript_horz,
      movesToEditScript_editScriptMoves s]
  | .ins b :: s => by
    simp only [editScriptMoves_ins, EditScript.src_cons, EditScript.tgt_cons,
      EditOp.src, EditOp.tgt, List.singleton_append, List.nil_append, movesToEditScript_vert,
      movesToEditScript_editScriptMoves s]
  | .sub a b :: s => by
    simp only [editScriptMoves_sub, EditScript.src_cons, EditScript.tgt_cons,
      EditOp.src, EditOp.tgt, List.singleton_append, movesToEditScript_diag,
      movesToEditScript_editScriptMoves s]

/-- Every valid edit path `p : EditPath u.length v.length` converts to an edit script whose source
word is `u`. -/
@[simp] theorem EditPath.toEditScript_src {α : Type*} (u v : List α)
    (p : EditPath u.length v.length) :
    (p.toEditScript u v).src = u := by
  rw [EditPath.toEditScript_eq]
  exact (movesToEditScript_spec p.moves u v p.horz_eq p.vert_eq).1

/-- Every valid edit path `p : EditPath u.length v.length` converts to an edit script whose target
word is `v`. -/
@[simp] theorem EditPath.toEditScript_tgt {α : Type*} (u v : List α)
    (p : EditPath u.length v.length) :
    (p.toEditScript u v).tgt = v := by
  rw [EditPath.toEditScript_eq]
  exact (movesToEditScript_spec p.moves u v p.horz_eq p.vert_eq).2.1

/-- 1-to-1 correspondence between valid edit-graph paths from `(0, 0)` to `(u.length, v.length)`
and edit scripts transforming `u` into `v` (Section 2.2, `main.tex:120`). -/
def editPathEquivScript {α : Type*} (u v : List α) :
    EditPath u.length v.length ≃ { s : EditScript α // s.src = u ∧ s.tgt = v } where
  toFun p := ⟨p.toEditScript u v, p.toEditScript_src u v, p.toEditScript_tgt u v⟩
  invFun s :=
    { moves := editScriptMoves s.1
      horz_eq := by rw [horzSteps_editScriptMoves, s.2.1]
      vert_eq := by rw [vertSteps_editScriptMoves, s.2.2] }
  left_inv p := by
    apply EditPath.ext
    dsimp only
    rw [EditPath.toEditScript_eq]
    exact (movesToEditScript_spec p.moves u v p.horz_eq p.vert_eq).2.2
  right_inv s := by
    apply Subtype.ext
    dsimp only
    rw [EditPath.toEditScript_eq]
    simpa [s.2.1, s.2.2] using movesToEditScript_editScriptMoves s.1

/-- The minimum unit edit cost over all valid edit-graph paths equals `editDist Costs.unit u v`
(Section 2.2, `main.tex:121`). -/
theorem isLeast_editPath_cost {α : Type*} (C : Costs α) (u v : List α) :
    IsLeast { c | ∃ p : EditPath u.length v.length, (p.toEditScript u v).cost C = c }
      (editDist C u v) := by
  have h := isLeast_editDist C u v
  have hset :
      { c | ∃ p : EditPath u.length v.length, (p.toEditScript u v).cost C = c } =
      { c | ∃ s : EditScript α, s.src = u ∧ s.tgt = v ∧ s.cost C = c } := by
    ext c
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.toEditScript u v, p.toEditScript_src u v, p.toEditScript_tgt u v, rfl⟩
    · rintro ⟨s, hsrc, htgt, rfl⟩
      refine ⟨(editPathEquivScript u v).symm ⟨s, hsrc, htgt⟩, ?_⟩
      have hinv := congrArg Subtype.val ((editPathEquivScript u v).apply_symm_apply ⟨s, hsrc, htgt⟩)
      exact congrArg (EditScript.cost C) hinv
  rwa [hset]

/-! ### Worked Example from Sections 2.1–2.2 and Figures 1 & 3 (`main.tex:89-92, 136-175`) -/

/-- The edit graph for `exampleSeq1` (length 9) and `exampleSeq2` (length 6) has `70` nodes
(Section 2.1, `main.tex:92`). -/
theorem card_example_editGrid :
    Fintype.card (EditGridNode exampleSeq1.length exampleSeq2.length) = 70 := by
  rw [card_editGridNode]
  rfl

/-- The marked optimal path in Figure 3 (`main.tex:157-165`): six diagonal transitions
`(0,0) → (6,6)` followed by three horizontal transitions `(6,6) → (9,6)`. -/
def fig3Path : EditPath exampleSeq1.length exampleSeq2.length where
  moves := [.diag, .diag, .diag, .diag, .diag, .diag, .horz, .horz, .horz]
  horz_eq := by simp
  vert_eq := by simp

/-- The Figure 3 path has unit edit cost `4` (one mismatch `T ↔ C` plus three gaps). -/
theorem fig3Path_unit_cost :
    (fig3Path.toEditScript exampleSeq1 exampleSeq2).cost Costs.unit = 4 := by
  simp only [EditPath.toEditScript_eq, fig3Path]
  rw [exampleSeq1_eq_list, exampleSeq2_eq_list]
  simp [EditOp.cost]

/-- The true unit edit distance between `A T G G T C A G C` and `A C G G T C` is `4`. -/
theorem example_editDist_unit :
    editDist Costs.unit exampleSeq1 exampleSeq2 = 4 := by
  decide

/-- The path exhibited in Figure 3 (`main.tex:136-175`) is optimal under unit edit distance. -/
theorem fig3Path_optimal_unit (p : EditPath exampleSeq1.length exampleSeq2.length) :
    (fig3Path.toEditScript exampleSeq1 exampleSeq2).cost Costs.unit ≤
      (p.toEditScript exampleSeq1 exampleSeq2).cost Costs.unit := by
  rw [fig3Path_unit_cost, ← example_editDist_unit]
  have h := editDist_le_cost Costs.unit (p.toEditScript exampleSeq1 exampleSeq2)
  simpa [EditPath.toEditScript_src, EditPath.toEditScript_tgt] using h

/-! ### Number of Transitions (Section 3.3, `main.tex:243-250`) -/

/-- Upper bound: any valid edit path for sequences of lengths `m` and `n` uses at most `m + n`
transitions (Section 3.3, bullet 1, `main.tex:245`). -/
theorem EditPath.length_le_add {m n : ℕ} (p : EditPath m n) :
    p.moves.length ≤ m + n := by
  have h := length_add_diagSteps p.moves
  rw [p.horz_eq, p.vert_eq] at h
  omega

/-- General lower bound: every transition changes each coordinate by at most `1`, so
`max m n ≤ p.moves.length`. -/
theorem EditPath.max_le_length {m n : ℕ} (p : EditPath m n) :
    max m n ≤ p.moves.length := by
  have hhorz : ∀ ms : List GridMove, horzSteps ms ≤ ms.length := fun ms => by
    induction ms with
    | nil => simp
    | cons g ms ih => cases g <;> simp <;> omega
  have hvert : ∀ ms : List GridMove, vertSteps ms ≤ ms.length := fun ms => by
    induction ms with
    | nil => simp
    | cons g ms ih => cases g <;> simp <;> omega
  have h1 := hhorz p.moves
  have h2 := hvert p.moves
  rw [p.horz_eq] at h1
  rw [p.vert_eq] at h2
  exact max_le h1 h2

/-- Lower bound for equal-length sequences (`m = n`): at least `(m + n) / 2` transitions are
required (Section 3.3, bullet 2, `main.tex:246`). -/
theorem EditPath.length_ge_of_eq {m n : ℕ} (h : m = n) (p : EditPath m n) :
    (m + n) / 2 ≤ p.moves.length := by
  have hmax := p.max_le_length
  omega

/-- Lower bound for `m > n`: at least `n + (m - n)` transitions are required
(Section 3.3, bullet 3, `main.tex:247`). -/
theorem EditPath.length_ge_of_gt {m n : ℕ} (h : n < m) (p : EditPath m n) :
    n + (m - n) ≤ p.moves.length := by
  have hmax := p.max_le_length
  omega

/-- Lower bound for `m < n`: at least `m + (n - m)` transitions are required
(Section 3.3, bullet 4, `main.tex:248`). -/
theorem EditPath.length_ge_of_lt {m n : ℕ} (h : m < n) (p : EditPath m n) :
    m + (n - m) ≤ p.moves.length := by
  have hmax := p.max_le_length
  omega

private theorem horzSteps_replicate (k : ℕ) (g : GridMove) :
    horzSteps (List.replicate k g) = k * g.dx := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, horzSteps_cons, ih]
    ring

private theorem vertSteps_replicate (k : ℕ) (g : GridMove) :
    vertSteps (List.replicate k g) = k * g.dy := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, vertSteps_cons, ih]
    ring

/-- Sharpness of Section 3.3: every transition count `t` with `max m n ≤ t ≤ m + n` is realized
by a valid edit path from `(0, 0)` to `(m, n)`. -/
theorem exists_editPath_of_length {m n t : ℕ} (hlo : max m n ≤ t) (hhi : t ≤ m + n) :
    ∃ p : EditPath m n, p.moves.length = t := by
  let d := m + n - t
  have hd_m : d ≤ m := by omega
  have hd_n : d ≤ n := by omega
  let ms : List GridMove :=
    List.replicate d .diag ++ List.replicate (m - d) .horz ++ List.replicate (n - d) .vert
  have hhorz : horzSteps ms = m := by
    simp only [ms, horzSteps_append, horzSteps_replicate, GridMove.dx_diag, GridMove.dx_horz,
      GridMove.dx_vert]
    omega
  have hvert : vertSteps ms = n := by
    simp only [ms, vertSteps_append, vertSteps_replicate, GridMove.dy_diag, GridMove.dy_horz,
      GridMove.dy_vert]
    omega
  refine ⟨⟨ms, hhorz, hvert⟩, ?_⟩
  simp only [ms, List.length_append, List.length_replicate]
  omega

/-! ### Path Profit Identities and Duality with Edit Distance (Section 3.1) -/

private theorem moves_diag_and_profit_identities {α : Type*} [DecidableEq α] (x y z : ℕ) :
    ∀ (ms : List GridMove) (u v : List α),
      horzSteps ms = u.length → vertSteps ms = v.length →
      movesDiagMatches ms u v + movesDiagMismatches ms u v = diagSteps ms ∧
      movesProfit x y z ms u v + x * diagSteps ms =
        x * (u.length + v.length) + z * movesDiagMatches ms u v +
          y * movesDiagMismatches ms u v ∧
      (movesToEditScript ms u v).cost Costs.indel + 2 * movesDiagMatches ms u v =
        u.length + v.length ∧
      (movesToEditScript ms u v).cost Costs.unit + 2 * movesDiagMatches ms u v +
        movesDiagMismatches ms u v = u.length + v.length
  | [], u, v, hu, hv => by
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons _ _ => simp at hv
    | cons _ _ => simp at hu
  | .horz :: ms, u, v, hu, hv => by
    cases u with
    | nil => simp at hu
    | cons a u =>
      simp only [horzSteps_cons, GridMove.dx_horz, List.length_cons] at hu
      simp only [vertSteps_cons, GridMove.dy_horz, zero_add] at hv
      obtain ⟨h1, h2, h3, h4⟩ := moves_diag_and_profit_identities x y z ms u v (by omega) hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h1
      · simp only [movesProfit_horz, diagSteps_cons_horz, movesDiagMatches_horz,
          movesDiagMismatches_horz, List.length_cons]
        linarith
      · simp only [movesToEditScript_horz, EditScript.cost_cons, EditOp.cost, Costs.indel_del,
          movesDiagMatches_horz, List.length_cons]
        omega
      · simp only [movesToEditScript_horz, EditScript.cost_cons, EditOp.cost, Costs.unit_del,
          movesDiagMatches_horz, movesDiagMismatches_horz, List.length_cons]
        omega
  | .vert :: ms, u, v, hu, hv => by
    cases v with
    | nil => simp at hv
    | cons b v =>
      simp only [horzSteps_cons, GridMove.dx_vert, zero_add] at hu
      simp only [vertSteps_cons, GridMove.dy_vert, List.length_cons] at hv
      obtain ⟨h1, h2, h3, h4⟩ := moves_diag_and_profit_identities x y z ms u v hu (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h1
      · simp only [movesProfit_vert, diagSteps_cons_vert, movesDiagMatches_vert,
          movesDiagMismatches_vert, List.length_cons]
        linarith
      · simp only [movesToEditScript_vert, EditScript.cost_cons, EditOp.cost, Costs.indel_ins,
          movesDiagMatches_vert, List.length_cons]
        omega
      · simp only [movesToEditScript_vert, EditScript.cost_cons, EditOp.cost, Costs.unit_ins,
          movesDiagMatches_vert, movesDiagMismatches_vert, List.length_cons]
        omega
  | .diag :: ms, u, v, hu, hv => by
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [horzSteps_cons, GridMove.dx_diag, List.length_cons] at hu
        simp only [vertSteps_cons, GridMove.dy_diag, List.length_cons] at hv
        obtain ⟨h1, h2, h3, h4⟩ :=
          moves_diag_and_profit_identities x y z ms u v (by omega) (by omega)
        by_cases hab : a = b
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [movesDiagMatches_diag, movesDiagMismatches_diag, diagSteps_cons_diag, hab,
              ↓reduceIte]
            omega
          · simp only [movesProfit_diag, diagSteps_cons_diag, movesDiagMatches_diag,
              movesDiagMismatches_diag, List.length_cons, hab, ↓reduceIte]
            linarith
          · simp only [movesToEditScript_diag, EditScript.cost_cons, EditOp.cost, Costs.indel_sub,
              hab, ↓reduceIte, movesDiagMatches_diag, List.length_cons]
            omega
          · simp only [movesToEditScript_diag, EditScript.cost_cons, EditOp.cost, Costs.unit_sub,
              hab, ↓reduceIte, movesDiagMatches_diag, movesDiagMismatches_diag, List.length_cons]
            omega
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [movesDiagMatches_diag, movesDiagMismatches_diag, diagSteps_cons_diag, hab,
              ↓reduceIte]
            omega
          · simp only [movesProfit_diag, diagSteps_cons_diag, movesDiagMatches_diag,
              movesDiagMismatches_diag, List.length_cons, hab, ↓reduceIte]
            linarith
          · simp only [movesToEditScript_diag, EditScript.cost_cons, EditOp.cost, Costs.indel_sub,
              hab, ↓reduceIte, movesDiagMatches_diag, List.length_cons]
            omega
          · simp only [movesToEditScript_diag, EditScript.cost_cons, EditOp.cost, Costs.unit_sub,
              hab, ↓reduceIte, movesDiagMatches_diag, movesDiagMismatches_diag, List.length_cons]
            omega

/-- Every diagonal step is either a match or a mismatch. -/
theorem diagMatches_add_diagMismatches {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) :
    p.diagMatches u v + p.diagMismatches u v = diagSteps p.moves := by
  rw [EditPath.diagMatches_eq, EditPath.diagMismatches_eq]
  exact (moves_diag_and_profit_identities 0 0 0 p.moves u v p.horz_eq p.vert_eq).1

/-- Exact closed-form profit identity for arbitrary scoring parameters `(x, y, z)`
(Section 3.1, `main.tex:215-219`):
`pathProfit x y z u v p + x * (d_= + d_≠) = x * (|u| + |v|) + z * d_= + y * d_≠`. -/
theorem pathProfit_add_mul_diag {α : Type*} [DecidableEq α] (x y z : ℕ) (u v : List α)
    (p : EditPath u.length v.length) :
    pathProfit x y z u v p + x * (p.diagMatches u v + p.diagMismatches u v) =
      x * (u.length + v.length) + z * p.diagMatches u v + y * p.diagMismatches u v := by
  have h := moves_diag_and_profit_identities x y z p.moves u v p.horz_eq p.vert_eq
  rw [pathProfit_eq, EditPath.diagMatches_eq, EditPath.diagMismatches_eq, h.1]
  exact h.2.1

/-- Under the paper's chosen parameters `(x, y, z) = (1, 1, 2)` (`main.tex:220`), the path profit
depends solely on sequence lengths and the number of diagonal matches `d_=`, independent of
diagonal mismatches `d_≠`. -/
theorem pathProfit_paper_eq {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) :
    pathProfit 1 1 2 u v p = u.length + v.length + p.diagMatches u v := by
  have h := pathProfit_add_mul_diag 1 1 2 u v p
  omega

/-- Exact duality between the paper's `(1, 1, 2)` path profit and the insertion–deletion edit
distance (`Costs.indel` from `CslibFrontier.Algorithms.Lean.EditDistance.Basic`). -/
theorem two_mul_pathProfit_paper_add_indel_cost {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) :
    2 * pathProfit 1 1 2 u v p + (p.toEditScript u v).cost Costs.indel =
      3 * (u.length + v.length) := by
  have hindel := (moves_diag_and_profit_identities 1 1 2 p.moves u v p.horz_eq p.vert_eq).2.2.1
  rw [← EditPath.toEditScript_eq, ← EditPath.diagMatches_eq] at hindel
  have hprof := pathProfit_paper_eq u v p
  omega

/-- The maximum `(1, 1, 2)` path profit over all edit-graph paths equals
`|u| + |v| + lcsLength u v`. -/
theorem isGreatest_pathProfit_paper {α : Type*} [DecidableEq α] (u v : List α) :
    IsGreatest { k | ∃ p : EditPath u.length v.length, pathProfit 1 1 2 u v p = k }
      (u.length + v.length + lcsLength u v) := by
  have hleast := isLeast_editPath_cost Costs.indel u v
  have hlcs := editDist_indel_add_two_mul u v
  constructor
  · obtain ⟨p, hp⟩ := hleast.1
    refine ⟨p, ?_⟩
    have hdual := two_mul_pathProfit_paper_add_indel_cost u v p
    omega
  · rintro k ⟨p, rfl⟩
    have hmin : editDist Costs.indel u v ≤ (p.toEditScript u v).cost Costs.indel :=
      hleast.2 ⟨p, rfl⟩
    have hdual := two_mul_pathProfit_paper_add_indel_cost u v p
    omega

/-- Under `(1, 1, 2)`, a path maximizes `pathProfit 1 1 2` if and only if it minimizes the
insertion–deletion edit distance (`Costs.indel`). -/
theorem pathProfit_paper_max_iff_indel_min {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) :
    (∀ q : EditPath u.length v.length, pathProfit 1 1 2 u v q ≤ pathProfit 1 1 2 u v p) ↔
      (p.toEditScript u v).cost Costs.indel = editDist Costs.indel u v := by
  have hleast := isLeast_editPath_cost Costs.indel u v
  constructor
  · intro hmax
    have hge : editDist Costs.indel u v ≤ (p.toEditScript u v).cost Costs.indel :=
      hleast.2 ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hleast.1
    have hle := hmax q
    have hp := two_mul_pathProfit_paper_add_indel_cost u v p
    have hq' := two_mul_pathProfit_paper_add_indel_cost u v q
    omega
  · intro hopt q
    have hqge : editDist Costs.indel u v ≤ (q.toEditScript u v).cost Costs.indel :=
      hleast.2 ⟨q, rfl⟩
    have hp := two_mul_pathProfit_paper_add_indel_cost u v p
    have hq := two_mul_pathProfit_paper_add_indel_cost u v q
    omega

/-! ### Section 3.1 Discrepancy Disproofs and Sharp Repair for Unit Edit Distance -/

/-- **Counterexample to Section 3.1 under `(x, y, z) = (1, 1, 2)` (`main.tex:187, 220`)**:
For the DNA sequences `u = C A A` and `v = G G C`, there exists a path `pMax` achieving the global
maximum `(1, 1, 2)` profit (`7`), yet its unit edit distance (`4`) is strictly worse than the true
optimal unit edit distance (`3`, achieved by a path of strictly smaller profit `6`). -/
theorem not_paper_profit_optimality_unit_editDist :
    ∃ (u v : List Nucleotide) (pMax pOpt : EditPath u.length v.length),
      (∀ q : EditPath u.length v.length, pathProfit 1 1 2 u v q ≤ pathProfit 1 1 2 u v pMax) ∧
      pathProfit 1 1 2 u v pOpt < pathProfit 1 1 2 u v pMax ∧
      (pOpt.toEditScript u v).cost Costs.unit = editDist Costs.unit u v ∧
      editDist Costs.unit u v < (pMax.toEditScript u v).cost Costs.unit := by
  let u : List Nucleotide := [.C, .A, .A]
  let v : List Nucleotide := [.G, .G, .C]
  let pMax : EditPath u.length v.length :=
    { moves := [.vert, .vert, .diag, .horz, .horz]
      horz_eq := by simp [u]
      vert_eq := by simp [v] }
  let pOpt : EditPath u.length v.length :=
    { moves := [.diag, .diag, .diag]
      horz_eq := by simp [u]
      vert_eq := by simp [v] }
  have hpMax : pathProfit 1 1 2 u v pMax = 7 := by simp [pathProfit_eq, pMax, u, v]
  have hpOpt : pathProfit 1 1 2 u v pOpt = 6 := by simp [pathProfit_eq, pOpt, u, v]
  have hcMax : (pMax.toEditScript u v).cost Costs.unit = 4 := by
    simp [EditPath.toEditScript_eq, pMax, u, v, EditOp.cost]
  have hcOpt : (pOpt.toEditScript u v).cost Costs.unit = 3 := by
    simp [EditPath.toEditScript_eq, pOpt, u, v, EditOp.cost]
  have hdist : editDist Costs.unit u v = 3 := by decide
  refine ⟨u, v, pMax, pOpt, ?_, by omega, by omega, by omega⟩
  intro q
  have hmax := (isGreatest_pathProfit_paper u v).2 ⟨q, rfl⟩
  have hlcs : u.length + v.length + lcsLength u v = 7 := by decide
  omega

/-- **Counterexample to Section 3.1 under general `x, y, z > 0, y < z` (`main.tex:210-211`)**:
The parameter triple `(x, y, z) = (3, 1, 2)` satisfies all stated Section 3.1 constraints
(`x, y, z > 0` and `z > y`), yet for the identical sequences `u = [A]` and `v = [A]`, the maximum
profit (`6`) is attained only by indel paths of unit edit cost `2`, while the optimal zero-edit
diagonal path has strictly smaller profit `5`. -/
theorem not_general_profit_optimality_unit_editDist :
    ∃ (x y z : ℕ), 0 < x ∧ 0 < y ∧ 0 < z ∧ y < z ∧
      ∃ (u v : List Nucleotide) (pMax pOpt : EditPath u.length v.length),
        (∀ q : EditPath u.length v.length, pathProfit x y z u v q ≤ pathProfit x y z u v pMax) ∧
        pathProfit x y z u v pOpt < pathProfit x y z u v pMax ∧
        (pOpt.toEditScript u v).cost Costs.unit = editDist Costs.unit u v ∧
        editDist Costs.unit u v < (pMax.toEditScript u v).cost Costs.unit := by
  let u : List Nucleotide := [.A]
  let v : List Nucleotide := [.A]
  let pMax : EditPath u.length v.length :=
    { moves := [.horz, .vert]
      horz_eq := by simp [u]
      vert_eq := by simp [v] }
  let pOpt : EditPath u.length v.length :=
    { moves := [.diag]
      horz_eq := by simp [u]
      vert_eq := by simp [v] }
  have hpMax : pathProfit 3 1 2 u v pMax = 6 := by simp [pathProfit_eq, pMax, u, v]
  have hpOpt : pathProfit 3 1 2 u v pOpt = 5 := by simp [pathProfit_eq, pOpt, u, v]
  have hcMax : (pMax.toEditScript u v).cost Costs.unit = 2 := by
    simp [EditPath.toEditScript_eq, pMax, u, v, EditOp.cost]
  have hcOpt : (pOpt.toEditScript u v).cost Costs.unit = 0 := by
    simp [EditPath.toEditScript_eq, pOpt, u, v, EditOp.cost]
  have hdist : editDist Costs.unit u v = 0 := by decide
  refine ⟨3, 1, 2, by omega, by omega, by omega, by omega, u, v, pMax, pOpt, ?_,
    by omega, by omega, by omega⟩
  intro q
  have hprof := pathProfit_add_mul_diag 3 1 2 u v q
  have hlen : u.length + v.length = 2 := rfl
  omega

/-- **Sharp Repair for Unit Edit Distance (`Costs.unit`)**: Whenever `x < y` and `z + x = 2 * y`
(for example `(x, y, z) = (1, 2, 3)`), path profit is an exact strictly decreasing affine function
of unit edit distance: `(y - x) * cost_unit(p) + pathProfit x y z u v p = y * (|u| + |v|)`. -/
theorem pathProfit_add_unit_cost_of_linear {α : Type*} [DecidableEq α] {x y z : ℕ}
    (hxy : x < y) (hlin : z + x = 2 * y) (u v : List α)
    (p : EditPath u.length v.length) :
    (y - x) * (p.toEditScript u v).cost Costs.unit + pathProfit x y z u v p =
      y * (u.length + v.length) := by
  have h := moves_diag_and_profit_identities x y z p.moves u v p.horz_eq p.vert_eq
  have hprof := pathProfit_add_mul_diag x y z u v p
  have hcost :
      (p.toEditScript u v).cost Costs.unit + 2 * p.diagMatches u v + p.diagMismatches u v =
        u.length + v.length := by
    rw [EditPath.toEditScript_eq, EditPath.diagMatches_eq, EditPath.diagMismatches_eq]
    exact h.2.2.2
  zify [hxy.le] at hprof hcost hlin ⊢
  nlinarith

/-- Under the repaired parameter condition `x < y ∧ z + x = 2 * y`, an edit-graph path maximizes
`pathProfit x y z` if and only if it minimizes unit Levenshtein edit distance (`Costs.unit`). -/
theorem pathProfit_max_iff_unit_min {α : Type*} [DecidableEq α] {x y z : ℕ}
    (hxy : x < y) (hlin : z + x = 2 * y) (u v : List α)
    (p : EditPath u.length v.length) :
    (∀ q : EditPath u.length v.length, pathProfit x y z u v q ≤ pathProfit x y z u v p) ↔
      (p.toEditScript u v).cost Costs.unit = editDist Costs.unit u v := by
  have hleast := isLeast_editPath_cost Costs.unit u v
  have hpos : 0 < y - x := by omega
  constructor
  · intro hmax
    have hge : editDist Costs.unit u v ≤ (p.toEditScript u v).cost Costs.unit := hleast.2 ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hleast.1
    have hle := hmax q
    have hp := pathProfit_add_unit_cost_of_linear hxy hlin u v p
    have hq' := pathProfit_add_unit_cost_of_linear hxy hlin u v q
    nlinarith
  · intro hopt q
    have hqge : editDist Costs.unit u v ≤ (q.toEditScript u v).cost Costs.unit :=
      hleast.2 ⟨q, rfl⟩
    have hp := pathProfit_add_unit_cost_of_linear hxy hlin u v p
    have hq := pathProfit_add_unit_cost_of_linear hxy hlin u v q
    nlinarith

/-! ### Maximum Profit and Qubit Register Widths (Section 3.4, `main.tex:251-259`) -/

/-- General upper bound on `(1, 1, 2)` path profit: at most `|u| + |v| + min |u| |v|`. -/
theorem pathProfit_paper_le_add_min {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) :
    pathProfit 1 1 2 u v p ≤ u.length + v.length + min u.length v.length := by
  have hmax := (isGreatest_pathProfit_paper u v).2 ⟨p, rfl⟩
  have h1 := lcsLength_le_left u v
  have h2 := lcsLength_le_right u v
  have hmin : lcsLength u v ≤ min u.length v.length := le_min h1 h2
  omega

/-- Maximum profit for equal-length sequences (`m = n`): at most `3 * n`
(Section 3.4, bullet 1, `main.tex:254`). -/
theorem pathProfit_paper_le_of_eq {α : Type*} [DecidableEq α] {u v : List α}
    (h : u.length = v.length) (p : EditPath u.length v.length) :
    pathProfit 1 1 2 u v p ≤ 3 * v.length := by
  have hle := pathProfit_paper_le_add_min u v p
  omega

/-- Maximum profit when `m > n`: at most `3 * n + (m - n)`
(Section 3.4, bullet 2, `main.tex:255`). -/
theorem pathProfit_paper_le_of_gt {α : Type*} [DecidableEq α] {u v : List α}
    (h : v.length < u.length) (p : EditPath u.length v.length) :
    pathProfit 1 1 2 u v p ≤ 3 * v.length + (u.length - v.length) := by
  have hle := pathProfit_paper_le_add_min u v p
  omega

/-- Maximum profit when `m < n`: at most `3 * m + (n - m)`
(Section 3.4, bullet 3, `main.tex:256`). -/
theorem pathProfit_paper_le_of_lt {α : Type*} [DecidableEq α] {u v : List α}
    (h : u.length < v.length) (p : EditPath u.length v.length) :
    pathProfit 1 1 2 u v p ≤ 3 * u.length + (v.length - u.length) := by
  have hle := pathProfit_paper_le_add_min u v p
  omega

/-- Tightness of Section 3.4: for every `m, n : ℕ`, there exist DNA sequences `u, v` of lengths
`m` and `n` and a valid edit path achieving the exact maximum profit `m + n + min m n`
(equals `3 * n` if `m = n`, `3 * n + (m - n)` if `m > n`, and `3 * m + (n - m)` if `m < n`). -/
theorem exists_seq_pathProfit_paper_eq_max (m n : ℕ) :
    ∃ (u v : List Nucleotide) (_ : u.length = m) (_ : v.length = n)
      (p : EditPath u.length v.length),
      pathProfit 1 1 2 u v p = m + n + min m n := by
  let u : List Nucleotide := List.replicate m .A
  let v : List Nucleotide := List.replicate n .A
  have hu : u.length = m := List.length_replicate
  have hv : v.length = n := List.length_replicate
  have hlcs_ge : min m n ≤ lcsLength u v := by
    have hsub_u : List.replicate (min m n) Nucleotide.A <+ u :=
      List.replicate_sublist_replicate _ |>.mpr (min_le_left m n)
    have hsub_v : List.replicate (min m n) Nucleotide.A <+ v :=
      List.replicate_sublist_replicate _ |>.mpr (min_le_right m n)
    have hlen := length_le_lcsLength hsub_u hsub_v
    simpa only [List.length_replicate] using hlen
  have hlcs_le : lcsLength u v ≤ min m n := by
    have h1 := lcsLength_le_left u v
    have h2 := lcsLength_le_right u v
    rw [hu] at h1
    rw [hv] at h2
    exact le_min h1 h2
  obtain ⟨p, hp⟩ := (isGreatest_pathProfit_paper u v).1
  refine ⟨u, v, hu, hv, p, ?_⟩
  omega

/-- Minimum number of qubits required to represent every non-negative integer `≤ M` in unsigned
binary (Section 3.4, `main.tex:258-259`). -/
def minBits (M : ℕ) : ℕ := Nat.clog 2 (M + 1)

/-- `minBits M` bits suffice to represent every integer `≤ M` (i.e. `M < 2 ^ minBits M`). -/
theorem lt_two_pow_minBits (M : ℕ) : M < 2 ^ minBits M := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (M + 1)
  change M + 1 ≤ 2 ^ minBits M at h
  omega

/-- `minBits M` is the exact minimum bit width: `k` bits represent `0, …, M` iff `minBits M ≤ k`. -/
theorem minBits_le_iff {M k : ℕ} : minBits M ≤ k ↔ M < 2 ^ k := by
  rw [minBits, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  omega

/-! ### Exact Cardinality of `EditPath m n` (Delannoy Numbers) -/

private theorem editPath_zero_left_unique {n : ℕ} (p : EditPath 0 n) :
    p.moves = List.replicate n .vert := by
  have haux : ∀ (ms : List GridMove), horzSteps ms = 0 →
      ms = List.replicate (vertSteps ms) .vert := fun ms => by
    induction ms with
    | nil => intro _; simp
    | cons g ms ih =>
      intro h0
      cases g with
      | horz => simp at h0
      | diag => simp at h0
      | vert =>
        simp only [horzSteps_cons, GridMove.dx_vert, zero_add] at h0
        simp only [vertSteps_cons, GridMove.dy_vert, List.replicate_succ, add_comm 1]
        exact congrArg (.vert :: ·) (ih h0)
  simpa [p.vert_eq] using haux p.moves p.horz_eq

private theorem editPath_zero_right_unique {m : ℕ} (p : EditPath m 0) :
    p.moves = List.replicate m .horz := by
  have haux : ∀ (ms : List GridMove), vertSteps ms = 0 →
      ms = List.replicate (horzSteps ms) .horz := fun ms => by
    induction ms with
    | nil => intro _; simp
    | cons g ms ih =>
      intro h0
      cases g with
      | vert => simp at h0
      | diag => simp at h0
      | horz =>
        simp only [vertSteps_cons, GridMove.dy_horz, zero_add] at h0
        simp only [horzSteps_cons, GridMove.dx_horz, List.replicate_succ, add_comm 1]
        exact congrArg (.horz :: ·) (ih h0)
  simpa [p.horz_eq] using haux p.moves p.vert_eq

/-- `EditPath 0 n` has a unique path (all vertical moves). -/
def editPathZeroLeftEquiv (n : ℕ) : EditPath 0 n ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { moves := List.replicate n .vert
      horz_eq := by simp [horzSteps_replicate]
      vert_eq := by simp [vertSteps_replicate] }
  left_inv p := by apply EditPath.ext; exact (editPath_zero_left_unique p).symm
  right_inv _ := rfl

/-- `EditPath m 0` has a unique path (all horizontal moves). -/
def editPathZeroRightEquiv (m : ℕ) : EditPath m 0 ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { moves := List.replicate m .horz
      horz_eq := by simp [horzSteps_replicate]
      vert_eq := by simp [vertSteps_replicate] }
  left_inv p := by apply EditPath.ext; exact (editPath_zero_right_unique p).symm
  right_inv _ := rfl

/-- Recursive decomposition of `EditPath (m + 1) (n + 1)` by its first transition
(`horz`, `vert`, or `diag`). -/
def editPathSuccEquiv (m n : ℕ) :
    EditPath (m + 1) (n + 1) ≃
      (EditPath m (n + 1) ⊕ EditPath (m + 1) n) ⊕ EditPath m n where
  toFun p :=
    match h : p.moves with
    | [] => absurd (by simpa [h] using p.horz_eq) (Nat.zero_ne_add_one m)
    | .horz :: ms =>
      Sum.inl (Sum.inl
        { moves := ms
          horz_eq := by
            have := p.horz_eq
            simp only [h, horzSteps_cons, GridMove.dx_horz] at this
            omega
          vert_eq := by simpa [h] using p.vert_eq })
    | .vert :: ms =>
      Sum.inl (Sum.inr
        { moves := ms
          horz_eq := by simpa [h] using p.horz_eq
          vert_eq := by
            have := p.vert_eq
            simp only [h, vertSteps_cons, GridMove.dy_vert] at this
            omega })
    | .diag :: ms =>
      Sum.inr
        { moves := ms
          horz_eq := by
            have := p.horz_eq
            simp only [h, horzSteps_cons, GridMove.dx_diag] at this
            omega
          vert_eq := by
            have := p.vert_eq
            simp only [h, vertSteps_cons, GridMove.dy_diag] at this
            omega }
  invFun
    | Sum.inl (Sum.inl p) =>
      { moves := .horz :: p.moves
        horz_eq := by simp [p.horz_eq]; omega
        vert_eq := by simp [p.vert_eq] }
    | Sum.inl (Sum.inr p) =>
      { moves := .vert :: p.moves
        horz_eq := by simp [p.horz_eq]
        vert_eq := by simp [p.vert_eq]; omega }
    | Sum.inr p =>
      { moves := .diag :: p.moves
        horz_eq := by simp [p.horz_eq]; omega
        vert_eq := by simp [p.vert_eq]; omega }
  left_inv p := by
    rcases p with ⟨ms, hhorz, hvert⟩
    cases ms with
    | nil => simp at hhorz
    | cons g ms =>
      cases g <;> apply EditPath.ext <;> rfl
  right_inv x := by
    rcases x with (p | p) | p <;> simp

private def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

/-- Explicit bijection between `EditPath m n` and `Fin (delannoy m n)`. -/
def editPathEquivFin : (m n : ℕ) → EditPath m n ≃ Fin (delannoy m n)
  | 0, n =>
    (editPathZeroLeftEquiv n).trans
      (unitEquivFinOne.trans (finCongr (delannoy_zero_left n).symm))
  | m + 1, 0 =>
    (editPathZeroRightEquiv (m + 1)).trans
      (unitEquivFinOne.trans (finCongr (delannoy_zero_right (m + 1)).symm))
  | m + 1, n + 1 =>
    (editPathSuccEquiv m n).trans
      (((Equiv.sumCongr
          ((Equiv.sumCongr (editPathEquivFin m (n + 1)) (editPathEquivFin (m + 1) n)).trans
            finSumFinEquiv)
          (editPathEquivFin m n)).trans finSumFinEquiv).trans
        (finCongr (delannoy_succ_succ m n).symm))

/-- `EditPath m n` is finite for all `m, n : ℕ`. -/
instance instFintypeEditPath (m n : ℕ) : Fintype (EditPath m n) :=
  Fintype.ofEquiv (Fin (delannoy m n)) (editPathEquivFin m n).symm

/-- Exact count of valid edit-graph paths: `Fintype.card (EditPath m n) = delannoy m n`. -/
theorem card_editPath (m n : ℕ) : Fintype.card (EditPath m n) = delannoy m n := by
  rw [Fintype.card_congr (editPathEquivFin m n), Fintype.card_fin]

/-- `delannoy m n` is monotone in its first argument. -/
theorem delannoy_le_succ_left : ∀ m n : ℕ, delannoy m n ≤ delannoy (m + 1) n
  | _, 0 => by simp
  | 0, _ + 1 => by simp [delannoy_succ_succ]
  | m + 1, n + 1 => by
    rw [delannoy_succ_succ (m + 1) n]
    omega

/-- `delannoy m n` is monotone in its second argument. -/
theorem delannoy_le_succ_right : ∀ m n : ℕ, delannoy m n ≤ delannoy m (n + 1)
  | 0, _ => by simp
  | _ + 1, 0 => by simp [delannoy_succ_succ]
  | m + 1, n + 1 => by
    rw [delannoy_succ_succ m (n + 1)]
    omega

/-- Exponential lower bound on the number of valid edit-graph paths between two equal-length
sequences of length `N`: `3 ^ N ≤ delannoy N N`. -/
theorem three_pow_le_delannoy_diag : ∀ N : ℕ, 3 ^ N ≤ delannoy N N
  | 0 => by simp
  | N + 1 => by
    have ih := three_pow_le_delannoy_diag N
    have h1 := delannoy_le_succ_right N N
    have h2 := delannoy_le_succ_left N N
    rw [delannoy_succ_succ, pow_succ]
    omega

/-- For `N ≥ 2`, there are at least `13` (hence at least `5`) valid edit-graph paths between two
length-`N` sequences. -/
theorem five_le_delannoy_diag {N : ℕ} (hN : 2 ≤ N) : 5 ≤ delannoy N N := by
  have h3 := three_pow_le_delannoy_diag N
  have hpow : 3 ^ 2 ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
  omega

end Papers.arxiv_2307_04479
