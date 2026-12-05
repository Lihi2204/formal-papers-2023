module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.PM0110Construction
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Completeness of the `ThreeSAT → PM0110` Reduction (Dual-Witness Proof)

This module proves the completeness direction of our polynomial-time reduction
`threeSatToPM0110 : CNF ℕ → PM0110Instance`:
given any satisfying assignment for a well-formed 3-CNF instance, the explicit matching
`pmSatMatching` together with its `ALL_ZERO` variable / switch-calibrated dual potentials
`(pmSatAlpha, pmSatBeta)` satisfies all hypotheses of `PrefInstance.isPopular_of_dual_witness`,
avoids the forbidden edge $(x, y)$, and covers the forced vertex $t$.

## Main definitions

* `Papers.arxiv_2310_12269.pmMkEdge`: direct fixed-offset edge constructor for `pmBuildInst`.
* `Papers.arxiv_2310_12269.pmEdgeTuple`: raw edge tuple `(u, w, rU, rW)` of a `pmBuildInst` edge.

## Main results

* `Papers.arxiv_2310_12269.pmBuildPM0110_mem_of_sat`: every satisfied triple list yields a
  yes-instance of `PM0110`.
* `Papers.arxiv_2310_12269.threeSatToPM0110_mem_of_mem_ThreeSAT`: completeness of
  `threeSatToPM0110`.
-/

open Finset Cslib.Complexity Cslib.Logic.PL

namespace Papers.arxiv_2310_12269

public section

/-! ### Shared fixed-offset edge helpers -/

/-- Direct edge constructor for `pmBuildInst V C triples` at index `idx < 5 + 6 * V + 29 * C`. -/
def pmMkEdge {V C : ℕ} {triples : List ClauseTriple} (hWF : TriplesWF V C triples)
    (idx : ℕ) (hidx : idx < 5 + 6 * V + 29 * C) : (pmBuildInst V C triples).Edge :=
  have hlen : idx < (pmBuildInst V C triples).edges.length := by
    change idx < (pmEdges V C triples).length
    rw [pmEdges_length, hWF.len]; exact hidx
  ⟨⟨idx, hlen⟩, pmBuildInst_wellFormed hWF _ (List.getElem_mem hlen)⟩

theorem pmMkEdge_val {V C : ℕ} {triples : List ClauseTriple} (hWF : TriplesWF V C triples)
    (idx : ℕ) (hidx : idx < 5 + 6 * V + 29 * C) :
    (pmMkEdge hWF idx hidx).1.1 = idx := by
  unfold pmMkEdge; rfl

theorem pmEdge_eq_of_val {V C : ℕ} {triples : List ClauseTriple}
    {e₁ e₂ : (pmBuildInst V C triples).Edge} (h : e₁.1.1 = e₂.1.1) : e₁ = e₂ :=
  Subtype.ext (Fin.ext h)

theorem pmEdge_eq_pmMkEdge {V C : ℕ} {triples : List ClauseTriple} (hWF : TriplesWF V C triples)
    (e : (pmBuildInst V C triples).Edge) (idx : ℕ) (hidx : idx < 5 + 6 * V + 29 * C)
    (h : e.1.1 = idx) : e = pmMkEdge hWF idx hidx :=
  pmEdge_eq_of_val h

/-- Raw tuple `(u, w, rU, rW)` of an edge `e` in `pmBuildInst V C triples`. -/
@[expose] def pmEdgeTuple {V C : ℕ} {triples : List ClauseTriple}
    (e : (pmBuildInst V C triples).Edge) : DiscreteEdge :=
  (pmBuildInst V C triples).edges[e.1]

theorem pmEdge_uEnd_val {V C : ℕ} {triples : List ClauseTriple}
    (e : (pmBuildInst V C triples).Edge) :
    ((pmBuildInst V C triples).toPrefInstance.graph.uEnd e).1 = (pmEdgeTuple e).1 := rfl

theorem pmEdge_wEnd_val {V C : ℕ} {triples : List ClauseTriple}
    (e : (pmBuildInst V C triples).Edge) :
    ((pmBuildInst V C triples).toPrefInstance.graph.wEnd e).1 = (pmEdgeTuple e).2.1 := rfl

theorem pmEdge_valU {V C : ℕ} {triples : List ClauseTriple}
    (e : (pmBuildInst V C triples).Edge) :
    (pmBuildInst V C triples).toPrefInstance.valU e = ((pmEdgeTuple e).2.2.1 : ℝ) := rfl

theorem pmEdge_valW {V C : ℕ} {triples : List ClauseTriple}
    (e : (pmBuildInst V C triples).Edge) :
    (pmBuildInst V C triples).toPrefInstance.valW e = ((pmEdgeTuple e).2.2.2 : ℝ) := rfl

theorem pmEdgeTuple_anchor {V C : ℕ} {triples : List ClauseTriple} (hWF : TriplesWF V C triples)
    (k : ℕ) (hk : k < 5) :
    pmEdgeTuple (pmMkEdge hWF k (by omega)) =
      (pmAnchorEdges V C)[k]'(by simp; omega) :=
  pmEdges_getElem_anchor V C triples k hk

theorem pmEdgeTuple_var {V C : ℕ} {triples : List ClauseTriple} (hWF : TriplesWF V C triples)
    (i k : ℕ) (hi : i < V) (hk : k < 6) :
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + k) (by omega)) =
      (pmVarGadgetEdges V C i)[k]'(by simp; omega) :=
  pmEdges_getElem_var V C triples i k hi hk

theorem pmEdgeTuple_clause {V C : ℕ} {triples : List ClauseTriple} (hWF : TriplesWF V C triples)
    (c k : ℕ) (hc : c < C) (hk : k < 29) :
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by omega)) =
      (pmClauseGadgetEdges V C (triples[c]'(by rw [hWF.len]; exact hc), c))[k]'(by
        simp; omega) :=
  pmEdges_getElem_clause V C triples c k (by rw [hWF.len]; exact hc) hk

/-- Every edge index decomposes into anchor (`< 5`), variable (`5 + 6*i + k`), or clause
(`5 + 6*V + 29*c + k`). -/
theorem pmEdge_decomp {V C : ℕ} {triples : List ClauseTriple} (hWF : TriplesWF V C triples)
    (e : (pmBuildInst V C triples).Edge) :
    (∃ k, ∃ hk : k < 5, e = pmMkEdge hWF k (by clear e; omega)) ∨
    (∃ i, ∃ hi : i < V, ∃ k, ∃ hk : k < 6,
      e = pmMkEdge hWF (5 + 6 * i + k) (by clear e; omega)) ∨
    (∃ c, ∃ hc : c < C, ∃ k, ∃ hk : k < 29,
      e = pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by clear e; omega)) := by
  have hlt : e.1.1 < 5 + 6 * V + 29 * C := by
    have h := e.1.2
    change e.1.1 < (pmEdges V C triples).length at h
    rw [pmEdges_length, hWF.len] at h
    exact h
  by_cases h1 : e.1.1 < 5
  · exact Or.inl ⟨e.1.1, h1, pmEdge_eq_of_val rfl⟩
  · by_cases h2 : e.1.1 < 5 + 6 * V
    · exact Or.inr (Or.inl ⟨(e.1.1 - 5) / 6, by omega, (e.1.1 - 5) % 6, by omega,
        pmEdge_eq_of_val (by rw [pmMkEdge_val]; omega)⟩)
    · exact Or.inr (Or.inr ⟨(e.1.1 - (5 + 6 * V)) / 29, by omega,
        (e.1.1 - (5 + 6 * V)) % 29, by omega,
        pmEdge_eq_of_val (by rw [pmMkEdge_val]; omega)⟩)

/-! ### Explicit satisfying matching, partner maps, and dual potentials -/

/-- Selected edges of clause `c` under winning literal slot `s : Fin 3`. -/
private def pmSatInMClause (s : Fin 3) (k : ℕ) : Bool :=
  match s.1 with
  | 0 => k == 2 || k == 4 || k == 5 || k == 10 || k == 12 || k == 17 || k == 19 || k == 22 ||
      k == 26
  | 1 => k == 1 || k == 6 || k == 3 || k == 9 || k == 11 || k == 12 || k == 18 || k == 21 ||
      k == 23 || k == 26
  | _ => k == 1 || k == 6 || k == 3 || k == 8 || k == 13 || k == 10 || k == 18 || k == 22 ||
      k == 25 || k == 27

/-- Membership indicator of edge index `idx` in the intended popular matching. -/
private def pmSatInM (V : ℕ) (val : ℕ → Bool) (slot : ℕ → Fin 3) (idx : ℕ) : Bool :=
  if idx < 5 then
    idx == 1 || idx == 2 || idx == 4
  else if idx < 5 + 6 * V then
    let i := (idx - 5) / 6
    let k := (idx - 5) % 6
    if val i then k == 1 || k == 4 else k == 2 || k == 5
  else
    let c := (idx - (5 + 6 * V)) / 29
    let k := (idx - (5 + 6 * V)) % 29
    pmSatInMClause (slot c) k

/-- Offset `kU < 29` of the intended partner edge of clause $U$-vertex `rem < 12`. -/
private def pmClausePartnerUK (s : Fin 3) (rem : ℕ) : Option ℕ :=
  match s.1, rem with
  | 0, 0 => some 2 | 0, 1 => some 4 | 0, 2 => some 5 | 0, 4 => some 10 | 0, 5 => some 12
  | 0, 6 => some 17 | 0, 7 => some 19 | 0, 9 => some 22 | 0, 11 => some 26
  | 1, 0 => some 1 | 1, 1 => some 3 | 1, 2 => some 6 | 1, 3 => some 9 | 1, 4 => some 11
  | 1, 5 => some 12 | 1, 7 => some 18 | 1, 8 => some 21 | 1, 9 => some 23 | 1, 11 => some 26
  | 2, 0 => some 1 | 2, 1 => some 3 | 2, 2 => some 6 | 2, 3 => some 8 | 2, 4 => some 10
  | 2, 5 => some 13 | 2, 7 => some 18 | 2, 9 => some 22 | 2, 10 => some 25 | 2, 11 => some 27
  | _, _ => none

/-- Offset `kW < 29` of the intended partner edge of clause $W$-vertex `rem < 12`. -/
private def pmClausePartnerWK (s : Fin 3) (rem : ℕ) : Option ℕ :=
  match s.1, rem with
  | 0, 0 => some 4 | 0, 1 => some 2 | 0, 2 => some 5 | 0, 4 => some 10 | 0, 5 => some 12
  | 0, 6 => some 17 | 0, 7 => some 19 | 0, 8 => some 22 | 0, 10 => some 26
  | 1, 0 => some 6 | 1, 1 => some 3 | 1, 2 => some 1 | 1, 3 => some 11 | 1, 4 => some 9
  | 1, 5 => some 12 | 1, 6 => some 18 | 1, 8 => some 21 | 1, 9 => some 23 | 1, 10 => some 26
  | 2, 0 => some 6 | 2, 1 => some 3 | 2, 2 => some 1 | 2, 3 => some 13 | 2, 4 => some 10
  | 2, 5 => some 8 | 2, 6 => some 18 | 2, 8 => some 22 | 2, 10 => some 25 | 2, 11 => some 27
  | _, _ => none

/-- Intended partner edge index for $u \in U$. -/
private def pmSatPartnerU (V : ℕ) (val : ℕ → Bool) (slot : ℕ → Fin 3) (u : ℕ) : Option ℕ :=
  if u = 0 then none
  else if u = 1 then some 1
  else if u = 2 then some 2
  else if u = 3 then some 4
  else if u < 4 + 2 * V then
    let i := (u - 4) / 2
    if (u - 4) % 2 = 0 then
      some (if val i then 5 + 6 * i + 1 else 5 + 6 * i + 2)
    else
      some (if val i then 5 + 6 * i + 4 else 5 + 6 * i + 5)
  else
    let c := (u - (4 + 2 * V)) / 12
    (pmClausePartnerUK (slot c) ((u - (4 + 2 * V)) % 12)).map (fun k => 5 + 6 * V + 29 * c + k)

/-- Intended partner edge index for $w \in W$. -/
private def pmSatPartnerW (V : ℕ) (val : ℕ → Bool) (slot : ℕ → Fin 3) (w : ℕ) : Option ℕ :=
  if w = 0 then some 1
  else if w = 1 then some 2
  else if w = 2 then some 4
  else if w < 3 + 3 * V then
    let i := (w - 3) / 3
    match (w - 3) % 3 with
    | 0 => some (if val i then 5 + 6 * i + 1 else 5 + 6 * i + 5)
    | 1 => some (if val i then 5 + 6 * i + 4 else 5 + 6 * i + 2)
    | _ => none
  else
    let c := (w - (3 + 3 * V)) / 12
    (pmClausePartnerWK (slot c) ((w - (3 + 3 * V)) % 12)).map (fun k => 5 + 6 * V + 29 * c + k)

/-- Dual potential $\alpha$ on clause $U$-vertices. -/
private def pmSatAlphaClause (s : Fin 3) (rem : ℕ) : ℤ :=
  match s.1, rem with
  | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => -1 | 0, 6 => -1 | 0, 7 => 1
  | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => -1 | 1, 4 => 1 | 1, 5 => -1
  | 1, 8 => -1 | 1, 9 => 1
  | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => -1 | 2, 4 => 1 | 2, 5 => 1
  | 2, 10 => -1 | 2, 11 => 1
  | _, _ => 0

/-- Dual potential $\alpha : U \to \{-1, 0, 1\}$. All variable vertices have potential `0`. -/
private def pmSatAlpha (V : ℕ) (slot : ℕ → Fin 3) (u : ℕ) : ℤ :=
  if u = 2 then -1
  else if u = 3 then 1
  else if u < 4 + 2 * V then 0
  else pmSatAlphaClause (slot ((u - (4 + 2 * V)) / 12)) ((u - (4 + 2 * V)) % 12)

/-- Dual potential $\beta$ on clause $W$-vertices. -/
private def pmSatBetaClause (s : Fin 3) (rem : ℕ) : ℤ :=
  match s.1, rem with
  | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 1 | 0, 6 => 1 | 0, 7 => -1
  | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1 | 1, 4 => 1 | 1, 5 => 1
  | 1, 8 => 1 | 1, 9 => -1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => -1 | 2, 4 => -1 | 2, 5 => 1
  | 2, 10 => 1 | 2, 11 => -1
  | _, _ => 0

/-- Dual potential $\beta : W \to \{-1, 0, 1\}$. All variable vertices have potential `0`. -/
private def pmSatBeta (V : ℕ) (slot : ℕ → Fin 3) (w : ℕ) : ℤ :=
  if w = 1 then 1
  else if w = 2 then -1
  else if w < 3 + 3 * V then 0
  else pmSatBetaClause (slot ((w - (3 + 3 * V)) / 12)) ((w - (3 + 3 * V)) % 12)

/-! ### Decidable table verification for the 25 internal clause edges -/

private def natSign (a b : ℕ) : ℤ :=
  if b < a then 1 else if a < b then -1 else 0

private lemma natSign_eq_prefSign (a b : ℕ) :
    natSign a b = PrefInstance.prefSign (a : ℝ) (b : ℝ) := by
  unfold natSign
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [show ¬(b < a) by omega, h, ↓reduceIte]
    exact (PrefInstance.prefSign_of_lt (Nat.cast_lt.2 h)).symm
  · simp only [lt_irrefl, ↓reduceIte]
    exact (PrefInstance.prefSign_self _).symm
  · simp only [h, ↓reduceIte]
    exact (PrefInstance.prefSign_of_gt (Nat.cast_lt.2 h)).symm

/-- Constant `(remU, remW, rU, rW)` table for internal/link clause edges. -/
private def pmClauseInternalSpec (k : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match k with
  | 1 => some (0, 2, 3, 1) | 2 => some (0, 1, 2, 1) | 3 => some (1, 1, 3, 2)
  | 4 => some (1, 0, 1, 2) | 5 => some (2, 2, 2, 3) | 6 => some (2, 0, 1, 1)
  | 7 => some (3, 2, 1, 2) | 8 => some (3, 5, 3, 1) | 9 => some (3, 4, 2, 1)
  | 10 => some (4, 4, 3, 2) | 11 => some (4, 3, 1, 2) | 12 => some (5, 5, 2, 3)
  | 13 => some (5, 3, 1, 1) | 14 => some (1, 7, 2, 1) | 15 => some (4, 9, 2, 1)
  | 16 => some (10, 5, 1, 2) | 17 => some (6, 6, 2, 1) | 18 => some (7, 6, 3, 3)
  | 19 => some (7, 7, 1, 2) | 21 => some (8, 8, 2, 1) | 22 => some (9, 8, 3, 3)
  | 23 => some (9, 9, 1, 2) | 25 => some (10, 10, 2, 1) | 26 => some (11, 10, 3, 3)
  | 27 => some (11, 11, 1, 2) | _ => none

private def pmClauseScoreU (k : ℕ) : ℕ :=
  match pmClauseInternalSpec k with
  | some (_, _, rU, _) => rU
  | none => 0

private def pmClauseScoreW (k : ℕ) : ℕ :=
  match pmClauseInternalSpec k with
  | some (_, _, _, rW) => rW
  | none => 0

private def pmClauseDualOk (s : Fin 3) (k : ℕ) : Bool :=
  match pmClauseInternalSpec k with
  | none => true
  | some (remU, remW, rU, rW) =>
    let vU : ℤ := match pmClausePartnerUK s remU with
      | none => -1
      | some kU => natSign (pmClauseScoreU kU) rU
    let vW : ℤ := match pmClausePartnerWK s remW with
      | none => -1
      | some kW => natSign (pmClauseScoreW kW) rW
    decide (0 ≤ pmSatAlphaClause s remU + pmSatBetaClause s remW + vU + vW)

private theorem pmClauseDualOk_all :
    ∀ s : Fin 3, ∀ k : Fin 29, pmClauseDualOk s k.1 = true := by decide

private def pmClausePartnerUKOk (s : Fin 3) (rem : ℕ) : Bool :=
  match pmClausePartnerUK s rem with
  | none => pmSatAlphaClause s rem == 0
  | some k => decide (k < 29) && pmSatInMClause s k &&
      match pmClauseInternalSpec k with
      | some (rU, _, _, _) => rU == rem
      | none => false

private theorem pmClausePartnerUKOk_all :
    ∀ s : Fin 3, ∀ rem : Fin 12, pmClausePartnerUKOk s rem.1 = true := by decide

private def pmClausePartnerWKOk (s : Fin 3) (rem : ℕ) : Bool :=
  match pmClausePartnerWK s rem with
  | none => pmSatBetaClause s rem == 0
  | some k => decide (k < 29) && pmSatInMClause s k &&
      match pmClauseInternalSpec k with
      | some (_, rW, _, _) => rW == rem
      | none => false

private theorem pmClausePartnerWKOk_all :
    ∀ s : Fin 3, ∀ rem : Fin 12, pmClausePartnerWKOk s rem.1 = true := by decide

private def pmClauseInMPartnerOk (s : Fin 3) (k : ℕ) : Bool :=
  if pmSatInMClause s k then
    match pmClauseInternalSpec k with
    | some (remU, remW, _, _) =>
        (pmClausePartnerUK s remU == some k) &&
        (pmClausePartnerWK s remW == some k) &&
        (pmSatAlphaClause s remU + pmSatBetaClause s remW == 0)
    | none => false
  else true

private theorem pmClauseInMPartnerOk_all :
    ∀ s : Fin 3, ∀ k : Fin 29, pmClauseInMPartnerOk s k.1 = true := by decide

private theorem pmClausePartnerUK_spec (s : Fin 3) (rem : Fin 12) :
    match pmClausePartnerUK s rem.1 with
    | none => pmSatAlphaClause s rem.1 = 0
    | some k => k < 29 ∧ pmSatInMClause s k = true ∧
        (match pmClauseInternalSpec k with
         | some (rU, _, _, _) => rU = rem.1
         | none => False) := by
  have h := pmClausePartnerUKOk_all s rem
  unfold pmClausePartnerUKOk at h
  cases hp : pmClausePartnerUK s rem.1 with
  | none => rw [hp] at h; simpa using h
  | some k =>
    rw [hp] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    cases hs : pmClauseInternalSpec k with
    | none => rw [hs] at h; simp at h
    | some tup =>
      rcases tup with ⟨rU, rW, a, b⟩
      rw [hs] at h; simpa using h.2

private theorem pmClausePartnerWK_spec (s : Fin 3) (rem : Fin 12) :
    match pmClausePartnerWK s rem.1 with
    | none => pmSatBetaClause s rem.1 = 0
    | some k => k < 29 ∧ pmSatInMClause s k = true ∧
        (match pmClauseInternalSpec k with
         | some (_, rW, _, _) => rW = rem.1
         | none => False) := by
  have h := pmClausePartnerWKOk_all s rem
  unfold pmClausePartnerWKOk at h
  cases hp : pmClausePartnerWK s rem.1 with
  | none => rw [hp] at h; simpa using h
  | some k =>
    rw [hp] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    cases hs : pmClauseInternalSpec k with
    | none => rw [hs] at h; simp at h
    | some tup =>
      rcases tup with ⟨rU, rW, a, b⟩
      rw [hs] at h; simpa using h.2

private theorem pmClauseInM_partner_check (s : Fin 3) (k : Fin 29)
    (hin : pmSatInMClause s k.1 = true) :
    match pmClauseInternalSpec k.1 with
    | some (remU, remW, _, _) =>
        pmClausePartnerUK s remU = some k.1 ∧
        pmClausePartnerWK s remW = some k.1 ∧
        pmSatAlphaClause s remU + pmSatBetaClause s remW = 0
    | none => False := by
  have h := pmClauseInMPartnerOk_all s k
  unfold pmClauseInMPartnerOk at h
  rw [hin] at h
  simp only [↓reduceIte] at h
  cases hs : pmClauseInternalSpec k.1 with
  | none => rw [hs] at h; simp at h
  | some tup =>
    rcases tup with ⟨remU, remW, a, b⟩
    rw [hs] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

private lemma pmSatAlphaClause_lit_on (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 = r) :
    pmSatAlphaClause s (7 + 2 * r) = 1 := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h; subst h; interval_cases sv <;> rfl

private lemma pmSatAlphaClause_lit_off (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 ≠ r) :
    pmSatAlphaClause s (7 + 2 * r) = 0 := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h
  interval_cases sv <;> interval_cases r <;> simp_all [pmSatAlphaClause]

private lemma pmClausePartnerUK_lit_on (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 = r) :
    pmClausePartnerUK s (7 + 2 * r) = some (17 + 4 * r + 2) := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h; subst h; interval_cases sv <;> rfl

private lemma pmClausePartnerUK_lit_off (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 ≠ r) :
    pmClausePartnerUK s (7 + 2 * r) = some (17 + 4 * r + 1) := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h
  interval_cases sv <;> interval_cases r <;> simp_all [pmClausePartnerUK]

private lemma pmSatBetaClause_lit_on (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 = r) :
    pmSatBetaClause s (6 + 2 * r) = 1 := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h; subst h; interval_cases sv <;> rfl

private lemma pmSatBetaClause_lit_off (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 ≠ r) :
    pmSatBetaClause s (6 + 2 * r) = 0 := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h
  interval_cases sv <;> interval_cases r <;> simp_all [pmSatBetaClause]

private lemma pmClausePartnerWK_lit_on (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 = r) :
    pmClausePartnerWK s (6 + 2 * r) = some (17 + 4 * r) := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h; subst h; interval_cases sv <;> rfl

private lemma pmClausePartnerWK_lit_off (s : Fin 3) (r : ℕ) (hr : r < 3) (h : s.1 ≠ r) :
    pmClausePartnerWK s (6 + 2 * r) = some (17 + 4 * r + 1) := by
  rcases s with ⟨sv, hsv⟩; dsimp only at h
  interval_cases sv <;> interval_cases r <;> simp_all [pmClausePartnerWK]

private lemma pmEdgeTuple_clause_uDwD {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (c r : ℕ) (hc : c < C) (hr : r < 3) :
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) (by omega)) =
      (4 + 2 * V + 12 * c + 7 + 2 * r, 3 + 3 * V + 12 * c + 6 + 2 * r, 3, 3) := by
  rw [pmEdgeTuple_clause hWF c (17 + 4 * r + 1) hc (by omega)]
  interval_cases r <;> simp

private lemma pmClauseInternalSpec_eq {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (c k : ℕ) (hc : c < C) (hk : k < 29)
    {remU remW rU rW : ℕ} (hsp : pmClauseInternalSpec k = some (remU, remW, rU, rW)) :
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by omega)) =
      (4 + 2 * V + 12 * c + remU, 3 + 3 * V + 12 * c + remW, rU, rW) ∧
    remU < 12 ∧ remW < 12 := by
  rw [pmEdgeTuple_clause hWF c k hc hk]
  interval_cases k <;>
    simp only [pmClauseInternalSpec, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hsp
  all_goals (rcases hsp with ⟨rfl, rfl, rfl, rfl⟩; simp)

/-! ### Auxiliary lemmas for `pmSatPartnerU`, `pmSatPartnerW`, and `prefSign` -/

private lemma pmSatPartnerU_of_var {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {u : ℕ}
    (hlo : 4 ≤ u) (hhi : u < 4 + 2 * V) :
    pmSatPartnerU V val slot u =
      let i := (u - 4) / 2
      if (u - 4) % 2 = 0 then
        some (if val i then 5 + 6 * i + 1 else 5 + 6 * i + 2)
      else
        some (if val i then 5 + 6 * i + 4 else 5 + 6 * i + 5) := by
  unfold pmSatPartnerU
  simp only [show ¬(u = 0) by omega, show ¬(u = 1) by omega, show ¬(u = 2) by omega,
    show ¬(u = 3) by omega, hhi, ↓reduceIte]

private lemma pmSatPartnerU_of_clause {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {u : ℕ}
    (hge : 4 + 2 * V ≤ u) :
    pmSatPartnerU V val slot u =
      let c := (u - (4 + 2 * V)) / 12
      (pmClausePartnerUK (slot c) ((u - (4 + 2 * V)) % 12)).map
        (fun k => 5 + 6 * V + 29 * c + k) := by
  unfold pmSatPartnerU
  simp only [show ¬(u = 0) by omega, show ¬(u = 1) by omega, show ¬(u = 2) by omega,
    show ¬(u = 3) by omega, show ¬(u < 4 + 2 * V) by omega, ↓reduceIte]

private lemma pmSatPartnerW_of_var {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {w : ℕ}
    (hlo : 3 ≤ w) (hhi : w < 3 + 3 * V) :
    pmSatPartnerW V val slot w =
      let i := (w - 3) / 3
      match (w - 3) % 3 with
      | 0 => some (if val i then 5 + 6 * i + 1 else 5 + 6 * i + 5)
      | 1 => some (if val i then 5 + 6 * i + 4 else 5 + 6 * i + 2)
      | _ => none := by
  unfold pmSatPartnerW
  simp only [show ¬(w = 0) by omega, show ¬(w = 1) by omega, show ¬(w = 2) by omega,
    hhi, ↓reduceIte]

private lemma pmSatPartnerW_of_clause {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {w : ℕ}
    (hge : 3 + 3 * V ≤ w) :
    pmSatPartnerW V val slot w =
      let c := (w - (3 + 3 * V)) / 12
      (pmClausePartnerWK (slot c) ((w - (3 + 3 * V)) % 12)).map
        (fun k => 5 + 6 * V + 29 * c + k) := by
  unfold pmSatPartnerW
  simp only [show ¬(w = 0) by omega, show ¬(w = 1) by omega, show ¬(w = 2) by omega,
    show ¬(w < 3 + 3 * V) by omega, ↓reduceIte]

private lemma pmSatAlpha_of_clause {V : ℕ} {slot : ℕ → Fin 3} {u : ℕ} (hge : 4 + 2 * V ≤ u) :
    pmSatAlpha V slot u =
      pmSatAlphaClause (slot ((u - (4 + 2 * V)) / 12)) ((u - (4 + 2 * V)) % 12) := by
  unfold pmSatAlpha
  simp only [show ¬(u = 2) by omega, show ¬(u = 3) by omega,
    show ¬(u < 4 + 2 * V) by omega, ↓reduceIte]

private lemma pmSatBeta_of_clause {V : ℕ} {slot : ℕ → Fin 3} {w : ℕ} (hge : 3 + 3 * V ≤ w) :
    pmSatBeta V slot w =
      pmSatBetaClause (slot ((w - (3 + 3 * V)) / 12)) ((w - (3 + 3 * V)) % 12) := by
  unfold pmSatBeta
  simp only [show ¬(w = 1) by omega, show ¬(w = 2) by omega,
    show ¬(w < 3 + 3 * V) by omega, ↓reduceIte]

private lemma prefSign_nat_gt {a b : ℕ} (h : b < a) :
    PrefInstance.prefSign (a : ℝ) (b : ℝ) = 1 :=
  PrefInstance.prefSign_of_gt (Nat.cast_lt.2 h)

private lemma prefSign_nat_lt {a b : ℕ} (h : a < b) :
    PrefInstance.prefSign (a : ℝ) (b : ℝ) = -1 :=
  PrefInstance.prefSign_of_lt (Nat.cast_lt.2 h)

private lemma prefSign_nat_ge_neg_one (a b : ℕ) :
    -1 ≤ PrefInstance.prefSign (a : ℝ) (b : ℝ) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [prefSign_nat_lt h]
  · rw [PrefInstance.prefSign_self]; norm_num
  · rw [prefSign_nat_gt h]; norm_num

private lemma pmSatInM_var_eq (V : ℕ) (val : ℕ → Bool) (slot : ℕ → Fin 3)
    {i k : ℕ} (hi : i < V) (hk : k < 6) :
    pmSatInM V val slot (5 + 6 * i + k) =
      if val i then k == 1 || k == 4 else k == 2 || k == 5 := by
  unfold pmSatInM
  simp only [show ¬(5 + 6 * i + k < 5) by omega, show 5 + 6 * i + k < 5 + 6 * V by omega,
    show (5 + 6 * i + k - 5) / 6 = i by omega, show (5 + 6 * i + k - 5) % 6 = k by omega,
    ↓reduceIte]

private lemma pmSatInM_clause_eq (V : ℕ) (val : ℕ → Bool) (slot : ℕ → Fin 3)
    {c k : ℕ} (hk : k < 29) :
    pmSatInM V val slot (5 + 6 * V + 29 * c + k) = pmSatInMClause (slot c) k := by
  unfold pmSatInM
  simp only [show ¬(5 + 6 * V + 29 * c + k < 5) by omega,
    show ¬(5 + 6 * V + 29 * c + k < 5 + 6 * V) by omega,
    show (5 + 6 * V + 29 * c + k - (5 + 6 * V)) / 29 = c by omega,
    show (5 + 6 * V + 29 * c + k - (5 + 6 * V)) % 29 = k by omega, ↓reduceIte]

private lemma pmSatPartnerU_a {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {i : ℕ} (hi : i < V) :
    pmSatPartnerU V val slot (4 + 2 * i) =
      some (if val i then 5 + 6 * i + 1 else 5 + 6 * i + 2) := by
  rw [pmSatPartnerU_of_var (by omega) (by omega)]
  dsimp only
  rw [show (4 + 2 * i - 4) / 2 = i by omega, show (4 + 2 * i - 4) % 2 = 0 by omega]
  simp only [↓reduceIte]

private lemma pmSatPartnerU_ap {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {i : ℕ} (hi : i < V) :
    pmSatPartnerU V val slot (4 + 2 * i + 1) =
      some (if val i then 5 + 6 * i + 4 else 5 + 6 * i + 5) := by
  rw [pmSatPartnerU_of_var (by omega) (by omega)]
  dsimp only
  rw [show (4 + 2 * i + 1 - 4) / 2 = i by omega, show (4 + 2 * i + 1 - 4) % 2 = 1 by omega]
  simp only [show ¬(1 = 0) by omega, ↓reduceIte]

private lemma pmSatPartnerW_b {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {i : ℕ} (hi : i < V) :
    pmSatPartnerW V val slot (3 + 3 * i) =
      some (if val i then 5 + 6 * i + 1 else 5 + 6 * i + 5) := by
  rw [pmSatPartnerW_of_var (by omega) (by omega)]
  dsimp only
  rw [show (3 + 3 * i - 3) / 3 = i by omega, show (3 + 3 * i - 3) % 3 = 0 by omega]
  rfl

private lemma pmSatPartnerW_bp {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {i : ℕ} (hi : i < V) :
    pmSatPartnerW V val slot (3 + 3 * i + 1) =
      some (if val i then 5 + 6 * i + 4 else 5 + 6 * i + 2) := by
  rw [pmSatPartnerW_of_var (by omega) (by omega)]
  dsimp only
  rw [show (3 + 3 * i + 1 - 3) / 3 = i by omega, show (3 + 3 * i + 1 - 3) % 3 = 1 by omega]
  rfl

private lemma pmSatPartnerW_r {V : ℕ} {val : ℕ → Bool} {slot : ℕ → Fin 3} {i : ℕ} (hi : i < V) :
    pmSatPartnerW V val slot (3 + 3 * i + 2) = none := by
  rw [pmSatPartnerW_of_var (by omega) (by omega)]
  dsimp only
  rw [show (3 + 3 * i + 2 - 3) % 3 = 2 by omega]
  rfl

private lemma pmSatInM_partner {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (val : ℕ → Bool) (slot : ℕ → Fin 3)
    (e : (pmBuildInst V C triples).Edge) (he : pmSatInM V val slot e.1.1 = true) :
    pmSatPartnerU V val slot (pmEdgeTuple e).1 = some e.1.1 ∧
    pmSatPartnerW V val slot (pmEdgeTuple e).2.1 = some e.1.1 ∧
    pmSatAlpha V slot (pmEdgeTuple e).1 + pmSatBeta V slot (pmEdgeTuple e).2.1 = 0 := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨i, hi, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk]
    simp only [pmMkEdge_val, pmSatInM, hk, ↓reduceIte] at he ⊢
    interval_cases k <;> simp [pmSatPartnerU, pmSatPartnerW,
      pmSatAlpha, pmSatBeta, show 1 < 4 + 2 * V by omega] at he ⊢
  · rw [pmEdgeTuple_var hWF i k hi hk]
    rw [pmMkEdge_val, pmSatInM_var_eq V val slot hi hk] at he
    rw [pmMkEdge_val]
    have hAa : pmSatAlpha V slot (4 + 2 * i) = 0 := by
      unfold pmSatAlpha
      simp [show ¬(4 + 2 * i = 2) by omega, show ¬(4 + 2 * i = 3) by omega,
        show 4 + 2 * i < 4 + 2 * V by omega]
    have hAap : pmSatAlpha V slot (4 + 2 * i + 1) = 0 := by
      unfold pmSatAlpha
      simp [show ¬(4 + 2 * i + 1 = 2) by omega, show ¬(4 + 2 * i + 1 = 3) by omega,
        show 4 + 2 * i + 1 < 4 + 2 * V by omega]
    have hBb : pmSatBeta V slot (3 + 3 * i) = 0 := by
      unfold pmSatBeta
      simp [show ¬(3 + 3 * i = 1) by omega, show ¬(3 + 3 * i = 2) by omega,
        show 3 + 3 * i < 3 + 3 * V by omega]
    have hBbp : pmSatBeta V slot (3 + 3 * i + 1) = 0 := by
      unfold pmSatBeta
      simp [show ¬(3 + 3 * i + 1 = 2) by omega, show 3 + 3 * i + 1 < 3 + 3 * V by omega]
    cases hvi : val i <;> simp only [hvi, Bool.false_eq_true, ↓reduceIte] at he
    all_goals
      interval_cases k
      all_goals simp at he
      all_goals
        dsimp [-Nat.cast_ofNat, -Nat.add_zero]
    · exact ⟨by rw [pmSatPartnerU_a hi, hvi]; rfl,
        by rw [pmSatPartnerW_bp hi, hvi]; rfl, by rw [hAa, hBbp]; rfl⟩
    · exact ⟨by rw [pmSatPartnerU_ap hi, hvi]; rfl,
        by rw [pmSatPartnerW_b hi, hvi]; rfl, by rw [hAap, hBb]; rfl⟩
    · exact ⟨by rw [pmSatPartnerU_a hi, hvi]; rfl,
        by rw [pmSatPartnerW_b hi, hvi]; rfl, by rw [hAa, hBb]; rfl⟩
    · exact ⟨by rw [pmSatPartnerU_ap hi, hvi]; rfl,
        by rw [pmSatPartnerW_bp hi, hvi]; rfl, by rw [hAap, hBbp]; rfl⟩
  · rw [pmMkEdge_val, pmSatInM_clause_eq V val slot hk] at he
    rw [pmMkEdge_val]
    have hchk := pmClauseInM_partner_check (slot c) ⟨k, hk⟩ he
    cases hsp : pmClauseInternalSpec k with
    | none => rw [hsp] at hchk; exact False.elim hchk
    | some tup =>
      rcases tup with ⟨remU, remW, rU, rW⟩
      rw [hsp] at hchk
      rcases hchk with ⟨hpU, hpW, hAB⟩
      have ⟨hT, hU, hW⟩ := pmClauseInternalSpec_eq hWF c k hc hk hsp
      rw [hT]
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [pmSatPartnerU_of_clause (by omega)]
        dsimp only
        rw [show (4 + 2 * V + 12 * c + remU - (4 + 2 * V)) / 12 = c by omega,
          show (4 + 2 * V + 12 * c + remU - (4 + 2 * V)) % 12 = remU by omega, hpU]
        rfl
      · rw [pmSatPartnerW_of_clause (by omega)]
        dsimp only
        rw [show (3 + 3 * V + 12 * c + remW - (3 + 3 * V)) / 12 = c by omega,
          show (3 + 3 * V + 12 * c + remW - (3 + 3 * V)) % 12 = remW by omega, hpW]
        rfl
      · rw [pmSatAlpha_of_clause (by omega), pmSatBeta_of_clause (by omega),
          show (4 + 2 * V + 12 * c + remU - (4 + 2 * V)) / 12 = c by omega,
          show (4 + 2 * V + 12 * c + remU - (4 + 2 * V)) % 12 = remU by omega,
          show (3 + 3 * V + 12 * c + remW - (3 + 3 * V)) / 12 = c by omega,
          show (3 + 3 * V + 12 * c + remW - (3 + 3 * V)) % 12 = remW by omega]
        exact hAB

private lemma pmSatPartnerU_spec {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (val : ℕ → Bool) (slot : ℕ → Fin 3)
    (u : ℕ) (hu : u < 4 + 2 * V + 12 * C) :
    match pmSatPartnerU V val slot u with
    | none => pmSatAlpha V slot u = 0
    | some idx => ∃ hidx : idx < 5 + 6 * V + 29 * C,
        pmSatInM V val slot idx = true ∧ (pmEdgeTuple (pmMkEdge hWF idx hidx)).1 = u := by
  by_cases hu0 : u = 0
  · subst hu0; simp [pmSatPartnerU, pmSatAlpha]
  · by_cases hu1 : u = 1
    · subst hu1
      simp only [pmSatPartnerU, show ¬(1 = 0) by omega, ↓reduceIte]
      refine ⟨by omega, by simp [pmSatInM], ?_⟩
      rw [pmEdgeTuple_anchor hWF 1 (by omega)]; rfl
    · by_cases hu2 : u = 2
      · subst hu2
        simp only [pmSatPartnerU, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
        refine ⟨by omega, by simp [pmSatInM], ?_⟩
        rw [pmEdgeTuple_anchor hWF 2 (by omega)]; rfl
      · by_cases hu3 : u = 3
        · subst hu3
          simp only [pmSatPartnerU, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega,
            show ¬(3 = 2) by omega, ↓reduceIte]
          refine ⟨by omega, by simp [pmSatInM], ?_⟩
          rw [pmEdgeTuple_anchor hWF 4 (by omega)]; rfl
        · by_cases huV : u < 4 + 2 * V
          · rw [pmSatPartnerU_of_var (by omega) huV]
            let i := (u - 4) / 2
            have hi : i < V := by omega
            by_cases hpar : (u - 4) % 2 = 0
            · simp only [hpar, ↓reduceIte]
              cases hvi : val i <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · refine ⟨by omega, ?_, ?_⟩
                · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
                · rw [pmEdgeTuple_var hWF i 2 hi (by omega)]; simp; omega
              · refine ⟨by omega, ?_, ?_⟩
                · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
                · rw [pmEdgeTuple_var hWF i 1 hi (by omega)]; simp; omega
            · simp only [hpar, ↓reduceIte]
              cases hvi : val i <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · refine ⟨by omega, ?_, ?_⟩
                · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
                · rw [pmEdgeTuple_var hWF i 5 hi (by omega)]; simp; omega
              · refine ⟨by omega, ?_, ?_⟩
                · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
                · rw [pmEdgeTuple_var hWF i 4 hi (by omega)]; simp; omega
          · rw [pmSatPartnerU_of_clause (by omega)]
            dsimp only
            generalize hc_eq : (u - (4 + 2 * V)) / 12 = c
            generalize hrem_eq : (u - (4 + 2 * V)) % 12 = rem
            have hc : c < C := by omega
            have hrem : rem < 12 := by omega
            have hsp := pmClausePartnerUK_spec (slot c) ⟨rem, hrem⟩
            cases hp : pmClausePartnerUK (slot c) rem with
            | none =>
              rw [hp] at hsp
              simp only [Option.map_none]
              rw [pmSatAlpha_of_clause (by omega), hc_eq, hrem_eq]
              exact hsp
            | some k =>
              rw [hp] at hsp
              rcases hsp with ⟨hk, hin, hspec⟩
              simp only [Option.map_some]
              refine ⟨by omega, ?_, ?_⟩
              · rw [pmSatInM_clause_eq V val slot hk]; exact hin
              · cases hci : pmClauseInternalSpec k with
                | none => rw [hci] at hspec; exact False.elim hspec
                | some tup =>
                  rcases tup with ⟨rU, rW, _, _⟩
                  rw [hci] at hspec
                  dsimp only at hspec
                  have ⟨hT, _, _⟩ := pmClauseInternalSpec_eq hWF c k hc hk hci
                  rw [hT]; dsimp only; omega

private lemma pmSatPartnerW_spec {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (val : ℕ → Bool) (slot : ℕ → Fin 3)
    (w : ℕ) (hw : w < 3 + 3 * V + 12 * C) :
    match pmSatPartnerW V val slot w with
    | none => pmSatBeta V slot w = 0
    | some idx => ∃ hidx : idx < 5 + 6 * V + 29 * C,
        pmSatInM V val slot idx = true ∧ (pmEdgeTuple (pmMkEdge hWF idx hidx)).2.1 = w := by
  by_cases hw0 : w = 0
  · subst hw0
    simp only [pmSatPartnerW, ↓reduceIte]
    refine ⟨by omega, by simp [pmSatInM], ?_⟩
    rw [pmEdgeTuple_anchor hWF 1 (by omega)]; rfl
  · by_cases hw1 : w = 1
    · subst hw1
      simp only [pmSatPartnerW, show ¬(1 = 0) by omega, ↓reduceIte]
      refine ⟨by omega, by simp [pmSatInM], ?_⟩
      rw [pmEdgeTuple_anchor hWF 2 (by omega)]; rfl
    · by_cases hw2 : w = 2
      · subst hw2
        simp only [pmSatPartnerW, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
        refine ⟨by omega, by simp [pmSatInM], ?_⟩
        rw [pmEdgeTuple_anchor hWF 4 (by omega)]; rfl
      · by_cases hwV : w < 3 + 3 * V
        · rw [pmSatPartnerW_of_var (by omega) hwV]
          let i := (w - 3) / 3
          have hi : i < V := by omega
          have hrem : (w - 3) % 3 < 3 := by omega
          generalize hr : (w - 3) % 3 = rem at hrem ⊢
          interval_cases rem
          · dsimp only
            cases hvi : val i <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · refine ⟨by omega, ?_, ?_⟩
              · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
              · rw [pmEdgeTuple_var hWF i 5 hi (by omega)]; simp; omega
            · refine ⟨by omega, ?_, ?_⟩
              · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
              · rw [pmEdgeTuple_var hWF i 1 hi (by omega)]; simp; omega
          · dsimp only
            cases hvi : val i <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · refine ⟨by omega, ?_, ?_⟩
              · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
              · rw [pmEdgeTuple_var hWF i 2 hi (by omega)]; simp; omega
            · refine ⟨by omega, ?_, ?_⟩
              · rw [pmSatInM_var_eq V val slot hi (by omega), hvi]; rfl
              · rw [pmEdgeTuple_var hWF i 4 hi (by omega)]; simp; omega
          · dsimp only
            unfold pmSatBeta
            simp only [show ¬(w = 1) by omega, show ¬(w = 2) by omega, hwV, ↓reduceIte]
        · rw [pmSatPartnerW_of_clause (by omega)]
          dsimp only
          generalize hc_eq : (w - (3 + 3 * V)) / 12 = c
          generalize hrem_eq : (w - (3 + 3 * V)) % 12 = rem
          have hc : c < C := by omega
          have hrem : rem < 12 := by omega
          have hsp := pmClausePartnerWK_spec (slot c) ⟨rem, hrem⟩
          cases hp : pmClausePartnerWK (slot c) rem with
          | none =>
            rw [hp] at hsp
            simp only [Option.map_none]
            rw [pmSatBeta_of_clause (by omega), hc_eq, hrem_eq]
            exact hsp
          | some k =>
            rw [hp] at hsp
            rcases hsp with ⟨hk, hin, hspec⟩
            simp only [Option.map_some]
            refine ⟨by omega, ?_, ?_⟩
            · rw [pmSatInM_clause_eq V val slot hk]; exact hin
            · cases hci : pmClauseInternalSpec k with
              | none => rw [hci] at hspec; exact False.elim hspec
              | some tup =>
                rcases tup with ⟨rU, rW, _, _⟩
                rw [hci] at hspec
                dsimp only at hspec
                have ⟨hT, _, _⟩ := pmClauseInternalSpec_eq hWF c k hc hk hci
                rw [hT]; dsimp only; omega

/-! ### Completeness theorem (`SAT → PM0110`) -/

/-- If `triples` is satisfied by assignment `val : ℕ → Bool` via winning literal slots
`slot : ℕ → Fin 3`, then `pmBuildPM0110 V C triples ∈ PM0110`. -/
theorem pmBuildPM0110_mem_of_sat {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (val : ℕ → Bool) (slot : ℕ → Fin 3)
    (hSat : ∀ c (hc : c < triples.length),
      match (slot c).1 with
      | 0 => val (triples[c]).1.1 = (triples[c]).1.2
      | 1 => val (triples[c]).2.1.1 = (triples[c]).2.1.2
      | _ => val (triples[c]).2.2.1 = (triples[c]).2.2.2) :
    pmBuildPM0110 V C triples ∈ PM0110 := by
  classical
  let PI := (pmBuildInst V C triples).toPrefInstance
  let M : Finset (pmBuildInst V C triples).Edge :=
    Finset.univ.filter fun e => pmSatInM V val slot e.1.1 = true
  have hM : PI.graph.IsMatching M := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      have h1 := (pmSatInM_partner hWF val slot e₁ (Finset.mem_filter.1 h₁).2).1
      have h2 := (pmSatInM_partner hWF val slot e₂ (Finset.mem_filter.1 h₂).2).1
      have hu' : (pmEdgeTuple e₁).1 = (pmEdgeTuple e₂).1 := congrArg Fin.val hu
      rw [hu'] at h1
      exact pmEdge_eq_of_val (Option.some.inj (h1.symm.trans h2))
    · intro e₁ h₁ e₂ h₂ hw
      have h1 := (pmSatInM_partner hWF val slot e₁ (Finset.mem_filter.1 h₁).2).2.1
      have h2 := (pmSatInM_partner hWF val slot e₂ (Finset.mem_filter.1 h₂).2).2.1
      have hw' : (pmEdgeTuple e₁).2.1 = (pmEdgeTuple e₂).2.1 := congrArg Fin.val hw
      rw [hw'] at h1
      exact pmEdge_eq_of_val (Option.some.inj (h1.symm.trans h2))
  let α : Fin (pmBuildInst V C triples).nU → ℤ := fun u => pmSatAlpha V slot u.1
  let β : Fin (pmBuildInst V C triples).nW → ℤ := fun w => pmSatBeta V slot w.1
  have hVoteU_some : ∀ (e : (pmBuildInst V C triples).Edge) (idx : ℕ)
      (hidx : idx < 5 + 6 * V + 29 * C),
      pmSatPartnerU V val slot (pmEdgeTuple e).1 = some idx →
      PI.voteEdgeU M e =
        PrefInstance.prefSign ((pmEdgeTuple (pmMkEdge hWF idx hidx)).2.2.1 : ℝ)
          ((pmEdgeTuple e).2.2.1 : ℝ) := by
    intro e idx hidx hp
    have hsp := pmSatPartnerU_spec hWF val slot (pmEdgeTuple e).1 e.2.1
    rw [hp] at hsp
    obtain ⟨_, hin, huEq⟩ := hsp
    have hmem : pmMkEdge hWF idx hidx ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, hin⟩
    have hpart : PI.graph.partnerU M (PI.graph.uEnd e) = some (pmMkEdge hWF idx hidx) :=
      (PI.graph.partnerU_eq_some_iff hM).2 ⟨hmem, Fin.ext huEq⟩
    rw [PI.voteEdgeU_eq_prefSign, hpart, PrefInstance.valOptU_some, pmEdge_valU, pmEdge_valU]
  have hVoteU_none : ∀ (e : (pmBuildInst V C triples).Edge),
      pmSatPartnerU V val slot (pmEdgeTuple e).1 = none →
      PI.voteEdgeU M e = -1 := by
    intro e hp
    have hunm : ¬PI.graph.MatchedU M (PI.graph.uEnd e) := by
      rw [BipartiteGraph.matchedU_iff]
      rintro ⟨a, haM, hau⟩
      have hpa := (pmSatInM_partner hWF val slot a (Finset.mem_filter.1 haM).2).1
      have hau' : (pmEdgeTuple a).1 = (pmEdgeTuple e).1 := congrArg Fin.val hau
      rw [hau', hp] at hpa; cases hpa
    have hpart : PI.graph.partnerU M (PI.graph.uEnd e) = none :=
      (PI.graph.partnerU_eq_none_iff).2 hunm
    rw [PI.voteEdgeU_eq_prefSign, hpart, PrefInstance.valOptU_none,
      PrefInstance.prefSign_of_lt
        ((pmBuildInst V C triples).strictAcceptable_toPrefInstance.u_lt e)]
  have hVoteW_some : ∀ (e : (pmBuildInst V C triples).Edge) (idx : ℕ)
      (hidx : idx < 5 + 6 * V + 29 * C),
      pmSatPartnerW V val slot (pmEdgeTuple e).2.1 = some idx →
      PI.voteEdgeW M e =
        PrefInstance.prefSign ((pmEdgeTuple (pmMkEdge hWF idx hidx)).2.2.2 : ℝ)
          ((pmEdgeTuple e).2.2.2 : ℝ) := by
    intro e idx hidx hp
    have hsp := pmSatPartnerW_spec hWF val slot (pmEdgeTuple e).2.1 e.2.2
    rw [hp] at hsp
    obtain ⟨_, hin, hwEq⟩ := hsp
    have hmem : pmMkEdge hWF idx hidx ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, hin⟩
    have hpart : PI.graph.partnerW M (PI.graph.wEnd e) = some (pmMkEdge hWF idx hidx) :=
      (PI.graph.partnerW_eq_some_iff hM).2 ⟨hmem, Fin.ext hwEq⟩
    rw [PI.voteEdgeW_eq_prefSign, hpart, PrefInstance.valOptW_some, pmEdge_valW, pmEdge_valW]
  have hVoteW_none : ∀ (e : (pmBuildInst V C triples).Edge),
      pmSatPartnerW V val slot (pmEdgeTuple e).2.1 = none →
      PI.voteEdgeW M e = -1 := by
    intro e hp
    have hunm : ¬PI.graph.MatchedW M (PI.graph.wEnd e) := by
      rw [BipartiteGraph.matchedW_iff]
      rintro ⟨a, haM, haw⟩
      have hpa := (pmSatInM_partner hWF val slot a (Finset.mem_filter.1 haM).2).2.1
      have haw' : (pmEdgeTuple a).2.1 = (pmEdgeTuple e).2.1 := congrArg Fin.val haw
      rw [haw', hp] at hpa; cases hpa
    have hpart : PI.graph.partnerW M (PI.graph.wEnd e) = none :=
      (PI.graph.partnerW_eq_none_iff).2 hunm
    rw [PI.voteEdgeW_eq_prefSign, hpart, PrefInstance.valOptW_none,
      PrefInstance.prefSign_of_lt
        ((pmBuildInst V C triples).strictAcceptable_toPrefInstance.w_lt e)]
  have hPop : PI.IsPopular M := by
    refine PrefInstance.isPopular_of_dual_witness
      (pmBuildInst V C triples).strictAcceptable_toPrefInstance hM α β ?_ ?_ ?_ ?_ ?_ ?_
    · intro u
      change -1 ≤ pmSatAlpha V slot u.1
      unfold pmSatAlpha
      split_ifs
      · omega
      · omega
      · omega
      · unfold pmSatAlphaClause; split <;> omega
    · intro w
      change -1 ≤ pmSatBeta V slot w.1
      unfold pmSatBeta
      split_ifs
      · omega
      · omega
      · omega
      · unfold pmSatBetaClause; split <;> omega
    · intro u hunm
      change pmSatAlpha V slot u.1 = 0
      have hsp := pmSatPartnerU_spec hWF val slot u.1 u.2
      cases hp : pmSatPartnerU V val slot u.1 with
      | none => simpa [hp] using hsp
      | some idx =>
        rw [hp] at hsp
        obtain ⟨hidx, hin, huEq⟩ := hsp
        exact False.elim (hunm (BipartiteGraph.matchedU_iff.2
          ⟨pmMkEdge hWF idx hidx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hin⟩, Fin.ext huEq⟩))
    · intro w hunm
      change pmSatBeta V slot w.1 = 0
      have hsp := pmSatPartnerW_spec hWF val slot w.1 w.2
      cases hp : pmSatPartnerW V val slot w.1 with
      | none => simpa [hp] using hsp
      | some idx =>
        rw [hp] at hsp
        obtain ⟨hidx, hin, hwEq⟩ := hsp
        exact False.elim (hunm (BipartiteGraph.matchedW_iff.2
          ⟨pmMkEdge hWF idx hidx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hin⟩, Fin.ext hwEq⟩))
    · intro e heM
      exact (pmSatInM_partner hWF val slot e (Finset.mem_filter.1 heM).2).2.2
    · intro e
      by_cases heM : pmSatInM V val slot e.1.1 = true
      · have hM' : e ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, heM⟩
        have hzero := (pmSatInM_partner hWF val slot e heM).2.2
        have hvu : PI.voteEdgeU M e = 0 := by
          rw [PI.voteEdgeU_eq_prefSign, (PI.graph.partnerU_eq_some_iff hM).2 ⟨hM', rfl⟩,
            PrefInstance.valOptU_some, PrefInstance.prefSign_self]
        have hvw : PI.voteEdgeW M e = 0 := by
          rw [PI.voteEdgeW_eq_prefSign, (PI.graph.partnerW_eq_some_iff hM).2 ⟨hM', rfl⟩,
            PrefInstance.valOptW_some, PrefInstance.prefSign_self]
        change 0 ≤ pmSatAlpha V slot (pmEdgeTuple e).1 + pmSatBeta V slot (pmEdgeTuple e).2.1 +
          PI.voteEdgeU M e + PI.voteEdgeW M e
        rw [hzero, hvu, hvw]; norm_num
      · rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨i, hi, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
        · -- Anchor edges not in M: `k = 0` (`(x, y)`) and `k = 3` (`(u_t, w_t)`).
          have hT := pmEdgeTuple_anchor hWF k hk
          simp only [pmMkEdge_val, pmSatInM, hk, ↓reduceIte] at heM
          interval_cases k
          · have hvU := hVoteU_none (pmMkEdge hWF 0 (by omega))
              (by rw [hT]; simp [pmSatPartnerU])
            have hvW := hVoteW_some (pmMkEdge hWF 0 (by omega)) 1 (by omega)
              (by rw [hT]; simp [pmSatPartnerW])
            rw [pmEdgeTuple_anchor hWF 1 (by omega), hT] at hvW
            dsimp [-Nat.cast_ofNat, -Nat.add_zero] at hvW
            rw [prefSign_nat_gt (by omega)] at hvW
            change 0 ≤ pmSatAlpha V slot (pmEdgeTuple (pmMkEdge hWF 0 (by omega))).1 +
              pmSatBeta V slot (pmEdgeTuple (pmMkEdge hWF 0 (by omega))).2.1 +
              PI.voteEdgeU M _ + PI.voteEdgeW M _
            rw [hT, hvU, hvW]; simp [pmSatAlpha, pmSatBeta]
          · simp at heM
          · simp at heM
          · have hvU := hVoteU_some (pmMkEdge hWF 3 (by omega)) 4 (by omega)
              (by rw [hT]; simp [pmSatPartnerU])
            have hvW := hVoteW_some (pmMkEdge hWF 3 (by omega)) 2 (by omega)
              (by rw [hT]; simp [pmSatPartnerW])
            rw [pmEdgeTuple_anchor hWF 4 (by omega), hT] at hvU
            rw [pmEdgeTuple_anchor hWF 2 (by omega), hT] at hvW
            dsimp [-Nat.cast_ofNat, -Nat.add_zero] at hvU hvW
            rw [prefSign_nat_lt (by omega)] at hvU
            rw [prefSign_nat_lt (by omega)] at hvW
            change 0 ≤ pmSatAlpha V slot (pmEdgeTuple (pmMkEdge hWF 3 (by omega))).1 +
              pmSatBeta V slot (pmEdgeTuple (pmMkEdge hWF 3 (by omega))).2.1 +
              PI.voteEdgeU M _ + PI.voteEdgeW M _
            rw [hT, hvU, hvW]; simp [pmSatAlpha, pmSatBeta]
          · simp at heM
        · -- Variable edges `5 + 6*i + k` not in M: α = 0, β = 0 on all variable & z endpoints.
          have hT := pmEdgeTuple_var hWF i k hi hk
          change 0 ≤ pmSatAlpha V slot (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + k) (by omega))).1 +
            pmSatBeta V slot (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + k) (by omega))).2.1 +
            PI.voteEdgeU M _ + PI.voteEdgeW M _
          have hA0 : pmSatAlpha V slot (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + k) (by omega))).1 =
              0 := by
            rw [hT]; interval_cases k <;> (simp [pmSatAlpha]; split_ifs <;> omega)
          have hB0 : pmSatBeta V slot (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + k) (by omega))).2.1 =
              0 := by
            rw [hT]; interval_cases k <;> (simp [pmSatBeta]; split_ifs <;> omega)
          rw [hA0, hB0, zero_add]
          rw [pmMkEdge_val, pmSatInM_var_eq V val slot hi hk] at heM
          interval_cases k
          · have hvU := hVoteU_some (pmMkEdge hWF (5 + 6 * i + 0) (by omega)) 1 (by omega)
              (by rw [hT]; simp [pmSatPartnerU])
            rw [pmEdgeTuple_anchor hWF 1 (by omega), hT] at hvU
            dsimp [-Nat.cast_ofNat, -Nat.add_zero] at hvU
            rw [prefSign_nat_gt (by omega)] at hvU
            have hlb : -1 ≤ PI.voteEdgeW M (pmMkEdge hWF (5 + 6 * i + 0) (by omega)) := by
              cases hvi : val i
              · rw [hVoteW_some _ (5 + 6 * i + 5) (by omega) (by
                  rw [hT]; dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                  rw [pmSatPartnerW_b hi, hvi]; rfl)]
                exact prefSign_nat_ge_neg_one _ _
              · rw [hVoteW_some _ (5 + 6 * i + 1) (by omega) (by
                  rw [hT]; dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                  rw [pmSatPartnerW_b hi, hvi]; rfl)]
                exact prefSign_nat_ge_neg_one _ _
            linarith
          · have hvi : val i = false := by cases h : val i <;> simp_all
            have hvU := hVoteU_some (pmMkEdge hWF (5 + 6 * i + 1) (by omega))
              (5 + 6 * i + 2) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerU_a hi, hvi]; rfl)
            have hvW := hVoteW_some (pmMkEdge hWF (5 + 6 * i + 1) (by omega))
              (5 + 6 * i + 5) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerW_b hi, hvi]; rfl)
            rw [pmEdgeTuple_var hWF i 5 hi (by omega), hT] at hvW
            dsimp [-Nat.cast_ofNat, -Nat.add_zero] at hvW
            rw [prefSign_nat_gt (by omega)] at hvW
            have hlb := prefSign_nat_ge_neg_one
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 2) (by omega))).2.2.1
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 1) (by omega))).2.2.1
            linarith
          · have hvi : val i = true := by cases h : val i <;> simp_all
            have hvU := hVoteU_some (pmMkEdge hWF (5 + 6 * i + 2) (by omega))
              (5 + 6 * i + 1) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerU_a hi, hvi]; rfl)
            have hvW := hVoteW_some (pmMkEdge hWF (5 + 6 * i + 2) (by omega))
              (5 + 6 * i + 4) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerW_bp hi, hvi]; rfl)
            rw [pmEdgeTuple_var hWF i 1 hi (by omega), hT] at hvU
            dsimp [-Nat.cast_ofNat, -Nat.add_zero] at hvU
            rw [prefSign_nat_gt (by omega)] at hvU
            have hlb := prefSign_nat_ge_neg_one
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 4) (by omega))).2.2.2
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 2) (by omega))).2.2.2
            linarith
          · have hvW := hVoteW_none (pmMkEdge hWF (5 + 6 * i + 3) (by omega)) (by
              rw [hT]; dsimp [-Nat.cast_ofNat, -Nat.add_zero]
              exact pmSatPartnerW_r hi)
            have hvU : PI.voteEdgeU M (pmMkEdge hWF (5 + 6 * i + 3) (by omega)) = 1 := by
              cases hvi : val i
              · rw [hVoteU_some _ (5 + 6 * i + 2) (by omega) (by
                  rw [hT]
                  dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                  rw [pmSatPartnerU_a hi, hvi]; rfl),
                  pmEdgeTuple_var hWF i 2 hi (by omega), hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                exact prefSign_nat_gt (by omega)
              · rw [hVoteU_some _ (5 + 6 * i + 1) (by omega) (by
                  rw [hT]
                  dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                  rw [pmSatPartnerU_a hi, hvi]; rfl),
                  pmEdgeTuple_var hWF i 1 hi (by omega), hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                exact prefSign_nat_gt (by omega)
            linarith
          · have hvi : val i = false := by cases h : val i <;> simp_all
            have hvU := hVoteU_some (pmMkEdge hWF (5 + 6 * i + 4) (by omega))
              (5 + 6 * i + 5) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerU_ap hi, hvi]; rfl)
            have hvW := hVoteW_some (pmMkEdge hWF (5 + 6 * i + 4) (by omega))
              (5 + 6 * i + 2) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerW_bp hi, hvi]; rfl)
            rw [pmEdgeTuple_var hWF i 2 hi (by omega), hT] at hvW
            dsimp [-Nat.cast_ofNat, -Nat.add_zero] at hvW
            rw [prefSign_nat_gt (by omega)] at hvW
            have hlb := prefSign_nat_ge_neg_one
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 5) (by omega))).2.2.1
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 4) (by omega))).2.2.1
            linarith
          · have hvi : val i = true := by cases h : val i <;> simp_all
            have hvU := hVoteU_some (pmMkEdge hWF (5 + 6 * i + 5) (by omega))
              (5 + 6 * i + 4) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerU_ap hi, hvi]; rfl)
            have hvW := hVoteW_some (pmMkEdge hWF (5 + 6 * i + 5) (by omega))
              (5 + 6 * i + 1) (by omega) (by
                rw [hT]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                rw [pmSatPartnerW_b hi, hvi]; rfl)
            rw [pmEdgeTuple_var hWF i 4 hi (by omega), hT] at hvU
            dsimp [-Nat.cast_ofNat, -Nat.add_zero] at hvU
            rw [prefSign_nat_gt (by omega)] at hvU
            have hlb := prefSign_nat_ge_neg_one
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 1) (by omega))).2.2.2
              (pmEdgeTuple (pmMkEdge hWF (5 + 6 * i + 5) (by omega))).2.2.2
            linarith
        · -- Clause edges `5 + 6*V + 29*c + k`.
          have hc' : c < triples.length := by rw [hWF.len]; exact hc
          have ⟨hv0, hv1, hv2⟩ := hWF.bounds c hc'
          have hSatc := hSat c hc'
          have hsc := (slot c).isLt
          have hclU : ∀ rem < 12, pmSatPartnerU V val slot (4 + 2 * V + 12 * c + rem) =
              (pmClausePartnerUK (slot c) rem).map (fun k' => 5 + 6 * V + 29 * c + k') :=
            fun rem hrem => by
              rw [pmSatPartnerU_of_clause (by omega)]
              dsimp only
              rw [show (4 + 2 * V + 12 * c + rem - (4 + 2 * V)) / 12 = c by omega,
                show (4 + 2 * V + 12 * c + rem - (4 + 2 * V)) % 12 = rem by omega]
          have hclW : ∀ rem < 12, pmSatPartnerW V val slot (3 + 3 * V + 12 * c + rem) =
              (pmClausePartnerWK (slot c) rem).map (fun k' => 5 + 6 * V + 29 * c + k') :=
            fun rem hrem => by
              rw [pmSatPartnerW_of_clause (by omega)]
              dsimp only
              rw [show (3 + 3 * V + 12 * c + rem - (3 + 3 * V)) / 12 = c by omega,
                show (3 + 3 * V + 12 * c + rem - (3 + 3 * V)) % 12 = rem by omega]
          have hclA : ∀ rem < 12, pmSatAlpha V slot (4 + 2 * V + 12 * c + rem) =
              pmSatAlphaClause (slot c) rem := fun rem hrem => by
            rw [pmSatAlpha_of_clause (by omega),
              show (4 + 2 * V + 12 * c + rem - (4 + 2 * V)) / 12 = c by omega,
              show (4 + 2 * V + 12 * c + rem - (4 + 2 * V)) % 12 = rem by omega]
          have hclB : ∀ rem < 12, pmSatBeta V slot (3 + 3 * V + 12 * c + rem) =
              pmSatBetaClause (slot c) rem := fun rem hrem => by
            rw [pmSatBeta_of_clause (by omega),
              show (3 + 3 * V + 12 * c + rem - (3 + 3 * V)) / 12 = c by omega,
              show (3 + 3 * V + 12 * c + rem - (3 + 3 * V)) % 12 = rem by omega]
          -- Case 1: internal/link edge (`pmClauseInternalSpec k = some ...`) — discharged via
          -- the decidable table theorem `pmClauseDualOk_all`!
          cases hsp : pmClauseInternalSpec k with
          | some tup =>
            rcases tup with ⟨remU, remW, rU, rW⟩
            have ⟨hT, hU, hW⟩ := pmClauseInternalSpec_eq hWF c k hc hk hsp
            have hok := pmClauseDualOk_all (slot c) ⟨k, hk⟩
            unfold pmClauseDualOk at hok
            rw [hsp] at hok
            dsimp only at hok
            rw [decide_eq_true_eq] at hok
            change 0 ≤ pmSatAlpha V slot (pmEdgeTuple _).1 +
              pmSatBeta V slot (pmEdgeTuple _).2.1 + PI.voteEdgeU M _ + PI.voteEdgeW M _
            rw [hT]; dsimp only
            rw [hclA remU hU, hclB remW hW]
            have hvU_eq : PI.voteEdgeU M (pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by omega)) =
                match pmClausePartnerUK (slot c) remU with
                | none => -1
                | some kU => natSign (pmClauseScoreU kU) rU := by
              have hpU := hclU remU hU
              have hpsU := pmClausePartnerUK_spec (slot c) ⟨remU, hU⟩
              cases hpu : pmClausePartnerUK (slot c) remU with
              | none =>
                rw [hpu] at hpU
                exact hVoteU_none _ (by rw [hT]; exact hpU)
              | some kU =>
                rw [hpu] at hpU hpsU
                rcases hpsU with ⟨hkU, _, hciU⟩
                rw [hVoteU_some _ (5 + 6 * V + 29 * c + kU) (by omega) (by rw [hT]; exact hpU)]
                cases hci : pmClauseInternalSpec kU with
                | none => rw [hci] at hciU; exact False.elim hciU
                | some tU =>
                  rcases tU with ⟨_, _, sU, _⟩
                  have ⟨hTU, _, _⟩ := pmClauseInternalSpec_eq hWF c kU hc hkU hci
                  rw [hTU, hT]
                  dsimp only
                  unfold pmClauseScoreU; rw [hci]
                  exact (natSign_eq_prefSign sU rU).symm
            have hvW_eq : PI.voteEdgeW M (pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by omega)) =
                match pmClausePartnerWK (slot c) remW with
                | none => -1
                | some kW => natSign (pmClauseScoreW kW) rW := by
              have hpW := hclW remW hW
              have hpsW := pmClausePartnerWK_spec (slot c) ⟨remW, hW⟩
              cases hpw : pmClausePartnerWK (slot c) remW with
              | none =>
                rw [hpw] at hpW
                exact hVoteW_none _ (by rw [hT]; exact hpW)
              | some kW =>
                rw [hpw] at hpW hpsW
                rcases hpsW with ⟨hkW, _, hciW⟩
                rw [hVoteW_some _ (5 + 6 * V + 29 * c + kW) (by omega) (by rw [hT]; exact hpW)]
                cases hci : pmClauseInternalSpec kW with
                | none => rw [hci] at hciW; exact False.elim hciW
                | some tW =>
                  rcases tW with ⟨_, _, _, sW⟩
                  have ⟨hTW, _, _⟩ := pmClauseInternalSpec_eq hWF c kW hc hkW hci
                  rw [hTW, hT]
                  dsimp only
                  unfold pmClauseScoreW; rw [hci]
                  exact (natSign_eq_prefSign sW rW).symm
            rw [hvU_eq, hvW_eq]
            exact hok
          | none =>
            -- Only `k ∈ {0, 20, 24, 28}` have `pmClauseInternalSpec k = none`.
            have hk_cases : k = 0 ∨ k = 20 ∨ k = 24 ∨ k = 28 := by
              interval_cases k <;> simp [pmClauseInternalSpec] at hsp ⊢
            -- Helper for the 3 literal edges (`k = 20, 24, 28`, slots `r = 0, 1, 2`).
            have hLitEdge : ∀ (r : ℕ) (hr : r < 3) (lit : ℕ × Bool) (hlv : lit.1 < V),
                ((slot c).1 = r → val lit.1 = lit.2) →
                let eL := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)
                pmEdgeTuple eL = pmLitEdge V C c r lit →
                0 ≤ α (PI.graph.uEnd eL) + β (PI.graph.wEnd eL) +
                  PI.voteEdgeU M eL + PI.voteEdgeW M eL := by
              intro r hr lit hlv hsatL eL hTeL
              change 0 ≤ pmSatAlpha V slot (pmEdgeTuple eL).1 +
                pmSatBeta V slot (pmEdgeTuple eL).2.1 + PI.voteEdgeU M eL + PI.voteEdgeW M eL
              cases hpol : lit.2
              · have hTeL' : pmEdgeTuple eL =
                    (4 + 2 * V + 12 * c + 7 + 2 * r, 3 + 3 * lit.1, 2,
                      3 * C + 2 - (3 * c + r)) := by
                  simpa [hpol] using hTeL
                have hB0 : pmSatBeta V slot (pmEdgeTuple eL).2.1 = 0 := by
                  rw [hTeL']; unfold pmSatBeta
                  simp [show ¬(3 + 3 * lit.1 = 1) by omega, show ¬(3 + 3 * lit.1 = 2) by omega,
                    show 3 + 3 * lit.1 < 3 + 3 * V by omega]
                have hAeq : pmSatAlpha V slot (pmEdgeTuple eL).1 =
                    pmSatAlphaClause (slot c) (7 + 2 * r) := by
                  rw [hTeL', show 4 + 2 * V + 12 * c + 7 + 2 * r =
                    4 + 2 * V + 12 * c + (7 + 2 * r) by omega]
                  exact hclA (7 + 2 * r) (by omega)
                rw [hB0, hAeq, add_zero]
                by_cases hON : (slot c).1 = r
                · have hvf : val lit.1 = false := by rw [← hpol]; exact hsatL hON
                  have hA1 : pmSatAlphaClause (slot c) (7 + 2 * r) = 1 :=
                    pmSatAlphaClause_lit_on (slot c) r hr hON
                  have hvW : PI.voteEdgeW M eL = 1 := by
                    rw [hVoteW_some eL (5 + 6 * lit.1 + 5) (by omega) (by
                      rw [hTeL']; dsimp only; rw [pmSatPartnerW_b hlv, hvf]; rfl),
                      pmEdgeTuple_var hWF lit.1 5 hlv (by omega), hTeL']
                    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                    exact prefSign_nat_gt (by omega)
                  have hvU_lb : -1 ≤ PI.voteEdgeU M eL := by
                    have hpU : pmSatPartnerU V val slot (pmEdgeTuple eL).1 =
                        some (5 + 6 * V + 29 * c + (17 + 4 * r + 2)) := by
                      rw [hTeL', show 4 + 2 * V + 12 * c + 7 + 2 * r =
                        4 + 2 * V + 12 * c + (7 + 2 * r) by omega, hclU (7 + 2 * r) (by omega),
                        pmClausePartnerUK_lit_on (slot c) r hr hON]
                      rfl
                    rw [hVoteU_some eL _ (by omega) hpU]; exact prefSign_nat_ge_neg_one _ _
                  linarith
                · have hA0 : pmSatAlphaClause (slot c) (7 + 2 * r) = 0 :=
                    pmSatAlphaClause_lit_off (slot c) r hr hON
                  have hvU : PI.voteEdgeU M eL = 1 := by
                    have hpU : pmSatPartnerU V val slot (pmEdgeTuple eL).1 =
                        some (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) := by
                      rw [hTeL', show 4 + 2 * V + 12 * c + 7 + 2 * r =
                        4 + 2 * V + 12 * c + (7 + 2 * r) by omega, hclU (7 + 2 * r) (by omega),
                        pmClausePartnerUK_lit_off (slot c) r hr hON]
                      rfl
                    rw [hVoteU_some eL _ (by omega) hpU,
                      pmEdgeTuple_clause_uDwD hWF c r hc hr, hTeL']
                    dsimp only
                    exact prefSign_nat_gt (by omega)
                  have hvW_lb : -1 ≤ PI.voteEdgeW M eL := by
                    cases hvb : val lit.1
                    · rw [hVoteW_some eL (5 + 6 * lit.1 + 5) (by omega) (by
                        rw [hTeL']; dsimp only; rw [pmSatPartnerW_b hlv, hvb]; rfl)]
                      exact prefSign_nat_ge_neg_one _ _
                    · rw [hVoteW_some eL (5 + 6 * lit.1 + 1) (by omega) (by
                        rw [hTeL']; dsimp only; rw [pmSatPartnerW_b hlv, hvb]; rfl)]
                      exact prefSign_nat_ge_neg_one _ _
                  linarith
              · have hTeL' : pmEdgeTuple eL =
                    (4 + 2 * lit.1, 3 + 3 * V + 12 * c + 6 + 2 * r,
                      3 * C + 2 - (3 * c + r), 2) := by
                  simpa [hpol] using hTeL
                have hA0 : pmSatAlpha V slot (pmEdgeTuple eL).1 = 0 := by
                  rw [hTeL']; unfold pmSatAlpha
                  simp [show ¬(4 + 2 * lit.1 = 2) by omega, show ¬(4 + 2 * lit.1 = 3) by omega,
                    show 4 + 2 * lit.1 < 4 + 2 * V by omega]
                have hBeq : pmSatBeta V slot (pmEdgeTuple eL).2.1 =
                    pmSatBetaClause (slot c) (6 + 2 * r) := by
                  rw [hTeL', show 3 + 3 * V + 12 * c + 6 + 2 * r =
                    3 + 3 * V + 12 * c + (6 + 2 * r) by omega]
                  exact hclB (6 + 2 * r) (by omega)
                rw [hA0, hBeq, zero_add]
                by_cases hON : (slot c).1 = r
                · have hvt : val lit.1 = true := by rw [← hpol]; exact hsatL hON
                  have hB1 : pmSatBetaClause (slot c) (6 + 2 * r) = 1 :=
                    pmSatBetaClause_lit_on (slot c) r hr hON
                  have hvU : PI.voteEdgeU M eL = 1 := by
                    rw [hVoteU_some eL (5 + 6 * lit.1 + 1) (by omega) (by
                      rw [hTeL']; dsimp only; rw [pmSatPartnerU_a hlv, hvt]; rfl),
                      pmEdgeTuple_var hWF lit.1 1 hlv (by omega), hTeL']
                    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                    exact prefSign_nat_gt (by omega)
                  have hvW_lb : -1 ≤ PI.voteEdgeW M eL := by
                    have hpW : pmSatPartnerW V val slot (pmEdgeTuple eL).2.1 =
                        some (5 + 6 * V + 29 * c + (17 + 4 * r)) := by
                      rw [hTeL', show 3 + 3 * V + 12 * c + 6 + 2 * r =
                        3 + 3 * V + 12 * c + (6 + 2 * r) by omega, hclW (6 + 2 * r) (by omega),
                        pmClausePartnerWK_lit_on (slot c) r hr hON]
                      rfl
                    rw [hVoteW_some eL _ (by omega) hpW]; exact prefSign_nat_ge_neg_one _ _
                  linarith
                · have hB0 : pmSatBetaClause (slot c) (6 + 2 * r) = 0 :=
                    pmSatBetaClause_lit_off (slot c) r hr hON
                  have hvW : PI.voteEdgeW M eL = 1 := by
                    have hpW : pmSatPartnerW V val slot (pmEdgeTuple eL).2.1 =
                        some (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) := by
                      rw [hTeL', show 3 + 3 * V + 12 * c + 6 + 2 * r =
                        3 + 3 * V + 12 * c + (6 + 2 * r) by omega, hclW (6 + 2 * r) (by omega),
                        pmClausePartnerWK_lit_off (slot c) r hr hON]
                      rfl
                    rw [hVoteW_some eL _ (by omega) hpW,
                      pmEdgeTuple_clause_uDwD hWF c r hc hr, hTeL']
                    dsimp only
                    exact prefSign_nat_gt (by omega)
                  have hvU_lb : -1 ≤ PI.voteEdgeU M eL := by
                    cases hvb : val lit.1
                    · rw [hVoteU_some eL (5 + 6 * lit.1 + 2) (by omega) (by
                        rw [hTeL']; dsimp only; rw [pmSatPartnerU_a hlv, hvb]; rfl)]
                      exact prefSign_nat_ge_neg_one _ _
                    · rw [hVoteU_some eL (5 + 6 * lit.1 + 1) (by omega) (by
                        rw [hTeL']; dsimp only; rw [pmSatPartnerU_a hlv, hvb]; rfl)]
                      exact prefSign_nat_ge_neg_one _ _
                  linarith
            rcases hk_cases with rfl | rfl | rfl | rfl
            · -- k = 0: `(p1, w_t, 1, C + 1 - c)`
              have hT0 : pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + 0) (by omega)) =
                  (4 + 2 * V + 12 * c, 1, 1, C + 1 - c) := by
                simpa using pmEdgeTuple_clause hWF c 0 hc (by omega)
              have hA0' : pmSatAlpha V slot (4 + 2 * V + 12 * c) = -1 := by
                have h0 := hclA 0 (by omega); simp only [Nat.add_zero] at h0
                rw [h0]; generalize hsv' : (slot c).1 = sv' at hsc ⊢
                unfold pmSatAlphaClause; rw [hsv']; interval_cases sv' <;> rfl
              have hB1 : pmSatBeta V slot 1 = 1 := by simp [pmSatBeta]
              have hvW : PI.voteEdgeW M (pmMkEdge hWF (5 + 6 * V + 29 * c + 0) (by omega)) =
                  -1 := by
                rw [hVoteW_some _ 2 (by omega) (by rw [hT0]; simp [pmSatPartnerW]),
                  pmEdgeTuple_anchor hWF 2 (by omega), hT0]
                dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                exact prefSign_nat_lt (by omega)
              have hvU : PI.voteEdgeU M (pmMkEdge hWF (5 + 6 * V + 29 * c + 0) (by omega)) =
                  1 := by
                have hpu := hclU 0 (by omega); simp only [Nat.add_zero] at hpu
                generalize hsv' : (slot c).1 = sv' at hsc hpu ⊢
                interval_cases sv'
                · rw [hVoteU_some _ (5 + 6 * V + 29 * c + 2) (by omega) (by
                    rw [hT0]; simpa [pmClausePartnerUK, hsv'] using hpu),
                    pmEdgeTuple_clause hWF c 2 hc (by omega), hT0]
                  dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                  exact prefSign_nat_gt (by omega)
                · rw [hVoteU_some _ (5 + 6 * V + 29 * c + 1) (by omega) (by
                    rw [hT0]; simpa [pmClausePartnerUK, hsv'] using hpu),
                    pmEdgeTuple_clause hWF c 1 hc (by omega), hT0]
                  dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                  exact prefSign_nat_gt (by omega)
                · rw [hVoteU_some _ (5 + 6 * V + 29 * c + 1) (by omega) (by
                    rw [hT0]; simpa [pmClausePartnerUK, hsv'] using hpu),
                    pmEdgeTuple_clause hWF c 1 hc (by omega), hT0]
                  dsimp [-Nat.cast_ofNat, -Nat.add_zero]
                  exact prefSign_nat_gt (by omega)
              change 0 ≤ pmSatAlpha V slot (pmEdgeTuple _).1 +
                pmSatBeta V slot (pmEdgeTuple _).2.1 + PI.voteEdgeU M _ + PI.voteEdgeW M _
              rw [hT0]; dsimp only; rw [hA0', hB1, hvU, hvW]; norm_num
            · exact hLitEdge 0 (by omega) (triples[c]'hc').1 hv0
                (fun h => by simpa [h] using hSatc)
                (by simpa using pmEdgeTuple_clause hWF c 20 hc (by omega))
            · exact hLitEdge 1 (by omega) (triples[c]'hc').2.1 hv1
                (fun h => by simpa [h] using hSatc)
                (by simpa using pmEdgeTuple_clause hWF c 24 hc (by omega))
            · exact hLitEdge 2 (by omega) (triples[c]'hc').2.2 hv2
                (fun h => by simpa [h] using hSatc)
                (by simpa using pmEdgeTuple_clause hWF c 28 hc (by omega))
  refine ⟨pmBuildPM0110_valid hWF, M, hPop, ?_, ?_⟩
  · intro e heM ⟨hu, _⟩
    have hpu := (pmSatInM_partner hWF val slot e (Finset.mem_filter.1 heM).2).1
    have hu' : (pmEdgeTuple e).1 = 0 := congrArg Fin.val hu
    rw [hu'] at hpu; simp [pmSatPartnerU] at hpu
  · refine BipartiteGraph.matchedU_iff.2 ⟨pmMkEdge hWF 2 (by omega),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [pmMkEdge_val, pmSatInM]⟩, ?_⟩
    apply Fin.ext
    change (pmEdgeTuple (pmMkEdge hWF 2 (by omega))).1 = 2
    rw [pmEdgeTuple_anchor hWF 2 (by omega)]; rfl

/-- **Completeness of `threeSatToPM0110`**: every `φ ∈ ThreeSAT` maps to `PM0110`. -/
theorem threeSatToPM0110_mem_of_mem_ThreeSAT {φ : CNF ℕ} (hφ : φ ∈ ThreeSAT) :
    threeSatToPM0110 φ ∈ PM0110 := by
  have hvalid := validThreeCNF_of_mem_ThreeSAT hφ
  rw [threeSatToPM0110_of_valid hvalid]
  have hWF := triplesWF_of_valid hvalid
  rcases hφ with ⟨_, ⟨σ, hσ⟩⟩
  let val : ℕ → Bool := fun i => σ (φ.vars.getD i 0)
  let slot : ℕ → Fin 3 := fun c =>
    let tr := (clauseTriples φ).getD c ((0, false), (0, false), (0, false))
    if val tr.1.1 = tr.1.2 then 0
    else if val tr.2.1.1 = tr.2.1.2 then 1
    else 2
  refine pmBuildPM0110_mem_of_sat hWF val slot ?_
  intro c hc
  have hcφ : c < φ.length := by simpa [clauseTriples_length] using hc
  have hmem : φ[c] ∈ φ := List.getElem_mem hcφ
  have ⟨hpos, hle⟩ := (validThreeCNF_eq_true_iff φ).1 hvalid φ[c] hmem
  rw [CNF.eval_eq_true_iff] at hσ
  have heval := (clause_eval_iff_padClause3 hmem hpos hle σ).1 (hσ φ[c] hmem)
  have htr : (clauseTriples φ)[c]'hc = padClause3 φ.vars φ[c] := clauseTriples_getElem φ c hc
  have htrD : (clauseTriples φ).getD c ((0, false), (0, false), (0, false)) =
      (clauseTriples φ)[c]'hc := List.getD_eq_getElem _ _ hc
  dsimp only [slot]
  rw [htrD, htr]
  dsimp only [val] at heval ⊢
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · rcases heval with h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact h

end

end Papers.arxiv_2310_12269
