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

public import Papers.arxiv_2310_12269.PM0110Tools
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction Construction from `ThreeSAT` to `PM0110`

This module constructs the explicit polynomial-time reduction
`threeSatToPM0110 : CNF ℕ → PM0110Instance` using:
* anchor sink $(x, y, z)$ and forced-1 source $(t, w_t, u_t, q_t)$ (5 edges);
* per-variable 5-vertex `ALL_ZERO` cyclic gadgets $V_i = (a_i, a'_i; b_i, b'_i, r_i)$ pinned by
  $z$ and leaf $r_i$ (6 edges per variable);
* per-clause nested $k = 2$ switch gadgets $C_1, C_2$ driving three 4-vertex literal-tester paths
  $D_0, D_1, D_2$ (29 edges per clause).

It proves fixed-offset edge lookup formulas, well-formedness, simplicity, strict preferences,
`PM0110Instance.Valid`, and `ComputableInPolyTime threeSatToPM0110 encCNF encPM0110`. The
correctness equivalence `threeSatToPM0110 φ ∈ PM0110 ↔ φ ∈ ThreeSAT` and unconditional
`pm0110_npHard` are proved in `Papers.arxiv_2310_12269.PM0110Hardness`.

## Main definitions

* `Papers.arxiv_2310_12269.validThreeCNF`, `Papers.arxiv_2310_12269.padClause3`,
  `Papers.arxiv_2310_12269.clauseTriples`: preprocessing of 3-CNF clauses into padded triples.
* `Papers.arxiv_2310_12269.pmBuildInst`, `Papers.arxiv_2310_12269.threeSatToPM0110`:
  polynomial-time reduction `ThreeSAT → PM0110`.

## Main results

* `Papers.arxiv_2310_12269.pmBuildPM0110_valid`: every constructed instance satisfies
  `PM0110Instance.Valid`.
* `Papers.arxiv_2310_12269.computableInPolyTime_threeSatToPM0110`: polynomial-time
  computability of `threeSatToPM0110`.
-/

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### 3-CNF clause padding -/

/-- A padded 3-literal clause storing `(varIdx, polarity)` for its three literal slots. -/
abbrev ClauseTriple := (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)

/-- Check that every clause of `φ` has length `1`, `2`, or `3`. -/
@[expose] def validThreeCNF (φ : CNF ℕ) : Bool :=
  φ.all fun c => decide (0 < c.length) && decide (c.length ≤ 3)

theorem validThreeCNF_eq_true_iff (φ : CNF ℕ) :
    validThreeCNF φ = true ↔ ∀ c ∈ φ, 0 < c.length ∧ c.length ≤ 3 := by
  simp [validThreeCNF]

theorem validThreeCNF_of_mem_ThreeSAT {φ : CNF ℕ} (hφ : φ ∈ ThreeSAT) :
    validThreeCNF φ = true := by
  rw [validThreeCNF_eq_true_iff]
  rcases hφ with ⟨hlen, ⟨σ, hσ⟩⟩
  intro c hc
  refine ⟨?_, hlen c hc⟩
  by_contra h0
  have hnil : c = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
  rw [CNF.eval_eq_true_iff] at hσ
  have hcT := hσ c hc
  rw [hnil] at hcT
  simp [Clause.eval] at hcT

/-- Pad a non-empty clause of length `≤ 3` to three `(varIdx, polarity)` pairs by repeating its
last literal. -/
@[expose] def padClause3 (vs : List ℕ) (c : Clause ℕ) : ClauseTriple :=
  let l0 := c.headD (0, false)
  let l1 := c.tail.headD l0
  let l2 := c.tail.tail.headD l1
  ((vs.idxOf l0.1, l0.2), (vs.idxOf l1.1, l1.2), (vs.idxOf l2.1, l2.2))

/-- List of padded clause triples for `φ`. -/
@[expose] def clauseTriples (φ : CNF ℕ) : List ClauseTriple :=
  φ.map (padClause3 φ.vars)

theorem clauseTriples_length (φ : CNF ℕ) : (clauseTriples φ).length = φ.length := by
  simp [clauseTriples]

@[simp] theorem clauseTriples_getElem (φ : CNF ℕ) (c : ℕ) (hc : c < (clauseTriples φ).length) :
    (clauseTriples φ)[c]'hc = padClause3 φ.vars (φ[c]'(by simpa [clauseTriples_length] using hc)) :=
  List.getElem_map _

/-- Every variable index appearing in `padClause3 vs c` is `vs.idxOf l.1` for some `l ∈ c`. -/
theorem padClause3_mem_idxOf {vs : List ℕ} {c : Clause ℕ} (hpos : 0 < c.length)
    (hle : c.length ≤ 3) :
    ∀ t ∈ [(padClause3 vs c).1, (padClause3 vs c).2.1, (padClause3 vs c).2.2],
      ∃ l ∈ c, t.1 = vs.idxOf l.1 := by
  cases c with
  | nil => simp at hpos
  | cons a r1 =>
    cases r1 with
    | nil =>
      simp only [padClause3, List.headD_cons, List.tail_cons, List.headD_nil, List.tail_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl | rfl) <;> exact ⟨a, by simp, rfl⟩
    | cons b r2 =>
      cases r2 with
      | nil =>
        simp only [padClause3, List.headD_cons, List.tail_cons, List.headD_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rintro t (rfl | rfl | rfl)
        · exact ⟨a, by simp, rfl⟩
        · exact ⟨b, by simp, rfl⟩
        · exact ⟨b, by simp, rfl⟩
      | cons d r3 =>
        cases r3 with
        | nil =>
          simp only [padClause3, List.headD_cons, List.tail_cons,
            List.mem_cons, List.not_mem_nil, or_false]
          rintro t (rfl | rfl | rfl)
          · exact ⟨a, by simp, rfl⟩
          · exact ⟨b, by simp, rfl⟩
          · exact ⟨d, by simp, rfl⟩
        | cons _ _ => simp at hle; omega

/-- All variable indices in `padClause3 φ.vars c` lie below `φ.vars.length`. -/
theorem padClause3_bounds {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ)
    (hpos : 0 < c.length) (hle : c.length ≤ 3) :
    let t := padClause3 φ.vars c
    t.1.1 < φ.vars.length ∧ t.2.1.1 < φ.vars.length ∧ t.2.2.1 < φ.vars.length := by
  have hmem : ∀ l ∈ c, φ.vars.idxOf l.1 < φ.vars.length := fun l hl =>
    List.idxOf_lt_length_of_mem (CNF.mem_vars.2 ⟨c, hc, l.2, by rwa [Prod.mk.eta]⟩)
  cases c with
  | nil => simp at hpos
  | cons a rest =>
    cases rest with
    | nil =>
      have ha := hmem a (by simp)
      simp only [padClause3, List.headD_cons, List.tail_cons, List.headD_nil, List.tail_nil]
      exact ⟨ha, ha, ha⟩
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        have ha := hmem a (by simp)
        have hb := hmem b (by simp)
        simp only [padClause3, List.headD_cons, List.tail_cons, List.headD_nil]
        exact ⟨ha, hb, hb⟩
      | cons d rest3 =>
        cases rest3 with
        | nil =>
          have ha := hmem a (by simp)
          have hb := hmem b (by simp)
          have hd := hmem d (by simp)
          simp only [padClause3, List.headD_cons, List.tail_cons]
          exact ⟨ha, hb, hd⟩
        | cons _ _ => simp at hle; omega

/-- Evaluation equivalence between a clause `c` (`1 ≤ c.length ≤ 3`) and its padded triple under any
Boolean assignment `σ`. -/
theorem clause_eval_iff_padClause3 {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ)
    (hpos : 0 < c.length) (hle : c.length ≤ 3) (σ : ℕ → Bool) :
    c.eval σ = true ↔
      let t := padClause3 φ.vars c
      (σ (φ.vars.getD t.1.1 0) = t.1.2) ∨
      (σ (φ.vars.getD t.2.1.1 0) = t.2.1.2) ∨
      (σ (φ.vars.getD t.2.2.1 0) = t.2.2.2) := by
  have hget : ∀ l ∈ c, φ.vars.getD (φ.vars.idxOf l.1) 0 = l.1 := by
    intro l hl
    have hm : l.1 ∈ φ.vars := CNF.mem_vars.2 ⟨c, hc, l.2, by rwa [Prod.mk.eta]⟩
    have hlt : φ.vars.idxOf l.1 < φ.vars.length := List.idxOf_lt_length_of_mem hm
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  cases c with
  | nil => simp at hpos
  | cons a rest =>
    cases rest with
    | nil =>
      have ha := hget a (by simp)
      simp only [padClause3, List.headD_cons, List.tail_cons, List.headD_nil,
        List.tail_nil, ha, Clause.eval, Literal.eval, List.any_cons, List.any_nil,
        Bool.or_false, beq_iff_eq, or_self]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        have ha := hget a (by simp)
        have hb := hget b (by simp)
        simp only [padClause3, List.headD_cons, List.tail_cons, List.headD_nil,
          ha, hb, Clause.eval, Literal.eval, List.any_cons, List.any_nil,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq, or_self]
      | cons d rest3 =>
        cases rest3 with
        | nil =>
          have ha := hget a (by simp)
          have hb := hget b (by simp)
          have hd := hget d (by simp)
          simp only [padClause3, List.headD_cons, List.tail_cons,
            ha, hb, hd, Clause.eval, Literal.eval, List.any_cons, List.any_nil,
            Bool.or_false, Bool.or_eq_true, beq_iff_eq]
        | cons _ _ => simp at hle; omega

/-! ### Fixed-offset vertex and edge definitions -/

/-- Anchor edges (5 edges, indices `0..4`): `(x,y), (z,y), (t, w_t), (u_t, w_t), (u_t, q_t)`. -/
@[expose] def pmAnchorEdges (V C : ℕ) : List DiscreteEdge :=
  [(0, 0, 1, 1),
   (1, 0, V + 2, 2),
   (2, 1, 1, 1),
   (3, 1, 2, C + 2),
   (3, 2, 1, 1)]

/-- Six edges for variable gadget `i`:
`a_i = 4+2i, ap_i = 5+2i; b_i = 3+3i, bp_i = 4+3i, r_i = 5+3i`. -/
@[expose] def pmVarGadgetEdges (V C i : ℕ) : List DiscreteEdge :=
  let a := 4 + 2 * i
  let ap := 4 + 2 * i + 1
  let b := 3 + 3 * i
  let bp := 3 + 3 * i + 1
  let r := 3 + 3 * i + 2
  [(1, b, V + 1 - i, 3 * C + 4),
   (a, b, 3 * C + 3, 1),
   (a, bp, 2, 2),
   (a, r, 1, 1),
   (ap, bp, 2, 1),
   (ap, b, 1, 3 * C + 3)]

/-- All `6 * V` variable-gadget edges. -/
@[expose] def pmVarEdges (V C : ℕ) : List DiscreteEdge :=
  (List.range V).flatMap (pmVarGadgetEdges V C)

/-- Single literal edge for slot `r ∈ {0, 1, 2}` of clause `c` with `(v, pol)`. -/
@[expose] def pmLitEdge (V C c r : ℕ) (lit : ℕ × Bool) : DiscreteEdge :=
  let bu := 4 + 2 * V + 12 * c
  let bw := 3 + 3 * V + 12 * c
  let v := lit.1
  let pol := lit.2
  if pol then
    (4 + 2 * v, bw + 6 + 2 * r, 3 * C + 2 - (3 * c + r), 2)
  else
    (bu + 7 + 2 * r, 3 + 3 * v, 2, 3 * C + 2 - (3 * c + r))

/-- Twenty-nine edges for clause `c` with padded literal triple `tr`. -/
@[expose] def pmClauseGadgetEdges (V C : ℕ) (tc : ClauseTriple × ℕ) : List DiscreteEdge :=
  let tr := tc.1
  let c := tc.2
  let bu := 4 + 2 * V + 12 * c
  let bw := 3 + 3 * V + 12 * c
  -- C1 (7 edges: offsets 0..6)
  [(bu, 1, 1, C + 1 - c),
   (bu, bw + 2, 3, 1),
   (bu, bw + 1, 2, 1),
   (bu + 1, bw + 1, 3, 2),
   (bu + 1, bw, 1, 2),
   (bu + 2, bw + 2, 2, 3),
   (bu + 2, bw, 1, 1),
   -- C2 (7 edges: offsets 7..13)
   (bu + 3, bw + 2, 1, 2),
   (bu + 3, bw + 5, 3, 1),
   (bu + 3, bw + 4, 2, 1),
   (bu + 4, bw + 4, 3, 2),
   (bu + 4, bw + 3, 1, 2),
   (bu + 5, bw + 5, 2, 3),
   (bu + 5, bw + 3, 1, 1),
   -- Activation links to D0, D1, D2 (3 edges: offsets 14..16)
   (bu + 1, bw + 7, 2, 1),
   (bu + 4, bw + 9, 2, 1),
   (bu + 10, bw + 5, 1, 2),
   -- D0 (4 edges: offsets 17..20)
   (bu + 6, bw + 6, 2, 1),
   (bu + 7, bw + 6, 3, 3),
   (bu + 7, bw + 7, 1, 2),
   pmLitEdge V C c 0 tr.1,
   -- D1 (4 edges: offsets 21..24)
   (bu + 8, bw + 8, 2, 1),
   (bu + 9, bw + 8, 3, 3),
   (bu + 9, bw + 9, 1, 2),
   pmLitEdge V C c 1 tr.2.1,
   -- D2 (4 edges: offsets 25..28)
   (bu + 10, bw + 10, 2, 1),
   (bu + 11, bw + 10, 3, 3),
   (bu + 11, bw + 11, 1, 2),
   pmLitEdge V C c 2 tr.2.2]

/-- All `29 * triples.length` clause-gadget edges. -/
@[expose] def pmClauseEdges (V C : ℕ) (triples : List ClauseTriple) : List DiscreteEdge :=
  triples.zipIdx.flatMap (pmClauseGadgetEdges V C)

/-- Complete edge list of the constructed instance (length `5 + 6 * V + 29 * C`). -/
@[expose] def pmEdges (V C : ℕ) (triples : List ClauseTriple) : List DiscreteEdge :=
  pmAnchorEdges V C ++ pmVarEdges V C ++ pmClauseEdges V C triples

/-- Constructed `DiscretePrefInstance` for `V` variables, `C` clauses, and padded triples. -/
@[expose] def pmBuildInst (V C : ℕ) (triples : List ClauseTriple) : DiscretePrefInstance where
  nU := 4 + 2 * V + 12 * C
  nW := 3 + 3 * V + 12 * C
  edges := pmEdges V C triples

/-- Constructed `PM0110Instance` with distinguished vertices `x=0, y=0, z=1, t=2`. -/
@[expose] def pmBuildPM0110 (V C : ℕ) (triples : List ClauseTriple) : PM0110Instance where
  inst := pmBuildInst V C triples
  x := 0
  y := 0
  z := 1
  t := 2

/-- Polynomial-time many-one reduction `ThreeSAT → PM0110`. -/
@[expose] def threeSatToPM0110 (φ : CNF ℕ) : PM0110Instance :=
  if validThreeCNF φ then
    pmBuildPM0110 φ.vars.length φ.length (clauseTriples φ)
  else
    noPM0110Instance

@[simp] theorem pmAnchorEdges_length (V C : ℕ) : (pmAnchorEdges V C).length = 5 := rfl

@[simp] theorem pmVarGadgetEdges_length (V C i : ℕ) : (pmVarGadgetEdges V C i).length = 6 := rfl

@[simp] theorem pmClauseGadgetEdges_length (V C : ℕ) (tc : ClauseTriple × ℕ) :
    (pmClauseGadgetEdges V C tc).length = 29 := rfl

@[simp] theorem pmLitEdge_of_true {V C c r : ℕ} {lit : ℕ × Bool} (h : lit.2 = true) :
    pmLitEdge V C c r lit =
      (4 + 2 * lit.1, 3 + 3 * V + 12 * c + 6 + 2 * r, 3 * C + 2 - (3 * c + r), 2) := by
  simp [pmLitEdge, h]

@[simp] theorem pmLitEdge_of_false {V C c r : ℕ} {lit : ℕ × Bool} (h : lit.2 = false) :
    pmLitEdge V C c r lit =
      (4 + 2 * V + 12 * c + 7 + 2 * r, 3 + 3 * lit.1, 2, 3 * C + 2 - (3 * c + r)) := by
  simp [pmLitEdge, h]

section EdgeLookupAPI
variable (V C i : ℕ) (tc : ClauseTriple × ℕ)

@[simp] theorem pmAnchorEdges_getElem_0 (h : 0 < (pmAnchorEdges V C).length) :
    (pmAnchorEdges V C)[0]'h = (0, 0, 1, 1) := rfl
@[simp] theorem pmAnchorEdges_getElem_1 (h : 1 < (pmAnchorEdges V C).length) :
    (pmAnchorEdges V C)[1]'h = (1, 0, V + 2, 2) := rfl
@[simp] theorem pmAnchorEdges_getElem_2 (h : 2 < (pmAnchorEdges V C).length) :
    (pmAnchorEdges V C)[2]'h = (2, 1, 1, 1) := rfl
@[simp] theorem pmAnchorEdges_getElem_3 (h : 3 < (pmAnchorEdges V C).length) :
    (pmAnchorEdges V C)[3]'h = (3, 1, 2, C + 2) := rfl
@[simp] theorem pmAnchorEdges_getElem_4 (h : 4 < (pmAnchorEdges V C).length) :
    (pmAnchorEdges V C)[4]'h = (3, 2, 1, 1) := rfl

@[simp] theorem pmVarGadgetEdges_getElem_0 (h : 0 < (pmVarGadgetEdges V C i).length) :
    (pmVarGadgetEdges V C i)[0]'h = (1, 3 + 3 * i, V + 1 - i, 3 * C + 4) := rfl
@[simp] theorem pmVarGadgetEdges_getElem_1 (h : 1 < (pmVarGadgetEdges V C i).length) :
    (pmVarGadgetEdges V C i)[1]'h = (4 + 2 * i, 3 + 3 * i, 3 * C + 3, 1) := rfl
@[simp] theorem pmVarGadgetEdges_getElem_2 (h : 2 < (pmVarGadgetEdges V C i).length) :
    (pmVarGadgetEdges V C i)[2]'h = (4 + 2 * i, 3 + 3 * i + 1, 2, 2) := rfl
@[simp] theorem pmVarGadgetEdges_getElem_3 (h : 3 < (pmVarGadgetEdges V C i).length) :
    (pmVarGadgetEdges V C i)[3]'h = (4 + 2 * i, 3 + 3 * i + 2, 1, 1) := rfl
@[simp] theorem pmVarGadgetEdges_getElem_4 (h : 4 < (pmVarGadgetEdges V C i).length) :
    (pmVarGadgetEdges V C i)[4]'h = (4 + 2 * i + 1, 3 + 3 * i + 1, 2, 1) := rfl
@[simp] theorem pmVarGadgetEdges_getElem_5 (h : 5 < (pmVarGadgetEdges V C i).length) :
    (pmVarGadgetEdges V C i)[5]'h = (4 + 2 * i + 1, 3 + 3 * i, 1, 3 * C + 3) := rfl

@[simp] theorem pmClauseGadgetEdges_getElem_0 (h : 0 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[0]'h = (4 + 2 * V + 12 * tc.2, 1, 1, C + 1 - tc.2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_1 (h : 1 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[1]'h =
      (4 + 2 * V + 12 * tc.2, 3 + 3 * V + 12 * tc.2 + 2, 3, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_2 (h : 2 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[2]'h =
      (4 + 2 * V + 12 * tc.2, 3 + 3 * V + 12 * tc.2 + 1, 2, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_3 (h : 3 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[3]'h =
      (4 + 2 * V + 12 * tc.2 + 1, 3 + 3 * V + 12 * tc.2 + 1, 3, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_4 (h : 4 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[4]'h =
      (4 + 2 * V + 12 * tc.2 + 1, 3 + 3 * V + 12 * tc.2, 1, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_5 (h : 5 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[5]'h =
      (4 + 2 * V + 12 * tc.2 + 2, 3 + 3 * V + 12 * tc.2 + 2, 2, 3) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_6 (h : 6 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[6]'h =
      (4 + 2 * V + 12 * tc.2 + 2, 3 + 3 * V + 12 * tc.2, 1, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_7 (h : 7 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[7]'h =
      (4 + 2 * V + 12 * tc.2 + 3, 3 + 3 * V + 12 * tc.2 + 2, 1, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_8 (h : 8 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[8]'h =
      (4 + 2 * V + 12 * tc.2 + 3, 3 + 3 * V + 12 * tc.2 + 5, 3, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_9 (h : 9 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[9]'h =
      (4 + 2 * V + 12 * tc.2 + 3, 3 + 3 * V + 12 * tc.2 + 4, 2, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_10 (h : 10 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[10]'h =
      (4 + 2 * V + 12 * tc.2 + 4, 3 + 3 * V + 12 * tc.2 + 4, 3, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_11 (h : 11 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[11]'h =
      (4 + 2 * V + 12 * tc.2 + 4, 3 + 3 * V + 12 * tc.2 + 3, 1, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_12 (h : 12 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[12]'h =
      (4 + 2 * V + 12 * tc.2 + 5, 3 + 3 * V + 12 * tc.2 + 5, 2, 3) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_13 (h : 13 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[13]'h =
      (4 + 2 * V + 12 * tc.2 + 5, 3 + 3 * V + 12 * tc.2 + 3, 1, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_14 (h : 14 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[14]'h =
      (4 + 2 * V + 12 * tc.2 + 1, 3 + 3 * V + 12 * tc.2 + 7, 2, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_15 (h : 15 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[15]'h =
      (4 + 2 * V + 12 * tc.2 + 4, 3 + 3 * V + 12 * tc.2 + 9, 2, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_16 (h : 16 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[16]'h =
      (4 + 2 * V + 12 * tc.2 + 10, 3 + 3 * V + 12 * tc.2 + 5, 1, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_17 (h : 17 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[17]'h =
      (4 + 2 * V + 12 * tc.2 + 6, 3 + 3 * V + 12 * tc.2 + 6, 2, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_18 (h : 18 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[18]'h =
      (4 + 2 * V + 12 * tc.2 + 7, 3 + 3 * V + 12 * tc.2 + 6, 3, 3) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_19 (h : 19 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[19]'h =
      (4 + 2 * V + 12 * tc.2 + 7, 3 + 3 * V + 12 * tc.2 + 7, 1, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_20 (h : 20 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[20]'h = pmLitEdge V C tc.2 0 tc.1.1 := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_21 (h : 21 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[21]'h =
      (4 + 2 * V + 12 * tc.2 + 8, 3 + 3 * V + 12 * tc.2 + 8, 2, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_22 (h : 22 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[22]'h =
      (4 + 2 * V + 12 * tc.2 + 9, 3 + 3 * V + 12 * tc.2 + 8, 3, 3) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_23 (h : 23 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[23]'h =
      (4 + 2 * V + 12 * tc.2 + 9, 3 + 3 * V + 12 * tc.2 + 9, 1, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_24 (h : 24 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[24]'h = pmLitEdge V C tc.2 1 tc.1.2.1 := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_25 (h : 25 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[25]'h =
      (4 + 2 * V + 12 * tc.2 + 10, 3 + 3 * V + 12 * tc.2 + 10, 2, 1) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_26 (h : 26 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[26]'h =
      (4 + 2 * V + 12 * tc.2 + 11, 3 + 3 * V + 12 * tc.2 + 10, 3, 3) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_27 (h : 27 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[27]'h =
      (4 + 2 * V + 12 * tc.2 + 11, 3 + 3 * V + 12 * tc.2 + 11, 1, 2) := rfl
@[simp] theorem pmClauseGadgetEdges_getElem_28 (h : 28 < (pmClauseGadgetEdges V C tc).length) :
    (pmClauseGadgetEdges V C tc)[28]'h = pmLitEdge V C tc.2 2 tc.1.2.2 := rfl

end EdgeLookupAPI

@[simp] theorem pmBuildPM0110_inst (V C : ℕ) (triples : List ClauseTriple) :
    (pmBuildPM0110 V C triples).inst = pmBuildInst V C triples := rfl
@[simp] theorem pmBuildPM0110_x (V C : ℕ) (triples : List ClauseTriple) :
    (pmBuildPM0110 V C triples).x = 0 := rfl
@[simp] theorem pmBuildPM0110_y (V C : ℕ) (triples : List ClauseTriple) :
    (pmBuildPM0110 V C triples).y = 0 := rfl
@[simp] theorem pmBuildPM0110_z (V C : ℕ) (triples : List ClauseTriple) :
    (pmBuildPM0110 V C triples).z = 1 := rfl
@[simp] theorem pmBuildPM0110_t (V C : ℕ) (triples : List ClauseTriple) :
    (pmBuildPM0110 V C triples).t = 2 := rfl

theorem threeSatToPM0110_of_valid {φ : CNF ℕ} (h : validThreeCNF φ = true) :
    threeSatToPM0110 φ = pmBuildPM0110 φ.vars.length φ.length (clauseTriples φ) := by
  simp [threeSatToPM0110, h]

theorem threeSatToPM0110_of_not_valid {φ : CNF ℕ} (h : validThreeCNF φ = false) :
    threeSatToPM0110 φ = noPM0110Instance := by
  simp [threeSatToPM0110, h]

/-! ### Fixed-offset length and `getElem` lookup lemmas -/

private lemma flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    ring

private lemma flatMap_getElem_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : 0 < k) (h : ∀ a ∈ l, (f a).length = k)
    (idx : ℕ) (hidx : idx < (l.flatMap f).length) :
    have hq : idx / k < l.length := by
      rw [flatMap_length_const l f k h] at hidx
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : idx % k < (f l[idx / k]).length := by
      rw [h _ (List.getElem_mem hq)]
      exact Nat.mod_lt idx hk
    (l.flatMap f)[idx] = (f l[idx / k])[idx % k] := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    have ha : (f a).length = k := h a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, (f b).length = k := fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.flatMap_cons]
    by_cases hlt : idx < k
    · have hlt' : idx < (f a).length := ha ▸ hlt
      rw [List.getElem_append_left hlt']
      have hdiv : idx / k = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % k = idx := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · have hge : k ≤ idx := Nat.le_of_not_lt hlt
      have hge' : (f a).length ≤ idx := ha ▸ hge
      rw [List.getElem_append_right hge']
      have hsub : idx - (f a).length < (t.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append] at hidx
        omega
      have hrec := ih ht (idx - (f a).length) hsub
      have hdiv : idx / k = (idx - k) / k + 1 := Nat.div_eq_sub_div hk hge
      have hmod : idx % k = (idx - k) % k := Nat.mod_eq_sub_mod hge
      simp only [ha] at hrec ⊢
      rw [hrec]
      simp [hdiv, hmod]

theorem pmVarEdges_length (V C : ℕ) : (pmVarEdges V C).length = 6 * V := by
  unfold pmVarEdges
  rw [flatMap_length_const _ _ 6 (fun _ _ => rfl), List.length_range]
  ring

theorem pmClauseEdges_length (V C : ℕ) (triples : List ClauseTriple) :
    (pmClauseEdges V C triples).length = 29 * triples.length := by
  unfold pmClauseEdges
  rw [flatMap_length_const _ _ 29 (fun _ _ => rfl), List.length_zipIdx]
  ring

theorem pmEdges_length (V C : ℕ) (triples : List ClauseTriple) :
    (pmEdges V C triples).length = 5 + 6 * V + 29 * triples.length := by
  simp only [pmEdges, List.length_append, pmAnchorEdges, List.length_cons, List.length_nil,
    pmVarEdges_length, pmClauseEdges_length]

theorem pmEdges_getElem_anchor (V C : ℕ) (triples : List ClauseTriple)
    (k : ℕ) (hk : k < 5) :
    (pmEdges V C triples)[k]'(by rw [pmEdges_length]; omega) =
      (pmAnchorEdges V C)[k]'(by simp [pmAnchorEdges]; omega) := by
  have h1 : k < (pmAnchorEdges V C ++ pmVarEdges V C).length := by
    simp only [List.length_append, pmAnchorEdges, List.length_cons, List.length_nil,
      pmVarEdges_length]; omega
  have h2 : k < (pmAnchorEdges V C).length := by
    simp only [pmAnchorEdges, List.length_cons, List.length_nil]; omega
  calc (pmEdges V C triples)[k]'(by rw [pmEdges_length]; omega)
      = ((pmAnchorEdges V C ++ pmVarEdges V C) ++ pmClauseEdges V C triples)[k]'(by
          simp only [List.length_append, pmAnchorEdges, List.length_cons, List.length_nil,
            pmVarEdges_length, pmClauseEdges_length]; omega) := rfl
    _ = (pmAnchorEdges V C ++ pmVarEdges V C)[k]'h1 := List.getElem_append_left h1
    _ = (pmAnchorEdges V C)[k]'h2 := List.getElem_append_left h2

theorem pmEdges_getElem_var (V C : ℕ) (triples : List ClauseTriple)
    (i k : ℕ) (hi : i < V) (hk : k < 6) :
    (pmEdges V C triples)[5 + 6 * i + k]'(by rw [pmEdges_length]; omega) =
      (pmVarGadgetEdges V C i)[k]'(by simp [pmVarGadgetEdges]; omega) := by
  have hlenA : (pmAnchorEdges V C).length = 5 := rfl
  have h1 : 5 + 6 * i + k < (pmAnchorEdges V C ++ pmVarEdges V C).length := by
    rw [List.length_append, hlenA, pmVarEdges_length]; omega
  have hge : (pmAnchorEdges V C).length ≤ 5 + 6 * i + k := by omega
  calc (pmEdges V C triples)[5 + 6 * i + k]'(by rw [pmEdges_length]; omega)
      = ((pmAnchorEdges V C ++ pmVarEdges V C) ++ pmClauseEdges V C triples)[5 + 6 * i + k]'(by
          rw [List.length_append, List.length_append, hlenA, pmVarEdges_length,
            pmClauseEdges_length]; omega) := rfl
    _ = (pmAnchorEdges V C ++ pmVarEdges V C)[5 + 6 * i + k]'h1 := List.getElem_append_left h1
    _ = (pmVarEdges V C)[5 + 6 * i + k - (pmAnchorEdges V C).length]'(by
          rw [pmVarEdges_length, hlenA]; omega) := List.getElem_append_right hge
    _ = (pmVarGadgetEdges V C i)[k]'(by simp [pmVarGadgetEdges]; omega) := by
          have hsub : 5 + 6 * i + k - (pmAnchorEdges V C).length = 6 * i + k := by omega
          simp only [hsub]
          unfold pmVarEdges
          have hlt : 6 * i + k < ((List.range V).flatMap (pmVarGadgetEdges V C)).length := by
            rw [flatMap_length_const _ _ 6 (fun _ _ => rfl), List.length_range]; omega
          rw [flatMap_getElem_const _ _ 6 (by omega) (fun _ _ => rfl) (6 * i + k) hlt]
          have hdiv : (6 * i + k) / 6 = i := by omega
          have hmod : (6 * i + k) % 6 = k := by omega
          simp [hdiv, hmod]

theorem pmEdges_getElem_clause (V C : ℕ) (triples : List ClauseTriple)
    (c k : ℕ) (hc : c < triples.length) (hk : k < 29) :
    (pmEdges V C triples)[5 + 6 * V + 29 * c + k]'(by rw [pmEdges_length]; omega) =
      (pmClauseGadgetEdges V C (triples[c], c))[k]'(by simp [pmClauseGadgetEdges]; omega) := by
  have hlenAV : (pmAnchorEdges V C ++ pmVarEdges V C).length = 5 + 6 * V := by
    simp only [List.length_append, pmAnchorEdges, List.length_cons, List.length_nil,
      pmVarEdges_length]
  have hge : (pmAnchorEdges V C ++ pmVarEdges V C).length ≤ 5 + 6 * V + 29 * c + k := by omega
  calc (pmEdges V C triples)[5 + 6 * V + 29 * c + k]'(by rw [pmEdges_length]; omega)
      = ((pmAnchorEdges V C ++ pmVarEdges V C) ++
          pmClauseEdges V C triples)[5 + 6 * V + 29 * c + k]'(by
          rw [List.length_append, hlenAV, pmClauseEdges_length]; omega) := rfl
    _ = (pmClauseEdges V C triples)[5 + 6 * V + 29 * c + k -
          (pmAnchorEdges V C ++ pmVarEdges V C).length]'(by
          rw [pmClauseEdges_length, hlenAV]; omega) := List.getElem_append_right hge
    _ = (pmClauseGadgetEdges V C (triples[c], c))[k]'(by simp [pmClauseGadgetEdges]; omega) := by
          have hsub : 5 + 6 * V + 29 * c + k -
              (pmAnchorEdges V C ++ pmVarEdges V C).length = 29 * c + k := by omega
          simp only [hsub]
          unfold pmClauseEdges
          have hlt : 29 * c + k < (triples.zipIdx.flatMap (pmClauseGadgetEdges V C)).length := by
            rw [flatMap_length_const _ _ 29 (fun _ _ => rfl), List.length_zipIdx]; omega
          rw [flatMap_getElem_const _ _ 29 (by omega) (fun _ _ => rfl) (29 * c + k) hlt]
          have hdiv : (29 * c + k) / 29 = c := by omega
          have hmod : (29 * c + k) % 29 = k := by omega
          have hzip : triples.zipIdx[c]'(by simp [hc]) = (triples[c], c) := by
            simp [List.getElem_zipIdx]
          simp [hdiv, hmod, hzip]

/-- Well-formedness hypothesis on padded clause triples: length `C` and variable indices `< V`. -/
structure TriplesWF (V C : ℕ) (triples : List ClauseTriple) : Prop where
  /-- Exact clause count `C`. -/
  len : triples.length = C
  /-- All three literal variable indices in every clause lie below `V`. -/
  bounds : ∀ c (hc : c < triples.length),
    (triples[c]).1.1 < V ∧ (triples[c]).2.1.1 < V ∧ (triples[c]).2.2.1 < V

theorem triplesWF_of_valid {φ : CNF ℕ} (hvalid : validThreeCNF φ = true) :
    TriplesWF φ.vars.length φ.length (clauseTriples φ) where
  len := clauseTriples_length φ
  bounds c hc := by
    have hc' : c < φ.length := by simpa [clauseTriples_length] using hc
    have hmem : φ[c] ∈ φ := List.getElem_mem hc'
    have ⟨hpos, hle⟩ := (validThreeCNF_eq_true_iff φ).1 hvalid φ[c] hmem
    simpa [clauseTriples] using padClause3_bounds hmem hpos hle

private lemma pmEdges_var_decomp {V C : ℕ} {triples : List ClauseTriple}
    {idx : ℕ} (hidx : idx < (pmEdges V C triples).length) (hge : ¬ idx < 5)
    (hlt : idx < 5 + 6 * V) :
    ∃ i, ∃ _ : i < V, ∃ k, ∃ hk : k < 6, idx = 5 + 6 * i + k ∧
      (pmEdges V C triples)[idx]'hidx = (pmVarGadgetEdges V C i)[k]'(by simp; omega) := by
  refine ⟨(idx - 5) / 6, by omega, (idx - 5) % 6, by omega, by omega, ?_⟩
  have hEq : 5 + 6 * ((idx - 5) / 6) + (idx - 5) % 6 = idx := by omega
  simpa [hEq] using pmEdges_getElem_var V C triples ((idx - 5) / 6) ((idx - 5) % 6)
    (by omega) (by omega)

private lemma pmEdges_clause_decomp {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {idx : ℕ} (hidx : idx < (pmEdges V C triples).length)
    (hge : ¬ idx < 5 + 6 * V) :
    ∃ c, ∃ hc : c < triples.length, ∃ k, ∃ hk : k < 29, c < C ∧ idx = 5 + 6 * V + 29 * c + k ∧
      (pmEdges V C triples)[idx]'hidx =
        (pmClauseGadgetEdges V C (triples[c]'hc, c))[k]'(by simp; omega) := by
  have hlen : (pmEdges V C triples).length = 5 + 6 * V + 29 * C := by
    rw [pmEdges_length, hWF.len]
  have hc : (idx - (5 + 6 * V)) / 29 < triples.length := by rw [hWF.len]; omega
  refine ⟨(idx - (5 + 6 * V)) / 29, hc, (idx - (5 + 6 * V)) % 29, by omega, by omega, by omega, ?_⟩
  have hEq : 5 + 6 * V + 29 * ((idx - (5 + 6 * V)) / 29) + (idx - (5 + 6 * V)) % 29 = idx := by
    omega
  simpa [hEq] using pmEdges_getElem_clause V C triples ((idx - (5 + 6 * V)) / 29)
    ((idx - (5 + 6 * V)) % 29) hc (by omega)

/-- Every edge of `pmBuildInst V C triples` has in-bounds endpoints. -/
theorem pmBuildInst_wellFormed {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) :
    (pmBuildInst V C triples).WellFormed := by
  intro e he
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 he
  have hidx' : idx < (pmEdges V C triples).length := hidx
  change ((pmEdges V C triples)[idx]'hidx').1 < 4 + 2 * V + 12 * C ∧
    ((pmEdges V C triples)[idx]'hidx').2.1 < 3 + 3 * V + 12 * C
  by_cases h1 : idx < 5
  · rw [pmEdges_getElem_anchor V C triples idx h1]
    interval_cases idx <;> simp <;> omega
  · by_cases h2 : idx < 5 + 6 * V
    · obtain ⟨i, hi, k, hk, _, hEq⟩ := pmEdges_var_decomp hidx' h1 h2
      rw [hEq]
      interval_cases k <;> simp <;> omega
    · obtain ⟨c, hc, k, hk, hcC, _, hEq⟩ := pmEdges_clause_decomp hWF hidx' h2
      rw [hEq]
      have ⟨hv0, hv1, hv2⟩ := hWF.bounds c hc
      interval_cases k <;> dsimp
      all_goals try (dsimp only [pmLitEdge]; split_ifs <;> dsimp only <;> omega)
      all_goals omega

/-! ### Explicit left-inverses for `Simple` and `StrictPrefs` (linear-time, zero blowup) -/

private def pmInvUR_var (V C i rem rU : ℕ) : ℕ :=
  if rem = 0 then
    if rU = 3 * C + 3 then 5 + 6 * i + 1
    else if rU = 2 then 5 + 6 * i + 2
    else if rU = 1 then 5 + 6 * i + 3
    else
      let m := 3 * C + 2 - rU
      5 + 6 * V + 29 * (m / 3) + 17 + 4 * (m % 3) + 3
  else
    if rU = 2 then 5 + 6 * i + 4 else 5 + 6 * i + 5

private def pmInvUR_clause (V c rem rU : ℕ) : ℕ :=
  let base := 5 + 6 * V + 29 * c
  match rem with
  | 0 => if rU = 1 then base + 0 else if rU = 3 then base + 1 else base + 2
  | 1 => if rU = 3 then base + 3 else if rU = 1 then base + 4 else base + 14
  | 2 => if rU = 2 then base + 5 else base + 6
  | 3 => if rU = 1 then base + 7 else if rU = 3 then base + 8 else base + 9
  | 4 => if rU = 3 then base + 10 else if rU = 1 then base + 11 else base + 15
  | 5 => if rU = 2 then base + 12 else base + 13
  | 6 => base + 17
  | 7 => if rU = 3 then base + 18 else if rU = 1 then base + 19 else base + 20
  | 8 => base + 21
  | 9 => if rU = 3 then base + 22 else if rU = 1 then base + 23 else base + 24
  | 10 => if rU = 1 then base + 16 else base + 25
  | _ => if rU = 3 then base + 26 else if rU = 1 then base + 27 else base + 28

/-- Explicit inverse recovering edge index from `(u, rU)`. -/
private def pmInvUR (V C : ℕ) (u rU : ℕ) : ℕ :=
  if u = 0 then 0
  else if u = 1 then
    if rU = V + 2 then 1 else 5 + 6 * (V + 1 - rU)
  else if u = 2 then 2
  else if u = 3 then
    if rU = 2 then 3 else 4
  else if u < 4 + 2 * V then
    pmInvUR_var V C ((u - 4) / 2) ((u - 4) % 2) rU
  else
    pmInvUR_clause V ((u - (4 + 2 * V)) / 12) ((u - (4 + 2 * V)) % 12) rU

private lemma pmInvUR_of_var {V C u rU : ℕ} (hlo : 4 ≤ u) (hhi : u < 4 + 2 * V) :
    pmInvUR V C u rU = pmInvUR_var V C ((u - 4) / 2) ((u - 4) % 2) rU := by
  unfold pmInvUR
  simp only [show ¬(u = 0) by omega, show ¬(u = 1) by omega, show ¬(u = 2) by omega,
    show ¬(u = 3) by omega, hhi, ↓reduceIte]

private lemma pmInvUR_of_clause {V C u rU : ℕ} (hge : 4 + 2 * V ≤ u) :
    pmInvUR V C u rU = pmInvUR_clause V ((u - (4 + 2 * V)) / 12) ((u - (4 + 2 * V)) % 12) rU := by
  unfold pmInvUR
  simp only [show ¬(u = 0) by omega, show ¬(u = 1) by omega, show ¬(u = 2) by omega,
    show ¬(u = 3) by omega, show ¬(u < 4 + 2 * V) by omega, ↓reduceIte]

private def pmInvWR_var (V C i rem rW : ℕ) : ℕ :=
  match rem with
  | 0 =>
    if rW = 3 * C + 4 then 5 + 6 * i + 0
    else if rW = 1 then 5 + 6 * i + 1
    else if rW = 3 * C + 3 then 5 + 6 * i + 5
    else
      let m := 3 * C + 2 - rW
      5 + 6 * V + 29 * (m / 3) + 17 + 4 * (m % 3) + 3
  | 1 => if rW = 2 then 5 + 6 * i + 2 else 5 + 6 * i + 4
  | _ => 5 + 6 * i + 3

private def pmInvWR_clause (V c rem rW : ℕ) : ℕ :=
  let base := 5 + 6 * V + 29 * c
  match rem with
  | 0 => if rW = 2 then base + 4 else base + 6
  | 1 => if rW = 1 then base + 2 else base + 3
  | 2 => if rW = 1 then base + 1 else if rW = 3 then base + 5 else base + 7
  | 3 => if rW = 2 then base + 11 else base + 13
  | 4 => if rW = 1 then base + 9 else base + 10
  | 5 => if rW = 1 then base + 8 else if rW = 3 then base + 12 else base + 16
  | 6 => if rW = 1 then base + 17 else if rW = 3 then base + 18 else base + 20
  | 7 => if rW = 1 then base + 14 else base + 19
  | 8 => if rW = 1 then base + 21 else if rW = 3 then base + 22 else base + 24
  | 9 => if rW = 1 then base + 15 else base + 23
  | 10 => if rW = 1 then base + 25 else if rW = 3 then base + 26 else base + 28
  | _ => base + 27

/-- Explicit inverse recovering edge index from `(w, rW)`. -/
private def pmInvWR (V C : ℕ) (w rW : ℕ) : ℕ :=
  if w = 0 then
    if rW = 1 then 0 else 1
  else if w = 1 then
    if rW = 1 then 2
    else if rW = C + 2 then 3
    else 5 + 6 * V + 29 * (C + 1 - rW)
  else if w = 2 then 4
  else if w < 3 + 3 * V then
    pmInvWR_var V C ((w - 3) / 3) ((w - 3) % 3) rW
  else
    pmInvWR_clause V ((w - (3 + 3 * V)) / 12) ((w - (3 + 3 * V)) % 12) rW

private lemma pmInvWR_of_var {V C w rW : ℕ} (hlo : 3 ≤ w) (hhi : w < 3 + 3 * V) :
    pmInvWR V C w rW = pmInvWR_var V C ((w - 3) / 3) ((w - 3) % 3) rW := by
  unfold pmInvWR
  simp only [show ¬(w = 0) by omega, show ¬(w = 1) by omega, show ¬(w = 2) by omega,
    hhi, ↓reduceIte]

private lemma pmInvWR_of_clause {V C w rW : ℕ} (hge : 3 + 3 * V ≤ w) :
    pmInvWR V C w rW = pmInvWR_clause V ((w - (3 + 3 * V)) / 12) ((w - (3 + 3 * V)) % 12) rW := by
  unfold pmInvWR
  simp only [show ¬(w = 0) by omega, show ¬(w = 1) by omega, show ¬(w = 2) by omega,
    show ¬(w < 3 + 3 * V) by omega, ↓reduceIte]

private def pmInvUW_var (V i remU w : ℕ) : ℕ :=
  if remU = 0 then
    if w < 3 + 3 * V then
      match (w - 3) % 3 with
      | 0 => 5 + 6 * i + 1
      | 1 => 5 + 6 * i + 2
      | _ => 5 + 6 * i + 3
    else
      let c := (w - (3 + 3 * V)) / 12
      let r := ((w - (3 + 3 * V)) % 12 - 6) / 2
      5 + 6 * V + 29 * c + 17 + 4 * r + 3
  else
    if (w - 3) % 3 = 1 then 5 + 6 * i + 4 else 5 + 6 * i + 5

private def pmInvUW_clause (V c remU w : ℕ) : ℕ :=
  let base := 5 + 6 * V + 29 * c
  if w = 1 then base + 0
  else if w < 3 + 3 * V then
    let r := (remU - 7) / 2
    base + 17 + 4 * r + 3
  else
    let remW := (w - (3 + 3 * V)) % 12
    match remU with
    | 0 => if remW = 2 then base + 1 else base + 2
    | 1 => if remW = 1 then base + 3 else if remW = 0 then base + 4 else base + 14
    | 2 => if remW = 2 then base + 5 else base + 6
    | 3 => if remW = 2 then base + 7 else if remW = 5 then base + 8 else base + 9
    | 4 => if remW = 4 then base + 10 else if remW = 3 then base + 11 else base + 15
    | 5 => if remW = 5 then base + 12 else base + 13
    | 6 => base + 17
    | 7 => if remW = 6 then base + 18 else base + 19
    | 8 => base + 21
    | 9 => if remW = 8 then base + 22 else base + 23
    | 10 => if remW = 5 then base + 16 else base + 25
    | _ => if remW = 10 then base + 26 else base + 27

/-- Explicit inverse recovering edge index from `(u, w)`. -/
private def pmInvUW (V : ℕ) (u w : ℕ) : ℕ :=
  if u = 0 then 0
  else if u = 1 then
    if w = 0 then 1 else 5 + 6 * ((w - 3) / 3)
  else if u = 2 then 2
  else if u = 3 then
    if w = 1 then 3 else 4
  else if u < 4 + 2 * V then
    pmInvUW_var V ((u - 4) / 2) ((u - 4) % 2) w
  else
    pmInvUW_clause V ((u - (4 + 2 * V)) / 12) ((u - (4 + 2 * V)) % 12) w

private lemma pmInvUW_of_var {V u w : ℕ} (hlo : 4 ≤ u) (hhi : u < 4 + 2 * V) :
    pmInvUW V u w = pmInvUW_var V ((u - 4) / 2) ((u - 4) % 2) w := by
  unfold pmInvUW
  simp only [show ¬(u = 0) by omega, show ¬(u = 1) by omega, show ¬(u = 2) by omega,
    show ¬(u = 3) by omega, hhi, ↓reduceIte]

private lemma pmInvUW_of_clause {V u w : ℕ} (hge : 4 + 2 * V ≤ u) :
    pmInvUW V u w = pmInvUW_clause V ((u - (4 + 2 * V)) / 12) ((u - (4 + 2 * V)) % 12) w := by
  unfold pmInvUW
  simp only [show ¬(u = 0) by omega, show ¬(u = 1) by omega, show ¬(u = 2) by omega,
    show ¬(u = 3) by omega, show ¬(u < 4 + 2 * V) by omega, ↓reduceIte]

private lemma pmInvUR_left {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (idx : ℕ) (hidx : idx < (pmEdges V C triples).length) :
    let e := (pmEdges V C triples)[idx]'hidx
    pmInvUR V C e.1 e.2.2.1 = idx := by
  dsimp only
  by_cases h1 : idx < 5
  · rw [pmEdges_getElem_anchor V C triples idx h1]
    interval_cases idx <;> simp [pmInvUR]
  · by_cases h2 : idx < 5 + 6 * V
    · obtain ⟨i, hi, k, hk, hidxEq, hEq⟩ := pmEdges_var_decomp hidx h1 h2
      rw [hEq]
      interval_cases k <;> dsimp
      · unfold pmInvUR
        simp only [show ¬(1 = 0) by omega, show ¬(V + 1 - i = V + 2) by omega, ↓reduceIte]; omega
      all_goals rw [pmInvUR_of_var (by omega) (by omega)]; unfold pmInvUR_var
      · simp only [show (4 + 2 * i - 4) % 2 = 0 by omega, ↓reduceIte]; omega
      · simp only [show (4 + 2 * i - 4) % 2 = 0 by omega, show ¬(2 = 3 * C + 3) by omega,
          ↓reduceIte]; omega
      · simp only [show (4 + 2 * i - 4) % 2 = 0 by omega, show ¬(1 = 3 * C + 3) by omega,
          show ¬(1 = 2) by omega, ↓reduceIte]; omega
      · simp only [show ¬((4 + 2 * i + 1 - 4) % 2 = 0) by omega, ↓reduceIte]; omega
      · simp only [show ¬((4 + 2 * i + 1 - 4) % 2 = 0) by omega, show ¬(1 = 2) by omega,
          ↓reduceIte]; omega
    · obtain ⟨c, hc, k, hk, hcC, hidxEq, hEq⟩ := pmEdges_clause_decomp hWF hidx h2
      rw [hEq]
      have ⟨hv0, hv1, hv2⟩ := hWF.bounds c hc
      have hlit : ∀ r < 3, ∀ lit : ℕ × Bool, lit.1 < V →
          pmInvUR V C (pmLitEdge V C c r lit).1 (pmLitEdge V C c r lit).2.2.1 =
            5 + 6 * V + 29 * c + 17 + 4 * r + 3 := by
        intro r hr lit hlv
        unfold pmLitEdge
        cases hpol : lit.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [pmInvUR_of_clause (by omega)]
          rw [show (4 + 2 * V + 12 * c + 7 + 2 * r - (4 + 2 * V)) / 12 = c by omega,
            show (4 + 2 * V + 12 * c + 7 + 2 * r - (4 + 2 * V)) % 12 = 7 + 2 * r by omega]
          interval_cases r <;> simp [pmInvUR_clause]
        · rw [pmInvUR_of_var (by omega) (by omega)]
          unfold pmInvUR_var
          simp only [show (4 + 2 * lit.1 - 4) % 2 = 0 by omega,
            show ¬(3 * C + 2 - (3 * c + r) = 3 * C + 3) by omega,
            show ¬(3 * C + 2 - (3 * c + r) = 2) by omega,
            show ¬(3 * C + 2 - (3 * c + r) = 1) by omega, ↓reduceIte]
          have hm : 3 * C + 2 - (3 * C + 2 - (3 * c + r)) = 3 * c + r := by omega
          rw [hm, show (3 * c + r) / 3 = c by omega, show (3 * c + r) % 3 = r by omega]
      have hcl : ∀ rem < 12, ∀ rU,
          pmInvUR V C (4 + 2 * V + 12 * c + rem) rU = pmInvUR_clause V c rem rU := by
        intro rem hrem rU
        rw [pmInvUR_of_clause (by omega),
          show (4 + 2 * V + 12 * c + rem - (4 + 2 * V)) / 12 = c by omega,
          show (4 + 2 * V + 12 * c + rem - (4 + 2 * V)) % 12 = rem by omega]
      have hcl0 : ∀ rU, pmInvUR V C (4 + 2 * V + 12 * c) rU = pmInvUR_clause V c 0 rU :=
        fun rU => by simpa using hcl 0 (by omega) rU
      interval_cases k <;> dsimp
      all_goals first
        | (rw [hcl0]; simp [pmInvUR_clause]; omega)
        | (rw [hcl _ (by omega)]; simp [pmInvUR_clause]; omega)
        | (rw [hlit 0 (by omega) _ hv0]; omega)
        | (rw [hlit 1 (by omega) _ hv1]; omega)
        | (rw [hlit 2 (by omega) _ hv2]; omega)

private lemma pmInvWR_left {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (idx : ℕ) (hidx : idx < (pmEdges V C triples).length) :
    let e := (pmEdges V C triples)[idx]'hidx
    pmInvWR V C e.2.1 e.2.2.2 = idx := by
  dsimp only
  by_cases h1 : idx < 5
  · rw [pmEdges_getElem_anchor V C triples idx h1]
    interval_cases idx <;> simp [pmInvWR]
  · by_cases h2 : idx < 5 + 6 * V
    · obtain ⟨i, hi, k, hk, hidxEq, hEq⟩ := pmEdges_var_decomp hidx h1 h2
      rw [hEq]
      interval_cases k <;> dsimp
      all_goals rw [pmInvWR_of_var (by omega) (by omega)]
      · rw [show (3 + 3 * i - 3) / 3 = i by omega, show (3 + 3 * i - 3) % 3 = 0 by omega]
        simp [pmInvWR_var]; omega
      · rw [show (3 + 3 * i - 3) / 3 = i by omega, show (3 + 3 * i - 3) % 3 = 0 by omega]
        unfold pmInvWR_var; simp only [show ¬(1 = 3 * C + 4) by omega, ↓reduceIte]; omega
      · rw [show (3 + 3 * i + 1 - 3) / 3 = i by omega, show (3 + 3 * i + 1 - 3) % 3 = 1 by omega]
        simp [pmInvWR_var]; omega
      · rw [show (3 + 3 * i + 2 - 3) / 3 = i by omega, show (3 + 3 * i + 2 - 3) % 3 = 2 by omega]
        simp [pmInvWR_var]; omega
      · rw [show (3 + 3 * i + 1 - 3) / 3 = i by omega, show (3 + 3 * i + 1 - 3) % 3 = 1 by omega]
        simp [pmInvWR_var]; omega
      · rw [show (3 + 3 * i - 3) / 3 = i by omega, show (3 + 3 * i - 3) % 3 = 0 by omega]
        unfold pmInvWR_var
        simp only [show ¬(3 * C + 3 = 3 * C + 4) by omega, show ¬(3 * C + 3 = 1) by omega,
          ↓reduceIte]; omega
    · obtain ⟨c, hc, k, hk, hcC, hidxEq, hEq⟩ := pmEdges_clause_decomp hWF hidx h2
      rw [hEq]
      have ⟨hv0, hv1, hv2⟩ := hWF.bounds c hc
      have hlit : ∀ r < 3, ∀ lit : ℕ × Bool, lit.1 < V →
          pmInvWR V C (pmLitEdge V C c r lit).2.1 (pmLitEdge V C c r lit).2.2.2 =
            5 + 6 * V + 29 * c + 17 + 4 * r + 3 := by
        intro r hr lit hlv
        unfold pmLitEdge
        cases hpol : lit.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [pmInvWR_of_var (by omega) (by omega),
            show (3 + 3 * lit.1 - 3) / 3 = lit.1 by omega,
            show (3 + 3 * lit.1 - 3) % 3 = 0 by omega]
          unfold pmInvWR_var
          simp only [show ¬(3 * C + 2 - (3 * c + r) = 3 * C + 4) by omega,
            show ¬(3 * C + 2 - (3 * c + r) = 1) by omega,
            show ¬(3 * C + 2 - (3 * c + r) = 3 * C + 3) by omega, ↓reduceIte]
          have hm : 3 * C + 2 - (3 * C + 2 - (3 * c + r)) = 3 * c + r := by omega
          rw [hm, show (3 * c + r) / 3 = c by omega, show (3 * c + r) % 3 = r by omega]
        · rw [pmInvWR_of_clause (by omega),
            show (3 + 3 * V + 12 * c + 6 + 2 * r - (3 + 3 * V)) / 12 = c by omega,
            show (3 + 3 * V + 12 * c + 6 + 2 * r - (3 + 3 * V)) % 12 = 6 + 2 * r by omega]
          interval_cases r <;> simp [pmInvWR_clause]
      have hcl : ∀ rem < 12, ∀ rW,
          pmInvWR V C (3 + 3 * V + 12 * c + rem) rW = pmInvWR_clause V c rem rW := by
        intro rem hrem rW
        rw [pmInvWR_of_clause (by omega),
          show (3 + 3 * V + 12 * c + rem - (3 + 3 * V)) / 12 = c by omega,
          show (3 + 3 * V + 12 * c + rem - (3 + 3 * V)) % 12 = rem by omega]
      have hcl0 : ∀ rW, pmInvWR V C (3 + 3 * V + 12 * c) rW = pmInvWR_clause V c 0 rW :=
        fun rW => by simpa using hcl 0 (by omega) rW
      interval_cases k <;> dsimp
      · unfold pmInvWR
        simp only [show ¬(1 = 0) by omega, show ¬(C + 1 - c = 1) by omega,
          show ¬(C + 1 - c = C + 2) by omega, ↓reduceIte]; omega
      all_goals first
        | (rw [hcl0]; simp [pmInvWR_clause]; omega)
        | (rw [hcl _ (by omega)]; simp [pmInvWR_clause]; omega)
        | (rw [hlit 0 (by omega) _ hv0]; omega)
        | (rw [hlit 1 (by omega) _ hv1]; omega)
        | (rw [hlit 2 (by omega) _ hv2]; omega)

private lemma pmInvUW_left {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (idx : ℕ) (hidx : idx < (pmEdges V C triples).length) :
    let e := (pmEdges V C triples)[idx]'hidx
    pmInvUW V e.1 e.2.1 = idx := by
  dsimp only
  by_cases h1 : idx < 5
  · rw [pmEdges_getElem_anchor V C triples idx h1]
    interval_cases idx <;> simp [pmInvUW]
  · by_cases h2 : idx < 5 + 6 * V
    · obtain ⟨i, hi, k, hk, hidxEq, hEq⟩ := pmEdges_var_decomp hidx h1 h2
      rw [hEq]
      interval_cases k <;> dsimp
      · unfold pmInvUW
        simp only [show ¬(1 = 0) by omega, show ¬(3 + 3 * i = 0) by omega, ↓reduceIte]; omega
      all_goals rw [pmInvUW_of_var (by omega) (by omega)]; unfold pmInvUW_var
      · simp only [show (4 + 2 * i - 4) % 2 = 0 by omega, show 3 + 3 * i < 3 + 3 * V by omega,
          show (3 + 3 * i - 3) % 3 = 0 by omega, ↓reduceIte]; omega
      · simp only [show (4 + 2 * i - 4) % 2 = 0 by omega, show 3 + 3 * i + 1 < 3 + 3 * V by omega,
          show (3 + 3 * i + 1 - 3) % 3 = 1 by omega, ↓reduceIte]; omega
      · simp only [show (4 + 2 * i - 4) % 2 = 0 by omega, show 3 + 3 * i + 2 < 3 + 3 * V by omega,
          show (3 + 3 * i + 2 - 3) % 3 = 2 by omega, ↓reduceIte]; omega
      · simp only [show ¬((4 + 2 * i + 1 - 4) % 2 = 0) by omega,
          show (3 + 3 * i + 1 - 3) % 3 = 1 by omega, ↓reduceIte]; omega
      · simp only [show ¬((4 + 2 * i + 1 - 4) % 2 = 0) by omega,
          show ¬((3 + 3 * i - 3) % 3 = 1) by omega, ↓reduceIte]; omega
    · obtain ⟨c, hc, k, hk, hcC, hidxEq, hEq⟩ := pmEdges_clause_decomp hWF hidx h2
      rw [hEq]
      have ⟨hv0, hv1, hv2⟩ := hWF.bounds c hc
      have hlit : ∀ r < 3, ∀ lit : ℕ × Bool, lit.1 < V →
          pmInvUW V (pmLitEdge V C c r lit).1 (pmLitEdge V C c r lit).2.1 =
            5 + 6 * V + 29 * c + 17 + 4 * r + 3 := by
        intro r hr lit hlv
        unfold pmLitEdge
        cases hpol : lit.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [pmInvUW_of_clause (by omega),
            show (4 + 2 * V + 12 * c + 7 + 2 * r - (4 + 2 * V)) / 12 = c by omega,
            show (4 + 2 * V + 12 * c + 7 + 2 * r - (4 + 2 * V)) % 12 = 7 + 2 * r by omega]
          unfold pmInvUW_clause
          simp only [show ¬(3 + 3 * lit.1 = 1) by omega,
            show 3 + 3 * lit.1 < 3 + 3 * V by omega, ↓reduceIte]
          rw [show (7 + 2 * r - 7) / 2 = r by omega]
        · rw [pmInvUW_of_var (by omega) (by omega)]
          unfold pmInvUW_var
          simp only [show (4 + 2 * lit.1 - 4) % 2 = 0 by omega,
            show ¬(3 + 3 * V + 12 * c + 6 + 2 * r < 3 + 3 * V) by omega, ↓reduceIte]
          rw [show (3 + 3 * V + 12 * c + 6 + 2 * r - (3 + 3 * V)) / 12 = c by omega,
            show ((3 + 3 * V + 12 * c + 6 + 2 * r - (3 + 3 * V)) % 12 - 6) / 2 = r by omega]
      have hcl : ∀ remU < 12, ∀ remW < 12,
          pmInvUW V (4 + 2 * V + 12 * c + remU) (3 + 3 * V + 12 * c + remW) =
            let base := 5 + 6 * V + 29 * c
            match remU with
            | 0 => if remW = 2 then base + 1 else base + 2
            | 1 => if remW = 1 then base + 3 else if remW = 0 then base + 4 else base + 14
            | 2 => if remW = 2 then base + 5 else base + 6
            | 3 => if remW = 2 then base + 7 else if remW = 5 then base + 8 else base + 9
            | 4 => if remW = 4 then base + 10 else if remW = 3 then base + 11 else base + 15
            | 5 => if remW = 5 then base + 12 else base + 13
            | 6 => base + 17
            | 7 => if remW = 6 then base + 18 else base + 19
            | 8 => base + 21
            | 9 => if remW = 8 then base + 22 else base + 23
            | 10 => if remW = 5 then base + 16 else base + 25
            | _ => if remW = 10 then base + 26 else base + 27 := by
        intro remU hU remW hW
        rw [pmInvUW_of_clause (by omega),
          show (4 + 2 * V + 12 * c + remU - (4 + 2 * V)) / 12 = c by omega,
          show (4 + 2 * V + 12 * c + remU - (4 + 2 * V)) % 12 = remU by omega]
        unfold pmInvUW_clause
        simp only [show ¬(3 + 3 * V + 12 * c + remW = 1) by omega,
          show ¬(3 + 3 * V + 12 * c + remW < 3 + 3 * V) by omega,
          show (3 + 3 * V + 12 * c + remW - (3 + 3 * V)) % 12 = remW by omega, ↓reduceIte]
      interval_cases k <;> dsimp
      · rw [pmInvUW_of_clause (by omega),
          show (4 + 2 * V + 12 * c - (4 + 2 * V)) / 12 = c by omega,
          show (4 + 2 * V + 12 * c - (4 + 2 * V)) % 12 = 0 by omega]
        simp [pmInvUW_clause]; omega
      all_goals first
        | (rw [hcl _ (by omega) _ (by omega)]; simp; omega)
        | (rw [← Nat.add_zero (4 + 2 * V + 12 * c), hcl 0 (by omega) _ (by omega)]; simp; omega)
        | (rw [← Nat.add_zero (3 + 3 * V + 12 * c), hcl _ (by omega) 0 (by omega)]; simp; omega)
        | (rw [hlit 0 (by omega) _ hv0]; omega)
        | (rw [hlit 1 (by omega) _ hv1]; omega)
        | (rw [hlit 2 (by omega) _ hv2]; omega)

/-- Every well-formed `pmBuildPM0110` instance satisfies all `PM0110Instance.Valid` conditions. -/
theorem pmBuildPM0110_valid {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) :
    (pmBuildPM0110 V C triples).Valid := by
  have hlen : (pmEdges V C triples).length = 5 + 6 * V + 29 * C := by
    rw [pmEdges_length, hWF.len]
  have h0lt : 0 < (pmEdges V C triples).length := by omega
  have h1lt : 1 < (pmEdges V C triples).length := by omega
  have h0e : (pmEdges V C triples)[0]'h0lt = (0, 0, 1, 1) :=
    pmEdges_getElem_anchor V C triples 0 (by omega)
  have h1e : (pmEdges V C triples)[1]'h1lt = (1, 0, V + 2, 2) :=
    pmEdges_getElem_anchor V C triples 1 (by omega)
  refine
    { simple := ?_
      strict := ?_
      hx := by change 0 < 4 + 2 * V + 12 * C; omega
      hy := by change 0 < 3 + 3 * V + 12 * C; omega
      hz := by change 1 < 4 + 2 * V + 12 * C; omega
      ht := by change 2 < 4 + 2 * V + 12 * C; omega
      x_ne_z := by change 0 ≠ 1; decide
      t_ne_x := by change 2 ≠ 0; decide
      exists_xy := ⟨⟨⟨0, h0lt⟩, by simp [pmBuildPM0110, pmBuildInst, h0e]⟩,
        by simp [pmBuildPM0110, pmBuildInst, h0e],
        by simp [pmBuildPM0110, pmBuildInst, h0e]⟩
      exists_zy := ⟨⟨⟨1, h1lt⟩, by simp [pmBuildPM0110, pmBuildInst, h1e]; omega⟩,
        by simp [pmBuildPM0110, pmBuildInst, h1e],
        by simp [pmBuildPM0110, pmBuildInst, h1e]⟩
      x_leaf := ?_
      y_deg2 := ?_
      y_prefers_z := ?_
      z_prefers_y := ?_ }
  · intro e₁ e₂ hu hw
    have he₁ : e₁.1.1 < (pmEdges V C triples).length := e₁.1.2
    have he₂ : e₂.1.1 < (pmEdges V C triples).length := e₂.1.2
    have hu' : ((pmEdges V C triples)[e₁.1.1]'he₁).1 = ((pmEdges V C triples)[e₂.1.1]'he₂).1 :=
      congrArg Fin.val hu
    have hw' : ((pmEdges V C triples)[e₁.1.1]'he₁).2.1 =
        ((pmEdges V C triples)[e₂.1.1]'he₂).2.1 :=
      congrArg Fin.val hw
    have hinv : e₁.1.1 = e₂.1.1 := by
      have hL := pmInvUW_left hWF e₁.1.1 he₁
      have hR := pmInvUW_left hWF e₂.1.1 he₂
      dsimp only at hL hR
      rw [← hL, ← hR, hu', hw']
    exact Subtype.ext (Fin.ext hinv)
  · refine ⟨?_, ?_⟩
    · intro e₁ e₂ hne hu hv
      have he₁ : e₁.1.1 < (pmEdges V C triples).length := e₁.1.2
      have he₂ : e₂.1.1 < (pmEdges V C triples).length := e₂.1.2
      have hu' : ((pmEdges V C triples)[e₁.1.1]'he₁).1 = ((pmEdges V C triples)[e₂.1.1]'he₂).1 :=
        congrArg Fin.val hu
      have hv' : ((pmEdges V C triples)[e₁.1.1]'he₁).2.2.1 =
          ((pmEdges V C triples)[e₂.1.1]'he₂).2.2.1 := by
        change (((pmEdges V C triples)[e₁.1.1]'he₁).2.2.1 : ℝ) =
          (((pmEdges V C triples)[e₂.1.1]'he₂).2.2.1 : ℝ) at hv
        exact Nat.cast_injective hv
      have hinv : e₁.1.1 = e₂.1.1 := by
        have hL := pmInvUR_left hWF e₁.1.1 he₁
        have hR := pmInvUR_left hWF e₂.1.1 he₂
        dsimp only at hL hR
        rw [← hL, ← hR, hu', hv']
      exact hne (Subtype.ext (Fin.ext hinv))
    · intro e₁ e₂ hne hw hv
      have he₁ : e₁.1.1 < (pmEdges V C triples).length := e₁.1.2
      have he₂ : e₂.1.1 < (pmEdges V C triples).length := e₂.1.2
      have hw' : ((pmEdges V C triples)[e₁.1.1]'he₁).2.1 =
          ((pmEdges V C triples)[e₂.1.1]'he₂).2.1 :=
        congrArg Fin.val hw
      have hv' : ((pmEdges V C triples)[e₁.1.1]'he₁).2.2.2 =
          ((pmEdges V C triples)[e₂.1.1]'he₂).2.2.2 := by
        change (((pmEdges V C triples)[e₁.1.1]'he₁).2.2.2 : ℝ) =
          (((pmEdges V C triples)[e₂.1.1]'he₂).2.2.2 : ℝ) at hv
        exact Nat.cast_injective hv
      have hinv : e₁.1.1 = e₂.1.1 := by
        have hL := pmInvWR_left hWF e₁.1.1 he₁
        have hR := pmInvWR_left hWF e₂.1.1 he₂
        dsimp only at hL hR
        rw [← hL, ← hR, hw', hv']
      exact hne (Subtype.ext (Fin.ext hinv))
  · intro e hu
    have he : e.1.1 < (pmEdges V C triples).length := e.1.2
    have hu' : ((pmEdges V C triples)[e.1.1]'he).1 = 0 := congrArg Fin.val hu
    have hL := pmInvUR_left hWF e.1.1 he
    dsimp only at hL
    rw [hu'] at hL
    have he0 : e.1.1 = 0 := by simpa [pmInvUR] using hL.symm
    apply Fin.ext
    change ((pmEdges V C triples)[e.1.1]'he).2.1 = 0
    simp [he0, h0e]
  · intro e hw
    have he : e.1.1 < (pmEdges V C triples).length := e.1.2
    have hw' : ((pmEdges V C triples)[e.1.1]'he).2.1 = 0 := congrArg Fin.val hw
    have hL := pmInvWR_left hWF e.1.1 he
    dsimp only at hL
    rw [hw'] at hL
    unfold pmInvWR at hL
    simp only [↓reduceIte] at hL
    split_ifs at hL with hr
    · right
      apply Fin.ext
      change ((pmEdges V C triples)[e.1.1]'he).1 = 0
      simp [← hL, h0e]
    · left
      apply Fin.ext
      change ((pmEdges V C triples)[e.1.1]'he).1 = 1
      simp [← hL, h1e]
  · intro e₁ e₂ hu1 hw1 hu2 hw2
    have he₁ : e₁.1.1 < (pmEdges V C triples).length := e₁.1.2
    have he₂ : e₂.1.1 < (pmEdges V C triples).length := e₂.1.2
    have h1 : e₁.1.1 = 0 := by
      have hL := pmInvUW_left hWF e₁.1.1 he₁
      dsimp only at hL
      have hu1' : ((pmEdges V C triples)[e₁.1.1]'he₁).1 = 0 := congrArg Fin.val hu1
      rw [hu1'] at hL; simpa [pmInvUW] using hL.symm
    have h2 : e₂.1.1 = 1 := by
      have hL := pmInvUW_left hWF e₂.1.1 he₂
      dsimp only at hL
      have hu2' : ((pmEdges V C triples)[e₂.1.1]'he₂).1 = 1 := congrArg Fin.val hu2
      have hw2' : ((pmEdges V C triples)[e₂.1.1]'he₂).2.1 = 0 := congrArg Fin.val hw2
      rw [hu2', hw2'] at hL; simpa [pmInvUW] using hL.symm
    change (((pmEdges V C triples)[e₁.1.1]'he₁).2.2.2 : ℝ) <
      (((pmEdges V C triples)[e₂.1.1]'he₂).2.2.2 : ℝ)
    simp [h1, h2, h0e, h1e]
  · intro e₁ e₂ hu1 hne1 hu2 hw2
    have he₁ : e₁.1.1 < (pmEdges V C triples).length := e₁.1.2
    have he₂ : e₂.1.1 < (pmEdges V C triples).length := e₂.1.2
    have h2 : e₂.1.1 = 1 := by
      have hL := pmInvUW_left hWF e₂.1.1 he₂
      dsimp only at hL
      have hu2' : ((pmEdges V C triples)[e₂.1.1]'he₂).1 = 1 := congrArg Fin.val hu2
      have hw2' : ((pmEdges V C triples)[e₂.1.1]'he₂).2.1 = 0 := congrArg Fin.val hw2
      rw [hu2', hw2'] at hL; simpa [pmInvUW] using hL.symm
    have hu1' : ((pmEdges V C triples)[e₁.1.1]'he₁).1 = 1 := congrArg Fin.val hu1
    have hw1' : ((pmEdges V C triples)[e₁.1.1]'he₁).2.1 ≠ 0 := fun h => hne1 (Fin.ext h)
    have hL := pmInvUW_left hWF e₁.1.1 he₁
    dsimp only at hL
    rw [hu1'] at hL
    simp only [pmInvUW, show (1 : ℕ) ≠ 0 by decide, hw1', ↓reduceIte] at hL
    let i := (((pmEdges V C triples)[e₁.1.1]'he₁).2.1 - 3) / 3
    have he1 : e₁.1.1 = 5 + 6 * i := hL.symm
    have hi : i < V := by
      have h1' : e₁.1.1 < 5 + 6 * V := by
        by_contra hge
        obtain ⟨c, hc, k, hk, _, _, hEq⟩ := pmEdges_clause_decomp hWF he₁ hge
        rw [hEq] at hu1'
        interval_cases k <;> dsimp [pmLitEdge] at hu1'
        all_goals try (split_ifs at hu1' <;> dsimp only at hu1' <;> omega)
        all_goals omega
      omega
    have he1Val : (pmEdges V C triples)[e₁.1.1]'he₁ = (1, 3 + 3 * i, V + 1 - i, 3 * C + 4) := by
      simpa [he1, pmVarGadgetEdges] using pmEdges_getElem_var V C triples i 0 hi (by omega)
    change (((pmEdges V C triples)[e₁.1.1]'he₁).2.2.1 : ℝ) <
      (((pmEdges V C triples)[e₂.1.1]'he₂).2.2.1 : ℝ)
    simp only [he1Val, h2, h1e]
    exact_mod_cast (show V + 1 - i < V + 2 by omega)

/-! ### Polynomial-time computability of `threeSatToPM0110` -/

private abbrev encTriple : ClauseTriple ↪ List Bool :=
  encPair (encPair encUnary encBool)
    (encPair (encPair encUnary encBool) (encPair encUnary encBool))

private theorem computableInPolyTime_validThreeCNF :
    ComputableInPolyTime validThreeCNF encCNF encBool := by
  unfold validThreeCNF
  have htest : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ => decide (0 < p.2.length) && decide (p.2.length ≤ 3))
      (encPair encCNF (encList (encPair encNat encBool))) encBool := by
    have hlen : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.length)
        (encPair encCNF (encList (encPair encNat encBool))) encUnary :=
      SAT.computableInPolyTime_clause_length (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hlenB : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.length)
        (encPair encCNF (encList (encPair encNat encBool))) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' hlen
    have hgt : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (0 < p.2.length))
        (encPair encCNF (encList (encPair encNat encBool))) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hlenB
    have hle : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (p.2.length ≤ 3))
        (encPair encCNF (encList (encPair encNat encBool))) encBool :=
      ComputableInPolyTime.binary_le' hlenB (ComputableInPolyTime.const 3)
    have hite := ComputableInPolyTime.ite' hgt hle (ComputableInPolyTime.const false)
    have heq : (fun p : CNF ℕ × Clause ℕ =>
        if decide (0 < p.2.length) = true then decide (p.2.length ≤ 3) else false) =
        (fun p : CNF ℕ × Clause ℕ => decide (0 < p.2.length) && decide (p.2.length ≤ 3)) := by
      funext p; cases decide (0 < p.2.length) <;> simp
    rwa [heq] at hite
  exact ComputableInPolyTime.allWith htest ComputableInPolyTime.id' ComputableInPolyTime.id'

private theorem computableInPolyTime_clauseTriples :
    ComputableInPolyTime clauseTriples encCNF (encList encTriple) := by
  unfold clauseTriples
  apply ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
  unfold padClause3
  let encLit := encPair encNat encBool
  let encDom := encPair encCNF (encList encLit)
  have hvars : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.1.vars)
      encDom (encList encNat) :=
    SAT.computableInPolyTime_vars.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
  have hc : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.2) encDom (encList encLit) :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hc1 : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.2.tail) encDom (encList encLit) :=
    (ComputableInPolyTime.listTail encLit).comp' hc
  have hc2 : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.2.tail.tail)
      encDom (encList encLit) :=
    (ComputableInPolyTime.listTail encLit).comp' hc1
  have hl0 : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.2.headD (0, false))
      encDom encLit :=
    ComputableInPolyTime.listHeadDWithInput hc (ComputableInPolyTime.const (0, false))
  have hl1 : ComputableInPolyTime
      (fun q : CNF ℕ × Clause ℕ => q.2.tail.headD (q.2.headD (0, false))) encDom encLit :=
    ComputableInPolyTime.listHeadDWithInput hc1 hl0
  have hl2 : ComputableInPolyTime
      (fun q : CNF ℕ × Clause ℕ => q.2.tail.tail.headD (q.2.tail.headD (q.2.headD (0, false))))
      encDom encLit :=
    ComputableInPolyTime.listHeadDWithInput hc2 hl1
  have toIdx {f : CNF ℕ × Clause ℕ → Literal ℕ}
      (hf : ComputableInPolyTime f encDom encLit) :
      ComputableInPolyTime (fun q => (q.1.vars.idxOf (f q).1, (f q).2))
        encDom (encPair encUnary encBool) :=
    ((ComputableInPolyTime.idxOf encNat).comp'
      (hvars.prod (ComputableInPolyTime.fst' hf))).prod (ComputableInPolyTime.snd' hf)
  exact (toIdx hl0).prod ((toIdx hl1).prod (toIdx hl2))

private theorem computableInPolyTime_pmAnchorEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ => pmAnchorEdges p.1 p.2)
      (encPair encUnary encUnary) (encList encDiscreteEdge) := by
  unfold pmAnchorEdges
  let encDom := encPair encUnary encUnary
  have hV : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
  have hC : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have mkE {f1 f2 f3 f4 : ℕ × ℕ → ℕ}
      (h1 : ComputableInPolyTime f1 encDom encNat) (h2 : ComputableInPolyTime f2 encDom encNat)
      (h3 : ComputableInPolyTime f3 encDom encNat) (h4 : ComputableInPolyTime f4 encDom encNat) :
      ComputableInPolyTime (fun p => (f1 p, f2 p, f3 p, f4 p)) encDom encDiscreteEdge :=
    h1.prod (h2.prod (h3.prod h4))
  have c := @ComputableInPolyTime.const (ℕ × ℕ) ℕ encDom encNat
  have he0 := mkE (c 0) (c 0) (c 1) (c 1)
  have he1 := mkE (c 1) (c 0) (ComputableInPolyTime.binary_add' hV (c 2)) (c 2)
  have he2 := mkE (c 2) (c 1) (c 1) (c 1)
  have he3 := mkE (c 3) (c 1) (c 2) (ComputableInPolyTime.binary_add' hC (c 2))
  have he4 := mkE (c 3) (c 2) (c 1) (c 1)
  exact ComputableInPolyTime.cons' he0
    (ComputableInPolyTime.cons' he1
      (ComputableInPolyTime.cons' he2
        (ComputableInPolyTime.cons' he3
          (ComputableInPolyTime.cons' he4 (ComputableInPolyTime.const [])))))

private theorem computableInPolyTime_pmVarEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ => pmVarEdges p.1 p.2)
      (encPair encUnary encUnary) (encList encDiscreteEdge) := by
  unfold pmVarEdges
  let encIn := encPair encUnary encUnary
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
  apply ComputableInPolyTime.flatMapWithInput hr
  unfold pmVarGadgetEdges
  let encDom := encPair encIn encUnary
  have hV : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have hC : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have hi : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have c := @ComputableInPolyTime.const ((ℕ × ℕ) × ℕ) ℕ encDom encNat
  have hA := ComputableInPolyTime.binary_add' (c 4) (ComputableInPolyTime.binary_mul' (c 2) hi)
  have hAp := ComputableInPolyTime.binary_add' hA (c 1)
  have hB := ComputableInPolyTime.binary_add' (c 3) (ComputableInPolyTime.binary_mul' (c 3) hi)
  have hBp := ComputableInPolyTime.binary_add' hB (c 1)
  have hR := ComputableInPolyTime.binary_add' hB (c 2)
  have h3C := ComputableInPolyTime.binary_mul' (c 3) hC
  have h3C3 := ComputableInPolyTime.binary_add' h3C (c 3)
  have h3C4 := ComputableInPolyTime.binary_add' h3C (c 4)
  have hV1i := ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hV (c 1)) hi
  have mkE {f1 f2 f3 f4 : (ℕ × ℕ) × ℕ → ℕ}
      (h1 : ComputableInPolyTime f1 encDom encNat) (h2 : ComputableInPolyTime f2 encDom encNat)
      (h3 : ComputableInPolyTime f3 encDom encNat) (h4 : ComputableInPolyTime f4 encDom encNat) :
      ComputableInPolyTime (fun q => (f1 q, f2 q, f3 q, f4 q)) encDom encDiscreteEdge :=
    h1.prod (h2.prod (h3.prod h4))
  have he0 := mkE (c 1) hB hV1i h3C4
  have he1 := mkE hA hB h3C3 (c 1)
  have he2 := mkE hA hBp (c 2) (c 2)
  have he3 := mkE hA hR (c 1) (c 1)
  have he4 := mkE hAp hBp (c 2) (c 1)
  have he5 := mkE hAp hB (c 1) h3C3
  exact ComputableInPolyTime.cons' he0
    (ComputableInPolyTime.cons' he1
      (ComputableInPolyTime.cons' he2
        (ComputableInPolyTime.cons' he3
          (ComputableInPolyTime.cons' he4
            (ComputableInPolyTime.cons' he5 (ComputableInPolyTime.const []))))))

private theorem computableInPolyTime_pmClauseEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ClauseTriple => pmClauseEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encTriple)) (encList encDiscreteEdge) := by
  unfold pmClauseEdges
  let encIn := encPair (encPair encUnary encUnary) (encList encTriple)
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ClauseTriple => p.2.zipIdx)
      encIn (encList (encPair encTriple encUnary)) :=
    (ComputableInPolyTime.zipIdx encTriple).comp'
      (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  apply ComputableInPolyTime.flatMapWithInput hzip
  unfold pmClauseGadgetEdges
  let Q := ((ℕ × ℕ) × List ClauseTriple) × (ClauseTriple × ℕ)
  let encDom := encPair encIn (encPair encTriple encUnary)
  have hV : ComputableInPolyTime (fun q : Q => q.1.1.1) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.fst'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
  have hC : ComputableInPolyTime (fun q : Q => q.1.1.2) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.snd'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
  have htr : ComputableInPolyTime (fun q : Q => q.2.1) encDom encTriple :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hc : ComputableInPolyTime (fun q : Q => q.2.2) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
  have k := @ComputableInPolyTime.const Q ℕ encDom encNat
  have hbu := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (k 4) (ComputableInPolyTime.binary_mul' (k 2) hV))
    (ComputableInPolyTime.binary_mul' (k 12) hc)
  have hbw := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (k 3) (ComputableInPolyTime.binary_mul' (k 3) hV))
    (ComputableInPolyTime.binary_mul' (k 12) hc)
  have buAdd (n : ℕ) := ComputableInPolyTime.binary_add' hbu (k n)
  have bwAdd (n : ℕ) := ComputableInPolyTime.binary_add' hbw (k n)
  have mkE {f1 f2 f3 f4 : Q → ℕ}
      (h1 : ComputableInPolyTime f1 encDom encNat) (h2 : ComputableInPolyTime f2 encDom encNat)
      (h3 : ComputableInPolyTime f3 encDom encNat) (h4 : ComputableInPolyTime f4 encDom encNat) :
      ComputableInPolyTime (fun q => (f1 q, f2 q, f3 q, f4 q)) encDom encDiscreteEdge :=
    h1.prod (h2.prod (h3.prod h4))
  have mkLit (r : ℕ) {fl : Q → ℕ × Bool}
      (hfl : ComputableInPolyTime fl encDom (encPair encUnary encBool)) :
      ComputableInPolyTime (fun q => pmLitEdge q.1.1.1 q.1.1.2 q.2.2 r (fl q))
        encDom encDiscreteEdge := by
    unfold pmLitEdge
    have hv := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst' hfl)
    have hpol := ComputableInPolyTime.snd' hfl
    have hscore := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (k 3) hC) (k 2))
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (k 3) hc) (k r))
    have hpos := mkE
      (ComputableInPolyTime.binary_add' (k 4) (ComputableInPolyTime.binary_mul' (k 2) hv))
      (ComputableInPolyTime.binary_add' (bwAdd 6) (k (2 * r)))
      hscore (k 2)
    have hneg := mkE
      (ComputableInPolyTime.binary_add' (buAdd 7) (k (2 * r)))
      (ComputableInPolyTime.binary_add' (k 3) (ComputableInPolyTime.binary_mul' (k 3) hv))
      (k 2) hscore
    exact ComputableInPolyTime.ite' hpol hpos hneg
  have hl0 := mkLit 0 (ComputableInPolyTime.fst' htr)
  have hl1 := mkLit 1 (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' htr))
  have hl2 := mkLit 2 (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' htr))
  have hC1c := ComputableInPolyTime.binary_sub'
    (ComputableInPolyTime.binary_add' hC (k 1)) hc
  have cE {f1 f2 f3 f4 : Q → ℕ} {ft : Q → List DiscreteEdge}
      (h1 : ComputableInPolyTime f1 encDom encNat) (h2 : ComputableInPolyTime f2 encDom encNat)
      (h3 : ComputableInPolyTime f3 encDom encNat) (h4 : ComputableInPolyTime f4 encDom encNat)
      (ht : ComputableInPolyTime ft encDom (encList encDiscreteEdge)) :=
    ComputableInPolyTime.cons' (mkE h1 h2 h3 h4) ht
  exact cE hbu (k 1) (k 1) hC1c <| cE hbu (bwAdd 2) (k 3) (k 1) <|
    cE hbu (bwAdd 1) (k 2) (k 1) <| cE (buAdd 1) (bwAdd 1) (k 3) (k 2) <|
    cE (buAdd 1) hbw (k 1) (k 2) <| cE (buAdd 2) (bwAdd 2) (k 2) (k 3) <|
    cE (buAdd 2) hbw (k 1) (k 1) <| cE (buAdd 3) (bwAdd 2) (k 1) (k 2) <|
    cE (buAdd 3) (bwAdd 5) (k 3) (k 1) <| cE (buAdd 3) (bwAdd 4) (k 2) (k 1) <|
    cE (buAdd 4) (bwAdd 4) (k 3) (k 2) <| cE (buAdd 4) (bwAdd 3) (k 1) (k 2) <|
    cE (buAdd 5) (bwAdd 5) (k 2) (k 3) <| cE (buAdd 5) (bwAdd 3) (k 1) (k 1) <|
    cE (buAdd 1) (bwAdd 7) (k 2) (k 1) <| cE (buAdd 4) (bwAdd 9) (k 2) (k 1) <|
    cE (buAdd 10) (bwAdd 5) (k 1) (k 2) <| cE (buAdd 6) (bwAdd 6) (k 2) (k 1) <|
    cE (buAdd 7) (bwAdd 6) (k 3) (k 3) <| cE (buAdd 7) (bwAdd 7) (k 1) (k 2) <|
    ComputableInPolyTime.cons' hl0 <| cE (buAdd 8) (bwAdd 8) (k 2) (k 1) <|
    cE (buAdd 9) (bwAdd 8) (k 3) (k 3) <| cE (buAdd 9) (bwAdd 9) (k 1) (k 2) <|
    ComputableInPolyTime.cons' hl1 <| cE (buAdd 10) (bwAdd 10) (k 2) (k 1) <|
    cE (buAdd 11) (bwAdd 10) (k 3) (k 3) <| cE (buAdd 11) (bwAdd 11) (k 1) (k 2) <|
    ComputableInPolyTime.cons' hl2 (ComputableInPolyTime.const [])

/-- `threeSatToPM0110` is computable in polynomial time. -/
theorem computableInPolyTime_threeSatToPM0110 :
    ComputableInPolyTime threeSatToPM0110 encCNF encPM0110 := by
  unfold threeSatToPM0110
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
  have hC : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hTr := computableInPolyTime_clauseTriples
  have hVC := hV.prod hC
  have hnU : ComputableInPolyTime
      (fun φ : CNF ℕ => 4 + 2 * φ.vars.length + 12 * φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hV))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12) hC)
  have hnW : ComputableInPolyTime
      (fun φ : CNF ℕ => 3 + 3 * φ.vars.length + 12 * φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hV))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12) hC)
  have hAE := computableInPolyTime_pmAnchorEdges.comp' hVC
  have hVE := computableInPolyTime_pmVarEdges.comp' hVC
  have hCE := computableInPolyTime_pmClauseEdges.comp' (hVC.prod hTr)
  have hE := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hAE hVE) hCE
  have hInst : ComputableInPolyTime
      (fun φ : CNF ℕ => pmBuildInst φ.vars.length φ.length (clauseTriples φ))
      encCNF encDiscretePrefInstance :=
    computableInPolyTime_discretePref_mk hnU hnW hE
  have hBuild : ComputableInPolyTime
      (fun φ : CNF ℕ => pmBuildPM0110 φ.vars.length φ.length (clauseTriples φ))
      encCNF encPM0110 :=
    computableInPolyTime_pm0110_mk hInst (ComputableInPolyTime.const (0, 0, 1, 2))
  exact ComputableInPolyTime.ite' computableInPolyTime_validThreeCNF
    hBuild (ComputableInPolyTime.const noPM0110Instance)

end

end Papers.arxiv_2310_12269
