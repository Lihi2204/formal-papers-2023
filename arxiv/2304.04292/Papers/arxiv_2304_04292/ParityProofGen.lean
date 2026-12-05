module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04292.Parity
public import Papers.arxiv_2304_04292.ParityBDD
public import Papers.arxiv_2304_04292.ShadowMatrix
public import Papers.arxiv_2304_04292.TBDDConjunction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Order.RelClasses

/-!
# End-to-End Proof Generation: Initial Parity TBDDs, Pairwise Greedy Sums, and Refutations

This module formalizes the complete CDCL + Gauss–Jordan + `tbuddy` proof-generation pipeline of
Sections 2.2 and 2.4 of Mate Soos and Randal E. Bryant, *Proof Generation for CDCL Solvers Using
Gauss-Jordan Elimination* (`arXiv:2304.04292`, `main.tex`, lines 478–496 and 583–626).

## Main definitions

- `Papers.arxiv_2304_04292.sortedVars`: canonical `lt`-ordered variable list of a `Finset ℕ`.
- `Papers.arxiv_2304_04292.clauseBDD`, `tbddOfClause`: ordered BDD representation of a clause
  and its single-RUP `TBDD` justification.
- `Papers.arxiv_2304_04292.tbddInitialParity`: justifies an initial parity constraint `P` from
  its `2 ^ (k - 1)` clausal encoding in `ProofState φ` via `tbddOfClause`, `tbddConjunction`, and
  `tbddUpgrade` to the `2k - 1`-node `parityBDD` (`main.tex:478-496`).
- `Papers.arxiv_2304_04292.tbddJustifyConflictReason`, `tbddJustifyUnitPropReason`: single-RUP
  justification of parity conflict and unit-propagation reason clauses (`main.tex:617-620`).
- `Papers.arxiv_2304_04292.tbddParitySum`: pairwise TBDD sum `P_a ⊕ P_b` via conjunction +
  upgrade (`main.tex:588-597`).
- `Papers.arxiv_2304_04292.selectMinSymmDiffPair`, `tbddGreedySumList`: greedy sparseness
  policy minimizing `#((P_a).vars ∆ (P_b).vars)` at every pairwise sum (`main.tex:607-615`).
- `Papers.arxiv_2304_04292.liftParityEq`: embeds `ParityEquation (Fin n)` into
  `ParityEquation ℕ`.

## Main results

- `Papers.arxiv_2304_04292.selectMinSymmDiffPair_spec`: optimality of the greedy pair selector.
- `Papers.arxiv_2304_04292.endToEnd_gaussJordan_reason_justification`: after any sequence of
  mirrored Gauss–Jordan row operations, every conflict or unit-propagation reason clause from any
  row is constructively justified from the shadow matrix's origin set `S`, ending in one RUP step.
- `Papers.arxiv_2304_04292.endToEnd_gaussJordan_tbdd_refutation`: any CNF containing the clausal
  encodings of an unsatisfiable binary parity matrix admits a constructively generated,
  checker-verified extended clausal refutation (`checkExtRefutation φ steps = true` and
  `¬ φ.Satisfiable`).
- `Papers.arxiv_2304_04292.triangle_endToEnd_tbdd_refutation`: concrete non-degenerate
  3-variable, 3-constraint end-to-end refutation witness.
-/

public section

namespace Papers.arxiv_2304_04292

open Finset
open scoped symmDiff
open Cslib (parityOn)
open Cslib.Logic.PL (Literal Clause CNF ParityEquation)
open Cslib.BranchingPrograms (BranchingProgram)

/-! ### Canonical Sorted Variable Lists and Parity BDD Variable Bounds -/

section SortedVarsAndParityBDD

private abbrev leOfLt (lt : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  lt a b ∨ a = b

private theorem instIsTransLeOfLt (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    IsTrans ℕ (leOfLt lt) :=
  ⟨fun _ _ _ h1 h2 => by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (trans_of lt h1 h2)
      · exact Or.inl h1
    · exact h2⟩

private theorem instAntisymmLeOfLt (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    Std.Antisymm (leOfLt lt) :=
  ⟨fun a b h1 h2 => by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact (Std.Irrefl.irrefl a (trans_of lt h1 h2)).elim
      · rfl
    · rfl⟩

private theorem instTotalLeOfLt (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    Std.Total (leOfLt lt) :=
  ⟨fun a b => by
    rcases trichotomous_of lt a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)⟩

/-- Canonical `lt`-increasing variable list of `S : Finset ℕ`. -/
def sortedVars (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (S : Finset ℕ) : List ℕ :=
  have := instIsTransLeOfLt lt
  have := instAntisymmLeOfLt lt
  have := instTotalLeOfLt lt
  S.sort (leOfLt lt)

theorem sortedVars_nodup (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (S : Finset ℕ) : (sortedVars lt S).Nodup := by
  have := instIsTransLeOfLt lt
  have := instAntisymmLeOfLt lt
  have := instTotalLeOfLt lt
  exact S.sort_nodup (leOfLt lt)

theorem mem_sortedVars_iff (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (S : Finset ℕ) (x : ℕ) : x ∈ sortedVars lt S ↔ x ∈ S := by
  have := instIsTransLeOfLt lt
  have := instAntisymmLeOfLt lt
  have := instTotalLeOfLt lt
  exact Finset.mem_sort (leOfLt lt)

theorem sortedVars_toFinset (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (S : Finset ℕ) : (sortedVars lt S).toFinset = S := by
  ext x
  simp [mem_sortedVars_iff]

theorem sortedVars_empty (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt] :
    sortedVars lt ∅ = [] := by
  cases h : sortedVars lt ∅ with
  | nil => rfl
  | cons x xs =>
    have hx : x ∈ (∅ : Finset ℕ) := (mem_sortedVars_iff lt ∅ x).mp (h ▸ List.mem_cons_self)
    exact (Finset.notMem_empty x hx).elim

theorem sortedVars_pairwise (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (S : Finset ℕ) : (sortedVars lt S).Pairwise lt := by
  have hle : (sortedVars lt S).Pairwise (leOfLt lt) := by
    have := instIsTransLeOfLt lt
    have := instAntisymmLeOfLt lt
    have := instTotalLeOfLt lt
    exact S.pairwise_sort (leOfLt lt)
  have hnd : (sortedVars lt S).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp (sortedVars_nodup lt S)
  exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => by
    rcases h.1 with hlt | heq
    · exact hlt
    · exact (h.2 heq).elim

theorem varsLt_parityBDD {order : List ℕ} {N : ℕ} (h : ∀ x ∈ order, x < N) (p : Bool) :
    BDDVarsLt (parityBDD order p) N := by
  rw [bddVarsLt_iff]
  exact fun v x next hv => h x (parityBDD_branch_var_mem order p v x next hv)

/-- Transport a `TBDD` across a monotone clause-database extension. -/
private def weakenTBDD {db₁ db₂ : List (ℕ × Clause ℕ)} {B : BranchingProgram ℕ Bool}
    (U : TBDD db₁ B) (hmono : ∀ id c, db₁.lookup id = some c → db₂.lookup id = some c) :
    TBDD db₂ B :=
  ⟨U.enc.weaken hmono, U.unitId,
    hmono _ _ (by simpa [EncodedNodes.extVar_weaken] using U.unit_lookup)⟩

end SortedVarsAndParityBDD

/-! ### Ordered Clause BDDs and Single-RUP `tbddOfClause` (`main.tex:486-490`) -/

section ClauseBDD

/-- Build the node sequence of a clause BDD for `ls : List (Literal ℕ)`, returning
`⟨n, nodes, sinkTrueIdx, rootIdx⟩`. -/
def clauseBDDTail : List (Literal ℕ) → Σ n : ℕ, BranchingProgram.Nodes ℕ Bool n × Fin n × Fin n
  | [] =>
    ⟨2, (BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true),
      ⟨1, by omega⟩, ⟨0, by omega⟩⟩
  | (x, b) :: rest =>
    let ⟨n, P, t, r⟩ := clauseBDDTail rest
    ⟨n + 1, P.node (.branch x fun a => if a == b then t else r), t.castSucc, Fin.last n⟩

/-- Ordered BDD representing the disjunction of the literals in `ls`. -/
def clauseBDD (ls : List (Literal ℕ)) : BranchingProgram ℕ Bool :=
  let ⟨n, P, _, r⟩ := clauseBDDTail ls
  { size := n, nodes := P, start := r }

private theorem clauseBDDTail_sinkTrue (ls : List (Literal ℕ)) :
    bddGetStep (clauseBDDTail ls).2.1 (clauseBDDTail ls).2.2.1 = .sink true := by
  induction ls with
  | nil =>
    have heq : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := Fin.ext rfl
    dsimp only [clauseBDDTail]
    rw [heq, bddGetStep_node_last, stepMapNode_sink]
  | cons l rest ih =>
    rcases l with ⟨x, b⟩
    dsimp only [clauseBDDTail]
    rw [bddGetStep_node_castSucc, ih, stepMapNode_sink]

private theorem clauseBDDTail_eval (ls : List (Literal ℕ)) (σ : ℕ → Bool) :
    (clauseBDDTail ls).2.1.eval σ (clauseBDDTail ls).2.2.1 = true ∧
    (clauseBDDTail ls).2.1.eval σ (clauseBDDTail ls).2.2.2 = Clause.eval σ ls := by
  induction ls with
  | nil =>
    constructor
    · exact eval_of_bddGetStep_sink _ _ σ (clauseBDDTail_sinkTrue [])
    · have h0 : bddGetStep (clauseBDDTail []).2.1 (clauseBDDTail []).2.2.2 = .sink false := by
        have heq : (⟨0, by omega⟩ : Fin 2) = (Fin.last 0).castSucc := Fin.ext rfl
        dsimp only [clauseBDDTail]
        rw [heq, bddGetStep_node_castSucc, bddGetStep_node_last, stepMapNode_sink, stepMapNode_sink]
      rw [eval_of_bddGetStep_sink _ _ σ h0, Clause.eval_nil]
  | cons l rest ih =>
    rcases l with ⟨x, b⟩
    obtain ⟨iht, ihr⟩ := ih
    dsimp only [clauseBDDTail]
    constructor
    · rw [BranchingProgram.Nodes.eval_node_castSucc]
      exact iht
    · rw [BranchingProgram.Nodes.eval_node_last_branch, Clause.eval_cons]
      simp only [Cslib.Logic.PL.Literal.eval_mk]
      cases h : (σ x == b)
      · simp [ihr]
      · simp [iht]

/-- Semantic correctness of `clauseBDD`: `(clauseBDD ls).eval σ = Clause.eval σ ls`. -/
theorem eval_clauseBDD (ls : List (Literal ℕ)) (σ : ℕ → Bool) :
    (clauseBDD ls).eval σ = Clause.eval σ ls :=
  (clauseBDDTail_eval ls σ).2

private theorem clauseBDDTail_top_var (ls : List (Literal ℕ)) :
    ∀ y next, bddGetStep (clauseBDDTail ls).2.1 (clauseBDDTail ls).2.2.2 = .branch y next →
      (ls.map Prod.fst).head? = some y := by
  cases ls with
  | nil =>
    intro y next h
    have h0 : bddGetStep (clauseBDDTail []).2.1 (clauseBDDTail []).2.2.2 = .sink false := by
      have heq : (⟨0, by omega⟩ : Fin 2) = (Fin.last 0).castSucc := Fin.ext rfl
      dsimp only [clauseBDDTail]
      rw [heq, bddGetStep_node_castSucc, bddGetStep_node_last, stepMapNode_sink, stepMapNode_sink]
    rw [h0] at h; cases h
  | cons l rest =>
    rcases l with ⟨x, b⟩
    intro y next h
    dsimp only [clauseBDDTail] at h
    rw [bddGetStep_node_last, stepMapNode_branch] at h
    cases h
    rfl

/-- `clauseBDD ls` is ordered with respect to `lt` whenever `(ls.map Prod.fst).Pairwise lt`. -/
theorem isOrderedBy_clauseBDD {lt : ℕ → ℕ → Prop} {ls : List (Literal ℕ)}
    (hpw : (ls.map Prod.fst).Pairwise lt) :
    BDDNodesOrdered lt (clauseBDD ls).nodes := by
  dsimp only [clauseBDD]
  induction ls with
  | nil =>
    rw [bddNodesOrdered_iff]
    intro v x next hv
    rcases v with ⟨k, hk⟩
    rcases k with _ | _ | k
    · have h0 : bddGetStep (clauseBDDTail []).2.1 ⟨0, hk⟩ = .sink false := by
        have heq : (⟨0, hk⟩ : Fin 2) = (Fin.last 0).castSucc := Fin.ext rfl
        dsimp only [clauseBDDTail]
        rw [heq, bddGetStep_node_castSucc, bddGetStep_node_last, stepMapNode_sink, stepMapNode_sink]
      rw [h0] at hv; cases hv
    · have h1 : bddGetStep (clauseBDDTail []).2.1 ⟨1, hk⟩ = .sink true := by
        have heq : (⟨1, hk⟩ : Fin 2) = Fin.last 1 := Fin.ext rfl
        dsimp only [clauseBDDTail]
        rw [heq, bddGetStep_node_last, stepMapNode_sink]
      rw [h1] at hv; cases hv
    · dsimp only [clauseBDDTail] at hk; omega
  | cons l rest ih =>
    rcases l with ⟨x, b⟩
    simp only [List.map_cons, List.pairwise_cons] at hpw
    obtain ⟨hx_lt, hpw_rest⟩ := hpw
    have hord_rest := ih hpw_rest
    dsimp only [clauseBDDTail]
    refine bddNodesOrdered_node hord_rest _ ?_
    intro x' next hstep a y next' hc
    cases hstep
    by_cases hab : (a == b) = true
    · simp only [hab, ↓reduceIte] at hc
      rw [clauseBDDTail_sinkTrue rest] at hc
      cases hc
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hc
      have hy := clauseBDDTail_top_var rest y next' hc
      cases rest with
      | nil => cases hy
      | cons w ws =>
        have hwy : w.1 = y := Option.some.inj hy
        exact hwy ▸ hx_lt w.1 (List.mem_map_of_mem List.mem_cons_self)

theorem varsLt_clauseBDD {ls : List (Literal ℕ)} {N : ℕ} (h : ∀ l ∈ ls, l.1 < N) :
    BDDVarsLt (clauseBDD ls) N := by
  rw [bddVarsLt_iff]
  dsimp only [clauseBDD]
  induction ls with
  | nil =>
    intro v x next hv
    rcases v with ⟨k, hk⟩
    rcases k with _ | _ | k
    · have h0 : bddGetStep (clauseBDDTail []).2.1 ⟨0, hk⟩ = .sink false := by
        have heq : (⟨0, hk⟩ : Fin 2) = (Fin.last 0).castSucc := Fin.ext rfl
        dsimp only [clauseBDDTail]
        rw [heq, bddGetStep_node_castSucc, bddGetStep_node_last, stepMapNode_sink, stepMapNode_sink]
      rw [h0] at hv; cases hv
    · have h1 : bddGetStep (clauseBDDTail []).2.1 ⟨1, hk⟩ = .sink true := by
        have heq : (⟨1, hk⟩ : Fin 2) = Fin.last 1 := Fin.ext rfl
        dsimp only [clauseBDDTail]
        rw [heq, bddGetStep_node_last, stepMapNode_sink]
      rw [h1] at hv; cases hv
    · dsimp only [clauseBDDTail] at hk; omega
  | cons l rest ih =>
    rcases l with ⟨x₀, b⟩
    intro v x next hv
    dsimp only [clauseBDDTail] at hv
    induction v using Fin.lastCases with
    | last =>
      rw [bddGetStep_node_last, stepMapNode_branch] at hv
      cases hv
      exact h (x₀, b) List.mem_cons_self
    | cast u =>
      rw [bddGetStep_node_castSucc] at hv
      rcases hu : bddGetStep (clauseBDDTail rest).2.1 u with _ | ⟨y, ny⟩
      · rw [hu, stepMapNode_sink] at hv; cases hv
      · rw [hu, stepMapNode_branch] at hv
        cases hv
        exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) u x ny hu

/-- Restrict an `EncodedNodes` on `P.node step` down to its prefix `P`. -/
private def encCastPred {db : List (ℕ × Clause ℕ)} {k : ℕ}
    {P : BranchingProgram.Nodes ℕ Bool k} {step : BranchingProgram.Step ℕ Bool (Fin k)}
    (enc : EncodedNodes db (P.node step)) : EncodedNodes db P where
  extVar u := enc.extVar u.castSucc
  sinkDefId u := enc.sinkDefId u.castSucc
  iteIdHH u := enc.iteIdHH u.castSucc
  iteIdLH u := enc.iteIdLH u.castSucc
  iteIdHL u := enc.iteIdHL u.castSucc
  iteIdLL u := enc.iteIdLL u.castSucc
  sink_lookup u b hu := enc.sink_lookup u.castSucc b (by
    rw [bddGetStep_node_castSucc, hu, stepMapNode_sink])
  ite_lookup u x next hu := enc.ite_lookup u.castSucc x (Fin.castSucc ∘ next) (by
    rw [bddGetStep_node_castSucc, hu, stepMapNode_branch])

private def clauseLitHints {db : List (ℕ × Clause ℕ)} :
    (ls : List (Literal ℕ)) → EncodedNodes db (clauseBDDTail ls).2.1 → List ℕ
  | [], _ => []
  | (_, true) :: rest, enc =>
    let r := (clauseBDDTail ((0, true) :: rest)).2.2.2
    enc.iteIdHH r :: enc.iteIdLH r :: clauseLitHints rest (encCastPred enc)
  | (_, false) :: rest, enc =>
    let r := (clauseBDDTail ((0, false) :: rest)).2.2.2
    enc.iteIdLH r :: enc.iteIdHH r :: clauseLitHints rest (encCastPred enc)

private theorem propagateHints_clauseLitHints {db : List (ℕ × Clause ℕ)}
    (ls : List (Literal ℕ)) (enc : EncodedNodes db (clauseBDDTail ls).2.1)
    (c : Clause ℕ) (clauseId : ℕ) (hlook : db.lookup clauseId = some c) :
    ∀ t : List (Literal ℕ),
      (enc.extVar (clauseBDDTail ls).2.2.1, true) ∈ t →
      (enc.extVar (clauseBDDTail ls).2.2.2, false) ∈ t →
      (∀ l ∈ c, l ∈ ls ∨ Std.Sat.Literal.negate l ∈ t) →
      CNF.propagateHints db t (clauseLitHints ls enc ++ [clauseId]) = true := by
  induction ls with
  | nil =>
    intro t _ _ hcov
    simp only [clauseLitHints, List.nil_append]
    exact propagateHints_done hlook fun l hl => by
      rcases hcov l hl with h1 | h2
      · simp at h1
      · exact h2
  | cons l rest ih =>
    rcases l with ⟨x, b⟩
    intro t htrue hroot hcov
    let n := (clauseBDDTail rest).1
    let r : Fin (n + 1) := Fin.last n
    let tRest := (clauseBDDTail rest).2.2.1
    let rRest := (clauseBDDTail rest).2.2.2
    have htrue' : (enc.extVar tRest.castSucc, true) ∈ t := htrue
    have hroot' : (enc.extVar r, false) ∈ t := hroot
    have hbranch : bddGetStep (clauseBDDTail ((x, b) :: rest)).2.1 r =
        .branch x (Fin.castSucc ∘ fun a => if a == b then tRest else rRest) := by
      dsimp only [clauseBDDTail]
      rw [bddGetStep_node_last, stepMapNode_branch]
    have hite := enc.ite_lookup r x _ hbranch
    cases b
    · simp only [clauseLitHints, List.cons_append]
      have hiteLH : db.lookup (enc.iteIdLH r) =
          some (iteDefLH x (enc.extVar tRest.castSucc) (enc.extVar r)) := hite.2.1
      have hiteHH : db.lookup (enc.iteIdHH r) =
          some (iteDefHH x (enc.extVar rRest.castSucc) (enc.extVar r)) := hite.1
      refine propagateHints_step hiteLH (l := (x, true)) ?_ ?_
      · intro m hm hne
        rcases mem_iteDefLH_iff.mp hm with rfl | rfl | rfl
        · exact (hne rfl).elim
        · simpa [Std.Sat.Literal.negate] using htrue'
        · simpa [Std.Sat.Literal.negate] using hroot'
      · refine propagateHints_step hiteHH (l := (enc.extVar rRest.castSucc, false)) ?_ ?_
        · intro m hm hne
          rcases mem_iteDefHH_iff.mp hm with rfl | rfl | rfl
          · simp [Std.Sat.Literal.negate]
          · exact (hne rfl).elim
          · exact List.mem_cons_of_mem _ (by simpa [Std.Sat.Literal.negate] using hroot')
        · refine ih (encCastPred enc) _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htrue'))
            List.mem_cons_self fun m hm => ?_
          rcases hcov m hm with hm' | hmt
          · rcases List.mem_cons.mp hm' with rfl | hrest
            · right; exact List.mem_cons_of_mem _ List.mem_cons_self
            · left; exact hrest
          · right; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmt)
    · simp only [clauseLitHints, List.cons_append]
      have hiteHH : db.lookup (enc.iteIdHH r) =
          some (iteDefHH x (enc.extVar tRest.castSucc) (enc.extVar r)) := hite.1
      have hiteLH : db.lookup (enc.iteIdLH r) =
          some (iteDefLH x (enc.extVar rRest.castSucc) (enc.extVar r)) := hite.2.1
      refine propagateHints_step hiteHH (l := (x, false)) ?_ ?_
      · intro m hm hne
        rcases mem_iteDefHH_iff.mp hm with rfl | rfl | rfl
        · exact (hne rfl).elim
        · simpa [Std.Sat.Literal.negate] using htrue'
        · simpa [Std.Sat.Literal.negate] using hroot'
      · refine propagateHints_step hiteLH (l := (enc.extVar rRest.castSucc, false)) ?_ ?_
        · intro m hm hne
          rcases mem_iteDefLH_iff.mp hm with rfl | rfl | rfl
          · simp [Std.Sat.Literal.negate]
          · exact (hne rfl).elim
          · exact List.mem_cons_of_mem _ (by simpa [Std.Sat.Literal.negate] using hroot')
        · refine ih (encCastPred enc) _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htrue'))
            List.mem_cons_self fun m hm => ?_
          rcases hcov m hm with hm' | hmt
          · rcases List.mem_cons.mp hm' with rfl | hrest
            · right; exact List.mem_cons_of_mem _ List.mem_cons_self
            · left; exact hrest
          · right; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmt)

/-- **Construct a `TBDD` for a clause `c` present in `st.db`** (`main.tex:486-490`): encodes
`clauseBDD ls` (for any literal ordering `ls` covering `c`) and derives the root unit clause in
**one single `addRup` step**. -/
def tbddOfClause {φ : CNF ℕ} (st : ProofState φ) (ls : List (Literal ℕ))
    (hvars : ∀ l ∈ ls, l.1 < st.nextVar)
    (c : Clause ℕ) (clauseId : ℕ) (hlook : st.db.lookup clauseId = some c)
    (hcov : ∀ l ∈ c, l ∈ ls) :
    TBDDResult st (clauseBDD ls) :=
  let encRes := encodeBDD st (clauseBDD ls) (varsLt_clauseBDD hvars)
  let st₁ := encRes.state
  let e₁ := encRes.extends_st
  let enc := encRes.enc
  let unitClause : Clause ℕ := [(enc.extVar (clauseBDD ls).start, true)]
  let hints := enc.sinkDefId (clauseBDDTail ls).2.2.1 :: clauseLitHints ls enc ++ [clauseId]
  have hprop : CNF.propagateHints st₁.db (unitClause.map Std.Sat.Literal.negate) hints = true :=
    propagateHints_unit (enc.sink_lookup _ true (clauseBDDTail_sinkTrue ls)) <|
      propagateHints_clauseLitHints ls enc c clauseId (e₁.lookup_mono _ _ hlook) _
        List.mem_cons_self (List.mem_cons_of_mem _ (by simp [unitClause, clauseBDD,
          Std.Sat.Literal.negate]))
        (fun l hl => Or.inl (hcov l hl))
  have hvarsUnit : ∀ l ∈ unitClause, l.1 < st₁.nextVar := by
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact encRes.extVar_lt (clauseBDD ls).start
  let st₂ := st₁.addRup unitClause hints hprop hvarsUnit
  let e₂ := st₁.extends_addRup unitClause hints hprop hvarsUnit
  { state := st₂
    tbdd :=
      { enc := enc.weaken e₂.lookup_mono
        unitId := st₁.nextId
        unit_lookup := by
          simpa [st₂, unitClause, EncodedNodes.extVar_weaken] using
            st₁.lookup_addRup unitClause hints hprop hvarsUnit }
    extends_st := e₁.trans e₂
    extVar_lt := fun v => lt_of_lt_of_le (by
      simpa [EncodedNodes.extVar_weaken] using encRes.extVar_lt v) e₂.nextVar_le }

end ClauseBDD

/-! ### Section 2.2: Justifying Initial Parity Constraints (`main.tex:478-496`) -/

section InitialParity

/-- Reorder the literals of a non-tautological clause `c` according to variable ordering `order`. -/
def sortClauseByOrder (order : List ℕ) (c : Clause ℕ) : List (Literal ℕ) :=
  order.filterMap fun v =>
    if (v, true) ∈ c then some (v, true)
    else if (v, false) ∈ c then some (v, false)
    else none

private theorem map_fst_sortClauseByOrder_sublist (order : List ℕ) (c : Clause ℕ) :
    ((sortClauseByOrder order c).map Prod.fst).Sublist order := by
  induction order with
  | nil => simp [sortClauseByOrder]
  | cons v rest ih =>
    simp only [sortClauseByOrder, List.filterMap_cons]
    split_ifs <;> simp only [List.map_cons]
    · exact List.Sublist.cons_cons v ih
    · exact List.Sublist.cons_cons v ih
    · exact List.Sublist.cons v ih

private theorem pairwise_sortClauseByOrder {lt : ℕ → ℕ → Prop} {order : List ℕ}
    (hpw : order.Pairwise lt) (c : Clause ℕ) :
    ((sortClauseByOrder order c).map Prod.fst).Pairwise lt :=
  hpw.sublist (map_fst_sortClauseByOrder_sublist order c)

private theorem mem_sortClauseByOrder_iff {order : List ℕ} {c : Clause ℕ}
    (hcons : ∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.1 = l₂.1 → l₁.2 = l₂.2)
    (hvars : ∀ l ∈ c, l.1 ∈ order) (l : Literal ℕ) :
    l ∈ sortClauseByOrder order c ↔ l ∈ c := by
  rcases l with ⟨v, b⟩
  simp only [sortClauseByOrder, List.mem_filterMap]
  constructor
  · rintro ⟨w, _, hw⟩
    split_ifs at hw with h1 h2
    · cases hw; exact h1
    · cases hw; exact h2
  · intro hmem
    refine ⟨v, hvars (v, b) hmem, ?_⟩
    cases b
    · have hnt : (v, true) ∉ c := fun ht => Bool.false_ne_true (hcons _ ht _ hmem rfl).symm
      simp [hnt, hmem]
    · simp [hmem]

private theorem clause_eval_of_mem_iff {c₁ c₂ : Clause ℕ} (h : ∀ l, l ∈ c₁ ↔ l ∈ c₂)
    (σ : ℕ → Bool) : Clause.eval σ c₁ = Clause.eval σ c₂ := by
  have hiff : Clause.eval σ c₁ = true ↔ Clause.eval σ c₂ = true := by
    simp only [Clause.eval_eq_true_iff]
    constructor <;> rintro ⟨l, hl, hσ⟩
    · exact ⟨l, (h l).mp hl, hσ⟩
    · exact ⟨l, (h l).mpr hl, hσ⟩
  cases h1 : Clause.eval σ c₁ <;> cases h2 : Clause.eval σ c₂ <;> simp_all

/-- Accumulator result when conjoining a list of clause TBDDs. -/
private structure ConjoinClausesResult {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    (st : ProofState φ) (cs : List (Clause ℕ)) where
  state : ProofState φ
  bdd : BranchingProgram ℕ Bool
  tbdd : TBDD state.db bdd
  extends_st : st.Extends state
  ordered : BDDNodesOrdered lt bdd.nodes
  varsLt : BDDVarsLt bdd state.nextVar
  extVar_lt : ∀ v, tbdd.enc.extVar v < state.nextVar
  eval_eq : ∀ σ, bdd.eval σ = CNF.eval σ cs

private def conjoinClauses {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (order : List ℕ) (hord : order.Pairwise lt)
    (st : ProofState φ) (horder_lt : ∀ v ∈ order, v < st.nextVar) :
    (cs : List (Clause ℕ)) →
    (∀ c ∈ cs, ∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.1 = l₂.1 → l₁.2 = l₂.2) →
    (∀ c ∈ cs, ∀ l ∈ c, l.1 ∈ order) →
    ((c : Clause ℕ) → c ∈ cs → { id : ℕ // st.db.lookup id = some c }) →
    ConjoinClausesResult lt st cs
  | [], _, _, _ =>
    let res := tbddTrue st
    { state := res.state
      bdd := BranchingProgram.const ℕ Bool true
      tbdd := res.tbdd
      extends_st := res.extends_st
      ordered := by
        rw [bddNodesOrdered_iff]
        intro v x next hv
        have hv0 : v = Fin.last 0 := Fin.ext (by
          have hlt : v.1 < 1 := v.isLt; simp only [Fin.val_last]; omega)
        rw [hv0] at hv
        dsimp only [BranchingProgram.const] at hv
        rw [bddGetStep_node_last, stepMapNode_sink] at hv
        cases hv
      varsLt := by
        rw [bddVarsLt_iff]
        intro v x next hv
        have hv0 : v = Fin.last 0 := Fin.ext (by
          have hlt : v.1 < 1 := v.isLt; simp only [Fin.val_last]; omega)
        rw [hv0] at hv
        dsimp only [BranchingProgram.const] at hv
        rw [bddGetStep_node_last, stepMapNode_sink] at hv
        cases hv
      extVar_lt := res.extVar_lt
      eval_eq := fun σ => by simp [BranchingProgram.eval_const, CNF.eval_nil] }
  | c :: rest, hcons, hvars, hids =>
    let hc := hcons c List.mem_cons_self
    let hvc := hvars c List.mem_cons_self
    let ls := sortClauseByOrder order c
    have hmem_iff : ∀ l, l ∈ ls ↔ l ∈ c := mem_sortClauseByOrder_iff hc hvc
    have hls_lt : ∀ l ∈ ls, l.1 < st.nextVar := fun l hl =>
      horder_lt l.1 (hvc l ((hmem_iff l).mp hl))
    let ⟨cid, hcid⟩ := hids c List.mem_cons_self
    let resC := tbddOfClause st ls hls_lt c cid hcid (fun l hl => (hmem_iff l).mpr hl)
    let e₁ := resC.extends_st
    let resRest := conjoinClauses lt order hord resC.state
      (fun v hv => lt_of_lt_of_le (horder_lt v hv) e₁.nextVar_le) rest
      (fun d hd => hcons d (List.mem_cons_of_mem c hd))
      (fun d hd => hvars d (List.mem_cons_of_mem c hd))
      (fun d hd =>
        let ⟨did, hdid⟩ := hids d (List.mem_cons_of_mem c hd)
        ⟨did, e₁.lookup_mono _ _ hdid⟩)
    let e₂ := resRest.extends_st
    let conjRes := tbddConjunction lt
      (weakenTBDD resC.tbdd e₂.lookup_mono) resRest.tbdd
      ((varsLt_clauseBDD hls_lt).mono (e₁.trans e₂).nextVar_le) resRest.varsLt
      (fun u => lt_of_lt_of_le (by
        simpa [weakenTBDD, EncodedNodes.extVar_weaken] using resC.extVar_lt u) e₂.nextVar_le)
      resRest.extVar_lt
    let e₃ := conjRes.extends_st
    { state := conjRes.state
      bdd := andBDD lt (clauseBDD ls) resRest.bdd
      tbdd := conjRes.tbdd
      extends_st := (e₁.trans e₂).trans e₃
      ordered := isOrderedBy_andBDD lt (isOrderedBy_clauseBDD (pairwise_sortClauseByOrder hord c))
        resRest.ordered
      varsLt := (varsLt_andBDD lt ((varsLt_clauseBDD hls_lt).mono (e₁.trans e₂).nextVar_le)
        resRest.varsLt).mono e₃.nextVar_le
      extVar_lt := conjRes.extVar_lt
      eval_eq := fun σ => by
        rw [eval_andBDD, eval_clauseBDD, clause_eval_of_mem_iff hmem_iff σ, resRest.eval_eq σ,
          CNF.eval_cons] }

/-- **Justifying an initial parity constraint** (`main.tex:478-496`, Section 2.2): given an initial
parity constraint `P` whose `2 ^ (k - 1)` encoding clauses `CNF.parityOnEq P.vars P.rhs` are
active in `st.db`, constructs a `TBDD` for each clause, forms their conjunction `TBDD`, and
upgrades the canonical `2k - 1`-node `parityBDD (sortedVars lt P.vars) P.rhs` to a `TBDD`. -/
noncomputable def tbddInitialParity {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (st : ProofState φ) (P : ParityEquation ℕ)
    (hvars : ∀ v ∈ P.vars, v < st.nextVar)
    (hids : (c : Clause ℕ) → c ∈ CNF.parityOnEq P.vars P.rhs →
      { id : ℕ // st.db.lookup id = some c }) :
    TBDDResult st (parityBDD (sortedVars lt P.vars) P.rhs) :=
  let order := sortedVars lt P.vars
  have hord : order.Pairwise lt := sortedVars_pairwise lt P.vars
  have horder_lt : ∀ v ∈ order, v < st.nextVar := fun v hv =>
    hvars v ((mem_sortedVars_iff lt P.vars v).mp hv)
  have hcons : ∀ c ∈ CNF.parityOnEq P.vars P.rhs,
      ∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.1 = l₂.1 → l₁.2 = l₂.2 := by
    intro c hc l₁ hl₁ l₂ hl₂ heq
    simp only [CNF.parityOnEq, List.mem_map] at hc
    obtain ⟨A, _, rfl⟩ := hc
    obtain ⟨_, hp1⟩ := Clause.mem_exclude.mp hl₁
    obtain ⟨_, hp2⟩ := Clause.mem_exclude.mp hl₂
    rw [hp1, hp2, heq]
  have hmem_order : ∀ c ∈ CNF.parityOnEq P.vars P.rhs, ∀ l ∈ c, l.1 ∈ order := by
    intro c hc l hl
    simp only [CNF.parityOnEq, List.mem_map] at hc
    obtain ⟨A, _, rfl⟩ := hc
    exact (mem_sortedVars_iff lt P.vars l.1).mpr (Clause.mem_exclude.mp hl).1
  let conj := conjoinClauses lt order hord st horder_lt (CNF.parityOnEq P.vars P.rhs)
    hcons hmem_order hids
  let target := parityBDD order P.rhs
  have himp : ∀ σ : ℕ → Bool, conj.bdd.eval σ = true → target.eval σ = true := by
    intro σ hσ
    rw [conj.eval_eq σ] at hσ
    have hsat : parityOn P.vars σ = P.rhs :=
      (satisfiesParity_iff P σ).mp ((eval_parityOnEq_iff P σ).mp hσ)
    dsimp only [target]
    rw [eval_parityBDD (sortedVars_nodup lt P.vars) P.rhs σ, sortedVars_toFinset lt P.vars, hsat]
    exact beq_self_eq_true P.rhs
  let upg := tbddUpgrade lt conj.tbdd conj.ordered conj.varsLt conj.extVar_lt target
    (isOrderedBy_parityBDD hord P.rhs)
    (varsLt_parityBDD (fun v hv => lt_of_lt_of_le (horder_lt v hv) conj.extends_st.nextVar_le)
      P.rhs)
    himp
  { state := upg.state
    tbdd := upg.tbdd
    extends_st := conj.extends_st.trans upg.extends_st
    extVar_lt := upg.extVar_lt }

end InitialParity

/-! ### Section 2.4: Reason Clause Justification, Pairwise Sums, and Greedy Policy -/

section ParityReasonAndSums

/-- **Single-RUP justification of any falsifying-assignment clause** from a parity `TBDD`
(`main.tex:617-620`). -/
noncomputable def tbddJustifyParityExclude {φ : CNF ℕ} {st : ProofState φ}
    {order : List ℕ} (hnd : order.Nodup) {P : ParityEquation ℕ} (hset : order.toFinset = P.vars)
    (U : TBDD st.db (parityBDD order P.rhs))
    (y : ℕ → Bool) (hy : parityOn P.vars y ≠ P.rhs)
    (hvars : ∀ v ∈ P.vars, v < st.nextVar) :
    ClauseDeriv st (Clause.exclude P.vars y) :=
  have heval : (parityBDD order P.rhs).eval y = false := by
    rw [eval_parityBDD hnd P.rhs y, hset]
    exact beq_false_of_ne hy
  have hcov : ∀ (w : Fin (parityBDD order P.rhs).size) (x : ℕ)
      (next : Bool → Fin (parityBDD order P.rhs).size),
      bddGetStep (parityBDD order P.rhs).nodes w = .branch x next →
      (x, !(y x)) ∈ Clause.exclude P.vars y := fun w x next hw =>
    Clause.mem_exclude.mpr ⟨hset ▸ List.mem_toFinset.mpr (parityBDD_branch_var_mem order P.rhs w x
      next hw), rfl⟩
  have hvarsC : ∀ l ∈ Clause.exclude P.vars y, l.1 < st.nextVar := fun l hl =>
    hvars l.1 (Clause.mem_exclude.mp hl).1
  tbddJustifyClause U (Clause.exclude P.vars y) y heval hcov hvarsC

/-- **Single-RUP justification of a parity conflict reason clause** (`main.tex:426-430, 617-620`).
-/
noncomputable def tbddJustifyConflictReason {φ : CNF ℕ} {st : ProofState φ}
    {order : List ℕ} (hnd : order.Nodup) {P : ParityEquation ℕ} (hset : order.toFinset = P.vars)
    (U : TBDD st.db (parityBDD order P.rhs))
    {T : List (Literal ℕ)} (hc : IsParityConflict P T)
    (hvars : ∀ v ∈ P.vars, v < st.nextVar) :
    ClauseDeriv st (conflictReasonClause P T) :=
  have heval : (parityBDD order P.rhs).eval (tracePhase T) = false := by
    rw [eval_parityBDD hnd P.rhs (tracePhase T), hset]
    exact beq_false_of_ne hc.parityOn_ne
  have hcov : ∀ (w : Fin (parityBDD order P.rhs).size) (x : ℕ)
      (next : Bool → Fin (parityBDD order P.rhs).size),
      bddGetStep (parityBDD order P.rhs).nodes w = .branch x next →
      (x, !(tracePhase T x)) ∈ conflictReasonClause P T := fun w x next hw =>
    mem_conflictReasonClause_iff.mpr
      ⟨hset ▸ List.mem_toFinset.mpr (parityBDD_branch_var_mem order P.rhs w x next hw), rfl⟩
  have hvarsC : ∀ l ∈ conflictReasonClause P T, l.1 < st.nextVar := fun l hl =>
    hvars l.1 (mem_conflictReasonClause_iff.mp hl).1
  tbddJustifyClause U (conflictReasonClause P T) (tracePhase T) heval hcov hvarsC

/-- **Single-RUP justification of a parity unit-propagation reason clause**
(`main.tex:430-434, 617-620`). -/
noncomputable def tbddJustifyUnitPropReason {φ : CNF ℕ} {st : ProofState φ}
    {order : List ℕ} (hnd : order.Nodup) {P : ParityEquation ℕ} (hset : order.toFinset = P.vars)
    (U : TBDD st.db (parityBDD order P.rhs))
    {T : List (Literal ℕ)} {u : ℕ} (hup : IsParityUnitProp P T u)
    (hvars : ∀ v ∈ P.vars, v < st.nextVar) :
    ClauseDeriv st (unitPropReasonClause P T u) :=
  let y : ℕ → Bool := Function.update (tracePhase T) u !(unitPropPhase P T u)
  have heval : (parityBDD order P.rhs).eval y = false := by
    rw [eval_parityBDD hnd P.rhs y, hset]
    exact beq_false_of_ne (unitProp_falsifying_parity_ne hup)
  have hcov : ∀ (w : Fin (parityBDD order P.rhs).size) (x : ℕ)
      (next : Bool → Fin (parityBDD order P.rhs).size),
      bddGetStep (parityBDD order P.rhs).nodes w = .branch x next →
      (x, !(y x)) ∈ unitPropReasonClause P T u := fun w x next hw =>
    mem_unitPropReasonClause_update_iff.mpr
      ⟨hset ▸ List.mem_toFinset.mpr (parityBDD_branch_var_mem order P.rhs w x next hw), rfl⟩
  have hvarsC : ∀ l ∈ unitPropReasonClause P T u, l.1 < st.nextVar := fun l hl =>
    hvars l.1 (mem_unitPropReasonClause_update_iff.mp hl).1
  tbddJustifyClause U (unitPropReasonClause P T u) y heval hcov hvarsC

/-- `tbddJustifyConflictReason` appends exactly one `ExtStep.addRup` step (`main.tex:619-620`). -/
theorem tbddJustifyConflictReason_single_rup {φ : CNF ℕ} {st : ProofState φ}
    {order : List ℕ} (hnd : order.Nodup) {P : ParityEquation ℕ} (hset : order.toFinset = P.vars)
    (U : TBDD st.db (parityBDD order P.rhs))
    {T : List (Literal ℕ)} (hc : IsParityConflict P T)
    (hvars : ∀ v ∈ P.vars, v < st.nextVar) :
    (tbddJustifyConflictReason hnd hset U hc hvars).state.steps.length = st.steps.length + 1 :=
  tbddJustifyClause_single_rup U _ _ _ _ _

/-- `tbddJustifyUnitPropReason` appends exactly one `ExtStep.addRup` step (`main.tex:619-620`). -/
theorem tbddJustifyUnitPropReason_single_rup {φ : CNF ℕ} {st : ProofState φ}
    {order : List ℕ} (hnd : order.Nodup) {P : ParityEquation ℕ} (hset : order.toFinset = P.vars)
    (U : TBDD st.db (parityBDD order P.rhs))
    {T : List (Literal ℕ)} {u : ℕ} (hup : IsParityUnitProp P T u)
    (hvars : ∀ v ∈ P.vars, v < st.nextVar) :
    (tbddJustifyUnitPropReason hnd hset U hup hvars).state.steps.length = st.steps.length + 1 :=
  tbddJustifyClause_single_rup U _ _ _ _ _

/-- **Pairwise parity `TBDD` summation** (`main.tex:588-597`): given `TBDD`s for `P_a` and `P_b`,
conjoins them via `tbddConjunction` and upgrades `parityBDD (sortedVars lt (P_a ⊕ P_b).vars)
(P_a ⊕ P_b).rhs` via `tbddUpgrade`. -/
def tbddParitySum {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    {st : ProofState φ} {P_a P_b : ParityEquation ℕ}
    (U_a : TBDD st.db (parityBDD (sortedVars lt P_a.vars) P_a.rhs))
    (U_b : TBDD st.db (parityBDD (sortedVars lt P_b.vars) P_b.rhs))
    (hvarsA : ∀ v ∈ P_a.vars, v < st.nextVar) (hvarsB : ∀ v ∈ P_b.vars, v < st.nextVar)
    (hUa : ∀ u, U_a.enc.extVar u < st.nextVar) (hUb : ∀ v, U_b.enc.extVar v < st.nextVar) :
    TBDDResult st (parityBDD (sortedVars lt (paritySum P_a P_b).vars) (paritySum P_a P_b).rhs) :=
  have hbddA : BDDVarsLt (parityBDD (sortedVars lt P_a.vars) P_a.rhs) st.nextVar :=
    varsLt_parityBDD (fun v hv => hvarsA v ((mem_sortedVars_iff lt P_a.vars v).mp hv)) P_a.rhs
  have hbddB : BDDVarsLt (parityBDD (sortedVars lt P_b.vars) P_b.rhs) st.nextVar :=
    varsLt_parityBDD (fun v hv => hvarsB v ((mem_sortedVars_iff lt P_b.vars v).mp hv)) P_b.rhs
  let conj := tbddConjunction lt U_a U_b hbddA hbddB hUa hUb
  let e₁ := conj.extends_st
  let P_c := paritySum P_a P_b
  let orderC := sortedVars lt P_c.vars
  let target := parityBDD orderC P_c.rhs
  have hordConj : BDDNodesOrdered lt (andBDD lt
      (parityBDD (sortedVars lt P_a.vars) P_a.rhs)
      (parityBDD (sortedVars lt P_b.vars) P_b.rhs)).nodes :=
    isOrderedBy_andBDD lt
      (isOrderedBy_parityBDD (sortedVars_pairwise lt P_a.vars) P_a.rhs)
      (isOrderedBy_parityBDD (sortedVars_pairwise lt P_b.vars) P_b.rhs)
  have hvarsC : ∀ v ∈ orderC, v < conj.state.nextVar := by
    intro v hv
    have hmem := (mem_sortedVars_iff lt P_c.vars v).mp hv
    rw [paritySum_vars, Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact lt_of_lt_of_le (hvarsA v ha) e₁.nextVar_le
    · exact lt_of_lt_of_le (hvarsB v hb) e₁.nextVar_le
  have himp : ∀ σ : ℕ → Bool,
      (andBDD lt (parityBDD (sortedVars lt P_a.vars) P_a.rhs)
        (parityBDD (sortedVars lt P_b.vars) P_b.rhs)).eval σ = true →
      target.eval σ = true := by
    intro σ hσ
    rw [eval_andBDD, Bool.and_eq_true, eval_parityBDD (sortedVars_nodup lt P_a.vars),
      eval_parityBDD (sortedVars_nodup lt P_b.vars), sortedVars_toFinset, sortedVars_toFinset,
      beq_iff_eq, beq_iff_eq] at hσ
    have hsum : satisfiesParity P_c σ :=
      satisfiesParity_paritySum ((satisfiesParity_iff P_a σ).mpr hσ.1)
        ((satisfiesParity_iff P_b σ).mpr hσ.2)
    dsimp only [target]
    rw [eval_parityBDD (sortedVars_nodup lt P_c.vars), sortedVars_toFinset,
      (satisfiesParity_iff P_c σ).mp hsum]
    exact beq_self_eq_true P_c.rhs
  let upg := tbddUpgrade lt conj.tbdd hordConj
    ((varsLt_andBDD lt hbddA hbddB).mono e₁.nextVar_le) conj.extVar_lt target
    (isOrderedBy_parityBDD (sortedVars_pairwise lt P_c.vars) P_c.rhs)
    (varsLt_parityBDD hvarsC P_c.rhs) himp
  { state := upg.state
    tbdd := upg.tbdd
    extends_st := e₁.trans upg.extends_st
    extVar_lt := upg.extVar_lt }

/-- Symmetric-difference size cost `#(P_a.vars ∆ P_b.vars)` minimized by `tbuddy`'s greedy
summation policy (`main.tex:612-615`). -/
def symmDiffCost (P_a P_b : ParityEquation ℕ) : ℕ :=
  #(P_a.vars ∆ P_b.vars)

/-- All ordered index pairs `(i, j)` with `i < j < m`. -/
def strictPairs (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange m).filterMap fun j => if i < j then some (i, j) else none

private theorem mem_strictPairs_iff {m : ℕ} (p : Fin m × Fin m) :
    p ∈ strictPairs m ↔ p.1 < p.2 := by
  rcases p with ⟨a, b⟩
  simp [strictPairs, List.mem_flatMap, List.mem_filterMap]

/-- **Greedy pair selection policy** (`main.tex:612-615`): given a list `es` of at least two parity
constraints, selects a pair `(i, j)` (`i < j`) minimizing `#((es[i]).vars ∆ (es[j]).vars)`. -/
def selectMinSymmDiffPair (es : List (ParityEquation ℕ)) (hlen : 2 ≤ es.length) :
    Fin es.length × Fin es.length :=
  let cost (p : Fin es.length × Fin es.length) : ℕ := symmDiffCost (es[p.1]) (es[p.2])
  let init : Fin es.length × Fin es.length := (⟨0, by omega⟩, ⟨1, by omega⟩)
  (strictPairs es.length).foldl (fun best p => if cost p < cost best then p else best) init

private theorem foldl_min_spec {α : Type*} (cost : α → ℕ) (xs : List α) (init : α) :
    let res := xs.foldl (fun best p => if cost p < cost best then p else best) init
    (res = init ∨ res ∈ xs) ∧ cost res ≤ cost init ∧ ∀ p ∈ xs, cost res ≤ cost p := by
  induction xs generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
  | cons x rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hle_x, hall⟩ := ih x
      refine ⟨?_, le_trans hle_x (le_of_lt hlt), fun p hp => ?_⟩
      · rcases hmem with heq | hrest
        · rw [heq]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem x hrest)
      · rcases List.mem_cons.mp hp with rfl | hrest
        · exact hle_x
        · exact hall p hrest
    · obtain ⟨hmem, hle_i, hall⟩ := ih init
      refine ⟨?_, hle_i, fun p hp => ?_⟩
      · rcases hmem with heq | hrest
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem x hrest)
      · rcases List.mem_cons.mp hp with rfl | hrest
        · omega
        · exact hall p hrest

/-- **Optimality of `selectMinSymmDiffPair`** (`main.tex:612-615`): the chosen pair `(i, j)`
satisfies `i < j` and achieves the global minimum of `#((es[i]).vars ∆ (es[j]).vars)` over all
`i' < j'`. -/
theorem selectMinSymmDiffPair_spec (es : List (ParityEquation ℕ)) (hlen : 2 ≤ es.length) :
    let p := selectMinSymmDiffPair es hlen
    p.1 < p.2 ∧
    ∀ (i j : Fin es.length), i < j →
      symmDiffCost (es[p.1]) (es[p.2]) ≤ symmDiffCost (es[i]) (es[j]) := by
  dsimp only [selectMinSymmDiffPair]
  have h := foldl_min_spec (fun p : Fin es.length × Fin es.length =>
    symmDiffCost (es[p.1]) (es[p.2])) (strictPairs es.length) (⟨0, by omega⟩, ⟨1, by omega⟩)
  refine ⟨?_, fun i j hij => h.2.2 (i, j) ((mem_strictPairs_iff (i, j)).mpr hij)⟩
  rcases h.1 with heq | hmem
  · rw [heq]; exact Nat.zero_lt_one
  · exact (mem_strictPairs_iff _).mp hmem

/-- Fold-sum of a list of parity constraints. -/
def listParitySum : List (ParityEquation ℕ) → ParityEquation ℕ
  | [] => emptyParity ℕ
  | P :: rest => paritySum P (listParitySum rest)

/-- One entry in the active parity-`TBDD` pool maintained during greedy summation. -/
structure ParityTBDDEntry {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt] (st : ProofState φ) where
  /-- Parity constraint represented by this entry. -/
  eq : ParityEquation ℕ
  /-- Trusted `parityBDD` for `eq` in `st.db`. -/
  tbdd : TBDD st.db (parityBDD (sortedVars lt eq.vars) eq.rhs)
  /-- All variables of `eq` are below `st.nextVar`. -/
  vars_lt : ∀ v ∈ eq.vars, v < st.nextVar
  /-- All extension variables of `tbdd` are below `st.nextVar`. -/
  extVar_lt : ∀ u, tbdd.enc.extVar u < st.nextVar

/-- Transport a `ParityTBDDEntry` across a monotone `ProofState` extension. -/
def ParityTBDDEntry.weaken {φ : CNF ℕ} {lt : ℕ → ℕ → Prop}
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt] {st₁ st₂ : ProofState φ}
    (e : ParityTBDDEntry lt st₁) (hext : st₁.Extends st₂) : ParityTBDDEntry lt st₂ where
  eq := e.eq
  tbdd := weakenTBDD e.tbdd hext.lookup_mono
  vars_lt := fun v hv => lt_of_lt_of_le (e.vars_lt v hv) hext.nextVar_le
  extVar_lt := fun u => lt_of_lt_of_le (by
    simpa [weakenTBDD, EncodedNodes.extVar_weaken] using e.extVar_lt u) hext.nextVar_le

/-- Remove element at index `k` from list `xs`. -/
private def removeAt {α : Type*} : (xs : List α) → Fin xs.length → List α
  | [], k => k.elim0
  | _ :: rest, ⟨0, _⟩ => rest
  | x :: rest, ⟨k + 1, hk⟩ => x :: removeAt rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem length_removeAt {α : Type*} (xs : List α) (k : Fin xs.length) :
    (removeAt xs k).length + 1 = xs.length := by
  induction xs with
  | nil => exact k.elim0
  | cons x rest ih =>
    rcases k with ⟨_ | k, hk⟩
    · rfl
    · simp only [removeAt, List.length_cons]
      have := ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      omega

private theorem listParitySum_removeAt (xs : List (ParityEquation ℕ)) (k : Fin xs.length) :
    paritySum (xs[k]) (listParitySum (removeAt xs k)) = listParitySum xs := by
  induction xs with
  | nil => exact k.elim0
  | cons x rest ih =>
    rcases k with ⟨_ | k, hk⟩
    · rfl
    · have hget : (x :: rest)[(⟨k + 1, hk⟩ : Fin (x :: rest).length)] =
          rest[(⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin rest.length)] := rfl
      rw [hget]
      simp only [removeAt, listParitySum]
      rw [← paritySum_assoc, paritySum_comm _ x, paritySum_assoc,
        ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

private theorem map_removeAt {α β : Type*} (f : α → β) (xs : List α) (k : Fin xs.length) :
    (removeAt xs k).map f = removeAt (xs.map f) ⟨k.1, by simp [k.isLt]⟩ := by
  induction xs with
  | nil => exact k.elim0
  | cons x rest ih =>
    rcases k with ⟨_ | k, hk⟩
    · rfl
    · simp only [removeAt, List.map_cons]
      congr 1
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- **Greedy pairwise summation of a pool of parity `TBDD`s** (`main.tex:607-615`): repeatedly
selects the pair minimizing `#((P_a).vars ∆ (P_b).vars)` via `selectMinSymmDiffPair`, merges
them with `tbddParitySum`, and terminates with a single `TBDD` representing
`listParitySum (entries.map ParityTBDDEntry.eq)`. -/
def tbddGreedySumList {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt] :
    (st : ProofState φ) → (entries : List (ParityTBDDEntry lt st)) →
    TBDDResult st (parityBDD (sortedVars lt (listParitySum (entries.map (·.eq))).vars)
      (listParitySum (entries.map (·.eq))).rhs)
  | st, [] =>
    have hbdd : parityBDD (sortedVars lt (listParitySum []).vars) (listParitySum []).rhs =
        BranchingProgram.const ℕ Bool true := by
      simp only [listParitySum, emptyParity_vars, emptyParity_rhs, sortedVars_empty, parityBDD_nil]
      rfl
    hbdd ▸ tbddTrue st
  | st, [e] =>
    have heq : listParitySum [e.eq] = e.eq := paritySum_empty e.eq
    heq ▸
      { state := st
        tbdd := e.tbdd
        extends_st := ProofState.Extends.refl st
        extVar_lt := e.extVar_lt }
  | st, e₀ :: e₁ :: rest =>
    let entries := e₀ :: e₁ :: rest
    let eqs := entries.map (·.eq)
    have hlen : 2 ≤ eqs.length := by simp [eqs, entries]
    let p := selectMinSymmDiffPair eqs hlen
    have hp_spec : p.1.1 < p.2.1 := (selectMinSymmDiffPair_spec eqs hlen).1
    have hlen_eq : eqs.length = entries.length := List.length_map _
    let i : Fin entries.length := ⟨p.1.1, hlen_eq ▸ p.1.isLt⟩
    let j : Fin entries.length := ⟨p.2.1, hlen_eq ▸ p.2.isLt⟩
    let ea := entries[i]
    let eb := entries[j]
    let sumRes := tbddParitySum lt ea.tbdd eb.tbdd ea.vars_lt eb.vars_lt ea.extVar_lt eb.extVar_lt
    let eExt := sumRes.extends_st
    have hsum_vars_lt : ∀ v ∈ (paritySum ea.eq eb.eq).vars, v < sumRes.state.nextVar := by
      intro v hv
      rw [paritySum_vars, Finset.mem_symmDiff] at hv
      rcases hv with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact lt_of_lt_of_le (ea.vars_lt v ha) eExt.nextVar_le
      · exact lt_of_lt_of_le (eb.vars_lt v hb) eExt.nextVar_le
    let eMerged : ParityTBDDEntry lt sumRes.state :=
      { eq := paritySum ea.eq eb.eq
        tbdd := sumRes.tbdd
        vars_lt := hsum_vars_lt
        extVar_lt := sumRes.extVar_lt }
    let rem1 := removeAt entries j
    have hrem1_len : rem1.length + 1 = entries.length := length_removeAt entries j
    have hi_lt_rem1 : i.1 < rem1.length := by
      have hij : i.1 < j.1 := hp_spec
      have hj : j.1 < entries.length := j.isLt
      omega
    let rem2 := removeAt rem1 ⟨i.1, hi_lt_rem1⟩
    have hrem2_len : rem2.length + 1 = rem1.length := length_removeAt rem1 ⟨i.1, hi_lt_rem1⟩
    let nextEntries : List (ParityTBDDEntry lt sumRes.state) :=
      eMerged :: rem2.map (fun e => e.weaken eExt)
    have hdec : nextEntries.length < entries.length := by
      simp only [nextEntries, List.length_cons, List.length_map]
      omega
    have heq_sum : listParitySum (nextEntries.map (·.eq)) = listParitySum eqs := by
      have hmap_weaken : (rem2.map (fun e => e.weaken eExt)).map (·.eq) = rem2.map (·.eq) := by
        simp [List.map_map, Function.comp_def, ParityTBDDEntry.weaken]
      have hget_rem1 : (rem1.map (·.eq))[i.1]'(by simpa using hi_lt_rem1) = ea.eq := by
        have hrem1_get : ∀ (xs : List (ParityTBDDEntry lt st)) (jj : Fin xs.length)
            (ii : ℕ) (hii : ii < jj.1),
            (removeAt xs jj)[ii]'(by have := length_removeAt xs jj; have := jj.isLt; omega) =
              xs[ii]'(lt_trans hii jj.isLt) := by
          intro xs
          induction xs with
          | nil => intro jj; exact jj.elim0
          | cons x xs ih =>
            intro jj ii hii
            rcases jj with ⟨_ | k, hk⟩
            · exact (Nat.not_lt_zero ii hii).elim
            · rcases ii with _ | ii
              · rfl
              · exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ii (Nat.lt_of_succ_lt_succ hii)
        simp only [List.getElem_map]
        exact congrArg (·.eq) (hrem1_get entries j i.1 hp_spec)
      simp only [nextEntries, List.map_cons, listParitySum, hmap_weaken, eMerged]
      rw [map_removeAt, paritySum_assoc, paritySum_comm eb.eq _, ← paritySum_assoc]
      have hrem1_sum : paritySum ea.eq (listParitySum (removeAt (rem1.map (·.eq))
          ⟨i.1, by simpa using hi_lt_rem1⟩)) = listParitySum (rem1.map (·.eq)) := by
        rw [← hget_rem1]
        exact listParitySum_removeAt (rem1.map (·.eq)) ⟨i.1, by simpa using hi_lt_rem1⟩
      change paritySum (paritySum ea.eq (listParitySum (removeAt (rem1.map (·.eq))
          ⟨i.1, by simpa using hi_lt_rem1⟩))) eb.eq = listParitySum eqs
      rw [hrem1_sum, map_removeAt]
      have hget_j : eqs[j.1]'(by simp [eqs, j.isLt]) = eb.eq := by
        simp [eqs, eb]
      rw [paritySum_comm _ eb.eq, ← hget_j]
      exact listParitySum_removeAt eqs ⟨j.1, by simp [eqs, j.isLt]⟩
    let recRes := tbddGreedySumList lt sumRes.state nextEntries
    heq_sum ▸
      { state := recRes.state
        tbdd := recRes.tbdd
        extends_st := eExt.trans recRes.extends_st
        extVar_lt := recRes.extVar_lt }
termination_by _ entries => entries.length
decreasing_by exact hdec

theorem listParitySum_eq_subsetParitySum {ι : Type*}
    (P : ι → ParityEquation ℕ) (S : Finset ι) :
    listParitySum (S.toList.map P) = subsetParitySum P S := by
  classical
  suffices ∀ (xs : List ι), xs.Nodup →
      listParitySum (xs.map P) = subsetParitySum P xs.toFinset by
    simpa using this S.toList (Finset.nodup_toList S)
  intro xs hnd
  induction xs with
  | nil => simp [listParitySum]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ rest.toFinset := by simpa using hnd.1
    simp only [List.map_cons, listParitySum, List.toFinset_cons]
    rw [ih hnd.2, subsetParitySum_insert P ha]

end ParityReasonAndSums

/-! ### End-to-End Gauss–Jordan + Shadow Matrix + TBDD Proof Generation -/

section EndToEnd

/-- Embed a `ParityEquation (Fin n)` into `ParityEquation ℕ` via `Fin.val`. -/
def liftParityEq {n : ℕ} (P : ParityEquation (Fin n)) : ParityEquation ℕ :=
  ⟨P.vars.image Fin.val, P.rhs⟩

theorem liftParityEq_empty (n : ℕ) : liftParityEq (emptyParity (Fin n)) = emptyParity ℕ :=
  parityEquation_ext (by simp [liftParityEq]) (by simp [liftParityEq])

theorem liftParityEq_infeasible (n : ℕ) :
    liftParityEq (infeasibleParity (Fin n)) = infeasibleParity ℕ :=
  parityEquation_ext (by simp [liftParityEq]) (by simp [liftParityEq])

theorem liftParityEq_paritySum {n : ℕ} (P₁ P₂ : ParityEquation (Fin n)) :
    liftParityEq (paritySum P₁ P₂) = paritySum (liftParityEq P₁) (liftParityEq P₂) := by
  refine parityEquation_ext ?_ (by simp [liftParityEq])
  ext k
  simp only [liftParityEq, paritySum_vars, Finset.mem_symmDiff, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩
    · left; exact ⟨⟨a, h1, rfl⟩, fun ⟨b, hb, hba⟩ => h2 (Fin.ext hba ▸ hb)⟩
    · right; exact ⟨⟨a, h1, rfl⟩, fun ⟨b, hb, hba⟩ => h2 (Fin.ext hba ▸ hb)⟩
  · rintro (⟨⟨a, h1, rfl⟩, h2⟩ | ⟨⟨a, h1, rfl⟩, h2⟩)
    · exact ⟨a, Or.inl ⟨h1, fun h => h2 ⟨a, h, rfl⟩⟩, rfl⟩
    · exact ⟨a, Or.inr ⟨h1, fun h => h2 ⟨a, h, rfl⟩⟩, rfl⟩

theorem liftParityEq_subsetParitySum {ι : Type*} {n : ℕ}
    (P : ι → ParityEquation (Fin n)) (S : Finset ι) :
    liftParityEq (subsetParitySum P S) = subsetParitySum (fun i => liftParityEq (P i)) S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [liftParityEq_empty]
  | @insert i S hi ih =>
    rw [subsetParitySum_insert P hi, liftParityEq_paritySum, ih,
      subsetParitySum_insert (fun j => liftParityEq (P j)) hi]

private theorem lt_foldl_max_succ_aux (xs : List ℕ) (a : ℕ) :
    (∀ x ∈ xs, x < xs.foldl max a + 1) ∧ a < xs.foldl max a + 1 := by
  induction xs generalizing a with
  | nil => exact ⟨fun _ h => by simp at h, Nat.lt_succ_self a⟩
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hys
      · exact lt_of_le_of_lt (le_max_right a x) h2
      · exact h1 x hys
    · exact lt_of_le_of_lt (le_max_left a y) h2

private def mkInitState (φ : CNF ℕ) (bound : ℕ) : ProofState φ where
  steps := []
  db := φ.lratDB
  nextId := φ.length + 1
  nextVar := max (φ.vars.foldl max 0 + 1) bound
  initBound := max (φ.vars.foldl max 0 + 1) bound
  initBound_le := le_rfl
  valid := checkExtSteps_nil φ.lratDB
  extVarGe := fun _ h => by simp at h
  id_lt := fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlen : p.2 < φ.length :=
      (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    exact Nat.add_lt_add_right hlen 1
  var_lt := fun e he l hl => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hp_mem : p.1 ∈ φ := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    have hlv : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨p.1, hp_mem, l.2, hl⟩
    exact lt_of_lt_of_le ((lt_foldl_max_succ_aux φ.vars 0).1 l.1 hlv) (le_max_left _ _)
  origVar_lt := fun v hv =>
    lt_of_lt_of_le ((lt_foldl_max_succ_aux φ.vars 0).1 v hv) (le_max_left _ _)

private theorem mem_cnf_exists_lratDB_lookup {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) :
    ∃ id : ℕ, φ.lratDB.lookup id = some c := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hc
  refine ⟨k + 1, ?_⟩
  have haux : ∀ (l : List (Clause ℕ)) (off : ℕ) (idx : ℕ) (hidx : idx < l.length),
      ((l.zipIdx off).map fun p => (p.2 + 1, p.1)).lookup (off + idx + 1) = some l[idx] := by
    intro l
    induction l with
    | nil => intro _ _ hidx; simp at hidx
    | cons a rest ih =>
      intro off idx hidx
      rcases idx with _ | idx
      · simp [List.zipIdx]
      · simp only [List.zipIdx, List.map_cons, List.lookup]
        have hne : (off + (idx + 1) + 1 == off + 1) = false := beq_false_of_ne (by omega)
        rw [hne]
        have heq : off + (idx + 1) + 1 = (off + 1) + idx + 1 := by omega
        rw [heq]
        exact ih (off + 1) idx (Nat.lt_of_succ_lt_succ hidx)
  have h := haux φ 0 k hk
  simpa [CNF.lratDB, hget] using h

private noncomputable def buildInitialPool {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    {ι : Type*} (P : ι → ParityEquation ℕ) :
    (st : ProofState φ) → (xs : List ι) →
    (∀ i ∈ xs, ∀ v ∈ (P i).vars, v < st.nextVar) →
    (∀ i ∈ xs, ∀ c ∈ CNF.parityOnEq (P i).vars (P i).rhs, ∃ id, st.db.lookup id = some c) →
    (st' : ProofState φ) × (entries : List (ParityTBDDEntry lt st')) ×'
      (st.Extends st' ∧ entries.map (·.eq) = xs.map P)
  | st, [], _, _ => ⟨st, [], ProofState.Extends.refl st, rfl⟩
  | st, i :: rest, hvars, hids =>
    let resI := tbddInitialParity lt st (P i) (hvars i List.mem_cons_self)
      (fun c hc =>
        let hex := hids i List.mem_cons_self c hc
        ⟨hex.choose, hex.choose_spec⟩)
    let e₁ := resI.extends_st
    let entryI : ParityTBDDEntry lt resI.state :=
      { eq := P i
        tbdd := resI.tbdd
        vars_lt := fun v hv => lt_of_lt_of_le (hvars i List.mem_cons_self v hv) e₁.nextVar_le
        extVar_lt := resI.extVar_lt }
    let ⟨st₂, restEntries, e₂, hmap⟩ := buildInitialPool lt P resI.state rest
      (fun j hj v hv => lt_of_lt_of_le (hvars j (List.mem_cons_of_mem i hj) v hv) e₁.nextVar_le)
      (fun j hj c hc =>
        let ⟨id, hid⟩ := hids j (List.mem_cons_of_mem i hj) c hc
        ⟨id, e₁.lookup_mono _ _ hid⟩)
    ⟨st₂, entryI.weaken e₂ :: restEntries, e₁.trans e₂, by
      simp [ParityTBDDEntry.weaken, entryI, hmap]⟩

/-- Construct a `TBDD` for `subsetParitySum P S` from active initial clausal encodings using
`tbddInitialParity` and `tbddGreedySumList` (`main.tex:478-496, 583-615`). -/
noncomputable def tbddSubsetParitySum {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    {ι : Type*} (P : ι → ParityEquation ℕ) (S : Finset ι)
    (st : ProofState φ)
    (hvars : ∀ i ∈ S, ∀ v ∈ (P i).vars, v < st.nextVar)
    (hids : ∀ i ∈ S, ∀ c ∈ CNF.parityOnEq (P i).vars (P i).rhs, ∃ id, st.db.lookup id = some c) :
    TBDDResult st
      (parityBDD (sortedVars lt (subsetParitySum P S).vars) (subsetParitySum P S).rhs) :=
  let ⟨st₁, entries, e₁, hmap⟩ := buildInitialPool lt P st S.toList
    (fun i hi => hvars i (Finset.mem_toList.mp hi))
    (fun i hi => hids i (Finset.mem_toList.mp hi))
  let sumRes := tbddGreedySumList lt st₁ entries
  have heq : listParitySum (entries.map (·.eq)) = subsetParitySum P S := by
    rw [hmap, listParitySum_eq_subsetParitySum P S]
  heq ▸
    { state := sumRes.state
      tbdd := sumRes.tbdd
      extends_st := e₁.trans sumRes.extends_st
      extVar_lt := sumRes.extVar_lt }

/-- **End-to-End Gauss–Jordan + Shadow Matrix + TBDD Reason-Clause Justification**
(`main.tex:419-434, 510-514, 583-620`): given an input CNF `φ` containing the clausal encodings
of the rows of an initial parity matrix `M₀`, after ANY sequence of mirrored Gauss–Jordan row
operations `ops`, every conflict or unit-propagation reason clause from any row `i` is
constructively justified in `φ.lratDB` from ONLY the shadow matrix's origin subset
`S = originSet shadow i`, ending in a single `addRup` step. -/
theorem endToEnd_gaussJordan_reason_justification {m n : ℕ} {φ : CNF ℕ}
    (M₀ : Matrix (Fin m) (Fin (n + 1)) (ZMod 2))
    (hφ : ∀ j : Fin m,
      let Pj := liftParityEq (parityEquationOfRow (M₀ j))
      ∀ c ∈ CNF.parityOnEq Pj.vars Pj.rhs, c ∈ φ)
    (ops : List (RowOp (Fin m))) (i : Fin m) :
    let sm := applyRowOps ops (ShadowedMatrix.init M₀)
    let Q := liftParityEq (parityEquationOfRow (sm.parity i))
    (∀ T : List (Literal ℕ), IsParityConflict Q T →
      ∃ (steps : List ExtStep) (db : List (ℕ × Clause ℕ)) (id : ℕ),
        checkExtSteps φ.lratDB steps = some db ∧
        db.lookup id = some (conflictReasonClause Q T)) ∧
    (∀ (T : List (Literal ℕ)) (u : ℕ), IsParityUnitProp Q T u →
      ∃ (steps : List ExtStep) (db : List (ℕ × Clause ℕ)) (id : ℕ),
        checkExtSteps φ.lratDB steps = some db ∧
        db.lookup id = some (unitPropReasonClause Q T u)) := by
  intro sm Q
  let st₀ := mkInitState φ n
  let P : Fin m → ParityEquation ℕ := fun j => liftParityEq (parityEquationOfRow (M₀ j))
  let S : Finset (Fin m) := originSet sm.shadow i
  have hQ_eq : Q = subsetParitySum P S := by
    dsimp only [Q, sm, P, S]
    rw [parityEquation_row_eq_subsetParitySum M₀ ops i, liftParityEq_subsetParitySum]
  have hvars : ∀ j ∈ S, ∀ v ∈ (P j).vars, v < st₀.nextVar := by
    intro j _ v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact lt_of_lt_of_le k.isLt (le_max_right _ _)
  have hids : ∀ j ∈ S, ∀ c ∈ CNF.parityOnEq (P j).vars (P j).rhs,
      ∃ id, st₀.db.lookup id = some c :=
    fun j _ c hc => mem_cnf_exists_lratDB_lookup (hφ j c hc)
  let tbddRes := tbddSubsetParitySum (· < ·) P S st₀ hvars hids
  have hQ_vars_lt : ∀ v ∈ Q.vars, v < tbddRes.state.nextVar := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    have hlt₀ : k.1 < st₀.nextVar := lt_of_lt_of_le k.isLt (le_max_right _ _)
    exact lt_of_lt_of_le hlt₀ tbddRes.extends_st.nextVar_le
  have htbddQ : TBDD tbddRes.state.db (parityBDD (sortedVars (· < ·) Q.vars) Q.rhs) :=
    hQ_eq.symm ▸ tbddRes.tbdd
  constructor
  · intro T hc
    let d := tbddJustifyConflictReason (sortedVars_nodup (· < ·) Q.vars)
      (sortedVars_toFinset (· < ·) Q.vars) htbddQ hc hQ_vars_lt
    exact ⟨d.state.steps, d.state.db, d.clauseId, d.state.valid, d.lookup_eq⟩
  · intro T u hup
    let d := tbddJustifyUnitPropReason (sortedVars_nodup (· < ·) Q.vars)
      (sortedVars_toFinset (· < ·) Q.vars) htbddQ hup hQ_vars_lt
    exact ⟨d.state.steps, d.state.db, d.clauseId, d.state.valid, d.lookup_eq⟩

/-- **End-to-End Gauss–Jordan + Shadow Matrix + TBDD Refutation Theorem**
(`main.tex:178-181, 455-458, 510-514, 583-620`): if an input CNF `φ` contains the clausal
encodings of an unsatisfiable binary parity system `M₀`, then shadowed Gauss–Jordan elimination
identifies an infeasible origin subset `S`, greedy pairwise `TBDD` summation builds the leaf-zero
`TBDD` `Ṫ₀`, and `TBDD.refute_of_leafZero` emits an explicit verified extended clausal refutation
(`checkExtRefutation φ steps = true`) proving `¬ φ.Satisfiable`. -/
theorem endToEnd_gaussJordan_tbdd_refutation {m n : ℕ} {φ : CNF ℕ}
    (M₀ : Matrix (Fin m) (Fin (n + 1)) (ZMod 2))
    (hφ : ∀ j : Fin m,
      let Pj := liftParityEq (parityEquationOfRow (M₀ j))
      ∀ c ∈ CNF.parityOnEq Pj.vars Pj.rhs, c ∈ φ)
    (hunsat : ∀ σ : Fin n → Bool, ¬ MatrixSatisfiedBy M₀ σ) :
    ∃ steps : List ExtStep, checkExtRefutation φ steps = true ∧ ¬ φ.Satisfiable := by
  obtain ⟨i, hi⟩ := (unsat_iff_exists_infeasible_row_reduceVars M₀).mp hunsat
  have hcert := infeasible_origin_certificate M₀ hi
  let S : Finset (Fin m) := originSet (shadowedReduceVars M₀).shadow i
  let P : Fin m → ParityEquation ℕ := fun j => liftParityEq (parityEquationOfRow (M₀ j))
  have hsum_infeas : subsetParitySum P S = infeasibleParity ℕ := by
    dsimp only [P, S]
    rw [← liftParityEq_subsetParitySum, hcert, liftParityEq_infeasible]
  let st₀ := mkInitState φ n
  have hvars : ∀ j ∈ S, ∀ v ∈ (P j).vars, v < st₀.nextVar := by
    intro j _ v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact lt_of_lt_of_le k.isLt (le_max_right _ _)
  have hids : ∀ j ∈ S, ∀ c ∈ CNF.parityOnEq (P j).vars (P j).rhs,
      ∃ id, st₀.db.lookup id = some c :=
    fun j _ c hc => mem_cnf_exists_lratDB_lookup (hφ j c hc)
  let tbddRes := tbddSubsetParitySum (· < ·) P S st₀ hvars hids
  have hbdd_zero :
      parityBDD (sortedVars (· < ·) (subsetParitySum P S).vars) (subsetParitySum P S).rhs =
        BranchingProgram.const ℕ Bool false := by
    rw [hsum_infeas, infeasibleParity_vars, infeasibleParity_rhs, sortedVars_empty, parityBDD_nil]
    rfl
  let Uzero : TBDD tbddRes.state.db (BranchingProgram.const ℕ Bool false) :=
    hbdd_zero ▸ tbddRes.tbdd
  have hzero : bddGetStep (BranchingProgram.const ℕ Bool false).nodes
      (BranchingProgram.const ℕ Bool false).start = .sink false := by
    have hv0 : (BranchingProgram.const ℕ Bool false).start = Fin.last 0 := Fin.ext rfl
    rw [hv0]
    dsimp only [BranchingProgram.const]
    rw [bddGetStep_node_last, stepMapNode_sink]
  exact ⟨_, Uzero.refute_of_leafZero hzero⟩

/-- Concrete 3-variable, 3-constraint unsatisfiable parity matrix (`x₀ ⊕ x₁ = 1`, `x₁ ⊕ x₂ = 1`,
`x₀ ⊕ x₂ = 1`) for the non-degenerate end-to-end refutation witness. -/
def triangleParityMatrix : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1

/-- Clausal encoding of `triangleParityMatrix` as a concrete `CNF ℕ`. -/
noncomputable def triangleParityCNF : CNF ℕ :=
  (List.finRange 3).flatMap fun j =>
    let Pj := liftParityEq (parityEquationOfRow (triangleParityMatrix j))
    CNF.parityOnEq Pj.vars Pj.rhs

/-- **Concrete non-degenerate end-to-end witness**: `triangleParityCNF` (3 variables, 3 parity
constraints) satisfies all hypotheses of `endToEnd_gaussJordan_tbdd_refutation` and produces a
checker-verified extended clausal refutation proving `¬ triangleParityCNF.Satisfiable`. -/
theorem triangle_endToEnd_tbdd_refutation :
    ∃ steps : List ExtStep,
      checkExtRefutation triangleParityCNF steps = true ∧ ¬ triangleParityCNF.Satisfiable := by
  refine endToEnd_gaussJordan_tbdd_refutation triangleParityMatrix ?_ ?_
  · intro j
    dsimp only
    intro c hc
    simp only [triangleParityCNF, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨j, hc⟩
  · intro σ hσ
    rw [matrixSatisfiedBy_iff] at hσ
    have h0 := hσ 0
    have h1 := hσ 1
    have h2 := hσ 2
    simp only [triangleParityMatrix, Matrix.of_apply, Fin.sum_univ_three] at h0 h1 h2
    have hsum : (boolToZMod2 (σ 0) + boolToZMod2 (σ 1)) +
        (boolToZMod2 (σ 1) + boolToZMod2 (σ 2)) +
        (boolToZMod2 (σ 0) + boolToZMod2 (σ 2)) = (1 : ZMod 2) + 1 + 1 := by
      have e0 : boolToZMod2 (σ 0) + boolToZMod2 (σ 1) = 1 := by simpa using h0
      have e1 : boolToZMod2 (σ 1) + boolToZMod2 (σ 2) = 1 := by simpa using h1
      have e2 : boolToZMod2 (σ 0) + boolToZMod2 (σ 2) = 1 := by simpa using h2
      rw [e0, e1, e2]
    cases h0v : σ 0 <;> cases h1v : σ 1 <;> cases h2v : σ 2 <;>
      simp only [h0v, h1v, h2v, boolToZMod2_false, boolToZMod2_true] at hsum <;>
      exact absurd hsum (by decide)

end EndToEnd

end Papers.arxiv_2304_04292
