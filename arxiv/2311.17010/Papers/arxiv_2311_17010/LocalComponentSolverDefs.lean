module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
public import Papers.arxiv_2311_17010.LadderStructure
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Local Component Solver (`O(r)` Ladder DP + Small-Component Enumeration)

Combines the `O(1)` subset enumerator `optLocalCoverSmall` (for hexagons and ladders of length
`≤ 4`) with an exact `O(r)` `8`-state dynamic program `optLocalCoverLadder` (for ladders of length
`≥ 5`) to solve `IsLocalCompCover inst c S` exactly in polynomial time for every valid chain
component `c` and corner subset `S`.

## Main definitions

* `Papers.arxiv_2311_17010.optLocalCoverLadder`: exact `O(r)` DP solver for ladders of length
  `r ≥ 5`.
* `Papers.arxiv_2311_17010.optLocalCover`: unified polynomial-time exact local component solver.

## Main results

* `Papers.arxiv_2311_17010.optLocalCover_none_iff`, `optLocalCover_some_spec`.
-/

public section

namespace Papers.arxiv_2311_17010

/-- All `4` Boolean pairs. -/
@[expose] def allBools2 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- All `8` Boolean triples. -/
@[expose] def allBools3 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- All `64` `(state, move)` DP transitions. -/
@[expose] def allTransitions : List ((Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  allBools3.flatMap fun st => allBools3.map fun mv => (st, mv)

lemma mem_allBools2 (a b : Bool) : (a, b) ∈ allBools2 := by
  cases a <;> cases b <;> decide

lemma mem_allBools3 (a b c : Bool) : (a, b, c) ∈ allBools3 := by
  cases a <;> cases b <;> cases c <;> decide

lemma mem_allTransitions (st mv : Bool × Bool × Bool) : (st, mv) ∈ allTransitions :=
  List.mem_flatMap.mpr ⟨st, mem_allBools3 _ _ _, List.mem_map_of_mem (mem_allBools3 _ _ _)⟩

/-- `8`-state index for `(covU, covV, hasRung) : Bool × Bool × Bool`. -/
@[expose] def stateIdx (covU covV hasRung : Bool) : Fin 8 :=
  ⟨(if covU then 4 else 0) + (if covV then 2 else 0) + (if hasRung then 1 else 0), by
    cases covU <;> cases covV <;> cases hasRung <;> decide⟩

lemma stateIdx_inj {a₁ b₁ c₁ a₂ b₂ c₂ : Bool}
    (h : stateIdx a₁ b₁ c₁ = stateIdx a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hv := congrArg Fin.val h
  unfold stateIdx at hv
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> simp at hv ⊢

/-- Transition feasibility predicate for rung `i` of the `8`-state ladder DP. -/
@[expose] def ladderTransOk (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hv : v.length = u.length)
    (blast : Bool) (i : ℕ) (hi : i + 1 < u.length)
    (covU covV hasRung pTop pBot pRung : Bool) : Bool :=
  let ui := u[i]'(by omega); let vi := v[i]'(by omega)
  let ui1 := u[i + 1]'hi; let vi1 := v[i + 1]'(by omega)
  let eTop := s(ui, ui1); let eBot := s(vi, vi1); let eRung := s(ui1, vi1)
  let needU := decide (inst.graph.degree ui = 3 ∧ ui ∉ S)
  let needV := decide (inst.graph.degree vi = 3 ∧ vi ∉ S)
  let isLast := decide (i + 1 = u.length - 1)
  let links := internalLinks inst c
  (!pTop || decide (eTop ∈ links)) && (!pBot || decide (eBot ∈ links)) &&
    (!pRung || decide (eRung ∈ links)) && (!isLast || decide (pRung = blast)) &&
    (!needU || covU || pTop) && (!needV || covV || pBot) &&
    (hasRung || pTop || pBot || pRung)

/-- Single transition update of the `8`-state ladder DP table. -/
@[expose] def ladderDPStepOne (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (_hu : 2 ≤ u.length) (hv : v.length = u.length)
    (blast : Bool) (i : ℕ) (hi : i + 1 < u.length)
    (table : Fin 8 → Option (Finset (Sym2 (Fin inst.n))))
    (acc : Fin 8 → Option (Finset (Sym2 (Fin inst.n))))
    (tr : (Bool × Bool × Bool) × (Bool × Bool × Bool)) :
    Fin 8 → Option (Finset (Sym2 (Fin inst.n))) :=
  let (covU, covV, hasRung) := tr.1
  let (pTop, pBot, pRung) := tr.2
  let eTop := s(u[i]'(by omega), u[i + 1]'hi)
  let eBot := s(v[i]'(by omega), v[i + 1]'(by omega))
  let eRung := s(u[i + 1]'hi, v[i + 1]'(by omega))
  match table (stateIdx covU covV hasRung) with
  | none => acc
  | some F_prev =>
    if ladderTransOk inst c S u v hv blast i hi covU covV hasRung pTop pBot pRung then
      let F1 := if pTop then insert eTop F_prev else F_prev
      let F2 := if pBot then insert eBot F1 else F1
      let F3 := if pRung then insert eRung F2 else F2
      let idx' := stateIdx (pTop || pRung) (pBot || pRung) pRung
      fun s => if s = idx' then betterOptCover inst (acc s) (some F3) else acc s
    else acc

/-- One rung transition of the `8`-state ladder DP from rung `i` to rung `i + 1`. -/
@[expose] def ladderDPStep (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length)
    (blast : Bool) (i : ℕ) (hi : i + 1 < u.length)
    (table : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))) :
    Fin 8 → Option (Finset (Sym2 (Fin inst.n))) :=
  allTransitions.foldl (ladderDPStepOne inst c S u v hu hv blast i hi table) (fun _ => none)

/-- Final aggregation step over `(covUr, covVr)` in the `8`-state ladder DP. -/
@[expose] def ladderDPFinalStep (inst : ObstructionCoverInstance 4)
    (needUr needVr endCovU endCovV blast : Bool)
    (tFin : Fin 8 → Option (Finset (Sym2 (Fin inst.n))))
    (acc : Option (Finset (Sym2 (Fin inst.n)))) (st : Bool × Bool) :
    Option (Finset (Sym2 (Fin inst.n))) :=
  if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
    betterOptCover inst acc (tFin (stateIdx st.1 st.2 blast))
  else acc

/-- Recursive rung-sweep worker for `ladderDPBranch`: iterates `ladderDPStep` from rung `k`
through rung `u.length - 1`. -/
@[expose] def ladderDPBranchGo (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length) (blast : Bool)
    (k : ℕ) (_hk : k < u.length)
    (tbl : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))) :
    Fin 8 → Option (Finset (Sym2 (Fin inst.n))) :=
  if hlt : k + 1 < u.length then
    ladderDPBranchGo inst c S u v hu hv blast (k + 1) hlt
      (ladderDPStep inst c S u v hu hv blast k hlt tbl)
  else tbl
termination_by u.length - 1 - k

/-- Runs the `8`-state DP for a fixed choice of end-to-end links `endList` and end rungs
`(b0, blast)`. -/
@[expose] def ladderDPBranch (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length)
    (endList : List (Sym2 (Fin inst.n))) (b0 blast : Bool) :
    Option (Finset (Sym2 (Fin inst.n))) :=
  let u0 := u[0]'(by omega); let v0 := v[0]'(by omega)
  let ur := u[u.length - 1]'(by omega); let vr := v[v.length - 1]'(by omega)
  let eR0 := s(u0, v0); let eRl := s(ur, vr)
  let links := internalLinks inst c
  if (b0 && !decide (eR0 ∈ links)) || (blast && !decide (eRl ∈ links)) then none
  else
    let F_end := endList.toFinset
    let F_init := if b0 then insert eR0 F_end else F_end
    let F_close := if blast then insert eRl F_init else F_init
    let ends4 := [u0, v0, ur, vr]
    let closeOk := ends4.all fun a => ends4.all fun b => ends4.all fun c' => ends4.all fun d =>
      if decide (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
          inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
          inst.graph.Adj c' d ∧ inst.graph.Adj d a) then
        decide (s(a, b) ∈ F_close ∨ s(b, c') ∈ F_close ∨ s(c', d) ∈ F_close ∨ s(d, a) ∈ F_close)
      else true
    if !closeOk then none
    else
      let covU0 := b0 || endList.any (fun e => decide (u0 ∈ e))
      let covV0 := b0 || endList.any (fun e => decide (v0 ∈ e))
      let endCovU := blast || endList.any (fun e => decide (ur ∈ e))
      let endCovV := blast || endList.any (fun e => decide (vr ∈ e))
      let t0 : Fin 8 → Option (Finset (Sym2 (Fin inst.n))) :=
        fun s => if s = stateIdx covU0 covV0 b0 then some F_init else none
      let tFin := ladderDPBranchGo inst c S u v hu hv blast 0 (by omega) t0
      let needUr := decide (inst.graph.degree ur = 3 ∧ ur ∉ S)
      let needVr := decide (inst.graph.degree vr = 3 ∧ vr ∉ S)
      allBools2.foldl (ladderDPFinalStep inst needUr needVr endCovU endCovV blast tFin) none

/-- Exact `O(r)` solver for a ladder component of length `r ≥ 5`. -/
@[expose] def optLocalCoverLadder (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length) :
    Option (Finset (Sym2 (Fin inst.n))) :=
  let branches := (ladderEndLinkSubsets inst c u v hu hv).flatMap fun endList =>
    allBools2.map fun p => (endList, p.1, p.2)
  branches.foldl (fun acc br =>
    betterOptCover inst acc (ladderDPBranch inst c S u v hu hv br.1 br.2.1 br.2.2)) none

/-- Exact polynomial-time local component solver for `IsLocalCompCover inst c S`:
uses `O(1)` subset enumeration for hexagons and ladders of length `≤ 4`, and the `O(r)` `8`-state
DP (`optLocalCoverLadder`) for ladders of length `≥ 5`. -/
def optLocalCover (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n)) :
    Option (Finset (Sym2 (Fin inst.n))) :=
  match c with
  | .hexagon _ _ _ _ _ _ _ _ => optLocalCoverSmall inst c S
  | .ladder verts u v =>
    if h : 5 ≤ u.length ∧ v.length = u.length then
      optLocalCoverLadder inst (.ladder verts u v) S u v (by omega) h.2
    else optLocalCoverSmall inst (.ladder verts u v) S

/-! ### Correctness and Optimality of `optLocalCoverLadder` and `optLocalCover` -/


/-! ### Semantic Characterization Lemmas -/

theorem ladderTransOk_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hv : v.length = u.length)
    (blast : Bool) (i : ℕ) (hi : i + 1 < u.length)
    (covU covV hasRung pTop pBot pRung : Bool) :
    ladderTransOk inst c S u v hv blast i hi covU covV hasRung pTop pBot pRung =
    let ui := u[i]'(by omega); let vi := v[i]'(by omega)
    let ui1 := u[i + 1]'hi; let vi1 := v[i + 1]'(by omega)
    let eTop := s(ui, ui1); let eBot := s(vi, vi1); let eRung := s(ui1, vi1)
    let needU := decide (inst.graph.degree ui = 3 ∧ ui ∉ S)
    let needV := decide (inst.graph.degree vi = 3 ∧ vi ∉ S)
    let isLast := decide (i + 1 = u.length - 1)
    let links := internalLinks inst c
    (!pTop || decide (eTop ∈ links)) && (!pBot || decide (eBot ∈ links)) &&
      (!pRung || decide (eRung ∈ links)) && (!isLast || decide (pRung = blast)) &&
      (!needU || covU || pTop) && (!needV || covV || pBot) &&
      (hasRung || pTop || pBot || pRung)
 :=
  rfl

theorem ladderDPStepOne_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (_hu : 2 ≤ u.length) (hv : v.length = u.length)
    (blast : Bool) (i : ℕ) (hi : i + 1 < u.length)
    (table : Fin 8 → Option (Finset (Sym2 (Fin inst.n))))
    (acc : Fin 8 → Option (Finset (Sym2 (Fin inst.n))))
    (tr : (Bool × Bool × Bool) × (Bool × Bool × Bool)) :
    ladderDPStepOne inst c S u v _hu hv blast i hi table acc tr =
    let (covU, covV, hasRung) := tr.1
    let (pTop, pBot, pRung) := tr.2
    let eTop := s(u[i]'(by omega), u[i + 1]'hi)
    let eBot := s(v[i]'(by omega), v[i + 1]'(by omega))
    let eRung := s(u[i + 1]'hi, v[i + 1]'(by omega))
    match table (stateIdx covU covV hasRung) with
    | none => acc
    | some F_prev =>
      if ladderTransOk inst c S u v hv blast i hi covU covV hasRung pTop pBot pRung then
        let F1 := if pTop then insert eTop F_prev else F_prev
        let F2 := if pBot then insert eBot F1 else F1
        let F3 := if pRung then insert eRung F2 else F2
        let idx' := stateIdx (pTop || pRung) (pBot || pRung) pRung
        fun s => if s = idx' then betterOptCover inst (acc s) (some F3) else acc s
      else acc
 :=
  rfl

theorem ladderDPStep_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length)
    (blast : Bool) (i : ℕ) (hi : i + 1 < u.length)
    (table : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))) :
    ladderDPStep inst c S u v hu hv blast i hi table =
    allTransitions.foldl (ladderDPStepOne inst c S u v hu hv blast i hi table) (fun _ => none)
 :=
  rfl

theorem ladderDPFinalStep_eq (inst : ObstructionCoverInstance 4)
    (needUr needVr endCovU endCovV blast : Bool)
    (tFin : Fin 8 → Option (Finset (Sym2 (Fin inst.n))))
    (acc : Option (Finset (Sym2 (Fin inst.n)))) (st : Bool × Bool) :
    ladderDPFinalStep inst needUr needVr endCovU endCovV blast tFin acc st =
    if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
      betterOptCover inst acc (tFin (stateIdx st.1 st.2 blast))
    else acc
 :=
  rfl

theorem ladderDPBranch_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length)
    (endList : List (Sym2 (Fin inst.n))) (b0 blast : Bool) :
    ladderDPBranch inst c S u v hu hv endList b0 blast =
    let u0 := u[0]'(by omega); let v0 := v[0]'(by omega)
    let ur := u[u.length - 1]'(by omega); let vr := v[v.length - 1]'(by omega)
    let eR0 := s(u0, v0); let eRl := s(ur, vr)
    let links := internalLinks inst c
    if (b0 && !decide (eR0 ∈ links)) || (blast && !decide (eRl ∈ links)) then none
    else
      let F_end := endList.toFinset
      let F_init := if b0 then insert eR0 F_end else F_end
      let F_close := if blast then insert eRl F_init else F_init
      let ends4 := [u0, v0, ur, vr]
      let closeOk := ends4.all fun a => ends4.all fun b => ends4.all fun c' => ends4.all fun d =>
        if decide (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
            inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
            inst.graph.Adj c' d ∧ inst.graph.Adj d a) then
          decide (s(a, b) ∈ F_close ∨ s(b, c') ∈ F_close ∨ s(c', d) ∈ F_close ∨ s(d, a) ∈ F_close)
        else true
      if !closeOk then none
      else
        let covU0 := b0 || endList.any (fun e => decide (u0 ∈ e))
        let covV0 := b0 || endList.any (fun e => decide (v0 ∈ e))
        let endCovU := blast || endList.any (fun e => decide (ur ∈ e))
        let endCovV := blast || endList.any (fun e => decide (vr ∈ e))
        let t0 : Fin 8 → Option (Finset (Sym2 (Fin inst.n))) :=
          fun s => if s = stateIdx covU0 covV0 b0 then some F_init else none
        let tFin := ladderDPBranchGo inst c S u v hu hv blast 0 (by omega) t0
        let needUr := decide (inst.graph.degree ur = 3 ∧ ur ∉ S)
        let needVr := decide (inst.graph.degree vr = 3 ∧ vr ∉ S)
        allBools2.foldl (ladderDPFinalStep inst needUr needVr endCovU endCovV blast tFin) none
 :=
  rfl

theorem optLocalCoverLadder_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length) :
    optLocalCoverLadder inst c S u v hu hv =
    let branches := (ladderEndLinkSubsets inst c u v hu hv).flatMap fun endList =>
      allBools2.map fun p => (endList, p.1, p.2)
    branches.foldl (fun acc br =>
      betterOptCover inst acc (ladderDPBranch inst c S u v hu hv br.1 br.2.1 br.2.2)) none
 :=
  rfl

theorem optLocalCover_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n)) :
    optLocalCover inst c S =
    match c with
    | .hexagon _ _ _ _ _ _ _ _ => optLocalCoverSmall inst c S
    | .ladder verts u v =>
      if h : 5 ≤ u.length ∧ v.length = u.length then
        optLocalCoverLadder inst (.ladder verts u v) S u v (by omega) h.2
      else optLocalCoverSmall inst (.ladder verts u v) S := by
  unfold optLocalCover; rfl

theorem ladderDPBranchGo_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (u v : List (Fin inst.n)) (hu : 2 ≤ u.length) (hv : v.length = u.length) (blast : Bool)
    (k : ℕ) (hk : k < u.length)
    (tbl : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))) :
    ladderDPBranchGo inst c S u v hu hv blast k hk tbl =
      if hlt : k + 1 < u.length then
        ladderDPBranchGo inst c S u v hu hv blast (k + 1) hlt
          (ladderDPStep inst c S u v hu hv blast k hlt tbl)
      else tbl := by
  rw [ladderDPBranchGo]

end Papers.arxiv_2311_17010
