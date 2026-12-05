module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningyi Xie, Xinwei Lee, Dongsheng Cai,
   Yoshiyuki Saito, Nobuyoshi Asai, Hoong Chuin Lau, "A Feasibility-Preserved Quantum
   Approximate Solver for the Capacitated Vehicle Routing Problem", arXiv:2308.08785,
   https://arxiv.org/abs/2308.08785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08785.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Solution Decoding (Algorithm 1), Condition Encoding (Algorithm 2), and Cost Reformulation

Formalization of Algorithm 1 (`alg:algorithm`, `main.tex:314-338`), Algorithm 2
(`alg:algorithm2`, `main.tex:434-487`), the condition indicator equation (`eqn:at`,
`main.tex:496-503`), and the reformulated cost function (`eqn:cx`, `main.tex:505-512`) of
Xie et al. (`arXiv:2308.08785`).

## Main definitions

- `argMaxRow`: extracts the unique active customer index $\arg\max x_t$ in row $t$.
- `decodeRoutes`, `decodeEdges`: Algorithm 1 (`alg:algorithm`) returning both the decoded
  route partition and the directed edge list $D(x, y, q, Q)$.
- `encodingCost`: the decoded total distance $C(x, y) = \sum_{(i,j) \in D(x,y,q,Q)} w_{ij}$
  (`main.tex:389`).
- `conditionEncode`: Algorithm 2 (`alg:algorithm2`) producing the depot-return indicator
  register $a \in \{0, 1\}^{N-1}$ along with its intermediate demand/customer registers $(d, c)$.
- `reformulatedCost`, `reformulatedCostQuad`: repaired cost function $\mathcal{C}(x, a)$
  matching `eqn:cx` (`main.tex:505-512`) with $x_{N, i}$ for the final depot return and
  non-duplicated depot-return terms.
- `literalReformulatedCost`: exact literal formula printed in `main.tex:507-509`, used to
  prove explicit counterexamples for the two printed formula discrepancies.

## Main results

- `decodeRoutes_feasible`: every $(x, y) \in F_x \times F_y$ decodes to a feasible CVRP
  solution satisfying depot, customer-visit, and vehicle-capacity constraints.
- `decodeRoutes_surjective`: every feasible CVRP solution (for any number of vehicles) is
  the decoded output of some $(x, y) \in F_x \times F_y$ (`main.tex:310-311`).
- `decodeEdges_eq_solutionEdges`: Algorithm 1's edge list matches `solutionEdges (decodeRoutes)`.
- `conditionEncode_eq_decodeReturns`: Algorithm 2 computes the exact depot-return bits of
  Algorithm 1 (`eqn:at`, `main.tex:496-503`).
- `conditionEncode_demand_bounds`: at every time step $t$, the demand register $d$ satisfies
  $\min(q) \le d \le Q + \max(q) < 2^K$ (`main.tex:663-665`).
- `reformulatedCost_eq_encodingCost`: $\mathcal{C}(x, a(x, y)) = C(x, y)$ for all
  $(x, y) \in F_x \times F_y$.
- `literalReformulatedCost_discrepancy_last_step`,
  `literalReformulatedCost_discrepancy_double_sum`: explicit counterexamples witnessing the
  two printed discrepancies in `eqn:cx1` (`main.tex:507`) and `eqn:cx3` (`main.tex:509`).
-/

public section

namespace Papers.arxiv_2308_08785

/-- Extract the active customer index $\arg\max_i x_{t,i}$ in row $t$ of binary matrix $x$
(`main.tex:320, 324`). On any permutation matrix $x \in F_x$, this equals `permOfMatrix x hx t`. -/
def argMaxRow {N : ℕ} (hN : 0 < N) (x : PermBits N) (t : Fin N) : Fin N :=
  ((List.finRange N).find? fun i ↦ x t i).getD ⟨0, hN⟩

/-- On any permutation matrix $x \in F_x$, `argMaxRow` recovers the encoded permutation
$\pi(t) = \arg\max_i x_{t,i}$. -/
theorem argMaxRow_eq_permOfMatrix {N : ℕ} (hN : 0 < N) {x : PermBits N}
    (hx : IsPermMatrix x) (t : Fin N) :
    argMaxRow hN x t = permOfMatrix x hx t := by
  unfold argMaxRow
  cases hfind : (List.finRange N).find? (fun i ↦ x t i) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (permOfMatrix x hx t) (List.mem_finRange _)
    have htrue : x t (permOfMatrix x hx t) = true := (permOfMatrix_spec hx t _).mpr rfl
    simp [htrue] at hnone
  | some i =>
    have hi : x t i = true := List.find?_some hfind
    simpa using ((permOfMatrix_spec hx t i).mp hi).symm

/-- Internal accumulator state after processing time steps `0, …, k` of Algorithm 1
(`alg:algorithm`, `main.tex:314-338`). -/
structure DecodeState (N : ℕ) where
  /-- Most recently visited customer $i$. -/
  lastCust : Fin N
  /-- Accumulated demand $d$ along the active sub-route. -/
  load : ℕ
  /-- Directed edges emitted before the final return to the depot. -/
  edges : List (Fin (N + 1) × Fin (N + 1))
  /-- Completed customer sub-routes prior to the active sub-route. -/
  completed : List (List (Fin N))
  /-- Active (open) customer sub-route currently being extended. -/
  current : List (Fin N)
  /-- Depot-return indicator bits recorded for processed steps $t \ge 2$. -/
  returns : Fin (N - 1) → Bool

/-- Initial state of Algorithm 1 after visiting the first customer $i = \arg\max x_1$
(`main.tex:320-322`). -/
def decodeInit {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N) :
    DecodeState N :=
  let i₀ := argMaxRow hN x ⟨0, hN⟩
  { lastCust := i₀
    load := inst.demand i₀
    edges := [(depot, customerVertex i₀)]
    completed := []
    current := [i₀]
    returns := fun _ ↦ false }

/-- Single loop iteration of Algorithm 1 at step $t = m + 2 \in \{2, \dots, N\}$
(`main.tex:323-335`). -/
def decodeStep {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (y : DecisionBits N) (m : Fin (N - 1)) (st : DecodeState N) : DecodeState N :=
  let j := argMaxRow hN x ⟨m.val + 1, by omega⟩
  if st.load + inst.demand j ≤ inst.capacity ∧ y m = false then
    { lastCust := j
      load := st.load + inst.demand j
      edges := st.edges ++ [(customerVertex st.lastCust, customerVertex j)]
      completed := st.completed
      current := st.current ++ [j]
      returns := Function.update st.returns m false }
  else
    { lastCust := j
      load := inst.demand j
      edges := st.edges ++ [(customerVertex st.lastCust, depot), (depot, customerVertex j)]
      completed := st.completed ++ [st.current]
      current := [j]
      returns := Function.update st.returns m true }

/-- State of Algorithm 1 after executing the first `k` loop iterations (`k ≤ N - 1`). -/
def decodePrefix {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (y : DecisionBits N) : ∀ k : ℕ, k ≤ N - 1 → DecodeState N
  | 0, _ => decodeInit hN inst x
  | k + 1, hk =>
    decodeStep hN inst x y ⟨k, by omega⟩ (decodePrefix hN inst x y k (by omega))

/-- Final loop state of Algorithm 1 after all $N - 1$ iterations. -/
def decodeFinal {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (y : DecisionBits N) : DecodeState N :=
  decodePrefix hN inst x y (N - 1) le_rfl

/-- Directed edge list $D(x, y, q, Q)$ returned by Algorithm 1 (`alg:algorithm`,
`main.tex:314-338`). -/
def decodeEdges {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (y : DecisionBits N) : List (Fin (N + 1) × Fin (N + 1)) :=
  let st := decodeFinal hN inst x y
  st.edges ++ [(customerVertex st.lastCust, depot)]

/-- Decoded multi-route CVRP solution produced by Algorithm 1 (`main.tex:350-351`). -/
def decodeRoutes {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (y : DecisionBits N) : List (List (Fin N)) :=
  let st := decodeFinal hN inst x y
  st.completed ++ [st.current]

/-- Depot-return indicator bits $a_t \in \{0, 1\}$ ($t = 2, \dots, N$) triggered during
Algorithm 1 (`main.tex:325-333, 496-503`). -/
def decodeReturns {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (y : DecisionBits N) : DecisionBits N :=
  (decodeFinal hN inst x y).returns

/-- Total distance objective $C(x, y) := \sum_{(i,j) \in D(x, y, q, Q)} w_{ij}$
(`main.tex:389`). -/
def encodingCost {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (z : Encoding N) : ℝ :=
  edgeListCost inst (decodeEdges hN inst z.1 z.2)

private lemma routeTailEdges_ne_nil {N : ℕ} (prev : Fin N) (cs : List (Fin N)) :
    routeTailEdges prev cs ≠ [] := by
  cases cs with
  | nil => simp
  | cons next rest => simp

private lemma routeTailEdges_append_singleton {N : ℕ} (prev j : Fin N) (cs : List (Fin N)) :
    ∀ last, routeTailEdges prev cs = (routeTailEdges prev cs).dropLast ++
      [(customerVertex last, depot)] →
      routeTailEdges prev (cs ++ [j]) =
        (routeTailEdges prev cs).dropLast ++
          [(customerVertex last, customerVertex j), (customerVertex j, depot)] := by
  induction cs generalizing prev with
  | nil =>
    intro last hlast
    simp only [routeTailEdges_nil, List.dropLast_singleton, List.nil_append,
      List.cons.injEq, Prod.mk.injEq, and_true] at hlast
    have hEq : last = prev := customerVertex_inj.mp hlast.symm
    subst hEq
    simp
  | cons next rest ih =>
    intro last hlast
    have hne : routeTailEdges next rest ≠ [] := routeTailEdges_ne_nil next rest
    have hdl : (routeTailEdges prev (next :: rest)).dropLast =
        (customerVertex prev, customerVertex next) :: (routeTailEdges next rest).dropLast := by
      simp [List.dropLast_cons_of_ne_nil hne]
    rw [hdl] at hlast ⊢
    simp only [routeTailEdges_cons, List.cons_append, List.cons.injEq, true_and] at hlast
    have hrec := ih next last hlast
    simp [List.cons_append, hrec]

private lemma routeEdges_append_singleton {N : ℕ} {r : List (Fin N)} {last j : Fin N}
    {es : List (Fin (N + 1) × Fin (N + 1))}
    (h : routeEdges r = es ++ [(customerVertex last, depot)]) :
    routeEdges (r ++ [j]) =
      es ++ [(customerVertex last, customerVertex j), (customerVertex j, depot)] := by
  cases r with
  | nil => simp at h
  | cons c cs =>
    have hne : routeTailEdges c cs ≠ [] := routeTailEdges_ne_nil c cs
    have h1 : (depot, customerVertex c) :: routeTailEdges c cs =
        es ++ [(customerVertex last, depot)] := by simpa [routeEdges_cons] using h
    have hdl := congrArg List.dropLast h1
    rw [List.dropLast_cons_of_ne_nil hne,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil] at hdl
    have hlast := congrArg (fun l ↦ l.getLast?) h1
    rw [List.getLast?_cons_of_ne_nil hne,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton] at hlast
    have hgl : (routeTailEdges c cs).getLast hne = (customerVertex last, depot) := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    have htail : routeTailEdges c cs = (routeTailEdges c cs).dropLast ++
        [(customerVertex last, depot)] := by
      have hsplit := List.dropLast_append_getLast hne
      rw [hgl] at hsplit
      exact hsplit.symm
    rw [List.cons_append, routeEdges_cons, routeTailEdges_append_singleton c j cs last htail,
      ← hdl]
    simp

private lemma decodePrefix_invariant {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (x : PermBits N) (y : DecisionBits N) (k : ℕ) (hk : k ≤ N - 1) :
    let st := decodePrefix hN inst x y k hk
    st.lastCust = argMaxRow hN x ⟨k, by omega⟩ ∧
    st.current ≠ [] ∧
    (∀ r ∈ st.completed, r ≠ [] ∧ routeDemand inst r ≤ inst.capacity) ∧
    routeDemand inst st.current = st.load ∧
    st.load ≤ inst.capacity ∧
    (st.completed ++ [st.current]).flatten =
      (List.finRange (k + 1)).map (fun s ↦ argMaxRow hN x ⟨s.val, by omega⟩) ∧
    st.edges ++ [(customerVertex st.lastCust, depot)] =
      solutionEdges (st.completed ++ [st.current]) ∧
    (∀ m : Fin (N - 1), k ≤ m.val → st.returns m = false) := by
  induction k with
  | zero =>
    refine ⟨rfl, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp [decodePrefix, decodeInit] at hr
    · simp [decodePrefix, decodeInit]
    · exact inst.demand_le_capacity _
    · simp [decodePrefix, decodeInit, List.finRange_succ]
    · simp [decodePrefix, decodeInit]
    · intro m _; rfl
  | succ k ih =>
    obtain ⟨hlast, hcur_ne, hcomp, hdem, hcap, hflat, hedges, hret⟩ := ih (by omega)
    dsimp only [decodePrefix, decodeStep]
    set st := decodePrefix hN inst x y k (by omega)
    set m : Fin (N - 1) := ⟨k, by omega⟩
    set j := argMaxRow hN x ⟨k + 1, by omega⟩
    have hrange : (List.finRange (k + 2)).map (fun s ↦ argMaxRow hN x ⟨s.val, by omega⟩) =
        (List.finRange (k + 1)).map (fun s ↦ argMaxRow hN x ⟨s.val, by omega⟩) ++ [j] := by
      rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil]
      simp [List.map_map, j]
    split_ifs with hcond
    · refine ⟨rfl, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hcomp,
        ?_, hcond.1, ?_, ?_, ?_⟩
      · dsimp only
        simp [hdem]
      · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hflat ⊢
        rw [← List.append_assoc, hflat, hrange]
      · have hsplit : solutionEdges (st.completed ++ [st.current]) =
            solutionEdges st.completed ++ routeEdges st.current := by simp
        have hedges' : st.edges ++ [(customerVertex st.lastCust, depot)] =
            solutionEdges st.completed ++ routeEdges st.current := hedges.trans hsplit
        have hlen : (solutionEdges st.completed).length ≤ st.edges.length := by
          have h1 := congrArg List.length hedges'
          have hrc_pos : 1 ≤ (routeEdges st.current).length := by
            cases hc : st.current with
            | nil => exact (hcur_ne hc).elim
            | cons c cs => simp
          simp only [List.length_append, List.length_singleton] at h1
          omega
        set L := (solutionEdges st.completed).length
        have htake : st.edges.take L = solutionEdges st.completed := by
          have h1 := congrArg (List.take L) hedges'
          rw [List.take_append_of_le_length hlen, List.take_left] at h1
          exact h1
        have hdrop : st.edges.drop L ++ [(customerVertex st.lastCust, depot)] =
            routeEdges st.current := by
          have h1 := congrArg (List.drop L) hedges'
          rw [List.drop_append_of_le_length hlen, List.drop_left] at h1
          exact h1
        have hes_edges : st.edges = solutionEdges st.completed ++ st.edges.drop L := by
          conv_lhs => rw [← List.take_append_drop L st.edges]
          rw [htake]
        rw [solutionEdges_append, solutionEdges_cons, solutionEdges_nil, List.append_nil,
          routeEdges_append_singleton hdrop.symm]
        conv_lhs => rw [hes_edges]
        simp [List.append_assoc]
      · intro m' hm'
        have hne : m' ≠ m := fun hEq ↦ by
          have : m'.val = k := congrArg Fin.val hEq
          omega
        change Function.update st.returns m false m' = false
        rw [Function.update_of_ne hne]
        exact hret m' (by omega)
    · refine ⟨rfl, List.cons_ne_nil _ _, ?_, ?_, inst.demand_le_capacity j, ?_, ?_, ?_⟩
      · intro r hr
        rw [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hcomp r hr
        · exact ⟨hcur_ne, hdem.symm ▸ hcap⟩
      · simp
      · simp only [List.append_assoc, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hflat ⊢
        rw [← List.append_assoc, hflat, hrange]
      · change (st.edges ++ [(customerVertex st.lastCust, depot), (depot, customerVertex j)]) ++
            [(customerVertex j, depot)] =
          solutionEdges ((st.completed ++ [st.current]) ++ [[j]])
        rw [solutionEdges_append, solutionEdges_cons, solutionEdges_nil, List.append_nil,
          ← hedges]
        simp [List.append_assoc]
      · intro m' hm'
        have hne : m' ≠ m := fun hEq ↦ by
          have : m'.val = k := congrArg Fin.val hEq
          omega
        change Function.update st.returns m true m' = false
        rw [Function.update_of_ne hne]
        exact hret m' (by omega)

/-- Algorithm 1's directed edge list $D(x, y, q, Q)$ equals `solutionEdges` of its decoded
route partition (`main.tex:314-338, 350-351`). -/
theorem decodeEdges_eq_solutionEdges {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (x : PermBits N) (y : DecisionBits N) :
    decodeEdges hN inst x y = solutionEdges (decodeRoutes hN inst x y) :=
  (decodePrefix_invariant hN inst x y (N - 1) le_rfl).2.2.2.2.2.2.1

/-- The cost $C(x, y)$ of an encoding equals `solutionCost` of its decoded routes. -/
theorem encodingCost_eq_solutionCost {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (z : Encoding N) :
    encodingCost hN inst z = solutionCost inst (decodeRoutes hN inst z.1 z.2) := by
  rw [solutionCost_eq_edgeListCost]
  unfold encodingCost
  rw [decodeEdges_eq_solutionEdges]

/-- Feasibility preservation of Algorithm 1: every encoding $(x, y) \in F_x \times F_y$
decodes to a feasible CVRP solution satisfying the depot, customer-visit, and vehicle-capacity
constraints (`main.tex:129-133, 191-192, 314-338`). -/
theorem decodeRoutes_feasible {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} {y : DecisionBits N} (hx : IsPermMatrix x) :
    IsFeasibleSolution inst (decodeRoutes hN inst x y) := by
  obtain ⟨_, hcur_ne, hcomp, hdem, hcap, hflat, _, _⟩ :=
    decodePrefix_invariant hN inst x y (N - 1) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [decodeRoutes, decodeFinal, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (hcomp r hr).1
    · exact hcur_ne
  · change ((decodePrefix hN inst x y (N - 1) le_rfl).completed ++
      [(decodePrefix hN inst x y (N - 1) le_rfl).current]).flatten.Perm (List.finRange N)
    rw [hflat]
    have hmap : (List.finRange (N - 1 + 1)).map (fun s ↦ argMaxRow hN x ⟨s.val, by omega⟩) =
        (List.finRange N).map (permOfMatrix x hx) := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
      have hiN : i < N := by
        simpa only [List.length_map, List.length_finRange] using hi₂
      simp only [List.getElem_map, List.getElem_finRange]
      exact argMaxRow_eq_permOfMatrix hN hx ⟨i, hiN⟩
    rw [hmap]
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange N)).mpr fun i ↦ ?_
    · exact (List.nodup_finRange N).map (permOfMatrix x hx).injective
    · simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨(permOfMatrix x hx).symm i, by simp⟩
  · intro r hr
    rw [decodeRoutes, decodeFinal, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (hcomp r hr).2
    · exact hdem.symm ▸ hcap

/-- Helper computing route-start boundary positions in a list of customer routes. -/
private def routeBoundaryPositions {N : ℕ} : List (List (Fin N)) → ℕ → List ℕ
  | [], _ => []
  | r :: rs, acc =>
    let next := acc + r.length
    next :: routeBoundaryPositions rs next

/-- Helper describing the split of a prefix of `routes.flatten` of length `k + 1` into completed
routes and the non-empty prefix of the active route. -/
private def splitRoutesAt {N : ℕ} :
    List (List (Fin N)) → ℕ → List (List (Fin N)) × List (Fin N)
  | [], _ => ([], [])
  | r :: rs, k =>
    if k < r.length then
      ([], r.take (k + 1))
    else
      let res := splitRoutesAt rs (k - r.length)
      (r :: res.1, res.2)

private lemma mem_routeBoundaryPositions_gt {N : ℕ} (acc : ℕ) (rs : List (List (Fin N)))
    (hrs : ∀ r ∈ rs, r ≠ []) :
    ∀ x ∈ routeBoundaryPositions rs acc, acc < x := by
  induction rs generalizing acc with
  | nil => intro _ hx; simp [routeBoundaryPositions] at hx
  | cons l ls ih =>
    intro x hx
    have hl_pos : 0 < l.length := List.length_pos_of_ne_nil (hrs l (by simp))
    simp only [routeBoundaryPositions, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := ih (acc + l.length) (fun m hm ↦ hrs m (by simp [hm])) x hx
      omega

private lemma splitRoutesAt_step_aux {N : ℕ} (acc : ℕ) (rs : List (List (Fin N)))
    (hrs : ∀ r ∈ rs, r ≠ []) (k : ℕ) (hk : k + 1 < rs.flatten.length) :
    if acc + (k + 1) ∈ routeBoundaryPositions rs acc then
      (splitRoutesAt rs (k + 1)).1 = (splitRoutesAt rs k).1 ++ [(splitRoutesAt rs k).2] ∧
      (splitRoutesAt rs (k + 1)).2 = [rs.flatten[k + 1]'hk]
    else
      (splitRoutesAt rs (k + 1)).1 = (splitRoutesAt rs k).1 ∧
      (splitRoutesAt rs (k + 1)).2 = (splitRoutesAt rs k).2 ++ [rs.flatten[k + 1]'hk] := by
  induction rs generalizing acc k with
  | nil => simp at hk
  | cons r rs ih =>
    have hr_ne : r ≠ [] := hrs r (by simp)
    have hr_pos : 0 < r.length := List.length_pos_of_ne_nil hr_ne
    have hrs' : ∀ l ∈ rs, l ≠ [] := fun l hl ↦ hrs l (by simp [hl])
    by_cases hlt : k + 1 < r.length
    · have hnotmem : acc + (k + 1) ∉ routeBoundaryPositions (r :: rs) acc := by
        simp only [routeBoundaryPositions, List.mem_cons, not_or]
        refine ⟨by omega, fun hmem ↦ ?_⟩
        have := mem_routeBoundaryPositions_gt (acc + r.length) rs hrs' _ hmem
        omega
      have hklt : k < r.length := by omega
      simp only [hnotmem, ↓reduceIte, splitRoutesAt, hklt, hlt, true_and]
      have hget : (r :: rs).flatten[k + 1]'hk = r[k + 1]'hlt := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_left hlt]
      rw [hget, List.take_succ_eq_append_getElem hlt]
    · by_cases heq : k + 1 = r.length
      · have hmem : acc + (k + 1) ∈ routeBoundaryPositions (r :: rs) acc := by
          simp [routeBoundaryPositions, heq]
        have hklt : k < r.length := by omega
        simp only [hmem, ↓reduceIte]
        cases rs with
        | nil =>
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hk
          omega
        | cons r₂ rs₂ =>
          have hr2_pos : 0 < r₂.length := List.length_pos_of_ne_nil (hrs r₂ (by simp))
          have hsub0 : k + 1 - r.length = 0 := by omega
          simp only [splitRoutesAt, hklt, hlt, ↓reduceIte, hsub0, hr2_pos, List.nil_append,
            List.cons.injEq, and_true]
          refine ⟨by rw [heq, List.take_length], ?_⟩
          have hget : (r :: r₂ :: rs₂).flatten[k + 1]'hk = r₂[0]'hr2_pos := by
            simp only [List.flatten_cons]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            congr 1
          rw [hget]
          cases r₂ with
          | nil => simp at hr2_pos
          | cons c₂ cs₂ => simp
      · have hnlt_k : ¬(k < r.length) := by omega
        have hnot_first : acc + (k + 1) ≠ acc + r.length := by omega
        have hk' : (k - r.length) + 1 < rs.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hk
          omega
        have hrec := ih (acc + r.length) hrs' (k - r.length) hk'
        have hidx : acc + r.length + (k - r.length + 1) = acc + (k + 1) := by omega
        have hsub : k + 1 - r.length = k - r.length + 1 := by omega
        have hget : (r :: rs).flatten[k + 1]'hk = rs.flatten[k - r.length + 1]'hk' := by
          simp only [List.flatten_cons]
          rw [List.getElem_append_right (by omega)]
          congr 1
        have hmem_iff : acc + (k + 1) ∈ routeBoundaryPositions (r :: rs) acc ↔
            acc + r.length + (k - r.length + 1) ∈ routeBoundaryPositions rs (acc + r.length) := by
          simp only [routeBoundaryPositions, List.mem_cons, hnot_first, false_or, hidx]
        have hsp_k : splitRoutesAt (r :: rs) k =
            (r :: (splitRoutesAt rs (k - r.length)).1, (splitRoutesAt rs (k - r.length)).2) := by
          simp [splitRoutesAt, hnlt_k]
        have hsp_k1 : splitRoutesAt (r :: rs) (k + 1) =
            (r :: (splitRoutesAt rs (k - r.length + 1)).1,
              (splitRoutesAt rs (k - r.length + 1)).2) := by
          simp [splitRoutesAt, hlt, hsub]
        rw [hsp_k, hsp_k1, hget]
        by_cases hbd : acc + r.length + (k - r.length + 1) ∈
            routeBoundaryPositions rs (acc + r.length)
        · have hbd' : acc + (k + 1) ∈ routeBoundaryPositions (r :: rs) acc := hmem_iff.mpr hbd
          simp only [hbd', ↓reduceIte]
          simp only [hbd, ↓reduceIte] at hrec
          exact ⟨by simp [hrec.1], hrec.2⟩
        · have hbd' : acc + (k + 1) ∉ routeBoundaryPositions (r :: rs) acc :=
            fun h ↦ hbd (hmem_iff.mp h)
          simp only [hbd', ↓reduceIte]
          simp only [hbd, ↓reduceIte] at hrec
          exact ⟨by simp [hrec.1], hrec.2⟩

private lemma splitRoutesAt_zero {N : ℕ} {routes : List (List (Fin N))}
    (hne : ∀ r ∈ routes, r ≠ []) (hlen : 0 < routes.flatten.length) :
    splitRoutesAt routes 0 = ([], [routes.flatten[0]'hlen]) := by
  cases routes with
  | nil => simp at hlen
  | cons r rs =>
    have hr_pos : 0 < r.length := List.length_pos_of_ne_nil (hne r (by simp))
    simp only [splitRoutesAt, hr_pos, ↓reduceIte, Prod.mk.injEq, true_and]
    cases r with
    | nil => simp at hr_pos
    | cons c cs => simp

private lemma splitRoutesAt_end {N : ℕ} (routes : List (List (Fin N)))
    (hne : ∀ r ∈ routes, r ≠ []) (hlen : 0 < routes.flatten.length) :
    (splitRoutesAt routes (routes.flatten.length - 1)).1 ++
      [(splitRoutesAt routes (routes.flatten.length - 1)).2] = routes := by
  induction routes with
  | nil => simp at hlen
  | cons r rs ih =>
    have hr_pos : 0 < r.length := List.length_pos_of_ne_nil (hne r (by simp))
    cases rs with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, splitRoutesAt]
      have hlt : r.length - 1 < r.length := by omega
      simp only [hlt, ↓reduceIte, List.nil_append, List.cons.injEq, and_true]
      have : r.length - 1 + 1 = r.length := by omega
      rw [this, List.take_length]
    | cons r₂ rs₂ =>
      have hr2_len : 0 < r₂.length := List.length_pos_of_ne_nil (hne r₂ (by simp))
      have hflat_eq : (r :: r₂ :: rs₂).flatten.length =
          r.length + (r₂ :: rs₂).flatten.length := by
        simp [List.flatten_cons]
      have hr2_pos : 0 < (r₂ :: rs₂).flatten.length := by
        simp only [List.flatten_cons, List.length_append]
        omega
      have hnlt : ¬((r :: r₂ :: rs₂).flatten.length - 1 < r.length) := by omega
      have hsub : (r :: r₂ :: rs₂).flatten.length - 1 - r.length =
          (r₂ :: rs₂).flatten.length - 1 := by omega
      have hrec := ih (fun l hl ↦ hne l (by simp [hl])) hr2_pos
      have hsp : splitRoutesAt (r :: r₂ :: rs₂) ((r :: r₂ :: rs₂).flatten.length - 1) =
          (r :: (splitRoutesAt (r₂ :: rs₂) ((r₂ :: rs₂).flatten.length - 1)).1,
            (splitRoutesAt (r₂ :: rs₂) ((r₂ :: rs₂).flatten.length - 1)).2) := by
        rw [splitRoutesAt]
        simp only [hnlt, ↓reduceIte, hsub]
      rw [hsp]
      simpa using hrec

private lemma splitRoutesAt_cur_sublist {N : ℕ} (routes : List (List (Fin N)))
    (k : ℕ) (hk : k < routes.flatten.length) :
    ∃ r ∈ routes, ∃ rest, (splitRoutesAt routes k).2 ++ rest = r := by
  induction routes generalizing k with
  | nil => simp at hk
  | cons r rs ih =>
    by_cases hlt : k < r.length
    · refine ⟨r, by simp, r.drop (k + 1), ?_⟩
      simp [splitRoutesAt, hlt, List.take_append_drop]
    · have hk' : k - r.length < rs.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hk
        omega
      obtain ⟨r', hr', rest, heq⟩ := ih (k - r.length) hk'
      exact ⟨r', by simp [hr'], rest, by simp [splitRoutesAt, hlt, heq]⟩

/-- Completeness (surjectivity) of Algorithm 1: every feasible CVRP solution (for any number
of vehicles $K$) is realized by some encoding $(x, y) \in F_x \times F_y$ (`main.tex:310-311`). -/
theorem decodeRoutes_surjective {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {routes : List (List (Fin N))} (hfeas : IsFeasibleSolution inst routes) :
    ∃ z ∈ feasibleSet N, decodeRoutes hN inst z.1 z.2 = routes ∧
      encodingCost hN inst z = solutionCost inst routes := by
  have hlen : routes.flatten.length = N := by
    simpa [List.length_finRange] using hfeas.customer_visit.length_eq
  have hnodup : routes.flatten.Nodup :=
    (List.Perm.nodup_iff hfeas.customer_visit).mpr (List.nodup_finRange N)
  let f : Fin N → Fin N := fun t ↦ routes.flatten[t.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    have hfin : (⟨t₁.val, by omega⟩ : Fin routes.flatten.length) = ⟨t₂.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hEq
    have hval : t₁.val = t₂.val := congrArg (Fin.val : Fin routes.flatten.length → ℕ) hfin
    exact Fin.ext hval
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let x : PermBits N := matrixOfPerm π
  let y : DecisionBits N := fun m ↦ decide (m.val + 1 ∈ routeBoundaryPositions routes 0)
  have hx : IsPermMatrix x := matrixOfPerm_isPermMatrix π
  have harg : ∀ t : Fin N, argMaxRow hN x t = routes.flatten[t.val]'(by omega) := by
    intro t
    rw [argMaxRow_eq_permOfMatrix hN hx t, permOfMatrix_matrixOfPerm]
    rfl
  have hpref : ∀ k (hk : k ≤ N - 1),
      let st := decodePrefix hN inst x y k hk
      st.completed = (splitRoutesAt routes k).1 ∧
      st.current = (splitRoutesAt routes k).2 ∧
      st.load = routeDemand inst (splitRoutesAt routes k).2 := by
    intro k hk
    induction k with
    | zero =>
      have hsp := splitRoutesAt_zero hfeas.routes_nonempty (by omega)
      simp only [decodePrefix, decodeInit, harg ⟨0, hN⟩, hsp, true_and]
      simp
    | succ k ih =>
      obtain ⟨hcomp, hcur, hload⟩ := ih (by omega)
      have hklt : k + 1 < routes.flatten.length := by omega
      have hstep := splitRoutesAt_step_aux 0 routes hfeas.routes_nonempty k hklt
      simp only [zero_add] at hstep
      dsimp only [decodePrefix, decodeStep]
      rw [harg ⟨k + 1, by omega⟩]
      by_cases hbd : k + 1 ∈ routeBoundaryPositions routes 0
      · have hy : y ⟨k, by omega⟩ = true := by simp [y, hbd]
        simp only [hy, Bool.true_eq_false, and_false, ↓reduceIte]
        simp only [hbd, ↓reduceIte] at hstep
        refine ⟨by rw [hcomp, hcur, hstep.1], hstep.2.symm, ?_⟩
        rw [hstep.2]
        simp
      · have hy : y ⟨k, by omega⟩ = false := by simp [y, hbd]
        simp only [hbd, ↓reduceIte] at hstep
        obtain ⟨r, hr, rest, hr_eq⟩ := splitRoutesAt_cur_sublist routes (k + 1) hklt
        have hcap : (decodePrefix hN inst x y k (by omega)).load +
            inst.demand (routes.flatten[k + 1]'hklt) ≤ inst.capacity := by
          rw [hload]
          have hdem_le : routeDemand inst (splitRoutesAt routes (k + 1)).2 ≤
              routeDemand inst r := by
            rw [← hr_eq, routeDemand_append]
            exact Nat.le_add_right _ _
          have hr_cap := hfeas.capacity_le r hr
          rw [hstep.2, routeDemand_append, routeDemand_cons, routeDemand_nil, add_zero] at hdem_le
          omega
        simp only [hcap, hy, and_self, ↓reduceIte]
        refine ⟨hcomp.trans hstep.1.symm, ?_, ?_⟩
        · rw [hcur, hstep.2]
        · rw [hload, hstep.2, routeDemand_append, routeDemand_cons, routeDemand_nil, add_zero]
  obtain ⟨hcomp, hcur, _⟩ := hpref (N - 1) le_rfl
  have hdec : decodeRoutes hN inst x y = routes := by
    unfold decodeRoutes decodeFinal
    dsimp only
    rw [hcomp, hcur]
    have hsp := splitRoutesAt_end routes hfeas.routes_nonempty (by omega)
    simpa [hlen] using hsp
  refine ⟨(x, y), mem_feasibleSet_iff.mpr hx, hdec, ?_⟩
  rw [encodingCost_eq_solutionCost, hdec]

/-- State tracked during Algorithm 2 (`alg:algorithm2`, `main.tex:434-487`). -/
structure Alg2State (N : ℕ) where
  /-- Accumulated demand register $d$ (`main.tex:441, 447, 467`). -/
  demandReg : ℕ
  /-- Visited customer indicator register $c \in \{0, 1\}^N$ (`main.tex:440, 471, 480`). -/
  custReg : Fin N → Bool
  /-- Encoded depot-return condition register $a \in \{0, 1\}^{N-1}$ (`main.tex:455, 458`). -/
  condReg : DecisionBits N

/-- Initial state of Algorithm 2: $c \gets \mathbf{0}$, $d \gets 0$, $a \gets \mathbf{0}$
(`main.tex:440-441`). -/
def alg2Init (N : ℕ) : Alg2State N :=
  { demandReg := 0
    custReg := fun _ ↦ false
    condReg := fun _ ↦ false }

/-- Demand register value right after step 1 ("Log the satisfied demand") of iteration `t`
in Algorithm 2 (`main.tex:444-449`). -/
def alg2LoggedDemand {N : ℕ} (inst : CVRPInstance N) (x : PermBits N)
    (st : Alg2State N) (t : Fin N) : ℕ :=
  st.demandReg + ∑ i : Fin N, if x t i then inst.demand i else 0

/-- Single iteration `t : Fin N` of Algorithm 2 (`alg:algorithm2`, `main.tex:443-485`):
1. log satisfied demand into $d$;
2. if $t \neq 1$, encode condition bit $a_t$;
3. if $t \neq 1$ and $t \neq N$, recover $d$ and $c$ when $a_t = 1$;
4. if $t \neq N$, log the current customer into $c$. -/
def alg2Step {N : ℕ} (inst : CVRPInstance N) (x : PermBits N) (y : DecisionBits N)
    (t : Fin N) (st : Alg2State N) : Alg2State N :=
  let d₁ := alg2LoggedDemand inst x st t
  let a₁ :=
    if ht : 0 < t.val then
      let m : Fin (N - 1) := ⟨t.val - 1, by omega⟩
      let flip := decide (inst.capacity < d₁ ∧ y m = false) || y m
      Function.update st.condReg m (st.condReg m || flip)
    else
      st.condReg
  let (d₂, c₂) :=
    if ht : 0 < t.val ∧ t.val + 1 < N then
      let m : Fin (N - 1) := ⟨t.val - 1, by omega⟩
      if a₁ m = true then
        (d₁ - ∑ i : Fin N, if st.custReg i then inst.demand i else 0, fun _ ↦ false)
      else
        (d₁, st.custReg)
    else
      (d₁, st.custReg)
  let c₃ :=
    if t.val + 1 < N then
      fun i ↦ if x t i then true else c₂ i
    else
      c₂
  { demandReg := d₂
    custReg := c₃
    condReg := a₁ }

/-- State of Algorithm 2 after executing the first `k` time steps (`k ≤ N`). -/
def alg2Prefix {N : ℕ} (inst : CVRPInstance N) (x : PermBits N) (y : DecisionBits N) :
    ∀ k : ℕ, k ≤ N → Alg2State N
  | 0, _ => alg2Init N
  | k + 1, hk => alg2Step inst x y ⟨k, by omega⟩ (alg2Prefix inst x y k (by omega))

/-- Condition register $a \in \{0, 1\}^{N-1}$ returned by Algorithm 2 (`alg:algorithm2`,
`main.tex:434-487`). -/
def conditionEncode {N : ℕ} (inst : CVRPInstance N) (x : PermBits N) (y : DecisionBits N) :
    DecisionBits N :=
  (alg2Prefix inst x y N le_rfl).condReg

theorem alg2Init_demandReg (N : ℕ) : (alg2Init N).demandReg = 0 := by rfl

theorem alg2Init_custReg (N : ℕ) : (alg2Init N).custReg = fun _ ↦ false := by rfl

theorem alg2Init_condReg (N : ℕ) : (alg2Init N).condReg = fun _ ↦ false := by rfl

theorem alg2Prefix_zero {N : ℕ} (inst : CVRPInstance N) (x : PermBits N) (y : DecisionBits N) :
    alg2Prefix inst x y 0 (Nat.zero_le N) = alg2Init N := by rfl

theorem alg2Prefix_succ {N : ℕ} (inst : CVRPInstance N) (x : PermBits N) (y : DecisionBits N)
    (k : ℕ) (hk : k + 1 ≤ N) :
    alg2Prefix inst x y (k + 1) hk =
      alg2Step inst x y ⟨k, by omega⟩ (alg2Prefix inst x y k (by omega)) := by rfl

theorem conditionEncode_eq_alg2Prefix_condReg {N : ℕ} (inst : CVRPInstance N)
    (x : PermBits N) (y : DecisionBits N) :
    conditionEncode inst x y = (alg2Prefix inst x y N le_rfl).condReg := by rfl

theorem alg2LoggedDemand_eq {N : ℕ} (inst : CVRPInstance N) (x : PermBits N)
    (st : Alg2State N) (t : Fin N) :
    alg2LoggedDemand inst x st t =
      st.demandReg + ∑ i : Fin N, if x t i then inst.demand i else 0 := by rfl

theorem alg2Step_condReg {N : ℕ} (inst : CVRPInstance N) (x : PermBits N) (y : DecisionBits N)
    (t : Fin N) (st : Alg2State N) :
    (alg2Step inst x y t st).condReg =
      if ht : 0 < t.val then
        let m : Fin (N - 1) := ⟨t.val - 1, by omega⟩
        let d₁ := alg2LoggedDemand inst x st t
        Function.update st.condReg m
          (st.condReg m || (decide (inst.capacity < d₁ ∧ y m = false) || y m))
      else st.condReg := by rfl

theorem alg2Step_demandReg_and_custReg_of_lt {N : ℕ} (inst : CVRPInstance N) (x : PermBits N)
    (y : DecisionBits N) (t : Fin N) (ht_lt : t.val + 1 < N) (st : Alg2State N) :
    let d₁ := alg2LoggedDemand inst x st t
    let a₁ := (alg2Step inst x y t st).condReg
    (alg2Step inst x y t st).demandReg =
      (if ht : 0 < t.val then
        if a₁ ⟨t.val - 1, by omega⟩ = true then
          d₁ - ∑ i : Fin N, if st.custReg i then inst.demand i else 0
        else d₁
      else d₁) ∧
    (alg2Step inst x y t st).custReg =
      fun i ↦
        if x t i then true
        else if ht : 0 < t.val then
          if a₁ ⟨t.val - 1, by omega⟩ = true then false else st.custReg i
        else st.custReg i := by
  dsimp only [alg2Step]
  by_cases hpos : 0 < t.val
  · simp only [hpos, ht_lt, and_self, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> exact ⟨rfl, rfl⟩
  · simp [hpos, ht_lt]

private lemma sum_ite_permMatrix {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x)
    (t : Fin N) (f : Fin N → ℕ) :
    ∑ i : Fin N, (if x t i then f i else 0) = f (permOfMatrix x hx t) := by
  have hcongr : ∑ i : Fin N, (if x t i then f i else 0) =
      ∑ i : Fin N, if permOfMatrix x hx t = i then f i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : permOfMatrix x hx t = i
    · have ht : x t i = true := (permOfMatrix_spec hx t i).mpr h
      simp [ht, h]
    · have hf : x t i = false := permOfMatrix_eq_false_of_ne hx h
      simp [hf, h]
  rw [hcongr]
  simp

private lemma alg2Step_succ_eq {N : ℕ} (inst : CVRPInstance N) {x : PermBits N}
    (hx : IsPermMatrix x) (y : DecisionBits N) (k : ℕ) (hk : k + 1 < N)
    (st : Alg2State N) (hret : st.condReg ⟨k, by omega⟩ = false) :
    let m : Fin (N - 1) := ⟨k, by omega⟩
    let j := permOfMatrix x hx ⟨k + 1, hk⟩
    let d₁ := st.demandReg + inst.demand j
    let stay := d₁ ≤ inst.capacity ∧ y m = false
    let out := alg2Step inst x y ⟨k + 1, hk⟩ st
    out.condReg = Function.update st.condReg m (!decide stay) ∧
    (k + 2 < N →
      out.demandReg = (if stay then d₁
        else d₁ - ∑ i : Fin N, if st.custReg i then inst.demand i else 0) ∧
      out.custReg = fun i ↦ if x ⟨k + 1, hk⟩ i then true else if stay then st.custReg i else false)
    := by
  intro m j d₁ stay out
  have hdlog : alg2LoggedDemand inst x st ⟨k + 1, hk⟩ = d₁ := by
    simp [alg2LoggedDemand, d₁, j, sum_ite_permMatrix hx]
  have hflip :
      (decide (inst.capacity < d₁ ∧ y m = false) || y m) = !decide stay := by
    dsimp only [stay]
    cases hy : y m
    · by_cases hle : d₁ ≤ inst.capacity
      · have hnot : ¬(inst.capacity < d₁) := by omega
        simp [hle, hnot]
      · have hgt : inst.capacity < d₁ := by omega
        simp [hle, hgt]
    · simp
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have ha₁ : out.condReg = Function.update st.condReg m (!decide stay) := by
    dsimp only [out, alg2Step]
    simp only [hpos, ↓reduceDIte, hdlog, Nat.add_sub_cancel, m, hret, Bool.false_or, hflip]
  refine ⟨ha₁, fun hlt ↦ ?_⟩
  have hboth : 0 < k + 1 ∧ k + 1 + 1 < N := ⟨hpos, hlt⟩
  dsimp only [out, alg2Step]
  simp only [hpos, hboth, ↓reduceDIte, hdlog, Nat.add_sub_cancel, m, hret, Bool.false_or, hflip,
    Function.update_self, ↓reduceIte]
  by_cases hst : stay
  · simp [hst]
  · simp [hst]

private lemma alg2Prefix_lockstep {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    ∀ k (hk : k ≤ N - 1),
      let st1 := decodePrefix hN inst x y k hk
      let st2 := alg2Prefix inst x y (k + 1) (by omega)
      st2.condReg = st1.returns ∧
      (k + 1 < N →
        st2.demandReg = st1.load ∧
        (∀ i : Fin N, st2.custReg i = true ↔ i ∈ st1.current) ∧
        (∑ i : Fin N, if st2.custReg i then inst.demand i else 0) = st1.load) := by
  intro k hk
  induction k with
  | zero =>
    have h0 := sum_ite_permMatrix hx ⟨0, hN⟩ inst.demand
    have harg0 := argMaxRow_eq_permOfMatrix hN hx ⟨0, hN⟩
    have ht0 : ¬(0 < (0 : ℕ)) := Nat.not_lt_zero 0
    dsimp only [alg2Prefix, alg2Step, alg2Init, alg2LoggedDemand, decodePrefix, decodeInit]
    simp only [ht0, ↓reduceDIte, zero_add, h0, harg0, true_and]
    intro hlt
    simp only [hlt, false_and, ↓reduceDIte, ↓reduceIte, true_and]
    refine ⟨?_, ?_⟩
    · intro i
      simp only [List.mem_singleton]
      by_cases h : x ⟨0, hN⟩ i = true
      · simp [h, (permOfMatrix_spec hx ⟨0, hN⟩ i).mp h]
      · have hfalse : x ⟨0, hN⟩ i = false := by
          cases hv : x ⟨0, hN⟩ i
          · rfl
          · exact (h hv).elim
        have hne : i ≠ permOfMatrix x hx ⟨0, hN⟩ := fun hEq ↦
          h ((permOfMatrix_spec hx ⟨0, hN⟩ i).mpr hEq.symm)
        simp [hfalse, hne]
    · have hcongr : ∑ i : Fin N, (if (if x ⟨0, hN⟩ i = true then true else false) = true then
          inst.demand i else 0) = ∑ i : Fin N, if x ⟨0, hN⟩ i = true then inst.demand i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases x ⟨0, hN⟩ i <;> simp
      rw [hcongr, sum_ite_permMatrix hx ⟨0, hN⟩ inst.demand]
  | succ k ih =>
    obtain ⟨hcond, hmid⟩ := ih (by omega)
    obtain ⟨hd, hcust, hsum⟩ := hmid (by omega)
    have hinv := decodePrefix_invariant hN inst x y k (by omega)
    set st1 := decodePrefix hN inst x y k (by omega)
    set st2 := alg2Prefix inst x y (k + 1) (by omega)
    set m : Fin (N - 1) := ⟨k, by omega⟩
    set j := permOfMatrix x hx ⟨k + 1, by omega⟩
    have hret_k : st2.condReg m = false := by
      rw [hcond]
      exact hinv.2.2.2.2.2.2.2 m le_rfl
    have hstep := alg2Step_succ_eq inst hx y k (by omega) st2 hret_k
    have harg_j : argMaxRow hN x ⟨k + 1, by omega⟩ = j :=
      argMaxRow_eq_permOfMatrix hN hx ⟨k + 1, by omega⟩
    have hj_not_cur : j ∉ st1.current := by
      intro hj_mem
      have hflat := hinv.2.2.2.2.2.1
      have hmem_flat : j ∈ (st1.completed ++ [st1.current]).flatten := by simp [hj_mem]
      rw [hflat, List.mem_map] at hmem_flat
      obtain ⟨s, _, hs⟩ := hmem_flat
      rw [argMaxRow_eq_permOfMatrix hN hx ⟨s.val, by omega⟩] at hs
      have hEq := (permOfMatrix x hx).injective hs
      have : s.val = k + 1 := congrArg Fin.val hEq
      omega
    have hj_cust_false : st2.custReg j = false := by
      cases hv : st2.custReg j with
      | false => rfl
      | true => exact (hj_not_cur ((hcust j).mp hv)).elim
    have hstay_iff : (st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false) ↔
        (st1.load + inst.demand j ≤ inst.capacity ∧ y m = false) := by
      rw [hd]
    constructor
    · change (alg2Step inst x y ⟨k + 1, by omega⟩ st2).condReg =
        (decodeStep hN inst x y m st1).returns
      rw [hstep.1, hcond]
      dsimp only [decodeStep]
      rw [harg_j]
      by_cases hc : st1.load + inst.demand j ≤ inst.capacity ∧ y m = false
      · have hc2 : st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false := hstay_iff.mpr hc
        have hd2 : decide (st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false) = true :=
          decide_eq_true hc2
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hc).elim)]
        change Function.update st1.returns m
            (!decide (st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false)) =
          Function.update st1.returns m false
        rw [hd2, Bool.not_true]
      · have hc2 : ¬(st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false) :=
          fun h ↦ hc (hstay_iff.mp h)
        have hd2 : decide (st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false) = false :=
          decide_eq_false hc2
        rw [ite_eq_right_iff.mpr (fun hp ↦ (hc hp).elim)]
        change Function.update st1.returns m
            (!decide (st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false)) =
          Function.update st1.returns m true
        rw [hd2, Bool.not_false]
    · intro hlt
      obtain ⟨hd_out, hc_out⟩ := hstep.2 (by omega)
      change (alg2Step inst x y ⟨k + 1, by omega⟩ st2).demandReg =
          (decodeStep hN inst x y m st1).load ∧
        (∀ i : Fin N, (alg2Step inst x y ⟨k + 1, by omega⟩ st2).custReg i = true ↔
          i ∈ (decodeStep hN inst x y m st1).current) ∧
        (∑ i : Fin N, if (alg2Step inst x y ⟨k + 1, by omega⟩ st2).custReg i then
          inst.demand i else 0) = (decodeStep hN inst x y m st1).load
      dsimp only [decodeStep]
      rw [harg_j]
      by_cases hc : st1.load + inst.demand j ≤ inst.capacity ∧ y m = false
      · have hc2 : st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false := hstay_iff.mpr hc
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hc).elim)]
        have hd_out' : (alg2Step inst x y ⟨k + 1, by omega⟩ st2).demandReg =
            st2.demandReg + inst.demand j := by
          rw [hd_out, ite_eq_left_iff.mpr (fun hn ↦ (hn hc2).elim)]
        have hc_out' : (alg2Step inst x y ⟨k + 1, by omega⟩ st2).custReg =
            fun i ↦ if x ⟨k + 1, by omega⟩ i then true else st2.custReg i := by
          rw [hc_out]
          funext i
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hc2).elim)]
        refine ⟨by rw [hd_out', hd], ?_, ?_⟩
        · intro i
          rw [hc_out']
          simp only [List.mem_append, List.mem_singleton]
          by_cases hxi : x ⟨k + 1, by omega⟩ i = true
          · have hi : i = j := ((permOfMatrix_spec hx ⟨k + 1, by omega⟩ i).mp hxi).symm
            subst hi
            simp [hxi]
          · have hxf : x ⟨k + 1, by omega⟩ i = false := by
              cases hv : x ⟨k + 1, by omega⟩ i
              · rfl
              · exact (hxi hv).elim
            have hne : i ≠ j := fun hEq ↦
              hxi ((permOfMatrix_spec hx ⟨k + 1, by omega⟩ i).mpr hEq.symm)
            simp [hxf, hne, hcust i]
        · rw [hc_out']
          have hcongr : ∑ i : Fin N,
              (if (if x ⟨k + 1, by omega⟩ i = true then true else st2.custReg i) = true then
                inst.demand i else 0) =
              (∑ i : Fin N, if st2.custReg i = true then inst.demand i else 0) +
                inst.demand j := by
            have hsplit : ∀ i : Fin N,
                (if (if x ⟨k + 1, by omega⟩ i = true then true else st2.custReg i) = true then
                  inst.demand i else 0) =
                (if st2.custReg i = true then inst.demand i else 0) +
                (if i = j then inst.demand i else 0) := by
              intro i
              by_cases hij : i = j
              · subst hij
                have ht : x ⟨k + 1, by omega⟩ j = true :=
                  (permOfMatrix_spec hx ⟨k + 1, by omega⟩ j).mpr rfl
                simp [ht, hj_cust_false]
              · have hf : x ⟨k + 1, by omega⟩ i = false :=
                  permOfMatrix_eq_false_of_ne hx (Ne.symm hij)
                simp [hf, hij]
            simp_rw [hsplit, Finset.sum_add_distrib]
            simp
          rw [hcongr, hsum]
      · have hc2 : ¬(st2.demandReg + inst.demand j ≤ inst.capacity ∧ y m = false) :=
          fun h ↦ hc (hstay_iff.mp h)
        rw [ite_eq_right_iff.mpr (fun hp ↦ (hc hp).elim)]
        have hd_out' : (alg2Step inst x y ⟨k + 1, by omega⟩ st2).demandReg =
            (st2.demandReg + inst.demand j) -
              ∑ i : Fin N, if st2.custReg i then inst.demand i else 0 := by
          rw [hd_out, ite_eq_right_iff.mpr (fun hp ↦ (hc2 hp).elim)]
        have hc_out' : (alg2Step inst x y ⟨k + 1, by omega⟩ st2).custReg =
            fun i ↦ if x ⟨k + 1, by omega⟩ i then true else false := by
          rw [hc_out]
          funext i
          rw [ite_eq_right_iff.mpr (fun hp ↦ (hc2 hp).elim)]
        refine ⟨by dsimp only; rw [hd_out', hd, hsum]; omega, ?_, ?_⟩
        · intro i
          rw [hc_out']
          simp only [List.mem_singleton]
          by_cases hxi : x ⟨k + 1, by omega⟩ i = true
          · have hi : i = j := ((permOfMatrix_spec hx ⟨k + 1, by omega⟩ i).mp hxi).symm
            subst hi
            simp [hxi]
          · have hxf : x ⟨k + 1, by omega⟩ i = false := by
              cases hv : x ⟨k + 1, by omega⟩ i
              · rfl
              · exact (hxi hv).elim
            have hne : i ≠ j := fun hEq ↦
              hxi ((permOfMatrix_spec hx ⟨k + 1, by omega⟩ i).mpr hEq.symm)
            simp [hxf, hne]
        · rw [hc_out']
          have hcongr : ∑ i : Fin N,
              (if (if x ⟨k + 1, by omega⟩ i = true then true else false) = true then
                inst.demand i else 0) =
              ∑ i : Fin N, if x ⟨k + 1, by omega⟩ i = true then inst.demand i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            cases x ⟨k + 1, by omega⟩ i <;> simp
          rw [hcongr, sum_ite_permMatrix hx ⟨k + 1, by omega⟩ inst.demand]

/-- Exact equivalence between Algorithm 2 (`alg:algorithm2`, `main.tex:434-487`) and the
depot-return condition bits of Algorithm 1 (`eqn:at`, `main.tex:496-503`). -/
theorem conditionEncode_eq_decodeReturns {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    conditionEncode inst x y = decodeReturns hN inst x y := by
  unfold conditionEncode decodeReturns decodeFinal
  have hN' : N - 1 + 1 = N := by omega
  have hlock := (alg2Prefix_lockstep hN inst hx y (N - 1) le_rfl).1
  simpa [hN'] using hlock

/-- Characterization of each condition bit $a_t$ (`eqn:at`, `main.tex:496-503`):
$a_t = 1$ iff $y_t = 1$ or the accumulated demand at step $t$ exceeds $Q$. -/
theorem conditionEncode_apply_iff {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) (m : Fin (N - 1)) :
    conditionEncode inst x y m = true ↔
      y m = true ∨
        inst.capacity < alg2LoggedDemand inst x
          (alg2Prefix inst x y (m.val + 1) (by omega)) ⟨m.val + 1, by omega⟩ := by
  rw [conditionEncode_eq_decodeReturns hN inst hx y]
  unfold decodeReturns decodeFinal
  have hstab : ∀ k (hk : k ≤ N - 1), m.val + 1 ≤ k →
      (decodePrefix hN inst x y k hk).returns m =
        (decodePrefix hN inst x y (m.val + 1) (by omega)).returns m := by
    intro k hk hmk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hEq : k = m.val
      · subst hEq; rfl
      · have hne : m ≠ ⟨k, by omega⟩ := fun h ↦ by
          have : m.val = k := congrArg Fin.val h
          omega
        change (decodeStep hN inst x y ⟨k, by omega⟩
            (decodePrefix hN inst x y k (by omega))).returns m = _
        dsimp only [decodeStep]
        split_ifs
        · exact (Function.update_of_ne hne false _).trans (ih (by omega) (by omega))
        · exact (Function.update_of_ne hne true _).trans (ih (by omega) (by omega))
  rw [hstab (N - 1) le_rfl m.isLt]
  have hlock := (alg2Prefix_lockstep hN inst hx y m.val (by omega)).2 (by omega)
  dsimp only [decodePrefix, decodeStep, alg2LoggedDemand]
  rw [hlock.1, sum_ite_permMatrix hx ⟨m.val + 1, by omega⟩ inst.demand,
    argMaxRow_eq_permOfMatrix hN hx ⟨m.val + 1, by omega⟩]
  split_ifs with hcond
  · simp only [Function.update_self, Bool.false_eq_true, false_iff, not_or]
    exact ⟨by simp [hcond.2], by omega⟩
  · simp only [Function.update_self, true_iff]
    cases hy : y m
    · right
      have : ¬((decodePrefix hN inst x y m.val (by omega)).load +
          inst.demand (permOfMatrix x hx ⟨m.val + 1, by omega⟩) ≤ inst.capacity) :=
        fun hle ↦ hcond ⟨hle, hy⟩
      omega
    · left; rfl

private lemma alg2Prefix_demandReg_le_capacity {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    ∀ k (hk : k < N), (alg2Prefix inst x y k (by omega)).demandReg ≤ inst.capacity := by
  intro k hk
  cases k with
  | zero => simp [alg2Prefix, alg2Init]
  | succ k =>
    have hlock := (alg2Prefix_lockstep hN inst hx y k (by omega)).2 hk
    have hinv := decodePrefix_invariant hN inst x y k (by omega)
    rw [hlock.1]
    exact hinv.2.2.2.2.1

/-- Stepwise register invariant of Algorithm 2 on $x \in F_x$ for every prefix `k < N`:
tracks customer freshness, demand-sum equality, capacity bound, unvisited condition bits,
and step-1 customer equality $c = x_1$ (`main.tex:671-672`). -/
theorem alg2Prefix_register_invariant {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    ∀ k (hk : k < N),
      let st := alg2Prefix inst x y k (by omega)
      (∀ i : Fin N, st.custReg i = true → ∃ s : Fin N, s.val < k ∧ x s i = true) ∧
      (∑ i : Fin N, if st.custReg i then inst.demand i else 0) = st.demandReg ∧
      st.demandReg ≤ inst.capacity ∧
      (∀ m : Fin (N - 1), k ≤ m.val + 1 → st.condReg m = false) ∧
      (k = 1 → st.custReg = x ⟨0, hN⟩) := by
  intro k hk
  cases k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp [alg2Prefix, alg2Init] at hi
    · simp [alg2Prefix, alg2Init]
    · simp [alg2Prefix, alg2Init]
    · intro m _; rfl
    · intro h; omega
  | succ k' =>
    have hlock := alg2Prefix_lockstep hN inst hx y k' (by omega)
    obtain ⟨hd, hcust, hsum⟩ := hlock.2 hk
    have hinv := decodePrefix_invariant hN inst x y k' (by omega)
    refine ⟨?_, by rw [hsum, hd], by rw [hd]; exact hinv.2.2.2.2.1, ?_, ?_⟩
    · intro i hi
      have hmem : i ∈ (decodePrefix hN inst x y k' (by omega)).current := (hcust i).mp hi
      have hflat : i ∈ ((decodePrefix hN inst x y k' (by omega)).completed ++
          [(decodePrefix hN inst x y k' (by omega)).current]).flatten := by simp [hmem]
      rw [hinv.2.2.2.2.2.1, List.mem_map] at hflat
      obtain ⟨s, _, hs⟩ := hflat
      rw [argMaxRow_eq_permOfMatrix hN hx ⟨s.val, by omega⟩] at hs
      refine ⟨⟨s.val, by omega⟩, s.isLt, (permOfMatrix_spec hx _ i).mpr hs⟩
    · intro m hm
      rw [hlock.1]
      exact hinv.2.2.2.2.2.2.2 m (by omega)
    · intro hk1
      have hk0 : k' = 0 := by omega
      subst hk0
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [hcust i]
      change i ∈ [argMaxRow hN x ⟨0, hN⟩] ↔ x ⟨0, hN⟩ i = true
      rw [List.mem_singleton, argMaxRow_eq_permOfMatrix hN hx ⟨0, hN⟩,
        permOfMatrix_spec hx ⟨0, hN⟩ i, eq_comm]

/-- Demand register range invariant (`main.tex:663-665`): at every time step $t \in \mathrm{Fin}\,N$
of Algorithm 2 on $x \in F_x$, the logged demand value lies in
$[\min(q),\, Q + \max(q)]$ and strictly fits in $K = \lceil \log_2(Q + \max(q) + 1) \rceil$
qubits (zero modular overflow). -/
theorem conditionEncode_demand_bounds {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) (t : Fin N) :
    let d := alg2LoggedDemand inst x (alg2Prefix inst x y t.val (by omega)) t
    minDemand hN inst ≤ d ∧ d ≤ inst.capacity + maxDemand inst ∧ d < 2 ^ demandQubits inst := by
  dsimp only [alg2LoggedDemand]
  rw [sum_ite_permMatrix hx t inst.demand]
  have hmin : minDemand hN inst ≤ inst.demand (permOfMatrix x hx t) := minDemand_le hN inst _
  have hmax : inst.demand (permOfMatrix x hx t) ≤ maxDemand inst := le_maxDemand inst _
  have hpow : inst.capacity + maxDemand inst < 2 ^ demandQubits inst :=
    capacity_add_maxDemand_lt_two_pow inst
  have hprev : (alg2Prefix inst x y t.val (by omega)).demandReg ≤ inst.capacity :=
    alg2Prefix_demandReg_le_capacity hN inst hx y t.val t.isLt
  omega

/-- Repaired reformulated cost function $\mathcal{C}(x, a)$ (`eqn:cx`, `main.tex:505-512`),
correcting the final-step index to $x_{N, i}$ (replacing the printed $x_{N-1, i}$ in `eqn:cx1`)
and using single sums $\sum_i (w_{i0} x_{t-1, i} + w_{0i} x_{t, i})$ for depot returns
(replacing the printed double sum in `eqn:cx3` which overcounts by $N - 1$). -/
def reformulatedCost {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (a : DecisionBits N) : ℝ :=
  (∑ i : Fin N, inst.weight depot (customerVertex i) * bitReal (x ⟨0, hN⟩ i)) +
  (∑ i : Fin N, inst.weight (customerVertex i) depot * bitReal (x ⟨N - 1, by omega⟩ i)) +
  ∑ m : Fin (N - 1),
    ((1 - bitReal (a m)) *
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inst.weight (customerVertex i) (customerVertex j) *
            bitReal (x ⟨m.val, by omega⟩ i) * bitReal (x ⟨m.val + 1, by omega⟩ j)
        else 0) +
    bitReal (a m) *
      ∑ i : Fin N,
        (inst.weight (customerVertex i) depot * bitReal (x ⟨m.val, by omega⟩ i) +
          inst.weight depot (customerVertex i) * bitReal (x ⟨m.val + 1, by omega⟩ i)))

/-- Additive decomposition of `reformulatedCost` into boundary depot edges, 3-body inter-customer
transitions, and separated depot-return sums. -/
theorem reformulatedCost_split {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (a : DecisionBits N) :
    reformulatedCost hN inst x a =
      ((∑ i : Fin N, inst.weight depot (customerVertex i) * bitReal (x ⟨0, hN⟩ i)) +
       (∑ i : Fin N, inst.weight (customerVertex i) depot * bitReal (x ⟨N - 1, by omega⟩ i))) +
      ((∑ m : Fin (N - 1), (1 - bitReal (a m)) * ∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then inst.weight (customerVertex i) (customerVertex j) *
            bitReal (x ⟨m.val, by omega⟩ i) * bitReal (x ⟨m.val + 1, by omega⟩ j) else 0) +
       ((∑ m : Fin (N - 1), bitReal (a m) *
          ∑ i : Fin N, inst.weight (customerVertex i) depot * bitReal (x ⟨m.val, by omega⟩ i)) +
        ∑ m : Fin (N - 1), bitReal (a m) *
          ∑ i : Fin N, inst.weight depot (customerVertex i) *
            bitReal (x ⟨m.val + 1, by omega⟩ i))) := by
  unfold reformulatedCost
  simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]

/-- Alternative quadratic depot-return repair of `eqn:cx3` using
$\sum_{i \neq j} (w_{i0} + w_{0j}) x_{t-1, i} x_{t, j}$. -/
def reformulatedCostQuad {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (x : PermBits N)
    (a : DecisionBits N) : ℝ :=
  (∑ i : Fin N, inst.weight depot (customerVertex i) * bitReal (x ⟨0, hN⟩ i)) +
  (∑ i : Fin N, inst.weight (customerVertex i) depot * bitReal (x ⟨N - 1, by omega⟩ i)) +
  ∑ m : Fin (N - 1),
    ((1 - bitReal (a m)) *
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inst.weight (customerVertex i) (customerVertex j) *
            bitReal (x ⟨m.val, by omega⟩ i) * bitReal (x ⟨m.val + 1, by omega⟩ j)
        else 0) +
    bitReal (a m) *
      ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          (inst.weight (customerVertex i) depot + inst.weight depot (customerVertex j)) *
            bitReal (x ⟨m.val, by omega⟩ i) * bitReal (x ⟨m.val + 1, by omega⟩ j)
        else 0)

/-- Literal formula printed in `eqn:cx1`–`eqn:cx3` (`main.tex:507-509`), defined for $N \ge 2$
where 1-indexed $x_{N-1, i}$ corresponds to 0-indexed row `⟨N - 2, _⟩`. -/
def literalReformulatedCost {N : ℕ} (hN : 2 ≤ N) (inst : CVRPInstance N) (x : PermBits N)
    (a : DecisionBits N) : ℝ :=
  (∑ i : Fin N, inst.weight depot (customerVertex i) * bitReal (x ⟨0, by omega⟩ i)) +
  (∑ i : Fin N, inst.weight (customerVertex i) depot * bitReal (x ⟨N - 2, by omega⟩ i)) +
  ∑ m : Fin (N - 1),
    ((1 - bitReal (a m)) *
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inst.weight (customerVertex i) (customerVertex j) *
            bitReal (x ⟨m.val, by omega⟩ i) * bitReal (x ⟨m.val + 1, by omega⟩ j)
        else 0) +
    bitReal (a m) *
      ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inst.weight (customerVertex i) depot * bitReal (x ⟨m.val, by omega⟩ i) +
            inst.weight depot (customerVertex j) * bitReal (x ⟨m.val + 1, by omega⟩ j)
        else 0)

private lemma double_sum_ne_permMatrix {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x)
    {t₁ t₂ : Fin N} (ht : t₁ ≠ t₂) (f : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then f i j * bitReal (x t₁ i) * bitReal (x t₂ j) else 0) =
    f (permOfMatrix x hx t₁) (permOfMatrix x hx t₂) := by
  set p₁ := permOfMatrix x hx t₁
  set p₂ := permOfMatrix x hx t₂
  have hp : p₁ ≠ p₂ := fun hEq ↦ ht ((permOfMatrix x hx).injective hEq)
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, if i ≠ j then f i j * bitReal (x t₁ i) * bitReal (x t₂ j) else 0) =
      if i = p₁ then f p₁ p₂ else 0 := by
    intro i
    by_cases hi : i = p₁
    · subst hi
      have hxt₁ : x t₁ p₁ = true := (permOfMatrix_spec hx t₁ p₁).mpr rfl
      have hcongr : (∑ j : Fin N,
          if p₁ ≠ j then f p₁ j * bitReal (x t₁ p₁) * bitReal (x t₂ j) else 0) =
          ∑ j : Fin N, if p₂ = j then f p₁ j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : p₂ = j
        · subst hj
          have hxt₂ : x t₂ p₂ = true := (permOfMatrix_spec hx t₂ p₂).mpr rfl
          simp [hp, hxt₁, hxt₂]
        · have hxt₂ : x t₂ j = false := permOfMatrix_eq_false_of_ne hx hj
          by_cases hne : p₁ ≠ j <;> simp [hne, hxt₂, hj]
      rw [hcongr]
      simp
    · have hxt₁ : x t₁ i = false := permOfMatrix_eq_false_of_ne hx (Ne.symm hi)
      simp [hi, hxt₁]
  simp_rw [hinner]
  simp

/-- Both repaired forms of $\mathcal{C}(x, a)$ coincide on every permutation matrix $x \in F_x$. -/
theorem reformulatedCostQuad_eq_reformulatedCost {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (a : DecisionBits N) :
    reformulatedCostQuad hN inst x a = reformulatedCost hN inst x a := by
  unfold reformulatedCostQuad reformulatedCost
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  have ht : (⟨m.val, by omega⟩ : Fin N) ≠ ⟨m.val + 1, by omega⟩ := by
    intro h
    have hval : m.val = m.val + 1 := congrArg Fin.val h
    omega
  rw [double_sum_ne_permMatrix hx ht
    (fun i j ↦ inst.weight (customerVertex i) depot + inst.weight depot (customerVertex j)),
    Finset.sum_add_distrib, sum_mul_bitReal_permMatrix hx, sum_mul_bitReal_permMatrix hx]

/-- Exact evaluation of `reformulatedCost` on a permutation matrix $x \in F_x$. -/
theorem reformulatedCost_eq_perm_sum {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (a : DecisionBits N) :
    let π := permOfMatrix x hx
    reformulatedCost hN inst x a =
      inst.weight depot (customerVertex (π ⟨0, hN⟩)) +
      inst.weight (customerVertex (π ⟨N - 1, by omega⟩)) depot +
      ∑ m : Fin (N - 1),
        if a m then
          inst.weight (customerVertex (π ⟨m.val, by omega⟩)) depot +
            inst.weight depot (customerVertex (π ⟨m.val + 1, by omega⟩))
        else
          inst.weight (customerVertex (π ⟨m.val, by omega⟩))
            (customerVertex (π ⟨m.val + 1, by omega⟩)) := by
  unfold reformulatedCost
  rw [sum_mul_bitReal_permMatrix hx, sum_mul_bitReal_permMatrix hx]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have ht : (⟨m.val, by omega⟩ : Fin N) ≠ ⟨m.val + 1, by omega⟩ := by
    intro h
    have hval : m.val = m.val + 1 := congrArg Fin.val h
    omega
  rw [double_sum_ne_permMatrix hx ht (fun i j ↦ inst.weight (customerVertex i) (customerVertex j)),
    Finset.sum_add_distrib, sum_mul_bitReal_permMatrix hx, sum_mul_bitReal_permMatrix hx]
  cases a m <;> simp

private lemma decodePrefix_edgeCost {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    ∀ k (hk : k ≤ N - 1),
      let π := permOfMatrix x hx
      let st := decodePrefix hN inst x y k hk
      edgeListCost inst st.edges =
        inst.weight depot (customerVertex (π ⟨0, hN⟩)) +
        ∑ m : Fin k,
          if st.returns ⟨m.val, by omega⟩ then
            inst.weight (customerVertex (π ⟨m.val, by omega⟩)) depot +
              inst.weight depot (customerVertex (π ⟨m.val + 1, by omega⟩))
          else
            inst.weight (customerVertex (π ⟨m.val, by omega⟩))
              (customerVertex (π ⟨m.val + 1, by omega⟩)) := by
  intro k hk
  induction k with
  | zero =>
    simp [decodePrefix, decodeInit, argMaxRow_eq_permOfMatrix hN hx]
  | succ k ih =>
    have hprev := ih (by omega)
    have hinv := decodePrefix_invariant hN inst x y k (by omega)
    dsimp only [decodePrefix, decodeStep]
    rw [hinv.1, argMaxRow_eq_permOfMatrix hN hx ⟨k, by omega⟩,
      argMaxRow_eq_permOfMatrix hN hx ⟨k + 1, by omega⟩]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hcond :
        (decodePrefix hN inst x y k (by omega)).load +
          inst.demand (permOfMatrix x hx ⟨k + 1, by omega⟩) ≤ inst.capacity ∧
        y ⟨k, by omega⟩ = false
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
      simp only [edgeListCost_append, edgeListCost_cons, edgeListCost_nil,
        add_zero, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      have hcongr : ∑ m : Fin k,
          (if Function.update (decodePrefix hN inst x y k (by omega)).returns ⟨k, by omega⟩ false
              ⟨m.val, by omega⟩ = true then
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩)) depot +
              inst.weight depot (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))
          else
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩))
              (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))) =
          ∑ m : Fin k,
          (if (decodePrefix hN inst x y k (by omega)).returns ⟨m.val, by omega⟩ = true then
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩)) depot +
              inst.weight depot (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))
          else
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩))
              (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hne : (⟨m.val, by omega⟩ : Fin (N - 1)) ≠ ⟨k, by omega⟩ := by
          intro h
          have hval : m.val = k := congrArg Fin.val h
          have hmv := m.isLt
          omega
        rw [Function.update_of_ne hne]
      rw [hcongr, hprev]
      ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (hcond hp).elim)]
      simp only [edgeListCost_append, edgeListCost_cons, edgeListCost_nil,
        add_zero, Function.update_self, ↓reduceIte]
      have hcongr : ∑ m : Fin k,
          (if Function.update (decodePrefix hN inst x y k (by omega)).returns ⟨k, by omega⟩ true
              ⟨m.val, by omega⟩ = true then
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩)) depot +
              inst.weight depot (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))
          else
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩))
              (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))) =
          ∑ m : Fin k,
          (if (decodePrefix hN inst x y k (by omega)).returns ⟨m.val, by omega⟩ = true then
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩)) depot +
              inst.weight depot (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))
          else
            inst.weight (customerVertex (permOfMatrix x hx ⟨m.val, by omega⟩))
              (customerVertex (permOfMatrix x hx ⟨m.val + 1, by omega⟩))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hne : (⟨m.val, by omega⟩ : Fin (N - 1)) ≠ ⟨k, by omega⟩ := by
          intro h
          have hval : m.val = k := congrArg Fin.val h
          have hmv := m.isLt
          omega
        rw [Function.update_of_ne hne]
      rw [hcongr, hprev]
      ring

/-- Main cost-equivalence theorem: for every feasible encoding $(x, y) \in F_x \times F_y$,
evaluating the repaired reformulated cost $\mathcal{C}(x, a)$ at the condition vector
$a = \mathrm{conditionEncode}(x, y)$ produced by Algorithm 2 equals the decoded total distance
$C(x, y)$ of Algorithm 1 (`main.tex:389, 496-515`). -/
theorem reformulatedCost_eq_encodingCost {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    reformulatedCost hN inst x (conditionEncode inst x y) = encodingCost hN inst (x, y) := by
  rw [conditionEncode_eq_decodeReturns hN inst hx y, reformulatedCost_eq_perm_sum hN inst hx]
  unfold encodingCost decodeEdges decodeReturns decodeFinal
  have hinv := decodePrefix_invariant hN inst x y (N - 1) le_rfl
  have hcost := decodePrefix_edgeCost hN inst hx y (N - 1) le_rfl
  rw [edgeListCost_append, edgeListCost_cons, edgeListCost_nil, add_zero, hcost, hinv.1,
    argMaxRow_eq_permOfMatrix hN hx ⟨N - 1, by omega⟩]
  ring

/-- Counterexample for `eqn:cx1` (`main.tex:507`): with the printed last-step term
$\sum_{i=1}^N w_{i0} x_{N-1, i}$ (instead of $x_{N, i}$), `literalReformulatedCost` disagrees
with the decoded CVRP cost $C(x, y)$ even for $N = 2$ and zero depot returns ($a = 0$). -/
theorem literalReformulatedCost_discrepancy_last_step :
    ∃ (inst : CVRPInstance 2) (x : PermBits 2) (y : DecisionBits 2),
      IsPermMatrix x ∧
      (∀ u v : Fin 3, 0 < inst.weight u v) ∧
      literalReformulatedCost (by decide : 2 ≤ 2) inst x (conditionEncode inst x y) ≠
        encodingCost (by decide : 0 < 2) inst (x, y) := by
  let inst : CVRPInstance 2 :=
    { demand := fun _ ↦ 1
      capacity := 2
      weight := fun u v ↦ if u = customerVertex (1 : Fin 2) ∧ v = depot then 5 else 1
      demand_le_capacity := fun _ ↦ by decide }
  let x : PermBits 2 := matrixOfPerm 1
  let y : DecisionBits 2 := fun _ ↦ false
  have hx : IsPermMatrix x := matrixOfPerm_isPermMatrix 1
  have harg : ∀ t : Fin 2, argMaxRow (by decide : 0 < 2) x t = t := fun t ↦ by
    rw [argMaxRow_eq_permOfMatrix (by decide) hx t, permOfMatrix_matrixOfPerm]; rfl
  refine ⟨inst, x, y, hx, ?_, ?_⟩
  · intro u v
    dsimp only [inst]
    split_ifs <;> norm_num
  · have ha : conditionEncode inst x y = fun _ ↦ false := by
      rw [conditionEncode_eq_decodeReturns (by decide) inst hx y]
      funext m
      fin_cases m
      simp [decodeReturns, decodeFinal, decodePrefix, decodeStep, decodeInit, harg, inst, y]
    have hlit : literalReformulatedCost (by decide : 2 ≤ 2) inst x
        (conditionEncode inst x y) = 3 := by
      rw [ha]
      simp [literalReformulatedCost, inst, x, matrixOfPerm_apply, Fin.sum_univ_two]
      norm_num
    have henc : encodingCost (by decide : 0 < 2) inst (x, y) = 7 := by
      simp [encodingCost, decodeEdges, decodeFinal, decodePrefix, decodeStep, decodeInit, harg,
        inst, y]
      norm_num
    linarith

/-- Counterexample for `eqn:cx3` (`main.tex:509`): for $N = 3$ with uniform unit weights
$w_{ij} = 1$ (eliminating the `eqn:cx1` effect), the double sum
$\sum_{i \neq j} (w_{i0} x_{t-1, i} + w_{0j} x_{t, j})$ multiplies each intermediate depot
return by $N - 1 = 2$, yielding $7 \neq 5 = C(x, y)$. -/
theorem literalReformulatedCost_discrepancy_double_sum :
    ∃ (inst : CVRPInstance 3) (x : PermBits 3) (y : DecisionBits 3),
      IsPermMatrix x ∧
      (∀ u v : Fin 4, inst.weight u v = 1) ∧
      literalReformulatedCost (by decide : 2 ≤ 3) inst x (conditionEncode inst x y) = 7 ∧
      encodingCost (by decide : 0 < 3) inst (x, y) = 5 := by
  let inst : CVRPInstance 3 :=
    { demand := fun _ ↦ 1
      capacity := 3
      weight := fun _ _ ↦ 1
      demand_le_capacity := fun _ ↦ by decide }
  let x : PermBits 3 := matrixOfPerm 1
  let y : DecisionBits 3 := fun m ↦ decide (m.val = 0)
  have hx : IsPermMatrix x := matrixOfPerm_isPermMatrix 1
  have harg : ∀ t : Fin 3, argMaxRow (by decide : 0 < 3) x t = t := fun t ↦ by
    rw [argMaxRow_eq_permOfMatrix (by decide) hx t, permOfMatrix_matrixOfPerm]; rfl
  refine ⟨inst, x, y, hx, fun _ _ ↦ rfl, ?_, ?_⟩
  · have ha : conditionEncode inst x y = fun m ↦ decide (m.val = 0) := by
      rw [conditionEncode_eq_decodeReturns (by decide) inst hx y]
      funext m
      fin_cases m <;>
        simp [decodeReturns, decodeFinal, decodePrefix, decodeStep, decodeInit, harg, inst, y]
    rw [ha]
    simp [literalReformulatedCost, inst, x, matrixOfPerm_apply, Fin.sum_univ_three,
      Fin.sum_univ_two]
    norm_num
  · simp [encodingCost, decodeEdges, decodeFinal, decodePrefix, decodeStep, decodeInit, harg,
      inst, y]
    norm_num

/-- Concrete verification of Figure 2 (`fig:problem_encoding`, `main.tex:399-402`):
for a 5-customer instance with visit order `[3, 4, 5, 1, 2]` (0-indexed `[2, 3, 4, 0, 1]`),
demands `(q₁, q₂, q₃, q₄, q₅) = (2, 1, 1, 1, 2)`, capacity `Q = 4`, and `y₂ = 1` (all other
`yₜ = 0`), the vehicle returns to the depot before `V₄` (due to `y₂ = 1`) and before `V₁`
(due to capacity insufficiency `1 + 2 + 2 = 5 > 4`), yielding the 3 routes
`[[V₃], [V₄, V₅], [V₁, V₂]]`. -/
theorem figure2_decoding_witness :
    let inst : CVRPInstance 5 :=
      { demand := ![2, 1, 1, 1, 2]
        capacity := 4
        weight := fun _ _ ↦ 1
        demand_le_capacity := by intro i; fin_cases i <;> decide }
    let π : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective ![2, 3, 4, 0, 1] (by decide)
    let x : PermBits 5 := matrixOfPerm π
    let y : DecisionBits 5 := ![true, false, false, false]
    IsPermMatrix x ∧
      decodeRoutes (by decide : 0 < 5) inst x y = [[2], [3, 4], [0, 1]] ∧
      conditionEncode inst x y = ![true, false, true, false] ∧
      IsFeasibleSolution inst (decodeRoutes (by decide : 0 < 5) inst x y) := by
  intro inst π x y
  have hx : IsPermMatrix x := matrixOfPerm_isPermMatrix π
  have harg : ∀ t : Fin 5, argMaxRow (by decide : 0 < 5) x t = π t := fun t ↦ by
    rw [argMaxRow_eq_permOfMatrix (by decide) hx t, permOfMatrix_matrixOfPerm]
  refine ⟨hx, ?_, ?_, decodeRoutes_feasible (by decide) inst hx⟩
  · simp [decodeRoutes, decodeFinal, decodePrefix, decodeStep, decodeInit, harg, inst, π, y]
  · rw [conditionEncode_eq_decodeReturns (by decide) inst hx y]
    funext m
    fin_cases m <;>
      simp [decodeReturns, decodeFinal, decodePrefix, decodeStep, decodeInit, harg, inst, π, y]

end Papers.arxiv_2308_08785

end
