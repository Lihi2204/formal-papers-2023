module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.REEnum
public import Papers.arxiv_2301_01696.TreeStructure
public import Papers.arxiv_2301_01696.TwistedTorus

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Unbounded `2`-Paths): Witness Finder and Subdivided-Arc Host Construction

This module implements the computable data and polynomial-time `EdgeColHost` builder used by
`TreeCaseH2Path` to prove `⊕W[1]`-hardness of `⊕Sub(𝒯)` when a recursively enumerable class of
trees `𝒯` contains `2`-paths of unbounded length:

1. `twoPathSubdivLen m := 2 * (m * m) + 2` (`M`) and
   `twoPathLen m := (2 * (m * m) + 1) * M + 2 * (m * m)` (`L`).
2. `IsDeg2Path T path L`: `path = [q_0, p_0, ..., p_L, q_L]` is a simple path of `L + 3` vertices
   in `T`, all of degree `2` in `T.induced`. Any `2`-path of length `≥ L + 4` in `T` yields such
   a `path` (`exists_isDeg2Path_of_isTwoPath`).
3. `findDeg2Path (k, T)`: deterministic polynomial-time (hence computable) witness finder
   recovering a valid `IsDeg2Path T path (twoPathLen (torusSide k))` whenever one exists.
4. `twoPathHost`: given `((k, m), (T, path))` and a `splitTorusGraph m`-coloured host graph `x`,
   builds the `4`-tagged `EdgeColHost` (tag `0`: `T \ interior`, tag `1`: `u_in`, tag `2`: `u_out`,
   tag `3`: `M - 1` internal vertices per oriented arc instance) in polynomial time, and proves
   `IsColorDisjoint` and the parameter-only colour bound `numColors ≤ graphSize T + 2 * m^2 + 3`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Lengths and Degree-2 Path Predicate -/

section Deg2Path

/-- Number of edges `M = 2 m^2 + 2` in each subdivided directed arc of `splitTorusGraph m`. -/
@[expose]
def twoPathSubdivLen (m : ℕ) : ℕ :=
  2 * (m * m) + 2

/-- Required length `L = (2 m^2 + 1) * M + 2 m^2` of the interior path `p_0, ..., p_L`. -/
@[expose]
def twoPathLen (m : ℕ) : ℕ :=
  (2 * (m * m) + 1) * twoPathSubdivLen m + 2 * (m * m)

/-- A list `path` of length `L + 3` representing `[q_0, p_0, ..., p_L, q_L]` in `T`, where every
vertex of `path` lies in `T.vertices`, is distinct, consecutive vertices are adjacent in `T`, and
every vertex of `path` has degree `2` in `T.induced`. -/
@[expose]
def IsDeg2Path (T : Graph) (path : List ℕ) (L : ℕ) : Prop :=
  path.length = L + 3 ∧
  path.Nodup ∧
  (∀ v ∈ path, v ∈ T.vertices) ∧
  (∀ i (hi : i + 1 < path.length), T.toSimpleGraph.Adj path[i] path[i + 1]) ∧
  (∀ v ∈ path, ∀ hv : v ∈ T.vertices, T.induced.degree ⟨v, hv⟩ = 2)

/-- Any `2`-path of length `a ≥ L + 4` in `T.induced` contains an `IsDeg2Path T path L` on its
internal vertices `1 .. L + 3`. -/
theorem exists_isDeg2Path_of_isTwoPath {T : Graph} {u v : {w // w ∈ T.vertices}} {a L : ℕ}
    (p : T.induced.Walk u v) (hp : IsTwoPath T.induced a p) (ha : L + 4 ≤ a) :
    ∃ path : List ℕ, IsDeg2Path T path L := by
  rcases hp with ⟨hpath, hlen, _, _, _, hdeg⟩
  let path : List ℕ := (List.range (L + 3)).map fun i => (p.getVert (i + 1)).1
  have hget_inj : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
      p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hi' : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hj' : j < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p hi
    have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p hj
    have helem : p.support[i]'hi' = p.support[j]'hj' := by rw [← h1, ← h2, heq]
    exact hpath.support_nodup.getElem_inj_iff.mp helem
  refine ⟨path, ?_, ?_, ?_, ?_, ?_⟩
  · simp [path]
  · refine (List.nodup_range (n := L + 3)).map_on ?_
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have hsub : p.getVert (i + 1) = p.getVert (j + 1) := Subtype.ext heq
    have := hget_inj (i + 1) (j + 1) (by omega) (by omega) hsub
    omega
  · intro x hx
    simp only [path, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact (p.getVert (i + 1)).2
  · intro i hi
    have hi' : i + 1 < L + 3 := by simpa [path] using hi
    have h1 : path[i] = (p.getVert (i + 1)).1 := by simp [path]
    have h2 : path[i + 1] = (p.getVert (i + 2)).1 := by simp [path]
    rw [h1, h2]
    exact p.adj_getVert_succ (by omega)
  · intro x hx hv
    simp only [path, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact hdeg (i + 1) (by omega) (by omega)

end Deg2Path

/-! ### 2. Deterministic Witness Finder `findDeg2Path` -/

section Finder

theorem graphNbrs_length_eq_degree (T : Graph) (v : {w // w ∈ T.vertices}) :
    (graphNbrs T v.1).length = T.induced.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (graphNbrs T v.1).toFinset.card = (graphNbrs T v.1).length :=
    List.toFinset_card_of_nodup (nodup_graphNbrs T v.1)
  rw [← hcard]
  refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
  · exact (mem_graphNbrs_iff.mp (List.mem_toFinset.mp hw)).1
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset]
    exact (mem_graphNbrs_iff.mp (List.mem_toFinset.mp hw)).2
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro u hu
    simp only [SimpleGraph.mem_neighborFinset] at hu
    exact ⟨u.1, List.mem_toFinset.mpr (mem_graphNbrs_iff.mpr ⟨u.2, hu⟩),
      Subtype.ext rfl⟩

/-- Extend a reversed path `curr :: prev :: rest` by the unique neighbour of `curr` other than
`prev`, provided `curr` has degree `2` in `T`. -/
@[expose]
def stepDeg2Rev (T : Graph) (acc : Option (List ℕ)) : Option (List ℕ) :=
  match acc with
  | none => none
  | some (curr :: prev :: rest) =>
      let ns := graphNbrs T curr
      if ns.length = 2 then
        match (ns.filter fun w => decide (w ≠ prev)).head? with
        | none => none
        | some nxt =>
            if (graphNbrs T nxt).length = 2 then some (nxt :: curr :: prev :: rest) else none
      else none
  | some _ => none

/-- Check whether a list `l : List ℕ` has no duplicate elements. -/
@[expose]
def listNodupBool (l : List ℕ) : Bool :=
  (List.range l.length).all fun i =>
    (List.range l.length).all fun j =>
      decide (i = j ∨ l.getD i 0 ≠ l.getD j 0)

theorem listNodupBool_eq_true_iff (l : List ℕ) : listNodupBool l = true ↔ l.Nodup := by
  unfold listNodupBool
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j heq
    have hi := i.2
    have hj := j.2
    rcases h i.1 hi j.1 hj with hij | hne
    · exact Fin.ext hij
    · exfalso
      apply hne
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact heq
  · intro h i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr fun heq => hij ?_
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
      have := h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      exact congrArg Fin.val this

/-- Trace a degree-`2` path of `L + 3` vertices starting from an oriented edge `(u, v)`. -/
@[expose]
def traceDeg2From (T : Graph) (L : ℕ) (e : ℕ × ℕ) : Option (List ℕ) :=
  let init : Option (List ℕ) :=
    if (graphNbrs T e.1).length = 2 ∧ (graphNbrs T e.2).length = 2 then
      some [e.2, e.1]
    else none
  match (List.replicate (L + 1) T).foldl (fun acc G => stepDeg2Rev G acc) init with
  | none => none
  | some rev => if listNodupBool rev then some rev else none

/-- Deterministic witness finder: given `(k, T)`, searches oriented edges of `T` for a simple
degree-`2` path of length `twoPathLen (torusSide k) + 3`. -/
@[expose]
def findDeg2Path (p : ℕ × Graph) : Option (List ℕ) :=
  let m := torusSide p.1
  let L := twoPathLen m
  let dirEdges := p.2.edgeList ++ p.2.edgeList.map Prod.swap
  (dirEdges.filterMap fun e => traceDeg2From p.2 L e).head?

private theorem stepDeg2Rev_spec {T : Graph} {rev rev' : List ℕ}
    (h : stepDeg2Rev T (some rev) = some rev')
    (hmem : ∀ v ∈ rev, v ∈ T.vertices)
    (hdeg : ∀ v ∈ rev, ∀ hv : v ∈ T.vertices, T.induced.degree ⟨v, hv⟩ = 2)
    (hadj : ∀ i (hi : i + 1 < rev.length), T.toSimpleGraph.Adj rev[i] rev[i + 1]) :
    rev'.length = rev.length + 1 ∧
    (∀ v ∈ rev', v ∈ T.vertices) ∧
    (∀ v ∈ rev', ∀ hv : v ∈ T.vertices, T.induced.degree ⟨v, hv⟩ = 2) ∧
    (∀ i (hi : i + 1 < rev'.length), T.toSimpleGraph.Adj rev'[i] rev'[i + 1]) := by
  cases rev with
  | nil => simp [stepDeg2Rev] at h
  | cons curr rest =>
    cases rest with
    | nil => simp [stepDeg2Rev] at h
    | cons prev tail =>
      dsimp only [stepDeg2Rev] at h
      split_ifs at h with h2
      cases hhd : ((graphNbrs T curr).filter fun w => decide (w ≠ prev)).head? with
      | none => rw [hhd] at h; cases h
      | some nxt =>
        rw [hhd] at h
        dsimp only at h
        split_ifs at h with hnxt2
        cases Option.some.inj h
        have hnxt_mem : nxt ∈ (graphNbrs T curr).filter fun w => decide (w ≠ prev) :=
          List.mem_of_head? hhd
        have hnxt_nbr : nxt ∈ graphNbrs T curr := (List.mem_filter.mp hnxt_mem).1
        obtain ⟨hnxt_v, hcn⟩ := mem_graphNbrs_iff.mp hnxt_nbr
        have hnxt_deg : ∀ hv : nxt ∈ T.vertices, T.induced.degree ⟨nxt, hv⟩ = 2 := fun hv => by
          rw [← graphNbrs_length_eq_degree T ⟨nxt, hv⟩]; exact hnxt2
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hnxt_v
          · exact hmem v hv'
        · intro v hv hvT
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hnxt_deg hvT
          · exact hdeg v hv' hvT
        · intro i hi
          cases i with
          | zero => exact hcn.symm
          | succ j => exact hadj j (by simpa using hi)

theorem findDeg2Path_sound {k : ℕ} {T : Graph} {path : List ℕ}
    (h : findDeg2Path (k, T) = some path) :
    IsDeg2Path T path (twoPathLen (torusSide k)) := by
  unfold findDeg2Path at h
  have hmem_fm : path ∈ ((T.edgeList ++ T.edgeList.map Prod.swap).filterMap
      fun e => traceDeg2From T (twoPathLen (torusSide k)) e) := List.mem_of_head? h
  rw [List.mem_filterMap] at hmem_fm
  rcases hmem_fm with ⟨e, he, htr⟩
  have he_adj : e.1 ∈ T.vertices ∧ e.2 ∈ T.vertices ∧ T.toSimpleGraph.Adj e.1 e.2 := by
    rw [List.mem_append, List.mem_map] at he
    rcases he with he | ⟨e', he', rfl⟩
    · have hm := T.of_mem_edgeList he
      exact ⟨hm.2.2.1, hm.2.2.2, hm.2.1, Or.inl hm.1⟩
    · have hm := T.of_mem_edgeList he'
      exact ⟨hm.2.2.2, hm.2.2.1, hm.2.1.symm, Or.inr hm.1⟩
  unfold traceDeg2From at htr
  dsimp only at htr
  set L := twoPathLen (torusSide k)
  set init : Option (List ℕ) :=
    if (graphNbrs T e.1).length = 2 ∧ (graphNbrs T e.2).length = 2 then some [e.2, e.1] else none
  cases hfold : (List.replicate (L + 1) T).foldl (fun acc G => stepDeg2Rev G acc) init with
  | none => rw [hfold] at htr; cases htr
  | some rev =>
    rw [hfold] at htr
    dsimp only at htr
    split_ifs at htr with hnd
    cases Option.some.inj htr
    have hinit_some : (graphNbrs T e.1).length = 2 ∧ (graphNbrs T e.2).length = 2 := by
      by_contra hnot
      have hinit_none : init = none := by simp [init, hnot]
      have hnone : ∀ (l : List Graph), l.foldl (fun acc G => stepDeg2Rev G acc) none = none := by
        intro l; induction l with | nil => rfl | cons _ xs ih => exact ih
      rw [hinit_none, hnone] at hfold; cases hfold
    have hinit_eq : init = some [e.2, e.1] := by simp [init, hinit_some]
    rw [hinit_eq] at hfold
    have hind : ∀ n (rev : List ℕ),
        (List.replicate n T).foldl (fun acc G => stepDeg2Rev G acc) (some [e.2, e.1]) = some rev →
        rev.length = n + 2 ∧
        (∀ v ∈ rev, v ∈ T.vertices) ∧
        (∀ v ∈ rev, ∀ hv : v ∈ T.vertices, T.induced.degree ⟨v, hv⟩ = 2) ∧
        (∀ i (hi : i + 1 < rev.length), T.toSimpleGraph.Adj rev[i] rev[i + 1]) := by
      intro n
      induction n with
      | zero =>
        intro rev hr
        simp only [List.replicate_zero, List.foldl_nil, Option.some.injEq] at hr
        subst hr
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> [exact he_adj.2.1; exact he_adj.1]
        · intro v hv hvT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · rw [← graphNbrs_length_eq_degree T ⟨e.2, hvT⟩]; exact hinit_some.2
          · rw [← graphNbrs_length_eq_degree T ⟨e.1, hvT⟩]; exact hinit_some.1
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact he_adj.2.2.symm
      | succ n ih =>
        intro rev hr
        rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil] at hr
        cases hprev : (List.replicate n T).foldl (fun acc G => stepDeg2Rev G acc)
            (some [e.2, e.1]) with
        | none => rw [hprev] at hr; simp [stepDeg2Rev] at hr
        | some r0 =>
          rw [hprev] at hr
          obtain ⟨hlen0, hmem0, hdeg0, hadj0⟩ := ih r0 hprev
          obtain ⟨hlen1, hmem1, hdeg1, hadj1⟩ := stepDeg2Rev_spec hr hmem0 hdeg0 hadj0
          exact ⟨by omega, hmem1, hdeg1, hadj1⟩
    obtain ⟨hlen, hmem, hdeg, hadj⟩ := hind (L + 1) path hfold
    exact ⟨by omega, (listNodupBool_eq_true_iff _).mp hnd, hmem, hadj, hdeg⟩

theorem findDeg2Path_complete {k : ℕ} {T : Graph} {path : List ℕ}
    (h : IsDeg2Path T path (twoPathLen (torusSide k))) :
    (findDeg2Path (k, T)).isSome = true := by
  set L := twoPathLen (torusSide k)
  rcases h with ⟨hlen, hnd, hmem, hadj, hdeg⟩
  have h0_mem : path[0]'(by omega) ∈ T.vertices := hmem _ (List.getElem_mem _)
  have h1_mem : path[1]'(by omega) ∈ T.vertices := hmem _ (List.getElem_mem _)
  have h01 : T.induced.Adj ⟨path[0]'(by omega), h0_mem⟩ ⟨path[1]'(by omega), h1_mem⟩ :=
    hadj 0 (by omega)
  have he_mem : (path[0]'(by omega), path[1]'(by omega)) ∈
      T.edgeList ++ T.edgeList.map Prod.swap := by
    rw [List.mem_append, List.mem_map]
    rcases T.exists_mem_edgeList h01 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨_, h2, rfl⟩
  have hstep_eq : ∀ n (hn : n ≤ L + 1),
      (List.replicate n T).foldl (fun acc G => stepDeg2Rev G acc)
        (some [path[1]'(by omega), path[0]'(by omega)]) =
      some ((path.take (n + 2)).reverse) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.replicate_zero, List.foldl_nil, Option.some.injEq]
      have htake : path.take 2 = [path[0]'(by omega), path[1]'(by omega)] := by
        cases path with
        | nil => simp at hlen
        | cons a l1 =>
          cases l1 with
          | nil => simp at hlen
          | cons b l2 => rfl
      rw [htake]; rfl
    | succ n ih =>
      intro hn
      rw [List.replicate_succ', List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      have htake_succ : path.take (n + 3) = path.take (n + 2) ++ [path[n + 2]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      have htake_prev : path.take (n + 2) =
          path.take n ++ [path[n]'(by omega), path[n + 1]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega),
          List.take_succ_eq_append_getElem (by omega), List.append_assoc]
        rfl
      rw [htake_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [htake_prev, List.reverse_append]
      change stepDeg2Rev T (some (path[n + 1]'(by omega) :: path[n]'(by omega) ::
        (path.take n).reverse)) = some (path[n + 2]'(by omega) :: path[n + 1]'(by omega) ::
        path[n]'(by omega) :: (path.take n).reverse)
      dsimp only [stepDeg2Rev]
      have hcurr_v : path[n + 1]'(by omega) ∈ T.vertices := hmem _ (List.getElem_mem _)
      have hprev_v : path[n]'(by omega) ∈ T.vertices := hmem _ (List.getElem_mem _)
      have hnxt_v : path[n + 2]'(by omega) ∈ T.vertices := hmem _ (List.getElem_mem _)
      have hns2 : (graphNbrs T (path[n + 1]'(by omega))).length = 2 := by
        rw [graphNbrs_length_eq_degree T ⟨_, hcurr_v⟩]
        exact hdeg _ (List.getElem_mem _) hcurr_v
      have hnxt2 : (graphNbrs T (path[n + 2]'(by omega))).length = 2 := by
        rw [graphNbrs_length_eq_degree T ⟨_, hnxt_v⟩]
        exact hdeg _ (List.getElem_mem _) hnxt_v
      have hp_in : path[n]'(by omega) ∈ graphNbrs T (path[n + 1]'(by omega)) :=
        mem_graphNbrs_iff.mpr ⟨hprev_v, (hadj n (by omega)).symm⟩
      have hnxt_in : path[n + 2]'(by omega) ∈ graphNbrs T (path[n + 1]'(by omega)) :=
        mem_graphNbrs_iff.mpr ⟨hnxt_v, hadj (n + 1) (by omega)⟩
      have hne_pn : path[n + 2]'(by omega) ≠ path[n]'(by omega) := fun heq => by
        have := hnd.getElem_inj_iff.mp heq; omega
      have hfilt : (graphNbrs T (path[n + 1]'(by omega))).filter
          (fun w => decide (w ≠ path[n]'(by omega))) = [path[n + 2]'(by omega)] := by
        have hnd_ns : (graphNbrs T (path[n + 1]'(by omega))).Nodup := nodup_graphNbrs T _
        generalize graphNbrs T (path[n + 1]'(by omega)) = ns at hns2 hnd_ns hp_in hnxt_in ⊢
        cases ns with
        | nil => simp at hns2
        | cons a l1 =>
          cases l1 with
          | nil => simp at hns2
          | cons b l2 =>
            cases l2 with
            | cons _ _ => simp at hns2
            | nil =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_in hnxt_in
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_ns
              rcases hp_in with rfl | rfl <;> rcases hnxt_in with h1 | h2
              · exact (hne_pn h1).elim
              · subst h2; simp [hne_pn]
              · subst h1; simp [hne_pn]
              · exact (hne_pn h2).elim
      simp only [hns2, ↓reduceIte, hfilt, List.head?_cons, hnxt2]
  have htr : traceDeg2From T L (path[0]'(by omega), path[1]'(by omega)) = some path.reverse := by
    unfold traceDeg2From
    dsimp only
    have hd0 : (graphNbrs T (path[0]'(by omega))).length = 2 := by
      rw [graphNbrs_length_eq_degree T ⟨_, h0_mem⟩]; exact hdeg _ (List.getElem_mem _) h0_mem
    have hd1 : (graphNbrs T (path[1]'(by omega))).length = 2 := by
      rw [graphNbrs_length_eq_degree T ⟨_, h1_mem⟩]; exact hdeg _ (List.getElem_mem _) h1_mem
    simp only [hd0, hd1, and_self, ↓reduceIte]
    rw [hstep_eq (L + 1) le_rfl]
    have htake : path.take (L + 1 + 2) = path := List.take_of_length_le (by omega)
    rw [htake]
    dsimp only
    simp [(listNodupBool_eq_true_iff path.reverse).mpr (List.nodup_reverse.mpr hnd)]
  unfold findDeg2Path
  dsimp only
  have hmem_fm : path.reverse ∈ ((T.edgeList ++ T.edgeList.map Prod.swap).filterMap
      fun e => traceDeg2From T L e) :=
    List.mem_filterMap.mpr ⟨_, he_mem, htr⟩
  cases hlist : ((T.edgeList ++ T.edgeList.map Prod.swap).filterMap
      fun e => traceDeg2From T L e) with
  | nil => rw [hlist] at hmem_fm; cases hmem_fm
  | cons _ _ => rfl

/-! ### 3. Polytime Computability of `findDeg2Path` -/

theorem computableInPolyTime_stepDeg2Rev :
    ComputableInPolyTime (fun p : Graph × Option (List ℕ) => stepDeg2Rev p.1 p.2)
      (encPair encGraph (encOption (encList encNat))) (encOption (encList encNat)) := by
  let encP := encPair encGraph (encOption (encList encNat))
  have hT := ComputableInPolyTime.fst encGraph (encOption (encList encNat))
  have hacc := ComputableInPolyTime.snd encGraph (encOption (encList encNat))
  refine ComputableInPolyTime.of_enc_eq
    (hacc.optionElimWithInput (ComputableInPolyTime.const none) ?_)
    fun p => by cases p.2 <;> rfl
  let enc1 := encPair encP (encList encNat)
  have hT1 := hT.comp (ComputableInPolyTime.fst encP (encList encNat))
  have hl1 := ComputableInPolyTime.snd encP (encList encNat)
  have hlen1 := (ComputableInPolyTime.length (enc := encNat)).comp hl1
  have hge2 : ComputableInPolyTime (fun a : (Graph × Option (List ℕ)) × List ℕ =>
      decide (2 ≤ a.2.length)) enc1 encBool :=
    ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp hlen1) (ComputableInPolyTime.const 2)))
      fun a => by congr 1; by_cases h : 2 ≤ a.2.length <;> simp [h] <;> omega
  have hcurr := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hl1.prod (ComputableInPolyTime.const 0))
  have hprev := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hl1.prod (ComputableInPolyTime.const 1))
  have hns := computableInPolyTime_graphNbrs.comp (hT1.prod hcurr)
  have hns2 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length (enc := encNat)).comp hns) (ComputableInPolyTime.const 2)
  have hfilt : ComputableInPolyTime (fun a : (Graph × Option (List ℕ)) × List ℕ =>
      (graphNbrs a.1.1 (a.2.getD 0 0)).filter fun w => decide (w ≠ a.2.getD 1 0))
      enc1 (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hns ?_
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd enc1 encNat)
          (hprev.comp (ComputableInPolyTime.fst enc1 encNat))))
      fun _ => by congr 1
  have hhd := (ComputableInPolyTime.head? (enc := encNat)).comp hfilt
  have hbody : ComputableInPolyTime
      (fun a : (Graph × Option (List ℕ)) × List ℕ =>
        match ((graphNbrs a.1.1 (a.2.getD 0 0)).filter
            fun w => decide (w ≠ a.2.getD 1 0)).head? with
        | none => none
        | some nxt =>
            if (graphNbrs a.1.1 nxt).length = 2 then some (nxt :: a.2) else none)
      enc1 (encOption (encList encNat)) := by
    refine ComputableInPolyTime.of_enc_eq
      (hhd.optionElimWithInput (ComputableInPolyTime.const none) ?_)
      fun a => by
        dsimp only [Function.comp_apply]
        cases ((graphNbrs a.1.1 (a.2.getD 0 0)).filter
            fun w => decide (w ≠ a.2.getD 1 0)).head? <;> rfl
    have ha2 := ComputableInPolyTime.fst enc1 encNat
    have hnxt := ComputableInPolyTime.snd enc1 encNat
    have hT2 := hT1.comp ha2
    have hl2 := hl1.comp ha2
    have hnxt2 := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_graphNbrs.comp (hT2.prod hnxt)))
      (ComputableInPolyTime.const 2)
    have hsome := (ComputableInPolyTime.optionSome (encList encNat)).comp
      (ComputableInPolyTime.cons' hnxt hl2)
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.ite hnxt2 hsome (ComputableInPolyTime.const none))
      fun _ => by simp
  refine ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.ite hge2
      (ComputableInPolyTime.ite hns2 hbody (ComputableInPolyTime.const none))
      (ComputableInPolyTime.const none))
    fun a => by
      dsimp only [Function.comp_apply]
      rcases a with ⟨⟨T, acc⟩, l⟩
      cases l with
      | nil => simp
      | cons c r =>
        cases r with
        | nil => simp
        | cons pr tl =>
          simp only [List.length_cons, show 2 ≤ tl.length + 1 + 1 by omega,
            decide_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
          by_cases h2 : (graphNbrs T c).length = 2 <;> simp [h2]

private theorem computableInPolyTime_listMem {α β : Type} [DecidableEq β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {l : α → List β}
    (hf : ComputableInPolyTime f encA encB)
    (hl : ComputableInPolyTime l encA (encList encB)) :
    ComputableInPolyTime (fun a => decide (f a ∈ l a)) encA encBool := by
  have hidx := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.idxOfWithInput hl hf)
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encB)).comp hl)
  refine ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.binary_lt' hidx hlen) fun a =>
    congrArg encBool ?_
  dsimp only [Function.comp_apply]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff.symm

private theorem computableInPolyTime_splitTorusArcs :
    ComputableInPolyTime splitTorusArcs encUnary (encList (encPair encNat encNat)) := by
  have hcert := computableInPolyTime_splitTorusCert.comp
    ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.id' (encIn := encUnary)))
  exact ComputableInPolyTime.of_enc_eq
    (encGraph_edges_polyTime (encGridMinorCert_pattern_polyTime hcert)) fun _ => rfl

theorem computableInPolyTime_listNodupBool :
    ComputableInPolyTime listNodupBool (encList encNat) encBool := by
  unfold listNodupBool
  have hlen : ComputableInPolyTime (List.length : List ℕ → ℕ) (encList encNat) encUnary :=
    ComputableInPolyTime.length (enc := encNat)
  have hrg := ComputableInPolyTime.range.comp hlen
  have hall : ComputableInPolyTime (fun bs : List Bool => bs.all id) (encList encBool) encBool := by
    refine ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_listMem (ComputableInPolyTime.const false)
          ComputableInPolyTime.id'))
      fun bs => congrArg encBool ?_
    change bs.all id = !(decide (false ∈ bs))
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  have hinner : ComputableInPolyTime
      (fun a : List ℕ × ℕ =>
        (List.range a.1.length).all fun j =>
          decide (a.2 = j ∨ a.1.getD a.2 0 ≠ a.1.getD j 0))
      (encPair (encList encNat) encUnary) encBool := by
    let encA := encPair (encList encNat) encUnary
    have hl := ComputableInPolyTime.fst (encList encNat) encUnary
    have hi := ComputableInPolyTime.snd (encList encNat) encUnary
    have hmap : ComputableInPolyTime
        (fun a : List ℕ × ℕ =>
          (List.range a.1.length).map fun j =>
            decide (a.2 = j ∨ a.1.getD a.2 0 ≠ a.1.getD j 0))
        encA (encList encBool) := by
      refine ComputableInPolyTime.mapWithInput (hrg.comp hl) ?_
      have haB := ComputableInPolyTime.fst encA encUnary
      have hj := ComputableInPolyTime.snd encA encUnary
      have hlB := hl.comp haB
      have hiB := hi.comp haB
      have heq_ij := ComputableInPolyTime.decide_eq' hiB hj
      have hgi := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hlB.prod hiB)
      have hgj := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hlB.prod hj)
      have hne_g := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hgi hgj)
      exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.bool_or' heq_ij hne_g) fun _ =>
        congrArg encBool (by simp)
    exact ComputableInPolyTime.of_enc_eq (hall.comp hmap) fun _ => congrArg encBool (by
      simp [List.all_map])
  have hmap2 : ComputableInPolyTime
      (fun l : List ℕ =>
        (List.range l.length).map fun i =>
          (List.range l.length).all fun j => decide (i = j ∨ l.getD i 0 ≠ l.getD j 0))
      (encList encNat) (encList encBool) :=
    ComputableInPolyTime.mapWithInput hrg hinner
  exact ComputableInPolyTime.of_enc_eq (hall.comp hmap2) fun _ => congrArg encBool (by
    simp [List.all_map])

private theorem encNat_length_le_encGraph {T : Graph} {v : ℕ} (hv : v ∈ T.vertices) :
    (encNat v).length ≤ (encGraph T).length := by
  have h1 : (encNat v).length ≤ (encList encNat T.vertices).length := by
    have hmem : ∀ (l : List ℕ), v ∈ l → (encNat v).length ≤ (encList encNat l).length := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons a as ih =>
        intro h
        change (encNat v).length ≤ (frame (encNat a) ++ encList encNat as).length
        rw [List.length_append]
        rcases List.mem_cons.mp h with rfl | h'
        · have hf : (frame (encNat v)).length = 2 * (encNat v).length + 1 := by simp [frame]; omega
          omega
        · have := ih h'; omega
    exact hmem T.vertices hv
  have h2 : (encList encNat T.vertices).length ≤ (encGraph T).length := by
    change (encList encNat T.vertices).length ≤
      (frame (encList encNat T.vertices) ++ encList (encPair encNat encNat) T.edges).length
    rw [List.length_append]
    have hf : (frame (encList encNat T.vertices)).length =
        2 * (encList encNat T.vertices).length + 1 := by simp [frame]; omega
    omega
  omega

private theorem encList_nat_length_le (l : List ℕ) (B : ℕ)
    (h : ∀ v ∈ l, (encNat v).length ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => rw [encList_nil]; simp
  | cons a as ih =>
    change (frame (encNat a) ++ encList encNat as).length ≤ (as.length + 1) * (2 * B + 1)
    rw [List.length_append]
    have hf : (frame (encNat a)).length = 2 * (encNat a).length + 1 := by simp [frame]; omega
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    nlinarith
theorem computableInPolyTime_traceDeg2From :
    ComputableInPolyTime (fun p : (Graph × ℕ) × (ℕ × ℕ) => traceDeg2From p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encPair encNat encNat))
      (encOption (encList encNat)) := by
  let encTL := encPair encGraph encUnary
  let encE := encPair encNat encNat
  let encP := encPair encTL encE
  have hTL := ComputableInPolyTime.fst encTL encE
  have hT := (ComputableInPolyTime.fst encGraph encUnary).comp hTL
  have hL := (ComputableInPolyTime.snd encGraph encUnary).comp hTL
  have he := ComputableInPolyTime.snd encTL encE
  have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
  have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
  have hd1 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length (enc := encNat)).comp
      (computableInPolyTime_graphNbrs.comp (hT.prod he1)))
    (ComputableInPolyTime.const 2)
  have hd2 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length (enc := encNat)).comp
      (computableInPolyTime_graphNbrs.comp (hT.prod he2)))
    (ComputableInPolyTime.const 2)
  have hinit : ComputableInPolyTime
      (fun p : (Graph × ℕ) × (ℕ × ℕ) =>
        if (graphNbrs p.1.1 p.2.1).length = 2 ∧ (graphNbrs p.1.1 p.2.2).length = 2 then
          some [p.2.2, p.2.1]
        else none)
      encP (encOption (encList encNat)) :=
    ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and' hd1 hd2)
        ((ComputableInPolyTime.optionSome (encList encNat)).comp
          (ComputableInPolyTime.cons' he2
            (ComputableInPolyTime.cons' he1 (ComputableInPolyTime.const []))))
        (ComputableInPolyTime.const none))
      fun _ => by simp [Bool.and_eq_true]
  have hrep : ComputableInPolyTime
      (fun p : (Graph × ℕ) × (ℕ × ℕ) => List.replicate (p.1.2 + 1) p.1.1)
      encP (encList encGraph) := by
    have hrg := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1))
    have hbody : ComputableInPolyTime (fun q : ((Graph × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1)
        (encPair encP encUnary) encGraph :=
      ComputableInPolyTime.of_enc_eq (hT.comp (ComputableInPolyTime.fst encP encUnary)) fun _ => rfl
    refine ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.mapWithInput (f := fun p _ => p.1.1) hrg hbody)
      fun p => congrArg (encList encGraph) ?_
    dsimp only [Function.comp_apply]
    rw [List.map_const', List.length_range]
  have hstep_fold : ComputableInPolyTime
      (fun a : Option (List ℕ) × Graph => stepDeg2Rev a.2 a.1)
      (encPair (encOption (encList encNat)) encGraph) (encOption (encList encNat)) :=
    computableInPolyTime_stepDeg2Rev.comp
      ((ComputableInPolyTime.snd (encOption (encList encNat)) encGraph).prod
        (ComputableInPolyTime.fst (encOption (encList encNat)) encGraph))
  have hfold : ComputableInPolyTime
      (fun p : (Graph × ℕ) × (ℕ × ℕ) =>
        (List.replicate (p.1.2 + 1) p.1.1).foldl (fun acc G => stepDeg2Rev G acc)
          (if (graphNbrs p.1.1 p.2.1).length = 2 ∧ (graphNbrs p.1.1 p.2.2).length = 2 then
            some [p.2.2, p.2.1]
          else none))
      encP (encOption (encList encNat)) := by
    let B (p : (Graph × ℕ) × (ℕ × ℕ)) : ℕ :=
      (p.1.2 + 3) * (2 * (encP p).length + 1) + 2
    have hB : PolyBounded (fun p => (encP p).length) B := by
      refine PolyBounded.of_forall_le 8 2 fun p => ?_
      have hL_le : p.1.2 ≤ (encP p).length := by
        have h1 : p.1.2 = (encUnary p.1.2).length := by simp [encUnary_apply]
        have h2 : (encUnary p.1.2).length ≤ (encTL p.1).length := by
          change _ ≤ (frame (encGraph p.1.1) ++ encUnary p.1.2).length
          rw [List.length_append]; omega
        have h3 : (encTL p.1).length ≤ (encP p).length := by
          change _ ≤ (frame (encTL p.1) ++ encE p.2).length
          rw [List.length_append]
          have hf : (frame (encTL p.1)).length = 2 * (encTL p.1).length + 1 := by
            simp [frame]; omega
          omega
        omega
      dsimp only [B]
      nlinarith
    refine ComputableInPolyTime.foldl' hrep hinit hstep_fold hB fun p i _ => ?_
    set init0 : Option (List ℕ) :=
      if (graphNbrs p.1.1 p.2.1).length = 2 ∧ (graphNbrs p.1.1 p.2.2).length = 2 then
        some [p.2.2, p.2.1]
      else none
    have hbound_acc : ∀ (l : List Graph), (∀ G ∈ l, G = p.1.1) → l.length ≤ p.1.2 + 1 →
        ∀ rev, l.foldl (fun acc G => stepDeg2Rev G acc) init0 = some rev →
        rev.length ≤ p.1.2 + 3 ∧ ∀ v ∈ rev, (encNat v).length ≤ (encP p).length := by
      intro l hleq hl
      have he_len : (encNat p.2.1).length ≤ (encP p).length ∧
          (encNat p.2.2).length ≤ (encP p).length := by
        have hE : (encE p.2).length ≤ (encP p).length := by
          change _ ≤ (frame (encTL p.1) ++ encE p.2).length
          rw [List.length_append]; omega
        have h1 : (encNat p.2.1).length ≤ (encE p.2).length := by
          change _ ≤ (frame (encNat p.2.1) ++ encNat p.2.2).length
          rw [List.length_append]
          have hf : (frame (encNat p.2.1)).length = 2 * (encNat p.2.1).length + 1 := by
            simp [frame]; omega
          omega
        have h2 : (encNat p.2.2).length ≤ (encE p.2).length := by
          change _ ≤ (frame (encNat p.2.1) ++ encNat p.2.2).length
          rw [List.length_append]; omega
        omega
      have hT_len : (encGraph p.1.1).length ≤ (encP p).length := by
        have h1 : (encGraph p.1.1).length ≤ (encTL p.1).length := by
          change _ ≤ (frame (encGraph p.1.1) ++ encUnary p.1.2).length
          rw [List.length_append]
          have hf : (frame (encGraph p.1.1)).length = 2 * (encGraph p.1.1).length + 1 := by
            simp [frame]; omega
          omega
        have h2 : (encTL p.1).length ≤ (encP p).length := by
          change _ ≤ (frame (encTL p.1) ++ encE p.2).length
          rw [List.length_append]
          have hf : (frame (encTL p.1)).length = 2 * (encTL p.1).length + 1 := by
            simp [frame]; omega
          omega
        omega
      have hgen : ∀ (xs : List Graph) (acc : Option (List ℕ)) (rev : List ℕ),
          (∀ G ∈ xs, G = p.1.1) →
          (∀ r0, acc = some r0 → r0.length + xs.length ≤ p.1.2 + 3 ∧
            ∀ v ∈ r0, (encNat v).length ≤ (encP p).length) →
          xs.foldl (fun a G => stepDeg2Rev G a) acc = some rev →
          rev.length ≤ p.1.2 + 3 ∧ ∀ v ∈ rev, (encNat v).length ≤ (encP p).length := by
        intro xs
        induction xs with
        | nil =>
          intro acc rev _ hacc hres
          simp only [List.foldl_nil] at hres
          have := hacc rev hres; simp only [List.length_nil, add_zero] at this; exact this
        | cons G ys ih =>
          intro acc rev hGeq hacc hres
          have hG : G = p.1.1 := hGeq G (List.mem_cons_self ..)
          simp only [List.foldl_cons, hG] at hres
          refine ih (stepDeg2Rev p.1.1 acc) rev
            (fun G' hG' => hGeq G' (List.mem_cons_of_mem G hG')) (fun r1 hr1 => ?_) hres
          cases acc with
          | none => simp [stepDeg2Rev] at hr1
          | some r0 =>
            have h0 := hacc r0 rfl
            cases r0 with
            | nil => simp [stepDeg2Rev] at hr1
            | cons c r0' =>
              cases r0' with
              | nil => simp [stepDeg2Rev] at hr1
              | cons pr tl =>
                dsimp only [stepDeg2Rev] at hr1
                split_ifs at hr1 with h2
                cases hhd : ((graphNbrs p.1.1 c).filter fun w => decide (w ≠ pr)).head? with
                | none => rw [hhd] at hr1; cases hr1
                | some nxt =>
                  rw [hhd] at hr1; dsimp only at hr1
                  split_ifs at hr1 with hn2
                  cases Option.some.inj hr1
                  have hnxt_in : nxt ∈ graphNbrs p.1.1 c :=
                    (List.mem_filter.mp (List.mem_of_head? hhd)).1
                  have hnxt_v : nxt ∈ p.1.1.vertices := (mem_graphNbrs_iff.mp hnxt_in).1
                  refine ⟨by simp at h0 ⊢; omega, fun v hv => ?_⟩
                  rcases List.mem_cons.mp hv with rfl | hv'
                  · exact (encNat_length_le_encGraph hnxt_v).trans hT_len
                  · exact h0.2 v hv'
      intro rev
      refine hgen l init0 rev hleq (fun r0 hr0 => ?_)
      dsimp only [init0] at hr0
      split_ifs at hr0 with h2
      cases Option.some.inj hr0
      refine ⟨by simp; omega, fun v hv => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> [exact he_len.2; exact he_len.1]
    cases hres : ((List.replicate (p.1.2 + 1) p.1.1).take i).foldl
        (fun acc G => stepDeg2Rev G acc) init0 with
    | none =>
      change (encOption (encList encNat) none).length ≤ B p
      simp [encOption, B]
    | some rev =>
      have htk_len : ((List.replicate (p.1.2 + 1) p.1.1).take i).length ≤ p.1.2 + 1 := by simp
      have htk_eq : ∀ G ∈ (List.replicate (p.1.2 + 1) p.1.1).take i, G = p.1.1 := fun G hG =>
        List.eq_of_mem_replicate (List.mem_of_mem_take hG)
      obtain ⟨hrlen, hrbound⟩ := hbound_acc _ htk_eq htk_len rev hres
      change (encOption (encList encNat) (some rev)).length ≤ B p
      have hopt : (encOption (encList encNat) (some rev)).length =
          (encList encNat rev).length + 1 := by simp [encOption]
      have hll := encList_nat_length_le rev (encP p).length hrbound
      dsimp only [B]
      have : rev.length * (2 * (encP p).length + 1) ≤ (p.1.2 + 3) * (2 * (encP p).length + 1) :=
        Nat.mul_le_mul_right _ hrlen
      omega
  refine ComputableInPolyTime.of_enc_eq
    (hfold.optionElimWithInput (ComputableInPolyTime.const none) ?_)
    fun p => by
      unfold traceDeg2From
      dsimp only [Function.comp_apply]
      cases (List.replicate (p.1.2 + 1) p.1.1).foldl (fun acc G => stepDeg2Rev G acc)
          (if (graphNbrs p.1.1 p.2.1).length = 2 ∧ (graphNbrs p.1.1 p.2.2).length = 2 then
            some [p.2.2, p.2.1]
          else none) <;> rfl
  have hrev := ComputableInPolyTime.snd encP (encList encNat)
  have hnd := computableInPolyTime_listNodupBool.comp hrev
  exact ComputableInPolyTime.ite hnd ((ComputableInPolyTime.optionSome (encList encNat)).comp hrev)
    (ComputableInPolyTime.const none)

theorem computableInPolyTime_twoPathSubdivLen :
    ComputableInPolyTime twoPathSubdivLen encUnary encUnary := by
  unfold twoPathSubdivLen
  have hm := ComputableInPolyTime.id' (encIn := encUnary)
  have hm2 := ComputableInPolyTime.unary_mul' hm hm
  have h2m2 := ComputableInPolyTime.unary_add' hm2 hm2
  refine ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.unary_add' h2m2 (ComputableInPolyTime.const 2)) fun m => ?_
  congr 1; omega

theorem computableInPolyTime_twoPathLen :
    ComputableInPolyTime twoPathLen encUnary encUnary := by
  unfold twoPathLen
  have hm := ComputableInPolyTime.id' (encIn := encUnary)
  have hm2 := ComputableInPolyTime.unary_mul' hm hm
  have h2m2 := ComputableInPolyTime.unary_add' hm2 hm2
  have h2m2_1 := ComputableInPolyTime.unary_add' h2m2 (ComputableInPolyTime.const 1)
  have hprod := ComputableInPolyTime.unary_mul' h2m2_1 computableInPolyTime_twoPathSubdivLen
  refine ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_add' hprod h2m2) fun m => ?_
  congr 1; ring

private theorem filterMap_head_eq_filter_isSome_head_join {α β : Type*} (f : α → Option β)
    (l : List α) : (l.filterMap f).head? = ((l.map f).filter Option.isSome).head?.join := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases h : f a with
    | none => simp [h, ih]
    | some b => simp [h]

theorem isComputable_findDeg2Path :
    IsComputable findDeg2Path (encPair encUnary encGraph) (encOption (encList encNat)) := by
  have hpoly : ComputableInPolyTime findDeg2Path
      (encPair encUnary encGraph) (encOption (encList encNat)) := by
    let encP := encPair encUnary encGraph
    have hk := ComputableInPolyTime.fst encUnary encGraph
    have hT := ComputableInPolyTime.snd encUnary encGraph
    have hL : ComputableInPolyTime (fun p : ℕ × Graph => twoPathLen (torusSide p.1))
        encP encUnary :=
      ComputableInPolyTime.of_enc_eq
        (computableInPolyTime_twoPathLen.comp (computableInPolyTime_torusSide.comp hk))
        fun _ => rfl
    have hes := Graph.computableInPolyTime_edgeList.comp hT
    have hswap : ComputableInPolyTime (Prod.swap : ℕ × ℕ → ℕ × ℕ)
        (encPair encNat encNat) (encPair encNat encNat) :=
      (ComputableInPolyTime.snd encNat encNat).prod (ComputableInPolyTime.fst encNat encNat)
    have hdir := ComputableInPolyTime.listAppend' hes ((ComputableInPolyTime.map hswap).comp hes)
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × Graph) × (ℕ × ℕ) => traceDeg2From q.1.2 (twoPathLen (torusSide q.1.1)) q.2)
        (encPair encP (encPair encNat encNat)) (encOption (encList encNat)) :=
      ComputableInPolyTime.of_enc_eq
        (computableInPolyTime_traceDeg2From.comp
          (((hT.comp (ComputableInPolyTime.fst encP (encPair encNat encNat))).prod
            (hL.comp (ComputableInPolyTime.fst encP (encPair encNat encNat)))).prod
            (ComputableInPolyTime.snd encP (encPair encNat encNat))))
        fun _ => rfl
    have hopts : ComputableInPolyTime
        (fun p : ℕ × Graph =>
          (p.2.edgeList ++ p.2.edgeList.map Prod.swap).map fun e =>
            traceDeg2From p.2 (twoPathLen (torusSide p.1)) e)
        encP (encList (encOption (encList encNat))) :=
      ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.mapWithInput hdir hbody) fun _ => rfl
    have hisSome : ComputableInPolyTime (Option.isSome : Option (List ℕ) → Bool)
        (encOption (encList encNat)) encBool :=
      ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.id' (encIn := encOption (encList encNat))).optionElimWithInput
          (body := fun _ _ => true)
          (ComputableInPolyTime.const false) (ComputableInPolyTime.const true))
        fun o => by cases o <;> rfl
    have hfilt := (ComputableInPolyTime.filter hisSome).comp hopts
    have hhd : ComputableInPolyTime
        (fun l : List (Option (List ℕ)) => l.head?.join)
        (encList (encOption (encList encNat))) (encOption (encList encNat)) :=
      ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.head? (enc := encOption (encList encNat))).optionElimWithInput
          (body := fun _ x => x)
          (ComputableInPolyTime.const none)
          (ComputableInPolyTime.snd (encList (encOption (encList encNat)))
            (encOption (encList encNat))))
        fun l => by cases l <;> rfl
    exact ComputableInPolyTime.of_enc_eq (hhd.comp hfilt) fun p =>
      congrArg (encOption (encList encNat))
        (filterMap_head_eq_filter_isSome_head_join
          (traceDeg2From p.2 (twoPathLen (torusSide p.1)))
          (p.2.edgeList ++ p.2.edgeList.map Prod.swap))
  exact hpoly.isComputable

end Finder

/-! ### 4. Family Type, Subdivided-Arc Host `twoPathHost`, and Polytime Proof -/

section HostConstruction

/-- Family witness for the unbounded `2`-path case: `((k, m), (T, path))` where `m = torusSide k`
and `path` is a degree-`2` path of length `twoPathLen m + 3` in `T`. -/
abbrev TwoPathFam := (ℕ × ℕ) × (Graph × List ℕ)

/-- Encoding of `TwoPathFam` with `k` and `m` in unary. -/
@[expose]
def encTwoPathFam : TwoPathFam ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encGraph (encList encNat))

/-- Partial decoder for `encTwoPathFam`. -/
def decTwoPathFam : PartialDecoder encTwoPathFam :=
  PartialDecoder.pair
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.unary)
      (PartialDecoder.ofDecoder Decoder.unary))
    (PartialDecoder.pair graphDecoder
      (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)))

/-- Interior vertices `[p_0, ..., p_L]` of `path = [q_0, p_0, ..., p_L, q_L]`. -/
@[expose]
def twoPathInterior (m : ℕ) (path : List ℕ) : List ℕ :=
  (path.drop 1).take (twoPathLen m + 1)

/-- Oriented edges of `x.host` whose endpoints map under `lookupCol` to a directed arc of
`splitTorusArcs m`. -/
@[expose]
def validArcInsts (m : ℕ) (x : CpHomInstance) : List (ℕ × ℕ) :=
  (x.host.edgeList ++ x.host.edgeList.map Prod.swap).filter fun e =>
    decide ((lookupCol x.host x.colList e.1, lookupCol x.host x.colList e.2) ∈ splitTorusArcs m)

/-- The `4`-tagged edge-coloured host graph `twoPathHost (w, x)` for the unbounded `2`-path case.
- Tag `0` (`4 * v`): fixed vertices `v ∈ V(T) \ interior`.
- Tag `1` (`4 * u + 1`): `u_in` for `u ∈ V(G)` with `c(u) < m^2` or `c(u) = m^2 + 1`.
- Tag `2` (`4 * u + 2`): `u_out` for `u ∈ V(G)` with `c(u) < m^2` or `c(u) = m^2`.
- Tag `3` (`4 * (idx * (M - 1) + t) + 3`): `M - 1` internal vertices on subdivided arc `idx`. -/
@[expose]
def twoPathHost (p : TwoPathFam × CpHomInstance) : Graph × EdgeColHost :=
  let m := p.1.1.2
  let T := p.1.2.1
  let path := p.1.2.2
  let x := p.2
  let M := twoPathSubdivLen m
  let L := twoPathLen m
  let interior := twoPathInterior m path
  let q0 := path.getD 0 0
  let qL := path.getD (L + 2) 0
  let vFixed := T.distinctVertices.filter fun v => decide (v ∉ interior)
  let eInt := T.edgeList.filter fun e => decide (e.1 ∉ interior ∧ e.2 ∉ interior)
  let nInt := eInt.length
  let arcs := splitTorusArcs m
  let insts := validArcInsts m x
  let verts0 := vFixed.map fun v => 4 * v
  let verts1 := (x.host.distinctVertices.filter fun u =>
    decide (lookupCol x.host x.colList u < m * m ∨
      lookupCol x.host x.colList u = m * m + 1)).map fun u => 4 * u + 1
  let verts2 := (x.host.distinctVertices.filter fun u =>
    decide (lookupCol x.host x.colList u < m * m ∨
      lookupCol x.host x.colList u = m * m)).map fun u => 4 * u + 2
  let verts3 := (List.range (insts.length * (M - 1))).map fun r => 4 * r + 3
  let bridges := (x.host.distinctVertices.filter fun u =>
    decide (lookupCol x.host x.colList u < m * m)).map fun u => (4 * u + 1, 4 * u + 2)
  let subdivAlways := (List.range insts.length).flatMap fun idx =>
    let e := insts.getD idx (0, 0)
    let midEdges := (List.range (M - 2)).map fun t =>
      (4 * (idx * (M - 1) + t) + 3, 4 * (idx * (M - 1) + (t + 1)) + 3)
    midEdges ++ [(4 * (idx * (M - 1) + (M - 2)) + 3, 4 * e.2 + 1)]
  let colInt := (List.range nInt).map fun j =>
    let e := eInt.getD j (0, 0)
    ((4 * e.1, 4 * e.2), j)
  let colStart := (x.host.distinctVertices.filter fun u =>
    decide (lookupCol x.host x.colList u = m * m)).map fun u => ((4 * q0, 4 * u + 2), nInt)
  let colEnd := (x.host.distinctVertices.filter fun u =>
    decide (lookupCol x.host x.colList u = m * m + 1)).map fun u =>
      ((4 * qL, 4 * u + 1), nInt + 1)
  let colArcs := (List.range insts.length).map fun idx =>
    let e := insts.getD idx (0, 0)
    let arcIdx := arcs.idxOf (lookupCol x.host x.colList e.1, lookupCol x.host x.colList e.2)
    ((4 * e.1 + 2, 4 * (idx * (M - 1)) + 3), nInt + 2 + arcIdx)
  (T,
    ⟨verts0 ++ verts1 ++ verts2 ++ verts3,
     bridges ++ subdivAlways,
     colInt ++ colStart ++ colEnd ++ colArcs,
     nInt + 2 + arcs.length⟩)

/-- Parameter-only upper bound on `(twoPathHost (w, x)).2.numColors`. -/
@[expose]
def twoPathBoundC (w : TwoPathFam) : ℕ :=
  w.2.1.edgeList.length + 2 + (splitTorusArcs w.1.2).length

theorem twoPathHost_numColors_le (w : TwoPathFam) (x : CpHomInstance) :
    (twoPathHost (w, x)).2.numColors ≤ twoPathBoundC w := by
  unfold twoPathHost twoPathBoundC
  dsimp only
  have hle : (w.2.1.edgeList.filter fun e =>
      decide (e.1 ∉ twoPathInterior w.1.2 w.2.2 ∧ e.2 ∉ twoPathInterior w.1.2 w.2.2)).length ≤
      w.2.1.edgeList.length := List.length_filter_le _ _
  omega

/-- Colour disjointness of `twoPathHost (w, x)` for any `m ≥ 4`. -/
theorem twoPathHost_isColorDisjoint {w : TwoPathFam} (hm : 4 ≤ w.1.2) (x : CpHomInstance) :
    (twoPathHost (w, x)).2.IsColorDisjoint := by
  set m := w.1.2
  set T := w.2.1
  set path := w.2.2
  set M := twoPathSubdivLen m
  set interior := twoPathInterior m path
  set eInt := T.edgeList.filter fun e => decide (e.1 ∉ interior ∧ e.2 ∉ interior)
  set nInt := eInt.length
  set arcs := splitTorusArcs m
  set insts := validArcInsts m x
  have hM : 34 ≤ M := by unfold M twoPathSubdivLen; nlinarith
  have hM1 : 1 ≤ M - 1 := by omega
  have hcol_mem : ∀ u v c, (twoPathHost (w, x)).2.HasEdgeColor u v c →
      (∃ j < nInt, c = j ∧
        ((u = 4 * (eInt.getD j (0, 0)).1 ∧ v = 4 * (eInt.getD j (0, 0)).2) ∨
         (v = 4 * (eInt.getD j (0, 0)).1 ∧ u = 4 * (eInt.getD j (0, 0)).2))) ∨
      (c = nInt ∧ ((u % 4 = 0 ∧ v % 4 = 2) ∨ (v % 4 = 0 ∧ u % 4 = 2))) ∨
      (c = nInt + 1 ∧ ((u % 4 = 0 ∧ v % 4 = 1) ∨ (v % 4 = 0 ∧ u % 4 = 1))) ∨
      (∃ idx < insts.length,
        c = nInt + 2 + arcs.idxOf (lookupCol x.host x.colList (insts.getD idx (0, 0)).1,
          lookupCol x.host x.colList (insts.getD idx (0, 0)).2) ∧
        ((u = 4 * (insts.getD idx (0, 0)).1 + 2 ∧ v = 4 * (idx * (M - 1)) + 3) ∨
         (v = 4 * (insts.getD idx (0, 0)).1 + 2 ∧ u = 4 * (idx * (M - 1)) + 3))) := by
    intro u v c hc
    simp only [EdgeColHost.HasEdgeColor_def] at hc; unfold twoPathHost at hc
    dsimp only at hc
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter,
      Prod.mk.injEq] at hc
    rcases hc with (((⟨j, hj, ⟨rfl, rfl⟩, rfl⟩ | ⟨a, _, ⟨rfl, rfl⟩, rfl⟩) |
        ⟨a, _, ⟨rfl, rfl⟩, rfl⟩) | ⟨idx, hidx, ⟨rfl, rfl⟩, rfl⟩) |
        (((⟨j, hj, ⟨rfl, rfl⟩, rfl⟩ | ⟨a, _, ⟨rfl, rfl⟩, rfl⟩) |
        ⟨a, _, ⟨rfl, rfl⟩, rfl⟩) | ⟨idx, hidx, ⟨rfl, rfl⟩, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨idx, hidx, rfl, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inl ⟨j, hj, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨idx, hidx, rfl, Or.inr ⟨rfl, rfl⟩⟩))
  refine ⟨?_, ?_, ?_⟩
  · intro ec hec
    have hc := hcol_mem ec.1.1 ec.1.2 ec.2 (Or.inl hec)
    change ec.2 < nInt + 2 + arcs.length
    rcases hc with ⟨j, hj, heqc, _⟩ | ⟨heqc, _⟩ | ⟨heqc, _⟩ | ⟨idx, hidx, heqc, _⟩
    · omega
    · omega
    · omega
    · have hmem_inst : insts.getD idx (0, 0) ∈ insts := by
        rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem _
      have harc : (lookupCol x.host x.colList (insts.getD idx (0, 0)).1,
          lookupCol x.host x.colList (insts.getD idx (0, 0)).2) ∈ arcs :=
        of_decide_eq_true (List.mem_filter.mp hmem_inst).2
      have hlt : arcs.idxOf _ < arcs.length := List.idxOf_lt_length_iff.mpr harc
      omega
  · intro u v c hc
    have htag : (u % 4 = 0 ∧ v % 4 = 0) ∨ (u % 4 = 0 ∧ v % 4 = 2) ∨ (v % 4 = 0 ∧ u % 4 = 2) ∨
        (u % 4 = 0 ∧ v % 4 = 1) ∨ (v % 4 = 0 ∧ u % 4 = 1) ∨
        (u % 4 = 2 ∧ v % 4 = 3) ∨ (v % 4 = 2 ∧ u % 4 = 3) := by
      rcases hcol_mem u v c hc with ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
    have halw : ∀ a b, (a, b) ∈ (twoPathHost (w, x)).2.alwaysEdges →
        (a % 4 = 1 ∧ b % 4 = 2) ∨ (a % 4 = 3 ∧ b % 4 = 3) ∨ (a % 4 = 3 ∧ b % 4 = 1) := by
      intro a b hab
      unfold twoPathHost at hab
      dsimp only at hab
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_singleton, Prod.mk.injEq] at hab
      rcases hab with ⟨_, _, rfl, rfl⟩ | ⟨_, _, ⟨_, _, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    exact ⟨fun h => by have := halw u v h; omega, fun h => by have := halw v u h; omega⟩
  · intro u v c₁ c₂ h1 h2
    rcases hcol_mem u v c₁ h1 with ⟨j₁, hj₁, rfl, he₁⟩ | ⟨rfl, ht₁⟩ | ⟨rfl, ht₁⟩ |
        ⟨i₁, hi₁, rfl, ha₁⟩ <;>
    rcases hcol_mem u v c₂ h2 with ⟨j₂, hj₂, rfl, he₂⟩ | ⟨rfl, ht₂⟩ | ⟨rfl, ht₂⟩ |
        ⟨i₂, hi₂, rfl, ha₂⟩
    · -- Both in `eInt`: `eInt` is a sublist of `T.edgeList` so no duplicate undirected edges.
      have hpw : eInt.Pairwise fun a b => b ≠ a ∧ b ≠ a.swap :=
        T.pairwise_edgeList.filter _
      have heq_e : eInt.getD c₁ (0, 0) = eInt.getD c₂ (0, 0) ∨
          eInt.getD c₁ (0, 0) = (eInt.getD c₂ (0, 0)).swap := by
        rcases he₁ with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases he₂ with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
        · exact Or.inl (Prod.ext (by omega) (by omega))
        · exact Or.inr (Prod.ext (by simp only [Prod.fst_swap]; omega)
            (by simp only [Prod.snd_swap]; omega))
        · exact Or.inr (Prod.ext (by simp only [Prod.fst_swap]; omega)
            (by simp only [Prod.snd_swap]; omega))
        · exact Or.inl (Prod.ext (by omega) (by omega))
      rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at heq_e
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hrel := List.pairwise_iff_getElem.mp hpw c₁ c₂ hj₁ hj₂ hlt
        rcases heq_e with h | h
        · exact hrel.1 h.symm
        · exact hrel.2 (by rw [h, Prod.swap_swap])
      · have hrel := List.pairwise_iff_getElem.mp hpw c₂ c₁ hj₂ hj₁ hgt
        rcases heq_e with h | h
        · exact hrel.1 h
        · exact hrel.2 h
    · rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rfl
    · omega
    · rcases ha₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · omega
    · rfl
    · rcases ha₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases ha₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rcases ha₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases ha₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hi_eq : i₁ = i₂ := by
        rcases ha₁ with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases ha₂ with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
        · have : i₁ * (M - 1) = i₂ * (M - 1) := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
        · omega
        · omega
        · have : i₁ * (M - 1) = i₂ * (M - 1) := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
      subst hi_eq; rfl

private theorem computableInPolyTime_cpLookupCol :
    ComputableInPolyTime (fun p : CpHomInstance × ℕ => lookupCol p.1.host p.1.colList p.2)
      (encPair encCpHomInstance encNat) encNat := by
  simp only [lookupCol_def]
  have hx := ComputableInPolyTime.fst encCpHomInstance encNat
  have hv := ComputableInPolyTime.snd encCpHomInstance encNat
  have hG := encCpHomInstance_host_polyTime hx
  have hvs := encGraph_vertices_polyTime hG
  have hcol := encCpHomInstance_colList_polyTime hx
  have hidx := ComputableInPolyTime.idxOfWithInput hvs hv
  exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hcol.prod hidx)

theorem computableInPolyTime_twoPathInterior :
    ComputableInPolyTime (fun p : ℕ × List ℕ => twoPathInterior p.1 p.2)
      (encPair encUnary (encList encNat)) (encList encNat) := by
  unfold twoPathInterior
  let encP := encPair encUnary (encList encNat)
  have hm := ComputableInPolyTime.fst encUnary (encList encNat)
  have hpath := ComputableInPolyTime.snd encUnary (encList encNat)
  have hlen := (ComputableInPolyTime.length (enc := encNat)).comp hpath
  have hL1 := ComputableInPolyTime.unary_add' (computableInPolyTime_twoPathLen.comp hm)
    (ComputableInPolyTime.const 1)
  have hmin : ComputableInPolyTime
      (fun p : ℕ × List ℕ => min (twoPathLen p.1 + 1) (p.2.length - 1)) encP encUnary := by
    have hsub1 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length - 1) encP encUnary :=
      ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_min' hL1 hsub1
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℕ => (List.range (min (twoPathLen p.1 + 1) (p.2.length - 1))).map
        fun i => p.2.getD (i + 1) 0)
      encP (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmin) ?_
    have hp := ComputableInPolyTime.fst encP encUnary
    have hi := ComputableInPolyTime.snd encP encUnary
    exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      ((hpath.comp hp).prod (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)))
  refine ComputableInPolyTime.of_enc_eq hmap fun ⟨m, path⟩ =>
    congrArg (encList encNat) ?_
  dsimp only [Function.comp_apply]
  apply List.ext_getElem
  · simp [List.length_take]
  · intro i h1 h2
    simp only [List.length_take, List.length_drop] at h1
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega

theorem computableInPolyTime_twoPathBoundC :
    ComputableInPolyTime twoPathBoundC encTwoPathFam encNat := by
  unfold twoPathBoundC
  let eKM := encPair encUnary encUnary
  let eTP := encPair encGraph (encList encNat)
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst eKM eTP)
  have hT := (ComputableInPolyTime.fst encGraph (encList encNat)).comp
    (ComputableInPolyTime.snd eKM eTP)
  have heL := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp
      (Graph.computableInPolyTime_edgeList.comp hT))
  have haL := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp
      (computableInPolyTime_splitTorusArcs.comp hm))
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' heL (ComputableInPolyTime.const 2)) haL

theorem computableInPolyTime_twoPathHost :
    ComputableInPolyTime twoPathHost (encPair encTwoPathFam encCpHomInstance)
      (encPair encGraph encEdgeColHost) := by
  unfold twoPathHost
  let encF := encTwoPathFam
  let encP := encPair encF encCpHomInstance
  let eKM := encPair encUnary encUnary
  let eTP := encPair encGraph (encList encNat)
  have hw := ComputableInPolyTime.fst encF encCpHomInstance
  have hx := ComputableInPolyTime.snd encF encCpHomInstance
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst eKM eTP).comp hw)
  have hTp := (ComputableInPolyTime.snd eKM eTP).comp hw
  have hT := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hTp
  have hpath := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hTp
  have hM := computableInPolyTime_twoPathSubdivLen.comp hm
  have hM1 := ComputableInPolyTime.unary_sub' hM (ComputableInPolyTime.const 1)
  have hM2 := ComputableInPolyTime.unary_sub' hM (ComputableInPolyTime.const 2)
  have hL := computableInPolyTime_twoPathLen.comp hm
  have hint := computableInPolyTime_twoPathInterior.comp (hm.prod hpath)
  have hq0 := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hpath.prod (ComputableInPolyTime.const 0))
  have hqL := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hpath.prod (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 2)))
  have hTvs := Graph.computableInPolyTime_distinctVertices.comp hT
  have hTes := Graph.computableInPolyTime_edgeList.comp hT
  have hvFixed : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        p.1.2.1.distinctVertices.filter fun v => decide (v ∉ twoPathInterior p.1.1.2 p.1.2.2))
      encP (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hTvs ?_
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_listMem
          (ComputableInPolyTime.snd encP encNat)
          (hint.comp (ComputableInPolyTime.fst encP encNat))))
      fun _ => congrArg encBool (by simp)
  have heInt : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        p.1.2.1.edgeList.filter fun e =>
          decide (e.1 ∉ twoPathInterior p.1.1.2 p.1.2.2 ∧
            e.2 ∉ twoPathInterior p.1.1.2 p.1.2.2))
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hTes ?_
    have hpA := ComputableInPolyTime.fst encP (encPair encNat encNat)
    have heA := ComputableInPolyTime.snd encP (encPair encNat encNat)
    have hn1 := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_listMem
        ((ComputableInPolyTime.fst encNat encNat).comp heA) (hint.comp hpA))
    have hn2 := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_listMem
        ((ComputableInPolyTime.snd encNat encNat).comp heA) (hint.comp hpA))
    exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.bool_and' hn1 hn2) fun _ =>
      congrArg encBool (by simp)
  have hnInt := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp heInt
  have harcs := computableInPolyTime_splitTorusArcs.comp hm
  have hG := encCpHomInstance_host_polyTime hx
  have hGvs := Graph.computableInPolyTime_distinctVertices.comp hG
  have hGes := Graph.computableInPolyTime_edgeList.comp hG
  have hswap : ComputableInPolyTime (Prod.swap : ℕ × ℕ → ℕ × ℕ)
      (encPair encNat encNat) (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encNat encNat).prod (ComputableInPolyTime.fst encNat encNat)
  have hGdir := ComputableInPolyTime.listAppend' hGes ((ComputableInPolyTime.map hswap).comp hGes)
  have hinsts : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance => validArcInsts p.1.1.2 p.2)
      encP (encList (encPair encNat encNat)) := by
    unfold validArcInsts
    refine ComputableInPolyTime.filterWithInput hGdir ?_
    have hpA := ComputableInPolyTime.fst encP (encPair encNat encNat)
    have heA := ComputableInPolyTime.snd encP (encPair encNat encNat)
    have hxA := hx.comp hpA
    have hc1 := computableInPolyTime_cpLookupCol.comp
      (hxA.prod ((ComputableInPolyTime.fst encNat encNat).comp heA))
    have hc2 := computableInPolyTime_cpLookupCol.comp
      (hxA.prod ((ComputableInPolyTime.snd encNat encNat).comp heA))
    exact computableInPolyTime_listMem (hc1.prod hc2) (harcs.comp hpA)
  have hinstsLen := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hinsts
  have hmB := ComputableInPolyTime.unary_to_binary.comp hm
  have hm2B := ComputableInPolyTime.binary_mul' hmB hmB
  have hm2p1B := ComputableInPolyTime.binary_add' hm2B (ComputableInPolyTime.const 1)
  have hM1B := ComputableInPolyTime.unary_to_binary.comp hM1
  have hM2B := ComputableInPolyTime.unary_to_binary.comp hM2
  have hnIntB := ComputableInPolyTime.unary_to_binary.comp hnInt
  have hnInt1B := ComputableInPolyTime.binary_add' hnIntB (ComputableInPolyTime.const 1)
  have hnInt2B := ComputableInPolyTime.binary_add' hnIntB (ComputableInPolyTime.const 2)
  have hmul4 (k : ℕ) : ComputableInPolyTime (fun v : ℕ => 4 * v + k) encNat encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id')
      (ComputableInPolyTime.const k)
  have hverts0 := (ComputableInPolyTime.map
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      ComputableInPolyTime.id')).comp hvFixed
  have hGfilt1 : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        p.2.host.distinctVertices.filter fun u =>
          decide (lookupCol p.2.host p.2.colList u < p.1.1.2 * p.1.1.2 ∨
            lookupCol p.2.host p.2.colList u = p.1.1.2 * p.1.1.2 + 1))
      encP (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hGvs ?_
    have hpA := ComputableInPolyTime.fst encP encNat
    have hcu := computableInPolyTime_cpLookupCol.comp
      ((hx.comp hpA).prod (ComputableInPolyTime.snd encP encNat))
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.binary_lt' hcu (hm2B.comp hpA))
        (ComputableInPolyTime.decide_eq' hcu (hm2p1B.comp hpA))) fun _ => congrArg encBool (by simp)
  have hverts1 := (ComputableInPolyTime.map (hmul4 1)).comp hGfilt1
  have hGfilt2 : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        p.2.host.distinctVertices.filter fun u =>
          decide (lookupCol p.2.host p.2.colList u < p.1.1.2 * p.1.1.2 ∨
            lookupCol p.2.host p.2.colList u = p.1.1.2 * p.1.1.2))
      encP (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hGvs ?_
    have hpA := ComputableInPolyTime.fst encP encNat
    have hcu := computableInPolyTime_cpLookupCol.comp
      ((hx.comp hpA).prod (ComputableInPolyTime.snd encP encNat))
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.binary_lt' hcu (hm2B.comp hpA))
        (ComputableInPolyTime.decide_eq' hcu (hm2B.comp hpA))) fun _ => congrArg encBool (by simp)
  have hverts2 := (ComputableInPolyTime.map (hmul4 2)).comp hGfilt2
  have hverts3 := (ComputableInPolyTime.map (hmul4 3)).comp
    (computableInPolyTime_range_nat.comp (ComputableInPolyTime.unary_mul' hinstsLen hM1))
  have hverts := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hverts0 hverts1) hverts2)
    hverts3
  -- Always edges
  have hGfiltLt : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        p.2.host.distinctVertices.filter fun u =>
          decide (lookupCol p.2.host p.2.colList u < p.1.1.2 * p.1.1.2))
      encP (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hGvs ?_
    have hpA := ComputableInPolyTime.fst encP encNat
    have hu := ComputableInPolyTime.snd encP encNat
    exact ComputableInPolyTime.binary_lt'
      (computableInPolyTime_cpLookupCol.comp ((hx.comp hpA).prod hu)) (hm2B.comp hpA)
  have hbridges := (ComputableInPolyTime.map ((hmul4 1).prod (hmul4 2))).comp hGfiltLt
  have hsubdivAlways : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        let insts := validArcInsts p.1.1.2 p.2
        let M := twoPathSubdivLen p.1.1.2
        (List.range insts.length).flatMap fun idx =>
          let e := insts.getD idx (0, 0)
          ((List.range (M - 2)).map fun t =>
            (4 * (idx * (M - 1) + t) + 3, 4 * (idx * (M - 1) + (t + 1)) + 3)) ++
            [(4 * (idx * (M - 1) + (M - 2)) + 3, 4 * e.2 + 1)])
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hinstsLen) ?_
    let encA := encPair encP encUnary
    have hpA := ComputableInPolyTime.fst encP encUnary
    have hidxU := ComputableInPolyTime.snd encP encUnary
    have hidxB := ComputableInPolyTime.unary_to_binary.comp hidxU
    have hbase := ComputableInPolyTime.binary_mul' hidxB (hM1B.comp hpA)
    have hmid : ComputableInPolyTime
        (fun a : (TwoPathFam × CpHomInstance) × ℕ =>
          (List.range (twoPathSubdivLen a.1.1.1.2 - 2)).map fun t =>
            (4 * (a.2 * (twoPathSubdivLen a.1.1.1.2 - 1) + t) + 3,
             4 * (a.2 * (twoPathSubdivLen a.1.1.1.2 - 1) + (t + 1)) + 3))
        encA (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hM2.comp hpA)) ?_
      have haB := ComputableInPolyTime.fst encA encUnary
      have htB := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encA encUnary)
      have hb := hbase.comp haB
      have h1 := (hmul4 3).comp (ComputableInPolyTime.binary_add' hb htB)
      have h2 := (hmul4 3).comp (ComputableInPolyTime.binary_add' hb
        (ComputableInPolyTime.binary_add' htB (ComputableInPolyTime.const 1)))
      exact h1.prod h2
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.listGetD (encA := encPair encNat encNat)
        (encL := encList (encPair encNat encNat)) (0, 0)).comp
        ((hinsts.comp hpA).prod hidxU))
    have hlast := ((hmul4 3).comp (ComputableInPolyTime.binary_add' hbase (hM2B.comp hpA))).prod
      ((hmul4 1).comp he2)
    exact ComputableInPolyTime.listAppend' hmid
      (ComputableInPolyTime.cons' hlast (ComputableInPolyTime.const []))
  have halways := ComputableInPolyTime.listAppend' hbridges hsubdivAlways
  -- Colored edges
  have hcolInt : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        let eInt := p.1.2.1.edgeList.filter fun e =>
          decide (e.1 ∉ twoPathInterior p.1.1.2 p.1.2.2 ∧ e.2 ∉ twoPathInterior p.1.1.2 p.1.2.2)
        (List.range eInt.length).map fun j =>
          let e := eInt.getD j (0, 0)
          ((4 * e.1, 4 * e.2), j))
      encP (encList (encPair (encPair encNat encNat) encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hnInt) ?_
    have hpA := ComputableInPolyTime.fst encP encUnary
    have hjU := ComputableInPolyTime.snd encP encUnary
    have he := (ComputableInPolyTime.listGetD (encA := encPair encNat encNat)
      (encL := encList (encPair encNat encNat)) (0, 0)).comp ((heInt.comp hpA).prod hjU)
    have ha := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      ((ComputableInPolyTime.fst encNat encNat).comp he)
    have hb := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      ((ComputableInPolyTime.snd encNat encNat).comp he)
    exact (ha.prod hb).prod (ComputableInPolyTime.unary_to_binary.comp hjU)
  have hcolStart : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        let eInt := p.1.2.1.edgeList.filter fun e =>
          decide (e.1 ∉ twoPathInterior p.1.1.2 p.1.2.2 ∧ e.2 ∉ twoPathInterior p.1.1.2 p.1.2.2)
        (p.2.host.distinctVertices.filter fun u =>
          decide (lookupCol p.2.host p.2.colList u = p.1.1.2 * p.1.1.2)).map fun u =>
            ((4 * p.1.2.2.getD 0 0, 4 * u + 2), eInt.length))
      encP (encList (encPair (encPair encNat encNat) encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun p : TwoPathFam × CpHomInstance =>
          p.2.host.distinctVertices.filter fun u =>
            decide (lookupCol p.2.host p.2.colList u = p.1.1.2 * p.1.1.2))
        encP (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hGvs ?_
      have hpA := ComputableInPolyTime.fst encP encNat
      have hu := ComputableInPolyTime.snd encP encNat
      exact ComputableInPolyTime.decide_eq'
        (computableInPolyTime_cpLookupCol.comp ((hx.comp hpA).prod hu)) (hm2B.comp hpA)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hpA := ComputableInPolyTime.fst encP encNat
    have hu := ComputableInPolyTime.snd encP encNat
    have h4q0 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) (hq0.comp hpA)
    exact (h4q0.prod ((hmul4 2).comp hu)).prod (hnIntB.comp hpA)
  have hcolEnd : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        let eInt := p.1.2.1.edgeList.filter fun e =>
          decide (e.1 ∉ twoPathInterior p.1.1.2 p.1.2.2 ∧ e.2 ∉ twoPathInterior p.1.1.2 p.1.2.2)
        (p.2.host.distinctVertices.filter fun u =>
          decide (lookupCol p.2.host p.2.colList u = p.1.1.2 * p.1.1.2 + 1)).map fun u =>
            ((4 * p.1.2.2.getD (twoPathLen p.1.1.2 + 2) 0, 4 * u + 1), eInt.length + 1))
      encP (encList (encPair (encPair encNat encNat) encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun p : TwoPathFam × CpHomInstance =>
          p.2.host.distinctVertices.filter fun u =>
            decide (lookupCol p.2.host p.2.colList u = p.1.1.2 * p.1.1.2 + 1))
        encP (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hGvs ?_
      have hpA := ComputableInPolyTime.fst encP encNat
      have hu := ComputableInPolyTime.snd encP encNat
      exact ComputableInPolyTime.decide_eq'
        (computableInPolyTime_cpLookupCol.comp ((hx.comp hpA).prod hu)) (hm2p1B.comp hpA)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hpA := ComputableInPolyTime.fst encP encNat
    have hu := ComputableInPolyTime.snd encP encNat
    have h4qL := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) (hqL.comp hpA)
    exact (h4qL.prod ((hmul4 1).comp hu)).prod (hnInt1B.comp hpA)
  have hcolArcs : ComputableInPolyTime
      (fun p : TwoPathFam × CpHomInstance =>
        let eInt := p.1.2.1.edgeList.filter fun e =>
          decide (e.1 ∉ twoPathInterior p.1.1.2 p.1.2.2 ∧ e.2 ∉ twoPathInterior p.1.1.2 p.1.2.2)
        let insts := validArcInsts p.1.1.2 p.2
        let arcs := splitTorusArcs p.1.1.2
        (List.range insts.length).map fun idx =>
          let e := insts.getD idx (0, 0)
          ((4 * e.1 + 2, 4 * (idx * (twoPathSubdivLen p.1.1.2 - 1)) + 3),
            eInt.length + 2 +
              arcs.idxOf (lookupCol p.2.host p.2.colList e.1,
                lookupCol p.2.host p.2.colList e.2)))
      encP (encList (encPair (encPair encNat encNat) encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hinstsLen) ?_
    have hpA := ComputableInPolyTime.fst encP encUnary
    have hidxU := ComputableInPolyTime.snd encP encUnary
    have hidxB := ComputableInPolyTime.unary_to_binary.comp hidxU
    have he := (ComputableInPolyTime.listGetD (encA := encPair encNat encNat)
      (encL := encList (encPair encNat encNat)) (0, 0)).comp ((hinsts.comp hpA).prod hidxU)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hxA := hx.comp hpA
    have hc1 := computableInPolyTime_cpLookupCol.comp (hxA.prod he1)
    have hc2 := computableInPolyTime_cpLookupCol.comp (hxA.prod he2)
    have harcIdx := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.idxOfWithInput (harcs.comp hpA) (hc1.prod hc2))
    have h1 := (hmul4 2).comp he1
    have h2 := (hmul4 3).comp (ComputableInPolyTime.binary_mul' hidxB (hM1B.comp hpA))
    have hcol := ComputableInPolyTime.binary_add' (hnInt2B.comp hpA) harcIdx
    exact (h1.prod h2).prod hcol
  have hcol := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hcolInt hcolStart) hcolEnd)
    hcolArcs
  have hnum := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hnInt (ComputableInPolyTime.const 2))
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp harcs)
  exact hT.prod (encEdgeColHost_mk_polyTime hverts halways hcol hnum)

end HostConstruction

end Papers.arxiv_2301_01696
