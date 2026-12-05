module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Solving the recoverable robust shortest path problem in DAGs", arXiv:2309.02816,
   https://arxiv.org/abs/2309.02816. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2309_02816.Reduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General acyclic multidigraphs and Theorem 2

This module formalizes Section 2.2 of Marcel Jackiewicz, Adam Kasperski, and Pawel Zielinski,
*"Solving the recoverable robust shortest path problem in DAGs"* (`arXiv:2309.02816`,
`main.tex` lines 222–253):

- `buildDAGReducedAdj`: constructs the reduced CSP multidigraph `G' = (V, A')` with up to `k + 1`
  arc types `e^{(0)}, …, e^{(k)}` (`main.tex` lines 235–245), computing all `Y^{*l}_{ij}` values
  for fixed `i` simultaneously via a unit-time call to `cspDAG`.
- `dag_reduction_iff`: exact decision equivalence (`UB : W`) between `Rec SP` in `G` and `CSP`
  in `G'` with time limit `k` (`main.tex` lines 246–250).
- `solveRecSPDAG`, `theorem_dag_recSP`, and `theorem_dag_recSP_isBigO` (**Theorem 2**,
  `main.tex` lines 224–227): solves `Rec SP` with `Φ(X, k)` in any finite acyclic multidigraph
  `G = (V, A)` in `O(|V|^2 |A| k^2)` elementary operations (achieving the tighter bound
  `O(|V| |A| k + |V|^2 k^2) ⊆ O(|V|^2 |A| k^2)`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_02816

open Cslib Cslib.Algorithms.Lean
open scoped List

section GeneralDAGReduction

variable {V E W : Type*} [DecidableEq V] [DecidableEq E]
variable [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W]

/-- Single length-index step of `buildDAGArcsForPair`. -/
private def buildDAGArcStep (i j : V) (wX : W) (dpY : V → ℕ → WithTop W)
    (acc : List (ReducedArc V W)) (l : ℕ) : TimeM ℕ (List (ReducedArc V W)) :=
  match dpY j (l + 1) with
  | some wY => ⟨⟨i, j, wX + wY, l + 1⟩ :: acc, 1⟩
  | none => ⟨acc, 1⟩

/-- For fixed `i, j` (`i ≠ j`) with shortest `C`-cost `wX`, emit arcs `e^{(l)} = (i, j)` for every
`l ∈ {1, …, k}` such that `dpY j l = ↑wY` (meaning `L*_{ij} ≤ l` and `Y^{*l}_{ij}` has cost `wY`),
charging 1 tick per `l`. -/
def buildDAGArcsForPair (i j : V) (wX : W) (dpY : V → ℕ → WithTop W) (k : ℕ)
    (acc : List (ReducedArc V W)) : TimeM ℕ (List (ReducedArc V W)) :=
  (List.range k).foldlM (buildDAGArcStep i j wX dpY) acc

/-- Single target-vertex step of `buildDAGAdjFrom`. -/
private def buildDAGAdjStep (e0Table : V → V → WithTop W) (stX : SPState V E W)
    (dpY : V → ℕ → WithTop W) (k : ℕ) (i : V)
    (acc : List (ReducedArc V W)) (j : V) : TimeM ℕ (List (ReducedArc V W)) :=
  if i = j then
    ⟨acc, 1⟩
  else
    let acc₁ : List (ReducedArc V W) := match e0Table i j with
      | some w0 => ⟨i, j, w0, 0⟩ :: acc
      | none => acc
    match stX.dist j with
    | some wX =>
      let res := buildDAGArcsForPair i j wX dpY k acc₁
      ⟨res.ret, 1 + res.time⟩
    | none => ⟨acc₁, 1⟩

/-- Build the outgoing reduced arcs `e^{(0)}, …, e^{(k)}` from source vertex `i` in `G'`. -/
def buildDAGAdjFrom (ord : List V) (e0Table : V → V → WithTop W)
    (stX : SPState V E W) (dpY : V → ℕ → WithTop W) (k : ℕ) (i : V) :
    TimeM ℕ (List (ReducedArc V W)) :=
  ord.foldlM (buildDAGAdjStep e0Table stX dpY k i) []

/-- Build the full reduced CSP adjacency list `outAdj' : V → List (ReducedArc V W)` for a general
acyclic multidigraph `G` (`main.tex`, lines 235–245). -/
def buildDAGReducedAdj (G : Multidigraph V E) (outAdj : V → List E) (ord : List V)
    (C cBar : E → W) (e0Table : V → V → WithTop W) (k : ℕ) :
    TimeM ℕ (V → List (ReducedArc V W)) :=
  ord.foldlM (fun adj' i =>
    let stX := spDAGParent G outAdj ord C i
    let dpY := cspDAG G outAdj ord cBar (fun _ => 1) i k
    let arcs := buildDAGAdjFrom ord e0Table stX.ret dpY.ret k i
    ⟨fun u => if u = i then arcs.ret else adj' u, 1 + stX.time + dpY.time + arcs.time⟩)
    (fun _ => [])

/-- **Complete Theorem 2 Solver (`solveRecSPDAG`)**: solves `Rec SP` with `Φ(X, k)` in any finite
acyclic multidigraph `G = (V, A)` by constructing `G'` with arc types `e^{(0)}, …, e^{(k)}` and
solving `CSP` on `G'` with time limit `k`. -/
def solveRecSPDAG (G : Multidigraph V E) (vs : List V) (outAdj : V → List E)
    (C cBar : E → W) (s t : V) (k : ℕ) : TimeM ℕ (WithTop W) :=
  let ord := topologicalSortDAG G vs outAdj
  let e0Table := buildMinEdgeTable G vs outAdj C cBar
  let outAdj' := buildDAGReducedAdj G outAdj ord.ret C cBar e0Table.ret k
  let dp := cspDAG (adjListGraph outAdj'.ret) (adjListOutAdj outAdj'.ret) ord.ret
    (adjListCost outAdj'.ret) (adjListTime outAdj'.ret) s k
  ⟨dp.ret t k, ord.time + e0Table.time + outAdj'.time + dp.time⟩

/-! #### Time, size, and membership properties of `buildDAGReducedAdj` -/

omit [DecidableEq V] [DecidableEq E] [LinearOrder W] [IsOrderedAddMonoid W] in
private theorem buildDAGArcsForPair_time_and_length (i j : V) (wX : W)
    (dpY : V → ℕ → WithTop W) (k : ℕ) (acc : List (ReducedArc V W)) :
    (buildDAGArcsForPair i j wX dpY k acc).time = k ∧
    (buildDAGArcsForPair i j wX dpY k acc).ret.length ≤ acc.length + k := by
  have haux : ∀ (l : List ℕ) (a : List (ReducedArc V W)),
      let res := l.foldlM (buildDAGArcStep i j wX dpY) a
      res.time = l.length ∧ res.ret.length ≤ a.length + l.length := by
    intro l
    induction l with
    | nil => intro a; simp [TimeM.time_pure, TimeM.ret_pure]
    | cons r rest ih =>
      intro a
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
      have hstep :
          (buildDAGArcStep i j wX dpY a r).time = 1 ∧
          (buildDAGArcStep i j wX dpY a r).ret.length ≤ a.length + 1 := by
        unfold buildDAGArcStep
        cases dpY j (r + 1) <;> simp
      have h2 := ih (buildDAGArcStep i j wX dpY a r).ret
      exact ⟨by omega, by omega⟩
  simpa [buildDAGArcsForPair] using haux (List.range k) acc

omit [DecidableEq V] [DecidableEq E] [LinearOrder W] [IsOrderedAddMonoid W] in
private theorem mem_buildDAGArcsForPair_iff (i j : V) (wX : W)
    (dpY : V → ℕ → WithTop W) (k : ℕ) (acc : List (ReducedArc V W)) (a : ReducedArc V W) :
    a ∈ (buildDAGArcsForPair i j wX dpY k acc).ret ↔
      a ∈ acc ∨ ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧
        ∃ wY : W, dpY j l = (wY : WithTop W) ∧ a = ⟨i, j, wX + wY, l⟩ := by
  have haux : ∀ (l : List ℕ) (acc₀ : List (ReducedArc V W)),
      a ∈ (l.foldlM (buildDAGArcStep i j wX dpY) acc₀).ret ↔
      a ∈ acc₀ ∨ ∃ r ∈ l,
        ∃ wY : W, dpY j (r + 1) = (wY : WithTop W) ∧ a = ⟨i, j, wX + wY, r + 1⟩ := by
    intro l
    induction l with
    | nil => intro acc₀; simp [TimeM.ret_pure]
    | cons r rest ih =>
      intro acc₀
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rw [ih]
      have hstep :
          a ∈ (buildDAGArcStep i j wX dpY acc₀ r).ret ↔
          a ∈ acc₀ ∨ ∃ wY : W, dpY j (r + 1) = (wY : WithTop W) ∧ a = ⟨i, j, wX + wY, r + 1⟩ := by
        unfold buildDAGArcStep
        cases hdp : dpY j (r + 1) with
        | top => simp
        | coe wY =>
          simp only [List.mem_cons, WithTop.coe_inj, exists_eq_left']
          tauto
      rw [hstep]
      constructor
      · rintro ((hacc | hex) | ⟨r', hr', hex⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨r, List.mem_cons_self, hex⟩
        · exact Or.inr ⟨r', List.mem_cons_of_mem r hr', hex⟩
      · rintro (hacc | ⟨r', hr', hex⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hr' with rfl | hrest
          · exact Or.inl (Or.inr hex)
          · exact Or.inr ⟨r', hrest, hex⟩
  rw [buildDAGArcsForPair, haux]
  constructor
  · rintro (hacc | ⟨r, hr, wY, hdp, rfl⟩)
    · exact Or.inl hacc
    · rw [List.mem_range] at hr
      exact Or.inr ⟨r + 1, by omega, by omega, wY, hdp, rfl⟩
  · rintro (hacc | ⟨l, h1, h2, wY, hdp, rfl⟩)
    · exact Or.inl hacc
    · refine Or.inr ⟨l - 1, List.mem_range.mpr (by omega), wY, ?_, ?_⟩
      · simpa [Nat.sub_add_cancel h1] using hdp
      · simp [Nat.sub_add_cancel h1]

omit [DecidableEq E] [LinearOrder W] [IsOrderedAddMonoid W] in
private theorem buildDAGAdjFrom_time_and_length (ord : List V) (e0Table : V → V → WithTop W)
    (stX : SPState V E W) (dpY : V → ℕ → WithTop W) (k : ℕ) (i : V) :
    (buildDAGAdjFrom ord e0Table stX dpY k i).time ≤ ord.length * (k + 1) ∧
    (buildDAGAdjFrom ord e0Table stX dpY k i).ret.length ≤ ord.length * (k + 1) := by
  have haux : ∀ (l : List V) (acc : List (ReducedArc V W)),
      let res := l.foldlM (buildDAGAdjStep e0Table stX dpY k i) acc
      res.time ≤ l.length * (k + 1) ∧ res.ret.length ≤ acc.length + l.length * (k + 1) := by
    intro l
    induction l with
    | nil => intro acc; simp [TimeM.time_pure, TimeM.ret_pure]
    | cons j rest ih =>
      intro acc
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
      have hstep :
          (buildDAGAdjStep e0Table stX dpY k i acc j).time ≤ k + 1 ∧
          (buildDAGAdjStep e0Table stX dpY k i acc j).ret.length ≤ acc.length + (k + 1) := by
        unfold buildDAGAdjStep
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          have hlen1 :
              (match e0Table i j with
                | some w0 => (⟨i, j, w0, 0⟩ : ReducedArc V W) :: acc
                | none => acc).length ≤ acc.length + 1 := by
            cases e0Table i j <;> simp
          cases stX.dist j with
          | top => dsimp only; omega
          | coe wX =>
            dsimp only
            have hp := buildDAGArcsForPair_time_and_length i j wX dpY k
              (match e0Table i j with
                | some w0 => (⟨i, j, w0, 0⟩ : ReducedArc V W) :: acc
                | none => acc)
            omega
      have h2 := ih (buildDAGAdjStep e0Table stX dpY k i acc j).ret
      have hmul : (rest.length + 1) * (k + 1) = (k + 1) + rest.length * (k + 1) := by ring
      omega
  simpa [buildDAGAdjFrom] using haux ord []

/-- Specification of the arcs emitted by `buildDAGAdjFrom` for source `i`. -/
private theorem buildDAGAdjFrom_spec {G : Multidigraph V E} {ord : List V}
    (hord : IsTopoOrder G ord) {C cBar : E → W} {e0Table : V → V → WithTop W}
    {stX : SPState V E W} {dpY : V → ℕ → WithTop W} {k : ℕ} {i : V}
    (he0 : ∀ u v, IsMinCost { w : W | ∃ e : E, G.src e = u ∧ G.tgt e = v ∧ C e + cBar e = w }
      (e0Table u v))
    (hminX : ∀ v, G.IsMinSPCost C i v (stX.dist v))
    (hminY : ∀ v l, l ≤ k → G.IsMinCSPCost cBar (fun _ => 1) i v l (dpY v l)) :
    let arcs := (buildDAGAdjFrom ord e0Table stX dpY k i).ret
    (∀ a ∈ arcs,
      a.src = i ∧
      Relation.TransGen G.toDigraph.Adj i a.tgt ∧
      ∃ X Y, G.IsDipath i a.tgt X ∧ G.IsDipath i a.tgt Y ∧
        Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = a.cost ∧
        Multidigraph.recoveryDiff X Y ≤ a.time) ∧
    (∀ e : E, G.src e = i →
      ∃ a ∈ arcs, a.tgt = G.tgt e ∧ a.time = 0 ∧ a.cost ≤ C e + cBar e) ∧
    (∀ (j : V) (X Y : List E), i ≠ j → G.IsDipath i j X → G.IsDipath i j Y →
      1 ≤ Y.length → Y.length ≤ k →
      ∃ a ∈ arcs, a.tgt = j ∧
        a.cost ≤ Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ∧
        a.time = Y.length) := by
  have hacyc : G.IsAcyclic := hord.isAcyclic
  have hmem_fold : ∀ (l : List V) (acc : List (ReducedArc V W)) (a : ReducedArc V W),
      a ∈ (l.foldlM (buildDAGAdjStep e0Table stX dpY k i) acc).ret ↔
      a ∈ acc ∨ ∃ j ∈ l, i ≠ j ∧ (
        (∃ w0 : W, e0Table i j = (w0 : WithTop W) ∧ a = ⟨i, j, w0, 0⟩) ∨
        (∃ wX : W, stX.dist j = (wX : WithTop W) ∧
          ∃ l' : ℕ, 1 ≤ l' ∧ l' ≤ k ∧
            ∃ wY : W, dpY j l' = (wY : WithTop W) ∧ a = ⟨i, j, wX + wY, l'⟩)) := by
    intro l
    induction l with
    | nil => intro acc a; simp [TimeM.ret_pure]
    | cons j rest ih =>
      intro acc a
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rw [ih]
      have hstep :
          a ∈ (buildDAGAdjStep e0Table stX dpY k i acc j).ret ↔
          a ∈ acc ∨ (i ≠ j ∧ (
            (∃ w0 : W, e0Table i j = (w0 : WithTop W) ∧ a = ⟨i, j, w0, 0⟩) ∨
            (∃ wX : W, stX.dist j = (wX : WithTop W) ∧
              ∃ l' : ℕ, 1 ≤ l' ∧ l' ≤ k ∧
                ∃ wY : W, dpY j l' = (wY : WithTop W) ∧ a = ⟨i, j, wX + wY, l'⟩))) := by
        unfold buildDAGAdjStep
        by_cases hij : i = j
        · simp [hij]
        · have hacc₁ : ∀ b,
              b ∈ (match e0Table i j with
                | some w0 => (⟨i, j, w0, 0⟩ : ReducedArc V W) :: acc
                | none => acc) ↔
              b ∈ acc ∨ ∃ w0 : W, e0Table i j = (w0 : WithTop W) ∧ b = ⟨i, j, w0, 0⟩ := by
            intro b
            cases he0ij : e0Table i j with
            | top => simp
            | coe w0 =>
              simp only [List.mem_cons, WithTop.coe_inj, exists_eq_left']
              tauto
          simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
          cases hdX : stX.dist j with
          | top =>
            simpa using hacc₁ a
          | coe wX =>
            dsimp only
            rw [mem_buildDAGArcsForPair_iff, hacc₁]
            simp only [WithTop.coe_inj]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨wX, rfl, h⟩)
            · rintro (h | h | ⟨wX', rfl, h⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
      rw [hstep]
      constructor
      · rintro ((hacc | ⟨hij, h⟩) | ⟨j', hj', h⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨j, List.mem_cons_self, hij, h⟩
        · exact Or.inr ⟨j', List.mem_cons_of_mem j hj', h⟩
      · rintro (hacc | ⟨j', hj', h⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hj' with rfl | hrest
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨j', hrest, h⟩
  have hmem : ∀ a, a ∈ (buildDAGAdjFrom ord e0Table stX dpY k i).ret ↔
      ∃ j : V, i ≠ j ∧ (
        (∃ w0 : W, e0Table i j = (w0 : WithTop W) ∧ a = ⟨i, j, w0, 0⟩) ∨
        (∃ wX : W, stX.dist j = (wX : WithTop W) ∧
          ∃ l' : ℕ, 1 ≤ l' ∧ l' ≤ k ∧
            ∃ wY : W, dpY j l' = (wY : WithTop W) ∧ a = ⟨i, j, wX + wY, l'⟩)) := by
    intro a
    rw [buildDAGAdjFrom, hmem_fold]
    simp only [List.not_mem_nil, false_or]
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, hord.mem j, h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hij, ⟨w0, hw0, rfl⟩ | ⟨wX, hwX, l', _, hl'k, wY, hwY, rfl⟩⟩ := (hmem a).mp ha
    · obtain ⟨e, hsrc, htgt, hcost⟩ := ((isMinCost_iff).mp (he0 i j)).2 w0 hw0
      refine ⟨rfl, Relation.TransGen.single ((G.toDigraph_adj).mpr ⟨e, hsrc, htgt⟩),
        [e], [e], hsrc ▸ htgt ▸ hacyc.isDipath_singleton e,
        hsrc ▸ htgt ▸ hacyc.isDipath_singleton e, ?_, by simp⟩
      simp [hcost]
    · obtain ⟨X, hX, hcostX⟩ := ((G.isMinSPCost_iff C i j _).mp (hminX j)).2 wX hwX
      obtain ⟨Y, hYfeas, hcostY⟩ :=
        ((G.isMinCSPCost_iff cBar (fun _ => 1) i j l' _).mp (hminY j l' hl'k)).2 wY hwY
      obtain ⟨hY, hYt⟩ := (G.isCSPFeasible_iff (fun _ => 1) i j l' Y).mp hYfeas
      have hXne : X ≠ [] := fun hnil => hij (hX.2.2.2.1 hnil)
      have hYlen : Y.length ≤ l' := by
        rw [Multidigraph.pathTime_const_one] at hYt
        exact hYt
      exact ⟨rfl, hX.isArcWalk.transGen_of_ne_nil hXne, X, Y, hX, hY,
        by rw [hcostX, hcostY], (Multidigraph.recoveryDiff_le_length X Y).trans hYlen⟩
  · intro e hsrc
    have hne : i ≠ G.tgt e := hsrc ▸ hacyc.src_ne_tgt e
    have hle : e0Table i (G.tgt e) ≤ ((C e + cBar e : W) : WithTop W) :=
      ((isMinCost_iff).mp (he0 i (G.tgt e))).1 (C e + cBar e) ⟨e, hsrc, rfl, rfl⟩
    cases he0_eq : e0Table i (G.tgt e) with
    | top => rw [he0_eq] at hle; exact absurd hle (by simp)
    | coe w0 =>
      rw [he0_eq] at hle
      exact ⟨⟨i, G.tgt e, w0, 0⟩, (hmem _).mpr ⟨G.tgt e, hne, Or.inl ⟨w0, he0_eq, rfl⟩⟩,
        rfl, rfl, WithTop.coe_le_coe.mp hle⟩
  · intro j X Y hij hX hY hge1 hlek
    have hleX : stX.dist j ≤ ((Multidigraph.pathCost C X : W) : WithTop W) :=
      ((G.isMinSPCost_iff C i j _).mp (hminX j)).1 X hX
    have hYfeas : G.IsCSPFeasible (fun _ => 1) i j Y.length Y :=
      (G.isCSPFeasible_iff (fun _ => 1) i j Y.length Y).mpr
        ⟨hY, by rw [Multidigraph.pathTime_const_one]⟩
    have hleY : dpY j Y.length ≤ ((Multidigraph.pathCost cBar Y : W) : WithTop W) :=
      ((G.isMinCSPCost_iff cBar (fun _ => 1) i j Y.length _).mp (hminY j Y.length hlek)).1 Y hYfeas
    cases hdX : stX.dist j with
    | top => rw [hdX] at hleX; exact absurd hleX (by simp)
    | coe wX =>
      cases hdY : dpY j Y.length with
      | top => rw [hdY] at hleY; exact absurd hleY (by simp)
      | coe wY =>
        rw [hdX] at hleX
        rw [hdY] at hleY
        refine ⟨⟨i, j, wX + wY, Y.length⟩,
          (hmem _).mpr ⟨j, hij, Or.inr ⟨wX, hdX, Y.length, hge1, hlek, wY, hdY, rfl⟩⟩,
          rfl, add_le_add (WithTop.coe_le_coe.mp hleX) (WithTop.coe_le_coe.mp hleY), rfl⟩

omit [DecidableEq V] in
/-- **Exact decision equivalence for general acyclic multidigraphs (`main.tex`, lines 246–250)**:
`Rec SP` in an acyclic multidigraph `G` admits a solution of cost `≤ ub` if and only if `CSP`
in `G'` with time limit `k` admits a solution of cost `≤ ub`. -/
theorem dag_reduction_iff {G : Multidigraph V E} (hacyc : G.IsAcyclic)
    {C cBar : E → W} {k : ℕ} {outAdj' : V → List (ReducedArc V W)}
    (hsound : ∀ u, ∀ a ∈ outAdj' u,
      a.src = u ∧
      Relation.TransGen G.toDigraph.Adj u a.tgt ∧
      ∃ X Y, G.IsDipath u a.tgt X ∧ G.IsDipath u a.tgt Y ∧
        Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = a.cost ∧
        Multidigraph.recoveryDiff X Y ≤ a.time)
    (he0 : ∀ e : E, ∃ a ∈ outAdj' (G.src e),
      a.tgt = G.tgt e ∧ a.time = 0 ∧ a.cost ≤ C e + cBar e)
    (hel : ∀ u v (X Y : List E), u ≠ v → G.IsDipath u v X → G.IsDipath u v Y →
      1 ≤ Y.length → Y.length ≤ k →
      ∃ a ∈ outAdj' u, a.tgt = v ∧
        a.cost ≤ Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ∧
        a.time = Y.length)
    (s t : V) (ub : W) :
    (∃ X Y, G.IsDipath s t X ∧ G.InNeighborhood s t X k Y ∧
      Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ≤ ub) ↔
    (∃ π, (adjListGraph outAdj').IsCSPFeasible (adjListTime outAdj') s t k π ∧
      Multidigraph.pathCost (adjListCost outAdj') π ≤ ub) := by
  have hacyc' : (adjListGraph outAdj').IsAcyclic := by
    rw [(adjListGraph outAdj').isAcyclic_iff]
    have htr : ∀ {u v : V}, Relation.TransGen (adjListGraph outAdj').toDigraph.Adj u v →
        Relation.TransGen G.toDigraph.Adj u v := by
      intro u v huv
      induction huv with
      | single hab =>
        obtain ⟨a, rfl, rfl⟩ := ((adjListGraph outAdj').toDigraph_adj).mp hab
        rw [adjListGraph_src, adjListGraph_tgt]
        exact (hsound a.1 _ (adjListArcVal_mem outAdj' a)).2.1
      | tail _ hbc ih =>
        obtain ⟨a, rfl, rfl⟩ := ((adjListGraph outAdj').toDigraph_adj).mp hbc
        rw [adjListGraph_src] at ih
        rw [adjListGraph_tgt]
        exact ih.trans (hsound a.1 _ (adjListArcVal_mem outAdj' a)).2.1
    exact ⟨fun v hv => hacyc.irrefl v (htr hv)⟩
  constructor
  · rintro ⟨X, Y, hX, hY, hcost_le⟩
    obtain ⟨hYdp, hdiff_le⟩ := (G.inNeighborhood_iff s t X k Y).mp hY
    obtain ⟨segs, hfx, hfy, hch, hhd, hnil, hlt, hprop⟩ := hacyc.exists_segment_decomp hX hYdp
    have hdiff_eq : Multidigraph.recoveryDiff X Y =
        (segs.map fun seg => if seg.shared then 0 else seg.ySeg.length).sum := by
      refine Multidigraph.recoveryDiff_eq_sum_nonshared hYdp.nodup hfy ?_ ?_
      · intro seg hseg hsh e he
        obtain ⟨e₀, hx0, hy0⟩ := (hprop seg hseg).2.2.2.2.2.1 hsh
        rw [hy0, List.mem_singleton] at he
        subst he
        rw [← hfx]
        exact List.mem_flatten.mpr ⟨seg.xSeg, List.mem_map_of_mem hseg, by simp [hx0]⟩
      · intro seg hseg hsh e he
        exact (hprop seg hseg).2.2.2.2.2.2 hsh e he
    have hbuild : ∀ (l : List (Multidigraph.PathSegment V E)) (a b : V),
        l.IsChain (fun p q => p.v = q.u) →
        (∀ seg ∈ l.head?, seg.u = a) →
        (l = [] → a = b) →
        (∀ seg ∈ l.getLast?, seg.v = b) →
        (∀ seg ∈ l, seg ∈ segs) →
        ∃ π : List (AdjListArc outAdj'),
          (adjListGraph outAdj').IsArcWalk a b π ∧
          Multidigraph.pathCost (adjListCost outAdj') π ≤
            Multidigraph.pathCost C (l.map Multidigraph.PathSegment.xSeg).flatten +
            Multidigraph.pathCost cBar (l.map Multidigraph.PathSegment.ySeg).flatten ∧
          Multidigraph.pathTime (adjListTime outAdj') π ≤
            (l.map fun seg => if seg.shared then 0 else seg.ySeg.length).sum := by
      intro l
      induction l with
      | nil =>
        intro a b _ _ hEq _ _
        obtain rfl : a = b := hEq rfl
        exact ⟨[], (adjListGraph outAdj').isArcWalk_nil a, by simp, by simp⟩
      | cons seg rest ih =>
        intro a b hch' hhd' _ hlt' hsub
        have hsegu : seg.u = a := hhd' seg rfl
        have hmem_seg : seg ∈ segs := hsub seg List.mem_cons_self
        obtain ⟨huv_ne, hdpX, hdpY, _, hyne, hsh_t, _⟩ := hprop seg hmem_seg
        have hrest_ch : rest.IsChain (fun p q => p.v = q.u) := by
          rcases rest with _ | ⟨seg2, rest2⟩
          · exact .nil
          · exact (List.isChain_cons_cons.mp hch').2
        have hrest_hd : ∀ s' ∈ rest.head?, s'.u = seg.v := by
          rcases rest with _ | ⟨seg2, rest2⟩
          · simp
          · intro s' hs'
            exact Option.some.inj hs' ▸ (List.isChain_cons_cons.mp hch').1.symm
        have hrest_nil : rest = [] → seg.v = b := by
          intro hnil'; subst hnil'; exact hlt' seg rfl
        have hrest_lt : ∀ s' ∈ rest.getLast?, s'.v = b := by
          rcases rest with _ | ⟨seg2, rest2⟩
          · simp
          · intro s' hs'; exact hlt' s' (by simpa using hs')
        obtain ⟨πrest, hwalk_rest, hcost_rest, htime_rest⟩ := ih seg.v b hrest_ch hrest_hd
          hrest_nil hrest_lt (fun s' hs' => hsub s' (List.mem_cons_of_mem seg hs'))
        have harc : ∃ e' : AdjListArc outAdj',
            (adjListGraph outAdj').src e' = a ∧
            (adjListGraph outAdj').tgt e' = seg.v ∧
            adjListCost outAdj' e' ≤
              Multidigraph.pathCost C seg.xSeg + Multidigraph.pathCost cBar seg.ySeg ∧
            adjListTime outAdj' e' ≤ if seg.shared then 0 else seg.ySeg.length := by
          cases hsh : seg.shared
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hge1 : 1 ≤ seg.ySeg.length := List.length_pos_of_ne_nil hyne
            have hlek : seg.ySeg.length ≤ k := by
              have hle_sum : seg.ySeg.length ≤
                  (segs.map fun s => if s.shared then 0 else s.ySeg.length).sum := by
                have hmem_val : seg.ySeg.length ∈
                    segs.map (fun s => if s.shared then 0 else s.ySeg.length) :=
                  List.mem_map.mpr ⟨seg, hmem_seg, by simp [hsh]⟩
                exact List.le_sum_of_mem hmem_val
              omega
            obtain ⟨ra, hra_mem, hra_tgt, hra_cost, hra_time⟩ :=
              hel seg.u seg.v seg.xSeg seg.ySeg huv_ne hdpX hdpY hge1 hlek
            obtain ⟨e', hsrc', htgt', hcost', htime'⟩ := exists_adjListArc_of_mem hra_mem
            exact ⟨e', hsrc'.trans hsegu, htgt'.trans hra_tgt, hcost' ▸ hra_cost, by omega⟩
          · simp only [↓reduceIte]
            obtain ⟨e0, hx0, hy0⟩ := hsh_t hsh
            have hsrc0 : G.src e0 = seg.u := hdpX.2.2.1 e0 (by simp [hx0])
            have htgt0 : G.tgt e0 = seg.v := hdpX.2.2.2.2 e0 (by simp [hx0])
            obtain ⟨ra, hra_mem, hra_tgt, hra_time, hra_cost⟩ := he0 e0
            rw [hsrc0] at hra_mem
            rw [htgt0] at hra_tgt
            obtain ⟨e', hsrc', htgt', hcost', htime'⟩ := exists_adjListArc_of_mem hra_mem
            refine ⟨e', hsrc'.trans hsegu, htgt'.trans hra_tgt, ?_, by omega⟩
            simpa [hx0, hy0, hcost'] using hra_cost
        obtain ⟨e', hsrc', htgt', hcost', htime'⟩ := harc
        refine ⟨e' :: πrest, hwalk_rest.cons hsrc' htgt', ?_, ?_⟩
        · simp only [Multidigraph.pathCost_cons, List.map_cons, List.flatten_cons,
            Multidigraph.pathCost_append]
          calc adjListCost outAdj' e' + Multidigraph.pathCost (adjListCost outAdj') πrest
              ≤ (Multidigraph.pathCost C seg.xSeg + Multidigraph.pathCost cBar seg.ySeg) +
                  (Multidigraph.pathCost C (rest.map Multidigraph.PathSegment.xSeg).flatten +
                    Multidigraph.pathCost cBar (rest.map Multidigraph.PathSegment.ySeg).flatten) :=
                add_le_add hcost' hcost_rest
            _ = (Multidigraph.pathCost C seg.xSeg +
                  Multidigraph.pathCost C (rest.map Multidigraph.PathSegment.xSeg).flatten) +
                (Multidigraph.pathCost cBar seg.ySeg +
                  Multidigraph.pathCost cBar (rest.map Multidigraph.PathSegment.ySeg).flatten) := by
                ac_rfl
        · simp only [Multidigraph.pathTime_cons, List.map_cons, List.sum_cons]
          omega
    obtain ⟨π, hwalk, hcostπ, htimeπ⟩ := hbuild segs s t hch hhd hnil hlt (fun _ h => h)
    rw [hfx, hfy] at hcostπ
    refine ⟨π, ((adjListGraph outAdj').isCSPFeasible_iff _ s t k π).mpr
      ⟨hacyc'.isDipath_of_isArcWalk hwalk, by omega⟩, hcostπ.trans hcost_le⟩
  · rintro ⟨π, hfeas, hcostπ⟩
    obtain ⟨hπdp, hπtime⟩ := ((adjListGraph outAdj').isCSPFeasible_iff _ s t k π).mp hfeas
    have hexpand : ∀ {a b : V} {q : List (AdjListArc outAdj')},
        (adjListGraph outAdj').IsDipath a b q →
        ∃ X Y, G.IsDipath a b X ∧ G.IsDipath a b Y ∧
          Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y =
            Multidigraph.pathCost (adjListCost outAdj') q ∧
          Multidigraph.recoveryDiff X Y ≤ Multidigraph.pathTime (adjListTime outAdj') q := by
      intro a b q
      induction q generalizing a with
      | nil =>
        intro hq
        obtain rfl : a = b := hq.2.2.2.1 rfl
        exact ⟨[], [], (G.isDipath_nil_iff).mpr rfl, (G.isDipath_nil_iff).mpr rfl,
          by simp, by simp⟩
      | cons e' rest ih =>
        intro hq
        have hsrc' : (adjListGraph outAdj').src e' = a := hq.2.2.1 e' rfl
        have hmem_e : adjListArcVal outAdj' e' ∈ outAdj' e'.1 := adjListArcVal_mem outAdj' e'
        obtain ⟨_, _, X₁, Y₁, hX₁, hY₁, hcost₁, hdiff₁⟩ := hsound e'.1 _ hmem_e
        rw [adjListGraph_src] at hsrc'
        subst hsrc'
        have htail := hq.tail
        rw [adjListGraph_tgt] at htail
        obtain ⟨X₂, Y₂, hX₂, hY₂, hcost₂, hdiff₂⟩ := ih htail
        refine ⟨X₁ ++ X₂, Y₁ ++ Y₂, hacyc.isDipath_append hX₁ hX₂,
          hacyc.isDipath_append hY₁ hY₂, ?_, ?_⟩
        · simp only [Multidigraph.pathCost_append, Multidigraph.pathCost_cons]
          calc (Multidigraph.pathCost C X₁ + Multidigraph.pathCost C X₂) +
                (Multidigraph.pathCost cBar Y₁ + Multidigraph.pathCost cBar Y₂)
              = (Multidigraph.pathCost C X₁ + Multidigraph.pathCost cBar Y₁) +
                  (Multidigraph.pathCost C X₂ + Multidigraph.pathCost cBar Y₂) := by ac_rfl
            _ = adjListCost outAdj' e' + Multidigraph.pathCost (adjListCost outAdj') rest := by
                rw [hcost₁, hcost₂, adjListCost_eq]
        · have hcard := Multidigraph.recoveryDiff_append_le X₁ X₂ Y₁ Y₂
          rw [Multidigraph.pathTime_cons, adjListTime_eq]
          omega
    obtain ⟨X, Y, hX, hY, hcostXY, hdiffXY⟩ := hexpand hπdp
    exact ⟨X, Y, hX, (G.inNeighborhood_iff s t X k Y).mpr ⟨hY, hdiffXY.trans hπtime⟩,
      hcostXY.le.trans hcostπ⟩

/-- **Theorem 2 (Exact Optimality & Operation Bound, `main.tex`, lines 224–227)**:
`solveRecSPDAG` computes the exact optimal value of `Rec SP` with `Φ(X, k)` in any finite acyclic
multidigraph `G = (V, A)`, executing at most
`|V|^2 · k^2 + 3·|V|^2·k + 4·|V|^2 + |V|·|A|·k + 2·|V|·|A| + 4·|V| + 2·|A|` elementary operations
(`O(|V|·|A|·k + |V|^2·k^2) ⊆ O(|V|^2·|A|·k^2)`). -/
theorem theorem_dag_recSP [Fintype V] [Fintype E]
    {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) (hacyc : G.IsAcyclic)
    (C cBar : E → W) (s t : V) (k : ℕ) :
    G.IsMinRecSPCost C cBar s t k (solveRecSPDAG G vs outAdj C cBar s t k).ret ∧
    (solveRecSPDAG G vs outAdj C cBar s t k).time ≤
      Fintype.card V ^ 2 * k ^ 2 +
      3 * Fintype.card V ^ 2 * k +
      4 * Fintype.card V ^ 2 +
      Fintype.card V * Fintype.card E * k +
      2 * Fintype.card V * Fintype.card E +
      4 * Fintype.card V +
      2 * Fintype.card E := by
  set ord := (topologicalSortDAG G vs outAdj).ret
  have hord : IsTopoOrder G ord := isTopoOrder_topologicalSortDAG hrep hacyc
  have hord_len : ord.length = Fintype.card V := by
    have huniv : ord.toFinset = Finset.univ := by ext v; simp [hord.mem v]
    rw [← List.toFinset_card_of_nodup hord.nodup, huniv, Finset.card_univ]
  set e0Table := (buildMinEdgeTable G vs outAdj C cBar).ret
  have he0 : ∀ u v, IsMinCost { w : W | ∃ e : E, G.src e = u ∧ G.tgt e = v ∧ C e + cBar e = w }
      (e0Table u v) := buildMinEdgeTable_correct hrep C cBar
  have hbuild_fold : ∀ (l : List V) (adj0 : V → List (ReducedArc V W)),
      l.Nodup →
      let res : TimeM ℕ (V → List (ReducedArc V W)) := l.foldlM (fun adj' i =>
        let stX := spDAGParent G outAdj ord C i
        let dpY := cspDAG G outAdj ord cBar (fun _ => 1) i k
        let arcs := buildDAGAdjFrom ord e0Table stX.ret dpY.ret k i
        ⟨fun u => if u = i then arcs.ret else adj' u, 1 + stX.time + dpY.time + arcs.time⟩) adj0
      (∀ u, res.ret u =
        if u ∈ l then
          (buildDAGAdjFrom ord e0Table
            (spDAGParent G outAdj ord C u).ret
            (cspDAG G outAdj ord cBar (fun _ => 1) u k).ret k u).ret
        else adj0 u) ∧
      res.time ≤ l.length * (1 + (Fintype.card V + Fintype.card E) +
        (Fintype.card V + Fintype.card E * (k + 1)) + Fintype.card V * (k + 1)) := by
    intro l
    induction l with
    | nil => intro adj0 _; simp [TimeM.ret_pure, TimeM.time_pure]
    | cons i rest ih =>
      intro adj0 hnd
      rw [List.nodup_cons] at hnd
      have hstX_t := spDAGParent_time hrep hord C i
      have hdpY_t := cspDAG_time hrep hord cBar (fun _ => 1) i k
      have hfrom := buildDAGAdjFrom_time_and_length ord e0Table
        (spDAGParent G outAdj ord C i).ret
        (cspDAG G outAdj ord cBar (fun _ => 1) i k).ret k i
      have h2 := ih (fun u => if u = i then
        (buildDAGAdjFrom ord e0Table
          (spDAGParent G outAdj ord C i).ret
          (cspDAG G outAdj ord cBar (fun _ => 1) i k).ret k i).ret else adj0 u) hnd.2
      simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.time_bind, List.length_cons]
      refine ⟨fun u => ?_, ?_⟩
      · rw [h2.1 u]
        by_cases hur : u ∈ rest
        · simp [hur]
        · simp only [hur, ↓reduceIte, List.mem_cons, or_false]
          by_cases hui : u = i
          · subst hui; simp
          · simp [hui]
      · have hmul : (rest.length + 1) * (1 + (Fintype.card V + Fintype.card E) +
            (Fintype.card V + Fintype.card E * (k + 1)) + Fintype.card V * (k + 1)) =
            (1 + (Fintype.card V + Fintype.card E) +
              (Fintype.card V + Fintype.card E * (k + 1)) + Fintype.card V * (k + 1)) +
            rest.length * (1 + (Fintype.card V + Fintype.card E) +
              (Fintype.card V + Fintype.card E * (k + 1)) + Fintype.card V * (k + 1)) := by ring
        have hfrom_t : (buildDAGAdjFrom ord e0Table
            (spDAGParent G outAdj ord C i).ret
            (cspDAG G outAdj ord cBar (fun _ => 1) i k).ret k i).time ≤
            Fintype.card V * (k + 1) := hord_len ▸ hfrom.1
        dsimp only at h2
        omega
  have hbuild := hbuild_fold ord (fun _ => []) hord.nodup
  set outAdj' := (buildDAGReducedAdj G outAdj ord C cBar e0Table k).ret
  have houtAdj'_eq : ∀ u, outAdj' u =
      (buildDAGAdjFrom ord e0Table
        (spDAGParent G outAdj ord C u).ret
        (cspDAG G outAdj ord cBar (fun _ => 1) u k).ret k u).ret := by
    intro u
    simpa [outAdj', buildDAGReducedAdj, hord.mem u] using hbuild.1 u
  have hspec_u : ∀ u,
      (∀ a ∈ outAdj' u,
        a.src = u ∧
        Relation.TransGen G.toDigraph.Adj u a.tgt ∧
        ∃ X Y, G.IsDipath u a.tgt X ∧ G.IsDipath u a.tgt Y ∧
          Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = a.cost ∧
          Multidigraph.recoveryDiff X Y ≤ a.time) ∧
      (∀ e : E, G.src e = u →
        ∃ a ∈ outAdj' u, a.tgt = G.tgt e ∧ a.time = 0 ∧ a.cost ≤ C e + cBar e) ∧
      (∀ v (X Y : List E), u ≠ v → G.IsDipath u v X → G.IsDipath u v Y →
        1 ≤ Y.length → Y.length ≤ k →
        ∃ a ∈ outAdj' u, a.tgt = v ∧
          a.cost ≤ Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ∧
          a.time = Y.length) := by
    intro u
    rw [houtAdj'_eq u]
    exact buildDAGAdjFrom_spec hord he0 (spDAGParent_correct hrep hord C u).2
      (fun v l hl => cspDAG_correct hrep hord cBar (fun _ => 1) u k v hl)
  have hord' : IsTopoOrder (adjListGraph outAdj') ord :=
    isTopoOrder_adjListGraph hord outAdj' fun u a ha => (hspec_u u).1 a ha |>.2.1
  have hrep' : IsAdjRep (adjListGraph outAdj') vs (adjListOutAdj outAdj') :=
    isAdjRep_adjListGraph hrep.vs_nodup hrep.vs_mem outAdj'
  constructor
  · have hcsp := cspDAG_correct hrep' hord' (adjListCost outAdj') (adjListTime outAdj') s k t le_rfl
    have hequiv : ∀ ub : W,
        (∃ z ∈ G.recSPCostSet C cBar s t k, z ≤ ub) ↔
        ∃ z ∈ (adjListGraph outAdj').cspCostSet (adjListCost outAdj') (adjListTime outAdj')
          s t k, z ≤ ub := by
      intro ub
      have hiff := dag_reduction_iff (C := C) (cBar := cBar) (k := k) hacyc
        (fun u a ha => (hspec_u u).1 a ha)
        (fun e => (hspec_u (G.src e)).2.1 e rfl)
        (fun u v X Y huv hX hY h1 h2 => (hspec_u u).2.2 v X Y huv hX hY h1 h2) s t ub
      constructor
      · rintro ⟨z, hz, hle⟩
        obtain ⟨X, Y, hX, hY, rfl⟩ := (G.mem_recSPCostSet_iff C cBar s t k z).mp hz
        obtain ⟨π, hfeas, hcostπ⟩ := hiff.mp ⟨X, Y, hX, hY, hle⟩
        exact ⟨_, ((adjListGraph outAdj').mem_cspCostSet_iff _ _ s t k _).mpr ⟨π, hfeas, rfl⟩,
          hcostπ⟩
      · rintro ⟨z, hz, hle⟩
        obtain ⟨π, hfeas, rfl⟩ :=
          ((adjListGraph outAdj').mem_cspCostSet_iff _ _ s t k z).mp hz
        obtain ⟨X, Y, hX, hY, hcostXY⟩ := hiff.mpr ⟨π, hfeas, hle⟩
        exact ⟨_, (G.mem_recSPCostSet_iff C cBar s t k _).mpr ⟨X, Y, hX, hY, rfl⟩, hcostXY⟩
    have hret : (solveRecSPDAG G vs outAdj C cBar s t k).ret =
        (cspDAG (adjListGraph outAdj') (adjListOutAdj outAdj') ord
          (adjListCost outAdj') (adjListTime outAdj') s k).ret t k := rfl
    rw [hret, G.isMinRecSPCost_iff_isMinCost]
    exact (isMinCost_iff_of_forall_le hequiv).mpr
      (((adjListGraph outAdj').isMinCSPCost_iff_isMinCost _ _ s t k _).mp hcsp)
  · have hcard' : Fintype.card (AdjListArc outAdj') ≤ Fintype.card V ^ 2 * (k + 1) := by
      rw [card_adjListArc]
      have hlen_u : ∀ u : V, (outAdj' u).length ≤ Fintype.card V * (k + 1) := by
        intro u
        rw [houtAdj'_eq u, ← hord_len]
        exact (buildDAGAdjFrom_time_and_length ord e0Table _ _ k u).2
      calc ∑ u : V, (outAdj' u).length
          ≤ ∑ _u : V, (Fintype.card V * (k + 1)) := Finset.sum_le_sum fun u _ => hlen_u u
        _ = Fintype.card V * (Fintype.card V * (k + 1)) := by simp
        _ = Fintype.card V ^ 2 * (k + 1) := by ring
    have ht_topo := topologicalSortDAG_time_le hrep
    have ht_e0 := buildMinEdgeTable_time hrep C cBar
    have ht_build :
        (buildDAGReducedAdj G outAdj ord C cBar e0Table k).time ≤
          Fintype.card V * (1 + (Fintype.card V + Fintype.card E) +
            (Fintype.card V + Fintype.card E * (k + 1)) + Fintype.card V * (k + 1)) := by
      simpa [buildDAGReducedAdj, hord_len] using hbuild.2
    have ht_csp := cspDAG_time hrep' hord' (adjListCost outAdj') (adjListTime outAdj') s k
    have ht_csp_le : (cspDAG (adjListGraph outAdj') (adjListOutAdj outAdj') ord
        (adjListCost outAdj') (adjListTime outAdj') s k).time ≤
        Fintype.card V + Fintype.card V ^ 2 * (k + 1) * (k + 1) := by
      rw [ht_csp]
      have := Nat.mul_le_mul_right (k + 1) hcard'
      omega
    have htotal : (solveRecSPDAG G vs outAdj C cBar s t k).time =
        (topologicalSortDAG G vs outAdj).time +
        (buildMinEdgeTable G vs outAdj C cBar).time +
        (buildDAGReducedAdj G outAdj ord C cBar e0Table k).time +
        (cspDAG (adjListGraph outAdj') (adjListOutAdj outAdj') ord
          (adjListCost outAdj') (adjListTime outAdj') s k).time := rfl
    rw [htotal]
    have hexpand :
        Fintype.card V * (1 + (Fintype.card V + Fintype.card E) +
          (Fintype.card V + Fintype.card E * (k + 1)) + Fintype.card V * (k + 1)) +
        (Fintype.card V + Fintype.card V ^ 2 * (k + 1) * (k + 1)) +
        (Fintype.card V + Fintype.card E) +
        (Fintype.card V + Fintype.card E) =
        Fintype.card V ^ 2 * k ^ 2 +
        3 * Fintype.card V ^ 2 * k +
        4 * Fintype.card V ^ 2 +
        Fintype.card V * Fintype.card E * k +
        2 * Fintype.card V * Fintype.card E +
        4 * Fintype.card V +
        2 * Fintype.card E := by ring
    omega

/-- A bundled finite acyclic `Rec SP` instance over `W` for stating the uniform asymptotic
`Cslib.CostIsBigO` complexity bound of Theorem 2. -/
structure DAGRecSPInput (W : Type*) where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Number of arcs `|A|`. -/
  numArcs : ℕ
  /-- Underlying acyclic multidigraph on `Fin numVertices` and `Fin numArcs`. -/
  graph : Multidigraph (Fin numVertices) (Fin numArcs)
  /-- Vertex enumeration list. -/
  vs : List (Fin numVertices)
  /-- Outgoing adjacency lists. -/
  outAdj : Fin numVertices → List (Fin numArcs)
  /-- Faithfulness of `(vs, outAdj)`. -/
  isAdjRep : IsAdjRep graph vs outAdj
  /-- Acyclicity certificate (`G` is a DAG). -/
  isAcyclic : graph.IsAcyclic
  /-- First-stage arc costs `C`. -/
  costC : Fin numArcs → W
  /-- Worst-case second-stage arc costs `cBar`. -/
  costCBar : Fin numArcs → W
  /-- Starting node `s`. -/
  srcNode : Fin numVertices
  /-- Destination node `t`. -/
  tgtNode : Fin numVertices
  /-- Recovery parameter `k`. -/
  k : ℕ

/-- **Theorem 2 (Asymptotic `Cslib.CostIsBigO` bound, `main.tex`, lines 224–227)**:
`solveRecSPDAG` solves `Rec SP` with `Φ(X, k)` in any acyclic multidigraph `G = (V, A)` in
`O(|V|^2 |A| k^2)` elementary operations. -/
theorem theorem_dag_recSP_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ => ((p.1 ^ 2 * p.2.1 * p.2.2 ^ 2 : ℕ) : ℝ))
      (fun I : DAGRecSPInput W => (I.numVertices, I.numArcs, I.k))
      (fun I : DAGRecSPInput W =>
        (solveRecSPDAG I.graph I.vs I.outAdj I.costC I.costCBar
          I.srcNode I.tgtNode I.k).time) := by
  let F : ℕ × ℕ × ℕ → ℕ :=
    fun p => p.1 ^ 2 * p.2.2 ^ 2 + 3 * p.1 ^ 2 * p.2.2 + 4 * p.1 ^ 2 +
      p.1 * p.2.1 * p.2.2 + 2 * p.1 * p.2.1 + 4 * p.1 + 2 * p.2.1
  refine Cslib.CostIsBigO.of_le_nat (F := F) ?_ ?_ ?_
  · intro p q hpq
    obtain ⟨hn, hm, hk⟩ := hpq
    dsimp only [F]
    have h1 : p.1 ^ 2 ≤ q.1 ^ 2 := Nat.pow_le_pow_left hn 2
    have h2 : p.2.2 ^ 2 ≤ q.2.2 ^ 2 := Nat.pow_le_pow_left hk 2
    have h3 : p.1 ^ 2 * p.2.2 ^ 2 ≤ q.1 ^ 2 * q.2.2 ^ 2 := Nat.mul_le_mul h1 h2
    have h4 : p.1 ^ 2 * p.2.2 ≤ q.1 ^ 2 * q.2.2 := Nat.mul_le_mul h1 hk
    have h5 : p.1 * p.2.1 ≤ q.1 * q.2.1 := Nat.mul_le_mul hn hm
    have h6 : p.1 * p.2.1 * p.2.2 ≤ q.1 * q.2.1 * q.2.2 := Nat.mul_le_mul h5 hk
    nlinarith
  · refine Asymptotics.IsBigO.of_bound 17 ?_
    filter_upwards [Filter.eventually_ge_atTop (1, 1, 1)] with p hp
    obtain ⟨hn, hm, hk⟩ := hp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hn' : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast hm
    have hk' : (1 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hk
    have hnsq : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by nlinarith
    have hksq : (p.2.2 : ℝ) ≤ (p.2.2 : ℝ) ^ 2 := by nlinarith
    have h1 : (p.1 : ℝ) ^ 2 * (p.2.2 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by
      calc (p.1 : ℝ) ^ 2 * (p.2.2 : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 * 1 * (p.2.2 : ℝ) ^ 2 := by ring
        _ ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by gcongr
    have h2 : (p.1 : ℝ) ^ 2 * (p.2.2 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by
      calc (p.1 : ℝ) ^ 2 * (p.2.2 : ℝ) = (p.1 : ℝ) ^ 2 * 1 * (p.2.2 : ℝ) := by ring
        _ ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by gcongr
    have h3 : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by
      calc (p.1 : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 * 1 * 1 := by ring
        _ ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by gcongr; nlinarith
    have h4 : (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) ≤
        (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by
      gcongr
    have h5 : (p.1 : ℝ) * (p.2.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by
      calc (p.1 : ℝ) * (p.2.1 : ℝ) = (p.1 : ℝ) * (p.2.1 : ℝ) * 1 := by ring
        _ ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by gcongr; nlinarith
    have h6 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by
      calc (p.1 : ℝ) = (p.1 : ℝ) * 1 * 1 := by ring
        _ ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by gcongr; nlinarith
    have h7 : (p.2.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by
      calc (p.2.1 : ℝ) = 1 * (p.2.1 : ℝ) * 1 := by ring
        _ ≤ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 := by gcongr <;> nlinarith
    dsimp only [F]
    push_cast
    linarith
  · intro I
    have h := (theorem_dag_recSP I.isAdjRep I.isAcyclic I.costC I.costCBar
      I.srcNode I.tgtNode I.k).2
    simpa [F] using h

end GeneralDAGReduction

/-- **Corollary (Theorem 2 for `Rob Rec SP`, `main.tex`, Sections 2 & 2.2)**: under interval
uncertainty `U` with `0 ≤ delta e`, `solveRecSPDAG` with `cBar = upperScenario cHat delta`
solves `Rob Rec SP` in any finite acyclic multidigraph in `O(|V|^2 |A| k^2)` operations. -/
theorem theorem_dag_robRecSP {V E : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) (hacyc : G.IsAcyclic)
    (C cHat : E → ℝ) {delta : E → ℝ} (hdelta : ∀ e, 0 ≤ delta e) (s t : V) (k : ℕ) :
    let res := solveRecSPDAG G vs outAdj C (Multidigraph.upperScenario cHat delta) s t k
    G.IsMinRobRecSPCost C cHat delta s t k res.ret ∧
    res.time ≤
      Fintype.card V ^ 2 * k ^ 2 +
      3 * Fintype.card V ^ 2 * k +
      4 * Fintype.card V ^ 2 +
      Fintype.card V * Fintype.card E * k +
      2 * Fintype.card V * Fintype.card E +
      4 * Fintype.card V +
      2 * Fintype.card E := by
  have h := theorem_dag_recSP hrep hacyc C (Multidigraph.upperScenario cHat delta) s t k
  exact ⟨(G.isMinRobRecSPCost_iff_isMinRecSPCost C hdelta s t k _).mpr h.1, h.2⟩

end Papers.arxiv_2309_02816
