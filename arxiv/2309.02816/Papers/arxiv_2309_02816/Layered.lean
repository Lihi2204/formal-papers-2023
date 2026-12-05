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
public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import Papers.arxiv_2309_02816.Reduction
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered multidigraphs and Theorem 1

This module formalizes Section 2.1 of Marcel Jackiewicz, Adam Kasperski, and Pawel Zielinski,
*"Solving the recoverable robust shortest path problem in DAGs"* (`arXiv:2309.02816`,
`main.tex` lines 179–219):

- `Multidigraph.IsLayered` and its bridge `IsLayered.toLayeredDigraph` to
  `Cslib.LayeredDigraph`.
- `layeredDiffM`: layer-aligned backward parent-pointer traversal computing
  `t_{e^{(1)}} = |Y*_{ij} \ X*_{ij}|` in at most `layer j - layer i ≤ k` operations.
- `buildLayeredReducedAdj`: builds the reduced CSP multidigraph `G' = (V, A')` with `e^{(0)}` and
  `e^{(1)}` arcs (`main.tex` lines 197–211).
- `layered_reduction_iff` and `layered_reduction_isMinCost`: exact decision (`UB : W`) and
  optimality equivalence between `Rec SP` in `G` and `CSP` in `G'` (`main.tex` lines 212–216).
- `solveRecSPLayered`, `theorem_layered_recSP`, and `theorem_layered_recSP_isBigO` (**Theorem
  1**): solves `Rec SP` with `Φ(X, k)` in a layered multidigraph in
  `O(|A||V| + |V|^2 k)` time under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_02816

open Cslib Cslib.Algorithms.Lean
open scoped List

/-! ### Layered multidigraphs and layer-aligned path properties -/

section LayeredBasics

variable {V E : Type*}

/-- A multidigraph `G = (V, E)` is **layered** with layer function `layer : V → ℕ` if every arc
goes strictly from layer `h` to layer `h + 1` (`main.tex`, lines 180–182). -/
def Multidigraph.IsLayered (G : Multidigraph V E) (layer : V → ℕ) : Prop :=
  ∀ e : E, layer (G.tgt e) = layer (G.src e) + 1

theorem Multidigraph.isLayered_iff {G : Multidigraph V E} {layer : V → ℕ} :
    G.IsLayered layer ↔ ∀ e : E, layer (G.tgt e) = layer (G.src e) + 1 := by
  rfl

/-- Bridge from a layered multidigraph to `Cslib.LayeredDigraph`. -/
def Multidigraph.IsLayered.toLayeredDigraph {G : Multidigraph V E} {layer : V → ℕ}
    (hL : G.IsLayered layer) : Cslib.LayeredDigraph V where
  Adj := G.toDigraph.Adj
  layer := layer
  layer_adj := by
    intro a b hab
    obtain ⟨e, rfl, rfl⟩ := (G.toDigraph_adj).mp hab
    exact hL e

/-- Every layered multidigraph is acyclic (layers strictly increase along every arc). -/
theorem Multidigraph.IsLayered.isAcyclic {G : Multidigraph V E} {layer : V → ℕ}
    (hL : G.IsLayered layer) : G.IsAcyclic := by
  rw [G.isAcyclic_iff]
  refine Relation.acyclic_of_rank (f := layer) fun a b hab => ?_
  obtain ⟨e, rfl, rfl⟩ := (G.toDigraph_adj).mp hab
  rw [hL e]
  exact Nat.lt_succ_self _

/-- Along any arc walk `q` from `u` to `v` in a layered multidigraph, `layer v = layer u + |q|`. -/
theorem Multidigraph.IsLayered.layer_end_of_isArcWalk {G : Multidigraph V E} {layer : V → ℕ}
    (hL : G.IsLayered layer) :
    ∀ {u v : V} {q : List E}, G.IsArcWalk u v q → layer v = layer u + q.length
  | u, v, [], hq => by
    obtain rfl : u = v := hq.eq_of_nil
    simp
  | u, v, e :: rest, hq => by
    have ih := hL.layer_end_of_isArcWalk hq.tail
    have hsrc : G.src e = u := hq.head_src
    have he : layer (G.tgt e) = layer u + 1 := hsrc ▸ hL e
    simp only [List.length_cons]
    omega

/-- Along any simple `u`–`v` path `q` in a layered multidigraph, `layer v = layer u + |q|`. -/
theorem Multidigraph.IsLayered.layer_end {G : Multidigraph V E} {layer : V → ℕ}
    (hL : G.IsLayered layer) {u v : V} {q : List E} (hq : G.IsDipath u v q) :
    layer v = layer u + q.length :=
  hL.layer_end_of_isArcWalk hq.isArcWalk

/-- Every simple `u`–`v` path in a layered multidigraph has length `layer v - layer u`. -/
theorem Multidigraph.IsLayered.length_eq_sub_layer {G : Multidigraph V E} {layer : V → ℕ}
    (hL : G.IsLayered layer) {u v : V} {q : List E} (hq : G.IsDipath u v q) :
    q.length = layer v - layer u := by
  have h := hL.layer_end hq
  omega

/-- Every arc `e` on a `u`–`v` path lies strictly in layer interval `[layer u, layer v)`. -/
theorem Multidigraph.IsLayered.arc_layer_bounds {G : Multidigraph V E} {layer : V → ℕ}
    (hL : G.IsLayered layer) :
    ∀ {u v : V} {q : List E}, G.IsArcWalk u v q → ∀ e ∈ q,
      layer u ≤ layer (G.src e) ∧ layer (G.tgt e) ≤ layer v
  | _, _, [], _, _, he => by simp at he
  | u, v, e₀ :: rest, hq, e, he => by
    have hsrc₀ : G.src e₀ = u := hq.head_src
    have hstep₀ : layer (G.tgt e₀) = layer u + 1 := hsrc₀ ▸ hL e₀
    have hend : layer v = layer (G.tgt e₀) + rest.length := hL.layer_end_of_isArcWalk hq.tail
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [hsrc₀]; omega
    · obtain ⟨h1, h2⟩ := hL.arc_layer_bounds hq.tail e hmem
      omega

/-- Layer-budget path reconstruction: in a layered multidigraph with a sound `SPState`,
`reconstructPath G st.pred i (layer j - layer i) j` recovers a genuine `i`–`j` dipath of exact
cost `w`. -/
theorem Multidigraph.IsLayered.reconstructPath_spec {W : Type*} [DecidableEq V] [AddCommMonoid W]
    {G : Multidigraph V E} {layer : V → ℕ} (hL : G.IsLayered layer)
    {c : E → W} {i : V} {st : SPState V E W} (hsound : SPStateSound G c i st) :
    ∀ (steps : ℕ) (j : V) (w : W),
      st.dist j = (w : WithTop W) →
      layer j = layer i + steps →
      G.IsDipath i j (reconstructPath G st.pred i steps j) ∧
        Multidigraph.pathCost c (reconstructPath G st.pred i steps j) = w := by
  have hacyc : G.IsAcyclic := hL.isAcyclic
  intro steps
  induction steps with
  | zero =>
    intro j w hw hlayer
    obtain ⟨q, hq, _⟩ := hsound.realizable j w hw
    have hqlen : q.length = 0 := by
      have := hL.layer_end hq
      omega
    have hqnil : q = [] := List.eq_nil_of_length_eq_zero hqlen
    obtain rfl : i = j := hq.2.2.2.1 hqnil
    rw [hsound.dist_source] at hw
    have hw0 : w = 0 := (WithTop.coe_inj.mp hw).symm
    rw [reconstructPath_zero]
    exact ⟨(G.isDipath_nil_iff).mpr rfl, by simp [hw0]⟩
  | succ steps ih =>
    intro j w hw hlayer
    have hji : j ≠ i := by intro heq; subst heq; omega
    have hjfin : st.dist j ≠ ⊤ := by simp [hw]
    obtain ⟨e, he⟩ := hsound.pred_some_of_ne_top j hji hjfin
    obtain ⟨htgt, hsrc_fin, hcost_eq⟩ := hsound.pred_spec j e he
    cases hdist_src : st.dist (G.src e) with
    | top => exact absurd hdist_src hsrc_fin
    | coe w₁ =>
      have hlayer_src : layer (G.src e) = layer i + steps := by
        have := htgt ▸ hL e
        omega
      obtain ⟨hp_dp, hp_cost⟩ := ih (G.src e) w₁ hdist_src hlayer_src
      have hw_eq : w₁ + c e = w := by
        rw [hdist_src, hw, ← WithTop.coe_add] at hcost_eq
        exact WithTop.coe_inj.mp hcost_eq
      rw [reconstructPath_succ]
      simp only [hji, ↓reduceIte, he]
      refine ⟨hacyc.isDipath_append hp_dp (htgt ▸ hacyc.isDipath_singleton e), ?_⟩
      simp [hp_cost, hw_eq]

/-- Layer-aligned backward trace computing `|Y*_{ij} \ X*_{ij}|` in at most `steps` ticks by
comparing the arcs of `X*_{ij}` and `Y*_{ij}` one layer at a time. -/
def layeredDiffM [DecidableEq E] (G : Multidigraph V E) (predX predY : V → Option E) :
    ℕ → V → V → TimeM ℕ ℕ
  | 0, _, _ => pure 0
  | steps + 1, uX, uY => do
    TimeM.tick 1
    match predX uX, predY uY with
    | some eX, some eY =>
      let rest ← layeredDiffM G predX predY steps (G.src eX) (G.src eY)
      pure ((if eX = eY then 0 else 1) + rest)
    | _, _ => pure 0

/-- `layeredDiffM` executes at most `steps` ticks. -/
theorem layeredDiffM_time_le [DecidableEq E] (G : Multidigraph V E) (predX predY : V → Option E) :
    ∀ (steps : ℕ) (uX uY : V), (layeredDiffM G predX predY steps uX uY).time ≤ steps
  | 0, _, _ => by simp [layeredDiffM, TimeM.time_pure]
  | steps + 1, uX, uY => by
    unfold layeredDiffM
    simp only [TimeM.time_bind, TimeM.time_tick]
    cases predX uX with
    | none => simp [TimeM.time_pure]
    | some eX =>
      cases predY uY with
      | none => simp [TimeM.time_pure]
      | some eY =>
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have ih := layeredDiffM_time_le G predX predY steps (G.src eX) (G.src eY)
        omega

/-- **Exactness of `layeredDiffM`**: on a layered multidigraph with sound shortest-path states
`stX` and `stY` from `i`, tracing back `steps = layer j - layer i` steps computes the exact arc
difference `recoveryDiff (reconstructPath ...) (reconstructPath ...)`. -/
theorem Multidigraph.IsLayered.layeredDiffM_ret {W : Type*} [DecidableEq V] [DecidableEq E]
    [AddCommMonoid W] {G : Multidigraph V E} {layer : V → ℕ} (hL : G.IsLayered layer)
    {C cBar : E → W} {i : V} {stX : SPState V E W} {stY : SPState V E W}
    (hsX : SPStateSound G C i stX) (hsY : SPStateSound G cBar i stY) :
    ∀ (steps : ℕ) (uX uY : V) (wX wY : W),
      stX.dist uX = (wX : WithTop W) →
      stY.dist uY = (wY : WithTop W) →
      layer uX = layer i + steps →
      layer uY = layer i + steps →
      (layeredDiffM G stX.pred stY.pred steps uX uY).ret =
        Multidigraph.recoveryDiff
          (reconstructPath G stX.pred i steps uX)
          (reconstructPath G stY.pred i steps uY) := by
  intro steps
  induction steps with
  | zero =>
    intro uX uY _ _ _ _ _ _
    simp [layeredDiffM, reconstructPath_zero, TimeM.ret_pure]
  | succ steps ih =>
    intro uX uY wX wY hwX hwY hlX hlY
    have huX_ne : uX ≠ i := by intro heq; subst heq; omega
    have huY_ne : uY ≠ i := by intro heq; subst heq; omega
    obtain ⟨eX, heX⟩ := hsX.pred_some_of_ne_top uX huX_ne (by simp [hwX])
    obtain ⟨eY, heY⟩ := hsY.pred_some_of_ne_top uY huY_ne (by simp [hwY])
    obtain ⟨htX, hfinX, _⟩ := hsX.pred_spec uX eX heX
    obtain ⟨htY, hfinY, _⟩ := hsY.pred_spec uY eY heY
    cases hdX : stX.dist (G.src eX) with
    | top => exact absurd hdX hfinX
    | coe wX' =>
      cases hdY : stY.dist (G.src eY) with
      | top => exact absurd hdY hfinY
      | coe wY' =>
        have hlX' : layer (G.src eX) = layer i + steps := by
          have := htX ▸ hL eX; omega
        have hlY' : layer (G.src eY) = layer i + steps := by
          have := htY ▸ hL eY; omega
        have hih := ih (G.src eX) (G.src eY) wX' wY' hdX hdY hlX' hlY'
        set pX := reconstructPath G stX.pred i steps (G.src eX)
        set pY := reconstructPath G stY.pred i steps (G.src eY)
        have hpX_dp : G.IsDipath i (G.src eX) pX :=
          (hL.reconstructPath_spec hsX steps (G.src eX) wX' hdX hlX').1
        have hpY_dp : G.IsDipath i (G.src eY) pY :=
          (hL.reconstructPath_spec hsY steps (G.src eY) wY' hdY hlY').1
        -- No arc of `pX` or `pY` reaches layer `layer i + steps + 1`, so `eX` and `eY` are
        -- disjoint from `pX` and `pY` respectively.
        have heX_not_pY : eX ∉ pY := by
          intro hmem
          have hbd := (hL.arc_layer_bounds hpY_dp.isArcWalk eX hmem).2
          rw [htX] at hbd; omega
        have heY_not_pX : eY ∉ pX := by
          intro hmem
          have hbd := (hL.arc_layer_bounds hpX_dp.isArcWalk eY hmem).2
          rw [htY] at hbd; omega
        have hpY_nd : (pY ++ [eY]).Nodup := by
          have h := (hL.reconstructPath_spec hsY (steps + 1) uY wY hwY hlY).1.nodup
          rw [reconstructPath_succ] at h
          simpa [huY_ne, heY, pY] using h
        -- Express both `recoveryDiff` sides via `recoveryDiff_eq_card_filter`.
        rw [reconstructPath_succ G stX.pred i steps uX, reconstructPath_succ G stY.pred i steps uY]
        simp only [layeredDiffM, heX, heY, TimeM.ret_bind, TimeM.ret_pure, hih,
          huX_ne, huY_ne, ↓reduceIte]
        change (if eX = eY then 0 else 1) + Multidigraph.recoveryDiff pX pY =
          Multidigraph.recoveryDiff (pX ++ [eX]) (pY ++ [eY])
        rw [Multidigraph.recoveryDiff_eq_card_filter pX hpY_dp.nodup,
          Multidigraph.recoveryDiff_eq_card_filter (pX ++ [eX]) hpY_nd,
          List.filter_append, List.length_append]
        have hfilt_pY :
            pY.filter (fun e => decide (e ∉ pX ++ [eX])) =
              pY.filter (fun e => decide (e ∉ pX)) := by
          refine List.filter_congr fun e he => ?_
          have hne : e ≠ eX := fun h => heX_not_pY (h ▸ he)
          simp [hne]
        rw [hfilt_pY]
        by_cases hEq : eX = eY
        · subst hEq
          simp
        · simp [hEq, heY_not_pX, Ne.symm hEq, Nat.add_comm]

end LayeredBasics

/-! ### Construction of the reduced CSP multidigraph `G'` (`main.tex`, lines 197–211) -/

section LayeredReduction

variable {V E W : Type*} [DecidableEq V] [DecidableEq E]
variable [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W]

/-- Single target-vertex step of `buildLayeredAdjFrom` (universe-polymorphic in `V, E, W`). -/
private def buildLayeredAdjStep (G : Multidigraph V E) (layer : V → ℕ)
    (e0Table : V → V → WithTop W) (stX stY : SPState V E W) (k : ℕ) (i : V)
    (acc : List (ReducedArc V W)) (j : V) : TimeM ℕ (List (ReducedArc V W)) :=
  let acc₁ : List (ReducedArc V W) := match e0Table i j with
    | some w0 => ⟨i, j, w0, 0⟩ :: acc
    | none => acc
  if 1 ≤ layer j - layer i ∧ layer j - layer i ≤ k then
    match stX.dist j, stY.dist j with
    | some wX, some wY =>
      let dRes := layeredDiffM G stX.pred stY.pred (layer j - layer i) j j
      ⟨⟨i, j, wX + wY, dRes.ret⟩ :: acc₁, 1 + dRes.time⟩
    | _, _ => ⟨acc₁, 1⟩
  else
    ⟨acc₁, 1⟩

/-- Build the outgoing reduced arcs `e^{(0)}` and `e^{(1)}` from source vertex `i` in `G'`. -/
def buildLayeredAdjFrom (G : Multidigraph V E) (ord : List V) (layer : V → ℕ)
    (e0Table : V → V → WithTop W) (stX stY : SPState V E W) (k : ℕ) (i : V) :
    TimeM ℕ (List (ReducedArc V W)) :=
  ord.foldlM (buildLayeredAdjStep G layer e0Table stX stY k i) []

/-- Build the full reduced CSP adjacency list `outAdj' : V → List (ReducedArc V W)` for `G'`
(`main.tex`, lines 197–211). -/
def buildLayeredReducedAdj (G : Multidigraph V E) (outAdj : V → List E) (ord : List V)
    (layer : V → ℕ) (C cBar : E → W) (e0Table : V → V → WithTop W) (k : ℕ) :
    TimeM ℕ (V → List (ReducedArc V W)) :=
  ord.foldlM (fun adj' i =>
    let stX := spDAGParent G outAdj ord C i
    let stY := spDAGParent G outAdj ord cBar i
    let arcs := buildLayeredAdjFrom G ord layer e0Table stX.ret stY.ret k i
    ⟨fun u => if u = i then arcs.ret else adj' u, 1 + stX.time + stY.time + arcs.time⟩)
    (fun _ => [])

/-- **Complete Theorem 1 Solver (`solveRecSPLayered`)**: solves `Rec SP` with `Φ(X, k)` in a
layered multidigraph by building the reduced CSP instance `G'` and running `cspDAG`. -/
def solveRecSPLayered (G : Multidigraph V E) (vs : List V) (outAdj : V → List E)
    (layer : V → ℕ) (C cBar : E → W) (s t : V) (k : ℕ) : TimeM ℕ (WithTop W) :=
  let ord := topologicalSortDAG G vs outAdj
  let e0Table := buildMinEdgeTable G vs outAdj C cBar
  let outAdj' := buildLayeredReducedAdj G outAdj ord.ret layer C cBar e0Table.ret k
  let dp := cspDAG (adjListGraph outAdj'.ret) (adjListOutAdj outAdj'.ret) ord.ret
    (adjListCost outAdj'.ret) (adjListTime outAdj'.ret) s k
  ⟨dp.ret t k, ord.time + e0Table.time + outAdj'.time + dp.time⟩

/-! #### Structural properties and operation bounds of `buildLayeredReducedAdj` -/

omit [DecidableEq V] [LinearOrder W] [IsOrderedAddMonoid W] in
private theorem buildLayeredAdjFrom_time_and_length (G : Multidigraph V E) (ord : List V)
    (layer : V → ℕ) (e0Table : V → V → WithTop W) (stX stY : SPState V E W) (k : ℕ) (i : V) :
    (buildLayeredAdjFrom G ord layer e0Table stX stY k i).time ≤ ord.length * (k + 1) ∧
    (buildLayeredAdjFrom G ord layer e0Table stX stY k i).ret.length ≤ 2 * ord.length := by
  have haux : ∀ (l : List V) (acc : List (ReducedArc V W)),
      let res := l.foldlM (buildLayeredAdjStep G layer e0Table stX stY k i) acc
      res.time ≤ l.length * (k + 1) ∧ res.ret.length ≤ acc.length + 2 * l.length := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp [TimeM.time_pure, TimeM.ret_pure]
    | cons j rest ih =>
      intro acc
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
      have hstep :
          (buildLayeredAdjStep G layer e0Table stX stY k i acc j).time ≤ k + 1 ∧
          (buildLayeredAdjStep G layer e0Table stX stY k i acc j).ret.length ≤ acc.length + 2 := by
        unfold buildLayeredAdjStep
        have hlen1 :
            (match e0Table i j with
              | some w0 => (⟨i, j, w0, 0⟩ : ReducedArc V W) :: acc
              | none => acc).length ≤ acc.length + 1 := by
          cases e0Table i j <;> simp
        by_cases hcond : 1 ≤ layer j - layer i ∧ layer j - layer i ≤ k
        · simp only [hcond, and_self, ↓reduceIte]
          cases stX.dist j with
          | top => dsimp only; omega
          | coe wX =>
            cases stY.dist j with
            | top => dsimp only; omega
            | coe wY =>
              dsimp only [List.length_cons]
              have ht := layeredDiffM_time_le G stX.pred stY.pred (layer j - layer i) j j
              omega
        · simp only [hcond, ↓reduceIte]
          omega
      have h2 := ih (buildLayeredAdjStep G layer e0Table stX stY k i acc j).ret
      constructor
      · have : (rest.length + 1) * (k + 1) = (k + 1) + rest.length * (k + 1) := by ring
        omega
      · omega
  simpa [buildLayeredAdjFrom] using haux ord []

omit [DecidableEq V] in
/-- Specification of the arcs emitted by `buildLayeredAdjFrom`: every arc is either a valid
`e^{(0)}` arc or a valid `e^{(1)}` arc, and conversely every eligible `e^{(0)}` or `e^{(1)}` arc
is included. -/
private theorem buildLayeredAdjFrom_spec {G : Multidigraph V E} {layer : V → ℕ}
    (hL : G.IsLayered layer) {ord : List V} (hord : IsTopoOrder G ord)
    {C cBar : E → W} {e0Table : V → V → WithTop W} {stX stY : SPState V E W} {i : V}
    (he0 : ∀ u v, IsMinCost { w : W | ∃ e : E, G.src e = u ∧ G.tgt e = v ∧ C e + cBar e = w }
      (e0Table u v))
    (hsX : SPStateSound G C i stX) (hminX : ∀ v, G.IsMinSPCost C i v (stX.dist v))
    (hsY : SPStateSound G cBar i stY) (hminY : ∀ v, G.IsMinSPCost cBar i v (stY.dist v))
    (k : ℕ) :
    let arcs := (buildLayeredAdjFrom G ord layer e0Table stX stY k i).ret
    (∀ a ∈ arcs,
      a.src = i ∧
      Relation.TransGen G.toDigraph.Adj i a.tgt ∧
      ∃ X Y, G.IsDipath i a.tgt X ∧ G.IsDipath i a.tgt Y ∧
        Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = a.cost ∧
        Multidigraph.recoveryDiff X Y = a.time) ∧
    (∀ (e : E), G.src e = i →
      ∃ a ∈ arcs, a.tgt = G.tgt e ∧ a.time = 0 ∧ a.cost ≤ C e + cBar e) ∧
    (∀ (j : V) (X Y : List E), G.IsDipath i j X → G.IsDipath i j Y →
      1 ≤ layer j - layer i → layer j - layer i ≤ k →
      ∃ a ∈ arcs, a.tgt = j ∧
        a.cost ≤ Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ∧
        a.time ≤ layer j - layer i) := by
  classical
  -- Characterize exact membership in the list built by `foldlM`.
  have hmem_fold : ∀ (l : List V) (acc : List (ReducedArc V W)) (a : ReducedArc V W),
      a ∈ (l.foldlM (buildLayeredAdjStep G layer e0Table stX stY k i) acc).ret ↔
      a ∈ acc ∨ ∃ j ∈ l,
        (∃ w0 : W, e0Table i j = (w0 : WithTop W) ∧ a = ⟨i, j, w0, 0⟩) ∨
        (1 ≤ layer j - layer i ∧ layer j - layer i ≤ k ∧
          ∃ (wX wY : W), stX.dist j = (wX : WithTop W) ∧ stY.dist j = (wY : WithTop W) ∧
            a = ⟨i, j, wX + wY,
              (layeredDiffM G stX.pred stY.pred (layer j - layer i) j j).ret⟩) := by
    intro l
    induction l with
    | nil =>
      intro acc a
      simp [TimeM.ret_pure]
    | cons j rest ih =>
      intro acc a
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rw [ih]
      have hstep_mem :
          a ∈ (buildLayeredAdjStep G layer e0Table stX stY k i acc j).ret ↔
          a ∈ acc ∨
            (∃ w0 : W, e0Table i j = (w0 : WithTop W) ∧ a = ⟨i, j, w0, 0⟩) ∨
            (1 ≤ layer j - layer i ∧ layer j - layer i ≤ k ∧
              ∃ (wX wY : W), stX.dist j = (wX : WithTop W) ∧ stY.dist j = (wY : WithTop W) ∧
                a = ⟨i, j, wX + wY,
                  (layeredDiffM G stX.pred stY.pred (layer j - layer i) j j).ret⟩) := by
        unfold buildLayeredAdjStep
        have hacc₁ : ∀ b,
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
        by_cases hcond : 1 ≤ layer j - layer i ∧ layer j - layer i ≤ k
        · simp only [hcond, and_self, ↓reduceIte]
          cases hdX : stX.dist j with
          | top =>
            simpa using hacc₁ a
          | coe wX =>
            cases hdY : stY.dist j with
            | top =>
              simpa using hacc₁ a
            | coe wY =>
              simp only [List.mem_cons, WithTop.coe_inj, true_and]
              rw [hacc₁]
              constructor
              · rintro (rfl | h | h)
                · exact Or.inr (Or.inr ⟨wX, wY, rfl, rfl, rfl⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · rintro (h | h | ⟨wX', wY', rfl, rfl, rfl⟩)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
                · exact Or.inl rfl
        · simp only [hcond, ↓reduceIte]
          rw [hacc₁]
          exact ⟨fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)),
            fun h => h.elim Or.inl (fun h => h.elim Or.inr
              (fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ hcond))⟩
      rw [hstep_mem]
      constructor
      · rintro ((hacc | he0' | he1') | ⟨j', hj', h⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨j, List.mem_cons_self, Or.inl he0'⟩
        · exact Or.inr ⟨j, List.mem_cons_self, Or.inr he1'⟩
        · exact Or.inr ⟨j', List.mem_cons_of_mem j hj', h⟩
      · rintro (hacc | ⟨j', hj', h⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hj' with rfl | hrest
          · rcases h with he0' | he1'
            · exact Or.inl (Or.inr (Or.inl he0'))
            · exact Or.inl (Or.inr (Or.inr he1'))
          · exact Or.inr ⟨j', hrest, h⟩
  have hmem : ∀ a, a ∈ (buildLayeredAdjFrom G ord layer e0Table stX stY k i).ret ↔
      ∃ j : V,
        (∃ w0 : W, e0Table i j = (w0 : WithTop W) ∧ a = ⟨i, j, w0, 0⟩) ∨
        (1 ≤ layer j - layer i ∧ layer j - layer i ≤ k ∧
          ∃ (wX wY : W), stX.dist j = (wX : WithTop W) ∧ stY.dist j = (wY : WithTop W) ∧
            a = ⟨i, j, wX + wY,
              (layeredDiffM G stX.pred stY.pred (layer j - layer i) j j).ret⟩) := by
    intro a
    rw [buildLayeredAdjFrom, hmem_fold]
    simp only [List.not_mem_nil, false_or]
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, hord.mem j, h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, ⟨w0, hw0, rfl⟩ | ⟨hge1, _, wX, wY, hwX, hwY, rfl⟩⟩ := (hmem a).mp ha
    · obtain ⟨e, hsrc, htgt, hcost⟩ := ((isMinCost_iff).mp (he0 i j)).2 w0 hw0
      refine ⟨rfl, Relation.TransGen.single ((G.toDigraph_adj).mpr ⟨e, hsrc, htgt⟩),
        [e], [e], hsrc ▸ htgt ▸ hL.isAcyclic.isDipath_singleton e,
        hsrc ▸ htgt ▸ hL.isAcyclic.isDipath_singleton e, ?_, by simp⟩
      simp [hcost]
    · obtain ⟨qX0, hqX0, _⟩ := hsX.realizable j wX hwX
      have hlayer : layer j = layer i + (layer j - layer i) := by
        have := hL.layer_end hqX0
        omega
      obtain ⟨hdpX, hcostX⟩ :=
        hL.reconstructPath_spec hsX (layer j - layer i) j wX hwX hlayer
      obtain ⟨hdpY, hcostY⟩ :=
        hL.reconstructPath_spec hsY (layer j - layer i) j wY hwY hlayer
      have hneX : reconstructPath G stX.pred i (layer j - layer i) j ≠ [] := by
        intro hnil
        have := hL.layer_end hdpX
        simp [hnil] at this
        omega
      have hdiff := hL.layeredDiffM_ret hsX hsY (layer j - layer i) j j wX wY hwX hwY hlayer hlayer
      exact ⟨rfl, hdpX.isArcWalk.transGen_of_ne_nil hneX,
        reconstructPath G stX.pred i (layer j - layer i) j,
        reconstructPath G stY.pred i (layer j - layer i) j,
        hdpX, hdpY, by rw [hcostX, hcostY], hdiff.symm⟩
  · intro e hsrc
    have hle : e0Table i (G.tgt e) ≤ ((C e + cBar e : W) : WithTop W) :=
      ((isMinCost_iff).mp (he0 i (G.tgt e))).1 (C e + cBar e) ⟨e, hsrc, rfl, rfl⟩
    cases he0_eq : e0Table i (G.tgt e) with
    | top =>
      rw [he0_eq] at hle
      exact absurd hle (by simp)
    | coe w0 =>
      rw [he0_eq] at hle
      exact ⟨⟨i, G.tgt e, w0, 0⟩, (hmem _).mpr ⟨G.tgt e, Or.inl ⟨w0, he0_eq, rfl⟩⟩,
        rfl, rfl, WithTop.coe_le_coe.mp hle⟩
  · intro j X Y hX hY hge1 hlek
    have hleX : stX.dist j ≤ ((Multidigraph.pathCost C X : W) : WithTop W) :=
      ((G.isMinSPCost_iff C i j _).mp (hminX j)).1 X hX
    have hleY : stY.dist j ≤ ((Multidigraph.pathCost cBar Y : W) : WithTop W) :=
      ((G.isMinSPCost_iff cBar i j _).mp (hminY j)).1 Y hY
    cases hdX : stX.dist j with
    | top => rw [hdX] at hleX; exact absurd hleX (by simp)
    | coe wX =>
      cases hdY : stY.dist j with
      | top => rw [hdY] at hleY; exact absurd hleY (by simp)
      | coe wY =>
        rw [hdX] at hleX
        rw [hdY] at hleY
        have hlayer : layer j = layer i + (layer j - layer i) := by
          have := hL.layer_end hX
          omega
        obtain ⟨hdpY, _⟩ := hL.reconstructPath_spec hsY (layer j - layer i) j wY hdY hlayer
        have hdiff :=
          hL.layeredDiffM_ret hsX hsY (layer j - layer i) j j wX wY hdX hdY hlayer hlayer
        have ht_le : (layeredDiffM G stX.pred stY.pred (layer j - layer i) j j).ret ≤
            layer j - layer i := by
          rw [hdiff]
          calc Multidigraph.recoveryDiff _ _
              ≤ (reconstructPath G stY.pred i (layer j - layer i) j).length :=
                Multidigraph.recoveryDiff_le_length _ _
            _ = layer j - layer i := hL.length_eq_sub_layer hdpY
        refine ⟨⟨i, j, wX + wY, (layeredDiffM G stX.pred stY.pred (layer j - layer i) j j).ret⟩,
          (hmem _).mpr ⟨j, Or.inr ⟨hge1, hlek, wX, wY, hdX, hdY, rfl⟩⟩, rfl, ?_, ht_le⟩
        exact add_le_add (WithTop.coe_le_coe.mp hleX) (WithTop.coe_le_coe.mp hleY)

omit [DecidableEq V] in
/-- **Exact decision equivalence for layered multidigraphs (`main.tex`, lines 212–216)**:
`Rec SP` in `G` admits a solution of cost `≤ ub` if and only if `CSP` in `G'` with time limit `k`
admits a solution of cost `≤ ub`. -/
theorem layered_reduction_iff {G : Multidigraph V E} {layer : V → ℕ} (hL : G.IsLayered layer)
    {C cBar : E → W} {k : ℕ} {outAdj' : V → List (ReducedArc V W)}
    (hsound : ∀ u, ∀ a ∈ outAdj' u,
      a.src = u ∧
      Relation.TransGen G.toDigraph.Adj u a.tgt ∧
      ∃ X Y, G.IsDipath u a.tgt X ∧ G.IsDipath u a.tgt Y ∧
        Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = a.cost ∧
        Multidigraph.recoveryDiff X Y = a.time)
    (he0 : ∀ e : E, ∃ a ∈ outAdj' (G.src e),
      a.tgt = G.tgt e ∧ a.time = 0 ∧ a.cost ≤ C e + cBar e)
    (he1 : ∀ u v (X Y : List E), G.IsDipath u v X → G.IsDipath u v Y →
      1 ≤ layer v - layer u → layer v - layer u ≤ k →
      ∃ a ∈ outAdj' u, a.tgt = v ∧
        a.cost ≤ Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ∧
        a.time ≤ layer v - layer u)
    (s t : V) (ub : W) :
    (∃ X Y, G.IsDipath s t X ∧ G.InNeighborhood s t X k Y ∧
      Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ≤ ub) ↔
    (∃ π, (adjListGraph outAdj').IsCSPFeasible (adjListTime outAdj') s t k π ∧
      Multidigraph.pathCost (adjListCost outAdj') π ≤ ub) := by
  have hacyc : G.IsAcyclic := hL.isAcyclic
  have hacyc' : (adjListGraph outAdj').IsAcyclic := by
    rw [(adjListGraph outAdj').isAcyclic_iff]
    refine Relation.acyclic_of_rank (f := layer) fun u v huv => ?_
    obtain ⟨a, rfl, rfl⟩ := ((adjListGraph outAdj').toDigraph_adj).mp huv
    have hmem : adjListArcVal outAdj' a ∈ outAdj' a.1 := adjListArcVal_mem outAdj' a
    obtain ⟨_, htr, X, _, hX, _, _, _⟩ := hsound a.1 _ hmem
    have hne : X ≠ [] := by
      intro hnil
      exact hacyc.irrefl a.1 ((hX.2.2.2.1 hnil) ▸ htr)
    have hlen : 0 < X.length := List.length_pos_of_ne_nil hne
    have hly := hL.layer_end hX
    rw [adjListGraph_src, adjListGraph_tgt]
    omega
  constructor
  · -- Forward direction: decompose `(X, Y)` via `exists_segment_decomp`.
    rintro ⟨X, Y, hX, hY, hcost_le⟩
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
    -- Build the reduced CSP path `π` segment by segment.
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
        obtain ⟨_, hdpX, hdpY, _, hyne, hsh_t, _⟩ := hprop seg hmem_seg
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
          intro hnil'
          subst hnil'
          exact hlt' seg rfl
        have hrest_lt : ∀ s' ∈ rest.getLast?, s'.v = b := by
          rcases rest with _ | ⟨seg2, rest2⟩
          · simp
          · intro s' hs'
            exact hlt' s' (by simpa using hs')
        obtain ⟨πrest, hwalk_rest, hcost_rest, htime_rest⟩ := ih seg.v b hrest_ch hrest_hd
          hrest_nil hrest_lt (fun s' hs' => hsub s' (List.mem_cons_of_mem seg hs'))
        -- Pick the single arc in `G'` for `seg`.
        have harc : ∃ e' : AdjListArc outAdj',
            (adjListGraph outAdj').src e' = a ∧
            (adjListGraph outAdj').tgt e' = seg.v ∧
            adjListCost outAdj' e' ≤
              Multidigraph.pathCost C seg.xSeg + Multidigraph.pathCost cBar seg.ySeg ∧
            adjListTime outAdj' e' ≤ if seg.shared then 0 else seg.ySeg.length := by
          cases hsh : seg.shared
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hly_eq : seg.ySeg.length = layer seg.v - layer seg.u :=
              hL.length_eq_sub_layer hdpY
            have hge1 : 1 ≤ layer seg.v - layer seg.u := by
              have := List.length_pos_of_ne_nil hyne
              omega
            have hlek : layer seg.v - layer seg.u ≤ k := by
              have hle_sum : seg.ySeg.length ≤
                  (segs.map fun s => if s.shared then 0 else s.ySeg.length).sum := by
                have hmem_val : seg.ySeg.length ∈
                    segs.map (fun s => if s.shared then 0 else s.ySeg.length) :=
                  List.mem_map.mpr ⟨seg, hmem_seg, by simp [hsh]⟩
                exact List.le_sum_of_mem hmem_val
              omega
            obtain ⟨ra, hra_mem, hra_tgt, hra_cost, hra_time⟩ :=
              he1 seg.u seg.v seg.xSeg seg.ySeg hdpX hdpY hge1 hlek
            obtain ⟨e', hsrc', htgt', hcost', htime'⟩ := exists_adjListArc_of_mem hra_mem
            exact ⟨e', hsrc'.trans hsegu, htgt'.trans hra_tgt, hcost' ▸ hra_cost,
              by omega⟩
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
  · -- Backward direction: expand each arc of `π` into `(X_a, Y_a)` and concatenate.
    rintro ⟨π, hfeas, hcostπ⟩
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

/-- **Theorem 1 (Exact Optimality & Operation Bound, `main.tex`, lines 183–187)**:
`solveRecSPLayered` computes the exact optimal value of `Rec SP` with `Φ(X, k)` in any finite
layered multidigraph `G = (V, A)`, executing at most
`2·|A|·|V| + 3·|V|^2·k + 5·|V|^2 + 4·|V| + 2·|A|` elementary operations (`O(|A||V| + |V|^2 k)`). -/
theorem theorem_layered_recSP [Fintype V] [Fintype E]
    {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) {layer : V → ℕ} (hL : G.IsLayered layer)
    (C cBar : E → W) (s t : V) (k : ℕ) :
    G.IsMinRecSPCost C cBar s t k (solveRecSPLayered G vs outAdj layer C cBar s t k).ret ∧
    (solveRecSPLayered G vs outAdj layer C cBar s t k).time ≤
      2 * Fintype.card E * Fintype.card V +
      3 * Fintype.card V ^ 2 * k +
      5 * Fintype.card V ^ 2 +
      4 * Fintype.card V +
      2 * Fintype.card E := by
  have hacyc : G.IsAcyclic := hL.isAcyclic
  set ord := (topologicalSortDAG G vs outAdj).ret
  have hord : IsTopoOrder G ord := isTopoOrder_topologicalSortDAG hrep hacyc
  have hord_len : ord.length = Fintype.card V := by
    have huniv : ord.toFinset = Finset.univ := by ext v; simp [hord.mem v]
    rw [← List.toFinset_card_of_nodup hord.nodup, huniv, Finset.card_univ]
  set e0Table := (buildMinEdgeTable G vs outAdj C cBar).ret
  have he0 : ∀ u v, IsMinCost { w : W | ∃ e : E, G.src e = u ∧ G.tgt e = v ∧ C e + cBar e = w }
      (e0Table u v) := buildMinEdgeTable_correct hrep C cBar
  -- Characterize `buildLayeredReducedAdj` output, length bound, and time bound.
  have hbuild_fold : ∀ (l : List V) (adj0 : V → List (ReducedArc V W)),
      l.Nodup →
      let res : TimeM ℕ (V → List (ReducedArc V W)) := l.foldlM (fun adj' i =>
        let stX := spDAGParent G outAdj ord C i
        let stY := spDAGParent G outAdj ord cBar i
        let arcs := buildLayeredAdjFrom G ord layer e0Table stX.ret stY.ret k i
        ⟨fun u => if u = i then arcs.ret else adj' u, 1 + stX.time + stY.time + arcs.time⟩) adj0
      (∀ u, res.ret u =
        if u ∈ l then
          (buildLayeredAdjFrom G ord layer e0Table
            (spDAGParent G outAdj ord C u).ret
            (spDAGParent G outAdj ord cBar u).ret k u).ret
        else adj0 u) ∧
      res.time ≤ l.length * (1 + 2 * (Fintype.card V + Fintype.card E) +
        Fintype.card V * (k + 1)) := by
    intro l
    induction l with
    | nil =>
      intro adj0 _
      simp [TimeM.ret_pure, TimeM.time_pure]
    | cons i rest ih =>
      intro adj0 hnd
      rw [List.nodup_cons] at hnd
      have hstX_t := spDAGParent_time hrep hord C i
      have hstY_t := spDAGParent_time hrep hord cBar i
      have hfrom := buildLayeredAdjFrom_time_and_length G ord layer e0Table
        (spDAGParent G outAdj ord C i).ret (spDAGParent G outAdj ord cBar i).ret k i
      have h2 := ih (fun u => if u = i then
        (buildLayeredAdjFrom G ord layer e0Table
          (spDAGParent G outAdj ord C i).ret
          (spDAGParent G outAdj ord cBar i).ret k i).ret else adj0 u) hnd.2
      simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.time_bind, List.length_cons]
      refine ⟨fun u => ?_, ?_⟩
      · rw [h2.1 u]
        by_cases hur : u ∈ rest
        · simp [hur]
        · simp only [hur, ↓reduceIte, List.mem_cons, or_false]
          by_cases hui : u = i
          · subst hui; simp
          · simp [hui]
      · have hmul : (rest.length + 1) * (1 + 2 * (Fintype.card V + Fintype.card E) +
            Fintype.card V * (k + 1)) =
            (1 + 2 * (Fintype.card V + Fintype.card E) + Fintype.card V * (k + 1)) +
            rest.length * (1 + 2 * (Fintype.card V + Fintype.card E) +
              Fintype.card V * (k + 1)) := by ring
        have hfrom_t : (buildLayeredAdjFrom G ord layer e0Table
            (spDAGParent G outAdj ord C i).ret (spDAGParent G outAdj ord cBar i).ret k i).time ≤
            Fintype.card V * (k + 1) := hord_len ▸ hfrom.1
        dsimp only at h2
        omega
  have hbuild := hbuild_fold ord (fun _ => []) hord.nodup
  set outAdj' := (buildLayeredReducedAdj G outAdj ord layer C cBar e0Table k).ret
  have houtAdj'_eq : ∀ u, outAdj' u =
      (buildLayeredAdjFrom G ord layer e0Table
        (spDAGParent G outAdj ord C u).ret
        (spDAGParent G outAdj ord cBar u).ret k u).ret := by
    intro u
    simpa [outAdj', buildLayeredReducedAdj, hord.mem u] using hbuild.1 u
  have hspec_u : ∀ u,
      (∀ a ∈ outAdj' u,
        a.src = u ∧
        Relation.TransGen G.toDigraph.Adj u a.tgt ∧
        ∃ X Y, G.IsDipath u a.tgt X ∧ G.IsDipath u a.tgt Y ∧
          Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = a.cost ∧
          Multidigraph.recoveryDiff X Y = a.time) ∧
      (∀ e : E, G.src e = u →
        ∃ a ∈ outAdj' u, a.tgt = G.tgt e ∧ a.time = 0 ∧ a.cost ≤ C e + cBar e) ∧
      (∀ v (X Y : List E), G.IsDipath u v X → G.IsDipath u v Y →
        1 ≤ layer v - layer u → layer v - layer u ≤ k →
        ∃ a ∈ outAdj' u, a.tgt = v ∧
          a.cost ≤ Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y ∧
          a.time ≤ layer v - layer u) := by
    intro u
    rw [houtAdj'_eq u]
    have hspX := spDAGParent_correct hrep hord C u
    have hspY := spDAGParent_correct hrep hord cBar u
    exact buildLayeredAdjFrom_spec hL hord he0 hspX.1 hspX.2 hspY.1 hspY.2 k
  have hord' : IsTopoOrder (adjListGraph outAdj') ord :=
    isTopoOrder_adjListGraph hord outAdj' fun u a ha => (hspec_u u).1 a ha |>.2.1
  have hrep' : IsAdjRep (adjListGraph outAdj') vs (adjListOutAdj outAdj') :=
    isAdjRep_adjListGraph hrep.vs_nodup hrep.vs_mem outAdj'
  constructor
  · -- Correctness via `cspDAG_correct` + `layered_reduction_iff` + `isMinCost_iff_of_forall_le`.
    have hcsp := cspDAG_correct hrep' hord' (adjListCost outAdj') (adjListTime outAdj') s k t le_rfl
    have hequiv : ∀ ub : W,
        (∃ z ∈ G.recSPCostSet C cBar s t k, z ≤ ub) ↔
        ∃ z ∈ (adjListGraph outAdj').cspCostSet (adjListCost outAdj') (adjListTime outAdj')
          s t k, z ≤ ub := by
      intro ub
      have hiff := layered_reduction_iff (C := C) (cBar := cBar) (k := k) hL
        (fun u a ha => (hspec_u u).1 a ha)
        (fun e => (hspec_u (G.src e)).2.1 e rfl)
        (fun u v X Y hX hY h1 h2 => (hspec_u u).2.2 v X Y hX hY h1 h2) s t ub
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
    have hret : (solveRecSPLayered G vs outAdj layer C cBar s t k).ret =
        (cspDAG (adjListGraph outAdj') (adjListOutAdj outAdj') ord
          (adjListCost outAdj') (adjListTime outAdj') s k).ret t k := rfl
    rw [hret, G.isMinRecSPCost_iff_isMinCost]
    exact (isMinCost_iff_of_forall_le hequiv).mpr
      (((adjListGraph outAdj').isMinCSPCost_iff_isMinCost _ _ s t k _).mp hcsp)
  · -- Time bound.
    have hcard' : Fintype.card (AdjListArc outAdj') ≤ 2 * Fintype.card V ^ 2 := by
      rw [card_adjListArc]
      have hlen_u : ∀ u : V, (outAdj' u).length ≤ 2 * Fintype.card V := by
        intro u
        rw [houtAdj'_eq u, ← hord_len]
        exact (buildLayeredAdjFrom_time_and_length G ord layer e0Table _ _ k u).2
      calc ∑ u : V, (outAdj' u).length
          ≤ ∑ _u : V, (2 * Fintype.card V) := Finset.sum_le_sum fun u _ => hlen_u u
        _ = Fintype.card V * (2 * Fintype.card V) := by simp
        _ = 2 * Fintype.card V ^ 2 := by ring
    have ht_topo := topologicalSortDAG_time_le hrep
    have ht_e0 := buildMinEdgeTable_time hrep C cBar
    have ht_build :
        (buildLayeredReducedAdj G outAdj ord layer C cBar e0Table k).time ≤
          Fintype.card V * (1 + 2 * (Fintype.card V + Fintype.card E) +
            Fintype.card V * (k + 1)) := by
      simpa [buildLayeredReducedAdj, hord_len] using hbuild.2
    have ht_csp := cspDAG_time hrep' hord' (adjListCost outAdj') (adjListTime outAdj') s k
    have ht_csp_le : (cspDAG (adjListGraph outAdj') (adjListOutAdj outAdj') ord
        (adjListCost outAdj') (adjListTime outAdj') s k).time ≤
        Fintype.card V + 2 * Fintype.card V ^ 2 * (k + 1) := by
      rw [ht_csp]
      have := Nat.mul_le_mul_right (k + 1) hcard'
      omega
    have htotal : (solveRecSPLayered G vs outAdj layer C cBar s t k).time =
        (topologicalSortDAG G vs outAdj).time +
        (buildMinEdgeTable G vs outAdj C cBar).time +
        (buildLayeredReducedAdj G outAdj ord layer C cBar e0Table k).time +
        (cspDAG (adjListGraph outAdj') (adjListOutAdj outAdj') ord
          (adjListCost outAdj') (adjListTime outAdj') s k).time := rfl
    rw [htotal]
    have hexpand_bound :
        Fintype.card V * (1 + 2 * (Fintype.card V + Fintype.card E) +
          Fintype.card V * (k + 1)) +
        (Fintype.card V + 2 * Fintype.card V ^ 2 * (k + 1)) +
        (Fintype.card V + Fintype.card E) +
        (Fintype.card V + Fintype.card E) =
        2 * Fintype.card E * Fintype.card V +
        3 * Fintype.card V ^ 2 * k +
        5 * Fintype.card V ^ 2 +
        4 * Fintype.card V +
        2 * Fintype.card E := by ring
    omega

/-- A bundled finite layered `Rec SP` instance over `W` for stating the uniform asymptotic
`Cslib.CostIsBigO` complexity bound of Theorem 1. -/
structure LayeredRecSPInput (W : Type*) where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Number of arcs `|A|`. -/
  numArcs : ℕ
  /-- Underlying layered multidigraph on `Fin numVertices` and `Fin numArcs`. -/
  graph : Multidigraph (Fin numVertices) (Fin numArcs)
  /-- Vertex enumeration list. -/
  vs : List (Fin numVertices)
  /-- Outgoing adjacency lists. -/
  outAdj : Fin numVertices → List (Fin numArcs)
  /-- Faithfulness of `(vs, outAdj)`. -/
  isAdjRep : IsAdjRep graph vs outAdj
  /-- Layer assignment `V → ℕ`. -/
  layer : Fin numVertices → ℕ
  /-- Layering invariant (`layer (tgt e) = layer (src e) + 1`). -/
  isLayered : graph.IsLayered layer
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

/-- **Theorem 1 (`\label{tred}`, Asymptotic `Cslib.CostIsBigO` bound)**: `solveRecSPLayered`
solves `Rec SP` with `Φ(X, k)` in a layered multidigraph `G = (V, A)` in
`O(|A||V| + |V|^2 k)` elementary operations. -/
theorem theorem_layered_recSP_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ => ((p.1 * p.2.1 + p.2.1 ^ 2 * p.2.2 : ℕ) : ℝ))
      (fun I : LayeredRecSPInput W => (I.numArcs, I.numVertices, I.k))
      (fun I : LayeredRecSPInput W =>
        (solveRecSPLayered I.graph I.vs I.outAdj I.layer I.costC I.costCBar
          I.srcNode I.tgtNode I.k).time) := by
  let F : ℕ × ℕ × ℕ → ℕ :=
    fun p => 2 * p.1 * p.2.1 + 3 * p.2.1 ^ 2 * p.2.2 + 5 * p.2.1 ^ 2 + 4 * p.2.1 + 2 * p.1
  refine Cslib.CostIsBigO.of_le_nat (F := F) ?_ ?_ ?_
  · intro p q hpq
    obtain ⟨hm, hn, hk⟩ := hpq
    dsimp only [F]
    have h1 : p.1 * p.2.1 ≤ q.1 * q.2.1 := Nat.mul_le_mul hm hn
    have h2 : p.2.1 ^ 2 ≤ q.2.1 ^ 2 := Nat.pow_le_pow_left hn 2
    have h3 : p.2.1 ^ 2 * p.2.2 ≤ q.2.1 ^ 2 * q.2.2 := Nat.mul_le_mul h2 hk
    nlinarith
  · refine Asymptotics.IsBigO.of_bound 14 ?_
    filter_upwards [Filter.eventually_ge_atTop (1, 1, 1)] with p hp
    obtain ⟨hm, hn, hk⟩ := hp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hm' : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hm
    have hn' : (1 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast hn
    have hk' : (1 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hk
    have hsq : (p.2.1 : ℝ) ≤ (p.2.1 : ℝ) ^ 2 := by nlinarith
    dsimp only [F]
    push_cast
    nlinarith
  · intro I
    have h := (theorem_layered_recSP I.isAdjRep I.isLayered I.costC I.costCBar
      I.srcNode I.tgtNode I.k).2
    simpa [F] using h

end LayeredReduction

/-- **Corollary (Theorem 1 for `Rob Rec SP`, `main.tex`, Sections 2 & 2.1)**: under interval
uncertainty `U` with `0 ≤ delta e`, `solveRecSPLayered` with `cBar = upperScenario cHat delta`
solves `Rob Rec SP` in any finite layered multidigraph in `O(|A||V| + |V|^2 k)` operations. -/
theorem theorem_layered_robRecSP {V E : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) {layer : V → ℕ} (hL : G.IsLayered layer)
    (C cHat : E → ℝ) {delta : E → ℝ} (hdelta : ∀ e, 0 ≤ delta e) (s t : V) (k : ℕ) :
    let res := solveRecSPLayered G vs outAdj layer C (Multidigraph.upperScenario cHat delta) s t k
    G.IsMinRobRecSPCost C cHat delta s t k res.ret ∧
    res.time ≤
      2 * Fintype.card E * Fintype.card V +
      3 * Fintype.card V ^ 2 * k +
      5 * Fintype.card V ^ 2 +
      4 * Fintype.card V +
      2 * Fintype.card E := by
  have h := theorem_layered_recSP hrep hL C (Multidigraph.upperScenario cHat delta) s t k
  exact ⟨(G.isMinRobRecSPCost_iff_isMinRecSPCost C hdelta s t k _).mpr h.1, h.2⟩

end Papers.arxiv_2309_02816
