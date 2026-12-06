module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.ProductUnion
public import Papers.arxiv_2308_00434.ProductUnionRouting
public import Papers.arxiv_2308_00434.Continuity

/-!
# Section 5 Examples, Braess Wheatstone Network, Remarks 24 and 28, and Theorem 27

This module formalizes the concrete network examples, equilibrium characterizations, structural
non-product-union results, and routing condition separations from Section 2 (Example 4 / Figure 2)
and Section 5 of Roberto Cominetti, Valerio Dose, and Marco Scarsini,
*"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.braessCRG`, `Papers.arxiv_2308_00434.braessGame`,
  `Papers.arxiv_2308_00434.mem_braessCRG_routes_iff_isDirectedPath`,
  `Papers.arxiv_2308_00434.braessGame_isWardropEquilibrium_low`,
  `Papers.arxiv_2308_00434.braessGame_isWardropEquilibrium_mid`,
  `Papers.arxiv_2308_00434.braessGame_isWardropEquilibrium_high`,
  `Papers.arxiv_2308_00434.braessGame_eqLoad_edge_two_low`,
  `Papers.arxiv_2308_00434.braessGame_eqLoad_edge_two_mid`,
  `Papers.arxiv_2308_00434.braessGame_eqLoad_edge_two_high`,
  `Papers.arxiv_2308_00434.braessGame_not_hasMES`:
  the classical Wheatstone (Braess) network, unconstrained path completeness, complete Wardrop
  equilibrium flow and load regimes across `[0, 1]`, `[1, 2]`, and `[2, ∞)`, and failure of MES.
- `Papers.arxiv_2308_00434.fiskEmbeddedCRG`,
  `Papers.arxiv_2308_00434.fiskEmbeddedCRG_isCommonOD`,
  `Papers.arxiv_2308_00434.fiskEmbeddedCRG_isSeriesParallelGraph`,
  `Papers.arxiv_2308_00434.fiskEmbeddedCRG_commodity_isSeriesParallelSubgraph`,
  `Papers.arxiv_2308_00434.fiskEmbeddedEquiv`,
  `Papers.arxiv_2308_00434.fiskEmbeddedCRG_eq_of_isEquilibriumLoad`,
  `Papers.arxiv_2308_00434.fiskEmbeddedCRG_not_hasMES`:
  embedding of Fisk's three-commodity network into a common-OD series-parallel constrained
  routing game with unique equilibrium loads and no monotonic equilibrium selection.
- `Papers.arxiv_2308_00434.IsTwoLinkSeriesGame`,
  `Papers.arxiv_2308_00434.IsTwoLinkSeriesGame.exists_strategies_card_eq_two_pow`,
  `Papers.arxiv_2308_00434.IsTwoLinkSeriesGame.not_prime_dvd_strategies_card`,
  `Papers.arxiv_2308_00434.IsTwoLinkSeriesGame.strategies_card_ne_three`:
  power-of-two strategy-set cardinality bound for games built from at-most-two-link singleton
  games via product and union.
- `Papers.arxiv_2308_00434.braessCRG_not_isSeriesParallelGraph`,
  `Papers.arxiv_2308_00434.braessCRG_not_hasFixedVertexSequence`,
  `Papers.arxiv_2308_00434.braessCRG_hasEdgeExchangeClosure`,
  `Papers.arxiv_2308_00434.fiskEmbeddedCRG_not_hasFixedVertexSequence`,
  `Papers.arxiv_2308_00434.fiskEmbeddedCRG_hasEdgeExchangeClosure`:
  independence of the routing conditions on the Braess and embedded Fisk networks.

## Source correspondence

- Section 2, Example 4 / Figure 2: Wheatstone network and equilibrium load
  table across `[0, 1]`, `[1, 2]`, and `[2, ∞)`.
- Section 5: Example 20, Example 21, Remark 24, Remark 28, and Theorem 27.

## Formalization Notes

- Remark 28 states that Braess' classical Wheatstone network satisfies both condition (ii)
  (`HasFixedVertexSequence`) and condition (iii) (`HasEdgeExchangeClosure`) while failing (i)
  (`IsSeriesParallelGraph`). In fact, its three routes visit `[O, v₁, v₂, D]`, `[O, v₁, D]`, and
  `[O, v₂, D]`, so condition (ii) also fails (`braessCRG_not_hasFixedVertexSequence`), while
  condition (iii) holds (`braessCRG_hasEdgeExchangeClosure`) and condition (i) fails
  (`braessCRG_not_isSeriesParallelGraph`).
- Theorem 27 states its routing converse without
  restricting to a single commodity (`|H| = 1`); in the multi-commodity setting (`|H| ≥ 2`) a
  two-commodity common-OD series-parallel game on `chainSPGraph 1` satisfies (i)–(iii) without
  being equivalent to any product-union congestion game.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
open CongestionGame ConstrainedRoutingGame

attribute [local instance] Classical.propDecidable

universe u v

/-! ### Classical Braess Wheatstone Network and Figure 2(b) Equilibrium Table -/

/-- The four-vertex, five-edge directed Wheatstone multigraph with vertices `O = 0`, `v₁ = 1`,
`v₂ = 2`, `D = 3` and directed edges `0 : 0 → 1`, `1 : 0 → 2`, `2 : 1 → 2`, `3 : 1 → 3`,
`4 : 2 → 3`. -/
def braessGraph : DirectedMultigraph (Fin 4) (Fin 5) where
  src e :=
    match e with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 1
    | 4 => 2
  tgt e :=
    match e with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 3
    | 4 => 3

/-- Edge cost functions for the classical Wheatstone network: edges `0` (`O → v₁`) and `4`
(`v₂ → D`) have cost `x`, edges `1` (`O → v₂`) and `3` (`v₁ → D`) have constant cost `1`, and
the vertical bridge edge `2` (`v₁ → v₂`) has cost `0`. -/
def braessCost (e : Fin 5) (x : ℝ) : ℝ :=
  match e with
  | 0 => x
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => x

@[simp] theorem braessCost_zero (x : ℝ) : braessCost 0 x = x := by rfl
@[simp] theorem braessCost_one (x : ℝ) : braessCost 1 x = 1 := by rfl
@[simp] theorem braessCost_two (x : ℝ) : braessCost 2 x = 0 := by rfl
@[simp] theorem braessCost_three (x : ℝ) : braessCost 3 x = 1 := by rfl
@[simp] theorem braessCost_four (x : ℝ) : braessCost 4 x = x := by rfl

/-- The zigzag route `O → v₁ → v₂ → D` (`[0, 2, 4]`) in the Wheatstone network. -/
def braessRouteMid : List (Fin 5) := [0, 2, 4]

/-- The upper two-edge route `O → v₁ → D` (`[0, 3]`) in the Wheatstone network. -/
def braessRouteTop : List (Fin 5) := [0, 3]

/-- The lower two-edge route `O → v₂ → D` (`[1, 4]`) in the Wheatstone network. -/
def braessRouteBot : List (Fin 5) := [1, 4]

private theorem braessRouteMid_isDirectedPath :
    IsDirectedPath braessGraph 0 3 braessRouteMid := by
  rw [isDirectedPath_def]
  exact ⟨IsDirectedWalk.cons 0 [2, 4] rfl rfl
    (IsDirectedWalk.cons 2 [4] rfl rfl
      (IsDirectedWalk.cons 4 [] rfl rfl (IsDirectedWalk.nil 3))),
   by simp [walkVertices_def, braessRouteMid, braessGraph]⟩

private theorem braessRouteTop_isDirectedPath :
    IsDirectedPath braessGraph 0 3 braessRouteTop := by
  rw [isDirectedPath_def]
  exact ⟨IsDirectedWalk.cons 0 [3] rfl rfl
    (IsDirectedWalk.cons 3 [] rfl rfl (IsDirectedWalk.nil 3)),
   by simp [walkVertices_def, braessRouteTop, braessGraph]⟩

private theorem braessRouteBot_isDirectedPath :
    IsDirectedPath braessGraph 0 3 braessRouteBot := by
  rw [isDirectedPath_def]
  exact ⟨IsDirectedWalk.cons 1 [4] rfl rfl
    (IsDirectedWalk.cons 4 [] rfl rfl (IsDirectedWalk.nil 3)),
   by simp [walkVertices_def, braessRouteBot, braessGraph]⟩

/-- The classical single-commodity Braess Wheatstone routing game on `braessGraph` with origin `0`
and destination `3`. -/
def braessCRG : ConstrainedRoutingGame (Fin 4) (Fin 5) Unit where
  graph := braessGraph
  cost := braessCost
  cost_continuousOn e := by
    fin_cases e <;> first | exact continuousOn_id | exact continuousOn_const
  cost_monotoneOn e := by
    fin_cases e <;> intro x _ y _ hxy <;> dsimp [braessCost] <;> linarith
  cost_nonneg e x hx := by
    fin_cases e <;> dsimp [braessCost] <;> linarith
  origin _ := 0
  destination _ := 3
  routes _ := {braessRouteMid, braessRouteTop, braessRouteBot}
  routes_nonempty _ := ⟨braessRouteMid, by simp⟩
  routes_isDirectedPath := by
    rintro ⟨⟩ p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact braessRouteMid_isDirectedPath
    · exact braessRouteTop_isDirectedPath
    · exact braessRouteBot_isDirectedPath
  routes_ne_nil := by
    rintro ⟨⟩ p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [braessRouteMid, braessRouteTop, braessRouteBot]
  routes_toFinset_injOn := by
    rintro ⟨⟩ p₁ hp₁ p₂ hp₂ hfin
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp₁ hp₂
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hfin; decide)

@[simp] theorem braessCRG_graph : braessCRG.graph = braessGraph := by rfl
@[simp] theorem braessCRG_cost : braessCRG.cost = braessCost := by rfl
@[simp] theorem braessCRG_origin (h : Unit) : braessCRG.origin h = 0 := by rfl
@[simp] theorem braessCRG_destination (h : Unit) : braessCRG.destination h = 3 := by rfl
@[simp] theorem braessCRG_routes (h : Unit) :
    braessCRG.routes h = {braessRouteMid, braessRouteTop, braessRouteBot} := by rfl

private theorem braessGraph_not_walk_from_three {e : Fin 5} (hs : braessGraph.src e = 3) :
    False := by
  fin_cases e <;> revert hs <;> decide

private theorem braessGraph_walk_from_two {p : List (Fin 5)}
    (hw : IsDirectedWalk braessGraph 2 3 p) : p = [4] := by
  cases hw with
  | @cons _ b _ e q hs hd hrest =>
    have he4 : e = 4 := by fin_cases e <;> first | rfl | (exfalso; revert hs; decide)
    subst he4
    have hb3 : b = 3 := hd.symm
    subst hb3
    cases hrest with
    | nil _ => rfl
    | cons e' _ hs' _ _ => exact False.elim (braessGraph_not_walk_from_three hs')

/-- The route set of `braessCRG` consists of every simple directed path from `0` to `3` in
`braessGraph`, witnessing that `braessCRG` is an unconstrained single-OD routing game. -/
theorem mem_braessCRG_routes_iff_isDirectedPath (p : List (Fin 5)) :
    p ∈ braessCRG.routes () ↔ IsDirectedPath braessCRG.graph 0 3 p := by
  constructor
  · exact braessCRG.routes_isDirectedPath () p
  · rw [isDirectedPath_def]
    rintro ⟨hw, _⟩
    change IsDirectedWalk braessGraph 0 3 p at hw
    cases hw with
    | @cons _ b₁ _ e₁ q₁ hs₁ hd₁ hw₁ =>
      have he₁ : e₁ = 0 ∨ e₁ = 1 := by
        fin_cases e₁ <;> first | exact Or.inl rfl | exact Or.inr rfl |
          (exfalso; revert hs₁; decide)
      rcases he₁ with rfl | rfl
      · have hb₁ : b₁ = 1 := hd₁.symm
        subst hb₁
        cases hw₁ with
        | @cons _ b₂ _ e₂ q₂ hs₂ hd₂ hw₂ =>
          have he₂ : e₂ = 2 ∨ e₂ = 3 := by
            fin_cases e₂ <;> first | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; revert hs₂; decide)
          rcases he₂ with rfl | rfl
          · have hb₂ : b₂ = 2 := hd₂.symm
            subst hb₂
            rw [braessGraph_walk_from_two hw₂]
            simp [braessRouteMid]
          · have hb₂ : b₂ = 3 := hd₂.symm
            subst hb₂
            cases hw₂ with
            | nil _ => simp [braessRouteTop]
            | cons _ _ hs₃ _ _ => exact False.elim (braessGraph_not_walk_from_three hs₃)
      · have hb₁ : b₁ = 2 := hd₁.symm
        subst hb₁
        rw [braessGraph_walk_from_two hw₁]
        simp [braessRouteBot]

/-- The single-commodity congestion game induced by `braessCRG`. -/
def braessGame : CongestionGame (Fin 5) Unit := braessCRG.toCongestionGame

/-- Strategy set `{0, 2, 4}` corresponding to `braessRouteMid` in `braessGame`. -/
def braessStratMid : Finset (Fin 5) := {0, 2, 4}

/-- Strategy set `{0, 3}` corresponding to `braessRouteTop` in `braessGame`. -/
def braessStratTop : Finset (Fin 5) := {0, 3}

/-- Strategy set `{1, 4}` corresponding to `braessRouteBot` in `braessGame`. -/
def braessStratBot : Finset (Fin 5) := {1, 4}

@[simp] theorem braessGame_cost : braessGame.cost = braessCost := by
  simp [braessGame]

theorem braessGame_strategies (h : Unit) :
    braessGame.strategies h = {braessStratMid, braessStratTop, braessStratBot} := by
  rw [braessGame, toCongestionGame_strategies, braessCRG_routes]
  decide

/-- Single-commodity demand profile `fun _ ↦ r` of total rate `r` on `Unit`. -/
def braessDemand (r : ℝ) : Unit → ℝ := fun _ ↦ r

@[simp] theorem braessDemand_apply (r : ℝ) (h : Unit) : braessDemand r h = r := by rfl

theorem isDemand_braessDemand {r : ℝ} (hr : 0 ≤ r) : IsDemand (braessDemand r) :=
  (isDemand_def _).mpr fun _ ↦ hr

/-- Flow profile on `braessGame` routing `a` units on `braessStratMid`, `b` units on
`braessStratTop`, and `c` units on `braessStratBot`. -/
def braessFlow (a b c : ℝ) : Unit → Finset (Fin 5) → ℝ := fun _ s ↦
  if s = braessStratMid then a
  else if s = braessStratTop then b
  else if s = braessStratBot then c
  else 0

private theorem braessStrat_ne :
    braessStratMid ≠ braessStratTop ∧ braessStratMid ≠ braessStratBot ∧
      braessStratTop ≠ braessStratBot := by
  decide

private theorem fin5_forall {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ e : Fin 5, P e := by
  intro e; fin_cases e
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem braessFlow_isFeasibleFlow {a b c r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = r) :
    braessGame.IsFeasibleFlow (braessDemand r) (braessFlow a b c) := by
  rcases braessStrat_ne with ⟨hMT, hMB, hTB⟩
  rw [braessGame.isFeasibleFlow_def]
  refine ⟨fun _ s ↦ ?_, fun _ s hs ↦ ?_, fun _ ↦ ?_⟩
  · dsimp [braessFlow]; split_ifs <;> linarith
  · rw [braessGame_strategies] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [braessFlow, hs.1, hs.2.1, hs.2.2]
  · rw [braessGame_strategies, Finset.sum_insert (by simp [hMT, hMB]),
      Finset.sum_insert (by simp [hTB]), Finset.sum_singleton]
    simp only [braessFlow, ↓reduceIte, hMT.symm, hMB.symm, hTB.symm, braessDemand_apply]
    linarith

private theorem braessGame_flowLoad_eq (f : Unit → Finset (Fin 5) → ℝ) :
    braessGame.flowLoad f =
      ![f () braessStratMid + f () braessStratTop,
        f () braessStratBot,
        f () braessStratMid,
        f () braessStratTop,
        f () braessStratMid + f () braessStratBot] := by
  rcases braessStrat_ne with ⟨hMT, hMB, hTB⟩
  ext e
  revert e
  refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
    rw [braessGame.flowLoad_def, Fintype.sum_unique, braessGame_strategies,
      Finset.sum_insert (by simp [hMT, hMB]), Finset.sum_insert (by simp [hTB]),
      Finset.sum_singleton] <;>
    (have h0 : (0 : Fin 5) ∈ braessStratMid ∧ (0 : Fin 5) ∈ braessStratTop ∧
        (0 : Fin 5) ∉ braessStratBot := by decide
     have h1 : (1 : Fin 5) ∉ braessStratMid ∧ (1 : Fin 5) ∉ braessStratTop ∧
        (1 : Fin 5) ∈ braessStratBot := by decide
     have h2 : (2 : Fin 5) ∈ braessStratMid ∧ (2 : Fin 5) ∉ braessStratTop ∧
        (2 : Fin 5) ∉ braessStratBot := by decide
     have h3 : (3 : Fin 5) ∉ braessStratMid ∧ (3 : Fin 5) ∈ braessStratTop ∧
        (3 : Fin 5) ∉ braessStratBot := by decide
     have h4 : (4 : Fin 5) ∈ braessStratMid ∧ (4 : Fin 5) ∉ braessStratTop ∧
        (4 : Fin 5) ∈ braessStratBot := by decide
     simp only [h0, h1, h2, h3, h4, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val]
     ring)

private theorem braessFlow_flowLoad (a b c : ℝ) :
    braessGame.flowLoad (braessFlow a b c) = ![a + b, c, a, b, a + c] := by
  rcases braessStrat_ne with ⟨hMT, hMB, hTB⟩
  rw [braessGame_flowLoad_eq]
  simp [braessFlow, hMT.symm, hMB.symm, hTB.symm]

private theorem braessGame_strategyCosts (f : Unit → Finset (Fin 5) → ℝ) :
    braessGame.strategyCost f braessStratMid =
        2 * f () braessStratMid + f () braessStratTop + f () braessStratBot ∧
      braessGame.strategyCost f braessStratTop =
        f () braessStratMid + f () braessStratTop + 1 ∧
      braessGame.strategyCost f braessStratBot =
        f () braessStratMid + f () braessStratBot + 1 := by
  have hm : braessStratMid = ({0, 2, 4} : Finset (Fin 5)) := rfl
  have ht : braessStratTop = ({0, 3} : Finset (Fin 5)) := rfl
  have hb : braessStratBot = ({1, 4} : Finset (Fin 5)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [braessGame.strategyCost_def, braessGame_flowLoad_eq, hm]
    simp [Finset.sum_insert]
    ring
  · rw [braessGame.strategyCost_def, braessGame_flowLoad_eq, ht]
    simp [Finset.sum_insert]
  · rw [braessGame.strategyCost_def, braessGame_flowLoad_eq, hb]
    simp [Finset.sum_insert]
    ring

/-- For demand `r ∈ [0, 1]`, routing all `r` units along `braessStratMid` (`O → v₁ → v₂ → D`) is a
Wardrop equilibrium of `braessGame` inducing edge load `r` on the bridge edge `2`. -/
theorem braessGame_isWardropEquilibrium_low {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    braessGame.IsWardropEquilibrium (braessDemand r) (braessFlow r 0 0) ∧
      braessGame.flowLoad (braessFlow r 0 0) 2 = r := by
  rcases braessStrat_ne with ⟨hMT, hMB, hTB⟩
  refine ⟨?_, by simp [braessFlow_flowLoad]⟩
  rw [braessGame.isWardropEquilibrium_def]
  refine ⟨braessFlow_isFeasibleFlow hr0 le_rfl le_rfl (by ring), ?_⟩
  rintro ⟨⟩ s hs hpos s' hs'
  rcases braessGame_strategyCosts (braessFlow r 0 0) with ⟨hcm, hct, hcb⟩
  have hvals : braessFlow r 0 0 () braessStratMid = r ∧
      braessFlow r 0 0 () braessStratTop = 0 ∧ braessFlow r 0 0 () braessStratBot = 0 := by
    simp [braessFlow, hMT.symm, hMB.symm, hTB.symm]
  rw [braessGame_strategies] at hs hs'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
  rcases hs with rfl | rfl | rfl
  · rcases hs' with rfl | rfl | rfl <;> linarith [hvals.1, hvals.2.1, hvals.2.2]
  · linarith [hvals.2.1]
  · linarith [hvals.2.2]

/-- For demand `r ∈ [1, 2]`, routing `2 - r` units on `braessStratMid` and `r - 1` units each on
`braessStratTop` and `braessStratBot` is a Wardrop equilibrium of `braessGame` inducing bridge
load `2 - r` on edge `2`. -/
theorem braessGame_isWardropEquilibrium_mid {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    braessGame.IsWardropEquilibrium (braessDemand r) (braessFlow (2 - r) (r - 1) (r - 1)) ∧
      braessGame.flowLoad (braessFlow (2 - r) (r - 1) (r - 1)) 2 = 2 - r := by
  rcases braessStrat_ne with ⟨hMT, hMB, hTB⟩
  refine ⟨?_, by simp [braessFlow_flowLoad]⟩
  rw [braessGame.isWardropEquilibrium_def]
  refine ⟨braessFlow_isFeasibleFlow (by linarith) (by linarith) (by linarith) (by ring), ?_⟩
  rintro ⟨⟩ s hs _ s' hs'
  rcases braessGame_strategyCosts (braessFlow (2 - r) (r - 1) (r - 1)) with ⟨hcm, hct, hcb⟩
  have hvals : braessFlow (2 - r) (r - 1) (r - 1) () braessStratMid = 2 - r ∧
      braessFlow (2 - r) (r - 1) (r - 1) () braessStratTop = r - 1 ∧
      braessFlow (2 - r) (r - 1) (r - 1) () braessStratBot = r - 1 := by
    simp [braessFlow, hMT.symm, hMB.symm, hTB.symm]
  rw [braessGame_strategies] at hs hs'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
  rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    linarith [hvals.1, hvals.2.1, hvals.2.2]

/-- For demand `r ≥ 2`, splitting `r / 2` units each along `braessStratTop` and `braessStratBot`
with zero flow on `braessStratMid` is a Wardrop equilibrium of `braessGame` inducing zero load on
bridge edge `2`. -/
theorem braessGame_isWardropEquilibrium_high {r : ℝ} (hr2 : 2 ≤ r) :
    braessGame.IsWardropEquilibrium (braessDemand r) (braessFlow 0 (r / 2) (r / 2)) ∧
      braessGame.flowLoad (braessFlow 0 (r / 2) (r / 2)) 2 = 0 := by
  rcases braessStrat_ne with ⟨hMT, hMB, hTB⟩
  refine ⟨?_, by simp [braessFlow_flowLoad]⟩
  rw [braessGame.isWardropEquilibrium_def]
  refine ⟨braessFlow_isFeasibleFlow le_rfl (by linarith) (by linarith) (by ring), ?_⟩
  rintro ⟨⟩ s hs hpos s' hs'
  rcases braessGame_strategyCosts (braessFlow 0 (r / 2) (r / 2)) with ⟨hcm, hct, hcb⟩
  have hvals : braessFlow 0 (r / 2) (r / 2) () braessStratMid = 0 ∧
      braessFlow 0 (r / 2) (r / 2) () braessStratTop = r / 2 ∧
      braessFlow 0 (r / 2) (r / 2) () braessStratBot = r / 2 := by
    simp [braessFlow, hMT.symm, hMB.symm, hTB.symm]
  rw [braessGame_strategies] at hs hs'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
  rcases hs with rfl | rfl | rfl
  · linarith [hvals.1]
  · rcases hs' with rfl | rfl | rfl <;> linarith [hvals.1, hvals.2.1, hvals.2.2]
  · rcases hs' with rfl | rfl | rfl <;> linarith [hvals.1, hvals.2.1, hvals.2.2]

private theorem braessGame_wardrop_bounds {r : ℝ} {f : Unit → Finset (Fin 5) → ℝ}
    (hf : braessGame.IsWardropEquilibrium (braessDemand r) f) :
    let a := f () braessStratMid
    let b := f () braessStratTop
    let c := f () braessStratBot
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = r ∧
      (0 < b → 1 ≤ a + c ∧ b ≤ c) ∧
      (0 < c → 1 ≤ a + b ∧ c ≤ b) ∧
      (0 < a → a + c ≤ 1 ∧ a + b ≤ 1) := by
  rcases braessStrat_ne with ⟨hMT, hMB, hTB⟩
  rcases braessGame_strategyCosts f with ⟨hcm, hct, hcb⟩
  have hm_mem : braessStratMid ∈ braessGame.strategies () := by simp [braessGame_strategies]
  have ht_mem : braessStratTop ∈ braessGame.strategies () := by simp [braessGame_strategies]
  have hb_mem : braessStratBot ∈ braessGame.strategies () := by simp [braessGame_strategies]
  have hsum : f () braessStratMid + f () braessStratTop + f () braessStratBot = r := by
    have hs := hf.isFeasibleFlow.sum_eq ()
    rw [braessGame_strategies, Finset.sum_insert (by simp [hMT, hMB]),
      Finset.sum_insert (by simp [hTB]), Finset.sum_singleton, braessDemand_apply] at hs
    linarith
  refine ⟨hf.isFeasibleFlow.nonneg () _, hf.isFeasibleFlow.nonneg () _,
    hf.isFeasibleFlow.nonneg () _, hsum, ?_, ?_, ?_⟩
  · intro hb_pos
    have h1 := hf.strategyCost_le ht_mem hb_pos hm_mem
    have h2 := hf.strategyCost_le ht_mem hb_pos hb_mem
    exact ⟨by linarith, by linarith⟩
  · intro hc_pos
    have h1 := hf.strategyCost_le hb_mem hc_pos hm_mem
    have h2 := hf.strategyCost_le hb_mem hc_pos ht_mem
    exact ⟨by linarith, by linarith⟩
  · intro ha_pos
    have h1 := hf.strategyCost_le hm_mem ha_pos ht_mem
    have h2 := hf.strategyCost_le hm_mem ha_pos hb_mem
    exact ⟨by linarith, by linarith⟩

/-- For every demand `r ∈ [0, 1]` and every equilibrium load `x` of `braessGame`, the bridge edge
`2` uniquely carries load `x 2 = r`. -/
theorem braessGame_eqLoad_edge_two_low {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {x : Fin 5 → ℝ} (hx : braessGame.IsEquilibriumLoad (braessDemand r) x) :
    x 2 = r := by
  rcases (braessGame.isEquilibriumLoad_def _ _).mp hx with ⟨f, hf, rfl⟩
  rcases braessGame_wardrop_bounds hf with ⟨ha, hb, hc, hsum, hbp, hcp, _⟩
  have hb0 : f () braessStratTop = 0 := by
    by_contra hne
    have hpos : 0 < f () braessStratTop := lt_of_le_of_ne hb (Ne.symm hne)
    linarith [(hbp hpos).1]
  have hc0 : f () braessStratBot = 0 := by
    by_contra hne
    have hpos : 0 < f () braessStratBot := lt_of_le_of_ne hc (Ne.symm hne)
    linarith [(hcp hpos).1]
  rw [braessGame_flowLoad_eq]
  simp only [Matrix.cons_val]
  linarith

/-- For every demand `r ∈ [1, 2]` and every equilibrium load `x` of `braessGame`, the bridge edge
`2` uniquely carries load `x 2 = 2 - r`. -/
theorem braessGame_eqLoad_edge_two_mid {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    {x : Fin 5 → ℝ} (hx : braessGame.IsEquilibriumLoad (braessDemand r) x) :
    x 2 = 2 - r := by
  rcases (braessGame.isEquilibriumLoad_def _ _).mp hx with ⟨f, hf, rfl⟩
  rcases braessGame_wardrop_bounds hf with ⟨ha, hb, hc, hsum, hbp, hcp, hap⟩
  have hb_le : f () braessStratTop ≤ r - 1 := by
    rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · linarith
    · linarith [(hbp hb_pos).1]
  have hc_le : f () braessStratBot ≤ r - 1 := by
    rcases eq_or_lt_of_le hc with hc0 | hc_pos
    · linarith
    · linarith [(hcp hc_pos).1]
  rw [braessGame_flowLoad_eq]
  simp only [Matrix.cons_val]
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · linarith
  · linarith [(hap ha_pos).1, (hap ha_pos).2]

/-- For every demand `r ≥ 2` and every equilibrium load `x` of `braessGame`, the bridge edge `2`
uniquely carries load `x 2 = 0`. -/
theorem braessGame_eqLoad_edge_two_high {r : ℝ} (hr2 : 2 ≤ r)
    {x : Fin 5 → ℝ} (hx : braessGame.IsEquilibriumLoad (braessDemand r) x) :
    x 2 = 0 := by
  rcases (braessGame.isEquilibriumLoad_def _ _).mp hx with ⟨f, hf, rfl⟩
  rcases braessGame_wardrop_bounds hf with ⟨ha, _, _, hsum, _, _, hap⟩
  rw [braessGame_flowLoad_eq]
  simp only [Matrix.cons_val]
  by_contra hne
  have ha_pos : 0 < f () braessStratMid := lt_of_le_of_ne ha (Ne.symm hne)
  linarith [(hap ha_pos).1, (hap ha_pos).2]

/-- The classical Wheatstone routing game `braessGame` admits no monotonic equilibrium selection,
since its unique equilibrium load on edge `2` drops from `1` at demand `1` to `0` at demand `2`. -/
theorem braessGame_not_hasMES : ¬ braessGame.HasMES := by
  rw [braessGame.hasMES_def]
  rintro ⟨x, hx⟩
  have h1 := braessGame_eqLoad_edge_two_low (by norm_num) le_rfl
    (hx.isEquilibriumLoad (isDemand_braessDemand (by norm_num : (0 : ℝ) ≤ 1)))
  have h2 := braessGame_eqLoad_edge_two_high le_rfl
    (hx.isEquilibriumLoad (isDemand_braessDemand (by norm_num : (0 : ℝ) ≤ 2)))
  have hmono := hx.monotone (isDemand_braessDemand (r := 1) (by norm_num))
    (isDemand_braessDemand (r := 2) (by norm_num)) (fun _ ↦ by simp) 2
  linarith

/-! ### Example 20: Series-Parallel Embedding of Fisk's Network -/

/-- The three-vertex, five-edge directed multigraph embedding Fisk's network on vertices `a = 0`,
`b = 1`, `c = 2` with original links `0 : 0 → 1`, `1 : 1 → 2`, `2 : 0 → 2` and zero-cost bypass
links `3 : 0 → 1`, `4 : 1 → 2`. -/
def fiskEmbeddedGraph : DirectedMultigraph (Fin 3) (Fin 5) where
  src e :=
    match e with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 0
    | 4 => 1
  tgt e :=
    match e with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | 3 => 1
    | 4 => 2

/-- Edge cost functions for the series-parallel embedding of Fisk's network: `x` on edges `0` and
`1`, `x + 90` on edge `2`, and `0` on the bypass edges `3` and `4`. -/
def fiskEmbeddedCost (e : Fin 5) (x : ℝ) : ℝ :=
  match e with
  | 0 => x
  | 1 => x
  | 2 => x + 90
  | 3 => 0
  | 4 => 0

@[simp] theorem fiskEmbeddedCost_zero (x : ℝ) : fiskEmbeddedCost 0 x = x := by rfl
@[simp] theorem fiskEmbeddedCost_one (x : ℝ) : fiskEmbeddedCost 1 x = x := by rfl
@[simp] theorem fiskEmbeddedCost_two (x : ℝ) : fiskEmbeddedCost 2 x = x + 90 := by rfl
@[simp] theorem fiskEmbeddedCost_three (x : ℝ) : fiskEmbeddedCost 3 x = 0 := by rfl
@[simp] theorem fiskEmbeddedCost_four (x : ℝ) : fiskEmbeddedCost 4 x = 0 := by rfl

/-- Feasible route sets for the three commodities in the series-parallel embedding of Fisk's
network: `{[0, 4]}` for commodity `0`, `{[3, 1]}` for commodity `1`, and `{[0, 1], [2]}` for
commodity `2`. -/
def fiskEmbeddedRoutes (h : Fin 3) : Finset (List (Fin 5)) :=
  match h with
  | 0 => {[0, 4]}
  | 1 => {[3, 1]}
  | 2 => {[0, 1], [2]}

/-- The common-OD constrained routing game embedding Fisk's three-commodity network on
`fiskEmbeddedGraph` with common origin `0` and common destination `2`. -/
def fiskEmbeddedCRG : ConstrainedRoutingGame (Fin 3) (Fin 5) (Fin 3) where
  graph := fiskEmbeddedGraph
  cost := fiskEmbeddedCost
  cost_continuousOn e := by
    fin_cases e
    · exact continuousOn_id
    · exact continuousOn_id
    · exact continuousOn_id.add continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
  cost_monotoneOn e := by
    fin_cases e <;> intro x _ y _ hxy <;> dsimp [fiskEmbeddedCost] <;> linarith
  cost_nonneg e x hx := by
    fin_cases e <;> dsimp [fiskEmbeddedCost] <;> linarith
  origin _ := 0
  destination _ := 2
  routes := fiskEmbeddedRoutes
  routes_nonempty h := by fin_cases h <;> simp [fiskEmbeddedRoutes]
  routes_isDirectedPath h p hp := by
    rw [isDirectedPath_def]
    fin_cases h
    · simp only [fiskEmbeddedRoutes, Finset.mem_singleton] at hp
      subst hp
      exact ⟨IsDirectedWalk.cons 0 [4] rfl rfl
        (IsDirectedWalk.cons 4 [] rfl rfl (IsDirectedWalk.nil 2)),
        by simp [walkVertices_def, fiskEmbeddedGraph]⟩
    · simp only [fiskEmbeddedRoutes, Finset.mem_singleton] at hp
      subst hp
      exact ⟨IsDirectedWalk.cons 3 [1] rfl rfl
        (IsDirectedWalk.cons 1 [] rfl rfl (IsDirectedWalk.nil 2)),
        by simp [walkVertices_def, fiskEmbeddedGraph]⟩
    · simp only [fiskEmbeddedRoutes, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨IsDirectedWalk.cons 0 [1] rfl rfl
          (IsDirectedWalk.cons 1 [] rfl rfl (IsDirectedWalk.nil 2)),
          by simp [walkVertices_def, fiskEmbeddedGraph]⟩
      · exact ⟨IsDirectedWalk.cons 2 [] rfl rfl (IsDirectedWalk.nil 2),
          by simp [walkVertices_def, fiskEmbeddedGraph]⟩
  routes_ne_nil h p hp := by
    fin_cases h
    · simp only [fiskEmbeddedRoutes, Finset.mem_singleton] at hp; subst hp; simp
    · simp only [fiskEmbeddedRoutes, Finset.mem_singleton] at hp; subst hp; simp
    · simp only [fiskEmbeddedRoutes, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp
  routes_toFinset_injOn h p₁ hp₁ p₂ hp₂ hfin := by
    fin_cases h
    · simp only [fiskEmbeddedRoutes, Finset.coe_singleton, Set.mem_singleton_iff] at hp₁ hp₂
      rw [hp₁, hp₂]
    · simp only [fiskEmbeddedRoutes, Finset.coe_singleton, Set.mem_singleton_iff] at hp₁ hp₂
      rw [hp₁, hp₂]
    · simp only [fiskEmbeddedRoutes, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        first | rfl | (exfalso; revert hfin; decide)

@[simp] theorem fiskEmbeddedCRG_graph : fiskEmbeddedCRG.graph = fiskEmbeddedGraph := by rfl
@[simp] theorem fiskEmbeddedCRG_cost : fiskEmbeddedCRG.cost = fiskEmbeddedCost := by rfl
@[simp] theorem fiskEmbeddedCRG_origin (h : Fin 3) : fiskEmbeddedCRG.origin h = 0 := by rfl
@[simp] theorem fiskEmbeddedCRG_destination (h : Fin 3) :
    fiskEmbeddedCRG.destination h = 2 := by rfl
@[simp] theorem fiskEmbeddedCRG_routes : fiskEmbeddedCRG.routes = fiskEmbeddedRoutes := by rfl

/-- All commodities in `fiskEmbeddedCRG` share common origin `0` and common destination `2`. -/
theorem fiskEmbeddedCRG_isCommonOD : fiskEmbeddedCRG.IsCommonOD 0 2 :=
  (fiskEmbeddedCRG.isCommonOD_def 0 2).mpr fun _ ↦ ⟨rfl, rfl⟩

/-- The underlying multigraph of `fiskEmbeddedCRG` is a two-terminal series-parallel graph from
`0` to `2`. -/
theorem fiskEmbeddedCRG_isSeriesParallelGraph :
    IsSeriesParallelGraph fiskEmbeddedCRG.graph 0 2 := by
  rw [isSeriesParallelGraph_def, fiskEmbeddedCRG_graph]
  have h01 : IsSeriesParallelSubgraph fiskEmbeddedGraph {0, 1} {0, 3} 0 1 := by
    refine IsSeriesParallelSubgraph.parallel (by decide) ⟨0, by simp⟩ ?_ ?_
    · rintro e (rfl | rfl) <;> rfl
    · rintro e (rfl | rfl) <;> rfl
  have h12 : IsSeriesParallelSubgraph fiskEmbeddedGraph {1, 2} {1, 4} 1 2 := by
    refine IsSeriesParallelSubgraph.parallel (by decide) ⟨1, by simp⟩ ?_ ?_
    · rintro e (rfl | rfl) <;> rfl
    · rintro e (rfl | rfl) <;> rfl
  have hV_ser : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
    ext v; fin_cases v <;> simp
  have hE_ser : Disjoint ({0, 3} : Set (Fin 5)) {1, 4} := by
    rw [Set.disjoint_iff]; intro e; fin_cases e <;> simp
  have hser := IsSeriesParallelSubgraph.series h01 h12 hV_ser hE_ser
  have h02 : IsSeriesParallelSubgraph fiskEmbeddedGraph {0, 2} {2} 0 2 := by
    refine IsSeriesParallelSubgraph.parallel (by decide) ⟨2, by simp⟩ ?_ ?_
    · rintro e rfl; rfl
    · rintro e rfl; rfl
  have hV_par : (({0, 1} : Set (Fin 3)) ∪ {1, 2}) ∩ {0, 2} = {0, 2} := by
    ext v; fin_cases v <;> simp
  have hE_par : Disjoint (({0, 3} : Set (Fin 5)) ∪ {1, 4}) {2} := by
    rw [Set.disjoint_iff]; intro e; fin_cases e <;> simp
  have hfull := IsSeriesParallelSubgraph.parallelComp hser h02 hV_par hE_par
  have hVu : (({0, 1} : Set (Fin 3)) ∪ {1, 2}) ∪ {0, 2} = Set.univ := by
    ext v; fin_cases v <;> simp
  have hEu : (({0, 3} : Set (Fin 5)) ∪ {1, 4}) ∪ {2} = Set.univ := by
    ext e; fin_cases e <;> simp
  rwa [hVu, hEu] at hfull

/-- For each commodity `h` of `fiskEmbeddedCRG`, the set of edges used by the routes in
`fiskEmbeddedCRG.routes h` forms a two-terminal series-parallel subnetwork from `0` to `2`. -/
theorem fiskEmbeddedCRG_commodity_isSeriesParallelSubgraph (h : Fin 3) :
    ∃ (verts : Set (Fin 3)) (edges : Set (Fin 5)),
      IsSeriesParallelSubgraph fiskEmbeddedCRG.graph verts edges 0 2 ∧
        edges = {e | ∃ p ∈ fiskEmbeddedCRG.routes h, e ∈ p} := by
  have hV_ser : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
    ext v; fin_cases v <;> simp
  fin_cases h
  · have h0 : IsSeriesParallelSubgraph fiskEmbeddedGraph {0, 1} {0} 0 1 :=
      IsSeriesParallelSubgraph.parallel (by decide) ⟨0, rfl⟩
        (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    have h4 : IsSeriesParallelSubgraph fiskEmbeddedGraph {1, 2} {4} 1 2 :=
      IsSeriesParallelSubgraph.parallel (by decide) ⟨4, rfl⟩
        (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    have hd04 : Disjoint ({0} : Set (Fin 5)) {4} := by
      rw [Set.disjoint_iff]; intro e; fin_cases e <;> simp
    refine ⟨{0, 1} ∪ {1, 2}, {0} ∪ {4},
      IsSeriesParallelSubgraph.series h0 h4 hV_ser hd04, ?_⟩
    ext e; fin_cases e <;> simp [fiskEmbeddedRoutes]
  · have h3 : IsSeriesParallelSubgraph fiskEmbeddedGraph {0, 1} {3} 0 1 :=
      IsSeriesParallelSubgraph.parallel (by decide) ⟨3, rfl⟩
        (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    have h1 : IsSeriesParallelSubgraph fiskEmbeddedGraph {1, 2} {1} 1 2 :=
      IsSeriesParallelSubgraph.parallel (by decide) ⟨1, rfl⟩
        (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    have hd31 : Disjoint ({3} : Set (Fin 5)) {1} := by
      rw [Set.disjoint_iff]; intro e; fin_cases e <;> simp
    refine ⟨{0, 1} ∪ {1, 2}, {3} ∪ {1},
      IsSeriesParallelSubgraph.series h3 h1 hV_ser hd31, ?_⟩
    ext e; fin_cases e <;> simp [fiskEmbeddedRoutes]
  · have h0 : IsSeriesParallelSubgraph fiskEmbeddedGraph {0, 1} {0} 0 1 :=
      IsSeriesParallelSubgraph.parallel (by decide) ⟨0, rfl⟩
        (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    have h1 : IsSeriesParallelSubgraph fiskEmbeddedGraph {1, 2} {1} 1 2 :=
      IsSeriesParallelSubgraph.parallel (by decide) ⟨1, rfl⟩
        (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    have hd01 : Disjoint ({0} : Set (Fin 5)) {1} := by
      rw [Set.disjoint_iff]; intro e; fin_cases e <;> simp
    have h01 := IsSeriesParallelSubgraph.series h0 h1 hV_ser hd01
    have h2 : IsSeriesParallelSubgraph fiskEmbeddedGraph {0, 2} {2} 0 2 :=
      IsSeriesParallelSubgraph.parallel (by decide) ⟨2, rfl⟩
        (by rintro _ rfl; rfl) (by rintro _ rfl; rfl)
    have hV_par : (({0, 1} : Set (Fin 3)) ∪ {1, 2}) ∩ {0, 2} = {0, 2} := by
      ext v; fin_cases v <;> simp
    have hd012 : Disjoint (({0} : Set (Fin 5)) ∪ {1}) {2} := by
      rw [Set.disjoint_iff]; intro e; fin_cases e <;> simp
    refine ⟨({0, 1} ∪ {1, 2}) ∪ {0, 2}, ({0} ∪ {1}) ∪ {2},
      IsSeriesParallelSubgraph.parallelComp h01 h2 hV_par hd012, ?_⟩
    ext e; fin_cases e <;> simp [fiskEmbeddedRoutes]

private theorem fiskEmbedded_strategies_eq :
    fiskEmbeddedCRG.toCongestionGame.strategies 0 = {{0, 4}} ∧
      fiskEmbeddedCRG.toCongestionGame.strategies 1 = {{3, 1}} ∧
      fiskEmbeddedCRG.toCongestionGame.strategies 2 = {{0, 1}, {2}} := by
  simp only [toCongestionGame_strategies, fiskEmbeddedCRG_routes]
  decide

private def fiskEmbeddedStratEquiv (h : Fin 3) :
    {s // s ∈ fiskGame.strategies h} ≃
      {s' // s' ∈ fiskEmbeddedCRG.toCongestionGame.strategies (Equiv.refl (Fin 3) h)} :=
  match h with
  | 0 =>
    { toFun := fun _ ↦ ⟨{0, 4}, by
        change {0, 4} ∈ fiskEmbeddedCRG.toCongestionGame.strategies 0
        rw [fiskEmbedded_strategies_eq.1]; simp⟩
      invFun := fun _ ↦ ⟨{0}, by simp⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        change s ∈ fiskGame.strategies 0 at hs
        simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
        exact hs.symm)
      right_inv := fun ⟨s', hs'⟩ ↦ Subtype.ext (by
        change s' ∈ fiskEmbeddedCRG.toCongestionGame.strategies 0 at hs'
        rw [fiskEmbedded_strategies_eq.1, Finset.mem_singleton] at hs'
        exact hs'.symm) }
  | 1 =>
    { toFun := fun _ ↦ ⟨{3, 1}, by
        change {3, 1} ∈ fiskEmbeddedCRG.toCongestionGame.strategies 1
        rw [fiskEmbedded_strategies_eq.2.1]; simp⟩
      invFun := fun _ ↦ ⟨{1}, by simp⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        change s ∈ fiskGame.strategies 1 at hs
        simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
        exact hs.symm)
      right_inv := fun ⟨s', hs'⟩ ↦ Subtype.ext (by
        change s' ∈ fiskEmbeddedCRG.toCongestionGame.strategies 1 at hs'
        rw [fiskEmbedded_strategies_eq.2.1, Finset.mem_singleton] at hs'
        exact hs'.symm) }
  | 2 =>
    { toFun := fun ⟨s, _⟩ ↦ ⟨if s = {0, 1} then {0, 1} else {2}, by
        change _ ∈ fiskEmbeddedCRG.toCongestionGame.strategies 2
        rw [fiskEmbedded_strategies_eq.2.2]
        split_ifs <;> simp⟩
      invFun := fun ⟨s', _⟩ ↦ ⟨if s' = {0, 1} then {0, 1} else {2}, by
        split_ifs <;> simp⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        change s ∈ fiskGame.strategies 2 at hs
        simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
          Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · simp
        · have hne : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
          have hne' : ({2} : Finset (Fin 5)) ≠ {0, 1} := by decide
          simp [hne, hne'])
      right_inv := fun ⟨s', hs'⟩ ↦ Subtype.ext (by
        change s' ∈ fiskEmbeddedCRG.toCongestionGame.strategies 2 at hs'
        rw [fiskEmbedded_strategies_eq.2.2, Finset.mem_insert, Finset.mem_singleton] at hs'
        rcases hs' with rfl | rfl
        · simp
        · have hne' : ({2} : Finset (Fin 5)) ≠ {0, 1} := by decide
          have hne : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
          simp [hne', hne]) }

private theorem fiskEmbedded_transferFlow_vals (f : Fin 3 → Finset (Fin 3) → ℝ) :
    let f' := transferFlow (Equiv.refl (Fin 3)) fiskEmbeddedStratEquiv f
    f' 0 {0, 4} = f 0 {0} ∧
      f' 1 {3, 1} = f 1 {1} ∧
      f' 2 {0, 1} = f 2 {0, 1} ∧
      f' 2 {2} = f 2 {2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact transferFlow_apply (Equiv.refl (Fin 3)) fiskEmbeddedStratEquiv f 0 ⟨{0}, by simp⟩
  · exact transferFlow_apply (Equiv.refl (Fin 3)) fiskEmbeddedStratEquiv f 1 ⟨{1}, by simp⟩
  · exact transferFlow_apply (Equiv.refl (Fin 3)) fiskEmbeddedStratEquiv f 2 ⟨{0, 1}, by simp⟩
  · have hne : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h2 := transferFlow_apply (Equiv.refl (Fin 3)) fiskEmbeddedStratEquiv f 2 ⟨{2}, by simp⟩
    have hv : (fiskEmbeddedStratEquiv 2 ⟨{2}, by simp⟩).1 = {2} := by
      change (if ({2} : Finset (Fin 3)) = {0, 1} then ({0, 1} : Finset (Fin 5)) else {2}) = {2}
      simp [hne]
    rwa [hv] at h2

private theorem fiskEmbedded_flowLoad_transfer (f : Fin 3 → Finset (Fin 3) → ℝ) :
    let f' := transferFlow (Equiv.refl (Fin 3)) fiskEmbeddedStratEquiv f
    fiskEmbeddedCRG.toCongestionGame.flowLoad f' 0 = fiskGame.flowLoad f 0 ∧
      fiskEmbeddedCRG.toCongestionGame.flowLoad f' 1 = fiskGame.flowLoad f 1 ∧
      fiskEmbeddedCRG.toCongestionGame.flowLoad f' 2 = fiskGame.flowLoad f 2 := by
  rcases fiskEmbedded_transferFlow_vals f with ⟨hv0, hv1, hv2a, hv2b⟩
  rcases fiskEmbedded_strategies_eq with ⟨hs0, hs1, hs2⟩
  have hne3 : ({0, 1} : Finset (Fin 3)) ≠ {2} := by decide
  have hne5 : ({0, 1} : Finset (Fin 5)) ≠ {2} := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [CongestionGame.flowLoad_def, CongestionGame.flowLoad_def,
      Fin.sum_univ_three, Fin.sum_univ_three, hs0, hs1, hs2] <;>
    simp [hv0, hv1, hv2a, hv2b, hne3, hne5]

/-- Explicit game equivalence between Fisk's three-commodity congestion game `fiskGame` and the
common-OD series-parallel constrained routing game `fiskEmbeddedCRG.toCongestionGame`. -/
noncomputable def fiskEmbeddedEquiv :
    GameEquiv fiskGame fiskEmbeddedCRG.toCongestionGame where
  commodityEquiv := Equiv.refl (Fin 3)
  strategyEquiv := fiskEmbeddedStratEquiv
  strategyCost_transferFlow {_ f} _ h s := by
    rcases fiskEmbedded_flowLoad_transfer f with ⟨hl0, hl1, hl2⟩
    rcases s with ⟨s, hs⟩
    fin_cases h
    · change s ∈ fiskGame.strategies 0 at hs
      simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      subst hs
      change fiskEmbeddedCRG.toCongestionGame.strategyCost _ ({0, 4} : Finset (Fin 5)) =
        fiskGame.strategyCost f {0}
      rw [CongestionGame.strategyCost_def, CongestionGame.strategyCost_def]
      simp [Finset.sum_insert, hl0]
    · change s ∈ fiskGame.strategies 1 at hs
      simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      subst hs
      change fiskEmbeddedCRG.toCongestionGame.strategyCost _ ({3, 1} : Finset (Fin 5)) =
        fiskGame.strategyCost f {1}
      rw [CongestionGame.strategyCost_def, CongestionGame.strategyCost_def]
      simp [Finset.sum_insert, hl1]
    · change s ∈ fiskGame.strategies 2 at hs
      simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · change fiskEmbeddedCRG.toCongestionGame.strategyCost _ ({0, 1} : Finset (Fin 5)) =
          fiskGame.strategyCost f {0, 1}
        rw [CongestionGame.strategyCost_def, CongestionGame.strategyCost_def]
        simp [Finset.sum_insert, hl0, hl1]
      · have hne : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
        change fiskEmbeddedCRG.toCongestionGame.strategyCost _
            (if ({2} : Finset (Fin 3)) = {0, 1} then {0, 1} else {2}) =
          fiskGame.strategyCost f {2}
        simp only [hne, ↓reduceIte]
        rw [CongestionGame.strategyCost_def, CongestionGame.strategyCost_def]
        simp [hl2]

/-- For every nonnegative demand vector `μ`, `fiskEmbeddedCRG.toCongestionGame` has a unique
equilibrium load profile. -/
theorem fiskEmbeddedCRG_eq_of_isEquilibriumLoad {μ : Fin 3 → ℝ} (_hμ : IsDemand μ)
    {x₁ x₂ : Fin 5 → ℝ}
    (hx₁ : fiskEmbeddedCRG.toCongestionGame.IsEquilibriumLoad μ x₁)
    (hx₂ : fiskEmbeddedCRG.toCongestionGame.IsEquilibriumLoad μ x₂) :
    x₁ = x₂ := by
  have hcost_eq := fun e ↦ fiskEmbeddedCRG.toCongestionGame.cost_eq_of_isEquilibriumLoad hx₁ hx₂ e
  rcases (fiskEmbeddedCRG.toCongestionGame.isEquilibriumLoad_def _ _).mp hx₁ with ⟨f₁, hf₁, rfl⟩
  rcases (fiskEmbeddedCRG.toCongestionGame.isEquilibriumLoad_def _ _).mp hx₂ with ⟨f₂, hf₂, rfl⟩
  rcases fiskEmbedded_strategies_eq with ⟨hs0, hs1, hs2⟩
  have hne5 : ({0, 1} : Finset (Fin 5)) ≠ {2} := by decide
  have hbypass : ∀ {f : Fin 3 → Finset (Fin 5) → ℝ},
      fiskEmbeddedCRG.toCongestionGame.IsFeasibleFlow μ f →
      fiskEmbeddedCRG.toCongestionGame.flowLoad f 3 = μ 1 ∧
        fiskEmbeddedCRG.toCongestionGame.flowLoad f 4 = μ 0 := fun hf ↦ by
    have hsum0 := hf.sum_eq 0
    have hsum1 := hf.sum_eq 1
    rw [hs0, Finset.sum_singleton] at hsum0
    rw [hs1, Finset.sum_singleton] at hsum1
    refine ⟨?_, ?_⟩ <;>
      rw [CongestionGame.flowLoad_def, Fin.sum_univ_three, hs0, hs1, hs2] <;>
      simp [hne5, hsum0, hsum1]
  ext e
  revert e
  refine fin5_forall ?_ ?_ ?_ ?_ ?_
  · simpa using hcost_eq 0
  · simpa using hcost_eq 1
  · have h2 := hcost_eq 2
    simp only [toCongestionGame_cost, fiskEmbeddedCRG_cost, fiskEmbeddedCost_two] at h2
    linarith
  · rw [(hbypass hf₁.isFeasibleFlow).1, (hbypass hf₂.isFeasibleFlow).1]
  · rw [(hbypass hf₁.isFeasibleFlow).2, (hbypass hf₂.isFeasibleFlow).2]

/-- The series-parallel embedded Fisk routing game `fiskEmbeddedCRG.toCongestionGame` does not
admit a monotonic equilibrium selection, since doubling demands from `fiskDemand1` to
`fiskDemand2` drops the unique equilibrium load on edge `1` from `24` to `18`. -/
theorem fiskEmbeddedCRG_not_hasMES : ¬ fiskEmbeddedCRG.toCongestionGame.HasMES := by
  refine fiskEmbeddedEquiv.not_hasMES_of_load_drop (r₁ := 1) (r₂ := 1) ?_
    isDemand_fiskDemand1 isDemand_fiskDemand2 fiskDemand1_le_fiskDemand2
    (c₁ := 24) (c₂ := 18) (by norm_num) ?_ ?_
  · rintro h ⟨s, hs⟩
    fin_cases h
    · change s ∈ fiskGame.strategies 0 at hs
      simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      subst hs
      change (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) ↔ (1 : Fin 5) ∈ ({0, 4} : Finset (Fin 5))
      decide
    · change s ∈ fiskGame.strategies 1 at hs
      simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      subst hs
      change (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) ↔ (1 : Fin 5) ∈ ({3, 1} : Finset (Fin 5))
      decide
    · change s ∈ fiskGame.strategies 2 at hs
      simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · change (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) ↔ (1 : Fin 5) ∈ ({0, 1} : Finset (Fin 5))
        decide
      · have hne : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
        change (1 : Fin 3) ∈ ({2} : Finset (Fin 3)) ↔
          (1 : Fin 5) ∈ (if ({2} : Finset (Fin 3)) = {0, 1} then {0, 1} else {2})
        simp only [hne, ↓reduceIte]
        decide
  · intro x hx
    have heq := fiskGame.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn
      fiskGame_cost_strictMonoOn hx
    rw [← heq, fiskGame_eqLoad_demand1]
    rfl
  · intro x hx
    have heq := fiskGame.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn
      fiskGame_cost_strictMonoOn hx
    rw [← heq, fiskGame_eqLoad_demand2]
    rfl

/-! ### Remark 24: Non-Product-Union Structure and Two-Link Series Strategy Cardinalities -/

/-- The embedded Fisk routing game `fiskEmbeddedCRG.toCongestionGame` is not an on-carrier
product-union congestion game. -/
theorem fiskEmbeddedCRG_not_isCarrierProductUnionGame :
    ¬ IsCarrierProductUnionGame fiskEmbeddedCRG.toCongestionGame :=
  fun hPU ↦ fiskEmbeddedCRG_not_hasMES hPU.hasMES

/-- No product-union congestion game `G'` admits a `GameEquiv` from
`fiskEmbeddedCRG.toCongestionGame`. -/
theorem fiskEmbeddedCRG_not_gameEquiv_of_isProductUnionGame
    {R' : Type u} {H' : Type v} [Fintype R'] [Fintype H'] [DecidableEq R']
    {G' : CongestionGame R' H'} (hPU : IsProductUnionGame G') :
    IsEmpty (GameEquiv fiskEmbeddedCRG.toCongestionGame G') := by
  refine ⟨fun e ↦ ?_⟩
  let e₀ : GameEquiv fiskGame G' := fiskEmbeddedEquiv.trans e
  let ν₁ : H' → ℝ := fiskDemand1 ∘ e₀.commodityEquiv.symm
  let ν₂ : H' → ℝ := fiskDemand2 ∘ e₀.commodityEquiv.symm
  have hν₁ : IsDemand ν₁ := (isDemand_def _).mpr fun _ ↦ isDemand_fiskDemand1.nonneg _
  have hν₂ : IsDemand ν₂ := (isDemand_def _).mpr fun _ ↦ isDemand_fiskDemand2.nonneg _
  have hle : ν₁ ≤ ν₂ := fun _ ↦ fiskDemand1_le_fiskDemand2 _
  have hmono := hPU.eqCost_mono hν₁ hν₂ hle (e₀.commodityEquiv 1)
  rw [e₀.eqCost_eq isDemand_fiskDemand1 1, e₀.eqCost_eq isDemand_fiskDemand2 1] at hmono
  linarith [fiskGame_paradox.2]

/-- Inductive class of congestion games constructed from singleton congestion games with at most
two strategies per commodity (two-link parallel Pigou stages) via finite sequences of
`productGame` and `unionGame` operations. -/
inductive IsTwoLinkSeriesGame :
    {R : Type u} → {H : Type v} → [Fintype R] → [Fintype H] → [DecidableEq R] →
      CongestionGame R H → Prop
  | twoLinkSingleton {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
      {G : CongestionGame R H} (hSing : G.IsSingletonGame)
      (hCard : ∀ h : H, (G.strategies h).card ≤ 2) : IsTwoLinkSeriesGame G
  | product {R₁ R₂ : Type u} {H₁ H₂ : Type v}
      [Fintype R₁] [Fintype H₁] [DecidableEq R₁] [Fintype R₂] [Fintype H₂] [DecidableEq R₂]
      {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
      (h₁ : IsTwoLinkSeriesGame G₁) (h₂ : IsTwoLinkSeriesGame G₂) :
      IsTwoLinkSeriesGame (productGame G₁ G₂)
  | union {R₁ R₂ : Type u} {H₁ H₂ : Type v}
      [Fintype R₁] [Fintype H₁] [DecidableEq R₁] [Fintype R₂] [Fintype H₂] [DecidableEq R₂]
      {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
      (h₁ : IsTwoLinkSeriesGame G₁) (h₂ : IsTwoLinkSeriesGame G₂) :
      IsTwoLinkSeriesGame (unionGame G₁ G₂)

private theorem productGame_strategies_eq {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (p : H₁ × H₂) :
    (productGame G₁ G₂).strategies p =
      (G₁.strategies p.1 ×ˢ G₂.strategies p.2).image (fun q ↦ joinStrat q.1 q.2) := by
  ext s
  rw [mem_productGame_strategies_iff, Finset.mem_image]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨(projL s, projR s), Finset.mem_product.mpr ⟨hL, hR⟩, joinStrat_projL_projR s⟩
  · rintro ⟨⟨s₁, s₂⟩, hmem, rfl⟩
    rw [Finset.mem_product] at hmem
    simp [hmem.1, hmem.2]

private theorem unionGame_strategies_inl_eq {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (i : H₁) :
    (unionGame G₁ G₂).strategies (Sum.inl i) =
      (G₁.strategies i).image (fun s₁ ↦ joinStrat s₁ ∅) := by
  ext s
  rw [mem_unionGame_strategies_inl_iff, Finset.mem_image]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨projL s, hL, by have := joinStrat_projL_projR s; rwa [hR] at this⟩
  · rintro ⟨s₁, hs₁, rfl⟩
    simp [hs₁]

private theorem unionGame_strategies_inr_eq {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (j : H₂) :
    (unionGame G₁ G₂).strategies (Sum.inr j) =
      (G₂.strategies j).image (fun s₂ ↦ joinStrat ∅ s₂) := by
  ext s
  rw [mem_unionGame_strategies_inr_iff, Finset.mem_image]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨projR s, hR, by have := joinStrat_projL_projR s; rwa [hL] at this⟩
  · rintro ⟨s₂, hs₂, rfl⟩
    simp [hs₂]

/-- In any congestion game built from at-most-two-strategy singleton games via `productGame` and
`unionGame`, every commodity's strategy set has power-of-two cardinality `2 ^ k`. -/
theorem IsTwoLinkSeriesGame.exists_strategies_card_eq_two_pow
    {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : IsTwoLinkSeriesGame G) (h : H) :
    ∃ k : ℕ, (G.strategies h).card = 2 ^ k := by
  induction hG with
  | @twoLinkSingleton R H _ _ _ G _ hCard =>
    have hpos : 1 ≤ (G.strategies h).card := Finset.card_pos.mpr (G.strategies_nonempty h)
    have hle : (G.strategies h).card ≤ 2 := hCard h
    rcases (by omega : (G.strategies h).card = 1 ∨ (G.strategies h).card = 2) with h1 | h2
    · exact ⟨0, by simp [h1]⟩
    · exact ⟨1, by simp [h2]⟩
  | @product R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rcases h with ⟨i, j⟩
    obtain ⟨k₁, hk₁⟩ := ih₁ i
    obtain ⟨k₂, hk₂⟩ := ih₂ j
    refine ⟨k₁ + k₂, ?_⟩
    rw [productGame_strategies_eq,
      Finset.card_image_of_injective _ (fun _ _ h ↦ joinStrat_injective h),
      Finset.card_product, hk₁, hk₂, pow_add]
  | @union R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rcases h with i | j
    · obtain ⟨k₁, hk₁⟩ := ih₁ i
      refine ⟨k₁, ?_⟩
      rw [unionGame_strategies_inl_eq,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (joinStrat_injective h)).1),
        hk₁]
    · obtain ⟨k₂, hk₂⟩ := ih₂ j
      refine ⟨k₂, ?_⟩
      rw [unionGame_strategies_inr_eq,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (joinStrat_injective h)).2),
        hk₂]

/-- In any `IsTwoLinkSeriesGame`, no odd prime `p > 2` divides the number of feasible strategies
of any commodity. -/
theorem IsTwoLinkSeriesGame.not_prime_dvd_strategies_card
    {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : IsTwoLinkSeriesGame G) (h : H)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    ¬ (p ∣ (G.strategies h).card) := by
  obtain ⟨k, hk⟩ := hG.exists_strategies_card_eq_two_pow h
  rw [hk]
  intro hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hdvd)
  omega

/-- No commodity in an `IsTwoLinkSeriesGame` has exactly `3` feasible strategies. -/
theorem IsTwoLinkSeriesGame.strategies_card_ne_three
    {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : IsTwoLinkSeriesGame G) (h : H) :
    (G.strategies h).card ≠ 3 := by
  intro h3
  exact hG.not_prime_dvd_strategies_card h Nat.prime_three (by norm_num) (by rw [h3])

/-! ### Remark 28: Routing Conditions on the Braess and Embedded Fisk Networks -/

/-- The underlying Wheatstone multigraph of `braessCRG` is not a two-terminal series-parallel
graph from `0` to `3`. -/
theorem braessCRG_not_isSeriesParallelGraph :
    ¬ IsSeriesParallelGraph braessCRG.graph 0 3 := by
  rw [isSeriesParallelGraph_def, braessCRG_graph]
  intro hSP
  generalize hV_eq : (Set.univ : Set (Fin 4)) = V_all at hSP
  generalize hE_eq : (Set.univ : Set (Fin 5)) = E_all at hSP
  cases hSP with
  | parallel _ _ _ _ =>
    have h1 : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := by rw [← hV_eq]; exact Set.mem_univ 1
    revert h1; decide
  | @series verts₁ verts₂ edges₁ edges₂ _ M _ h₁ h₂ hV _ =>
    rcases h₁.terminals_mem_and_ne with ⟨h0₁, hM₁, h0M, _⟩
    rcases h₂.terminals_mem_and_ne with ⟨hM₂, h3₂, hM3, _⟩
    have hM_cases : M = 1 ∨ M = 2 := by
      fin_cases M
      · exact False.elim (h0M rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hM3.symm rfl)
    rcases hM_cases with rfl | rfl
    · have he1 : (1 : Fin 5) ∈ edges₁ ∪ edges₂ := by rw [← hE_eq]; exact Set.mem_univ 1
      rcases he1 with he1₁ | he1₂
      · have h2₁ : (2 : Fin 4) ∈ verts₁ := (h₁.edge_endpoints he1₁).2.1
        have he4 : (4 : Fin 5) ∈ edges₁ ∪ edges₂ := by rw [← hE_eq]; exact Set.mem_univ 4
        rcases he4 with he4₁ | he4₂
        · have h3₁ : (3 : Fin 4) ∈ verts₁ := (h₁.edge_endpoints he4₁).2.1
          have h3_in : (3 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h3₁, h3₂⟩
          rw [hV, Set.mem_singleton_iff] at h3_in
          revert h3_in; decide
        · have h2₂ : (2 : Fin 4) ∈ verts₂ := (h₂.edge_endpoints he4₂).1
          have h2_in : (2 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h2₁, h2₂⟩
          rw [hV, Set.mem_singleton_iff] at h2_in
          revert h2_in; decide
      · have h0₂ : (0 : Fin 4) ∈ verts₂ := (h₂.edge_endpoints he1₂).1
        have h0_in : (0 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h0₁, h0₂⟩
        rw [hV, Set.mem_singleton_iff] at h0_in
        revert h0_in; decide
    · have he3 : (3 : Fin 5) ∈ edges₁ ∪ edges₂ := by rw [← hE_eq]; exact Set.mem_univ 3
      rcases he3 with he3₁ | he3₂
      · have h3₁ : (3 : Fin 4) ∈ verts₁ := (h₁.edge_endpoints he3₁).2.1
        have h3_in : (3 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h3₁, h3₂⟩
        rw [hV, Set.mem_singleton_iff] at h3_in
        revert h3_in; decide
      · have h1₂ : (1 : Fin 4) ∈ verts₂ := (h₂.edge_endpoints he3₂).1
        have he0 : (0 : Fin 5) ∈ edges₁ ∪ edges₂ := by rw [← hE_eq]; exact Set.mem_univ 0
        rcases he0 with he0₁ | he0₂
        · have h1₁ : (1 : Fin 4) ∈ verts₁ := (h₁.edge_endpoints he0₁).2.1
          have h1_in : (1 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h1₁, h1₂⟩
          rw [hV, Set.mem_singleton_iff] at h1_in
          revert h1_in; decide
        · have h0₂ : (0 : Fin 4) ∈ verts₂ := (h₂.edge_endpoints he0₂).1
          have h0_in : (0 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h0₁, h0₂⟩
          rw [hV, Set.mem_singleton_iff] at h0_in
          revert h0_in; decide
  | @parallelComp verts₁ verts₂ edges₁ edges₂ _ _ h₁ h₂ hV _ =>
    have he2 : (2 : Fin 5) ∈ edges₁ ∪ edges₂ := by rw [← hE_eq]; exact Set.mem_univ 2
    have hno_direct : ∀ {verts : Set (Fin 4)} {edges : Set (Fin 5)},
        IsSeriesParallelSubgraph braessGraph verts edges 0 3 →
        (1 : Fin 4) ∉ verts → (2 : Fin 4) ∉ verts → False := by
      intro verts edges hsub hnot1 hnot2
      obtain ⟨e, he⟩ := hsub.terminals_mem_and_ne.2.2.2
      rcases hsub.edge_endpoints he with ⟨hs, hd, _, _⟩
      fin_cases e
      · exact hnot1 hd
      · exact hnot2 hd
      · exact hnot1 hs
      · exact hnot1 hs
      · exact hnot2 hs
    rcases he2 with he2₁ | he2₂
    · have h1₁ : (1 : Fin 4) ∈ verts₁ := (h₁.edge_endpoints he2₁).1
      have h2₁ : (2 : Fin 4) ∈ verts₁ := (h₁.edge_endpoints he2₁).2.1
      refine hno_direct h₂ (fun h1₂ ↦ ?_) (fun h2₂ ↦ ?_)
      · have hin : (1 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h1₁, h1₂⟩
        rw [hV] at hin; revert hin; decide
      · have hin : (2 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h2₁, h2₂⟩
        rw [hV] at hin; revert hin; decide
    · have h1₂ : (1 : Fin 4) ∈ verts₂ := (h₂.edge_endpoints he2₂).1
      have h2₂ : (2 : Fin 4) ∈ verts₂ := (h₂.edge_endpoints he2₂).2.1
      refine hno_direct h₁ (fun h1₁ ↦ ?_) (fun h2₁ ↦ ?_)
      · have hin : (1 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h1₁, h1₂⟩
        rw [hV] at hin; revert hin; decide
      · have hin : (2 : Fin 4) ∈ verts₁ ∩ verts₂ := ⟨h2₁, h2₂⟩
        rw [hV] at hin; revert hin; decide

/-- The classical Wheatstone routing game `braessCRG` does not satisfy `HasFixedVertexSequence`,
since `braessRouteMid = [0, 2, 4]` visits `[0, 1, 2, 3]` whereas `braessRouteTop = [0, 3]` visits
`[0, 1, 3]`. -/
theorem braessCRG_not_hasFixedVertexSequence : ¬ braessCRG.HasFixedVertexSequence := by
  rw [hasFixedVertexSequence_def]
  intro hii
  have h := hii () braessRouteMid (by simp) braessRouteTop (by simp)
  rw [braessCRG_graph, braessCRG_origin, walkVertices_def, walkVertices_def] at h
  revert h; decide

/-- The classical Wheatstone routing game `braessCRG` satisfies `HasEdgeExchangeClosure`
(vacuously on distinct edges, since `braessGraph` has no distinct parallel edges). -/
theorem braessCRG_hasEdgeExchangeClosure : braessCRG.HasEdgeExchangeClosure := by
  rw [hasEdgeExchangeClosure_def]
  intro h p₁ hp₁ p₂ _ i j hsrc hdst
  have heq : p₁[i.1] = p₂[j.1] := by
    change braessCRG.graph.src p₁[i.1] = braessCRG.graph.src p₂[j.1] at hsrc
    change braessCRG.graph.tgt p₁[i.1] = braessCRG.graph.tgt p₂[j.1] at hdst
    rw [braessCRG_graph] at hsrc hdst
    generalize p₁[i.1] = e₁ at hsrc hdst
    generalize p₂[j.1] = e₂ at hsrc hdst
    fin_cases e₁ <;> fin_cases e₂ <;>
      first | rfl | (exfalso; revert hsrc hdst; decide)
  change p₁.set i.1 p₂[j.1] ∈ braessCRG.routes h
  rw [← heq, List.set_getElem_self]
  exact hp₁

/-- The series-parallel embedded Fisk routing game `fiskEmbeddedCRG` does not satisfy
`HasFixedVertexSequence`, since `[0, 1]` visits `[0, 1, 2]` whereas `[2]` visits `[0, 2]` on
commodity `2`. -/
theorem fiskEmbeddedCRG_not_hasFixedVertexSequence :
    ¬ fiskEmbeddedCRG.HasFixedVertexSequence := by
  rw [hasFixedVertexSequence_def]
  intro hii
  have h := hii 2 [0, 1] (by simp [fiskEmbeddedRoutes]) [2] (by simp [fiskEmbeddedRoutes])
  rw [fiskEmbeddedCRG_graph, fiskEmbeddedCRG_origin, walkVertices_def, walkVertices_def] at h
  revert h; decide

/-- The series-parallel embedded Fisk routing game `fiskEmbeddedCRG` satisfies
`HasEdgeExchangeClosure`. -/
theorem fiskEmbeddedCRG_hasEdgeExchangeClosure : fiskEmbeddedCRG.HasEdgeExchangeClosure := by
  rw [hasEdgeExchangeClosure_def]
  intro h p₁ hp₁ p₂ hp₂ i j hsrc hdst
  rw [fiskEmbeddedCRG_graph] at hsrc hdst
  rw [fiskEmbeddedCRG_routes] at hp₁ hp₂ ⊢
  fin_cases h
  · simp only [fiskEmbeddedRoutes, Finset.mem_singleton] at hp₁ hp₂
    subst hp₁; subst hp₂
    fin_cases i <;> fin_cases j <;>
      first | decide | (exfalso; revert hsrc hdst; decide)
  · simp only [fiskEmbeddedRoutes, Finset.mem_singleton] at hp₁ hp₂
    subst hp₁; subst hp₂
    fin_cases i <;> fin_cases j <;>
      first | decide | (exfalso; revert hsrc hdst; decide)
  · simp only [fiskEmbeddedRoutes, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
      fin_cases i <;> fin_cases j <;>
      first | decide | (exfalso; revert hsrc hdst; decide)

attribute [nolint defsWithUnderscore] braessGraph braessCost braessRouteMid braessRouteTop
  braessRouteBot braessCRG braessGame braessStratMid braessStratTop braessStratBot
  braessDemand braessFlow fiskEmbeddedGraph fiskEmbeddedCost fiskEmbeddedRoutes
  fiskEmbeddedCRG fiskEmbeddedEquiv

end Papers.arxiv_2308_00434

