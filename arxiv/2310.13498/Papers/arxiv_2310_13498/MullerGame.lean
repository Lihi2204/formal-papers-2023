module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13498.ZielonkaTree
import Mathlib.Tactic.Linarith

/-!
# Muller Games and Product Reduction to Parity Games

Formalizes Section 2.4 (`lem:Muller to Parity reduction`) of Keya Prakash, *"Checking
History-Determinism is NP-hard for Parity Automata"* (`arXiv:2310.13498`): taking the product of a
finite Muller game with a deterministic parity automaton recognizing its Muller condition yields an
equivalent parity game with `m * n` vertices.

## Main definitions

* `Papers.arxiv_2310_13498.MullerGame`: finite bipartite Muller game on `m` vertices.
* `Papers.arxiv_2310_13498.productMullerParityGame`: product parity game of a Muller game and a
  deterministic parity automaton.

## Main results

* `Papers.arxiv_2310_13498.productMullerParityGame_equiv`: equivalence, well-formedness, and
  vertex count `m * n` for `productMullerParityGame` (`lem:Muller to Parity reduction`).
-/

public section

namespace Papers.arxiv_2310_13498

/-- A finite bipartite Muller game `(G, col, M)` on `m` vertices (§2.4). -/
structure MullerGame (C : Type*) [Fintype C] [DecidableEq C] where
  /-- Ownership vector (`false` = Adam, `true` = Eve); its length is `m`. -/
  owner : List Bool
  /-- Initial vertex (`v₀ ∈ V_∀`). -/
  init : ℕ
  /-- List of directed edges `(src, dst)` with colours in `C`. -/
  edges : List (ℕ × ℕ × C)
  /-- The Muller winning condition `(C, F)`. -/
  cond : MullerCondition C

/-- Well-formedness of a Muller game. -/
@[expose] def MullerGame.WellFormed {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) : Prop :=
  G.init < G.owner.length ∧
    G.owner.getD G.init true = false ∧
    (∀ e ∈ G.edges, e.1 < G.owner.length ∧ e.2.1 < G.owner.length ∧
      G.owner.getD e.1 false ≠ G.owner.getD e.2.1 false) ∧
    ∀ v < G.owner.length, ∃ e ∈ G.edges, e.1 = v

/-- Last vertex of a finite edge history in a Muller game. -/
@[expose] def MullerGame.lastVertex {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (h : List (Fin G.edges.length)) : ℕ :=
  match h.getLast? with
  | none => G.init
  | some i => (G.edges[i]).2.1

/-- The empty history in a Muller game ends at `G.init`. -/
@[simp] theorem MullerGame.lastVertex_nil {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) : G.lastVertex [] = G.init := rfl

/-- When `h.getLast? = none`, `G.lastVertex h = G.init`. -/
theorem MullerGame.lastVertex_of_getLast?_eq_none {C : Type*} [Fintype C] [DecidableEq C]
    {G : MullerGame C} {h : List (Fin G.edges.length)} (hgl : h.getLast? = none) :
    G.lastVertex h = G.init := by
  simp [lastVertex, hgl]

/-- When `h.getLast? = some i`, `G.lastVertex h = (G.edges[i]).2.1`. -/
theorem MullerGame.lastVertex_of_getLast?_eq_some {C : Type*} [Fintype C] [DecidableEq C]
    {G : MullerGame C} {h : List (Fin G.edges.length)} {i : Fin G.edges.length}
    (hgl : h.getLast? = some i) :
    G.lastVertex h = (G.edges[i]).2.1 := by
  simp [lastVertex, hgl]

/-- Valid finite edge history in a Muller game. -/
@[expose] def MullerGame.IsHistory {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (h : List (Fin G.edges.length)) : Prop :=
  ∀ k (hk : k < h.length),
    (G.edges[h[k]]).1 =
      match k with
      | 0 => G.init
      | j + 1 => (G.edges[h[j]]).2.1

/-- Characterization of `MullerGame.IsHistory`. -/
theorem MullerGame.isHistory_iff {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (h : List (Fin G.edges.length)) :
    G.IsHistory h ↔
      ∀ k (hk : k < h.length),
        (G.edges[h[k]]).1 =
          match k with
          | 0 => G.init
          | j + 1 => (G.edges[h[j]]).2.1 := Iff.rfl

/-- Valid infinite play in a Muller game. -/
@[expose] def MullerGame.IsPlay {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (ρ : ℕ → Fin G.edges.length) : Prop :=
  (G.edges[ρ 0]).1 = G.init ∧ ∀ n, (G.edges[ρ (n + 1)]).1 = (G.edges[ρ n]).2.1

/-- Eve wins the Muller game `G`. -/
@[expose] def MullerGame.EveWins {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) : Prop :=
  ∃ σ : List (Fin G.edges.length) → Fin G.edges.length,
    (∀ h, G.IsHistory h → G.owner.getD (G.lastVertex h) false = true →
      (G.edges[σ h]).1 = G.lastVertex h) ∧
    ∀ ρ, G.IsPlay ρ →
      (∀ n, G.owner.getD (G.edges[ρ n]).1 false = true →
        ρ n = σ (List.ofFn fun i : Fin n ↦ ρ i.1)) →
      SatisfiesMuller G.cond fun n ↦ (G.edges[ρ n]).2.2

/-- Product parity game `G'` obtained by taking the product of a Muller game `G` with a
deterministic parity automaton `(Q, q₀, δ, Ω)` recognizing `G.cond` (§2.4,
`lem:Muller to Parity reduction`). Vertices are encoded as `v * n + q` (`m * n` vertices). -/
@[expose] def productMullerParityGame {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (n : ℕ) (q₀ : ℕ) (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) : ParityGame where
  owner := (List.range G.owner.length).flatMap fun v ↦
    List.replicate n (G.owner.getD v false)
  init := G.init * n + q₀
  edges := (List.range n).flatMap fun q ↦
    G.edges.map fun e ↦
      let (q', p) := step q e.2.2
      ParityEdge.mk (e.1 * n + q) (e.2.1 * n + q') p
  maxPrio := maxP

/-- Ownership vector of `productMullerParityGame`. -/
theorem productMullerParityGame_owner_eq {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (n q₀ : ℕ) (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) :
    (productMullerParityGame G n q₀ step maxP).owner =
      (List.range G.owner.length).flatMap fun v ↦ List.replicate n (G.owner.getD v false) := rfl

/-- Initial vertex of `productMullerParityGame`. -/
@[simp] theorem productMullerParityGame_init {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (n q₀ : ℕ) (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) :
    (productMullerParityGame G n q₀ step maxP).init = G.init * n + q₀ := rfl

/-- Edge list of `productMullerParityGame`. -/
theorem productMullerParityGame_edges_eq {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (n q₀ : ℕ) (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) :
    (productMullerParityGame G n q₀ step maxP).edges =
      (List.range n).flatMap fun q ↦
        G.edges.map fun e ↦
          let (q', p) := step q e.2.2
          ParityEdge.mk (e.1 * n + q) (e.2.1 * n + q') p := rfl

/-- Maximum priority of `productMullerParityGame`. -/
@[simp] theorem productMullerParityGame_maxPrio {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (n q₀ : ℕ) (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) :
    (productMullerParityGame G n q₀ step maxP).maxPrio = maxP := rfl

/-- Vertex count of `productMullerParityGame` is `m * n`. -/
theorem productMullerParityGame_numVertices {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (n q₀ : ℕ) (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) :
    (productMullerParityGame G n q₀ step maxP).owner.length = G.owner.length * n := by
  simp [productMullerParityGame, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Edge count of `productMullerParityGame` is `n * G.edges.length`. -/
theorem productMullerParityGame_numEdges {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) (n q₀ : ℕ) (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) :
    (productMullerParityGame G n q₀ step maxP).edges.length = n * G.edges.length := by
  simp [productMullerParityGame, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Ownership of vertex `v * n + q` in `productMullerParityGame` equals ownership of `v` in `G`. -/
theorem productMullerParityGame_owner {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) {n q₀ v q : ℕ} (hv : v < G.owner.length) (hq : q < n)
    (step : ℕ → C → ℕ × ℕ) (maxP : ℕ) (d : Bool) :
    (productMullerParityGame G n q₀ step maxP).owner.getD (v * n + q) d =
      G.owner.getD v false := by
  have hlen : v * n + q < (productMullerParityGame G n q₀ step maxP).owner.length := by
    rw [productMullerParityGame_numVertices]; nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hflat : ∀ (m : ℕ) (f : ℕ → Bool) (v q : ℕ) (hv : v < m) (hq : q < n)
      (h : v * n + q < ((List.range m).flatMap fun i ↦ List.replicate n (f i)).length),
      ((List.range m).flatMap fun i ↦ List.replicate n (f i))[v * n + q] = f v := by
    intro m f
    induction m with
    | zero => intro _ _ hv; omega
    | succ m ih =>
      intro v q hv hq h
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h ⊢
      have hlen_l : ((List.range m).flatMap fun i ↦ List.replicate n (f i)).length = m * n := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate]
      by_cases hvm : v < m
      · rw [List.getElem_append_left (by rw [hlen_l]; nlinarith)]
        exact ih v q hvm hq (by rw [hlen_l]; nlinarith)
      · have hveq : v = m := by omega
        subst hveq
        rw [List.getElem_append_right (by rw [hlen_l]; omega)]
        simp [hlen_l]
  exact hflat G.owner.length (fun i ↦ G.owner.getD i false) v q hv hq hlen

private theorem div_mod_prod {n a b : ℕ} (hn : 0 < n) (hb : b < n) :
    (a * n + b) / n = a ∧ (a * n + b) % n = b :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero],
   by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]⟩

private theorem productMullerParityGame_edge_get {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) {n q₀ : ℕ} (step : ℕ → C → ℕ × ℕ) (maxP : ℕ)
    {q i : ℕ} (hq : q < n) (hi : i < G.edges.length)
    (hidx : q * G.edges.length + i < (productMullerParityGame G n q₀ step maxP).edges.length) :
    (productMullerParityGame G n q₀ step maxP).edges[q * G.edges.length + i] =
      ParityEdge.mk ((G.edges[i]).1 * n + q)
        ((G.edges[i]).2.1 * n + (step q (G.edges[i]).2.2).1)
        (step q (G.edges[i]).2.2).2 := by
  have hflat : ∀ (k q : ℕ) (hq : q < k) (hidx : q * G.edges.length + i <
      ((List.range k).flatMap fun q' ↦ G.edges.map fun e ↦
        let (q'', p) := step q' e.2.2
        ParityEdge.mk (e.1 * n + q') (e.2.1 * n + q'') p).length),
      ((List.range k).flatMap fun q' ↦ G.edges.map fun e ↦
        let (q'', p) := step q' e.2.2
        ParityEdge.mk (e.1 * n + q') (e.2.1 * n + q'') p)[q * G.edges.length + i] =
        ParityEdge.mk ((G.edges[i]).1 * n + q)
          ((G.edges[i]).2.1 * n + (step q (G.edges[i]).2.2).1)
          (step q (G.edges[i]).2.2).2 := by
    intro k
    induction k with
    | zero => intro _ hq; omega
    | succ k ih =>
      intro q hq hidx
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hidx ⊢
      have hlen_l : ((List.range k).flatMap fun q' ↦ G.edges.map fun e ↦
          let (q'', p) := step q' e.2.2
          ParityEdge.mk (e.1 * n + q') (e.2.1 * n + q'') p).length = k * G.edges.length := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate]
      by_cases hqk : q < k
      · rw [List.getElem_append_left (by rw [hlen_l]; have : q + 1 ≤ k := hqk; nlinarith)]
        exact ih q hqk (by rw [hlen_l]; have : q + 1 ≤ k := hqk; nlinarith)
      · have hqeq : q = k := by omega
        subst hqeq
        rw [List.getElem_append_right (by rw [hlen_l]; omega)]
        simp [hlen_l]
  exact hflat n q hq hidx

private theorem productMullerParityGame_proj_spec {C : Type*} [Fintype C] [DecidableEq C]
    (G : MullerGame C) {n q₀ : ℕ} (step : ℕ → C → ℕ × ℕ) (maxP : ℕ)
    (hpos : 0 < G.edges.length)
    (j : Fin (productMullerParityGame G n q₀ step maxP).edges.length) :
    let q := j.1 / G.edges.length
    let i : Fin G.edges.length := ⟨j.1 % G.edges.length, Nat.mod_lt _ hpos⟩
    (productMullerParityGame G n q₀ step maxP).edges[j] =
      ParityEdge.mk ((G.edges[i]).1 * n + q)
        ((G.edges[i]).2.1 * n + (step q (G.edges[i]).2.2).1)
        (step q (G.edges[i]).2.2).2 := by
  intro q i
  have hElen := productMullerParityGame_numEdges G n q₀ step maxP
  have hq : q < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hElen]; exact j.2)
  have hdiv : q * G.edges.length + i.1 = j.1 := by
    have := Nat.div_add_mod j.1 G.edges.length; dsimp only [q, i]; linarith
  have hidx : q * G.edges.length + i.1 <
      (productMullerParityGame G n q₀ step maxP).edges.length := by
    rw [hdiv]; exact j.2
  have hg := productMullerParityGame_edge_get G step maxP hq i.2 hidx
  have hget : (productMullerParityGame G n q₀ step maxP).edges[j] =
      (productMullerParityGame G n q₀ step maxP).edges[q * G.edges.length + i.1]'hidx := by
    have hcongr : ∀ {a b : ℕ} (ha : a < (productMullerParityGame G n q₀ step maxP).edges.length)
        (hb : b < (productMullerParityGame G n q₀ step maxP).edges.length), a = b →
        (productMullerParityGame G n q₀ step maxP).edges[a]'ha =
          (productMullerParityGame G n q₀ step maxP).edges[b]'hb := by
      rintro a _ ha hb rfl; rfl
    exact hcongr j.2 hidx hdiv.symm
  rw [hget]
  exact hg

private theorem productMullerParityGame_wellFormed {C : Type*} [Fintype C] [DecidableEq C]
    {G : MullerGame C} (hG : G.WellFormed) {n q₀ maxP : ℕ} {step : ℕ → C → ℕ × ℕ}
    (hn : 0 < n) (hq₀ : q₀ < n)
    (hstep_lt : ∀ q < n, ∀ c, (step q c).1 < n ∧ (step q c).2 ≤ maxP) :
    (productMullerParityGame G n q₀ step maxP).WellFormed := by
  have hlen := productMullerParityGame_numVertices G n q₀ step maxP
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [productMullerParityGame] at hlen ⊢; rw [hlen]; have := hG.1; nlinarith
  · change (productMullerParityGame G n q₀ step maxP).owner.getD (G.init * n + q₀) true = false
    rw [productMullerParityGame_owner G hG.1 hq₀ step maxP true]
    have := hG.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1] at this ⊢
    simpa using this
  · intro e he
    simp only [productMullerParityGame, List.mem_flatMap, List.mem_range, List.mem_map] at he
    obtain ⟨q, hq, e₀, he₀, rfl⟩ := he
    have h0 := hG.2.2.1 e₀ he₀
    have hs := hstep_lt q hq e₀.2.2
    refine ⟨by rw [hlen]; nlinarith, by rw [hlen]; nlinarith, ?_, hs.2⟩
    rw [productMullerParityGame_owner G h0.1 hq step maxP false,
      productMullerParityGame_owner G h0.2.1 hs.1 step maxP false]
    exact h0.2.2
  · intro w hw
    rw [hlen] at hw
    have hv : w / n < G.owner.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hq : w % n < n := Nat.mod_lt _ hn
    obtain ⟨e₀, he₀, hsrc⟩ := hG.2.2.2 (w / n) hv
    refine ⟨_, List.mem_flatMap.mpr ⟨w % n, List.mem_range.mpr hq,
      List.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩, ?_⟩
    simp only [hsrc]
    have := Nat.div_add_mod w n
    linarith

private theorem productMullerParityGame_play_proj {C : Type*} [Fintype C] [DecidableEq C]
    {G : MullerGame C} {n q₀ maxP : ℕ} {step : ℕ → C → ℕ × ℕ}
    (hn : 0 < n) (hq₀ : q₀ < n) (hpos : 0 < G.edges.length)
    (hstep_lt : ∀ q < n, ∀ c, (step q c).1 < n ∧ (step q c).2 ≤ maxP)
    (ρ' : ℕ → Fin (productMullerParityGame G n q₀ step maxP).edges.length)
    (hρ' : (productMullerParityGame G n q₀ step maxP).IsPlay ρ') :
    let ρ : ℕ → Fin G.edges.length := fun k ↦ ⟨(ρ' k).1 % G.edges.length, Nat.mod_lt _ hpos⟩
    let st : ℕ → ℕ := Nat.rec q₀ fun k q ↦ (step q (G.edges[ρ k]).2.2).1
    G.IsPlay ρ ∧
      (∀ k, (ρ' k).1 / G.edges.length = st k) ∧
      (∀ k, ((productMullerParityGame G n q₀ step maxP).edges[ρ' k]).prio =
        (step (st k) (G.edges[ρ k]).2.2).2) := by
  intro ρ st
  have hElen := productMullerParityGame_numEdges G n q₀ step maxP
  have hst_lt : ∀ k, st k < n := fun k ↦ by
    induction k with
    | zero => exact hq₀
    | succ k ih => exact (hstep_lt _ ih _).1
  have hdiv_eq : ∀ k, (ρ' k).1 / G.edges.length = st k ∧
      (match k with | 0 => G.init | j + 1 => (G.edges[ρ j]).2.1) = (G.edges[ρ k]).1 := by
    intro k
    induction k with
    | zero =>
      have h0 := hρ'.1
      rw [productMullerParityGame_proj_spec G step maxP hpos (ρ' 0)] at h0
      dsimp only [productMullerParityGame] at h0
      have hq0_lt : (ρ' 0).1 / G.edges.length < n :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hElen]; exact (ρ' 0).2)
      have hmod := congrArg (· % n) h0
      have hdiv := congrArg (· / n) h0
      rw [(div_mod_prod hn hq0_lt).2, (div_mod_prod hn hq₀).2] at hmod
      rw [(div_mod_prod hn hq0_lt).1, (div_mod_prod hn hq₀).1] at hdiv
      exact ⟨hmod, hdiv.symm⟩
    | succ k ih =>
      have hk := hρ'.2 k
      rw [productMullerParityGame_proj_spec G step maxP hpos (ρ' (k + 1)),
        productMullerParityGame_proj_spec G step maxP hpos (ρ' k)] at hk
      dsimp only at hk
      change (G.edges[ρ (k + 1)]).1 * n + (ρ' (k + 1)).1 / G.edges.length =
        (G.edges[ρ k]).2.1 * n + (step ((ρ' k).1 / G.edges.length) (G.edges[ρ k]).2.2).1 at hk
      rw [ih.1] at hk
      have hq1_lt : (ρ' (k + 1)).1 / G.edges.length < n :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hElen]; exact (ρ' (k + 1)).2)
      have hq2_lt : (step (st k) (G.edges[ρ k]).2.2).1 < n := (hstep_lt _ (hst_lt k) _).1
      have hmod := congrArg (· % n) hk
      have hdiv := congrArg (· / n) hk
      rw [(div_mod_prod hn hq1_lt).2, (div_mod_prod hn hq2_lt).2] at hmod
      rw [(div_mod_prod hn hq1_lt).1, (div_mod_prod hn hq2_lt).1] at hdiv
      exact ⟨hmod, hdiv.symm⟩
  refine ⟨⟨(hdiv_eq 0).2.symm, fun k ↦ (hdiv_eq (k + 1)).2.symm⟩,
    fun k ↦ (hdiv_eq k).1, fun k ↦ ?_⟩
  rw [productMullerParityGame_proj_spec G step maxP hpos (ρ' k)]
  dsimp only
  rw [(hdiv_eq k).1]

private theorem productMullerParityGame_eveWins_mp {C : Type*} [Fintype C] [DecidableEq C]
    {G : MullerGame C} (hG : G.WellFormed) {n q₀ maxP : ℕ} {step : ℕ → C → ℕ × ℕ}
    (hn : 0 < n) (hq₀ : q₀ < n) (hpos : 0 < G.edges.length)
    (hstep_lt : ∀ q < n, ∀ c, (step q c).1 < n ∧ (step q c).2 ≤ maxP)
    (hacc : ∀ w : ℕ → C,
      let st : ℕ → ℕ := Nat.rec q₀ fun k q ↦ (step q (w k)).1
      SatisfiesParity (fun k ↦ (step (st k) (w k)).2) ↔ SatisfiesMuller G.cond w)
    (hwin : G.EveWins) :
    (productMullerParityGame G n q₀ step maxP).EveWins := by
  let G' := productMullerParityGame G n q₀ step maxP
  have hElen := productMullerParityGame_numEdges G n q₀ step maxP
  let runQ : List (Fin G.edges.length) → ℕ :=
    fun h ↦ h.foldl (fun q i ↦ (step q (G.edges[i]).2.2).1) q₀
  have hrunQ_lt : ∀ h, runQ h < n := fun h ↦ by
    suffices ∀ init < n, h.foldl (fun q i ↦ (step q (G.edges[i]).2.2).1) init < n from
      this q₀ hq₀
    induction h with
    | nil => intro init hi; exact hi
    | cons a l ih => intro init hi; exact ih _ (hstep_lt init hi _).1
  let projEdge : Fin G'.edges.length → Fin G.edges.length := fun j ↦
    ⟨j.1 % G.edges.length, Nat.mod_lt _ hpos⟩
  let liftEdge (q : ℕ) (hq : q < n) (i : Fin G.edges.length) : Fin G'.edges.length :=
    ⟨q * G.edges.length + i.1, by rw [hElen]; nlinarith [i.2]⟩
  obtain ⟨σ, hσ_val, hσ_win⟩ := hwin
  let σ' : G'.Strategy := fun h' ↦
    let h := h'.map projEdge
    liftEdge (runQ h) (hrunQ_lt h) (σ h)
  refine ⟨σ', ?_, ?_⟩
  · intro h' hh' ho'
    have hsync : ∀ (l : List (Fin G'.edges.length)), G'.IsHistory l →
        G.IsHistory (l.map projEdge) ∧
          G'.lastVertex l = G.lastVertex (l.map projEdge) * n + runQ (l.map projEdge) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; exact ⟨fun k hk ↦ by simp at hk, rfl⟩
      | append_singleton l e ih =>
        intro hl
        have hl_pre : G'.IsHistory l := fun k hk ↦ by
          have hstep := hl k (by simp; omega)
          cases k with
          | zero => simpa only [List.getElem_append_left hk] using hstep
          | succ j =>
            simpa only [List.getElem_append_left hk,
              List.getElem_append_left (show j < l.length by omega)] using hstep
        obtain ⟨hhist, hlast⟩ := ih hl_pre
        have hlast_eq : (G'.edges[e]).src = G'.lastVertex l := by
          cases l using List.reverseRecOn with
          | nil => simpa using hl 0 (by simp)
          | append_singleton l₀ e₀ =>
            have he_src := hl (l₀.length + 1) (by simp)
            simp only [List.length_append, List.length_singleton,
              List.getElem_append_right (show (l₀ ++ [e₀]).length ≤ l₀.length + 1 by simp),
              List.getElem_singleton,
              List.getElem_append_left (show l₀.length < (l₀ ++ [e₀]).length by simp),
              List.getElem_append_right (show l₀.length ≤ l₀.length from le_rfl),
              Nat.sub_self] at he_src
            rw [ParityGame.lastVertex_append_singleton]
            exact he_src
        rw [hlast, productMullerParityGame_proj_spec G step maxP hpos e] at hlast_eq
        dsimp only at hlast_eq
        have hqe_lt : e.1 / G.edges.length < n :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hElen]; exact e.2)
        have hrq_lt := hrunQ_lt (l.map projEdge)
        have hmod := congrArg (· % n) hlast_eq
        have hdiv := congrArg (· / n) hlast_eq
        rw [(div_mod_prod hn hqe_lt).2, (div_mod_prod hn hrq_lt).2] at hmod
        rw [(div_mod_prod hn hqe_lt).1, (div_mod_prod hn hrq_lt).1] at hdiv
        refine ⟨?_, ?_⟩
        · intro k hk
          simp only [List.map_append, List.map_singleton, List.length_append, List.length_map,
            List.length_singleton] at hk ⊢
          cases k with
          | zero =>
            cases l with
            | nil => simpa [MullerGame.lastVertex] using hdiv
            | cons a as =>
              simp only [List.map_cons, List.cons_append, List.getElem_cons_zero]
              exact hhist 0 (by simp)
          | succ j =>
            by_cases hjl : j + 1 < l.length
            · simp only [
                List.getElem_append_left (show j + 1 < (l.map projEdge).length by simp; omega),
                List.getElem_append_left (show j < (l.map projEdge).length by simp; omega)]
              exact hhist (j + 1) (by simpa using hjl)
            · have hlen_l : l.length = j + 1 := by omega
              have hl_ne : l.map projEdge ≠ [] := by
                simp [List.ne_nil_of_length_eq_add_one hlen_l]
              simp only [
                List.getElem_append_right (show (l.map projEdge).length ≤ j + 1 by simp; omega),
                show j + 1 - (l.map projEdge).length = 0 by simp; omega, List.getElem_singleton,
                List.getElem_append_left (show j < (l.map projEdge).length by simp; omega)]
              have hlv : G.lastVertex (l.map projEdge) =
                  (G.edges[(l.map projEdge)[j]'(by simp; omega)]).2.1 := by
                unfold MullerGame.lastVertex
                rw [List.getLast?_eq_some_getLast hl_ne, List.getLast_eq_getElem]
                simp [hlen_l]
              rwa [← hlv]
        · simp only [ParityGame.lastVertex_append_singleton, MullerGame.lastVertex,
            List.map_append, List.map_singleton, List.getLast?_concat, runQ, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
          rw [productMullerParityGame_proj_spec G step maxP hpos e]
          dsimp only
          rw [hmod]
    obtain ⟨hhist, hlast⟩ := hsync h' hh'
    have hv_lt : G.lastVertex (h'.map projEdge) < G.owner.length := by
      unfold MullerGame.lastVertex
      cases hlast_h : (h'.map projEdge).getLast? with
      | none => exact hG.1
      | some i => exact (hG.2.2.1 _ (List.getElem_mem i.2)).2.1
    rw [hlast] at ho'
    have ho_G : G.owner.getD (G.lastVertex (h'.map projEdge)) false = true := by
      rwa [productMullerParityGame_owner G hv_lt (hrunQ_lt _) step maxP false] at ho'
    have hsrc_G := hσ_val (h'.map projEdge) hhist ho_G
    have hlt_e : runQ (h'.map projEdge) * G.edges.length + (σ (h'.map projEdge)).1 <
        G'.edges.length := (liftEdge (runQ (h'.map projEdge)) (hrunQ_lt _) _).2
    have heq_e : G'.edges[σ' h'] =
        G'.edges[runQ (h'.map projEdge) * G.edges.length + (σ (h'.map projEdge)).1]'hlt_e := rfl
    rw [heq_e, productMullerParityGame_edge_get G step maxP (hrunQ_lt _) (σ _).2 hlt_e]
    have hge : G.edges[(σ (h'.map projEdge)).1] = G.edges[σ (h'.map projEdge)] := rfl
    rw [hge, hsrc_G, hlast]
  · intro ρ' hρ' hfol'
    obtain ⟨hplayG, _, hprio_eq⟩ :=
      productMullerParityGame_play_proj hn hq₀ hpos hstep_lt ρ' hρ'
    have hfolG : ∀ k, G.owner.getD (G.edges[projEdge (ρ' k)]).1 false = true →
        projEdge (ρ' k) = σ (List.ofFn fun i : Fin k ↦ projEdge (ρ' i.1)) := by
      intro k hoG
      let i0 : Fin G.edges.length := ⟨(ρ' k).1 % G.edges.length, Nat.mod_lt _ hpos⟩
      have hsrc_lt : (G.edges[i0]).1 < G.owner.length := (hG.2.2.1 _ (List.getElem_mem i0.2)).1
      have hqk_lt : (ρ' k).1 / G.edges.length < n :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hElen]; exact (ρ' k).2)
      have ho' : G'.owner.getD (G'.edges[ρ' k]).src false = true := by
        rw [productMullerParityGame_proj_spec G step maxP hpos (ρ' k)]
        dsimp only [G']
        change (productMullerParityGame G n q₀ step maxP).owner.getD
          ((G.edges[i0]).1 * n + (ρ' k).1 / G.edges.length) false = true
        rw [productMullerParityGame_owner G hsrc_lt hqk_lt step maxP false]
        exact hoG
      have hf := hfol' k ho'
      have hmap_ofFn : (List.ofFn fun i : Fin k ↦ ρ' i.1).map projEdge =
          List.ofFn fun i : Fin k ↦ projEdge (ρ' i.1) := by
        simp [List.map_ofFn, Function.comp_def]
      dsimp only [σ', liftEdge] at hf
      rw [hmap_ofFn] at hf
      apply Fin.ext
      have := congrArg (fun j : Fin G'.edges.length ↦ j.1 % G.edges.length) hf
      dsimp only [projEdge]
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (σ _).2]
    have hwinG := hσ_win (fun k ↦ projEdge (ρ' k)) hplayG hfolG
    have hwinP := (hacc (fun k ↦ (G.edges[projEdge (ρ' k)]).2.2)).mpr hwinG
    rw [ParityGame.eveWinsPlay_iff]
    convert hwinP using 1
    ext k
    exact hprio_eq k

private theorem productMullerParityGame_eveWins_mpr {C : Type*} [Fintype C] [DecidableEq C]
    {G : MullerGame C} (hG : G.WellFormed) {n q₀ maxP : ℕ} {step : ℕ → C → ℕ × ℕ}
    (hn : 0 < n) (hq₀ : q₀ < n) (hpos : 0 < G.edges.length)
    (hstep_lt : ∀ q < n, ∀ c, (step q c).1 < n ∧ (step q c).2 ≤ maxP)
    (hacc : ∀ w : ℕ → C,
      let st : ℕ → ℕ := Nat.rec q₀ fun k q ↦ (step q (w k)).1
      SatisfiesParity (fun k ↦ (step (st k) (w k)).2) ↔ SatisfiesMuller G.cond w)
    (hwin' : (productMullerParityGame G n q₀ step maxP).EveWins) :
    G.EveWins := by
  let G' := productMullerParityGame G n q₀ step maxP
  have hElen := productMullerParityGame_numEdges G n q₀ step maxP
  let runQ : List (Fin G.edges.length) → ℕ :=
    fun h ↦ h.foldl (fun q i ↦ (step q (G.edges[i]).2.2).1) q₀
  have hrunQ_lt : ∀ h, runQ h < n := fun h ↦ by
    suffices ∀ init < n, h.foldl (fun q i ↦ (step q (G.edges[i]).2.2).1) init < n from
      this q₀ hq₀
    induction h with
    | nil => intro init hi; exact hi
    | cons a l ih => intro init hi; exact ih _ (hstep_lt init hi _).1
  let projEdge : Fin G'.edges.length → Fin G.edges.length := fun j ↦
    ⟨j.1 % G.edges.length, Nat.mod_lt _ hpos⟩
  let liftEdge (q : ℕ) (hq : q < n) (i : Fin G.edges.length) : Fin G'.edges.length :=
    ⟨q * G.edges.length + i.1, by rw [hElen]; nlinarith [i.2]⟩
  obtain ⟨σ', hσ'_val, hσ'_win⟩ := hwin'
  let liftFold : List (Fin G.edges.length) → ℕ × List (Fin G'.edges.length) := fun h ↦
    h.foldl (fun (acc : ℕ × List (Fin G'.edges.length)) i ↦
      if hq : acc.1 < n then
        ((step acc.1 (G.edges[i]).2.2).1, acc.2 ++ [liftEdge acc.1 hq i])
      else acc) (q₀, [])
  let liftHist : List (Fin G.edges.length) → List (Fin G'.edges.length) := fun h ↦ (liftFold h).2
  have hlift_spec : ∀ h, G.IsHistory h →
      (liftFold h).1 = runQ h ∧ G'.IsHistory (liftHist h) ∧
        G'.lastVertex (liftHist h) = G.lastVertex h * n + runQ h := by
    intro h
    induction h using List.reverseRecOn with
    | nil => intro _; exact ⟨rfl, fun k hk ↦ by simp [liftHist, liftFold] at hk, rfl⟩
    | append_singleton h e ih =>
      intro hh
      have hh_pre : G.IsHistory h := fun k hk ↦ by
        have h1 := hh k (by simp; omega)
        cases k with
        | zero => simpa only [List.getElem_append_left hk] using h1
        | succ j =>
          simpa only [List.getElem_append_left hk,
            List.getElem_append_left (show j < h.length by omega)] using h1
      obtain ⟨hq_eq, hhist', hlast'⟩ := ih hh_pre
      have hq_lt : runQ h < n := hrunQ_lt h
      have he_src : (G.edges[e]).1 = G.lastVertex h := by
        cases h using List.reverseRecOn with
        | nil => simpa [MullerGame.lastVertex] using hh 0 (by simp)
        | append_singleton h₀ e₀ =>
          have h1 := hh (h₀.length + 1) (by simp)
          simp only [List.length_append, List.length_singleton,
            List.getElem_append_right (show (h₀ ++ [e₀]).length ≤ h₀.length + 1 by simp),
            List.getElem_singleton,
            List.getElem_append_left (show h₀.length < (h₀ ++ [e₀]).length by simp),
            List.getElem_append_right (show h₀.length ≤ h₀.length from le_rfl),
            Nat.sub_self] at h1
          unfold MullerGame.lastVertex
          rw [List.getLast?_concat]
          exact h1
      have hfold_step : liftFold (h ++ [e]) =
          ((step (runQ h) (G.edges[e]).2.2).1, liftHist h ++ [liftEdge (runQ h) hq_lt e]) := by
        simp only [liftFold, liftHist, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hq_eq, dite_eq_left hq_lt]
      have hhist_step : liftHist (h ++ [e]) = liftHist h ++ [liftEdge (runQ h) hq_lt e] :=
        congrArg Prod.snd hfold_step
      have hlt_e : runQ h * G.edges.length + e.1 < G'.edges.length :=
        (liftEdge (runQ h) hq_lt e).2
      have hedge_e : G'.edges[liftEdge (runQ h) hq_lt e] =
          ParityEdge.mk ((G.edges[e]).1 * n + runQ h)
            ((G.edges[e]).2.1 * n + (step (runQ h) (G.edges[e]).2.2).1)
            (step (runQ h) (G.edges[e]).2.2).2 :=
        productMullerParityGame_edge_get G step maxP hq_lt e.2 hlt_e
      refine ⟨?_, ?_, ?_⟩
      · rw [congrArg Prod.fst hfold_step]
        simp [runQ]
      · rw [hhist_step]
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        cases k with
        | zero =>
          change G'.edges[(liftHist h ++ [liftEdge (runQ h) hq_lt e])[0]'(by simp)].src = G'.init
          by_cases hl' : liftHist h = []
          · simp only [hl', List.nil_append, List.getElem_singleton]
            rw [hedge_e]
            rw [hl'] at hlast'
            change (G.edges[e]).1 * n + runQ h = G'.init
            rw [he_src]
            exact hlast'.symm
          · have hpos' : 0 < (liftHist h).length := List.length_pos_iff.mpr hl'
            simp only [List.getElem_append_left hpos']
            exact hhist' 0 hpos'
        | succ j =>
          by_cases hjl : j + 1 < (liftHist h).length
          · simp only [List.getElem_append_left hjl,
              List.getElem_append_left (show j < (liftHist h).length by omega)]
            exact hhist' (j + 1) hjl
          · have hlen_l' : (liftHist h).length = j + 1 := by omega
            have hl'_ne : liftHist h ≠ [] := List.ne_nil_of_length_eq_add_one hlen_l'
            simp only [List.getElem_append_right (show (liftHist h).length ≤ j + 1 by omega),
              show j + 1 - (liftHist h).length = 0 by omega, List.getElem_singleton,
              List.getElem_append_left (show j < (liftHist h).length by omega)]
            rw [hedge_e]
            have hlv : G'.lastVertex (liftHist h) = (G'.edges[(liftHist h)[j]'(by omega)]).dst := by
              rw [ParityGame.lastVertex_eq_getLast hl'_ne]
              simp [List.getLast_eq_getElem, hlen_l']
            simp only [he_src, ← hlv, hlast']
      · rw [hhist_step]
        simp only [ParityGame.lastVertex_append_singleton, MullerGame.lastVertex,
          List.getLast?_concat, runQ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hedge_e]
  let σ : List (Fin G.edges.length) → Fin G.edges.length := fun h ↦ projEdge (σ' (liftHist h))
  refine ⟨σ, ?_, ?_⟩
  · intro h hh ho
    obtain ⟨_, hhist', hlast'⟩ := hlift_spec h hh
    have hv_lt : G.lastVertex h < G.owner.length := by
      unfold MullerGame.lastVertex
      cases hlast_h : h.getLast? with
      | none => exact hG.1
      | some i => exact (hG.2.2.1 _ (List.getElem_mem i.2)).2.1
    have ho' : G'.owner.getD (G'.lastVertex (liftHist h)) false = true := by
      dsimp only [G']
      rw [hlast', productMullerParityGame_owner G hv_lt (hrunQ_lt h) step maxP false]
      exact ho
    have hsrc' := hσ'_val (liftHist h) hhist' ho'
    rw [productMullerParityGame_proj_spec G step maxP hpos (σ' (liftHist h)), hlast'] at hsrc'
    dsimp only at hsrc'
    have hq1_lt : (σ' (liftHist h)).1 / G.edges.length < n :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hElen]; exact (σ' (liftHist h)).2)
    have hq2_lt := hrunQ_lt h
    have hdiv := congrArg (· / n) hsrc'
    rw [(div_mod_prod hn hq1_lt).1, (div_mod_prod hn hq2_lt).1] at hdiv
    exact hdiv
  · intro ρ hρ hfol
    let st : ℕ → ℕ := Nat.rec q₀ fun k q ↦ (step q (G.edges[ρ k]).2.2).1
    have hst_lt : ∀ k, st k < n := fun k ↦ by
      induction k with
      | zero => exact hq₀
      | succ k ih => exact (hstep_lt _ ih _).1
    let ρ' : ℕ → Fin G'.edges.length := fun k ↦ liftEdge (st k) (hst_lt k) (ρ k)
    have hρ'_edge : ∀ k, G'.edges[ρ' k] =
        ParityEdge.mk ((G.edges[ρ k]).1 * n + st k)
          ((G.edges[ρ k]).2.1 * n + (step (st k) (G.edges[ρ k]).2.2).1)
          (step (st k) (G.edges[ρ k]).2.2).2 := fun k ↦
      productMullerParityGame_edge_get G step maxP (hst_lt k) (ρ k).2 (ρ' k).2
    have hplay' : G'.IsPlay ρ' := by
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [hρ'_edge 0]
        change (G.edges[ρ 0]).1 * n + q₀ = G.init * n + q₀
        rw [hρ.1]
      · rw [hρ'_edge (k + 1), hρ'_edge k]
        change (G.edges[ρ (k + 1)]).1 * n + (step (st k) (G.edges[ρ k]).2.2).1 =
          (G.edges[ρ k]).2.1 * n + (step (st k) (G.edges[ρ k]).2.2).1
        rw [hρ.2 k]
    have hlift_ofFn : ∀ k, liftHist (List.ofFn fun i : Fin k ↦ ρ i.1) =
        List.ofFn fun i : Fin k ↦ ρ' i.1 := by
      intro k
      suffices liftFold (List.ofFn fun i : Fin k ↦ ρ i.1) =
          (st k, List.ofFn fun i : Fin k ↦ ρ' i.1) from congrArg Prod.snd this
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [liftFold] at ih ⊢
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        simp only [Fin.val_castSucc, Fin.val_last]
        simp only [ih, hst_lt k, ↓reduceDIte, List.ofFn_succ', List.concat_eq_append,
          Fin.val_castSucc, Fin.val_last]
        rfl
    have hfol' : G'.FollowsEveStrategy σ' ρ' := by
      intro k ho'
      rw [hρ'_edge k] at ho'
      have hsrc_lt : (G.edges[ρ k]).1 < G.owner.length := (hG.2.2.1 _ (List.getElem_mem (ρ k).2)).1
      dsimp only [G'] at ho'
      rw [productMullerParityGame_owner G hsrc_lt (hst_lt k) step maxP false] at ho'
      have hfk := hfol k ho'
      have hh_k : G.IsHistory (List.ofFn fun i : Fin k ↦ ρ i.1) := fun j hj ↦ by
        simp only [List.length_ofFn] at hj
        simp only [List.getElem_ofFn]
        cases j with
        | zero => exact hρ.1
        | succ m => exact hρ.2 m
      obtain ⟨_, hhist', hlast'⟩ := hlift_spec (List.ofFn fun i : Fin k ↦ ρ i.1) hh_k
      have hrunQ_st : ∀ m, runQ (List.ofFn fun i : Fin m ↦ ρ i.1) = st m := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [runQ, List.ofFn_succ', List.concat_eq_append, List.foldl_append,
            List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]
          exact congrArg (fun q ↦ (step q _).1) ih
      have hlv_eq : G.lastVertex (List.ofFn fun i : Fin k ↦ ρ i.1) = (G.edges[ρ k]).1 := by
        cases k with
        | zero => exact hρ.1.symm
        | succ m =>
          unfold MullerGame.lastVertex
          rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]
          exact (hρ.2 m).symm
      have ho'_h : G'.owner.getD (G'.lastVertex (liftHist (List.ofFn fun i : Fin k ↦ ρ i.1)))
          false = true := by
        dsimp only [G']
        rw [hlast', hlv_eq, hrunQ_st k,
          productMullerParityGame_owner G hsrc_lt (hst_lt k) step maxP false]
        exact ho'
      have hsrc'_sig := hσ'_val _ hhist' ho'_h
      rw [productMullerParityGame_proj_spec G step maxP hpos (σ' _), hlast', hlv_eq,
        hrunQ_st k] at hsrc'_sig
      dsimp only at hsrc'_sig
      have hq_sig_lt : (σ' (liftHist (List.ofFn fun i : Fin k ↦ ρ i.1))).1 / G.edges.length < n :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hElen]; exact (σ' _).2)
      have hmod := congrArg (· % n) hsrc'_sig
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq_sig_lt,
        Nat.mod_eq_of_lt (hst_lt k)] at hmod
      rw [← hlift_ofFn k]
      apply Fin.ext
      dsimp only [ρ', liftEdge]
      have hfk_val : (ρ k).1 =
          (σ' (liftHist (List.ofFn fun i : Fin k ↦ ρ i.1))).1 % G.edges.length :=
        congrArg Fin.val hfk
      rw [hfk_val, ← hmod]
      have := Nat.div_add_mod (σ' (liftHist (List.ofFn fun i : Fin k ↦ ρ i.1))).1 G.edges.length
      linarith
    have hwinP := hσ'_win ρ' hplay' hfol'
    refine (hacc (fun k ↦ (G.edges[ρ k]).2.2)).mp ?_
    rw [ParityGame.eveWinsPlay_iff] at hwinP
    convert hwinP using 1
    ext k
    rw [hρ'_edge k]

/-- **Lemma `lem:Muller to Parity reduction` (§2.4):**
Taking the product of a well-formed Muller game `G` (`m` vertices) with any deterministic parity
automaton `(n, q₀, step, maxP)` recognizing `G.cond` yields an equivalent well-formed parity game
with `m * n` vertices and priorities in `[0, maxP]`. -/
theorem productMullerParityGame_equiv {C : Type*} [Fintype C] [DecidableEq C]
    {G : MullerGame C} (hG : G.WellFormed) {n q₀ maxP : ℕ} {step : ℕ → C → ℕ × ℕ}
    (hn : 0 < n) (hq₀ : q₀ < n)
    (hstep_lt : ∀ q < n, ∀ c, (step q c).1 < n ∧ (step q c).2 ≤ maxP)
    (hacc : ∀ w : ℕ → C,
      let st : ℕ → ℕ := Nat.rec q₀ fun k q ↦ (step q (w k)).1
      SatisfiesParity (fun k ↦ (step (st k) (w k)).2) ↔ SatisfiesMuller G.cond w) :
    let G' := productMullerParityGame G n q₀ step maxP
    G'.owner.length = G.owner.length * n ∧ G'.WellFormed ∧ (G.EveWins ↔ G'.EveWins) := by
  have hpos : 0 < G.edges.length := by
    obtain ⟨e, he, _⟩ := hG.2.2.2 G.init hG.1
    exact List.length_pos_of_mem he
  exact ⟨productMullerParityGame_numVertices G n q₀ step maxP,
    productMullerParityGame_wellFormed hG hn hq₀ hstep_lt,
    ⟨productMullerParityGame_eveWins_mp hG hn hq₀ hpos hstep_lt hacc,
     productMullerParityGame_eveWins_mpr hG hn hq₀ hpos hstep_lt hacc⟩⟩

end Papers.arxiv_2310_13498
