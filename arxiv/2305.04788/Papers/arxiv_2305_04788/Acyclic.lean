module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2305_04788.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Elimination in Chore Fisher Markets (`makeAcyclic`)

This module formalizes Lemma 1 (`\label{acyclic-prop}`, `main.tex:287-300`) of *Fair and Efficient
Allocation of Indivisible Chores with Surplus* (`arXiv:2305.04788`): given any Fisher equilibrium
(or `(1 - ε)`-CEEI) `⟨x, p⟩`, iterative cycle cancellation on the bipartite payment graph
`G_{⟨x, p⟩}` produces in at most `n * m` edge-eliminating steps a new allocation `y` with the
same chore clearings, agent incomes, and MPB support (hence still a Fisher equilibrium /
`(1 - ε)`-CEEI) whose payment graph `G_{⟨y, p⟩}` is acyclic.

## Main definitions

* `Papers.arxiv_2305_04788.makeAcyclic`: iterative cycle-cancellation procedure bounded by
  `n * m` iterations.

## Main results

* `Papers.arxiv_2305_04788.makeAcyclic_isAcyclic`: the payment graph of `makeAcyclic` is
  acyclic.
* `Papers.arxiv_2305_04788.makeAcyclic_isFisherEquilibrium`: Lemma 1,
  preserving Fisher market equilibrium while achieving acyclicity in at most `n * m` steps.
* `Papers.arxiv_2305_04788.makeAcyclic_isApproxCEEI`: `(1 - ε)`-CEEI preservation corollary
  used by Algorithm 1 (`main.tex:324`).
-/

public section

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Support-edge cardinality and closed-walk dart balance -/

/-- The finite set of active edges `(i, c)` with `0 < x i c`. -/
private noncomputable def activeEdges {n m : ℕ} (x : Fin n → Fin m → ℝ) :
    Finset (Fin n × Fin m) := by
  classical
  exact Finset.univ.filter fun e ↦ 0 < x e.1 e.2

private lemma mem_activeEdges {n m : ℕ} {x : Fin n → Fin m → ℝ} {i : Fin n} {c : Fin m} :
    (i, c) ∈ activeEdges x ↔ 0 < x i c := by
  classical
  simp [activeEdges]

private lemma card_activeEdges_le {n m : ℕ} (x : Fin n → Fin m → ℝ) :
    (activeEdges x).card ≤ n * m := by
  classical
  calc
    (activeEdges x).card ≤ (Finset.univ : Finset (Fin n × Fin m)).card :=
      Finset.card_le_univ _
    _ = n * m := by simp

/-- For any walk `q : G.Walk u w`, prepending `u` to the dart targets equals appending `w` to
the dart sources. -/
private lemma walk_darts_map_snd {V : Type*} {G : SimpleGraph V} {u w : V} (q : G.Walk u w) :
    u :: q.darts.map (·.snd) = q.darts.map (·.fst) ++ [w] := by
  induction q with
  | nil => rfl
  | cons h q ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.cons_append]
    exact congrArg (List.cons _) ih

/-- For any closed walk `q : G.Walk v v`, every vertex appears equally often as dart source and
as dart target. -/
private lemma closedWalk_count_fst_eq_snd {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (q : G.Walk v v) (z : V) :
    (q.darts.map (·.fst)).count z = (q.darts.map (·.snd)).count z := by
  have hperm : (q.darts.map (·.snd)).Perm (q.darts.map (·.fst)) := by
    have h1 : (v :: q.darts.map (·.snd)).Perm (v :: q.darts.map (·.fst)) := by
      rw [walk_darts_map_snd q]
      exact List.perm_append_singleton v (q.darts.map (·.fst))
    exact (List.perm_cons v).mp h1
  exact hperm.symm.count_eq z

/-- For a nodup list of darts, the cardinality of `{d ∈ l | proj d = z}` equals the count of `z`
in `l.map proj`. -/
private lemma card_filter_toFinset_eq_count_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {l : List α} (hl : l.Nodup) (proj : α → β) (z : β) :
    (l.toFinset.filter fun d ↦ proj d = z).card = (l.map proj).count z := by
  rw [List.count_eq_length_filter, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext d
  simp

/-! ### Single cycle-cancellation step -/

/-- One cycle-cancellation step on a cyclic payment graph: decreases `activeEdges.card` strictly
while preserving nonnegativity, chore clearing, agent incomes, and support inclusion. -/
private lemma exists_cycle_cancel_step {n m : ℕ} {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hp : ∀ c, 0 < p c) (hx : IsFractionalAllocation x)
    (hcyc : ¬ (paymentGraph x).IsAcyclic) :
    ∃ y : Fin n → Fin m → ℝ,
      IsFractionalAllocation y ∧
      (∀ i, income p y i = income p x i) ∧
      (∀ i c, 0 < y i c → 0 < x i c) ∧
      (activeEdges y).card < (activeEdges x).card := by
  classical
  rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hcyc
  obtain ⟨v, q, hq⟩ := hcyc
  have hdarts_nodup : q.darts.Nodup := hq.isTrail.edges_nodup.of_map _
  have hedges_nodup : q.edges.Nodup := hq.isTrail.edges_nodup
  -- Forward darts (inl i → inr c) and backward darts (inr c → inl i)
  let Epos : Finset (Fin n × Fin m) :=
    Finset.univ.filter fun e ↦ ∃ d ∈ q.darts, d.fst = Sum.inl e.1 ∧ d.snd = Sum.inr e.2
  let Eneg : Finset (Fin n × Fin m) :=
    Finset.univ.filter fun e ↦ ∃ d ∈ q.darts, d.fst = Sum.inr e.2 ∧ d.snd = Sum.inl e.1
  have hEpos_sub : ∀ e ∈ Epos, 0 < x e.1 e.2 := by
    intro e he
    obtain ⟨d, _, h1, h2⟩ := (Finset.mem_filter.mp he).2
    have hadj := d.adj
    rw [h1, h2] at hadj
    exact (paymentGraph_adj_inl_inr x e.1 e.2).mp hadj
  have hEneg_sub : ∀ e ∈ Eneg, 0 < x e.1 e.2 := by
    intro e he
    obtain ⟨d, _, h1, h2⟩ := (Finset.mem_filter.mp he).2
    have hadj := d.adj
    rw [h1, h2] at hadj
    exact (paymentGraph_adj_inr_inl x e.2 e.1).mp hadj
  -- Epos and Eneg are disjoint because q.edges has no duplicates
  have hdisj : Disjoint Epos Eneg := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨d₁, hd₁, hf1, hs1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨d₂, hd₂, hf2, hs2⟩ := (Finset.mem_filter.mp h2).2
    have hne : d₁ ≠ d₂ := by
      intro heq
      rw [heq, hf2] at hf1
      exact Sum.inr_ne_inl hf1
    have hedge_eq : d₁.edge = d₂.edge := by
      simp only [SimpleGraph.Dart.edge, hf1, hs1, hf2, hs2]
      exact Sym2.eq_swap
    have hmap : q.edges = q.darts.map (·.edge) := rfl
    rw [hmap, List.nodup_map_iff_inj_on hdarts_nodup] at hedges_nodup
    exact hne (hedges_nodup d₁ hd₁ d₂ hd₂ hedge_eq)
  -- Helper: count of darts with given fst/snd equals cardinality of filtered Epos / Eneg
  have hcount_inl_fst : ∀ i : Fin n,
      (Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Epos).card =
        (q.darts.map (·.fst)).count (Sum.inl i) := by
    intro i
    refine (?_ : _ = (q.darts.toFinset.filter fun d ↦ d.fst = Sum.inl i).card).trans ?_
    · refine Finset.card_bij (fun c hc ↦ ?_) ?_ ?_ ?_
      · exact Classical.choose (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
      · intro c hc
        have hspec := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
        simp [hspec.1, hspec.2.1]
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).2).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).2).2
        exact Sum.inr.inj (by rw [← h1.2.2, heq, h2.2.2])
      · intro d hd
        have hd_mem : d ∈ q.darts := List.mem_toFinset.mp (Finset.mem_filter.mp hd).1
        have hd_fst : d.fst = Sum.inl i := (Finset.mem_filter.mp hd).2
        have hd_adj := d.adj
        rw [hd_fst] at hd_adj
        cases hsnd : d.snd with
        | inl j =>
          rw [hsnd] at hd_adj
          exact False.elim (not_paymentGraph_adj_inl_inl x i j hd_adj)
        | inr c =>
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd_mem, hd_fst, hsnd⟩⟩⟩, ?_⟩
          have hspec := Classical.choose_spec (show ∃ d' ∈ q.darts, d'.fst = Sum.inl i ∧
            d'.snd = Sum.inr c from ⟨d, hd_mem, hd_fst, hsnd⟩)
          ext
          · exact hspec.2.1.trans hd_fst.symm
          · exact hspec.2.2.trans hsnd.symm
    · convert card_filter_toFinset_eq_count_map hdarts_nodup (·.fst) (Sum.inl i)
  have hcount_inl_snd : ∀ i : Fin n,
      (Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Eneg).card =
        (q.darts.map (·.snd)).count (Sum.inl i) := by
    intro i
    refine (?_ : _ = (q.darts.toFinset.filter fun d ↦ d.snd = Sum.inl i).card).trans ?_
    · refine Finset.card_bij (fun c hc ↦ ?_) ?_ ?_ ?_
      · exact Classical.choose (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
      · intro c hc
        have hspec := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
        simp [hspec.1, hspec.2.2]
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).2).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).2).2
        exact Sum.inr.inj (by rw [← h1.2.1, heq, h2.2.1])
      · intro d hd
        have hd_mem : d ∈ q.darts := List.mem_toFinset.mp (Finset.mem_filter.mp hd).1
        have hd_snd : d.snd = Sum.inl i := (Finset.mem_filter.mp hd).2
        have hd_adj := d.adj
        rw [hd_snd] at hd_adj
        cases hfst : d.fst with
        | inl j =>
          rw [hfst] at hd_adj
          exact False.elim (not_paymentGraph_adj_inl_inl x j i hd_adj)
        | inr c =>
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd_mem, hfst, hd_snd⟩⟩⟩, ?_⟩
          have hspec := Classical.choose_spec (show ∃ d' ∈ q.darts, d'.fst = Sum.inr c ∧
            d'.snd = Sum.inl i from ⟨d, hd_mem, hfst, hd_snd⟩)
          ext
          · exact hspec.2.1.trans hfst.symm
          · exact hspec.2.2.trans hd_snd.symm
    · convert card_filter_toFinset_eq_count_map hdarts_nodup (·.snd) (Sum.inl i)
  have hcount_inr_fst : ∀ c : Fin m,
      (Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Eneg).card =
        (q.darts.map (·.fst)).count (Sum.inr c) := by
    intro c
    refine (?_ : _ = (q.darts.toFinset.filter fun d ↦ d.fst = Sum.inr c).card).trans ?_
    · refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
      · exact Classical.choose (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      · intro i hi
        have hspec := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
        simp [hspec.1, hspec.2.1]
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).2).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).2).2
        exact Sum.inl.inj (by rw [← h1.2.2, heq, h2.2.2])
      · intro d hd
        have hd_mem : d ∈ q.darts := List.mem_toFinset.mp (Finset.mem_filter.mp hd).1
        have hd_fst : d.fst = Sum.inr c := (Finset.mem_filter.mp hd).2
        have hd_adj := d.adj
        rw [hd_fst] at hd_adj
        cases hsnd : d.snd with
        | inr c' =>
          rw [hsnd] at hd_adj
          exact False.elim (not_paymentGraph_adj_inr_inr x c c' hd_adj)
        | inl i =>
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd_mem, hd_fst, hsnd⟩⟩⟩, ?_⟩
          have hspec := Classical.choose_spec (show ∃ d' ∈ q.darts, d'.fst = Sum.inr c ∧
            d'.snd = Sum.inl i from ⟨d, hd_mem, hd_fst, hsnd⟩)
          ext
          · exact hspec.2.1.trans hd_fst.symm
          · exact hspec.2.2.trans hsnd.symm
    · convert card_filter_toFinset_eq_count_map hdarts_nodup (·.fst) (Sum.inr c)
  have hcount_inr_snd : ∀ c : Fin m,
      (Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Epos).card =
        (q.darts.map (·.snd)).count (Sum.inr c) := by
    intro c
    refine (?_ : _ = (q.darts.toFinset.filter fun d ↦ d.snd = Sum.inr c).card).trans ?_
    · refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
      · exact Classical.choose (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      · intro i hi
        have hspec := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
        simp [hspec.1, hspec.2.2]
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).2).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).2).2
        exact Sum.inl.inj (by rw [← h1.2.1, heq, h2.2.1])
      · intro d hd
        have hd_mem : d ∈ q.darts := List.mem_toFinset.mp (Finset.mem_filter.mp hd).1
        have hd_snd : d.snd = Sum.inr c := (Finset.mem_filter.mp hd).2
        have hd_adj := d.adj
        rw [hd_snd] at hd_adj
        cases hfst : d.fst with
        | inr c' =>
          rw [hfst] at hd_adj
          exact False.elim (not_paymentGraph_adj_inr_inr x c' c hd_adj)
        | inl i =>
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd_mem, hfst, hd_snd⟩⟩⟩, ?_⟩
          have hspec := Classical.choose_spec (show ∃ d' ∈ q.darts, d'.fst = Sum.inl i ∧
            d'.snd = Sum.inr c from ⟨d, hd_mem, hfst, hd_snd⟩)
          ext
          · exact hspec.2.1.trans hfst.symm
          · exact hspec.2.2.trans hd_snd.symm
    · convert card_filter_toFinset_eq_count_map hdarts_nodup (·.snd) (Sum.inr c)
  have hbal_agent : ∀ i : Fin n,
      (Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Epos).card =
        (Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Eneg).card := fun i ↦ by
    rw [hcount_inl_fst i, hcount_inl_snd i]
    convert closedWalk_count_fst_eq_snd q (Sum.inl i)
  have hbal_chore : ∀ c : Fin m,
      (Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Epos).card =
        (Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Eneg).card := fun c ↦ by
    rw [hcount_inr_snd c, hcount_inr_fst c]
    convert (closedWalk_count_fst_eq_snd q (Sum.inr c)).symm
  -- Epos is nonempty because q is a cycle
  have hEpos_ne : Epos.Nonempty := by
    have hne_darts : q.darts ≠ [] := by
      intro hempty
      have hlen : q.length = 0 := by
        rw [← SimpleGraph.Walk.length_darts, hempty]; rfl
      have hge := hq.three_le_length
      omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil q.darts hne_darts
    have hadj := d.adj
    cases hf : d.fst with
    | inl i =>
      cases hs : d.snd with
      | inl j => rw [hf, hs] at hadj; exact False.elim (not_paymentGraph_adj_inl_inl x i j hadj)
      | inr c =>
        exact ⟨(i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd, hf, hs⟩⟩⟩
    | inr c =>
      cases hs : d.snd with
      | inr c' => rw [hf, hs] at hadj; exact False.elim (not_paymentGraph_adj_inr_inr x c c' hadj)
      | inl i =>
        have hpos_card : 0 < (Finset.univ.filter fun c' : Fin m ↦ (i, c') ∈ Eneg).card := by
          refine Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd, hf, hs⟩⟩⟩⟩
        rw [← hbal_agent i] at hpos_card
        obtain ⟨c', hc'⟩ := Finset.card_pos.mp hpos_card
        exact ⟨(i, c'), (Finset.mem_filter.mp hc').2⟩
  -- Pick minimum earning δ = min_{(i, c) ∈ Epos} (x i c * p c) > 0
  let earn : Fin n × Fin m → ℝ := fun e ↦ x e.1 e.2 * p e.2
  obtain ⟨eMin, heMin_mem, heMin_eq⟩ := Finset.exists_mem_eq_inf' hEpos_ne earn
  let δ : ℝ := Epos.inf' hEpos_ne earn
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro e he
    exact mul_pos (hEpos_sub e he) (hp e.2)
  have hδ_le : ∀ e ∈ Epos, δ ≤ x e.1 e.2 * p e.2 := fun e he ↦ Finset.inf'_le earn he
  -- Define updated fractional allocation y
  let y : Fin n → Fin m → ℝ := fun i c ↦
    if (i, c) ∈ Epos then x i c - δ / p c
    else if (i, c) ∈ Eneg then x i c + δ / p c
    else x i c
  refine ⟨y, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Nonnegativity of y
    intro i c
    dsimp only [y]
    split_ifs with h1 h2
    · have hle : δ / p c ≤ x i c := (div_le_iff₀ (hp c)).mpr (hδ_le (i, c) h1)
      linarith
    · exact add_nonneg (hx.nonneg i c) (div_nonneg hδ_pos.le (hp c).le)
    · exact hx.nonneg i c
  · -- Market clearing for each chore c
    intro c
    have hdiff : ∑ i : Fin n, y i c =
        ∑ i : Fin n, x i c +
          ((Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Eneg).card : ℝ) * (δ / p c) -
          ((Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Epos).card : ℝ) * (δ / p c) := by
      have hterm : ∀ i : Fin n, y i c =
          x i c + (if (i, c) ∈ Eneg then δ / p c else 0) -
            (if (i, c) ∈ Epos then δ / p c else 0) := by
        intro i
        dsimp only [y]
        by_cases h1 : (i, c) ∈ Epos
        · have h2 : (i, c) ∉ Eneg := Finset.disjoint_left.mp hdisj h1
          simp [h1, h2]
        · by_cases h2 : (i, c) ∈ Eneg
          · simp [h1, h2]
          · simp [h1, h2]
      calc
        ∑ i : Fin n, y i c
            = ∑ i : Fin n, (x i c + (if (i, c) ∈ Eneg then δ / p c else 0) -
                (if (i, c) ∈ Epos then δ / p c else 0)) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ i : Fin n, x i c + ∑ i : Fin n, (if (i, c) ∈ Eneg then δ / p c else 0) -
              ∑ i : Fin n, (if (i, c) ∈ Epos then δ / p c else 0) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = ∑ i : Fin n, x i c +
              ((Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Eneg).card : ℝ) * (δ / p c) -
              ((Finset.univ.filter fun i : Fin n ↦ (i, c) ∈ Epos).card : ℝ) * (δ / p c) := by
              simp [Finset.sum_ite]
    rw [hdiff, hx.clears c, hbal_chore c]
    ring
  · -- Agent income preservation
    intro i
    have hdiff : income p y i =
        income p x i +
          ((Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Eneg).card : ℝ) * δ -
          ((Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Epos).card : ℝ) * δ := by
      have hterm : ∀ c : Fin m, y i c * p c =
          x i c * p c + (if (i, c) ∈ Eneg then δ else 0) -
            (if (i, c) ∈ Epos then δ else 0) := by
        intro c
        dsimp only [y]
        have hpc : p c ≠ 0 := (hp c).ne'
        by_cases h1 : (i, c) ∈ Epos
        · have h2 : (i, c) ∉ Eneg := Finset.disjoint_left.mp hdisj h1
          simp only [h1, h2, ↓reduceIte, add_zero]
          field_simp [hpc]
        · by_cases h2 : (i, c) ∈ Eneg
          · simp only [h1, h2, ↓reduceIte, sub_zero]
            field_simp [hpc]
          · simp [h1, h2]
      calc
        income p y i
            = ∑ c : Fin m, (x i c * p c + (if (i, c) ∈ Eneg then δ else 0) -
                (if (i, c) ∈ Epos then δ else 0)) :=
              Finset.sum_congr rfl fun c _ ↦ hterm c
        _ = income p x i + ∑ c : Fin m, (if (i, c) ∈ Eneg then δ else 0) -
              ∑ c : Fin m, (if (i, c) ∈ Epos then δ else 0) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; rfl
        _ = income p x i +
              ((Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Eneg).card : ℝ) * δ -
              ((Finset.univ.filter fun c : Fin m ↦ (i, c) ∈ Epos).card : ℝ) * δ := by
              simp [Finset.sum_ite]
    rw [hdiff, hbal_agent i]
    ring
  · -- Support inclusion: 0 < y i c → 0 < x i c
    intro i c hy_pos
    dsimp only [y] at hy_pos
    split_ifs at hy_pos with h1 h2
    · exact hEpos_sub (i, c) h1
    · exact hEneg_sub (i, c) h2
    · exact hy_pos
  · -- Strict decrease in number of active edges
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro e he
      rw [mem_activeEdges] at he ⊢
      dsimp only [y] at he
      split_ifs at he with h1 h2
      · exact hEpos_sub e h1
      · exact hEneg_sub e h2
      · exact he
    · intro hsub
      have hmem_x : eMin ∈ activeEdges x := mem_activeEdges.mpr (hEpos_sub eMin heMin_mem)
      have hmem_y : eMin ∈ activeEdges y := hsub hmem_x
      rw [mem_activeEdges] at hmem_y
      dsimp only [y] at hmem_y
      rw [ite_eq_left heMin_mem] at hmem_y
      have heq0 : x eMin.1 eMin.2 - δ / p eMin.2 = 0 := by
        have hδ_eq : δ = x eMin.1 eMin.2 * p eMin.2 := heMin_eq
        rw [hδ_eq, mul_div_cancel_right₀ _ (hp eMin.2).ne', sub_self]
      linarith

/-! ### Bounded recursion `makeAcyclic` and Lemma 1 -/

/-- Auxiliary bounded recursion executing at most `k` cycle-cancellation steps on `(x, p)`. -/
private noncomputable def makeAcyclicAux {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ c, 0 < p c) :
    ℕ → (x : Fin n → Fin m → ℝ) → IsFractionalAllocation x → Fin n → Fin m → ℝ
  | 0, x, _ => x
  | k + 1, x, hx => by
    classical
    exact
      if h : (paymentGraph x).IsAcyclic then x
      else
        let hstep := exists_cycle_cancel_step hp hx h
        makeAcyclicAux p hp k (Classical.choose hstep) (Classical.choose_spec hstep).1

/-- Properties of `makeAcyclicAux`: preserves market clearing, incomes, support, and terminates
with an acyclic payment graph whenever `activeEdges x ≤ k`. -/
private lemma makeAcyclicAux_spec {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ c, 0 < p c) :
    ∀ (k : ℕ) (x : Fin n → Fin m → ℝ) (hx : IsFractionalAllocation x),
      let y := makeAcyclicAux p hp k x hx
      IsFractionalAllocation y ∧
      (∀ i, income p y i = income p x i) ∧
      (∀ i c, 0 < y i c → 0 < x i c) ∧
      ((activeEdges x).card ≤ k → (paymentGraph y).IsAcyclic)
  | 0, x, hx => by
    refine ⟨hx, fun _ ↦ rfl, fun _ _ h ↦ h, fun hcard ↦ ?_⟩
    have hempty : activeEdges x = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v q hq
    have hne : q.darts ≠ [] := by
      intro h0
      have hlen : q.length = 0 := by rw [← SimpleGraph.Walk.length_darts, h0]; rfl
      have := hq.three_le_length
      omega
    obtain ⟨d, _⟩ := List.exists_mem_of_ne_nil q.darts hne
    have hadj := d.adj
    cases hf : d.fst with
    | inl i =>
      cases hs : d.snd with
      | inl j =>
        rw [hf, hs] at hadj
        exact False.elim (not_paymentGraph_adj_inl_inl x i j hadj)
      | inr c =>
        rw [hf, hs] at hadj
        have hmem : (i, c) ∈ activeEdges x :=
          mem_activeEdges.mpr ((paymentGraph_adj_inl_inr x i c).mp hadj)
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
    | inr c =>
      cases hs : d.snd with
      | inr c' =>
        rw [hf, hs] at hadj
        exact False.elim (not_paymentGraph_adj_inr_inr x c c' hadj)
      | inl i =>
        rw [hf, hs] at hadj
        have hmem : (i, c) ∈ activeEdges x :=
          mem_activeEdges.mpr ((paymentGraph_adj_inr_inl x c i).mp hadj)
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
  | k + 1, x, hx => by
    dsimp only [makeAcyclicAux]
    split_ifs with h
    · exact ⟨hx, fun _ ↦ rfl, fun _ _ hp' ↦ hp', fun _ ↦ h⟩
    · set hstep := exists_cycle_cancel_step hp hx h
      set x' := Classical.choose hstep
      have hspec := Classical.choose_spec hstep
      have ih := makeAcyclicAux_spec p hp k x' hspec.1
      have hlt : (activeEdges x').card < (activeEdges x).card := hspec.2.2.2
      refine ⟨ih.1, fun i ↦ (ih.2.1 i).trans (hspec.2.1 i),
        fun i c hy ↦ hspec.2.2.1 i c (ih.2.2.1 i c hy), fun hcard ↦ ih.2.2.2 (by omega)⟩

/-- Algorithm `makeAcyclic(x, p)` (`main.tex:287-300`, Lemma 1 `\label{acyclic-prop}`):
eliminates all cycles in `paymentGraph x` in at most `n * m` edge-deleting iterations. -/
noncomputable def makeAcyclic {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ c, 0 < p c)
    (x : Fin n → Fin m → ℝ) (hx : IsFractionalAllocation x) : Fin n → Fin m → ℝ :=
  makeAcyclicAux p hp (n * m) x hx

/-- `makeAcyclic` returns a valid fractional allocation. -/
theorem makeAcyclic_isFractional {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ c, 0 < p c)
    (x : Fin n → Fin m → ℝ) (hx : IsFractionalAllocation x) :
    IsFractionalAllocation (makeAcyclic p hp x hx) :=
  (makeAcyclicAux_spec p hp (n * m) x hx).1

/-- `makeAcyclic` preserves every agent's exact income `p(y_i) = p(x_i)`. -/
theorem makeAcyclic_income_eq {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ c, 0 < p c)
    (x : Fin n → Fin m → ℝ) (hx : IsFractionalAllocation x) (i : Fin n) :
    income p (makeAcyclic p hp x hx) i = income p x i :=
  (makeAcyclicAux_spec p hp (n * m) x hx).2.1 i

/-- `makeAcyclic` only uses edges already present in `x` (`0 < y i c → 0 < x i c`). -/
theorem makeAcyclic_support_subset {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ c, 0 < p c)
    (x : Fin n → Fin m → ℝ) (hx : IsFractionalAllocation x) {i : Fin n} {c : Fin m}
    (hy : 0 < makeAcyclic p hp x hx i c) : 0 < x i c :=
  (makeAcyclicAux_spec p hp (n * m) x hx).2.2.1 i c hy

/-- The payment graph of `makeAcyclic` is acyclic (`main.tex:288`). -/
theorem makeAcyclic_isAcyclic {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ c, 0 < p c)
    (x : Fin n → Fin m → ℝ) (hx : IsFractionalAllocation x) :
    (paymentGraph (makeAcyclic p hp x hx)).IsAcyclic :=
  (makeAcyclicAux_spec p hp (n * m) x hx).2.2.2 (card_activeEdges_le x)

/-- Lemma 1 (`main.tex:287-300`): given any Fisher equilibrium
`⟨x, p⟩` for a Fisher market `F`, `makeAcyclic` computes (in at most `n * m` cycle-removal
iterations) an allocation `y` such that `⟨y, p⟩` is a Fisher equilibrium for `F` and
`paymentGraph y` is acyclic. -/
theorem makeAcyclic_isFisherEquilibrium {n m : ℕ} (hm : 0 < m) {F : ChoreFisherMarket n m}
    {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (heq : IsFisherEquilibrium hm F x p) :
    let y := makeAcyclic p heq.price_pos x heq.isFractional
    IsFisherEquilibrium hm F y p ∧ (paymentGraph y).IsAcyclic := by
  refine ⟨⟨heq.price_pos, makeAcyclic_isFractional p heq.price_pos x heq.isFractional,
    fun i ↦ (makeAcyclic_income_eq p heq.price_pos x heq.isFractional i).trans (heq.income_eq i),
    fun i c hy ↦
      heq.mpb_only i c (makeAcyclic_support_subset p heq.price_pos x heq.isFractional hy)⟩,
    makeAcyclic_isAcyclic p heq.price_pos x heq.isFractional⟩

/-- Corollary of Lemma 1 for `(1 - ε)`-CEEI (`main.tex:324`): `makeAcyclic` preserves
`(1 - ε)`-CEEI and produces an acyclic payment graph. -/
theorem makeAcyclic_isApproxCEEI {n m : ℕ} (hm : 0 < m) {d : AdditiveValuation n m ℝ} {ε : ℝ}
    {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hceei : IsApproxCEEI hm d ε x p) :
    let y := makeAcyclic p hceei.price_pos x hceei.isFractional
    IsApproxCEEI hm d ε y p ∧ (paymentGraph y).IsAcyclic := by
  refine ⟨⟨hceei.eps_nonneg, hceei.eps_le_one, hceei.price_pos,
    makeAcyclic_isFractional p hceei.price_pos x hceei.isFractional,
    fun i ↦ by rw [makeAcyclic_income_eq]; exact hceei.income_ge i,
    fun i ↦ by rw [makeAcyclic_income_eq]; exact hceei.income_le i,
    fun i c hy ↦
      hceei.mpb_only i c (makeAcyclic_support_subset p hceei.price_pos x hceei.isFractional hy)⟩,
    makeAcyclic_isAcyclic p hceei.price_pos x hceei.isFractional⟩

end Papers.arxiv_2305_04788
