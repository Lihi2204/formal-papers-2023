module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14319.ShortCut
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Online Nearest Neighbor Exploration and the Rosenkrantz–Stearns–Lewis `O(log n)` Bound

This module formalizes the Nearest Neighbor (NN) algorithm for the Online Graph Exploration
problem and proves its `O(log n)` competitive ratio (Rosenkrantz, Stearns, and Lewis 1977)
unconditionally under standard Lean axioms, supporting Corollary 1 and Theorem 2 of Niklas Hahn
and Michalis Xefteris, *The Covering Canadian Traveller Problem Revisited* (`arXiv:2304.14319`):

* `ExplorationInstance.shortestPathMetric`: the shortest-path `CompleteMetricGraph` induced by
  `SimpleGraph.vertexDist` on any `ExplorationInstance`.
* `IsNearestNeighborOrder`, `IsNearestNeighborWalk`: characterizes any Nearest Neighbor visiting
  order and closed walk on an exploration instance.
* `tourCost_le_log_add_half_of_nnOrder`: Rosenkrantz–Stearns–Lewis bound
  `tourCost M ord ≤ (Real.log n + 1 / 2) * tourCost M q` for every NN order `ord` and every
  Hamiltonian tour `q`.
* `walkLength_le_log_add_half_opt_of_isNearestNeighborWalk`: every NN walk achieves cost at most
  `(Real.log (Fintype.card V) + 1 / 2) * I.opt`.
* `nearestNeighborAlg`: a genuine deterministic causal `OnlineExplorationAlg` that at each phase
  selects the nearest unvisited vertex in the observed subgraph (breaking ties by smallest `Fin`
  index), proved to satisfy `IsNearestNeighborWalk` and
  `IsCompetitiveOn m (Real.log m + 1 / 2)`.
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph

/-! ### Shortest-path metric of an `ExplorationInstance` -/

/-- The shortest-path complete metric graph `(V, vertexDist I.graph I.weight)` induced by a
connected weighted graph `I`. -/
@[expose] noncomputable def ExplorationInstance.shortestPathMetric {V : Type*}
    (I : ExplorationInstance V) : CompleteMetricGraph V where
  cost u v := vertexDist I.graph I.weight u v
  cost_nonneg u v := vertexDist_nonneg I.weight_nonneg u v
  cost_self u := vertexDist_self I.weight_nonneg u
  cost_symm u v := vertexDist_comm u v
  cost_triangle u v w := vertexDist_triangle I.weight_nonneg (I.connected u v) (I.connected v w)

/-- Walking in the shortest-path metric costs at most walking in `I.graph`. -/
theorem walkLength_shortestPathMetric_le {V : Type*} (I : ExplorationInstance V)
    {u v : V} (p : I.graph.Walk u v) :
    walkLength I.shortestPathMetric.edgeWeight (p.mapLe le_top) ≤ walkLength I.weight p := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c hab q ih =>
    simp only [Walk.mapLe, Walk.map_cons, walkLength_cons, Hom.ofLE_apply] at ih ⊢
    have h1 : I.shortestPathMetric.edgeWeight s(a, b) ≤ I.weight s(a, b) :=
      vertexDist_adj_le I.weight_nonneg hab
    linarith

/-- For any closed covering walk `W` of `I`, its deduplicated vertex list forms a Hamiltonian
tour of `I.shortestPathMetric` costing at most `walkLength I.weight W`. -/
theorem tourCost_dedup_shortestPathMetric_le {V : Type*} [DecidableEq V]
    (I : ExplorationInstance V) (W : I.graph.Walk I.start I.start) :
    tourCost I.shortestPathMetric W.support.dedup ≤ walkLength I.weight W := by
  have hsup : (W.mapLe le_top).support = W.support := by
    rw [Walk.mapLe, Walk.support_map]
    exact List.map_id W.support
  calc tourCost I.shortestPathMetric W.support.dedup
      = tourCost I.shortestPathMetric (W.mapLe le_top).support.dedup := by rw [hsup]
    _ ≤ walkLength I.shortestPathMetric.edgeWeight (W.mapLe le_top) :=
        tourCost_dedup_le_walkLength I.shortestPathMetric (W.mapLe le_top)
    _ ≤ walkLength I.weight W := walkLength_shortestPathMetric_le I W

/-! ### Nearest Neighbor order and the Rosenkrantz–Stearns–Lewis `O(log n)` bound -/

/-- A Nearest Neighbor visiting order on an exploration instance `I`: a Hamiltonian tour starting
at `I.start` in which each step moves to a vertex minimizing `vertexDist` among all remaining
unvisited vertices. -/
@[expose] def IsNearestNeighborOrder {V : Type*}
    (I : ExplorationInstance V) (ord : List V) : Prop :=
  IsHamiltonianTour I.start ord ∧
  ∀ (i j : ℕ) (hi : i + 1 < ord.length) (hj : j < ord.length), i < j →
    vertexDist I.graph I.weight ord[i] ord[i + 1] ≤ vertexDist I.graph I.weight ord[i] ord[j]

/-- A closed covering walk `W` of `I` is a Nearest Neighbor walk if it realizes some Nearest
Neighbor visiting order `ord` with exact shortest-path length `tourCost I.shortestPathMetric ord`.
-/
@[expose] def IsNearestNeighborWalk {V : Type*}
    (I : ExplorationInstance V) (W : I.graph.Walk I.start I.start) : Prop :=
  IsCoveringWalk I.graph I.start W ∧
  ∃ ord : List V, IsNearestNeighborOrder I ord ∧
    walkLength I.weight W = tourCost I.shortestPathMetric ord

/-- Elementary harmonic-tail bound: `∑_{m=0}^{n-2} 1 / (m + 2) ≤ Real.log n` for all `n ≥ 1`. -/
theorem sum_inv_add_two_le_log :
    ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.range (n - 1), (1 : ℝ) / ((m : ℝ) + 2) ≤ Real.log n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := sum_inv_add_two_le_log (n + 1) (by omega)
    rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hcast1 : (((n + 1 - 1 : ℕ) : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by
      have : n + 1 - 1 = n := by omega
      rw [this]; push_cast; ring
    have hcast2 : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -(1 / ((n + 2 : ℕ) : ℝ)) := by
      field_simp
      push_cast
      ring
    rw [hcast1]
    have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤
        Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by linarith
    have heq1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have heq2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; rfl
    rw [heq1, heq2] at hstep
    have heq1' : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := heq1
    push_cast at ih ⊢
    linarith

private theorem tourCost_split_last {V : Type*} (M : CompleteMetricGraph V)
    (l : List V) (hl : 2 ≤ l.length) :
    tourCost M l =
      (∑ i : Fin (l.length - 1), M.cost (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega))) +
      M.cost (l[l.length - 1]'(by omega)) (l[0]'(by omega)) := by
  have hpos : 0 < l.length := by omega
  rw [tourCost_eq_sum_getElem M l hpos]
  set m := l.length - 1
  have hm : l.length = m + 1 := by omega
  have hsum : ∀ (f : Fin l.length → ℝ),
      ∑ i : Fin l.length, f i =
        (∑ i : Fin m, f ⟨i.1, by omega⟩) + f ⟨m, by omega⟩ := by
    intro f
    let e : Fin (m + 1) ≃ Fin l.length := finCongr hm.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    rfl
  rw [hsum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmod : (i.1 + 1) % l.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
  · have hmod : (m + 1) % l.length = 0 := by rw [← hm, Nat.mod_self]
    simp only [hmod]
    rfl

/-- **Subset separation lower bound** (key step of Rosenkrantz–Stearns–Lewis): if `S` is a set of
forward indices in an NN order `ord` all having step length at least `r`, then any Hamiltonian
tour `q` costs at least `(|S| + 1) * r`. -/
private theorem card_add_one_mul_le_tourCost_of_nn {V : Type*}
    (M : CompleteMetricGraph V) {ord q : List V}
    (hord_nd : ord.Nodup)
    (hnn : ∀ (i j : ℕ) (hi : i + 1 < ord.length) (hj : j < ord.length), i < j →
      M.cost ord[i] ord[i + 1] ≤ M.cost ord[i] ord[j])
    (hq_nd : q.Nodup) (hq_cov : ∀ v : V, v ∈ q)
    (hn : 2 ≤ ord.length) (S : Finset (Fin (ord.length - 1))) (hSne : S.Nonempty) (r : ℝ)
    (hr : ∀ i ∈ S, r ≤ M.cost (ord[i.1]'(by omega)) (ord[i.1 + 1]'(by omega))) :
    ((S.card : ℝ) + 1) * r ≤ tourCost M q := by
  classical
  let V_S : Finset V :=
    insert (ord[ord.length - 1]'(by omega)) (S.image fun i ↦ ord[i.1]'(by omega))
  have hlast_not : (ord[ord.length - 1]'(by omega)) ∉ S.image (fun i ↦ ord[i.1]'(by omega)) := by
    rw [Finset.mem_image]
    rintro ⟨i, -, hi⟩
    have := (List.Nodup.getElem_inj_iff hord_nd).mp hi
    omega
  have himg_inj : Set.InjOn (fun i : Fin (ord.length - 1) ↦ ord[i.1]'(by omega)) (S : Set _) := by
    intro i _ j _ hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hord_nd).mp hij)
  have hVS_card : V_S.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hlast_not, Finset.card_image_of_injOn himg_inj]
  let q_S := q.filter (· ∈ V_S)
  have hqS_sub : q_S.Sublist q := List.filter_sublist
  have hqS_nd : q_S.Nodup := hqS_sub.nodup hq_nd
  have hqS_mem : ∀ v : V, v ∈ q_S ↔ v ∈ V_S := by
    intro v
    simp [q_S, hq_cov v]
  have hqS_len : q_S.length = S.card + 1 := by
    have h1 : q_S.toFinset = V_S := by ext v; simp [hqS_mem]
    rw [← List.toFinset_card_of_nodup hqS_nd, h1, hVS_card]
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hqS_ge2 : 2 ≤ q_S.length := by omega
  have hpair : ∀ x ∈ V_S, ∀ y ∈ V_S, x ≠ y → r ≤ M.cost x y := by
    intro x hx y hy hxy
    have hidx : ∀ z ∈ V_S, ∃ k : ℕ, ∃ hk : k < ord.length,
        z = ord[k]'hk ∧ (k = ord.length - 1 ∨ ∃ hk' : k < ord.length - 1, ⟨k, hk'⟩ ∈ S) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_image] at hz
      rcases hz with rfl | ⟨i, hiS, rfl⟩
      · exact ⟨ord.length - 1, by omega, rfl, Or.inl rfl⟩
      · exact ⟨i.1, by omega, rfl, Or.inr ⟨i.2, hiS⟩⟩
    obtain ⟨a, ha, rfl, haS⟩ := hidx x hx
    obtain ⟨b, hb, rfl, hbS⟩ := hidx y hy
    have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have ha_lt : a < ord.length - 1 := by omega
      have ha_mem : ⟨a, ha_lt⟩ ∈ S := by
        rcases haS with h1 | ⟨_, h2⟩
        · omega
        · exact h2
      exact (hr ⟨a, ha_lt⟩ ha_mem).trans (hnn a b (by omega) hb hlt)
    · have hb_lt : b < ord.length - 1 := by omega
      have hb_mem : ⟨b, hb_lt⟩ ∈ S := by
        rcases hbS with h1 | ⟨_, h2⟩
        · omega
        · exact h2
      rw [M.cost_symm]
      exact (hr ⟨b, hb_lt⟩ hb_mem).trans (hnn b a (by omega) ha hgt)
  calc ((S.card : ℝ) + 1) * r
      = ∑ _ : Fin q_S.length, r := by
        simp [hqS_len]
    _ ≤ ∑ i : Fin q_S.length,
          M.cost q_S[i.1] (q_S[(i.1 + 1) % q_S.length]'(Nat.mod_lt _ (by omega))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        apply hpair _ ((hqS_mem _).mp (List.getElem_mem _))
          _ ((hqS_mem _).mp (List.getElem_mem _))
        intro heq
        have hinj := (List.Nodup.getElem_inj_iff hqS_nd).mp heq
        have hlt : i.1 < q_S.length := i.2
        by_cases hlast : i.1 + 1 = q_S.length
        · rw [hlast, Nat.mod_self] at hinj
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hinj
          omega
    _ = tourCost M q_S := (tourCost_eq_sum_getElem M q_S (by omega)).symm
    _ ≤ tourCost M q := tourCost_le_of_sublist M hqS_sub

/-- **Rosenkrantz–Stearns–Lewis (1977) theorem** on any complete metric graph:
every Nearest Neighbor tour on `n` vertices costs at most `(Real.log n + 1 / 2)` times any
Hamiltonian tour. -/
theorem tourCost_le_log_add_half_of_nn {V : Type*} [Fintype V]
    (M : CompleteMetricGraph V) {ord q : List V}
    (hord_nd : ord.Nodup) (hord_cov : ∀ v : V, v ∈ ord)
    (hnn : ∀ (i j : ℕ) (hi : i + 1 < ord.length) (hj : j < ord.length), i < j →
      M.cost ord[i] ord[i + 1] ≤ M.cost ord[i] ord[j])
    (hq_nd : q.Nodup) (hq_cov : ∀ v : V, v ∈ q) :
    tourCost M ord ≤ (Real.log (Fintype.card V) + 1 / 2) * tourCost M q := by
  classical
  have hord_len : ord.length = Fintype.card V := by
    have h1 : ord.toFinset = Finset.univ := by ext v; simp [hord_cov v]
    rw [← List.toFinset_card_of_nodup hord_nd, h1, Finset.card_univ]
  by_cases hn : ord.length ≤ 1
  · have h0 : tourCost M ord = 0 := by
      cases ord with
      | nil => exact tourCost_nil M
      | cons a L =>
        cases L with
        | nil => exact tourCost_singleton M a
        | cons _ _ => simp at hn
    rw [h0]
    have hlog : 0 ≤ Real.log (Fintype.card V) := by
      rw [← hord_len]
      cases ord.length with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
    exact mul_nonneg (by linarith) (tourCost_nonneg M q)
  · push Not at hn
    have hge2 : 2 ≤ ord.length := hn
    rw [tourCost_split_last M ord hge2]
    let step : Fin (ord.length - 1) → ℝ :=
      fun i ↦ M.cost (ord[i.1]'(by omega)) (ord[i.1 + 1]'(by omega))
    -- Sort `step` in descending order using `Tuple.sort` on `OrderDual ℝ`.
    let σ : Equiv.Perm (Fin (ord.length - 1)) :=
      Tuple.sort (fun i : Fin (ord.length - 1) ↦ OrderDual.toDual (step i))
    have hanti : Antitone (step ∘ σ) := by
      intro i j hij
      have hm := Tuple.monotone_sort (fun k : Fin (ord.length - 1) ↦ OrderDual.toDual (step k)) hij
      exact OrderDual.ofDual_le_ofDual.mpr hm
    -- Bound each sorted step `step (σ m) ≤ tourCost M q / (m + 2)`.
    have hstep_le : ∀ m : Fin (ord.length - 1),
        step (σ m) ≤ tourCost M q / ((m.1 : ℝ) + 2) := by
      intro m
      let S_m : Finset (Fin (ord.length - 1)) :=
        (Finset.univ.filter fun j : Fin (ord.length - 1) ↦ j ≤ m).image σ
      have hcard_Sm : S_m.card = m.1 + 1 := by
        rw [Finset.card_image_of_injective _ σ.injective]
        have hfilt : (Finset.univ.filter fun j : Fin (ord.length - 1) ↦ j ≤ m) =
            Finset.Iic m := by ext j; simp
        rw [hfilt, Fin.card_Iic]
      have hSne : S_m.Nonempty := Finset.card_pos.mp (by omega)
      have hmin_Sm : ∀ i ∈ S_m, step (σ m) ≤ step i := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact hanti (Finset.mem_filter.mp hj).2
      have hbound := card_add_one_mul_le_tourCost_of_nn M hord_nd hnn hq_nd hq_cov hge2
        S_m hSne (step (σ m)) hmin_Sm
      rw [hcard_Sm] at hbound
      have hpos : (0 : ℝ) < (m.1 : ℝ) + 2 := by positivity
      rw [le_div_iff₀ hpos]
      push_cast at hbound
      linarith
    -- Sum the sorted step bounds.
    have hfwd_sum : ∑ i : Fin (ord.length - 1), step i ≤
        Real.log (Fintype.card V) * tourCost M q := by
      calc ∑ i : Fin (ord.length - 1), step i
          = ∑ m : Fin (ord.length - 1), step (σ m) := (Equiv.sum_comp σ step).symm
        _ ≤ ∑ m : Fin (ord.length - 1), tourCost M q / ((m.1 : ℝ) + 2) :=
            Finset.sum_le_sum fun m _ ↦ hstep_le m
        _ = (∑ m : Fin (ord.length - 1), (1 : ℝ) / ((m.1 : ℝ) + 2)) * tourCost M q := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = (∑ m ∈ Finset.range (ord.length - 1), (1 : ℝ) / ((m : ℝ) + 2)) * tourCost M q := by
            rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2))]
        _ ≤ Real.log (Fintype.card V) * tourCost M q := by
            rw [← hord_len]
            exact mul_le_mul_of_nonneg_right (sum_inv_add_two_le_log ord.length (by omega))
              (tourCost_nonneg M q)
    -- Bound the return leg `M.cost ord[n-1] ord[0] ≤ (1 / 2) * tourCost M q`.
    have hret : M.cost (ord[ord.length - 1]'(by omega)) (ord[0]'(by omega)) ≤
        (1 / 2 : ℝ) * tourCost M q := by
      let q₂ := q.filter fun v ↦ v = ord[0]'(by omega) ∨ v = ord[ord.length - 1]'(by omega)
      have hne0 : ord[0]'(by omega) ≠ ord[ord.length - 1]'(by omega) := by
        intro h
        have := (List.Nodup.getElem_inj_iff hord_nd).mp h
        omega
      have hq2_sub : q₂.Sublist q := List.filter_sublist
      have hq2_nd : q₂.Nodup := hq2_sub.nodup hq_nd
      have hq2_mem : ∀ v, v ∈ q₂ ↔ v = ord[0]'(by omega) ∨ v = ord[ord.length - 1]'(by omega) := by
        intro v; simp [q₂, hq_cov v]
      have hq2_len : q₂.length = 2 := by
        have hset : q₂.toFinset = {ord[0]'(by omega), ord[ord.length - 1]'(by omega)} := by
          ext v; simp [hq2_mem]
        rw [← List.toFinset_card_of_nodup hq2_nd, hset, Finset.card_pair hne0]
      have hq2_cost : tourCost M q₂ =
          (2 : ℝ) * M.cost (ord[ord.length - 1]'(by omega)) (ord[0]'(by omega)) := by
        rcases hq2_eq : q₂ with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · simp [hq2_eq] at hq2_len
        · simp [hq2_eq] at hq2_len
        · have ha := (hq2_mem a).mp (by simp [hq2_eq])
          have hb := (hq2_mem b).mp (by simp [hq2_eq])
          have hab : a ≠ b := by
            rw [hq2_eq] at hq2_nd
            exact (List.nodup_cons.mp hq2_nd).1 ∘ fun h ↦ by simp [h]
          have hpair : tourCost M [a, b] = M.cost a b + M.cost b a := tourCost_pair M a b
          rw [hpair, M.cost_symm b a]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rw [M.cost_symm]; ring
          · ring
          · exact absurd rfl hab
        · simp [hq2_eq] at hq2_len
      have hle := tourCost_le_of_sublist M hq2_sub
      linarith
    linarith

/-- **Rosenkrantz–Stearns–Lewis (1977) theorem for graph exploration**: every Nearest Neighbor
walk on a connected weighted graph with `n` vertices costs at most `(Real.log n + 1 / 2) * OPT`. -/
theorem walkLength_le_log_add_half_opt_of_isNearestNeighborWalk {V : Type*} [Fintype V]
    (I : ExplorationInstance V) {W : I.graph.Walk I.start I.start}
    (hNN : IsNearestNeighborWalk I W) :
    walkLength I.weight W ≤ (Real.log (Fintype.card V) + 1 / 2) * I.opt := by
  classical
  obtain ⟨-, ord, ⟨⟨hord_nd, hord_cov, -⟩, hnn⟩, hWlen⟩ := hNN
  have hlog_nn : 0 ≤ Real.log (Fintype.card V) := by
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨I.start⟩
    exact Real.log_nonneg (by exact_mod_cast hpos)
  have hc_pos : 0 < Real.log (Fintype.card V) + 1 / 2 := by linarith
  suffices h : walkLength I.weight W / (Real.log (Fintype.card V) + 1 / 2) ≤ I.opt by
    rw [mul_comm]
    exact (div_le_iff₀ hc_pos).mp h
  refine le_optTourCost I.connected fun Wopt hWopt ↦ ?_
  rw [div_le_iff₀ hc_pos]
  calc walkLength I.weight W
      = tourCost I.shortestPathMetric ord := hWlen
    _ ≤ (Real.log (Fintype.card V) + 1 / 2) *
          tourCost I.shortestPathMetric Wopt.support.dedup :=
        tourCost_le_log_add_half_of_nn I.shortestPathMetric hord_nd hord_cov hnn
          (List.nodup_dedup _) (fun v ↦ List.mem_dedup.mpr (hWopt v))
    _ ≤ (Real.log (Fintype.card V) + 1 / 2) * walkLength I.weight Wopt :=
        mul_le_mul_of_nonneg_left (tourCost_dedup_shortestPathMetric_le I Wopt) hc_pos.le
    _ = walkLength I.weight Wopt * (Real.log (Fintype.card V) + 1 / 2) := mul_comm _ _

/-! ### Genuine deterministic online Nearest Neighbor algorithm (`nearestNeighborAlg`) -/

/-- The observed subgraph for reaching a single unvisited candidate `u ∉ S` from `S`: keeps all
edges of `I.graph` with both endpoints in `S`, plus edges connecting `S` directly to `u`.
Every edge in this graph is incident to `S` (hence online-observable), and every walk in it
between `S` and `u` avoids all other unvisited vertices. -/
@[expose] def observedToGraph {n : ℕ} (I : ExplorationInstance (Fin n)) (S : Finset (Fin n))
    (u : Fin n) : SimpleGraph (Fin n) where
  Adj a b := I.graph.Adj a b ∧ ((a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ b = u) ∨ (b ∈ S ∧ a = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ I.graph.loopless.irrefl _ h.1⟩

theorem observedToGraph_le {n : ℕ} (I : ExplorationInstance (Fin n)) (S : Finset (Fin n))
    (u : Fin n) : observedToGraph I S u ≤ I.graph :=
  fun _ _ h ↦ h.1

private theorem observedToGraph_weight_nonneg {n : ℕ} (I : ExplorationInstance (Fin n))
    (S : Finset (Fin n)) (u : Fin n) :
    ∀ ⦃a b : Fin n⦄, (observedToGraph I S u).Adj a b → 0 ≤ I.weight s(a, b) :=
  fun _ _ hab ↦ I.weight_nonneg hab.1

theorem observedToGraph_eq_of_agrees {n : ℕ} {I₁ I₂ : ExplorationInstance (Fin n)}
    {S : Finset (Fin n)} (u : Fin n)
    (h : ∀ a ∈ S, ∀ b, I₁.graph.Adj a b ↔ I₂.graph.Adj a b) :
    observedToGraph I₁ S u = observedToGraph I₂ S u := by
  ext a b
  simp only [observedToGraph]
  constructor <;> rintro ⟨hadj, hmem⟩
  · refine ⟨?_, hmem⟩
    rcases hmem with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
    · exact (h a ha b).mp hadj
    · exact (h a ha b).mp hadj
    · exact ((h b hb a).mp hadj.symm).symm
  · refine ⟨?_, hmem⟩
    rcases hmem with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
    · exact (h a ha b).mpr hadj
    · exact (h a ha b).mpr hadj
    · exact ((h b hb a).mpr hadj.symm).symm

/-- Lift a walk starting in `S` whose non-final vertices all lie in `S` into
`observedToGraph I S v`. -/
private def liftObservedWalk {n : ℕ} (I : ExplorationInstance (Fin n)) (S : Finset (Fin n)) :
    ∀ {a b : Fin n} (p : I.graph.Walk a b),
      (∀ z ∈ p.support.dropLast, z ∈ S) → (observedToGraph I S b).Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | a, b, Walk.cons h Walk.nil, hS =>
    have ha : a ∈ S := hS a (by simp)
    have hadj : (observedToGraph I S b).Adj a b := ⟨h, Or.inr (Or.inl ⟨ha, rfl⟩)⟩
    Walk.cons hadj Walk.nil
  | a, b, Walk.cons (v := c) h (Walk.cons h2 q'), hS =>
    have ha : a ∈ S := hS a (by simp [Walk.support_cons, List.dropLast_cons_of_ne_nil])
    have hc : c ∈ S := hS c (by
      simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q')])
    have hadj : (observedToGraph I S b).Adj a c := ⟨h, Or.inl ⟨ha, hc⟩⟩
    have hS' : ∀ z ∈ (Walk.cons h2 q').support.dropLast, z ∈ S := fun z hz ↦
      hS z (by
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
        exact List.mem_cons_of_mem a hz)
    Walk.cons hadj (liftObservedWalk I S (Walk.cons h2 q') hS')

private theorem walkLength_liftObservedWalk {n : ℕ} (I : ExplorationInstance (Fin n))
    (S : Finset (Fin n)) :
    ∀ {a b : Fin n} (p : I.graph.Walk a b) (hS : ∀ z ∈ p.support.dropLast, z ∈ S),
      walkLength I.weight (liftObservedWalk I S p hS) = walkLength I.weight p
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ Walk.nil, _ => rfl
  | a, b, Walk.cons (v := c) h (Walk.cons h2 q'), hS => by
    have ih := walkLength_liftObservedWalk I S (Walk.cons h2 q') (fun z hz ↦
      hS z (by
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
        exact List.mem_cons_of_mem a hz))
    exact congrArg (I.weight s(a, c) + ·) ih

/-- Split a walk from `a ∈ S` to `b ∉ S` at the first vertex outside `S`. -/
private theorem split_first_not_mem {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n)) :
    ∀ {a b : Fin n} (p : G.Walk a b), a ∈ S → b ∉ S →
      ∃ (w : Fin n) (_ : w ∉ S) (p₁ : G.Walk a w) (p₂ : G.Walk w b),
        p = p₁.append p₂ ∧ ∀ z ∈ p₁.support.dropLast, z ∈ S
  | a, _, Walk.nil, ha, hb => absurd ha hb
  | a, b, Walk.cons (v := c) h q, ha, hb => by
    by_cases hc : c ∈ S
    · obtain ⟨w, hw, p₁, p₂, rfl, hS⟩ := split_first_not_mem S q hc hb
      refine ⟨w, hw, Walk.cons h p₁, p₂, rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p₁),
        List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · exact hS z hz'
    · refine ⟨c, hc, h.toWalk, q, rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.mem_singleton] at hz
      exact hz ▸ ha

/-- Every vertex in a walk of `observedToGraph I S u` starting in `S` belongs to `insert u S`. -/
private theorem mem_insert_of_mem_observedToGraph_walk {n : ℕ} (I : ExplorationInstance (Fin n))
    (S : Finset (Fin n)) (u : Fin n) :
    ∀ {a b : Fin n} (p : (observedToGraph I S u).Walk a b), a ∈ S →
      ∀ z ∈ p.support, z ∈ insert u S
  | a, _, Walk.nil, ha, z, hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ Finset.mem_insert_of_mem ha
  | a, _, Walk.cons (v := c) h q, ha, z, hz => by
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Finset.mem_insert_of_mem ha
    · rcases h.2 with ⟨_, hc⟩ | ⟨_, hcu⟩ | ⟨hc, _⟩
      · exact mem_insert_of_mem_observedToGraph_walk I S u q hc z hz'
      · have hstep : ∀ {x y : Fin n} (r : (observedToGraph I S u).Walk x y),
            x ∈ insert u S → ∀ w ∈ r.support, w ∈ insert u S := by
          intro x y r hx w hw
          induction r with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hw
            exact hw ▸ hx
          | @cons x1 y1 z1 h1 r1 ih =>
            simp only [Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact hx
            · have hy1 : y1 ∈ insert u S := by
                rcases h1.2 with ⟨_, h1b⟩ | ⟨_, h1u⟩ | ⟨h1b, _⟩
                · exact Finset.mem_insert_of_mem h1b
                · exact h1u ▸ Finset.mem_insert_self u S
                · exact Finset.mem_insert_of_mem h1b
              exact ih hy1 hw'
        exact hstep q (hcu ▸ Finset.mem_insert_self u S) z hz'
      · exact mem_insert_of_mem_observedToGraph_walk I S u q hc z hz'

/-- The set of unvisited vertices directly reachable from `cur ∈ S` via `observedToGraph I S u`. -/
noncomputable def observableCandidates {n : ℕ} (I : ExplorationInstance (Fin n))
    (S : Finset (Fin n)) (cur : Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun u ↦ u ∉ S ∧ (observedToGraph I S u).Reachable cur u

theorem observableCandidates_ne_nil {n : ℕ} (I : ExplorationInstance (Fin n))
    {S : Finset (Fin n)} {cur : Fin n} (hcur : cur ∈ S) (hS : S ≠ Finset.univ) :
    observableCandidates I S cur ≠ [] := by
  classical
  have ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
    by_contra h
    push Not at h
    exact hS (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨p⟩ := I.connected cur v
  obtain ⟨w, hw, p₁, -, -, hS1⟩ := split_first_not_mem S p hcur hv
  have hw_mem : w ∈ observableCandidates I S cur := by
    unfold observableCandidates
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨hw, ⟨liftObservedWalk I S p₁ hS1⟩⟩
  exact List.ne_nil_of_mem hw_mem

/-- Select the candidate in `l` minimizing `f`, breaking ties strictly in favor of earlier
elements in `l` (so on `List.finRange n` filtered, ties break by smallest `Fin n` index!). -/
private noncomputable def argminFirstReal {α : Type*} (f : α → ℝ) (d : α) : List α → α
  | [] => d
  | [x] => x
  | x :: y :: rest => by
    classical
    let m := argminFirstReal f d (y :: rest)
    exact if f x ≤ f m then x else m

private theorem argminFirstReal_mem {α : Type*} (f : α → ℝ) (d : α) :
    ∀ {l : List α}, l ≠ [] → argminFirstReal f d l ∈ l
  | [], h => absurd rfl h
  | [x], _ => List.mem_singleton_self x
  | x :: y :: rest, _ => by
    classical
    unfold argminFirstReal
    dsimp only
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (argminFirstReal_mem f d (List.cons_ne_nil y rest))

private theorem argminFirstReal_le {α : Type*} (f : α → ℝ) (d : α) :
    ∀ {l : List α} {x : α}, x ∈ l → f (argminFirstReal f d l) ≤ f x
  | [], _, h => nomatch h
  | [a], x, hx => by simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | a :: b :: rest, x, hx => by
    classical
    unfold argminFirstReal
    dsimp only
    set m := argminFirstReal f d (b :: rest)
    have ih : ∀ z ∈ b :: rest, f m ≤ f z := fun _ hz ↦ argminFirstReal_le f d hz
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs with h
      · exact le_rfl
      · push Not at h; exact h.le
    · split_ifs with h
      · exact h.trans (ih x hx')
      · exact ih x hx'

/-- If the head element `a` of `a :: rest` minimizes `f`, `argminFirstReal` selects `a`! -/
private theorem argminFirstReal_cons_of_le {α : Type*} (f : α → ℝ) (d : α) (a : α) (rest : List α)
    (h : ∀ x ∈ rest, f a ≤ f x) : argminFirstReal f d (a :: rest) = a := by
  cases rest with
  | nil => rfl
  | cons b rest' =>
    classical
    unfold argminFirstReal
    dsimp only
    exact ite_eq_left (h _ (argminFirstReal_mem f d (List.cons_ne_nil b rest')))

private theorem argminFirstReal_congr {α : Type*} {f g : α → ℝ} (d : α) :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
      argminFirstReal f d l = argminFirstReal g d l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    classical
    unfold argminFirstReal
    dsimp only
    have hih := argminFirstReal_congr d (l := b :: rest)
      (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    have ha : f a = g a := h a List.mem_cons_self
    have hm_mem : argminFirstReal f d (b :: rest) ∈ b :: rest :=
      argminFirstReal_mem f d (List.cons_ne_nil b rest)
    have hm : f (argminFirstReal f d (b :: rest)) = g (argminFirstReal g d (b :: rest)) := by
      rw [← hih]
      exact h _ (List.mem_cons_of_mem a hm_mem)
    rw [ha, hm, hih]

/-- The next unvisited target selected online by Nearest Neighbor from current vertex `cur`
given visited set `S`: minimizes `vertexDist (observedToGraph I S u) I.weight cur u` among
`observableCandidates I S cur`, breaking ties by smallest `Fin n` index. -/
noncomputable def nnNextTarget {n : ℕ} (I : ExplorationInstance (Fin n))
    (S : Finset (Fin n)) (cur : Fin n) : Fin n :=
  argminFirstReal (fun u ↦ vertexDist (observedToGraph I S u) I.weight cur u) cur
    (observableCandidates I S cur)

/-- **Online = Offline Nearest Neighbor Lemma**: the online target `u* = nnNextTarget I S cur`
is unvisited, reachable in `observedToGraph I S u*`, achieves the true shortest-path distance
`vertexDist (observedToGraph I S u*) I.weight cur u* = vertexDist I.graph I.weight cur u*`, and
minimizes `vertexDist I.graph I.weight cur v` over all unvisited `v ∉ S`. -/
theorem nnNextTarget_spec {n : ℕ} (I : ExplorationInstance (Fin n))
    {S : Finset (Fin n)} {cur : Fin n} (hcur : cur ∈ S) (hS : S ≠ Finset.univ) :
    let u := nnNextTarget I S cur
    u ∉ S ∧
    (observedToGraph I S u).Reachable cur u ∧
    vertexDist (observedToGraph I S u) I.weight cur u = vertexDist I.graph I.weight cur u ∧
    ∀ v : Fin n, v ∉ S →
      vertexDist I.graph I.weight cur u ≤ vertexDist I.graph I.weight cur v := by
  classical
  set u := nnNextTarget I S cur
  have hne := observableCandidates_ne_nil I hcur hS
  have hu_mem : u ∈ observableCandidates I S cur := argminFirstReal_mem _ cur hne
  have hu_prop : u ∉ S ∧ (observedToGraph I S u).Reachable cur u := by
    unfold observableCandidates at hu_mem
    simpa [List.mem_filter] using hu_mem
  have hle_all : ∀ v : Fin n, v ∉ S →
      vertexDist (observedToGraph I S u) I.weight cur u ≤ vertexDist I.graph I.weight cur v := by
    intro v hv
    obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist I.weight_nonneg (I.connected cur v)
    obtain ⟨w, hw, p₁, p₂, heq, hS1⟩ := split_first_not_mem S p hcur hv
    have hw_cand : w ∈ observableCandidates I S cur := by
      unfold observableCandidates
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨hw, ⟨liftObservedWalk I S p₁ hS1⟩⟩
    have hmin : vertexDist (observedToGraph I S u) I.weight cur u ≤
        vertexDist (observedToGraph I S w) I.weight cur w :=
      argminFirstReal_le (fun z ↦ vertexDist (observedToGraph I S z) I.weight cur z)
        cur hw_cand
    have hp₁_le : vertexDist (observedToGraph I S w) I.weight cur w ≤ walkLength I.weight p₁ := by
      calc vertexDist (observedToGraph I S w) I.weight cur w
          ≤ walkLength I.weight (liftObservedWalk I S p₁ hS1) :=
            vertexDist_le (observedToGraph_weight_nonneg I S w) _
        _ = walkLength I.weight p₁ := walkLength_liftObservedWalk I S p₁ hS1
    have hp₂_nn : 0 ≤ walkLength I.weight p₂ := walkLength_nonneg I.weight I.weight_nonneg p₂
    have hlen_p : walkLength I.weight p = walkLength I.weight p₁ + walkLength I.weight p₂ := by
      rw [heq, walkLength_append]
    linarith
  have hge_true : vertexDist I.graph I.weight cur u ≤
      vertexDist (observedToGraph I S u) I.weight cur u := by
    obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist
      (observedToGraph_weight_nonneg I S u) hu_prop.2
    rw [← hp, ← walkLength_mapLe (observedToGraph_le I S u) I.weight p]
    exact vertexDist_le I.weight_nonneg _
  have heq_dist : vertexDist (observedToGraph I S u) I.weight cur u =
      vertexDist I.graph I.weight cur u :=
    le_antisymm (hle_all u hu_prop.1) hge_true
  exact ⟨hu_prop.1, hu_prop.2, heq_dist, fun v hv ↦ heq_dist ▸ hle_all v hv⟩

/-- Deterministically pick a shortest path in `H` depending only on `(H, w|_H, u, v)`. -/
private noncomputable def chooseShortestPath {n : ℕ} (H : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (hw : ∀ ⦃a b : Fin n⦄, H.Adj a b → 0 ≤ w s(a, b))
    {u v : Fin n} (hr : H.Reachable u v) : H.Walk u v :=
  Classical.choose (exists_isPath_walkLength_eq_vertexDist hw hr)

private theorem walkLength_chooseShortestPath {n : ℕ} (H : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (hw : ∀ ⦃a b : Fin n⦄, H.Adj a b → 0 ≤ w s(a, b))
    {u v : Fin n} (hr : H.Reachable u v) :
    walkLength w (chooseShortestPath H w hw hr) = vertexDist H w u v :=
  (Classical.choose_spec (exists_isPath_walkLength_eq_vertexDist hw hr)).2

/-- Normalize edge weights outside `H` to `0` so `chooseShortestPath` depends strictly on edges
present in `H`. -/
private noncomputable def restrictWeight {n : ℕ} (H : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) : Sym2 (Fin n) → ℝ := by
  classical
  exact fun e ↦ if e ∈ H.edgeSet then w e else 0

private theorem walkLength_restrictWeight {n : ℕ} {H : SimpleGraph (Fin n)}
    (w : Sym2 (Fin n) → ℝ) {u v : Fin n} (p : H.Walk u v) :
    walkLength (restrictWeight H w) p = walkLength w p := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    rw [walkLength_cons, walkLength_cons, ih]
    congr 1
    unfold restrictWeight
    exact ite_eq_left hab

private theorem restrictWeight_nonneg {n : ℕ} {H : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ ⦃a b : Fin n⦄, H.Adj a b → 0 ≤ w s(a, b)) ⦃a b : Fin n⦄ (hab : H.Adj a b) :
    0 ≤ restrictWeight H w s(a, b) := by
  unfold restrictWeight
  have hmem : s(a, b) ∈ H.edgeSet := hab
  rw [ite_eq_left hmem]
  exact hw hab

private theorem vertexDist_restrictWeight {n : ℕ} {H : SimpleGraph (Fin n)}
    (w : Sym2 (Fin n) → ℝ) (hw : ∀ ⦃a b : Fin n⦄, H.Adj a b → 0 ≤ w s(a, b))
    {u v : Fin n} (hr : H.Reachable u v) :
    vertexDist H (restrictWeight H w) u v = vertexDist H w u v := by
  apply le_antisymm
  · obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist hw hr
    rw [← hp, ← walkLength_restrictWeight w p]
    exact vertexDist_le (restrictWeight_nonneg hw) p
  · obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist (restrictWeight_nonneg hw) hr
    rw [← hp, walkLength_restrictWeight w p]
    exact vertexDist_le hw p

/-- Build the NN exploration walk and visited order recursively over remaining unvisited count
`rem`. Returns `(last, walk_from_cur_to_start, order_tail)`. -/
noncomputable def nnLoop {n : ℕ} (I : ExplorationInstance (Fin n)) :
    (rem : ℕ) → (S : Finset (Fin n)) → (cur : Fin n) →
      cur ∈ S → S.card + rem = n →
      I.graph.Walk cur I.start × List (Fin n)
  | 0, _, cur, _, _ =>
    let p := chooseShortestPath I.graph (restrictWeight I.graph I.weight)
      (restrictWeight_nonneg I.weight_nonneg) (I.connected cur I.start)
    (p, [])
  | rem + 1, S, cur, hcur, hcard =>
    have hS : S ≠ Finset.univ := by
      intro huniv
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    let spec := nnNextTarget_spec I hcur hS
    let u := nnNextTarget I S cur
    let H := observedToGraph I S u
    let p_step : I.graph.Walk cur u :=
      (chooseShortestPath H (restrictWeight H I.weight)
        (restrictWeight_nonneg fun _ _ hab ↦ I.weight_nonneg hab.1) spec.2.1).mapLe
          (observedToGraph_le I S u)
    have hcard' : (insert u S).card + rem = n := by
      rw [Finset.card_insert_of_notMem spec.1]
      omega
    let next := nnLoop I rem (insert u S) u (Finset.mem_insert_self u S) hcard'
    (p_step.append next.1, u :: next.2)

/-- The closed walk executed by `nearestNeighborAlg` on `I`. -/
noncomputable def nnWalk {n : ℕ} (I : ExplorationInstance (Fin n)) :
    I.graph.Walk I.start I.start :=
  (nnLoop I (n - 1) {I.start} I.start (Finset.mem_singleton_self I.start) (by
    rw [Finset.card_singleton]; have := I.start.isLt; omega)).1

/-- The visiting order produced by `nearestNeighborAlg` on `I`. -/
noncomputable def nnOrder {n : ℕ} (I : ExplorationInstance (Fin n)) : List (Fin n) :=
  I.start :: (nnLoop I (n - 1) {I.start} I.start (Finset.mem_singleton_self I.start) (by
    rw [Finset.card_singleton]; have := I.start.isLt; omega)).2

private theorem nnLoop_spec {n : ℕ} (I : ExplorationInstance (Fin n)) :
    ∀ (rem : ℕ) (S : Finset (Fin n)) (cur : Fin n) (hcur : cur ∈ S) (hcard : S.card + rem = n),
      let res := nnLoop I rem S cur hcur hcard
      (∀ v, v ∉ S → v ∈ res.2) ∧
      (∀ v ∈ res.2, v ∉ S) ∧
      res.2.Nodup ∧
      (∀ v ∈ res.2, v ∈ res.1.support) ∧
      walkLength I.weight res.1 =
        Cslib.Algorithms.Lean.TSP.walkCost I.shortestPathMetric.cost cur res.2 I.start ∧
      (∀ (i j : ℕ) (hi : i + 1 < (cur :: res.2).length) (hj : j < (cur :: res.2).length),
        i < j →
        vertexDist I.graph I.weight (cur :: res.2)[i] (cur :: res.2)[i + 1] ≤
          vertexDist I.graph I.weight (cur :: res.2)[i] (cur :: res.2)[j])
  | 0, S, cur, hcur, hcard => by
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
    dsimp only [nnLoop]
    refine ⟨fun v hv ↦ absurd (huniv ▸ Finset.mem_univ v) hv,
      fun _ h ↦ absurd h List.not_mem_nil,
      List.nodup_nil,
      fun _ h ↦ absurd h List.not_mem_nil,
      ?_, fun i j hi _ _ ↦ by simp at hi⟩
    rw [← walkLength_restrictWeight, walkLength_chooseShortestPath,
      vertexDist_restrictWeight _ I.weight_nonneg (I.connected cur I.start)]
    rfl
  | rem + 1, S, cur, hcur, hcard => by
    have hS : S ≠ Finset.univ := by
      intro huniv; rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
    have spec := nnNextTarget_spec I hcur hS
    set u := nnNextTarget I S cur
    set H := observedToGraph I S u
    have hcard' : (insert u S).card + rem = n := by
      rw [Finset.card_insert_of_notMem spec.1]; omega
    obtain ⟨hcov', hdisj', hnd', hsup', hlen', hnn'⟩ :=
      nnLoop_spec I rem (insert u S) u (Finset.mem_insert_self u S) hcard'
    dsimp only [nnLoop]
    have hp_len : walkLength I.weight
        ((chooseShortestPath H (restrictWeight H I.weight)
          (restrictWeight_nonneg (observedToGraph_weight_nonneg I S u)) spec.2.1).mapLe
            (observedToGraph_le I S u)) = vertexDist I.graph I.weight cur u := by
      rw [walkLength_mapLe, ← walkLength_restrictWeight, walkLength_chooseShortestPath,
        vertexDist_restrictWeight _ (observedToGraph_weight_nonneg I S u) spec.2.1, spec.2.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      by_cases hvu : v = u
      · exact hvu ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem u (hcov' v (by simp [hv, hvu]))
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact spec.1
      · exact fun hS' ↦ hdisj' v hv' (Finset.mem_insert_of_mem hS')
    · exact List.nodup_cons.mpr ⟨fun hu ↦ hdisj' u hu (Finset.mem_insert_self u S), hnd'⟩
    · intro v hv
      rw [Walk.mem_support_append_iff]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inr (Walk.start_mem_support _)
      · exact Or.inr (hsup' v hv')
    · rw [walkLength_append, hp_len, hlen']
      rfl
    · intro i j hi hj hlt
      change i + 1 < (cur :: u :: (nnLoop I rem (insert u S) u (Finset.mem_insert_self u S)
        hcard').2).length at hi
      change j < (cur :: u :: (nnLoop I rem (insert u S) u (Finset.mem_insert_self u S)
        hcard').2).length at hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          cases j' with
          | zero => exact le_rfl
          | succ j'' =>
            have hj'' : j'' < (nnLoop I rem (insert u S) u
                (Finset.mem_insert_self u S) hcard').2.length := by
              simp only [List.length_cons] at hj; omega
            have hmem : (nnLoop I rem (insert u S) u
                (Finset.mem_insert_self u S) hcard').2[j'']'hj'' ∈
                (nnLoop I rem (insert u S) u
                (Finset.mem_insert_self u S) hcard').2 := List.getElem_mem _
            exact spec.2.2.2 _ (fun hS' ↦ hdisj' _ hmem (Finset.mem_insert_of_mem hS'))
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact hnn' i' j' (by simp only [List.length_cons] at hi ⊢; omega)
            (by simp only [List.length_cons] at hj ⊢; omega) (by omega)

theorem nnWalk_isNearestNeighborWalk {n : ℕ} (I : ExplorationInstance (Fin n)) :
    IsNearestNeighborWalk I (nnWalk I) := by
  have hcard : ({I.start} : Finset (Fin n)).card + (n - 1) = n := by
    rw [Finset.card_singleton]; have := I.start.isLt; omega
  obtain ⟨hcov, hdisj, hnd, hsup, hlen, hnn⟩ :=
    nnLoop_spec I (n - 1) {I.start} I.start (Finset.mem_singleton_self I.start) hcard
  have hcovW : IsCoveringWalk I.graph I.start (nnWalk I) := by
    intro v
    by_cases hvs : v = I.start
    · exact hvs.symm ▸ Walk.start_mem_support _
    · exact hsup v (hcov v (by simp [hvs]))
  refine ⟨hcovW, nnOrder I, ⟨⟨?_, ?_, rfl⟩, hnn⟩, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun hs ↦ hdisj I.start hs (Finset.mem_singleton_self _), hnd⟩
  · intro v
    by_cases hvs : v = I.start
    · exact hvs ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem I.start (hcov v (by simp [hvs]))
  · rw [nnWalk, hlen, nnOrder, tourCost_cons]

/-- Helper: if two exploration instances agree on all edges incident to `S`, then `nnNextTarget`
selects the exact same target vertex and the same step walk support. -/
private theorem nnStep_congr {n : ℕ} {I₁ I₂ : ExplorationInstance (Fin n)}
    {S : Finset (Fin n)} {cur : Fin n}
    (hagr : ∀ a ∈ S, ∀ b : Fin n,
      (I₁.graph.Adj a b ↔ I₂.graph.Adj a b) ∧
      (I₁.graph.Adj a b → I₁.weight s(a, b) = I₂.weight s(a, b))) :
    nnNextTarget I₁ S cur = nnNextTarget I₂ S cur ∧
    ∀ (u : Fin n),
      observedToGraph I₁ S u = observedToGraph I₂ S u ∧
      restrictWeight (observedToGraph I₁ S u) I₁.weight =
        restrictWeight (observedToGraph I₂ S u) I₂.weight := by
  have hobs : ∀ u : Fin n,
      observedToGraph I₁ S u = observedToGraph I₂ S u ∧
      restrictWeight (observedToGraph I₁ S u) I₁.weight =
        restrictWeight (observedToGraph I₂ S u) I₂.weight := by
    intro u
    have hG : observedToGraph I₁ S u = observedToGraph I₂ S u :=
      observedToGraph_eq_of_agrees u fun a ha b ↦ (hagr a ha b).1
    refine ⟨hG, ?_⟩
    funext e
    induction e using Sym2.ind with
    | _ a b =>
      unfold restrictWeight
      rw [hG]
      by_cases he : s(a, b) ∈ (observedToGraph I₂ S u).edgeSet
      · rw [ite_eq_left he, ite_eq_left he]
        have he1 : (observedToGraph I₁ S u).Adj a b := hG ▸ he
        rcases he1.2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
        · exact (hagr a ha b).2 he1.1
        · exact (hagr a ha b).2 he1.1
        · rw [Sym2.eq_swap]; exact (hagr b hb a).2 he1.1.symm
      · rw [ite_eq_right he, ite_eq_right he]
  refine ⟨?_, hobs⟩
  have hcand : observableCandidates I₁ S cur = observableCandidates I₂ S cur := by
    classical
    unfold observableCandidates
    congr 1
    funext u
    rw [(hobs u).1]
  unfold nnNextTarget
  rw [hcand]
  refine argminFirstReal_congr cur fun u hu ↦ ?_
  classical
  have hr₂ : (observedToGraph I₂ S u).Reachable cur u := by
    unfold observableCandidates at hu
    exact (by simpa [List.mem_filter] using hu : u ∉ S ∧ _).2
  have hr₁ : (observedToGraph I₁ S u).Reachable cur u := (hobs u).1.symm ▸ hr₂
  rw [← vertexDist_restrictWeight _ (observedToGraph_weight_nonneg I₁ S u) hr₁,
    ← vertexDist_restrictWeight _ (observedToGraph_weight_nonneg I₂ S u) hr₂,
    (hobs u).2, (hobs u).1]

private theorem chooseShortestPath_support_congr {n : ℕ} {H₁ H₂ : SimpleGraph (Fin n)}
    {w₁ w₂ : Sym2 (Fin n) → ℝ}
    (hw₁ : ∀ ⦃a b : Fin n⦄, H₁.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₂ : ∀ ⦃a b : Fin n⦄, H₂.Adj a b → 0 ≤ w₂ s(a, b))
    {u v : Fin n} (hr₁ : H₁.Reachable u v) (hr₂ : H₂.Reachable u v)
    (hH : H₁ = H₂) (hw : w₁ = w₂) :
    (chooseShortestPath H₁ w₁ hw₁ hr₁).support = (chooseShortestPath H₂ w₂ hw₂ hr₂).support := by
  subst hH; subst hw; rfl

/-- Prefix causality of `nnLoop`: if `I₁` and `I₂` agree on all edges incident to `S` and also on
all edges incident to the first `k + 1` vertices of `(nnLoop I₁ ...).1.support`, then they agree
on the first `k + 2` vertices! -/
private theorem nnLoop_causal {n : ℕ} {I₁ I₂ : ExplorationInstance (Fin n)}
    (hs : I₁.start = I₂.start) :
    ∀ (rem : ℕ) (S : Finset (Fin n)) (cur : Fin n) (hcur : cur ∈ S) (hcard : S.card + rem = n)
      (k : ℕ),
      (∀ a ∈ S, ∀ b : Fin n,
        (I₁.graph.Adj a b ↔ I₂.graph.Adj a b) ∧
        (I₁.graph.Adj a b → I₁.weight s(a, b) = I₂.weight s(a, b))) →
      I₁.AgreesOn I₂ ((nnLoop I₁ rem S cur hcur hcard).1.support.take (k + 1)) →
      (nnLoop I₁ rem S cur hcur hcard).1.support.take (k + 2) =
        (nnLoop I₂ rem S cur hcur hcard).1.support.take (k + 2)
  | 0, S, cur, hcur, hcard, k, hSagr, _ => by
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
    have hG : I₁.graph = I₂.graph := by
      ext a b; exact (hSagr a (huniv ▸ Finset.mem_univ a) b).1
    have hW : restrictWeight I₁.graph I₁.weight = restrictWeight I₂.graph I₂.weight := by
      funext e
      induction e using Sym2.ind with
      | _ a b =>
        unfold restrictWeight
        rw [hG]
        by_cases he : s(a, b) ∈ I₂.graph.edgeSet
        · rw [ite_eq_left he, ite_eq_left he]
          exact (hSagr a (huniv ▸ Finset.mem_univ a) b).2 (hG ▸ he)
        · rw [ite_eq_right he, ite_eq_right he]
    dsimp only [nnLoop]
    have hsup : (chooseShortestPath I₁.graph (restrictWeight I₁.graph I₁.weight)
        (restrictWeight_nonneg I₁.weight_nonneg) (I₁.connected cur I₁.start)).support =
      (chooseShortestPath I₂.graph (restrictWeight I₂.graph I₂.weight)
        (restrictWeight_nonneg I₂.weight_nonneg) (I₂.connected cur I₂.start)).support := by
      revert hs
      cases I₁; cases I₂; dsimp only at hG hW ⊢
      intro hs; subst hs
      exact chooseShortestPath_support_congr _ _ _ _ hG hW
    rw [hsup]
  | rem + 1, S, cur, hcur, hcard, k, hSagr, hagr => by
    have hS : S ≠ Finset.univ := by
      intro huniv; rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
    obtain ⟨hu_eq, hobs⟩ := nnStep_congr (cur := cur) hSagr
    set u₁ := nnNextTarget I₁ S cur
    set u₂ := nnNextTarget I₂ S cur
    have spec₁ := nnNextTarget_spec I₁ hcur hS
    have spec₂ := nnNextTarget_spec I₂ hcur hS
    set p₁ : I₁.graph.Walk cur u₁ :=
      (chooseShortestPath (observedToGraph I₁ S u₁)
        (restrictWeight (observedToGraph I₁ S u₁) I₁.weight)
        (restrictWeight_nonneg fun _ _ hab ↦ I₁.weight_nonneg hab.1) spec₁.2.1).mapLe
          (observedToGraph_le I₁ S u₁)
    set p₂ : I₂.graph.Walk cur u₂ :=
      (chooseShortestPath (observedToGraph I₂ S u₂)
        (restrictWeight (observedToGraph I₂ S u₂) I₂.weight)
        (restrictWeight_nonneg fun _ _ hab ↦ I₂.weight_nonneg hab.1) spec₂.2.1).mapLe
          (observedToGraph_le I₂ S u₂)
    have hp_sup : p₁.support = p₂.support := by
      have hmap1 : p₁.support =
          (chooseShortestPath (observedToGraph I₁ S u₁)
            (restrictWeight (observedToGraph I₁ S u₁) I₁.weight)
            (restrictWeight_nonneg fun _ _ hab ↦ I₁.weight_nonneg hab.1) spec₁.2.1).support := by
        dsimp only [p₁]; rw [Walk.mapLe, Walk.support_map]; exact List.map_id _
      have hmap2 : p₂.support =
          (chooseShortestPath (observedToGraph I₂ S u₂)
            (restrictWeight (observedToGraph I₂ S u₂) I₂.weight)
            (restrictWeight_nonneg fun _ _ hab ↦ I₂.weight_nonneg hab.1) spec₂.2.1).support := by
        dsimp only [p₂]; rw [Walk.mapLe, Walk.support_map]; exact List.map_id _
      rw [hmap1, hmap2]
      have hG : observedToGraph I₁ S u₁ = observedToGraph I₂ S u₂ := by
        rw [← hu_eq]; exact (hobs u₁).1
      have hW : restrictWeight (observedToGraph I₁ S u₁) I₁.weight =
          restrictWeight (observedToGraph I₂ S u₂) I₂.weight := by
        rw [← hu_eq]; exact (hobs u₁).2
      have hcongr : ∀ {v₁ v₂ : Fin n} (hv : v₁ = v₂)
          (hr₁ : (observedToGraph I₁ S u₁).Reachable cur v₁)
          (hr₂ : (observedToGraph I₂ S u₂).Reachable cur v₂),
          (chooseShortestPath (observedToGraph I₁ S u₁)
            (restrictWeight (observedToGraph I₁ S u₁) I₁.weight)
            (restrictWeight_nonneg fun _ _ hab ↦ I₁.weight_nonneg hab.1) hr₁).support =
          (chooseShortestPath (observedToGraph I₂ S u₂)
            (restrictWeight (observedToGraph I₂ S u₂) I₂.weight)
            (restrictWeight_nonneg fun _ _ hab ↦ I₂.weight_nonneg hab.1) hr₂).support := by
        intro v₁ v₂ hv hr₁ hr₂; subst hv
        exact chooseShortestPath_support_congr _ _ hr₁ hr₂ hG hW
      exact hcongr hu_eq spec₁.2.1 spec₂.2.1
    have hcard₁' : (insert u₁ S).card + rem = n := by
      rw [Finset.card_insert_of_notMem spec₁.1]; omega
    have hcard₂' : (insert u₂ S).card + rem = n := by
      rw [Finset.card_insert_of_notMem spec₂.1]; omega
    dsimp only [nnLoop] at hagr ⊢
    rw [support_append_eq_dropLast_append] at hagr
    rw [support_append_eq_dropLast_append, support_append_eq_dropLast_append]
    set L := p₁.support.dropLast
    have hL2 : p₂.support.dropLast = L := by simp [L, hp_sup]
    rw [hL2]
    by_cases hk : k + 1 < L.length
    · rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    · push Not at hk
      by_cases hk' : k + 1 = L.length
      · rw [List.take_append, List.take_append, show k + 2 - L.length = 1 by omega]
        congr 1
        set q₁ := (nnLoop I₁ rem (insert u₁ S) u₁ (Finset.mem_insert_self u₁ S) hcard₁').1
        set q₂ := (nnLoop I₂ rem (insert u₂ S) u₂ (Finset.mem_insert_self u₂ S) hcard₂').1
        have hh1 : q₁.support.head (Walk.support_ne_nil _) = u₁ := Walk.head_support _
        have hh2 : q₂.support.head (Walk.support_ne_nil _) = u₂ := Walk.head_support _
        cases hA : q₁.support with
        | nil => exact absurd hA (Walk.support_ne_nil _)
        | cons a1 r1 =>
          cases hB : q₂.support with
          | nil => exact absurd hB (Walk.support_ne_nil _)
          | cons a2 r2 =>
            simp only [hA, List.head_cons] at hh1
            simp only [hB, List.head_cons] at hh2
            simp [hh1, hh2, hu_eq]
      · set k' := k - L.length
        have hk1 : k + 1 = L.length + (k' + 1) := by omega
        have hk2 : k + 2 = L.length + (k' + 2) := by omega
        have hLtake : L.take (L.length + (k' + 1)) = L := List.take_of_length_le (by omega)
        rw [hk1, List.take_append, hLtake, Nat.add_sub_cancel_left] at hagr
        have hu1_mem : u₁ ∈
            (nnLoop I₁ rem (insert u₁ S) u₁ (Finset.mem_insert_self u₁ S) hcard₁').1.support.take
              (k' + 1) := by
          set q₁ := (nnLoop I₁ rem (insert u₁ S) u₁ (Finset.mem_insert_self u₁ S) hcard₁').1
          have hh1 : q₁.support.head (Walk.support_ne_nil _) = u₁ := Walk.head_support _
          cases hA : q₁.support with
          | nil => exact absurd hA (Walk.support_ne_nil _)
          | cons a1 r1 =>
            simp only [hA, List.head_cons] at hh1
            subst hh1
            simp
        have hSagr' : ∀ a ∈ insert u₁ S, ∀ b : Fin n,
            (I₁.graph.Adj a b ↔ I₂.graph.Adj a b) ∧
            (I₁.graph.Adj a b → I₁.weight s(a, b) = I₂.weight s(a, b)) := by
          intro a ha b
          rcases Finset.mem_insert.mp ha with rfl | haS
          · exact hagr u₁ (List.mem_append_right _ hu1_mem) b
          · exact hSagr a haS b
        have hagr' : I₁.AgreesOn I₂
            ((nnLoop I₁ rem (insert u₁ S) u₁ (Finset.mem_insert_self u₁ S) hcard₁').1.support.take
              (k' + 1)) :=
          fun a ha b ↦ hagr a (List.mem_append_right _ ha) b
        have ih := nnLoop_causal hs rem (insert u₁ S) u₁ (Finset.mem_insert_self u₁ S) hcard₁' k'
          hSagr' hagr'
        rw [hk2, List.take_append, List.take_append, Nat.add_sub_cancel_left]
        congr 1
        have hcongr2 : ∀ {v₁ v₂ : Fin n} (hv : v₁ = v₂)
            (h1 : (insert v₁ S).card + rem = n) (h2 : (insert v₂ S).card + rem = n),
            (nnLoop I₂ rem (insert v₁ S) v₁ (Finset.mem_insert_self v₁ S) h1).1.support =
            (nnLoop I₂ rem (insert v₂ S) v₂ (Finset.mem_insert_self v₂ S) h2).1.support := by
          intro v₁ v₂ hv _ _; subst hv; rfl
        rw [← hcongr2 hu_eq hcard₁' hcard₂']
        exact ih

/-- **Deterministic online Nearest Neighbor algorithm** (`nearestNeighborAlg`): a genuine causal
`OnlineExplorationAlg` breaking ties by smallest `Fin n` index. -/
noncomputable def nearestNeighborAlg : OnlineExplorationAlg where
  run I := nnWalk I
  covers I := (nnWalk_isNearestNeighborWalk I).1
  causal := by
    intro n I₁ I₂ t hs _ hagr
    have hcard : ({I₁.start} : Finset (Fin n)).card + (n - 1) = n := by
      rw [Finset.card_singleton]; have := I₁.start.isLt; omega
    have hSagr : ∀ a ∈ ({I₁.start} : Finset (Fin n)), ∀ b : Fin n,
        (I₁.graph.Adj a b ↔ I₂.graph.Adj a b) ∧
        (I₁.graph.Adj a b → I₁.weight s(a, b) = I₂.weight s(a, b)) := by
      intro a ha b
      rw [Finset.mem_singleton] at ha
      subst ha
      have hs_mem : I₁.start ∈ (nnWalk I₁).support.take (t + 1) := by
        have hhd : (nnWalk I₁).support.head (Walk.support_ne_nil _) = I₁.start :=
          Walk.head_support _
        cases hL : (nnWalk I₁).support with
        | nil => exact absurd hL (Walk.support_ne_nil _)
        | cons u r =>
          simp only [hL, List.head_cons] at hhd
          subst hhd
          simp
      exact hagr I₁.start hs_mem b
    have hloop := nnLoop_causal hs (n - 1) {I₁.start} I₁.start
      (Finset.mem_singleton_self I₁.start) hcard t hSagr hagr
    have h2 : (nnWalk I₂).support =
        (nnLoop I₂ (n - 1) {I₁.start} I₁.start
          (Finset.mem_singleton_self I₁.start) hcard).1.support := by
      have hcongr : ∀ {s₁ s₂ : Fin n} (h : s₁ = s₂)
          (h1 : ({s₁} : Finset (Fin n)).card + (n - 1) = n)
          (h2 : ({s₂} : Finset (Fin n)).card + (n - 1) = n),
          (nnLoop I₂ (n - 1) {s₁} s₁ (Finset.mem_singleton_self s₁) h1).1.support =
          (nnLoop I₂ (n - 1) {s₂} s₂ (Finset.mem_singleton_self s₂) h2).1.support := by
        intro s₁ s₂ h _ _; subst h; rfl
      exact (hcongr hs hcard _).symm
    rw [h2]
    exact hloop

/-- **Rosenkrantz–Stearns–Lewis competitiveness of `nearestNeighborAlg`**: on graphs with at most
`m` vertices (`m ≥ 1`), `nearestNeighborAlg` is `(Real.log m + 1 / 2)`-competitive. -/
theorem nearestNeighborAlg_isCompetitiveOn (m : ℕ) (hm : 1 ≤ m) :
    nearestNeighborAlg.IsCompetitiveOn m (Real.log m + 1 / 2) := by
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  refine ⟨by linarith, fun {n} I hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by have := I.start.isLt; omega
  have h1 := walkLength_le_log_add_half_opt_of_isNearestNeighborWalk I
    (nnWalk_isNearestNeighborWalk I)
  rw [Fintype.card_fin] at h1
  have hlog_le : Real.log n ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn)
  calc nearestNeighborAlg.cost I
      ≤ (Real.log n + 1 / 2) * I.opt := h1
    _ ≤ (Real.log m + 1 / 2) * I.opt :=
        mul_le_mul_of_nonneg_right (by linarith) I.opt_nonneg

/-- **Unit-weight / strictly positive tie-breaking characterization of `nearestNeighborAlg`**:
if `I` has strictly positive edge weights and the identity order `0, 1, ..., n - 1` is a Nearest
Neighbor order on `I` starting at `0`, then `nearestNeighborAlg` visits the vertices in the exact
order `0, 1, ..., n - 1` (and incurs cost `tourCost I.shortestPathMetric (List.finRange n)`). -/
theorem nearestNeighborAlg_cost_of_finRange_nnOrder {n : ℕ} (I : ExplorationInstance (Fin n))
    (hpos : ∀ ⦃a b : Fin n⦄, I.graph.Adj a b → 0 < I.weight s(a, b))
    (hstart : I.start.1 = 0)
    (hnn : ∀ (i j : Fin n), (hi : i.1 + 1 < n) → i.1 < j.1 →
      vertexDist I.graph I.weight i ⟨i.1 + 1, hi⟩ ≤ vertexDist I.graph I.weight i j) :
    nearestNeighborAlg.cost I = tourCost I.shortestPathMetric (List.finRange n) := by
  classical
  -- Prove by induction on `rem` that `nnLoop` visits `k, k+1, ..., n-1` in exact order!
  have hloop : ∀ (rem : ℕ) (k : ℕ) (hk : k < n) (hrem : (k + 1) + rem = n),
      let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 ≤ k
      have hcur : (⟨k, hk⟩ : Fin n) ∈ S := by simp [S]
      have hcard : S.card + rem = n := by
        have hSc : S.card = k + 1 := by
          have : S = Finset.Iic ⟨k, hk⟩ := by ext x; simp [S, Fin.le_iff_val_le_val]
          rw [this, Fin.card_Iic]
        omega
      (nnLoop I rem S ⟨k, hk⟩ hcur hcard).2 =
        (List.finRange n).drop (k + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk hrem
      dsimp only [nnLoop]
      rw [List.drop_of_length_le (by simp; omega)]
    | succ rem ih =>
      intro k hk hrem
      dsimp only
      set S : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 ≤ k
      have hcur : (⟨k, hk⟩ : Fin n) ∈ S := by simp [S]
      have hSc : S.card = k + 1 := by
        have : S = Finset.Iic ⟨k, hk⟩ := by ext x; simp [S, Fin.le_iff_val_le_val]
        rw [this, Fin.card_Iic]
      have hcard : S.card + (rem + 1) = n := by omega
      have hS : S ≠ Finset.univ := by
        intro huniv; rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
      -- Show `u_next = ⟨k + 1, _⟩` is in `observableCandidates` and achieves the minimum!
      let nextV : Fin n := ⟨k + 1, by omega⟩
      have hnext_notS : nextV ∉ S := by simp [S, nextV]
      have hnext_cand : nextV ∈ observableCandidates I S ⟨k, hk⟩ ∧
          vertexDist (observedToGraph I S nextV) I.weight ⟨k, hk⟩ nextV =
            vertexDist I.graph I.weight ⟨k, hk⟩ nextV := by
        obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist I.weight_nonneg
          (I.connected ⟨k, hk⟩ nextV)
        obtain ⟨w, hw, p₁, p₂, heq, hS1⟩ := split_first_not_mem S p hcur hnext_notS
        have hw_gt : k < w.1 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw
          exact hw
        have hmin_next : vertexDist I.graph I.weight ⟨k, hk⟩ nextV ≤
            vertexDist I.graph I.weight ⟨k, hk⟩ w := hnn ⟨k, hk⟩ w (by dsimp; omega) hw_gt
        have hp_sum : walkLength I.weight p = walkLength I.weight p₁ + walkLength I.weight p₂ := by
          rw [heq, walkLength_append]
        have hp₁_ge : vertexDist I.graph I.weight ⟨k, hk⟩ w ≤ walkLength I.weight p₁ :=
          vertexDist_le I.weight_nonneg p₁
        have hp₂_zero : walkLength I.weight p₂ = 0 := by
          have hp₂_nn := walkLength_nonneg I.weight I.weight_nonneg p₂
          linarith
        have hw_eq : w = nextV := by
          cases p₂ with
          | nil => rfl
          | @cons a b c hab q2 =>
            rw [walkLength_cons] at hp₂_zero
            have hq2 := walkLength_nonneg I.weight I.weight_nonneg q2
            linarith [hpos hab]
        subst hw_eq
        have hr : (observedToGraph I S nextV).Reachable ⟨k, hk⟩ nextV :=
          ⟨liftObservedWalk I S p₁ hS1⟩
        have hcand_w : nextV ∈ observableCandidates I S ⟨k, hk⟩ := by
          unfold observableCandidates
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact ⟨hnext_notS, hr⟩
        have hdist_le : vertexDist (observedToGraph I S nextV) I.weight ⟨k, hk⟩ nextV ≤
            vertexDist I.graph I.weight ⟨k, hk⟩ nextV := by
          calc vertexDist (observedToGraph I S nextV) I.weight ⟨k, hk⟩ nextV
              ≤ walkLength I.weight (liftObservedWalk I S p₁ hS1) :=
                vertexDist_le (observedToGraph_weight_nonneg I S nextV) _
            _ = walkLength I.weight p₁ := walkLength_liftObservedWalk I S p₁ hS1
            _ = walkLength I.weight p := by linarith
            _ = vertexDist I.graph I.weight ⟨k, hk⟩ nextV := hp
        have hdist_ge : vertexDist I.graph I.weight ⟨k, hk⟩ nextV ≤
            vertexDist (observedToGraph I S nextV) I.weight ⟨k, hk⟩ nextV := by
          obtain ⟨q, -, hq⟩ := exists_isPath_walkLength_eq_vertexDist
            (observedToGraph_weight_nonneg I S nextV) hr
          rw [← hq, ← walkLength_mapLe (observedToGraph_le I S nextV) I.weight q]
          exact vertexDist_le I.weight_nonneg _
        exact ⟨hcand_w, le_antisymm hdist_le hdist_ge⟩
      -- Show `nextV` is the HEAD of `observableCandidates I S ⟨k, hk⟩`!
      have hhead : ∃ rest, observableCandidates I S ⟨k, hk⟩ = nextV :: rest := by
        have hpw : (observableCandidates I S ⟨k, hk⟩).Pairwise (· < ·) := by
          unfold observableCandidates
          exact (List.pairwise_lt_finRange n).filter _
        cases hC : observableCandidates I S ⟨k, hk⟩ with
        | nil => exact absurd hC (List.ne_nil_of_mem hnext_cand.1)
        | cons a rest =>
          have ha_notS : a ∉ S := by
            have ha_mem : a ∈ observableCandidates I S ⟨k, hk⟩ := by simp [hC]
            unfold observableCandidates at ha_mem
            exact (List.mem_filter.mp ha_mem).2 |> of_decide_eq_true |>.1
          have ha_gt : k < a.1 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha_notS
            exact ha_notS
          have hmem_a : nextV ∈ a :: rest := hC ▸ hnext_cand.1
          rcases List.mem_cons.mp hmem_a with heq | hmem_r
          · exact ⟨rest, by rw [heq]⟩
          · have hlt : a < nextV := (List.pairwise_cons.mp (hC ▸ hpw)).1 nextV hmem_r
            exact absurd hlt (by simp [Fin.lt_def, nextV]; omega)
      obtain ⟨rest, hrest⟩ := hhead
      have htarget : nnNextTarget I S ⟨k, hk⟩ = nextV := by
        unfold nnNextTarget
        rw [hrest]
        apply argminFirstReal_cons_of_le
        intro x hx
        have hx_cand : x ∈ observableCandidates I S ⟨k, hk⟩ := by
          rw [hrest]; exact List.mem_cons_of_mem nextV hx
        have hx_prop : x ∉ S ∧ (observedToGraph I S x).Reachable ⟨k, hk⟩ x := by
          unfold observableCandidates at hx_cand
          simpa [List.mem_filter] using hx_cand
        have hx_gt : k < x.1 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx_prop
          exact hx_prop.1
        have hge : vertexDist I.graph I.weight ⟨k, hk⟩ x ≤
            vertexDist (observedToGraph I S x) I.weight ⟨k, hk⟩ x := by
          obtain ⟨q, -, hq⟩ := exists_isPath_walkLength_eq_vertexDist
            (observedToGraph_weight_nonneg I S x) hx_prop.2
          rw [← hq, ← walkLength_mapLe (observedToGraph_le I S x) I.weight q]
          exact vertexDist_le I.weight_nonneg _
        rw [hnext_cand.2]
        exact (hnn ⟨k, hk⟩ x (by dsimp; omega) hx_gt).trans hge
      have hSnext : insert nextV S = Finset.univ.filter fun x : Fin n ↦ x.1 ≤ k + 1 := by
        ext x
        simp only [S, nextV, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]
        omega
      dsimp only [nnLoop]
      have hdrop : (List.finRange n).drop (k + 1) = nextV :: (List.finRange n).drop (k + 2) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; omega)]
        simp [nextV]
      rw [hdrop]
      have hcongr_ord : ∀ {v₁ v₂ : Fin n} (hv : v₁ = v₂)
          {T₁ T₂ : Finset (Fin n)} (hT : T₁ = T₂)
          (hv1 : v₁ ∈ T₁) (hv2 : v₂ ∈ T₂)
          (hc1 : T₁.card + rem = n) (hc2 : T₂.card + rem = n),
          (nnLoop I rem T₁ v₁ hv1 hc1).2 = (nnLoop I rem T₂ v₂ hv2 hc2).2 := by
        intro v₁ v₂ hv T₁ T₂ hT _ _ _ _; subst hv; subst hT; rfl
      refine congrArg₂ List.cons htarget ?_
      rw [hcongr_ord htarget (by rw [htarget, hSnext]) _ _ _ _]
      exact ih (k + 1) (by omega) (by omega)
  have h0_lt : 0 < n := by have := I.start.isLt; omega
  have hs0 : I.start = ⟨0, h0_lt⟩ := Fin.ext hstart
  have hS0 : ({I.start} : Finset (Fin n)) = Finset.univ.filter fun x : Fin n ↦ x.1 ≤ 0 := by
    ext x
    simp [Fin.ext_iff, hstart]
  have hord_eq : nnOrder I = List.finRange n := by
    unfold nnOrder
    have hcongr : ∀ {s₁ s₂ : Fin n} (hs : s₁ = s₂)
        {T₁ T₂ : Finset (Fin n)} (hT : T₁ = T₂)
        (hs1 : s₁ ∈ T₁) (hs2 : s₂ ∈ T₂)
        (hc1 : T₁.card + (n - 1) = n) (hc2 : T₂.card + (n - 1) = n),
        (nnLoop I (n - 1) T₁ s₁ hs1 hc1).2 = (nnLoop I (n - 1) T₂ s₂ hs2 hc2).2 := by
      intro s₁ s₂ hs T₁ T₂ hT _ _ _ _; subst hs; subst hT; rfl
    have htail := hloop (n - 1) 0 h0_lt (by omega)
    dsimp only at htail
    rw [hcongr hs0 hS0 (Finset.mem_singleton_self _) (by simp) _
      (by rw [← hS0, Finset.card_singleton]; omega), htail, hs0]
    have h0' : 0 < (List.finRange n).length := by rw [List.length_finRange]; exact h0_lt
    conv_rhs => rw [← List.drop_zero (l := List.finRange n), List.drop_eq_getElem_cons h0']
    simp
  have hwalk := (nnWalk_isNearestNeighborWalk I).2
  -- Directly compute `walkLength I.weight (nnWalk I)` from `nnLoop_spec` and `hord_eq`.
  have hcard0 : ({I.start} : Finset (Fin n)).card + (n - 1) = n := by
    rw [Finset.card_singleton]; omega
  have hlen := (nnLoop_spec I (n - 1) {I.start} I.start
    (Finset.mem_singleton_self I.start) hcard0).2.2.2.2.1
  change walkLength I.weight (nnWalk I) = _
  rw [nnWalk, hlen, ← tourCost_cons, ← nnOrder, hord_eq]

end Papers.arxiv_2304_14319
