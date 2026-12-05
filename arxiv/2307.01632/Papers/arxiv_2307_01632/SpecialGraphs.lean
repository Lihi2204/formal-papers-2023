module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "An imitation model based on
   the majority", arXiv:2307.01632, https://arxiv.org/abs/2307.01632. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01632.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Majority-Based Imitation Model: Complete, Cycle, and Path Graphs

This module formalizes the graph-specific consensus and non-consensus results for the
majority-based imitation model on complete graphs, bounded-degree graphs, cycle graphs, and path
graphs.

## Main declarations

- `Papers.arxiv_2307_01632.complete_isConsensus_of_locallyStable`: every locally stable opinion
  configuration on the complete graph `⊤` is a consensus.
- `Papers.arxiv_2307_01632.fourConsecutiveAlternating_deg_le_two_invariant`: four consecutive
  vertices of degree at most `2` holding opinions `(true, true, false, false)` remain frozen
  for all time steps under every selection sequence.
- `Papers.arxiv_2307_01632.not_isConsensus_of_fourConsecutiveAlternating_deg_le_two`: any graph
  admitting four consecutive vertices of degree at most `2` with opinions
  `(true, true, false, false)` never reaches consensus.
- `Papers.arxiv_2307_01632` locally stable cycle and path characterizations
  (`cycleGraph_isConsensus_iff_not_fourConsecutiveAlternating_of_locallyStable`,
  `pathGraph_isConsensus_iff_not_fourConsecutiveAlternating_of_locallyStable`):
  a locally stable configuration on a cycle or path graph of length `n ≥ 4` is a consensus if and
  only if no four consecutive vertices hold opinions `(true, true, false, false)`.
- `Papers.arxiv_2307_01632.pathGraph6_initial_avoiding_counterexample` and
  `Papers.arxiv_2307_01632.cycleGraph8_initial_avoiding_counterexample`: explicit initial
  configurations avoiding `(true, true, false, false)` at `t = 0` that nonetheless enter a frozen
  alternating configuration and never reach consensus.

## Source correspondence

- `main.tex` (`arXiv:2307.01632`), Section 3:
  Lemma `\ref{lemma:complete}`, Lemma `\ref{nonconsensus}`, and the unlabelled bounded-degree
  non-consensus lemma.

## Formalization Notes

- In `main.tex` (Lemma `\ref{nonconsensus}`), it is stated that on a
  cycle or path with $n \ge 4$, a consensus can be achieved if and only if no four consecutive
  vertices correspond to opinions $1, 1, -1, -1$ at the initial time. While the forward implication
  holds (`cycleGraph_not_isConsensus_of_fourConsecutiveAlternating`,
  `pathGraph_not_isConsensus_of_fourConsecutiveAlternating`) and the biconditional holds for
  locally stable configurations
  (`cycleGraph_isConsensus_iff_not_fourConsecutiveAlternating_of_locallyStable`,
  `pathGraph_isConsensus_iff_not_fourConsecutiveAlternating_of_locallyStable`), the converse fails
  at $t = 0$ for $n \ge 6$ (`pathGraph6_initial_avoiding_counterexample`,
  `cycleGraph8_initial_avoiding_counterexample`).
-/

public section

namespace Papers.arxiv_2307_01632

open SimpleGraph Finset

section CompleteGraph

/-- Any locally stable opinion configuration on the complete graph `⊤` is a consensus
(Lemma `\ref{lemma:complete}` of `arXiv:2307.01632`). -/
theorem complete_isConsensus_of_locallyStable {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → Bool)
    (hstab : ∀ i : V, neighborOpinionCount (⊤ : SimpleGraph V) x i (!(x i)) ≤
      neighborOpinionCount (⊤ : SimpleGraph V) x i (x i)) :
    IsConsensus x := by
  by_contra hnot
  rw [isConsensus_def] at hnot
  push Not at hnot
  obtain ⟨i, j, hxij⟩ := hnot
  suffices h : ∀ u v : V, x u = true → x v = false → False by
    cases hxi : x i <;> cases hxj : x j
    · exact hxij (hxi.trans hxj.symm)
    · exact h j i hxj hxi
    · exact h i j hxi hxj
    · exact hxij (hxi.trans hxj.symm)
  intro u v hu hv
  have hnb : ∀ w : V, (⊤ : SimpleGraph V).neighborFinset w = Finset.univ.erase w := by
    intro w
    ext z
    simp [ne_comm]
  let strue : Finset V := {w ∈ (Finset.univ : Finset V) | x w = true}
  let sfalse : Finset V := {w ∈ (Finset.univ : Finset V) | x w = false}
  have hu_mem : u ∈ strue := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_mem : v ∈ sfalse := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hcnt_u_true : neighborOpinionCount (⊤ : SimpleGraph V) x u true = #strue - 1 := by
    rw [neighborOpinionCount_def, hnb u, ← Finset.card_erase_of_mem hu_mem]
    congr 1
    ext z
    simp [strue, and_comm]
  have hcnt_u_false : neighborOpinionCount (⊤ : SimpleGraph V) x u false = #sfalse := by
    rw [neighborOpinionCount_def, hnb u]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, sfalse]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl
    rw [hu] at h
    cases h
  have hcnt_v_true : neighborOpinionCount (⊤ : SimpleGraph V) x v true = #strue := by
    rw [neighborOpinionCount_def, hnb v]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, strue]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl
    rw [hv] at h
    cases h
  have hcnt_v_false : neighborOpinionCount (⊤ : SimpleGraph V) x v false = #sfalse - 1 := by
    rw [neighborOpinionCount_def, hnb v, ← Finset.card_erase_of_mem hv_mem]
    congr 1
    ext z
    simp [sfalse, and_comm]
  have hstabu := hstab u
  have hstabv := hstab v
  rw [hu] at hstabu
  rw [hv] at hstabv
  simp only [Bool.not_true, Bool.not_false] at hstabu hstabv
  rw [hcnt_u_false, hcnt_u_true] at hstabu
  rw [hcnt_v_true, hcnt_v_false] at hstabv
  have hpos_t : 1 ≤ #strue := Finset.card_pos.mpr ⟨u, hu_mem⟩
  have hpos_f : 1 ≤ #sfalse := Finset.card_pos.mpr ⟨v, hv_mem⟩
  omega

end CompleteGraph

section BoundedDegree

private lemma majorityUpdate_eq_of_adj_same_of_degree_le_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) {v w : V} (hvw : G.Adj v w) (hxv : x v = x w)
    (hdeg : G.degree v ≤ 2) (k j : V) :
    majorityUpdate G x k j v = x v := by
  by_cases hvk : v = k
  · subst hvk
    rw [majorityUpdate_apply_self]
    split_ifs with hcond
    · exfalso
      rcases hcond with ⟨_, hlt⟩
      have hne : x j ≠ x v := fun hEq => by
        rw [hEq] at hlt
        exact Nat.lt_irrefl _ hlt
      have hj_not : x j = !(x v) := by
        cases h1 : x v <;> cases h2 : x j <;> simp_all
      rw [hj_not] at hlt
      have hmem : w ∈ {u ∈ G.neighborFinset v | x u = x v} :=
        Finset.mem_filter.mpr ⟨(mem_neighborFinset G v w).mpr hvw, hxv.symm⟩
      have hpos : 1 ≤ neighborOpinionCount G x v (x v) := by
        rw [neighborOpinionCount_def]
        exact Finset.card_pos.mpr ⟨w, hmem⟩
      have hsum := neighborOpinionCount_add_not G x v (x v)
      omega
    · rfl
  · exact majorityUpdate_apply_of_ne G x hvk

/-- Four consecutive vertices of degree at most `2` initially holding `(true, true, false, false)`
retain their opinions at every time step under any selection sequence (unlabelled bounded-degree
lemma of `arXiv:2307.01632`). -/
theorem fourConsecutiveAlternating_deg_le_two_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool) (sel : ℕ → V × V)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hdega : G.degree a ≤ 2) (hdegb : G.degree b ≤ 2)
    (hdegc : G.degree c ≤ 2) (hdegd : G.degree d ≤ 2)
    (hxa : x₀ a = true) (hxb : x₀ b = true) (hxc : x₀ c = false) (hxd : x₀ d = false)
    (t : ℕ) :
    imitationTrajectory G x₀ sel t a = true ∧
    imitationTrajectory G x₀ sel t b = true ∧
    imitationTrajectory G x₀ sel t c = false ∧
    imitationTrajectory G x₀ sel t d = false := by
  induction t with
  | zero =>
      simp [imitationTrajectory_zero, hxa, hxb, hxc, hxd]
  | succ t ih =>
      rcases ih with ⟨ha, hb, hc, hd⟩
      simp only [imitationTrajectory_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [majorityUpdate_eq_of_adj_same_of_degree_le_two G _ hab (ha.trans hb.symm) hdega, ha]
      · rw [majorityUpdate_eq_of_adj_same_of_degree_le_two G _ hab.symm (hb.trans ha.symm) hdegb,
          hb]
      · rw [majorityUpdate_eq_of_adj_same_of_degree_le_two G _ hcd (hc.trans hd.symm) hdegc, hc]
      · rw [majorityUpdate_eq_of_adj_same_of_degree_le_two G _ hcd.symm (hd.trans hc.symm) hdegd,
          hd]

/-- Any graph admitting four consecutive vertices of degree at most `2` with initial opinions
`(true, true, false, false)` preserves the alternating pattern forever and never reaches
consensus. -/
theorem not_isConsensus_of_fourConsecutiveAlternating_deg_le_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool)
    (sel : ℕ → V × V)
    {a b c d : V} (hnodup : [a, b, c, d].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hdega : G.degree a ≤ 2) (hdegb : G.degree b ≤ 2)
    (hdegc : G.degree c ≤ 2) (hdegd : G.degree d ≤ 2)
    (hxa : x₀ a = true) (hxb : x₀ b = true) (hxc : x₀ c = false) (hxd : x₀ d = false)
    (t : ℕ) :
    HasFourConsecutiveAlternating G (imitationTrajectory G x₀ sel t) ∧
    ¬IsConsensus (imitationTrajectory G x₀ sel t) := by
  obtain ⟨ha, hb, hc, hd⟩ := fourConsecutiveAlternating_deg_le_two_invariant G x₀ sel
    hab hcd hdega hdegb hdegc hdegd hxa hxb hxc hxd t
  refine ⟨(hasFourConsecutiveAlternating_def _ _).mpr
    ⟨a, b, c, d, hnodup, hab, hbc, hcd, ha, hb, hc, hd⟩, ?_⟩
  intro hcons
  have heq := (isConsensus_def _).mp hcons a c
  rw [ha, hc] at heq
  cases heq

end BoundedDegree

section CycleAndPath

/-- Every vertex in `cycleGraph n` has degree at most `2`. -/
theorem cycleGraph_degree_le_two (n : ℕ) (v : Fin n) :
    (cycleGraph n).degree v ≤ 2 := by
  match n with
  | 0 => exact v.elim0
  | 1 => simp [cycleGraph_one_eq_bot]
  | m + 2 =>
      rw [cycleGraph_degree_two_le]
      exact (Finset.card_insert_le _ _).trans (by simp)

/-- Every vertex in `pathGraph n` has degree at most `2`. -/
theorem pathGraph_degree_le_two (n : ℕ) (v : Fin n) :
    (pathGraph n).degree v ≤ 2 :=
  (SimpleGraph.degree_le_of_le pathGraph_le_cycleGraph).trans (cycleGraph_degree_le_two n v)

/-- On a cycle graph, any initial configuration containing four consecutive alternating
opinions `(true, true, false, false)` never reaches consensus. -/
theorem cycleGraph_not_isConsensus_of_fourConsecutiveAlternating (n : ℕ) {x₀ : Fin n → Bool}
    (halt : HasFourConsecutiveAlternating (cycleGraph n) x₀)
    (sel : ℕ → Fin n × Fin n) (t : ℕ) :
    ¬IsConsensus (imitationTrajectory (cycleGraph n) x₀ sel t) := by
  obtain ⟨a, b, c, d, hnodup, hab, hbc, hcd, hxa, hxb, hxc, hxd⟩ :=
    (hasFourConsecutiveAlternating_def _ _).mp halt
  exact (not_isConsensus_of_fourConsecutiveAlternating_deg_le_two (cycleGraph n) x₀ sel hnodup
    hab hbc hcd (cycleGraph_degree_le_two n a) (cycleGraph_degree_le_two n b)
    (cycleGraph_degree_le_two n c) (cycleGraph_degree_le_two n d) hxa hxb hxc hxd t).2

/-- On a path graph, any initial configuration containing four consecutive alternating
opinions `(true, true, false, false)` never reaches consensus. -/
theorem pathGraph_not_isConsensus_of_fourConsecutiveAlternating (n : ℕ) {x₀ : Fin n → Bool}
    (halt : HasFourConsecutiveAlternating (pathGraph n) x₀)
    (sel : ℕ → Fin n × Fin n) (t : ℕ) :
    ¬IsConsensus (imitationTrajectory (pathGraph n) x₀ sel t) := by
  obtain ⟨a, b, c, d, hnodup, hab, hbc, hcd, hxa, hxb, hxc, hxd⟩ :=
    (hasFourConsecutiveAlternating_def _ _).mp halt
  exact (not_isConsensus_of_fourConsecutiveAlternating_deg_le_two (pathGraph n) x₀ sel hnodup
    hab hbc hcd (pathGraph_degree_le_two n a) (pathGraph_degree_le_two n b)
    (pathGraph_degree_le_two n c) (pathGraph_degree_le_two n d) hxa hxb hxc hxd t).2

private lemma one_neighbor_eq_of_locallyStable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    (hstab : ∀ i : V, neighborOpinionCount G x i (!(x i)) ≤ neighborOpinionCount G x i (x i))
    {v u : V} (hnb : G.neighborFinset v = {u}) :
    x u = x v := by
  have hdeg : G.degree v = 1 := by
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hsum := neighborOpinionCount_add_not G x v (x v)
  have hle := hstab v
  have hzero : neighborOpinionCount G x v (!(x v)) = 0 := by omega
  by_contra hne
  have hunot : x u = !(x v) := by
    cases h1 : x u <;> cases h2 : x v <;> simp_all
  have hmem : u ∈ {z ∈ G.neighborFinset v | x z = !(x v)} := by
    rw [hnb]
    exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self u, hunot⟩
  have hpos : 1 ≤ neighborOpinionCount G x v (!(x v)) := by
    rw [neighborOpinionCount_def]
    exact Finset.card_pos.mpr ⟨u, hmem⟩
  omega

private lemma two_neighbor_eq_of_locallyStable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    (hstab : ∀ i : V, neighborOpinionCount G x i (!(x i)) ≤ neighborOpinionCount G x i (x i))
    {v u w : V} (huw : u ≠ w) (hnb : G.neighborFinset v = {u, w})
    (hu : x u = !(x v)) :
    x w = x v := by
  have hdeg : G.degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair huw]
  have humem : u ∈ {z ∈ G.neighborFinset v | x z = !(x v)} := by
    rw [hnb]
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {w}, hu⟩
  have hpos_not : 1 ≤ neighborOpinionCount G x v (!(x v)) := by
    rw [neighborOpinionCount_def]
    exact Finset.card_pos.mpr ⟨u, humem⟩
  have hsum := neighborOpinionCount_add_not G x v (x v)
  have hle := hstab v
  have hpos_same : 1 ≤ neighborOpinionCount G x v (x v) := by omega
  rw [neighborOpinionCount_def] at hpos_same
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos_same
  rw [Finset.mem_filter, hnb, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl | rfl, hzx⟩
  · rw [hu] at hzx
    cases h1 : x v <;> simp_all
  · exact hzx

private lemma cycleGraph_exists_true_false_step {m : ℕ} {x : Fin (m + 4) → Bool}
    (hnot : ¬∀ i j : Fin (m + 4), x i = x j) :
    ∃ i : Fin (m + 4), x i = true ∧ x (i + 1) = false := by
  push Not at hnot
  obtain ⟨u, v, huv⟩ := hnot
  have hex : ∃ u₀ v₀ : Fin (m + 4), x u₀ = true ∧ x v₀ = false := by
    cases hxu : x u <;> cases hxv : x v
    · exact False.elim (huv (hxu.trans hxv.symm))
    · exact ⟨v, u, hxv, hxu⟩
    · exact ⟨u, v, hxu, hxv⟩
    · exact False.elim (huv (hxu.trans hxv.symm))
  obtain ⟨u₀, v₀, hu₀, hv₀⟩ := hex
  by_contra hstep
  push Not at hstep
  have hwalk : ∀ r : ℕ, x (Nat.iterate (· + 1) r u₀) = true := by
    intro r
    induction r with
    | zero => exact hu₀
    | succ r ih =>
        rw [Function.iterate_succ_apply']
        have hne := hstep (Nat.iterate (· + 1) r u₀) ih
        cases hval : x (Nat.iterate (· + 1) r u₀ + 1)
        · exact False.elim (hne hval)
        · rfl
  have hwalk_val : ∀ r : ℕ, (Nat.iterate (· + 1) r u₀).val = (u₀.val + r) % (m + 4) := by
    intro r
    induction r with
    | zero =>
        simp [Nat.mod_eq_of_lt u₀.isLt]
    | succ r ih =>
        have h1 : (1 : Fin (m + 4)).val = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt (by omega)
        rw [Function.iterate_succ_apply', Fin.val_add, ih, h1, Nat.mod_add_mod, ← Nat.add_assoc]
  let r : ℕ := (m + 4 - u₀.val) + v₀.val
  have hreach : Nat.iterate (· + 1) r u₀ = v₀ := by
    ext
    rw [hwalk_val r]
    have hsum : u₀.val + r = (m + 4) + v₀.val := by
      dsimp only [r]
      omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt v₀.isLt]
  have hv_true := hwalk r
  rw [hreach, hv₀] at hv_true
  cases hv_true

private lemma cycleGraph_four_nodup {m : ℕ} (i : Fin (m + 4)) :
    [i - 1, i, i + 1, i + 2].Nodup := by
  have h1 : (1 : Fin (m + 4)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : Fin (m + 4)).val = 2 := by
    change 2 % (m + 4) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (3 : Fin (m + 4)).val = 3 := by
    change 3 % (m + 4) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hne1 : (1 : Fin (m + 4)) ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    rw [h1, Fin.val_zero] at hv
    omega
  have hne2 : (2 : Fin (m + 4)) ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    rw [h2, Fin.val_zero] at hv
    omega
  have hne3 : (3 : Fin (m + 4)) ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    rw [h3, Fin.val_zero] at hv
    omega
  have h2eq : (2 : Fin (m + 4)) = 1 + 1 := rfl
  have h3eq : (3 : Fin (m + 4)) = 2 + 1 := rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩
  · intro h
    apply hne1
    rw [sub_eq_iff_eq_add] at h
    have h' : i + 1 = i + 0 := by simpa using h.symm
    exact add_left_cancel h'
  · intro h
    apply hne2
    rw [sub_eq_iff_eq_add] at h
    have h' : i + 2 = i + 0 := by simpa [h2eq, add_assoc] using h.symm
    exact add_left_cancel h'
  · intro h
    apply hne3
    rw [sub_eq_iff_eq_add] at h
    have h' : i + 3 = i + 0 := by simpa [h3eq, add_assoc] using h.symm
    exact add_left_cancel h'
  · intro h
    apply hne1
    have h' : i + 1 = i + 0 := by simpa using h.symm
    exact add_left_cancel h'
  · intro h
    apply hne2
    have h' : i + 2 = i + 0 := by simpa using h.symm
    exact add_left_cancel h'
  · intro h
    apply hne1
    have h' : (i + 1) + 1 = (i + 1) + 0 := by simpa [h2eq, add_assoc] using h.symm
    exact add_left_cancel h'

/-- For a locally stable opinion configuration on `cycleGraph n` (`4 ≤ n`), consensus holds if and
only if no four consecutive vertices hold opinions `(true, true, false, false)`. -/
theorem cycleGraph_isConsensus_iff_not_fourConsecutiveAlternating_of_locallyStable
    {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Bool}
    (hstab : ∀ i : Fin n, neighborOpinionCount (cycleGraph n) x i (!(x i)) ≤
      neighborOpinionCount (cycleGraph n) x i (x i)) :
    IsConsensus x ↔ ¬HasFourConsecutiveAlternating (cycleGraph n) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨fun hcons halt => ?_, fun hnoalt => ?_⟩
  · obtain ⟨a, _, c, _, _, _, _, _, hxa, _, hxc, _⟩ :=
      (hasFourConsecutiveAlternating_def _ _).mp halt
    have heq := (isConsensus_def _).mp hcons a c
    rw [hxa, hxc] at heq
    cases heq
  · by_contra hnot
    apply hnoalt
    rw [isConsensus_def] at hnot
    obtain ⟨i, hxi, hxi1⟩ := cycleGraph_exists_true_false_step hnot
    have hnodup := cycleGraph_four_nodup i
    have hne_i : i + 1 ≠ i - 1 := fun h =>
      (List.nodup_cons.mp hnodup).1
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inl h.symm))
    have hnb_i : (cycleGraph (m + 4)).neighborFinset i = {i + 1, i - 1} := by
      rw [cycleGraph_neighborFinset, Finset.pair_comm]
    have hxim1 : x (i - 1) = true := by
      have h := two_neighbor_eq_of_locallyStable (cycleGraph (m + 4)) x hstab hne_i hnb_i
        (by simp [hxi, hxi1])
      simpa [hxi] using h
    have hne_i1 : i ≠ i + 2 := fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h)
    have h2eq : (2 : Fin (m + 4)) = 1 + 1 := rfl
    have h2step : i + 2 = (i + 1) + 1 := by
      rw [h2eq, add_assoc]
    have hnb_i1 : (cycleGraph (m + 4)).neighborFinset (i + 1) = {i, i + 2} := by
      rw [cycleGraph_neighborFinset, add_sub_cancel_right, ← h2step, Finset.pair_comm]
    have hxi2 : x (i + 2) = false := by
      have h := two_neighbor_eq_of_locallyStable (cycleGraph (m + 4)) x hstab hne_i1 hnb_i1
        (by simp [hxi, hxi1])
      simpa [hxi1] using h
    rw [hasFourConsecutiveAlternating_def]
    refine ⟨i - 1, i, i + 1, i + 2, hnodup, ?_, ?_, ?_, hxim1, hxi, hxi1, hxi2⟩
    · rw [cycleGraph_adj]
      right
      exact sub_sub_self i 1
    · rw [cycleGraph_adj]
      right
      exact add_sub_cancel_left i 1
    · rw [cycleGraph_adj]
      right
      rw [h2step]
      exact add_sub_cancel_left (i + 1) 1

private lemma pathGraph_neighborFinset_zero {m : ℕ} :
    (pathGraph (m + 4)).neighborFinset 0 = {1} := by
  ext v
  have h1 : (1 : Fin (m + 4)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [mem_neighborFinset, pathGraph_adj, Fin.val_zero, zero_add,
    Finset.mem_singleton, Fin.ext_iff, h1]
  omega

private lemma pathGraph_neighborFinset_last {m : ℕ} :
    (pathGraph (m + 4)).neighborFinset ⟨m + 3, by omega⟩ = {⟨m + 2, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma pathGraph_neighborFinset_interior {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < m + 4) :
    (pathGraph (m + 4)).neighborFinset ⟨k, by omega⟩ =
      {⟨k - 1, by omega⟩, ⟨k + 1, hk2⟩} := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

private lemma pathGraph_exists_adj_ne {m : ℕ} {x : Fin (m + 4) → Bool}
    (hnot : ¬∀ i j : Fin (m + 4), x i = x j) :
    ∃ k : ℕ, ∃ hk : k + 1 < m + 4, x ⟨k, by omega⟩ ≠ x ⟨k + 1, hk⟩ := by
  by_contra hall
  push Not at hall
  have hconst : ∀ k : ℕ, ∀ hk : k < m + 4, x ⟨k, hk⟩ = x 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        rw [← hall k hk, ih (by omega)]
  apply hnot
  intro u v
  rw [hconst u.val u.isLt, hconst v.val v.isLt]

/-- For a locally stable opinion configuration on `pathGraph n` (`4 ≤ n`), consensus holds if and
only if no four consecutive vertices hold opinions `(true, true, false, false)`. -/
theorem pathGraph_isConsensus_iff_not_fourConsecutiveAlternating_of_locallyStable
    {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Bool}
    (hstab : ∀ i : Fin n, neighborOpinionCount (pathGraph n) x i (!(x i)) ≤
      neighborOpinionCount (pathGraph n) x i (x i)) :
    IsConsensus x ↔ ¬HasFourConsecutiveAlternating (pathGraph n) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨fun hcons halt => ?_, fun hnoalt => ?_⟩
  · obtain ⟨a, _, c, _, _, _, _, _, hxa, _, hxc, _⟩ :=
      (hasFourConsecutiveAlternating_def _ _).mp halt
    have heq := (isConsensus_def _).mp hcons a c
    rw [hxa, hxc] at heq
    cases heq
  · by_contra hnot
    apply hnoalt
    rw [isConsensus_def] at hnot
    obtain ⟨k, hk, hxk⟩ := pathGraph_exists_adj_ne hnot
    have hx01 : x 1 = x 0 :=
      one_neighbor_eq_of_locallyStable (pathGraph (m + 4)) x hstab pathGraph_neighborFinset_zero
    have hxlast : x ⟨m + 2, by omega⟩ = x ⟨m + 3, by omega⟩ :=
      one_neighbor_eq_of_locallyStable (pathGraph (m + 4)) x hstab pathGraph_neighborFinset_last
    have hk_ge : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      have h1 : (1 : Fin (m + 4)) = ⟨1, hk⟩ := by
        ext
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      apply hxk
      rw [← h1]
      exact hx01.symm
    have hk_lt : k + 2 < m + 4 := by
      by_contra hge
      have hkm : k = m + 2 := by omega
      subst hkm
      exact hxk hxlast
    let u₀ : Fin (m + 4) := ⟨k - 1, by omega⟩
    let u₁ : Fin (m + 4) := ⟨k, by omega⟩
    let u₂ : Fin (m + 4) := ⟨k + 1, hk⟩
    let u₃ : Fin (m + 4) := ⟨k + 2, hk_lt⟩
    have hx2_not : x u₂ = !(x u₁) := by
      cases h1 : x u₁ <;> cases h2 : x u₂ <;> simp_all [u₁, u₂]
    have hx1_not : x u₁ = !(x u₂) := by
      cases h1 : x u₁ <;> cases h2 : x u₂ <;> simp_all [u₁, u₂]
    have hne20 : u₂ ≠ u₀ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [u₂, u₀] at hv
      omega
    have hne13 : u₁ ≠ u₃ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [u₁, u₃] at hv
      omega
    have hxu₀ : x u₀ = x u₁ :=
      two_neighbor_eq_of_locallyStable (pathGraph (m + 4)) x hstab hne20
        (by rw [pathGraph_neighborFinset_interior hk_ge hk, Finset.pair_comm])
        hx2_not
    have hxu₃ : x u₃ = x u₂ :=
      two_neighbor_eq_of_locallyStable (pathGraph (m + 4)) x hstab hne13
        (by
          have heq : (⟨k + 1 - 1, by omega⟩ : Fin (m + 4)) = u₁ := by
            ext; simp [u₁]
          rw [pathGraph_neighborFinset_interior (by omega) hk_lt, heq])
        hx1_not
    have hadj01 : (pathGraph (m + 4)).Adj u₀ u₁ := by
      rw [pathGraph_adj]; left; simp only [u₀, u₁]; omega
    have hadj12 : (pathGraph (m + 4)).Adj u₁ u₂ := by
      rw [pathGraph_adj]; left; simp [u₁, u₂]
    have hadj23 : (pathGraph (m + 4)).Adj u₂ u₃ := by
      rw [pathGraph_adj]; left; simp [u₂, u₃]
    have hne_val : ∀ a b : Fin (m + 4), a.val ≠ b.val → a ≠ b :=
      fun _ _ h hEq => h (congrArg Fin.val hEq)
    have hnodup_u : [u₀, u₁, u₂, u₃].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨hne_val _ _ (by dsimp only [u₀, u₁]; omega), hne20.symm,
        hne_val _ _ (by dsimp only [u₀, u₃]; omega)⟩,
        ⟨hne_val _ _ (by dsimp only [u₁, u₂]; omega), hne13⟩,
        hne_val _ _ (by dsimp only [u₂, u₃]; omega), not_false⟩
    rw [hasFourConsecutiveAlternating_def]
    cases hx1 : x u₁
    · have hx2 : x u₂ = true := by simp [hx2_not, hx1]
      exact ⟨u₃, u₂, u₁, u₀, List.nodup_reverse.mpr hnodup_u, hadj23.symm, hadj12.symm,
        hadj01.symm, hxu₃.trans hx2, hx2, hx1, hxu₀.trans hx1⟩
    · have hx2 : x u₂ = false := by simp [hx2_not, hx1]
      exact ⟨u₀, u₁, u₂, u₃, hnodup_u, hadj01, hadj12, hadj23,
        hxu₀.trans hx1, hx1, hx2, hxu₃.trans hx2⟩

private lemma hasFourConsecutiveAlternating_majorityUpdate {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 2) {x : V → Bool}
    (halt : HasFourConsecutiveAlternating G x) (k j : V) :
    HasFourConsecutiveAlternating G (majorityUpdate G x k j) := by
  obtain ⟨a, b, c, d, hnodup, hab, hbc, hcd, hxa, hxb, hxc, hxd⟩ :=
    (hasFourConsecutiveAlternating_def _ _).mp halt
  have h1 := (not_isConsensus_of_fourConsecutiveAlternating_deg_le_two G x (fun _ => (k, j))
    hnodup hab hbc hcd (hdeg a) (hdeg b) (hdeg c) (hdeg d) hxa hxb hxc hxd 1).1
  simpa [imitationTrajectory_succ, imitationTrajectory_zero] using h1

/-- Explicit initial configuration `![true, true, false, true, false, false]` on `pathGraph 6`
containing no four consecutive alternating vertices `(true, true, false, false)` at `t = 0`, yet
never reaching consensus under any selection sequence (counterexample to the converse of Lemma
`\ref{nonconsensus}` of `arXiv:2307.01632` when local stability is omitted). -/
theorem pathGraph6_initial_avoiding_counterexample :
    let x₀ : Fin 6 → Bool := ![true, true, false, true, false, false]
    ¬HasFourConsecutiveAlternating (pathGraph 6) x₀ ∧
      ∀ (sel : ℕ → Fin 6 × Fin 6) (t : ℕ),
        ¬IsConsensus (imitationTrajectory (pathGraph 6) x₀ sel t) := by
  intro x₀
  refine ⟨by rw [hasFourConsecutiveAlternating_def]; decide, fun sel => ?_⟩
  have hstep : ∀ k j : Fin 6,
      majorityUpdate (pathGraph 6) x₀ k j = x₀ ∨
        HasFourConsecutiveAlternating (pathGraph 6) (majorityUpdate (pathGraph 6) x₀ k j) := by
    intro k j
    simp only [majorityUpdate_def, neighborOpinionCount_def]
    fin_cases k <;> fin_cases j <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr ((hasFourConsecutiveAlternating_def _ _).mpr ⟨2, 3, 4, 5, by decide⟩)
      | exact Or.inr ((hasFourConsecutiveAlternating_def _ _).mpr ⟨0, 1, 2, 3, by decide⟩)
  have hinv : ∀ t : ℕ,
      imitationTrajectory (pathGraph 6) x₀ sel t = x₀ ∨
        HasFourConsecutiveAlternating (pathGraph 6)
          (imitationTrajectory (pathGraph 6) x₀ sel t) := by
    intro t
    induction t with
    | zero => exact Or.inl (imitationTrajectory_zero _ _ _)
    | succ t ih =>
        rw [imitationTrajectory_succ]
        rcases ih with hx | halt
        · rw [hx]
          exact hstep _ _
        · exact Or.inr
            (hasFourConsecutiveAlternating_majorityUpdate (pathGraph 6)
              (pathGraph_degree_le_two 6) halt _ _)
  intro t
  rcases hinv t with hx | halt
  · rw [hx, isConsensus_def]
    decide
  · obtain ⟨a, _, c, _, _, _, _, _, hxa, _, hxc, _⟩ :=
      (hasFourConsecutiveAlternating_def _ _).mp halt
    intro hcons
    have heq := (isConsensus_def _).mp hcons a c
    rw [hxa, hxc] at heq
    cases heq

/-- Explicit initial configuration `![true, false, true, true, false, true, false, false]` on
`cycleGraph 8` containing no four consecutive alternating vertices `(true, true, false, false)` at
`t = 0`, yet never reaching consensus under any selection sequence (cycle-graph counterexample to
the converse of Lemma `\ref{nonconsensus}` of `arXiv:2307.01632` when local stability is
omitted). -/
theorem cycleGraph8_initial_avoiding_counterexample :
    let y₀ : Fin 8 → Bool := ![true, false, true, true, false, true, false, false]
    ¬HasFourConsecutiveAlternating (cycleGraph 8) y₀ ∧
      ∀ (sel : ℕ → Fin 8 × Fin 8) (t : ℕ),
        ¬IsConsensus (imitationTrajectory (cycleGraph 8) y₀ sel t) := by
  intro y₀
  let y₁ : Fin 8 → Bool := ![false, false, true, true, false, true, false, false]
  refine ⟨by rw [hasFourConsecutiveAlternating_def]; decide, fun sel => ?_⟩
  have hstep₀ : ∀ k j : Fin 8,
      majorityUpdate (cycleGraph 8) y₀ k j = y₀ ∨
        majorityUpdate (cycleGraph 8) y₀ k j = y₁ ∨
        HasFourConsecutiveAlternating (cycleGraph 8) (majorityUpdate (cycleGraph 8) y₀ k j) := by
    intro k j
    simp only [majorityUpdate_def, neighborOpinionCount_def]
    fin_cases k <;> fin_cases j <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr ((hasFourConsecutiveAlternating_def _ _).mpr ⟨4, 5, 6, 7, by decide⟩))
      | exact Or.inr (Or.inr ((hasFourConsecutiveAlternating_def _ _).mpr ⟨2, 3, 4, 5, by decide⟩))
      | exact Or.inr (Or.inr ((hasFourConsecutiveAlternating_def _ _).mpr ⟨1, 0, 7, 6, by decide⟩))
  have hstep₁ : ∀ k j : Fin 8,
      majorityUpdate (cycleGraph 8) y₁ k j = y₁ ∨
        HasFourConsecutiveAlternating (cycleGraph 8) (majorityUpdate (cycleGraph 8) y₁ k j) := by
    intro k j
    simp only [majorityUpdate_def, neighborOpinionCount_def]
    fin_cases k <;> fin_cases j <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr ((hasFourConsecutiveAlternating_def _ _).mpr ⟨4, 5, 6, 7, by decide⟩)
      | exact Or.inr ((hasFourConsecutiveAlternating_def _ _).mpr ⟨2, 3, 4, 5, by decide⟩)
  have hinv : ∀ t : ℕ,
      imitationTrajectory (cycleGraph 8) y₀ sel t = y₀ ∨
        imitationTrajectory (cycleGraph 8) y₀ sel t = y₁ ∨
        HasFourConsecutiveAlternating (cycleGraph 8)
          (imitationTrajectory (cycleGraph 8) y₀ sel t) := by
    intro t
    induction t with
    | zero => exact Or.inl (imitationTrajectory_zero _ _ _)
    | succ t ih =>
        rw [imitationTrajectory_succ]
        rcases ih with hy₀ | hy₁ | halt
        · rw [hy₀]
          exact hstep₀ _ _
        · rw [hy₁]
          exact Or.inr (hstep₁ _ _)
        · exact Or.inr (Or.inr
            (hasFourConsecutiveAlternating_majorityUpdate (cycleGraph 8)
              (cycleGraph_degree_le_two 8) halt _ _))
  intro t
  rcases hinv t with hy₀ | hy₁ | halt
  · rw [hy₀, isConsensus_def]
    decide
  · rw [hy₁, isConsensus_def]
    decide
  · obtain ⟨a, _, c, _, _, _, _, _, hxa, _, hxc, _⟩ :=
      (hasFourConsecutiveAlternating_def _ _).mp halt
    intro hcons
    have heq := (isConsensus_def _).mp hcons a c
    rw [hxa, hxc] at heq
    cases heq

end CycleAndPath

end Papers.arxiv_2307_01632
