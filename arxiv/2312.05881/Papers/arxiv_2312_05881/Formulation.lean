module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Marius Deaconu, Javad Tayyebi,
   Mihai-Lucian Rîtan, "Maximum capacity path problem with loss factors", arXiv:2312.05881,
   https://arxiv.org/abs/2312.05881. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05881.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed 0–1 Linear Programming Formulation (1) and Remark 1

This module formalizes the mixed zero-one linear programming formulation (1a)–(1d) of the
generalized maximum capacity path (GMCP) problem and Remark 1 from Section 3 of Adrian Marius
Deaconu, Javad Tayyebi, and Mihai-Lucian Rîtan, *"Maximum capacity path problem with loss
factors"* (`arXiv:2312.05881`).

## Main definitions

* `Papers.arxiv_2312_05881.GMCPNetwork.FeasibleFlow`: feasible solutions `(x, y, vs, vt)` to
  the mixed 0–1 linear program (1b)–(1d).

## Main results

* `GMCPNetwork.FeasibleFlow.ofSimplePath`: every simple `s`-`t` path `p` (with `s ≠ t`) induces
  a feasible 0–1 LP solution with `vt = (N.walkFlow p).toReal`.
* `GMCPNetwork.FeasibleFlow.ofReal_vt_le_optFlow`: every feasible 0–1 LP solution satisfies
  `ENNReal.ofReal f.vt ≤ N.optFlow N.sink` (proved via the unique positive-outflow successor
  in-tree and trailing-reliability cut weighting).
* `GMCPNetwork.exists_optimal_feasibleFlow_eq_optFlow`: exact equivalence between the optimal
  objective value `max v_t` of the mixed 0–1 LP (1a)–(1d) and the GMCP maximum path flow.
* `remark1_cap_bound_iff`: Remark 1 (Section 3, line 75) showing that for `p > 0`, the bound
  `max x (p * x) ≤ u * y` is equivalent to `x ≤ min u (u / p) * y`.
-/

public section

open TauCeti BigOperators
open scoped NNReal ENNReal

namespace Papers.arxiv_2312_05881

namespace GMCPNetwork

variable {V : Type*} [Fintype V] (N : GMCPNetwork V)

/-- A feasible solution `(x, y, vs, vt)` to the mixed 0–1 linear programming formulation (1b)–(1d)
of the GMCP problem (Section 3 of `arXiv:2312.05881`). Arc variables `x` and `y` vanish off
`N.graph.Adj` so sums over `V` coincide with sums over outgoing/incoming arcs in `A`. -/
@[ext]
structure FeasibleFlow where
  /-- Flow `x_{ij}` entering arc `(i, j)`. -/
  x : V → V → ℝ
  /-- Binary indicator `y_{ij} ∈ {0, 1}` for arc `(i, j)`. -/
  y : V → V → ℝ
  /-- Net flow `v_s` leaving the source `s`. -/
  vs : ℝ
  /-- Net flow `v_t` arriving at the sink `t`. -/
  vt : ℝ
  /-- Flow vanishes off arcs of `G`. -/
  x_eq_zero_of_not_adj : ∀ {i j : V}, ¬N.graph.Adj i j → x i j = 0
  /-- Binary indicators vanish off arcs of `G`. -/
  y_eq_zero_of_not_adj : ∀ {i j : V}, ¬N.graph.Adj i j → y i j = 0
  /-- Zero-one integrality of `y_{ij}`. -/
  y_binary : ∀ i j : V, y i j = 0 ∨ y i j = 1
  /-- Flow nonnegativity: `0 ≤ x_{ij}`. -/
  x_nonneg : ∀ i j : V, 0 ≤ x i j
  /-- Capacity-indicator coupling (1d): `x_{ij} ≤ u_{ij} y_{ij}`. -/
  x_le_cap_mul_y : ∀ i j : V, x i j ≤ (N.cap i j : ℝ) * y i j
  /-- Single outgoing arc constraint (1c): `∑_j y_{ij} ≤ 1` for `i ≠ t`. -/
  out_y_le_one : ∀ i : V, i ≠ N.sink → ∑ j : V, y i j ≤ 1
  /-- Generalized flow conservation (1b) at the source `s`. -/
  balance_source :
    (∑ j : V, x N.source j) - (∑ j : V, (N.loss j N.source : ℝ) * x j N.source) = vs
  /-- Generalized flow conservation (1b) at the sink `t`. -/
  balance_sink :
    (∑ j : V, x N.sink j) - (∑ j : V, (N.loss j N.sink : ℝ) * x j N.sink) = -vt
  /-- Generalized flow conservation (1b) at every intermediate node `i ∉ {s, t}`. -/
  balance_mid : ∀ i : V, i ≠ N.source → i ≠ N.sink →
    (∑ j : V, x i j) - (∑ j : V, (N.loss j i : ℝ) * x j i) = 0

namespace FeasibleFlow

variable {N}

/-- The zero feasible flow with `vs = vt = 0`. -/
def zero (N : GMCPNetwork V) : FeasibleFlow N where
  x _ _ := 0
  y _ _ := 0
  vs := 0
  vt := 0
  x_eq_zero_of_not_adj _ := rfl
  y_eq_zero_of_not_adj _ := rfl
  y_binary _ _ := Or.inl rfl
  x_nonneg _ _ := le_rfl
  x_le_cap_mul_y _ _ := by simp
  out_y_le_one _ _ := by simp
  balance_source := by simp
  balance_sink := by simp
  balance_mid _ _ _ := by simp

@[simp]
theorem zero_vt (N : GMCPNetwork V) : (FeasibleFlow.zero N).vt = 0 := by
  rfl

/-- Filtered outgoing-arc sum equals full vertex sum since `x` vanishes off `N.graph.Adj`. -/
theorem sum_out_filter_eq (f : FeasibleFlow N) [DecidableRel N.graph.Adj] (i : V) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ N.graph.Adj i j), f.x i j = ∑ j : V, f.x i j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact f.x_eq_zero_of_not_adj hj

/-- Filtered incoming-arc sum equals full vertex sum since `x` vanishes off `N.graph.Adj`. -/
theorem sum_in_filter_eq (f : FeasibleFlow N) [DecidableRel N.graph.Adj] (i : V) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ N.graph.Adj j i), (N.loss j i : ℝ) * f.x j i =
      ∑ j : V, (N.loss j i : ℝ) * f.x j i := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [f.x_eq_zero_of_not_adj hj, mul_zero]

/-- Filtered outgoing-indicator sum equals full vertex sum since `y` vanishes off `N.graph.Adj`. -/
theorem sum_y_filter_eq (f : FeasibleFlow N) [DecidableRel N.graph.Adj] (i : V) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ N.graph.Adj i j), f.y i j = ∑ j : V, f.y i j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact f.y_eq_zero_of_not_adj hj

private lemma y_nonneg (f : FeasibleFlow N) (i j : V) : 0 ≤ f.y i j := by
  rcases f.y_binary i j with h | h <;> linarith

private lemma y_eq_one_of_x_pos (f : FeasibleFlow N) {i j : V} (hx : 0 < f.x i j) :
    f.y i j = 1 := by
  rcases f.y_binary i j with h | h
  · have hle := f.x_le_cap_mul_y i j
    rw [h, mul_zero] at hle
    linarith
  · exact h

private lemma adj_of_x_pos (f : FeasibleFlow N) {i j : V} (hx : 0 < f.x i j) :
    N.graph.Adj i j := by
  by_contra h
  have := f.x_eq_zero_of_not_adj h
  linarith

/-- At every node `i ≠ t`, at most one outgoing arc carries positive flow. -/
private lemma unique_pos_out (f : FeasibleFlow N) {i j₁ j₂ : V} (hi : i ≠ N.sink)
    (h₁ : 0 < f.x i j₁) (h₂ : 0 < f.x i j₂) : j₁ = j₂ := by
  classical
  by_contra hne
  have hy₁ : f.y i j₁ = 1 := f.y_eq_one_of_x_pos h₁
  have hy₂ : f.y i j₂ = 1 := f.y_eq_one_of_x_pos h₂
  have hsum : f.y i j₁ + f.y i j₂ ≤ ∑ j : V, f.y i j := by
    have hsub : ({j₁, j₂} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    calc
      f.y i j₁ + f.y i j₂ = ∑ j ∈ ({j₁, j₂} : Finset V), f.y i j := by
        rw [Finset.sum_pair hne]
      _ ≤ ∑ j : V, f.y i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ f.y_nonneg i j
  have hle := f.out_y_le_one i hi
  linarith

/-- Helper: weighted flow-balance double sum identity over any vertex subset `C`. -/
private lemma weighted_balance_sum [DecidableEq V] (f : FeasibleFlow N) (C : Finset V)
    (π : V → ℝ) :
    ∑ i ∈ C, π i * ((∑ j : V, f.x i j) - (∑ j : V, (N.loss j i : ℝ) * f.x j i)) =
      ∑ i : V, ∑ j : V,
        ((if i ∈ C then π i else 0) - (if j ∈ C then π j * (N.loss i j : ℝ) else 0)) * f.x i j := by
  have h1 :
      ∑ i ∈ C, π i * (∑ j : V, f.x i j) =
        ∑ i : V, ∑ j : V, (if i ∈ C then π i else 0) * f.x i j := by
    have hrewrite :
        ∑ i : V, ∑ j : V, (if i ∈ C then π i else 0) * f.x i j =
          ∑ i : V, if i ∈ C then π i * (∑ j : V, f.x i j) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ C
      · simp [hi, Finset.mul_sum]
      · simp [hi]
    rw [hrewrite, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i ↦ i ∈ C) = C := by ext i; simp
    rw [hfilt]
  have h2 :
      ∑ i ∈ C, π i * (∑ j : V, (N.loss j i : ℝ) * f.x j i) =
        ∑ i : V, ∑ j : V, (if j ∈ C then π j * (N.loss i j : ℝ) else 0) * f.x i j := by
    rw [Finset.sum_comm]
    have hrewrite :
        ∑ j : V, ∑ i : V, (if j ∈ C then π j * (N.loss i j : ℝ) else 0) * f.x i j =
          ∑ j : V, if j ∈ C then π j * (∑ i : V, (N.loss i j : ℝ) * f.x i j) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ C
      · simp only [hj, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · simp [hj]
    rw [hrewrite, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j ↦ j ∈ C) = C := by ext j; simp
    rw [hfilt]
  calc
    ∑ i ∈ C, π i * ((∑ j : V, f.x i j) - (∑ j : V, (N.loss j i : ℝ) * f.x j i))
        = (∑ i ∈ C, π i * (∑ j : V, f.x i j)) -
            (∑ i ∈ C, π i * (∑ j : V, (N.loss j i : ℝ) * f.x j i)) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ i : V, ∑ j : V, (if i ∈ C then π i else 0) * f.x i j) -
          (∑ i : V, ∑ j : V, (if j ∈ C then π j * (N.loss i j : ℝ) else 0) * f.x i j) := by
            rw [h1, h2]
    _ = ∑ i : V, ∑ j : V,
          ((if i ∈ C then π i else 0) - (if j ∈ C then π j * (N.loss i j : ℝ) else 0)) *
            f.x i j := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]

/-- Positive-outflow successor function for a feasible flow (undefined at `sink` or zero-outflow
nodes). -/
private noncomputable def posSucc (f : FeasibleFlow N) (i : V) : Option V := by
  classical
  exact if h : i ≠ N.sink ∧ ∃ j : V, 0 < f.x i j then some (Classical.choose h.2) else none

private lemma posSucc_sink (f : FeasibleFlow N) : posSucc f N.sink = none := by
  classical
  simp [posSucc]

private lemma posSucc_eq_some_iff (f : FeasibleFlow N) {i j : V} :
    posSucc f i = some j ↔ i ≠ N.sink ∧ 0 < f.x i j := by
  classical
  constructor
  · intro h
    simp only [posSucc] at h
    split_ifs at h with hcond
    · injection h with hj
      subst hj
      exact ⟨hcond.1, Classical.choose_spec hcond.2⟩
  · rintro ⟨hi, hx⟩
    have hex : ∃ k : V, 0 < f.x i k := ⟨j, hx⟩
    simp only [posSucc, hi, hex, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    exact congrArg some (f.unique_pos_out hi (Classical.choose_spec hex) hx)

/-- Iterating `posSucc` `k` steps starting from `v`. -/
private noncomputable def followSucc (f : FeasibleFlow N) : ℕ → V → Option V
  | 0, v => some v
  | k + 1, v => (posSucc f v).bind (followSucc f k)

private lemma followSucc_zero (f : FeasibleFlow N) (v : V) :
    followSucc f 0 v = some v :=
  rfl

private lemma followSucc_succ (f : FeasibleFlow N) (k : ℕ) (v : V) :
    followSucc f (k + 1) v = (posSucc f v).bind (followSucc f k) :=
  rfl

/-- Reachability of `N.sink` by following the unique positive-outflow successor `posSucc`. -/
private def ReachesSink (f : FeasibleFlow N) (v : V) : Prop :=
  ∃ k : ℕ, followSucc f k v = some N.sink

private lemma reachesSink_sink (f : FeasibleFlow N) : ReachesSink f N.sink :=
  ⟨0, rfl⟩

private lemma reachesSink_iff_of_ne (f : FeasibleFlow N) {v : V} (hv : v ≠ N.sink) :
    ReachesSink f v ↔ ∃ w : V, posSucc f v = some w ∧ ReachesSink f w := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
        rw [followSucc_zero] at hk
        exact (hv (Option.some.inj hk)).elim
    | succ k =>
        rw [followSucc_succ] at hk
        cases hs : posSucc f v with
        | none =>
            rw [hs] at hk
            simp at hk
        | some w =>
            rw [hs, Option.bind_some] at hk
            exact ⟨w, rfl, k, hk⟩
  · rintro ⟨w, hsw, k, hk⟩
    exact ⟨k + 1, by simp [followSucc, hsw, hk]⟩

/-- Unique positive-flow walk from `v` to `N.sink` when `followSucc f k v = some N.sink`. -/
private noncomputable def walkOfFollow (f : FeasibleFlow N) :
    ∀ (k : ℕ) (v : V), followSucc f k v = some N.sink → ArrowWalk N.graph.AdjHom v N.sink
  | 0, v, h =>
      (Option.some.inj h).symm ▸ ArrowWalk.nil (Q := N.graph.AdjHom) N.sink
  | k + 1, v, h =>
      match hs : posSucc f v with
      | none => False.elim (by simp [followSucc, hs] at h)
      | some w =>
          have hadj : N.graph.Adj v w := f.adj_of_x_pos ((posSucc_eq_some_iff f).mp hs).2
          have hw : followSucc f k w = some N.sink := by
            rw [followSucc_succ, hs, Option.bind_some] at h
            exact h
          ((ArrowWalk.nil (Q := N.graph.AdjHom) v).cons ⟨hadj⟩).comp (walkOfFollow f k w hw)

private lemma walkOfFollow_zero (f : FeasibleFlow N) (h : followSucc f 0 N.sink = some N.sink) :
    walkOfFollow f 0 N.sink h = ArrowWalk.nil (Q := N.graph.AdjHom) N.sink := by
  rfl

private lemma walkOfFollow_succ (f : FeasibleFlow N) (k : ℕ) {v w : V}
    (h : followSucc f (k + 1) v = some N.sink) (hsw : posSucc f v = some w)
    (hw : followSucc f k w = some N.sink) :
    walkOfFollow f (k + 1) v h =
      ((ArrowWalk.nil (Q := N.graph.AdjHom) v).cons
        ⟨f.adj_of_x_pos ((posSucc_eq_some_iff f).mp hsw).2⟩).comp (walkOfFollow f k w hw) := by
  conv_lhs => unfold walkOfFollow
  split
  · rename_i hnone
    rw [hsw] at hnone
    simp at hnone
  · rename_i w' hsome
    have hww' : w' = w := Option.some.inj (hsome.symm.trans hsw)
    subst hww'
    rfl

private lemma followSucc_unique_step (f : FeasibleFlow N) :
    ∀ {k₁ k₂ : ℕ} {v : V},
      followSucc f k₁ v = some N.sink → followSucc f k₂ v = some N.sink → k₁ = k₂
  | 0, 0, _, _, _ => rfl
  | 0, k₂ + 1, v, h₁, h₂ => by
      have hv : v = N.sink := Option.some.inj h₁
      subst hv
      simp [followSucc, posSucc_sink] at h₂
  | k₁ + 1, 0, v, h₁, h₂ => by
      have hv : v = N.sink := Option.some.inj h₂
      subst hv
      simp [followSucc, posSucc_sink] at h₁
  | k₁ + 1, k₂ + 1, v, h₁, h₂ => by
      rw [followSucc_succ] at h₁ h₂
      cases hs : posSucc f v with
      | none =>
          rw [hs] at h₁
          simp at h₁
      | some w =>
          rw [hs, Option.bind_some] at h₁ h₂
          exact congrArg Nat.succ (followSucc_unique_step f h₁ h₂)

private lemma walkOfFollow_eq_of_eq (f : FeasibleFlow N) {k₁ k₂ : ℕ} {v : V}
    (h₁ : followSucc f k₁ v = some N.sink) (h₂ : followSucc f k₂ v = some N.sink) :
    walkOfFollow f k₁ v h₁ = walkOfFollow f k₂ v h₂ := by
  have hk : k₁ = k₂ := followSucc_unique_step f h₁ h₂
  subst hk
  rfl

/-- Unique positive-flow walk from `v` to `N.sink` for `v` with `ReachesSink f v`. -/
private noncomputable def walkToSink (f : FeasibleFlow N) (v : V) (hv : ReachesSink f v) :
    ArrowWalk N.graph.AdjHom v N.sink := by
  classical
  exact walkOfFollow f (Nat.find hv) v (Nat.find_spec hv)

private lemma walkToSink_sink (f : FeasibleFlow N) (h : ReachesSink f N.sink) :
    walkToSink f N.sink h = ArrowWalk.nil (Q := N.graph.AdjHom) N.sink := by
  classical
  have h0 : followSucc f 0 N.sink = some N.sink := rfl
  exact (walkOfFollow_eq_of_eq f (Nat.find_spec h) h0).trans (walkOfFollow_zero f h0)

private lemma walkToSink_step (f : FeasibleFlow N) {v w : V} (hv : ReachesSink f v)
    (hw : ReachesSink f w) (hsw : posSucc f v = some w) :
    walkToSink f v hv =
      ((ArrowWalk.nil (Q := N.graph.AdjHom) v).cons
        ⟨f.adj_of_x_pos ((posSucc_eq_some_iff f).mp hsw).2⟩).comp (walkToSink f w hw) := by
  classical
  have hk : followSucc f (Nat.find hw + 1) v = some N.sink := by
    simp [followSucc, hsw, Nat.find_spec hw]
  calc
    walkToSink f v hv = walkOfFollow f (Nat.find hw + 1) v hk :=
      walkOfFollow_eq_of_eq f (Nat.find_spec hv) hk
    _ = ((ArrowWalk.nil (Q := N.graph.AdjHom) v).cons
          ⟨f.adj_of_x_pos ((posSucc_eq_some_iff f).mp hsw).2⟩).comp
          (walkOfFollow f (Nat.find hw) w (Nat.find_spec hw)) :=
        walkOfFollow_succ f (Nat.find hw) hk hsw (Nat.find_spec hw)
    _ = _ := rfl

private lemma walkToSink_step_rel (f : FeasibleFlow N) {v w : V} (hv : ReachesSink f v)
    (hw : ReachesSink f w) (hsw : posSucc f v = some w) :
    (N.walkReliability (walkToSink f v hv) : ℝ) =
      (N.loss v w : ℝ) * (N.walkReliability (walkToSink f w hw) : ℝ) := by
  rw [walkToSink_step f hv hw hsw, walkReliability_comp, walkReliability_cons,
    walkReliability_nil, one_mul, NNReal.coe_mul]

/-- Every vertex on `walkOfFollow` has strictly smaller `k` than its predecessors. -/
private lemma mem_vertices_walkOfFollow_reaches (f : FeasibleFlow N) :
    ∀ (k : ℕ) (v : V) (h : followSucc f k v = some N.sink) {x : V},
      x ∈ (walkOfFollow f k v h).vertices →
      ∃ m ≤ k, followSucc f m x = some N.sink
  | 0, v, h, x, hx => by
      have hv : v = N.sink := Option.some.inj h
      subst hv
      rw [walkOfFollow_zero, ArrowWalk.vertices_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨0, le_rfl, rfl⟩
  | k + 1, v, h, x, hx => by
      cases hs : posSucc f v with
      | none =>
          exfalso
          simp [followSucc, hs] at h
      | some w =>
          have hw : followSucc f k w = some N.sink := by simpa [followSucc, hs] using h
          rw [walkOfFollow_succ f k h hs hw, ArrowWalk.vertices_nil_cons_comp, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨k + 1, le_rfl, h⟩
          · obtain ⟨m, hm, hmx⟩ := mem_vertices_walkOfFollow_reaches f k w hw hx'
            exact ⟨m, Nat.le_succ_of_le hm, hmx⟩

private lemma walkOfFollow_notMem_tail (f : FeasibleFlow N) (k : ℕ) (v w : V)
    (h : followSucc f (k + 1) v = some N.sink)
    (hw : followSucc f k w = some N.sink) :
    v ∉ (walkOfFollow f k w hw).vertices := by
  intro hv
  obtain ⟨m, hm, hmv⟩ := mem_vertices_walkOfFollow_reaches f k w hw hv
  have heq : m = k + 1 := followSucc_unique_step f hmv h
  omega

/-- Every suffix of `walkToSink` along a positive-flow arc avoids the arc's tail vertex. -/
private lemma tail_notMem_walkToSink_succ (f : FeasibleFlow N) {a b : V}
    (hb : ReachesSink f b) (hsab : posSucc f a = some b) :
    a ∉ (walkToSink f b hb).vertices := by
  classical
  have hk : followSucc f (Nat.find hb + 1) a = some N.sink := by
    simp [followSucc, hsab, Nat.find_spec hb]
  exact walkOfFollow_notMem_tail f (Nat.find hb) a b hk (Nat.find_spec hb)

/-- Every arc of `walkOfFollow` follows `posSucc`. -/
private lemma posSucc_of_mem_arrows_walkOfFollow (f : FeasibleFlow N) :
    ∀ (k : ℕ) (v : V) (h : followSucc f k v = some N.sink) {a b : V}
      (e : N.graph.AdjHom a b),
      (⟨a, b, e⟩ : Σ x y, N.graph.AdjHom x y) ∈ (walkOfFollow f k v h).arrows →
      posSucc f a = some b ∧ ReachesSink f a ∧ ReachesSink f b
  | 0, v, h, a, b, e, he => by
      have hv : v = N.sink := Option.some.inj h
      subst hv
      simp [walkOfFollow_zero] at he
  | k + 1, v, h, a, b, e, he => by
      cases hs : posSucc f v with
      | none =>
          exfalso
          simp [followSucc, hs] at h
      | some w =>
          have hw : followSucc f k w = some N.sink := by simpa [followSucc, hs] using h
          rw [walkOfFollow_succ f k h hs hw, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
            ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.mem_cons] at he
          rcases he with heq | he'
          · cases heq
            exact ⟨hs, ⟨k + 1, h⟩, ⟨k, hw⟩⟩
          · exact posSucc_of_mem_arrows_walkOfFollow f k w hw e he'

/-- **LP upper bound (Section 3, Formulation (1))**: for `s ≠ t`, every feasible solution
`(x, y, vs, vt)` to the mixed 0–1 LP (1b)–(1d) satisfies
`ENNReal.ofReal f.vt ≤ N.optFlow N.sink`. -/
theorem ofReal_vt_le_optFlow (f : FeasibleFlow N) (hst : N.source ≠ N.sink) :
    ENNReal.ofReal f.vt ≤ N.optFlow N.sink := by
  classical
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  by_cases hvt : f.vt ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hvt]
    exact bot_le
  push Not at hvt
  let π : V → ℝ := fun v ↦
    if hv : ReachesSink f v then (N.walkReliability (walkToSink f v hv) : ℝ) else 0
  have hπ_sink : π N.sink = 1 := by
    simp [π, reachesSink_sink f, walkToSink_sink]
  have hπ_le_one : ∀ v : V, π v ≤ 1 := by
    intro v
    simp only [π]
    split_ifs with hv
    · exact_mod_cast N.walkReliability_le_one (walkToSink f v hv)
    · norm_num
  have hπ_nonneg : ∀ v : V, 0 ≤ π v := by
    intro v
    simp only [π]
    split_ifs with hv
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  -- First show `N.source` must reach `N.sink` along positive flow when `0 < f.vt`.
  have hs_reach : ReachesSink f N.source := by
    by_contra hns
    let W : Finset V := Finset.univ.filter (fun v ↦ ReachesSink f v)
    have htW : N.sink ∈ W := by simp [W, reachesSink_sink f]
    have hsW : N.source ∉ W := by simp [W, hns]
    have hlhs :
        ∑ i ∈ W, π i * ((∑ j : V, f.x i j) - (∑ j : V, (N.loss j i : ℝ) * f.x j i)) = -f.vt := by
      have hterm : ∀ i ∈ W,
          π i * ((∑ j : V, f.x i j) - (∑ j : V, (N.loss j i : ℝ) * f.x j i)) =
            if i = N.sink then -f.vt else 0 := by
        intro i hi
        have his : i ≠ N.source := fun h ↦ hsW (h ▸ hi)
        by_cases hit : i = N.sink
        · subst hit
          rw [f.balance_sink, hπ_sink, one_mul]
          simp
        · rw [f.balance_mid i his hit, mul_zero]
          simp [hit]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' W N.sink]
      simp [htW]
    have hge :
        0 ≤ ∑ i ∈ W, π i * ((∑ j : V, f.x i j) - (∑ j : V, (N.loss j i : ℝ) * f.x j i)) := by
      rw [weighted_balance_sum f W π]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hx : f.x i j = 0
      · rw [hx, mul_zero]
      · have hxpos : 0 < f.x i j := lt_of_le_of_ne (f.x_nonneg i j) (Ne.symm hx)
        refine mul_nonneg ?_ (f.x_nonneg i j)
        by_cases hit : i = N.sink
        · subst hit
          simp only [htW, ↓reduceIte, hπ_sink]
          split_ifs with hjW
          · have hloss : (N.loss N.sink j : ℝ) ≤ 1 := by
              exact_mod_cast N.loss_le_one (f.adj_of_x_pos hxpos)
            have hprod : π j * (N.loss N.sink j : ℝ) ≤ 1 * 1 :=
              mul_le_mul (hπ_le_one j) hloss (NNReal.coe_nonneg _) (by norm_num)
            linarith
          · linarith
        · have hsij : posSucc f i = some j := (posSucc_eq_some_iff f).mpr ⟨hit, hxpos⟩
          by_cases hiW : i ∈ W
          · have hri : ReachesSink f i := (Finset.mem_filter.mp hiW).2
            have hrj : ReachesSink f j := by
              obtain ⟨w, hsw, hrw⟩ := (reachesSink_iff_of_ne f hit).mp hri
              have : w = j := Option.some.inj (hsw.symm.trans hsij)
              exact this ▸ hrw
            have hjW : j ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
            simp only [hiW, hjW, ↓reduceIte, π, hri, hrj, ↓reduceDIte]
            rw [walkToSink_step_rel f hri hrj hsij]
            linarith
          · have hnri : ¬ReachesSink f i :=
              fun h ↦ hiW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hjW : j ∉ W := by
              intro hj
              exact hnri ((reachesSink_iff_of_ne f hit).mpr
                ⟨j, hsij, (Finset.mem_filter.mp hj).2⟩)
            simp [hiW, hjW]
    linarith
  -- Now follow `P := walkToSink f N.source hs_reach` and cut at its last saturated arc `(a, b)`.
  let P : ArrowWalk N.graph.AdjHom N.source N.sink := walkToSink f N.source hs_reach
  have hPpos : 0 < P.length := by
    by_contra h
    exact hst (Quiver.Path.eq_of_length_zero P (Nat.eq_zero_of_not_pos h))
  obtain ⟨a, b, P₁, e, P₂, hPeq, hPflow, _, _⟩ := N.exists_last_saturated_arc P hPpos
  have he_mem : (⟨a, b, e⟩ : Σ x y, N.graph.AdjHom x y) ∈ P.arrows := by
    rw [hPeq]
    simp [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
  obtain ⟨hsab, _, hrb⟩ :=
    posSucc_of_mem_arrows_walkOfFollow f (Nat.find hs_reach) N.source (Nat.find_spec hs_reach)
      e he_mem
  have ha_ne_t : a ≠ N.sink := ((posSucc_eq_some_iff f).mp hsab).1
  have hP₂_eq : P₂ = walkToSink f b hrb := by
    have hP₂_arrows : ∀ c d (e' : N.graph.AdjHom c d),
        (⟨c, d, e'⟩ : Σ x y, N.graph.AdjHom x y) ∈ P₂.arrows → posSucc f c = some d := by
      intro c d e' he'
      have hmem : (⟨c, d, e'⟩ : Σ x y, N.graph.AdjHom x y) ∈ P.arrows := by
        rw [hPeq]
        simp [ArrowWalk.arrows_comp, he']
      exact (posSucc_of_mem_arrows_walkOfFollow f (Nat.find hs_reach) N.source
        (Nat.find_spec hs_reach) e' hmem).1
    have haux : ∀ {u : V} (q : ArrowWalk N.graph.AdjHom u N.sink),
        (∀ c d (e' : N.graph.AdjHom c d),
          (⟨c, d, e'⟩ : Σ x y, N.graph.AdjHom x y) ∈ q.arrows → posSucc f c = some d) →
        ∃ hq : followSucc f q.length u = some N.sink, q = walkOfFollow f q.length u hq := by
      intro u q
      induction hlen : q.length generalizing u q with
      | zero =>
          intro _
          have hu : u = N.sink := Quiver.Path.eq_of_length_zero q hlen
          subst hu
          have hq : q = ArrowWalk.nil (Q := N.graph.AdjHom) N.sink :=
            Quiver.Path.eq_nil_of_length_zero q hlen
          subst hq
          exact ⟨rfl, (walkOfFollow_zero f rfl).symm⟩
      | succ k ih =>
          intro hq_arr
          obtain ⟨w, e₁, q', hq'len, hqeq⟩ :=
            Quiver.Path.eq_toPath_comp_of_length_eq_succ q hlen
          have hsw : posSucc f u = some w := by
            apply hq_arr u w e₁
            rw [hqeq]
            change ⟨u, w, e₁⟩ ∈ ArrowWalk.arrows
              (((ArrowWalk.nil (Q := N.graph.AdjHom) u).cons e₁).comp q')
            simp [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
          have hq'_arr : ∀ c d (e' : N.graph.AdjHom c d),
              (⟨c, d, e'⟩ : Σ x y, N.graph.AdjHom x y) ∈ ArrowWalk.arrows q' →
                posSucc f c = some d := by
            intro c d e' he'
            apply hq_arr c d e'
            rw [hqeq]
            change ⟨c, d, e'⟩ ∈ ArrowWalk.arrows
              (((ArrowWalk.nil (Q := N.graph.AdjHom) u).cons e₁).comp q')
            simp [ArrowWalk.arrows_comp, he']
          obtain ⟨hq'f, hq'eq⟩ := ih q' hq'len hq'_arr
          have hqf : followSucc f (k + 1) u = some N.sink := by
            simpa [followSucc, hsw, hq'len] using hq'f
          refine ⟨hqf, ?_⟩
          have hqf' : followSucc f k w = some N.sink := hq'len ▸ hq'f
          rw [walkOfFollow_succ f k hqf hsw hqf', hqeq]
          have hsub : e₁.toPath = (ArrowWalk.nil (Q := N.graph.AdjHom) u).cons e₁ := rfl
          rw [hsub]
          have hq'eq' : q' = walkOfFollow f k w hqf' := by
            subst hq'len
            exact hq'eq
          rw [hq'eq']
          rfl
    obtain ⟨hP₂f, hP₂w⟩ := haux P₂ hP₂_arrows
    rw [hP₂w]
    exact walkOfFollow_eq_of_eq f hP₂f (Nat.find_spec hrb)
  -- Define cut `C`: vertices reaching `sink` along `posSucc` without hitting `a`.
  let C : Finset V :=
    Finset.univ.filter (fun v ↦ ∃ hv : ReachesSink f v, a ∉ (walkToSink f v hv).vertices)
  have htC : N.sink ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachesSink_sink f, ?_⟩
    rw [walkToSink_sink, ArrowWalk.vertices_nil, List.mem_singleton]
    exact ha_ne_t
  have hsC : N.source ∉ C := by
    intro hmem
    obtain ⟨hv, hna⟩ := (Finset.mem_filter.mp hmem).2
    have haP : a ∈ P.vertices := ArrowWalk.source_mem_vertices_of_mem_arrows P he_mem
    exact hna haP
  have haC : a ∉ C := by
    intro hmem
    obtain ⟨hv, hna⟩ := (Finset.mem_filter.mp hmem).2
    exact hna (Quiver.Path.start_mem_vertices (walkToSink f a hv))
  have hbC : b ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb, tail_notMem_walkToSink_succ f hrb hsab⟩
  have hlhs :
      ∑ i ∈ C, π i * ((∑ j : V, f.x i j) - (∑ j : V, (N.loss j i : ℝ) * f.x j i)) = -f.vt := by
    have hterm : ∀ i ∈ C,
        π i * ((∑ j : V, f.x i j) - (∑ j : V, (N.loss j i : ℝ) * f.x j i)) =
          if i = N.sink then -f.vt else 0 := by
      intro i hi
      have his : i ≠ N.source := fun h ↦ hsC (h ▸ hi)
      by_cases hit : i = N.sink
      · subst hit
        rw [f.balance_sink, hπ_sink, one_mul]
        simp
      · rw [f.balance_mid i his hit, mul_zero]
        simp [hit]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' C N.sink]
    simp [htC]
  -- Lower bound the weighted double sum by the single crossing term at `(a, b)`.
  let term : V × V → ℝ := fun p ↦
    ((if p.1 ∈ C then π p.1 else 0) - (if p.2 ∈ C then π p.2 * (N.loss p.1 p.2 : ℝ) else 0)) *
      f.x p.1 p.2
  have hterm_nonneg : ∀ p : V × V, p ≠ (a, b) → 0 ≤ term p := by
    rintro ⟨i, j⟩ hpne
    simp only [term]
    by_cases hx : f.x i j = 0
    · rw [hx, mul_zero]
    · have hxpos : 0 < f.x i j := lt_of_le_of_ne (f.x_nonneg i j) (Ne.symm hx)
      refine mul_nonneg ?_ (f.x_nonneg i j)
      by_cases hit : i = N.sink
      · subst hit
        simp only [htC, ↓reduceIte, hπ_sink]
        split_ifs with hjC
        · have hloss : (N.loss N.sink j : ℝ) ≤ 1 := by
            exact_mod_cast N.loss_le_one (f.adj_of_x_pos hxpos)
          have hprod : π j * (N.loss N.sink j : ℝ) ≤ 1 * 1 :=
            mul_le_mul (hπ_le_one j) hloss (NNReal.coe_nonneg _) (by norm_num)
          linarith
        · linarith
      · have hsij : posSucc f i = some j := (posSucc_eq_some_iff f).mpr ⟨hit, hxpos⟩
        by_cases hiC : i ∈ C
        · obtain ⟨hri, hnai⟩ := (Finset.mem_filter.mp hiC).2
          have hrj : ReachesSink f j := by
            obtain ⟨w, hsw, hrw⟩ := (reachesSink_iff_of_ne f hit).mp hri
            have : w = j := Option.some.inj (hsw.symm.trans hsij)
            exact this ▸ hrw
          have hnaj : a ∉ (walkToSink f j hrj).vertices := by
            intro hmem
            apply hnai
            rw [walkToSink_step f hri hrj hsij, ArrowWalk.vertices_nil_cons_comp]
            exact List.mem_cons_of_mem i hmem
          have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj, hnaj⟩
          simp only [hiC, hjC, ↓reduceIte, π, hri, hrj, ↓reduceDIte]
          rw [walkToSink_step_rel f hri hrj hsij]
          linarith
        · have hjC : j ∉ C := by
            intro hj
            obtain ⟨hrj, hnaj⟩ := (Finset.mem_filter.mp hj).2
            have hri : ReachesSink f i := (reachesSink_iff_of_ne f hit).mpr ⟨j, hsij, hrj⟩
            have hai : a ∈ (walkToSink f i hri).vertices := by
              by_contra hna
              exact hiC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri, hna⟩)
            rw [walkToSink_step f hri hrj hsij, ArrowWalk.vertices_nil_cons_comp,
              List.mem_cons] at hai
            rcases hai with rfl | hmem
            · have hjb : j = b := Option.some.inj (hsij.symm.trans hsab)
              subst hjb
              exact hpne rfl
            · exact hnaj hmem
          simp [hiC, hjC]
  have hsum_ge : term (a, b) ≤ -f.vt := by
    rw [← hlhs, weighted_balance_sum f C π]
    have hprod :
        ∑ i : V, ∑ j : V,
          ((if i ∈ C then π i else 0) - (if j ∈ C then π j * (N.loss i j : ℝ) else 0)) *
            f.x i j =
        ∑ p : V × V, term p := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    have hsplit :
        ∑ p : V × V, term p =
          term (a, b) + ∑ p ∈ Finset.univ.erase (a, b), term p :=
      (Finset.add_sum_erase Finset.univ term (Finset.mem_univ (a, b))).symm
    rw [hsplit]
    have hrest : 0 ≤ ∑ p ∈ Finset.univ.erase (a, b), term p :=
      Finset.sum_nonneg fun p hp ↦ hterm_nonneg p (Finset.ne_of_mem_erase hp)
    linarith
  have hterm_ab : term (a, b) = -(π b * (N.loss a b : ℝ) * f.x a b) := by
    simp only [term, haC, hbC, ↓reduceIte]
    ring
  have hab_le : f.x a b ≤ (N.cap a b : ℝ) := by
    have hle := f.x_le_cap_mul_y a b
    have hy : f.y a b ≤ 1 := by rcases f.y_binary a b with h | h <;> linarith
    calc
      f.x a b ≤ (N.cap a b : ℝ) * f.y a b := hle
      _ ≤ (N.cap a b : ℝ) * 1 := mul_le_mul_of_nonneg_left hy (NNReal.coe_nonneg _)
      _ = (N.cap a b : ℝ) := mul_one _
  have hvt_le_real : f.vt ≤ (N.cap a b : ℝ) * (N.loss a b : ℝ) * (N.walkReliability P₂ : ℝ) := by
    have hπb : π b = (N.walkReliability P₂ : ℝ) := by
      simp [π, hrb, hP₂_eq]
    have h1 : f.vt ≤ π b * (N.loss a b : ℝ) * f.x a b := by
      rw [hterm_ab] at hsum_ge
      linarith
    have h2 : π b * (N.loss a b : ℝ) * f.x a b ≤ π b * (N.loss a b : ℝ) * (N.cap a b : ℝ) :=
      mul_le_mul_of_nonneg_left hab_le (mul_nonneg (hπ_nonneg b) (NNReal.coe_nonneg _))
    calc
      f.vt ≤ π b * (N.loss a b : ℝ) * (N.cap a b : ℝ) := le_trans h1 h2
      _ = (N.cap a b : ℝ) * (N.loss a b : ℝ) * (N.walkReliability P₂ : ℝ) := by
          rw [hπb]; ring
  calc
    ENNReal.ofReal f.vt
        ≤ ENNReal.ofReal ((N.cap a b : ℝ) * (N.loss a b : ℝ) * (N.walkReliability P₂ : ℝ)) :=
          ENNReal.ofReal_le_ofReal hvt_le_real
    _ = ((N.cap a b * N.loss a b * N.walkReliability P₂ : ℝ≥0) : ℝ≥0∞) := by
          rw [← NNReal.coe_mul, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    _ = N.walkFlow P := hPflow.symm
    _ ≤ N.optFlow N.sink := N.walkFlow_le_optFlow P

/-- Construct a feasible 0–1 LP solution from a simple `s`-`t` path `p` (with `s ≠ t`),
achieving `vt = (N.walkFlow p).toReal`. -/
noncomputable def ofSimplePath (hst : N.source ≠ N.sink)
    (p : ArrowWalk N.graph.AdjHom N.source N.sink) (hp : p.IsPath) :
    FeasibleFlow N := by
  classical
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  let F : ℝ := (N.walkFlow p).toReal
  have hF_nonneg : 0 ≤ F := ENNReal.toReal_nonneg
  let onPath : V → V → Prop := fun i j ↦ ∃ e : N.graph.AdjHom i j, ⟨i, j, e⟩ ∈ p.arrows
  let trailRel : V → ℝ := fun v ↦
    if hv : v ∈ p.vertices then
      let hdecomp := Quiver.Path.exists_eq_comp_of_mem_vertices p hv
      (N.walkReliability (Classical.choose (Classical.choose_spec hdecomp)) : ℝ)
    else 1
  have htrail_pos : ∀ v : V, 0 < trailRel v := by
    intro v
    simp only [trailRel]
    split_ifs with hv
    · exact NNReal.coe_pos.mpr (N.walkReliability_pos _)
    · exact zero_lt_one
  have htrail_unique : ∀ {v : V} (p₁ : ArrowWalk N.graph.AdjHom N.source v)
      (p₂ : ArrowWalk N.graph.AdjHom v N.sink),
      p = p₁.comp p₂ → trailRel v = (N.walkReliability p₂ : ℝ) := by
    intro v p₁ p₂ hpeq
    have hv : v ∈ p.vertices := by
      rw [hpeq, ArrowWalk.vertices_comp]
      exact List.mem_append_right _ (Quiver.Path.start_mem_vertices p₂)
    simp only [trailRel, hv, ↓reduceDIte]
    set q₁ := Classical.choose (Quiver.Path.exists_eq_comp_of_mem_vertices p hv)
    set q₂ := Classical.choose (Classical.choose_spec
      (Quiver.Path.exists_eq_comp_of_mem_vertices p hv))
    have hqeq : p = q₁.comp q₂ := Classical.choose_spec (Classical.choose_spec
      (Quiver.Path.exists_eq_comp_of_mem_vertices p hv))
    have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
    have hv_eq : q₂.vertices = p₂.vertices := by
      have hv1 : p.vertices = q₁.vertices.dropLast ++ q₂.vertices := by
        rw [hqeq]; exact Quiver.Path.vertices_comp q₁ q₂
      have hv2 : p.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
        rw [hpeq]; exact Quiver.Path.vertices_comp p₁ p₂
      have hq₁_len : q₁.vertices.dropLast.length < p.vertices.length := by
        rw [hv1, List.length_append]
        exact Nat.lt_add_of_pos_right (Quiver.Path.length_vertices_pos q₂)
      have hp₁_len : p₁.vertices.dropLast.length < p.vertices.length := by
        rw [hv2, List.length_append]
        exact Nat.lt_add_of_pos_right (Quiver.Path.length_vertices_pos p₂)
      have hget1 : p.vertices[q₁.vertices.dropLast.length]'hq₁_len = v := by
        simp [hv1]
      have hget2 : p.vertices[p₁.vertices.dropLast.length]'hp₁_len = v := by
        simp [hv2]
      have hlen_eq : q₁.vertices.dropLast.length = p₁.vertices.dropLast.length := by
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hfin : (⟨q₁.vertices.dropLast.length, hq₁_len⟩ : Fin p.vertices.length) =
            ⟨p₁.vertices.dropLast.length, hp₁_len⟩ := hinj (by simpa using hget1.trans hget2.symm)
        exact congrArg Fin.val hfin
      exact (List.append_inj (hv1.symm.trans hv2) hlen_eq).2
    have hq₂ : q₂ = p₂ := ArrowWalk.vertices_injective hv_eq
    rw [hq₂]
  let yFun : V → V → ℝ := fun i j ↦ if onPath i j then 1 else 0
  let xFun : V → V → ℝ := fun i j ↦
    if onPath i j then F / ((N.loss i j : ℝ) * trailRel j) else 0
  have honPath_unique_out : ∀ {i j₁ j₂ : V}, onPath i j₁ → onPath i j₂ → j₁ = j₂ := by
    rintro i j₁ j₂ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    obtain ⟨p₁, q₁, hpeq₁⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows h₁
    obtain ⟨p₂, q₂, hpeq₂⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows h₂
    have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
    have hv1 : p.vertices = p₁.vertices.dropLast ++ (i :: q₁.vertices) := by
      rw [hpeq₁, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
    have hv2 : p.vertices = p₂.vertices.dropLast ++ (i :: q₂.vertices) := by
      rw [hpeq₂, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
    have hlen1 : p₁.vertices.dropLast.length < p.vertices.length := by
      rw [hv1, List.length_append]; simp
    have hlen2 : p₂.vertices.dropLast.length < p.vertices.length := by
      rw [hv2, List.length_append]; simp
    have hg1 : p.vertices[p₁.vertices.dropLast.length]'hlen1 = i := by
      simp [hv1]
    have hg2 : p.vertices[p₂.vertices.dropLast.length]'hlen2 = i := by
      simp [hv2]
    have hlen_eq : p₁.vertices.dropLast.length = p₂.vertices.dropLast.length := by
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin : (⟨p₁.vertices.dropLast.length, hlen1⟩ : Fin p.vertices.length) =
          ⟨p₂.vertices.dropLast.length, hlen2⟩ := hinj (hg1.trans hg2.symm)
      exact congrArg Fin.val hfin
    have htail := (List.append_inj (hv1.symm.trans hv2) hlen_eq).2
    have hqv : q₁.vertices = q₂.vertices := (List.cons.inj htail).2
    have hhead := congrArg List.head? hqv
    rw [Quiver.Path.vertices_head?, Quiver.Path.vertices_head?] at hhead
    exact Option.some.inj hhead
  have hcomp_cons_comp : ∀ {a b c d : V} (q₁ : ArrowWalk N.graph.AdjHom a b)
      (e : N.graph.AdjHom b c) (q₂ : ArrowWalk N.graph.AdjHom c d),
      q₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) b).cons e).comp q₂) = (q₁.cons e).comp q₂ := by
    intro a b c d q₁ e q₂
    change Quiver.Path.comp q₁ (Quiver.Path.comp (Quiver.Path.nil.cons e) q₂) =
      Quiver.Path.comp (q₁.cons e) q₂
    rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_cons, Quiver.Path.comp_nil]
  have honPath_unique_in : ∀ {j i₁ i₂ : V}, onPath i₁ j → onPath i₂ j → i₁ = i₂ := by
    rintro j i₁ i₂ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    obtain ⟨p₁, q₁, hpeq₁⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows h₁
    obtain ⟨p₂, q₂, hpeq₂⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows h₂
    have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
    have hv1 : p.vertices = p₁.vertices ++ q₁.vertices := by
      have hassoc : p = (p₁.cons e₁).comp q₁ := hpeq₁.trans (hcomp_cons_comp p₁ e₁ q₁)
      rw [hassoc, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons]
      simp [List.concat_eq_append]
    have hv2 : p.vertices = p₂.vertices ++ q₂.vertices := by
      have hassoc : p = (p₂.cons e₂).comp q₂ := hpeq₂.trans (hcomp_cons_comp p₂ e₂ q₂)
      rw [hassoc, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons]
      simp [List.concat_eq_append]
    have hlen1 : p₁.vertices.length < p.vertices.length := by
      rw [hv1, List.length_append]
      exact Nat.lt_add_of_pos_right (Quiver.Path.length_vertices_pos q₁)
    have hlen2 : p₂.vertices.length < p.vertices.length := by
      rw [hv2, List.length_append]
      exact Nat.lt_add_of_pos_right (Quiver.Path.length_vertices_pos q₂)
    have hg1 : p.vertices[p₁.vertices.length]'hlen1 = j := by
      simp [hv1]
    have hg2 : p.vertices[p₂.vertices.length]'hlen2 = j := by
      simp [hv2]
    have hlen_eq : p₁.vertices.length = p₂.vertices.length := by
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin : (⟨p₁.vertices.length, hlen1⟩ : Fin p.vertices.length) =
          ⟨p₂.vertices.length, hlen2⟩ := hinj (hg1.trans hg2.symm)
      exact congrArg Fin.val hfin
    have hpre := (List.append_inj (hv1.symm.trans hv2) hlen_eq).1
    have hlast := congrArg List.getLast? hpre
    rw [ArrowWalk.vertices_getLast?, ArrowWalk.vertices_getLast?] at hlast
    exact Option.some.inj hlast
  -- General node balance computation for any vertex `i`.
  have hbalance_all : ∀ i : V,
      (∑ j : V, xFun i j) - (∑ j : V, (N.loss j i : ℝ) * xFun j i) =
        if i = N.source then F / trailRel N.source else if i = N.sink then -F else 0 := by
    intro i
    have hout_eq : ∀ j : V, onPath i j → xFun i j = F / trailRel i := by
      rintro j ⟨e, he⟩
      obtain ⟨p₁, p₂, hpeq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
      have htr_i : trailRel i = (N.loss i j : ℝ) * (N.walkReliability p₂ : ℝ) := by
        have := htrail_unique p₁ (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e).comp p₂) hpeq
        rw [this, walkReliability_comp, walkReliability_cons, walkReliability_nil, one_mul,
          NNReal.coe_mul]
      have htr_j : trailRel j = (N.walkReliability p₂ : ℝ) :=
        htrail_unique (p₁.cons e) p₂ (hpeq.trans (hcomp_cons_comp p₁ e p₂))
      have hmem : onPath i j := ⟨e, he⟩
      simp only [xFun, hmem, ↓reduceIte, htr_i, htr_j]
    have hin_eq : ∀ j : V, onPath j i → (N.loss j i : ℝ) * xFun j i = F / trailRel i := by
      rintro j ⟨e, he⟩
      have hmem : onPath j i := ⟨e, he⟩
      simp only [xFun, hmem, ↓reduceIte]
      have hlp : (N.loss j i : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr (N.loss_pos e.down))
      have htp : trailRel i ≠ 0 := ne_of_gt (htrail_pos i)
      field_simp
    have hsum_out :
        (∑ j : V, xFun i j) =
          if i ∈ p.vertices ∧ i ≠ N.sink then F / trailRel i else 0 := by
      by_cases hmem : i ∈ p.vertices ∧ i ≠ N.sink
      · simp only [hmem.1, hmem.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        obtain ⟨p₁, p₂, hpeq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices p hmem.1
        have hp₂_pos : p₂.length ≠ 0 := fun h0 ↦
          hmem.2 (Quiver.Path.eq_of_length_zero p₂ h0)
        cases hp₂_len : p₂.length with
        | zero => exact (hp₂_pos hp₂_len).elim
        | succ k =>
            obtain ⟨j₀, e₀, q', _, hqeq⟩ :=
              Quiver.Path.eq_toPath_comp_of_length_eq_succ p₂ hp₂_len
            have hj₀ : onPath i j₀ := by
              refine ⟨e₀, ?_⟩
              rw [hpeq, hqeq]
              change ⟨i, j₀, e₀⟩ ∈ ArrowWalk.arrows
                (p₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e₀).comp q'))
              simp [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
            rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)]
            · exact hout_eq j₀ hj₀
            · have hnot : ¬onPath i j := fun hj ↦ hjne (honPath_unique_out hj hj₀)
              simp [xFun, hnot]
      · simp only [hmem, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬onPath i j := by
          rintro ⟨e, he⟩
          apply hmem
          exact ⟨ArrowWalk.source_mem_vertices_of_mem_arrows p he,
            ArrowWalk.IsPath.source_ne_target_of_mem_arrows hp he⟩
        simp [xFun, hnot]
    have hsum_in :
        (∑ j : V, (N.loss j i : ℝ) * xFun j i) =
          if i ∈ p.vertices ∧ i ≠ N.source then F / trailRel i else 0 := by
      by_cases hmem : i ∈ p.vertices ∧ i ≠ N.source
      · simp only [hmem.1, hmem.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        obtain ⟨p₁, p₂, hpeq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices p hmem.1
        cases p₁ with
        | nil => exact (hmem.2 rfl).elim
        | cons q' e₀ =>
            rename_i j₀
            have hj₀ : onPath j₀ i := by
              refine ⟨e₀, ?_⟩
              rw [hpeq]
              simp [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
            rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)]
            · exact hin_eq j₀ hj₀
            · have hnot : ¬onPath j i := fun hj ↦ hjne (honPath_unique_in hj hj₀)
              simp [xFun, hnot]
      · simp only [hmem, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h : onPath j i
        · exfalso
          obtain ⟨e, he⟩ := h
          apply hmem
          obtain ⟨p₁, p₂, hpeq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
          refine ⟨?_, ?_⟩
          · rw [hpeq, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
            exact List.mem_append_right _ (List.mem_cons_of_mem j
              (Quiver.Path.start_mem_vertices p₂))
          · intro his
            subst his
            have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
            have hv : p.vertices = p₁.vertices ++ p₂.vertices := by
              have hassoc : p = (p₁.cons e).comp p₂ := hpeq.trans (hcomp_cons_comp p₁ e p₂)
              rw [hassoc, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons]
              simp [List.concat_eq_append]
            have hdisj := List.nodup_append.mp (hv ▸ hnodup)
            exact hdisj.2.2 N.source (Quiver.Path.start_mem_vertices p₁) N.source
              (Quiver.Path.start_mem_vertices p₂) rfl
        · simp [xFun, h]
    rw [hsum_out, hsum_in]
    have hs_mem : N.source ∈ p.vertices := Quiver.Path.start_mem_vertices p
    have ht_mem : N.sink ∈ p.vertices := Quiver.Path.end_mem_vertices p
    have htr_sink : trailRel N.sink = 1 := by
      have := htrail_unique p (ArrowWalk.nil (Q := N.graph.AdjHom) N.sink)
        (Quiver.Path.comp_nil p).symm
      simpa using this
    by_cases his : i = N.source
    · subst his
      simp [hs_mem, hst]
    · by_cases hit : i = N.sink
      · subst hit
        simp [ht_mem, hst.symm, htr_sink]
      · by_cases hi : i ∈ p.vertices <;> simp [his, hit, hi]
  refine
    { x := xFun
      y := yFun
      vs := F / trailRel N.source
      vt := F
      x_eq_zero_of_not_adj := fun {i j} hna ↦ by
        have hnot : ¬onPath i j := by rintro ⟨e, _⟩; exact hna e.down
        simp [xFun, hnot]
      y_eq_zero_of_not_adj := fun {i j} hna ↦ by
        have hnot : ¬onPath i j := by rintro ⟨e, _⟩; exact hna e.down
        simp [yFun, hnot]
      y_binary := fun i j ↦ by
        by_cases h : onPath i j <;> simp [yFun, h]
      x_nonneg := fun i j ↦ by
        simp only [xFun]
        split_ifs with h
        · exact div_nonneg hF_nonneg
            (mul_nonneg (NNReal.coe_nonneg _) (htrail_pos j).le)
        · exact le_rfl
      x_le_cap_mul_y := fun i j ↦ by
        simp only [xFun, yFun]
        split_ifs with h
        · rw [mul_one]
          obtain ⟨e, he⟩ := h
          obtain ⟨p₁, p₂, hpeq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
          have htr : trailRel j = (N.walkReliability p₂ : ℝ) :=
            htrail_unique (p₁.cons e) p₂ (hpeq.trans (hcomp_cons_comp p₁ e p₂))
          rw [htr]
          have hden_pos : 0 < (N.loss i j : ℝ) * (N.walkReliability p₂ : ℝ) :=
            mul_pos (NNReal.coe_pos.mpr (N.loss_pos e.down))
              (NNReal.coe_pos.mpr (N.walkReliability_pos p₂))
          rw [div_le_iff₀ hden_pos]
          have hle := N.walkFlow_le_of_decomp p₁ e p₂ hpeq
          have hreal : F ≤ ((N.cap i j * N.loss i j * N.walkReliability p₂ : ℝ≥0) : ℝ) := by
            simpa [F, ENNReal.coe_toReal] using
              ENNReal.toReal_mono ENNReal.coe_ne_top hle
          simp only [NNReal.coe_mul] at hreal
          linarith
        · simp
      out_y_le_one := fun i _ ↦ by
        by_cases hex : ∃ j : V, onPath i j
        · obtain ⟨j₀, hj₀⟩ := hex
          have hsum : ∑ j : V, yFun i j = yFun i j₀ := by
            refine Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_)
              (fun h ↦ (h (Finset.mem_univ _)).elim)
            have hnot : ¬onPath i j := fun hj ↦ hjne (honPath_unique_out hj hj₀)
            simp [yFun, hnot]
          rw [hsum]
          simp [yFun, hj₀]
        · push Not at hex
          have hsum : ∑ j : V, yFun i j = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [yFun, hex j]
          linarith
      balance_source := by
        simpa using hbalance_all N.source
      balance_sink := by
        simpa [hst.symm] using hbalance_all N.sink
      balance_mid := fun i his hit ↦ by
        simpa [his, hit] using hbalance_all i }

/-- The feasible LP solution induced by a simple `s`-`t` path `p` achieves
`vt = (N.walkFlow p).toReal`. -/
@[simp]
theorem ofSimplePath_vt (hst : N.source ≠ N.sink)
    (p : ArrowWalk N.graph.AdjHom N.source N.sink) (hp : p.IsPath) :
    (ofSimplePath hst p hp).vt = (N.walkFlow p).toReal := by
  rfl

end FeasibleFlow

/-- **Exact equivalence of Formulation (1) and GMCP (Section 3)**: for any finite network with
`s ≠ t`, the optimal objective value `max v_t` of the mixed 0–1 linear program (1a)–(1d) is
attained and equals `(N.optFlow N.sink).toReal`. -/
theorem exists_optimal_feasibleFlow_eq_optFlow (hst : N.source ≠ N.sink) :
    (∃ f : FeasibleFlow N, f.vt = (N.optFlow N.sink).toReal) ∧
    (∀ f : FeasibleFlow N, f.vt ≤ (N.optFlow N.sink).toReal) := by
  have hfin : N.optFlow N.sink ≠ ⊤ := N.optFlow_ne_top hst.symm
  constructor
  · by_cases hreach : Nonempty (ArrowWalk N.graph.AdjHom N.source N.sink)
    · obtain ⟨p, hp, hopt⟩ := N.exists_isPath_walkFlow_eq_optFlow hreach
      exact ⟨FeasibleFlow.ofSimplePath hst p hp, by simp [hopt]⟩
    · refine ⟨FeasibleFlow.zero N, ?_⟩
      rw [N.optFlow_eq_zero_of_isEmpty (not_nonempty_iff.mp hreach)]
      simp
  · intro f
    have hle := f.ofReal_vt_le_optFlow hst
    by_cases hvt : f.vt ≤ 0
    · exact le_trans hvt ENNReal.toReal_nonneg
    · push Not at hvt
      have := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_ofReal hvt.le] at this

end GMCPNetwork

/-- **Remark 1 (Section 3, line 75)**: when `p_{ij} > 0` (in particular when `p_{ij} > 1`), the
flow-increment capacity bound `max x (p * x) ≤ u * y` is equivalent to the redefined capacity
bound `x ≤ min u (u / p) * y`. -/
theorem remark1_cap_bound_iff {u p y x : ℝ} (hp : 0 < p) (hy : 0 ≤ y) :
    max x (p * x) ≤ u * y ↔ x ≤ min u (u / p) * y := by
  rw [max_le_iff, mul_comm p x, ← le_div_iff₀ hp, mul_div_right_comm, ← le_min_iff,
    min_mul_of_nonneg _ _ hy]

end Papers.arxiv_2312_05881
