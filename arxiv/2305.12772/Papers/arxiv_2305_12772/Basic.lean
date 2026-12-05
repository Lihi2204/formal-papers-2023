module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2305_12772.Defs

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Identities, Shortest Odd Cycles, Trivial Degree Bound, and Shared Structural Lemmas

Shared combinatorial infrastructure and initial minimum-degree reductions for `arXiv:2305.12772`,
proved under standard Lean axioms:

1. **Bipartite and pair-neighborhood double counting**: `card_between_eq_sum_card_inter`,
   `sum_degree_eq_twice_induce_add_between`, `sum_card_inter_eq_sum_degree`, and
   `sum_offDiag_card_inter_eq_sum_mul`.
2. **Shortest odd cycle parametrization (`exists_min_odd_cycle_zmod`)**: cyclic `ZMod m` indexing
   of a minimum-length odd cycle in a finite non-bipartite triangle-free simple graph (`5 ≤ m`,
   `Odd m`, injective vertex map, at most two neighbours on the cycle per vertex, and common-index
   difference `±2`).
3. **Trivial minimum/maximum degree bound and $r = 1$ base case**:
   `ColouringTemplate.containsRainbowTriangle_of_minDegree_add_maxDegree_gt`,
   `ColouringTemplate.minDegree_add_maxDegree_le_of_isGallai`,
   `ColouringTemplate.maxDegree_lt_div_of_isGallai`,
   `ColouringTemplate.min_minDegree_lt_div_of_isGallai`, and `forcingMinDegreeBound_one`.
4. **Counterexample degree bounds, non-existence of non-trivial $1$-cuts, and minimum positive
   bi-chromatic degree**: `minDegree_gt_of_counterexample`,
   `minDegree_zero_add_two_mul_gt_of_counterexample`, `not_isNontrivialOneCut_of_counterexample`,
   `minPosDegree_inf_gt_or_eq_bot`, and their $r = 2$ specializations.

## Main declarations

* `Papers.arxiv_2305_12772.card_between_eq_sum_card_inter`
* `Papers.arxiv_2305_12772.sum_degree_eq_twice_induce_add_between`
* `Papers.arxiv_2305_12772.sum_card_inter_eq_sum_degree`
* `Papers.arxiv_2305_12772.sum_offDiag_card_inter_eq_sum_mul`
* `Papers.arxiv_2305_12772.exists_min_odd_cycle_zmod`
* `Papers.arxiv_2305_12772.ColouringTemplate.minDegree_add_maxDegree_le_of_isGallai`
* `Papers.arxiv_2305_12772.forcingMinDegreeBound_one`
* `Papers.arxiv_2305_12772.not_isNontrivialOneCut_of_counterexample`
* `Papers.arxiv_2305_12772.minPosDegree_inf_gt_or_eq_bot`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`):
  - Proposition :
    `ColouringTemplate.containsRainbowTriangle_of_minDegree_add_maxDegree_gt`,
    `ColouringTemplate.minDegree_add_maxDegree_le_of_isGallai`.
  - Section 1 & Section 2.1 (`r = 1` reduction):
    `ColouringTemplate.maxDegree_lt_div_of_isGallai`,
    `ColouringTemplate.min_minDegree_lt_div_of_isGallai`, `forcingMinDegreeBound_one`.
  - Equations `\eqref{eq: key ineq r at least 3}`,
    `\eqref{eq: (r-1)N/(r(r+1)) bound on delta G3}`, and
    `\eqref{eq: ub and lb bound on delta(G_i)}`:
    `minDegree_gt_of_counterexample`, `minDegree_zero_add_two_mul_gt_of_counterexample`.
  - Lemma : `not_isNontrivialOneCut_of_counterexample`.
  - Lemma : `minPosDegree_inf_gt_or_eq_bot`.
  - Remark : `not_isNontrivialOneCut_of_counterexample_two`,
    `minPosDegree_inf_gt_or_eq_bot_two`.

## Formalization Notes

In Section 2.1 (`main.tex`, line 340), reducing the main bound at $r = 1$ states that Proposition
`\ref{prop: trivial min degree bound}` (with colours $1$ and $3$ interchanged) gives strict
inequality $\delta(G_2) + \delta(G_3) < n$; Proposition `\ref{prop: trivial min degree bound}`
actually yields the non-strict bound $\delta(G_2) + \delta(G_3) \le n$ (proved in
`forcingMinDegreeBound_one`), which matches the $r = 1$ bound $\frac{2n}{1 + 1} = n$ and can hold
with equality (witnessed on `Fin 4` in `ExtremalTemplates.lean`).
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Bipartite and Double-Counting Identities -/

section Counting

/-- For disjoint vertex finsets `A` and `B`, the number of edges in `G.between A B` equals the sum
over `a ∈ A` of `#(G.neighborFinset a ∩ B)`. -/
theorem card_between_eq_sum_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    #((G.between (A : Set V) (B : Set V)).edgeFinset) = ∑ a ∈ A, #(G.neighborFinset a ∩ B) := by
  have hbip : (G.between (A : Set V) (B : Set V)).IsBipartiteWith (A : Set V) (B : Set V) :=
    SimpleGraph.between_isBipartiteWith (Finset.disjoint_coe.mpr hdisj)
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext b
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.between_adj, Finset.mem_inter,
    Finset.mem_coe]
  constructor
  · rintro ⟨hadj, ⟨_, hb⟩ | ⟨haB, _⟩⟩
    · exact ⟨hadj, hb⟩
    · exact absurd haB (Finset.disjoint_left.mp hdisj ha)
  · rintro ⟨hadj, hb⟩
    exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩

/-- Sum of degrees over a subset `X` equals twice the induced edge count in `X` plus the number
of edges crossing between `X` and `Xᶜ`. -/
theorem sum_degree_eq_twice_induce_add_between {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ∑ x ∈ X, G.degree x =
      2 * #((G.induce (X : Set V)).edgeFinset) +
        #((G.between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset) := by
  have hsplit : ∀ x : {v // v ∈ X}, G.degree x.1 =
      (G.induce (X : Set V)).degree x + #(G.neighborFinset x.1 ∩ Xᶜ) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset x.1 ∩ X) (G.neighborFinset x.1 ∩ Xᶜ) :=
      Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp hy₂).2) (Finset.mem_inter.mp hy₁).2
    have hunion : G.neighborFinset x.1 =
        (G.neighborFinset x.1 ∩ X) ∪ (G.neighborFinset x.1 ∩ Xᶜ) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    have hcard_in :
        #((G.induce (X : Set V)).neighborFinset x) = #(G.neighborFinset x.1 ∩ X) := by
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩
      · intro y hy
        obtain ⟨hy_adj, hy_X⟩ := Finset.mem_inter.mp hy
        exact ⟨⟨y, hy_X⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr ((G.mem_neighborFinset x.1 y).mp hy_adj),
          rfl⟩
    have hx_union : #(G.neighborFinset x.1) =
        #(G.neighborFinset x.1 ∩ X) + #(G.neighborFinset x.1 ∩ Xᶜ) := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    rw [hx_union, hcard_in]
  have hsum_split : ∑ x ∈ X, G.degree x =
      ∑ x ∈ X.attach, (G.induce (X : Set V)).degree ⟨x.1, x.2⟩ +
        ∑ x ∈ X, #(G.neighborFinset x ∩ Xᶜ) := by
    rw [← Finset.sum_attach X (fun x ↦ G.degree x)]
    calc ∑ x ∈ X.attach, G.degree x.1
        = ∑ x ∈ X.attach, ((G.induce (X : Set V)).degree ⟨x.1, x.2⟩ +
            #(G.neighborFinset x.1 ∩ Xᶜ)) := by
          refine Finset.sum_congr rfl fun x _ ↦ hsplit ⟨x.1, x.2⟩
      _ = ∑ x ∈ X.attach, (G.induce (X : Set V)).degree ⟨x.1, x.2⟩ +
            ∑ x ∈ X.attach, #(G.neighborFinset x.1 ∩ Xᶜ) := Finset.sum_add_distrib
      _ = ∑ x ∈ X.attach, (G.induce (X : Set V)).degree ⟨x.1, x.2⟩ +
            ∑ x ∈ X, #(G.neighborFinset x ∩ Xᶜ) := by
          rw [Finset.sum_attach X (fun x ↦ #(G.neighborFinset x ∩ Xᶜ))]
  have hsum_induce :
      ∑ x ∈ X.attach, (G.induce (X : Set V)).degree ⟨x.1, x.2⟩ =
        2 * #((G.induce (X : Set V)).edgeFinset) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (X : Set V))]
    rw [← Finset.univ_eq_attach]
    rfl
  have hsum_bet :
      ∑ x ∈ X, #(G.neighborFinset x ∩ Xᶜ) =
        #((G.between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset) :=
    (card_between_eq_sum_card_inter G (A := X) (B := Xᶜ) disjoint_compl_right).symm
  rw [hsum_split, hsum_induce, hsum_bet]

/-- Double counting of incidences between all vertices `V` and a subset `C`: the sum over `v` of
`#(G.neighborFinset v ∩ C)` equals the sum over `c ∈ C` of `G.degree c`. -/
theorem sum_card_inter_eq_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    ∑ v : V, #(G.neighborFinset v ∩ C) = ∑ c ∈ C, G.degree c := by
  have hleft : ∑ v : V, #(G.neighborFinset v ∩ C) =
      ∑ v : V, ∑ c ∈ C, if G.Adj v c then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_eq_sum_ones]
    have hfilt : G.neighborFinset v ∩ C = C.filter (fun c ↦ G.Adj v c) := by
      ext c
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hfilt, Finset.sum_filter]
  have hright : ∑ c ∈ C, G.degree c = ∑ c ∈ C, ∑ v : V, if G.Adj v c then 1 else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [G.adj_comm]
  rw [hleft, hright, Finset.sum_comm]

/-- Double counting of ordered pairs in `A` and their common neighbours in `B`. -/
theorem sum_offDiag_card_inter_eq_sum_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ p ∈ A.offDiag, #((G.neighborFinset p.1 ∩ G.neighborFinset p.2) ∩ B) =
      ∑ b ∈ B, #(G.neighborFinset b ∩ A) * (#(G.neighborFinset b ∩ A) - 1) := by
  have hleft :
      ∑ p ∈ A.offDiag, #((G.neighborFinset p.1 ∩ G.neighborFinset p.2) ∩ B) =
        ∑ p ∈ A.offDiag, ∑ b ∈ B, if G.Adj b p.1 ∧ G.Adj b p.2 then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_eq_sum_ones]
    have hfilt :
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2) ∩ B =
          B.filter (fun b ↦ G.Adj b p.1 ∧ G.Adj b p.2) := by
      ext b
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm, and_left_comm]
    rw [hfilt, Finset.sum_filter]
  rw [hleft, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfilt₂ :
      A.offDiag.filter (fun p ↦ G.Adj b p.1 ∧ G.Adj b p.2) =
        (G.neighborFinset b ∩ A).offDiag := by
    ext ⟨a₁, a₂⟩
    simp [Finset.mem_offDiag, SimpleGraph.mem_neighborFinset, and_assoc, and_left_comm, and_comm]
  rw [← Finset.sum_filter, hfilt₂, ← Finset.card_eq_sum_ones, Finset.offDiag_card,
    Nat.mul_sub_one]

end Counting

/-! ### 2. Shortest Odd Cycle Parametrization over `ZMod m` -/

section ShortestOddCycle

private def cycleArcWalk {W : Type*} {H : SimpleGraph W} {m : ℕ} {c : ZMod m → W}
    (hc : ∀ i : ZMod m, H.Adj (c i) (c (i + 1))) (i : ZMod m) :
    ∀ k : ℕ, H.Walk (c i) (c (i + k))
  | 0 => (Walk.nil : H.Walk (c i) (c i)).copy rfl (by simp)
  | k + 1 =>
      ((cycleArcWalk hc i k).append
        (Walk.cons (hc (i + k)) Walk.nil)).copy rfl (by push_cast; ring_nf)

private lemma length_cycleArcWalk {W : Type*} {H : SimpleGraph W} {m : ℕ} {c : ZMod m → W}
    (hc : ∀ i : ZMod m, H.Adj (c i) (c (i + 1))) (i : ZMod m) :
    ∀ k : ℕ, (cycleArcWalk hc i k).length = k
  | 0 => by simp [cycleArcWalk]
  | k + 1 => by simp [cycleArcWalk, length_cycleArcWalk hc i k]

/-- Every finite non-bipartite triangle-free simple graph `H` contains a shortest odd cycle of
length `m = H.oddGirth` (`5 ≤ m`, `Odd m`, `m ≤ Fintype.card W`) parametrized injectively by
`c : ZMod m → W`, such that every vertex `v : W` is adjacent in `H` to at most two vertices of `c`,
and any two distinct cycle neighbours of `v` lie at index distance `2` in `ZMod m`. -/
theorem exists_min_odd_cycle_zmod {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hnbip : ¬ H.IsBipartite) (htri : H.CliqueFree 3) :
    ∃ (m : ℕ) (_ : NeZero m) (c : ZMod m → W),
      5 ≤ m ∧ Odd m ∧ m ≤ Fintype.card W ∧
      Function.Injective c ∧
      (∀ i : ZMod m, H.Adj (c i) (c (i + 1))) ∧
      (∀ (v : W) {i j : ZMod m}, i ≠ j → H.Adj v (c i) → H.Adj v (c j) →
        j = i + 2 ∨ i = j + 2) ∧
      (∀ v : W, #(Finset.univ.filter fun i : ZMod m ↦ H.Adj v (c i)) ≤ 2) := by
  obtain ⟨a, w, hcyc, hodd_w, hm_eq⟩ := H.exists_oddGirth_eq_length hnbip
  set m := H.oddGirth
  have h5_enat : (5 : ℕ∞) ≤ H.eoddGirth := H.cliqueFree_three_iff_five_le_eoddGirth.mp htri
  have hm_enat : (m : ℕ∞) = H.eoddGirth := H.natCast_oddGirth_eq_eoddGirth hnbip
  have h5 : 5 ≤ m := ENat.natCast_le_natCast.mp (hm_enat.symm ▸ h5_enat)
  have hodd : Odd m := H.odd_oddGirth hnbip
  have hm_le : m ≤ Fintype.card W := H.oddGirth_le_card hnbip
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hlen : w.length = m := hm_eq.symm
  let c : ZMod m → W := fun i ↦ w.getVert i.val
  have hc_inj : Function.Injective c := by
    intro i j hij
    have hi : i.val ≤ w.length - 1 := by
      have := i.val_lt
      omega
    have hj : j.val ≤ w.length - 1 := by
      have := j.val_lt
      omega
    exact ZMod.val_injective m (hcyc.getVert_injOn' hi hj hij)
  have hc_adj : ∀ i : ZMod m, H.Adj (c i) (c (i + 1)) := by
    intro i
    have hi_lt : i.val < w.length := by
      rw [hlen]
      exact i.val_lt
    by_cases hlast : i.val + 1 < m
    · have hval : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlast]
      simpa [c, hval] using w.adj_getVert_succ hi_lt
    · have hval_eq : i.val + 1 = m := by
        have := i.val_lt
        omega
      have hi1_zero : i + 1 = 0 := by
        apply ZMod.val_injective m
        rw [ZMod.val_add, ZMod.val_one, hval_eq, Nat.mod_self, ZMod.val_zero]
      have hwm : w.getVert m = w.getVert 0 := by
        rw [← hlen, w.getVert_length, Walk.getVert_zero]
      have hadj_end : H.Adj (w.getVert i.val) (w.getVert 0) := by
        have hstep := w.adj_getVert_succ hi_lt
        rwa [hval_eq, hwm] at hstep
      simpa [c, hi1_zero] using hadj_end
  have hdist : ∀ (v : W) {i j : ZMod m}, i ≠ j → H.Adj v (c i) → H.Adj v (c j) →
      j = i + 2 ∨ i = j + 2 := by
    intro v i j hij hvi hvj
    let d : ℕ := (j - i).val
    have hd_lt : d < m := (j - i).val_lt
    have hd_pos : 0 < d := by
      refine Nat.pos_of_ne_zero fun hd0 ↦ hij ?_
      have hji0 : j - i = 0 := ZMod.val_injective m (by simpa [d, ZMod.val_zero] using hd0)
      exact (sub_eq_zero.mp hji0).symm
    have hij_add : i + (d : ZMod m) = j := by
      simp [d]
    have hji_add : j + ((m - d : ℕ) : ZMod m) = i := by
      have hcast : ((m - d : ℕ) : ZMod m) = -(d : ZMod m) := by
        rw [Nat.cast_sub (le_of_lt hd_lt), ZMod.natCast_self, zero_sub]
      rw [hcast, ← hij_add]
      ring
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · have hmd_odd : Odd (m - d) := by
        obtain ⟨km, hkm⟩ := hodd
        obtain ⟨kd, hkd⟩ := hd_even
        refine ⟨km - kd, ?_⟩
        omega
      let arc := (cycleArcWalk hc_adj j (m - d)).copy rfl (congrArg c hji_add)
      let closed : H.Walk (c j) (c j) :=
        arc.append (Walk.cons hvi.symm (Walk.cons hvj Walk.nil))
      have hclosed_len : closed.length = (m - d) + 2 := by
        simp [closed, arc, length_cycleArcWalk]
      have hclosed_odd : Odd closed.length := by
        rw [hclosed_len]
        obtain ⟨t, ht⟩ := hmd_odd
        exact ⟨t + 1, by omega⟩
      have hm_le_closed : m ≤ closed.length := closed.oddGirth_le_length_of_odd hclosed_odd
      have hd_le2 : d ≤ 2 := by omega
      obtain ⟨kd, hkd⟩ := hd_even
      have hd_eq2 : d = 2 := by omega
      left
      calc j = i + (d : ZMod m) := hij_add.symm
        _ = i + 2 := by rw [hd_eq2]; norm_num
    · let arc := (cycleArcWalk hc_adj i d).copy rfl (congrArg c hij_add)
      let closed : H.Walk (c i) (c i) :=
        arc.append (Walk.cons hvj.symm (Walk.cons hvi Walk.nil))
      have hclosed_len : closed.length = d + 2 := by
        simp [closed, arc, length_cycleArcWalk]
      have hclosed_odd : Odd closed.length := by
        rw [hclosed_len]
        obtain ⟨t, ht⟩ := hd_odd
        exact ⟨t + 1, by omega⟩
      have hm_le_closed : m ≤ closed.length := closed.oddGirth_le_length_of_odd hclosed_odd
      have hd_ne_m1 : d ≠ m - 1 := by
        intro hdeq
        obtain ⟨km, hkm⟩ := hodd
        obtain ⟨kd, hkd⟩ := hd_odd
        omega
      have hd_eq : d = m - 2 := by omega
      right
      have hmd2 : m - d = 2 := by omega
      calc i = j + ((m - d : ℕ) : ZMod m) := hji_add.symm
        _ = j + 2 := by rw [hmd2]; norm_num
  have hcard_le2 : ∀ v : W, #(Finset.univ.filter fun i : ZMod m ↦ H.Adj v (c i)) ≤ 2 := by
    intro v
    by_contra hgt
    push Not at hgt
    obtain ⟨s, hs_sub, hs_card⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.filter fun i : ZMod m ↦ H.Adj v (c i)) hgt
    rw [Finset.card_eq_three] at hs_card
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := hs_card
    have hi₁ : H.Adj v (c i₁) :=
      (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hi₂ : H.Adj v (c i₂) :=
      (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hi₃ : H.Adj v (c i₃) :=
      (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hsix_ne : (6 : ZMod m) ≠ 0 := by
      intro h6
      have hdvd : m ∣ 6 := (ZMod.natCast_eq_zero_iff 6 m).mp (by exact_mod_cast h6)
      have hle6 : m ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      obtain ⟨k, hk⟩ := hodd
      have hm5 : m = 5 := by omega
      rw [hm5] at hdvd
      exact absurd hdvd (by decide)
    rcases hdist v h12 hi₁ hi₂ with h12_eq | h21_eq
    · rcases hdist v h13 hi₁ hi₃ with h13_eq | h31_eq
      · exact h23 (h12_eq.trans h13_eq.symm)
      · rcases hdist v h23 hi₂ hi₃ with h23_eq | h32_eq
        · apply hsix_ne
          have hrel : ((i₁ + 2 + 2 + 2 : ZMod m) - i₁) = 0 := by
            refine sub_eq_zero.mpr ?_
            calc (i₁ + 2 + 2) + 2 = (i₂ + 2) + 2 := by rw [h12_eq]
              _ = i₃ + 2 := by rw [h23_eq]
              _ = i₁ := h31_eq.symm
          have h6 : (6 : ZMod m) = (i₁ + 2 + 2 + 2 : ZMod m) - i₁ := by ring
          exact h6.trans hrel
        · exact h13 (add_right_cancel (h12_eq.symm.trans h32_eq))
    · rcases hdist v h23 hi₂ hi₃ with h23_eq | h32_eq
      · exact h13 (h21_eq.trans h23_eq.symm)
      · rcases hdist v h13 hi₁ hi₃ with h13_eq | h31_eq
        · apply hsix_ne
          have hrel : ((i₂ + 2 + 2 + 2 : ZMod m) - i₂) = 0 := by
            refine sub_eq_zero.mpr ?_
            calc (i₂ + 2 + 2) + 2 = (i₁ + 2) + 2 := by rw [h21_eq]
              _ = i₃ + 2 := by rw [h13_eq]
              _ = i₂ := h32_eq.symm
          have h6 : (6 : ZMod m) = (i₂ + 2 + 2 + 2 : ZMod m) - i₂ := by ring
          exact h6.trans hrel
        · exact h12 (h31_eq.trans h32_eq.symm)
  exact ⟨m, inferInstance, c, h5, hodd, hm_le, hc_inj, hc_adj, hdist, hcard_le2⟩

end ShortestOddCycle

/-! ### 3. Trivial Degree Bound and Base Case `r = 1` -/

namespace ColouringTemplate

/-- If $\delta(G_3) > 0$ and $\delta(G_1) + \Delta(G_2) > |V|$, then `G` contains a rainbow
triangle. -/
theorem containsRainbowTriangle_of_minDegree_add_maxDegree_gt {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (h3 : 0 < (G 2).minDegree)
    (h12 : Fintype.card V < (G 0).minDegree + (G 1).maxDegree) :
    G.ContainsRainbowTriangle := by
  classical
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [minDegree_of_subsingleton] at h3
    exact Nat.not_lt_zero 0 h3
  obtain ⟨v, hv_eq⟩ := (G 1).exists_maximal_degree_vertex
  have hv3_pos : 0 < (G 2).degree v := lt_of_lt_of_le h3 ((G 2).minDegree_le_degree v)
  obtain ⟨v', hv'⟩ := ((G 2).degree_pos_iff_exists_adj v).mp hv3_pos
  have hcard : Fintype.card V <
      #((G 1).neighborFinset v) + #((G 0).neighborFinset v') := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      ← hv_eq, add_comm]
    exact lt_of_lt_of_le h12 (Nat.add_le_add_right ((G 0).minDegree_le_degree v') _)
  have hnotdisj : ¬ Disjoint ((G 1).neighborFinset v) ((G 0).neighborFinset v') := by
    intro hdisj
    have hle := Finset.card_le_univ ((G 1).neighborFinset v ∪ (G 0).neighborFinset v')
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  obtain ⟨v'', hv''⟩ := Finset.not_disjoint_iff.mp hnotdisj
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hv''
  exact (containsRainbowTriangle_three_iff G).mpr ⟨v', v'', v, hv''.2, hv''.1.symm, hv'.symm⟩

/-- In any Gallai `3`-colouring template with $\delta(G_3) > 0$, we have
$\delta(G_1) + \Delta(G_2) \le |V|$. -/
theorem minDegree_add_maxDegree_le_of_isGallai {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) (h3 : 0 < (G 2).minDegree) :
    (G 0).minDegree + (G 1).maxDegree ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  exact ((isGallai_iff G).mp hG) (containsRainbowTriangle_of_minDegree_add_maxDegree_gt G h3 hlt)

/-- If `G` is a Gallai `3`-colouring template with $r > 0$, $\delta(G_1) > (1 - 1/r)|V|$, and
$\delta(G_3) > 0$, then $\Delta(G_2) < |V| / r$. -/
theorem maxDegree_lt_div_of_isGallai {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 0 < r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h3 : 0 < (G 2).minDegree) :
    ((G 1).maxDegree : ℝ) < (Fintype.card V : ℝ) / r := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum : ((G 0).minDegree : ℝ) + (G 1).maxDegree ≤ Fintype.card V := by
    exact_mod_cast minDegree_add_maxDegree_le_of_isGallai G hG h3
  have hmul : (r : ℝ) * ((G 1).maxDegree : ℝ) < Fintype.card V := by
    have hdiv : (1 - (1 : ℝ) / r) * Fintype.card V =
        (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / r := by ring
    have hlt : ((G 1).maxDegree : ℝ) < (Fintype.card V : ℝ) / r := by linarith
    exact (lt_div_iff₀' hr0).mp hlt
  exact (lt_div_iff₀' hr0).mpr hmul

/-- If `G` is a Gallai `3`-colouring template with $r > 0$, $\delta(G_1) > (1 - 1/r)|V|$, and
$\delta(G_3) > 0$, then $\min(\delta(G_2), \delta(G_3)) < |V| / r$. -/
theorem min_minDegree_lt_div_of_isGallai {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 0 < r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h3 : 0 < (G 2).minDegree) :
    ((min (G 1).minDegree (G 2).minDegree : ℕ) : ℝ) < (Fintype.card V : ℝ) / r := by
  have hlt : ((G 1).minDegree : ℝ) < (Fintype.card V : ℝ) / r := by
    have hm : ((G 1).minDegree : ℝ) ≤ (G 1).maxDegree := by
      exact_mod_cast (G 1).minDegree_le_maxDegree
    exact lt_of_le_of_lt hm (maxDegree_lt_div_of_isGallai G hG hr h1 h3)
  have hmin : ((min (G 1).minDegree (G 2).minDegree : ℕ) : ℝ) ≤ (G 1).minDegree := by
    exact_mod_cast min_le_left _ _
  exact lt_of_le_of_lt hmin hlt

end ColouringTemplate

/-- Base case $r = 1$ of `ForcingMinDegreeBound`, proved by interchanging colours `1` and `3` in
`ColouringTemplate.minDegree_add_maxDegree_le_of_isGallai`. -/
theorem forcingMinDegreeBound_one : ForcingMinDegreeBound.{u} 1 := by
  rw [forcingMinDegreeBound_iff]
  intro _ V _ G _ _ _ hG h1 _ _
  have hpos1 : 0 < (G 0).minDegree := by
    have hcast : (0 : ℝ) < ((G 0).minDegree : ℝ) := by
      calc (0 : ℝ) = (1 - (1 : ℝ) / (1 : ℕ)) * Fintype.card V := by ring
        _ < (G 0).minDegree := h1
    exact_mod_cast hcast
  have hsum : (G.swap13 0).minDegree + (G.swap13 1).maxDegree ≤ Fintype.card V :=
    ColouringTemplate.minDegree_add_maxDegree_le_of_isGallai G.swap13 hG.swap13
      (by simpa using hpos1)
  simp only [ColouringTemplate.swap13_zero, ColouringTemplate.swap13_one] at hsum
  have hle : (G 2).minDegree + (G 1).minDegree ≤ Fintype.card V :=
    le_trans (Nat.add_le_add_left (G 1).minDegree_le_maxDegree _) hsum
  have hcast : ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ Fintype.card V := by
    have hcomm : (G 1).minDegree + (G 2).minDegree ≤ Fintype.card V := by omega
    exact_mod_cast hcomm
  norm_num
  linarith

/-! ### 4. Counterexample Degree Bounds, One-Cuts, and Bi-Chromatic Intersections -/

section CounterexampleInfrastructure

/-- A finite simple graph with strictly positive `minDegree` has at least two vertices. -/
theorem two_le_card_of_minDegree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpos : 0 < G.minDegree) :
    2 ≤ Fintype.card V := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [minDegree_of_subsingleton] at hpos
    omega
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hv_lt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-- In a Gallai `3`-colouring template with $r \ge 2$, $\delta(G_1) > (1 - 1/r)|V|$,
$\delta(G_2), \delta(G_3) > 0$, and $\delta(G_2) + \delta(G_3) > 2|V|/(r + 1)$, both
$\delta(G_2)$ and $\delta(G_3)$ strictly exceed $\frac{r - 1}{r(r + 1)}|V|$. -/
theorem minDegree_gt_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 2 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 1).minDegree ∧
      ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 2).minDegree := by
  have hr_pos : 0 < r := by omega
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hmax1 : ((G 1).maxDegree : ℝ) < (Fintype.card V : ℝ) / r :=
    ColouringTemplate.maxDegree_lt_div_of_isGallai G hG hr_pos h1 h3_pos
  have hmax2 : ((G 2).maxDegree : ℝ) < (Fintype.card V : ℝ) / r := by
    have := ColouringTemplate.maxDegree_lt_div_of_isGallai G.swap23 hG.swap23 hr_pos
      (by simpa using h1) (by simpa using h2_pos)
    simpa using this
  have hmin_le1 : ((G 1).minDegree : ℝ) ≤ (G 1).maxDegree := by
    exact_mod_cast (G 1).minDegree_le_maxDegree
  have hmin_le2 : ((G 2).minDegree : ℝ) ≤ (G 2).maxDegree := by
    exact_mod_cast (G 2).minDegree_le_maxDegree
  have halg :
      2 * (Fintype.card V : ℝ) / (r + 1) - (Fintype.card V : ℝ) / r =
        ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V := by
    field_simp
    ring
  exact ⟨by linarith, by linarith⟩

/-- For $r \ge 3$, any Gallai counterexample satisfies
$|V| < \delta(G_1) + 2\delta(G_2)$ and $|V| < \delta(G_1) + 2\delta(G_3)$. -/
theorem minDegree_zero_add_two_mul_gt_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    Fintype.card V < (G 0).minDegree + 2 * (G 1).minDegree ∧
      Fintype.card V < (G 0).minDegree + 2 * (G 2).minDegree := by
  obtain ⟨hd1, hd2⟩ :=
    minDegree_gt_of_counterexample G hG (by omega) h1 h2_pos h3_pos h23
  have hN : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
  have hN_pos : (0 : ℝ) < Fintype.card V := by positivity
  have hr0 : (0 : ℝ) < r := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hge1 :
      (Fintype.card V : ℝ) ≤
        (1 - (1 : ℝ) / r) * Fintype.card V +
          2 * (((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) := by
    have hident :
        (1 - (1 : ℝ) / r) * Fintype.card V +
          2 * (((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) - Fintype.card V =
          ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V := by
      field_simp
      ring
    have hnonneg : (0 : ℝ) ≤ ((r : ℝ) - 3) / (r * (r + 1)) * Fintype.card V :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_of_lt hN_pos)
    linarith
  have hlt1 : (Fintype.card V : ℝ) < ((G 0).minDegree + 2 * (G 1).minDegree : ℕ) := by
    push_cast
    linarith
  have hlt2 : (Fintype.card V : ℝ) < ((G 0).minDegree + 2 * (G 2).minDegree : ℕ) := by
    push_cast
    linarith
  exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩

/-- Degree of a vertex in `(G.induce A) i` agrees with its degree in `(G i).induce A`. -/
@[simp]
lemma ColouringTemplate.degree_induce {V : Type u} {r : ℕ} (G : ColouringTemplate V r)
    (A : Set V) [Fintype A] (i : Fin r) [DecidableRel (G i).Adj] (x : A) :
    ((G.induce A) i).degree x = ((G i).induce A).degree x := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset]

private lemma induce_degree_eq_of_no_cross {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B : Set V}
    (hcompl : IsCompl A B) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) [Fintype A] (x : A) :
    (H.induce A).degree x = H.degree x.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwA : w ∈ A := by
      rcases (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top w : w ∈ A ∨ w ∈ B) with hA | hB
      · exact hA
      · exact False.elim (hno x.1 x.2 w hB hw)
    exact ⟨⟨w, hwA⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩

private lemma induce_degree_add_compl_ge {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B : Set V}
    (hcompl : IsCompl A B) [Fintype A] [Fintype B] (x : A) :
    H.degree x.1 ≤ (H.induce A).degree x + Fintype.card B := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let sA : Finset V := Set.toFinset A
  let sB : Finset V := Set.toFinset B
  have hsub : H.neighborFinset x.1 ⊆ (H.neighborFinset x.1 ∩ sA) ∪ sB := by
    intro w hw
    rcases (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top w : w ∈ A ∨ w ∈ B) with hA | hB
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr
        ⟨hw, Set.mem_toFinset.mpr hA⟩))
    · exact Finset.mem_union.mpr (Or.inr (Set.mem_toFinset.mpr hB))
  have hcard_in : #(H.neighborFinset x.1 ∩ sA) = #((H.induce A).neighborFinset x) := by
    refine Finset.card_bij (fun w hw ↦ ⟨w, Set.mem_toFinset.mp (Finset.mem_inter.mp hw).2⟩)
      ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact (SimpleGraph.mem_neighborFinset H x.1 w).mp (Finset.mem_inter.mp hw).1
    · intro y hy
      refine ⟨y.1, Finset.mem_inter.mpr ⟨?_, Set.mem_toFinset.mpr y.2⟩,
        Subtype.ext rfl⟩
      exact (SimpleGraph.mem_neighborFinset H x.1 y.1).mpr
        ((SimpleGraph.mem_neighborFinset _ x y).mp hy)
  have hsB_card : #sB = Fintype.card B := Set.toFinset_card B
  calc #(H.neighborFinset x.1)
      ≤ #((H.neighborFinset x.1 ∩ sA) ∪ sB) := Finset.card_le_card hsub
    _ ≤ #(H.neighborFinset x.1 ∩ sA) + #sB := Finset.card_union_le _ _
    _ = #((H.induce A).neighborFinset x) + Fintype.card B := by rw [hcard_in, hsB_card]

private lemma part_ceil_ineq_of_oneCut {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 2 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} [Fintype A] (hcut : G.IsNontrivialOneCut A B) :
    let α : ℝ := ((r : ℝ) + 1) * Fintype.card A / Fintype.card V
    1 < α ∧ α * r < ((r : ℝ) + 1) * ((Nat.ceil α : ℝ) - 1) := by
  classical
  obtain ⟨hone, hAne, hBne⟩ := (ColouringTemplate.isNontrivialOneCut_iff G A B).mp hcut
  obtain ⟨hcompl, hno1, hno2⟩ := (ColouringTemplate.isOneCut_iff G A B).mp hone
  have : Nonempty A := hAne.to_subtype
  have : Nonempty B := hBne.to_subtype
  have hN_eq : Fintype.card A + Fintype.card B = Fintype.card V := by
    have hdisj : Disjoint (Set.toFinset A) (Set.toFinset B) :=
      Set.disjoint_toFinset.mpr hcompl.disjoint
    have huniv : Set.toFinset A ∪ Set.toFinset B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      exact Set.eq_univ_iff_forall.mp hcompl.sup_eq_top x
    calc Fintype.card A + Fintype.card B
        = #(Set.toFinset A) + #(Set.toFinset B) := by
          rw [Set.toFinset_card, Set.toFinset_card]
      _ = #(Set.toFinset A ∪ Set.toFinset B) := (Finset.card_union_of_disjoint hdisj).symm
      _ = Fintype.card V := by rw [huniv, Finset.card_univ]
  have hA_pos : 0 < Fintype.card A := Fintype.card_pos
  have hB_pos : 0 < Fintype.card B := Fintype.card_pos
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set α : ℝ := ((r : ℝ) + 1) * Fintype.card A / Fintype.card V
  have hminA1 : (G 1).minDegree ≤ ((G.induce A) 1).minDegree := by
    obtain ⟨x, hx⟩ := ((G.induce A) 1).exists_minimal_degree_vertex
    rw [hx, ColouringTemplate.degree_induce, induce_degree_eq_of_no_cross (G 1) hcompl hno1 x]
    exact (G 1).minDegree_le_degree x.1
  have hminA2 : (G 2).minDegree ≤ ((G.induce A) 2).minDegree := by
    obtain ⟨x, hx⟩ := ((G.induce A) 2).exists_minimal_degree_vertex
    rw [hx, ColouringTemplate.degree_induce, induce_degree_eq_of_no_cross (G 2) hcompl hno2 x]
    exact (G 2).minDegree_le_degree x.1
  have hcardA_gt : (G 1).minDegree < Fintype.card A ∧ (G 2).minDegree < Fintype.card A := by
    let x₀ : A := Classical.arbitrary A
    have hlt1 : ((G.induce A) 1).degree x₀ < Fintype.card A :=
      ((G.induce A) 1).degree_lt_card_verts x₀
    have hlt2 : ((G.induce A) 2).degree x₀ < Fintype.card A :=
      ((G.induce A) 2).degree_lt_card_verts x₀
    have hle1 := le_trans hminA1 (((G.induce A) 1).minDegree_le_degree x₀)
    have hle2 := le_trans hminA2 (((G.induce A) 2).minDegree_le_degree x₀)
    exact ⟨lt_of_le_of_lt hle1 hlt1, lt_of_le_of_lt hle2 hlt2⟩
  have hcardB_gt : (G 1).minDegree < Fintype.card B ∧ (G 2).minDegree < Fintype.card B := by
    let y₀ : B := Classical.arbitrary B
    have hno1' : ∀ b ∈ B, ∀ a ∈ A, ¬ (G 1).Adj b a := fun b hb a ha h ↦ hno1 a ha b hb h.symm
    have hno2' : ∀ b ∈ B, ∀ a ∈ A, ¬ (G 2).Adj b a := fun b hb a ha h ↦ hno2 a ha b hb h.symm
    have hlt1 : ((G 1).induce B).degree y₀ < Fintype.card B :=
      ((G 1).induce B).degree_lt_card_verts y₀
    have hlt2 : ((G 2).induce B).degree y₀ < Fintype.card B :=
      ((G 2).induce B).degree_lt_card_verts y₀
    rw [induce_degree_eq_of_no_cross (G 1) hcompl.symm hno1' y₀] at hlt1
    rw [induce_degree_eq_of_no_cross (G 2) hcompl.symm hno2' y₀] at hlt2
    exact ⟨lt_of_le_of_lt ((G 1).minDegree_le_degree y₀.1) hlt1,
      lt_of_le_of_lt ((G 2).minDegree_le_degree y₀.1) hlt2⟩
  have hα_gt1 : 1 < α := by
    have h2A : 2 * (Fintype.card V : ℝ) / (r + 1) < 2 * (Fintype.card A : ℝ) := by
      have hcast1 : ((G 1).minDegree : ℝ) < Fintype.card A := by exact_mod_cast hcardA_gt.1
      have hcast2 : ((G 2).minDegree : ℝ) < Fintype.card A := by exact_mod_cast hcardA_gt.2
      linarith
    have hN_lt : (Fintype.card V : ℝ) < ((r : ℝ) + 1) * Fintype.card A := by
      have := (div_lt_iff₀ hr1).mp h2A
      linarith
    exact (one_lt_div hN_pos).mpr hN_lt
  have hα_lt_r : α < r := by
    have h2B : 2 * (Fintype.card V : ℝ) / (r + 1) < 2 * (Fintype.card B : ℝ) := by
      have hcast1 : ((G 1).minDegree : ℝ) < Fintype.card B := by exact_mod_cast hcardB_gt.1
      have hcast2 : ((G 2).minDegree : ℝ) < Fintype.card B := by exact_mod_cast hcardB_gt.2
      linarith
    have hN_ltB : (Fintype.card V : ℝ) < ((r : ℝ) + 1) * Fintype.card B := by
      have := (div_lt_iff₀ hr1).mp h2B
      linarith
    have hAB_real : (Fintype.card A : ℝ) + Fintype.card B = Fintype.card V := by
      exact_mod_cast hN_eq
    have hnum : ((r : ℝ) + 1) * Fintype.card A < (r : ℝ) * Fintype.card V := by nlinarith
    exact (div_lt_iff₀ hN_pos).mpr hnum
  refine ⟨hα_gt1, ?_⟩
  by_contra hge
  push Not at hge
  set c := Nat.ceil α
  have hc_ge2 : 2 ≤ c := by
    have h1lt : (1 : ℕ) < c := Nat.lt_ceil.mpr (by simpa using hα_gt1)
    omega
  have hc_le_r : c ≤ r := Nat.ceil_le.mpr (le_of_lt hα_lt_r)
  set r' := c - 1
  have hr'_ge1 : 1 ≤ r' := by omega
  have hr'_lt_r : r' < r := by omega
  have hr'_real : (r' : ℝ) = (c : ℝ) - 1 := by
    have h1c : 1 ≤ c := by omega
    simpa [r'] using (Nat.cast_sub h1c : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - (1 : ℕ))
  have hr'_pos : (0 : ℝ) < r' := Nat.cast_pos.mpr hr'_ge1
  have hminA0 : (1 - (1 : ℝ) / r') * Fintype.card A < ((G.induce A) 0).minDegree := by
    obtain ⟨x, hx⟩ := ((G.induce A) 0).exists_minimal_degree_vertex
    rw [hx]
    have hdeg_ge :
        ((G 0).degree x.1 : ℝ) - Fintype.card B ≤ ((G.induce A) 0).degree x := by
      have hnat := induce_degree_add_compl_ge (G 0) hcompl x
      rw [← ColouringTemplate.degree_induce] at hnat
      have hcast : ((G 0).degree x.1 : ℝ) ≤ ((G.induce A) 0).degree x + Fintype.card B := by
        exact_mod_cast hnat
      linarith
    have hdeg0 : ((G 0).minDegree : ℝ) ≤ (G 0).degree x.1 := by
      exact_mod_cast (G 0).minDegree_le_degree x.1
    have hAB_real : (Fintype.card A : ℝ) + Fintype.card B = Fintype.card V := by
      exact_mod_cast hN_eq
    have hkey : ((r : ℝ) + 1) * r' ≤ α * r := by
      rwa [hr'_real]
    have hstep :
        (1 - (1 : ℝ) / r') * Fintype.card A ≤
          (1 - (1 : ℝ) / r) * Fintype.card V - Fintype.card B := by
      have hmul_key :
          ((r : ℝ) + 1) * r' * Fintype.card V ≤ ((r : ℝ) + 1) * Fintype.card A * r := by
        have hα_def : α * Fintype.card V = ((r : ℝ) + 1) * Fintype.card A :=
          div_mul_cancel₀ _ (ne_of_gt hN_pos)
        calc ((r : ℝ) + 1) * r' * Fintype.card V
            ≤ (α * r) * Fintype.card V :=
              mul_le_mul_of_nonneg_right hkey (le_of_lt hN_pos)
          _ = (α * Fintype.card V) * r := by ring
          _ = ((r : ℝ) + 1) * Fintype.card A * r := by rw [hα_def]
      have hNv : (r' : ℝ) * Fintype.card V ≤ (r : ℝ) * Fintype.card A := by
        nlinarith
      have hdiff :
          ((1 - (1 : ℝ) / r) * Fintype.card V - Fintype.card B) -
            (1 - (1 : ℝ) / r') * Fintype.card A =
            ((r : ℝ) * Fintype.card A - (r' : ℝ) * Fintype.card V) / (r * r') := by
        rw [← hAB_real]
        field_simp
        ring
      have hnonneg : (0 : ℝ) ≤
          ((r : ℝ) * Fintype.card A - (r' : ℝ) * Fintype.card V) / (r * r') :=
        div_nonneg (by linarith) (by positivity)
      linarith
    linarith
  have hbound := (forcingMinDegreeBound_iff r').mp (hIH r' hr'_ge1 hr'_lt_r) hr'_ge1
    (G.induce A) (hG.induce A) hminA0 (lt_of_lt_of_le h2_pos hminA1)
    (lt_of_lt_of_le h3_pos hminA2)
  have hc_eq : (r' : ℝ) + 1 = c := by
    rw [hr'_real]
    ring
  have hα_le_c : α ≤ c := Nat.le_ceil α
  have hα_pos : 0 < α := by linarith
  have hc_pos : (0 : ℝ) < c := lt_of_lt_of_le hα_pos hα_le_c
  have h2A_le : 2 * (Fintype.card A : ℝ) / (r' + 1) ≤ 2 * (Fintype.card V : ℝ) / (r + 1) := by
    rw [hc_eq]
    have hdiv_le : 2 * (Fintype.card A : ℝ) / c ≤ 2 * (Fintype.card A : ℝ) / α :=
      div_le_div_of_nonneg_left (by positivity) hα_pos hα_le_c
    have hdiv_eq : 2 * (Fintype.card A : ℝ) / α = 2 * (Fintype.card V : ℝ) / (r + 1) := by
      have hcardA_ne : (Fintype.card A : ℝ) ≠ 0 := by positivity
      dsimp [α]
      field_simp
    linarith
  have hmin1_real : ((G 1).minDegree : ℝ) ≤ ((G.induce A) 1).minDegree := by
    exact_mod_cast hminA1
  have hmin2_real : ((G 2).minDegree : ℝ) ≤ ((G.induce A) 2).minDegree := by
    exact_mod_cast hminA2
  linarith

/-- If `ForcingMinDegreeBound r'` holds for all `1 ≤ r' < r` (with `2 ≤ r`), then no Gallai
counterexample at parameter `r` can admit a non-trivial $1$-cut. -/
theorem not_isNontrivialOneCut_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 2 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcut : G.IsNontrivialOneCut A B) : False := by
  classical
  obtain ⟨hone, _, _⟩ := (ColouringTemplate.isNontrivialOneCut_iff G A B).mp hcut
  obtain ⟨hcompl, _, _⟩ := (ColouringTemplate.isOneCut_iff G A B).mp hone
  obtain ⟨hα_gt1, hα_ineq⟩ :=
    part_ceil_ineq_of_oneCut G hG hr hIH h1 h2_pos h3_pos h23 hcut
  have hcut_symm : G.IsNontrivialOneCut B A :=
    (ColouringTemplate.isNontrivialOneCut_comm G A B).mp hcut
  obtain ⟨hβ_gt1, hβ_ineq⟩ :=
    part_ceil_ineq_of_oneCut G hG hr hIH h1 h2_pos h3_pos h23 hcut_symm
  set α : ℝ := ((r : ℝ) + 1) * Fintype.card A / Fintype.card V
  set β : ℝ := ((r : ℝ) + 1) * Fintype.card B / Fintype.card V
  have hN_eq : Fintype.card A + Fintype.card B = Fintype.card V := by
    have hdisj : Disjoint (Set.toFinset A) (Set.toFinset B) :=
      Set.disjoint_toFinset.mpr hcompl.disjoint
    have huniv : Set.toFinset A ∪ Set.toFinset B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      exact Set.eq_univ_iff_forall.mp hcompl.sup_eq_top x
    calc Fintype.card A + Fintype.card B
        = #(Set.toFinset A) + #(Set.toFinset B) := by
          rw [Set.toFinset_card, Set.toFinset_card]
      _ = #(Set.toFinset A ∪ Set.toFinset B) := (Finset.card_union_of_disjoint hdisj).symm
      _ = Fintype.card V := by rw [huniv, Finset.card_univ]
  have hN_ge2 : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_αβ : α + β = (r : ℝ) + 1 := by
    have hAB_real : (Fintype.card A : ℝ) + Fintype.card B = Fintype.card V := by
      exact_mod_cast hN_eq
    calc α + β
        = ((r : ℝ) + 1) * ((Fintype.card A : ℝ) + Fintype.card B) / Fintype.card V := by ring
      _ = ((r : ℝ) + 1) * Fintype.card V / Fintype.card V := by rw [hAB_real]
      _ = (r : ℝ) + 1 := mul_div_cancel_right₀ _ hN_ne
  have hceil_α : (Nat.ceil α : ℝ) < α + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceil_β : (Nat.ceil β : ℝ) < β + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceil_sum_lt : (Nat.ceil α + Nat.ceil β : ℕ) < r + 3 := by
    have hreal : ((Nat.ceil α + Nat.ceil β : ℕ) : ℝ) < ((r + 3 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  have hceil_sum_le : Nat.ceil α + Nat.ceil β ≤ r + 2 := by omega
  have hceil_real_le : (Nat.ceil α : ℝ) + Nat.ceil β - 2 ≤ r := by
    have hcast : ((Nat.ceil α + Nat.ceil β : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by
      exact_mod_cast hceil_sum_le
    push_cast at hcast
    linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hsum_ineq :
      (α + β) * r < ((r : ℝ) + 1) * ((Nat.ceil α : ℝ) + Nat.ceil β - 2) := by linarith
  have hupper :
      ((r : ℝ) + 1) * ((Nat.ceil α : ℝ) + Nat.ceil β - 2) ≤ ((r : ℝ) + 1) * r :=
    mul_le_mul_of_nonneg_left hceil_real_le (le_of_lt hr1_pos)
  rw [hsum_αβ] at hsum_ineq
  linarith

/-- For every pair of distinct colours `i ≠ j` in a Gallai `3`-colouring template satisfying
$\delta(G_1) > (1 - 1/r)|V|$ and $\delta(G_2) + \delta(G_3) > 2|V|/(r + 1)$ (`r ≥ 1`), either
`G i ⊓ G j = ⊥` or $\delta^+(G_i \cap G_j) > \frac{r - 1}{r(r + 1)}|V|$. -/
theorem minPosDegree_inf_gt_or_eq_bot {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 1 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {i j : Fin 3} (hij : i ≠ j) [DecidableRel (G i ⊓ G j).Adj] :
    G i ⊓ G j = ⊥ ∨ ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < minPosDegree (G i ⊓ G j) := by
  classical
  by_cases hbot : G i ⊓ G j = ⊥
  · exact Or.inl hbot
  · right
    refine lt_minPosDegree_of_forall_pos (G i ⊓ G j) hbot fun u hu_pos ↦ ?_
    obtain ⟨v, huv⟩ := ((G i ⊓ G j).degree_pos_iff_exists_adj u).mp hu_pos
    rw [SimpleGraph.inf_adj] at huv
    obtain ⟨hui, huj⟩ := huv
    obtain ⟨k, hik, hjk, hperm⟩ :
        ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧
          (G i).minDegree + (G j).minDegree + (G k).minDegree =
            (G 0).minDegree + (G 1).minDegree + (G 2).minDegree := by
      have hm (c : Fin 3) [inst : DecidableRel (G c).Adj] :
          @SimpleGraph.minDegree V (G c) ‹Fintype V› (Classical.decRel _) =
            @SimpleGraph.minDegree V (G c) ‹Fintype V› inst := by
        congr!
      match hi : i, hj : j with
      | 0, 0 => exact (hij (hi.trans hj.symm)).elim
      | 0, 1 => exact ⟨2, by decide, by decide, by simp only [hm]⟩
      | 0, 2 => exact ⟨1, by decide, by decide, by simp only [hm]; omega⟩
      | 1, 0 => exact ⟨2, by decide, by decide, by simp only [hm]; omega⟩
      | 1, 1 => exact (hij (hi.trans hj.symm)).elim
      | 1, 2 => exact ⟨0, by decide, by decide, by simp only [hm]; omega⟩
      | 2, 0 => exact ⟨1, by decide, by decide, by simp only [hm]; omega⟩
      | 2, 1 => exact ⟨0, by decide, by decide, by simp only [hm]; omega⟩
      | 2, 2 => exact (hij (hi.trans hj.symm)).elim
    have hdisj_ik : Disjoint ((G i).neighborFinset u) ((G k).neighborFinset v) :=
      hG.disjoint_neighborFinset_of_ne hik hij hjk.symm huj
    have hdisj_jk : Disjoint ((G j).neighborFinset u) ((G k).neighborFinset v) :=
      hG.disjoint_neighborFinset_of_ne hjk hij.symm hik.symm hui
    have hdisj_union :
        Disjoint ((G i).neighborFinset u ∪ (G j).neighborFinset u)
          ((G k).neighborFinset v) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_ik, hdisj_jk⟩
    have hunion_le :
        #((G i).neighborFinset u ∪ (G j).neighborFinset u) + #((G k).neighborFinset v) ≤
          Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj_union]
      exact Finset.card_le_univ _
    have hinter_eq :
        (G i).neighborFinset u ∩ (G j).neighborFinset u = (G i ⊓ G j).neighborFinset u := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    have hie := Finset.card_union_add_card_inter ((G i).neighborFinset u) ((G j).neighborFinset u)
    rw [hinter_eq] at hie
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hunion_le hie
    have hdeg_ge :
        (G 0).minDegree + (G 1).minDegree + (G 2).minDegree ≤
          (G i ⊓ G j).degree u + Fintype.card V := by
      have hdi := (G i).minDegree_le_degree u
      have hdj := (G j).minDegree_le_degree u
      have hdk := (G k).minDegree_le_degree v
      omega
    have hdeg_real :
        ((G 0).minDegree : ℝ) + (G 1).minDegree + (G 2).minDegree - Fintype.card V ≤
          (G i ⊓ G j).degree u := by
      have hcast :
          ((G 0).minDegree : ℝ) + (G 1).minDegree + (G 2).minDegree ≤
            (G i ⊓ G j).degree u + Fintype.card V := by
        exact_mod_cast hdeg_ge
      linarith
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have halg :
        (1 - (1 : ℝ) / r) * Fintype.card V + 2 * (Fintype.card V : ℝ) / (r + 1) -
          Fintype.card V =
          ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V := by
      field_simp
      ring
    linarith

/-- Unconditional $r = 2$ specialization of `not_isNontrivialOneCut_of_counterexample` (discharging
the `r' = 1` base case via `forcingMinDegreeBound_one`). -/
theorem not_isNontrivialOneCut_of_counterexample_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcut : G.IsNontrivialOneCut A B) : False := by
  refine not_isNontrivialOneCut_of_counterexample G hG (r := 2) (by decide) ?_ ?_ h2_pos h3_pos ?_
    hcut
  · intro r' hr'1 hr'2
    have hr'eq : r' = 1 := by omega
    exact hr'eq ▸ forcingMinDegreeBound_one
  · norm_num
    linarith
  · norm_num
    linarith

/-- Unconditional $r = 2$ specialization of `minPosDegree_inf_gt_or_eq_bot`: for distinct colours
`i ≠ j`, either `G i ⊓ G j = ⊥` or `(Fintype.card V : ℝ) / 6 < minPosDegree (G i ⊓ G j)`. -/
theorem minPosDegree_inf_gt_or_eq_bot_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {i j : Fin 3} (hij : i ≠ j) [DecidableRel (G i ⊓ G j).Adj] :
    G i ⊓ G j = ⊥ ∨ (Fintype.card V : ℝ) / 6 < minPosDegree (G i ⊓ G j) := by
  have h := minPosDegree_inf_gt_or_eq_bot G hG (r := 2) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) hij
  norm_num at h
  simpa [div_eq_inv_mul, mul_comm] using h

end CounterexampleInfrastructure

end Papers.arxiv_2305_12772
