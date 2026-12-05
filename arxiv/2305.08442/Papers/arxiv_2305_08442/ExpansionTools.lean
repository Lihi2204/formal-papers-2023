module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich,
"Crowns in pseudo-random graphs and Hamilton cycles in their squares",
arXiv:2305.08442 (v1), https://arxiv.org/abs/2305.08442.
Original paper copyright (c) 2023 Michael Krivelevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_08442/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FriedmanPippenger
public import PaperLib.Combinatorics.SpectralGraph.PseudorandomGraph
public import Papers.arxiv_2305_08442.Defs
public import Papers.arxiv_2305_08442.Matchmaker

import Mathlib.Combinatorics.Hall.Finite

/-!
# Spectral Expansion Lemmas, Stage 2 Setup, and Stage 6 Crown Completion

This module formalizes the vertex-expansion consequences of the Alon–Chung Expander Mixing Lemma,
the greedy subgraph-cleaning lemma for induced expanders inside subsets of density at least $1/2$,
the matchmaker bridge to `SimpleGraph.IsNDLambdaGraph`, the initial induced vertex expansion and
`(s, 3)`-goodness of the edgeless matchmaker embedding in $G[V \setminus S_1]$ (together with a
universal sharpness counterexample for the unadjusted $(1 - \delta)n / 6$ threshold), and the final
Hall-matching crown-completion theorem for Michael Krivelevich, *Crowns in pseudo-random graphs and
Hamilton cycles in their squares* (`arXiv:2305.08442v1`).

All results are established for a general spectral-ratio bound $0 < \delta \le 1/1000$ (or broader
ranges where valid) so that both the headline threshold $\delta = 0.001$
(`Papers.arxiv_2305_08442.krivelevichDelta`) and the linear-spike variant
$\delta = \varepsilon / 500$ apply directly, alongside specializations at
`Papers.arxiv_2305_08442.krivelevichDelta` and `Papers.arxiv_2305_08442.krivelevichDeltaOne`.

## Main declarations

* **Large-set external expansion & disjoint-set edges**:
  `Papers.arxiv_2305_08442.card_externalNeighborsIn_gt`,
  `Papers.arxiv_2305_08442.card_externalNeighborsIn_gt_krivelevichDelta`,
  `Papers.arxiv_2305_08442.exists_adj_of_disjoint_card_ge`,
  `Papers.arxiv_2305_08442.exists_adj_of_disjoint_card_ge_krivelevichDelta`.
* **Small-set inclusive expansion**: `Papers.arxiv_2305_08442.card_inclusiveNeighborsIn_ge`,
  `Papers.arxiv_2305_08442.card_inclusiveNeighborsIn_ge_krivelevichDelta`.
* **Greedy subgraph cleaning**: `Papers.arxiv_2305_08442.exists_expanding_subset`,
  `Papers.arxiv_2305_08442.exists_expanding_subset_krivelevichDelta`.
* **Matchmaker bridge**: `Papers.arxiv_2305_08442.inclusiveNeighborsIn_singleton_eq_filter`,
  `Papers.arxiv_2305_08442.card_inclusiveNeighborsIn_singleton_eq_filter`,
  `Papers.arxiv_2305_08442.exists_three_matchmakers`,
  `Papers.arxiv_2305_08442.exists_three_matchmakers_krivelevichDelta`.
* **Stage 2 expansion, initial goodness & universal counterexample**:
  `Papers.arxiv_2305_08442.sStage2`, `Papers.arxiv_2305_08442.sStage2_def`,
  `Papers.arxiv_2305_08442.two_mul_sStage2_le`,
  `Papers.arxiv_2305_08442.two_mul_sStage2_sub_two_le`,
  `Papers.arxiv_2305_08442.stage2InitialCopy`,
  `Papers.arxiv_2305_08442.stage2InitialCopy_def`,
  `Papers.arxiv_2305_08442.isVertexExpanding_stage2`,
  `Papers.arxiv_2305_08442.isVertexExpanding_sStage2`,
  `Papers.arxiv_2305_08442.isVertexExpanding_stage2_krivelevichDelta`,
  `Papers.arxiv_2305_08442.isGood_bot_stage2`,
  `Papers.arxiv_2305_08442.isGood_stage2InitialCopy`,
  `Papers.arxiv_2305_08442.isGood_stage2InitialCopy_sStage2`,
  `Papers.arxiv_2305_08442.isGood_stage2InitialCopy_krivelevichDelta`,
  `Papers.arxiv_2305_08442.exists_isNDLambdaGraph_not_isVertexExpanding_unadjusted_stage2`.
* **Stage 6 crown completion**:
  `Papers.arxiv_2305_08442.hasCrownWithSpikes_of_cycle_and_matchmakers`,
  `Papers.arxiv_2305_08442.hasSpanningCrownWithSpikes_of_cycle_and_matchmakers`,
  `Papers.arxiv_2305_08442.hasCrownWithSpikes_of_cycle_krivelevichDelta`,
  `Papers.arxiv_2305_08442.hasSpanningCrownWithSpikes_div_two_of_cycle`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.08442v1`):

* Section 3.1: Lemma 3.1 (`\label{le1}`, lines 162–171:
  `Papers.arxiv_2305_08442.card_externalNeighborsIn_gt`,
  `Papers.arxiv_2305_08442.exists_adj_of_disjoint_card_ge`) and Lemma 3.2 (`\label{le2}`,
  lines 174–187: `Papers.arxiv_2305_08442.card_inclusiveNeighborsIn_ge`).
* Section 3.2 (`\label{s2-2}`, Lemma 3.3 `\label{le2-1}`, lines 190–199):
  `Papers.arxiv_2305_08442.exists_expanding_subset`.
* Section 3.3 (`\label{s2-3}`, Lemma 3.4 `\label{le3}`, lines 202–207) and Section 4 Stage 1
  (lines 250–251): `Papers.arxiv_2305_08442.exists_three_matchmakers`,
  `Papers.arxiv_2305_08442.exists_three_matchmakers_krivelevichDelta`.
* Section 4 Stage 2 (lines 255–264): `Papers.arxiv_2305_08442.sStage2`,
  `Papers.arxiv_2305_08442.stage2InitialCopy`,
  `Papers.arxiv_2305_08442.isVertexExpanding_stage2`,
  `Papers.arxiv_2305_08442.isGood_stage2InitialCopy`,
  `Papers.arxiv_2305_08442.exists_isNDLambdaGraph_not_isVertexExpanding_unadjusted_stage2`.
* Section 4 Stage 6 (lines 312–318):
  `Papers.arxiv_2305_08442.hasCrownWithSpikes_of_cycle_and_matchmakers`,
  `Papers.arxiv_2305_08442.hasSpanningCrownWithSpikes_div_two_of_cycle`.

## Formalization Notes

* **Statement discrepancy / formalization note (`arXiv:2305.08442v1`, Section 4, Stage 2,
  lines 261–263)**:
  For $V_1 = V \setminus S_1$ with $|S_1| \le \delta_1 n = 48 \delta n$, the vertex count satisfies
  $|V_1| \ge (1 - 48 \delta) n$, so applying Lemma 3.1 to $X \subseteq V_1$ yields
  $|N(X, V_1)| > |V_1| - |X| - \delta n \ge (1 - 49 \delta) n - |X|$ rather than
  $(1 - \delta) n - |X|$. Consequently, $G[V_1]$ is guaranteed to be
  $(\lfloor (1 - 49 \delta) n / 6 \rfloor, 5)$-vertex-expanding (which gives forest capacity
  $s = \lfloor (1 - 49 \delta) n / 12 \rfloor \approx 0.07925 n$, strictly above the
  $78 \delta n = 0.078 n$ bound required in Stages 2 and 3), whereas the unadjusted
  $(\lfloor (1 - \delta) n / 6 \rfloor, 5)$-expansion claim does not hold in general:
  `Papers.arxiv_2305_08442.exists_isNDLambdaGraph_not_isVertexExpanding_unadjusted_stage2`
  constructs, for every degree threshold $d_0 \in \mathbb{N}$, a complete $(n, d, 1)$-graph with
  $d \ge d_0$, $1 / d \le 0.001$, and valid matchmakers $S_1, S_2, S_3$ of size $0.048 n$ for
  which $G[V \setminus S_1]$ is not $(\lfloor (1 - 0.001) n / 6 \rfloor, 5)$-vertex-expanding.
-/

@[expose] public section

/-- Compatibility alias preserving `G.IsNDLambdaGraph n d lam` dot-notation for
`PaperLib.SimpleGraph.IsNDLambdaGraph`. -/
abbrev _root_.SimpleGraph.IsNDLambdaGraph := @PaperLib.SimpleGraph.IsNDLambdaGraph

open Finset Function SimpleGraph

namespace Papers.arxiv_2305_08442

/-! ### 1. Large-Set External Expansion and Edges Between Disjoint Linear Subsets -/

section LargeSetExpansion

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ}

/-- In an $(n, d, \lambda)$-graph with $0 < d$, $0 < \delta$, and $\lambda / d \le \delta$, every
vertex subset $X \subseteq U$ of size $|X| \ge \delta n$ satisfies
$|U| - |X| - \delta n < |N_G(X, U)|$. -/
theorem card_externalNeighborsIn_gt (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hratio : lam / (d : ℝ) ≤ δ) {U X : Finset V} (hXU : X ⊆ U)
    (hX : δ * (n : ℝ) ≤ (#X : ℝ)) :
    (#U : ℝ) - (#X : ℝ) - δ * (n : ℝ) < (#(G.externalNeighborsIn X U) : ℝ) := by
  classical
  let N : Finset V := G.externalNeighborsIn X U
  let Y : Finset V := U \ (X ∪ N)
  have hNU : N ⊆ U := fun _ hw ↦ (mem_externalNeighborsIn.mp hw).1
  have hdisj_XN : Disjoint X N := (G.disjoint_externalNeighborsIn_self X U).symm
  have hpart : #U = #X + #N + #Y := by
    have h1 : #Y + #(X ∪ N) = #U := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hXU hNU)
    have h2 : #(X ∪ N) = #X + #N := Finset.card_union_of_disjoint hdisj_XN
    omega
  suffices hY_lt : (#Y : ℝ) < δ * (n : ℝ) by
    have hpart_real : (#U : ℝ) = (#X : ℝ) + (#N : ℝ) + (#Y : ℝ) := by exact_mod_cast hpart
    linarith
  by_contra hnot
  have hY : δ * (n : ℝ) ≤ (#Y : ℝ) := not_lt.mp hnot
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hG.pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hδn_pos : 0 < δ * (n : ℝ) := mul_pos hδ hn_pos
  have hX_pos : (0 : ℝ) < (#X : ℝ) := hδn_pos.trans_le hX
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := hδn_pos.trans_le hY
  have hinter_empty : G.toDigraph.interedges X Y = ∅ := by
    ext ⟨x, y⟩
    simp only [Digraph.mem_interedges_iff, toDigraph_adj, Finset.notMem_empty, iff_false]
    rintro ⟨hx, hy, hadj⟩
    obtain ⟨hyU, hyXN⟩ := Finset.mem_sdiff.mp hy
    rw [Finset.mem_union, not_or] at hyXN
    exact hyXN.2 (mem_externalNeighborsIn.mpr ⟨hyU, hyXN.1, x, hx, hadj⟩)
  have hmix := hG.abs_card_interedges_sub_div_lt hd
    (Finset.card_pos.mp (Nat.cast_pos.mp hX_pos)) (Finset.card_pos.mp (Nat.cast_pos.mp hY_pos))
  rw [hinter_empty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (by positivity)] at hmix
  have hlam_le : lam ≤ δ * (d : ℝ) := (div_le_iff₀ hd_pos).mp hratio
  set s : ℝ := Real.sqrt ((#X : ℝ) * (#Y : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hX_pos hY_pos)
  have hs_sq : s ^ 2 = (#X : ℝ) * (#Y : ℝ) := Real.sq_sqrt (by positivity)
  have hδn_le_s : δ * (n : ℝ) ≤ s := by
    rw [← Real.sqrt_sq hδn_pos.le]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hstep1 : s ^ 2 * (d : ℝ) / (n : ℝ) < δ * (d : ℝ) * s := by
    rw [hs_sq]; exact hmix.trans_le (mul_le_mul_of_nonneg_right hlam_le hs_pos.le)
  have hstep2 : s ^ 2 * (d : ℝ) < (δ * (n : ℝ)) * ((d : ℝ) * s) := by
    have h := (div_lt_iff₀ hn_pos).mp hstep1; linarith
  have hstep3 : (δ * (n : ℝ)) * ((d : ℝ) * s) ≤ s * ((d : ℝ) * s) :=
    mul_le_mul_of_nonneg_right hδn_le_s (by positivity)
  nlinarith

/-- Specialization of `Papers.arxiv_2305_08442.card_externalNeighborsIn_gt` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`). -/
theorem card_externalNeighborsIn_gt_krivelevichDelta
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hratio : lam / (d : ℝ) ≤ krivelevichDelta)
    {U X : Finset V} (hXU : X ⊆ U) (hX : krivelevichDelta * (n : ℝ) ≤ (#X : ℝ)) :
    (#U : ℝ) - (#X : ℝ) - krivelevichDelta * (n : ℝ) < (#(G.externalNeighborsIn X U) : ℝ) :=
  card_externalNeighborsIn_gt hG hd krivelevichDelta_pos hratio hXU hX

/-- In an $(n, d, \lambda)$-graph with $0 < d$, $0 < \delta$, and $\lambda / d \le \delta$, any
two disjoint vertex subsets $A, B \subseteq V$ with $|A| \ge \delta n$ and $|B| \ge \delta n$
are joined by at least one edge of $G$. -/
theorem exists_adj_of_disjoint_card_ge (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hratio : lam / (d : ℝ) ≤ δ) {A B : Finset V}
    (hdisj : Disjoint A B) (hA : δ * (n : ℝ) ≤ (#A : ℝ)) (hB : δ * (n : ℝ) ≤ (#B : ℝ)) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  classical
  have hgt := card_externalNeighborsIn_gt hG hd hδ hratio (Finset.subset_union_left (s₂ := B)) hA
  have hcard : (#(A ∪ B) : ℝ) = (#A : ℝ) + (#B : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  have hpos : (0 : ℝ) < (#(G.externalNeighborsIn A (A ∪ B)) : ℝ) := by linarith
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hbAB, hb_notA, a, ha, hadj⟩ := mem_externalNeighborsIn.mp hb
  exact ⟨a, ha, b, (Finset.mem_union.mp hbAB).resolve_left hb_notA, hadj⟩

/-- Specialization of `Papers.arxiv_2305_08442.exists_adj_of_disjoint_card_ge` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`). -/
theorem exists_adj_of_disjoint_card_ge_krivelevichDelta
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hratio : lam / (d : ℝ) ≤ krivelevichDelta)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : krivelevichDelta * (n : ℝ) ≤ (#A : ℝ))
    (hB : krivelevichDelta * (n : ℝ) ≤ (#B : ℝ)) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b :=
  exists_adj_of_disjoint_card_ge hG hd krivelevichDelta_pos hratio hdisj hA hB

end LargeSetExpansion

/-! ### 2. Small-Set Inclusive Expansion into High-Degree Subsets -/

section SmallSetExpansion

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam δ d₁ : ℝ}

/-- In an $(n, d, \lambda)$-graph with $0 < d$, $0 < \delta$, and $\lambda / d \le \delta$, if
$S \subseteq V$ has the property that every vertex $v \in V$ has at least $d_1 \ge 2 \delta d$
neighbors in $S$, then every vertex subset $X \subseteq V$ with $|X| \le \delta n$ satisfies
$\frac{d_1}{2 \delta d} |X| \le |\Gamma_G(X, S)|$. -/
theorem card_inclusiveNeighborsIn_ge (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hratio : lam / (d : ℝ) ≤ δ) {S : Finset V}
    (hd₁ : 2 * δ * (d : ℝ) ≤ d₁)
    (hS : ∀ v : V, d₁ ≤ (#(G.inclusiveNeighborsIn {v} S) : ℝ)) {X : Finset V}
    (hX : (#X : ℝ) ≤ δ * (n : ℝ)) :
    d₁ / (2 * δ * (d : ℝ)) * (#X : ℝ) ≤ (#(G.inclusiveNeighborsIn X S) : ℝ) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp
  set Y : Finset V := G.inclusiveNeighborsIn X S
  set x : ℝ := (#X : ℝ)
  have hx_pos : 0 < x := Nat.cast_pos.mpr hX_ne.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hG.pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < 2 * δ * (d : ℝ) := by positivity
  set A : ℝ := d₁ / (2 * δ * (d : ℝ))
  have hA_ge_one : 1 ≤ A := (one_le_div hden_pos).mpr hd₁
  have hA_nonneg : 0 ≤ A := zero_le_one.trans hA_ge_one
  have hAd : 2 * δ * (d : ℝ) * A = d₁ := mul_div_cancel₀ d₁ hden_pos.ne'
  have he_lower : d₁ * x ≤ (#(G.toDigraph.interedges X Y) : ℝ) := by
    have hrow : ∀ u ∈ X,
        #(G.inclusiveNeighborsIn {u} S) = ∑ w ∈ Y, G.toDigraph.adjMatrix ℕ u w := by
      intro u hu
      have hfilt : Y.filter (G.Adj u) = G.inclusiveNeighborsIn {u} S := by
        ext w
        simp only [Finset.mem_filter, Y, mem_inclusiveNeighborsIn, Finset.mem_singleton,
          exists_eq_left]
        exact ⟨fun ⟨⟨hwS, _⟩, hadj⟩ ↦ ⟨hwS, hadj⟩,
          fun ⟨hwS, hadj⟩ ↦ ⟨⟨hwS, u, hu, hadj⟩, hadj⟩⟩
      rw [← hfilt, Finset.card_filter]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [Digraph.adjMatrix_apply]; rfl
    have hsum_nat : ∑ u ∈ X, #(G.inclusiveNeighborsIn {u} S) = #(G.toDigraph.interedges X Y) :=
      (Finset.sum_congr rfl hrow).trans (Digraph.card_interedges_eq_sum _ X Y).symm
    calc
      d₁ * x = ∑ _u ∈ X, d₁ := by simp [x, mul_comm]
      _ ≤ ∑ u ∈ X, (#(G.inclusiveNeighborsIn {u} S) : ℝ) := Finset.sum_le_sum fun u _ ↦ hS u
      _ = (#(G.toDigraph.interedges X Y) : ℝ) := by exact_mod_cast hsum_nat
  by_contra hnot
  have hY_lt : (#Y : ℝ) < A * x := not_le.mp hnot
  have hmix := (abs_le.mp (hG.abs_card_interedges_sub_div_le X Y)).2
  have hterm1 : x * (#Y : ℝ) * (d : ℝ) / (n : ℝ) < x * (A * x) * (d : ℝ) / (n : ℝ) :=
    (div_lt_div_iff_of_pos_right hn_pos).mpr
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hY_lt hx_pos) hd_pos)
  have hsqrt_le : Real.sqrt (x * (#Y : ℝ)) ≤ Real.sqrt A * x := by
    calc
      Real.sqrt (x * (#Y : ℝ)) ≤ Real.sqrt (x * (A * x)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hY_lt.le hx_pos.le)
      _ = Real.sqrt (A * x ^ 2) := by ring_nf
      _ = Real.sqrt A * Real.sqrt (x ^ 2) := Real.sqrt_mul hA_nonneg (x ^ 2)
      _ = Real.sqrt A * x := by rw [Real.sqrt_sq hx_pos.le]
  have hterm2 : lam * Real.sqrt (x * (#Y : ℝ)) ≤ lam * (Real.sqrt A * x) :=
    mul_le_mul_of_nonneg_left hsqrt_le hG.nonneg
  have hstrict : d₁ * x < x * (A * (x / (n : ℝ)) * (d : ℝ) + lam * Real.sqrt A) := by
    have h2 : x * (A * x) * (d : ℝ) / (n : ℝ) + lam * (Real.sqrt A * x) =
        x * (A * (x / (n : ℝ)) * (d : ℝ) + lam * Real.sqrt A) := by ring
    linarith
  have hd₁_lt : d₁ < A * (x / (n : ℝ)) * (d : ℝ) + lam * Real.sqrt A :=
    (mul_lt_mul_iff_right₀ hx_pos).mp (by simpa [mul_comm d₁ x] using hstrict)
  have hxn_le : x / (n : ℝ) ≤ δ := (div_le_iff₀ hn_pos).mpr hX
  have hlam_le : lam ≤ δ * (d : ℝ) := (div_le_iff₀ hd_pos).mp hratio
  have hsqrtA_le : Real.sqrt A ≤ A :=
    (Real.sqrt_le_sqrt (by nlinarith : A ≤ A ^ 2)).trans_eq (Real.sqrt_sq hA_nonneg)
  have hbound1 : A * (x / (n : ℝ)) * (d : ℝ) ≤ A * δ * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxn_le hA_nonneg) hd_pos.le
  have hbound2 : lam * Real.sqrt A ≤ δ * (d : ℝ) * A :=
    mul_le_mul hlam_le hsqrtA_le (Real.sqrt_nonneg A) (by positivity)
  linarith

/-- Specialization of `Papers.arxiv_2305_08442.card_inclusiveNeighborsIn_ge` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`). -/
theorem card_inclusiveNeighborsIn_ge_krivelevichDelta
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hratio : lam / (d : ℝ) ≤ krivelevichDelta)
    {S : Finset V} (hd₁ : 2 * krivelevichDelta * (d : ℝ) ≤ d₁)
    (hS : ∀ v : V, d₁ ≤ (#(G.inclusiveNeighborsIn {v} S) : ℝ)) {X : Finset V}
    (hX : (#X : ℝ) ≤ krivelevichDelta * (n : ℝ)) :
    d₁ / (2 * krivelevichDelta * (d : ℝ)) * (#X : ℝ) ≤ (#(G.inclusiveNeighborsIn X S) : ℝ) :=
  card_inclusiveNeighborsIn_ge hG hd krivelevichDelta_pos hratio hd₁ hS hX

private lemma six_mul_card_le_card_inclusiveNeighborsIn (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hratio : lam / (d : ℝ) ≤ δ) {S W X : Finset V} (hSW : S ⊆ W)
    (hS_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S) : ℝ))
    (hX : (#X : ℝ) ≤ δ * (n : ℝ)) :
    6 * (#X : ℝ) ≤ (#(G.inclusiveNeighborsIn X W) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h6 := card_inclusiveNeighborsIn_ge hG hd hδ hratio (d₁ := 12 * δ * (d : ℝ))
    (by nlinarith) hS_deg hX
  have hdiv6 : 12 * δ * (d : ℝ) / (2 * δ * (d : ℝ)) = 6 := by field_simp; ring
  rw [hdiv6] at h6
  have hinc_sub : G.inclusiveNeighborsIn X S ⊆ G.inclusiveNeighborsIn X W :=
    fun _ hw ↦ let ⟨hwS, x, hx, hadj⟩ := mem_inclusiveNeighborsIn.mp hw
      mem_inclusiveNeighborsIn.mpr ⟨hSW hwS, x, hx, hadj⟩
  exact h6.trans (Nat.cast_le.mpr (Finset.card_le_card hinc_sub))

end SmallSetExpansion

/-! ### 3. Greedy Subgraph Cleaning in Large Vertex Subsets -/

section GreedyCleaning

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ}

/-- In an $(n, d, \lambda)$-graph with $0 < d$, $0 < \delta \le 1/6$, and $\lambda / d \le \delta$,
every vertex subset $U \subseteq V$ of size $|U| \ge n / 2$ contains an induced-expanding subset
$U_0 \subseteq U$ of size $|U_0| \ge |U| - \delta n$ such that every $X \subseteq U_0$ with
$|X| \le \delta n$ satisfies $\frac{1 - 6 \delta}{4 \delta} |X| \le |N_G(X, U_0)|$. -/
theorem exists_expanding_subset (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 6) (hratio : lam / (d : ℝ) ≤ δ)
    {U : Finset V} (hU : (n : ℝ) / 2 ≤ (#U : ℝ)) :
    ∃ U₀ ⊆ U, (#U : ℝ) - δ * (n : ℝ) ≤ (#U₀ : ℝ) ∧
      ∀ X ⊆ U₀, (#X : ℝ) ≤ δ * (n : ℝ) →
        (1 - 6 * δ) / (4 * δ) * (#X : ℝ) ≤ (#(G.externalNeighborsIn X U₀) : ℝ) := by
  classical
  set C : ℝ := (1 - 6 * δ) / (4 * δ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hG.pos
  have hC_add_one : C + 1 = (1 - 2 * δ) / (4 * δ) := by dsimp [C]; field_simp; ring
  have hC1_pos : 0 < C + 1 := by rw [hC_add_one]; exact div_pos (by linarith) (by positivity)
  suffices hrec : ∀ (k : ℕ) (W : Finset V), #(U \ W) = k → W ⊆ U →
      (#W : ℝ) < δ * (n : ℝ) → (#(G.externalNeighborsIn W U) : ℝ) ≤ C * (#W : ℝ) →
      ∃ U₀ ⊆ U, (#U : ℝ) - δ * (n : ℝ) ≤ (#U₀ : ℝ) ∧
        ∀ X ⊆ U₀, (#X : ℝ) ≤ δ * (n : ℝ) →
          C * (#X : ℝ) ≤ (#(G.externalNeighborsIn X U₀) : ℝ) by
    exact hrec #(U \ ∅) ∅ rfl (Finset.empty_subset U) (by simp [mul_pos hδ hn_pos]) (by simp)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro W hk hWU hW_lt hW_exp
    by_cases hgood : ∀ X ⊆ U \ W, (#X : ℝ) ≤ δ * (n : ℝ) →
        C * (#X : ℝ) ≤ (#(G.externalNeighborsIn X (U \ W)) : ℝ)
    · refine ⟨U \ W, Finset.sdiff_subset, ?_, hgood⟩
      have hcard : (#(U \ W) : ℝ) + (#W : ℝ) = (#U : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hWU
      linarith
    · push Not at hgood
      obtain ⟨W₀, hW₀_sub, hW₀_le, hW₀_lt⟩ := hgood
      have hW₀_ne : W₀.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty; simp at hW₀_lt
      have hW₀U : W₀ ⊆ U := hW₀_sub.trans Finset.sdiff_subset
      have hdisj : Disjoint W W₀ :=
        Finset.disjoint_right.mpr fun _ hw₀ hw ↦ (Finset.mem_sdiff.mp (hW₀_sub hw₀)).2 hw
      let W' : Finset V := W ∪ W₀
      have hW'U : W' ⊆ U := Finset.union_subset hWU hW₀U
      have hcard_W' : (#W' : ℝ) = (#W : ℝ) + (#W₀ : ℝ) := by
        exact_mod_cast Finset.card_union_of_disjoint hdisj
      have hsub_ext : G.externalNeighborsIn W' U ⊆
          G.externalNeighborsIn W U ∪ G.externalNeighborsIn W₀ (U \ W) := by
        intro v hv
        obtain ⟨hvU, hv_not, x, hx, hadj⟩ := mem_externalNeighborsIn.mp hv
        rw [Finset.mem_union, not_or] at hv_not
        rcases Finset.mem_union.mp hx with hxW | hxW₀
        · exact Finset.mem_union_left _ (mem_externalNeighborsIn.mpr ⟨hvU, hv_not.1, x, hxW, hadj⟩)
        · exact Finset.mem_union_right _
            (mem_externalNeighborsIn.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU, hv_not.1⟩, hv_not.2,
              x, hxW₀, hadj⟩)
      have hW'_exp : (#(G.externalNeighborsIn W' U) : ℝ) ≤ C * (#W' : ℝ) := by
        have hreal : (#(G.externalNeighborsIn W' U) : ℝ) ≤
            (#(G.externalNeighborsIn W U) : ℝ) +
              (#(G.externalNeighborsIn W₀ (U \ W)) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_ext).trans (Finset.card_union_le _ _)
        have hmul_W' : C * (#W' : ℝ) = C * (#W : ℝ) + C * (#W₀ : ℝ) := by rw [hcard_W', mul_add]
        linarith
      have hW'_lt_two : (#W' : ℝ) < 2 * δ * (n : ℝ) := by linarith
      have hW'_lt : (#W' : ℝ) < δ * (n : ℝ) := by
        by_contra hge
        have hle1 := card_externalNeighborsIn_gt hG hd hδ hratio hW'U (not_lt.mp hge)
        have hlower : (n : ℝ) / 2 - δ * (n : ℝ) < (C + 1) * (#W' : ℝ) := by
          have hadd : (C + 1) * (#W' : ℝ) = C * (#W' : ℝ) + (#W' : ℝ) := by ring
          linarith
        have hupper : (C + 1) * (#W' : ℝ) < (C + 1) * (2 * δ * (n : ℝ)) :=
          mul_lt_mul_of_pos_left hW'_lt_two hC1_pos
        have heq_rhs : (C + 1) * (2 * δ * (n : ℝ)) = (n : ℝ) / 2 - δ * (n : ℝ) := by
          rw [hC_add_one]; field_simp; ring
        linarith
      have hsdiff_eq : U \ W' = (U \ W) \ W₀ := by
        ext v; simp only [W', Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
      have hlt_k : #(U \ W') < k := by
        rw [hsdiff_eq, ← hk]
        have h1 := Finset.card_sdiff_add_card_eq_card hW₀_sub
        have h2 := hW₀_ne.card_pos
        omega
      exact ih #(U \ W') hlt_k W' rfl hW'U hW'_lt hW'_exp

/-- Specialization of `Papers.arxiv_2305_08442.exists_expanding_subset` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`). -/
theorem exists_expanding_subset_krivelevichDelta
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hratio : lam / (d : ℝ) ≤ krivelevichDelta)
    {U : Finset V} (hU : (n : ℝ) / 2 ≤ (#U : ℝ)) :
    ∃ U₀ ⊆ U, (#U : ℝ) - krivelevichDelta * (n : ℝ) ≤ (#U₀ : ℝ) ∧
      ∀ X ⊆ U₀, (#X : ℝ) ≤ krivelevichDelta * (n : ℝ) →
        (1 - 6 * krivelevichDelta) / (4 * krivelevichDelta) * (#X : ℝ) ≤
          (#(G.externalNeighborsIn X U₀) : ℝ) :=
  exists_expanding_subset hG hd krivelevichDelta_pos (by norm_num [krivelevichDelta_def]) hratio hU

end GreedyCleaning

/-! ### 4. Bridge from Matchmaker Degree Splitting to `inclusiveNeighborsIn` -/

section MatchmakerBridge

/-- The inclusive neighborhood of a singleton `{v}` inside `S` equals the classical adjacency
filter of `S` by `G.Adj v`. -/
theorem inclusiveNeighborsIn_singleton_eq_filter {V : Type*} (G : SimpleGraph V) (v : V)
    (S : Finset V) :
    G.inclusiveNeighborsIn {v} S = @Finset.filter V (G.Adj v) (Classical.decPred _) S := by
  ext w; simp

/-- Cardinality of `G.inclusiveNeighborsIn {v} S` equals the classical `G.Adj v`-filtered count in
`S`. -/
@[simp, grind =] theorem card_inclusiveNeighborsIn_singleton_eq_filter {V : Type*}
    (G : SimpleGraph V) (v : V) (S : Finset V) :
    #(G.inclusiveNeighborsIn {v} S) = #(@Finset.filter V (G.Adj v) (Classical.decPred _) S) := by
  rw [inclusiveNeighborsIn_singleton_eq_filter]

/-- Every $(n, d, \lambda)$-graph with $0 < \delta \le 1/1000$ and
`matchmakerDegreeThreshold (48 * δ) ≤ d` contains three pairwise disjoint matchmaker subsets
$S_1, S_2, S_3 \subseteq V$, each of size at most $48 \delta n$, such that every vertex $v \in V$
has at least $12 \delta d$ neighbors in each $S_i$. -/
theorem exists_three_matchmakers {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hd : matchmakerDegreeThreshold (48 * δ) ≤ d) :
    ∃ S₁ S₂ S₃ : Finset V, Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ) ∧ (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ) ∧
      (#S₃ : ℝ) ≤ 48 * δ * (n : ℝ) ∧
      (∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₁) : ℝ)) ∧
      (∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ)) ∧
      (∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) := by
  obtain ⟨S₁, S₂, S₃, hd₁₂, hd₁₃, hd₂₃, hc₁, hc₂, hc₃, hdeg₁, hdeg₂, hdeg₃⟩ :=
    exists_three_matchmakers_of_classical_isRegularOfDegree G (δ₁ := 48 * δ)
      (by positivity) (by linarith) hd (by classical exact hG.isRegularOfDegree)
  rw [hG.card_eq] at hc₁ hc₂ hc₃
  have h12 : 48 * δ * (d : ℝ) / 4 = 12 * δ * (d : ℝ) := by ring
  refine ⟨S₁, S₂, S₃, hd₁₂, hd₁₃, hd₂₃, hc₁, hc₂, hc₃, ?_, ?_, ?_⟩ <;> intro v <;>
    rw [card_inclusiveNeighborsIn_singleton_eq_filter]
  · exact h12 ▸ hdeg₁ v
  · exact h12 ▸ hdeg₂ v
  · exact h12 ▸ hdeg₃ v

/-- Specialization of `Papers.arxiv_2305_08442.exists_three_matchmakers` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`) and $\delta_1 = 0.048$
(`Papers.arxiv_2305_08442.krivelevichDeltaOne`). -/
theorem exists_three_matchmakers_krivelevichDelta {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hd : matchmakerDegreeThreshold krivelevichDeltaOne ≤ d) :
    ∃ S₁ S₂ S₃ : Finset V, Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) ≤ krivelevichDeltaOne * (n : ℝ) ∧ (#S₂ : ℝ) ≤ krivelevichDeltaOne * (n : ℝ) ∧
      (#S₃ : ℝ) ≤ krivelevichDeltaOne * (n : ℝ) ∧
      (∀ v : V, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₁) : ℝ)) ∧
      (∀ v : V, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ)) ∧
      (∀ v : V, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) := by
  have hd' : matchmakerDegreeThreshold (48 * krivelevichDelta) ≤ d := by
    rwa [← krivelevichDeltaOne_def]
  obtain ⟨S₁, S₂, S₃, hd₁₂, hd₁₃, hd₂₃, hc₁, hc₂, hc₃, hdeg₁, hdeg₂, hdeg₃⟩ :=
    exists_three_matchmakers hG krivelevichDelta_pos (by rw [krivelevichDelta_def]) hd'
  have h12 : krivelevichDeltaOne * (d : ℝ) / 4 = 12 * krivelevichDelta * (d : ℝ) := by
    rw [krivelevichDeltaOne_def]; ring
  rw [← krivelevichDeltaOne_def] at hc₁ hc₂ hc₃
  exact ⟨S₁, S₂, S₃, hd₁₂, hd₁₃, hd₂₃, hc₁, hc₂, hc₃,
    fun v ↦ h12.symm ▸ hdeg₁ v, fun v ↦ h12.symm ▸ hdeg₂ v, fun v ↦ h12.symm ▸ hdeg₃ v⟩

end MatchmakerBridge

/-! ### 5. Stage 2 Induced Expansion, Initial Edgeless Goodness, and Counterexample -/

section Stage2Setup

/-- Forest-size capacity parameter $s = \lfloor (1 - 49 \delta) n / 12 \rfloor$ for Friedman–
Pippenger embeddings in $G[V \setminus S_1]$. -/
noncomputable def sStage2 (δ : ℝ) (n : ℕ) : ℕ := Nat.floor ((1 - 49 * δ) * (n : ℝ) / 12)

/-- Definitional unfolding of `Papers.arxiv_2305_08442.sStage2`. -/
theorem sStage2_def (δ : ℝ) (n : ℕ) : sStage2 δ n = Nat.floor ((1 - 49 * δ) * (n : ℝ) / 12) := rfl

/-- For $\delta \le 1/49$, $2 \cdot \mathrm{sStage2}(\delta, n) \le \lfloor (1 - 49 \delta) n / 6
\rfloor$. -/
theorem two_mul_sStage2_le {δ : ℝ} (hδ_le : δ ≤ 1 / 49) (n : ℕ) :
    2 * sStage2 δ n ≤ Nat.floor ((1 - 49 * δ) * (n : ℝ) / 6) := by
  rw [sStage2_def]
  have hfl := Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) (by norm_num)
    : 0 ≤ (1 - 49 * δ) * (n : ℝ) / 12)
  exact Nat.le_floor (by push_cast; linarith)

/-- For $\delta \le 1/49$, $2 \cdot \mathrm{sStage2}(\delta, n) - 2 \le
\lfloor (1 - 49 \delta) n / 6 \rfloor$. -/
theorem two_mul_sStage2_sub_two_le {δ : ℝ} (hδ_le : δ ≤ 1 / 49) (n : ℕ) :
    2 * sStage2 δ n - 2 ≤ Nat.floor ((1 - 49 * δ) * (n : ℝ) / 6) :=
  (Nat.sub_le _ 2).trans (two_mul_sStage2_le hδ_le n)

/-- Canonical copy of the edgeless graph $\bot$ on $(S_2 : \mathrm{Set}\;V)$ into the induced
subgraph $G[V_1]$ whenever $S_2 \subseteq V_1$. -/
def stage2InitialCopy {V : Type*} (G : SimpleGraph V) {V₁ S₂ : Finset V} (h : S₂ ⊆ V₁) :
    (⊥ : SimpleGraph (S₂ : Set V)).Copy (G.induce (V₁ : Set V)) :=
  Copy.bot { toFun := fun x ↦ ⟨x.1, h x.2⟩, inj' := fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq) }

/-- Definitional unfolding of `Papers.arxiv_2305_08442.stage2InitialCopy`. -/
theorem stage2InitialCopy_def {V : Type*} (G : SimpleGraph V) {V₁ S₂ : Finset V} (h : S₂ ⊆ V₁) :
    stage2InitialCopy G h = Copy.bot
      { toFun := fun x ↦ ⟨x.1, h x.2⟩, inj' := fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq) } :=
  rfl

/-- Underlying vertex evaluation of `Papers.arxiv_2305_08442.stage2InitialCopy`. -/
@[grind =] theorem coe_stage2InitialCopy_apply {V : Type*} (G : SimpleGraph V)
    {V₁ S₂ : Finset V} (h : S₂ ⊆ V₁) (x : S₂) : (stage2InitialCopy G h x : V) = x.1 :=
  rfl

@[simp] theorem map_subtype_imageFinset_stage2InitialCopy {V : Type*} (G : SimpleGraph V)
    {V₁ S₂ : Finset V} (h : S₂ ⊆ V₁) :
    (stage2InitialCopy G h).imageFinset.map (Function.Embedding.subtype _) = S₂ := by
  ext v; simp only [Finset.mem_map, Copy.mem_imageFinset, Function.Embedding.subtype_apply,
    Subtype.exists, Finset.mem_coe]
  exact ⟨fun ⟨_, _, ⟨a, ha, heq⟩, rfl⟩ ↦ Subtype.mk.inj heq ▸ ha,
    fun hv ↦ ⟨v, h hv, ⟨v, hv, rfl⟩, rfl⟩⟩

section InducedComplement

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ}

/-- In an $(n, d, \lambda)$-graph with $0 < d$, $0 < \delta \le 1/1000$, and $\lambda / d \le
\delta$, if $S_1, S_3 \subseteq V$ are disjoint with $|S_1| \le 48 \delta n$ and every vertex has
at least $12 \delta d$ neighbors in $S_3$, then the induced subgraph $G[V \setminus S_1]$ is
$(\lfloor (1 - 49 \delta) n / 6 \rfloor, 5)$-vertex-expanding. -/
theorem isVertexExpanding_stage2 (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hratio : lam / (d : ℝ) ≤ δ)
    {S₁ S₃ : Finset V} (hdisj₁₃ : Disjoint S₁ S₃) (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    (G.induce ((Finset.univ \ S₁ : Finset V) : Set V)).IsVertexExpanding
      (Nat.floor ((1 - 49 * δ) * (n : ℝ) / 6)) 5 := by
  set V₁ : Finset V := Finset.univ \ S₁
  rw [isVertexExpanding_induce_iff]
  intro X hXV₁ hX_card
  have hnn : 0 ≤ (1 - 49 * δ) * (n : ℝ) / 6 :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) (by norm_num)
  have hX_upper : (#X : ℝ) ≤ (1 - 49 * δ) * (n : ℝ) / 6 :=
    (Nat.cast_le.mpr hX_card).trans (Nat.floor_le hnn)
  by_cases hsmall : (#X : ℝ) ≤ δ * (n : ℝ)
  · have h6 := six_mul_card_le_card_inclusiveNeighborsIn hG hd hδ hratio
      (Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₃, hdisj₁₃.symm⟩) hS₃_deg hsmall
    have hsdiff_card : #(G.inclusiveNeighborsIn X V₁) ≤ #(G.externalNeighborsIn X V₁) + #X := by
      rw [G.externalNeighborsIn_eq_sdiff X V₁]; exact Finset.card_le_card_sdiff_add_card
    have hsdiff_real : (#(G.inclusiveNeighborsIn X V₁) : ℝ) ≤
        (#(G.externalNeighborsIn X V₁) : ℝ) + (#X : ℝ) := by exact_mod_cast hsdiff_card
    linarith
  · have hle1 := card_externalNeighborsIn_gt hG hd hδ hratio hXV₁ (not_le.mp hsmall).le
    have hV₁_card : (#V₁ : ℝ) + (#S₁ : ℝ) = (n : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)).trans
        (Finset.card_univ.trans hG.card_eq)
    linarith

/-- Corollary of `Papers.arxiv_2305_08442.isVertexExpanding_stage2` at the Friedman–Pippenger
size parameter `2 * sStage2 δ n - 2`. -/
theorem isVertexExpanding_sStage2 (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hratio : lam / (d : ℝ) ≤ δ)
    {S₁ S₃ : Finset V} (hdisj₁₃ : Disjoint S₁ S₃) (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    (G.induce ((Finset.univ \ S₁ : Finset V) : Set V)).IsVertexExpanding
      (2 * sStage2 δ n - 2) 5 :=
  (isVertexExpanding_stage2 hG hd hδ hδ_le hratio hdisj₁₃ hS₁ hS₃_deg).anti_size
    (two_mul_sStage2_sub_two_le (by linarith) n)

/-- Specialization of `Papers.arxiv_2305_08442.isVertexExpanding_stage2` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`) and $\delta_1 = 0.048$
(`Papers.arxiv_2305_08442.krivelevichDeltaOne`). -/
theorem isVertexExpanding_stage2_krivelevichDelta
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hratio : lam / (d : ℝ) ≤ krivelevichDelta)
    {S₁ S₃ : Finset V} (hdisj₁₃ : Disjoint S₁ S₃)
    (hS₁ : (#S₁ : ℝ) ≤ krivelevichDeltaOne * (n : ℝ))
    (hS₃_deg : ∀ v : V, krivelevichDeltaOne * (d : ℝ) / 4 ≤
      (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    (G.induce ((Finset.univ \ S₁ : Finset V) : Set V)).IsVertexExpanding
      (Nat.floor ((1 - 49 * krivelevichDelta) * (n : ℝ) / 6)) 5 := by
  have h12 : krivelevichDeltaOne * (d : ℝ) / 4 = 12 * krivelevichDelta * (d : ℝ) := by
    rw [krivelevichDeltaOne_def]; ring
  exact isVertexExpanding_stage2 hG hd krivelevichDelta_pos (by rw [krivelevichDelta_def]) hratio
    hdisj₁₃ (by rwa [← krivelevichDeltaOne_def]) (fun v ↦ h12 ▸ hS₃_deg v)

/-- In an $(n, d, \lambda)$-graph with $0 < d$, $0 < \delta \le 1/1000$, and $\lambda / d \le
\delta$, for pairwise disjoint vertex subsets $S_1, S_2, S_3 \subseteq V$ with
$|S_1|, |S_2| \le 48 \delta n$ and at least $12 \delta d$ neighbors of every vertex in $S_3$, the
initial copy of the edgeless graph on $S_2$ inside $G[V \setminus S_1]$ is
$(\lfloor (1 - 49 \delta) n / 6 \rfloor, 3)$-good. -/
theorem isGood_stage2InitialCopy (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hratio : lam / (d : ℝ) ≤ δ)
    {S₁ S₂ S₃ : Finset V} (hdisj₁₂ : Disjoint S₁ S₂) (hdisj₁₃ : Disjoint S₁ S₃)
    (hdisj₂₃ : Disjoint S₂ S₃) (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₂ : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    (stage2InitialCopy G (Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₂, hdisj₁₂.symm⟩)).IsGood
      (Nat.floor ((1 - 49 * δ) * (n : ℝ) / 6)) 3 := by
  set V₁ : Finset V := Finset.univ \ S₁
  have hS₂V₁ : S₂ ⊆ V₁ := Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₂, hdisj₁₂.symm⟩
  set φ₀ := stage2InitialCopy G hS₂V₁
  change φ₀.IsGood (Nat.floor ((1 - 49 * δ) * (n : ℝ) / 6)) 3
  rw [Copy.isGood_iff]
  refine ⟨fun _ ↦ by simp, fun X' hX'_card ↦ ?_⟩
  let emb : (V₁ : Set V) ↪ V := Function.Embedding.subtype _
  let X : Finset V := X'.map emb
  have hXV₁ : X ⊆ V₁ := fun _ hv ↦ let ⟨u, _, heq⟩ := Finset.mem_map.mp hv; heq ▸ u.2
  have hcard_X : #X = #X' := Finset.card_map emb
  have hsum_deg : ∑ v ∈ X', (3 - φ₀.invDegree v) = 3 * #X := by
    rw [hcard_X]; simp [φ₀, stage2InitialCopy_def, mul_comm]
  have hinter_le : #(φ₀.imageFinset ∩ X') ≤ #X := by
    rw [hcard_X]; exact Finset.card_le_card Finset.inter_subset_right
  have hrhs_eq : #((G.induce (V₁ : Set V)).inclusiveNeighbors X' \ φ₀.imageFinset) =
      #(G.inclusiveNeighborsIn X (V₁ \ S₂)) := by
    rw [← Finset.card_map emb, Finset.map_sdiff, G.map_subtype_inclusiveNeighbors_induce V₁ X',
      map_subtype_imageFinset_stage2InitialCopy G hS₂V₁]
    congr 1; ext v; simp only [Finset.mem_sdiff, mem_inclusiveNeighborsIn]; tauto
  rw [hsum_deg, hrhs_eq]
  suffices h4 : 4 * (#X : ℝ) ≤ (#(G.inclusiveNeighborsIn X (V₁ \ S₂)) : ℝ) by
    have h4_nat : 4 * #X ≤ #(G.inclusiveNeighborsIn X (V₁ \ S₂)) := by exact_mod_cast h4
    omega
  have hnn : 0 ≤ (1 - 49 * δ) * (n : ℝ) / 6 :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) (by norm_num)
  have hX_upper : (#X : ℝ) ≤ (1 - 49 * δ) * (n : ℝ) / 6 :=
    (Nat.cast_le.mpr (hcard_X.trans_le hX'_card)).trans (Nat.floor_le hnn)
  by_cases hsmall : (#X : ℝ) ≤ δ * (n : ℝ)
  · have h6 := six_mul_card_le_card_inclusiveNeighborsIn hG hd hδ hratio
      (Finset.subset_sdiff.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₃, hdisj₁₃.symm⟩, hdisj₂₃.symm⟩)
      hS₃_deg hsmall
    have hX_nn : (0 : ℝ) ≤ (#X : ℝ) := Nat.cast_nonneg #X
    linarith
  · have hle1 := card_externalNeighborsIn_gt hG hd hδ hratio hXV₁ (not_le.mp hsmall).le
    have hV₁_card : (#V₁ : ℝ) + (#S₁ : ℝ) = (n : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)).trans
        (Finset.card_univ.trans hG.card_eq)
    have hext_sdiff : G.externalNeighborsIn X V₁ \ S₂ ⊆ G.inclusiveNeighborsIn X (V₁ \ S₂) := by
      intro w hw
      obtain ⟨hwE, hw_notS₂⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hwV₁, _, x, hx, hadj⟩ := mem_externalNeighborsIn.mp hwE
      exact mem_inclusiveNeighborsIn.mpr ⟨Finset.mem_sdiff.mpr ⟨hwV₁, hw_notS₂⟩, x, hx, hadj⟩
    have hreal_sdiff : (#(G.externalNeighborsIn X V₁) : ℝ) ≤
        (#(G.inclusiveNeighborsIn X (V₁ \ S₂)) : ℝ) + (#S₂ : ℝ) := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card.trans
        (Nat.add_le_add_right (Finset.card_le_card hext_sdiff) #S₂)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hkey : 5 * ((1 - 49 * δ) * (n : ℝ) / 6) ≤ (1 - 97 * δ) * (n : ℝ) := by nlinarith
    linarith

/-- Any `Copy.bot f` embedding $(S_2 : \mathrm{Set}\;V)$ identically into $G[V \setminus S_1]$ is
$(\lfloor (1 - 49 \delta) n / 6 \rfloor, 3)$-good under the same matchmaker hypotheses. -/
theorem isGood_bot_stage2 (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hratio : lam / (d : ℝ) ≤ δ)
    {S₁ S₂ S₃ : Finset V} (hdisj₁₂ : Disjoint S₁ S₂) (hdisj₁₃ : Disjoint S₁ S₃)
    (hdisj₂₃ : Disjoint S₂ S₃) (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₂ : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ))
    (f : (S₂ : Set V) ↪ ((Finset.univ \ S₁ : Finset V) : Set V))
    (hf : ∀ x : (S₂ : Set V), (f x : V) = x.1) :
    (Copy.bot f :
      (⊥ : SimpleGraph (S₂ : Set V)).Copy
        (G.induce ((Finset.univ \ S₁ : Finset V) : Set V))).IsGood
      (Nat.floor ((1 - 49 * δ) * (n : ℝ) / 6)) 3 := by
  have heq : (Copy.bot f :
      (⊥ : SimpleGraph (S₂ : Set V)).Copy (G.induce ((Finset.univ \ S₁ : Finset V) : Set V))) =
      stage2InitialCopy G (Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₂, hdisj₁₂.symm⟩) := by
    ext x : 2; exact hf x
  rw [heq]
  exact isGood_stage2InitialCopy hG hd hδ hδ_le hratio hdisj₁₂ hdisj₁₃ hdisj₂₃ hS₁ hS₂ hS₃_deg

/-- Corollary of `Papers.arxiv_2305_08442.isGood_stage2InitialCopy` at the Friedman–Pippenger
size parameter `2 * sStage2 δ n - 2`. -/
theorem isGood_stage2InitialCopy_sStage2 (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hratio : lam / (d : ℝ) ≤ δ)
    {S₁ S₂ S₃ : Finset V} (hdisj₁₂ : Disjoint S₁ S₂) (hdisj₁₃ : Disjoint S₁ S₃)
    (hdisj₂₃ : Disjoint S₂ S₃) (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₂ : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    (stage2InitialCopy G (Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₂, hdisj₁₂.symm⟩)).IsGood
      (2 * sStage2 δ n - 2) 3 :=
  (isGood_stage2InitialCopy hG hd hδ hδ_le hratio hdisj₁₂ hdisj₁₃ hdisj₂₃ hS₁ hS₂
    hS₃_deg).anti_size (two_mul_sStage2_sub_two_le (by linarith) n)

/-- Specialization of `Papers.arxiv_2305_08442.isGood_stage2InitialCopy` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`) and $\delta_1 = 0.048$
(`Papers.arxiv_2305_08442.krivelevichDeltaOne`). -/
theorem isGood_stage2InitialCopy_krivelevichDelta
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hratio : lam / (d : ℝ) ≤ krivelevichDelta)
    {S₁ S₂ S₃ : Finset V} (hdisj₁₂ : Disjoint S₁ S₂) (hdisj₁₃ : Disjoint S₁ S₃)
    (hdisj₂₃ : Disjoint S₂ S₃) (hS₁ : (#S₁ : ℝ) ≤ krivelevichDeltaOne * (n : ℝ))
    (hS₂ : (#S₂ : ℝ) ≤ krivelevichDeltaOne * (n : ℝ))
    (hS₃_deg : ∀ v : V, krivelevichDeltaOne * (d : ℝ) / 4 ≤
      (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    (stage2InitialCopy G (Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₂, hdisj₁₂.symm⟩)).IsGood
      (Nat.floor ((1 - 49 * krivelevichDelta) * (n : ℝ) / 6)) 3 := by
  have h12 : krivelevichDeltaOne * (d : ℝ) / 4 = 12 * krivelevichDelta * (d : ℝ) := by
    rw [krivelevichDeltaOne_def]; ring
  exact isGood_stage2InitialCopy hG hd krivelevichDelta_pos (by rw [krivelevichDelta_def]) hratio
    hdisj₁₂ hdisj₁₃ hdisj₂₃ (by rwa [← krivelevichDeltaOne_def])
    (by rwa [← krivelevichDeltaOne_def]) (fun v ↦ h12 ▸ hS₃_deg v)

end InducedComplement

/-- **Universal counterexample to the unadjusted $((1 - \delta)n / 6, 5)$ expansion threshold**:
for every natural-number threshold $d_0 \in \mathbb{N}$, there exist $n, d \in \mathbb{N}$ with
$d_0 \le d$, the $(n, d, 1)$-graph $G = K_n$ on `Fin n` satisfying $1 / d \le 0.001$
(`krivelevichDelta`), and pairwise disjoint matchmakers $S_1, S_2, S_3 \subseteq \mathrm{Fin}\;n$
of cardinality $\delta_1 n = 0.048 n$ each with minimum relative degree at least $\delta_1 d / 4$
in each $S_i$, such that $G[V \setminus S_1]$ is **not**
$(\lfloor (1 - 0.001) n / 6 \rfloor, 5)$-vertex-expanding. -/
theorem exists_isNDLambdaGraph_not_isVertexExpanding_unadjusted_stage2 (d₀ : ℕ) :
    ∃ (n d : ℕ) (G : SimpleGraph (Fin n)) (S₁ S₂ S₃ : Finset (Fin n)),
      d₀ ≤ d ∧ G.IsNDLambdaGraph n d 1 ∧ (1 : ℝ) / (d : ℝ) ≤ krivelevichDelta ∧
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) = krivelevichDeltaOne * (n : ℝ) ∧ (#S₂ : ℝ) = krivelevichDeltaOne * (n : ℝ) ∧
      (#S₃ : ℝ) = krivelevichDeltaOne * (n : ℝ) ∧
      (∀ v : Fin n, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₁) : ℝ)) ∧
      (∀ v : Fin n, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ)) ∧
      (∀ v : Fin n, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) ∧
      ¬ (G.induce ((Finset.univ \ S₁ : Finset (Fin n)) : Set (Fin n))).IsVertexExpanding
          (Nat.floor ((1 - krivelevichDelta) * (n : ℝ) / 6)) 5 := by
  let m : ℕ := d₀ + 1; have hm : 1 ≤ m := Nat.succ_pos d₀
  let n : ℕ := 6000 * m; have hn_eq : n = 6000 * m := rfl
  let d : ℕ := n - 1; have hd_add : d + 1 = 6000 * m := Nat.sub_add_cancel (by linarith)
  let G : SimpleGraph (Fin n) := ⊤
  let embBlock (offset : ℕ) (hoff : offset + 288 * m ≤ n) : Fin (288 * m) ↪ Fin n :=
    ⟨fun i ↦ ⟨offset + i.1, by have hi := i.2; linarith⟩, fun a b heq ↦ Fin.ext (by
      have hval : offset + a.1 = offset + b.1 := congrArg Fin.val heq; linarith)⟩
  have hoff₀ : 0 + 288 * m ≤ n := by linarith
  have hoff₁ : 288 * m + 288 * m ≤ n := by linarith
  have hoff₂ : 576 * m + 288 * m ≤ n := by linarith
  let S₁ : Finset (Fin n) := Finset.univ.map (embBlock 0 hoff₀)
  let S₂ : Finset (Fin n) := Finset.univ.map (embBlock (288 * m) hoff₁)
  let S₃ : Finset (Fin n) := Finset.univ.map (embBlock (576 * m) hoff₂)
  have hcard_S : ∀ offset hoff, #(Finset.univ.map (embBlock offset hoff)) = 288 * m := by
    intro offset hoff; rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS_eq : ∀ offset hoff,
      (#(Finset.univ.map (embBlock offset hoff)) : ℝ) = krivelevichDeltaOne * (n : ℝ) := by
    intro offset hoff; rw [hcard_S offset hoff, krivelevichDeltaOne_eq_div, hn_eq]; push_cast; ring
  have hS_deg : ∀ offset hoff (v : Fin n),
      krivelevichDeltaOne * (d : ℝ) / 4 ≤
        (#(G.inclusiveNeighborsIn {v} (Finset.univ.map (embBlock offset hoff))) : ℝ) := by
    intro offset hoff v
    set S : Finset (Fin n) := Finset.univ.map (embBlock offset hoff)
    have hinc_eq : G.inclusiveNeighborsIn {v} S = S.erase v := by ext w; simp [G, eq_comm, and_comm]
    rw [hinc_eq]
    have herase : 288 * m - 1 ≤ #(S.erase v) := by
      have h := Finset.pred_card_le_card_erase (s := S) (a := v); rwa [hcard_S offset hoff] at h
    have herase_real : ((288 * m - 1 : ℕ) : ℝ) ≤ (#(S.erase v) : ℝ) := by exact_mod_cast herase
    rw [Nat.cast_sub (by linarith : 1 ≤ 288 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      at herase_real
    have hd_real : (d : ℝ) = 6000 * (m : ℝ) - 1 := by
      have hcast : ((d + 1 : ℕ) : ℝ) = ((6000 * m : ℕ) : ℝ) := by exact_mod_cast hd_add
      push_cast at hcast; linarith
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [krivelevichDeltaOne_eq_div, hd_real]; linarith
  have hdisj_blocks : ∀ o₁ h₁ o₂ h₂, o₁ + 288 * m ≤ o₂ →
      Disjoint (Finset.univ.map (embBlock o₁ h₁)) (Finset.univ.map (embBlock o₂ h₂)) := by
    intro o₁ h₁ o₂ h₂ hle
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨i₂, _, heq⟩ := Finset.mem_map.mp hx₂
    have hval : o₂ + i₂.1 = o₁ + i₁.1 := congrArg Fin.val heq
    have hi₁ := i₁.2; linarith
  have hd₀_le_d : d₀ ≤ d := by have hm_def : m = d₀ + 1 := rfl; linarith
  refine ⟨n, d, G, S₁, S₂, S₃, hd₀_le_d, ?_, ?_, hdisj_blocks 0 hoff₀ (288 * m) hoff₁ (by linarith),
    hdisj_blocks 0 hoff₀ (576 * m) hoff₂ (by linarith),
    hdisj_blocks (288 * m) hoff₁ (576 * m) hoff₂ (by linarith),
    hS_eq 0 hoff₀, hS_eq (288 * m) hoff₁, hS_eq (576 * m) hoff₂,
    hS_deg 0 hoff₀, hS_deg (288 * m) hoff₁, hS_deg (576 * m) hoff₂, ?_⟩
  · simpa [G, d, Fintype.card_fin] using
      PaperLib.SimpleGraph.isNDLambdaGraph_top (V := Fin n) (by rw [Fintype.card_fin]; linarith)
  · rw [krivelevichDelta_eq_div]
    have hd_ge : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by linarith : 1000 ≤ d)
    exact one_div_le_one_div_of_le (by norm_num) hd_ge
  · rw [isVertexExpanding_induce_iff]; push Not
    let embX : Fin (999 * m) ↪ Fin n :=
      ⟨fun i ↦ ⟨288 * m + i.1, by have hi := i.2; linarith⟩, fun a b heq ↦ Fin.ext (by
        have hval : 288 * m + a.1 = 288 * m + b.1 := congrArg Fin.val heq; linarith)⟩
    let X : Finset (Fin n) := Finset.univ.map embX
    have hcard_X : #X = 999 * m := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hXV₁ : X ⊆ Finset.univ \ S₁ := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS₁ ↦ ?_⟩
      obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hxS₁
      have hval : 0 + j.1 = 288 * m + i.1 := congrArg Fin.val heq
      have hj := j.2; linarith
    have hfloor : Nat.floor ((1 - krivelevichDelta) * (n : ℝ) / 6) = 999 * m := by
      have heq : (1 - krivelevichDelta) * (n : ℝ) / 6 = ((999 * m : ℕ) : ℝ) := by
        rw [krivelevichDelta_eq_div, hn_eq]; push_cast; ring
      rw [heq, Nat.floor_natCast]
    refine ⟨X, hXV₁, by rw [hcard_X, hfloor], ?_⟩
    have hext_sub : G.externalNeighborsIn X (Finset.univ \ S₁) ⊆ (Finset.univ \ S₁) \ X :=
      fun _ hw ↦ Finset.mem_sdiff.mpr ⟨(mem_externalNeighborsIn.mp hw).1,
        (mem_externalNeighborsIn.mp hw).2.1⟩
    have hV₁_card : #(Finset.univ \ S₁) = 5712 * m := by
      have h1 : #(Finset.univ \ S₁) + #S₁ = n :=
        (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)).trans
          (Finset.card_univ.trans (Fintype.card_fin n))
      have h2 : #S₁ = 288 * m := hcard_S 0 hoff₀
      linarith
    have hsdiff_card : #((Finset.univ \ S₁) \ X) = 4713 * m := by
      have h1 := Finset.card_sdiff_add_card_eq_card hXV₁; linarith
    have hext_real : (#(G.externalNeighborsIn X (Finset.univ \ S₁)) : ℝ) ≤ (4713 * m : ℕ) := by
      exact_mod_cast (Finset.card_le_card hext_sub).trans_eq hsdiff_card
    rw [hcard_X]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    push_cast at hext_real ⊢; linarith

end Stage2Setup

/-! ### 6. Stage 6 Bipartite Hall Matching and Crown Completion -/

section Stage6CrownCompletion

private lemma card_support_toFinset_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) : #c.support.toFinset = c.length := by
  have heq : c.support.toFinset = c.tail.support.toFinset := by
    ext v
    rw [List.mem_toFinset, List.mem_toFinset, ← c.cons_support_tail hc.not_nil, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun hv ↦ hv ▸ c.tail.end_mem_support) id, Or.inr⟩
  have hlen : c.tail.support.length = c.length := by
    rw [Walk.length_support, c.length_tail_add_one hc.not_nil]
  rw [heq, List.toFinset_card_of_nodup hc.isPath_tail.support_nodup, hlen]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d k : ℕ} {lam δ : ℝ}

private lemma card_inclusiveNeighborsIn_disjoint_gt (hG : G.IsNDLambdaGraph n d lam)
    (hd : 0 < d) (hδ : 0 < δ) (hratio : lam / (d : ℝ) ≤ δ) {P Q : Finset V}
    (hdisj : Disjoint P Q) (hP : δ * (n : ℝ) ≤ (#P : ℝ)) :
    (#Q : ℝ) - δ * (n : ℝ) < (#(G.inclusiveNeighborsIn P Q) : ℝ) := by
  classical
  have heq : G.inclusiveNeighborsIn P Q = G.externalNeighborsIn P (P ∪ Q) := by
    ext w
    simp only [mem_inclusiveNeighborsIn, mem_externalNeighborsIn, Finset.mem_union]
    exact ⟨fun ⟨hwQ, hex⟩ ↦ ⟨Or.inr hwQ, Finset.disjoint_right.mp hdisj hwQ, hex⟩,
      fun ⟨hwPQ, hnotP, hex⟩ ↦ ⟨hwPQ.resolve_left hnotP, hex⟩⟩
  rw [heq]
  have hle1 := card_externalNeighborsIn_gt hG hd hδ hratio (Finset.subset_union_left (s₂ := Q)) hP
  have hcard : (#(P ∪ Q) : ℝ) = (#P : ℝ) + (#Q : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  linarith

/-- **Bipartite Hall-matching crown completion**: in an $(n, d, \lambda)$-graph with $0 < d$,
$0 < \delta$, and $\lambda / d \le \delta$, suppose $S_1, S_2 \subseteq V$ satisfy
$|\Gamma_G(\{v\}, S_i)| \ge 12 \delta d$ for all $v \in V$, and $c$ is a cycle in $G$ of length
$n - k$ with $k \le \mathrm{length}(c)$ such that $S_1$ is disjoint from $c$, $S_2$ is contained in
$c$, and either $k = 0$ or $4 \delta n + 4 \le k$. Then $G$ contains a crown on $n$ vertices with
$k$ spikes. -/
theorem hasCrownWithSpikes_of_cycle_and_matchmakers
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hδ : 0 < δ) (hratio : lam / (d : ℝ) ≤ δ)
    {S₁ S₂ : Finset V}
    (hS₁_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₁) : ℝ))
    (hS₂_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ))
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hlen : c.length + k = n) (hk_le : k ≤ c.length)
    (hS₁_out : ∀ x ∈ S₁, x ∉ c.support) (hS₂_in : ∀ x ∈ S₂, x ∈ c.support)
    (hk_bound : k = 0 ∨ 4 * δ * (n : ℝ) + 4 ≤ (k : ℝ)) :
    HasCrownWithSpikes G n k := by
  classical
  rcases hk_bound with rfl | hk_ge
  · rw [← hlen]
    exact HasCrownWithSpikes.ofCycleAndMatching hc ∅ (fun _ ha ↦ (Finset.notMem_empty _ ha).elim)
      Finset.card_empty (fun a ↦ (Finset.notMem_empty a.1 a.2).elim)
      (fun a ↦ (Finset.notMem_empty a.1 a.2).elim) (fun a ↦ (Finset.notMem_empty a.1 a.2).elim)
  let B : Finset V := c.support.toFinset
  let A : Finset V := Finset.univ \ B
  have hB_card : #B = c.length := card_support_toFinset_of_isCycle hc
  have hA_card : #A = k := by
    have h1 : #A + #B = n :=
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)).trans
        (Finset.card_univ.trans hG.card_eq)
    omega
  have hdisj_AB : Disjoint A B := Finset.sdiff_disjoint
  have hS₁_sub : S₁ ⊆ A := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxB ↦ hS₁_out x hx (List.mem_toFinset.mp hxB)⟩
  have hS₂_sub : S₂ ⊆ B := fun x hx ↦ List.mem_toFinset.mpr (hS₂_in x hx)
  have hHall_set : ∀ X ⊆ A, #X ≤ #(G.inclusiveNeighborsIn X B) := by
    intro X hXA
    have hX_le_k : #X ≤ k := hA_card ▸ Finset.card_le_card hXA
    by_cases hsmall : (#X : ℝ) ≤ δ * (n : ℝ)
    · have h6 := six_mul_card_le_card_inclusiveNeighborsIn hG hd hδ hratio hS₂_sub hS₂_deg hsmall
      have hX_nn : (0 : ℝ) ≤ (#X : ℝ) := Nat.cast_nonneg #X
      exact_mod_cast (by linarith : (#X : ℝ) ≤ (#(G.inclusiveNeighborsIn X B) : ℝ))
    · have hX_gt : δ * (n : ℝ) ≤ (#X : ℝ) := (not_le.mp hsmall).le
      by_cases hmid : #X ≤ (k + 1) / 2
      · have hgt := card_inclusiveNeighborsIn_disjoint_gt hG hd hδ hratio
          (Disjoint.mono_left hXA hdisj_AB) hX_gt
        have h2X_real : 2 * (#X : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 * #X ≤ k + 1)
        have hB_ge_k : (k : ℝ) ≤ (#B : ℝ) := by rw [hB_card]; exact_mod_cast hk_le
        have hδn_nn : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg n)
        exact (Nat.cast_lt.mp (by linarith : (#X : ℝ) < (#(G.inclusiveNeighborsIn X B) : ℝ))).le
      · by_contra hbad
        have hinc_lt : #(G.inclusiveNeighborsIn X B) < #X := not_le.mp hbad
        let Y : Finset V := B \ G.inclusiveNeighborsIn X B
        have hY_card_ge : k + 1 - #X ≤ #Y := by
          have h1 : #Y + #(G.inclusiveNeighborsIn X B) = #B := Finset.card_sdiff_add_card_eq_card
            (fun _ hw ↦ (mem_inclusiveNeighborsIn.mp hw).1)
          omega
        obtain ⟨Y₀, hY₀_sub, hY₀_card⟩ := Finset.exists_subset_card_eq hY_card_ge
        have hY₀_nbr_sub : G.inclusiveNeighborsIn Y₀ A ⊆ A \ X := by
          intro a ha
          obtain ⟨haA, y, hyY₀, hadj⟩ := mem_inclusiveNeighborsIn.mp ha
          refine Finset.mem_sdiff.mpr ⟨haA, fun haX ↦ ?_⟩
          obtain ⟨hyB, hy_not_inc⟩ := Finset.mem_sdiff.mp (hY₀_sub hyY₀)
          exact hy_not_inc (mem_inclusiveNeighborsIn.mpr ⟨hyB, a, haX, hadj.symm⟩)
        have hY₀_nbr_lt : #(G.inclusiveNeighborsIn Y₀ A) < #Y₀ := by
          have h1 := Finset.card_le_card hY₀_nbr_sub
          have h2 := Finset.card_sdiff_add_card_eq_card hXA
          omega
        have hlt_real : (#(G.inclusiveNeighborsIn Y₀ A) : ℝ) < (#Y₀ : ℝ) :=
          Nat.cast_lt.mpr hY₀_nbr_lt
        by_cases hY₀_small : (#Y₀ : ℝ) ≤ δ * (n : ℝ)
        · have h6 := six_mul_card_le_card_inclusiveNeighborsIn hG hd hδ hratio hS₁_sub hS₁_deg
            hY₀_small
          have hY₀_nn : (0 : ℝ) ≤ (#Y₀ : ℝ) := Nat.cast_nonneg #Y₀
          linarith
        · have hgt := card_inclusiveNeighborsIn_disjoint_gt hG hd hδ hratio
            (Disjoint.mono_left (hY₀_sub.trans Finset.sdiff_subset) hdisj_AB.symm)
            (not_le.mp hY₀_small).le
          have h2Y₀_real : 2 * (#Y₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * #Y₀ ≤ k)
          have hA_real : (#A : ℝ) = (k : ℝ) := by exact_mod_cast hA_card
          have hδn_nn : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg n)
          linarith
  let t : A → Finset V := fun a ↦ B.filter (G.Adj a.1)
  have hHall : ∀ s : Finset A, #s ≤ #(s.biUnion t) := by
    intro s
    let embA : A ↪ V := Function.Embedding.subtype _
    let X : Finset V := s.map embA
    have hXA : X ⊆ A := fun _ hv ↦ let ⟨a, _, heq⟩ := Finset.mem_map.mp hv; heq ▸ a.2
    have hbiU : s.biUnion t = G.inclusiveNeighborsIn X B := by
      ext w
      simp only [Finset.mem_biUnion, t, Finset.mem_filter, mem_inclusiveNeighborsIn, X,
        Finset.mem_map, embA, Function.Embedding.subtype_apply, Subtype.exists]
      exact ⟨fun ⟨a, haA, has, hwB, hadj⟩ ↦ ⟨hwB, a, ⟨a, haA, has, rfl⟩, hadj⟩,
        fun ⟨hwB, _, ⟨a, haA, has, rfl⟩, hadj⟩ ↦ ⟨a, haA, has, hwB, hadj⟩⟩
    rw [hbiU, ← Finset.card_map embA]
    exact hHall_set X hXA
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  rw [← hlen]
  refine HasCrownWithSpikes.ofCycleAndMatching hc A
    (fun a ha hsupp ↦ (Finset.mem_sdiff.mp ha).2 (List.mem_toFinset.mpr hsupp)) hA_card f hf_inj
    (fun a ↦ ?_)
  obtain ⟨hfaB, hadj⟩ := Finset.mem_filter.mp (hf_mem a)
  exact ⟨List.mem_toFinset.mp hfaB, hadj⟩

/-- Spanning-crown form of
`Papers.arxiv_2305_08442.hasCrownWithSpikes_of_cycle_and_matchmakers`. -/
theorem hasSpanningCrownWithSpikes_of_cycle_and_matchmakers
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hδ : 0 < δ) (hratio : lam / (d : ℝ) ≤ δ)
    {S₁ S₂ : Finset V}
    (hS₁_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₁) : ℝ))
    (hS₂_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ))
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hlen : c.length + k = n) (hk_le : k ≤ c.length)
    (hS₁_out : ∀ x ∈ S₁, x ∉ c.support) (hS₂_in : ∀ x ∈ S₂, x ∈ c.support)
    (hk_bound : k = 0 ∨ 4 * δ * (n : ℝ) + 4 ≤ (k : ℝ)) : HasSpanningCrownWithSpikes G k := by
  rw [hasSpanningCrownWithSpikes_def, hG.card_eq]
  exact hasCrownWithSpikes_of_cycle_and_matchmakers hG hd hδ hratio hS₁_deg hS₂_deg hc hlen hk_le
    hS₁_out hS₂_in hk_bound

/-- Specialization of `Papers.arxiv_2305_08442.hasCrownWithSpikes_of_cycle_and_matchmakers` at
$\delta = 0.001$ (`Papers.arxiv_2305_08442.krivelevichDelta`) and $\delta_1 = 0.048$
(`Papers.arxiv_2305_08442.krivelevichDeltaOne`). -/
theorem hasCrownWithSpikes_of_cycle_krivelevichDelta
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hratio : lam / (d : ℝ) ≤ krivelevichDelta)
    {S₁ S₂ : Finset V}
    (hS₁_deg : ∀ v : V, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₁) : ℝ))
    (hS₂_deg : ∀ v : V, krivelevichDeltaOne * (d : ℝ) / 4 ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ))
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hlen : c.length + k = n) (hk_le : k ≤ c.length)
    (hS₁_out : ∀ x ∈ S₁, x ∉ c.support) (hS₂_in : ∀ x ∈ S₂, x ∈ c.support)
    (hk_bound : k = 0 ∨ 4 * krivelevichDelta * (n : ℝ) + 4 ≤ (k : ℝ)) :
    HasCrownWithSpikes G n k := by
  have h12 : krivelevichDeltaOne * (d : ℝ) / 4 = 12 * krivelevichDelta * (d : ℝ) := by
    rw [krivelevichDeltaOne_def]; ring
  exact hasCrownWithSpikes_of_cycle_and_matchmakers hG hd krivelevichDelta_pos hratio
    (fun v ↦ h12 ▸ hS₁_deg v) (fun v ↦ h12 ▸ hS₂_deg v) hc hlen hk_le hS₁_out hS₂_in hk_bound

/-- Half-order spanning-crown specialization (`k = n / 2` spikes from a cycle of length
`(n + 1) / 2`) for $0 < \delta \le 1/1000$ and $10 \le n$. -/
theorem hasSpanningCrownWithSpikes_div_two_of_cycle
    (hG : G.IsNDLambdaGraph n d lam) (hd : 0 < d) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 1000)
    (hratio : lam / (d : ℝ) ≤ δ) (hn : 10 ≤ n) {S₁ S₂ : Finset V}
    (hS₁_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₁) : ℝ))
    (hS₂_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ))
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hlen : c.length = (n + 1) / 2)
    (hS₁_out : ∀ x ∈ S₁, x ∉ c.support) (hS₂_in : ∀ x ∈ S₂, x ∈ c.support) :
    HasSpanningCrownWithSpikes G (n / 2) := by
  have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 1 ≤ 2 * (n / 2))
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact hasSpanningCrownWithSpikes_of_cycle_and_matchmakers hG hd hδ hratio hS₁_deg hS₂_deg hc
    (by omega) (by omega) hS₁_out hS₂_in (Or.inr (by nlinarith))
end Stage6CrownCompletion
end Papers.arxiv_2305_08442
