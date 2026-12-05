module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Vera Kovačević-Vujčić,
   Mirjana Čangalović, "A new lower bound for doubly metric dimension and related extremal
   differences", arXiv:2310.06071, https://arxiv.org/abs/2310.06071. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06071.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Edge Metric Dimension of `primeTree` and $(\psi - \beta_E)(n)$ Bounds (arXiv:2310.06071)

Formalization of the edge metric dimension calculation for the benchmark tree $T'_n$
(`primeTree n`) and the extremal difference bounds between `SimpleGraph.doublyMetricDim` and
`SimpleGraph.edgeMetricDim` from Section 3 of Jozef Kratica, Vera Kovačević-Vujčić, and Mirjana
Čangalović, *"A new lower bound for doubly metric dimension and related extremal differences"*
(`arXiv:2310.06071`), under standard Lean axioms:

1. **Exact distances and edge metric dimension of `primeTree n` (`4 ≤ n`)**:
   closed-form shortest-path distances from `0` and `n - n / 2` in `primeTree n`, proving that
   `{0, n - n / 2}` is an edge metric generator (`isEdgeMetricGenerator_primeTree_endpoints`)
   and hence `(primeTree n).edgeMetricDim = 2` (`edgeMetricDim_primeTree`) via the
   maximum-degree lower bound `Nat.clog 2 (primeTree n).maxDegree ≥ 2`.
2. **Order `n = 3` extremal differences (`Property 2`)**:
   `extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim 3 = 1` and
   `extDiff SimpleGraph.edgeMetricDim SimpleGraph.doublyMetricDim 3 = 0` via the degree-`≤ 2`
   classification of connected graphs on `Fin 3` into `pathGraph 3` and `cycleGraph 3`.
3. **General `n ≥ 4` extremal difference bounds (`Theorem 7`)**:
   `(n / 2 : ℤ) - 1 ≤ extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim n` and
   `extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim n ≤ (n : ℤ) - 3`, together
   with concrete benchmark checks on `primeTree 8` and `primeTree 9`.

## Main declarations

* `Papers.arxiv_2310_06071.isEdgeMetricGenerator_primeTree_endpoints`
* `Papers.arxiv_2310_06071.edgeMetricDim_primeTree`
* `Papers.arxiv_2310_06071.extDiff_doublyMetricDim_edgeMetricDim_three`
* `Papers.arxiv_2310_06071.extDiff_edgeMetricDim_doublyMetricDim_three`
* `Papers.arxiv_2310_06071.extDiff_doublyMetricDim_edgeMetricDim_bounds`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2310.06071`):
* Section 3, Property 2: `extDiff_doublyMetricDim_edgeMetricDim_three`,
  `extDiff_edgeMetricDim_doublyMetricDim_three`.
* Section 3, Theorem 7 and Figure 1:
  `isEdgeMetricGenerator_primeTree_endpoints`, `edgeMetricDim_primeTree`,
  `extDiff_doublyMetricDim_edgeMetricDim_bounds`, `primeTree_eight_edge_diff_witness`,
  `primeTree_nine_edge_diff_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06071

open SimpleGraph

/-! ### 1. Shortest-Path Distances and Edge Metric Dimension of `primeTree n` -/

section PrimeTreeEdgeMetric

private def primeTreeDist0 (n : ℕ) (w : Fin n) : ℕ :=
  let L := n - n / 2
  if w.val ≤ L then w.val else w.val - L + 1

private def primeTreeDist1 (n : ℕ) (w : Fin n) : ℕ :=
  let L := n - n / 2
  if w.val ≤ L then L - w.val else 2 * L - w.val + 1

private lemma primeTreeDist0_adj_le {n : ℕ} {a b : Fin n} (hab : (primeTree n).Adj a b) :
    primeTreeDist0 n b ≤ primeTreeDist0 n a + 1 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [primeTree_adj] at hab
  simp only [primeTreeDist0]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    split_ifs <;> omega

private lemma primeTreeDist1_adj_le {n : ℕ} {a b : Fin n} (hab : (primeTree n).Adj a b) :
    primeTreeDist1 n b ≤ primeTreeDist1 n a + 1 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [primeTree_adj] at hab
  simp only [primeTreeDist1]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    split_ifs <;> omega

private lemma walk_lipschitz_le {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (hf : ∀ ⦃a b : V⦄, G.Adj a b → f b ≤ f a + 1) :
    ∀ {u v : V} (p : G.Walk u v), f v ≤ f u + p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    have hq := walk_lipschitz_le f hf q
    have hstep := hf hadj
    rw [Walk.length_cons]
    omega

private lemma primeTree_dist_zero_spine_le {n : ℕ} (hn : 4 ≤ n) :
    ∀ k : ℕ, (hk : k < n) → k ≤ n - n / 2 → (primeTree n).dist ⟨0, by omega⟩ ⟨k, hk⟩ ≤ k
  | 0, hk, _ => by simp
  | k + 1, hk, hle => by
    have hprev := primeTree_dist_zero_spine_le hn k (by omega) (by omega)
    have hadj : (primeTree n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
      primeTree_adj.mpr (Or.inl ⟨rfl, hle⟩)
    have htri := (connected_primeTree (by omega)).dist_triangle (u := ⟨0, by omega⟩)
      (v := ⟨k, by omega⟩) (w := ⟨k + 1, hk⟩)
    have hd1 : (primeTree n).dist ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    omega

private lemma primeTree_dist_end_spine_le {n : ℕ} (hn : 4 ≤ n) :
    ∀ t : ℕ, t ≤ n - n / 2 →
      (primeTree n).dist ⟨n - n / 2, by omega⟩ ⟨n - n / 2 - t, by omega⟩ ≤ t
  | 0, _ => by simp
  | t + 1, hle => by
    have hprev := primeTree_dist_end_spine_le hn t (by omega)
    let a : Fin n := ⟨n - n / 2, by omega⟩
    let b : Fin n := ⟨n - n / 2 - t, by omega⟩
    let c : Fin n := ⟨n - n / 2 - (t + 1), by omega⟩
    have hadj : (primeTree n).Adj b c :=
      primeTree_adj.mpr (Or.inr (Or.inl ⟨by dsimp [b, c]; omega, by dsimp [b]; omega⟩))
    have htri := (connected_primeTree (by omega)).dist_triangle (u := a) (v := b) (w := c)
    have hd1 : (primeTree n).dist b c = 1 := dist_eq_one_iff_adj.mpr hadj
    change (primeTree n).dist a c ≤ t + 1
    calc
      (primeTree n).dist a c ≤ (primeTree n).dist a b + (primeTree n).dist b c := htri
      _ ≤ t + 1 := add_le_add hprev hd1.le

private lemma dist_primeTree_zero {n : ℕ} (hn : 4 ≤ n) (w : Fin n) :
    (primeTree n).dist ⟨0, by omega⟩ w = primeTreeDist0 n w := by
  have hconn := connected_primeTree (n := n) (by omega)
  refine le_antisymm ?_ ?_
  · have hw := w.isLt
    by_cases hle : w.val ≤ n - n / 2
    · have hsp : w = ⟨w.val, hw⟩ := Fin.ext rfl
      have hs := primeTree_dist_zero_spine_le hn w.val hw hle
      simpa [primeTreeDist0, hle, ← hsp] using hs
    · let k : ℕ := w.val - (n - n / 2)
      have hk_lt : k < n := by omega
      have hk_le : k ≤ n - n / 2 := by omega
      have hsp := primeTree_dist_zero_spine_le hn k hk_lt hk_le
      have hadj : (primeTree n).Adj ⟨k, hk_lt⟩ w :=
        primeTree_adj.mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp [k]; omega,
          by dsimp [k]; omega, by dsimp [k]; omega⟩)))
      have htri := hconn.dist_triangle (u := ⟨0, by omega⟩) (v := ⟨k, hk_lt⟩) (w := w)
      have hd1 : (primeTree n).dist ⟨k, hk_lt⟩ w = 1 := dist_eq_one_iff_adj.mpr hadj
      simp only [primeTreeDist0, hle, ite_false]
      omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨0, by omega⟩ w
    have hlip := walk_lipschitz_le (primeTreeDist0 n) (fun _ _ ↦ primeTreeDist0_adj_le) p
    have h0 : primeTreeDist0 n ⟨0, by omega⟩ = 0 := by simp [primeTreeDist0]
    omega

private lemma dist_primeTree_end {n : ℕ} (hn : 4 ≤ n) (w : Fin n) :
    (primeTree n).dist ⟨n - n / 2, by omega⟩ w = primeTreeDist1 n w := by
  have hconn := connected_primeTree (n := n) (by omega)
  refine le_antisymm ?_ ?_
  · have hw := w.isLt
    by_cases hle : w.val ≤ n - n / 2
    · have hsp : w = ⟨n - n / 2 - (n - n / 2 - w.val), by omega⟩ := Fin.ext (by dsimp; omega)
      have hs := primeTree_dist_end_spine_le hn (n - n / 2 - w.val) (by omega)
      rw [← hsp] at hs
      simpa [primeTreeDist1, hle] using hs
    · let k : ℕ := w.val - (n - n / 2)
      have hk_lt : k < n := by omega
      have hsp := primeTree_dist_end_spine_le hn (n - n / 2 - k) (by omega)
      have hkeq : (⟨n - n / 2 - (n - n / 2 - k), by omega⟩ : Fin n) = ⟨k, hk_lt⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hkeq] at hsp
      have hadj : (primeTree n).Adj ⟨k, hk_lt⟩ w :=
        primeTree_adj.mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp [k]; omega,
          by dsimp [k]; omega, by dsimp [k]; omega⟩)))
      have htri := hconn.dist_triangle (u := ⟨n - n / 2, by omega⟩) (v := ⟨k, hk_lt⟩) (w := w)
      have hd1 : (primeTree n).dist ⟨k, hk_lt⟩ w = 1 := dist_eq_one_iff_adj.mpr hadj
      simp only [primeTreeDist1, hle, ite_false]
      omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨n - n / 2, by omega⟩ w
    have hlip := walk_lipschitz_le (primeTreeDist1 n) (fun _ _ ↦ primeTreeDist1_adj_le) p
    have h0 : primeTreeDist1 n ⟨n - n / 2, by omega⟩ = 0 := by simp [primeTreeDist1]
    omega

private lemma edgeDist_primeTree_pair_inj {n : ℕ} (hn : 4 ≤ n)
    {a b c d : Fin n} (hab : (primeTree n).Adj a b) (hcd : (primeTree n).Adj c d)
    (h0 : (primeTree n).edgeDist ⟨0, by omega⟩ s(a, b) =
      (primeTree n).edgeDist ⟨0, by omega⟩ s(c, d))
    (h1 : (primeTree n).edgeDist ⟨n - n / 2, by omega⟩ s(a, b) =
      (primeTree n).edgeDist ⟨n - n / 2, by omega⟩ s(c, d)) :
    s(a, b) = s(c, d) := by
  simp only [edgeDist_mk, dist_primeTree_zero hn, dist_primeTree_end hn,
    primeTreeDist0, primeTreeDist1] at h0 h1
  wlog hab_lt : a.val < b.val generalizing a b
  · have hba : b.val < a.val := by
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact (hab_lt h).elim
      · exact (hab.ne (Fin.ext h)).elim
      · exact h
    have heq := this hab.symm
      (by simpa only [min_comm] using h0) (by simpa only [min_comm] using h1) hba
    exact Sym2.eq_swap.trans heq
  wlog hcd_lt : c.val < d.val generalizing c d
  · have hdc : d.val < c.val := by
      rcases lt_trichotomy c.val d.val with h | h | h
      · exact (hcd_lt h).elim
      · exact (hcd.ne (Fin.ext h)).elim
      · exact h
    have heq := this hcd.symm
      (by simpa only [min_comm] using h0) (by simpa only [min_comm] using h1) hdc
    exact heq.trans Sym2.eq_swap
  rw [primeTree_adj] at hab hcd
  have h1val : a.val = c.val ∧ b.val = d.val := by
    rcases hab with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
      rcases hcd with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ <;>
      try omega
    · split_ifs at h0 h1 <;> omega
    · split_ifs at h0 h1 <;> omega
    · split_ifs at h0 h1 <;> omega
    · split_ifs at h0 h1 <;> omega
  rw [Sym2.eq_iff]
  exact Or.inl ⟨Fin.ext h1val.1, Fin.ext h1val.2⟩

/-- For `4 ≤ n`, `{0, n - n / 2}` is an edge metric generator of `primeTree n`. -/
theorem isEdgeMetricGenerator_primeTree_endpoints {n : ℕ} (hn : 4 ≤ n) :
    (primeTree n).IsEdgeMetricGenerator
      (({⟨0, by omega⟩, ⟨n - n / 2, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
  rw [(connected_primeTree (n := n) (by omega)).isEdgeMetricGenerator_iff_dist]
  rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      by_contra hnot
      push Not at hnot
      have h0 := hnot ⟨0, by omega⟩ (by simp)
      have h1 := hnot ⟨n - n / 2, by omega⟩ (by simp)
      exact hne (Subtype.ext (edgeDist_primeTree_pair_inj hn hs₁ hs₂ h0 h1))

/-- For `4 ≤ n`, the edge metric dimension of `primeTree n` equals `2`. -/
theorem edgeMetricDim_primeTree {n : ℕ} (hn : 4 ≤ n) :
    (primeTree n).edgeMetricDim = 2 := by
  refine le_antisymm ?_ ?_
  · exact (edgeMetricDim_le_of_isEdgeMetricGenerator
      (isEdgeMetricGenerator_primeTree_endpoints hn)).trans Finset.card_le_two
  · have hdeg : 3 ≤ (primeTree n).maxDegree := by
      have h1 := degree_le_maxDegree (primeTree n) ⟨1, by omega⟩
      rw [degree_primeTree_one hn] at h1
      exact h1
    have hlog : 2 ≤ Nat.clog 2 (primeTree n).maxDegree :=
      (by decide : 2 ≤ Nat.clog 2 3).trans (Nat.clog_mono_right 2 hdeg)
    exact hlog.trans ((connected_primeTree (n := n) (by omega)).clog_maxDegree_le_edgeMetricDim)

end PrimeTreeEdgeMetric

/-! ### 2. Order-3 Extremal Differences and General Bounds for $\psi - \beta_E$ -/

section ExtremalEdgeDifferences

private lemma doublyMetricDim_sub_edgeMetricDim_three_le {G : SimpleGraph (Fin 3)}
    (hconn : G.Connected) :
    (G.doublyMetricDim : ℤ) - (G.edgeMetricDim : ℤ) ≤ 1 := by
  classical
  have hdeg : ∀ v : Fin 3, G.degree v ≤ 2 := fun v ↦
    Nat.le_of_lt_succ (by simpa [Fintype.card_fin] using G.degree_lt_card_verts v)
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
    ⟨⟨f⟩⟩ | ⟨_, ⟨f⟩⟩
  · rw [f.doublyMetricDim_eq, f.edgeMetricDim_eq,
      doublyMetricDim_pathGraph (by rw [Fintype.card_fin]; decide),
      edgeMetricDim_pathGraph (by rw [Fintype.card_fin])]
    decide
  · rw [f.doublyMetricDim_eq, f.edgeMetricDim_eq,
      doublyMetricDim_cycleGraph (by rw [Fintype.card_fin]),
      edgeMetricDim_cycleGraph (by rw [Fintype.card_fin])]
    decide

private lemma edgeMetricDim_sub_doublyMetricDim_three_le {G : SimpleGraph (Fin 3)}
    (hconn : G.Connected) :
    (G.edgeMetricDim : ℤ) - (G.doublyMetricDim : ℤ) ≤ 0 := by
  classical
  have hdeg : ∀ v : Fin 3, G.degree v ≤ 2 := fun v ↦
    Nat.le_of_lt_succ (by simpa [Fintype.card_fin] using G.degree_lt_card_verts v)
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
    ⟨⟨f⟩⟩ | ⟨_, ⟨f⟩⟩
  · rw [f.doublyMetricDim_eq, f.edgeMetricDim_eq,
      doublyMetricDim_pathGraph (by rw [Fintype.card_fin]; decide),
      edgeMetricDim_pathGraph (by rw [Fintype.card_fin])]
    decide
  · rw [f.doublyMetricDim_eq, f.edgeMetricDim_eq,
      doublyMetricDim_cycleGraph (by rw [Fintype.card_fin]),
      edgeMetricDim_cycleGraph (by rw [Fintype.card_fin])]
    decide

/-- At order `n = 3`, `extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim 3 = 1`. -/
theorem extDiff_doublyMetricDim_edgeMetricDim_three :
    extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim 3 = 1 := by
  refine extDiff_eq_of_bounds SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim
    (by decide) (connected_pathGraph.mpr (by decide) : (pathGraph 3).Connected) ?_ ?_
  · rw [doublyMetricDim_pathGraph (by decide), edgeMetricDim_pathGraph (by decide)]
    decide
  · intro H hH
    exact doublyMetricDim_sub_edgeMetricDim_three_le hH

/-- At order `n = 3`, `extDiff SimpleGraph.edgeMetricDim SimpleGraph.doublyMetricDim 3 = 0`. -/
theorem extDiff_edgeMetricDim_doublyMetricDim_three :
    extDiff SimpleGraph.edgeMetricDim SimpleGraph.doublyMetricDim 3 = 0 := by
  refine extDiff_eq_of_bounds SimpleGraph.edgeMetricDim SimpleGraph.doublyMetricDim
    (by decide) (connected_cycleGraph_add_one (n := 2) : (cycleGraph 3).Connected) ?_ ?_
  · rw [edgeMetricDim_cycleGraph (by decide), doublyMetricDim_cycleGraph (by decide)]
    decide
  · intro H hH
    exact edgeMetricDim_sub_doublyMetricDim_three_le hH

/-- For `4 ≤ n`,
`(n / 2 : ℤ) - 1 ≤ extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim n` and
`extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim n ≤ (n : ℤ) - 3`. -/
theorem extDiff_doublyMetricDim_edgeMetricDim_bounds {n : ℕ} (hn : 4 ≤ n) :
    ((n / 2 : ℕ) : ℤ) - 1 ≤ extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim n ∧
      extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim n ≤ (n : ℤ) - 3 := by
  constructor
  · have h := le_extDiff_of_connected SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim
      (connected_primeTree (n := n) (by omega))
    rw [doublyMetricDim_primeTree hn, edgeMetricDim_primeTree hn] at h
    omega
  · refine extDiff_le SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim (by omega) ?_
    classical
    intro G hG
    have h3n : 3 ≤ Nat.card (Fin n) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    have hpsi : G.doublyMetricDim ≤ n - 1 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
        hG.doublyMetricDim_le_card_sub_one h3n
    by_cases hmax : G.maxDegree ≤ 2
    · have hdeg : ∀ v : Fin n, G.degree v ≤ 2 := fun v ↦
        (G.degree_le_maxDegree v).trans hmax
      rcases hG.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
        ⟨⟨f⟩⟩ | ⟨_, ⟨f⟩⟩
      · rw [f.doublyMetricDim_eq, f.edgeMetricDim_eq,
          doublyMetricDim_pathGraph (by rw [Fintype.card_fin]; omega),
          edgeMetricDim_pathGraph (by rw [Fintype.card_fin]; omega)]
        omega
      · rw [f.doublyMetricDim_eq, f.edgeMetricDim_eq,
          doublyMetricDim_cycleGraph (by rw [Fintype.card_fin]; omega),
          edgeMetricDim_cycleGraph (by rw [Fintype.card_fin]; omega)]
        split_ifs <;> omega
    · have h3 : 3 ≤ G.maxDegree := by omega
      have hlog : 2 ≤ Nat.clog 2 G.maxDegree :=
        (by decide : 2 ≤ Nat.clog 2 3).trans (Nat.clog_mono_right 2 h3)
      have hedge : 2 ≤ G.edgeMetricDim := hlog.trans hG.clog_maxDegree_le_edgeMetricDim
      omega

end ExtremalEdgeDifferences

/-! ### 3. Benchmark Witnesses -/

section Witnesses

/-- Benchmark check on `primeTree 8`: `edgeMetricDim = 2` and difference `5 - 2 = 3`. -/
theorem primeTree_eight_edge_diff_witness :
    (primeTree 8).edgeMetricDim = 2 ∧
      ((primeTree 8).doublyMetricDim : ℤ) - ((primeTree 8).edgeMetricDim : ℤ) = 3 := by
  rw [edgeMetricDim_primeTree (by decide), doublyMetricDim_primeTree (by decide)]
  decide

/-- Benchmark check on `primeTree 9`: `edgeMetricDim = 2` and difference `5 - 2 = 3`. -/
theorem primeTree_nine_edge_diff_witness :
    (primeTree 9).edgeMetricDim = 2 ∧
      ((primeTree 9).doublyMetricDim : ℤ) - ((primeTree 9).edgeMetricDim : ℤ) = 3 := by
  rw [edgeMetricDim_primeTree (by decide), doublyMetricDim_primeTree (by decide)]
  decide

end Witnesses

end Papers.arxiv_2310_06071

