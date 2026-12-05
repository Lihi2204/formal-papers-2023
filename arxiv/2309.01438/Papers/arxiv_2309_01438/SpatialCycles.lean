/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang-Eon Han, "Essential concepts of
   digital topology (digital k-connectivity and k-adjacencis for digital products)",
   arXiv:2309.01438 (v1), https://arxiv.org/abs/2309.01438. Dedicated to the public domain (2023)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Digital.Category

import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_01438.PlanarCycles

/-!
# Spatial and Higher-Dimensional Lattice Cycle Lengths and $SC_{26}^{3, 5}$ Geometry

This module completes the classification of allowable lengths $l \ge 4$ of simple closed
$k(t, n)$-curves $SC_k^{n, l}$ across all dimensions $n \ge 2$ and adjacency parameters
$1 \le t \le n$ from Section 2 of Sang-Eon Han, *"Essential concepts of digital topology (digital
$k$-connectivity and $k$-adjacencis for digital products)"* (`arXiv:2309.01438v1`), and establishes
the edge-length lower bound on $3$-dimensional $26$-adjacency $5$-cycles $SC_{26}^{3, 5}$.

Specifically, we prove:
1. Non-existence of $SC_{18}^{3, 5}$ and the exact characterization of allowable cycle lengths of
   $SC_{18}^{3, l}$ in $(\mathbb{Z}^3, 18)$ ($4 \le l$ and $l \ne 5$).
2. Realizability of $SC_{32}^{4, 5}$ (`scFiveCycle4D32`) and the exact characterization of
   allowable cycle lengths in the $(t = 2, n \ge 4)$ regime ($4 \le l$) as well as the
   $3 \le t \le n$ regime ($4 \le l$).
3. The unified all-regime $(n \ge 2, 1 \le t \le n)$ simple closed curve length equivalence
   `exists_isSimpleClosedCurve_digitalGridGraph_iff` and the parity decomposition
   $l \in \{2a, 2a + 1\}$ with $a \ge 2$.
4. Universal edge geometry of $SC_{26}^{3, 5}$: every $\ell_\infty$-close distinct pair in any
   simple closed $5$-curve in $(\mathbb{Z}^3, 26)$ has $\ell_1$-distance at least $2$.

## Main declarations

* **Spatial $18$-adjacency cycle lengths ($n = 3$, $t = 2$)**:
  `Papers.«arxiv-2309.01438».not_exists_isSimpleClosedCurve_digitalGridGraph_three_two_five`,
  `Papers.«arxiv-2309.01438».exists_isSimpleClosedCurve_digitalGridGraph_three_two_iff`.
* **Higher-dimensional regimes ($t = 2, n \ge 4$ and $3 \le t \le n$), unified classification,
  and parity**:
  `Papers.«arxiv-2309.01438».scFiveCycle4D32`,
  `Papers.«arxiv-2309.01438».isSimpleClosedCurve_scFiveCycle4D32`,
  `Papers.«arxiv-2309.01438».exists_isSimpleClosedCurve_digitalGridGraph_two_of_four_le_iff`,
  `Papers.«arxiv-2309.01438».exists_isSimpleClosedCurve_digitalGridGraph_of_three_le_iff`,
  `Papers.«arxiv-2309.01438».exists_isSimpleClosedCurve_digitalGridGraph_iff`,
  `Papers.«arxiv-2309.01438».simpleClosedCurve_length_even_or_odd`.
* **Universal edge-length lower bound on $SC_{26}^{3, 5}$**:
  `Papers.«arxiv-2309.01438».two_le_intL1Dist_of_isSimpleClosedCurve_three_three_five`.

## Source correspondence

Corresponds to `arXiv:2309.01438v1` (`main.tex`, Section 2):
* `\label{s2}`, Equation (2.5) Case (4) ($k = 18$, $n = 3$, line 133):
  `not_exists_isSimpleClosedCurve_digitalGridGraph_three_two_five`,
  `exists_isSimpleClosedCurve_digitalGridGraph_three_two_iff`.
* `\label{s2}`, Equation (2.5) Case (5) ($3 \le t \le n$, lines 134–135), supplementary
  $(t = 2, n \ge 4)$ regime, and unified $(n, t)$ synthesis:
  `scFiveCycle4D32`, `isSimpleClosedCurve_scFiveCycle4D32`,
  `exists_isSimpleClosedCurve_digitalGridGraph_two_of_four_le_iff`,
  `exists_isSimpleClosedCurve_digitalGridGraph_of_three_le_iff`,
  `exists_isSimpleClosedCurve_digitalGridGraph_iff`.
* `\label{s2}`, Remark 2.1 parity decomposition $l \in \{2a, 2a + 1\}$ with $a \ge 2$ (line 138):
  `simpleClosedCurve_length_even_or_odd`.
-/

public section

namespace Papers.arxiv_2309_01438

open DigitalTopology

/-! ### 1. Non-Existence of $SC_{18}^{3, 5}$ and Allowable Lengths of $SC_{18}^{3, l}$ -/

section SpatialEighteenAdjacency

private lemma digitalGridGraph_three_two_adj_iff {p q : Fin 3 → ℤ} :
    (SimpleGraph.digitalGridGraph 3 2).Adj p q ↔
      (p 0 ≠ q 0 ∨ p 1 ≠ q 1 ∨ p 2 ≠ q 2) ∧
        -1 ≤ p 0 - q 0 ∧ p 0 - q 0 ≤ 1 ∧
        -1 ≤ p 1 - q 1 ∧ p 1 - q 1 ≤ 1 ∧
        -1 ≤ p 2 - q 2 ∧ p 2 - q 2 ≤ 1 ∧
        -2 ≤ (p 0 - q 0) + (p 1 - q 1) + (p 2 - q 2) ∧
        (p 0 - q 0) + (p 1 - q 1) + (p 2 - q 2) ≤ 2 ∧
        -2 ≤ (p 0 - q 0) + (p 1 - q 1) - (p 2 - q 2) ∧
        (p 0 - q 0) + (p 1 - q 1) - (p 2 - q 2) ≤ 2 ∧
        -2 ≤ (p 0 - q 0) - (p 1 - q 1) + (p 2 - q 2) ∧
        (p 0 - q 0) - (p 1 - q 1) + (p 2 - q 2) ≤ 2 ∧
        -2 ≤ (p 0 - q 0) - (p 1 - q 1) - (p 2 - q 2) ∧
        (p 0 - q 0) - (p 1 - q 1) - (p 2 - q 2) ≤ 2 := by
  rw [SimpleGraph.digitalGridGraph_adj, Combinatorics.Grid.intLInfDist_le_iff,
    Fin.forall_fin_succ, Fin.forall_fin_two]
  have hne : p ≠ q ↔ p 0 ≠ q 0 ∨ p 1 ≠ q 1 ∨ p 2 ≠ q 2 := by
    rw [ne_eq, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    tauto
  have hl1 : Combinatorics.Grid.intL1Dist p q =
      (p 0 - q 0).natAbs + (p 1 - q 1).natAbs + (p 2 - q 2).natAbs := by
    rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_three]
    rfl
  rw [hne, hl1]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  omega

private def coordCycleLen (s : Fin 5 → (Fin 3 → ℤ)) (k : Fin 3) : ℕ :=
  (s 0 k - s 1 k).natAbs + (s 1 k - s 2 k).natAbs + (s 2 k - s 3 k).natAbs +
    (s 3 k - s 4 k).natAbs + (s 4 k - s 0 k).natAbs

private lemma coordCycleLen_cases {x₀ x₁ x₂ x₃ x₄ : ℤ}
    (h01 : (x₀ - x₁).natAbs ≤ 1) (h12 : (x₁ - x₂).natAbs ≤ 1)
    (h23 : (x₂ - x₃).natAbs ≤ 1) (h34 : (x₃ - x₄).natAbs ≤ 1)
    (h40 : (x₄ - x₀).natAbs ≤ 1) :
    let L := (x₀ - x₁).natAbs + (x₁ - x₂).natAbs + (x₂ - x₃).natAbs +
      (x₃ - x₄).natAbs + (x₄ - x₀).natAbs
    L = 0 ∨ L = 2 ∨ L = 4 := by
  omega

private lemma coordCycleLen_eq_four_of_diag {x₀ x₁ x₂ x₃ x₄ : ℤ}
    (h01 : (x₀ - x₁).natAbs ≤ 1) (h12 : (x₁ - x₂).natAbs ≤ 1)
    (h23 : (x₂ - x₃).natAbs ≤ 1) (h34 : (x₃ - x₄).natAbs ≤ 1)
    (h40 : (x₄ - x₀).natAbs ≤ 1)
    (hdiag : (x₀ - x₂ ≤ -2 ∨ 2 ≤ x₀ - x₂) ∨ (x₂ - x₄ ≤ -2 ∨ 2 ≤ x₂ - x₄) ∨
      (x₄ - x₁ ≤ -2 ∨ 2 ≤ x₄ - x₁) ∨ (x₁ - x₃ ≤ -2 ∨ 2 ≤ x₁ - x₃) ∨
      (x₃ - x₀ ≤ -2 ∨ 2 ≤ x₃ - x₀)) :
    (x₀ - x₁).natAbs + (x₁ - x₂).natAbs + (x₂ - x₃).natAbs +
      (x₃ - x₄).natAbs + (x₄ - x₀).natAbs = 4 := by
  omega

private lemma not_five_clause_single_coord {x₀ x₁ x₂ x₃ x₄ : ℤ}
    (h01 : -1 ≤ x₀ - x₁ ∧ x₀ - x₁ ≤ 1) (h12 : -1 ≤ x₁ - x₂ ∧ x₁ - x₂ ≤ 1)
    (h23 : -1 ≤ x₂ - x₃ ∧ x₂ - x₃ ≤ 1) (h34 : -1 ≤ x₃ - x₄ ∧ x₃ - x₄ ≤ 1)
    (h40 : -1 ≤ x₄ - x₀ ∧ x₄ - x₀ ≤ 1) :
    ¬ (((x₀ - x₂ ≤ -2 ∨ 2 ≤ x₀ - x₂) ∨ (x₃ - x₀ ≤ -2 ∨ 2 ≤ x₃ - x₀)) ∧
        ((x₃ - x₀ ≤ -2 ∨ 2 ≤ x₃ - x₀) ∨ (x₁ - x₃ ≤ -2 ∨ 2 ≤ x₁ - x₃)) ∧
        ((x₁ - x₃ ≤ -2 ∨ 2 ≤ x₁ - x₃) ∨ (x₄ - x₁ ≤ -2 ∨ 2 ≤ x₄ - x₁)) ∧
        ((x₄ - x₁ ≤ -2 ∨ 2 ≤ x₄ - x₁) ∨ (x₂ - x₄ ≤ -2 ∨ 2 ≤ x₂ - x₄)) ∧
        ((x₂ - x₄ ≤ -2 ∨ 2 ≤ x₂ - x₄) ∨ (x₀ - x₂ ≤ -2 ∨ 2 ≤ x₀ - x₂))) := by
  omega

private lemma opp_diag_coord_two {s : Fin 5 → (Fin 3 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 s)
    (a b c : Fin 5) (hbc : (SimpleGraph.cycleGraph 5).Adj b c)
    (hab : ¬ (SimpleGraph.cycleGraph 5).Adj a b)
    (hac : ¬ (SimpleGraph.cycleGraph 5).Adj a c)
    (hne_ab : a ≠ b) (hne_ac : a ≠ c) (hne_bc : b ≠ c) :
    ∃ k : Fin 3, (s a k - s b k ≤ -2 ∨ 2 ≤ s a k - s b k) ∨
      (s c k - s a k ≤ -2 ∨ 2 ≤ s c k - s a k) := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs
  by_contra h
  simp only [not_exists, not_or, not_le] at h
  have hinf_ab : Combinatorics.Grid.intLInfDist (s a) (s b) ≤ 1 := by
    rw [Combinatorics.Grid.intLInfDist_le_iff]
    intro k; have hk := (h k).1; omega
  have hinf_ac : Combinatorics.Grid.intLInfDist (s a) (s c) ≤ 1 := by
    rw [Combinatorics.Grid.intLInfDist_le_iff]
    intro k; have hk := (h k).2; omega
  have hna_ab : ¬ (SimpleGraph.digitalGridGraph 3 2).Adj (s a) (s b) := mt (hs.2.2 a b).mp hab
  have hna_ac : ¬ (SimpleGraph.digitalGridGraph 3 2).Adj (s a) (s c) := mt (hs.2.2 a c).mp hac
  have hadj_bc : (SimpleGraph.digitalGridGraph 3 2).Adj (s b) (s c) := (hs.2.2 b c).mpr hbc
  have hl1_ab : 3 ≤ Combinatorics.Grid.intL1Dist (s a) (s b) := by
    by_contra hle2
    exact hna_ab (SimpleGraph.digitalGridGraph_adj.mpr ⟨hs.2.1.ne hne_ab, hinf_ab, by omega⟩)
  have hl1_ac : 3 ≤ Combinatorics.Grid.intL1Dist (s a) (s c) := by
    by_contra hle2
    exact hna_ac (SimpleGraph.digitalGridGraph_adj.mpr ⟨hs.2.1.ne hne_ac, hinf_ac, by omega⟩)
  rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
    Fin.sum_univ_three] at hl1_ab hl1_ac
  have hinf_bc : ∀ k : Fin 3, (s b k - s c k).natAbs ≤ 1 :=
    Combinatorics.Grid.intLInfDist_le_iff.mp (SimpleGraph.digitalGridGraph_adj.mp hadj_bc).2.1
  have hab0 := (h 0).1; have hab1 := (h 1).1; have hab2 := (h 2).1
  have hac0 := (h 0).2; have hac1 := (h 1).2; have hac2 := (h 2).2
  simp only [Pi.sub_apply] at hl1_ab hl1_ac
  have heq1_ab : (s a 0 - s b 0).natAbs = 1 ∧ (s a 1 - s b 1).natAbs = 1 ∧
      (s a 2 - s b 2).natAbs = 1 := by
    have b0 : (s a 0 - s b 0).natAbs ≤ 1 := by omega
    have b1 : (s a 1 - s b 1).natAbs ≤ 1 := by omega
    have b2 : (s a 2 - s b 2).natAbs ≤ 1 := by omega
    omega
  have heq1_ac : (s a 0 - s c 0).natAbs = 1 ∧ (s a 1 - s c 1).natAbs = 1 ∧
      (s a 2 - s c 2).natAbs = 1 := by
    have c0 : (s a 0 - s c 0).natAbs ≤ 1 := by omega
    have c1 : (s a 1 - s c 1).natAbs ≤ 1 := by omega
    have c2 : (s a 2 - s c 2).natAbs ≤ 1 := by omega
    omega
  have eq0 : s b 0 = s c 0 := by
    have hbc0 := hinf_bc 0; have p := heq1_ab.1; have q := heq1_ac.1; omega
  have eq1 : s b 1 = s c 1 := by
    have hbc1 := hinf_bc 1; have p := heq1_ab.2.1; have q := heq1_ac.2.1; omega
  have eq2 : s b 2 = s c 2 := by
    have hbc2 := hinf_bc 2; have p := heq1_ab.2.2; have q := heq1_ac.2.2; omega
  have heq_bc : s b = s c := by
    ext k
    fin_cases k
    · exact eq0
    · exact eq1
    · exact eq2
  exact hs.2.1.ne hne_bc heq_bc

private lemma edge_coord_le_one {s : Fin 5 → (Fin 3 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 s) (k : Fin 3) :
    (s 0 k - s 1 k).natAbs ≤ 1 ∧ (s 1 k - s 2 k).natAbs ≤ 1 ∧
      (s 2 k - s 3 k).natAbs ≤ 1 ∧ (s 3 k - s 4 k).natAbs ≤ 1 ∧
      (s 4 k - s 0 k).natAbs ≤ 1 := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs
  have e01 := Combinatorics.Grid.intLInfDist_le_iff.mp
    (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 0 1).mpr (by decide))).2.1 k
  have e12 := Combinatorics.Grid.intLInfDist_le_iff.mp
    (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 1 2).mpr (by decide))).2.1 k
  have e23 := Combinatorics.Grid.intLInfDist_le_iff.mp
    (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 2 3).mpr (by decide))).2.1 k
  have e34 := Combinatorics.Grid.intLInfDist_le_iff.mp
    (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 3 4).mpr (by decide))).2.1 k
  have e40 := Combinatorics.Grid.intLInfDist_le_iff.mp
    (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 4 0).mpr (by decide))).2.1 k
  exact ⟨e01, e12, e23, e34, e40⟩

private lemma sum_coordCycleLen_le_ten {s : Fin 5 → (Fin 3 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 s) :
    coordCycleLen s 0 + coordCycleLen s 1 + coordCycleLen s 2 ≤ 10 ∧
      (coordCycleLen s 0 + coordCycleLen s 1 + coordCycleLen s 2 = 10 →
        Combinatorics.Grid.intL1Dist (s 0) (s 1) = 2 ∧
          Combinatorics.Grid.intL1Dist (s 1) (s 2) = 2 ∧
          Combinatorics.Grid.intL1Dist (s 2) (s 3) = 2 ∧
          Combinatorics.Grid.intL1Dist (s 3) (s 4) = 2 ∧
          Combinatorics.Grid.intL1Dist (s 4) (s 0) = 2) := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs
  have l01 := (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 0 1).mpr (by decide))).2.2
  have l12 := (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 1 2).mpr (by decide))).2.2
  have l23 := (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 2 3).mpr (by decide))).2.2
  have l34 := (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 3 4).mpr (by decide))).2.2
  have l40 := (SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 4 0).mpr (by decide))).2.2
  have eq_sum : coordCycleLen s 0 + coordCycleLen s 1 + coordCycleLen s 2 =
      Combinatorics.Grid.intL1Dist (s 0) (s 1) + Combinatorics.Grid.intL1Dist (s 1) (s 2) +
        Combinatorics.Grid.intL1Dist (s 2) (s 3) + Combinatorics.Grid.intL1Dist (s 3) (s 4) +
        Combinatorics.Grid.intL1Dist (s 4) (s 0) := by
    simp only [coordCycleLen, Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
      Fin.sum_univ_three, Pi.sub_apply]
    omega
  omega

private lemma exists_two_coords_len_four {s : Fin 5 → (Fin 3 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 s) :
    (coordCycleLen s 0 = 4 ∧ coordCycleLen s 1 = 4) ∨
      (coordCycleLen s 0 = 4 ∧ coordCycleLen s 2 = 4) ∨
      (coordCycleLen s 1 = 4 ∧ coordCycleLen s 2 = 4) := by
  by_contra hnot
  have hc : ∀ k : Fin 3,
      coordCycleLen s k ≠ 4 →
        ¬ ((s 0 k - s 2 k ≤ -2 ∨ 2 ≤ s 0 k - s 2 k) ∨
            (s 2 k - s 4 k ≤ -2 ∨ 2 ≤ s 2 k - s 4 k) ∨
            (s 4 k - s 1 k ≤ -2 ∨ 2 ≤ s 4 k - s 1 k) ∨
            (s 1 k - s 3 k ≤ -2 ∨ 2 ≤ s 1 k - s 3 k) ∨
            (s 3 k - s 0 k ≤ -2 ∨ 2 ≤ s 3 k - s 0 k)) := by
    intro k hk4 hdiag
    obtain ⟨e01, e12, e23, e34, e40⟩ := edge_coord_le_one hs k
    exact hk4 (coordCycleLen_eq_four_of_diag e01 e12 e23 e34 e40 hdiag)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, ∀ j : Fin 3, j ≠ k₀ → coordCycleLen s j ≠ 4 := by
    by_cases h0 : coordCycleLen s 0 = 4
    · refine ⟨0, fun j hj h4 ↦ hnot ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · exact Or.inl ⟨h0, h4⟩
      · exact Or.inr (Or.inl ⟨h0, h4⟩)
    · by_cases h1 : coordCycleLen s 1 = 4
      · refine ⟨1, fun j hj h4 ↦ hnot ?_⟩
        fin_cases j
        · exact absurd h4 h0
        · exact absurd rfl hj
        · exact Or.inr (Or.inr ⟨h1, h4⟩)
      · refine ⟨2, fun j hj h4 ↦ ?_⟩
        fin_cases j
        · exact h0 h4
        · exact h1 h4
        · exact hj rfl
  have force_k₀ : ∀ {a b c : Fin 5},
      (∃ k : Fin 3, (s a k - s b k ≤ -2 ∨ 2 ≤ s a k - s b k) ∨
        (s c k - s a k ≤ -2 ∨ 2 ≤ s c k - s a k)) →
      (∀ k : Fin 3, k ≠ k₀ →
        ¬ ((s a k - s b k ≤ -2 ∨ 2 ≤ s a k - s b k) ∨
            (s c k - s a k ≤ -2 ∨ 2 ≤ s c k - s a k))) →
      (s a k₀ - s b k₀ ≤ -2 ∨ 2 ≤ s a k₀ - s b k₀) ∨
        (s c k₀ - s a k₀ ≤ -2 ∨ 2 ≤ s c k₀ - s a k₀) := by
    rintro a b c ⟨k, hk⟩ hother
    by_cases hkk : k = k₀
    · exact hkk ▸ hk
    · exact False.elim (hother k hkk hk)
  have c0 : (s 0 k₀ - s 2 k₀ ≤ -2 ∨ 2 ≤ s 0 k₀ - s 2 k₀) ∨
      (s 3 k₀ - s 0 k₀ ≤ -2 ∨ 2 ≤ s 3 k₀ - s 0 k₀) :=
    force_k₀ (opp_diag_coord_two hs 0 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) fun k hk h ↦
      hc k (hk₀ k hk) (h.elim Or.inl (fun h2 ↦ Or.inr (Or.inr (Or.inr (Or.inr h2)))))
  have c3 : (s 3 k₀ - s 0 k₀ ≤ -2 ∨ 2 ≤ s 3 k₀ - s 0 k₀) ∨
      (s 1 k₀ - s 3 k₀ ≤ -2 ∨ 2 ≤ s 1 k₀ - s 3 k₀) :=
    force_k₀ (opp_diag_coord_two hs 3 0 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) fun k hk h ↦
      hc k (hk₀ k hk) (h.elim (fun h1 ↦ Or.inr (Or.inr (Or.inr (Or.inr h1))))
        (fun h2 ↦ Or.inr (Or.inr (Or.inr (Or.inl h2)))))
  have c1 : (s 1 k₀ - s 3 k₀ ≤ -2 ∨ 2 ≤ s 1 k₀ - s 3 k₀) ∨
      (s 4 k₀ - s 1 k₀ ≤ -2 ∨ 2 ≤ s 4 k₀ - s 1 k₀) :=
    force_k₀ (opp_diag_coord_two hs 1 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) fun k hk h ↦
      hc k (hk₀ k hk) (h.elim (fun h1 ↦ Or.inr (Or.inr (Or.inr (Or.inl h1))))
        (fun h2 ↦ Or.inr (Or.inr (Or.inl h2))))
  have c4 : (s 4 k₀ - s 1 k₀ ≤ -2 ∨ 2 ≤ s 4 k₀ - s 1 k₀) ∨
      (s 2 k₀ - s 4 k₀ ≤ -2 ∨ 2 ≤ s 2 k₀ - s 4 k₀) :=
    force_k₀ (opp_diag_coord_two hs 4 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) fun k hk h ↦
      hc k (hk₀ k hk) (h.elim (fun h1 ↦ Or.inr (Or.inr (Or.inl h1)))
        (fun h2 ↦ Or.inr (Or.inl h2)))
  have c2 : (s 2 k₀ - s 4 k₀ ≤ -2 ∨ 2 ≤ s 2 k₀ - s 4 k₀) ∨
      (s 0 k₀ - s 2 k₀ ≤ -2 ∨ 2 ≤ s 0 k₀ - s 2 k₀) :=
    force_k₀ (opp_diag_coord_two hs 2 4 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) fun k hk h ↦
      hc k (hk₀ k hk) (h.elim (fun h1 ↦ Or.inr (Or.inl h1)) Or.inl)
  obtain ⟨e01, e12, e23, e34, e40⟩ := edge_coord_le_one hs k₀
  exact not_five_clause_single_coord (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨c0, c3, c1, c4, c2⟩

private lemma isSimpleClosedCurve_shift5 {G : SimpleGraph (Fin 3 → ℤ)}
    {s : Fin 5 → (Fin 3 → ℤ)} (c : Fin 5) (hs : G.IsSimpleClosedCurve 5 s) :
    G.IsSimpleClosedCurve 5 (fun i ↦ s (i + c)) := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs ⊢
  have hinj : Function.Injective (fun i : Fin 5 ↦ i + c) := add_left_injective c
  refine ⟨hs.1, hs.2.1.comp hinj, fun i j ↦ (hs.2.2 (i + c) (j + c)).trans ?_⟩
  fin_cases c <;> fin_cases i <;> fin_cases j <;> decide

private def allEdgesL1Two (s : Fin 5 → (Fin 3 → ℤ)) : Prop :=
  Combinatorics.Grid.intL1Dist (s 0) (s 1) = 2 ∧
    Combinatorics.Grid.intL1Dist (s 1) (s 2) = 2 ∧
    Combinatorics.Grid.intL1Dist (s 2) (s 3) = 2 ∧
    Combinatorics.Grid.intL1Dist (s 3) (s 4) = 2 ∧
    Combinatorics.Grid.intL1Dist (s 4) (s 0) = 2

private lemma allEdgesL1Two_shift5 {s : Fin 5 → (Fin 3 → ℤ)} (c : Fin 5)
    (hl : allEdgesL1Two s) : allEdgesL1Two (fun i ↦ s (i + c)) := by
  dsimp only [allEdgesL1Two] at hl ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := hl
  fin_cases c <;>
    exact ⟨by first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4,
      by first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4,
      by first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4,
      by first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4,
      by first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4⟩

private lemma xy_step_of_l1_two {p q : Fin 3 → ℤ}
    (hadj : (SimpleGraph.digitalGridGraph 3 2).Adj p q)
    (hl1 : Combinatorics.Grid.intL1Dist p q = 2) :
    (p 2 = q 2 → (p 0 - q 0 = 1 ∨ p 0 - q 0 = -1) ∧ (p 1 - q 1 = 1 ∨ p 1 - q 1 = -1)) ∧
      ((p 2 - q 2 = 1 ∨ p 2 - q 2 = -1) →
        (p 0 - q 0 = 1 ∧ p 1 = q 1) ∨ (p 0 - q 0 = -1 ∧ p 1 = q 1) ∨
          (p 0 = q 0 ∧ p 1 - q 1 = 1) ∨ (p 0 = q 0 ∧ p 1 - q 1 = -1)) := by
  have hinf := Combinatorics.Grid.intLInfDist_le_iff.mp
    (SimpleGraph.digitalGridGraph_adj.mp hadj).2.1
  have b0 := hinf 0; have b1 := hinf 1; have b2 := hinf 2
  rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_three] at hl1
  simp only [Pi.sub_apply] at b0 b1 b2 hl1
  omega

private lemma no_sc5_z_one_zero {w : Fin 5 → (Fin 3 → ℤ)}
    (hw : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 w)
    (hl : allEdgesL1Two w)
    (hz : w 0 2 = 1 ∧ w 1 2 = 0 ∧ w 2 2 = 0 ∧ w 3 2 = 0 ∧ w 4 2 = 0) : False := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hw
  have s01 := (xy_step_of_l1_two ((hw.2.2 0 1).mpr (by decide)) hl.1).2 (by omega)
  have s12 := (xy_step_of_l1_two ((hw.2.2 1 2).mpr (by decide)) hl.2.1).1 (by omega)
  have s23 := (xy_step_of_l1_two ((hw.2.2 2 3).mpr (by decide)) hl.2.2.1).1 (by omega)
  have s34 := (xy_step_of_l1_two ((hw.2.2 3 4).mpr (by decide)) hl.2.2.2.1).1 (by omega)
  have s40 := (xy_step_of_l1_two ((hw.2.2 4 0).mpr (by decide)) hl.2.2.2.2).2 (by omega)
  have hx_odd : w 1 0 - w 4 0 ≠ 0 ∧ w 1 0 - w 4 0 ≠ 2 ∧ w 1 0 - w 4 0 ≠ -2 := by
    have a := s12.1; have b := s23.1; have c := s34.1; omega
  have hy_odd : w 1 1 - w 4 1 ≠ 0 ∧ w 1 1 - w 4 1 ≠ 2 ∧ w 1 1 - w 4 1 ≠ -2 := by
    have a := s12.2; have b := s23.2; have c := s34.2; omega
  have h_sum : -2 ≤ (w 1 0 - w 4 0) + (w 1 1 - w 4 1) ∧
      (w 1 0 - w 4 0) + (w 1 1 - w 4 1) ≤ 2 ∧
      -2 ≤ (w 1 0 - w 4 0) - (w 1 1 - w 4 1) ∧
      (w 1 0 - w 4 1) - (w 1 0 - w 4 1) ≤ 0 := by
    clear s12 s23 s34 hx_odd hy_odd; omega
  have h_diff : -2 ≤ (w 1 0 - w 4 0) - (w 1 1 - w 4 1) ∧
      (w 1 0 - w 4 0) - (w 1 1 - w 4 1) ≤ 2 := by
    clear s12 s23 s34 hx_odd hy_odd h_sum; omega
  clear s01 s12 s23 s34 s40
  have hadj14 : (SimpleGraph.digitalGridGraph 3 2).Adj (w 1) (w 4) := by
    rw [digitalGridGraph_three_two_adj_iff]
    omega
  exact absurd ((hw.2.2 1 4).mp hadj14) (by decide)

private lemma no_sc5_z_two_ones {w : Fin 5 → (Fin 3 → ℤ)}
    (hw : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 w)
    (hl : allEdgesL1Two w)
    (hz : w 0 2 = 1 ∧ w 1 2 = 1 ∧ w 2 2 = 0 ∧ w 3 2 = 0 ∧ w 4 2 = 0) : False := by
  obtain ⟨ex01, ex12, ex23, ex34, ex40⟩ := edge_coord_le_one hw 0
  obtain ⟨ey01, ey12, ey23, ey34, ey40⟩ := edge_coord_le_one hw 1
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hw
  have s01 := (xy_step_of_l1_two ((hw.2.2 0 1).mpr (by decide)) hl.1).1 (by omega)
  have s12 := (xy_step_of_l1_two ((hw.2.2 1 2).mpr (by decide)) hl.2.1).2 (by omega)
  have s40 := (xy_step_of_l1_two ((hw.2.2 4 0).mpr (by decide)) hl.2.2.2.2).2 (by omega)
  have hna02 : ¬ (SimpleGraph.digitalGridGraph 3 2).Adj (w 0) (w 2) := by
    rw [hw.2.2 0 2]; decide
  have hna03 : ¬ (SimpleGraph.digitalGridGraph 3 2).Adj (w 0) (w 3) := by
    rw [hw.2.2 0 3]; decide
  have hna14 : ¬ (SimpleGraph.digitalGridGraph 3 2).Adj (w 1) (w 4) := by
    rw [hw.2.2 1 4]; decide
  have h234_x : -2 ≤ w 2 0 - w 4 0 ∧ w 2 0 - w 4 0 ≤ 2 := by omega
  have h234_y : -2 ≤ w 2 1 - w 4 1 ∧ w 2 1 - w 4 1 ≤ 2 := by omega
  have h23_bx : -1 ≤ w 2 0 - w 3 0 ∧ w 2 0 - w 3 0 ≤ 1 := by omega
  have h34_bx : -1 ≤ w 3 0 - w 4 0 ∧ w 3 0 - w 4 0 ≤ 1 := by omega
  have h23_by : -1 ≤ w 2 1 - w 3 1 ∧ w 2 1 - w 3 1 ≤ 1 := by omega
  have h34_by : -1 ≤ w 3 1 - w 4 1 ∧ w 3 1 - w 4 1 ≤ 1 := by omega
  clear ex01 ex12 ex23 ex34 ex40 ey01 ey12 ey23 ey34 ey40
  rcases s01 with ⟨dx01 | dx01, dy01 | dy01⟩ <;>
    rcases s12 with ⟨dx12, dy12⟩ | ⟨dx12, dy12⟩ | ⟨dx12, dy12⟩ | ⟨dx12, dy12⟩ <;>
    first
    | (apply hna02; rw [digitalGridGraph_three_two_adj_iff]; omega)
    | (rcases s40 with ⟨dx40, dy40⟩ | ⟨dx40, dy40⟩ | ⟨dx40, dy40⟩ | ⟨dx40, dy40⟩ <;>
        first
        | (apply hna14; rw [digitalGridGraph_three_two_adj_iff]; omega)
        | (apply hna03; rw [digitalGridGraph_three_two_adj_iff]; omega))

private def flipOneSubZIso :
    SimpleGraph.digitalGridGraph 3 2 ≃g SimpleGraph.digitalGridGraph 3 2 :=
  (digitalGridFlipCoordIso 2 2).trans (SimpleGraph.digitalGridTranslateIso 2 ![0, 0, 1])

private lemma intL1Dist_flipCoordTwo (p q : Fin 3 → ℤ) :
    Combinatorics.Grid.intL1Dist (digitalGridFlipCoordIso 2 2 p)
        (digitalGridFlipCoordIso 2 2 q) =
      Combinatorics.Grid.intL1Dist p q := by
  rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
    Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [digitalGridFlipCoordIso_apply, Pi.sub_apply]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [Function.update_of_ne h02, Function.update_of_ne h02,
    Function.update_of_ne h12, Function.update_of_ne h12,
    Function.update_self, Function.update_self]
  omega

private lemma intL1Dist_flipOneSubZIso (p q : Fin 3 → ℤ) :
    Combinatorics.Grid.intL1Dist (flipOneSubZIso p) (flipOneSubZIso q) =
      Combinatorics.Grid.intL1Dist p q := by
  simp only [flipOneSubZIso, RelIso.trans_apply, SimpleGraph.digitalGridTranslateIso_apply,
    Combinatorics.Grid.intL1Dist_add_right, intL1Dist_flipCoordTwo]

private lemma no_sc5_of_coordCycleLen_two {v : Fin 5 → (Fin 3 → ℤ)}
    (hv : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 v)
    (hv02 : v 0 2 = 0) (hv2_2 : coordCycleLen v 2 = 2) (hv_l1 : allEdgesL1Two v) : False := by
  have hy_ex : ∃ y : Fin 5 → (Fin 3 → ℤ),
      (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 y ∧ y 0 2 = 0 ∧
        0 ≤ y 1 2 + y 2 2 + y 3 2 + y 4 2 ∧ coordCycleLen y 2 = 2 ∧ allEdgesL1Two y := by
    by_cases hsum : 0 ≤ v 1 2 + v 2 2 + v 3 2 + v 4 2
    · exact ⟨v, hv, hv02, hsum, hv2_2, hv_l1⟩
    · refine ⟨digitalGridFlipCoordIso 2 2 ∘ v,
        isSimpleClosedCurve_comp_iso (digitalGridFlipCoordIso 2 2) hv, ?_, ?_, ?_, ?_⟩
      · simp [hv02]
      · simp only [Function.comp_apply, digitalGridFlipCoordIso_apply, Function.update_self]
        omega
      · dsimp only [coordCycleLen, Function.comp_apply]
        simp only [digitalGridFlipCoordIso_apply, Function.update_self]
        dsimp only [coordCycleLen] at hv2_2
        omega
      · dsimp only [allEdgesL1Two, Function.comp_apply]
        simp only [intL1Dist_flipCoordTwo]
        exact hv_l1
  obtain ⟨y, hy, hy02, hy_sum, hy2_2, hy_l1⟩ := hy_ex
  obtain ⟨ye01, ye12, ye23, ye34, ye40⟩ := edge_coord_le_one hy 2
  dsimp only [coordCycleLen] at hy2_2
  have bz1 : y 1 2 = 0 ∨ y 1 2 = 1 := by omega
  have bz2 : y 2 2 = 0 ∨ y 2 2 = 1 := by omega
  have bz3 : y 3 2 = 0 ∨ y 3 2 = 1 := by omega
  have bz4 : y 4 2 = 0 ∨ y 4 2 = 1 := by omega
  clear ye01 ye12 ye23 ye34 ye40 hy_sum
  have hy_flip_sc : (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5
      (flipOneSubZIso ∘ y) :=
    isSimpleClosedCurve_comp_iso flipOneSubZIso hy
  have hy_flip_l1 : allEdgesL1Two (flipOneSubZIso ∘ y) := by
    dsimp only [allEdgesL1Two, Function.comp_apply]
    simp only [intL1Dist_flipOneSubZIso]
    exact hy_l1
  have hfval : ∀ i : Fin 5, (flipOneSubZIso ∘ y) i 2 = 1 - y i 2 := by
    intro i
    simp only [Function.comp_apply, flipOneSubZIso, RelIso.trans_apply,
      SimpleGraph.digitalGridTranslateIso_apply, Pi.add_apply, digitalGridFlipCoordIso_apply,
      Function.update_self]
    change -y i 2 + 1 = 1 - y i 2
    omega
  have hf0 := hfval 0; have hf1 := hfval 1; have hf2 := hfval 2
  have hf3 := hfval 3; have hf4 := hfval 4
  rcases bz1 with z1 | z1 <;> rcases bz2 with z2 | z2 <;>
    rcases bz3 with z3 | z3 <;> rcases bz4 with z4 | z4
  · omega
  · exact no_sc5_z_one_zero (isSimpleClosedCurve_shift5 4 hy)
      (allEdgesL1Two_shift5 4 hy_l1) ⟨z4, hy02, z1, z2, z3⟩
  · exact no_sc5_z_one_zero (isSimpleClosedCurve_shift5 3 hy)
      (allEdgesL1Two_shift5 3 hy_l1) ⟨z3, z4, hy02, z1, z2⟩
  · exact no_sc5_z_two_ones (isSimpleClosedCurve_shift5 3 hy)
      (allEdgesL1Two_shift5 3 hy_l1) ⟨z3, z4, hy02, z1, z2⟩
  · exact no_sc5_z_one_zero (isSimpleClosedCurve_shift5 2 hy)
      (allEdgesL1Two_shift5 2 hy_l1) ⟨z2, z3, z4, hy02, z1⟩
  · omega
  · exact no_sc5_z_two_ones (isSimpleClosedCurve_shift5 2 hy)
      (allEdgesL1Two_shift5 2 hy_l1) ⟨z2, z3, z4, hy02, z1⟩
  · exact no_sc5_z_two_ones hy_flip_sc hy_flip_l1
      ⟨by omega, by omega, by omega, by omega, by omega⟩
  · exact no_sc5_z_one_zero (isSimpleClosedCurve_shift5 1 hy)
      (allEdgesL1Two_shift5 1 hy_l1) ⟨z1, z2, z3, z4, hy02⟩
  · omega
  · omega
  · omega
  · exact no_sc5_z_two_ones (isSimpleClosedCurve_shift5 1 hy)
      (allEdgesL1Two_shift5 1 hy_l1) ⟨z1, z2, z3, z4, hy02⟩
  · omega
  · exact no_sc5_z_two_ones (isSimpleClosedCurve_shift5 4 hy_flip_sc)
      (allEdgesL1Two_shift5 4 hy_flip_l1)
      ⟨hf4.trans (by omega), hf0.trans (by omega), hf1.trans (by omega),
       hf2.trans (by omega), hf3.trans (by omega)⟩
  · exact no_sc5_z_one_zero hy_flip_sc hy_flip_l1
      ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Non-existence of $SC_{18}^{3, 5}$**: the $3$-dimensional $18$-adjacency graph
`SimpleGraph.digitalGridGraph 3 2` contains no simple closed $5$-curve. -/
theorem not_exists_isSimpleClosedCurve_digitalGridGraph_three_two_five :
    ¬ ∃ s : Fin 5 → (Fin 3 → ℤ), (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 s := by
  rintro ⟨s₀, hs₀⟩
  have htwo := exists_two_coords_len_four hs₀
  obtain ⟨k₀, hperm_4⟩ : ∃ k₀ : Fin 3,
      ∀ j : Fin 3, j ≠ k₀ → coordCycleLen s₀ j = 4 := by
    rcases htwo with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · refine ⟨2, fun j hj ↦ ?_⟩
      fin_cases j
      · exact h0
      · exact h1
      · exact absurd rfl hj
    · refine ⟨1, fun j hj ↦ ?_⟩
      fin_cases j
      · exact h0
      · exact absurd rfl hj
      · exact h2
    · refine ⟨0, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · exact h1
      · exact h2
  have hu_ex : ∃ u : Fin 5 → (Fin 3 → ℤ),
      (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 u ∧
        coordCycleLen u 0 = 4 ∧ coordCycleLen u 1 = 4 := by
    refine ⟨SimpleGraph.digitalGridSwapCoordIso 2 (Equiv.swap k₀ 2) ∘ s₀,
      isSimpleClosedCurve_comp_iso (SimpleGraph.digitalGridSwapCoordIso 2 (Equiv.swap k₀ 2)) hs₀,
      ?_, ?_⟩
    · simp only [coordCycleLen, Function.comp_apply, SimpleGraph.digitalGridSwapCoordIso_apply,
        Equiv.symm_swap]
      exact hperm_4 _ (by fin_cases k₀ <;> decide)
    · simp only [coordCycleLen, Function.comp_apply, SimpleGraph.digitalGridSwapCoordIso_apply,
        Equiv.symm_swap]
      exact hperm_4 _ (by fin_cases k₀ <;> decide)
  obtain ⟨u, hu, hu0_4, hu1_4⟩ := hu_ex
  have hv_ex : ∃ v : Fin 5 → (Fin 3 → ℤ),
      (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 5 v ∧ v 0 = 0 ∧
        coordCycleLen v 0 = 4 ∧ coordCycleLen v 1 = 4 := by
    refine ⟨SimpleGraph.digitalGridTranslateIso 2 (-u 0) ∘ u,
      isSimpleClosedCurve_comp_iso (SimpleGraph.digitalGridTranslateIso 2 (-u 0)) hu, by simp,
      ?_, ?_⟩ <;>
    · simp only [coordCycleLen, Function.comp_apply, SimpleGraph.digitalGridTranslateIso_apply,
        Pi.add_apply, Pi.neg_apply, add_sub_add_right_eq_sub]
      assumption
  obtain ⟨v, hv, hv0, hv0_4, hv1_4⟩ := hv_ex
  obtain ⟨hsum_le, hsum_eq⟩ := sum_coordCycleLen_le_ten hv
  obtain ⟨e01, e12, e23, e34, e40⟩ := edge_coord_le_one hv 2
  have hv2_cases : coordCycleLen v 2 = 0 ∨ coordCycleLen v 2 = 2 := by
    have hc := coordCycleLen_cases e01 e12 e23 e34 e40
    dsimp only at hc
    change coordCycleLen v 2 = 0 ∨ coordCycleLen v 2 = 2 ∨ coordCycleLen v 2 = 4 at hc
    omega
  rcases hv2_cases with hv2_0 | hv2_2
  · have hz_zero : ∀ i : Fin 5, v i 2 = 0 := by
      have hv02 : v 0 2 = 0 := by simp [hv0]
      dsimp only [coordCycleLen] at hv2_0
      have hv12 : v 1 2 = 0 := by omega
      have hv22 : v 2 2 = 0 := by omega
      have hv32 : v 3 2 = 0 := by omega
      have hv42 : v 4 2 = 0 := by omega
      intro i
      fin_cases i
      · exact hv02
      · exact hv12
      · exact hv22
      · exact hv32
      · exact hv42
    let p : Fin 5 → (Fin 2 → ℤ) := fun i ↦ ![v i 0, v i 1]
    have hpad : zeroPadLattice ∘ p = v := by
      ext i j
      rw [Function.comp_apply, zeroPadLattice_def]
      fin_cases j
      · rfl
      · rfl
      · exact (hz_zero i).symm
    have hp : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 p := by
      rw [← hpad, SimpleGraph.isSimpleClosedCurve_iff] at hv
      rw [SimpleGraph.isSimpleClosedCurve_iff]
      refine ⟨hv.1, fun i j hij ↦ hv.2.1 (congrArg zeroPadLattice hij), fun i j ↦ ?_⟩
      rw [← digitalGridGraph_adj_zeroPadLattice (by decide : 2 ≤ 3)]
      exact hv.2.2 i j
    exact not_exists_isSimpleClosedCurve_digitalGridGraph_two_two_five ⟨p, hp⟩
  · exact no_sc5_of_coordCycleLen_two hv (by simp [hv0]) hv2_2 (hsum_eq (by omega))

/-- **Allowable lengths of $SC_{18}^{3, l}$ in $(\mathbb{Z}^3, 18)$**: a simple closed $18$-curve
of length $l$ exists in `SimpleGraph.digitalGridGraph 3 2` if and only if $4 \le l$ and
$l \ne 5$. -/
theorem exists_isSimpleClosedCurve_digitalGridGraph_three_two_iff (l : ℕ) :
    (∃ s : Fin l → (Fin 3 → ℤ), (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve l s) ↔
      4 ≤ l ∧ l ≠ 5 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(SimpleGraph.isSimpleClosedCurve_iff.mp hs).1, ?_⟩
    rintro rfl
    exact not_exists_isSimpleClosedCurve_digitalGridGraph_three_two_five ⟨s, hs⟩
  · intro hl
    obtain ⟨s, hs⟩ := (exists_isSimpleClosedCurve_digitalGridGraph_two_two_iff l).mpr hl
    exact ⟨zeroPadLattice ∘ s, isSimpleClosedCurve_zeroPadLattice (by decide : 2 ≤ 3) hs⟩

end SpatialEighteenAdjacency

/-! ### 2. Higher-Dimensional Regimes ($t = 2, n \ge 4$ and $3 \le t \le n$), Unified Synthesis,
and Parity -/

section HigherDimensionalCycles

/-- Explicit $5$-cycle in $(\mathbb{Z}^4, k(2, 4))$ ($32$-adjacency):
`![0, 0, 0, 0]`, `![1, 0, 0, 0]`, `![1, -1, 0, -1]`, `![0, -1, -1, -1]`, `![0, -1, -1, 0]`. -/
def scFiveCycle4D32 : Fin 5 → (Fin 4 → ℤ)
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0]
  | 2 => ![1, -1, 0, -1]
  | 3 => ![0, -1, -1, -1]
  | 4 => ![0, -1, -1, 0]

lemma scFiveCycle4D32_def :
    scFiveCycle4D32 = fun i ↦
      match i with
      | 0 => ![0, 0, 0, 0]
      | 1 => ![1, 0, 0, 0]
      | 2 => ![1, -1, 0, -1]
      | 3 => ![0, -1, -1, -1]
      | 4 => ![0, -1, -1, 0] := by
  rfl

@[simp, grind =]
lemma scFiveCycle4D32_zero : scFiveCycle4D32 0 = ![0, 0, 0, 0] := by rfl

@[simp, grind =]
lemma scFiveCycle4D32_one : scFiveCycle4D32 1 = ![1, 0, 0, 0] := by rfl

@[simp, grind =]
lemma scFiveCycle4D32_two : scFiveCycle4D32 2 = ![1, -1, 0, -1] := by rfl

@[simp, grind =]
lemma scFiveCycle4D32_three : scFiveCycle4D32 3 = ![0, -1, -1, -1] := by rfl

@[simp, grind =]
lemma scFiveCycle4D32_four : scFiveCycle4D32 4 = ![0, -1, -1, 0] := by rfl

/-- `scFiveCycle4D32` is a simple closed $5$-curve in `SimpleGraph.digitalGridGraph 4 2`
($32$-adjacency in $\mathbb{Z}^4$). -/
theorem isSimpleClosedCurve_scFiveCycle4D32 :
    (SimpleGraph.digitalGridGraph 4 2).IsSimpleClosedCurve 5 scFiveCycle4D32 := by
  rw [SimpleGraph.isSimpleClosedCurve_iff]
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [scFiveCycle4D32, funext_iff, Fin.forall_fin_succ]
  · fin_cases i <;> fin_cases j <;> decide

/-- **Allowable lengths of $SC_{k(2, n)}^{n, l}$ for $n \ge 4$**: in every dimension $n \ge 4$
with adjacency parameter $t = 2$, a simple closed curve of length $l$ exists in
`SimpleGraph.digitalGridGraph n 2` if and only if $4 \le l$. -/
theorem exists_isSimpleClosedCurve_digitalGridGraph_two_of_four_le_iff {n : ℕ} (hn : 4 ≤ n)
    (l : ℕ) :
    (∃ s : Fin l → (Fin n → ℤ), (SimpleGraph.digitalGridGraph n 2).IsSimpleClosedCurve l s) ↔
      4 ≤ l := by
  constructor
  · rintro ⟨_, hs⟩
    exact (SimpleGraph.isSimpleClosedCurve_iff.mp hs).1
  · intro hl4
    rcases eq_or_ne l 5 with rfl | hne5
    · exact ⟨zeroPadLattice ∘ scFiveCycle4D32,
        isSimpleClosedCurve_zeroPadLattice hn isSimpleClosedCurve_scFiveCycle4D32⟩
    · obtain ⟨s, hs⟩ :=
        (exists_isSimpleClosedCurve_digitalGridGraph_two_two_iff l).mpr ⟨hl4, hne5⟩
      exact ⟨zeroPadLattice ∘ s, isSimpleClosedCurve_zeroPadLattice (by omega : 2 ≤ n) hs⟩

/-- **Allowable lengths of $SC_{k(t, n)}^{n, l}$ for $3 \le t \le n$**: whenever $3 \le t \le n$,
a simple closed curve of length $l$ exists in `SimpleGraph.digitalGridGraph n t` if and only if
$4 \le l$. -/
theorem exists_isSimpleClosedCurve_digitalGridGraph_of_three_le_iff {n t : ℕ} (ht : 3 ≤ t)
    (htn : t ≤ n) (l : ℕ) :
    (∃ s : Fin l → (Fin n → ℤ), (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) ↔
      4 ≤ l := by
  constructor
  · rintro ⟨_, hs⟩
    exact (SimpleGraph.isSimpleClosedCurve_iff.mp hs).1
  · intro hl4
    rcases eq_or_ne l 5 with rfl | hne5
    · exact ⟨zeroPadLattice ∘ scFiveCycle3D,
        isSimpleClosedCurve_zeroPadLattice_of_max (ht.trans htn) ht
          isSimpleClosedCurve_scFiveCycle3D⟩
    · obtain ⟨s, hs⟩ :=
        (exists_isSimpleClosedCurve_digitalGridGraph_two_two_iff l).mpr ⟨hl4, hne5⟩
      exact ⟨zeroPadLattice ∘ s,
        isSimpleClosedCurve_zeroPadLattice_of_max (by omega : 2 ≤ n) (by omega : 2 ≤ t) hs⟩

/-- **Complete classification of allowable simple closed curve lengths** across all dimensions
$n \ge 2$ and adjacency parameters $1 \le t \le n$. -/
theorem exists_isSimpleClosedCurve_digitalGridGraph_iff {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (l : ℕ) :
    (∃ s : Fin l → (Fin n → ℤ), (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) ↔
      4 ≤ l ∧ (t = 1 → Even l) ∧ (n = 2 ∧ t = 1 → l ≠ 6) ∧
        ((n = 2 ∨ n = 3) ∧ t = 2 → l ≠ 5) := by
  rcases eq_or_ne t 1 with rfl | ht_ne1
  · rcases eq_or_ne n 2 with rfl | hn_ne2
    · rw [exists_isSimpleClosedCurve_digitalGridGraph_two_one_iff]
      tauto
    · rw [exists_isSimpleClosedCurve_digitalGridGraph_one_iff (by omega)]
      simp [hn_ne2]
  · rcases eq_or_ne t 2 with rfl | ht_ne2
    · rcases eq_or_ne n 2 with rfl | hn_ne2
      · rw [exists_isSimpleClosedCurve_digitalGridGraph_two_two_iff]
        simp
      · rcases eq_or_ne n 3 with rfl | hn_ne3
        · rw [exists_isSimpleClosedCurve_digitalGridGraph_three_two_iff]
          simp
        · rw [exists_isSimpleClosedCurve_digitalGridGraph_two_of_four_le_iff (by omega)]
          simp [hn_ne2, hn_ne3]
    · rw [exists_isSimpleClosedCurve_digitalGridGraph_of_three_le_iff (by omega) htn]
      simp [ht_ne1, ht_ne2]

/-- Every simple closed curve of length $l$ in `SimpleGraph.digitalGridGraph n t` satisfies
$l = 2a$ or $l = 2a + 1$ for some natural number $a \ge 2$. -/
theorem simpleClosedCurve_length_even_or_odd {n t l : ℕ} {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) :
    ∃ a : ℕ, 2 ≤ a ∧ (l = 2 * a ∨ l = 2 * a + 1) := by
  have hl4 : 4 ≤ l := (SimpleGraph.isSimpleClosedCurve_iff.mp hs).1
  exact ⟨l / 2, by omega, by omega⟩

end HigherDimensionalCycles

/-! ### 3. Universal Edge-Length Lower Bound on $SC_{26}^{3, 5}$ -/

section SpatialTwentySixFiveCycleGeometry

private lemma two_le_intL1Dist_zero_one_of_sc5_three_three {s : Fin 5 → (Fin 3 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 3 3).IsSimpleClosedCurve 5 s) :
    2 ≤ Combinatorics.Grid.intL1Dist (s 0) (s 1) := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs
  by_contra hlt
  have hne01 : s 0 ≠ s 1 := hs.2.1.ne (by decide)
  have hl1_eq1 : Combinatorics.Grid.intL1Dist (s 0) (s 1) = 1 := by
    have h0 : Combinatorics.Grid.intL1Dist (s 0) (s 1) ≠ 0 :=
      mt Combinatorics.Grid.intL1Dist_eq_zero_iff.mp hne01
    omega
  have hadj40 := SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 4 0).mpr (by decide))
  have hadj12 := SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 1 2).mpr (by decide))
  have hadj23 := SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 2 3).mpr (by decide))
  have hadj34 := SimpleGraph.digitalGridGraph_adj.mp ((hs.2.2 3 4).mpr (by decide))
  have hinf40 := Combinatorics.Grid.intLInfDist_le_iff.mp hadj40.2.1
  have hinf12 := Combinatorics.Grid.intLInfDist_le_iff.mp hadj12.2.1
  have hinf23 := Combinatorics.Grid.intLInfDist_le_iff.mp hadj23.2.1
  have hinf34 := Combinatorics.Grid.intLInfDist_le_iff.mp hadj34.2.1
  have hninf02 : ¬ Combinatorics.Grid.intLInfDist (s 0) (s 2) ≤ 1 := by
    intro hinf
    have hadj : (SimpleGraph.digitalGridGraph 3 3).Adj (s 0) (s 2) :=
      SimpleGraph.digitalGridGraph_adj.mpr ⟨hs.2.1.ne (by decide), hinf,
        (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist (s 0) (s 2)).trans (by omega)⟩
    exact absurd ((hs.2.2 0 2).mp hadj) (by decide)
  have hninf41 : ¬ Combinatorics.Grid.intLInfDist (s 4) (s 1) ≤ 1 := by
    intro hinf
    have hadj : (SimpleGraph.digitalGridGraph 3 3).Adj (s 4) (s 1) :=
      SimpleGraph.digitalGridGraph_adj.mpr ⟨hs.2.1.ne (by decide), hinf,
        (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist (s 4) (s 1)).trans (by omega)⟩
    exact absurd ((hs.2.2 4 1).mp hadj) (by decide)
  have hcoord : ∀ c : Fin 3,
      (s 0 c - s 1 c).natAbs = 1 →
      (∀ c' : Fin 3, c' ≠ c → s 0 c' = s 1 c') → False := by
    intro c hc hother
    have hc2 : ¬ (s 0 c - s 2 c).natAbs ≤ 1 := by
      intro hle
      apply hninf02
      rw [Combinatorics.Grid.intLInfDist_le_iff]
      intro c'
      by_cases hcc : c' = c
      · subst hcc; exact hle
      · rw [hother c' hcc]; exact hinf12 c'
    have hc4 : ¬ (s 4 c - s 1 c).natAbs ≤ 1 := by
      intro hle
      apply hninf41
      rw [Combinatorics.Grid.intLInfDist_le_iff]
      intro c'
      by_cases hcc : c' = c
      · subst hcc; exact hle
      · rw [← hother c' hcc]; exact hinf40 c'
    have h40 := hinf40 c
    have h12 := hinf12 c
    have h23 := hinf23 c
    have h34 := hinf34 c
    generalize s 0 c = u0, s 1 c = u1, s 2 c = u2, s 3 c = u3, s 4 c = u4 at *
    omega
  rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_three]
    at hl1_eq1
  simp only [Fin.isValue, Pi.sub_apply] at hl1_eq1
  by_cases h0 : (s 0 0 - s 1 0).natAbs = 1
  · exact hcoord 0 h0 fun c' hc' ↦ by fin_cases c' <;> simp_all <;> omega
  · by_cases h1 : (s 0 1 - s 1 1).natAbs = 1
    · exact hcoord 1 h1 fun c' hc' ↦ by fin_cases c' <;> simp_all <;> omega
    · have h2 : (s 0 2 - s 1 2).natAbs = 1 := by omega
      exact hcoord 2 h2 fun c' hc' ↦ by fin_cases c' <;> simp_all <;> omega

/-- Every edge of any spatial $26$-adjacency $5$-cycle $SC_{26}^{3, 5}$ has $\ell_1$-length at
least $2$: for any `s : Fin 5 → (Fin 3 → ℤ)` satisfying `IsSimpleClosedCurve 5 s` in
`SimpleGraph.digitalGridGraph 3 3`, any two distinct $\ell_\infty$-close points `s i ≠ s j`
satisfy `2 ≤ intL1Dist (s i) (s j)`. -/
theorem two_le_intL1Dist_of_isSimpleClosedCurve_three_three_five {s : Fin 5 → (Fin 3 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 3 3).IsSimpleClosedCurve 5 s) {i j : Fin 5}
    (hne : s i ≠ s j) (hinf : Combinatorics.Grid.intLInfDist (s i) (s j) ≤ 1) :
    2 ≤ Combinatorics.Grid.intL1Dist (s i) (s j) := by
  have hadj_ij : (SimpleGraph.digitalGridGraph 3 3).Adj (s i) (s j) :=
    SimpleGraph.digitalGridGraph_adj.mpr ⟨hne, hinf,
      (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist (s i) (s j)).trans (by omega)⟩
  have hcyc : (SimpleGraph.cycleGraph 5).Adj i j :=
    ((SimpleGraph.isSimpleClosedCurve_iff.mp hs).2.2 i j).mp hadj_ij
  have h01 := two_le_intL1Dist_zero_one_of_sc5_three_three hs
  have h12 := two_le_intL1Dist_zero_one_of_sc5_three_three (isSimpleClosedCurve_shift5 1 hs)
  have h23 := two_le_intL1Dist_zero_one_of_sc5_three_three (isSimpleClosedCurve_shift5 2 hs)
  have h34 := two_le_intL1Dist_zero_one_of_sc5_three_three (isSimpleClosedCurve_shift5 3 hs)
  have h40 := two_le_intL1Dist_zero_one_of_sc5_three_three (isSimpleClosedCurve_shift5 4 hs)
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd hcyc (by decide)
    | exact h01
    | exact Combinatorics.Grid.intL1Dist_comm (s 0) (s 1) ▸ h01
    | exact h12
    | exact Combinatorics.Grid.intL1Dist_comm (s 1) (s 2) ▸ h12
    | exact h23
    | exact Combinatorics.Grid.intL1Dist_comm (s 2) (s 3) ▸ h23
    | exact h34
    | exact Combinatorics.Grid.intL1Dist_comm (s 3) (s 4) ▸ h34
    | exact h40
    | exact Combinatorics.Grid.intL1Dist_comm (s 4) (s 0) ▸ h40

end SpatialTwentySixFiveCycleGeometry

end Papers.arxiv_2309_01438
