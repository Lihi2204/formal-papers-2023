module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyi Huang, Kinkar Chandra Das, Shunlai
   Zhu, "Toughness and normalized Laplacian eigenvalues of graphs", arXiv:2301.02981,
   https://arxiv.org/abs/2301.02981v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2301_02981.Defs

/-!
# Counterexamples and Boundary Witnesses for Statement Discrepancies

This module formalizes concrete finite simple-graph witnesses under standard Lean axioms
documenting two statement discrepancies in `arXiv:2301.02981v1`:

1. **Omitted zero-crossing-edge hypothesis (`disjointSetsCounterexampleGraph`,
   `disjointSets_literal_counterexample`)**: the 7-vertex connected non-complete graph with
   undirected edge set $\{(0,1), (0,2), (0,3), (0,4), (1,5), (1,6), (2,5), (3,6)\}$, singleton
   disconnecting vertex cut $S = \{0\}$ ($\omega_{G - S} = 2$, leaving isolated vertex $4$ and
   connected component $\{1, 2, 3, 5, 6\}$), and disjoint complement partition
   $X = \{1, 2, 4\}$, $Y = \{3, 5, 6\}$ ($|X| = |Y| = 3$, with crossing edges between $X$ and $Y$).
   Exact rational $LDL^\top$ sum-of-squares certificates establish
   $\mu_1^G < \frac{28}{5}$ and $\frac{4}{5} < \mu_6^G$, so $\mu_1^G < 7 \mu_6^G$ and both
   stated inequalities
   $|X| \le \frac{\mu_1^G - \mu_{n-1}^G}{2 \mu_1^G} n$ and
   $|S| \ge \frac{2 \mu_{n-1}^G}{\mu_1^G - \mu_{n-1}^G} |X|$ fail strictly when $e_{X, Y} = 0$ is
   omitted.
2. **Complete-graph boundary witness on $K_3$ (`completeGraph_fin_three_boundary_witness`)**:
   the complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`) is connected with $\tau_{K_3} = \infty$
   (`K₃.toughness = ⊤`) and $\mu_1^{K_3} = \mu_2^{K_3} = 3$, so the denominator
   $\mu_1^G - \mu_{n-1}^G$ vanishes and equality $\mu_{n-1}^G = \frac{\tau_G}{\tau_G + 1} \mu_1^G$
   holds under the continuous extension $\infty / (\infty + 1) = 1$ (`tauRatio ⊤ = 1`), whereas
   $\delta_{K_3} = 2$ violates $\delta \le n - 2$ and $K_3$ is not isomorphic to any join
   $H \vee m K_1$ with $m \ge 2$.

## Main declarations

- `Papers.arxiv_2301_02981.disjointSetsCounterexampleGraph`,
  `Papers.arxiv_2301_02981.disjointSetsCut`,
  `Papers.arxiv_2301_02981.disjointSetsX`,
  `Papers.arxiv_2301_02981.disjointSetsY`.
- `Papers.arxiv_2301_02981.compCount_disjointSetsCounterexampleGraph_cut`,
  `Papers.arxiv_2301_02981.exists_crossing_edge_disjointSetsX_disjointSetsY`,
  `Papers.arxiv_2301_02981.maxLapEigenvalue_disjointSetsCounterexampleGraph_lt`,
  `Papers.arxiv_2301_02981.algebraicConnectivity_disjointSetsCounterexampleGraph_gt`,
  `Papers.arxiv_2301_02981.disjointSets_literal_counterexample`,
  `Papers.arxiv_2301_02981.disjointSets_bot_fin_two_counterexample`,
  `Papers.arxiv_2301_02981.disjointSets_disconnected_equality_counterexample`.
- `Papers.arxiv_2301_02981.completeGraph_fin_three_boundary_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02981v1`):
- Section 1, Theorem 1.2 (Equation (2), lines 143–145), Theorem 1.3 (lines 151–153), and
  Corollary 1.1 (lines 156–159): `completeGraph_fin_three_boundary_witness`.
- Section 2, Lemma 2.8 (lines 236–242):
  `disjointSetsCounterexampleGraph`, `disjointSetsCut`, `disjointSetsX`, `disjointSetsY`,
  `disjointSets_literal_counterexample`, `disjointSets_bot_fin_two_counterexample`,
  `disjointSets_disconnected_equality_counterexample`.

## Formalization notes

- **Lemma 2.8 (`main.tex` lines 236–242, `arXiv:2301.02981v1`)**:
  omits both the separation hypothesis $e_{X, Y} = 0$ requiring that no edges of $G$ cross between
  $X$ and $Y$ (which holds in the cited result of Gu and Haemers and in the Section 3 application
  where $X$ and $Y$ are unions of connected components of $G - S$) and connectedness of $G$.
  Without $e_{X, Y} = 0$, a partition $V_G \setminus S = X \cup Y$ of the complement of a
  disconnecting cut $S$ can split a single connected component of $G - S$, and
  `disjointSets_literal_counterexample` shows that both stated bounds fail strictly on
  `disjointSetsCounterexampleGraph`. Even when $e_{X, Y} = 0$, without connectedness of $G$, the
  first bound fails on edgeless graphs (`disjointSets_bot_fin_two_counterexample`) and the
  $|X| = |Y|$ equality implication of the second bound fails on disconnected graphs with an edge
  (`disjointSets_disconnected_equality_counterexample`).
- **Theorem 1.2 (Equation (2)) and Corollary 1.1 (`main.tex` lines 143–159,
  `arXiv:2301.02981v1`)**: on complete graphs $G = K_n$ ($n \ge 2$), which are connected and have
  $\tau_{K_n} = \infty$ by the convention on line 116, $\mu_1^{K_n} = \mu_{n-1}^{K_n} = n$. Thus
  the denominator $\mu_1^G - \mu_{n-1}^G$ in Equation (2) vanishes unless $G \not\cong K_n$ is
  assumed, and in Corollary 1.1 the natural limit $\tau_G / (\tau_G + 1) = 1$ at $\tau_G = \infty$
  yields equality $\mu_{n-1}^{K_n} = n = 1 \cdot n$ even though $\delta_{K_n} = n - 1 > n - 2$
  places $K_n$ outside the stated extremal family $H \vee (n - \delta) K_1$ with
  $1 \le \delta \le n - 2$ (`completeGraph_fin_three_boundary_witness`).
-/

public section

namespace Papers.arxiv_2301_02981

open Finset Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Omitted Separation Hypothesis Witness on 7 Vertices -/

/-- The 7-vertex simple graph with undirected edge set
`{(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (3, 6)}`, serving as a counterexample
when the zero-crossing-edge hypothesis between disjoint parts `X` and `Y` of `V \ S` is omitted. -/
@[nolint defsWithUnderscore]
def disjointSetsCounterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
    (u = 1 ∧ (v = 5 ∨ v = 6)) ∨
    (v = 1 ∧ (u = 5 ∨ u = 6)) ∨
    (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5) ∨
    (u = 3 ∧ v = 6) ∨ (v = 3 ∧ u = 6)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional expansion of the adjacency relation of `disjointSetsCounterexampleGraph`. -/
theorem disjointSetsCounterexampleGraph_def :
    disjointSetsCounterexampleGraph.Adj = fun u v ↦
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
      (u = 1 ∧ (v = 5 ∨ v = 6)) ∨
      (v = 1 ∧ (u = 5 ∨ u = 6)) ∨
      (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5) ∨
      (u = 3 ∧ v = 6) ∨ (v = 3 ∧ u = 6) := by
  rfl

/-- Pointwise adjacency characterization for `disjointSetsCounterexampleGraph`. -/
@[simp, grind =]
theorem disjointSetsCounterexampleGraph_adj {u v : Fin 7} :
    disjointSetsCounterexampleGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
      (u = 1 ∧ (v = 5 ∨ v = 6)) ∨
      (v = 1 ∧ (u = 5 ∨ u = 6)) ∨
      (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5) ∨
      (u = 3 ∧ v = 6) ∨ (v = 3 ∧ u = 6) := by
  rfl

/-- Decidable adjacency instance for `disjointSetsCounterexampleGraph`. -/
private instance instDecidableRelDisjointSetsCounterexampleGraphAdj :
    DecidableRel disjointSetsCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
    (u = 1 ∧ (v = 5 ∨ v = 6)) ∨
    (v = 1 ∧ (u = 5 ∨ u = 6)) ∨
    (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5) ∨
    (u = 3 ∧ v = 6) ∨ (v = 3 ∧ u = 6)))

/-- The singleton disconnecting vertex cut `{0}` of `disjointSetsCounterexampleGraph`. -/
@[nolint defsWithUnderscore]
def disjointSetsCut : Finset (Fin 7) := {0}

/-- Definitional expansion of `disjointSetsCut`. -/
theorem disjointSetsCut_def : disjointSetsCut = ({0} : Finset (Fin 7)) := by rfl

/-- Membership characterization for `disjointSetsCut`. -/
@[simp, grind =]
theorem mem_disjointSetsCut {v : Fin 7} : v ∈ disjointSetsCut ↔ v = 0 := by
  simp [disjointSetsCut_def]

/-- The subset `{1, 2, 4}` in the complement partition of `disjointSetsCut`. -/
@[nolint defsWithUnderscore]
def disjointSetsX : Finset (Fin 7) := {1, 2, 4}

/-- Definitional expansion of `disjointSetsX`. -/
theorem disjointSetsX_def : disjointSetsX = ({1, 2, 4} : Finset (Fin 7)) := by rfl

/-- Membership characterization for `disjointSetsX`. -/
@[simp, grind =]
theorem mem_disjointSetsX {v : Fin 7} : v ∈ disjointSetsX ↔ v = 1 ∨ v = 2 ∨ v = 4 := by
  simp [disjointSetsX_def]

/-- The subset `{3, 5, 6}` in the complement partition of `disjointSetsCut`. -/
@[nolint defsWithUnderscore]
def disjointSetsY : Finset (Fin 7) := {3, 5, 6}

/-- Definitional expansion of `disjointSetsY`. -/
theorem disjointSetsY_def : disjointSetsY = ({3, 5, 6} : Finset (Fin 7)) := by rfl

/-- Membership characterization for `disjointSetsY`. -/
@[simp, grind =]
theorem mem_disjointSetsY {v : Fin 7} : v ∈ disjointSetsY ↔ v = 3 ∨ v = 5 ∨ v = 6 := by
  simp [disjointSetsY_def]

private lemma connected_disjointSetsCounterexampleGraph :
    disjointSetsCounterexampleGraph.Connected := by
  have hreach0 : ∀ v : Fin 7, disjointSetsCounterexampleGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact (by decide : disjointSetsCounterexampleGraph.Adj 0 1).reachable
    · exact (by decide : disjointSetsCounterexampleGraph.Adj 0 2).reachable
    · exact (by decide : disjointSetsCounterexampleGraph.Adj 0 3).reachable
    · exact (by decide : disjointSetsCounterexampleGraph.Adj 0 4).reachable
    · exact (by decide : disjointSetsCounterexampleGraph.Adj 0 1).reachable.trans
        (by decide : disjointSetsCounterexampleGraph.Adj 1 5).reachable
    · exact (by decide : disjointSetsCounterexampleGraph.Adj 0 1).reachable.trans
        (by decide : disjointSetsCounterexampleGraph.Adj 1 6).reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

private lemma disjointSetsCounterexampleGraph_ne_top :
    disjointSetsCounterexampleGraph ≠ ⊤ := fun htop ↦
  absurd (show disjointSetsCounterexampleGraph.Adj 1 2 by rw [htop]; decide) (by decide)

private lemma isDisconnectCut_disjointSetsCut :
    IsDisconnectCut disjointSetsCounterexampleGraph disjointSetsCut := by
  have hcard : disjointSetsCut.card + 2 ≤ Fintype.card (Fin 7) := by
    rw [disjointSetsCut_def]; decide
  rw [isDisconnectCut_iff_not_connected_induce_compl hcard]
  intro hconn
  have h4 : (4 : Fin 7) ∈ ((disjointSetsCut : Set (Fin 7))ᶜ) := by simp
  have h1 : (1 : Fin 7) ∈ ((disjointSetsCut : Set (Fin 7))ᶜ) := by simp
  obtain ⟨p⟩ := hconn ⟨4, h4⟩ ⟨1, h1⟩
  cases p with
  | @cons _ y _ hadj _ =>
    have hy0 : y.1 = 0 := by
      have hadj' : disjointSetsCounterexampleGraph.Adj 4 y.1 := hadj
      fin_cases y <;> simp at hadj' ⊢
    exact y.2 (by simp [hy0])

/-- Deleting `disjointSetsCut = {0}` from `disjointSetsCounterexampleGraph` leaves exactly two
connected components: the isolated vertex `{4}` and `{1, 2, 3, 5, 6}`. -/
theorem compCount_disjointSetsCounterexampleGraph_cut :
    compCount disjointSetsCounterexampleGraph disjointSetsCut = 2 := by
  classical
  refine le_antisymm ?_ (isDisconnectCut_iff.mp isDisconnectCut_disjointSetsCut)
  rw [compCount_eq_fintype_card]
  let H := disjointSetsCounterexampleGraph.induce ((disjointSetsCut : Set (Fin 7))ᶜ)
  let x₁ : ↑((disjointSetsCut : Set (Fin 7))ᶜ) := ⟨1, by simp⟩
  let x₂ : ↑((disjointSetsCut : Set (Fin 7))ᶜ) := ⟨2, by simp⟩
  let x₃ : ↑((disjointSetsCut : Set (Fin 7))ᶜ) := ⟨3, by simp⟩
  let x₄ : ↑((disjointSetsCut : Set (Fin 7))ᶜ) := ⟨4, by simp⟩
  let x₅ : ↑((disjointSetsCut : Set (Fin 7))ᶜ) := ⟨5, by simp⟩
  let x₆ : ↑((disjointSetsCut : Set (Fin 7))ᶜ) := ⟨6, by simp⟩
  have h15 : H.Adj x₁ x₅ := by decide
  have h52 : H.Adj x₅ x₂ := by decide
  have h16 : H.Adj x₁ x₆ := by decide
  have h63 : H.Adj x₆ x₃ := by decide
  have hsurj : Function.Surjective
      (fun b : Bool ↦ if b then H.connectedComponentMk x₁ else H.connectedComponentMk x₄) := by
    refine ConnectedComponent.ind fun z ↦ ?_
    rcases z with ⟨v, hv⟩
    revert hv
    fin_cases v <;> intro hv
    · exact False.elim (hv (by simp))
    · exact ⟨true, ConnectedComponent.sound (Reachable.refl x₁)⟩
    · exact ⟨true, ConnectedComponent.sound (h15.reachable.trans h52.reachable)⟩
    · exact ⟨true, ConnectedComponent.sound (h16.reachable.trans h63.reachable)⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, ConnectedComponent.sound h15.reachable⟩
    · exact ⟨true, ConnectedComponent.sound h16.reachable⟩
  simpa using Fintype.card_le_of_surjective _ hsurj

/-- The subsets `disjointSetsX` and `disjointSetsY` have edges of
`disjointSetsCounterexampleGraph` crossing between them (for example `{1, 5}`). -/
theorem exists_crossing_edge_disjointSetsX_disjointSetsY :
    ∃ u ∈ disjointSetsX, ∃ v ∈ disjointSetsY, disjointSetsCounterexampleGraph.Adj u v :=
  ⟨1, by decide, 5, by decide, by decide⟩

private lemma sum_adj_sq_disjointSets (u : Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7,
        if disjointSetsCounterexampleGraph.Adj i j then (u i - u j) ^ 2 else 0) =
      2 * ((u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 + (u 0 - u 4) ^ 2 +
        (u 1 - u 5) ^ 2 + (u 1 - u 6) ^ 2 + (u 2 - u 5) ^ 2 + (u 3 - u 6) ^ 2) := by
  have hs0 : (∑ j : Fin 7,
      if disjointSetsCounterexampleGraph.Adj 0 j then (u 0 - u j) ^ 2 else 0) =
      (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 + (u 0 - u 4) ^ 2 := by
    simp [Fin.sum_univ_seven]
  have hs1 : (∑ j : Fin 7,
      if disjointSetsCounterexampleGraph.Adj 1 j then (u 1 - u j) ^ 2 else 0) =
      (u 1 - u 0) ^ 2 + (u 1 - u 5) ^ 2 + (u 1 - u 6) ^ 2 := by simp [Fin.sum_univ_seven]
  have hs2 : (∑ j : Fin 7,
      if disjointSetsCounterexampleGraph.Adj 2 j then (u 2 - u j) ^ 2 else 0) =
      (u 2 - u 0) ^ 2 + (u 2 - u 5) ^ 2 := by simp [Fin.sum_univ_seven]
  have hs3 : (∑ j : Fin 7,
      if disjointSetsCounterexampleGraph.Adj 3 j then (u 3 - u j) ^ 2 else 0) =
      (u 3 - u 0) ^ 2 + (u 3 - u 6) ^ 2 := by simp [Fin.sum_univ_seven]
  have hs4 : (∑ j : Fin 7,
      if disjointSetsCounterexampleGraph.Adj 4 j then (u 4 - u j) ^ 2 else 0) =
      (u 4 - u 0) ^ 2 := by simp
  have hs5 : (∑ j : Fin 7,
      if disjointSetsCounterexampleGraph.Adj 5 j then (u 5 - u j) ^ 2 else 0) =
      (u 5 - u 1) ^ 2 + (u 5 - u 2) ^ 2 := by simp [Fin.sum_univ_seven]
  have hs6 : (∑ j : Fin 7,
      if disjointSetsCounterexampleGraph.Adj 6 j then (u 6 - u j) ^ 2 else 0) =
      (u 6 - u 1) ^ 2 + (u 6 - u 3) ^ 2 := by simp [Fin.sum_univ_seven]
  rw [Fin.sum_univ_seven, hs0, hs1, hs2, hs3, hs4, hs5, hs6]
  ring

private lemma eq_zero_of_pos_mul_sq_add_le_zero {c x r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hle : c * x ^ 2 + r ≤ 0) : x = 0 ∧ r = 0 := by
  have hcx_nn : 0 ≤ c * x ^ 2 := mul_nonneg hc.le (sq_nonneg x)
  have hr0 : r = 0 := by linarith
  have hcx0 : c * x ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hcx0).resolve_left hc.ne'), hr0⟩

private lemma sos_identity_maxLap (u₀ u₁ u₂ u₃ u₄ u₅ u₆ : ℝ) :
    (28 / 5 : ℝ) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2 + u₅ ^ 2 + u₆ ^ 2) -
        ((u₀ - u₁) ^ 2 + (u₀ - u₂) ^ 2 + (u₀ - u₃) ^ 2 + (u₀ - u₄) ^ 2 +
          (u₁ - u₅) ^ 2 + (u₁ - u₆) ^ 2 + (u₂ - u₅) ^ 2 + (u₃ - u₆) ^ 2) =
      (8 / 5) * (u₀ + (5 / 8) * u₁ + (5 / 8) * u₂ + (5 / 8) * u₃ + (5 / 8) * u₄) ^ 2 +
      ((79 / 40) *
          (u₁ - (25 / 79) * u₂ - (25 / 79) * u₃ - (25 / 79) * u₄ +
            (40 / 79) * u₅ + (40 / 79) * u₆) ^ 2 +
      ((1097 / 395) *
          (u₂ - (325 / 1097) * u₃ - (325 / 1097) * u₄ +
            (520 / 1097) * u₅ + (125 / 1097) * u₆) ^ 2 +
      ((13896 / 5485) *
          (u₃ - (325 / 772) * u₄ + (3875 / 13896) * u₅ + (7735 / 13896) * u₆) ^ 2 +
      ((5953 / 1930) * (u₄ + (3875 / 11906) * u₅ + (3875 / 11906) * u₆) ^ 2 +
      ((2085119 / 1071540) * (u₅ - (1474775 / 2085119) * u₆) ^ 2 +
        (10138492 / 10425595) * u₆ ^ 2))))) := by
  ring

private lemma sos_identity_algConn (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : ℝ) :
    ((v₀ - v₁) ^ 2 + (v₀ - v₂) ^ 2 + (v₀ - v₃) ^ 2 + (v₀ - v₄) ^ 2 +
        (v₁ - v₅) ^ 2 + (v₁ - v₆) ^ 2 + (v₂ - v₅) ^ 2 + (v₃ - v₆) ^ 2) +
      (v₀ + v₁ + v₂ + v₃ + v₄ + v₅ + v₆) ^ 2 -
      (4 / 5 : ℝ) * (v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + v₄ ^ 2 + v₅ ^ 2 + v₆ ^ 2) =
      (21 / 5) * (v₀ + (5 / 21) * v₅ + (5 / 21) * v₆) ^ 2 +
      ((16 / 5) * (v₁ + (5 / 16) * v₂ + (5 / 16) * v₃ + (5 / 16) * v₄) ^ 2 +
      ((151 / 80) * (v₂ + (55 / 151) * v₃ + (55 / 151) * v₄ + (80 / 151) * v₆) ^ 2 +
      ((1236 / 755) * (v₃ + (55 / 206) * v₄ + (755 / 1236) * v₅ - (275 / 1236) * v₆) ^ 2 +
      ((268 / 515) * (v₄ + (755 / 536) * v₅ + (755 / 536) * v₆) ^ 2 +
      ((35857 / 112560) * (v₅ - (5415 / 35857) * v₆) ^ 2 +
        (167431 / 537855) * v₆ ^ 2))))) := by
  ring

/-- The Laplacian spectral radius of `disjointSetsCounterexampleGraph` is strictly less than
`28 / 5`. -/
theorem maxLapEigenvalue_disjointSetsCounterexampleGraph_lt :
    disjointSetsCounterexampleGraph.maxLapEigenvalue < 28 / 5 := by
  let G := disjointSetsCounterexampleGraph
  have hpos : 0 < Fintype.card (Fin 7) := Fintype.card_pos
  let hH := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 7)))
  let i₀ : Fin 7 := e ⟨0, hpos⟩
  let u : Fin 7 → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hu_sq : ∑ i : Fin 7, u i ^ 2 = 1 := by
    have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [u, Real.norm_eq_abs, sq_abs] using hnorm
  have hu_dot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu_sq
  have hu_max : G.maxLapEigenvalue =
      (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 + (u 0 - u 4) ^ 2 +
        (u 1 - u 5) ^ 2 + (u 1 - u 6) ^ 2 + (u 2 - u 5) ^ 2 + (u 3 - u 6) ^ 2 := by
    have heig : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = G.maxLapEigenvalue := by
      rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hu_dot, mul_one,
        G.maxLapEigenvalue_def]
      simp [Matrix.IsHermitian.eigenvalues, i₀, e]
    rw [← heig, G.dotProduct_lapMatrix_mulVec_eq_half_sum]
    change 2⁻¹ * (∑ i : Fin 7, ∑ j : Fin 7,
        if disjointSetsCounterexampleGraph.Adj i j then (u i - u j) ^ 2 else 0) = _
    rw [sum_adj_sq_disjointSets u]
    ring
  have hu_sq7 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 = 1 := by
    rw [Fin.sum_univ_seven] at hu_sq; linarith
  by_contra! hle
  have hnonpos :
      (28 / 5 : ℝ) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2) -
        ((u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 + (u 0 - u 4) ^ 2 +
          (u 1 - u 5) ^ 2 + (u 1 - u 6) ^ 2 + (u 2 - u 5) ^ 2 + (u 3 - u 6) ^ 2) ≤ 0 := by
    rw [hu_sq7, ← hu_max]; linarith
  rw [sos_identity_maxLap] at hnonpos
  obtain ⟨hq₀, hr₀⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hnonpos
  obtain ⟨hq₁, hr₁⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₀.le
  obtain ⟨hq₂, hr₂⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₁.le
  obtain ⟨hq₃, hr₃⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₂.le
  obtain ⟨hq₄, hr₄⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₃.le
  obtain ⟨hq₅, hr₅⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₄.le
  have hq₆ : u 6 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hr₅).resolve_left (by norm_num))
  have hu5 : u 5 = 0 := by linarith
  have hu4 : u 4 = 0 := by linarith
  have hu3 : u 3 = 0 := by linarith
  have hu2 : u 2 = 0 := by linarith
  have hu1 : u 1 = 0 := by linarith
  have hu0 : u 0 = 0 := by linarith
  rw [hq₆, hu5, hu4, hu3, hu2, hu1, hu0] at hu_sq7
  norm_num at hu_sq7

/-- The algebraic connectivity of `disjointSetsCounterexampleGraph` is strictly greater than
`4 / 5`. -/
theorem algebraicConnectivity_disjointSetsCounterexampleGraph_gt :
    4 / 5 < disjointSetsCounterexampleGraph.algebraicConnectivity := by
  let G := disjointSetsCounterexampleGraph
  obtain ⟨v, hv_sq, hv_sum, hv_ray⟩ := (isLeast_algebraicConnectivity G).1
  have hv_alg : G.algebraicConnectivity =
      (v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2 + (v 0 - v 3) ^ 2 + (v 0 - v 4) ^ 2 +
        (v 1 - v 5) ^ 2 + (v 1 - v 6) ^ 2 + (v 2 - v 5) ^ 2 + (v 3 - v 6) ^ 2 := by
    rw [hv_ray]
    change (1 / 2 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7,
        if disjointSetsCounterexampleGraph.Adj i j then (v i - v j) ^ 2 else 0) = _
    rw [sum_adj_sq_disjointSets v]; ring
  have hv_sq7 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 = 1 := by
    rw [Fin.sum_univ_seven] at hv_sq; linarith
  have hv_sum7 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 = 0 := by
    rw [Fin.sum_univ_seven] at hv_sum; linarith
  by_contra! hle
  have hnonpos :
      ((v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2 + (v 0 - v 3) ^ 2 + (v 0 - v 4) ^ 2 +
          (v 1 - v 5) ^ 2 + (v 1 - v 6) ^ 2 + (v 2 - v 5) ^ 2 + (v 3 - v 6) ^ 2) +
        (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6) ^ 2 -
        (4 / 5 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2) ≤ 0 :=
    by rw [← hv_alg, hv_sum7, hv_sq7]; linarith
  rw [sos_identity_algConn] at hnonpos
  obtain ⟨hp₀, hr₀⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hnonpos
  obtain ⟨hp₁, hr₁⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₀.le
  obtain ⟨hp₂, hr₂⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₁.le
  obtain ⟨hp₃, hr₃⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₂.le
  obtain ⟨hp₄, hr₄⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₃.le
  obtain ⟨hp₅, hr₅⟩ := eq_zero_of_pos_mul_sq_add_le_zero (by norm_num) (by positivity) hr₄.le
  have hp₆ : v 6 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hr₅).resolve_left (by norm_num))
  have hv5 : v 5 = 0 := by linarith
  have hv4 : v 4 = 0 := by linarith
  have hv3 : v 3 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  rw [hp₆, hv5, hv4, hv3, hv2, hv1, hv0] at hv_sq7
  norm_num at hv_sq7

/-- Counterexample to the disjoint-complement inequalities when the zero-crossing-edge hypothesis
between `X` and `Y` is omitted: `disjointSetsCounterexampleGraph` is connected and non-complete,
`disjointSetsCut` is a disconnecting vertex cut whose complement is partitioned into disjoint sets
`disjointSetsX` and `disjointSetsY` with `|X| ≤ |Y|`, yet both stated Laplacian eigenvalue bounds on
`|X|` and `|S|` fail strictly. -/
theorem disjointSets_literal_counterexample :
    disjointSetsCounterexampleGraph.Connected ∧
      disjointSetsCounterexampleGraph ≠ ⊤ ∧
      IsDisconnectCut disjointSetsCounterexampleGraph disjointSetsCut ∧
      disjointSetsX ∪ disjointSetsY = disjointSetsCutᶜ ∧
      Disjoint disjointSetsX disjointSetsY ∧
      disjointSetsX.card ≤ disjointSetsY.card ∧
      (disjointSetsCounterexampleGraph.maxLapEigenvalue -
          disjointSetsCounterexampleGraph.algebraicConnectivity) /
        (2 * disjointSetsCounterexampleGraph.maxLapEigenvalue) *
        (Fintype.card (Fin 7) : ℝ) < (disjointSetsX.card : ℝ) ∧
      (disjointSetsCut.card : ℝ) <
        2 * disjointSetsCounterexampleGraph.algebraicConnectivity /
          (disjointSetsCounterexampleGraph.maxLapEigenvalue -
            disjointSetsCounterexampleGraph.algebraicConnectivity) *
          (disjointSetsX.card : ℝ) := by
  have hconn := connected_disjointSetsCounterexampleGraph
  have hne_top := disjointSetsCounterexampleGraph_ne_top
  have hcut := isDisconnectCut_disjointSetsCut
  have hunion : disjointSetsX ∪ disjointSetsY = disjointSetsCutᶜ := by
    rw [disjointSetsX_def, disjointSetsY_def, disjointSetsCut_def]; decide
  have hdisj : Disjoint disjointSetsX disjointSetsY := by
    rw [disjointSetsX_def, disjointSetsY_def]; decide
  have hcard_le : disjointSetsX.card ≤ disjointSetsY.card := by
    rw [disjointSetsX_def, disjointSetsY_def]; decide
  have hm := maxLapEigenvalue_disjointSetsCounterexampleGraph_lt
  have ha := algebraicConnectivity_disjointSetsCounterexampleGraph_gt
  have hgap := algebraicConnectivity_lt_maxLapEigenvalue hconn hne_top
  have hcardX_nat : disjointSetsX.card = 3 := by rw [disjointSetsX_def]; decide
  have hcardS_nat : disjointSetsCut.card = 1 := by rw [disjointSetsCut_def]; decide
  refine ⟨hconn, hne_top, hcut, hunion, hdisj, hcard_le, ?_, ?_⟩
  · rw [hcardX_nat, Fintype.card_fin]; push_cast
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    linarith
  · rw [hcardS_nat, hcardX_nat]; push_cast
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    linarith

/-! ### 2. Complete-Graph Boundary Witness on `Fin 3` -/

/-- Boundary witness on the complete graph `K₃ = (⊤ : SimpleGraph (Fin 3))`: `K₃` is connected with
`K₃.toughness = ⊤`, `maxLapEigenvalue = 3`, and `algebraicConnectivity = 3` (so the spectral-gap
denominator `maxLapEigenvalue - algebraicConnectivity` vanishes), attains equality in
`algebraicConnectivity = tauRatio K₃.toughness * maxLapEigenvalue` under `tauRatio ⊤ = 1`, yet
has `minDegree = 2` violating `minDegree + 2 ≤ Fintype.card (Fin 3)` and is not isomorphic to any
join `H.join (⊥ : SimpleGraph (Fin m))` with `1 ≤ d` and `2 ≤ m`. -/
theorem completeGraph_fin_three_boundary_witness :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    K₃.Connected ∧
      K₃.toughness = ⊤ ∧
      K₃.maxLapEigenvalue = 3 ∧
      K₃.algebraicConnectivity = 3 ∧
      K₃.maxLapEigenvalue - K₃.algebraicConnectivity = 0 ∧
      K₃.algebraicConnectivity = tauRatio K₃.toughness * K₃.maxLapEigenvalue ∧
      K₃.minDegree = 2 ∧
      ¬ (K₃.minDegree + 2 ≤ Fintype.card (Fin 3)) ∧
      ¬ ∃ (d m : ℕ) (H : SimpleGraph (Fin d)),
        1 ≤ d ∧ 2 ≤ m ∧ Nonempty (K₃ ≃g H.join (⊥ : SimpleGraph (Fin m))) := by
  intro K₃
  have hconn : K₃.Connected := SimpleGraph.connected_top
  have htough : K₃.toughness = ⊤ := SimpleGraph.toughness_eq_top_iff.mpr rfl
  have hspec := SimpleGraph.godsil_newman_and_harant_richter_top_fin_three
  have hmin : K₃.minDegree = 2 := hspec.1
  have hmax : K₃.maxLapEigenvalue = 3 := hspec.2.1
  have halg : K₃.algebraicConnectivity = 3 :=
    PaperLib.SimpleGraph.algebraicConnectivity_top_fin_three
  refine ⟨hconn, htough, hmax, halg, by linarith, ?_, hmin, ?_, ?_⟩
  · rw [halg, htough, tauRatio_top, hmax, one_mul]
  · rw [hmin, Fintype.card_fin]
    omega
  · rintro ⟨d, m, H, _, hm, ⟨e⟩⟩
    let w₀ : Fin m := ⟨0, by omega⟩
    let w₁ : Fin m := ⟨1, by omega⟩
    have hw_ne : (Sum.inr w₀ : Fin d ⊕ Fin m) ≠ Sum.inr w₁ := by
      simp [w₀, w₁]
    have hx_ne : e.symm (Sum.inr w₀) ≠ e.symm (Sum.inr w₁) :=
      fun heq ↦ hw_ne (e.symm.injective heq)
    have hadj_top : K₃.Adj (e.symm (Sum.inr w₀)) (e.symm (Sum.inr w₁)) := hx_ne
    have hadj_join : (H.join (⊥ : SimpleGraph (Fin m))).Adj (Sum.inr w₀) (Sum.inr w₁) :=
      (e.symm.map_adj_iff).mp hadj_top
    simp at hadj_join

/-! ### 3. Disconnectedness Counterexamples for Lemma 2.8 (`e_{X,Y} = 0`) -/

/-- Even when `G.interedges X Y = ∅`, omitting connectedness in Lemma 2.8 fails on edgeless
graphs: on `(⊥ : SimpleGraph (Fin 2))` with `S = ∅`, `X = {0}`, `Y = {1}`, we have
`G.interedges X Y = ∅`, `μ₁ = μ_{n-1} = 0`, and the first inequality
`|X| ≤ (μ₁ - μ_{n-1}) / (2 * μ₁) * n` fails (`1 ≤ 0` is false). -/
theorem disjointSets_bot_fin_two_counterexample :
    let G : SimpleGraph (Fin 2) := ⊥
    let S : Finset (Fin 2) := ∅
    let X : Finset (Fin 2) := {0}
    let Y : Finset (Fin 2) := {1}
    IsDisconnectCut G S ∧
      X ∪ Y = Sᶜ ∧
      Disjoint X Y ∧
      X.card ≤ Y.card ∧
      G.interedges X Y = ∅ ∧
      (G.maxLapEigenvalue - G.algebraicConnectivity) / (2 * G.maxLapEigenvalue) *
        (Fintype.card (Fin 2) : ℝ) < (X.card : ℝ) := by
  intro G S X Y
  have hcomp : compCount G S = 2 := by
    rw [compCount_eq_fintype_card]
    let eqv : (G.induce ((S : Set (Fin 2))ᶜ)).ConnectedComponent ≃ Fin 2 :=
      { toFun := Quot.lift Subtype.val fun a b h ↦ by
          obtain ⟨p⟩ := h
          cases p with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj
        invFun := fun i ↦ (G.induce ((S : Set (Fin 2))ᶜ)).connectedComponentMk ⟨i, by simp [S]⟩
        left_inv := ConnectedComponent.ind fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr eqv
  have hS : IsDisconnectCut G S := by rw [isDisconnectCut_def, hcomp]
  have hunion : X ∪ Y = Sᶜ := by decide
  have hdisj : Disjoint X Y := by decide
  have hXY : X.card ≤ Y.card := by decide
  have hsep : G.interedges X Y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    exact (G.mem_interedges_iff.mp hp).2.2
  have hmax0 : G.maxLapEigenvalue = 0 :=
    le_antisymm
      (by
        simpa using
          G.maxLapEigenvalue_le_two_mul_of_forall_degree_le (d := 0) (fun v ↦ by simp [G]))
      G.maxLapEigenvalue_nonneg
  have halg0 : G.algebraicConnectivity = 0 :=
    le_antisymm
      (by simpa [hmax0] using G.algebraicConnectivity_le_maxLapEigenvalue)
      G.algebraicConnectivity_nonneg
  refine ⟨hS, hunion, hdisj, hXY, hsep, ?_⟩
  rw [hmax0, halg0]
  norm_num [X]

/-- Even when `G ≠ ⊥` and `G.interedges X Y = ∅`, omitting `G.Connected` in Lemma 2.8 invalidates
the `|X| = |Y|` equality implication of the second bound: on `K₂ ⊔ 2K₁` (`Fin 4` with edge
`0 ~ 1`), `S = ∅` is a disconnecting cut and `X = {2}`, `Y = {0, 1, 3}` satisfy
`G.interedges X Y = ∅`, equality holds in `|S| = 2 * μ_{n-1} / (μ₁ - μ_{n-1}) * |X|`
(`0 = 0` since `μ_{n-1} = 0`), yet `X.card ≠ Y.card` (`1 ≠ 3`). -/
theorem disjointSets_disconnected_equality_counterexample :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.mk (fun i j : Fin 4 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    let S : Finset (Fin 4) := ∅
    let X : Finset (Fin 4) := {2}
    let Y : Finset (Fin 4) := {0, 1, 3}
    G ≠ ⊥ ∧
      ¬ G.Connected ∧
      IsDisconnectCut G S ∧
      X ∪ Y = Sᶜ ∧
      Disjoint X Y ∧
      X.card ≤ Y.card ∧
      G.interedges X Y = ∅ ∧
      (S.card : ℝ) =
        2 * G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) *
          (X.card : ℝ) ∧
      X.card ≠ Y.card := by
  intro G S X Y
  have hadj01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by
    have : (⊥ : SimpleGraph (Fin 4)).Adj 0 1 := hbot ▸ hadj01
    exact this
  have hnot_reach : ¬ G.Reachable 0 2 := by
    rintro ⟨w⟩
    have hinv : ∀ {u v : Fin 4}, G.Reachable u v → u = 0 ∨ u = 1 → v = 0 ∨ v = 1 := by
      rintro u v ⟨p⟩
      induction p with
      | nil => exact id
      | @cons a b c hadj _ ih =>
          intro ha
          have hb : b = 0 ∨ b = 1 := by
            rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact ih hb
    rcases hinv ⟨w⟩ (Or.inl rfl) with h | h
    · exact (by decide : (2 : Fin 4) ≠ 0) h
    · exact (by decide : (2 : Fin 4) ≠ 1) h
  have hnot_conn : ¬ G.Connected := fun hc ↦ hnot_reach (hc 0 2)
  have halg0 : G.algebraicConnectivity = 0 := by
    have hnpos : ¬ 0 < G.algebraicConnectivity := by
      rwa [SimpleGraph.algebraicConnectivity_pos_iff_connected]
    exact le_antisymm (not_lt.mp hnpos) G.algebraicConnectivity_nonneg
  have hS : IsDisconnectCut G S := by
    rw [isDisconnectCut_def, compCount_eq_fintype_card]
    have hne_mk :
        (G.induce ((S : Set (Fin 4))ᶜ)).connectedComponentMk ⟨0, by simp [S]⟩ ≠
          (G.induce ((S : Set (Fin 4))ᶜ)).connectedComponentMk ⟨2, by simp [S]⟩ := by
      intro h
      obtain ⟨w⟩ := ConnectedComponent.exact h
      exact hnot_reach ⟨w.map (SimpleGraph.Embedding.induce ((S : Set (Fin 4))ᶜ)).toHom⟩
    have : Nontrivial (G.induce ((S : Set (Fin 4))ᶜ)).ConnectedComponent :=
      ⟨⟨_, _, hne_mk⟩⟩
    exact Fintype.one_lt_card
  have hunion : X ∪ Y = Sᶜ := by decide
  have hdisj : Disjoint X Y := by decide
  have hXY : X.card ≤ Y.card := by decide
  have hsep : G.interedges X Y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hu, _, hadj⟩ := G.mem_interedges_iff.mp hp
    have hu2 : p.1 = 2 := by simpa [X] using hu
    rw [hu2] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  refine ⟨hne_bot, hnot_conn, hS, hunion, hdisj, hXY, hsep, ?_, by decide⟩
  simp [S, halg0]

end Papers.arxiv_2301_02981
