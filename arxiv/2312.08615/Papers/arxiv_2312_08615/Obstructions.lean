module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzad Maghsoudi, Babak Miraftab, Sho Suda,
   "On Matrix Product Factorization of graphs", arXiv:2312.08615,
   https://arxiv.org/abs/2312.08615, DOI: https://doi.org/10.1007/s10801-024-01377-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2312_08615.Preliminaries

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Obstructions to Matrix Product Factorizability of Graphs

This module formalizes the general degree-sequence, parity, and labeling obstructions to matrix
product factorizability (`IsMPF`), together with their consequences for cycles, paths, trees, web
graphs, wheel graphs, friendship graphs, complete bipartite graphs, and complete graphs, from
Section 3 (lines 459–587) of Farzad Maghsoudi, Babak Miraftab, and Sho Suda, *On Matrix Product
Factorization of Graphs*, Journal of Algebraic Combinatorics (2024), `arXiv:2312.08615`. All
declarations live in `Papers.arxiv_2312_08615` and are proved under standard Lean axioms.

1. **Edge-count parity obstructions** (Corollary 3.4): odd cycles $C_{2k+1}$
   ($k \ge 1$), even-order paths $P_{2n}$ ($n \ge 1$), even-order trees, and odd web graphs
   $W_{2n+1, 2}$ ($n \ge 1$) are not MPF.
2. **Unique prime degree divisor obstruction** (Lemma 3.5, `\label{lem 19}` & Corollary 3.6): if
every vertex has positive degree and some prime divides the degree of a
   unique vertex, the graph is not MPF; hence odd-order wheel graphs $W_{2n+1}$ ($n \ge 1$) and
   friendship graphs $F_n$ for $n \ge 1$ not a power of $2$ are not MPF.
3. **Prime-degree multiplicity parity, counterexample, odd paths, and prime complete bipartite
   graphs** (Lemma 3.7, Corollary 3.8, & Proposition 3.9): in an MPF graph having no vertex of
   proper positive multiple of a prime
   degree $p$, the number of degree-$p$ vertices is even
   (`even_card_filter_degree_eq_prime_of_isMPF`), whereas the 12-vertex connected graph
   $K_{1,3} \times K_3$ (`primeDegreeCounterexampleX`) is MPF with nine vertices of degree $2$ and
   three vertices of degree $6$. Consequently $P_{2n+1}$ ($n \ge 1$), $K_{p,q}$ for distinct primes
   $p \ne q$, and all nontrivial paths $P_n$ ($n \ge 2$) are not MPF.
4. **Universal-vertex obstruction on even-order graphs and wheel graphs** (Proposition 3.10,
Corollary 3.11, & Theorem 3.12): no even-order graph possessing a vertex of degree $|V| - 1$ is
MPF;
   hence $K_{2n}$ ($n \ge 1$), $W_{2n}$ ($n \ge 1$), and all nontrivial wheel graphs
   `SimpleGraph.wheelGraph r` ($r \ge 1$, on $r + 1$ vertices) are not MPF.
5. **Labelings forcing loops or isolated vertices** (Proposition 3.13): on a
   nonempty vertex set `Fin n` ($n \ge 1$), no pair of simple graphs forms a loopless graphical pair
   without isolated vertices under *every* pair of labelings, whereas for $G = H = C_5$ there exist
   graphical pairs and every graphical pair of $(C_5, C_5)$ yields a loopless $4$-regular product
   graph without isolated vertices.
6. **Singly-even degree obstruction on odd-order graphs** (Lemma 3.14 & Corollary 3.15): no
odd-order graph in which every vertex degree is congruent to $2 \pmod{4}$
   is MPF; in particular, $K_{4n+3}$ is not MPF for every $n \ge 0$.

## Main declarations

- `not_isMPF_cycleGraph_odd`, `isMPF_cycleGraph_one`, `not_isMPF_pathGraph_even`,
  `not_isMPF_of_isTree_of_even_card`, `not_isMPF_webGraph_odd`
- `not_isMPF_of_exists_prime_dvd_unique_degree`, `not_isMPF_wheelGraph_even`,
  `not_isMPF_friendshipGraph_of_ne_two_pow`, `isMPF_friendshipGraph_zero`
- `even_card_filter_degree_eq_prime_of_isMPF`, `primeDegreeCounterexampleG`,
  `primeDegreeCounterexampleH`, `primeDegreeCounterexampleX`,
  `connected_primeDegreeCounterexampleX`, `isMPF_primeDegreeCounterexampleX`,
  `card_filter_degree_primeDegreeCounterexampleX_eq_two`,
  `not_even_card_filter_degree_primeDegreeCounterexampleX_eq_two`
- `not_isMPF_pathGraph_odd`, `not_isMPF_completeBipartiteGraph_primes`, `not_isMPF_pathGraph`,
  `isMPF_pathGraph_zero`, `isMPF_pathGraph_one`
- `not_isMPF_of_even_card_of_exists_degree_pred`, `not_isMPF_completeGraph_even`,
  `isMPF_completeGraph_zero`, `isMPF_completeGraph_one`, `not_isMPF_wheelGraph_odd`,
  `not_isMPF_wheelGraph`, `isMPF_wheelGraph_zero`
- `not_exists_all_labelings_graphicalPair_loopless_no_isolated`,
  `exists_all_labelings_graphicalPair_loopless_no_isolated_zero`,
  `exists_isGraphicalPair_cycleGraph_five`,
  `isLoopless_and_not_isIsolated_of_isGraphicalPair_cycleGraph_five`,
  `exists_connected_graphicalPair_always_loopless_no_isolated`
- `not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two`,
  `not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two'`,
  `not_isMPF_completeGraph_four_mul_add_three`

## Source correspondence

- `Matrix_multiplication.tex`, Section 3 (lines 459–587):
  - Corollary 3.4 (`\label{C_odd}`, lines 459–467): `not_isMPF_cycleGraph_odd`,
    `isMPF_cycleGraph_one`, `not_isMPF_pathGraph_even`, `not_isMPF_of_isTree_of_even_card`,
    `not_isMPF_webGraph_odd`.
  - Lemma 3.5 (`\label{lem 19}`, lines 469–485):
    `not_isMPF_of_exists_prime_dvd_unique_degree`.
  - Corollary 3.6 (`\label{lem 14}`, lines 488–495): `not_isMPF_wheelGraph_even` (representing
    $W_{2n+1}$ on `Option (Fin (2 * n))`), `not_isMPF_friendshipGraph_of_ne_two_pow`,
    `isMPF_friendshipGraph_zero`.
  - Lemma 3.7 (`\label{lem 20}`, lines 498–513): `even_card_filter_degree_eq_prime_of_isMPF`,
    together with the connected MPF counterexample `primeDegreeCounterexampleX`.
  - Corollary 3.8 (`\label{odd-path}`, lines 515–522): `not_isMPF_pathGraph_odd`,
    `not_isMPF_completeBipartiteGraph_primes`.
  - Proposition 3.9 (`\label{prop:path}`, lines 524–530): `not_isMPF_pathGraph` (for $n \ge 2$),
    with degenerate cases `isMPF_pathGraph_zero` and `isMPF_pathGraph_one`.
  - Proposition 3.10 (`\label{odd-degree-vertex}`, lines 533–535):
    `not_isMPF_of_even_card_of_exists_degree_pred`.
  - Corollary 3.11 (`\label{W_2n-K_2n}`, lines 539–545): `not_isMPF_completeGraph_even`,
    `not_isMPF_wheelGraph_odd` (representing $W_{2n}$ on `Option (Fin (2 * n - 1))`).
  - Theorem 3.12 (`\label{wheel-graph}`, lines 547–553): `not_isMPF_wheelGraph` (for
    `SimpleGraph.wheelGraph r` with $r \ge 1$, i.e., $W_{r+1}$ on $r + 1 \ge 2$ vertices), with
    degenerate 1-vertex witness `isMPF_wheelGraph_zero`.
  - Proposition 3.13 (`\label{loop}`, lines 556–571):
    `not_exists_all_labelings_graphicalPair_loopless_no_isolated`,
    `exists_all_labelings_graphicalPair_loopless_no_isolated_zero`,
    `exists_isGraphicalPair_cycleGraph_five`,
    `isLoopless_and_not_isIsolated_of_isGraphicalPair_cycleGraph_five`,
    `exists_connected_graphicalPair_always_loopless_no_isolated`.
  - Lemma 3.14 & Corollary 3.15 (`\label{K_4n+3}`, lines 574–586):
    `not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two`,
    `not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two'`,
    `not_isMPF_completeGraph_four_mul_add_three`.

## Formalization Notes

- In Lemma 3.7 (`\label{lem 20}`, lines 498–513), the proof considers a vertex $v$ of prime degree
  $\deg_X(v) = p$ with $\deg_G(v) = p$ and $\deg_H(v) = 1$, lets $\{v, v_1\}$ be the unique edge of
  $H$ incident to $v$, and concludes that $v_1$ also has degree $1$ in $H$ and hence lies in the set
  $Z$ of degree-$p$ vertices of $X$. While Lemma 2.11 guarantees
  $\deg_G(v_1) = \deg_G(v) = p$, the neighbour $v_1$ may have $\deg_H(v_1) > 1$, giving
  $\deg_X(v_1) = p \cdot \deg_H(v_1) > p$. Indeed, on `Fin 4 × Fin 3` ($12$ vertices), taking
  $G \cong 4 K_3$ (`primeDegreeCounterexampleG`) and $H \cong 3 K_{1,3}$
  (`primeDegreeCounterexampleH`) produces the connected loopless MPF graph
  $X \cong K_{1,3} \times K_3$ (`primeDegreeCounterexampleX`), which has nine vertices of prime
  degree $p = 2$ and three vertices of degree $6$
  (`isMPF_primeDegreeCounterexampleX`, `connected_primeDegreeCounterexampleX`,
  `not_even_card_filter_degree_primeDegreeCounterexampleX_eq_two`). Adding the hypothesis that $X$
  has no vertex whose degree is a proper positive multiple of $p$ (`0 < X.degree u → p ∣ X.degree u
  → X.degree u = p`) forces $\deg_H(v_1) = 1$, yielding the sharp theorem
  `even_card_filter_degree_eq_prime_of_isMPF`, which suffices to establish Corollary 3.8 and
  Proposition 3.9 unconditionally.
- In Proposition 3.13 (`\label{loop}`, lines 556–571), the statement quantifies only over graphical
  pairs $((G, g), (H, h))$, whereas Case 1 of the proof rules out graphs $G, H$ both having maximum
  degree at least $2$ by choosing labelings $g, h$ for which $A(G)A(H)$ has an entry greater than
  $1$ (so $((G, g), (H, h))$ is not graphical). For the statement restricted to graphical pairs,
  taking $G = H = C_5$ on `Fin 5` gives a non-vacuous counterexample: $(C_5, C_5)$ admits graphical
  pairs (`exists_isGraphicalPair_cycleGraph_five`), and every graphical pair of $(C_5, C_5)$ yields
  a loopless $4$-regular graph without isolated vertices
  (`isLoopless_and_not_isIsolated_of_isGraphicalPair_cycleGraph_five`). Quantifying over all
  labelings $g, h$ of `Fin n` ($n \ge 1$) yields the exact obstruction proved by the argument
  (`not_exists_all_labelings_graphicalPair_loopless_no_isolated`).
-/

public section

namespace Papers.arxiv_2312_08615

open Finset Function SimpleGraph
open scoped Matrix

/-! ### Internal Factorization Helpers -/

section Helpers

variable {V : Type*}

/-- Unpacking `IsMPF X` under the identity labeling yields simple graphs `G, H : SimpleGraph V`
forming a loopless graphical pair with product `X`. -/
private lemma IsMPF.exists_refl_graphicalPair [Fintype V] {X : SimpleGraph V} (hX : IsMPF X) :
    ∃ G H : SimpleGraph V,
      IsGraphicalPair G (Equiv.refl V) H (Equiv.refl V) ∧
      (graphicalProductDigraph G (Equiv.refl V) H (Equiv.refl V)).IsLoopless ∧
      graphicalMatrixProduct G (Equiv.refl V) H (Equiv.refl V) = X ∧
      matrixProductAdj G (Equiv.refl V) H (Equiv.refl V) = classicalAdjMatrix ℕ X := by
  obtain ⟨G₀, H₀, g₀, h₀, hpair₀, hloop₀, hgraph₀, hmat₀⟩ :=
    hX.exists_graphicalPair_of_labeling (Equiv.refl V)
  rw [relabel_refl] at hgraph₀ hmat₀
  have hmp : matrixProductAdj (relabel G₀ g₀) (Equiv.refl V) (relabel H₀ h₀) (Equiv.refl V) =
      matrixProductAdj G₀ g₀ H₀ h₀ := by
    rw [matrixProductAdj_def, matrixProductAdj_def, relabel_refl, relabel_refl]
  refine ⟨relabel G₀ g₀, relabel H₀ h₀, ?_, ?_, ?_, ?_⟩
  · rwa [isGraphicalPair_iff, hmp, ← isGraphicalPair_iff]
  · rwa [graphicalProductDigraph_def, hmp, ← graphicalProductDigraph_def]
  · rwa [graphicalMatrixProduct_def, hmp, ← graphicalMatrixProduct_def]
  · exact hmp.trans hmat₀

/-- For a loopless graphical pair under `Equiv.refl V` with product `X`, vertex degrees multiply. -/
private lemma degree_eq_mul_of_refl_graphicalPair [Fintype V]
    {G H X : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel X.Adj]
    (hpair : IsGraphicalPair G (Equiv.refl V) H (Equiv.refl V))
    (hloop : (graphicalProductDigraph G (Equiv.refl V) H (Equiv.refl V)).IsLoopless)
    (hprod : graphicalMatrixProduct G (Equiv.refl V) H (Equiv.refl V) = X) (v : V) :
    X.degree v = G.degree v * H.degree v := by
  classical
  subst hprod
  have hdec : ‹DecidableRel (graphicalMatrixProduct G (Equiv.refl V) H (Equiv.refl V)).Adj› =
      instDecidableRelGraphicalMatrixProductAdj G (Equiv.refl V) H (Equiv.refl V) :=
    Subsingleton.elim _ _
  rw [hdec]
  exact hpair.degree_graphicalMatrixProduct_eq_mul_degree hloop v

/-- Adjacent vertices in `H` have equal `G`-degrees in a graphical pair under `Equiv.refl V`. -/
private lemma degree_eq_of_adj_right_refl [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    (hpair : IsGraphicalPair G (Equiv.refl V) H (Equiv.refl V)) {u v : V} (huv : H.Adj u v) :
    G.degree u = G.degree v := by
  have huv' : (relabel H (Equiv.refl V)).Adj u v := by rwa [relabel_adj]
  have h := hpair.degree_relabel_eq_of_adj_right huv'
  rwa [degree_relabel, degree_relabel] at h

end Helpers

/-! ### 1. Edge-Count Parity Obstructions (Corollary 3.4) -/

section EdgeParityObstructions

/-- For `3 ≤ n`, `cycleGraph n` has exactly `n` edges. -/
private lemma card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 m]
  have hshake := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hshake
  omega

/-- Every path graph `pathGraph m` has `m - 1` edges. -/
private lemma card_edgeFinset_pathGraph (m : ℕ) :
    (pathGraph m).edgeFinset.card = m - 1 := by
  rw [← Fintype.card_fin (m - 1)]
  refine Eq.symm (Finset.card_bij
    (fun (i : Fin (m - 1)) _ ↦ s((⟨i.val, by omega⟩ : Fin m), ⟨i.val + 1, by omega⟩))
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_) (fun e he ↦ ?_))
  · rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]
    exact .inl rfl
  · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (Fin.mk.inj h1)
    · have := Fin.mk.inj h1; have := Fin.mk.inj h2; omega
  · induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at he
      rcases he with huv | hvu
      · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [Fin.eta]
        rw [show (⟨u.val + 1, _⟩ : Fin m) = v from Fin.ext huv]
      · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [Fin.eta]
        rw [show (⟨v.val + 1, _⟩ : Fin m) = u from Fin.ext hvu, Sym2.eq_swap]

/-- Odd cycles `cycleGraph (2 * k + 1)` with `1 ≤ k` are not MPF (Corollary 3.4(1)). -/
theorem not_isMPF_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) : ¬ IsMPF (cycleGraph (2 * k + 1)) := by
  intro hMPF
  obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
  rw [card_edgeFinset_cycleGraph (by omega)] at hm
  omega

/-- Boundary sharpness for `not_isMPF_cycleGraph_odd`: the degenerate 1-vertex cycle graph
`cycleGraph 1` is MPF. -/
theorem isMPF_cycleGraph_one : IsMPF (cycleGraph 1) :=
  isMPF_of_subsingleton (cycleGraph 1)

/-- Even-order path graphs `pathGraph (2 * n)` with `1 ≤ n` are not MPF (Corollary 3.4(2)). -/
theorem not_isMPF_pathGraph_even {n : ℕ} (hn : 1 ≤ n) : ¬ IsMPF (pathGraph (2 * n)) := by
  intro hMPF
  obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
  rw [card_edgeFinset_pathGraph] at hm
  omega

/-- Every finite tree on an even number of vertices is not MPF (Corollary 3.4(3)). -/
theorem not_isMPF_of_isTree_of_even_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even (Fintype.card V)) : ¬ IsMPF T := by
  classical
  intro hMPF
  have hcard := hT.card_edgeFinset
  obtain ⟨a, ha⟩ := heven
  obtain ⟨b, hb⟩ := hMPF.even_card_edgeFinset
  omega

/-- Odd web graphs `webGraph (2 * n + 1)` with `1 ≤ n` are not MPF (Corollary 3.4(4)). -/
theorem not_isMPF_webGraph_odd {n : ℕ} (hn : 1 ≤ n) : ¬ IsMPF (webGraph (2 * n + 1)) := by
  intro hMPF
  obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
  rw [card_edgeFinset_webGraph (by omega)] at hm
  omega

end EdgeParityObstructions

/-! ### 2. Unique Prime Degree Divisor Obstruction (Lemma 3.5 & Corollary 3.6) -/

section UniquePrimeDegreeObstruction

/-- One-sided helper for `not_isMPF_of_exists_prime_dvd_unique_degree` when `p ∣ G.degree v`. -/
private lemma not_prime_dvd_factor_degree_of_unique {V : Type*} [Fintype V]
    {G H X : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel X.Adj]
    (hpair : IsGraphicalPair G (Equiv.refl V) H (Equiv.refl V))
    (hloop : (graphicalProductDigraph G (Equiv.refl V) H (Equiv.refl V)).IsLoopless)
    (hprod : graphicalMatrixProduct G (Equiv.refl V) H (Equiv.refl V) = X)
    (hpos : ∀ u : V, 0 < X.degree u) {v : V} {p : ℕ} (hp : p.Prime)
    (hdvdG : p ∣ G.degree v) (hcop : ∀ u : V, u ≠ v → Nat.Coprime p (X.degree u)) : False := by
  classical
  have hdeg_v := degree_eq_mul_of_refl_graphicalPair hpair hloop hprod v
  have hHpos : 0 < H.degree v := by
    have := hpos v
    rcases Nat.eq_zero_or_pos (H.degree v) with h0 | hgt
    · rw [h0, mul_zero] at hdeg_v; omega
    · exact hgt
  obtain ⟨v', hv'⟩ := (H.degree_pos_iff_exists_adj v).mp hHpos
  have hv'ne : v' ≠ v := (H.ne_of_adj hv').symm
  have hGeq : G.degree v = G.degree v' := degree_eq_of_adj_right_refl hpair hv'
  have hdvdG' : p ∣ G.degree v' := hGeq ▸ hdvdG
  have hdeg_v' := degree_eq_mul_of_refl_graphicalPair hpair hloop hprod v'
  have hdvdX' : p ∣ X.degree v' := hdeg_v' ▸ dvd_mul_of_dvd_left hdvdG' (H.degree v')
  exact hp.not_dvd_one ((hcop v' hv'ne).dvd_of_dvd_mul_left (by simpa using hdvdX'))

/-- **Unique prime degree divisor obstruction** (Lemma 3.5): if every vertex of
`X` has positive degree and some prime `p` divides `X.degree v` while being coprime to `X.degree u`
for every `u ≠ v`, then `X` is not MPF. -/
theorem not_isMPF_of_exists_prime_dvd_unique_degree {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hpos : ∀ u : V, 0 < X.degree u) {v : V} {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ X.degree v) (hcop : ∀ u : V, u ≠ v → Nat.Coprime p (X.degree u)) :
    ¬ IsMPF X := by
  classical
  intro hX
  obtain ⟨G, H, hpair, hloop, hprod, _⟩ := hX.exists_refl_graphicalPair
  have hdeg_v := degree_eq_mul_of_refl_graphicalPair hpair hloop hprod v
  rcases hp.dvd_mul.mp (hdeg_v ▸ hdvd) with hdvdG | hdvdH
  · exact not_prime_dvd_factor_degree_of_unique hpair hloop hprod hpos hp hdvdG hcop
  · have hloop' : (graphicalProductDigraph H (Equiv.refl V) G (Equiv.refl V)).IsLoopless := by
      rwa [graphicalProductDigraph_comm hpair.symm]
    have hprod' : graphicalMatrixProduct H (Equiv.refl V) G (Equiv.refl V) = X :=
      (graphicalMatrixProduct_comm H (Equiv.refl V) G (Equiv.refl V)).trans hprod
    exact not_prime_dvd_factor_degree_of_unique hpair.symm hloop' hprod' hpos hp hdvdH hcop

/-- The central hub `none` of `wheelGraph r` has degree `r`. -/
private lemma degree_wheelGraph_none (r : ℕ) : (wheelGraph r).degree none = r := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (wheelGraph r).neighborFinset none =
      Finset.univ.map ⟨some, Option.some_injective _⟩ := by
    ext x
    cases x <;> simp
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `3 ≤ r`, every rim vertex `some i` of `wheelGraph r` has degree `3`. -/
private lemma degree_wheelGraph_some {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    (wheelGraph r).degree (some i) = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  revert i
  rw [Nat.add_comm 3 m]
  intro i
  rw [← card_neighborFinset_eq_degree]
  have hset : (wheelGraph (m + 3)).neighborFinset (some i) =
      insert none
        (((cycleGraph (m + 3)).neighborFinset i).map ⟨some, Option.some_injective _⟩) := by
    ext x
    cases x <;> simp
  have hnotmem : none ∉
      ((cycleGraph (m + 3)).neighborFinset i).map ⟨some, Option.some_injective _⟩ := by simp
  rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_map, card_neighborFinset_eq_degree,
    cycleGraph_degree_three_le]

/-- Odd-order wheel graphs $W_{2n+1}$ (`wheelGraph (2 * n)` on `Option (Fin (2 * n))`) with
`1 ≤ n` are not MPF (Corollary 3.6(1)). -/
theorem not_isMPF_wheelGraph_even {n : ℕ} (hn : 1 ≤ n) : ¬ IsMPF (wheelGraph (2 * n)) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · intro hMPF
    have hcard : (wheelGraph 2).edgeFinset.card = 3 := by decide
    obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
    rw [hcard] at hm
    omega
  · refine not_isMPF_of_exists_prime_dvd_unique_degree ?_ (v := none) Nat.prime_two ?_ ?_
    · rintro (_ | i)
      · rw [degree_wheelGraph_none]; omega
      · rw [degree_wheelGraph_some (by omega) i]; omega
    · rw [degree_wheelGraph_none]; exact dvd_mul_right 2 n
    · rintro (_ | i) hne
      · exact (hne rfl).elim
      · rw [degree_wheelGraph_some (by omega) i]; decide

/-- Every integer `2 ≤ n` that is not a positive power of `2` admits an odd prime divisor. -/
private lemma exists_odd_prime_dvd_of_ne_two_pow :
    ∀ n : ℕ, 2 ≤ n → (∀ k : ℕ, 1 ≤ k → n ≠ 2 ^ k) → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn2 hpow
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have hm_ne_one : m ≠ 1 := fun hm1 ↦ hpow 1 le_rfl (by omega)
      have hm2 : 2 ≤ m := by omega
      have hmpow : ∀ k : ℕ, 1 ≤ k → m ≠ 2 ^ k := fun k hk hmk ↦
        hpow (k + 1) (by omega) (by rw [hmk, pow_succ]; omega)
      obtain ⟨p, hp, hp2, hpm⟩ := ih m (by omega) hm2 hmpow
      exact ⟨p, hp, hp2, dvd_add hpm hpm⟩
    · refine ⟨n.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd n⟩
      intro hmin2
      have hdvd2 : 2 ∣ n := hmin2 ▸ Nat.minFac_dvd n
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨c, hc⟩ := hdvd2
      omega

/-- Friendship graphs $F_n$ (`friendshipGraph n`) with `1 ≤ n` and `n` not a positive power of `2`
are not MPF (Corollary 3.6(2)). -/
theorem not_isMPF_friendshipGraph_of_ne_two_pow {n : ℕ} (hn : 1 ≤ n)
    (hpow : ∀ k : ℕ, 1 ≤ k → n ≠ 2 ^ k) : ¬ IsMPF (friendshipGraph n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · intro hMPF
    obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
    rw [card_edgeFinset_friendshipGraph] at hm
    omega
  · obtain ⟨p, hp, hp2, hpn⟩ := exists_odd_prime_dvd_of_ne_two_pow n hn2 hpow
    refine not_isMPF_of_exists_prime_dvd_unique_degree ?_ (v := Sum.inl 0) hp ?_ ?_
    · rintro (u | x)
      · rw [degree_friendshipGraph_inl]; omega
      · rw [degree_friendshipGraph_inr]; omega
    · rw [degree_friendshipGraph_inl]
      exact dvd_mul_of_dvd_right hpn 2
    · rintro (u | x) hne
      · exact (hne (congrArg Sum.inl (Subsingleton.elim u 0))).elim
      · rw [degree_friendshipGraph_inr, hp.coprime_iff_not_dvd]
        intro hp_dvd_two
        have hple : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd_two
        have hpge : 2 ≤ p := hp.two_le
        omega

/-- Boundary sharpness for `not_isMPF_friendshipGraph_of_ne_two_pow`: the 1-vertex friendship graph
`friendshipGraph 0` is MPF. -/
theorem isMPF_friendshipGraph_zero : IsMPF (friendshipGraph 0) :=
  isMPF_of_subsingleton (friendshipGraph 0)

end UniquePrimeDegreeObstruction

/-! ### 3. Prime-Degree Multiplicity Parity, Counterexample, Paths, and $K_{p,q}$ -/

section PrimeDegreeMultiplicity

/-- One-sided involution step for `even_card_filter_degree_eq_prime_of_isMPF`: vertices with
`G.degree u = p` and `H.degree u = 1` pair up along their unique `H`-edges. -/
private lemma even_card_filter_deg_prime_one {V : Type*} [Fintype V]
    {G H X : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel X.Adj]
    (hpair : IsGraphicalPair G (Equiv.refl V) H (Equiv.refl V))
    (hloop : (graphicalProductDigraph G (Equiv.refl V) H (Equiv.refl V)).IsLoopless)
    (hprod : graphicalMatrixProduct G (Equiv.refl V) H (Equiv.refl V) = X)
    {p : ℕ} (hp : p.Prime)
    (hmult : ∀ u : V, 0 < X.degree u → p ∣ X.degree u → X.degree u = p) :
    Even (Finset.univ.filter fun u : V ↦ G.degree u = p ∧ H.degree u = 1).card := by
  classical
  let Z₁ := Finset.univ.filter fun u : V ↦ G.degree u = p ∧ H.degree u = 1
  have huniqH : ∀ {u : V}, H.degree u = 1 → ∃! v : V, H.Adj u v := fun {u} hdeg1 ↦ by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
    obtain ⟨v, hv⟩ := hdeg1
    refine ⟨v, (mem_neighborFinset H u v).mp (hv ▸ Finset.mem_singleton_self v), fun w hw ↦ ?_⟩
    exact Finset.mem_singleton.mp (hv ▸ (mem_neighborFinset H u w).mpr hw)
  let f : V → V := fun u ↦ if h : ∃ v : V, H.Adj u v then h.choose else u
  have hf_spec : ∀ {u : V}, H.degree u = 1 →
      H.Adj u (f u) ∧ ∀ w : V, H.Adj u w → w = f u := fun {u} hdeg1 ↦ by
    obtain ⟨v₀, hv₀, huniq⟩ := huniqH hdeg1
    have hex : ∃ v : V, H.Adj u v := ⟨v₀, hv₀⟩
    have hfu : f u = hex.choose := by simp [f, hex]
    refine ⟨hfu ▸ hex.choose_spec, fun w hw ↦ ?_⟩
    rw [hfu]
    exact (huniq w hw).trans (huniq hex.choose hex.choose_spec).symm
  have hZ₁_mem : ∀ u ∈ Z₁, f u ∈ Z₁ := fun u hu ↦ by
    obtain ⟨_, hGu, hHu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hadj, _⟩ := hf_spec hHu
    have hGfu : G.degree (f u) = p := (degree_eq_of_adj_right_refl hpair hadj).symm.trans hGu
    have hHfu_pos : 0 < H.degree (f u) := (H.degree_pos_iff_exists_adj (f u)).mpr ⟨u, hadj.symm⟩
    have hXfu_deg : X.degree (f u) = p * H.degree (f u) := by
      rw [degree_eq_mul_of_refl_graphicalPair hpair hloop hprod (f u), hGfu]
    have hXfu_pos : 0 < X.degree (f u) := by
      rw [hXfu_deg]; exact Nat.mul_pos hp.pos hHfu_pos
    have hXfu_eq : X.degree (f u) = p :=
      hmult (f u) hXfu_pos (hXfu_deg ▸ dvd_mul_right p (H.degree (f u)))
    have hHfu : H.degree (f u) = 1 := by
      have hp_pos := hp.pos
      have : p * H.degree (f u) = p * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGfu, hHfu⟩
  have hZ₁_inv : ∀ u ∈ Z₁, f (f u) = u := fun u hu ↦ by
    obtain ⟨_, _, hHu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, _, hHfu⟩ := Finset.mem_filter.mp (hZ₁_mem u hu)
    exact ((hf_spec hHfu).2 u (hf_spec hHu).1.symm).symm
  have hZ₁_ne : ∀ u ∈ Z₁, f u ≠ u := fun u hu ↦ by
    obtain ⟨_, _, hHu⟩ := Finset.mem_filter.mp hu
    exact (H.ne_of_adj (hf_spec hHu).1).symm
  exact even_card_of_involutive_ne Z₁ f hZ₁_mem hZ₁_inv hZ₁_ne

/-- **Prime-degree multiplicity parity** (repaired Lemma 3.7): if `X` is an MPF
graph and no vertex of `X` has degree equal to a proper positive multiple of a prime `p`, then the
number of vertices of `X` of degree `p` is even. -/
theorem even_card_filter_degree_eq_prime_of_isMPF {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {p : ℕ} (hp : p.Prime) (hX : IsMPF X)
    (hmult : ∀ u : V, 0 < X.degree u → p ∣ X.degree u → X.degree u = p) :
    Even (Finset.univ.filter fun u : V ↦ X.degree u = p).card := by
  classical
  obtain ⟨G, H, hpair, hloop, hprod, _⟩ := hX.exists_refl_graphicalPair
  let Z₁ := Finset.univ.filter fun u : V ↦ G.degree u = p ∧ H.degree u = 1
  let Z₂ := Finset.univ.filter fun u : V ↦ H.degree u = p ∧ G.degree u = 1
  have heven₁ : Even Z₁.card := even_card_filter_deg_prime_one hpair hloop hprod hp hmult
  have hloop' : (graphicalProductDigraph H (Equiv.refl V) G (Equiv.refl V)).IsLoopless := by
    rwa [graphicalProductDigraph_comm hpair.symm]
  have hprod' : graphicalMatrixProduct H (Equiv.refl V) G (Equiv.refl V) = X :=
    (graphicalMatrixProduct_comm H (Equiv.refl V) G (Equiv.refl V)).trans hprod
  have heven₂ : Even Z₂.card := even_card_filter_deg_prime_one hpair.symm hloop' hprod' hp hmult
  have hdisj : Disjoint Z₁ Z₂ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨_, hGu, _⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, _, hGu1⟩ := Finset.mem_filter.mp hu₂
    exact hp.ne_one (hGu.symm.trans hGu1)
  have hunion : (Finset.univ.filter fun u : V ↦ X.degree u = p) = Z₁ ∪ Z₂ := by
    ext u
    simp only [Z₁, Z₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [degree_eq_mul_of_refl_graphicalPair hpair hloop hprod u]
    constructor
    · intro hmul
      have hdvd : G.degree u ∣ p := ⟨H.degree u, hmul.symm⟩
      rcases (Nat.dvd_prime hp).mp hdvd with hG1 | hGp
      · right
        refine ⟨?_, hG1⟩
        rw [hG1, one_mul] at hmul
        exact hmul
      · left
        refine ⟨hGp, ?_⟩
        have hp_pos := hp.pos
        have : p * H.degree u = p * 1 := by
          calc p * H.degree u = G.degree u * H.degree u := by rw [hGp]
            _ = p := hmul
            _ = p * 1 := (mul_one p).symm
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
    · rintro (⟨hG, hH⟩ | ⟨hH, hG⟩) <;> simp [hG, hH]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  exact heven₁.add heven₂

/-- First factor $4 K_3$ on `Fin 4 × Fin 3` for the counterexample to literal Lemma 3.7. -/
def primeDegreeCounterexampleG : SimpleGraph (Fin 4 × Fin 3) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- Definitional unfolding of `primeDegreeCounterexampleG`. -/
lemma primeDegreeCounterexampleG_def :
    primeDegreeCounterexampleG =
      { Adj := fun u v : Fin 4 × Fin 3 ↦ u.1 = v.1 ∧ u.2 ≠ v.2
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless.irrefl := fun _ h ↦ h.2 rfl } := by rfl

/-- Adjacency characterization of `primeDegreeCounterexampleG`. -/
@[simp, grind =]
theorem primeDegreeCounterexampleG_adj (u v : Fin 4 × Fin 3) :
    primeDegreeCounterexampleG.Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := .rfl

/-- Decidable adjacency on `primeDegreeCounterexampleG`. -/
instance instDecidableRelPrimeDegreeCounterexampleGAdj :
    DecidableRel primeDegreeCounterexampleG.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- Second factor $3 K_{1,3}$ on `Fin 4 × Fin 3` for the counterexample to literal Lemma 3.7. -/
def primeDegreeCounterexampleH : SimpleGraph (Fin 4 × Fin 3) where
  Adj u v := u.2 = v.2 ∧ ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0))
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := by rcases h.2 with ⟨h0, hne⟩ | ⟨h0, hne⟩ <;> exact hne h0

/-- Definitional unfolding of `primeDegreeCounterexampleH`. -/
lemma primeDegreeCounterexampleH_def :
    primeDegreeCounterexampleH =
      { Adj := fun u v : Fin 4 × Fin 3 ↦
          u.2 = v.2 ∧ ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0))
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless.irrefl := fun _ h ↦ by
          rcases h.2 with ⟨h0, hne⟩ | ⟨h0, hne⟩ <;> exact hne h0 } := by rfl

/-- Adjacency characterization of `primeDegreeCounterexampleH`. -/
@[simp, grind =]
theorem primeDegreeCounterexampleH_adj (u v : Fin 4 × Fin 3) :
    primeDegreeCounterexampleH.Adj u v ↔
      u.2 = v.2 ∧ ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)) := .rfl

/-- Decidable adjacency on `primeDegreeCounterexampleH`. -/
instance instDecidableRelPrimeDegreeCounterexampleHAdj :
    DecidableRel primeDegreeCounterexampleH.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u.2 = v.2 ∧ ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0))))

/-- Connected 12-vertex product graph $K_{1,3} \times K_3$ on `Fin 4 × Fin 3` witnessing that an MPF
graph can have an odd number (`9`) of vertices of prime degree `2` when proper multiples (`6`) are
present. -/
def primeDegreeCounterexampleX : SimpleGraph (Fin 4 × Fin 3) where
  Adj u v := ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)) ∧ u.2 ≠ v.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- Definitional unfolding of `primeDegreeCounterexampleX`. -/
lemma primeDegreeCounterexampleX_def :
    primeDegreeCounterexampleX =
      { Adj := fun u v : Fin 4 × Fin 3 ↦
          ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)) ∧ u.2 ≠ v.2
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless.irrefl := fun _ h ↦ h.2 rfl } := by rfl

/-- Adjacency characterization of `primeDegreeCounterexampleX`. -/
@[simp, grind =]
theorem primeDegreeCounterexampleX_adj (u v : Fin 4 × Fin 3) :
    primeDegreeCounterexampleX.Adj u v ↔
      ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)) ∧ u.2 ≠ v.2 := .rfl

/-- Decidable adjacency on `primeDegreeCounterexampleX`. -/
instance instDecidableRelPrimeDegreeCounterexampleXAdj :
    DecidableRel primeDegreeCounterexampleX.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)) ∧ u.2 ≠ v.2))

/-- `primeDegreeCounterexampleX` is connected. -/
theorem connected_primeDegreeCounterexampleX : primeDegreeCounterexampleX.Connected := by
  have hreach : ∀ u : Fin 4 × Fin 3, primeDegreeCounterexampleX.Reachable u (0, 0) := by
    rintro ⟨a, b⟩
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; exact Reachable.refl (0, 0)
      · by_cases hb1 : b = 1
        · subst hb1
          have h1 : primeDegreeCounterexampleX.Adj (0, 1) (1, 2) := by decide
          have h2 : primeDegreeCounterexampleX.Adj (1, 2) (0, 0) := by decide
          exact h1.reachable.trans h2.reachable
        · have hb2 : b = 2 := by omega
          subst hb2
          have h1 : primeDegreeCounterexampleX.Adj (0, 2) (1, 1) := by decide
          have h2 : primeDegreeCounterexampleX.Adj (1, 1) (0, 0) := by decide
          exact h1.reachable.trans h2.reachable
    · by_cases hb : b = 0
      · subst hb
        have h1 : primeDegreeCounterexampleX.Adj (a, 0) (0, 1) :=
          ⟨.inr ⟨rfl, ha⟩, show (0 : Fin 3) ≠ 1 by decide⟩
        have h2 : primeDegreeCounterexampleX.Adj (0, 1) (1, 2) := by decide
        have h3 : primeDegreeCounterexampleX.Adj (1, 2) (0, 0) := by decide
        exact h1.reachable.trans (h2.reachable.trans h3.reachable)
      · exact (primeDegreeCounterexampleX_adj (a, b) (0, 0)).mpr ⟨.inr ⟨rfl, ha⟩, hb⟩ |>.reachable
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

/-- `primeDegreeCounterexampleX` is an MPF graph, factored by `primeDegreeCounterexampleG` and
`primeDegreeCounterexampleH`. -/
theorem isMPF_primeDegreeCounterexampleX : IsMPF primeDegreeCounterexampleX := by
  rw [isMPF_iff_exists_mul_adjMatrix]
  refine ⟨primeDegreeCounterexampleG, primeDegreeCounterexampleH, inferInstance, inferInstance, ?_⟩
  ext u v
  simp only [Matrix.mul_apply, adjMatrix_apply]
  revert u v
  decide

/-- `primeDegreeCounterexampleX` has exactly `9` vertices of prime degree `2`. -/
theorem card_filter_degree_primeDegreeCounterexampleX_eq_two :
    (Finset.univ.filter fun u : Fin 4 × Fin 3 ↦ primeDegreeCounterexampleX.degree u = 2).card = 9 :=
  by decide

/-- The multiplicity of the prime degree `2` in `primeDegreeCounterexampleX` is odd (`9`). -/
theorem not_even_card_filter_degree_primeDegreeCounterexampleX_eq_two :
    ¬ Even (Finset.univ.filter
      fun u : Fin 4 × Fin 3 ↦ primeDegreeCounterexampleX.degree u = 2).card := by
  rw [card_filter_degree_primeDegreeCounterexampleX_eq_two]
  decide

/-- Vertex degrees in `pathGraph m` for `2 ≤ m`: endpoints have degree `1` and internal vertices
have degree `2`. -/
private lemma degree_pathGraph_of_two_le {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    (pathGraph m).degree u = if u.val = 0 ∨ u.val = m - 1 then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  split_ifs with h_end
  · rcases h_end with hu0 | hum
    · have hset : (pathGraph m).neighborFinset u = {⟨1, by omega⟩} := by
        ext v; simp only [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · have hset : (pathGraph m).neighborFinset u = {⟨m - 2, by omega⟩} := by
        ext v; simp only [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
  · push Not at h_end
    have hset : (pathGraph m).neighborFinset u =
        {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, pathGraph_adj,
        Fin.ext_iff]
      omega
    rw [hset, Finset.card_pair]
    intro heq
    have := Fin.mk.inj heq
    omega

/-- Odd-order path graphs `pathGraph (2 * n + 1)` with `1 ≤ n` are not MPF
(Corollary 3.8(1)). -/
theorem not_isMPF_pathGraph_odd {n : ℕ} (hn : 1 ≤ n) : ¬ IsMPF (pathGraph (2 * n + 1)) := by
  intro hMPF
  have heven := even_card_filter_degree_eq_prime_of_isMPF Nat.prime_two hMPF fun u _ hdvd ↦ by
    have hdeg := degree_pathGraph_of_two_le (by omega) u
    split_ifs at hdeg <;> omega
  have hcard : (Finset.univ.filter fun u : Fin (2 * n + 1) ↦
      (pathGraph (2 * n + 1)).degree u = 2).card = 2 * n - 1 := by
    rw [← Fintype.card_fin (2 * n - 1)]
    refine Eq.symm (Finset.card_bij
      (fun (i : Fin (2 * n - 1)) _ ↦ (⟨i.val + 1, by omega⟩ : Fin (2 * n + 1)))
      (fun i _ ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_) (fun u hu ↦ ?_))
    · rw [Finset.mem_filter, degree_pathGraph_of_two_le (by omega)]
      refine ⟨Finset.mem_univ _, by
        dsimp only
        exact ite_eq_right_of_eq_false _ _ (eq_false (by have := i.isLt; omega))⟩
    · have := Fin.mk.inj heq; exact Fin.ext (by omega)
    · rw [Finset.mem_filter, degree_pathGraph_of_two_le (by omega)] at hu
      rcases hu with ⟨_, hdeg⟩
      split_ifs at hdeg with hend
      · omega
      · push Not at hend
        exact ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  obtain ⟨k, hk⟩ := heven
  omega

/-- Left-part vertices of `completeBipartiteGraph V W` have degree `Fintype.card W`. -/
private lemma degree_completeBipartiteGraph_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (u : V) :
    (completeBipartiteGraph V W).degree (Sum.inl u) = Fintype.card W := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph V W).neighborFinset (Sum.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp
  rw [hset, Finset.card_map, Finset.card_univ]

/-- Right-part vertices of `completeBipartiteGraph V W` have degree `Fintype.card V`. -/
private lemma degree_completeBipartiteGraph_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (w : W) :
    (completeBipartiteGraph V W).degree (Sum.inr w) = Fintype.card V := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph V W).neighborFinset (Sum.inr w) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x <;> simp
  rw [hset, Finset.card_map, Finset.card_univ]

/-- Helper for `not_isMPF_completeBipartiteGraph_primes` when the right prime `q` is odd. -/
private lemma not_isMPF_completeBipartiteGraph_primes_of_odd {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hq_odd : Odd q) :
    ¬ IsMPF (completeBipartiteGraph (Fin p) (Fin q)) := by
  classical
  intro hMPF
  have heven := even_card_filter_degree_eq_prime_of_isMPF hp hMPF fun u _ hdvd ↦ by
    rcases u with i | j
    · rw [degree_completeBipartiteGraph_inl, Fintype.card_fin] at hdvd ⊢
      exact absurd ((hq.dvd_iff_eq hp.ne_one).mp hdvd).symm hpq
    · rw [degree_completeBipartiteGraph_inr, Fintype.card_fin]
  have hfilter : (Finset.univ.filter fun u : Fin p ⊕ Fin q ↦
      (completeBipartiteGraph (Fin p) (Fin q)).degree u = p) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext u
    rcases u with i | j
    · simp [degree_completeBipartiteGraph_inl, hpq.symm]
    · simp [degree_completeBipartiteGraph_inr]
  rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin] at heven
  exact (Nat.not_even_iff_odd.mpr hq_odd) heven

/-- Complete bipartite graphs `completeBipartiteGraph (Fin p) (Fin q)` for distinct primes `p ≠ q`
are not MPF (Corollary 3.8(2)). -/
theorem not_isMPF_completeBipartiteGraph_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : ¬ IsMPF (completeBipartiteGraph (Fin p) (Fin q)) := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · have hp_odd : Odd p := (hp.eq_two_or_odd').resolve_left hpq
    let swapIso : completeBipartiteGraph (Fin p) (Fin 2) ≃g
        completeBipartiteGraph (Fin 2) (Fin p) :=
      { toEquiv := Equiv.sumComm (Fin p) (Fin 2)
        map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp }
    rw [iso_isMPF_iff swapIso]
    exact not_isMPF_completeBipartiteGraph_primes_of_odd hq hp hpq.symm hp_odd
  · exact not_isMPF_completeBipartiteGraph_primes_of_odd hp hq hpq hq_odd

/-- Every nontrivial path graph `pathGraph n` with `2 ≤ n` is not MPF
(Proposition 3.9). -/
theorem not_isMPF_pathGraph {n : ℕ} (hn : 2 ≤ n) : ¬ IsMPF (pathGraph n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact not_isMPF_pathGraph_even (by omega)
  · exact not_isMPF_pathGraph_odd (by omega)

/-- Boundary sharpness for `not_isMPF_pathGraph`: the empty path graph `pathGraph 0` is MPF. -/
theorem isMPF_pathGraph_zero : IsMPF (pathGraph 0) :=
  isMPF_of_subsingleton (pathGraph 0)

/-- Boundary sharpness for `not_isMPF_pathGraph`: the 1-vertex path graph `pathGraph 1` is MPF. -/
theorem isMPF_pathGraph_one : IsMPF (pathGraph 1) :=
  isMPF_of_subsingleton (pathGraph 1)

end PrimeDegreeMultiplicity

/-! ### 4. Universal-Vertex Obstruction on Even-Order Graphs and Wheel Graphs -/

section UniversalVertexObstruction

/-- **Universal-vertex obstruction on even-order graphs** (Proposition 3.10): if `Fintype.card
V` is even and some vertex `x : V` has degree
`Fintype.card V - 1`, then `X` is not MPF. -/
theorem not_isMPF_of_even_card_of_exists_degree_pred {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] (heven : Even (Fintype.card V))
    (hdeg : ∃ x : V, X.degree x = Fintype.card V - 1) :
    ¬ IsMPF X := by
  classical
  obtain ⟨x, hx⟩ := hdeg
  have hne : Nonempty V := ⟨x⟩
  have hpos_card : 0 < Fintype.card V := Fintype.card_pos
  have hodd_pred : Odd (Fintype.card V - 1) := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - 1, by omega⟩
  have hsub : X.neighborFinset x ⊆ ({x}ᶜ : Finset V) := fun y hy ↦ by
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact (X.ne_of_adj ((mem_neighborFinset X x y).mp hy)).symm
  have hcompl_card : ({x}ᶜ : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton]
  have hnbhd : X.neighborFinset x = ({x}ᶜ : Finset V) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hx, hcompl_card])
  have hadj_univ : ∀ {y : V}, y ≠ x → X.Adj x y := fun {y} hyx ↦ by
    rw [← mem_neighborFinset, hnbhd, Finset.mem_compl, Finset.mem_singleton]
    exact hyx
  intro hX
  obtain ⟨G, H, hpair, hloop, hprod, _⟩ := hX.exists_refl_graphicalPair
  have hx_mul := degree_eq_mul_of_refl_graphicalPair hpair hloop hprod x
  have hGodd : Odd (G.degree x) := (Nat.odd_mul.mp (hx_mul ▸ hx ▸ hodd_pred)).1
  let B := G.neighborFinset x
  have hmid_uniq : ∀ {v : V}, v ∈ B → ∃! w : V, G.Adj x w ∧ H.Adj w v := fun {v} hvB ↦ by
    have hvx : v ≠ x := (G.ne_of_adj ((mem_neighborFinset G x v).mp hvB)).symm
    have hx_adj : (graphicalMatrixProduct G (Equiv.refl V) H (Equiv.refl V)).Adj x v :=
      hprod.symm ▸ hadj_univ hvx
    have hM1 : matrixProductAdj G (Equiv.refl V) H (Equiv.refl V) x v = 1 :=
      (hpair.graphicalMatrixProduct_adj_iff hloop x v).mp hx_adj
    rw [matrixProductAdj_apply_eq_card_filter, Finset.card_eq_one] at hM1
    obtain ⟨w, hw⟩ := hM1
    have hmem : ∀ z : V, G.Adj x z ∧ H.Adj z v ↔ z = w := fun z ↦ by
      simpa [relabel_adj] using Finset.ext_iff.mp hw z
    exact ⟨w, (hmem w).mpr rfl, fun z hz ↦ (hmem z).mp hz⟩
  let f : V → V := fun v ↦ if h : ∃ w : V, G.Adj x w ∧ H.Adj w v then h.choose else v
  have hf_spec : ∀ {v : V}, v ∈ B →
      (G.Adj x (f v) ∧ H.Adj (f v) v) ∧ ∀ w : V, G.Adj x w ∧ H.Adj w v → w = f v :=
    fun {v} hvB ↦ by
      obtain ⟨w₀, hw₀, huniq⟩ := hmid_uniq hvB
      have hex : ∃ w : V, G.Adj x w ∧ H.Adj w v := ⟨w₀, hw₀⟩
      have hfv : f v = hex.choose := by simp [f, hex]
      refine ⟨hfv ▸ hex.choose_spec, fun w hw ↦ ?_⟩
      rw [hfv]
      exact (huniq w hw).trans (huniq hex.choose hex.choose_spec).symm
  have hB_mem : ∀ v ∈ B, f v ∈ B := fun v hvB ↦
    (mem_neighborFinset G x (f v)).mpr (hf_spec hvB).1.1
  have hB_inv : ∀ v ∈ B, f (f v) = v := fun v hvB ↦ by
    have hvG : G.Adj x v := (mem_neighborFinset G x v).mp hvB
    have hfvB : f v ∈ B := hB_mem v hvB
    exact ((hf_spec hfvB).2 v ⟨hvG, (hf_spec hvB).1.2.symm⟩).symm
  have hB_ne : ∀ v ∈ B, f v ≠ v := fun v hvB ↦ H.ne_of_adj (hf_spec hvB).1.2
  exact (Nat.not_even_iff_odd.mpr hGodd)
    (card_neighborFinset_eq_degree (G := G) (v := x) ▸
      even_card_of_involutive_ne B f hB_mem hB_inv hB_ne)

/-- Every vertex of `(⊤ : SimpleGraph V)` has degree `Fintype.card V - 1`. -/
private lemma degree_top_eq_card_sub_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl, Finset.card_singleton]

/-- Even-order complete graphs $K_{2n}$ (`⊤ : SimpleGraph (Fin (2 * n))`) with `1 ≤ n` are not MPF
(Corollary 3.11(1)). -/
theorem not_isMPF_completeGraph_even {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsMPF (⊤ : SimpleGraph (Fin (2 * n))) :=
  not_isMPF_of_even_card_of_exists_degree_pred
    (by rw [Fintype.card_fin]; exact ⟨n, by omega⟩)
    ⟨⟨0, by omega⟩, degree_top_eq_card_sub_one _⟩

/-- Boundary sharpness for `not_isMPF_completeGraph_even`: the empty complete graph on `Fin 0` is
MPF. -/
theorem isMPF_completeGraph_zero : IsMPF (⊤ : SimpleGraph (Fin 0)) :=
  isMPF_of_subsingleton (⊤ : SimpleGraph (Fin 0))

/-- The 1-vertex complete graph on `Fin 1` is MPF. -/
theorem isMPF_completeGraph_one : IsMPF (⊤ : SimpleGraph (Fin 1)) :=
  isMPF_of_subsingleton (⊤ : SimpleGraph (Fin 1))

/-- Even-order wheel graphs $W_{2n}$ (`wheelGraph (2 * n - 1)` on `Option (Fin (2 * n - 1))`) with
`1 ≤ n` are not MPF (Corollary 3.11(2)). -/
theorem not_isMPF_wheelGraph_odd {n : ℕ} (hn : 1 ≤ n) : ¬ IsMPF (wheelGraph (2 * n - 1)) := by
  refine not_isMPF_of_even_card_of_exists_degree_pred ?_ ⟨none, ?_⟩
  · rw [Fintype.card_option, Fintype.card_fin]
    exact ⟨n, by omega⟩
  · rw [degree_wheelGraph_none, Fintype.card_option, Fintype.card_fin]
    omega

/-- **Non-factorizability of wheel graphs** (Theorem 3.12): for every
`1 ≤ r`, the $(r + 1)$-vertex wheel graph `wheelGraph r` is not MPF. -/
theorem not_isMPF_wheelGraph {r : ℕ} (hr : 1 ≤ r) : ¬ IsMPF (wheelGraph r) := by
  rcases Nat.even_or_odd r with ⟨n, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact not_isMPF_wheelGraph_even (by omega)
  · have heq : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
    exact heq ▸ not_isMPF_wheelGraph_odd (n := k + 1) (by omega)

/-- Boundary sharpness for `not_isMPF_wheelGraph`: the 1-vertex wheel graph `wheelGraph 0` is
MPF. -/
theorem isMPF_wheelGraph_zero : IsMPF (wheelGraph 0) :=
  isMPF_of_subsingleton (wheelGraph 0)

end UniversalVertexObstruction

/-! ### 5. Labelings Forcing Loops or Isolated Vertices (Proposition 3.13) -/

section LabelingsLoopsAndIsolatedVertices

/-- **Labelings forcing non-graphical products, loops, or isolated vertices** (repaired
Proposition 3.13): on `Fin n` with `1 ≤ n`, there do not exist simple graphs
`G, H : SimpleGraph (Fin n)` such that *every* pair of labelings `g, h : Fin n ≃ Fin n` forms a
loopless graphical pair whose product has no isolated vertices. -/
theorem not_exists_all_labelings_graphicalPair_loopless_no_isolated {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ G H : SimpleGraph (Fin n),
      ∀ g h : Fin n ≃ Fin n,
        IsGraphicalPair G g H h ∧
        (graphicalProductDigraph G g H h).IsLoopless ∧
        ∀ i : Fin n, ¬ (graphicalMatrixProduct G g H h).IsIsolated i := by
  rintro ⟨G, H, hall⟩
  by_cases hGbot : G = ⊥
  · subst hGbot
    have hiso : (graphicalMatrixProduct (⊥ : SimpleGraph (Fin n)) (Equiv.refl (Fin n))
        H (Equiv.refl (Fin n))).IsIsolated ⟨0, hn⟩ := by
      intro j
      simp [graphicalMatrixProduct_adj, matrixProductAdj_def, relabel_refl]
    exact (hall (Equiv.refl (Fin n)) (Equiv.refl (Fin n))).2.2 ⟨0, hn⟩ hiso
  · by_cases hHbot : H = ⊥
    · subst hHbot
      have hiso : (graphicalMatrixProduct G (Equiv.refl (Fin n))
          (⊥ : SimpleGraph (Fin n)) (Equiv.refl (Fin n))).IsIsolated ⟨0, hn⟩ := by
        intro j
        simp [graphicalMatrixProduct_adj, matrixProductAdj_def, relabel_refl]
      exact (hall (Equiv.refl (Fin n)) (Equiv.refl (Fin n))).2.2 ⟨0, hn⟩ hiso
    · have hexG : ∃ u₁ u₂ : Fin n, G.Adj u₁ u₂ := by
        by_contra! hno
        exact hGbot (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
          propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
      have hexH : ∃ v₁ v₂ : Fin n, H.Adj v₁ v₂ := by
        by_contra! hno
        exact hHbot (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
          propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
      obtain ⟨u₁, u₂, hu⟩ := hexG
      obtain ⟨v₁, v₂, hv⟩ := hexH
      classical
      let τ₁ : Fin n ≃ Fin n := Equiv.swap v₁ u₁
      let w : Fin n := τ₁ v₂
      have hτ₁v₁ : τ₁ v₁ = u₁ := Equiv.swap_apply_left v₁ u₁
      have hu₁w : u₁ ≠ w := fun heq ↦ hv.ne (τ₁.injective (hτ₁v₁.trans heq))
      let τ₂ : Fin n ≃ Fin n := Equiv.swap w u₂
      let h : Fin n ≃ Fin n := τ₁.trans τ₂
      have h_v₁ : h v₁ = u₁ := by
        change τ₂ (τ₁ v₁) = u₁
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu₁w hu.ne]
      have h_v₂ : h v₂ = u₂ := by
        change τ₂ w = u₂
        exact Equiv.swap_apply_left w u₂
      obtain ⟨hpair, hloop, _⟩ := hall (Equiv.refl (Fin n)) h
      have hdisj := (graphicalProductDigraph_isLoopless_iff_disjoint hpair).mp hloop
      have hadjG : (relabel G (Equiv.refl (Fin n))).Adj u₁ u₂ := by rwa [relabel_refl]
      have hadjH : (relabel H h).Adj u₁ u₂ := by
        rw [relabel_adj, ← h_v₁, ← h_v₂, h.symm_apply_apply, h.symm_apply_apply]
        exact hv
      exact SimpleGraph.disjoint_left.mp hdisj u₁ u₂ hadjG hadjH

/-- Boundary sharpness at `n = 0` for
`not_exists_all_labelings_graphicalPair_loopless_no_isolated`. -/
theorem exists_all_labelings_graphicalPair_loopless_no_isolated_zero :
    ∃ G H : SimpleGraph (Fin 0),
      ∀ g h : Fin 0 ≃ Fin 0,
        IsGraphicalPair G g H h ∧
        (graphicalProductDigraph G g H h).IsLoopless ∧
        ∀ i : Fin 0, ¬ (graphicalMatrixProduct G g H h).IsIsolated i := by
  refine ⟨⊥, ⊥, fun g h ↦ ⟨isGraphicalPair_iff.mpr ⟨?_, ?_⟩, ?_, fun i ↦ i.elim0⟩⟩
  · ext i; exact i.elim0
  · rw [AssociationScheme.isZeroOneMatrix_iff]; intro i; exact i.elim0
  · rw [Digraph.isLoopless_iff]; intro i; exact i.elim0

/-- Step-doubling permutation `i ↦ 2 * i` on `Fin 5` mapping `cycleGraph 5` onto
`examplePentagram`. -/
private def doublePermFinFive : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- Non-vacuity of graphical pairs for `(cycleGraph 5, cycleGraph 5)`: under `Equiv.refl (Fin 5)`
and `i ↦ 2 * i`, two copies of `cycleGraph 5` form a graphical pair. -/
theorem exists_isGraphicalPair_cycleGraph_five :
    ∃ g h : Fin 5 ≃ Fin 5, IsGraphicalPair (cycleGraph 5) g (cycleGraph 5) h := by
  refine ⟨Equiv.refl (Fin 5), doublePermFinFive, ?_⟩
  have hrel : relabel (cycleGraph 5) doublePermFinFive = examplePentagram := by
    ext u v
    rw [relabel_adj]
    revert u v
    decide
  have hmp : matrixProductAdj (cycleGraph 5) (Equiv.refl (Fin 5))
      (cycleGraph 5) doublePermFinFive =
      matrixProductAdj (cycleGraph 5) (Equiv.refl (Fin 5))
        examplePentagram (Equiv.refl (Fin 5)) := by
    rw [matrixProductAdj_def, matrixProductAdj_def, hrel, relabel_refl, relabel_refl]
  rw [isGraphicalPair_iff, hmp, ← isGraphicalPair_iff]
  exact isGraphicalPair_cycleGraph_five_examplePentagram

/-- When the first factor `cycleGraph 5` carries the identity labeling, every graphical pair with a
relabeled `cycleGraph 5` is loopless. -/
private lemma isLoopless_cycleGraph_five_refl_of_isGraphicalPair (σ : Equiv.Perm (Fin 5))
    (hpair : IsGraphicalPair (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ) :
    (graphicalProductDigraph (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ).IsLoopless := by
  rw [hpair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero]
  have hsymm : ∀ i j : Fin 5,
      matrixProductAdj (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ i j =
      matrixProductAdj (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ j i :=
    fun i j ↦ hpair.isSymm.apply j i
  have hzo : ∀ i j : Fin 5,
      matrixProductAdj (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ i j = 0 ∨
      matrixProductAdj (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ i j = 1 :=
    AssociationScheme.isZeroOneMatrix_iff.mp hpair.isZeroOneMatrix
  clear hpair
  simp only [matrixProductAdj_apply_eq_card_filter, relabel_adj, Equiv.refl_symm,
    Equiv.coe_refl, id_eq] at hsymm hzo ⊢
  let t : Fin 5 := σ.symm 0
  set b : Fin 5 := σ.symm 1 - t
  set c : Fin 5 := σ.symm 2 - t
  set d : Fin 5 := σ.symm 3 - t
  set e : Fin 5 := σ.symm 4 - t
  have hshift : ∀ x y : Fin 5,
      (cycleGraph 5).Adj x y ↔ (cycleGraph 5).Adj (x - t) (y - t) :=
    fun x y ↦ by simp only [cycleGraph_adj, sub_sub_sub_cancel_right]
  have hfn : ∀ x : Fin 5, σ.symm x - t = ![0, b, c, d, e] x := fun x ↦ by
    match x with
    | 0 => exact sub_self t
    | 1 | 2 | 3 | 4 => rfl
  have hrel : ∀ x y : Fin 5,
      (cycleGraph 5).Adj (σ.symm x) (σ.symm y) ↔
        (cycleGraph 5).Adj (![0, b, c, d, e] x) (![0, b, c, d, e] y) :=
    fun x y ↦ (hshift (σ.symm x) (σ.symm y)).trans (by rw [hfn x, hfn y])
  have hinj : ∀ x y : Fin 5, x ≠ y → ![0, b, c, d, e] x ≠ ![0, b, c, d, e] y :=
    fun x y hxy heq ↦
      hxy (σ.symm.injective (sub_left_inj.mp ((hfn x).trans (heq.trans (hfn y).symm))))
  simp_rw [hrel] at hsymm hzo ⊢
  clear_value b c d e
  clear hrel hfn hshift σ t
  revert b c d e hinj hsymm hzo
  decide

/-- Counterexample to the literal quantifier scope of Proposition 3.13: for *every*
graphical pair `((cycleGraph 5, g), (cycleGraph 5, h))` on `Fin 5`, the product is loopless and has
no isolated vertices. -/
theorem isLoopless_and_not_isIsolated_of_isGraphicalPair_cycleGraph_five
    (g h : Fin 5 ≃ Fin 5) (hpair : IsGraphicalPair (cycleGraph 5) g (cycleGraph 5) h) :
    (graphicalProductDigraph (cycleGraph 5) g (cycleGraph 5) h).IsLoopless ∧
      ∀ i : Fin 5, ¬ (graphicalMatrixProduct (cycleGraph 5) g (cycleGraph 5) h).IsIsolated i := by
  let σ : Equiv.Perm (Fin 5) := h.trans g.symm
  have hg_refl : g.trans g.symm = Equiv.refl (Fin 5) := by ext x; simp
  have hpair_σ : IsGraphicalPair (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ := by
    rw [← hg_refl]
    exact (isGraphicalPair_relabel_trans (cycleGraph 5) g (cycleGraph 5) h g.symm).mpr hpair
  have hloop_σ := isLoopless_cycleGraph_five_refl_of_isGraphicalPair σ hpair_σ
  have hdiag_σ : ∀ j : Fin 5,
      matrixProductAdj (cycleGraph 5) (Equiv.refl (Fin 5)) (cycleGraph 5) σ j j = 0 :=
    (hpair_σ.graphicalProductDigraph_isLoopless_iff_diag_eq_zero).mp hloop_σ
  have hloop : (graphicalProductDigraph (cycleGraph 5) g (cycleGraph 5) h).IsLoopless := by
    rw [hpair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero]
    intro i
    have htr := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℕ ↦ M (g.symm i) (g.symm i))
      (matrixProductAdj_relabel_trans (cycleGraph 5) g (cycleGraph 5) h g.symm)
    rw [hg_refl] at htr
    simpa [σ] using (htr.symm.trans (hdiag_σ (g.symm i)))
  have hreg2 : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le
  have hreg4 : (graphicalMatrixProduct (cycleGraph 5) g (cycleGraph 5) h).IsRegularOfDegree
      (2 * 2) :=
    hpair.isRegularOfDegree_graphicalMatrixProduct hloop hreg2 hreg2
  refine ⟨hloop, fun i ↦ ?_⟩
  rw [← degree_pos]
  have hdeg : (graphicalMatrixProduct (cycleGraph 5) g (cycleGraph 5) h).degree i = 2 * 2 :=
    hreg4 i
  omega

/-- Combined non-vacuous counterexample on `Fin 5` to the literal graphical-pair statement of
Proposition 3.13, using connected simple graphs `G = H = cycleGraph 5`. -/
theorem exists_connected_graphicalPair_always_loopless_no_isolated :
    ∃ G H : SimpleGraph (Fin 5),
      G.Connected ∧ H.Connected ∧
      (∃ g h : Fin 5 ≃ Fin 5, IsGraphicalPair G g H h) ∧
      ∀ g h : Fin 5 ≃ Fin 5, IsGraphicalPair G g H h →
        (graphicalProductDigraph G g H h).IsLoopless ∧
        ∀ i : Fin 5, ¬ (graphicalMatrixProduct G g H h).IsIsolated i :=
  ⟨cycleGraph 5, cycleGraph 5, connected_cycleGraph_add_one, connected_cycleGraph_add_one,
    exists_isGraphicalPair_cycleGraph_five,
    isLoopless_and_not_isIsolated_of_isGraphicalPair_cycleGraph_five⟩

end LabelingsLoopsAndIsolatedVertices

/-! ### 6. Singly-Even Degree Obstruction on Odd-Order Graphs and $K_{4n+3}$ -/

section SinglyEvenDegreeObstruction

/-- **Singly-even degree obstruction on odd-order graphs** (Lemma 3.14, lines 574–582): if
`Fintype.card V` is odd and every vertex `v : V` has degree `2 * (2 * k + 1)` for some `k : ℕ`, then
`X` is not MPF. -/
theorem not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] (hodd : Odd (Fintype.card V))
    (hdeg : ∀ v : V, ∃ k : ℕ, X.degree v = 2 * (2 * k + 1)) :
    ¬ IsMPF X := by
  classical
  intro hX
  obtain ⟨G, H, hpair, hloop, hprod, _⟩ := hX.exists_refl_graphicalPair
  have hiff : ∀ v : V, ¬ Odd (G.degree v) ↔ Odd (H.degree v) := fun v ↦ by
    obtain ⟨k, hk⟩ := hdeg v
    have hmul : G.degree v * H.degree v = 2 * (2 * k + 1) :=
      (degree_eq_mul_of_refl_graphicalPair hpair hloop hprod v).symm.trans hk
    constructor
    · intro hGnot
      rw [Nat.not_odd_iff_even] at hGnot
      by_contra hHnot
      rw [Nat.not_odd_iff_even] at hHnot
      obtain ⟨a, ha⟩ := hGnot
      obtain ⟨b, hb⟩ := hHnot
      rw [ha, hb] at hmul
      have : (a + a) * (b + b) = 4 * (a * b) := by ring
      omega
    · intro hHodd hGodd
      obtain ⟨m, hm⟩ := hGodd.mul hHodd
      rw [hmul] at hm
      omega
  have hfilt_eq : (Finset.univ.filter fun v : V ↦ ¬ Odd (G.degree v)) =
      (Finset.univ.filter fun v : V ↦ Odd (H.degree v)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff v
  have hpart := Finset.univ.card_filter_add_card_filter_not (fun v : V ↦ Odd (G.degree v))
  rw [Finset.card_univ, hfilt_eq] at hpart
  have hevenG : Even (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).card :=
    G.even_card_odd_degree_vertices
  have hevenH : Even (Finset.univ.filter fun v : V ↦ Odd (H.degree v)).card :=
    H.even_card_odd_degree_vertices
  exact (Nat.not_even_iff_odd.mpr hodd) (hpart ▸ hevenG.add hevenH)

/-- Congruence-modulo-`4` formulation of
`not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two`. -/
theorem not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two' {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] (hodd : Odd (Fintype.card V))
    (hdeg : ∀ v : V, X.degree v % 4 = 2) :
    ¬ IsMPF X :=
  not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two hodd fun v ↦
    ⟨X.degree v / 4, by have := hdeg v; omega⟩

/-- Complete graphs $K_{4n+3}$ (`⊤ : SimpleGraph (Fin (4 * n + 3))`) are not MPF for every `n : ℕ`
(Corollary 3.15). -/
theorem not_isMPF_completeGraph_four_mul_add_three (n : ℕ) :
    ¬ IsMPF (⊤ : SimpleGraph (Fin (4 * n + 3))) := by
  refine not_isMPF_of_odd_card_of_forall_degree_mod_four_eq_two ?_ fun v ↦ ⟨n, ?_⟩
  · rw [Fintype.card_fin]
    exact ⟨2 * n + 1, by omega⟩
  · rw [degree_top_eq_card_sub_one, Fintype.card_fin]
    omega

end SinglyEvenDegreeObstruction

end Papers.arxiv_2312_08615
