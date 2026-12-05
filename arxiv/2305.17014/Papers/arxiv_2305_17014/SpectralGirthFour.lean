module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Papers.arxiv_2305_17014.Defs

import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacency Spectral Properties, Girth-Four Order Lower Bounds, and Extremal Four-Eigenvalue Spectra

This module formalizes the spectral graph theory foundations and the girth-$4$ order lower bounds
and equality-case spectrum for edge-girth-regular graphs ($\mathrm{egr}(n, k, 4, \lambda)$) and
bipartite edge-girth-regular graphs in Lean under standard Lean axioms.

## Main declarations

- **Extreme eigenvalues and closed-walk spectral moments**:
  `Papers.arxiv_2305_17014.largestAdjEigenvalue`,
  `Papers.arxiv_2305_17014.smallestAdjEigenvalue`,
  `Papers.arxiv_2305_17014.sum_adjEigenvalues_zero`,
  `Papers.arxiv_2305_17014.sum_adjEigenvalues_sq`,
  `Papers.arxiv_2305_17014.sum_adjEigenvalues_pow_eq_closedWalkCount`.
- **Spectral bounds and characterizations of bipartiteness**:
  `Papers.arxiv_2305_17014.abs_smallestAdjEigenvalue_le_largestAdjEigenvalue`,
  `Papers.arxiv_2305_17014.isBipartite_of_connected_of_neg_smallest_eq_largest`,
  `Papers.arxiv_2305_17014.isBipartite_iff_spectrum_symm`,
  `Papers.arxiv_2305_17014.isBipartite_iff_spectrumMultiset_neg`.
- **Spectra and component eigenspaces of $k$-regular graphs**:
  `Papers.arxiv_2305_17014.largestAdjEigenvalue_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2305_17014.smallestAdjEigenvalue_eq_neg_of_isRegularOfDegree_of_isBipartite`,
  `Papers.arxiv_2305_17014.eigenspace_regular_const_on_component`,
  `Papers.arxiv_2305_17014.eigenspaceRegularEquiv`,
  `Papers.arxiv_2305_17014.eigenvalueMultiplicity_regular_eq_card_components`,
  `Papers.arxiv_2305_17014.eigenvalueMultiplicity_regular_eq_one_of_connected`.
- **Reusable Cauchy–Schwarz and spectral-moment helpers for even-girth bounds**:
  `Papers.arxiv_2305_17014.sq_sum_le_card_mul_sum_sq`,
  `Papers.arxiv_2305_17014.sq_sum_eq_card_mul_sum_sq_iff`,
  `Papers.arxiv_2305_17014.IsEGR.sq_sum_adjEigenvalues_pow_sub_le`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.sq_sum_adjEigenvalues_pow_sub_le`.
- **Girth-$4$ fourth moment and spectral order lower bounds**:
  `Papers.arxiv_2305_17014.sum_adjEigenvalues_pow_four_of_isEGR_four`,
  `Papers.arxiv_2305_17014.IsEGR.order_ge_spectral_four`,
  `Papers.arxiv_2305_17014.IsExtremalEGR.extremalOrder_ge_spectral_four`,
  `Papers.arxiv_2305_17014.extremalOrder_ge_spectral_four`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.order_ge_bipartite_spectral_four`,
  `Papers.arxiv_2305_17014.IsExtremalBipartiteEGR.extremalBipartiteOrder_ge_spectral_four`,
  `Papers.arxiv_2305_17014.extremalBipartiteOrder_ge_spectral_four`,
  `Papers.arxiv_2305_17014.IsEGR.order_gt_spectral_four`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.isExtremalBipartiteEGR_of_order_eq`.
- **Extremality of $K_{k, k}$ and exact four-eigenvalue spectrum at equality**:
  `Papers.arxiv_2305_17014.isBipartiteEGR_completeBipartiteGraph`,
  `Papers.arxiv_2305_17014.isExtremalBipartiteEGR_completeBipartiteGraph`,
  `Papers.arxiv_2305_17014.extremalBipartiteOrder_completeBipartiteGraph`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.adjEigenvalues_sq_eq_of_order_eq`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.spectrumMultiset_of_order_eq`,
  `Papers.arxiv_2305_17014.spectrumMultiset_completeBipartiteGraph`.

## Source correspondence

Corresponds to `main.tex` (`\label{four}`, lines 155–232):
- Definition 3.1 (lines 157–164): `SimpleGraph.adjMatrix` (`Mathlib`), together with extreme
  eigenvalue accessors `largestAdjEigenvalue` ($\lambda_1$) and `smallestAdjEigenvalue`
  ($\lambda_n$).
- Proposition 3.2 (lines 165–167): `sum_adjEigenvalues_zero`, `sum_adjEigenvalues_sq`,
  `sum_adjEigenvalues_pow_eq_closedWalkCount`.
- Theorem 3.3 `(a)`, `(b)`, `(c)` (lines 169–173):
  `abs_smallestAdjEigenvalue_le_largestAdjEigenvalue`,
  `isBipartite_of_connected_of_neg_smallest_eq_largest`,
  `isBipartite_iff_spectrum_symm`, `isBipartite_iff_spectrumMultiset_neg`.
- Theorem 3.4 (`\label{regular}`, lines 174–177):
  `largestAdjEigenvalue_eq_of_isRegularOfDegree`,
  `smallestAdjEigenvalue_eq_neg_of_isRegularOfDegree_of_isBipartite`,
  `eigenspace_regular_const_on_component`, `eigenspaceRegularEquiv`,
  `eigenvalueMultiplicity_regular_eq_card_components`,
  `eigenvalueMultiplicity_regular_eq_one_of_connected`.
- Theorem 3.5 (`\label{egr4}`, lines 179–205):
  `sum_adjEigenvalues_pow_four_of_isEGR_four`, `IsEGR.order_ge_spectral_four`,
  `IsExtremalEGR.extremalOrder_ge_spectral_four`, `extremalOrder_ge_spectral_four`,
  `IsBipartiteEGR.order_ge_bipartite_spectral_four`,
  `IsExtremalBipartiteEGR.extremalBipartiteOrder_ge_spectral_four`,
  `extremalBipartiteOrder_ge_spectral_four`.
- Corollary 3.6 (lines 206–212): `isBipartiteEGR_completeBipartiteGraph`,
  `isExtremalBipartiteEGR_completeBipartiteGraph`,
  `extremalBipartiteOrder_completeBipartiteGraph`.
- Theorem 3.8 (lines 220–232): `IsBipartiteEGR.adjEigenvalues_sq_eq_of_order_eq`,
  `IsBipartiteEGR.spectrumMultiset_of_order_eq`, `spectrumMultiset_completeBipartiteGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Extreme Adjacency Eigenvalues and Closed-Walk Power Sums -/

section SpectralMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The largest real adjacency eigenvalue $\lambda_1(G)$ of a nonempty finite simple graph $G$,
defined as index $0$ of the nonincreasing eigenvalue tuple `G.adjEigenvalues`. -/
noncomputable def largestAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] : ℝ :=
  G.adjEigenvalues ⟨0, Fintype.card_pos⟩

/-- Definitional unfolding of `largestAdjEigenvalue`. -/
lemma largestAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    largestAdjEigenvalue G = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
  rfl

/-- The smallest real adjacency eigenvalue $\lambda_n(G)$ of a nonempty finite simple graph $G$,
defined as the last index `Fintype.card V - 1` of `G.adjEigenvalues`. -/
noncomputable def smallestAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] : ℝ :=
  G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `smallestAdjEigenvalue`. -/
lemma smallestAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    smallestAdjEigenvalue G =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  rfl

/-- `smallestAdjEigenvalue G` coincides with `G.adjEigenvalues (Fin.rev ⟨0, Fintype.card_pos⟩)`. -/
lemma smallestAdjEigenvalue_eq_rev_zero (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    smallestAdjEigenvalue G = G.adjEigenvalues (Fin.rev ⟨0, Fintype.card_pos⟩) :=
  rfl

/-- `largestAdjEigenvalue G` equals the adjacency spectral radius `G.adjSpectralRadius`. -/
lemma largestAdjEigenvalue_eq_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] :
    largestAdjEigenvalue G = G.adjSpectralRadius :=
  (G.adjSpectralRadius_eq_adjEigenvalues_zero).symm

/-- Every real adjacency eigenvalue of a nonempty finite simple graph is at most
`largestAdjEigenvalue G`. -/
lemma adjEigenvalues_le_largestAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ largestAdjEigenvalue G :=
  G.adjEigenvalues_antitone (Nat.zero_le i.val)

/-- `smallestAdjEigenvalue G` is at most every real adjacency eigenvalue of $G$. -/
lemma smallestAdjEigenvalue_le_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (i : Fin (Fintype.card V)) :
    smallestAdjEigenvalue G ≤ G.adjEigenvalues i :=
  G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)

/-- The sum of the real adjacency eigenvalues of any finite simple graph is zero:
$\sum_i \lambda_i = 0$. -/
theorem sum_adjEigenvalues_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 :=
  G.sum_adjEigenvalues_eq_zero

/-- The sum of squares of the real adjacency eigenvalues of any finite simple graph equals twice
its edge count: $\sum_i \lambda_i^2 = 2 |E(G)|$. -/
theorem sum_adjEigenvalues_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = 2 * (G.edgeFinset.card : ℝ) :=
  G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset

/-- For every $\ell \in \mathbb{N}$, the $\ell$-th power sum of the real adjacency eigenvalues
counts all closed walks of length $\ell$ in $G$:
$\sum_i \lambda_i^\ell = \sum_{v \in V} |\{w : \mathrm{Walk}(v, v) \mid |w| = \ell\}|$. -/
theorem sum_adjEigenvalues_pow_eq_closedWalkCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ =
      ((∑ v : V, Fintype.card {w : G.Walk v v // w.length = ℓ} : ℕ) : ℝ) :=
  (G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow ℓ).symm.trans
    (G.trace_adjMatrix_pow_eq_card_closedWalks ℓ)

end SpectralMoments

/-! ### 2. Spectral Bounds and Characterizations of Bipartiteness -/

section SpectralBipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On any nonempty finite simple graph $G$, $|\lambda_n(G)| \le \lambda_1(G)$. -/
theorem abs_smallestAdjEigenvalue_le_largestAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] :
    |smallestAdjEigenvalue G| ≤ largestAdjEigenvalue G := by
  rw [smallestAdjEigenvalue_def, largestAdjEigenvalue_eq_adjSpectralRadius]
  exact G.abs_adjEigenvalues_le_adjSpectralRadius _

/-- If $G$ is a connected finite simple graph satisfying $-\lambda_n(G) = \lambda_1(G)$, then $G$
is bipartite. -/
theorem isBipartite_of_connected_of_neg_smallest_eq_largest {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hconn : G.Connected)
    (heq : -smallestAdjEigenvalue G = largestAdjEigenvalue G) :
    G.IsBipartite := by
  have hlast :
      G.adjEigenvalues
          ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hconn.nonempty) Nat.one_pos⟩ =
        -G.adjSpectralRadius := by
    rw [← smallestAdjEigenvalue_def, ← largestAdjEigenvalue_eq_adjSpectralRadius]
    linarith
  exact (Connected.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite hconn).mp hlast

private lemma isBipartite_of_forall_odd_sum_pow_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hodd_zero : ∀ ℓ : ℕ, Odd ℓ → ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ = 0) :
    G.IsBipartite := by
  rw [isBipartite_iff_forall_walk_even]
  intro u w
  by_contra hnot_even
  have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot_even
  have hpos_u : 0 < Fintype.card {p : G.Walk u u // p.length = w.length} :=
    Fintype.card_pos_iff.mpr ⟨⟨w, rfl⟩⟩
  have hpos_sum : 0 < ∑ v : V, Fintype.card {p : G.Walk v v // p.length = w.length} :=
    lt_of_lt_of_le hpos_u
      (Finset.single_le_sum (f := fun v ↦ Fintype.card {p : G.Walk v v // p.length = w.length})
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
  have hmoment := sum_adjEigenvalues_pow_eq_closedWalkCount G w.length
  rw [hodd_zero w.length hodd] at hmoment
  exact hpos_sum.ne' (Nat.cast_eq_zero.mp hmoment.symm)

/-- A finite simple graph $G$ (connected or disconnected) is bipartite if and only if its ordered
adjacency spectrum is symmetric about $0$, i.e., $\lambda_{n - 1 - i} = -\lambda_i$ for all $i$. -/
theorem isBipartite_iff_spectrum_symm (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i := by
  refine ⟨fun hG ↦ hG.adjEigenvalues_rev, fun hsymm ↦ ?_⟩
  refine isBipartite_of_forall_odd_sum_pow_eq_zero fun ℓ hℓ ↦ ?_
  have hrev :
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ =
        -∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ := by
    calc ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ
        = ∑ i : Fin (Fintype.card V), G.adjEigenvalues (Fin.rev i) ^ ℓ :=
            (Equiv.sum_comp Fin.revPerm (fun j ↦ G.adjEigenvalues j ^ ℓ)).symm
      _ = ∑ i : Fin (Fintype.card V), (-G.adjEigenvalues i) ^ ℓ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hsymm i]
      _ = ∑ i : Fin (Fintype.card V), -(G.adjEigenvalues i ^ ℓ) :=
            Finset.sum_congr rfl fun i _ ↦ hℓ.neg_pow (G.adjEigenvalues i)
      _ = -∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ := by rw [Finset.sum_neg_distrib]
  linarith

/-- Multiset formulation of bipartite spectral symmetry: a finite simple graph $G$ is bipartite if
and only if its real adjacency spectrum multiset is invariant under negation. -/
theorem isBipartite_iff_spectrumMultiset_neg (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔ G.spectrumMultiset.map Neg.neg = G.spectrumMultiset := by
  refine ⟨fun hG ↦ hG.spectrumMultiset_map_neg, fun hneg ↦ ?_⟩
  refine isBipartite_of_forall_odd_sum_pow_eq_zero fun ℓ hℓ ↦ ?_
  have hsum_eq :
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ =
        (G.spectrumMultiset.map (fun x : ℝ ↦ x ^ ℓ)).sum := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map]
    rfl
  have hneg_sum :
      (G.spectrumMultiset.map (fun x : ℝ ↦ x ^ ℓ)).sum =
        -(G.spectrumMultiset.map (fun x : ℝ ↦ x ^ ℓ)).sum := by
    calc (G.spectrumMultiset.map (fun x : ℝ ↦ x ^ ℓ)).sum
        = ((G.spectrumMultiset.map Neg.neg).map (fun x : ℝ ↦ x ^ ℓ)).sum := by rw [hneg]
      _ = (G.spectrumMultiset.map (fun x : ℝ ↦ (-x) ^ ℓ)).sum := by rw [Multiset.map_map]; rfl
      _ = (G.spectrumMultiset.map (fun x : ℝ ↦ -(x ^ ℓ))).sum := by
            congr 2
            ext x
            exact hℓ.neg_pow x
      _ = -(G.spectrumMultiset.map (fun x : ℝ ↦ x ^ ℓ)).sum := by
            have hcomp :
                G.spectrumMultiset.map (fun x : ℝ ↦ -(x ^ ℓ)) =
                  (G.spectrumMultiset.map (fun x : ℝ ↦ x ^ ℓ)).map Neg.neg := by
              rw [Multiset.map_map]
              rfl
            rw [hcomp, Multiset.sum_map_neg]
            simp
  linarith

end SpectralBipartite

/-! ### 3. Largest Eigenvalue and Component Eigenspace of $k$-Regular Graphs -/

section RegularSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- For a $k$-regular finite simple graph $G$ on a nonempty vertex set, $\lambda_1(G) = k$. -/
theorem largestAdjEigenvalue_eq_of_isRegularOfDegree [Nonempty V] (hreg : G.IsRegularOfDegree k) :
    largestAdjEigenvalue G = (k : ℝ) := by
  rw [largestAdjEigenvalue_eq_adjSpectralRadius, hreg.adjSpectralRadius_eq]

/-- For a $k$-regular bipartite finite simple graph $G$ on a nonempty vertex set,
$\lambda_n(G) = -k$. -/
theorem smallestAdjEigenvalue_eq_neg_of_isRegularOfDegree_of_isBipartite [Nonempty V]
    (hreg : G.IsRegularOfDegree k) (hbip : G.IsBipartite) :
    smallestAdjEigenvalue G = -(k : ℝ) := by
  rw [smallestAdjEigenvalue_eq_rev_zero, hbip.adjEigenvalues_rev ⟨0, Fintype.card_pos⟩,
    ← largestAdjEigenvalue_def, largestAdjEigenvalue_eq_of_isRegularOfDegree hreg]

omit [DecidableEq V] in
private lemma sum_neighborFinset_sq_right (hreg : G.IsRegularOfDegree k) (x : V → ℝ) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, x v ^ 2 = ∑ u : V, (k : ℝ) * x u ^ 2 := by
  classical
  have h1 :
      ∑ u : V, ∑ v ∈ G.neighborFinset u, x v ^ 2 =
        ∑ u : V, ∑ v : V, if G.Adj u v then x v ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp [mem_neighborFinset]
  have h2 :
      ∑ v : V, ∑ u : V, (if G.Adj u v then x v ^ 2 else 0) =
        ∑ v : V, (k : ℝ) * x v ^ 2 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfilt :
        ∑ u : V, (if G.Adj u v then x v ^ 2 else 0) =
          ∑ _u ∈ G.neighborFinset v, x v ^ 2 := by
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp [mem_neighborFinset, adj_comm]
    rw [hfilt, Finset.sum_const, card_neighborFinset_eq_degree, hreg v, nsmul_eq_mul]
  rw [h1, Finset.sum_comm, h2]

/-- In a $k$-regular finite simple graph $G$, a vector $x : V \to \mathbb{R}$ belongs to the
eigenspace of $k$ if and only if $x$ is constant on each connected component of $G$. -/
theorem eigenspace_regular_const_on_component (hreg : G.IsRegularOfDegree k) (x : V → ℝ) :
    x ∈ G.eigenspace (k : ℝ) ↔ ∀ u v : V, G.Reachable u v → x u = x v := by
  rw [G.mem_eigenspace_iff_sum_neighborFinset]
  refine ⟨fun heig u v hr ↦ ?_, fun hconst u ↦ ?_⟩
  · have hdirichlet : ∑ a : V, ∑ b ∈ G.neighborFinset a, (x a - x b) ^ 2 = 0 := by
      have hexp :
          ∑ a : V, ∑ b ∈ G.neighborFinset a, (x a - x b) ^ 2 =
            (∑ a : V, ∑ b ∈ G.neighborFinset a, x a ^ 2) -
              2 * (∑ a : V, x a * ∑ b ∈ G.neighborFinset a, x b) +
              ∑ a : V, ∑ b ∈ G.neighborFinset a, x b ^ 2 := by
        have hinner : ∀ a : V,
            ∑ b ∈ G.neighborFinset a, (x a - x b) ^ 2 =
              (∑ b ∈ G.neighborFinset a, x a ^ 2) -
                2 * (x a * ∑ b ∈ G.neighborFinset a, x b) +
                ∑ b ∈ G.neighborFinset a, x b ^ 2 := fun a ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hleft :
          ∑ a : V, ∑ b ∈ G.neighborFinset a, x a ^ 2 = ∑ a : V, (k : ℝ) * x a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_const, card_neighborFinset_eq_degree, hreg a, nsmul_eq_mul]
      have hmid :
          ∑ a : V, x a * ∑ b ∈ G.neighborFinset a, x b = ∑ a : V, (k : ℝ) * x a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [heig a]
        ring
      rw [hexp, hleft, hmid, sum_neighborFinset_sq_right hreg x]
      ring
    have hadj_eq : ∀ {a b : V}, G.Adj a b → x a = x b := by
      intro a b hab
      have ha0 : ∑ c ∈ G.neighborFinset a, (x a - x c) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hdirichlet a (Finset.mem_univ a)
      have hb0 : (x a - x b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha0 b
          ((G.mem_neighborFinset a b).mpr hab)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb0)
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  · have hcongr : ∑ b ∈ G.neighborFinset u, x b = ∑ _b ∈ G.neighborFinset u, x u :=
      Finset.sum_congr rfl fun b hb ↦ hconst b u ((G.mem_neighborFinset u b).mp hb).symm.reachable
    rw [hcongr, Finset.sum_const, card_neighborFinset_eq_degree, hreg u, nsmul_eq_mul]

/-- Linear equivalence `(G.ConnectedComponent → ℝ) ≃ₗ[ℝ] G.eigenspace (k : ℝ)` identifying real
functions on the connected components of a $k$-regular graph $G$ with eigenvectors of $k$. -/
noncomputable def eigenspaceRegularEquiv (hreg : G.IsRegularOfDegree k) :
    (G.ConnectedComponent → ℝ) ≃ₗ[ℝ] G.eigenspace (k : ℝ) where
  toFun f :=
    ⟨fun v ↦ f (G.connectedComponentMk v),
      (eigenspace_regular_const_on_component hreg _).mpr fun _ _ hr ↦
        congrArg f (ConnectedComponent.sound hr)⟩
  invFun x := fun c ↦
    c.lift x.1 fun u v p _ ↦
      (eigenspace_regular_const_on_component hreg x.1).mp x.2 u v p.reachable
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  left_inv _ := funext fun c ↦ c.ind fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

@[simp, grind =]
lemma eigenspaceRegularEquiv_apply (hreg : G.IsRegularOfDegree k)
    (f : G.ConnectedComponent → ℝ) (v : V) :
    (eigenspaceRegularEquiv hreg f : V → ℝ) v = f (G.connectedComponentMk v) :=
  rfl

@[simp, grind =]
lemma eigenspaceRegularEquiv_symm_apply_mk (hreg : G.IsRegularOfDegree k)
    (x : G.eigenspace (k : ℝ)) (v : V) :
    (eigenspaceRegularEquiv hreg).symm x (G.connectedComponentMk v) = x.1 v :=
  rfl

/-- For any $k$-regular finite simple graph $G$, the algebraic multiplicity of the eigenvalue $k$
equals the number of connected components of $G$. -/
theorem eigenvalueMultiplicity_regular_eq_card_components (hreg : G.IsRegularOfDegree k) :
    G.eigenvalueMultiplicity (k : ℝ) = Fintype.card G.ConnectedComponent := by
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity (k : ℝ),
    ← (eigenspaceRegularEquiv hreg).finrank_eq, Module.finrank_pi]

/-- For a connected $k$-regular finite simple graph $G$, the eigenvalue $k$ has multiplicity $1$. -/
theorem eigenvalueMultiplicity_regular_eq_one_of_connected (hreg : G.IsRegularOfDegree k)
    (hconn : G.Connected) :
    G.eigenvalueMultiplicity (k : ℝ) = 1 := by
  rw [eigenvalueMultiplicity_regular_eq_card_components hreg, ← Nat.card_eq_fintype_card]
  exact G.card_connectedComponent_eq_one_iff.mpr hconn

end RegularSpectrum

/-! ### 4. Reusable Cauchy–Schwarz and Spectral-Moment Helpers for `IsEGR` -/

section SpectralMomentHelpers

private lemma card_mul_sum_sq_sub_sq_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2 =
      (s.card : ℝ) * ∑ i ∈ s, (f i - (∑ j ∈ s, f j) / (s.card : ℝ)) ^ 2 := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hne : (s.card : ℝ) ≠ 0 := hpos.ne'
  set μ : ℝ := (∑ j ∈ s, f j) / (s.card : ℝ)
  have hsum_eq : ∑ i ∈ s, f i = (s.card : ℝ) * μ := by
    dsimp [μ]
    field_simp
  have hexp :
      ∑ i ∈ s, (f i - μ) ^ 2 =
        (∑ i ∈ s, f i ^ 2) - 2 * μ * (∑ i ∈ s, f i) + (s.card : ℝ) * μ ^ 2 := by
    have hterm : ∀ i ∈ s, (f i - μ) ^ 2 = f i ^ 2 - 2 * μ * f i + μ ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hsum_eq]
  ring

/-- Finite Cauchy–Schwarz (quadratic–arithmetic mean) inequality on any `Finset`:
$(\sum_{i \in s} f(i))^2 \le |s| \sum_{i \in s} f(i)^2$. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hid := card_mul_sum_sq_sub_sq_sum hs f
    have hnn : 0 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i - (∑ j ∈ s, f j) / (s.card : ℝ)) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- Equality holds in `sq_sum_le_card_mul_sum_sq` on a nonempty `Finset` $s$ if and only if $f$ is
constant on $s$ and equal to its arithmetic mean $(\sum_{j \in s} f(j)) / |s|$. -/
theorem sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 ↔
      ∀ i ∈ s, f i = (∑ j ∈ s, f j) / (s.card : ℝ) := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hid := card_mul_sum_sq_sub_sq_sum hs f
  refine ⟨fun heq i hi ↦ ?_, fun hconst ↦ ?_⟩
  · have hprod0 : (s.card : ℝ) * ∑ a ∈ s, (f a - (∑ j ∈ s, f j) / (s.card : ℝ)) ^ 2 = 0 := by
      linarith
    have hsum0 : ∑ a ∈ s, (f a - (∑ j ∈ s, f j) / (s.card : ℝ)) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left hpos.ne'
    have hi0 : (f i - (∑ j ∈ s, f j) / (s.card : ℝ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  · have hsum0 : ∑ a ∈ s, (f a - (∑ j ∈ s, f j) / (s.card : ℝ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [hconst a ha, sub_self, sq, mul_zero]
    rw [hsum0, mul_zero] at hid
    linarith

/-- In any $\mathrm{egr}(n, k, g, \lambda)$ graph $G$, the leading adjacency eigenvalue
`G.adjEigenvalues ⟨0, ...⟩` equals $k$. -/
theorem IsEGR.adjEigenvalues_zero_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) :
    G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr h.nonempty_vertex⟩ = (k : ℝ) := by
  have := h.nonempty_vertex
  exact largestAdjEigenvalue_eq_of_isRegularOfDegree h.2.1

/-- In any bipartite $\mathrm{egr}(n, k, g, \lambda)$ graph $G$, the last adjacency eigenvalue
`G.adjEigenvalues ⟨Fintype.card V - 1, ...⟩` equals $-k$. -/
theorem IsBipartiteEGR.adjEigenvalues_last_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsBipartiteEGR G n k g lam) :
    G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr h.2.nonempty_vertex)
          Nat.one_pos⟩ = -(k : ℝ) := by
  have := h.2.nonempty_vertex
  exact smallestAdjEigenvalue_eq_neg_of_isRegularOfDegree_of_isBipartite h.2.2.1 h.1

/-- Second spectral moment of an $\mathrm{egr}(n, k, g, \lambda)$ graph:
$\sum_i \lambda_i^2 = n k$. -/
theorem IsEGR.sum_adjEigenvalues_sq_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = (n : ℝ) * k := by
  rw [sum_adjEigenvalues_sq]
  exact_mod_cast h.two_mul_card_edgeFinset

/-- Power sum over all non-leading indices $i \ne 0$ for an $\mathrm{egr}(n, k, g, \lambda)$
graph: $\sum_{i \ge 2} \lambda_i^\ell = (\sum_i \lambda_i^\ell) - k^\ell$. -/
theorem IsEGR.sum_erase_zero_adjEigenvalues_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (ℓ : ℕ) :
    ∑ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos_iff.mpr h.nonempty_vertex⟩ :
        Fin (Fintype.card V)), G.adjEigenvalues i ^ ℓ =
      (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ) - (k : ℝ) ^ ℓ := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.nonempty_vertex⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ G.adjEigenvalues i ^ ℓ)
    (Finset.mem_univ i₀)
  rw [h.adjEigenvalues_zero_eq] at hsplit
  linarith

/-- Power sum over all middle indices $1 \le i \le n - 2$ for a bipartite
$\mathrm{egr}(n, k, g, \lambda)$ graph:
$\sum_{i = 2}^{n - 1} \lambda_i^\ell = (\sum_i \lambda_i^\ell) - k^\ell - (-k)^\ell$. -/
theorem IsBipartiteEGR.sum_erase_zero_last_adjEigenvalues_pow {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}
    (h : IsBipartiteEGR G n k g lam) (ℓ : ℕ) :
    ∑ i ∈ (Finset.univ.erase (⟨0, Fintype.card_pos_iff.mpr h.2.nonempty_vertex⟩ :
          Fin (Fintype.card V))).erase
        ⟨Fintype.card V - 1,
          Nat.sub_lt (Fintype.card_pos_iff.mpr h.2.nonempty_vertex) Nat.one_pos⟩,
        G.adjEigenvalues i ^ ℓ =
      (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ ℓ) - (k : ℝ) ^ ℓ - (-(k : ℝ)) ^ ℓ := by
  have hg3 := h.2.three_le_girth
  have hgn := h.2.girth_le_order
  have hcard := h.2.1
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.2.nonempty_vertex⟩
  let iₙ : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr h.2.nonempty_vertex) Nat.one_pos⟩
  have hne : iₙ ≠ i₀ := fun heq ↦ by have hv : Fintype.card V - 1 = 0 := congrArg Fin.val heq; omega
  have hmem : iₙ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ iₙ⟩
  have hsplit := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ G.adjEigenvalues i ^ ℓ) hmem
  rw [h.adjEigenvalues_last_eq, h.2.sum_erase_zero_adjEigenvalues_pow ℓ] at hsplit; linarith

/-- Cauchy–Schwarz moment bound on the $n - 1$ non-leading eigenvalues $\{\lambda_2^s, \dots,
\lambda_n^s\}$ of an $\mathrm{egr}(n, k, g, \lambda)$ graph for any $s \in \mathbb{N}$. -/
theorem IsEGR.sq_sum_adjEigenvalues_pow_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (s : ℕ) :
    ((∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ s) - (k : ℝ) ^ s) ^ 2 ≤
      ((n : ℝ) - 1) *
        ((∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ (2 * s)) - (k : ℝ) ^ (2 * s)) := by
  have hg3 := h.three_le_girth; have hgn := h.girth_le_order; have hcard := h.1
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.nonempty_vertex⟩
  let S₁ : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
  have hS₁_card : (S₁.card : ℝ) = (n : ℝ) - 1 := by
    have hc : S₁.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, hcard]
    rw [hc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcs := sq_sum_le_card_mul_sum_sq S₁ (fun i ↦ G.adjEigenvalues i ^ s)
  have hpow : ∑ i ∈ S₁, (G.adjEigenvalues i ^ s) ^ 2 = ∑ i ∈ S₁, G.adjEigenvalues i ^ (2 * s) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
  rwa [hS₁_card, hpow, h.sum_erase_zero_adjEigenvalues_pow s,
    h.sum_erase_zero_adjEigenvalues_pow (2 * s)] at hcs

/-- Cauchy–Schwarz moment bound on the $n - 2$ middle eigenvalues $\{\lambda_2^s, \dots,
\lambda_{n - 1}^s\}$ of a bipartite $\mathrm{egr}(n, k, g, \lambda)$ graph for any
$s \in \mathbb{N}$. -/
theorem IsBipartiteEGR.sq_sum_adjEigenvalues_pow_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsBipartiteEGR G n k g lam)
    (s : ℕ) :
    ((∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ s) - (k : ℝ) ^ s - (-(k : ℝ)) ^ s) ^ 2 ≤
      ((n : ℝ) - 2) *
        ((∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ (2 * s)) - 2 * (k : ℝ) ^ (2 * s)) := by
  have hg3 := h.2.three_le_girth; have hgn := h.2.girth_le_order; have hcard := h.2.1
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.2.nonempty_vertex⟩
  let iₙ : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr h.2.nonempty_vertex) Nat.one_pos⟩
  let S₂ : Finset (Fin (Fintype.card V)) := (Finset.univ.erase i₀).erase iₙ
  have hne : iₙ ≠ i₀ := fun heq ↦ by have hv : Fintype.card V - 1 = 0 := congrArg Fin.val heq; omega
  have hS₂_card : (S₂.card : ℝ) = (n : ℝ) - 2 := by
    have hc : S₂.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ iₙ⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, hcard]
      omega
    rw [hc, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hcs := sq_sum_le_card_mul_sum_sq S₂ (fun i ↦ G.adjEigenvalues i ^ s)
  have hpow : ∑ i ∈ S₂, (G.adjEigenvalues i ^ s) ^ 2 = ∑ i ∈ S₂, G.adjEigenvalues i ^ (2 * s) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
  have hneg_even : (-(k : ℝ)) ^ (2 * s) = (k : ℝ) ^ (2 * s) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [hS₂_card, hpow, h.sum_erase_zero_last_adjEigenvalues_pow s,
    h.sum_erase_zero_last_adjEigenvalues_pow (2 * s), hneg_even] at hcs
  linarith

end SpectralMomentHelpers

/-! ### 5. Spectral Order Lower Bounds for Girth Four -/

section GirthFourSpectralBounds

/-- Fourth spectral moment (number of closed walks of length $4$) of an
$\mathrm{egr}(n, k, 4, \lambda)$ graph: $\sum_i \lambda_i^4 = n k (\lambda + 2 k - 1)$. -/
theorem sum_adjEigenvalues_pow_four_of_isEGR_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ} (h : IsEGR G n k 4 lam) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 4 =
      (n : ℝ) * k * (lam + 2 * k - 1) := by
  have hc4 : 8 * (G.cycleCount 4 : ℝ) = (n : ℝ) * k * lam := by
    have hnat := h.two_mul_girth_mul_cycleCount_girth
    change 8 * G.cycleCount 4 = n * k * lam at hnat; exact_mod_cast hnat
  have hdeg : ∑ v : V, (G.degree v : ℝ) ^ 2 = (n : ℝ) * (k : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [h.2.1 v], Finset.sum_const, Finset.card_univ,
      h.1, nsmul_eq_mul]
  have hed : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * k := by exact_mod_cast h.two_mul_card_edgeFinset
  rw [G.sum_adjEigenvalues_pow_four_eq, hc4, hdeg, hed]; ring

/-- **Girth-$4$ spectral order lower bound**: for any $\mathrm{egr}(n, k, 4, \lambda)$ graph $G$,
$\frac{k^3 - 2 k^2 + 2 k - 1 + \lambda}{\lambda + k - 1} \le n$. -/
theorem IsEGR.order_ge_spectral_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k lam : ℕ} (h : IsEGR G n k 4 lam) :
    ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) ≤ (n : ℝ) := by
  classical
  have hn4 : 4 ≤ n := h.girth_le_order
  have hk2 : 2 ≤ k := h.two_le_degree
  have hlam1 : 1 ≤ lam := h.one_le_lam
  have hcs := h.sq_sum_adjEigenvalues_pow_sub_le 2
  rw [show 2 * 2 = 4 from rfl, h.sum_adjEigenvalues_sq_eq,
    sum_adjEigenvalues_pow_four_of_isEGR_four h] at hcs
  have hid :
      ((n : ℝ) - 1) * ((n : ℝ) * k * (lam + 2 * k - 1) - (k : ℝ) ^ 4) -
          ((n : ℝ) * k - (k : ℝ) ^ 2) ^ 2 =
        (n : ℝ) * k *
          ((n : ℝ) * (lam + k - 1) - ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam)) := by ring
  have hprod_nonneg :
      0 ≤ (n : ℝ) * k *
        ((n : ℝ) * (lam + k - 1) - ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam)) := by linarith
  have hnk_pos : 0 < (n : ℝ) * k := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hdiff_nonneg := nonneg_of_mul_nonneg_right hprod_nonneg hnk_pos
  have hden_pos : (0 : ℝ) < lam + k - 1 := by
    have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  rw [div_le_iff₀ hden_pos]; linarith

/-- Extremal-order form of the girth-$4$ spectral lower bound for an extremal
$\mathrm{egr}(n, k, 4, \lambda)$ graph. -/
theorem IsExtremalEGR.extremalOrder_ge_spectral_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k lam : ℕ} (h : IsExtremalEGR G n k 4 lam) :
    ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) ≤
      (extremalOrder k 4 lam : ℝ) := by
  rw [h.extremalOrder_eq]; exact h.1.order_ge_spectral_four

/-- Extremal-order form of the girth-$4$ spectral lower bound on $n(k, 4, \lambda)$ whenever an
$\mathrm{egr}(n, k, 4, \lambda)$ graph exists. -/
theorem extremalOrder_ge_spectral_four {k lam : ℕ} (h : ∃ n, ExistsEGR n k 4 lam) :
    ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) ≤
      (extremalOrder k 4 lam : ℝ) := by
  obtain ⟨G, _, hG⟩ := existsEGR_extremalOrder h; exact hG.order_ge_spectral_four

/-- **Bipartite girth-$4$ spectral order lower bound**: for any bipartite
$\mathrm{egr}(n, k, 4, \lambda)$ graph $G$,
$\frac{2 (k^3 - 2 k^2 + 2 k - 1 + \lambda)}{\lambda + k - 1} \le n$. -/
theorem IsBipartiteEGR.order_ge_bipartite_spectral_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ} (h : IsBipartiteEGR G n k 4 lam) :
    2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) ≤ (n : ℝ) := by
  classical
  have hn4 : 4 ≤ n := h.2.girth_le_order
  have hk2 : 2 ≤ k := h.2.two_le_degree
  have hlam1 : 1 ≤ lam := h.2.one_le_lam
  have hcs := h.sq_sum_adjEigenvalues_pow_sub_le 2
  rw [show 2 * 2 = 4 from rfl, neg_sq, h.2.sum_adjEigenvalues_sq_eq,
    sum_adjEigenvalues_pow_four_of_isEGR_four h.2] at hcs
  have hid :
      ((n : ℝ) - 2) * ((n : ℝ) * k * (lam + 2 * k - 1) - 2 * (k : ℝ) ^ 4) -
          ((n : ℝ) * k - (k : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 =
        (n : ℝ) * k *
          ((n : ℝ) * (lam + k - 1) - 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam)) := by ring
  have hprod_nonneg :
      0 ≤ (n : ℝ) * k *
        ((n : ℝ) * (lam + k - 1) - 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam)) := by linarith
  have hnk_pos : 0 < (n : ℝ) * k := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hdiff_nonneg := nonneg_of_mul_nonneg_right hprod_nonneg hnk_pos
  have hden_pos : (0 : ℝ) < lam + k - 1 := by
    have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  rw [div_le_iff₀ hden_pos]; linarith

/-- Extremal-order form of the bipartite girth-$4$ spectral lower bound for an extremal bipartite
$\mathrm{egr}(n, k, 4, \lambda)$ graph. -/
theorem IsExtremalBipartiteEGR.extremalBipartiteOrder_ge_spectral_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ}
    (h : IsExtremalBipartiteEGR G n k 4 lam) :
    2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) ≤
      (extremalBipartiteOrder k 4 lam : ℝ) := by
  rw [h.extremalBipartiteOrder_eq]; exact h.1.order_ge_bipartite_spectral_four

/-- Extremal-order form of the bipartite girth-$4$ spectral lower bound on $n_2(k, 4, \lambda)$
whenever a bipartite $\mathrm{egr}(n, k, 4, \lambda)$ graph exists. -/
theorem extremalBipartiteOrder_ge_spectral_four {k lam : ℕ}
    (h : ∃ n, ExistsBipartiteEGR n k 4 lam) :
    2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) ≤
      (extremalBipartiteOrder k 4 lam : ℝ) := by
  obtain ⟨G, _, hG⟩ := existsBipartiteEGR_extremalBipartiteOrder h
  exact hG.order_ge_bipartite_spectral_four

/-- The girth-$4$ non-bipartite spectral lower bound is always strict: for any
$\mathrm{egr}(n, k, 4, \lambda)$ graph $G$,
$\frac{k^3 - 2 k^2 + 2 k - 1 + \lambda}{\lambda + k - 1} < n$.
Equality would force $\lambda_2^2 = \dots = \lambda_n^2 = c$ by Cauchy–Schwarz, whence
$-k^3 = \sum_{i \ge 2} \lambda_i^3 = c \sum_{i \ge 2} \lambda_i = -c k$ (since $g = 4$ precludes
closed walks of length $3$) and $c = k^2$, contradicting $k \ge 2$. -/
theorem IsEGR.order_gt_spectral_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k lam : ℕ} (h : IsEGR G n k 4 lam) :
    ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1) < (n : ℝ) := by
  classical
  refine lt_of_le_of_ne h.order_ge_spectral_four fun heq ↦ ?_
  have hn4 : 4 ≤ n := h.girth_le_order
  have hk2 : 2 ≤ k := h.two_le_degree
  have hlam1 : 1 ≤ lam := h.one_le_lam
  have hcard : Fintype.card V = n := h.1
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.nonempty_vertex⟩
  let S₁ : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
  have hS₁_card_nat : S₁.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, hcard]
  have hS₁_nonempty : S₁.Nonempty := Finset.card_pos.mp (by omega)
  have hS₁_card : (S₁.card : ℝ) = (n : ℝ) - 1 := by
    rw [hS₁_card_nat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hden_pos : (0 : ℝ) < lam + k - 1 := by
    have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hlin_zero :
      (n : ℝ) * (lam + k - 1) - ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) = 0 := by
    have hmul := (eq_div_iff hden_pos.ne').mp heq.symm
    linarith
  have hsum_sq : ∑ j ∈ S₁, G.adjEigenvalues j ^ 2 = (n : ℝ) * k - (k : ℝ) ^ 2 := by
    have hs := h.sum_erase_zero_adjEigenvalues_pow 2
    rw [h.sum_adjEigenvalues_sq_eq] at hs
    exact hs
  have hsum_pow4 :
      ∑ j ∈ S₁, (G.adjEigenvalues j ^ 2) ^ 2 =
        (n : ℝ) * k * (lam + 2 * k - 1) - (k : ℝ) ^ 4 := by
    have hpow : ∑ j ∈ S₁, (G.adjEigenvalues j ^ 2) ^ 2 = ∑ j ∈ S₁, G.adjEigenvalues j ^ 4 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hs := h.sum_erase_zero_adjEigenvalues_pow 4
    rw [sum_adjEigenvalues_pow_four_of_isEGR_four h] at hs
    exact hpow.trans hs
  have hcs_eq :
      (∑ j ∈ S₁, G.adjEigenvalues j ^ 2) ^ 2 =
        (S₁.card : ℝ) * ∑ j ∈ S₁, (G.adjEigenvalues j ^ 2) ^ 2 := by
    rw [hS₁_card, hsum_sq, hsum_pow4]
    have hid :
        ((n : ℝ) - 1) * ((n : ℝ) * k * (lam + 2 * k - 1) - (k : ℝ) ^ 4) -
            ((n : ℝ) * k - (k : ℝ) ^ 2) ^ 2 =
          (n : ℝ) * k *
            ((n : ℝ) * (lam + k - 1) - ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam)) := by
      ring
    rw [hlin_zero, mul_zero] at hid
    linarith
  have hconst_sq : ∀ j ∈ S₁,
      G.adjEigenvalues j ^ 2 = ((n : ℝ) * k - (k : ℝ) ^ 2) / ((n : ℝ) - 1) := by
    intro j hj
    have hval := (sq_sum_eq_card_mul_sum_sq_iff hS₁_nonempty
      (fun m ↦ G.adjEigenvalues m ^ 2)).mp hcs_eq j hj
    rwa [hsum_sq, hS₁_card] at hval
  have hsum_one : ∑ j ∈ S₁, G.adjEigenvalues j = -(k : ℝ) := by
    have hs := h.sum_erase_zero_adjEigenvalues_pow 1
    simp only [pow_one, sum_adjEigenvalues_zero, zero_sub] at hs
    exact hs
  have hsum_three_all : ∑ j : Fin (Fintype.card V), G.adjEigenvalues j ^ 3 = 0 := by
    rw [sum_adjEigenvalues_pow_eq_closedWalkCount G 3]
    have hcard0 : ∀ v : V, Fintype.card {w : G.Walk v v // w.length = 3} = 0 := fun v ↦ by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨w, hlen⟩ ↦ ?_⟩
      have hc : w.IsCycle := Walk.isCycle_of_length_eq_three hlen
      have hle := hc.egirth_le_length
      rw [h.egirth_eq, hlen] at hle
      have : 4 ≤ 3 := Nat.cast_le.mp hle
      omega
    simp [hcard0]
  have hsum_three : ∑ j ∈ S₁, G.adjEigenvalues j ^ 3 = -(k : ℝ) ^ 3 := by
    have hs := h.sum_erase_zero_adjEigenvalues_pow 3
    rw [hsum_three_all, zero_sub] at hs
    exact hs
  have hcube_rel :
      -(k : ℝ) ^ 3 = (((n : ℝ) * k - (k : ℝ) ^ 2) / ((n : ℝ) - 1)) * -(k : ℝ) := by
    calc -(k : ℝ) ^ 3 = ∑ j ∈ S₁, G.adjEigenvalues j ^ 3 := hsum_three.symm
      _ = ∑ j ∈ S₁, (((n : ℝ) * k - (k : ℝ) ^ 2) / ((n : ℝ) - 1)) * G.adjEigenvalues j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← hconst_sq j hj]
          ring
      _ = (((n : ℝ) * k - (k : ℝ) ^ 2) / ((n : ℝ) - 1)) * ∑ j ∈ S₁, G.adjEigenvalues j := by
          rw [← Finset.mul_sum]
      _ = (((n : ℝ) * k - (k : ℝ) ^ 2) / ((n : ℝ) - 1)) * -(k : ℝ) := by rw [hsum_one]
  have hn_real : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hn_sub_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcleared : -(k : ℝ) ^ 3 * ((n : ℝ) - 1) = ((n : ℝ) * k - (k : ℝ) ^ 2) * -(k : ℝ) := by
    calc -(k : ℝ) ^ 3 * ((n : ℝ) - 1)
        = ((((n : ℝ) * k - (k : ℝ) ^ 2) / ((n : ℝ) - 1)) * -(k : ℝ)) * ((n : ℝ) - 1) := by
            rw [← hcube_rel]
      _ = ((n : ℝ) * k - (k : ℝ) ^ 2) * -(k : ℝ) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hn_sub_ne]
  have hfac : (n : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) - 1) = 0 := by
    calc (n : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) - 1)
        = ((n : ℝ) * k - (k : ℝ) ^ 2) * -(k : ℝ) - -(k : ℝ) ^ 3 * ((n : ℝ) - 1) := by ring
      _ = 0 := sub_eq_zero.mpr hcleared.symm
  have hn_pos : (0 : ℝ) < n := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < (n : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) - 1) := by positivity
  linarith

/-- Any bipartite $\mathrm{egr}(n, k, 4, \lambda)$ graph attaining the bipartite girth-$4$
spectral order lower bound with equality is extremal bipartite. -/
theorem IsBipartiteEGR.isExtremalBipartiteEGR_of_order_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ} (h : IsBipartiteEGR G n k 4 lam)
    (heq : (n : ℝ) = 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1)) :
    IsExtremalBipartiteEGR G n k 4 lam :=
  IsExtremalBipartiteEGR.of_le_of_isBipartiteEGR h fun _ ⟨_, _, hH⟩ ↦
    Nat.cast_le.mp (heq ▸ hH.order_ge_bipartite_spectral_four)

end GirthFourSpectralBounds

/-! ### 6. Extremality of the Complete Bipartite Graph $K_{k, k}$ -/

section CompleteBipartiteExtremal

/-- Scoped decidability of adjacency on `completeBipartiteGraph α β`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun x y ↦ decidable_of_iff ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft))
    (by simp [completeBipartiteGraph_adj])

private lemma sum_edgeCycleCount_eq_mul_cycleCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : ℕ) :
    ∑ e ∈ G.edgeFinset, edgeCycleCount G g e = g * G.cycleCount g := by
  classical
  have hleft :
      ∑ γ ∈ G.cyclesOfLength g, (G.edgeFinset.filter fun e ↦ e ∈ γ.edges).card =
        g * G.cycleCount g := by
    have hfib : ∀ γ ∈ G.cyclesOfLength g,
        (G.edgeFinset.filter fun e ↦ e ∈ γ.edges).card = g := by
      intro γ hγ
      have heq_set : (G.edgeFinset.filter fun e ↦ e ∈ γ.edges) = γ.edges := by
        ext e
        simp only [Finset.mem_filter, mem_edgeFinset]
        exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨γ.edges_subset_edgeSet h1, h1⟩⟩
      rw [heq_set, ← SimpleCycle.length_def, (mem_cyclesOfLength G g γ).mp hγ]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, ← cycleCount_def, smul_eq_mul, mul_comm]
  have hswap :
      ∑ e ∈ G.edgeFinset, edgeCycleCount G g e =
        ∑ γ ∈ G.cyclesOfLength g, (G.edgeFinset.filter fun e ↦ e ∈ γ.edges).card := by
    simp_rw [edgeCycleCount_eq_card_filter, Finset.card_filter]
    exact Finset.sum_comm
  exact hswap.trans hleft

private def completeBipartiteSwapIso {k : ℕ} (a a' b b' : Fin k) :
    completeBipartiteGraph (Fin k) (Fin k) ≃g completeBipartiteGraph (Fin k) (Fin k) where
  toEquiv := Equiv.sumCongr (Equiv.swap a a') (Equiv.swap b b')
  map_rel_iff' := by
    rintro (x | x) (y | y) <;> simp

private lemma isRegularOfDegree_completeBipartiteGraph (k : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    (completeBipartiteGraph (Fin k) (Fin k)).IsRegularOfDegree k := by
  rintro (a | b)
  · rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (.inl a) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; rcases x with c | d <;> simp
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (.inr b) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; rcases x with c | d <;> simp
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_edgeFinset_completeBipartiteGraph (k : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    (completeBipartiteGraph (Fin k) (Fin k)).edgeFinset.card = k * k := by
  have htwice := (completeBipartiteGraph (Fin k) (Fin k)).sum_degrees_eq_twice_card_edges
  have hsum :
      ∑ v : Fin k ⊕ Fin k, (completeBipartiteGraph (Fin k) (Fin k)).degree v = 2 * (k * k) := by
    rw [Finset.sum_congr rfl fun v _ ↦ isRegularOfDegree_completeBipartiteGraph k v,
      Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]
    ring
  omega

private lemma exists_four_cycle_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k) :
    ∃ (u : Fin k ⊕ Fin k) (c : (completeBipartiteGraph (Fin k) (Fin k)).Walk u u),
      c.IsCycle ∧ c.length = 4 := by
  let a₀ : Fin k := ⟨0, by omega⟩
  let a₁ : Fin k := ⟨1, by omega⟩
  have hne : a₀ ≠ a₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [a₀, a₁] at hv
  have h₁ : (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inl a₀) (.inr a₀) := by simp
  have h₂ : (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inr a₀) (.inl a₁) := by simp
  have h₃ : (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inl a₁) (.inr a₁) := by simp
  have h₄ : (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inr a₁) (.inl a₀) := by simp
  let c : (completeBipartiteGraph (Fin k) (Fin k)).Walk (.inl a₀) (.inl a₀) :=
    .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))
  refine ⟨.inl a₀, c, ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp [hne, hne.symm]
  · simp [Walk.edges_cons, hne]

/-- For $k \ge 2$, the complete bipartite graph $K_{k, k}$ is a bipartite
$\mathrm{egr}(2 k, k, 4, (k - 1)^2)$ graph. -/
theorem isBipartiteEGR_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    IsBipartiteEGR (completeBipartiteGraph (Fin k) (Fin k)) (2 * k) k 4 ((k - 1) ^ 2) := by
  let K := completeBipartiteGraph (Fin k) (Fin k)
  have hbip : K.IsBipartite := IsBipartite.completeBipartiteGraph (Fin k) (Fin k)
  obtain ⟨u₀, c₀, hc₀, hlen₀⟩ := exists_four_cycle_completeBipartiteGraph hk
  have hnot_acyc : ¬ K.IsAcyclic := fun hacyc ↦ hacyc c₀ hc₀
  have heg4 : K.egirth = 4 := by
    refine le_antisymm (hc₀.egirth_le_length.trans (by simp [hlen₀]))
      (le_egirth.mpr fun a w hw ↦ ?_)
    have h3 : 3 ≤ w.length := hw.three_le_length
    obtain ⟨r, hr⟩ := isBipartite_iff_forall_walk_even.mp hbip a w
    exact_mod_cast (by omega : 4 ≤ w.length)
  have hgirth : K.girth = 4 := by rw [girth, heg4]; rfl
  refine ⟨hbip, ?_, isRegularOfDegree_completeBipartiteGraph k, hnot_acyc, hgirth, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin]; omega
  · intro e he
    have hex_edge : ∀ e' ∈ K.edgeSet, ∃ a b : Fin k, e' = s(.inl a, .inr b) := by
      intro e' he'
      induction e' using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he'
      rcases x with a | b <;> rcases y with a' | b'
      · simp [K] at he'
      · exact ⟨a, b', rfl⟩
      · exact ⟨a', b, Sym2.eq_swap⟩
      · simp [K] at he'
    let z₀ : Fin k := ⟨0, by omega⟩
    let e₀ : Sym2 (Fin k ⊕ Fin k) := s(.inl z₀, .inr z₀)
    have hconst : ∀ e' ∈ K.edgeSet, edgeCycleCount K 4 e' = edgeCycleCount K 4 e₀ := by
      intro e' he'
      obtain ⟨a, b, rfl⟩ := hex_edge e' he'
      let φ := completeBipartiteSwapIso z₀ a z₀ b
      have hmap : e₀.map φ = s(.inl a, .inr b) := by simp [e₀, φ, completeBipartiteSwapIso]
      rw [← hmap]; exact Iso.edgeCycleCount_map φ 4 e₀
    have hsum_eq :
        ∑ e' ∈ K.edgeFinset, edgeCycleCount K 4 e' = (k * k) * edgeCycleCount K 4 e₀ := by
      rw [Finset.sum_congr rfl fun e' he' ↦ hconst e' (mem_edgeFinset.mp he'),
        Finset.sum_const, card_edgeFinset_completeBipartiteGraph k, smul_eq_mul]
    have htot := sum_edgeCycleCount_eq_mul_cycleCount K 4
    rw [hsum_eq, cycleCount_four_completeBipartiteGraph, Fintype.card_fin] at htot
    have hchoose : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have h4c : 4 * (k.choose 2 * k.choose 2) = (k * k) * (k - 1) ^ 2 := by
      calc 4 * (k.choose 2 * k.choose 2) = (2 * k.choose 2) * (2 * k.choose 2) := by ring
        _ = (k * (k - 1)) * (k * (k - 1)) := by rw [hchoose]
        _ = (k * k) * (k - 1) ^ 2 := by ring
    rw [h4c] at htot
    exact (hconst e he).trans (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < k * k) htot)

private lemma order_eq_spectral_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k : ℕ) : ℝ) =
      2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + (((k - 1) ^ 2 : ℕ) : ℝ)) /
        ((((k - 1) ^ 2 : ℕ) : ℝ) + k - 1) := by
  have hk1 : (((k - 1) ^ 2 : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hk1, Nat.cast_mul, Nat.cast_ofNat]
  have hden_ne : ((k : ℝ) - 1) ^ 2 + k - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  rw [eq_div_iff hden_ne]; ring

/-- **Extremality of $K_{k, k}$**: for $k \ge 2$, the complete bipartite graph $K_{k, k}$ is an
extremal bipartite $\mathrm{egr}(2 k, k, 4, (k - 1)^2)$ graph. -/
theorem isExtremalBipartiteEGR_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    IsExtremalBipartiteEGR (completeBipartiteGraph (Fin k) (Fin k)) (2 * k) k 4 ((k - 1) ^ 2) :=
  (isBipartiteEGR_completeBipartiteGraph hk).isExtremalBipartiteEGR_of_order_eq
    (order_eq_spectral_completeBipartiteGraph hk)

/-- Exact extremal bipartite order $n_2(k, 4, (k - 1)^2) = 2 k$ for $k \ge 2$. -/
theorem extremalBipartiteOrder_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k) :
    extremalBipartiteOrder k 4 ((k - 1) ^ 2) = 2 * k :=
  (isExtremalBipartiteEGR_completeBipartiteGraph hk).extremalBipartiteOrder_eq

end CompleteBipartiteExtremal

/-! ### 7. Exact Four-Eigenvalue Spectrum in the Equality Case -/

section EqualitySpectrum

/-- When a bipartite $\mathrm{egr}(n, k, 4, \lambda)$ graph attains equality in the girth-$4$
spectral order bound, every middle eigenvalue $\lambda_i$ ($0 < i < n - 1$) satisfies
$\lambda_i^2 = \frac{n k - 2 k^2}{n - 2}$. -/
theorem IsBipartiteEGR.adjEigenvalues_sq_eq_of_order_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ} (h : IsBipartiteEGR G n k 4 lam)
    (heq : (n : ℝ) = 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1))
    {i : Fin (Fintype.card V)} (hi_pos : 0 < i.val) (hi_lt : i.val < Fintype.card V - 1) :
    G.adjEigenvalues i ^ 2 = ((n : ℝ) * k - 2 * k ^ 2) / (n - 2) := by
  have hn4 : 4 ≤ n := h.2.girth_le_order
  have hk2 : 2 ≤ k := h.2.two_le_degree
  have hlam1 : 1 ≤ lam := h.2.one_le_lam
  have hcard : Fintype.card V = n := h.2.1
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr h.2.nonempty_vertex⟩
  let iₙ : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr h.2.nonempty_vertex) Nat.one_pos⟩
  let S₂ : Finset (Fin (Fintype.card V)) := (Finset.univ.erase i₀).erase iₙ
  have hne : iₙ ≠ i₀ := fun h0 ↦ by have hv : Fintype.card V - 1 = 0 := congrArg Fin.val h0; omega
  have hS₂_card_nat : S₂.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ iₙ⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, hcard]
    omega
  have hS₂_nonempty : S₂.Nonempty := Finset.card_pos.mp (by omega)
  have hS₂_card : (S₂.card : ℝ) = (n : ℝ) - 2 := by
    rw [hS₂_card_nat, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hsum_sq : ∑ j ∈ S₂, G.adjEigenvalues j ^ 2 = (n : ℝ) * k - 2 * k ^ 2 := by
    have hs := h.sum_erase_zero_last_adjEigenvalues_pow 2
    rw [neg_sq, h.2.sum_adjEigenvalues_sq_eq] at hs
    change ∑ j ∈ S₂, G.adjEigenvalues j ^ 2 = _ at hs; linarith
  have hsum_pow4 :
      ∑ j ∈ S₂, (G.adjEigenvalues j ^ 2) ^ 2 =
        (n : ℝ) * k * (lam + 2 * k - 1) - 2 * (k : ℝ) ^ 4 := by
    have hpow : ∑ j ∈ S₂, (G.adjEigenvalues j ^ 2) ^ 2 = ∑ j ∈ S₂, G.adjEigenvalues j ^ 4 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hs := h.sum_erase_zero_last_adjEigenvalues_pow 4
    rw [show (-(k : ℝ)) ^ 4 = (k : ℝ) ^ 4 by ring, sum_adjEigenvalues_pow_four_of_isEGR_four h.2]
      at hs
    change ∑ j ∈ S₂, G.adjEigenvalues j ^ 4 = _ at hs
    rw [hpow]; linarith
  have hden_pos : (0 : ℝ) < lam + k - 1 := by
    have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hlin_zero :
      (n : ℝ) * (lam + k - 1) - 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) = 0 := by
    have hmul := (eq_div_iff hden_pos.ne').mp heq; linarith
  have hcs_eq :
      (∑ j ∈ S₂, G.adjEigenvalues j ^ 2) ^ 2 =
        (S₂.card : ℝ) * ∑ j ∈ S₂, (G.adjEigenvalues j ^ 2) ^ 2 := by
    rw [hS₂_card, hsum_sq, hsum_pow4]
    have hid :
        ((n : ℝ) - 2) * ((n : ℝ) * k * (lam + 2 * k - 1) - 2 * (k : ℝ) ^ 4) -
            ((n : ℝ) * k - 2 * k ^ 2) ^ 2 =
          (n : ℝ) * k *
            ((n : ℝ) * (lam + k - 1) - 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam)) := by
      ring
    rw [hlin_zero, mul_zero] at hid; linarith
  have hi_mem : i ∈ S₂ := Finset.mem_erase.mpr
    ⟨fun hi_eq ↦ hi_lt.ne (congrArg Fin.val hi_eq),
      Finset.mem_erase.mpr ⟨fun hi_eq ↦ hi_pos.ne' (congrArg Fin.val hi_eq), Finset.mem_univ i⟩⟩
  have hval := (sq_sum_eq_card_mul_sum_sq_iff hS₂_nonempty
    (fun j ↦ G.adjEigenvalues j ^ 2)).mp hcs_eq i hi_mem
  rwa [hsum_sq, hS₂_card] at hval

/-- **Exact four-eigenvalue spectrum at equality**: if a bipartite $\mathrm{egr}(n, k, 4, \lambda)$
graph satisfies $n = \frac{2 (k^3 - 2 k^2 + 2 k - 1 + \lambda)}{\lambda + k - 1}$, then its real
adjacency spectrum multiset is
$\{-k^{(1)},\; -\mu^{((n - 2)/2)},\; \mu^{((n - 2)/2)},\; k^{(1)}\}$ where
$\mu = \sqrt{\frac{n k - 2 k^2}{n - 2}}$. -/
theorem IsBipartiteEGR.spectrumMultiset_of_order_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam : ℕ} (h : IsBipartiteEGR G n k 4 lam)
    (heq : (n : ℝ) = 2 * ((k : ℝ) ^ 3 - 2 * k ^ 2 + 2 * k - 1 + lam) / (lam + k - 1)) :
    let μ := Real.sqrt (((n : ℝ) * k - 2 * k ^ 2) / (n - 2))
    G.spectrumMultiset =
      ({-(k : ℝ)} : Multiset ℝ) +
        Multiset.replicate ((n - 2) / 2) (-μ) +
        Multiset.replicate ((n - 2) / 2) μ +
        ({(k : ℝ)} : Multiset ℝ) := by
  intro μ
  have hn4 : 4 ≤ n := h.2.girth_le_order
  have hcard : Fintype.card V = n := h.2.1
  obtain ⟨r_even, hr_even⟩ := h.even_order
  let m : ℕ := (n - 2) / 2
  have hn_eq : n = 2 * m + 2 := by dsimp [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hi₁_lt : 1 < Fintype.card V := by omega
  have hμ_sq_nonneg : 0 ≤ ((n : ℝ) * k - 2 * k ^ 2) / (n - 2) := by
    have hsq1 := h.adjEigenvalues_sq_eq_of_order_eq heq (i := ⟨1, hi₁_lt⟩) (by simp)
      (by simp; omega)
    rw [← hsq1]; exact sq_nonneg _
  have hμ_nonneg : 0 ≤ μ := Real.sqrt_nonneg _
  have hμ_sq : μ ^ 2 = ((n : ℝ) * k - 2 * k ^ 2) / (n - 2) := Real.sq_sqrt hμ_sq_nonneg
  have habs_mid : ∀ (i : Fin (Fintype.card V)), 0 < i.val → i.val < Fintype.card V - 1 →
      |G.adjEigenvalues i| = μ := fun i hi_pos hi_lt ↦ by
    have hsq := (h.adjEigenvalues_sq_eq_of_order_eq heq hi_pos hi_lt).trans hμ_sq.symm
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hμ_nonneg]
  let g : ℕ → ℝ := fun r ↦ if hr : r < Fintype.card V then G.adjEigenvalues ⟨r, hr⟩ else 0
  have hg_zero : g 0 = (k : ℝ) := by
    have h0 : 0 < Fintype.card V := by omega
    simp only [g, h0, ↓reduceDIte]; exact h.2.adjEigenvalues_zero_eq
  have hg_last : g (2 * m + 1) = -(k : ℝ) := by
    have hlast_lt : 2 * m + 1 < Fintype.card V := by omega
    simp only [g, hlast_lt, ↓reduceDIte]
    have hidx : (⟨2 * m + 1, hlast_lt⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by ext; simp; omega
    rw [hidx]; exact h.adjEigenvalues_last_eq
  have hg_pos_mid : ∀ r ∈ Finset.Ico 1 (m + 1), g r = μ := by
    intro r hr; rw [Finset.mem_Ico] at hr
    have hr_lt : r < Fintype.card V := by omega
    simp only [g, hr_lt, ↓reduceDIte]
    let i : Fin (Fintype.card V) := ⟨r, hr_lt⟩
    have hi_le_rev : i ≤ Fin.rev i := by rw [Fin.le_def, Fin.val_rev]; dsimp [i]; omega
    have hanti := G.adjEigenvalues_antitone hi_le_rev
    rw [h.1.adjEigenvalues_rev i] at hanti
    have habs := habs_mid i (by dsimp [i]; omega) (by dsimp [i]; omega)
    rwa [abs_of_nonneg (by linarith : 0 ≤ G.adjEigenvalues i)] at habs
  have hg_neg_mid : ∀ r ∈ Finset.Ico (m + 1) (2 * m + 1), g r = -μ := by
    intro r hr; rw [Finset.mem_Ico] at hr
    have hr_lt : r < Fintype.card V := by omega
    simp only [g, hr_lt, ↓reduceDIte]
    let i : Fin (Fintype.card V) := ⟨r, hr_lt⟩
    have hrev_le : Fin.rev i ≤ i := by rw [Fin.le_def, Fin.val_rev]; dsimp [i]; omega
    have hanti := G.adjEigenvalues_antitone hrev_le
    rw [h.1.adjEigenvalues_rev i] at hanti
    have habs := habs_mid i (by dsimp [i]; omega) (by dsimp [i]; omega)
    rw [abs_of_nonpos (by linarith : G.adjEigenvalues i ≤ 0)] at habs; linarith
  have hspec_range :
      G.spectrumMultiset = Multiset.map g (Finset.range (2 * m + 2)).val := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues]
    have hbij :
        (Finset.univ : Finset (Fin (Fintype.card V))).map ⟨Fin.val, Fin.val_injective⟩ =
          Finset.range (2 * m + 2) := by
      ext r
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        Finset.mem_range]
      refine ⟨fun ⟨i, hi⟩ ↦ by omega, fun hr ↦ ⟨⟨r, by omega⟩, rfl⟩⟩
    rw [← hbij, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp [g, i.isLt]
  have hpart1 : (Finset.Ico 0 1).val + (Finset.Ico 1 (m + 1)).val = (Finset.Ico 0 (m + 1)).val := by
    have hd := Finset.Ico_disjoint_Ico_consecutive 0 1 (m + 1)
    rw [← Finset.disjUnion_val _ _ hd, Finset.disjUnion_eq_union,
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hpart2 :
      (Finset.Ico 0 (m + 1)).val + (Finset.Ico (m + 1) (2 * m + 1)).val =
        (Finset.Ico 0 (2 * m + 1)).val := by
    have hd := Finset.Ico_disjoint_Ico_consecutive 0 (m + 1) (2 * m + 1)
    rw [← Finset.disjUnion_val _ _ hd, Finset.disjUnion_eq_union,
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hpart3 :
      (Finset.Ico 0 (2 * m + 1)).val + (Finset.Ico (2 * m + 1) (2 * m + 2)).val =
        (Finset.range (2 * m + 2)).val := by
    have hd := Finset.Ico_disjoint_Ico_consecutive 0 (2 * m + 1) (2 * m + 2)
    rw [← Finset.disjUnion_val _ _ hd, Finset.disjUnion_eq_union,
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), Finset.range_eq_Ico]
  have hval_split :
      (Finset.range (2 * m + 2)).val =
        (Finset.Ico 0 1).val + (Finset.Ico 1 (m + 1)).val +
          (Finset.Ico (m + 1) (2 * m + 1)).val + (Finset.Ico (2 * m + 1) (2 * m + 2)).val := by
    rw [hpart1, hpart2, hpart3]
  have hmap_const : ∀ (a b : ℕ) (c : ℝ), (∀ r ∈ Finset.Ico a b, g r = c) →
      Multiset.map g (Finset.Ico a b).val = Multiset.replicate (b - a) c := by
    intro a b c hc
    have hcongr : Multiset.map g (Finset.Ico a b).val =
        Multiset.map (Function.const ℕ c) (Finset.Ico a b).val :=
      Multiset.map_congr rfl fun r hr ↦ hc r hr
    rw [hcongr, Multiset.map_const, ← Finset.card_def, Nat.card_Ico]
  have hIco0 : Multiset.map g (Finset.Ico 0 1).val = {(k : ℝ)} := by
    rw [Nat.Ico_succ_singleton, Finset.singleton_val, Multiset.map_singleton, hg_zero]
  have hIco_last : Multiset.map g (Finset.Ico (2 * m + 1) (2 * m + 2)).val = {-(k : ℝ)} := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.Ico_succ_singleton,
      Finset.singleton_val, Multiset.map_singleton, hg_last]
  have hIco_pos : Multiset.map g (Finset.Ico 1 (m + 1)).val = Multiset.replicate m μ := by
    simpa using hmap_const 1 (m + 1) μ hg_pos_mid
  have hIco_neg :
      Multiset.map g (Finset.Ico (m + 1) (2 * m + 1)).val = Multiset.replicate m (-μ) := by
    rw [hmap_const (m + 1) (2 * m + 1) (-μ) hg_neg_mid, show 2 * m + 1 - (m + 1) = m by omega]
  rw [hspec_range, hval_split, Multiset.map_add, Multiset.map_add, Multiset.map_add,
    hIco0, hIco_pos, hIco_neg, hIco_last]
  change ({(k : ℝ)} : Multiset ℝ) + Multiset.replicate m μ + Multiset.replicate m (-μ) +
      {-(k : ℝ)} =
    {-(k : ℝ)} + Multiset.replicate m (-μ) + Multiset.replicate m μ + {(k : ℝ)}
  ac_rfl

/-- Concrete instantiation of the equality-case spectrum on $K_{k, k}$ ($k \ge 2$): its real
adjacency spectrum multiset consists of $-k$ (multiplicity $1$), $0$ (multiplicity $2 k - 2$), and
$k$ (multiplicity $1$). -/
theorem spectrumMultiset_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    (completeBipartiteGraph (Fin k) (Fin k)).spectrumMultiset =
      ({-(k : ℝ)} : Multiset ℝ) + Multiset.replicate (2 * k - 2) 0 + ({(k : ℝ)} : Multiset ℝ) := by
  have hspec := (isBipartiteEGR_completeBipartiteGraph hk).spectrumMultiset_of_order_eq
    (order_eq_spectral_completeBipartiteGraph hk)
  have hμ0 :
      Real.sqrt ((((2 * k : ℕ) : ℝ) * k - 2 * (k : ℝ) ^ 2) / ((2 * k : ℕ) - 2)) = 0 := by
    have hnum : ((2 * k : ℕ) : ℝ) * k - 2 * (k : ℝ) ^ 2 = 0 := by push_cast; ring
    rw [hnum, zero_div, Real.sqrt_zero]
  have hdiv : (2 * k - 2) / 2 = k - 1 := by omega
  have hrep :
      Multiset.replicate (k - 1) (0 : ℝ) + Multiset.replicate (k - 1) (0 : ℝ) =
        Multiset.replicate (2 * k - 2) (0 : ℝ) := by
    rw [← Multiset.replicate_add, show (k - 1) + (k - 1) = 2 * k - 2 by omega]
  dsimp only at hspec
  rw [hμ0, neg_zero, hdiv, add_assoc ({-(k : ℝ)} : Multiset ℝ), hrep] at hspec
  exact hspec

end EqualitySpectrum

end Papers.arxiv_2305_17014
