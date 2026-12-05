module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Strongly Symmetric Graphs

Formalization of strongly symmetric finite connected graphs, neighbor-sphere intersection counts
`\alpha_s(\ell)`, degree and diameter identities, and bridges from distance-regular graphs,
complete graphs, and `cycleGraph 6` (`arXiv:2312.01782`, Section 4, Definition
`\ref{strongly-symmetric-def}` and `\eqref{alpha-zero}`–`\eqref{alpha-L}`).

## Main declarations

* `Papers.arxiv_2312_01782.dist_neighbor_cases`,
  `Papers.arxiv_2312_01782.exists_dist_eq_of_le_diam`,
  `Papers.arxiv_2312_01782.alpha`, `Papers.arxiv_2312_01782.alpha_def`,
  `Papers.arxiv_2312_01782.mem_neighborFinset_inter_distSphereFinset_iff`,
  `Papers.arxiv_2312_01782.alpha_eq_card_filter`, `Papers.arxiv_2312_01782.alpha_pos_iff`,
  `Papers.arxiv_2312_01782.alpha_eq_zero_iff`, `Papers.arxiv_2312_01782.alpha_self_one`,
  `Papers.arxiv_2312_01782.alpha_self_of_ne_one`
* `Papers.arxiv_2312_01782.IsStronglySymmetric`,
  `Papers.arxiv_2312_01782.isStronglySymmetric_def`,
  `Papers.arxiv_2312_01782.isStronglySymmetric_iff`,
  `Papers.arxiv_2312_01782.alphaParam`, `Papers.arxiv_2312_01782.alphaParam_def`,
  `Papers.arxiv_2312_01782.alpha_eq_alphaParam`,
  `Papers.arxiv_2312_01782.alphaParam_eq_zero_of_ne`,
  `Papers.arxiv_2312_01782.alphaParam_ne_zero_mem`,
  `Papers.arxiv_2312_01782.alphaParam_zero_zero`,
  `Papers.arxiv_2312_01782.alphaParam_zero_one`,
  `Papers.arxiv_2312_01782.degree_eq_alphaParam`,
  `Papers.arxiv_2312_01782.isRegularOfDegree_alphaParam`,
  `Papers.arxiv_2312_01782.alphaParam_one_zero_pos`,
  `Papers.arxiv_2312_01782.alphaParam_one_zero_eq_of_dist`,
  `Papers.arxiv_2312_01782.one_le_diam`,
  `Papers.arxiv_2312_01782.exists_dist_eq_diam`,
  `Papers.arxiv_2312_01782.alphaParam_one_zero_eq`,
  `Papers.arxiv_2312_01782.alphaParam_diam_add_one`,
  `Papers.arxiv_2312_01782.alphaParam_diam_self`,
  `Papers.arxiv_2312_01782.alphaParam_succ_pos_of_lt_diam`
* `Papers.arxiv_2312_01782.IsDistanceRegularGraph.isStronglySymmetric`,
  `Papers.arxiv_2312_01782.completeGraph_isStronglySymmetric`,
  `Papers.arxiv_2312_01782.cycleGraph_six_isStronglySymmetric`

## Source correspondence (`HafVer-final.tex`)

* Section 4, Definition `\ref{strongly-symmetric-def}` and `\eqref{alpha-zero}`–`\eqref{alpha-L}`
  (lines 697–733): `alpha`, `IsStronglySymmetric`, `alphaParam`, `alphaParam_eq_zero_of_ne`,
  `degree_eq_alphaParam`, `alphaParam_one_zero_pos`, `alphaParam_one_zero_eq`, `one_le_diam`,
  `exists_dist_eq_diam`, `alphaParam_diam_add_one`, `alphaParam_diam_self`,
  `IsDistanceRegularGraph.isStronglySymmetric`, `completeGraph_isStronglySymmetric`,
  `cycleGraph_six_isStronglySymmetric`.

## Formalization Notes

None for the statements in this module (see `SourceErrata` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2312_01782

section StronglySymmetric

variable {V : Type*}

/-- In a connected graph `G`, if `i` and `k` are adjacent, then the distance from `k` to `j`
differs from the distance from `i` to `j` by at most `1`. -/
lemma dist_neighbor_cases {G : SimpleGraph V} (hconn : G.Connected)
    {i j k : V} (hik : G.Adj i k) :
    G.dist k j + 1 = G.dist i j ∨ G.dist k j = G.dist i j ∨ G.dist k j = G.dist i j + 1 := by
  rcases eq_or_ne (G.dist i j) 0 with h0 | hpos
  · obtain rfl : i = j := hconn.dist_eq_zero_iff.mp h0
    rw [h0, SimpleGraph.dist_eq_one_iff_adj.mpr hik.symm]
    exact Or.inr (Or.inr rfl)
  · have htri := SimpleGraph.Adj.diff_dist_adj (u := j) hik
    rw [SimpleGraph.dist_comm (u := j) (v := k), SimpleGraph.dist_comm (u := j) (v := i)] at htri
    omega

private lemma exists_adj_dist_eq_of_dist_eq_succ {G : SimpleGraph V} (hconn : G.Connected)
    {m : ℕ} {u v : V} (huv : G.dist u v = m + 1) :
    ∃ w : V, G.Adj u w ∧ G.dist w v = m := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  cases p with
  | nil => simp_all
  | @cons _ w _ huw q =>
    refine ⟨w, huw, ?_⟩
    have hle : G.dist w v ≤ q.length := SimpleGraph.dist_le q
    have htri : G.dist u v ≤ G.dist u w + G.dist w v := hconn.dist_triangle
    have hadj : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw
    have hlen : (SimpleGraph.Walk.cons huw q).length = q.length + 1 := rfl
    omega

/-- In a nonempty connected graph `G`, every distance `\ell ≤ G.diam` is realized by a pair of
vertices. -/
theorem exists_dist_eq_of_le_diam {G : SimpleGraph V} (hconn : G.Connected) [Nonempty V]
    {ℓ : ℕ} (hℓ : ℓ ≤ G.diam) :
    ∃ u v : V, G.dist u v = ℓ := by
  have hstep : ∀ k ℓ : ℕ, ℓ + k = G.diam → ∃ u v : V, G.dist u v = ℓ := by
    intro k
    induction k with
    | zero =>
      intro ℓ hsum
      rw [add_zero] at hsum
      subst hsum
      exact SimpleGraph.exists_dist_eq_diam
    | succ k ih =>
      intro ℓ hsum
      obtain ⟨u, v, huv⟩ := ih (ℓ + 1) (by omega)
      obtain ⟨w, _, hwv⟩ := exists_adj_dist_eq_of_dist_eq_succ hconn huv
      exact ⟨w, v, hwv⟩
  exact hstep (G.diam - ℓ) ℓ (Nat.add_sub_of_le hℓ)

variable [Fintype V]

/-- Number of neighbors `k` of `i` in `G` whose distance from `j` equals `s`. -/
noncomputable def alpha (G : SimpleGraph V) (s : ℕ) (i j : V) : ℕ := by
  classical exact (G.neighborFinset i ∩ G.distSphereFinset j s).card

/-- Definitional expansion of `alpha`. -/
theorem alpha_def (G : SimpleGraph V) (s : ℕ) (i j : V) :
    alpha G s i j =
      by classical exact (G.neighborFinset i ∩ G.distSphereFinset j s).card := by
  rfl

/-- Membership in `G.neighborFinset i ∩ G.distSphereFinset j s` for a connected graph `G`
characterizes neighbors `k` of `i` at distance `s` from `j`. -/
theorem mem_neighborFinset_inter_distSphereFinset_iff {G : SimpleGraph V} [DecidableEq V] {i : V}
    [Fintype (G.neighborSet i)] (hconn : G.Connected) {s : ℕ} {j k : V} :
    k ∈ G.neighborFinset i ∩ G.distSphereFinset j s ↔ G.Adj i k ∧ G.dist k j = s := by
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_distSphereFinset,
    ← (hconn j k).coe_dist_eq_edist, ENat.natCast_inj, SimpleGraph.dist_comm]

/-- For a connected graph `G`, `alpha G s i j` is the cardinality of `{k ∈ N(i) | G.dist k j = s}`.
-/
theorem alpha_eq_card_filter {G : SimpleGraph V} {i : V}
    [Fintype (G.neighborSet i)] (hconn : G.Connected) (s : ℕ) (j : V) :
    alpha G s i j = ((G.neighborFinset i).filter fun k ↦ G.dist k j = s).card := by
  classical
  rw [alpha_def]
  refine Finset.card_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun k hk ↦ ⟨k, ?_, rfl⟩)
  · simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_distSphereFinset] at hk
    refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset i k).mpr hk.1, ?_⟩
    rw [SimpleGraph.dist_comm, ← ENat.natCast_inj, (hconn j k).coe_dist_eq_edist, hk.2]
  · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hk
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_distSphereFinset]
    refine ⟨hk.1, ?_⟩
    rw [← (hconn j k).coe_dist_eq_edist, SimpleGraph.dist_comm, hk.2]

/-- In a connected graph `G`, `0 < alpha G s i j` iff `i` has a neighbor at distance `s` from `j`.
-/
theorem alpha_pos_iff {G : SimpleGraph V} (hconn : G.Connected) {s : ℕ} {i j : V} :
    0 < alpha G s i j ↔ ∃ k : V, G.Adj i k ∧ G.dist k j = s := by
  classical
  rw [alpha_def, Finset.card_pos]
  exact exists_congr fun k ↦ mem_neighborFinset_inter_distSphereFinset_iff hconn

/-- In a connected graph `G`, `alpha G s i j = 0` iff no neighbor of `i` has distance `s` from
`j`. -/
theorem alpha_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected) {s : ℕ} {i j : V} :
    alpha G s i j = 0 ↔ ∀ k : V, G.Adj i k → G.dist k j ≠ s := by
  rw [← not_ne_iff, ← Nat.pos_iff_ne_zero, alpha_pos_iff hconn]
  push Not
  rfl

/-- At `i = j` and `s = 1`, `alpha G 1 i i` equals the degree of `i`. -/
theorem alpha_self_one (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    alpha G 1 i i = G.degree i := by
  classical
  rw [alpha_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun k hk ↦ ⟨k, ?_, rfl⟩)
  · simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hk
    exact (G.mem_neighborFinset i k).mpr hk.1
  · have hadj : G.Adj i k := (G.mem_neighborFinset i k).mp hk
    simp [hadj]

/-- At `i = j` and `s ≠ 1`, `alpha G s i i = 0`. -/
theorem alpha_self_of_ne_one {G : SimpleGraph V} (hconn : G.Connected) {s : ℕ} (hs : s ≠ 1)
    (i : V) : alpha G s i i = 0 := by
  rw [alpha_eq_zero_iff hconn]
  intro k hik
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hik.symm]
  exact hs.symm

/-- A finite simple graph `G` is *strongly symmetric* if it is connected, has at least one edge,
and `alpha G s i j` depends only on `s` and `G.dist i j`. -/
def IsStronglySymmetric (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (∃ u v : V, G.Adj u v) ∧
    ∀ s : ℕ, ∀ i j v w : V, G.dist i j = G.dist v w → alpha G s i j = alpha G s v w

/-- Definitional characterization of `IsStronglySymmetric`. -/
theorem isStronglySymmetric_def (G : SimpleGraph V) :
    IsStronglySymmetric G ↔
      G.Connected ∧ (∃ u v : V, G.Adj u v) ∧
        ∀ s : ℕ, ∀ i j v w : V, G.dist i j = G.dist v w → alpha G s i j = alpha G s v w := by
  exact Iff.rfl

/-- Equivalence characterization of `IsStronglySymmetric`. -/
@[simp, grind =]
theorem isStronglySymmetric_iff {G : SimpleGraph V} :
    IsStronglySymmetric G ↔
      G.Connected ∧ (∃ u v : V, G.Adj u v) ∧
        ∀ s : ℕ, ∀ i j v w : V, G.dist i j = G.dist v w → alpha G s i j = alpha G s v w := by
  exact Iff.rfl

/-- Every strongly symmetric graph is connected. -/
theorem IsStronglySymmetric.connected {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    G.Connected :=
  hG.1

/-- Every strongly symmetric graph has at least one edge. -/
theorem IsStronglySymmetric.exists_adj {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    ∃ u v : V, G.Adj u v :=
  hG.2.1

/-- The vertex type of a strongly symmetric graph is nonempty. -/
theorem IsStronglySymmetric.nonempty {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    Nonempty V :=
  ⟨hG.exists_adj.choose⟩

/-- The vertex type of a strongly symmetric graph has at least two distinct vertices. -/
theorem IsStronglySymmetric.nontrivial {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    Nontrivial V := by
  obtain ⟨u, v, huv⟩ := hG.exists_adj
  exact ⟨⟨u, v, huv.ne⟩⟩

/-- Neighbor-sphere intersection counts depend only on graph distance in a strongly symmetric
graph. -/
theorem IsStronglySymmetric.alpha_eq {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {s : ℕ} {i j v w : V} (hd : G.dist i j = G.dist v w) :
    alpha G s i j = alpha G s v w :=
  hG.2.2 s i j v w hd

/-- Common value `\alpha_s(\ell)` of `alpha G s i j` for vertices `i, j` at distance `\ell` in a
strongly symmetric graph `G` (defaulting to `0` if no pair has distance `\ell`). -/
noncomputable def alphaParam (G : SimpleGraph V) (s ℓ : ℕ) : ℕ := by
  classical
  exact if h : ∃ p : V × V, G.dist p.1 p.2 = ℓ then alpha G s h.choose.1 h.choose.2 else 0

/-- Definitional formula for `alphaParam`. -/
theorem alphaParam_def (G : SimpleGraph V) (s ℓ : ℕ) :
    alphaParam G s ℓ =
      by
        classical
        exact if h : ∃ p : V × V, G.dist p.1 p.2 = ℓ then
          alpha G s h.choose.1 h.choose.2 else 0 := by
  rfl

/-- For a strongly symmetric graph `G` and `G.dist i j = \ell`,
`alpha G s i j = alphaParam G s \ell`. -/
theorem alpha_eq_alphaParam {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {s ℓ : ℕ} {i j : V} (hij : G.dist i j = ℓ) :
    alpha G s i j = alphaParam G s ℓ := by
  classical
  rw [alphaParam_def]
  split_ifs with h
  · exact hG.alpha_eq (hij.trans h.choose_spec.symm)
  · exact False.elim (h ⟨(i, j), hij⟩)

/-- Vanishing of `\alpha_s(\ell)` outside `s \in \{\ell - 1, \ell, \ell + 1\}`: if
`alphaParam G s \ell ≠ 0` and `G.dist i j = \ell`, then `s + 1 = \ell ∨ s = \ell ∨ s = \ell + 1`. -/
theorem alphaParam_eq_zero_of_ne {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {s ℓ : ℕ} {i j : V} (hij : G.dist i j = ℓ) (hs : alphaParam G s ℓ ≠ 0) :
    s + 1 = ℓ ∨ s = ℓ ∨ s = ℓ + 1 := by
  rw [← alpha_eq_alphaParam hG hij, ← Nat.pos_iff_ne_zero, alpha_pos_iff hG.connected] at hs
  obtain ⟨k, hik, hkj⟩ := hs
  have hcases := dist_neighbor_cases hG.connected (j := j) hik
  rw [hij, hkj] at hcases
  exact hcases

/-- Distance-free form of `alphaParam_eq_zero_of_ne`: `alphaParam G s \ell ≠ 0` implies
`s + 1 = \ell ∨ s = \ell ∨ s = \ell + 1`. -/
theorem alphaParam_ne_zero_mem {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {s ℓ : ℕ} (hs : alphaParam G s ℓ ≠ 0) :
    s + 1 = ℓ ∨ s = ℓ ∨ s = ℓ + 1 := by
  classical
  by_cases hex : ∃ p : V × V, G.dist p.1 p.2 = ℓ
  · obtain ⟨⟨i, j⟩, hij⟩ := hex
    exact alphaParam_eq_zero_of_ne hG hij hs
  · exfalso
    apply hs
    rw [alphaParam_def]
    split_ifs
    exact rfl

/-- `\alpha_0(0) = 0` in any strongly symmetric graph. -/
theorem alphaParam_zero_zero {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    alphaParam G 0 0 = 0 := by
  obtain ⟨v⟩ := hG.nonempty
  rw [← alpha_eq_alphaParam hG (SimpleGraph.dist_self (G := G) (v := v))]
  exact alpha_self_of_ne_one hG.connected Nat.zero_ne_one v

/-- `\alpha_0(1) = 1` in any strongly symmetric graph. -/
theorem alphaParam_zero_one {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    alphaParam G 0 1 = 1 := by
  classical
  obtain ⟨u, v, huv⟩ := hG.exists_adj
  have h1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
  rw [← alpha_eq_alphaParam hG h1, alpha_eq_card_filter hG.connected]
  have hfilt : ((G.neighborFinset u).filter fun k ↦ G.dist k v = 0) = {v} := by
    ext k
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      hG.connected.dist_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ huv, h⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- Every vertex in a strongly symmetric graph `G` has degree `alphaParam G 1 0`. -/
theorem degree_eq_alphaParam {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) (i : V) :
    G.degree i = alphaParam G 1 0 := by
  rw [← alpha_self_one G i]
  exact alpha_eq_alphaParam hG SimpleGraph.dist_self

/-- A strongly symmetric graph is regular of degree `alphaParam G 1 0`. -/
theorem isRegularOfDegree_alphaParam {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) :
    G.IsRegularOfDegree (alphaParam G 1 0) :=
  fun i ↦ degree_eq_alphaParam hG i

/-- The common vertex degree `alphaParam G 1 0` of a strongly symmetric graph is positive. -/
theorem alphaParam_one_zero_pos {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    0 < alphaParam G 1 0 := by
  classical
  obtain ⟨u, v, huv⟩ := hG.exists_adj
  rw [← alpha_eq_alphaParam hG (SimpleGraph.dist_self (G := G) (v := u)), alpha_self_one]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

/-- Degree decomposition identity at distance `\ell` realized by `G.dist i j = \ell`. -/
theorem alphaParam_one_zero_eq_of_dist {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {ℓ : ℕ} {i j : V} (hij : G.dist i j = ℓ) :
    alphaParam G 1 0 =
      (if 0 < ℓ then alphaParam G (ℓ - 1) ℓ else 0) +
        alphaParam G ℓ ℓ + alphaParam G (ℓ + 1) ℓ := by
  classical
  have hself : alphaParam G 1 0 = (G.neighborFinset i).card := by
    rw [← alpha_eq_alphaParam hG (SimpleGraph.dist_self (G := G) (v := i)), alpha_self_one,
      SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset ℕ := if 0 < ℓ then {ℓ - 1, ℓ, ℓ + 1} else {ℓ, ℓ + 1}
  have hmap : ∀ k ∈ G.neighborFinset i, G.dist k j ∈ S := fun k hk ↦ by
    have hcases := dist_neighbor_cases hG.connected (j := j) ((G.mem_neighborFinset i k).mp hk)
    rw [hij] at hcases
    by_cases hpos : 0 < ℓ
    · simp only [S, hpos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [S, hpos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hself, Finset.card_eq_sum_card_fiberwise hmap]
  by_cases hpos : 0 < ℓ
  · have h12 : ℓ - 1 ∉ ({ℓ, ℓ + 1} : Finset ℕ) := by simp; omega
    have h23 : ℓ ∉ ({ℓ + 1} : Finset ℕ) := by simp
    simp only [S, hpos, ↓reduceIte]
    rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
    simp only [← alpha_eq_card_filter hG.connected, ← alpha_eq_alphaParam hG hij, add_assoc]
  · have h12 : ℓ ∉ ({ℓ + 1} : Finset ℕ) := by simp
    simp only [S, hpos, ↓reduceIte]
    rw [Finset.sum_insert h12, Finset.sum_singleton, zero_add]
    simp only [← alpha_eq_card_filter hG.connected, ← alpha_eq_alphaParam hG hij]

/-- A strongly symmetric graph has diameter at least `1`. -/
theorem one_le_diam {G : SimpleGraph V} (hG : IsStronglySymmetric G) : 1 ≤ G.diam := by
  have hnt := hG.nontrivial
  exact Nat.one_le_iff_ne_zero.mpr (SimpleGraph.connected_iff_diam_ne_zero.mp hG.connected)

/-- There exist vertices `u, v` realizing the diameter `G.diam` in a strongly symmetric
graph `G`. -/
theorem exists_dist_eq_diam {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    ∃ u v : V, G.dist u v = G.diam := by
  have hne := hG.nonempty
  exact SimpleGraph.exists_dist_eq_diam

/-- Degree decomposition identity `\alpha_1(0) = \alpha_{\ell-1}(\ell) + \alpha_\ell(\ell) +
\alpha_{\ell+1}(\ell)` for any `\ell ≤ G.diam`. -/
theorem alphaParam_one_zero_eq {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {ℓ : ℕ} (hℓ : ℓ ≤ G.diam) :
    alphaParam G 1 0 =
      (if 0 < ℓ then alphaParam G (ℓ - 1) ℓ else 0) +
        alphaParam G ℓ ℓ + alphaParam G (ℓ + 1) ℓ := by
  have hne := hG.nonempty
  obtain ⟨i, j, hij⟩ := exists_dist_eq_of_le_diam hG.connected hℓ
  exact alphaParam_one_zero_eq_of_dist hG hij

/-- Diameter equation `\alpha_{L+1}(L) = 0`. -/
theorem alphaParam_diam_add_one {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    alphaParam G (G.diam + 1) G.diam = 0 := by
  have hne := hG.nonempty
  obtain ⟨u, v, huv⟩ := exists_dist_eq_diam hG
  rw [← alpha_eq_alphaParam hG huv, alpha_eq_zero_iff hG.connected]
  intro k _
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG.connected
  have hle : G.dist k v ≤ G.diam := SimpleGraph.dist_le_diam hed
  omega

/-- Diameter equation `\alpha_L(L) = \alpha_1(0) - \alpha_{L-1}(L)`. -/
theorem alphaParam_diam_self {G : SimpleGraph V} (hG : IsStronglySymmetric G) :
    alphaParam G G.diam G.diam =
      alphaParam G 1 0 - alphaParam G (G.diam - 1) G.diam := by
  have h1 : 0 < G.diam := one_le_diam hG
  have hdec := alphaParam_one_zero_eq hG le_rfl
  simp only [h1, ↓reduceIte, alphaParam_diam_add_one hG, add_zero] at hdec
  omega

/-- Step-up intersection numbers `\alpha_{k+1}(k)` are strictly positive for `k < G.diam`. -/
theorem alphaParam_succ_pos_of_lt_diam {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {k : ℕ} (hk : k < G.diam) :
    0 < alphaParam G (k + 1) k := by
  have hne := hG.nonempty
  obtain ⟨u, v, huv⟩ := exists_dist_eq_of_le_diam hG.connected hk
  obtain ⟨w, huw, hwv⟩ := exists_adj_dist_eq_of_dist_eq_succ hG.connected huv
  rw [← alpha_eq_alphaParam hG hwv, alpha_pos_iff hG.connected]
  exact ⟨u, huw.symm, huv⟩

/-- Every finite distance-regular graph with at least one edge is strongly symmetric. -/
theorem IsDistanceRegularGraph.isStronglySymmetric {G : SimpleGraph V}
    (hdr : G.IsDistanceRegularGraph) (hadj : ∃ u v : V, G.Adj u v) :
    IsStronglySymmetric G := by
  classical
  refine isStronglySymmetric_iff.mpr ⟨hdr.connected, hadj, fun s i j v w hd ↦ ?_⟩
  obtain ⟨p, hp⟩ := hdr.exists_card_inter_distSphereFinset_eq 1 s (G.dist i j)
  have hij : G.edist i j = G.dist i j := (hdr.connected i j).coe_dist_eq_edist.symm
  have hvw : G.edist v w = G.dist i j :=
    (hdr.connected v w).coe_dist_eq_edist.symm.trans (congrArg Nat.cast hd.symm)
  have h1 := hp i j hij
  have h2 := hp v w hvw
  have hds1 : ∀ x : V, G.distSphereFinset x 1 = G.neighborFinset x := fun x ↦ by
    ext y; simp [SimpleGraph.mem_distSphereFinset]
  simp_rw [hds1] at h1 h2
  have ha1 : alpha G s i j = (G.neighborFinset i ∩ G.distSphereFinset j s).card := by
    rw [alpha_def]
  have ha2 : alpha G s v w = (G.neighborFinset v ∩ G.distSphereFinset w s).card := by
    rw [alpha_def]
  rw [ha1, ha2, h1, h2]

/-- Every complete graph on at least `2` vertices is strongly symmetric. -/
theorem completeGraph_isStronglySymmetric (hcard : 2 ≤ Fintype.card V) :
    IsStronglySymmetric (⊤ : SimpleGraph V) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact IsDistanceRegularGraph.isStronglySymmetric SimpleGraph.isDistanceRegularGraph_top
    ⟨u, v, huv⟩

/-- The `6`-cycle `cycleGraph 6` is an incomplete diameter-`3` strongly symmetric graph. -/
theorem cycleGraph_six_isStronglySymmetric :
    IsStronglySymmetric (SimpleGraph.cycleGraph 6) :=
  IsDistanceRegularGraph.isStronglySymmetric
    SimpleGraph.isDistanceRegularOfDiam_cycleGraph_six.isDistanceRegularGraph
    ⟨0, 1, by decide⟩

end StronglySymmetric

end Papers.arxiv_2312_01782
