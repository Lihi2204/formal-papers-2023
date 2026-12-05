module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiongzhi Zheng, Mingming Jin, Kun He, "Two
   New Upper Bounds for the Maximum k-plex Problem", arXiv:2301.07300,
   https://arxiv.org/abs/2301.07300. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Preliminaries for the Maximum $k$-plex Problem

This module formalizes Section 2 (`sec-Pre`) of Jiongzhi Zheng, Mingming Jin, and Kun He,
*Two New Upper Bounds for the Maximum $k$-plex Problem* (`arXiv:2301.07300`), together with
the baseline Graph Color Bound (GCB) recalled in Sections 1 and 3.

## Main definitions

* `Papers.arxiv_2301_07300.graphDensity`: the edge density $2|E| / (|V|(|V| - 1))$ of a
  finite simple graph (`main.tex:271`).
* `Papers.arxiv_2301_07300.delta`: the number $\delta(S, v) = |S \setminus N(v)|$ of
  non-neighbors of $v$ in $S$ (`main.tex:275`).
* `Papers.arxiv_2301_07300.deltaMinus`: the non-neighbor budget
  $\delta_k^-(S, v) = k - \delta(S, v)$ (`main.tex:275`).
* `Papers.arxiv_2301_07300.IsKPlex`: a vertex set $S$ where every $v \in S$ has
  $|S \setminus N(v)| \le k$ (`main.tex:273`).
* `Papers.arxiv_2301_07300.omegaK`: the size $\omega_k(G, S)$ of a maximum $k$-plex
  containing $S$ (`main.tex:275`).
* `Papers.arxiv_2301_07300.IsUpperBoundFor`: "$UB$ is an upper bound of the number of
  vertices that $I$ can provide for $S$".
* `Papers.arxiv_2301_07300.IsValidCandidateSet`: a candidate set $C \subseteq V \setminus S$
  containing $P \setminus S$ for every $k$-plex $P \supseteq S$ (`main.tex:302`).

## Main results

* `Papers.arxiv_2301_07300.isKPlex_one_iff_isClique`: a $1$-plex is precisely a clique.
* `Papers.arxiv_2301_07300.isKPlex_subset`: the $k$-plex property is hereditary.
* `Papers.arxiv_2301_07300.isKPlex_union_delta_le_deltaMinus`: for any $k$-plex $S \cup A$
  with $S \cap A = \emptyset$, every $v \in S \cup A$ has $\delta(A, v) \le \delta_k^-(S, v)$.
* `Papers.arxiv_2301_07300.omegaK_le_of_isUpperBoundFor` and
  `Papers.arxiv_2301_07300.bnb_prune_of_upperBound`: valid upper bounds on $C$ yield upper
  bounds on $\omega_k(G, S)$ and sound branch-and-bound pruning.
* `Papers.arxiv_2301_07300.isUpperBoundFor_gcb` and
  `Papers.arxiv_2301_07300.gcb_coloring_upperBound`: soundness of the baseline Graph Color
  Bound (GCB).
-/

public section

namespace Papers.arxiv_2301_07300

variable {V : Type*}

/-- The density $2|E| / (|V|(|V| - 1))$ of a finite simple graph (`main.tex:271`). -/
def graphDensity (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℚ :=
  (2 * G.edgeFinset.card : ℚ) / (Fintype.card V * (Fintype.card V - 1) : ℚ)

/-- The number $\delta(S, v) = |S \setminus N(v)|$ of non-neighbors of `v` in `S`
(including `v` itself when `v ∈ S`, since simple graphs are loopless; `main.tex:275`). -/
noncomputable def delta (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  ((S : Set V) \ G.neighborSet v).ncard

/-- The computable counterpart of `delta`, counting non-neighbors of `v` in `S` via
`Finset.filter`. -/
@[expose] def deltaComp (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (fun u ↦ ¬ G.Adj v u)).card

/-- The non-neighbor budget $\delta_k^-(S, v) = k - \delta(S, v)$ (`main.tex:275`).
For $v \in S$, this is the maximum number of non-neighbors of $v$ that may be added to $S$;
for $v \notin S$, it is the maximum number (including $v$ itself) of vertices non-adjacent to
$v$ that may be added to $S$ (`main.tex:276`). -/
noncomputable def deltaMinus (G : SimpleGraph V) (k : ℕ) (S : Finset V) (v : V) : ℕ :=
  k - delta G S v

/-- The computable counterpart of `deltaMinus`. -/
@[expose] def deltaMinusComp (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (v : V) : ℕ :=
  k - deltaComp G S v

/-- A finite vertex set `S` is a `$k$-plex` in `G` if every vertex `v ∈ S` is non-adjacent to
at most `k` vertices in `S` (including `v` itself; `main.tex:273`). -/
def IsKPlex (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∀ v ∈ S, delta G S v ≤ k

/-- The size $\omega_k(G, S)$ of a maximum $k$-plex in `G` containing all vertices of `S`
(`main.tex:275`), defined as `sSup` of cardinalities of finite $k$-plexes extending `S`. -/
noncomputable def omegaK (G : SimpleGraph V) (k : ℕ) (S : Finset V) : ℕ :=
  sSup { n : ℕ | ∃ P : Finset V, S ⊆ P ∧ IsKPlex G k P ∧ P.card = n }

/-- `IsUpperBoundFor G k S I UB` states that `UB` is an upper bound on the number of vertices
that `I` can provide for `S`: every $k$-plex `P` extending `S` inside `S ∪ I` has size at most
`S.card + UB` (`main.tex:329, 365`). -/
def IsUpperBoundFor (G : SimpleGraph V) (k : ℕ) (S I : Finset V) (UB : ℕ) : Prop :=
  ∀ P : Finset V, S ⊆ P → (∀ v ∈ P, v ∈ S ∨ v ∈ I) → IsKPlex G k P → P.card ≤ S.card + UB

/-- `IsValidCandidateSet G k S C` states that `C` is disjoint from `S` and contains `P \ S`
for every $k$-plex `P` extending `S` (`main.tex:302`). -/
def IsValidCandidateSet (G : SimpleGraph V) (k : ℕ) (S C : Finset V) : Prop :=
  Disjoint S C ∧ ∀ P : Finset V, S ⊆ P → IsKPlex G k P → ∀ v ∈ P, v ∈ S ∨ v ∈ C

/-- `deltaComp` agrees with `delta`. -/
@[simp]
theorem deltaComp_eq_delta (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    deltaComp G S v = delta G S v := by
  unfold deltaComp delta
  have hset : ((S.filter (fun u ↦ ¬ G.Adj v u) : Finset V) : Set V) =
      (S : Set V) \ G.neighborSet v := by
    ext u
    simp [SimpleGraph.mem_neighborSet]
  rw [← Set.ncard_coe_finset, hset]

/-- `deltaMinusComp` agrees with `deltaMinus`. -/
@[simp]
theorem deltaMinusComp_eq_deltaMinus (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (v : V) :
    deltaMinusComp G k S v = deltaMinus G k S v := by
  simp [deltaMinusComp, deltaMinus]

/-- `delta` on the empty set is `0`. -/
@[simp]
theorem delta_empty (G : SimpleGraph V) (v : V) : delta G ∅ v = 0 := by
  simp [delta]

/-- `delta G S v` never exceeds `S.card`. -/
theorem delta_le_card (G : SimpleGraph V) (S : Finset V) (v : V) :
    delta G S v ≤ S.card := by
  classical
  rw [← deltaComp_eq_delta, deltaComp]
  exact Finset.card_filter_le S _

/-- `delta` is monotone in the vertex set `S`. -/
@[gcongr]
theorem delta_mono {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) (v : V) :
    delta G S v ≤ delta G T v := by
  classical
  rw [← deltaComp_eq_delta, ← deltaComp_eq_delta, deltaComp, deltaComp]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-- On a disjoint union `S ∪ A`, `delta` is additive. -/
theorem delta_union_disjoint {G : SimpleGraph V} {S A : Finset V} [DecidableEq V]
    (hdisj : Disjoint S A) (v : V) :
    delta G (S ∪ A) v = delta G S v + delta G A v := by
  classical
  rw [← deltaComp_eq_delta, ← deltaComp_eq_delta, ← deltaComp_eq_delta]
  simp only [deltaComp, Finset.filter_union]
  exact Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ S)
    (Finset.filter_subset _ A))

/-- When `v ∈ S`, `v` is non-adjacent to itself, so `1 ≤ delta G S v`. -/
theorem one_le_delta_of_mem {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v ∈ S) :
    1 ≤ delta G S v := by
  classical
  rw [← deltaComp_eq_delta, deltaComp]
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, G.irrefl⟩⟩

/-- If `v` has no neighbors in `I`, then `delta G I v = I.card`. -/
theorem delta_eq_card_of_forall_not_adj {G : SimpleGraph V} {I : Finset V} {v : V}
    (hno : ∀ u ∈ I, ¬ G.Adj v u) :
    delta G I v = I.card := by
  classical
  rw [← deltaComp_eq_delta, deltaComp, Finset.filter_true_of_mem hno]

/-- Splitting `A.card` into neighbors and non-neighbors of `v` in `A`. -/
theorem card_eq_card_adj_add_delta (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (v : V) :
    A.card = (A.filter (G.Adj v)).card + delta G A v := by
  rw [← deltaComp_eq_delta, deltaComp]
  exact (Finset.card_filter_add_card_filter_not (G.Adj v)).symm

/-- `deltaMinus G k S v` equals `k - delta G S v`. -/
theorem deltaMinus_eq_sub (G : SimpleGraph V) (k : ℕ) (S : Finset V) (v : V) :
    deltaMinus G k S v = k - delta G S v := by
  rfl

/-- `deltaMinus G k S v` never exceeds `k`. -/
theorem deltaMinus_le_k (G : SimpleGraph V) (k : ℕ) (S : Finset V) (v : V) :
    deltaMinus G k S v ≤ k :=
  Nat.sub_le k (delta G S v)

/-- `deltaMinus` on the empty set equals `k`. -/
@[simp]
theorem deltaMinus_empty (G : SimpleGraph V) (k : ℕ) (v : V) :
    deltaMinus G k ∅ v = k := by
  simp [deltaMinus]

/-- Characterization of `IsKPlex G k S`. -/
theorem isKPlex_iff {G : SimpleGraph V} {k : ℕ} {S : Finset V} :
    IsKPlex G k S ↔ ∀ v ∈ S, delta G S v ≤ k := by
  rfl

/-- Elimination rule for `IsKPlex`. -/
theorem IsKPlex.delta_le {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : IsKPlex G k S) {v : V} (hv : v ∈ S) : delta G S v ≤ k :=
  hS v hv

/-- Characterization of `IsUpperBoundFor G k S I UB`. -/
theorem isUpperBoundFor_iff {G : SimpleGraph V} {k : ℕ} {S I : Finset V} {UB : ℕ} :
    IsUpperBoundFor G k S I UB ↔
      ∀ P : Finset V, S ⊆ P → (∀ v ∈ P, v ∈ S ∨ v ∈ I) → IsKPlex G k P → P.card ≤ S.card + UB := by
  rfl

/-- Applying `IsUpperBoundFor` to a $k$-plex `P` extending `S` inside `S ∪ I`. -/
theorem IsUpperBoundFor.card_le {G : SimpleGraph V} {k : ℕ} {S I : Finset V} {UB : ℕ}
    (hUB : IsUpperBoundFor G k S I UB) {P : Finset V} (hSP : S ⊆ P)
    (hcov : ∀ v ∈ P, v ∈ S ∨ v ∈ I) (hP : IsKPlex G k P) :
    P.card ≤ S.card + UB :=
  hUB P hSP hcov hP

/-- Characterization of `IsValidCandidateSet G k S C`. -/
theorem isValidCandidateSet_iff {G : SimpleGraph V} {k : ℕ} {S C : Finset V} :
    IsValidCandidateSet G k S C ↔
      Disjoint S C ∧ ∀ P : Finset V, S ⊆ P → IsKPlex G k P → ∀ v ∈ P, v ∈ S ∨ v ∈ C := by
  rfl

/-- A valid candidate set `C` is disjoint from `S`. -/
theorem IsValidCandidateSet.disjoint {G : SimpleGraph V} {k : ℕ} {S C : Finset V}
    (hC : IsValidCandidateSet G k S C) : Disjoint S C :=
  hC.1

/-- Every vertex of a $k$-plex extending `S` belongs to `S` or to a valid candidate set `C`. -/
theorem IsValidCandidateSet.mem_or_mem {G : SimpleGraph V} {k : ℕ} {S C : Finset V}
    (hC : IsValidCandidateSet G k S C) {P : Finset V} (hSP : S ⊆ P) (hP : IsKPlex G k P)
    {v : V} (hv : v ∈ P) : v ∈ S ∨ v ∈ C :=
  hC.2 P hSP hP v hv

/-- The empty set is a $k$-plex for every `k`. -/
@[simp]
theorem isKPlex_empty (G : SimpleGraph V) (k : ℕ) : IsKPlex G k ∅ := by
  intro v hv
  simp at hv

/-- A singleton is a $k$-plex whenever `1 ≤ k`. -/
theorem isKPlex_singleton (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (v : V) :
    IsKPlex G k {v} := by
  intro u hu
  rw [Finset.mem_singleton.mp hu]
  exact le_trans (delta_le_card G {v} v) (by simpa using hk)

/-- Increasing `k` preserves the $k$-plex property. -/
theorem isKPlex_mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Finset V}
    (hk : k₁ ≤ k₂) (hS : IsKPlex G k₁ S) : IsKPlex G k₂ S :=
  fun v hv ↦ le_trans (hS v hv) hk

/-- Every subset of a $k$-plex is a $k$-plex (hereditary property). -/
theorem isKPlex_subset {G : SimpleGraph V} {k : ℕ} {S T : Finset V}
    (hST : S ⊆ T) (hT : IsKPlex G k T) : IsKPlex G k S :=
  fun v hv ↦ le_trans (delta_mono hST v) (hT v (hST hv))

/-- A vertex set `S` is a $1$-plex if and only if it is a clique in `G` (`main.tex:163, 273`). -/
theorem isKPlex_one_iff_isClique (G : SimpleGraph V) (S : Finset V) :
    IsKPlex G 1 S ↔ G.IsClique (S : Set V) := by
  classical
  constructor
  · intro hS u hu v hv huv
    by_contra hadj
    have hsub : ({u, v} : Finset V) ⊆ S.filter (fun w ↦ ¬ G.Adj u w) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu, G.irrefl⟩
      · exact Finset.mem_filter.mpr ⟨hv, hadj⟩
    have hcard : 2 ≤ delta G S u := by
      rw [← deltaComp_eq_delta, deltaComp]
      have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      exact hpair ▸ Finset.card_le_card hsub
    have hle := hS u hu
    omega
  · intro hC v hv
    rw [← deltaComp_eq_delta, deltaComp]
    have hsub : S.filter (fun u ↦ ¬ G.Adj v u) ⊆ {v} := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_singleton]
      by_contra hne
      exact hu.2 (hC hv hu.1 (Ne.symm hne))
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Fundamental non-neighbor budget lemma (`main.tex:276`): if `S` and `A` are disjoint and
`S ∪ A` is a $k$-plex, then every `v ∈ S ∪ A` satisfies `delta G S v + delta G A v ≤ k`. -/
theorem isKPlex_union_delta_add_le {G : SimpleGraph V} {k : ℕ} {S A : Finset V} [DecidableEq V]
    (hdisj : Disjoint S A) (hP : IsKPlex G k (S ∪ A)) {v : V} (hv : v ∈ S ∪ A) :
    delta G S v + delta G A v ≤ k := by
  have hle := hP v hv
  rwa [delta_union_disjoint hdisj v] at hle

/-- Budget corollary of `isKPlex_union_delta_add_le` in terms of `deltaMinus`. -/
theorem isKPlex_union_delta_le_deltaMinus {G : SimpleGraph V} {k : ℕ} {S A : Finset V}
    [DecidableEq V] (hdisj : Disjoint S A) (hP : IsKPlex G k (S ∪ A)) {v : V}
    (hv : v ∈ S ∪ A) :
    delta G A v ≤ deltaMinus G k S v := by
  have h := isKPlex_union_delta_add_le hdisj hP hv
  rw [deltaMinus]
  omega

/-- Every $k$-plex `P` extending `S` in a finite graph has `P.card ≤ omegaK G k S`. -/
theorem card_le_omegaK [Finite V] {G : SimpleGraph V} {k : ℕ} {S P : Finset V}
    (hSP : S ⊆ P) (hP : IsKPlex G k P) :
    P.card ≤ omegaK G k S := by
  have hbdd : BddAbove { n : ℕ | ∃ Q : Finset V, S ⊆ Q ∧ IsKPlex G k Q ∧ Q.card = n } := by
    refine ⟨Nat.card V, ?_⟩
    rintro n ⟨Q, _, _, rfl⟩
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ Q
  exact le_csSup hbdd ⟨P, hSP, hP, rfl⟩

/-- If every $k$-plex `P` extending `S` has `P.card ≤ B`, then `omegaK G k S ≤ B`. -/
theorem omegaK_le_of_forall_card_le {G : SimpleGraph V} {k : ℕ} {S : Finset V} {B : ℕ}
    (hB : ∀ P : Finset V, S ⊆ P → IsKPlex G k P → P.card ≤ B) :
    omegaK G k S ≤ B := by
  refine csSup_le' ?_
  rintro n ⟨P, hSP, hP, rfl⟩
  exact hB P hSP hP

/-- When `S` is a $k$-plex in a finite graph, `omegaK G k S` is attained by some $k$-plex
extending `S`. -/
theorem exists_max_kPlex_eq_omegaK [Finite V] {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : IsKPlex G k S) :
    ∃ P : Finset V, S ⊆ P ∧ IsKPlex G k P ∧ P.card = omegaK G k S := by
  have hne : { n : ℕ | ∃ Q : Finset V, S ⊆ Q ∧ IsKPlex G k Q ∧ Q.card = n }.Nonempty :=
    ⟨S.card, S, Finset.Subset.refl S, hS, rfl⟩
  have hbdd : BddAbove { n : ℕ | ∃ Q : Finset V, S ⊆ Q ∧ IsKPlex G k Q ∧ Q.card = n } := by
    refine ⟨Nat.card V, ?_⟩
    rintro n ⟨Q, _, _, rfl⟩
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ Q
  exact Nat.sSup_mem hne hbdd

/-- When `S` and `I` are disjoint, `IsUpperBoundFor G k S I UB` is equivalent to every
extension `A ⊆ I` forming a $k$-plex `S ∪ A` having cardinality at most `UB`. -/
theorem isUpperBoundFor_iff_union {G : SimpleGraph V} {k : ℕ} {S I : Finset V} [DecidableEq V]
    {UB : ℕ} (hdisj : Disjoint S I) :
    IsUpperBoundFor G k S I UB ↔
      ∀ A : Finset V, A ⊆ I → IsKPlex G k (S ∪ A) → A.card ≤ UB := by
  constructor
  · intro hUB A hA hP
    have hcov : ∀ v ∈ S ∪ A, v ∈ S ∨ v ∈ I := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvS | hvA
      · exact Or.inl hvS
      · exact Or.inr (hA hvA)
    have hle := hUB (S ∪ A) Finset.subset_union_left hcov hP
    rw [Finset.card_union_of_disjoint (hdisj.mono_right hA)] at hle
    omega
  · intro hA P hSP hcov hP
    have hsub : P \ S ⊆ I := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      exact (hcov v hv.1).resolve_left hv.2
    have hEq : S ∪ (P \ S) = P := Finset.union_sdiff_of_subset hSP
    have hcard : (P \ S).card ≤ UB := hA (P \ S) hsub (hEq.symm ▸ hP)
    calc
      P.card = (S ∪ (P \ S)).card := by rw [hEq]
      _ = S.card + (P \ S).card := Finset.card_union_of_disjoint Finset.disjoint_sdiff
      _ ≤ S.card + UB := Nat.add_le_add_left hcard S.card

/-- The empty candidate subset provides at most `0` vertices. -/
@[simp]
theorem isUpperBoundFor_empty (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    IsUpperBoundFor G k S ∅ 0 := by
  intro P hSP hcov _
  have hPS : P ⊆ S := by
    intro v hv
    rcases hcov v hv with hvS | hvE
    · exact hvS
    · simp at hvE
  simpa using Finset.card_le_card hPS

/-- `I.card` is always a valid upper bound on the number of vertices `I` can provide. -/
theorem isUpperBoundFor_card (G : SimpleGraph V) (k : ℕ) (S I : Finset V) :
    IsUpperBoundFor G k S I I.card := by
  classical
  intro P _ hcov _
  have hsub : P ⊆ S ∪ I := fun v hv ↦ Finset.mem_union.mpr (hcov v hv)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le S I)

/-- Relaxing an upper bound preserves validity. -/
theorem isUpperBoundFor_mono_ub {G : SimpleGraph V} {k : ℕ} {S I : Finset V} {UB₁ UB₂ : ℕ}
    (h : IsUpperBoundFor G k S I UB₁) (hle : UB₁ ≤ UB₂) :
    IsUpperBoundFor G k S I UB₂ :=
  fun P hSP hcov hP ↦ le_trans (h P hSP hcov hP) (Nat.add_le_add_left hle S.card)

/-- Restricting the subset `I` preserves an upper bound. -/
theorem isUpperBoundFor_subset {G : SimpleGraph V} {k : ℕ} {S I₁ I₂ : Finset V} {UB : ℕ}
    (h : IsUpperBoundFor G k S I₂ UB) (hsub : I₁ ⊆ I₂) :
    IsUpperBoundFor G k S I₁ UB :=
  fun P hSP hcov hP ↦ h P hSP (fun v hv ↦ (hcov v hv).imp_right (fun hi ↦ hsub hi)) hP

/-- Subadditivity of upper bounds under union: if `I₁` provides at most `UB₁` vertices and
`I₂` provides at most `UB₂` vertices for `S`, then `I₁ ∪ I₂` provides at most `UB₁ + UB₂`
vertices for `S`. -/
theorem isUpperBoundFor_union {G : SimpleGraph V} {k : ℕ} {S I₁ I₂ : Finset V} [DecidableEq V]
    {UB₁ UB₂ : ℕ} (h₁ : IsUpperBoundFor G k S I₁ UB₁) (h₂ : IsUpperBoundFor G k S I₂ UB₂) :
    IsUpperBoundFor G k S (I₁ ∪ I₂) (UB₁ + UB₂) := by
  intro P hSP hcov hP
  let A := P \ S
  have hA1_card : (A ∩ I₁).card ≤ UB₁ := by
    have hP1 : IsKPlex G k (S ∪ (A ∩ I₁)) := by
      refine isKPlex_subset ?_ hP
      exact Finset.union_subset hSP (Finset.Subset.trans Finset.inter_subset_left
        Finset.sdiff_subset)
    have hcov1 : ∀ v ∈ S ∪ (A ∩ I₁), v ∈ S ∨ v ∈ I₁ := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvS | hvI
      · exact Or.inl hvS
      · exact Or.inr (Finset.mem_inter.mp hvI).2
    have hle := h₁ (S ∪ (A ∩ I₁)) Finset.subset_union_left hcov1 hP1
    have hdisj : Disjoint S (A ∩ I₁) :=
      Finset.disjoint_sdiff.mono_right Finset.inter_subset_left
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  have hA2_card : (A ∩ I₂).card ≤ UB₂ := by
    have hP2 : IsKPlex G k (S ∪ (A ∩ I₂)) := by
      refine isKPlex_subset ?_ hP
      exact Finset.union_subset hSP (Finset.Subset.trans Finset.inter_subset_left
        Finset.sdiff_subset)
    have hcov2 : ∀ v ∈ S ∪ (A ∩ I₂), v ∈ S ∨ v ∈ I₂ := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvS | hvI
      · exact Or.inl hvS
      · exact Or.inr (Finset.mem_inter.mp hvI).2
    have hle := h₂ (S ∪ (A ∩ I₂)) Finset.subset_union_left hcov2 hP2
    have hdisj : Disjoint S (A ∩ I₂) :=
      Finset.disjoint_sdiff.mono_right Finset.inter_subset_left
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  have hAcov : A ⊆ (A ∩ I₁) ∪ (A ∩ I₂) := by
    intro v hv
    have hvP : v ∈ P := (Finset.mem_sdiff.mp hv).1
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    rcases Finset.mem_union.mp ((hcov v hvP).resolve_left hvS) with hv1 | hv2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hv1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hv2⟩)
  have hAcard : A.card ≤ UB₁ + UB₂ := calc
    A.card ≤ ((A ∩ I₁) ∪ (A ∩ I₂)).card := Finset.card_le_card hAcov
    _ ≤ (A ∩ I₁).card + (A ∩ I₂).card := Finset.card_union_le _ _
    _ ≤ UB₁ + UB₂ := Nat.add_le_add hA1_card hA2_card
  have hEq : S ∪ A = P := Finset.union_sdiff_of_subset hSP
  calc
    P.card = (S ∪ A).card := by rw [hEq]
    _ = S.card + A.card := Finset.card_union_of_disjoint Finset.disjoint_sdiff
    _ ≤ S.card + (UB₁ + UB₂) := Nat.add_le_add_left hAcard S.card

/-- Subadditivity of upper bounds over any finite indexed cover of `C`. -/
theorem isUpperBoundFor_biUnion {ι : Type*} {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    [DecidableEq V] (J : Finset ι) (f : ι → Finset V) (ub : ι → ℕ)
    (hf : ∀ i ∈ J, IsUpperBoundFor G k S (f i) (ub i)) :
    IsUpperBoundFor G k S (J.biUnion f) (∑ i ∈ J, ub i) := by
  classical
  induction J using Finset.induction with
  | empty =>
    simp
  | insert a J ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact isUpperBoundFor_union (hf a (Finset.mem_insert_self a J))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- In any finite graph, the complement `Sᶜ` is a valid candidate set for `S`. -/
theorem isValidCandidateSet_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    IsValidCandidateSet G k S Sᶜ := by
  refine ⟨disjoint_compl_right, ?_⟩
  intro P _ _ v _
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · exact Or.inr (Finset.mem_compl.mpr hv)

/-- Converting an upper bound on a valid candidate set `C` into a bound on any $k$-plex
extending `S`. -/
theorem card_le_of_isUpperBoundFor {G : SimpleGraph V} {k : ℕ} {S C : Finset V} {UB : ℕ}
    (hC : IsValidCandidateSet G k S C) (hUB : IsUpperBoundFor G k S C UB)
    {P : Finset V} (hSP : S ⊆ P) (hP : IsKPlex G k P) :
    P.card ≤ S.card + UB :=
  hUB P hSP (hC.2 P hSP hP) hP

/-- Converting an upper bound on a valid candidate set `C` into a bound on `omegaK G k S`. -/
theorem omegaK_le_of_isUpperBoundFor {G : SimpleGraph V} {k : ℕ} {S C : Finset V} {UB : ℕ}
    (hC : IsValidCandidateSet G k S C) (hUB : IsUpperBoundFor G k S C UB) :
    omegaK G k S ≤ S.card + UB :=
  omegaK_le_of_forall_card_le fun _ hSP hP ↦ card_le_of_isUpperBoundFor hC hUB hSP hP

/-- Soundness of branch-and-bound pruning (`main.tex:302`): if `S.card + UB ≤ lb`, then no
$k$-plex extending `S` has size strictly exceeding `lb`. -/
theorem bnb_prune_of_upperBound {G : SimpleGraph V} {k : ℕ} {S C : Finset V} {UB lb : ℕ}
    (hC : IsValidCandidateSet G k S C) (hUB : IsUpperBoundFor G k S C UB)
    (hprune : S.card + UB ≤ lb) {P : Finset V} (hSP : S ⊆ P) (hP : IsKPlex G k P) :
    P.card ≤ lb :=
  le_trans (card_le_of_isUpperBoundFor hC hUB hSP hP) hprune

/-- Baseline Graph Color Bound (GCB) for a single independent set (`main.tex:194, 306`):
an independent set `I` disjoint from `S` can provide at most `min I.card k` vertices for `S`. -/
theorem isUpperBoundFor_gcb {G : SimpleGraph V} {k : ℕ} {S I : Finset V}
    (hdisj : Disjoint S I) (hind : G.IsIndepSet (I : Set V)) :
    IsUpperBoundFor G k S I (min I.card k) := by
  classical
  rw [isUpperBoundFor_iff_union hdisj]
  intro A hA hP
  refine le_min (Finset.card_le_card hA) ?_
  by_cases hne : A.Nonempty
  · rcases hne with ⟨v, hv⟩
    have hno : ∀ u ∈ A, ¬ G.Adj v u := by
      intro u hu hadj
      have hneuv : v ≠ u := G.ne_of_adj hadj
      exact hind (hA hv) (hA hu) hneuv hadj
    have hdelta : delta G A v = A.card := delta_eq_card_of_forall_not_adj hno
    have hle := isKPlex_union_delta_le_deltaMinus (hdisj.mono_right hA) hP
      (Finset.mem_union_right S hv)
    exact le_trans (hdelta ▸ hle) (deltaMinus_le_k G k S v)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Baseline Graph Color Bound (GCB) over any proper vertex coloring of `G[C]`
(`main.tex:314`): if `c` properly colors the induced subgraph `G[C]` using colors in `α`,
then `∑ a, min |colorClass a| k` is an upper bound on the vertices `C` can provide for `S`. -/
theorem gcb_coloring_upperBound {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {k : ℕ} {S C : Finset V} (hdisj : Disjoint S C)
    (c : (G.induce (C : Set V)).Coloring α) :
    IsUpperBoundFor G k S C
      (∑ a : α, min (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).card k) := by
  classical
  let cls : α → Finset V := fun a ↦
    (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hcov : Finset.univ.biUnion cls = C := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_map,
      Finset.mem_filter, Finset.mem_attach, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨x, hx⟩, _, rfl⟩
      exact hx
    · intro hv
      exact ⟨c ⟨v, hv⟩, ⟨v, hv⟩, rfl, rfl⟩
  have hcard : ∀ a : α, (cls a).card = (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).card := by
    intro a
    exact Finset.card_map _
  have hbound : ∀ a ∈ (Finset.univ : Finset α),
      IsUpperBoundFor G k S (cls a)
        (min (C.attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = a)).card k) := by
    intro a _
    rw [← hcard a]
    have hsub : cls a ⊆ C := by
      intro v hv
      simp only [cls, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
        Function.Embedding.coeFn_mk, true_and] at hv
      rcases hv with ⟨⟨x, hx⟩, _, rfl⟩
      exact hx
    have hind : G.IsIndepSet (cls a : Set V) := by
      intro u hu v hv _ hadj
      simp only [Finset.mem_coe, cls, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
        Function.Embedding.coeFn_mk, true_and] at hu hv
      rcases hu with ⟨⟨u', hu'⟩, hcu, rfl⟩
      rcases hv with ⟨⟨v', hv'⟩, hcv, rfl⟩
      exact c.valid (show (G.induce (C : Set V)).Adj ⟨u', hu'⟩ ⟨v', hv'⟩ from hadj)
        (hcu.trans hcv.symm)
    exact isUpperBoundFor_gcb (hdisj.mono_right hsub) hind
  have hres := isUpperBoundFor_biUnion Finset.univ cls _ hbound
  rwa [hcov] at hres

end Papers.arxiv_2301_07300

end
