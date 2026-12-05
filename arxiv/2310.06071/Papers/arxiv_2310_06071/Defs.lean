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

public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import PaperLib.Combinatorics.SimpleGraph.DoublyMetric.Basic
public import PaperLib.Combinatorics.SimpleGraph.DoublyMetric.DimensionClassifications
public import PaperLib.Combinatorics.SimpleGraph.DoublyMetric.MaximalNeighbor
public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Hitting-Set Invariants, Extremal Differences, and Benchmark Graphs (arXiv:2310.06071)

Foundational definitions and benchmark graph properties for the formalization of
Jozef Kratica, Vera Kovačević-Vujčić, and Mirjana Čangalović, *"A new lower bound for doubly
metric dimension and related extremal differences"* (`arXiv:2310.06071`):

1. **Closer-set complements and edge hitting sets**:
   `complCloserSet`, `ltCloserFamily`, `leCloserFamily`, `IsLtHittingSet`, `mhsLt`,
   `IsLeHittingSet`, and `mhsLe`, together with bridges to `Set.IsHittingSet`,
   membership/distance characterizations, monotonicity, optimal finite hitting-set existence,
   graph-isomorphism invariance, and the inequality `mhsLe G ≤ mhsLt G` on finite graphs.
2. **Extremal differences (`extDiff`)**:
   the maximum difference `(ξ₁ G : ℤ) - (ξ₂ G : ℤ)` over all connected graphs `G` on `Fin n`,
   together with finiteness-based boundedness (`bddAbove_extDiff_set`), isomorphism transport
   (`le_extDiff_of_connected_card_eq`), upper bounds (`extDiff_le`), and sharp equality lemmas
   (`extDiff_eq_of_bounds`, `extDiff_eq_of_bounds_iso`).
3. **Star graph distances and the benchmark tree `primeTree n` ($T'_n$)**:
   exact distances and closer-set identities on `SimpleGraph.starGraph`, the definition and
   decidability of `primeTree n`, proofs that `primeTree n` is a tree (`isTree_primeTree`), its
   leaf characterization and leaf count (`card_leaves_primeTree`), and its doubly metric dimension
   (`doublyMetricDim_primeTree`).
4. **Non-vacuity and concrete witnesses**:
   explicit evaluations and separating witnesses on `pathGraph 3`, `⊤ : SimpleGraph (Fin 3)`,
   `primeTree 8`, and `primeTree 9`.

## Main declarations

* `Papers.arxiv_2310_06071.complCloserSet`, `Papers.arxiv_2310_06071.ltCloserFamily`,
  `Papers.arxiv_2310_06071.leCloserFamily`, `Papers.arxiv_2310_06071.IsLtHittingSet`,
  `Papers.arxiv_2310_06071.mhsLt`, `Papers.arxiv_2310_06071.IsLeHittingSet`,
  `Papers.arxiv_2310_06071.mhsLe`, `Papers.arxiv_2310_06071.mhsLe_le_mhsLt`.
* `Papers.arxiv_2310_06071.extDiff`, `Papers.arxiv_2310_06071.le_extDiff_of_connected`,
  `Papers.arxiv_2310_06071.le_extDiff_of_connected_card_eq`,
  `Papers.arxiv_2310_06071.extDiff_eq_of_bounds`.
* `Papers.arxiv_2310_06071.primeTree`, `Papers.arxiv_2310_06071.isTree_primeTree`,
  `Papers.arxiv_2310_06071.card_leaves_primeTree`,
  `Papers.arxiv_2310_06071.doublyMetricDim_primeTree`.

## Source correspondence

Corresponds to `paper.tex`:
* `\label{wset}`: `complCloserSet`, `complCloserSet_eq_compl_closerSet`,
  `closerSet_subset_complCloserSet_swap`, `complCloserSet_union_swap`.
* `\label{hs1}` and `\label{hsl}`: `Set.IsHittingSet`, `ltCloserFamily`, `IsLtHittingSet`,
  `isLtHittingSet_iff_isHittingSet`, `sUnion_ltCloserFamily_of_connected`, `mhsLt`.
* `\label{hsle}`: `leCloserFamily`, `IsLeHittingSet`, `isLeHittingSet_iff_isHittingSet`,
  `sUnion_leCloserFamily_of_exists_adj`, `mhsLe`.
* `\label{dif1}`: `extDiff`.
* Section 3 (`\label{dedge}`, Figure 1 `\label{ston}`): `primeTree`, `isTree_primeTree`,
  `card_leaves_primeTree`, `doublyMetricDim_primeTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_06071

open SimpleGraph

/-! ### 1. Closer-Set Complements and Edge Hitting Sets -/

section CloserSetComplements

variable {V W : Type*}

/-- The complement $\overline{W_{uv}} = \{w \in V \mid \mathrm{edist}_G(w, v) \le
\mathrm{edist}_G(w, u)\}$ of the closer vertex set `G.closerSet u v`. -/
def complCloserSet (G : SimpleGraph V) (u v : V) : Set V :=
  {w : V | G.edist w v ≤ G.edist w u}

/-- Definitional expansion of `complCloserSet`. -/
theorem complCloserSet_def (G : SimpleGraph V) (u v : V) :
    complCloserSet G u v = {w : V | G.edist w v ≤ G.edist w u} := rfl

/-- A vertex `w` belongs to `complCloserSet G u v` iff `G.edist w v ≤ G.edist w u`. -/
@[simp, grind =]
theorem mem_complCloserSet {G : SimpleGraph V} {u v w : V} :
    w ∈ complCloserSet G u v ↔ G.edist w v ≤ G.edist w u := .rfl

/-- `complCloserSet G u v` is the set complement of `G.closerSet u v`. -/
theorem complCloserSet_eq_compl_closerSet (G : SimpleGraph V) (u v : V) :
    complCloserSet G u v = (G.closerSet u v)ᶜ := by
  ext w
  simp [SimpleGraph.mem_closerSet]

/-- On a connected graph `G`, `w ∈ complCloserSet G u v` iff `G.dist w v ≤ G.dist w u`. -/
theorem Connected.mem_complCloserSet_iff {G : SimpleGraph V} (hG : G.Connected) {u v w : V} :
    w ∈ complCloserSet G u v ↔ G.dist w v ≤ G.dist w u := by
  rw [mem_complCloserSet, ← (hG w v).coe_dist_eq_edist, ← (hG w u).coe_dist_eq_edist,
    Nat.cast_le]

/-- Every vertex strictly closer to `v` than to `u` lies in `complCloserSet G u v`. -/
theorem closerSet_subset_complCloserSet_swap (G : SimpleGraph V) (u v : V) :
    G.closerSet v u ⊆ complCloserSet G u v := fun _ hw ↦
  le_of_lt (SimpleGraph.mem_closerSet.mp hw)

/-- The union of `complCloserSet G u v` and `complCloserSet G v u` is all of `V`. -/
theorem complCloserSet_union_swap (G : SimpleGraph V) (u v : V) :
    complCloserSet G u v ∪ complCloserSet G v u = Set.univ := by
  ext w
  simp [le_total]

/-- Pulling back `complCloserSet H (φ u) (φ v)` along `φ : G ≃g H` gives `complCloserSet G u v`. -/
theorem Iso.preimage_complCloserSet {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) :
    φ ⁻¹' complCloserSet H (φ u) (φ v) = complCloserSet G u v := by
  ext w
  simp [φ.edist_eq]

/-- Graph isomorphisms map `complCloserSet G u v` onto `complCloserSet H (φ u) (φ v)`. -/
theorem Iso.complCloserSet_map {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) :
    φ '' complCloserSet G u v = complCloserSet H (φ u) (φ v) := by
  rw [← Iso.preimage_complCloserSet φ u v]
  exact φ.toEquiv.image_preimage _

end CloserSetComplements

section HittingSets

variable {V W : Type*}

/-- A subset `H : Set V` is a strict closer-set hitting set of `G` if for every ordered adjacent
pair `(u, v)` in `G`, `H` meets `G.closerSet u v`. Since `G.Adj` is symmetric, this hits both
`G.closerSet u v` and `G.closerSet v u` for every edge of `G`. -/
def IsLtHittingSet (G : SimpleGraph V) (H : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, w ∈ G.closerSet u v

/-- Definitional expansion of `IsLtHittingSet`. -/
theorem isLtHittingSet_def (G : SimpleGraph V) (H : Set V) :
    IsLtHittingSet G H ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, w ∈ G.closerSet u v := Iff.rfl

/-- Logical characterization of `IsLtHittingSet`. -/
@[simp, grind =]
theorem isLtHittingSet_iff (G : SimpleGraph V) (H : Set V) :
    IsLtHittingSet G H ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, w ∈ G.closerSet u v := Iff.rfl

/-- Any superset of a strict closer-set hitting set is again a strict closer-set hitting set. -/
theorem IsLtHittingSet.mono {G : SimpleGraph V} {H K : Set V} (hHK : H ⊆ K)
    (hH : IsLtHittingSet G H) : IsLtHittingSet G K := fun _ _ hadj ↦
  let ⟨w, hwH, hw⟩ := hH hadj
  ⟨w, hHK hwH, hw⟩

/-- The full vertex set `Set.univ` is always a strict closer-set hitting set. -/
theorem isLtHittingSet_univ (G : SimpleGraph V) : IsLtHittingSet G (Set.univ : Set V) :=
  fun u _ hadj ↦ ⟨u, Set.mem_univ u, self_mem_closerSet_of_ne hadj.ne⟩

/-- On a connected graph, `IsLtHittingSet` reduces to natural-number graph distance. -/
theorem Connected.isLtHittingSet_iff_dist {G : SimpleGraph V} (hG : G.Connected) (H : Set V) :
    IsLtHittingSet G H ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, G.dist w u < G.dist w v := by
  simp only [isLtHittingSet_iff, hG.mem_closerSet_iff]

/-- Graph isomorphisms preserve strict closer-set hitting sets. -/
theorem Iso.isLtHittingSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S : Set V} :
    IsLtHittingSet H (φ '' S) ↔ IsLtHittingSet G S := by
  refine ⟨fun h u v hadj ↦ ?_, fun h u' v' hadj' ↦ ?_⟩
  · obtain ⟨w', ⟨w, hwS, rfl⟩, hw⟩ := h (φ.map_adj_iff.mpr hadj)
    rw [SimpleGraph.mem_closerSet, φ.edist_eq, φ.edist_eq] at hw
    exact ⟨w, hwS, hw⟩
  · have hadj : G.Adj (φ.symm u') (φ.symm v') := φ.symm.map_adj_iff.mpr hadj'
    obtain ⟨w, hwS, hw⟩ := h hadj
    refine ⟨φ w, Set.mem_image_of_mem φ hwS, ?_⟩
    rw [SimpleGraph.mem_closerSet, ← φ.apply_symm_apply u', ← φ.apply_symm_apply v',
      φ.edist_eq, φ.edist_eq]
    exact hw

/-- No singleton set is a strict closer-set hitting set of a graph with an edge. -/
theorem not_isLtHittingSet_singleton_of_adj {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (x : V) : ¬ IsLtHittingSet G ({x} : Set V) := by
  intro h
  obtain ⟨w₁, hw₁, h1⟩ := h hadj
  obtain ⟨w₂, hw₂, h2⟩ := h hadj.symm
  rw [Set.mem_singleton_iff] at hw₁ hw₂
  subst hw₁ hw₂
  exact Set.disjoint_left.mp (G.disjoint_closerSet_symm u v) h1 h2

/-- The strict hitting-set invariant `mhsLt G` ($mhs_<(G)$): minimum cardinality of a finite
strict closer-set hitting set of `G`. -/
noncomputable def mhsLt (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : Finset V, H.card = k ∧ IsLtHittingSet G (H : Set V)}

/-- Definitional expansion of `mhsLt`. -/
theorem mhsLt_def (G : SimpleGraph V) :
    mhsLt G = sInf {k : ℕ | ∃ H : Finset V, H.card = k ∧ IsLtHittingSet G (H : Set V)} := rfl

/-- Every finite graph admits a finite strict closer-set hitting set of size `mhsLt G`. -/
theorem exists_finset_card_eq_mhsLt [Finite V] (G : SimpleGraph V) :
    ∃ H : Finset V, H.card = mhsLt G ∧ IsLtHittingSet G (H : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ H : Finset V, H.card = k ∧ IsLtHittingSet G (H : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using isLtHittingSet_univ G⟩

/-- Any finite strict closer-set hitting set `H` gives `mhsLt G ≤ H.card`. -/
theorem mhsLt_le_of_isLtHittingSet {G : SimpleGraph V} {H : Finset V}
    (hH : IsLtHittingSet G (H : Set V)) : mhsLt G ≤ H.card :=
  Nat.sInf_le ⟨H, rfl, hH⟩

/-- On a finite vertex type, `mhsLt G ≤ Fintype.card V`. -/
theorem mhsLt_le_card [Fintype V] (G : SimpleGraph V) : mhsLt G ≤ Fintype.card V :=
  (mhsLt_le_of_isLtHittingSet (H := Finset.univ)
    (by simpa using isLtHittingSet_univ G)).trans_eq Finset.card_univ

/-- Graph isomorphisms preserve `mhsLt`. -/
theorem Iso.mhsLt_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    mhsLt G = mhsLt H := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image φ, Finset.card_image_of_injective S φ.injective,
      by rw [Finset.coe_image]; exact (Iso.isLtHittingSet_iff φ).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image φ.symm, Finset.card_image_of_injective T φ.symm.injective,
      by rw [Finset.coe_image]; exact (Iso.isLtHittingSet_iff φ.symm).mpr hT⟩

/-- A subset `H : Set V` is a non-strict closer-set-complement hitting set of `G` if for every
ordered adjacent pair `(u, v)` in `G`, `H` meets `complCloserSet G u v`. -/
def IsLeHittingSet (G : SimpleGraph V) (H : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, w ∈ complCloserSet G u v

/-- Definitional expansion of `IsLeHittingSet`. -/
theorem isLeHittingSet_def (G : SimpleGraph V) (H : Set V) :
    IsLeHittingSet G H ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, w ∈ complCloserSet G u v := Iff.rfl

/-- Logical characterization of `IsLeHittingSet`. -/
@[simp, grind =]
theorem isLeHittingSet_iff (G : SimpleGraph V) (H : Set V) :
    IsLeHittingSet G H ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, w ∈ complCloserSet G u v := Iff.rfl

/-- Any superset of a non-strict hitting set is again a non-strict hitting set. -/
theorem IsLeHittingSet.mono {G : SimpleGraph V} {H K : Set V} (hHK : H ⊆ K)
    (hH : IsLeHittingSet G H) : IsLeHittingSet G K := fun _ _ hadj ↦
  let ⟨w, hwH, hw⟩ := hH hadj
  ⟨w, hHK hwH, hw⟩

/-- The full vertex set `Set.univ` is always a non-strict hitting set. -/
theorem isLeHittingSet_univ (G : SimpleGraph V) : IsLeHittingSet G (Set.univ : Set V) :=
  fun _ v _ ↦ ⟨v, Set.mem_univ v, by simp⟩

/-- On a connected graph, `IsLeHittingSet` reduces to natural-number graph distance. -/
theorem Connected.isLeHittingSet_iff_dist {G : SimpleGraph V} (hG : G.Connected) (H : Set V) :
    IsLeHittingSet G H ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w ∈ H, G.dist w v ≤ G.dist w u := by
  simp only [isLeHittingSet_iff, Connected.mem_complCloserSet_iff hG]

/-- Graph isomorphisms preserve non-strict hitting sets. -/
theorem Iso.isLeHittingSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S : Set V} :
    IsLeHittingSet H (φ '' S) ↔ IsLeHittingSet G S := by
  refine ⟨fun h u v hadj ↦ ?_, fun h u' v' hadj' ↦ ?_⟩
  · obtain ⟨w', ⟨w, hwS, rfl⟩, hw⟩ := h (φ.map_adj_iff.mpr hadj)
    rw [mem_complCloserSet, φ.edist_eq, φ.edist_eq] at hw
    exact ⟨w, hwS, hw⟩
  · have hadj : G.Adj (φ.symm u') (φ.symm v') := φ.symm.map_adj_iff.mpr hadj'
    obtain ⟨w, hwS, hw⟩ := h hadj
    refine ⟨φ w, Set.mem_image_of_mem φ hwS, ?_⟩
    rw [mem_complCloserSet, ← φ.apply_symm_apply u', ← φ.apply_symm_apply v',
      φ.edist_eq, φ.edist_eq]
    exact hw

/-- Every strict closer-set hitting set is a non-strict hitting set. -/
theorem IsLtHittingSet.isLeHittingSet {G : SimpleGraph V} {H : Set V}
    (hH : IsLtHittingSet G H) : IsLeHittingSet G H := fun u v hadj ↦
  let ⟨w, hwH, hw⟩ := hH hadj.symm
  ⟨w, hwH, closerSet_subset_complCloserSet_swap G u v hw⟩

/-- If `x` has an adjacent neighbor `y`, then `{x}` cannot be a non-strict hitting set. -/
theorem not_isLeHittingSet_singleton_of_adj {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) : ¬ IsLeHittingSet G ({x} : Set V) := by
  intro h
  obtain ⟨w, hw, hw_mem⟩ := h hadj
  rw [Set.mem_singleton_iff.mp hw, mem_complCloserSet, edist_self] at hw_mem
  exact (edist_pos_of_ne hadj.ne).not_ge hw_mem

/-- The non-strict hitting-set invariant `mhsLe G` ($mhs_{\le}(G)$): minimum cardinality of a
finite non-strict closer-set-complement hitting set of `G`. -/
noncomputable def mhsLe (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : Finset V, H.card = k ∧ IsLeHittingSet G (H : Set V)}

/-- Definitional expansion of `mhsLe`. -/
theorem mhsLe_def (G : SimpleGraph V) :
    mhsLe G = sInf {k : ℕ | ∃ H : Finset V, H.card = k ∧ IsLeHittingSet G (H : Set V)} := rfl

/-- Every finite graph admits a finite non-strict hitting set of size `mhsLe G`. -/
theorem exists_finset_card_eq_mhsLe [Finite V] (G : SimpleGraph V) :
    ∃ H : Finset V, H.card = mhsLe G ∧ IsLeHittingSet G (H : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ H : Finset V, H.card = k ∧ IsLeHittingSet G (H : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using isLeHittingSet_univ G⟩

/-- Any finite non-strict hitting set `H` gives `mhsLe G ≤ H.card`. -/
theorem mhsLe_le_of_isLeHittingSet {G : SimpleGraph V} {H : Finset V}
    (hH : IsLeHittingSet G (H : Set V)) : mhsLe G ≤ H.card :=
  Nat.sInf_le ⟨H, rfl, hH⟩

/-- On a finite vertex type, `mhsLe G ≤ Fintype.card V`. -/
theorem mhsLe_le_card [Fintype V] (G : SimpleGraph V) : mhsLe G ≤ Fintype.card V :=
  (mhsLe_le_of_isLeHittingSet (H := Finset.univ)
    (by simpa using isLeHittingSet_univ G)).trans_eq Finset.card_univ

/-- Graph isomorphisms preserve `mhsLe`. -/
theorem Iso.mhsLe_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    mhsLe G = mhsLe H := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image φ, Finset.card_image_of_injective S φ.injective,
      by rw [Finset.coe_image]; exact (Iso.isLeHittingSet_iff φ).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image φ.symm, Finset.card_image_of_injective T φ.symm.injective,
      by rw [Finset.coe_image]; exact (Iso.isLeHittingSet_iff φ.symm).mpr hT⟩

/-- On any finite graph `G`, `mhsLe G ≤ mhsLt G`. -/
theorem mhsLe_le_mhsLt [Finite V] (G : SimpleGraph V) : mhsLe G ≤ mhsLt G := by
  obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLt G
  exact (mhsLe_le_of_isLeHittingSet hH.isLeHittingSet).trans_eq hcard

/-- The family of strict closer sets `{G.closerSet u v | G.Adj u v}` defining `mhsLt G`. -/
def ltCloserFamily (G : SimpleGraph V) : Set (Set V) :=
  {S : Set V | ∃ u v : V, G.Adj u v ∧ S = G.closerSet u v}

/-- Definitional expansion of `ltCloserFamily`. -/
theorem ltCloserFamily_def (G : SimpleGraph V) :
    ltCloserFamily G = {S : Set V | ∃ u v : V, G.Adj u v ∧ S = G.closerSet u v} := rfl

/-- Membership characterization for `ltCloserFamily`. -/
@[simp, grind =]
theorem mem_ltCloserFamily {G : SimpleGraph V} {S : Set V} :
    S ∈ ltCloserFamily G ↔ ∃ u v : V, G.Adj u v ∧ S = G.closerSet u v := Iff.rfl

/-- The family of complementary closer sets `{complCloserSet G u v | G.Adj u v}` defining
`mhsLe G`. -/
def leCloserFamily (G : SimpleGraph V) : Set (Set V) :=
  {S : Set V | ∃ u v : V, G.Adj u v ∧ S = complCloserSet G u v}

/-- Definitional expansion of `leCloserFamily`. -/
theorem leCloserFamily_def (G : SimpleGraph V) :
    leCloserFamily G = {S : Set V | ∃ u v : V, G.Adj u v ∧ S = complCloserSet G u v} := rfl

/-- Membership characterization for `leCloserFamily`. -/
@[simp, grind =]
theorem mem_leCloserFamily {G : SimpleGraph V} {S : Set V} :
    S ∈ leCloserFamily G ↔ ∃ u v : V, G.Adj u v ∧ S = complCloserSet G u v := Iff.rfl

/-- `IsLtHittingSet G H` coincides with `Set.IsHittingSet (ltCloserFamily G) H`. -/
theorem isLtHittingSet_iff_isHittingSet (G : SimpleGraph V) (H : Set V) :
    IsLtHittingSet G H ↔ Set.IsHittingSet (ltCloserFamily G) H := by
  rw [isLtHittingSet_iff, Set.isHittingSet_iff]
  constructor
  · rintro h A ⟨u, v, hadj, rfl⟩
    obtain ⟨w, hwH, hwA⟩ := h hadj
    exact ⟨w, hwA, hwH⟩
  · intro h u v hadj
    obtain ⟨w, hwA, hwH⟩ := h (G.closerSet u v) ⟨u, v, hadj, rfl⟩
    exact ⟨w, hwH, hwA⟩

/-- `IsLeHittingSet G H` coincides with `Set.IsHittingSet (leCloserFamily G) H`. -/
theorem isLeHittingSet_iff_isHittingSet (G : SimpleGraph V) (H : Set V) :
    IsLeHittingSet G H ↔ Set.IsHittingSet (leCloserFamily G) H := by
  rw [isLeHittingSet_iff, Set.isHittingSet_iff]
  constructor
  · rintro h A ⟨u, v, hadj, rfl⟩
    obtain ⟨w, hwH, hwA⟩ := h hadj
    exact ⟨w, hwA, hwH⟩
  · intro h u v hadj
    obtain ⟨w, hwA, hwH⟩ := h (complCloserSet G u v) ⟨u, v, hadj, rfl⟩
    exact ⟨w, hwH, hwA⟩

/-- For any connected nontrivial graph `G`, `ltCloserFamily G` covers `Set.univ`. -/
theorem sUnion_ltCloserFamily_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : ⋃₀ ltCloserFamily G = Set.univ := by
  ext w
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨u, hu⟩ := exists_ne w
  obtain ⟨p⟩ := hG w u
  have hadj : G.Adj w p.snd := p.adj_snd (Walk.not_nil_of_ne hu.symm)
  exact ⟨G.closerSet w p.snd, ⟨w, p.snd, hadj, rfl⟩, G.self_mem_closerSet_of_ne hadj.ne⟩

/-- Whenever `G` has at least one edge, `leCloserFamily G` covers `Set.univ`. -/
theorem sUnion_leCloserFamily_of_exists_adj {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) : ⋃₀ leCloserFamily G = Set.univ := by
  ext w
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨u, v, huv⟩ := hadj
  have hmem : w ∈ complCloserSet G u v ∪ complCloserSet G v u := by
    rw [complCloserSet_union_swap]
    exact Set.mem_univ w
  rcases hmem with h | h
  · exact ⟨complCloserSet G u v, ⟨u, v, huv, rfl⟩, h⟩
  · exact ⟨complCloserSet G v u, ⟨v, u, huv.symm, rfl⟩, h⟩

end HittingSets

/-! ### 2. Extremal Differences -/

section ExtremalDifference

/-- The extremal difference $(\xi_1 - \xi_2)(n)$ of two graph invariants `ξ₁` and `ξ₂`, defined as
the supremum of `(ξ₁ G : ℤ) - (ξ₂ G : ℤ)` over all connected simple graphs `G` on `Fin n`. -/
noncomputable def extDiff (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) (n : ℕ) : ℤ :=
  sSup {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d}

/-- Definitional expansion of `extDiff`. -/
theorem extDiff_def (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) (n : ℕ) :
    extDiff ξ₁ ξ₂ n =
      sSup {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d} := rfl

private lemma finite_simpleGraph_fin (n : ℕ) : Finite (SimpleGraph (Fin n)) := by
  classical
  exact Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun G₁ G₂ h ↦
    SimpleGraph.ext h

/-- The set of differences over connected graphs on `Fin n` is always bounded above. -/
theorem bddAbove_extDiff_set (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) (n : ℕ) :
    BddAbove {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d} := by
  have : Finite (SimpleGraph (Fin n)) := finite_simpleGraph_fin n
  have hsub : {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d} ⊆
      Set.range (fun G : SimpleGraph (Fin n) ↦ (ξ₁ G : ℤ) - (ξ₂ G : ℤ)) := by
    rintro d ⟨G, _, rfl⟩
    exact ⟨G, rfl⟩
  exact (Set.finite_range _).bddAbove.mono hsub

/-- When `1 ≤ n`, the set of connected-graph differences on `Fin n` is nonempty. -/
theorem nonempty_extDiff_set (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d}.Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨_, ⊤, connected_top, rfl⟩

/-- Any connected graph `G` on `Fin n` satisfies `(ξ₁ G : ℤ) - (ξ₂ G : ℤ) ≤ extDiff ξ₁ ξ₂ n`. -/
theorem le_extDiff_of_connected (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) {n : ℕ}
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) :
    (ξ₁ G : ℤ) - (ξ₂ G : ℤ) ≤ extDiff ξ₁ ξ₂ n :=
  le_csSup (bddAbove_extDiff_set ξ₁ ξ₂ n) ⟨G, hconn, rfl⟩

/-- Any connected finite graph `G : SimpleGraph V` with `Fintype.card V = n` gives a lower bound on
`extDiff ξ₁ ξ₂ n`, provided `ξ₁` and `ξ₂` are isomorphism-invariant. -/
theorem le_extDiff_of_connected_card_eq {ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ}
    (hξ₁ : ∀ {U W : Type} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}, (H₁ ≃g H₂) → ξ₁ H₁ = ξ₁ H₂)
    (hξ₂ : ∀ {U W : Type} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}, (H₁ ≃g H₂) → ξ₂ H₁ = ξ₂ H₂)
    {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} (hcard : Fintype.card V = n)
    (hconn : G.Connected) :
    (ξ₁ G : ℤ) - (ξ₂ G : ℤ) ≤ extDiff ξ₁ ξ₂ n := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.map e
  let φ : G ≃g G' := SimpleGraph.Iso.map e G
  have hconn' : G'.Connected := φ.connected_iff.mp hconn
  rw [hξ₁ φ, hξ₂ φ]
  exact le_extDiff_of_connected ξ₁ ξ₂ hconn'

/-- Upper bound criterion for `extDiff`: if every connected graph on `Fin n` (`1 ≤ n`) satisfies
`(ξ₁ G : ℤ) - (ξ₂ G : ℤ) ≤ b`, then `extDiff ξ₁ ξ₂ n ≤ b`. -/
theorem extDiff_le (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) {n : ℕ} (hn : 1 ≤ n) {b : ℤ}
    (hb : ∀ G : SimpleGraph (Fin n), G.Connected → (ξ₁ G : ℤ) - (ξ₂ G : ℤ) ≤ b) :
    extDiff ξ₁ ξ₂ n ≤ b := by
  refine csSup_le (nonempty_extDiff_set ξ₁ ξ₂ hn) ?_
  rintro d ⟨G, hconn, rfl⟩
  exact hb G hconn

/-- `IsGreatest` characterization of `extDiff`. -/
theorem extDiff_eq_of_isGreatest (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) {n : ℕ} {b : ℤ}
    (h : IsGreatest {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d}
      b) :
    extDiff ξ₁ ξ₂ n = b :=
  h.csSup_eq

/-- Exact-value criterion for `extDiff` from a universal upper bound and a connected witness on
`Fin n`. -/
theorem extDiff_eq_of_bounds (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) {n : ℕ} (hn : 1 ≤ n)
    {b : ℤ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hG : (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = b)
    (hb : ∀ H : SimpleGraph (Fin n), H.Connected → (ξ₁ H : ℤ) - (ξ₂ H : ℤ) ≤ b) :
    extDiff ξ₁ ξ₂ n = b :=
  le_antisymm (extDiff_le ξ₁ ξ₂ hn hb) (hG ▸ le_extDiff_of_connected ξ₁ ξ₂ hconn)

/-- Exact-value criterion for `extDiff` from a universal upper bound and a connected witness on an
arbitrary `n`-vertex type `V` when `ξ₁` and `ξ₂` are isomorphism-invariant. -/
theorem extDiff_eq_of_bounds_iso {ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ}
    (hξ₁ : ∀ {U W : Type} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}, (H₁ ≃g H₂) → ξ₁ H₁ = ξ₁ H₂)
    (hξ₂ : ∀ {U W : Type} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}, (H₁ ≃g H₂) → ξ₂ H₁ = ξ₂ H₂)
    {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V = n)
    (hconn : G.Connected) {b : ℤ} (hG : (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = b)
    (hb : ∀ H : SimpleGraph (Fin n), H.Connected → (ξ₁ H : ℤ) - (ξ₂ H : ℤ) ≤ b) :
    extDiff ξ₁ ξ₂ n = b :=
  le_antisymm (extDiff_le ξ₁ ξ₂ hn hb)
    (hG ▸ le_extDiff_of_connected_card_eq hξ₁ hξ₂ hcard hconn)

end ExtremalDifference

/-! ### 3. Star Graph Distance Lemmas and the Benchmark Tree `primeTree` -/

section StarGraphDistances

variable {V : Type*}

/-- In `starGraph r`, any non-center vertex `w ≠ r` has extended distance `1` from `r`. -/
theorem edist_starGraph_ne_center {r w : V} (hw : w ≠ r) :
    (starGraph r).edist w r = 1 :=
  edist_eq_one_iff_adj.mpr (starGraph_center_adj hw.symm).symm

/-- In `starGraph r`, the center `r` has extended distance `1` from any `w ≠ r`. -/
theorem edist_starGraph_center_ne {r w : V} (hw : w ≠ r) :
    (starGraph r).edist r w = 1 :=
  edist_eq_one_iff_adj.mpr (starGraph_center_adj hw.symm)

/-- In `starGraph r`, any non-center vertex `w ≠ r` has distance `1` from `r`. -/
theorem dist_starGraph_ne_center {r w : V} (hw : w ≠ r) :
    (starGraph r).dist w r = 1 :=
  dist_eq_one_iff_adj.mpr (starGraph_center_adj hw.symm).symm

/-- In `starGraph r`, the center `r` has distance `1` from any `w ≠ r`. -/
theorem dist_starGraph_center_ne {r w : V} (hw : w ≠ r) :
    (starGraph r).dist r w = 1 :=
  dist_eq_one_iff_adj.mpr (starGraph_center_adj hw.symm)

/-- In `starGraph r`, any two distinct non-center vertices lie at distance `2`. -/
theorem dist_starGraph_of_ne_of_ne {r w u : V} (hw : w ≠ r) (hu : u ≠ r) (hwu : w ≠ u) :
    (starGraph r).dist w u = 2 := by
  have hle : (starGraph r).dist w u ≤ 2 :=
    dist_le (Walk.cons (starGraph_center_adj hw.symm).symm
      (Walk.cons (starGraph_center_adj hu.symm) .nil))
  have hlt : 1 < (starGraph r).dist w u :=
    (connected_starGraph r).one_lt_dist_of_ne_of_not_adj hwu (by simp [starGraph_adj, hw, hu])
  omega

/-- In `starGraph r`, any two distinct non-center vertices lie at extended distance `2`. -/
theorem edist_starGraph_of_ne_of_ne {r w u : V} (hw : w ≠ r) (hu : u ≠ r) (hwu : w ≠ u) :
    (starGraph r).edist w u = 2 := by
  rw [← ((connected_starGraph r) w u).coe_dist_eq_edist, dist_starGraph_of_ne_of_ne hw hu hwu]
  rfl

/-- In `starGraph r`, for any non-center vertex `v ≠ r`, `(starGraph r).closerSet v r = {v}`. -/
theorem closerSet_starGraph_ne_center {r v : V} (hv : v ≠ r) :
    (starGraph r).closerSet v r = {v} := by
  ext w
  rw [SimpleGraph.mem_closerSet, Set.mem_singleton_iff]
  by_cases hwv : w = v
  · subst hwv
    simp [edist_starGraph_ne_center hv]
  · by_cases hwr : w = r
    · subst hwr
      simp [edist_starGraph_center_ne hv, hwv]
    · simp [edist_starGraph_ne_center hwr, edist_starGraph_of_ne_of_ne hwr hv hwv, hwv]

/-- In `starGraph r`, for any non-center vertex `v ≠ r`, `(starGraph r).closerSet r v = {v}ᶜ`. -/
theorem closerSet_starGraph_center_ne {r v : V} (hv : v ≠ r) :
    (starGraph r).closerSet r v = {v}ᶜ := by
  ext w
  rw [SimpleGraph.mem_closerSet, Set.mem_compl_iff, Set.mem_singleton_iff]
  by_cases hwv : w = v
  · subst hwv
    simp [edist_starGraph_ne_center hv]
  · by_cases hwr : w = r
    · subst hwr
      simp [edist_starGraph_center_ne hv, hwv]
    · simp [edist_starGraph_ne_center hwr, edist_starGraph_of_ne_of_ne hwr hv hwv, hwv]

/-- In `starGraph r`, `complCloserSet (starGraph r) v r = {v}ᶜ` for `v ≠ r`. -/
theorem complCloserSet_starGraph_ne_center {r v : V} (hv : v ≠ r) :
    complCloserSet (starGraph r) v r = {v}ᶜ := by
  rw [complCloserSet_eq_compl_closerSet, closerSet_starGraph_ne_center hv]

/-- In `starGraph r`, `complCloserSet (starGraph r) r v = {v}` for `v ≠ r`. -/
theorem complCloserSet_starGraph_center_ne {r v : V} (hv : v ≠ r) :
    complCloserSet (starGraph r) r v = {v} := by
  rw [complCloserSet_eq_compl_closerSet, closerSet_starGraph_center_ne hv, compl_compl]

end StarGraphDistances

section PrimeTree

/-- The benchmark tree `primeTree n` ($T'_n$) on `Fin n` (`0`-indexed vertices `0, ..., n - 1`
corresponding to $v_1, \dots, v_n$): a spine path from `0` to `n - n / 2`, together with pendant
leaves `k + (n - n / 2)` attached at `k` for `1 ≤ k < n / 2`. -/
def primeTree (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val + 1 = v.val ∧ v.val ≤ n - n / 2) ∨
    (v.val + 1 = u.val ∧ u.val ≤ n - n / 2) ∨
    (1 ≤ u.val ∧ u.val < n / 2 ∧ v.val = u.val + (n - n / 2)) ∨
    (1 ≤ v.val ∧ v.val < n / 2 ∧ u.val = v.val + (n - n / 2))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ <;> omega⟩

/-- Decidability of adjacency in `primeTree n`. -/
instance instDecidableRelPrimeTreeAdj (n : ℕ) : DecidableRel (primeTree n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.val + 1 = v.val ∧ v.val ≤ n - n / 2) ∨
    (v.val + 1 = u.val ∧ u.val ≤ n - n / 2) ∨
    (1 ≤ u.val ∧ u.val < n / 2 ∧ v.val = u.val + (n - n / 2)) ∨
    (1 ≤ v.val ∧ v.val < n / 2 ∧ u.val = v.val + (n - n / 2))))

/-- Adjacency characterization for `primeTree n`. -/
@[simp, grind =]
theorem primeTree_adj {n : ℕ} {u v : Fin n} :
    (primeTree n).Adj u v ↔
      (u.val + 1 = v.val ∧ v.val ≤ n - n / 2) ∨
      (v.val + 1 = u.val ∧ u.val ≤ n - n / 2) ∨
      (1 ≤ u.val ∧ u.val < n / 2 ∧ v.val = u.val + (n - n / 2)) ∨
      (1 ≤ v.val ∧ v.val < n / 2 ∧ u.val = v.val + (n - n / 2)) := Iff.rfl

private lemma primeTree_reachable_zero_of_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, (hk : k < n) → k ≤ n - n / 2 → (primeTree n).Reachable ⟨0, hn⟩ ⟨k, hk⟩
  | 0, _, _ => Reachable.refl _
  | k + 1, hk, hle => by
    have hprev := primeTree_reachable_zero_of_le hn k (by omega) (by omega)
    have hadj : (primeTree n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
      primeTree_adj.mpr (Or.inl ⟨rfl, hle⟩)
    exact hprev.trans hadj.reachable

/-- For `1 ≤ n`, `primeTree n` is connected. -/
theorem connected_primeTree {n : ℕ} (hn : 1 ≤ n) : (primeTree n).Connected := by
  have h0 : ∀ u : Fin n, (primeTree n).Reachable ⟨0, hn⟩ u := by
    intro u
    have hu := u.isLt
    by_cases hle : u.val ≤ n - n / 2
    · exact primeTree_reachable_zero_of_le hn u.val hu hle
    · let k : ℕ := u.val - (n - n / 2)
      have hk_lt : k < n := by omega
      have hk_le : k ≤ n - n / 2 := by omega
      have hreach := primeTree_reachable_zero_of_le hn k hk_lt hk_le
      have hadj : (primeTree n).Adj ⟨k, hk_lt⟩ u :=
        primeTree_adj.mpr (Or.inr (Or.inr (Or.inl ⟨by simp [k]; omega, by simp [k]; omega,
          by simp [k]; omega⟩)))
      exact hreach.trans hadj.reachable
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

private def primeTreeParent (n : ℕ) (v : Fin n) : Fin n :=
  if v.val ≤ n - n / 2 then ⟨v.val - 1, by omega⟩ else ⟨v.val - (n - n / 2), by omega⟩

private lemma primeTreeParent_val_lt {n : ℕ} {v : Fin n} (hv : 0 < v.val) :
    (primeTreeParent n v).val < v.val := by
  have hv_lt := v.isLt
  simp only [primeTreeParent]
  split_ifs <;> dsimp only <;> omega

private lemma primeTreeParent_adj {n : ℕ} {v : Fin n} (hv : 0 < v.val) :
    (primeTree n).Adj (primeTreeParent n v) v := by
  have hv_lt := v.isLt
  simp only [primeTreeParent]
  split_ifs with hle
  · exact primeTree_adj.mpr (Or.inl ⟨by dsimp only; omega, hle⟩)
  · exact primeTree_adj.mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega⟩)))

/-- For `1 ≤ n`, `primeTree n` has `n - 1` edges. -/
theorem card_edgeFinset_primeTree {n : ℕ} (hn : 1 ≤ n) : (primeTree n).edgeFinset.card = n - 1 := by
  let s : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ 0 < v.val
  have hs_eq : s = Finset.univ.erase ⟨0, hn⟩ := by
    ext v
    have hv_lt := v.isLt
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
    omega
  have hs_card : s.card = n - 1 := by
    rw [hs_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hs_card]
  refine (Finset.card_bij (fun v _ ↦ s(primeTreeParent n v, v)) ?_ ?_ ?_).symm
  · intro v hv
    rw [mem_edgeFinset, mem_edgeSet]
    exact primeTreeParent_adj (Finset.mem_filter.mp hv).2
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := primeTreeParent_val_lt (Finset.mem_filter.mp hv₁).2
    have h2 := primeTreeParent_val_lt (Finset.mem_filter.mp hv₂).2
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨ha, hb⟩
    · exact h
    · exfalso
      have : (primeTreeParent n v₁).val = v₂.val := congrArg Fin.val ha
      have : v₁.val = (primeTreeParent n v₂).val := congrArg Fin.val hb
      omega
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      wlog huv : u.val < v.val generalizing u v
      · have hvu : v.val < u.val := by
          rcases lt_trichotomy u.val v.val with h | h | h
          · exact (huv h).elim
          · exact (he.ne (Fin.ext h)).elim
          · exact h
        rcases this v u he.symm hvu with ⟨w, hw, hw_eq⟩
        exact ⟨w, hw, hw_eq.trans Sym2.eq_swap⟩
      have hadj : (primeTree n).Adj u v := he
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩, ?_⟩
      have hp : primeTreeParent n v = u := by
        ext
        simp only [primeTreeParent]
        rw [primeTree_adj] at hadj
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          split_ifs <;> dsimp only <;> omega
      rw [hp]

/-- For `1 ≤ n`, `primeTree n` is a tree. -/
theorem isTree_primeTree {n : ℕ} (hn : 1 ≤ n) : (primeTree n).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected_primeTree hn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet,
    card_edgeFinset_primeTree hn, Fintype.card_fin]
  omega

/-- For `4 ≤ n`, the leaves of `primeTree n` are precisely vertex `0` and the vertices
`v` with `n - n / 2 ≤ v.val`. -/
theorem mem_leaves_primeTree_iff {n : ℕ} (hn : 4 ≤ n) {v : Fin n} :
    v ∈ (primeTree n).leaves ↔ v.val = 0 ∨ n - n / 2 ≤ v.val := by
  have hv_lt := v.isLt
  rw [mem_leaves_iff]
  constructor
  · intro hdeg
    by_contra hnot
    push Not at hnot
    have hsub : ({⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} : Finset (Fin n)) ⊆
        (primeTree n).neighborFinset v := by
      intro w hw
      rw [mem_neighborFinset, primeTree_adj]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩)
      · rw [Finset.mem_singleton.mp hw]
        exact Or.inl ⟨rfl, by dsimp; omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (by intro h; simp [Fin.ext_iff] at h),
      card_neighborFinset_eq_degree, hdeg] at hcard
    omega
  · intro hv
    rcases hv with hv0 | hge
    · have hnf : (primeTree n).neighborFinset v = {⟨1, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, primeTree_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    · by_cases hveq : v.val = n - n / 2
      · have hnf : (primeTree n).neighborFinset v = {⟨v.val - 1, by omega⟩} := by
          ext w
          simp only [mem_neighborFinset, primeTree_adj, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
      · have hnf : (primeTree n).neighborFinset v = {⟨v.val - (n - n / 2), by omega⟩} := by
          ext w
          simp only [mem_neighborFinset, primeTree_adj, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- For `4 ≤ n`, vertex `1` of `primeTree n` has degree `3`. -/
theorem degree_primeTree_one {n : ℕ} (hn : 4 ≤ n) :
    (primeTree n).degree ⟨1, by omega⟩ = 3 := by
  have hnf : (primeTree n).neighborFinset ⟨1, by omega⟩ =
      {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1 + (n - n / 2), by omega⟩} := by
    ext w
    simp only [mem_neighborFinset, primeTree_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hnf,
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (by simp [Fin.ext_iff]; omega)]

/-- For `4 ≤ n`, `primeTree n` has `n / 2 + 1` leaves. -/
theorem card_leaves_primeTree {n : ℕ} (hn : 4 ≤ n) :
    (primeTree n).leaves.card = n / 2 + 1 := by
  let tailLeaves : Finset (Fin n) :=
    (Finset.univ : Finset (Fin (n / 2))).image fun i ↦ ⟨n - n / 2 + i.val, by omega⟩
  have htail_card : tailLeaves.card = n / 2 := by
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext (by
      have := congrArg Fin.val hij
      dsimp only at this
      omega)), Finset.card_univ, Fintype.card_fin]
  have hleaves : (primeTree n).leaves = insert ⟨0, by omega⟩ tailLeaves := by
    ext v
    rw [mem_leaves_primeTree_iff hn, Finset.mem_insert, Finset.mem_image, Fin.ext_iff,
      Fin.val_mk]
    constructor
    · rintro (hv0 | hge)
      · exact Or.inl hv0
      · refine Or.inr ⟨⟨v.val - (n - n / 2), by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩
    · rintro (hv0 | ⟨i, -, rfl⟩)
      · exact Or.inl hv0
      · exact Or.inr (by simp)
  have hnot : (⟨0, by omega⟩ : Fin n) ∉ tailLeaves := by
    simp [tailLeaves, Fin.ext_iff]
    omega
  rw [hleaves, Finset.card_insert_of_notMem hnot, htail_card, add_comm]

/-- For `4 ≤ n`, the doubly metric dimension of `primeTree n` equals `n / 2 + 1`. -/
theorem doublyMetricDim_primeTree {n : ℕ} (hn : 4 ≤ n) :
    (primeTree n).doublyMetricDim = n / 2 + 1 := by
  rw [(isTree_primeTree (by omega)).doublyMetricDim_eq, card_leaves_primeTree hn]

end PrimeTree

/-! ### 4. Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- Positive witness: `{0, 2}` is a strict closer-set hitting set of `pathGraph 3`. -/
theorem isLtHittingSet_pathGraph_three :
    IsLtHittingSet (pathGraph 3) ({0, 2} : Set (Fin 3)) := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have hd01 : (pathGraph 3).dist 0 1 = 1 :=
    dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have hd21 : (pathGraph 3).dist 2 1 = 1 :=
    dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inr rfl))
  have hd02 : (pathGraph 3).dist 0 2 = 2 := by
    have h01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
    have h12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
    have hle : (pathGraph 3).dist 0 2 ≤ 2 := dist_le (Walk.cons h01 (Walk.cons h12 .nil))
    have hlt : 1 < (pathGraph 3).dist 0 2 :=
      hconn.one_lt_dist_of_ne_of_not_adj (by decide) (by simp [pathGraph_adj])
    omega
  have hd20 : (pathGraph 3).dist 2 0 = 2 := by rw [SimpleGraph.dist_comm]; exact hd02
  rw [Connected.isLtHittingSet_iff_dist hconn]
  intro u v hadj
  rw [pathGraph_adj] at hadj
  fin_cases u <;> fin_cases v <;> simp at hadj
  · exact ⟨0, by simp, by simp [hd01]⟩
  · exact ⟨2, by simp, by simp [hd21, hd20]⟩
  · exact ⟨0, by simp, by simp [hd01, hd02]⟩
  · exact ⟨2, by simp, by simp [hd21]⟩

/-- Positive witness: `{0, 2}` is a non-strict hitting set of `pathGraph 3`. -/
theorem isLeHittingSet_pathGraph_three :
    IsLeHittingSet (pathGraph 3) ({0, 2} : Set (Fin 3)) :=
  isLtHittingSet_pathGraph_three.isLeHittingSet

/-- Concrete witness value: `mhsLe (pathGraph 3) = 2`. -/
theorem mhsLe_pathGraph_three : mhsLe (pathGraph 3) = 2 := by
  refine le_antisymm ?_ ?_
  · have hH : IsLeHittingSet (pathGraph 3) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using isLeHittingSet_pathGraph_three
    exact (mhsLe_le_of_isLeHittingSet hH).trans Finset.card_le_two
  · obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLe (pathGraph 3)
    rw [← hcard]
    by_contra hlt
    have hle : H.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨x, hx⟩
    have hsub : (H : Set (Fin 3)) ⊆ {x} := by
      simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr hx
    have hsing : IsLeHittingSet (pathGraph 3) ({x} : Set (Fin 3)) := hH.mono hsub
    fin_cases x
    · exact not_isLeHittingSet_singleton_of_adj
        (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 3).Adj 0 1) hsing
    · exact not_isLeHittingSet_singleton_of_adj
        (pathGraph_adj.mpr (Or.inr rfl) : (pathGraph 3).Adj 1 0) hsing
    · exact not_isLeHittingSet_singleton_of_adj
        (pathGraph_adj.mpr (Or.inr rfl) : (pathGraph 3).Adj 2 1) hsing

/-- Concrete witness value: `mhsLt (pathGraph 3) = 2`. -/
theorem mhsLt_pathGraph_three : mhsLt (pathGraph 3) = 2 := by
  refine le_antisymm ?_ ?_
  · have hH : IsLtHittingSet (pathGraph 3) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using isLtHittingSet_pathGraph_three
    exact (mhsLt_le_of_isLtHittingSet hH).trans Finset.card_le_two
  · exact mhsLe_pathGraph_three ▸ mhsLe_le_mhsLt (pathGraph 3)

/-- Positive witness: `{0, 1}` is a non-strict hitting set of `⊤ : SimpleGraph (Fin 3)`. -/
theorem isLeHittingSet_top_fin_three :
    IsLeHittingSet (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Set (Fin 3)) := by
  intro u v huv
  rw [top_adj] at huv
  by_cases hu0 : u = 0
  · refine ⟨1, by simp, ?_⟩
    rw [complCloserSet_eq_compl_closerSet, closerSet_top_of_ne huv]
    simp [hu0]
  · refine ⟨0, by simp, ?_⟩
    rw [complCloserSet_eq_compl_closerSet, closerSet_top_of_ne huv]
    simp [Ne.symm hu0]

/-- Negative separation witness: `{0, 1}` is not a strict closer-set hitting set of
`⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isLtHittingSet_top_fin_three_zero_one :
    ¬ IsLtHittingSet (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Set (Fin 3)) := by
  intro h
  obtain ⟨w, hw, hmem⟩ := h (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0)
  rw [closerSet_top_of_ne (by decide), Set.mem_singleton_iff] at hmem
  subst hmem
  simp at hw

/-- Concrete witness value: `mhsLe (⊤ : SimpleGraph (Fin 3)) = 2`. -/
theorem mhsLe_top_fin_three : mhsLe (⊤ : SimpleGraph (Fin 3)) = 2 := by
  refine le_antisymm ?_ ?_
  · have hH : IsLeHittingSet (⊤ : SimpleGraph (Fin 3))
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using isLeHittingSet_top_fin_three
    exact (mhsLe_le_of_isLeHittingSet hH).trans Finset.card_le_two
  · obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLe (⊤ : SimpleGraph (Fin 3))
    rw [← hcard]
    by_contra hlt
    have hle : H.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨x, hx⟩
    have hsub : (H : Set (Fin 3)) ⊆ {x} := by
      simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr hx
    have hsing : IsLeHittingSet (⊤ : SimpleGraph (Fin 3)) ({x} : Set (Fin 3)) := hH.mono hsub
    obtain ⟨y, hy⟩ := exists_ne x
    exact not_isLeHittingSet_singleton_of_adj ((top_adj x y).mpr hy.symm) hsing

/-- Concrete separation witness: `mhsLt (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem mhsLt_top_fin_three : mhsLt (⊤ : SimpleGraph (Fin 3)) = 3 := by
  refine le_antisymm (by simpa using mhsLt_le_card (⊤ : SimpleGraph (Fin 3))) ?_
  obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLt (⊤ : SimpleGraph (Fin 3))
  rw [← hcard]
  have hall : ∀ v : Fin 3, v ∈ H := by
    intro v
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨w, hwH, hw⟩ := hH ((top_adj v u).mpr huv.symm)
    rw [closerSet_top_of_ne huv.symm, Set.mem_singleton_iff] at hw
    exact hw ▸ hwH
  have hcard_univ : (Finset.univ : Finset (Fin 3)).card ≤ H.card :=
    Finset.card_le_card fun v _ ↦ hall v
  simpa using hcard_univ

/-- Benchmark check: `primeTree 8` is a tree with `5` leaves and doubly metric dimension `5`. -/
theorem primeTree_eight_witness :
    (primeTree 8).IsTree ∧ (primeTree 8).leaves.card = 5 ∧ (primeTree 8).doublyMetricDim = 5 :=
  ⟨isTree_primeTree (by decide), card_leaves_primeTree (by decide),
    doublyMetricDim_primeTree (by decide)⟩

/-- Benchmark check: `primeTree 9` is a tree with `5` leaves and doubly metric dimension `5`. -/
theorem primeTree_nine_witness :
    (primeTree 9).IsTree ∧ (primeTree 9).leaves.card = 5 ∧ (primeTree 9).doublyMetricDim = 5 :=
  ⟨isTree_primeTree (by decide), card_leaves_primeTree (by decide),
    doublyMetricDim_primeTree (by decide)⟩

/-- Witness check verifying `extDiff` directly on `mhsLt` and `mhsLe`. -/
theorem one_le_extDiff_mhsLt_mhsLe_three : 1 ≤ extDiff mhsLt mhsLe 3 := by
  have h := le_extDiff_of_connected mhsLt mhsLe (connected_top (V := Fin 3))
  rw [mhsLt_top_fin_three, mhsLe_top_fin_three] at h
  exact h

/-- Witness check verifying `extDiff` directly on `SimpleGraph.doublyMetricDim` and
`SimpleGraph.edgeMetricDim`. -/
theorem one_le_extDiff_doublyMetricDim_edgeMetricDim_three :
    1 ≤ extDiff SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim 3 := by
  have h := le_extDiff_of_connected SimpleGraph.doublyMetricDim SimpleGraph.edgeMetricDim
    (connected_pathGraph.mpr (by decide) : (pathGraph 3).Connected)
  rw [doublyMetricDim_pathGraph (by decide), edgeMetricDim_pathGraph (by decide)] at h
  exact h

end Witnesses

end Papers.arxiv_2310_06071
