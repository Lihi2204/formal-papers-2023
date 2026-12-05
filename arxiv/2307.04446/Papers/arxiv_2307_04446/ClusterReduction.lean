module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Klingelhoefer, Alantha Newman,
   "Bounding the Chromatic Number of Dense Digraphs by Arc Neighborhoods", arXiv:2307.04446,
   https://arxiv.org/abs/2307.04446, DOI: https://doi.org/10.1007/s00493-024-00098-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.Combinatorics.Digraph.ElZaharErdos

/-!
# Cluster Reduction, Heavy–Light Arc Dichotomy, and Structural Claims

This module formalizes the cluster-reduction machinery and heavy–light arc decomposition from
Section 4 of Klingelhoefer–Newman (*Bounding the Chromatic Number of Dense Digraphs by Arc
Neighborhoods*, arXiv:2307.04446):

1. **Cluster-size growth, heavy/light arcs, and heavy/light subgraphs**:
   `IsClusterGrowth`, the canonical witness `canonicalClusterSize`, the partition threshold
   `clustBound`, `IsHeavyArc` and `IsLightArc`, the spanning subdigraphs `heavyDigraph` and
   `lightDigraph`, their underlying simple graphs `heavyGraph` and `lightGraph`, and nontrivial
   `[Nontrivial]` witnesses on `Fin 3` via `cycTournamentFinThree` and `ofLinearOrder (Fin 3)`.
2. **Large-chromatic cluster splitting**:
   `isTournament_exists_completePair_of_cluster_and_chromaticNumber_ge` shows that any finite
   tournament with chromatic number at least `clustBound s c` containing a
   `(2 * c, s (2 * c))`-cluster admits a complete pair `(A, B)` with
   `c ≤ (T.induce A).chromaticNumber` and `c ≤ (T.induce B).chromaticNumber`.
3. **No-cluster restatements and three-way equivalence**:
   `NoClusterNguyenScottSeymour`, `NoClusterNguyenScottSeymourContrapositive`, their
   universe-polymorphic `Finite` equivalences, and the three-way equivalence
   `tfae_nguyenScottSeymour_noCluster` with `Digraph.NguyenScottSeymourConjecture` imported from
   `PaperLib.Combinatorics.Digraph.ElZaharErdos`.
4. **Heavy-clique, light-independence, and light-arc-neighborhood structural claims**:
   `isTournament_heavyGraph_cliqueFree`, `isTournament_heavyGraph_cliqueNum_le`,
   `isTournament_lightDigraph_indepNum_le`,
   and `isTournament_chromaticNumber_induce_arcNeighborSet_le_of_isLightArc` /
   `isTournament_lightDigraph_arcNeighborSet_chromaticNumber_le`.

## Main declarations

- `IsClusterGrowth`, `IsClusterGrowth.one_le_apply_one`, `IsClusterGrowth.six_le_apply_two`,
  `canonicalClusterSize`, `isClusterGrowth_canonicalClusterSize`, `not_isClusterGrowth_id`,
  `clustBound`
- `IsHeavyArc`, `IsLightArc`, `heavyDigraph`, `lightDigraph`, `heavyGraph`, `lightGraph`,
  `isTournament_heavyGraph_adj_iff_not_lightGraph_adj`,
  `exists_fin_three_isHeavyArc_and_isLightArc`
- `isTournament_exists_completePair_of_cluster_and_chromaticNumber_ge`
- `NoClusterNguyenScottSeymour`, `noClusterNguyenScottSeymour_iff_finite`,
  `NoClusterNguyenScottSeymourContrapositive`,
  `noClusterNguyenScottSeymourContrapositive_iff_finite`,
  `tfae_nguyenScottSeymour_noCluster`
- `isTournament_heavyGraph_cliqueFree`, `isTournament_heavyGraph_cliqueNum_le`,
  `isTournament_lightDigraph_indepNum_le`,
  `isTournament_chromaticNumber_induce_arcNeighborSet_le_of_isLightArc`,
  `isTournament_lightDigraph_arcNeighborSet_chromaticNumber_le`

## Source correspondence

- `main.tex`:
  - `\label{sec:equiv}`: `IsClusterGrowth`, `canonicalClusterSize`, `clustBound`, `IsHeavyArc`,
    `IsLightArc`, `heavyDigraph`, `lightDigraph`, `heavyGraph`, `lightGraph`.
  - `\label{lem:cluster_big}`:
    `isTournament_exists_completePair_of_cluster_and_chromaticNumber_ge`.
  - `\label{conj:big_to_big1}`: `NoClusterNguyenScottSeymour`,
    `noClusterNguyenScottSeymour_iff_finite`.
  - `\label{conj:big_to_big2}`: `NoClusterNguyenScottSeymourContrapositive`,
    `noClusterNguyenScottSeymourContrapositive_iff_finite`, `tfae_nguyenScottSeymour_noCluster`.
  - `\label{clm:heavy_clique}`: `isTournament_heavyGraph_cliqueFree`,
    `isTournament_heavyGraph_cliqueNum_le`.
  - `\label{clm:light_ind}`: `isTournament_lightDigraph_indepNum_le`.
  - `\label{clm:light_edge_neighb}`:
    `isTournament_chromaticNumber_induce_arcNeighborSet_le_of_isLightArc`,
    `isTournament_lightDigraph_arcNeighborSet_chromaticNumber_le`.
-/

@[expose] public section

open Digraph Finset Relation

namespace Papers.arxiv_2307_04446

/-! ### 1. Cluster-Size Growth, Partition Bound, and Heavy–Light Arc Decomposition -/

section ClusterGrowthAndHeavyLight

/-- Growth condition for a cluster-size function `s : ℕ → ℕ`: for every `x ≥ 1`,
`x ^ 2 * s (x - 1) + x ≤ s x`. -/
def IsClusterGrowth (s : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x ^ 2 * s (x - 1) + x ≤ s x

/-- Definitional unfolding of `IsClusterGrowth`. -/
lemma isClusterGrowth_def (s : ℕ → ℕ) :
    IsClusterGrowth s = ∀ x : ℕ, 1 ≤ x → x ^ 2 * s (x - 1) + x ≤ s x := rfl

@[grind =] theorem isClusterGrowth_iff {s : ℕ → ℕ} :
    IsClusterGrowth s ↔ ∀ x : ℕ, 1 ≤ x → x ^ 2 * s (x - 1) + x ≤ s x := .rfl

/-- Any function satisfying `IsClusterGrowth` obeys `1 ≤ s 1`. -/
theorem IsClusterGrowth.one_le_apply_one {s : ℕ → ℕ} (hs : IsClusterGrowth s) : 1 ≤ s 1 := by
  have h := hs 1 le_rfl
  omega

/-- Any function satisfying `IsClusterGrowth` obeys `6 ≤ s 2`. -/
theorem IsClusterGrowth.six_le_apply_two {s : ℕ → ℕ} (hs : IsClusterGrowth s) : 6 ≤ s 2 := by
  have h1 := hs.one_le_apply_one
  have h2 : 4 * s 1 + 2 ≤ s 2 := by simpa using hs 2 (by omega)
  omega

/-- Canonical minimal cluster-size function realizing `IsClusterGrowth`. -/
def canonicalClusterSize : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) ^ 2 * canonicalClusterSize n + (n + 1)

@[simp] theorem canonicalClusterSize_zero : canonicalClusterSize 0 = 0 := rfl

@[simp] theorem canonicalClusterSize_succ (n : ℕ) :
    canonicalClusterSize (n + 1) = (n + 1) ^ 2 * canonicalClusterSize n + (n + 1) := rfl

/-- `canonicalClusterSize` satisfies `IsClusterGrowth`. -/
theorem isClusterGrowth_canonicalClusterSize : IsClusterGrowth canonicalClusterSize := by
  intro x hx
  cases x with
  | zero => omega
  | succ n => exact le_rfl

/-- The identity function `id : ℕ → ℕ` fails `IsClusterGrowth`, witnessing non-tautology. -/
theorem not_isClusterGrowth_id : ¬ IsClusterGrowth id := fun h ↦ by
  have h2 := h.six_le_apply_two
  simp only [id_eq] at h2
  omega

/-- Chromatic-number threshold `c * 2 ^ (s (2 * c)) + s (2 * c) + 1` for splitting a tournament
around a `(2 * c, s (2 * c))`-cluster. -/
def clustBound (s : ℕ → ℕ) (c : ℕ) : ℕ :=
  c * 2 ^ (s (2 * c)) + s (2 * c) + 1

/-- Definitional unfolding of `clustBound`. -/
lemma clustBound_def (s : ℕ → ℕ) (c : ℕ) :
    clustBound s c = c * 2 ^ (s (2 * c)) + s (2 * c) + 1 := rfl

variable {V : Type*}

/-- An arc `(u, v)` of a digraph `T` is `(s, t)`-heavy if `T.Adj u v` and its arc-neighborhood
`T.arcNeighborSet u v` contains a `(t - 1, s (t - 1))`-cluster. -/
def IsHeavyArc (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) (u v : V) : Prop :=
  T.Adj u v ∧ ∃ S : Set V, S ⊆ T.arcNeighborSet u v ∧ T.IsCluster (t - 1) (s (t - 1)) S

/-- Definitional unfolding of `IsHeavyArc`. -/
lemma isHeavyArc_def (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) (u v : V) :
    IsHeavyArc T s t u v =
      (T.Adj u v ∧ ∃ S : Set V, S ⊆ T.arcNeighborSet u v ∧ T.IsCluster (t - 1) (s (t - 1)) S) :=
  rfl

@[grind =] theorem isHeavyArc_iff {T : Digraph V} {s : ℕ → ℕ} {t : ℕ} {u v : V} :
    IsHeavyArc T s t u v ↔
      T.Adj u v ∧ ∃ S : Set V, S ⊆ T.arcNeighborSet u v ∧ T.IsCluster (t - 1) (s (t - 1)) S :=
  .rfl

/-- Every heavy arc is an arc of `T`. -/
theorem IsHeavyArc.adj {T : Digraph V} {s : ℕ → ℕ} {t : ℕ} {u v : V}
    (h : IsHeavyArc T s t u v) : T.Adj u v := h.1

/-- An arc `(u, v)` of a digraph `T` is `(s, t)`-light if `T.Adj u v` and it is not
`(s, t)`-heavy. -/
def IsLightArc (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) (u v : V) : Prop :=
  T.Adj u v ∧ ¬ IsHeavyArc T s t u v

/-- Definitional unfolding of `IsLightArc`. -/
lemma isLightArc_def (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) (u v : V) :
    IsLightArc T s t u v = (T.Adj u v ∧ ¬ IsHeavyArc T s t u v) := rfl

@[grind =] theorem isLightArc_iff {T : Digraph V} {s : ℕ → ℕ} {t : ℕ} {u v : V} :
    IsLightArc T s t u v ↔ T.Adj u v ∧ ¬ IsHeavyArc T s t u v := .rfl

/-- Every light arc is an arc of `T`. -/
theorem IsLightArc.adj {T : Digraph V} {s : ℕ → ℕ} {t : ℕ} {u v : V}
    (h : IsLightArc T s t u v) : T.Adj u v := h.1

/-- A light arc is not heavy. -/
theorem IsLightArc.not_isHeavyArc {T : Digraph V} {s : ℕ → ℕ} {t : ℕ} {u v : V}
    (h : IsLightArc T s t u v) : ¬ IsHeavyArc T s t u v := h.2

/-- The induced subdigraph on the arc-neighborhood of a light arc contains no
`(t - 1, s (t - 1))`-cluster. -/
theorem IsLightArc.not_exists_isCluster_induce_arcNeighborSet {T : Digraph V} {s : ℕ → ℕ} {t : ℕ}
    {u v : V} (h : IsLightArc T s t u v) :
    ¬ ∃ S : Set (T.arcNeighborSet u v),
        (T.induce (T.arcNeighborSet u v)).IsCluster (t - 1) (s (t - 1)) S := by
  rintro ⟨S, hS⟩
  exact h.2 ⟨h.1, Subtype.val '' S, fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.2, hS.induce_image⟩

/-- The spanning subdigraph of `T` consisting of all `(s, t)`-heavy arcs. -/
def heavyDigraph (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) : Digraph V :=
  ⟨IsHeavyArc T s t⟩

/-- Definitional unfolding of `heavyDigraph`. -/
lemma heavyDigraph_def (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) :
    heavyDigraph T s t = ⟨IsHeavyArc T s t⟩ := rfl

@[simp, grind =] theorem heavyDigraph_adj (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) (u v : V) :
    (heavyDigraph T s t).Adj u v ↔ IsHeavyArc T s t u v := .rfl

/-- `heavyDigraph T s t` is a spanning subdigraph of `T`. -/
theorem heavyDigraph_le (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) : heavyDigraph T s t ≤ T :=
  fun _ _ h ↦ h.1

/-- The heavy subdigraph of a tournament is oriented. -/
theorem isTournament_heavyDigraph_isOriented {T : Digraph V} (hT : T.IsTournament)
    (s : ℕ → ℕ) (t : ℕ) : (heavyDigraph T s t).IsOriented :=
  hT.isOriented.anti (heavyDigraph_le T s t)

/-- The spanning subdigraph of `T` consisting of all `(s, t)`-light arcs. -/
def lightDigraph (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) : Digraph V :=
  ⟨IsLightArc T s t⟩

/-- Definitional unfolding of `lightDigraph`. -/
lemma lightDigraph_def (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) :
    lightDigraph T s t = ⟨IsLightArc T s t⟩ := rfl

@[simp, grind =] theorem lightDigraph_adj (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) (u v : V) :
    (lightDigraph T s t).Adj u v ↔ IsLightArc T s t u v := .rfl

/-- `lightDigraph T s t` is a spanning subdigraph of `T`. -/
theorem lightDigraph_le (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) : lightDigraph T s t ≤ T :=
  fun _ _ h ↦ h.1

/-- The light subdigraph of a tournament is oriented. -/
theorem isTournament_lightDigraph_isOriented {T : Digraph V} (hT : T.IsTournament)
    (s : ℕ → ℕ) (t : ℕ) : (lightDigraph T s t).IsOriented :=
  hT.isOriented.anti (lightDigraph_le T s t)

/-- The underlying undirected simple graph of `(s, t)`-heavy arcs of `T`. -/
def heavyGraph (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) : SimpleGraph V :=
  (heavyDigraph T s t).toSimpleGraphInclusive

/-- Definitional unfolding of `heavyGraph`. -/
lemma heavyGraph_def (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) :
    heavyGraph T s t = (heavyDigraph T s t).toSimpleGraphInclusive := rfl

@[simp, grind =] theorem heavyGraph_adj_iff {T : Digraph V} {s : ℕ → ℕ} {t : ℕ} {u v : V} :
    (heavyGraph T s t).Adj u v ↔ u ≠ v ∧ (IsHeavyArc T s t u v ∨ IsHeavyArc T s t v u) := .rfl

/-- The underlying undirected simple graph of `(s, t)`-light arcs of `T`. -/
def lightGraph (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) : SimpleGraph V :=
  (lightDigraph T s t).toSimpleGraphInclusive

/-- Definitional unfolding of `lightGraph`. -/
lemma lightGraph_def (T : Digraph V) (s : ℕ → ℕ) (t : ℕ) :
    lightGraph T s t = (lightDigraph T s t).toSimpleGraphInclusive := rfl

@[simp, grind =] theorem lightGraph_adj_iff {T : Digraph V} {s : ℕ → ℕ} {t : ℕ} {u v : V} :
    (lightGraph T s t).Adj u v ↔ u ≠ v ∧ (IsLightArc T s t u v ∨ IsLightArc T s t v u) := .rfl

/-- In a tournament, distinct vertices are adjacent in `heavyGraph T s t` if and only if they are
nonadjacent in `lightGraph T s t`. -/
theorem isTournament_heavyGraph_adj_iff_not_lightGraph_adj {T : Digraph V} (hT : T.IsTournament)
    {s : ℕ → ℕ} {t : ℕ} {u v : V} (hne : u ≠ v) :
    (heavyGraph T s t).Adj u v ↔ ¬ (lightGraph T s t).Adj u v := by
  rw [heavyGraph_adj_iff, lightGraph_adj_iff]
  rcases hT.adj_or_adj hne with huv | hvu
  · have hnvu : ¬ T.Adj v u := hT.isOriented.not_adj_symm huv
    simp only [isLightArc_iff, huv, hnvu, true_and, false_and, or_false]
    refine ⟨fun ⟨_, h⟩ hlight ↦ ?_, fun h ↦ ⟨hne, Or.inl (not_not.mp fun hnh ↦ h ⟨hne, hnh⟩)⟩⟩
    rcases h with hh | hh
    · exact hlight.2 hh
    · exact hnvu hh.1
  · have hnuv : ¬ T.Adj u v := hT.isOriented.not_adj_symm hvu
    simp only [isLightArc_iff, hvu, hnuv, true_and, false_and, false_or]
    refine ⟨fun ⟨_, h⟩ hlight ↦ ?_, fun h ↦ ⟨hne, Or.inr (not_not.mp fun hnh ↦ h ⟨hne, hnh⟩)⟩⟩
    rcases h with hh | hh
    · exact hnuv hh.1
    · exact hlight.2 hh

/-- Nontrivial positive and negative witnesses on `Fin 3` for `IsHeavyArc` and `IsLightArc` using
`cycTournamentFinThree` and `ofLinearOrder (Fin 3)` at `(canonicalClusterSize, 2)`. -/
theorem exists_fin_three_isHeavyArc_and_isLightArc :
    IsHeavyArc cycTournamentFinThree canonicalClusterSize 2 0 1 ∧
      ¬ IsLightArc cycTournamentFinThree canonicalClusterSize 2 0 1 ∧
      IsLightArc (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
        canonicalClusterSize 2 0 1 ∧
      ¬ IsHeavyArc (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
        canonicalClusterSize 2 0 1 := by
  have hcyc_heavy : IsHeavyArc cycTournamentFinThree canonicalClusterSize 2 0 1 := by
    refine ⟨by simp, {2}, ?_, ?_⟩
    · rintro w rfl
      rw [mem_arcNeighborSet_iff]
      exact ⟨by simp, by simp⟩
    · rw [isCluster_iff_chromaticNumber isTournament_cycTournamentFinThree.isLoopless]
      have _ : Nonempty ({2} : Set (Fin 3)) := ⟨⟨2, rfl⟩⟩
      have htr : IsTrans ({2} : Set (Fin 3)) (cycTournamentFinThree.induce {2}).Adj :=
        ⟨fun a b _ hab _ ↦
          ((isTournament_cycTournamentFinThree.induce {2}).isLoopless.ne_of_adj hab
            (Subsingleton.elim a b)).elim⟩
      refine ⟨?_, ?_, isStronglyConnected_of_subsingleton _⟩
      · rw [(isTournament_cycTournamentFinThree.induce {2}).chromaticNumber_eq_one_of_isTrans htr]
      · simp
  let L : Digraph (Fin 3) := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  have hL_not_heavy : ¬ IsHeavyArc L canonicalClusterSize 2 0 1 := by
    rintro ⟨-, S, hSsub, hScl⟩
    obtain ⟨w, hw⟩ := hScl.nonempty_of_pos (by omega)
    have hw_arc := mem_arcNeighborSet_iff.mp (hSsub hw)
    have h2 : w < (0 : Fin 3) := (ofLinearOrder_adj _ w 0).mp hw_arc.2
    exact (Fin.not_lt_zero w) h2
  refine ⟨hcyc_heavy, fun h ↦ h.2 hcyc_heavy,
    ⟨(ofLinearOrder_adj _ 0 1).mpr (by decide), hL_not_heavy⟩, hL_not_heavy⟩

end ClusterGrowthAndHeavyLight

/-! ### 2. Splitting a High-Chromatic Tournament Around a Cluster -/

section ClusterBig

variable {V : Type*}

/-- **Cluster-splitting lemma**: if a finite tournament `T` satisfies
`clustBound s c ≤ T.chromaticNumber` and contains a `(2 * c, s (2 * c))`-cluster, then `T` admits
a complete pair `(A, B)` with `c ≤ (T.induce A).chromaticNumber` and
`c ≤ (T.induce B).chromaticNumber`. -/
theorem isTournament_exists_completePair_of_cluster_and_chromaticNumber_ge [Finite V]
    {T : Digraph V} (hT : T.IsTournament) {s : ℕ → ℕ} {c : ℕ}
    (hchi : clustBound s c ≤ T.chromaticNumber)
    (hcl : ∃ C : Set V, T.IsCluster (2 * c) (s (2 * c)) C) :
    ∃ A B : Set V, T.IsCompletePair A B ∧
      c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber := by
  cases nonempty_fintype V
  classical
  obtain ⟨C, hC⟩ := hcl
  obtain ⟨hC_chi, hC_card, -⟩ := (isCluster_iff_chromaticNumber hT.isLoopless).mp hC
  let fiber : Set C → Set V := fun P ↦ {v ∈ Cᶜ | {x : C | T.Adj v x.1} = P}
  have hcov : (Set.univ : Set V) = C ∪ ⋃ P ∈ (Finset.univ : Finset (Set C)), fiber P := by
    ext v
    simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Finset.mem_univ, true_iff]
    by_cases hv : v ∈ C
    · exact Or.inl hv
    · exact Or.inr ⟨{x : C | T.Adj v x.1}, trivial, hv, rfl⟩
  have h_univ_iso : (T.induce (Set.univ : Set V)).Iso T :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := by simp [induce_adj] }
  have hT_le : T.chromaticNumber ≤
      C.ncard + ∑ P ∈ (Finset.univ : Finset (Set C)), (T.induce (fiber P)).chromaticNumber := by
    calc
      T.chromaticNumber = (T.induce (Set.univ : Set V)).chromaticNumber :=
        h_univ_iso.chromaticNumber_eq.symm
      _ = (T.induce (C ∪ ⋃ P ∈ (Finset.univ : Finset (Set C)), fiber P)).chromaticNumber := by
        rw [hcov]
      _ ≤ (T.induce C).chromaticNumber +
            (T.induce (⋃ P ∈ (Finset.univ : Finset (Set C)), fiber P)).chromaticNumber :=
        chromaticNumber_induce_union_le hT.isLoopless C _
      _ ≤ C.ncard + ∑ P ∈ (Finset.univ : Finset (Set C)), (T.induce (fiber P)).chromaticNumber :=
        Nat.add_le_add (chromaticNumber_induce_le_ncard hT.isLoopless C)
          (chromaticNumber_induce_biUnion_le Finset.univ hT.isLoopless fiber)
  have hcard_setC : (Finset.univ : Finset (Set C)).card ≤ 2 ^ s (2 * c) := by
    rw [Finset.card_univ, Fintype.card_set, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_right (by omega) hC_card
  have hex : ∃ P : Set C, c < (T.induce (fiber P)).chromaticNumber := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ P ∈ (Finset.univ : Finset (Set C)), (T.induce (fiber P)).chromaticNumber ≤
        c * 2 ^ s (2 * c) := by
      calc
        ∑ P ∈ (Finset.univ : Finset (Set C)), (T.induce (fiber P)).chromaticNumber
          ≤ ∑ _ ∈ (Finset.univ : Finset (Set C)), c := Finset.sum_le_sum fun P _ ↦ hall P
        _ = (Finset.univ : Finset (Set C)).card * c := by simp
        _ ≤ 2 ^ s (2 * c) * c := Nat.mul_le_mul_right c hcard_setC
        _ = c * 2 ^ s (2 * c) := Nat.mul_comm _ _
    have hbound := hchi.trans hT_le
    rw [clustBound_def] at hbound
    omega
  obtain ⟨P, hP_gt⟩ := hex
  have hP_ge : c ≤ (T.induce (fiber P)).chromaticNumber := le_of_lt hP_gt
  let P_V : Set V := Subtype.val '' P
  let Q_V : Set V := C \ P_V
  have hPV_sub : P_V ⊆ C := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  have hC_eq : C = P_V ∪ Q_V := (Set.union_sdiff_cancel hPV_sub).symm
  have hsplit : 2 * c ≤ (T.induce P_V).chromaticNumber + (T.induce Q_V).chromaticNumber := by
    calc
      2 * c ≤ (T.induce C).chromaticNumber := hC_chi
      _ = (T.induce (P_V ∪ Q_V)).chromaticNumber := by rw [hC_eq]
      _ ≤ (T.induce P_V).chromaticNumber + (T.induce Q_V).chromaticNumber :=
        chromaticNumber_induce_union_le hT.isLoopless P_V Q_V
  by_cases hPV_chi : c ≤ (T.induce P_V).chromaticNumber
  · refine ⟨fiber P, P_V, ?_, hP_ge, hPV_chi⟩
    rw [hT.isCompletePair_iff]
    refine ⟨Set.disjoint_left.mpr fun v hv hvP ↦ hv.1 (hPV_sub hvP), ?_⟩
    rintro v ⟨-, hvEq⟩ _ ⟨x, hxP, rfl⟩
    have hxmem : x ∈ {y : C | T.Adj v y.1} := hvEq.symm ▸ hxP
    exact hxmem
  · have hQV_chi : c ≤ (T.induce Q_V).chromaticNumber := by omega
    refine ⟨Q_V, fiber P, ?_, hQV_chi, hP_ge⟩
    rw [hT.isCompletePair_iff]
    refine ⟨Set.disjoint_left.mpr fun w hwQ hwF ↦ hwF.1 hwQ.1, ?_⟩
    rintro w ⟨hwC, hwNotP⟩ v ⟨hvNotC, hvEq⟩
    have hne : w ≠ v := fun hEq ↦ hvNotC (hEq ▸ hwC)
    refine (hT.adj_iff_not_adj hne).mpr fun hvw ↦ hwNotP ?_
    have hwP : (⟨w, hwC⟩ : C) ∈ P := by
      rw [← hvEq]
      exact hvw
    exact ⟨⟨w, hwC⟩, hwP, rfl⟩

end ClusterBig

/-! ### 3. No-Cluster Restatements and Three-Way Equivalence -/

section NoClusterEquivalence

private lemma iso_chromaticNumber_induce_eq {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) :
    (E.induce (φ '' S)).chromaticNumber = (D.induce S).chromaticNumber := by
  let ψ : (D.induce S).Iso (E.induce (φ '' S)) :=
    { toEquiv := Equiv.Set.imageOfInjOn φ S φ.injective.injOn
      map_rel_iff' := by
        intro x y
        rw [induce_adj, induce_adj]
        exact φ.map_rel_iff }
  exact ψ.chromaticNumber_eq.symm

private lemma iso_exists_isCluster_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {k l : ℕ} :
    (∃ S : Set V, D.IsCluster k l S) ↔ (∃ S : Set W, E.IsCluster k l S) := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨φ '' S, φ.isCluster_iff.mpr hS⟩
  · rintro ⟨S, hS⟩
    refine ⟨φ.symm '' S, ?_⟩
    have hEq : φ '' (φ.symm '' S) = S := by
      ext w
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · intro hw
        exact ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩
    exact φ.isCluster_iff.mp (hEq.symm ▸ hS)

private lemma iso_exists_completePair_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {c : ℕ} :
    (∃ A B : Set V, D.IsCompletePair A B ∧
      c ≤ (D.induce A).chromaticNumber ∧ c ≤ (D.induce B).chromaticNumber) ↔
    (∃ A B : Set W, E.IsCompletePair A B ∧
      c ≤ (E.induce A).chromaticNumber ∧ c ≤ (E.induce B).chromaticNumber) := by
  constructor
  · rintro ⟨A, B, hcomp, hA, hB⟩
    refine ⟨φ '' A, φ '' B, φ.isCompletePair_iff.mpr hcomp, ?_, ?_⟩
    · rwa [iso_chromaticNumber_induce_eq φ A]
    · rwa [iso_chromaticNumber_induce_eq φ B]
  · rintro ⟨A, B, hcomp, hA, hB⟩
    let φs : E.Iso D := φ.symm
    refine ⟨φs '' A, φs '' B, φs.isCompletePair_iff.mpr hcomp, ?_, ?_⟩
    · rwa [iso_chromaticNumber_induce_eq φs A]
    · rwa [iso_chromaticNumber_induce_eq φs B]

/-- No-cluster form of the Nguyen–Scott–Seymour tournament conjecture parameterized by a
cluster-size function `s : ℕ → ℕ`. -/
def NoClusterNguyenScottSeymour (s : ℕ → ℕ) : Prop :=
  ∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
    ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament →
      nss t c ≤ T.chromaticNumber →
      (¬ ∃ S : Set (Fin n), T.IsCluster t (s t) S) →
      ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
        c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber

/-- Definitional unfolding of `NoClusterNguyenScottSeymour`. -/
lemma noClusterNguyenScottSeymour_def (s : ℕ → ℕ) :
    NoClusterNguyenScottSeymour s =
      (∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament →
          nss t c ≤ T.chromaticNumber →
          (¬ ∃ S : Set (Fin n), T.IsCluster t (s t) S) →
          ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
            c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) := rfl

theorem noClusterNguyenScottSeymour_iff {s : ℕ → ℕ} :
    NoClusterNguyenScottSeymour s ↔
      ∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament →
          nss t c ≤ T.chromaticNumber →
          (¬ ∃ S : Set (Fin n), T.IsCluster t (s t) S) →
          ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
            c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber := .rfl

/-- `NoClusterNguyenScottSeymour s` is equivalent to the same statement quantified over arbitrary
finite vertex types `V` in any universe. -/
theorem noClusterNguyenScottSeymour_iff_finite.{u} {s : ℕ → ℕ} :
    NoClusterNguyenScottSeymour s ↔
      ∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        ∀ (V : Type u) [Finite V] (T : Digraph V), T.IsTournament →
          nss t c ≤ T.chromaticNumber →
          (¬ ∃ S : Set V, T.IsCluster t (s t) S) →
          ∃ A B : Set V, T.IsCompletePair A B ∧
            c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber := by
  constructor
  · rintro ⟨nss, hnss⟩
    refine ⟨nss, fun t c ht hc V _ T hT hchi hno ↦ ?_⟩
    cases nonempty_fintype V
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let E : Digraph (Fin n) := ⟨fun i j ↦ T.Adj (e.symm i) (e.symm j)⟩
    let φ : T.Iso E := ⟨e, fun {x y} ↦ by simp [E]⟩
    exact (iso_exists_completePair_iff φ).mpr <|
      hnss t c ht hc n E (φ.isTournament_iff.mp hT) (φ.chromaticNumber_eq ▸ hchi)
        (fun h ↦ hno ((iso_exists_isCluster_iff φ).mpr h))
  · rintro ⟨nss, hnss⟩
    refine ⟨nss, fun t c ht hc n T hT hchi hno ↦ ?_⟩
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ T.Adj (e i) (e j)⟩
    let φ : E.Iso T := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    exact (iso_exists_completePair_iff φ).mp <|
      hnss t c ht hc (ULift.{u} (Fin n)) E (φ.isTournament_iff.mpr hT)
        (φ.chromaticNumber_eq.symm ▸ hchi) (fun h ↦ hno ((iso_exists_isCluster_iff φ).mp h))

/-- Contrapositive no-cluster form of the Nguyen–Scott–Seymour tournament conjecture parameterized
by a cluster-size function `s : ℕ → ℕ`. -/
def NoClusterNguyenScottSeymourContrapositive (s : ℕ → ℕ) : Prop :=
  ∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
    ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament →
      (¬ ∃ S : Set (Fin n), T.IsCluster t (s t) S) →
      (¬ ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
        c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) →
      T.chromaticNumber ≤ nss t c

/-- Definitional unfolding of `NoClusterNguyenScottSeymourContrapositive`. -/
lemma noClusterNguyenScottSeymourContrapositive_def (s : ℕ → ℕ) :
    NoClusterNguyenScottSeymourContrapositive s =
      (∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament →
          (¬ ∃ S : Set (Fin n), T.IsCluster t (s t) S) →
          (¬ ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
            c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) →
          T.chromaticNumber ≤ nss t c) := rfl

theorem noClusterNguyenScottSeymourContrapositive_iff {s : ℕ → ℕ} :
    NoClusterNguyenScottSeymourContrapositive s ↔
      ∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament →
          (¬ ∃ S : Set (Fin n), T.IsCluster t (s t) S) →
          (¬ ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
            c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) →
          T.chromaticNumber ≤ nss t c := .rfl

/-- `NoClusterNguyenScottSeymourContrapositive s` is equivalent to the same statement quantified
over arbitrary finite vertex types `V` in any universe. -/
theorem noClusterNguyenScottSeymourContrapositive_iff_finite.{u} {s : ℕ → ℕ} :
    NoClusterNguyenScottSeymourContrapositive s ↔
      ∃ nss : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        ∀ (V : Type u) [Finite V] (T : Digraph V), T.IsTournament →
          (¬ ∃ S : Set V, T.IsCluster t (s t) S) →
          (¬ ∃ A B : Set V, T.IsCompletePair A B ∧
            c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) →
          T.chromaticNumber ≤ nss t c := by
  constructor
  · rintro ⟨nss, hnss⟩
    refine ⟨nss, fun t c ht hc V _ T hT hno_cl hno_pair ↦ ?_⟩
    cases nonempty_fintype V
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let E : Digraph (Fin n) := ⟨fun i j ↦ T.Adj (e.symm i) (e.symm j)⟩
    let φ : T.Iso E := ⟨e, fun {x y} ↦ by simp [E]⟩
    rw [φ.chromaticNumber_eq]
    exact hnss t c ht hc n E (φ.isTournament_iff.mp hT)
      (fun h ↦ hno_cl ((iso_exists_isCluster_iff φ).mpr h))
      (fun h ↦ hno_pair ((iso_exists_completePair_iff φ).mpr h))
  · rintro ⟨nss, hnss⟩
    refine ⟨nss, fun t c ht hc n T hT hno_cl hno_pair ↦ ?_⟩
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ T.Adj (e i) (e j)⟩
    let φ : E.Iso T := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    rw [← φ.chromaticNumber_eq]
    exact hnss t c ht hc (ULift.{u} (Fin n)) E (φ.isTournament_iff.mpr hT)
      (fun h ↦ hno_cl ((iso_exists_isCluster_iff φ).mp h))
      (fun h ↦ hno_pair ((iso_exists_completePair_iff φ).mp h))

/-- **Three-way equivalence**: for any function `s : ℕ → ℕ`, the Nguyen–Scott–Seymour tournament
conjecture, its no-cluster restatement `NoClusterNguyenScottSeymour s`, and the contrapositive
no-cluster restatement `NoClusterNguyenScottSeymourContrapositive s` are all equivalent. -/
theorem tfae_nguyenScottSeymour_noCluster (s : ℕ → ℕ) :
    List.TFAE [NguyenScottSeymourConjecture,
      NoClusterNguyenScottSeymour s,
      NoClusterNguyenScottSeymourContrapositive s] := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨f, hf⟩ := nguyenScottSeymourConjecture_iff_exists_fun.{0}.mp h
    exact ⟨fun _ c ↦ f c, fun _ c _ _ n T hT hchi _ ↦ hf c (Fin n) T hT hchi⟩
  tfae_have 2 → 3 := by
    rintro ⟨nss, hnss⟩
    refine ⟨nss, fun t c ht hc n T hT hno_cl hno_pair ↦ ?_⟩
    by_contra hlt
    exact hno_pair (hnss t c ht hc n T hT (le_of_not_ge hlt) hno_cl)
  tfae_have 3 → 2 := by
    rintro ⟨nss, hnss⟩
    refine ⟨fun t c ↦ nss t c + 1, fun t c ht hc n T hT hchi hno_cl ↦ ?_⟩
    by_contra hno_pair
    have hle := hnss t c ht hc n T hT hno_cl hno_pair
    dsimp only at hchi
    omega
  tfae_have 2 → 1 := by
    rintro ⟨nss, hnss⟩ c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact nguyenScottSeymourConjectureAt_zero
    · refine ⟨max (nss (2 * c) c) (clustBound s c), fun n T hT hchi ↦ ?_⟩
      by_cases hcl : ∃ C : Set (Fin n), T.IsCluster (2 * c) (s (2 * c)) C
      · exact isTournament_exists_completePair_of_cluster_and_chromaticNumber_ge hT
          ((le_max_right _ _).trans hchi) hcl
      · exact hnss (2 * c) c (by omega) hc n T hT ((le_max_left _ _).trans hchi) hcl
  tfae_finish

end NoClusterEquivalence

/-! ### 4. Heavy-Clique, Light-Independence, and Light-Arc-Neighborhood Structural Claims -/

section HeavyLightClaims

variable {V : Type*}

private lemma ncard_biUnion_le_mul {ι : Type*} (I : Finset ι) (f : ι → Set V) {m : ℕ}
    (h : ∀ i ∈ I, (f i).ncard ≤ m) : (⋃ i ∈ I, f i).ncard ≤ I.card * m := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext v; simp [Finset.mem_insert]
    rw [hEq, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma exists_color_eq_of_le_echromaticNumber {D : Digraph V} {S X : Set V} (hXS : X ⊆ S)
    {n : ℕ} (hn : 1 ≤ n) {col : S → Fin n} (hcol : (D.induce S).IsAcyclicColoring col)
    (hX : (n : ℕ∞) ≤ (D.induce X).echromaticNumber) (a : Fin n) :
    ∃ x : X, col ⟨x.1, hXS x.2⟩ = a := by
  by_contra hno
  push Not at hno
  have hcolX : (D.induce X).AcyclicColorable (n - 1) := by
    by_cases hn1 : n = 1
    · subst hn1
      have : IsEmpty X := ⟨fun x ↦ hno x (Subsingleton.elim _ _)⟩
      exact AcyclicColorable.of_isEmpty _ 0
    · let g : Fin n → Fin (n - 1) := fun j ↦
        if hlt : j.1 < a.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩
      have hg_inj : ∀ j₁ j₂ : Fin n, j₁ ≠ a → j₂ ≠ a → g j₁ = g j₂ → j₁ = j₂ := by
        intro j₁ j₂ h₁ h₂ hEq
        have h₁' : j₁.1 ≠ a.1 := fun h ↦ h₁ (Fin.ext h)
        have h₂' : j₂.1 ≠ a.1 := fun h ↦ h₂ (Fin.ext h)
        have hval := congrArg Fin.val hEq
        dsimp only [g] at hval
        split_ifs at hval <;> exact Fin.ext (by dsimp at hval; omega)
      let c' : X → Fin (n - 1) := fun x ↦ g (col ⟨x.1, hXS x.2⟩)
      refine ⟨c', fun b ↦ ?_⟩
      by_cases hne : (c' ⁻¹' {b}).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        let j₀ : Fin n := col ⟨x₀.1, hXS x₀.2⟩
        have hsame : ∀ x : c' ⁻¹' {b}, col ⟨x.1.1, hXS x.1.2⟩ = j₀ := fun x ↦
          hg_inj _ _ (hno x.1) (hno x₀) (x.2.trans hx₀.symm)
        let φ : ((D.induce X).induce (c' ⁻¹' {b})).Hom ((D.induce S).induce (col ⁻¹' {j₀})) :=
          ⟨fun x ↦ ⟨⟨x.1.1, hXS x.1.2⟩, hsame x⟩, fun h ↦ by simpa [induce_adj] using h⟩
        exact φ.isAcyclic_of_codomain (hcol j₀)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : IsEmpty (c' ⁻¹' {b}) := hne ▸ inferInstanceAs (IsEmpty (∅ : Set X))
        exact isAcyclic_of_isEmpty _
  have hle : (n : ℕ∞) ≤ (n - 1 : ℕ) := hX.trans hcolX.echromaticNumber_le
  have hnat : n ≤ n - 1 := by exact_mod_cast hle
  omega

/-- **Heavy-graph clique-freeness**: if `s` satisfies `IsClusterGrowth`, `2 ≤ t`, and a finite
tournament `T` contains no `(t, s t)`-cluster, then its heavy graph `heavyGraph T s t` is
`t`-clique-free. -/
theorem isTournament_heavyGraph_cliqueFree [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {s : ℕ → ℕ} (hs : IsClusterGrowth s) {t : ℕ} (ht : 2 ≤ t)
    (hno : ¬ ∃ S : Set V, T.IsCluster t (s t) S) :
    (heavyGraph T s t).CliqueFree t := by
  cases nonempty_fintype V
  classical
  intro K hK
  let arcs : Finset (V × V) := K.offDiag.filter fun p ↦ T.Adj p.1 p.2
  have h_ex : ∀ p : arcs,
      ∃ C : Set V, C ⊆ T.arcNeighborSet p.1.1 p.1.2 ∧ T.IsCluster (t - 1) (s (t - 1)) C := by
    intro p
    have hp_mem : p.1 ∈ K.offDiag := (Finset.mem_filter.mp p.2).1
    have hp_adj : T.Adj p.1.1 p.1.2 := (Finset.mem_filter.mp p.2).2
    obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp_mem
    have hheavy_adj : (heavyGraph T s t).Adj p.1.1 p.1.2 := hK.isClique hp1 hp2 hpne
    have hheavy : IsHeavyArc T s t p.1.1 p.1.2 := by
      rcases (heavyGraph_adj_iff.mp hheavy_adj).2 with h | h
      · exact h
      · exact (hT.isOriented.not_adj_symm hp_adj h.1).elim
    exact hheavy.2
  choose C hC_sub hC_cl using h_ex
  let S : Set V := (K : Set V) ∪ ⋃ p ∈ (Finset.univ : Finset arcs), C p
  have harcs_card : arcs.card ≤ t ^ 2 := by
    calc
      arcs.card ≤ K.offDiag.card := Finset.card_filter_le _ _
      _ = K.card * K.card - K.card := Finset.offDiag_card K
      _ ≤ K.card * K.card := Nat.sub_le _ _
      _ = t ^ 2 := by rw [hK.card_eq, sq]
  have hS_card : S.ncard ≤ s t := by
    have h1 := Set.ncard_union_le (K : Set V) (⋃ p ∈ (Finset.univ : Finset arcs), C p)
    have h2 : (⋃ p ∈ (Finset.univ : Finset arcs), C p).ncard ≤ t ^ 2 * s (t - 1) := by
      calc
        (⋃ p ∈ (Finset.univ : Finset arcs), C p).ncard
          ≤ (Finset.univ : Finset arcs).card * s (t - 1) :=
            ncard_biUnion_le_mul Finset.univ C fun p _ ↦ (hC_cl p).2.2.1
        _ = arcs.card * s (t - 1) := by rw [Finset.card_univ, Fintype.card_coe]
        _ ≤ t ^ 2 * s (t - 1) := Nat.mul_le_mul_right (s (t - 1)) harcs_card
    have hK_ncard : (K : Set V).ncard = t := by
      rw [Set.ncard_coe_finset, hK.card_eq]
    have hgrowth := hs t (by omega)
    exact h1.trans (by rw [hK_ncard]; omega)
  have hS_chi : t ≤ (T.induce S).chromaticNumber := by
    by_contra hlt
    have hle : (T.induce S).chromaticNumber ≤ t - 1 := by omega
    obtain ⟨col, hcol⟩ := ((hT.induce S).chromaticNumber_le_iff_acyclicColorable).mp hle
    let f : K → Fin (t - 1) := fun x ↦ col ⟨x.1, Set.subset_union_left x.2⟩
    have hcard_lt : Fintype.card (Fin (t - 1)) < Fintype.card K := by
      rw [Fintype.card_fin, Fintype.card_coe, hK.card_eq]
      omega
    obtain ⟨x, y, hxy_ne, hxy_col⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy_ne (Subtype.ext h)
    have harc_pair : ∃ u v : V, ∃ (hu : u ∈ K) (hv : v ∈ K), T.Adj u v ∧
        col ⟨u, Set.subset_union_left hu⟩ = col ⟨v, Set.subset_union_left hv⟩ := by
      rcases hT.adj_or_adj hxy_val with huv | hvu
      · exact ⟨x.1, y.1, x.2, y.2, huv, hxy_col⟩
      · exact ⟨y.1, x.1, y.2, x.2, hvu, hxy_col.symm⟩
    obtain ⟨u, v, huK, hvK, huv, hcol_uv⟩ := harc_pair
    let a : Fin (t - 1) := col ⟨u, Set.subset_union_left huK⟩
    have hcol_v : col ⟨v, Set.subset_union_left hvK⟩ = a := hcol_uv.symm
    have huv_ne : u ≠ v := hT.isLoopless.ne_of_adj huv
    have hp_mem : (u, v) ∈ arcs :=
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨huK, hvK, huv_ne⟩, huv⟩
    let p : arcs := ⟨(u, v), hp_mem⟩
    have hCp_sub : C p ⊆ S :=
      (Set.subset_biUnion_of_mem (Finset.mem_univ p)).trans Set.subset_union_right
    obtain ⟨⟨w, hwC⟩, hcol_w⟩ :=
      exists_color_eq_of_le_echromaticNumber hCp_sub (by omega) hcol (hC_cl p).1 a
    have hw_arc : T.Adj v w ∧ T.Adj w u := mem_arcNeighborSet_iff.mp (hC_sub p hwC)
    let uS : col ⁻¹' {a} := ⟨⟨u, Set.subset_union_left huK⟩, rfl⟩
    let vS : col ⁻¹' {a} := ⟨⟨v, Set.subset_union_left hvK⟩, hcol_v⟩
    let wS : col ⁻¹' {a} := ⟨⟨w, hCp_sub hwC⟩, hcol_w⟩
    have h1 : ((T.induce S).induce (col ⁻¹' {a})).Adj uS vS := by simpa [induce_adj] using huv
    have h2 : ((T.induce S).induce (col ⁻¹' {a})).Adj vS wS := by simpa [induce_adj] using hw_arc.1
    have h3 : ((T.induce S).induce (col ⁻¹' {a})).Adj wS uS := by simpa [induce_adj] using hw_arc.2
    exact hcol a uS (((TransGen.single h1).tail h2).tail h3)
  have hS_ne : S.Nonempty := by
    have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
    exact (Finset.coe_nonempty.mpr hKne).mono Set.subset_union_left
  obtain ⟨C', hC'S, -, hC'sc, hC'chi⟩ :=
    exists_subset_isStronglyConnected_chromaticNumber_eq hT.isLoopless hS_ne
  refine hno ⟨C', (isCluster_iff_chromaticNumber hT.isLoopless).mpr ?_⟩
  exact ⟨hC'chi.symm ▸ hS_chi, (Set.ncard_le_ncard hC'S (Set.toFinite S)).trans hS_card, hC'sc⟩

/-- **Heavy-graph clique-number bound**: if `s` satisfies `IsClusterGrowth`, `2 ≤ t`, and a finite
tournament `T` contains no `(t, s t)`-cluster, then `(heavyGraph T s t).cliqueNum ≤ t - 1`. -/
theorem isTournament_heavyGraph_cliqueNum_le [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {s : ℕ → ℕ} (hs : IsClusterGrowth s) {t : ℕ} (ht : 2 ≤ t)
    (hno : ¬ ∃ S : Set V, T.IsCluster t (s t) S) :
    (heavyGraph T s t).cliqueNum ≤ t - 1 := by
  have hlt : (heavyGraph T s t).cliqueNum < t :=
    SimpleGraph.cliqueFree_iff_cliqueNum_lt.mp (isTournament_heavyGraph_cliqueFree hT hs ht hno)
  omega

/-- **Light-digraph independence-number bound**: if `s` satisfies `IsClusterGrowth`, `2 ≤ t`, and
a finite tournament `T` contains no `(t, s t)`-cluster, then
`(lightDigraph T s t).indepNum ≤ t - 1`. -/
theorem isTournament_lightDigraph_indepNum_le [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {s : ℕ → ℕ} (hs : IsClusterGrowth s) {t : ℕ} (ht : 2 ≤ t)
    (hno : ¬ ∃ S : Set V, T.IsCluster t (s t) S) :
    (lightDigraph T s t).indepNum ≤ t - 1 := by
  rw [indepNum_def, ← lightGraph_def]
  obtain ⟨I, hI⟩ := (lightGraph T s t).exists_isNIndepSet_indepNum
  have hcl : (heavyGraph T s t).IsClique (I : Set V) := by
    intro u hu v hv hne
    exact (isTournament_heavyGraph_adj_iff_not_lightGraph_adj hT hne).mpr (hI.isIndepSet hu hv hne)
  calc
    (lightGraph T s t).indepNum = I.card := hI.card_eq.symm
    _ ≤ (heavyGraph T s t).cliqueNum := hcl.card_le_cliqueNum
    _ ≤ t - 1 := isTournament_heavyGraph_cliqueNum_le hT hs ht hno

/-- **Light-arc neighborhood chromatic bound (ambient tournament)**: if every induced subtournament
of `T` avoiding `(t - 1, s (t - 1))`-clusters has chromatic number at most `M`, then the ambient
arc-neighborhood of every `(s, t)`-light arc has chromatic number at most `M`. Holds for all `t`
(vacuously when `t ≤ 1`). -/
theorem isTournament_chromaticNumber_induce_arcNeighborSet_le_of_isLightArc {T : Digraph V}
    (hT : T.IsTournament) {s : ℕ → ℕ} {t M : ℕ} {u v : V} (hlight : IsLightArc T s t u v)
    (hIH : ∀ U : Set V, (T.induce U).IsTournament →
      (¬ ∃ S : Set U, (T.induce U).IsCluster (t - 1) (s (t - 1)) S) →
      (T.induce U).chromaticNumber ≤ M) :
    (T.induce (T.arcNeighborSet u v)).chromaticNumber ≤ M :=
  hIH (T.arcNeighborSet u v) (hT.induce _) hlight.not_exists_isCluster_induce_arcNeighborSet

/-- **Light-arc neighborhood chromatic bound (light subdigraph)**: if every induced subtournament
of a finite tournament `T` avoiding `(t - 1, s (t - 1))`-clusters has chromatic number at most `M`,
then for every arc `(u, v)` of `lightDigraph T s t`, its arc-neighborhood in `lightDigraph T s t`
induces a subdigraph of chromatic number at most `M`. Holds for all `t` (vacuously when `t ≤ 1`).
-/
theorem isTournament_lightDigraph_arcNeighborSet_chromaticNumber_le [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {s : ℕ → ℕ} {t M : ℕ} {u v : V}
    (hlight : (lightDigraph T s t).Adj u v)
    (hIH : ∀ U : Set V, (T.induce U).IsTournament →
      (¬ ∃ S : Set U, (T.induce U).IsCluster (t - 1) (s (t - 1)) S) →
      (T.induce U).chromaticNumber ≤ M) :
    ((lightDigraph T s t).induce
      ((lightDigraph T s t).arcNeighborSet u v)).chromaticNumber ≤ M := by
  have h1 : (T.induce (T.arcNeighborSet u v)).chromaticNumber ≤ M :=
    isTournament_chromaticNumber_induce_arcNeighborSet_le_of_isLightArc hT hlight hIH
  have hsub : (lightDigraph T s t).arcNeighborSet u v ⊆ T.arcNeighborSet u v :=
    arcNeighborSet_mono (lightDigraph_le T s t) u v
  have hle : (lightDigraph T s t).induce ((lightDigraph T s t).arcNeighborSet u v) ≤
      T.induce ((lightDigraph T s t).arcNeighborSet u v) :=
    fun _ _ hadj ↦ induce_adj.mpr (lightDigraph_le T s t (induce_adj.mp hadj))
  exact (chromaticNumber_mono hle (hT.isLoopless.induce _)).trans
    ((chromaticNumber_induce_mono hT.isLoopless hsub).trans h1)

end HeavyLightClaims

end Papers.arxiv_2307_04446
