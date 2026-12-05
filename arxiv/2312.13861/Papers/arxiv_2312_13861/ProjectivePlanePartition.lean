module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Oleg Kruglov, Anna Mastikhina, Oleg Senkevich, Dmitry Sirotkin, and Stanislav Moiseev,
"Graph partition method based on finite projective planes", arXiv:2312.13861v1,
https://arxiv.org/abs/2312.13861v1. Original paper copyright (c) 2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2312_13861.PartitionMetrics
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.Configuration.MOLS
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.Combinatorics.Graph.Matching.Regular

/-!
# Finite Projective Plane (FPP) and Determined FPP Graph Partitioners

Formalization of the Finite Projective Plane (FPP) constrained graph partitioning method, its
replication-factor upper bound, Kőnig's perfect matching theorem for regular bipartite graphs and
projective-plane Levi graphs, the deterministic Determined FPP (DFPP) edge assignment, and the
worked Fano plane example over `ZMod 2` from Oleg Kruglov, Anna Mastikhina, Oleg Senkevich,
Dmitry Sirotkin, and Stanislav Moiseev, *Graph partition method based on finite projective planes*
(`arXiv:2312.13861v1`).

## Main declarations

- **Kőnig's perfect matching theorem for regular bipartite graphs**:
  - `Papers.arxiv_2312_13861.exists_isPerfectMatching_of_isBipartiteWith_of_isRegularOfDegree`,
    `Papers.arxiv_2312_13861.exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree`.
- **General projective-plane line family and FPP replication-factor bounds**:
  - `Papers.arxiv_2312_13861.projLineFinset`, `Papers.arxiv_2312_13861.projLineFinset_def`,
    `Papers.arxiv_2312_13861.mem_projLineFinset`,
    `Papers.arxiv_2312_13861.card_projLineFinset`,
    `Papers.arxiv_2312_13861.card_inter_projLineFinset_eq_one`,
    `Papers.arxiv_2312_13861.isIntersectingFamily_projLineFinset`,
    `Papers.arxiv_2312_13861.fpp_order_add_one_bounds`,
    `Papers.arxiv_2312_13861.fpp_replicationFactor_le_order_add_one`,
    `Papers.arxiv_2312_13861.fpp_replicationFactor_le_sqrt_add_one`.
- **Coordinate projective plane $\mathbb{P}^2(\mathbb{F}_{p^k})$ and prime-power FPP bounds**:
  - `Papers.arxiv_2312_13861.card_projectivePlane_galoisField`,
    `Papers.arxiv_2312_13861.fintypeCard_projectivePlane_galoisField`,
    `Papers.arxiv_2312_13861.order_projectivePlane_galoisField`,
    `Papers.arxiv_2312_13861.fppModLine`, `Papers.arxiv_2312_13861.fppModLine_def`,
    `Papers.arxiv_2312_13861.fppModLine_apply`,
    `Papers.arxiv_2312_13861.exists_fpp_partition_prime_pow`,
    `Papers.arxiv_2312_13861.exists_fpp_partition_mod_hash`,
    `Papers.arxiv_2312_13861.exists_fpp_edgePartition_fin`,
    `Papers.arxiv_2312_13861.triangleSubsets`, `Papers.arxiv_2312_13861.triangleSubsets_def`,
    `Papers.arxiv_2312_13861.mem_triangleSubsets`,
    `Papers.arxiv_2312_13861.k_zero_not_projectivePlane_and_triangle_bound`.
- **Determined FPP (DFPP) algorithm and Levi-graph perfect matchings**:
  - `Papers.arxiv_2312_13861.exists_isPerfectMatching_leviGraph`,
    `Papers.arxiv_2312_13861.exists_incident_equiv_of_projectivePlane`,
    `Papers.arxiv_2312_13861.dfppAssign`, `Papers.arxiv_2312_13861.dfppAssign_def`,
    `Papers.arxiv_2312_13861.dfppAssign_mk_of_eq`, `Papers.arxiv_2312_13861.dfppAssign_mk_of_ne`,
    `Papers.arxiv_2312_13861.dfppAssign_eq_of_forall_eq`,
    `Papers.arxiv_2312_13861.dfppAssign_same_line_eq`,
    `Papers.arxiv_2312_13861.isConstrainedAssignment_dfppAssign`,
    `Papers.arxiv_2312_13861.dfppAssign_replicationFactor_le`,
    `Papers.arxiv_2312_13861.dfppAssign_replicationFactor_le_sqrt_add_one`,
    `Papers.arxiv_2312_13861.exists_dfpp_partition_prime_pow`.
- **Section 2.4 worked Fano plane example over `ZMod 2`**:
  - `Papers.arxiv_2312_13861.fanoPointVec`, `Papers.arxiv_2312_13861.fanoPointVec_def`,
    `Papers.arxiv_2312_13861.fanoPointEquiv`,
    `Papers.arxiv_2312_13861.instFintypeProjectivePlaneZMod2`,
    `Papers.arxiv_2312_13861.fanoLineVec`, `Papers.arxiv_2312_13861.fanoLineVec_def`,
    `Papers.arxiv_2312_13861.fanoLineEquiv`,
    `Papers.arxiv_2312_13861.fanoIncidentEquiv`, `Papers.arxiv_2312_13861.fanoIncidentEquiv_mem`,
    `Papers.arxiv_2312_13861.fanoExampleGraph`, `Papers.arxiv_2312_13861.fanoExampleGraph_adj`,
    `Papers.arxiv_2312_13861.instDecidableRelFanoExampleGraphAdj`,
    `Papers.arxiv_2312_13861.fanoExampleAssign`, `Papers.arxiv_2312_13861.fanoExamplePartition`,
    `Papers.arxiv_2312_13861.fanoExample_isConstrainedAssignment`,
    `Papers.arxiv_2312_13861.fanoExample_isEdgePartition`,
    `Papers.arxiv_2312_13861.fanoExample_replicationFactor_eq`,
    `Papers.arxiv_2312_13861.fanoExample_replicationFactor_lt_sqrt_seven`.

## Source correspondence

`FPP_graph_partition_article.tex` (`arXiv:2312.13861v1`):
- Section 1.1 (projective planes over $\mathbb{F}_q$, lines 132–166):
  `Papers.arxiv_2312_13861.card_projectivePlane_galoisField`,
  `Papers.arxiv_2312_13861.order_projectivePlane_galoisField`,
  `Papers.arxiv_2312_13861.card_projLineFinset`,
  `Papers.arxiv_2312_13861.card_inter_projLineFinset_eq_one`.
- Section 2.1 (FPP partitioning algorithm, lines 334–366):
  `Papers.arxiv_2312_13861.projLineFinset`,
  `Papers.arxiv_2312_13861.isIntersectingFamily_projLineFinset`,
  `Papers.arxiv_2312_13861.fppModLine`,
  `Papers.arxiv_2312_13861.exists_fpp_partition_mod_hash`.
- Section 2.2 (Theorem 2.1, lines 369–391):
  `Papers.arxiv_2312_13861.fpp_order_add_one_bounds`,
  `Papers.arxiv_2312_13861.fpp_replicationFactor_le_order_add_one`,
  `Papers.arxiv_2312_13861.fpp_replicationFactor_le_sqrt_add_one`,
  `Papers.arxiv_2312_13861.exists_fpp_partition_prime_pow`,
  `Papers.arxiv_2312_13861.exists_fpp_edgePartition_fin`.
- Section 2.3 (Determined FPP and Kőnig's perfect matching theorem, lines 397–413):
  `Papers.arxiv_2312_13861.exists_isPerfectMatching_of_isBipartiteWith_of_isRegularOfDegree`,
  `Papers.arxiv_2312_13861.exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree`,
  `Papers.arxiv_2312_13861.exists_isPerfectMatching_leviGraph`,
  `Papers.arxiv_2312_13861.exists_incident_equiv_of_projectivePlane`,
  `Papers.arxiv_2312_13861.dfppAssign`,
  `Papers.arxiv_2312_13861.isConstrainedAssignment_dfppAssign`,
  `Papers.arxiv_2312_13861.dfppAssign_replicationFactor_le`,
  `Papers.arxiv_2312_13861.dfppAssign_same_line_eq`,
  `Papers.arxiv_2312_13861.exists_dfpp_partition_prime_pow`.
- Section 2.4 (Fano plane worked example, lines 414–461):
  `Papers.arxiv_2312_13861.fanoPointEquiv`, `Papers.arxiv_2312_13861.fanoLineEquiv`,
  `Papers.arxiv_2312_13861.fanoIncidentEquiv`, `Papers.arxiv_2312_13861.fanoExampleGraph`,
  `Papers.arxiv_2312_13861.fanoExampleAssign`, `Papers.arxiv_2312_13861.fanoExamplePartition`,
  `Papers.arxiv_2312_13861.fanoExample_replicationFactor_eq`,
  `Papers.arxiv_2312_13861.fanoExample_replicationFactor_lt_sqrt_seven`.

## Formalization notes

Theorem 2.1 (lines 373–391) states the FPP partition bound for $n = p^{2k} + p^k + 1$ with a prime
$p$ and non-negative integer $k$. For $k \ge 1$ ($q = p^k$ a prime power), the coordinate projective
plane $\mathbb{P}^2(\mathbb{F}_{p^k})$ has order $p^k$, $n = p^{2k} + p^k + 1$ points and lines,
and line size $p^k + 1$. At $k = 0$, $p^0 = 1$ is not the order of any finite field or
nondegenerate projective plane (`Configuration.not_existsFiniteProjectivePlane_one`, since every
finite projective plane satisfies `1 < order`), while a $3$-element triangle configuration realizes
$n = 3 = p^{2 \cdot 0} + p^0 + 1$ intersecting $2$-element subsets of size $2 = p^0 + 1$
(`Papers.arxiv_2312_13861.k_zero_not_projectivePlane_and_triangle_bound`).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2312_13861

/-- **Kőnig's theorem for regular bipartite simple graphs.** Every finite `k`-regular (`0 < k`)
simple graph admitting a bipartition `IsBipartiteWith s t` has a perfect matching. -/
theorem exists_isPerfectMatching_of_isBipartiteWith_of_isRegularOfDegree
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {s t : Set V} (hbip : G.IsBipartiteWith s t) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  cases nonempty_fintype V
  let H := Graph.ofSimpleGraph G
  have hcov : ∀ v : V, v ∈ s ∨ v ∈ t := fun v ↦ by
    have hdeg : 0 < G.degree v := by rw [hreg v]; exact hk
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    rcases hbip.mem_of_adj hadj with ⟨hvs, _⟩ | ⟨hvt, _⟩
    · exact Or.inl hvs
    · exact Or.inr hvt
  let L : Finset H.vertexSet := Finset.univ.filter (fun x : H.vertexSet ↦ x.1 ∈ s)
  let R : Finset H.vertexSet := Finset.univ.filter (fun x : H.vertexSet ↦ x.1 ∈ t)
  have hLs : Subtype.val '' (L : Set H.vertexSet) = s := by
    ext v
    simp [L, H]
  have hRt : Subtype.val '' (R : Set H.vertexSet) = t := by
    ext v
    simp [R, H]
  have hLR : H.IsBipartition L R := by
    refine (SimpleGraph.isBipartition_ofSimpleGraph_iff G L R).mpr ⟨?_, ?_⟩
    · rw [hLs, hRt]
      exact hbip
    · rw [hLs, hRt]
      exact Set.eq_univ_iff_forall.mpr hcov
  have hregH : H.IsRegularOfDegree k := (Graph.isRegularOfDegree_ofSimpleGraph_iff).mpr hreg
  have hfinE : Finite H.edgeSet := by
    change Finite G.edgeSet
    infer_instance
  obtain ⟨M, hM⟩ := Graph.IsBipartition.exists_isPerfectMatching hLR hk.ne' hregH
  let M' : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ s(u, v) ∈ Subtype.val '' M
      adj_sub := fun {u v} ⟨e, _, he⟩ ↦ by
        have heG : (e : Sym2 V) ∈ G.edgeSet := e.2
        rwa [← SimpleGraph.mem_edgeSet, ← he]
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun {u v} h ↦ by rwa [Sym2.eq_swap (a := v) (b := u)]⟩ }
  refine ⟨M', SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun u ↦ ?_⟩
  obtain ⟨e, ⟨heM, heu⟩, he_uniq⟩ := hM.existsUnique_inc ⟨u, Set.mem_univ u⟩
  have heu' : H.Inc e u := heu
  obtain ⟨v, huv_link⟩ := heu'
  rw [Graph.ofSimpleGraph_isLink] at huv_link
  have huv_sym : (e : Sym2 V) = s(u, v) := huv_link.1
  refine ⟨v, ⟨e, heM, huv_sym⟩, fun w ⟨f, hfM, hfw⟩ ↦ ?_⟩
  have hf_link : H.IsLink f u w := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨hfw, f.2⟩
  have hfu : H.Inc f u := ⟨w, hf_link⟩
  have hfe : f = e := he_uniq f ⟨hfM, hfu⟩
  have hsw : s(u, w) = s(u, v) := hfw.symm.trans ((congrArg Subtype.val hfe).trans huv_sym)
  rcases Sym2.eq_iff.mp hsw with ⟨_, hvw⟩ | ⟨huv, hwu⟩
  · exact hvw
  · exact hwu.trans huv

/-- **Kőnig's theorem for regular bipartite simple graphs (`IsBipartite` form).** Every finite
`k`-regular (`0 < k`) bipartite simple graph admits a perfect matching. -/
theorem exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hbip : G.IsBipartite) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  exact exists_isPerfectMatching_of_isBipartiteWith_of_isRegularOfDegree hst hreg hk

/-! ### 1. General Projective-Plane Line Family and FPP Bounds -/

/-- The finite set of points incident with a line `l` in a finite point-line configuration
`(P, L)`. -/
noncomputable def projLineFinset (P : Type*) [Fintype P] {L : Type*} [Membership P L] (l : L) :
    Finset P :=
  @Finset.filter P (· ∈ l) (Classical.decPred (· ∈ l)) Finset.univ

/-- Definitional expansion of `Papers.arxiv_2312_13861.projLineFinset`. -/
theorem projLineFinset_def (P : Type*) [Fintype P] {L : Type*} [Membership P L] (l : L) :
    projLineFinset P l =
      @Finset.filter P (· ∈ l) (Classical.decPred (· ∈ l)) Finset.univ := rfl

/-- Membership characterization for `Papers.arxiv_2312_13861.projLineFinset`. -/
@[simp, grind =]
theorem mem_projLineFinset {P L : Type*} [Fintype P] [Membership P L] {l : L} {p : P} :
    p ∈ projLineFinset P l ↔ p ∈ l := by
  rw [projLineFinset_def]
  simp

/-- Every line in a finite projective plane contains `order P L + 1` points. -/
theorem card_projLineFinset {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Finite L] (l : L) :
    (projLineFinset P l).card = Configuration.ProjectivePlane.order P L + 1 := by
  classical
  have hcard : (projLineFinset P l).card = Fintype.card {p : P // p ∈ l} := by
    rw [Fintype.card_subtype]
    congr 1
  rw [hcard, ← Nat.card_eq_fintype_card]
  exact Configuration.ProjectivePlane.pointCount_eq P l

/-- Any two distinct lines in a finite projective plane intersect in a unique point. -/
theorem card_inter_projLineFinset_eq_one {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [DecidableEq P]
    {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    (projLineFinset P l₁ ∩ projLineFinset P l₂).card = 1 := by
  obtain ⟨p, hp, huniq⟩ := Configuration.HasPoints.existsUnique_point P L l₁ l₂ hne
  rw [Finset.card_eq_one]
  refine ⟨p, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun q hq ↦ ?_⟩⟩
  · simp [hp]
  · simp only [Finset.mem_inter, mem_projLineFinset] at hq
    exact huniq q hq

/-- The line family `projLineFinset P` of a finite projective plane is intersecting. -/
theorem isIntersectingFamily_projLineFinset {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] :
    IsIntersectingFamily (projLineFinset P (L := L)) := by
  intro l₁ l₂
  by_cases hne : l₁ = l₂
  · subst hne
    have h3 : 3 ≤ ENat.card {p : P // p ∈ l₁} :=
      Configuration.ProjectivePlane.three_le_enatCard_pointsOn l₁
    have hne_pt : Nonempty {p : P // p ∈ l₁} :=
      (ENat.one_le_card_iff_nonempty _).mp (le_trans (by decide) h3)
    obtain ⟨p, hp⟩ := hne_pt
    exact ⟨p, mem_projLineFinset.mpr hp, mem_projLineFinset.mpr hp⟩
  · have hax := Configuration.HasPoints.mkPoint_ax (P := P) hne
    exact ⟨Configuration.HasPoints.mkPoint hne,
      mem_projLineFinset.mpr hax.1, mem_projLineFinset.mpr hax.2⟩

/-- Arithmetic comparison between `q`, `q + 1`, and `Real.sqrt n` when `n = q ^ 2 + q + 1`. -/
theorem fpp_order_add_one_bounds {q n : ℕ} (hn : n = q ^ 2 + q + 1) :
    (q : ℝ) ≤ Real.sqrt (n : ℝ) ∧ Real.sqrt (n : ℝ) ≤ (q : ℝ) + 1 ∧
      (q : ℝ) + 1 ≤ Real.sqrt (n : ℝ) + 1 := by
  have hqn : ((q : ℝ) ^ 2) ≤ (n : ℝ) := by
    have hnat : q ^ 2 ≤ n := by omega
    exact_mod_cast hnat
  have hnq : (n : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by
    have hnat : n ≤ (q + 1) ^ 2 := by
      have hsq : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      omega
    exact_mod_cast hnat
  have h1 : (q : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc
      (q : ℝ) = Real.sqrt ((q : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg q)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hqn
  have h2 : Real.sqrt (n : ℝ) ≤ (q : ℝ) + 1 := by
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (((q : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hnq
      _ = (q : ℝ) + 1 := Real.sqrt_sq (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
  exact ⟨h1, h2, by linarith⟩

/-- Any constrained assignment into the line family of a finite projective plane `(P, L)` has
replication factor at most `order P L + 1`. -/
theorem fpp_replicationFactor_le_order_add_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [DecidableEq P] [Finite L]
    (ψ : V → L) (part : G.edgeSet → P)
    (hpart : IsConstrainedAssignment (projLineFinset P) ψ part) :
    replicationFactor V (edgePartitionOfFun G part) ≤
      (Configuration.ProjectivePlane.order P L : ℝ) + 1 := by
  refine replicationFactor_le_of_isConstrainedAssignment hpart fun l ↦ ?_
  rw [card_projLineFinset]
  push_cast
  rfl

/-- Any constrained assignment into the line family of a finite projective plane `(P, L)` has
replication factor at most `Real.sqrt (Fintype.card P) + 1`. -/
theorem fpp_replicationFactor_le_sqrt_add_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [DecidableEq P] [Finite L]
    (ψ : V → L) (part : G.edgeSet → P)
    (hpart : IsConstrainedAssignment (projLineFinset P) ψ part) :
    replicationFactor V (edgePartitionOfFun G part) ≤ Real.sqrt (Fintype.card P : ℝ) + 1 := by
  have hle := fpp_replicationFactor_le_order_add_one G ψ part hpart
  have hb := (fpp_order_add_one_bounds (Configuration.ProjectivePlane.card_points P L)).2.2
  exact hle.trans hb

/-! ### 2. Coordinate Projective Plane `ℙ²(𝔽_{p^k})` and Theorem 2.1 -/

/-- For any prime `p` and `k ≠ 0`, the coordinate projective plane over `GaloisField p k` has
`p ^ (2 * k) + p ^ k + 1` points (and lines). -/
theorem card_projectivePlane_galoisField {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0) :
    Nat.card (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) = p ^ (2 * k) + p ^ k + 1 := by
  rw [Projectivization.card_of_finrank (GaloisField p k) (Fin 3 → GaloisField p k)
    (n := 3) (by simp), GaloisField.card p k hk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  rw [← pow_mul, mul_comm k 2]
  ring

/-- `Fintype.card` version of `Papers.arxiv_2312_13861.card_projectivePlane_galoisField`. -/
theorem fintypeCard_projectivePlane_galoisField {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    [Fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))] :
    Fintype.card (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) = p ^ (2 * k) + p ^ k + 1 :=
  Nat.card_eq_fintype_card.symm.trans (card_projectivePlane_galoisField hk)

/-- For any prime `p` and `k ≠ 0`, the coordinate projective plane over `GaloisField p k` has
projective order `p ^ k`. -/
theorem order_projectivePlane_galoisField {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    [Configuration.ProjectivePlane (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
      (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))] :
    Configuration.ProjectivePlane.order
        (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
        (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) = p ^ k := by
  cases nonempty_fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
  have h1 := fintypeCard_projectivePlane_galoisField (p := p) hk
  have h2 := Configuration.ProjectivePlane.card_points
    (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
    (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
  rw [h1] at h2
  have hsq : p ^ (2 * k) = (p ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [hsq] at h2
  set ord := Configuration.ProjectivePlane.order
    (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
    (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
  rcases lt_trichotomy ord (p ^ k) with hlt | heq | hgt
  · have hlt2 : ord ^ 2 < (p ^ k) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  · exact heq
  · have hlt2 : (p ^ k) ^ 2 < ord ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
    omega

/-- Modular vertex-to-line hashing map `v ↦ eL ⟨hash v % n, ...⟩` (`ψ(v) = hash v mod n`). -/
def fppModLine {V L : Type*} {n : ℕ} (hn : 0 < n) (eL : Fin n ≃ L) (hash : V → ℕ) (v : V) : L :=
  eL ⟨hash v % n, Nat.mod_lt (hash v) hn⟩

/-- Definitional expansion of `Papers.arxiv_2312_13861.fppModLine`. -/
theorem fppModLine_def {V L : Type*} {n : ℕ} (hn : 0 < n) (eL : Fin n ≃ L) (hash : V → ℕ) :
    fppModLine hn eL hash = fun v ↦ eL ⟨hash v % n, Nat.mod_lt (hash v) hn⟩ := rfl

/-- Evaluation of `Papers.arxiv_2312_13861.fppModLine` at a vertex `v`. -/
@[simp, grind =]
theorem fppModLine_apply {V L : Type*} {n : ℕ} (hn : 0 < n) (eL : Fin n ≃ L) (hash : V → ℕ)
    (v : V) :
    fppModLine hn eL hash v = eL ⟨hash v % n, Nat.mod_lt (hash v) hn⟩ := rfl

/-- **FPP partitioning bound over `ℙ²(𝔽_{p^k})`.** For any prime `p` (`[Fact p.Prime]`),
`k ≠ 0`, `n = p ^ (2 * k) + p ^ k + 1`, and arbitrary vertex-to-line map `ψ`, there exists a
constrained edge assignment into `ℙ (GaloisField p k) (Fin 3 → GaloisField p k)` achieving
replication factor at most `p ^ k + 1` (and at most `Real.sqrt n + 1`, with
`Real.sqrt n ≤ p ^ k + 1`). -/
theorem exists_fpp_partition_prime_pow {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {p k n : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    (hn : n = p ^ (2 * k) + p ^ k + 1)
    [Fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))]
    [DecidableEq (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))]
    (ψ : V → ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) :
    ∃ part : G.edgeSet → ℙ (GaloisField p k) (Fin 3 → GaloisField p k),
      IsConstrainedAssignment
          (projLineFinset (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))) ψ part ∧
        replicationFactor V (edgePartitionOfFun G part) ≤ (p ^ k : ℝ) + 1 ∧
        replicationFactor V (edgePartitionOfFun G part) ≤ Real.sqrt (n : ℝ) + 1 ∧
        Real.sqrt (n : ℝ) ≤ (p ^ k : ℝ) + 1 := by
  let _ := Configuration.ofField.projectivePlane (GaloisField p k)
  obtain ⟨part, hpart⟩ := exists_constrainedAssignment
    (G := G) (isIntersectingFamily_projLineFinset
      (P := ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
      (L := ℙ (GaloisField p k) (Fin 3 → GaloisField p k))) ψ
  have hrf_ord : replicationFactor V (edgePartitionOfFun G part) ≤ (p ^ k : ℝ) + 1 := by
    have h := fpp_replicationFactor_le_order_add_one G ψ part hpart
    rw [order_projectivePlane_galoisField hk] at h
    exact_mod_cast h
  have hn' : n = (p ^ k) ^ 2 + p ^ k + 1 := by
    rw [hn, ← pow_mul, mul_comm 2 k]
  have hb := fpp_order_add_one_bounds hn'
  refine ⟨part, hpart, hrf_ord, hrf_ord.trans (by exact_mod_cast hb.2.2), by exact_mod_cast hb.2.1⟩

/-- **FPP partitioning bound under modular vertex hashing.** Specializes
`Papers.arxiv_2312_13861.exists_fpp_partition_prime_pow` to the modular hash map
`fppModLine hn_pos eL hash`. -/
theorem exists_fpp_partition_mod_hash {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {p k n : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    (hn : n = p ^ (2 * k) + p ^ k + 1)
    [Fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))]
    [DecidableEq (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))]
    (hn_pos : 0 < n) (eL : Fin n ≃ ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
    (hash : V → ℕ) :
    ∃ part : G.edgeSet → ℙ (GaloisField p k) (Fin 3 → GaloisField p k),
      IsConstrainedAssignment
          (projLineFinset (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)))
          (fppModLine hn_pos eL hash) part ∧
        replicationFactor V (edgePartitionOfFun G part) ≤ (p ^ k : ℝ) + 1 ∧
        replicationFactor V (edgePartitionOfFun G part) ≤ Real.sqrt (n : ℝ) + 1 ∧
        Real.sqrt (n : ℝ) ≤ (p ^ k : ℝ) + 1 :=
  exists_fpp_partition_prime_pow G hk hn (fppModLine hn_pos eL hash)

/-- **FPP edge partition into `n = p ^ (2 * k) + p ^ k + 1` parts (`Fin n` form).** For any finite
nonempty graph `G`, prime `p`, `k ≠ 0`, and `n = p ^ (2 * k) + p ^ k + 1`, there exists an edge
partition `E : Fin n → Finset (Sym2 V)` of `G` with replication factor at most `p ^ k + 1` and at
most `Real.sqrt n + 1`, where `Real.sqrt n ≤ p ^ k + 1`. -/
theorem exists_fpp_edgePartition_fin {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {p k n : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hn : n = p ^ (2 * k) + p ^ k + 1) :
    ∃ E : Fin n → Finset (Sym2 V),
      IsEdgePartition G E ∧
        replicationFactor V E ≤ (p ^ k : ℝ) + 1 ∧
        replicationFactor V E ≤ Real.sqrt (n : ℝ) + 1 ∧
        Real.sqrt (n : ℝ) ≤ (p ^ k : ℝ) + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  cases nonempty_fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
  have hcard : Fintype.card (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) = n :=
    (fintypeCard_projectivePlane_galoisField hk).trans hn.symm
  let e : ℙ (GaloisField p k) (Fin 3 → GaloisField p k) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hn_pos : 0 < n := by omega
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨part, -, hrf1, hrf2, hsqrt⟩ :=
    exists_fpp_partition_mod_hash G hk hn hn_pos e.symm (fun v ↦ (eV v).val)
  let E : Fin n → Finset (Sym2 V) := edgePartitionOfFun G (e ∘ part)
  have hE_part : IsEdgePartition G E := isEdgePartition_edgePartitionOfFun G (e ∘ part)
  have hverts : ∀ v : V,
      (vertexParts E v).card ≤ (vertexParts (edgePartitionOfFun G part) v).card := by
    intro v
    have himg : vertexParts E v = (vertexParts (edgePartitionOfFun G part) v).image e := by
      ext i
      dsimp only [E]
      simp only [mem_vertexParts, mem_edgeVerts, mem_edgePartitionOfFun, Finset.mem_image]
      constructor
      · rintro ⟨s, ⟨hs, hsi⟩, hvs⟩
        exact ⟨part ⟨s, hs⟩, ⟨s, ⟨hs, rfl⟩, hvs⟩, hsi⟩
      · rintro ⟨x, ⟨s, ⟨hs, rfl⟩, hvs⟩, rfl⟩
        exact ⟨s, ⟨hs, rfl⟩, hvs⟩
    rw [himg]
    exact Finset.card_image_le
  have hrf_eq : replicationFactor V E ≤ replicationFactor V (edgePartitionOfFun G part) := by
    rw [replicationFactor_eq_avg_vertexParts, replicationFactor_eq_avg_vertexParts]
    gcongr with v
    exact hverts v
  exact ⟨E, hE_part, hrf_eq.trans hrf1, hrf_eq.trans hrf2, hsqrt⟩

/-- The `3`-element triangle subset family on `Fin 3` (`i ↦ Finset.univ.erase i`), realizing `n = 3`
intersecting `2`-element subsets at the degenerate `k = 0` boundary (`p ^ 0 = 1`). -/
def triangleSubsets (i : Fin 3) : Finset (Fin 3) :=
  Finset.univ.erase i

/-- Definitional expansion of `Papers.arxiv_2312_13861.triangleSubsets`. -/
theorem triangleSubsets_def (i : Fin 3) :
    triangleSubsets i = Finset.univ.erase i := rfl

/-- Membership characterization for `Papers.arxiv_2312_13861.triangleSubsets`. -/
@[simp, grind =]
theorem mem_triangleSubsets {i j : Fin 3} : j ∈ triangleSubsets i ↔ j ≠ i := by
  simp [triangleSubsets]

/-- Degenerate `k = 0` boundary witness: no finite projective plane of order `p ^ 0 = 1` exists,
while for `n = p ^ (2 * 0) + p ^ 0 + 1 = 3` the `3`-element triangle subset family has pairwise
intersections of size `1` and subset size `2 = p ^ 0 + 1`. -/
theorem k_zero_not_projectivePlane_and_triangle_bound (p : ℕ) :
    ¬ Configuration.ExistsFiniteProjectivePlane (p ^ 0) ∧
      p ^ (2 * 0) + p ^ 0 + 1 = 3 ∧
      IsIntersectingFamily triangleSubsets ∧
      (∀ i j : Fin 3, i ≠ j → (triangleSubsets i ∩ triangleSubsets j).card = 1) ∧
      (∀ i : Fin 3, (triangleSubsets i).card = p ^ 0 + 1) := by
  refine ⟨?_, by simp, ?_, ?_, ?_⟩
  · simpa [pow_zero] using Configuration.not_existsFiniteProjectivePlane_one
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp_all [triangleSubsets]
  · intro i
    fin_cases i <;> simp [triangleSubsets]

/-! ### 3. Determined FPP Algorithm and Levi-Graph Perfect Matchings -/

/-- **Kőnig's theorem for projective-plane Levi graphs.** The Levi incidence graph of any finite
projective plane admits a perfect matching. -/
theorem exists_isPerfectMatching_leviGraph {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] :
    ∃ M : (Configuration.leviGraph P L).Subgraph, M.IsPerfectMatching := by
  classical
  let _ : (Configuration.leviGraph P L).LocallyFinite := fun v ↦ Fintype.ofFinite _
  exact exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree
    (Configuration.isBipartite_leviGraph P L)
    (Configuration.ProjectivePlane.isRegularOfDegree_leviGraph)
    (Nat.succ_pos _)

/-- Every finite projective plane admits a bijection `ϕ : L ≃ P` selecting an incident point
`ϕ l ∈ l` on each line. -/
theorem exists_incident_equiv_of_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] :
    ∃ ϕ : L ≃ P, ∀ l : L, ϕ l ∈ l := by
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_leviGraph (P := P) (L := L)
  have huniq : ∀ u : P ⊕ L, ∃! v : P ⊕ L, M.Adj u v :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  have hinr : ∀ l : L, ∃ p : P, M.Adj (Sum.inr l) (Sum.inl p) := fun l ↦ by
    obtain ⟨w, hw, _⟩ := huniq (Sum.inr l)
    rcases w with p | l'
    · exact ⟨p, hw⟩
    · exact False.elim (Configuration.not_leviGraph_adj_inr_inr (M.adj_sub hw))
  have hinl : ∀ p : P, ∃ l : L, M.Adj (Sum.inl p) (Sum.inr l) := fun p ↦ by
    obtain ⟨w, hw, _⟩ := huniq (Sum.inl p)
    rcases w with p' | l
    · exact False.elim (Configuration.not_leviGraph_adj_inl_inl (M.adj_sub hw))
    · exact ⟨l, hw⟩
  let toFun : L → P := fun l ↦ Classical.choose (hinr l)
  let invFun : P → L := fun p ↦ Classical.choose (hinl p)
  have htoFun : ∀ l : L, M.Adj (Sum.inr l) (Sum.inl (toFun l)) :=
    fun l ↦ Classical.choose_spec (hinr l)
  have hinvFun : ∀ p : P, M.Adj (Sum.inl p) (Sum.inr (invFun p)) :=
    fun p ↦ Classical.choose_spec (hinl p)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun l ↦ ?_⟩
  · intro l
    have h1 := (htoFun l).symm
    have h2 := hinvFun (toFun l)
    exact Sum.inr.inj ((huniq (Sum.inl (toFun l))).unique h2 h1)
  · intro p
    have h1 := (hinvFun p).symm
    have h2 := htoFun (invFun p)
    exact Sum.inl.inj ((huniq (Sum.inr (invFun p))).unique h2 h1)
  · exact Configuration.leviGraph_adj_inr_inl.mp (M.adj_sub (htoFun l))

/-- Deterministic FPP edge assignment (`dfpp`): an edge `s(u, v)` is assigned to `ϕ (ψ u)` if
`ψ u = ψ v`, and to the unique intersection point of `ψ u` and `ψ v` otherwise. -/
noncomputable def dfppAssign {V P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (G : SimpleGraph V) (ϕ : L ≃ P) (ψ : V → L) (e : G.edgeSet) : P :=
  let _ := Classical.decEq L
  Sym2.lift ⟨fun u v ↦ if h : ψ u = ψ v then ϕ (ψ u) else Configuration.HasPoints.mkPoint h,
    fun u v ↦ by
      dsimp only
      split_ifs with h1 h2 h2
      · rw [h1]
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · have hax1 := Configuration.HasPoints.mkPoint_ax (P := P) h1
        have hax2 := Configuration.HasPoints.mkPoint_ax (P := P) h2
        exact Configuration.PartialLinear.eq_of_ne_line h1 hax1.1 hax2.2 hax1.2 hax2.1⟩
    (e : Sym2 V)

/-- Definitional expansion of `Papers.arxiv_2312_13861.dfppAssign`. -/
theorem dfppAssign_def {V P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (G : SimpleGraph V) (ϕ : L ≃ P) (ψ : V → L) (e : G.edgeSet) :
    dfppAssign G ϕ ψ e =
      let _ := Classical.decEq L
      Sym2.lift ⟨fun u v ↦ if h : ψ u = ψ v then ϕ (ψ u) else Configuration.HasPoints.mkPoint h,
        fun u v ↦ by
          dsimp only
          split_ifs with h1 h2 h2
          · rw [h1]
          · exact False.elim (h2 h1.symm)
          · exact False.elim (h1 h2.symm)
          · have hax1 := Configuration.HasPoints.mkPoint_ax (P := P) h1
            have hax2 := Configuration.HasPoints.mkPoint_ax (P := P) h2
            exact Configuration.PartialLinear.eq_of_ne_line h1 hax1.1 hax2.2 hax1.2 hax2.1⟩
        (e : Sym2 V) := rfl

/-- Evaluation of `Papers.arxiv_2312_13861.dfppAssign` on an edge `s(u, v)` with `ψ u = ψ v`. -/
@[simp, grind =]
theorem dfppAssign_mk_of_eq {V P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    {G : SimpleGraph V} (ϕ : L ≃ P) (ψ : V → L) {u v : V} (he : s(u, v) ∈ G.edgeSet)
    (h : ψ u = ψ v) :
    dfppAssign G ϕ ψ ⟨s(u, v), he⟩ = ϕ (ψ u) := by
  rw [dfppAssign_def]
  change (let _ := Classical.decEq L;
    if h' : ψ u = ψ v then ϕ (ψ u) else Configuration.HasPoints.mkPoint h') = ϕ (ψ u)
  dsimp only
  split_ifs
  · rfl

/-- Evaluation of `Papers.arxiv_2312_13861.dfppAssign` on an edge `s(u, v)` with `ψ u ≠ ψ v`. -/
@[simp, grind =]
theorem dfppAssign_mk_of_ne {V P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    {G : SimpleGraph V} (ϕ : L ≃ P) (ψ : V → L) {u v : V} (he : s(u, v) ∈ G.edgeSet)
    (h : ψ u ≠ ψ v) :
    dfppAssign G ϕ ψ ⟨s(u, v), he⟩ = Configuration.HasPoints.mkPoint h := by
  rw [dfppAssign_def]
  change (let _ := Classical.decEq L;
    if h' : ψ u = ψ v then ϕ (ψ u) else Configuration.HasPoints.mkPoint h') =
    Configuration.HasPoints.mkPoint h
  dsimp only
  split_ifs
  · contradiction
  · rfl

/-- If both endpoints of an edge `e` map to the same line `l`, `dfppAssign` assigns `e` to `ϕ l`. -/
theorem dfppAssign_eq_of_forall_eq {V P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {G : SimpleGraph V} (ϕ : L ≃ P) (ψ : V → L)
    {e : G.edgeSet} {l : L} (hl : ∀ v ∈ (e : Sym2 V), ψ v = l) :
    dfppAssign G ϕ ψ e = ϕ l := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hu : ψ u = l := hl u (Sym2.mem_mk_left u v)
    have hv : ψ v = l := hl v (Sym2.mem_mk_right u v)
    rw [dfppAssign_mk_of_eq ϕ ψ hs (hu.trans hv.symm), hu]

/-- Any two edges whose endpoints all map to the same line `l` receive the same partition under
`dfppAssign`. -/
theorem dfppAssign_same_line_eq {V P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {G : SimpleGraph V} (ϕ : L ≃ P) (ψ : V → L)
    {e₁ e₂ : G.edgeSet} {l : L} (hl₁ : ∀ v ∈ (e₁ : Sym2 V), ψ v = l)
    (hl₂ : ∀ v ∈ (e₂ : Sym2 V), ψ v = l) :
    dfppAssign G ϕ ψ e₁ = dfppAssign G ϕ ψ e₂ :=
  (dfppAssign_eq_of_forall_eq ϕ ψ hl₁).trans (dfppAssign_eq_of_forall_eq ϕ ψ hl₂).symm

/-- When `∀ l, ϕ l ∈ l`, the deterministic assignment `dfppAssign G ϕ ψ` is constrained by
`projLineFinset P`. -/
theorem isConstrainedAssignment_dfppAssign {V P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] (G : SimpleGraph V) (ϕ : L ≃ P)
    (hϕ : ∀ l : L, ϕ l ∈ l) (ψ : V → L) :
    IsConstrainedAssignment (projLineFinset P) ψ (dfppAssign G ϕ ψ) := by
  intro e v hv
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    change v ∈ s(a, b) at hv
    by_cases hab : ψ a = ψ b
    · rw [dfppAssign_mk_of_eq ϕ ψ hs hab, mem_projLineFinset]
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hϕ (ψ v)
      · rw [← hab]
        exact hϕ (ψ a)
    · rw [dfppAssign_mk_of_ne ϕ ψ hs hab, mem_projLineFinset]
      have hax := Configuration.HasPoints.mkPoint_ax (P := P) hab
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hax.1
      · exact hax.2

/-- Deterministic FPP replication-factor bound in terms of `order P L + 1`. -/
theorem dfppAssign_replicationFactor_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [DecidableEq P] [Finite L]
    (ϕ : L ≃ P) (hϕ : ∀ l : L, ϕ l ∈ l) (ψ : V → L) :
    replicationFactor V (edgePartitionOfFun G (dfppAssign G ϕ ψ)) ≤
      (Configuration.ProjectivePlane.order P L : ℝ) + 1 :=
  fpp_replicationFactor_le_order_add_one G ψ (dfppAssign G ϕ ψ)
    (isConstrainedAssignment_dfppAssign G ϕ hϕ ψ)

/-- Deterministic FPP replication-factor bound in terms of `Real.sqrt (Fintype.card P) + 1`. -/
theorem dfppAssign_replicationFactor_le_sqrt_add_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [Fintype G.edgeSet] {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [DecidableEq P] [Finite L]
    (ϕ : L ≃ P) (hϕ : ∀ l : L, ϕ l ∈ l) (ψ : V → L) :
    replicationFactor V (edgePartitionOfFun G (dfppAssign G ϕ ψ)) ≤
      Real.sqrt (Fintype.card P : ℝ) + 1 :=
  fpp_replicationFactor_le_sqrt_add_one G ψ (dfppAssign G ϕ ψ)
    (isConstrainedAssignment_dfppAssign G ϕ hϕ ψ)

/-- **Determined FPP partition theorem over `ℙ²(𝔽_{p^k})`.** For any prime `p` (`[Fact p.Prime]`),
`k ≠ 0`, and `n = p ^ (2 * k) + p ^ k + 1`, there exists an incident bijection `ϕ` on
`ℙ (GaloisField p k) (Fin 3 → GaloisField p k)` such that for every vertex-to-line map `ψ`, the
deterministic assignment `dfppAssign G ϕ ψ` is constrained, has replication factor at most
`p ^ k + 1 ≤ Real.sqrt n + 1`, sends all same-line edges to the same partition, and covers all
partitions via `ϕ`. -/
theorem exists_dfpp_partition_prime_pow {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {p k n : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    (hn : n = p ^ (2 * k) + p ^ k + 1)
    [Fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))]
    [DecidableEq (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))]
    [Configuration.ProjectivePlane (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
      (ℙ (GaloisField p k) (Fin 3 → GaloisField p k))] :
    ∃ ϕ : ℙ (GaloisField p k) (Fin 3 → GaloisField p k) ≃
        ℙ (GaloisField p k) (Fin 3 → GaloisField p k),
      Function.Surjective ϕ ∧
      ∀ ψ : V → ℙ (GaloisField p k) (Fin 3 → GaloisField p k),
        IsConstrainedAssignment
            (projLineFinset (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)))
            ψ (dfppAssign G ϕ ψ) ∧
          replicationFactor V (edgePartitionOfFun G (dfppAssign G ϕ ψ)) ≤ (p ^ k : ℝ) + 1 ∧
          replicationFactor V (edgePartitionOfFun G (dfppAssign G ϕ ψ)) ≤ Real.sqrt (n : ℝ) + 1 ∧
          ∀ {e₁ e₂ : G.edgeSet} {l : ℙ (GaloisField p k) (Fin 3 → GaloisField p k)},
            (∀ v ∈ (e₁ : Sym2 V), ψ v = l) →
            (∀ v ∈ (e₂ : Sym2 V), ψ v = l) →
            dfppAssign G ϕ ψ e₁ = dfppAssign G ϕ ψ e₂ := by
  obtain ⟨ϕ, hϕ⟩ := exists_incident_equiv_of_projectivePlane
    (P := ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
    (L := ℙ (GaloisField p k) (Fin 3 → GaloisField p k))
  refine ⟨ϕ, ϕ.surjective, fun ψ ↦ ?_⟩
  have hcons := isConstrainedAssignment_dfppAssign G ϕ hϕ ψ
  have hrf_ord : replicationFactor V (edgePartitionOfFun G (dfppAssign G ϕ ψ)) ≤
      (p ^ k : ℝ) + 1 := by
    have h := dfppAssign_replicationFactor_le G ϕ hϕ ψ
    rw [order_projectivePlane_galoisField hk] at h
    exact_mod_cast h
  have hn' : n = (p ^ k) ^ 2 + p ^ k + 1 := by
    rw [hn, ← pow_mul, mul_comm 2 k]
  have hb := fpp_order_add_one_bounds hn'
  exact ⟨hcons, hrf_ord, hrf_ord.trans (by exact_mod_cast hb.2.2),
    fun hl₁ hl₂ ↦ dfppAssign_same_line_eq ϕ ψ hl₁ hl₂⟩

/-! ### 4. Worked Fano Plane Example (Section 2.4) -/

/-- Homogeneous point coordinate representatives in `Fin 3 → ZMod 2` for indices `0..6`
(`(0:0:1)`, `(0:1:0)`, `(0:1:1)`, `(1:0:0)`, `(1:0:1)`, `(1:1:0)`, `(1:1:1)`). -/
def fanoPointVec : Fin 7 → Fin 3 → ZMod 2
  | 0 => ![0, 0, 1]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 1]
  | 3 => ![1, 0, 0]
  | 4 => ![1, 0, 1]
  | 5 => ![1, 1, 0]
  | 6 => ![1, 1, 1]

/-- Definitional expansion of `Papers.arxiv_2312_13861.fanoPointVec`. -/
theorem fanoPointVec_def :
    fanoPointVec =
      (fun i : Fin 7 ↦ match i with
        | 0 => ![0, 0, 1]
        | 1 => ![0, 1, 0]
        | 2 => ![0, 1, 1]
        | 3 => ![1, 0, 0]
        | 4 => ![1, 0, 1]
        | 5 => ![1, 1, 0]
        | 6 => ![1, 1, 1]) := rfl

private lemma zmod2_fin3_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- Explicit bijection `Fin 7 ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2)` indexing the seven projective
points in binary order (`0 ↦ [(0, 0, 1)]`, ..., `6 ↦ [(1, 1, 1)]`). -/
def fanoPointEquiv : Fin 7 ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2) where
  toFun i := Projectivization.mk (ZMod 2) (fanoPointVec i) (by fin_cases i <;> decide)
  invFun p :=
    Projectivization.lift
      (fun v ↦ (⟨4 * (v.1 0).val + 2 * (v.1 1).val + (v.1 2).val - 1, by
        have h0 := ZMod.val_lt (v.1 0)
        have h1 := ZMod.val_lt (v.1 1)
        have h2 := ZMod.val_lt (v.1 2)
        omega⟩ : Fin 7))
      (fun a b t hab ↦ by
        have ht : t = 1 := by
          rcases zmod2_fin3_eq_zero_or_one t with rfl | rfl
          · exfalso; exact a.2 (by rw [hab, zero_smul])
          · rfl
        subst ht
        simp only [one_smul] at hab
        congr 1
        simp [hab])
      p
  left_inv i := by
    fin_cases i <;> rfl
  right_inv p := by
    induction p with | h v hv =>
    dsimp only
    rw [Projectivization.lift_mk]
    have hv_eq : fanoPointVec ⟨4 * (v 0).val + 2 * (v 1).val + (v 2).val - 1, by
        have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1); have h2 := ZMod.val_lt (v 2)
        omega⟩ = v := by
      rcases zmod2_fin3_eq_zero_or_one (v 0) with h0 | h0 <;>
        rcases zmod2_fin3_eq_zero_or_one (v 1) with h1 | h1 <;>
        rcases zmod2_fin3_eq_zero_or_one (v 2) with h2 | h2
      · exfalso; apply hv; ext k; fin_cases k <;> simp [h0, h1, h2]
      · have hv' : v = ![0, 0, 1] := by ext k; fin_cases k <;> simp [h0, h1, h2]
        subst hv'; rfl
      · have hv' : v = ![0, 1, 0] := by ext k; fin_cases k <;> simp [h0, h1, h2]
        subst hv'; rfl
      · have hv' : v = ![0, 1, 1] := by ext k; fin_cases k <;> simp [h0, h1, h2]
        subst hv'; rfl
      · have hv' : v = ![1, 0, 0] := by ext k; fin_cases k <;> simp [h0, h1, h2]
        subst hv'; rfl
      · have hv' : v = ![1, 0, 1] := by ext k; fin_cases k <;> simp [h0, h1, h2]
        subst hv'; rfl
      · have hv' : v = ![1, 1, 0] := by ext k; fin_cases k <;> simp [h0, h1, h2]
        subst hv'; rfl
      · have hv' : v = ![1, 1, 1] := by ext k; fin_cases k <;> simp [h0, h1, h2]
        subst hv'; rfl
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp [hv_eq]⟩

/-- Canonical `Fintype` instance on `ℙ (ZMod 2) (Fin 3 → ZMod 2)` via `fanoPointEquiv`. -/
noncomputable instance instFintypeProjectivePlaneZMod2 :
    Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
  Fintype.ofEquiv (Fin 7) fanoPointEquiv

/-- Homogeneous line coefficient vectors in `Fin 3 → ZMod 2` representing the seven projective
lines of `ℙ (ZMod 2) (Fin 3 → ZMod 2)`. -/
def fanoLineVec : Fin 7 → Fin 3 → ZMod 2
  | 0 => ![1, 0, 0]
  | 1 => ![1, 0, 1]
  | 2 => ![1, 1, 0]
  | 3 => ![1, 1, 1]
  | 4 => ![0, 1, 0]
  | 5 => ![0, 1, 1]
  | 6 => ![0, 0, 1]

/-- Definitional expansion of `Papers.arxiv_2312_13861.fanoLineVec`. -/
theorem fanoLineVec_def :
    fanoLineVec =
      (fun i : Fin 7 ↦ match i with
        | 0 => ![1, 0, 0]
        | 1 => ![1, 0, 1]
        | 2 => ![1, 1, 0]
        | 3 => ![1, 1, 1]
        | 4 => ![0, 1, 0]
        | 5 => ![0, 1, 1]
        | 6 => ![0, 0, 1]) := rfl

/-- Explicit bijection `Fin 7 ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2)` indexing the seven projective lines
cut out by `fanoLineVec 0, ..., fanoLineVec 6`. -/
def fanoLineEquiv : Fin 7 ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  Equiv.trans
    ⟨fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 1 | 5 => 2 | 6 => 0,
      fun | 0 => 6 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3,
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    fanoPointEquiv

private lemma fanoPointEquiv_mem_fanoLineEquiv_iff (i j : Fin 7) :
    fanoPointEquiv i ∈ fanoLineEquiv j ↔ fanoPointVec i ⬝ᵥ fanoLineVec j = 0 := by
  simp only [fanoLineEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  have hperm : fanoPointVec
      (match j with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 1 | 5 => 2 | 6 => 0) =
      fanoLineVec j := by
    fin_cases j <;> rfl
  change (Projectivization.mk (ZMod 2) (fanoPointVec i) _).orthogonal
    (Projectivization.mk (ZMod 2) (fanoPointVec _) _) ↔ _
  rw [Projectivization.orthogonal_mk, hperm]

/-- Explicit incident bijection on `ℙ (ZMod 2) (Fin 3 → ZMod 2)` witnessing
`∀ l, fanoIncidentEquiv l ∈ l` for Determined FPP on the Fano plane. -/
def fanoIncidentEquiv :
    ℙ (ZMod 2) (Fin 3 → ZMod 2) ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  (fanoLineEquiv.symm.trans
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 2 | 4 => 4 | 5 => 6 | 6 => 3,
      fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 4 | 5 => 2 | 6 => 5,
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩).trans
    fanoPointEquiv

/-- Every projective line `l` of `ℙ (ZMod 2) (Fin 3 → ZMod 2)` contains `fanoIncidentEquiv l`. -/
theorem fanoIncidentEquiv_mem (l : ℙ (ZMod 2) (Fin 3 → ZMod 2)) :
    fanoIncidentEquiv l ∈ l := by
  obtain ⟨j, rfl⟩ := fanoLineEquiv.surjective l
  simp only [fanoIncidentEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
  rw [fanoPointEquiv_mem_fanoLineEquiv_iff]
  fin_cases j <;> decide

/-- The `8`-edge simple graph on `Fin 7` with undirected edges `{0,1}`, `{0,3}`, `{1,5}`, `{1,4}`,
`{2,0}`, `{2,3}`, `{3,4}`, `{6,4}`. -/
def fanoExampleGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) ∈ ({s(0, 1), s(0, 3), s(1, 5), s(1, 4), s(2, 0), s(2, 3), s(3, 4), s(6, 4)} :
      Finset (Sym2 (Fin 7)))
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap (a := v) (b := u)]⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Adjacency characterization for `Papers.arxiv_2312_13861.fanoExampleGraph`. -/
@[simp, grind =]
theorem fanoExampleGraph_adj {u v : Fin 7} :
    fanoExampleGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 3), s(1, 5), s(1, 4), s(2, 0), s(2, 3), s(3, 4), s(6, 4)} :
        Finset (Sym2 (Fin 7))) := Iff.rfl

/-- Decidable adjacency instance for `Papers.arxiv_2312_13861.fanoExampleGraph`. -/
instance instDecidableRelFanoExampleGraphAdj : DecidableRel fanoExampleGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ({s(0, 1), s(0, 3), s(1, 5), s(1, 4), s(2, 0), s(2, 3), s(3, 4), s(6, 4)} :
      Finset (Sym2 (Fin 7))))
    fanoExampleGraph_adj.symm

/-- Deterministic FPP edge assignment on `fanoExampleGraph` over `ℙ (ZMod 2) (Fin 3 → ZMod 2)`
with vertex-to-line map `fanoLineEquiv`. -/
noncomputable def fanoExampleAssign (e : fanoExampleGraph.edgeSet) :
    ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  dfppAssign fanoExampleGraph fanoIncidentEquiv fanoLineEquiv e

/-- The `7`-part edge partition of `fanoExampleGraph` indexed by `Fin 7` induced by
`fanoExampleAssign` via `fanoPointEquiv.symm`. -/
noncomputable def fanoExamplePartition : Fin 7 → Finset (Sym2 (Fin 7)) :=
  edgePartitionOfFun fanoExampleGraph (fun e ↦ fanoPointEquiv.symm (fanoExampleAssign e))

/-- `fanoExampleAssign` is a constrained assignment with respect to `projLineFinset` and
`fanoLineEquiv`. -/
theorem fanoExample_isConstrainedAssignment :
    IsConstrainedAssignment
      (projLineFinset (ℙ (ZMod 2) (Fin 3 → ZMod 2))) fanoLineEquiv fanoExampleAssign :=
  isConstrainedAssignment_dfppAssign fanoExampleGraph fanoIncidentEquiv fanoIncidentEquiv_mem
    fanoLineEquiv

/-- `fanoExamplePartition` is an edge partition of `fanoExampleGraph`. -/
theorem fanoExample_isEdgePartition :
    IsEdgePartition fanoExampleGraph fanoExamplePartition :=
  isEdgePartition_edgePartitionOfFun fanoExampleGraph _

private lemma fanoExampleAssign_eq_point {u v p : Fin 7} (hne : u ≠ v)
    (he : s(u, v) ∈ fanoExampleGraph.edgeSet)
    (hu : fanoPointVec p ⬝ᵥ fanoLineVec u = 0)
    (hv : fanoPointVec p ⬝ᵥ fanoLineVec v = 0) :
    fanoPointEquiv.symm (fanoExampleAssign ⟨s(u, v), he⟩) = p := by
  have hline : fanoLineEquiv u ≠ fanoLineEquiv v := fanoLineEquiv.injective.ne hne
  have hassign : fanoExampleAssign ⟨s(u, v), he⟩ =
      Configuration.HasPoints.mkPoint (P := ℙ (ZMod 2) (Fin 3 → ZMod 2)) hline :=
    dfppAssign_mk_of_ne fanoIncidentEquiv fanoLineEquiv he hline
  have hax := Configuration.HasPoints.mkPoint_ax (P := ℙ (ZMod 2) (Fin 3 → ZMod 2)) hline
  have hpu : fanoPointEquiv p ∈ fanoLineEquiv u :=
    (fanoPointEquiv_mem_fanoLineEquiv_iff p u).mpr hu
  have hpv : fanoPointEquiv p ∈ fanoLineEquiv v :=
    (fanoPointEquiv_mem_fanoLineEquiv_iff p v).mpr hv
  have heq : Configuration.HasPoints.mkPoint (P := ℙ (ZMod 2) (Fin 3 → ZMod 2)) hline =
      fanoPointEquiv p :=
    Configuration.PartialLinear.eq_of_ne_line hline hax.1 hpu hax.2 hpv
  rw [hassign, heq, Equiv.symm_apply_apply]

private lemma fanoExamplePartition_eval_edge :
    ∀ e : fanoExampleGraph.edgeSet,
      ((e : Sym2 (Fin 7)) = s(0, 1) → fanoPointEquiv.symm (fanoExampleAssign e) = 1) ∧
      ((e : Sym2 (Fin 7)) = s(0, 3) → fanoPointEquiv.symm (fanoExampleAssign e) = 2) ∧
      ((e : Sym2 (Fin 7)) = s(1, 5) → fanoPointEquiv.symm (fanoExampleAssign e) = 6) ∧
      ((e : Sym2 (Fin 7)) = s(1, 4) → fanoPointEquiv.symm (fanoExampleAssign e) = 4) ∧
      ((e : Sym2 (Fin 7)) = s(2, 0) → fanoPointEquiv.symm (fanoExampleAssign e) = 0) ∧
      ((e : Sym2 (Fin 7)) = s(2, 3) → fanoPointEquiv.symm (fanoExampleAssign e) = 5) ∧
      ((e : Sym2 (Fin 7)) = s(3, 4) → fanoPointEquiv.symm (fanoExampleAssign e) = 4) ∧
      ((e : Sym2 (Fin 7)) = s(6, 4) → fanoPointEquiv.symm (fanoExampleAssign e) = 3) := by
  rintro ⟨s, hs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)
  · exact fanoExampleAssign_eq_point (by decide) hs (by decide) (by decide)

private lemma fanoExamplePartition_eq_explicit :
    fanoExamplePartition 0 = {s(2, 0)} ∧
    fanoExamplePartition 1 = {s(0, 1)} ∧
    fanoExamplePartition 2 = {s(0, 3)} ∧
    fanoExamplePartition 3 = {s(6, 4)} ∧
    fanoExamplePartition 4 = {s(1, 4), s(3, 4)} ∧
    fanoExamplePartition 5 = {s(2, 3)} ∧
    fanoExamplePartition 6 = {s(1, 5)} := by
  have hmem : ∀ i : Fin 7, ∀ s : Sym2 (Fin 7),
      s ∈ fanoExamplePartition i ↔
        (s = s(0, 1) ∧ i = 1) ∨ (s = s(0, 3) ∧ i = 2) ∨
        (s = s(1, 5) ∧ i = 6) ∨ (s = s(1, 4) ∧ i = 4) ∨
        (s = s(2, 0) ∧ i = 0) ∨ (s = s(2, 3) ∧ i = 5) ∨
        (s = s(3, 4) ∧ i = 4) ∨ (s = s(6, 4) ∧ i = 3) := by
    intro i s
    rw [fanoExamplePartition, mem_edgePartitionOfFun]
    constructor
    · rintro ⟨hs, rfl⟩
      have hadj : s ∈ fanoExampleGraph.edgeSet := hs
      induction s using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, fanoExampleGraph_adj] at hadj
        have hev := fanoExamplePartition_eval_edge ⟨s(u, v), hs⟩
        rcases Finset.mem_insert.mp hadj with h | h
        · exact Or.inl ⟨h, hev.1 h⟩
        rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inl ⟨h, hev.2.1 h⟩)
        rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨h, hev.2.2.1 h⟩))
        rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hev.2.2.2.1 h⟩)))
        rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hev.2.2.2.2.1 h⟩))))
        rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hev.2.2.2.2.2.1 h⟩)))))
        rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨h, hev.2.2.2.2.2.2.1 h⟩))))))
        · rw [Finset.mem_singleton] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨h, hev.2.2.2.2.2.2.2 h⟩))))))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(0, 1), by decide⟩).1 rfl⟩
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(0, 3), by decide⟩).2.1 rfl⟩
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(1, 5), by decide⟩).2.2.1 rfl⟩
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(1, 4), by decide⟩).2.2.2.1 rfl⟩
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(2, 0), by decide⟩).2.2.2.2.1 rfl⟩
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(2, 3), by decide⟩).2.2.2.2.2.1 rfl⟩
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(3, 4), by decide⟩).2.2.2.2.2.2.1 rfl⟩
      · exact ⟨by decide, (fanoExamplePartition_eval_edge ⟨s(6, 4), by decide⟩).2.2.2.2.2.2.2 rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext s <;> simp [hmem]

/-- The replication factor of `fanoExamplePartition` equals `15 / 7`
(`(3 + 3 + 2 + 3 + 2 + 1 + 1) / 7 = 15 / 7`). -/
theorem fanoExample_replicationFactor_eq :
    replicationFactor (Fin 7) fanoExamplePartition = 15 / 7 := by
  rw [replicationFactor_def, Fintype.card_fin]
  have hsum : ∑ i : Fin 7, (edgeVerts (fanoExamplePartition i)).card = 15 := by
    have hE := fanoExamplePartition_eq_explicit
    rw [Fin.sum_univ_seven, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1,
      hE.2.2.2.2.2.1, hE.2.2.2.2.2.2]
    simp only [edgeVerts_def]
    decide
  rw [show (∑ i : Fin 7, ((edgeVerts (fanoExamplePartition i)).card : ℝ)) = 15 by
    exact_mod_cast hsum]
  norm_num

/-- The replication factor of `fanoExamplePartition` is strictly less than `Real.sqrt 7`. -/
theorem fanoExample_replicationFactor_lt_sqrt_seven :
    replicationFactor (Fin 7) fanoExamplePartition < Real.sqrt 7 := by
  rw [fanoExample_replicationFactor_eq]
  apply Real.lt_sqrt_of_sq_lt
  norm_num

end Papers.arxiv_2312_13861

end
