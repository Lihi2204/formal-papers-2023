module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Rahmatullaev, M. A. Rasulova, J. N
   Asqarov, "Ground states and Gibbs measures of Ising model with competing interactions and an
   external field on a Cayley tree", arXiv:2303.03045 (v1), https://arxiv.org/abs/2303.03045v1,
   DOI: https://doi.org/10.1007/s10955-023-03129-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03045.PeierlsCondition

/-!
# Subcontours, Edge-Cut Reconstruction, and Contour Decomposition

Formalization of the graph-theoretic subcontour and contour decomposition from Section 5 of
Rahmatullaev, Rasulova, and Asqarov (`arXiv:2303.03045v1`, lines 541–565): nearest-neighboring
edges $\langle l_1, l_2 \rangle_1$, literal edge neighborhoods $D_{\mathrm{edge}}(K)$ vs.
repaired vertex-edge boundaries $\partial_{\mathrm{edge}}$, connected components of $G^n =
(V_n^-, L_n^-)$, odd-crossing reconstruction of finite vertex sets from their edge boundaries,
subcontour distance $\mathrm{dist}(T_1, T_2)$, Definition 8 (adjacency and connectivity of
subcontours), Definition 9 (contours as maximal connected components of subcontours), contour
supports $\mathrm{supp}\,\gamma$, and contour interiors $\mathrm{Int}\,\gamma$.

## Main declarations

* `Papers.arxiv_2303_03045.edgeNeighbor`, `Papers.arxiv_2303_03045.edgeFinsetVertices`,
  `Papers.arxiv_2303_03045.inducedEdges`, `Papers.arxiv_2303_03045.rawEdgeNeighborhood`,
  `Papers.arxiv_2303_03045.edgeBoundary`,
  `Papers.arxiv_2303_03045.edgeBoundary_eq_rawEdgeNeighborhood_of_connected`.
* `Papers.arxiv_2303_03045.treeInducedConnected`, `Papers.arxiv_2303_03045.treeComponents`,
  `Papers.arxiv_2303_03045.negBallVertices`.
* `Papers.arxiv_2303_03045.exists_cayleyWordLen_eq`,
  `Papers.arxiv_2303_03045.edgeCutInterior`,
  `Papers.arxiv_2303_03045.edgeCutInterior_edgeBoundary`,
  `Papers.arxiv_2303_03045.edgeBoundary_injective`.
* `Papers.arxiv_2303_03045.edgeSetDist`, `Papers.arxiv_2303_03045.SubcontourAdj`,
  `Papers.arxiv_2303_03045.IsSubcontourConnected`,
  `Papers.arxiv_2303_03045.configSubcontours`, `Papers.arxiv_2303_03045.configContours`,
  `Papers.arxiv_2303_03045.contourSupp`, `Papers.arxiv_2303_03045.contourInt`,
  `Papers.arxiv_2303_03045.IsContour`.

## Source correspondence

Corresponds to Section 5 (subcontours and Definition 8–9) of `arXiv:2303.03045v1`:
* $G^n$, $G_r^n$, $\langle l_1, l_2 \rangle_1$, $D_{\mathrm{edge}}(K)$, $\mathrm{Int}\, T$:
  `negBallVertices`, `treeComponents`, `edgeNeighbor`, `rawEdgeNeighborhood`, `edgeBoundary`,
  `edgeCutInterior`.
* Definition 8 ($\mathrm{dist}(T_1, T_2) \le 2$ and connectedness): `edgeSetDist`, `SubcontourAdj`,
  `IsSubcontourConnected`.
* Definition 9 ($\tau(\sigma_n)$, $\mathrm{supp}\,\gamma$, $\mathrm{Int}\,\gamma$):
  `configContours`, `contourSupp`, `contourInt`, `IsContour`.

## Formalization Notes

* Line 553 defines $D_{\mathrm{edge}}(K)$ via edges adjacent to $E(K)$; for isolated negative
  vertices $V_{n,r}^- = \{t\}$, $E(G_r^n) = \emptyset$ and hence
  $D_{\mathrm{edge}}(G_r^n) = \emptyset$. Here `edgeBoundary` uses the vertex-edge boundary
  $\{l \in L : |i(l) \cap V(K)| = 1\}$, which agrees with `rawEdgeNeighborhood` whenever
  $|V(K)| \ge 2$ and makes $\partial_{\mathrm{edge}}$ injective on all finite vertex subsets for
  $k \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open ProbabilityTheory

section EdgeBoundaryAndComponents

/-- Nearest-neighboring edges $\langle e_1, e_2 \rangle_1$: distinct edges of $\Gamma^k$ sharing a
single endpoint (`main.tex` line 550). -/
def edgeNeighbor (k : ℕ) (e₁ e₂ : Sym2 (CayleyGroup k)) : Prop := by
  classical
  exact e₁ ∈ (cayleyTree k).edgeSet ∧ e₂ ∈ (cayleyTree k).edgeSet ∧
    (e₁.toFinset ∩ e₂.toFinset).card = 1

/-- Definitional unfolding of `edgeNeighbor`. -/
theorem edgeNeighbor_def (k : ℕ) (e₁ e₂ : Sym2 (CayleyGroup k)) :
    edgeNeighbor k e₁ e₂ = by
      classical
      exact (e₁ ∈ (cayleyTree k).edgeSet ∧ e₂ ∈ (cayleyTree k).edgeSet ∧
        (e₁.toFinset ∩ e₂.toFinset).card = 1) := rfl

/-- Characterization of `edgeNeighbor`: two distinct edges of $\Gamma^k$ sharing a vertex. -/
@[simp, grind =] theorem edgeNeighbor_iff {k : ℕ} {e₁ e₂ : Sym2 (CayleyGroup k)} :
    edgeNeighbor k e₁ e₂ ↔
      e₁ ∈ (cayleyTree k).edgeSet ∧ e₂ ∈ (cayleyTree k).edgeSet ∧
        e₁ ≠ e₂ ∧ ∃ x : CayleyGroup k, x ∈ e₁ ∧ x ∈ e₂ := by
  classical
  rw [edgeNeighbor_def]
  constructor
  · rintro ⟨h1, h2, hcard⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rintro rfl
      have h2card := Sym2.card_toFinset_of_not_isDiag e₁
        ((cayleyTree k).not_isDiag_of_mem_edgeSet h1)
      rw [Finset.inter_self, h2card] at hcard
      omega
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (e₁.toFinset ∩ e₂.toFinset).card)
      rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_toFinset] at hx
      exact ⟨x, hx⟩
  · rintro ⟨h1, h2, hne, x, hx1, hx2⟩
    refine ⟨h1, h2, ?_⟩
    have hc1 := Sym2.card_toFinset_of_not_isDiag e₁ ((cayleyTree k).not_isDiag_of_mem_edgeSet h1)
    have hc2 := Sym2.card_toFinset_of_not_isDiag e₂ ((cayleyTree k).not_isDiag_of_mem_edgeSet h2)
    have hle : (e₁.toFinset ∩ e₂.toFinset).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hc1
    have hpos : 1 ≤ (e₁.toFinset ∩ e₂.toFinset).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
        ⟨Sym2.mem_toFinset.mpr hx1, Sym2.mem_toFinset.mpr hx2⟩⟩
    have hne2 : (e₁.toFinset ∩ e₂.toFinset).card ≠ 2 := by
      intro heq2
      have hsub1 : e₁.toFinset ∩ e₂.toFinset = e₁.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub2 : e₁.toFinset ∩ e₂.toFinset = e₂.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hset : e₁.toFinset = e₂.toFinset := hsub1.symm.trans hsub2
      apply hne
      ext y
      rw [← Sym2.mem_toFinset, hset, Sym2.mem_toFinset]
    omega

/-- Vertex set $V(E)$ incident to a finite set of edges $E$. -/
noncomputable def edgeFinsetVertices {k : ℕ} (E : Finset (Sym2 (CayleyGroup k))) :
    Finset (CayleyGroup k) := by
  classical exact E.biUnion Sym2.toFinset

/-- Membership in `edgeFinsetVertices E`. -/
@[simp, grind =] theorem mem_edgeFinsetVertices_iff {k : ℕ}
    {E : Finset (Sym2 (CayleyGroup k))} {x : CayleyGroup k} :
    x ∈ edgeFinsetVertices E ↔ ∃ e ∈ E, x ∈ e := by
  classical simp [edgeFinsetVertices]

/-- Edges induced in $\Gamma^k$ by a finite vertex set $S$. -/
noncomputable def inducedEdges (k : ℕ) (S : Finset (CayleyGroup k)) :
    Finset (Sym2 (CayleyGroup k)) := by
  classical exact S.sym2.filter fun e ↦ e ∈ (cayleyTree k).edgeSet

/-- Membership in `inducedEdges k S`. -/
@[simp, grind =] theorem mem_inducedEdges_iff {k : ℕ} {S : Finset (CayleyGroup k)}
    {e : Sym2 (CayleyGroup k)} :
    e ∈ inducedEdges k S ↔ e ∈ (cayleyTree k).edgeSet ∧ ∀ x ∈ e, x ∈ S := by
  classical
  simp only [inducedEdges, Finset.mem_filter, Finset.mem_sym2_iff]
  exact and_comm

/-- Literal edge-neighborhood operator $D_{\mathrm{edge}}(K)$ (`main.tex` line 553) for an induced
subgraph on $S$: edges in $L \setminus E(S)$ sharing one endpoint with an edge of $E(S)$. -/
noncomputable def rawEdgeNeighborhood (k : ℕ) (S : Finset (CayleyGroup k)) :
    Finset (Sym2 (CayleyGroup k)) := by
  classical
  exact (S.biUnion fun u ↦ (directNeighbors k u).image fun v ↦ s(u, v)).filter fun e₁ ↦
    e₁ ∈ (cayleyTree k).edgeSet ∧ e₁ ∉ inducedEdges k S ∧
      ∃ e₂ ∈ inducedEdges k S, edgeNeighbor k e₁ e₂

/-- Membership in `rawEdgeNeighborhood k S`. -/
@[simp, grind =] theorem mem_rawEdgeNeighborhood_iff {k : ℕ} {S : Finset (CayleyGroup k)}
    {e₁ : Sym2 (CayleyGroup k)} :
    e₁ ∈ rawEdgeNeighborhood k S ↔
      e₁ ∈ (cayleyTree k).edgeSet ∧ e₁ ∉ inducedEdges k S ∧
        ∃ e₂ ∈ inducedEdges k S, edgeNeighbor k e₁ e₂ := by
  classical
  simp only [rawEdgeNeighborhood, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    mem_directNeighbors_iff, and_iff_right_iff_imp]
  rintro ⟨h1, _, e₂, he₂, hneigh⟩
  obtain ⟨_, _, _, x, hx1, hx2⟩ := edgeNeighbor_iff.mp hneigh
  have hxS : x ∈ S := (mem_inducedEdges_iff.mp he₂).2 x hx2
  induction e₁ using Sym2.ind with
  | _ u v =>
    have hadj : (cayleyTree k).Adj u v := h1
    rcases Sym2.mem_iff.mp hx1 with rfl | rfl
    · exact ⟨x, hxS, v, hadj, rfl⟩
    · exact ⟨x, hxS, u, hadj.symm, Sym2.eq_swap⟩

/-- For any singleton vertex set $\{x\}$, `inducedEdges` and `rawEdgeNeighborhood` are empty. -/
theorem rawEdgeNeighborhood_singleton_eq_empty (k : ℕ) (x : CayleyGroup k) :
    rawEdgeNeighborhood k {x} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e₁ he₁
  obtain ⟨_, _, e₂, he₂, _⟩ := mem_rawEdgeNeighborhood_iff.mp he₁
  rw [mem_inducedEdges_iff] at he₂
  induction e₂ using Sym2.ind with
  | _ u v =>
    have hdiag : u = v :=
      (Finset.mem_singleton.mp (he₂.2 u (Sym2.mem_mk_left u v))).trans
        (Finset.mem_singleton.mp (he₂.2 v (Sym2.mem_mk_right u v))).symm
    exact (cayleyTree k).loopless.irrefl u (hdiag ▸ he₂.1)

/-- Repaired vertex-edge boundary $\partial_{\mathrm{edge}}(S)$ of a finite vertex set $S \subseteq
G_k$: all edges of $\Gamma^k$ having one endpoint in $S$ and one endpoint outside $S$. -/
noncomputable def edgeBoundary (k : ℕ) (S : Finset (CayleyGroup k)) :
    Finset (Sym2 (CayleyGroup k)) := by
  classical
  exact S.biUnion fun u ↦ ((directNeighbors k u).filter (· ∉ S)).image fun v ↦ s(u, v)

/-- Membership in `edgeBoundary k S`. -/
@[simp, grind =] theorem mem_edgeBoundary_iff {k : ℕ} {S : Finset (CayleyGroup k)}
    {e : Sym2 (CayleyGroup k)} :
    e ∈ edgeBoundary k S ↔
      e ∈ (cayleyTree k).edgeSet ∧ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) := by
  classical
  simp only [edgeBoundary, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    mem_directNeighbors_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hadj, hv⟩, rfl⟩
    exact ⟨hadj, u, hu, v, hv, rfl⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨u, hu, v, ⟨he, hv⟩, rfl⟩

/-- Explicit unordered-pair characterization of `s(u, v) ∈ edgeBoundary k S`. -/
theorem mem_edgeBoundary_mk_iff {k : ℕ} {S : Finset (CayleyGroup k)} {u v : CayleyGroup k} :
    s(u, v) ∈ edgeBoundary k S ↔
      (cayleyTree k).Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  rw [mem_edgeBoundary_iff, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, a, ha, b, hb, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨hadj, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, u, hu, v, hv, rfl⟩
    · exact ⟨hadj, v, hv, u, hu, Sym2.eq_swap⟩

/-- Every edge of `edgeBoundary k {x}` is one of the $k + 1$ edges incident to $x$, so
`|(edgeBoundary k {x})| = k + 1`. -/
theorem card_edgeBoundary_singleton (k : ℕ) (x : CayleyGroup k) :
    (edgeBoundary k {x}).card = k + 1 := by
  classical
  have heq : edgeBoundary k {x} = (directNeighbors k x).image fun y ↦ s(x, y) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeBoundary_mk_iff, Finset.mem_singleton, Finset.mem_image,
        mem_directNeighbors_iff]
      constructor
      · rintro ⟨hadj, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact ⟨v, hadj, rfl⟩
        · exact ⟨u, hadj.symm, Sym2.eq_swap⟩
      · rintro ⟨y, hadj, h⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl ⟨rfl, hadj.ne'⟩⟩
        · exact ⟨hadj.symm, Or.inr ⟨rfl, hadj.ne'⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, hy⟩ | ⟨h1, h2⟩
    · exact hy
    · exact h2.trans h1), card_directNeighbors]

/-- Connectivity predicate for the induced subgraph of $\Gamma^k$ on a finite vertex set $S$. -/
def treeInducedConnected (k : ℕ) (S : Finset (CayleyGroup k)) : Prop :=
  ((cayleyTree k).induce (S : Set (CayleyGroup k))).Connected

/-- Definitional unfolding of `treeInducedConnected`. -/
theorem treeInducedConnected_def (k : ℕ) (S : Finset (CayleyGroup k)) :
    treeInducedConnected k S = ((cayleyTree k).induce (S : Set (CayleyGroup k))).Connected := rfl

/-- When $S$ is connected in $\Gamma^k$ and $|S| \ge 2$, `edgeBoundary k S` coincides with
`rawEdgeNeighborhood k S` ($D_{\mathrm{edge}}$). -/
theorem edgeBoundary_eq_rawEdgeNeighborhood_of_connected {k : ℕ} {S : Finset (CayleyGroup k)}
    (hconn : treeInducedConnected k S) (hcard : 2 ≤ S.card) :
    edgeBoundary k S = rawEdgeNeighborhood k S := by
  rw [treeInducedConnected_def] at hconn
  ext e₁
  rw [mem_edgeBoundary_iff, mem_rawEdgeNeighborhood_iff]
  constructor
  · rintro ⟨he₁, u, hu, v, hv, rfl⟩
    refine ⟨he₁, fun hmem ↦ hv ((mem_inducedEdges_iff.mp hmem).2 v (Sym2.mem_mk_right u v)), ?_⟩
    have hother : ∃ w ∈ S, w ≠ u := by
      have hsub : {u} ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.singleton_subset_iff.mpr hu, fun h ↦ by subst h; simp at hcard⟩
      obtain ⟨w, hw, hwu⟩ := Finset.exists_of_ssubset hsub
      exact ⟨w, hw, by simpa using hwu⟩
    obtain ⟨w, hw, hwu⟩ := hother
    obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨w, hw⟩
    cases p with
    | nil => exact absurd rfl hwu
    | @cons _ z _ hadj _ =>
      have hzS : z.1 ∈ S := z.2
      have hadj_uz : (cayleyTree k).Adj u z.1 := hadj
      refine ⟨s(u, z.1), mem_inducedEdges_iff.mpr ⟨hadj_uz, fun a ha ↦ ?_⟩, ?_⟩
      · rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
      · rw [edgeNeighbor_iff]
        refine ⟨he₁, hadj_uz, ?_, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u z.1⟩
        intro heq
        have hz_mem : z.1 ∈ s(u, v) := heq ▸ Sym2.mem_mk_right u z.1
        rcases Sym2.mem_iff.mp hz_mem with hzu | hzv
        · exact hadj_uz.ne hzu.symm
        · exact hv (hzv ▸ hzS)
  · rintro ⟨he₁, hnot, e₂, he₂, hneigh⟩
    obtain ⟨_, _, _, x, hx1, hx2⟩ := edgeNeighbor_iff.mp hneigh
    have hxS : x ∈ S := (mem_inducedEdges_iff.mp he₂).2 x hx2
    induction e₁ using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl
      · refine ⟨he₁, x, hxS, v, ?_, rfl⟩
        intro hvS
        apply hnot
        refine mem_inducedEdges_iff.mpr ⟨he₁, fun a ha ↦ ?_⟩
        rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
      · refine ⟨he₁, x, hxS, u, ?_, Sym2.eq_swap⟩
        intro huS
        apply hnot
        refine mem_inducedEdges_iff.mpr ⟨he₁, fun a ha ↦ ?_⟩
        rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption

/-- Connected component of vertex $u$ inside the induced subgraph on $S$. -/
noncomputable def treeComponentOf (k : ℕ) (S : Finset (CayleyGroup k))
    (u : CayleyGroup k) : Finset (CayleyGroup k) := by
  classical
  exact if hu : u ∈ S then
    S.filter fun v ↦ ∃ hv : v ∈ S,
      ((cayleyTree k).induce (S : Set (CayleyGroup k))).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  else ∅

/-- Finite collection of connected components of the induced subgraph of $\Gamma^k$ on $S$. -/
noncomputable def treeComponents (k : ℕ) (S : Finset (CayleyGroup k)) :
    Finset (Finset (CayleyGroup k)) := by
  classical exact S.image (treeComponentOf k S)

/-- Definitional unfolding of `treeComponentOf`. -/
theorem treeComponentOf_def (k : ℕ) (S : Finset (CayleyGroup k)) (u : CayleyGroup k) :
    treeComponentOf k S u = by
      classical
      exact if hu : u ∈ S then
        S.filter fun v ↦ ∃ hv : v ∈ S,
          ((cayleyTree k).induce (S : Set (CayleyGroup k))).Reachable ⟨u, hu⟩ ⟨v, hv⟩
      else ∅ := rfl

/-- Definitional unfolding of `treeComponents`. -/
theorem treeComponents_def (k : ℕ) (S : Finset (CayleyGroup k)) :
    treeComponents k S = by classical exact S.image (treeComponentOf k S) := rfl

private lemma mem_treeComponentOf_iff {k : ℕ} {S : Finset (CayleyGroup k)} {u v : CayleyGroup k}
    (hu : u ∈ S) :
    v ∈ treeComponentOf k S u ↔
      ∃ hv : v ∈ S,
        ((cayleyTree k).induce (S : Set (CayleyGroup k))).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [treeComponentOf, dite_eq_left hu, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hv, hr⟩ ↦ ⟨hv, hv, hr⟩⟩

private lemma mem_of_walk_induce_isolated {k : ℕ} {S C : Finset (CayleyGroup k)}
    (hisol : ∀ u ∈ C, ∀ v ∈ S, (cayleyTree k).Adj u v → v ∈ C) :
    ∀ {a b : ↥(S : Set (CayleyGroup k))},
      ((cayleyTree k).induce (S : Set (CayleyGroup k))).Walk a b → a.1 ∈ C → b.1 ∈ C := by
  intro a b p
  induction p with
  | nil => exact id
  | @cons a x _ hadj _ ih =>
    intro haC
    exact ih (hisol a.1 haC x.1 x.2 hadj)

private lemma walk_induce_of_mem_subset {k : ℕ} {S C : Finset (CayleyGroup k)}
    {a b : ↥(S : Set (CayleyGroup k))}
    (p : ((cayleyTree k).induce (S : Set (CayleyGroup k))).Walk a b)
    (hp : ∀ z ∈ p.support, z.1 ∈ C) :
    ((cayleyTree k).induce (C : Set (CayleyGroup k))).Reachable
      ⟨a.1, hp a (SimpleGraph.Walk.start_mem_support p)⟩
      ⟨b.1, hp b (SimpleGraph.Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a x _ hadj q ih =>
    have hxC : x.1 ∈ C := hp x (by simp)
    have hstep : ((cayleyTree k).induce (C : Set (CayleyGroup k))).Adj
        ⟨a.1, hp a (SimpleGraph.Walk.start_mem_support _)⟩ ⟨x.1, hxC⟩ := hadj
    exact (SimpleGraph.Adj.reachable hstep).trans (ih fun z hz ↦ hp z (by simp [hz]))

/-- Characterization of connected components in `treeComponents k S`. -/
theorem mem_treeComponents_iff {k : ℕ} {S C : Finset (CayleyGroup k)} :
    C ∈ treeComponents k S ↔
      C.Nonempty ∧ C ⊆ S ∧ treeInducedConnected k C ∧
        ∀ u ∈ C, ∀ v ∈ S, (cayleyTree k).Adj u v → v ∈ C := by
  classical
  constructor
  · intro hC
    rw [treeComponents, Finset.mem_image] at hC
    obtain ⟨u, hu, rfl⟩ := hC
    have hu_mem : u ∈ treeComponentOf k S u :=
      (mem_treeComponentOf_iff hu).mpr ⟨hu, SimpleGraph.Reachable.refl _⟩
    have hsub : treeComponentOf k S u ⊆ S := fun v hv ↦ ((mem_treeComponentOf_iff hu).mp hv).1
    refine ⟨⟨u, hu_mem⟩, hsub, ?_, fun a ha b hb hadj ↦ ?_⟩
    · rw [treeInducedConnected_def]
      refine @SimpleGraph.Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_) ⟨⟨u, hu_mem⟩⟩
      obtain ⟨_, hra⟩ := (mem_treeComponentOf_iff hu).mp ha
      obtain ⟨_, hrb⟩ := (mem_treeComponentOf_iff hu).mp hb
      obtain ⟨p⟩ := hra.symm.trans hrb
      have hp : ∀ z ∈ p.support, z.1 ∈ treeComponentOf k S u := fun z hz ↦
        (mem_treeComponentOf_iff hu).mpr ⟨z.2, hra.trans (p.takeUntil z hz).reachable⟩
      exact walk_induce_of_mem_subset p hp
    · obtain ⟨_, hra⟩ := (mem_treeComponentOf_iff hu).mp ha
      exact (mem_treeComponentOf_iff hu).mpr ⟨hb, hra.trans (SimpleGraph.Adj.reachable hadj)⟩
  · rintro ⟨⟨u, huC⟩, hsub, hconn, hisol⟩
    rw [treeInducedConnected_def] at hconn
    have huS : u ∈ S := hsub huC
    have heq : treeComponentOf k S u = C := by
      ext v
      rw [mem_treeComponentOf_iff huS]
      constructor
      · rintro ⟨_, ⟨p⟩⟩
        exact mem_of_walk_induce_isolated hisol p huC
      · intro hvC
        obtain ⟨p⟩ := hconn ⟨u, huC⟩ ⟨v, hvC⟩
        let hom : ((cayleyTree k).induce (C : Set (CayleyGroup k))) →g
            ((cayleyTree k).induce (S : Set (CayleyGroup k))) :=
          ⟨fun z ↦ ⟨z.1, hsub z.2⟩, fun h ↦ h⟩
        exact ⟨hsub hvC, ⟨p.map hom⟩⟩
    rw [← heq]
    exact Finset.mem_image.mpr ⟨u, huS, rfl⟩

/-- Distinct connected components of `S` are disjoint and share no edge of $\Gamma^k$. -/
theorem treeComponents_disjoint_and_no_adj {k : ℕ} {S C₁ C₂ : Finset (CayleyGroup k)}
    (h1 : C₁ ∈ treeComponents k S) (h2 : C₂ ∈ treeComponents k S) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ (cayleyTree k).Adj u v := by
  classical
  have h1' := h1
  have h2' := h2
  rw [treeComponents, Finset.mem_image] at h1 h2
  obtain ⟨x₁, hx₁, rfl⟩ := h1
  obtain ⟨x₂, hx₂, rfl⟩ := h2
  have hdisj : Disjoint (treeComponentOf k S x₁) (treeComponentOf k S x₂) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨_, hr1⟩ := (mem_treeComponentOf_iff hx₁).mp hy1
    obtain ⟨_, hr2⟩ := (mem_treeComponentOf_iff hx₂).mp hy2
    apply hne
    ext z
    rw [mem_treeComponentOf_iff hx₁, mem_treeComponentOf_iff hx₂]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, (hr1.trans hr2.symm).symm.trans h⟩,
      fun ⟨hz, h⟩ ↦ ⟨hz, (hr1.trans hr2.symm).trans h⟩⟩
  refine ⟨hdisj, fun u hu v hv hadj ↦ ?_⟩
  have hsub₂ := (mem_treeComponents_iff.mp h2').2.1
  have hisol₁ := (mem_treeComponents_iff.mp h1').2.2.2
  have hv₁ : v ∈ treeComponentOf k S x₁ := hisol₁ u hu v (hsub₂ hv) hadj
  exact Finset.disjoint_left.mp hdisj hv₁ hv

/-- Connected components partition $S$. -/
theorem biUnion_treeComponents {k : ℕ} (S : Finset (CayleyGroup k)) :
    (treeComponents k S).biUnion id = S := by
  classical
  ext x
  simp only [Finset.mem_biUnion, id_eq, treeComponents, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨u, hu, rfl⟩, hxC⟩
    exact ((mem_treeComponentOf_iff hu).mp hxC).1
  · intro hx
    exact ⟨treeComponentOf k S x, ⟨x, hx, rfl⟩,
      (mem_treeComponentOf_iff hx).mpr ⟨hx, SimpleGraph.Reachable.refl _⟩⟩

/-- Boundary of $S$ equals the disjoint union of the boundaries of its connected components. -/
theorem edgeBoundary_eq_biUnion_treeComponents {k : ℕ} (S : Finset (CayleyGroup k)) :
    edgeBoundary k S = (treeComponents k S).biUnion (edgeBoundary k) := by
  ext e
  rw [mem_edgeBoundary_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    have hmem : u ∈ (treeComponents k S).biUnion id := by rwa [biUnion_treeComponents]
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨C, hC, huC⟩ := hmem
    have hCsub : C ⊆ S := (mem_treeComponents_iff.mp hC).2.1
    exact ⟨C, hC, mem_edgeBoundary_iff.mpr ⟨he, u, huC, v, fun hvC ↦ hv (hCsub hvC), rfl⟩⟩
  · rintro ⟨C, hC, heC⟩
    obtain ⟨he, u, huC, v, hvC, rfl⟩ := mem_edgeBoundary_iff.mp heC
    obtain ⟨_, hCsub, _, hisol⟩ := mem_treeComponents_iff.mp hC
    refine ⟨he, u, hCsub huC, v, fun hvS ↦ hvC (hisol u huC v hvS he), rfl⟩

/-- Negative-spin vertices $V_n^-(\sigma) = \{t \in V_n : \sigma(t) = -1\}$ (`main.tex` line 542).
-/
def negBallVertices (k n : ℕ) (σ : CayleyGroup k → Bool) : Finset (CayleyGroup k) :=
  (cayleyBall k n).filter fun x ↦ σ x = false

/-- Membership in `negBallVertices k n σ`. -/
@[simp, grind =] theorem mem_negBallVertices_iff {k n : ℕ} {σ : CayleyGroup k → Bool}
    {x : CayleyGroup k} :
    x ∈ negBallVertices k n σ ↔ x ∈ cayleyBall k n ∧ σ x = false := by
  simp [negBallVertices]

end EdgeBoundaryAndComponents

section EdgeCutReconstruction

/-- For $k \ge 1$, the Cayley tree $\Gamma^k$ contains a vertex at every word length $n$. -/
theorem exists_cayleyWordLen_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ w : CayleyGroup k, cayleyWordLen w = n := by
  induction n with
  | zero => exact ⟨1, cayleyWordLen_one k⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    let i₀ : Fin (k + 1) := 0
    let i₁ : Fin (k + 1) := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by
      intro h
      have := congrArg Fin.val h
      simp [i₀, i₁] at this
    let i : Fin (k + 1) :=
      if (Monoid.CoprodI.toWord w).fstIdx = some i₀ then i₁ else i₀
    have hi : (Monoid.CoprodI.toWord w).fstIdx ≠ some i := by
      dsimp only [i]
      split_ifs with h
      · rw [h]
        exact fun heq ↦ hi01 (Option.some.inj heq)
      · exact h
    refine ⟨cayleyGen k i * w, ?_⟩
    rw [cayleyWordLen_def, cayleyGen_def]
    rcases Group.toWord_involutionGen_mul i w with ⟨hfst, _⟩ | ⟨_, _, hlen⟩
    · exact absurd hfst hi
    · rw [cayleyWordLen_def] at hw
      omega

private lemma walk_xor_mem_iff_odd_countP_edgeBoundary {k : ℕ} (S : Finset (CayleyGroup k))
    {u v : CayleyGroup k} (p : (cayleyTree k).Walk u v)
    (d : DecidablePred (· ∈ edgeBoundary k S)) :
    (u ∈ S ↔ v ∉ S) ↔
      Odd (p.edges.countP fun e ↦ @decide (e ∈ edgeBoundary k S) (d e)) := by
  induction p with
  | nil => simp
  | @cons a b w hadj q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
    have hstep : s(a, b) ∈ edgeBoundary k S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
      rw [mem_edgeBoundary_mk_iff, and_iff_right hadj]
    by_cases hmem : s(a, b) ∈ edgeBoundary k S
    · simp only [decide_eq_true hmem, ite_true, Nat.odd_add_one, Nat.not_odd_iff_even]
      rw [← Nat.not_odd_iff_even, ← ih]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hw : w ∈ S <;> simp_all
    · have ha_eq_b : a ∈ S ↔ b ∈ S := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp [ha, hb]
        · exact absurd (hstep.mpr (Or.inl ⟨ha, hb⟩)) hmem
        · exact absurd (hstep.mpr (Or.inr ⟨hb, ha⟩)) hmem
        · simp [ha, hb]
      simp only [decide_eq_false hmem, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [← ih]
      simp [ha_eq_b]

/-- Maximum word length among vertices incident to an edge set $E$ ($0$ when empty). -/
noncomputable def edgeCutBound (k : ℕ) (E : Finset (Sym2 (CayleyGroup k))) : ℕ :=
  (edgeFinsetVertices E).sup cayleyWordLen

/-- Reference exterior vertex beyond `edgeCutBound k E` used to reconstruct interiors from cuts. -/
noncomputable def edgeCutRef (k : ℕ) (hk : 1 ≤ k) (E : Finset (Sym2 (CayleyGroup k))) :
    CayleyGroup k :=
  (exists_cayleyWordLen_eq hk (edgeCutBound k E + 1)).choose

private lemma cayleyWordLen_edgeCutRef {k : ℕ} (hk : 1 ≤ k) (E : Finset (Sym2 (CayleyGroup k))) :
    cayleyWordLen (edgeCutRef k hk E) = edgeCutBound k E + 1 :=
  (exists_cayleyWordLen_eq hk (edgeCutBound k E + 1)).choose_spec

/-- Canonical vertex interior reconstructed from a finite edge cut $E$ on $\Gamma^k$ ($k \ge 1$). -/
noncomputable def edgeCutInterior (k : ℕ) (hk : 1 ≤ k) (E : Finset (Sym2 (CayleyGroup k))) :
    Finset (CayleyGroup k) := by
  classical
  exact (cayleyBall k (edgeCutBound k E)).filter fun x ↦
    ∃ p : (cayleyTree k).Walk (edgeCutRef k hk E) x,
      Odd (p.edges.countP fun e ↦ @decide (e ∈ E) (Classical.propDecidable _))

/-- Definitional unfolding of `edgeCutBound`. -/
theorem edgeCutBound_def (k : ℕ) (E : Finset (Sym2 (CayleyGroup k))) :
    edgeCutBound k E = (edgeFinsetVertices E).sup cayleyWordLen := rfl

/-- Definitional unfolding of `edgeCutRef`. -/
theorem edgeCutRef_def (k : ℕ) (hk : 1 ≤ k) (E : Finset (Sym2 (CayleyGroup k))) :
    edgeCutRef k hk E = (exists_cayleyWordLen_eq hk (edgeCutBound k E + 1)).choose := rfl

/-- Definitional unfolding of `edgeCutInterior`. -/
theorem edgeCutInterior_def (k : ℕ) (hk : 1 ≤ k) (E : Finset (Sym2 (CayleyGroup k))) :
    edgeCutInterior k hk E = by
      classical
      exact (cayleyBall k (edgeCutBound k E)).filter fun x ↦
        ∃ p : (cayleyTree k).Walk (edgeCutRef k hk E) x,
          Odd (p.edges.countP fun e ↦ @decide (e ∈ E) (Classical.propDecidable _)) := rfl

/-- For $k \ge 1$, every vertex $z \in G_k$ admits a direct successor $y$ with $|z| < |y|$. -/
theorem exists_directSuccessor {k : ℕ} (hk : 1 ≤ k) (z : CayleyGroup k) :
    ∃ y : CayleyGroup k, (cayleyTree k).Adj z y ∧ cayleyWordLen z < cayleyWordLen y := by
  by_cases hz : z = 1
  · subst hz
    have hpos : 0 < (directSuccessors k 1).card := by
      rw [directSuccessors_one, card_directNeighbors]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, mem_directSuccessors_iff.mp hy⟩
  · have hpos : 0 < (directSuccessors k z).card := by
      rw [card_directSuccessors_of_ne_one hz]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, mem_directSuccessors_iff.mp hy⟩

/-- For $k \ge 1$, every finite vertex set $S$ satisfies
$|x| \le \mathrm{edgeCutBound}(\partial S)$. -/
theorem subset_cayleyBall_edgeCutBound {k : ℕ} (hk : 1 ≤ k) (S : Finset (CayleyGroup k)) :
    S ⊆ cayleyBall k (edgeCutBound k (edgeBoundary k S)) := by
  intro x hx
  rw [mem_cayleyBall_iff]
  obtain ⟨z, hzS, hzmax⟩ := S.exists_max_image cayleyWordLen ⟨x, hx⟩
  obtain ⟨y, hadj, hygt⟩ := exists_directSuccessor hk z
  have hy_not : y ∉ S := fun hyS ↦ (hzmax y hyS).not_gt hygt
  have he_mem : s(z, y) ∈ edgeBoundary k S :=
    mem_edgeBoundary_mk_iff.mpr ⟨hadj, Or.inl ⟨hzS, hy_not⟩⟩
  have hz_vert : z ∈ edgeFinsetVertices (edgeBoundary k S) :=
    mem_edgeFinsetVertices_iff.mpr ⟨s(z, y), he_mem, Sym2.mem_mk_left z y⟩
  have hle : cayleyWordLen z ≤ edgeCutBound k (edgeBoundary k S) :=
    Finset.le_sup (f := cayleyWordLen) hz_vert
  exact (hzmax x hx).trans hle

/-- Reconstructing `edgeBoundary k S` via `edgeCutInterior` recovers $S$ identically. -/
@[simp] theorem edgeCutInterior_edgeBoundary {k : ℕ} (hk : 1 ≤ k)
    (S : Finset (CayleyGroup k)) :
    edgeCutInterior k hk (edgeBoundary k S) = S := by
  classical
  ext x
  simp only [edgeCutInterior, Finset.mem_filter, mem_cayleyBall_iff]
  have href_not : edgeCutRef k hk (edgeBoundary k S) ∉ S := by
    intro hmem
    have hle := mem_cayleyBall_iff.mp (subset_cayleyBall_edgeCutBound hk S hmem)
    rw [cayleyWordLen_edgeCutRef hk] at hle
    omega
  constructor
  · rintro ⟨_, p, hp⟩
    have hxor := (walk_xor_mem_iff_odd_countP_edgeBoundary S p
      (fun e ↦ Finset.decidableMem e _)).mpr (by convert hp)
    by_contra hxS
    exact absurd (hxor.mpr hxS) href_not
  · intro hxS
    have hlen := mem_cayleyBall_iff.mp (subset_cayleyBall_edgeCutBound hk S hxS)
    obtain ⟨p⟩ := cayleyTree_connected k (edgeCutRef k hk (edgeBoundary k S)) x
    have hodd := (walk_xor_mem_iff_odd_countP_edgeBoundary S p
      (fun e ↦ Finset.decidableMem e _)).mp (iff_of_false href_not (not_not.mpr hxS))
    refine ⟨hlen, p, ?_⟩
    convert hodd

/-- For $k \ge 1$, the vertex-edge boundary map `edgeBoundary k` is injective on finite sets. -/
theorem edgeBoundary_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (edgeBoundary k) := by
  intro S₁ S₂ heq
  have := congrArg (edgeCutInterior k hk) heq
  simpa [edgeCutInterior_edgeBoundary hk] using this

end EdgeCutReconstruction

section SubcontoursAndContours

/-- Graph distance $\mathrm{dist}(E_1, E_2) = \min_{x \in V(E_1), y \in V(E_2)} d(x, y)$ between two
finite edge sets (`0` if either edge set is empty). -/
noncomputable def edgeSetDist (k : ℕ) (E₁ E₂ : Finset (Sym2 (CayleyGroup k))) : ℕ := by
  classical
  exact if h : (edgeFinsetVertices E₁ ×ˢ edgeFinsetVertices E₂).Nonempty then
    ((edgeFinsetVertices E₁ ×ˢ edgeFinsetVertices E₂).image
      fun p ↦ (cayleyTree k).dist p.1 p.2).min' (h.image _)
  else 0

private lemma edgeFinsetVertices_nonempty_iff {k : ℕ} {E : Finset (Sym2 (CayleyGroup k))} :
    (edgeFinsetVertices E).Nonempty ↔ E.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨e, he, _⟩ := mem_edgeFinsetVertices_iff.mp hx
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨x, mem_edgeFinsetVertices_iff.mpr ⟨s(x, y), he, Sym2.mem_mk_left x y⟩⟩

/-- When both edge sets are nonempty, `edgeSetDist k E₁ E₂ ≤ d` iff some pair of vertices from
$V(E_1)$ and $V(E_2)$ has tree distance $\le d$. -/
theorem edgeSetDist_le_iff {k : ℕ} {E₁ E₂ : Finset (Sym2 (CayleyGroup k))}
    (h1 : E₁.Nonempty) (h2 : E₂.Nonempty) (d : ℕ) :
    edgeSetDist k E₁ E₂ ≤ d ↔
      ∃ x ∈ edgeFinsetVertices E₁, ∃ y ∈ edgeFinsetVertices E₂, (cayleyTree k).dist x y ≤ d := by
  classical
  have hprod : (edgeFinsetVertices E₁ ×ˢ edgeFinsetVertices E₂).Nonempty :=
    (edgeFinsetVertices_nonempty_iff.mpr h1).product (edgeFinsetVertices_nonempty_iff.mpr h2)
  let D : Finset ℕ := (edgeFinsetVertices E₁ ×ˢ edgeFinsetVertices E₂).image
    fun p ↦ (cayleyTree k).dist p.1 p.2
  have hD : D.Nonempty := hprod.image _
  change (if h : (edgeFinsetVertices E₁ ×ˢ edgeFinsetVertices E₂).Nonempty then
    D.min' (h.image _) else 0) ≤ d ↔ _
  rw [dite_eq_left hprod]
  constructor
  · intro hle
    obtain ⟨⟨x, y⟩, hmem, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
    rw [Finset.mem_product] at hmem
    exact ⟨x, hmem.1, y, hmem.2, hmin.symm ▸ hle⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact (Finset.min'_le D _ (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)).trans hxy

/-- Symmetry of `edgeSetDist`. -/
theorem edgeSetDist_comm (k : ℕ) (E₁ E₂ : Finset (Sym2 (CayleyGroup k))) :
    edgeSetDist k E₁ E₂ = edgeSetDist k E₂ E₁ := by
  classical
  by_cases h1 : E₁.Nonempty <;> by_cases h2 : E₂.Nonempty
  · apply le_antisymm
    · rw [edgeSetDist_le_iff h1 h2]
      have h0 : edgeSetDist k E₂ E₁ ≤ edgeSetDist k E₂ E₁ := le_rfl
      rw [edgeSetDist_le_iff h2 h1] at h0
      obtain ⟨y, hy, x, hx, hxy⟩ := h0
      exact ⟨x, hx, y, hy, by rwa [SimpleGraph.dist_comm]⟩
    · rw [edgeSetDist_le_iff h2 h1]
      have h0 : edgeSetDist k E₁ E₂ ≤ edgeSetDist k E₁ E₂ := le_rfl
      rw [edgeSetDist_le_iff h1 h2] at h0
      obtain ⟨x, hx, y, hy, hxy⟩ := h0
      exact ⟨y, hy, x, hx, by rwa [SimpleGraph.dist_comm]⟩
  · have hn2 : edgeFinsetVertices E₂ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (mt edgeFinsetVertices_nonempty_iff.mp h2)
    simp [edgeSetDist, hn2]
  · have hn1 : edgeFinsetVertices E₁ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (mt edgeFinsetVertices_nonempty_iff.mp h1)
    simp [edgeSetDist, hn1]
  · have hn1 : edgeFinsetVertices E₁ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (mt edgeFinsetVertices_nonempty_iff.mp h1)
    simp [edgeSetDist, hn1]

/-- **Definition 8 (adjacency)** (`arXiv:2303.03045`, Sec. 5): two nonempty subcontours $T_1, T_2$
are adjacent if $\mathrm{dist}(T_1, T_2) \le 2$. -/
def SubcontourAdj (k : ℕ) (T₁ T₂ : Finset (Sym2 (CayleyGroup k))) : Prop :=
  T₁.Nonempty ∧ T₂.Nonempty ∧ edgeSetDist k T₁ T₂ ≤ 2

/-- Characterization of `SubcontourAdj`. -/
@[simp, grind =] theorem subcontourAdj_iff {k : ℕ} {T₁ T₂ : Finset (Sym2 (CayleyGroup k))} :
    SubcontourAdj k T₁ T₂ ↔
      ∃ x ∈ edgeFinsetVertices T₁, ∃ y ∈ edgeFinsetVertices T₂, (cayleyTree k).dist x y ≤ 2 := by
  constructor
  · rintro ⟨h1, h2, hle⟩
    exact (edgeSetDist_le_iff h1 h2 2).mp hle
  · rintro ⟨x, hx, y, hy, hle⟩
    have h1 : T₁.Nonempty := edgeFinsetVertices_nonempty_iff.mp ⟨x, hx⟩
    have h2 : T₂.Nonempty := edgeFinsetVertices_nonempty_iff.mp ⟨y, hy⟩
    exact ⟨h1, h2, (edgeSetDist_le_iff h1 h2 2).mpr ⟨x, hx, y, hy, hle⟩⟩

/-- Symmetry of `SubcontourAdj`. -/
theorem SubcontourAdj.symm {k : ℕ} {T₁ T₂ : Finset (Sym2 (CayleyGroup k))}
    (h : SubcontourAdj k T₁ T₂) : SubcontourAdj k T₂ T₁ := by
  rw [subcontourAdj_iff] at h ⊢
  obtain ⟨x, hx, y, hy, hle⟩ := h
  exact ⟨y, hy, x, hx, by rwa [SimpleGraph.dist_comm]⟩

/-- **Definition 8 (connectedness)** (`arXiv:2303.03045`, Sec. 5): a collection $\mathcal{A}$ of
subcontours is connected if any two elements are joined by a finite chain of adjacent subcontours
in $\mathcal{A}$. -/
def IsSubcontourConnected (k : ℕ) (A : Finset (Finset (Sym2 (CayleyGroup k)))) : Prop :=
  ∀ T₁ ∈ A, ∀ T₂ ∈ A,
    Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ A ∧ U₂ ∈ A ∧ SubcontourAdj k U₁ U₂) T₁ T₂

/-- Definitional unfolding of `IsSubcontourConnected`. -/
theorem isSubcontourConnected_def (k : ℕ) (A : Finset (Finset (Sym2 (CayleyGroup k)))) :
    IsSubcontourConnected k A =
      (∀ T₁ ∈ A, ∀ T₂ ∈ A,
        Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ A ∧ U₂ ∈ A ∧ SubcontourAdj k U₁ U₂) T₁ T₂) :=
  rfl

@[simp, grind =] theorem isSubcontourConnected_iff {k : ℕ}
    {A : Finset (Finset (Sym2 (CayleyGroup k)))} :
    IsSubcontourConnected k A ↔
      ∀ T₁ ∈ A, ∀ T₂ ∈ A,
        Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ A ∧ U₂ ∈ A ∧ SubcontourAdj k U₁ U₂) T₁ T₂ :=
  Iff.rfl

/-- Collection of subcontours `edgeBoundary k C` of the negative-spin components of $\sigma$ inside
$V_n$. -/
noncomputable def configSubcontours (k n : ℕ) (σ : CayleyGroup k → Bool) :
    Finset (Finset (Sym2 (CayleyGroup k))) := by
  classical exact (treeComponents k (negBallVertices k n σ)).image (edgeBoundary k)

/-- Definitional unfolding of `configSubcontours`. -/
theorem configSubcontours_def (k n : ℕ) (σ : CayleyGroup k → Bool) :
    configSubcontours k n σ = by
      classical exact (treeComponents k (negBallVertices k n σ)).image (edgeBoundary k) := rfl

/-- Membership in `configSubcontours k n σ`. -/
@[simp, grind =] theorem mem_configSubcontours_iff {k n : ℕ} {σ : CayleyGroup k → Bool}
    {T : Finset (Sym2 (CayleyGroup k))} :
    T ∈ configSubcontours k n σ ↔
      ∃ C ∈ treeComponents k (negBallVertices k n σ), edgeBoundary k C = T := by
  classical simp [configSubcontours_def]

/-- Subcontour connected component of $T$ inside a finite set $S_0$ of subcontours. -/
noncomputable def subcontourComponent (k : ℕ)
    (S₀ : Finset (Finset (Sym2 (CayleyGroup k)))) (T : Finset (Sym2 (CayleyGroup k))) :
    Finset (Finset (Sym2 (CayleyGroup k))) := by
  classical
  exact S₀.filter fun U ↦
    Relation.ReflTransGen (fun A B ↦ A ∈ S₀ ∧ B ∈ S₀ ∧ SubcontourAdj k A B) T U

/-- **Definition 9** (`arXiv:2303.03045`, Sec. 5): the collection $\tau(\sigma_n)$ of contours of
$\sigma$ inside $V_n$, defined as maximal connected components of `configSubcontours k n σ`. -/
noncomputable def configContours (k n : ℕ) (σ : CayleyGroup k → Bool) :
    Finset (Finset (Finset (Sym2 (CayleyGroup k)))) := by
  classical exact (configSubcontours k n σ).image (subcontourComponent k (configSubcontours k n σ))

/-- Definitional unfolding of `configContours`. -/
theorem configContours_def (k n : ℕ) (σ : CayleyGroup k → Bool) :
    configContours k n σ = by
      classical
      exact (configSubcontours k n σ).image (subcontourComponent k (configSubcontours k n σ)) :=
  rfl

/-- Membership in `subcontourComponent k S₀ T`. -/
@[simp, grind =] theorem mem_subcontourComponent_iff {k : ℕ}
    {S₀ : Finset (Finset (Sym2 (CayleyGroup k)))} {T U : Finset (Sym2 (CayleyGroup k))} :
    U ∈ subcontourComponent k S₀ T ↔
      U ∈ S₀ ∧ Relation.ReflTransGen (fun A B ↦ A ∈ S₀ ∧ B ∈ S₀ ∧ SubcontourAdj k A B) T U := by
  classical simp [subcontourComponent]

/-- Self-membership `T ∈ subcontourComponent k S₀ T` whenever `T ∈ S₀`. -/
theorem self_mem_subcontourComponent {k : ℕ}
    {S₀ : Finset (Finset (Sym2 (CayleyGroup k)))} {T : Finset (Sym2 (CayleyGroup k))}
    (hT : T ∈ S₀) : T ∈ subcontourComponent k S₀ T :=
  mem_subcontourComponent_iff.mpr ⟨hT, Relation.ReflTransGen.refl⟩

/-- Membership of `subcontourComponent k (configSubcontours k n σ) T` in `configContours k n σ`. -/
theorem subcontourComponent_mem_configContours {k n : ℕ} {σ : CayleyGroup k → Bool}
    {T : Finset (Sym2 (CayleyGroup k))} (hT : T ∈ configSubcontours k n σ) :
    subcontourComponent k (configSubcontours k n σ) T ∈ configContours k n σ := by
  classical
  rw [configContours_def, Finset.mem_image]
  exact ⟨T, hT, rfl⟩

private lemma reflTransGen_subcontourRel_symm {k : ℕ}
    {S₀ : Finset (Finset (Sym2 (CayleyGroup k)))} {T₁ T₂ : Finset (Sym2 (CayleyGroup k))}
    (h : Relation.ReflTransGen (fun A B ↦ A ∈ S₀ ∧ B ∈ S₀ ∧ SubcontourAdj k A B) T₁ T₂) :
    Relation.ReflTransGen (fun A B ↦ A ∈ S₀ ∧ B ∈ S₀ ∧ SubcontourAdj k A B) T₂ T₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩)
      ih

private lemma mem_of_subcontourRel_isolated {k : ℕ}
    {S₀ γ : Finset (Finset (Sym2 (CayleyGroup k)))}
    (hisol : ∀ T₁ ∈ γ, ∀ T₂ ∈ S₀, SubcontourAdj k T₁ T₂ → T₂ ∈ γ) :
    ∀ {T₁ T₂},
      Relation.ReflTransGen (fun A B ↦ A ∈ S₀ ∧ B ∈ S₀ ∧ SubcontourAdj k A B) T₁ T₂ →
        T₁ ∈ γ → T₂ ∈ γ := by
  intro T₁ T₂ h
  induction h with
  | refl => exact id
  | @tail b c _ hbc ih => exact fun h1 ↦ hisol b (ih h1) c hbc.2.1 hbc.2.2

private lemma reflTransGen_subcontourRel_mono {k : ℕ}
    {A B : Finset (Finset (Sym2 (CayleyGroup k)))} (hAB : A ⊆ B)
    {T₁ T₂ : Finset (Sym2 (CayleyGroup k))}
    (h : Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ A ∧ U₂ ∈ A ∧ SubcontourAdj k U₁ U₂) T₁ T₂) :
    Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ B ∧ U₂ ∈ B ∧ SubcontourAdj k U₁ U₂) T₁ T₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hbc ih =>
    exact ih.trans (Relation.ReflTransGen.single ⟨hAB hbc.1, hAB hbc.2.1, hbc.2.2⟩)

/-- Characterization of contours $\gamma \in \tau(\sigma_n)$ as maximal connected sets of
subcontours. -/
theorem mem_configContours_iff {k n : ℕ} {σ : CayleyGroup k → Bool}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} :
    γ ∈ configContours k n σ ↔
      γ.Nonempty ∧ γ ⊆ configSubcontours k n σ ∧ IsSubcontourConnected k γ ∧
        ∀ T₁ ∈ γ, ∀ T₂ ∈ configSubcontours k n σ, SubcontourAdj k T₁ T₂ → T₂ ∈ γ := by
  classical
  let S₀ := configSubcontours k n σ
  rw [configContours, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hTmem : T ∈ subcontourComponent k S₀ T :=
      mem_subcontourComponent_iff.mpr ⟨hT, Relation.ReflTransGen.refl⟩
    have hsub : subcontourComponent k S₀ T ⊆ S₀ :=
      fun U hU ↦ (mem_subcontourComponent_iff.mp hU).1
    refine ⟨⟨T, hTmem⟩, hsub, fun T₁ hT1 T₂ hT2 ↦ ?_, fun T₁ hT1 T₂ hT2 hadj ↦ ?_⟩
    · obtain ⟨_, hr1⟩ := mem_subcontourComponent_iff.mp hT1
      obtain ⟨_, hr2⟩ := mem_subcontourComponent_iff.mp hT2
      have h12 := (reflTransGen_subcontourRel_symm hr1).trans hr2
      have hback : ∀ {X Y},
          Relation.ReflTransGen (fun A B ↦ A ∈ S₀ ∧ B ∈ S₀ ∧ SubcontourAdj k A B) X Y →
            X ∈ subcontourComponent k S₀ T →
            Relation.ReflTransGen
              (fun U₁ U₂ ↦ U₁ ∈ subcontourComponent k S₀ T ∧
                U₂ ∈ subcontourComponent k S₀ T ∧ SubcontourAdj k U₁ U₂) X Y := by
        intro X Y hXY hX
        induction hXY with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c hXb hbc ih =>
          have hb : b ∈ subcontourComponent k S₀ T := by
            rw [mem_subcontourComponent_iff] at hX ⊢
            exact ⟨hbc.1, hX.2.trans hXb⟩
          have hc : c ∈ subcontourComponent k S₀ T := by
            rw [mem_subcontourComponent_iff] at hX ⊢
            exact ⟨hbc.2.1, hX.2.trans (hXb.trans (Relation.ReflTransGen.single hbc))⟩
          exact ih.trans (Relation.ReflTransGen.single ⟨hb, hc, hbc.2.2⟩)
      exact hback h12 hT1
    · obtain ⟨hT1S, hr1⟩ := mem_subcontourComponent_iff.mp hT1
      exact mem_subcontourComponent_iff.mpr
        ⟨hT2, hr1.trans (Relation.ReflTransGen.single ⟨hT1S, hT2, hadj⟩)⟩
  · rintro ⟨⟨T, hT⟩, hsub, hconn, hisol⟩
    have hTS : T ∈ S₀ := hsub hT
    have heq : subcontourComponent k S₀ T = γ := by
      ext U
      rw [mem_subcontourComponent_iff]
      constructor
      · rintro ⟨_, hr⟩
        exact mem_of_subcontourRel_isolated hisol hr hT
      · intro hU
        exact ⟨hsub hU, reflTransGen_subcontourRel_mono hsub (hconn T hT U hU)⟩
    exact ⟨T, hTS, heq⟩

/-- Edge support $\mathrm{supp}\,\gamma = \bigcup_{T \in \gamma} T$ of a contour $\gamma$
(`main.tex` line 563). -/
noncomputable def contourSupp {k : ℕ} (γ : Finset (Finset (Sym2 (CayleyGroup k)))) :
    Finset (Sym2 (CayleyGroup k)) := by
  classical exact γ.biUnion id

/-- Membership in `contourSupp γ`. -/
@[simp, grind =] theorem mem_contourSupp_iff {k : ℕ}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} {e : Sym2 (CayleyGroup k)} :
    e ∈ contourSupp γ ↔ ∃ T ∈ γ, e ∈ T := by
  classical simp [contourSupp]

/-- Canonical interior $\mathrm{Int}\,\gamma$ of a contour $\gamma$, reconstructed from
`contourSupp γ` via `edgeCutInterior`. -/
noncomputable def contourInt (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) : Finset (CayleyGroup k) :=
  edgeCutInterior k hk (contourSupp γ)

/-- Definitional unfolding of `contourInt`. -/
theorem contourInt_def (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) :
    contourInt k hk γ = edgeCutInterior k hk (contourSupp γ) := rfl

/-- Intrinsic contour predicate: $\gamma$ is a nonempty connected set of subcontours whose
interiors are pairwise disjoint and non-adjacent in $\Gamma^k$. -/
def IsContour (k : ℕ) (hk : 1 ≤ k) (γ : Finset (Finset (Sym2 (CayleyGroup k)))) : Prop :=
  γ.Nonempty ∧
    (∀ T ∈ γ, (edgeCutInterior k hk T).Nonempty ∧
      treeInducedConnected k (edgeCutInterior k hk T) ∧
      edgeBoundary k (edgeCutInterior k hk T) = T) ∧
    (∀ T₁ ∈ γ, ∀ T₂ ∈ γ, T₁ ≠ T₂ →
      ∀ u ∈ edgeCutInterior k hk T₁, ∀ v ∈ edgeCutInterior k hk T₂,
        u ≠ v ∧ ¬ (cayleyTree k).Adj u v) ∧
    IsSubcontourConnected k γ

/-- Definitional unfolding of `IsContour`. -/
theorem isContour_def (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) :
    IsContour k hk γ =
      (γ.Nonempty ∧
        (∀ T ∈ γ, (edgeCutInterior k hk T).Nonempty ∧
          treeInducedConnected k (edgeCutInterior k hk T) ∧
          edgeBoundary k (edgeCutInterior k hk T) = T) ∧
        (∀ T₁ ∈ γ, ∀ T₂ ∈ γ, T₁ ≠ T₂ →
          ∀ u ∈ edgeCutInterior k hk T₁, ∀ v ∈ edgeCutInterior k hk T₂,
            u ≠ v ∧ ¬ (cayleyTree k).Adj u v) ∧
        IsSubcontourConnected k γ) := rfl

@[simp, grind =] theorem isContour_iff {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} :
    IsContour k hk γ ↔
      γ.Nonempty ∧
        (∀ T ∈ γ, (edgeCutInterior k hk T).Nonempty ∧
          treeInducedConnected k (edgeCutInterior k hk T) ∧
          edgeBoundary k (edgeCutInterior k hk T) = T) ∧
        (∀ T₁ ∈ γ, ∀ T₂ ∈ γ, T₁ ≠ T₂ →
          ∀ u ∈ edgeCutInterior k hk T₁, ∀ v ∈ edgeCutInterior k hk T₂,
            u ≠ v ∧ ¬ (cayleyTree k).Adj u v) ∧
        IsSubcontourConnected k γ := Iff.rfl

private lemma edgeBoundary_biUnion_disjoint_nonAdj {k : ℕ} {ι : Type*} (A : Finset ι)
    (f : ι → Finset (CayleyGroup k))
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ u ∈ f i, ∀ v ∈ f j, u ≠ v ∧ ¬ (cayleyTree k).Adj u v) :
    edgeBoundary k (A.biUnion f) = A.biUnion (fun i ↦ edgeBoundary k (f i)) := by
  ext e
  rw [mem_edgeBoundary_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    rw [Finset.mem_biUnion] at hu
    obtain ⟨i, hi, hui⟩ := hu
    exact ⟨i, hi, mem_edgeBoundary_iff.mpr ⟨he, u, hui, v,
      fun hvi ↦ hv (Finset.mem_biUnion.mpr ⟨i, hi, hvi⟩), rfl⟩⟩
  · rintro ⟨i, hi, he_i⟩
    obtain ⟨he, u, hui, v, hvi, rfl⟩ := mem_edgeBoundary_iff.mp he_i
    refine ⟨he, u, Finset.mem_biUnion.mpr ⟨i, hi, hui⟩, v, ?_, rfl⟩
    rw [Finset.mem_biUnion]
    rintro ⟨j, hj, hvj⟩
    rcases eq_or_ne i j with rfl | hij
    · exact hvi hvj
    · exact (hsep i hi j hj hij u hui v hvj).2 he

/-- For any valid contour $\gamma$, $\mathrm{Int}\,\gamma = \bigcup_{T \in \gamma} \mathrm{Int}\,T$
and $\partial_{\mathrm{edge}}(\mathrm{Int}\,\gamma) = \mathrm{supp}\,\gamma$. -/
theorem IsContour.contourInt_eq_biUnion {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : IsContour k hk γ) :
    contourInt k hk γ = γ.biUnion (edgeCutInterior k hk) ∧
      edgeBoundary k (contourInt k hk γ) = contourSupp γ := by
  have hb := edgeBoundary_biUnion_disjoint_nonAdj γ (edgeCutInterior k hk) hγ.2.2.1
  have hbsupp : edgeBoundary k (γ.biUnion (edgeCutInterior k hk)) = contourSupp γ := by
    rw [hb]
    ext e
    rw [Finset.mem_biUnion, mem_contourSupp_iff]
    constructor
    · rintro ⟨T, hT, he⟩
      exact ⟨T, hT, (hγ.2.1 T hT).2.2 ▸ he⟩
    · rintro ⟨T, hT, he⟩
      exact ⟨T, hT, (hγ.2.1 T hT).2.2.symm ▸ he⟩
  have hint : contourInt k hk γ = γ.biUnion (edgeCutInterior k hk) := by
    rw [contourInt, ← hbsupp, edgeCutInterior_edgeBoundary hk]
  exact ⟨hint, hint ▸ hbsupp⟩

/-- Every contour $\gamma$ has nonempty support. -/
theorem IsContour.supp_nonempty {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : IsContour k hk γ) :
    (contourSupp γ).Nonempty := by
  obtain ⟨T, hT⟩ := hγ.1
  obtain ⟨⟨u, hu⟩, _, hbd⟩ := hγ.2.1 T hT
  obtain ⟨z, hz, hzmax⟩ := (edgeCutInterior k hk T).exists_max_image cayleyWordLen ⟨u, hu⟩
  obtain ⟨w, hadj_zw, hwgt⟩ := exists_directSuccessor hk z
  have hw_not : w ∉ edgeCutInterior k hk T := fun h ↦ (hzmax w h).not_gt hwgt
  refine ⟨s(z, w), mem_contourSupp_iff.mpr ⟨T, hT, hbd ▸ mem_edgeBoundary_mk_iff.mpr
    ⟨hadj_zw, Or.inl ⟨hz, hw_not⟩⟩⟩⟩

/-- For any $\gamma \in \tau(\sigma_n)$, `IsContour k hk γ` holds. -/
theorem isContour_of_mem_configContours {k n : ℕ} (hk : 1 ≤ k) {σ : CayleyGroup k → Bool}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    IsContour k hk γ := by
  obtain ⟨hne, hsub, hconn, _⟩ := mem_configContours_iff.mp hγ
  have hcomp : ∀ T ∈ γ,
      edgeCutInterior k hk T ∈ treeComponents k (negBallVertices k n σ) := fun T hT ↦ by
    have hTS := hsub hT
    rw [configSubcontours, Finset.mem_image] at hTS
    obtain ⟨C, hC, rfl⟩ := hTS
    rwa [edgeCutInterior_edgeBoundary hk]
  refine ⟨hne, fun T hT ↦ ?_, fun T₁ hT1 T₂ hT2 hne12 u hu v hv ↦ ?_, hconn⟩
  · have hC := hcomp T hT
    obtain ⟨hneC, _, hconnC, _⟩ := mem_treeComponents_iff.mp hC
    exact ⟨hneC, hconnC, by
      have hTS := hsub hT
      rw [configSubcontours, Finset.mem_image] at hTS
      obtain ⟨C, _, rfl⟩ := hTS
      rw [edgeCutInterior_edgeBoundary hk]⟩
  · have hneC : edgeCutInterior k hk T₁ ≠ edgeCutInterior k hk T₂ := by
      intro heq
      apply hne12
      have h1 := hsub hT1
      have h2 := hsub hT2
      rw [configSubcontours, Finset.mem_image] at h1 h2
      obtain ⟨C₁, _, rfl⟩ := h1
      obtain ⟨C₂, _, rfl⟩ := h2
      rw [edgeCutInterior_edgeBoundary hk, edgeCutInterior_edgeBoundary hk] at heq
      rw [heq]
    obtain ⟨hdisj, hnoadj⟩ := treeComponents_disjoint_and_no_adj (hcomp T₁ hT1) (hcomp T₂ hT2) hneC
    exact ⟨fun huv ↦ Finset.disjoint_left.mp hdisj hu (huv ▸ hv), hnoadj u hu v hv⟩

/-- Any walk from a vertex in $S$ to a vertex outside $S$ traverses at least one edge of
`edgeBoundary k S`. -/
theorem exists_edge_in_walk_of_mem_notMem {k : ℕ} (S : Finset (CayleyGroup k))
    {u v : CayleyGroup k} (p : (cayleyTree k).Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ p.edges, e ∈ edgeBoundary k S := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b _ hadj q ih =>
    by_cases hb : b ∈ S
    · obtain ⟨e, he, hbd⟩ := ih hb hv
      exact ⟨e, List.mem_cons_of_mem _ he, hbd⟩
    · exact ⟨s(a, b), List.mem_cons_self, mem_edgeBoundary_mk_iff.mpr ⟨hadj, Or.inl ⟨hu, hb⟩⟩⟩

end SubcontoursAndContours

end Papers.arxiv_2303_03045
