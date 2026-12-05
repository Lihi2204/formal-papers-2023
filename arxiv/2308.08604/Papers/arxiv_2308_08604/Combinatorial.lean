module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.HypergraphEdgeIdeal
public import Papers.arxiv_2308_08604.Basic

/-!
# Combinatorial Characterization of the $v$-Number for Clutters and Graphs (Theorem 2.9)

Combinatorial notions and Jaramillo–Villarreal characterization (Theorem 2.9 / `\label{graph}`)
from Section 2 of Biswas and Mandal (`arXiv:2308.08604v1`):

- clutters `IsClutter H`, hypergraph independent sets `HypergraphIsIndepSet H A`, hypergraph open
  neighbor sets `hypergraphOpenNeighborSet H A`, and `clutterVSet H` / `clutterVNumber H`;
- simple graph open neighbor sets `openNeighborSet G A`, `graphVSet G` ($\mathcal{A}_G$), and
  `graphVNumber G`;
- `colon_squarefreeMonomial_edgeIdeal_eq_coordVarIdeal`,
  `vNumber_hypergraph_edgeIdeal_eq_clutterVNumber`, `vNumber_simpleGraph_edgeIdeal_eq_graphVNumber`,
  and `exists_optimal_indepSet_of_graphVNumber`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Pointwise Hypergraph

namespace Papers.arxiv_2308_08604

/-! ### 5. Combinatorial characterization for clutters and simple graphs (Theorem 2.9) -/

section CombinatorialVNumber

variable {V K : Type*}

private lemma exists_maximal_subset_finite [Finite V] (P : Set V → Prop) (h0 : P ∅) :
    ∃ M : Set V, P M ∧ ∀ S : Set V, P S → M ⊆ S → S = M := by
  classical
  have aux : ∀ n (M : Set V), P M → Set.ncard (Set.univ \ M) ≤ n →
      ∃ M' : Set V, P M' ∧ ∀ S : Set V, P S → M' ⊆ S → S = M' := by
    intro n
    induction n with
    | zero =>
      intro M hPM hle
      refine ⟨M, hPM, fun S hPS hMS ↦ Set.Subset.antisymm (fun x _ ↦ ?_) hMS⟩
      by_contra hxM
      have hpos : 0 < Set.ncard (Set.univ \ M) :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, Set.mem_univ x, hxM⟩
      omega
    | succ n ih =>
      intro M hPM hle
      by_cases hex : ∃ S : Set V, P S ∧ M ⊂ S
      · obtain ⟨S, hPS, hMS⟩ := hex
        have hlt : Set.ncard (Set.univ \ S) < Set.ncard (Set.univ \ M) :=
          Set.ncard_lt_ncard (Set.sdiff_subset_sdiff_right hMS.1 |>.ssubset_of_ne (fun heq ↦ by
            apply hMS.2
            intro x hxS
            by_contra hxM
            have hx_diff : x ∈ Set.univ \ M := ⟨Set.mem_univ x, hxM⟩
            rw [← heq] at hx_diff
            exact hx_diff.2 hxS)) (Set.toFinite _)
        exact ih S hPS (by omega)
      · push Not at hex
        exact ⟨M, hPM, fun S hPS hMS ↦ by_contra fun hne ↦
          hex S hPS ⟨hMS, fun hSM ↦ hne (hSM.antisymm hMS)⟩⟩
  exact aux (Set.ncard (Set.univ : Set V)) ∅ h0 (by simp)

private lemma exists_minimal_subset_finite [Finite V] (P : Set V → Prop) {M₀ : Set V} (h0 : P M₀) :
    ∃ A : Set V, P A ∧ ∀ S : Set V, P S → S ⊆ A → S = A := by
  classical
  have aux : ∀ n (A : Set V), P A → Set.ncard A ≤ n →
      ∃ A' : Set V, P A' ∧ ∀ S : Set V, P S → S ⊆ A' → S = A' := by
    intro n
    induction n with
    | zero =>
      intro A hPA hle
      refine ⟨A, hPA, fun S hPS hSA ↦ Set.Subset.antisymm hSA fun x hxA ↦ ?_⟩
      have hpos : 0 < Set.ncard A := (Set.ncard_pos (Set.toFinite A)).mpr ⟨x, hxA⟩
      omega
    | succ n ih =>
      intro A hPA hle
      by_cases hex : ∃ S : Set V, P S ∧ S ⊂ A
      · obtain ⟨S, hPS, hSA⟩ := hex
        have hlt : Set.ncard S < Set.ncard A := Set.ncard_lt_ncard hSA (Set.toFinite A)
        exact ih S hPS (by omega)
      · push Not at hex
        exact ⟨A, hPA, fun S hPS hSA ↦ by_contra fun hne ↦
          hex S hPS ⟨hSA, fun hAS ↦ hne (hSA.antisymm hAS)⟩⟩
  exact aux (Set.ncard M₀) M₀ h0 le_rfl

/-- A hypergraph `H : Hypergraph V` is a *clutter* (simple hypergraph / Sperner family) if its
edges are pairwise incomparable with respect to inclusion and finite. -/
def IsClutter (H : Hypergraph V) : Prop :=
  IsAntichain (· ⊆ ·) E(H) ∧ ∀ e ∈ E(H), e.Finite

/-- Definitional formula for `IsClutter`. -/
lemma isClutter_def (H : Hypergraph V) :
    IsClutter H ↔ IsAntichain (· ⊆ ·) E(H) ∧ ∀ e ∈ E(H), e.Finite := Iff.rfl

/-- A subset `A : Set V` is *stable* (or *independent*) in a hypergraph `H` if no hyperedge of `H`
is contained in `A`. -/
def HypergraphIsIndepSet (H : Hypergraph V) (A : Set V) : Prop :=
  ∀ e ∈ E(H), ¬ e ⊆ A

/-- Definitional formula for `HypergraphIsIndepSet`. -/
lemma hypergraphIsIndepSet_def (H : Hypergraph V) (A : Set V) :
    HypergraphIsIndepSet H A ↔ ∀ e ∈ E(H), ¬ e ⊆ A := Iff.rfl

/-- The neighbor set `N_H(A)` of a vertex subset `A` in a hypergraph `H`, consisting of all
vertices `x` such that `{x} ∪ A` contains a hyperedge of `H`. -/
def hypergraphOpenNeighborSet (H : Hypergraph V) (A : Set V) : Set V :=
  {x : V | ∃ e ∈ E(H), e ⊆ insert x A}

/-- Definitional formula for `hypergraphOpenNeighborSet`. -/
lemma hypergraphOpenNeighborSet_def (H : Hypergraph V) (A : Set V) :
    hypergraphOpenNeighborSet H A = {x : V | ∃ e ∈ E(H), e ⊆ insert x A} := rfl

/-- The collection `\mathcal{A}_H` of stable sets `A` of `H` whose neighbor set `N_H(A)` is a
minimal vertex cover of `H`. -/
def clutterVSet (H : Hypergraph V) : Set (Set V) :=
  {A : Set V | HypergraphIsIndepSet H A ∧ H.IsMinimalVertexCover (hypergraphOpenNeighborSet H A)}

/-- Definitional formula for `clutterVSet`. -/
lemma clutterVSet_def (H : Hypergraph V) :
    clutterVSet H =
      {A : Set V | HypergraphIsIndepSet H A ∧
        H.IsMinimalVertexCover (hypergraphOpenNeighborSet H A)} :=
  rfl

/-- Combinatorial $v$-number of a hypergraph `H`. -/
noncomputable def clutterVNumber (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | ∃ A ∈ clutterVSet H, Set.ncard A = k}

/-- Definitional formula for `clutterVNumber`. -/
lemma clutterVNumber_def (H : Hypergraph V) :
    clutterVNumber H = sInf {k : ℕ | ∃ A ∈ clutterVSet H, Set.ncard A = k} := rfl

/-- The open neighbor set `N_G(A)` of a vertex subset `A` in a simple graph `G`. -/
def openNeighborSet (G : SimpleGraph V) (A : Set V) : Set V :=
  {x : V | ∃ a ∈ A, G.Adj x a}

/-- Definitional formula for `openNeighborSet`. -/
lemma openNeighborSet_def (G : SimpleGraph V) (A : Set V) :
    openNeighborSet G A = {x : V | ∃ a ∈ A, G.Adj x a} := rfl

/-- The collection `\mathcal{A}_G` of independent sets `A` of a simple graph `G` whose neighbor set
`N_G(A)` is a minimal vertex cover of `G`. -/
def graphVSet (G : SimpleGraph V) : Set (Set V) :=
  {A : Set V | G.IsIndepSet A ∧ G.IsMinimalVertexCover (openNeighborSet G A)}

/-- Definitional formula for `graphVSet`. -/
lemma graphVSet_def (G : SimpleGraph V) :
    graphVSet G = {A : Set V | G.IsIndepSet A ∧ G.IsMinimalVertexCover (openNeighborSet G A)} :=
  rfl

/-- Combinatorial $v$-number `v(G)` of a simple graph `G`. -/
noncomputable def graphVNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ A ∈ graphVSet G, Set.ncard A = k}

/-- Definitional formula for `graphVNumber`. -/
lemma graphVNumber_def (G : SimpleGraph V) :
    graphVNumber G = sInf {k : ℕ | ∃ A ∈ graphVSet G, Set.ncard A = k} := rfl

/-- The hypergraph associated to a simple graph `G`, whose hyperedges are the 2-element edge
sets `{u, v}` with `G.Adj u v`. -/
def toEdgeHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ u v : V, G.Adj u v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma toEdgeHypergraph_isClutter (G : SimpleGraph V) :
    IsClutter (toEdgeHypergraph G) := by
  refine ⟨?_, ?_⟩
  · rintro e₁ ⟨u₁, v₁, hadj₁, rfl⟩ e₂ ⟨u₂, v₂, hadj₂, rfl⟩ hne hsub
    apply hne
    have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by simpa using hsub (Set.mem_insert u₁ {v₁})
    have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
      simpa using hsub (Set.mem_insert_of_mem u₁ (Set.mem_singleton v₁))
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
    · exact absurd rfl (G.ne_of_adj hadj₁)
    · rfl
    · exact Set.pair_comm u₁ v₁
    · exact absurd rfl (G.ne_of_adj hadj₁)
  · rintro e ⟨u, v, _, rfl⟩
    exact Set.toFinite _

lemma toEdgeHypergraph_edgeIdeal (K : Type*) [CommSemiring K] (G : SimpleGraph V) :
    (toEdgeHypergraph G).edgeIdeal K = G.edgeIdeal K := by
  classical
  rw [Hypergraph.edgeIdeal_def, SimpleGraph.edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, toEdgeHypergraph]
  constructor
  · rintro ⟨s, ⟨u, v, hadj, hs⟩, rfl⟩
    refine ⟨u, v, hadj, ?_⟩
    have hfin : s = ({u, v} : Finset V) := by
      apply Finset.coe_injective
      simpa using hs
    subst hfin
    rw [MvPolynomial.squarefreeMonomial_eq_monomial,
      Finset.sum_pair (G.ne_of_adj hadj), MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
  · rintro ⟨u, v, hadj, rfl⟩
    refine ⟨({u, v} : Finset V), ⟨u, v, hadj, by simp⟩, ?_⟩
    rw [MvPolynomial.squarefreeMonomial_eq_monomial,
      Finset.sum_pair (G.ne_of_adj hadj), MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

lemma toEdgeHypergraph_isIndepSet_iff (G : SimpleGraph V) (A : Set V) :
    HypergraphIsIndepSet (toEdgeHypergraph G) A ↔ G.IsIndepSet A := by
  constructor
  · intro h u hu v hv huv hadj
    exact h {u, v} ⟨u, v, hadj, rfl⟩ (Set.pair_subset hu hv)
  · rintro h e ⟨u, v, hadj, rfl⟩ hsub
    exact h (hsub (Set.mem_insert u _)) (hsub (Set.mem_insert_of_mem u (Set.mem_singleton v)))
      (G.ne_of_adj hadj) hadj

lemma toEdgeHypergraph_openNeighborSet_of_isIndepSet {G : SimpleGraph V} {A : Set V}
    (hA : G.IsIndepSet A) :
    hypergraphOpenNeighborSet (toEdgeHypergraph G) A = openNeighborSet G A := by
  ext x
  simp only [hypergraphOpenNeighborSet, toEdgeHypergraph, Set.mem_ofPred_eq, openNeighborSet]
  constructor
  · rintro ⟨e, ⟨u, v, hadj, rfl⟩, hsub⟩
    have hu : u = x ∨ u ∈ A := by simpa using hsub (Set.mem_insert u _)
    have hv : v = x ∨ v ∈ A := by
      simpa using hsub (Set.mem_insert_of_mem u (Set.mem_singleton v))
    rcases hu with rfl | huA <;> rcases hv with rfl | hvA
    · exact absurd rfl (G.ne_of_adj hadj)
    · exact ⟨v, hvA, hadj⟩
    · exact ⟨u, huA, hadj.symm⟩
    · exact absurd hadj (hA huA hvA (G.ne_of_adj hadj))
  · rintro ⟨a, haA, hadj⟩
    refine ⟨{x, a}, ⟨x, a, hadj, rfl⟩, ?_⟩
    exact Set.pair_subset (Set.mem_insert x A) (Set.mem_insert_of_mem x haA)

lemma toEdgeHypergraph_isVertexCover_iff (G : SimpleGraph V) (C : Set V) :
    (toEdgeHypergraph G).IsVertexCover C ↔ G.IsVertexCover C := by
  constructor
  · intro h u v hadj
    obtain ⟨w, hw_pair, hwC⟩ := h {u, v} ⟨u, v, hadj, rfl⟩
    rcases hw_pair with rfl | rfl
    · exact Or.inl hwC
    · exact Or.inr hwC
  · rintro h e ⟨u, v, hadj, rfl⟩
    rcases h hadj with huC | hvC
    · exact ⟨u, Set.mem_insert u _, huC⟩
    · exact ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v), hvC⟩

lemma toEdgeHypergraph_isMinimalVertexCover_iff (G : SimpleGraph V) (C : Set V) :
    (toEdgeHypergraph G).IsMinimalVertexCover C ↔ G.IsMinimalVertexCover C := by
  rw [Hypergraph.isMinimalVertexCover_iff, SimpleGraph.isMinimalVertexCover_iff]
  simp only [toEdgeHypergraph_isVertexCover_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h D hD hDC ↦ (h hD hDC).le, fun h D hD hDC ↦ (hDC.antisymm (h hD hDC)).symm⟩

theorem toEdgeHypergraph_clutterVSet (G : SimpleGraph V) :
    clutterVSet (toEdgeHypergraph G) = graphVSet G := by
  ext A
  simp only [clutterVSet, graphVSet, Set.mem_ofPred_eq, toEdgeHypergraph_isIndepSet_iff]
  refine and_congr_right fun hA ↦ ?_
  rw [toEdgeHypergraph_openNeighborSet_of_isIndepSet hA,
    toEdgeHypergraph_isMinimalVertexCover_iff]

/-- Over a field `K` and finite vertex set `V`, for any independent set `A : Finset V` of a
hypergraph `H`, if `N_H(A)` is a vertex cover of `H`, then
`(H.edgeIdeal K : squarefreeMonomial K A) = coordVarIdeal K (N_H(A))`. -/
theorem colon_squarefreeMonomial_edgeIdeal_eq_coordVarIdeal [Field K] [Finite V]
    (H : Hypergraph V) {A : Finset V} (hA : HypergraphIsIndepSet H (A : Set V))
    (hcov : H.IsVertexCover (hypergraphOpenNeighborSet H (A : Set V))) :
    (H.edgeIdeal K).colon ({MvPolynomial.squarefreeMonomial K A} : Set (MvPolynomial V K)) =
      MvPolynomial.coordVarIdeal K (hypergraphOpenNeighborSet H (A : Set V)) := by
  classical
  have hI_mon : MvPolynomial.IsMonomialIdeal (H.edgeIdeal K) := H.isMonomialIdeal_edgeIdeal K
  have hcol_mon : MvPolynomial.IsMonomialIdeal
      ((H.edgeIdeal K).colon ({MvPolynomial.squarefreeMonomial K A} : Set _)) := by
    rw [MvPolynomial.squarefreeMonomial_eq_monomial]
    exact hI_mon.isMonomialIdeal_colon_singleton_monomial _
  have hdisj : ∀ x ∈ hypergraphOpenNeighborSet H (A : Set V), x ∉ (A : Set V) := by
    rintro x ⟨e, he, hsub⟩ hxA
    have heA : e ⊆ (A : Set V) := hsub.trans (Set.insert_eq_of_mem hxA).subset
    exact hA e he heA
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · rw [MvPolynomial.mem_coordVarIdeal_iff]
    intro m hm
    have hm_col : MvPolynomial.monomial m (1 : K) ∈
        (H.edgeIdeal K).colon ({MvPolynomial.squarefreeMonomial K A} : Set _) :=
      hcol_mon.mem_iff.mp hf m hm
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.squarefreeMonomial_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, H.monomial_mem_edgeIdeal_iff] at hm_col
    obtain ⟨s, hsE, hs_sub⟩ := hm_col
    obtain ⟨x, hxs, hxN⟩ := hcov (s : Set V) hsE
    refine ⟨x, hxN, ?_⟩
    have hx_supp : x ∈ (m + ∑ v ∈ A, Finsupp.single v 1).support := hs_sub hxs
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx_supp
    have hxA0 : (∑ v ∈ A, Finsupp.single v (1 : ℕ)) x = 0 := by
      have hnotA : x ∉ A := hdisj x hxN
      have : (∑ v ∈ A, Finsupp.single v (1 : ℕ)) x =
          ∑ v ∈ A, (Finsupp.single v (1 : ℕ)) x :=
        map_sum (Finsupp.lapply x : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ A
      rw [this]
      exact Finset.sum_eq_zero fun v hv ↦
        Finsupp.single_eq_of_ne (fun hxv : x = v ↦ hnotA (hxv ▸ hv))
    omega
  · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨x, ⟨e, he, hsub⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul,
      MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, H.monomial_mem_edgeIdeal_iff]
    refine ⟨(Set.toFinite e).toFinset, by simpa using he, fun u hu ↦ ?_⟩
    rw [Set.Finite.mem_toFinset] at hu
    have hu_ins : u = x ∨ u ∈ (A : Set V) := by simpa using hsub hu
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    rcases hu_ins with rfl | huA
    · simp
    · have huA' : u ∈ A := Finset.mem_coe.mp huA
      have hsum : (∑ v ∈ A, Finsupp.single v (1 : ℕ)) u =
          ∑ v ∈ A, (Finsupp.single v (1 : ℕ)) u :=
        map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ A
      rw [hsum, Finset.sum_eq_single u (fun _ _ hvu ↦ Finsupp.single_eq_of_ne hvu.symm)
        (fun hnot ↦ absurd huA' hnot), Finsupp.single_eq_same]
      omega

private lemma exists_mem_clutterVSet [Finite V] (H : Hypergraph V) (h_empty : (∅ : Set V) ∉ E(H)) :
    (clutterVSet H).Nonempty := by
  classical
  obtain ⟨M, hM_indep, hM_max⟩ := exists_maximal_subset_finite (HypergraphIsIndepSet H)
    (fun e he hsub ↦ h_empty (Set.eq_empty_of_subset hsub rfl ▸ he))
  have hMc_cov : H.IsVertexCover Mᶜ := by
    intro e he
    by_contra! hnot
    have hdisj : Disjoint e Mᶜ := Set.disjoint_iff_inter_eq_empty.mpr hnot
    have heM : e ⊆ M := fun x hx ↦ by
      by_contra hxM
      exact Set.disjoint_left.mp hdisj hx hxM
    exact hM_indep e he heM
  have hN_M : hypergraphOpenNeighborSet H M = Mᶜ := by
    ext x
    simp only [hypergraphOpenNeighborSet, Set.mem_ofPred_eq, Set.mem_compl_iff]
    refine ⟨fun ⟨e, he, hsub⟩ hxM ↦
      hM_indep e he (hsub.trans (Set.insert_eq_of_mem hxM).subset), fun hxM ↦ ?_⟩
    by_contra! hno_edge
    have hins_indep : HypergraphIsIndepSet H (insert x M) := fun e he hsub ↦ hno_edge e he hsub
    have hsub := hM_max _ hins_indep (Set.subset_insert x M)
    exact hxM (hsub ▸ Set.mem_insert x M)
  have hMc_min : H.IsMinimalVertexCover Mᶜ := by
    rw [Hypergraph.isMinimalVertexCover_iff]
    refine ⟨hMc_cov, fun D hD hDMc ↦ Set.Subset.antisymm (fun x hxMc ↦ ?_) hDMc⟩
    by_contra hxD
    have hxM : x ∉ M := by simpa using hxMc
    have hxN : x ∈ hypergraphOpenNeighborSet H M := hN_M.symm ▸ hxMc
    obtain ⟨e, he, hsub⟩ := hxN
    obtain ⟨y, hye, hyD⟩ := hD e he
    rcases hsub hye with rfl | hyM
    · exact hxD hyD
    · exact hDMc hyD hyM
  obtain ⟨A, ⟨hAM, hNA⟩, _⟩ := exists_minimal_subset_finite
    (fun S : Set V ↦ S ⊆ M ∧ hypergraphOpenNeighborSet H S = Mᶜ) ⟨Set.Subset.rfl, hN_M⟩
  exact ⟨A, fun e he hsub ↦ hM_indep e he (hsub.trans hAM), hNA ▸ hMc_min⟩

/-- Combinatorial characterization of the $v$-number of the edge ideal of a hypergraph: for any
hypergraph `H` on a finite vertex set `V` without empty hyperedges over a field `K`,
`v(I(H)) = min { |A| : A ∈ \mathcal{A}_H }`. -/
theorem vNumber_hypergraph_edgeIdeal_eq_clutterVNumber [Field K] [Finite V]
    (H : Hypergraph V) (h_empty : (∅ : Set V) ∉ E(H)) :
    vNumber (H.edgeIdeal K) = clutterVNumber H := by
  classical
  have hI_mon : MvPolynomial.IsMonomialIdeal (H.edgeIdeal K) := H.isMonomialIdeal_edgeIdeal K
  have hI_rad : (H.edgeIdeal K).IsRadical := H.isRadical_edgeIdeal K
  have hI_ne_top : H.edgeIdeal K ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial V K) ∈ H.edgeIdeal K := htop ▸ Submodule.mem_top
    rw [H.mem_edgeIdeal_iff] at h1
    have h0 : (0 : V →₀ ℕ) ∈ (1 : MvPolynomial V K).support := by
      simp [MvPolynomial.support_one]
    obtain ⟨s, hsE, hs0⟩ := h1 0 h0
    have hs_emp : s = ∅ := by simpa using hs0
    subst hs_emp
    exact h_empty (by simpa using hsE)
  rw [vNumber_eq_sInf_monomial hI_mon, clutterVNumber_def]
  apply le_antisymm
  · obtain ⟨A₀, hA₀⟩ := exists_mem_clutterVSet H h_empty
    have hne_c : {k : ℕ | ∃ A ∈ clutterVSet H, Set.ncard A = k}.Nonempty :=
      ⟨Set.ncard A₀, A₀, hA₀, rfl⟩
    apply csInf_le_csInf (OrderBot.bddBelow _) hne_c
    rintro k ⟨A, ⟨hA_indep, hA_min⟩, rfl⟩
    let A_fin : Finset V := (Set.toFinite A).toFinset
    have hA_coe : (A_fin : Set V) = A := Set.Finite.coe_toFinset _
    have hcol : (H.edgeIdeal K).colon ({MvPolynomial.squarefreeMonomial K A_fin} : Set _) =
        MvPolynomial.coordVarIdeal K (hypergraphOpenNeighborSet H A) := by
      rw [← hA_coe] at hA_indep hA_min ⊢
      exact colon_squarefreeMonomial_edgeIdeal_eq_coordVarIdeal H hA_indep hA_min.isVertexCover
    have hP_ass : MvPolynomial.coordVarIdeal K (hypergraphOpenNeighborSet H A) ∈
        (H.edgeIdeal K).associatedPrimes := by
      rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
      exact ⟨MvPolynomial.isPrime_coordVarIdeal K _,
        MvPolynomial.squarefreeMonomial K A_fin, hcol.symm⟩
    refine ⟨MvPolynomial.coordVarIdeal K (hypergraphOpenNeighborSet H A), hP_ass,
      ∑ v ∈ A_fin, Finsupp.single v 1, ?_, ?_⟩
    · rw [expDeg_finset_sum_single_one, ← Set.ncard_coe_finset, hA_coe]
    · rwa [← MvPolynomial.squarefreeMonomial_eq_monomial]
  · obtain ⟨P, hP, α, hdeg, hcol⟩ := exists_monomial_colon_eq_of_vNumber hI_mon hI_ne_top
    rw [vNumber_eq_sInf_monomial hI_mon] at hdeg
    obtain ⟨⟨T, hP_eq⟩, _⟩ := hI_mon.exists_monomial_colon_eq_of_mem_associatedPrimes hP
    rw [hP_eq] at hcol
    let A : Set V := (α.support : Set V)
    have hA_indep : HypergraphIsIndepSet H A := by
      intro e he hsub
      apply (MvPolynomial.isPrime_coordVarIdeal K T).ne_top
      rw [← hcol]
      ext x
      simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_top, iff_true]
      apply Ideal.mul_mem_left
      rw [H.monomial_mem_edgeIdeal_iff]
      exact ⟨(Set.toFinite e).toFinset, by simpa using he, by simpa [A] using hsub⟩
    have hcov_T : H.IsVertexCover T := by
      intro e he
      let e_fin : Finset V := (Set.toFinite e).toFinset
      have he_mem : MvPolynomial.squarefreeMonomial K e_fin ∈ H.edgeIdeal K := by
        rw [MvPolynomial.squarefreeMonomial_eq_monomial, H.monomial_mem_edgeIdeal_iff]
        refine ⟨e_fin, ?_, fun u hu ↦ ?_⟩
        · simpa [e_fin] using he
        · rw [Finsupp.mem_support_iff]
          have hsum : (∑ v ∈ e_fin, Finsupp.single v (1 : ℕ)) u =
              ∑ v ∈ e_fin, (Finsupp.single v (1 : ℕ)) u :=
            map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ e_fin
          rw [hsum, Finset.sum_eq_single u (fun _ _ hvu ↦ Finsupp.single_eq_of_ne hvu.symm)
            (fun hnot ↦ absurd hu hnot), Finsupp.single_eq_same]
          omega
      have he_col : MvPolynomial.squarefreeMonomial K e_fin ∈ MvPolynomial.coordVarIdeal K T := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
        exact Ideal.mul_mem_right _ (H.edgeIdeal K) he_mem
      rw [MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.mem_coordVarIdeal_iff] at he_col
      obtain ⟨v, hvT, hv_supp⟩ := he_col (∑ u ∈ e_fin, Finsupp.single u 1)
        (by simp [MvPolynomial.support_monomial])
      have hv_e : v ∈ e_fin := by
        by_contra hnot
        have hsum : (∑ u ∈ e_fin, Finsupp.single u (1 : ℕ)) v =
            ∑ u ∈ e_fin, (Finsupp.single u (1 : ℕ)) v :=
          map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ e_fin
        rw [hsum, Finset.sum_eq_zero fun u hu ↦
          Finsupp.single_eq_of_ne (fun hvu : v = u ↦ hnot (hvu ▸ hu))] at hv_supp
        exact hv_supp rfl
      exact ⟨v, by simpa [e_fin] using hv_e, hvT⟩
    have hN_eq_T : hypergraphOpenNeighborSet H A = T := by
      ext v
      simp only [hypergraphOpenNeighborSet]
      constructor
      · rintro ⟨e, he, hsub⟩
        have hv_col : (MvPolynomial.X v : MvPolynomial V K) ∈ MvPolynomial.coordVarIdeal K T := by
          rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul, H.monomial_mem_edgeIdeal_iff]
          refine ⟨(Set.toFinite e).toFinset, by simpa using he, fun u hu ↦ ?_⟩
          rw [Set.Finite.mem_toFinset] at hu
          have hu_ins : u = v ∨ u ∈ A := by simpa using hsub hu
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          rcases hu_ins with rfl | huA
          · simp
          · have hu_pos : 0 < α u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp huA)
            omega
        rw [MvPolynomial.X, MvPolynomial.mem_coordVarIdeal_iff] at hv_col
        obtain ⟨w, hwT, hw_supp⟩ := hv_col (Finsupp.single v 1)
          (by simp [MvPolynomial.support_monomial])
        by_cases hvw : w = v
        · rwa [← hvw]
        · rw [Finsupp.single_eq_of_ne hvw] at hw_supp
          exact absurd rfl hw_supp
      · intro hvT
        have hv_col : (MvPolynomial.X v : MvPolynomial V K) ∈
            (H.edgeIdeal K).colon ({MvPolynomial.monomial α (1 : K)} : Set _) := by
          rw [hcol, MvPolynomial.coordVarIdeal_def]
          exact Ideal.subset_span ⟨v, hvT, rfl⟩
        rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul, H.monomial_mem_edgeIdeal_iff] at hv_col
        obtain ⟨s, hsE, hs_sub⟩ := hv_col
        refine ⟨(s : Set V), by simpa using hsE, fun u hu ↦ ?_⟩
        have hu_supp := hs_sub (Finset.mem_coe.mp hu)
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hu_supp
        by_cases huv : u = v
        · exact Or.inl huv
        · rw [Finsupp.single_eq_of_ne huv, zero_add, ← Finsupp.mem_support_iff] at hu_supp
          exact Or.inr hu_supp
    have hmin_T : H.IsMinimalVertexCover T := by
      rw [Hypergraph.isMinimalVertexCover_iff]
      refine ⟨hcov_T, fun T' hcov_T' hT'T ↦ ?_⟩
      have hle_P : H.edgeIdeal K ≤ MvPolynomial.coordVarIdeal K T' := by
        rw [Hypergraph.edgeIdeal_def, Ideal.span_le]
        rintro _ ⟨s, hsE, rfl⟩
        obtain ⟨v, hvs, hvT'⟩ := hcov_T' (s : Set V) hsE
        dsimp only
        rw [SetLike.mem_coe, MvPolynomial.squarefreeMonomial_eq_monomial,
          MvPolynomial.mem_coordVarIdeal_iff]
        intro m hm
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
        subst hm
        refine ⟨v, hvT', ?_⟩
        have hsum : (∑ u ∈ s, Finsupp.single u (1 : ℕ)) v =
            ∑ u ∈ s, (Finsupp.single u (1 : ℕ)) v :=
          map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ s
        rw [hsum, Finset.sum_eq_single v (fun _ _ hvu ↦ Finsupp.single_eq_of_ne hvu.symm)
          (fun hnot ↦ absurd hvs hnot), Finsupp.single_eq_same]
        omega
      have hP_min : P ∈ (H.edgeIdeal K).minimalPrimes := by
        rw [Ideal.minimalPrimes, Set.mem_ofPred_eq]
        refine ⟨⟨hP.1, fun x hx ↦ ?_⟩, fun Q ⟨hQ_prime, hIQ⟩ hQP ↦ ?_⟩
        · rw [hP_eq, ← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ hx
        · intro x hxP
          have hxm : x * MvPolynomial.monomial α (1 : K) ∈ H.edgeIdeal K := by
            have : x ∈ (H.edgeIdeal K).colon ({MvPolynomial.monomial α (1 : K)} : Set _) := by
              rw [hcol, ← hP_eq]; exact hxP
            rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
          rcases hQ_prime.mem_or_mem (hIQ hxm) with hxQ | hmQ
          · exact hxQ
          · exfalso
            have hmP : MvPolynomial.monomial α (1 : K) ∈ P := hQP hmQ
            have hm2 : MvPolynomial.monomial α (1 : K) * MvPolynomial.monomial α (1 : K) ∈
                H.edgeIdeal K := by
              have : MvPolynomial.monomial α (1 : K) ∈
                  (H.edgeIdeal K).colon ({MvPolynomial.monomial α (1 : K)} : Set _) := by
                rw [hcol, ← hP_eq]; exact hmP
              rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
            have hmI : MvPolynomial.monomial α (1 : K) ∈ H.edgeIdeal K :=
              hI_rad ⟨2, by simpa [sq] using hm2⟩
            apply (MvPolynomial.isPrime_coordVarIdeal K T).ne_top
            rw [← hcol]
            ext y
            simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_top, iff_true]
            exact Ideal.mul_mem_left _ _ hmI
      have hQ_eq : MvPolynomial.coordVarIdeal K T' = MvPolynomial.coordVarIdeal K T := by
        have h1 := hP_min.2 ⟨MvPolynomial.isPrime_coordVarIdeal K T', hle_P⟩
          (hP_eq ▸ MvPolynomial.coordVarIdeal_mono K hT'T)
        exact le_antisymm (MvPolynomial.coordVarIdeal_mono K hT'T) (hP_eq.symm.le.trans h1)
      ext v
      refine ⟨fun hv ↦ ?_, fun hv ↦ hT'T hv⟩
      have hv_mem : (MvPolynomial.X v : MvPolynomial V K) ∈ MvPolynomial.coordVarIdeal K T' := by
        rw [hQ_eq, MvPolynomial.coordVarIdeal_def]
        exact Ideal.subset_span ⟨v, hv, rfl⟩
      rw [MvPolynomial.X, MvPolynomial.mem_coordVarIdeal_iff] at hv_mem
      obtain ⟨w, hwT', hw_supp⟩ := hv_mem (Finsupp.single v 1)
        (by simp [MvPolynomial.support_monomial])
      by_cases hvw : w = v
      · rwa [← hvw]
      · rw [Finsupp.single_eq_of_ne hvw] at hw_supp
        exact absurd rfl hw_supp
    have hA_mem : A ∈ clutterVSet H := ⟨hA_indep, hN_eq_T ▸ hmin_T⟩
    have hmem : Set.ncard A ∈ {k : ℕ | ∃ A ∈ clutterVSet H, Set.ncard A = k} :=
      ⟨A, hA_mem, rfl⟩
    refine (Nat.sInf_le hmem).trans ?_
    rw [Set.ncard_coe_finset, ← hdeg]
    exact support_card_le_expDeg α

/-- Combinatorial characterization of the $v$-number of the edge ideal of a simple graph: for any
simple graph `G` on a finite vertex set `V` over a field `K`,
`v(I(G)) = v(G) = min { |A| : A ∈ \mathcal{A}_G }`. -/
theorem vNumber_simpleGraph_edgeIdeal_eq_graphVNumber [Field K] [Finite V]
    (G : SimpleGraph V) :
    vNumber (G.edgeIdeal K) = graphVNumber G := by
  have h_empty : (∅ : Set V) ∉ E(toEdgeHypergraph G) := by
    rintro ⟨u, v, _, hemp⟩
    have hu : u ∈ (∅ : Set V) := hemp ▸ Set.mem_insert u {v}
    exact hu
  rw [← toEdgeHypergraph_edgeIdeal K G,
    vNumber_hypergraph_edgeIdeal_eq_clutterVNumber (toEdgeHypergraph G) h_empty,
    clutterVNumber_def, graphVNumber_def, toEdgeHypergraph_clutterVSet]

private lemma exists_mem_graphVSet [Finite V] (G : SimpleGraph V) : (graphVSet G).Nonempty := by
  classical
  obtain ⟨M, hM_indep, hM_max⟩ := exists_maximal_subset_finite (fun S : Set V ↦ G.IsIndepSet S)
    (by simp)
  have hMc_cov : G.IsVertexCover Mᶜ := by
    intro u v hadj
    by_contra! hnot
    have huM : u ∈ M := by simpa using hnot.1
    have hvM : v ∈ M := by simpa using hnot.2
    exact hM_indep huM hvM (G.ne_of_adj hadj) hadj
  have hN_M : openNeighborSet G M = Mᶜ := by
    ext x
    simp only [openNeighborSet, Set.mem_ofPred_eq, Set.mem_compl_iff]
    refine ⟨fun ⟨a, haM, hadj⟩ hxM ↦ hM_indep hxM haM (G.ne_of_adj hadj) hadj, fun hxM ↦ ?_⟩
    by_contra! hno_adj
    have hins_indep : G.IsIndepSet (insert x M) := by
      intro a ha b hb hab hadj
      rcases Set.mem_insert_iff.mp ha with rfl | haM <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbM
      · exact hab rfl
      · exact hno_adj b hbM hadj
      · exact hno_adj a haM hadj.symm
      · exact hM_indep haM hbM hab hadj
    have hsub := hM_max _ hins_indep (Set.subset_insert x M)
    exact hxM (hsub ▸ Set.mem_insert x M)
  have hMc_min : G.IsMinimalVertexCover Mᶜ := by
    rw [SimpleGraph.isMinimalVertexCover_iff]
    refine ⟨hMc_cov, fun D hD hDMc x hxMc ↦ ?_⟩
    by_contra hxD
    have hxM : x ∉ M := by simpa using hxMc
    have hex_adj : ∃ a ∈ M, G.Adj x a := by
      have : x ∈ openNeighborSet G M := hN_M.symm ▸ hxMc
      exact this
    obtain ⟨a, haM, hadj⟩ := hex_adj
    rcases hD hadj with hxD' | haD
    · exact hxD hxD'
    · exact hDMc haD haM
  obtain ⟨A, ⟨hAM, hNA⟩, _⟩ := exists_minimal_subset_finite
    (fun S : Set V ↦ S ⊆ M ∧ openNeighborSet G S = Mᶜ) ⟨Set.Subset.rfl, hN_M⟩
  exact ⟨A, hM_indep.mono hAM, hNA ▸ hMc_min⟩

/-- Every simple graph `G` on a finite vertex set `V` admits an independent set `A ∈ \mathcal{A}_G`
realizing `v(G) = Set.ncard A`. -/
theorem exists_optimal_indepSet_of_graphVNumber [Finite V] (G : SimpleGraph V) :
    ∃ A ∈ graphVSet G, Set.ncard A = graphVNumber G := by
  obtain ⟨A₀, hA₀⟩ := exists_mem_graphVSet G
  have hnonempty : {k : ℕ | ∃ A ∈ graphVSet G, Set.ncard A = k}.Nonempty :=
    ⟨Set.ncard A₀, A₀, hA₀, rfl⟩
  rw [graphVNumber_def]
  exact Nat.sInf_mem hnonempty

end CombinatorialVNumber

end Papers.arxiv_2308_08604
