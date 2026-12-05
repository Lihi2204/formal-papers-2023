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

public import Papers.arxiv_2303_03045.Contours

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Contour Counting on the Order-$2$ Cayley Tree (Lemma 3)

Combinatorial proof of Lemma 3 (Eq. (19)) from Section 5 of Rahmatullaev, Rasulova, and Asqarov
(`arXiv:2303.03045v1`, lines 580–584): on the Cayley tree $\Gamma^2$, the number
$N_r(x) = |\{\gamma : x \in \gamma,\, |\gamma| = r\}|$ of contours of length $r$ touching a
given vertex or unit ball satisfies $N_r(x) \le 2 (4e)^{2r}$.

## Main declarations

* `Papers.arxiv_2303_03045.card_edgeBoundary_eq_mul_add_two`,
  `Papers.arxiv_2303_03045.card_edgeBoundary_eq_add_two`: exact edge-boundary cardinality
  $|\partial_{\mathrm{edge}} S| = |S| + 2$ for finite nonempty connected subtrees $S \subseteq G_2$.
* `Papers.arxiv_2303_03045.card_contourSupp_eq_of_isContour`,
  `Papers.arxiv_2303_03045.card_edgeFinset_add_one_le_edgeFinsetVertices`,
  `Papers.arxiv_2303_03045.card_edgeFinsetVertices_le_contourLen`,
  `Papers.arxiv_2303_03045.four_le_contourLen_of_isContour`,
  `Papers.arxiv_2303_03045.card_contourSupp_lt_contourLen`: contour support, vertex, and length
  inequalities ($|\mathrm{Int}\,\gamma| + 2|\gamma_{\mathrm{sub}}| = |\mathrm{supp}\,\gamma| <
  |V(\mathrm{supp}\,\gamma)| \le |\gamma|$ and $|\gamma| \ge 4$).
* `Papers.arxiv_2303_03045.exists_connected_superset_of_isContour`: spanning connected subtree
  $S_\gamma$ containing $\mathrm{Int}\,\gamma \cup V(\mathrm{supp}\,\gamma)$ of cardinality at
  most $2|\gamma| - 4$.
* `Papers.arxiv_2303_03045.contourSetAtVertex`, `Papers.arxiv_2303_03045.contourSetAtBall`,
  `Papers.arxiv_2303_03045.finite_contourSetAtVertex`,
  `Papers.arxiv_2303_03045.finite_contourSetAtBall`,
  `Papers.arxiv_2303_03045.lemma3_ncard_contourSetAtVertex_le`,
  `Papers.arxiv_2303_03045.lemma3_ncard_contourSetAtBall_le`,
  `Papers.arxiv_2303_03045.lemma3_contour_counting`: finiteness and explicit $2 (4e)^{2r}$ bound
  for both vertex-interior and unit-ball interpretations of $N_r(x)$.

## Source correspondence

Corresponds to Section 5 (Lemma 3, Eq. (19), `main.tex` lines 580–584) of `arXiv:2303.03045v1`:
* `N_r(x)` and Lemma 3: `contourSetAtVertex`, `contourSetAtBall`, `finite_contourSetAtVertex`,
  `finite_contourSetAtBall`, `lemma3_ncard_contourSetAtVertex_le`,
  `lemma3_ncard_contourSetAtBall_le`, `lemma3_contour_counting`.

## Formalization Notes

None for Lemma 3 itself (built on the repaired vertex-edge boundary `edgeBoundary` and
`IsContour` from `Subcontours.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

section TreeBoundaryCardinality

private lemma card_neighborFinset_induce_eq {k : ℕ} {S : Finset (CayleyGroup k)}
    [DecidableRel ((cayleyTree k).induce (S : Set (CayleyGroup k))).Adj]
    (u : ↥(S : Set (CayleyGroup k))) :
    (((cayleyTree k).induce (S : Set (CayleyGroup k))).neighborFinset u).card =
      ((directNeighbors k u.1).filter (· ∈ S)).card := by
  classical
  refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hv
    exact Finset.mem_filter.mpr ⟨mem_directNeighbors_iff.mpr hv, v.2⟩
  · rw [Finset.mem_filter, mem_directNeighbors_iff] at hw
    exact ⟨⟨w, hw.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1, rfl⟩

private lemma card_edgeBoundary_eq_sum_filter_notMem {k : ℕ} (S : Finset (CayleyGroup k)) :
    (edgeBoundary k S).card = ∑ u ∈ S, ((directNeighbors k u).filter (· ∉ S)).card := by
  classical
  rw [← Finset.card_sigma]
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
    (fun p₁ h1 p₂ h2 heq ↦ ?_) (fun e he ↦ ?_)).symm
  · rcases p with ⟨u, v⟩
    rw [Finset.mem_sigma, Finset.mem_filter, mem_directNeighbors_iff] at hp
    exact mem_edgeBoundary_mk_iff.mpr ⟨hp.2.1, Or.inl ⟨hp.1, hp.2.2⟩⟩
  · rcases p₁ with ⟨u₁, v₁⟩
    rcases p₂ with ⟨u₂, v₂⟩
    rw [Finset.mem_sigma, Finset.mem_filter] at h1 h2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.1 h2.2.2
  · obtain ⟨hadj, u, hu, v, hv, heq⟩ := mem_edgeBoundary_iff.mp he
    rw [heq, SimpleGraph.mem_edgeSet] at hadj
    exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨hu, Finset.mem_filter.mpr
      ⟨mem_directNeighbors_iff.mpr hadj, hv⟩⟩, heq.symm⟩

/-- Exact edge-boundary cardinality identity for a finite nonempty connected vertex set in
$\Gamma^k$: $|\partial_{\mathrm{edge}} S| + 2(|S| - 1) = (k + 1)|S|$. -/
theorem card_edgeBoundary_eq_mul_add_two {k : ℕ} {S : Finset (CayleyGroup k)}
    (hS : S.Nonempty) (hconn : treeInducedConnected k S) :
    (edgeBoundary k S).card + 2 * (S.card - 1) = (k + 1) * S.card := by
  classical
  let G : SimpleGraph ↥(S : Set (CayleyGroup k)) := (cayleyTree k).induce (S : Set (CayleyGroup k))
  have hG_acyc : G.IsAcyclic := (cayleyTree_isAcyclic k).induce _
  have hG_tree : G.IsTree := ⟨(treeInducedConnected_def k S).mp hconn, hG_acyc⟩
  have hG_edges : G.edgeFinset.card + 1 = S.card := by
    simpa [Fintype.card_coe] using hG_tree.card_edgeFinset
  have hG_degsum : ∑ u : ↥(S : Set (CayleyGroup k)), G.degree u = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hdeg_in : ∑ u ∈ S, ((directNeighbors k u).filter (· ∈ S)).card = 2 * G.edgeFinset.card := by
    rw [← hG_degsum, ← Finset.sum_coe_sort S fun u ↦ ((directNeighbors k u).filter (· ∈ S)).card]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree, card_neighborFinset_induce_eq]
  have hpart : ∀ u ∈ S,
      ((directNeighbors k u).filter (· ∈ S)).card +
        ((directNeighbors k u).filter (· ∉ S)).card = k + 1 := by
    intro u _
    rw [Finset.card_filter_add_card_filter_not (s := directNeighbors k u) (p := (· ∈ S)),
      card_directNeighbors]
  have hsum_part :
      ∑ u ∈ S, ((directNeighbors k u).filter (· ∈ S)).card +
        ∑ u ∈ S, ((directNeighbors k u).filter (· ∉ S)).card = (k + 1) * S.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpart, Finset.sum_const, smul_eq_mul,
      mul_comm]
  rw [hdeg_in, ← card_edgeBoundary_eq_sum_filter_notMem] at hsum_part
  have hpos : 1 ≤ S.card := hS.card_pos
  omega

/-- On $\Gamma^2$, every finite nonempty connected vertex set $S$ has edge boundary of cardinality
$|\partial_{\mathrm{edge}} S| = |S| + 2$. -/
theorem card_edgeBoundary_eq_add_two {S : Finset (CayleyGroup 2)}
    (hS : S.Nonempty) (hconn : treeInducedConnected 2 S) :
    (edgeBoundary 2 S).card = S.card + 2 := by
  have h := card_edgeBoundary_eq_mul_add_two hS hconn
  have hpos : 1 ≤ S.card := hS.card_pos
  omega

end TreeBoundaryCardinality

section ContourLengthAndSizeBounds

private lemma pairwiseDisjoint_of_isContour {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : IsContour k hk γ) :
    (γ : Set (Finset (Sym2 (CayleyGroup k)))).PairwiseDisjoint id := by
  intro T₁ hT1 T₂ hT2 hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he1 he2
  dsimp only [id_eq] at he1 he2
  have hb1 : edgeBoundary k (edgeCutInterior k hk T₁) = T₁ := (hγ.2.1 T₁ hT1).2.2
  have hb2 : edgeBoundary k (edgeCutInterior k hk T₂) = T₂ := (hγ.2.1 T₂ hT2).2.2
  rw [← hb1, mem_edgeBoundary_iff] at he1
  rw [← hb2, mem_edgeBoundary_iff] at he2
  obtain ⟨hadj1, u₁, hu1, v₁, hv1, rfl⟩ := he1
  obtain ⟨hadj2, u₂, hu2, v₂, hv2, heq⟩ := he2
  rw [SimpleGraph.mem_edgeSet] at hadj1
  have hsep := hγ.2.2.1 T₁ hT1 T₂ hT2 hne
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hsep u₁ hu1 u₁ hu2).1 rfl
  · exact (hsep u₁ hu1 v₁ hu2).2 hadj1

/-- For any contour $\gamma$ on $\Gamma^2$, $|\mathrm{supp}\,\gamma| = |\mathrm{Int}\,\gamma| +
2|\gamma_{\mathrm{sub}}|$. -/
theorem card_contourSupp_eq_of_isContour {hk : 1 ≤ 2}
    {γ : Finset (Finset (Sym2 (CayleyGroup 2)))} (hγ : IsContour 2 hk γ) :
    (contourSupp γ).card = (contourInt 2 hk γ).card + 2 * γ.card := by
  classical
  have hdisj_int : (γ : Set (Finset (Sym2 (CayleyGroup 2)))).PairwiseDisjoint
      (edgeCutInterior 2 hk) := by
    intro T₁ hT1 T₂ hT2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    exact (hγ.2.2.1 T₁ hT1 T₂ hT2 hne u hu1 u hu2).1 rfl
  have hInt_card : (contourInt 2 hk γ).card = ∑ T ∈ γ, (edgeCutInterior 2 hk T).card := by
    rw [hγ.contourInt_eq_biUnion.1, Finset.card_biUnion hdisj_int]
  have hsupp_card : (contourSupp γ).card = ∑ T ∈ γ, T.card := by
    change (γ.biUnion id).card = _
    exact Finset.card_biUnion (pairwiseDisjoint_of_isContour hγ)
  have hT_eq : ∀ T ∈ γ, T.card = (edgeCutInterior 2 hk T).card + 2 := by
    intro T hT
    obtain ⟨hneT, hconnT, hbT⟩ := hγ.2.1 T hT
    nth_rw 1 [← hbT]
    exact card_edgeBoundary_eq_add_two hneT hconnT
  rw [hsupp_card, hInt_card, Finset.sum_congr rfl hT_eq, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_comm γ.card 2]

/-- Any nonempty finite set $E$ of edges of $\Gamma^k$ spans an acyclic forest on $V(E)$, hence
satisfies $|E| + 1 \le |V(E)|$. -/
theorem card_edgeFinset_add_one_le_edgeFinsetVertices {k : ℕ}
    {E : Finset (Sym2 (CayleyGroup k))} (hE : E.Nonempty)
    (hsub : ∀ e ∈ E, e ∈ (cayleyTree k).edgeSet) :
    E.card + 1 ≤ (edgeFinsetVertices E).card := by
  classical
  let V := ↥(edgeFinsetVertices E : Set (CayleyGroup k))
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ s(u.1, v.1) ∈ E
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h ↦
        (cayleyTree k).not_isDiag_of_mem_edgeSet (hsub _ h) (Sym2.mk_isDiag_iff.mpr rfl)⟩ }
  have hH_le : H ≤ (cayleyTree k).induce (edgeFinsetVertices E : Set (CayleyGroup k)) :=
    fun u v huv ↦ hsub _ huv
  have hH_acyc : H.IsAcyclic := ((cayleyTree_isAcyclic k).induce _).anti hH_le
  have hV_ne : Nonempty V := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨x, mem_edgeFinsetVertices_iff.mpr ⟨s(x, y), he, Sym2.mem_mk_left x y⟩⟩⟩
  have hle := hH_acyc.ncard_edgeSet_add_one_le_card
  have hcard_V : Nat.card V = (edgeFinsetVertices E).card := by
    dsimp only [V]
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcard_E : H.edgeSet.ncard = E.card := by
    have heq : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
    rw [heq]
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_)
      (fun e₁ _ e₂ _ heq ↦ ?_) (fun e he ↦ ?_)
    · induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he
    · induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    · induction e using Sym2.ind with
      | _ x y =>
        have hx : x ∈ edgeFinsetVertices E := mem_edgeFinsetVertices_iff.mpr
          ⟨s(x, y), he, Sym2.mem_mk_left x y⟩
        have hy : y ∈ edgeFinsetVertices E := mem_edgeFinsetVertices_iff.mpr
          ⟨s(x, y), he, Sym2.mem_mk_right x y⟩
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
  omega

/-- Every vertex incident to $\mathrm{supp}\,\gamma$ contributes an improper ball to $\mathrm{imp}\,
\gamma$, so $|V(\mathrm{supp}\,\gamma)| \le |\gamma|$. -/
theorem card_edgeFinsetVertices_le_contourLen {k : ℕ} (hk : 1 ≤ k)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : IsContour k hk γ) :
    (edgeFinsetVertices (contourSupp γ)).card ≤ contourLen k hk γ := by
  classical
  rw [contourLen_def]
  refine Finset.card_le_card_of_injOn (unitBallEquiv hk) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ (unitBallEquiv hk).injective h)
  have hdom : unitBallEquiv hk w ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
    rw [mem_ballDomain_iff]
    exact ⟨w, Finset.mem_inter.mpr ⟨by rw [unitBallEquiv_coe]; exact self_mem_unitBall k w, hw⟩⟩
  have hcen : unitBallCenter (unitBallEquiv hk w) = w := unitBallCenter_unitBall hk w
  have hcnt_le := flippedNeighborCount_le k (contourSpinConfig k hk γ) w
  rw [Finset.mem_coe, mem_impBalls_iff]
  cases hspin : contourSpinConfig k hk γ w
  · right
    refine ⟨flippedNeighborCount k (contourSpinConfig k hk γ) w,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcnt_le⟩, mem_impMinusBalls_iff.mpr ?_⟩
    rw [hcen]
    exact ⟨hdom, hspin, rfl⟩
  · left
    have hw_not : w ∉ contourInt k hk γ := contourSpinConfig_eq_true_iff.mp hspin
    obtain ⟨e, he, hwe⟩ := mem_edgeFinsetVertices_iff.mp hw
    have he_bd : e ∈ edgeBoundary k (contourInt k hk γ) := hγ.contourInt_eq_biUnion.2 ▸ he
    obtain ⟨hadj, u, hu, v, hv, rfl⟩ := mem_edgeBoundary_iff.mp he_bd
    rw [SimpleGraph.mem_edgeSet] at hadj
    have huv_w : w = v ∧ (cayleyTree k).Adj w u := by
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact absurd hu hw_not
      · exact ⟨rfl, hadj.symm⟩
    have hu_false : contourSpinConfig k hk γ u = false :=
      contourSpinConfig_eq_false_iff.mpr hu
    have hpos : 1 ≤ flippedNeighborCount k (contourSpinConfig k hk γ) w := by
      rw [flippedNeighborCount_def]
      refine Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨mem_directNeighbors_iff.mpr huv_w.2, ?_⟩⟩
      simp [hu_false, hspin]
    refine ⟨flippedNeighborCount k (contourSpinConfig k hk γ) w,
      Finset.mem_Icc.mpr ⟨hpos, hcnt_le⟩, mem_impPlusBalls_iff.mpr ?_⟩
    rw [hcen]
    exact ⟨hdom, hspin, rfl⟩

/-- On $\Gamma^2$, every contour $\gamma$ has at least $4$ improper balls ($|\gamma| \ge 4$) and
satisfies $|\mathrm{supp}\,\gamma| < |\gamma|$. -/
theorem card_contourSupp_lt_contourLen {hk : 1 ≤ 2}
    {γ : Finset (Finset (Sym2 (CayleyGroup 2)))} (hγ : IsContour 2 hk γ) :
    (contourSupp γ).card < contourLen 2 hk γ ∧ 4 ≤ contourLen 2 hk γ := by
  have hsub : ∀ e ∈ contourSupp γ, e ∈ (cayleyTree 2).edgeSet := by
    intro e he
    have he_bd : e ∈ edgeBoundary 2 (contourInt 2 hk γ) := hγ.contourInt_eq_biUnion.2 ▸ he
    exact (mem_edgeBoundary_iff.mp he_bd).1
  have h1 : (contourSupp γ).card + 1 ≤ (edgeFinsetVertices (contourSupp γ)).card :=
    card_edgeFinset_add_one_le_edgeFinsetVertices hγ.supp_nonempty hsub
  have h2 := card_edgeFinsetVertices_le_contourLen hk hγ
  have hsupp_eq := card_contourSupp_eq_of_isContour hγ
  have hγ_pos : 1 ≤ γ.card := Finset.card_pos.mpr hγ.1
  have hInt_pos : 1 ≤ (contourInt 2 hk γ).card := by
    obtain ⟨T, hT⟩ := hγ.1
    obtain ⟨⟨u, hu⟩, _⟩ := hγ.2.1 T hT
    refine Finset.card_pos.mpr ⟨u, ?_⟩
    rw [hγ.contourInt_eq_biUnion.1, Finset.mem_biUnion]
    exact ⟨T, hT, hu⟩
  omega

end ContourLengthAndSizeBounds

section ConnectedSpanningSubtree

private lemma treeInducedConnected_union_of_adj {k : ℕ} {A B : Finset (CayleyGroup k)}
    (hA : treeInducedConnected k A) (hB : treeInducedConnected k B)
    {a b : CayleyGroup k} (ha : a ∈ A) (hb : b ∈ B) (hadj : (cayleyTree k).Adj a b) :
    treeInducedConnected k (A ∪ B) := by
  rw [treeInducedConnected_def] at hA hB ⊢
  let fA : ((cayleyTree k).induce (A : Set (CayleyGroup k))) →g
      ((cayleyTree k).induce ((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k))) :=
    ⟨fun z ↦ ⟨z.1, Finset.mem_union_left B z.2⟩, fun h ↦ h⟩
  let fB : ((cayleyTree k).induce (B : Set (CayleyGroup k))) →g
      ((cayleyTree k).induce ((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k))) :=
    ⟨fun z ↦ ⟨z.1, Finset.mem_union_right A z.2⟩, fun h ↦ h⟩
  have hreach_a : ∀ x : ↥((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k)),
      ((cayleyTree k).induce ((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k))).Reachable
        ⟨a, Finset.mem_union_left B ha⟩ x := by
    rintro ⟨x, hx⟩
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hxA | hxB
    · obtain ⟨p⟩ := hA ⟨a, ha⟩ ⟨x, hxA⟩
      exact ⟨p.map fA⟩
    · have hstep : ((cayleyTree k).induce
          ((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k))).Adj
          ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ := hadj
      obtain ⟨q⟩ := hB ⟨b, hb⟩ ⟨x, hxB⟩
      exact (SimpleGraph.Adj.reachable hstep).trans ⟨q.map fB⟩
  refine @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hreach_a x).symm.trans (hreach_a y))
    ⟨⟨a, Finset.mem_union_left B ha⟩⟩

private lemma treeInducedConnected_singleton (k : ℕ) (x : CayleyGroup k) :
    treeInducedConnected k {x} := by
  rw [treeInducedConnected_def]
  refine @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨x, Finset.mem_singleton_self x⟩⟩
  rw [show a = ⟨x, Finset.mem_singleton_self x⟩ from Subtype.ext (Finset.mem_singleton.mp a.2),
    show b = ⟨x, Finset.mem_singleton_self x⟩ from Subtype.ext (Finset.mem_singleton.mp b.2)]

private lemma treeInducedConnected_union_walk {k : ℕ} {A B : Finset (CayleyGroup k)}
    (hA : treeInducedConnected k A) (hB : treeInducedConnected k B)
    {a b : CayleyGroup k} (ha : a ∈ A) (hb : b ∈ B) (p : (cayleyTree k).Walk a b) :
    treeInducedConnected k (A ∪ B ∪ p.support.toFinset) := by
  induction p generalizing A with
  | nil =>
    rename_i u
    have hsub : A ∪ B ∪ ({u} : Finset (CayleyGroup k)) = A ∪ B := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim id fun hx ↦ Or.inl (hx ▸ ha), Or.inl⟩
    have hAB : treeInducedConnected k (A ∪ B) := by
      rw [treeInducedConnected_def] at hA hB ⊢
      let fA : ((cayleyTree k).induce (A : Set (CayleyGroup k))) →g
          ((cayleyTree k).induce ((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k))) :=
        ⟨fun z ↦ ⟨z.1, Finset.mem_union_left B z.2⟩, fun h ↦ h⟩
      let fB : ((cayleyTree k).induce (B : Set (CayleyGroup k))) →g
          ((cayleyTree k).induce ((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k))) :=
        ⟨fun z ↦ ⟨z.1, Finset.mem_union_right A z.2⟩, fun h ↦ h⟩
      have hreach_a : ∀ x : ↥((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k)),
          ((cayleyTree k).induce ((A ∪ B : Finset (CayleyGroup k)) : Set (CayleyGroup k))).Reachable
            ⟨u, Finset.mem_union_left B ha⟩ x := by
        rintro ⟨x, hx⟩
        rw [Finset.mem_coe, Finset.mem_union] at hx
        rcases hx with hxA | hxB
        · obtain ⟨p⟩ := hA ⟨u, ha⟩ ⟨x, hxA⟩; exact ⟨p.map fA⟩
        · obtain ⟨q⟩ := hB ⟨u, hb⟩ ⟨x, hxB⟩; exact ⟨q.map fB⟩
      exact @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hreach_a x).symm.trans (hreach_a y))
        ⟨⟨u, Finset.mem_union_left B ha⟩⟩
    simpa [SimpleGraph.Walk.support_nil, List.toFinset_cons, hsub] using hAB
  | @cons u v _ hadj q ih =>
    have hAv : treeInducedConnected k (A ∪ {v}) :=
      treeInducedConnected_union_of_adj hA (treeInducedConnected_singleton k v) ha
        (Finset.mem_singleton_self v) hadj
    have hih := ih hAv (Finset.mem_union_right A (Finset.mem_singleton_self v)) hb
    have hset : A ∪ {v} ∪ B ∪ q.support.toFinset =
        A ∪ B ∪ (SimpleGraph.Walk.cons hadj q).support.toFinset := by
      ext x
      simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      have hvq : v ∈ q.support.toFinset := List.mem_toFinset.mpr q.start_mem_support
      constructor
      · rintro (((hx | rfl) | hx) | hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr (Or.inr hvq)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (Or.inr hx)
      · rintro ((hx | hx) | rfl | hx)
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl (Or.inl ha))
        · exact Or.inr hx
    rwa [hset] at hih

private lemma single_subcontour_connected_and_card {hk : 1 ≤ 2}
    {γ : Finset (Finset (Sym2 (CayleyGroup 2)))}
    {T : Finset (Sym2 (CayleyGroup 2))} (hT : T ∈ γ) (hγ : IsContour 2 hk γ) :
    let S := edgeCutInterior 2 hk T ∪ edgeFinsetVertices T
    treeInducedConnected 2 S ∧ S.card + 2 ≤ 2 * T.card := by
  intro S
  obtain ⟨hneT, hconnT, hbT⟩ := hγ.2.1 T hT
  have hV_conn : treeInducedConnected 2 S := by
    rw [treeInducedConnected_def]
    obtain ⟨r, hr⟩ := hneT
    have hreach_r : ∀ x : ↥(S : Set (CayleyGroup 2)),
        ((cayleyTree 2).induce (S : Set (CayleyGroup 2))).Reachable
          ⟨r, Finset.mem_union_left _ hr⟩ x := by
      rintro ⟨x, hx⟩
      rw [Finset.mem_coe, Finset.mem_union] at hx
      rcases hx with hxI | hxV
      · obtain ⟨p⟩ := (treeInducedConnected_def 2 _).mp hconnT ⟨r, hr⟩ ⟨x, hxI⟩
        let hom : ((cayleyTree 2).induce (edgeCutInterior 2 hk T : Set (CayleyGroup 2))) →g
            ((cayleyTree 2).induce (S : Set (CayleyGroup 2))) :=
          ⟨fun z ↦ ⟨z.1, Finset.mem_union_left _ z.2⟩, fun h ↦ h⟩
        exact ⟨p.map hom⟩
      · obtain ⟨e, he, hxe⟩ := mem_edgeFinsetVertices_iff.mp hxV
        have he_bd : e ∈ edgeBoundary 2 (edgeCutInterior 2 hk T) := hbT.symm ▸ he
        obtain ⟨hadj, u, hu, v, hv, rfl⟩ := mem_edgeBoundary_iff.mp he_bd
        rw [SimpleGraph.mem_edgeSet] at hadj
        obtain ⟨p⟩ := (treeInducedConnected_def 2 _).mp hconnT ⟨r, hr⟩ ⟨u, hu⟩
        let hom : ((cayleyTree 2).induce (edgeCutInterior 2 hk T : Set (CayleyGroup 2))) →g
            ((cayleyTree 2).induce (S : Set (CayleyGroup 2))) :=
          ⟨fun z ↦ ⟨z.1, Finset.mem_union_left _ z.2⟩, fun h ↦ h⟩
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact ⟨p.map hom⟩
        · have hstep : ((cayleyTree 2).induce (S : Set (CayleyGroup 2))).Adj
              ⟨u, Finset.mem_union_left _ hu⟩ ⟨x, Finset.mem_union_right _ hxV⟩ := hadj
          exact ⟨(p.map hom).append (SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil)⟩
    exact @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hreach_r x).symm.trans (hreach_r y))
      ⟨⟨r, Finset.mem_union_left _ hr⟩⟩
  have hT_card : T.card = (edgeCutInterior 2 hk T).card + 2 := by
    nth_rw 1 [← hbT]
    exact card_edgeBoundary_eq_add_two hneT hconnT
  have hout_card : (edgeFinsetVertices T \ edgeCutInterior 2 hk T).card ≤ T.card := by
    classical
    refine Finset.card_le_card_of_surjOn (fun e ↦
      if h : e ∈ edgeBoundary 2 (edgeCutInterior 2 hk T) then
        (mem_edgeBoundary_iff.mp h).2.choose_spec.2.choose
      else 1) ?_
    intro x hx
    rw [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe] at hx
    obtain ⟨e, he, hxe⟩ := mem_edgeFinsetVertices_iff.mp hx.1
    have he_bd : e ∈ edgeBoundary 2 (edgeCutInterior 2 hk T) := hbT.symm ▸ he
    refine ⟨e, Finset.mem_coe.mpr he, ?_⟩
    dsimp only
    rw [dite_eq_left he_bd]
    have hsp1 := (mem_edgeBoundary_iff.mp he_bd).2.choose_spec
    have hsp2 := hsp1.2.choose_spec
    set u := (mem_edgeBoundary_iff.mp he_bd).2.choose
    set v := hsp1.2.choose
    have heq : e = s(u, v) := hsp2.2
    rw [heq] at hxe
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact absurd hsp1.1 hx.2
    · rfl
  have hS_split : S.card ≤ (edgeCutInterior 2 hk T).card +
      (edgeFinsetVertices T \ edgeCutInterior 2 hk T).card := by
    have h := Finset.card_union_le (edgeCutInterior 2 hk T)
      (edgeFinsetVertices T \ edgeCutInterior 2 hk T)
    rwa [Finset.union_sdiff_self_eq_union] at h
  exact ⟨hV_conn, by omega⟩

private lemma exists_adj_across_cut_of_subcontourConnected {k : ℕ}
    {γ A : Finset (Finset (Sym2 (CayleyGroup k)))} (hconn : IsSubcontourConnected k γ)
    (hAsub : A ⊆ γ) (hAne : A.Nonempty) (hproper : A.card < γ.card) :
    ∃ T₁ ∈ A, ∃ T₂ ∈ γ \ A, SubcontourAdj k T₁ T₂ := by
  obtain ⟨T₀, hT0⟩ := hAne
  have hex : ∃ T' ∈ γ, T' ∉ A := by
    by_contra hnone
    push Not at hnone
    have hle : γ.card ≤ A.card := Finset.card_le_card hnone
    omega
  obtain ⟨T', hT', hT'not⟩ := hex
  have hreach := hconn T₀ (hAsub hT0) T' hT'
  clear hconn hproper hT'
  induction hreach with
  | refl => exact absurd hT0 hT'not
  | @tail B C _ hBC ih =>
    by_cases hB : B ∈ A
    · exact ⟨B, hB, C, Finset.mem_sdiff.mpr ⟨hBC.2.1, hT'not⟩, hBC.2.2⟩
    · exact ih hB

/-- For any contour $\gamma$ on $\Gamma^2$, there is a connected subtree $S_\gamma$ containing
$\mathrm{Int}\,\gamma \cup V(\mathrm{supp}\,\gamma)$ of cardinality at most $2|\gamma| - 4$. -/
theorem exists_connected_superset_of_isContour {hk : 1 ≤ 2}
    {γ : Finset (Finset (Sym2 (CayleyGroup 2)))} (hγ : IsContour 2 hk γ) :
    ∃ S : Finset (CayleyGroup 2), treeInducedConnected 2 S ∧
      contourInt 2 hk γ ⊆ S ∧ edgeFinsetVertices (contourSupp γ) ⊆ S ∧
      S.card ≤ 2 * contourLen 2 hk γ - 4 := by
  classical
  have hstep : ∀ n : ℕ, n < γ.card →
      ∃ A : Finset (Finset (Sym2 (CayleyGroup 2))),
        A ⊆ γ ∧ A.card = n + 1 ∧ ∃ S : Finset (CayleyGroup 2),
          treeInducedConnected 2 S ∧
          (A.biUnion (edgeCutInterior 2 hk)) ⊆ S ∧
          (A.biUnion edgeFinsetVertices) ⊆ S ∧
          S.card + A.card + 1 ≤ 2 * (A.biUnion id).card := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨T₀, hT0⟩ := hγ.1
      obtain ⟨hconn0, hcard0⟩ := single_subcontour_connected_and_card hT0 hγ
      refine ⟨{T₀}, Finset.singleton_subset_iff.mpr hT0, Finset.card_singleton T₀,
        edgeCutInterior 2 hk T₀ ∪ edgeFinsetVertices T₀, hconn0, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.singleton_biUnion] at hx
        exact Finset.mem_union_left _ hx
      · intro x hx
        rw [Finset.singleton_biUnion] at hx
        exact Finset.mem_union_right _ hx
      · rw [Finset.singleton_biUnion, Finset.card_singleton]
        dsimp only [id_eq]
        omega
    | succ n ih =>
      intro hn1
      obtain ⟨A, hAsub, hAcard, S, hSconn, hSI, hSV, hScard⟩ := ih (by omega)
      obtain ⟨T₁, hT1, T₂, hT2sdiff, hadj⟩ :=
        exists_adj_across_cut_of_subcontourConnected hγ.2.2.2 hAsub
          (Finset.card_pos.mp (by omega)) (by omega)
      rw [Finset.mem_sdiff] at hT2sdiff
      obtain ⟨hT2γ, hT2not⟩ := hT2sdiff
      obtain ⟨hconn2, hcard2⟩ := single_subcontour_connected_and_card hT2γ hγ
      obtain ⟨a, haV, b, hbV, hdist⟩ := subcontourAdj_iff.mp hadj
      obtain ⟨p, hppath, hplen⟩ := (cayleyTree_connected 2).exists_path_of_dist a b
      let S₂ := edgeCutInterior 2 hk T₂ ∪ edgeFinsetVertices T₂
      let S' := S ∪ S₂ ∪ p.support.toFinset
      have haS : a ∈ S := hSV (Finset.mem_biUnion.mpr ⟨T₁, hT1, haV⟩)
      have hbS2 : b ∈ S₂ := Finset.mem_union_right _ hbV
      have hS'conn : treeInducedConnected 2 S' :=
        treeInducedConnected_union_walk hSconn hconn2 haS hbS2 p
      have hp_card : (p.support.toFinset \ (S ∪ S₂)).card ≤ 1 := by
        have hlen_p : p.support.length ≤ 3 := by
          rw [SimpleGraph.Walk.length_support]; omega
        have htot : p.support.toFinset.card ≤ 3 :=
          (List.toFinset_card_le _).trans hlen_p
        have ha_mem : a ∈ p.support.toFinset ∩ (S ∪ S₂) :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support,
            Finset.mem_union_left _ haS⟩
        have hb_mem : b ∈ p.support.toFinset ∩ (S ∪ S₂) :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr p.end_mem_support,
            Finset.mem_union_right _ hbS2⟩
        by_cases hab : a = b
        · subst hab
          cases p with
          | nil =>
            have hp_sub : (@SimpleGraph.Walk.nil _ (cayleyTree 2) a).support.toFinset ⊆ S ∪ S₂ := by
              intro z hz
              rw [SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil] at hz
              simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hz
              exact hz ▸ Finset.mem_union_left _ haS
            rw [Finset.sdiff_eq_empty_iff_subset.mpr hp_sub, Finset.card_empty]
            exact Nat.zero_le 1
          | cons _ _ =>
            rw [SimpleGraph.dist_self] at hplen
            simp [SimpleGraph.Walk.length_cons] at hplen
        · have h2 : 2 ≤ (p.support.toFinset ∩ (S ∪ S₂)).card := by
            have hsub2 : ({a, b} : Finset (CayleyGroup 2)) ⊆ p.support.toFinset ∩ (S ∪ S₂) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact ha_mem
              · rw [Finset.mem_singleton.mp hz]; exact hb_mem
            calc 2 = ({a, b} : Finset (CayleyGroup 2)).card := (Finset.card_pair hab).symm
              _ ≤ _ := Finset.card_le_card hsub2
          have hadd := Finset.card_sdiff_add_card_inter p.support.toFinset (S ∪ S₂)
          omega
      have hS'card : S'.card ≤ S.card + S₂.card + 1 := by
        have hu2 := Finset.card_union_le S S₂
        have hu3 : ((S ∪ S₂) ∪ p.support.toFinset).card =
            (S ∪ S₂).card + (p.support.toFinset \ (S ∪ S₂)).card := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint
            (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1)]
        rw [show S' = (S ∪ S₂) ∪ p.support.toFinset from rfl, hu3]
        omega
      have hdisj_edge : Disjoint (A.biUnion id) T₂ := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [Finset.mem_biUnion] at he1
        obtain ⟨T, hT, heT⟩ := he1
        have hne : T ≠ T₂ := fun h ↦ hT2not (h ▸ hT)
        exact Finset.disjoint_left.mp
          (pairwiseDisjoint_of_isContour hγ (hAsub hT) hT2γ hne) heT he2
      have hunion_edges : ((insert T₂ A).biUnion id).card = (A.biUnion id).card + T₂.card := by
        rw [Finset.biUnion_insert, id_eq, Finset.union_comm,
          Finset.card_union_of_disjoint hdisj_edge, add_comm]
      refine ⟨insert T₂ A, Finset.insert_subset_iff.mpr ⟨hT2γ, hAsub⟩,
        Finset.card_insert_of_notMem hT2not |>.trans (by omega), S', hS'conn, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_insert] at hx
        rcases hx with ⟨T, rfl | hT, hxT⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hxT))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (hSI (Finset.mem_biUnion.mpr ⟨T, hT, hxT⟩)))
      · intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_insert] at hx
        rcases hx with ⟨T, rfl | hT, hxT⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hxT))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (hSV (Finset.mem_biUnion.mpr ⟨T, hT, hxT⟩)))
      · rw [Finset.card_insert_of_notMem hT2not, hunion_edges]
        dsimp only [S₂] at hS'card
        omega
  have hpos : 0 < γ.card := Finset.card_pos.mpr hγ.1
  obtain ⟨A, hAsub, hAcard, S, hSconn, hSI, hSV, hScard⟩ := hstep (γ.card - 1) (by omega)
  have hAeq : A = γ := Finset.eq_of_subset_of_card_le hAsub (by omega)
  rw [hAeq] at hSI hSV hScard
  have hInt_sub : contourInt 2 hk γ ⊆ S := by
    rwa [hγ.contourInt_eq_biUnion.1]
  have hV_sub : edgeFinsetVertices (contourSupp γ) ⊆ S := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_edgeFinsetVertices_iff.mp hx
    obtain ⟨T, hT, heT⟩ := mem_contourSupp_iff.mp he
    exact hSV (Finset.mem_biUnion.mpr ⟨T, hT, mem_edgeFinsetVertices_iff.mpr ⟨e, heT, hxe⟩⟩)
  have hsupp_lt := (card_contourSupp_lt_contourLen hγ).1
  have hγ_pos : 1 ≤ γ.card := Finset.card_pos.mpr hγ.1
  refine ⟨S, hSconn, hInt_sub, hV_sub, ?_⟩
  change S.card + γ.card + 1 ≤ 2 * (contourSupp γ).card at hScard
  omega

end ConnectedSpanningSubtree

section DFSEncodingAndLemma3

private def dfsLoop [DecidableEq (CayleyGroup 2)] :
    List Bool → List (CayleyGroup 2 × Fin 3) →
      Finset (CayleyGroup 2) → Finset (CayleyGroup 2)
  | [], _, visited => visited
  | _, [], visited => visited
  | b :: bs, (u, j) :: rest, visited =>
    if b then
      dfsLoop bs
        ((u * cayleyGen 2 (j + 1), j + 1) :: (u * cayleyGen 2 (j + 2), j + 2) :: rest)
        (insert u visited)
    else
      dfsLoop bs rest visited

private noncomputable def dfsDecode (x₀ : CayleyGroup 2) (bits : List Bool) :
    Finset (CayleyGroup 2) := by
  classical
  exact dfsLoop bits [(x₀ * cayleyGen 2 0, 0), (x₀ * cayleyGen 2 1, 1), (x₀ * cayleyGen 2 2, 2)]
    {x₀}

private lemma dfsLoop_done [DecidableEq (CayleyGroup 2)] (pad : List Bool)
    (visited : Finset (CayleyGroup 2)) :
    dfsLoop pad [] visited = visited := by
  cases pad <;> rfl

private lemma exists_adj_of_empty_frontier {k : ℕ} [DecidableEq (CayleyGroup k)]
    {S visited : Finset (CayleyGroup k)}
    (hconn : treeInducedConnected k S) (hne : visited.Nonempty) (hsub : visited ⊆ S)
    (hne_eq : visited ≠ S) :
    ∃ v ∈ visited, ∃ w ∈ S \ visited, (cayleyTree k).Adj v w := by
  obtain ⟨r, hr⟩ := hne
  have hex : ∃ t ∈ S, t ∉ visited := by
    by_contra hnone
    push Not at hnone
    exact hne_eq (Finset.Subset.antisymm hsub hnone)
  obtain ⟨t, htS, htnot⟩ := hex
  obtain ⟨p⟩ := (treeInducedConnected_def k S).mp hconn ⟨r, hsub hr⟩ ⟨t, htS⟩
  have haux : ∀ {a b : ↥(S : Set (CayleyGroup k))}
      (q : ((cayleyTree k).induce (S : Set (CayleyGroup k))).Walk a b),
      a.1 ∈ visited → b.1 ∉ visited →
      ∃ v ∈ visited, ∃ w ∈ S \ visited, (cayleyTree k).Adj v w := by
    intro a b q ha hb
    induction q with
    | nil => exact absurd ha hb
    | @cons x y _ hadj rest ih =>
      by_cases hy : y.1 ∈ visited
      · exact ih hy hb
      · exact ⟨x.1, ha, y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩, hadj⟩
  exact haux p hr htnot

private lemma exists_bits_dfsLoop_eq [DecidableEq (CayleyGroup 2)]
    {S : Finset (CayleyGroup 2)} (hconn : treeInducedConnected 2 S) :
    ∀ M : ℕ, ∀ stack visited,
      2 * (S \ visited).card + stack.length = M →
      visited.Nonempty → visited ⊆ S →
      (∀ p ∈ stack, p.1 * cayleyGen 2 p.2 ∈ visited) →
      (∀ w ∈ S \ visited, (∃ v ∈ visited, (cayleyTree 2).Adj v w) → ∃ j : Fin 3, (w, j) ∈ stack) →
      ∃ bits : List Bool, bits.length ≤ M ∧
        ∀ pad : List Bool, dfsLoop (bits ++ pad) stack visited = S := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro stack visited hM hne hsub hparent hfront
    cases stack with
    | nil =>
      have heq : visited = S := by
        by_contra hne_eq
        obtain ⟨v, hv, w, hw, hadj⟩ := exists_adj_of_empty_frontier hconn hne hsub hne_eq
        obtain ⟨j, hj⟩ := hfront w hw ⟨v, hv, hadj⟩
        simp at hj
      refine ⟨[], Nat.zero_le M, fun pad ↦ ?_⟩
      simpa [dfsLoop_done] using heq
    | @cons hd rest =>
      rcases hd with ⟨u, j⟩
      have hM_pos : 0 < M := by simp [← hM]
      by_cases hu : u ∈ S ∧ u ∉ visited
      · let visited' := insert u visited
        let stack' := (u * cayleyGen 2 (j + 1), j + 1) ::
          (u * cayleyGen 2 (j + 2), j + 2) :: rest
        have hsdiff : (S \ visited').card + 1 = (S \ visited).card := by
          have hmem : u ∈ S \ visited := Finset.mem_sdiff.mpr hu
          have heq : S \ visited' = (S \ visited).erase u := by
            ext x
            simp only [visited', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          have := Finset.card_pos.mpr ⟨u, hmem⟩
          omega
        have hM' : 2 * (S \ visited').card + stack'.length = M - 1 := by
          simp only [stack', List.length_cons] at hM ⊢
          omega
        have hne' : visited'.Nonempty := ⟨u, Finset.mem_insert_self u visited⟩
        have hsub' : visited' ⊆ S := Finset.insert_subset_iff.mpr ⟨hu.1, hsub⟩
        have hparent' : ∀ p ∈ stack', p.1 * cayleyGen 2 p.2 ∈ visited' := by
          intro p hp
          simp only [stack', List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · rw [mul_assoc, cayleyGen_sq, mul_one]; exact Finset.mem_insert_self u visited
          · rw [mul_assoc, cayleyGen_sq, mul_one]; exact Finset.mem_insert_self u visited
          · exact Finset.mem_insert_of_mem (hparent p (List.mem_cons_of_mem _ hp))
        have hfront' : ∀ w ∈ S \ visited',
            (∃ v ∈ visited', (cayleyTree 2).Adj v w) → ∃ j' : Fin 3, (w, j') ∈ stack' := by
          intro w hw ⟨v, hv, hadj⟩
          rw [Finset.mem_sdiff] at hw
          have hw_old : w ∈ S \ visited :=
            Finset.mem_sdiff.mpr ⟨hw.1, fun hmem ↦ hw.2 (Finset.mem_insert_of_mem hmem)⟩
          have hwu : w ≠ u := fun h ↦ hw.2 (h ▸ Finset.mem_insert_self u visited)
          rcases Finset.mem_insert.mp hv with hv_eq | hv_old
          · rw [hv_eq] at hadj
            obtain ⟨j', hj'⟩ := cayleyTree_adj.mp hadj
            have hne_jj' : j' ≠ j := by
              intro heq
              have hpar := hparent (u, j) List.mem_cons_self
              rw [← heq] at hpar
              exact hw.2 (Finset.mem_insert_of_mem (hj'.symm ▸ hpar))
            have hcases : j' = j + 1 ∨ j' = j + 2 := by
              revert hne_jj'
              fin_cases j <;> fin_cases j' <;> decide
            rcases hcases with hj1 | hj2
            · refine ⟨j + 1, ?_⟩
              rw [hj1] at hj'
              dsimp only [stack']
              rw [← hj']
              exact List.mem_cons_self
            · refine ⟨j + 2, ?_⟩
              rw [hj2] at hj'
              dsimp only [stack']
              rw [← hj']
              exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain ⟨j', hj'⟩ := hfront w hw_old ⟨v, hv_old, hadj⟩
            rw [List.mem_cons] at hj'
            rcases hj' with heq | hmem
            · exact absurd (congrArg Prod.fst heq) hwu
            · exact ⟨j', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)⟩
        obtain ⟨bs, hbs_len, hbs⟩ :=
          ih (M - 1) (by omega) stack' visited' hM' hne' hsub' hparent' hfront'
        refine ⟨true :: bs, by simp; omega, fun pad ↦ ?_⟩
        rw [List.cons_append, dfsLoop]
        simp only [ite_true]
        exact hbs pad
      · have hM' : 2 * (S \ visited).card + rest.length = M - 1 := by
          simp only [List.length_cons] at hM
          omega
        have hparent' : ∀ p ∈ rest, p.1 * cayleyGen 2 p.2 ∈ visited :=
          fun p hp ↦ hparent p (List.mem_cons_of_mem _ hp)
        have hfront' : ∀ w ∈ S \ visited,
            (∃ v ∈ visited, (cayleyTree 2).Adj v w) → ∃ j' : Fin 3, (w, j') ∈ rest := by
          intro w hw ⟨v, hv, hadj⟩
          obtain ⟨j', hj'⟩ := hfront w hw ⟨v, hv, hadj⟩
          rw [List.mem_cons] at hj'
          rcases hj' with heq | hmem
          · have hwu : w = u := congrArg Prod.fst heq
            rw [Finset.mem_sdiff] at hw
            exact absurd ⟨hwu ▸ hw.1, hwu ▸ hw.2⟩ hu
          · exact ⟨j', hmem⟩
        obtain ⟨bs, hbs_len, hbs⟩ :=
          ih (M - 1) (by omega) rest visited hM' hne hsub hparent' hfront'
        refine ⟨false :: bs, by simp; omega, fun pad ↦ ?_⟩
        rw [List.cons_append, dfsLoop]
        simp only [Bool.false_eq_true, ite_false]
        exact hbs pad

private lemma exists_code_dfsDecode_eq (x₀ : CayleyGroup 2) {S : Finset (CayleyGroup 2)}
    (hx₀ : x₀ ∈ S) (hconn : treeInducedConnected 2 S) :
    ∃ f : Fin (2 * S.card + 1) → Bool, dfsDecode x₀ (List.ofFn f) = S := by
  classical
  let stack₀ : List (CayleyGroup 2 × Fin 3) :=
    [(x₀ * cayleyGen 2 0, 0), (x₀ * cayleyGen 2 1, 1), (x₀ * cayleyGen 2 2, 2)]
  have hcard : (S \ ({x₀} : Finset (CayleyGroup 2))).card + 1 = S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx₀), Finset.card_singleton]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    omega
  have hM : 2 * (S \ ({x₀} : Finset (CayleyGroup 2))).card + stack₀.length = 2 * S.card + 1 := by
    simp only [stack₀, List.length_cons, List.length_nil]
    omega
  have hparent : ∀ p ∈ stack₀, p.1 * cayleyGen 2 p.2 ∈ ({x₀} : Finset (CayleyGroup 2)) := by
    intro p hp
    simp only [stack₀, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [mul_assoc, cayleyGen_sq]
  have hfront : ∀ w ∈ S \ ({x₀} : Finset (CayleyGroup 2)),
      (∃ v ∈ ({x₀} : Finset (CayleyGroup 2)), (cayleyTree 2).Adj v w) →
        ∃ j : Fin 3, (w, j) ∈ stack₀ := by
    intro w _ ⟨v, hv, hadj⟩
    rw [Finset.mem_singleton] at hv
    subst hv
    obtain ⟨j, hj⟩ := cayleyTree_adj.mp hadj
    fin_cases j <;> simp [stack₀, hj]
  obtain ⟨bits, hlen, hdec⟩ := exists_bits_dfsLoop_eq hconn (2 * S.card + 1) stack₀ {x₀}
    hM ⟨x₀, Finset.mem_singleton_self x₀⟩ (Finset.singleton_subset_iff.mpr hx₀) hparent hfront
  let full := bits ++ List.replicate (2 * S.card + 1 - bits.length) false
  have hfull_len : full.length = 2 * S.card + 1 := by
    simp only [full, List.length_append, List.length_replicate]
    omega
  let f : Fin (2 * S.card + 1) → Bool := fun i ↦ full[i.1]'(by omega)
  refine ⟨f, ?_⟩
  have hlist : List.ofFn f = full := by
    refine List.ext_getElem (by simp [hfull_len]) fun i h1 h2 ↦ ?_
    rw [List.getElem_ofFn]
  rw [hlist]
  exact hdec _

private noncomputable def contourOfInterior (k : ℕ)
    (I : Finset (CayleyGroup k)) : Finset (Finset (Sym2 (CayleyGroup k))) := by
  classical exact (treeComponents k I).image (edgeBoundary k)

private lemma contourOfInterior_contourInt_eq {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : IsContour k hk γ) :
    contourOfInterior k (contourInt k hk γ) = γ := by
  classical
  have hsub_comp : ∀ T ∈ γ, edgeCutInterior k hk T ∈ treeComponents k (contourInt k hk γ) := by
    intro T hT
    obtain ⟨hneT, hconnT, _⟩ := hγ.2.1 T hT
    rw [mem_treeComponents_iff]
    refine ⟨hneT, fun x hx ↦ ?_, hconnT, fun u hu v hv hadj ↦ ?_⟩
    · rw [hγ.contourInt_eq_biUnion.1]
      exact Finset.mem_biUnion.mpr ⟨T, hT, hx⟩
    · rw [hγ.contourInt_eq_biUnion.1, Finset.mem_biUnion] at hv
      obtain ⟨T', hT', hvT'⟩ := hv
      by_cases hTT' : T = T'
      · exact hTT' ▸ hvT'
      · exact absurd hadj (hγ.2.2.1 T hT T' hT' hTT' u hu v hvT').2
  have hcomp_eq : treeComponents k (contourInt k hk γ) = γ.image (edgeCutInterior k hk) := by
    ext C
    rw [Finset.mem_image]
    constructor
    · intro hC
      obtain ⟨⟨x, hxC⟩, hCsub, _⟩ := mem_treeComponents_iff.mp hC
      have hx_int := hCsub hxC
      rw [hγ.contourInt_eq_biUnion.1, Finset.mem_biUnion] at hx_int
      obtain ⟨T, hT, hxT⟩ := hx_int
      have hT_comp := hsub_comp T hT
      have hCeq : C = edgeCutInterior k hk T := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (treeComponents_disjoint_and_no_adj hC hT_comp hne).1 hxC hxT
      exact ⟨T, hT, hCeq.symm⟩
    · rintro ⟨T, hT, rfl⟩
      exact hsub_comp T hT
  rw [contourOfInterior, hcomp_eq, Finset.image_image]
  ext T
  rw [Finset.mem_image]
  constructor
  · rintro ⟨T', hT', hbd⟩
    have hT'bd := (hγ.2.1 T' hT').2.2
    change edgeBoundary k (edgeCutInterior k hk T') = T at hbd
    rw [hT'bd] at hbd
    exact hbd ▸ hT'
  · intro hT
    exact ⟨T, hT, (hγ.2.1 T hT).2.2⟩

/-- Set of valid contours $\gamma$ on $\Gamma^2$ of length $r$ containing vertex $x$ in their
interior $\mathrm{Int}\,\gamma$. -/
def contourSetAtVertex (x : CayleyGroup 2) (r : ℕ) :
    Set (Finset (Finset (Sym2 (CayleyGroup 2)))) :=
  {γ | IsContour 2 (by decide) γ ∧ x ∈ contourInt 2 (by decide) γ ∧
    contourLen 2 (by decide) γ = r}

/-- Definitional unfolding of `contourSetAtVertex`. -/
theorem contourSetAtVertex_def (x : CayleyGroup 2) (r : ℕ) :
    contourSetAtVertex x r =
      {γ | IsContour 2 (by decide) γ ∧ x ∈ contourInt 2 (by decide) γ ∧
        contourLen 2 (by decide) γ = r} := rfl

@[simp, grind =] theorem mem_contourSetAtVertex_iff {x : CayleyGroup 2} {r : ℕ}
    {γ : Finset (Finset (Sym2 (CayleyGroup 2)))} :
    γ ∈ contourSetAtVertex x r ↔
      IsContour 2 (by decide) γ ∧ x ∈ contourInt 2 (by decide) γ ∧
        contourLen 2 (by decide) γ = r := Iff.rfl

/-- Set of valid contours $\gamma$ on $\Gamma^2$ of length $r$ containing unit ball $b$ in their
improper ball set $\mathrm{imp}\,\gamma$. -/
def contourSetAtBall (b : unitBallSet 2) (r : ℕ) :
    Set (Finset (Finset (Sym2 (CayleyGroup 2)))) :=
  {γ | IsContour 2 (by decide) γ ∧ b ∈ impBalls 2 (by decide) γ ∧
    contourLen 2 (by decide) γ = r}

/-- Definitional unfolding of `contourSetAtBall`. -/
theorem contourSetAtBall_def (b : unitBallSet 2) (r : ℕ) :
    contourSetAtBall b r =
      {γ | IsContour 2 (by decide) γ ∧ b ∈ impBalls 2 (by decide) γ ∧
        contourLen 2 (by decide) γ = r} := rfl

@[simp, grind =] theorem mem_contourSetAtBall_iff {b : unitBallSet 2} {r : ℕ}
    {γ : Finset (Finset (Sym2 (CayleyGroup 2)))} :
    γ ∈ contourSetAtBall b r ↔
      IsContour 2 (by decide) γ ∧ b ∈ impBalls 2 (by decide) γ ∧
        contourLen 2 (by decide) γ = r := Iff.rfl

private noncomputable def contourCodeFinset (x₀ : CayleyGroup 2) (r : ℕ) :
    Finset (Finset (Finset (Sym2 (CayleyGroup 2)))) := by
  classical
  exact (Finset.Icc 1 (2 * r - 3)).biUnion fun m ↦
    (((Finset.univ : Finset (Fin (2 * m + 1) → Bool)).image
        (fun f ↦ dfsDecode x₀ (List.ofFn f))).filter (fun S ↦ S.card = m)).biUnion
      fun S ↦ S.powerset.image (contourOfInterior 2)

private lemma mem_contourCodeFinset_of_props {hk : 1 ≤ 2} {x₀ : CayleyGroup 2} {r : ℕ}
    {γ : Finset (Finset (Sym2 (CayleyGroup 2)))} (hγ : IsContour 2 hk γ)
    (htouch : x₀ ∈ contourInt 2 hk γ ∨ unitBallEquiv hk x₀ ∈ impBalls 2 hk γ)
    (hlen : contourLen 2 hk γ = r) :
    γ ∈ contourCodeFinset x₀ r := by
  classical
  have h4 := (card_contourSupp_lt_contourLen hγ).2
  obtain ⟨S₀, hS0conn, hS0Int, hS0V, hS0card⟩ := exists_connected_superset_of_isContour hγ
  have hex_S : ∃ S : Finset (CayleyGroup 2), treeInducedConnected 2 S ∧
      x₀ ∈ S ∧ contourInt 2 hk γ ⊆ S ∧ S.card ≤ 2 * r - 3 := by
    rcases htouch with hxInt | hbImp
    · exact ⟨S₀, hS0conn, hS0Int hxInt, hS0Int, by omega⟩
    · rw [mem_impBalls_iff] at hbImp
      have hdom : unitBallEquiv hk x₀ ∈ ballDomain 2 (edgeFinsetVertices (contourSupp γ)) := by
        rcases hbImp with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
        · exact (mem_impPlusBalls_iff.mp hi).1
        · exact (mem_impMinusBalls_iff.mp hi).1
      rw [mem_ballDomain_iff] at hdom
      obtain ⟨y, hy⟩ := hdom
      rw [Finset.mem_inter, unitBallEquiv_coe, mem_unitBall_iff] at hy
      rcases Nat.lt_or_eq_of_le hy.1 with h0 | h1
      · have heq : x₀ = y := (cayleyTree_connected 2).dist_eq_zero_iff.mp (by omega)
        exact ⟨S₀, hS0conn, heq ▸ hS0V hy.2, hS0Int, by omega⟩
      · have hadj : (cayleyTree 2).Adj x₀ y := SimpleGraph.dist_eq_one_iff_adj.mp h1
        have hconn' := treeInducedConnected_union_of_adj (treeInducedConnected_singleton 2 x₀)
          hS0conn (Finset.mem_singleton_self x₀) (hS0V hy.2) hadj
        have hcard' : ({x₀} ∪ S₀).card ≤ S₀.card + 1 :=
          (Finset.card_union_le {x₀} S₀).trans (by rw [Finset.card_singleton]; omega)
        exact ⟨{x₀} ∪ S₀, hconn', Finset.mem_union_left _ (Finset.mem_singleton_self x₀),
          hS0Int.trans Finset.subset_union_right, by omega⟩
  obtain ⟨S, hSconn, hx₀S, hInt_sub, hScard⟩ := hex_S
  have hm_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀S⟩
  obtain ⟨f, hf⟩ := exists_code_dfsDecode_eq x₀ hx₀S hSconn
  rw [contourCodeFinset, Finset.mem_biUnion]
  refine ⟨S.card, Finset.mem_Icc.mpr ⟨hm_pos, hScard⟩, Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩⟩
  · rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, Finset.mem_univ f, hf⟩, rfl⟩
  · rw [Finset.mem_image]
    exact ⟨contourInt 2 hk γ, Finset.mem_powerset.mpr hInt_sub, contourOfInterior_contourInt_eq hγ⟩

private lemma sum_eight_pow_Icc_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (8 : ℝ) ^ m ≤ 2 * (8 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpow : (8 : ℝ) ^ (N + 1) = 8 * (8 : ℝ) ^ N := by ring
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) N]

private lemma card_contourCodeFinset_le (x₀ : CayleyGroup 2) (r : ℕ) :
    ((contourCodeFinset x₀ r).card : ℝ) ≤ 2 * (4 * Real.exp 1) ^ (2 * r) := by
  classical
  have hcard_le : (contourCodeFinset x₀ r).card ≤
      ∑ m ∈ Finset.Icc 1 (2 * r - 3), 2 ^ (2 * m + 1) * 2 ^ m := by
    rw [contourCodeFinset]
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    let 𝒯 : Finset (Finset (CayleyGroup 2)) :=
      ((Finset.univ : Finset (Fin (2 * m + 1) → Bool)).image
        (fun f ↦ dfsDecode x₀ (List.ofFn f))).filter (fun S ↦ S.card = m)
    have h𝒯_card : 𝒯.card ≤ 2 ^ (2 * m + 1) := by
      calc 𝒯.card ≤ ((Finset.univ : Finset (Fin (2 * m + 1) → Bool)).image
            (fun f ↦ dfsDecode x₀ (List.ofFn f))).card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Fin (2 * m + 1) → Bool)).card := Finset.card_image_le
        _ = 2 ^ (2 * m + 1) := by simp
    calc (𝒯.biUnion fun S ↦ S.powerset.image (contourOfInterior 2)).card
      _ ≤ ∑ S ∈ 𝒯, (S.powerset.image (contourOfInterior 2)).card := Finset.card_biUnion_le
      _ ≤ ∑ S ∈ 𝒯, 2 ^ m := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hm : S.card = m := (Finset.mem_filter.mp hS).2
        exact (Finset.card_image_le).trans_eq (by rw [Finset.card_powerset, hm])
      _ = 𝒯.card * 2 ^ m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (2 * m + 1) * 2 ^ m := Nat.mul_le_mul_right _ h𝒯_card
  have hreal_le : ((contourCodeFinset x₀ r).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (2 * r - 3), 2 * (8 : ℝ) ^ m := by
    have hcast : ((contourCodeFinset x₀ r).card : ℝ) ≤
        ((∑ m ∈ Finset.Icc 1 (2 * r - 3), 2 ^ (2 * m + 1) * 2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    refine hcast.trans_eq ?_
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc ((2 : ℝ) ^ (2 * m + 1) * (2 : ℝ) ^ m)
      _ = 2 * ((2 : ℝ) ^ 3) ^ m := by rw [pow_add, pow_one, ← pow_mul]; ring
      _ = 2 * (8 : ℝ) ^ m := by norm_num
  have hgeom : ∑ m ∈ Finset.Icc 1 (2 * r - 3), 2 * (8 : ℝ) ^ m ≤ 4 * (8 : ℝ) ^ (2 * r - 3) := by
    rw [← Finset.mul_sum]
    linarith [sum_eight_pow_Icc_le (2 * r - 3)]
  have hexp_ge : (64 : ℝ) ^ r ≤ (4 * Real.exp 1) ^ (2 * r) := by
    have h64 : (64 : ℝ) ≤ (4 * Real.exp 1) ^ 2 := by
      have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      nlinarith
    calc (64 : ℝ) ^ r ≤ ((4 * Real.exp 1) ^ 2) ^ r :=
        pow_le_pow_left₀ (by norm_num) h64 r
      _ = (4 * Real.exp 1) ^ (2 * r) := by rw [← pow_mul]
  rcases Nat.lt_or_ge r 2 with hr | hr
  · have he_sub : 2 * r - 3 = 0 := by omega
    rw [he_sub, pow_zero, mul_one] at hgeom
    have hpow_ge1 : (1 : ℝ) ≤ (4 * Real.exp 1) ^ (2 * r) :=
      one_le_pow₀ (by linarith [Real.exp_one_gt_two])
    have hsum_pos : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 0, 2 * (8 : ℝ) ^ m := by simp
    have hcard0 : (contourCodeFinset x₀ r).card = 0 := by
      rw [contourCodeFinset, he_sub]
      simp
    have : ((contourCodeFinset x₀ r).card : ℝ) = 0 := by simp [hcard0]
    linarith
  · have hsub3 : 2 * r = (2 * r - 3) + 3 := by omega
    have h8_le : 4 * (8 : ℝ) ^ (2 * r - 3) ≤ 2 * (64 : ℝ) ^ r := by
      calc 4 * (8 : ℝ) ^ (2 * r - 3)
        _ ≤ 512 * (8 : ℝ) ^ (2 * r - 3) := by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) (2 * r - 3)]
        _ = (8 : ℝ) ^ ((2 * r - 3) + 3) := by ring
        _ = (8 : ℝ) ^ (2 * r) := by rw [← hsub3]
        _ = (64 : ℝ) ^ r := by rw [pow_mul]; norm_num
        _ ≤ 2 * (64 : ℝ) ^ r := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 64) r]
    linarith

/-- Finiteness of `contourSetAtVertex x r` on $\Gamma^2$. -/
theorem finite_contourSetAtVertex (x : CayleyGroup 2) (r : ℕ) :
    (contourSetAtVertex x r).Finite :=
  (contourCodeFinset x r).finite_toSet.subset fun _ hγ ↦
    mem_contourCodeFinset_of_props hγ.1 (Or.inl hγ.2.1) hγ.2.2

/-- Finiteness of `contourSetAtBall b r` on $\Gamma^2$. -/
theorem finite_contourSetAtBall (b : unitBallSet 2) (r : ℕ) :
    (contourSetAtBall b r).Finite :=
  (contourCodeFinset (unitBallCenter b) r).finite_toSet.subset fun _ hγ ↦ by
    have hk : 1 ≤ 2 := by decide
    have heq : unitBallEquiv hk (unitBallCenter b) = b := (unitBallEquiv hk).apply_symm_apply b
    have hb : unitBallEquiv hk (unitBallCenter b) ∈ impBalls 2 hk _ := heq.symm ▸ hγ.2.1
    exact mem_contourCodeFinset_of_props hγ.1 (Or.inr hb) hγ.2.2

/-- **Lemma 3 (vertex-interior form)** (`arXiv:2303.03045`, Sec. 5, Eq. (19)): for $k = 2$,
every vertex $x \in G_2$, and every $r \in \mathbb{N}$,
$|\{\gamma : x \in \mathrm{Int}\,\gamma,\, |\gamma| = r\}| \le 2 (4e)^{2r}$. -/
theorem lemma3_ncard_contourSetAtVertex_le (x : CayleyGroup 2) (r : ℕ) :
    ((contourSetAtVertex x r).ncard : ℝ) ≤ 2 * (4 * Real.exp 1) ^ (2 * r) := by
  have hncard : (contourSetAtVertex x r).ncard ≤ (contourCodeFinset x r).card := by
    rw [← Set.ncard_coe_finset (contourCodeFinset x r)]
    exact Set.ncard_le_ncard (fun _ hγ ↦ mem_contourCodeFinset_of_props hγ.1 (Or.inl hγ.2.1)
      hγ.2.2) (contourCodeFinset x r).finite_toSet
  exact (Nat.cast_le.mpr hncard).trans (card_contourCodeFinset_le x r)

/-- **Lemma 3 (unit-ball form)** (`arXiv:2303.03045`, Sec. 5, Eq. (19)): for $k = 2$,
every unit ball $b \in M$, and every $r \in \mathbb{N}$,
$|\{\gamma : b \in \mathrm{imp}\,\gamma,\, |\gamma| = r\}| \le 2 (4e)^{2r}$. -/
theorem lemma3_ncard_contourSetAtBall_le (b : unitBallSet 2) (r : ℕ) :
    ((contourSetAtBall b r).ncard : ℝ) ≤ 2 * (4 * Real.exp 1) ^ (2 * r) := by
  have hncard : (contourSetAtBall b r).ncard ≤
      (contourCodeFinset (unitBallCenter b) r).card := by
    rw [← Set.ncard_coe_finset (contourCodeFinset (unitBallCenter b) r)]
    refine Set.ncard_le_ncard (fun _ hγ ↦ ?_)
      (contourCodeFinset (unitBallCenter b) r).finite_toSet
    have hk : 1 ≤ 2 := by decide
    have heq : unitBallEquiv hk (unitBallCenter b) = b := (unitBallEquiv hk).apply_symm_apply b
    have hb : unitBallEquiv hk (unitBallCenter b) ∈ impBalls 2 hk _ := heq.symm ▸ hγ.2.1
    exact mem_contourCodeFinset_of_props hγ.1 (Or.inr hb) hγ.2.2
  exact (Nat.cast_le.mpr hncard).trans (card_contourCodeFinset_le (unitBallCenter b) r)

/-- **Lemma 3** (`arXiv:2303.03045`, Sec. 5, Eq. (19)): there exists a positive constant
$C > 0$ independent of $x$ and $r$ bounding both $N_r(x)$ forms by $C (4e)^{2r}$. -/
theorem lemma3_contour_counting :
    ∃ C > (0 : ℝ),
      (∀ (x : CayleyGroup 2) (r : ℕ),
        ((contourSetAtVertex x r).ncard : ℝ) ≤ C * (4 * Real.exp 1) ^ (2 * r)) ∧
      (∀ (b : unitBallSet 2) (r : ℕ),
        ((contourSetAtBall b r).ncard : ℝ) ≤ C * (4 * Real.exp 1) ^ (2 * r)) :=
  ⟨2, by norm_num, lemma3_ncard_contourSetAtVertex_le, lemma3_ncard_contourSetAtBall_le⟩

end DFSEncodingAndLemma3

end Papers.arxiv_2303_03045
