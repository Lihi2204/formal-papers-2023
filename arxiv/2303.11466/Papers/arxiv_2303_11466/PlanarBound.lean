module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Hambardzumyan, Levon Muradyan, "On
   interval edge-colorings of planar graphs", arXiv:2303.11466 (v1),
   https://arxiv.org/abs/2303.11466v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11466.SliceDecomposition

/-!
# Upper Bound on Interval Edge-Colorings of Planar Graphs (Axenovich's Conjecture)

This module formalizes structural properties (a)--(d) of the unique-color slice decomposition and
the first main theorem of Arsen Hambardzumyan and Levon Muradyan, *On interval edge-colorings of
planar graphs*, `arXiv:2303.11466v1`, proving that every interval-colorable topologically planar
graph `G` on `n ≥ 2` vertices satisfies
$$W(G) \le \frac{3|V(G)| - 4}{2} < \frac{3}{2}|V(G)|,$$
confirming Axenovich's conjecture.

## Main declarations

- `Papers.arxiv_2303_11466.ncard_sliceVerts_eq_ncard_sdiff_add_two` (property (a)),
  `Papers.arxiv_2303_11466.ncard_prefixEdges_sdiff_add_one_eq_ncard_sliceEdges` (property (b)),
  `Papers.arxiv_2303_11466.sliceGraph`,
  `Papers.arxiv_2303_11466.ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts`
  (property (c)),
  `Papers.arxiv_2303_11466.ncard_sliceEdges_add_six_le_three_mul_ncard_sliceVerts_of_two_le`
  (property (d)):
  the slice simple graph $G'_i$ and its vertex/edge counting identities and planar Euler bounds.
- `Papers.arxiv_2303_11466.two_mul_le_three_mul_card_sub_four_of_isTopologicallyPlanar`,
  `Papers.arxiv_2303_11466.le_three_mul_card_sub_four_div_two_of_isTopologicallyPlanar`,
  `two_mul_maxIntervalColors_le_three_mul_card_sub_four_of_isTopologicallyPlanar`,
  `Papers.arxiv_2303_11466.maxIntervalColors_le_of_isTopologicallyPlanar`,
  `Papers.arxiv_2303_11466.maxIntervalColors_real_le_of_isTopologicallyPlanar`,
  `Papers.arxiv_2303_11466.maxIntervalColors_le_three_halves_of_isTopologicallyPlanar`:
  the planar upper bound $W(G) \le (3|V(G)| - 4)/2$ and Axenovich's conjecture
  $W(G) \le \frac{3}{2}|V(G)|$.

## Source correspondence

- Theorem 2.4 (, lines 155--171):
  `ncard_sliceVerts_eq_ncard_sdiff_add_two` (property (a)),
  `ncard_prefixEdges_sdiff_add_one_eq_ncard_sliceEdges` (property (b)),
  `ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts` (property (c)),
  `ncard_sliceEdges_add_six_le_three_mul_ncard_sliceVerts_of_two_le` (property (d)),
  `two_mul_le_three_mul_card_sub_four_of_isTopologicallyPlanar`,
  `le_three_mul_card_sub_four_div_two_of_isTopologicallyPlanar`,
  `two_mul_maxIntervalColors_le_three_mul_card_sub_four_of_isTopologicallyPlanar`,
  `maxIntervalColors_le_of_isTopologicallyPlanar`,
  `maxIntervalColors_real_le_of_isTopologicallyPlanar`,
  `maxIntervalColors_le_three_halves_of_isTopologicallyPlanar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11466

open SimpleGraph

variable {V : Type*}

/-! ### 1. Structural properties (a)--(d) of the slice graphs $G'_i$ -/

/-- **Property (a)**: for every `2 ≤ i ≤ uniqueColorCount C + 1`,
`|V(G'_i)| = |V(G_i) \setminus V(G_{i-1})| + 2`. -/
theorem ncard_sliceVerts_eq_ncard_sdiff_add_two [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    (sliceVerts C t i).ncard = (prefixVerts C t i \ prefixVerts C t (i - 1)).ncard + 2 := by
  have hi_eq : i - 1 + 1 = i := by omega
  have h1 : 1 ≤ i - 1 := by omega
  have hk : i - 1 ≤ uniqueColorCount C := by omega
  have hsdiff : prefixVerts C t i \ prefixVerts C t (i - 1) =
      sliceVerts C t i \ (prefixVerts C t (i - 1) ∩ sliceVerts C t i) := by
    conv_lhs => rw [← hi_eq, ← prefixVerts_union_sliceVerts_succ hC h1 hk, hi_eq]
    ext v
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hinter : prefixVerts C t (i - 1) ∩ sliceVerts C t i =
      edgeVerts (uniqueEdge C t (i - 1) h1 hk) := by
    conv_lhs => rw [← hi_eq]
    exact prefixVerts_inter_sliceVerts_succ_eq_edgeVerts hC h1 hk
  have hsub : prefixVerts C t (i - 1) ∩ sliceVerts C t i ⊆ sliceVerts C t i :=
    Set.inter_subset_right
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite (sliceVerts C t i))
  rw [← hsdiff, hinter, ncard_edgeVerts] at hadd
  exact hadd.symm

/-- **Property (b) (set decomposition)**: for every `2 ≤ i ≤ uniqueColorCount C + 1`,
$C'_i = (C_i \setminus C_{i-1}) \cup \{e_{i-1}\}$. -/
theorem sliceEdges_eq_insert_sdiff [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    sliceEdges C t i =
      insert (uniqueEdge C t (i - 1) (by omega) (by omega))
        (prefixEdges C t i \ prefixEdges C t (i - 1)) := by
  have hi_eq : i - 1 + 1 = i := by omega
  have h1 : 1 ≤ i - 1 := by omega
  have hk : i - 1 ≤ uniqueColorCount C := by omega
  have hsdiff : prefixEdges C t i \ prefixEdges C t (i - 1) =
      sliceEdges C t i \ (prefixEdges C t (i - 1) ∩ sliceEdges C t i) := by
    conv_lhs => rw [← hi_eq, ← prefixEdges_union_sliceEdges_succ hC h1 hk, hi_eq]
    ext e
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hinter : prefixEdges C t (i - 1) ∩ sliceEdges C t i =
      {uniqueEdge C t (i - 1) h1 hk} := by
    conv_lhs => rw [← hi_eq]
    exact prefixEdges_inter_sliceEdges_succ_eq_singleton hC h1 hk
  have hmem : uniqueEdge C t (i - 1) h1 hk ∈ sliceEdges C t i := by
    have h := uniqueEdge_mem_sliceEdges_succ hC h1 hk
    rwa [hi_eq] at h
  rw [hsdiff, hinter, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmem]

/-- **Property (b) (additive cardinality form)**: for every `2 ≤ i ≤ uniqueColorCount C + 1`,
$|C_i \setminus C_{i-1}| + 1 = |C'_i|$. -/
theorem ncard_prefixEdges_sdiff_add_one_eq_ncard_sliceEdges [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    (prefixEdges C t i \ prefixEdges C t (i - 1)).ncard + 1 = (sliceEdges C t i).ncard := by
  have hnotMem : uniqueEdge C t (i - 1) (by omega) (by omega) ∉
      prefixEdges C t i \ prefixEdges C t (i - 1) :=
    fun h ↦ h.2 (uniqueEdge_mem_prefixEdges_self C t (by omega) (by omega))
  rw [sliceEdges_eq_insert_sdiff hC hi2 hik1,
    Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]

/-- **Property (b) (subtracted cardinality form)**: for every `2 ≤ i ≤ uniqueColorCount C + 1`,
$|C_i \setminus C_{i-1}| = |C'_i| - 1$. -/
theorem ncard_prefixEdges_sdiff_eq_ncard_sliceEdges_sub_one [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    (prefixEdges C t i \ prefixEdges C t (i - 1)).ncard = (sliceEdges C t i).ncard - 1 := by
  have h := ncard_prefixEdges_sdiff_add_one_eq_ncard_sliceEdges hC hi2 hik1
  omega

/-- The slice simple graph $G'_i$ on vertex subtype `sliceVerts C t i` whose edges are precisely
those in `sliceEdges C t i`. -/
def sliceGraph [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) (i : ℕ) :
    SimpleGraph (sliceVerts C t i) where
  Adj u v := ∃ h : G.Adj u.1 v.1, (⟨s(u.1, v.1), h⟩ : G.edgeSet) ∈ sliceEdges C t i
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by
    convert he using 1
    ext1
    exact Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u.1 h⟩

@[simp]
lemma sliceGraph_adj [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ)
    (u v : sliceVerts C t i) :
    (sliceGraph C t i).Adj u v ↔
      ∃ h : G.Adj u.1 v.1, (⟨s(u.1, v.1), h⟩ : G.edgeSet) ∈ sliceEdges C t i :=
  Iff.rfl

/-- The slice simple graph $G'_i$ is a spanning subgraph of `G.induce (sliceVerts C t i)`. -/
lemma sliceGraph_le_induce [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    sliceGraph C t i ≤ G.induce (sliceVerts C t i) := by
  intro u v h
  rw [sliceGraph_adj] at h
  exact h.1

/-- If `G` is topologically planar, then every slice graph $G'_i$ is topologically planar. -/
theorem sliceGraph_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    (sliceGraph C t i).IsTopologicallyPlanar :=
  (hG.induce (sliceVerts C t i)).mono (sliceGraph_le_induce C t i)

/-- If `G` is outerplanar, then every slice graph $G'_i$ is outerplanar. -/
theorem sliceGraph_isOuterplanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    (sliceGraph C t i).IsOuterplanar :=
  (hG.induce (sliceVerts C t i)).mono (sliceGraph_le_induce C t i)

/-- The edge count of `sliceGraph C t i` equals `(sliceEdges C t i).ncard`. -/
@[simp]
theorem ncard_edgeSet_sliceGraph [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t i : ℕ) : (sliceGraph C t i).edgeSet.ncard = (sliceEdges C t i).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let f : (sliceGraph C t i).edgeSet → sliceEdges C t i := fun ⟨e, he⟩ ↦
    ⟨⟨Sym2.map Subtype.val e, by
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, sliceGraph_adj] at he
      exact he.1⟩, by
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, sliceGraph_adj] at he
      exact he.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hEq ↦ Subtype.ext ?_, fun ⟨⟨e, hGe⟩, heS⟩ ↦ ?_⟩
    · have hval : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ :=
        congrArg (fun x : sliceEdges C t i ↦ x.1.1) hEq
      exact Sym2.map.injective Subtype.val_injective hval
    · induction e using Sym2.ind with | _ u v =>
      have hu : u ∈ sliceVerts C t i := ⟨⟨s(u, v), hGe⟩, heS, Sym2.mem_mk_left u v⟩
      have hv : v ∈ sliceVerts C t i := ⟨⟨s(u, v), hGe⟩, heS, Sym2.mem_mk_right u v⟩
      refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩, rfl⟩
      rw [mem_edgeSet, sliceGraph_adj]
      exact ⟨hGe, heS⟩
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

/-- For every `1 ≤ i ≤ uniqueColorCount C + 1` (with `1 ≤ uniqueColorCount C`), $G'_i$ contains at
least one edge and therefore at least `2` vertices. -/
theorem two_le_ncard_sliceVerts [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk : 1 ≤ uniqueColorCount C) {i : ℕ} (hi1 : 1 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    2 ≤ (sliceVerts C t i).ncard := by
  by_cases hik : i ≤ uniqueColorCount C
  · have hsub := edgeVerts_subset_sliceVerts_of_mem (uniqueEdge_mem_sliceEdges_self hC hi1 hik)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [ncard_edgeVerts] at hle
  · have hi_last : i = uniqueColorCount C + 1 := by omega
    subst hi_last
    have hsub := edgeVerts_subset_sliceVerts_of_mem (uniqueEdge_mem_sliceEdges_succ hC hk le_rfl)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [ncard_edgeVerts] at hle

/-- **Property (c)**: in a topologically planar graph `G`, every slice $G'_i$
(`1 ≤ i ≤ uniqueColorCount C + 1`, with `1 ≤ uniqueColorCount C`) satisfies
$|C'_i| + 5 \le 3|V(G'_i)|$. -/
theorem ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) (hk : 1 ≤ uniqueColorCount C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    (sliceEdges C t i).ncard + 5 ≤ 3 * (sliceVerts C t i).ncard := by
  have hplan := sliceGraph_isTopologicallyPlanar hG C t i
  have hV : 2 ≤ Nat.card (sliceVerts C t i) := by
    rw [Nat.card_coe_set_eq]
    exact two_le_ncard_sliceVerts hC hk hi1 hik1
  have hbound := ncard_edgeSet_add_five_le_of_isTopologicallyPlanar hplan hV
  rwa [ncard_edgeSet_sliceGraph, Nat.card_coe_set_eq] at hbound

/-- **Property (c) for $G'_1$ (subtracted form)**: $|C'_1| \le 3|V(G'_1)| - 5$. -/
theorem ncard_sliceEdges_one_le_three_mul_ncard_sliceVerts_sub_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) (hk : 1 ≤ uniqueColorCount C) :
    (sliceEdges C t 1).ncard ≤ 3 * (sliceVerts C t 1).ncard - 5 := by
  have h := ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts hG hC hk le_rfl (by omega)
  omega

/-- **Property (c) for $G'_{k+1}$ (subtracted form)**: $|C'_{k+1}| \le 3|V(G'_{k+1})| - 5$. -/
theorem ncard_sliceEdges_last_le_three_mul_ncard_sliceVerts_sub_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) (hk : 1 ≤ uniqueColorCount C) :
    (sliceEdges C t (uniqueColorCount C + 1)).ncard ≤
      3 * (sliceVerts C t (uniqueColorCount C + 1)).ncard - 5 := by
  have h := ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts hG hC hk (by omega) le_rfl
  omega

/-- For `2 ≤ i ≤ uniqueColorCount C`, $G'_i$ contains at least the two distinct edges
$e_{i-1} \ne e_i$, so $|C'_i| \ge 2$ and $|V(G'_i)| \ge 3$. -/
theorem three_le_ncard_sliceVerts_of_two_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik : i ≤ uniqueColorCount C) :
    3 ≤ (sliceVerts C t i).ncard := by
  have h1 : 1 ≤ i - 1 := by omega
  have hk1 : i - 1 ≤ uniqueColorCount C := by omega
  have hi_eq : i - 1 + 1 = i := by omega
  let e_prev := uniqueEdge C t (i - 1) h1 hk1
  let e_curr := uniqueEdge C t i (by omega) hik
  have hne : e_prev ≠ e_curr := uniqueEdge_ne_of_lt C t h1 (by omega) hik
  have hsub : ({e_prev, e_curr} : Set G.edgeSet) ⊆ sliceEdges C t i := by
    rintro e (rfl | rfl)
    · rw [← hi_eq]
      exact uniqueEdge_mem_sliceEdges_succ hC h1 hk1
    · exact uniqueEdge_mem_sliceEdges_self hC (by omega) hik
  have h2 : 2 ≤ (sliceGraph C t i).edgeSet.ncard := by
    rw [ncard_edgeSet_sliceGraph, ← Set.ncard_pair hne]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3 := three_le_card_of_two_le_ncard_edgeSet h2
  rwa [Nat.card_coe_set_eq] at h3

/-- **Property (d) (additive form)**: in a topologically planar graph `G`, every interior slice
$G'_i$ (`2 ≤ i ≤ uniqueColorCount C`) satisfies $|C'_i| + 6 \le 3|V(G'_i)|$. -/
theorem ncard_sliceEdges_add_six_le_three_mul_ncard_sliceVerts_of_two_le [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik : i ≤ uniqueColorCount C) :
    (sliceEdges C t i).ncard + 6 ≤ 3 * (sliceVerts C t i).ncard := by
  have hplan := sliceGraph_isTopologicallyPlanar hG C t i
  have hV : 3 ≤ Nat.card (sliceVerts C t i) := by
    rw [Nat.card_coe_set_eq]
    exact three_le_ncard_sliceVerts_of_two_le hC hi2 hik
  have hbound := ncard_edgeSet_add_six_le_of_isTopologicallyPlanar hplan hV
  rwa [ncard_edgeSet_sliceGraph, Nat.card_coe_set_eq] at hbound

/-- **Property (d) (subtracted form)**: for every `2 ≤ i ≤ uniqueColorCount C`,
$|C'_i| \le 3|V(G'_i)| - 6$. -/
theorem ncard_sliceEdges_le_three_mul_ncard_sliceVerts_sub_six_of_two_le [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik : i ≤ uniqueColorCount C) :
    (sliceEdges C t i).ncard ≤ 3 * (sliceVerts C t i).ncard - 6 := by
  have h := ncard_sliceEdges_add_six_le_three_mul_ncard_sliceVerts_of_two_le hG hC hi2 hik
  omega

/-! ### 2. Telescoping identities and the planar upper bound (Theorem 2.4) -/

private lemma ncard_mono_chain_telescope {α : Type*} [Finite α] (A : ℕ → Set α)
    (m : ℕ) (hmono : ∀ i : ℕ, 1 ≤ i → i ≤ m → A i ⊆ A (i + 1)) :
    (A (m + 1)).ncard =
      (A 1).ncard + ∑ i ∈ Finset.Icc 2 (m + 1), (A i \ A (i - 1)).ncard := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 2 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 2 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : m + 1 + 1 ∉ Finset.Icc 2 (m + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hstep : (A (m + 1 + 1) \ A (m + 1)).ncard + (A (m + 1)).ncard =
        (A (m + 1 + 1)).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (hmono (m + 1) (by omega) le_rfl) (Set.toFinite _)
    have hih := ih (fun i hi1 him ↦ hmono i hi1 (by omega))
    rw [hIcc, Finset.sum_insert hnotMem]
    simp only [Nat.add_sub_cancel]
    omega

/-- Telescoping edge-count decomposition:
$|E(G)| = |C'_1| + \sum_{i=2}^{k+1} |C_i \setminus C_{i-1}|$. -/
theorem ncard_edgeSet_eq_ncard_sliceEdges_one_add_sum_sdiff [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    G.edgeSet.ncard =
      (sliceEdges C t 1).ncard +
        ∑ i ∈ Finset.Icc 2 (uniqueColorCount C + 1),
          (prefixEdges C t i \ prefixEdges C t (i - 1)).ncard := by
  have htel := ncard_mono_chain_telescope (prefixEdges C t) (uniqueColorCount C)
    (fun _ hi1 hik ↦ prefixEdges_subset_prefixEdges_succ hC hi1 hik)
  rw [prefixEdges_last_eq_univ hC, Set.ncard_univ, Nat.card_coe_set_eq,
    ← sliceEdges_one_eq_prefixEdges_one hC] at htel
  exact htel

/-- Telescoping vertex-count decomposition:
$|V(G_{k+1})| = |V(G'_1)| + \sum_{i=2}^{k+1} |V(G_i) \setminus V(G_{i-1})|$. -/
theorem ncard_prefixVerts_last_eq_ncard_sliceVerts_one_add_sum_sdiff [Finite V]
    {G : SimpleGraph V} {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    (prefixVerts C t (uniqueColorCount C + 1)).ncard =
      (sliceVerts C t 1).ncard +
        ∑ i ∈ Finset.Icc 2 (uniqueColorCount C + 1),
          (prefixVerts C t i \ prefixVerts C t (i - 1)).ncard := by
  have htel := ncard_mono_chain_telescope (prefixVerts C t) (uniqueColorCount C)
    (fun _ hi1 hik ↦ prefixVerts_subset_prefixVerts_succ hC hi1 hik)
  rwa [← sliceVerts_one_eq_prefixVerts_one hC] at htel

/-- The cardinality of $V(G_{k+1})$ is at most `Nat.card V`. -/
lemma ncard_prefixVerts_last_le_card [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t : ℕ) : (prefixVerts C t (uniqueColorCount C + 1)).ncard ≤ Nat.card V := by
  rw [← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- For a normalized interval `t`-coloring `C` of a finite topologically planar graph `G` on
`n ≥ 2` vertices, `2 * t ≤ 3 * Nat.card V - 4`. -/
theorem two_mul_le_three_mul_card_sub_four_of_isNormalizedIntervalEdgeColoring [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    2 * t ≤ 3 * Nat.card V - 4 := by
  have hlem := two_mul_le_ncard_edgeSet_add_uniqueColorCount hC.isIntervalEdgeColoring
  by_cases hk : uniqueColorCount C ≤ 1
  · have hE := ncard_edgeSet_add_five_le_of_isTopologicallyPlanar hG hV
    omega
  · have hk2 : 2 ≤ uniqueColorCount C := by omega
    have hk1 : 1 ≤ uniqueColorCount C := by omega
    have h1 : (sliceEdges C t 1).ncard + 5 ≤ 3 * (sliceVerts C t 1).ncard :=
      ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts hG hC hk1 le_rfl (by omega)
    have hmid : ∀ i ∈ Finset.Icc 2 (uniqueColorCount C),
        (prefixEdges C t i \ prefixEdges C t (i - 1)).ncard + 1 ≤
          3 * (prefixVerts C t i \ prefixVerts C t (i - 1)).ncard := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hd := ncard_sliceEdges_add_six_le_three_mul_ncard_sliceVerts_of_two_le hG hC hi.1 hi.2
      have hb := ncard_prefixEdges_sdiff_add_one_eq_ncard_sliceEdges hC hi.1 (by omega)
      have ha := ncard_sliceVerts_eq_ncard_sdiff_add_two hC hi.1 (by omega)
      omega
    have hlast :
        (prefixEdges C t (uniqueColorCount C + 1) \
          prefixEdges C t (uniqueColorCount C + 1 - 1)).ncard ≤
          3 * (prefixVerts C t (uniqueColorCount C + 1) \
            prefixVerts C t (uniqueColorCount C + 1 - 1)).ncard := by
      have hc := ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts hG hC hk1 (by omega) le_rfl
      have hb := ncard_prefixEdges_sdiff_add_one_eq_ncard_sliceEdges hC (by omega) le_rfl
      have ha := ncard_sliceVerts_eq_ncard_sdiff_add_two hC (by omega) le_rfl
      omega
    have hsum_mid := Finset.sum_le_sum hmid
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      ← Finset.mul_sum] at hsum_mid
    have hIcc_split : Finset.Icc 2 (uniqueColorCount C + 1) =
        insert (uniqueColorCount C + 1) (Finset.Icc 2 (uniqueColorCount C)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : uniqueColorCount C + 1 ∉ Finset.Icc 2 (uniqueColorCount C) := by
      simp only [Finset.mem_Icc]
      omega
    have hE_tel := ncard_edgeSet_eq_ncard_sliceEdges_one_add_sum_sdiff hC
    have hV_tel := ncard_prefixVerts_last_eq_ncard_sliceVerts_one_add_sum_sdiff hC
    rw [hIcc_split, Finset.sum_insert hnotMem] at hE_tel hV_tel
    have hV_le := ncard_prefixVerts_last_le_card C t
    omega

/-- If a finite topologically planar graph `G` with `2 ≤ Nat.card V` admits an interval
`t`-coloring `C`, then `2 * t ≤ 3 * Nat.card V - 4`. -/
theorem two_mul_le_three_mul_card_sub_four_of_isTopologicallyPlanar [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    2 * t ≤ 3 * Nat.card V - 4 := by
  by_cases ht : t = 0
  · subst ht
    omega
  · obtain ⟨C', hC'⟩ := hC.exists_isNormalizedIntervalEdgeColoring (Nat.pos_of_ne_zero ht)
    exact two_mul_le_three_mul_card_sub_four_of_isNormalizedIntervalEdgeColoring hG hV hC'

/-- Division form of the planar interval coloring upper bound: for any interval `t`-coloring `C`
of a finite topologically planar graph `G` with `2 ≤ Nat.card V`,
`t ≤ (3 * Nat.card V - 4) / 2`. -/
theorem le_three_mul_card_sub_four_div_two_of_isTopologicallyPlanar [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    t ≤ (3 * Nat.card V - 4) / 2 := by
  have h := two_mul_le_three_mul_card_sub_four_of_isTopologicallyPlanar hG hV hC
  omega

/-- If `G` is an interval-colorable topologically planar graph on `2 ≤ Nat.card V` vertices, then
`2 * W(G) ≤ 3 * |V(G)| - 4`. -/
theorem two_mul_maxIntervalColors_le_three_mul_card_sub_four_of_isTopologicallyPlanar [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V)
    (hcol : G.IsIntervalColorable) :
    2 * G.maxIntervalColors ≤ 3 * Nat.card V - 4 := by
  obtain ⟨_, C, hC⟩ := hcol.maxIntervalColors_mem
  exact two_mul_le_three_mul_card_sub_four_of_isTopologicallyPlanar hG hV hC

/-- **Upper bound on $W(G)$ for planar graphs**: if `G` is an interval-colorable topologically
planar graph on at least two vertices, then $W(G) \le (3|V(G)| - 4) / 2$. -/
theorem maxIntervalColors_le_of_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) (hcol : G.IsIntervalColorable) :
    G.maxIntervalColors ≤ (3 * Nat.card V - 4) / 2 := by
  have h := two_mul_maxIntervalColors_le_three_mul_card_sub_four_of_isTopologicallyPlanar hG hV hcol
  omega

/-- Real-valued form of the planar upper bound: for any interval-colorable topologically planar
graph `G` with `2 ≤ Nat.card V`,
$$(W(G) : \mathbb{R}) \le \frac{3|V(G)| - 4}{2}.$$ -/
theorem maxIntervalColors_real_le_of_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) (hcol : G.IsIntervalColorable) :
    (G.maxIntervalColors : ℝ) ≤ (3 * (Nat.card V : ℝ) - 4) / 2 := by
  have h := two_mul_maxIntervalColors_le_three_mul_card_sub_four_of_isTopologicallyPlanar hG hV hcol
  have h4 : 4 ≤ 3 * Nat.card V := by omega
  have hadd : 2 * G.maxIntervalColors + 4 ≤ 3 * Nat.card V := by omega
  have hreal : (2 * G.maxIntervalColors + 4 : ℝ) ≤ (3 * Nat.card V : ℝ) := by
    exact_mod_cast hadd
  linarith

/-- **Confirmation of Axenovich's Conjecture**: every interval-colorable topologically planar graph
`G` with `2 ≤ Nat.card V` satisfies $W(G) \le \frac{3}{2}|V(G)|$. -/
theorem maxIntervalColors_le_three_halves_of_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) (hcol : G.IsIntervalColorable) :
    (G.maxIntervalColors : ℝ) ≤ (3 / 2 : ℝ) * (Nat.card V : ℝ) := by
  have h := maxIntervalColors_real_le_of_isTopologicallyPlanar hG hV hcol
  linarith

/-- For any interval `t`-coloring (`0 < t`) of a finite topologically planar graph `G`,
`t ≤ (3 * Nat.card V - 4) / 2` (the `2 ≤ Nat.card V` hypothesis follows from `0 < t`). -/
theorem le_three_mul_card_sub_four_div_two_of_pos_isTopologicallyPlanar [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) {t : ℕ} (ht : 0 < t)
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    t ≤ (3 * Nat.card V - 4) / 2 :=
  le_three_mul_card_sub_four_div_two_of_isTopologicallyPlanar hG
    (two_le_card_of_isIntervalEdgeColoring_of_pos ht hC) hC

/-- Real-valued planar bound for any interval `t`-coloring (`0 < t`) of a finite topologically
planar graph `G`: `(t : ℝ) ≤ (3 * |V(G)| - 4) / 2`. -/
theorem real_le_three_mul_card_sub_four_div_two_of_pos_isTopologicallyPlanar [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) {t : ℕ} (ht : 0 < t)
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    (t : ℝ) ≤ (3 * (Nat.card V : ℝ) - 4) / 2 := by
  have hV := two_le_card_of_isIntervalEdgeColoring_of_pos ht hC
  have h := two_mul_le_three_mul_card_sub_four_of_isTopologicallyPlanar hG hV hC
  have h4 : 4 ≤ 3 * Nat.card V := by omega
  have hadd : 2 * t + 4 ≤ 3 * Nat.card V := by omega
  have hreal : (2 * t + 4 : ℝ) ≤ (3 * Nat.card V : ℝ) := by exact_mod_cast hadd
  linarith

/-- Axenovich's bound for any interval `t`-coloring (`0 < t`) of a finite topologically planar
graph `G`: `(t : ℝ) ≤ (3 / 2) * |V(G)|`. -/
theorem real_le_three_halves_of_pos_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {t : ℕ} (ht : 0 < t) {C : G.EdgeLabeling ℕ}
    (hC : G.IsIntervalEdgeColoring t C) :
    (t : ℝ) ≤ (3 / 2 : ℝ) * (Nat.card V : ℝ) := by
  have h := real_le_three_mul_card_sub_four_div_two_of_pos_isTopologicallyPlanar hG ht hC
  linarith

end Papers.arxiv_2303_11466
