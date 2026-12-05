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


public import Papers.arxiv_2303_11466.PlanarBound

/-!
# Upper Bound on Interval Edge-Colorings of Outerplanar Graphs

This module formalizes the outerplanar slice estimates and the second main theorem of Arsen
Hambardzumyan and Levon Muradyan, *On interval edge-colorings of planar graphs*,
`arXiv:2303.11466v1`, proving that every interval-colorable outerplanar simple graph `G` on `n ≥ 2`
vertices satisfies
$$W(G) \le |V(G)| - 1.$$

## Main declarations

- `Papers.arxiv_2303_11466.ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts`,
  `Papers.arxiv_2303_11466.ncard_sliceEdges_le_two_mul_ncard_sliceVerts_sub_three`:
  outerplanar slice edge bound $|C'_i| \le 2|V(G'_i)| - 3$ for every slice $1 \le i \le k + 1$.
- `Papers.arxiv_2303_11466.sliceNonUniqueColors`,
  `Papers.arxiv_2303_11466.two_mul_ncard_sliceNonUniqueColors_add_ncard_le`,
  `Papers.arxiv_2303_11466.ncard_sliceNonUniqueColors_one_le`,
  `Papers.arxiv_2303_11466.ncard_sliceNonUniqueColors_le_of_two_le`,
  `Papers.arxiv_2303_11466.ncard_sliceNonUniqueColors_last_le`:
  the set of non-unique colors in the $i$-th slice interval $[c_{i-1}, c_i]$ and the fiber-counting
  upper bounds $\lfloor (|C'_1| - 1)/2 \rfloor$, $\lfloor (|C'_i| - 2)/2 \rfloor$ ($2 \le i \le k$),
  and $\lfloor (|C'_{k+1}| - 1)/2 \rfloor$.
- `Papers.arxiv_2303_11466.le_uniqueColorCount_add_slice_nonUnique_bounds`:
  the combined palette decomposition bound
  $$t \le k + \left\lfloor\frac{|C'_1| - 1}{2}\right\rfloor +
    \left\lfloor\frac{|C'_{k+1}| - 1}{2}\right\rfloor +
    \sum_{i=2}^{k}\left\lfloor\frac{|C'_i| - 2}{2}\right\rfloor.$$
- `Papers.arxiv_2303_11466.le_card_sub_one_of_isOuterplanar`,
  `Papers.arxiv_2303_11466.add_one_le_card_of_isOuterplanar`,
  `Papers.arxiv_2303_11466.maxIntervalColors_le_of_isOuterplanar`,
  `Papers.arxiv_2303_11466.maxIntervalColors_add_one_le_of_isOuterplanar`:
  the outerplanar upper bound $W(G) \le |V(G)| - 1$.
- `Papers.arxiv_2303_11466.maxIntervalColors_top_fin_two_eq_planar_and_outerplanar_bounds`:
  concrete non-vacuity and sharpness witness on $K_2$ (`⊤ : SimpleGraph (Fin 2)`), attaining both
  the planar bound $(3|V| - 4)/2 = 1$ and the outerplanar bound $|V| - 1 = 1$.

## Source correspondence

- Theorem 2.5 (lines 184--231):
  - Property (1) (line 201): `ncard_sliceVerts_eq_ncard_sdiff_add_two` (in `PlanarBound.lean`).
  - Property (2) (line 202): `ncard_prefixEdges_sdiff_eq_ncard_sliceEdges_sub_one`
    (in `PlanarBound.lean`).
  - Property (3) (line 207): `ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts`,
    `ncard_sliceEdges_le_two_mul_ncard_sliceVerts_sub_three`.
  - Property (4) (line 213): `two_mul_ncard_sliceNonUniqueColors_one_add_one_le`,
    `ncard_sliceNonUniqueColors_one_le`.
  - Property (5) (line 214): `two_mul_ncard_sliceNonUniqueColors_add_two_le_of_two_le`,
    `ncard_sliceNonUniqueColors_le_of_two_le`.
  - Property (6) (line 215): `two_mul_ncard_sliceNonUniqueColors_last_add_one_le`,
    `ncard_sliceNonUniqueColors_last_le`.
  - Main inequalities (lines 184--186, 220--230):
    `le_uniqueColorCount_add_slice_nonUnique_bounds`,
    `le_card_sub_one_of_isOuterplanar`,
    `add_one_le_card_of_isOuterplanar`,
    `maxIntervalColors_le_of_isOuterplanar`,
    `maxIntervalColors_add_one_le_of_isOuterplanar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11466

open SimpleGraph

variable {V : Type*}

/-! ### 1. Outerplanar slice edge bound (Property (3)) -/

/-- **Property (3) (additive form)**: in a finite outerplanar graph `G`, every slice $G'_i$
(`1 ≤ i ≤ uniqueColorCount C + 1`, with `1 ≤ uniqueColorCount C`) satisfies
$|C'_i| + 3 \le 2|V(G'_i)|$. -/
theorem ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) (hk : 1 ≤ uniqueColorCount C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    (sliceEdges C t i).ncard + 3 ≤ 2 * (sliceVerts C t i).ncard := by
  have hout := sliceGraph_isOuterplanar hG C t i
  have hV : 2 ≤ Nat.card (sliceVerts C t i) := by
    rw [Nat.card_coe_set_eq]
    exact two_le_ncard_sliceVerts hC hk hi1 hik1
  have hbound := ncard_edgeSet_add_three_le_of_isOuterplanar hout hV
  rwa [ncard_edgeSet_sliceGraph, Nat.card_coe_set_eq] at hbound

/-- **Property (3) (subtracted form)**: in a finite outerplanar graph `G`, every slice $G'_i$
(`1 ≤ i ≤ uniqueColorCount C + 1`, with `1 ≤ uniqueColorCount C`) satisfies
$|C'_i| \le 2|V(G'_i)| - 3$. -/
theorem ncard_sliceEdges_le_two_mul_ncard_sliceVerts_sub_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) (hk : 1 ≤ uniqueColorCount C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik1 : i ≤ uniqueColorCount C + 1) :
    (sliceEdges C t i).ncard ≤ 2 * (sliceVerts C t i).ncard - 3 := by
  have h := ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts hG hC hk hi1 hik1
  omega

/-! ### 2. Non-unique colors per slice (Properties (4), (5), and (6)) -/

/-- The set of non-unique colors in the $i$-th slice interval
$[c_{i-1}, c_i] \setminus \mathrm{uniqueColorSet}(C)$. -/
noncomputable def sliceNonUniqueColors [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t i : ℕ) : Set ℕ :=
  Set.Icc (sliceBoundaryColor C t (i - 1)) (sliceBoundaryColor C t i) \ uniqueColorSet C

/-- Definitional expansion of `sliceNonUniqueColors`. -/
lemma sliceNonUniqueColors_def [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    sliceNonUniqueColors C t i =
      Set.Icc (sliceBoundaryColor C t (i - 1)) (sliceBoundaryColor C t i) \ uniqueColorSet C :=
  rfl

@[simp, grind =]
lemma mem_sliceNonUniqueColors_iff [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    {t i c : ℕ} :
    c ∈ sliceNonUniqueColors C t i ↔
      (sliceBoundaryColor C t (i - 1) ≤ c ∧ c ≤ sliceBoundaryColor C t i) ∧
        c ∉ uniqueColorSet C :=
  Iff.rfl

lemma finite_sliceNonUniqueColors [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t i : ℕ) : (sliceNonUniqueColors C t i).Finite :=
  (Set.finite_Icc _ _).sdiff

/-- Under a normalized interval `t`-coloring with `1 ≤ uniqueColorCount C`, every boundary color
`sliceBoundaryColor C t i` (`0 ≤ i ≤ uniqueColorCount C + 1`) lies in `Set.Icc 1 t`. -/
lemma sliceBoundaryColor_mem_Icc_of_le_last [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk : 1 ≤ uniqueColorCount C) {i : ℕ} (hik1 : i ≤ uniqueColorCount C + 1) :
    sliceBoundaryColor C t i ∈ Set.Icc 1 t := by
  have h1t : 1 ≤ t := by
    have hmem := sliceBoundaryColor_mem_Icc hC le_rfl hk
    exact hmem.1.trans hmem.2
  by_cases hi0 : i = 0
  · subst hi0
    rw [sliceBoundaryColor_zero]
    exact ⟨le_rfl, h1t⟩
  · by_cases hik : i ≤ uniqueColorCount C
    · exact sliceBoundaryColor_mem_Icc hC (by omega) hik
    · have hi_last : i = uniqueColorCount C + 1 := by omega
      subst hi_last
      rw [sliceBoundaryColor_last]
      exact ⟨h1t, le_rfl⟩

/-- If `U_i ⊆ sliceEdges C t i` consists of edges whose colors belong to `uniqueColorSet C`, then
the non-unique colors in `[c_{i-1}, c_i]` each have fiber size at least `2` inside
`sliceEdges C t i \ U_i`, so
`2 * (sliceNonUniqueColors C t i).ncard + U_i.ncard ≤ (sliceEdges C t i).ncard`. -/
theorem two_mul_ncard_sliceNonUniqueColors_add_ncard_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk : 1 ≤ uniqueColorCount C) {i : ℕ} (hik1 : i ≤ uniqueColorCount C + 1)
    {U : Set G.edgeSet} (hU_sub : U ⊆ sliceEdges C t i)
    (hU_uniq : ∀ e ∈ U, C e ∈ uniqueColorSet C) :
    2 * (sliceNonUniqueColors C t i).ncard + U.ncard ≤ (sliceEdges C t i).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let N : Finset ℕ := (finite_sliceNonUniqueColors C t i).toFinset
  let F : ℕ → Finset G.edgeSet := fun c ↦ Finset.univ.filter fun e : G.edgeSet ↦ C e = c
  let S : Finset G.edgeSet := (Set.toFinite (sliceEdges C t i \ U)).toFinset
  have hN_card : N.card = (sliceNonUniqueColors C t i).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hS_card : S.card = (sliceEdges C t i \ U).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hF_card : ∀ c : ℕ, (F c).card = (C ⁻¹' {c}).ncard := by
    intro c
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hpt : ∀ c ∈ N, 2 ≤ (F c).card := by
    intro c hcN
    have hc : c ∈ sliceNonUniqueColors C t i := (Set.Finite.mem_toFinset _).mp hcN
    have hlow := sliceBoundaryColor_mem_Icc_of_le_last hC hk (i := i - 1) (by omega)
    have hhigh := sliceBoundaryColor_mem_Icc_of_le_last hC hk hik1
    have hcr : c ∈ Set.range C := by
      rw [hC.range_eq_Icc]
      exact ⟨hlow.1.trans hc.1.1, hc.1.2.trans hhigh.2⟩
    rw [hF_card c]
    exact two_le_ncard_preimage_of_mem_range_of_notMem_uniqueColorSet hcr hc.2
  have hsum_le : ∑ c ∈ N, 2 ≤ ∑ c ∈ N, (F c).card := Finset.sum_le_sum hpt
  have hsum_lhs : ∑ c ∈ N, 2 = 2 * (sliceNonUniqueColors C t i).ncard := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm, hN_card]
  have hbiUnion_sub : N.biUnion F ⊆ S := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨c, hcN, heF⟩ := he
    have hc : c ∈ sliceNonUniqueColors C t i := (Set.Finite.mem_toFinset _).mp hcN
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at heF
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨heF.symm ▸ hc.1.1, heF.symm ▸ hc.1.2⟩, fun heU ↦ ?_⟩
    exact hc.2 (heF ▸ hU_uniq e heU)
  have hdisj : (N : Set ℕ).PairwiseDisjoint F := by
    intro x _ y _ hxy
    exact Finset.disjoint_filter.mpr fun e _ hx hy ↦ hxy (hx.symm.trans hy)
  have hsum_F_le : ∑ c ∈ N, (F c).card ≤ (sliceEdges C t i \ U).ncard := by
    rw [← Finset.card_biUnion hdisj, ← hS_card]
    exact Finset.card_le_card hbiUnion_sub
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hU_sub (Set.toFinite _)
  omega

/-- **Property (4) (additive form)**: in the first slice $G'_1$,
$2|\mathrm{sliceNonUniqueColors}(C, t, 1)| + 1 \le |C'_1|$. -/
theorem two_mul_ncard_sliceNonUniqueColors_one_add_one_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk : 1 ≤ uniqueColorCount C) :
    2 * (sliceNonUniqueColors C t 1).ncard + 1 ≤ (sliceEdges C t 1).ncard := by
  let e₁ := uniqueEdge C t 1 le_rfl hk
  have hsub : ({e₁} : Set G.edgeSet) ⊆ sliceEdges C t 1 := by
    rintro _ rfl
    exact uniqueEdge_mem_sliceEdges_self hC le_rfl hk
  have huniq : ∀ e ∈ ({e₁} : Set G.edgeSet), C e ∈ uniqueColorSet C := by
    rintro _ rfl
    rw [apply_uniqueEdge C t le_rfl hk]
    exact sliceBoundaryColor_mem_uniqueColorSet C t le_rfl hk
  have h := two_mul_ncard_sliceNonUniqueColors_add_ncard_le hC hk (by omega) hsub huniq
  rwa [Set.ncard_singleton] at h

/-- **Property (4) (floor-division form)**: the number of distinct non-unique colors in $G'_1$ is
at most $\lfloor (|C'_1| - 1) / 2 \rfloor$. -/
theorem ncard_sliceNonUniqueColors_one_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk : 1 ≤ uniqueColorCount C) :
    (sliceNonUniqueColors C t 1).ncard ≤ ((sliceEdges C t 1).ncard - 1) / 2 := by
  have h := two_mul_ncard_sliceNonUniqueColors_one_add_one_le hC hk
  omega

/-- **Property (5) (additive form)**: for every `2 ≤ i ≤ uniqueColorCount C`, $G'_i$ contains the
two distinct unique-color edges $e_{i-1} \ne e_i$, so
$2|\mathrm{sliceNonUniqueColors}(C, t, i)| + 2 \le |C'_i|$. -/
theorem two_mul_ncard_sliceNonUniqueColors_add_two_le_of_two_le [Finite V] {G : SimpleGraph V}
    {t : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik : i ≤ uniqueColorCount C) :
    2 * (sliceNonUniqueColors C t i).ncard + 2 ≤ (sliceEdges C t i).ncard := by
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
  have huniq : ∀ e ∈ ({e_prev, e_curr} : Set G.edgeSet), C e ∈ uniqueColorSet C := by
    rintro e (rfl | rfl)
    · rw [apply_uniqueEdge C t h1 hk1]
      exact sliceBoundaryColor_mem_uniqueColorSet C t h1 hk1
    · rw [apply_uniqueEdge C t (by omega) hik]
      exact sliceBoundaryColor_mem_uniqueColorSet C t (by omega) hik
  have h := two_mul_ncard_sliceNonUniqueColors_add_ncard_le hC (by omega) (by omega)
    hsub huniq
  rwa [Set.ncard_pair hne] at h

/-- **Property (5) (floor-division form)**: for every `2 ≤ i ≤ uniqueColorCount C`, the number of
distinct non-unique colors in $G'_i$ is at most $\lfloor (|C'_i| - 2) / 2 \rfloor$. -/
theorem ncard_sliceNonUniqueColors_le_of_two_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi2 : 2 ≤ i) (hik : i ≤ uniqueColorCount C) :
    (sliceNonUniqueColors C t i).ncard ≤ ((sliceEdges C t i).ncard - 2) / 2 := by
  have h := two_mul_ncard_sliceNonUniqueColors_add_two_le_of_two_le hC hi2 hik
  omega

/-- **Property (6) (additive form)**: in the final slice $G'_{k+1}$,
$2|\mathrm{sliceNonUniqueColors}(C, t, k + 1)| + 1 \le |C'_{k+1}|$. -/
theorem two_mul_ncard_sliceNonUniqueColors_last_add_one_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk : 1 ≤ uniqueColorCount C) :
    2 * (sliceNonUniqueColors C t (uniqueColorCount C + 1)).ncard + 1 ≤
      (sliceEdges C t (uniqueColorCount C + 1)).ncard := by
  let e_last := uniqueEdge C t (uniqueColorCount C) hk le_rfl
  have hsub : ({e_last} : Set G.edgeSet) ⊆ sliceEdges C t (uniqueColorCount C + 1) := by
    rintro _ rfl
    exact uniqueEdge_mem_sliceEdges_succ hC hk le_rfl
  have huniq : ∀ e ∈ ({e_last} : Set G.edgeSet), C e ∈ uniqueColorSet C := by
    rintro _ rfl
    rw [apply_uniqueEdge C t hk le_rfl]
    exact sliceBoundaryColor_mem_uniqueColorSet C t hk le_rfl
  have h := two_mul_ncard_sliceNonUniqueColors_add_ncard_le hC hk le_rfl hsub huniq
  rwa [Set.ncard_singleton] at h

/-- **Property (6) (floor-division form)**: the number of distinct non-unique colors in $G'_{k+1}$
is at most $\lfloor (|C'_{k+1}| - 1) / 2 \rfloor$. -/
theorem ncard_sliceNonUniqueColors_last_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk : 1 ≤ uniqueColorCount C) :
    (sliceNonUniqueColors C t (uniqueColorCount C + 1)).ncard ≤
      ((sliceEdges C t (uniqueColorCount C + 1)).ncard - 1) / 2 := by
  have h := two_mul_ncard_sliceNonUniqueColors_last_add_one_le hC hk
  omega

/-! ### 3. Palette coverage and the outerplanar upper bound (Theorem 2.5) -/

private lemma Icc_subset_biUnion_Icc_chain (c : ℕ → ℕ) (m : ℕ) :
    Set.Icc (c 0) (c (m + 1)) ⊆ ⋃ i ∈ Finset.Icc 1 (m + 1), Set.Icc (c (i - 1)) (c i) := by
  induction m with
  | zero =>
    intro x hx
    rw [Set.mem_iUnion₂]
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hx⟩
  | succ m ih =>
    intro x hx
    rw [Set.mem_iUnion₂]
    by_cases hle : x ≤ c (m + 1)
    · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ih ⟨hx.1, hle⟩)
      rw [Finset.mem_Icc] at hi
      exact ⟨i, Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hxi⟩
    · refine ⟨m + 1 + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      simp only [Nat.add_sub_cancel, Set.mem_Icc]
      exact ⟨by omega, hx.2⟩

private lemma finite_biUnion_of_finite (s : Finset ℕ) (B : ℕ → Set ℕ)
    (hfin : ∀ i : ℕ, (B i).Finite) : (⋃ i ∈ s, B i).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hfin a).union ih

private lemma ncard_biUnion_le_sum (s : Finset ℕ) (B : ℕ → Set ℕ) :
    (⋃ i ∈ s, B i).ncard ≤ ∑ i ∈ s, (B i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (B a) (⋃ i ∈ s, B i)).trans (Nat.add_le_add_left ih _)

/-- Every non-unique color in `Set.Icc 1 t` belongs to `sliceNonUniqueColors C t i` for some
`1 ≤ i ≤ uniqueColorCount C + 1`. -/
theorem Icc_sdiff_uniqueColorSet_subset_biUnion_sliceNonUniqueColors [Finite V]
    {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) :
    Set.Icc 1 t \ uniqueColorSet C ⊆
      ⋃ i ∈ Finset.Icc 1 (uniqueColorCount C + 1), sliceNonUniqueColors C t i := by
  intro x ⟨hx, hnu⟩
  have hcov : x ∈ ⋃ i ∈ Finset.Icc 1 (uniqueColorCount C + 1),
      Set.Icc (sliceBoundaryColor C t (i - 1)) (sliceBoundaryColor C t i) := by
    apply Icc_subset_biUnion_Icc_chain (sliceBoundaryColor C t) (uniqueColorCount C)
    rwa [sliceBoundaryColor_zero, sliceBoundaryColor_last]
  rw [Set.mem_iUnion₂] at hcov ⊢
  obtain ⟨i, hi, hxi⟩ := hcov
  exact ⟨i, hi, hxi, hnu⟩

/-- For any edge labeling `C` and palette bound `t`, `t` is at most `uniqueColorCount C` plus the
sum of `(sliceNonUniqueColors C t i).ncard` over `1 ≤ i ≤ uniqueColorCount C + 1`. -/
theorem le_uniqueColorCount_add_sum_ncard_sliceNonUniqueColors [Finite V] {G : SimpleGraph V}
    (C : G.EdgeLabeling ℕ) (t : ℕ) :
    t ≤ uniqueColorCount C +
      ∑ i ∈ Finset.Icc 1 (uniqueColorCount C + 1), (sliceNonUniqueColors C t i).ncard := by
  have hsub_Icc : Set.Icc 1 t ⊆ uniqueColorSet C ∪ (Set.Icc 1 t \ uniqueColorSet C) := by
    intro x hx
    by_cases hxu : x ∈ uniqueColorSet C
    · exact Or.inl hxu
    · exact Or.inr ⟨hx, hxu⟩
  have ht_card : (Set.Icc 1 t).ncard = t := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hle1 : (Set.Icc 1 t).ncard ≤
      uniqueColorCount C + (Set.Icc 1 t \ uniqueColorSet C).ncard := by
    rw [uniqueColorCount_def]
    exact (Set.ncard_le_ncard hsub_Icc
      ((finite_uniqueColorSet C).union (Set.finite_Icc 1 t).sdiff)).trans
      (Set.ncard_union_le _ _)
  have hle2 : (Set.Icc 1 t \ uniqueColorSet C).ncard ≤
      (⋃ i ∈ Finset.Icc 1 (uniqueColorCount C + 1), sliceNonUniqueColors C t i).ncard :=
    Set.ncard_le_ncard (Icc_sdiff_uniqueColorSet_subset_biUnion_sliceNonUniqueColors C t)
      (finite_biUnion_of_finite _ _ (finite_sliceNonUniqueColors C t))
  have hle3 := ncard_biUnion_le_sum (Finset.Icc 1 (uniqueColorCount C + 1))
    (sliceNonUniqueColors C t)
  omega

/-- Combined palette decomposition bound for a normalized interval `t`-coloring `C` with
`2 ≤ uniqueColorCount C`:
$$t \le k + \left\lfloor\frac{|C'_1| - 1}{2}\right\rfloor +
  \left\lfloor\frac{|C'_{k+1}| - 1}{2}\right\rfloor +
  \sum_{i=2}^{k}\left\lfloor\frac{|C'_i| - 2}{2}\right\rfloor.$$ -/
theorem le_uniqueColorCount_add_slice_nonUnique_bounds [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C)
    (hk2 : 2 ≤ uniqueColorCount C) :
    t ≤ uniqueColorCount C + ((sliceEdges C t 1).ncard - 1) / 2 +
      ((sliceEdges C t (uniqueColorCount C + 1)).ncard - 1) / 2 +
      ∑ i ∈ Finset.Icc 2 (uniqueColorCount C), ((sliceEdges C t i).ncard - 2) / 2 := by
  have hk1 : 1 ≤ uniqueColorCount C := by omega
  have hcov := le_uniqueColorCount_add_sum_ncard_sliceNonUniqueColors C t
  have hIcc1 : Finset.Icc 1 (uniqueColorCount C + 1) =
      insert 1 (Finset.Icc 2 (uniqueColorCount C + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (uniqueColorCount C + 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hIcc2 : Finset.Icc 2 (uniqueColorCount C + 1) =
      insert (uniqueColorCount C + 1) (Finset.Icc 2 (uniqueColorCount C)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot2 : uniqueColorCount C + 1 ∉ Finset.Icc 2 (uniqueColorCount C) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc1, Finset.sum_insert hnot1, hIcc2, Finset.sum_insert hnot2] at hcov
  have h4 := ncard_sliceNonUniqueColors_one_le hC hk1
  have h6 := ncard_sliceNonUniqueColors_last_le hC hk1
  have h5 : ∑ i ∈ Finset.Icc 2 (uniqueColorCount C), (sliceNonUniqueColors C t i).ncard ≤
      ∑ i ∈ Finset.Icc 2 (uniqueColorCount C), ((sliceEdges C t i).ncard - 2) / 2 :=
    Finset.sum_le_sum fun i hi ↦
      ncard_sliceNonUniqueColors_le_of_two_le hC (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  omega

/-- For a normalized interval `t`-coloring `C` of a finite outerplanar graph `G` on `n ≥ 2`
vertices, `t ≤ Nat.card V - 1`. -/
theorem le_card_sub_one_of_isNormalizedIntervalEdgeColoring [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V) {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    t ≤ Nat.card V - 1 := by
  by_cases hk : uniqueColorCount C ≤ 1
  · have hlem := two_mul_le_ncard_edgeSet_add_uniqueColorCount hC.isIntervalEdgeColoring
    have hE := ncard_edgeSet_add_three_le_of_isOuterplanar hG hV
    omega
  · have hk2 : 2 ≤ uniqueColorCount C := by omega
    have hk1 : 1 ≤ uniqueColorCount C := by omega
    have hcov := le_uniqueColorCount_add_sum_ncard_sliceNonUniqueColors C t
    have hIcc1 : Finset.Icc 1 (uniqueColorCount C + 1) =
        insert 1 (Finset.Icc 2 (uniqueColorCount C + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (uniqueColorCount C + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hIcc2 : Finset.Icc 2 (uniqueColorCount C + 1) =
        insert (uniqueColorCount C + 1) (Finset.Icc 2 (uniqueColorCount C)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2 : uniqueColorCount C + 1 ∉ Finset.Icc 2 (uniqueColorCount C) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc1, Finset.sum_insert hnot1, hIcc2, Finset.sum_insert hnot2] at hcov
    have h1 : (sliceNonUniqueColors C t 1).ncard + 2 ≤ (sliceVerts C t 1).ncard := by
      have h4 := two_mul_ncard_sliceNonUniqueColors_one_add_one_le hC hk1
      have h3 := ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts
        (i := 1) hG hC hk1 le_rfl (by omega)
      omega
    have hmid : ∀ i ∈ Finset.Icc 2 (uniqueColorCount C),
        (sliceNonUniqueColors C t i).ncard + 1 ≤
          (prefixVerts C t i \ prefixVerts C t (i - 1)).ncard := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have h5 := two_mul_ncard_sliceNonUniqueColors_add_two_le_of_two_le hC hi.1 hi.2
      have h3 := ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts
        (i := i) hG hC hk1 (by omega) (by omega)
      have h1' := ncard_sliceVerts_eq_ncard_sdiff_add_two hC hi.1 (by omega)
      omega
    have hlast :
        (sliceNonUniqueColors C t (uniqueColorCount C + 1)).ncard ≤
          (prefixVerts C t (uniqueColorCount C + 1) \
            prefixVerts C t (uniqueColorCount C + 1 - 1)).ncard := by
      have h6 := two_mul_ncard_sliceNonUniqueColors_last_add_one_le hC hk1
      have h3 := ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts
        (i := uniqueColorCount C + 1) hG hC hk1 (by omega) le_rfl
      have h1' := ncard_sliceVerts_eq_ncard_sdiff_add_two hC (by omega) le_rfl
      omega
    have hsum_mid := Finset.sum_le_sum hmid
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hsum_mid
    have hV_tel := ncard_prefixVerts_last_eq_ncard_sliceVerts_one_add_sum_sdiff hC
    rw [hIcc2, Finset.sum_insert hnot2] at hV_tel
    have hV_le := ncard_prefixVerts_last_le_card C t
    omega

/-- If a finite outerplanar graph `G` with `2 ≤ Nat.card V` admits an interval `t`-coloring `C`,
then `t ≤ Nat.card V - 1`. -/
theorem le_card_sub_one_of_isOuterplanar [Finite V] {G : SimpleGraph V} (hG : G.IsOuterplanar)
    (hV : 2 ≤ Nat.card V) {t : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    t ≤ Nat.card V - 1 := by
  by_cases ht : t = 0
  · subst ht
    omega
  · obtain ⟨C', hC'⟩ := hC.exists_isNormalizedIntervalEdgeColoring (Nat.pos_of_ne_zero ht)
    exact le_card_sub_one_of_isNormalizedIntervalEdgeColoring hG hV hC'

/-- Additive form of the outerplanar interval coloring upper bound: for any interval `t`-coloring
`C` of a finite outerplanar graph `G` with `2 ≤ Nat.card V`, `t + 1 ≤ Nat.card V`. -/
theorem add_one_le_card_of_isOuterplanar [Finite V] {G : SimpleGraph V} (hG : G.IsOuterplanar)
    (hV : 2 ≤ Nat.card V) {t : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    t + 1 ≤ Nat.card V := by
  have h := le_card_sub_one_of_isOuterplanar hG hV hC
  omega

/-- **Upper bound on $W(G)$ for outerplanar graphs**: if `G` is an interval-colorable outerplanar
graph on at least two vertices, then $W(G) \le |V(G)| - 1$. -/
theorem maxIntervalColors_le_of_isOuterplanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V) (hcol : G.IsIntervalColorable) :
    G.maxIntervalColors ≤ Nat.card V - 1 := by
  obtain ⟨_, C, hC⟩ := hcol.maxIntervalColors_mem
  exact le_card_sub_one_of_isOuterplanar hG hV hC

/-- Additive form of the outerplanar upper bound on $W(G)$: for any interval-colorable outerplanar
graph `G` with `2 ≤ Nat.card V`, $W(G) + 1 \le |V(G)|$. -/
theorem maxIntervalColors_add_one_le_of_isOuterplanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V) (hcol : G.IsIntervalColorable) :
    G.maxIntervalColors + 1 ≤ Nat.card V := by
  have h := maxIntervalColors_le_of_isOuterplanar hG hV hcol
  omega

/-- For any interval `t`-coloring (`0 < t`) of a finite outerplanar graph `G`,
`t ≤ Nat.card V - 1` (the `2 ≤ Nat.card V` hypothesis follows from `0 < t`). -/
theorem le_card_sub_one_of_pos_isOuterplanar [Finite V] {G : SimpleGraph V} (hG : G.IsOuterplanar)
    {t : ℕ} (ht : 0 < t) {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    t ≤ Nat.card V - 1 :=
  le_card_sub_one_of_isOuterplanar hG (two_le_card_of_isIntervalEdgeColoring_of_pos ht hC) hC

/-! ### 4. Concrete non-vacuity and sharpness witness on $K_2$ -/

/-- The complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is outerplanar, topologically planar, and
interval colorable on `2` vertices, and attains equality in both the planar bound
$W(K_2) = (3|V(K_2)| - 4) / 2 = 1$ and the outerplanar bound $W(K_2) = |V(K_2)| - 1 = 1$. -/
theorem maxIntervalColors_top_fin_two_eq_planar_and_outerplanar_bounds :
    (⊤ : SimpleGraph (Fin 2)).IsOuterplanar ∧
      (⊤ : SimpleGraph (Fin 2)).IsTopologicallyPlanar ∧
      (⊤ : SimpleGraph (Fin 2)).IsIntervalColorable ∧
      (⊤ : SimpleGraph (Fin 2)).maxIntervalColors = (3 * Nat.card (Fin 2) - 4) / 2 ∧
      (⊤ : SimpleGraph (Fin 2)).maxIntervalColors = Nat.card (Fin 2) - 1 := by
  have hout : (⊤ : SimpleGraph (Fin 2)).IsOuterplanar :=
    isOuterplanar_of_card_le_three _ (by simp)
  refine ⟨hout, hout.isTopologicallyPlanar, isIntervalColorable_top_fin_two, ?_, ?_⟩
  · rw [maxIntervalColors_top_fin_two]
    simp
  · rw [maxIntervalColors_top_fin_two]
    simp

end Papers.arxiv_2303_11466
