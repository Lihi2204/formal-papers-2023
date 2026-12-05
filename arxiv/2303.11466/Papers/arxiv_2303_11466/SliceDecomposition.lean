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

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Mathlib.Data.Finset.Sort

/-!
# Preparatory Edge Bounds and Unique-Color Slice Decomposition

This module formalizes the preparatory planar/outerplanar edge-bound lemmas, the double-counting
bound on once-used colors, and the unique-color slice decomposition $G_i = (V(G_i), C_i)$ and
$G'_i = (V(G'_i), C'_i)$ of Arsen Hambardzumyan and Levon Muradyan, *On interval edge-colorings of
planar graphs*, `arXiv:2303.11466v1`.

## Main declarations

- `Papers.arxiv_2303_11466.ncard_edgeSet_add_six_le_of_isTopologicallyPlanar`,
  `Papers.arxiv_2303_11466.ncard_edgeSet_le_of_isTopologicallyPlanar_of_three_le`,
  `Papers.arxiv_2303_11466.ncard_edgeSet_add_five_le_of_isTopologicallyPlanar`,
  `Papers.arxiv_2303_11466.ncard_edgeSet_le_of_isTopologicallyPlanar_of_two_le`:
  Euler edge bounds `|E(G)| ≤ 3|V(G)| - 6` (`|V(G)| ≥ 3`) and `|E(G)| ≤ 3|V(G)| - 5`
  (`|V(G)| ≥ 2`) for finite topologically planar simple graphs.
- `Papers.arxiv_2303_11466.ncard_edgeSet_add_three_le_of_isOuterplanar`,
  `Papers.arxiv_2303_11466.ncard_edgeSet_le_of_isOuterplanar_of_two_le`:
  Euler edge bound `|E(G)| ≤ 2|V(G)| - 3` (`|V(G)| ≥ 2`) for finite outerplanar simple graphs.
- `Papers.arxiv_2303_11466.uniqueColorSet`, `Papers.arxiv_2303_11466.uniqueColorCount`,
  `Papers.arxiv_2303_11466.two_mul_le_ncard_edgeSet_add_uniqueColorCount`,
  `Papers.arxiv_2303_11466.le_ncard_edgeSet_add_uniqueColorCount_div_two`,
  `Papers.arxiv_2303_11466.two_mul_maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount`,
  `Papers.arxiv_2303_11466.maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount_div_two`:
  the set and count `k` of colors used exactly once in an interval coloring and the double-counting
  bound `2 t ≤ |E(G)| + k`.
- `Papers.arxiv_2303_11466.sliceBoundaryColor`, `Papers.arxiv_2303_11466.uniqueEdge`,
  `Papers.arxiv_2303_11466.prefixEdges`, `Papers.arxiv_2303_11466.sliceEdges`,
  `Papers.arxiv_2303_11466.prefixVerts`, `Papers.arxiv_2303_11466.sliceVerts`,
  `Papers.arxiv_2303_11466.prefixVerts_inter_sliceVerts_succ_eq_edgeVerts`,
  `Papers.arxiv_2303_11466.sliceVerts_inter_sliceVerts_succ_eq_edgeVerts`:
  the unique-color slice decomposition $G_i = (V(G_i), C_i)$ and $G'_i = (V(G'_i), C'_i)$ along
  the sorted once-used colors $1 = c_0 \le c_1 < c_2 < \cdots < c_k \le c_{k+1} = t$, together
  with the overlap identities $V(G_i) \cap V(G'_{i+1}) = V(G'_i) \cap V(G'_{i+1}) = \{u_i, v_i\}$
  and $C_i \cap C'_{i+1} = C'_i \cap C'_{i+1} = \{e_i\}$.

## Source correspondence

- Lemma 2.1 (, line 105):
  `ncard_edgeSet_add_six_le_of_isTopologicallyPlanar`,
  `ncard_edgeSet_le_of_isTopologicallyPlanar_of_three_le`,
  `ncard_edgeSet_add_five_le_of_isTopologicallyPlanar`,
  `ncard_edgeSet_le_of_isTopologicallyPlanar_of_two_le`.
- Lemma 2.2 (, line 108):
  `ncard_edgeSet_add_three_le_of_isOuterplanar`,
  `ncard_edgeSet_le_of_isOuterplanar_of_two_le`.
- Lemma 2.3 (, lines 113--124):
  `uniqueColorSet`, `uniqueColorCount`,
  `two_mul_le_ncard_edgeSet_add_uniqueColorCount`,
  `le_ncard_edgeSet_add_uniqueColorCount_div_two`,
  `two_mul_maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount`,
  `maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount_div_two`.
- Slice decomposition and overlap identities (Theorem 2.4 proof, lines 128--155):
  `sliceBoundaryColor`, `uniqueEdge`, `prefixEdges`, `sliceEdges`, `prefixVerts`, `sliceVerts`,
  `prefixVerts_inter_sliceVerts_succ_eq_edgeVerts`,
  `sliceVerts_inter_sliceVerts_succ_eq_edgeVerts`,
  `prefixEdges_inter_sliceEdges_succ_eq_singleton`,
  `sliceEdges_inter_sliceEdges_succ_eq_singleton`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11466

open SimpleGraph

variable {V : Type*}

/-! ### 1. Planar and outerplanar edge bounds (Lemmas 2.1 and 2.2) -/

/-- A simple graph on at most `1` vertex has `0` edges. -/
lemma ncard_edgeSet_eq_zero_of_card_le_one [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V ≤ 1) : G.edgeSet.ncard = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hsub : Subsingleton V :=
    Fintype.card_le_one_iff_subsingleton.mp (by rwa [← Nat.card_eq_fintype_card])
  have hempty : G.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    exact hadj.ne (Subsingleton.elim u v)
  simp [hempty]

/-- A simple graph on `2` vertices has at most `1` edge. -/
lemma ncard_edgeSet_le_one_of_card_eq_two [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V = 2) : G.edgeSet.ncard ≤ 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : (Finset.univ : Finset V).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hV
  obtain ⟨u, v, _, hpair⟩ := Finset.card_eq_two.mp hcard
  have hsub : G.edgeSet ⊆ ({s(u, v)} : Set (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have ha : a = u ∨ a = v := by
      have : a ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ a
      simpa using this
    have hb : b = u ∨ b = v := by
      have : b ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ b
      simpa using this
    have hab : a ≠ b := (G.mem_edgeSet.mp he).ne
    simp only [Set.mem_singleton_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

/-- Any finite simple graph with at least `2` edges has at least `3` vertices. -/
lemma three_le_card_of_two_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (hE : 2 ≤ G.edgeSet.ncard) : 3 ≤ Nat.card V := by
  by_contra hlt
  rcases (by omega : Nat.card V ≤ 1 ∨ Nat.card V = 2) with h1 | h2
  · have := ncard_edgeSet_eq_zero_of_card_le_one (G := G) h1
    omega
  · have := ncard_edgeSet_le_one_of_card_eq_two (G := G) h2
    omega

/-- A finite topologically planar graph of order `n ≥ 3` satisfies `|E(G)| + 6 ≤ 3|V(G)|`. -/
theorem ncard_edgeSet_add_six_le_of_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V :=
  hG.euler_edge_bounds.1 hV

/-- A finite topologically planar graph of order `n ≥ 3` has at most `3n - 6` edges. -/
theorem ncard_edgeSet_le_of_isTopologicallyPlanar_of_three_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard ≤ 3 * Nat.card V - 6 := by
  have h := ncard_edgeSet_add_six_le_of_isTopologicallyPlanar hG hV
  omega

/-- A finite topologically planar graph of order `n ≥ 2` satisfies `|E(G)| + 5 ≤ 3|V(G)|`. -/
theorem ncard_edgeSet_add_five_le_of_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 5 ≤ 3 * Nat.card V := by
  rcases (by omega : Nat.card V = 2 ∨ 3 ≤ Nat.card V) with h2 | h3
  · have hE := ncard_edgeSet_le_one_of_card_eq_two (G := G) h2
    omega
  · have hE := ncard_edgeSet_add_six_le_of_isTopologicallyPlanar hG h3
    omega

/-- A finite topologically planar graph of order `n ≥ 2` has at most `3n - 5` edges. -/
theorem ncard_edgeSet_le_of_isTopologicallyPlanar_of_two_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard ≤ 3 * Nat.card V - 5 := by
  have h := ncard_edgeSet_add_five_le_of_isTopologicallyPlanar hG hV
  omega

/-- A finite outerplanar graph of order `n ≥ 2` satisfies `|E(G)| + 3 ≤ 2|V(G)|`. -/
theorem ncard_edgeSet_add_three_le_of_isOuterplanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 3 ≤ 2 * Nat.card V :=
  hG.ncard_edgeSet_add_three_le hV

/-- A finite outerplanar graph of order `n ≥ 2` has at most `2n - 3` edges. -/
theorem ncard_edgeSet_le_of_isOuterplanar_of_two_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard ≤ 2 * Nat.card V - 3 := by
  have h := ncard_edgeSet_add_three_le_of_isOuterplanar hG hV
  omega

/-! ### 2. Once-used colors and the double-counting bound (Lemma 2.3) -/

/-- The set of colors that are used on exactly one edge of `G` under the edge labeling `C`. -/
def uniqueColorSet {V : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) : Set ℕ :=
  {c ∈ Set.range C | (C ⁻¹' {c}).ncard = 1}

/-- The number of colors that are used on exactly one edge of `G` under the edge labeling `C`. -/
noncomputable def uniqueColorCount {V : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) : ℕ :=
  (uniqueColorSet C).ncard

/-- Definitional expansion of `uniqueColorSet`. -/
lemma uniqueColorSet_def {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) :
    uniqueColorSet C = {c ∈ Set.range C | (C ⁻¹' {c}).ncard = 1} := rfl

/-- Definitional expansion of `uniqueColorCount`. -/
lemma uniqueColorCount_def {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) :
    uniqueColorCount C = (uniqueColorSet C).ncard := rfl

/-- Characterization of membership in `uniqueColorSet C`. -/
@[simp, grind =]
theorem mem_uniqueColorSet_iff {G : SimpleGraph V} {C : G.EdgeLabeling ℕ} {c : ℕ} :
    c ∈ uniqueColorSet C ↔ c ∈ Set.range C ∧ (C ⁻¹' {c}).ncard = 1 :=
  Iff.rfl

/-- Every once-used color belongs to `Set.range C`. -/
lemma uniqueColorSet_subset_range {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) :
    uniqueColorSet C ⊆ Set.range C :=
  fun _ hc ↦ hc.1

/-- On a graph with a finite vertex type, `uniqueColorSet C` is finite. -/
lemma finite_uniqueColorSet [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) :
    (uniqueColorSet C).Finite :=
  (Set.finite_range C).subset (uniqueColorSet_subset_range C)

/-- Post-composing an edge labeling with an injective color map `f` maps `uniqueColorSet C` to
`f '' uniqueColorSet C`. -/
theorem uniqueColorSet_compRight {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    uniqueColorSet (C.compRight f) = f '' uniqueColorSet C := by
  ext y
  constructor
  · rintro ⟨⟨e, rfl⟩, hcard⟩
    refine ⟨C e, ⟨⟨e, rfl⟩, ?_⟩, rfl⟩
    have hpre : C.compRight f ⁻¹' {f (C e)} = C ⁻¹' {C e} := by
      ext e'
      change f (C e') = f (C e) ↔ C e' = C e
      exact hf.eq_iff
    rwa [← hpre]
  · rintro ⟨c, ⟨⟨e, rfl⟩, hcard⟩, rfl⟩
    refine ⟨⟨e, rfl⟩, ?_⟩
    have hpre : C.compRight f ⁻¹' {f (C e)} = C ⁻¹' {C e} := by
      ext e'
      change f (C e') = f (C e) ↔ C e' = C e
      exact hf.eq_iff
    rwa [hpre]

/-- Post-composing an edge labeling with an injective color map preserves `uniqueColorCount`. -/
theorem uniqueColorCount_compRight {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    uniqueColorCount (C.compRight f) = uniqueColorCount C := by
  rw [uniqueColorCount_def, uniqueColorCount_def, uniqueColorSet_compRight C hf,
    Set.ncard_image_of_injective _ hf]

/-- Every color in the palette of an edge labeling that is not a once-used color is used on at
least two distinct edges. -/
lemma two_le_ncard_preimage_of_mem_range_of_notMem_uniqueColorSet [Finite V] {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} {c : ℕ} (hr : c ∈ Set.range C) (hnu : c ∉ uniqueColorSet C) :
    2 ≤ (C ⁻¹' {c}).ncard := by
  have hne : (C ⁻¹' {c}).Nonempty := by
    obtain ⟨e, rfl⟩ := hr
    exact ⟨e, rfl⟩
  have hpos : 0 < (C ⁻¹' {c}).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hne_one : (C ⁻¹' {c}).ncard ≠ 1 := fun h1 ↦ hnu ⟨hr, h1⟩
  omega

/-- If a finite graph `G` admits an interval `t`-coloring `C` with `k = uniqueColorCount C`
once-used colors, then `2 * t ≤ |E(G)| + k`. -/
theorem two_mul_le_ncard_edgeSet_add_uniqueColorCount [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    2 * t ≤ G.edgeSet.ncard + uniqueColorCount C := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
  let P : Finset ℕ := Finset.Ico c₁ (c₁ + t)
  let F : ℕ → Finset G.edgeSet := fun c ↦ Finset.univ.filter fun e : G.edgeSet ↦ C e = c
  let U : Finset ℕ := P.filter fun c ↦ c ∈ uniqueColorSet C
  have hF_card : ∀ c : ℕ, (F c).card = (C ⁻¹' {c}).ncard := by
    intro c
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hU_card : U.card = uniqueColorCount C := by
    rw [uniqueColorCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext c
    simp only [U, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, and_iff_right_iff_imp]
    intro hc
    have hmem : c ∈ Set.Ico c₁ (c₁ + t) := hc₁ ▸ hc.1
    exact hmem
  have hpt : ∀ c ∈ P, 2 ≤ (F c).card + (if c ∈ uniqueColorSet C then 1 else 0) := by
    intro c hcP
    have hcr : c ∈ Set.range C := by
      rw [hc₁]
      simpa [P] using hcP
    rw [hF_card c]
    split_ifs with hcu
    · rw [hcu.2]
    · have h2 := two_le_ncard_preimage_of_mem_range_of_notMem_uniqueColorSet hcr hcu
      omega
  have hsum_le : ∑ c ∈ P, 2 ≤
      ∑ c ∈ P, ((F c).card + (if c ∈ uniqueColorSet C then 1 else 0)) :=
    Finset.sum_le_sum hpt
  have hsum_lhs : ∑ c ∈ P, 2 = 2 * t := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    simp [P]
  have hsum_F : ∑ c ∈ P, (F c).card = G.edgeSet.ncard := by
    have hpart : ∑ c ∈ P, (F c).card = (Finset.univ : Finset G.edgeSet).card := by
      simp only [F]
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        refine ⟨C e, ?_, rfl⟩
        have hmem : C e ∈ Set.Ico c₁ (c₁ + t) := hc₁ ▸ Set.mem_range_self e
        simpa [P] using hmem
      · intro x _ y _ hxy
        exact Finset.disjoint_filter.mpr fun e _ hx hy ↦ hxy (hx.symm.trans hy)
    rw [hpart, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_U : ∑ c ∈ P, (if c ∈ uniqueColorSet C then 1 else 0) = uniqueColorCount C := by
    rw [← Finset.card_filter, hU_card]
  rw [hsum_lhs, Finset.sum_add_distrib, hsum_F, hsum_U] at hsum_le
  exact hsum_le

/-- Division form of the once-used color bound: for any interval `t`-coloring `C` of a finite
graph `G`, `t ≤ (|E(G)| + uniqueColorCount C) / 2`. -/
theorem le_ncard_edgeSet_add_uniqueColorCount_div_two [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    t ≤ (G.edgeSet.ncard + uniqueColorCount C) / 2 := by
  have h := two_mul_le_ncard_edgeSet_add_uniqueColorCount hC
  omega

/-- If `C` is an interval `W(G)`-coloring of a finite graph `G` with `k = uniqueColorCount C`
once-used colors, then `2 * W(G) ≤ |E(G)| + k`. -/
theorem two_mul_maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount [Finite V]
    {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    (hC : G.IsIntervalEdgeColoring G.maxIntervalColors C) :
    2 * G.maxIntervalColors ≤ G.edgeSet.ncard + uniqueColorCount C :=
  two_mul_le_ncard_edgeSet_add_uniqueColorCount hC

/-- If `C` is an interval `W(G)`-coloring of a finite graph `G` with `k = uniqueColorCount C`
once-used colors, then `W(G) ≤ (|E(G)| + k) / 2`. -/
theorem maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount_div_two [Finite V]
    {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    (hC : G.IsIntervalEdgeColoring G.maxIntervalColors C) :
    G.maxIntervalColors ≤ (G.edgeSet.ncard + uniqueColorCount C) / 2 :=
  le_ncard_edgeSet_add_uniqueColorCount_div_two hC

/-- Real-valued form of Lemma 2.3: if `C` is an interval `t`-coloring of a finite graph `G`
with `k = uniqueColorCount C` once-used colors, then `(t : ℝ) ≤ (|E(G)| + k) / 2`. -/
theorem real_le_ncard_edgeSet_add_uniqueColorCount_div_two [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    (t : ℝ) ≤ ((G.edgeSet.ncard : ℝ) + (uniqueColorCount C : ℝ)) / 2 := by
  have h : (2 * t : ℝ) ≤ (G.edgeSet.ncard + uniqueColorCount C : ℝ) := by
    exact_mod_cast two_mul_le_ncard_edgeSet_add_uniqueColorCount hC
  linarith

/-- Real-valued form of Lemma 2.3 for `W(G)`: if `C` is an interval `W(G)`-coloring of a finite
graph `G` with `k = uniqueColorCount C` once-used colors, then `(W(G) : ℝ) ≤ (|E(G)| + k) / 2`. -/
theorem maxIntervalColors_real_le_ncard_edgeSet_add_uniqueColorCount_div_two [Finite V]
    {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    (hC : G.IsIntervalEdgeColoring G.maxIntervalColors C) :
    (G.maxIntervalColors : ℝ) ≤ ((G.edgeSet.ncard : ℝ) + (uniqueColorCount C : ℝ)) / 2 :=
  real_le_ncard_edgeSet_add_uniqueColorCount_div_two hC

/-- Every finite graph admitting an interval `t`-coloring with `0 < t` has at least `2`
vertices. -/
theorem two_le_card_of_isIntervalEdgeColoring_of_pos [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 0 < t) {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    2 ≤ Nat.card V := by
  have hcol : G.IsIntervalColorable := ⟨t, ht, C, hC⟩
  have h1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr hcol.nontrivial
  omega

/-- Every finite interval-colorable graph has at least `2` vertices. -/
theorem two_le_card_of_isIntervalColorable [Finite V] {G : SimpleGraph V}
    (hcol : G.IsIntervalColorable) : 2 ≤ Nat.card V := by
  have h1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr hcol.nontrivial
  omega

/-! ### 3. Unique-color slice decomposition $G_i$ and $G'_i$ -/

/-- The `Finset ℕ` of colors used on exactly one edge of `G` under `C`. -/
noncomputable def uniqueColorFinset [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) :
    Finset ℕ :=
  (finite_uniqueColorSet C).toFinset

@[simp]
lemma mem_uniqueColorFinset_iff [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ} {c : ℕ} :
    c ∈ uniqueColorFinset C ↔ c ∈ uniqueColorSet C :=
  Set.Finite.mem_toFinset _

@[simp]
lemma card_uniqueColorFinset [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) :
    (uniqueColorFinset C).card = uniqueColorCount C := by
  rw [uniqueColorCount_def, uniqueColorFinset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- The boundary colors $c_0, c_1, \ldots, c_{k+1}$ of the slice decomposition for a `t`-coloring
`C`, where $c_0 = 1$, $c_1 < c_2 < \cdots < c_k$ are the elements of `uniqueColorFinset C` in
strictly increasing order (`k = uniqueColorCount C`), and $c_i = t$ for $i \ge k + 1$. -/
noncomputable def sliceBoundaryColor [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 1
  else if h : i - 1 < (uniqueColorFinset C).card then
    (uniqueColorFinset C).orderEmbOfFin rfl ⟨i - 1, h⟩
  else t

/-- Definitional expansion of `sliceBoundaryColor`. -/
lemma sliceBoundaryColor_def [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    sliceBoundaryColor C t i =
      if i = 0 then 1
      else if h : i - 1 < (uniqueColorFinset C).card then
        (uniqueColorFinset C).orderEmbOfFin rfl ⟨i - 1, h⟩
      else t :=
  rfl

@[simp]
lemma sliceBoundaryColor_zero [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) :
    sliceBoundaryColor C t 0 = 1 :=
  rfl

lemma sliceBoundaryColor_eq_orderEmbOfFin [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    sliceBoundaryColor C t i =
      (uniqueColorFinset C).orderEmbOfFin rfl
        ⟨i - 1, by rw [card_uniqueColorFinset]; omega⟩ := by
  rw [sliceBoundaryColor_def]
  split_ifs with h0 hlt
  · omega
  · rfl
  · rw [card_uniqueColorFinset] at hlt
    omega

@[simp]
lemma sliceBoundaryColor_last [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) :
    sliceBoundaryColor C t (uniqueColorCount C + 1) = t := by
  simp [sliceBoundaryColor_def]

/-- For `1 ≤ i ≤ uniqueColorCount C`, `sliceBoundaryColor C t i` belongs to `uniqueColorSet C`. -/
theorem sliceBoundaryColor_mem_uniqueColorSet [Finite V] {G : SimpleGraph V}
    (C : G.EdgeLabeling ℕ) (t : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    sliceBoundaryColor C t i ∈ uniqueColorSet C := by
  rw [sliceBoundaryColor_eq_orderEmbOfFin C t hi1 hik, ← mem_uniqueColorFinset_iff]
  exact Finset.orderEmbOfFin_mem (uniqueColorFinset C) rfl _

/-- Every once-used color `c ∈ uniqueColorSet C` equals `sliceBoundaryColor C t i` for some
`1 ≤ i ≤ uniqueColorCount C`. -/
theorem exists_sliceBoundaryColor_eq_of_mem_uniqueColorSet [Finite V] {G : SimpleGraph V}
    (C : G.EdgeLabeling ℕ) (t : ℕ) {c : ℕ} (hc : c ∈ uniqueColorSet C) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ uniqueColorCount C ∧ sliceBoundaryColor C t i = c := by
  have hcF : c ∈ Set.range ((uniqueColorFinset C).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe, mem_uniqueColorFinset_iff]
    exact hc
  obtain ⟨⟨j, hj⟩, rfl⟩ := hcF
  have hj' : j < uniqueColorCount C := by
    rwa [← card_uniqueColorFinset]
  refine ⟨j + 1, by omega, by omega, ?_⟩
  rw [sliceBoundaryColor_eq_orderEmbOfFin C t (by omega) (by omega)]
  rfl

/-- The interior boundary colors `c_1 < c_2 < ... < c_k` are strictly increasing. -/
theorem sliceBoundaryColor_strictMono_on [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t : ℕ) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ uniqueColorCount C) :
    sliceBoundaryColor C t i < sliceBoundaryColor C t j := by
  rw [sliceBoundaryColor_eq_orderEmbOfFin C t hi1 (by omega),
    sliceBoundaryColor_eq_orderEmbOfFin C t (by omega) hjk]
  exact ((uniqueColorFinset C).orderEmbOfFin rfl).strictMono (by
    change i - 1 < j - 1
    omega)

/-- Under a normalized interval `t`-coloring, every interior boundary color `c_i` (`1 ≤ i ≤ k`)
lies in `Set.Icc 1 t`. -/
lemma sliceBoundaryColor_mem_Icc [Finite V] {G : SimpleGraph V} {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ} (hi1 : 1 ≤ i)
    (hik : i ≤ uniqueColorCount C) :
    sliceBoundaryColor C t i ∈ Set.Icc 1 t := by
  rw [← hC.range_eq_Icc]
  exact (sliceBoundaryColor_mem_uniqueColorSet C t hi1 hik).1

/-- Under a normalized interval `t`-coloring with `1 ≤ uniqueColorCount C`,
`sliceBoundaryColor C t (i - 1) ≤ sliceBoundaryColor C t i` for all
`1 ≤ i ≤ uniqueColorCount C + 1`. -/
theorem sliceBoundaryColor_pred_le [Finite V] {G : SimpleGraph V} {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ} (hi1 : 1 ≤ i)
    (hik1 : i ≤ uniqueColorCount C + 1) (hk : 1 ≤ uniqueColorCount C) :
    sliceBoundaryColor C t (i - 1) ≤ sliceBoundaryColor C t i := by
  by_cases hi_eq_one : i = 1
  · subst hi_eq_one
    rw [Nat.sub_self, sliceBoundaryColor_zero]
    exact (sliceBoundaryColor_mem_Icc hC le_rfl hk).1
  · by_cases hi_le_k : i ≤ uniqueColorCount C
    · exact (sliceBoundaryColor_strictMono_on C t (by omega) (by omega) hi_le_k).le
    · have hi_last : i = uniqueColorCount C + 1 := by omega
      subst hi_last
      rw [Nat.add_sub_cancel, sliceBoundaryColor_last]
      exact (sliceBoundaryColor_mem_Icc hC hk le_rfl).2

/-- For `1 ≤ i ≤ uniqueColorCount C`, `uniqueEdge C t i hi1 hik` is the unique edge `e_i` of `G`
having color `c_i = sliceBoundaryColor C t i`. -/
noncomputable def uniqueEdge [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ)
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) : G.edgeSet :=
  (Set.ncard_eq_one.mp (sliceBoundaryColor_mem_uniqueColorSet C t hi1 hik).2).choose

/-- The fiber of `C` over `sliceBoundaryColor C t i` (`1 ≤ i ≤ k`) is the singleton
`{uniqueEdge C t i hi1 hik}`. -/
theorem preimage_sliceBoundaryColor_eq_singleton [Finite V] {G : SimpleGraph V}
    (C : G.EdgeLabeling ℕ) (t : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    C ⁻¹' {sliceBoundaryColor C t i} = {uniqueEdge C t i hi1 hik} :=
  (Set.ncard_eq_one.mp (sliceBoundaryColor_mem_uniqueColorSet C t hi1 hik).2).choose_spec

/-- An edge `e` receives color `sliceBoundaryColor C t i` (`1 ≤ i ≤ k`) if and only if
`e = uniqueEdge C t i hi1 hik`. -/
theorem apply_eq_sliceBoundaryColor_iff [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) {e : G.edgeSet} :
    C e = sliceBoundaryColor C t i ↔ e = uniqueEdge C t i hi1 hik :=
  Set.ext_iff.mp (preimage_sliceBoundaryColor_eq_singleton C t hi1 hik) e

theorem apply_uniqueEdge [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    C (uniqueEdge C t i hi1 hik) = sliceBoundaryColor C t i :=
  (apply_eq_sliceBoundaryColor_iff C t hi1 hik).mpr rfl

/-- Distinct indices `1 ≤ i < j ≤ uniqueColorCount C` yield distinct unique-color edges
`e_i ≠ e_j`. -/
theorem uniqueEdge_ne_of_lt [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ uniqueColorCount C) :
    uniqueEdge C t i hi1 (by omega) ≠ uniqueEdge C t j (by omega) hjk := by
  intro heq
  have hcol : C (uniqueEdge C t i hi1 (by omega)) = C (uniqueEdge C t j (by omega) hjk) :=
    congrArg C heq
  rw [apply_uniqueEdge C t hi1 (by omega), apply_uniqueEdge C t (by omega) hjk] at hcol
  exact (sliceBoundaryColor_strictMono_on C t hi1 hij hjk).ne hcol

/-- The two-element set `{u, v}` of endpoints of an edge `e : G.edgeSet`. -/
def edgeVerts {G : SimpleGraph V} (e : G.edgeSet) : Set V :=
  {w : V | w ∈ e.1}

lemma edgeVerts_def {G : SimpleGraph V} (e : G.edgeSet) :
    edgeVerts e = {w : V | w ∈ e.1} := rfl

@[simp, grind =]
lemma mem_edgeVerts_iff {G : SimpleGraph V} {e : G.edgeSet} {w : V} :
    w ∈ edgeVerts e ↔ w ∈ e.1 := Iff.rfl

/-- Every edge of a simple graph has exactly `2` incident endpoints. -/
@[simp]
lemma ncard_edgeVerts {G : SimpleGraph V} (e : G.edgeSet) : (edgeVerts e).ncard = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (G.mem_edgeSet.mp he).ne
  have hset : edgeVerts ⟨s(u, v), he⟩ = ({u, v} : Set V) := by
    ext w
    simp [edgeVerts_def]
  rw [hset, Set.ncard_pair huv]

/-- The prefix edge set $C_i = \{e \in E(G) \mid C(e) \le c_i\}$ of all edges with color at most
`sliceBoundaryColor C t i`. -/
def prefixEdges [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) (i : ℕ) :
    Set G.edgeSet :=
  {e : G.edgeSet | C e ≤ sliceBoundaryColor C t i}

/-- The slice edge set $C'_i = \{e \in E(G) \mid c_{i-1} \le C(e) \le c_i\}$ of all edges with
color between `sliceBoundaryColor C t (i - 1)` and `sliceBoundaryColor C t i`. -/
def sliceEdges [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) (i : ℕ) :
    Set G.edgeSet :=
  {e : G.edgeSet | sliceBoundaryColor C t (i - 1) ≤ C e ∧ C e ≤ sliceBoundaryColor C t i}

/-- The vertex set $V(G_i)$ of all vertices incident to at least one edge in $C_i$. -/
def prefixVerts [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) (i : ℕ) :
    Set V :=
  {v : V | ∃ e ∈ prefixEdges C t i, v ∈ e.1}

/-- The vertex set $V(G'_i)$ of all vertices incident to at least one edge in $C'_i$. -/
def sliceVerts [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t : ℕ) (i : ℕ) :
    Set V :=
  {v : V | ∃ e ∈ sliceEdges C t i, v ∈ e.1}

lemma prefixEdges_def [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    prefixEdges C t i = {e : G.edgeSet | C e ≤ sliceBoundaryColor C t i} := rfl

lemma sliceEdges_def [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    sliceEdges C t i =
      {e : G.edgeSet | sliceBoundaryColor C t (i - 1) ≤ C e ∧ C e ≤ sliceBoundaryColor C t i} :=
  rfl

lemma prefixVerts_def [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    prefixVerts C t i = {v : V | ∃ e ∈ prefixEdges C t i, v ∈ e.1} := rfl

lemma sliceVerts_def [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (t i : ℕ) :
    sliceVerts C t i = {v : V | ∃ e ∈ sliceEdges C t i, v ∈ e.1} := rfl

@[simp, grind =]
lemma mem_prefixEdges_iff [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ} {t i : ℕ}
    {e : G.edgeSet} :
    e ∈ prefixEdges C t i ↔ C e ≤ sliceBoundaryColor C t i := Iff.rfl

@[simp, grind =]
lemma mem_sliceEdges_iff [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ} {t i : ℕ}
    {e : G.edgeSet} :
    e ∈ sliceEdges C t i ↔
      sliceBoundaryColor C t (i - 1) ≤ C e ∧ C e ≤ sliceBoundaryColor C t i := Iff.rfl

@[simp, grind =]
lemma mem_prefixVerts_iff [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ} {t i : ℕ}
    {v : V} :
    v ∈ prefixVerts C t i ↔ ∃ e ∈ prefixEdges C t i, v ∈ e.1 := Iff.rfl

@[simp, grind =]
lemma mem_sliceVerts_iff [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ} {t i : ℕ}
    {v : V} :
    v ∈ sliceVerts C t i ↔ ∃ e ∈ sliceEdges C t i, v ∈ e.1 := Iff.rfl

/-- Every slice edge set $C'_i$ is contained in the corresponding prefix edge set $C_i$. -/
lemma sliceEdges_subset_prefixEdges [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t i : ℕ) : sliceEdges C t i ⊆ prefixEdges C t i :=
  fun _ he ↦ he.2

/-- Every slice vertex set $V(G'_i)$ is contained in the corresponding prefix vertex set
$V(G_i)$. -/
lemma sliceVerts_subset_prefixVerts [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t i : ℕ) : sliceVerts C t i ⊆ prefixVerts C t i :=
  fun _ ⟨e, he, hv⟩ ↦ ⟨e, sliceEdges_subset_prefixEdges C t i he, hv⟩

/-- If `e ∈ sliceEdges C t i`, both endpoints of `e` lie in `sliceVerts C t i`. -/
lemma edgeVerts_subset_sliceVerts_of_mem [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    {t i : ℕ} {e : G.edgeSet} (he : e ∈ sliceEdges C t i) :
    edgeVerts e ⊆ sliceVerts C t i :=
  fun _ hw ↦ ⟨e, he, hw⟩

/-- If `e ∈ prefixEdges C t i`, both endpoints of `e` lie in `prefixVerts C t i`. -/
lemma edgeVerts_subset_prefixVerts_of_mem [Finite V] {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    {t i : ℕ} {e : G.edgeSet} (he : e ∈ prefixEdges C t i) :
    edgeVerts e ⊆ prefixVerts C t i :=
  fun _ hw ↦ ⟨e, he, hw⟩

/-- Under a normalized interval `t`-coloring, the first slice edge set $C'_1$ coincides with the
first prefix edge set $C_1$. -/
theorem sliceEdges_one_eq_prefixEdges_one [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    sliceEdges C t 1 = prefixEdges C t 1 := by
  ext e
  simp only [mem_sliceEdges_iff, mem_prefixEdges_iff, Nat.sub_self, sliceBoundaryColor_zero,
    and_iff_right_iff_imp]
  intro _
  exact hC.one_le_apply e

/-- Under a normalized interval `t`-coloring, $V(G'_1) = V(G_1)$. -/
theorem sliceVerts_one_eq_prefixVerts_one [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    sliceVerts C t 1 = prefixVerts C t 1 := by
  simp only [sliceVerts_def, prefixVerts_def, sliceEdges_one_eq_prefixEdges_one hC]

/-- Under a normalized interval `t`-coloring, the final prefix edge set $C_{k+1}$ is the entire
edge set `Set.univ` of `G`. -/
theorem prefixEdges_last_eq_univ [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    prefixEdges C t (uniqueColorCount C + 1) = Set.univ := by
  ext e
  simp only [mem_prefixEdges_iff, sliceBoundaryColor_last, Set.mem_univ, iff_true]
  exact hC.apply_le e

/-- For `1 ≤ i ≤ uniqueColorCount C` (with `1 ≤ uniqueColorCount C`), `e_i` belongs to $C'_i$. -/
theorem uniqueEdge_mem_sliceEdges_self [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    uniqueEdge C t i hi1 hik ∈ sliceEdges C t i := by
  rw [mem_sliceEdges_iff, apply_uniqueEdge C t hi1 hik]
  exact ⟨sliceBoundaryColor_pred_le hC hi1 (by omega) (by omega), le_rfl⟩

/-- For `1 ≤ i ≤ uniqueColorCount C`, `e_i` belongs to $C'_{i+1}$. -/
theorem uniqueEdge_mem_sliceEdges_succ [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    uniqueEdge C t i hi1 hik ∈ sliceEdges C t (i + 1) := by
  rw [mem_sliceEdges_iff, apply_uniqueEdge C t hi1 hik, Nat.add_sub_cancel]
  exact ⟨le_rfl, sliceBoundaryColor_pred_le (i := i + 1) hC (by omega) (by omega) (by omega)⟩

/-- For `1 ≤ i ≤ uniqueColorCount C`, `e_i` belongs to $C_i$. -/
theorem uniqueEdge_mem_prefixEdges_self [Finite V] {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (t : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    uniqueEdge C t i hi1 hik ∈ prefixEdges C t i := by
  rw [mem_prefixEdges_iff, apply_uniqueEdge C t hi1 hik]

/-- For `1 ≤ i ≤ uniqueColorCount C`, $C_i \cup C'_{i+1} = C_{i+1}$. -/
theorem prefixEdges_union_sliceEdges_succ [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    prefixEdges C t i ∪ sliceEdges C t (i + 1) = prefixEdges C t (i + 1) := by
  have hle := sliceBoundaryColor_pred_le (i := i + 1) hC (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hle
  ext e
  simp only [Set.mem_union, mem_prefixEdges_iff, mem_sliceEdges_iff, Nat.add_sub_cancel]
  omega

/-- For `1 ≤ i ≤ uniqueColorCount C`, $C_i \subseteq C_{i+1}$. -/
theorem prefixEdges_subset_prefixEdges_succ [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    prefixEdges C t i ⊆ prefixEdges C t (i + 1) := by
  rw [← prefixEdges_union_sliceEdges_succ hC hi1 hik]
  exact Set.subset_union_left

/-- For `1 ≤ i ≤ uniqueColorCount C`, $V(G_i) \cup V(G'_{i+1}) = V(G_{i+1})$. -/
theorem prefixVerts_union_sliceVerts_succ [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    prefixVerts C t i ∪ sliceVerts C t (i + 1) = prefixVerts C t (i + 1) := by
  ext v
  simp only [Set.mem_union, mem_prefixVerts_iff, mem_sliceVerts_iff,
    ← prefixEdges_union_sliceEdges_succ hC hi1 hik]
  aesop

/-- For `1 ≤ i ≤ uniqueColorCount C`, $V(G_i) \subseteq V(G_{i+1})$. -/
theorem prefixVerts_subset_prefixVerts_succ [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    prefixVerts C t i ⊆ prefixVerts C t (i + 1) := by
  rw [← prefixVerts_union_sliceVerts_succ hC hi1 hik]
  exact Set.subset_union_left

/-- **Vertex overlap identity ($V(G_i) \cap V(G'_{i+1}) = \{u_i, v_i\}$).**
By the interval property (`OrdConnected`) of `C.incidentColorSet w` at any vertex
`w ∈ V(G_i) ∩ V(G'_{i+1})` and the uniqueness of the edge `e_i` of color `c_i`, `w` must be one of
the two endpoints of `e_i`. -/
theorem prefixVerts_inter_sliceVerts_succ_eq_edgeVerts [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    prefixVerts C t i ∩ sliceVerts C t (i + 1) = edgeVerts (uniqueEdge C t i hi1 hik) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro w ⟨⟨e₁, he₁, hw₁⟩, ⟨e₂, he₂, hw₂⟩⟩
    rcases e₁ with ⟨e₁, hG₁⟩
    rcases e₂ with ⟨e₂, hG₂⟩
    obtain ⟨u₁, rfl⟩ := Sym2.mem_iff_exists.mp hw₁
    obtain ⟨u₂, rfl⟩ := Sym2.mem_iff_exists.mp hw₂
    have hc₁_mem : C ⟨s(w, u₁), hG₁⟩ ∈ C.incidentColorSet w :=
      C.mem_incidentColorSet_of_adj hG₁
    have hc₂_mem : C ⟨s(w, u₂), hG₂⟩ ∈ C.incidentColorSet w :=
      C.mem_incidentColorSet_of_adj hG₂
    have hc₁_le : C ⟨s(w, u₁), hG₁⟩ ≤ sliceBoundaryColor C t i := he₁
    have hc₂_ge : sliceBoundaryColor C t i ≤ C ⟨s(w, u₂), hG₂⟩ := by
      have h := he₂.1
      rwa [Nat.add_sub_cancel] at h
    have hci_mem : sliceBoundaryColor C t i ∈ C.incidentColorSet w :=
      (hC.isIntervalEdgeColoring.ordConnected_incidentColorSet w).out
        hc₁_mem hc₂_mem ⟨hc₁_le, hc₂_ge⟩
    obtain ⟨u, hu, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hci_mem
    rw [EdgeLabeling.get_eq] at hcol
    have heq : (⟨s(w, u), hu⟩ : G.edgeSet) = uniqueEdge C t i hi1 hik :=
      (apply_eq_sliceBoundaryColor_iff C t hi1 hik).mp hcol
    rw [mem_edgeVerts_iff, ← heq]
    exact Sym2.mem_mk_left w u
  · exact Set.subset_inter
      (edgeVerts_subset_prefixVerts_of_mem (uniqueEdge_mem_prefixEdges_self C t hi1 hik))
      (edgeVerts_subset_sliceVerts_of_mem (uniqueEdge_mem_sliceEdges_succ hC hi1 hik))

/-- **Consecutive slice vertex overlap ($V(G'_i) \cap V(G'_{i+1}) = \{u_i, v_i\}$).** -/
theorem sliceVerts_inter_sliceVerts_succ_eq_edgeVerts [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    sliceVerts C t i ∩ sliceVerts C t (i + 1) = edgeVerts (uniqueEdge C t i hi1 hik) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (Set.inter_subset_inter_left _ (sliceVerts_subset_prefixVerts C t i)).trans
      (prefixVerts_inter_sliceVerts_succ_eq_edgeVerts hC hi1 hik).subset
  · exact Set.subset_inter
      (edgeVerts_subset_sliceVerts_of_mem (uniqueEdge_mem_sliceEdges_self hC hi1 hik))
      (edgeVerts_subset_sliceVerts_of_mem (uniqueEdge_mem_sliceEdges_succ hC hi1 hik))

/-- **Edge overlap identity ($C_i \cap C'_{i+1} = \{e_i\}$).** -/
theorem prefixEdges_inter_sliceEdges_succ_eq_singleton [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    prefixEdges C t i ∩ sliceEdges C t (i + 1) = {uniqueEdge C t i hi1 hik} := by
  ext e
  simp only [Set.mem_inter_iff, mem_prefixEdges_iff, mem_sliceEdges_iff, Nat.add_sub_cancel,
    Set.mem_singleton_iff, ← apply_eq_sliceBoundaryColor_iff C t hi1 hik]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge, ?_⟩⟩
  rw [h]
  exact sliceBoundaryColor_pred_le (i := i + 1) hC (by omega) (by omega) (by omega)

/-- **Consecutive slice edge overlap ($C'_i \cap C'_{i+1} = \{e_i\}$).** -/
theorem sliceEdges_inter_sliceEdges_succ_eq_singleton [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ uniqueColorCount C) :
    sliceEdges C t i ∩ sliceEdges C t (i + 1) = {uniqueEdge C t i hi1 hik} := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (Set.inter_subset_inter_left _ (sliceEdges_subset_prefixEdges C t i)).trans
      (prefixEdges_inter_sliceEdges_succ_eq_singleton hC hi1 hik).subset
  · rintro _ rfl
    exact ⟨uniqueEdge_mem_sliceEdges_self hC hi1 hik, uniqueEdge_mem_sliceEdges_succ hC hi1 hik⟩

end Papers.arxiv_2303_11466
