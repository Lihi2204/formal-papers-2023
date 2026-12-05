module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Bounds on Maximum Weight Directed Cut", arXiv:2304.10202,
   https://arxiv.org/abs/2304.10202, DOI: https://doi.org/10.1137/23m1567394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2304_10202.Defs

/-!
# Basic Bounds on Maximum Weight Directed Cuts (`arXiv:2304.10202`, Section 2.1)

This module formalizes the cut-imbalance identities and general lower and upper bounds on
$\mathrm{mac}(D)$ from Section 1 and Section 2.1 of Jiangdong Ai, Stefanie Gerke, Gregory Gutin,
Anders Yeo, and Yacong Zhou, *Bounds on Maximum Weight Directed Cut* (`arXiv:2304.10202`):
imbalance cut decompositions, minimum nontrivial dicut and underlying undirected cut comparisons,
balanced color-class random bipartition bounds, balanced positive weights on strongly connected
digraphs, bounded-semidegree $2k$-degeneracy and regular-tournament tightness, the
Gallai-Hasse-Roy-Vitaver theorem with path-order lower bounds, and the induced-independent
bipartite subdigraph class $\mathcal{B}(D)$ with its arc-matching corollary.

## Main declarations

- `Papers.arxiv_2304_10202.sum_imbalance_eq_dicutWeight_sub`,
  `Papers.arxiv_2304_10202.sum_imbalance_le_mac`, `Papers.arxiv_2304_10202.rPlus_le_mac`
- `Papers.arxiv_2304_10202.rPlus_add_minDicutWeight_le_mac`,
  `Papers.arxiv_2304_10202.mac_bounds_underlying`,
  `Papers.arxiv_2304_10202.mac_bounds_underlying_refined`,
  `Papers.arxiv_2304_10202.mac_ge_of_colorable_even`,
  `Papers.arxiv_2304_10202.mac_ge_of_colorable_odd`,
  `Papers.arxiv_2304_10202.mac_ge_of_chromaticNumber_even`,
  `Papers.arxiv_2304_10202.mac_ge_of_chromaticNumber_odd`,
  `Papers.arxiv_2304_10202.exists_balanced_pos_weight_of_isStronglyConnected`
- `Papers.arxiv_2304_10202.isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le`,
  `Papers.arxiv_2304_10202.isSubgraphDegenerate_toSimpleGraphInclusive_of_inDegree_le`,
  `Papers.arxiv_2304_10202.mac_ge_of_maxSemidegree_le`,
- `Papers.arxiv_2304_10202.regularTournament`,
  `Papers.arxiv_2304_10202.mac_regularTournament_one`
- `Papers.arxiv_2304_10202.colorable_toSimpleGraphInclusive_maxPathOrder`,
  `Papers.arxiv_2304_10202.exists_isDirectedPath_chromaticNumber`,
  `Papers.arxiv_2304_10202.mac_ge_of_maxPathOrder_odd`,
  `Papers.arxiv_2304_10202.mac_ge_of_maxPathOrder_even`,
  `Papers.arxiv_2304_10202.mac_ge_of_maxPathOrder`,
  `Papers.arxiv_2304_10202.maxPathOrder_regularTournament`,
  `Papers.arxiv_2304_10202.mac_regularTournament_one_eq_maxPathOrder_bound`
- `Papers.arxiv_2304_10202.InBipartiteIndepClass`,
  `Papers.arxiv_2304_10202.mac_ge_of_inBipartiteIndepClass`,
  `Papers.arxiv_2304_10202.IsArcMatching`, `Papers.arxiv_2304_10202.mac_ge_of_isArcMatching`

## Source correspondence

- `main.tex` (`arXiv:2304.10202`):
  - ,  (lines 77–82): `sum_imbalance_eq_dicutWeight_sub`,
    `sum_imbalance_le_mac`, `rPlus_le_mac`.
  -  and remark (lines 236–276): `rPlus_add_le_mac_of_forall_nontrivial_dicut`,
    `rPlus_add_minDicutWeight_le_mac`, `macGraph_div_two_le_mac`,
    `mac_le_macGraph_add_rPlus_div_two`, `mac_bounds_underlying`,
    `macGraph_div_two_add_rPlus_div_two_le_mac`, `mac_bounds_underlying_refined`,
    `mac_ge_of_colorable_even`, `mac_ge_of_colorable_odd`, `mac_ge_of_chromaticNumber_even`,
    `mac_ge_of_chromaticNumber_odd`, `exists_balanced_pos_weight_of_isStronglyConnected`,
    `exists_balanced_inWeightClassOmega_of_isStronglyConnected`.
  -  and $T_k$ tightness (lines 278–291):
    `isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le`,
    `isSubgraphDegenerate_toSimpleGraphInclusive_of_inDegree_le`,
    `mac_ge_of_outDegree_or_inDegree_le`, `mac_ge_of_maxSemidegree_le`, `regularTournament`,
    `isTournament_regularTournament`, `outDegree_regularTournament`,
    `inDegree_regularTournament`, `mac_regularTournament_one`.
  - , , and $T_k$ tightness (lines 296–303):
    `colorable_toSimpleGraphInclusive_maxPathOrder`,
    `chromaticNumber_toSimpleGraphInclusive_le_maxPathOrder`,
    `exists_isDirectedPath_chromaticNumber`, `mac_ge_of_maxPathOrder_odd`,
    `mac_ge_of_maxPathOrder_even`, `mac_ge_of_maxPathOrder`, `maxPathOrder_regularTournament`,
    `mac_regularTournament_one_eq_maxPathOrder_bound`.
  - ,  (lines 305–321):
    `InBipartiteIndepClass`, `mac_ge_of_inBipartiteIndepClass`, `IsArcMatching`,
    `IsArcMatching.inBipartiteIndepClass`, `mac_ge_of_isArcMatching`.

## Formalization Notes

In (a), the minimum weight of a directed cut is taken over nontrivial cuts
$(X, V \setminus X)$ with $\emptyset \subsetneq X \subsetneq V$ (`[Nontrivial V]`), and the proof
splits on $r^+(D) = 0$ versus $r^+(D) > 0$.
-/

public section

open Finset

namespace Papers.arxiv_2304_10202

/-! ### Section 1: Imbalance Cut Identity and Positive-Imbalance Bound -/

section ImbalanceBounds
variable {V : Type*}

private lemma sum_dicutWeight_compl_eq {ι : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V → V → ℝ) (I : Finset ι) (cutSet : ι → Finset V) :
    ∑ i ∈ I, dicutWeight D w (cutSet i) (cutSet i)ᶜ = ∑ u : V, ∑ v : V,
      (#(I.filter fun i ↦ u ∈ cutSet i ∧ v ∉ cutSet i) : ℝ) * (if D.Adj u v then w u v else 0) := by
  have hsingle : ∀ X : Finset V, dicutWeight D w X Xᶜ =
      ∑ u : V, ∑ v : V, if u ∈ X ∧ v ∉ X then (if D.Adj u v then w u v else 0) else 0 := fun X ↦ by
    have h1 : ∑ u ∈ X, ∑ v ∈ Xᶜ, (if D.Adj u v then w u v else 0) =
        ∑ u ∈ X, ∑ v : V, if v ∉ X then (if D.Adj u v then w u v else 0) else 0 :=
      sum_congr rfl fun u _ ↦ by
        have hXc : Xᶜ = univ.filter (· ∉ X) := by ext x; simp
        rw [hXc, sum_filter]
    have hX : X = univ.filter (· ∈ X) := by ext x; simp
    rw [dicutWeight_eq_sum, h1, hX, sum_filter]
    exact sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ X <;> simp [hu]
  simp_rw [hsingle]; rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]; exact sum_congr rfl fun v _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The sum of vertex imbalances over $X$ equals $w_D(X, V \setminus X) - w_D(V \setminus X, X)$. -/
theorem sum_imbalance_eq_dicutWeight_sub [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V → V → ℝ) (X : Finset V) :
    ∑ x ∈ X, imbalance D w x = dicutWeight D w X Xᶜ - dicutWeight D w Xᶜ X := by
  classical
  have hout : ∑ x ∈ X, outWeight D w x = dicutWeight D w X univ := by
    simp only [outWeight_eq_sum, dicutWeight_eq_sum]
  have hin : ∑ x ∈ X, inWeight D w x = dicutWeight D w univ X := by
    simp only [inWeight_eq_sum, dicutWeight_eq_sum]; exact sum_comm
  have h1 : dicutWeight D w X univ = dicutWeight D w X X + dicutWeight D w X Xᶜ := by
    rw [← union_compl X, dicutWeight_union_right D w X disjoint_compl_right]
  have h2 : dicutWeight D w univ X = dicutWeight D w X X + dicutWeight D w Xᶜ X := by
    rw [← union_compl X, dicutWeight_union_left D w disjoint_compl_right X]
  simp only [imbalance_def, sum_sub_distrib, hout, hin, h1, h2]; ring

/-- For nonnegative arc weights, $\sum_{x \in X} r(x) \le \mathrm{mac}(D)$ for any $X \subseteq V$.
-/
theorem sum_imbalance_le_mac [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) (X : Finset V) :
    ∑ x ∈ X, imbalance D w x ≤ mac D w := by
  classical
  linarith [sum_imbalance_eq_dicutWeight_sub D w X, dicutWeight_nonneg hw Xᶜ X,
    dicutWeight_compl_le_mac D w X]

/-- For nonnegative arc weights, $r^+(D) \le \mathrm{mac}(D)$. -/
theorem rPlus_le_mac [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) : rPlus D w ≤ mac D w := by
  rw [rPlus_eq_sum_filter_pos]; exact sum_imbalance_le_mac hw _

end ImbalanceBounds

/-! ### Section 2: Minimum Dicuts, Underlying Cuts, Coloring Engine, and Strong Digraphs -/

section BasicBounds
variable {V : Type*}

/-- If every nontrivial directed cut $(X, V \setminus X)$ of a finite digraph on at least two
vertices has weight at least $k$, then $r^+(D) + k \le \mathrm{mac}(D)$. -/
theorem rPlus_add_le_mac_of_forall_nontrivial_dicut [Fintype V] [Nontrivial V] [DecidableEq V]
    (D : Digraph V) (w : V → V → ℝ) {k : ℝ}
    (hk : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → k ≤ dicutWeight D w X Xᶜ) :
    rPlus D w + k ≤ mac D w := by
  rcases (rPlus_nonneg D w).eq_or_lt with hzero | hpos
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    linarith [hk {x} (singleton_nonempty x) ⟨y, by simp [hxy.symm]⟩,
      dicutWeight_compl_le_mac D w {x}]
  · let X : Finset V := univ.filter fun x ↦ 0 < imbalance D w x
    have hrX : rPlus D w = ∑ x ∈ X, imbalance D w x := rPlus_eq_sum_filter_pos D w
    have hX : X.Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sum_empty] at hrX; linarith
    have hXc : Xᶜ.Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      have htot := sum_imbalance_eq_zero D w
      rw [← union_compl X, sum_union disjoint_compl_right, hempty, sum_empty, add_zero,
        ← hrX] at htot
      linarith
    have hk_back : k ≤ dicutWeight D w Xᶜ X := by
      simpa [compl_compl] using hk Xᶜ hXc (by simpa using hX)
    linarith [sum_imbalance_eq_dicutWeight_sub D w X, dicutWeight_compl_le_mac D w X]

/-- In any finite weighted digraph on at least two vertices,
$r^+(D) + \mathrm{minDicutWeight}(D) \le \mathrm{mac}(D)$. -/
theorem rPlus_add_minDicutWeight_le_mac [Fintype V] [Nontrivial V]
    (D : Digraph V) (w : V → V → ℝ) :
    rPlus D w + minDicutWeight D w ≤ mac D w := by
  classical
  exact rPlus_add_le_mac_of_forall_nontrivial_dicut D w fun _ hX hXc ↦
    minDicutWeight_le_dicutWeight D w hX hXc

/-- Half the maximum cut weight of $UG(D)$ is at most $\mathrm{mac}(D)$. -/
theorem macGraph_div_two_le_mac [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    macGraph D.toSimpleGraphInclusive (underlyingWeight D w) / 2 ≤ mac D w := by
  classical
  obtain ⟨X, hX⟩ := exists_finset_graphCutWeight_eq_macGraph
    D.toSimpleGraphInclusive (underlyingWeight D w)
  have h2 : dicutWeight D w Xᶜ X ≤ mac D w := by
    simpa [compl_compl] using dicutWeight_compl_le_mac D w Xᶜ
  linarith [graphCutWeight_toSimpleGraphInclusive D w (disjoint_compl_right (a := X)),
    dicutWeight_compl_le_mac D w X]

/-- The maximum directed cut weight $\mathrm{mac}(D)$ is at most
$(\mathrm{mac}(UG(D)) + r^+(D)) / 2$. -/
theorem mac_le_macGraph_add_rPlus_div_two [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    mac D w ≤ (macGraph D.toSimpleGraphInclusive (underlyingWeight D w) + rPlus D w) / 2 := by
  classical
  rw [mac_le_iff]; intro X
  linarith [graphCutWeight_toSimpleGraphInclusive D w (disjoint_compl_right (a := X)),
    sum_imbalance_eq_dicutWeight_sub D w X,
    graphCutWeight_compl_le_macGraph D.toSimpleGraphInclusive (underlyingWeight D w) X,
    sum_imbalance_le_rPlus D w X]

/-- Two-sided bounds $\mathrm{mac}(UG(D)) / 2 \le \mathrm{mac}(D) \le
(\mathrm{mac}(UG(D)) + r^+(D)) / 2$. -/
theorem mac_bounds_underlying [Fintype V] (D : Digraph V) (w : V → V → ℝ) :
    macGraph D.toSimpleGraphInclusive (underlyingWeight D w) / 2 ≤ mac D w ∧
      mac D w ≤ (macGraph D.toSimpleGraphInclusive (underlyingWeight D w) + rPlus D w) / 2 :=
  ⟨macGraph_div_two_le_mac D w, mac_le_macGraph_add_rPlus_div_two D w⟩

/-- For nonnegative arc weights, $(\mathrm{mac}(UG(D)) / 2 + r^+(D)) / 2 \le \mathrm{mac}(D)$. -/
theorem macGraph_div_two_add_rPlus_div_two_le_mac [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) :
    (macGraph D.toSimpleGraphInclusive (underlyingWeight D w) / 2 + rPlus D w) / 2 ≤ mac D w := by
  linarith [macGraph_div_two_le_mac D w, rPlus_le_mac hw]

/-- Refined two-sided comparison $(\mathrm{mac}(UG(D)) / 2 + r^+(D)) / 2 \le \mathrm{mac}(D) \le
(\mathrm{mac}(UG(D)) + r^+(D)) / 2$ for nonnegative arc weights. -/
theorem mac_bounds_underlying_refined [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) :
    (macGraph D.toSimpleGraphInclusive (underlyingWeight D w) / 2 + rPlus D w) / 2 ≤ mac D w ∧
      mac D w ≤ (macGraph D.toSimpleGraphInclusive (underlyingWeight D w) + rPlus D w) / 2 :=
  ⟨macGraph_div_two_add_rPlus_div_two_le_mac hw, mac_le_macGraph_add_rPlus_div_two D w⟩

private lemma card_powersetCard_mem_notMem {k t : ℕ} (ht : 1 ≤ t) {a b : Fin k} (hab : a ≠ b) :
    #((univ.powersetCard t).filter fun S : Finset (Fin k) ↦ a ∈ S ∧ b ∉ S) =
      (k - 2).choose (t - 1) := by
  let U : Finset (Fin k) := (univ.erase b).erase a
  have hU_card : #U = k - 2 := by
    have ha : a ∈ (univ : Finset (Fin k)).erase b := mem_erase.mpr ⟨hab, mem_univ a⟩
    rw [card_erase_of_mem ha, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]; omega
  rw [← hU_card, ← card_powersetCard (t - 1) U]; symm
  refine card_bij (fun T _ ↦ insert a T) ?_ ?_ ?_
  · intro T hT; rw [mem_powersetCard] at hT
    have haT : a ∉ T := fun h ↦ (mem_erase.mp (hT.1 h)).1 rfl
    have hbT : b ∉ T := fun h ↦ (mem_erase.mp (mem_erase.mp (hT.1 h)).2).1 rfl
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self a T,
      by rw [mem_insert, not_or]; exact ⟨hab.symm, hbT⟩⟩
    rw [card_insert_of_notMem haT, hT.2]; omega
  · intro T₁ hT₁ T₂ hT₂ heq; rw [mem_powersetCard] at hT₁ hT₂
    have haT₁ : a ∉ T₁ := fun h ↦ (mem_erase.mp (hT₁.1 h)).1 rfl
    have haT₂ : a ∉ T₂ := fun h ↦ (mem_erase.mp (hT₂.1 h)).1 rfl
    simpa [erase_insert haT₁, erase_insert haT₂] using
      congrArg (fun S : Finset (Fin k) ↦ S.erase a) heq
  · intro S hS; rw [mem_filter, mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hScard⟩, haS, hbS⟩
    refine ⟨S.erase a, mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, insert_erase haS⟩
    · rw [mem_erase] at hx
      exact mem_erase.mpr ⟨hx.1, mem_erase.mpr ⟨fun hxb ↦ hbS (hxb ▸ hx.2), mem_univ x⟩⟩
    · rw [card_erase_of_mem haS, hScard]

private lemma mul_choose_sub_two_eq {k t : ℕ} (hk : 2 ≤ k) (ht1 : 1 ≤ t) :
    k * (k - 1) * (k - 2).choose (t - 1) = t * (k - t) * k.choose t := by
  have h1 : (k - 1) * (k - 2).choose (t - 1) = (k - 1).choose t * t := by
    have h := Nat.add_one_mul_choose_eq (k - 2) (t - 1)
    rwa [show k - 2 + 1 = k - 1 by omega, show t - 1 + 1 = t by omega] at h
  have h2 : (k - 1).choose t * k = k.choose t * (k - t) := by
    have h := Nat.choose_mul_succ_eq (k - 1) t
    rwa [show k - 1 + 1 = k by omega] at h
  calc k * (k - 1) * (k - 2).choose (t - 1) = k * ((k - 1) * (k - 2).choose (t - 1)) := by ring
    _ = t * ((k - 1).choose t * k) := by rw [h1]; ring
    _ = t * (k - t) * k.choose t := by rw [h2]; ring

private lemma mac_ge_of_colorable_subset_size [Fintype V] {D : Digraph V} (w : V → V → ℝ)
    {k t : ℕ} (hloop : D.IsLoopless) (hk : 2 ≤ k) (ht1 : 1 ≤ t) (htk : t < k)
    (hcol : D.toSimpleGraphInclusive.Colorable k) :
    ((t : ℝ) * ((k - t : ℕ) : ℝ)) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * totalWeight D w ≤ mac D w := by
  classical
  obtain ⟨c⟩ := hcol
  let fam : Finset (Finset (Fin k)) := (univ : Finset (Fin k)).powersetCard t
  let cutSet : Finset (Fin k) → Finset V := fun S ↦ univ.filter fun v ↦ c v ∈ S
  have hsum_le : ∑ S ∈ fam, dicutWeight D w (cutSet S) (cutSet S)ᶜ ≤
      (k.choose t : ℝ) * mac D w :=
    (sum_le_sum fun S _ ↦ dicutWeight_compl_le_mac D w (cutSet S)).trans
      (by simp [fam, card_powersetCard, Fintype.card_fin])
  have hsum_eq : ∑ S ∈ fam, dicutWeight D w (cutSet S) (cutSet S)ᶜ =
      ((k - 2).choose (t - 1) : ℝ) * totalWeight D w := by
    rw [sum_dicutWeight_compl_eq, totalWeight_eq_sum, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_; rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases huv : D.Adj u v
    · have hcne : c u ≠ c v := c.valid ⟨hloop.ne_of_adj huv, Or.inl huv⟩
      have hfilt : fam.filter (fun S ↦ u ∈ cutSet S ∧ v ∉ cutSet S) =
          fam.filter (fun S ↦ c u ∈ S ∧ c v ∉ S) := by ext S; simp [cutSet]
      rw [hfilt, card_powersetCard_mem_notMem ht1 hcne]
    · simp [huv]
  have hbin : ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((k - 2).choose (t - 1) : ℝ) =
      ((t : ℝ) * ((k - t : ℕ) : ℝ)) * (k.choose t : ℝ) := by
    exact_mod_cast mul_choose_sub_two_eq hk ht1
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk.le)
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    positivity
  have hmul : (((t : ℝ) * ((k - t : ℕ) : ℝ)) * totalWeight D w) * (k.choose t : ℝ) ≤
      (((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * mac D w) * (k.choose t : ℝ) := by
    have heq : (((t : ℝ) * ((k - t : ℕ) : ℝ)) * totalWeight D w) * (k.choose t : ℝ) =
        ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (((k - 2).choose (t - 1) : ℝ) * totalWeight D w) := by
      linear_combination -totalWeight D w * hbin
    rw [heq, ← hsum_eq]; linarith [mul_le_mul_of_nonneg_left hsum_le hk_pos.le]
  have hmul' := le_of_mul_le_mul_right hmul hchoose_pos
  simpa [mul_div_right_comm] using (div_le_iff₀ hk_pos).mpr (by linarith :
    ((t : ℝ) * ((k - t : ℕ) : ℝ)) * totalWeight D w ≤ mac D w * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)))

/-- If $UG(D)$ is $k$-colorable for an even positive integer $k$, then
$(1/4 + 1/(4(k - 1))) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_colorable_even [Fintype V] {D : Digraph V} (w : V → V → ℝ) {k : ℕ}
    (hloop : D.IsLoopless) (hk : 1 ≤ k) (heven : Even k)
    (hcol : D.toSimpleGraphInclusive.Colorable k) :
    (1 / 4 + 1 / (4 * ((k : ℝ) - 1))) * totalWeight D w ≤ mac D w := by
  rcases heven with ⟨t, hk_eq⟩; rw [← two_mul] at hk_eq; subst hk_eq
  have ht1 : 1 ≤ t := by omega
  have h := mac_ge_of_colorable_subset_size w hloop (by omega) ht1 (by omega) hcol
  rw [show 2 * t - t = t by omega, Nat.cast_sub (by omega : 1 ≤ 2 * t), Nat.cast_one] at h
  have hd : (((2 * t : ℕ) : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    push_cast; linarith
  have ht0 : ((2 * t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : ((t : ℝ) * (t : ℝ)) / (((2 * t : ℕ) : ℝ) * (((2 * t : ℕ) : ℝ) - 1)) =
      1 / 4 + 1 / (4 * (((2 * t : ℕ) : ℝ) - 1)) := by
    rw [div_eq_iff (mul_ne_zero ht0 hd)]
    have h4 : (4 * (((2 * t : ℕ) : ℝ) - 1)) ≠ 0 := mul_ne_zero (by norm_num) hd
    have hc : (1 / (4 * (((2 * t : ℕ) : ℝ) - 1))) *
        (((2 * t : ℕ) : ℝ) * (((2 * t : ℕ) : ℝ) - 1)) = ((2 * t : ℕ) : ℝ) / 4 := by
      rw [eq_div_iff (by norm_num : (4 : ℝ) ≠ 0)]
      calc 1 / (4 * (((2 * t : ℕ) : ℝ) - 1)) * (((2 * t : ℕ) : ℝ) * (((2 * t : ℕ) : ℝ) - 1)) * 4
          = ((2 * t : ℕ) : ℝ) *
              ((4 * (((2 * t : ℕ) : ℝ) - 1)) / (4 * (((2 * t : ℕ) : ℝ) - 1))) := by ring
        _ = ((2 * t : ℕ) : ℝ) := by rw [div_self h4, mul_one]
    push_cast at hc ⊢; linear_combination -hc
  rwa [hrat] at h

/-- If $UG(D)$ is $k$-colorable for an odd integer $k \ge 1$, then
$(1/4 + 1/(4k)) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_colorable_odd [Fintype V] {D : Digraph V} (w : V → V → ℝ) {k : ℕ}
    (hloop : D.IsLoopless) (hodd : Odd k) (hcol : D.toSimpleGraphInclusive.Colorable k) :
    (1 / 4 + 1 / (4 * (k : ℝ))) * totalWeight D w ≤ mac D w := by
  rcases hodd with ⟨t, rfl⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · classical
    obtain ⟨c⟩ := hcol
    have hzero : totalWeight D w = 0 := by
      rw [totalWeight_eq_sum]
      refine sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ ?_
      split_ifs with huv
      · exact False.elim (c.valid ⟨hloop.ne_of_adj huv, Or.inl huv⟩ (Fin.ext (by omega)))
      · rfl
    rw [hzero, mul_zero]; exact mac_nonneg D w
  · have h := mac_ge_of_colorable_subset_size w hloop (by omega) ht_pos (by omega) hcol
    rw [show 2 * t + 1 - t = t + 1 by omega, show 2 * t + 1 - 1 = 2 * t by omega] at h
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2t1_ne : (2 * (t : ℝ) + 1) ≠ 0 := by positivity
    have hrat : ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) / (((2 * t + 1 : ℕ) : ℝ) * ((2 * t : ℕ) : ℝ)) =
        1 / 4 + 1 / (4 * ((2 * t + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [ht_ne, h2t1_ne]; ring
    rwa [hrat] at h

/-- When the chromatic number $\chi$ of $UG(D)$ is even,
$(1/4 + 1/(4(\chi - 1))) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_chromaticNumber_even [Fintype V] {D : Digraph V} (w : V → V → ℝ)
    (hloop : D.IsLoopless) (heven : Even D.toSimpleGraphInclusive.chromaticNumber.toNat) :
    (1 / 4 + 1 / (4 * ((D.toSimpleGraphInclusive.chromaticNumber.toNat : ℝ) - 1))) *
      totalWeight D w ≤ mac D w := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · classical
    have h0 : totalWeight D w = 0 := by rw [totalWeight_eq_sum]; simp
    rw [h0, mul_zero]; exact mac_nonneg D w
  · let G := D.toSimpleGraphInclusive
    have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
    have hlt : G.chromaticNumber < ⊤ :=
      lt_of_le_of_lt G.colorable_of_fintype.chromaticNumber_le (ENat.natCast_lt_top _)
    have hk : 1 ≤ G.chromaticNumber.toNat :=
      Nat.pos_of_ne_zero (ENat.toNat_pos hpos.ne' hlt.ne).ne'
    exact mac_ge_of_colorable_even w hloop hk heven G.colorable_chromaticNumber_of_fintype

/-- When the chromatic number $\chi$ of $UG(D)$ is odd,
$(1/4 + 1/(4\chi)) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_chromaticNumber_odd [Fintype V] {D : Digraph V} (w : V → V → ℝ)
    (hloop : D.IsLoopless) (hodd : Odd D.toSimpleGraphInclusive.chromaticNumber.toNat) :
    (1 / 4 + 1 / (4 * (D.toSimpleGraphInclusive.chromaticNumber.toNat : ℝ))) *
      totalWeight D w ≤ mac D w :=
  mac_ge_of_colorable_odd w hloop hodd D.toSimpleGraphInclusive.colorable_chromaticNumber_of_fintype

private noncomputable def walkArcWeight {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (x y : V) : ℝ := by
  classical exact ((p.arrows.filter fun a ↦ a.1 = x ∧ a.2.1 = y).length : ℝ)

private lemma walkArcWeight_nonneg {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (x y : V) : 0 ≤ walkArcWeight p x y := by
  unfold walkArcWeight; positivity

private lemma walkArcWeight_cons [DecidableEq V] {D : Digraph V} {s t z : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (e : D.AdjHom t z) (x y : V) :
    walkArcWeight (TauCeti.ArrowWalk.cons p e) x y =
      walkArcWeight p x y + (if x = t ∧ y = z then 1 else 0) := by
  unfold walkArcWeight
  rw [TauCeti.ArrowWalk.arrows_cons, List.filter_append, List.length_append]; push_cast
  congr 1; by_cases h : t = x ∧ z = y <;>
    simp [h, show (x = t ∧ y = z) ↔ (t = x ∧ z = y) by tauto]

private lemma imbalance_add [Fintype V] (D : Digraph V) (w₁ w₂ : V → V → ℝ) (v : V) :
    imbalance D (fun x y ↦ w₁ x y + w₂ x y) v = imbalance D w₁ v + imbalance D w₂ v := by
  classical
  have ho : outWeight D (fun x y ↦ w₁ x y + w₂ x y) v = outWeight D w₁ v + outWeight D w₂ v := by
    rw [outWeight_eq_sum, outWeight_eq_sum, outWeight_eq_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  have hi : inWeight D (fun x y ↦ w₁ x y + w₂ x y) v = inWeight D w₁ v + inWeight D w₂ v := by
    rw [inWeight_eq_sum, inWeight_eq_sum, inWeight_eq_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  simp only [imbalance_def, ho, hi]; ring

private lemma imbalance_sum {ι : Type*} [Fintype V] (D : Digraph V) (s : Finset ι)
    (f : ι → V → V → ℝ) (v : V) :
    imbalance D (fun x y ↦ ∑ i ∈ s, f i x y) v = ∑ i ∈ s, imbalance D (f i) v := by
  classical
  induction s using Finset.induction with
  | empty =>
    have ho : outWeight D (fun _ _ ↦ (0 : ℝ)) v = 0 := by rw [outWeight_eq_sum]; simp
    have hi : inWeight D (fun _ _ ↦ (0 : ℝ)) v = 0 := by rw [inWeight_eq_sum]; simp
    simp [imbalance_def, ho, hi]
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    rw [imbalance_add, ih]

private lemma imbalance_walkArcWeight [Fintype V] [DecidableEq V] {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (v : V) :
    imbalance D (walkArcWeight p) v = (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
  classical
  induction p with
  | nil =>
    have h0 : walkArcWeight (D := D) (TauCeti.ArrowWalk.nil (Q := D.AdjHom) s) = fun _ _ ↦ 0 := by
      ext x y; unfold walkArcWeight; simp
    have ho : outWeight D (fun _ _ ↦ (0 : ℝ)) v = 0 := by rw [outWeight_eq_sum]; simp
    have hi : inWeight D (fun _ _ ↦ (0 : ℝ)) v = 0 := by rw [inWeight_eq_sum]; simp
    simp [h0, imbalance_def, ho, hi]
  | @cons u z p e ih =>
    have hfn : walkArcWeight (TauCeti.ArrowWalk.cons p e) =
        fun x y ↦ walkArcWeight p x y + (if x = u ∧ y = z then 1 else 0) := by
      ext x y; exact walkArcWeight_cons p e x y
    have hadj : D.Adj u z := e.down
    have ho : outWeight D (fun x y ↦ if x = u ∧ y = z then (1 : ℝ) else 0) v =
        if v = u then 1 else 0 := by
      rw [outWeight_eq_sum]
      have : ∀ y, (if D.Adj v y then if v = u ∧ y = z then (1 : ℝ) else 0 else 0) =
          if v = u ∧ y = z then 1 else 0 := fun y ↦ by
        by_cases h : v = u ∧ y = z <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> simp_all
      simp_rw [this]; by_cases hvu : v = u <;> simp [hvu]
    have hi : inWeight D (fun x y ↦ if x = u ∧ y = z then (1 : ℝ) else 0) v =
        if v = z then 1 else 0 := by
      rw [inWeight_eq_sum]
      have : ∀ x, (if D.Adj x v then if x = u ∧ v = z then (1 : ℝ) else 0 else 0) =
          if x = u ∧ v = z then 1 else 0 := fun x ↦ by
        by_cases h : x = u ∧ v = z <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> simp_all
      simp_rw [this]; by_cases hvz : v = z <;> simp [hvz]
    rw [hfn, imbalance_add, ih, imbalance_def, ho, hi]; ring

/-- Every finite strongly connected digraph admits arc weights bounded below by $1$ on all arcs
such that $r^+(D) = 0$ and $\mathrm{mac}(D) = \mathrm{mac}(UG(D)) / 2$. -/
theorem exists_balanced_pos_weight_of_isStronglyConnected [Fintype V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) :
    ∃ w : V → V → ℝ, IsGeOneArcWeight D w ∧ rPlus D w = 0 ∧
      mac D w = macGraph D.toSimpleGraphInclusive (underlyingWeight D w) / 2 := by
  classical
  have hret : ∀ u v : V, D.Adj u v → Nonempty (TauCeti.ArrowWalk D.AdjHom v u) :=
    fun u v _ ↦ Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hsc.reflTransGen v u)
  let cyc : ∀ (u v : V), D.Adj u v → TauCeti.ArrowWalk D.AdjHom v v :=
    fun u v huv ↦ TauCeti.ArrowWalk.cons (Classical.choice (hret u v huv)) ⟨huv⟩
  let f : V × V → V → V → ℝ := fun p x y ↦
    if huv : D.Adj p.1 p.2 then walkArcWeight (cyc p.1 p.2 huv) x y else 0
  let w : V → V → ℝ := fun x y ↦ ∑ p : V × V, f p x y
  have hw_ge : IsGeOneArcWeight D w := isGeOneArcWeight_iff.mpr fun x y hxy ↦ by
    have h1 : (1 : ℝ) ≤ f (x, y) x y := by
      simp only [f, hxy, dite_true, cyc, walkArcWeight_cons, and_self, ite_true]
      linarith [walkArcWeight_nonneg (Classical.choice (hret x y hxy)) x y]
    exact h1.trans (single_le_sum (f := fun p ↦ f p x y)
      (fun p _ ↦ by
        dsimp [f]
        split_ifs
        · exact walkArcWeight_nonneg _ x y
        · exact le_rfl)
      (mem_univ (x, y)))
  have hrPlus : rPlus D w = 0 := by
    rw [rPlus_def]; refine sum_eq_zero fun z _ ↦ ?_
    have hz : imbalance D w z = 0 := by
      rw [imbalance_sum]; refine sum_eq_zero fun p _ ↦ ?_
      dsimp [f]; split_ifs with huv
      · simpa using imbalance_walkArcWeight (cyc p.1 p.2 huv) z
      · have ho : outWeight D (fun _ _ ↦ (0 : ℝ)) z = 0 := by rw [outWeight_eq_sum]; simp
        have hi : inWeight D (fun _ _ ↦ (0 : ℝ)) z = 0 := by rw [inWeight_eq_sum]; simp
        simp [imbalance_def, ho, hi]
    simp [hz]
  exact ⟨w, hw_ge, hrPlus,
    by linarith [macGraph_div_two_le_mac D w, mac_le_macGraph_add_rPlus_div_two D w]⟩

/-- Every finite loopless strongly connected digraph on at least two vertices admits positive
balanced arc weights in $\mathcal{D}_\omega$ with positive total weight and
$\mathrm{mac}(D) = \mathrm{mac}(UG(D)) / 2$. -/
theorem exists_balanced_inWeightClassOmega_of_isStronglyConnected [Fintype V] [Nontrivial V]
    {D : Digraph V} (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected) :
    ∃ w : V → V → ℝ, InWeightClassOmega D w (totalWeight D w) ∧ 0 < totalWeight D w ∧
      rPlus D w = 0 ∧ mac D w = macGraph D.toSimpleGraphInclusive (underlyingWeight D w) / 2 := by
  classical
  obtain ⟨w, hw, hr, hmac⟩ := exists_balanced_pos_weight_of_isStronglyConnected hsc
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hnu : ({x} : Set V) ≠ Set.univ := fun h ↦
    hxy (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ y)).symm
  obtain ⟨u, -, v, -, huv⟩ := hsc.exists_adj_mem_notMem (Set.singleton_nonempty x) hnu
  have h1 : (1 : ℝ) ≤ dicutWeight D w {u} {v} := by
    rw [dicutWeight_eq_sum]; simpa [huv] using isGeOneArcWeight_iff.mp hw huv
  exact ⟨w, inWeightClassOmega_iff.mpr ⟨hloop, hw, rfl⟩,
    by linarith [dicutWeight_le_totalWeight hw.isNonnegArcWeight {u} {v}], hr, hmac⟩

end BasicBounds

/-! ### Section 3: Bounded Semidegree Degeneracy and Regular Tournament Tightness -/

section BoundedSemidegree
variable {V : Type*}

/-- If every vertex of a finite digraph $D$ has out-degree at most $k$, then $UG(D)$ is
$2k$-subgraph-degenerate. -/
theorem isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le [Fintype V]
    {D : Digraph V} {k : ℕ} (hout : ∀ v : V, D.outDegree v ≤ k) :
    D.toSimpleGraphInclusive.IsSubgraphDegenerate (2 * k) := by
  classical
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S hSfin hSne
  let T : Finset V := hSfin.toFinset
  let outT : V → ℕ := fun u ↦ #(T.filter fun w ↦ D.Adj u w)
  let inT : V → ℕ := fun v ↦ #(T.filter fun u ↦ D.Adj u v)
  have houtT_le : ∀ u : V, outT u ≤ k := fun u ↦
    (card_le_card (filter_subset_filter _ (subset_univ T))).trans
      ((D.outDegree_eq_card_filter u).symm ▸ hout u)
  have hsum_le : ∑ v ∈ T, inT v ≤ #T * k := by
    have hsum_eq : ∑ v ∈ T, inT v = ∑ u ∈ T, outT u := by
      simp only [inT, outT, card_filter]; exact sum_comm
    rw [hsum_eq]; exact (sum_le_sum fun u _ ↦ houtT_le u).trans (by simp)
  have hex_in : ∃ v ∈ T, inT v ≤ k := by
    by_contra hall; push Not at hall
    have hgt : #T * (k + 1) ≤ ∑ v ∈ T, inT v := by
      simpa using sum_le_sum (s := T) (f := fun _ ↦ k + 1) (g := inT) fun v hv ↦ hall v hv
    have hpos : 0 < #T := card_pos.mpr (hSfin.toFinset_nonempty.mpr hSne)
    nlinarith
  obtain ⟨v, hvT, hvin⟩ := hex_in
  refine ⟨v, hSfin.mem_toFinset.mp hvT, ?_⟩
  let N : Finset V := (T.filter fun w ↦ D.Adj v w) ∪ (T.filter fun u ↦ D.Adj u v)
  have hsub : {w ∈ S | D.toSimpleGraphInclusive.Adj v w} ⊆ (N : Set V) := by
    rintro w ⟨hwS, -, hadj⟩
    have hwT : w ∈ T := hSfin.mem_toFinset.mpr hwS
    rw [coe_union, Set.mem_union, mem_coe, mem_filter, mem_coe, mem_filter]
    exact hadj.imp (fun hvw ↦ ⟨hwT, hvw⟩) (fun hwv ↦ ⟨hwT, hwv⟩)
  calc {w ∈ S | D.toSimpleGraphInclusive.Adj v w}.ncard
      ≤ (N : Set V).ncard := Set.ncard_le_ncard hsub N.finite_toSet
    _ = #N := Set.ncard_coe_finset N
    _ ≤ outT v + inT v := card_union_le _ _
    _ ≤ 2 * k := by linarith [houtT_le v]

/-- If every vertex of a finite digraph $D$ has in-degree at most $k$, then $UG(D)$ is
$2k$-subgraph-degenerate. -/
theorem isSubgraphDegenerate_toSimpleGraphInclusive_of_inDegree_le [Fintype V]
    {D : Digraph V} {k : ℕ} (hin : ∀ v : V, D.inDegree v ≤ k) :
    D.toSimpleGraphInclusive.IsSubgraphDegenerate (2 * k) := by
  rw [← D.toSimpleGraphInclusive_reverse]
  exact isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le fun v ↦
    D.outDegree_reverse v ▸ hin v

/-- If all out-degrees or all in-degrees of $D$ are at most $k$, then $UG(D)$ is
$(2k + 1)$-colorable. -/
theorem colorable_toSimpleGraphInclusive_of_outDegree_or_inDegree_le [Fintype V]
    {D : Digraph V} {k : ℕ}
    (hdeg : (∀ v : V, D.outDegree v ≤ k) ∨ (∀ v : V, D.inDegree v ≤ k)) :
    D.toSimpleGraphInclusive.Colorable (2 * k + 1) :=
  hdeg.elim
    (fun h ↦ (isSubgraphDegenerate_toSimpleGraphInclusive_of_outDegree_le h).colorable_of_finite)
    (fun h ↦ (isSubgraphDegenerate_toSimpleGraphInclusive_of_inDegree_le h).colorable_of_finite)

/-- If all out-degrees or all in-degrees of a finite loopless digraph $D$ are at most $k$, then
$(1/4 + 1/(8k + 4)) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_outDegree_or_inDegree_le [Fintype V] {D : Digraph V} (w : V → V → ℝ) {k : ℕ}
    (hloop : D.IsLoopless)
    (hdeg : (∀ v : V, D.outDegree v ≤ k) ∨ (∀ v : V, D.inDegree v ≤ k)) :
    (1 / 4 + 1 / (8 * (k : ℝ) + 4)) * totalWeight D w ≤ mac D w := by
  have h := mac_ge_of_colorable_odd w hloop ⟨k, rfl⟩
    (colorable_toSimpleGraphInclusive_of_outDegree_or_inDegree_le hdeg)
  rwa [show (4 * ((2 * k + 1 : ℕ) : ℝ)) = 8 * (k : ℝ) + 4 by push_cast; ring] at h

/-- Bounded-semidegree lower bound: if $\Delta^+(D) \le k$ or $\Delta^-(D) \le k$ in a finite
loopless weighted digraph, then $(1/4 + 1/(8k + 4)) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_maxSemidegree_le [Fintype V] {D : Digraph V} (w : V → V → ℝ) {k : ℕ}
    (hloop : D.IsLoopless) (hdeg : D.maxOutDegree ≤ k ∨ D.maxInDegree ≤ k) :
    (1 / 4 + 1 / (8 * (k : ℝ) + 4)) * totalWeight D w ≤ mac D w := by
  rw [Digraph.maxOutDegree_le_iff, Digraph.maxInDegree_le_iff] at hdeg
  exact mac_ge_of_outDegree_or_inDegree_le w hloop hdeg

/-- The circulant $k$-regular tournament $T_k$ on $2k + 1$ vertices, with an arc $u \to v$ whenever
$(v - u) \bmod (2k + 1) \in \{1, \dots, k\}$. -/
def regularTournament (k : ℕ) : Digraph (Fin (2 * k + 1)) where
  Adj u v := (v.1 + (2 * k + 1) - u.1) % (2 * k + 1) ∈ Icc 1 k

lemma regularTournament_def (k : ℕ) :
    regularTournament k = ⟨fun u v ↦ (v.1 + (2 * k + 1) - u.1) % (2 * k + 1) ∈ Icc 1 k⟩ := by rfl

@[simp, grind =]
theorem regularTournament_adj (k : ℕ) (u v : Fin (2 * k + 1)) :
    (regularTournament k).Adj u v ↔ (v.1 + (2 * k + 1) - u.1) % (2 * k + 1) ∈ Icc 1 k := by rfl

/-- Decidability of adjacency in `regularTournament k`. -/
instance instDecidableRelRegularTournamentAdj (k : ℕ) :
    DecidableRel (regularTournament k).Adj :=
  fun u v ↦ decidable_of_iff _ (regularTournament_adj k u v).symm

/-- The digraph `regularTournament k` is a tournament on `Fin (2 * k + 1)`. -/
theorem isTournament_regularTournament (k : ℕ) : (regularTournament k).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun u hu ↦ ?_, fun u v hne ↦ ?_⟩
  · rw [regularTournament_adj, mem_Icc,
      show u.1 + (2 * k + 1) - u.1 = 2 * k + 1 by omega, Nat.mod_self] at hu
    omega
  · rw [regularTournament_adj, regularTournament_adj, mem_Icc, mem_Icc]
    have hu_lt := u.2; have hv_lt := v.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [show v.1 + (2 * k + 1) - u.1 = (v.1 - u.1) + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show u.1 + (2 * k + 1) - v.1 = 2 * k + 1 - (v.1 - u.1) by
          omega, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show v.1 + (2 * k + 1) - u.1 = 2 * k + 1 - (u.1 - v.1) by omega,
        Nat.mod_eq_of_lt (by omega), show u.1 + (2 * k + 1) - v.1 = (u.1 - v.1) + (2 * k + 1) by
          omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma add_mod_2k1_eq {k u i : ℕ} (hu : u < 2 * k + 1) (hi : i ≤ k) :
    (u + i) % (2 * k + 1) = if u + i < 2 * k + 1 then u + i else u + i - (2 * k + 1) := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show u + i = (u + i - (2 * k + 1)) + (2 * k + 1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Every vertex of `regularTournament k` has out-degree $k$. -/
theorem outDegree_regularTournament (k : ℕ) (u : Fin (2 * k + 1)) :
    (regularTournament k).outDegree u = k := by
  rw [(regularTournament k).outDegree_eq_card_filter u]
  refine Eq.trans ?_ (by simp : #(Icc 1 k) = k)
  symm
  refine card_bij (fun i _ ↦ ⟨(u.1 + i) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
  · intro i hi; rw [mem_Icc] at hi
    rw [mem_filter, regularTournament_adj, mem_Icc]; refine ⟨mem_univ _, ?_⟩
    dsimp only; rw [add_mod_2k1_eq u.2 hi.2]; split_ifs with hlt
    · rw [show u.1 + i + (2 * k + 1) - u.1 = i + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i < 2 * k + 1)]; exact hi
    · rw [show u.1 + i - (2 * k + 1) + (2 * k + 1) - u.1 = i by omega,
        Nat.mod_eq_of_lt (by omega : i < 2 * k + 1)]; exact hi
  · intro i₁ hi₁ i₂ hi₂ heq; rw [mem_Icc] at hi₁ hi₂
    have hval := congrArg Fin.val heq; dsimp only at hval
    rw [add_mod_2k1_eq u.2 hi₁.2, add_mod_2k1_eq u.2 hi₂.2] at hval
    have := u.2; split_ifs at hval <;> omega
  · intro v hv; rw [mem_filter, regularTournament_adj] at hv
    refine ⟨(v.1 + (2 * k + 1) - u.1) % (2 * k + 1), hv.2, ?_⟩
    ext; dsimp only; have hu_lt := u.2; have hv_lt := v.2
    by_cases hle : u.1 ≤ v.1
    · rw [show v.1 + (2 * k + 1) - u.1 = (v.1 - u.1) + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : v.1 - u.1 < 2 * k + 1), Nat.add_sub_of_le hle,
        Nat.mod_eq_of_lt hv_lt]
    · rw [Nat.mod_eq_of_lt (by omega : v.1 + (2 * k + 1) - u.1 < 2 * k + 1),
        show u.1 + (v.1 + (2 * k + 1) - u.1) = v.1 + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hv_lt]

/-- Every vertex of `regularTournament k` has in-degree $k$. -/
theorem inDegree_regularTournament (k : ℕ) (u : Fin (2 * k + 1)) :
    (regularTournament k).inDegree u = k := by
  have hsum := (isTournament_regularTournament k).outDegree_add_inDegree u
  rw [outDegree_regularTournament, Fintype.card_fin] at hsum; omega

private lemma outWeight_regularTournament_one (k : ℕ) (u : Fin (2 * k + 1)) :
    outWeight (regularTournament k) (fun _ _ ↦ 1) u = k := by
  rw [outWeight_eq_sum]
  simpa [(regularTournament k).outDegree_eq_card_filter u] using
    congrArg (Nat.cast (R := ℝ)) (outDegree_regularTournament k u)

private lemma inWeight_regularTournament_one (k : ℕ) (u : Fin (2 * k + 1)) :
    inWeight (regularTournament k) (fun _ _ ↦ 1) u = k := by
  rw [inWeight_eq_sum]
  simpa [(regularTournament k).inDegree_eq_card_filter u] using
    congrArg (Nat.cast (R := ℝ)) (inDegree_regularTournament k u)

/-- With unit arc weights, the $k$-regular tournament $T_k$ is balanced ($r^+(T_k) = 0$). -/
theorem rPlus_regularTournament_one (k : ℕ) :
    rPlus (regularTournament k) (fun _ _ ↦ 1) = 0 := by
  rw [rPlus_def]; exact sum_eq_zero fun u _ ↦ by
    simp [imbalance_def, outWeight_regularTournament_one, inWeight_regularTournament_one]

/-- With unit arc weights, the total arc weight of $T_k$ is $k (2k + 1)$. -/
theorem totalWeight_regularTournament_one (k : ℕ) :
    totalWeight (regularTournament k) (fun _ _ ↦ 1) = (k : ℝ) * (2 * (k : ℝ) + 1) := by
  rw [← sum_outWeight]
  simp only [outWeight_regularTournament_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Tightness of the bounded-semidegree lower bound on $T_k$: with unit arc weights,
$\mathrm{mac}(T_k) = k(k + 1)/2 = (1/4 + 1/(8k + 4)) w(T_k)$. -/
theorem mac_regularTournament_one (k : ℕ) :
    mac (regularTournament k) (fun _ _ ↦ 1) =
      (1 / 4 + 1 / (8 * (k : ℝ) + 4)) * totalWeight (regularTournament k) (fun _ _ ↦ 1) := by
  have htourn := isTournament_regularTournament k
  have hge := mac_ge_of_outDegree_or_inDegree_le (fun _ _ ↦ (1 : ℝ)) htourn.isLoopless
    (Or.inl fun u ↦ (outDegree_regularTournament k u).le)
  have hval : (1 / 4 + 1 / (8 * (k : ℝ) + 4)) *
      totalWeight (regularTournament k) (fun _ _ ↦ 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    rw [totalWeight_regularTournament_one]
    have hden : (8 * (k : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hden]; ring
  refine le_antisymm ?_ hge
  rw [hval, mac_le_iff]; intro X
  have himb0 : ∑ x ∈ X, imbalance (regularTournament k) (fun _ _ ↦ 1) x = 0 :=
    sum_eq_zero fun x _ ↦ by
      simp [imbalance_def, outWeight_regularTournament_one, inWeight_regularTournament_one]
  have hdiff := sum_imbalance_eq_dicutWeight_sub (regularTournament k) (fun _ _ ↦ 1) X
  have hsum := graphCutWeight_toSimpleGraphInclusive (regularTournament k) (fun _ _ ↦ 1)
    (disjoint_compl_right (a := X))
  have hg : graphCutWeight (regularTournament k).toSimpleGraphInclusive
      (underlyingWeight (regularTournament k) (fun _ _ ↦ 1)) X Xᶜ = (#X : ℝ) * (#(Xᶜ) : ℝ) := by
    classical
    rw [graphCutWeight_eq_sum]
    have hpt : ∀ u ∈ X, ∀ v ∈ Xᶜ, (if (regularTournament k).toSimpleGraphInclusive.Adj u v then
        underlyingWeight (regularTournament k) (fun _ _ ↦ 1) u v else 0) = 1 := fun u hu v hv ↦ by
      have hne : u ≠ v := fun heq ↦ (mem_compl.mp hv) (heq ▸ hu)
      have hadj_or := htourn.adj_or_adj hne
      have hug : (regularTournament k).toSimpleGraphInclusive.Adj u v := ⟨hne, hadj_or⟩
      simp only [hug, ↓reduceIte, underlyingWeight_eq]
      rcases hadj_or with h1 | h2
      · have hn2 := (htourn.adj_iff_not_adj hne).mp h1
        simp only [h1, hn2, ↓reduceIte, add_zero]
      · have hn1 : ¬ (regularTournament k).Adj u v := fun h1 ↦ (htourn.adj_iff_not_adj hne).mp h1 h2
        simp only [hn1, h2, ↓reduceIte, zero_add]
    exact (sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ hpt u hu v hv).trans (by simp)
  have hcard_add : #X + #(Xᶜ) = 2 * k + 1 := by
    have := card_add_card_compl X; rwa [Fintype.card_fin] at this
  have hprod : (#X : ℝ) * (#(Xᶜ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    have hid : (2 * (#X : ℤ) - (2 * (k : ℤ) + 1)) ^ 2 + 4 * ((#X : ℤ) * (#(Xᶜ) : ℤ)) =
        (2 * (k : ℤ) + 1) ^ 2 := by
      rw [show (#(Xᶜ) : ℤ) = 2 * (k : ℤ) + 1 - (#X : ℤ) by omega]; ring
    have h1 : 1 ≤ |2 * (#X : ℤ) - (2 * (k : ℤ) + 1)| := by
      have hpos := abs_pos.mpr (by omega : 2 * (#X : ℤ) - (2 * (k : ℤ) + 1) ≠ 0)
      omega
    have hsq : 1 ≤ (2 * (#X : ℤ) - (2 * (k : ℤ) + 1)) ^ 2 := by
      nlinarith [sq_abs (2 * (#X : ℤ) - (2 * (k : ℤ) + 1))]
    exact_mod_cast (by nlinarith : (#X : ℤ) * (#(Xᶜ) : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1))
  linarith

end BoundedSemidegree

/-! ### Section 4: Gallai-Hasse-Roy-Vitaver Theorem and Maximum Path Order Bounds -/

section GallaiRoyAndPathBounds
variable {V : Type*}

/-- The underlying graph $UG(D)$ of any finite digraph $D$ is colorable with $\nu(D)$ colors. -/
theorem colorable_toSimpleGraphInclusive_maxPathOrder [Finite V] (D : Digraph V) :
    D.toSimpleGraphInclusive.Colorable (maxPathOrder D) := by
  refine SimpleGraph.colorable_of_le_toSimpleGraphInclusive_of_forall_isPath_length_lt
    le_rfl fun u v p hp ↦ ?_
  have hcons := TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p
  have hpath : D.IsDirectedPath p.vertices :=
    Digraph.isDirectedPath_iff.mpr ⟨by rw [hcons]; exact List.cons_ne_nil _ _,
      (TauCeti.ArrowWalk.isPath_def p).mp hp, Digraph.isChain_vertices p⟩
  have hlen_le := length_le_maxPathOrder hpath
  have hlen_eq : p.vertices.length = p.length + 1 := by
    rw [hcons, List.length_cons, List.length_map, TauCeti.ArrowWalk.length_arrows]
  omega

/-- The chromatic number of $UG(D)$ is at most the maximum directed path order $\nu(D)$. -/
theorem chromaticNumber_toSimpleGraphInclusive_le_maxPathOrder [Finite V] (D : Digraph V) :
    D.toSimpleGraphInclusive.chromaticNumber ≤ maxPathOrder D :=
  (colorable_toSimpleGraphInclusive_maxPathOrder D).chromaticNumber_le

/-- Gallai-Hasse-Roy-Vitaver theorem: every finite nonempty digraph $D$ contains a directed path
whose number of vertices equals $\chi(UG(D))$. -/
theorem exists_isDirectedPath_chromaticNumber [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ P : List V, D.IsDirectedPath P ∧
      P.length = D.toSimpleGraphInclusive.chromaticNumber.toNat := by
  let G := D.toSimpleGraphInclusive
  have hcol := colorable_toSimpleGraphInclusive_maxPathOrder D
  have hpos : 0 < G.chromaticNumber := hcol.chromaticNumber_pos
  have hle_enat : G.chromaticNumber ≤ (maxPathOrder D : ℕ∞) := hcol.chromaticNumber_le
  have hlt_top : G.chromaticNumber < ⊤ := lt_of_le_of_lt hle_enat (ENat.natCast_lt_top _)
  have hchi_pos : 1 ≤ G.chromaticNumber.toNat :=
    Nat.pos_of_ne_zero (ENat.toNat_pos hpos.ne' hlt_top.ne).ne'
  have hchi_le : G.chromaticNumber.toNat ≤ maxPathOrder D := by
    simpa using ENat.toNat_le_toNat hle_enat (ENat.natCast_ne_top (maxPathOrder D))
  obtain ⟨P, hP, hPlen⟩ := exists_isDirectedPath_length_eq_maxPathOrder D
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨Q, hQ, hQlen, -, -⟩ := hP.exists_subpath_length_mem v₀ hchi_pos (hPlen ▸ hchi_le)
  exact ⟨Q, hQ, hQlen⟩

/-- If $\nu(D)$ is odd in a finite loopless digraph $D$, then
$(1/4 + 1/(4\nu(D))) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_maxPathOrder_odd [Fintype V] {D : Digraph V} (w : V → V → ℝ)
    (hloop : D.IsLoopless) (hodd : Odd (maxPathOrder D)) :
    (1 / 4 + 1 / (4 * (maxPathOrder D : ℝ))) * totalWeight D w ≤ mac D w :=
  mac_ge_of_colorable_odd w hloop hodd (colorable_toSimpleGraphInclusive_maxPathOrder D)

/-- If $\nu(D)$ is even in a finite loopless digraph $D$, then
$(1/4 + 1/(4(\nu(D) - 1))) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_maxPathOrder_even [Fintype V] {D : Digraph V} (w : V → V → ℝ)
    (hloop : D.IsLoopless) (heven : Even (maxPathOrder D)) :
    (1 / 4 + 1 / (4 * ((maxPathOrder D : ℝ) - 1))) * totalWeight D w ≤ mac D w := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · classical
    have h0 : totalWeight D w = 0 := by rw [totalWeight_eq_sum]; simp
    rw [h0, mul_zero]; exact mac_nonneg D w
  · exact mac_ge_of_colorable_even w hloop (maxPathOrder_pos D) heven
      (colorable_toSimpleGraphInclusive_maxPathOrder D)

/-- Unified path-order lower bound: for any finite nonempty loopless weighted digraph $D$ with
nonnegative arc weights, $(1/4 + 1/(4\nu(D))) w(D) \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_maxPathOrder [Fintype V] [Nonempty V] {D : Digraph V} {w : V → V → ℝ}
    (hloop : D.IsLoopless) (hw : IsNonnegArcWeight D w) :
    (1 / 4 + 1 / (4 * (maxPathOrder D : ℝ))) * totalWeight D w ≤ mac D w := by
  have hpos : 1 ≤ maxPathOrder D := maxPathOrder_pos D
  rcases Nat.even_or_odd (maxPathOrder D) with heven | hodd
  · have h2 : 2 ≤ maxPathOrder D := by rcases heven with ⟨t, ht⟩; omega
    have hnu_gt1 : (1 : ℝ) < (maxPathOrder D : ℝ) := by exact_mod_cast h2
    have hdiv := one_div_le_one_div_of_le (by linarith : 0 < 4 * ((maxPathOrder D : ℝ) - 1))
      (by linarith : 4 * ((maxPathOrder D : ℝ) - 1) ≤ 4 * (maxPathOrder D : ℝ))
    exact (mul_le_mul_of_nonneg_right (by linarith) (totalWeight_nonneg hw)).trans
      (mac_ge_of_maxPathOrder_even w hloop heven)
  · exact mac_ge_of_maxPathOrder_odd w hloop hodd

/-- The $k$-regular tournament $T_k$ on $2k + 1$ vertices has a directed Hamiltonian path, so its
maximum directed path order equals $2k + 1$. -/
theorem maxPathOrder_regularTournament (k : ℕ) :
    maxPathOrder (regularTournament k) = 2 * k + 1 := by
  refine le_antisymm ?_ ?_
  · simpa using maxPathOrder_le_card (regularTournament k)
  · let P : List (Fin (2 * k + 1)) := List.ofFn id
    have hP : (regularTournament k).IsDirectedPath P := by
      rw [Digraph.isDirectedPath_iff]
      refine ⟨List.ne_nil_iff_length_pos.mpr (by simp [P]),
        List.nodup_ofFn.mpr fun _ _ h ↦ h, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
      simp only [P, List.length_ofFn] at hi
      simp only [P, List.getElem_ofFn, id_eq, regularTournament_adj, mem_Icc]
      have hk1 : 1 ≤ k := by omega
      rw [show i + 1 + (2 * k + 1) - i = 1 + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
      exact ⟨le_rfl, hk1⟩
    simpa [P] using length_le_maxPathOrder hP

/-- Tightness of the path-order lower bound (`main.tex:303`): with unit arc weights, the regular
tournament $T_k$ satisfies $\mathrm{mac}(T_k) = (1/4 + 1/(4\nu(T_k))) w(T_k)$. -/
theorem mac_regularTournament_one_eq_maxPathOrder_bound (k : ℕ) :
    mac (regularTournament k) (fun _ _ ↦ 1) =
      (1 / 4 + 1 / (4 * (maxPathOrder (regularTournament k) : ℝ))) *
        totalWeight (regularTournament k) (fun _ _ ↦ 1) := by
  rw [mac_regularTournament_one, maxPathOrder_regularTournament]
  push_cast
  ring

end GallaiRoyAndPathBounds

/-! ### Section 5: Induced-Independent Bipartite Subdigraphs $\mathcal{B}(D)$ and Matchings -/

section BipartiteSubdigraphsAndMatchings
variable {V : Type*}

/-- Membership of a spanning subdigraph $R$ in $\mathcal{B}(D)$: $R \le D$ and every weakly
connected component of $R$ admits a bipartition $(X, Y)$ whose parts both induce independent sets
in $D$. -/
def InBipartiteIndepClass (D R : Digraph V) : Prop :=
  R ≤ D ∧ ∀ C : R.WCC, ∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = C.carrier ∧
    (∀ u ∈ X, ∀ v ∈ X, ¬ D.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ D.Adj u v)

lemma inBipartiteIndepClass_def (D R : Digraph V) :
    InBipartiteIndepClass D R = (R ≤ D ∧ ∀ C : R.WCC, ∃ X Y : Set V, Disjoint X Y ∧
      X ∪ Y = C.carrier ∧ (∀ u ∈ X, ∀ v ∈ X, ¬ D.Adj u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ¬ D.Adj u v)) := by rfl

@[simp, grind =]
theorem inBipartiteIndepClass_iff {D R : Digraph V} :
    InBipartiteIndepClass D R ↔ R ≤ D ∧ ∀ C : R.WCC, ∃ X Y : Set V, Disjoint X Y ∧
      X ∪ Y = C.carrier ∧ (∀ u ∈ X, ∀ v ∈ X, ¬ D.Adj u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ¬ D.Adj u v) := by rfl

/-- Any digraph $D$ admitting a subdigraph $R \in \mathcal{B}(D)$ is necessarily loopless. -/
theorem InBipartiteIndepClass.isLoopless {D R : Digraph V}
    (hR : InBipartiteIndepClass D R) : D.IsLoopless := by
  rw [inBipartiteIndepClass_iff] at hR; intro v hvv
  obtain ⟨X, Y, -, hunion, hindX, hindY⟩ := hR.2 (R.toWCC v)
  have hv : v ∈ X ∪ Y := hunion.symm ▸ Digraph.WCC.mem_carrier_self R v
  exact hv.elim (fun hvX ↦ hindX v hvX v hvX hvv) (fun hvY ↦ hindY v hvY v hvY hvv)

private lemma two_mul_card_filter_eval {I : Type*} [DecidableEq I]
    (S : Finset (I → Bool)) (i₀ : I)
    (hS : ∀ σ ∈ S, (fun j ↦ if j = i₀ then !σ j else σ j) ∈ S) (b : Bool) :
    2 * #(S.filter fun σ ↦ σ i₀ = b) = #S := by
  have hpart := card_filter_add_card_filter_not (s := S) (fun σ ↦ σ i₀ = b)
  let flip : (I → Bool) → (I → Bool) := fun σ j ↦ if j = i₀ then !σ j else σ j
  have hinv : ∀ σ : I → Bool, flip (flip σ) = σ := fun σ ↦ by
    funext j; by_cases hj : j = i₀ <;> simp [flip, hj]
  have heq : #(S.filter fun σ ↦ σ i₀ = b) = #(S.filter fun σ ↦ ¬ σ i₀ = b) :=
    card_bij (fun σ _ ↦ flip σ)
      (fun σ hσ ↦ by rw [mem_filter] at hσ ⊢; exact ⟨hS σ hσ.1, by simp [flip, hσ.2]⟩)
      (fun _ _ _ _ h ↦ by simpa [hinv] using congrArg flip h)
      (fun τ hτ ↦ by
        rw [mem_filter] at hτ
        refine ⟨flip τ, mem_filter.mpr ⟨hS τ hτ.1, ?_⟩, hinv τ⟩
        simp only [flip, ↓reduceIte]; cases h : τ i₀ <;> cases b <;> simp_all)
  omega

private lemma two_mul_card_eval_eq {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I) (b : Bool) :
    2 * #(univ.filter fun σ : I → Bool ↦ σ i₀ = b) = Fintype.card (I → Bool) :=
  (two_mul_card_filter_eval univ i₀ (fun _ _ ↦ mem_univ _) b).trans card_univ

private lemma four_mul_card_eval₂_eq {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (b₁ b₂ : Bool) :
    4 * #(univ.filter fun σ : I → Bool ↦ σ i₁ = b₁ ∧ σ i₂ = b₂) = Fintype.card (I → Bool) := by
  have hfilt : (univ.filter fun σ : I → Bool ↦ σ i₁ = b₁ ∧ σ i₂ = b₂) =
      (univ.filter fun σ : I → Bool ↦ σ i₁ = b₁).filter (fun σ ↦ σ i₂ = b₂) := by
    rw [filter_filter]
  have h2 := two_mul_card_filter_eval (univ.filter fun σ : I → Bool ↦ σ i₁ = b₁) i₂
    (fun σ hσ ↦ by rw [mem_filter] at hσ ⊢; exact ⟨mem_univ _, by simp [hne, hσ.2]⟩) b₂
  have h1 := two_mul_card_eval_eq (I := I) i₁ b₁
  rw [hfilt]; omega

/-- For any finite weighted digraph $D$ with nonnegative arc weights and any spanning subdigraph
$R \in \mathcal{B}(D)$, $w(D)/4 + w(R)/4 \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_inBipartiteIndepClass [Fintype V] {D R : Digraph V} {w : V → V → ℝ}
    (hw : IsNonnegArcWeight D w) (hR : InBipartiteIndepClass D R) :
    totalWeight D w / 4 + totalWeight R w / 4 ≤ mac D w := by
  classical
  rw [inBipartiteIndepClass_iff] at hR
  let Xpart : R.WCC → Set V := fun C ↦ Classical.choose (hR.2 C)
  have hspecX := fun C ↦ Classical.choose_spec (hR.2 C)
  let Ypart : R.WCC → Set V := fun C ↦ Classical.choose (hspecX C)
  have hspecY : ∀ C : R.WCC, Disjoint (Xpart C) (Ypart C) ∧ Xpart C ∪ Ypart C = C.carrier ∧
      (∀ u ∈ Xpart C, ∀ v ∈ Xpart C, ¬ D.Adj u v) ∧ (∀ u ∈ Ypart C, ∀ v ∈ Ypart C, ¬ D.Adj u v) :=
    fun C ↦ Classical.choose_spec (hspecX C)
  let side : V → Bool := fun v ↦ decide (v ∈ Xpart (R.toWCC v))
  have hmemY : ∀ v : V, side v = false → v ∈ Ypart (R.toWCC v) := fun v hf ↦
    ((hspecY (R.toWCC v)).2.1.symm ▸ Digraph.WCC.mem_carrier_self R v).resolve_left
      (by simpa [side] using hf)
  have hside_ne : ∀ {u v : V}, D.Adj u v → R.toWCC u = R.toWCC v → side u ≠ side v := by
    intro u v huv hsame hseq; cases hsu : side u
    · exact (hspecY (R.toWCC u)).2.2.2 u (hmemY u hsu)
        v (hsame ▸ hmemY v (hseq.symm.trans hsu)) huv
    · have huX : u ∈ Xpart (R.toWCC u) := by simpa [side] using hsu
      have hvX : v ∈ Xpart (R.toWCC v) := by simpa [side] using hseq.symm.trans hsu
      exact (hspecY (R.toWCC u)).2.2.1 u huX v (hsame ▸ hvX) huv
  let cutSet : (R.WCC → Bool) → Finset V := fun σ ↦ univ.filter fun v ↦ σ (R.toWCC v) = side v
  let N : ℝ := (Fintype.card (R.WCC → Bool) : ℝ)
  have hN_pos : 0 < N := by
    have : Nonempty (R.WCC → Bool) := ⟨fun _ ↦ true⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ σ : R.WCC → Bool, dicutWeight D w (cutSet σ) (cutSet σ)ᶜ ≤ N * mac D w :=
    (sum_le_sum fun σ _ ↦ dicutWeight_compl_le_mac D w (cutSet σ)).trans (by simp [N])
  have hsum_ge : (totalWeight D w / 4 + totalWeight R w / 4) * N ≤
      ∑ σ : R.WCC → Bool, dicutWeight D w (cutSet σ) (cutSet σ)ᶜ := by
    rw [sum_dicutWeight_compl_eq, totalWeight_eq_sum, totalWeight_eq_sum]
    have hlhs : ((∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0) / 4 +
          (∑ u : V, ∑ v : V, if R.Adj u v then w u v else 0) / 4) * N =
        ∑ u : V, ∑ v : V, ((if D.Adj u v then w u v else 0) * (N / 4) +
          (if R.Adj u v then w u v else 0) * (N / 4)) := by
      have hdiv : ((∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0) / 4 +
            (∑ u : V, ∑ v : V, if R.Adj u v then w u v else 0) / 4) * N =
          (∑ u : V, ∑ v : V, if D.Adj u v then w u v else 0) * (N / 4) +
            (∑ u : V, ∑ v : V, if R.Adj u v then w u v else 0) * (N / 4) := by ring
      rw [hdiv, sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by rw [sum_mul, sum_mul, ← sum_add_distrib]
    rw [hlhs]; refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    by_cases huvD : D.Adj u v
    · have hw_uv : 0 ≤ w u v := isNonnegArcWeight_iff.mp hw huvD
      by_cases hsame : R.toWCC u = R.toWCC v
      · have hsne : side u ≠ side v := hside_ne huvD hsame
        have hfilt : (univ.filter fun σ : R.WCC → Bool ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            (univ.filter fun σ : R.WCC → Bool ↦ σ (R.toWCC u) = side u) := by
          ext σ; simp only [mem_filter, mem_univ, true_and, cutSet, hsame]
          cases h1 : side u <;> cases h2 : side v <;> cases h3 : σ (R.toWCC v) <;> simp_all
        have hcast : (2 : ℝ) *
            (#(univ.filter fun σ : R.WCC → Bool ↦ σ (R.toWCC u) = side u) : ℝ) = N := by
          dsimp [N]; exact_mod_cast two_mul_card_eval_eq (R.toWCC u) (side u)
        rw [hfilt]; simp only [huvD, ite_true]
        by_cases huvR : R.Adj u v <;> simp only [huvR, ite_true, ite_false] <;> nlinarith
      · have hnR : ¬ R.Adj u v := fun hr ↦ hsame (Digraph.toWCC_eq_of_adj hr)
        have hfilt : (univ.filter fun σ : R.WCC → Bool ↦ u ∈ cutSet σ ∧ v ∉ cutSet σ) =
            (univ.filter fun σ : R.WCC → Bool ↦
              σ (R.toWCC u) = side u ∧ σ (R.toWCC v) = !side v) := by
          ext σ; simp only [mem_filter, mem_univ, true_and, cutSet]
          cases side v <;> cases σ (R.toWCC v) <;> simp
        have hcast : (4 : ℝ) * (#(univ.filter fun σ : R.WCC → Bool ↦
            σ (R.toWCC u) = side u ∧ σ (R.toWCC v) = !side v) : ℝ) = N := by
          dsimp [N]; exact_mod_cast four_mul_card_eval₂_eq hsame (side u) (!side v)
        rw [hfilt]; simp only [huvD, hnR, ite_true, ite_false]; nlinarith
    · have hnR : ¬ R.Adj u v := fun hr ↦ huvD (hR.1 hr)
      simp [huvD, hnR]
  exact le_of_mul_le_mul_right (by linarith) hN_pos

/-- A digraph $M$ is an arc matching if it is loopless and no two distinct arcs share an endpoint.
-/
def IsArcMatching (M : Digraph V) : Prop :=
  M.IsLoopless ∧ ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, M.Adj u₁ v₁ → M.Adj u₂ v₂ →
    (u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂) → u₁ = u₂ ∧ v₁ = v₂

lemma isArcMatching_def (M : Digraph V) :
    IsArcMatching M = (M.IsLoopless ∧ ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, M.Adj u₁ v₁ → M.Adj u₂ v₂ →
      (u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂) → u₁ = u₂ ∧ v₁ = v₂) := by rfl

@[simp, grind =]
theorem isArcMatching_iff {M : Digraph V} :
    IsArcMatching M ↔ M.IsLoopless ∧ ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, M.Adj u₁ v₁ → M.Adj u₂ v₂ →
      (u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂) → u₁ = u₂ ∧ v₁ = v₂ := by rfl

private lemma IsArcMatching.eq_of_underlying_adj_adj {M : Digraph V} (hM : IsArcMatching M)
    {a b c : V} (hab : M.toSimpleGraphInclusive.Adj a b)
    (hbc : M.toSimpleGraphInclusive.Adj b c) : a = c := by
  rw [isArcMatching_iff] at hM
  rcases hab with ⟨hne_ab, habM | hbaM⟩ <;> rcases hbc with ⟨_, hbcM | hcbM⟩
  · exact absurd (hM.2 habM hbcM (Or.inr (Or.inr (Or.inl rfl)))).1 hne_ab
  · exact (hM.2 habM hcbM (Or.inr (Or.inr (Or.inr rfl)))).1
  · exact (hM.2 hbaM hbcM (Or.inl rfl)).2
  · exact False.elim (hne_ab (hM.2 hbaM hcbM (Or.inr (Or.inl rfl))).2)

/-- Every arc matching $M \le D$ in a loopless digraph $D$ belongs to $\mathcal{B}(D)$. -/
theorem IsArcMatching.inBipartiteIndepClass {D M : Digraph V}
    (hM : IsArcMatching M) (hloop : D.IsLoopless) (hMD : M ≤ D) :
    InBipartiteIndepClass D M := by
  rw [inBipartiteIndepClass_iff]; refine ⟨hMD, fun C ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := C.carrier_nonempty
  have hx₀_wcc : M.toWCC x₀ = C := Digraph.WCC.mem_carrier.mp hx₀
  have hreach_iff : ∀ {a z : V}, M.toSimpleGraphInclusive.Walk a z →
      z = a ∨ M.toSimpleGraphInclusive.Adj a z := by
    intro a z p; induction p with
    | nil => exact Or.inl rfl
    | @cons u v w huv _ ih =>
      exact ih.elim (fun h ↦ h ▸ Or.inr huv)
        (fun hvw ↦ Or.inl (hM.eq_of_underlying_adj_adj huv hvw).symm)
  refine ⟨{x₀}, {y : V | M.toSimpleGraphInclusive.Adj x₀ y}, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro v hvX hvY
    exact M.toSimpleGraphInclusive.ne_of_adj hvY (Set.mem_singleton_iff.mp hvX).symm
  · ext z
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Digraph.WCC.mem_carrier, ← hx₀_wcc, Digraph.toWCC_eq_iff_reachable]
    exact ⟨fun h ↦ h.elim (fun hz ↦ hz ▸ SimpleGraph.Reachable.refl z)
      (fun hadj ↦ hadj.symm.reachable), fun ⟨p⟩ ↦ hreach_iff p.reverse⟩
  · intro u hu v hv
    rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]; exact hloop x₀
  · intro u hu v hv
    rw [hM.eq_of_underlying_adj_adj hu.symm hv]; exact hloop v

/-- For any finite loopless weighted digraph $D$ with nonnegative arc weights and any arc matching
$M \le D$, $w(D)/4 + w(M)/4 \le \mathrm{mac}(D)$. -/
theorem mac_ge_of_isArcMatching [Fintype V] {D M : Digraph V} {w : V → V → ℝ}
    (hloop : D.IsLoopless) (hw : IsNonnegArcWeight D w) (hMD : M ≤ D) (hM : IsArcMatching M) :
    totalWeight D w / 4 + totalWeight M w / 4 ≤ mac D w :=
  mac_ge_of_inBipartiteIndepClass hw (hM.inBipartiteIndepClass hloop hMD)

end BipartiteSubdigraphsAndMatchings

end Papers.arxiv_2304_10202
