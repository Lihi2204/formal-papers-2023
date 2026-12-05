module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02914.Defs
public import Papers.arxiv_2311_02914.NiceBound
public import Papers.arxiv_2311_02914.Tokens

import Papers.arxiv_2311_02914.TightConstruction

/-!
# Discharging Bounds, Cranston–Yu Theorems, and Nice Subgraph Decompositions

Combines the token-discharging machinery (`Tokens`), the sharp $\frac{5}{2} D$ nice-graph square
clique bound (`NiceBound`), and the Hocquard–Kim–Pierron extremal family (`TightConstruction`) to
prove the Cranston–Yu additive square-clique bounds, the existence of large nice subgraphs, the
exact paper-threshold discharging bound, and the structural decomposition `(S*, ord*, Wcy)` used in
the proof of the main theorem.

## Main declarations

- `two_mul_cliqueNum_le_five_mul_add_144`: Theorem `\label{CY-thm}` (part 1, $D \ge 1$):
  $2 \omega(G^2) \le 5 D + 144$.
- `two_mul_cliqueNum_le_five_mul_add_120`: Theorem `\label{CY-thm}` (part 2, $D \ge 1729$):
  $2 \omega(G^2) \le 5 D + 120$.
- `two_mul_maxSquareCliqueNum_le_five_mul_add_120`: Extremal corollary $2 f(D) \le 5 D + 120$ for
  $D \ge 1729$.
- `exists_nice_graph_card_ge_sub_60`: Theorem `\label{thm:cymainthm}` ($D \ge 1729$).
- `card_sdiff_cySubset_lt_61_of_ge_2705`: Claim `\label{claim:discharge}` at the paper threshold
  $t = D - 16$ for $D \ge 2705$.
- `exists_nice_decomp_of_gt_five_halves`: Structural decomposition `(ord, S*, ord*, Wcy)` for
  $D \ge 1729$ whenever $2 |S| > 5 D$ and every edge meets $S$.
- `thm_modify_exists_nice_subgraph`: Theorem `\label{thm:modify}` ($D \ge 1729$, hence also
  $D \ge 1732$ and $D \ge 1733$).

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
- Theorem `\label{CY-thm}` (lines 171–176): `two_mul_cliqueNum_le_five_mul_add_144`,
  `two_mul_cliqueNum_le_five_mul_add_120`, `two_mul_maxSquareCliqueNum_le_five_mul_add_120`.
- Theorem `\label{thm:cymainthm}` (lines 327–331): `exists_nice_graph_card_ge_sub_60`.
- Theorem `\label{thm:modify}` (lines 336–340, restated lines 1847–1851) and Appendix Claim
  `\label{claim:discharge}` (lines 2158–2201): `card_sdiff_cySubset_lt_61_of_ge_2705`,
  `exists_nice_decomp_of_gt_five_halves`, `thm_modify_exists_nice_subgraph`.

## Formalization Notes

In `arXiv:2311.02914` (Appendix, Claim `\label{claim:discharge}`, line 2168), the displayed
algebraic reduction `(15 D + 6 * 72) / (D / 4 - 4) = 60 + 12 * 144 / (D - 4)` omits the `60 * 16`
numerator term and uses `D - 4` in place of `D - 16` (the exact identity is
`60 + 2688 / (D - 16)`). Consequently, the fixed threshold `t = D - 16` yields `#(badSet) < 61`
for `D ≥ 2705` (`card_sdiff_cySubset_lt_61_of_ge_2705`). Using the sharp token bound with `t = D`
(when `5 * D + 6 < 2 * #S`) and `t = D - 6` (when `5 * D < 2 * #S ≤ 5 * D + 6`) establishes
Theorem `\label{CY-thm}` (part 2), Theorem `\label{thm:cymainthm}`, and Theorem `\label{thm:modify}`
for all `D ≥ 1729`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### 1. Discharging Helpers and Cranston–Yu Bounds (Theorem `CY-thm`) -/

section CranstonYuBounds

private lemma le_of_mul_lt_succ_mul {a b t : ℕ} (h : a * t < (b + 1) * t) : a ≤ b := by
  by_contra! hgt
  have hle : (b + 1) * t ≤ a * t := Nat.mul_le_mul_right t hgt
  omega

private lemma cyGraph_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {t : ℕ}
    [DecidableRel (cyGraph G S ord t).Adj] :
    (cyGraph G S ord t).maxDegree ≤ G.maxDegree := by
  refine (cyGraph G S ord t).maxDegree_le_of_forall_degree_le G.maxDegree fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card fun w hw ↦ ?_).trans
    ((card_neighborFinset_eq_degree G v).trans_le (G.degree_le_maxDegree v))
  exact (G.mem_neighborFinset v w).mpr
    (cyGraph_le (((cyGraph G S ord t).mem_neighborFinset v w).mp hw))

private lemma exists_badSet_card_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D)
    {S : Finset V} (hS : (G.graphPower 2).IsClique (S : Set V)) (hgt : 5 * D + 6 < 2 * #S) :
    ∃ k : ℕ, k * D ≤ 24 * #S ∧ 2 * #S ≤ 5 * D + 2 * k := by
  classical
  let G' : SimpleGraph V := deleteEdgesOutside G (S : Set V)
  have hG' : G'.IsDegenerate 2 := hG.mono_graph deleteEdgesOutside_le
  have hΔ' : G'.maxDegree ≤ D := deleteEdgesOutside_maxDegree_le.trans hΔ
  have hS' : (G'.graphPower 2).IsClique (S : Set V) :=
    isClique_graphPower_two_deleteEdgesOutside_iff.mpr hS
  have hedge : ∀ u v, G'.Adj u v → u ∈ S ∨ v ∈ S := fun _ _ h ↦ (deleteEdgesOutside_adj.mp h).2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ord, hord, hmax⟩ := exists_isLaterDegeneracyOrdering_max_firstIndex hG' hSne
  have hSlack := hSlack_of_two_mul_t_add hord hΔ' hS' (t := D) (by omega)
  have hbad : #(badSet G' S ord D) * D ≤ 24 * #S := card_badSet_mul_le hord hΔ' le_rfl hSlack
  have hNice : IsNice (cyGraph G' S ord D) (cySubset G' S ord D : Set V) :=
    cyGraph_isNice hord hΔ' hS' hSlack hSne hmax hedge
  have hΔstar : (cyGraph G' S ord D).maxDegree ≤ D := cyGraph_maxDegree_le.trans hΔ'
  have h5D : 2 * #(cySubset G' S ord D) ≤ 5 * D :=
    two_mul_card_le_five_mul_of_isNice hD hΔstar hNice
  have hpart : #(S \ cySubset G' S ord D) + #(cySubset G' S ord D) = #S :=
    Finset.card_sdiff_add_card_eq_card cySubset_subset
  have hsdiff : #(S \ cySubset G' S ord D) ≤ #(badSet G' S ord D) :=
    Finset.card_le_card sdiff_cySubset_subset_badSet
  exact ⟨#(badSet G' S ord D), hbad, by omega⟩

/-- Theorem `\label{CY-thm}` (part 1): every finite $2$-degenerate graph $G$ with $\Delta(G) \le D$
($D \ge 1$) satisfies $2 \omega(G^2) \le 5 D + 144$. -/
theorem two_mul_cliqueNum_le_five_mul_add_144 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D) :
    2 * (G.graphPower 2).cliqueNum ≤ 5 * D + 144 := by
  classical
  obtain ⟨S, hS⟩ := (G.graphPower 2).exists_isNClique_cliqueNum
  rw [← hS.card_eq]
  by_cases hle : 2 * #S ≤ 5 * D + 6
  · omega
  · obtain ⟨k, hk1, hk2⟩ := exists_badSet_card_bounds hD hG hΔ hS.isClique (by omega)
    have h3 : #S ≤ 3 * D - 1 := isClique_card_le_three_mul_sub_one hD hG hΔ hS.isClique
    have hk : k ≤ 71 := le_of_mul_lt_succ_mul (by omega : k * D < (71 + 1) * D)
    omega

/-- Theorem `\label{CY-thm}` (part 2): every finite $2$-degenerate graph $G$ with $\Delta(G) \le D$
and $D \ge 1729$ satisfies $2 \omega(G^2) \le 5 D + 120$. -/
theorem two_mul_cliqueNum_le_five_mul_add_120 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1729 ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D) :
    2 * (G.graphPower 2).cliqueNum ≤ 5 * D + 120 := by
  classical
  obtain ⟨S, hS⟩ := (G.graphPower 2).exists_isNClique_cliqueNum
  have h144 : 2 * #S ≤ 5 * D + 144 :=
    hS.card_eq.symm ▸ two_mul_cliqueNum_le_five_mul_add_144 (by omega) hG hΔ
  rw [← hS.card_eq]
  by_cases hle : 2 * #S ≤ 5 * D + 6
  · omega
  · obtain ⟨k, hk1, hk2⟩ := exists_badSet_card_bounds (by omega) hG hΔ hS.isClique (by omega)
    have hk : k ≤ 60 := le_of_mul_lt_succ_mul (by omega : k * D < (60 + 1) * D)
    omega

/-- Corollary of Theorem `\label{CY-thm}` (part 2): for every $D \ge 1729$, the extremal
square-clique number satisfies $2 f(D) \le 5 D + 120$. -/
theorem two_mul_maxSquareCliqueNum_le_five_mul_add_120 {D : ℕ} (hD : 1729 ≤ D) :
    2 * maxSquareCliqueNum D ≤ 5 * D + 120 := by
  classical
  obtain ⟨_, G, S, hG, hdeg, hS, hcard, _⟩ :=
    exists_graph_attaining_maxSquareCliqueNum (D := D) (by omega)
  have hΔ : G.maxDegree ≤ D := G.maxDegree_le_of_forall_degree_le D fun v ↦ by simpa using hdeg v
  have hle : #S ≤ (G.graphPower 2).cliqueNum := hS.card_le_cliqueNum
  have h120 : 2 * (G.graphPower 2).cliqueNum ≤ 5 * D + 120 :=
    two_mul_cliqueNum_le_five_mul_add_120 hD hG hΔ
  omega

/-- Theorem `\label{thm:cymainthm}`: for every $D \ge 1729$, there exists a finite $2$-degenerate
graph $G$ with $\Delta(G) \le D$ that is nice with respect to a clique $S$ in $G^2$ of size at
least $f(D) - 60$. -/
theorem exists_nice_graph_card_ge_sub_60 {D : ℕ} (hD : 1729 ≤ D) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      G.IsDegenerate 2 ∧ (∀ v, (G.neighborSet v).ncard ≤ D) ∧
        IsNice G (S : Set (Fin n)) ∧ maxSquareCliqueNum D ≤ #S + 60 := by
  let e : HKPVertex D ≃ Fin (Fintype.card (HKPVertex D)) := Fintype.equivFin (HKPVertex D)
  let G : SimpleGraph (Fin (Fintype.card (HKPVertex D))) := (hkpGraph D).comap e.symm
  let iso : hkpGraph D ≃g G := { toEquiv := e, map_rel_iff' := by intro u v; simp [G] }
  let S : Finset (Fin (Fintype.card (HKPVertex D))) := (hkpClique D).map e.toEmbedding
  refine ⟨Fintype.card (HKPVertex D), G, S, iso.isDegenerate_iff.mp (hkpGraph_isDegenerate_two D),
    fun v ↦ ?_, ?_, ?_⟩
  · have himg : G.neighborSet v = e '' (hkpGraph D).neighborSet (e.symm v) := by
      ext w
      refine ⟨fun hadj ↦ ⟨e.symm w, hadj, e.apply_symm_apply w⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩
      change (hkpGraph D).Adj (e.symm v) (e.symm (e u))
      rwa [e.symm_apply_apply]
    rw [himg, Set.ncard_image_of_injective _ e.injective, ncard_neighborSet]
    exact hkpGraph_degree_le (by omega) _
  · simpa [S, iso, Finset.coe_map] using (iso_isNice_iff iso).mp (hkpGraph_isNice D)
  · have hScard : #S = 5 * D / 2 := by rw [Finset.card_map, card_hkpClique]
    have h120 := two_mul_maxSquareCliqueNum_le_five_mul_add_120 hD
    omega

end CranstonYuBounds

/-! ### 2. Claim `claim:discharge` and Theorem `thm:modify` Decompositions -/

section ModifyDecomposition

/-- Claim `\label{claim:discharge}` at the paper threshold $t = D - 16$: for $D \ge 2705$, any
clique $S$ in $G^2$ with $2 |S| > 5 D$ and any later $2$-degeneracy ordering `ord` satisfy
$|S \setminus S^*| < 61$ and $|W| < 61$. -/
theorem card_sdiff_cySubset_lt_61_of_ge_2705 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ} (hD : 2705 ≤ D) (hΔ : G.maxDegree ≤ D)
    {S : Finset V} (hS : (G.graphPower 2).IsClique (S : Set V)) (hgt : 5 * D < 2 * #S)
    {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord) :
    #(S \ cySubset G S ord (D - 16)) < 61 ∧ #(laterOfNonbasic G S ord (D - 16)) < 61 := by
  have h144 : 2 * #S ≤ 5 * D + 144 :=
    (Nat.mul_le_mul_left 2 hS.card_le_cliqueNum).trans
      (two_mul_cliqueNum_le_five_mul_add_144 (by omega) hord.isDegenerate hΔ)
  have hSlack := hSlack_of_paper_bound hord hΔ hS (t := D - 16) (by omega)
  have hbad_mul : #(badSet G S ord (D - 16)) * (D - 16) ≤ 24 * #S :=
    card_badSet_mul_le hord hΔ (Nat.sub_le D 16) hSlack
  have hbad : #(badSet G S ord (D - 16)) ≤ 60 := le_of_mul_lt_succ_mul
    (by omega : #(badSet G S ord (D - 16)) * (D - 16) < (60 + 1) * (D - 16))
  have hsdiff : #(S \ cySubset G S ord (D - 16)) ≤ #(badSet G S ord (D - 16)) :=
    Finset.card_le_card sdiff_cySubset_subset_badSet
  have hlat : #(laterOfNonbasic G S ord (D - 16)) ≤ #(badSet G S ord (D - 16)) :=
    Finset.card_le_card laterOfNonbasic_subset_badSet
  omega

private lemma nice_decomp_of_threshold {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D t : ℕ} (hΔ : G.maxDegree ≤ D) {S : Finset V}
    (hS : (G.graphPower 2).IsClique (S : Set V)) {ord : Fin (Fintype.card V) ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (hSne : S.Nonempty)
    (hmax : ∀ ord' : Fin (Fintype.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord' →
      (firstIndexIn S ord' hSne).val ≤ (firstIndexIn S ord hSne).val)
    (hedge : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    (hbad : #(badSet G S ord t) ≤ 60) :
    ∃ (ord₀ : Fin (Fintype.card V) ≃ V) (Sstar : Finset V)
      (ordStar : Fin (Fintype.card V) ≃ V) (Wcy : Finset V),
      IsLaterDegeneracyOrdering G 2 ord₀ ∧ Sstar ⊆ S ∧ #(S \ Sstar) ≤ 60 ∧
        IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar ∧
        #Wcy ≤ 60 ∧
        ∀ [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj],
          ∀ w ∈ restSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar,
            ∀ v₁ ∈ Sstar, ∀ v₂ ∈ Sstar, v₁ ≠ v₂ → G.Adj w v₁ → G.Adj w v₂ →
              ∀ z ∈ S \ Sstar, G.Adj w z → w ∈ Wcy := by
  refine ⟨ord, cySubset G S ord t, cyOrder G S ord t, laterOfNonbasic G S ord t,
    hord, cySubset_subset, (Finset.card_le_card sdiff_cySubset_subset_badSet).trans hbad, ?_,
    (Finset.card_le_card laterOfNonbasic_subset_badSet).trans hbad, ?_⟩
  · rw [← cyGraph_def]
    exact cyGraph_isNiceWithOrder hord hΔ hS hSlack hSne hmax hedge
  · intro _ w hw v₁ hv₁ v₂ hv₂ hne hwv₁ hwv₂ z hz hwz
    have hw_nbig : w ∉ bigSet G S ord t := fun hw_big ↦
      (mem_restSet.mp hw).2 (mem_afterSet.mpr
        ⟨fun u hu ↦ cyOrder_lt_of_mem_cySubset_mem_bigSet hu hw_big,
          ⟨v₁, hv₁, deleteEdgesOutside_adj.mpr ⟨hwv₁, Or.inr hv₁⟩⟩⟩)
    exact mem_laterOfNonbasic_of_not_mem_bigSet hord hΔ hSlack hw_nbig
      hv₁ hv₂ hne hwv₁ hwv₂ hz hwz

/-- Structural decomposition for Theorem `\label{thm:modify}`: for every $D \ge 1729$, if $G$ is
$2$-degenerate with $\Delta(G) \le D$, $S$ is a clique in $G^2$ with $2 |S| > 5 D$, and every edge
of $G$ meets $S$, then there exist a later $2$-degeneracy ordering `ord`, a subset $S^* \subseteq S$
with $|S \setminus S^*| \le 60$, a niceness ordering `ordStar` of `deleteEdgesOutside G S*`, and a
set $W_{\mathrm{CY}}$ of size at most $60$ capturing every vertex of $R^*$ adjacent to at least two
vertices of $S^*$ and to some vertex of $S \setminus S^*$. -/
theorem exists_nice_decomp_of_gt_five_halves {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hD : 1729 ≤ D) (hG : G.IsDegenerate 2)
    (hΔ : G.maxDegree ≤ D) {S : Finset V} (hS : (G.graphPower 2).IsClique (S : Set V))
    (hgt : 5 * D < 2 * #S) (hedge : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    ∃ (ord : Fin (Fintype.card V) ≃ V) (Sstar : Finset V)
      (ordStar : Fin (Fintype.card V) ≃ V) (Wcy : Finset V),
      IsLaterDegeneracyOrdering G 2 ord ∧ Sstar ⊆ S ∧ #(S \ Sstar) ≤ 60 ∧
        IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar ∧
        #Wcy ≤ 60 ∧
        ∀ [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj],
          ∀ w ∈ restSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar,
            ∀ v₁ ∈ Sstar, ∀ v₂ ∈ Sstar, v₁ ≠ v₂ → G.Adj w v₁ → G.Adj w v₂ →
              ∀ z ∈ S \ Sstar, G.Adj w z → w ∈ Wcy := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ord, hord, hmax⟩ := exists_isLaterDegeneracyOrdering_max_firstIndex hG hSne
  by_cases hcase : 5 * D + 6 < 2 * #S
  · have h144 : 2 * #S ≤ 5 * D + 144 :=
      (Nat.mul_le_mul_left 2 hS.card_le_cliqueNum).trans
        (two_mul_cliqueNum_le_five_mul_add_144 (by omega) hG hΔ)
    have hSlack := hSlack_of_two_mul_t_add hord hΔ hS (t := D) (by omega)
    have hbad_mul : #(badSet G S ord D) * D ≤ 24 * #S := card_badSet_mul_le hord hΔ le_rfl hSlack
    have hbad : #(badSet G S ord D) ≤ 60 :=
      le_of_mul_lt_succ_mul (by omega : #(badSet G S ord D) * D < (60 + 1) * D)
    exact nice_decomp_of_threshold hΔ hS hord hSne hmax hedge hSlack hbad
  · have hSlack := hSlack_of_two_mul_t_add hord hΔ hS (t := D - 6) (by omega)
    have hbad_mul : #(badSet G S ord (D - 6)) * (D - 6) ≤ 24 * #S :=
      card_badSet_mul_le hord hΔ (Nat.sub_le D 6) hSlack
    have hbad : #(badSet G S ord (D - 6)) ≤ 60 := le_of_mul_lt_succ_mul
      (by omega : #(badSet G S ord (D - 6)) * (D - 6) < (60 + 1) * (D - 6))
    exact nice_decomp_of_threshold hΔ hS hord hSne hmax hedge hSlack hbad

/-- Theorem `\label{thm:modify}`: for every $D \ge 1729$ (in particular $D \ge 1732$ and
$D \ge 1733$), if a finite $2$-degenerate graph $G$ with $\Delta(G) \le D$ satisfies
$\omega(G^2) = f(D) > \frac{5}{2} D$, then $G$ has a spanning subgraph $G^*$ that is nice with
respect to a clique $S^*$ in $(G^*)^2$ of size $|S^*| \ge f(D) - 60$. -/
theorem thm_modify_exists_nice_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1729 ≤ D) (hG : G.IsDegenerate 2) (hΔ : G.maxDegree ≤ D)
    (hMax : (G.graphPower 2).cliqueNum = maxSquareCliqueNum D)
    (hgt : 5 * D < 2 * maxSquareCliqueNum D) :
    ∃ (Gstar : SimpleGraph V) (Sstar : Finset V),
      Gstar ≤ G ∧ IsNice Gstar (Sstar : Set V) ∧ maxSquareCliqueNum D ≤ #Sstar + 60 := by
  classical
  obtain ⟨S, hS⟩ := (G.graphPower 2).exists_isNClique_cliqueNum
  have hScard : #S = maxSquareCliqueNum D := hS.card_eq.trans hMax
  let G' : SimpleGraph V := deleteEdgesOutside G (S : Set V)
  have hG' : G'.IsDegenerate 2 := hG.mono_graph deleteEdgesOutside_le
  have hΔ' : G'.maxDegree ≤ D := deleteEdgesOutside_maxDegree_le.trans hΔ
  have hS' : (G'.graphPower 2).IsClique (S : Set V) :=
    isClique_graphPower_two_deleteEdgesOutside_iff.mpr hS.isClique
  have hedge : ∀ u v, G'.Adj u v → u ∈ S ∨ v ∈ S := fun _ _ h ↦ (deleteEdgesOutside_adj.mp h).2
  obtain ⟨_, Sstar, ordStar, _, _, hsub, hsdiff, hNiceOrd, _, _⟩ :=
    exists_nice_decomp_of_gt_five_halves hD hG' hΔ' hS' (by omega) hedge
  have hpart : #(S \ Sstar) + #Sstar = #S := Finset.card_sdiff_add_card_eq_card hsub
  exact ⟨deleteEdgesOutside G' (Sstar : Set V), Sstar,
    deleteEdgesOutside_le.trans deleteEdgesOutside_le, hNiceOrd.isNice, by omega⟩

end ModifyDecomposition

end Papers.arxiv_2311_02914
