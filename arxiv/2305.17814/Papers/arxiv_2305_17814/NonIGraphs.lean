module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17814.Defs
import Papers.arxiv_2305_17814.LineAndClawFree
import Papers.arxiv_2305_17814.PreviousResults
import Papers.arxiv_2305_17814.ThetaFamilyGeneral
import Papers.arxiv_2305_17814.ThetaFamilySpecial
import Papers.arxiv_2305_17814.ThetaSmallCases
import Papers.arxiv_2305_17814.ThetaWheelAndOne

/-!
# Non-$i$-Graph Theta Graphs, the Non-Theta Obstruction, and Main Characterization

This module completes the characterization of $i$-graph realizable theta graphs by proving the
remaining four non-realizability results for theta graphs
($\Theta\langle 2, 2, 4\rangle$, $\Theta\langle 2, 3, 3\rangle$, $\Theta\langle 2, 3, 4\rangle$,
and $\Theta\langle 3, 3, 3\rangle$), proving the non-realizability of the 9-vertex non-theta
obstruction $\mathfrak{T}$ (`nonThetaNonIGraph`), and assembling the complete characterization
(`thm_c_thetas`) from the positive constructions and the seven forbidden theta graphs.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2305_17814

open PaperLib PaperLib.SimpleGraph SimpleGraph

public section

variable {V : Type*}

/-! ## Shared Structural Helpers for $i$-Graph Obstructions -/

private lemma card_sdiff_symm [DecidableEq V] {G : SimpleGraph V} (X Y : ISet G) :
    (X.1 \ Y.1).card = (Y.1 \ X.1).card := by
  have h1 := Finset.card_sdiff_add_card_inter X.1 Y.1
  have h2 := Finset.card_sdiff_add_card_inter Y.1 X.1
  rw [Finset.inter_comm] at h2
  have hcard : X.1.card = Y.1.card := X.2.2.trans Y.2.2.symm
  omega

private lemma card_sdiff_le_two_of_path2 [DecidableEq V] {G : SimpleGraph V} {X A Y : ISet G}
    (hXA : (iGraph G).Adj X A) (hAY : (iGraph G).Adj A Y) : (X.1 \ Y.1).card ≤ 2 := by
  have h1 := obs_i_dist X Y
  have h2 : (iGraph G).edist X Y ≤ 2 := by
    simpa using SimpleGraph.edist_le (Walk.cons hXA (Walk.cons hAY Walk.nil))
  exact_mod_cast h1.trans h2

private lemma card_sdiff_le_three_of_path3 [DecidableEq V] {G : SimpleGraph V} {X A B Y : ISet G}
    (hXA : (iGraph G).Adj X A) (hAB : (iGraph G).Adj A B) (hBY : (iGraph G).Adj B Y) :
    (X.1 \ Y.1).card ≤ 3 := by
  have h1 := obs_i_dist X Y
  have h2 : (iGraph G).edist X Y ≤ 3 := by
    simpa using SimpleGraph.edist_le (Walk.cons hXA (Walk.cons hAB (Walk.cons hBY Walk.nil)))
  exact_mod_cast h1.trans h2

private lemma two_le_card_sdiff_of_not_adj [DecidableEq V] {G : SimpleGraph V} {X Y : ISet G}
    (hnot : ¬ (iGraph G).Adj X Y) (hne : X ≠ Y) : 2 ≤ (X.1 \ Y.1).card := by
  have hne0 : (X.1 \ Y.1).card ≠ 0 := by
    intro h0
    have hsub : X.1 ⊆ Y.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [X.2.2, Y.2.2])))
  have hne1 : (X.1 \ Y.1).card ≠ 1 := fun h1 ↦
    hnot (iGraph_adj.mpr (slideAdj_of_card_sdiff_one_of_isIndepDominatingSet X.2.1 Y.2.1
      (X.2.2.trans Y.2.2.symm) h1))
  omega

private lemma card_sdiff_eq_two_of_path2 [DecidableEq V] {G : SimpleGraph V} {X A Y : ISet G}
    (hXA : (iGraph G).Adj X A) (hAY : (iGraph G).Adj A Y)
    (hnot : ¬ (iGraph G).Adj X Y) (hne : X ≠ Y) : (X.1 \ Y.1).card = 2 :=
  le_antisymm (card_sdiff_le_two_of_path2 hXA hAY) (two_le_card_sdiff_of_not_adj hnot hne)

private lemma slide_reverse_data [DecidableEq V] {X Y : Finset V} {x y : V}
    (hx : x ∈ X) (hy : y ∉ X) (hY : Y = insert y (X.erase x)) :
    y ∈ Y ∧ x ∉ Y ∧ X = insert x (Y.erase y) := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  refine ⟨hY ▸ Finset.mem_insert_self y _, ?_, ?_⟩
  · intro h
    rw [hY, Finset.mem_insert, Finset.mem_erase] at h
    rcases h with h | ⟨hne, _⟩
    · exact hxy h
    · exact hne rfl
  · rw [hY, Finset.erase_insert (fun h ↦ hy (Finset.mem_of_mem_erase h)), Finset.insert_erase hx]

/-- Along a non-triangular two-step slide `X - A - Z` (`X ≁ Z`, `X ≠ Z`) where `A` slides `x → y`,
the new token `y` must remain in `Z` and the old token `x` cannot return to `Z`. -/
private lemma mem_of_slide_not_adj [DecidableEq V] {G : SimpleGraph V} {X A Z : ISet G}
    {x y : V} (hx : x ∈ X.1) (hy : y ∉ X.1) (hxy : G.Adj x y)
    (hA : A.1 = insert y (X.1.erase x)) (hAZ : (iGraph G).Adj A Z)
    (hnot : ¬ (iGraph G).Adj X Z) (hne : X ≠ Z) : y ∈ Z.1 ∧ x ∉ Z.1 := by
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hAZ) with ⟨a, haA, z, hzA, haz, hZ⟩
  have hya : y ≠ a := fun hEq ↦ hnot ((lem_i_claw hx hy hxy hA haA hzA haz hZ hne).mpr hEq)
  have hyZ : y ∈ Z.1 :=
    hZ ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hya, hA ▸ Finset.mem_insert_self y _⟩)
  have hxZ : x ∉ Z.1 := fun hxZ ↦ Z.2.1.isIndepSet hxZ hyZ hxy.ne hxy
  exact ⟨hyZ, hxZ⟩

/-- Two distinct non-adjacent neighbours `A` and `B` of `X` in `iGraph G` slide distinct tokens
`x₁ ≠ x₂` to distinct external vertices `y₁ ≠ y₂`, with no edges `x₁ ~ y₂` or `x₂ ~ y₁`. -/
private lemma slide_nonadj_nbrs [DecidableEq V] {G : SimpleGraph V} {X A B : ISet G}
    {x₁ y₁ x₂ y₂ : V} (hx₁ : x₁ ∈ X.1) (hy₁ : y₁ ∉ X.1) (hxy₁ : G.Adj x₁ y₁)
    (hA : A.1 = insert y₁ (X.1.erase x₁)) (hx₂ : x₂ ∈ X.1) (hy₂ : y₂ ∉ X.1) (hxy₂ : G.Adj x₂ y₂)
    (hB : B.1 = insert y₂ (X.1.erase x₂)) (hAB : ¬ (iGraph G).Adj A B) (hAB_ne : A ≠ B) :
    x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ ¬ G.Adj x₁ y₂ ∧ ¬ G.Adj x₂ y₁ := by
  obtain ⟨hy₁A, hx₁A, hX_from_A⟩ := slide_reverse_data hx₁ hy₁ hA
  have hx₁₂ : x₁ ≠ x₂ := fun hEq ↦
    hAB ((lem_i_claw hy₁A hx₁A hxy₁.symm hX_from_A hx₂ hy₂ hxy₂ hB hAB_ne).mpr hEq)
  have hx₁B : x₁ ∈ B.1 := hB ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₂, hx₁⟩)
  have hx₂A : x₂ ∈ A.1 := hA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩)
  have hy₂B : y₂ ∈ B.1 := hB ▸ Finset.mem_insert_self y₂ _
  have hnx₁y₂ : ¬ G.Adj x₁ y₂ := B.2.1.isIndepSet hx₁B hy₂B (fun h ↦ hy₂ (h ▸ hx₁))
  have hnx₂y₁ : ¬ G.Adj x₂ y₁ := A.2.1.isIndepSet hx₂A hy₁A (fun h ↦ hy₁ (h ▸ hx₂))
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hnx₁y₂ (h ▸ hxy₁)
  exact ⟨hx₁₂, hy₁₂, hnx₁y₂, hnx₂y₁⟩

/-- In a neighbour `A = insert y₁ (X.erase x₁)` of `X`, the only vertex of `X` adjacent to `y₁`
is `x₁`. -/
private lemma eq_of_mem_of_adj_slide [DecidableEq V] {G : SimpleGraph V} {X A : ISet G}
    {x₁ y₁ u : V} (hy₁ : y₁ ∉ X.1) (hA : A.1 = insert y₁ (X.1.erase x₁))
    (hu : u ∈ X.1) (huy₁ : G.Adj u y₁) : u = x₁ := by
  by_contra hne
  have huA : u ∈ A.1 := hA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hu⟩)
  have hy₁A : y₁ ∈ A.1 := hA ▸ Finset.mem_insert_self y₁ _
  exact A.2.1.isIndepSet huA hy₁A (fun h ↦ hy₁ (h ▸ hu)) huy₁

private lemma insert_erase_swap [DecidableEq V] {X : Finset V} {a b c d : V}
    (hbc : b ≠ c) (had : a ≠ d) :
    insert c ((insert d (X.erase b)).erase a) = insert d ((insert c (X.erase a)).erase b) := by
  ext v; simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hva, rfl | ⟨hvb, hvX⟩⟩)
    · exact Or.inr ⟨hbc.symm, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hvb, Or.inr ⟨hva, hvX⟩⟩
  · rintro (rfl | ⟨hvb, rfl | ⟨hva, hvX⟩⟩)
    · exact Or.inr ⟨had.symm, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hva, Or.inr ⟨hvb, hvX⟩⟩

/-- If `C = insert y₃ (X.erase x₃)` and `A = insert y₁ (X.erase x₁)` are non-adjacent neighbours
of `X`, then no non-`A`-adjacent neighbour `Z` of `C` with `X ≁ Z` can contain `y₁`. -/
private lemma not_mem_of_slide_nbr_not_adj [DecidableEq V] {G : SimpleGraph V} {X A C Z : ISet G}
    {x₁ y₁ x₃ y₃ : V} (hx₁ : x₁ ∈ X.1) (hy₁ : y₁ ∉ X.1) (hxy₁ : G.Adj x₁ y₁)
    (hA : A.1 = insert y₁ (X.1.erase x₁)) (hx₃ : x₃ ∈ X.1) (hy₃ : y₃ ∉ X.1) (hxy₃ : G.Adj x₃ y₃)
    (hC : C.1 = insert y₃ (X.1.erase x₃)) (hCZ : (iGraph G).Adj C Z)
    (hnotAC : ¬ (iGraph G).Adj A C) (hAC_ne : A ≠ C) (hnotXZ : ¬ (iGraph G).Adj X Z)
    (hXZ_ne : X ≠ Z) (hnotAZ : ¬ (iGraph G).Adj A Z) : y₁ ∉ Z.1 := by
  obtain ⟨hx₁₃, hy₁₃, _, _⟩ := slide_nonadj_nbrs hx₁ hy₁ hxy₁ hA hx₃ hy₃ hxy₃ hC hnotAC hAC_ne
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hCZ) with ⟨a, haC, u, huC, hau, hZ⟩
  intro hy₁Z
  have hy₁C : y₁ ∉ C.1 := by
    intro h; rw [hC, Finset.mem_insert, Finset.mem_erase] at h
    rcases h with h | ⟨_, hX⟩
    · exact hy₁₃ h
    · exact hy₁ hX
  have hu_eq : u = y₁ := by
    rw [hZ, Finset.mem_insert, Finset.mem_erase] at hy₁Z
    rcases hy₁Z with h | ⟨_, hCmem⟩
    · exact h.symm
    · exact (hy₁C hCmem).elim
  subst hu_eq
  have hy₃a : y₃ ≠ a := fun hEq ↦
    hnotXZ ((lem_i_claw hx₃ hy₃ hxy₃ hC haC huC hau hZ hXZ_ne).mpr hEq)
  have haX : a ∈ X.1 := by
    rw [hC, Finset.mem_insert, Finset.mem_erase] at haC
    rcases haC with h | ⟨_, hX⟩
    · exact (hy₃a h.symm).elim
    · exact hX
  have ha_eq : a = x₁ := eq_of_mem_of_adj_slide hy₁ hA haX hau
  subst ha_eq
  have hx₃A : x₃ ∈ A.1 := hA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₃.symm, hx₃⟩)
  have hy₃A : y₃ ∉ A.1 := by
    intro h; rw [hA, Finset.mem_insert, Finset.mem_erase] at h
    rcases h with h | ⟨_, hX⟩
    · exact hy₁₃ h.symm
    · exact hy₃ hX
  have hZ_from_A : Z.1 = insert y₃ (A.1.erase x₃) := by
    rw [hZ, hC, hA]
    exact insert_erase_swap (fun h ↦ hy₁ (h ▸ hx₃)) (fun h ↦ hy₃ (h ▸ hx₁))
  exact hnotAZ (iGraph_adj.mpr (slideAdj_iff_insert_erase.mpr
    ⟨x₃, hx₃A, y₃, hy₃A, hxy₃, hZ_from_A⟩))

/-- Structure of an induced 5-cycle `X - A - Y - B₂ - B₁ - X` in `iGraph G`: given the slides
`A = insert y₁ (X.erase x₁)` and `B₁ = insert y₂ (X.erase x₂)`, there exists an external vertex
`z ∉ X` adjacent to both `x₁` and `x₂` such that `B₂ = insert z (B₁.erase x₁)` and
`Y = insert y₁ (insert z ((X.erase x₁).erase x₂))`. -/
private lemma slideAdj_C5_struct [DecidableEq V] {G : SimpleGraph V} {X A Y B₁ B₂ : ISet G}
    {x₁ y₁ x₂ y₂ : V} (hx₁ : x₁ ∈ X.1) (hy₁ : y₁ ∉ X.1) (hxy₁ : G.Adj x₁ y₁)
    (hA : A.1 = insert y₁ (X.1.erase x₁)) (hx₂ : x₂ ∈ X.1) (hy₂ : y₂ ∉ X.1) (hxy₂ : G.Adj x₂ y₂)
    (hB₁ : B₁.1 = insert y₂ (X.1.erase x₂))
    (hAY : (iGraph G).Adj A Y) (hB₁B₂ : (iGraph G).Adj B₁ B₂) (hB₂Y : (iGraph G).Adj B₂ Y)
    (hnotXY : ¬ (iGraph G).Adj X Y) (hXY_ne : X ≠ Y)
    (hnotXB₂ : ¬ (iGraph G).Adj X B₂) (hXB₂_ne : X ≠ B₂)
    (hnotAB₁ : ¬ (iGraph G).Adj A B₁) (hAB₁_ne : A ≠ B₁)
    (hnotAB₂ : ¬ (iGraph G).Adj A B₂) (hnotB₁Y : ¬ (iGraph G).Adj B₁ Y) :
    ∃ z : V, z ∉ X.1 ∧ z ≠ y₁ ∧ z ≠ y₂ ∧ G.Adj x₁ z ∧ G.Adj x₂ z ∧
      B₂.1 = insert z (B₁.1.erase x₁) ∧
      Y.1 = insert y₁ (insert z ((X.1.erase x₁).erase x₂)) := by
  obtain ⟨hx₁₂, hy₁₂, _, _⟩ := slide_nonadj_nbrs hx₁ hy₁ hxy₁ hA hx₂ hy₂ hxy₂ hB₁ hnotAB₁ hAB₁_ne
  obtain ⟨hy₁Y, hx₁Y⟩ := mem_of_slide_not_adj hx₁ hy₁ hxy₁ hA hAY hnotXY hXY_ne
  obtain ⟨hy₂B₂, _⟩ := mem_of_slide_not_adj hx₂ hy₂ hxy₂ hB₁ hB₁B₂ hnotXB₂ hXB₂_ne
  have hy₁B₂ : y₁ ∉ B₂.1 :=
    not_mem_of_slide_nbr_not_adj hx₁ hy₁ hxy₁ hA hx₂ hy₂ hxy₂ hB₁ hB₁B₂ hnotAB₁ hAB₁_ne
      hnotXB₂ hXB₂_ne hnotAB₂
  have hy₂Y : y₂ ∉ Y.1 :=
    not_mem_of_slide_nbr_not_adj hx₂ hy₂ hxy₂ hB₁ hx₁ hy₁ hxy₁ hA hAY
      (fun h ↦ hnotAB₁ h.symm) hAB₁_ne.symm hnotXY hXY_ne hnotB₁Y
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hB₂Y) with ⟨u, huB₂, v, hvB₂, _, hY_from_B₂⟩
  obtain ⟨hsB₂Y, hsYB₂⟩ := SlideAdj.sdiff_eq huB₂ hvB₂ hY_from_B₂
  have hu_eq : u = y₂ := by
    have hmem : y₂ ∈ B₂.1 \ Y.1 := Finset.mem_sdiff.mpr ⟨hy₂B₂, hy₂Y⟩
    rw [hsB₂Y, Finset.mem_singleton] at hmem
    exact hmem.symm
  have hv_eq : v = y₁ := by
    have hmem : y₁ ∈ Y.1 \ B₂.1 := Finset.mem_sdiff.mpr ⟨hy₁Y, hy₁B₂⟩
    rw [hsYB₂, Finset.mem_singleton] at hmem
    exact hmem.symm
  subst u v
  have hx₁B₂ : x₁ ∉ B₂.1 := fun hx₁B₂ ↦
    hx₁Y (hY_from_B₂ ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun h ↦ hy₂ (h ▸ hx₁), hx₁B₂⟩))
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hB₁B₂) with ⟨a, haB₁, z, hzB₁, haz, hB₂_eq⟩
  have ha_eq : a = x₁ := by
    have hx₁B₁ : x₁ ∈ B₁.1 := hB₁ ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₂, hx₁⟩)
    have hmem : x₁ ∈ B₁.1 \ B₂.1 := Finset.mem_sdiff.mpr ⟨hx₁B₁, hx₁B₂⟩
    rw [(SlideAdj.sdiff_eq haB₁ hzB₁ hB₂_eq).1, Finset.mem_singleton] at hmem
    exact hmem.symm
  subst a
  have hzX : z ∉ X.1 := fun hzX ↦ X.2.1.isIndepSet hx₁ hzX haz.ne haz
  have hzy₁ : z ≠ y₁ := fun h ↦ hy₁B₂ (h ▸ hB₂_eq ▸ Finset.mem_insert_self z _)
  have hzy₂ : z ≠ y₂ := fun h ↦ hzB₁ (h ▸ hB₁ ▸ Finset.mem_insert_self y₂ _)
  have hY_eq : Y.1 = insert y₁ (insert z ((X.1.erase x₁).erase x₂)) := by
    rw [hY_from_B₂, hB₂_eq, hB₁]
    ext w; simp only [Finset.mem_insert, Finset.mem_erase]
    have hx₁y₂ : x₁ ≠ y₂ := fun h ↦ hy₂ (h ▸ hx₁)
    constructor
    · rintro (rfl | ⟨hwy₂, rfl | ⟨hwx₁, rfl | ⟨hwx₂, hwX⟩⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hwy₂ rfl).elim
      · exact Or.inr (Or.inr ⟨hwx₂, hwx₁, hwX⟩)
    · rintro (rfl | rfl | ⟨hwx₂, hwx₁, hwX⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hzy₂, Or.inl rfl⟩
      · exact Or.inr ⟨fun h ↦ hy₂ (h ▸ hwX), Or.inr ⟨hwx₁, Or.inr ⟨hwx₂, hwX⟩⟩⟩
  have hx₂A : x₂ ∈ A.1 := hA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩)
  have hzA : z ∉ A.1 := by
    intro h; rw [hA, Finset.mem_insert, Finset.mem_erase] at h
    rcases h with h | ⟨_, hX⟩
    · exact hzy₁ h
    · exact hzX hX
  have hY_from_A : Y.1 = insert z (A.1.erase x₂) := by
    rw [hY_eq, hA]
    ext w; simp only [Finset.mem_insert, Finset.mem_erase]
    have hy₁x₂ : y₁ ≠ x₂ := fun h ↦ hy₁ (h ▸ hx₂)
    constructor
    · rintro (rfl | rfl | ⟨hwx₂, hwx₁, hwX⟩)
      · exact Or.inr ⟨hy₁x₂, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hwx₂, Or.inr ⟨hwx₁, hwX⟩⟩
    · rintro (rfl | ⟨hwx₂, rfl | ⟨hwx₁, hwX⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hwx₂, hwx₁, hwX⟩)
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hAY) with ⟨p, hpA, q, hqA, hpq, hY_from_A'⟩
  obtain ⟨hp_eq, hq_eq⟩ := SlideAdj.unique_witness hpA hqA hY_from_A' hx₂A hzA hY_from_A
  have hx₂z : G.Adj x₂ z := hp_eq ▸ hq_eq ▸ hpq
  exact ⟨z, hzX, hzy₁, hzy₂, haz, hx₂z, hB₂_eq, hY_eq⟩

private lemma theta3_adj_inl0_inr {j k l : ℕ} (e : Fin 3)
    (hi : 0 < (![j, k, l] : Fin 3 → ℕ) e - 1) :
    (theta3 j k l).Adj (Sum.inl 0) (Sum.inr ⟨e, ⟨0, hi⟩⟩) := by
  exact (thetaGraph_adj_inl_inr ![j, k, l] 0 ⟨e, ⟨0, hi⟩⟩).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma theta3_adj_inr_inl1 {j k l : ℕ} (e : Fin 3)
    (i : Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) (hi : i.1 + 1 = (![j, k, l] : Fin 3 → ℕ) e - 1) :
    (theta3 j k l).Adj (Sum.inr ⟨e, i⟩) (Sum.inl 1) := by
  exact (thetaGraph_adj_inr_inl ![j, k, l] ⟨e, i⟩ 1).mpr (Or.inr ⟨rfl, hi⟩)

private lemma theta3_adj_inr_inr_succ {j k l : ℕ} (e : Fin 3)
    (i₁ i₂ : Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) (h : i₁.1 + 1 = i₂.1) :
    (theta3 j k l).Adj (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩) := by
  exact (thetaGraph_adj_inr_inr ![j, k, l] ⟨e, i₁⟩ ⟨e, i₂⟩).mpr ⟨rfl, Or.inl h⟩

private lemma theta3_not_adj_inl0_inl1 {j k l : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ¬ (theta3 j k l).Adj (Sum.inl 0) (Sum.inl 1) := by
  intro hadj
  rcases (thetaGraph_adj_inl_inl ![j, k, l] 0 1).mp hadj with ⟨_, e, he⟩
  fin_cases e <;> simp at he <;> omega

private lemma theta3_not_adj_inl0_inr {j k l : ℕ} (e : Fin 3)
    (i : Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) (hi : i.1 ≠ 0) :
    ¬ (theta3 j k l).Adj (Sum.inl 0) (Sum.inr ⟨e, i⟩) := by
  intro hadj
  rcases (thetaGraph_adj_inl_inr ![j, k, l] 0 ⟨e, i⟩).mp hadj with ⟨_, h0⟩ | ⟨h01, _⟩
  · exact hi h0
  · exact (by decide : (0 : Fin 2) ≠ 1) h01

private lemma theta3_not_adj_inr_inl1 {j k l : ℕ} (e : Fin 3)
    (i : Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) (hi : i.1 + 1 ≠ (![j, k, l] : Fin 3 → ℕ) e - 1) :
    ¬ (theta3 j k l).Adj (Sum.inr ⟨e, i⟩) (Sum.inl 1) := by
  intro hadj
  rcases (thetaGraph_adj_inr_inl ![j, k, l] ⟨e, i⟩ 1).mp hadj with ⟨h10, _⟩ | ⟨_, h1⟩
  · exact (by decide : (1 : Fin 2) ≠ 0) h10
  · exact hi h1

private lemma theta3_not_adj_inr_inr_ne {j k l : ℕ} {e₁ e₂ : Fin 3} (hne : e₁ ≠ e₂)
    (i₁ : Fin ((![j, k, l] : Fin 3 → ℕ) e₁ - 1)) (i₂ : Fin ((![j, k, l] : Fin 3 → ℕ) e₂ - 1)) :
    ¬ (theta3 j k l).Adj (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₂, i₂⟩) := by
  intro hadj
  exact hne ((thetaGraph_adj_inr_inr ![j, k, l] ⟨e₁, i₁⟩ ⟨e₂, i₂⟩).mp hadj).1

private lemma theta3_inr_ne_inr {j k l : ℕ} {e₁ e₂ : Fin 3} (hne : e₁ ≠ e₂)
    (i₁ : Fin ((![j, k, l] : Fin 3 → ℕ) e₁ - 1)) (i₂ : Fin ((![j, k, l] : Fin 3 → ℕ) e₂ - 1)) :
    (Sum.inr ⟨e₁, i₁⟩ : Fin 2 ⊕ Σ e : Fin 3, Fin (![j, k, l] e - 1)) ≠ Sum.inr ⟨e₂, i₂⟩ :=
  fun h ↦ hne (congrArg Sigma.fst (Sum.inr.inj h))

private lemma theta3_inl0_ne_inl1 {j k l : ℕ} :
    (Sum.inl 0 : Fin 2 ⊕ Σ e : Fin 3, Fin (![j, k, l] e - 1)) ≠ Sum.inl 1 :=
  fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h)

/-- Induced 3-claw data around `Sum.inl 0` in any `iGraph` realization of `theta3 j k l`
with `2 ≤ j`, `2 ≤ k`, `2 ≤ l`. -/
private lemma theta3_three_claw {j k l n : ℕ} {G : SimpleGraph (Fin n)}
    (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) (e : theta3 j k l ≃g iGraph G) :
    let vX : Fin 2 ⊕ Σ i : Fin 3, Fin (![j, k, l] i - 1) := Sum.inl 0
    let vA : Fin 2 ⊕ Σ i : Fin 3, Fin (![j, k, l] i - 1) := Sum.inr ⟨0, ⟨0, by simp; omega⟩⟩
    let vB : Fin 2 ⊕ Σ i : Fin 3, Fin (![j, k, l] i - 1) := Sum.inr ⟨1, ⟨0, by simp; omega⟩⟩
    let vC : Fin 2 ⊕ Σ i : Fin 3, Fin (![j, k, l] i - 1) := Sum.inr ⟨2, ⟨0, by simp; omega⟩⟩
    ∃ x₁ y₁ x₂ y₂ x₃ y₃ : Fin n,
      x₁ ∈ (e vX).1 ∧ y₁ ∉ (e vX).1 ∧ G.Adj x₁ y₁ ∧ (e vA).1 = insert y₁ ((e vX).1.erase x₁) ∧
      x₂ ∈ (e vX).1 ∧ y₂ ∉ (e vX).1 ∧ G.Adj x₂ y₂ ∧ (e vB).1 = insert y₂ ((e vX).1.erase x₂) ∧
      x₃ ∈ (e vX).1 ∧ y₃ ∉ (e vX).1 ∧ G.Adj x₃ y₃ ∧ (e vC).1 = insert y₃ ((e vX).1.erase x₃) ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      ¬ G.Adj x₂ y₃ ∧ ¬ G.Adj x₃ y₂ := by
  intro vX vA vB vC
  have hXA : (iGraph G).Adj (e vX) (e vA) := e.map_rel_iff.mpr (theta3_adj_inl0_inr 0 _)
  have hXB : (iGraph G).Adj (e vX) (e vB) := e.map_rel_iff.mpr (theta3_adj_inl0_inr 1 _)
  have hXC : (iGraph G).Adj (e vX) (e vC) := e.map_rel_iff.mpr (theta3_adj_inl0_inr 2 _)
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXA) with ⟨x₁, hx₁, y₁, hy₁, hxy₁, hA⟩
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXB) with ⟨x₂, hx₂, y₂, hy₂, hxy₂, hB⟩
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXC) with ⟨x₃, hx₃, y₃, hy₃, hxy₃, hC⟩
  obtain ⟨hx₁₂, hy₁₂, _, _⟩ := slide_nonadj_nbrs hx₁ hy₁ hxy₁ hA hx₂ hy₂ hxy₂ hB
    (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
    (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
  obtain ⟨hx₁₃, hy₁₃, _, _⟩ := slide_nonadj_nbrs hx₁ hy₁ hxy₁ hA hx₃ hy₃ hxy₃ hC
    (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
    (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
  obtain ⟨hx₂₃, hy₂₃, hnx₂y₃, hnx₃y₂⟩ := slide_nonadj_nbrs hx₂ hy₂ hxy₂ hB hx₃ hy₃ hxy₃ hC
    (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
    (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
  exact ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx₁, hy₁, hxy₁, hA, hx₂, hy₂, hxy₂, hB, hx₃, hy₃, hxy₃, hC,
    hx₁₂, hx₁₃, hx₂₃, hy₁₂, hy₁₃, hy₂₃, hnx₂y₃, hnx₃y₂⟩

/-! ## Section 6: Forbidden Theta Graphs -/

/-- The theta graph $\Theta\langle 2, 2, 4\rangle$ is not an $i$-graph. -/
theorem prop_c_thet224 : ¬ IsIGraph (theta3 2 2 4) := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  let vX : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 4] i - 1) := Sum.inl 0
  let vY : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 4] i - 1) := Sum.inl 1
  let vA : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 4] i - 1) := Sum.inr ⟨0, ⟨0, by decide⟩⟩
  let vB : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 4] i - 1) := Sum.inr ⟨1, ⟨0, by decide⟩⟩
  let vC1 : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 4] i - 1) := Sum.inr ⟨2, ⟨0, by decide⟩⟩
  let vC2 : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 4] i - 1) := Sum.inr ⟨2, ⟨1, by decide⟩⟩
  let vC3 : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 4] i - 1) := Sum.inr ⟨2, ⟨2, by decide⟩⟩
  let X := e vX; let Y := e vY; let A := e vA; let B := e vB
  let C1 := e vC1; let C2 := e vC2; let C3 := e vC3
  have hXA : (iGraph G).Adj X A := e.map_rel_iff.mpr (theta3_adj_inl0_inr 0 (by decide))
  have hAY : (iGraph G).Adj A Y := e.map_rel_iff.mpr (theta3_adj_inr_inl1 0 _ rfl)
  have hXB : (iGraph G).Adj X B := e.map_rel_iff.mpr (theta3_adj_inl0_inr 1 (by decide))
  have hBY : (iGraph G).Adj B Y := e.map_rel_iff.mpr (theta3_adj_inr_inl1 1 _ rfl)
  have hXC1 : (iGraph G).Adj X C1 := e.map_rel_iff.mpr (theta3_adj_inl0_inr 2 (by decide))
  have hC1C2 : (iGraph G).Adj C1 C2 := e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 2 _ _ rfl)
  have hC2C3 : (iGraph G).Adj C2 C3 := e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 2 _ _ rfl)
  have hC3Y : (iGraph G).Adj C3 Y := e.map_rel_iff.mpr (theta3_adj_inr_inl1 2 _ rfl)
  have hnotXY : ¬ (iGraph G).Adj X Y := fun h ↦
    theta3_not_adj_inl0_inl1 (by decide) (by decide) (by decide) (e.map_rel_iff.mp h)
  have hnotAB : ¬ (iGraph G).Adj A B := fun h ↦
    theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h)
  have hnotAC1 : ¬ (iGraph G).Adj A C1 := fun h ↦
    theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h)
  have hnotBC1 : ¬ (iGraph G).Adj B C1 := fun h ↦
    theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h)
  have hnotXC2 : ¬ (iGraph G).Adj X C2 := fun h ↦
    theta3_not_adj_inl0_inr 2 _ (by decide) (e.map_rel_iff.mp h)
  have hnotAC2 : ¬ (iGraph G).Adj A C2 := fun h ↦
    theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h)
  have hnotBC2 : ¬ (iGraph G).Adj B C2 := fun h ↦
    theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h)
  rcases prop_i_C4struct hXA hAY hXB hBY hnotXY hnotAB
      (fun h ↦ theta3_inl0_ne_inl1 (e.injective h))
      (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h)) with
    ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hx₁₂, hy₁, hy₂, hy₁₂, hxy₁, hxy₂, hnx₁y₂, hnx₂y₁, _,
      hA, hB, hY⟩
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXC1) with ⟨x₃, hx₃, y₃, hy₃, hxy₃, hC1⟩
  obtain ⟨hx₁₃, hy₁₃, _, _⟩ := slide_nonadj_nbrs hx₁ hy₁ hxy₁ hA hx₃ hy₃ hxy₃ hC1 hnotAC1
    (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
  obtain ⟨hx₂₃, hy₂₃, _, _⟩ := slide_nonadj_nbrs hx₂ hy₂ hxy₂ hB hx₃ hy₃ hxy₃ hC1 hnotBC1
    (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hC1C2) with ⟨a, haC1, z, hzC1, haz, hC2⟩
  have hy₃a : y₃ ≠ a := fun hEq ↦ hnotXC2 ((lem_i_claw hx₃ hy₃ hxy₃ hC1 haC1 hzC1 haz hC2
    (fun h ↦ Sum.inl_ne_inr (e.injective h))).mpr hEq)
  have hy₃C2 : y₃ ∈ C2.1 := hC2 ▸ Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨hy₃a, hC1 ▸ Finset.mem_insert_self y₃ _⟩)
  have hle2 : (C2.1 \ Y.1).card ≤ 2 := card_sdiff_le_two_of_path2 hC2C3 hC3Y
  have hx₁Y : x₁ ∉ Y.1 := by
    rw [hY]; simp [show x₁ ≠ y₁ from fun h ↦ hy₁ (h ▸ hx₁),
      show x₁ ≠ y₂ from fun h ↦ hy₂ (h ▸ hx₁)]
  have hx₂Y : x₂ ∉ Y.1 := by
    rw [hY]; simp [show x₂ ≠ y₁ from fun h ↦ hy₁ (h ▸ hx₂),
      show x₂ ≠ y₂ from fun h ↦ hy₂ (h ▸ hx₂)]
  have hy₃Y : y₃ ∉ Y.1 := by
    rw [hY]; simp [hy₁₃.symm, hy₂₃.symm, hy₃]
  have hzY_of_sub : ∀ (u : Fin n), u ∈ C2.1 → u ∉ Y.1 → u ≠ y₃ → u ≠ z → z ∈ Y.1 := by
    intro u huC2 huY huy₃ huz
    by_contra hzY
    have hzy₃ : z ≠ y₃ := fun h ↦ hzC1 (h ▸ hC1 ▸ Finset.mem_insert_self y₃ _)
    have hsub : ({u, y₃, z} : Finset (Fin n)) ⊆ C2.1 \ Y.1 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨huC2, huY⟩
      · exact Finset.mem_sdiff.mpr ⟨hy₃C2, hy₃Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hC2 ▸ Finset.mem_insert_self w _, hzY⟩
    have hcard3 : ({u, y₃, z} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huy₃, huz]), Finset.card_pair hzy₃.symm]
    have := hcard3 ▸ Finset.card_le_card hsub
    omega
  have hz_mem_C2_eq_y₁_or_y₂ : z ∈ Y.1 → z = y₁ ∨ z = y₂ ∨ z = x₃ := by
    intro hzY
    rw [hY, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hzY
    rcases hzY with rfl | rfl | ⟨_, _, hzX⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · by_cases hzx₃ : z = x₃
      · exact Or.inr (Or.inr hzx₃)
      · exact (hzC1 (hC1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx₃, hzX⟩))).elim
  by_cases ha1 : a = x₁
  · subst a
    have hx₂C2 : x₂ ∈ C2.1 := hC2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hx₁₂.symm, hC1 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₂₃, hx₂⟩)⟩)
    have hzY : z ∈ Y.1 := hzY_of_sub x₂ hx₂C2 hx₂Y (fun h ↦ hy₃ (h ▸ hx₂))
      (fun h ↦ hzC1 (h ▸ hC1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₂₃, hx₂⟩)))
    have hzy₁ : z = y₁ := by
      rcases hz_mem_C2_eq_y₁_or_y₂ hzY with h | h | h
      · exact h
      · exact (hnx₁y₂ (h ▸ haz)).elim
      · exact (X.2.1.isIndepSet hx₁ hx₃ hx₁₃ (h ▸ haz)).elim
    subst z
    have hnot : y₁ ∉ C2.1 := not_mem_of_slide_nbr_not_adj hx₁ hy₁ hxy₁ hA hx₃ hy₃ hxy₃ hC1 hC1C2
      hnotAC1 (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h)) hnotXC2
      (fun h ↦ Sum.inl_ne_inr (e.injective h)) hnotAC2
    exact hnot (hC2 ▸ Finset.mem_insert_self y₁ _)
  · by_cases ha2 : a = x₂
    · subst a
      have hx₁C2 : x₁ ∈ C2.1 := hC2 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₁₂, hC1 ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)⟩)
      have hzY : z ∈ Y.1 := hzY_of_sub x₁ hx₁C2 hx₁Y (fun h ↦ hy₃ (h ▸ hx₁))
        (fun h ↦ hzC1 (h ▸ hC1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)))
      have hzy₂ : z = y₂ := by
        rcases hz_mem_C2_eq_y₁_or_y₂ hzY with h | h | h
        · exact (hnx₂y₁ (h ▸ haz)).elim
        · exact h
        · exact (X.2.1.isIndepSet hx₂ hx₃ hx₂₃ (h ▸ haz)).elim
      subst z
      have hnot : y₂ ∉ C2.1 := not_mem_of_slide_nbr_not_adj hx₂ hy₂ hxy₂ hB hx₃ hy₃ hxy₃ hC1 hC1C2
        hnotBC1 (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h)) hnotXC2
        (fun h ↦ Sum.inl_ne_inr (e.injective h)) hnotBC2
      exact hnot (hC2 ▸ Finset.mem_insert_self y₂ _)
    · have hx₁C2 : x₁ ∈ C2.1 := hC2 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm ha1, hC1 ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)⟩)
      have hx₂C2 : x₂ ∈ C2.1 := hC2 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm ha2, hC1 ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₂₃, hx₂⟩)⟩)
      have hsub : ({x₁, x₂, y₃} : Finset (Fin n)) ⊆ C2.1 \ Y.1 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hx₁C2, hx₁Y⟩
        · exact Finset.mem_sdiff.mpr ⟨hx₂C2, hx₂Y⟩
        · exact Finset.mem_sdiff.mpr ⟨hy₃C2, hy₃Y⟩
      have hcard3 : ({x₁, x₂, y₃} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem
            (by simp [hx₁₂, show x₁ ≠ y₃ from fun h ↦ hy₃ (h ▸ hx₁)]),
          Finset.card_pair (show x₂ ≠ y₃ from fun h ↦ hy₃ (h ▸ hx₂))]
      have := hcard3 ▸ Finset.card_le_card hsub
      omega

/-- The theta graph $\Theta\langle 2, 3, 3\rangle$ is not an $i$-graph. -/
theorem prop_c_thet233 : ¬ IsIGraph (theta3 2 3 3) := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx₁, hy₁, hxy₁, hA, hx₂, hy₂, hxy₂, hB1, hx₃, hy₃, hxy₃, hC1,
    hx₁₂, _, hx₂₃, _, _, _, _, _⟩ := theta3_three_claw (by decide) (by decide) (by decide) e
  let vY : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 3, 3] i - 1) := Sum.inl 1
  let vA : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 3, 3] i - 1) := Sum.inr ⟨0, ⟨0, by decide⟩⟩
  have hAY : (iGraph G).Adj (e vA) (e vY) := e.map_rel_iff.mpr (theta3_adj_inr_inl1 0 _ rfl)
  obtain ⟨z, hzX, _, _, _, _, _, hY1⟩ := slideAdj_C5_struct hx₁ hy₁ hxy₁ hA hx₂ hy₂ hxy₂ hB1
    hAY (e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 1 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl))
    (e.map_rel_iff.mpr (theta3_adj_inr_inl1 1 ⟨1, by decide⟩ rfl))
    (fun h ↦ theta3_not_adj_inl0_inl1 (by decide) (by decide) (by decide) (e.map_rel_iff.mp h))
    (fun h ↦ theta3_inl0_ne_inl1 (e.injective h))
    (fun h ↦ theta3_not_adj_inl0_inr 1 ⟨1, by decide⟩ (by decide) (e.map_rel_iff.mp h))
    (fun h ↦ Sum.inl_ne_inr (e.injective h))
    (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
    (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
    (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
    (fun h ↦ theta3_not_adj_inr_inl1 1 _ (by decide) (e.map_rel_iff.mp h))
  obtain ⟨w, _, _, _, _, _, _, hY2⟩ := slideAdj_C5_struct hx₁ hy₁ hxy₁ hA hx₃ hy₃ hxy₃ hC1
    hAY (e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 2 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl))
    (e.map_rel_iff.mpr (theta3_adj_inr_inl1 2 ⟨1, by decide⟩ rfl))
    (fun h ↦ theta3_not_adj_inl0_inl1 (by decide) (by decide) (by decide) (e.map_rel_iff.mp h))
    (fun h ↦ theta3_inl0_ne_inl1 (e.injective h))
    (fun h ↦ theta3_not_adj_inl0_inr 2 ⟨1, by decide⟩ (by decide) (e.map_rel_iff.mp h))
    (fun h ↦ Sum.inl_ne_inr (e.injective h))
    (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
    (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
    (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
    (fun h ↦ theta3_not_adj_inr_inl1 2 _ (by decide) (e.map_rel_iff.mp h))
  have hx₂_in : x₂ ∈ (e vY).1 := by
    rw [hY2]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hx₂₃, Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩⟩))
  have hx₂_not : x₂ ∉ (e vY).1 := by
    rw [hY1]; simp [show x₂ ≠ y₁ from fun h ↦ hy₁ (h ▸ hx₂),
      show x₂ ≠ z from fun h ↦ hzX (h ▸ hx₂)]
  exact hx₂_not hx₂_in

/-- The theta graph $\Theta\langle 2, 3, 4\rangle$ is not an $i$-graph. -/
theorem prop_c_thet234 : ¬ IsIGraph (theta3 2 3 4) := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx₁, hy₁, hxy₁, hA, hx₂, hy₂, hxy₂, hB1, hx₃, hy₃, hxy₃, hC1,
    hx₁₂, hx₁₃, hx₂₃, _, _, _, _, _⟩ := theta3_three_claw (by decide) (by decide) (by decide) e
  let vX : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 3, 4] i - 1) := Sum.inl 0
  let vY : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 3, 4] i - 1) := Sum.inl 1
  let vC1 : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 3, 4] i - 1) := Sum.inr ⟨2, ⟨0, by decide⟩⟩
  let vC2 : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 3, 4] i - 1) := Sum.inr ⟨2, ⟨1, by decide⟩⟩
  let vC3 : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 3, 4] i - 1) := Sum.inr ⟨2, ⟨2, by decide⟩⟩
  have hC1C2 : (iGraph G).Adj (e vC1) (e vC2) :=
    e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 2 _ _ rfl)
  have hC2C3 : (iGraph G).Adj (e vC2) (e vC3) :=
    e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 2 _ _ rfl)
  have hC3Y : (iGraph G).Adj (e vC3) (e vY) := e.map_rel_iff.mpr (theta3_adj_inr_inl1 2 _ rfl)
  have hnotXC2 : ¬ (iGraph G).Adj (e vX) (e vC2) := fun h ↦
    theta3_not_adj_inl0_inr 2 _ (by decide) (e.map_rel_iff.mp h)
  obtain ⟨z, hzX, hzy₁, _, hx₁z, hx₂z, _, hY⟩ :=
    slideAdj_C5_struct hx₁ hy₁ hxy₁ hA hx₂ hy₂ hxy₂ hB1
      (e.map_rel_iff.mpr (theta3_adj_inr_inl1 0 _ rfl))
      (e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 1 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl))
      (e.map_rel_iff.mpr (theta3_adj_inr_inl1 1 ⟨1, by decide⟩ rfl))
      (fun h ↦ theta3_not_adj_inl0_inl1 (by decide) (by decide) (by decide) (e.map_rel_iff.mp h))
      (fun h ↦ theta3_inl0_ne_inl1 (e.injective h))
      (fun h ↦ theta3_not_adj_inl0_inr 1 ⟨1, by decide⟩ (by decide) (e.map_rel_iff.mp h))
      (fun h ↦ Sum.inl_ne_inr (e.injective h))
      (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
      (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
      (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
      (fun h ↦ theta3_not_adj_inr_inl1 1 _ (by decide) (e.map_rel_iff.mp h))
  obtain ⟨_, hx₃C2⟩ := mem_of_slide_not_adj hx₃ hy₃ hxy₃ hC1 hC1C2 hnotXC2
    (fun h ↦ Sum.inl_ne_inr (e.injective h))
  have hy₁C2 : y₁ ∉ (e vC2).1 :=
    not_mem_of_slide_nbr_not_adj hx₁ hy₁ hxy₁ hA hx₃ hy₃ hxy₃ hC1 hC1C2
      (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
      (fun h ↦ theta3_inr_ne_inr (by decide) _ _ (e.injective h))
      hnotXC2 (fun h ↦ Sum.inl_ne_inr (e.injective h))
      (fun h ↦ theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h))
  have hzC2 : z ∉ (e vC2).1 := by
    rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hC1C2) with ⟨a, _, _, _, _, hC2⟩
    intro hzC2
    by_cases ha1 : a = x₁
    · subst a
      have hx₂C2 : x₂ ∈ (e vC2).1 := hC2 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₁₂.symm, hC1 ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₂₃, hx₂⟩)⟩)
      exact (e vC2).2.1.isIndepSet hx₂C2 hzC2 hx₂z.ne hx₂z
    · have hx₁C2 : x₁ ∈ (e vC2).1 := hC2 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm ha1, hC1 ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)⟩)
      exact (e vC2).2.1.isIndepSet hx₁C2 hzC2 hx₁z.ne hx₁z
  have hsub : ({y₁, z, x₃} : Finset (Fin n)) ⊆ (e vY).1 \ (e vC2).1 := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hY ▸ Finset.mem_insert_self w _, hy₁C2⟩
    · exact Finset.mem_sdiff.mpr
        ⟨hY ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w _), hzC2⟩
    · exact Finset.mem_sdiff.mpr
        ⟨hY ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₂₃.symm, Finset.mem_erase.mpr ⟨hx₁₃.symm, hx₃⟩⟩)), hx₃C2⟩
  have hcard3 : ({y₁, z, x₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem
        (by simp [hzy₁.symm, show y₁ ≠ x₃ from fun h ↦ hy₁ (h ▸ hx₃)]),
      Finset.card_pair (show z ≠ x₃ from fun h ↦ hzX (h ▸ hx₃))]
  have hle2 : ((e vY).1 \ (e vC2).1).card ≤ 2 := card_sdiff_le_two_of_path2 hC3Y.symm hC2C3.symm
  have := hcard3 ▸ Finset.card_le_card hsub
  omega

/-- The theta graph $\Theta\langle 3, 3, 3\rangle$ is not an $i$-graph. -/
theorem prop_c_thet333 : ¬ IsIGraph (theta3 3 3 3) := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx₁, hy₁, hxy₁, hA1, hx₂, hy₂, hxy₂, hB1, hx₃, hy₃, hxy₃, hC1,
    hx₁₂, hx₁₃, hx₂₃, hy₁₂, hy₁₃, hy₂₃, hnx₂y₃, hnx₃y₂⟩ :=
    theta3_three_claw (by decide) (by decide) (by decide) e
  let vX : Fin 2 ⊕ Σ i : Fin 3, Fin (![3, 3, 3] i - 1) := Sum.inl 0
  let vY : Fin 2 ⊕ Σ i : Fin 3, Fin (![3, 3, 3] i - 1) := Sum.inl 1
  let vA1 : Fin 2 ⊕ Σ i : Fin 3, Fin (![3, 3, 3] i - 1) := Sum.inr ⟨0, ⟨0, by decide⟩⟩
  let vA2 : Fin 2 ⊕ Σ i : Fin 3, Fin (![3, 3, 3] i - 1) := Sum.inr ⟨0, ⟨1, by decide⟩⟩
  let vB1 : Fin 2 ⊕ Σ i : Fin 3, Fin (![3, 3, 3] i - 1) := Sum.inr ⟨1, ⟨0, by decide⟩⟩
  let vC1 : Fin 2 ⊕ Σ i : Fin 3, Fin (![3, 3, 3] i - 1) := Sum.inr ⟨2, ⟨0, by decide⟩⟩
  let X := e vX; let Y := e vY; let A1 := e vA1; let A2 := e vA2; let B1 := e vB1; let C1 := e vC1
  have hXA1 : (iGraph G).Adj X A1 := e.map_rel_iff.mpr (theta3_adj_inl0_inr 0 (by decide))
  have hA1A2 : (iGraph G).Adj A1 A2 := e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 0 _ _ rfl)
  have hA2Y : (iGraph G).Adj A2 Y := e.map_rel_iff.mpr (theta3_adj_inr_inl1 0 _ rfl)
  have hnotXY : ¬ (iGraph G).Adj X Y := fun h ↦
    theta3_not_adj_inl0_inl1 (by decide) (by decide) (by decide) (e.map_rel_iff.mp h)
  have hXY_ne : X ≠ Y := fun h ↦ theta3_inl0_ne_inl1 (e.injective h)
  have hnotB1A2 : ¬ (iGraph G).Adj B1 A2 := fun h ↦
    theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h)
  have hnotC1A2 : ¬ (iGraph G).Adj C1 A2 := fun h ↦
    theta3_not_adj_inr_inr_ne (by decide) _ _ (e.map_rel_iff.mp h)
  have hA1Y2 : (A1.1 \ Y.1).card = 2 := card_sdiff_eq_two_of_path2 hA1A2 hA2Y
    (fun h ↦ theta3_not_adj_inr_inl1 0 _ (by decide) (e.map_rel_iff.mp h))
    (fun h ↦ Sum.inr_ne_inl (e.injective h))
  have hB1Y2 : (B1.1 \ Y.1).card = 2 := card_sdiff_eq_two_of_path2
    (e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 1 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl))
    (e.map_rel_iff.mpr (theta3_adj_inr_inl1 1 ⟨1, by decide⟩ rfl))
    (fun h ↦ theta3_not_adj_inr_inl1 1 _ (by decide) (e.map_rel_iff.mp h))
    (fun h ↦ Sum.inr_ne_inl (e.injective h))
  have hC1Y2 : (C1.1 \ Y.1).card = 2 := card_sdiff_eq_two_of_path2
    (e.map_rel_iff.mpr (theta3_adj_inr_inr_succ 2 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl))
    (e.map_rel_iff.mpr (theta3_adj_inr_inl1 2 ⟨1, by decide⟩ rfl))
    (fun h ↦ theta3_not_adj_inr_inl1 2 _ (by decide) (e.map_rel_iff.mp h))
    (fun h ↦ Sum.inr_ne_inl (e.injective h))
  have hXY3 : (X.1 \ Y.1).card ≤ 3 := card_sdiff_le_three_of_path3 hXA1 hA1A2 hA2Y
  have hXY2 : 2 ≤ (X.1 \ Y.1).card := two_le_card_sdiff_of_not_adj hnotXY hXY_ne
  -- Helper: if some `u ∈ X \ Y` differs from `xᵢ`, we cannot have `xᵢ ∈ Y`.
  have hno_xi_if_u : ∀ (N : ISet G) (xi yi u : Fin n), yi ∉ X.1 → G.Adj xi yi →
      N.1 = insert yi (X.1.erase xi) → (N.1 \ Y.1).card = 2 →
      u ∈ X.1 → u ∉ Y.1 → u ≠ xi → xi ∉ Y.1 := by
    intro N xi yi u hyi hxyi hN hNY2 huX huY huxi hxiY
    have hyiY : yi ∉ Y.1 := fun hyiY ↦ Y.2.1.isIndepSet hxiY hyiY hxyi.ne hxyi
    have hsub : ({u, yi} : Finset (Fin n)) ⊆ N.1 \ Y.1 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_sdiff.mpr
          ⟨hN ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huxi, huX⟩), huY⟩
      · exact Finset.mem_sdiff.mpr ⟨hN ▸ Finset.mem_insert_self w _, hyiY⟩
    have hpair : ({u, yi} : Finset (Fin n)).card = 2 := Finset.card_pair (fun h ↦ hyi (h ▸ huX))
    have hEq : ({u, yi} : Finset (Fin n)) = N.1 \ Y.1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hpair, hNY2])
    have hXYsub : X.1 \ Y.1 ⊆ {u} := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      rw [Finset.mem_singleton]
      by_contra hwu
      have hwxi : w ≠ xi := fun h ↦ hw.2 (h ▸ hxiY)
      have hwN : w ∈ N.1 \ Y.1 := Finset.mem_sdiff.mpr
        ⟨hN ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwxi, hw.1⟩), hw.2⟩
      rw [← hEq, Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with rfl | rfl
      · exact hwu rfl
      · exact hyi hw.1
    have hle1 : (X.1 \ Y.1).card ≤ 1 := by
      calc (X.1 \ Y.1).card ≤ ({u} : Finset (Fin n)).card := Finset.card_le_card hXYsub
        _ = 1 := Finset.card_singleton u
    omega
  -- Every vertex of `X \ {x₁, x₂, x₃}` belongs to `Y`.
  have hrest_in_Y : ∀ u ∈ X.1, u ≠ x₁ → u ≠ x₂ → u ≠ x₃ → u ∈ Y.1 := by
    intro u huX hu1 hu2 hu3
    by_contra huY
    have hx1Y : x₁ ∉ Y.1 := hno_xi_if_u A1 x₁ y₁ u hy₁ hxy₁ hA1 hA1Y2 huX huY hu1
    have hx2Y : x₂ ∉ Y.1 := hno_xi_if_u B1 x₂ y₂ u hy₂ hxy₂ hB1 hB1Y2 huX huY hu2
    have hx3Y : x₃ ∉ Y.1 := hno_xi_if_u C1 x₃ y₃ u hy₃ hxy₃ hC1 hC1Y2 huX huY hu3
    have hsub : ({u, x₁, x₂, x₃} : Finset (Fin n)) ⊆ X.1 \ Y.1 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨huX, huY⟩
      · exact Finset.mem_sdiff.mpr ⟨hx₁, hx1Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hx₂, hx2Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hx₃, hx3Y⟩
    have hcard4 : ({u, x₁, x₂, x₃} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hu1, hu2, hu3]),
        Finset.card_insert_of_notMem (by simp [hx₁₂, hx₁₃]), Finset.card_pair hx₂₃]
    have := hcard4 ▸ Finset.card_le_card hsub
    omega
  -- Hence none of `x₁, x₂, x₃` can belong to `Y`.
  have hxi_not_Y : ∀ (N : ISet G) (xi yi xj xk : Fin n),
      xj ∈ X.1 → xk ∈ X.1 → xj ≠ xi → xk ≠ xi → xj ≠ xk → yi ∉ X.1 → G.Adj xi yi →
      N.1 = insert yi (X.1.erase xi) → (N.1 \ Y.1).card = 2 →
      (∀ u ∈ X.1, u ≠ xi → u ≠ xj → u ≠ xk → u ∈ Y.1) → xi ∉ Y.1 := by
    intro N xi yi xj xk hxj hxk hji hki hjk hyi hxyi hN hNY2 hrest hxiY
    have hyiY : yi ∉ Y.1 := fun hyiY ↦ Y.2.1.isIndepSet hxiY hyiY hxyi.ne hxyi
    have hsubXY : X.1 \ Y.1 ⊆ {xj, xk} := by
      intro w hw; rw [Finset.mem_sdiff] at hw
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra h; push Not at h
      exact hw.2 (hrest w hw.1 (fun hEq ↦ hw.2 (hEq ▸ hxiY)) h.1 h.2)
    have hEqXY : X.1 \ Y.1 = {xj, xk} :=
      Finset.eq_of_subset_of_card_le hsubXY (by rw [Finset.card_pair hjk]; omega)
    have hxjY : xj ∉ Y.1 := (Finset.mem_sdiff.mp (hEqXY ▸ Finset.mem_insert_self xj _)).2
    have hxkY : xk ∉ Y.1 :=
      (Finset.mem_sdiff.mp (hEqXY ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self xk))).2
    have hsub3 : ({yi, xj, xk} : Finset (Fin n)) ⊆ N.1 \ Y.1 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hN ▸ Finset.mem_insert_self w _, hyiY⟩
      · exact Finset.mem_sdiff.mpr
          ⟨hN ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hji, hxj⟩), hxjY⟩
      · exact Finset.mem_sdiff.mpr
          ⟨hN ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hki, hxk⟩), hxkY⟩
    have hcard3 : ({yi, xj, xk} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem
          (by simp [show yi ≠ xj from fun h ↦ hyi (h ▸ hxj),
            show yi ≠ xk from fun h ↦ hyi (h ▸ hxk)]),
        Finset.card_pair hjk]
    have := hcard3 ▸ Finset.card_le_card hsub3
    omega
  have hx₁Y : x₁ ∉ Y.1 := hxi_not_Y A1 x₁ y₁ x₂ x₃ hx₂ hx₃ hx₁₂.symm hx₁₃.symm hx₂₃ hy₁ hxy₁
    hA1 hA1Y2 (fun u hu h1 h2 h3 ↦ hrest_in_Y u hu h1 h2 h3)
  have hx₂Y : x₂ ∉ Y.1 := hxi_not_Y B1 x₂ y₂ x₁ x₃ hx₁ hx₃ hx₁₂ hx₂₃.symm hx₁₃ hy₂ hxy₂
    hB1 hB1Y2 (fun u hu h2 h1 h3 ↦ hrest_in_Y u hu h1 h2 h3)
  have hx₃Y : x₃ ∉ Y.1 := hxi_not_Y C1 x₃ y₃ x₁ x₂ hx₁ hx₂ hx₁₃ hx₂₃ hx₁₂ hy₃ hxy₃
    hC1 hC1Y2 (fun u hu h3 h1 h2 ↦ hrest_in_Y u hu h1 h2 h3)
  -- Therefore `y₁, y₂, y₃ ∈ Y`.
  have hyi_in_Y : ∀ (N : ISet G) (xi yi xj xk : Fin n),
      xj ∈ X.1 → xk ∈ X.1 → xj ∉ Y.1 → xk ∉ Y.1 → xj ≠ xi → xk ≠ xi → xj ≠ xk →
      yi ∉ X.1 → N.1 = insert yi (X.1.erase xi) → (N.1 \ Y.1).card = 2 → yi ∈ Y.1 := by
    intro N xi yi xj xk hxj hxk hxjY hxkY hji hki hjk hyi hN hNY2
    by_contra hyiY
    have hsub3 : ({yi, xj, xk} : Finset (Fin n)) ⊆ N.1 \ Y.1 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hN ▸ Finset.mem_insert_self w _, hyiY⟩
      · exact Finset.mem_sdiff.mpr
          ⟨hN ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hji, hxj⟩), hxjY⟩
      · exact Finset.mem_sdiff.mpr
          ⟨hN ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hki, hxk⟩), hxkY⟩
    have hcard3 : ({yi, xj, xk} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem
          (by simp [show yi ≠ xj from fun h ↦ hyi (h ▸ hxj),
            show yi ≠ xk from fun h ↦ hyi (h ▸ hxk)]),
        Finset.card_pair hjk]
    have := hcard3 ▸ Finset.card_le_card hsub3
    omega
  have hy₁Y : y₁ ∈ Y.1 := hyi_in_Y A1 x₁ y₁ x₂ x₃ hx₂ hx₃ hx₂Y hx₃Y hx₁₂.symm hx₁₃.symm hx₂₃
    hy₁ hA1 hA1Y2
  have hy₂Y : y₂ ∈ Y.1 := hyi_in_Y B1 x₂ y₂ x₁ x₃ hx₁ hx₃ hx₁Y hx₃Y hx₁₂ hx₂₃.symm hx₁₃
    hy₂ hB1 hB1Y2
  have hy₃Y : y₃ ∈ Y.1 := hyi_in_Y C1 x₃ y₃ x₁ x₂ hx₁ hx₂ hx₁Y hx₂Y hx₁₃ hx₂₃ hx₁₂
    hy₃ hC1 hC1Y2
  -- Now determine `A₂` between `A₁` and `Y`.
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hA1A2) with ⟨v, hvA1, w, hwA1, hvw, hA2⟩
  have hA2Y1 : (A2.1 \ Y.1).card = 1 := (SlideAdj.card_sdiff (iGraph_adj.mp hA2Y)).1
  have hYA21 : (Y.1 \ A2.1).card = 1 := (SlideAdj.card_sdiff (iGraph_adj.mp hA2Y)).2
  have hv_cases : v = x₂ ∨ v = x₃ := by
    by_contra h; push Not at h
    have hx₂A2 : x₂ ∈ A2.1 := hA2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨Ne.symm h.1, hA1 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩)⟩)
    have hx₃A2 : x₃ ∈ A2.1 := hA2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨Ne.symm h.2, hA1 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₁₃.symm, hx₃⟩)⟩)
    have hsub : ({x₂, x₃} : Finset (Fin n)) ⊆ A2.1 \ Y.1 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hx₂A2, hx₂Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hx₃A2, hx₃Y⟩
    have := (Finset.card_pair hx₂₃) ▸ Finset.card_le_card hsub
    omega
  have hw_cases : w = y₂ ∨ w = y₃ := by
    by_contra h; push Not at h
    have hy₂A2 : y₂ ∉ A2.1 := by
      rw [hA2, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hmem⟩)
      · exact h.1 hEq.symm
      · rw [hA1, Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with hEq | ⟨_, hX⟩
        · exact hy₁₂ hEq.symm
        · exact hy₂ hX
    have hy₃A2 : y₃ ∉ A2.1 := by
      rw [hA2, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hmem⟩)
      · exact h.2 hEq.symm
      · rw [hA1, Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with hEq | ⟨_, hX⟩
        · exact hy₁₃ hEq.symm
        · exact hy₃ hX
    have hsub : ({y₂, y₃} : Finset (Fin n)) ⊆ Y.1 \ A2.1 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hy₂Y, hy₂A2⟩
      · exact Finset.mem_sdiff.mpr ⟨hy₃Y, hy₃A2⟩
    have := (Finset.card_pair hy₂₃) ▸ Finset.card_le_card hsub
    omega
  rcases hv_cases with hv | hv <;> subst v
  · rcases hw_cases with hw | hw <;> subst w
    · have hB1A2 : A2.1 = insert y₁ (B1.1.erase x₁) := by
        rw [hA2, hA1, hB1]
        exact insert_erase_swap (fun h ↦ hy₂ (h ▸ hx₁)) (fun h ↦ hy₁ (h ▸ hx₂))
      have hx₁B1 : x₁ ∈ B1.1 := hB1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₂, hx₁⟩)
      have hy₁B1 : y₁ ∉ B1.1 := by
        rw [hB1, Finset.mem_insert, Finset.mem_erase]
        rintro (hEq | ⟨_, hX⟩)
        · exact hy₁₂ hEq
        · exact hy₁ hX
      exact hnotB1A2 (iGraph_adj.mpr (slideAdj_iff_insert_erase.mpr
        ⟨x₁, hx₁B1, y₁, hy₁B1, hxy₁, hB1A2⟩))
    · exact hnx₂y₃ hvw
  · rcases hw_cases with hw | hw <;> subst w
    · exact hnx₃y₂ hvw
    · have hC1A2 : A2.1 = insert y₁ (C1.1.erase x₁) := by
        rw [hA2, hA1, hC1]
        exact insert_erase_swap (fun h ↦ hy₃ (h ▸ hx₁)) (fun h ↦ hy₁ (h ▸ hx₃))
      have hx₁C1 : x₁ ∈ C1.1 := hC1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)
      have hy₁C1 : y₁ ∉ C1.1 := by
        rw [hC1, Finset.mem_insert, Finset.mem_erase]
        rintro (hEq | ⟨_, hX⟩)
        · exact hy₁₃ hEq
        · exact hy₁ hX
      exact hnotC1A2 (iGraph_adj.mpr (slideAdj_iff_insert_erase.mpr
        ⟨x₁, hx₁C1, y₁, hy₁C1, hxy₁, hC1A2⟩))

/-! ## Section 7.1: A Non-Theta Non-$i$-Graph -/

/-- The 9-vertex graph $\mathfrak{T}$ (`nonThetaNonIGraph`) is not an $i$-graph. -/
theorem prop_c_nonThetnonI : ¬ IsIGraph nonThetaNonIGraph := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  let X := e 0; let A1 := e 1; let A2 := e 2; let B1 := e 3; let B2 := e 4
  let Y := e 5; let D1 := e 6; let D2 := e 7; let D3 := e 8
  have hXA1 : (iGraph G).Adj X A1 := e.map_rel_iff.mpr (by decide)
  have hA1A2 : (iGraph G).Adj A1 A2 := e.map_rel_iff.mpr (by decide)
  have hA2Y : (iGraph G).Adj A2 Y := e.map_rel_iff.mpr (by decide)
  have hXB1 : (iGraph G).Adj X B1 := e.map_rel_iff.mpr (by decide)
  have hB1B2 : (iGraph G).Adj B1 B2 := e.map_rel_iff.mpr (by decide)
  have hB2Y : (iGraph G).Adj B2 Y := e.map_rel_iff.mpr (by decide)
  have hA1B2 : (iGraph G).Adj A1 B2 := e.map_rel_iff.mpr (by decide)
  have hXD1 : (iGraph G).Adj X D1 := e.map_rel_iff.mpr (by decide)
  have hD1D2 : (iGraph G).Adj D1 D2 := e.map_rel_iff.mpr (by decide)
  have hD2D3 : (iGraph G).Adj D2 D3 := e.map_rel_iff.mpr (by decide)
  have hD3Y : (iGraph G).Adj D3 Y := e.map_rel_iff.mpr (by decide)
  have hnotA1D2 : ¬ (iGraph G).Adj A1 D2 := fun h ↦
    (by decide : ¬ nonThetaNonIGraph.Adj 1 7) (e.map_rel_iff.mp h)
  have hnotB1D2 : ¬ (iGraph G).Adj B1 D2 := fun h ↦
    (by decide : ¬ nonThetaNonIGraph.Adj 3 7) (e.map_rel_iff.mp h)
  have hnotA2D2 : ¬ (iGraph G).Adj A2 D2 := fun h ↦
    (by decide : ¬ nonThetaNonIGraph.Adj 2 7) (e.map_rel_iff.mp h)
  have hnotA2D1 : ¬ (iGraph G).Adj A2 D1 := fun h ↦
    (by decide : ¬ nonThetaNonIGraph.Adj 2 6) (e.map_rel_iff.mp h)
  -- First induced 4-cycle: `X - A₁ - B₂ - B₁ - X`.
  rcases prop_i_C4struct hXA1 hA1B2 hXB1 hB1B2
      (fun h ↦ (by decide : ¬ nonThetaNonIGraph.Adj 0 4) (e.map_rel_iff.mp h))
      (fun h ↦ (by decide : ¬ nonThetaNonIGraph.Adj 1 3) (e.map_rel_iff.mp h))
      (fun h ↦ (by decide : (0 : Fin 9) ≠ 4) (e.injective h))
      (fun h ↦ (by decide : (1 : Fin 9) ≠ 3) (e.injective h)) with
    ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hx₁₂, hy₁, hy₂, hy₁₂, hxy₁, hxy₂, _, _, _, hA1, hB1, hB2⟩
  -- Second induced 4-cycle: `A₁ - B₂ - Y - A₂ - A₁`.
  rcases prop_i_C4struct hA1B2 hB2Y hA1A2 hA2Y
      (fun h ↦ (by decide : ¬ nonThetaNonIGraph.Adj 1 5) (e.map_rel_iff.mp h))
      (fun h ↦ (by decide : ¬ nonThetaNonIGraph.Adj 4 2) (e.map_rel_iff.mp h))
      (fun h ↦ (by decide : (1 : Fin 9) ≠ 5) (e.injective h))
      (fun h ↦ (by decide : (4 : Fin 9) ≠ 2) (e.injective h)) with
    ⟨a₁, x₃, b₁, y₃, ha₁A1, hx₃A1, ha₁x₃, hb₁A1, hy₃A1, hb₁y₃, _, hx₃y₃, hna₁y₃, _, _,
      hB2_from_A1, hA2, hY_from_A1⟩
  have hx₂A1 : x₂ ∈ A1.1 := hA1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩)
  have hy₂A1 : y₂ ∉ A1.1 := by
    rw [hA1, Finset.mem_insert, Finset.mem_erase]
    rintro (hEq | ⟨_, hX⟩)
    · exact hy₁₂ hEq.symm
    · exact hy₂ hX
  have hB2_eq_A1 : B2.1 = insert y₂ (A1.1.erase x₂) := by
    rw [hB2, hA1]; ext u; simp only [Finset.mem_insert, Finset.mem_erase]
    have hy₁x₂ : y₁ ≠ x₂ := fun h ↦ hy₁ (h ▸ hx₂)
    constructor
    · rintro (rfl | rfl | ⟨hux₂, hux₁, huX⟩)
      · exact Or.inr ⟨hy₁x₂, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hux₂, Or.inr ⟨hux₁, huX⟩⟩
    · rintro (rfl | ⟨hux₂, rfl | ⟨hux₁, huX⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hux₂, hux₁, huX⟩)
  obtain ⟨ha₁_eq, hb₁_eq⟩ := SlideAdj.unique_witness ha₁A1 hb₁A1 hB2_from_A1 hx₂A1 hy₂A1 hB2_eq_A1
  subst a₁ b₁
  have hy₁x₃ : y₁ ≠ x₃ := fun hEq ↦
    (by decide : ¬ nonThetaNonIGraph.Adj 0 2) (e.map_rel_iff.mp
      ((lem_i_claw hx₁ hy₁ hxy₁ hA1 hx₃A1 hy₃A1 hx₃y₃ hA2
        (fun h ↦ (by decide : (0 : Fin 9) ≠ 2) (e.injective h))).mpr hEq))
  have hx₃X : x₃ ∈ X.1 := by
    rw [hA1, Finset.mem_insert, Finset.mem_erase] at hx₃A1
    rcases hx₃A1 with h | ⟨_, hX⟩
    · exact (hy₁x₃ h.symm).elim
    · exact hX
  have hx₁₃ : x₁ ≠ x₃ := by
    rw [hA1, Finset.mem_insert, Finset.mem_erase] at hx₃A1
    rcases hx₃A1 with h | ⟨hne, _⟩
    · exact (hy₁x₃ h.symm).elim
    · exact hne.symm
  have hx₂₃ : x₂ ≠ x₃ := ha₁x₃
  have hy₁₃ : y₁ ≠ y₃ := fun h ↦ hy₃A1 (h ▸ hA1 ▸ Finset.mem_insert_self y₁ _)
  have hy₂₃ : y₂ ≠ y₃ := hb₁y₃
  have hy₃X : y₃ ∉ X.1 := fun hy₃X ↦ by
    by_cases h : y₃ = x₁
    · exact X.2.1.isIndepSet hx₃X hx₁ hx₁₃.symm (h ▸ hx₃y₃)
    · exact hy₃A1 (hA1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hy₃X⟩))
  -- Explicit membership in `Y`.
  have hY_mem : ∀ u, u ∈ Y.1 ↔
      u = y₁ ∨ u = y₂ ∨ u = y₃ ∨ (u ∈ X.1 ∧ u ≠ x₁ ∧ u ≠ x₂ ∧ u ≠ x₃) := by
    intro u
    rw [hY_from_A1, hA1]
    simp only [Finset.mem_insert, Finset.mem_erase]
    have hy₁x₂ : y₁ ≠ x₂ := fun h ↦ hy₁ (h ▸ hx₂)
    constructor
    · rintro (rfl | rfl | ⟨hux₃, hux₂, rfl | ⟨hux₁, huX⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨huX, hux₁, hux₂, hux₃⟩))
    · rintro (rfl | rfl | rfl | ⟨huX, hux₁, hux₂, hux₃⟩)
      · exact Or.inr (Or.inr ⟨hy₁x₃, hy₁x₂, Or.inl rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hux₃, hux₂, Or.inr ⟨hux₁, huX⟩⟩)
  have hx₁Y : x₁ ∉ Y.1 := by
    rw [hY_mem]
    simp [show x₁ ≠ y₁ from fun h ↦ hy₁ (h ▸ hx₁), show x₁ ≠ y₂ from fun h ↦ hy₂ (h ▸ hx₁),
      show x₁ ≠ y₃ from fun h ↦ hy₃X (h ▸ hx₁)]
  have hx₂Y : x₂ ∉ Y.1 := by
    rw [hY_mem]
    simp [show x₂ ≠ y₁ from fun h ↦ hy₁ (h ▸ hx₂), show x₂ ≠ y₂ from fun h ↦ hy₂ (h ▸ hx₂),
      show x₂ ≠ y₃ from fun h ↦ hy₃X (h ▸ hx₂)]
  have hx₃Y : x₃ ∉ Y.1 := by
    rw [hY_mem]
    simp [show x₃ ≠ y₁ from fun h ↦ hy₁ (h ▸ hx₃X), show x₃ ≠ y₂ from fun h ↦ hy₂ (h ▸ hx₃X),
      show x₃ ≠ y₃ from fun h ↦ hy₃X (h ▸ hx₃X)]
  -- Claims (i)–(iii) for `D₁`.
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXD1) with ⟨d, hdX, z, hzX, hdz, hD1⟩
  obtain ⟨hx₁d, hy₁z, _, _⟩ := slide_nonadj_nbrs hx₁ hy₁ hxy₁ hA1 hdX hzX hdz hD1
    (fun h ↦ (by decide : ¬ nonThetaNonIGraph.Adj 1 6) (e.map_rel_iff.mp h))
    (fun h ↦ (by decide : (1 : Fin 9) ≠ 6) (e.injective h))
  obtain ⟨hx₂d, hy₂z, _, _⟩ := slide_nonadj_nbrs hx₂ hy₂ hxy₂ hB1 hdX hzX hdz hD1
    (fun h ↦ (by decide : ¬ nonThetaNonIGraph.Adj 3 6) (e.map_rel_iff.mp h))
    (fun h ↦ (by decide : (3 : Fin 9) ≠ 6) (e.injective h))
  have hd_eq : d = x₃ := by
    by_contra hdx₃
    have hx₃D1 : x₃ ∈ D1.1 :=
      hD1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hdx₃, hx₃X⟩)
    have hzD1 : z ∈ D1.1 := hD1 ▸ Finset.mem_insert_self z _
    have hzy₃ : z ≠ y₃ := fun h ↦ D1.2.1.isIndepSet hx₃D1 hzD1 (h ▸ hx₃y₃.ne) (h ▸ hx₃y₃)
    have hx₁D1 : x₁ ∈ D1.1 := hD1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁d, hx₁⟩)
    have hx₂D1 : x₂ ∈ D1.1 := hD1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₂d, hx₂⟩)
    have hzY : z ∉ Y.1 := by rw [hY_mem]; simp [hy₁z.symm, hy₂z.symm, hzy₃, hzX]
    have hsub4 : ({x₁, x₂, x₃, z} : Finset (Fin n)) ⊆ D1.1 \ Y.1 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hx₁D1, hx₁Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hx₂D1, hx₂Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hx₃D1, hx₃Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hzD1, hzY⟩
    have hcard4 : ({x₁, x₂, x₃, z} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem
          (by simp [hx₁₂, hx₁₃, show x₁ ≠ z from fun h ↦ hzX (h ▸ hx₁)]),
        Finset.card_insert_of_notMem
          (by simp [hx₂₃, show x₂ ≠ z from fun h ↦ hzX (h ▸ hx₂)]),
        Finset.card_pair (show x₃ ≠ z from fun h ↦ hzX (h ▸ hx₃X))]
    have hle3 : (D1.1 \ Y.1).card ≤ 3 := card_sdiff_le_three_of_path3 hD1D2 hD2D3 hD3Y
    have := hcard4 ▸ Finset.card_le_card hsub4
    omega
  subst d
  have hzy₃ : z ≠ y₃ := by
    intro hEq
    have hD1A2 : A2.1 = insert y₁ (D1.1.erase x₁) := by
      rw [hA2, hA1, hD1, hEq]
      exact insert_erase_swap (fun h ↦ hy₃X (h ▸ hx₁)) hy₁x₃.symm
    have hx₁D1 : x₁ ∈ D1.1 := hD1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)
    have hy₁D1 : y₁ ∉ D1.1 := by
      rw [hD1, hEq, Finset.mem_insert, Finset.mem_erase]
      rintro (h' | ⟨_, hX⟩)
      · exact hy₁₃ h'
      · exact hy₁ hX
    exact hnotA2D1 (iGraph_adj.mpr (slideAdj_iff_insert_erase.mpr
      ⟨x₁, hx₁D1, y₁, hy₁D1, hxy₁, hD1A2⟩)).symm
  have hzY : z ∉ Y.1 := by rw [hY_mem]; simp [hy₁z.symm, hy₂z.symm, hzy₃, hzX]
  -- Contradiction in constructing `D₂`.
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hD1D2) with ⟨v, hvD1, w, hwD1, hvw, hD2⟩
  have hD2Y2 : (D2.1 \ Y.1).card ≤ 2 := card_sdiff_le_two_of_path2 hD2D3 hD3Y
  have hYD22 : (Y.1 \ D2.1).card ≤ 2 := by rw [← card_sdiff_symm]; exact hD2Y2
  have hv_cases : v = x₁ ∨ v = x₂ ∨ v = z := by
    by_contra h; push Not at h
    have hx₁D2 : x₁ ∈ D2.1 := hD2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨Ne.symm h.1, hD1 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)⟩)
    have hx₂D2 : x₂ ∈ D2.1 := hD2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨Ne.symm h.2.1, hD1 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hx₂₃, hx₂⟩)⟩)
    have hzD2 : z ∈ D2.1 := hD2 ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨Ne.symm h.2.2, hD1 ▸ Finset.mem_insert_self z _⟩)
    have hsub3 : ({x₁, x₂, z} : Finset (Fin n)) ⊆ D2.1 \ Y.1 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hx₁D2, hx₁Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hx₂D2, hx₂Y⟩
      · exact Finset.mem_sdiff.mpr ⟨hzD2, hzY⟩
    have hcard3 : ({x₁, x₂, z} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hx₁₂, show x₁ ≠ z from fun h ↦ hzX (h ▸ hx₁)]),
        Finset.card_pair (show x₂ ≠ z from fun h ↦ hzX (h ▸ hx₂))]
    have := hcard3 ▸ Finset.card_le_card hsub3
    omega
  have hw_cases : w = y₁ ∨ w = y₂ ∨ w = y₃ := by
    by_contra h; push Not at h
    have hy₁D2 : y₁ ∉ D2.1 := by
      rw [hD2, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hmem⟩)
      · exact h.1 hEq.symm
      · rw [hD1, Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with hEq | ⟨_, hX⟩
        · exact hy₁z hEq
        · exact hy₁ hX
    have hy₂D2 : y₂ ∉ D2.1 := by
      rw [hD2, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hmem⟩)
      · exact h.2.1 hEq.symm
      · rw [hD1, Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with hEq | ⟨_, hX⟩
        · exact hy₂z hEq
        · exact hy₂ hX
    have hy₃D2 : y₃ ∉ D2.1 := by
      rw [hD2, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hmem⟩)
      · exact h.2.2 hEq.symm
      · rw [hD1, Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with hEq | ⟨_, hX⟩
        · exact hzy₃ hEq.symm
        · exact hy₃X hX
    have hsub3 : ({y₁, y₂, y₃} : Finset (Fin n)) ⊆ Y.1 \ D2.1 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨(hY_mem u).mpr (Or.inl rfl), hy₁D2⟩
      · exact Finset.mem_sdiff.mpr ⟨(hY_mem u).mpr (Or.inr (Or.inl rfl)), hy₂D2⟩
      · exact Finset.mem_sdiff.mpr ⟨(hY_mem u).mpr (Or.inr (Or.inr (Or.inl rfl))), hy₃D2⟩
    have hcard3 : ({y₁, y₂, y₃} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy₁₂, hy₁₃]), Finset.card_pair hy₂₃]
    have := hcard3 ▸ Finset.card_le_card hsub3
    omega
  rcases hw_cases with hw | hw | hw <;> subst w
  · -- `w = y₁`: independence forces `v = x₁`, which yields `A₁ ~ D₂`.
    have hv_eq : v = x₁ := by
      by_contra hne
      have hx₁D2 : x₁ ∈ D2.1 := hD2 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm hne, hD1 ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₁₃, hx₁⟩)⟩)
      exact D2.2.1.isIndepSet hx₁D2 (hD2 ▸ Finset.mem_insert_self y₁ _) hxy₁.ne hxy₁
    subst v
    have hA1D2 : D2.1 = insert z (A1.1.erase x₃) := by
      rw [hD2, hD1, hA1]
      exact insert_erase_swap hy₁x₃.symm (fun h ↦ hzX (h ▸ hx₁))
    have hx₃A1' : x₃ ∈ A1.1 :=
      hA1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁₃.symm, hx₃X⟩)
    have hzA1 : z ∉ A1.1 := by
      rw [hA1, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hX⟩)
      · exact hy₁z hEq.symm
      · exact hzX hX
    exact hnotA1D2 (iGraph_adj.mpr (slideAdj_iff_insert_erase.mpr
      ⟨x₃, hx₃A1', z, hzA1, hdz, hA1D2⟩))
  · -- `w = y₂`: independence forces `v = x₂`, which yields `B₁ ~ D₂`.
    have hv_eq : v = x₂ := by
      by_contra hne
      have hx₂D2 : x₂ ∈ D2.1 := hD2 ▸ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm hne, hD1 ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx₂₃, hx₂⟩)⟩)
      exact D2.2.1.isIndepSet hx₂D2 (hD2 ▸ Finset.mem_insert_self y₂ _) hxy₂.ne hxy₂
    subst v
    have hB1D2 : D2.1 = insert z (B1.1.erase x₃) := by
      rw [hD2, hD1, hB1]
      exact insert_erase_swap (fun h ↦ hy₂ (h ▸ hx₃X)) (fun h ↦ hzX (h ▸ hx₂))
    have hx₃B1 : x₃ ∈ B1.1 :=
      hB1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₂₃.symm, hx₃X⟩)
    have hzB1 : z ∉ B1.1 := by
      rw [hB1, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hX⟩)
      · exact hy₂z hEq.symm
      · exact hzX hX
    exact hnotB1D2 (iGraph_adj.mpr (slideAdj_iff_insert_erase.mpr
      ⟨x₃, hx₃B1, z, hzB1, hdz, hB1D2⟩))
  · -- `w = y₃`: `v ≠ x₂` since `x₂ ≁ y₃`, and `v ∈ {x₁, z}` gives `A₂ \ D₂ = {y₁}`, so `A₂ ~ D₂`.
    have hv_ne2 : v ≠ x₂ := fun h ↦ hna₁y₃ (h ▸ hvw)
    have hv1z : v = x₁ ∨ v = z := by
      rcases hv_cases with h | h | h
      · exact Or.inl h
      · exact (hv_ne2 h).elim
      · exact Or.inr h
    have hA2D2_sdiff : A2.1 \ D2.1 = {y₁} := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨huA2, huD2⟩
        rw [hA2, hA1, Finset.mem_insert, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_erase] at huA2
        rcases huA2 with rfl | ⟨hux₃, rfl | ⟨hux₁, huX⟩⟩
        · exact (huD2 (hD2 ▸ Finset.mem_insert_self u _)).elim
        · rfl
        · have huv : u ≠ v := by
            rcases hv1z with rfl | rfl
            · exact hux₁
            · exact fun h ↦ hzX (h ▸ huX)
          exact (huD2 (hD2 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv,
            hD1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hux₃, huX⟩)⟩))).elim
      · rintro rfl
        refine ⟨hA2 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hy₁x₃, hA1 ▸ Finset.mem_insert_self u _⟩), ?_⟩
        rw [hD2, Finset.mem_insert, Finset.mem_erase]
        rintro (hEq | ⟨_, hmem⟩)
        · exact hy₁₃ hEq
        · rw [hD1, Finset.mem_insert, Finset.mem_erase] at hmem
          rcases hmem with hEq | ⟨_, hX⟩
          · exact hy₁z hEq
          · exact hy₁ hX
    have hcard1 : (A2.1 \ D2.1).card = 1 := by rw [hA2D2_sdiff, Finset.card_singleton]
    exact hnotA2D2 (iGraph_adj.mpr
      (slideAdj_of_card_sdiff_one_of_isIndepDominatingSet A2.2.1 D2.2.1
        (A2.2.2.trans D2.2.2.symm) hcard1))

/-! ## Main Theorem: Complete Characterization of $i$-Graph Theta Graphs -/

/-- Parameter bridge: `![j, k, l]` satisfies the canonical `SimpleGraph.IsThetaParams` predicate
iff `1 ≤ j ≤ k ≤ l` and `2 ≤ k`. -/
lemma isThetaParams_theta3_iff {j k l : ℕ} :
    SimpleGraph.IsThetaParams ![j, k, l] ↔ 1 ≤ j ∧ j ≤ k ∧ k ≤ l ∧ 2 ≤ k := by
  rw [SimpleGraph.isThetaParams_iff_of_two_le (by decide : 2 ≤ 3)]
  constructor
  · rintro ⟨hmono, hj, hk2⟩
    have hjk : j ≤ k := hmono (show (0 : Fin 3) ≤ 1 by decide)
    have hkl : k ≤ l := hmono (show (1 : Fin 3) ≤ 2 by decide)
    exact ⟨hj, hjk, hkl, hk2⟩
  · rintro ⟨hj, hjk, hkl, hk2⟩
    refine ⟨?_, hj, hk2⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    omega

/-- Complete characterization of $i$-graph realizable theta graphs: for `1 ≤ j ≤ k ≤ l` with
`2 ≤ k`, $\Theta\langle j, k, \ell\rangle$ is an $i$-graph iff `(j, k, l)` is not one of the
seven forbidden triples `(1, 2, 2)`, `(2, 2, 2)`, `(2, 2, 3)`, `(2, 2, 4)`, `(2, 3, 3)`,
`(2, 3, 4)`, or `(3, 3, 3)`. -/
theorem thm_c_thetas {j k l : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hk2 : 2 ≤ k) :
    IsIGraph (theta3 j k l) ↔
      (j, k, l) ≠ (1, 2, 2) ∧ (j, k, l) ≠ (2, 2, 2) ∧ (j, k, l) ≠ (2, 2, 3) ∧
      (j, k, l) ≠ (2, 2, 4) ∧ (j, k, l) ≠ (2, 3, 3) ∧ (j, k, l) ≠ (2, 3, 4) ∧
      (j, k, l) ≠ (3, 3, 3) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟩; exact not_isIGraph_theta_1_2_2 h
    · rintro ⟨⟩; exact not_isIGraph_theta_2_2_2 h
    · rintro ⟨⟩; exact not_isIGraph_kappa h
    · rintro ⟨⟩; exact prop_c_thet224 h
    · rintro ⟨⟩; exact prop_c_thet233 h
    · rintro ⟨⟩; exact prop_c_thet234 h
    · rintro ⟨⟩; exact prop_c_thet333 h
  · rintro ⟨h122, h222, h223, h224, h233, h234, h333⟩
    by_cases hj1 : j = 1
    · subst hj1
      by_cases hk_eq2 : k = 2
      · subst hk_eq2
        have hl3 : 3 ≤ l := by
          by_contra hlt
          have hl2 : l = 2 := by omega
          exact h122 (by simp [hl2])
        exact lem_c_thet12k hl3
      · exact isIGraph_theta3_one_of_three_le (by omega) hkl
    · by_cases hj2 : j = 2
      · subst hj2
        by_cases hk_eq2 : k = 2
        · subst hk_eq2
          have hl5 : 5 ≤ l := by
            by_contra hlt
            have : l = 2 ∨ l = 3 ∨ l = 4 := by omega
            rcases this with rfl | rfl | rfl
            · exact h222 rfl
            · exact h223 rfl
            · exact h224 rfl
          exact lem_c_thet22l hl5
        · by_cases hk_eq3 : k = 3
          · subst hk_eq3
            have hl5 : 5 ≤ l := by
              by_contra hlt
              have : l = 3 ∨ l = 4 := by omega
              rcases this with rfl | rfl
              · exact h233 rfl
              · exact h234 rfl
            exact lem_c_thet23k hl5
          · by_cases hl4 : l = 4
            · have hk4 : k = 4 := by omega
              subst hk4 hl4
              exact isIGraph_theta3_2_4_4
            · by_cases hl5 : l = 5
              · subst hl5
                exact isIGraph_theta3_2_k_5 (by omega)
              · exact (isIGraph_and_isAlphaGraph_theta3_2kl (by omega) (by omega)).1
      · by_cases hj3 : j = 3
        · subst hj3
          by_cases hk3 : k = 3
          · subst hk3
            by_cases hl4 : l = 4
            · subst hl4; exact isIGraph_theta3_3_3_4
            · by_cases hl5 : l = 5
              · subst hl5; exact isIGraph_theta3_3_3_5
              · have hl6 : 6 ≤ l := by
                  by_contra hlt
                  have : l = 3 := by omega
                  exact h333 (by simp [this])
                exact (isIGraph_and_isAlphaGraph_theta3_33k hl6).1
          · by_cases hk4 : k = 4
            · subst hk4
              by_cases hl4 : l = 4
              · subst hl4; exact isIGraph_theta3_3_4_4
              · exact isIGraph_theta3_3_4_l (by omega)
            · by_cases hl5 : l = 5
              · have hk5 : k = 5 := by omega
                subst hk5 hl5
                exact isIGraph_theta3_3_5_5
              · exact (isIGraph_and_isAlphaGraph_theta3_jkl (by omega) (by omega) (by omega)).1
        · by_cases hl4 : l = 4
          · have hj4 : j = 4 := by omega
            have hk4 : k = 4 := by omega
            subst hj4 hk4 hl4
            exact isIGraph_theta3_4_4_4
          · by_cases hl5 : l = 5
            · subst hl5
              exact isIGraph_theta3_jk5 (by omega) hjk (by omega)
            · exact (isIGraph_and_isAlphaGraph_theta3_jkl (by omega) (by omega) (by omega)).1

/-- Complete characterization of $i$-graph realizable theta graphs phrased directly on
`SimpleGraph.IsThetaParams ![j, k, l]`. -/
theorem thm_c_thetas_of_isThetaParams {j k l : ℕ} (hp : SimpleGraph.IsThetaParams ![j, k, l]) :
    IsIGraph (theta3 j k l) ↔
      (j, k, l) ≠ (1, 2, 2) ∧ (j, k, l) ≠ (2, 2, 2) ∧ (j, k, l) ≠ (2, 2, 3) ∧
      (j, k, l) ≠ (2, 2, 4) ∧ (j, k, l) ≠ (2, 3, 3) ∧ (j, k, l) ≠ (2, 3, 4) ∧
      (j, k, l) ≠ (3, 3, 3) := by
  obtain ⟨hj, hjk, hkl, hk2⟩ := isThetaParams_theta3_iff.mp hp
  exact thm_c_thetas hj hjk hkl hk2

end

end Papers.arxiv_2305_17814
