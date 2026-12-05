module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.CycleArcs
public import Papers.arxiv_2312_09999.GoodCutCycle

import Papers.arxiv_2312_09999.GoodCutHelpers
import Papers.arxiv_2312_09999.GoodCutComponents
import Papers.arxiv_2312_09999.Bridges

/-!
# Claim 5 Subclaim 5.1: Case B Crossing-Chord Elimination

Eliminates the Case B crossing-chord subcase ($P_2 = v_1 v_2 \in E(G)$) in Subclaim 5.1 of
Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`).

## Main declarations

* `caseB_chord_contradiction`: rules out a crossing chord $C[j_1] \sim C[j_2]$ opposite the even
  length-$\ge 2$ bridge $P_1$ in Case B.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 434–438
  (`\label{ClOneComponent}`, Case B chord subcase).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

section CaseBChordContradiction

private lemma caseB_no_chord_backArc {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    {C : List V} (hC : IsCycleList G C)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {i₁ i₂ i₃ i₄ : ℕ} (hord : CyclicOrder4 C.length i₁ i₂ i₃ i₄)
    {P₁ : G.Walk (C[i₁]'hord.1) (C[i₃]'hord.2.2.1)}
    (hP₁ : P₁.IsPath) (hP₁G1 : ∀ w ∈ P₁.support, w ∈ compVerts G {x, y} D ∪ {x, y})
    (hP₁nB1 : ∀ w ∈ P₁.support, w ∉ compVerts G {v : V | v ∈ C} B₁)
    (hP₁C : ∀ w ∈ P₁.support, w ∈ C → w = C[i₁]'hord.1 ∨ w = C[i₃]'hord.2.2.1)
    (hP₁len : 2 ≤ P₁.length)
    (hadj24 : G.Adj (C[i₂]'hord.2.1) (C[i₄]'hord.2.2.2.1))
    {iw : ℕ} (hiw : iw < C.length)
    (hw_pos : (i₂ + C.length - i₁) % C.length < (iw + C.length - i₁) % C.length)
    (hw_lt : (iw + C.length - i₁) % C.length < (i₃ + C.length - i₁) % C.length)
    (hwN : C[iw]'hiw ∈ compNeighbors G {v : V | v ∈ C} B₁) : False := by
  have ⟨e12, e13, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  let L := cycleArc G hC i₃ i₂ h3 h2
  have hL : L.IsPath := cycleArc_isPath G hC i₃ i₂ h3 h2
  have hL_in_C : ∀ w ∈ L.support, w ∈ C := fun w hw ↦ cycleArc_mem_list G hC h3 h2 hw
  let j₄ := (i₄ + C.length - i₃) % C.length
  let j₁ := (i₁ + C.length - i₃) % C.length
  have hj₄_pos : 0 < j₄ := hord.rotate.rotate.2.2.2.2.1
  have hj₄₁ : j₄ < j₁ := hord.rotate.rotate.2.2.2.2.2.1
  have hj₁_lt' : (i₁ + C.length - i₃) % C.length < (i₂ + C.length - i₃) % C.length :=
    hord.rotate.rotate.2.2.2.2.2.2
  have hj₁_lt : j₁ < L.length := by simpa [L, cycleArc_length, j₁] using hj₁_lt'
  have hLj₄ : L.getVert j₄ = C[i₄]'h4 :=
    getVert_cycleArc_of_le hC h3 h4 h2 (le_of_lt (lt_trans hj₄₁ hj₁_lt'))
  have hLj₁ : L.getVert j₁ = C[i₁]'h1 :=
    getVert_cycleArc_of_le hC h3 h1 h2 (le_of_lt hj₁_lt')
  have hL0 : L.getVert 0 = C[i₃]'h3 := by rw [Walk.getVert_zero]
  have hLend : L.getVert L.length = C[i₂]'h2 := by rw [Walk.getVert_length]
  let Q₂ : G.Walk (L.getVert 0) (L.getVert j₁) := P₁.reverse.copy hL0.symm hLj₁.symm
  let Q₁ : G.Walk (L.getVert j₄) (L.getVert L.length) :=
    (Walk.cons hadj24.symm Walk.nil).copy hLj₄.symm hLend.symm
  have hQ₂ : Q₂.IsPath := by rw [Walk.isPath_copy]; exact hP₁.reverse
  have hQ₁ : Q₁.IsPath := by
    rw [Walk.isPath_copy]; exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj24.ne.symm])
  have hQ₂_supp : ∀ w ∈ Q₂.support, w ∈ P₁.support := fun w hw ↦ by
    rw [Walk.support_copy] at hw; simpa using hw
  have hQ₁_supp : ∀ w ∈ Q₁.support, w = C[i₄]'h4 ∨ w = C[i₂]'h2 := fun w hw ↦ by
    rw [Walk.support_copy] at hw; simpa [Walk.support_cons, Walk.support_nil] using hw
  have hhw_notL : C[iw]'hiw ∉ L.support := fun hm ↦ by
    obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC h3 h2 _).mp hm
    obtain rfl : iw = m := hC.getElem_inj hiw hm' heq
    simp only [cyclicDist_eq_ite h1 hiw, cyclicDist_eq_ite h1 h2, cyclicDist_eq_ite h1 h3,
      cyclicDist_eq_ite h3 hiw, cyclicDist_eq_ite h3 h2] at hw_pos hw_lt hle
    split_ifs at * <;> omega
  have hw_ne1 : C[iw]'hiw ≠ C[i₁]'h1 := fun heq ↦ by
    have := hC.getElem_inj hiw h1 heq; subst this
    exact hhw_notL (hLj₁ ▸ Walk.getVert_mem_support L j₁)
  have hw_ne2 : C[iw]'hiw ≠ C[i₂]'h2 := fun heq ↦ by
    have := hC.getElem_inj hiw h2 heq; subst this; omega
  have hw_ne3 : C[iw]'hiw ≠ C[i₃]'h3 := fun heq ↦ by
    have := hC.getElem_inj hiw h3 heq; subst this; omega
  have hw_ne4 : C[iw]'hiw ≠ C[i₄]'h4 := fun heq ↦ by
    have := hC.getElem_inj hiw h4 heq; subst this
    exact hhw_notL (hLj₄ ▸ Walk.getVert_mem_support L j₄)
  obtain ⟨v₀, c, hc, hce, hcs⟩ := exists_even_isCycle_of_path_two_chords hL
    (by omega : 0 < j₁) (le_of_lt hj₁_lt) (by omega : j₄ < L.length) le_rfl
    (by omega : 0 < L.length) hj₄₁ (fun ⟨h, _⟩ ↦ by omega) hQ₂ hQ₁
    (fun w hw hwL ↦ (hP₁C w (hQ₂_supp w hw) (hL_in_C w hwL)).symm.imp
      (·.trans hL0.symm) (·.trans hLj₁.symm))
    (fun w hw _ ↦ (hQ₁_supp w hw).imp (·.trans hLj₄.symm) (·.trans hLend.symm))
    (fun w hw2 hw1 ↦ by
      rcases hQ₁_supp w hw1 with rfl | rfl <;>
        rcases hP₁C _ (hQ₂_supp _ hw2) (List.getElem_mem _) with h' | h'
      · exact (e14 (hC.getElem_inj h1 h4 h'.symm)).elim
      · exact (e34 (hC.getElem_inj h3 h4 h'.symm)).elim
      · exact (e12 (hC.getElem_inj h1 h2 h'.symm)).elim
      · exact (e23 (hC.getElem_inj h2 h3 h')).elim)
    (Or.inr (by omega)) (Or.inr (by omega))
  refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
    (fun w hw ↦ ?_) (fun w hw hB ↦ ?_) hwN fun hmem ↦ ?_
  · rcases hcs w hw with hL' | h2' | h1'
    · exact hCG1 w (hL_in_C w hL')
    · exact hP₁G1 w (hQ₂_supp w h2')
    · rcases hQ₁_supp w h1' with rfl | rfl <;> exact hCG1 _ (List.getElem_mem _)
  · rcases hcs w hw with hL' | h2' | h1'
    · exact hB.1 (hL_in_C w hL')
    · exact hP₁nB1 w (hQ₂_supp w h2') hB
    · rcases hQ₁_supp w h1' with rfl | rfl <;> exact hB.1 (List.getElem_mem _)
  · rcases hcs _ hmem with hL' | h2' | h1'
    · exact hhw_notL hL'
    · rcases hP₁C _ (hQ₂_supp _ h2') (List.getElem_mem hiw) with h | h
      · exact hw_ne1 h
      · exact hw_ne3 h
    · rcases hQ₁_supp _ h1' with h | h
      · exact hw_ne4 h
      · exact hw_ne2 h

private lemma adj_of_mem_cycleEdgeSet {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) : G.Adj u v := by
  obtain ⟨k, hk, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp he
  have hadj := hC.2.2 k hk
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hadj, hadj.symm]

/-- Eliminates the chord subcase of Case B (`main.tex` lines 434–438). -/
theorem caseB_chord_contradiction {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent} (hD₁B₁ : D₁ ≠ B₁)
    {i₁ j₁ i₂ j₂ : ℕ} (hord : CyclicOrder4 C.length i₁ j₁ i₂ j₂)
    {P₁ : G.Walk (C[i₁]'hord.1) (C[i₂]'hord.2.2.1)}
    (hP₁ : IsCycleBridge G C P₁) (heP₁ : Even P₁.length) (hP₁len : 2 ≤ P₁.length)
    (hP₁D1 : ∀ w ∈ P₁.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨
      w = C[i₁]'hord.1 ∨ w = C[i₂]'hord.2.2.1)
    (hodd13 : ¬ Even (cycleSpan C i₁ i₂))
    (hnot_adj13 : ¬ G.Adj (C[i₁]'hord.1) (C[i₂]'hord.2.2.1))
    (hadj24 : G.Adj (C[j₁]'hord.2.1) (C[j₂]'hord.2.2.2.1)) : False := by
  classical
  have ⟨e12, e13, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  have hu12 : C[i₁]'h1 ≠ C[j₁]'h2 := fun h ↦ e12 (hC.getElem_inj h1 h2 h)
  have hu13 : C[i₁]'h1 ≠ C[i₂]'h3 := fun h ↦ e13 (hC.getElem_inj h1 h3 h)
  have hu14 : C[i₁]'h1 ≠ C[j₂]'h4 := fun h ↦ e14 (hC.getElem_inj h1 h4 h)
  have hu23 : C[j₁]'h2 ≠ C[i₂]'h3 := fun h ↦ e23 (hC.getElem_inj h2 h3 h)
  have hu24 : C[j₁]'h2 ≠ C[j₂]'h4 := fun h ↦ e24 (hC.getElem_inj h2 h4 h)
  have hu34 : C[i₂]'h3 ≠ C[j₂]'h4 := fun h ↦ e34 (hC.getElem_inj h3 h4 h)
  have hD₁_D := compVerts_subset_D_of_ne_B1 hG hcut hBD hBsubB₁ hD₁B₁
  have hP₁G1 : ∀ w ∈ P₁.support, w ∈ compVerts G {x, y} D ∪ {x, y} := fun w hw ↦
    (hP₁D1 w hw).elim (fun h ↦ .inl (hD₁_D h))
      (fun h ↦ h.elim (fun he ↦ he ▸ hCG1 _ (List.getElem_mem h1))
        (fun he ↦ he ▸ hCG1 _ (List.getElem_mem h3)))
  have hP₁nB1 : ∀ w ∈ P₁.support, w ∉ compVerts G {v : V | v ∈ C} B₁ := fun w hw hB ↦
    (hP₁D1 w hw).elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁B₁) · hB)
      (fun h ↦ h.elim (fun he ↦ hB.1 (he ▸ List.getElem_mem h1))
        (fun he ↦ hB.1 (he ▸ List.getElem_mem h3)))
  have hP₁C := hP₁.2.2.2.2.2.2
  have hP₁G1_r : ∀ w ∈ P₁.reverse.support, w ∈ compVerts G {x, y} D ∪ {x, y} :=
    fun w hw ↦ hP₁G1 w (by simpa using hw)
  have hP₁nB1_r : ∀ w ∈ P₁.reverse.support, w ∉ compVerts G {v : V | v ∈ C} B₁ :=
    fun w hw ↦ hP₁nB1 w (by simpa using hw)
  have hP₁C_r : ∀ w ∈ P₁.reverse.support, w ∈ C → w = C[i₂]'h3 ∨ w = C[i₁]'h1 :=
    fun w hw hwC ↦ (hP₁C w (by simpa using hw) hwC).symm
  have hN_sub : ∀ w ∈ compNeighbors G {v : V | v ∈ C} B₁,
      w = C[i₁]'h1 ∨ w = C[j₁]'h2 ∨ w = C[i₂]'h3 ∨ w = C[j₂]'h4 := by
    intro w hwN
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hn1, hn2, hn3, hn4⟩
    obtain ⟨iw, hiw, rfl⟩ := List.mem_iff_getElem.mp hwN.1
    have hnw1 : iw ≠ i₁ := fun h ↦ hn1 (by subst h; rfl)
    have hnw2 : iw ≠ j₁ := fun h ↦ hn2 (by subst h; rfl)
    have hnw3 : iw ≠ i₂ := fun h ↦ hn3 (by subst h; rfl)
    have hnw4 : iw ≠ j₂ := fun h ↦ hn4 (by subst h; rfl)
    have hd1 : 0 < (iw + C.length - i₁) % C.length := cyclicDist_pos_of_ne h1 hiw hnw1.symm
    have hd2 : (iw + C.length - i₁) % C.length ≠ (j₁ + C.length - i₁) % C.length :=
      fun heq ↦ hnw2 (cyclicDist_inj h1 hiw h2 heq)
    have hd3 : (iw + C.length - i₁) % C.length ≠ (i₂ + C.length - i₁) % C.length :=
      fun heq ↦ hnw3 (cyclicDist_inj h1 hiw h3 heq)
    have hd4 : (iw + C.length - i₁) % C.length ≠ (j₂ + C.length - i₁) % C.length :=
      fun heq ↦ hnw4 (cyclicDist_inj h1 hiw h4 heq)
    have hord2 := hord.rotate.rotate
    have hsp := hord.cyclicDist_splits
    by_cases hw2 : (iw + C.length - i₁) % C.length < (j₁ + C.length - i₁) % C.length
    · exact caseB_no_chord_openArc hC hCG1 hBsubB₁ hCmax hord hP₁.1 hP₁G1 hP₁nB1 hP₁C hP₁len
        hadj24 hiw hd1 hw2 hwN
    · by_cases hw3 : (iw + C.length - i₁) % C.length < (i₂ + C.length - i₁) % C.length
      · exact caseB_no_chord_backArc hC hCG1 hBsubB₁ hCmax hord hP₁.1 hP₁G1 hP₁nB1 hP₁C hP₁len
          hadj24 hiw (by omega) hw3 hwN
      · have hw_pos_3 : 0 < (iw + C.length - i₂) % C.length :=
          cyclicDist_pos_of_ne h3 hiw hnw3.symm
        have htri := cyclicDist_triangle h1 h3 hiw (by omega)
        have htri4 := cyclicDist_triangle h1 h3 h4 hord.2.2.2.2.2.2.le
        have hlt_n := Nat.mod_lt (iw + C.length - i₁) hC.pos_length
        by_cases hw4 : (iw + C.length - i₁) % C.length < (j₂ + C.length - i₁) % C.length
        · exact caseB_no_chord_openArc hC hCG1 hBsubB₁ hCmax hord2 hP₁.1.reverse hP₁G1_r hP₁nB1_r
            hP₁C_r (by simpa using hP₁len) hadj24.symm hiw hw_pos_3 (by omega) hwN
        · have hsym := cyclicDist_add_symm h1 h3 e13
          exact caseB_no_chord_backArc hC hCG1 hBsubB₁ hCmax hord2 hP₁.1.reverse hP₁G1_r hP₁nB1_r
            hP₁C_r (by simpa using hP₁len) hadj24.symm hiw (by omega) (by omega) hwN
  have heven24_of_u : C[i₁]'h1 ∈ compNeighbors G {v : V | v ∈ C} B₁ ∨
      C[i₂]'h3 ∈ compNeighbors G {v : V | v ∈ C} B₁ → Even (cycleSpan C j₁ j₂) := fun huN ↦
    caseB_chord_even_span_v hC hCeven hCG1 hBsubB₁ hCmax hord hadj24 huN
  have hnot_edge24 : s(C[j₁]'h2, C[j₂]'h4) ∉ cycleEdgeSet C :=
    not_mem_cycleEdgeSet_of_two_le_arcs hC h2 h4 e24
      (by have := hord.rotate.2.2.2.2.1; have := hord.rotate.2.2.2.2.2.1; omega)
      (by have := hord.rotate.rotate.rotate.2.2.2.2.1
          have := hord.rotate.rotate.rotate.2.2.2.2.2.1; omega)
  have hfinish : ∀ {r₁ r₂ : V} (pe : G.Walk r₁ r₂),
      IsCycleBridge G C pe → Even pe.length →
      r₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ → r₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ →
      (∀ z ∈ pe.support, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = r₁ ∨ z = r₂) →
      False := by
    intro r₁ r₂ pe hpe hepe hr₁N hr₂N hpeB
    have hne_r := hpe.2.2.2.2.1
    have hdisj_one : ∀ {u v : V} (q : G.Walk u v),
        (∀ z ∈ q.support, z ∈ compVerts G {v | v ∈ C} B₁ ∨ z = u ∨ z = v) →
        u = C[i₁]'h1 → v ∈ C → v ≠ C[i₂]'h3 →
        ∀ z ∈ q.support, z ∈ P₁.support → z = C[i₁]'h1 := by
      intro u v q hqB hu hvC hv3 z hzq hzP
      rcases hqB z hzq with hB | rfl | rfl
      · exact (hP₁nB1 z hzP hB).elim
      · exact hu
      · rcases hP₁C z hzP hvC with h | h
        · exact h
        · exact (hv3 h).elim
    have hdisj_one_r : ∀ {u v : V} (q : G.Walk u v),
        (∀ z ∈ q.support, z ∈ compVerts G {v | v ∈ C} B₁ ∨ z = u ∨ z = v) →
        u = C[i₂]'h3 → v ∈ C → v ≠ C[i₁]'h1 →
        ∀ z ∈ q.support, z ∈ P₁.reverse.support → z = C[i₂]'h3 := by
      intro u v q hqB hu hvC hv1 z hzq hzP
      rw [Walk.support_reverse, List.mem_reverse] at hzP
      rcases hqB z hzq with hB | rfl | rfl
      · exact (hP₁nB1 z hzP hB).elim
      · exact hu
      · rcases hP₁C z hzP hvC with h | h
        · exact (hv1 h).elim
        · exact h
    have h13_case : ∀ (pe' : G.Walk (C[i₁]'h1) (C[i₂]'h3)),
        IsCycleBridge G C pe' → Even pe'.length →
        (∀ z ∈ pe'.support, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨
          z = C[i₁]'h1 ∨ z = C[i₂]'h3) →
        Even (cycleSpan C j₁ j₂) → HasCycleDivFour G := by
      intro pe' hpe' hepe' hpe'B hev24
      have hdisj : ∀ z ∈ pe'.support, z ∈ P₁.support → z = C[i₁]'h1 ∨ z = C[i₂]'h3 :=
        fun z hzp hzP ↦ (hpe'B z hzp).elim (fun hB ↦ (hP₁nB1 z hzP hB).elim) id
      by_cases he12 : Even (cycleArc G hC i₁ j₁ h1 h2).length
      · exact caseB_chord_u1u2 hC hCeven hord hP₁ heP₁ hadj24 hodd13 hev24 he12
          hpe' hepe' hdisj
      · have h13_odd := (even_cycleArc_length_iff_even_cycleSpan hC hCeven h1 h3).not.mpr hodd13
        have h24_ev := (even_cycleArc_length_iff_even_cycleSpan hC hCeven h2 h4).mpr hev24
        have hsum13 := (cycleArc_split G hC h1 h2 h3 (le_of_lt hord.2.2.2.2.2.1)).1
        have hsum24 := (cycleArc_split G hC h2 h3 h4 (le_of_lt hord.rotate.2.2.2.2.2.1)).1
        simp only [Walk.length_append] at hsum13 hsum24
        have he34 : Even (cycleArc G hC i₂ j₂ h3 h4).length := by
          rw [Nat.even_iff] at he12 h13_odd h24_ev ⊢; omega
        exact caseB_chord_u1u2 hC hCeven hord.rotate.rotate hP₁.symm (by simpa using heP₁)
          hadj24.symm (by rwa [cycleSpan_comm]) (by rwa [cycleSpan_comm]) he34
          hpe'.symm (by simpa using hepe')
          (fun z hz1 hz2 ↦ (hdisj z (by simpa using hz1) (by simpa using hz2)).symm)
    rcases hN_sub r₁ hr₁N with rfl | rfl | rfl | rfl <;>
      rcases hN_sub r₂ hr₂N with rfl | rfl | rfl | rfl
    · exact hne_r rfl
    · by_cases hsp : Even (cycleSpan C i₁ j₁)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe hepe h1 h2 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjSame hC hCeven hord hP₁ heP₁ hadj24 hodd13
          (heven24_of_u (.inl hr₁N)) hsp hpe hepe
          (hdisj_one pe hpeB rfl (List.getElem_mem h2) hu23))
    · exact hG.2.1 (h13_case pe hpe hepe hpeB (heven24_of_u (.inl hr₁N)))
    · by_cases hsp : Even (cycleSpan C i₁ j₂)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe hepe h1 h4 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjOpp hC hCeven hord hP₁ heP₁ hadj24 hodd13
          (heven24_of_u (.inl hr₁N)) hsp hpe hepe
          (hdisj_one pe hpeB rfl (List.getElem_mem h4) hu34.symm))
    · by_cases hsp : Even (cycleSpan C i₁ j₁)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe.symm (by simpa using hepe) h1 h2 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjSame hC hCeven hord hP₁ heP₁ hadj24 hodd13
          (heven24_of_u (.inl hr₂N)) hsp hpe.symm (by simpa using hepe)
          (hdisj_one pe.reverse (fun z hz ↦ (hpeB z (by simpa using hz)).imp_right Or.symm)
            rfl (List.getElem_mem h2) hu23))
    · exact hne_r rfl
    · by_cases hsp : Even (cycleSpan C i₂ j₁)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe.symm (by simpa using hepe) h3 h2 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjOpp hC hCeven hord.rotate.rotate hP₁.symm
          (by simpa using heP₁) hadj24.symm (by rwa [cycleSpan_comm])
          (by rw [cycleSpan_comm]; exact heven24_of_u (.inr hr₂N))
          hsp hpe.symm (by simpa using hepe)
          (hdisj_one_r pe.reverse (fun z hz ↦ (hpeB z (by simpa using hz)).imp_right Or.symm)
            rfl (List.getElem_mem h2) hu12.symm))
    · exact hG.2.1 (leBridge_crossed hC hCeven ⟨hP₁, hpe, fun z hzP hzpe ↦ by
          rcases hpeB z hzpe with hB | rfl | rfl
          · exact hP₁nB1 z hzP hB
          · rcases hP₁C _ hzP (List.getElem_mem h2) with h | h
            exacts [hu12 h.symm, hu23 h]
          · rcases hP₁C _ hzP (List.getElem_mem h4) with h | h
            exacts [hu14 h.symm, hu34 h.symm],
        i₁, i₂, j₁, j₂, h1, h3, h2, h4, rfl, rfl, rfl, rfl, .inl hord⟩ heP₁ hepe)
    · exact hG.2.1 (h13_case pe.reverse hpe.symm (by simpa using hepe)
        (fun z hz ↦ (hpeB z (by simpa using hz)).imp_right Or.symm) (heven24_of_u (.inl hr₂N)))
    · by_cases hsp : Even (cycleSpan C i₂ j₁)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe hepe h3 h2 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjOpp hC hCeven hord.rotate.rotate hP₁.symm
          (by simpa using heP₁) hadj24.symm (by rwa [cycleSpan_comm])
          (by rw [cycleSpan_comm]; exact heven24_of_u (.inr hr₁N))
          hsp hpe hepe (hdisj_one_r pe hpeB rfl (List.getElem_mem h2) hu12.symm))
    · exact hne_r rfl
    · by_cases hsp : Even (cycleSpan C i₂ j₂)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe hepe h3 h4 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjSame hC hCeven hord.rotate.rotate hP₁.symm
          (by simpa using heP₁) hadj24.symm (by rwa [cycleSpan_comm])
          (by rw [cycleSpan_comm]; exact heven24_of_u (.inr hr₁N))
          hsp hpe hepe (hdisj_one_r pe hpeB rfl (List.getElem_mem h4) hu14.symm))
    · by_cases hsp : Even (cycleSpan C i₁ j₂)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe.symm (by simpa using hepe) h1 h4 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjOpp hC hCeven hord hP₁ heP₁ hadj24 hodd13
          (heven24_of_u (.inl hr₂N)) hsp hpe.symm (by simpa using hepe)
          (hdisj_one pe.reverse (fun z hz ↦ (hpeB z (by simpa using hz)).imp_right Or.symm)
            rfl (List.getElem_mem h4) hu34.symm))
    · exact hG.2.1 (leBridge_crossed hC hCeven ⟨hP₁, hpe, fun z hzP hzpe ↦ by
          rcases hpeB z hzpe with hB | rfl | rfl
          · exact hP₁nB1 z hzP hB
          · rcases hP₁C _ hzP (List.getElem_mem h4) with h | h
            exacts [hu14 h.symm, hu34 h.symm]
          · rcases hP₁C _ hzP (List.getElem_mem h2) with h | h
            exacts [hu12 h.symm, hu23 h],
        i₁, i₂, j₂, j₁, h1, h3, h4, h2, rfl, rfl, rfl, rfl, .inr hord⟩ heP₁ hepe)
    · by_cases hsp : Even (cycleSpan C i₂ j₂)
      · exact hG.2.1 (leBridge_even_span hC hCeven hpe.symm (by simpa using hepe) h3 h4 rfl rfl hsp)
      · exact hG.2.1 (caseB_chord_adjSame hC hCeven hord.rotate.rotate hP₁.symm
          (by simpa using heP₁) hadj24.symm (by rwa [cycleSpan_comm])
          (by rw [cycleSpan_comm]; exact heven24_of_u (.inr hr₂N))
          hsp hpe.symm (by simpa using hepe)
          (hdisj_one_r pe.reverse (fun z hz ↦ (hpeB z (by simpa using hz)).imp_right Or.symm)
            rfl (List.getElem_mem h4) hu14.symm))
    · exact hne_r rfl
  rcases exists_adjBridge_data_or_evenPairEdge hG hcut hBD hC hCG1 hBsubB₁ with
    ⟨r₁, r₂, a₁, a₂, c', p₁, p₂, hr₁N, hr₂N, hne, _, _, _, _, _, _, _, _, _, hS, hbridge⟩ |
    ⟨hxC, hyC, hxyE, _, hN_eq, pe, hpe, hepe, hpeB₁⟩
  · obtain ⟨pe, _, hpe, _, hepe, _, hpeS, _⟩ := hbridge.exists_even_and_odd_bridge
    exact hfinish pe hpe hepe hr₁N hr₂N fun z hz ↦ hS z (hpeS z hz)
  · have hxN : x ∈ compNeighbors G {v : V | v ∈ C} B₁ := hN_eq ▸ Or.inl rfl
    have hyN : y ∈ compNeighbors G {v : V | v ∈ C} B₁ := hN_eq ▸ Or.inr rfl
    have hxy_not : ¬ ((x = C[i₁]'h1 ∧ y = C[i₂]'h3) ∨ (x = C[i₂]'h3 ∧ y = C[i₁]'h1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot_adj13 (adj_of_mem_cycleEdgeSet hC hxyE)
      · exact hnot_adj13 (adj_of_mem_cycleEdgeSet hC hxyE).symm
    have hvw_not : ¬ ((x = C[j₁]'h2 ∧ y = C[j₂]'h4) ∨ (x = C[j₂]'h4 ∧ y = C[j₁]'h2)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot_edge24 hxyE
      · exact hnot_edge24 (Sym2.eq_swap ▸ hxyE)
    rcases hN_sub x hxN with rfl | rfl | rfl | rfl <;>
      rcases hN_sub y hyN with rfl | rfl | rfl | rfl
    all_goals first
      | exact hcut.1.1 rfl
      | exact hxy_not (.inl ⟨rfl, rfl⟩)
      | exact hxy_not (.inr ⟨rfl, rfl⟩)
      | exact hvw_not (.inl ⟨rfl, rfl⟩)
      | exact hvw_not (.inr ⟨rfl, rfl⟩)
      | exact hfinish pe hpe hepe hxN hyN hpeB₁

end CaseBChordContradiction

end Papers.arxiv_2312_09999
