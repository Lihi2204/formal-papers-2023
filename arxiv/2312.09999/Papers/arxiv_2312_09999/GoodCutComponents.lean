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

/-!
# Claim 5 Subclaim 5.1: Case B Helpers and Chord Subcases

Provides the bridge-extraction lemma `exists_adjBridge_data_or_evenPairEdge` and the geometric
$\varTheta$-elimination helpers for the crossing-chord subcase of Case B (`|N_C(D₁)| = 2`) in
Subclaim 5.1 of Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`).

## Main declarations

* `exists_adjBridge_data_or_evenPairEdge`: extracts either an `IsAdjustableBridge` tuple from
  $G[V(B) \cup \{x, y\}]$ to $C$ or an even $(x, y)$-bridge when $s(x, y) \in E(C)$.
* `not_mem_cycleEdgeSet_of_two_le_arcs`, `caseB_no_chord_openArc`, `caseB_chord_even_span_v`,
  `caseB_chord_u1u2`, `caseB_chord_adjSame`, `caseB_chord_adjOpp`: chord-subcase elimination tools
  used to prove `clOneComponent` in `GoodCutOneComp.lean`.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 432–438
  (`\label{ClOneComponent}`, Case B).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Cycle-Arc Indexing and `B₁`-Bridge Extraction -/

section Helpers

/-- Indexing helper for `cycleArc G hL i j` along the cycle list `L`. -/
lemma getVert_cycleArc_of_le {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) {i k j : ℕ} (hi : i < L.length) (hk : k < L.length) (hj : j < L.length)
    (hle : (k + L.length - i) % L.length ≤ (j + L.length - i) % L.length) :
    (cycleArc G hL i j hi hj).getVert ((k + L.length - i) % L.length) = L[k]'hk := by
  rw [cycleArc_getVert G hL hi hj hle]
  congr 1; exact add_cyclicDist_mod hi hk

/-- Extracts from $G[V(B) \cup \{x, y\}]$ either an explicit adjustable-bridge tuple to $C$ with
odd cycle inside $B \cup \{x, y\}$ (when $\neg(x \in C \land y \in C)$ or $xy \notin E(C)$) or an
even $(x, y)$-bridge inside $B_1 \cup \{x, y\}$ when $s(x, y) \in E(C)$. -/
theorem exists_adjBridge_data_or_evenPairEdge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hC : IsCycleList G C) (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁) :
    (∃ (r₁ r₂ a₁ a₂ : V) (c' : G.Walk a₁ a₁) (p₁ : G.Walk r₁ a₁) (p₂ : G.Walk a₂ r₂),
      r₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧ r₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧
      r₁ ≠ r₂ ∧ c'.IsCycle ∧ Odd c'.length ∧ a₂ ∈ c'.support ∧ p₁.IsPath ∧ p₂.IsPath ∧
      (∀ z ∈ c'.support, z ∈ compVerts G {x, y} B ∨ z = x ∨ z = y) ∧
      (∀ z ∈ p₁.support, z ∈ c'.support → z = a₁) ∧
      (∀ z ∈ p₂.support, z ∈ c'.support → z = a₂) ∧
      (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
      (∀ z ∈ ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support} : Set V),
        z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = r₁ ∨ z = r₂) ∧
      IsAdjustableBridge G C r₁ r₂
        ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support})) ∨
    (x ∈ C ∧ y ∈ C ∧ s(x, y) ∈ cycleEdgeSet C ∧
      compVerts G {v : V | v ∈ C} B₁ = compVerts G {x, y} B ∧
      compNeighbors G {v : V | v ∈ C} B₁ = {x, y} ∧
      ∃ pe : G.Walk x y, IsCycleBridge G C pe ∧ Even pe.length ∧
        ∀ z ∈ pe.support, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = x ∨ z = y) := by
  classical
  by_cases hboth : x ∈ C ∧ y ∈ C
  · obtain ⟨hxC, hyC⟩ := hboth
    obtain ⟨hB₁_eq, hN_eq⟩ := compVerts_eq_B_of_pair_mem hG hcut hBD hCG1 hBsubB₁ hxC hyC
    by_cases he : s(x, y) ∈ cycleEdgeSet C
    · obtain ⟨pe, hpe, heven, h2len, hsupp⟩ := exists_evenPath_in_comp hG hcut.1 B
      have hpeC : ∀ z ∈ pe.support, z ∈ C → z = x ∨ z = y := fun z hz hzC ↦
        (hsupp z hz).resolve_left fun hB ↦ (hB₁_eq ▸ hB).1 hzC
      refine Or.inr ⟨hxC, hyC, he, hB₁_eq, hN_eq, pe,
        IsCycleBridge.of_two_le_length hpe h2len hxC hyC hcut.1.1 hpeC, heven, fun z hz ↦ ?_⟩
      exact (hsupp z hz).imp_left (hB₁_eq ▸ ·)
    · obtain ⟨a₁, a₂, c', p₁, p₂, hc', hodd, ha₂, hp₁, hp₂, h1c, h2c, h12, hcS, h1S, h2S⟩ :=
        hcut.exists_adjustablePath (clTwoConnected hG) B
      let S : Set V := {w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support}
      have hS_sub : ∀ z ∈ S, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = x ∨ z = y := fun z hz ↦ by
        have hz' : z ∈ compVerts G {x, y} B ∪ {x, y} := by
          rcases hz with (h | h) | h
          exacts [hcS z h, h1S z h, h2S z h]
        exact hz'.imp (hBsubB₁ ·) id
      have hbridge : IsAdjustableBridge G C x y S := by
        have hdel := IsAdjustablePath.deleteEdges_of_avoid
          ⟨a₁, a₂, c', p₁, p₂, hc', hodd, ha₂, hp₁, hp₂, h1c, h2c, h12,
            fun z hz ↦ Or.inl (Or.inl hz), fun z hz ↦ Or.inl (Or.inr hz), fun z hz ↦ Or.inr hz⟩
          (E := cycleEdgeSet C) fun u hu v hv huvC ↦ by
          obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp huvC
          have huv_ne : u ≠ v := by
            have := (hC.2.2 i hi).ne
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [this, this.symm]
          have hmemC : ∀ w ∈ S, w ∈ C → w = x ∨ w = y := fun w hw hwC ↦
            (hS_sub w hw).resolve_left fun hB₁ ↦ hB₁.1 hwC
          have huC : u ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact List.getElem_mem _
          have hvC : v ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact List.getElem_mem _
          rcases hmemC u hu huC with hux | huy <;> rcases hmemC v hv hvC with hvx | hvy
          · exact huv_ne (hux.trans hvx.symm)
          · exact he (hux ▸ hvy ▸ huvC)
          · exact he (Sym2.eq_swap ▸ huy ▸ hvx ▸ huvC)
          · exact huv_ne (huy.trans hvy.symm)
        exact ⟨hdel, hxC, hyC, fun z hz hzC ↦ (hS_sub z hz).resolve_left fun hB₁ ↦ hB₁.1 hzC⟩
      exact Or.inl ⟨x, y, a₁, a₂, c', p₁, p₂, hN_eq ▸ Or.inl rfl, hN_eq ▸ Or.inr rfl, hcut.1.1,
        hc', hodd, ha₂, hp₁, hp₂, fun z hz ↦ (hcS z hz).imp_right id, h1c, h2c, h12,
        hS_sub, hbridge⟩
  · obtain ⟨r₁, r₂, a₁, a₂, c', p₁, p₂, hr₁N, hr₂N, hne, hc', hodd, ha₂, hp₁, hp₂,
        hc'B, h1c, h2c, h12, hS⟩ :=
      exists_adjBridge_data_of_not_both_mem hG hcut hC hBsubB₁ hboth
    exact Or.inl ⟨r₁, r₂, a₁, a₂, c', p₁, p₂, hr₁N, hr₂N, hne, hc', hodd, ha₂, hp₁, hp₂,
      hc'B, h1c, h2c, h12, hS,
      isAdjustableBridge_of_B1_tuple hBsubB₁ hboth hr₁N.1 hr₂N.1 hc' hodd ha₂ hp₁ hp₂
        hc'B h1c h2c h12 hS⟩

end Helpers

/-! ### 2. Case B Helpers: Chord Subcase -/

section CaseBChord

/-- Two vertices at arc distance $\ge 2$ on both sides of $C$ do not form a cycle edge. -/
lemma not_mem_cycleEdgeSet_of_two_le_arcs {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
    (hij : i ≠ j) (h1 : 2 ≤ (j + C.length - i) % C.length)
    (h2 : 2 ≤ (i + C.length - j) % C.length) :
    s(C[i]'hi, C[j]'hj) ∉ cycleEdgeSet C := by
  intro he
  obtain ⟨k, hk, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp he
  have hpos := hC.pos_length
  have h3 := hC.1
  have hk1 : (k + 1) % C.length < C.length := Nat.mod_lt _ hpos
  have hdist1 : ((k + 1) % C.length + C.length - k) % C.length = 1 := by
    by_cases hkl : k + 1 = C.length
    · rw [hkl, Nat.mod_self, zero_add, show C.length - k = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (show k + 1 < C.length by omega),
        show k + 1 + C.length - k = 1 + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
  · have hik : i = k := hC.getElem_inj hi hk hi_eq
    have hjk : j = (k + 1) % C.length := hC.getElem_inj hj hk1 hj_eq
    subst hik hjk; omega
  · have hjk : j = k := hC.getElem_inj hj hk hj_eq
    have hik : i = (k + 1) % C.length := hC.getElem_inj hi hk1 hi_eq
    subst hik hjk; omega

/-- In Case B with a crossing chord $C[i_2] \sim C[i_4]$, no neighbor of $B_1$ lies strictly in
$C(i_1, i_2)$. -/
lemma caseB_no_chord_openArc {V : Type*} [Finite V] {G : SimpleGraph V}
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
    (hw_pos : 0 < (iw + C.length - i₁) % C.length)
    (hw_lt : (iw + C.length - i₁) % C.length < (i₂ + C.length - i₁) % C.length)
    (hwN : C[iw]'hiw ∈ compNeighbors G {v : V | v ∈ C} B₁) : False := by
  have ⟨e12, e13, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  let L := cycleArc G hC i₂ i₁ h2 h1
  have hL : L.IsPath := cycleArc_isPath G hC i₂ i₁ h2 h1
  have hL_in_C : ∀ w ∈ L.support, w ∈ C := fun w hw ↦ cycleArc_mem_list G hC h2 h1 hw
  let j₃ := (i₃ + C.length - i₂) % C.length
  let j₄ := (i₄ + C.length - i₂) % C.length
  have hj₃_pos : 0 < j₃ := cyclicDist_pos_of_ne h2 h3 e23
  have hj₃₄ : j₃ < j₄ := hord.rotate.2.2.2.2.2.1
  have hj₄_lt' : (i₄ + C.length - i₂) % C.length < (i₁ + C.length - i₂) % C.length :=
    hord.rotate.2.2.2.2.2.2
  have hj₄_lt : j₄ < L.length := by simpa [L, cycleArc_length, j₄] using hj₄_lt'
  have hLj₃ : L.getVert j₃ = C[i₃]'h3 :=
    getVert_cycleArc_of_le hC h2 h3 h1 (le_of_lt (lt_trans hj₃₄ hj₄_lt'))
  have hLj₄ : L.getVert j₄ = C[i₄]'h4 :=
    getVert_cycleArc_of_le hC h2 h4 h1 (le_of_lt hj₄_lt')
  have hL0 : L.getVert 0 = C[i₂]'h2 := by rw [Walk.getVert_zero]
  have hLend : L.getVert L.length = C[i₁]'h1 := by rw [Walk.getVert_length]
  let Q₂ : G.Walk (L.getVert 0) (L.getVert j₄) :=
    (Walk.cons hadj24 Walk.nil).copy hL0.symm hLj₄.symm
  let Q₁ : G.Walk (L.getVert j₃) (L.getVert L.length) := P₁.reverse.copy hLj₃.symm hLend.symm
  have hQ₂ : Q₂.IsPath := by
    rw [Walk.isPath_copy]; exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj24.ne])
  have hQ₁ : Q₁.IsPath := by rw [Walk.isPath_copy]; exact hP₁.reverse
  have hQ₂_supp : ∀ w ∈ Q₂.support, w = C[i₂]'h2 ∨ w = C[i₄]'h4 := fun w hw ↦ by
    rw [Walk.support_copy] at hw; simpa [Walk.support_cons, Walk.support_nil] using hw
  have hQ₁_supp : ∀ w ∈ Q₁.support, w ∈ P₁.support := fun w hw ↦ by
    rw [Walk.support_copy] at hw; simpa using hw
  have hhw_notL : C[iw]'hiw ∉ L.support := fun hm ↦ by
    obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC h2 h1 _).mp hm
    obtain rfl : iw = m := hC.getElem_inj hiw hm' heq
    simp only [cyclicDist_eq_ite h1 hiw, cyclicDist_eq_ite h1 h2, cyclicDist_eq_ite h2 hiw,
      cyclicDist_eq_ite h2 h1] at hw_pos hw_lt hle
    split_ifs at * <;> omega
  have hw_ne1 : C[iw]'hiw ≠ C[i₁]'h1 := fun heq ↦ by
    have := hC.getElem_inj hiw h1 heq; subst this; rw [cyclicDist_self] at hw_pos; omega
  have hw_ne2 : C[iw]'hiw ≠ C[i₂]'h2 := fun heq ↦ by
    have := hC.getElem_inj hiw h2 heq; subst this; omega
  have hw_ne3 : C[iw]'hiw ≠ C[i₃]'h3 := fun heq ↦ by
    have := hC.getElem_inj hiw h3 heq; subst this
    exact hhw_notL (hLj₃ ▸ Walk.getVert_mem_support L j₃)
  have hw_ne4 : C[iw]'hiw ≠ C[i₄]'h4 := fun heq ↦ by
    have := hC.getElem_inj hiw h4 heq; subst this
    exact hhw_notL (hLj₄ ▸ Walk.getVert_mem_support L j₄)
  obtain ⟨v₀, c, hc, hce, hcs⟩ := exists_even_isCycle_of_path_two_chords hL
    (by omega : 0 < j₄) (le_of_lt hj₄_lt) (by omega : j₃ < L.length) le_rfl
    (by omega : 0 < L.length) hj₃₄ (fun ⟨h, _⟩ ↦ by omega) hQ₂ hQ₁
    (fun w hw _ ↦ (hQ₂_supp w hw).imp (·.trans hL0.symm) (·.trans hLj₄.symm))
    (fun w hw hwL ↦ (hP₁C w (hQ₁_supp w hw) (hL_in_C w hwL)).symm.imp
      (·.trans hLj₃.symm) (·.trans hLend.symm))
    (fun w hw2 hw1 ↦ by
      rcases hQ₂_supp w hw2 with rfl | rfl <;>
        rcases hP₁C _ (hQ₁_supp _ hw1) (List.getElem_mem _) with h' | h'
      · exact (e12 (hC.getElem_inj h1 h2 h'.symm)).elim
      · exact (e23 (hC.getElem_inj h2 h3 h')).elim
      · exact (e14 (hC.getElem_inj h1 h4 h'.symm)).elim
      · exact (e34 (hC.getElem_inj h3 h4 h'.symm)).elim)
    (Or.inr (by omega))
    (Or.inl (by simp only [Q₁, Walk.length_copy, Walk.length_reverse]; exact hP₁len))
  refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
    (fun w hw ↦ ?_) (fun w hw hB ↦ ?_) hwN fun hmem ↦ ?_
  · rcases hcs w hw with hL' | h2' | h1'
    · exact hCG1 w (hL_in_C w hL')
    · rcases hQ₂_supp w h2' with rfl | rfl <;> exact hCG1 _ (List.getElem_mem _)
    · exact hP₁G1 w (hQ₁_supp w h1')
  · rcases hcs w hw with hL' | h2' | h1'
    · exact hB.1 (hL_in_C w hL')
    · rcases hQ₂_supp w h2' with rfl | rfl <;> exact hB.1 (List.getElem_mem _)
    · exact hP₁nB1 w (hQ₁_supp w h1') hB
  · rcases hcs _ hmem with hL' | h2' | h1'
    · exact hhw_notL hL'
    · rcases hQ₂_supp _ h2' with h | h
      · exact hw_ne2 h
      · exact hw_ne4 h
    · rcases hP₁C _ (hQ₁_supp _ h1') (List.getElem_mem hiw) with h | h
      · exact hw_ne1 h
      · exact hw_ne3 h

/-- If a chord $v_1 v_2$ of $C$ misses a neighbor of $B_1$ on each side, it has even span. -/
lemma caseB_chord_even_span_v {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {i₁ i₂ i₃ i₄ : ℕ} (hord : CyclicOrder4 C.length i₁ i₂ i₃ i₄)
    (hadj24 : G.Adj (C[i₂]'hord.2.1) (C[i₄]'hord.2.2.2.1))
    (huN : C[i₁]'hord.1 ∈ compNeighbors G {v : V | v ∈ C} B₁ ∨
      C[i₃]'hord.2.2.1 ∈ compNeighbors G {v : V | v ∈ C} B₁) :
    Even (cycleSpan C i₂ i₄) := by
  by_contra hodd
  have ⟨_, _, _, _, e24, _⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  have harc24_odd : ¬ Even (cycleArc G hC i₂ i₄ h2 h4).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h2 h4).not.mpr hodd
  have harc42_odd : ¬ Even (cycleArc G hC i₄ i₂ h4 h2).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h4 h2).not.mpr (by rwa [cycleSpan_comm])
  have hcyc : ∀ {a b k : ℕ} (ha : a < C.length) (hb : b < C.length) (hk : k < C.length),
      G.Adj (C[a]'ha) (C[b]'hb) → a ≠ b →
      2 ≤ (cycleArc G hC a b ha hb).length →
      ¬ Even (cycleArc G hC a b ha hb).length →
      C[k]'hk ∉ (cycleArc G hC a b ha hb).support →
      C[k]'hk ∈ compNeighbors G {v : V | v ∈ C} B₁ → False := by
    intro a b k ha hb hk hadj hab_ne hlen2 hodd_arc hnot_arc hkN
    let A := cycleArc G hC a b ha hb
    let E : G.Walk (C[a]'ha) (C[b]'hb) := Walk.cons hadj Walk.nil
    have hAneE : A ≠ E := fun heq ↦ by
      have hlen := congrArg Walk.length heq
      dsimp only [A, E] at hlen; simp only [Walk.length_cons, Walk.length_nil] at hlen
      omega
    have hc := isCycle_append_reverse_of_internallyDisjoint
      (fun heq ↦ hab_ne (hC.getElem_inj ha hb heq)) (cycleArc_isPath G hC a b ha hb)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])) hAneE
      (fun z _ hzE ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzE
        exact hzE)
    have hlen_even : Even (A.append E.reverse).length := by
      simp only [Walk.length_append, Walk.length_reverse, E, Walk.length_cons, Walk.length_nil]
      dsimp only [A]
      rw [Nat.even_iff] at hodd_arc ⊢; omega
    refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hlen_even
      (fun w hw ↦ ?_) (fun w hw hB ↦ ?_) hkN fun hmem ↦ ?_
    · rcases (Walk.mem_support_append_iff A E.reverse).mp hw with hA | hE
      · exact hCG1 w (cycleArc_mem_list G hC ha hb hA)
      · simp only [E, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hE
        rcases hE with rfl | rfl <;> exact hCG1 _ (List.getElem_mem _)
    · rcases (Walk.mem_support_append_iff A E.reverse).mp hw with hA | hE
      · exact hB.1 (cycleArc_mem_list G hC ha hb hA)
      · simp only [E, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hE
        rcases hE with rfl | rfl <;> exact hB.1 (List.getElem_mem _)
    · rcases (Walk.mem_support_append_iff A E.reverse).mp hmem with hA | hE
      · exact hnot_arc hA
      · simp only [E, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hE
        rcases hE with heq | heq
        · exact hnot_arc (heq.symm ▸ Walk.start_mem_support A)
        · exact hnot_arc (heq.symm ▸ Walk.end_mem_support A)
  rcases huN with hu1N | hu3N
  · have hnot : C[i₁]'h1 ∉ (cycleArc G hC i₂ i₄ h2 h4).support := fun hm ↦ by
      obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC h2 h4 _).mp hm
      obtain rfl : i₁ = m := hC.getElem_inj h1 hm' heq
      have := hord.rotate.2.2.2.2.2.2; omega
    have hlen2 : 2 ≤ (cycleArc G hC i₂ i₄ h2 h4).length := by
      simp only [cycleArc_length]
      have := hord.rotate.2.2.2.2.1; have := hord.rotate.2.2.2.2.2.1; omega
    exact hcyc h2 h4 h1 hadj24 e24 hlen2 harc24_odd hnot hu1N
  · have hnot : C[i₃]'h3 ∉ (cycleArc G hC i₄ i₂ h4 h2).support := fun hm ↦ by
      obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC h4 h2 _).mp hm
      obtain rfl : i₃ = m := hC.getElem_inj h3 hm' heq
      have := hord.rotate.rotate.rotate.2.2.2.2.2.2; omega
    have hlen2 : 2 ≤ (cycleArc G hC i₄ i₂ h4 h2).length := by
      simp only [cycleArc_length]
      have := hord.rotate.rotate.rotate.2.2.2.2.1
      have := hord.rotate.rotate.rotate.2.2.2.2.2.1; omega
    exact hcyc h4 h2 h3 hadj24.symm e24.symm hlen2 harc42_odd hnot hu3N

/-- Handles Case B chord subcase when the $B_1$-bridge has endpoints $\{u_1, u_2\}$. -/
lemma caseB_chord_u1u2 {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    {a₁ b₁ a₂ b₂ : ℕ} (hord : CyclicOrder4 C.length a₁ b₁ a₂ b₂)
    {P₁ : G.Walk (C[a₁]'hord.1) (C[a₂]'hord.2.2.1)}
    (hP₁ : IsCycleBridge G C P₁) (heP₁ : Even P₁.length)
    (hadj24 : G.Adj (C[b₁]'hord.2.1) (C[b₂]'hord.2.2.2.1))
    (hodd13 : ¬ Even (cycleSpan C a₁ a₂)) (heven24 : Even (cycleSpan C b₁ b₂))
    (heven12 : Even (cycleArc G hC a₁ b₁ hord.1 hord.2.1).length)
    {pe : G.Walk (C[a₁]'hord.1) (C[a₂]'hord.2.2.1)}
    (hpe : IsCycleBridge G C pe) (hepe : Even pe.length)
    (hdisj_pe_P₁ : ∀ z ∈ pe.support, z ∈ P₁.support →
      z = C[a₁]'hord.1 ∨ z = C[a₂]'hord.2.2.1) : HasCycleDivFour G := by
  have ⟨e12, e13, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  let A₁₂ := cycleArc G hC a₁ b₁ h1 h2
  let A₃₄ := cycleArc G hC a₂ b₂ h3 h4
  have h13_odd_arc : ¬ Even (cycleArc G hC a₁ a₂ h1 h3).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h1 h3).not.mpr hodd13
  have h24_even_arc : Even (cycleArc G hC b₁ b₂ h2 h4).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h2 h4).mpr heven24
  have hsum13 := (cycleArc_split G hC h1 h2 h3 (le_of_lt hord.2.2.2.2.2.1)).1
  have hsum24 := (cycleArc_split G hC h2 h3 h4 (le_of_lt hord.rotate.2.2.2.2.2.1)).1
  simp only [Walk.length_append] at hsum13 hsum24
  have hA₃₄_odd : ¬ Even A₃₄.length := by
    dsimp only [A₃₄]
    rw [Nat.even_iff] at heven12 h13_odd_arc h24_even_arc ⊢; omega
  let E : G.Walk (C[b₁]'h2) (C[b₂]'h4) := Walk.cons hadj24 Walk.nil
  let Q : G.Walk (C[a₁]'h1) (C[a₂]'h3) := (A₁₂.append E).append A₃₄.reverse
  have hA₁₂_disj_E : ∀ z ∈ A₁₂.support, z ∈ E.support → z = C[b₁]'h2 := fun z hzA hzE ↦ by
    simp only [E, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzE
    rcases hzE with rfl | rfl
    exacts [rfl, absurd hzA (hord.not_mem_arc_endpoints hC).2]
  have hAE_disj_A₃₄ : ∀ z ∈ (A₁₂.append E).support, z ∈ A₃₄.reverse.support →
      z = C[b₂]'h4 := fun z hzAE hz34 ↦ by
    have hz34' : z ∈ A₃₄.support := by simpa using hz34
    rcases (Walk.mem_support_append_iff A₁₂ E).mp hzAE with hz12 | hzE
    · exact (hord.arc_disjoint_opposite hC hz12 hz34').elim
    · simp only [E, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hzE
      rcases hzE with rfl | rfl
      exacts [absurd hz34' (hord.rotate.rotate.not_mem_arc_endpoints hC).2, rfl]
  have hQ_path : Q.IsPath := isPath_append_of_support_inter
    (isPath_append_of_support_inter (cycleArc_isPath G hC a₁ b₁ h1 h2)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj24.ne])) hA₁₂_disj_E)
    (cycleArc_isPath G hC a₂ b₂ h3 h4).reverse hAE_disj_A₃₄
  have hQ_even : Even Q.length := by
    simp only [Q, Walk.length_append, Walk.length_reverse, E, Walk.length_cons, Walk.length_nil]
    dsimp only [A₁₂] at hA₃₄_odd ⊢
    rw [Nat.even_iff] at heven12 hA₃₄_odd ⊢; omega
  have hQ_C : ∀ z ∈ Q.support, z ∈ C := fun z hz ↦ by
    rcases (Walk.mem_support_append_iff (A₁₂.append E) A₃₄.reverse).mp hz with hz1 | hz2
    · rcases (Walk.mem_support_append_iff A₁₂ E).mp hz1 with h12 | hE
      · exact cycleArc_mem_list G hC h1 h2 h12
      · simp only [E, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hE
        rcases hE with rfl | rfl <;> exact List.getElem_mem _
    · exact cycleArc_mem_list G hC h3 h4 (by simpa using hz2)
  exact hasCycleDivFour_of_thetaEven (fun heq ↦ e13 (hC.getElem_inj h1 h3 heq))
    hP₁.1 hQ_path hpe.1 heP₁ hQ_even hepe
    (fun z hz1 hz2 ↦ hP₁.2.2.2.2.2.2 z hz1 (hQ_C z hz2))
    (fun z hz2 hz3 ↦ hpe.2.2.2.2.2.2 z hz3 (hQ_C z hz2))
    (fun z hz1 hz3 ↦ hdisj_pe_P₁ z hz3 hz1)

/-- Handles Case B chord subcase when the $B_1$-bridge connects $u_1$ and $v_1$ with odd span. -/
lemma caseB_chord_adjSame {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    {a₁ b₁ a₂ b₂ : ℕ} (hord : CyclicOrder4 C.length a₁ b₁ a₂ b₂)
    {P₁ : G.Walk (C[a₁]'hord.1) (C[a₂]'hord.2.2.1)}
    (hP₁ : IsCycleBridge G C P₁) (heP₁ : Even P₁.length)
    (hadj24 : G.Adj (C[b₁]'hord.2.1) (C[b₂]'hord.2.2.2.1))
    (hodd13 : ¬ Even (cycleSpan C a₁ a₂)) (heven24 : Even (cycleSpan C b₁ b₂))
    (hodd12 : ¬ Even (cycleSpan C a₁ b₁))
    {pe : G.Walk (C[a₁]'hord.1) (C[b₁]'hord.2.1)}
    (hpe : IsCycleBridge G C pe) (hepe : Even pe.length)
    (hdisj_pe_P₁ : ∀ z ∈ pe.support, z ∈ P₁.support → z = C[a₁]'hord.1) :
    HasCycleDivFour G := by
  have ⟨e12, e13, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  have h12_odd : ¬ Even (cycleArc G hC a₁ b₁ h1 h2).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h1 h2).not.mpr hodd12
  have h13_odd : ¬ Even (cycleArc G hC a₁ a₂ h1 h3).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h1 h3).not.mpr hodd13
  have h24_even : Even (cycleArc G hC b₁ b₂ h2 h4).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h2 h4).mpr heven24
  have hsum13 := (cycleArc_split G hC h1 h2 h3 (le_of_lt hord.2.2.2.2.2.1)).1
  have hsum24 := (cycleArc_split G hC h2 h3 h4 (le_of_lt hord.rotate.2.2.2.2.2.1)).1
  have hsum14 := (cycleArc_split G hC h1 h3 h4 (le_of_lt hord.2.2.2.2.2.2)).1
  simp only [Walk.length_append] at hsum13 hsum24 hsum14
  have h23_even : Even (cycleArc G hC b₁ a₂ h2 h3).length := by
    rw [Nat.even_iff] at h12_odd h13_odd ⊢; omega
  have h34_even : Even (cycleArc G hC a₂ b₂ h3 h4).length := by
    rw [Nat.even_iff] at h23_even h24_even ⊢; omega
  have h41_odd : ¬ Even (cycleArc G hC b₂ a₁ h4 h1).length := by
    have hsum := cycleArc_length_add_symm G hC h1 h4 e14
    rw [Nat.even_iff] at hCeven h13_odd h34_even ⊢; omega
  let A₂₃ := cycleArc G hC b₁ a₂ h2 h3
  let A₄₁ := cycleArc G hC b₂ a₁ h4 h1
  let Q₁ : G.Walk (C[a₁]'h1) (C[b₁]'h2) := A₄₁.reverse.append (Walk.cons hadj24.symm Walk.nil)
  let Q₂ : G.Walk (C[a₁]'h1) (C[b₁]'h2) := P₁.append A₂₃.reverse
  have hQ₁_path : Q₁.IsPath :=
    isPath_append_of_support_inter (cycleArc_isPath G hC b₂ a₁ h4 h1).reverse
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj24.ne.symm])) fun z hzA hzE ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzE
        rcases hzE with rfl | rfl
        exacts [rfl,
          absurd (by simpa [A₄₁] using hzA) (hord.rotate.rotate.rotate.not_mem_arc_endpoints hC).1]
  have hQ₂_path : Q₂.IsPath := isPath_append_of_support_inter hP₁.1
    (cycleArc_isPath G hC b₁ a₂ h2 h3).reverse fun z hzP hzA ↦ by
      have hzA' : z ∈ A₂₃.support := by simpa using hzA
      rcases hP₁.2.2.2.2.2.2 z hzP (cycleArc_mem_list G hC h2 h3 hzA') with rfl | rfl
      · exact absurd hzA' (hord.rotate.not_mem_arc_endpoints hC).2
      · rfl
  have hQ₁_even : Even Q₁.length := by
    simp only [Q₁, Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil]
    dsimp only [A₄₁] at *; rw [Nat.even_iff] at h41_odd ⊢; omega
  have hQ₂_even : Even Q₂.length := by
    simp only [Q₂, Walk.length_append, Walk.length_reverse]
    dsimp only [A₂₃] at *; rw [Nat.even_iff] at heP₁ h23_even ⊢; omega
  have hQ₁_C : ∀ z ∈ Q₁.support, z ∈ C := fun z hz ↦ by
    rcases (Walk.mem_support_append_iff A₄₁.reverse _).mp hz with h | h
    · exact cycleArc_mem_list G hC h4 h1 (by simpa using h)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with rfl | rfl <;> exact List.getElem_mem _
  have hQ₁_Q₂ : ∀ z ∈ Q₁.support, z ∈ Q₂.support → z = C[a₁]'h1 ∨ z = C[b₁]'h2 :=
    fun z h1' h2' ↦ by
      rcases (Walk.mem_support_append_iff P₁ A₂₃.reverse).mp h2' with hzP | hzA
      · rcases hP₁.2.2.2.2.2.2 z hzP (hQ₁_C z h1') with rfl | rfl
        · exact Or.inl rfl
        · exfalso
          rcases (Walk.mem_support_append_iff A₄₁.reverse _).mp h1' with hz41 | hzE
          · exact (hord.rotate.rotate.rotate.not_mem_arc_endpoints hC).2 (by simpa [A₄₁] using hz41)
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzE
            rcases hzE with heq | heq
            · exact e34 (hC.getElem_inj h3 h4 heq)
            · exact e23 (hC.getElem_inj h2 h3 heq.symm)
      · have hzA' : z ∈ A₂₃.support := by simpa using hzA
        rcases (Walk.mem_support_append_iff A₄₁.reverse _).mp h1' with hz41 | hzE
        · exact (hord.rotate.arc_disjoint_opposite hC hzA' (by simpa [A₄₁] using hz41)).elim
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hzE
          rcases hzE with rfl | rfl
          · exact absurd hzA' (hord.rotate.not_mem_arc_endpoints hC).1
          · exact Or.inr rfl
  have hQ₂_pe : ∀ z ∈ Q₂.support, z ∈ pe.support → z = C[a₁]'h1 ∨ z = C[b₁]'h2 :=
    fun z h2' hpe' ↦ by
      rcases (Walk.mem_support_append_iff P₁ A₂₃.reverse).mp h2' with hzP | hzA
      · exact Or.inl (hdisj_pe_P₁ z hpe' hzP)
      · exact hpe.2.2.2.2.2.2 z hpe' (cycleArc_mem_list G hC h2 h3 (by simpa using hzA))
  exact hasCycleDivFour_of_thetaEven (fun heq ↦ e12 (hC.getElem_inj h1 h2 heq))
    hQ₁_path hQ₂_path hpe.1 hQ₁_even hQ₂_even hepe
    hQ₁_Q₂ hQ₂_pe (fun z hz1 hz3 ↦ hpe.2.2.2.2.2.2 z hz3 (hQ₁_C z hz1))

/-- Handles Case B chord subcase when the $B_1$-bridge connects $u_1$ and $v_2$ with odd span. -/
lemma caseB_chord_adjOpp {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    {a₁ b₁ a₂ b₂ : ℕ} (hord : CyclicOrder4 C.length a₁ b₁ a₂ b₂)
    {P₁ : G.Walk (C[a₁]'hord.1) (C[a₂]'hord.2.2.1)}
    (hP₁ : IsCycleBridge G C P₁) (heP₁ : Even P₁.length)
    (hadj24 : G.Adj (C[b₁]'hord.2.1) (C[b₂]'hord.2.2.2.1))
    (hodd13 : ¬ Even (cycleSpan C a₁ a₂)) (heven24 : Even (cycleSpan C b₁ b₂))
    (hodd14 : ¬ Even (cycleSpan C a₁ b₂))
    {pe : G.Walk (C[a₁]'hord.1) (C[b₂]'hord.2.2.2.1)}
    (hpe : IsCycleBridge G C pe) (hepe : Even pe.length)
    (hdisj_pe_P₁ : ∀ z ∈ pe.support, z ∈ P₁.support → z = C[a₁]'hord.1) :
    HasCycleDivFour G := by
  have ⟨e12, e13, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  have h14_odd : ¬ Even (cycleArc G hC b₂ a₁ h4 h1).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h4 h1).not.mpr
      (by rwa [cycleSpan_comm])
  have h13_odd : ¬ Even (cycleArc G hC a₁ a₂ h1 h3).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h1 h3).not.mpr hodd13
  have h24_even : Even (cycleArc G hC b₁ b₂ h2 h4).length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven h2 h4).mpr heven24
  have hsum13 := (cycleArc_split G hC h1 h2 h3 (le_of_lt hord.2.2.2.2.2.1)).1
  have hsum24 := (cycleArc_split G hC h2 h3 h4 (le_of_lt hord.rotate.2.2.2.2.2.1)).1
  have hsum_full := cycleArc_length_add_symm G hC h1 h4 e14
  have hsum14 := (cycleArc_split G hC h1 h3 h4 (le_of_lt hord.2.2.2.2.2.2)).1
  simp only [Walk.length_append] at hsum13 hsum24 hsum14
  have h34_even : Even (cycleArc G hC a₂ b₂ h3 h4).length := by
    rw [Nat.even_iff] at hCeven h14_odd h13_odd ⊢; omega
  have h12_odd : ¬ Even (cycleArc G hC a₁ b₁ h1 h2).length := by
    rw [Nat.even_iff] at h24_even h34_even h13_odd ⊢; omega
  let A₁₂ := cycleArc G hC a₁ b₁ h1 h2
  let A₃₄ := cycleArc G hC a₂ b₂ h3 h4
  let Q₁ : G.Walk (C[a₁]'h1) (C[b₂]'h4) := P₁.append A₃₄
  let Q₂ : G.Walk (C[a₁]'h1) (C[b₂]'h4) := A₁₂.append (Walk.cons hadj24 Walk.nil)
  have hQ₁_path : Q₁.IsPath :=
    isPath_append_of_support_inter hP₁.1 (cycleArc_isPath G hC a₂ b₂ h3 h4)
      fun z hzP hzA ↦ by
        rcases hP₁.2.2.2.2.2.2 z hzP (cycleArc_mem_list G hC h3 h4 hzA) with rfl | rfl
        · exact absurd hzA (hord.rotate.rotate.not_mem_arc_endpoints hC).1
        · rfl
  have hQ₂_path : Q₂.IsPath :=
    isPath_append_of_support_inter (cycleArc_isPath G hC a₁ b₁ h1 h2)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj24.ne])) fun z hzA hzE ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzE
        rcases hzE with rfl | rfl
        exacts [rfl, absurd hzA (hord.not_mem_arc_endpoints hC).2]
  have hQ₁_even : Even Q₁.length := by
    simp only [Q₁, Walk.length_append]
    dsimp only [A₃₄] at *; rw [Nat.even_iff] at heP₁ h34_even ⊢; omega
  have hQ₂_even : Even Q₂.length := by
    simp only [Q₂, Walk.length_append, Walk.length_cons, Walk.length_nil]
    dsimp only [A₁₂] at *; rw [Nat.even_iff] at h12_odd ⊢; omega
  have hQ₂_C : ∀ z ∈ Q₂.support, z ∈ C := fun z hz ↦ by
    rcases (Walk.mem_support_append_iff A₁₂ _).mp hz with h | h
    · exact cycleArc_mem_list G hC h1 h2 h
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with rfl | rfl <;> exact List.getElem_mem _
  have hQ₁_Q₂ : ∀ z ∈ Q₁.support, z ∈ Q₂.support → z = C[a₁]'h1 ∨ z = C[b₂]'h4 :=
    fun z h1' h2' ↦ by
      rcases (Walk.mem_support_append_iff P₁ A₃₄).mp h1' with hzP | hzA
      · rcases hP₁.2.2.2.2.2.2 z hzP (hQ₂_C z h2') with rfl | rfl
        · exact Or.inl rfl
        · exfalso
          rcases (Walk.mem_support_append_iff A₁₂ _).mp h2' with hz12 | hzE
          · exact (hord.not_mem_arc_endpoints hC).1 hz12
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzE
            rcases hzE with heq | heq
            · exact e23 (hC.getElem_inj h2 h3 heq.symm)
            · exact e34 (hC.getElem_inj h3 h4 heq)
      · rcases (Walk.mem_support_append_iff A₁₂ _).mp h2' with hz12 | hzE
        · exact (hord.arc_disjoint_opposite hC hz12 hzA).elim
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hzE
          rcases hzE with rfl | rfl
          · exact absurd hzA (hord.rotate.rotate.not_mem_arc_endpoints hC).2
          · exact Or.inr rfl
  have hQ₁_pe : ∀ z ∈ Q₁.support, z ∈ pe.support → z = C[a₁]'h1 ∨ z = C[b₂]'h4 :=
    fun z h1' hpe' ↦ by
      rcases (Walk.mem_support_append_iff P₁ A₃₄).mp h1' with hzP | hzA
      · exact Or.inl (hdisj_pe_P₁ z hpe' hzP)
      · exact hpe.2.2.2.2.2.2 z hpe' (cycleArc_mem_list G hC h3 h4 hzA)
  exact hasCycleDivFour_of_thetaEven (fun heq ↦ e14 (hC.getElem_inj h1 h4 heq))
    hQ₁_path hQ₂_path hpe.1 hQ₁_even hQ₂_even hepe
    hQ₁_Q₂ (fun z hz2 hz3 ↦ hpe.2.2.2.2.2.2 z hz3 (hQ₂_C z hz2)) hQ₁_pe

end CaseBChord

end Papers.arxiv_2312_09999
