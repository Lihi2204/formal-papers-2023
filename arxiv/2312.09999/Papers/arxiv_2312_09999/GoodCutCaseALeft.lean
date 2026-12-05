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
import Papers.arxiv_2312_09999.NoGoodCutPaths

/-!
# Claim 5 Subclaim 5.1 Case A Span-1 Reduction (`|C[u₁, u₂]| ≥ 3`)

Formalizes the span-1 (`x u₁` / `y u₃` edge of `C`) elimination step inside Case A of Subclaim
5.1 from Section 3 of Győri–Li–Salia–Tompkins–Varga–Zhu
(`arXiv:2312.09999v1`): when `C[i₃, i₁]` is an edge of $C$ and $|C[i₁, i₂]| \ge 3$, a degree-2
neighbor-parity edge leaving the path $L_0 = C[i_1, i_3 - 1]$ forces a $B_1$-avoiding even cycle
strictly containing $C$ or avoiding a neighbor of $B_1$.

## Main declarations

* `caseA_step6_left`: eliminates the `|C[i₃, i₁]| = 1` and `3 ≤ |C[i₁, i₂]|` subcase of Case A.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, line 430
  (`\label{ClOneComponent}`, Case A).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

section CaseALeft

lemma getVert_append_left {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) {t : ℕ} (ht : t ≤ p.length) :
    (p.append q).getVert t = p.getVert t := by
  induction p generalizing t with
  | nil =>
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    simp
  | cons _ _ ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih _ (by simpa using ht)

lemma getVert_append_right {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (t : ℕ) :
    (p.append q).getVert (p.length + t) = q.getVert t := by
  induction p with
  | nil => simp
  | cons _ _ ih => simpa [Nat.succ_add] using ih q

private lemma mem_edges_getVert_succ {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {t : ℕ} (ht : t < p.length) :
    s(p.getVert t, p.getVert (t + 1)) ∈ p.edges := by
  induction p generalizing t with
  | nil => simp at ht
  | cons _ _ ih =>
    cases t with
    | zero => simp
    | succ t => exact List.mem_cons_of_mem _ (ih (by simpa using ht))

/-- Eliminates the span-1 subcase of Subclaim 5.1 Case A when `C[i₃, i₁]` has length `1` and
`C[i₁, i₂]` has length at least `3`. -/
theorem caseA_step6_left {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C₀ : List V} {B₁ : (G.induce {v : V | v ∈ C₀}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C₀} B₁)
    (hC₀G1 : ∀ v ∈ C₀, v ∈ compVerts G {x, y} D ∪ {x, y})
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C₀} B₁).ncard)
    {C : List V} (hC : IsCycleList G C) (hCmem : ∀ v : V, v ∈ C ↔ v ∈ C₀)
    {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length) (hi₃ : i₃ < C.length)
    (h12_pos : 0 < (i₂ + C.length - i₁) % C.length)
    (h123 : (i₂ + C.length - i₁) % C.length < (i₃ + C.length - i₁) % C.length)
    {D₁ : (G.induce {v : V | v ∈ C₀}ᶜ).ConnectedComponent} (hD₁B₁ : D₁ ≠ B₁)
    {z : V} (hzD₁ : z ∈ compVerts G {v : V | v ∈ C₀} D₁)
    {π₁ : G.Walk z (C[i₁]'hi₁)} {π₂ : G.Walk z (C[i₂]'hi₂)} {π₃ : G.Walk z (C[i₃]'hi₃)}
    (hp₁ : π₁.IsPath) (hp₂ : π₂.IsPath) (hp₃ : π₃.IsPath)
    (h1len : 1 ≤ π₁.length) (h2len : 1 ≤ π₂.length)
    (h1D₁ : ∀ w ∈ π₁.support, w ∈ compVerts G {v : V | v ∈ C₀} D₁ ∨ w = C[i₁]'hi₁)
    (h2D₁ : ∀ w ∈ π₂.support, w ∈ compVerts G {v : V | v ∈ C₀} D₁ ∨ w = C[i₂]'hi₂)
    (h3D₁ : ∀ w ∈ π₃.support, w ∈ compVerts G {v : V | v ∈ C₀} D₁ ∨ w = C[i₃]'hi₃)
    (ht12 : ∀ w ∈ π₁.support, w ∈ π₂.support → w = z)
    (ht13 : ∀ w ∈ π₁.support, w ∈ π₃.support → w = z)
    (ht23 : ∀ w ∈ π₂.support, w ∈ π₃.support → w = z)
    (hN_sub : ∀ w ∈ compNeighbors G {v : V | v ∈ C₀} B₁, w = C[i₁]'hi₁ ∨ w = C[i₃]'hi₃)
    (hu₁N : C[i₁]'hi₁ ∈ compNeighbors G {v : V | v ∈ C₀} B₁)
    (hu₃N : C[i₃]'hi₃ ∈ compNeighbors G {v : V | v ∈ C₀} B₁)
    (hA31_1 : (cycleArc G hC i₃ i₁ hi₃ hi₁).length = 1)
    (hA12_3 : 3 ≤ (cycleArc G hC i₁ i₂ hi₁ hi₂).length) : False := by
  classical
  have hne12 : i₁ ≠ i₂ := fun h ↦ by subst h; rw [cyclicDist_self] at h12_pos; omega
  have hne13 : i₁ ≠ i₃ := fun h ↦ by subst h; rw [cyclicDist_self] at h123; omega
  have hne23 : i₂ ≠ i₃ := fun h ↦ by subst h; omega
  have hu12 : C[i₁]'hi₁ ≠ C[i₂]'hi₂ := fun h ↦ hne12 (hC.getElem_inj hi₁ hi₂ h)
  have hu13 : C[i₁]'hi₁ ≠ C[i₃]'hi₃ := fun h ↦ hne13 (hC.getElem_inj hi₁ hi₃ h)
  have hu23 : C[i₂]'hi₂ ≠ C[i₃]'hi₃ := fun h ↦ hne23 (hC.getElem_inj hi₂ hi₃ h)
  have hD₁_D := compVerts_subset_D_of_ne_B1 hG hcut hBD hBsubB₁ hD₁B₁
  have hD₁_nB1 : ∀ w, w ∈ compVerts G {v : V | v ∈ C₀} D₁ →
      w ∉ compVerts G {v : V | v ∈ C₀} B₁ := fun w hw hB ↦
    Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁B₁) hw hB
  have h1C : ∀ w ∈ π₁.support, w ∈ C → w = C[i₁]'hi₁ := fun w hw hC' ↦
    (h1D₁ w hw).resolve_left fun h ↦ h.1 ((hCmem w).mp hC')
  have h2C : ∀ w ∈ π₂.support, w ∈ C → w = C[i₂]'hi₂ := fun w hw hC' ↦
    (h2D₁ w hw).resolve_left fun h ↦ h.1 ((hCmem w).mp hC')
  have h3C : ∀ w ∈ π₃.support, w ∈ C → w = C[i₃]'hi₃ := fun w hw hC' ↦
    (h3D₁ w hw).resolve_left fun h ↦ h.1 ((hCmem w).mp hC')
  have h1_nB1 : ∀ w ∈ π₁.support, w ∉ compVerts G {v : V | v ∈ C₀} B₁ := fun w hw hB ↦
    (h1D₁ w hw).elim (fun h ↦ hD₁_nB1 w h hB)
      fun h ↦ hB.1 ((hCmem w).mp (h ▸ List.getElem_mem hi₁))
  have h2_nB1 : ∀ w ∈ π₂.support, w ∉ compVerts G {v : V | v ∈ C₀} B₁ := fun w hw hB ↦
    (h2D₁ w hw).elim (fun h ↦ hD₁_nB1 w h hB)
      fun h ↦ hB.1 ((hCmem w).mp (h ▸ List.getElem_mem hi₂))
  have h3_nB1 : ∀ w ∈ π₃.support, w ∉ compVerts G {v : V | v ∈ C₀} B₁ := fun w hw hB ↦
    (h3D₁ w hw).elim (fun h ↦ hD₁_nB1 w h hB)
      fun h ↦ hB.1 ((hCmem w).mp (h ▸ List.getElem_mem hi₃))
  have h1G1 : ∀ w ∈ π₁.support, w ∈ compVerts G {x, y} D ∪ {x, y} := fun w hw ↦
    (h1D₁ w hw).elim (fun h ↦ Or.inl (hD₁_D h))
      (fun h ↦ hC₀G1 w ((hCmem w).mp (h ▸ List.getElem_mem hi₁)))
  have h2G1 : ∀ w ∈ π₂.support, w ∈ compVerts G {x, y} D ∪ {x, y} := fun w hw ↦
    (h2D₁ w hw).elim (fun h ↦ Or.inl (hD₁_D h))
      (fun h ↦ hC₀G1 w ((hCmem w).mp (h ▸ List.getElem_mem hi₂)))
  have h3G1 : ∀ w ∈ π₃.support, w ∈ compVerts G {x, y} D ∪ {x, y} := fun w hw ↦
    (h3D₁ w hw).elim (fun h ↦ Or.inl (hD₁_D h))
      (fun h ↦ hC₀G1 w ((hCmem w).mp (h ▸ List.getElem_mem hi₃)))
  let A₁₂ := cycleArc G hC i₁ i₂ hi₁ hi₂
  let A₂₃ := cycleArc G hC i₂ i₃ hi₂ hi₃
  let A₁₃ := cycleArc G hC i₁ i₃ hi₁ hi₃
  have hA₁₂_path := cycleArc_isPath G hC i₁ i₂ hi₁ hi₂
  have hA₂₃_path := cycleArc_isPath G hC i₂ i₃ hi₂ hi₃
  have hA₂₃_pos : 1 ≤ A₂₃.length := by
    rw [cycleArc_length]; exact cyclicDist_pos_of_ne hi₂ hi₃ hne23
  have hsplit := cycleArc_split G hC hi₁ hi₂ hi₃ (le_of_lt h123)
  have hu3_not12 : C[i₃]'hi₃ ∉ A₁₂.support := fun hm ↦ by
    obtain ⟨k, hk, heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₁ hi₂ _).mp hm
    obtain rfl : i₃ = k := hC.getElem_inj hi₃ hk heq; omega
  have hu1_not23 : C[i₁]'hi₁ ∉ A₂₃.support := fun hm ↦ by
    obtain ⟨k, hk, heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₂ hi₃ _).mp hm
    obtain rfl : i₁ = k := hC.getElem_inj hi₁ hk heq
    have := (cyclicDist_shift hi₁ hi₂ hi₃ h12_pos h123).1.2; omega
  let A₂₃' := walkTake A₂₃ (A₂₃.length - 1)
  have hA₂₃'_path : A₂₃'.IsPath := walkTake_isPath hA₂₃_path _
  have hu3_not23' : C[i₃]'hi₃ ∉ A₂₃'.support := fun hm ↦ by
    rw [mem_support_walkTake_iff A₂₃ (Nat.sub_le _ _)] at hm
    obtain ⟨t, ht, heq⟩ := hm
    have heq' : A₂₃.getVert t = A₂₃.getVert A₂₃.length := by rwa [Walk.getVert_length]
    have := (getVert_eq_iff_of_isPath hA₂₃_path (ht.trans (Nat.sub_le _ _)) le_rfl).mp heq'
    dsimp [A₂₃] at ht hA₂₃_pos; omega
  let L₀ : G.Walk (C[i₁]'hi₁) (A₂₃.getVert (A₂₃.length - 1)) := A₁₂.append A₂₃'
  have hL₀_path : L₀.IsPath := isPath_append_of_support_inter hA₁₂_path hA₂₃'_path
    fun w hw1 hw2 ↦ hsplit.2.2 w hw1 (walkTake_support_subset A₂₃ _ hw2)
  have hL₀_edges : ∀ e ∈ L₀.edges, e ∈ cycleEdgeSet C := fun e he ↦ by
    rw [Walk.edges_append, List.mem_append] at he
    rcases he with h1 | h2
    · exact cycleArc_edges_subset G hC hi₁ hi₂ h1
    · have h2' : e ∈ A₂₃.edges := by
        rw [← walkTake_append_walkDrop A₂₃ (A₂₃.length - 1), Walk.edges_append, List.mem_append]
        exact Or.inl h2
      exact cycleArc_edges_subset G hC hi₂ hi₃ h2'
  have hL₀_in_C : ∀ w ∈ L₀.support, w ∈ C := fun w hw ↦ by
    rcases (Walk.mem_support_append_iff A₁₂ A₂₃').mp hw with h1 | h2
    · exact cycleArc_mem_list G hC hi₁ hi₂ h1
    · exact cycleArc_mem_list G hC hi₂ hi₃ (walkTake_support_subset A₂₃ _ h2)
  have hL₀_u1 : L₀.getVert 0 = C[i₁]'hi₁ := by simp [Walk.getVert_zero]
  have hL₀_u2 : L₀.getVert A₁₂.length = C[i₂]'hi₂ := by
    rw [getVert_append_left A₁₂ A₂₃' le_rfl, Walk.getVert_length]
  have hL₀_not_u3 : C[i₃]'hi₃ ∉ L₀.support := fun hm ↦ by
    rcases (Walk.mem_support_append_iff A₁₂ A₂₃').mp hm with h1 | h2
    · exact hu3_not12 h1
    · exact hu3_not23' h2
  have hL₀_len : A₁₂.length ≤ L₀.length := by simp [L₀, Walk.length_append]
  have hC_sub_L₀ : ∀ w ∈ C, w ≠ C[i₃]'hi₃ → w ∈ L₀.support := fun w hw hne3 ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    have hsum := cyclicDist_add_symm hi₁ hi₃ hne13
    have hd_le : (k + C.length - i₁) % C.length ≤ (i₃ + C.length - i₁) % C.length := by
      have hA31' : (i₁ + C.length - i₃) % C.length = 1 := by
        simpa [cycleArc_length] using hA31_1
      have hltC : (k + C.length - i₁) % C.length < C.length := Nat.mod_lt _ (by omega)
      omega
    have hmem13 : C[k]'hk ∈ A₁₃.support :=
      (cycleArc_mem_support_iff G hC hi₁ hi₃ _).mpr ⟨k, hk, rfl, hd_le⟩
    rcases (Walk.mem_support_append_iff A₁₂ A₂₃).mp ((hsplit.2.1 _).mpr hmem13) with h1 | h2
    · exact (Walk.mem_support_append_iff A₁₂ A₂₃').mpr (Or.inl h1)
    · rw [Walk.mem_support_iff_exists_getVert] at h2
      obtain ⟨t, ht_eq, ht_le⟩ := h2
      have ht_lt : t < A₂₃.length := by
        by_contra hge
        have hteq : t = A₂₃.length := by omega
        subst hteq; rw [Walk.getVert_length] at ht_eq; exact hne3 ht_eq.symm
      exact (Walk.mem_support_append_iff A₁₂ A₂₃').mpr
        (Or.inr ((mem_support_walkTake_iff A₂₃ (Nat.sub_le _ _)).mpr ⟨t, by omega, ht_eq⟩))
  have h1_lt : 1 < A₁₂.length := by dsimp [A₁₂]; omega
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := List.mem_iff_getElem.mp
    (cycleArc_mem_list G hC hi₁ hi₂ (Walk.getVert_mem_support A₁₂ 1))
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := List.mem_iff_getElem.mp
    (cycleArc_mem_list G hC hi₁ hi₂ (Walk.getVert_mem_support A₁₂ 2))
  have hadj12 : G.Adj (C[k₁]'hk₁) (C[k₂]'hk₂) := by
    rw [hk₁_eq, hk₂_eq]; exact A₁₂.adj_getVert_succ h1_lt
  obtain ⟨k, hk, hkk, v, hadjv, hnot_edge⟩ :=
    degree_ne_two_edge_outside_cycle hG hC hk₁ hk₂ hadj12
  let j : ℕ := if k = k₁ then 1 else 2
  have hj_lt : j < A₁₂.length := by dsimp [A₁₂, j]; split_ifs <;> omega
  have hj_pos : 0 < j := by dsimp [j]; split_ifs <;> omega
  have hj_eq : C[k]'hk = L₀.getVert j := by
    rw [getVert_append_left A₁₂ A₂₃' (by omega)]
    rcases hkk with rfl | rfl
    · simp [j, hk₁_eq]
    · dsimp [j]; split_ifs with h
      · exact (show C[k]'hk = C[k₁]'hk₁ from by simp [h]).trans hk₁_eq
      · exact hk₂_eq
  let w := L₀.getVert j
  have hw_C : w ∈ C := hL₀_in_C w (Walk.getVert_mem_support L₀ j)
  have hw_ne_u1 : w ≠ C[i₁]'hi₁ := fun h ↦ by
    have h0 : L₀.getVert j = L₀.getVert 0 := h.trans hL₀_u1.symm
    have := (getVert_eq_iff_of_isPath hL₀_path (by omega) (by omega)).mp h0; omega
  have hw_ne_u2 : w ≠ C[i₂]'hi₂ := fun h ↦ by
    have h0 : L₀.getVert j = L₀.getVert A₁₂.length := h.trans hL₀_u2.symm
    have := (getVert_eq_iff_of_isPath hL₀_path (by omega) hL₀_len).mp h0; omega
  have hw_ne_u3 : w ≠ C[i₃]'hi₃ := fun h ↦ hL₀_not_u3 (by
    have hwL₀ : w ∈ L₀.support := Walk.getVert_mem_support L₀ j
    rwa [h] at hwL₀)
  have hadjw : G.Adj w v := by dsimp [w]; rw [← hj_eq]; exact hadjv
  have hnot_e : s(w, v) ∉ cycleEdgeSet C := by dsimp [w]; rw [← hj_eq]; exact hnot_edge
  let P₁₂ : G.Walk (L₀.getVert 0) (L₀.getVert A₁₂.length) :=
    (π₁.reverse.append π₂).copy hL₀_u1.symm hL₀_u2.symm
  have hP₁₂_path : P₁₂.IsPath := by
    rw [Walk.isPath_copy]
    exact isPath_append_of_support_inter hp₁.reverse hp₂ fun s hs1 hs2 ↦
      ht12 s (by simpa using hs1) hs2
  have hP₁₂_len : 2 ≤ P₁₂.length := by simp [P₁₂, Walk.length_append]; omega
  have hP₁₂_supp : ∀ s ∈ P₁₂.support, s ∈ π₁.support ∨ s ∈ π₂.support := fun s hs ↦ by
    rw [Walk.support_copy, Walk.mem_support_append_iff] at hs
    exact hs.imp (by simpa using ·) id
  have hP₁₂_L₀ : ∀ s ∈ P₁₂.support, s ∈ L₀.support →
      s = L₀.getVert 0 ∨ s = L₀.getVert A₁₂.length := fun s hsP hsL ↦ by
    have hsC := hL₀_in_C s hsL
    rcases hP₁₂_supp s hsP with h1 | h2
    · exact Or.inl ((h1C s h1 hsC).trans hL₀_u1.symm)
    · exact Or.inr ((h2C s h2 hsC).trans hL₀_u2.symm)
  have hbridge_u3 : ∀ (Q : G.Walk w (C[i₃]'hi₃)), Q.IsPath →
      (∀ s ∈ Q.support, s ∈ compVerts G {x, y} D ∪ {x, y}) →
      (∀ s ∈ Q.support, s ∉ compVerts G {v : V | v ∈ C₀} B₁) →
      (∀ s ∈ Q.support, s ∈ C → s = w ∨ s = C[i₃]'hi₃) →
      (∀ s ∈ Q.support, s ∉ π₂.support) → (∀ s ∈ Q.support, s ∈ π₃.support → s = C[i₃]'hi₃) →
      False := fun Q hQ hQG1 hQ_nB1 hQC hQ_np2 hQ_p3 ↦ by
    let p₂ : G.Walk (C[i₂]'hi₂) (C[i₃]'hi₃) := π₂.reverse.append π₃
    have hwA_eq : A₁₂.getVert j = w := (getVert_append_left A₁₂ A₂₃' (by omega)).symm
    have hwA12 : w ∈ A₁₂.support := hwA_eq ▸ Walk.getVert_mem_support A₁₂ j
    let wA : G.Walk w (C[i₂]'hi₂) := (walkDrop A₁₂ j).copy hwA_eq rfl
    let p₃ : G.Walk (C[i₂]'hi₂) (C[i₃]'hi₃) := wA.reverse.append Q
    have hp₂ : p₂.IsPath := isPath_append_of_support_inter hp₂.reverse hp₃
      fun s hs2 hs3 ↦ ht23 s (by simpa using hs2) hs3
    have hwA_sub : ∀ s ∈ wA.support, s ∈ A₁₂.support := fun s hs ↦
      walkDrop_support_subset A₁₂ j (by simpa [wA] using hs)
    have hwA_path : wA.IsPath := (Walk.isPath_copy ..).mpr (walkDrop_isPath hA₁₂_path j)
    have hp₃ : p₃.IsPath := isPath_append_of_support_inter hwA_path.reverse hQ fun s hs1 hsQ ↦ by
      have hsA := hwA_sub s (by simpa using hs1)
      rcases hQC s hsQ (cycleArc_mem_list G hC hi₁ hi₂ hsA) with rfl | rfl
      · rfl
      · exact (hu3_not12 hsA).elim
    have h12 : ∀ s ∈ A₂₃.support, s ∈ p₂.support → s = C[i₂]'hi₂ ∨ s = C[i₃]'hi₃ :=
      fun s hs1 hs2 ↦ by
        have hsC := cycleArc_mem_list G hC hi₂ hi₃ hs1
        rcases (Walk.mem_support_append_iff π₂.reverse π₃).mp hs2 with h2 | h3
        · exact Or.inl (h2C s (by simpa using h2) hsC)
        · exact Or.inr (h3C s h3 hsC)
    have h23 : ∀ s ∈ p₂.support, s ∈ p₃.support → s = C[i₂]'hi₂ ∨ s = C[i₃]'hi₃ :=
      fun s hs2 hs3 ↦ by
        rcases (Walk.mem_support_append_iff _ Q).mp hs3 with hA | hQ'
        · have hsA := hwA_sub s (by simpa using hA)
          have hsC := cycleArc_mem_list G hC hi₁ hi₂ hsA
          rcases (Walk.mem_support_append_iff π₂.reverse π₃).mp hs2 with h2 | h3
          · exact Or.inl (h2C s (by simpa using h2) hsC)
          · exact absurd (h3C s h3 hsC ▸ hsA) hu3_not12
        · rcases (Walk.mem_support_append_iff π₂.reverse π₃).mp hs2 with h2 | h3
          · exact (hQ_np2 s hQ' (by simpa using h2)).elim
          · exact Or.inr (hQ_p3 s hQ' h3)
    have h13 : ∀ s ∈ A₂₃.support, s ∈ p₃.support → s = C[i₂]'hi₂ ∨ s = C[i₃]'hi₃ :=
      fun s hs1 hs3 ↦ by
        rcases (Walk.mem_support_append_iff _ Q).mp hs3 with hA | hQ'
        · exact Or.inl (hsplit.2.2 s (hwA_sub s (by simpa using hA)) hs1)
        · rcases hQC s hQ' (cycleArc_mem_list G hC hi₂ hi₃ hs1) with rfl | rfl
          · exact absurd (hsplit.2.2 w hwA12 hs1) hw_ne_u2
          · exact Or.inr rfl
    have hz_p2 : z ∈ p₂.support :=
      (Walk.mem_support_append_iff π₂.reverse π₃).mpr (Or.inl (by simp))
    have hz_np1 : z ∉ A₂₃.support := fun h ↦
      hzD₁.1 ((hCmem z).mp (cycleArc_mem_list G hC hi₂ hi₃ h))
    have hz_np3 : z ∉ p₃.support := fun h ↦ by
      rcases (Walk.mem_support_append_iff _ Q).mp h with hA | hQ'
      · exact hzD₁.1 ((hCmem z).mp (cycleArc_mem_list G hC hi₁ hi₂ (hwA_sub z (by simpa using hA))))
      · exact hQ_np2 z hQ' (Walk.start_mem_support π₂)
    have hw_p3 : w ∈ p₃.support :=
      (Walk.mem_support_append_iff _ Q).mpr (Or.inr (Walk.start_mem_support Q))
    have hw_np1 : w ∉ A₂₃.support := fun h ↦ hw_ne_u2 (hsplit.2.2 w hwA12 h)
    obtain ⟨c, hc, hce, hcs⟩ := exists_even_isCycle_of_theta hu23 hA₂₃_path hp₂ hp₃
      (fun h ↦ hz_np1 (by dsimp [A₂₃] at h ⊢; rw [h]; exact hz_p2))
      (fun h ↦ hz_np3 (by rw [← h]; exact hz_p2))
      (fun h ↦ hw_np1 (by dsimp [A₂₃] at h ⊢; rw [h]; exact hw_p3)) h12 h23 h13
    refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) hu₁N fun hmem ↦ ?_
    · rcases hcs s hs with h1 | h2 | h3
      · exact hC₀G1 s ((hCmem s).mp (cycleArc_mem_list G hC hi₂ hi₃ h1))
      · rcases (Walk.mem_support_append_iff π₂.reverse π₃).mp h2 with h2' | h3'
        · exact h2G1 s (by simpa using h2')
        · exact h3G1 s h3'
      · rcases (Walk.mem_support_append_iff _ Q).mp h3 with hA | hQ'
        · exact hC₀G1 s ((hCmem s).mp
            (cycleArc_mem_list G hC hi₁ hi₂ (hwA_sub s (by simpa using hA))))
        · exact hQG1 s hQ'
    · rcases hcs s hs with h1 | h2 | h3
      · exact fun hB ↦ hB.1 ((hCmem s).mp (cycleArc_mem_list G hC hi₂ hi₃ h1))
      · rcases (Walk.mem_support_append_iff π₂.reverse π₃).mp h2 with h2' | h3'
        · exact h2_nB1 s (by simpa using h2')
        · exact h3_nB1 s h3'
      · rcases (Walk.mem_support_append_iff _ Q).mp h3 with hA | hQ'
        · exact fun hB ↦ hB.1 ((hCmem s).mp
            (cycleArc_mem_list G hC hi₁ hi₂ (hwA_sub s (by simpa using hA))))
        · exact hQ_nB1 s hQ'
    · rcases hcs _ hmem with h1 | h2 | h3
      · exact hu1_not23 h1
      · rcases (Walk.mem_support_append_iff π₂.reverse π₃).mp h2 with h2' | h3'
        · exact hu12 (h2C _ (by simpa using h2') (List.getElem_mem hi₁))
        · exact hu13 (h3C _ h3' (List.getElem_mem hi₁))
      · rcases (Walk.mem_support_append_iff _ Q).mp h3 with hA | hQ'
        · dsimp only [wA] at hA
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy,
            mem_support_walkDrop_iff A₁₂ (by omega)] at hA
          obtain ⟨t, hjt, ht_le, heq⟩ := hA
          have : A₁₂.getVert t = A₁₂.getVert 0 := heq.trans (Walk.getVert_zero A₁₂).symm
          have := (getVert_eq_iff_of_isPath hA₁₂_path ht_le (by omega)).mp this; omega
        · rcases hQC _ hQ' (List.getElem_mem hi₁) with h | h
          · exact hw_ne_u1 h.symm
          · exact hu13 h
  have hclose_u3 : ∀ {v₀ : V} (c : G.Walk v₀ v₀), c.IsCycle → Even c.length →
      (∀ s ∈ c.support, s ∈ L₀.support ∨ s ∈ π₁.support ∨ s ∈ π₂.support ∨
        (s ∈ compVerts G {x, y} D ∪ {x, y} ∧ s ∉ compVerts G {v : V | v ∈ C₀} B₁ ∧
          s ≠ C[i₃]'hi₃)) → False := fun c hc hce hcs ↦
    not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
      (fun s hs ↦ by
        rcases hcs s hs with h | h | h | h
        exacts [hC₀G1 s ((hCmem s).mp (hL₀_in_C s h)), h1G1 s h, h2G1 s h, h.1])
      (fun s hs hB ↦ by
        rcases hcs s hs with h | h | h | h
        · exact hB.1 ((hCmem s).mp (hL₀_in_C s h))
        · exact h1_nB1 s h hB
        · exact h2_nB1 s h hB
        · exact h.2.1 hB)
      hu₃N fun hmem ↦ by
        rcases hcs _ hmem with h | h | h | h
        · exact hL₀_not_u3 h
        · exact hu13.symm (h1C _ h (List.getElem_mem hi₃))
        · exact hu23.symm (h2C _ h (List.getElem_mem hi₃))
        · exact h.2.2 rfl
  have hbridge_L₀ : ∀ {iv : ℕ}, iv ≤ L₀.length → iv ≠ j →
      ∀ (Q : G.Walk (L₀.getVert (min j iv)) (L₀.getVert (max j iv))), Q.IsPath →
      (2 ≤ Q.length ∨ min j iv + 1 < max j iv) →
      (∀ s ∈ Q.support, s ∈ L₀.support →
        s = L₀.getVert (min j iv) ∨ s = L₀.getVert (max j iv)) →
      (∀ s ∈ Q.support, s ∈ P₁₂.support →
        (s = L₀.getVert 0 ∨ s = L₀.getVert A₁₂.length) ∧
        (s = L₀.getVert (min j iv) ∨ s = L₀.getVert (max j iv))) →
      (∀ s ∈ Q.support, s ∈ compVerts G {x, y} D ∪ {x, y} ∧
        s ∉ compVerts G {v : V | v ∈ C₀} B₁ ∧ s ≠ C[i₃]'hi₃) → False := by
    intro iv hiv hneq Q hQ hQlen hQL₀ hQP hQG1
    have hlt_m : min j iv < max j iv := by omega
    have hmax_le : max j iv ≤ L₀.length := by omega
    have hne_ends : ¬ (0 = min j iv ∧ A₁₂.length = max j iv) := fun ⟨h1, h2⟩ ↦ by omega
    obtain ⟨v₀, c, hc, hce, hcs⟩ := exists_even_isCycle_of_path_two_chords hL₀_path
      (by omega : 0 < A₁₂.length) hL₀_len hlt_m hmax_le (by omega) (by omega) hne_ends
      hP₁₂_path hQ hP₁₂_L₀ hQL₀ (fun s hsP hsQ ↦ hQP s hsQ hsP) (Or.inl hP₁₂_len) hQlen
    refine hclose_u3 c hc hce fun s hs ↦ ?_
    rcases hcs s hs with hL | hP | hQ'
    · exact Or.inl hL
    · rcases hP₁₂_supp s hP with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (hQG1 s hQ')))
  have hv_nB1 : v ∉ compVerts G {s : V | s ∈ C₀} B₁ := fun hvB1 ↦ by
    rcases hN_sub w ⟨(hCmem w).mp hw_C, v, hvB1, hadjw.symm⟩ with h | h
    exacts [hw_ne_u1 h, hw_ne_u3 h]
  by_cases hv3 : v = C[i₃]'hi₃
  · subst hv3
    refine hbridge_u3 (Walk.cons hadjw Walk.nil) (Walk.IsPath.mk' (by simp [hadjw.ne]))
      (fun s hs ↦ ?_) (fun s hs hB ↦ ?_) (fun s hs _ ↦ by simpa using hs)
      (fun s hs1 hs2 ↦ ?_) (fun s hs1 hs3 ↦ ?_)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hs
      rcases hs with rfl | rfl
      · exact hC₀G1 w ((hCmem w).mp hw_C)
      · exact hC₀G1 _ ((hCmem _).mp (List.getElem_mem hi₃))
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hs
      rcases hs with rfl | rfl
      · exact hB.1 ((hCmem w).mp hw_C)
      · exact hB.1 ((hCmem _).mp (List.getElem_mem hi₃))
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hs1
      rcases hs1 with rfl | rfl
      · exact hw_ne_u2 (h2C w hs2 hw_C)
      · exact hu23.symm (h2C _ hs2 (List.getElem_mem hi₃))
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hs1
      rcases hs1 with rfl | rfl
      · exact (hw_ne_u3 (h3C w hs3 hw_C)).elim
      · rfl
  by_cases hvC : v ∈ C
  · obtain ⟨iv, hveq, hiv⟩ := Walk.mem_support_iff_exists_getVert.mp (hC_sub_L₀ v hvC hv3)
    have hneq : iv ≠ j := fun heq ↦ hadjw.ne (by rw [← hveq, heq])
    have hedge : ∀ (hadj' : G.Adj (L₀.getVert (min j iv)) (L₀.getVert (max j iv))),
        s(L₀.getVert (min j iv), L₀.getVert (max j iv)) ∉ cycleEdgeSet C → False := by
      intro hadj' hne_e
      refine hbridge_L₀ hiv hneq (Walk.cons hadj' Walk.nil)
        (Walk.IsPath.mk' (by simp [hadj'.ne])) ?_ (fun s hs _ ↦ by simpa using hs)
        (fun s hs hsP ↦ ?_) (fun s hs ↦ ?_)
      · refine Or.inr (lt_of_le_of_ne (by omega) fun hsucc ↦ hne_e ?_)
        exact hL₀_edges _ (hsucc ▸ mem_edges_getVert_succ L₀ (by omega))
      · have hsL : s ∈ L₀.support := by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
            at hs
          rcases hs with rfl | rfl <;> exact Walk.getVert_mem_support L₀ _
        exact ⟨hP₁₂_L₀ s hsP hsL, by simpa using hs⟩
      · have hsL : s ∈ L₀.support := by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
            at hs
          rcases hs with rfl | rfl <;> exact Walk.getVert_mem_support L₀ _
        have hsC := hL₀_in_C s hsL
        exact ⟨hC₀G1 s ((hCmem s).mp hsC), fun hB ↦ hB.1 ((hCmem s).mp hsC),
          fun h ↦ hL₀_not_u3 (h ▸ hsL)⟩
    rcases lt_or_gt_of_ne hneq with hij | hij
    · have hmin : min j iv = iv := min_eq_right (le_of_lt hij)
      have hmax : max j iv = j := max_eq_left (le_of_lt hij)
      have hedge' := hedge
      rw [hmin, hmax] at hedge'
      exact hedge' (hveq.symm ▸ hadjw.symm) (by rw [hveq, Sym2.eq_swap]; exact hnot_e)
    · have hmin : min j iv = j := min_eq_left (le_of_lt hij)
      have hmax : max j iv = iv := max_eq_right (le_of_lt hij)
      have hedge' := hedge
      rw [hmin, hmax] at hedge'
      exact hedge' (hveq.symm ▸ hadjw) (by rw [hveq]; exact hnot_e)
  have hvC' : v ∈ ({s : V | s ∈ C₀}ᶜ : Set V) := fun h ↦ hvC ((hCmem v).mpr h)
  let K := (G.induce {s : V | s ∈ C₀}ᶜ).connectedComponentMk ⟨v, hvC'⟩
  have hvK : v ∈ compVerts G {s : V | s ∈ C₀} K := ⟨hvC', rfl⟩
  have hKB1 : K ≠ B₁ := fun h ↦ hv_nB1 (h ▸ hvK)
  by_cases hKD1 : K = D₁
  · have hvD1 : v ∈ compVerts G {s : V | s ∈ C₀} D₁ := hKD1 ▸ hvK
    obtain ⟨q_ind⟩ := (connected_induce_compVerts G {s : V | s ∈ C₀} D₁).preconnected
      ⟨v, hvD1⟩ ⟨z, hzD₁⟩
    let q_vz : G.Walk v z := liftInduceWalk q_ind
    let q_wz : G.Walk w z := Walk.cons hadjw q_vz
    let T : Set V := {t | t ∈ π₁.support ∨ t ∈ π₂.support ∨ t ∈ π₃.support}
    obtain ⟨s, R, hR_path, hsT, hR_sub, hR_first⟩ := exists_path_first_mem q_wz (T := T)
      ⟨z, Walk.end_mem_support q_wz, Or.inl (Walk.start_mem_support π₁)⟩
    have hw_notT : w ∉ T := fun hwT ↦ by
      rcases hwT with h1 | h2 | h3
      exacts [hw_ne_u1 (h1C w h1 hw_C), hw_ne_u2 (h2C w h2 hw_C), hw_ne_u3 (h3C w h3 hw_C)]
    have hsw : s ≠ w := fun h ↦ hw_notT (h ▸ hsT)
    have hR_D1 : ∀ t ∈ R.support, t ∈ compVerts G {s : V | s ∈ C₀} D₁ ∨ t = w := fun t ht ↦ by
      have htq := hR_sub t ht
      simp only [q_wz, Walk.support_cons, List.mem_cons] at htq
      exact htq.elim Or.inr fun h ↦ Or.inl (liftInduceWalk_mem q_ind h)
    have hsD1 : s ∈ compVerts G {s : V | s ∈ C₀} D₁ :=
      (hR_D1 s (Walk.end_mem_support R)).resolve_right hsw
    have hs_notC : s ∉ C := fun h ↦ hsD1.1 ((hCmem s).mp h)
    have hR_C : ∀ t ∈ R.support, t ∈ C → t = w := fun t ht htC ↦
      (hR_D1 t ht).resolve_left fun h ↦ h.1 ((hCmem t).mp htC)
    have hR_disj_123 : ∀ t ∈ R.support,
        (t ∈ π₁.support ∨ t ∈ π₂.support ∨ t ∈ π₃.support) → t = s := hR_first
    have hj_eq_A12 : A₁₂.getVert j = w := (getVert_append_left A₁₂ A₂₃' (by omega)).symm
    have hwA12 : w ∈ A₁₂.support := hj_eq_A12 ▸ Walk.getVert_mem_support A₁₂ j
    obtain ⟨k', hk', hk'_eq, hk'_le⟩ := (cycleArc_mem_support_iff G hC hi₁ hi₂ w).mp hwA12
    have hkk' : k = k' := hC.getElem_inj hk hk' (hj_eq.trans hk'_eq)
    have hk_le : (k + C.length - i₁) % C.length ≤ (i₂ + C.length - i₁) % C.length :=
      hkk' ▸ hk'_le
    have hk_ne1 : k ≠ i₁ := fun h ↦ hw_ne_u1 (by dsimp [w]; rw [← hj_eq]; subst h; rfl)
    have hk_ne2 : k ≠ i₂ := fun h ↦ hw_ne_u2 (by dsimp [w]; rw [← hj_eq]; subst h; rfl)
    have hk_pos : 0 < (k + C.length - i₁) % C.length := cyclicDist_pos_of_ne hi₁ hk hk_ne1.symm
    have hk_lt : (k + C.length - i₁) % C.length < (i₂ + C.length - i₁) % C.length := by
      have hne : (k + C.length - i₁) % C.length ≠ (i₂ + C.length - i₁) % C.length := fun heq ↦
        hk_ne2 (cyclicDist_inj hi₁ hk hi₂ heq)
      omega
    have hk_sh1 := cyclicDist_shift hi₁ hk hi₂ hk_pos hk_lt
    have hki_ord : (i₂ + C.length - k) % C.length < (i₃ + C.length - k) % C.length ∧
        (i₃ + C.length - k) % C.length < (i₁ + C.length - k) % C.length := by
      simp only [cyclicDist_eq_ite hi₁ hk, cyclicDist_eq_ite hi₁ hi₂, cyclicDist_eq_ite hi₁ hi₃,
        cyclicDist_eq_ite hk hi₂, cyclicDist_eq_ite hk hi₃, cyclicDist_eq_ite hk hi₁]
        at hk_pos hk_lt h123 ⊢
      split_ifs at * <;> omega
    rcases hsT with hs1 | hs2 | hs3
    · obtain ⟨qL, qR, hqL, hqR, _, hqL_sub, hqR_sub, _, _, hq_spl⟩ := walk_split_at hp₁ hs1
      let pB : G.Walk s (C[k]'hk) := R.reverse.copy rfl hj_eq.symm
      let pC : G.Walk s (C[i₂]'hi₂) := qL.reverse.append π₂
      have hpB : pB.IsPath := (Walk.isPath_copy ..).mpr hR_path.reverse
      have hpC : pC.IsPath := isPath_append_of_support_inter hqL.reverse hp₂ fun t ht1 ht2 ↦
        ht12 t (hqL_sub t (by simpa using ht1)) ht2
      obtain ⟨v₀, c, hc, hce, hcs⟩ := theta_of_tripod_and_two_arcs hC hi₁ hk hi₂ hk_pos hk_lt
        hs_notC hqR hpB hpC
        (fun t ht htC ↦ h1C t (hqR_sub t ht) htC)
        (fun t ht htC ↦ (hR_C t (by simpa [pB] using ht) htC).trans hj_eq.symm)
        (fun t ht htC ↦ ((Walk.mem_support_append_iff qL.reverse π₂).mp ht).elim
          (fun h ↦ by
            have htu := h1C t (hqL_sub t (by simpa using h)) htC
            have hus : C[i₁]'hi₁ = s :=
              hq_spl _ (htu ▸ by simpa using h) (htu ▸ Walk.end_mem_support qR)
            exact (hs_notC (hus ▸ List.getElem_mem hi₁)).elim)
          (fun h ↦ h2C t h htC))
        (fun t ht1 ht2 ↦ hR_disj_123 t (by simpa [pB] using ht2) (Or.inl (hqR_sub t ht1)))
        (fun t ht1 ht3 ↦ ((Walk.mem_support_append_iff qL.reverse π₂).mp ht3).elim
          (fun h ↦ hq_spl t (by simpa using h) ht1)
          (fun h ↦ hq_spl t (ht12 t (hqR_sub t ht1) h ▸ Walk.start_mem_support qL) ht1))
        (fun t ht2 ht3 ↦ hR_disj_123 t (by simpa [pB] using ht2)
          (((Walk.mem_support_append_iff qL.reverse π₂).mp ht3).elim
            (fun h ↦ Or.inl (hqL_sub t (by simpa using h)))
            (fun h ↦ Or.inr (Or.inl h))))
      refine hclose_u3 c hc hce fun t ht ↦ ?_
      rcases hcs t ht with hA | h1 | hB | hC'
      · exact Or.inl ((Walk.mem_support_append_iff A₁₂ A₂₃').mpr (Or.inl hA))
      · exact Or.inr (Or.inl (hqR_sub t h1))
      · rcases hR_D1 t (by simpa [pB] using hB) with htD1 | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨Or.inl (hD₁_D htD1), hD₁_nB1 t htD1,
            fun h ↦ htD1.1 ((hCmem t).mp (h ▸ List.getElem_mem hi₃))⟩))
        · exact Or.inl (Walk.getVert_mem_support L₀ j)
      · exact ((Walk.mem_support_append_iff qL.reverse π₂).mp hC').elim
          (fun h ↦ Or.inr (Or.inl (hqL_sub t (by simpa using h))))
          (fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · obtain ⟨qL, qR, hqL, hqR, _, hqL_sub, hqR_sub, _, _, hq_spl⟩ := walk_split_at hp₂ hs2
      let pA : G.Walk s (C[i₁]'hi₁) := qL.reverse.append π₁
      let pB : G.Walk s (C[k]'hk) := R.reverse.copy rfl hj_eq.symm
      have hpA : pA.IsPath := isPath_append_of_support_inter hqL.reverse hp₁ fun t ht1 ht2 ↦
        ht12 t ht2 (hqL_sub t (by simpa using ht1))
      have hpB : pB.IsPath := (Walk.isPath_copy ..).mpr hR_path.reverse
      obtain ⟨v₀, c, hc, hce, hcs⟩ := theta_of_tripod_and_two_arcs hC hi₁ hk hi₂ hk_pos hk_lt
        hs_notC hpA hpB hqR
        (fun t ht htC ↦ ((Walk.mem_support_append_iff qL.reverse π₁).mp ht).elim
          (fun h ↦ by
            have htu := h2C t (hqL_sub t (by simpa using h)) htC
            have hus : C[i₂]'hi₂ = s :=
              hq_spl _ (htu ▸ by simpa using h) (htu ▸ Walk.end_mem_support qR)
            exact (hs_notC (hus ▸ List.getElem_mem hi₂)).elim)
          (fun h ↦ h1C t h htC))
        (fun t ht htC ↦ (hR_C t (by simpa [pB] using ht) htC).trans hj_eq.symm)
        (fun t ht htC ↦ h2C t (hqR_sub t ht) htC)
        (fun t ht1 ht2 ↦ hR_disj_123 t (by simpa [pB] using ht2)
          (((Walk.mem_support_append_iff qL.reverse π₁).mp ht1).elim
            (fun h ↦ Or.inr (Or.inl (hqL_sub t (by simpa using h)))) Or.inl))
        (fun t ht1 ht3 ↦ ((Walk.mem_support_append_iff qL.reverse π₁).mp ht1).elim
          (fun h ↦ hq_spl t (by simpa using h) ht3)
          (fun h ↦ hq_spl t (ht12 t h (hqR_sub t ht3) ▸ Walk.start_mem_support qL) ht3))
        (fun t ht2 ht3 ↦ hR_disj_123 t (by simpa [pB] using ht2) (Or.inr (Or.inl (hqR_sub t ht3))))
      refine hclose_u3 c hc hce fun t ht ↦ ?_
      rcases hcs t ht with hA | h1 | hB | hC'
      · exact Or.inl ((Walk.mem_support_append_iff A₁₂ A₂₃').mpr (Or.inl hA))
      · exact ((Walk.mem_support_append_iff qL.reverse π₁).mp h1).elim
          (fun h ↦ Or.inr (Or.inr (Or.inl (hqL_sub t (by simpa using h)))))
          (fun h ↦ Or.inr (Or.inl h))
      · rcases hR_D1 t (by simpa [pB] using hB) with htD1 | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨Or.inl (hD₁_D htD1), hD₁_nB1 t htD1,
            fun h ↦ htD1.1 ((hCmem t).mp (h ▸ List.getElem_mem hi₃))⟩))
        · exact Or.inl (Walk.getVert_mem_support L₀ j)
      · exact Or.inr (Or.inr (Or.inl (hqR_sub t hC')))
    · obtain ⟨qL, qR, hqL, hqR, _, hqL_sub, hqR_sub, _, _, hq_spl⟩ := walk_split_at hp₃ hs3
      let pA : G.Walk s (C[k]'hk) := R.reverse.copy rfl hj_eq.symm
      let pB : G.Walk s (C[i₂]'hi₂) := qL.reverse.append π₂
      have hpA : pA.IsPath := (Walk.isPath_copy ..).mpr hR_path.reverse
      have hpB : pB.IsPath := isPath_append_of_support_inter hqL.reverse hp₂ fun t ht1 ht2 ↦
        ht23 t ht2 (hqL_sub t (by simpa using ht1))
      obtain ⟨v₀, c, hc, hce, hcs⟩ := theta_of_tripod_and_two_arcs hC hk hi₂ hi₃
        hk_sh1.1.1 hki_ord.1 hs_notC hpA hpB hqR
        (fun t ht htC ↦ (hR_C t (by simpa [pA] using ht) htC).trans hj_eq.symm)
        (fun t ht htC ↦ ((Walk.mem_support_append_iff qL.reverse π₂).mp ht).elim
          (fun h ↦ by
            have htu := h3C t (hqL_sub t (by simpa using h)) htC
            have hus : C[i₃]'hi₃ = s :=
              hq_spl _ (htu ▸ by simpa using h) (htu ▸ Walk.end_mem_support qR)
            exact (hs_notC (hus ▸ List.getElem_mem hi₃)).elim)
          (fun h ↦ h2C t h htC))
        (fun t ht htC ↦ h3C t (hqR_sub t ht) htC)
        (fun t ht1 ht2 ↦ hR_disj_123 t (by simpa [pA] using ht1)
          (((Walk.mem_support_append_iff qL.reverse π₂).mp ht2).elim
            (fun h ↦ Or.inr (Or.inr (hqL_sub t (by simpa using h)))) (fun h ↦ Or.inr (Or.inl h))))
        (fun t ht1 ht3 ↦ hR_disj_123 t (by simpa [pA] using ht1)
          (Or.inr (Or.inr (hqR_sub t ht3))))
        (fun t ht2 ht3 ↦ ((Walk.mem_support_append_iff qL.reverse π₂).mp ht2).elim
          (fun h ↦ hq_spl t (by simpa using h) ht3)
          (fun h ↦ hq_spl t (ht23 t h (hqR_sub t ht3) ▸ Walk.start_mem_support qL) ht3))
      have hu1_not_k3 : C[i₁]'hi₁ ∉ (cycleArc G hC k i₃ hk hi₃).support := fun hm ↦ by
        obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hk hi₃ _).mp hm
        obtain rfl : i₁ = m := hC.getElem_inj hi₁ hm' heq; omega
      refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
        (fun t ht ↦ ?_) (fun t ht ↦ ?_) hu₁N fun hmem ↦ ?_
      · rcases hcs t ht with hA | h1 | h2 | h3
        · exact hC₀G1 t ((hCmem t).mp (cycleArc_mem_list G hC hk hi₃ hA))
        · rcases hR_D1 t (by simpa [pA] using h1) with htD1 | rfl
          · exact Or.inl (hD₁_D htD1)
          · exact hC₀G1 w ((hCmem w).mp hw_C)
        · exact ((Walk.mem_support_append_iff qL.reverse π₂).mp h2).elim
            (fun h ↦ h3G1 t (hqL_sub t (by simpa using h))) (fun h ↦ h2G1 t h)
        · exact h3G1 t (hqR_sub t h3)
      · rcases hcs t ht with hA | h1 | h2 | h3
        · exact fun hB ↦ hB.1 ((hCmem t).mp (cycleArc_mem_list G hC hk hi₃ hA))
        · rcases hR_D1 t (by simpa [pA] using h1) with htD1 | rfl
          · exact hD₁_nB1 t htD1
          · exact fun hB ↦ hB.1 ((hCmem w).mp hw_C)
        · exact ((Walk.mem_support_append_iff qL.reverse π₂).mp h2).elim
            (fun h ↦ h3_nB1 t (hqL_sub t (by simpa using h))) (fun h ↦ h2_nB1 t h)
        · exact h3_nB1 t (hqR_sub t h3)
      · rcases hcs _ hmem with hA | h1 | h2 | h3
        · exact hu1_not_k3 hA
        · exact hw_ne_u1 (hR_C _ (by simpa [pA] using h1) (List.getElem_mem hi₁)).symm
        · exact ((Walk.mem_support_append_iff qL.reverse π₂).mp h2).elim
            (fun h ↦ hu13 (h3C _ (hqL_sub _ (by simpa using h)) (List.getElem_mem hi₁)))
            (fun h ↦ hu12 (h2C _ h (List.getElem_mem hi₁)))
        · exact hu13 (h3C _ (hqR_sub _ h3) (List.getElem_mem hi₁))
  · have hCcard2 : 2 ≤ ({s : V | s ∈ C₀} : Set V).ncard := by
      have hsub : (C.toFinset : Set V) ⊆ {s : V | s ∈ C₀} := fun s hs ↦
        (hCmem s).mp (List.mem_toFinset.mp hs)
      calc 2 ≤ C.length := by have := hC.1; omega
        _ = C.toFinset.card := (List.toFinset_card_of_nodup hC.2.1).symm
        _ = (C.toFinset : Set V).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({s : V | s ∈ C₀} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hK2 := two_le_ncard_compNeighbors (clTwoConnected hG) hCcard2 K
    have hwK : w ∈ compNeighbors G {s : V | s ∈ C₀} K := ⟨(hCmem w).mp hw_C, v, hvK, hadjw.symm⟩
    have h1lt : ({w} : Set V).ncard < (compNeighbors G {s : V | s ∈ C₀} K).ncard := by
      rw [Set.ncard_singleton]; omega
    obtain ⟨v', hv'K, hv'nw⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h1lt (Set.toFinite _)
    have hv'w : v' ≠ w := by simpa using hv'nw
    obtain ⟨Q', hQ'_path, hQ'_len, hQ'_mem, hQ'_C₀⟩ :=
      exists_path_through_compVerts hwK hv'K hv'w.symm
    have hK_D := compVerts_subset_D_of_ne_B1 hG hcut hBD hBsubB₁ hKB1
    have hK_nB1 : ∀ s, s ∈ compVerts G {t : V | t ∈ C₀} K →
        s ∉ compVerts G {t : V | t ∈ C₀} B₁ := fun s hs hB ↦
      Set.disjoint_left.mp (disjoint_compVerts_of_ne hKB1) hs hB
    have hK_nD1 : ∀ s, s ∈ compVerts G {t : V | t ∈ C₀} K →
        s ∉ compVerts G {t : V | t ∈ C₀} D₁ := fun s hs hD ↦
      Set.disjoint_left.mp (disjoint_compVerts_of_ne hKD1) hs hD
    by_cases hv'3 : v' = C[i₃]'hi₃
    · refine hbridge_u3 (Q'.copy rfl hv'3) ((Walk.isPath_copy ..).mpr hQ'_path)
        (fun s hs ↦ ?_) (fun s hs hB ↦ ?_) (fun s hs hsC ↦ ?_) (fun s hs1 hs2 ↦ ?_)
        (fun s hs1 hs3 ↦ ?_)
      · rw [Walk.support_copy] at hs
        rcases hQ'_mem s hs with h | rfl | hv'
        · exact Or.inl (hK_D h)
        · exact hC₀G1 w ((hCmem w).mp hw_C)
        · subst s; exact hC₀G1 v' hv'K.1
      · rw [Walk.support_copy] at hs
        rcases hQ'_mem s hs with h | rfl | hv'
        · exact hK_nB1 s h hB
        · exact hB.1 ((hCmem w).mp hw_C)
        · subst s; exact hB.1 hv'K.1
      · rw [Walk.support_copy] at hs
        exact (hQ'_C₀ s hs ((hCmem s).mp hsC)).imp id (·.trans hv'3)
      · rw [Walk.support_copy] at hs1
        rcases hQ'_mem s hs1 with h | rfl | hv's
        · rcases h2D₁ s hs2 with hD | rfl
          · exact hK_nD1 s h hD
          · exact h.1 ((hCmem _).mp (List.getElem_mem hi₂))
        · exact hw_ne_u2 (h2C w hs2 hw_C)
        · rw [hv's] at hs2
          exact hu23.symm (hv'3.symm.trans (h2C v' hs2 ((hCmem v').mpr hv'K.1)))
      · rw [Walk.support_copy] at hs1
        rcases hQ'_mem s hs1 with h | rfl | hv's
        · rcases h3D₁ s hs3 with hD | rfl
          · exact (hK_nD1 s h hD).elim
          · exact (h.1 ((hCmem _).mp (List.getElem_mem hi₃))).elim
        · exact (hw_ne_u3 (h3C w hs3 hw_C)).elim
        · exact hv's.trans hv'3
    · have hv'C : v' ∈ C := (hCmem v').mpr hv'K.1
      obtain ⟨iv, hv'eq, hiv⟩ := Walk.mem_support_iff_exists_getVert.mp (hC_sub_L₀ v' hv'C hv'3)
      have hneq : iv ≠ j := fun heq ↦ hv'w (by rw [← hv'eq, heq])
      have hchk : ∀ s ∈ Q'.support,
          (s ∈ P₁₂.support → (s = L₀.getVert 0 ∨ s = L₀.getVert A₁₂.length) ∧
            (s = w ∨ s = v')) ∧
          (s ∈ compVerts G {x, y} D ∪ {x, y} ∧ s ∉ compVerts G {t : V | t ∈ C₀} B₁ ∧
            s ≠ C[i₃]'hi₃) := by
        intro s hs
        rcases hQ'_mem s hs with hK | rfl | hsv'
        · exact ⟨fun hsP ↦ (hP₁₂_supp s hsP).elim
            (fun h1 ↦ ((h1D₁ s h1).elim (fun hD ↦ (hK_nD1 s hK hD).elim)
              fun hu ↦ (hK.1 ((hCmem s).mp (hu ▸ List.getElem_mem hi₁))).elim))
            (fun h2 ↦ ((h2D₁ s h2).elim (fun hD ↦ (hK_nD1 s hK hD).elim)
              fun hu ↦ (hK.1 ((hCmem s).mp (hu ▸ List.getElem_mem hi₂))).elim)),
            Or.inl (hK_D hK), hK_nB1 s hK, fun h ↦ hK.1 ((hCmem s).mp (h ▸ List.getElem_mem hi₃))⟩
        · exact ⟨fun hsP ↦ absurd (hP₁₂_L₀ w hsP (Walk.getVert_mem_support L₀ j))
            (fun h ↦ h.elim (fun h1 ↦ hw_ne_u1 (h1.trans hL₀_u1))
              (fun h2 ↦ hw_ne_u2 (h2.trans hL₀_u2))),
            hC₀G1 w ((hCmem w).mp hw_C), fun hB ↦ hB.1 ((hCmem w).mp hw_C), hw_ne_u3⟩
        · subst s
          exact ⟨fun hsP ↦ ⟨hP₁₂_L₀ v' hsP (hv'eq ▸ Walk.getVert_mem_support L₀ iv), Or.inr rfl⟩,
            hC₀G1 v' hv'K.1, fun hB ↦ hB.1 hv'K.1, hv'3⟩
      rcases lt_or_gt_of_ne hneq with hij | hij
      · have hmin : min j iv = iv := min_eq_right (le_of_lt hij)
        have hmax : max j iv = j := max_eq_left (le_of_lt hij)
        refine hbridge_L₀ hiv hneq
          (Q'.reverse.copy (by rw [hmin]; exact hv'eq.symm) (by rw [hmax]))
          ((Walk.isPath_copy ..).mpr hQ'_path.reverse) (Or.inl (by simpa using hQ'_len))
          (fun s hs hsL ↦ by
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hs
            have h := hQ'_C₀ s hs ((hCmem s).mp (hL₀_in_C s hsL))
            rcases h with rfl | rfl
            · exact Or.inr (by rw [hmax])
            · exact Or.inl (by rw [hmin]; exact hv'eq.symm))
          (fun s hs hsP ↦ by
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hs
            have h := (hchk s hs).1 hsP
            refine ⟨h.1, h.2.symm.imp (fun h' ↦ ?_) (fun h' ↦ ?_)⟩
            · rw [hmin, hv'eq]; exact h'
            · rw [hmax]; exact h')
          (fun s hs ↦ by
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hs
            exact (hchk s hs).2)
      · have hmin : min j iv = j := min_eq_left (le_of_lt hij)
        have hmax : max j iv = iv := max_eq_right (le_of_lt hij)
        refine hbridge_L₀ hiv hneq
          (Q'.copy (by rw [hmin]) (by rw [hmax]; exact hv'eq.symm))
          ((Walk.isPath_copy ..).mpr hQ'_path) (Or.inl (by simpa using hQ'_len))
          (fun s hs hsL ↦ by
            rw [Walk.support_copy] at hs
            have h := hQ'_C₀ s hs ((hCmem s).mp (hL₀_in_C s hsL))
            rcases h with rfl | rfl
            · exact Or.inl (by rw [hmin])
            · exact Or.inr (by rw [hmax]; exact hv'eq.symm))
          (fun s hs hsP ↦ by
            rw [Walk.support_copy] at hs
            have h := (hchk s hs).1 hsP
            refine ⟨h.1, h.2.imp (fun h' ↦ ?_) (fun h' ↦ ?_)⟩
            · rw [hmin]; exact h'
            · rw [hmax, hv'eq]; exact h')
          (fun s hs ↦ by rw [Walk.support_copy] at hs; exact (hchk s hs).2)

end CaseALeft

end Papers.arxiv_2312_09999
