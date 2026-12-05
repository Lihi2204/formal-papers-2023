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
import Papers.arxiv_2312_09999.GoodCutCaseALeft
import Papers.arxiv_2312_09999.NoGoodCutPaths
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Claim 5 Subclaim 5.1 Case A: $|N_C(D_1)| \ge 3$

Formalizes Case A of Subclaim 5.1 from Section 3 of
Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`): if a second component $D_1 \ne B_1$ of
$G - C$ had at least three neighbors on the $B_1$-maximal even cycle $C$, then a tripod inside
$D_1$ forces either $N_C(B_1)$ to match $\{x, y\}$ with a contradiction on the arcs and chords of
$C$, or a larger $B_1'$-even cycle in $G_1$.

## Main declarations

* `clOneComponent_caseA`: rules out any component $D_1 \ne B_1$ of $G - C$ with
  $|N_C(D_1)| \ge 3$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 426–431
  (`\label{ClOneComponent}`, Case A).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

section CaseA

private lemma cyclicOrder4_between {n i₁ i₂ i₃ ia : ℕ}
    (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hi₃ : i₃ < n) (hia : ia < n)
    (h12 : 0 < (i₂ + n - i₁) % n) (h123 : (i₂ + n - i₁) % n < (i₃ + n - i₁) % n)
    (h3a : 0 < (ia + n - i₃) % n) (ha1 : (ia + n - i₃) % n < (i₁ + n - i₃) % n) :
    0 < (i₁ + n - ia) % n ∧ (i₁ + n - ia) % n < (i₂ + n - ia) % n ∧
      (i₂ + n - ia) % n < (i₃ + n - ia) % n := by
  have ⟨⟨ha1_pos, ha13⟩, _⟩ := cyclicDist_shift hi₃ hia hi₁ h3a ha1
  have htri := cyclicDist_triangle hia hi₁ hi₃ (le_of_lt ha13)
  have hlt_n : (i₃ + n - ia) % n < n := Nat.mod_lt _ (by omega)
  have hsum_lt : (i₁ + n - ia) % n + (i₂ + n - i₁) % n < n := by omega
  have h12_sum : (i₂ + n - ia) % n = (i₁ + n - ia) % n + (i₂ + n - i₁) % n := by
    rw [cyclicDist_eq_ite hia hi₁, cyclicDist_eq_ite hi₁ hi₂] at hsum_lt ⊢
    rw [cyclicDist_eq_ite hia hi₂]
    split_ifs at hsum_lt ⊢ <;> omega
  exact ⟨ha1_pos, by omega, by omega⟩

private lemma caseA_core {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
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
    {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length) (hi₃ : i₃ < C.length)
    (h12_pos : 0 < (i₂ + C.length - i₁) % C.length)
    (h123 : (i₂ + C.length - i₁) % C.length < (i₃ + C.length - i₁) % C.length)
    {z : V} (hzD₁ : z ∈ compVerts G {v : V | v ∈ C} D₁)
    {π₁ : G.Walk z (C[i₁]'hi₁)} {π₂ : G.Walk z (C[i₂]'hi₂)} {π₃ : G.Walk z (C[i₃]'hi₃)}
    (hp₁ : π₁.IsPath) (hp₂ : π₂.IsPath) (hp₃ : π₃.IsPath)
    (h1len : 1 ≤ π₁.length) (h2len : 1 ≤ π₂.length) (h3len : 1 ≤ π₃.length)
    (h1D₁ : ∀ w ∈ π₁.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = C[i₁]'hi₁)
    (h2D₁ : ∀ w ∈ π₂.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = C[i₂]'hi₂)
    (h3D₁ : ∀ w ∈ π₃.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = C[i₃]'hi₃)
    (ht12 : ∀ w ∈ π₁.support, w ∈ π₂.support → w = z)
    (ht13 : ∀ w ∈ π₁.support, w ∈ π₃.support → w = z)
    (ht23 : ∀ w ∈ π₂.support, w ∈ π₃.support → w = z)
    (hN_sub : ∀ w ∈ compNeighbors G {v : V | v ∈ C} B₁, w = C[i₁]'hi₁ ∨ w = C[i₃]'hi₃)
    (hu₁N : C[i₁]'hi₁ ∈ compNeighbors G {v : V | v ∈ C} B₁)
    (hu₃N : C[i₃]'hi₃ ∈ compNeighbors G {v : V | v ∈ C} B₁) : False := by
  classical
  have hC6 : 6 ≤ C.length := six_le_length_of_even_isCycleList hG.2.1 hC hCeven
  have hne12 : i₁ ≠ i₂ := fun h ↦ by subst h; rw [cyclicDist_self] at h12_pos; omega
  have hne13 : i₁ ≠ i₃ := fun h ↦ by subst h; rw [cyclicDist_self] at h123; omega
  have hne23 : i₂ ≠ i₃ := fun h ↦ by subst h; omega
  have hu12 : C[i₁]'hi₁ ≠ C[i₂]'hi₂ := fun h ↦ hne12 (hC.getElem_inj hi₁ hi₂ h)
  have hu13 : C[i₁]'hi₁ ≠ C[i₃]'hi₃ := fun h ↦ hne13 (hC.getElem_inj hi₁ hi₃ h)
  have hu23 : C[i₂]'hi₂ ≠ C[i₃]'hi₃ := fun h ↦ hne23 (hC.getElem_inj hi₂ hi₃ h)
  let A₁₂ := cycleArc G hC i₁ i₂ hi₁ hi₂
  let A₂₃ := cycleArc G hC i₂ i₃ hi₂ hi₃
  let A₁₃ := cycleArc G hC i₁ i₃ hi₁ hi₃
  let A₃₁ := cycleArc G hC i₃ i₁ hi₃ hi₁
  have hlen_sum : A₁₂.length + A₂₃.length + A₃₁.length = C.length := by
    simp only [A₁₂, A₂₃, A₃₁, cycleArc_length, cyclicDist_eq_ite hi₁ hi₂,
      cyclicDist_eq_ite hi₁ hi₃, cyclicDist_eq_ite hi₂ hi₃, cyclicDist_eq_ite hi₃ hi₁] at *
    split_ifs at * <;> omega
  by_cases h31 : A₃₁.length = 1
  · by_cases h12_3 : 3 ≤ A₁₂.length
    · exact caseA_step6_left hG hcut hBD hBsubB₁ hCG1 hCmax hC (fun _ ↦ Iff.rfl)
        hi₁ hi₂ hi₃ h12_pos h123 hD₁B₁ hzD₁ hp₁ hp₂ hp₃ h1len h2len
        h1D₁ h2D₁ h3D₁ ht12 ht13 ht23 hN_sub hu₁N hu₃N h31 h12_3
    · have h23_3 : 3 ≤ A₂₃.length := by omega
      let j₁ := C.length - 1 - i₃
      let j₂ := C.length - 1 - i₂
      let j₃ := C.length - 1 - i₁
      have hj₁ : j₁ < C.reverse.length := by simp only [List.length_reverse]; omega
      have hj₂ : j₂ < C.reverse.length := by simp only [List.length_reverse]; omega
      have hj₃ : j₃ < C.reverse.length := by simp only [List.length_reverse]; omega
      have he1 : C.reverse[j₁]'hj₁ = C[i₃]'hi₃ := by
        simp only [List.getElem_reverse, j₁]; congr 1; omega
      have he2 : C.reverse[j₂]'hj₂ = C[i₂]'hi₂ := by
        simp only [List.getElem_reverse, j₂]; congr 1; omega
      have he3 : C.reverse[j₃]'hj₃ = C[i₁]'hi₁ := by
        simp only [List.getElem_reverse, j₃]; congr 1; omega
      have hd12' : (j₂ + C.reverse.length - j₁) % C.reverse.length = A₂₃.length := by
        simp only [List.length_reverse, A₂₃, cycleArc_length,
          cyclicDist_eq_ite (show j₁ < C.length by omega) (show j₂ < C.length by omega),
          cyclicDist_eq_ite hi₂ hi₃, cyclicDist_eq_ite hi₁ hi₂, cyclicDist_eq_ite hi₁ hi₃]
          at h12_pos h123 ⊢
        split_ifs at * <;> omega
      have hd13' : (j₃ + C.reverse.length - j₁) % C.reverse.length = A₂₃.length + A₁₂.length := by
        simp only [List.length_reverse, A₂₃, A₁₂, cycleArc_length,
          cyclicDist_eq_ite (show j₁ < C.length by omega) (show j₃ < C.length by omega),
          cyclicDist_eq_ite hi₂ hi₃, cyclicDist_eq_ite hi₁ hi₂, cyclicDist_eq_ite hi₁ hi₃]
          at h12_pos h123 ⊢
        split_ifs at * <;> omega
      have hd31' : (j₁ + C.reverse.length - j₃) % C.reverse.length = 1 := by
        simp only [List.length_reverse, A₃₁, cycleArc_length,
          cyclicDist_eq_ite (show j₃ < C.length by omega) (show j₁ < C.length by omega),
          cyclicDist_eq_ite hi₃ hi₁] at h31 ⊢
        split_ifs at * <;> omega
      have hA12_pos : 1 ≤ A₁₂.length := by
        rw [cycleArc_length]; exact cyclicDist_pos_of_ne hi₁ hi₂ hne12
      rw [← hd12'] at h23_3
      let q₁ := π₃.copy rfl he1.symm
      let q₂ := π₂.copy rfl he2.symm
      let q₃ := π₁.copy rfl he3.symm
      exact caseA_step6_left hG hcut hBD hBsubB₁ hCG1 hCmax hC.reverse (fun _ ↦ List.mem_reverse)
        hj₁ hj₂ hj₃ (by rw [hd12']; omega) (by rw [hd12', hd13']; omega) hD₁B₁ hzD₁
        (π₁ := q₁) (π₂ := q₂) (π₃ := q₃)
        ((Walk.isPath_copy π₃ rfl he1.symm).mpr hp₃)
        ((Walk.isPath_copy π₂ rfl he2.symm).mpr hp₂)
        ((Walk.isPath_copy π₁ rfl he3.symm).mpr hp₁)
        (by simpa [q₁] using h3len) (by simpa [q₂] using h2len)
        (fun w hw ↦ (h3D₁ w (by simpa [q₁] using hw)).imp_right (·.trans he1.symm))
        (fun w hw ↦ (h2D₁ w (by simpa [q₂] using hw)).imp_right (·.trans he2.symm))
        (fun w hw ↦ (h1D₁ w (by simpa [q₃] using hw)).imp_right (·.trans he3.symm))
        (fun w hw1 hw2 ↦ ht23 w (by simpa [q₂] using hw2) (by simpa [q₁] using hw1))
        (fun w hw1 hw3 ↦ ht13 w (by simpa [q₃] using hw3) (by simpa [q₁] using hw1))
        (fun w hw2 hw3 ↦ ht12 w (by simpa [q₃] using hw3) (by simpa [q₂] using hw2))
        (fun w hw ↦ (hN_sub w hw).symm.imp (·.trans he1.symm) (·.trans he3.symm))
        (he1.symm ▸ hu₃N) (he3.symm ▸ hu₁N) (by simpa [cycleArc_length] using hd31')
        (by simpa [cycleArc_length] using h23_3)
  · have h31_pos : 1 ≤ A₃₁.length := by
      rw [cycleArc_length]; exact cyclicDist_pos_of_ne hi₃ hi₁ hne13.symm
    have h31_2 : 2 ≤ A₃₁.length := by omega
    have h13_2 : 2 ≤ A₁₃.length := by rw [cycleArc_length]; omega
    have hsep_pair := (sep_B_from_C_implies hG B₀ hcut B D hBD hB₀sub hmax hC hC6 hu13
      (fun hB ↦ (hBsubB₁ hB).1 (List.getElem_mem hi₁))
      (fun hB ↦ (hBsubB₁ hB).1 (List.getElem_mem hi₃))
      fun b hb c hc p ↦ by
        obtain ⟨a, b', haB₁, hnb', hadj, _, hb'p⟩ :=
          exists_boundary_step (P := fun w ↦ w ∈ compVerts G {v : V | v ∈ C} B₁) p
            (hBsubB₁ hb) (fun hB ↦ hB.1 hc)
        have hb'C : b' ∈ C := (mem_compVerts_or_mem_of_adj haB₁ hadj).resolve_left hnb'
        exact ⟨b', hb'p, hN_sub b' ⟨hb'C, a, haB₁, hadj⟩⟩).2
    have hxC : x ∈ C := by
      rcases hsep_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact List.getElem_mem _
    have hyC : y ∈ C := by
      rcases hsep_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact List.getElem_mem _
    have hB₁_eq := (compVerts_eq_B_of_pair_mem hG hcut hBD hCG1 hBsubB₁ hxC hyC).1
    have hD_nB1 : ∀ t ∈ compVerts G {x, y} D, t ∉ compVerts G {v : V | v ∈ C} B₁ :=
      fun t ht hB₁ ↦ Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) (hB₁_eq ▸ hB₁) ht
    have hD₁_D := compVerts_subset_D_of_ne_B1 hG hcut hBD hBsubB₁ hD₁B₁
    have hD₁_nB1 : ∀ w, w ∈ compVerts G {v : V | v ∈ C} D₁ →
        w ∉ compVerts G {v : V | v ∈ C} B₁ := fun w hw hB ↦
      Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁B₁) hw hB
    have h1C : ∀ w ∈ π₁.support, w ∈ C → w = C[i₁]'hi₁ := fun w hw hC' ↦
      (h1D₁ w hw).resolve_left fun h ↦ h.1 hC'
    have h2C : ∀ w ∈ π₂.support, w ∈ C → w = C[i₂]'hi₂ := fun w hw hC' ↦
      (h2D₁ w hw).resolve_left fun h ↦ h.1 hC'
    have h3C : ∀ w ∈ π₃.support, w ∈ C → w = C[i₃]'hi₃ := fun w hw hC' ↦
      (h3D₁ w hw).resolve_left fun h ↦ h.1 hC'
    have h1_nB1 : ∀ w ∈ π₁.support, w ∉ compVerts G {v : V | v ∈ C} B₁ := fun w hw hB ↦
      (h1D₁ w hw).elim (fun h ↦ hD₁_nB1 w h hB) fun h ↦ hB.1 (h ▸ List.getElem_mem hi₁)
    have h2_nB1 : ∀ w ∈ π₂.support, w ∉ compVerts G {v : V | v ∈ C} B₁ := fun w hw hB ↦
      (h2D₁ w hw).elim (fun h ↦ hD₁_nB1 w h hB) fun h ↦ hB.1 (h ▸ List.getElem_mem hi₂)
    have h1G1 : ∀ w ∈ π₁.support, w ∈ compVerts G {x, y} D ∪ {x, y} := fun w hw ↦
      (h1D₁ w hw).elim (fun h ↦ Or.inl (hD₁_D h)) (fun h ↦ hCG1 w (h ▸ List.getElem_mem hi₁))
    have h2G1 : ∀ w ∈ π₂.support, w ∈ compVerts G {x, y} D ∪ {x, y} := fun w hw ↦
      (h2D₁ w hw).elim (fun h ↦ Or.inl (hD₁_D h)) (fun h ↦ hCG1 w (h ▸ List.getElem_mem hi₂))
    have hD_of_C_ne : ∀ w ∈ C, w ≠ C[i₁]'hi₁ → w ≠ C[i₃]'hi₃ → w ∈ compVerts G {x, y} D :=
      fun w hw hne1 hne3 ↦ (hCG1 w hw).resolve_right fun hxy ↦ by
        rcases hsep_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with rfl | rfl <;> tauto
    let a₀ := A₃₁.getVert 1
    have ha₀_mem : a₀ ∈ A₃₁.support := Walk.getVert_mem_support A₃₁ 1
    have ha₀_C : a₀ ∈ C := cycleArc_mem_list G hC hi₃ hi₁ ha₀_mem
    have ha₀_ne3 : a₀ ≠ C[i₃]'hi₃ := fun heq ↦ by
      have h0 : A₃₁.getVert 1 = A₃₁.getVert 0 := heq.trans (Walk.getVert_zero A₃₁).symm
      have := (getVert_eq_iff_of_isPath (cycleArc_isPath G hC i₃ i₁ hi₃ hi₁)
        (by omega) (by omega)).mp h0; omega
    have ha₀_ne1 : a₀ ≠ C[i₁]'hi₁ := fun heq ↦ by
      have h0 : A₃₁.getVert 1 = A₃₁.getVert A₃₁.length := heq.trans A₃₁.getVert_length.symm
      have heq1 := (getVert_eq_iff_of_isPath (cycleArc_isPath G hC i₃ i₁ hi₃ hi₁)
        (by change 1 ≤ A₃₁.length; omega) le_rfl).mp h0
      change 1 = A₃₁.length at heq1; omega
    have hu2_13 : C[i₂]'hi₂ ∈ A₁₃.support :=
      (cycleArc_mem_support_iff G hC hi₁ hi₃ _).mpr ⟨i₂, hi₂, rfl, le_of_lt h123⟩
    have ha₀_D : a₀ ∈ compVerts G {x, y} D := hD_of_C_ne a₀ ha₀_C ha₀_ne1 ha₀_ne3
    have hu2_D : C[i₂]'hi₂ ∈ compVerts G {x, y} D :=
      hD_of_C_ne _ (List.getElem_mem hi₂) hu12.symm hu23
    obtain ⟨p₀_ind⟩ := (connected_induce_compVerts G {x, y} D).preconnected ⟨a₀, ha₀_D⟩ ⟨_, hu2_D⟩
    let SA : Set V := {w | w ∈ A₃₁.support ∧ w ≠ C[i₃]'hi₃ ∧ w ≠ C[i₁]'hi₁}
    let SB : Set V := {w | w ∈ A₁₃.support ∧ w ≠ C[i₁]'hi₁ ∧ w ≠ C[i₃]'hi₃}
    obtain ⟨a, b, P, hP_path, haA, hbB, hP_sub, hP_A, hP_B⟩ := exists_path_last_to_first
      (liftInduceWalk p₀_ind) (A := SA) (B := SB) ⟨ha₀_mem, ha₀_ne3, ha₀_ne1⟩
      ⟨hu2_13, hu12.symm, hu23⟩
    have hP_D : ∀ w ∈ P.support, w ∈ compVerts G {x, y} D := fun w hw ↦
      liftInduceWalk_mem p₀_ind (hP_sub w hw)
    have hC_cov : ∀ w ∈ C, w ≠ C[i₁]'hi₁ → w ≠ C[i₃]'hi₃ → w ∈ SA ∨ w ∈ SB := by
      intro w hw hne1 hne3
      obtain ⟨kw, hkw, rfl⟩ := List.mem_iff_getElem.mp hw
      by_cases hle : (kw + C.length - i₁) % C.length ≤ (i₃ + C.length - i₁) % C.length
      · exact Or.inr ⟨(cycleArc_mem_support_iff G hC hi₁ hi₃ _).mpr ⟨kw, hkw, rfl, hle⟩, hne1, hne3⟩
      · have hle' : (kw + C.length - i₃) % C.length ≤ (i₁ + C.length - i₃) % C.length := by
          simp only [cyclicDist_eq_ite hi₁ hi₃, cyclicDist_eq_ite hi₁ hkw,
            cyclicDist_eq_ite hi₃ hkw, cyclicDist_eq_ite hi₃ hi₁] at hle ⊢
          split_ifs at * <;> omega
        exact Or.inl
          ⟨(cycleArc_mem_support_iff G hC hi₃ hi₁ _).mpr ⟨kw, hkw, rfl, hle'⟩, hne3, hne1⟩
    have hP_C : ∀ w ∈ P.support, w ∈ C → w = a ∨ w = b := fun w hw hwC ↦ by
      have hwD := hP_D w hw
      have hne1 : w ≠ C[i₁]'hi₁ := fun h ↦ hwD.1 (by
        subst h; rcases hsep_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      have hne3 : w ≠ C[i₃]'hi₃ := fun h ↦ hwD.1 (by
        subst h; rcases hsep_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      exact (hC_cov w hwC hne1 hne3).imp (hP_A w hw) (hP_B w hw)
    have ha_nB : a ∉ SB := fun haB ↦ by
      rcases cycleArc_internallyDisjoint G hC hi₃ hi₁ hne13.symm haA.1
        (by simpa using haB.1) with h | h
      exacts [haA.2.1 h, haA.2.2 h]
    have ha_C : a ∈ C := cycleArc_mem_list G hC hi₃ hi₁ haA.1
    have ha_ne2 : a ≠ C[i₂]'hi₂ := fun h ↦ ha_nB ⟨h ▸ hu2_13, h ▸ hu12.symm, h ▸ hu23⟩
    let A₃₁' := walkDrop A₃₁ 1
    let A₁₃' := walkTake A₁₃ (A₁₃.length - 1)
    let L' : G.Walk (A₃₁.getVert 1) (A₁₃.getVert (A₁₃.length - 1)) := A₃₁'.append A₁₃'
    have hA₃₁_path := cycleArc_isPath G hC i₃ i₁ hi₃ hi₁
    have hA₁₃_path := cycleArc_isPath G hC i₁ i₃ hi₁ hi₃
    have hA₃₁'_u3 : C[i₃]'hi₃ ∉ A₃₁'.support := fun hm ↦ by
      rw [mem_support_walkDrop_iff A₃₁ (by omega)] at hm
      obtain ⟨t, ht1, ht_le, heq⟩ := hm
      have heq' : A₃₁.getVert t = A₃₁.getVert 0 := heq.trans (Walk.getVert_zero A₃₁).symm
      have := (getVert_eq_iff_of_isPath hA₃₁_path ht_le (by omega)).mp heq'; omega
    have hA₁₃'_u3 : C[i₃]'hi₃ ∉ A₁₃'.support := fun hm ↦ by
      rw [mem_support_walkTake_iff A₁₃ (Nat.sub_le _ _)] at hm
      obtain ⟨t, ht_lt, heq⟩ := hm
      have heq' : A₁₃.getVert t = A₁₃.getVert A₁₃.length := by rwa [Walk.getVert_length]
      have := (getVert_eq_iff_of_isPath hA₁₃_path (ht_lt.trans (Nat.sub_le _ _)) le_rfl).mp heq'
      dsimp [A₁₃] at ht_lt h13_2; omega
    have hL'_path : L'.IsPath := isPath_append_of_support_inter (walkDrop_isPath hA₃₁_path 1)
      (walkTake_isPath hA₁₃_path _) fun w hw1 hw2 ↦ by
        rcases cycleArc_internallyDisjoint G hC hi₃ hi₁ hne13.symm
          (walkDrop_support_subset A₃₁ 1 hw1)
          (by simpa using walkTake_support_subset A₁₃ _ hw2) with rfl | rfl
        · exact (hA₃₁'_u3 hw1).elim
        · rfl
    have hL'_in_C : ∀ w ∈ L'.support, w ∈ C := fun w hw ↦ by
      rcases (Walk.mem_support_append_iff A₃₁' A₁₃').mp hw with h1 | h2
      · exact cycleArc_mem_list G hC hi₃ hi₁ (walkDrop_support_subset A₃₁ 1 h1)
      · exact cycleArc_mem_list G hC hi₁ hi₃ (walkTake_support_subset A₁₃ _ h2)
    have hL'_not_u3 : C[i₃]'hi₃ ∉ L'.support := fun hm ↦
      ((Walk.mem_support_append_iff A₃₁' A₁₃').mp hm).elim hA₃₁'_u3 hA₁₃'_u3
    have hL'_u1 : L'.getVert A₃₁'.length = C[i₁]'hi₁ := by
      rw [getVert_append_left A₃₁' A₁₃' le_rfl, Walk.getVert_length]
    have hL'_u2 : L'.getVert (A₃₁'.length + A₁₂.length) = C[i₂]'hi₂ := by
      have h12_13 : A₁₂.length ≤ A₁₃.length - 1 := by simp only [A₁₂, A₁₃, cycleArc_length]; omega
      rw [getVert_append_right A₃₁' A₁₃', walkTake_getVert A₁₃ h12_13]
      dsimp only [A₁₃]
      rw [cycleArc_getVert G hC hi₁ hi₃ (by simp only [A₁₂, cycleArc_length]; omega)]
      congr 1; simp only [A₁₂, cycleArc_length]; exact add_cyclicDist_mod hi₁ hi₂
    have hL'_a : ∃ ja < A₃₁'.length, L'.getVert ja = a := by
      obtain ⟨ta, hta_eq, hta_le⟩ := Walk.mem_support_iff_exists_getVert.mp haA.1
      have hta0 : ta ≠ 0 := fun h ↦ haA.2.1 (by rw [← hta_eq, h, Walk.getVert_zero])
      have htal : ta ≠ A₃₁.length := fun h ↦ haA.2.2 (by rw [← hta_eq, h, Walk.getVert_length])
      refine ⟨ta - 1, by simp only [A₃₁', walkDrop_length]; omega, ?_⟩
      rw [getVert_append_left A₃₁' A₁₃' (by simp only [A₃₁', walkDrop_length]; omega)]
      simp only [A₃₁', walkDrop_getVert]
      rw [show 1 + (ta - 1) = ta by omega]; exact hta_eq
    obtain ⟨ja, hja_lt, hja_eq⟩ := hL'_a
    have hA₁₃'_len : A₁₃'.length = A₁₃.length - 1 := walkTake_length_of_le A₁₃ (Nat.sub_le _ _)
    have hA₁₂_pos : 1 ≤ A₁₂.length := by
      rw [cycleArc_length]; exact cyclicDist_pos_of_ne hi₁ hi₂ hne12
    have hj2_le : A₃₁'.length + A₁₂.length ≤ L'.length := by
      simp only [L', Walk.length_append, hA₁₃'_len, A₁₂, A₁₃, cycleArc_length]; omega
    let P₁₂ : G.Walk (L'.getVert A₃₁'.length) (L'.getVert (A₃₁'.length + A₁₂.length)) :=
      (π₁.reverse.append π₂).copy hL'_u1.symm hL'_u2.symm
    have hP₁₂_path : P₁₂.IsPath := by
      rw [Walk.isPath_copy]
      exact isPath_append_of_support_inter hp₁.reverse hp₂ fun s hs1 hs2 ↦
        ht12 s (by simpa using hs1) hs2
    have hP₁₂_len : 2 ≤ P₁₂.length := by simp [P₁₂, Walk.length_append]; omega
    have hP₁₂_supp : ∀ w ∈ P₁₂.support, w ∈ π₁.support ∨ w ∈ π₂.support := fun w hw ↦ by
      rw [Walk.support_copy, Walk.mem_support_append_iff] at hw
      exact hw.imp (by simpa using ·) id
    have hP₁₂_L' : ∀ w ∈ P₁₂.support, w ∈ L'.support →
        w = L'.getVert A₃₁'.length ∨ w = L'.getVert (A₃₁'.length + A₁₂.length) := fun w hwP hwL ↦ by
      have hwC := hL'_in_C w hwL
      rcases hP₁₂_supp w hwP with h1 | h2
      · exact Or.inl ((h1C w h1 hwC).trans hL'_u1.symm)
      · exact Or.inr ((h2C w h2 hwC).trans hL'_u2.symm)
    have hbridge_L' : ∀ {ib' : ℕ}, A₃₁'.length < ib' → ib' ≤ L'.length →
        ∀ (Q : G.Walk (L'.getVert ja) (L'.getVert ib')), Q.IsPath →
        (∀ w ∈ Q.support, w ∈ compVerts G {x, y} D) →
        (∀ w ∈ Q.support, w ∈ L'.support → w = L'.getVert ja ∨ w = L'.getVert ib') →
        (∀ w ∈ Q.support, w ∈ P₁₂.support →
          (w = L'.getVert A₃₁'.length ∨ w = L'.getVert (A₃₁'.length + A₁₂.length)) ∧
          (w = L'.getVert ja ∨ w = L'.getVert ib')) → False := by
      intro ib' hlt_ib hib_le Q hQ hQD hQL' hQP
      obtain ⟨v₀, c, hc, hce, hcs⟩ := exists_even_isCycle_of_path_two_chords hL'_path
        (by omega : ja < ib') hib_le (by omega : A₃₁'.length < A₃₁'.length + A₁₂.length) hj2_le
        (by omega) hlt_ib (fun ⟨h, _⟩ ↦ by omega) hQ hP₁₂_path hQL' hP₁₂_L'
        (fun w hQ' hP' ↦ (hQP w hQ' hP').symm) (Or.inr (by omega)) (Or.inl hP₁₂_len)
      refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
        (fun w hw ↦ ?_) (fun w hw hB ↦ ?_) hu₃N fun hmem ↦ ?_
      · rcases hcs w hw with hL | hQ' | hP
        · exact hCG1 w (hL'_in_C w hL)
        · exact Or.inl (hQD w hQ')
        · exact (hP₁₂_supp w hP).elim (h1G1 w) (h2G1 w)
      · rcases hcs w hw with hL | hQ' | hP
        · exact hB.1 (hL'_in_C w hL)
        · exact hD_nB1 w (hQD w hQ') hB
        · exact (hP₁₂_supp w hP).elim (fun h ↦ h1_nB1 w h hB) (fun h ↦ h2_nB1 w h hB)
      · rcases hcs _ hmem with hL | hQ' | hP
        · exact hL'_not_u3 hL
        · exact (hQD _ hQ').1 (by rcases hsep_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
        · exact (hP₁₂_supp _ hP).elim
            (fun h ↦ hu13.symm (h1C _ h (List.getElem_mem hi₃)))
            (fun h ↦ hu23.symm (h2C _ h (List.getElem_mem hi₃)))
    let T : Set V := {t | t ∈ π₁.support ∨ t ∈ π₂.support ∨ t ∈ π₃.support}
    by_cases hhit : ∃ s ∈ P.support, s ∈ T
    · have hex_k : ∃ k : ℕ, k ≤ P.length ∧ P.getVert k ∈ T := by
        obtain ⟨w, hwP, hwT⟩ := hhit
        obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
        exact ⟨k, hk, hwT⟩
      let k₀ := Nat.find hex_k
      have hk₀ : k₀ ≤ P.length ∧ P.getVert k₀ ∈ T := Nat.find_spec hex_k
      let s := P.getVert k₀
      let R : G.Walk a s := walkTake P k₀
      have hR_path : R.IsPath := walkTake_isPath hP_path k₀
      have hsT : s ∈ T := hk₀.2
      have hR_sub : ∀ w ∈ R.support, w ∈ P.support := fun w hw ↦ walkTake_support_subset P k₀ hw
      have hR_first : ∀ w ∈ R.support, w ∈ T → w = s := fun w hw hwT ↦ by
        obtain ⟨m, hm, rfl⟩ := (mem_support_walkTake_iff P hk₀.1).mp hw
        have hmin : k₀ ≤ m := Nat.find_min' hex_k ⟨by omega, hwT⟩
        exact congrArg P.getVert (by omega : m = k₀)
      have hR_D : ∀ w ∈ R.support, w ∈ compVerts G {x, y} D := fun w hw ↦ hP_D w (hR_sub w hw)
      have hR_C : ∀ w ∈ R.support, w ∈ C → w = a ∨ w = b := fun w hw hwC ↦ hP_C w (hR_sub w hw) hwC
      by_cases hs2eq : s = C[i₂]'hi₂
      · refine hbridge_L' (ib' := A₃₁'.length + A₁₂.length) (by omega) hj2_le
          (R.copy hja_eq.symm (hs2eq.trans hL'_u2.symm)) ((Walk.isPath_copy ..).mpr hR_path)
          (fun w hw ↦ hR_D w (by rwa [Walk.support_copy] at hw))
          (fun w hw hwL ↦ by
            rw [Walk.support_copy] at hw
            have hb_eq : b = C[i₂]'hi₂ := by
              have hsc := hR_C s (Walk.end_mem_support R) (hs2eq ▸ List.getElem_mem hi₂)
              rcases hsc with h | h
              · exact (ha_ne2 (h.symm.trans hs2eq)).elim
              · exact h.symm.trans hs2eq
            exact (hR_C w hw (hL'_in_C w hwL)).imp (·.trans hja_eq.symm)
              (·.trans (hb_eq.trans hL'_u2.symm)))
          (fun w hw hwP ↦ by
            rw [Walk.support_copy] at hw
            have hws : w = s := hR_first w hw (hP₁₂_supp w hwP |>.imp id (Or.inl ·))
            have hwu2 : w = L'.getVert (A₃₁'.length + A₁₂.length) :=
              hws.trans (hs2eq.trans hL'_u2.symm)
            exact ⟨Or.inr hwu2, Or.inr hwu2⟩)
      have hs_notC : s ∉ C := fun hsC ↦ by
        rcases hR_C s (Walk.end_mem_support R) hsC with hsa | hsb
        · rw [hsa] at hsT
          rcases hsT with h | h | h
          · exact haA.2.2 (h1C a h ha_C)
          · exact ha_ne2 (h2C a h ha_C)
          · exact haA.2.1 (h3C a h ha_C)
        · rw [hsb] at hsT
          rcases hsT with h | h | h
          · exact hbB.2.1 (h1C b h (hsb ▸ hsC))
          · exact (hsb ▸ hs2eq) (h2C b h (hsb ▸ hsC))
          · exact hbB.2.2 (h3C b h (hsb ▸ hsC))
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha_C
      have hb_notR : b ∉ R.support := fun hbR ↦ by
        obtain ⟨m, hm, hmeq⟩ := (mem_support_walkTake_iff P hk₀.1).mp hbR
        have hmp := (getVert_eq_iff_of_isPath hP_path (by omega) le_rfl).mp
          (hmeq.trans P.getVert_length.symm)
        have hsb : s = b := show P.getVert k₀ = b by
          rw [show k₀ = P.length by omega, P.getVert_length]
        exact hs_notC (hsb ▸ cycleArc_mem_list G hC hi₁ hi₃ hbB.1)
      have hR_Ca : ∀ t ∈ R.support, t ∈ C → t = C[ia]'hia := fun t ht htC ↦
        (hR_C t ht htC).resolve_right fun htb ↦ hb_notR (htb ▸ ht)
      have hne_a1 : ia ≠ i₁ := fun h ↦ haA.2.2 (by subst h; rfl)
      have hne_a3 : ia ≠ i₃ := fun h ↦ haA.2.1 (by subst h; rfl)
      obtain ⟨ka, hka, hka_eq, hka_le⟩ := (cycleArc_mem_support_iff G hC hi₃ hi₁ _).mp haA.1
      obtain rfl : ia = ka := hC.getElem_inj hia hka hka_eq
      have hia_ord : 0 < (i₁ + C.length - ia) % C.length ∧
          (i₁ + C.length - ia) % C.length < (i₂ + C.length - ia) % C.length ∧
          (i₂ + C.length - ia) % C.length < (i₃ + C.length - ia) % C.length := by
        have hpos3a := cyclicDist_pos_of_ne hi₃ hia hne_a3.symm
        have hlt_a1 : (ia + C.length - i₃) % C.length < (i₁ + C.length - i₃) % C.length :=
          lt_of_le_of_ne hka_le fun heq ↦ hne_a1 (cyclicDist_inj hi₃ hia hi₁ heq)
        exact cyclicOrder4_between hi₁ hi₂ hi₃ hia h12_pos h123 hpos3a hlt_a1
      have hu3_not_a2 : C[i₃]'hi₃ ∉ (cycleArc G hC ia i₂ hia hi₂).support := fun hm ↦ by
        obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hia hi₂ _).mp hm
        obtain rfl : i₃ = m := hC.getElem_inj hi₃ hm' heq; omega
      have hclose_a2 : ∀ {v₀ : V} (c : G.Walk v₀ v₀), c.IsCycle → Even c.length →
          (∀ w ∈ c.support, w ∈ (cycleArc G hC ia i₂ hia hi₂).support ∨ w ∈ R.support ∨
            w ∈ π₁.support ∨ w ∈ π₂.support ∨
            (w ∈ π₃.support ∧ w ≠ C[i₃]'hi₃)) → False := fun c hc hce hcs ↦
        not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
          (fun w hw ↦ by
            rcases hcs w hw with h | h | h | h | ⟨h, _⟩
            exacts [hCG1 w (cycleArc_mem_list G hC hia hi₂ h), Or.inl (hR_D w h),
              h1G1 w h, h2G1 w h, (h3D₁ w h).elim (fun hd ↦ Or.inl (hD₁_D hd))
                (fun heq ↦ hCG1 w (heq ▸ List.getElem_mem hi₃))])
          (fun w hw hB ↦ by
            rcases hcs w hw with h | h | h | h | ⟨h, _⟩
            · exact hB.1 (cycleArc_mem_list G hC hia hi₂ h)
            · exact hD_nB1 w (hR_D w h) hB
            · exact h1_nB1 w h hB
            · exact h2_nB1 w h hB
            · exact (h3D₁ w h).elim (fun hd ↦ hD₁_nB1 w hd hB)
                (fun heq ↦ hB.1 (heq ▸ List.getElem_mem hi₃)))
          hu₃N fun hmem ↦ by
            rcases hcs _ hmem with h | h | h | h | ⟨_, hne⟩
            · exact hu3_not_a2 h
            · exact (hR_D _ h).1 (by rcases hsep_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
            · exact hu13.symm (h1C _ h (List.getElem_mem hi₃))
            · exact hu23.symm (h2C _ h (List.getElem_mem hi₃))
            · exact hne rfl
      rcases hsT with hs1 | hs2 | hs3
      · obtain ⟨qL, qR, hqL, hqR, _, hqL_sub, hqR_sub, _, _, hq_spl⟩ := walk_split_at hp₁ hs1
        let pC : G.Walk s (C[i₂]'hi₂) := qL.reverse.append π₂
        have hpC : pC.IsPath := isPath_append_of_support_inter hqL.reverse hp₂ fun t ht1 ht2 ↦
          ht12 t (hqL_sub t (by simpa using ht1)) ht2
        obtain ⟨v₀, c, hc, hce, hcs⟩ := theta_of_tripod_and_two_arcs hC hia hi₁ hi₂
          hia_ord.1 hia_ord.2.1 hs_notC hR_path.reverse hqR hpC
          (fun t ht htC ↦ hR_Ca t (by simpa using ht) htC)
          (fun t ht htC ↦ h1C t (hqR_sub t ht) htC)
          (fun t ht htC ↦ ((Walk.mem_support_append_iff qL.reverse π₂).mp ht).elim
            (fun h ↦ by
              have htu := h1C t (hqL_sub t (by simpa using h)) htC
              have hus : C[i₁]'hi₁ = s :=
                hq_spl _ (htu ▸ by simpa using h) (htu ▸ Walk.end_mem_support qR)
              exact (hs_notC (hus ▸ List.getElem_mem hi₁)).elim)
            (fun h ↦ h2C t h htC))
          (fun t ht1 ht2 ↦ hR_first t (by simpa using ht1) (Or.inl (hqR_sub t ht2)))
          (fun t ht1 ht3 ↦ hR_first t (by simpa using ht1)
            (((Walk.mem_support_append_iff qL.reverse π₂).mp ht3).imp
              (fun h ↦ hqL_sub t (by simpa using h)) (fun h ↦ Or.inl h)))
          (fun t ht2 ht3 ↦ ((Walk.mem_support_append_iff qL.reverse π₂).mp ht3).elim
            (fun h ↦ hq_spl t (by simpa using h) ht2)
            (fun h ↦ hq_spl t (ht12 t (hqR_sub t ht2) h ▸ Walk.start_mem_support qL) ht2))
        refine hclose_a2 c hc hce fun t ht ↦ ?_
        rcases hcs t ht with hA | hR' | h1 | hC'
        · exact Or.inl hA
        · exact Or.inr (Or.inl (by simpa using hR'))
        · exact Or.inr (Or.inr (Or.inl (hqR_sub t h1)))
        · exact ((Walk.mem_support_append_iff qL.reverse π₂).mp hC').elim
            (fun h ↦ Or.inr (Or.inr (Or.inl (hqL_sub t (by simpa using h)))))
            (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h))))
      · obtain ⟨qL, qR, hqL, hqR, _, hqL_sub, hqR_sub, _, _, hq_spl⟩ := walk_split_at hp₂ hs2
        let pB : G.Walk s (C[i₁]'hi₁) := qL.reverse.append π₁
        have hpB : pB.IsPath := isPath_append_of_support_inter hqL.reverse hp₁ fun t ht1 ht2 ↦
          ht12 t ht2 (hqL_sub t (by simpa using ht1))
        obtain ⟨v₀, c, hc, hce, hcs⟩ := theta_of_tripod_and_two_arcs hC hia hi₁ hi₂
          hia_ord.1 hia_ord.2.1 hs_notC hR_path.reverse hpB hqR
          (fun t ht htC ↦ hR_Ca t (by simpa using ht) htC)
          (fun t ht htC ↦ ((Walk.mem_support_append_iff qL.reverse π₁).mp ht).elim
            (fun h ↦ by
              have htu := h2C t (hqL_sub t (by simpa using h)) htC
              have hus : C[i₂]'hi₂ = s :=
                hq_spl _ (htu ▸ by simpa using h) (htu ▸ Walk.end_mem_support qR)
              exact (hs_notC (hus ▸ List.getElem_mem hi₂)).elim)
            (fun h ↦ h1C t h htC))
          (fun t ht htC ↦ h2C t (hqR_sub t ht) htC)
          (fun t ht1 ht2 ↦ hR_first t (by simpa using ht1)
            (((Walk.mem_support_append_iff qL.reverse π₁).mp ht2).elim
              (fun h ↦ Or.inr (Or.inl (hqL_sub t (by simpa using h)))) Or.inl))
          (fun t ht1 ht3 ↦ hR_first t (by simpa using ht1)
            (Or.inr (Or.inl (hqR_sub t ht3))))
          (fun t ht2 ht3 ↦ ((Walk.mem_support_append_iff qL.reverse π₁).mp ht2).elim
            (fun h ↦ hq_spl t (by simpa using h) ht3)
            (fun h ↦ hq_spl t (ht12 t h (hqR_sub t ht3) ▸ Walk.start_mem_support qL) ht3))
        refine hclose_a2 c hc hce fun t ht ↦ ?_
        rcases hcs t ht with hA | hR' | h1 | hC'
        · exact Or.inl hA
        · exact Or.inr (Or.inl (by simpa using hR'))
        · exact ((Walk.mem_support_append_iff qL.reverse π₁).mp h1).elim
            (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl (hqL_sub t (by simpa using h))))))
            (fun h ↦ Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hqR_sub t hC'))))
      · obtain ⟨qL, qR, hqL, hqR, _, hqL_sub, hqR_sub, _, _, hq_spl⟩ := walk_split_at hp₃ hs3
        let pA : G.Walk z (C[ia]'hia) := qL.append R.reverse
        have hpA : pA.IsPath := isPath_append_of_support_inter hqL hR_path.reverse fun t ht1 ht2 ↦
          hR_first t (by simpa using ht2) (Or.inr (Or.inr (hqL_sub t ht1)))
        have hz_notC : z ∉ C := fun h ↦ hzD₁.1 h
        have hqL_neu3 : ∀ t ∈ qL.support, t ≠ C[i₃]'hi₃ := fun t hq heq ↦ by
          have hus : C[i₃]'hi₃ = s :=
            hq_spl _ (heq ▸ hq) (heq ▸ Walk.end_mem_support qR)
          exact hs_notC (hus ▸ List.getElem_mem hi₃)
        obtain ⟨v₀, c, hc, hce, hcs⟩ := theta_of_tripod_and_two_arcs hC hia hi₁ hi₂
          hia_ord.1 hia_ord.2.1 hz_notC hpA hp₁ hp₂
          (fun t ht htC ↦ ((Walk.mem_support_append_iff qL R.reverse).mp ht).elim
            (fun h ↦ (hqL_neu3 t h (h3C t (hqL_sub t h) htC)).elim)
            (fun h ↦ hR_Ca t (by simpa using h) htC))
          h1C h2C
          (fun t ht1 ht2 ↦ ((Walk.mem_support_append_iff qL R.reverse).mp ht1).elim
            (fun h ↦ (ht13 t ht2 (hqL_sub t h)))
            (fun h ↦ by
              have hts := hR_first t (by simpa using h) (Or.inl ht2)
              exact hts.trans (ht13 s (hts ▸ ht2) (hqL_sub s (Walk.end_mem_support qL)))))
          (fun t ht1 ht2 ↦ ((Walk.mem_support_append_iff qL R.reverse).mp ht1).elim
            (fun h ↦ (ht23 t ht2 (hqL_sub t h)))
            (fun h ↦ by
              have hts := hR_first t (by simpa using h) (Or.inr (Or.inl ht2))
              exact hts.trans (ht23 s (hts ▸ ht2) (hqL_sub s (Walk.end_mem_support qL)))))
          ht12
        refine hclose_a2 c hc hce fun t ht ↦ ?_
        rcases hcs t ht with hA | h1 | h2 | h3
        · exact Or.inl hA
        · rcases (Walk.mem_support_append_iff qL R.reverse).mp h1 with hq | hr
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hqL_sub t hq, hqL_neu3 t hq⟩)))
          · exact Or.inr (Or.inl (by simpa using hr))
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · obtain ⟨tb, htb_eq, htb_le⟩ := Walk.mem_support_iff_exists_getVert.mp hbB.1
      have htb0 : tb ≠ 0 := fun h ↦ hbB.2.1 (by rw [← htb_eq, h, Walk.getVert_zero])
      have htbl : tb ≠ A₁₃.length := fun h ↦ hbB.2.2 (by rw [← htb_eq, h, Walk.getVert_length])
      let jb := A₃₁'.length + tb
      have hjb_lt : A₃₁'.length < jb := by omega
      have hjb_le : jb ≤ L'.length := by simp only [L', Walk.length_append, hA₁₃'_len]; omega
      have hjb_eq : L'.getVert jb = b := by
        rw [getVert_append_right A₃₁' A₁₃', walkTake_getVert A₁₃ (by omega), htb_eq]
      refine hbridge_L' hjb_lt hjb_le (P.copy hja_eq.symm hjb_eq.symm)
        ((Walk.isPath_copy ..).mpr hP_path)
        (fun w hw ↦ hP_D w (by rwa [Walk.support_copy] at hw))
        (fun w hw hwL ↦ by
          rw [Walk.support_copy] at hw
          exact (hP_C w hw (hL'_in_C w hwL)).imp (·.trans hja_eq.symm) (·.trans hjb_eq.symm))
        (fun w hw hwP ↦ by
          rw [Walk.support_copy] at hw
          exact (hhit ⟨w, hw, hP₁₂_supp w hwP |>.imp id Or.inl⟩).elim)

private lemma caseA_ordered {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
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
    {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length) (hi₃ : i₃ < C.length)
    (h12_pos : 0 < (i₂ + C.length - i₁) % C.length)
    (h123 : (i₂ + C.length - i₁) % C.length < (i₃ + C.length - i₁) % C.length)
    (hu₁ : C[i₁]'hi₁ ∈ compNeighbors G {v : V | v ∈ C} D₁)
    (hu₂ : C[i₂]'hi₂ ∈ compNeighbors G {v : V | v ∈ C} D₁)
    (hu₃ : C[i₃]'hi₃ ∈ compNeighbors G {v : V | v ∈ C} D₁) : False := by
  classical
  have hne12 : i₁ ≠ i₂ := fun h ↦ by subst h; rw [cyclicDist_self] at h12_pos; omega
  have hne13 : i₁ ≠ i₃ := fun h ↦ by subst h; rw [cyclicDist_self] at h123; omega
  have hne23 : i₂ ≠ i₃ := fun h ↦ by subst h; omega
  have hu12 : C[i₁]'hi₁ ≠ C[i₂]'hi₂ := fun h ↦ hne12 (hC.getElem_inj hi₁ hi₂ h)
  have hu13 : C[i₁]'hi₁ ≠ C[i₃]'hi₃ := fun h ↦ hne13 (hC.getElem_inj hi₁ hi₃ h)
  have hu23 : C[i₂]'hi₂ ≠ C[i₃]'hi₃ := fun h ↦ hne23 (hC.getElem_inj hi₂ hi₃ h)
  obtain ⟨z, π₁, π₂, π₃, hzD₁, hp₁, hp₂, hp₃, h1len, h2len, h3len, h1D₁, h2D₁, h3D₁,
      ht12, ht13, ht23⟩ := exists_tripod_in_comp D₁ hu₁ hu₂ hu₃ hu12 hu13 hu23
  have hz_notC : z ∉ C := fun h ↦ hzD₁.1 h
  have hD₁_D := compVerts_subset_D_of_ne_B1 hG hcut hBD hBsubB₁ hD₁B₁
  have hD₁_nB1 : ∀ w, w ∈ compVerts G {v : V | v ∈ C} D₁ →
      w ∉ compVerts G {v : V | v ∈ C} B₁ := fun w hw hB ↦
    Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁B₁) hw hB
  have hC_of_D1 : ∀ {b : V} (hb : b ∈ C) {p : G.Walk z b},
      (∀ w ∈ p.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = b) →
      (∀ w ∈ p.support, w ∈ C → w = b) ∧
      (∀ w ∈ p.support, w ∉ compVerts G {v : V | v ∈ C} B₁) ∧
      (∀ w ∈ p.support, w ∈ compVerts G {x, y} D ∪ {x, y}) := fun {b} hb {p} hD ↦
    ⟨fun w hw hC' ↦ (hD w hw).resolve_left fun h ↦ h.1 hC',
     fun w hw hB ↦ (hD w hw).elim (fun h ↦ hD₁_nB1 w h hB) fun h ↦ hB.1 (h ▸ hb),
     fun w hw ↦ (hD w hw).elim (fun h ↦ Or.inl (hD₁_D h)) fun h ↦ hCG1 w (h ▸ hb)⟩
  obtain ⟨h1C, h1_nB1, h1G1⟩ := hC_of_D1 (List.getElem_mem hi₁) h1D₁
  obtain ⟨h2C, h2_nB1, h2G1⟩ := hC_of_D1 (List.getElem_mem hi₂) h2D₁
  obtain ⟨h3C, h3_nB1, h3G1⟩ := hC_of_D1 (List.getElem_mem hi₃) h3D₁
  have hsh := cyclicDist_shift hi₁ hi₂ hi₃ h12_pos h123
  have hclose_tri : ∀ {j₁ j₂ j₃ : ℕ} (hj₁ : j₁ < C.length) (hj₂ : j₂ < C.length)
      (hj₃ : j₃ < C.length) (hpos : 0 < (j₂ + C.length - j₁) % C.length)
      (hlt : (j₂ + C.length - j₁) % C.length < (j₃ + C.length - j₁) % C.length)
      {q₁ : G.Walk z (C[j₁]'hj₁)} {q₂ : G.Walk z (C[j₂]'hj₂)} {q₃ : G.Walk z (C[j₃]'hj₃)},
      q₁.IsPath → q₂.IsPath → q₃.IsPath →
      (∀ w ∈ q₁.support, w ∈ C → w = C[j₁]'hj₁) → (∀ w ∈ q₂.support, w ∈ C → w = C[j₂]'hj₂) →
      (∀ w ∈ q₃.support, w ∈ C → w = C[j₃]'hj₃) →
      (∀ w ∈ q₁.support, w ∈ compVerts G {x, y} D ∪ {x, y}) →
      (∀ w ∈ q₂.support, w ∈ compVerts G {x, y} D ∪ {x, y}) →
      (∀ w ∈ q₃.support, w ∈ compVerts G {x, y} D ∪ {x, y}) →
      (∀ w ∈ q₁.support, w ∉ compVerts G {v : V | v ∈ C} B₁) →
      (∀ w ∈ q₂.support, w ∉ compVerts G {v : V | v ∈ C} B₁) →
      (∀ w ∈ q₃.support, w ∉ compVerts G {v : V | v ∈ C} B₁) →
      (∀ w ∈ q₁.support, w ∈ q₂.support → w = z) →
      (∀ w ∈ q₁.support, w ∈ q₃.support → w = z) →
      (∀ w ∈ q₂.support, w ∈ q₃.support → w = z) →
      ∀ {w₀ : V}, w₀ ∈ compNeighbors G {v : V | v ∈ C} B₁ →
      w₀ ≠ C[j₁]'hj₁ → w₀ ≠ C[j₂]'hj₂ → w₀ ≠ C[j₃]'hj₃ →
      w₀ ∉ (cycleArc G hC j₁ j₃ hj₁ hj₃).support → False := by
    intro j₁ j₂ j₃ hj₁ hj₂ hj₃ hpos hlt q₁ q₂ q₃ hq₁ hq₂ hq₃ hq1C hq2C hq3C hq1G hq2G hq3G
      hq1B hq2B hq3B hq12 hq13 hq23 w₀ hw₀N hnw1 hnw2 hnw3 hnotA
    obtain ⟨v₀, c, hc, hce, hcs⟩ := theta_of_tripod_and_two_arcs hC hj₁ hj₂ hj₃ hpos hlt
      hz_notC hq₁ hq₂ hq₃ hq1C hq2C hq3C hq12 hq13 hq23
    refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc hce
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) hw₀N fun hmem ↦ ?_
    · rcases hcs t ht with hA | h1 | h2 | h3
      exacts [hCG1 t (cycleArc_mem_list G hC hj₁ hj₃ hA), hq1G t h1, hq2G t h2, hq3G t h3]
    · rcases hcs t ht with hA | h1 | h2 | h3
      exacts [fun hB ↦ hB.1 (cycleArc_mem_list G hC hj₁ hj₃ hA), hq1B t h1, hq2B t h2, hq3B t h3]
    · rcases hcs _ hmem with hA | h1 | h2 | h3
      exacts [hnotA hA, hnw1 (hq1C _ h1 hw₀N.1), hnw2 (hq2C _ h2 hw₀N.1),
        hnw3 (hq3C _ h3 hw₀N.1)]
  have hN3 : ∀ w ∈ compNeighbors G {v : V | v ∈ C} B₁,
      w = C[i₁]'hi₁ ∨ w = C[i₂]'hi₂ ∨ w = C[i₃]'hi₃ := by
    intro w hwN
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hn1, hn2, hn3⟩
    obtain ⟨iw, hiw, rfl⟩ := List.mem_iff_getElem.mp hwN.1
    have hnot_arc : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
        (b + C.length - a) % C.length < (iw + C.length - a) % C.length →
        C[iw]'hiw ∉ (cycleArc G hC a b ha hb).support := fun ha hb hlt hm ↦ by
      obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC ha hb _).mp hm
      obtain rfl : iw = m := hC.getElem_inj hiw hm' heq; omega
    have hne_w1 : iw ≠ i₁ := fun h ↦ hn1 (by subst h; rfl)
    have hne_w2 : iw ≠ i₂ := fun h ↦ hn2 (by subst h; rfl)
    have hne_w3 : iw ≠ i₃ := fun h ↦ hn3 (by subst h; rfl)
    have hd_w1 : 0 < (iw + C.length - i₁) % C.length := cyclicDist_pos_of_ne hi₁ hiw hne_w1.symm
    have hd_w2 : (iw + C.length - i₁) % C.length ≠ (i₂ + C.length - i₁) % C.length := fun heq ↦
      hne_w2 (cyclicDist_inj hi₁ hiw hi₂ heq)
    have hd_w3 : (iw + C.length - i₁) % C.length ≠ (i₃ + C.length - i₁) % C.length := fun heq ↦
      hne_w3 (cyclicDist_inj hi₁ hiw hi₃ heq)
    by_cases hw3 : (i₃ + C.length - i₁) % C.length < (iw + C.length - i₁) % C.length
    · exact hclose_tri hi₁ hi₂ hi₃ h12_pos h123 hp₁ hp₂ hp₃ h1C h2C h3C h1G1 h2G1 h3G1
        h1_nB1 h2_nB1 h3_nB1 ht12 ht13 ht23 hwN hn1 hn2 hn3 (hnot_arc hi₁ hi₃ hw3)
    · by_cases hw2 : (iw + C.length - i₁) % C.length < (i₂ + C.length - i₁) % C.length
      · have hlt21 : (i₁ + C.length - i₂) % C.length < (iw + C.length - i₂) % C.length := by
          simp only [cyclicDist_eq_ite hi₁ hi₂, cyclicDist_eq_ite hi₁ hiw,
            cyclicDist_eq_ite hi₂ hi₁, cyclicDist_eq_ite hi₂ hiw] at h12_pos hd_w1 hw2 ⊢
          split_ifs at * <;> omega
        exact hclose_tri hi₂ hi₃ hi₁ hsh.1.1 hsh.1.2 hp₂ hp₃ hp₁ h2C h3C h1C h2G1 h3G1 h1G1
          h2_nB1 h3_nB1 h1_nB1 ht23 (fun w h2 h1 ↦ ht12 w h1 h2) (fun w h3 h1 ↦ ht13 w h1 h3)
          hwN hn2 hn3 hn1 (hnot_arc hi₂ hi₁ hlt21)
      · have hlt32 : (i₂ + C.length - i₃) % C.length < (iw + C.length - i₃) % C.length := by
          simp only [cyclicDist_eq_ite hi₁ hi₂, cyclicDist_eq_ite hi₁ hi₃,
            cyclicDist_eq_ite hi₁ hiw, cyclicDist_eq_ite hi₃ hi₂, cyclicDist_eq_ite hi₃ hiw]
            at h12_pos h123 hw3 hw2 hd_w2 hd_w3 ⊢
          split_ifs at * <;> omega
        exact hclose_tri hi₃ hi₁ hi₂ hsh.2.1 hsh.2.2 hp₃ hp₁ hp₂ h3C h1C h2C h3G1 h1G1 h2G1
          h3_nB1 h1_nB1 h2_nB1 (fun w h3 h1 ↦ ht13 w h1 h3) (fun w h3 h2 ↦ ht23 w h2 h3) ht12
          hwN hn3 hn1 hn2 (hnot_arc hi₃ hi₂ hlt32)
  have hnot_out : ∀ {a b c : ℕ} (ha : a < C.length) (hb : b < C.length) (hc : c < C.length),
      0 < (b + C.length - a) % C.length →
      (b + C.length - a) % C.length < (c + C.length - a) % C.length →
      C[c]'hc ∉ (cycleArc G hC a b ha hb).support := fun {a b c} ha hb hc _ hlt hm ↦ by
    obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC ha hb _).mp hm
    obtain rfl : c = m := hC.getElem_inj hc hm' heq; omega
  have hnot_all : ¬ (C[i₁]'hi₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧
      C[i₂]'hi₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧
      C[i₃]'hi₃ ∈ compNeighbors G {v : V | v ∈ C} B₁) := by
    rintro ⟨h1N, h2N, h3N⟩
    have ho1 := odd_of_tripod_arc (D := D) hBsubB₁ hCG1 hCmax hC (fun _ ↦ Iff.rfl) hi₁ hi₂ hne12
      hp₁ hp₂ h1C h2C h1G1 h2G1 h1_nB1 h2_nB1 ht12 h3N hu13.symm hu23.symm
      (hnot_out hi₁ hi₂ hi₃ h12_pos h123)
    have ho2 := odd_of_tripod_arc (D := D) hBsubB₁ hCG1 hCmax hC (fun _ ↦ Iff.rfl) hi₂ hi₃ hne23
      hp₂ hp₃ h2C h3C h2G1 h3G1 h2_nB1 h3_nB1 ht23 h1N hu12 hu13
      (hnot_out hi₂ hi₃ hi₁ hsh.1.1 hsh.1.2)
    have ho3 := odd_of_tripod_arc (D := D) hBsubB₁ hCG1 hCmax hC (fun _ ↦ Iff.rfl) hi₃ hi₁
      hne13.symm hp₃ hp₁ h3C h1C h3G1 h1G1 h3_nB1 h1_nB1 (fun w h3 h1 ↦ ht13 w h1 h3)
      h2N hu23 hu12.symm (hnot_out hi₃ hi₁ hi₂ hsh.2.1 hsh.2.2)
    have hsum : (cycleArc G hC i₁ i₂ hi₁ hi₂).length + (cycleArc G hC i₂ i₃ hi₂ hi₃).length +
        (cycleArc G hC i₃ i₁ hi₃ hi₁).length = C.length := by
      simp only [cycleArc_length, cyclicDist_eq_ite hi₁ hi₂, cyclicDist_eq_ite hi₁ hi₃,
        cyclicDist_eq_ite hi₂ hi₃, cyclicDist_eq_ite hi₃ hi₁] at h12_pos h123 ⊢
      split_ifs at * <;> omega
    rw [Nat.odd_iff] at ho1 ho2 ho3
    rw [Nat.even_iff] at hCeven
    omega
  have hC6 : 6 ≤ C.length := six_le_length_of_even_isCycleList hG.2.1 hC hCeven
  have hCcard2 : 2 ≤ ({v : V | v ∈ C} : Set V).ncard := by
    calc 2 ≤ C.length := by omega
      _ = C.toFinset.card := (List.toFinset_card_of_nodup hC.2.1).symm
      _ = ({v : V | v ∈ C} : Set V).ncard := by
        rw [← Set.ncard_coe_finset C.toFinset]
        congr 1; ext v; simp
  have hB1_2 := two_le_ncard_compNeighbors (clTwoConnected hG) hCcard2 B₁
  have hmiss : ∀ a b m : V,
      (∀ w ∈ compNeighbors G {v : V | v ∈ C} B₁, w = a ∨ w = b ∨ w = m) →
      m ∉ compNeighbors G {v : V | v ∈ C} B₁ →
      (∀ w ∈ compNeighbors G {v : V | v ∈ C} B₁, w = a ∨ w = b) ∧
      a ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧ b ∈ compNeighbors G {v : V | v ∈ C} B₁ := by
    intro a b m hsub hm
    have hsub2 : ∀ w ∈ compNeighbors G {v : V | v ∈ C} B₁, w = a ∨ w = b := fun w hw ↦
      (hsub w hw).imp_right fun h ↦ h.resolve_right fun hwm ↦ hm (hwm ▸ hw)
    have haN : a ∈ compNeighbors G {v : V | v ∈ C} B₁ := by
      by_contra ha
      have hle := Set.ncard_le_ncard (show compNeighbors G {v : V | v ∈ C} B₁ ⊆ {b} from
        fun w hw ↦ (hsub2 w hw).resolve_left fun hwa ↦ ha (hwa ▸ hw)) (Set.toFinite _)
      rw [Set.ncard_singleton] at hle; omega
    have hbN : b ∈ compNeighbors G {v : V | v ∈ C} B₁ := by
      by_contra hb
      have hle := Set.ncard_le_ncard (show compNeighbors G {v : V | v ∈ C} B₁ ⊆ {a} from
        fun w hw ↦ (hsub2 w hw).resolve_right fun hwb ↦ hb (hwb ▸ hw)) (Set.toFinite _)
      rw [Set.ncard_singleton] at hle; omega
    exact ⟨hsub2, haN, hbN⟩
  by_cases h2N : C[i₂]'hi₂ ∈ compNeighbors G {v : V | v ∈ C} B₁
  · by_cases h1N : C[i₁]'hi₁ ∈ compNeighbors G {v : V | v ∈ C} B₁
    · have h3N : C[i₃]'hi₃ ∉ compNeighbors G {v : V | v ∈ C} B₁ := fun h3N ↦
        hnot_all ⟨h1N, h2N, h3N⟩
      obtain ⟨hsub2, h1N', h2N'⟩ := hmiss (C[i₁]'hi₁) (C[i₂]'hi₂) (C[i₃]'hi₃) hN3 h3N
      exact caseA_core hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hD₁B₁
        hi₂ hi₃ hi₁ hsh.1.1 hsh.1.2 hzD₁ hp₂ hp₃ hp₁ h2len h3len h1len h2D₁ h3D₁ h1D₁
        ht23 (fun w h2 h1 ↦ ht12 w h1 h2) (fun w h3 h1 ↦ ht13 w h1 h3)
        (fun w hw ↦ (hsub2 w hw).symm) h2N' h1N'
    · obtain ⟨hsub2, h2N', h3N'⟩ :=
        hmiss (C[i₂]'hi₂) (C[i₃]'hi₃) (C[i₁]'hi₁)
          (fun w hw ↦ by rcases hN3 w hw with h | h | h <;> simp [h]) h1N
      exact caseA_core hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hD₁B₁
        hi₃ hi₁ hi₂ hsh.2.1 hsh.2.2 hzD₁ hp₃ hp₁ hp₂ h3len h1len h2len h3D₁ h1D₁ h2D₁
        (fun w h3 h1 ↦ ht13 w h1 h3) (fun w h3 h2 ↦ ht23 w h2 h3) ht12
        (fun w hw ↦ (hsub2 w hw).symm) h3N' h2N'
  · obtain ⟨hsub2, h1N', h3N'⟩ :=
      hmiss (C[i₁]'hi₁) (C[i₃]'hi₃) (C[i₂]'hi₂)
        (fun w hw ↦ by rcases hN3 w hw with h | h | h <;> simp [h]) h2N
    exact caseA_core hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hD₁B₁
      hi₁ hi₂ hi₃ h12_pos h123 hzD₁ hp₁ hp₂ hp₃ h1len h2len h3len h1D₁ h2D₁ h3D₁
      ht12 ht13 ht23 hsub2 h1N' h3N'

/-- **Subclaim 5.1, Case A**: in the maximal-good-cut / maximal-$B_1$
even-cycle setup, no component $D_1 \ne B_1$ of $G - C$ can satisfy $|N_C(D_1)| \ge 3$. -/
theorem clOneComponent_caseA {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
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
    (h3 : 3 ≤ (compNeighbors G {v : V | v ∈ C} D₁).ncard) : False := by
  obtain ⟨u₁, u₂, u₃, hu₁N, hu₂N, hu₃N, h12, h13, h23⟩ :=
    exists_three_distinct_of_three_le_ncard h3
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hu₁N.1
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hu₂N.1
  obtain ⟨i₃, hi₃, rfl⟩ := List.mem_iff_getElem.mp hu₃N.1
  have hne12 : i₁ ≠ i₂ := fun h ↦ h12 (by subst h; rfl)
  have hne13 : i₁ ≠ i₃ := fun h ↦ h13 (by subst h; rfl)
  have hne23 : i₂ ≠ i₃ := fun h ↦ h23 (by subst h; rfl)
  have hd12 : 0 < (i₂ + C.length - i₁) % C.length := cyclicDist_pos_of_ne hi₁ hi₂ hne12
  have hd13 : 0 < (i₃ + C.length - i₁) % C.length := cyclicDist_pos_of_ne hi₁ hi₃ hne13
  have hdne : (i₂ + C.length - i₁) % C.length ≠ (i₃ + C.length - i₁) % C.length := fun heq ↦
    hne23 (cyclicDist_inj hi₁ hi₂ hi₃ heq)
  rcases lt_or_gt_of_ne hdne with hlt | hlt
  · exact caseA_ordered hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hD₁B₁
      hi₁ hi₂ hi₃ hd12 hlt hu₁N hu₂N hu₃N
  · exact caseA_ordered hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hD₁B₁
      hi₁ hi₃ hi₂ hd13 hlt hu₁N hu₃N hu₂N

end CaseA

end Papers.arxiv_2312_09999
