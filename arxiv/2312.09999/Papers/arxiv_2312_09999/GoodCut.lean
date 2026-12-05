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
public import Papers.arxiv_2312_09999.GoodCutOneComp
public import Papers.arxiv_2312_09999.GoodCutChords
public import Papers.arxiv_2312_09999.GoodCutOneNeighbor
public import Papers.arxiv_2312_09999.GoodCutCycle6
public import Papers.arxiv_2312_09999.GoodCutChordNeighbor

import Papers.arxiv_2312_09999.GoodCutHelpers

/-!
# Claim 5: Structure of Maximal Good $2$-Cuts

Completes the proof of Claim 5 from Section 3 of
Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`): for a maximal good $2$-cut $\{x, y\}$
avoiding $B_0$, the opposite side $G - B$ has construction $T_1(x, y)$ or $T_2(x, y)$ up to
switching at $\{x, y\}$.

## Main declarations

* `clGoodCut`: **Claim 5** — $G - B$ has construction $T_1(x, y)$ or
  $T_2(x, y)$ (up to switching at $\{x, y\}$).

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 408–504.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Completion of Claim 5 -/

section Claim5Proof

/-- **Claim 5**: for a maximal good $2$-cut $\{x, y\}$ avoiding $B_0$, the
opposite side $G - B$ has construction $T_1(x, y)$ or $T_2(x, y)$ (up to switching at
$\{x, y\}$). -/
theorem clGoodCut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard) :
    IsT1Construction G x y (compVerts G {x, y} D) ∨
    IsT2UpToSwitch G x y (compVerts G {x, y} D) := by
  classical
  by_cases hEven : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Even c.length ∧
      ∀ u ∈ c.support, u ∈ compVerts G {x, y} D ∪ {x, y}
  · right
    obtain ⟨C, hC, hCeven, hCG1, B₁, hBsubB₁, hCmax⟩ := exists_evenCycle_maxB1 B D hBD hEven
    have h6 : C.length = 6 :=
      clCycle6 hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    obtain ⟨⟨u₀, hu₀C, w₀, hw₀C, hadj₀, hnot₀⟩, hNX1, hNY1⟩ :=
      clOneChordOneNeighbor hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    -- Symmetric helper on any 6-cycle C' with chord s(C'[1], C'[5]):
    have hfinish_T2 : ∀ (C' : List V) (hC' : IsCycleList G C') (h6' : C'.length = 6)
        (hCG1' : ∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y})
        {B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent}
        (hBsub' : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁')
        (hC'max : ∀ (C'' : List V), IsCycleList G C'' → Even C''.length →
          (∀ v ∈ C'', v ∈ compVerts G {x, y} D ∪ {x, y}) →
          ∀ (B₁'' : (G.induce {v : V | v ∈ C''}ᶜ).ConnectedComponent),
            compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C''} B₁'' →
            (compVerts G {v : V | v ∈ C''} B₁'').ncard ≤
              (compVerts G {v : V | v ∈ C'} B₁').ncard)
        (hadj15 : G.Adj (C'[1]'(by omega)) (C'[5]'(by omega)))
        (hNX1' : (compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartX C').ncard = 1)
        (hNY1' : (compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartY C').ncard = 1),
        IsT2UpToSwitch G x y (compVerts G {x, y} D) := by
      intro C' hC' h6' hCG1' B₁' hBsub' hC'max hadj15 hNX1' hNY1'
      have hC'ev : Even C'.length := ⟨3, by omega⟩
      have hij' : ∀ (i j : ℕ) (hi : i < C'.length) (hj : j < C'.length), i ≠ j →
          C'[i]'hi ≠ C'[j]'hj := fun i j hi hj hne h ↦ hne (hC'.getElem_inj hi hj h)
      have hnot15 : s(C'[1]'(by omega), C'[5]'(by omega)) ∉ cycleEdgeSet C' :=
        not_mem_cycleEdgeSet_of_same_part hC' hC'ev (Or.inr
          ⟨(getElem_mem_cyclePart_iff hC' (by omega)).2.mpr ⟨0, rfl⟩,
           (getElem_mem_cyclePart_iff hC' (by omega)).2.mpr ⟨2, rfl⟩⟩)
      obtain ⟨x_s, hx_s_eq⟩ := Set.ncard_eq_one.mp hNX1'
      obtain ⟨y_s, hy_s_eq⟩ := Set.ncard_eq_one.mp hNY1'
      have hx_sN : x_s ∈ compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartX C' := hx_s_eq ▸ rfl
      have hy_sN : y_s ∈ compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartY C' := hy_s_eq ▸ rfl
      have hxs_ne_ys : x_s ≠ y_s := fun h ↦
        Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC') hx_sN.2 (h ▸ hy_sN.2)
      have hN_eq : compNeighbors G {v : V | v ∈ C'} B₁' = {x_s, y_s} := by
        have hsplit : compNeighbors G {v : V | v ∈ C'} B₁' =
            (compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartX C') ∪
            (compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartY C') := by
          ext v; refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
          exact ((mem_C_iff_mem_X_or_Y v).mp hv.1).imp (⟨hv, ·⟩) (⟨hv, ·⟩)
        rw [hsplit, hx_s_eq, hy_s_eq]; rfl
      have hsep_BC' : ∀ b ∈ compVerts G {x, y} B, ∀ c ∈ C', ∀ p : G.Walk b c,
          ∃ z ∈ p.support, z ∈ ({x_s, y_s} : Set V) := by
        intro b hbB c hcC' p
        obtain ⟨a, t, haB₁, ht_notB₁, hat, _, hts⟩ := exists_boundary_step p
          (P := fun v ↦ v ∈ compVerts G {v : V | v ∈ C'} B₁') (hBsub' hbB) (fun h ↦ h.1 hcC')
        have htC' : t ∈ C' := (mem_compVerts_or_mem_of_adj haB₁ hat).resolve_left ht_notB₁
        have htN : t ∈ compNeighbors G {v : V | v ∈ C'} B₁' := ⟨htC', a, haB₁, hat⟩
        exact ⟨t, hts, hN_eq ▸ htN⟩
      obtain ⟨_, hxy_eq⟩ := sep_B_from_C_implies hG B₀ hcut B D hBD hB₀sub hmax hC' (by omega)
        hxs_ne_ys (fun hB ↦ (hBsub' hB).1 hx_sN.1.1) (fun hB ↦ (hBsub' hB).1 hy_sN.1.1) hsep_BC'
      have hpair_eq : ({x_s, y_s} : Set V) = {x, y} := by
        rcases hxy_eq with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
        · rw [hx_eq, hy_eq]
        · rw [hx_eq, hy_eq, Set.pair_comm]
      have hxC' : x ∈ C' := by
        have hx_in : x ∈ ({x_s, y_s} : Set V) := hpair_eq.symm ▸ Or.inl rfl
        rcases hx_in with rfl | rfl; exacts [hx_sN.1.1, hy_sN.1.1]
      have hyC' : y ∈ C' := by
        have hy_in : y ∈ ({x_s, y_s} : Set V) := hpair_eq.symm ▸ Or.inr rfl
        rcases hy_in with rfl | rfl; exacts [hx_sN.1.1, hy_sN.1.1]
      obtain ⟨hB₁'_eq_B, _⟩ := compVerts_eq_B_of_pair_mem hG hcut hBD hCG1' hBsub' hxC' hyC'
      -- Every edge of G with both endpoints in C' is either a cycle edge of C' or s(C'[1], C'[5]).
      have hadj_C'_iff : ∀ (i j : ℕ) (hi : i < 6) (hj : j < 6),
          G.Adj (C'[i]'(by omega)) (C'[j]'(by omega)) ↔
            j = (i + 1) % 6 ∨ i = (j + 1) % 6 ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
        intro i j hi hj
        constructor
        · intro hadj_ij
          by_cases heC : s(C'[i]'(by omega), C'[j]'(by omega)) ∈ cycleEdgeSet C'
          · obtain ⟨k, hk, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C' _).mp heC
            have hk6 : k < 6 := by omega
            have hmod_k : (k + 1) % C'.length = (k + 1) % 6 := by rw [h6']
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl : i = k := hC'.getElem_inj (by omega) hk h1
              have hj_eq : j = (i + 1) % 6 := by
                have := hC'.getElem_inj (by omega) (Nat.mod_lt _ hC'.pos_length) h2; omega
              exact Or.inl hj_eq
            · obtain rfl : j = k := hC'.getElem_inj (by omega) hk h2
              have hi_eq : i = (j + 1) % 6 := by
                have := hC'.getElem_inj (by omega) (Nat.mod_lt _ hC'.pos_length) h1; omega
              exact Or.inr (Or.inl hi_eq)
          · have hch_eq := clOneChord_unique hG B₀ hcut B D hBD hB₀sub hmax
              hC' hC'ev hCG1' hBsub' hC'max
              (List.getElem_mem (by omega)) (List.getElem_mem (by omega))
              (List.getElem_mem (by omega)) (List.getElem_mem (by omega))
              hadj_ij hadj15 heC hnot15
            rw [Sym2.eq_iff] at hch_eq
            rcases hch_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr (Or.inl ⟨hC'.getElem_inj (by omega) (by omega) h1,
                hC'.getElem_inj (by omega) (by omega) h2⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hC'.getElem_inj (by omega) (by omega) h1,
                hC'.getElem_inj (by omega) (by omega) h2⟩))
        · rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · simpa [h6'] using hC'.2.2 i (by omega)
          · simpa [h6'] using (hC'.2.2 j (by omega)).symm
          · exact hadj15
          · exact hadj15.symm
      -- Show `x_s = C'[0]`: otherwise `C'[0] ∉ N_C(B₁')`, so `{C'[1], C'[5]}` is an adjacent 2-cut
      -- separating `C'[0]` from `B`, hence a good cut equal to `{x, y}`, contradicting `x_s ∈ X`!
      have hxs_0 : x_s = C'[0]'(by omega) := by
        by_contra hne0
        have h0_notN : C'[0]'(by omega) ∉ compNeighbors G {v : V | v ∈ C'} B₁' := by
          rw [hN_eq]; rintro (h | h)
          · exact hne0 h.symm
          · exact Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC')
              ((getElem_mem_cyclePart_iff hC' (by omega)).1.mpr ⟨0, rfl⟩) (h ▸ hy_sN.2)
        have h0_nb : ∀ v, G.Adj (C'[0]'(by omega)) v →
            v ∈ ({C'[1]'(by omega), C'[5]'(by omega)} : Set V) := by
          intro v hadj0
          by_cases hvC' : v ∈ C'
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvC'
            have hj6 : j < 6 := by omega
            have hcases := (hadj_C'_iff 0 j (by decide) hj6).mp hadj0
            interval_cases j <;> simp at hcases ⊢
          · exact (h0_notN ⟨List.getElem_mem (by omega), v,
              all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax hC' hC'ev hCG1' hBsub' hC'max
                hvC', hadj0.symm⟩).elim
        obtain ⟨b₀, hb₀B⟩ := compVerts_nonempty G {x, y} B
        have hb₀_not15 : b₀ ∉ ({C'[1]'(by omega), C'[5]'(by omega)} : Set V) := by
          rintro (rfl | rfl) <;> exact (hBsub' hb₀B).1 (List.getElem_mem (by omega))
        have h0_not15 : C'[0]'(by omega) ∉ ({C'[1]'(by omega), C'[5]'(by omega)} : Set V) := by
          rintro (h | h)
          exacts [hij' 0 1 (by omega) (by omega) (by decide) h,
            hij' 0 5 (by omega) (by omega) (by decide) h]
        have htwo15 : IsTwoCut G (C'[1]'(by omega)) (C'[5]'(by omega)) := by
          refine ⟨hij' 1 5 (by omega) (by omega) (by decide), fun hconn ↦ ?_⟩
          obtain ⟨p⟩ := hconn.preconnected ⟨C'[0]'(by omega), h0_not15⟩ ⟨b₀, hb₀_not15⟩
          cases p with
          | nil =>
            exact (hBsub' hb₀B).1 (List.getElem_mem (by omega : 0 < C'.length))
          | @cons _ w _ hadj _ =>
            exact w.2 (h0_nb w.1 hadj)
        have hgood15 : IsGoodCut G (C'[1]'(by omega)) (C'[5]'(by omega)) :=
          (isGoodCut_iff_adj_or_nontrivial hG htwo15).mpr (Or.inl hadj15)
        have h15_xy := eq_pair_of_isGoodCut_subset_G1 hG B₀ hcut B D hBD hB₀sub hmax
          (hCG1' _ (List.getElem_mem (by omega))) (hCG1' _ (List.getElem_mem (by omega))) hgood15
        have hxs_in_15 : x_s ∈ ({C'[1]'(by omega), C'[5]'(by omega)} : Set V) := by
          have : x_s ∈ ({x, y} : Set V) := hpair_eq ▸ Or.inl rfl
          rcases h15_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact this
          · rwa [Set.pair_comm]
        rcases hxs_in_15 with rfl | rfl
        · exact Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC') hx_sN.2
            ((getElem_mem_cyclePart_iff hC' (by omega)).2.mpr ⟨0, rfl⟩)
        · exact Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC') hx_sN.2
            ((getElem_mem_cyclePart_iff hC' (by omega)).2.mpr ⟨2, rfl⟩)
      -- Show `y_s = C'[3]`: otherwise `y_s ∈ {C'[1], C'[5]}`, so `C'[2]` and `C'[3]` both have
      -- degree 2 and are adjacent!
      have hys_3 : y_s = C'[3]'(by omega) := by
        obtain ⟨jy, hjy, rfl, ho_jy⟩ := hy_sN.2
        obtain ⟨ry, rfl⟩ := ho_jy
        have hry : ry < 3 := by omega
        have hdeg2 : ∀ (k : ℕ) (hk : k < 6),
            k ≠ 0 → 2 * ry + 1 ≠ k → k ≠ 1 → k ≠ 5 → G.degree (C'[k]'(by omega)) = 2 := by
          intro k hk hk0 hkry hk1 hk5
          refine degree_eq_two_of_no_chord_in_cycle hC' (by omega) fun v hadj ↦ ?_
          by_contra hnot_ce
          rcases mem_neighbors_or_chord_of_outside_edge hG B₀ hcut B D hBD hB₀sub hmax
              hC' hC'ev hCG1' hBsub' hC'max (List.getElem_mem (by omega)) hadj hnot_ce
            with hN | ⟨hvC', h1, h2⟩
          · rw [hN_eq, hxs_0] at hN
            rcases hN with h | h
            · exact hk0 (hC'.getElem_inj (by omega) (by omega) h)
            · exact hkry (hC'.getElem_inj (by omega) (by omega) h.symm)
          · have heq := clOneChord_unique hG B₀ hcut B D hBD hB₀sub hmax
              hC' hC'ev hCG1' hBsub' hC'max (List.getElem_mem (by omega)) hvC'
              (List.getElem_mem (by omega)) (List.getElem_mem (by omega))
              h1 hadj15 h2 hnot15
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hk1 (hC'.getElem_inj (by omega) (by omega) h)
            · exact hk5 (hC'.getElem_inj (by omega) (by omega) h)
        interval_cases ry
        · exfalso
          exact not_adj_of_degree_two hG
            (hdeg2 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (hdeg2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simpa [h6'] using hC'.2.2 2 (by omega))
        · rfl
        · exfalso
          exact not_adj_of_degree_two hG
            (hdeg2 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (hdeg2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simpa [h6'] using hC'.2.2 2 (by omega))
      -- Now `x_s = C'[0]`, `y_s = C'[3]`, `{x, y} = {C'[0], C'[3]}`, and `B₁' = B`.
      -- Every vertex outside `C'` lies in `B₁' = B`, so `D = {C'[1], C'[2], C'[4], C'[5]}`.
      have hD_eq : compVerts G {x, y} D =
          {C'[1]'(by omega), C'[2]'(by omega), C'[4]'(by omega), C'[5]'(by omega)} := by
        ext v; constructor
        · intro hvD
          by_cases hvC' : v ∈ C'
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvC'
            have hk6 : k < 6 := by omega
            have hnot_xy : C'[k]'hk ∉ ({C'[0]'(by omega), C'[3]'(by omega)} : Set V) := by
              rw [← hxs_0, ← hys_3, hpair_eq]; exact hvD.1
            interval_cases k
            · exact (hnot_xy (Or.inl rfl)).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact (hnot_xy (Or.inr rfl)).elim
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · have hvB : v ∈ compVerts G {x, y} B :=
              hB₁'_eq_B ▸ all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax
                hC' hC'ev hCG1' hBsub' hC'max hvC'
            exact (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hvB hvD).elim
        · have hmemD : ∀ (k : ℕ) (hk : k < 6), k ≠ 0 → k ≠ 3 →
              C'[k]'(by omega) ∈ compVerts G {x, y} D := by
            intro k hk hk0 hk3
            have hnot_xy : C'[k]'(by omega) ∉ ({x, y} : Set V) := by
              rw [← hpair_eq, hxs_0, hys_3]; rintro (h | h)
              exacts [hk0 (hC'.getElem_inj (by omega) (by omega) h),
                hk3 (hC'.getElem_inj (by omega) (by omega) h)]
            exact (hCG1' _ (List.getElem_mem (by omega))).resolve_right hnot_xy
          rintro (rfl | rfl | rfl | rfl)
          exacts [hmemD 1 (by decide) (by decide) (by decide),
            hmemD 2 (by decide) (by decide) (by decide),
            hmemD 4 (by decide) (by decide) (by decide),
            hmemD 5 (by decide) (by decide) (by decide)]
      -- Build `IsT2Construction G C'[0] C'[3] (compVerts G {x, y} D)` with witnesses
      -- `a = C'[1], b = C'[2], c = C'[4], d = C'[5]`!
      generalize hDset : compVerts G {x, y} D = Dset
      rw [hDset] at hD_eq
      have hT2_03 : IsT2Construction G (C'[0]'(by omega)) (C'[3]'(by omega)) Dset := by
        refine ⟨C'[1]'(by omega), C'[2]'(by omega), C'[4]'(by omega), C'[5]'(by omega), ?_,
          hD_eq, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨?_, ?_, ?_, ?_, hij' 4 5 (by omega) (by omega) (by decide)⟩
          · rintro (h | h | h | h | h)
            exacts [hij' 0 3 (by omega) (by omega) (by decide) h,
              hij' 0 1 (by omega) (by omega) (by decide) h,
              hij' 0 2 (by omega) (by omega) (by decide) h,
              hij' 0 4 (by omega) (by omega) (by decide) h,
              hij' 0 5 (by omega) (by omega) (by decide) h]
          · rintro (h | h | h | h)
            exacts [hij' 3 1 (by omega) (by omega) (by decide) h,
              hij' 3 2 (by omega) (by omega) (by decide) h,
              hij' 3 4 (by omega) (by omega) (by decide) h,
              hij' 3 5 (by omega) (by omega) (by decide) h]
          · rintro (h | h | h)
            exacts [hij' 1 2 (by omega) (by omega) (by decide) h,
              hij' 1 4 (by omega) (by omega) (by decide) h,
              hij' 1 5 (by omega) (by omega) (by decide) h]
          · rintro (h | h)
            exacts [hij' 2 4 (by omega) (by omega) (by decide) h,
              hij' 2 5 (by omega) (by omega) (by decide) h]
        · have h6_mem : ∀ z ∈ ({C'[0]'(by omega), C'[3]'(by omega), C'[1]'(by omega),
              C'[2]'(by omega), C'[4]'(by omega), C'[5]'(by omega)} : Set V),
              ∃ (i : ℕ) (hi : i < 6), z = C'[i]'(by omega) := by
            rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
            exacts [⟨0, by decide, rfl⟩, ⟨3, by decide, rfl⟩, ⟨1, by decide, rfl⟩,
              ⟨2, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
          have hsym_eq : ∀ {i j a b : ℕ} (hi : i < 6) (hj : j < 6) (ha : a < 6) (hb : b < 6),
              s(C'[i]'(by omega), C'[j]'(by omega)) =
                s(C'[a]'(by omega), C'[b]'(by omega)) ↔
                (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
            intro i j a b hi hj ha hb; rw [Sym2.eq_iff]
            exact or_congr
              (and_congr
                ⟨fun h ↦ hC'.getElem_inj (by omega) (by omega) h, fun h ↦ by subst h; rfl⟩
                ⟨fun h ↦ hC'.getElem_inj (by omega) (by omega) h, fun h ↦ by subst h; rfl⟩)
              (and_congr
                ⟨fun h ↦ hC'.getElem_inj (by omega) (by omega) h, fun h ↦ by subst h; rfl⟩
                ⟨fun h ↦ hC'.getElem_inj (by omega) (by omega) h, fun h ↦ by subst h; rfl⟩)
          intro u hu v hv
          obtain ⟨i, hi6, rfl⟩ := h6_mem u hu
          obtain ⟨j, hj6, rfl⟩ := h6_mem v hv
          rw [hadj_C'_iff i j hi6 hj6, Set.mem_insert_iff, Set.mem_insert_iff,
            Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff,
            hsym_eq hi6 hj6 (by decide) (by decide), hsym_eq hi6 hj6 (by decide) (by decide),
            hsym_eq hi6 hj6 (by decide) (by decide), hsym_eq hi6 hj6 (by decide) (by decide),
            hsym_eq hi6 hj6 (by decide) (by decide), hsym_eq hi6 hj6 (by decide) (by decide),
            hsym_eq hi6 hj6 (by decide) (by decide)]
          interval_cases i <;> interval_cases j <;> decide
      rcases hxy_eq with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
      · exact Or.inl (by rw [← hx_eq, ← hy_eq, hxs_0, hys_3]; exact hT2_03)
      · exact Or.inr (by rw [← hx_eq, ← hy_eq, hxs_0, hys_3]; exact hT2_03)
    -- Rotate `C` by `k < 6` so the unique chord becomes `s(C'[1], C'[5])`!
    have hchord_cases := six_cycle_chord_cases hC h6 hu₀C hw₀C hadj₀
      (fun hi hj hadj hnot ↦ clOneChord_even_span hG B₀ hcut B D hBD hB₀sub hmax
        hC hCeven hCG1 hBsubB₁ hCmax hi hj hadj hnot) hnot₀
    have hrot_run : ∀ (k : ℕ),
        G.Adj ((C.rotate k)[1]'(by simp [h6])) ((C.rotate k)[5]'(by simp [h6])) →
        IsT2UpToSwitch G x y (compVerts G {x, y} D) := by
      intro k hadj_rot
      let C' := C.rotate k
      have hC' : IsCycleList G C' := hC.rotate k
      have h6' : C'.length = 6 := by simp [C', h6]
      have hmem' : ∀ v : V, v ∈ C' ↔ v ∈ C := fun _ ↦ List.mem_rotate
      obtain ⟨B₁', hB₁'V, hB₁'N⟩ := transport_cycle_comp hmem' B₁
      have hNX1' : (compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartX C').ncard = 1 ∧
          (compNeighbors G {v : V | v ∈ C'} B₁' ∩ cyclePartY C').ncard = 1 := by
        rcases Nat.even_or_odd k with hek | ⟨rk, rfl⟩
        · obtain ⟨hX', hY'⟩ := cyclePart_rotate_even hC hCeven hek
          exact ⟨by rwa [hB₁'N, hX'], by rwa [hB₁'N, hY']⟩
        · have hrot_eq : C.rotate (2 * rk + 1) = (C.rotate (2 * rk)).rotate 1 := by
            rw [List.rotate_rotate]
          obtain ⟨hX0, hY0⟩ := cyclePart_rotate_even hC hCeven (⟨rk, by omega⟩ : Even (2 * rk))
          obtain ⟨hX1, hY1⟩ := cyclePart_rotate_one (hC.rotate (2 * rk)) (by simpa using hCeven)
          have hX' : cyclePartX C' = cyclePartY C := by
            dsimp only [C']; rw [hrot_eq, hX1, hY0]
          have hY' : cyclePartY C' = cyclePartX C := by
            dsimp only [C']; rw [hrot_eq, hY1, hX0]
          exact ⟨by rwa [hB₁'N, hX'], by rwa [hB₁'N, hY']⟩
      exact hfinish_T2 C' hC' h6' (fun v hv ↦ hCG1 v ((hmem' v).mp hv))
        (hB₁'V.symm ▸ hBsubB₁)
        (fun C'' hC'' hC''ev hC''G1 B₁'' hsub'' ↦ by
          rw [hB₁'V]; exact hCmax C'' hC'' hC''ev hC''G1 B₁'' hsub'')
        hadj_rot hNX1'.1 hNX1'.2
    have hadj_of_sym2 : ∀ {a b : V}, s(u₀, w₀) = s(a, b) → G.Adj a b := by
      intro a b h; rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hadj₀, hadj₀.symm]
    rcases hchord_cases with hch | hch | hch | hch | hch | hch
    · -- s(C[0], C[2]): rotate by 3 -> C'[1] = C[4]? Wait: (1 + 3)%6 = 4, (5 + 3)%6 = 2! No:
      -- we want {1+k, 5+k} mod 6 = {0, 2}: k = 1 gives (1+1)%6 = 2, (5+1)%6 = 0!
      exact hrot_run 1 (by
        simpa [List.getElem_rotate, h6] using (hadj_of_sym2 hch).symm)
    · -- s(C[0], C[4]): k = 5 gives (1+5)%6 = 0, (5+5)%6 = 4!
      exact hrot_run 5 (by
        simpa [List.getElem_rotate, h6] using hadj_of_sym2 hch)
    · -- s(C[2], C[4]): k = 3 gives (1+3)%6 = 4, (5+3)%6 = 2!
      exact hrot_run 3 (by
        simpa [List.getElem_rotate, h6] using (hadj_of_sym2 hch).symm)
    · -- s(C[1], C[3]): k = 2 gives (1+2)%6 = 3, (5+2)%6 = 1!
      exact hrot_run 2 (by
        simpa [List.getElem_rotate, h6] using (hadj_of_sym2 hch).symm)
    · -- s(C[1], C[5]): k = 0!
      exact hrot_run 0 (by simpa [List.getElem_rotate, h6] using hadj_of_sym2 hch)
    · -- s(C[3], C[5]): k = 4 gives (1+4)%6 = 5, (5+4)%6 = 3!
      exact hrot_run 4 (by
        simpa [List.getElem_rotate, h6] using (hadj_of_sym2 hch).symm)
  · exact Or.inl (clGoodCut_noEvenCycle hG B₀ hcut B D hBD hB₀sub hmax hEven)

end Claim5Proof

end Papers.arxiv_2312_09999
