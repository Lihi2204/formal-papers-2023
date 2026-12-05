module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.SecondFundamentalV1

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Dual-Chain Even-Length Lemma and Kempe Path Extraction (`thm:twoChainsEven`)

Formalizes Lemma `thm:twoChainsEven`, R-tiling insertion (`mpgRTiling_insert_deleteEdge`),
even-length Kempe path extraction (`exists_even_path_of_rTilingStar_deleteEdge_of_ep`,
`rgb_path_deleteEdge_of_ep`), and color-component switching (`switch_color_eq`) from Section 12
of `arXiv:2309.09999v1`.

## Main declarations

* `Papers.«arxiv-2309.09999».two_chains_even_length` (`thm:twoChainsEven`)
* `Papers.«arxiv-2309.09999».mpgRTiling_insert_deleteEdge`
* `Papers.«arxiv-2309.09999».exists_even_path_of_rTilingStar_deleteEdge_of_ep`
* `Papers.«arxiv-2309.09999».switch_color_eq`
* `Papers.«arxiv-2309.09999».rgb_path_deleteEdge_of_ep`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section SecondFundamentalV2Pre

variable {V : Type*}

/-- **Lemma `thm:twoChainsEven`**: on One Piece (`IsSemiMPG M d_out n`) with `T_rgb : RGBTiling`,
if two vertices `α` and `β` are joined by both a `c₁`-colored walk `P₁` and a `c₂`-colored walk
`P₂` for distinct colors `c₁ ≠ c₂`, then **both** `P₁.length` and `P₂.length` are even! -/
theorem two_chains_even_length [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (T_rgb : RGBTiling M d_out)
    {c₁ c₂ : EdgeColor} (hc : c₁ ≠ c₂) {α β : V}
    (P₁ : (T_rgb.colorGraph c₁).Walk α β) (P₂ : (T_rgb.colorGraph c₂).Walk α β) :
    Even P₁.length ∧ Even P₂.length := by
  have hwalk_even : ∀ {ca cb : EdgeColor}, ca ≠ cb →
      ∀ {u v : V} (Qa : (T_rgb.colorGraph ca).Walk u v) (Qb : (T_rgb.colorGraph cb).Walk u v),
        Even Qb.length := by
    intro ca cb hcab u₀ v₀ Qa Qb
    obtain ⟨_, ga, hga⟩ :=
      (isGrandRTiling_iff G _).mp (hM.isGrandRTiling (T_rgb.isRTiling_colorSet ca))
    have hQa_edge : (edgeSubgraph G (T_rgb.colorSet ca)).Reachable u₀ v₀ :=
      ⟨Qa.map ⟨id, fun h ↦ by
        have h' := (T_rgb.colorGraph_adj ca _ _).mp h
        exact (edgeSubgraph_adj).mpr ⟨h'.1, (RGBTiling.mem_colorSet T_rgb ca _).mpr h'⟩⟩⟩
    have hsame : ga u₀ = ga v₀ := same_part_of_reachable_edgeSubgraph hga hQa_edge
    let Qb_G : G.Walk u₀ v₀ := Qb.map ⟨id, fun h ↦ (T_rgb.colorGraph_adj cb _ _).mp h |>.1⟩
    have hcnt : walkEdgeCount (T_rgb.colorSet ca)ᶜ Qb_G = Qb.length := by
      clear hsame Qa hQa_edge
      induction Qb with
      | nil => simp [Qb_G]
      | @cons u v w huv q ih =>
        classical
        have huv' := (T_rgb.colorGraph_adj cb u v).mp huv
        have hnot : s(u, v) ∈ (T_rgb.colorSet ca)ᶜ := fun hmem ↦
          hcab (((RGBTiling.mem_colorSet T_rgb ca _).mp hmem).2.symm.trans huv'.2)
        change walkEdgeCount (T_rgb.colorSet ca)ᶜ
            (Walk.cons huv'.1 (q.map ⟨id, fun h ↦ (T_rgb.colorGraph_adj cb _ _).mp h |>.1⟩)) =
          q.length + 1
        rw [walkEdgeCount_cons]
        simp only [hnot, ↓reduceIte]
        rw [ih, add_comm]
    have hev := (even_walk_nonT_iff_same_part hga Qb_G).mpr hsame
    rwa [hcnt] at hev
  exact ⟨hwalk_even hc.symm P₂ P₁, hwalk_even hc P₁ P₂⟩

/-- Extending a perfect R-tiling `T_r` on `Q = M - {e}` by inserting `e = s(a, b)` yields an
`IsMPGRTiling M (insert s(a, b) T_r)`. -/
theorem mpgRTiling_insert_deleteEdge [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) {T_r : Set (Sym2 V)}
    (hT_R : IsRTiling (deleteEdge hM.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three
        (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀) T_r)
    (h_outer : ∀ k : Fin 4,
      outerQuadEdge (deleteEdge hM.2.1 M d₀
        (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
        (deleteEdgeOuterDart hM d₀) k ∉ T_r) :
    IsMPGRTiling M (insert s(d₀.fst, d₀.snd) T_r) := by
  let h3 := isVertexConnected_three_of_isMPG hM hcard4
  let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
  let Q := deleteEdge hM.2.1 M d₀ h2_del
  let d_out := deleteEdgeOuterDart hM d₀
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  obtain ⟨hi0, hi1, hi2, hi3⟩ := deleteEdge_step0 hM hcard4 d₀
  let T' : Set (Sym2 V) := insert s(d₀.fst, d₀.snd) T_r
  have htri_face : ∀ x : G.Dart, (M.facePerm ^ 3) x = x := fun x ↦ by
    have h : (M.facePerm ^ Function.minimalPeriod M.facePerm x) x = x := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := x)
    rwa [hM.2.2 x] at h
  have hrot_tri : ∀ {x d : G.Dart}, M.SameFace d x →
      s(x.fst, x.snd) ∈ T' →
      s((M.facePerm x).fst, (M.facePerm x).snd) ∉ T' →
      s(((M.facePerm ^ 2) x).fst, ((M.facePerm ^ 2) x).snd) ∉ T' →
      (s(d.fst, d.snd) ∈ T' ∧
        s((M.facePerm d).fst, (M.facePerm d).snd) ∉ T' ∧
        s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∉ T') ∨
      (s(d.fst, d.snd) ∉ T' ∧
        s((M.facePerm d).fst, (M.facePerm d).snd) ∈ T' ∧
        s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∉ T') ∨
      (s(d.fst, d.snd) ∉ T' ∧
        s((M.facePerm d).fst, (M.facePerm d).snd) ∉ T' ∧
        s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) ∈ T') := by
    intro x d hsf h0 h1 h2
    obtain ⟨i, hi3', rfl⟩ := (sameFace_iff_exists_lt_minimalPeriod M x d).mp hsf.symm
    rw [hM.2.2 x] at hi3'
    have hfix := htri_face x
    have h3x : M.facePerm (M.facePerm (M.facePerm x)) = x := by
      simpa only [pow_succ', pow_two, Perm.mul_apply, pow_zero, Perm.one_apply] using hfix
    rcases i with _ | _ | _ | _
    · simp only [pow_zero, Perm.one_apply]; exact Or.inl ⟨h0, h1, h2⟩
    · have hp1 : M.facePerm ((M.facePerm ^ 1) x) = (M.facePerm ^ 2) x := by
        rw [pow_one, pow_two, Perm.mul_apply]
      have hp2 : (M.facePerm ^ 2) ((M.facePerm ^ 1) x) = x := by
        rw [pow_one, pow_two, Perm.mul_apply, h3x]
      rw [hp1, hp2]; exact Or.inr (Or.inr ⟨by rwa [pow_one], h2, h0⟩)
    · have hp1 : M.facePerm ((M.facePerm ^ 2) x) = x := by
        rw [pow_two, Perm.mul_apply, h3x]
      have hp2 : (M.facePerm ^ 2) ((M.facePerm ^ 2) x) = M.facePerm x := by
        rw [pow_two, Perm.mul_apply, ← pow_two M.facePerm, hp1]
      rw [hp1, hp2]; exact Or.inr (Or.inl ⟨h2, h0, h1⟩)
    · omega
  refine ⟨fun e he ↦ ?_, fun d ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp he with rfl | hmem
    · exact d₀.adj
    · exact edgeSet_mono (deleteEdges_le _) (hT_R.subset_edgeSet hmem)
  · by_cases hsf0 : M.SameFace d d₀
    · apply hrot_tri hsf0 (Set.mem_insert _ _)
      · intro hmem
        have hnot1 : s(d₀.snd, (M.facePerm d₀).snd) ∉ T_r := hquad.2.2.1 ▸ h_outer 2
        rw [M.facePerm_fst d₀] at hmem
        rcases Set.mem_insert_iff.mp hmem with heq | hmem
        · have h2 := (ediamond_outer_adjs hM d₀).2.2.2
          exact (ne_edge_of_adj_third h2.2.symm h2.1).2 (by simpa [Sym2.eq_swap] using heq)
        · exact hnot1 hmem
      · intro hmem
        have hnot2 : s((M.facePerm d₀).snd, d₀.fst) ∉ T_r := hquad.2.2.2 ▸ h_outer 3
        have hf2 : ((M.facePerm ^ 2) d₀).fst = (M.facePerm d₀).snd := by
          rw [pow_two, Perm.mul_apply, M.facePerm_fst]
        have hs2 : ((M.facePerm ^ 2) d₀).snd = d₀.fst := by
          have h3d : M.facePerm (M.facePerm (M.facePerm d₀)) = d₀ := by
            simpa only [pow_succ', pow_two, Perm.mul_apply, pow_zero, Perm.one_apply]
              using htri_face d₀
          rw [pow_two, Perm.mul_apply, ← M.facePerm_fst, h3d]
        rw [hf2, hs2] at hmem
        rcases Set.mem_insert_iff.mp hmem with heq | hmem
        · have h2 := (ediamond_outer_adjs hM d₀).2.2.2
          exact (ne_edge_of_adj_third h2.2.symm h2.1).1 (by simpa [Sym2.eq_swap] using heq)
        · exact hnot2 hmem
    · by_cases hsfS : M.SameFace d d₀.symm
      · have hsym_mem : s(d₀.symm.fst, d₀.symm.snd) ∈ T' := by
          rw [show s(d₀.symm.fst, d₀.symm.snd) = s(d₀.fst, d₀.snd) from Sym2.eq_swap]
          exact Set.mem_insert _ _
        apply hrot_tri hsfS hsym_mem
        · intro hmem
          have hnot0 : s(d₀.fst, (M.facePerm d₀.symm).snd) ∉ T_r := hquad.1 ▸ h_outer 0
          rw [M.facePerm_fst d₀.symm] at hmem
          rcases Set.mem_insert_iff.mp hmem with heq | hmem
          · have h2 := (ediamond_outer_adjs hM d₀).2
            exact (ne_edge_of_adj_third h2.1 h2.2.1.symm).1 heq
          · exact hnot0 hmem
        · intro hmem
          have hnot1 : s((M.facePerm d₀.symm).snd, d₀.snd) ∉ T_r := hquad.2.1 ▸ h_outer 1
          have hf2 : ((M.facePerm ^ 2) d₀.symm).fst = (M.facePerm d₀.symm).snd := by
            rw [pow_two, Perm.mul_apply, M.facePerm_fst]
          have hs2 : ((M.facePerm ^ 2) d₀.symm).snd = d₀.snd := by
            have h3s : M.facePerm (M.facePerm (M.facePerm d₀.symm)) = d₀.symm := by
              simpa only [pow_succ', pow_two, Perm.mul_apply, pow_zero, Perm.one_apply]
                using htri_face d₀.symm
            rw [pow_two, Perm.mul_apply, ← M.facePerm_fst, h3s]; rfl
          rw [hf2, hs2] at hmem
          rcases Set.mem_insert_iff.mp hmem with heq | hmem
          · have h2 := (ediamond_outer_adjs hM d₀).2
            exact (ne_edge_of_adj_third h2.1 h2.2.1.symm).2 heq
          · exact hnot1 hmem
      · have hnot_d₀ : d ≠ d₀ ∧ d ≠ d₀.symm :=
          ⟨fun h ↦ hsf0 (h ▸ M.sameFace_refl d₀), fun h ↦ hsfS (h ▸ M.sameFace_refl d₀.symm)⟩
        let dH := dartLiftDeleteEdge d₀ d hnot_d₀.1 hnot_d₀.2
        have hdH_inc : dartInclDeleteEdge d₀ dH = d :=
          dartInclDeleteEdge_dartLiftDeleteEdge d₀ d hnot_d₀.1 hnot_d₀.2
        have hnot_out : ¬ Q.SameFace dH d_out := by
          intro hsfQ
          obtain ⟨k, hk⟩ := (sameFace_iff_exists_outerQuad hQ dH).mp hsfQ
          have hinc : dartInclDeleteEdge d₀ ((Q.facePerm ^ k.1) d_out) = d := by
            rw [hk]; exact hdH_inc
          fin_cases k
          · simp only [pow_zero, Perm.one_apply] at hinc
            rw [hi0] at hinc
            exact hsfS (hinc ▸ M.sameFace_symm ⟨1, by rw [zpow_one]⟩)
          · simp only [pow_one] at hinc
            rw [hi1] at hinc
            exact hsfS (hinc ▸ M.sameFace_symm ⟨2, rfl⟩)
          · change dartInclDeleteEdge d₀ ((Q.facePerm ^ 2) d_out) = d at hinc
            rw [hi2] at hinc
            exact hsf0 (hinc ▸ M.sameFace_symm ⟨1, by rw [zpow_one]⟩)
          · change dartInclDeleteEdge d₀ ((Q.facePerm ^ 3) d_out) = d at hinc
            rw [hi3] at hinc
            exact hsf0 (hinc ▸ M.sameFace_symm ⟨2, rfl⟩)
        have hpow_inner : ∀ k : ℕ, dartInclDeleteEdge d₀ ((Q.facePerm ^ k) dH) =
            (M.facePerm ^ k) d := by
          intro k
          induction k with
          | zero => rw [pow_zero, Perm.one_apply, pow_zero, Perm.one_apply, hdH_inc]
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, dartInclDeleteEdge_deleteEdge_facePerm_of_ne]
            · rw [ih, ← Perm.mul_apply, ← pow_succ']
            · rw [ih, ← Perm.mul_apply, ← pow_succ']
              exact fun h ↦ hsf0 ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h]⟩
            · rw [ih, ← Perm.mul_apply, ← pow_succ']
              exact fun h ↦ hsfS ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h]⟩
        have huniq := hT_R.inner_unique dH hnot_out
        have he_eq : ∀ k : ℕ,
            s(((Q.facePerm ^ k) dH).fst, ((Q.facePerm ^ k) dH).snd) =
              s(((M.facePerm ^ k) d).fst, ((M.facePerm ^ k) d).snd) := fun k ↦ by
          rw [← dartInclDeleteEdge_fst d₀ ((Q.facePerm ^ k) dH),
            ← dartInclDeleteEdge_snd d₀ ((Q.facePerm ^ k) dH), hpow_inner k]
        have he0 := he_eq 0; simp only [pow_zero, Perm.one_apply] at he0
        have he1 := he_eq 1; simp only [pow_one] at he1
        have he2 := he_eq 2
        have hmem_T' : ∀ x : G.Dart, M.SameFace x d →
            (s(x.fst, x.snd) ∈ T' ↔ s(x.fst, x.snd) ∈ T_r) := by
          intro x hsf_x
          refine ⟨fun hx ↦ ?_, Set.mem_insert_of_mem _⟩
          rcases Set.mem_insert_iff.mp hx with heq | hmem
          · exfalso
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact hsf0 ((Dart.ext x d₀ (Prod.ext h1 h2')) ▸ hsf_x).symm
            · exact hsfS ((Dart.ext x d₀.symm (Prod.ext h1 h2')) ▸ hsf_x).symm
          · exact hmem
        have h0' := hmem_T' d (M.sameFace_refl d)
        have h1' := hmem_T' (M.facePerm d) (M.sameFace_symm ⟨1, by rw [zpow_one]⟩)
        have h2' := hmem_T' ((M.facePerm ^ 2) d) (M.sameFace_symm ⟨2, rfl⟩)
        dsimp only [T'] at h0' h1' h2'
        rw [he0, he1, he2] at huniq
        rcases huniq with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨h0'.mpr a, mt h1'.mp b, mt h2'.mp c⟩
        · exact Or.inr (Or.inl ⟨mt h0'.mp a, h1'.mpr b, mt h2'.mp c⟩)
        · exact Or.inr (Or.inr ⟨mt h0'.mp a, mt h1'.mp b, h2'.mpr c⟩)

/-- Every perfect single-color tiling `T_r ∈ RT0r` on `EP - {e}` contains an even simple path of
length `≥ 2` joining `d₀.fst` and `d₀.snd`. -/
lemma exists_even_path_of_rTilingStar_deleteEdge_of_ep [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {T_r : Set (Sym2 V)}
    (hT_star : IsRTilingStar (deleteEdge hEP.isMPG.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three
        (isVertexConnected_three_of_isMPG hEP.isMPG
          (by have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega))
        d₀.fst d₀.snd)) (deleteEdgeOuterDart hEP.isMPG d₀) T_r)
    (h_outer : ∀ k : Fin 4,
      outerQuadEdge (deleteEdge hEP.isMPG.2.1 M d₀
        (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hEP.isMPG
            (by have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega))
          d₀.fst d₀.snd)) (deleteEdgeOuterDart hEP.isMPG d₀) k ∉ T_r) :
    ∃ P : (edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) T_r).Walk d₀.fst d₀.snd,
      P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  classical
  have hM := hEP.isMPG
  have hcard4 : 4 ≤ Nat.card V := by
    have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega
  let H := G.deleteEdges {s(d₀.fst, d₀.snd)}
  rw [isRTilingStar_iff] at hT_star
  obtain ⟨hT_R, hT_bip⟩ := hT_star
  let T' : Set (Sym2 V) := insert s(d₀.fst, d₀.snd) T_r
  have hT'_mpg : IsMPGRTiling M T' := mpgRTiling_insert_deleteEdge hM hcard4 d₀ hT_R h_outer
  have hnot_bip : ¬ (edgeSubgraph G T').Colorable 2 := fun hbip ↦
    hEP.not_colorable_four
      ((hM.colorable_four_iff_exists_mpgRTilingStar).mpr ⟨T', (isMPGRTilingStar_iff M T').mpr
        ⟨hT'_mpg, hbip⟩⟩)
  have h_ex_odd_cyc : ∃ (u : V) (p : (edgeSubgraph G T').Walk u u), p.IsCycle ∧ Odd p.length := by
    by_contra hnone
    push Not at hnone
    exact hnot_bip (colorable_two_iff_no_odd_cycle.mpr hnone)
  obtain ⟨u, cyc, hcyc, hodd⟩ := h_ex_odd_cyc
  have hmap_H : ∀ {a b : V} (q : (edgeSubgraph G T').Walk a b),
      (∀ e ∈ q.edges, e ≠ s(d₀.fst, d₀.snd)) →
      ∃ q' : (edgeSubgraph H T_r).Walk a b,
        q'.length = q.length ∧ q'.support = q.support ∧ q'.edges = q.edges := by
    intro a b q hq
    induction q with
    | nil => exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x y z hxy q₁ ih =>
      have hne_xy : s(x, y) ≠ s(d₀.fst, d₀.snd) := hq _ (by simp)
      obtain ⟨q₁', hl, hs, he⟩ := ih (fun e he' ↦ hq e (by simp [he']))
      have hxy' := (edgeSubgraph_adj).mp hxy
      have hadj : (edgeSubgraph H T_r).Adj x y :=
        (edgeSubgraph_adj).mpr ⟨deleteEdge_adj_of_ne d₀ hxy'.1 hne_xy,
          (Set.mem_insert_iff.mp hxy'.2).resolve_left hne_xy⟩
      exact ⟨.cons hadj q₁', by simp [hl], by simp [hs], by simp [he]⟩
  have hed_in_cyc : s(d₀.fst, d₀.snd) ∈ cyc.edges := by
    by_contra hno
    obtain ⟨p, hl, hs, he⟩ := hmap_H cyc fun e he' hEq ↦ hno (hEq ▸ he')
    have hp_cyc : p.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨by rw [Walk.isTrail_def, he]; exact hcyc.isTrail.edges_nodup, ?_, ?_⟩
      · intro hnil; rw [hnil] at hl
        have h3 := hcyc.three_le_length; simp only [Walk.length_nil] at hl; omega
      · have hsup := hcyc.support_nodup
        cases p with
        | nil =>
          have h3 := hcyc.three_le_length; simp only [Walk.length_nil] at hl; omega
        | cons _ _ =>
          cases cyc with
          | nil => exact absurd hcyc.ne_nil (by simp)
          | cons _ _ =>
            have htail := congrArg List.tail hs
            simp only [Walk.support_cons, List.tail_cons] at hsup htail ⊢
            rwa [htail]
    exact (Nat.not_odd_iff_even.mpr (hl ▸ even_length_of_colorable_two hT_bip p)) hodd
  have hmem_a : d₀.fst ∈ cyc.support := Walk.fst_mem_support_of_mem_edges cyc hed_in_cyc
  let c₁ := cyc.rotate d₀.fst hmem_a
  have hc₁_cyc : c₁.IsCycle := hcyc.rotate hmem_a
  have hadj_c₁ : c₁.toSubgraph.Adj d₀.fst d₀.snd :=
    Walk.adj_toSubgraph_iff_mem_edges.mpr ((cyc.rotate_edges d₀.fst hmem_a).mem_iff.mpr hed_in_cyc)
  obtain ⟨c₂, hc₂_cyc, hc₂_snd, hc₂_verts⟩ :=
    Walk.IsCycle.exists_isCycle_snd_verts_eq hc₁_cyc hadj_c₁
  rcases c₂ with _ | ⟨hd1, rest⟩
  · simp at hc₂_cyc
  · change (Walk.cons hd1 rest).snd = d₀.snd at hc₂_snd
    rw [Walk.snd_cons] at hc₂_snd
    subst hc₂_snd
    have hrest_path : rest.IsPath := by simpa using hc₂_cyc.isPath_tail
    have hno_ed : s(d₀.fst, d₀.snd) ∉ rest.edges := by
      have hnd := hc₂_cyc.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hlen_c₂ : (Walk.cons hd1 rest).length = c₁.length := by
      have h1 : (Walk.cons hd1 rest).toSubgraph.verts.ncard = c₁.toSubgraph.verts.ncard :=
        congrArg Set.ncard hc₂_verts
      have hlen_tail : ∀ {x : V} (q : (edgeSubgraph G T').Walk x x), q.IsCycle →
          q.toSubgraph.verts.ncard = q.length := by
        intro x q hq
        rw [Walk.verts_toSubgraph]
        cases q with
        | nil => simp at hq
        | cons hxq qt =>
          have hnd : qt.support.Nodup := by simpa using hq.isPath_tail.support_nodup
          have hset : ({v | v ∈ (Walk.cons hxq qt).support} : Set V) = ↑qt.support.toFinset := by
            ext v
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, Walk.support_cons,
              List.mem_cons]
            exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ Walk.end_mem_support qt) id, Or.inr⟩
          rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd,
            Walk.length_cons, Walk.length_support]
      rwa [hlen_tail _ hc₂_cyc, hlen_tail _ hc₁_cyc] at h1
    have hodd_c₂ : Odd (Walk.cons hd1 rest).length := by rw [hlen_c₂]; simpa [c₁] using hodd
    have h3_c₂ : 3 ≤ (Walk.cons hd1 rest).length := hc₂_cyc.three_le_length
    let rest_ab : (edgeSubgraph G T').Walk d₀.fst d₀.snd := rest.reverse
    have hrest_ab_path : rest_ab.IsPath := hrest_path.reverse
    have hrest_ab_no_ed : s(d₀.fst, d₀.snd) ∉ rest_ab.edges := by
      simpa [rest_ab, Walk.edges_reverse] using hno_ed
    obtain ⟨P, hlP, hsP, _⟩ := hmap_H rest_ab fun e he hEq ↦ hrest_ab_no_ed (hEq ▸ he)
    refine ⟨P, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, hsP]; exact hrest_ab_path.support_nodup
    · rw [hlP]; simp only [rest_ab, Walk.length_reverse]
      rw [Walk.length_cons] at hodd_c₂
      obtain ⟨k, hk⟩ := hodd_c₂; exact ⟨k, by omega⟩
    · rw [hlP]; simp only [rest_ab, Walk.length_reverse]
      rw [Walk.length_cons] at h3_c₂; omega

/-- Switching the Klein potential `φ` by `c.toKlein` on the `c`-colored Kempe component of `v₀`
produces a valid `RGBTiling` preserving the `c`-colored edge set. -/
lemma switch_color_eq {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    (hQ : IsSemiMPG Q d_out 4) (T : RGBTiling Q d_out) (v₀ : V) (c : EdgeColor)
    {φ : V → ZMod 2 × ZMod 2}
    (hφ : ∀ ⦃u v : V⦄, G.Adj u v → φ v - φ u = (T.color s(u, v)).toKlein) :
    ∃ (T' : RGBTiling Q d_out) (φ' : V → ZMod 2 × ZMod 2),
      (∀ x, ((T.colorGraph c).Reachable v₀ x → φ' x = φ x + c.toKlein) ∧
            (¬ (T.colorGraph c).Reachable v₀ x → φ' x = φ x)) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → φ' y - φ' x = (T'.color s(x, y)).toKlein) ∧
      (∀ ⦃x y : V⦄, G.Adj x y →
        (T'.color s(x, y) = c ↔ T.color s(x, y) = c)) := by
  classical
  let φ' : V → ZMod 2 × ZMod 2 := fun x ↦
    if (T.colorGraph c).Reachable v₀ x then φ x + c.toKlein else φ x
  have hφ'_spec : ∀ x, ((T.colorGraph c).Reachable v₀ x → φ' x = φ x + c.toKlein) ∧
      (¬ (T.colorGraph c).Reachable v₀ x → φ' x = φ x) := fun x ↦
    ⟨fun h ↦ by simp only [φ', h, ↓reduceIte], fun h ↦ by simp only [φ', h, ↓reduceIte]⟩
  have hvalid : ∀ ⦃x y : V⦄, G.Adj x y → φ' x ≠ φ' y := by
    intro x y hxy heq
    have hdiff := hφ hxy
    by_cases hx : (T.colorGraph c).Reachable v₀ x <;>
      by_cases hy : (T.colorGraph c).Reachable v₀ y
    · rw [(hφ'_spec x).1 hx, (hφ'_spec y).1 hy] at heq
      have hxy0 : φ y - φ x = 0 := by
        have h' := congrArg (· - φ x - c.toKlein) heq.symm
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'
      rw [hdiff] at hxy0; exact (EdgeColor.toKlein_ne_zero _) hxy0
    · rw [(hφ'_spec x).1 hx, (hφ'_spec y).2 hy] at heq
      have hsub : φ y - φ x = c.toKlein := by
        calc φ y - φ x = (φ x + c.toKlein) - φ x := by rw [← heq]
          _ = c.toKlein := by abel
      rw [hdiff] at hsub
      exact hy (hx.trans ((T.colorGraph_adj c x y).mpr
        ⟨hxy, EdgeColor.toKlein_injective hsub⟩).reachable)
    · rw [(hφ'_spec x).2 hx, (hφ'_spec y).1 hy] at heq
      have hsub : φ y - φ x = c.toKlein := by
        calc φ y - φ x = φ y - (φ y + c.toKlein) := by rw [heq]
          _ = -c.toKlein := by abel
          _ = c.toKlein := klein_neg_self _
      rw [hdiff] at hsub
      exact hx (hy.trans ((T.colorGraph_adj c y x).mpr
        ⟨hxy.symm, by rw [Sym2.eq_swap]; exact EdgeColor.toKlein_injective hsub⟩).reachable)
    · rw [(hφ'_spec x).2 hx, (hφ'_spec y).2 hy] at heq
      rw [heq, sub_self] at hdiff
      exact (EdgeColor.toKlein_ne_zero _) hdiff.symm
  let C' : G.Coloring (Fin 4) := Coloring.mk (fun x ↦ fin4EquivKlein.symm (φ' x))
    fun huv heq ↦ hvalid huv (fin4EquivKlein.symm.injective heq)
  let T' := hQ.rgbTilingOfColoringFour C'
  have hT'_φ : ∀ ⦃x y : V⦄, G.Adj x y → φ' y - φ' x = (T'.color s(x, y)).toKlein := by
    intro x y hxy
    rw [hQ.rgbTilingOfColoringFour_toKlein C' hxy]
    have hc : ∀ z, fin4EquivKlein (C' z) = φ' z := fun z ↦
      fin4EquivKlein.apply_symm_apply (φ' z)
    rw [hc y, hc x]
  refine ⟨T', φ', hφ'_spec, hT'_φ, fun x y hxy ↦ ?_⟩
  have hgp0 : c.grandProj (φ' y - φ' x) = c.grandProj (φ y - φ x) := by
    have h0 : c.grandProj c.toKlein = 0 := (EdgeColor.grandProj_eq_zero_iff c c).mpr rfl
    by_cases hx : (T.colorGraph c).Reachable v₀ x <;>
      by_cases hy : (T.colorGraph c).Reachable v₀ y
    · rw [(hφ'_spec x).1 hx, (hφ'_spec y).1 hy]; simp only [map_sub, map_add, h0]; abel
    · rw [(hφ'_spec x).1 hx, (hφ'_spec y).2 hy]; simp only [map_sub, map_add, h0]; abel
    · rw [(hφ'_spec x).2 hx, (hφ'_spec y).1 hy]; simp only [map_sub, map_add, h0]; abel
    · rw [(hφ'_spec x).2 hx, (hφ'_spec y).2 hy]
  rw [← EdgeColor.grandProj_eq_zero_iff c (T'.color s(x, y)), ← hT'_φ hxy, hgp0, hφ hxy,
    EdgeColor.grandProj_eq_zero_iff]

/-- Any `RGBTiling` on `EP - {e}` omitting color `c` from all `4` outer edges has an even
simple `c`-colored path of length `≥ 2` from `d₀.fst` to `d₀.snd`. -/
lemma rgb_path_deleteEdge_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {h2_del : (G.deleteEdges {s(d₀.fst, d₀.snd)}).IsVertexConnected 2}
    (T_rgb : RGBTiling (deleteEdge hEP.isMPG.2.1 M d₀ h2_del) (deleteEdgeOuterDart hEP.isMPG d₀))
    (c : EdgeColor)
    (h_out : ∀ k : Fin 4,
      T_rgb.color (outerQuadEdge (deleteEdge hEP.isMPG.2.1 M d₀ h2_del)
        (deleteEdgeOuterDart hEP.isMPG d₀) k) ≠ c) :
    ∃ P : (T_rgb.colorGraph c).Walk d₀.fst d₀.snd,
      P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  have hM := hEP.isMPG
  have hcard4 : 4 ≤ Nat.card V := by
    have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega
  let Q := deleteEdge hM.2.1 M d₀ h2_del
  let d_out := deleteEdgeOuterDart hM d₀
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  let perm_c := Equiv.swap EdgeColor.red c
  let T' := T_rgb.permute perm_c
  have hT'_star : IsRTilingStar Q d_out (T'.colorSet .red) :=
    hQ.isRTilingStar_colorSet T' .red
  have h_outer' : ∀ k : Fin 4, outerQuadEdge Q d_out k ∉ T'.colorSet .red := by
    intro k hk
    have hadj : outerQuadEdge Q d_out k ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
      rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
    have hcol : T'.color (outerQuadEdge Q d_out k) = .red :=
      (RGBTiling.mem_colorSet T' .red _).mp hk |>.2
    rw [RGBTiling.permute_color_of_mem _ _ hadj] at hcol
    have heq : T_rgb.color (outerQuadEdge Q d_out k) = c := by
      have h := congrArg perm_c hcol
      simpa only [perm_c, Equiv.swap_apply_left, Equiv.swap_apply_self] using h
    exact h_out k heq
  obtain ⟨P, hP, hev, h2⟩ :=
    exists_even_path_of_rTilingStar_deleteEdge_of_ep hEP d₀ hT'_star h_outer'
  have hsub : edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T'.colorSet .red) =
      T_rgb.colorGraph c := by
    ext u v
    simp only [edgeSubgraph_adj, RGBTiling.colorGraph_adj, RGBTiling.mem_colorSet]
    constructor
    · rintro ⟨huv, _, hcol⟩
      rw [RGBTiling.permute_color_of_mem _ _ huv] at hcol
      refine ⟨huv, ?_⟩
      have h := congrArg perm_c hcol
      simpa only [perm_c, Equiv.swap_apply_left, Equiv.swap_apply_self] using h
    · rintro ⟨huv, hcol⟩
      refine ⟨huv, huv, ?_⟩
      rw [RGBTiling.permute_color_of_mem _ _ huv, hcol, Equiv.swap_apply_right]
  let hom : edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T'.colorSet .red) →g
      T_rgb.colorGraph c := ⟨id, fun h ↦ by rwa [← hsub]⟩
  have hinj : Function.Injective hom := fun _ _ h ↦ h
  refine ⟨P.map hom, hP.map hinj, ?_, ?_⟩
  · simpa only [Walk.length_map] using hev
  · simpa only [Walk.length_map] using h2

end SecondFundamentalV2Pre

end Papers.arxiv_2309_09999
