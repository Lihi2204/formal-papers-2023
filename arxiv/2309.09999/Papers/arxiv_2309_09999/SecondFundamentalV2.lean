module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.SecondFundamentalV2Pre

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_09999.Exactness
import Papers.arxiv_2309_09999.CycleSeparation

/-!
# The Second Fundamental Theorem v2 (`thm:R0G2B4`, `RGB2_nolineno.tex:611-656`)

Formalizes the Klein-zero boundary relations on a `4`-semi-MPG (`outerQuad_sum_klein_zero`,
`outerQuad_eq_of_other_two_eq`, `gt2gDir_swap_pair`), existence of `RGBT4 .blue` and
`RGBT2Dir .green .north` on `EP - {e}` (`exists_rgbT4_blue_or_rgbT2_north_of_ep`), and the
Second Fundamental Theorem v2 (`second_fundamental_v2`, `thm:R0G2B4`) of Section 12 of
`arXiv:2309.09999v1`.

## Main declarations

* `Papers.«arxiv-2309.09999».outerQuad_sum_klein_zero`,
  `Papers.«arxiv-2309.09999».outerQuad_eq_of_other_two_eq`,
  `Papers.«arxiv-2309.09999».gt2gDir_swap_pair`
* `Papers.«arxiv-2309.09999».exists_rgbT4_blue_or_rgbT2_north_of_ep`
* `Papers.«arxiv-2309.09999».second_fundamental_v2` (`thm:R0G2B4`)
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section SecondFundamentalV2

variable {V : Type*}

/-- Sum of Klein-4 edge colors around the outer `4`-gon vanishes. -/
lemma outerQuad_sum_klein_zero [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (T : RGBTiling Q d_out) :
    ∑ k : Fin 4, (T.color (outerQuadEdge Q d_out k)).toKlein = 0 := by
  obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T
  have hd := faceSum_diff_eq_zero Q φ d_out
  let e : Fin 4 ≃ Fin (Function.minimalPeriod Q.facePerm d_out) := finCongr hQ.2.2.1.symm
  rw [← Equiv.sum_comp e] at hd
  refine Eq.trans ?_ hd
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := (hφ ((Q.facePerm ^ k.1) d_out).adj).symm
  simpa [outerQuadEdge_def, e] using h1

private lemma fin4_univ_of_pairwise_ne {i₀ i₁ j₀ j₁ : Fin 4}
    (hpair : i₀ ≠ i₁ ∧ i₀ ≠ j₀ ∧ i₀ ≠ j₁ ∧ i₁ ≠ j₀ ∧ i₁ ≠ j₁ ∧ j₀ ≠ j₁) :
    ({i₀, i₁, j₀, j₁} : Finset (Fin 4)) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [hpair.1, hpair.2.1, hpair.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hpair.2.2.2.1, hpair.2.2.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hpair.2.2.2.2.2]), Finset.card_singleton]
  decide

/-- If two of the four outer edges of `Q` share a color under `T`, the remaining two share a
color as well. -/
lemma outerQuad_eq_of_other_two_eq [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (T : RGBTiling Q d_out)
    {i₀ i₁ j₀ j₁ : Fin 4} (hpair : i₀ ≠ i₁ ∧ i₀ ≠ j₀ ∧ i₀ ≠ j₁ ∧ i₁ ≠ j₀ ∧ i₁ ≠ j₁ ∧ j₀ ≠ j₁)
    (heq_j : T.color (outerQuadEdge Q d_out j₀) = T.color (outerQuadEdge Q d_out j₁)) :
    T.color (outerQuadEdge Q d_out i₀) = T.color (outerQuadEdge Q d_out i₁) := by
  have hface := outerQuad_sum_klein_zero hQ T
  rw [← fin4_univ_of_pairwise_ne hpair,
    Finset.sum_insert (by simp [hpair.1, hpair.2.1, hpair.2.2.1]),
    Finset.sum_insert (by simp [hpair.2.2.2.1, hpair.2.2.2.2.1]),
    Finset.sum_insert (by simp [hpair.2.2.2.2.2]), Finset.sum_singleton, heq_j] at hface
  have hklein : (T.color (outerQuadEdge Q d_out i₀)).toKlein +
      (T.color (outerQuadEdge Q d_out i₁)).toKlein = 0 := by
    have hz := klein_add_self_zero (T.color (outerQuadEdge Q d_out j₁)).toKlein
    rw [← hface]
    calc (T.color (outerQuadEdge Q d_out i₀)).toKlein +
          (T.color (outerQuadEdge Q d_out i₁)).toKlein
      _ = (T.color (outerQuadEdge Q d_out i₀)).toKlein +
          ((T.color (outerQuadEdge Q d_out i₁)).toKlein +
            ((T.color (outerQuadEdge Q d_out j₁)).toKlein +
              (T.color (outerQuadEdge Q d_out j₁)).toKlein)) := by rw [hz, add_zero]
  apply EdgeColor.toKlein_injective
  have h := congrArg (· + (T.color (outerQuadEdge Q d_out i₁)).toKlein) hklein
  rwa [add_assoc, klein_add_self_zero, add_zero, zero_add] at h

/-- Permuting `.green` with the complementary outer pair color transfers `GT2gDir` to the
complementary pair direction `dir₂`. -/
lemma gt2gDir_swap_pair [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (T_rgb : RGBTiling Q d_out)
    {dir₁ dir₂ : PairDir}
    (h1 : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .green ↔ dir₁.memIndex k)
    {i₀ i₁ j₀ j₁ : Fin 4}
    (hpair : i₀ ≠ i₁ ∧ i₀ ≠ j₀ ∧ i₀ ≠ j₁ ∧ i₁ ≠ j₀ ∧ i₁ ≠ j₁ ∧ j₀ ≠ j₁)
    (hdir₂ : ∀ k : Fin 4, dir₂.memIndex k ↔ k = i₀ ∨ k = i₁)
    (hj₀ : dir₁.memIndex j₀) (hj₁ : dir₁.memIndex j₁) :
    (GT2gDir Q d_out dir₂).Nonempty := by
  have hgj₀ : T_rgb.color (outerQuadEdge Q d_out j₀) = .green := (h1 j₀).mpr hj₀
  have hgj₁ : T_rgb.color (outerQuadEdge Q d_out j₁) = .green := (h1 j₁).mpr hj₁
  have heq_i := outerQuad_eq_of_other_two_eq hQ T_rgb hpair (hgj₀.trans hgj₁.symm)
  have h_only : ∀ x : Fin 4, dir₁.memIndex x → x = j₀ ∨ x = j₁ := by
    intro x hx
    have hmem : ∀ a b : Fin 4, a ≠ b → dir₁.memIndex a → dir₁.memIndex b →
        ∀ z : Fin 4, dir₁.memIndex z → z = a ∨ z = b := by
      cases dir₁ <;> intro a b hab ha hb z hz <;>
        fin_cases a <;> fin_cases b <;> fin_cases z <;>
        simp at ha hb hz <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hab
    exact hmem j₀ j₁ hpair.2.2.2.2.2 hj₀ hj₁ x hx
  have hi₀_mem : ¬ dir₁.memIndex i₀ := fun hi ↦
    (h_only i₀ hi).elim hpair.2.1 hpair.2.2.1
  have hi₁_mem : ¬ dir₁.memIndex i₁ := fun hi ↦
    (h_only i₁ hi).elim hpair.2.2.2.1 hpair.2.2.2.2.1
  have hc_ne : T_rgb.color (outerQuadEdge Q d_out i₀) ≠ .green := fun h ↦ hi₀_mem ((h1 i₀).mp h)
  let c_swap := T_rgb.color (outerQuadEdge Q d_out i₀)
  let perm := Equiv.swap EdgeColor.green c_swap
  refine ⟨(T_rgb.permute perm).colorSet .green,
    (mem_gt2gDir_iff_exists_rgbT2Dir hQ dir₂ _).mpr
      ⟨T_rgb.permute perm, mem_rgbT2Dir_iff.mpr fun k ↦ ?_, rfl⟩⟩
  have hadj : outerQuadEdge Q d_out k ∈ G.edgeSet := by
    rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
  rw [RGBTiling.permute_color_of_mem _ _ hadj]
  have heq_p : perm (T_rgb.color (outerQuadEdge Q d_out k)) = .green ↔
      T_rgb.color (outerQuadEdge Q d_out k) = c_swap :=
    ⟨fun h ↦ perm.injective (by simpa only [perm, Equiv.swap_apply_right] using h),
     fun h ↦ by rw [h]; exact Equiv.swap_apply_right _ _⟩
  rw [heq_p, hdir₂ k]
  have hcases : k = i₀ ∨ k = i₁ ∨ k = j₀ ∨ k = j₁ := by
    have hk : k ∈ ({i₀, i₁, j₀, j₁} : Finset (Fin 4)) := by
      rw [fin4_univ_of_pairwise_ne hpair]; exact Finset.mem_univ k
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hk
  rcases hcases with rfl | rfl | rfl | rfl
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ heq_i.symm⟩
  · constructor
    · intro h; exact absurd (hgj₀.symm.trans h) hc_ne.symm
    · rintro (rfl | rfl) <;> [exact (hpair.2.1 rfl).elim; exact (hpair.2.2.2.1 rfl).elim]
  · constructor
    · intro h; exact absurd (hgj₁.symm.trans h) hc_ne.symm
    · rintro (rfl | rfl) <;> [exact (hpair.2.2.1 rfl).elim; exact (hpair.2.2.2.2.1 rfl).elim]

/-- Existence of both a `4b` tiling and a `.north`-`2g`/`.south`-`2b` tiling on `EP - {e}`. -/
lemma exists_rgbT4_blue_or_rgbT2_north_of_ep [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    let h3 := isVertexConnected_three_of_isMPG hEP.isMPG
      (by have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega)
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hEP.isMPG.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀
    (∃ T_rgb : RGBTiling Q d_out, T_rgb ∈ RGBT4 Q d_out .blue) ∧
    (∃ T_rgb : RGBTiling Q d_out,
      T_rgb ∈ RGBT2Dir Q d_out .green .north ∧
      ∀ k : Fin 4, PairDir.south.memIndex k → T_rgb.color (outerQuadEdge Q d_out k) = .blue) := by
  intro h3 h2_del Q d_out
  have hM := hEP.isMPG
  have hcard4 : 4 ≤ Nat.card V := by
    have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  obtain ⟨hab, haS, hSb, hbN, hNa⟩ := ediamond_outer_adjs hM d₀
  have hneS := ne_edge_of_adj_third haS hSb.symm
  have hneN := ne_edge_of_adj_third hNa.symm hbN
  have hQaS : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₀.fst (M.facePerm d₀.symm).snd :=
    deleteEdge_adj_of_ne d₀ haS hneS.1
  have hQSb : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj (M.facePerm d₀.symm).snd d₀.snd :=
    deleteEdge_adj_of_ne d₀ hSb hneS.2
  have hQbN : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₀.snd (M.facePerm d₀).snd :=
    deleteEdge_adj_of_ne d₀ hbN (by simpa [Sym2.eq_swap] using hneN.2)
  have hQNa : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj (M.facePerm d₀).snd d₀.fst :=
    deleteEdge_adj_of_ne d₀ hNa (by simpa [Sym2.eq_swap] using hneN.1)
  obtain ⟨C₀, hCab⟩ := exists_coloring_eq_on_deleteEdge_of_ep hEP d₀.adj
  have hSa : C₀ (M.facePerm d₀.symm).snd ≠ C₀ d₀.fst := C₀.valid hQaS.symm
  have hNa0 : C₀ (M.facePerm d₀).snd ≠ C₀ d₀.fst := C₀.valid hQNa
  have hmk_4b : ∀ T₀ : RGBTiling Q d_out,
      (∀ k : Fin 4, T₀.color (outerQuadEdge Q d_out k) = .blue) →
      T₀ ∈ RGBT4 Q d_out .blue := fun T₀ h4 ↦ by
    rw [mem_rgbT4_iff, outerQuadColorCount_def]
    have huniv : Finset.univ.filter (fun k : Fin 4 ↦
        T₀.color (outerQuadEdge Q d_out k) = .blue) = Finset.univ := by
      rw [Finset.filter_eq_self]; intro k _; exact h4 k
    rw [huniv, Finset.card_fin]
  have hmk_switch : ∀ (T₀ : RGBTiling Q d_out),
      (∀ k : Fin 4, T₀.color (outerQuadEdge Q d_out k) ≠ .red) →
      (∃ P : (T₀.colorGraph .red).Walk d₀.fst d₀.snd, P.IsPath) →
      ∃ T₁ : RGBTiling Q d_out,
        T₁.color (outerQuadEdge Q d_out 0) = T₀.color (outerQuadEdge Q d_out 0) ∧
        T₁.color (outerQuadEdge Q d_out 1) = T₀.color (outerQuadEdge Q d_out 1) ∧
        (∀ k : Fin 4, k = 2 ∨ k = 3 →
          (T₁.color (outerQuadEdge Q d_out k)).toKlein =
            (T₀.color (outerQuadEdge Q d_out k)).toKlein + EdgeColor.red.toKlein) := by
    classical
    intro T₀ h_nored ⟨Pab, _⟩
    obtain ⟨φ₀, hφ₀⟩ := hQ.exists_klein_coloring_of_rgbTiling T₀
    let N := (M.facePerm d₀).snd
    let S := (M.facePerm d₀.symm).snd
    have hnot_Na : ¬ (T₀.colorGraph .red).Reachable N d₀.fst := fun ⟨p⟩ ↦ by
      have hwalk : ∀ {u w : V}, (T₀.colorGraph .red).Walk u w →
          EdgeColor.red.grandProj (φ₀ w) = EdgeColor.red.grandProj (φ₀ u) := by
        intro u w q
        induction q with
        | nil => rfl
        | @cons x y _ hxy _ ih =>
          have hxy' := (T₀.colorGraph_adj .red x y).mp hxy
          have hd : EdgeColor.red.grandProj (φ₀ y - φ₀ x) = 0 := by
            rw [hφ₀ hxy'.1, hxy'.2, (EdgeColor.grandProj_eq_zero_iff .red .red).mpr rfl]
          rw [map_sub, sub_eq_zero] at hd; exact ih.trans hd
      have hp := hwalk p
      have h0 : EdgeColor.red.grandProj (φ₀ d₀.fst - φ₀ N) = 0 := by rw [map_sub, hp, sub_self]
      rw [hφ₀ hQNa, ← hquad.2.2.2] at h0
      exact h_nored 3 ((EdgeColor.grandProj_eq_zero_iff .red _).mp h0)
    have hnot_Nb : ¬ (T₀.colorGraph .red).Reachable N d₀.snd := fun hr ↦
      hnot_Na (hr.trans ⟨Pab.reverse⟩)
    have hnot_NS : ¬ (T₀.colorGraph .red).Reachable N S := fun hr ↦ by
      obtain ⟨pSN⟩ := hr.symm
      let hom : T₀.colorGraph .red →g G.deleteEdges {s(d₀.fst, d₀.snd)} :=
        ⟨id, fun h ↦ (T₀.colorGraph_adj _ _ _).mp h |>.1⟩
      have ha_eq : d₀.fst = ((Q.facePerm ^ 0) d_out).fst := by
        rw [pow_zero, Perm.one_apply, ← dartInclDeleteEdge_fst d₀ d_out,
          (deleteEdge_step0 hM hcard4 d₀).1, M.facePerm_fst d₀.symm]; rfl
      have hb_eq : d₀.snd = ((Q.facePerm ^ 2) d_out).fst :=
        ((isSemiMPG_deleteEdge hM hcard4 d₀).2.2.1).symm
      have hS_eq : S = ((Q.facePerm ^ 1) d_out).fst := by
        rw [pow_one]; exact ((isSemiMPG_deleteEdge hM hcard4 d₀).2.1).symm
      have hN_eq : N = ((Q.facePerm ^ 3) d_out).fst :=
        ((isSemiMPG_deleteEdge hM hcard4 d₀).2.2.2).symm
      let P_G := (Pab.map hom).copy ha_eq hb_eq
      let Q_G := (pSN.map hom).copy hS_eq hN_eq
      have hnd := not_disjoint_alternating_face_quad h2_del Q d_out
        (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
        (by decide) (by decide) (by decide) (by rw [hQ.2.2.1]; decide) P_G Q_G
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨x, ⟨uP, huP⟩, ⟨uQ, huQ⟩⟩ := hnd
      have hxP : x ∈ Pab.support := by
        have hm : x ∈ P_G.support := huP ▸ uP.2
        change x ∈ ((Pab.map hom).copy _ _).support at hm
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hm
        rcases hm with ⟨_, hy, rfl⟩; exact hy
      have hxQ : x ∈ pSN.support := by
        have hm : x ∈ Q_G.support := huQ ▸ uQ.2
        change x ∈ ((pSN.map hom).copy _ _).support at hm
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hm
        rcases hm with ⟨_, hy, rfl⟩; exact hy
      have hNx : (T₀.colorGraph .red).Reachable N x :=
        hr.trans (pSN.takeUntil x hxQ).reachable
      have hxa : (T₀.colorGraph .red).Reachable x d₀.fst :=
        (Pab.takeUntil x hxP).reachable.symm
      exact hnot_Na (hNx.trans hxa)
    obtain ⟨T₁, φ', hφ'_spec, hT₁, _⟩ := switch_color_eq hQ T₀ N .red hφ₀
    have hNN : (T₀.colorGraph .red).Reachable N N := .refl _
    refine ⟨T₁, ?_, ?_, fun k hk ↦ ?_⟩
    · apply EdgeColor.toKlein_injective
      rw [hquad.1, ← hT₁ hQaS, (hφ'_spec S).2 hnot_NS, (hφ'_spec d₀.fst).2 hnot_Na, hφ₀ hQaS]
    · apply EdgeColor.toKlein_injective
      rw [hquad.2.1, ← hT₁ hQSb, (hφ'_spec d₀.snd).2 hnot_Nb, (hφ'_spec S).2 hnot_NS, hφ₀ hQSb]
    · rcases hk with rfl | rfl
      · rw [hquad.2.2.1, ← hT₁ hQbN, (hφ'_spec N).1 hNN, (hφ'_spec d₀.snd).2 hnot_Nb, ← hφ₀ hQbN]
        abel
      · rw [hquad.2.2.2, ← hT₁ hQNa, (hφ'_spec d₀.fst).2 hnot_Na, (hφ'_spec N).1 hNN, ← hφ₀ hQNa]
        rw [sub_eq_add_neg, sub_eq_add_neg, klein_neg_self, klein_neg_self]; abel
  by_cases hNS_col : C₀ (M.facePerm d₀).snd = C₀ (M.facePerm d₀.symm).snd
  · obtain ⟨C, hCa, hCS⟩ := exists_klein_recolor_two C₀ hSa.symm .blue
    let T₀ := hQ.rgbTilingOfColoringFour C
    have hka : fin4EquivKlein (C d₀.fst) = 0 := hCa _ rfl
    have hkb : fin4EquivKlein (C d₀.snd) = 0 := hCa _ hCab.symm
    have hkS : fin4EquivKlein (C (M.facePerm d₀.symm).snd) = EdgeColor.blue.toKlein := hCS _ rfl
    have hkN : fin4EquivKlein (C (M.facePerm d₀).snd) = EdgeColor.blue.toKlein := hCS _ hNS_col
    have hc0 : T₀.color (outerQuadEdge Q d_out 0) = .blue := by
      rw [hquad.1]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQaS, hkS, hka, sub_zero]
    have hc1 : T₀.color (outerQuadEdge Q d_out 1) = .blue := by
      rw [hquad.2.1]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQSb, hkb, hkS, zero_sub, klein_neg_self]
    have hc2 : T₀.color (outerQuadEdge Q d_out 2) = .blue := by
      rw [hquad.2.2.1]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQbN, hkN, hkb, sub_zero]
    have hc3 : T₀.color (outerQuadEdge Q d_out 3) = .blue := by
      rw [hquad.2.2.2]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQNa, hka, hkN, zero_sub, klein_neg_self]
    have hc4 : ∀ k : Fin 4, T₀.color (outerQuadEdge Q d_out k) = .blue := fun k ↦ by
      fin_cases k <;> assumption
    have h_nored : ∀ k : Fin 4, T₀.color (outerQuadEdge Q d_out k) ≠ .red := fun k h ↦
      absurd ((hc4 k).symm.trans h) (by decide)
    obtain ⟨Pab, hPab⟩ := rgb_path_deleteEdge_of_ep hEP d₀ T₀ .red h_nored
    obtain ⟨T₁, h10, h11, h123⟩ := hmk_switch T₀ h_nored ⟨Pab, hPab.1⟩
    have hc12 : T₁.color (outerQuadEdge Q d_out 2) = .green :=
      EdgeColor.toKlein_injective (by
        rw [h123 2 (Or.inl rfl), hc2, klein_add_colors.2.2])
    have hc13 : T₁.color (outerQuadEdge Q d_out 3) = .green :=
      EdgeColor.toKlein_injective (by
        rw [h123 3 (Or.inr rfl), hc3, klein_add_colors.2.2])
    refine ⟨⟨T₀, hmk_4b T₀ hc4⟩, ⟨T₁, mem_rgbT2Dir_iff.mpr fun k ↦ ?_, fun k hk ↦ ?_⟩⟩
    · fin_cases k <;> simp only [PairDir.memIndex_north]
      · exact ⟨fun h ↦ absurd ((h10.trans hc0).symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h ↦ absurd ((h11.trans hc1).symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hc12⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hc13⟩
    · rw [PairDir.memIndex_south] at hk
      rcases hk with rfl | rfl
      · exact h10.trans hc0
      · exact h11.trans hc1
  · obtain ⟨C, _, hCa, hCN, hCS, _⟩ :=
      exists_klein_recolor_three C₀ hNa0.symm hNS_col hSa.symm
        (k₁ := .green) (k₂ := .blue) (k₃ := .red) (by decide) (by decide) (by decide)
    let T₀ := hQ.rgbTilingOfColoringFour C
    have hka : fin4EquivKlein (C d₀.fst) = 0 := hCa _ rfl
    have hkb : fin4EquivKlein (C d₀.snd) = 0 := hCa _ hCab.symm
    have hkN : fin4EquivKlein (C (M.facePerm d₀).snd) = EdgeColor.green.toKlein := hCN _ rfl
    have hkS : fin4EquivKlein (C (M.facePerm d₀.symm).snd) = EdgeColor.blue.toKlein := hCS _ rfl
    have hc0 : T₀.color (outerQuadEdge Q d_out 0) = .blue := by
      rw [hquad.1]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQaS, hkS, hka, sub_zero]
    have hc1 : T₀.color (outerQuadEdge Q d_out 1) = .blue := by
      rw [hquad.2.1]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQSb, hkb, hkS, zero_sub, klein_neg_self]
    have hc2 : T₀.color (outerQuadEdge Q d_out 2) = .green := by
      rw [hquad.2.2.1]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQbN, hkN, hkb, sub_zero]
    have hc3 : T₀.color (outerQuadEdge Q d_out 3) = .green := by
      rw [hquad.2.2.2]; apply EdgeColor.toKlein_injective
      rw [hQ.rgbTilingOfColoringFour_toKlein C hQNa, hka, hkN, zero_sub, klein_neg_self]
    have h_nored : ∀ k : Fin 4, T₀.color (outerQuadEdge Q d_out k) ≠ .red := fun k ↦ by
      fin_cases k <;> intro h
      · exact absurd (hc0.symm.trans h) (by decide)
      · exact absurd (hc1.symm.trans h) (by decide)
      · exact absurd (hc2.symm.trans h) (by decide)
      · exact absurd (hc3.symm.trans h) (by decide)
    obtain ⟨Pab, hPab⟩ := rgb_path_deleteEdge_of_ep hEP d₀ T₀ .red h_nored
    obtain ⟨T₁, h10, h11, h123⟩ := hmk_switch T₀ h_nored ⟨Pab, hPab.1⟩
    have hc12' : T₁.color (outerQuadEdge Q d_out 2) = .blue :=
      EdgeColor.toKlein_injective (by
        rw [h123 2 (Or.inl rfl), hc2, add_comm]; exact klein_add_colors.1)
    have hc13' : T₁.color (outerQuadEdge Q d_out 3) = .blue :=
      EdgeColor.toKlein_injective (by
        rw [h123 3 (Or.inr rfl), hc3, add_comm]; exact klein_add_colors.1)
    have hc4 : ∀ k : Fin 4, T₁.color (outerQuadEdge Q d_out k) = .blue := fun k ↦ by
      fin_cases k
      · exact h10.trans hc0
      · exact h11.trans hc1
      · exact hc12'
      · exact hc13'
    refine ⟨⟨T₁, hmk_4b T₁ hc4⟩, ⟨T₀, mem_rgbT2Dir_iff.mpr fun k ↦ ?_, fun k hk ↦ ?_⟩⟩
    · fin_cases k <;> simp only [PairDir.memIndex_north]
      · exact ⟨fun h ↦ absurd (hc0.symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h ↦ absurd (hc1.symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hc2⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hc3⟩
    · rw [PairDir.memIndex_south] at hk
      rcases hk with rfl | rfl
      · exact hc0
      · exact hc1

/-- **The Second Fundamental Theorem v2 (`thm:R0G2B4`)**: for any extremum non-`4`-colorable MPG
`EP` and any dart `d₀ = (a → b)`, setting `Q := deleteEdge ...`:
- **(a)** `RT0r`, `GT2gDir .north`, `GT2gDir .south`, and `BT4b` are all nonempty, while
  `GT2gDir dir = ∅` for `dir ∈ {.east, .west, .slash, .backslash}`;
- **(b)** every `T_r ∈ RT0r` contains a simple even-length path of length `≥ 2` from `a` to `b`;
- **(c)** every `T_g ∈ GT2gDir .north` extends to an `RGBTiling` with South-`∨` edges `.blue`
  (resp. `.red`), and every such extension admits a simple even-length `.red` (resp. `.blue`)
  path from `a` to `b`;
- **(d)** every `T_b ∈ BT4b` extends to an `RGBTiling`, and every such extension admits both a
  simple `.red` path and a simple `.green` path from `a` to `b`, both of even positive length. -/
theorem second_fundamental_v2 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    let h3 := isVertexConnected_three_of_isMPG hEP.isMPG
      (by have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega)
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hEP.isMPG.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hEP.isMPG d₀
    ((RT0r Q d_out).Nonempty ∧ (GT2gDir Q d_out .north).Nonempty ∧
      (GT2gDir Q d_out .south).Nonempty ∧ (BT4b Q d_out).Nonempty ∧
      (∀ dir : PairDir, dir ≠ .north → dir ≠ .south → GT2gDir Q d_out dir = ∅)) ∧
    (∀ T_r ∈ RT0r Q d_out,
      ∃ P : (edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) T_r).Walk d₀.fst d₀.snd,
        P.IsPath ∧ Even P.length ∧ 2 ≤ P.length) ∧
    (∀ T_g ∈ GT2gDir Q d_out .north,
      ∃ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .green = T_g ∧
        (∀ k : Fin 4, PairDir.south.memIndex k → T_rgb.color (outerQuadEdge Q d_out k) = .blue) ∧
        (∃ P : (T_rgb.colorGraph .red).Walk d₀.fst d₀.snd,
          P.IsPath ∧ Even P.length ∧ 2 ≤ P.length)) ∧
    (∀ T_b ∈ BT4b Q d_out,
      (∃ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .blue = T_b) ∧
      ∀ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .blue = T_b →
        (∃ P_r : (T_rgb.colorGraph .red).Walk d₀.fst d₀.snd,
          P_r.IsPath ∧ Even P_r.length ∧ 2 ≤ P_r.length) ∧
        (∃ P_g : (T_rgb.colorGraph .green).Walk d₀.fst d₀.snd,
          P_g.IsPath ∧ Even P_g.length ∧ 2 ≤ P_g.length)) := by
  intro h3 h2_del Q d_out
  have hM := hEP.isMPG
  have hcard4 : 4 ≤ Nat.card V := by
    have := five_le_card_of_isExtremumNon4ColorableMPG hEP; omega
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  obtain ⟨⟨T_4b, hT_4b⟩, ⟨T_2gn, hT_2gn, h2gn_S⟩⟩ :=
    exists_rgbT4_blue_or_rgbT2_north_of_ep hEP d₀
  have hBT_ne : (BT4b Q d_out).Nonempty :=
    ⟨T_4b.colorSet .blue, (mem_bt4b_iff_exists_rgbT4 hQ _).mpr ⟨T_4b, hT_4b, rfl⟩⟩
  have hGN_ne : (GT2gDir Q d_out .north).Nonempty :=
    ⟨T_2gn.colorSet .green, (mem_gt2gDir_iff_exists_rgbT2Dir hQ .north _).mpr ⟨T_2gn, hT_2gn, rfl⟩⟩
  rw [mem_rgbT2Dir_iff] at hT_2gn
  rw [mem_rgbT4_iff] at hT_4b
  let T_2gs := T_2gn.permute (Equiv.swap EdgeColor.green EdgeColor.blue)
  have hGS_mem : T_2gs ∈ RGBT2Dir Q d_out .green .south := mem_rgbT2Dir_iff.mpr fun k ↦ by
    have hadj : outerQuadEdge Q d_out k ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
      rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
    rw [RGBTiling.permute_color_of_mem _ _ hadj]
    have hswap : Equiv.swap EdgeColor.green EdgeColor.blue (T_2gn.color (outerQuadEdge Q d_out k)) =
        .green ↔ T_2gn.color (outerQuadEdge Q d_out k) = .blue := by
      cases T_2gn.color (outerQuadEdge Q d_out k) <;> decide
    rw [hswap]
    constructor
    · intro hcol
      have hne_g : T_2gn.color (outerQuadEdge Q d_out k) ≠ .green := fun hg ↦
        absurd (hcol.symm.trans hg) (by decide)
      have hnotN : ¬ PairDir.north.memIndex k := fun hn ↦ hne_g ((hT_2gn k).mpr hn)
      fin_cases k <;> simp_all
    · intro hk; exact h2gn_S k hk
  have hGS_ne : (GT2gDir Q d_out .south).Nonempty :=
    ⟨T_2gs.colorSet .green, (mem_gt2gDir_iff_exists_rgbT2Dir hQ .south _).mpr ⟨T_2gs, hGS_mem, rfl⟩⟩
  have hRT_ne : (RT0r Q d_out).Nonempty := by
    refine ⟨T_4b.colorSet .red, (mem_rt0r_iff_exists_rgbT0 hQ _).mpr ⟨T_4b, ?_, rfl⟩⟩
    rw [mem_rgbT0_iff]
    have hsum := sum_outerQuadColorCount T_4b
    omega
  have h_empty_other : ∀ dir : PairDir, dir ≠ .north → dir ≠ .south → GT2gDir Q d_out dir = ∅ := by
    intro dir hn hs
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨T, hmem⟩
    have hcol4 := colorable_four_iff_gt2g_east_or_slash_nonempty hM hcard4 d₀
    dsimp only at hcol4
    have h4col : G.Colorable 4 := by
      rw [hcol4]
      obtain ⟨T_rgb, hT_rgb, _⟩ := (mem_gt2gDir_iff_exists_rgbT2Dir hQ dir T).mp hmem
      rw [mem_rgbT2Dir_iff] at hT_rgb
      cases dir
      · exact (hn rfl).elim
      · exact (hs rfl).elim
      · exact ⟨T, Or.inl hmem⟩
      · obtain ⟨T', hT'⟩ := gt2gDir_swap_pair hQ T_rgb hT_rgb (dir₂ := .east)
          (i₀ := 0) (i₁ := 3) (j₀ := 1) (j₁ := 2) (by decide)
          (fun _ ↦ by simp) (by simp) (by simp)
        exact ⟨T', Or.inl hT'⟩
      · exact ⟨T, Or.inr hmem⟩
      · obtain ⟨T', hT'⟩ := gt2gDir_swap_pair hQ T_rgb hT_rgb (dir₂ := .slash)
          (i₀ := 1) (i₁ := 3) (j₀ := 0) (j₁ := 2) (by decide)
          (fun _ ↦ by simp) (by simp) (by simp)
        exact ⟨T', Or.inr hT'⟩
    exact hEP.not_colorable_four h4col
  refine ⟨⟨hRT_ne, hGN_ne, hGS_ne, hBT_ne, h_empty_other⟩, ?_, ?_, ?_⟩
  · intro T_r hT_r
    rw [mem_rt0r_iff] at hT_r
    exact exists_even_path_of_rTilingStar_deleteEdge_of_ep hEP d₀ hT_r.1 hT_r.2
  · intro T_g hT_g
    obtain ⟨T₀, hT₀, hTg_eq⟩ := (mem_gt2gDir_iff_exists_rgbT2Dir hQ .north T_g).mp hT_g
    rw [mem_rgbT2Dir_iff] at hT₀
    have h0_ne : T₀.color (outerQuadEdge Q d_out 0) ≠ .green := fun h ↦ by
      have := (hT₀ 0).mp h; simp at this
    have h01_eq : T₀.color (outerQuadEdge Q d_out 0) = T₀.color (outerQuadEdge Q d_out 1) :=
      outerQuad_eq_of_other_two_eq hQ T₀ (i₀ := 0) (i₁ := 1) (j₀ := 2) (j₁ := 3) (by decide)
        (((hT₀ 2).mpr ((PairDir.memIndex_north 2).mpr (Or.inl rfl))).trans
          ((hT₀ 3).mpr ((PairDir.memIndex_north 3).mpr (Or.inr rfl))).symm)
    let cS := T₀.color (outerQuadEdge Q d_out 0)
    let perm := Equiv.swap cS EdgeColor.blue
    have hperm_g : perm .green = .green := Equiv.swap_apply_of_ne_of_ne h0_ne.symm (by decide)
    let T_rgb := T₀.permute perm
    have hTg' : T_rgb.colorSet .green = T_g := by
      rw [← hTg_eq]; ext e
      simp only [RGBTiling.mem_colorSet]
      refine ⟨fun ⟨he, hc⟩ ↦ ⟨he, perm.injective ?_⟩, fun ⟨he, hc⟩ ↦ ⟨he, ?_⟩⟩
      · rw [RGBTiling.permute_color_of_mem _ _ he] at hc; exact hc.trans hperm_g.symm
      · rw [RGBTiling.permute_color_of_mem _ _ he, hc, hperm_g]
    have hS_blue : ∀ k : Fin 4, PairDir.south.memIndex k →
        T_rgb.color (outerQuadEdge Q d_out k) = .blue := fun k hk ↦ by
      have hadj : outerQuadEdge Q d_out k ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
        rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
      rw [RGBTiling.permute_color_of_mem _ _ hadj]
      rw [PairDir.memIndex_south] at hk
      rcases hk with rfl | rfl
      · exact Equiv.swap_apply_left _ _
      · rw [← h01_eq]; exact Equiv.swap_apply_left _ _
    have h_nored : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ .red := fun k hk ↦ by
      fin_cases k
      · exact absurd ((hS_blue 0 ((PairDir.memIndex_south 0).mpr (Or.inl rfl))).symm.trans hk)
          (by decide)
      · exact absurd ((hS_blue 1 ((PairDir.memIndex_south 1).mpr (Or.inr rfl))).symm.trans hk)
          (by decide)
      · have hm : outerQuadEdge Q d_out 2 ∈ T_rgb.colorSet .green := by
          rw [hTg', ← hTg_eq, RGBTiling.mem_colorSet]
          refine ⟨by rw [outerQuadEdge_def]; exact ((Q.facePerm ^ 2) d_out).adj,
            (hT₀ 2).mpr ((PairDir.memIndex_north 2).mpr (Or.inl rfl))⟩
        exact absurd (((RGBTiling.mem_colorSet T_rgb .green _).mp hm).2.symm.trans hk) (by decide)
      · have hm : outerQuadEdge Q d_out 3 ∈ T_rgb.colorSet .green := by
          rw [hTg', ← hTg_eq, RGBTiling.mem_colorSet]
          refine ⟨by rw [outerQuadEdge_def]; exact ((Q.facePerm ^ 3) d_out).adj,
            (hT₀ 3).mpr ((PairDir.memIndex_north 3).mpr (Or.inr rfl))⟩
        exact absurd (((RGBTiling.mem_colorSet T_rgb .green _).mp hm).2.symm.trans hk) (by decide)
    exact ⟨T_rgb, hTg', hS_blue, rgb_path_deleteEdge_of_ep hEP d₀ T_rgb .red h_nored⟩
  · intro T_b hT_b
    obtain ⟨T₀, _, hTb_eq⟩ := (mem_bt4b_iff_exists_rgbT4 hQ T_b).mp hT_b
    rw [mem_bt4b_iff] at hT_b
    refine ⟨⟨T₀, hTb_eq⟩, fun T_rgb hcol ↦ ?_⟩
    have h4b : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .blue := fun k ↦ by
      have hmem : outerQuadEdge Q d_out k ∈ T_rgb.colorSet .blue := hcol.symm ▸ hT_b.2 k
      exact ((RGBTiling.mem_colorSet T_rgb .blue _).mp hmem).2
    refine ⟨rgb_path_deleteEdge_of_ep hEP d₀ T_rgb .red fun k h ↦
        absurd ((h4b k).symm.trans h) (by decide),
      rgb_path_deleteEdge_of_ep hEP d₀ T_rgb .green fun k h ↦
        absurd ((h4b k).symm.trans h) (by decide)⟩

end SecondFundamentalV2

end Papers.arxiv_2309_09999
